/* Single-threaded CPython test producer, private to capture_lifetime.py.
 * A DLPack 1.0 versioned capsule owns one aligned CPU allocation. Keep the
 * header (but not the data) alive through both possible destructor orders.
 * The two native callbacks append facts to a fixed buffer without calling
 * into Python from the managed-tensor deleter. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <stdint.h>
#include <stdlib.h>

/* The ABI fields used here correspond to the versioned DLPack header.
 * This fixture is a producer, never an interpreter of foreign memory. */
typedef struct { uint32_t major, minor; } Version;
typedef struct { int32_t type, id; } Device;
typedef struct { uint8_t code, bits; uint16_t lanes; } DType;
typedef struct {
    void *data;
    Device device;
    int32_t ndim;
    DType dtype;
    int64_t *shape, *strides;
    uint64_t byte_offset;
} Tensor;
typedef struct Managed {
    Version version;
    void *manager_ctx;
    void (*deleter)(struct Managed *);
    uint64_t flags;
    Tensor dl_tensor;
} Managed;

static struct {
    Managed managed;
    int64_t length, stride;
    int has_shell;
    char events[16];
    size_t count;
} probe;

static void log_event(char kind)
{
    if (probe.count < sizeof probe.events)
        probe.events[probe.count++] = kind;
    else
        probe.events[sizeof probe.events - 1] = '!';
}

static void release(Managed *owner)
{
    if (owner != &probe.managed || owner->manager_ctx != &probe || !owner->dl_tensor.data) {
        log_event('!');
        return;
    }
    log_event('R');
    free(owner->dl_tensor.data);
    owner->dl_tensor.data = NULL;
}

static void destroy(PyObject *capsule)
{
    probe.has_shell = 0;
    if (PyCapsule_IsValid(capsule, "used_dltensor_versioned")) {
        log_event('U');
    } else if (PyCapsule_IsValid(capsule, "dltensor_versioned")) {
        log_event('F');
        probe.managed.deleter(&probe.managed);
    } else {
        log_event('!');
    }
}

static PyObject *make(PyObject *self, PyObject *args)
{
    (void)self;
    int bfloat;
    unsigned int w[4];
    if (!PyArg_ParseTuple(args, "p(IIII)", &bfloat, &w[0], &w[1], &w[2], &w[3]))
        return NULL;
    if (probe.has_shell || probe.managed.dl_tensor.data || probe.count) {
        PyErr_SetString(PyExc_RuntimeError, "previous capsule still active");
        return NULL;
    }

    /* DLPack dtype codes 1 (unsigned integer) and 4 (bfloat). */
    uint16_t *data = aligned_alloc(64, 64);
    if (!data)
        return PyErr_NoMemory();
    for (int i = 0; i < 4; ++i)
        data[i] = (uint16_t)w[i];
    probe.length = 4;
    probe.stride = 1;
    probe.managed = (Managed){
        {1, 0}, &probe, release, 0,
        {data, {1, 0}, 1, {bfloat ? 4 : 1, 16, 1}, &probe.length, &probe.stride, 0}
    };
    PyObject *capsule = PyCapsule_New(&probe.managed, "dltensor_versioned", destroy);
    if (!capsule) {
        free(data);
        probe.managed.dl_tensor.data = NULL;
        return NULL;
    }
    probe.has_shell = 1;
    return capsule;
}

static PyObject *drain(PyObject *self, PyObject *args)
{
    (void)self;
    (void)args;
    PyObject *s = PyUnicode_FromStringAndSize(probe.events, (Py_ssize_t)probe.count);
    probe.count = 0;
    return s;
}

static PyObject *address(PyObject *self, PyObject *args)
{
    (void)self;
    (void)args;
    return PyLong_FromVoidPtr(probe.managed.dl_tensor.data);
}

static PyObject *name(PyObject *self, PyObject *capsule)
{
    (void)self;
    const char *value = PyCapsule_GetName(capsule);
    if (!value) {
        if (!PyErr_Occurred())
            PyErr_SetString(PyExc_ValueError, "unnamed capsule");
        return NULL;
    }
    return PyUnicode_FromString(value);
}

static PyMethodDef methods[] = {
    {"make", make, METH_VARARGS, "Export four raw 16-bit words."},
    {"drain", drain, METH_NOARGS, "Take native callback events."},
    {"address", address, METH_NOARGS, "Local comparison only, zero once freed."},
    {"name", name, METH_O, "Observe the current capsule name."},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef module = {
    PyModuleDef_HEAD_INIT,
    .m_name = "_lifetime_producer",
    .m_size = -1,
    .m_methods = methods
};

PyMODINIT_FUNC PyInit__lifetime_producer(void)
{
    return PyModule_Create(&module);
}
