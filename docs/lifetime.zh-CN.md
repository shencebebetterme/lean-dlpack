# CPU 借用、别名与释放时序

[English](lifetime.md) · [项目说明](../README.zh-CN.md) · [Lean 规则](../DLPack/Lifetime.lean) · [实测记录](../examples/lifetime/numpy.json)

只统计回调次数，无法判断调用时是否还有视图需要这块缓冲区。
`DLPack.Lifetime.sound` 从扫描器未发现错误这一条件出发，
推导每个完整胶囊轨迹中回调、读取、句柄创建与丢弃的先后关系。

## 离线复验

在项目根目录用 Python 3.10 以上版本及项目固定的 Lean 工具链运行。
复验现有记录无需 C 编译器和 NumPy。

```sh
lake build
out=$(mktemp -d)
p=examples/lifetime
python3 -S tools/check_lifetime.py "$p/numpy.json" --write "$out/Observed.lean"
python3 -S tools/check_lifetime.py "$p/numpy.json" --verify "$out/Observed.lean"
python3 -S tools/check_lifetime.py "$p/numpy-alt.json"
python3 -S tools/check_lifetime.py "$p/numpy-bad.json" --write "$out/Rejected.lean"  # 退出码 1
python3 -S tools/check_lifetime.py "$p/numpy-bad.json" --verify "$out/Rejected.lean" # 退出码 1
python3 -S tools/check_lifetime.py "$p/numpy-bad.json" --verify "$out/Observed.lean" # 退出码 2
```

[命令行工具](../tools/check_lifetime.py)为格式正确的记录输出一份 JSON 判定。
胶囊序号和事件下标都从 0 开始。若缺少末尾的清理动作，错误位置等于事件列表长度。
指标统计整份记录，包括首个错误之后的事件。`copies` 与 `aliases` 统计请求数，
`callback_indices` 按胶囊列出实测回调位置，`word_mismatches` 统计所有快照中不一致或缺少的整数个数。

| 退出码 | 含义 |
|---|---|
| 0 | 内核已验证判定并推导出 `SafeBatch`。 |
| 1 | 内核已验证具体故障并证明 `¬ SafeBatch sample`。复验拒绝证书时仍返回 1。 |
| 2 | 输入格式错误、证书错配、读写失败或证明重放失败。 |

`--write` 需要未使用过的文件名。所有模式都只用固定构造子、已校验的整数和布尔值生成类型化数据。
工具先由 Lean 给出诊断，再用 `lean --trust=0` 和 `decide +kernel` 核对证明。
`--verify` 比较包括原始 JSON 字节 SHA-256 摘要在内的整份证书，仅向 Lean 提交重新生成的源码。
文件可以移动，追加换行会使旧证书失效。摘要核对、JSON 解析和报告中的统计在定理范围之外。
若旧版拒绝证书缺少 `conclusion` 定理，请重新生成。

## 事件格式

提交一个 UTF-8 JSON 对象，唯一的两个字段是 `schema` 和 `sessions`。
前者固定为 `"dlpack.cpu.lifetime.v1"`，后者包含 1 至 16 条相互独立的记录。
每条记录开始时，生产者已导出一个名为 `dltensor_versioned` 的新胶囊。
约定为 DLPack 1.0、CPU 设备 0、非空释放回调、本机字节序、连续非空的 16 位整数数组。
每条记录包含三个字段。

* `dtype` 取 `"uint16"` 或 `"bfloat16"`。成功接收限于 uint16。
* `words` 保存初始的 1 至 32 个 16 位原始值。整个模型只读。
* `events` 最多 64 个事件。每份文件合计不超过 128 个事件及 256 KiB。

所有数值为 0 至 65535 的整数。重复键、额外字段、事件参数不符均会导致拒绝。
句柄用 `[id, storage]` 表示。每个 ID 在本条记录中只发放一次。
存储标识 0 指向生产者缓冲区。独立拷贝以创建者 ID 作为自己的存储标识，
创建者丢弃后其余视图沿用该标识。标识按逻辑分配，允许底层地址在后续分配中复用。

| 事件 | 含义 |
|---|---|
| `["adopt",true]` | 消费者返回数组、改名并复用生产者指针，创建句柄 `[0,0]`。地址不同时记录 `false`，检查器会拒绝。 |
| `["refused"]` | 接收失败，胶囊仍未改名。本模型最多尝试接收一次。 |
| `["alias",[0,0],[1,0]]` | 请求为有效的源句柄创建共享存储的视图。 |
| `["copy",[1,0],[2,2]]` | 请求独立复制整个数组，结果必须拥有新的存储标识。 |
| `["read",[2,2],[257,2,4095,65535]]` | 读取有效句柄的全部值，与初始快照核对。 |
| `["drop",[1,0]]` | 客户端丢弃一个句柄。其他视图仍可能持有底层数组。 |
| `["destroy","dltensor_versioned"]` | 未消费胶囊的析构，紧接着需要释放回调。 |
| `["destroy","used_dltensor_versioned"]` | 已改名胶囊的析构，释放责任在消费者。 |
| `["release"]` | 托管张量的释放回调。紧接着最后一次借用丢弃，或未消费胶囊的析构。 |

同步清理是这里选用的应用策略。独立拷贝及其视图可以在托管张量释放后继续使用。
[基础胶囊模式](protocol.md#capsule)另支持未完成前缀与空回调。
[布局交接模式](protocol.md#handoff)单独验证不同步长的视图及对应字节位置。

## 为什么要检查拷贝

[第一条记录](../examples/lifetime/numpy.json)中，原始句柄 0 被丢弃后，句柄 1 仍然存活。
句柄 1 丢弃后，生产者在第 8 号事件释放。独立拷贝 2 和它的视图 3 随后各读取一次。
[另一份合法记录](../examples/lifetime/numpy-alt.json)将已改名胶囊保留到最后。

[实测反例](../examples/lifetime/numpy-bad.json)故意让适配器在承诺调用 `.copy()` 的位置调用 `.view()`。
NumPy 实测共享内存，第 2 号事件记录为 `["copy",[1,0],[2,0]]`。生产者的缓冲区因此保留到第 13 号事件。
所有读取值与回调总数仍然一致。证书既证明具体故障 `copy_aliases_parent`，也证明 `¬ SafeBatch sample`。
问题出在适配器。运行时未尝试重复接收、读取失效内存或多调用一次释放函数。

[类型化反证](../tests/test_lifetime.py)在正确记录上将释放事件提前一位，
移到最后一个借用句柄被丢弃之前，保持快照和回调次数不变。
内核证明错误为 `early_release`，并利用当时尚存的借用反驳 `Safe.noEarly`。

## 证明线索

[Lifetime.lean](../DLPack/Lifetime.lean) 证明被接受轨迹的任意前缀都满足 `Prefix` 不变量。
存储标识必定来自已发放的句柄 ID。别名传递该标识，独立拷贝引入新标识。
回调一旦发生，后续有效句柄便无法再次产生对原存储的借用。

1. `Safe.beforeDestroy` 证明接收成功或拒收都发生在胶囊析构之前。
   `Safe.rename` 要求析构时观察到已改名的胶囊当且仅当此前已成功接收。
2. `Safe.access` 证明每次读取、复制或创建别名时，源句柄已有唯一一次创建，且在之后才被丢弃。
   访问存储 0 必须发生在接收之后、释放之前。
3. `Safe.once` 和 `Safe.noEarly` 证明回调恰好一次，整条轨迹中所有借用句柄都在回调前丢弃。
   `Safe.cause` 要求回调发生时已有释放义务。若胶囊未经接收，必须已发生未改名胶囊的析构。
   `Safe.prompt` 保证产生释放义务后不得插入其他操作。
4. `Safe.copyLabel` 核对新存储的创建者标识。`Safe.fresh` 证明其与此前所有存储分离。
   `Safe.values` 核对每次读取快照。

`DLPack.Lifetime.check_iff` 证明 `check ts = none ↔ SafeBatch ts`。
反向证明在每个事件处拆分轨迹，用公开性质证明该步合法且最终清理完整。
因此，19 种首错诊断都能反驳 `SafeBatch`。
[Lean 回归测试](../tests/Lifetime.lean)还直接利用各项性质反证。
例如，`[release, destroy false]` 恰有一次回调，也没有尚存的借用，
但回调发生时未改名的胶囊仍然存在，违反了 `Safe.cause`。

定理从解码后的观测数据开始，要求串行完整记录、句柄与存储标识准确、整个数组共享或独立复制，
没有写入和未记录的持有者。定理不认证记录来源，不保证 C 函数确实释放了内存，也不涵盖异步回调、
设备流、并发访问、部分重叠、接收后失败或任意外部胶囊。

## 复采 CPU 记录

在 Linux 上准备 CPython 3.13、匹配的开发头文件及支持 C11 的 `cc`。
本次实测使用 CPython 3.13.2、GCC 11.5 和 NumPy 2.2.3。

```sh
python3.13 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-numpy.txt
out=$(mktemp -d)
.venv/bin/python tools/capture_lifetime.py --out "$out"
for f in numpy.json numpy-alt.json numpy-bad.json; do
  cmp "$out/$f" "examples/lifetime/$f"
done
PYTHON=.venv/bin/python scripts/check.sh --numpy
```

[本地 C 生产者](../tools/lifetime_producer.c)拥有一块对齐分配的缓冲区。
胶囊析构函数记录当时的胶囊名称，非空托管张量回调记录调用并释放缓冲区。
[Python 采集器](../tools/capture_lifetime.py)通过 `np.from_dlpack(copy=False)` 接收，
核对指针是否一致，使用 `np.shares_memory` 比较存活数组。原生地址仅在进程内使用。
每份文件还包含一次未消费即销毁和一次 NumPy 在接收前拒绝 bfloat16 的实际执行。

[480 次运行](../tests/lifetime_differential.py)覆盖四个句柄与一个胶囊的 120 种销毁顺序。
对于“视图、拷贝、视图”这条操作链，另测三个版本，每个版本都将一处视图操作改为拷贝或反向替换。
1,920 次读取中有 340 次发生在回调后，7,680 个实测整数全部匹配。
内核核对 120 次通过和 360 次拒绝。
[离线对照](../tests/lifetime_model.py)用独立的可变句柄表，
在 16,105 条短轨迹以及 2,772 条实测轨迹和单事件变体上核对全部 19 种首错诊断。
