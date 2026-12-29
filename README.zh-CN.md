# Lean DLPack · DLPack 张量视图

[English](README.md) · [输入协议与前提](docs/protocol.md) · [定理导读](docs/proofs.md) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

验证 DLPack 张量从生产者到消费者的交接。Lean 核对形状、元素类型、字节偏移和步长，证明对应坐标何时读取相同地址，并在不一致时定位出错坐标。

[复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-dlpack)

## 证明边界

- [边界检查](DLPack/Descriptor.lean)对所支持的描述符给出充要判据，覆盖任意秩、负步长、零步长、向量元素、标量和空数组。访问越界时能给出合法的逻辑坐标及其越界的字节范围。
- [视图比较](DLPack/Compare.lean)只需核对非空视图的基址和长度大于 1 的各轴步长，即可推断所有读取地址的关系。支持[正反切片](DLPack/Slice.lean)及[任意轴置换](DLPack/Transpose.lean)。
- [胶囊模型](DLPack/Capsule.lean)支持两种析构顺序。合法前缀最多消费一次、回调一次。完整轨迹有非空析构回调时须调用一次，没有时调用零次。
- [CPU 生命周期](DLPack/Lifetime.lean)逐个跟踪借用、别名和拷贝产生的句柄。所有借用读取都发生在释放之前。唯一一次托管张量回调触发时，所有借用句柄均已丢弃。

[DLPack v1.4 头文件](https://github.com/dmlc/dlpack/blob/v1.4/include/dlpack/dlpack.h)描述了缓冲区布局，但没有给出实际分配长度。调用者需提供可信的共同基址和容量，并确认 CPU 设备及本机字节序。地址一致不保证写入安全，零步长等情况可能有别名。证明从已解码的元数据和[胶囊事件](https://dmlc.github.io/dlpack/latest/python_spec.html)开始，未验证原始指针、析构函数实现、设备流或并发执行。

## 复验真实 NumPy 交接

[记录](examples/numpy/transpose.json)同时保留了源数组、实际胶囊里的描述符和 NumPy 接收后的视图。
约定变换是 `source[1::2, 5::-2].T`。[反例](examples/numpy/stale.json)故意让生产者漏掉转置，
NumPy 忠实地接收了错误视图。两个 3 × 3 视图都从字节 22 开始，读取区间都是 [14, 72)。
在 `[1,0]` 处应读字节 **18**，胶囊和接收方却都指向字节 **46**。

```sh
lake build
p=examples/numpy
python3 tools/check_transfer.py --verify-lean "$p/transpose.lean" "$p/transpose.json"
python3 tools/check_transfer.py --verify-lean "$p/stale.lean" "$p/stale.json"  # 退出码 1
python3 tools/check_transfer.py --emit-lean "$p/transpose.json" > /tmp/Transfer.lean
```

该入口只需 Python 标准库及 Lean，支持全部四种模式。通过返回 0，证明拒绝返回 1，
输入错误、证书错配或证明重放失败返回 2。`--verify-lean` 对比含原始 JSON 摘要的整份证书，
只将重新生成的代码交给 Lean。即使只在 JSON 末尾加一个换行，旧证书也会被拒绝。

[Handoff.same_reads](DLPack/Handoff.lean)证明任意合法选取位置的三方地址相同，
每个字节在界内，且在任意共同内存快照上读取结果相同。
[Handoff.stale](examples/numpy/stale.lean)证明错误视图原样传到了接收方。
`Handoff.changed` 单独识别由传递造成的地址变化。
[记录器](tools/capture_numpy.py)只检查自己构造的 NumPy 固定样例，在交接前复制同一个版本化胶囊的元数据。
这里限定 DLPack 1.0、CPU 设备 0 和零拷贝，允许只读标志。
需要信任主机给出的共同分配区、记录结果、JSON 解析及外部摘要核对。内核从类型化描述符开始验证，
仅观察胶囊改名无法证明最终释放。

## 生产者何时可以释放缓冲区？

[C 生产者](tools/lifetime_producer.c)导出四个 16 位整数。NumPy 借用该数组，创建视图，再按要求复制。
生产者分别记录胶囊析构和托管张量的释放回调。[采集器](tools/capture_lifetime.py)用 NumPy 检查各数组的内存共享关系。

| 第一个胶囊，事件下标从 0 开始 | 释放回调下标 | 回调后读取次数 | 读错的整数个数 |
|---|---:|---:|---:|
| [正常复制，先丢弃胶囊](examples/lifetime/numpy.json) | 8 | 2 | 0 |
| [正常复制，最后丢弃胶囊](examples/lifetime/numpy-alt.json) | 7 | 2 | 0 |
| [适配器误用视图](examples/lifetime/numpy-bad.json) | 13 | 0 | 0 |

第三组实测中，借用持续到最后一个视图被丢弃。16 个实测整数全部一致，Lean 仍能定位第 2 号事件违反了独立拷贝约定，
并证明两者未分离。整个过程没有尝试非法读取。每份记录还包含一个未消费的胶囊，
以及一次 NumPy 在接收前拒绝 bfloat16 的实测。两者均由未改名的胶囊负责释放。

```sh
lake build
out=$(mktemp -d)
python3 -S tools/check_lifetime.py examples/lifetime/numpy.json --write "$out/Proof.lean"
python3 -S tools/check_lifetime.py examples/lifetime/numpy.json --verify "$out/Proof.lean"
python3 -S tools/check_lifetime.py examples/lifetime/numpy-bad.json  # 退出码 1，copy_aliases_parent
```

[离线工具](tools/check_lifetime.py)对每次判定进行 Lean 内核复验。通过、业务拒绝分别返回 0 和 1，
输入格式错误、证书错配或重放失败返回 2。[Lifetime.check_iff](DLPack/Lifetime.lean)证明检查通过与
`SafeBatch` 等价，因此 19 种业务拒绝均可给出 `¬ SafeBatch` 的证明。
即使胶囊从未被接收，唯一的回调也必须紧随未改名胶囊的析构。模型要求串行完整记录、可信的存储标识、
内容不变的完整数组、非空释放回调和同步清理。采集器、外部字节核对及原生代码的内存安全仍需信任。
详见[事件格式和复采步骤](docs/lifetime.zh-CN.md)。

## 遗漏转置

**两个张量都能放进 18 字节，怎么判断接收方拿到的是转置矩阵？**
对一个 3 × 3 的有符号 16 位整数矩阵，即使导出时漏掉转置，形状、存储空间和第一个元素仍然完全相同。验证器会指出一处可以手算的差异。

| 比较项 | 原矩阵 | 预期转置 | 错误导出 |
|---|---:|---:|---:|
| 步长，单位为元素 | (3, 1) | (1, 3) | (3, 1) |
| 覆盖全部读取的最小字节区间 | [0, 18) | [0, 18) | [0, 18) |
| 坐标 [1, 0] 的起始字节 | 6 | **2** | **6** |

## 先运行示例

安装 [Elan](https://github.com/leanprover/elan) 后即可构建。项目固定为 Lean 4.35.0，无额外 Lake 依赖。

```sh
lake build
.lake/build/bin/dlpack-check examples/square.json
# 预期退出码 1，坐标 [1,0] 的地址应为 2，实际为 6。
.lake/build/bin/dlpack-check examples/sliced-transpose.json
# 退出码 0，先选取两行、倒序隔列采样，再转置。
.lake/build/bin/dlpack-check examples/weights.json
# 退出码 0，四维 uint8 张量的目标坐标对应第 291 号字节。
```

| 模式 | 检查内容 | 示例 |
|---|---|---|
| `inspect` | 所有位置的读取是否都落在给定缓冲区内 | [倒序视图](examples/reverse.json)、[起点越界](examples/underflow.json) |
| `compare` | 切片和轴置换后，两个视图对每个逻辑坐标是否读取相同字节 | [正确变换](examples/sliced-transpose.json)、[漏做转置](examples/square.json) |
| `handoff` | 约定变换、版本化胶囊和独立接收视图是否一致 | [正确交接](examples/numpy/transpose.json)、[漏掉转置](examples/numpy/stale.json) |
| `capsule` | 单个胶囊的所有权转移和回调顺序是否满足模型要求 | [正常接收](examples/adopted.json)、[重复回调](examples/duplicate-release.json) |

可传入一个 JSON 文件，也可以从标准输入逐行读取 JSON。正常通过、模型拒绝和输入错误的退出码分别为 0、1、2。多行取最大退出码。

## 对自己的数据生成和重放 Lean 证明

```sh
.lake/build/bin/dlpack-check --emit-lean examples/square.json | lake env lean --stdin
.lake/build/bin/dlpack-check --emit-lean examples/sliced-transpose.json | lake env lean --stdin
```

第一份证书证明同一合法坐标对应两个不同的地址。第二份证明切片转置后每个位置都与源视图对应。原生导出器还支持 `inspect`、`handoff` 和 `capsule`。收到外部证书时请使用 `tools/check_transfer.py --verify-lean` 绑定原始字节。直接运行外来的 Lean 文件会略过原始输入检查，也可能执行其中的任意命令。


## 本地复核

```sh
scripts/check.sh
python3.13 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-numpy.txt
PYTHON=.venv/bin/python scripts/check.sh --numpy  # 需要 Linux、cc 和 CPython 头文件
.venv/bin/python tools/capture_numpy.py | cmp - examples/numpy/transpose.json
.venv/bin/python tools/capture_numpy.py --stale | cmp - examples/numpy/stale.json
```

基础检查依赖 Lean 及 Python 3.10 以上版本。它审计公理、运行 `leanchecker` 并核对 5,253 组边界、3,366 组视图变换和 15,624 组短事件轨迹配置。可选的 NumPy 2.2.3 检查实际导出及接收 910 个胶囊，覆盖 14 种数据类型、10,780 个地址。检查会观察胶囊改名及 NumPy 接收的视图，不会拦截或调用原生析构回调。

[版本化胶囊测试](tests/handoff_differential.py)另测 56 次真实传递，其中 28 次正确、28 次故意漏转置，
覆盖只读与可写来源。逐项核对 504 对地址并重放全部 56 份证明。即使布尔数组的 9 个值全是 `True`，
也能检出其中 6 个地址错误。详见[交接协议](docs/protocol.md#handoff)和[证明导读](docs/proofs.md#5-follow-the-same-capsule)。

[生命周期实测](tests/lifetime_differential.py)遍历四个数组句柄与一个胶囊的全部 120 种销毁顺序，
每种顺序测试四个适配器版本。内核复验 480 次 NumPy 执行，含 360 次故障注入，7,680 个实测整数均一致。
[独立离线模型](tests/lifetime_model.py)另对照 16,105 条短轨迹与 2,772 条实测轨迹及其变体，
核对首个失败事件的位置和具体原因。
