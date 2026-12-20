# Minc 猜想 24 的大度数情形

[英文修订稿 PDF](../../paper/main.pdf) · [LaTeX 源码及修订说明](../../paper/README.md) · [主定理](../../lean/PBFinish.lean) · [下载 Lean 工程](minc24-lean.zip?raw=true)

本工程形式化精简稿《Minc’s Conjecture 24 for Large Degrees》定理 1.1 的两个结论。形式化对应的两个命题由 `Model.lean` 给出。没有形式化显式常数版的具体阈值。

## 复现

[全部 Lean 源文件](../../lean/) 位于同一目录。[Lake 库配置](../../lakefile.toml) 用 `srcDir = "lean"` 指定源码路径，模块名和导入关系保持原样。核验从 [Minc.lean](../../lean/Minc.lean) 开始，主命题见 [Model.lean](../../lean/Model.lean)。

使用 Lean 4.19.0 和 Mathlib v4.19.0。工具链由 `lean-toolchain` 指定，`lake-manifest.json` 锁定 Mathlib 提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b` 及其传递依赖。安装 elan 和 Git 后，在仓库根目录运行以下命令。

```sh
lake exe cache get Mathlib.Analysis.Complex.Polynomial.Basic
lake build
lake env lean lean/Minc.lean
```

第一步只用于加速。缓存服务不可访问时可以跳过，由 Lake 从源码构建依赖。首次运行需要联网获取依赖。在资源有限的机器上可设置 `LEAN_NUM_THREADS=2`。

## 核验入口

`Minc.lean` 检查以下类型并输出公理依赖。

```lean
#check Minc.concise_main
#print axioms Minc.PB.representation
#print axioms Minc.analytic_cases
#print axioms Minc.concise_main

example : Minc.SparseDescent ∧ Minc.LargeDegree := Minc.concise_main
```

主定理定义在 `PBFinish.lean`。核验时应只出现 Lean 标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。工程中保留了分阶段的条件性归约引理。请以 `Minc.concise_main` 为准。

## 命题与量词

`Model.lean` 以 `Fin n → Fin n → Nat` 表示矩阵，`Regular A k` 要求每行和每列的和都为 k。`per` 逐行展开，每次删除已选列，空矩阵的永久积为 1。`Simple` 要求每个条目至多为 1。

* `SparseDescent` 对任意正整数 q 给出仅依赖 q 的阈值 K。对所有 n ≥ k ≥ K 和所有非简单正则矩阵 A，存在同行列和矩阵 B，使永久积严格下降，且 q 乘以改动行数至多为 k。这给出一致的 o(k) 行数界。由于未改动行保持不变，每列在改动行中的条目总和也保持不变。
* `LargeDegree` 给出统一的正整数阈值。对每个 n ≥ k ≥ K，所有永久积极小的正则矩阵均为零一矩阵。由第一项取 q = 1 可得此结论。

## 证明导读

1. `Local`、`Moves`、`Exchange` 处理局部极小性与交换。`Sampling`、`Shuffle`、`Redistribution`、`Descent` 把平均下降转化为整数重分。
2. `KernelPSD` 及相关模块处理余子式核的半正定性。`Microscopic`、`Localization`、`Compression`、`ExtremeDescent`、`Selection` 把局部极小反证所需的估计归约到两组行的下降。`Witness.lean` 中的归约引理为 `Minc.of_cases`。
3. `PathComplete`、`EndpointReduction` 和 `BinaryReduction` 依次处理平均路径、两组常值行及二元生成多项式。`PBCases` 汇总从 `PB.Representation` 到 `AnalyticCases` 的推理。
4. `PBBinary`、`PBPoly`、`PBSign` 把高斯整数网格的符号结论转到复系数多项式。`PBDense`、`PBUpper`、`PBRoots` 排除所有非实根和正实根，允许重根。`PBFinish` 调用 Mathlib 的复数代数闭性。`PBSplit`、`PBFactors`、`PBConvert`、`PBFromSplits` 给出倾斜后独立伯努利和的分布表示。
5. 概率估计采用另一条证明。令 f 为伯努利和的概率质量函数，V 为方差。倾斜使 f(ℓ) = f(ℓ+1) > 0。`PBLocal`、`PBVariance` 通过给定总和时的单项条件概率证明 (1 − f(ℓ−1)/f(ℓ))V ≤ 2，并给出 1 ≤ 1000(V+1)f(ℓ)²。`PBMGF` 控制逆倾斜的指数矩。`PBTilt`、`PBThreshold`、`CentralChoose` 和 `PBConcentration` 将其合并为严格下降估计。这里使用的是内部有效界，主定理只断言阈值存在。
