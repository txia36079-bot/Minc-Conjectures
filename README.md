# Minc 猜想与正则二分图的匹配

[English](README.en.md) · [Lean 工程 ZIP](research/c24/minc24-lean.zip?raw=true) · [C24 英文论文](paper/main.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25396604) · [研究项目与结论](research/README.md) · [文献索引](literature/README.md) · [复现说明](tools/README.md)

给定每行每列的和，什么样的非负整数矩阵能让 permanent 最小？把矩阵看成二分多重图的邻接矩阵，这个问题等价于在固定正则度数下最小化完美匹配数。项目从 Minc 第 24 猜想出发，研究重边、部分匹配、对称设计和相邻度数之间的关系。

**C6 研究进展**　[正补齐与逐补匹配比较](research/c6/flow/minc6-flow-zh.pdf) 提出 $n=k^3$ 时两个匹配大小的正下界，并给出充分大阶下从任意极小元出发、保留全部旧边的扩张论证。[假设与复核范围](research/c6/flow/README.md) · [有理数测试](research/c6/flow/verify.py)。该稿为候选证明，尚未形式化。

## C24 的大度数定理

Tian Xia 的 [Minc’s Conjecture 24 for Large Degrees](paper/main.pdf) 给出两个结论。设 $A$ 是 $n$ 阶非负整数矩阵，每行每列的和均为 $k$，且 $n\ge k$。

- 当 $k$ 充分大时，**每个 permanent 极小元都是零一矩阵**。阈值与 $n$ 无关。
- 对任意固定正整数 $q$，当 $k\ge K(q)$ 时，每个含重边的 $A$ 都有一个同行列和的整数矩阵 $A'$，满足

$$
\operatorname{per} A'<\operatorname{per} A,\qquad
q\,\#\{i:A'_i\ne A_i\}\le k.
$$

[Lean 源码](lean/) · [主定理](lean/PBFinish.lean) · [命题定义](lean/Model.lean) · [公理检查](lean/Minc.lean) · [Lean 分模块导读](research/c24/lean.md)

**形式化范围**　Lean 入口为 `Minc.concise_main`，结论是 `SparseDescent ∧ LargeDegree`。它给出阈值的存在性。下面的显式常数、推广和其他猜想分别有自己的假设与核查状态。

## 研究项目

| 方向 | 研究问题和目前范围 | 材料与状态 |
| --- | --- | --- |
| [C24 的定量化与小度数](research/c24/README.md) | $k\ge 10^{16}$ 的候选充分条件，三正则极小元的收缩归约 | [定量稿](research/c24/quantitative/minc-mixed.pdf) · [三正则札记](research/c24/cubic/README.md) |
| [部分匹配](research/partial-matchings/README.md) | 同时处理 $n\ge k\ge K$ 与 $2\le r\le n$，并单列近完美匹配的零格选择 | [中文](research/partial-matchings/partial-matchings-zh.pdf) · [English](research/partial-matchings/partial-matchings-en.pdf) · 候选证明 |
| [任意阶的整数取整](research/rounding/README.md) | 允许 $k>n$，研究极小元的条目能否限制在 $\lfloor k/n\rfloor$ 和 $\lceil k/n\rceil$ | [中文](research/rounding/permanent-rounding-zh.pdf) · [English](research/rounding/permanent-rounding-en.pdf) · 候选证明 |
| [C5 · Ryser 对称设计](research/c5/README.md) | 当同参数设计存在时，大度数下每个极小元是否都是设计 | [列递推](research/c5/direct/minc5-direct-zh.pdf) · [有条件的显式界](research/c5/explicit/minc5-explicit-zh.pdf) |
| [C6 · 相邻度数](research/c6/README.md) | 固定 $D>1$，在 $k<n\le k^D$ 下比较每个合法补匹配。更稀疏时用平均法证明存在性 | [正补齐稿](research/c6/flow/minc6-flow-zh.pdf) · [四份稿件与勘误](research/c6/README.md) |
| [P8、C20、C34 与相关问题](research/scope/README.md) | 正则矩阵在谱隙等条件下的路径单调性、弦界和 Gram 矩阵比较 | [研究札记](research/scope/minc-scope-zh.pdf) · 限定子类 |

[研究索引](research/README.md) 列出各稿的依赖、适用范围与遗留问题。[外部文献](literature/README.md) 按来源和检索日期另列。各研究稿接受独立复核，项目没有宣称完整解决 C5、C6 或 C24 的所有参数。

## 复现

Lean 4.19.0 [源码](lean/) 集中在一个目录，根目录的 [Lake 配置](lakefile.toml) 保留原有模块名。Mathlib 版本由 `lake-manifest.json` 固定。安装 elan 和 Git 后，在根目录执行

```sh
lake exe cache get Mathlib.Analysis.Complex.Polynomial.Basic
lake build
lake env lean lean/Minc.lean
```

用 Python 3.11 或更高版本运行研究稿的有限样例和恒等式检查

```sh
python3 tools/check.py
python3 tools/check.py --project c6 --all
```

[完整检查、可选依赖和 PDF 构建](tools/README.md) 包括运行全部项目和重算 24 组积分证书的方法。数值与符号检查只覆盖脚本所列的断言。

## 稿件与引用

原论文和 Lean 证明内容沿用 [C24 版本](https://github.com/txia36079-bot/Minc-Conjectures/tree/5bc2e11b9e102bd6da44ca511f4c440abf16df04)。新增的研究推导、文献整理与检查代码包含 AI 辅助工作。引用时请注明具体稿件、章节和提交版本，并区分已形式化命题、候选证明与外部结果。
