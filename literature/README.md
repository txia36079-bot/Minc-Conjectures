# 文献与问题清单

[研究项目](../research/README.md) · [Minc 原题索引](https://yair-lavi.com/mincs-list/) · [C24 论文](../paper/main.pdf)

以下文件记录检索时点的公开材料。问题页、预印本、代码仓库和正式发表论文的核验状态各异。请以链接中的原文和具体版本为准。研究稿的候选结论另列在研究目录，避免将其混入早先的文献状态。

| 材料 | 内容与时间 |
| --- | --- |
| [21 项逐题进展](progress.md) | 2026 年 12 月 20 日的整理，按清单中的 13 个 Problem 与 8 个 Conjecture 分别编号，列出已有参数范围和缺口。 |
| [开放题清单与相关进展](open-list.md) | 2026 年 12 月 19 日的状态记录，列出清单版本、题目变化以及部分结果。 |
| [Davis 公开项目的相关稿件](related-work.md) | 按题号索引特定版本的公开稿件、证明和计算材料，便于追溯所用结论。 |
| [行列和大于阶数时的取整问题](rounding-zh.pdf) | 前两页为文献核查，后两页为有条件的推导。[LaTeX](rounding-zh.tex) · [BibTeX](rounding.bib) |

## 从原文进入

- [Tian Xia, Minc’s Conjecture 24 for Large Degrees](https://doi.org/10.5281/zenodo.25396604) 给出大度数的零一性和稀疏改行下降。仓库原有的 [Lean 核验入口](../lean/Minc.lean) 对应这两个量词。
- [Friedland、Krop 与 Markström，On the Number of Matchings in Regular Graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r110/pdf/) 讨论正则图上的匹配计数。留意部分匹配数、完美匹配数、有限阶最小值与指数率间的差别。
- [Csikvári，Matchings in vertex-transitive bipartite graphs](https://arxiv.org/abs/1407.5409) 提供交替路恒等式和顶点传递情形的背景。
- [Greenhill、Hasheminezhad、Iliffe 与 McKay，Theorem 4.5](https://arxiv.org/abs/2601.04822) 是 C6 联合重分配稿所用的正则零一矩阵期望估计。

C 和 P 是清单中的题目类型。是否已完整解决需另外核实原题的量词和现有证明的覆盖范围。
