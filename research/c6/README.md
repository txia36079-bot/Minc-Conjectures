# C6 · 相邻度数与补匹配

[原问题](https://yair-lavi.com/mincs-list/conjecture-6/) · [研究索引](../README.md) · [检查与复现](../../tools/README.md)

设 $\mathcal S_{n,k}$ 为 $n$ 阶 $k$ 正则零一矩阵。写

$$
p(A)=\frac{\operatorname{per}A}{k^n},\qquad
m(n,k)=\min_{A\in\mathcal S_{n,k}} p(A),\qquad
\mathcal Q(A)=\{Q\le J-A: Q\text{ is a permutation matrix}\}.
$$

**相邻最小值比较**允许两端的极小矩阵分别选择。**补匹配扩张 (E)** 则固定每一个给定的极小元 $A$，要求存在 $Q\in\mathcal Q(A)$ 使 $p(A+Q)<p(A)$，此处 $A+Q$ 按度数 $k+1$ 归一化。扩张若成立，就有 $m(n,k+1)\le p(A+Q)<m(n,k)$。

## 正补齐与逐补匹配比较

[新稿 PDF](flow/minc6-flow-zh.pdf) · [证明导读](flow/README.md) · [LaTeX](flow/flow.tex) · [有理数测试](flow/verify.py) · [运行记录](flow/results.txt)

这份候选证明采用 C24 论文的大度数定理和局部估计，尚待独立审读。第 14 节和附录处理不同的量词。

- **每个合法补匹配**　固定 $D>1$，当 $k\to\infty$ 且 $k<n\le k^D$ 时，定理 2 对每个极小元和每个 $Q\in\mathcal Q(A)$ 给出

$$
\log\frac{p(A+Q)}{p(A)}
=-\frac{n}{2k(k+1)}
+O_D\left(\frac{n\log^3(2k)}{k^{9/4}}\right).
$$

- **至少一个合法补匹配**　附录对 $n>k^7$ 的稀疏区域估计均值，与定理 2 合并可推出所有充分大阶、所有 $1\le k<n$ 的扩张命题 (E)。尚未给出有效阶数阈值，仍有有限小阶未处理。

这些结果尚未经过 Lean 形式化。定理 1 的两个正下界和前稿勘误见下文。

## 前三份稿件

1. [相邻度数比较](adjacent/minc6-review-zh.pdf)（[源码](adjacent/README.md)）提出，当 $k\to\infty$ 时对 $n\ge k+1$ 一致有

$$
\log\frac{m(n,k+1)}{m(n,k)}
=-(1+o(1))\frac{n}{2k(k+1)}.
$$

   这份候选证明依赖 C24。它给出充分大阶的相邻最小值比较，仍需独立审读，阈值以下未完全处理。

2. [保留旧边的扩张](extension/minc6-extension-zh.pdf)（[源码与证书](extension/README.md)）讨论稠密区、小余度数与固定度数。保留补匹配的禁位约束，使用余子式展开和积分比较。
3. [多行联合重分配](pooling/minc6-pooling-zh.pdf)（[源码与程序](pooling/README.md)）用部分匹配熵、短圈、交替路和列方程推进中间范围。第 14 节起考察空位补齐。

## 前三稿的适用范围

默认 $1\le k<n$。下表中的“任意起点”允许 $A$ 不是极小元。“均值”均指补图完美匹配上的均匀分布。

| 条件 | 起点和结论 | 位置 |
| --- | --- | --- |
| $k\ge3n/4$ | 任意起点、每个合法 $Q$ 均下降 | 扩张稿第 2 至 5 节 |
| $1\le n-k\le4$ 或 $k\in\{1,2\}$ | 每个极小元均存在下降的 $Q$ | 扩张稿第 1、6 至 8 节 |
| $k\to\infty$ 且 $n=o(k^{5/2})$ | 每个极小元、每个合法 $Q$ 均下降。采用 C24 | 联合重分配稿定理 A |
| $n\to\infty$ 且 $\liminf n/(k^4\log n)>1$，$k\ge2$ | 每个极小元的均值下降 | 定理 B |
| $n\ge10^5 k^6$，$k\ge2$ | 每个极小元的均值下降，常数显式 | 第 10a 节 |
| $\gamma=1-\sigma_2(A/k)>0$，$k\to\infty$，$\log n=o(\gamma k^{1/8})$ | 任意起点，用一次最小费用指派选取 $Q$ | 定理 C |
| 每个匹配大小均满足式 (26)，例如左右两侧分别传递 | 在 C24 的输入下，所有充分大阶的此类极小元均有下降的 $Q$ | 第 14 至 14b 节 |

定理 A 对 $n=k^2$ 预言每个合法扩张的归一化比值趋于 $e^{-1/2}$。定理 B 保证均值严格下降，不能据此断言每个补匹配都下降。

## 两个匹配大小的补齐量与勘误

联合重分配稿第 14c 节把中间范围的扩张问题归约到两个匹配大小。取 $n=k^3$，令 $p_*=k/(k+1)$、$d=1/(4k^{3/2})$，只考察

$$
\ell_-=\lfloor n(p_*-d)\rfloor,\qquad
\ell_+=\lceil n(p_*+d)\rceil.
$$

对每个大小，记 $a_v$ 为均匀匹配不覆盖顶点 $v$ 的概率，在旧边上求 $\sum_{e\ni v}\tau_e=a_v$ 的最小欧氏范数实数解。第 14c 节给出充分条件，两个解的每个坐标均至少为 $-1/(110k\log k)$。这里已修正初稿式 (29) 分母漏写的因子 $k$。原稿本身只给出这个充分条件。

[正补齐稿](flow/minc6-flow-zh.pdf) 第 13 节对这两个大小给出了更强的候选估计

$$
\tau_e^{(\ell_\pm)}
=\frac{1-\ell_\pm/n}{k}
+O\left(\frac{\log^9(2k)}{k^{9/4}}\right)
=\frac{1+o(1)}{k^2}.
$$

因此在 $k$ 充分大时，两点的最小补齐量均至少为 $1/(2k^2)$。逐补匹配比较直接通过路径积分得到，不依赖第 14c 节判据。

[空位补齐算例](pooling/filling.py) · [指派算法](pooling/assignment.py) · [积分证书记录](extension/integral-results.txt)
