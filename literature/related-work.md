# Davis 仓库中的 Minc 问题清单

2026 年 12 月 19 日核对。C 表示猜想，P 表示问题，两个系列分别编号。这里的 Davis 仓库指 Cinna Davis 与其披露的 AI 协作项目。结论按公开文本转述，未逐篇独立复证或重跑 Lean。只据不同仓库的公开材料不能判断谁先发现了一项未发表的结果。

**读法**　题号链接到 [Yair Lavi 的清单](https://yair-lavi.com/mincs-list/) 中的原题，文末链接到相应论证。下列 24 个条目取自 [11 月 20 日启动的研究项目](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/README.md)。另列此前已在清单中更新状态的 C27 和与 C3 有关的 Malek 推广。讨论串中的其他投稿人没有统一计入。

记 $d_n=n!/n^n$，$U_n$ 为每格等于 $1/n$ 的矩阵，$J$ 为全一矩阵。正密度指对任意预先固定的 $\varepsilon>0$，存在依赖于它的阶数阈值，且 $k\ge\varepsilon n$。

## 一　清单直接采纳的两项

### [C27](https://yair-lavi.com/mincs-list/conjecture-27/)　Németh–Seberry–Shu 猜想的反例

设 $V(p)$ 是所有 $p$ 阶零一循环矩阵取得的不同积和式值的个数。对充分大素数 $p$ 有 $V(p)\ge c p^2$，推翻 $O(p)$ 猜想。这里允许行和变化。Lavi 报告独立审读未发现缺口，仓库列出了二次下界的 Lean 定理。

[证明](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/nemeth-seberry-shu/PROOF.md) · [Lean 覆盖范围](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/nemeth-seberry-shu/FORMALIZATION.md)

### [P18](https://yair-lavi.com/mincs-list/problem-18/)　积和式复合矩阵的 Perron 根

对任意非负有理方阵及 $0\le k\le n$，在不显式构造 $\binom nk$ 阶复合矩阵的情况下，以全多项式时间随机近似方案估计其谱半径。零值能确切判定。Lavi 将此题列作已解决并报告独立审读。仓库保留了“随机近似版本”的限定。其 12 月 18 日的 Lean 报告只覆盖部分论证。

[算法与证明](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/perron-root-permanental-compounds/proof.md) · [Lean 范围与剩余依赖](https://github.com/1337isnot1337/solved-conjectures/issues/140#issuecomment-7837310878)

## 二　正则零一矩阵和整数矩阵

### [C5](https://yair-lavi.com/mincs-list/conjecture-5/)　Ryser 对称设计猜想

在正密度范围，若对称 $(n,k,\lambda)$ 设计存在，笔记主张每个设计的积和式都严格小于任何同阶同度非设计矩阵的积和式。这允许不同设计之间的数值不同。没有覆盖 $k/n\to0$ 的一般情形。

[研究笔记](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/ryser_positive_density.md) · [补设计情形](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/ryser_complementary_designs.md)

### [C6](https://yair-lavi.com/mincs-list/conjecture-6/)　归一化极小值的严格单调性

令 $m(n,k)=\min\operatorname{per}(A/k)$，其中 $A$ 是行列和为 $k$ 的 $n$ 阶零一矩阵。笔记给出正密度下的一致渐近式，另有一篇给出稀疏区的比较充分条件。稀疏区与正密度之间仍留有空档。

$$\frac{m(n,k)-m(n,k+1)}{d_n}=\frac{n}{2k(k+1)}\left(\exp\!\left(\frac{n-k}{2k}\right)+o(1)\right),\qquad \varepsilon n\le k<n.$$

[正密度公式](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/positive_density_minimum.md) · [其余度数比较](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/degree_comparisons.md)

### [C24](https://yair-lavi.com/mincs-list/conjecture-24/)　整数极小值的零一性

正密度且 $k\le n$ 时，笔记主张每个整数极小者都是零一矩阵。其论证先排除单格占一行固定比例的情形，再做离散交换。没有覆盖任意 $k\to\infty$，也没有陈述 $k>n$ 的相邻整数取整。讨论串中的 $k=n-1$ 全阶证明来自 Mani 与 Mittal。

[排除大格](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/positive_density_integrality.md) · [余子式与交换](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/diffuse_integrality.md) · [Mani 与 Mittal 的原稿](https://hexagonmath.org/2612.02252v1)

### [P3](https://yair-lavi.com/mincs-list/problem-3/)　三正则矩阵的取值集合

每个 $n\ge9$ 都构造出连续 $2^{\lfloor(n-9)/6\rfloor}$ 个整数值，均可由连通简单三正则二分图实现。另有模任意整数的覆盖结果。完整取值集合仍待确定。

[连续区间](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/cubic-spectrum/consecutive_values.md) · [模数覆盖](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/cubic-spectrum/modular_spectrum.md)

### [P4](https://yair-lavi.com/mincs-list/problem-4/)　当度数不能整除阶数时的最大值

对于任意 $k\ge2$，最大化矩阵至多有 $4k^2(k+1)(2k+1)$ 行落在 $K_{k,k}$ 分量之外。另有稠密区最大值数量级和补图四圈计数公式。

[分量界](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/maximum_core.md) · [稠密区](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/dense_maxima.md) · [补图](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/complement_matching_moments.md)

### [P11](https://yair-lavi.com/mincs-list/problem-11/)　严格低于所有同度循环矩阵

正密度设计结论推出，若 $n=4^m$ 且 $m$ 充分大，则 $k=(n\pm\sqrt n)/2$ 两支都存在积和式严格小于所有同阶同度零一循环矩阵的例子。

[笔记末节](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/ryser_positive_density.md)

### [P12](https://yair-lavi.com/mincs-list/problem-12/)　严格高于所有同度循环矩阵

对充分大的素数阶 $n$，所有 $2\le k\le n-2$ 都存在超过所有同阶同度零一循环矩阵的例子。另有部分合数阶结果。

[素数阶](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/prime_circulant_maxima.md) · [稠密区](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/dense_maxima.md) · [接近整数比](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/integer_density_transition.md)

## 三　双随机矩阵与子积和式

### [C20](https://yair-lavi.com/mincs-list/conjecture-20/)　Gyires 比值不等式

对双随机矩阵 $A$，满足以下任一条件即可得到 $\operatorname{per}(A)^2\ge d_n\operatorname{per}(AA^T)$ 及转置版本，从而得到原不等式。三个条件为秩至多 2、$\sum a_{ij}^3\le c\sum a_{ij}^2$（某绝对常数 $c>0$）、$\|A-U_n\|_{\rm op}\le1/2$。第二个条件特别覆盖所有充分大度数的简单正则二分图的归一化双邻接矩阵，允许 $k/n\to0$。

[三类充分条件](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/gyires-rank-two/README.md)

### [C34](https://yair-lavi.com/mincs-list/conjecture-34/)　Lih–Wang 不等式

对充分大阶的所有双随机矩阵，笔记给出从 $U_n$ 到 $A$ 的前半段弦不等式。另给出任意 $n\ge3$、$0\le t\le1/32$ 的较强形式 $\operatorname{per}((1-t)U_n+tA)\le d_n^{1-t}\operatorname{per}(A)^t$。

[大阶](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/weighted-matching/eventual_weighted_chord.md) · [全阶短区间](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/finite-chord/README.md)

### [C44](https://yair-lavi.com/mincs-list/conjecture-44/)　零对角双随机矩阵的极小值

Davis 给出 $n\ge2\times10^{13}$ 的唯一极小者 $(J-I)/(n-1)$。Lavi 后来给出全阶证明，并注明用到了 Davis 笔记中的中心化高斯表示。

[大阶证法](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/nov20-independent/inequalities/explicit_eventual_zero_diagonal.md) · [Lavi 的全阶证明](https://yair-lavi.com/publications/zero-diagonal-permanent-minimum/)

### [P8](https://yair-lavi.com/mincs-list/problem-8/)　向边界移动时的单调性

对每个 $r\ge1$，可取三正则零一矩阵 $G$，使 $\operatorname{per}((1-t)U_n+tG/3)$ 在开区间中至少有 $r$ 个严格局部极大值和 $r$ 个严格局部极小值。另有固定矩阵充分多次均匀复制后的正面结果。

[振荡构造](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/boundary_endpoint_obstruction/oscillations.md) · [复制矩阵](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/boundary_endpoint_obstruction/uniform_clones.md)

### [P13](https://yair-lavi.com/mincs-list/problem-13/)　实矩阵的 van der Waerden 半径

实矩阵允许负项。Davis 先给出统一半径下界 $1/1000$，并给出 $\limsup b(n)\le1$。后续对行列和为零、$\|X\|_F\le1$ 且各格绝对值至多某个绝对小常数的 $X$，给出 $\operatorname{per}(U_n+X)/d_n\ge1+\|X\|_F^2/400$。去掉格值条件后，不能由此推出一般半径趋于 1。

[带格值条件的半径 1](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/real-van-der-waerden-radius/README.md) · [秩二情形](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/real-radius/signed_rank_two_unit_ball.md)

### [P14](https://yair-lavi.com/mincs-list/problem-14/)　有内部极小者的支撑矩阵

对 Pula–Song–Wanless 的分块支撑 $V_{m,n}=\left(\begin{smallmatrix}I_n&J\\J&J\end{smallmatrix}\right)$，右下块为 $m$ 阶。仓库给出候选完整阈值 $n<m+\sqrt m$，并在另一侧给出唯一极小者。这是一族支撑的分类。

[结论与前人成果](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/pula-song-wanless/README.md) · [候选证明](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/pula-song-wanless/proof.md)

### [P15](https://yair-lavi.com/mincs-list/problem-15/)　重心为极小者的支撑矩阵

同一支撑族在 $n>1$ 时均无重心极小性。仓库明确说明这部分已有前人成果。另研究了部分对角支撑族。P14、P15 的一般分类均未由此得到。

[原有结果与新方向](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/pula-song-wanless/README.md) · [部分对角支撑](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/partial_diagonal_nonbarycentric.md)

### [C3](https://yair-lavi.com/mincs-list/conjecture-3/)　相关的 Malek 推广

记 $\sigma_j(A)$ 为所有 $j$ 阶子积和式之和。仓库提出全参数证明 $\sigma_j(A)\ge\sigma_j((J-A)/(n-1))$，适用于 $n\ge2$ 的双随机矩阵，含等号分类。原始全阶积和式端点在此前已有证明。此条作为命名推广单列。

[范围与来源](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/malek-subpermanent/README.md) · [候选证明](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/malek-subpermanent/proof.md)

## 四　分块、群作用、符号矩阵与计算

### [C9](https://yair-lavi.com/mincs-list/conjecture-9/)　Marcus 分块积和式不等式

若半正定 Hermitian 分块矩阵 $A$ 的每个对角块都是对角矩阵，块大小 $k\ge2$，置 $G_{ij}=\operatorname{per} A_{ij}$，则笔记给出 $\operatorname{per} A\ge\operatorname{per}(|G|)\ge\operatorname{per}G$，绝对值逐项取。对角块内的正交性仍是限制。

[研究笔记](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/marcus-interpolation/README.md)

### [C30](https://yair-lavi.com/mincs-list/conjecture-30/)　Chollet 猜想

Davis 给出了特殊情形，包括非对角元模至多 $10^{-32}$ 的复相关矩阵。仓库关闭此题时列出了 Zhouding Liu 和 Teng Zhang 的外部全阶证明报告。

[局部结论](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/orbit-bounds/uniform_coherence.md) · [归属说明](https://github.com/1337isnot1337/solved-conjectures/issues/49#issuecomment-7633119198)

### [C36](https://yair-lavi.com/mincs-list/conjecture-36/)　Kräuter 的符号矩阵最小正积和式

对成对重复行、平移离散立方体等构造方法给出限制。原题要求每阶都能取到给定整除下界，排除一些构造不足以判定原题。

[重复行构造](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/c36_paired_row_divisibility.md) · [平移构造](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/krauter-binary/README.md)

### [C42](https://yair-lavi.com/mincs-list/conjecture-42/)　Lieb 积和式支配猜想

处理了阿贝尔子群，以及在各轨道上的诱导作用均正则的子群。另有充分大次数时除交错群与对称群之外的本原置换群结果。前一类笔记说明可从已有不等式直接推出。

[轨道上的正则作用](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/abelian-dominance.md) · [本原群](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/orbit-bounds/primitive_dominance.md)

### [P1](https://yair-lavi.com/mincs-list/problem-1/)　酉轨道上的最大积和式

固定 $n\ge4$，当谱为 $(1,b,0,\ldots,0)$ 且 $b>0$ 充分小时给出极大值公式。一般谱的最大化问题仍未解决。

[两个不等的正特征值](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/orbit-bounds/two_unequal_eigenvalues.md) · [接近标量阵的展开](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/unitary_orbit_quartic_germ.md)

### [P2](https://yair-lavi.com/mincs-list/problem-2/)　一次特征标的积和式支配

除 C42 的群作用情形外，对任意传递群和秩为 $r$ 的半正定 Hermitian 矩阵，给出 $256r\le\sqrt n$ 时的结果。

[传递群低秩情形](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/intransitive/transitive_rank.md)

### [P5](https://yair-lavi.com/mincs-list/problem-5/)　Hadamard 矩阵的积和式能否为零

若 $H$ 为阶数大于 2 的实 Hadamard 矩阵，$G_{ij}$ 表示删去第 $i$ 行第 $j$ 列所得的积和式，则 $G\equiv(\operatorname{per}H)H\pmod3$。另有若干特殊构造族的非零结果。

[模 3 公式](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/wang_ternary_cofactors.md) · [编码构造族](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/hadamard_arbitrary_order_codes.md)

### [P7](https://yair-lavi.com/mincs-list/problem-7/)　积和式与行列式绝对值相等的符号矩阵

对有限多个全阶矩阵族，若每族的积和式和行列式均满足常系数线性递推，则它们不能覆盖所有充分大的非梅森数阶。只排除了这一构造路线。

[研究笔记](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/cfinite_obstruction.md)

### [P17](https://yair-lavi.com/mincs-list/problem-17/)　积和式复合矩阵的特征多项式

令 $N=\binom nk$。对整数矩阵、任意 $k$ 和 $b=o(n)$，笔记给出用期望 $N^2 2^{o(n)}$ 次位运算计算特征多项式全部系数模 $2^b$ 的算法。这里有精度限制，与 P18 的谱半径近似是两个问题。

[研究笔记](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/compound-precision/growing_precision.md)

---

本索引依据 [Lavi 总表](https://yair-lavi.com/mincs-list/)、[Davis 项目讨论串](https://github.com/1337isnot1337/solved-conjectures/issues/139)、[成果目录](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/CONTENTS.md) 和研究分支原文。Lavi 总表标注的更新日为 2026 年 12 月 14 日。研究分支的早期进度表保留了当时的计数口径，P18 的随机近似算法在 Lavi 网站上被列为已解决，C27 在该轮研究开始前已被单列。
