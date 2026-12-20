# Minc 清单中还开放的题目与 Cinna Davis 的工作

核对日期为 2026 年 12 月 19 日。[Yair Lavi 的总表](https://yair-lavi.com/mincs-list/) 标注更新至 12 月 14 日。该表收录 2026 年 7 月下旬仍开放的 34 题，包括 19 个猜想和 15 个问题。现在表中有 **8 个猜想、13 个问题仍开放**。早期已结题的历史条目另见 [Cheon 与 Wanless 的综述](https://doi.org/10.1016/j.laa.2005.02.030)。

下文按原题的完整参数范围判断。题号链至原题，正文链至论文、研究稿或讨论记录。清单可采纳预印本和公开证明。这里核对了陈述、范围和归属，未对各份证明逐式复证或重跑形式化工程。

## Davis 项目有哪些结果被总表算作结题？

- **[C27](https://yair-lavi.com/mincs-list/conjecture-27/) 已反驳。** 设 $V(p)$ 为素数阶 $p$ 的零一循环矩阵能取到的不同 permanent 值的个数。Davis 项目给出充分大素数上 $V(p)\ge c p^2$，否定 $O(p)$。这里行和可以变化。[证明](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/nemeth-seberry-shu/PROOF.md) · [Lean 覆盖范围](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/nemeth-seberry-shu/FORMALIZATION.md)。
- **[P18](https://yair-lavi.com/mincs-list/problem-18/) 已按随机近似算法口径解决。** 对非负有理输入，给出任意阶 permanent 复合矩阵的 Perron 根的全多项式时间随机近似方案，零值能确定判别。精确计算仍有不同的复杂度问题。[算法与证明](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/perron-root-permanental-compounds/proof.md) · [Lean 范围与剩余依赖](https://github.com/1337isnot1337/solved-conjectures/issues/140#issuecomment-7837310878)。

Lavi 在这两题的页面上都说明独立审读后未发现缺口。Davis 的 [11 月 20 日项目分工](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/minc/README.md) 列了 24 个当时的目标，含 P18，未含此前单列的 C27。[项目进度表](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/minc/NEXT.md) 对 P18 保留随机近似限定，另列两个附属猜想。文档不同的计数来自题目集合和完成标准的区别。

## 仍开放的 8 个猜想

以下 $n$ 是阶数，$k$ 是行列和。正密度表示对每个预先固定的 $\varepsilon>0$，在 $n$ 充分大且 $k\ge\varepsilon n$ 时成立，阈值可依赖 $\varepsilon$。

### [C5](https://yair-lavi.com/mincs-list/conjecture-5/)　Ryser 的对称设计猜想

当参数允许对称设计时，正则零一矩阵的 permanent 极小值能否由某个设计关联矩阵取得？总表记载已知到 $n=12$。其页面列出的首批未决参数是 $(13,4)$ 和 $(13,9)$。

**Davis 项目**　正密度下，笔记主张每个非设计矩阵都严格大于同参数的任一设计。$k/n\to0$ 时仍需新的论证。特别是射影平面满足 $n=k^2-k+1$，不被固定正密度覆盖。　[研究笔记](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/ryser_positive_density.md) · [补设计情形](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/ryser_complementary_designs.md)。

### [C6](https://yair-lavi.com/mincs-list/conjecture-6/)　归一化最小 permanent 的单调性

固定 $n$，令 $m(n,k)=\min_A\operatorname{per}(A/k)$，其中 $A$ 是 $k$ 正则零一矩阵。是否随 $k$ 递减？总表记载 $n\le11$，以及 $2\to3$、$3\to4$、$n-2\to n-1$ 等全阶比较。

**Davis 项目**　正密度有相邻差渐近式。另在 $k\to\infty$ 且 $\liminf\{n/[k(k+1)]-\log(n/k)\}>0$ 时得到严格下降。两条结果没有覆盖例如 $n=k^2$ 的整条序列。　[正密度公式](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/positive_density_minimum.md) · [其余度数比较](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/degree_comparisons.md)。

### [C9](https://yair-lavi.com/mincs-list/conjecture-9/)　Marcus 的分块 permanent 不等式

半正定 Hermitian 矩阵分成等大方块后，将各块的 permanent 排成矩阵 $G$，问 $\operatorname{per} A\ge\operatorname{per}G$ 及相应等号条件。一般块内的相关性仍需处理。

**Davis 项目**　当每个对角块本身为对角矩阵时给出加强不等式 $\operatorname{per} A\ge\operatorname{per}(\lvert G\rvert)\ge\operatorname{per}G$，其中取模逐项进行。　[研究笔记](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/marcus-interpolation/README.md)。

### [C20](https://yair-lavi.com/mincs-list/conjecture-20/)　Gyires 比值不等式

对一般双随机矩阵，比较 $\operatorname{per}(A)^2$ 与 $AA^\top,A^\top A,A^2$ 的 permanent 的加权平均乘以 $n!/n^n$，并要求等号分类。总表列出 $n\le4$ 的结果。

**Davis 项目**　以下三类分别有充分条件。秩至多 2，第二奇异值至多 $1/2$，或 $\sum a_{ij}^3\le c\sum a_{ij}^2$，其中 $c>0$ 为绝对常数。最后一个条件覆盖全部充分大度数的归一化正则零一矩阵。　[三类充分条件](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/gyires-rank-two/README.md)。

### [C24](https://yair-lavi.com/mincs-list/conjecture-24/)　整数极小值的零一性

非负整数矩阵行列和同为 $1\le k\le n$，问最小 permanent 是否可由零一矩阵取得。[Tian Xia 的大度数论文与 Lean 工程](https://github.com/txia36079-bot/Minc-Conjectures) 覆盖 $n\ge k\ge K_0$，并断言所有极小元均为零一矩阵。Mani 与 Mittal 另有 $k=n-1$ 的全阶预印本。一般小度数仍未覆盖。

**Davis 项目**　正密度下，每个整数极小元均为零一矩阵。Xia 的大度数范围允许 $k/n\to0$。　[排除大格](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/positive_density_integrality.md) · [余子式与交换](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/diffuse_integrality.md) · [Mani 与 Mittal 的原稿](https://hexagonmath.org/2612.02252v1)。

### [C34](https://yair-lavi.com/mincs-list/conjecture-34/)　Lih–Wang 弦不等式

从均匀双随机矩阵到任意双随机矩阵的线段前半段上，问 permanent 是否总在两端连线下方。总表记录 $n=3,4,5$ 和充分大阶，完整的有限阶范围仍缺。

**Davis 项目**　给出所有充分大阶的结果。对任意 $n\ge3$，另给出从均匀端起 $0\le t\le1/32$ 的加强不等式。　[大阶](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/weighted-matching/eventual_weighted_chord.md) · [全阶短区间](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/finite-chord/README.md)。

### [C36](https://yair-lavi.com/mincs-list/conjecture-36/)　Kräuter 的符号矩阵最小正 permanent

每阶能否达到整除下界 $2^{n-\lfloor\log_2(n+1)\rfloor}$？总表列出截至 $48$ 阶的构造，其页面将 $49$ 阶列为首个未决阶。

**Davis 项目**　研究成对重复行、平移构造等路线的限制。这些排除结果不决定所有符号矩阵的最小值。　[重复行构造](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/c36_paired_row_divisibility.md) · [平移构造](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/krauter-binary/README.md)。

### [C42](https://yair-lavi.com/mincs-list/conjecture-42/)　Lieb 的 permanent 支配猜想

要求对所有置换子群和所有特征标成立。[Kunisky 的工程](https://github.com/tkunisky/lieb-permanental-dominance) 与 [Sra 的预印本](https://arxiv.org/abs/2612.21528) 覆盖完整对称群的普通 immanant 情形。另有 [McBee 的七阶预印本](https://hexagonmath.org/2612.01250v1)。

**Davis 项目**　包括各轨道上的诱导作用均正则的子群，涵盖阿贝尔群。另给出充分大次数下除交错群与对称群之外的本原群情形。　[轨道上的正则作用](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/abelian-dominance.md) · [本原群](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/orbit-bounds/primitive_dominance.md)。

**关于 C9 与 C42 的一份全解声明**　Peng 与 Wu 在[原仓库的修订通知](https://github.com/zxcipo753/lieb-1966-marcus-1965-permanental-dominance-resolution)中注明，2026 年 12 月 16 日确认块大小为 3 的论证有缺口。该稿的总标题不能单独支持两题结案。两位作者表示块大小为 2、4 的部分不受这个缺口影响。

## 仍开放的 13 个问题

下表给出各题的原始目标和 Davis 项目的部分结果。题号 P 与猜想编号 C 相互独立。

| 问题 | 尚待全面回答的目标 | Davis 项目的工作及原文 |
|---|---|---|
| [P1](https://yair-lavi.com/mincs-list/problem-1/) | 给定谱，求半正定矩阵在酉轨道上 permanent 的最大值。 | 极不平衡的两个非零特征值及接近标量阵时的展开。 [两个不等的正特征值](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/orbit-bounds/two_unequal_eigenvalues.md) · [接近标量阵的展开](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/unitary_orbit_quartic_germ.md) |
| [P2](https://yair-lavi.com/mincs-list/problem-2/) | 一次特征标的 permanent 支配不等式在什么条件下成立？ | 包括传递群且矩阵秩 $r$ 满足 $256r\le\sqrt n$，以及 C42 的若干群作用。 [传递群低秩情形](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/intransitive/transitive_rank.md) |
| [P3](https://yair-lavi.com/mincs-list/problem-3/) | 确定三正则零一矩阵 permanent 的完整取值集合。 | 每个 $n\ge9$ 构造出 $2^{\lfloor(n-9)/6\rfloor}$ 个连续整数值。 [连续区间](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/cubic-spectrum/consecutive_values.md) · [模数覆盖](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/cubic-spectrum/modular_spectrum.md) |
| [P4](https://yair-lavi.com/mincs-list/problem-4/) | 当 $k\nmid n$ 时，求 $k$ 正则零一矩阵 permanent 的最大值。 | 极大元在 $K_{k,k}$ 分量之外至多有 $4k^2(k+1)(2k+1)$ 行。 [分量界](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/maximum_core.md) · [稠密区](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/dense_maxima.md) · [补图](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/complement_matching_moments.md) |
| [P5](https://yair-lavi.com/mincs-list/problem-5/) | 阶数大于 2 的 Hadamard 矩阵的 permanent 能否为零？ | 模 3 的余子式关系及若干构造族的非零性。 [模 3 公式](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/wang_ternary_cofactors.md) · [编码构造族](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/hadamard_arbitrary_order_codes.md) |
| [P7](https://yair-lavi.com/mincs-list/problem-7/) | 哪些阶数存在非奇异符号矩阵，使 permanent 和行列式的绝对值相同？ | 排除若干用常系数递推覆盖全部目标阶数的方案。 [研究笔记](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/cfinite_obstruction.md) |
| [P8](https://yair-lavi.com/mincs-list/problem-8/) | 刻画从均匀点移向双随机多面体边界时 permanent 单调增加的情形。 | 构造沿线段具有任意多次严格局部振荡的三正则例子，也给出某些复制族的正面结果。 [振荡构造](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/boundary_endpoint_obstruction/oscillations.md) · [复制矩阵](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/boundary_endpoint_obstruction/uniform_clones.md) |
| [P11](https://yair-lavi.com/mincs-list/problem-11/) | 哪些参数下存在严格小于所有同度循环矩阵的 permanent？ | $n=4^m$、$k=(n\pm\sqrt n)/2$ 且 $m$ 充分大时两支都存在。 [笔记末节](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/ryser_positive_density.md) |
| [P12](https://yair-lavi.com/mincs-list/problem-12/) | 当 $k\nmid n$ 时改进循环矩阵的上界，并判断何时能严格超过所有同度循环矩阵。 | 充分大素数阶的 $2\le k\le n-2$ 都能严格超过，另有部分合数阶结果。 [素数阶](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/prime_circulant_maxima.md) · [稠密区](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/dense_maxima.md) · [接近整数比](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/integer_density_transition.md) |
| [P13](https://yair-lavi.com/mincs-list/problem-13/) | 允许负项的实矩阵中，确定 van der Waerden 下界成立的最大 Frobenius 半径。 | 给出统一小半径、渐近上界及附加逐格条件下的半径 1。Lavi 后续已给出更强的无条件下界。 [带格值条件的半径 1](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/real-van-der-waerden-radius/README.md) · [秩二情形](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/real-radius/signed_rank_two_unit_ball.md) |
| [P14](https://yair-lavi.com/mincs-list/problem-14/) | 刻画哪些零一支撑对应的面在相对内部有极小元。 | 对 Pula–Song–Wanless 特定分块族给出完整阈值的候选证明。 [结论与前人成果](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/pula-song-wanless/README.md) · [候选证明](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/pula-song-wanless/proof.md) |
| [P15](https://yair-lavi.com/mincs-list/problem-15/) | 刻画哪些零一支撑对应的面的重心为极小元。 | 考察特定分块和部分对角支撑。项目注明分块族内的部分结论此前已知。 [原有结果与新方向](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/pula-song-wanless/README.md) · [部分对角支撑](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/partial_diagonal_nonbarycentric.md) |
| [P17](https://yair-lavi.com/mincs-list/problem-17/) | 计算 permanent 复合矩阵的特征多项式。 | 对整数输入给出模 $2^b$ 的算法，$b=o(n)$，期望位复杂度 $\binom nk^2 2^{o(n)}$。 [研究笔记](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/compound-precision/growing_precision.md) |

**另见 P7 的新稿。** [Wang–Minc 的 Lean 工程](https://github.com/rapture-sudo/wang-minc-lean) 声明解决了偶数阶分类，并给出 $16h+1$ 阶构造，仍保留一般奇数阶问题。该工作来自另一仓库。

## 这 34 题中已被总表列为解决或反驳的 13 题

- [C3](https://yair-lavi.com/mincs-list/conjecture-3/)　Marcus–Minc 变换不等式
- [C4](https://yair-lavi.com/mincs-list/conjecture-4/)　Wang 变换不等式
- [C15](https://yair-lavi.com/mincs-list/conjecture-15/)　Foregger 的近可分解矩阵极小值
- [C17](https://yair-lavi.com/mincs-list/conjecture-17/)　Foregger 的矩阵幂猜想
- [C18](https://yair-lavi.com/mincs-list/conjecture-18/)　Merris 的平均余子式不等式
- [C27](https://yair-lavi.com/mincs-list/conjecture-27/)　素数阶循环矩阵取值数（反驳）
- [C28](https://yair-lavi.com/mincs-list/conjecture-28/)　Dittert 猜想
- [C30](https://yair-lavi.com/mincs-list/conjecture-30/)　Chollet 猜想
- [C35](https://yair-lavi.com/mincs-list/conjecture-35/)　Kim–Roush 奇数阶最大值
- [C41](https://yair-lavi.com/mincs-list/conjecture-41/)　Foregger–Sinkhorn 相等点猜想（反驳）
- [C44](https://yair-lavi.com/mincs-list/conjecture-44/)　零对角双随机矩阵极小值
- [P10](https://yair-lavi.com/mincs-list/problem-10/)　六正则循环矩阵的指数界
- [P18](https://yair-lavi.com/mincs-list/problem-18/)　复合矩阵 Perron 根的随机近似

### 另外三项归属容易混淆的工作

- **C3**　Davis 的材料属于 Malek 提出的各阶子 permanent 推广。原始 C3 已有独立证明。[范围与来源](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/malek-subpermanent/README.md) · [候选证明](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/malek-subpermanent/proof.md)。
- **C30**　Davis 做过特殊情形。Lavi 页面列出 Zhouding Liu 的全解，另有 [Teng Zhang 的预印本](https://arxiv.org/abs/2612.07595)。[局部结论](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/orbit-bounds/uniform_coherence.md) · [归属说明](https://github.com/1337isnot1337/solved-conjectures/issues/49#issuecomment-7633119198)。
- **C44**　Davis 先给出 $n\ge 2\times10^{13}$ 的结果。Lavi 的全阶证明注明使用了 Davis 的中心化高斯表示。[大阶证法](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/nov20-independent/inequalities/explicit_eventual_zero_diagonal.md) · [Lavi 的全阶证明](https://yair-lavi.com/publications/zero-diagonal-permanent-minimum/)。

## 与大度数方法的交集

- **C6 的过渡区。** 取 $n=k^2$，Davis 稀疏条件中的差为 $k/(k+1)-\log k$，趋于负无穷，正密度条件也失效。这个参数族能检验新论证是否真正越过已有范围。本表只记录检索时已有的公开资料。
- **C5 的设计约束。** 有 $\lambda(n-1)=k(k-1)$。取 $\lambda=1$，得到 $n=k^2-k+1$。要处理这条线，除了控制极小矩阵，还需比较同度零一矩阵之间的细小差异。
- **C20 的矩条件。** 令 $B=A/k$，其中 $A$ 为 $k$ 正则零一矩阵，则 $\sum B_{ij}^3/\sum B_{ij}^2=1/k$。所以 Davis 的矩条件已覆盖这个子类中全部充分大的 $k$。一般双随机矩阵未必满足该条件。

资料范围包括 Lavi 总表及 34 个题页、[Davis 项目讨论](https://github.com/1337isnot1337/solved-conjectures/issues/139)、[成果目录](https://github.com/1337isnot1337/solved-conjectures/blob/main/CONTENTS.md) 以及上文列出的补充稿件。未检到全解不构成无人解决的证明。
