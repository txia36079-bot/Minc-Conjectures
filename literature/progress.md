# Minc 的 permanent 清单逐题进展

**检索截至 2026 年 12 月 20 日**　采用 [Yair Lavi 的 12 月 14 日清单](https://yair-lavi.com/mincs-list/)所列的 13 个 Problem 和 8 个 Conjecture。编号沿用原表。经典工作的出处可从各题标题及 [Cheon 与 Wanless 的 2005 年综述](https://doi.org/10.1016/j.laa.2005.02.030) 追溯。

**证据范围**　“题页报告”指 Lavi 项目在相应题页给出的结果，其中一些尚无公开全文。“稿”涵盖作者公开的预印本、研究笔记和证书，按文中声明的范围转述。没有重跑全部程序或逐行复核所有证明，也不按上传日期判定首创。文中称为未决的范围，表示本次检索没有找到覆盖它的完整证明。未公开的推导没有计入。

**记号**　$U$ 是各项为 $1/n$ 的均匀矩阵，$J$ 是全一矩阵，$\Lambda_n^k$ 是行列和均为 $k$ 的 $n$ 阶零一矩阵集合。$\sigma_j(A)$ 是所有 $j$ 阶子矩阵的 permanent 之和。循环矩阵指 circulant。$k\ge\epsilon n$ 的渐近结果中，$\epsilon>0$ 先固定，阶数阈值可以依赖它。

## 一、13 个 Problem

### [P1　给定非负谱，酉轨道上最大的 permanent 是多少](https://yair-lavi.com/mincs-list/problem-1/)

Grone、Johnson、de Sá、Wolkowicz 解出二阶。Drew 与 Johnson 处理三阶实对称情形，并推翻了“总能取常对角极大元”的猜测。[Hu](https://doi.org/10.1016/0024-3795(94)00121-9) 完成三阶复 Hermitian 情形。Lavi 题页还给出一个全阶必要条件。谱互异时，若 $V\operatorname{diag}(\lambda)V^*$ 是局部极大元，则 $(|V_{ij}|^2)$ 奇异。

**两个清单的结题标准有差异。** [Sidney Holden 的 MI-16 稿](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/matrix-inequalities-and-norms/MI-16) 给出了任意阶、任意非负谱的有限精确求值法，用临界值消元和谱矩选出最大值，并对一个例外特征值的情形给出结构公式。该项目把它列作已解。Lavi 仍列为开放。若要一般谱的简洁结构公式，四阶已是研究目标。[Davis 的特殊谱稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/orbit-bounds/two_unequal_eigenvalues.md)处理谱为 $(1,b,0,\ldots,0)$ 且 $b>0$ 充分小的情形。

### [P2　子群的一维特征标何时满足 permanent 支配](https://yair-lavi.com/mincs-list/problem-2/)

这是 C42 的一维特征标情形。[Zeng](https://arxiv.org/abs/2608.21749) 处理四阶，Yu（[五阶](https://doi.org/10.5281/zenodo.24549308)、[六阶](https://doi.org/10.5281/zenodo.24567552)）和 McBee 分别给出五、六阶的结果。Lavi 题页补上七阶 Fano 平面群的一维情形。[McBee 的七阶稿](https://hexagonmath.org/2612.01250v1)覆盖所有子群及所有不可约特征标。

跨阶结果包括 [Peng 与 Wu 的可解子群稿](https://github.com/zxcipo753/lieb-all-solvable-subgroups-permanental-dominance)及 [Davis 的传递群低秩稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/intransitive/transitive_rank.md)，后者要求 $256\operatorname{rank}(A)\le\sqrt n$。一般子群仍有缺口。仅考虑某些分块置换群的平凡特征标，便已包含 C9 的不等式。

### [P3　三正则二分图的完美匹配数能取哪些整数](https://yair-lavi.com/mincs-list/problem-3/)

Merriell 解出最大值，Voorhoeve 和 Schrijver 的结果给出下界及正确的最小值指数底数。完整取值集合方面，Bol’shakov 做到 $n\le8$，[McKone](https://oeis.org/A185179/a185179_1.txt) 列出 $9,10,11$ 阶，[Xiaojian Zeng](https://github.com/ArtificialZeng/AI-Has-Taste/blob/main/pdfs/smallmac_2/SM2-P71_The_permanent_spectrum_of_cubic_zero_one_matrices_of_order_twelve.pdf) 给出十二阶的 **189 个取值**。这里 $n$ 是每侧的顶点数。

Lavi 题页给出 $n\ge19$ 时至少 $\lceil8^{(n-19)/14}\rceil$ 种取值。[Davis 的构造稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/cubic-spectrum/consecutive_values.md)进一步给出 $n\ge9$ 时长为 $2^{\lfloor(n-9)/6\rfloor}$ 的连续整数区间，连通简单三正则图就能实现。一般阶哪些整数会缺失仍未分类。

### [P4　当行列和不整除阶数，最大值是多少](https://yair-lavi.com/mincs-list/problem-4/)

$k=2$ 可直接算出，[Merriell](https://doi.org/10.1080/03081088008817354) 解出 $k=3$。Brualdi、Goldwasser、Michael 和 [McKay 与 Wanless](https://doi.org/10.1006/jctb.1997.1798) 处理了 $k=n-2$ 等稠密参数。Wanless 证明固定 $k$ 时极大元最终具有稳定的分块结构。

Lavi 题页报告 $k=n-3,\ n\ge69$ 时的精确答案及置换意义下的唯一性。零位置由三阶全一块和至多一个小例外块组成。$k=n-4$ 时只对零位置各连通分量较小等限制情形有同类结论。[Davis 的稳定性稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/maximum_core.md)给出全参数界，任一极大元中，落在 $K_{k,k}$ 分量外的行数至多 $4k^2(k+1)(2k+1)$。还须确定这些剩余分量的最优组合。当 $k$ 很大时该界可能超过 $n$。

### [P5　实 Hadamard 矩阵的 permanent 能否为零](https://yair-lavi.com/mincs-list/problem-5/)

只问 $n>2$。[Wanless](https://doi.org/10.1080/03081080500093990) 验到 28 阶。[Chabaud](https://arxiv.org/abs/1802.08001) 处理 Sylvester 族。Lavi 题页报告已排除所有 $n<512$ 的反例，也覆盖二进制展开中至多有六个零的阶数和第一类 Paley 矩阵。[Davis 的模 3 结果](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/sign-matrices/wang_ternary_cofactors.md)表明 $n\equiv1\pmod3$ 时 permanent 不被 3 整除，也给出无穷多个阶数的非零性。

**512 阶的反例针对一个加强命题。** [Fimeyer 的计算稿](https://github.com/AlexisFimeyer/wanless-counterexample) 给出实 Hadamard 矩阵 $H$ 满足 $\operatorname{per}H\equiv0\pmod{2^{512}}$，而 $\nu_2(512!)=511$。如果证书成立，Wanless 预测的精确赋值等式就失败了。这个同余仍允许 permanent 是非零的 $2^{512}$ 倍数，P5 依旧未决。

### [P7　哪些阶存在非奇异符号矩阵使 permanent 与行列式绝对值相等](https://yair-lavi.com/mincs-list/problem-7/)

Kräuter 与 Seifter 的排除结果包括 $2,3,4$ 和 $2^s-1$（$s\ge2$）。Wanless 的构造使 $n\le20$ 的情况明确。Lavi 题页补上 $21$ 至 $30$，$31$ 已排除。

[wang-minc-lean 新稿](https://github.com/rapture-sudo/wang-minc-lean) 给出全部正偶数阶的判定，**恰好 $n\ge6$ 的偶数可行**，另有 $16h+1$ 阶构造。该项目另列[逐阶精确计算](https://github.com/rapture-sudo/wang-minc-lean/tree/main/finite)，覆盖 $32$ 至 $44$。合并后截至 44 阶均有结论。一般奇数阶仍待分类。作者将通用定理与有限矩阵证书分开提供。

### [P8　从均匀矩阵走向边界，哪些方向上 permanent 单调](https://yair-lavi.com/mincs-list/problem-8/)

考虑 $f_A(t)=\operatorname{per}((1-t)U+tA)$，$0\le t\le1$。Friedland 与 Minc、Lih 与 Wang、Hwang 等处理了置换、三阶、半正定和若干分块情形。Lavi 题页报告，只要保持矩阵不变的行列置换对在行或列上作用传递，就有单调性，包括所有循环矩阵。除常值情形外，各 $\sigma_j$（$j\ge2$）也严格递增。

- **按阶数。** [McBee 的四阶稿](https://hexagonmath.org/2612.01345v1)和 [Schubr 的五阶稿](https://doi.org/10.5281/zenodo.25351985)覆盖各自阶数的全部双随机矩阵。后者用有理证书证明 $25\operatorname{per}A\ge\sigma_4(A)$。Wanless 早有 22 阶反例。Lavi 题页给出每个 $n\ge9$ 的反例 $B/3$，其中 $B$ 允许出现 2。问“这一阶是否所有方向都单调”时，这批来源留下 $6,7,8$ 阶。
- **按支撑。** [Davis 的低度支撑稿](https://github.com/1337isnot1337/solved-conjectures/blob/bd8300e92460a642e991dc35483f9ebbe98d8880/research/minc/combinatorial/cycle_ratio_stability.md)覆盖每行每列至多两个非零元的矩阵及它们在双随机多面体里的一个邻域。但度数提高到 3 后就可能反复振荡。[Davis 的振荡构造](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/boundary_endpoint_obstruction/oscillations.md)允许 $B$ 只取零一且行列和为 3。沿 $U$ 到 $B/3$ 的线段可出现任意多次严格局部极大和极小，即使末端导数为正。[固定底矩阵的均匀扩张稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/boundary_endpoint_obstruction/uniform_clones.md)则给出另一面，对固定的非均匀双随机矩阵 $A$，充分大的 $A\otimes U_\ell$ 沿该线段严格递增且严格凸。

有限阶全称命题、给出好方向和刻画所有好方向是三个不同目标。还需控制一般支撑，凭末端导数符号无法判断整段。

### [P11　什么时候能严格低于所有同参数循环矩阵](https://yair-lavi.com/mincs-list/problem-11/)

令 $m$ 为 $\Lambda_n^k$ 上的最小值，$m_{\rm circ}$ 为循环子类的最小值。问题问哪一对 $(n,k)$ 有 $m<m_{\rm circ}$。Wanless 等的计算已判定 $n\le11$。当 $k$ 取 $1,2,n-1,n$ 中的任一合法值时无严格差距。当 $k=n-2$ 时，依 Henderson、McKay 与 Wanless 的结果，恰好奇数 $n\ge5$ 有严格差距。

- **稀疏和稠密两端。** Lavi 题页报告，若 $k\ge3$ 且 $k^3\log n=o(n)$，则最终严格。若 $r=n-k\ge3$ 且 $n\ge16r^3$，也严格。固定 $k\ge3$ 可由 [Csikvári](https://doi.org/10.1007/s11856-016-1375-9) 和 [Wanless](https://doi.org/10.1007/s00493-006-0040-z) 的结果合成。[Lavi 的六正则稿](https://hexagonmath.org/2611.00430v1)给出循环类的显式指数优势。
- **中间密度。** [Davis 的设计比较稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/ryser_positive_density.md)给出 $n=4^s,\ k=(n\pm\sqrt n)/2$ 两族，$s$ 充分大时均严格。一般的中间密度参数仍缺分类。
- **为什么必须逐参数区分。** 题页报告 $(12,3)$ 有 $m=m_{\rm circ}=113$，而 $(13,3)$ 有 $m=153<159\le m_{\rm circ}$。即使 C5 证明有一个设计取到最小值，也仍需排除循环矩阵并列最小。

### [P12　循环矩阵的最大值能否与全体最大值拉开](https://yair-lavi.com/mincs-list/problem-12/)

原题有两问。对 $k\nmid n$，第一问要求给出严格低于 Brègman 界的循环类上界。Lavi 题页对 $k\ge3$ 给出

$$
\operatorname{per}C\le(k!)^{n/k}
\left(1-\frac{\varepsilon_k}{k^2}\right)^{\lceil n/(3k^2-5k+3)\rceil},
\qquad \varepsilon_k>0.
$$

其中常数可显式给出。$k=2$ 且 $n$ 为奇数时，循环类精确最大值是 $2^{n/p}$，$p$ 是 $n$ 的最小素因子。

**第二问**比较循环类与全体的实际最大值。McKay、Wanless 等处理若干等号族和固定度、固定余度的渐近情形。Lavi 给出 $3\le k\le12$ 时严格超过循环类的有效阈值，并报告 $k=n-3,\ n\ge69$ 时循环矩阵能取全局最大值当且仅当 $3\mid n$。[Davis 的素数阶稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/prime_circulant_maxima.md)覆盖所有充分大素数 $n$ 及全部 $2\le k\le n-2$，都有严格差距。另有[固定密度带的增长阶比较](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/dense_maxima.md)。合数阶的普遍分类仍缺。

### [P13　允许负元时，van der Waerden 下界的最大安全半径](https://yair-lavi.com/mincs-list/problem-13/)

在行列和均为 1 的实矩阵中，求以 $U$ 为中心、始终满足 $\operatorname{per}A\ge n!/n^n$ 的最大 Frobenius 半径 $b(n)$。经典非负结论直接覆盖 $1/(n-1)$。Davis 给出与维数无关的下界 $1/1000$ 及 $\limsup b(n)\le1$，另有[秩至多二的极限为 1](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/real-radius/signed_rank_two_unit_ball.md)和[小逐项扰动结果](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/real-van-der-waerden-radius/README.md)。

[Lavi 的公开论文](https://hexagonmath.org/2612.00614v1)证明 $b(n)>3/8$ 且 $b(n)\to L\in[0.51,1]$。题页给出更强的 $b(n)>1/2$ 和 $L>7/12$，明确注明这两个改进的证明尚未发表。题页还给出 $b(3)=3\sqrt2/4$ 和代数值 $b(4)=1.16144933\ldots$。一般精确值及 $L=1$ 仍待证明。

### [P14　哪些支撑允许 permanent 在相对内部取最小值](https://yair-lavi.com/mincs-list/problem-14/)

以下只看可由完美匹配使用的支撑边。给定零一支撑 $S$，在不使用禁止位置的双随机矩阵中，若存在一个全局极小元在所有允许边上都为正，就称该支撑为 cohesive。Hwang 处理阶梯形支撑。Fischer 和 Hwang 给出满足 P14 性质但不满足 P15 性质的无穷多例。Lavi 报告三阶分类，并给出八阶例子，增加一个允许格就会使原先的内部极小值落到新面的边界。

- **一个具体分块族。** [Pula、Song 与 Wanless](https://doi.org/10.1016/j.laa.2010.08.015)、Song、[Cheon 与 Song](https://doi.org/10.21136/CMJ.2023.0186-23) 研究了 $V_{m,n}=\left(\begin{smallmatrix}I_n&J_{n,m}\\J_{m,n}&J_m\end{smallmatrix}\right)$。[Davis 的公开候选证明](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/pula-song-wanless/README.md)给出 $m\ge1,\ n>1$ 时的精确判据 $n<m+\sqrt m$，等号已经落在边界。该稿自注尚未经同行评审。
- **大度数支撑。** [Davis 的拟随机支撑稿](https://github.com/1337isnot1337/solved-conjectures/blob/bd8300e92460a642e991dc35483f9ebbe98d8880/research/minc/combinatorial/quasirandom_faces.md)要求某个固定 $\epsilon>0$、$k\ge\epsilon n$、所有行列度一致为 $(1+o(1))k$，且 $\|S/k-U\|_{\rm op}=o(1)$。该稿给出充分大阶时的唯一全局极小元 $X$，且 $\max_{S_{ij}=1}|kX_{ij}-1|=o(1)$。
- **固定底图的扩张。** [另一稿](https://github.com/1337isnot1337/solved-conjectures/blob/bd8300e92460a642e991dc35483f9ebbe98d8880/research/minc/combinatorial/cloned_faces.md)将固定完全不可分支撑的每个顶点替换为 $\ell$ 个副本。对充分大的 $\ell$，其唯一极小元的极限结构由原图的加权生成树和最大化决定。

这些结果对一般稀疏、具有瓶颈或高度不规则的可变支撑还没有给出完整判据。

### [P15　哪些支撑的置换矩阵重心就是极小元](https://yair-lavi.com/mincs-list/problem-15/)

令 $B$ 为 $S$ 允许的全部置换矩阵的算术平均。Hwang、Shin、Pyo 等处理阶梯形、Ferrers 支撑及某些扩张。Do 与 Hwang 用极小值有理性给出必要条件。Lavi 题页给出单纯形面的充要条件，即各完美匹配沿边的匹配计数之积相等。另有两个肯定类，包括最大度至多 2 的支撑和实秩至多 2 的完全不可分支撑。还报告 Fano 平面及其 84 个一次交换邻居的重心都取最小值，而 $I+P+P^2$（$P$ 为全循环，$n\ge5$）均不具有该性质。

**与余子式方法最直接的联系。** 对完全不可分支撑，令 $c_{ij}=\operatorname{per}S(i\mid j)$，即经过允许边 $(i,j)$ 的完美匹配数。Lavi 题页给出的重心驻点判据是，存在正数 $a_i,b_j$ 使得

$$
c_{ij}=a_i b_j\qquad(S_{ij}=1).
$$

一般情形中，驻点只是必要条件。[Davis 的拟随机支撑稿](https://github.com/1337isnot1337/solved-conjectures/blob/bd8300e92460a642e991dc35483f9ebbe98d8880/research/minc/combinatorial/quasirandom_faces.md)在 P14 所列拟随机性及密度假设下把它提升为充要条件。对严格正则的该类支撑，判据简化为所有允许边的 $c_{ij}$ 相等。[固定支撑的充分大扩张稿](https://github.com/1337isnot1337/solved-conjectures/blob/bd8300e92460a642e991dc35483f9ebbe98d8880/research/minc/combinatorial/cloned_faces.md)也给出驻点即足够的结论。仍需判定可否在更弱的支撑假设下作出这一提升。

### [P17　如何高效求第 k 个 permanental compound 的特征多项式](https://yair-lavi.com/mincs-list/problem-17/)

$P_k(A)$ 以所有 $k$ 阶子矩阵的 permanent 为项，阶数 $N=\binom nk$。直接构造再求特征多项式当然可行。Minc 对特殊伴随矩阵有专门算法。Lavi 题页给出 $k=2$ 时的精确算法，域运算次数为 $\widetilde O(n^{\omega+2})$，其中 $\omega$ 为矩阵乘法指数。对固定秩可紧凑表示结果，分块常值输入可缩成规模只依赖块数和 $k$ 的行列式。

[Davis 的模算法稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/compound-precision/growing_precision.md)对整数输入、$b=o(n)$ 给出期望 $N^2 2^{o(n)}$ 比特运算，计算模 $2^b$ 的全部系数。一般输入下的全精度计算仍有差距。固定秩的多项式时间也要区分紧凑表示和逐个输出可能指数多的系数。

## 二、8 个 Conjecture

### [C5　Ryser 对称设计是否给出最小 permanent](https://yair-lavi.com/mincs-list/conjecture-5/)

假定参数允许一个对称 $(n,k,\lambda)$ 设计，问是否至少有一个设计的关联矩阵在 $\Lambda_n^k$ 上取到最小值。[Wanless 的枚举](https://doi.org/10.1080/03081080600562670)结合可行参数可判到 $n\le12$。Fano 平面及非设计都可取到 24，故一般不能要求极小元都是设计。

Lavi 针对 $(13,4)$ 和 $(13,9)$ 做了两次交换范围内的局部比较。例如 $\mathrm{PG}(2,3)$ 的值为 3852，而两次交换以内的非设计至少为 3884。该结果没有排除更远的竞争者。

[Davis 的正密度稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/ryser_positive_density.md)给出任意固定 $\epsilon>0$，对充分大 $n$ 和 $k\ge\epsilon n$，任一非设计的值都严格大于同参数的任一设计。**射影平面族完全体现了缺口。** 取 $n=q^2+q+1,\ k=q+1,\ \lambda=1$，则 $k$ 无界而 $k/n\to0$。

### [C6　归一化最小 permanent 是否随度数下降](https://yair-lavi.com/mincs-list/conjecture-6/)

记 $\mu(n,k)=\min_{A\in\Lambda_n^k}\operatorname{per}(A/k)$。比较的是同一 $n$ 的相邻 $k$ 和 $k+1$。[Wanless](https://doi.org/10.1080/03081080600562670) 处理 $n\le11$、$k=o(n^{1/4})$ 和 $n-k=o(n^{6/7})$。Lavi 题页给出所有适用阶数的 $2\to3$、$3\to4$、$n-2\to n-1$，并将稀疏范围推广到 $n/[k(k+1)]-\log n\to+\infty$。

[Davis 的度数比较稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/degree_comparisons.md)对 $k\to\infty$ 给出充分条件

$$
\liminf\left(\frac{n}{k(k+1)}-\log\frac nk\right)>0.
$$

[正密度稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/extremal-graphs/positive_density_minimum.md)还给出 $k\ge\epsilon n$ 上的相邻差渐近式。**中间仍有无限多参数。** 取 $n=k^2$，上式括号内为 $k/(k+1)-\log k\to-\infty$，同时 $k/n=1/k\to0$。两端结果都推不到这条线上。

### [C9　Marcus 分块 permanent 不等式](https://yair-lavi.com/mincs-list/conjecture-9/)

用 $a$ 表示每个方块的阶，$m$ 表示每行的块数。对半正定 Hermitian 矩阵 $A=(A_{ij})$，令 $G_{ij}=\operatorname{per}A_{ij}$，问 $\operatorname{per}A\ge\operatorname{per}G$，并在对角块正定、$a\ge2$ 时刻画等号。

Lieb 处理 $m=2$。Lavi 报告无环分块图等情形。[Peng 与 Wu 的分块稿](https://github.com/zxcipo753/lieb-packet-inequalities-subgroup-reductions)给出 $a\ge5$ 任意 $m$，以及 $m\le7$ 任意 $a\ge2$ 的结果。[Wu 与 Peng 的二阶、四阶块稿](https://doi.org/10.5281/zenodo.25438560)覆盖 $a=2,4$ 和任意 $m$，其中二阶块有等号刻画。[Petkov 的稿件](https://hexagonmath.org/2612.01991v1)覆盖 $a\ge3$ 的另一类情形，要求每个 $A_{ii}$ 本身都是对角矩阵。

**若接受上述各稿，不等式的主要余项是一般三阶块、$m\ge8$。** [原全解稿的修订通知](https://github.com/zxcipo753/lieb-1966-marcus-1965-permanental-dominance-resolution)明确写出三阶块论证有缺口。原题的等号刻画也须单独核对。

### [C20　Gyires 比值不等式](https://yair-lavi.com/mincs-list/conjecture-20/)

设 $d_n=n!/n^n$。目标为 $4\operatorname{per}(A)^2\ge d_n\{\operatorname{per}(AA^\top)+\operatorname{per}(A^\top A)+2\operatorname{per}(A^2)\}$，其中 $A$ 双随机。

Chang 处理三阶。[Ozols 的 Lean 工程](https://github.com/cozuya/gyires-permanent-4x4)和 [McBee 的计算稿](https://hexagonmath.org/2612.00116v1)覆盖四阶。Lavi 处理若干对称族及两个置换矩阵的任意凸组合。[Wang 与 Zhu](https://hexagonmath.org/2611.01267v1)给出均匀点邻域、五阶至多六个置换的混合等结果。[Wu 与 Peng](https://doi.org/10.5281/zenodo.25154575)给出带定量余量的谱条件。

[Davis 的三组充分条件](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/gyires-rank-two/README.md)包括秩至多 2，或 $\|A-U\|_{\rm op}\le1/2$，或 $\sum a_{ij}^3\le c\sum a_{ij}^2$（绝对常数 $c>0$）。取 $A=B/k,\ B\in\Lambda_n^k$ 时，三次和与二次和之比恰为 $1/k$。由此，**简单正则图的归一化矩阵在充分大度数时已经被第三条覆盖**，无需 $k/n$ 有正下界。一般双随机矩阵仍未解决。

### [C24　非负整数正则矩阵的最小值能否由零一矩阵达到](https://yair-lavi.com/mincs-list/conjecture-24/)

$1\le k\le n$。Schrijver 给出对整数类也成立的下界，[Wanless](https://doi.org/10.1007/s00493-006-0040-z) 证明两类极小值的指数增长率相同。Lavi 题页给出 $n\le7$ 及 $(8,3)$ 的逐参数结论。$k=1,2,n$ 有初等解或直接由 van der Waerden 定理得到。

- **其他作者。** [Mani 与 Mittal](https://hexagonmath.org/2612.02252v1)覆盖全部 $k=n-1$，取等者恰为 $J-P$，其中 $P$ 为置换矩阵。[Davis 的稿件](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/combinatorial/positive_density_integrality.md)覆盖每个固定 $\epsilon>0$ 的 $k\ge\epsilon n$ 且 $n$ 充分大，极小元全为零一矩阵。
- **Tian Xia 的工作。** [公开论文与 Lean 工程](https://github.com/txia36079-bot/Minc-Conjectures)的量词是存在绝对 $K_0$，对所有 $n\ge k\ge K_0$，每个极小元都是零一矩阵。更强的下降定理只需改动一致的 $o(k)$ 行。这里引用精简版的存在性结论，不给它附加显式常数。

所以未覆盖部分可收缩到有界 $k$。对每个这类 $k$，阶数 $n$ 仍可无界，不能直接把原猜想归为有限枚举。

### [C34　Lih–Wang 向均匀矩阵的半段弦不等式](https://yair-lavi.com/mincs-list/conjecture-34/)

这里用 $t$ 表示 $A$ 的系数。目标为 $\operatorname{per}((1-t)U+tA)\le (1-t)d_n+t\operatorname{per}A$，其中 $0\le t\le1/2$。Lih 与 Wang 解出三阶。Lavi 题页给出四阶全区间。[Qirui Zhu 与 Jiayuan Wang](https://hexagonmath.org/2611.01331v1)、[Wenxuan Zhu](https://hexagonmath.org/2611.01376v1) 分别给出五阶证明。

[Davis 的渐近稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/weighted-matching/eventual_weighted_chord.md)声称对全部充分大阶及所有双随机矩阵成立，未给可用阈值。[另一份稿](https://github.com/1337isnot1337/solved-conjectures/blob/61e39ad32dc826584a2c1756d94a1054076c1936/research/minc/finite-chord/README.md)覆盖全部 $n\ge3$ 的 $0\le t\le1/32$，还给出几何平均形式。前一稿若成立，潜在例外阶数只剩有限多个，但未列出范围。特别是 $n=6$ 的无附加条件全区间结论仍值得核查。

### [C36　符号矩阵的最小正 permanent](https://yair-lavi.com/mincs-list/conjecture-36/)

记 $D_n=2^{n-\lfloor\log_2(n+1)\rfloor}$。Kräuter 与 Seifter 早已证明所有符号矩阵的 permanent 都被 $D_n$ 整除。达到最小可能的 2 进赋值，仍可能带着大于 1 的奇因子。原题要求构造值恰为 $D_n$ 的矩阵。

Wanless 做到 20 阶，[Matthew Colbrook 的 AC-11 构造](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/arithmetic-and-complexity/AC-11)做到 35 阶，Lavi 题页报告补齐 36 到 48 阶。例如 48 阶目标值为 $2^{43}$。按该页首个未决阶为 **49**。缺少适用任意阶的构造。

### [C42　Lieb 的一般子群 permanent 支配猜想](https://yair-lavi.com/mincs-list/conjecture-42/)

对 $H\le S_n$ 的任意不可约特征标 $\chi$ 和半正定 Hermitian 矩阵 $A$，问 $\sum_{\pi\in H}\chi(\pi)\prod_i A_{i,\pi(i)}\le\chi(e)\operatorname{per}A$ 是否成立。

- **全对称群。** [Kunisky 的论文及 Lean 工程](https://github.com/tkunisky/lieb-permanental-dominance)、[Sra](https://hexagonmath.org/2612.01823v1)、[Huang](https://hexagonmath.org/2612.02127v1) 都有普通 immanant 的全阶结果。这里固定 $H=S_n$。
- **其他群。** P2 所列各低阶成果中，多项已包含所有特征标。[McBee](https://hexagonmath.org/2612.01250v1)覆盖七阶全部子群。[Peng 与 Wu](https://doi.org/10.5281/zenodo.25266413)覆盖对称群与交错群，另有[可解群](https://github.com/zxcipo753/lieb-all-solvable-subgroups-permanental-dominance)和[不包含交错群的本原群](https://doi.org/10.5281/zenodo.25154940)稿件。
- **与 C9 的联系。** [Wu 与 Peng 的归约稿](https://github.com/zxcipo753/lieb-permanental-dominance-master-reduction)在列明的外部结果下，把一般子群问题归约到二、三、四阶块和至少八个块的比较。再合并其二、四阶块稿，关键便是三阶块。该归约列出了外部前提，包括有限群目录的完备性假设。原全解稿已发[缺口说明](https://github.com/zxcipo753/lieb-1966-marcus-1965-permanental-dominance-resolution)。不能从普通 immanant 的全解直接推出一般子群结论。

## 三、对大度数方法的选题判断

以下是从上述已报范围推得的选题建议，尚无新证明。

| 目标 | 可以明确检验的增量 | 现有结果留下的障碍 |
|---|---|---|
| C6 | 先在 $n=k^2$ 或 $n\asymp k^2$ 比较 $\mu(n,k+1)$ 和 $\mu(n,k)$ | 两边所取的极小矩阵可以完全不同，固定行列和内部的下降不会自动比较相邻两层 |
| C5 | 先取 $n=q^2+q+1,\ k=q+1$，研究任意竞争者与射影平面的全局比较 | 所有竞争者已经是零一矩阵，必须区分行交数分布，局部交换优势还不够 |
| P14、P15 | 先保留谱条件，尝试允许 $k=o(n)$ 且 $k\to\infty$ | 固定支撑时不能把质量搬到禁止格。P14 要排除边界极小元独占最小值，P15 还要从驻点推出全局极小 |
| P11 | 在存在设计的参数上，证明每个循环竞争者都严格更差 | 必须排除并列极小，特别要检查循环设计与非设计并列的可能性 |
| P8 | 给出简单正则且不具传递性的支撑上的充分条件 | 仅看端点导数不足以推出全段单调，固定底图扩张已有结果 |
