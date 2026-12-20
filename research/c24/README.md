# C24 · 大度数、定量化与三正则归约

[原论文](../../paper/main.pdf) · [论文源码](../../paper/main.tex) · [Lean 源码](../../lean/) · [Lean 独立下载](minc24-lean.zip?raw=true) · [证明导读](lean.md) · [Zenodo](https://doi.org/10.5281/zenodo.25396604) · [研究索引](../README.md)

原问题要求对每个 $1\le k\le n$，整数矩阵类与零一矩阵类的最小 permanent 相同。它允许非简单矩阵与零一矩阵并列极小。要求**每个**极小元都是零一矩阵更强。

| 结果 | 适用参数 | 检查入口 |
| --- | --- | --- |
| 大度数稀疏改行下降 | 对每个固定正整数 $q$，存在 $K(q)$，当 $n\ge k\ge K(q)$ 时，至多改动 $\lfloor k/q\rfloor$ 行即可严格改善任一非简单矩阵 | [`SparseDescent`](../../lean/Model.lean) |
| 大度数的零一性 | 存在统一阈值，大于阈值时每个全局极小元均为零一矩阵 | [`Minc.concise_main`](../../lean/PBFinish.lean) |
| [混合项定量估计](quantitative/README.md) | 候选充分条件 $n\ge k\ge10^{16}$，针对全局极小元 | [35 页工作稿](quantitative/minc-mixed.pdf) · [数值抽查](quantitative/spot_checks.py) |
| [三正则收缩](cubic/README.md) | $k=3$。先最小化 permanent，再最小化平行边对数。若仍有二重边，则收缩后的标记边由超过半数完美匹配使用，且使用频率达到全图最大值 | [符号检查](cubic/check.py) |

三正则归约留下一个实际比较。若收缩矩阵有 $P$ 个完美匹配，含标记副本的有 $P_e$ 个，展开后的 permanent 为 $2P-P_e$。仍需把它同原阶三正则零一矩阵的最小值比较。过半这一性质本身可在例子中出现。

相关推广见 [部分匹配](../partial-matchings/README.md) 和 [任意阶取整](../rounding/README.md)。
