# 复现与检查

[项目索引](../research/README.md) · [Lean 原工程说明](../research/c24/lean.md) · [C24 数学论文](../paper/README.md)

以下命令在仓库根目录执行。运行 Python 检查时保留断言，不使用 `-O` 或 `PYTHONOPTIMIZE`。

## 有限计算

Python 3.11 或更新版本即可运行默认的标准库检查。程序在各自目录中执行，遇到非零退出码即停止。

```sh
python3 tools/check.py
python3 tools/check.py --project c6
python3 tools/check.py --project c6 --all
```

`--project` 接受 `c24`、`c5`、`c6`、`partial-matchings`、`rounding` 和 `scope`。取整的两项枚举均属于完整检查。完整套件中的三正则符号检验和 C6 正补齐稿的有理数检查另需 SymPy。

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install sympy
python3 tools/check.py --all
```

| 目录 | 检查内容 | 证据限制 |
| --- | --- | --- |
| [C24](../research/c24/README.md) | 十进制标量抽查和三正则符号恒等式 | 原定量稿的两个原始验证器未附。 |
| [C5](../research/c5/README.md) | 有理数递推和预算、Fano 邻居、设计矩阵及其单步交换 | 不核验一般渐近误差。 |
| [C6](../research/c6/README.md) | 行列恒等式、有限补匹配、指派、空位方程与积分证书 | [正补齐脚本](../research/c6/flow/verify.py) 包含 42 组带权重分配恒等式及两张例图的有理数检验。完整检查还读取 `fit3.txt` 至 `fit8.txt`，重算 24 组积分比较。已有外部极值表按所列数据使用。 |
| [部分匹配](../research/partial-matchings/README.md) | 固定种子样例、整数动态规划及有理数列公式 | 覆盖指定参数。 |
| [取整](../research/rounding/README.md) | 小阶矩阵枚举与圈分拆 | 仅针对脚本列出的阶数、余数和重数。 |
| [方法范围](../research/scope/README.md) | 一阶公式、Gram 矩阵关系与小阶样例 | 不能据此推广到没有谱假设的全体矩阵。 |

[完整运行记录](checks.txt) 保留输出和脚本入口。最后的完成数统计成功退出的脚本，有些脚本只打印供比对的数值。它不代表定理数量。

## 排版

原论文在 `paper/` 下执行 `latexmk -pdf main.tex`。新增研究稿使用 XeLaTeX、TeX Live 常规宏包、Noto Serif CJK SC、Noto Sans CJK SC、Latin Modern、Liberation Sans 和 DejaVu 字体。中英文合成脚本默认从 Linux 的 `/usr/share/fonts/truetype/dejavu/` 加载 DejaVu。需要以下 Python 排版库

```sh
python3 -m pip install PyMuPDF reportlab
python3 tools/build_pdfs.py
python3 tools/build_pdfs.py --project partial-matchings
```

[构建程序](build_pdfs.py) 为有源码的研究稿编译两遍，再生成书签或装饰层。输出在 `build/` 下，保留已提交的 PDF。可选项目有 `c5`、`c6`、`partial-matchings`、`rounding`、`scope` 和 `literature`。C24 定量稿仅有 PDF。不同字体和工具版本可能改变分页，脚本会检查页数与空白页。

## Lean

[独立源码包](../research/c24/minc24-lean.zip?raw=true) 包含构建所需的全部 Lean 源文件、配置、工具链声明、锁文件及中英文说明，排除本地构建缓存。在仓库根目录可执行 `python3 tools/package_lean.py --check` 逐文件校验。修改 Lean 源码或项目配置后，用 `python3 tools/package_lean.py` 重新生成。

[Lean 源码](../lean/) 的[构建与证明导读](../research/c24/lean.md) 列出了模块依赖。请从仓库根目录运行 Lake，工具链固定为 Lean 4.19.0。Python 检查和 PDF 构建不会调用 Lean。要单独核验主定理，请运行

```sh
lake exe cache get Mathlib.Analysis.Complex.Polynomial.Basic
lake build
lake env lean lean/Minc.lean
```
