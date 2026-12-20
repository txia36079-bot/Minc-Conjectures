# Minc’s Conjecture 24 for Large Degrees · Lean 4

Tian Xia · [研究仓库 / Repository](https://github.com/txia36079-bot/Minc-Conjectures) · [论文 / Paper](https://doi.org/10.5281/zenodo.25396604)

解压后打开包含 lakefile.toml 的 minc24-lean 文件夹。安装 elan 与 Git，在这个文件夹下执行以下命令。首次构建需要联网，缓存命令是可选的。若缓存服务不可用，可直接运行后两条命令，从源码构建依赖。

Unzip the project and open the minc24-lean directory containing lakefile.toml. With elan and Git installed, run the commands below in that directory. The first build needs network access. The first command retrieves an optional cache and can be omitted if the cache is unavailable.

~~~sh
lake exe cache get Mathlib.Analysis.Complex.Polynomial.Basic
lake build
lake env lean lean/Minc.lean
~~~

- lean/Model.lean — 命题定义 / Definitions of SparseDescent and LargeDegree
- lean/PBFinish.lean — 主定理 / Minc.concise_main
- lean/Minc.lean — 类型和公理核验 / Type and axiom checks

本包包含 C24 大度数定理的源码、Lean 4.19.0 工具链声明、Lake 配置和依赖锁文件。包内未附编译产物和第三方依赖。C5、C6 与显式阈值的研究稿未包含在该形式化证明中。

This source archive contains the C24 large-degree proof, Lean 4.19.0 toolchain declaration, Lake configuration and dependency lockfile. Third-party dependencies and build artifacts are excluded. The proof does not cover the C5 or C6 drafts or a numerical degree threshold.
