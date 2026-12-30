# 精确拉普拉斯峰值传输 · R1–R32 证明路线图
# Laplacian peak transfer · R1–R32 research roadmap

**一般无权图的纯三次下界仍未解决。** 本仓库已公开的 Lean 定理给出 $n=\Omega(d^3/\log\log d)$。在不增加假设时，能否去掉双对数因子，是图中 G 的问题。

**The general cubic bound remains open.** The public Lean theorem gives $n=\Omega(d^3/\log\log d)$. Node G asks whether an absolute $c>0$ gives $n\ge c d^3$ without additional assumptions.

[单页矢量图 · Map PDF](Route-R1-R32.pdf) · [逐轮索引 · Index PDF](Index-R1-R32.pdf) · [表格 · CSV](Round-index.csv) · [可编辑图 · SVG](Route-R1-R32.svg) · [排版源码 · Source](build.py) · [下载公开版 · ZIP](https://github.com/TulaltinKerman/laplacian-peak-transfer-lean/raw/refs/heads/main/docs/research-roadmap-r1-r32/Roadmap-R1-R32.zip)

![R1–R32 证明路线图，实线表示在所列条件下已得的推导，虚线指向尚待补足的步骤。Roadmap through R32. The dashed steps remain open.](Route-R1-R32.png)

## 怎么读图 · Reading the map

取有限、简单、连通、无权图，$L=D-A$。两点 $u,v$ 的距离为 $d$，全图有 $n$ 个顶点。峰值条件为某个 $t>0$ 满足下式，$E_\lambda$ 为整个特征空间的正交投影。

For a finite simple connected unweighted graph, let $L=D-A$, $n=|V|$ and $d=\mathrm{dist}(u,v)$. Exact peak transfer means that at some $t>0$ the following equality holds, with one full spectral projector per distinct eigenvalue.

$$
\left|\left(e^{-itL}\right)_{uv}\right|=\sum_{\lambda}\left|(E_\lambda)_{uv}\right|.
$$

峰值可以小于 1。$+itL$ 和 $-itL$ 两种记号给出的模相同。实线保留每一步的假设，虚线表示缺口。图中 B 为公开基线，M、A 依赖额外结构。索引第 1–8 页逐轮说明，第 9–12 页给出记号、量词与三个未解问题。

The peak can be below one. Both time-sign conventions give the same modulus. Solid arrows retain the stated hypotheses. Dashed arrows identify gaps. B is the public baseline. M and A need extra structure. The Chinese index covers the 32 rounds on pages 1–8 and explains the notation, quantifiers and three open questions on pages 9–12.

## 核验边界 · Verification scope

- **公开基线 / Public baseline** — 对 $d\ge4$，公开定理的具体下界如下。The theorem for $d\ge4$ is [`PeakDotReview.exactLaplacianPeakVertexBound`](https://github.com/TulaltinKerman/laplacian-peak-transfer-lean/blob/3ffbb2b5cf6bbe7089912d76416d0bc937dcbb33/GraphEvolution.lean#L94-L100). See the [axiom audit](https://github.com/TulaltinKerman/laplacian-peak-transfer-lean/blob/3ffbb2b5cf6bbe7089912d76416d0bc937dcbb33/AxiomAudit.txt#L21) and [paper](https://github.com/TulaltinKerman/laplacian-peak-transfer-lean/blob/3ffbb2b5cf6bbe7089912d76416d0bc937dcbb33/vertex-bound.pdf).

$$
n\ge\frac{d^3}{28e^2(1+2\log(1+9\log d))}.
$$

- **项目记录 / Project records** — 表中“项目记录”只覆盖所列具名结果及其原有假设。本次文档发布未重新运行 Lean。标作“纸面”的项目未在此确认为形式化定理。Other Lean labels summarize project audit records for the specified statements with their hypotheses. This documentation release did not rerun Lean. Paper results carry no formal verification claim here.
- **R20** — 逐层等分枝树的大数界仍有 30 + 26 = 56 个枚举切片未完成。任意树上距离 6 或 7 的存在性仍待解。The large bounds for level-regular rooted trees still have 56 outstanding verification slices. The question for arbitrary trees at distance 6 or 7 is open.
- **R23–R32** — R23 III 的点对未达峰。R24 C 仅否定单侧全覆盖的乘积推断。R27 的例子远大于三次规模。R30 是带符号矩阵模型。R26–R32 按纸面列示。R23 III lacks an exact peak. R24 C refutes the one-sided product implication only. R27 uses graphs of supercubic size. R30 uses a signed matrix. None refutes G. R26–R32 are listed as paper results.

## 公开出处与使用 · Sources and reuse

- [Coutinho, Guo & Schmeits, Corollary 5.5 (CGS)](https://arxiv.org/abs/2505.11986v4)
- [Osborne & Houck, Theorems 4.3 and 4.11, Proposition 4.4 (OH)](https://arxiv.org/abs/2611.21567v1)
- [本仓库基线 · Baseline revision 3ffbb2b](https://github.com/TulaltinKerman/laplacian-peak-transfer-lean/tree/3ffbb2b5cf6bbe7089912d76416d0bc937dcbb33)

R 编号定位项目内的轮次与命题。公开包仅收录路线图、索引及其编辑和使用文件。术语“已证”包括明确列出假设的纸面论证。R numbers refer to project rounds and statement labels. The bundle includes the map, index and editing materials. Proved steps include mathematical arguments with the indicated assumptions.

直接编辑 SVG 或 CSV，或在此目录运行 `python3 build.py` 从排版源码和 CSV 重建两份 PDF、SVG 和 PNG。重建会覆盖导出的 SVG，请先另存手工编辑。Edit the SVG or CSV directly, or run `python3 build.py` in this directory to regenerate both PDFs, the SVG and the PNG. Save any manual SVG edits separately before rebuilding.

测试环境 / Tested with Python 3.12, PyMuPDF 1.26.6, fontTools 4.61.1, Inkscape 1.4, Fontconfig, Poppler, ImageMagick, Noto Sans CJK SC and DejaVu Sans.

**贡献 / Attribution** — 项目中的数学研究、证明撰写与形式化由 AI 完成。Tualatin Kerman 组织并提交项目。数学优先权与同行评议均未作声明。AI generated the project's mathematical research, proof writing and formalization. Tualatin Kerman organized and submitted the project. No claim of priority or peer review is made.
