# 拉普拉斯精确峰值态传输的近三次顶点下界

完整定理：若连通、有限、简单、无权图的两顶点图距离 d≥4，并在 t>0 的实际组合拉普拉斯矩阵指数 exp(itL) 下实现精确峰值态传输，则

n ≥ d³/[28 e² (1+2 ln(1+9 ln d))]，

即 n=Ω(d³/ln ln d)。这是随附预印本主定理的独立 Lean 证明。最终定理名为 PeakDotReview.exactLaplacianPeakVertexBound（GraphEvolution.lean）。仅使用标准公理，无 sorry 或自定义公理。联合谱支撑的整性也已从实际整数拉普拉斯、矩阵谱分解、三角不等式等号和有理矩矩阵推导完成，不再额外假设谱支撑为整数。

本检查点未完整形式化强边数下界、高振幅构造或无对数损失的纯三次/五次幂下界。不得把它们宣传为已验证。未声称已通过同行评审或绝对首发。

附带完整推论：边数 m+1 同样满足上述下界，因而 m=Ω(d³/ln ln d)。完整的近五次边数界仍未验证。

随包附上英文完整预印本（[PDF](vertex-bound.pdf)、[LaTeX 源码](vertex-bound.tex)）。25 个 Lean 模块、161 项命名定理公理审计通过，使用 Lean/Mathlib v4.34.1。运行 bash check.sh /绝对路径/mathlib4 复现。

项目组织与提交：Tualatin Kerman。实质研究、证明和形式化均由 AI 生成，不声称人类撰写证明。

[English README](README.md)


文献核查：Coutinho–Guo–Schmeits（[arXiv:2505.11986v4](https://arxiv.org/abs/2505.11986v4)）提出相关规模问题（开放问题 7.2），并已证明联合谱支撑整性（推论 5.5）。此处独立形式化该已知整性结论，不将其作为新定理；新增成果是对 [Osborne–Houck 定理 4.3](https://arxiv.org/abs/2611.21567v1) 一般图下界的改进。参见 [相关文献核查](RELATED-WORK.md)。
