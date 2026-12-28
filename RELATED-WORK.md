# Scope of preliminary novelty check (2026-12-28)

Primary comparator: Andrew Osborne and Andrew A. Houck, “Peak state transfer in trees and the cost of distance,” arXiv:2611.21567v1, https://arxiv.org/abs/2611.21567. Their abstract states an Ω(d²) edge bound for Laplacian peak transfer and a Θ(d⁵)-edge construction. This work establishes an explicit Ω(d³/log log d) vertex bound for the same setting and hence the edge corollary. The original paper discusses the problem of the cost of distance.

Searches for Laplacian peak state transfer, cubic vertex lower bound, log log distance, follow-up proofs, and HexagonMath found the original paper and related tree/adjacency studies but no directly matching general vertex bound. This is preliminary literature screening, not a proof of absolute priority. In particular, no claim is made that other independently developed results do not already exist or that the stronger edge or high-amplitude construction is proved in this work.

## Extended check (2026-12-28)

- [Coutinho–Guo–Schmeits, arXiv:2505.11986v4](https://arxiv.org/abs/2505.11986v4), Open Problem 7.2, asks for an edge lower bound in terms of transfer distance. Their Corollary 5.5 already gives integral mutual Laplacian spectral support at exact peak transfer. Our rational-moment argument is an independently formalized proof of this known necessary condition, not a new integrality theorem.
- [Osborne–Houck, arXiv:2611.21567v1](https://arxiv.org/abs/2611.21567v1), Theorem 4.3 gives m ≥ d(d+1)/4 for Laplacian peak transfer, and Theorem 4.11 constructs a family with Θ(d⁵) edges. Section 5 explicitly calls for improvements to these bounds. Theorem 4.2 gives a different cubic lower bound for adjacency peak transfer.
- [Coutinho, Discrete Mathematics 342 (2019), 2765–2769](https://doi.org/10.1016/j.disc.2018.04.011) concerns cubic adjacency periodicity bounds, and [Cançado–Coutinho–Spier, Hexagon:2612.02692v1](https://hexagonmath.org/2612.02692v1) proves sharp quadratic vertex and cubic edge growth for adjacency perfect transfer, not the combinatorial Laplacian problem here.

Searches of arXiv-indexed work, HexagonMath and related references as of this date did not identify the same general unweighted Laplacian vertex lower bound. The novelty assessment remains provisional, and the proof does not claim a log-free cubic bound or the quintic edge bound.
