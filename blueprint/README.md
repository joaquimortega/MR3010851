# Blueprint
Paper: J. Ortega-Cerdà, B. Pridhnani, *Carleson measures and Logvinenko–Sereda sets on compact manifolds*, Forum Math. 25 (2013), 151–172. The PDF is the source.

`M` is a compact Riemannian manifold without boundary, of dimension `m ≥ 1`, with its volume `V`. `E_L` is the span of the eigenfunctions with eigenvalue `-l`, `0 ≤ l ≤ L`. The proofs work with frequencies: `S` is a complete orthonormal
system of eigenfunctions `φ_i` with `Δφ_i = -s_i²φ_i` (`BL.SpectralSystem`, `S.lam i = s_i`), `Λ = √L ≥ 1`, and `S.E Λ = E_L`. Every ball `B(z, r/√L)` is `Metric.ball z (r/Λ)`, and `L^{m/2} = Λ^m`.

**Vendored layer** (`CarlesonLS/BL/`, namespace `BL`, see `VENDORED.md`), from the finished project MR2956935 (same authors): existence of `S` (`BL.exists_isLaplace`), and `h.isLocalized hm : S.IsLocalized m` for `h : S.IsLaplace I`. It gives
the volume of small balls, the local Weyl law with error `o(Λ^m)`, the decay of the kernels of smooth multipliers, and their consequences `exists_volume_le`, `exists_le_volume`, `exists_diag_bounds`, `exists_finrank_bounds`, `exists_integral_decay_le`,
`exists_card_ball_le`, `exists_bernstein`, … (namespace `BL.SpectralSystem.IsLocalized`, files `BL/Estimates`, `BL/PlancherelPolya`). Section 2 of the paper is this layer (`kernel_diag_asymptotic` in `Remarks` is not repeated in `Final`, because it is written with an orthonormal system).

| Doc | Lean file | Content | Depends on |
|---|---|---|---|
| M01 | `Defs`, `Extension` | definitions; harmonic extension; Prop. 3.1 | BL |
| M02 | `Cutoff` | cut-off functions on balls, uniform bounds | BL |
| M03 | `GradientEstimate` | (3.3), theorem of Schoen and Yau for `M × ℝ` | M01, M02 |
| M04 | `SubMean` | (3.1), Lemma 3.5, Prop. 3.4, Cor. 3.3, Bernstein | M03 |
| M05 | `Carleson` | Lemma 4.4, Theorems 4.2 (= 1.2), 4.6, Remarks 4.3, 4.7 | M04 |
| M06 | `Necessity` | Riesz kernels, Prop. 5.7, 5.8 | BL |
| M07 | `HarmonicLimit` | Lemma 5.9, Remark 5.10 | — |
| M08 | `ZeroSet` | zeros of infinite order, analytic functions, Frostman, Step 5 | — |
| M09 | `UniqueContinuation` | strong unique continuation (new: gap in Prop. 5.11) | M07, M08 (definitions) |
| M10 | `AdaptedChart` | coordinates; zeros of functions of `E_L` | M08, M09, BL |
| M11 | `BlowUp` | (5.4) for `L` large | M04, M07, M08, M10 |
| M12 | `Sufficiency` | Prop. 5.11, Theorem 5.6 (= 1.1) | M06, M10, M11 |
| M13 | `Remarks` | kernel asymptotics, Remarks 5.5, 5.12, example, complex functions | M05, M12 |
| M14 | `Final` | statements in coordinates | all |

No result is assumed. What the paper quotes and we need is proved: Weyl's law (vendored), the theorem of Schoen and Yau for `M × ℝ`, the submean value inequality, the estimate of the Riesz kernels (with a smaller exponent), and the facts on zero sets and on measures.
Not needed and not proved: Hörmander's error terms `O(L^{(m-1)/2})`, the inequality of Donnelly and Fefferman, Theorems 5.1 and 5.2 (motivation), Federer's theorem in its full strength.
