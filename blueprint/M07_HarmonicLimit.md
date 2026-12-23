# M07 — `HarmonicLimit.lean` (Lemma 5.9, Remark 5.10)
Depends on: Mathlib, `TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl`. `e_i = EuclideanSpace.single i 1`.
0. **`integral_mul_divForm_transpose_eq_zero_of_tendsto`** (Remark 5.10, weak form). It is the computation of 1 with a general limit `A₀` in place of `1`: `L_nφ → ∑∂_j(A₀_{ij}∂_iφ) = divForm A₀ᵀ φ` uniformly. Prove this one first; 1 is the case `A₀ = 1`, `divForm 1 φ = Δφ`, and Weyl's lemma.
1. **`harmonicOnNhd_of_tendsto`.** The conclusion is local. `G₀` is continuous on `Ω` (locally uniform limit of continuous functions). By Weyl's lemma (`TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn`; look at the exact form of `WeaklyHarmonicOn`) it is enough that `∫G₀Δφ = 0` for `φ` smooth with compact support `K ⊆ Ω`.
   * For `n` large, `0 = ∫φ·divForm A_n G_n = ∫G_n·L_nφ`, `L_nφ = ∑_{ij}∂_j(A^n_{ij}∂_iφ) = ∑A^n_{ij}∂_{ij}φ + ∑(∂_jA^n_{ij})∂_iφ`. Two integrations by parts: `∫φ∂_iX_i = -∫(∂_iφ)X_i`, `X_i = ∑_jA_{ij}∂_jG_n ∈ C¹(Ω)`; then `∫(A_{ij}∂_iφ)∂_jG_n = -∫G_n∂_j(A_{ij}∂_iφ)`.
     All the products have compact support `⊆ K` and are `C¹` on `Ω`; extended by `0` they are `C¹` on the whole space. Use `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` (or the `HasFDerivAt` version); if needed multiply `G_n` and `A_n` by a cut-off that is `1` near `K`.
     No symmetry is assumed: `φ` gets the transposed matrix.
   * `L_nφ → ∑_i∂_{ii}φ = Δφ` uniformly on `K` (`hA0`, `hA1`, and `K` compact), `L_nφ = 0` off `K`, `G_n → G₀` uniformly on `K`. So `∫G₀Δφ = lim∫G_nL_nφ = 0`. `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis` for `Δφ`.
2. **`lemma59`.** `A_n(x) = √det g(x/l_n)·g(x/l_n)⁻¹` for `x ∈ B(0,ρ)` and `l_n ≥ 1` (eventually). `B = √det g·g⁻¹` is `C^∞` on the ball (`Matrix.inv_def`, `det ≠ 0`), symmetric, `B(0) = 1`. `A_n(x) = B(x/l_n)`. On `K = closedBall 0 ρ'`, `ρ' < ρ`: `|x/l_n| ≤ ρ'/l_n → 0`, so `A_n → B(0) = 1`
   uniformly, and `D(A_n)(x) = l_n⁻¹DB(x/l_n) → 0` uniformly (`DB` bounded on `K`). `metricLaplacian = 0 ⟹ divForm = 0` since `(√det)⁻¹ ≠ 0`. Apply 1. If `ρ ≤ 0` the ball is empty.

## Implementation notes
* Locally uniform convergence on the open set is used in the equivalent form of joint convergence along `atTop ×ˢ 𝓝 x`
  (private lemmas `tendsto_prod_of_locallyUniformlyOn`, `locallyUniformlyOn_of_tendsto_prod`); the limit of the integrals is by
  dominated convergence.
* The integration by parts is proved directly for `f` of class `C¹` on `Ω` and `g` of class `C¹` with compact support in `Ω`; no cut-off.
* Quality pass: the proof of `integral_mul_divForm_transpose_eq_zero_of_tendsto` uses the private
  `expandedDivForm` (the Leibniz expansion of `divForm Aᵀ φ`) with the lemmas `mul_divForm_transpose_eq_indicator`,
  `continuousOn_mul_expandedDivForm`, `tendstoUniformlyOn_mul_expandedDivForm`; integrability is `integrable_mul_of_tsupport_subset`.
