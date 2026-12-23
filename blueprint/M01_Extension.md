# M01 — `Defs.lean`, `Extension.lean` (Section 3, Proposition 3.1)
Depends on: `BL.System`, `BL.Basics`, `BL.Manifold.Setup`, `BL.Manifold.Chart`. `ext S F a t z = ∑_{i∈F} a_i e^{s_i t} φ_i(z)`; `harmonicExt S Λ f = ext S (S.idx Λ) (S.coef f)`.
1. `harmonicExt_zero`: `e^0 = 1` and `BL.SpectralSystem.eq_sum_coef`.
2. `continuous_ext`: finite sum of continuous functions (`S.continuous_φ`).
3. `hasDerivAt_ext`: term by term, `(e^{s t})' = s e^{s t}`.
4. `contMDiff_ext`, `laplaceBeltrami_ext`: finite sums; `h.contMDiff`, `IsLaplace.laplaceBeltrami_sum_mul` with coefficients `a_i e^{s_i t}`, and `Δφ_i = -s_i²φ_i`. With 3 applied twice this is `Δ_M h + ∂_t²h = 0`.
5. `proposition31`. For fixed `t`, `h(·,t) = ∑_{idx Λ} c_i e^{s_i t} φ_i ∈ S.E Λ`, so by `coef_sum` and `integral_sq_eq_sum`: `∫h(t)² = ∑ c_i² e^{2 s_i t}`. For `|t| < r/Λ`, `0 ≤ s_i ≤ Λ`: `e^{-2r} ≤ e^{2s_i t} ≤ e^{2r}`, and `∑c_i² = ∫f²`.
   So `e^{-2r}∫f² ≤ ∫h(t)² ≤ e^{2r}∫f²` on `I = (-r/Λ, r/Λ)`, whose length is `2r/Λ`. Integrate in `t` (continuous integrand, finite measure) and multiply by `Λ`.

## Implementation notes
* The statements assume only `OpensMeasurableSpace`, while `BL.SpectralSystem.eq_sum_coef` and `integral_sq_eq_sum` assume `BorelSpace`: the Fourier expansion and Parseval's identity
  are reproved as private lemmas of `Extension.lean`.
