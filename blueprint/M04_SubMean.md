# M04 — `SubMean.lean` ((3.1), Lemma 3.5, Propositions 3.4, Corollary 3.3)
Depends on M01, M03, `BL.Estimates`, `BL.PlancherelPolya`. `m = finrank ℝ E`, `n = m+1`, `C(z,t;ρ) = {(w,s) : d(z,w) < ρ, |s-t| < ρ}`, `C̄` with `≤`.

1. `exists_sq_ext_le`. The paper quotes the submean value property of positive subharmonic functions. We deduce it from the Lipschitz estimate of M03 (constants `C₁, κ`). Let `δ(w,s) = ρ - max(d(z,w),|s-t|)` and let `q₀` maximize `δⁿu²` on the compact `C̄(z,t;ρ)`; `d = δ(q₀)`, `b = |u(q₀)|`.
   If `dⁿb² = 0` then `ρⁿu(z,t)² = 0`. Otherwise on `C̄(q₀; d/2)` `δ ≥ d/2`, so `u² ≤ 2ⁿb²`, `|u| ≤ B := 2ⁿb`. For `λ ≤ κd/2` and `(w,s) ∈ C̄(q₀;λ)`: `|u(w,s)-u(q₀)| ≤ (2C₁/d)(2λ)2ⁿb`. Take `λ = κ₁d`, `κ₁ = min(κ/2, 1/(8C₁2ⁿ), 1/2)`: the difference is `≤ b/2`, so `u² ≥ b²/4` on `C(q₀;κ₁d)`,
   which is contained in `C(z,t;ρ)`. By `exists_le_volume` (`κ₁d ≤ 1`): `∫∫_{C(z,t;ρ)}u² ≥ (b²/4)(2κ₁d)(c κ₁^m d^m) = c'dⁿb² ≥ c'ρⁿu(z,t)²`.
   Lean: the double integral `∫ s in Ioo, ∫ w in ball` — `u²` is continuous and bounded on the region; compare with the constant on the smaller region using `setIntegral_mono_set` in each variable.
2. `exists_sq_le_cylinder` (3.1): `f(z) = h(z,0)`; apply 1 with `ρ = min(r,1)/Λ ≤ min(1, r/Λ)`, `ρ^{-n} = min(r,1)^{-n}Λⁿ`, and enlarge the region of integration.
3. `lemma35`: `|∇f(z)|² ≤ energy(z,0)`. With `ρ` as in 2, M03 on the cylinder of radius `ρ/2`: `energy ≤ (C₁(1+ρ/2)/(ρ/2))² sup_{C̄(z,0;ρ/2)}u² ≤ (3C₁/ρ)² · C(ρ/2)^{-n}∫∫_{C(z,0;ρ)}u²` by 1 (cylinders of radius `ρ/2` with centre in `C̄(z,0;ρ/2)` are in `C(z,0;ρ)`).
4. `proposition34`: 3 with `r = 1`, enlarge to `M × I_1`, Prop. 3.1: `∫∫ ≤ 2e²Λ⁻¹∫f²`. So `|∇f|² ≤ CΛ^{m+2}∫f²`, and `Λ^m ≤ C k_L` (`exists_finrank_bounds`).
5. `corollary33`. The set of positive frequencies `≤ 1` is finite, so there is `s₁ ∈ (0,1]` with `s_i ≥ s₁` for all `s_i > 0`. Let `σ = √l`; `u ∈ bandlimited I M σ = S.E σ` (`IsLaplace.E_eq`) and `S.coef u i = 0` unless `s_i = σ` (Green, as in the proof of `E_eq`; or: `Δu = -σ²u` and `laplaceBeltrami_sum_mul`, uniqueness of the coefficients).
   Assume `u ≠ 0`; then `σ = s_i` for some `i`, so `σ = 0` or `σ ≥ s₁`. `u(z)e^{σt} = harmonicExt S σ u t z`.
   `σ = 0`: `∫|∇u|² = 0` (`integral_norm_mgradient_sq`), and `∇u = 0` by continuity. `σ ≥ s₁`: M03 with `ρ = 1/σ`: `|h| ≤ eB` on the cylinder, `|∇u| ≤ C(σ+1)eB ≤ Ce(1+1/s₁)σB`. (The paper has `a = R₀/(2√λ)` and does not mention that small `λ > 0` need the spectral gap.)
6. `exists_bernstein_sup`: `BL.SpectralSystem.IsLocalized.exists_bernstein` says `|f(x)-f(y)| ≤ CΛd(x,y)B`, so `f` is Lipschitz with constant `CΛB`, and `TauCeti…Gradient.Lipschitz.Basic` (`norm_mgradient_le`) bounds the gradient.
7. `integral_norm_mgradient_sq_le`: `integral_norm_mgradient_sq` (`∑s_i²c_i²`, `s_i ≤ Λ`) and `integral_sq_eq_sum`.

## Implementation notes
* Proved as described. The private lemma `setIntegral_cylinder_mono` does all the enlargements of cylinders.
* `corollary33`, case `σ = 0`: `∇u = 0` from `integral_norm_mgradient_sq` and the continuity of `‖∇u‖`.
* NOTEBOOK: in Corollary 3.3 the paper takes `a = R₀/(2√λ)` and does not mention that small `λ > 0` need the spectral gap.
* `exists_sq_ext_le` uses `exists_point_bounded_around` (the maximum of `δⁿu²`) and `mul_le_setIntegral_cylinder` (lower bound of the integral on the small cylinder).
* `corollary33` uses `exists_pos_le_lam` (spectral gap), `coef_eq_zero_of_lam_ne` and `mgradient_eq_zero_of_mem_E_zero`.
