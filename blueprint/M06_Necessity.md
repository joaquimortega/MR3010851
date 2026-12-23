# M06 — `Necessity.lean` (Riesz kernels, Propositions 5.7 and 5.8)
Depends on `BL.Kernel`, `BL.Multiplier`, `BL.Estimates`, `BL.Manifold.Localized`.
1. `hasFourierTail_rieszMultiplier`. `H(x) = (1-x²)_+^N`, `k = N-1 ≥ j+3`.
   (a) `y ↦ max(y,0)^{n+1}` is `C^n`: induction, its derivative is `(n+1)max(y,0)^n` for `n ≥ 1`. So `H ∈ C^k`, even, zero for `|x| ≥ 1`.
   (b) Let `(η,Φ)` be a localizer (`BL.exists_isLocalizer`), `G = H/Φ²` on `[-1,1]`, `0` outside: `G` is `C^k`, even, supported in `[-1,1]` (as in `IsMultiplier.exists_fourier`).
   (c) `g(t) = (2π)⁻¹∫G(s)cos(st)ds`. Integrate by parts `k` times: `|t|^k|g(t)| ≤ ∫|G^{(k)}|`; also `|g| ≤ ∫|G|`. So `|g(t)| ≤ C(1+|t|)^{-k} ≤ C(1+|t|)^{-(j+2)}`. In Lean: `Real.fourier_iteratedDeriv` or similar for the Fourier transform of `G`, whose real part is the cosine transform.
   (d) `g` is continuous and integrable (`k ≥ 2`), so Fourier inversion gives `G(x) = ∫g(t)cos(tx)dt` (`G` continuous, integrable; copy the last part of `cosTransform` with `Continuous.fourierInv_fourier_eq` in place of the Schwartz inversion). Then `H = Φ²G` and `BL.hasFourierTail_of_decay`.
2. `rieszKernel_eq`: for `i ∈ idx Λ`, `s_i/Λ ∈ [0,1]`, so `max(1-(s_i/Λ)²,0) = 1-s_i²/Λ²`.
3. `exists_abs_rieszKernel_le` ((5.1) with a smaller exponent): `BL…kernel_decay_of_hasFourierTail` with 1; the hypotheses `IsComplete`, `HasPropagation`, `HasSupBound` are in `BL.Manifold.Localized` (see the proof of `isLocalized`).
   The paper quotes the exponent `N+1`; only `2·exponent > m` for `N` large is used.
4. `exists_integral_rieszKernel_sq_bounds`: `∫S_N(·,ξ)² = ∑(1-s_i²/Λ²)^{2N}φ_i(ξ)²` (`integral_kernel_sq`, `kernel_comm`). Upper bound: `≤ K_Λ(ξ,ξ) ≤ CΛ^m`. Lower bound: for `s_i ≤ Λ/√2` the factor is `≥ 4^{-N}`, so `≥ 4^{-N}K_{Λ/√2}(ξ,ξ)`; this is `≥ cΛ^m` by `exists_diag_bounds` if `Λ ≥ √2`,
   and by `diag_pos` (`K ≥ c`, `Λ^m ≤ 2^m`) if `1 ≤ Λ < √2`.
5. `proposition57`. Let `j = m+1`, `N = j+4`, `f(z) = S_N(z,ξ)/‖S_N(·,ξ)‖₂ ∈ S.E Λ`. By 3, 4: `f(z)² ≤ C₂Λ^m/(1+Λd(z,ξ))^{2j}`. `BL…exists_integral_decay_le` with exponent `2j > m`: `∫_{d ≥ R/Λ}f² ≤ C₂C/(1+R)^{2j-m}`, `< ε` for `R = R₀` large, uniformly in `ξ, Λ`.
   (The paper computes this integral with the distribution function.) Third property: `∫_Af² ≤ ∫_{A∩B}f² + ε`, `B = B(ξ,R₀/Λ)`; `f² ≤ C₂Λ^m` and `V(B) ≤ C(R₀/Λ)^m`, so `∫_{A∩B}f² ≤ C₂Λ^mV(A∩B) ≤ C₂CR₀^mV(A∩B)/V(B)`. `C₁ = C₂CR₀^m` depends on `ε` through `R₀`.
6. `proposition58`. Let `C` be the constant of L–S, `ε = 1/(2C)`, `R₀, C₁` from 5. For `ξ, Λ`: `1 = ∫f² ≤ C∫_{A_L}f² ≤ CC₁V(A_L∩B)/V(B) + 1/2`. So the quotient is `≥ 1/(2CC₁)`, with `r = R₀`.

## Implementation notes
* The decay of the Fourier transform (`exists_norm_fourier_le`) follows from Mathlib's `Real.one_add_pow_mul_norm_fourier_le`; `fourier_ofReal_eq_integral_cos` identifies the transform
  of an even function with its cosine transform, and `exists_cos_representation` inverts it.
* `proposition57` uses `exists_normalized_rieszKernel`, the normalized kernels with their decay.
