# M08 — `ZeroSet.lean`
Depends on: Mathlib, `TauCeti.Geometry.Euclidean.Volume.Measure`. `X = EuclideanSpace ℝ ι`, `m = card ι`.
0. Useful lemma (make it public, M10 needs it): for `u` `C^∞` near `x`, `IsFlatAt u x ⟺ ∀ k, iteratedFDeriv ℝ k u x = 0`; hence if `u` is flat at `x` and smooth near `x`, `y ↦ fderiv ℝ u y v` is flat at `x`, and sums and products with smooth functions are flat.
   (⇐) Without Taylor: if all the iterated partial derivatives vanish at `x`, then by induction on `n`, for all such `u`, `∂_iu = O(|y-x|^n)`, and the mean value inequality on a ball gives `u = O(|y-x|^{n+1})`. (⇒) Induction: the first nonzero homogeneous Taylor polynomial `p_k` would satisfy `p_k(v) = lim t^{-k}u(x+tv) = 0`; `iteratedFDeriv` is symmetric, so polarization. An alternative that avoids polarization:
   define flatness by lines: `IsFlatAt u x` implies `IsFlatAt (∂_vu) x` directly, by interpolation: `|∂_vu(y)| ≤ |u(y+hv)-u(y)|/h + Ch` with `h = |y-x|^{n}`, and `u = O(|·|^{2n})` ⟹ `∂_vu = O(|y-x|^{n})`. This is the simplest way. (`h = 0` at `y = x`; there `∂_vu(x) = 0` because `u = O(|y-x|²)`.) Then all the iterated partial derivatives are flat, in particular `0` at `x`.
1. **`ae_isFlatAt`.** *Claim*: `u` `C¹` on `Ω`, `Z = {x ∈ Ω : u x = 0}` ⟹ `fderiv ℝ u x = 0` for a.e. `x ∈ Z`. `Z` is measurable. For `e ≠ 0` fixed (if `X` is trivial there is nothing to do) let `g(x) = u(x)•e : X → X`; `g = 0` on `Z`, so `ApproximatesLinearOn g 0 Z δ` for all `δ > 0`, and
   `ApproximatesLinearOn.norm_fderiv_sub_le` (Mathlib, `Function/Jacobian`) gives `‖(Du(x)·)•e‖ ≤ δ` for a.e. `x ∈ Z`. Take `δ = 1/n`.
   By induction on the length, for every finite list `(i₁,…,i_k)`, `∂_{i₁}…∂_{i_k}u = 0` a.e. on `Z` (apply the claim to the previous derivative, whose zero set contains almost all of `Z`). Countably many lists. At a point where all of them vanish `iteratedFDeriv` vanishes (multilinear, zero on basis vectors) and 0(⇐) gives flatness.
2. **`volume_zeros_eq_zero`.** If the measure is positive, 1 (`AnalyticOnNhd.contDiffOn`) gives `x₁ ∈ Ω` with `u` flat at `x₁`. An analytic function flat at `x₁` is `0` near `x₁` (all coefficients vanish: `HasFPowerSeriesAt` and the derivatives of 0, or `AnalyticAt.eventually_eq_zero_or…` on lines). `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`: `u = 0` on `Ω`, against `u x₀ ≠ 0`.
3. **`exists_le_smul_volume`.** `ν(s) ≤ 2^mC·(diam s)^m` for every `s` with `0 < diam s < ∞`: `s ⊆ ball a (2 diam s)`, `a ∈ s`. For `diam s = 0`: a point; `ν{a} ≤ Cs^m` for all `s`, so `0` if `m ≥ 1`; and `C` if `m = 0`. Replace `C` by `max C 0`. `Measure.le_hausdorffMeasure` has no constant: apply it with `ε = 1` to `K⁻¹•ν`, `K = 2^m(C+1)`. So `ν ≤ K·μH[m]`, and `μH[m]` is a finite multiple of the volume
   (`TauCeti` `volume_eq_smul_hausdorffMeasure` is for `Fin k`; for a general `ι` use `hausdorffMeasure_pi_real` and the Lipschitz map `(ι → ℝ) → EuclideanSpace ℝ ι`, or reindex).
4. **`not_tendsto_setIntegral`** (Step 5 of the paper). Suppose the limit is `0`. `K = closedBall 0 R` (nonempty, since `c > 0`). `τ_n` = the probability measure `M_n⁻¹χ_{B_n}w_n dx`, `M_n = ∫_{B_n}w_n ∈ [c, W·vol K]`, as `ProbabilityMeasure K` (comap to the subtype, `K` compact metric).
   `ProbabilityMeasure K` is compact and metrizable (Mathlib, Prokhorov) ⟹ a subsequence converges to `τ`.
   * `∫F₀²dτ = lim∫F₀²dτ_n` (`F₀²` continuous bounded). `|∫F_n²dτ_n - ∫F₀²dτ_n| ≤ sup_K|F_n²-F₀²| → 0`, and `∫F_n²dτ_n = M_n⁻¹∫_{B_n}F_n²w_n ≤ c⁻¹∫_{B_n}F_n²w_n → 0`. So `F₀ = 0` `τ`-a.e.
   * For `a`, `s > 0`: `τ(B(a,s)) ≤ liminf τ_n(B(a,s)) ≤ c⁻¹W vol(B(a,s))` (Portmanteau for open sets). By 3 the image of `τ` in `X` is `≤ C'·volume`, so `τ{F₀ = 0} = 0` by `hzero`. But it is `1`. Contradiction.
   (A shorter proof without `τ`: `vol{x ∈ K : |F₀| ≤ η} → 0` as `η → 0`, so `|F_n| ≥ η/2` on a part of `B_n` of measure `≥ c/2`. It goes to the notebook as a simplification; the formal proof follows the paper.)

## Implementation notes
* M08.0: the lemmas `IsFlatAt.eq_zero`, `IsFlatAt.add`, `IsFlatAt.mul_left`, `IsFlatAt.mul_right`, `IsFlatAt.fderiv_apply`,
  `IsFlatAt.iteratedFDeriv_eq_zero`, `isFlatAt_of_iteratedFDeriv_eq_zero`, `isFlatAt_iff_iteratedFDeriv_eq_zero` hold in any real
  normed space and need only `ContDiffAt ℝ ∞ u x`. Products need only continuity of the other factor at `x`.
* M08.0 (⇐) is proved for the norms of all the `iteratedFDeriv ℝ j u` at once (induction on the order of vanishing), not for partial derivatives.
* M08.3: the Haar measure property of `μH[m]` (Mathlib `isAddHaarMeasure_hausdorffMeasure`) replaces the comparison through `ι → ℝ`;
  Tau Ceti is not needed there. No case distinction `m = 0`.
* M08.4: the measures `τ_n` on `K` are the images of the normalised measures on `ℝ^m` by a measurable retraction onto `K`.
* Quality pass: `not_tendsto_setIntegral` is assembled from the private `normalizedMeasure` (the measure
  `χ_B w dx / ∫_B w`) and its lemmas, `tendsto_average_sq_of_tendsto` (from `F_n` to `F₀`) and
  `not_tendsto_integral_sq_of_measure_ball_le` (the weak limit).
