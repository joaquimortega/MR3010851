# M02 — `Cutoff.lean`
`exists_isCutoffAt`: constants `C, κ`, and for each `z`, `0 < r ≤ 1` a smooth `η : M → [0,1]` with `η = 1` on `B̄(z, κr)`, `η = 0` off `B(z, r)`, `|∇η| ≤ C/r`, `|Δη| ≤ C/r²`.

*Local statement.* Each `p ∈ M` has a neighbourhood `U_p` and constants `C_p, κ_p, r_p ∈ (0,1]` such that the claim holds for `z ∈ U_p`, `r ≤ r_p`. Let `ψ = extChartAt I p`. By `BL.exists_dist_chart` there are `R, D ≥ 1` with
`D⁻¹|x-y| ≤ d(ψ⁻¹x, ψ⁻¹y) ≤ D|x-y|` on `B̄(ψ(p), R)`; decrease `R` so that also `BL.exists_norm_mgradient_le_chart` holds there and the coefficients of `BL.exists_laplaceBeltrami_chart` (inverse Gram matrix and `b_i`) are bounded by `D` there
(continuous on a compact set). Fix a smooth `χ : E → [0,1]`, `χ = 1` on `B̄(0, 1/2)`, `χ = 0` off `B(0,1)` (scaled `ContDiffBump`), with `|Dχ|, |D²χ| ≤ c`. Let `U_p = ψ⁻¹(B(ψ(p), R/2))`, `r_p = min(1, R/2)` (then `r/D ≤ R/2`).
For `z ∈ U_p`, `y = ψ(z)`, put `η = BL.chartLift I p y h`, `h(v) = χ(D v / r)`: `η(w) = χ(D(ψ(w) - y)/r)` in the chart, `0` outside.
* Smooth: `BL.contMDiff_chartLift` (support in `B̄(y, r/D) ⊆ B̄(ψ(p), R)`).
* `η(w) ≠ 0` ⟹ `w` in the chart and `|ψ(w)-y| < r/D` ⟹ `d(z,w) < r`. So `η = 0` if `d(z,w) ≥ r`.
* If `d(z,w) ≤ κ r`: we need `w ∈ ψ⁻¹(B̄(ψ(p),R))` to use the lower bound of the distance. `ψ⁻¹(B(ψ(p),R))` is an open set containing the compact closure of `U_p`, so there is `t_p > 0` with `B(z,t_p) ⊆ ψ⁻¹(B(ψ(p),R))` for `z ∈ U_p`;
  take `κ_p = min(t_p/2, 1/(2D²))` (`r ≤ 1`). Then `|ψ(w)-y| ≤ D κ r ≤ r/(2D)` and `η(w) = 1`.
* Derivatives: `h` has `|Dh| ≤ cD/r`, `|D²h| ≤ cD²/r²`; in the chart `|∇η| ≤ D|Dh|` and `|Δη| ≤ ∑|g^{ij}||∂_{ij}h| + ∑|b_i||∂_i h| ≤ C/r²` (`r ≤ 1`). Off the closed support `η = 0` near the point (`BL.chartLift_eventuallyEq_zero`), so both vanish.

*Global.* Finitely many `U_p` cover `M`. `C, κ, r₀` are the max, min, min of the constants (all the conditions are monotone in `C` and `κ`). For `r₀ < r ≤ 1` use the cut-off of radius `r₀`: `C/r₀ ≤ (C/r₀)/r`, `C/r₀² ≤ (C/r₀²)/r²`, and `κ r₀ ≤ …`:
it is `1` on `B(z, κr₀) ⊇ B(z, (κr₀) r)`, and vanishes off `B(z, r₀) ⊆ B(z, r)`. So the final constants are `C/r₀²` and `κr₀`.

## Implementation notes
* `η` is dilated by `2D/r` (not `D/r`), with `χ = 0` outside the unit ball and `χ = 1` on the ball of radius `1/2`: the support lies in the chart ball of radius `r/(2D)`, so `η = 0`
  is immediate when `d(z,w) ≥ r`, including equality; accordingly `κ_p ≤ 1/(4D²)`.
* Instead of the compactness argument for `t_p`, `U_p` is shrunk to a metric ball `B(p, δ/2)` with `B(p, δ)` inside the chart neighbourhood.
* The covering step is `IsCompact.induction_on`.
* Steps of the local statement: `exists_isChartCutoff_bounds` (model cut-off `χ`), `exists_bounds_of_chart` (bounds of the derivatives in the chart give bounds of `∇f`, `Δf`),
  `norm_fderiv_chartLift_le` and `bounds_chartLift_dilation` (the derivatives of `η`), `dilation_eq_zero`, `chartLift_dilation_eq_one`, `chartLift_dilation_eq_zero` (the values of `η`),
  assembled in `exists_isCutoffAt_nhds`. All are private in `Cutoff.lean`.
