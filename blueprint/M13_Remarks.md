# M13 — `Remarks.lean`
Depends on M05, M12, `BL`.
1. `remark512_integral`. `z = e^{iθ}`: `|az^n+bz̄^n|² = |a|²+|b|²+2Re(ab̄z^{2n})`. The integral of `z^{2n}` is `0` on the circle and on the lower half circle if `n ≥ 1` (`∫_{-π}^0e^{2inθ}dθ = 0`); if `n = 0` the function is constant. The measure of the lower half circle is `π`. (`AddCircle` integrals: `AddCircle.intervalIntegral_preimage`, `measurePreserving_mk`; lower half circle = image of `(-π,0)`.)
2. `remark512_not_isRelativelyDense`. `z₀ = i` (`θ = π/2`), `L` large with `r/√L < π/2`: the ball is in the upper half circle, the quotient is `0 < ρ`.
3. `IsLogvinenkoSereda.complex`, `IsCarleson.complex`: `|u+iv|² = u²+v²`, add the two inequalities (`u², v²` integrable; `ofReal_add`).
4. `kernel_diag_asymptotic`: the field `weyl` of `IsLocalized` at `Λ = √L`; compare the constant with `weylConstant m = vol(B₁)/(2π)^m` (`EuclideanSpace.volume_ball`, `Γ(m/2+1) = (m/2)Γ(m/2)`).
5. `tendsto_finrank`: `finrank (S.E Λ) = ∫K_Λ(z,z)dV` (vendored: used for `exists_finrank_bounds`), and 4.
6. `remark55`. (⇒) the first part is clear; `V(A_L) ≥ ρV(B(z,r/√L)) ≥ ρV(B(z,min(r/√L₀,1))) ≥ δ`. (⇐) `r' = max(r,(diam M+1)√L₀)`. If `L ≥ L₀`: `V(A_L∩B(z,r'/√L)) ≥ ρV(B(z,r/√L)) ≥ ρcV(B(z,r'/√L))` with `c = c(r,r')` (volume bounds, radii possibly `> 1`: use `min(·,1)` and `V(M)`).
   If `L < L₀`: `r'/√L > diam M`, the ball is `M` and the quotient is `V(A_L)/V(M) ≥ δ/V(M)`.
7. `theorem56_on`: M12.4 for `A'_L = A_L` if `L ∈ T`, `A'_L = M` if not. For `L ∉ T` the inequality holds with `C = 1` and the quotient is `1`.
8. `isRelativelyDense_compl_balls`. Take the radius `r = s/4`. If two points `z_{Lj}`, `z_{Lk}` have balls `B(·,s/(10√L))` that meet `B(z,s/(4√L))`, their distance is `< 2(1/4+1/10)s/√L < s/√L`; so there is at most one. The part of `B(z,s/(4√L))` that is removed has measure `≤ V(B(z_{Lj},s/(10√L)))`.
   The field `volume_ball` of `IsLocalized` (volume `(1±η)ω_mρ^m` for `ρ ≤ ρ₀(η)`), with `s₀ ≤ ρ₀`: the quotient of the two volumes is `≤ (1+η)/(1-η)(4/10)^m ≤ 1/2` for `m ≥ 1` and `η = 1/10`. So the density is `≥ 1/2`.
