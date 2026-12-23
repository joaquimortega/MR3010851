# M13 — `Remarks.lean`
Depends on M05, M12, `BL`.
1. `remark512_integral`. `θ ↦ θ+π` changes `z` into `-z`, so it preserves `|az^n+bz̄^n|` and the measure, and it sends the lower half circle to the upper half circle. `{Im z = 0}` has two points.
2. `remark512_not_isRelativelyDense`. `z₀ = i` (`θ = π/2`), `L` large with `r/√L < π/2`: the ball is in the upper half circle, the quotient is `0 < ρ`.
3. `IsLogvinenkoSereda.complex`, `IsCarleson.complex`: `|u+iv|² = u²+v²`, add the two inequalities (`u², v²` integrable; `ofReal_add`).
4. `kernel_diag_asymptotic`: `BL.SpectralSystem.IsLaplace.weyl h hm hη` (`BL/Manifold/Weyl.lean`), with the constant `(4π)^(-m/2)/Γ(m/2+1)`, which is equal to `weylConstant m` for `m ≥ 1` (`Real.Gamma_add_one`, `Real.mul_rpow`). `L₀ = max 1 (Λ₀²)`.
5. `tendsto_finrank`: `BL.SpectralSystem.IsLocalized.tendsto_finrank` with the same constant, composed with `√L → ∞`.
6. `remark55`. (⇒) the first part is clear; `V(A_L) ≥ ρV(B(z,r/√L)) ≥ ρV(B(z,min(r/√L₀,1))) ≥ δ`. (⇐) `r' = max(r,(diam M+1)√L₀)`. If `L ≥ L₀`: `V(A_L∩B(z,r'/√L)) ≥ ρV(B(z,r/√L)) ≥ ρcV(B(z,r'/√L))` with `c = c(r,r')` (volume bounds, radii possibly `> 1`: use `min(·,1)` and `V(M)`).
   If `L < L₀`: `r'/√L > diam M`, the ball is `M` and the quotient is `V(A_L)/V(M) ≥ δ/V(M)`.
7. `theorem56_on`: M12.4 for `A'_L = A_L` if `L ∈ T`, `A'_L = M` if not. For `L ∉ T` the inequality holds with `C = 1` and the quotient is `1`.
8. `isRelativelyDense_compl_balls`. The radius of the density is `r = s`. Let `σ = s/√L`, `z ∈ M`. If `d(z,z_{Lj}) ≥ σ/5` for all `j`, then `B(z,σ/10) ⊆ A_L`. If not, let `d(z,z_{Lj}) < σ/5`. `M` is connected (M10.2(d)) and `diam M ≥ s ≥ σ`, so some point is at distance `≥ σ/2` of `z_{Lj}`, and there is `y` with `d(y,z_{Lj}) = 3σ/10`.
   `B(y,σ/10)` does not meet `B(z_{Lj},σ/10)`, nor `B(z_{Lk},σ/10)`, `k ≠ j` (`d(y,z_{Lk}) ≥ σ-3σ/10`), and `B(y,σ/10) ⊆ B(z,σ)`. So the density is at least `min_yV(B(y,σ/10))/V(B(z,σ)) ≥ c`, by `exists_le_volume` (radius `min(σ/10,1)`) and `exists_volume_le`, and `σ ≤ s`.

## Implementation notes
* Connectedness of `M` is `preconnectedSpace_of_isRiemannianManifold` (from `exists_lt_of_riemannianEDist_lt`). New public lemma `weylConstant_eq`.
* Quality pass: the lower volume bound is `exists_mul_min_pow_le_volume_ball` of `Sufficiency.lean`.
