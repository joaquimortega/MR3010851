# M03 — `GradientEstimate.lean` ((3.3), Remark 3.2)
Paper: quoted from Schoen–Yau. We prove the case that is used, for cylinders in `N = M × ℝ`, with Bernstein's method. Depends on M01, M02, `BL.exists_bochner`, `TauCeti…MaximumPrinciple`.

Notation: `u = ext S F a`, `u_s = ext S F (s·a)`, `u_ss`, `u_sss` similarly (M01.3). `P = energy = |∇u|² + u_s²`, `Δ_N = Δ + ∂_s²`, `⟨∇_N f, ∇_N g⟩ = ⟨∇f,∇g⟩ + f_s g_s`. By M01.4 `Δu = -u_ss`, `Δu_s = -u_sss`.

**Bochner for `N`:** `Δ_N P ≥ -2K P`, `K ≥ 0` the constant of `BL.exists_bochner`.
`Δ|∇u|² ≥ 2⟨∇u, ∇Δu⟩ - 2K|∇u|² = -2⟨∇u,∇u_ss⟩ - 2K|∇u|²`; `Δ(u_s²) = 2u_sΔu_s + 2|∇u_s|² = -2u_su_sss + 2|∇u_s|²` (`BL.laplaceBeltrami_sq`); `∂_s²|∇u|² = 2|∇u_s|² + 2⟨∇u,∇u_ss⟩` (expand with `BL.mgradient_sum_mul` and `real_inner_sum_smul_sum_smul`,
or differentiate the finite double sum); `∂_s²(u_s²) = 2u_ss² + 2u_su_sss`. The sum is `4|∇u_s|² + 2u_ss² - 2K|∇u|² ≥ -2KP`.
Also `Δ_N(u²) = 2P`.

**`exists_energy_le`.** First `ρ ≤ 1`. Let `η₁` be the cut-off of M02 for `(z, ρ)`, `θ(s) = b((s-t)/ρ)` with a fixed smooth `b : ℝ → [0,1]`, `b(0) = 1`, `b = 0` off `(-1,1)`, `|b'|,|b''| ≤ c`. `η = η₁θ`, `ζ = η²`, `Q = ζP + Au²`, `A = A₀/ρ²`.
With `c` a constant that depends only on `M`: `|∇_Nη| ≤ c/ρ`, `|Δ_Nη| ≤ c/ρ²`, so `|∇_Nζ|² = 4ζ|∇_Nη|² ≤ 4c²ζ/ρ²`, `|Δ_Nζ| = |2ηΔ_Nη + 2|∇_Nη|²| ≤ c'/ρ²`.
`Q` is continuous on the compact `Z = B̄(z,ρ) × [t-ρ,t+ρ]`; let `q = (w,s)` be a maximum point.
* `η(q) = 0`: `Q(q) = Au(q)² ≤ AB²`.
* `η(q) > 0`: then `d(z,w) < ρ`, `|s-t| < ρ`, so `q` is a local maximum of `Q` in `M × ℝ`: `∇_NQ = 0`, `ΔQ ≤ 0` (`TauCeti.laplaceBeltrami_nonpos_of_isLocalMax` for `Q(·,s)`), `∂_s²Q ≤ 0` (second derivative test for `Q(w,·)`). So `Δ_NQ ≤ 0`:
  `0 ≥ ζΔ_NP + 2⟨∇_Nζ,∇_NP⟩ + PΔ_Nζ + 2AP`, and `ζ∇_NP = -P∇_Nζ - 2Au∇_Nu`. Multiply by `ζ`:
  `0 ≥ ζ²Δ_NP - 2P|∇_Nζ|² - 4Au⟨∇_Nζ,∇_Nu⟩ + ζPΔ_Nζ + 2AζP ≥ -2KζP - 8c²ζP/ρ² - 8A|u|√P √ζ c/ρ - c'ζP/ρ² + 2AζP`  (`ζ ≤ 1`).
  If `A₀ ≥ 2K + 8c² + c'` (`ρ ≤ 1`), then `AζP ≤ 8Ac|u|√(ζP)/ρ`, so `√(ζP) ≤ 8c|u|/ρ` and `Q(q) ≤ (64c² + A₀)B²/ρ²`.
In both cases `P(z,t) ≤ Q(z,t) ≤ (64c² + A₀)B²/ρ²` (`η(z,t) = 1`).
Names: `TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax`, `contMDiff_norm_sq_mgradient`; `∂_s²Q ≤ 0` at a maximum: from `isLocalMin_of_deriv_deriv_pos` (if `Q'' > 0` and `Q' = 0` the point is also a local minimum, so `Q` is constant near it).
In Lean it is convenient to do the computation at `q` with real numbers: `X = ∇` parts in the inner product space `T_wM × ℝ`, or separately for the two components.
For `ρ > 1` apply the case `ρ = 1`; and `1/min(ρ,1) ≤ (1+ρ)/ρ`.

**`exists_abs_ext_sub_le`.** Let `C₁` be the constant above, `C₀, κ₀` those of M02, `κ = κ₀/2`. For `d(z,w') ≤ ρ/2`, `|s'-t| ≤ ρ/2` the cylinder of centre `(w',s')` and radius `ρ/2` is in the given one, so `√P(w',s') ≤ C₁(1+ρ/2)/(ρ/2) B ≤ 3C₁B/ρ`.
* Time: `|u(z,s) - u(z,t)| ≤ |s-t| sup|u_s| ≤ (3C₁/ρ)|s-t|B` (mean value theorem).
* Space: fix `s`; `v = η₁·u(·,s)` with `η₁` the cut-off for `(z, ρ/2)`. `v` is smooth on `M` and `|∇v| ≤ |∇η₁||u| + η₁|∇u| ≤ (2C₀/ρ + 3C₁/ρ)B` everywhere (both terms vanish off `B(z,ρ/2)`: there `η₁ = 0` in a neighbourhood or `∇η₁=0` at a minimum point). By `BL.abs_sub_le_of_norm_mgradient_le`
  `|v(w)-v(z)| ≤ (2C₀+3C₁)/ρ · d(z,w) B`, and `v = u(·,s)` at `z` and at `w` if `d(z,w) ≤ κ₀ρ/2 = κρ`.

## Implementation notes
* The computation at an interior maximum is the lemma `energy_at_max` (space and time derivatives separately, no tangent space of `M × ℝ`); the real-number inequality is `bernstein_ineq`.
* Constants: `D = C₀ + c` (`C₀` of M02, `c` a bound of `b'`, `b''` for a `ContDiffBump` `b`), `c₂ = 2C₀ + 2C₀² + 2c² + 2c`, `A₀ = 2K + 8D² + c₂ + 1`, `C² = 64D² + A₀`.
* `∂_s` of `|∇u|²` is taken from `HasDerivAt.norm_sq` for the `T_wM`-valued map `s ↦ ∇u(s)`; the double sum is used only for joint continuity.
* `exists_abs_ext_sub_le` has `C = 3C₁ + 2C₀`, `κ = κ₀/2`; off the ball `∇v = 0` by `mgradient_eq_zero_of_notMem_tsupport`.
* `exists_energy_le` is split into `exists_time_cutoff` (the function `θ`), `time_conditions_at_max` (`∂_sQ = 0`, `∂_s²Q ≤ 0`, with Tau Ceti's `deriv_deriv_nonpos_of_isLocalMax`),
  `energy_le_of_cutoffs` (the case `ρ ≤ 1`) and the reduction of `ρ > 1`.
