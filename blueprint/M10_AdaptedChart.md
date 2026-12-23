# M10 — `AdaptedChart.lean`
Depends on M08 (0, 1), M09, `BL.Manifold.{Setup,Chart,Bridge,Volume}`.
1. **`nonempty_adaptedChart`.** `ψ = extChartAt I p`, `y₀ = ψ(p)`, `m = finrank ℝ E`. The inner product of `T_pM = E` has an orthonormal basis `v₁,…,v_m`; `L : ℝ^m → E`, `L(x) = ∑x_iv_i`, a linear isomorphism. `Θ(x) = ψ⁻¹(y₀+Lx)` (as a total function `(extChartAt I p).symm`). The pulled back metric `g̃_{ij}(x) = ⟨dΘe_i,dΘe_j⟩` satisfies `g̃(0) = 1`
   (`mfderiv` of `ψ⁻¹` at `y₀` is the identity, `TauCeti`'s `chartGramMatrix`/`BL.metricMatrix_eq` in the basis `finBasis`; `g̃ = PᵀgP`, `P` the matrix of `L` in `finBasis`).
   * `J = √det g̃`, `A = J g̃⁻¹`: smooth on a small ball, `A` symmetric, `J(0) = 1`, `A(0) = 1`.
   * `dist_le`, `le_dist`: near `p` the chart `Θ` is `(1+ε)`-bi-Lipschitz: Tau Ceti `Geometry/Manifold/Riemannian/MetricBridge.lean`, `exists_open_lipschitzOnWith_extChartAt_tangentSpace` (for `le_dist`) and `exists_open_edist_le_mul_edist_extChartAt_tangentSpace` (for `dist_le`), both with `r = 2`, at the centre `p`; `symmL_trivializationAt_self` identifies the trivialization at the centre with the identity. They are composed with `L`, which is an isometry from `ℝ^m` to `(E,⟨,⟩_p)`.
   * `ball_subset`: `Θ(B(0,R'))` is a neighbourhood of `p`, so it contains `B(p,t)`. For `R ≤ min(R',2t)` and `q ∈ B(p,R/2)`: `q = Θ(x)`, `|x| ≤ 2d(p,q) < R`.
   * `measure_image`: `BL.isVolume_iff` (`IsVolume I (riemannianVolume I M)`: the lower integral of the density over the image in the chart, for the Haar measure of `finBasis`) and the linear change of variables, `J = |det L|·density`.
   * `contDiffOn_comp`: composition of smooth maps. `divForm_comp`: the formula of the Laplacian in the chart in divergence form (`BL.laplacian_eq` is at the centre of a chart; for all points of one chart see the proof of `BL.exists_laplaceBeltrami_chart` and `sum_fderiv_chartVolumeDensity_mul_chartInvGramMatrix`), and its invariance by the linear change `L`:
     `∑∂_i(√g g^{ij}∂_ju)` in the variables `y = Lx`.
   * At the end shrink `R` so that all the conditions hold; every field is monotone in `R` except `ball_subset`, treated above.
2. **`volume_zeros_of_mem`.** *Flatness on `M`*: `f` is flat at `p` if `f∘Θ` is flat at `0`, `Θ` an adapted chart at `p`; by `dist_le`/`le_dist` this means `f(q) = O(d(p,q)^n)` for all `n`, independent of the chart.
   (a) If `f` is smooth and flat at `p`, `Δf` is flat at `p`: `(Δf)∘Θ = J⁻¹divForm A(f∘Θ)` and M08.0.
   (b) `f = ∑_ju_j`, `j = 1..k`, `Δu_j = -λ_ju_j`, the `λ_j` distinct (group `∑_ic_iφ_i` by `s_i²`). If `f` is flat at `p`, so is each `u_j`: `∏_{i≠j}(Δ+λ_i)f = ∏_{i≠j}(λ_i-λ_j)u_j`. In Lean: induction on the number of distinct eigenvalues: `(Δ+λ_k)f = ∑_{j<k}(λ_k-λ_j)u_j` is flat, so `u_1,…,u_{k-1}` are flat, and `u_k = f-∑`.
   (c) If `Δu = -λu` and `u` is flat at `p`, then `u = 0` near `p`: `v = u∘Θ` satisfies `divForm A v + λJv = 0` on `B(0,R)`; M09.
   (d) Then `u = 0`: `Z = {p : u = 0 near p}` is open and nonempty; closed: if `p ∈ closure Z`, `v = u∘Θ` has points `x_n → 0` near which it vanishes, so all the derivatives of `v` vanish at `x_n` and by continuity at `0`, so `v` is flat at `0` (M08.0), and (c). `M` is connected (it is not in the vendored files: `riemannianEDist I p q = edist p q < ⊤`, and `exists_lt_of_riemannianEDist_lt`, Mathlib `PathELength`, gives a `C¹` path from `p` to `q`).
   (e) If `V{f = 0} > 0`: finitely many sets `Θ_p(B(0,R_p/8))` cover `M` (they contain `B(p,R_p/16)`), so for one of them `{x : f(Θ_p x) = 0}` has positive measure (`measure_image`), and M08.1 gives a point `x` where `f∘Θ_p` is flat; then `f` is flat at `Θ_p(x)` in the sense of distances (write this as a lemma: `d(Θx,p) ≤ 2|x| < R/4`, so `B(Θx,R/4) ⊆ B(p,R/2) ⊆ Θ(B(0,R))`; for `q' = Θ(y)` in this ball `|y-x| ≤ 2d(q',Θx)`, so `f(q') = O(|y-x|^n) = O(d(q',Θx)^n)`). By (b)–(d) every `u_j = 0`, so `f = 0`. Contradiction.

## Implementation notes
* The facts on flat functions of M08.0 are used from `ZeroSet.lean` (`isFlatAt_of_iteratedFDeriv_eq_zero`, `IsFlatAt.fderiv_apply`).
* `J = |det P| √det g` and `A = |det P| · P⁻¹ (√det g · g⁻¹) P⁻ᵀ`, `P` the matrix of the orthonormal basis of
  `T_pM` in `finBasis`; the pulled back metric `PᵀgP` is used only at the centre.
* Quality pass: the chart is built from the private `tangentOrtho`, `orthoBasis`, `linearCoords`, `chartParam`,
  `exists_radius_dist_chartParam`, `exists_radius_chartParam`, `transpose_mul_chartGramMatrix_mul`,
  `abs_det_mul_chartVolumeDensity`, `isSymm_chartCoeff`, `chartCoeff_center`. `AdaptedChart.continuousOn_Θ` is public.
  `preconnectedSpace_of_isRiemannianManifold` uses Tau Ceti's `joined_of_riemannianEDist_lt_top`.
