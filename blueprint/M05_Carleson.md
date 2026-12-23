# M05 — `Carleson.lean` (Section 4)
Depends on M01, M04, `BL.Estimates`, `BL.PlancherelPolya` (`exists_colouring`). `Λ = √L ≥ 1`, `k = finrank (S.E Λ)`, `cΛ^m ≤ k ≤ CΛ^m`, `cr^m ≤ V(B(z,r))` for `r ≤ 1`, `V(B(z,r)) ≤ Cr^m`.
1. `lemma44`. (⇒) `B(ξ,c/Λ) ⊆ B(ξ,1/Λ)`. (⇐) Let `Y` be a maximal subset of `B(ξ,1/Λ)` with `d(y,y') ≥ c/Λ` for `y ≠ y'`. The balls `B(y,c/(2Λ))` are disjoint and contained in `B(ξ,2/Λ)`: `#Y·c₀(c/2Λ)^m ≤ C(2/Λ)^m`, so `#Y ≤ N(c)` (this also shows that a maximal `Y` exists; or `exists_card_ball_le`).
   By maximality the balls `B(y,c/Λ)`, `y ∈ Y`, cover `B(ξ,1/Λ)`. So `μ_L(B(ξ,1/Λ)) ≤ N·C/k`. (The paper uses the `5r`-covering lemma with balls of radius `c/Λ` and then needs (2) for the radius `5c`; one must start with `c/5`.)
2. `theorem42` (⇐). `μ_L` is finite: finitely many balls of radius `1/Λ` cover `M`. (3.1) with `r = 1`: `f(z)² ≤ CΛ^{m+1}∫_I∫_{B(z,1/Λ)}h²`, `I = (-1/Λ,1/Λ)`. Integrate in `μ_L` (lower integrals), Tonelli (`μ_L` finite, `χ_{d(z,w)<1/Λ}` measurable):
   `∫⁻f²dμ_L ≤ CΛ^{m+1}∫_I∫_M h(w,s)²μ_L(B(w,1/Λ)) ≤ CΛ^{m+1}(C/k)∫_I∫_Mh² ≤ C'Λ·2e²Λ⁻¹∫f²` (Prop. 3.1).
   (⇒) Let `f = K_Λ(ξ,·) ∈ S.E Λ`: `∫f² = K_Λ(ξ,ξ)`, `cΛ^m ≤ f(ξ) = K_Λ(ξ,ξ) ≤ CΛ^m`. By Prop. 3.4 and `BL.abs_sub_le_of_norm_mgradient_le`: `|f(w)-f(ξ)| ≤ d(ξ,w)C√kΛ√(K_Λ(ξ,ξ)) ≤ C₂Λd(ξ,w)Λ^m`. For `d(ξ,w) < c₀/Λ`, `c₀ = min(1/2, c/(2C₂))`: `f(w) ≥ cΛ^m/2`.
   So `(c²/4)Λ^{2m}μ_L(B(ξ,c₀/Λ)) ≤ ∫⁻f²dμ_L ≤ C·CΛ^m`, hence `μ_L(B(ξ,c₀/Λ)) ≤ C'Λ^{-m} ≤ C''/k`; then `lemma44`. (The paper argues by contradiction with a sequence; it is the same computation.)
3. `remark43`: `cΛ^{-m} ≤ V(B(ξ,1/Λ)) ≤ CΛ^{-m}` and `k ≃ Λ^m`.
4. `theorem46`. **Use the vendored `BL.SpectralSystem.IsLocalized.theorem3`** for the family `L ↦ Z(L²)`; the complete proof is in `scratch/rv1_theorem46.lean` of the main folder (written by the referee). The proof of the paper is the following. Apply 2 to `μ_L = (1/k)∑_jδ_{z_{Lj}}`: `∫⁻f²dμ_L = (1/k)∑_jf(z_{Lj})²`, so (4.2) is `IsCarleson`, that is `#{j : z_{Lj} ∈ B(ξ,1/Λ)} ≤ C` for all `L, ξ`.
   (⇒) Points of one colour are `ε/Λ`-separated: at most `C(1+1)^m` of them are in `B(ξ,1/Λ)` (`exists_card_ball_le` with `R = 1`, applied to the points of that colour reindexed by `Fin`), and there are `N` colours.
   (⇐) At most `N₀` points in each ball of radius `1/Λ`: colour with `BL.exists_colouring` for the relation `d(z_{Lj},z_{Lk}) < 1/Λ`; `N = N₀+1`, `ε = 1`.
5. `remark47`: `⟨f,K_Λ(z,·)⟩ = f(z)` (`reproducing`), `∫K_Λ(z,·)² = K_Λ(z,z) ≃ Λ^m ≃ k`.

## Implementation notes
* `lemma44`: the maximal separated set is obtained with `Nat.findGreatest` from the bound of `exists_card_ball_le`.
* `theorem46` is the referee's proof through the vendored `theorem3`.
* NOTEBOOK: in Lemma 4.4 the paper's `5r`-covering needs condition (2) for the radius `5c`; one must start with `c/5`.
* `theorem42` is `ballCondition_of_isCarleson` (with `exists_le_K_of_mem_ball`, the lower bound of the kernel near the diagonal) and `isCarleson_of_ballCondition`
  (with `lintegral_setLIntegral_dist_lt_le`, the Tonelli step, and `ofReal_setIntegral_cylinder`).
