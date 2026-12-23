# rv1 — Sections 1–4 and necessity: M01–M06, M13, M14
Read: the PDF (Sections 1–5), the Lean files, their documents, and the statements in `CarlesonLS/BL` that the documents quote. "Checked in Lean" = compiled in a scratch file with `scripts/lbuild --file`. All other checks are by hand.

| Module | Verdict |
|---|---|
| M01 Defs, Extension | accept |
| M02 Cutoff | accept; one confused line in the document (6) |
| M03 GradientEstimate | accept; computation redone, correct |
| M04 SubMean | accept after removing an unused hypothesis (2); submean argument redone, correct |
| M05 Carleson | accept; `theorem46` has a much shorter proof (7) |
| M06 Necessity | accept |
| M13 Remarks | revise: unused hypothesis (3), wrong source in the document (4) |
| M14 Final | **revise: `gradNorm_eq` is false as stated (1)**; the theorems in `CLS.Final` are correct and faithful |

## Blocker
1. **`CLS.gradNorm_eq` (Final.lean).** `omit [I.Boundaryless] …` removes the hypothesis (`#check` confirms it), and the statement is then false. `gradNorm` uses `fderiv`, not `fderivWithin (range I)`.
   Counterexample: `M = [0,1]`, `I = 𝓡∂ 1`, `f(x) = x`, at `x = 0`. In the chart at `0`, `f ∘ (extChartAt I 0).symm` is `y ↦ min (max y₀ 0) 1` (checked in Lean), which is not differentiable at `0` (checked in Lean). So its `fderiv` is `0` and `gradNorm I f 0 = 0`, but `‖∇f(0)‖ ≠ 0` for every metric.
   The proof in M14.2 also needs the hypothesis: `BL.metricMatrix_eq` assumes `[I.Boundaryless]`.
   **Fix:** delete `[I.Boundaryless]` from that `omit` list: `omit [CompactSpace M] [IsRiemannianManifold I M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in`. Nothing else changes: every use in `Final` is boundaryless.

## Major
2. **`CLS.integral_norm_mgradient_sq_le` (SubMean.lean): `hΛ : 0 ≤ Λ` is not used.** `integral_norm_mgradient_sq` and `integral_sq_eq_sum` hold for every `Λ`, and `0 ≤ s_i ≤ Λ` gives `s_i² ≤ Λ²` (the sum inequality without `hΛ` is checked in Lean; for `Λ < 0` both sums are empty). The linter would report it, and `GUIDE_impl` tells the implementer to stop.
   **Fix:** delete `(hΛ : 0 ≤ Λ)`; keep `{Λ : ℝ}`.
3. **`CLS.remark55` (Remarks.lean): `hA : ∀ L, MeasurableSet (A L)` is not used.** Both directions use only monotonicity of `V.real` and volumes of balls.
   **Fix:** delete `(hA : ∀ L, MeasurableSet (A L))`. (`hL₀` is needed: for `L₀ < 1` the right side speaks of values of `L` that `IsRelativelyDense` does not control.)
4. **Document M13.4 (`kernel_diag_asymptotic`): wrong source.** The field `weyl` of `IsLocalized` is `∃ κ > 0, …`: the constant is not known, so it cannot be compared with `weylConstant m`.
   **Fix:** use `BL.SpectralSystem.IsLaplace.weyl h hm hη` (`BL/Manifold/Weyl.lean`), whose constant is `(4π)^(-m/2) / Γ(m/2+1)`, and prove `(4π)^(-m/2) / Γ(m/2+1) = weylConstant m` for `1 ≤ m` (true; checked in Lean with `Real.Gamma_add_one`, `Real.mul_rpow`, `field_simp`). Take `L₀ = max 1 (Λ₀²)`.
   M13.5: with the same `κ`, `BL.SpectralSystem.IsLocalized.tendsto_finrank` gives the limit `κ * V(M)` directly; compose with `√L → ∞` and commute the product.

## Minor
5. **Measurability of `A` can be dropped** in `proposition57` (last clause), `proposition58`, `proposition511`, `theorem56`, `theorem56_on`, `Final.theorem11`, `Final.proposition57`. The paper says "any subset `A ⊂ M`". `V` is finite, so `V.restrict (toMeasurable V A) = V.restrict A` and `V.real (toMeasurable V A ∩ B) = V.real (A ∩ B)` for `B` measurable (both checked in Lean: `Measure.restrict_toMeasurable`, `Measure.measure_toMeasurable_inter`). So both sides of the theorem are unchanged when `A` is replaced by `toMeasurable V (A L)`. Optional; the present statements are true.
   If the hypothesis stays in `theorem56_on`, `∀ L ∈ T, MeasurableSet (A L)` is enough.
6. **M02, choice of `κ`.** "`κ = 1/(4D²)·κ'`" uses an undefined `κ'` and is replaced in the next line. Delete it and state only `κ_p = min(t_p/2, 1/(2D²))`; this works. `t_p` comes from `IsCompact.exists_thickening_subset_open`. For `Δη = 0` off the support use `TauCeti…laplaceBeltrami_eq_zero_of_notMem_tsupport`. `M` may be empty here: take the maximum of the constants with `1`.
7. **M05.4, `theorem46`.** It follows from the vendored `BL.SpectralSystem.IsLocalized.theorem3` applied to `⟨fun L ↦ Z.card (L^2), fun L ↦ Z.pt (L^2)⟩`. I compiled this complete proof (about 30 lines, `scratch/rv1_theorem46.lean`, not committed). Replace the written proof by it; the colouring and the reindexing by colours are then not needed.
8. **`remark512_integral`: the power.** The paper prints `∫_{S¹}|p_n| dV ≤ 2∫_{A_n}|p_n| dV`, without squares; the Lean statement has squares, as in (5.7). Both are true. Proposed statement: add `(q : ℕ)` and write `‖…‖ ^ q` in both integrals; this contains the printed one (`q = 1`) and the present one (`q = 2`).
   Proof, simpler than the one of M13.1: `θ ↦ θ + π` changes `z` to `-z`, so it preserves `|p_n|` and the measure and sends `A` to the upper half circle; `{Im z = 0}` has two points.
9. **`corollary33` (SubMean and Final): `[Nonempty M]` is not needed.** M03, `E_eq` and the spectral gap do not use it. Delete it from `CLS.corollary33`; in `Final` add `omit [Nonempty M] in`.
10. **M03, names.** The lemma is `TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax` (needs `ContMDiffAt … 2` and an interior point); it needs a `public import` of `…Riemannian.MaximumPrinciple`. Smoothness of `|∇u|²`: `contMDiff_norm_sq_mgradient`.
    I did not find the necessary condition `∂_s²Q ≤ 0` at a maximum as a lemma for functions on `ℝ`. Derive it from `isLocalMin_of_deriv_deriv_pos`: if `Q'' > 0` and `Q' = 0`, the point is also a local minimum, so `Q` is constant near it and `Q'' = 0`.
11. **M13.8.** `volume_ball` gives an unknown constant `c₀` and an additive error `η r^m`: apply it with `η = c₀/10`, and choose `s₀` with `s₀/4 < r₀` (strict). Then the quotient is `≤ (1.1/0.9)(0.4)^m < 1/2`. Optional: the paper has any separation constant `s`; one could add that for every `s` the density condition holds for `L ≥ L₀(s)`.
12. **`laplaceBeltrami_ext`**: the docstring says `Δ_M h + ∂²h/∂t² = 0`, the statement is `Δ_M h = -ext(s²a)`. Add "(use `hasDerivAt_ext` twice)".
13. **Coverage.** `kernel_diag_asymptotic` (Section 2, (2)) is not in `Final` nor in the comparator list, although (3) is. Add it in coordinates, or say in the README why not.

## What was recomputed
* **M01.** `proposition31`: constants `2r e^{∓2r}`, for every `r > 0`. Correct.
* **M03, Bochner.** `Δ|∇u|² + Δ(u_s²) + ∂_s²|∇u|² + ∂_s²(u_s²) = 4|∇u_s|² + 2u_ss² + (Bochner remainder ≥ -2K|∇u|²)`: the terms `∓2⟨∇u,∇u_ss⟩` and `∓2u_su_sss` cancel. `Δ_N(u²) = 2P`. Correct.
* **M03, maximum.** From `ζ∇P = -P∇ζ - 2Au∇u`: `0 ≥ ζP(2A - 2K - (8c²+c')/ρ²) - 8Ac|u|√(ζP)/ρ`. With `A = A₀/ρ²`, `A₀ ≥ 2K+8c²+c'`, `ρ ≤ 1` the bracket is `≥ A`, so `√(ζP) ≤ 8c|u|/ρ` and `Q ≤ (64c²+A₀)B²/ρ²`. Correct. One needs `A₀ > 0` (take `c ≥ 1`). The maximum point is interior because `η > 0` there. `ρ > 1` is reduced to `ρ = 1`. Correct.
* **M03, Lipschitz.** `(1+ρ/2)/(ρ/2) ≤ 3/ρ`; the product `η₁u` has gradient `≤ (2C₀+3C₁)B/ρ` everywhere; `κ = κ₀/2 < 1/2`. The total is the sum of the space and time parts. Correct.
* **M04.1.** `δ` is 1-Lipschitz for the maximum distance, so `δ ≥ d/2` on `C̄(q₀;d/2)`, `|u| ≤ 2ⁿb` there; M03 with radius `d/2 ≤ 1`; `4C₁κ₁2ⁿ ≤ 1/2`; the small cylinder is in `C(z,t;ρ)`; `κ₁d ≤ 1` for the volume bound. The powers add to `d^{m+1}`. Correct, uniform in `F, a, z, t, ρ`.
* **M04.2–4.** Powers `Λ^{m+1}`, `Λ^{m+3}`, then `Λ^{m+3}·Λ⁻¹ = Λ^{m+2}`. Correct, also for `r > 1`.
* **M04.5.** With `ρ = 1/σ`, possibly `> 1` (allowed by `exists_energy_le`), `|h| ≤ eB`. The gap `s₁` is needed and exists. `l = 0` is correct.
* **M05.** `lemma44` and `theorem42` hold for all measures, also infinite ones: either side of the equivalences gives finiteness. `finrank > 0` for `L ≥ 1`, so there is no division by `0`. The factor `Λ^{m+1}·k⁻¹·Λ⁻¹` is bounded.
* **M06.** `H ∈ C^{N-1}`, decay `k = N-1 ≥ j+3`: enough for `hasFourierTail_of_decay` (`j+2`). `rieszMultiplier N x = 0` for `|x| ≥ 1` since `N ≥ 4`. Lower bound `4^{-N}K_{Λ/√2}`, two cases: correct, also for `N = 0`. Tail exponent `2j - m = m+2 > 0`. `C₁` depends on `ε` only (and `M`), as the paper allows. `proposition58` is correct.
* **M13.** `remark55`, `theorem56_on`: correct, with balls of radius `> 1` treated by `min(·,1)`. `weylConstant` is the constant of the paper.
* **Junk values.** Quotients `0/0` do not occur: balls have positive finite volume. Dimension 1 is covered by all proofs. `spectralSpace_eq` needs `0 ≤ L` (for `L < 0` the left side is `0`, the right side the constants).

## Faithfulness of `Final`
`theorem11`, `theorem12`, `theorem42`, `lemma44`, `theorem46`, `proposition34`, `corollary33`, `proposition57`, `tendsto_finrank` say what the paper prints, with `m ≥ 1` instead of `m ≥ 2` and `o(L^{m/2})` in the last. `inf_L` is over all real `L ≥ 1`. Definition 5.3 is the one-sided inequality; the other half of (1.2) is trivial. Definition 4.5 asks `m_L → ∞`; it is dropped, which is more general.

## NOTEBOOK candidates, checked against the PDF
* Lemma 4.4: hypothesis (2) for the radius `c` is used for the radius `5c`. Confirmed.
* Corollary 3.3: small `λ > 0` needs the spectral gap. Confirmed.
* Remark 5.5 and the example after it fail for small `L`. Confirmed.
* New, small: Lemma 3.5 is proved with the integral over the cylinder of radius `r̃ = 2r`, not `r`; apply the argument with `r/2`.
* New, small: Remark 5.12 has `|p_n|` where (5.7) has squares; true for every power.
