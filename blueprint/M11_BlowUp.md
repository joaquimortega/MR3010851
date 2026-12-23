# M11 — `BlowUp.lean` ((5.4), Steps 1–5 of Proposition 5.11)
Depends on M03, M04, M07, M08, M10. The paper defines `D` with the radius `r/√L` and "works with 1/2 instead of 1"; we take the radius `64r/√L`, which makes room for the distortion of the chart. The paper uses the exponential map at `w_n`; we use one chart at the limit point `w₀` (Remark 5.10).

**Step 1.** Suppose it is false. For each `n ≥ 1` (with `Λ₀ = C = n`) there are `Λ_n ≥ n`, `f_n ∈ S.E Λ_n`, `A_n`, `w_n ∈ goodSet S Λ_n ε (64r/Λ_n) f_n` with density `≥ δ` and `f_n(w_n)² > (n/V(B(w_n,ρ_n)))∫_{A_n∩B(w_n,ρ_n)}f_n²`, `ρ_n = r/Λ_n → 0`. So `f_n(w_n) ≠ 0`; `c_n = 1/|f_n(w_n)|`. `M` is compact: pass to a subsequence with `w_n → w₀`.
Let `(Θ,R,J,A)` be an adapted chart at `w₀`. For `n` large `w_n = Θ(x_n)`, `|x_n| ≤ 2d(w_n,w₀) → 0`, and `|x_n|+16ρ_n < R/2`, `d(w_n,w₀)+ρ_n ≤ R/2`, `64ρ_n ≤ 1`.

**Step 2.** `ℝ^{m+1} = EuclideanSpace ℝ (Fin m ⊕ Unit)`, points `X = (x,s)`. `G_n(x,s) = c_nh_n(Θ(x_n+ρ_nx),ρ_ns)`, `h_n = harmonicExt S Λ_n f_n`, for `|x|,|s| < 16`. `d(Θ(x_n+ρ_nx),w_n) ≤ 2ρ_n|x| < 32ρ_n`.
*Bound*: M04.1 at `(z,t)`, `d(z,w_n) ≤ 32ρ_n`, `|t| ≤ 32ρ_n`, radius `32ρ_n ≤ 1`: `h_n(z,t)² ≤ C(32ρ_n)^{-(m+1)}∫_{|s|<64ρ_n}∫_{B(w_n,64ρ_n)}h_n² ≤ C'·f_n(w_n)²/ε`, by the definition of `D` and `V(B(w_n,64ρ_n)) ≤ Cρ_n^m`. So `|G_n| ≤ B`, `B` independent of `n`.
*Equation*: with `A_n'(X) = diag(A(x_n+ρ_nx), J(x_n+ρ_nx))`, `divForm A_n' G_n = 0`: `divForm A(h(·,t)∘Θ) = J·(Δh)∘Θ = -J∂_t²h` (M01.4, `divForm_comp`), and `J` does not depend on `s`. Both terms have the factor `c_nρ_n²`.
`A_n' → 1` with its first derivatives, uniformly on `|X| < 16` (`A, J` smooth near `0`, `A(0) = 1`, `J(0) = 1`, `x_n → 0`, factor `ρ_n`).

**Step 3.** *Equicontinuity*: `|x|,|s| ≤ 8`: `d(z,w_n) ≤ 16ρ_n`; M03 (Lipschitz) on the cylinder of radius `16ρ_n`, where `|h_n| ≤ B/c_n`: for `|x-x'| ≤ 8κ`, `|s-s'| ≤ 8κ`, `|G_n(X')-G_n(X)| ≤ (C/(16ρ_n))(2ρ_n|x-x'|+ρ_n|s-s'|)B ≤ CB|X-X'|`. Arzelà–Ascoli on `closedBall 0 8`: a subsequence converges uniformly to `G₀`, continuous.

**Step 4.** M07 on `Ω = ball 0 8`: `G₀` is harmonic, so real analytic (`HarmonicOnNhd.analyticOnNhd`). `|G_n(0)| = 1`, so `|G₀(0)| = 1`. `F₀(x) = G₀(x,0)` is analytic on `B(0,8) ⊆ ℝ^m`, `F₀(0) ≠ 0`; M08.2: its zeros in `B(0,8)` are a null set.

**Step 5.** `F_n(x) = G_n(x,0) = c_nf_n(Θ(x_n+ρ_nx)) → F₀` uniformly on `closedBall 0 2`. `B_n = {x ∈ closedBall 0 2 : Θ(x_n+ρ_nx) ∈ A_n∩B(w_n,ρ_n)}`, `W_n(x) = J(x_n+ρ_nx)`. `B(w_n,ρ_n) ⊆ B(w₀,R/2) ⊆ Θ(B(0,R))` and `le_dist` give `Θ({x_n+ρ_nx : x ∈ B_n}) = A_n∩B(w_n,ρ_n)`.
`measure_image` and the change `x ↦ x_n+ρ_nx`: `∫_{B_n}W_n = ρ_n^{-m}V(A_n∩B(w_n,ρ_n)) ≥ δρ_n^{-m}V(B(w_n,ρ_n)) ≥ δc₁ > 0`, and `∫_{B_n}F_n²W_n = c_n²ρ_n^{-m}∫_{A_n∩B(w_n,ρ_n)}f_n² < ρ_n^{-m}V(B(w_n,ρ_n))/n ≤ C/n → 0`. M08.4 (`R = 2`) is contradicted. ∎

*Change of variables for integrals* (a lemma to prove first): the image under `Θ` of `J dx` on `B(0,R)` is `V` restricted to `Θ(B(0,R))` (`measure_image` with `s = Θ⁻¹T∩B(0,R)`; `Θ` is continuous on the ball by `dist_le`), so `∫_{Θ(s)}g dV = ∫_s(g∘Θ)J` for measurable `s ⊆ B(0,R)`.

*Suggested lemmas*: (i) sequences from the negation, with all the "for `n` large" conditions obtained by passing to a tail; (ii) bound on `|h_n|`; (iii) equation for `G_n`; (iv) Ascoli; (v) `F₀` analytic; (vi) Step 5.

## Implementation notes
* Files: `BlowUp/Tools.lean` (`ℝ^{m+1}`, the equation `BlowUp.divForm_rescaled`, convergence of the coefficients, Arzelà–Ascoli),
  `BlowUp/Steps.lean` (change of variables, the bounds, harmonicity of the limit, Step 5), `BlowUp.lean` (assembly).
* The equation of `G_n` is computed directly for the finite sum `∑ b_i e^{λ_i ρ s} ψ_i(a + ρx)`; no separate change-of-variables lemma for `divForm`.
* The tail is taken once, before Ascoli, together with the condition `d(w_n, w₀) + ρ_n ≤ R/2` (F12). The constant `n + 1` of the negation is kept as a sequence `N_n → ∞`.
* Quality pass: `BlowUp.divForm_rescaled` uses private lemmas for the derivatives of `BlowUp.rescaled` and the
  private `BlowUp.flux`. Step 5 uses, in `Steps.lean`, the private `AdaptedChart.rescaledSet` (the set `B_n`) with
  `image_rescaledSet`, `setIntegral_inter_ball_eq` (change of variables) and `setIntegral_rescaledSet_sq_le`.
  `BlowUp.norm_add_smul_le` is the common bound `‖a + ρ y‖ ≤ ‖a‖ + ρ T`.
