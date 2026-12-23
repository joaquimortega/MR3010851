# M09 — `UniqueContinuation.lean` (strong unique continuation; it closes a gap in the paper)
Depends on: `divForm` (M07), `IsFlatAt` (M08), Mathlib. `X = EuclideanSpace ℝ ι`, `d = card ι`.

**Reductions.** (i) If `d = 0`, `X` is a point and flatness with `n = 1` gives `u(0) = 0`. Let `d ≥ 1`. (ii) Take a smooth cut-off `χ`, `χ = 1` on `B(0,R/4)`, supported in `B(0,R/2)`; replace `A` by `1 + χ(A-1)`, `V` by `χV`, `u` by `χu` (extended by `0`). Now everything is `C^∞` on `X`, `A` is symmetric everywhere, `A(0) = 1`, and the equation holds on `B(0,R₁)`, `R₁ = R/4`.
(iii) There is `C₀` with `|A(x)-1| ≤ C₀|x|`, `|DA| ≤ C₀`, `|V|, |DV| ≤ C₀`. Decrease `R₁ ≤ 1` so that `C₀R₁` (times `d²`) `≤ 1/2`: `½|ξ|² ≤ ⟨A(x)ξ,ξ⟩ ≤ 2|ξ|²` for `|x| ≤ R₁`. All the integrals below are over `|x| ≤ √s`, `0 < s ≤ s₀ < R₁²`. `C` denotes constants independent of `s`.

**Notation.** `ϱ = |x|²`, `w = max(s-ϱ,0)`. `q = ⟨A∇u,∇u⟩`, `y = ⟨Ax,∇u⟩ = ⟨A∇u,x⟩`, `μ = ⟨Ax,x⟩/ϱ` for `x ≠ 0`, `μ(0) = 1`; `½ ≤ μ ≤ 2`, `|μ-1| ≤ C|x|`. `U = Ax/μ`: `⟨U,x⟩ = ϱ`, `⟨U,∇u⟩ = y/μ`.
`U` is smooth for `x ≠ 0`; `U(x) = x + O(|x|²)`, so `U` is differentiable at `0` with `DU(0) = 1`. For `x ≠ 0`: `|∇μ| ≤ C` (`μ-1 = ⟨(A-1)x,x⟩/ϱ`, numerator `O(|x|³)` with derivative `O(|x|²)`), so `DU = (A + (DA)x)/μ - Ax⊗∇μ/μ² = 1 + O(|x|)`. In particular `DU` is bounded.

**The integrals.** `H = ∫μu²w²`, `D = ∫qw³`, `K = ∫Vu²w³`, `I = D-K`, `Y = ∫uyw²`, `G = ∫(y²/μ)w²`. As functions of `s` they are differentiable, `(w^k)' = kw^{k-1}` (`k ≥ 2`): `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, dominating by a constant on `B(0,√s₀')`.
Divergence theorem: `∫∂_iF = 0` for `F` with compact support, differentiable everywhere, with integrable derivative (`integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable` or `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` with one factor a cut-off equal to `1`). `∇(w^k) = -2kw^{k-1}x`.

1. `I = 6Y`. `0 = ∫div(w³uA∇u) = ∫w³(q + u·div(A∇u)) - 6∫w²uy`, and `div(A∇u) = -Vu` on the support of `w`.
2. `sH' = (2+d/2)H + Y + e₁`, `|e₁| ≤ C√sH`. `sH' = 2∫μu²sw = 2∫μu²w² + 2∫μϱu²w` (`s w = w² + ϱw`), `μϱ = ⟨Ax,x⟩`, and `0 = ∫div(w²u²Ax) = ∫w²(u²div(Ax) + 2uy) - 4∫w⟨Ax,x⟩u²`. So `2∫⟨Ax,x⟩u²w = ½∫w²u²div(Ax) + Y`, `div(Ax) = dμ + O(|x|)`.
3. `sD' = (2+d/2)D + 6G + e₂`, `|e₂| ≤ C√s(D+H)`. `sD' = 3∫qsw² = 3D + 3∫qϱw²`. Let `T = qU - 2(y/μ)A∇u`; `⟨T,x⟩ = qϱ - 2y²/μ`. `0 = ∫div(w³T) = ∫w³div T - 6∫w²⟨T,x⟩`, so `3∫qϱw² = ½∫w³div T + 6G`.
   `div T = q div U + ⟨U,∇q⟩ - 2⟨∇⟨U,∇u⟩,A∇u⟩ - 2(y/μ)div(A∇u)`. `⟨U,∇q⟩ = ⟨(∂_UA)∇u,∇u⟩ + 2⟨D²u U,A∇u⟩` and `⟨∇⟨U,∇u⟩,A∇u⟩ = ⟨DU(A∇u),∇u⟩ + ⟨D²uU,A∇u⟩`: the second derivatives of `u` cancel. With `DU = 1+O(|x|)`, `U = O(|x|)`:
   `div T = (d-2)q + O(|x|)|∇u|² + O(|x|)|u||∇u|`. Use `|∇u|² ≤ 2q`, `2|u||∇u| ≤ u²+|∇u|²`, `w³ ≤ sw²`, `u² ≤ 2μu²`, `s ≤ 1`.
4. `|K| ≤ CsH`, `|K'| ≤ CH` (`K' = 3∫Vu²w²`).
5. Cauchy–Schwarz: `Y² ≤ HG` (`uy = √μu·y/√μ`).

**Conclusion.** If `H(s₁) = 0` for some `s₁ ∈ (0,s₀]` then `u = 0` on `B(0,√s₁)` (continuity) and we are done. Suppose `H > 0` on `(0,s₀]`; let `N = I/H`. `D ≥ 0` and 4 give `N ≥ -C₁`; let `F = N + C₁ + 1 ≥ 1`. `D = I+K ≤ CHF`. By 3, 4: `sI' = (2+d/2)I + 6G + e₃`, `|e₃| ≤ C√sHF`. So
`sN' = sI'/H - N·sH'/H = 6G/H - NY/H + e₃/H - Ne₁/H = 6(G/H - Y²/H²) + O(√sF) ≥ -C₂√sF`.
Then `(F e^{2C₂√s})' ≥ 0` on `(0,s₀]`, so `F(s) ≤ F(s₀)e^{2C₂√s₀} =: F₀`. By 2, `sH' ≤ ΛH` with `Λ = 2+d/2+F₀+C`, so `H(s)s^{-Λ}` is nonincreasing: `H(s) ≥ H(s₀)(s/s₀)^Λ` for `0 < s ≤ s₀`.
Flatness with `n > Λ`: `|u| ≤ C|x|^n` for `|x|` small, so `H(s) ≤ 2C²s^n·s²·vol(B(0,1)) ≤ C's^n`. As `s → 0`, `C's^{n-Λ} ≥ H(s₀)s₀^{-Λ} > 0` is false. ∎

*Suggested order in Lean*: a structure `Data` with the reduced hypotheses; lemmas on `μ, U` (pointwise bounds); an abstract divergence lemma `∫∑_i∂_iF_i = 0`; derivatives in `s`; identities 1, 2, 3; an abstract lemma on real functions (`H, D, K, Y, G` with 1–5 ⟹ `H(s) ≥ c s^Λ`), which does not mention `X`. Split in two or three files (`UniqueContinuation/Frequency.lean` for the abstract lemma, `UniqueContinuation/Identities.lean`) if it is long.

*Notes of the referee (rv2, F9).* (a) Define `U x = (‖x‖²/⟨Ax,x⟩)•Ax`: the junk value `U 0 = 0` is right, without `if`. `μ(0)` matters only on a null set. (b) `μ ≥ 1/2` only for `|x| ≤ R₁`; outside, what is differentiated is `w³T`, which is `0` near each such point because `s₀ < R₁²`.
(c) The abstract lemma: for `H, D, K, Y, G : ℝ → ℝ` on `(0,s₀]`, `s₀ ≤ 1`, `H > 0`, `D, G ≥ 0`, `H, D, K` differentiable, and 1–5 with one constant `C`, there are `Λ, c > 0` with `H(s) ≥ c s^Λ`. `DV` is not needed.
