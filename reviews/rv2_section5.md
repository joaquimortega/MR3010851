# rv2 — Section 5 from Lemma 5.9 on (modules M07–M12)
Reviewed at a8c0ebe: Lean files `HarmonicLimit, ZeroSet, UniqueContinuation, AdaptedChart, BlowUp, Sufficiency` and `blueprint/M07–M12`, against the PDF. M01, M03, M04, M06 and `BL/` were used through their statements only.

| Module | Verdict |
|---|---|
| M07 HarmonicLimit | statements true; change needed before freezing (F1, F2) |
| M08 ZeroSet | accepted; true for `card ι = 0, 1`; small corrections (F5–F7) |
| M09 UniqueContinuation | accepted; proof correct, all identities checked by hand and by computer; optional F8, F9 |
| M10 AdaptedChart | statements true and the structure is inhabited; two steps of the written proof must be corrected (F3, F4) |
| M11 BlowUp | accepted; all radii correct; small additions (F12, F13) |
| M12 Sufficiency | accepted; one wrong sentence about the paper (F14), F15 optional |

No blocker. No false statement was found. Majors: F1–F4.

## Majors
**F1 (M07, `harmonicOnNhd_of_tendsto`, major).** The hypothesis `hAs` (symmetry of `A n`) is not used: the document says so itself. `∫φ∑∂_i(A_{ij}∂_jG) = ∫G∑∂_j(A_{ij}∂_iφ)` holds for every matrix, and the limit is `Δφ`. The guide for implementers asks to stop on an unused hypothesis, and the linter reports it.
*Fix*: delete the line `(hAs : ∀ᶠ n in atTop, ∀ x ∈ Ω, (A n x).IsSymm)`; in M07.1 replace the last sentence of the second bullet by "No symmetry is assumed: `φ` gets the transposed matrix".

**F2 (M07, Remark 5.10, major: faithfulness).** The docstring says "Lemma 5.9 in the form of Remark 5.10" and README lists Remark 5.10 as covered, but in the remark the limit metric `g` is arbitrary and the limit is harmonic for `g`; the statement has only the limit `1`. The same proof gives the general case in weak form.
*Fix*: add, and deduce `harmonicOnNhd_of_tendsto` from it (`A₀ = 1`):
```lean
/-- **Remark 5.10**, weak form: the limit is a weak solution for the limit matrix `A₀`. -/
theorem integral_mul_divForm_transpose_eq_zero_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {A : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {A₀ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {G : ℕ → EuclideanSpace ℝ ι → ℝ} {G₀ : EuclideanSpace ℝ ι → ℝ}
    (hA : ∀ᶠ n in atTop, ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A n x i j) Ω)
    (hA₀ : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A₀ x i j) Ω)
    (hA0 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ A n x i j) (fun x ↦ A₀ x i j) atTop Ω)
    (hA1 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ fderiv ℝ (fun y ↦ A n y i j) x)
      (fun x ↦ fderiv ℝ (fun y ↦ A₀ y i j) x) atTop Ω)
    (hG : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (G n) Ω)
    (hdiv : ∀ᶠ n in atTop, ∀ x ∈ Ω, divForm (A n) (G n) x = 0)
    (hlim : TendstoLocallyUniformlyOn G G₀ atTop Ω) {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x, G₀ x * divForm (fun y ↦ (A₀ y).transpose) φ x = 0
```
(the statement elaborates; I checked it with `sorry`). The classical conclusion needs elliptic regularity, or `G₀ ∈ C²` as a hypothesis. If the authors do not want this theorem: change the docstring to "the case of Remark 5.10 in which the limit metric is Euclidean", and README accordingly.

**F3 (M10.2(e), major: step not justified).** "Finitely many sets `Θ_p(B(0,R_p/2))` cover `M` … then `f` is flat at `Θ_p(x)` in the sense of distances." This needs a neighbourhood of `Θ_p(x)` contained in `Θ_p(B(0,R_p))`. The structure gives it only near `p` (`ball_subset`). For `|x| < R/2` one has only `d(Θx,p) < R`, so nothing follows (without invariance of domain).
*Fix*: use `Θ_p(B(0,R_p/8))`. They contain `B(p,R_p/16)` (`ball_subset`, `le_dist`), so finitely many cover `M`. For `|x| < R/8`: `d(Θx,p) ≤ 2|x| < R/4`, so `B(Θx,R/4) ⊆ B(p,R/2) ⊆ Θ(B(0,R))`; for `q'` in that ball, `q' = Θ(y)`, `|y-x| ≤ 2d(q',Θx)`, and `f(q') = O(|y-x|^n) = O(d(q',Θx)^n)`. Write this as a lemma.

**F4 (M10.1, `dist_le`, `le_dist`, major: wrong source).** `VolumeDensity.LocalBallComparison` contains only bounds for the *volumes* of balls, and `Volume.exists_nhds_volume_ball` uses the exponential map, not `extChartAt`. `BL…exists_dist_chart` has an unspecified constant. None of them gives the factor 2.
*Fix*: cite `TauCeti/Geometry/Manifold/Riemannian/MetricBridge.lean`: `exists_open_lipschitzOnWith_extChartAt_tangentSpace` (`le_dist`) and `exists_open_edist_le_mul_edist_extChartAt_tangentSpace` (`dist_le`), both with `r = 2`, at the centre `p`, with the norm of `T_pM`; `symmL_trivializationAt_self` identifies the trivialization at the centre with the identity. Then compose with the isometry `L : ℝ^m → T_pM`.

## Minors
**F5 (M08, `exists_le_smul_volume`).** `hC : 0 ≤ C` is superfluous (for `C < 0` apply the statement to `max C 0`; I compiled this deduction). *Fix*: delete `(hC : 0 ≤ C)`; in the proof use `max C 0`.

**F6 (M08.3).** (a) `le_hausdorffMeasure` has no constant: apply it with `ε = 1` to `K⁻¹ • ν`, `K = 2^m(C+1) ≠ 0`. (b) `TauCeti…volume_eq_smul_hausdorffMeasure` is for `Fin k`, here `ι` is arbitrary. *Fix*: use `hausdorffMeasure_pi_real` (any `ι`) and the Lipschitz map `(ι → ℝ) → EuclideanSpace ℝ ι`, or reindex. The case `m = 0` works: `0 ^ 0 = 1`, `ν ≤ C`, and the volume of the point is 1.

**F7 (M08.0).** (a) (⇐) is easier without Taylor: if all iterated partial derivatives vanish at `x`, then by induction on `n`, `∂_iu = O(|y-x|^n)` for all such `u`, and the mean value inequality on a ball gives `u = O(|y-x|^{n+1})`. (b) In the interpolation argument `h = |y-x|^n` is `0` at `y = x`; say that `∂_vu(x) = 0` because `u = O(|y-x|²)`. The rest is correct (`|y+hv-x| ≤ C|y-x|` for `n ≥ 1`).

**F8 (M09, hypotheses, optional).** The proof uses only `A ∈ C¹`, `V` continuous (`DV` never appears: 4 uses only `|V| ≤ C₀`), `u ∈ C²`. *Fix (optional)*: `ContDiffOn ℝ 1` for `A`, `ContinuousOn V`, `ContDiffOn ℝ 2 u`; remove `|DV|` from (iii). The present statement is correct and enough for M10.

**F9 (M09, for the implementer).** (a) At `0`, define `U x = (‖x‖² / ⟨Ax,x⟩) • Ax`: the junk value is `U 0 = 0`, the right one, and no `if` is needed. `μ(0)` matters only on a null set. (b) After the cut-off `μ ≥ 1/2` holds only for `|x| ≤ R₁`; outside, `μ` may vanish, and what is differentiated is `w³T`, which is `0` near each such point because `s₀ < R₁²`. Say so.
(c) State the abstract lemma: for `H, D, K, Y, G : ℝ → ℝ` on `(0,s₀]`, `s₀ ≤ 1`, `H > 0`, `D, G ≥ 0`, `H, D, K` differentiable, and 1–5 with one constant `C`, there are `Λ, c > 0` with `H(s) ≥ c s^Λ`. (d) In 1 the paper formula is `∇w³ = -6w²x`, `∇w² = -4wx`: correct as written.

**F10 (M10.1, `measure_image`).** `integral_eq_setIntegral_chart` does not exist in Mathlib, Tau Ceti or `BL/`. *Fix*: use `BL.isVolume_iff` (`IsVolume I (riemannianVolume I M)`: the lower integral of `density` over `extChartAt '' s` for the Haar measure of `finBasis`), then the linear change `L`. For `divForm_comp`, `BL…sum_fderiv_chartVolumeDensity_mul_chartInvGramMatrix` is already stated at every point of the target of the chart.

**F11 (M10.2(d)).** The vendored files contain no connectedness result. *Fix*: say how: `riemannianEDist I p q = edist p q < ⊤`, so `exists_lt_of_riemannianEDist_lt` (Mathlib, `PathELength`) gives a `C¹` path from `p` to `q`; `M` is path connected. Also `[Nonempty M]` is redundant in `volume_zeros_of_mem` (`f ≠ 0`) and in `exists_integral_le_of_measure_ge` (`δ ≤ V(A)`): expect `linter.unusedSectionVars` to ask for `omit`.

**F12 (M11.1/5).** Step 5 uses `B(w_n,ρ_n) ⊆ B(w₀,R/2)`, that is `d(w_n,w₀)+ρ_n ≤ R/2`; this does not follow from the listed `|x_n|+16ρ_n < R/2`, since `d(w_n,w₀) ≤ 2|x_n|`. *Fix*: add it to the list of conditions "for `n` large".

**F13 (M11.5).** `measure_image` is about measures, but `∫_{B_n}F_n²W_n = c_n²ρ_n^{-m}∫_{A_n∩B}f_n²` is about integrals. *Fix*: add the lemma "the image under `Θ` of `J dx` on `B(0,R)` is `V` restricted to `Θ(B(0,R))`" (`measure_image` with `s = Θ⁻¹T ∩ B(0,R)`; `Θ` is continuous on the ball by `dist_le`), hence `∫_{Θ(s)}g dV = ∫_s (g∘Θ)J` for measurable `s ⊆ B(0,R)`.

**F14 (M12.3, NOTEBOOK).** "In Step 1 it says that `L_n → ∞`" is not true. Step 1 says "for all `n ∈ ℕ` there exist `L_n`, functions `f_n ∈ E_{L_n}` and `w_n ∈ D_n`"; `L_n → ∞` is used tacitly in Step 4, in (1) (`g_ij(exp_{w_n}(rz/√L_n)) → δ_ij`) and in the use of Lemma 5.9, where it is a hypothesis. The gap for bounded `L_n` is real. *Fix*: reword so.

**F15 (M12, `exists_integral_le_of_measure_ge`, optional).** `MeasurableSet A` is not needed: only `{|f| > η}` has to be measurable. It is harmless.

## What was checked
**M07.** `card ι = 0`: trivially true. `ρ ≤ 0`: empty ball. `hharm` only for `1 ≤ l n`, eventually true. `(√det)⁻¹ ≠ 0` by `PosDef`. Weyl's lemma exists in the form needed (`harmonicOnNhd_iff_weaklyHarmonicOn`, continuous functions, `Opens`).

**M08.** `ae_isFlatAt`: `card ι = 0`: flatness at the only point is `u x = 0`. `card ι = 1`: usual. `volume_zeros_eq_zero`: `card ι = 0`: the set is empty. `not_tendsto_setIntegral`: `R < 0` contradicts `hBc`; `card ι = 0`: `hzero` forces `F₀(0) ≠ 0`, true. Compactness and metrizability of `ProbabilityMeasure K` are in Mathlib.

**M09, by hand.** 1: `div(w³uA∇u) = w³(q-Vu²)-6w²uy`. 2: `sw = w²+ϱw`, `4∫w⟨Ax,x⟩u² = ∫w²u²div(Ax)+2Y`. 3: `⟨T,x⟩ = qϱ-2y²/μ`, so `3∫qϱw² = ½∫w³div T+6G`; the terms with `D²u` cancel because `A` is symmetric. `½(d-2)D+3D = (2+d/2)D`.
`e₃`: `sI' = (2+d/2)(I+K)+6G+e₂-sK'`, `|K|, |sK'| ≤ CsH`, `D = I+K ≤ CHF`. `N = 6Y/H`, so `NY/H = 6Y²/H²`: the constants 6 agree and Cauchy–Schwarz gives the sign. `|N| ≤ CF`. `(Fe^{2C₂√s})' = (F'+C₂F/√s)e^{2C₂√s} ≥ 0`. `sH' = (2+d/2)H+NH/6+e₁ ≤ ΛH`. The contradiction with `n > Λ` is correct.
At the origin `U = x+O(|x|²)` is differentiable with `DU(0) = 1`, and `DU` is bounded, so `w³T` is differentiable everywhere with bounded, compactly supported derivative. `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` asks for exactly this; no continuity of the derivative is needed.

**M09, by computer.** `d = 2`, two non-constant matrices `A` and `A = 1`, explicit `u > 0`, `V = -div(A∇u)/u`, `s` from 0.2 to 0.001 (Gauss quadrature in polar coordinates): 1, 2, 3 hold with relative error `< 10⁻¹⁴` (2 and 3 in the exact form, before estimating `div(Ax)` and `div T`); `H'`, `D'` agree with difference quotients; `|e₁|/(√sH) < 0.03`, `|e₂|/(√s(D+H)) < 0.04`; 5 holds.
`d = 3`: the formula of `div T` agrees with a symbolic divergence to `10⁻¹⁵` at random points with `|x|` from 0.4 to 0.001, and `(div T-(d-2)q)/(|x|(|∇u|²+|u||∇u|))` and `|DU-1|/|x|` stay bounded. Sanity: for `u = Re z^k`, `A = 1`, `V = 0`, `N = 6k` for every `s`. `d = 0` is treated apart; `d = 1` needs nothing special.

**M10.** The fields are simultaneously satisfiable: `Θ = ψ⁻¹(y₀+L·)`, `J = √det g̃`, `A = Jg̃⁻¹` on a small ball. Every field except `ball_subset` passes to smaller radii, and `ball_subset` follows from `le_dist` for `R ≤ min(R',2t)`. `m = 0`: `M` is a point (finite Riemannian distance), `det` of the empty matrix is 1, consistent with `J_zero`.
(a)–(d) are correct: `(Δ+λ_k)f = ∑_{j<k}(λ_k-λ_j)u_j`, sign included; closedness in (d) uses only the chart at the limit point. `volume_zeros_of_mem` does not need `hm`.

**M11, radii.** `|x|, |s| < 16` ⟹ `d(z,w_n) < 32ρ_n`, `|t| < 16ρ_n`. Submean with radius `32ρ_n ≤ 1` at `d(z,w_n), |t| ≤ 32ρ_n` stays in the cylinder of radius `64ρ_n` where `goodSet` controls `h²`. Lipschitz: centre with `d ≤ 16ρ_n`, `|t| ≤ 8ρ_n`, radius `16ρ_n` ⟹ `d ≤ 32ρ_n`, `|s| ≤ 24ρ_n`, inside the region of the bound; `2ρ_n|x-x'| ≤ κ·16ρ_n` for `|x-x'| ≤ 8κ`. `B(w_n,ρ_n)` corresponds to `|x| < 2`.
Scaling: both terms of the equation have the factor `c_nρ_n²`. Measures: `c₁ρ_n^m ≤ V(B(w_n,ρ_n)) ≤ Cρ_n^m`, the factor `ρ_n^{-m}` is right in both integrals. The negation with `Λ₀ = C = n` gives a strict inequality, so `f_n(w_n) ≠ 0`. `ε > 0` and `δ > 0` are necessary; for `δ > 1` the statement is empty.

**M12.** 1: the constant `C_re^{2r}` is right (`Λ∫∫h² ≤ 2re^{2r}∫f²`) and does not depend on `ε`, so in 3 `ε` is chosen first and then `Λ₀, C`. `64 * r / Λ` in M11 is `(64 * r) / Λ`, so 1 applies with `64 * r`. 2: `Λ₀ < 0` gives `{0}`; compactness argument correct. 3: `√L` takes all values `Λ ≥ 1`; the case `Λ < Λ₀` is correct by monotonicity of `S.E` and of balls. `IsRelativelyDense` divides by a positive number.
