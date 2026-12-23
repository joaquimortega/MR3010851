# rv0 — audit of the printed paper

J. Ortega-Cerdà, B. Pridhnani, *Carleson measures and Logvinenko–Sereda sets on compact manifolds*, Forum Math. 25 (2013), 151–172. Source: `literature/2013Forum.pdf`, read in full (pages below are the journal pages).
The list of Part A was formed before `STATE.md` and `blueprint/` were opened; Part B is the comparison. Findings are from hand checking; the only numerical check is the one mentioned in 6. The cited books and papers were not opened: citations are judged from the statement as quoted.

**Summary.** The main theorems (1.1 = 5.6, 1.2 = 4.2, 4.6) are true as stated for all `L ≥ 1`, with measurable sets `A_L` and nonnegative Borel measures `μ_L`. Theorem 4.2 and the necessity part of 5.6 are proved up to small repairs.
The sufficiency part (Proposition 5.11) has one real gap (`L_n` bounded, finding 1) and one step that is wrong as written but easy to repair (finding 2). Two side statements are false as written: Remark 5.5 (finding 3) and the example after it (finding 4).

## A. Findings

### Main

1. **p. 166, Step 1, "for all n ∈ ℕ there exist L_n, functions f_n ∈ E_{L_n} and w_n ∈ D_n"; used on p. 169, Step 4 (1), "g_ij(exp_{w_n}(rz/√L_n)) → g_ij(exp_{w_0}(0)) = δ_ij", and through Lemma 5.9 ("L_n is a sequence of values tending to ∞"). GAP.**
   Nothing says that `L_n → ∞`, and the negation of (5.4) does not give it. If `L_n` has a bounded subsequence:
   (a) `r/√L_n` need not be `< ρ_0` or `< R_0(M)` (`r` comes from the relative density and may be large), so `exp_n` is not a chart on `𝔹(0,1)` and the submean value inequality is used outside its stated range;
   (b) the rescaled metrics do not tend to the Euclidean one. By Remark 5.10 the limit is harmonic for a metric that is only `C^∞`, so it need not be real analytic, and Step 5 has no basis.
   *It cannot be avoided for Theorem 5.6 as stated.* Fix `L_0 ≥ 1` and suppose that some `f ∈ E_{L_0}`, `f ≠ 0`, vanishes on a set `Z` with `vol(Z) > 0`. Put `A_{L_0} = Z` and `A_L = M` for `L ≠ L_0`. With `r > diam(M)√L_0` every ball `B(z, r/√L_0)` is `M`, so `𝒜` is relatively dense, and it is not L–S.
   So Theorem 5.6 contains the statement "a nonzero function of `E_L` does not vanish on a set of positive measure". This is a unique continuation theorem for a smooth metric. It is immediate only if the metric is real analytic. Taking only `L ≥ L_0` with a fixed `L_0` does not help.
   *Correction.* Prove (5.4) for `L ≥ L_0(r, ρ, ε, M)` by the printed argument (now `L_n → ∞` by the choice of the counterexamples). For `1 ≤ L ≤ L_0` add: by relative density `vol(A_L) ≥ δ > 0`. If there were no uniform constant, there would be `f_n ∈ E_{L_0}`, `‖f_n‖_2 = 1`, and `A_n`, `vol(A_n) ≥ δ`, with `∫_{A_n}|f_n|² → 0`.
   `E_{L_0}` has finite dimension, so `f_n → f` uniformly for a subsequence, `‖f‖_2 = 1`, and `f = 0` on a set of positive measure (`limsup A_n` for a subsequence with summable errors). At almost every point `p` of this set all the derivatives of `f` vanish.
   Let `h(z,t) = Σβ_iφ_i(z)cosh(√λ_i t)`; it is harmonic on `N`, even in `t`, `h(·,0) = f`. Since `∂_t^{2k}h(·,0) = (-Δ_M)^k f` and the odd derivatives in `t` are zero, `h` vanishes to infinite order at `(p,0)`. By strong unique continuation (Aronszajn 1957) `h ≡ 0`, a contradiction.
   (The printed extension with `e^{√λ_i t}` does not serve here: its first derivative in `t` is not determined by the derivatives of `f` at `p`.)
   Alternative: weaken the theorem to "there are `L_0` and `C` such that the inequality holds for `L ≥ L_0`"; `L_0` then depends on `r` and `ρ`.

2. **p. 168, end of Step 2, "Therefore, working with 1/2 instead of 1, we have |H_n|² ≲ 1 for all n", and end of Step 3, "Change 1/4 to 1. So the sequence H_n is equicontinuous." GAP (repairable).**
   The bounds are proved on `𝔹(0,1/2)×J_{1/2}` and `𝔹(0,1/4)×J_{1/4}`. One cannot rename the radius: the density of `A_L` is known for balls of radius `r/√L`, so (5.5) `μ_n(B_n) ≥ ρ` is for `𝔹(0,1)` and gives nothing for `B_n ∩ 𝔹(0,1/4)`. Also in Step 3 the supremum of `|c_n||h_n|` over all of `B(w_n,r/√L_n)×I_r` is not bounded by Step 2.
   *Correction*, either of: (i) fix `r` as the radius of the density and define `D`, `c_n` and `H_n` with the radius `8r` (any large enough multiple); (5.4) keeps the radius `r`. (ii) Keep the radius and say: "by the submean value inequality on smaller balls, `H_n` is uniformly bounded, and by (3.3) equicontinuous, **on each compact subset** of `𝔹(0,1)×J_1`". This is all that Step 4 uses.
   Then in Step 5 add that `τ_n(𝔹(0,1)∖𝔹(0,1-η)) ≤ Cη`, so `τ(𝔹(0,1)) > 0`: no mass is lost at the boundary, where `F` is not defined.

3. **p. 162, Remark 5.5, "It is equivalent to having this property for all L ≥ L_0 for some L_0 fixed." ERROR.**
   `A_L = ∅` for `1 ≤ L < 2`, `A_L = M` for `L ≥ 2`: the property holds for `L ≥ 2`, and `𝒜` is not relatively dense. The same example shows that the L–S property is not determined by large `L`.
   *Correction.* "If the property holds for all `L ≥ L_0` and `inf_{1≤L<L_0} vol(A_L) > 0`, then `𝒜` is relatively dense (perhaps with a larger `r`), and conversely." Proof: take `r' ≥ max(r, 2 diam(M)√L_0)`.

4. **p. 162, example after Remark 5.5, "It is easy to check that the family 𝒜 = {A_L}_L is relatively dense." ERROR (extreme case).**
   If `m_L = 1` for small `L`, the separation condition is empty there and `s` can be large: if `s > 10 diam(M)`, `m_1 = 1`, then `A_1 = M ∖ B(z_{11}, s/10) = ∅`. (`m_L → ∞` is no obstacle: `m_L = 1` for `L ≤ (s/diam M)²`.)
   *Correction.* Add "with separation constant `s ≤ diam(M)`"; this is automatic if `m_1 ≥ 2`, and the constant can always be decreased. Then `r = s` works: if `d(z,z_{Lj}) ≥ s/(5√L)` for all `j`, `B(z,s/(10√L)) ⊂ A_L`; if not, `M` connected gives `y` with `d(y,z_{Lj}) = s/(4√L)`, and `B(y,s/(10√L)) ⊂ A_L ∩ B(z,s/√L)`.

5. **p. 158–159, Lemma 4.4, proof of (2) ⇒ (1): "a family of disjoint balls, denoted by B_i = B(ξ_i, c/√L), such that M is covered by the union of 5B_i" and "μ_L(B) ≤ Σ μ_L(B(ξ_i, 5c/√L)) ≲ n/k_L". ERROR in the proof; the lemma is true.**
   Hypothesis (2) bounds the balls of radius `c/√L`, not `5c/√L`.
   *Correction.* Take `B_i = B(ξ_i, c/(5√L))` disjoint, so that the balls `5B_i = B(ξ_i, c/√L)` cover `M`. The count becomes `n ≲ (50/c)^m`. On the same page: "Since B̄ is compact, we have a finite number of these balls" is not the reason (the sets `5B̄_i` are closed); the finiteness follows from the volume estimate below it. "n is independent of L" should be "n is bounded independently of L".

6. **p. 156, proof of Proposition 3.1, "≤ ∫_{I_r} e^{2√L t}dt ‖f‖_2²" (and "Similarly…"). ERROR in the justification; (3.2) is true.**
   For `t < 0`, `e^{2√λ_i t} ≥ e^{2√L t}`, so the integrand is not bounded by the one written. *Correction.* Use `e^{-2r} ≤ e^{2√λ_i t} ≤ e^{2r}` for `|t| < r/√L`, which gives (3.2) at once. (Exactly: `√L∫_{I_r}e^{2√λ t}dt = sinh(2rx)/x`, `x = √(λ/L) ∈ [0,1]`, increasing in `x`; the lower constant can be `2r`. Checked numerically.)

7. **p. 165–169, Lemma 5.9 used in Step 4: "We are in the hypothesis of Lemma 5.9". GAP (small).**
   In Lemma 5.9 one fixed metric `g` is dilated. In Step 4 `g_n` is the metric in normal coordinates at `w_n`, so `g` changes with `n`; the domain is `𝔹(0,1)×J_1` with the metric `(g_n, Id)`, not a ball.
   *Correction.* Quote Remark 5.10: by compactness of `M` the metrics in normal coordinates at `w ∈ M` have derivatives bounded uniformly in `w`, so `g_n → δ` with first derivatives, uniformly.

8. **p. 170, "Federer ([4, Theorem 3.4.8]) proved that the (m−1)-Hausdorff measure ℋ^{m−1}(F^{-1}(0)) < ∞". ERROR (small).**
   `F` is analytic only in the open ball, so the measure is finite on compact subsets only; the total may be infinite. *Correction.* "`ℋ^{m−1}(F^{-1}(0) ∩ K) < ∞` for `K ⊂ 𝔹(0,1)` compact; hence `dim_ℋ F^{-1}(0) ≤ m−1`". Also `supp τ` may contain points of `|z| = 1`: use `supp τ ∩ 𝔹(0,1)`.
   *Simplification.* Neither Federer nor Hausdorff measures are needed: the zero set of a nonzero real analytic function on a connected open set is Lebesgue null, and `τ ≤ C·m` by (3) of the list, so `τ(F = 0) = 0`, against `F = 0` `τ`-a.e. and `τ ≠ 0`.

### Constants, quantifiers, hypotheses

9. **p. 162, Proposition 5.7 (3), "C_1 is a constant independent of L, ξ and f_L"; p. 164, "there exist constants c_1 and c_2 such that … ≥ c_1 − c_2ε. Hence 𝒜 is relatively dense provided ε > 0 is small enough." UNCLEAR.**
   By the proof `C_1 = C_N R_0^m`, so it depends on `ε`, and this is necessary (test with `A = B(ξ,1/√L)`). So `c_1, c_2` depend on `ε`, and "ε small" is not justified as written. *Correction.* State `C_1 = C_1(ε, M)`; in 5.8 fix first `ε = 1/(2C)`, `C` the L–S constant, and then the quotient is `≥ 1/(2CC_1)`.

10. **p. 165–166, proof of Proposition 5.11, "Fix ε > 0 and r > 0" and "It is enough to prove (5.3)". UNCLEAR.**
   `r` is the radius in the definition of relative density. `ε` must be chosen so small that `C_r e^{2r} ε ≤ 1/2`, in order to absorb `∫_{M∖D}|f_L|²`. The constant in (5.4) depends on `r, ε, ρ`, not on `L, f_L, w`. *Correction.* Say so. On p. 168 "so that `C r̃ < ε`" uses the letter `ε` again for another quantity: use `η`.

11. **p. 158, Lemma 4.4, "a constant C = C(M) > 0", "c = c(M) > 0 … and C = C(M) > 0". ERROR in the dependence.** `C` depends on the sequence `μ`. *Correction.* "There exists `C > 0`, independent of `L`"; "there exist `c ∈ (0,1)` and `C > 0`, independent of `L`". The convention of p. 153, "constants depending only on the manifold", also has to allow the dependence on `r, ε, N, μ, 𝒜` fixed in the context.

12. **p. 157, Proposition 3.4, "Let f ∈ E_L. Then there exists a universal constant C such that". UNCLEAR.** *Correction.* "There exists `C = C(M)` such that for all `L ≥ 1` and `f ∈ E_L`".

13. **p. 154, (1) "K_L(z,w) = O(L^{(m−1)/2}), z ≠ w" with "constants depending only on the manifold". ERROR if read uniformly.** `K_L(z,w) → K_L(z,z) ≈ L^{m/2}` when `w → z`, so the constant depends on (a lower bound of) `d(z,w)`. *Correction.* Add "uniformly for `d(z,w) ≥ δ`, with a constant that depends on `δ`". (1) is not used later.

14. **p. 154, "So for L big enough we have k_L ≈ L^{m/2} and ‖K_L(z,·)‖² ≈ L^{m/2}"; used later for all `L ≥ 1`. UNCLEAR.** *Correction.* Add: "and for all `L ≥ 1`, because `K_L(z,z) ≥ 1/vol(M)`, by the constant functions". The same remark is needed on p. 163 for `K_{L/2}`, `1 ≤ L < 2`.

15. **p. 156, proof of Corollary 3.3, "taking a = R_0(M)/(2√λ)". UNCLEAR.** The factor `1 + a√K` of (3.3) is bounded because `λ` is at least the first positive eigenvalue; `λ = 0` (constants) must be treated apart. *Correction.* Add this line.

16. **p. 153, 158, 162: sets and measures. UNCLEAR.** `μ_L` must be a nonnegative Borel measure and `A_L` (and `A` in Proposition 5.7 (3), "any subset A ⊂ M") measurable. *Correction.* Say it once in Section 1. Definition 5.4 "The sequence of sets 𝒜 ⊂ M" should be "The sequence 𝒜 of sets in M".

17. **p. 157, Lemma 3.5, proof. UNCLEAR.** The final integral is over the cylinder of radius `r̃ = 2r`, and the statement has `r`. *Correction.* Apply (3.3) in the cylinder of radius `r/2`, so that the last integral has radius `r`.

18. **p. 160–161, Definition 4.5 and Theorem 4.6. GAP (small).** "This is a consequence of Theorem 4.2" omits the combinatorial step: `#{j : z_{Lj} ∈ B(ξ,1/√L)} ≤ C` for all `ξ, L` if and only if `𝒵` is a finite union of uniformly separated families (volume count in one direction, greedy colouring of a graph of bounded degree in the other).
   The condition "m_L → ∞ as L → ∞" of Definition 4.5 is not used, and it is a nuisance for the subfamilies, which may even be empty for some `L`. *Correction.* Add two lines; delete the condition.

19. **p. 160, converse of Theorem 4.2. UNCLEAR.** The proof bounds `μ_L(B(ξ,c/√L))`; Lemma 4.4 (2) ⇒ (1) has to be quoted at the end. `c` depends only on `M` and must be fixed before the contradiction starts. *Simplification.* No contradiction is needed: with `F = K_L(ξ,·)` the same lines give directly `c'k_L² μ_L(B(ξ,c/√L)) ≤ C k_L`.

20. **p. 163, (5.1), "|S_L^N(z,ξ)| ≤ C L^{m/2}(1+√L d(z,ξ))^{−N−1}". UNCLEAR.** `C = C_N`. The exponent is right (it is what the sphere gives at antipodal points). The proof needs only some exponent `k` with `2k > m`.

21. **p. 169, (5.5) "inf_n μ_n(B_n) ≥ ρ" and p. 170, (1) "ρ ≤ μ_n(B_n)". MISPRINT.** Relative density gives `μ_n(B_n) ≥ ρ μ_n(𝔹(0,1))`, and `μ_n(𝔹(0,1)) → |𝔹(0,1)|`, which may be `< 1`. *Correction.* `≥ cρ`, `c = c(m) > 0`.

22. **p. 170, "this implies that dim_ℋ(supp τ) ≥ m by Frostman's lemma". UNCLEAR.** Only the elementary direction (mass distribution principle) is used. See 8 for a shorter end.

23. **p. 165, Lemma 5.9. UNCLEAR.** `H_n` must be `C²` for `Δ_{g_n}H_n = 0`; `g` must be defined on a neighbourhood of `0` that contains `z/L_n` (true for `n` large). In the last display, `∫ΔHφ dm` has a meaning only as a distribution: stop at `∫HΔφ dm = 0`. The derivatives have to be bounded near `0` only.

### Remarks and background

24. **p. 170–171, Remark 5.12, counterexample. ERROR (it does not fit the setting).** (a) `M = 𝕊¹` has `m = 1`, and the paper assumes `m ≥ 2`. (b) (5.7) has `|f|²`, the display has `|p_n|`. The idea is right for any power: `|p_n(−z)| = |p_n(z)|`, so the inequality with constant 2 is an equality.
   *Correction.* Write `∫|p_n|²`, and add: "for `m ≥ 2` take `M = 𝕊^m` and a half sphere: a spherical harmonic satisfies `|Y(−x)| = |Y(x)|`." For the values of `L` that are not eigenvalues `W_L = {0}` and (5.7) is empty.

25. **p. 161, Theorem 5.1. MISSING HYPOTHESIS (background, not used).** If `Ω` is empty, or `PW^p_Ω = {0}`, every `E` satisfies the inequality. *Correction.* "Let `Ω` be a bounded set of positive measure"; `E` measurable.

26. **p. 161, Theorem 5.2 and "we will prove the above theorem for the case of our arbitrary compact manifold M". UNCLEAR.** Theorem 5.2 is for `L^p(μ)`, `1 ≤ p < ∞`; here only `p = 2` is proved. In [14] `L` is the degree, here it is the eigenvalue (degree about `√L`).

27. **p. 157, "We conjecture that in inequality (3.4) one can replace u by any function f ∈ E_L". OUTDATED.** The inequality `‖∇f‖_∞ ≲ √L‖f‖_∞` is true: write `f` as the integral of `f` against a smooth spectral multiplier kernel equal to 1 on the spectrum up to `L`, and use the decay of the gradient of this kernel. *Correction.* A note.

28. **p. 152, "in balls of radius 1/√λ, a bounded eigenfunction of eigenvalue λ oscillates very little". UNCLEAR.** (1.1) gives an oscillation `≤ C‖u‖_∞`; it is small in balls of radius `ε/√λ`.

### Misprints

29. p. 151, abstract: "eigenvalues less than L" → "at most `L`" (`λ_{k_L} ≤ L`).
30. p. 158, Definition 4.1 "{μ_L}_{L≥0}" and p. 161, Theorem 5.2 "{A_L}_{L≥0}": in Definition 4.1 it must be `L ≥ 1`, since the radius is `1/√L`.
31. p. 159, "*Theorem 4.2.* Assume condition (4.1) holds" → "*Proof of Theorem 4.2.*". On p. 161 the proof of Theorem 4.6 is printed after Remark 4.7: move it, or write "Proof of Theorem 4.6".
32. p. 155, "positive subharmonic" → "nonnegative subharmonic".
33. p. 163, "**Remark.** … R_0 does not depend on the point ξ" repeats the statement (`R_0 = R_0(ε,M)`).
34. p. 169, "partial sequence" → "subsequence".
35. p. 171–172, bibliography: [2], [9], [10] are not cited in the text; [18] lacks the year (1987); [1] has appeared (Comm. Math. Phys. 306 (2011)).

### Checked, no objection
Section 1 formulas; `σ_m` (volume of the unit ball); (3.1) and its exponent `(m+1)/2`; the constants of (3.2); (3.3) and its use on cylinders (Remark 3.2); the exponent `(m+3)/2` of Lemma 3.5; Proposition 3.4; Remark 4.3; Theorem 4.2 (⇐), all exponents; Remark 4.7; the lower bound of `S_L^N(z,z)`;
the distribution function computation and the condition `N+1 > m/2`; Proposition 5.8 with the order of 9; the estimate of `∫_{M∖D}` ; `ε ≲ |F_n(0)|² ≲ 1`; the bound `τ_n(𝔹̄(a,s)) ≲ s^m`.

## B. Comparison with `STATE.md` and `blueprint/`

| Claim | Verdict |
|---|---|
| Prop. 5.11 has a gap when `L_n` is bounded | **Confirmed** (1) |
| It cannot be avoided for Theorem 5.6 as stated | **Confirmed**, with the explicit reduction in 1: 5.6 implies that a nonzero `f ∈ E_L` has a null zero set. It can be avoided only by a weaker statement (large `L`, `L_0` depending on `r, ρ`) or a real analytic metric |
| M12.3: "in Step 1 it says that L_n → ∞" | **Refuted** as a quotation. The PDF does not say it anywhere in the proof; it is used tacitly in Step 4 (1) and through Lemma 5.9. Reword as "the paper uses tacitly that `L_n → ∞`" |
| Remark 5.5 is false as stated; true if `inf_{L<L_0} vol(A_L) > 0` | **Confirmed** (3); the corrected equivalence of M13.6 is right |
| The example after 5.5 needs `s` small or `L` large | **Confirmed** (4); sharper: `s ≤ diam(M)` is enough. M13.8 with `s ≤ s_0(M)` is correct but asks for more |
| Lemma 4.4: radius `c` versus `5c`; use `c/5` | **Confirmed** (5). The maximal separated set of M05.1 is also correct |
| Step 2, "working with 1/2 instead of 1": "D must be defined with a larger radius" | **Confirmed that the step is wrong as written; "must" is refuted**: a larger radius is one repair, bounds on compact subsets are another (2 (ii)). M11 (radius `64r`) is a correct repair |
| Lemma 5.9 is applied with varying centres; Remark 5.10 is needed | **Confirmed** (7) |
| Federer 3.4.8: finite only on compact subsets | **Confirmed** (8), from the statement as quoted; the book was not opened |
| (5.1): only a weaker exponent is needed | **Confirmed** (20). It is not an erratum: the printed exponent is right |
| Cor. 3.3 needs the spectral gap | **Confirmed** (15) |
| The conjecture after (3.4) is true | **Confirmed** (27) |
| M05.2: the contradiction in Theorem 4.2 (⇒) is not needed | **Confirmed** (19) |
| M06.5: `C_1` depends on `ε` through `R_0` | **Confirmed** (9); it should be added to the list of errata, together with the order of choice in 5.8 |
| M08.4: shorter proof of Step 5 without `τ` | **Confirmed** |
| M09: identities 1–3 and the monotonicity of `N` | Recomputed by hand: 1, 2, 3 and `sN' = 6(G/H − Y²/H²) + O(√s F)` are **correct**. The error terms `e_1, e_2, e_3` were only looked over |
| M10.2 (a)–(c): flatness of `f` passes to each eigencomponent | **Confirmed**. The extension with `cosh` in 1 is a shorter way: one application of unique continuation on `M×ℝ`, no induction on the eigenvalues |
| `STATE.md`, TODO: `remark512_integral` with a general exponent | **Confirmed** (24): the paper prints `|p_n|`, (5.7) has the square |

Not in the errata of `STATE.md` and to be added: 6 (integrand in the proof of 3.1), 9, 10, 11, 13, 14, 18, 21, 24 (a), 25, and the misprints 29–35.
