# Notebook
Mistakes, clarifications and simplifications found while formalizing J. Ortega-Cerdà, B. Pridhnani, *Carleson measures and Logvinenko–Sereda sets on compact manifolds*, Forum Math. 25 (2013), 151–172. Page and equation numbers are those of the journal. Theorems 1.1, 1.2, 4.2, 4.6 and 5.6 are true as stated, for all `L≥1`; the proof of Proposition 5.11 needs an addition (A.1). The independent audit is in `reviews/rv0_paper.md`.

## A. Mistakes
1. **Proposition 5.11, pp. 166–169: bounded `L_n`.** The proof uses, without saying it, that `L_n→∞` (in Step 4 and through Lemma 5.9). If (5.4) fails, the values `L_n` may be bounded. Then the rescaled metrics do not converge to the Euclidean metric, the limit function is harmonic for a smooth metric only, and it need not be real analytic. This case cannot be avoided: if a function `f∈E_{L₀}`, `f≠0`, vanished on a set `Z` of positive measure, the sequence `A_{L₀}=Z`, `A_L=M` for `L≠L₀` would be relatively dense (take `r>diam(M)√L₀`) and not L–S. So Theorem 5.6 contains a unique continuation theorem.
   *Correction.* The argument of the paper proves (5.4) for `L≥L₀`. For `L≤L₀` the sets `A_L` have measure `≥δ>0`, `E_{L₀}` has finite dimension, and by compactness it is enough that the zeros of `f∈E_{L₀}`, `f≠0`, are a null set. At almost every zero all the derivatives of `f` vanish; then the same is true for each of its eigencomponents, and these are zero by the strong unique continuation theorem of Aronszajn. We prove what is needed of this theorem with the frequency function of Almgren, Garofalo and Lin.
2. **Proposition 5.11, p. 168, "working with 1/2 instead of 1" and "Change 1/4 to 1".** The bound of `H_n` is proved in a smaller ball, but the density of `A_L` is known only in the ball of radius `r/√L`, so one cannot reduce the ball. *Correction.* The bounds of `H_n` are uniform on compact subsets of `𝔹(0,1)×J₁`, which is enough, since `τ_n` has little mass near the boundary; this is what the corrected version of the paper says. The formal proof defines `D` with the radius `64r`, larger than the radius `r` of (5.4).
3. **Remark 5.5, p. 162**, is false: `A_L=∅` for `L<L₀` and `A_L=M` for `L≥L₀`. It is true if one adds `inf_{1≤L<L₀}vol(A_L)>0`.
4. **Example after Remark 5.5, p. 162.** If there is only one point for small `L`, the separation constant `s` can be larger than `10 diam(M)`, and `B(z,s/(10√L))` can be all of `M`. With `s≤diam(M)` the example is right.
5. **Lemma 4.4, pp. 158–159.** The hypothesis is on balls of radius `c/√L` and it is used for the radius `5c/√L`. *Correction.* Apply the covering lemma to balls of radius `c/(5√L)`.
6. **Step 4, p. 169.** Lemma 5.9 is for the dilations of one metric. Here the centres `w_n` change with `n`, and Remark 5.10 is what is needed.
7. **Step 5, p. 170.** The theorem of Federer gives a finite measure only for compact subsets of the open ball. It is enough that the zero set is Lebesgue null.
8. **Remark 5.12, pp. 170–171.** The example `𝕊¹` has dimension 1, and the paper assumes `m≥2`; the inequality is written for `|p_n|` and (5.7) has the square. For any power there is equality with the constant 2, because `|p_n(-z)|=|p_n(z)|`. For `m≥2` one can take `𝕊^m` and a half sphere.
9. **Step 5, (5.5).** The bound is `μ_n(B_n)≥cρ`, with the constant `c=c(m)` of the volume of the unit ball.

## B. Clarifications
1. "Eigenvalues less than `L`" in the abstract means `λ_i≤L`. In Definition 4.1 `L≥1`.
2. *Constants.* In Lemma 4.4 the constants depend on `μ`. In Proposition 5.7 `C₁` depends on `ε` (through `R₀^m`). So in Proposition 5.8 one fixes first `ε=1/(2C)`, with `C` the constant of (L–S). In Proposition 5.11 `r` is the radius of the relative density, and `ε` is taken small enough to absorb the integral on `M∖D`.
3. The estimates `K_L(z,z)≈L^{m/2}`, `k_L≈L^{m/2}` hold for all `L≥1`, because `K_L(z,z)≥1/vol(M)`. This is also used for `K_{L/2}`, `1≤L<2`, in p. 163.
4. In Corollary 3.3 the constant depends on the first positive eigenvalue, since `1+a√K` must be bounded. For `λ=0` the function is constant.
5. In Lemma 3.5 the last cylinder of the proof has radius `2r`; start with `r/2`.
6. Theorem 4.6 needs a combinatorial step: `𝒵` is a finite union of uniformly separated families if and only if the number of points in the balls of radius `1/√L` is bounded. The assumption `m_L→∞` in Definition 4.5 is not needed.
7. The measures `μ_L` are positive Borel measures, and the sets `A_L` are measurable. The measures `μ_L` are not assumed to be finite: this follows from each of the two conditions.
8. Only the easy half of Frostman's lemma is used: if `τ(𝔹(a,s))≲s^m`, `τ` is absolutely continuous.
9. The exponent in (5.1) is not important; any exponent larger than `m/2` is enough. We prove (5.1) with a smaller exponent.
10. The conjecture of p. 157, `‖∇f‖_∞≲√L‖f‖_∞` for `f∈E_L`, is true: `f=∫f(w)B(·,w)dV(w)`, with `B` the kernel of a smooth cut-off of the spectrum, whose gradient has integrable decay.
11. For the results of the paper the asymptotics of Section 2 are needed only up to constants. We prove them with the error `o(L^{m/2})`, not with `O(L^{(m-1)/2})`.
12. *Statements of the formalization.* The dimension is `m≥1`. The functions are real valued; `Remarks.lean` has the inequalities for complex values. Repeated points are allowed in Theorem 4.6. The radii of Section 3 are arbitrary; they need not be smaller than the injectivity radius.
13. *Proposition 3.1, p. 156.* The inequality `∫_{I_r}e^{2√λ_i t}dt≤∫_{I_r}e^{2√L t}dt` is true because `I_r` is symmetric and `sinh(ax)/x` is increasing; it is not true for the integrands when `t<0`. More simply, `e^{-2r}≤e^{2√λ_i t}≤e^{2r}` gives both sides of (3.2). This is what is formalized.
14. *Section 2, (1), p. 154.* The constant in this bound depends on `z` and `w`; it is uniform for `d(z,w)≥δ`. The bound is not used.

## C. Simplifications and changes in the proofs
1. *Theorem of Schoen and Yau, (3.3).* Quoted in the paper. We prove the case that is used (harmonic extensions, cylinders of `M×ℝ`) with Bernstein's method: Bochner's formula and the maximum principle.
2. *Submean value inequality.* Quoted in the paper. We deduce it from (3.3).
3. *Theorem 4.2, second half.* The computation of the paper gives directly `μ_L(B(ξ,c/√L))≤C/k_L`, without contradiction.
4. *Lemma 4.4.* We take a maximal separated set in the ball instead of the covering lemma.
5. *Proposition 5.7.* The integral of the decay is taken from the general estimates, instead of the distribution function.
6. *Proposition 5.11.* One chart around the limit point `w₀` is used for all the centres `w_n`, instead of the exponential maps at `w_n`; `c_n=1/|f_n(w_n)|` instead of an integral normalization.
7. *Proposition 5.11, Step 5* (not used in the formal proof, which follows the paper). The measure `τ` is not necessary: since the zeros of `F` are a null set, `|F|≥η` outside a set of measure less than `cρ/2`, and `∫_{B_n}|F_n|²≥cη²ρ/4` for large `n`.
8. *Unique continuation* (not used). With `h=∑β_iφ_i(z)cosh(√λ_i t)`, which is even in `t`, one application on `M×ℝ` is enough and the induction on the eigenvalues is not needed.
9. *Weyl's law, volume of balls, kernels of smooth multipliers.* From the formalization of the paper on Beurling–Landau densities by the same authors.

## D. How the formalized proofs compare with those of the paper
| Result | Proof |
|---|---|
| Proposition 3.1, Lemma 3.5, Proposition 3.4, Corollary 3.3 | as in the paper (B.4, B.5, B.13) |
| (3.3), (3.1) | quoted in the paper; proved here (C.1, C.2) |
| Lemma 4.4, Theorem 4.2 (= 1.2) | as in the paper (A.5, C.3, C.4) |
| Theorem 4.6 | as in the paper, with the combinatorial step (B.6) |
| Proposition 5.7, 5.8 | as in the paper (B.2, B.9) |
| Lemma 5.9, Remark 5.10 | as in the paper |
| Proposition 5.11, `L` large | as in the paper, Steps 1–5 (A.2, A.6, A.7, C.6) |
| Proposition 5.11, `L` bounded | new (A.1) |
| Remark 5.5, example, Remark 5.12 | corrected statements (A.3, A.4, A.8) |
