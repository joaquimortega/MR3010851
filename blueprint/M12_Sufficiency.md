# M12 — `Sufficiency.lean` (Proposition 5.11, Theorem 5.6 = Theorem 1.1)
Depends on M01, M06, M10, M11, `BL.Estimates`.
1. `exists_setIntegral_compl_goodSet_le`. `ρ = r/Λ`. Off `D`: `f(z)² < ε(2ρV(B(z,ρ)))⁻¹∫_{|s|<ρ}∫_{B(z,ρ)}h²`. For `d(z,w) < ρ`: `V(B(w,ρ)) ≤ C_rV(B(z,ρ))` (`exists_volume_le`, `exists_le_volume` with `min(ρ,1)`, and `ρ ≤ r`). Integrate on `Dᶜ` (then on `M`), Tonelli:
   `∫_{Dᶜ}f² ≤ (ε/2ρ)∫_{|s|<ρ}∫_Mh(w,s)²(∫_{B(w,ρ)}dz/V(B(z,ρ))) ≤ C_r(ε/2ρ)∫_{|s|<ρ}∫_Mh² ≤ C_re^{2r}ε∫f²` (Prop. 3.1). `D` is measurable: `z ↦ V(B(z,ρ))` and `z ↦ ∫∫_{B(z,ρ)}h²` are measurable (integrals of `χ_{d(z,w)<ρ}h²`). It is convenient to work with lower integrals.
2. `exists_integral_le_of_measure_ge`. If `Λ₀ < 0` the space is `{0}` (or treat all cases together). `A` need not be measurable: only `{|f| > η}` has to be. Suppose it is false: `f_n ∈ S.E Λ₀`, `∫f_n² = 1` (scale), `A_n` with `V(A_n) ≥ δ`, `∫_{A_n}f_n² ≤ 1/n`. The coefficients are bounded in a finite dimensional space: a subsequence converges uniformly to `f ∈ S.E Λ₀`, `∫f² = 1`. By M10, `V{f = 0} = 0`, so
   `V{|f| ≤ η} ≤ δ/2` for some `η > 0` (continuity from above). `∫_{A_n}f² ≥ η²δ/2`, but `∫_{A_n}f² ≤ 2∫_{A_n}f_n² + 2V(M)sup|f-f_n|² → 0`.
3. `proposition511`. Let `r, ρ₀` be the constants of the density. By 1 with `64r` choose `ε` with `Cε ≤ 1/2`: `∫f² ≤ 2∫_Df²` for all `Λ ≥ 1`, `D = goodSet S Λ ε (64r/Λ) f`. Let `Λ₀, C` be the constants of M11 for `r, ε, δ = ρ₀`.
   * `Λ ≥ Λ₀`: for `w ∈ D`, `f(w)² ≤ C V(B(w,r/Λ))⁻¹∫_{A_L∩B(w,r/Λ)}f²`. Integrate over `M` and use Tonelli as in 1: `∫_Df² ≤ C'∫_{A_L}f²`.
   * `1 ≤ Λ < Λ₀`: `S.E Λ ≤ S.E Λ₀`, and `V(A_L) ≥ ρ₀V(B(z,r/Λ)) ≥ ρ₀V(B(z,min(r/Λ₀,1))) ≥ δ' > 0`; 2. (The paper does not consider this case: it uses tacitly that `L_n → ∞`, in Step 4 and through Lemma 5.9.)
4. `theorem56`: `⟨proposition58, proposition511⟩`.

## Implementation notes
* `exists_integral_le_of_measure_ge` avoids subsequences: the sublevel sets `{|f| ≤ η}` are uniformly small for the coefficients on the unit sphere (compactness, `IsCompact.induction_on`).
* The Tonelli computation of 1 is one private lemma (`integral_average_ball_le`), used twice. New public lemmas: `exists_volume_ball_le_mul`, `volume_ball_pos`.
* Quality pass: the case of bounded `L` uses `exists_measureReal_abs_le_le`, `sq_mul_le_setIntegral_sq`
  (general measure spaces), `combination` and `exists_uniform_sublevel` (all private). New public lemma
  `exists_mul_min_pow_le_volume_ball`: `c min(ρ,1)^m ≤ vol B(z,ρ)` for every `ρ > 0`, also used in `Remarks.lean`.
