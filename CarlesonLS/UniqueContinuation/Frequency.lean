/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The monotonicity of the frequency function, as a lemma on real functions

The functions `H`, `D`, `K`, `Y`, `G` of the parameter `s` satisfy the identities of the
frequency function up to errors of order `√s`. Then `H(s) ≥ c s^Λ` for some `c > 0` and `Λ`.
Nothing here refers to the space on which the integrals are taken.
-/

@[expose] public section

open Set Real

namespace CLS.UniqueContinuation

/-- The hypotheses on the functions `H`, `D`, `K`, `Y`, `G` on `(0, s₀]`. The number `a` is
`2 + d / 2`. -/
structure FrequencyData (a C s₀ : ℝ) (H D K Y G H' D' K' : ℝ → ℝ) : Prop where
  /-- The dimensional constant is nonnegative. -/
  a_nonneg : 0 ≤ a
  /-- The error constant is nonnegative. -/
  C_nonneg : 0 ≤ C
  /-- The interval is not empty. -/
  s₀_pos : 0 < s₀
  /-- The interval lies in `(0, 1]`. -/
  s₀_le_one : s₀ ≤ 1
  /-- `H'` is the derivative of `H`. -/
  hasDerivAt_H : ∀ s ∈ Ioc 0 s₀, HasDerivAt H (H' s) s
  /-- `D'` is the derivative of `D`. -/
  hasDerivAt_D : ∀ s ∈ Ioc 0 s₀, HasDerivAt D (D' s) s
  /-- `K'` is the derivative of `K`. -/
  hasDerivAt_K : ∀ s ∈ Ioc 0 s₀, HasDerivAt K (K' s) s
  /-- `H` does not vanish. -/
  H_pos : ∀ s ∈ Ioc 0 s₀, 0 < H s
  /-- `D` is nonnegative. -/
  D_nonneg : ∀ s ∈ Ioc 0 s₀, 0 ≤ D s
  /-- `G` is nonnegative. -/
  G_nonneg : ∀ s ∈ Ioc 0 s₀, 0 ≤ G s
  /-- The energy identity. -/
  energy : ∀ s ∈ Ioc 0 s₀, D s - K s = 6 * Y s
  /-- The identity for the derivative of `H`. -/
  deriv_H : ∀ s ∈ Ioc 0 s₀, |s * H' s - a * H s - Y s| ≤ C * √s * H s
  /-- The identity for the derivative of `D`. -/
  deriv_D : ∀ s ∈ Ioc 0 s₀, |s * D' s - a * D s - 6 * G s| ≤ C * √s * (D s + H s)
  /-- The potential term is small compared with `H`. -/
  abs_K : ∀ s ∈ Ioc 0 s₀, |K s| ≤ C * s * H s
  /-- The derivative of the potential term is bounded by `H`. -/
  abs_deriv_K : ∀ s ∈ Ioc 0 s₀, |K' s| ≤ C * H s
  /-- The Cauchy–Schwarz inequality for `Y`. -/
  cauchy_schwarz : ∀ s ∈ Ioc 0 s₀, Y s ^ 2 ≤ H s * G s

namespace FrequencyData

variable {a C s₀ : ℝ} {H D K Y G H' D' K' : ℝ → ℝ}

/-- The modified frequency `F = (D - K) / H + C + 1`. -/
private noncomputable def freq (C : ℝ) (H D K : ℝ → ℝ) (s : ℝ) : ℝ := (D s - K s) / H s + C + 1

variable (h : FrequencyData a C s₀ H D K Y G H' D' K')
include h

/-- The quotient `(D - K) / H` is bounded below by `-C`. -/
private lemma neg_le_div {s : ℝ} (hs : s ∈ Ioc 0 s₀) : -C ≤ (D s - K s) / H s := by
  rw [le_div_iff₀ (h.H_pos s hs)]
  have h1 := (abs_le.1 (h.abs_K s hs)).2
  have h2 : C * s * H s ≤ C * 1 * H s := by
    have := (h.H_pos s hs).le
    have := h.C_nonneg
    gcongr
    exact hs.2.trans h.s₀_le_one
  linarith [h.D_nonneg s hs]

/-- The modified frequency is at least `1`. -/
private lemma one_le_freq {s : ℝ} (hs : s ∈ Ioc 0 s₀) : 1 ≤ freq C H D K s := by
  have := h.neg_le_div hs
  unfold freq
  linarith

/-- `D` is at most the modified frequency times `H`. -/
private lemma D_le_freq_mul {s : ℝ} (hs : s ∈ Ioc 0 s₀) : D s ≤ freq C H D K s * H s := by
  have hH := h.H_pos s hs
  have h1 := (abs_le.1 (h.abs_K s hs)).2
  have h2 : C * s * H s ≤ C * 1 * H s := by
    have := h.C_nonneg
    gcongr
    exact hs.2.trans h.s₀_le_one
  have h3 : freq C H D K s * H s = D s - K s + (C + 1) * H s := by
    unfold freq
    field_simp
    ring
  linarith

/-- The logarithmic derivative of the frequency is at least a constant times `-s^(-1/2)`. -/
private lemma le_deriv_freq {s : ℝ} (hs : s ∈ Ioc 0 s₀) :
    ∃ F', HasDerivAt (freq C H D K) F' s ∧
      -(C * (a + 3) + (C + 2) * C) * √s * freq C H D K s ≤ s * F' := by
  have hH := h.H_pos s hs
  have hs0 : 0 < s := hs.1
  have hs1 : s ≤ 1 := hs.2.trans h.s₀_le_one
  have hC := h.C_nonneg
  have ha := h.a_nonneg
  refine ⟨((D' s - K' s) * H s - (D s - K s) * H' s) / H s ^ 2, ?_, ?_⟩
  · exact ((((h.hasDerivAt_D s hs).sub (h.hasDerivAt_K s hs)).div (h.hasDerivAt_H s hs)
      hH.ne').add_const C).add_const 1
  have hF1 := h.one_le_freq hs
  have hDF := h.D_le_freq_mul hs
  have hFN : freq C H D K s = (D s - K s) / H s + C + 1 := rfl
  have hNC := h.neg_le_div hs
  have hIY := h.energy s hs
  have hss : s ≤ √s := by
    have h1 : √s ≤ 1 := by simpa using sqrt_le_sqrt hs1
    nlinarith [sq_sqrt hs0.le, sqrt_nonneg s]
  set F := freq C H D K s
  set e₁ := s * H' s - a * H s - Y s with he₁
  set e₂ := s * D' s - a * D s - 6 * G s with he₂
  set e₃ := a * K s + e₂ - s * K' s with he₃
  set N := (D s - K s) / H s with hN
  have := sqrt_nonneg s
  have hCs : C * s * H s ≤ C * √s * H s := by
    have := hH.le
    gcongr
  have he₃' : |e₃| ≤ C * (a + 3) * √s * (F * H s) := by
    have h1 : |a * K s| ≤ a * (C * √s * H s) := by
      rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left ((h.abs_K s hs).trans hCs) ha
    have h2 : |e₂| ≤ C * √s * (2 * (F * H s)) := by
      refine (h.deriv_D s hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      nlinarith
    have h3 : |s * K' s| ≤ C * √s * H s := by
      rw [abs_mul, abs_of_pos hs0]
      calc s * |K' s| ≤ s * (C * H s) := by gcongr; exact h.abs_deriv_K s hs
        _ = C * s * H s := by ring
        _ ≤ C * √s * H s := hCs
    have h4 : C * √s * H s ≤ C * √s * (F * H s) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    have h5 := abs_sub (a * K s + e₂) (s * K' s)
    have h6 := abs_add_le (a * K s) e₂
    have h7 := mul_le_mul_of_nonneg_left h4 ha
    rw [he₃]
    nlinarith
  have hNF : |N| ≤ (C + 2) * F := by
    rw [abs_le]
    constructor <;> nlinarith
  have he₁' : |e₁| ≤ C * √s * H s := h.deriv_H s hs
  have hkey : s * (((D' s - K' s) * H s - (D s - K s) * H' s) / H s ^ 2)
      = 6 * (H s * G s - Y s ^ 2) / H s ^ 2 + e₃ / H s - N * (e₁ / H s) := by
    have hD : D s = K s + 6 * Y s := by linarith
    simp only [hN, he₁, he₂, he₃, hD]
    field_simp
    ring
  rw [hkey]
  have h1 : 0 ≤ 6 * (H s * G s - Y s ^ 2) / H s ^ 2 := by
    have := h.cauchy_schwarz s hs
    have : 0 ≤ H s * G s - Y s ^ 2 := by linarith
    positivity
  have h2 : -(C * (a + 3) * √s * F) ≤ e₃ / H s := by
    rw [le_div_iff₀ hH]
    have := (abs_le.1 he₃').1
    nlinarith
  have h3 : N * (e₁ / H s) ≤ (C + 2) * F * (C * √s) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div e₁, abs_of_pos hH]
    refine mul_le_mul hNF ?_ (by positivity) (by positivity)
    rwa [div_le_iff₀ hH]
  nlinarith

/-- The frequency is bounded on `(0, s₀]`. -/
private lemma exists_freq_le : ∃ F₀, 0 ≤ F₀ ∧ ∀ s ∈ Ioc 0 s₀, freq C H D K s ≤ F₀ := by
  set c := C * (a + 3) + (C + 2) * C
  have hc0 : 0 ≤ c := by
    have := h.C_nonneg
    have := h.a_nonneg
    positivity
  set Φ : ℝ → ℝ := fun s ↦ freq C H D K s * exp (2 * c * √s)
  have hder : ∀ s ∈ Ioc 0 s₀, ∃ Φ', HasDerivAt Φ Φ' s ∧ 0 ≤ Φ' := by
    intro s hs
    obtain ⟨F', hF', hle⟩ := h.le_deriv_freq hs
    have hs0 : 0 < s := hs.1
    have hsq : 0 < √s := sqrt_pos.2 hs0
    have h1 : HasDerivAt (fun t ↦ exp (2 * c * √t))
        (exp (2 * c * √s) * (2 * c * (1 / (2 * √s)))) s :=
      ((hasDerivAt_sqrt hs0.ne').const_mul (2 * c)).exp
    refine ⟨_, hF'.mul h1, ?_⟩
    have h2 : F' * exp (2 * c * √s)
          + freq C H D K s * (exp (2 * c * √s) * (2 * c * (1 / (2 * √s))))
        = exp (2 * c * √s) / s * (s * F' + c * √s * freq C H D K s) := by
      obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ s = t ^ 2 := ⟨√s, hsq, (sq_sqrt hs0.le).symm⟩
      rw [sqrt_sq ht.le]
      field_simp
    rw [h2]
    have : 0 ≤ s * F' + c * √s * freq C H D K s := by nlinarith
    positivity
  have hmono : MonotoneOn Φ (Ioc 0 s₀) := by
    choose! Φ' hΦ' hpos using hder
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := Φ') (convex_Ioc _ _)
      (fun s hs ↦ (hΦ' s hs).continuousAt.continuousWithinAt) ?_ ?_
    · intro s hs
      exact (hΦ' s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      exact hpos s (interior_subset hs)
  have hs₀ : s₀ ∈ Ioc 0 s₀ := ⟨h.s₀_pos, le_rfl⟩
  have hΦ0 : 0 ≤ Φ s₀ := by
    have := h.one_le_freq hs₀
    exact mul_nonneg (by linarith) (exp_pos _).le
  refine ⟨Φ s₀, hΦ0, fun s hs ↦ ?_⟩
  refine le_trans ?_ (hmono hs hs₀ hs.2)
  have h1 : 1 ≤ exp (2 * c * √s) := one_le_exp (by positivity)
  have h2 := h.one_le_freq hs
  exact le_mul_of_one_le_right (by linarith) h1

/-- **The doubling property**: `H(s) ≥ c s^Λ`. -/
theorem exists_rpow_le : ∃ Λ c : ℝ, 0 < c ∧ ∀ s ∈ Ioc 0 s₀, c * s ^ Λ ≤ H s := by
  obtain ⟨F₀, hF₀, hF⟩ := h.exists_freq_le
  set Λ := a + F₀ + C with hΛ
  have hs₀ : s₀ ∈ Ioc 0 s₀ := ⟨h.s₀_pos, le_rfl⟩
  set Φ : ℝ → ℝ := fun s ↦ H s * s ^ (-Λ) with hΦ
  have hder : ∀ s ∈ Ioc 0 s₀, ∃ Φ', HasDerivAt Φ Φ' s ∧ Φ' ≤ 0 := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hH := h.H_pos s hs
    have h1 : HasDerivAt (fun t ↦ t ^ (-Λ)) (-Λ * s ^ (-Λ - 1)) s :=
      hasDerivAt_rpow_const (Or.inl hs0.ne')
    refine ⟨_, (h.hasDerivAt_H s hs).mul h1, ?_⟩
    have h2 : H' s * s ^ (-Λ) + H s * (-Λ * s ^ (-Λ - 1))
        = s ^ (-Λ - 1) * (s * H' s - Λ * H s) := by
      have h3 : s ^ (-Λ) = s ^ (-Λ - 1) * s := by
        rw [← rpow_add_one hs0.ne']
        ring_nf
      rw [h3]
      ring
    rw [h2]
    refine mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg hs0.le _) ?_
    have h4 := (abs_le.1 (h.deriv_H s hs)).2
    have h5 : √s ≤ 1 := by simpa using sqrt_le_sqrt (hs.2.trans h.s₀_le_one)
    have h6 : C * √s * H s ≤ C * 1 * H s := by
      have := h.C_nonneg
      have := hH.le
      gcongr
    have h7 : 6 * Y s ≤ F₀ * H s := by
      have h8 : freq C H D K s * H s = D s - K s + (C + 1) * H s := by
        unfold freq
        field_simp
        ring
      have h9 := mul_le_mul_of_nonneg_right (hF s hs) hH.le
      have h10 := h.energy s hs
      have h11 : 0 ≤ (C + 1) * H s := mul_nonneg (by linarith [h.C_nonneg]) hH.le
      linarith
    have h12 : 0 ≤ F₀ * H s := mul_nonneg hF₀ hH.le
    rw [hΛ]
    linarith
  have hanti : AntitoneOn Φ (Ioc 0 s₀) := by
    choose! Φ' hΦ' hneg using hder
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := Φ') (convex_Ioc _ _)
      (fun s hs ↦ (hΦ' s hs).continuousAt.continuousWithinAt) ?_ ?_
    · intro s hs
      exact (hΦ' s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      exact hneg s (interior_subset hs)
  refine ⟨Λ, Φ s₀, mul_pos (h.H_pos s₀ hs₀) (rpow_pos_of_pos h.s₀_pos _), fun s hs ↦ ?_⟩
  have h1 := hanti hs hs₀ hs.2
  have h2 : Φ s * s ^ Λ = H s := by
    simp only [hΦ]
    rw [mul_assoc, ← rpow_add hs.1, neg_add_cancel, rpow_zero, mul_one]
  rw [← h2]
  exact mul_le_mul_of_nonneg_right h1 (rpow_nonneg hs.1.le _)

end FrequencyData

end CLS.UniqueContinuation
