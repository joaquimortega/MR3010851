/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Defs
public import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Zero sets and concentration of measures

* Almost every zero of a smooth function is a zero of infinite order. Hence the zero set of a real
  analytic function that is not identically zero is a null set. The paper uses Federer's theorem on
  the `(m-1)`-dimensional measure of the zero set; the weaker fact is enough.
* A measure on `ℝ^m` with `ν(B(a, s)) ≤ C s^m` is absolutely continuous (the elementary half of
  Frostman's lemma).
* The weak limit argument in Step 5 of the proof of Proposition 5.11.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped ContDiff Topology

namespace CLS

/-- `u` vanishes to infinite order at `x`. -/
def IsFlatAt {X : Type*} [NormedAddCommGroup X] (u : X → ℝ) (x : X) : Prop :=
  ∀ n : ℕ, u =O[𝓝 x] fun y ↦ ‖y - x‖ ^ n

section Flat

variable {X : Type*} [NormedAddCommGroup X] {u v f : X → ℝ} {x : X}

/-- A function that vanishes to infinite order at `x` vanishes at `x`. -/
theorem IsFlatAt.eq_zero (h : IsFlatAt u x) : u x = 0 := by
  obtain ⟨C, hC⟩ := (h 1).bound
  simpa using hC.self_of_nhds

/-- Sums of functions that vanish to infinite order at `x` do so too. -/
theorem IsFlatAt.add (hu : IsFlatAt u x) (hv : IsFlatAt v x) : IsFlatAt (u + v) x :=
  fun n ↦ (hu n).add (hv n)

/-- The product of a function that vanishes to infinite order at `x` with a function continuous
at `x` (in particular a smooth one) vanishes to infinite order at `x`. -/
theorem IsFlatAt.mul_left (hu : IsFlatAt u x) (hf : ContinuousAt f x) :
    IsFlatAt (fun y ↦ f y * u y) x := fun n ↦ by
  simpa using (hf.tendsto.isBigO_one ℝ).mul (hu n)

/-- The product of a function that vanishes to infinite order at `x` with a function continuous
at `x` vanishes to infinite order at `x`. -/
theorem IsFlatAt.mul_right (hu : IsFlatAt u x) (hf : ContinuousAt f x) :
    IsFlatAt (fun y ↦ u y * f y) x := by
  simpa only [mul_comm] using hu.mul_left hf

variable [NormedSpace ℝ X]

/-- The directional derivatives of a smooth function that vanishes to infinite order at `x` vanish
to infinite order at `x`. The proof compares the derivative with a difference quotient of step
`‖y - x‖ ^ n`. -/
theorem IsFlatAt.fderiv_apply (h : IsFlatAt u x) (hu : ContDiffAt ℝ ∞ u x) (v : X) :
    IsFlatAt (fun y ↦ fderiv ℝ u y v) x := by
  have h0 : fderiv ℝ u x = 0 := by
    have h2 : u =o[𝓝 x] fun y ↦ y - x :=
      (h 2).trans_isLittleO (isLittleO_pow_sub_sub x one_lt_two)
    have h3 : HasFDerivAt u (0 : X →L[ℝ] ℝ) x := by
      rw [hasFDerivAt_iff_isLittleO]
      simpa [h.eq_zero] using h2
    exact h3.fderiv
  have key : ∀ n : ℕ, (fun y ↦ fderiv ℝ u y v) =O[𝓝 x] fun y ↦ ‖y - x‖ ^ (n + 1) := by
    intro n
    obtain ⟨C, hC0, hC⟩ := (h (2 * (n + 1))).exists_nonneg
    obtain ⟨K, t, ht, hK⟩ := ((hu.of_le (WithTop.coe_le_coe.2 le_top) :
      ContDiffAt ℝ 2 u x).fderiv_right (m := 1) le_rfl).exists_lipschitzOnWith
    have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
      ((hu.of_le (WithTop.coe_le_coe.2 le_top) : ContDiffAt ℝ 2 u x).eventually (by simp)).mono
        fun y hy ↦ hy.differentiableAt two_ne_zero
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hC.bound.and hd).and (show ∀ᶠ y in 𝓝 x, y ∈ t from ht))
    refine IsBigO.of_bound (C * (1 + ‖v‖) ^ (2 * (n + 1)) + C + K * ‖v‖ ^ 2) ?_
    have hr' : 0 < min 1 (r / (1 + ‖v‖)) := lt_min one_pos (div_pos hr (by positivity))
    filter_upwards [Metric.ball_mem_nhds x hr'] with y hy
    rw [Metric.mem_ball, dist_eq_norm, lt_min_iff, lt_div_iff₀ (by positivity)] at hy
    obtain ⟨hy1, hyr⟩ := hy
    rcases eq_or_ne y x with rfl | hne
    · simp [h0]
    set d := ‖y - x‖ with hd_def
    have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
    set s := d ^ (n + 1) with hs_def
    have hs0 : 0 < s := pow_pos hd0 _
    have hsd : s ≤ d := pow_le_of_le_one hd0.le hy1.le n.succ_ne_zero
    have hseg : ∀ z ∈ segment ℝ y (y + s • v), ‖z - x‖ ≤ d * (1 + ‖v‖) ∧ ‖z - y‖ ≤ s * ‖v‖ := by
      intro z hz
      rw [segment_eq_image'] at hz
      obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hz
      have h1 : ‖a • (y + s • v - y)‖ ≤ s * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg ha0,
          Real.norm_of_nonneg hs0.le]
        exact mul_le_of_le_one_left (by positivity) ha1
      refine ⟨?_, by simpa only [add_sub_cancel_left] using h1⟩
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [mul_one_add, ← hd_def]
      gcongr
      exact h1.trans (by gcongr)
    have hmem : ∀ z ∈ segment ℝ y (y + s • v), z ∈ Metric.ball x r := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hseg z hz).1.trans_lt hyr
    have hy' := hball y (hmem y (left_mem_segment ℝ _ _))
    have hz' := hball _ (hmem _ (right_mem_segment ℝ y (y + s • v)))
    have hmvt := (convex_segment y (y + s • v)).norm_image_sub_le_of_norm_fderiv_le'
      (f := u) (φ := fderiv ℝ u y) (C := K * (s * ‖v‖))
      (fun z hz ↦ (hball z (hmem z hz)).1.2)
      (fun z hz ↦ (hK.norm_sub_le (hball z (hmem z hz)).2 hy'.2).trans
        (by gcongr; exact (hseg z hz).2))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hs0.le]
      at hmvt
    have hb1 : ‖u y‖ ≤ C * s ^ 2 := by
      refine hy'.1.1.trans_eq ?_
      rw [Real.norm_of_nonneg (by positivity), hs_def, ← pow_mul, mul_comm (n + 1), hd_def]
    have hb2 : ‖u (y + s • v)‖ ≤ C * (1 + ‖v‖) ^ (2 * (n + 1)) * s ^ 2 := by
      refine hz'.1.1.trans ?_
      rw [Real.norm_of_nonneg (by positivity), mul_assoc]
      gcongr
      refine (pow_le_pow_left₀ (norm_nonneg _) (hseg _ (right_mem_segment ℝ _ _)).1 _).trans_eq ?_
      rw [mul_pow, hs_def, ← pow_mul, mul_comm (n + 1), mul_comm]
    have hfin : s * ‖fderiv ℝ u y v‖ ≤
        s * ((C * (1 + ‖v‖) ^ (2 * (n + 1)) + C + K * ‖v‖ ^ 2) * s) := by
      have h4 : s * ‖fderiv ℝ u y v‖ = ‖s * fderiv ℝ u y v‖ := by
        rw [norm_mul, Real.norm_of_nonneg hs0.le]
      rw [h4]
      have h5 := norm_le_norm_add_norm_sub (u (y + s • v) - u y) (s * fderiv ℝ u y v)
      have h6 := norm_sub_le (u (y + s • v)) (u y)
      linear_combination h5 + h6 + hmvt + hb1 + hb2
    rw [Real.norm_of_nonneg (pow_nonneg hd0.le _)]
    exact le_of_mul_le_mul_left hfin hs0
  intro n
  refine (key n).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [one_mul, norm_pow, norm_pow, norm_norm]
  exact pow_le_pow_of_le_one (norm_nonneg _) hy.le n.le_succ

/-- All the iterated derivatives of a smooth function that vanishes to infinite order at `x`
vanish at `x`. -/
theorem IsFlatAt.iteratedFDeriv_eq_zero (h : IsFlatAt u x) (hu : ContDiffAt ℝ ∞ u x) (k : ℕ) :
    iteratedFDeriv ℝ k u x = 0 := by
  induction k generalizing u with
  | zero =>
    ext m
    simp [h.eq_zero]
  | succ k ih =>
    ext m
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ u) x := hu.fderiv_right (by simp)
    have h1 := (ContinuousLinearMap.apply ℝ ℝ (m (Fin.last k))).iteratedFDeriv_comp_left
      (i := k) (hd.of_le (WithTop.coe_le_coe.2 le_top : (k : ℕ∞ω) ≤ ∞)) le_rfl
    have h2 := ih (h.fderiv_apply hu (m (Fin.last k))) (hd.clm_apply contDiffAt_const)
    change iteratedFDeriv ℝ k
      (ContinuousLinearMap.apply ℝ ℝ (m (Fin.last k)) ∘ fderiv ℝ u) x = 0 at h2
    rw [h1] at h2
    rw [iteratedFDeriv_succ_apply_right]
    exact DFunLike.congr_fun h2 (Fin.init m)

/-- A smooth function whose iterated derivatives all vanish at `x` vanishes to infinite order
at `x`. -/
theorem isFlatAt_of_iteratedFDeriv_eq_zero (hu : ContDiffAt ℝ ∞ u x)
    (h : ∀ k, iteratedFDeriv ℝ k u x = 0) : IsFlatAt u x := by
  have key : ∀ n j : ℕ, iteratedFDeriv ℝ j u =O[𝓝 x] fun y ↦ ‖y - x‖ ^ n := by
    intro n
    induction n with
    | zero =>
      intro j
      simp only [pow_zero]
      exact ((hu.of_le (WithTop.coe_le_coe.2 le_top : ((j + 1 : ℕ) : ℕ∞ω) ≤ ∞)
        ).differentiableAt_iteratedFDeriv (m := j) (by exact_mod_cast j.lt_succ_self)
        ).continuousAt.tendsto.isBigO_one ℝ
    | succ n ih =>
      intro j
      obtain ⟨C, hC0, hC⟩ := (ih (j + 1)).exists_nonneg
      have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (iteratedFDeriv ℝ j u) y := by
        have h1 : ContDiffAt ℝ ((j + 1 : ℕ) : ℕ∞ω) u x :=
          hu.of_le (WithTop.coe_le_coe.2 le_top)
        exact (h1.eventually (by exact_mod_cast WithTop.coe_ne_top)).mono fun y hy ↦
          hy.differentiableAt_iteratedFDeriv (by exact_mod_cast j.lt_succ_self)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hC.bound.and hd)
      refine IsBigO.of_bound C ?_
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      have hsub : segment ℝ x y ⊆ Metric.ball x r :=
        (convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy
      have hmvt := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (f := iteratedFDeriv ℝ j u) (C := C * ‖y - x‖ ^ n)
        (fun z hz ↦ (hball z (hsub hz)).2)
        (fun z hz ↦ by
          rw [norm_fderiv_iteratedFDeriv]
          refine (hball z (hsub hz)).1.trans ?_
          rw [Real.norm_of_nonneg (by positivity)]
          gcongr
          exact norm_sub_le_of_mem_segment hz)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      rw [h j, sub_zero] at hmvt
      rw [Real.norm_of_nonneg (by positivity), pow_succ, ← mul_assoc]
      exact hmvt
  intro n
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ ?_)) (key n 0)
  rw [one_mul, norm_iteratedFDeriv_zero]

/-- A smooth function vanishes to infinite order at `x` if and only if all its iterated
derivatives vanish at `x`. -/
theorem isFlatAt_iff_iteratedFDeriv_eq_zero (hu : ContDiffAt ℝ ∞ u x) :
    IsFlatAt u x ↔ ∀ k, iteratedFDeriv ℝ k u x = 0 :=
  ⟨fun h ↦ h.iteratedFDeriv_eq_zero hu, isFlatAt_of_iteratedFDeriv_eq_zero hu⟩

end Flat

variable {ι : Type*} [Fintype ι]

/-- The derivative of a smooth function vanishes at almost every zero of the function. -/
private lemma ae_fderiv_eq_zero {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ ι → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ∀ᵐ x, x ∈ Ω → u x = 0 → fderiv ℝ u x = 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact Eventually.of_forall fun x _ _ ↦ Subsingleton.elim _ _
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  set Z := {x | x ∈ Ω ∧ u x = 0}
  have hZ : MeasurableSet Z := by
    have : Z = Ω \ (Ω ∩ u ⁻¹' {0}ᶜ) := by
      ext x
      simp [Z]
    rw [this]
    exact hΩ.measurableSet.diff
      (hu.continuousOn.isOpen_inter_preimage hΩ isOpen_compl_singleton).measurableSet
  have hd : ∀ x ∈ Z, HasFDerivWithinAt (fun y ↦ u y • e) ((fderiv ℝ u x).smulRight e) Z x :=
    fun x hx ↦ (((hu.contDiffAt (hΩ.mem_nhds hx.1)).differentiableAt
      (by simp)).hasFDerivAt.smul_const e).hasFDerivWithinAt
  have key : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict Z,
      ‖(fderiv ℝ u x).smulRight e - 0‖₊ ≤ (n + 1 : NNReal)⁻¹ := by
    intro n
    refine ApproximatesLinearOn.norm_fderiv_sub_le volume (f := fun y ↦ u y • e) ?_ hZ _ hd
    intro x hx y hy
    simp only [hx.2, hy.2, zero_smul, sub_self, zero_apply, norm_zero]
    positivity
  rw [← ae_all_iff, ae_restrict_iff' hZ] at key
  filter_upwards [key] with x hx h1 h2
  have h3 : ‖(fderiv ℝ u x).smulRight e‖₊ = 0 := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) zero_le
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have := hx ⟨h1, h2⟩ n
    rw [sub_zero] at this
    exact this.trans (by simpa [one_div] using hn.le)
  ext v
  have h4 := DFunLike.congr_fun (nnNorm_eq_zero.1 h3) v
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  simpa [he0] using h4

/-- The iterated partial derivative of `u` along the list of coordinate directions `l`. -/
private noncomputable def partials [DecidableEq ι] (u : EuclideanSpace ℝ ι → ℝ) :
    List ι → EuclideanSpace ℝ ι → ℝ
  | [] => u
  | i :: l => fun y ↦ fderiv ℝ (partials u l) y (EuclideanSpace.single i 1)

/-- The iterated partial derivatives of a smooth function are smooth. -/
private lemma contDiffOn_partials [DecidableEq ι] {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ ι → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (l : List ι) :
    ContDiffOn ℝ ∞ (partials u l) Ω := by
  induction l with
  | nil => exact hu
  | cons i l ih => exact (ih.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

omit [Fintype ι] in
/-- Differentiating first in the direction `i` amounts to appending `i` to the list. -/
private lemma partials_append [DecidableEq ι] (u : EuclideanSpace ℝ ι → ℝ) (l : List ι) (i : ι) :
    partials u (l ++ [i]) =
      partials (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.cons_append, partials, ih]

/-- The `k`-th derivative vanishes at `x` if all the partial derivatives of order `k` do. -/
private lemma iteratedFDeriv_eq_zero_of_partials [DecidableEq ι] {x : EuclideanSpace ℝ ι}
    (k : ℕ) {u : EuclideanSpace ℝ ι → ℝ} (hu : ContDiffAt ℝ ∞ u x)
    (h : ∀ l : List ι, l.length = k → partials u l x = 0) : iteratedFDeriv ℝ k u x = 0 := by
  induction k generalizing u with
  | zero =>
    ext m
    simpa [partials] using h [] rfl
  | succ k ih =>
    ext m
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ u) x := hu.fderiv_right (by simp)
    have h0 : ∀ i : ι, ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
        (iteratedFDeriv ℝ k (fderiv ℝ u) x (Fin.init m)) = 0 := by
      intro i
      have h1 := (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).iteratedFDeriv_comp_left
        (i := k) (hd.of_le (WithTop.coe_le_coe.2 le_top : (k : ℕ∞ω) ≤ ∞)) le_rfl
      have h2 := ih (u := fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1))
        (hd.clm_apply contDiffAt_const) fun l hl ↦ by
          rw [← partials_append]
          exact h _ (by simp [hl])
      change iteratedFDeriv ℝ k
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)) ∘ fderiv ℝ u) x = 0
        at h2
      rw [h1] at h2
      exact DFunLike.congr_fun h2 (Fin.init m)
    have h3 : iteratedFDeriv ℝ k (fderiv ℝ u) x (Fin.init m) = 0 := by
      apply ContinuousLinearMap.coe_injective
      refine (EuclideanSpace.basisFun ι ℝ).toBasis.ext fun i ↦ ?_
      simpa using h0 i
    rw [iteratedFDeriv_succ_apply_right, h3]
    rfl

/-- A smooth function vanishes to infinite order at almost every point of its zero set. -/
theorem ae_isFlatAt {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ ι → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) : ∀ᵐ x, x ∈ Ω → u x = 0 → IsFlatAt u x := by
  classical
  have key : ∀ l : List ι, ∀ᵐ x, x ∈ Ω → u x = 0 → partials u l x = 0 := by
    intro l
    induction l with
    | nil => exact Eventually.of_forall fun x _ h ↦ h
    | cons i l ih =>
      filter_upwards [ih, ae_fderiv_eq_zero hΩ (contDiffOn_partials hΩ hu l)] with x h1 h2 hx h0
      simp [partials, h2 hx (h1 hx h0)]
  rw [← ae_all_iff] at key
  filter_upwards [key] with x hx hΩx h0
  have hux : ContDiffAt ℝ ∞ u x := hu.contDiffAt (hΩ.mem_nhds hΩx)
  exact isFlatAt_of_iteratedFDeriv_eq_zero hux fun k ↦
    iteratedFDeriv_eq_zero_of_partials k hux fun l _ ↦ hx l hΩx h0

/-- The zero set of a real analytic function that is not identically zero on a connected open set
is a null set. -/
theorem volume_zeros_eq_zero {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    (hc : IsPreconnected Ω) {u : EuclideanSpace ℝ ι → ℝ} (hu : AnalyticOnNhd ℝ u Ω)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ Ω) (h0 : u x₀ ≠ 0) :
    volume {x ∈ Ω | u x = 0} = 0 := by
  by_contra hpos
  have hsm : ContDiffOn ℝ ∞ u Ω := hu.contDiffOn hΩ.uniqueDiffOn
  obtain ⟨x₁, ⟨hx₁, -⟩, hflat⟩ : ∃ x, (x ∈ Ω ∧ u x = 0) ∧ IsFlatAt u x := by
    by_contra h
    push Not at h
    refine hpos (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [ae_isFlatAt hΩ hsm] with x hx hmem
    exact h x hmem (hx hmem.1 hmem.2)
  have hzero := hflat.iteratedFDeriv_eq_zero (hsm.contDiffAt (hΩ.mem_nhds hx₁))
  obtain ⟨p, r, hp⟩ := hu x₁ hx₁
  have hev : u =ᶠ[𝓝 x₁] 0 := by
    filter_upwards [Metric.eball_mem_nhds x₁ hp.r_pos] with y hy
    have hy' : y - x₁ ∈ Metric.eball (0 : EuclideanSpace ℝ ι) r := by
      rwa [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, ← eDist_eq_eNorm_sub]
    have h1 := hp.hasSum_iteratedFDeriv hy'
    simp only [hzero, zero_apply, smul_zero, add_sub_cancel] at h1
    exact h1.unique hasSum_zero
  exact h0 (hu.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx₁ hev hx₀)

/-- A measure with `ν(B(a, s)) ≤ C s^m` is bounded by a multiple of Lebesgue measure. -/
theorem exists_le_smul_volume {ν : Measure (EuclideanSpace ℝ ι)} {C : ℝ}
    (h : ∀ a, ∀ s : ℝ, 0 < s → ν (Metric.ball a s) ≤ ENNReal.ofReal (C * s ^ Fintype.card ι)) :
    ∃ C' : ENNReal, C' ≠ ⊤ ∧ ν ≤ C' • volume := by
  set m := Fintype.card ι with hm
  set K : ENNReal := 2 ^ m * ENNReal.ofReal (max C 0 + 1) with hK
  have hK0 : K ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ two_ne_zero) ?_
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hKt : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.ofReal_ne_top
  have hball : ∀ a, ∀ s : ℝ, 0 < s →
      ν (Metric.ball a s) ≤ ENNReal.ofReal (max C 0 + 1) * ENNReal.ofReal s ^ m := by
    intro a s hs
    refine (h a s hs).trans ?_
    rw [← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hsmall : ∀ t : Set (EuclideanSpace ℝ ι), Metric.ediam t ≤ 1 →
      ν t ≤ K * Metric.ediam t ^ (m : ℝ) := by
    intro t ht
    rw [ENNReal.rpow_natCast]
    rcases t.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    have htop : Metric.ediam t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ht
    have hdist : ∀ b ∈ t, dist b a ≤ Metric.diam t := fun b hb ↦
      Metric.dist_le_diam_of_mem' htop hb ha
    have hdiam : Metric.ediam t = ENNReal.ofReal (Metric.diam t) :=
      (ENNReal.ofReal_toReal htop).symm
    rcases (Metric.diam_nonneg (s := t)).eq_or_lt with h0 | h0
    · have hsub : ∀ s : ℝ, 0 < s → t ⊆ Metric.ball a s := fun s hs b hb ↦
        (hdist b hb).trans_lt (h0 ▸ hs)
      rw [hdiam, ← h0, ENNReal.ofReal_zero]
      have hlim : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (max C 0 + 1) * ENNReal.ofReal s ^ m)
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal (max C 0 + 1) * 0 ^ m)) := by
        refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow ?_) (Or.inr ENNReal.ofReal_ne_top)
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      refine (ge_of_tendsto hlim ?_).trans ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact (measure_mono (hsub s hs)).trans (hball a s hs)
      · rw [hK]
        exact mul_le_mul' (le_mul_of_one_le_left' (one_le_pow₀ (one_le_two : (1 : ENNReal) ≤ 2)))
          le_rfl
    · have hsub : t ⊆ Metric.ball a (2 * Metric.diam t) := fun b hb ↦
        (hdist b hb).trans_lt (by linarith)
      refine (measure_mono hsub).trans ((hball a _ (by positivity)).trans_eq ?_)
      rw [hdiam, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_pow, hK]
      ring
  have hH : K⁻¹ • ν ≤ μH[(m : ℝ)] := by
    refine Measure.le_hausdorffMeasure _ _ 1 one_pos fun t ht ↦ ?_
    rw [smul_apply, smul_eq_mul]
    calc K⁻¹ * ν t ≤ K⁻¹ * (K * Metric.ediam t ^ (m : ℝ)) := by gcongr; exact hsmall t ht
      _ = Metric.ediam t ^ (m : ℝ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt, one_mul]
  have : (μH[(m : ℝ)] : Measure (EuclideanSpace ℝ ι)).IsAddHaarMeasure := by
    rw [hm, ← finrank_euclideanSpace (𝕜 := ℝ)]
    infer_instance
  set c := Measure.addHaarScalarFactor (μH[(m : ℝ)] : Measure (EuclideanSpace ℝ ι)) volume
  have hc : (μH[(m : ℝ)] : Measure (EuclideanSpace ℝ ι)) = c • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨K * c, ENNReal.mul_ne_top hKt ENNReal.coe_ne_top, Measure.le_iff.2 fun s _ ↦ ?_⟩
  have h1 := hH s
  rw [hc, smul_apply, smul_apply, smul_eq_mul, ENNReal.smul_def, smul_eq_mul]
    at h1
  rw [smul_apply, smul_eq_mul, mul_assoc]
  calc ν s = K * (K⁻¹ * ν s) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hK0 hKt, one_mul]
    _ ≤ K * (c * volume s) := by gcongr

/-! ### The normalised measures `w dx` on a set -/

section Weighted

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {B : Set X} {w : X → ℝ}

/-- The measure `χ_B w dν`, divided by its total mass. -/
private noncomputable def normalizedMeasure (ν : Measure X) (B : Set X) (w : X → ℝ) : Measure X :=
  (ENNReal.ofReal (∫ x in B, w x ∂ν))⁻¹ •
    (ν.restrict B).withDensity fun x ↦ ENNReal.ofReal (w x)

/-- The normalised measure is a probability measure if the mass of `χ_B w dν` is positive. -/
private lemma isProbabilityMeasure_normalizedMeasure (hw : IntegrableOn w B ν)
    (hw0 : ∀ᵐ x ∂ν.restrict B, 0 ≤ w x) (hpos : 0 < ∫ x in B, w x ∂ν) :
    IsProbabilityMeasure (normalizedMeasure ν B w) := by
  constructor
  rw [normalizedMeasure, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hw hw0, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hpos) ENNReal.ofReal_ne_top

/-- Integrals against the normalised measure. -/
private lemma integral_normalizedMeasure (hw : IntegrableOn w B ν)
    (hw0 : ∀ᵐ x ∂ν.restrict B, 0 ≤ w x) (g : X → ℝ) :
    ∫ x, g x ∂normalizedMeasure ν B w = (∫ x in B, w x ∂ν)⁻¹ * ∫ x in B, g x * w x ∂ν := by
  rw [normalizedMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hw0), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hw0] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

/-- If the density is at most `W` on `B` and the total mass at least `c`, then the normalised
measure is at most `c⁻¹ W ν`. -/
private lemma normalizedMeasure_apply_le {s : Set X} (hs : MeasurableSet s)
    {c W : ℝ} (hc : 0 < c) (hcw : c ≤ ∫ x in B, w x ∂ν) (hW : ∀ x ∈ B, w x ≤ W) :
    normalizedMeasure ν B w s ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal W * ν s) := by
  rw [normalizedMeasure, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  refine mul_le_mul' ?_ ?_
  · rw [ENNReal.ofReal_inv_of_pos hc]
    exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hcw)
  refine (setLIntegral_mono (s := s ∩ B) (g := fun _ ↦ ENNReal.ofReal W) measurable_const
    fun x hx ↦ ENNReal.ofReal_le_ofReal (hW x hx.2)).trans ?_
  rw [setLIntegral_const]
  gcongr
  exact Set.inter_subset_left

/-- The normalised measure is concentrated on `B`. -/
private lemma normalizedMeasure_compl {K : Set X} (hK : MeasurableSet K) (hBK : B ⊆ K) :
    normalizedMeasure ν B w Kᶜ = 0 := by
  have h : ν.restrict B Kᶜ = 0 := by
    rw [Measure.restrict_apply hK.compl,
      (Set.disjoint_compl_left_iff_subset.2 hBK).inter_eq, measure_empty]
  rw [normalizedMeasure, smul_apply, (withDensity_absolutelyContinuous _ _) h, smul_zero]

end Weighted

/-- If `F_n → F₀` uniformly on a compact set `K`, the weights `w_n` on `B_n ⊆ K` have mass at
least `c > 0` and `∫_{B_n} F_n² w_n → 0`, then the averages of `F₀²` for `w_n` tend to `0`. -/
private lemma tendsto_average_sq_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    {K : Set X} (hKc : IsCompact K) {c : ℝ} (hc : 0 < c) {B : ℕ → Set X}
    (hB : ∀ n, MeasurableSet (B n)) (hBK : ∀ n, B n ⊆ K) {w : ℕ → X → ℝ}
    (hw : ∀ n, ContinuousOn (w n) K) (hw0 : ∀ n, ∀ x ∈ K, 0 ≤ w n x)
    (hBc : ∀ n, c ≤ ∫ x in B n, w n x ∂ν) {F : ℕ → X → ℝ} {F₀ : X → ℝ}
    (hF : ∀ n, ContinuousOn (F n) K) (hF₀ : ContinuousOn F₀ K)
    (hlim : TendstoUniformlyOn F F₀ atTop K)
    (hT : Tendsto (fun n ↦ ∫ x in B n, F n x ^ 2 * w n x ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ x in B n, w n x ∂ν)⁻¹ * ∫ x in B n, F₀ x ^ 2 * w n x ∂ν) atTop (𝓝 0) := by
  have hint : ∀ n (f : X → ℝ), ContinuousOn f K →
      IntegrableOn (fun x ↦ f x * w n x) (B n) ν := fun n f hf ↦
    ((hf.mul (hw n)).integrableOn_compact' hKc hKc.isClosed.measurableSet).mono_set (hBK n)
  have hwint : ∀ n, IntegrableOn (w n) (B n) ν := fun n ↦
    ((hw n).integrableOn_compact' hKc hKc.isClosed.measurableSet).mono_set (hBK n)
  have hMpos : ∀ n, 0 < ∫ x in B n, w n x ∂ν := fun n ↦ hc.trans_le (hBc n)
  obtain ⟨S, hS⟩ := hKc.exists_bound_of_continuousOn hF₀
  have hK0 : K.Nonempty := by
    rcases (B 0).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have := hMpos 0
      simp [h] at this
    · exact ⟨x, hBK 0 hx⟩
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS _ hK0.some_mem)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set δ := min 1 (ε / 2 / (2 * S + 1))
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδε : δ * (2 * S + 1) ≤ ε / 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h1 : ∀ᶠ n in atTop, ∫ x in B n, F n x ^ 2 * w n x ∂ν < c * (ε / 2) :=
    hT.eventually_lt_const (by positivity)
  filter_upwards [h1, Metric.tendstoUniformlyOn_iff.1 hlim δ hδ0] with n hn hu
  have hsq : ∀ x ∈ K, F₀ x ^ 2 ≤ F n x ^ 2 + ε / 2 := by
    intro x hx
    have h2 := (hu x hx).le
    rw [Real.dist_eq] at h2
    have h3 : |F₀ x| ≤ S := hS x hx
    have h4 : |F₀ x + F n x| ≤ 2 * S + 1 := by
      have h5 : F₀ x + F n x = 2 * F₀ x - (F₀ x - F n x) := by ring
      rw [h5]
      refine (abs_sub _ _).trans (add_le_add ?_ (h2.trans (min_le_left _ _)))
      rw [abs_mul, abs_two]
      gcongr
    have h6 : (F₀ x - F n x) * (F₀ x + F n x) ≤ δ * (2 * S + 1) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul h2 h4 (abs_nonneg _) hδ0.le))
    linear_combination h6 + hδε
  have hle : ∫ x in B n, F₀ x ^ 2 * w n x ∂ν ≤
      (∫ x in B n, F n x ^ 2 * w n x ∂ν) + ε / 2 * ∫ x in B n, w n x ∂ν := by
    have hFi := hint n (fun x ↦ F n x ^ 2) ((hF n).pow 2)
    rw [← integral_const_mul, ← integral_add hFi ((hwint n).const_mul _)]
    refine setIntegral_mono_on (hint n (fun x ↦ F₀ x ^ 2) (hF₀.pow 2))
      (hFi.add ((hwint n).const_mul _)) (hB n) fun x hx ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hsq x (hBK n hx)) (hw0 n x (hBK n hx))
  have hnonneg : 0 ≤ ∫ x in B n, F₀ x ^ 2 * w n x ∂ν :=
    setIntegral_nonneg (hB n) fun x hx ↦ mul_nonneg (sq_nonneg _) (hw0 n x (hBK n hx))
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (hMpos n).le) hnonneg),
    inv_mul_lt_iff₀ (hMpos n)]
  have h8 : c * (ε / 2) ≤ (∫ x in B n, w n x ∂ν) * (ε / 2) := by gcongr; exact hBc n
  linear_combination hle + hn + h8

/-- **The weak limit argument.** Let `μ_n` be probability measures on a compact set `K` with
`μ_n(B(a, s)) ≤ C s^m`, and `F₀` continuous on `K` whose zeros in `K` are a null set. Then
`∫ F₀² dμ_n` does not tend to `0`: a weak limit `τ` would satisfy `F₀ = 0` `τ`-almost everywhere
and `τ(B(a, s)) ≤ C s^m`. -/
private lemma not_tendsto_integral_sq_of_measure_ball_le {K : Set (EuclideanSpace ℝ ι)}
    (hKc : IsCompact K) {μ : ℕ → Measure (EuclideanSpace ℝ ι)} [∀ n, IsProbabilityMeasure (μ n)]
    (hμK : ∀ n, μ n Kᶜ = 0) {C : ℝ}
    (hμ : ∀ n a, ∀ s : ℝ, 0 < s → μ n (Metric.ball a s) ≤ ENNReal.ofReal (C * s ^ Fintype.card ι))
    {F₀ : EuclideanSpace ℝ ι → ℝ} (hF₀ : ContinuousOn F₀ K)
    (hzero : volume {x ∈ K | F₀ x = 0} = 0) :
    ¬ Tendsto (fun n ↦ ∫ x, F₀ x ^ 2 ∂μ n) atTop (𝓝 0) := by
  intro hT
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have haeK : ∀ n, ∀ᵐ x ∂μ n, x ∈ K := fun n ↦ mem_ae_iff.2 (hμK n)
  obtain ⟨x₀, hx₀⟩ := (haeK 0).exists
  set k₀ : K := ⟨x₀, hx₀⟩
  -- the retraction of the space onto `K`
  classical
  set r : EuclideanSpace ℝ ι → K := fun x ↦ if h : x ∈ K then ⟨x, h⟩ else k₀
  have hr : Measurable r :=
    Measurable.dite (s := K) (f := fun x : K ↦ x) (g := fun _ ↦ k₀) measurable_id
      measurable_const hKm
  have hrK : ∀ x ∈ K, (r x : EuclideanSpace ℝ ι) = x := fun x hx ↦ by simp [r, hx]
  set τ : ℕ → ProbabilityMeasure K := fun n ↦ ⟨(μ n).map r, inferInstance⟩
  -- a weakly convergent subsequence
  obtain ⟨σ, -, φ, hφ, hconv⟩ := isCompact_univ.tendsto_subseq (x := τ) fun _ ↦ Set.mem_univ _
  set G : C(K, ℝ) := ⟨K.domRestrict F₀, hF₀.domRestrict⟩
  set G2 : C(K, ℝ) := G ^ 2
  have hτint : ∀ n, ∫ k, G2 k ∂(τ n : Measure K) = ∫ x, F₀ x ^ 2 ∂μ n := by
    intro n
    change ∫ k, G2 k ∂(μ n).map r = _
    rw [integral_map hr.aemeasurable G2.continuous.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [haeK n] with x hx
    change F₀ (r x) ^ 2 = _
    rw [hrK x hx]
  have hG2σ : ∫ k, G2 k ∂(σ : Measure K) = 0 :=
    tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv
        (BoundedContinuousFunction.mkOfCompact G2))
      ((hT.congr fun n ↦ (hτint n).symm).comp hφ.tendsto_atTop)
  have hGσ : ∀ᵐ k ∂(σ : Measure K), G k = 0 := by
    have h1 := (integral_eq_zero_iff_of_nonneg (fun k ↦ by simpa [G2] using sq_nonneg (G k))
      (G2.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1
      hG2σ
    filter_upwards [h1] with k hk
    exact pow_eq_zero_iff two_ne_zero |>.1 (by simpa [G2] using hk)
  -- the limit measure has no mass on small balls
  set ν : Measure (EuclideanSpace ℝ ι) := (σ : Measure K).map Subtype.val with hν
  have hνball : ∀ a, ∀ s : ℝ, 0 < s →
      ν (Metric.ball a s) ≤ ENNReal.ofReal (C * s ^ Fintype.card ι) := by
    intro a s hs
    rw [hν, Measure.map_apply measurable_subtypeVal measurableSet_ball]
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv
      (Metric.isOpen_ball.preimage continuous_subtypeVal)).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
    change (μ (φ n)).map r (Subtype.val ⁻¹' Metric.ball a s) ≤ _
    rw [Measure.map_apply hr (measurable_subtypeVal measurableSet_ball)]
    refine le_trans (measure_mono_ae ?_) (hμ (φ n) a s hs)
    filter_upwards [haeK (φ n)] with x hx h
    have h' : (r x : EuclideanSpace ℝ ι) ∈ Metric.ball a s := h
    rwa [hrK x hx] at h'
  obtain ⟨C', -, hle⟩ := exists_le_smul_volume hνball
  have hνZ : ν {x ∈ K | F₀ x = 0} = 0 := by
    refine le_antisymm ((hle _).trans_eq ?_) zero_le
    rw [smul_apply, hzero, smul_zero]
  have hσZ : (σ : Measure K) (Subtype.val ⁻¹' {x ∈ K | F₀ x = 0}) = 0 :=
    le_antisymm ((Measure.le_map_apply measurable_subtypeVal.aemeasurable _).trans_eq hνZ)
      zero_le
  have hfalse : ∀ᵐ _k ∂(σ : Measure K), False := by
    filter_upwards [hGσ, measure_eq_zero_iff_ae_notMem.1 hσZ] with k h1 h2
    exact h2 ⟨k.property, h1⟩
  exact hfalse.exists.elim fun _ h ↦ h

/-- **Step 5 of the proof of Proposition 5.11.** Let `B_n` be subsets of the closed ball `K` of
measure at least `c > 0` for the measures `w_n dx`, with uniformly bounded densities. If `F_n → F`
uniformly on `K`, `F` is continuous and its zeros in `K` are a null set, then
`∫_{B_n} |F_n|² w_n dx` does not tend to `0`. The proof takes a weak limit `τ` of the measures
`τ_n = χ_{B_n} w_n dx`: `F = 0` `τ`-almost everywhere and `τ(B(a, s)) ≤ C s^m`. -/
theorem not_tendsto_setIntegral {R c W : ℝ} (hc : 0 < c)
    {B : ℕ → Set (EuclideanSpace ℝ ι)} (hB : ∀ n, MeasurableSet (B n))
    (hBK : ∀ n, B n ⊆ Metric.closedBall 0 R) {w : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hw : ∀ n, ContinuousOn (w n) (Metric.closedBall 0 R))
    (hw0 : ∀ n, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R, 0 ≤ w n x ∧ w n x ≤ W)
    (hBc : ∀ n, c ≤ ∫ x in B n, w n x) {F : ℕ → EuclideanSpace ℝ ι → ℝ}
    {F₀ : EuclideanSpace ℝ ι → ℝ} (hF : ∀ n, ContinuousOn (F n) (Metric.closedBall 0 R))
    (hF₀ : ContinuousOn F₀ (Metric.closedBall 0 R))
    (hlim : TendstoUniformlyOn F F₀ atTop (Metric.closedBall 0 R))
    (hzero : volume {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R | F₀ x = 0} = 0) :
    ¬ Tendsto (fun n ↦ ∫ x in B n, F n x ^ 2 * w n x) atTop (𝓝 0) := by
  intro hT
  set K := Metric.closedBall (0 : EuclideanSpace ℝ ι) R
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hwint : ∀ n, IntegrableOn (w n) (B n) := fun n ↦
    ((hw n).integrableOn_compact hKc).mono_set (hBK n)
  have hw0' : ∀ n, ∀ᵐ x ∂volume.restrict (B n), 0 ≤ w n x := fun n ↦
    (ae_restrict_iff' (hB n)).2 (Eventually.of_forall fun x hx ↦ (hw0 n x (hBK n hx)).1)
  set μ : ℕ → Measure (EuclideanSpace ℝ ι) := fun n ↦ normalizedMeasure volume (B n) (w n)
  have : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦
    isProbabilityMeasure_normalizedMeasure (hwint n) (hw0' n) (hc.trans_le (hBc n))
  set C : ℝ := c⁻¹ * max W 0 * (volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1)).toReal with hC
  have hμball : ∀ n a, ∀ s : ℝ, 0 < s →
      μ n (Metric.ball a s) ≤ ENNReal.ofReal (C * s ^ Fintype.card ι) := by
    intro n a s hs
    refine (normalizedMeasure_apply_le measurableSet_ball hc (hBc n)
      fun x hx ↦ (hw0 n x (hBK n hx)).2.trans (le_max_left W 0)).trans_eq ?_
    rw [Measure.addHaar_ball_of_pos volume a hs, finrank_euclideanSpace, hC,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    ring
  refine not_tendsto_integral_sq_of_measure_ball_le hKc
    (fun n ↦ normalizedMeasure_compl hKc.isClosed.measurableSet (hBK n)) hμball hF₀ hzero ?_
  refine (tendsto_average_sq_of_tendsto hKc hc hB hBK hw (fun n x hx ↦ (hw0 n x hx).1) hBc hF hF₀
    hlim hT).congr fun n ↦ ?_
  exact (integral_normalizedMeasure (hwint n) (hw0' n) _).symm

end CLS
