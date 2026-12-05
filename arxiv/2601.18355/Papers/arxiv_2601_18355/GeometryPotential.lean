/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Van Phu Cuong Le, Riccardo
   Molinarolo, "On fractional semilinear wave equations in non-cylindrical domains",
   arXiv:2601.18355, https://arxiv.org/abs/2601.18355, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130729. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.VectorSpace

import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Non-Cylindrical Domain Geometry, Uniform Time Partitions, and Potential Calculus

Geometric exhaustion and nonlinear potential / spatial Nemytskii foundations for
$\ddot{u} + (-\Delta)^s u + \nabla W(u) = f$ on
$\mathcal{O} = \bigcup_{t \in (0, T)} \{t\} \times \Omega_t$ (`arXiv:2601.18355v3`), proved under
standard Lean axioms.

## Main declarations

* `nonCylindricalDomain`, `isBounded_nonCylindricalDomain`, `cylinder_subset_nonCylindricalDomain`,
  `exists_lt_mem_slice_of_isOpen`, `slice_eq_biUnion_Ioo`, `slice_eq_iUnion_rat_Ioo`,
  `uniformPartitionTime`, `interior_cylindrical_exhaustion`.
* `gradient_add_const`, `exists_norm_gradient_le_linear`, `abs_potential_sub_le`,
  `exists_abs_potential_sub_le`, `abs_potential_le_quadratic_of_sub_le`, `nemytskiiGradLp`,
  `norm_nemytskiiGradLp_sub_le`, `norm_nemytskiiGradLp_sq_le`, `integrableOn_comp_potential`,
  `integral_abs_potential_sub_le`, `setIntegral_abs_potential_sub_le_of_subset`.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):

* `\label{hyp on h}`: `nonCylindricalDomain`, `isBounded_nonCylindricalDomain`,
  `subcylinder_subset_nonCylindricalDomain`, `cylinder_subset_nonCylindricalDomain`,
  `exists_lt_mem_slice_of_isOpen`, `slice_eq_biUnion_Ioo`, `slice_eq_iUnion_rat_Ioo`,
  `uniformPartitionTime`, `isCompact_of_isClosed_subset_nonCylindricalDomain`,
  `exists_time_margin_of_isClosed_subset_nonCylindricalDomain`,
  `exists_uniformPartition_slice_mem_of_isClosed_subset`, `interior_cylindrical_exhaustion`.
* `\label{eq: nabla W}`, `\label{property of W}`, `\label{ineq for nabla W(y)}`,
  `\label{ineq for W(x)-W(y)}`, `\label{eq: W u^n - W u}`: `gradient_add_const`,
  `exists_norm_gradient_le_linear`, `abs_potential_sub_le`, `exists_abs_potential_sub_le`,
  `abs_potential_le_quadratic_of_sub_le`, `abs_potential_le_quadratic`, `memLp_gradient_comp`,
  `nemytskiiGradLp`, `nemytskiiGradLp_ae`, `norm_nemytskiiGradLp_sub_le`,
  `norm_nemytskiiGradLp_sq_le`, `integrable_comp_potential_restrict`,
  `integrableOn_comp_potential`, `integral_abs_potential_sub_le`,
  `setIntegral_abs_potential_sub_le_of_subset`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter FractionalSobolev Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Non-Cylindrical Domain Geometry and Uniform Time Partitions -/

/-- The non-cylindrical space-time domain `𝒪 = ⋃_{t ∈ (0, T)} {t} × Ω(t)`. -/
def nonCylindricalDomain {d : ℕ} (T : ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))) :
    Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := { p | p.fst ∈ Ioo 0 T ∧ p.snd ∈ Ω p.fst }
theorem nonCylindricalDomain_def {d : ℕ} (T : ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))) :
    nonCylindricalDomain T Ω = { p | p.fst ∈ Ioo 0 T ∧ p.snd ∈ Ω p.fst } := by rfl
/-- Uniform time-partition node `t^n_k = k * T / n` on `[0, T]`. -/
def uniformPartitionTime (T : ℝ) (n k : ℕ) : ℝ := (k : ℝ) * T / (n : ℝ)
theorem uniformPartitionTime_def (T : ℝ) (n k : ℕ) :
    uniformPartitionTime T n k = (k : ℝ) * T / (n : ℝ) := by rfl
@[simp, grind =] theorem uniformPartitionTime_zero (T : ℝ) (n : ℕ) :
    uniformPartitionTime T n 0 = 0 := by simp [uniformPartitionTime]
@[simp, grind =] theorem uniformPartitionTime_zero_left (n k : ℕ) :
    uniformPartitionTime 0 n k = 0 := by simp [uniformPartitionTime]
@[simp, grind =] theorem uniformPartitionTime_self (T : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    uniformPartitionTime T n n = T := by
  rw [uniformPartitionTime_def, mul_div_cancel_left₀ T (Nat.cast_ne_zero.mpr (by omega))]
@[simp, grind =] theorem uniformPartitionTime_sub_pred (T : ℝ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    uniformPartitionTime T n k - uniformPartitionTime T n (k - 1) = T / (n : ℝ) := by
  rw [uniformPartitionTime_def, uniformPartitionTime_def, Nat.cast_sub hk]; ring
@[simp, grind =] theorem uniformPartitionTime_succ_sub (T : ℝ) (n k : ℕ) :
    uniformPartitionTime T n (k + 1) - uniformPartitionTime T n k = T / (n : ℝ) :=
  uniformPartitionTime_sub_pred T n (Nat.succ_le_succ (Nat.zero_le k))
/-- For `0 < T` and `1 ≤ n`, `k ↦ uniformPartitionTime T n k` is strictly increasing. -/
theorem strictMono_uniformPartitionTime {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (uniformPartitionTime T n) := fun _ _ hk ↦ by
  rw [uniformPartitionTime_def, uniformPartitionTime_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) hT)
    (Nat.cast_pos.mpr (by omega))
/-- For `0 ≤ T` and `k ≤ n`, `uniformPartitionTime T n k ∈ Icc 0 T`. -/
theorem uniformPartitionTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) {n k : ℕ} (hk : k ≤ n) :
    uniformPartitionTime T n k ∈ Icc 0 T := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · obtain rfl : k = 0 := Nat.le_zero.mp hk; exact ⟨by simp, by simpa using hT⟩
  · refine ⟨by rw [uniformPartitionTime_def]; positivity, ?_⟩
    rw [uniformPartitionTime_def, div_le_iff₀ (Nat.cast_pos.mpr hn_pos), mul_comm T]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hT

section NonCylindricalGeometry
variable {d : ℕ} {T : ℝ} {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
@[simp, grind =] theorem mem_nonCylindricalDomain_iff
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    p ∈ nonCylindricalDomain T Ω ↔ p.fst ∈ Ioo 0 T ∧ p.snd ∈ Ω p.fst := by rfl
private lemma nonCylindricalDomain_subset_toLp_prod
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) :
    nonCylindricalDomain T Ω ⊆
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).symm ''
        (Icc (0 : ℝ) T ×ˢ closure (Ω T)) := fun p hp ↦
  ⟨WithLp.ofLp p, ⟨Ioo_subset_Icc_self hp.1, subset_closure (hmono hp.1.1.le hp.1.2.le le_rfl
    hp.2)⟩, by rw [WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.toLp_ofLp]⟩
/-- Boundedness of `nonCylindricalDomain T Ω` when `Ω` is non-decreasing and `Ω T` is bounded. -/
theorem isBounded_nonCylindricalDomain
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) (hbdd : IsBounded (Ω T)) :
    IsBounded (nonCylindricalDomain T Ω) :=
  (((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hbdd.isCompact_closure).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin d))).symm.continuous).isBounded.subset
    (nonCylindricalDomain_subset_toLp_prod hmono)
/-- Cylindrical slab inclusion `(a, b) × Ω(a) ⊆ nonCylindricalDomain T Ω` for `0 ≤ a`, `b ≤ T`. -/
theorem subcylinder_subset_nonCylindricalDomain {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) :
    { p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) | p.fst ∈ Ioo a b ∧ p.snd ∈ Ω a } ⊆
      nonCylindricalDomain T Ω := fun _ ⟨ht, hx⟩ ↦
  ⟨⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩, hmono ha ht.1.le (ht.2.le.trans hb) hx⟩
/-- Forward cylindrical inclusion `(r, T) × Ω(r) ⊆ nonCylindricalDomain T Ω` for `0 ≤ r`. -/
theorem cylinder_subset_nonCylindricalDomain {r : ℝ} (hr : 0 ≤ r)
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) :
    { p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) | p.fst ∈ Ioo r T ∧ p.snd ∈ Ω r } ⊆
      nonCylindricalDomain T Ω := subcylinder_subset_nonCylindricalDomain hr le_rfl hmono
/-- When `nonCylindricalDomain T Ω` is open, every `x ∈ Ω t` (`t ∈ (0, T)`) lies in `Ω r` at some
strictly earlier `r ∈ (0, t)`. -/
theorem exists_lt_mem_slice_of_isOpen (hOpen : IsOpen (nonCylindricalDomain T Ω)) {t : ℝ}
    (ht : t ∈ Ioo 0 T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω t) : ∃ r ∈ Ioo 0 t, x ∈ Ω r := by
  have hcont : Continuous (fun s : ℝ ↦ WithLp.toLp 2 (s, x)) :=
    (WithLp.prod_continuous_toLp 2 ℝ _).comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hOpen.preimage hcont) t ⟨ht, hx⟩
  set r : ℝ := max (t / 2) (t - ε / 2)
  have hr_Ioo : r ∈ Ioo 0 t := ⟨lt_of_lt_of_le (half_pos ht.1) (le_max_left _ _),
    max_lt (half_lt_self ht.1) (by linarith)⟩
  have hr_ball : r ∈ ball t ε := by
    rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr_Ioo.2)]
    linarith [le_max_right (t / 2) (t - ε / 2)]
  exact ⟨r, hr_Ioo, (hball hr_ball).2⟩
/-- Open-domain slice exhaustion `Ω t = ⋃ r ∈ Ioo 0 t, Ω r` for `t ∈ (0, T)`. -/
theorem slice_eq_biUnion_Ioo (hOpen : IsOpen (nonCylindricalDomain T Ω))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Ω t = ⋃ r ∈ Ioo 0 t, Ω r := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun r hr ↦ hmono hr.1.le hr.2.le ht.2.le)
  obtain ⟨r, hr, hxr⟩ := exists_lt_mem_slice_of_isOpen hOpen ht hx; exact mem_biUnion hr hxr
/-- Countable rational-time exhaustion `Ω t = ⋃_{0 < q < t, q ∈ ℚ} Ω(q)` for `t ∈ (0, T)`. -/
theorem slice_eq_iUnion_rat_Ioo (hOpen : IsOpen (nonCylindricalDomain T Ω))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Ω t = ⋃ q : { q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < t }, Ω (q : ℝ) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun q ↦ hmono q.2.1.le q.2.2.le ht.2.le)
  obtain ⟨r, hr, hxr⟩ := exists_lt_mem_slice_of_isOpen hOpen ht hx
  obtain ⟨q, hrq, hqt⟩ := exists_rat_btwn hr.2
  exact mem_iUnion.mpr ⟨⟨q, hr.1.trans hrq, hqt⟩, hmono hr.1.le hrq.le (hqt.le.trans ht.2.le) hxr⟩
/-- Compactness of any closed `K ⊆ nonCylindricalDomain T Ω` when `Ω` is non-decreasing and `Ω T`
is bounded. -/
theorem isCompact_of_isClosed_subset_nonCylindricalDomain
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) (hbdd : IsBounded (Ω T))
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hK_closed : IsClosed K)
    (hK_sub : K ⊆ nonCylindricalDomain T Ω) : IsCompact K :=
  (((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hbdd.isCompact_closure).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin d))).symm.continuous).of_isClosed_subset hK_closed
    (hK_sub.trans (nonCylindricalDomain_subset_toLp_prod hmono))
/-- Separation in time of any closed `K ⊆ nonCylindricalDomain T Ω` from `0` and `T` by a margin
`δ ∈ (0, T / 2)`. -/
theorem exists_time_margin_of_isClosed_subset_nonCylindricalDomain (hT : 0 < T)
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) (hbdd : IsBounded (Ω T))
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hK_closed : IsClosed K)
    (hK_sub : K ⊆ nonCylindricalDomain T Ω) :
    ∃ δ > 0, δ < T / 2 ∧ ∀ p ∈ K, p.fst ∈ Icc δ (T - δ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨T / 4, by positivity, by linarith, fun _ hp ↦ False.elim hp⟩
  have hK := isCompact_of_isClosed_subset_nonCylindricalDomain hmono hbdd hK_closed hK_sub
  let g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ := fun p ↦ min p.fst (T - p.fst)
  have hg_cont : Continuous g := (WithLp.continuous_fst 2 ℝ _).min
    (continuous_const.sub (WithLp.continuous_fst 2 ℝ _))
  obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK.exists_isMinOn hKne hg_cont.continuousOn
  have hp₀_pos : 0 < g p₀ := lt_min (hK_sub hp₀K).1.1 (sub_pos.mpr (hK_sub hp₀K).1.2)
  refine ⟨min (T / 4) (g p₀), lt_min (by positivity) hp₀_pos,
    (min_le_left _ _).trans_lt (by linarith), fun p hp ↦ ?_⟩
  have hle : min (T / 4) (g p₀) ≤ g p := (min_le_right _ _).trans (hp₀_min hp)
  exact ⟨hle.trans (min_le_left _ _), by linarith [hle.trans (min_le_right p.fst (T - p.fst))]⟩
private lemma exists_backward_time_shift_of_isCompact_subset
    (hOpen : IsOpen (nonCylindricalDomain T Ω))
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hK : IsCompact K)
    (hK_sub : K ⊆ nonCylindricalDomain T Ω) :
    ∃ η > 0, ∀ p ∈ K, WithLp.toLp 2 (p.fst - η, p.snd) ∈ nonCylindricalDomain T Ω := by
  obtain ⟨δ, hδ, hthick⟩ := (hK.image (WithLp.prod_continuous_ofLp 2 ℝ
    _)).exists_thickening_subset_open (hOpen.preimage (WithLp.prod_continuous_toLp 2 ℝ _))
    (by rintro _ ⟨p, hpK, rfl⟩; exact hK_sub hpK)
  refine ⟨δ / 2, half_pos hδ, fun p hpK ↦ hthick (mem_thickening_iff.mpr ⟨WithLp.ofLp p,
    mem_image_of_mem _ hpK, ?_⟩)⟩
  change max (dist (p.fst - δ / 2) p.fst) (dist p.snd p.snd) < δ
  rw [dist_self, Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_pos (half_pos hδ), max_eq_left (half_pos hδ).le]; exact half_lt_self hδ
/-- Uniform time-discretization exhaustion of any closed `K ⊆ nonCylindricalDomain T Ω`. -/
theorem exists_uniformPartition_slice_mem_of_isClosed_subset (hT : 0 < T)
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (hOpen : IsOpen (nonCylindricalDomain T Ω)) (hbdd : IsBounded (Ω T))
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hK_closed : IsClosed K)
    (hK_sub : K ⊆ nonCylindricalDomain T Ω) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ p ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ n →
      p.fst ∈ Icc (uniformPartitionTime T n (k - 1)) (uniformPartitionTime T n k) →
      p.snd ∈ Ω (uniformPartitionTime T n (k - 1)) := by
  have hK := isCompact_of_isClosed_subset_nonCylindricalDomain hmono hbdd hK_closed hK_sub
  obtain ⟨η, hη_pos, hshift⟩ := exists_backward_time_shift_of_isCompact_subset hOpen hK hK_sub
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / η)
  refine ⟨max N₀ 1, le_max_right N₀ 1, fun n hn p hpK k hk1 hkn hp_slab ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hstep_lt : T / (n : ℝ) < η := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    have hlt : T < (N₀ : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN₀
    linarith [mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn) : (N₀ : ℝ) ≤ n) hη_pos.le]
  have hmem_shift := hshift p hpK; rw [mem_nonCylindricalDomain_iff] at hmem_shift
  have hstep_eq := uniformPartitionTime_sub_pred T n hk1
  have ht_le : p.fst - η ≤ uniformPartitionTime T n (k - 1) := by linarith [hp_slab.2]
  exact hmono hmem_shift.1.1.le ht_le
    (uniformPartitionTime_mem_Icc hT.le (Nat.sub_le k 1 |>.trans hkn)).2 hmem_shift.2
/-- **Interior cylindrical exhaustion lemma**: for `0 < T`, non-decreasing `Ω` with bounded `Ω T`
and open `nonCylindricalDomain T Ω`, every closed `K ⊆ nonCylindricalDomain T Ω` is compact,
separated in time from `0` and `T`, and exhausted by `⋃_{k=1}^n [t^n_{k-1}, t^n_k] × Ω(t^n_{k-1})`
for all sufficiently large `n`. -/
theorem interior_cylindrical_exhaustion (hT : 0 < T)
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (hOpen : IsOpen (nonCylindricalDomain T Ω)) (hbdd : IsBounded (Ω T))
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hK_closed : IsClosed K)
    (hK_sub : K ⊆ nonCylindricalDomain T Ω) :
    IsCompact K ∧ (∃ δ > 0, δ < T / 2 ∧ ∀ p ∈ K, p.fst ∈ Icc δ (T - δ)) ∧
      (∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ p ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ n →
        p.fst ∈ Icc (uniformPartitionTime T n (k - 1)) (uniformPartitionTime T n k) →
        p.snd ∈ Ω (uniformPartitionTime T n (k - 1))) :=
  ⟨isCompact_of_isClosed_subset_nonCylindricalDomain hmono hbdd hK_closed hK_sub,
    exists_time_margin_of_isClosed_subset_nonCylindricalDomain hT hmono hbdd hK_closed hK_sub,
    exists_uniformPartition_slice_mem_of_isClosed_subset hT hmono hOpen hbdd hK_closed hK_sub⟩
end NonCylindricalGeometry

/-! ### Section 2: Nonlinear Potential and Spatial Nemytskii Calculus -/

section PotentialCalculus
variable {m : ℕ} {W : EuclideanSpace ℝ (Fin m) → ℝ}
/-- Adding an additive constant `c` to a potential `W : ℝ^m → ℝ` leaves `gradient W` unchanged. -/
theorem gradient_add_const (c : ℝ) : gradient (fun y ↦ W y + c) = gradient W := by
  funext y; simp [gradient]
/-- Affine-linear growth `‖gradient W y‖ ≤ C_W * (1 + ‖y‖)` (`C_W > 0`) for Lipschitz `∇W`. -/
theorem exists_norm_gradient_le_linear
    (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) :
    ∃ C_W > 0, ∀ y, ‖gradient W y‖ ≤ C_W * (1 + ‖y‖) := by
  obtain ⟨K, hK, hK_lip⟩ := hLip
  refine ⟨max K ‖gradient W 0‖, lt_of_lt_of_le hK (le_max_left _ _), fun y ↦ ?_⟩
  have h1 : ‖gradient W y‖ ≤ K * ‖y‖ + ‖gradient W 0‖ := calc
    ‖gradient W y‖ = ‖(gradient W y - gradient W 0) + gradient W 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradient W y - gradient W 0‖ + ‖gradient W 0‖ := norm_add_le _ _
    _ ≤ K * ‖y - 0‖ + ‖gradient W 0‖ := by gcongr; exact hK_lip y 0
    _ = K * ‖y‖ + ‖gradient W 0‖ := by rw [sub_zero]
  linarith [mul_le_mul_of_nonneg_right (le_max_left K ‖gradient W 0‖) (norm_nonneg y),
    le_max_right K ‖gradient W 0‖]
/-- Quantitative Fundamental-Theorem-of-Calculus difference bound for a `C¹` potential `W` with
`K`-Lipschitz gradient: `|W x - W y| ≤ (max K 0 * (‖x‖ + ‖y‖) + ‖gradient W 0‖) * ‖x - y‖`. -/
theorem abs_potential_sub_le (hW : ContDiff ℝ 1 W) {K : ℝ}
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (x y : EuclideanSpace ℝ (Fin m)) :
    |W x - W y| ≤ (max K 0 * (‖x‖ + ‖y‖) + ‖gradient W 0‖) * ‖x - y‖ := by
  set K' : ℝ := max K 0
  have hLip' : ∀ u v, ‖gradient W u - gradient W v‖ ≤ K' * ‖u - v‖ := fun u v ↦
    (hLip u v).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
  have hgrad_cont : Continuous (gradient W) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']; exact hLip' u v).continuous
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun θ ↦ y + θ • (x - y)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (x - y) θ := fun θ ↦ by
    have hd := ((hasDerivAt_id' θ).smul_const (x - y)).const_add y; rwa [one_smul] at hd
  have hdW : Differentiable ℝ W := hW.differentiable one_ne_zero
  have hcomp_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ W (γ s)) ⟪gradient W (γ θ), x - y⟫_ℝ θ := fun θ _ ↦
    (hdW (γ θ)).hasGradientAt.hasFDerivAt.comp_hasDerivAt θ (hγ_deriv θ)
  have hint : IntervalIntegrable (fun θ ↦ ⟪gradient W (γ θ), x - y⟫_ℝ) volume 0 1 :=
    ((hgrad_cont.comp hγ_cont).inner continuous_const).intervalIntegrable 0 1
  rw [show W x - W y = ∫ θ in (0 : ℝ)..1, ⟪gradient W (γ θ), x - y⟫_ℝ by
      simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint).symm,
    ← Real.norm_eq_abs]
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖⟪gradient W (γ θ), x - y⟫_ℝ‖ ≤ (K' * (‖x‖ + ‖y‖) + ‖gradient W 0‖) * ‖x - y‖ := by
    intro θ hθ; rw [Set.uIoc_of_le zero_le_one] at hθ
    have h1θ : |1 - θ| ≤ 1 := by rw [abs_of_nonneg (by linarith [hθ.2])]; linarith [hθ.1]
    have hθ1 : |θ| ≤ 1 := by rw [abs_of_nonneg hθ.1.le]; exact hθ.2
    have hγ_norm : ‖γ θ‖ ≤ ‖x‖ + ‖y‖ := by
      rw [show γ θ = (1 - θ) • y + θ • x by simp only [γ]; module]
      calc ‖(1 - θ) • y + θ • x‖ ≤ ‖(1 - θ) • y‖ + ‖θ • x‖ := norm_add_le _ _
        _ = |1 - θ| * ‖y‖ + |θ| * ‖x‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs]
        _ ≤ 1 * ‖y‖ + 1 * ‖x‖ := add_le_add (mul_le_mul_of_nonneg_right h1θ (norm_nonneg y))
            (mul_le_mul_of_nonneg_right hθ1 (norm_nonneg x))
        _ = ‖x‖ + ‖y‖ := by ring
    have hgrad_norm : ‖gradient W (γ θ)‖ ≤ K' * (‖x‖ + ‖y‖) + ‖gradient W 0‖ := calc
      ‖gradient W (γ θ)‖ = ‖(gradient W (γ θ) - gradient W 0) + gradient W 0‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖gradient W (γ θ) - gradient W 0‖ + ‖gradient W 0‖ := norm_add_le _ _
      _ ≤ K' * ‖γ θ - 0‖ + ‖gradient W 0‖ := by gcongr; exact hLip' (γ θ) 0
      _ ≤ K' * (‖x‖ + ‖y‖) + ‖gradient W 0‖ := by rw [sub_zero]; gcongr
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_norm (norm_nonneg _))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
/-- For any `C¹` potential `W : ℝ^m → ℝ` with Lipschitz gradient, there exist `C₁, C₂ > 0` such
that `|W x - W y| ≤ (C₁ * (‖x‖ + ‖y‖) + C₂) * ‖x - y‖` for all `x, y`. -/
theorem exists_abs_potential_sub_le (hW : ContDiff ℝ 1 W)
    (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ x y, |W x - W y| ≤ (C₁ * (‖x‖ + ‖y‖) + C₂) * ‖x - y‖ := by
  obtain ⟨K, hK, hK_lip⟩ := hLip
  refine ⟨K, hK, ‖gradient W 0‖ + 1, by positivity, fun x y ↦ (abs_potential_sub_le hW hK_lip x
    y).trans ?_⟩
  rw [max_eq_left hK.le]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
/-- Quadratic growth `|W y| ≤ |W 0| + C₁ * ‖y‖ ^ 2 + C₂ * ‖y‖` from `|W x - W z| ≤ ...`. -/
theorem abs_potential_le_quadratic_of_sub_le {C₁ C₂ : ℝ}
    (hsub : ∀ x z, |W x - W z| ≤ (C₁ * (‖x‖ + ‖z‖) + C₂) * ‖x - z‖)
    (y : EuclideanSpace ℝ (Fin m)) : |W y| ≤ |W 0| + C₁ * ‖y‖ ^ 2 + C₂ * ‖y‖ := by
  have h0 := hsub y 0; simp only [norm_zero, add_zero, sub_zero] at h0
  calc |W y| = |W 0 + (W y - W 0)| := by ring_nf
    _ ≤ |W 0| + |W y - W 0| := abs_add_le _ _
    _ ≤ |W 0| + (C₁ * ‖y‖ + C₂) * ‖y‖ := by linarith
    _ = |W 0| + C₁ * ‖y‖ ^ 2 + C₂ * ‖y‖ := by ring
/-- Quantitative quadratic bound `|W y| ≤ |W 0| + max K 0 * ‖y‖ ^ 2 + ‖gradient W 0‖ * ‖y‖`. -/
theorem abs_potential_le_quadratic (hW : ContDiff ℝ 1 W) {K : ℝ}
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (y : EuclideanSpace ℝ (Fin m)) :
    |W y| ≤ |W 0| + max K 0 * ‖y‖ ^ 2 + ‖gradient W 0‖ * ‖y‖ :=
  abs_potential_le_quadratic_of_sub_le (abs_potential_sub_le hW hLip) y
private lemma continuous_of_potential_sub_le {C₁ C₂ : ℝ}
    (hsub : ∀ x y, |W x - W y| ≤ (C₁ * (‖x‖ + ‖y‖) + C₂) * ‖x - y‖) : Continuous W := by
  rw [continuous_iff_continuousAt]; intro y₀; rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
      (C₁ * (‖x‖ + ‖y₀‖) + C₂) * ‖x - y₀‖) := by fun_prop
  refine squeeze_zero_norm (fun x ↦ ?_) (by simpa using (hcont.continuousAt (x := y₀)).tendsto)
  rw [Real.norm_eq_abs]; exact hsub x y₀
end PotentialCalculus
private lemma lp_norm_sq_eq_integral {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))
private lemma integral_mul_le_sqrt_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : α → ℝ} (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) :
    ∫ x, f₁ x * f₂ x ∂μ ≤ Real.sqrt (∫ x, f₁ x ^ 2 ∂μ) * Real.sqrt (∫ x, f₂ x ^ 2 ∂μ) := by
  have heq : ∫ x, f₁ x * f₂ x ∂μ = ⟪hf₂.toLp f₂, hf₁.toLp f₁⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf₁.coeFn_toLp, hf₂.coeFn_toLp] with x h1 h2; simp [h1, h2]
  have hnorm : ∀ {f : α → ℝ} (hf : MemLp f 2 μ), ‖hf.toLp f‖ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
    intro f hf; rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), lp_norm_sq_eq_integral]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]
  rw [heq]; exact (real_inner_le_norm _ _).trans_eq (by rw [hnorm hf₂, hnorm hf₁, mul_comm])

section Nemytskii
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}
/-- `MemLp` membership of `gradient W ∘ u` in `L²(Ω; ℝ^m)` on bounded `Ω`. -/
theorem memLp_gradient_comp (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) {Ω : Set E} (hΩ_bdd : IsBounded Ω)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ gradient W (u x)) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hcont : Continuous (gradient W) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]; exact hLip x y).continuous
  refine (((Lp.memLp u).norm.const_mul K).add (memLp_const ‖gradient W 0‖)).mono'
    (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) (.of_forall fun x ↦ ?_)
  calc ‖gradient W (u x)‖ = ‖(gradient W (u x) - gradient W 0) + gradient W 0‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖gradient W (u x) - gradient W 0‖ + ‖gradient W 0‖ := norm_add_le _ _
    _ ≤ K * ‖u x - 0‖ + ‖gradient W 0‖ := by gcongr; exact hLip (u x) 0
    _ = K * ‖u x‖ + ‖gradient W 0‖ := by rw [sub_zero]
/-- Spatial `L²(Ω; ℝ^m)` Nemytskii operator `u ↦ gradient W ∘ u` on bounded `Ω`. -/
def nemytskiiGradLp (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) {Ω : Set E} (hΩ_bdd : IsBounded Ω)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) :=
  (memLp_gradient_comp W hK hLip hΩ_bdd u).toLp (fun x ↦ gradient W (u x))
theorem nemytskiiGradLp_def (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) {Ω : Set E} (hΩ_bdd : IsBounded Ω)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    nemytskiiGradLp W hK hLip hΩ_bdd u =
      (memLp_gradient_comp W hK hLip hΩ_bdd u).toLp (fun x ↦ gradient W (u x)) := by rfl
/-- Almost-everywhere evaluation `nemytskiiGradLp W hK hLip hΩ_bdd u =ᵐ gradient W ∘ u`. -/
theorem nemytskiiGradLp_ae (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) {Ω : Set E} (hΩ_bdd : IsBounded Ω)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    (nemytskiiGradLp W hK hLip hΩ_bdd u : E → EuclideanSpace ℝ (Fin m))
      =ᵐ[volume.restrict Ω] fun x ↦ gradient W (u x) :=
  (memLp_gradient_comp W hK hLip hΩ_bdd u).coeFn_toLp
/-- Global `K`-Lipschitz continuity of `nemytskiiGradLp` on `L²(Ω; ℝ^m)`. -/
theorem norm_nemytskiiGradLp_sub_le (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) {Ω : Set E} (hΩ_bdd : IsBounded Ω)
    (u v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ‖nemytskiiGradLp W hK hLip hΩ_bdd u - nemytskiiGradLp W hK hLip hΩ_bdd v‖ ≤ K * ‖u - v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hK (norm_nonneg (u - v)))
  rw [lp_norm_sq_eq_integral, mul_pow, lp_norm_sq_eq_integral, ← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
    ((Lp.memLp (u - v)).norm.integrable_sq.const_mul (K ^ 2)) ?_
  filter_upwards [Lp.coeFn_sub (nemytskiiGradLp W hK hLip hΩ_bdd u)
      (nemytskiiGradLp W hK hLip hΩ_bdd v),
    nemytskiiGradLp_ae W hK hLip hΩ_bdd u, nemytskiiGradLp_ae W hK hLip hΩ_bdd v,
    Lp.coeFn_sub u v] with x hsub_g hu hv hsub_uv
  rw [hsub_g, Pi.sub_apply, hu, hv, hsub_uv, Pi.sub_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hLip (u x) (v x)) 2
/-- Squared `L²(Ω; ℝ^m)` norm bound `‖nemytskiiGradLp ... u‖ ^ 2 ≤ 2 * C_W ^ 2 * (|Ω| + ‖u‖ ^ 2)`
under `‖gradient W y‖ ≤ C_W * (1 + ‖y‖)`. -/
theorem norm_nemytskiiGradLp_sq_le (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {C_W : ℝ} (hCW : ∀ y, ‖gradient W y‖ ≤ C_W * (1 + ‖y‖)) {Ω : Set E} (hΩ_bdd : IsBounded Ω)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ‖nemytskiiGradLp W hK hLip hΩ_bdd u‖ ^ 2 ≤
      2 * C_W ^ 2 * ((volume Ω).toReal + ‖u‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  rw [lp_norm_sq_eq_integral]
  have hint_u : Integrable (fun x ↦ ‖u x‖ ^ 2) (volume.restrict Ω) :=
    (Lp.memLp u).norm.integrable_sq
  have hint_rhs : Integrable (fun x ↦ 2 * C_W ^ 2 * (1 + ‖u x‖ ^ 2)) (volume.restrict Ω) :=
    ((integrable_const (1 : ℝ)).add hint_u).const_mul (2 * C_W ^ 2)
  refine (integral_mono_ae ((Lp.memLp _).norm.integrable_sq) hint_rhs ?_).trans_eq ?_
  · filter_upwards [nemytskiiGradLp_ae W hK hLip hΩ_bdd u] with x hx; rw [hx]
    have h1 : ‖gradient W (u x)‖ ^ 2 ≤ C_W ^ 2 * (1 + ‖u x‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hCW (u x)) 2
    exact h1.trans (by nlinarith [sq_nonneg (1 - ‖u x‖), sq_nonneg C_W])
  · rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_u, integral_const,
      Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one, lp_norm_sq_eq_integral]
private lemma integrable_comp_potential_of_memLp {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hW : ContDiff ℝ 1 W) {K : ℝ} (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {Ω : Set E} (hΩ_bdd : IsBounded Ω) {u : E → EuclideanSpace ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict Ω)) : Integrable (fun x ↦ W (u x)) (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  refine (((integrable_const |W 0|).add (hu.norm.integrable_sq.const_mul (max K 0))).add
    ((hu.norm.integrable one_le_two).const_mul ‖gradient W 0‖)).mono'
    (hW.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_potential_le_quadratic hW hLip (u x))
/-- Spatial `L¹(Ω)` integrability of `W ∘ u` and `|W ∘ u|` on bounded `Ω` for `u ∈ L²(Ω; ℝ^m)`. -/
theorem integrable_comp_potential_restrict {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hW : ContDiff ℝ 1 W) (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {Ω : Set E} (hΩ_bdd : IsBounded Ω)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    Integrable (fun x ↦ W (u x)) (volume.restrict Ω) ∧
      Integrable (fun x ↦ |W (u x)|) (volume.restrict Ω) := by
  obtain ⟨_, -, hK_lip⟩ := hLip
  exact ⟨integrable_comp_potential_of_memLp hW hK_lip hΩ_bdd (Lp.memLp u),
    (integrable_comp_potential_of_memLp hW hK_lip hΩ_bdd (Lp.memLp u)).abs⟩
/-- Spatial `L¹(Ω)` integrability of `W ∘ u` and `|W ∘ u|` on bounded `Ω` for global `u ∈ L²`. -/
theorem integrableOn_comp_potential {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hW : ContDiff ℝ 1 W) (hLip : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {Ω : Set E} (hΩ_bdd : IsBounded Ω) (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure E)) :
    Integrable (fun x ↦ W (u x)) (volume.restrict Ω) ∧
      Integrable (fun x ↦ |W (u x)|) (volume.restrict Ω) := by
  obtain ⟨_, -, hK_lip⟩ := hLip
  exact ⟨integrable_comp_potential_of_memLp hW hK_lip hΩ_bdd ((Lp.memLp u).restrict Ω),
    (integrable_comp_potential_of_memLp hW hK_lip hΩ_bdd ((Lp.memLp u).restrict Ω)).abs⟩
private lemma integrable_and_integral_abs_potential_sub_le {W : EuclideanSpace ℝ (Fin m) → ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hsub : ∀ x y, |W x - W y| ≤ (C₁ * (‖x‖ + ‖y‖) + C₂) * ‖x - y‖) {Ω : Set E}
    (hΩ_bdd : IsBounded Ω) (u v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    Integrable (fun x ↦ |W (u x) - W (v x)|) (volume.restrict Ω) ∧
      ∫ x, |W (u x) - W (v x)| ∂volume.restrict Ω ≤
        (C₁ * (‖u‖ + ‖v‖) + C₂ * Real.sqrt (volume Ω).toReal) * ‖u - v‖ := by
  let μ : Measure E := volume.restrict Ω
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hW_cont : Continuous W := continuous_of_potential_sub_le hsub
  have hu2 : MemLp (fun x ↦ ‖u x‖) 2 μ := (Lp.memLp u).norm
  have hv2 : MemLp (fun x ↦ ‖v x‖) 2 μ := (Lp.memLp v).norm
  have hd2 : MemLp (fun x ↦ ‖(u - v) x‖) 2 μ := (Lp.memLp (u - v)).norm
  have h12 : MemLp (fun _ : E ↦ (1 : ℝ)) 2 μ := memLp_const 1
  have hint_u : Integrable (fun x ↦ C₁ * (‖u x‖ * ‖(u - v) x‖)) μ :=
    (hu2.integrable_mul hd2).const_mul C₁
  have hint_v : Integrable (fun x ↦ C₁ * (‖v x‖ * ‖(u - v) x‖)) μ :=
    (hv2.integrable_mul hd2).const_mul C₁
  have hint_1 : Integrable (fun x ↦ C₂ * (1 * ‖(u - v) x‖)) μ :=
    (h12.integrable_mul hd2).const_mul C₂
  have hint_uv : Integrable
      (fun x ↦ C₁ * (‖u x‖ * ‖(u - v) x‖) + C₁ * (‖v x‖ * ‖(u - v) x‖)) μ := hint_u.add hint_v
  have hdom : Integrable (fun x ↦ (C₁ * (‖u x‖ * ‖(u - v) x‖) + C₁ * (‖v x‖ * ‖(u - v) x‖)) +
      C₂ * (1 * ‖(u - v) x‖)) μ := hint_uv.add hint_1
  have hpoint_ae : ∀ᵐ x ∂μ, |W (u x) - W (v x)| ≤
      (C₁ * (‖u x‖ * ‖(u - v) x‖) + C₁ * (‖v x‖ * ‖(u - v) x‖)) + C₂ * (1 * ‖(u - v) x‖) := by
    filter_upwards [Lp.coeFn_sub u v] with x hx
    exact (hsub (u x) (v x)).trans_eq (by rw [hx, Pi.sub_apply]; ring)
  have hint_W : Integrable (fun x ↦ |W (u x) - W (v x)|) μ :=
    hdom.mono' (((hW_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).sub
      (hW_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))).norm)
      (hpoint_ae.mono fun _ hx ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hx)
  have hsq_norm : ∀ w : Lp (EuclideanSpace ℝ (Fin m)) 2 μ,
      Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ) = ‖w‖ := fun w ↦ by
    rw [← lp_norm_sq_eq_integral w, Real.sqrt_sq (norm_nonneg w)]
  refine ⟨hint_W, (integral_mono_ae hint_W hdom hpoint_ae).trans ?_⟩
  rw [integral_add hint_uv hint_1, integral_add hint_u hint_v,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hbu := mul_le_mul_of_nonneg_left (integral_mul_le_sqrt_sq hu2 hd2) hC₁
  have hbv := mul_le_mul_of_nonneg_left (integral_mul_le_sqrt_sq hv2 hd2) hC₁
  have hb1 := mul_le_mul_of_nonneg_left (integral_mul_le_sqrt_sq h12 hd2) hC₂
  rw [hsq_norm u, hsq_norm (u - v)] at hbu; rw [hsq_norm v, hsq_norm (u - v)] at hbv
  rw [show Real.sqrt (∫ _ : E, (1 : ℝ) ^ 2 ∂μ) = Real.sqrt (volume Ω).toReal by
    simp [μ, Measure.real], hsq_norm (u - v)] at hb1; linarith
/-- Spatial `L¹(Ω)` potential difference bound via `L²(Ω)` Cauchy--Schwarz:
`∫ x in Ω, |W(u x) - W(v x)| ≤ (C₁ * (‖u‖ + ‖v‖) + C₂ * √|Ω|) * ‖u - v‖`. -/
theorem integral_abs_potential_sub_le {W : EuclideanSpace ℝ (Fin m) → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hsub : ∀ x y, |W x - W y| ≤ (C₁ * (‖x‖ + ‖y‖) + C₂) * ‖x - y‖) {Ω : Set E}
    (hΩ_bdd : IsBounded Ω) (u v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ∫ x, |W (u x) - W (v x)| ∂volume.restrict Ω ≤
      (C₁ * (‖u‖ + ‖v‖) + C₂ * Real.sqrt (volume Ω).toReal) * ‖u - v‖ :=
  (integrable_and_integral_abs_potential_sub_le hC₁ hC₂ hsub hΩ_bdd u v).2
/-- Subdomain `L¹(Ω_t)` potential difference estimate controlled by `L²(Ω_T)` norms for global
`u, v : Lp (EuclideanSpace ℝ (Fin m)) 2 volume` when `Ω_t ⊆ Ω_T` and `Ω_T` is bounded. -/
theorem setIntegral_abs_potential_sub_le_of_subset {W : EuclideanSpace ℝ (Fin m) → ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hsub : ∀ x y, |W x - W y| ≤ (C₁ * (‖x‖ + ‖y‖) + C₂) * ‖x - y‖)
    {Ωt ΩT : Set E} (hΩtT : Ωt ⊆ ΩT) (hΩT_bdd : IsBounded ΩT)
    (u v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure E)) :
    ∫ x in Ωt, |W (u x) - W (v x)| ≤
      (C₁ * (‖LpToLpRestrictCLM E (EuclideanSpace ℝ (Fin m)) ℝ volume 2 ΩT u‖ +
          ‖LpToLpRestrictCLM E (EuclideanSpace ℝ (Fin m)) ℝ volume 2 ΩT v‖) +
        C₂ * Real.sqrt (volume ΩT).toReal) *
        ‖LpToLpRestrictCLM E (EuclideanSpace ℝ (Fin m)) ℝ volume 2 ΩT (u - v)‖ := by
  let R := LpToLpRestrictCLM E (EuclideanSpace ℝ (Fin m)) ℝ (volume : Measure E) 2 ΩT
  obtain ⟨hint_R, hle_R⟩ :=
    integrable_and_integral_abs_potential_sub_le hC₁ hC₂ hsub hΩT_bdd (R u) (R v)
  have hae_eq : (fun x ↦ |W (u x) - W (v x)|) =ᵐ[volume.restrict ΩT]
      fun x ↦ |W (R u x) - W (R v x)| := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ ΩT u, LpToLpRestrictCLM_coeFn ℝ ΩT v] with x hu hv
    rw [hu, hv]
  calc ∫ x in Ωt, |W (u x) - W (v x)| ≤ ∫ x in ΩT, |W (u x) - W (v x)| :=
        setIntegral_mono_set (hint_R.congr hae_eq.symm)
          (.of_forall fun _ ↦ abs_nonneg _) (.of_forall hΩtT)
    _ = ∫ x, |W (R u x) - W (R v x)| ∂volume.restrict ΩT := integral_congr_ae hae_eq
    _ ≤ _ := by rwa [map_sub]
end Nemytskii

end Papers.arxiv_2601_18355
