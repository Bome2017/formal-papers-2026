module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grittin Nuntasombat, Nattawut Phetmak,
   Jittat Fakcharoenphol, "Robust Bichromatic Classification in 3D Using Planes and Slices",
   arXiv:2607.19754, https://arxiv.org/abs/2607.19754, DOI:
   https://doi.org/10.1109/ECTI-CON64996.2025.11100624. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19754.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Plane Tightening and Halfplane / (Di)wedge / Envelope Lemmas

This module provides the sign-preserving rational-tilt plane-tightening engine and proves
Lemmas 3.2, 3.3 (repaired), and 3.5 of Nuntasombat, Phetmak, and Fakcharoenphol,
*Robust Bichromatic Classification in 3D Using Planes and Slices* (`arXiv:2607.19754`,
`main.tex:717-758`).

## Main results

- `tighten_plane_three_points` and `tighten_plane_three_points_avoid`: sign-preserving
  3-point tightening for planes, halfplanes, wedges, and diwedges.
- `lemma_3_2_canonical_halfplane` (`lem:cannonical-halfplane`, `main.tex:717-720`).
- `lemma_3_3_repaired_wedge` and `lemma_3_3_repaired_diwedge` (`lem:general_algo`,
  `main.tex:725-728`).
- `lemma_3_5_halfplane_upperEnvelope`, `lemma_3_5_slice_envelopes`, and
  `lemma_3_5_wedge_envelopes` (`blue_surface`, `main.tex:752-755`).
-/

public section

namespace Papers.arxiv_2607_19754

/-! ## Sign Preservation and Orthogonal Directions -/

/-- A plane `h'` preserves all weak signs of `h` on `P` if points in `h.closedHalfspace` stay in
`h'.closedHalfspace` and points in `h.neg.closedHalfspace` stay in `h'.neg.closedHalfspace`. -/
public def SignPreserving (P : Finset Point3) (h h' : Plane3) : Prop :=
  ∀ p ∈ P,
    (h.offset ≤ inner ℝ h.normal p → h'.offset ≤ inner ℝ h'.normal p) ∧
    (inner ℝ h.normal p ≤ h.offset → inner ℝ h'.normal p ≤ h'.offset)

public theorem SignPreserving.refl (P : Finset Point3) (h : Plane3) :
    SignPreserving P h h :=
  fun _ _ ↦ ⟨id, id⟩

public theorem SignPreserving.trans {P : Finset Point3} {h₁ h₂ h₃ : Plane3}
    (h12 : SignPreserving P h₁ h₂) (h23 : SignPreserving P h₂ h₃) :
    SignPreserving P h₁ h₃ :=
  fun p hp ↦ ⟨fun h ↦ (h23 p hp).1 ((h12 p hp).1 h), fun h ↦ (h23 p hp).2 ((h12 p hp).2 h)⟩

public theorem SignPreserving.mem_planeSet {P : Finset Point3} {h h' : Plane3}
    (hsp : SignPreserving P h h') {p : Point3} (hp : p ∈ P) (hon : p ∈ h.planeSet) :
    p ∈ h'.planeSet := by
  rw [Plane3.mem_planeSet] at hon ⊢
  have h1 := (hsp p hp).1 hon.ge
  have h2 := (hsp p hp).2 hon.le
  linarith

public theorem SignPreserving.lt_of_lt {P : Finset Point3} {h h' : Plane3}
    (hsp : SignPreserving P h h') {p : Point3} (hp : p ∈ P)
    (hlt : h'.offset < inner ℝ h'.normal p) :
    h.offset < inner ℝ h.normal p := by
  by_contra hle
  push Not at hle
  have := (hsp p hp).2 hle
  linarith

public theorem SignPreserving.gt_of_gt {P : Finset Point3} {h h' : Plane3}
    (hsp : SignPreserving P h h') {p : Point3} (hp : p ∈ P)
    (hlt : inner ℝ h'.normal p < h'.offset) :
    inner ℝ h.normal p < h.offset := by
  by_contra hge
  push Not at hge
  have := (hsp p hp).1 hge
  linarith

/-- Sign preservation never increases halfplane red or blue outliers. -/
public theorem SignPreserving.halfplane_outliers_le {R B : Finset Point3} {h h' : Plane3}
    (hsp : SignPreserving (R ∪ B) h h') :
    redOutliers R h'.closedHalfspace ≤ redOutliers R h.closedHalfspace ∧
    blueOutliers B h'.closedHalfspace ≤ blueOutliers B h.closedHalfspace := by
  constructor
  · apply redOutliers_le_of_subset
    intro r hr hr'
    rw [Plane3.interior_closedHalfspace, Plane3.mem_openHalfspace] at hr' ⊢
    exact hsp.lt_of_lt (Finset.mem_union_left B hr) hr'
  · apply blueOutliers_le_of_subset
    intro b hb hb'
    rw [Plane3.mem_closedHalfspace] at hb' ⊢
    exact (hsp b (Finset.mem_union_right R hb)).1 hb'

/-- Sign preservation on the first plane of a wedge never increases outliers. -/
public theorem SignPreserving.wedge_left_outliers_le {R B : Finset Point3} {h₁ h₁' h₂ : Plane3}
    (hsp : SignPreserving (R ∪ B) h₁ h₁') :
    redOutliers R (WedgeClassifier.mk h₁' h₂).region ≤
      redOutliers R (WedgeClassifier.mk h₁ h₂).region ∧
    blueOutliers B (WedgeClassifier.mk h₁' h₂).region ≤
      blueOutliers B (WedgeClassifier.mk h₁ h₂).region := by
  constructor
  · apply redOutliers_le_of_subset
    intro r hr hr'
    rw [WedgeClassifier.mem_interior_region] at hr' ⊢
    exact ⟨hsp.lt_of_lt (Finset.mem_union_left B hr) hr'.1, hr'.2⟩
  · apply blueOutliers_le_of_subset
    intro b hb hb'
    rw [WedgeClassifier.mem_region] at hb' ⊢
    exact ⟨(hsp b (Finset.mem_union_right R hb)).1 hb'.1, hb'.2⟩

/-- Sign preservation on the second plane of a wedge never increases outliers. -/
public theorem SignPreserving.wedge_right_outliers_le {R B : Finset Point3} {h₁ h₂ h₂' : Plane3}
    (hsp : SignPreserving (R ∪ B) h₂ h₂') :
    redOutliers R (WedgeClassifier.mk h₁ h₂').region ≤
      redOutliers R (WedgeClassifier.mk h₁ h₂).region ∧
    blueOutliers B (WedgeClassifier.mk h₁ h₂').region ≤
      blueOutliers B (WedgeClassifier.mk h₁ h₂).region := by
  constructor
  · apply redOutliers_le_of_subset
    intro r hr hr'
    rw [WedgeClassifier.mem_interior_region] at hr' ⊢
    exact ⟨hr'.1, hsp.lt_of_lt (Finset.mem_union_left B hr) hr'.2⟩
  · apply blueOutliers_le_of_subset
    intro b hb hb'
    rw [WedgeClassifier.mem_region] at hb' ⊢
    exact ⟨hb'.1, (hsp b (Finset.mem_union_right R hb)).1 hb'.2⟩

/-- Sign preservation on the first plane of a diwedge never increases outliers. -/
public theorem SignPreserving.diwedge_left_outliers_le {R B : Finset Point3}
    {h₁ h₁' h₂ : Plane3} (hne : h₁.closedHalfspace ≠ h₂.closedHalfspace)
    (hne' : h₁'.closedHalfspace ≠ h₂.closedHalfspace)
    (hsp : SignPreserving (R ∪ B) h₁ h₁') :
    redOutliers R (DiwedgeClassifier.mk h₁' h₂ hne').region ≤
      redOutliers R (DiwedgeClassifier.mk h₁ h₂ hne).region ∧
    blueOutliers B (DiwedgeClassifier.mk h₁' h₂ hne').region ≤
      blueOutliers B (DiwedgeClassifier.mk h₁ h₂ hne).region := by
  constructor
  · apply redOutliers_le_of_subset
    intro r hr hr'
    rw [DiwedgeClassifier.mem_interior_region] at hr' ⊢
    rcases hr' with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨hsp.lt_of_lt (Finset.mem_union_left B hr) a, b⟩
    · exact Or.inr ⟨hsp.gt_of_gt (Finset.mem_union_left B hr) a, b⟩
  · apply blueOutliers_le_of_subset
    intro b hb hb'
    rw [DiwedgeClassifier.mem_region] at hb' ⊢
    rcases hb' with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨(hsp b (Finset.mem_union_right R hb)).1 a1, a2⟩
    · exact Or.inr ⟨(hsp b (Finset.mem_union_right R hb)).2 a1, a2⟩

/-- Every nonzero vector in `ℝ³` admits a nonzero orthogonal vector. -/
public theorem exists_ortho_nonzero (n : Point3) (hn : n ≠ 0) :
    ∃ u : Point3, u ≠ 0 ∧ inner ℝ n u = 0 := by
  by_cases h0 : cross3 n (mkPoint3 1 0 0) = 0
  · refine ⟨cross3 n (mkPoint3 0 1 0), ?_, ?_⟩
    · intro h1
      rw [cross3_eq_zero_iff] at h0 h1
      rcases h0 with rfl | ⟨t₀, ht₀⟩
      · exact hn rfl
      rcases h1 with rfl | ⟨t₁, ht₁⟩
      · exact hn rfl
      have e0 : (1 : ℝ) = t₀ * n 0 := by
        simpa using congr_arg (fun p : Point3 ↦ p 0) ht₀
      have f0 : (0 : ℝ) = t₁ * n 0 := by
        simpa using congr_arg (fun p : Point3 ↦ p 0) ht₁
      have f1 : (1 : ℝ) = t₁ * n 1 := by
        simpa using congr_arg (fun p : Point3 ↦ p 1) ht₁
      have hn0 : n 0 ≠ 0 := by intro h; rw [h, mul_zero] at e0; linarith
      have ht1 : t₁ = 0 := (mul_eq_zero.mp f0.symm).resolve_right hn0
      rw [ht1, zero_mul] at f1
      linarith
    · rw [real_inner_comm]
      exact inner_cross3_left n _
  · exact ⟨cross3 n (mkPoint3 1 0 0), h0, by rw [real_inner_comm]; exact inner_cross3_left n _⟩

/-- Two planes with linearly independent normals have distinct closed halfspaces. -/
public theorem closedHalfspace_ne_of_cross3_ne_zero {h₁ h₂ : Plane3}
    (hcr : cross3 h₁.normal h₂.normal ≠ 0) :
    h₁.closedHalfspace ≠ h₂.closedHalfspace := by
  intro heq
  let w : Point3 :=
    inner ℝ h₁.normal h₁.normal • h₂.normal - inner ℝ h₁.normal h₂.normal • h₁.normal
  have hw1 : inner ℝ h₁.normal w = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right]; ring
  have hw2 : 0 < inner ℝ h₂.normal w := by
    have hcalc : inner ℝ h₂.normal w =
        inner ℝ (cross3 h₁.normal h₂.normal) (cross3 h₁.normal h₂.normal) := by
      rw [inner_cross3_self]
      simp only [w, inner_sub_right, real_inner_smul_right,
        real_inner_comm h₂.normal h₁.normal]
      ring
    rw [hcalc, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hcr)
  have h1_pos : 0 < inner ℝ h₁.normal h₁.normal := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr h₁.normal_ne_zero)
  let p : Point3 := (h₁.offset / inner ℝ h₁.normal h₁.normal) • h₁.normal
  have hp1 : inner ℝ h₁.normal p = h₁.offset := by
    simp only [p, real_inner_smul_right]
    exact div_mul_cancel₀ h₁.offset h1_pos.ne'
  let t : ℝ := (|inner ℝ h₂.normal p - h₂.offset| + 1) / inner ℝ h₂.normal w
  let q : Point3 := p - t • w
  have hq1 : q ∈ h₁.closedHalfspace := by
    rw [Plane3.mem_closedHalfspace]
    simp only [q, inner_sub_right, real_inner_smul_right, hw1, mul_zero, sub_zero, hp1, le_refl]
  have hq2 : q ∈ h₂.closedHalfspace := by rwa [← heq]
  rw [Plane3.mem_closedHalfspace] at hq2
  simp only [q, inner_sub_right, real_inner_smul_right] at hq2
  have htw : t * inner ℝ h₂.normal w = |inner ℝ h₂.normal p - h₂.offset| + 1 :=
    div_mul_cancel₀ _ hw2.ne'
  have habs : inner ℝ h₂.normal p - h₂.offset ≤ |inner ℝ h₂.normal p - h₂.offset| :=
    le_abs_self _
  linarith

/-- A plane and its negation always have distinct closed halfspaces. -/
public theorem closedHalfspace_ne_neg (h : Plane3) :
    h.closedHalfspace ≠ h.neg.closedHalfspace := by
  intro heq
  have hpos : 0 < inner ℝ h.normal h.normal := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr h.normal_ne_zero)
  let p : Point3 := ((h.offset + 1) / inner ℝ h.normal h.normal) • h.normal
  have hp : inner ℝ h.normal p = h.offset + 1 := by
    simp only [p, real_inner_smul_right]
    exact div_mul_cancel₀ _ hpos.ne'
  have hp1 : p ∈ h.closedHalfspace := by
    rw [Plane3.mem_closedHalfspace, hp]; linarith
  have hp2 : p ∈ h.neg.closedHalfspace := by rwa [← heq]
  rw [Plane3.mem_neg_closedHalfspace, hp] at hp2
  linarith

/-- Nonzero normal `n + t • u` whenever `n ≠ 0` and `⟪n, u⟫ = 0`. -/
public theorem add_smul_ortho_ne_zero {n u : Point3} (hn : n ≠ 0) (hortho : inner ℝ n u = 0)
    (t : ℝ) : n + t • u ≠ 0 := by
  intro h0
  have h := congr_arg (inner ℝ n) h0
  simp only [inner_add_right, real_inner_smul_right, hortho, mul_zero, add_zero,
    inner_zero_right, real_inner_self_eq_norm_sq] at h
  have : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  linarith

/-- Linear independence of `n + t₁ • u` and `n + t₂ • u` when `n ⊥ u`, `n, u ≠ 0`, `t₁ ≠ t₂`. -/
private theorem cross3_add_smul_ortho_ne_zero {n u : Point3} (hn : n ≠ 0) (hu : u ≠ 0)
    (hortho : inner ℝ n u = 0) {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) :
    cross3 (n + t₁ • u) (n + t₂ • u) ≠ 0 := by
  intro hcr
  rw [cross3_eq_zero_iff] at hcr
  rcases hcr with h0 | ⟨c, hc⟩
  · exact add_smul_ortho_ne_zero hn hortho t₁ h0
  · have h1 := congr_arg (inner ℝ n) hc
    simp only [inner_add_right, real_inner_smul_right, hortho, mul_zero, add_zero,
      real_inner_self_eq_norm_sq] at h1
    have hn2 : ‖n‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne'
    have hc1 : c = 1 := by
      have : (c - 1) * ‖n‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).elim (fun h ↦ by linarith) (fun h ↦ absurd h hn2)
    have h2 := congr_arg (inner ℝ u) hc
    rw [hc1, one_smul] at h2
    have hortho' : inner ℝ u n = 0 := by rw [real_inner_comm]; exact hortho
    simp only [inner_add_right, real_inner_smul_right, hortho', zero_add,
      real_inner_self_eq_norm_sq] at h2
    have hu2 : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
    have : (t₂ - t₁) * ‖u‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).elim (fun h ↦ ht (by linarith)) (fun h ↦ hu2 h)

/-! ## Factored Rational-Tilt Engine -/

/-- Positive-direction tilt along `u` when some off-plane point satisfies `a q * b q < 0`. -/
private theorem tilt_pos_hit (P : Finset Point3) (h : Plane3) (p₁ : Point3)
    (hp₁ : p₁ ∈ h.planeSet) (u : Point3) (hortho : inner ℝ h.normal u = 0)
    (hfix : ∀ q ∈ P, q ∈ h.planeSet → inner ℝ u (q - p₁) = 0)
    (hS : ∃ q ∈ P, q ∉ h.planeSet ∧
      inner ℝ h.normal (q - p₁) * inner ℝ u (q - p₁) < 0) :
    ∃ t : ℝ, 0 < t ∧
      let h' : Plane3 := ⟨h.normal + t • u, inner ℝ (h.normal + t • u) p₁,
        add_smul_ortho_ne_zero h.normal_ne_zero hortho t⟩
      SignPreserving P h h' ∧ (∃ q ∈ P, q ∉ h.planeSet ∧ q ∈ h'.planeSet) := by
  classical
  have hp1_eq : inner ℝ h.normal p₁ = h.offset := Plane3.mem_planeSet.mp hp₁
  let a : Point3 → ℝ := fun q ↦ inner ℝ h.normal (q - p₁)
  let b : Point3 → ℝ := fun q ↦ inner ℝ u (q - p₁)
  have ha_eq : ∀ q, a q = inner ℝ h.normal q - h.offset := fun q ↦ by
    simp only [a, inner_sub_right, hp1_eq]
  let S := P.filter (fun q ↦ q ∉ h.planeSet ∧ a q * b q < 0)
  have hS_ne : S.Nonempty := by
    rcases hS with ⟨q, hqP, hqoff, hqab⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨hqP, hqoff, hqab⟩⟩
  let t : ℝ := S.inf' hS_ne (fun q ↦ -a q / b q)
  rcases Finset.exists_mem_eq_inf' hS_ne (fun q ↦ -a q / b q) with ⟨q₀, hq₀S, hq₀_eq⟩
  have hq₀_flt := Finset.mem_filter.mp hq₀S
  have hq₀_ab : a q₀ * b q₀ < 0 := hq₀_flt.2.2
  have hbq₀_ne : b q₀ ≠ 0 := by intro hb0; rw [hb0, mul_zero] at hq₀_ab; exact lt_irrefl 0 hq₀_ab
  have ht_pos : 0 < t := by
    rw [show t = -a q₀ / b q₀ from hq₀_eq]
    rcases lt_or_gt_of_ne hbq₀_ne with hlt | hgt
    · exact div_pos_of_neg_of_neg (by nlinarith) hlt
    · exact div_pos (by nlinarith) hgt
  let h' : Plane3 := ⟨h.normal + t • u, inner ℝ (h.normal + t • u) p₁,
    add_smul_ortho_ne_zero h.normal_ne_zero hortho t⟩
  have hval : ∀ q, inner ℝ h'.normal q - h'.offset = a q + t * b q := fun q ↦ by
    simp only [h', a, b, inner_sub_right, inner_add_left, real_inner_smul_left]; ring
  refine ⟨t, ht_pos, ?_, q₀, hq₀_flt.1, hq₀_flt.2.1, ?_⟩
  · intro q hqP
    have hv := hval q
    have haq := ha_eq q
    by_cases hon : q ∈ h.planeSet
    · have ha0 : a q = 0 := by rw [haq]; exact sub_eq_zero.mpr (Plane3.mem_planeSet.mp hon)
      have hb0 : b q = 0 := hfix q hqP hon
      rw [ha0, hb0, mul_zero, add_zero] at hv
      constructor <;> intro _ <;> linarith
    · have ha_ne : a q ≠ 0 := by
        rw [haq]; exact sub_ne_zero.mpr (by rwa [Plane3.mem_planeSet] at hon)
      constructor
      · intro hge
        have hapos : 0 < a q := lt_of_le_of_ne (by linarith) ha_ne.symm
        by_cases hb : 0 ≤ b q
        · have : 0 ≤ t * b q := mul_nonneg ht_pos.le hb; linarith
        · push Not at hb
          have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqP, hon, mul_neg_of_pos_of_neg hapos hb⟩
          have htle : t ≤ -a q / b q := Finset.inf'_le (fun p ↦ -a p / b p) hqS
          have hmul : (-a q / b q) * b q ≤ t * b q := mul_le_mul_of_nonpos_right htle hb.le
          rw [div_mul_cancel₀ _ hb.ne] at hmul
          linarith
      · intro hle
        have haneg : a q < 0 := lt_of_le_of_ne (by linarith) ha_ne
        by_cases hb : b q ≤ 0
        · have : t * b q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hb; linarith
        · push Not at hb
          have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqP, hon, mul_neg_of_neg_of_pos haneg hb⟩
          have htle : t ≤ -a q / b q := Finset.inf'_le (fun p ↦ -a p / b p) hqS
          have hmul : t * b q ≤ (-a q / b q) * b q := mul_le_mul_of_nonneg_right htle hb.le
          rw [div_mul_cancel₀ _ hb.ne'] at hmul
          linarith
  · rw [Plane3.mem_planeSet]
    have hv := hval q₀
    have hteq : t = -a q₀ / b q₀ := hq₀_eq
    rw [hteq, div_mul_cancel₀ _ hbq₀_ne] at hv
    linarith

/-- Helper: one-sided tilt case (`S_pos` nonempty, `S_neg` empty for direction `u`) producing two
sign-preserving planes with distinct closed halfspaces, each hitting a new point off `h`. -/
private theorem tilt_two_of_one_sided (P : Finset Point3) (h : Plane3) (p₁ : Point3)
    (hp₁ : p₁ ∈ h.planeSet) (u : Point3) (hu : u ≠ 0) (hortho : inner ℝ h.normal u = 0)
    (hfix : ∀ q ∈ P, q ∈ h.planeSet → inner ℝ u (q - p₁) = 0)
    (hSp : ∃ q ∈ P, q ∉ h.planeSet ∧
      inner ℝ h.normal (q - p₁) * inner ℝ u (q - p₁) < 0)
    (hSn_empty : ∀ q ∈ P, q ∉ h.planeSet →
      inner ℝ h.normal (q - p₁) * inner ℝ u (q - p₁) ≤ 0) :
    ∃ hA hB : Plane3,
      hA.closedHalfspace ≠ hB.closedHalfspace ∧
      SignPreserving P h hA ∧ (∃ q ∈ P, q ∉ h.planeSet ∧ q ∈ hA.planeSet) ∧
      SignPreserving P h hB ∧ (∃ q ∈ P, q ∉ h.planeSet ∧ q ∈ hB.planeSet) := by
  classical
  have hp1_eq : inner ℝ h.normal p₁ = h.offset := Plane3.mem_planeSet.mp hp₁
  let a : Point3 → ℝ := fun q ↦ inner ℝ h.normal (q - p₁)
  let b : Point3 → ℝ := fun q ↦ inner ℝ u (q - p₁)
  have ha_eq : ∀ q, a q = inner ℝ h.normal q - h.offset := fun q ↦ by
    simp only [a, inner_sub_right, hp1_eq]
  rcases tilt_pos_hit P h p₁ hp₁ u hortho hfix hSp with ⟨t_pos, _, hspA, hhitA⟩
  let hA : Plane3 := ⟨h.normal + t_pos • u, inner ℝ (h.normal + t_pos • u) p₁,
    add_smul_ortho_ne_zero h.normal_ne_zero hortho t_pos⟩
  by_cases hbz : ∃ q ∈ P, q ∉ h.planeSet ∧ b q = 0
  · rcases hbz with ⟨qz, hqzP, hqz_off, hbz0⟩
    let hB : Plane3 := ⟨-u, inner ℝ (-u) p₁, neg_ne_zero.mpr hu⟩
    refine ⟨hA, hB, ?_, hspA, hhitA, ?_, qz, hqzP, hqz_off, ?_⟩
    · apply closedHalfspace_ne_of_cross3_ne_zero
      intro hcr
      rw [cross3_eq_zero_iff] at hcr
      rcases hcr with h0 | ⟨c, hc⟩
      · exact hA.normal_ne_zero h0
      · have h1 := congr_arg (inner ℝ h.normal) hc
        simp only [hA, hB, inner_neg_right, hortho, neg_zero, real_inner_smul_right,
          inner_add_right, mul_zero, add_zero, real_inner_self_eq_norm_sq] at h1
        have hn2 : 0 < ‖h.normal‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h.normal_ne_zero)
        have hc0 : c = 0 := by nlinarith
        rw [hc0, zero_smul] at hc
        exact neg_ne_zero.mpr hu hc
    · intro q hqP
      have haq := ha_eq q
      have hv : inner ℝ hB.normal q - hB.offset = -b q := by
        simp only [hB, b, inner_sub_right, inner_neg_left]; ring
      by_cases hon : q ∈ h.planeSet
      · have := hfix q hqP hon
        constructor <;> intro _ <;> linarith
      · have ha_ne : a q ≠ 0 := by
          rw [haq]; exact sub_ne_zero.mpr (by rwa [Plane3.mem_planeSet] at hon)
        have hab_le := hSn_empty q hqP hon
        constructor
        · intro hge
          have hapos : 0 < a q := lt_of_le_of_ne (by linarith) ha_ne.symm
          have : b q ≤ 0 := by nlinarith
          linarith
        · intro hle
          have haneg : a q < 0 := lt_of_le_of_ne (by linarith) ha_ne
          have : 0 ≤ b q := by nlinarith
          linarith
    · rw [Plane3.mem_planeSet]
      simp only [hB, inner_neg_left]
      have : inner ℝ u qz - inner ℝ u p₁ = 0 := by simpa [b, inner_sub_right] using hbz0
      linarith
  · push Not at hbz
    let S := P.filter (fun q ↦ q ∉ h.planeSet ∧ a q * b q < 0)
    have hS_ne : S.Nonempty := by
      rcases hSp with ⟨q, hqP, hqoff, hqab⟩
      exact ⟨q, Finset.mem_filter.mpr ⟨hqP, hqoff, hqab⟩⟩
    let t_max : ℝ := S.sup' hS_ne (fun q ↦ -a q / b q)
    rcases Finset.exists_mem_eq_sup' hS_ne (fun q ↦ -a q / b q) with ⟨q₁, hq₁S, hq₁_eq⟩
    have hq₁_flt := Finset.mem_filter.mp hq₁S
    have hbq₁_ne : b q₁ ≠ 0 := hbz q₁ hq₁_flt.1 hq₁_flt.2.1
    let hM : Plane3 := ⟨h.normal + t_max • u, inner ℝ (h.normal + t_max • u) p₁,
      add_smul_ortho_ne_zero h.normal_ne_zero hortho t_max⟩
    let hB : Plane3 := hM.neg
    have hvalM : ∀ q, inner ℝ hM.normal q - hM.offset = a q + t_max * b q := fun q ↦ by
      simp only [hM, a, b, inner_sub_right, inner_add_left, real_inner_smul_left]; ring
    refine ⟨hA, hB, ?_, hspA, hhitA, ?_, q₁, hq₁_flt.1, hq₁_flt.2.1, ?_⟩
    · by_cases hteq : t_pos = t_max
      · have : hA = hM := by ext <;> simp [hA, hM, hteq]
        rw [this]; exact closedHalfspace_ne_neg hM
      · apply closedHalfspace_ne_of_cross3_ne_zero
        have hcr := cross3_add_smul_ortho_ne_zero h.normal_ne_zero hu hortho hteq
        intro h0
        apply hcr
        have : cross3 hA.normal hB.normal = -cross3 hA.normal hM.normal := by
          apply point3_ext <;> simp [hA, hB, hM] <;> ring
        rw [this, neg_eq_zero] at h0
        exact h0
    · intro q hqP
      have haq := ha_eq q
      have hv : inner ℝ hB.normal q - hB.offset = -(a q + t_max * b q) := by
        have := hvalM q
        simp only [hB, Plane3.neg_normal, Plane3.neg_offset, inner_neg_left]; linarith
      by_cases hon : q ∈ h.planeSet
      · have ha0 : a q = 0 := by rw [haq]; exact sub_eq_zero.mpr (Plane3.mem_planeSet.mp hon)
        have hb0 : b q = 0 := hfix q hqP hon
        rw [ha0, hb0, mul_zero, add_zero, neg_zero] at hv
        constructor <;> intro _ <;> linarith
      · have ha_ne : a q ≠ 0 := by
          rw [haq]; exact sub_ne_zero.mpr (by rwa [Plane3.mem_planeSet] at hon)
        have hb_ne : b q ≠ 0 := hbz q hqP hon
        have hab_lt : a q * b q < 0 :=
          lt_of_le_of_ne (hSn_empty q hqP hon) (mul_ne_zero ha_ne hb_ne)
        have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqP, hon, hab_lt⟩
        have htle : -a q / b q ≤ t_max := Finset.le_sup' (fun p ↦ -a p / b p) hqS
        constructor
        · intro hge
          have hapos : 0 < a q := lt_of_le_of_ne (by linarith) ha_ne.symm
          have hbneg : b q < 0 := by nlinarith
          have hmul : t_max * b q ≤ (-a q / b q) * b q :=
            mul_le_mul_of_nonpos_right htle hbneg.le
          rw [div_mul_cancel₀ _ hbneg.ne] at hmul
          linarith
        · intro hle
          have haneg : a q < 0 := lt_of_le_of_ne (by linarith) ha_ne
          have hbpos : 0 < b q := by nlinarith
          have hmul : (-a q / b q) * b q ≤ t_max * b q :=
            mul_le_mul_of_nonneg_right htle hbpos.le
          rw [div_mul_cancel₀ _ hbpos.ne'] at hmul
          linarith
    · rw [Plane3.neg_planeSet, Plane3.mem_planeSet]
      have hv := hvalM q₁
      have hteq : t_max = -a q₁ / b q₁ := hq₁_eq
      rw [hteq, div_mul_cancel₀ _ hbq₁_ne] at hv
      linarith

/-- Core rational-tilt step: produces TWO sign-preserving planes `hA, hB` with distinct closed
halfspaces, each keeping all old on-plane points and hitting a new point of `P` off `h`. -/
private theorem tilt_two_distinct_hits (P : Finset Point3) (h : Plane3) (p₁ : Point3)
    (hp₁ : p₁ ∈ h.planeSet) (u : Point3) (hu : u ≠ 0) (hortho : inner ℝ h.normal u = 0)
    (hoff : ∃ q ∈ P, q ∉ h.planeSet)
    (hfix : ∀ q ∈ P, q ∈ h.planeSet → inner ℝ u (q - p₁) = 0) :
    ∃ hA hB : Plane3,
      hA.closedHalfspace ≠ hB.closedHalfspace ∧
      SignPreserving P h hA ∧ (∃ q ∈ P, q ∉ h.planeSet ∧ q ∈ hA.planeSet) ∧
      SignPreserving P h hB ∧ (∃ q ∈ P, q ∉ h.planeSet ∧ q ∈ hB.planeSet) := by
  classical
  let Sp := P.filter (fun q ↦ q ∉ h.planeSet ∧
    inner ℝ h.normal (q - p₁) * inner ℝ u (q - p₁) < 0)
  let Sn := P.filter (fun q ↦ q ∉ h.planeSet ∧
    inner ℝ h.normal (q - p₁) * inner ℝ (-u) (q - p₁) < 0)
  have hortho' : inner ℝ h.normal (-u) = 0 := by rw [inner_neg_right, hortho, neg_zero]
  have hfix' : ∀ q ∈ P, q ∈ h.planeSet → inner ℝ (-u) (q - p₁) = 0 := fun q hq hon ↦ by
    rw [inner_neg_left, hfix q hq hon, neg_zero]
  by_cases hSp : Sp.Nonempty
  · have hSp_ex : ∃ q ∈ P, q ∉ h.planeSet ∧
        inner ℝ h.normal (q - p₁) * inner ℝ u (q - p₁) < 0 := by
      rcases hSp with ⟨q, hq⟩
      have hqf := Finset.mem_filter.mp hq
      exact ⟨q, hqf.1, hqf.2.1, hqf.2.2⟩
    by_cases hSn : Sn.Nonempty
    · have hSn_ex : ∃ q ∈ P, q ∉ h.planeSet ∧
          inner ℝ h.normal (q - p₁) * inner ℝ (-u) (q - p₁) < 0 := by
        rcases hSn with ⟨q, hq⟩
        have hqf := Finset.mem_filter.mp hq
        exact ⟨q, hqf.1, hqf.2.1, hqf.2.2⟩
      rcases tilt_pos_hit P h p₁ hp₁ u hortho hfix hSp_ex with ⟨tp, htp, hspA, hhitA⟩
      rcases tilt_pos_hit P h p₁ hp₁ (-u) hortho' hfix' hSn_ex with ⟨tn, htn, hspB, hhitB⟩
      refine ⟨⟨h.normal + tp • u, _, _⟩, ⟨h.normal + tn • (-u), _, _⟩, ?_, hspA, hhitA, hspB, hhitB⟩
      apply closedHalfspace_ne_of_cross3_ne_zero
      change cross3 (h.normal + tp • u) (h.normal + tn • (-u)) ≠ 0
      have heq : h.normal + tn • (-u) = h.normal + (-tn) • u := by rw [smul_neg, neg_smul]
      rw [heq]
      exact cross3_add_smul_ortho_ne_zero h.normal_ne_zero hu hortho (by linarith)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSn
      apply tilt_two_of_one_sided P h p₁ hp₁ u hu hortho hfix hSp_ex
      intro q hqP hqoff
      by_contra hgt
      push Not at hgt
      have hmem : q ∈ Sn := Finset.mem_filter.mpr ⟨hqP, hqoff, by rw [inner_neg_left]; linarith⟩
      rw [hSn] at hmem
      exact Finset.notMem_empty q hmem
  · rw [Finset.not_nonempty_iff_eq_empty] at hSp
    by_cases hSn : Sn.Nonempty
    · have hSn_ex : ∃ q ∈ P, q ∉ h.planeSet ∧
          inner ℝ h.normal (q - p₁) * inner ℝ (-u) (q - p₁) < 0 := by
        rcases hSn with ⟨q, hq⟩
        have hqf := Finset.mem_filter.mp hq
        exact ⟨q, hqf.1, hqf.2.1, hqf.2.2⟩
      apply tilt_two_of_one_sided P h p₁ hp₁ (-u) (neg_ne_zero.mpr hu) hortho' hfix' hSn_ex
      intro q hqP hqoff
      by_contra hgt
      push Not at hgt
      have hmem : q ∈ Sp := Finset.mem_filter.mpr
        ⟨hqP, hqoff, by rw [inner_neg_left] at hgt; linarith⟩
      rw [hSp] at hmem
      exact Finset.notMem_empty q hmem
    · rw [Finset.not_nonempty_iff_eq_empty] at hSn
      rcases hoff with ⟨qz, hqzP, hqz_off⟩
      have hp1_eq : inner ℝ h.normal p₁ = h.offset := Plane3.mem_planeSet.mp hp₁
      have hbz_all : ∀ q ∈ P, inner ℝ u (q - p₁) = 0 := by
        intro q hqP
        by_cases hon : q ∈ h.planeSet
        · exact hfix q hqP hon
        · have ha_ne : inner ℝ h.normal (q - p₁) ≠ 0 := by
            rw [inner_sub_right, hp1_eq]
            exact sub_ne_zero.mpr (by rwa [Plane3.mem_planeSet] at hon)
          have h1 : ¬ (inner ℝ h.normal (q - p₁) * inner ℝ u (q - p₁) < 0) := by
            intro hlt; have : q ∈ Sp := Finset.mem_filter.mpr ⟨hqP, hon, hlt⟩
            rw [hSp] at this; exact Finset.notMem_empty q this
          have h2 : ¬ (inner ℝ h.normal (q - p₁) * inner ℝ (-u) (q - p₁) < 0) := by
            intro hlt; have : q ∈ Sn := Finset.mem_filter.mpr ⟨hqP, hon, hlt⟩
            rw [hSn] at this; exact Finset.notMem_empty q this
          rw [inner_neg_left] at h2
          have hmul0 : inner ℝ h.normal (q - p₁) * inner ℝ u (q - p₁) = 0 := by linarith
          exact (mul_eq_zero.mp hmul0).resolve_left ha_ne
      let hA : Plane3 := ⟨u, inner ℝ u p₁, hu⟩
      let hB : Plane3 := hA.neg
      have hval_all : ∀ q ∈ P, inner ℝ u q = inner ℝ u p₁ := fun q hqP ↦ by
        have := hbz_all q hqP
        rw [inner_sub_right] at this
        linarith
      refine ⟨hA, hB, closedHalfspace_ne_neg hA,
        fun q hqP ↦ ⟨fun _ ↦ (hval_all q hqP).ge, fun _ ↦ (hval_all q hqP).le⟩,
        ⟨qz, hqzP, hqz_off, Plane3.mem_planeSet.mpr (hval_all qz hqzP)⟩,
        fun q hqP ↦ ⟨fun _ ↦ by simp [hB, hA, inner_neg_left, hval_all q hqP],
          fun _ ↦ by simp [hB, hA, inner_neg_left, hval_all q hqP]⟩,
        ⟨qz, hqzP, hqz_off, by
          rw [Plane3.neg_planeSet, Plane3.mem_planeSet]; exact hval_all qz hqzP⟩⟩

/-- Step 1 of tightening: translate `h` without flipping signs until it hits a point of `P`. -/
private theorem tighten_plane_step1 (P : Finset Point3) (hP : P.Nonempty) (h : Plane3) :
    ∃ h₁ : Plane3, h₁.normal = h.normal ∧ SignPreserving P h h₁ ∧
      ∃ p₁ ∈ P, p₁ ∈ h₁.planeSet := by
  classical
  by_cases hex : ∃ p ∈ P, p ∈ h.planeSet
  · exact ⟨h, rfl, SignPreserving.refl P h, hex⟩
  · push Not at hex
    let P_gt := P.filter (fun p ↦ h.offset < inner ℝ h.normal p)
    by_cases hgt : P_gt.Nonempty
    · let d' := P_gt.inf' hgt (fun p ↦ inner ℝ h.normal p)
      rcases Finset.exists_mem_eq_inf' hgt (fun p ↦ inner ℝ h.normal p) with ⟨p₁, hp₁_gt, hp₁_eq⟩
      let h₁ : Plane3 := ⟨h.normal, d', h.normal_ne_zero⟩
      have hd_gt : h.offset < d' := by
        rw [show d' = inner ℝ h.normal p₁ from hp₁_eq]
        exact (Finset.mem_filter.mp hp₁_gt).2
      refine ⟨h₁, rfl, ?_, p₁, (Finset.mem_filter.mp hp₁_gt).1, Plane3.mem_planeSet.mpr hp₁_eq.symm⟩
      intro p hpP
      constructor
      · intro hge
        have hlt : h.offset < inner ℝ h.normal p :=
          lt_of_le_of_ne hge (Ne.symm (by simpa [Plane3.mem_planeSet] using hex p hpP))
        exact Finset.inf'_le (fun q ↦ inner ℝ h.normal q) (Finset.mem_filter.mpr ⟨hpP, hlt⟩)
      · intro hle; simp only [h₁]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hgt
      let d' := P.sup' hP (fun p ↦ inner ℝ h.normal p)
      rcases Finset.exists_mem_eq_sup' hP (fun p ↦ inner ℝ h.normal p) with ⟨p₁, hp₁P, hp₁_eq⟩
      let h₁ : Plane3 := ⟨h.normal, d', h.normal_ne_zero⟩
      have hall_lt : ∀ p ∈ P, inner ℝ h.normal p < h.offset := by
        intro p hpP
        have hnotgt : ¬ (h.offset < inner ℝ h.normal p) := by
          intro hlt
          have : p ∈ P_gt := Finset.mem_filter.mpr ⟨hpP, hlt⟩
          rw [hgt] at this
          exact Finset.notMem_empty p this
        exact lt_of_le_of_ne (not_lt.mp hnotgt) (by simpa [Plane3.mem_planeSet] using hex p hpP)
      refine ⟨h₁, rfl, ?_, p₁, hp₁P, Plane3.mem_planeSet.mpr hp₁_eq.symm⟩
      intro p hpP
      constructor
      · intro hge; exact absurd (hall_lt p hpP) (not_lt.mpr hge)
      · intro _; exact Finset.le_sup' (fun q ↦ inner ℝ h.normal q) hpP

private theorem cross3_normal_sub_ne_zero {h : Plane3} {p₁ p₂ : Point3} (hne : p₂ ≠ p₁)
    (hperp : inner ℝ h.normal (p₂ - p₁) = 0) :
    cross3 h.normal (p₂ - p₁) ≠ 0 := by
  intro hu0
  have hsq := inner_cross3_self h.normal (p₂ - p₁)
  rw [hu0, inner_zero_left, hperp, sq, mul_zero, sub_zero] at hsq
  have h1 : 0 < inner ℝ h.normal h.normal := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr h.normal_ne_zero)
  have h2 : 0 < inner ℝ (p₂ - p₁) (p₂ - p₁) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  nlinarith

/-- Full 3-point single-plane tightening: given `3 ≤ P.card` and any plane `h`, there exists a
sign-preserving plane `h'` intersecting at least 3 distinct points of `P`. -/
public theorem tighten_plane_three_points (P : Finset Point3) (hP : 3 ≤ P.card) (h : Plane3) :
    ∃ h' : Plane3, SignPreserving P h h' ∧ 3 ≤ onPlaneCount P h' := by
  classical
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  rcases tighten_plane_step1 P hPne h with ⟨h₁, _, hsp1, p₁, hp₁P, hp₁_on⟩
  -- Step 2: hit a 2nd distinct point `p₂`.
  have hstep2 : ∃ h₂ : Plane3, SignPreserving P h₁ h₂ ∧
      ∃ p₂ ∈ P, p₂ ≠ p₁ ∧ p₁ ∈ h₂.planeSet ∧ p₂ ∈ h₂.planeSet := by
    by_cases hex2 : ∃ p₂ ∈ P, p₂ ≠ p₁ ∧ p₂ ∈ h₁.planeSet
    · rcases hex2 with ⟨p₂, hp₂P, hne, hon⟩
      exact ⟨h₁, SignPreserving.refl P h₁, p₂, hp₂P, hne, hp₁_on, hon⟩
    · push Not at hex2
      have hoff : ∃ q ∈ P, q ∉ h₁.planeSet := by
        have hlt : ({p₁} : Finset Point3).card < P.card := by simp; omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨q, hqP, hqne⟩
        rw [Finset.mem_singleton] at hqne
        exact ⟨q, hqP, hex2 q hqP hqne⟩
      rcases exists_ortho_nonzero h₁.normal h₁.normal_ne_zero with ⟨u, hu, hortho⟩
      have hfix : ∀ q ∈ P, q ∈ h₁.planeSet → inner ℝ u (q - p₁) = 0 := by
        intro q hqP hon
        have : q = p₁ := by by_contra hne; exact hex2 q hqP hne hon
        simp [this]
      rcases tilt_two_distinct_hits P h₁ p₁ hp₁_on u hu hortho hoff hfix with
        ⟨hA, _, _, hspA, ⟨p₂, hp₂P, hp₂_off, hp₂_on⟩, _, _⟩
      exact ⟨hA, hspA, p₂, hp₂P, fun e ↦ hp₂_off (e ▸ hp₁_on),
        hspA.mem_planeSet hp₁P hp₁_on, hp₂_on⟩
  rcases hstep2 with ⟨h₂, hsp2, p₂, hp₂P, hne12, hp₁_on2, hp₂_on2⟩
  -- Step 3: hit a 3rd distinct point `p₃`.
  have hstep3 : ∃ h₃ : Plane3, SignPreserving P h₂ h₃ ∧
      ∃ p₃ ∈ P, p₃ ≠ p₁ ∧ p₃ ≠ p₂ ∧
        p₁ ∈ h₃.planeSet ∧ p₂ ∈ h₃.planeSet ∧ p₃ ∈ h₃.planeSet := by
    by_cases hex3 : ∃ p₃ ∈ P, p₃ ≠ p₁ ∧ p₃ ≠ p₂ ∧ p₃ ∈ h₂.planeSet
    · rcases hex3 with ⟨p₃, hp₃P, h1, h2, hon⟩
      exact ⟨h₂, SignPreserving.refl P h₂, p₃, hp₃P, h1, h2, hp₁_on2, hp₂_on2, hon⟩
    · push Not at hex3
      have hoff : ∃ q ∈ P, q ∉ h₂.planeSet := by
        have hpair : ({p₁, p₂} : Finset Point3).card ≤ 2 := Finset.card_le_two
        have hlt : ({p₁, p₂} : Finset Point3).card < P.card := by omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨q, hqP, hqne⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqne
        exact ⟨q, hqP, hex3 q hqP hqne.1 hqne.2⟩
      let u : Point3 := cross3 h₂.normal (p₂ - p₁)
      have hperp12 : inner ℝ h₂.normal (p₂ - p₁) = 0 := by
        rw [inner_sub_right]
        have h1 : inner ℝ h₂.normal p₁ = h₂.offset := Plane3.mem_planeSet.mp hp₁_on2
        have h2 : inner ℝ h₂.normal p₂ = h₂.offset := Plane3.mem_planeSet.mp hp₂_on2
        linarith
      have hu_ne : u ≠ 0 := cross3_normal_sub_ne_zero hne12 hperp12
      have hortho : inner ℝ h₂.normal u = 0 := by
        rw [real_inner_comm]; exact inner_cross3_left h₂.normal (p₂ - p₁)
      have hfix : ∀ q ∈ P, q ∈ h₂.planeSet → inner ℝ u (q - p₁) = 0 := by
        intro q hqP hon
        by_cases hq1 : q = p₁
        · simp [hq1]
        · have hq2 : q = p₂ := by by_contra hne2; exact hex3 q hqP hq1 hne2 hon
          rw [hq2]; exact inner_cross3_right h₂.normal (p₂ - p₁)
      rcases tilt_two_distinct_hits P h₂ p₁ hp₁_on2 u hu_ne hortho hoff hfix with
        ⟨hA, _, _, hspA, ⟨p₃, hp₃P, hp₃_off, hp₃_on⟩, _, _⟩
      exact ⟨hA, hspA, p₃, hp₃P, fun e ↦ hp₃_off (e ▸ hp₁_on2), fun e ↦ hp₃_off (e ▸ hp₂_on2),
        hspA.mem_planeSet hp₁P hp₁_on2, hspA.mem_planeSet hp₂P hp₂_on2, hp₃_on⟩
  rcases hstep3 with ⟨h₃, hsp3, p₃, hp₃P, hne13, hne23, hp₁_on3, hp₂_on3, hp₃_on3⟩
  exact ⟨h₃, (hsp1.trans hsp2).trans hsp3,
    three_le_onPlaneCount hp₁P hp₂P hp₃P hne12.symm hne13.symm hne23.symm hp₁_on3 hp₂_on3 hp₃_on3⟩

/-- Step 1 of diwedge-safe plane tightening: hit a point of `R ∪ B` while keeping
`h₁.closedHalfspace ≠ hforbid.closedHalfspace` and not increasing diwedge outliers. -/
private theorem tighten_plane_step1_avoid (R B : Finset Point3) (hPne : (R ∪ B).Nonempty)
    (h hforbid : Plane3) (hne : h.closedHalfspace ≠ hforbid.closedHalfspace) :
    ∃ (h₁ : Plane3) (hne1 : h₁.closedHalfspace ≠ hforbid.closedHalfspace),
      redOutliers R (DiwedgeClassifier.mk h₁ hforbid hne1).region ≤
        redOutliers R (DiwedgeClassifier.mk h hforbid hne).region ∧
      blueOutliers B (DiwedgeClassifier.mk h₁ hforbid hne1).region ≤
        blueOutliers B (DiwedgeClassifier.mk h hforbid hne).region ∧
      ∃ p₁ ∈ R ∪ B, p₁ ∈ h₁.planeSet := by
  classical
  let P := R ∪ B
  rcases tighten_plane_step1 P hPne h with ⟨h₁, hnorm1, hsp1, p₁, hp₁P, hp₁_on⟩
  by_cases hne1 : h₁.closedHalfspace ≠ hforbid.closedHalfspace
  · have hout := hsp1.diwedge_left_outliers_le hne hne1
    exact ⟨h₁, hne1, hout.1, hout.2, p₁, hp₁P, hp₁_on⟩
  · push Not at hne1
    have hd_ne : h.offset ≠ h₁.offset := by
      intro hdeq
      exact hne (by rw [Plane3.ext hnorm1.symm hdeq, hne1])
    have hortho_ne : ∀ {u : Point3} (hu : u ≠ 0) (hortho : inner ℝ h.normal u = 0) (d : ℝ),
        (Plane3.mk u d hu).closedHalfspace ≠ hforbid.closedHalfspace := by
      intro u hu hortho d
      rw [← hne1]
      apply closedHalfspace_ne_of_cross3_ne_zero
      intro hcr
      dsimp only at hcr
      rw [hnorm1] at hcr
      have hsq := inner_cross3_self u h.normal
      have hortho' : inner ℝ u h.normal = 0 := by rw [real_inner_comm]; exact hortho
      rw [hortho', sq, mul_zero, sub_zero, hcr, inner_zero_left] at hsq
      have h1 : 0 < inner ℝ u u := by
        rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
      have h2 : 0 < inner ℝ h.normal h.normal := by
        rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr h.normal_ne_zero)
      nlinarith
    rcases lt_or_gt_of_ne hd_ne with hlt | hgt
    · by_cases hex_lt : ∃ p ∈ P, inner ℝ h.normal p < h.offset
      · let P_lt := P.filter (fun p ↦ inner ℝ h.normal p < h.offset)
        have hPlt_ne : P_lt.Nonempty := by
          rcases hex_lt with ⟨p, hpP, hplt⟩; exact ⟨p, Finset.mem_filter.mpr ⟨hpP, hplt⟩⟩
        let d2 := P_lt.sup' hPlt_ne (fun p ↦ inner ℝ h.normal p)
        rcases Finset.exists_mem_eq_sup' hPlt_ne (fun p ↦ inner ℝ h.normal p) with ⟨q, hqlt, hqeq⟩
        have hd2_lt : d2 < h.offset := by
          rw [show d2 = inner ℝ h.normal q from hqeq]; exact (Finset.mem_filter.mp hqlt).2
        let h₂ : Plane3 := ⟨h.normal, d2, h.normal_ne_zero⟩
        have hsp2 : SignPreserving P h h₂ := by
          intro p hpP
          constructor
          · intro hge; simp only [h₂]; linarith
          · intro hle
            by_cases hp_eq : inner ℝ h.normal p = h.offset
            · exfalso; have := (hsp1 p hpP).1 hp_eq.ge; rw [hnorm1] at this; linarith
            · have hltp : inner ℝ h.normal p < h.offset := lt_of_le_of_ne hle hp_eq
              exact Finset.le_sup' (fun x ↦ inner ℝ h.normal x)
                (Finset.mem_filter.mpr ⟨hpP, hltp⟩)
        have hne2 : h₂.closedHalfspace ≠ hforbid.closedHalfspace := by
          rw [← hne1]
          intro heq
          have hpos : 0 < inner ℝ h.normal h.normal := by
            rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr h.normal_ne_zero)
          let mid : Point3 := (d2 / inner ℝ h.normal h.normal) • h.normal
          have hmid : inner ℝ h.normal mid = d2 := by
            simp only [mid, real_inner_smul_right]; exact div_mul_cancel₀ _ hpos.ne'
          have hm1 : mid ∈ h₁.closedHalfspace := by
            rw [← heq, Plane3.mem_closedHalfspace]; simp [h₂, hmid]
          rw [Plane3.mem_closedHalfspace, hnorm1, hmid] at hm1
          linarith
        have hout := hsp2.diwedge_left_outliers_le hne hne2
        exact ⟨h₂, hne2, hout.1, hout.2, q, (Finset.mem_filter.mp hqlt).1,
          Plane3.mem_planeSet.mpr hqeq.symm⟩
      · push Not at hex_lt
        rcases exists_ortho_nonzero h.normal h.normal_ne_zero with ⟨u, hu, hortho⟩
        let d_u := P.inf' hPne (fun p ↦ inner ℝ u p)
        rcases Finset.exists_mem_eq_inf' hPne (fun p ↦ inner ℝ u p) with ⟨q, hqP, hqeq⟩
        let h₂ : Plane3 := ⟨u, d_u, hu⟩
        have hne2 : h₂.closedHalfspace ≠ hforbid.closedHalfspace := hortho_ne hu hortho d_u
        refine ⟨h₂, hne2, ?_, ?_, q, hqP, Plane3.mem_planeSet.mpr hqeq.symm⟩
        · apply redOutliers_le_of_subset
          intro r hr hr'
          have hrP : r ∈ P := Finset.mem_union_left B hr
          rw [DiwedgeClassifier.mem_interior_region] at hr' ⊢
          rcases hr' with ⟨_, hr2⟩ | ⟨hr1, _⟩
          · have hge1 := (hsp1 r hrP).1 (hex_lt r hrP)
            rw [hnorm1] at hge1
            exact Or.inl ⟨by linarith, hr2⟩
          · have hge2 : d_u ≤ inner ℝ u r := Finset.inf'_le (fun x ↦ inner ℝ u x) hrP
            simp only [h₂] at hr1; linarith
        · apply blueOutliers_le_of_subset
          intro b hb _
          have hbP : b ∈ P := Finset.mem_union_right R hb
          rw [DiwedgeClassifier.mem_region]
          have hbf : b ∈ hforbid.closedHalfspace := by
            rw [← hne1, Plane3.mem_closedHalfspace]
            exact (hsp1 b hbP).1 (hex_lt b hbP)
          exact Or.inl ⟨Finset.inf'_le (fun x ↦ inner ℝ u x) hbP,
            Plane3.mem_closedHalfspace.mp hbf⟩
    · by_cases hex_gt : ∃ p ∈ P, h.offset < inner ℝ h.normal p
      · let P_gt := P.filter (fun p ↦ h.offset < inner ℝ h.normal p)
        have hPgt_ne : P_gt.Nonempty := by
          rcases hex_gt with ⟨p, hpP, hpgt⟩; exact ⟨p, Finset.mem_filter.mpr ⟨hpP, hpgt⟩⟩
        let d2 := P_gt.inf' hPgt_ne (fun p ↦ inner ℝ h.normal p)
        rcases Finset.exists_mem_eq_inf' hPgt_ne (fun p ↦ inner ℝ h.normal p) with ⟨q, hqgt, hqeq⟩
        have hd2_gt : h.offset < d2 := by
          rw [show d2 = inner ℝ h.normal q from hqeq]; exact (Finset.mem_filter.mp hqgt).2
        let h₂ : Plane3 := ⟨h.normal, d2, h.normal_ne_zero⟩
        have hsp2 : SignPreserving P h h₂ := by
          intro p hpP
          constructor
          · intro hge
            by_cases hp_eq : inner ℝ h.normal p = h.offset
            · exfalso; have := (hsp1 p hpP).2 hp_eq.le; rw [hnorm1] at this; linarith
            · have hgtp : h.offset < inner ℝ h.normal p := lt_of_le_of_ne hge (Ne.symm hp_eq)
              exact Finset.inf'_le (fun x ↦ inner ℝ h.normal x)
                (Finset.mem_filter.mpr ⟨hpP, hgtp⟩)
          · intro hle; simp only [h₂]; linarith
        have hne2 : h₂.closedHalfspace ≠ hforbid.closedHalfspace := by
          rw [← hne1]
          intro heq
          have hpos : 0 < inner ℝ h.normal h.normal := by
            rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr h.normal_ne_zero)
          let mid : Point3 := (h₁.offset / inner ℝ h.normal h.normal) • h.normal
          have hmid : inner ℝ h.normal mid = h₁.offset := by
            simp only [mid, real_inner_smul_right]; exact div_mul_cancel₀ _ hpos.ne'
          have hm2 : mid ∈ h₂.closedHalfspace := by
            rw [heq, Plane3.mem_closedHalfspace, hnorm1, hmid]
          rw [Plane3.mem_closedHalfspace] at hm2
          simp only [h₂, hmid] at hm2
          linarith
        have hout := hsp2.diwedge_left_outliers_le hne hne2
        exact ⟨h₂, hne2, hout.1, hout.2, q, (Finset.mem_filter.mp hqgt).1,
          Plane3.mem_planeSet.mpr hqeq.symm⟩
      · push Not at hex_gt
        rcases exists_ortho_nonzero h.normal h.normal_ne_zero with ⟨u, hu, hortho⟩
        let d_u := P.sup' hPne (fun p ↦ inner ℝ u p)
        rcases Finset.exists_mem_eq_sup' hPne (fun p ↦ inner ℝ u p) with ⟨q, hqP, hqeq⟩
        let h₂ : Plane3 := ⟨u, d_u, hu⟩
        have hne2 : h₂.closedHalfspace ≠ hforbid.closedHalfspace := hortho_ne hu hortho d_u
        have hneg_eq : h₁.neg.closedHalfspace = hforbid.neg.closedHalfspace := by
          have hopen_eq : h₁.openHalfspace = hforbid.openHalfspace := by
            rw [← Plane3.interior_closedHalfspace, ← Plane3.interior_closedHalfspace, hne1]
          ext x
          rw [Plane3.mem_neg_closedHalfspace, Plane3.mem_neg_closedHalfspace]
          have hx : x ∈ h₁.openHalfspace ↔ x ∈ hforbid.openHalfspace := by rw [hopen_eq]
          rw [Plane3.mem_openHalfspace, Plane3.mem_openHalfspace] at hx
          constructor <;> intro hle <;> by_contra hlt <;> push Not at hlt
          · exact not_lt.mpr hle (hx.mpr hlt)
          · exact not_lt.mpr hle (hx.mp hlt)
        refine ⟨h₂, hne2, ?_, ?_, q, hqP, Plane3.mem_planeSet.mpr hqeq.symm⟩
        · apply redOutliers_le_of_subset
          intro r hr hr'
          have hrP : r ∈ P := Finset.mem_union_left B hr
          rw [DiwedgeClassifier.mem_interior_region] at hr' ⊢
          rcases hr' with ⟨hr1, _⟩ | ⟨_, hr2⟩
          · have hle2 : inner ℝ u r ≤ d_u := Finset.le_sup' (fun x ↦ inner ℝ u x) hrP
            simp only [h₂] at hr1; linarith
          · have hle1 := (hsp1 r hrP).2 (hex_gt r hrP)
            rw [hnorm1] at hle1
            exact Or.inr ⟨by linarith, hr2⟩
        · apply blueOutliers_le_of_subset
          intro b hb _
          have hbP : b ∈ P := Finset.mem_union_right R hb
          rw [DiwedgeClassifier.mem_region]
          have hbf : b ∈ hforbid.neg.closedHalfspace := by
            rw [← hneg_eq, Plane3.mem_neg_closedHalfspace]
            exact (hsp1 b hbP).2 (hex_gt b hbP)
          exact Or.inr ⟨Finset.le_sup' (fun x ↦ inner ℝ u x) hbP,
            Plane3.mem_neg_closedHalfspace.mp hbf⟩

/-- Diwedge-safe 3-point single-plane tightening: produces `h'` with
`h'.closedHalfspace ≠ hforbid.closedHalfspace`, `3 ≤ onPlaneCount (R ∪ B) h'`, and no increase in
diwedge outliers. -/
public theorem tighten_plane_three_points_avoid (R B : Finset Point3) (hP : 3 ≤ (R ∪ B).card)
    (h hforbid : Plane3) (hne : h.closedHalfspace ≠ hforbid.closedHalfspace) :
    ∃ (h' : Plane3) (hne' : h'.closedHalfspace ≠ hforbid.closedHalfspace),
      redOutliers R (DiwedgeClassifier.mk h' hforbid hne').region ≤
        redOutliers R (DiwedgeClassifier.mk h hforbid hne).region ∧
      blueOutliers B (DiwedgeClassifier.mk h' hforbid hne').region ≤
        blueOutliers B (DiwedgeClassifier.mk h hforbid hne).region ∧
      3 ≤ onPlaneCount (R ∪ B) h' := by
  classical
  let P := R ∪ B
  have hP3 : 3 ≤ P.card := hP
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  rcases tighten_plane_step1_avoid R B hPne h hforbid hne with
    ⟨h₁, hne1, hR1, hB1, p₁, hp₁P, hp₁_on⟩
  -- Step 2: pick whichever of the two distinct tilt hits avoids `hforbid`.
  have hstep2 : ∃ (h₂ : Plane3) (hne2 : h₂.closedHalfspace ≠ hforbid.closedHalfspace),
      SignPreserving P h₁ h₂ ∧
      ∃ p₂ ∈ P, p₂ ≠ p₁ ∧ p₁ ∈ h₂.planeSet ∧ p₂ ∈ h₂.planeSet := by
    by_cases hex2 : ∃ p₂ ∈ P, p₂ ≠ p₁ ∧ p₂ ∈ h₁.planeSet
    · rcases hex2 with ⟨p₂, hp₂P, hne12, hon⟩
      exact ⟨h₁, hne1, SignPreserving.refl P h₁, p₂, hp₂P, hne12, hp₁_on, hon⟩
    · push Not at hex2
      have hoff : ∃ q ∈ P, q ∉ h₁.planeSet := by
        have hlt : ({p₁} : Finset Point3).card < P.card := by simp; omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨q, hqP, hqne⟩
        rw [Finset.mem_singleton] at hqne
        exact ⟨q, hqP, hex2 q hqP hqne⟩
      rcases exists_ortho_nonzero h₁.normal h₁.normal_ne_zero with ⟨u, hu, hortho⟩
      have hfix : ∀ q ∈ P, q ∈ h₁.planeSet → inner ℝ u (q - p₁) = 0 := by
        intro q hqP hon
        have : q = p₁ := by by_contra hqne; exact hex2 q hqP hqne hon
        simp [this]
      rcases tilt_two_distinct_hits P h₁ p₁ hp₁_on u hu hortho hoff hfix with
        ⟨hA, hB, hAB, hspA, ⟨qA, hqAP, hqAoff, hqAon⟩, hspB, ⟨qB, hqBP, hqBoff, hqBon⟩⟩
      by_cases hA_ok : hA.closedHalfspace ≠ hforbid.closedHalfspace
      · exact ⟨hA, hA_ok, hspA, qA, hqAP, fun e ↦ hqAoff (e ▸ hp₁_on),
          hspA.mem_planeSet hp₁P hp₁_on, hqAon⟩
      · push Not at hA_ok
        have hB_ok : hB.closedHalfspace ≠ hforbid.closedHalfspace :=
          fun e ↦ hAB (hA_ok.trans e.symm)
        exact ⟨hB, hB_ok, hspB, qB, hqBP, fun e ↦ hqBoff (e ▸ hp₁_on),
          hspB.mem_planeSet hp₁P hp₁_on, hqBon⟩
  rcases hstep2 with ⟨h₂, hne2, hsp2, p₂, hp₂P, hne12, hp₁_on2, hp₂_on2⟩
  -- Step 3: pick whichever of the two distinct tilt hits avoids `hforbid`.
  have hstep3 : ∃ (h₃ : Plane3) (hne3 : h₃.closedHalfspace ≠ hforbid.closedHalfspace),
      SignPreserving P h₂ h₃ ∧
      ∃ p₃ ∈ P, p₃ ≠ p₁ ∧ p₃ ≠ p₂ ∧
        p₁ ∈ h₃.planeSet ∧ p₂ ∈ h₃.planeSet ∧ p₃ ∈ h₃.planeSet := by
    by_cases hex3 : ∃ p₃ ∈ P, p₃ ≠ p₁ ∧ p₃ ≠ p₂ ∧ p₃ ∈ h₂.planeSet
    · rcases hex3 with ⟨p₃, hp₃P, h1, h2, hon⟩
      exact ⟨h₂, hne2, SignPreserving.refl P h₂, p₃, hp₃P, h1, h2, hp₁_on2, hp₂_on2, hon⟩
    · push Not at hex3
      have hoff : ∃ q ∈ P, q ∉ h₂.planeSet := by
        have hpair : ({p₁, p₂} : Finset Point3).card ≤ 2 := Finset.card_le_two
        have hlt : ({p₁, p₂} : Finset Point3).card < P.card := by omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨q, hqP, hqne⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqne
        exact ⟨q, hqP, hex3 q hqP hqne.1 hqne.2⟩
      let u : Point3 := cross3 h₂.normal (p₂ - p₁)
      have hperp12 : inner ℝ h₂.normal (p₂ - p₁) = 0 := by
        rw [inner_sub_right]
        have h1 : inner ℝ h₂.normal p₁ = h₂.offset := Plane3.mem_planeSet.mp hp₁_on2
        have h2 : inner ℝ h₂.normal p₂ = h₂.offset := Plane3.mem_planeSet.mp hp₂_on2
        linarith
      have hu_ne : u ≠ 0 := cross3_normal_sub_ne_zero hne12 hperp12
      have hortho : inner ℝ h₂.normal u = 0 := by
        rw [real_inner_comm]; exact inner_cross3_left h₂.normal (p₂ - p₁)
      have hfix : ∀ q ∈ P, q ∈ h₂.planeSet → inner ℝ u (q - p₁) = 0 := by
        intro q hqP hon
        by_cases hq1 : q = p₁
        · simp [hq1]
        · have hq2 : q = p₂ := by by_contra hq2; exact hex3 q hqP hq1 hq2 hon
          rw [hq2]; exact inner_cross3_right h₂.normal (p₂ - p₁)
      rcases tilt_two_distinct_hits P h₂ p₁ hp₁_on2 u hu_ne hortho hoff hfix with
        ⟨hA, hB, hAB, hspA, ⟨qA, hqAP, hqAoff, hqAon⟩, hspB, ⟨qB, hqBP, hqBoff, hqBon⟩⟩
      by_cases hA_ok : hA.closedHalfspace ≠ hforbid.closedHalfspace
      · exact ⟨hA, hA_ok, hspA, qA, hqAP, fun e ↦ hqAoff (e ▸ hp₁_on2),
          fun e ↦ hqAoff (e ▸ hp₂_on2), hspA.mem_planeSet hp₁P hp₁_on2,
          hspA.mem_planeSet hp₂P hp₂_on2, hqAon⟩
      · push Not at hA_ok
        have hB_ok : hB.closedHalfspace ≠ hforbid.closedHalfspace :=
          fun e ↦ hAB (hA_ok.trans e.symm)
        exact ⟨hB, hB_ok, hspB, qB, hqBP, fun e ↦ hqBoff (e ▸ hp₁_on2),
          fun e ↦ hqBoff (e ▸ hp₂_on2), hspB.mem_planeSet hp₁P hp₁_on2,
          hspB.mem_planeSet hp₂P hp₂_on2, hqBon⟩
  rcases hstep3 with ⟨h₃, hne3, hsp3, p₃, hp₃P, hne13, hne23, hp₁_on3, hp₂_on3, hp₃_on3⟩
  have hout23 := (hsp2.trans hsp3).diwedge_left_outliers_le hne1 hne3
  exact ⟨h₃, hne3, hout23.1.trans hR1, hout23.2.trans hB1,
    three_le_onPlaneCount hp₁P hp₂P hp₃P hne12.symm hne13.symm hne23.symm hp₁_on3 hp₂_on3 hp₃_on3⟩

/-- Vector triple product identity (BAC-CAB): `a × (b × c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c`. -/
public theorem cross3_cross3 (a b c : Point3) :
    cross3 a (cross3 b c) = (inner ℝ a c) • b - (inner ℝ a b) • c := by
  apply point3_ext <;>
    simp only [cross3_zero, cross3_one, cross3_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      inner_point3] <;> ring

/-- Canonical oriented plane through three non-collinear points `p₁, p₂, p₃`. -/
public noncomputable def planeOfThree (p₁ p₂ p₃ : Point3)
    (hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0) : Plane3 where
  normal := cross3 (p₂ - p₁) (p₃ - p₁)
  offset := inner ℝ (cross3 (p₂ - p₁) (p₃ - p₁)) p₁
  normal_ne_zero := hcr

/-- Any plane containing three non-collinear points `p₁, p₂, p₃` has the same closed halfspace as
either `planeOfThree p₁ p₂ p₃ hcr` or its negation. -/
public theorem closedHalfspace_eq_planeOfThree_or_neg {p₁ p₂ p₃ : Point3}
    (hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0) {h : Plane3}
    (hp₁ : p₁ ∈ h.planeSet) (hp₂ : p₂ ∈ h.planeSet) (hp₃ : p₃ ∈ h.planeSet) :
    h.closedHalfspace = (planeOfThree p₁ p₂ p₃ hcr).closedHalfspace ∨
    h.closedHalfspace = (planeOfThree p₁ p₂ p₃ hcr).neg.closedHalfspace := by
  have h1 : inner ℝ h.normal p₁ = h.offset := Plane3.mem_planeSet.mp hp₁
  have h2 : inner ℝ h.normal p₂ = h.offset := Plane3.mem_planeSet.mp hp₂
  have h3 : inner ℝ h.normal p₃ = h.offset := Plane3.mem_planeSet.mp hp₃
  have hperp2 : inner ℝ h.normal (p₂ - p₁) = 0 := by rw [inner_sub_right]; linarith
  have hperp3 : inner ℝ h.normal (p₃ - p₁) = 0 := by rw [inner_sub_right]; linarith
  have hcr0 : cross3 h.normal (cross3 (p₂ - p₁) (p₃ - p₁)) = 0 := by
    rw [cross3_cross3, hperp3, hperp2, zero_smul, zero_smul, sub_self]
  rw [cross3_eq_zero_iff] at hcr0
  rcases hcr0 with h0 | ⟨c, hc⟩
  · exact absurd h0 h.normal_ne_zero
  · have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hc; exact hcr hc
    have hnorm : h.normal = c⁻¹ • cross3 (p₂ - p₁) (p₃ - p₁) := by
      rw [hc, inv_smul_smul₀ hc_ne]
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · right
      have hcinv : 0 < -c⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hc_neg)
      ext x
      rw [Plane3.mem_closedHalfspace, Plane3.mem_closedHalfspace]
      simp only [planeOfThree, Plane3.neg_normal, Plane3.neg_offset, ← h1, hnorm,
        real_inner_smul_left, inner_neg_left]
      constructor
      · intro hle
        have := mul_le_mul_of_nonpos_left hle hc_neg.le
        have hmul1 : c * (c⁻¹ * inner ℝ (cross3 (p₂ - p₁) (p₃ - p₁)) p₁) =
            inner ℝ (cross3 (p₂ - p₁) (p₃ - p₁)) p₁ := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
        have hmul2 : c * (c⁻¹ * inner ℝ (cross3 (p₂ - p₁) (p₃ - p₁)) x) =
            inner ℝ (cross3 (p₂ - p₁) (p₃ - p₁)) x := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
        linarith
      · intro hle
        have := mul_le_mul_of_nonneg_left hle hcinv.le
        linarith
    · left
      have hcinv : 0 < c⁻¹ := inv_pos.mpr hc_pos
      ext x
      rw [Plane3.mem_closedHalfspace, Plane3.mem_closedHalfspace]
      simp only [planeOfThree, ← h1, hnorm, real_inner_smul_left]
      constructor
      · intro hle
        have := mul_le_mul_of_nonneg_left hle hc_pos.le
        have hmul1 : c * (c⁻¹ * inner ℝ (cross3 (p₂ - p₁) (p₃ - p₁)) p₁) =
            inner ℝ (cross3 (p₂ - p₁) (p₃ - p₁)) p₁ := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
        have hmul2 : c * (c⁻¹ * inner ℝ (cross3 (p₂ - p₁) (p₃ - p₁)) x) =
            inner ℝ (cross3 (p₂ - p₁) (p₃ - p₁)) x := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
        linarith
      · intro hle
        exact mul_le_mul_of_nonneg_left hle hcinv.le

/-- If `P` is not collinear, then for any distinct `p₁, p₂ ∈ P` there exists `q ∈ P` not collinear
with `p₁` and `p₂`. -/
private theorem exists_not_collinear_with_pair {P : Finset Point3}
    (hnc : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cross3 (b - a) (c - a) ≠ 0)
    {p₁ p₂ : Point3} (hne : p₁ ≠ p₂) :
    ∃ q ∈ P, cross3 (p₂ - p₁) (q - p₁) ≠ 0 := by
  by_contra hall
  push Not at hall
  rcases hnc with ⟨a, haP, b, hbP, c, hcP, hcr⟩
  have hd_ne : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hcol : ∀ q ∈ P, ∃ t : ℝ, q - p₁ = t • (p₂ - p₁) := by
    intro q hqP
    have h0 := hall q hqP
    rw [cross3_eq_zero_iff] at h0
    exact h0.resolve_left hd_ne
  rcases hcol a haP with ⟨ta, hta⟩
  rcases hcol b hbP with ⟨tb, htb⟩
  rcases hcol c hcP with ⟨tc, htc⟩
  have hba : b - a = (tb - ta) • (p₂ - p₁) := by
    have : b - a = (b - p₁) - (a - p₁) := by abel
    rw [this, htb, hta, sub_smul]
  have hca : c - a = (tc - ta) • (p₂ - p₁) := by
    have : c - a = (c - p₁) - (a - p₁) := by abel
    rw [this, htc, hta, sub_smul]
  apply hcr
  rw [hba, hca]
  apply point3_ext <;>
    simp only [cross3_zero, cross3_one, cross3_two, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] <;> ring

/-- From a plane `h₂` already hitting two distinct points `p₁, p₂ ∈ P` (with `P` non-collinear),
either `h₂` already hits a non-collinear third point of `P`, or two sign-preserving planes with
distinct closed halfspaces each hit `p₁, p₂` and a non-collinear third point of `P`. -/
private theorem tighten_pair_to_noncollinear {P : Finset Point3}
    (hnc : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cross3 (b - a) (c - a) ≠ 0)
    (h₂ : Plane3) {p₁ p₂ : Point3} (hp₁P : p₁ ∈ P) (hp₂P : p₂ ∈ P) (hne12 : p₁ ≠ p₂)
    (hp₁_on : p₁ ∈ h₂.planeSet) (hp₂_on : p₂ ∈ h₂.planeSet) :
    (∃ p₃ ∈ P, p₃ ∈ h₂.planeSet ∧ cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0) ∨
    (∃ hA hB : Plane3,
      hA.closedHalfspace ≠ hB.closedHalfspace ∧
      SignPreserving P h₂ hA ∧
      (∃ p₃ ∈ P, p₁ ∈ hA.planeSet ∧ p₂ ∈ hA.planeSet ∧ p₃ ∈ hA.planeSet ∧
        cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0) ∧
      SignPreserving P h₂ hB ∧
      (∃ p₃ ∈ P, p₁ ∈ hB.planeSet ∧ p₂ ∈ hB.planeSet ∧ p₃ ∈ hB.planeSet ∧
        cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0)) := by
  by_cases hex : ∃ p₃ ∈ P, p₃ ∈ h₂.planeSet ∧ cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0
  · exact Or.inl hex
  · right
    push Not at hex
    rcases exists_not_collinear_with_pair hnc hne12 with ⟨q₀, hq₀P, hq₀cr⟩
    have hoff : ∃ q ∈ P, q ∉ h₂.planeSet :=
      ⟨q₀, hq₀P, fun hon ↦ hq₀cr (hex q₀ hq₀P hon)⟩
    let u : Point3 := cross3 h₂.normal (p₂ - p₁)
    have hperp12 : inner ℝ h₂.normal (p₂ - p₁) = 0 := by
      rw [inner_sub_right]
      have h1 : inner ℝ h₂.normal p₁ = h₂.offset := Plane3.mem_planeSet.mp hp₁_on
      have h2 : inner ℝ h₂.normal p₂ = h₂.offset := Plane3.mem_planeSet.mp hp₂_on
      linarith
    have hu_ne : u ≠ 0 := cross3_normal_sub_ne_zero hne12.symm hperp12
    have hortho : inner ℝ h₂.normal u = 0 := by
      rw [real_inner_comm]; exact inner_cross3_left h₂.normal (p₂ - p₁)
    have hfix : ∀ q ∈ P, q ∈ h₂.planeSet → inner ℝ u (q - p₁) = 0 := by
      intro q hqP hon
      have hcr0 := hex q hqP hon
      rw [cross3_eq_zero_iff] at hcr0
      rcases hcr0 with h0 | ⟨t, ht⟩
      · exact absurd h0 (sub_ne_zero.mpr hne12.symm)
      · rw [ht, real_inner_smul_right, inner_cross3_right, mul_zero]
    have hoff_cr : ∀ {q : Point3}, q ∉ h₂.planeSet → cross3 (p₂ - p₁) (q - p₁) ≠ 0 := by
      intro q hqoff hcr0
      rw [cross3_eq_zero_iff] at hcr0
      rcases hcr0 with h0 | ⟨t, ht⟩
      · exact sub_ne_zero.mpr hne12.symm h0
      · apply hqoff
        rw [Plane3.mem_planeSet]
        have hq_eq : q = p₁ + t • (p₂ - p₁) := by rw [← ht]; abel
        rw [hq_eq, inner_add_right, real_inner_smul_right, hperp12, mul_zero, add_zero]
        exact Plane3.mem_planeSet.mp hp₁_on
    rcases tilt_two_distinct_hits P h₂ p₁ hp₁_on u hu_ne hortho hoff hfix with
      ⟨hA, hB, hAB, hspA, ⟨qA, hqAP, hqAoff, hqAon⟩, hspB, ⟨qB, hqBP, hqBoff, hqBon⟩⟩
    exact ⟨hA, hB, hAB, hspA,
      ⟨qA, hqAP, hspA.mem_planeSet hp₁P hp₁_on, hspA.mem_planeSet hp₂P hp₂_on, hqAon,
        hoff_cr hqAoff⟩,
      hspB,
      ⟨qB, hqBP, hspB.mem_planeSet hp₁P hp₁_on, hspB.mem_planeSet hp₂P hp₂_on, hqBon,
        hoff_cr hqBoff⟩⟩

private theorem card_ge_three_of_noncollinear {P : Finset Point3}
    (hnc : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cross3 (b - a) (c - a) ≠ 0) : 3 ≤ P.card := by
  rcases hnc with ⟨a, ha, b, hb, c, hc, hcr⟩
  have hab : a ≠ b := by
    intro h; subst h; apply hcr; apply point3_ext <;> simp
  have hac : a ≠ c := by
    intro h; subst h; apply hcr; apply point3_ext <;> simp
  have hbc : b ≠ c := by
    intro h; subst h; apply hcr; apply point3_ext <;> simp <;> ring
  have hsub : ({a, b, c} : Finset Point3) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset Point3).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  exact h3 ▸ Finset.card_le_card hsub

/-- Non-collinear 3-point single-plane tightening: when `P` is not collinear, any plane `h` can be
tightened without flipping signs to a plane passing through three non-collinear points of `P`. -/
public theorem tighten_plane_noncollinear (P : Finset Point3)
    (hnc : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cross3 (b - a) (c - a) ≠ 0) (h : Plane3) :
    ∃ h' : Plane3, SignPreserving P h h' ∧
      ∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P,
        p₁ ∈ h'.planeSet ∧ p₂ ∈ h'.planeSet ∧ p₃ ∈ h'.planeSet ∧
        cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 := by
  classical
  rcases tighten_plane_three_points P (card_ge_three_of_noncollinear hnc) h with ⟨h₂, hsp2, h3⟩
  rcases exists_two_of_two_le_onPlaneCount (by omega : 2 ≤ onPlaneCount P h₂) with
    ⟨p₁, hp₁P, p₂, hp₂P, hne12, hp₁on, hp₂on⟩
  rcases tighten_pair_to_noncollinear hnc h₂ hp₁P hp₂P hne12 hp₁on hp₂on with
    ⟨p₃, hp₃P, hp₃on, hcr⟩ | ⟨hA, _, _, hspA, ⟨p₃, hp₃P, h1, h2, h3, hcr⟩, _, _⟩
  · exact ⟨h₂, hsp2, p₁, hp₁P, p₂, hp₂P, p₃, hp₃P, hp₁on, hp₂on, hp₃on, hcr⟩
  · exact ⟨hA, hsp2.trans hspA, p₁, hp₁P, p₂, hp₂P, p₃, hp₃P, h1, h2, h3, hcr⟩

/-- Diwedge-safe non-collinear 3-point plane tightening: when `R ∪ B` is not collinear, produces
`h'` with `h'.closedHalfspace ≠ hforbid.closedHalfspace`, no increase in diwedge outliers, and
three non-collinear points of `R ∪ B` on `h'`. -/
public theorem tighten_plane_noncollinear_avoid (R B : Finset Point3)
    (hnc : ∃ a ∈ R ∪ B, ∃ b ∈ R ∪ B, ∃ c ∈ R ∪ B, cross3 (b - a) (c - a) ≠ 0)
    (h hforbid : Plane3) (hne : h.closedHalfspace ≠ hforbid.closedHalfspace) :
    ∃ (h' : Plane3) (hne' : h'.closedHalfspace ≠ hforbid.closedHalfspace),
      redOutliers R (DiwedgeClassifier.mk h' hforbid hne').region ≤
        redOutliers R (DiwedgeClassifier.mk h hforbid hne).region ∧
      blueOutliers B (DiwedgeClassifier.mk h' hforbid hne').region ≤
        blueOutliers B (DiwedgeClassifier.mk h hforbid hne).region ∧
      ∃ p₁ ∈ R ∪ B, ∃ p₂ ∈ R ∪ B, ∃ p₃ ∈ R ∪ B,
        p₁ ∈ h'.planeSet ∧ p₂ ∈ h'.planeSet ∧ p₃ ∈ h'.planeSet ∧
        cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 := by
  rcases tighten_plane_three_points_avoid R B (card_ge_three_of_noncollinear hnc) h hforbid hne
    with ⟨h₂, hne2, hR2, hB2, h3⟩
  rcases exists_two_of_two_le_onPlaneCount (by omega : 2 ≤ onPlaneCount (R ∪ B) h₂) with
    ⟨p₁, hp₁P, p₂, hp₂P, hne12, hp₁on, hp₂on⟩
  rcases tighten_pair_to_noncollinear hnc h₂ hp₁P hp₂P hne12 hp₁on hp₂on with
    ⟨p₃, hp₃P, hp₃on, hcr⟩ |
    ⟨hA, hB, hAB, hspA, ⟨p₃A, hp₃AP, h1A, h2A, h3A, hcrA⟩,
      hspB, ⟨p₃B, hp₃BP, h1B, h2B, h3B, hcrB⟩⟩
  · exact ⟨h₂, hne2, hR2, hB2, p₁, hp₁P, p₂, hp₂P, p₃, hp₃P, hp₁on, hp₂on, hp₃on, hcr⟩
  · by_cases hA_ok : hA.closedHalfspace ≠ hforbid.closedHalfspace
    · have hout := hspA.diwedge_left_outliers_le hne2 hA_ok
      exact ⟨hA, hA_ok, hout.1.trans hR2, hout.2.trans hB2,
        p₁, hp₁P, p₂, hp₂P, p₃A, hp₃AP, h1A, h2A, h3A, hcrA⟩
    · push Not at hA_ok
      have hB_ok : hB.closedHalfspace ≠ hforbid.closedHalfspace :=
        fun e ↦ hAB (hA_ok.trans e.symm)
      have hout := hspB.diwedge_left_outliers_le hne2 hB_ok
      exact ⟨hB, hB_ok, hout.1.trans hR2, hout.2.trans hB2,
        p₁, hp₁P, p₂, hp₂P, p₃B, hp₃BP, h1B, h2B, h3B, hcrB⟩

/-! ## Lemma 3.2 (`lem:cannonical-halfplane`, `main.tex:717-720`) -/

/-- **Lemma 3.2** (`lem:cannonical-halfplane`, `main.tex:717-720`): for any optimal halfplane
classifier `h` on `(R, B)` with `|R ∪ B| ≥ 3`, there exists an optimal halfplane classifier `h'`
whose bounding plane intersects at least 3 points of `R ∪ B`. -/
public theorem lemma_3_2_canonical_halfplane (mode : OutlierMode) (R B : Finset Point3)
    (hcard : 3 ≤ (R ∪ B).card) (h : Plane3)
    (hopt : IsOptimalClassifier Plane3.closedHalfspace mode R B h) :
    ∃ h' : Plane3,
      IsOptimalClassifier Plane3.closedHalfspace mode R B h' ∧
      3 ≤ onPlaneCount (R ∪ B) h' := by
  rcases tighten_plane_three_points (R ∪ B) hcard h with ⟨h', hsp, h3⟩
  have hout := hsp.halfplane_outliers_le
  exact ⟨h', isOptimalClassifier_of_le hopt hout.1 hout.2, h3⟩

/-! ## Repaired Lemma 3.3 (`lem:general_algo`, `main.tex:725-728`) -/

/-- **Repaired Lemma 3.3 (Wedge)** (`lem:general_algo`, `main.tex:725-728`): for any `mode`,
`3 ≤ (R ∪ B).card`, and optimal wedge `w`, there exists an optimal wedge `w'` where BOTH `w'.h₁`
and `w'.h₂` each intersect at least 3 points of `R ∪ B`. -/
public theorem lemma_3_3_repaired_wedge (mode : OutlierMode) (R B : Finset Point3)
    (hcard : 3 ≤ (R ∪ B).card) (w : WedgeClassifier)
    (hopt : IsOptimalClassifier WedgeClassifier.region mode R B w) :
    ∃ w' : WedgeClassifier,
      IsOptimalClassifier WedgeClassifier.region mode R B w' ∧
      3 ≤ onPlaneCount (R ∪ B) w'.h₁ ∧
      3 ≤ onPlaneCount (R ∪ B) w'.h₂ := by
  rcases tighten_plane_three_points (R ∪ B) hcard w.h₁ with ⟨h₁', hsp1, h3_1⟩
  have hout1 := hsp1.wedge_left_outliers_le (h₂ := w.h₂)
  have hopt1 : IsOptimalClassifier WedgeClassifier.region mode R B ⟨h₁', w.h₂⟩ :=
    isOptimalClassifier_of_le hopt hout1.1 hout1.2
  rcases tighten_plane_three_points (R ∪ B) hcard w.h₂ with ⟨h₂', hsp2, h3_2⟩
  have hout2 := hsp2.wedge_right_outliers_le (h₁ := h₁')
  exact ⟨⟨h₁', h₂'⟩, isOptimalClassifier_of_le hopt1 hout2.1 hout2.2, h3_1, h3_2⟩

/-- **Repaired Lemma 3.3 (Diwedge)** (`lem:general_algo`, `main.tex:725-728`): for any `mode`,
`3 ≤ (R ∪ B).card`, and optimal diwedge `d`, there exists an optimal diwedge `d'` where BOTH
`d'.h₁` and `d'.h₂` each intersect at least 3 points of `R ∪ B`. -/
public theorem lemma_3_3_repaired_diwedge (mode : OutlierMode) (R B : Finset Point3)
    (hcard : 3 ≤ (R ∪ B).card) (d : DiwedgeClassifier)
    (hopt : IsOptimalClassifier DiwedgeClassifier.region mode R B d) :
    ∃ d' : DiwedgeClassifier,
      IsOptimalClassifier DiwedgeClassifier.region mode R B d' ∧
      3 ≤ onPlaneCount (R ∪ B) d'.h₁ ∧
      3 ≤ onPlaneCount (R ∪ B) d'.h₂ := by
  rcases tighten_plane_three_points_avoid R B hcard d.h₁ d.h₂ d.halfspaces_ne with
    ⟨h₁', hne1, hR1, hB1, h3_1⟩
  have hopt1 : IsOptimalClassifier DiwedgeClassifier.region mode R B ⟨h₁', d.h₂, hne1⟩ :=
    isOptimalClassifier_of_le hopt hR1 hB1
  have hsymm : ∀ (a b : Plane3) (hab : a.closedHalfspace ≠ b.closedHalfspace),
      (DiwedgeClassifier.mk a b hab).region = (DiwedgeClassifier.mk b a hab.symm).region := by
    intro a b hab
    ext p
    simp only [DiwedgeClassifier.mem_region]
    tauto
  rcases tighten_plane_three_points_avoid R B hcard d.h₂ h₁' hne1.symm with
    ⟨h₂', hne2, hR2, hB2, h3_2⟩
  let d' : DiwedgeClassifier := ⟨h₁', h₂', hne2.symm⟩
  have hR2' : redOutliers R d'.region ≤
      redOutliers R (DiwedgeClassifier.mk h₁' d.h₂ hne1).region := by
    rw [hsymm h₁' h₂' hne2.symm, hsymm h₁' d.h₂ hne1]
    exact hR2
  have hB2' : blueOutliers B d'.region ≤
      blueOutliers B (DiwedgeClassifier.mk h₁' d.h₂ hne1).region := by
    rw [hsymm h₁' h₂' hne2.symm, hsymm h₁' d.h₂ hne1]
    exact hB2
  exact ⟨d', isOptimalClassifier_of_le hopt1 hR2' hB2', h3_1, h3_2⟩

/-! ## Lemma 3.5 (`blue_surface`, `main.tex:752-755`) -/

/-- **Lemma 3.5 (Halfplane case)** (`blue_surface`, `main.tex:752-755`, used in Section 4,
`main.tex:796`): for any optimal non-vertical halfplane `h` (region above `h`) minimizing `k_R`
(`k_B = 0`) on nonempty `B`, lowering `h*` onto the upper envelope `U(B*)` preserves optimality. -/
public theorem lemma_3_5_halfplane_upperEnvelope (R B : Finset Point3) (hB : B.Nonempty)
    (h : NonVerticalPlane)
    (hopt : IsOptimalClassifier Plane3.closedHalfspace .red R B h.toPlane3Above) :
    let h' : NonVerticalPlane := ⟨h.a, h.b, -upperEnvelope B hB h.a h.b⟩
    IsOptimalClassifier Plane3.closedHalfspace .red R B h'.toPlane3Above ∧
      h'.dualPoint 2 = upperEnvelope B hB (h'.dualPoint 0) (h'.dualPoint 1) := by
  intro h'
  have hfeas : blueOutliers B h.toPlane3Above.closedHalfspace = 0 :=
    (isFeasibleFor_red R B _).mp hopt.feasible
  rw [blueOutliers_eq_zero_iff] at hfeas
  have hupper_le : upperEnvelope B hB h.a h.b ≤ -h.c := by
    rw [upperEnvelope_le_iff]
    intro b hb
    have hbmem := hfeas b hb
    rw [NonVerticalPlane.mem_toPlane3Above_closedHalfspace, primal_ge_iff_dual_le] at hbmem
    simpa only [NonVerticalPlane.dualPoint_zero, NonVerticalPlane.dualPoint_one,
      NonVerticalPlane.dualPoint_two] using hbmem
  have hB_le : blueOutliers B h'.toPlane3Above.closedHalfspace ≤
      blueOutliers B h.toPlane3Above.closedHalfspace := by
    rw [(isFeasibleFor_red R B _).mp hopt.feasible]
    apply Nat.le_of_eq
    rw [blueOutliers_eq_zero_iff]
    intro b hb
    rw [NonVerticalPlane.mem_toPlane3Above_closedHalfspace, primal_ge_iff_dual_le]
    simpa only [h', NonVerticalPlane.dualPoint_zero, NonVerticalPlane.dualPoint_one,
      NonVerticalPlane.dualPoint_two, neg_neg] using dualPlaneEval_le_upperEnvelope hB hb h.a h.b
  have hR_le : redOutliers R h'.toPlane3Above.closedHalfspace ≤
      redOutliers R h.toPlane3Above.closedHalfspace := by
    apply redOutliers_le_of_subset
    intro r _ hr
    rw [Plane3.interior_closedHalfspace, NonVerticalPlane.mem_toPlane3Above_openHalfspace,
      primal_above_iff_dual_below] at hr ⊢
    simp only [h', NonVerticalPlane.dualPoint_zero, NonVerticalPlane.dualPoint_one,
      NonVerticalPlane.dualPoint_two, neg_neg] at hr
    simp only [NonVerticalPlane.dualPoint_zero, NonVerticalPlane.dualPoint_one,
      NonVerticalPlane.dualPoint_two]
    linarith
  refine ⟨isOptimalClassifier_of_le hopt hR_le hB_le, ?_⟩
  simp [h']

/-- **Lemma 3.5 (Slice case)** (`blue_surface`, `main.tex:752-755`, used in Section 5.1,
`main.tex:840`): for any optimal non-vertical slice minimizing `k_R` (`k_B = 0`) on nonempty `B`,
shrinking its vertical dual segment onto `[L(B*), U(B*)]` yields an optimal slice whose dual
endpoints lie on `U(B*)` and `L(B*)`. -/
public theorem lemma_3_5_slice_envelopes (R B : Finset Point3) (hB : B.Nonempty)
    (a b z_lo z_hi : ℝ) (hz : z_lo ≤ z_hi)
    (hopt : IsOptimalClassifier SliceClassifier.region .red R B
      (sliceOfDualSegment a b z_lo z_hi hz)) :
    let s' := sliceOfDualSegment a b (lowerEnvelope B hB a b) (upperEnvelope B hB a b)
      (lowerEnvelope_le_upperEnvelope B hB a b)
    IsOptimalClassifier SliceClassifier.region .red R B s' := by
  intro s'
  have hfeas : blueOutliers B (sliceOfDualSegment a b z_lo z_hi hz).region = 0 :=
    (isFeasibleFor_red R B _).mp hopt.feasible
  rw [blueOutliers_eq_zero_iff] at hfeas
  have hlo_le : z_lo ≤ lowerEnvelope B hB a b := by
    rw [le_lowerEnvelope_iff]
    intro p hp
    exact ((mem_sliceOfDualSegment_iff hz p).mp (hfeas p hp)).1
  have hhi_le : upperEnvelope B hB a b ≤ z_hi := by
    rw [upperEnvelope_le_iff]
    intro p hp
    exact ((mem_sliceOfDualSegment_iff hz p).mp (hfeas p hp)).2
  have hB_le : blueOutliers B s'.region ≤
      blueOutliers B (sliceOfDualSegment a b z_lo z_hi hz).region := by
    rw [(isFeasibleFor_red R B _).mp hopt.feasible]
    apply Nat.le_of_eq
    rw [blueOutliers_eq_zero_iff]
    intro p hp
    rw [mem_sliceOfDualSegment_iff]
    exact ⟨lowerEnvelope_le_dualPlaneEval hB hp a b, dualPlaneEval_le_upperEnvelope hB hp a b⟩
  have hR_le : redOutliers R s'.region ≤
      redOutliers R (sliceOfDualSegment a b z_lo z_hi hz).region := by
    apply redOutliers_le_of_subset
    intro r _ hr
    rw [mem_interior_sliceOfDualSegment_iff] at hr ⊢
    exact ⟨lt_of_le_of_lt hlo_le hr.1, lt_of_lt_of_le hr.2 hhi_le⟩
  exact isOptimalClassifier_of_le hopt hR_le hB_le

/-- **Lemma 3.5 (Between-planes wedge case)** (`blue_surface`, `main.tex:752-755`): for any
optimal wedge `h₁.toPlane3Above ∩ h₂.toPlane3Below` minimizing `k_R` (`k_B = 0`) on nonempty `B`,
tightening `h₁*` onto `U(B*)` and `h₂*` onto `L(B*)` preserves optimality. -/
public theorem lemma_3_5_wedge_envelopes (R B : Finset Point3) (hB : B.Nonempty)
    (h₁ h₂ : NonVerticalPlane)
    (hopt : IsOptimalClassifier WedgeClassifier.region .red R B
      ⟨h₁.toPlane3Above, h₂.toPlane3Below⟩) :
    let h₁' : NonVerticalPlane := ⟨h₁.a, h₁.b, -upperEnvelope B hB h₁.a h₁.b⟩
    let h₂' : NonVerticalPlane := ⟨h₂.a, h₂.b, -lowerEnvelope B hB h₂.a h₂.b⟩
    IsOptimalClassifier WedgeClassifier.region .red R B ⟨h₁'.toPlane3Above, h₂'.toPlane3Below⟩ ∧
      h₁'.dualPoint 2 = upperEnvelope B hB (h₁'.dualPoint 0) (h₁'.dualPoint 1) ∧
      h₂'.dualPoint 2 = lowerEnvelope B hB (h₂'.dualPoint 0) (h₂'.dualPoint 1) := by
  intro h₁' h₂'
  have hfeas : blueOutliers B (WedgeClassifier.mk h₁.toPlane3Above h₂.toPlane3Below).region = 0 :=
    (isFeasibleFor_red R B _).mp hopt.feasible
  rw [blueOutliers_eq_zero_iff] at hfeas
  have h1_le : upperEnvelope B hB h₁.a h₁.b ≤ -h₁.c := by
    rw [upperEnvelope_le_iff]
    intro p hp
    have hmem : p ∈ h₁.toPlane3Above.closedHalfspace :=
      Plane3.mem_closedHalfspace.mpr ((WedgeClassifier.mem_region.mp (hfeas p hp)).1)
    rw [NonVerticalPlane.mem_toPlane3Above_closedHalfspace, primal_ge_iff_dual_le] at hmem
    simpa only [NonVerticalPlane.dualPoint_zero, NonVerticalPlane.dualPoint_one,
      NonVerticalPlane.dualPoint_two] using hmem
  have h2_le : -h₂.c ≤ lowerEnvelope B hB h₂.a h₂.b := by
    rw [le_lowerEnvelope_iff]
    intro p hp
    have hmem : p ∈ h₂.toPlane3Below.closedHalfspace :=
      Plane3.mem_closedHalfspace.mpr ((WedgeClassifier.mem_region.mp (hfeas p hp)).2)
    rw [NonVerticalPlane.mem_toPlane3Below_closedHalfspace, NonVerticalPlane.eval_eq] at hmem
    rw [dualPlaneEval_eq]
    linarith
  have hB_le : blueOutliers B (WedgeClassifier.mk h₁'.toPlane3Above h₂'.toPlane3Below).region ≤
      blueOutliers B (WedgeClassifier.mk h₁.toPlane3Above h₂.toPlane3Below).region := by
    rw [(isFeasibleFor_red R B _).mp hopt.feasible]
    apply Nat.le_of_eq
    rw [blueOutliers_eq_zero_iff]
    intro p hp
    rw [WedgeClassifier.mem_region]
    have hp1 : p ∈ h₁'.toPlane3Above.closedHalfspace := by
      rw [NonVerticalPlane.mem_toPlane3Above_closedHalfspace, primal_ge_iff_dual_le]
      simpa only [h₁', NonVerticalPlane.dualPoint_zero, NonVerticalPlane.dualPoint_one,
        NonVerticalPlane.dualPoint_two, neg_neg] using
          dualPlaneEval_le_upperEnvelope hB hp h₁.a h₁.b
    have hp2 : p ∈ h₂'.toPlane3Below.closedHalfspace := by
      rw [NonVerticalPlane.mem_toPlane3Below_closedHalfspace, NonVerticalPlane.eval_eq]
      have hinf := lowerEnvelope_le_dualPlaneEval hB hp h₂.a h₂.b
      rw [dualPlaneEval_eq] at hinf
      simp only [h₂']
      linarith
    exact ⟨Plane3.mem_closedHalfspace.mp hp1, Plane3.mem_closedHalfspace.mp hp2⟩
  have hR_le : redOutliers R (WedgeClassifier.mk h₁'.toPlane3Above h₂'.toPlane3Below).region ≤
      redOutliers R (WedgeClassifier.mk h₁.toPlane3Above h₂.toPlane3Below).region := by
    apply redOutliers_le_of_subset
    intro r _ hr
    rw [WedgeClassifier.interior_region] at hr ⊢
    rcases hr with ⟨hr1, hr2⟩
    refine ⟨?_, ?_⟩
    · rw [NonVerticalPlane.mem_toPlane3Above_openHalfspace, NonVerticalPlane.eval_eq] at hr1 ⊢
      simp only [h₁'] at hr1
      linarith
    · rw [NonVerticalPlane.mem_toPlane3Below_openHalfspace, NonVerticalPlane.eval_eq] at hr2 ⊢
      simp only [h₂'] at hr2
      linarith
  refine ⟨isOptimalClassifier_of_le hopt hR_le hB_le, by simp [h₁'], by simp [h₂']⟩

end Papers.arxiv_2607_19754
