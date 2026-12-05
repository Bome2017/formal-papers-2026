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

public import Papers.arxiv_2607_19754.PlaneTightening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Orthogonal Pencil Parameterization and Pre-Sorted Pencil Construction

This module provides the deterministic orthogonal pencil basis, constant-time halfspace equality
testing, step-counted direct evaluators, feasible fallback classifiers, 3-point candidate plane
enumeration, and `O(n³ log n)` pre-sorted pencil preprocessing used by the `O(n⁶)` general
algorithm in `GeneralAlgorithm.lean`.

## Main definitions

- `orthoVec`, `sameHalfspaceBool`: deterministic orthogonal normal and algebraic `O(1)` halfspace
  equality predicate.
- `evalWedgeT`, `evalDiwedgeT`: step-counted `O(n)` exact outlier evaluators.
- `fallbackWedgeT`, `fallbackDiwedgeT`, `collinearPlanesT`: `O(n)` always-feasible fallbacks.
- `candPlanesT`, `PencilEvent`, `PencilData`, `buildPencilT`, `buildAllPencilsT`: `O(n³)`
  candidate planes and `O(n³ log n)` pre-sorted pencils.
-/

public section

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

/-! ## Orthogonal Pencil Basis and Constant-Time Halfspace Equivalence -/

/-- Deterministic nonzero vector orthogonal to `d ∈ ℝ³` whenever `d ≠ 0`. -/
public noncomputable def orthoVec (d : Point3) : Point3 := by
  classical
  exact if d 0 ≠ 0 ∨ d 1 ≠ 0 then mkPoint3 (-d 1) (d 0) 0 else mkPoint3 1 0 0

public theorem orthoVec_ne_zero (d : Point3) : orthoVec d ≠ 0 := by
  classical
  unfold orthoVec
  split_ifs with h
  · rw [mkPoint3_ne_zero_iff]
    rcases h with h0 | h1
    · exact Or.inr (Or.inl h0)
    · exact Or.inl (neg_ne_zero.mpr h1)
  · rw [mkPoint3_ne_zero_iff]
    exact Or.inl one_ne_zero

public theorem inner_orthoVec (d : Point3) : inner ℝ d (orthoVec d) = 0 := by
  classical
  unfold orthoVec
  split_ifs with h
  · rw [inner_point3]
    simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two]
    ring
  · push Not at h
    rw [inner_point3]
    simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two, h.1, h.2]
    ring

public theorem cross3_orthoVec_ne_zero {d : Point3} (hd : d ≠ 0) :
    cross3 d (orthoVec d) ≠ 0 := by
  intro h0
  have hsq := inner_cross3_self d (orthoVec d)
  rw [h0, inner_zero_left, inner_orthoVec d, sq, mul_zero, sub_zero] at hsq
  have h1 : 0 < inner ℝ d d := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hd)
  have h2 : 0 < inner ℝ (orthoVec d) (orthoVec d) := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (orthoVec_ne_zero d))
  nlinarith

/-- Any vector orthogonal to `d, u, v` where `u = orthoVec d`, `v = cross3 d u`, `d ≠ 0`, is `0`. -/
private theorem eq_zero_of_ortho_basis {d w : Point3} (hd : d ≠ 0)
    (hwd : inner ℝ w d = 0) (hwu : inner ℝ w (orthoVec d) = 0)
    (hwv : inner ℝ w (cross3 d (orthoVec d)) = 0) : w = 0 := by
  have hcr : cross3 w (cross3 d (orthoVec d)) = 0 := by
    rw [cross3_cross3, hwu, hwd, zero_smul, zero_smul, sub_self]
  have hsq := inner_cross3_self w (cross3 d (orthoVec d))
  rw [hcr, inner_zero_left, hwv, sq, mul_zero, sub_zero] at hsq
  have hv : 0 < inner ℝ (cross3 d (orthoVec d)) (cross3 d (orthoVec d)) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (cross3_orthoVec_ne_zero hd))
  have hw0 : inner ℝ w w = 0 := by
    have hnn : 0 ≤ inner ℝ w w := real_inner_self_nonneg
    nlinarith
  rw [real_inner_self_eq_norm_sq] at hw0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)

/-- Any plane containing `p₁, p₂` (`p₁ ≠ p₂`) and a third non-collinear point `p₃` has the same
closed halfspace as either `±⟨v, ⟪v, p₁⟫⟩` or `±⟨u + t • v, ⟪u + t • v, p₁⟫⟩` where
`t = -⟪u, p₃ - p₁⟫ / ⟪v, p₃ - p₁⟫` (with `⟪v, p₃ - p₁⟫ ≠ 0`). -/
public theorem plane_in_pencil_of_mem {p₁ p₂ p₃ : Point3}
    (hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0) {h : Plane3}
    (hp₁ : p₁ ∈ h.planeSet) (hp₂ : p₂ ∈ h.planeSet) (hp₃ : p₃ ∈ h.planeSet) :
    let d := p₂ - p₁
    let hd : d ≠ 0 := by
      intro h0; apply hcr; change cross3 d (p₃ - p₁) = 0; rw [h0]; apply point3_ext <;> simp
    let u := orthoVec d
    let v := cross3 d u
    let hv : v ≠ 0 := cross3_orthoVec_ne_zero hd
    let hV : Plane3 := ⟨v, inner ℝ v p₁, hv⟩
    h.closedHalfspace = hV.closedHalfspace ∨
    h.closedHalfspace = hV.neg.closedHalfspace ∨
    (inner ℝ v (p₃ - p₁) ≠ 0 ∧
      let t := -inner ℝ u (p₃ - p₁) / inner ℝ v (p₃ - p₁)
      let hu_v : inner ℝ u v = 0 := by
        rw [real_inner_comm]; exact inner_cross3_right d u
      let hT : Plane3 := ⟨u + t • v, inner ℝ (u + t • v) p₁,
        add_smul_ortho_ne_zero (orthoVec_ne_zero d) hu_v t⟩
      h.closedHalfspace = hT.closedHalfspace ∨
      h.closedHalfspace = hT.neg.closedHalfspace) := by
  intro d hd u v hv hV
  have hdu : inner ℝ d u = 0 := inner_orthoVec d
  have hdv : inner ℝ d v = 0 := by rw [real_inner_comm]; exact inner_cross3_left d u
  have huv : inner ℝ u v = 0 := by rw [real_inner_comm]; exact inner_cross3_right d u
  have hu2 : 0 < inner ℝ u u := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (orthoVec_ne_zero d))
  have hv2 : 0 < inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have h1 : inner ℝ h.normal p₁ = h.offset := Plane3.mem_planeSet.mp hp₁
  have h2 : inner ℝ h.normal p₂ = h.offset := Plane3.mem_planeSet.mp hp₂
  have h3 : inner ℝ h.normal p₃ = h.offset := Plane3.mem_planeSet.mp hp₃
  have hnd : inner ℝ h.normal d = 0 := by rw [inner_sub_right]; linarith
  let a : ℝ := inner ℝ h.normal u / inner ℝ u u
  let b : ℝ := inner ℝ h.normal v / inner ℝ v v
  have hdecomp : h.normal = a • u + b • v := by
    have hw : h.normal - (a • u + b • v) = 0 := by
      apply eq_zero_of_ortho_basis hd
      · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hnd]
        have h1' : inner ℝ u d = 0 := by rw [real_inner_comm]; exact hdu
        have h2' : inner ℝ v d = 0 := by rw [real_inner_comm]; exact hdv
        rw [h1', h2']; ring
      · change inner ℝ (h.normal - (a • u + b • v)) u = 0
        rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have h1' : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
        rw [h1', mul_zero, add_zero, div_mul_cancel₀ _ hu2.ne', sub_self]
      · change inner ℝ (h.normal - (a • u + b • v)) v = 0
        rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          huv, mul_zero, zero_add, div_mul_cancel₀ _ hv2.ne', sub_self]
    exact sub_eq_zero.mp hw
  have hscale : ∀ (n : Point3) (hn : n ≠ 0) (c : ℝ) (hc : c ≠ 0),
      h.normal = c • n →
      h.closedHalfspace = (Plane3.mk n (inner ℝ n p₁) hn).closedHalfspace ∨
      h.closedHalfspace = (Plane3.mk n (inner ℝ n p₁) hn).neg.closedHalfspace := by
    intro n hn c hc hnc
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · right
      ext x
      rw [Plane3.mem_closedHalfspace, Plane3.mem_closedHalfspace]
      simp only [Plane3.neg_normal, Plane3.neg_offset, ← h1, hnc, real_inner_smul_left,
        inner_neg_left]
      constructor
      · intro hle
        have := mul_le_mul_of_nonpos_left hle (inv_lt_zero.mpr hneg).le
        have h1' : c⁻¹ * (c * inner ℝ n p₁) = inner ℝ n p₁ := by
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        have h2' : c⁻¹ * (c * inner ℝ n x) = inner ℝ n x := by
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        linarith
      · intro hle
        have := mul_le_mul_of_nonpos_left hle hneg.le
        linarith
    · left
      ext x
      rw [Plane3.mem_closedHalfspace, Plane3.mem_closedHalfspace]
      simp only [← h1, hnc, real_inner_smul_left]
      constructor
      · intro hle
        have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hpos).le
        have h1' : c⁻¹ * (c * inner ℝ n p₁) = inner ℝ n p₁ := by
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        have h2' : c⁻¹ * (c * inner ℝ n x) = inner ℝ n x := by
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        linarith
      · intro hle
        exact mul_le_mul_of_nonneg_left hle hpos.le
  by_cases ha : a = 0
  · rw [ha, zero_smul, zero_add] at hdecomp
    have hb : b ≠ 0 := by intro h0; rw [h0, zero_smul] at hdecomp; exact h.normal_ne_zero hdecomp
    rcases hscale v hv b hb hdecomp with hL | hR
    · exact Or.inl hL
    · exact Or.inr (Or.inl hR)
  · right; right
    have hnp3 : inner ℝ h.normal (p₃ - p₁) = 0 := by rw [inner_sub_right]; linarith
    rw [hdecomp, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hnp3
    have hvp3_ne : inner ℝ v (p₃ - p₁) ≠ 0 := by
      intro hv0
      rw [hv0, mul_zero, add_zero] at hnp3
      have hu0 : inner ℝ u (p₃ - p₁) = 0 := (mul_eq_zero.mp hnp3).resolve_left ha
      have hd2 : 0 < inner ℝ d d := by
        rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hd)
      let s := inner ℝ (p₃ - p₁) d / inner ℝ d d
      have hw : (p₃ - p₁) - s • d = 0 := by
        apply eq_zero_of_ortho_basis hd
        · rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hd2.ne', sub_self]
        · change inner ℝ ((p₃ - p₁) - s • d) u = 0
          rw [inner_sub_left, real_inner_smul_left]
          have h1' : inner ℝ (p₃ - p₁) u = 0 := by rw [real_inner_comm]; exact hu0
          rw [h1', hdu]; ring
        · change inner ℝ ((p₃ - p₁) - s • d) v = 0
          rw [inner_sub_left, real_inner_smul_left]
          have h1' : inner ℝ (p₃ - p₁) v = 0 := by rw [real_inner_comm]; exact hv0
          rw [h1', hdv]; ring
      have hp3_eq : p₃ - p₁ = s • d := sub_eq_zero.mp hw
      apply hcr
      rw [hp3_eq]
      apply point3_ext <;>
        simp only [cross3_zero, cross3_one, cross3_two, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply] <;> ring
    refine ⟨hvp3_ne, ?_⟩
    have ht_eq : b / a = -inner ℝ u (p₃ - p₁) / inner ℝ v (p₃ - p₁) := by
      field_simp [ha, hvp3_ne]
      linarith
    have hnorm_t : h.normal = a • (u + (-inner ℝ u (p₃ - p₁) / inner ℝ v (p₃ - p₁)) • v) := by
      rw [← ht_eq, smul_add, smul_smul, mul_div_cancel₀ _ ha, hdecomp]
    exact hscale _ (add_smul_ortho_ne_zero (orthoVec_ne_zero d) huv _) a ha hnorm_t

/-- Algebraic `O(1)` Real-RAM test for equality of two closed halfspaces. -/
public noncomputable def sameHalfspaceBool (h₁ h₂ : Plane3) : Bool := by
  classical
  exact decide (cross3 h₁.normal h₂.normal = 0 ∧ 0 < inner ℝ h₁.normal h₂.normal ∧
    h₁.offset * inner ℝ h₂.normal h₂.normal = h₂.offset * inner ℝ h₁.normal h₂.normal)

public theorem sameHalfspaceBool_eq_true_iff (h₁ h₂ : Plane3) :
    sameHalfspaceBool h₁ h₂ = true ↔ h₁.closedHalfspace = h₂.closedHalfspace := by
  classical
  unfold sameHalfspaceBool
  rw [decide_eq_true_eq]
  have hn2 : 0 < inner ℝ h₂.normal h₂.normal := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr h₂.normal_ne_zero)
  constructor
  · rintro ⟨hcr, hpos, hoff⟩
    rw [cross3_eq_zero_iff] at hcr
    rcases hcr with h0 | ⟨c, hc⟩
    · exact absurd h0 h₁.normal_ne_zero
    · have hc_ne : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact h₂.normal_ne_zero hc
      have h1_eq : h₁.normal = c⁻¹ • h₂.normal := by rw [hc, inv_smul_smul₀ hc_ne]
      have hdot : inner ℝ h₁.normal h₂.normal = c⁻¹ * inner ℝ h₂.normal h₂.normal := by
        rw [h1_eq, real_inner_smul_left]
      have hcinv_pos : 0 < c⁻¹ := by nlinarith
      have hoff_eq : h₁.offset = c⁻¹ * h₂.offset := by
        rw [hdot] at hoff
        have : (h₁.offset - c⁻¹ * h₂.offset) * inner ℝ h₂.normal h₂.normal = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hn2.ne')
      ext x
      rw [Plane3.mem_closedHalfspace, Plane3.mem_closedHalfspace, h1_eq, real_inner_smul_left,
        hoff_eq]
      exact mul_le_mul_iff_right₀ hcinv_pos
  · intro heq
    have hcr : cross3 h₁.normal h₂.normal = 0 := by
      by_contra hne
      exact closedHalfspace_ne_of_cross3_ne_zero hne heq
    rw [cross3_eq_zero_iff] at hcr
    rcases hcr with h0 | ⟨c, hc⟩
    · exact absurd h0 h₁.normal_ne_zero
    · have hc_ne : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact h₂.normal_ne_zero hc
      have h1_eq : h₁.normal = c⁻¹ • h₂.normal := by rw [hc, inv_smul_smul₀ hc_ne]
      have hdot : inner ℝ h₁.normal h₂.normal = c⁻¹ * inner ℝ h₂.normal h₂.normal := by
        rw [h1_eq, real_inner_smul_left]
      have hcr_back : cross3 h₁.normal h₂.normal = 0 :=
        (cross3_eq_zero_iff _ _).mpr (Or.inr ⟨c, hc⟩)
      have hc_pos : 0 < c := by
        by_contra hle
        push Not at hle
        have hc_neg : c < 0 := lt_of_le_of_ne hle hc_ne
        have hcinv_neg : c⁻¹ < 0 := inv_lt_zero.mpr hc_neg
        let t : ℝ := max (h₂.offset / inner ℝ h₂.normal h₂.normal)
          (h₁.offset / (c⁻¹ * inner ℝ h₂.normal h₂.normal) + 1)
        let x : Point3 := t • h₂.normal
        have hx2 : x ∈ h₂.closedHalfspace := by
          rw [Plane3.mem_closedHalfspace]
          simp only [x, real_inner_smul_right]
          have ht : h₂.offset / inner ℝ h₂.normal h₂.normal ≤ t := le_max_left _ _
          have := mul_le_mul_of_nonneg_right ht hn2.le
          rwa [div_mul_cancel₀ _ hn2.ne'] at this
        have hx1 : x ∈ h₁.closedHalfspace := by rwa [heq]
        rw [Plane3.mem_closedHalfspace, h1_eq, real_inner_smul_left] at hx1
        simp only [x, real_inner_smul_right] at hx1
        have hdenom_neg : c⁻¹ * inner ℝ h₂.normal h₂.normal < 0 :=
          mul_neg_of_neg_of_pos hcinv_neg hn2
        have ht2 : h₁.offset / (c⁻¹ * inner ℝ h₂.normal h₂.normal) + 1 ≤ t := le_max_right _ _
        have hmul := mul_le_mul_of_nonpos_right ht2 hdenom_neg.le
        rw [add_mul, div_mul_cancel₀ _ hdenom_neg.ne, one_mul] at hmul
        linarith
      have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
      have hpos : 0 < inner ℝ h₁.normal h₂.normal := by rw [hdot]; exact mul_pos hcinv_pos hn2
      have hoff_eq : h₁.offset = c⁻¹ * h₂.offset := by
        have hle1 : h₁.offset ≤ c⁻¹ * h₂.offset := by
          let x : Point3 := (h₂.offset / inner ℝ h₂.normal h₂.normal) • h₂.normal
          have hx2 : x ∈ h₂.closedHalfspace := by
            rw [Plane3.mem_closedHalfspace]; simp only [x, real_inner_smul_right]
            rw [div_mul_cancel₀ _ hn2.ne']
          have hx1 : x ∈ h₁.closedHalfspace := by rwa [heq]
          rw [Plane3.mem_closedHalfspace, h1_eq, real_inner_smul_left] at hx1
          simp only [x, real_inner_smul_right, div_mul_cancel₀ _ hn2.ne'] at hx1
          exact hx1
        have hle2 : c⁻¹ * h₂.offset ≤ h₁.offset := by
          let x : Point3 := (h₁.offset / (c⁻¹ * inner ℝ h₂.normal h₂.normal)) • h₂.normal
          have hx1 : x ∈ h₁.closedHalfspace := by
            rw [Plane3.mem_closedHalfspace, h1_eq, real_inner_smul_left]
            simp only [x, real_inner_smul_right]
            have : c⁻¹ * (h₁.offset / (c⁻¹ * inner ℝ h₂.normal h₂.normal) *
                inner ℝ h₂.normal h₂.normal) = h₁.offset := by
              field_simp [hcinv_pos.ne', hn2.ne']
            linarith
          have hx2 : x ∈ h₂.closedHalfspace := by rwa [← heq]
          rw [Plane3.mem_closedHalfspace] at hx2
          simp only [x, real_inner_smul_right] at hx2
          have hmul := mul_le_mul_of_nonneg_left hx2 hcinv_pos.le
          have : c⁻¹ * (h₁.offset / (c⁻¹ * inner ℝ h₂.normal h₂.normal) *
              inner ℝ h₂.normal h₂.normal) = h₁.offset := by
            field_simp [hcinv_pos.ne', hn2.ne']
          linarith
        linarith
      refine ⟨hcr_back, hpos, ?_⟩
      rw [hdot, hoff_eq]
      ring

/-! ## Step-Counted Direct Evaluators and Fallback Classifiers -/

/-- Step-counted outlier evaluation for a wedge `(h₁, h₂)` in `O(n)` ticks. -/
public noncomputable def evalWedgeT (mode : OutlierMode) (R B : List Point3)
    (w : WedgeClassifier) : TimeM ℕ (Option ℕ) := by
  classical
  exact do
    let kR ← foldlT (fun acc r ↦
      stepT 1 (if w.h₁.offset < inner ℝ w.h₁.normal r ∧ w.h₂.offset < inner ℝ w.h₂.normal r
        then acc + 1 else acc)) 0 R
    let kB ← foldlT (fun acc b ↦
      stepT 1 (if ¬ (w.h₁.offset ≤ inner ℝ w.h₁.normal b ∧ w.h₂.offset ≤ inner ℝ w.h₂.normal b)
        then acc + 1 else acc)) 0 B
    TimeM.tick 1
    match mode with
    | .red => pure (if kB = 0 then some kR else none)
    | .blue => pure (if kR = 0 then some kB else none)
    | .both => pure (some (kR + kB))

/-- Step-counted outlier evaluation for a diwedge `d` in `O(n)` ticks. -/
public noncomputable def evalDiwedgeT (mode : OutlierMode) (R B : List Point3)
    (d : DiwedgeClassifier) : TimeM ℕ (Option ℕ) := by
  classical
  exact do
    let kR ← foldlT (fun acc r ↦
      stepT 1 (if (d.h₁.offset < inner ℝ d.h₁.normal r ∧ d.h₂.offset < inner ℝ d.h₂.normal r) ∨
          (inner ℝ d.h₁.normal r < d.h₁.offset ∧ inner ℝ d.h₂.normal r < d.h₂.offset)
        then acc + 1 else acc)) 0 R
    let kB ← foldlT (fun acc b ↦
      stepT 1 (if ¬ ((d.h₁.offset ≤ inner ℝ d.h₁.normal b ∧ d.h₂.offset ≤ inner ℝ d.h₂.normal b) ∨
          (inner ℝ d.h₁.normal b ≤ d.h₁.offset ∧ inner ℝ d.h₂.normal b ≤ d.h₂.offset))
        then acc + 1 else acc)) 0 B
    TimeM.tick 1
    match mode with
    | .red => pure (if kB = 0 then some kR else none)
    | .blue => pure (if kR = 0 then some kB else none)
    | .both => pure (some (kR + kB))

private theorem foldl_count_eq_countP {α : Type} (p : α → Prop) [DecidablePred p]
    (xs : List α) (init : ℕ) :
    xs.foldl (fun acc x ↦ if p x then acc + 1 else acc) init =
      init + xs.countP (fun x ↦ decide (p x)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.countP_cons, ih]
    by_cases h : p x
    · simp [h]; omega
    · simp [h]

/-- Exact optional score of a region `W` under `mode`: `some score` if feasible, `none` else. -/
public noncomputable def exactRegionScore (mode : OutlierMode) (R B : Finset Point3)
    (W : Set Point3) : Option ℕ := by
  classical
  exact if IsFeasibleFor mode R B W then some (outlierScore mode R B W) else none

public theorem exactRegionScore_eq_some_iff {mode : OutlierMode} {R B : Finset Point3}
    {W : Set Point3} {s : ℕ} :
    exactRegionScore mode R B W = some s ↔
      IsFeasibleFor mode R B W ∧ outlierScore mode R B W = s := by
  classical
  unfold exactRegionScore
  split_ifs with h <;> simp [h]

public theorem exactRegionScore_eq_none_iff {mode : OutlierMode} {R B : Finset Point3}
    {W : Set Point3} :
    exactRegionScore mode R B W = none ↔ ¬ IsFeasibleFor mode R B W := by
  classical
  unfold exactRegionScore
  split_ifs with h <;> simp [h]

public theorem evalWedgeT_spec (mode : OutlierMode) {R B : List Point3}
    (hR : R.Nodup) (hB : B.Nodup) (w : WedgeClassifier) :
    (evalWedgeT mode R B w).ret = exactRegionScore mode R.toFinset B.toFinset w.region := by
  classical
  unfold evalWedgeT exactRegionScore
  simp only [TimeM.ret_bind, ret_foldlT, ret_stepT]
  rw [foldl_count_eq_countP, foldl_count_eq_countP, Nat.zero_add, Nat.zero_add]
  have hkR : R.countP (fun r ↦ decide (w.h₁.offset < inner ℝ w.h₁.normal r ∧
      w.h₂.offset < inner ℝ w.h₂.normal r)) = redOutliers R.toFinset w.region := by
    symm
    apply redOutliers_toFinset_eq_countP hR
    intro r _
    rw [decide_eq_true_eq, WedgeClassifier.interior_region]
    simp only [Set.mem_inter_iff, Plane3.mem_openHalfspace]
  have hkB : B.countP (fun b ↦ decide (¬ (w.h₁.offset ≤ inner ℝ w.h₁.normal b ∧
      w.h₂.offset ≤ inner ℝ w.h₂.normal b))) = blueOutliers B.toFinset w.region := by
    symm
    apply blueOutliers_toFinset_eq_countP hB
    intro b _
    rw [decide_eq_true_eq, WedgeClassifier.mem_region]
  rw [hkR, hkB]
  cases mode <;> simp [totalOutliers_eq_add]

public theorem evalDiwedgeT_spec (mode : OutlierMode) {R B : List Point3}
    (hR : R.Nodup) (hB : B.Nodup) (d : DiwedgeClassifier) :
    (evalDiwedgeT mode R B d).ret = exactRegionScore mode R.toFinset B.toFinset d.region := by
  classical
  unfold evalDiwedgeT exactRegionScore
  simp only [TimeM.ret_bind, ret_foldlT, ret_stepT]
  rw [foldl_count_eq_countP, foldl_count_eq_countP, Nat.zero_add, Nat.zero_add]
  have hkR : R.countP (fun r ↦ decide (
      (d.h₁.offset < inner ℝ d.h₁.normal r ∧ d.h₂.offset < inner ℝ d.h₂.normal r) ∨
      (inner ℝ d.h₁.normal r < d.h₁.offset ∧ inner ℝ d.h₂.normal r < d.h₂.offset))) =
      redOutliers R.toFinset d.region := by
    symm
    apply redOutliers_toFinset_eq_countP hR
    intro r _
    rw [decide_eq_true_eq, DiwedgeClassifier.mem_interior_region]
  have hkB : B.countP (fun b ↦ decide (¬ (
      (d.h₁.offset ≤ inner ℝ d.h₁.normal b ∧ d.h₂.offset ≤ inner ℝ d.h₂.normal b) ∨
      (inner ℝ d.h₁.normal b ≤ d.h₁.offset ∧ inner ℝ d.h₂.normal b ≤ d.h₂.offset)))) =
      blueOutliers B.toFinset d.region := by
    symm
    apply blueOutliers_toFinset_eq_countP hB
    intro b _
    rw [decide_eq_true_eq, DiwedgeClassifier.mem_region]
  rw [hkR, hkB]
  cases mode <;> simp [totalOutliers_eq_add]

public theorem time_evalWedgeT_le (mode : OutlierMode) (R B : List Point3) (w : WedgeClassifier) :
    (evalWedgeT mode R B w).time ≤ 2 * (R.length + B.length) + 3 := by
  classical
  unfold evalWedgeT
  simp only [TimeM.time_bind, TimeM.time_tick]
  have h1 := time_foldlT_le (fun acc r ↦ stepT 1 (if w.h₁.offset < inner ℝ w.h₁.normal r ∧
      w.h₂.offset < inner ℝ w.h₂.normal r then acc + 1 else acc)) 1 (fun _ _ ↦ by simp) 0 R
  have h2 := time_foldlT_le (fun acc b ↦ stepT 1 (if ¬ (w.h₁.offset ≤ inner ℝ w.h₁.normal b ∧
      w.h₂.offset ≤ inner ℝ w.h₂.normal b) then acc + 1 else acc)) 1 (fun _ _ ↦ by simp) 0 B
  cases mode <;> simp only [TimeM.time_pure] <;> omega

public theorem time_evalDiwedgeT_le (mode : OutlierMode) (R B : List Point3)
    (d : DiwedgeClassifier) :
    (evalDiwedgeT mode R B d).time ≤ 2 * (R.length + B.length) + 3 := by
  classical
  unfold evalDiwedgeT
  simp only [TimeM.time_bind, TimeM.time_tick]
  have h1 := time_foldlT_le (fun acc r ↦ stepT 1 (if
      (d.h₁.offset < inner ℝ d.h₁.normal r ∧ d.h₂.offset < inner ℝ d.h₂.normal r) ∨
      (inner ℝ d.h₁.normal r < d.h₁.offset ∧ inner ℝ d.h₂.normal r < d.h₂.offset)
      then acc + 1 else acc)) 1 (fun _ _ ↦ by simp) 0 R
  have h2 := time_foldlT_le (fun acc b ↦ stepT 1 (if ¬ (
      (d.h₁.offset ≤ inner ℝ d.h₁.normal b ∧ d.h₂.offset ≤ inner ℝ d.h₂.normal b) ∨
      (inner ℝ d.h₁.normal b ≤ d.h₁.offset ∧ inner ℝ d.h₂.normal b ≤ d.h₂.offset))
      then acc + 1 else acc)) 1 (fun _ _ ↦ by simp) 0 B
  cases mode <;> simp only [TimeM.time_pure] <;> omega

/-- Step-counted bounding-box min/max computation along coordinate `i` in `O(n)` ticks. -/
public noncomputable def coordMinT (i : Fin 3) (xs : List Point3) : TimeM ℕ ℝ :=
  foldlT (fun acc p ↦ stepT 1 (min acc (p i))) 0 xs

/-- Step-counted bounding-box maximum along coordinate `i` in `O(n)` ticks. -/
public noncomputable def coordMaxT (i : Fin 3) (xs : List Point3) : TimeM ℕ ℝ :=
  foldlT (fun acc p ↦ stepT 1 (max acc (p i))) 0 xs

public theorem coordMinT_le (i : Fin 3) (xs : List Point3) :
    ∀ p ∈ xs, (coordMinT i xs).ret ≤ p i := by
  unfold coordMinT
  rw [ret_foldlT]
  suffices h : ∀ (init : ℝ), ∀ p ∈ xs,
      xs.foldl (fun acc q ↦ min acc (q i)) init ≤ p i by
    simpa only [ret_stepT] using h 0
  induction xs with
  | nil => intro _ _ hp; simp at hp
  | cons x xs ih =>
    intro init p hp
    simp only [List.foldl_cons]
    have hfold_le : ∀ (a : ℝ) (ys : List Point3),
        ys.foldl (fun acc q ↦ min acc (q i)) a ≤ a := by
      intro a ys
      induction ys generalizing a with
      | nil => exact le_rfl
      | cons y ys ihy =>
        simp only [List.foldl_cons]
        exact (ihy (min a (y i))).trans (min_le_left _ _)
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact (hfold_le (min init (p i)) xs).trans (min_le_right _ _)
    · exact ih (min init (x i)) p hmem

public theorem le_coordMaxT (i : Fin 3) (xs : List Point3) :
    ∀ p ∈ xs, p i ≤ (coordMaxT i xs).ret := by
  unfold coordMaxT
  rw [ret_foldlT]
  suffices h : ∀ (init : ℝ), ∀ p ∈ xs,
      p i ≤ xs.foldl (fun acc q ↦ max acc (q i)) init by
    simpa only [ret_stepT] using h 0
  induction xs with
  | nil => intro _ _ hp; simp at hp
  | cons x xs ih =>
    intro init p hp
    simp only [List.foldl_cons]
    have hle_fold : ∀ (a : ℝ) (ys : List Point3),
        a ≤ ys.foldl (fun acc q ↦ max acc (q i)) a := by
      intro a ys
      induction ys generalizing a with
      | nil => exact le_rfl
      | cons y ys ihy =>
        simp only [List.foldl_cons]
        exact (le_max_left _ _).trans (ihy (max a (y i)))
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact (le_max_right _ _).trans (hle_fold (max init (p i)) xs)
    · exact ih (max init (x i)) p hmem

public theorem time_coordMinT_le (i : Fin 3) (xs : List Point3) :
    (coordMinT i xs).time ≤ 2 * xs.length + 1 := by
  unfold coordMinT
  exact (time_foldlT_le _ 1 (fun _ _ ↦ by simp) 0 xs).trans (by omega)

public theorem time_coordMaxT_le (i : Fin 3) (xs : List Point3) :
    (coordMaxT i xs).time ≤ 2 * xs.length + 1 := by
  unfold coordMaxT
  exact (time_foldlT_le _ 1 (fun _ _ ↦ by simp) 0 xs).trans (by omega)

/-- Always-feasible fallback wedge classifier computed in `O(n)` ticks. -/
public noncomputable def fallbackWedgeT (mode : OutlierMode) (R B : List Point3) :
    TimeM ℕ WedgeClassifier := do
  let minZ ← coordMinT 2 B
  let maxZ ← coordMaxT 2 R
  TimeM.tick 1
  let e3 : Point3 := mkPoint3 0 0 1
  have he3 : e3 ≠ 0 := (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))
  match mode with
  | .red => pure ⟨⟨e3, minZ, he3⟩, ⟨e3, minZ, he3⟩⟩
  | .blue => pure ⟨⟨e3, maxZ + 1, he3⟩, ⟨e3, maxZ + 1, he3⟩⟩
  | .both => pure ⟨⟨e3, 0, he3⟩, ⟨e3, 0, he3⟩⟩

public theorem fallbackWedgeT_feasible (mode : OutlierMode) (R B : List Point3) :
    IsFeasibleFor mode R.toFinset B.toFinset (fallbackWedgeT mode R B).ret.region := by
  unfold fallbackWedgeT
  simp only [TimeM.ret_bind]
  cases mode with
  | red =>
    simp only [TimeM.ret_pure, isFeasibleFor_red, blueOutliers_eq_zero_iff]
    intro b hb
    rw [List.mem_toFinset] at hb
    rw [WedgeClassifier.mem_region]
    have hle := coordMinT_le 2 B b hb
    have hdot : inner ℝ (mkPoint3 0 0 1) b = b 2 := by rw [inner_point3]; simp
    rw [hdot]; exact ⟨hle, hle⟩
  | blue =>
    simp only [TimeM.ret_pure, isFeasibleFor_blue, redOutliers_eq_zero_iff]
    intro r hr hmem
    rw [List.mem_toFinset] at hr
    rw [WedgeClassifier.interior_region] at hmem
    have h1 := Plane3.mem_openHalfspace.mp hmem.1
    have hle := le_coordMaxT 2 R r hr
    have hdot : inner ℝ (mkPoint3 0 0 1) r = r 2 := by rw [inner_point3]; simp
    simp only at h1; rw [hdot] at h1; linarith
  | both => simp

public theorem time_fallbackWedgeT_le (mode : OutlierMode) (R B : List Point3) :
    (fallbackWedgeT mode R B).time ≤ 2 * (R.length + B.length) + 3 := by
  unfold fallbackWedgeT
  simp only [TimeM.time_bind, TimeM.time_tick]
  have h1 := time_coordMinT_le 2 B
  have h2 := time_coordMaxT_le 2 R
  cases mode <;> simp only [TimeM.time_pure] <;> omega

/-- Always-feasible fallback diwedge classifier computed in `O(n)` ticks. -/
public noncomputable def fallbackDiwedgeT (mode : OutlierMode) (R B : List Point3) :
    TimeM ℕ DiwedgeClassifier := do
  let minZ ← coordMinT 2 B
  let minX_B ← coordMinT 0 B
  let maxZ ← coordMaxT 2 R
  let minX_R ← coordMinT 0 R
  TimeM.tick 1
  let e3 : Point3 := mkPoint3 0 0 1
  let e1 : Point3 := mkPoint3 1 0 0
  have he3 : e3 ≠ 0 := (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))
  have he1 : e1 ≠ 0 := (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inl one_ne_zero)
  have hcr : cross3 e3 e1 ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun p : Point3 ↦ p 1) h0
    simp only [e3, e1, cross3_one, mkPoint3_zero, mkPoint3_two,
      PiLp.zero_apply] at h1
    norm_num at h1
  match mode with
  | .red =>
    pure ⟨⟨e3, minZ, he3⟩, ⟨e1, minX_B, he1⟩, closedHalfspace_ne_of_cross3_ne_zero hcr⟩
  | .blue =>
    pure ⟨⟨e3, maxZ + 1, he3⟩, ⟨e1, minX_R - 1, he1⟩, closedHalfspace_ne_of_cross3_ne_zero hcr⟩
  | .both =>
    pure ⟨⟨e3, 0, he3⟩, ⟨e1, 0, he1⟩, closedHalfspace_ne_of_cross3_ne_zero hcr⟩

public theorem fallbackDiwedgeT_feasible (mode : OutlierMode) (R B : List Point3) :
    IsFeasibleFor mode R.toFinset B.toFinset (fallbackDiwedgeT mode R B).ret.region := by
  unfold fallbackDiwedgeT
  simp only [TimeM.ret_bind]
  cases mode with
  | red =>
    simp only [TimeM.ret_pure, isFeasibleFor_red, blueOutliers_eq_zero_iff]
    intro b hb
    rw [List.mem_toFinset] at hb
    rw [DiwedgeClassifier.mem_region]
    have hz : inner ℝ (mkPoint3 0 0 1) b = b 2 := by rw [inner_point3]; simp
    have hx : inner ℝ (mkPoint3 1 0 0) b = b 0 := by rw [inner_point3]; simp
    left; simp only [hz, hx]
    exact ⟨coordMinT_le 2 B b hb, coordMinT_le 0 B b hb⟩
  | blue =>
    simp only [TimeM.ret_pure, isFeasibleFor_blue, redOutliers_eq_zero_iff]
    intro r hr hmem
    rw [List.mem_toFinset] at hr
    rw [DiwedgeClassifier.mem_interior_region] at hmem
    have hz : inner ℝ (mkPoint3 0 0 1) r = r 2 := by rw [inner_point3]; simp
    have hx : inner ℝ (mkPoint3 1 0 0) r = r 0 := by rw [inner_point3]; simp
    simp only [hz, hx] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := le_coordMaxT 2 R r hr; linarith
    · have := coordMinT_le 0 R r hr; linarith
  | both => simp

public theorem time_fallbackDiwedgeT_le (mode : OutlierMode) (R B : List Point3) :
    (fallbackDiwedgeT mode R B).time ≤ 4 * (R.length + B.length) + 5 := by
  unfold fallbackDiwedgeT
  simp only [TimeM.time_bind, TimeM.time_tick]
  have h1 := time_coordMinT_le 2 B
  have h2 := time_coordMinT_le 0 B
  have h3 := time_coordMaxT_le 2 R
  have h4 := time_coordMinT_le 0 R
  cases mode <;> simp only [TimeM.time_pure] <;> omega

/-- Collinear fallback pair of planes containing all of `P = R ++ B` whenever `P` is collinear,
with distinct closed halfspaces, constructed in `O(n)` ticks. -/
public noncomputable def collinearPlanesT (P : List Point3) : TimeM ℕ (Plane3 × Plane3) := by
  classical
  exact match P with
  | [] =>
    let e3 : Point3 := mkPoint3 0 0 1
    let e1 : Point3 := mkPoint3 1 0 0
    stepT 1 (⟨e3, 0, (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))⟩,
      ⟨e1, 0, (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inl one_ne_zero)⟩)
  | p₁ :: rest => do
    let p₂Opt ← foldlT (fun acc q ↦ stepT 1 (match acc with
      | some p => some p
      | none => if q ≠ p₁ then some q else none)) none rest
    TimeM.tick 1
    let d : Point3 := match p₂Opt with
      | some p₂ => if p₂ ≠ p₁ then p₂ - p₁ else mkPoint3 1 0 0
      | none => mkPoint3 1 0 0
    have hd : d ≠ 0 := by
      dsimp only [d]
      cases p₂Opt with
      | none => exact (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inl one_ne_zero)
      | some p₂ =>
        dsimp only
        split_ifs with hne
        · exact sub_ne_zero.mpr hne
        · exact (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inl one_ne_zero)
    let u₁ := orthoVec d
    let u₂ := cross3 d u₁
    pure (⟨u₁, inner ℝ u₁ p₁, orthoVec_ne_zero d⟩,
      ⟨u₂, inner ℝ u₂ p₁, cross3_orthoVec_ne_zero hd⟩)

public theorem collinearPlanesT_spec (P : List Point3) :
    let res := (collinearPlanesT P).ret
    res.1.closedHalfspace ≠ res.2.closedHalfspace ∧
    ((∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, cross3 (b - a) (c - a) = 0) →
      ∀ q ∈ P, q ∈ res.1.planeSet ∧ q ∈ res.2.planeSet) := by
  classical
  cases P with
  | nil =>
    simp only [collinearPlanesT, ret_stepT]
    refine ⟨closedHalfspace_ne_of_cross3_ne_zero ?_, fun _ q hq ↦ by simp at hq⟩
    intro h0
    have h1 := congr_arg (fun p : Point3 ↦ p 1) h0
    simp only [cross3_one, mkPoint3_zero, mkPoint3_two, PiLp.zero_apply] at h1
    norm_num at h1
  | cons p₁ rest =>
    unfold collinearPlanesT
    simp only [TimeM.ret_bind, ret_foldlT, ret_stepT, TimeM.ret_pure]
    let p₂Opt := rest.foldl (fun acc q ↦ match acc with
      | some p => some p
      | none => if q ≠ p₁ then some q else none) none
    have hfold_mem : ∀ (ys : List Point3) (init : Option Point3),
        (∀ a, init = some a → a ∈ rest ∧ a ≠ p₁) →
        (∀ x ∈ ys, x ∈ rest) →
        ∀ b, ys.foldl (fun acc q ↦ match acc with
          | some p => some p
          | none => if q ≠ p₁ then some q else none) init = some b →
          b ∈ rest ∧ b ≠ p₁ := by
      intro ys
      induction ys with
      | nil => intro init h _ b hb; exact h b hb
      | cons y ys ih =>
        intro init h hsub b hb
        simp only [List.foldl_cons] at hb
        apply ih _ _ (fun x hx ↦ hsub x (List.mem_cons_of_mem y hx)) b hb
        intro a ha
        cases init with
        | some p => exact h a ha
        | none =>
          split_ifs at ha with hne
          have hya : y = a := Option.some.inj ha
          rw [← hya]; exact ⟨hsub y List.mem_cons_self, hne⟩
    have hfold_none : ∀ (ys : List Point3),
        ys.foldl (fun acc q ↦ match acc with
          | some p => some p
          | none => if q ≠ p₁ then some q else none) none = none →
        ∀ q ∈ ys, q = p₁ := by
      intro ys
      induction ys with
      | nil => intro _ q hq; simp at hq
      | cons y ys ih =>
        intro h q hq
        simp only [List.foldl_cons] at h
        split_ifs at h with hne
        · exfalso
          have hsome : ∀ (zs : List Point3) (a : Point3),
              zs.foldl (fun acc q ↦ match acc with
                | some p => some p
                | none => if q ≠ p₁ then some q else none) (some a) = some a := by
            intro zs a; induction zs with | nil => rfl | cons _ _ ihz => exact ihz
          rw [hsome] at h; cases h
        · have hy : y = p₁ := not_not.mp hne
          subst hy
          rcases List.mem_cons.mp hq with rfl | hq'
          · rfl
          · exact ih h q hq'
    let d : Point3 := match p₂Opt with
      | some p₂ => if p₂ ≠ p₁ then p₂ - p₁ else mkPoint3 1 0 0
      | none => mkPoint3 1 0 0
    have hd : d ≠ 0 := by
      dsimp only [d]
      cases p₂Opt with
      | none => exact (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inl one_ne_zero)
      | some p₂ =>
        dsimp only
        split_ifs with hne
        · exact sub_ne_zero.mpr hne
        · exact (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inl one_ne_zero)
    refine ⟨closedHalfspace_ne_of_cross3_ne_zero ?_, ?_⟩
    · intro hcr
      have hsq := inner_cross3_self (orthoVec d) (cross3 d (orthoVec d))
      have hortho : inner ℝ (orthoVec d) (cross3 d (orthoVec d)) = 0 := by
        rw [real_inner_comm]; exact inner_cross3_right d (orthoVec d)
      rw [hcr, inner_zero_left, hortho, sq, mul_zero, sub_zero] at hsq
      have h1 : 0 < inner ℝ (orthoVec d) (orthoVec d) := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr (orthoVec_ne_zero d))
      have h2 : 0 < inner ℝ (cross3 d (orthoVec d)) (cross3 d (orthoVec d)) := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr (cross3_orthoVec_ne_zero hd))
      nlinarith
    · intro hcol q hq
      rw [Plane3.mem_planeSet, Plane3.mem_planeSet]
      change inner ℝ (orthoVec d) q = inner ℝ (orthoVec d) p₁ ∧
        inner ℝ (cross3 d (orthoVec d)) q = inner ℝ (cross3 d (orthoVec d)) p₁
      cases hp2 : p₂Opt with
      | none =>
        have hq1 : q = p₁ := by
          rcases List.mem_cons.mp hq with rfl | hq'
          · rfl
          · exact hfold_none rest hp2 q hq'
        subst hq1; exact ⟨rfl, rfl⟩
      | some p₂ =>
        have hp2_mem := (hfold_mem rest none (fun _ h ↦ by cases h) (fun _ h ↦ h) p₂ hp2).1
        have hp2_ne := (hfold_mem rest none (fun _ h ↦ by cases h) (fun _ h ↦ h) p₂ hp2).2
        have hcr0 : cross3 (p₂ - p₁) (q - p₁) = 0 :=
          hcol p₁ List.mem_cons_self p₂ (List.mem_cons_of_mem p₁ hp2_mem) q hq
        rw [cross3_eq_zero_iff] at hcr0
        rcases hcr0 with h0 | ⟨t, ht⟩
        · exact absurd h0 (sub_ne_zero.mpr hp2_ne)
        · have hq_eq : q = p₁ + t • (p₂ - p₁) := by rw [← ht]; abel
          have hd_eq : d = p₂ - p₁ := by simp [d, hp2, hp2_ne]
          have h1' : inner ℝ (orthoVec d) d = 0 := by rw [real_inner_comm]; exact inner_orthoVec d
          have h2' : inner ℝ (cross3 d (orthoVec d)) d = 0 := inner_cross3_left d (orthoVec d)
          constructor
          · rw [hq_eq, ← hd_eq, inner_add_right, real_inner_smul_right, h1', mul_zero, add_zero]
          · rw [hq_eq, ← hd_eq, inner_add_right, real_inner_smul_right, h2', mul_zero, add_zero]

public theorem time_collinearPlanesT_le (P : List Point3) :
    (collinearPlanesT P).time ≤ 2 * P.length + 2 := by
  classical
  cases P with
  | nil => simp [collinearPlanesT]
  | cons p₁ rest =>
    unfold collinearPlanesT
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons]
    have h := time_foldlT_le (fun acc q ↦ stepT 1 (match acc with
      | some p => some p
      | none => if q ≠ p₁ then some q else none)) 1 (fun _ _ ↦ by simp) none rest
    omega

/-! ## Candidate 3-Point Planes and Pre-Sorted Pencils -/

/-- Generate all `≤ 2 * P.length³` oriented planes through non-collinear triples of `P` in
`O(n³)` ticks. -/
public noncomputable def candPlanesT (P : List Point3) : TimeM ℕ (List Plane3) := by
  classical
  exact flatMapT (fun p₁ ↦
    flatMapT (fun p₂ ↦
      flatMapT (fun p₃ ↦
        if hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
          let h := planeOfThree p₁ p₂ p₃ hcr
          stepT 1 [h, h.neg]
        else
          stepT 1 []) P) P) P

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (K : ℕ)
    (hK : ∀ x, (f x).length ≤ K) : (xs.flatMap f).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := hK x; nlinarith

public theorem candPlanesT_length_le (P : List Point3) :
    (candPlanesT P).ret.length ≤ 2 * P.length ^ 3 := by
  classical
  unfold candPlanesT
  simp only [ret_flatMapT]
  have h1 : ∀ p₁ p₂ : Point3,
      (P.flatMap (fun p₃ ↦ (if hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
        stepT 1 [planeOfThree p₁ p₂ p₃ hcr, (planeOfThree p₁ p₂ p₃ hcr).neg]
        else stepT 1 []).ret)).length ≤ P.length * 2 :=
    fun p₁ p₂ ↦ length_flatMap_le P _ 2 (fun p₃ ↦ by split_ifs <;> simp)
  have h2 : ∀ p₁ : Point3,
      (P.flatMap (fun p₂ ↦ P.flatMap (fun p₃ ↦
        (if hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
          stepT 1 [planeOfThree p₁ p₂ p₃ hcr, (planeOfThree p₁ p₂ p₃ hcr).neg]
          else stepT 1 []).ret))).length ≤ P.length * (P.length * 2) :=
    fun p₁ ↦ length_flatMap_le P _ _ (h1 p₁)
  have h3 := length_flatMap_le P _ _ h2
  calc (P.flatMap _).length ≤ P.length * (P.length * (P.length * 2)) := h3
    _ = 2 * P.length ^ 3 := by ring

public theorem time_candPlanesT_le (P : List Point3) :
    (candPlanesT P).time ≤ 10 * P.length ^ 3 + 10 := by
  classical
  unfold candPlanesT
  have h3t : ∀ p₁ p₂,
      (flatMapT (fun p₃ ↦ if hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
        stepT 1 [planeOfThree p₁ p₂ p₃ hcr, (planeOfThree p₁ p₂ p₃ hcr).neg]
        else stepT 1 []) P).time ≤ 4 * P.length + 1 := by
    intro p₁ p₂
    have h := time_flatMapT_le (fun p₃ ↦ if hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
        stepT 1 [planeOfThree p₁ p₂ p₃ hcr, (planeOfThree p₁ p₂ p₃ hcr).neg]
        else stepT 1 []) 1 2
      (fun p₃ ↦ by split_ifs <;> simp) (fun p₃ ↦ by split_ifs <;> simp) P
    linarith
  have h3l : ∀ p₁ p₂,
      (flatMapT (fun p₃ ↦ if hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
        stepT 1 [planeOfThree p₁ p₂ p₃ hcr, (planeOfThree p₁ p₂ p₃ hcr).neg]
        else stepT 1 []) P).ret.length ≤ 2 * P.length := by
    intro p₁ p₂; rw [ret_flatMapT]
    have h := length_flatMap_le P (fun p₃ ↦ (if hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
        stepT 1 [planeOfThree p₁ p₂ p₃ hcr, (planeOfThree p₁ p₂ p₃ hcr).neg]
        else stepT 1 []).ret) 2 (fun p₃ ↦ by split_ifs <;> simp)
    linarith
  have h2t : ∀ p₁,
      (flatMapT (fun p₂ ↦ flatMapT (fun p₃ ↦ if hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
        stepT 1 [planeOfThree p₁ p₂ p₃ hcr, (planeOfThree p₁ p₂ p₃ hcr).neg]
        else stepT 1 []) P) P).time ≤ 6 * P.length ^ 2 + 2 * P.length + 1 := by
    intro p₁
    have h := time_flatMapT_le _ (4 * P.length + 1) (2 * P.length) (h3t p₁) (h3l p₁) P
    nlinarith
  have h2l : ∀ p₁,
      (flatMapT (fun p₂ ↦ flatMapT (fun p₃ ↦ if hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
        stepT 1 [planeOfThree p₁ p₂ p₃ hcr, (planeOfThree p₁ p₂ p₃ hcr).neg]
        else stepT 1 []) P) P).ret.length ≤ 2 * P.length ^ 2 := by
    intro p₁; rw [ret_flatMapT]
    have h := length_flatMap_le P _ (2 * P.length) (h3l p₁)
    nlinarith
  have h1 := time_flatMapT_le _ (6 * P.length ^ 2 + 2 * P.length + 1) (2 * P.length ^ 2) h2t h2l P
  have hsq : P.length ^ 2 ≤ P.length ^ 3 + 1 := by
    cases h : P.length with
    | zero => norm_num
    | succ k => exact (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 3)).trans (Nat.le_succ _)
  have hlin : P.length ≤ P.length ^ 3 + 1 := by
    cases h : P.length with
    | zero => norm_num
    | succ k => exact (Nat.le_self_pow (by omega : 3 ≠ 0) (k + 1)).trans (Nat.le_succ _)
  nlinarith

public theorem mem_candPlanesT_of_three {P : List Point3} {p₁ p₂ p₃ : Point3}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp₃ : p₃ ∈ P)
    (hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0) :
    planeOfThree p₁ p₂ p₃ hcr ∈ (candPlanesT P).ret ∧
    (planeOfThree p₁ p₂ p₃ hcr).neg ∈ (candPlanesT P).ret := by
  classical
  unfold candPlanesT
  simp only [ret_flatMapT, List.mem_flatMap]
  constructor
  · exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, by simp [hcr]⟩
  · exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, by simp [hcr]⟩

/-- A moving event along a pencil `(p₁, u, v)`: crossing time `t`, color `isRed`, point `q`, and
sign flag `bpos = (0 < ⟪v, q - p₁⟫)`. -/
public structure PencilEvent where
  /-- Crossing parameter `t = -⟪u, q - p₁⟫ / ⟪v, q - p₁⟫`. -/
  t : ℝ
  /-- `true` if `q` comes from `R`, `false` if `q` comes from `B`. -/
  isRed : Bool
  /-- The 3D point `q`. -/
  q : Point3
  /-- `true` iff `0 < ⟪v, q - p₁⟫`. -/
  bpos : Bool

/-- Precomputed pencil data for an ordered distinct pair `(p₁, p₂)`: orthogonal basis `(u, v)`,
constant (`β = 0`) points, and time-sorted moving events (`β ≠ 0`). -/
public structure PencilData where
  /-- Anchor point `p₁`. -/
  p₁ : Point3
  /-- Second point `p₂ ≠ p₁`. -/
  p₂ : Point3
  /-- First orthogonal normal `u = orthoVec (p₂ - p₁)`. -/
  u : Point3
  /-- Second orthogonal normal `v = cross3 (p₂ - p₁) u`. -/
  v : Point3
  /-- Proof `u ≠ 0`. -/
  hu : u ≠ 0
  /-- Proof `v ≠ 0`. -/
  hv : v ≠ 0
  /-- Proof `⟪u, v⟫ = 0`. -/
  huv : inner ℝ u v = 0
  /-- Constant points `(isRed, q, α)` with `⟪v, q - p₁⟫ = 0`. -/
  constPts : List (Bool × Point3 × ℝ)
  /-- Time-sorted moving events with `⟪v, q - p₁⟫ ≠ 0`. -/
  events : List PencilEvent

/-- Build pre-sorted `PencilData` for one ordered distinct pair `(p₁, p₂)` in `O(n log n)` ticks. -/
public noncomputable def buildPencilT (pts : List (Bool × Point3)) (arr : Array (Bool × Point3))
    (p₁ p₂ : Point3) (hne : p₁ ≠ p₂) : TimeM ℕ PencilData := by
  classical
  let d := p₂ - p₁
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  let u := orthoVec d
  let v := cross3 d u
  have hu : u ≠ 0 := orthoVec_ne_zero d
  have hv : v ≠ 0 := cross3_orthoVec_ne_zero hd
  have huv : inner ℝ u v = 0 := by rw [real_inner_comm]; exact inner_cross3_right d u
  exact do
    let indexed := pts.zipIdx
    let split ← foldlT (fun (acc : List (Bool × Point3 × ℝ) × List (ℝ ×ₗ ℕ))
        (item : (Bool × Point3) × ℕ) ↦
      let isRed := item.1.1
      let q := item.1.2
      let idx := item.2
      let α := inner ℝ u (q - p₁)
      let β := inner ℝ v (q - p₁)
      if β = 0 then
        stepT 1 ((isRed, q, α) :: acc.1, acc.2)
      else
        stepT 1 (acc.1, toLex (-α / β, idx) :: acc.2)) ([], []) indexed
    let sortedKeys ← mergeSortLexT split.2
    let evs ← mapT (fun (k : ℝ ×ₗ ℕ) ↦
      let t := (ofLex k).1
      let idx := (ofLex k).2
      let pq := arr.getD idx (false, 0)
      let β := inner ℝ v (pq.2 - p₁)
      stepT 1 ({ t := t, isRed := pq.1, q := pq.2, bpos := decide (0 < β) } : PencilEvent))
      sortedKeys
    pure { p₁ := p₁, p₂ := p₂, u := u, v := v, hu := hu, hv := hv, huv := huv,
           constPts := split.1, events := evs }

/-- Well-formedness predicate for a precomputed `PencilData` relative to `pts`. -/
public def PencilData.Valid (pts : List (Bool × Point3)) (pd : PencilData) : Prop :=
  pd.p₁ ≠ pd.p₂ ∧
  pd.u = orthoVec (pd.p₂ - pd.p₁) ∧
  pd.v = cross3 (pd.p₂ - pd.p₁) (orthoVec (pd.p₂ - pd.p₁)) ∧
  pd.events.Pairwise (fun a b ↦ a.t ≤ b.t) ∧
  pd.constPts.length + pd.events.length = pts.length ∧
  (pd.constPts.map (fun x ↦ (x.1, x.2.1)) ++ pd.events.map (fun e ↦ (e.isRed, e.q))).Perm pts ∧
  (∀ x ∈ pd.constPts, inner ℝ pd.v (x.2.1 - pd.p₁) = 0 ∧ x.2.2 = inner ℝ pd.u (x.2.1 - pd.p₁)) ∧
  (∀ e ∈ pd.events,
    inner ℝ pd.v (e.q - pd.p₁) ≠ 0 ∧
    (e.bpos = true ↔ 0 < inner ℝ pd.v (e.q - pd.p₁)) ∧
    e.t = -inner ℝ pd.u (e.q - pd.p₁) / inner ℝ pd.v (e.q - pd.p₁))

public theorem PencilData.valid_iff {pts : List (Bool × Point3)} {pd : PencilData} :
    pd.Valid pts ↔
      pd.p₁ ≠ pd.p₂ ∧
      pd.u = orthoVec (pd.p₂ - pd.p₁) ∧
      pd.v = cross3 (pd.p₂ - pd.p₁) (orthoVec (pd.p₂ - pd.p₁)) ∧
      pd.events.Pairwise (fun a b ↦ a.t ≤ b.t) ∧
      pd.constPts.length + pd.events.length = pts.length ∧
      (pd.constPts.map (fun x ↦ (x.1, x.2.1)) ++ pd.events.map (fun e ↦ (e.isRed, e.q))).Perm pts ∧
      (∀ x ∈ pd.constPts, inner ℝ pd.v (x.2.1 - pd.p₁) = 0 ∧ x.2.2 = inner ℝ pd.u (x.2.1 - pd.p₁)) ∧
      (∀ e ∈ pd.events,
        inner ℝ pd.v (e.q - pd.p₁) ≠ 0 ∧
        (e.bpos = true ↔ 0 < inner ℝ pd.v (e.q - pd.p₁)) ∧
        e.t = -inner ℝ pd.u (e.q - pd.p₁) / inner ℝ pd.v (e.q - pd.p₁)) := by rfl

public theorem buildPencilT_valid (pts : List (Bool × Point3))
    (p₁ p₂ : Point3) (hne : p₁ ≠ p₂) :
    let pd := (buildPencilT pts pts.toArray p₁ p₂ hne).ret
    pd.p₁ = p₁ ∧ pd.p₂ = p₂ ∧ pd.Valid pts := by
  classical
  unfold buildPencilT PencilData.Valid
  simp only [TimeM.ret_bind, ret_foldlT, ret_mapT, ret_stepT, TimeM.ret_pure]
  let d := p₂ - p₁
  let u := orthoVec d
  let v := cross3 d u
  let stepFn : (List (Bool × Point3 × ℝ) × List (ℝ ×ₗ ℕ)) → (Bool × Point3) × ℕ →
      List (Bool × Point3 × ℝ) × List (ℝ ×ₗ ℕ) := fun acc item ↦
    if inner ℝ v (item.1.2 - p₁) = 0 then
      ((item.1.1, item.1.2, inner ℝ u (item.1.2 - p₁)) :: acc.1, acc.2)
    else
      (acc.1, toLex (-inner ℝ u (item.1.2 - p₁) / inner ℝ v (item.1.2 - p₁), item.2) :: acc.2)
  let split := pts.zipIdx.foldl stepFn ([], [])
  have hfold_inv : ∀ (zs : List ((Bool × Point3) × ℕ))
      (init : List (Bool × Point3 × ℝ) × List (ℝ ×ₗ ℕ)),
      (∀ item ∈ zs, pts.toArray.getD item.2 (false, 0) = item.1) →
      (∀ x ∈ init.1, inner ℝ v (x.2.1 - p₁) = 0 ∧ x.2.2 = inner ℝ u (x.2.1 - p₁)) →
      (∀ k ∈ init.2,
        let pq := pts.toArray.getD (ofLex k).2 (false, 0)
        inner ℝ v (pq.2 - p₁) ≠ 0 ∧
        (ofLex k).1 = -inner ℝ u (pq.2 - p₁) / inner ℝ v (pq.2 - p₁)) →
      let res := zs.foldl stepFn init
      (res.1.map (fun x ↦ (x.1, x.2.1)) ++
        res.2.map (fun k ↦ pts.toArray.getD (ofLex k).2 (false, 0))).Perm
        (init.1.map (fun x ↦ (x.1, x.2.1)) ++
          init.2.map (fun k ↦ pts.toArray.getD (ofLex k).2 (false, 0)) ++
          zs.map Prod.fst) ∧
      (∀ x ∈ res.1, inner ℝ v (x.2.1 - p₁) = 0 ∧ x.2.2 = inner ℝ u (x.2.1 - p₁)) ∧
      (∀ k ∈ res.2,
        let pq := pts.toArray.getD (ofLex k).2 (false, 0)
        inner ℝ v (pq.2 - p₁) ≠ 0 ∧
        (ofLex k).1 = -inner ℝ u (pq.2 - p₁) / inner ℝ v (pq.2 - p₁)) := by
    intro zs
    induction zs with
    | nil =>
      intro init _ h1 h2
      simp only [List.foldl_nil, List.map_nil, List.append_nil]
      exact ⟨List.Perm.refl _, h1, h2⟩
    | cons z zs ih =>
      intro init hz h1 h2
      simp only [List.foldl_cons]
      have hz0 : pts.toArray.getD z.2 (false, 0) = z.1 := hz z List.mem_cons_self
      have hzs : ∀ item ∈ zs, pts.toArray.getD item.2 (false, 0) = item.1 :=
        fun item hi ↦ hz item (List.mem_cons_of_mem z hi)
      by_cases hβ : inner ℝ v (z.1.2 - p₁) = 0
      · have hstep : stepFn init z =
            ((z.1.1, z.1.2, inner ℝ u (z.1.2 - p₁)) :: init.1, init.2) := by
          simp [stepFn, hβ]
        rw [hstep]
        have h1' : ∀ x ∈ (z.1.1, z.1.2, inner ℝ u (z.1.2 - p₁)) :: init.1,
            inner ℝ v (x.2.1 - p₁) = 0 ∧ x.2.2 = inner ℝ u (x.2.1 - p₁) := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hβ, rfl⟩
          · exact h1 x hx'
        rcases ih ((z.1.1, z.1.2, inner ℝ u (z.1.2 - p₁)) :: init.1, init.2) hzs h1' h2 with
          ⟨hperm, hr1, hr2⟩
        refine ⟨hperm.trans ?_, hr1, hr2⟩
        simp only [List.map_cons, List.cons_append]
        have hperm1 : (z.1.1, z.1.2) = z.1 := Prod.eta z.1
        rw [hperm1]
        have hswap := List.perm_middle (a := z.1)
          (l₁ := init.1.map (fun x ↦ (x.1, x.2.1)) ++
            init.2.map (fun k ↦ pts.toArray.getD (ofLex k).2 (false, 0)))
          (l₂ := zs.map Prod.fst)
        simpa [List.append_assoc] using hswap.symm
      · have hstep : stepFn init z = (init.1,
            toLex (-inner ℝ u (z.1.2 - p₁) / inner ℝ v (z.1.2 - p₁), z.2) :: init.2) := by
          simp [stepFn, hβ]
        rw [hstep]
        have h2' : ∀ k ∈ toLex (-inner ℝ u (z.1.2 - p₁) / inner ℝ v (z.1.2 - p₁), z.2) :: init.2,
            let pq := pts.toArray.getD (ofLex k).2 (false, 0)
            inner ℝ v (pq.2 - p₁) ≠ 0 ∧
            (ofLex k).1 = -inner ℝ u (pq.2 - p₁) / inner ℝ v (pq.2 - p₁) := by
          intro k hk; rcases List.mem_cons.mp hk with rfl | hk'
          · simp only [ofLex_toLex, hz0]; exact ⟨hβ, trivial⟩
          · exact h2 k hk'
        rcases ih (init.1, toLex (-inner ℝ u (z.1.2 - p₁) / inner ℝ v (z.1.2 - p₁), z.2) :: init.2)
            hzs h1 h2' with ⟨hperm, hr1, hr2⟩
        refine ⟨hperm.trans ?_, hr1, hr2⟩
        simp only [List.map_cons, ofLex_toLex, hz0]
        have h1' : (init.1.map (fun x ↦ (x.1, x.2.1)) ++
            z.1 :: init.2.map (fun k ↦ pts.toArray.getD (ofLex k).2 (false, 0))).Perm
            (z.1 :: (init.1.map (fun x ↦ (x.1, x.2.1)) ++
              init.2.map (fun k ↦ pts.toArray.getD (ofLex k).2 (false, 0)))) :=
          List.perm_middle
        have h2'' := h1'.append_right (zs.map Prod.fst)
        have h3' := (List.perm_middle (a := z.1)
          (l₁ := init.1.map (fun x ↦ (x.1, x.2.1)) ++
            init.2.map (fun k ↦ pts.toArray.getD (ofLex k).2 (false, 0)))
          (l₂ := zs.map Prod.fst)).symm
        simpa [List.append_assoc] using h2''.trans h3'
  have hzip_arr : ∀ item ∈ pts.zipIdx, pts.toArray.getD item.2 (false, 0) = item.1 := by
    intro item hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
    have hi_pts : i < pts.length := by simpa [List.length_zipIdx] using hi
    have hitem : item = (pts[i], i) := by
      rw [← heq, List.getElem_zipIdx]; simp
    rw [hitem]
    simp [Array.getD, hi_pts]
  have hfold_res := hfold_inv pts.zipIdx ([], []) hzip_arr (by simp) (by simp)
  have hzip_fst : pts.zipIdx.map Prod.fst = pts := by
    suffices h : ∀ (xs : List (Bool × Point3)) (k : ℕ), (xs.zipIdx k).map Prod.fst = xs from h pts 0
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro k; simp [List.zipIdx_cons, ih]
  have hsort_pw := mergeSortLexT_sorted split.2
  have hsort_perm := mergeSortLexT_perm split.2
  have hsplit_eq : (pts.zipIdx.foldl (fun acc item ↦
      (if inner ℝ v (item.1.2 - p₁) = 0 then
        stepT 1 ((item.1.1, item.1.2, inner ℝ u (item.1.2 - p₁)) :: acc.1, acc.2)
      else
        stepT 1 (acc.1, toLex (-inner ℝ u (item.1.2 - p₁) /
          inner ℝ v (item.1.2 - p₁), item.2) :: acc.2)).ret) ([], [])) = split := by
    congr 1; funext acc item; by_cases h : inner ℝ v (item.1.2 - p₁) = 0 <;> simp [stepFn, h]
  rw [hsplit_eq]
  have hperm_main : (split.1.map (fun x ↦ (x.1, x.2.1)) ++
      ((mergeSortLexT split.2).ret.map (fun k ↦
        ({ t := (ofLex k).1, isRed := (pts.toArray.getD (ofLex k).2 (false, 0)).1,
           q := (pts.toArray.getD (ofLex k).2 (false, 0)).2,
           bpos := decide (0 < inner ℝ v ((pts.toArray.getD (ofLex k).2 (false, 0)).2 - p₁)) } :
          PencilEvent))).map (fun e ↦ (e.isRed, e.q))).Perm pts := by
    have hmap2 : ((mergeSortLexT split.2).ret.map (fun k ↦
        ({ t := (ofLex k).1, isRed := (pts.toArray.getD (ofLex k).2 (false, 0)).1,
           q := (pts.toArray.getD (ofLex k).2 (false, 0)).2,
           bpos := decide (0 < inner ℝ v ((pts.toArray.getD (ofLex k).2 (false, 0)).2 - p₁)) } :
          PencilEvent))).map (fun e ↦ (e.isRed, e.q)) =
        (mergeSortLexT split.2).ret.map (fun k ↦ pts.toArray.getD (ofLex k).2 (false, 0)) := by
      rw [List.map_map]; congr 1
    rw [hmap2]
    have h1 := (List.Perm.refl (split.1.map (fun x ↦ (x.1, x.2.1)))).append
      (hsort_perm.map (fun k ↦ pts.toArray.getD (ofLex k).2 (false, 0)))
    have h2 := hfold_res.1
    simp only [List.map_nil, List.nil_append, hzip_fst] at h2
    exact h1.trans h2
  refine ⟨trivial, trivial, hne, trivial, trivial, ?_, ?_, hperm_main, hfold_res.2.1, ?_⟩
  · rw [List.pairwise_map]
    exact hsort_pw.imp (fun {x y} hxy ↦ by
      have := Prod.Lex.le_iff.mp hxy
      rcases this with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le)
  · have hlen := hperm_main.length_eq
    simp only [List.length_append, List.length_map] at hlen ⊢
    exact hlen
  · intro e he
    rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
    have hk' := hsort_perm.mem_iff.mp hk
    have h2 := hfold_res.2.2 k hk'
    exact ⟨h2.1, decide_eq_true_iff, h2.2⟩

public theorem time_buildPencilT_le (pts : List (Bool × Point3)) (arr : Array (Bool × Point3))
    (p₁ p₂ : Point3) (hne : p₁ ≠ p₂) :
    (buildPencilT pts arr p₁ p₂ hne).time ≤
      pts.length * Nat.clog 2 pts.length + 4 * pts.length + 3 := by
  classical
  unfold buildPencilT
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  let fSplit : (List (Bool × Point3 × ℝ) × List (ℝ ×ₗ ℕ)) → ((Bool × Point3) × ℕ) →
      TimeM ℕ (List (Bool × Point3 × ℝ) × List (ℝ ×ₗ ℕ)) := fun acc item ↦
    if inner ℝ (cross3 (p₂ - p₁) (orthoVec (p₂ - p₁))) (item.1.2 - p₁) = 0 then
      stepT 1 ((item.1.1, item.1.2, inner ℝ (orthoVec (p₂ - p₁)) (item.1.2 - p₁)) :: acc.1, acc.2)
    else
      stepT 1 (acc.1, toLex (-inner ℝ (orthoVec (p₂ - p₁)) (item.1.2 - p₁) /
        inner ℝ (cross3 (p₂ - p₁) (orthoVec (p₂ - p₁))) (item.1.2 - p₁), item.2) :: acc.2)
  have hsplit_t := time_foldlT_le fSplit 1 (fun _ _ ↦ by dsimp only [fSplit]; split_ifs <;> simp)
    ([], []) pts.zipIdx
  have hsplit_len : ∀ (zs : List ((Bool × Point3) × ℕ))
      (init : List (Bool × Point3 × ℝ) × List (ℝ ×ₗ ℕ)),
      (zs.foldl (fun acc item ↦ (fSplit acc item).ret) init).2.length ≤
        init.2.length + zs.length := by
    intro zs; induction zs with
    | nil => intro init; simp
    | cons z zs ih =>
      intro init; simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (fSplit init z).ret
      have h2 : (fSplit init z).ret.2.length ≤ init.2.length + 1 := by
        dsimp only [fSplit]; split_ifs <;> simp
      omega
  have hL : (foldlT fSplit ([], []) pts.zipIdx).ret.2.length ≤ pts.length := by
    rw [ret_foldlT]
    have := hsplit_len pts.zipIdx ([], [])
    simpa [List.length_zipIdx] using this
  have hsort_t := time_mergeSortLexT_le (foldlT fSplit ([], []) pts.zipIdx).ret.2
  have hclog_mono : ∀ {a b : ℕ}, a ≤ b → a * Nat.clog 2 a ≤ b * Nat.clog 2 b :=
    fun hab ↦ Nat.mul_le_mul hab (Nat.clog_mono_right 2 hab)
  have hsort_t' := hsort_t.trans (hclog_mono hL)
  have hmap_t := time_mapT_le (fun (k : ℝ ×ₗ ℕ) ↦
    stepT 1 (PencilEvent.mk (ofLex k).1 (arr.getD (ofLex k).2 (false, 0)).1
      (arr.getD (ofLex k).2 (false, 0)).2
      (decide (0 < inner ℝ (cross3 (p₂ - p₁) (orthoVec (p₂ - p₁)))
        ((arr.getD (ofLex k).2 (false, 0)).2 - p₁)))))
    1 (fun _ ↦ by simp) (mergeSortLexT (foldlT fSplit ([], []) pts.zipIdx).ret.2).ret
  rw [mergeSortLexT_length] at hmap_t
  rw [List.length_zipIdx] at hsplit_t
  change (foldlT fSplit ([], []) pts.zipIdx).time +
    ((mergeSortLexT (foldlT fSplit ([], []) pts.zipIdx).ret.2).time +
      (mapT _ (mergeSortLexT (foldlT fSplit ([], []) pts.zipIdx).ret.2).ret).time) ≤ _
  omega

/-- Precompute all `≤ n²` sorted pencils once at the start in `O(n³ log n)` ticks. -/
public noncomputable def buildAllPencilsT (P : List Point3) (pts : List (Bool × Point3))
    (arr : Array (Bool × Point3)) : TimeM ℕ (List PencilData) := by
  classical
  exact flatMapT (fun p₁ ↦
    flatMapT (fun p₂ ↦
      if hne : p₁ ≠ p₂ then do
        let pd ← buildPencilT pts arr p₁ p₂ hne
        pure [pd]
      else
        stepT 1 []) P) P

public theorem buildAllPencilsT_spec (P : List Point3) (pts : List (Bool × Point3)) :
    let res := (buildAllPencilsT P pts pts.toArray).ret
    res.length ≤ P.length ^ 2 ∧
    (∀ pd ∈ res, pd.Valid pts) ∧
    (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∃ pd ∈ res, pd.p₁ = p₁ ∧ pd.p₂ = p₂) := by
  classical
  unfold buildAllPencilsT
  simp only [ret_flatMapT]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ p₁,
        (P.flatMap (fun p₂ ↦ (if hne : p₁ ≠ p₂ then do
          let pd ← buildPencilT pts pts.toArray p₁ p₂ hne; pure [pd]
          else stepT 1 []).ret)).length ≤ P.length * 1 :=
      fun p₁ ↦ length_flatMap_le P _ 1 (fun p₂ ↦ by split_ifs <;> simp)
    have h2 := length_flatMap_le P _ (P.length * 1) h1
    nlinarith
  · intro pd hpd
    rw [List.mem_flatMap] at hpd
    rcases hpd with ⟨p₁, _, hpd1⟩
    rw [List.mem_flatMap] at hpd1
    rcases hpd1 with ⟨p₂, _, hpd2⟩
    split_ifs at hpd2 with hne
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton] at hpd2
      subst hpd2
      exact (buildPencilT_valid pts p₁ p₂ hne).2.2
    · simp at hpd2
  · intro p₁ hp₁ p₂ hp₂ hne
    refine ⟨(buildPencilT pts pts.toArray p₁ p₂ hne).ret, ?_,
      (buildPencilT_valid pts p₁ p₂ hne).1, (buildPencilT_valid pts p₁ p₂ hne).2.1⟩
    rw [List.mem_flatMap]
    exact ⟨p₁, hp₁, List.mem_flatMap.mpr ⟨p₂, hp₂, by simp [hne]⟩⟩

public theorem time_buildAllPencilsT_le (P : List Point3) (pts : List (Bool × Point3))
    (arr : Array (Bool × Point3)) (hlen : pts.length = P.length) :
    (buildAllPencilsT P pts arr).time ≤ 10 * P.length ^ 4 + 10 := by
  classical
  unfold buildAllPencilsT
  have hclog_le : ∀ n : ℕ, Nat.clog 2 n ≤ n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hne
    · simp
    · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hbp : ∀ p₁ p₂ (hne : p₁ ≠ p₂),
      (buildPencilT pts arr p₁ p₂ hne).time ≤ P.length ^ 2 + 4 * P.length + 3 := by
    intro p₁ p₂ hne
    have h := time_buildPencilT_le pts arr p₁ p₂ hne
    rw [hlen] at h
    have hmul : P.length * Nat.clog 2 P.length ≤ P.length * P.length :=
      Nat.mul_le_mul_left _ (hclog_le P.length)
    nlinarith
  have hinner_t : ∀ p₁,
      (flatMapT (fun p₂ ↦ if hne : p₁ ≠ p₂ then do
        let pd ← buildPencilT pts arr p₁ p₂ hne; pure [pd]
        else stepT 1 []) P).time ≤ P.length * (P.length ^ 2 + 4 * P.length + 5) + 1 := by
    intro p₁
    have h := time_flatMapT_le (fun p₂ ↦ if hne : p₁ ≠ p₂ then do
        let pd ← buildPencilT pts arr p₁ p₂ hne; pure [pd]
        else stepT 1 []) (P.length ^ 2 + 4 * P.length + 3) 1
      (fun p₂ ↦ by
        split_ifs with hne
        · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]; exact hbp p₁ p₂ hne
        · simp)
      (fun p₂ ↦ by split_ifs <;> simp) P
    nlinarith
  have hinner_l : ∀ p₁,
      (flatMapT (fun p₂ ↦ if hne : p₁ ≠ p₂ then do
        let pd ← buildPencilT pts arr p₁ p₂ hne; pure [pd]
        else stepT 1 []) P).ret.length ≤ P.length := by
    intro p₁; rw [ret_flatMapT]
    have h := length_flatMap_le P (fun p₂ ↦ (if hne : p₁ ≠ p₂ then do
        let pd ← buildPencilT pts arr p₁ p₂ hne; pure [pd]
        else stepT 1 []).ret) 1 (fun p₂ ↦ by split_ifs <;> simp)
    omega
  have houter := time_flatMapT_le _
    (P.length * (P.length ^ 2 + 4 * P.length + 5) + 1) P.length hinner_t hinner_l P
  have hp1 : P.length ≤ P.length ^ 4 + 1 := by
    cases h : P.length with
    | zero => norm_num
    | succ k => exact (Nat.le_self_pow (by omega : 4 ≠ 0) (k + 1)).trans (Nat.le_succ _)
  have hp2 : P.length ^ 2 ≤ P.length ^ 4 + 1 := by
    cases h : P.length with
    | zero => norm_num
    | succ k => exact (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 4)).trans (Nat.le_succ _)
  have hp3 : P.length ^ 3 ≤ P.length ^ 4 + 1 := by
    cases h : P.length with
    | zero => norm_num
    | succ k => exact (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 4)).trans (Nat.le_succ _)
  nlinarith

end Papers.arxiv_2607_19754
