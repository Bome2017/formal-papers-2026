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

/-!
# Optimal Classifier Characterizations and Counterexamples (Section 3)

This module formalizes the counterexamples and sharp repairs for Lemmas 3.1, 3.3, and 3.4 of
Nuntasombat, Phetmak, and Fakcharoenphol, *Robust Bichromatic Classification in 3D Using Planes and
Slices* (`arXiv:2607.19754`, `main.tex:697-750`).

## Main results

- `not_lemma_3_1_literal`, `not_lemma_3_1_exclusive_or`, `not_lemma_3_3_literal`,
  `not_lemma_3_4_literal`: explicit counterexamples under standard Lean axioms showing where the
  literal statements of Lemmas 3.1, 3.3, and 3.4 fail.
- `lemma_3_4_repaired_red_cell`: sharp repair of Lemma 3.4 (`lem:red_cell`, `main.tex:740-743`)
  handling both bounded and unbounded cells of `A(R*)`.
- `lemma_3_1_repaired_canonical_slice`: sharp repair of Lemma 3.1 (`lem:3pointsforslice`,
  `main.tex:697-704`) proving that any optimal slice can be tightened into a degenerate 3-point
  plane, a non-collinear `(3, 1)` slice, or a linearly independent `(2, 2)` slice.
-/

public section

namespace Papers.arxiv_2607_19754

/-! ## Counterexamples to Literal Lemmas 3.1, 3.3, and 3.4 -/

/-- Standard 3D simplex vertices `(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)`. -/
public noncomputable def tetraBlue : Finset Point3 :=
  {mkPoint3 0 0 0, mkPoint3 1 0 0, mkPoint3 0 1 0, mkPoint3 0 0 1}

/-- The interior centroid `(1/4, 1/4, 1/4)` of `tetraBlue`. -/
public noncomputable def tetraCenterRed : Finset Point3 :=
  {mkPoint3 (1 / 4) (1 / 4) (1 / 4)}

/-- Any halfspace containing all four vertices of `tetraBlue` contains `(1/4, 1/4, 1/4)` in its
open halfspace. -/
private theorem tetraCenter_mem_openHalfspace_of_subset {h : Plane3}
    (hB : ∀ b ∈ tetraBlue, b ∈ h.closedHalfspace) :
    mkPoint3 (1 / 4) (1 / 4) (1 / 4) ∈ h.openHalfspace := by
  have h0 := hB (mkPoint3 0 0 0) (by simp [tetraBlue])
  have h1 := hB (mkPoint3 1 0 0) (by simp [tetraBlue])
  have h2 := hB (mkPoint3 0 1 0) (by simp [tetraBlue])
  have h3 := hB (mkPoint3 0 0 1) (by simp [tetraBlue])
  simp only [Plane3.mem_closedHalfspace, inner_point3, mkPoint3_zero, mkPoint3_one,
    mkPoint3_two] at h0 h1 h2 h3
  rw [Plane3.mem_openHalfspace, inner_point3]
  simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two]
  have hne : h.normal 0 ≠ 0 ∨ h.normal 1 ≠ 0 ∨ h.normal 2 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h.normal_ne_zero
    apply point3_ext <;> simp [hc.1, hc.2.1, hc.2.2]
  have hle : h.offset ≤ h.normal 0 * (1 / 4) + h.normal 1 * (1 / 4) + h.normal 2 * (1 / 4) := by
    linarith
  by_contra hnotlt
  have heq : h.offset = h.normal 0 * (1 / 4) + h.normal 1 * (1 / 4) + h.normal 2 * (1 / 4) := by
    linarith
  have he0 : h.offset = 0 := by linarith
  have he1 : h.normal 0 = 0 := by linarith
  have he2 : h.normal 1 = 0 := by linarith
  have he3 : h.normal 2 = 0 := by linarith
  rcases hne with h' | h' | h'
  · exact h' he1
  · exact h' he2
  · exact h' he3

private theorem disjoint_tetraCenterRed_tetraBlue : Disjoint tetraCenterRed tetraBlue := by
  rw [Finset.disjoint_left]
  intro x hxR hxB
  simp only [tetraCenterRed, Finset.mem_singleton] at hxR
  rw [hxR] at hxB
  simp only [tetraBlue, Finset.mem_insert, Finset.mem_singleton] at hxB
  rcases hxB with h | h | h | h <;>
    (have := congr_arg (fun p : Point3 ↦ p 0) h
     simp only [mkPoint3_zero] at this
     norm_num at this)

/-- **Counterexample to literal Lemma 3.1** (`lem:3pointsforslice`, `main.tex:697-704`):
when minimizing red outliers (`k_B = 0`) on `B = tetraBlue` and `R = tetraCenterRed`, an optimal
slice exists, yet NO optimal (indeed, no feasible) slice has either bounding plane intersecting
any red point. -/
public theorem not_lemma_3_1_literal :
    ∃ (R B : Finset Point3) (s : SliceClassifier),
      R.Nonempty ∧ B.Nonempty ∧ Disjoint R B ∧
      IsOptimalClassifier SliceClassifier.region .red R B s ∧
      ∀ s' : SliceClassifier,
        IsOptimalClassifier SliceClassifier.region .red R B s' →
        (∀ r ∈ R, r ∉ s'.lowerPlane.planeSet ∧ r ∉ s'.upperPlane.planeSet) := by
  let s₀ : SliceClassifier :=
    ⟨mkPoint3 0 0 1, 0, 1, by norm_num,
      (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))⟩
  have hs₀_feas : IsFeasibleFor .red tetraCenterRed tetraBlue s₀.region := by
    rw [isFeasibleFor_red, blueOutliers_eq_zero_iff]
    intro b hb
    simp only [tetraBlue, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;>
      (simp only [SliceClassifier.mem_region, s₀, inner_mkPoint3]; norm_num)
  have hall_one : ∀ s' : SliceClassifier,
      IsFeasibleFor .red tetraCenterRed tetraBlue s'.region →
      redOutliers tetraCenterRed s'.region = 1 := by
    intro s' hs'
    rw [isFeasibleFor_red, blueOutliers_eq_zero_iff] at hs'
    have hlow := tetraCenter_mem_openHalfspace_of_subset (h := s'.lowerPlane) (fun b hb ↦ by
      have hreg := SliceClassifier.mem_region.mp (hs' b hb)
      rw [Plane3.mem_closedHalfspace, SliceClassifier.lowerPlane_normal,
        SliceClassifier.lowerPlane_offset]
      exact hreg.1)
    have hup := tetraCenter_mem_openHalfspace_of_subset (h := s'.upperPlane) (fun b hb ↦ by
      have hreg := SliceClassifier.mem_region.mp (hs' b hb)
      rw [Plane3.mem_closedHalfspace, SliceClassifier.upperPlane_normal,
        SliceClassifier.upperPlane_offset, inner_neg_left, neg_le_neg_iff]
      exact hreg.2)
    have hmem : mkPoint3 (1 / 4) (1 / 4) (1 / 4) ∈ interior s'.region := by
      rw [SliceClassifier.mem_interior_region]
      rw [Plane3.mem_openHalfspace, SliceClassifier.lowerPlane_normal,
        SliceClassifier.lowerPlane_offset] at hlow
      rw [Plane3.mem_openHalfspace, SliceClassifier.upperPlane_normal,
        SliceClassifier.upperPlane_offset, inner_neg_left, neg_lt_neg_iff] at hup
      exact ⟨hlow, hup⟩
    exact redOutliers_singleton_of_mem hmem
  refine ⟨tetraCenterRed, tetraBlue, s₀,
    ⟨mkPoint3 (1 / 4) (1 / 4) (1 / 4), by simp [tetraCenterRed]⟩,
    ⟨mkPoint3 0 0 0, by simp [tetraBlue]⟩, disjoint_tetraCenterRed_tetraBlue,
    isOptimalClassifier_iff.mpr ⟨hs₀_feas, fun s' hs' ↦ by
      rw [outlierScore_red, outlierScore_red, hall_one s₀ hs₀_feas, hall_one s' hs']⟩, ?_⟩
  intro s' hs' r hr
  simp only [tetraCenterRed, Finset.mem_singleton] at hr
  rw [hr]
  have hfeas : ∀ b ∈ tetraBlue, b ∈ s'.region :=
    blueOutliers_eq_zero_iff.mp ((isFeasibleFor_red _ _ _).mp hs'.feasible)
  have hlow := tetraCenter_mem_openHalfspace_of_subset (h := s'.lowerPlane) (fun b hb ↦ by
    have hreg := SliceClassifier.mem_region.mp (hfeas b hb)
    rw [Plane3.mem_closedHalfspace, SliceClassifier.lowerPlane_normal,
      SliceClassifier.lowerPlane_offset]
    exact hreg.1)
  have hup := tetraCenter_mem_openHalfspace_of_subset (h := s'.upperPlane) (fun b hb ↦ by
    have hreg := SliceClassifier.mem_region.mp (hfeas b hb)
    rw [Plane3.mem_closedHalfspace, SliceClassifier.upperPlane_normal,
      SliceClassifier.upperPlane_offset, inner_neg_left, neg_le_neg_iff]
    exact hreg.2)
  rw [Plane3.mem_openHalfspace] at hlow hup
  rw [Plane3.mem_planeSet, Plane3.mem_planeSet]
  exact ⟨ne_of_gt hlow, ne_of_gt hup⟩

/-- **Counterexample to exclusive-or in Lemma 3.1** (`lem:3pointsforslice`, `main.tex:699`):
the two bullet conditions of Lemma 3.1 are NOT mutually exclusive (an optimal slice can satisfy
both bullets simultaneously when one plane hits 3 points and the other hits 2 points). -/
public theorem not_lemma_3_1_exclusive_or :
    ∃ (R B : Finset Point3) (s : SliceClassifier),
      IsOptimalClassifier SliceClassifier.region .red R B s ∧
      ((∃ b₁ ∈ B, b₁ ∈ s.lowerPlane.planeSet) ∧
       (∃ r₁ ∈ R, r₁ ∈ s.lowerPlane.planeSet) ∧
       3 ≤ onPlaneCount (R ∪ B) s.lowerPlane) ∧
      ((∃ b₂ ∈ B, b₂ ∈ s.upperPlane.planeSet) ∧
       2 ≤ onPlaneCount (R ∪ B) s.upperPlane) := by
  let R : Finset Point3 := {mkPoint3 0 0 0}
  let B : Finset Point3 :=
    {mkPoint3 1 0 0, mkPoint3 0 1 0, mkPoint3 0 0 1, mkPoint3 1 0 1}
  let s : SliceClassifier :=
    ⟨mkPoint3 0 0 1, 0, 1, by norm_num,
      (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))⟩
  have hfeas : IsFeasibleFor .red R B s.region := by
    rw [isFeasibleFor_red, blueOutliers_eq_zero_iff]
    intro b hb
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;>
      (simp only [SliceClassifier.mem_region, s, inner_mkPoint3]; norm_num)
  have hred0 : redOutliers R s.region = 0 := by
    rw [redOutliers_eq_zero_iff]
    intro r hr
    simp only [R, Finset.mem_singleton] at hr
    rw [hr, SliceClassifier.mem_interior_region]
    simp only [s, inner_mkPoint3]; norm_num
  refine ⟨R, B, s, isOptimalClassifier_iff.mpr ⟨hfeas, fun s' _ ↦ by
    rw [outlierScore_red, hred0]; exact Nat.zero_le _⟩, ?_, ?_⟩
  · refine ⟨⟨mkPoint3 1 0 0, by simp [B], by
        rw [SliceClassifier.mem_lowerPlane_planeSet]; simp only [s, inner_mkPoint3]; norm_num⟩,
      ⟨mkPoint3 0 0 0, by simp [R], by
        rw [SliceClassifier.mem_lowerPlane_planeSet]; simp only [s, inner_mkPoint3]; norm_num⟩, ?_⟩
    exact three_le_onPlaneCount
      (p₁ := mkPoint3 0 0 0) (p₂ := mkPoint3 1 0 0) (p₃ := mkPoint3 0 1 0)
      (by simp [R]) (by simp [B]) (by simp [B])
      (fun h ↦ by have := congr_arg (fun p : Point3 ↦ p 0) h; simp at this)
      (fun h ↦ by have := congr_arg (fun p : Point3 ↦ p 1) h; simp at this)
      (fun h ↦ by have := congr_arg (fun p : Point3 ↦ p 0) h; simp at this)
      (by rw [SliceClassifier.mem_lowerPlane_planeSet]; simp only [s, inner_mkPoint3]; norm_num)
      (by rw [SliceClassifier.mem_lowerPlane_planeSet]; simp only [s, inner_mkPoint3]; norm_num)
      (by rw [SliceClassifier.mem_lowerPlane_planeSet]; simp only [s, inner_mkPoint3]; norm_num)
  · refine ⟨⟨mkPoint3 0 0 1, by simp [B], by
        rw [SliceClassifier.mem_upperPlane_planeSet]; simp only [s, inner_mkPoint3]; norm_num⟩,
      ?_⟩
    exact two_le_onPlaneCount
      (p₁ := mkPoint3 0 0 1) (p₂ := mkPoint3 1 0 1)
      (by simp [B]) (by simp [B])
      (fun h ↦ by have := congr_arg (fun p : Point3 ↦ p 0) h; simp at this)
      (by rw [SliceClassifier.mem_upperPlane_planeSet]; simp only [s, inner_mkPoint3]; norm_num)
      (by rw [SliceClassifier.mem_upperPlane_planeSet]; simp only [s, inner_mkPoint3]; norm_num)

/-- **Counterexample to literal Lemma 3.3** (`lem:general_algo`, `main.tex:725-728`):
when minimizing red outliers (`k_B = 0`) for a wedge on `B = tetraBlue` and `R = tetraCenterRed`,
an optimal wedge exists, yet NO optimal wedge has either bounding plane intersecting any red
point. -/
public theorem not_lemma_3_3_literal :
    ∃ (R B : Finset Point3) (w : WedgeClassifier),
      R.Nonempty ∧ B.Nonempty ∧ Disjoint R B ∧
      IsOptimalClassifier WedgeClassifier.region .red R B w ∧
      ∀ w' : WedgeClassifier,
        IsOptimalClassifier WedgeClassifier.region .red R B w' →
        (∀ r ∈ R, r ∉ w'.h₁.planeSet ∧ r ∉ w'.h₂.planeSet) := by
  let h0 : Plane3 :=
    ⟨mkPoint3 0 0 1, 0, (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))⟩
  let w₀ : WedgeClassifier := ⟨h0, h0⟩
  have hw₀_feas : IsFeasibleFor .red tetraCenterRed tetraBlue w₀.region := by
    rw [isFeasibleFor_red, blueOutliers_eq_zero_iff]
    intro b hb
    simp only [tetraBlue, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [WedgeClassifier.mem_region, w₀, h0]
  have hall_one : ∀ w' : WedgeClassifier,
      IsFeasibleFor .red tetraCenterRed tetraBlue w'.region →
      redOutliers tetraCenterRed w'.region = 1 := by
    intro w' hw'
    rw [isFeasibleFor_red, blueOutliers_eq_zero_iff] at hw'
    have h1 := tetraCenter_mem_openHalfspace_of_subset (h := w'.h₁)
      (fun b hb ↦ Plane3.mem_closedHalfspace.mpr (WedgeClassifier.mem_region.mp (hw' b hb)).1)
    have h2 := tetraCenter_mem_openHalfspace_of_subset (h := w'.h₂)
      (fun b hb ↦ Plane3.mem_closedHalfspace.mpr (WedgeClassifier.mem_region.mp (hw' b hb)).2)
    have hmem : mkPoint3 (1 / 4) (1 / 4) (1 / 4) ∈ interior w'.region := by
      rw [WedgeClassifier.interior_region]; exact ⟨h1, h2⟩
    exact redOutliers_singleton_of_mem hmem
  refine ⟨tetraCenterRed, tetraBlue, w₀,
    ⟨mkPoint3 (1 / 4) (1 / 4) (1 / 4), by simp [tetraCenterRed]⟩,
    ⟨mkPoint3 0 0 0, by simp [tetraBlue]⟩, disjoint_tetraCenterRed_tetraBlue,
    isOptimalClassifier_iff.mpr ⟨hw₀_feas, fun w' hw' ↦ by
      rw [outlierScore_red, outlierScore_red, hall_one w₀ hw₀_feas, hall_one w' hw']⟩, ?_⟩
  intro w' hw' r hr
  simp only [tetraCenterRed, Finset.mem_singleton] at hr
  rw [hr]
  have hfeas := blueOutliers_eq_zero_iff.mp ((isFeasibleFor_red _ _ _).mp hw'.feasible)
  have h1 := tetraCenter_mem_openHalfspace_of_subset (h := w'.h₁)
    (fun b hb ↦ Plane3.mem_closedHalfspace.mpr (WedgeClassifier.mem_region.mp (hfeas b hb)).1)
  have h2 := tetraCenter_mem_openHalfspace_of_subset (h := w'.h₂)
    (fun b hb ↦ Plane3.mem_closedHalfspace.mpr (WedgeClassifier.mem_region.mp (hfeas b hb)).2)
  rw [Plane3.mem_openHalfspace] at h1 h2
  rw [Plane3.mem_planeSet, Plane3.mem_planeSet]
  exact ⟨ne_of_gt h1, ne_of_gt h2⟩

/-- **Counterexample to literal Lemma 3.4** (`lem:red_cell`, `main.tex:740-743`):
for minimizing blue outliers (`k_R = 0`) on `B = tetraBlue` and `R = {(0, 0, -10)}`, the optimal
score is `k_B = 0`, yet NO non-vertical slice with BOTH dual endpoints lying on red planes achieves
`k_B = 0` (since the single red plane forces `z_lo = z_hi`, collapsing the slice to a plane, which
cannot contain all 4 non-coplanar vertices of `tetraBlue`). -/
public theorem not_lemma_3_4_literal :
    ∃ (R B : Finset Point3),
      R.Nonempty ∧ B.Nonempty ∧ Disjoint R B ∧
      (∃ s : SliceClassifier, IsOptimalClassifier SliceClassifier.region .blue R B s ∧
        blueOutliers B s.region = 0) ∧
      ∀ (a b z_lo z_hi : ℝ) (hz : z_lo ≤ z_hi),
        OnRedPlane R (mkPoint3 a b z_lo) → OnRedPlane R (mkPoint3 a b z_hi) →
        ¬ IsOptimalClassifier SliceClassifier.region .blue R B
          (sliceOfDualSegment a b z_lo z_hi hz) := by
  let R : Finset Point3 := {mkPoint3 0 0 (-10)}
  let s₀ : SliceClassifier :=
    ⟨mkPoint3 0 0 1, 0, 1, by norm_num,
      (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))⟩
  have hs₀_feas : IsFeasibleFor .blue R tetraBlue s₀.region := by
    rw [isFeasibleFor_blue, redOutliers_eq_zero_iff]
    intro r hr
    simp only [R, Finset.mem_singleton] at hr
    rw [hr, SliceClassifier.mem_interior_region]
    simp only [s₀, inner_mkPoint3, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
    norm_num
  have hs₀_blue0 : blueOutliers tetraBlue s₀.region = 0 := by
    rw [blueOutliers_eq_zero_iff]
    intro b hb
    simp only [tetraBlue, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;>
      (simp only [SliceClassifier.mem_region, s₀, inner_mkPoint3]; norm_num)
  refine ⟨R, tetraBlue, ⟨mkPoint3 0 0 (-10), by simp [R]⟩,
    ⟨mkPoint3 0 0 0, by simp [tetraBlue]⟩, ?_,
    ⟨s₀, isOptimalClassifier_iff.mpr ⟨hs₀_feas, fun s' _ ↦ by
        rw [outlierScore_blue, hs₀_blue0]; exact Nat.zero_le _⟩,
      hs₀_blue0⟩, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxR hxB
    simp only [R, Finset.mem_singleton] at hxR
    rw [hxR] at hxB
    simp only [tetraBlue, Finset.mem_insert, Finset.mem_singleton] at hxB
    rcases hxB with h | h | h | h <;>
      (have := congr_arg (fun p : Point3 ↦ p 2) h
       simp only [mkPoint3_two] at this
       norm_num at this)
  · intro a b z_lo z_hi hz hlo hhi hopt
    rw [onRedPlane_iff] at hlo hhi
    rcases hlo with ⟨r₁, hr₁, heq1⟩
    rcases hhi with ⟨r₂, hr₂, heq2⟩
    simp only [R, Finset.mem_singleton] at hr₁ hr₂
    subst hr₁; subst hr₂
    simp only [dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at heq1 heq2
    have hzeq : z_lo = z_hi := by linarith
    have hle0 : blueOutliers tetraBlue (sliceOfDualSegment a b z_lo z_hi hz).region ≤ 0 := by
      have h := hopt.le_of_feasible s₀ hs₀_feas
      rw [outlierScore_blue, outlierScore_blue, hs₀_blue0] at h
      exact h
    have hall : ∀ p ∈ tetraBlue, p ∈ (sliceOfDualSegment a b z_lo z_hi hz).region :=
      blueOutliers_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle0)
    have h0 := (mem_sliceOfDualSegment_iff hz _).mp (hall (mkPoint3 0 0 0) (by simp [tetraBlue]))
    have h1 := (mem_sliceOfDualSegment_iff hz _).mp (hall (mkPoint3 1 0 0) (by simp [tetraBlue]))
    have h2 := (mem_sliceOfDualSegment_iff hz _).mp (hall (mkPoint3 0 1 0) (by simp [tetraBlue]))
    have h3 := (mem_sliceOfDualSegment_iff hz _).mp (hall (mkPoint3 0 0 1) (by simp [tetraBlue]))
    simp only [dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at h0 h1 h2 h3
    linarith

/-! ## Repaired Lemma 3.4 (`lem:red_cell`, `main.tex:740-743`) -/

/-- **Repaired Lemma 3.4** (`lem:red_cell`, `main.tex:740-743`): for any optimal non-vertical slice
`s = sliceOfDualSegment a b z_lo z_hi hz` minimizing `k_B` (`k_R = 0`), its vertical dual segment
lies in a closed cell of `A(R*)`, and EITHER the cell is vertically bounded at `(a, b)` — in which
case extending both endpoints onto the floor and ceiling red planes gives an optimal slice with
both endpoints on red planes — OR the cell is vertically unbounded on at least one side, in which
case a feasible halfplane achieves at least as small `k_B`. -/
public theorem lemma_3_4_repaired_red_cell (R B : Finset Point3)
    (a b z_lo z_hi : ℝ) (hz : z_lo ≤ z_hi)
    (hopt : IsOptimalClassifier SliceClassifier.region .blue R B
      (sliceOfDualSegment a b z_lo z_hi hz)) :
    InRedCell R (mkPoint3 a b z_lo) (mkPoint3 a b z_hi) ∧
    ((∃ (z_lo' z_hi' : ℝ) (hz' : z_lo' ≤ z_hi'),
        IsOptimalClassifier SliceClassifier.region .blue R B
          (sliceOfDualSegment a b z_lo' z_hi' hz') ∧
        InRedCell R (mkPoint3 a b z_lo') (mkPoint3 a b z_hi') ∧
        OnRedPlane R (mkPoint3 a b z_lo') ∧ OnRedPlane R (mkPoint3 a b z_hi')) ∨
     (∃ h : Plane3, redOutliers R h.closedHalfspace = 0 ∧
        blueOutliers B h.closedHalfspace ≤
          blueOutliers B (sliceOfDualSegment a b z_lo z_hi hz).region)) := by
  classical
  have hred0 : redOutliers R (sliceOfDualSegment a b z_lo z_hi hz).region = 0 :=
    (isFeasibleFor_blue _ _ _).mp hopt.feasible
  rw [redOutliers_eq_zero_iff] at hred0
  have hinCell : InRedCell R (mkPoint3 a b z_lo) (mkPoint3 a b z_hi) := by
    rw [inRedCell_iff]
    intro r hr
    have hnot := hred0 r hr
    rw [mem_interior_sliceOfDualSegment_iff] at hnot
    push Not at hnot
    simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two]
    by_cases hle : dualPlaneEval r a b ≤ z_lo
    · exact Or.inl ⟨hle, hle.trans hz⟩
    · push Not at hle
      have hge := hnot hle
      exact Or.inr ⟨hz.trans hge, hge⟩
  refine ⟨hinCell, ?_⟩
  let R_lo := R.filter (fun r ↦ dualPlaneEval r a b ≤ z_lo)
  let R_hi := R.filter (fun r ↦ z_hi ≤ dualPlaneEval r a b)
  by_cases hlo : R_lo.Nonempty
  · by_cases hhi : R_hi.Nonempty
    · left
      let z_lo' := R_lo.sup' hlo (fun r ↦ dualPlaneEval r a b)
      let z_hi' := R_hi.inf' hhi (fun r ↦ dualPlaneEval r a b)
      rcases Finset.exists_mem_eq_sup' hlo (fun r ↦ dualPlaneEval r a b) with ⟨r₁, hr₁, heq1⟩
      rcases Finset.exists_mem_eq_inf' hhi (fun r ↦ dualPlaneEval r a b) with ⟨r₂, hr₂, heq2⟩
      have hlo_le : z_lo' ≤ z_lo := by
        rw [show z_lo' = dualPlaneEval r₁ a b from heq1]; exact (Finset.mem_filter.mp hr₁).2
      have hhi_ge : z_hi ≤ z_hi' := by
        rw [show z_hi' = dualPlaneEval r₂ a b from heq2]; exact (Finset.mem_filter.mp hr₂).2
      have hz' : z_lo' ≤ z_hi' := (hlo_le.trans hz).trans hhi_ge
      have hinCell' : InRedCell R (mkPoint3 a b z_lo') (mkPoint3 a b z_hi') := by
        rw [inRedCell_iff]
        intro r hr
        simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two]
        rcases inRedCell_iff.mp hinCell r hr with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two] at h1
          have hle' : dualPlaneEval r a b ≤ z_lo' :=
            Finset.le_sup' (fun q ↦ dualPlaneEval q a b) (Finset.mem_filter.mpr ⟨hr, h1⟩)
          exact Or.inl ⟨hle', hle'.trans hz'⟩
        · simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two] at h2
          have hge' : z_hi' ≤ dualPlaneEval r a b :=
            Finset.inf'_le (fun q ↦ dualPlaneEval q a b) (Finset.mem_filter.mpr ⟨hr, h2⟩)
          exact Or.inr ⟨hz'.trans hge', hge'⟩
      have hR_le : redOutliers R (sliceOfDualSegment a b z_lo' z_hi' hz').region ≤
          redOutliers R (sliceOfDualSegment a b z_lo z_hi hz).region := by
        rw [(isFeasibleFor_blue _ _ _).mp hopt.feasible]
        apply Nat.le_of_eq
        rw [redOutliers_eq_zero_iff]
        intro r hr hrint
        rw [mem_interior_sliceOfDualSegment_iff] at hrint
        rcases inRedCell_iff.mp hinCell' r hr with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
          (simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two] at *; linarith)
      have hB_le : blueOutliers B (sliceOfDualSegment a b z_lo' z_hi' hz').region ≤
          blueOutliers B (sliceOfDualSegment a b z_lo z_hi hz).region := by
        apply blueOutliers_le_of_subset
        intro p _ hp
        rw [mem_sliceOfDualSegment_iff] at hp ⊢
        exact ⟨hlo_le.trans hp.1, hp.2.trans hhi_ge⟩
      refine ⟨z_lo', z_hi', hz', isOptimalClassifier_of_le hopt hR_le hB_le, hinCell', ?_, ?_⟩
      · rw [onRedPlane_iff]
        exact ⟨r₁, (Finset.mem_filter.mp hr₁).1, by
          simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two]; exact heq1.symm⟩
      · rw [onRedPlane_iff]
        exact ⟨r₂, (Finset.mem_filter.mp hr₂).1, by
          simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two]; exact heq2.symm⟩
    · right
      rw [Finset.not_nonempty_iff_eq_empty] at hhi
      let h : Plane3 := (NonVerticalPlane.mk a b (-z_lo)).toPlane3Below
      refine ⟨h, ?_, ?_⟩
      · rw [redOutliers_eq_zero_iff]
        intro r hr hrint
        rw [Plane3.interior_closedHalfspace, NonVerticalPlane.mem_toPlane3Below_openHalfspace,
          NonVerticalPlane.eval_eq] at hrint
        have hnotge : ¬ (z_hi ≤ dualPlaneEval r a b) := by
          intro hge
          have : r ∈ R_hi := Finset.mem_filter.mpr ⟨hr, hge⟩
          rw [hhi] at this
          exact Finset.notMem_empty r this
        rcases inRedCell_iff.mp hinCell r hr with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two, dualPlaneEval_eq] at h1
          linarith
        · simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two] at h2
          exact hnotge h2
      · apply blueOutliers_le_of_subset
        intro p _ hp
        rw [mem_sliceOfDualSegment_iff] at hp
        rw [NonVerticalPlane.mem_toPlane3Below_closedHalfspace, NonVerticalPlane.eval_eq]
        rw [dualPlaneEval_eq] at hp
        linarith
  · right
    rw [Finset.not_nonempty_iff_eq_empty] at hlo
    let h : Plane3 := (NonVerticalPlane.mk a b (-z_hi)).toPlane3Above
    refine ⟨h, ?_, ?_⟩
    · rw [redOutliers_eq_zero_iff]
      intro r hr hrint
      rw [Plane3.interior_closedHalfspace, NonVerticalPlane.mem_toPlane3Above_openHalfspace,
        NonVerticalPlane.eval_eq] at hrint
      have hnotle : ¬ (dualPlaneEval r a b ≤ z_lo) := by
        intro hle
        have : r ∈ R_lo := Finset.mem_filter.mpr ⟨hr, hle⟩
        rw [hlo] at this
        exact Finset.notMem_empty r this
      rcases inRedCell_iff.mp hinCell r hr with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two] at h1
        exact hnotle h1
      · simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two, dualPlaneEval_eq] at h2
        linarith
    · apply blueOutliers_le_of_subset
      intro p _ hp
      rw [mem_sliceOfDualSegment_iff] at hp
      rw [NonVerticalPlane.mem_toPlane3Above_closedHalfspace, NonVerticalPlane.eval_eq]
      rw [dualPlaneEval_eq] at hp
      linarith

/-! ## Repaired Lemma 3.1 (`lem:3pointsforslice`, `main.tex:697-704`) -/

/-- Sign preservation for slices: points inside `s.region` stay in `s'.region`, and points outside
`interior s.region` stay outside `interior s'.region`. -/
public def SliceSignPreserving (P : Finset Point3) (s s' : SliceClassifier) : Prop :=
  ∀ p ∈ P,
    (p ∈ s.region → p ∈ s'.region) ∧
    (p ∈ interior s'.region → p ∈ interior s.region)

public theorem SliceSignPreserving.refl (P : Finset Point3) (s : SliceClassifier) :
    SliceSignPreserving P s s :=
  fun _ _ ↦ ⟨id, id⟩

public theorem SliceSignPreserving.trans {P : Finset Point3} {s₁ s₂ s₃ : SliceClassifier}
    (h12 : SliceSignPreserving P s₁ s₂) (h23 : SliceSignPreserving P s₂ s₃) :
    SliceSignPreserving P s₁ s₃ :=
  fun p hp ↦ ⟨fun h ↦ (h23 p hp).1 ((h12 p hp).1 h), fun h ↦ (h12 p hp).2 ((h23 p hp).2 h)⟩

public theorem SliceSignPreserving.outliers_le {R B : Finset Point3} {s s' : SliceClassifier}
    (hsp : SliceSignPreserving (R ∪ B) s s') :
    redOutliers R s'.region ≤ redOutliers R s.region ∧
    blueOutliers B s'.region ≤ blueOutliers B s.region :=
  ⟨redOutliers_le_of_subset (fun r hr ↦ (hsp r (Finset.mem_union_left B hr)).2),
   blueOutliers_le_of_subset (fun b hb ↦ (hsp b (Finset.mem_union_right R hb)).1)⟩

/-- View a single plane `h` as a zero-thickness slice `lo = hi = h.offset`. -/
public def Plane3.toThinSlice (h : Plane3) : SliceClassifier where
  normal := h.normal
  lo := h.offset
  hi := h.offset
  lo_le_hi := le_refl h.offset
  normal_ne_zero := h.normal_ne_zero

public theorem Plane3.toThinSlice_lo_eq_hi (h : Plane3) :
    h.toThinSlice.lo = h.toThinSlice.hi := by
  rfl

public theorem Plane3.toThinSlice_lowerPlane (h : Plane3) :
    h.toThinSlice.lowerPlane = h := by
  ext
  · rw [SliceClassifier.lowerPlane_normal]; rfl
  · rw [SliceClassifier.lowerPlane_offset]; rfl

public theorem Plane3.toThinSlice_region (h : Plane3) :
    h.toThinSlice.region = h.planeSet := by
  ext p
  rw [SliceClassifier.mem_region, Plane3.mem_planeSet]
  simp only [toThinSlice]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro heq; exact ⟨heq.ge, heq.le⟩

public theorem Plane3.toThinSlice_interior (h : Plane3) :
    interior h.toThinSlice.region = ∅ := by
  rw [toThinSlice_region, Plane3.interior_planeSet]

/-- Step 1 of slice tightening: shrink `lo` and `hi` inward until either `s₁.lo = s₁.hi` or both
bounding planes hit a point of `P`. -/
private theorem slice_step1 (P : Finset Point3) (hP : P.Nonempty) (s : SliceClassifier) :
    ∃ s₁ : SliceClassifier, SliceSignPreserving P s s₁ ∧
      (s₁.lo = s₁.hi ∨
        (s₁.lo < s₁.hi ∧
          (∃ p₁ ∈ P, p₁ ∈ s₁.lowerPlane.planeSet) ∧
          (∃ p₂ ∈ P, p₂ ∈ s₁.upperPlane.planeSet))) := by
  classical
  let Pin := P.filter (· ∈ s.region)
  by_cases hin : Pin.Nonempty
  · let lo' := Pin.inf' hin (fun p ↦ inner ℝ s.normal p)
    let hi' := Pin.sup' hin (fun p ↦ inner ℝ s.normal p)
    rcases Finset.exists_mem_eq_inf' hin (fun p ↦ inner ℝ s.normal p) with ⟨p₁, hp₁, heq1⟩
    rcases Finset.exists_mem_eq_sup' hin (fun p ↦ inner ℝ s.normal p) with ⟨p₂, hp₂, heq2⟩
    have hlo_ge : s.lo ≤ lo' := by
      rw [show lo' = inner ℝ s.normal p₁ from heq1]
      exact (SliceClassifier.mem_region.mp (Finset.mem_filter.mp hp₁).2).1
    have hhi_le : hi' ≤ s.hi := by
      rw [show hi' = inner ℝ s.normal p₂ from heq2]
      exact (SliceClassifier.mem_region.mp (Finset.mem_filter.mp hp₂).2).2
    have hle : lo' ≤ hi' :=
      (Finset.inf'_le (fun p ↦ inner ℝ s.normal p) hp₁).trans
        (Finset.le_sup' (fun p ↦ inner ℝ s.normal p) hp₁)
    let s₁ : SliceClassifier := ⟨s.normal, lo', hi', hle, s.normal_ne_zero⟩
    have hsp : SliceSignPreserving P s s₁ := by
      intro p hpP
      constructor
      · intro hmem
        have hp_in : p ∈ Pin := Finset.mem_filter.mpr ⟨hpP, hmem⟩
        rw [SliceClassifier.mem_region]
        exact ⟨Finset.inf'_le _ hp_in, Finset.le_sup' _ hp_in⟩
      · intro hint
        rw [SliceClassifier.mem_interior_region] at hint ⊢
        exact ⟨lt_of_le_of_lt hlo_ge hint.1, lt_of_lt_of_le hint.2 hhi_le⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ⟨s₁, hsp, Or.inl heq⟩
    · refine ⟨s₁, hsp, Or.inr ⟨hlt,
        ⟨p₁, (Finset.mem_filter.mp hp₁).1, SliceClassifier.mem_lowerPlane_planeSet.mpr heq1.symm⟩,
        ⟨p₂, (Finset.mem_filter.mp hp₂).1, SliceClassifier.mem_upperPlane_planeSet.mpr heq2.symm⟩⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hin
    rcases hP with ⟨p₀, hp₀⟩
    let h0 : Plane3 := ⟨s.normal, inner ℝ s.normal p₀, s.normal_ne_zero⟩
    refine ⟨h0.toThinSlice, ?_, Or.inl h0.toThinSlice_lo_eq_hi⟩
    intro p hpP
    constructor
    · intro hmem
      have : p ∈ Pin := Finset.mem_filter.mpr ⟨hpP, hmem⟩
      rw [hin] at this
      exact absurd this (Finset.notMem_empty p)
    · intro hint
      rw [Plane3.toThinSlice_interior] at hint
      exact absurd hint (Set.notMem_empty p)

/-- Core rational-tilt step for a non-degenerate slice (`s.lo < s.hi`) anchored at
`p₁ ∈ s.lowerPlane` and `p₂ ∈ s.upperPlane`. -/
private theorem slice_tilt_step (P : Finset Point3) (s : SliceClassifier)
    (hlt : s.lo < s.hi) (p₁ p₂ : Point3)
    (hp₁ : p₁ ∈ s.lowerPlane.planeSet) (hp₂ : p₂ ∈ s.upperPlane.planeSet)
    (u : Point3) (hu : u ≠ 0) (hortho : inner ℝ s.normal u = 0)
    (hfix_lo : ∀ q ∈ P, q ∈ s.lowerPlane.planeSet → inner ℝ u (q - p₁) = 0)
    (hfix_hi : ∀ q ∈ P, q ∈ s.upperPlane.planeSet → inner ℝ u (q - p₂) = 0)
    (hdir : inner ℝ u (p₂ - p₁) < 0 ∨
      (inner ℝ u (p₂ - p₁) = 0 ∧
        ∃ q ∈ P, q ∉ s.lowerPlane.planeSet ∧ q ∉ s.upperPlane.planeSet)) :
    ∃ s' : SliceClassifier, SliceSignPreserving P s s' ∧
      (∀ q ∈ P, q ∈ s.lowerPlane.planeSet → q ∈ s'.lowerPlane.planeSet) ∧
      (∀ q ∈ P, q ∈ s.upperPlane.planeSet → q ∈ s'.upperPlane.planeSet) ∧
      (s'.lo = s'.hi ∨
        (s'.lo < s'.hi ∧
          ∃ q ∈ P, q ∉ s.lowerPlane.planeSet ∧ q ∉ s.upperPlane.planeSet ∧
            (q ∈ s'.lowerPlane.planeSet ∨ q ∈ s'.upperPlane.planeSet))) := by
  classical
  have hp1_eq : inner ℝ s.normal p₁ = s.lo := SliceClassifier.mem_lowerPlane_planeSet.mp hp₁
  have hp2_eq : inner ℝ s.normal p₂ = s.hi := SliceClassifier.mem_upperPlane_planeSet.mp hp₂
  let aL : Point3 → ℝ := fun q ↦ inner ℝ s.normal (q - p₁)
  let bL : Point3 → ℝ := fun q ↦ inner ℝ u (q - p₁)
  let aH : Point3 → ℝ := fun q ↦ inner ℝ s.normal (q - p₂)
  let bH : Point3 → ℝ := fun q ↦ inner ℝ u (q - p₂)
  have haL_eq : ∀ q, aL q = inner ℝ s.normal q - s.lo := fun q ↦ by
    simp only [aL, inner_sub_right, hp1_eq]
  have haH_eq : ∀ q, aH q = inner ℝ s.normal q - s.hi := fun q ↦ by
    simp only [aH, inner_sub_right, hp2_eq]
  let w0 : ℝ := s.hi - s.lo
  let dw : ℝ := inner ℝ u (p₂ - p₁)
  have hw0_pos : 0 < w0 := sub_pos.mpr hlt
  let mkS : (t : ℝ) → 0 ≤ w0 + t * dw → SliceClassifier := fun t hw ↦
    { normal := s.normal + t • u
      lo := inner ℝ (s.normal + t • u) p₁
      hi := inner ℝ (s.normal + t • u) p₂
      lo_le_hi := by
        have : inner ℝ (s.normal + t • u) p₂ - inner ℝ (s.normal + t • u) p₁ = w0 + t * dw := by
          simp only [w0, dw, inner_add_left, real_inner_smul_left, hp1_eq, hp2_eq, inner_sub_right]
          ring
        linarith
      normal_ne_zero := add_smul_ortho_ne_zero s.normal_ne_zero hortho t }
  have hmkS_lo : ∀ t hw q, inner ℝ (mkS t hw).normal q - (mkS t hw).lo = aL q + t * bL q := by
    intro t hw q
    simp only [mkS, aL, bL, inner_add_left, real_inner_smul_left, inner_sub_right]; ring
  have hmkS_hi : ∀ t hw q, inner ℝ (mkS t hw).normal q - (mkS t hw).hi = aH q + t * bH q := by
    intro t hw q
    simp only [mkS, aH, bH, inner_add_left, real_inner_smul_left, inner_sub_right]; ring
  have hmkS_width : ∀ t hw, (mkS t hw).hi - (mkS t hw).lo = w0 + t * dw := fun t hw ↦ by
    simp only [mkS, w0, dw, inner_add_left, real_inner_smul_left, hp1_eq, hp2_eq, inner_sub_right]
    ring
  have hmkS_fix : ∀ t hw,
      (∀ q ∈ P, q ∈ s.lowerPlane.planeSet → q ∈ (mkS t hw).lowerPlane.planeSet) ∧
      (∀ q ∈ P, q ∈ s.upperPlane.planeSet → q ∈ (mkS t hw).upperPlane.planeSet) := by
    intro t hw
    constructor
    · intro q hqP hon
      have ha0 : aL q = 0 := by
        rw [haL_eq q]; exact sub_eq_zero.mpr (SliceClassifier.mem_lowerPlane_planeSet.mp hon)
      have hb0 : bL q = 0 := hfix_lo q hqP hon
      have hv := hmkS_lo t hw q
      rw [ha0, hb0, mul_zero, add_zero] at hv
      rw [SliceClassifier.mem_lowerPlane_planeSet]
      linarith
    · intro q hqP hon
      have ha0 : aH q = 0 := by
        rw [haH_eq q]; exact sub_eq_zero.mpr (SliceClassifier.mem_upperPlane_planeSet.mp hon)
      have hb0 : bH q = 0 := hfix_hi q hqP hon
      have hv := hmkS_hi t hw q
      rw [ha0, hb0, mul_zero, add_zero] at hv
      rw [SliceClassifier.mem_upperPlane_planeSet]
      linarith
  let P_off := P.filter (fun q ↦ q ∉ s.lowerPlane.planeSet ∧ q ∉ s.upperPlane.planeSet)
  let SL := P_off.filter (fun q ↦ aL q * bL q < 0)
  let SH := P_off.filter (fun q ↦ aH q * bH q < 0)
  let timesL : Finset ℝ := SL.image (fun q ↦ -aL q / bL q)
  let timesH : Finset ℝ := SH.image (fun q ↦ -aH q / bH q)
  have hsp_of_le_times : ∀ (t : ℝ) (ht : 0 < t) (hw : 0 ≤ w0 + t * dw),
      (∀ x ∈ timesL, t ≤ x) → (∀ x ∈ timesH, t ≤ x) →
      SliceSignPreserving P s (mkS t hw) := by
    intro t ht hw hleL hleH q hqP
    have hlo_check : (0 ≤ aL q → 0 ≤ aL q + t * bL q) ∧ (aL q ≤ 0 → aL q + t * bL q ≤ 0) := by
      by_cases honL : q ∈ s.lowerPlane.planeSet
      · have ha0 : aL q = 0 := by
          rw [haL_eq q]; exact sub_eq_zero.mpr (SliceClassifier.mem_lowerPlane_planeSet.mp honL)
        have hb0 : bL q = 0 := hfix_lo q hqP honL
        rw [ha0, hb0, mul_zero, add_zero]
        exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      · by_cases honH : q ∈ s.upperPlane.planeSet
        · have honH' : inner ℝ s.normal q = s.hi := SliceClassifier.mem_upperPlane_planeSet.mp honH
          have ha_eq' : aL q = w0 := by rw [haL_eq q, honH']
          have hb_eq' : bL q = dw := by
            have h0 : inner ℝ u (q - p₂) = 0 := hfix_hi q hqP honH
            have hsplit : q - p₁ = (q - p₂) + (p₂ - p₁) := by abel
            simp only [bL, dw, hsplit, inner_add_right, h0, zero_add]
          exact ⟨fun _ ↦ by rw [ha_eq', hb_eq']; exact hw, fun hle ↦ by linarith⟩
        · have hqoff : q ∈ P_off := Finset.mem_filter.mpr ⟨hqP, honL, honH⟩
          have ha_ne : aL q ≠ 0 := by
            rw [haL_eq q]
            exact sub_ne_zero.mpr (by rwa [SliceClassifier.mem_lowerPlane_planeSet] at honL)
          constructor
          · intro hge
            have hapos : 0 < aL q := lt_of_le_of_ne hge ha_ne.symm
            by_cases hb : 0 ≤ bL q
            · have : 0 ≤ t * bL q := mul_nonneg ht.le hb; linarith
            · push Not at hb
              have hmem : -aL q / bL q ∈ timesL :=
                Finset.mem_image.mpr
                  ⟨q, Finset.mem_filter.mpr ⟨hqoff, mul_neg_of_pos_of_neg hapos hb⟩, rfl⟩
              have hmul : (-aL q / bL q) * bL q ≤ t * bL q :=
                mul_le_mul_of_nonpos_right (hleL _ hmem) hb.le
              rw [div_mul_cancel₀ _ hb.ne] at hmul; linarith
          · intro hle
            have haneg : aL q < 0 := lt_of_le_of_ne hle ha_ne
            by_cases hb : bL q ≤ 0
            · have : t * bL q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hb; linarith
            · push Not at hb
              have hmem : -aL q / bL q ∈ timesL :=
                Finset.mem_image.mpr
                  ⟨q, Finset.mem_filter.mpr ⟨hqoff, mul_neg_of_neg_of_pos haneg hb⟩, rfl⟩
              have hmul : t * bL q ≤ (-aL q / bL q) * bL q :=
                mul_le_mul_of_nonneg_right (hleL _ hmem) hb.le
              rw [div_mul_cancel₀ _ hb.ne'] at hmul; linarith
    have hhi_check : (0 ≤ aH q → 0 ≤ aH q + t * bH q) ∧ (aH q ≤ 0 → aH q + t * bH q ≤ 0) := by
      by_cases honH : q ∈ s.upperPlane.planeSet
      · have ha0 : aH q = 0 := by
          rw [haH_eq q]; exact sub_eq_zero.mpr (SliceClassifier.mem_upperPlane_planeSet.mp honH)
        have hb0 : bH q = 0 := hfix_hi q hqP honH
        rw [ha0, hb0, mul_zero, add_zero]
        exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      · by_cases honL : q ∈ s.lowerPlane.planeSet
        · have ha_eq' : aH q = -w0 := by
            rw [haH_eq q, SliceClassifier.mem_lowerPlane_planeSet.mp honL]; ring
          have hb_eq' : bH q = -dw := by
            have h0 : inner ℝ u (q - p₁) = 0 := hfix_lo q hqP honL
            have hsplit : q - p₂ = (q - p₁) - (p₂ - p₁) := by abel
            change inner ℝ u (q - p₂) = -inner ℝ u (p₂ - p₁)
            rw [hsplit, inner_sub_right, h0, zero_sub]
          exact ⟨fun hge ↦ by linarith, fun _ ↦ by rw [ha_eq', hb_eq']; linarith⟩
        · have hqoff : q ∈ P_off := Finset.mem_filter.mpr ⟨hqP, honL, honH⟩
          have ha_ne : aH q ≠ 0 := by
            rw [haH_eq q]
            exact sub_ne_zero.mpr (by rwa [SliceClassifier.mem_upperPlane_planeSet] at honH)
          constructor
          · intro hge
            have hapos : 0 < aH q := lt_of_le_of_ne hge ha_ne.symm
            by_cases hb : 0 ≤ bH q
            · have : 0 ≤ t * bH q := mul_nonneg ht.le hb; linarith
            · push Not at hb
              have hmem : -aH q / bH q ∈ timesH :=
                Finset.mem_image.mpr
                  ⟨q, Finset.mem_filter.mpr ⟨hqoff, mul_neg_of_pos_of_neg hapos hb⟩, rfl⟩
              have hmul : (-aH q / bH q) * bH q ≤ t * bH q :=
                mul_le_mul_of_nonpos_right (hleH _ hmem) hb.le
              rw [div_mul_cancel₀ _ hb.ne] at hmul; linarith
          · intro hle
            have haneg : aH q < 0 := lt_of_le_of_ne hle ha_ne
            by_cases hb : bH q ≤ 0
            · have : t * bH q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hb; linarith
            · push Not at hb
              have hmem : -aH q / bH q ∈ timesH :=
                Finset.mem_image.mpr
                  ⟨q, Finset.mem_filter.mpr ⟨hqoff, mul_neg_of_neg_of_pos haneg hb⟩, rfl⟩
              have hmul : t * bH q ≤ (-aH q / bH q) * bH q :=
                mul_le_mul_of_nonneg_right (hleH _ hmem) hb.le
              rw [div_mul_cancel₀ _ hb.ne'] at hmul; linarith
    have hvL := hmkS_lo t hw q
    have hvH := hmkS_hi t hw q
    have haLq := haL_eq q
    have haHq := haH_eq q
    constructor
    · intro hmem
      rw [SliceClassifier.mem_region] at hmem ⊢
      have h1 := hlo_check.1 (by linarith)
      have h2 := hhi_check.2 (by linarith)
      exact ⟨by linarith, by linarith⟩
    · intro hint
      rw [SliceClassifier.mem_interior_region] at hint ⊢
      constructor
      · by_contra hle; push Not at hle
        have := hlo_check.2 (by linarith); linarith
      · by_contra hge; push Not at hge
        have := hhi_check.1 (by linarith); linarith
  have htimes_pos : ∀ x ∈ timesL ∪ timesH, 0 < x := by
    intro x hxU
    rcases Finset.mem_union.mp hxU with hxL | hxH
    · rcases Finset.mem_image.mp hxL with ⟨q, hqS, rfl⟩
      have hab := (Finset.mem_filter.mp hqS).2
      have hb_ne : bL q ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; exact lt_irrefl 0 hab
      rcases lt_or_gt_of_ne hb_ne with hb | hb
      · exact div_pos_of_neg_of_neg (by nlinarith) hb
      · exact div_pos (by nlinarith) hb
    · rcases Finset.mem_image.mp hxH with ⟨q, hqS, rfl⟩
      have hab := (Finset.mem_filter.mp hqS).2
      have hb_ne : bH q ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; exact lt_irrefl 0 hab
      rcases lt_or_gt_of_ne hb_ne with hb | hb
      · exact div_pos_of_neg_of_neg (by nlinarith) hb
      · exact div_pos (by nlinarith) hb
  have hhit_from_union : ∀ (tStar : ℝ) (hwStar : 0 ≤ w0 + tStar * dw),
      tStar ∈ timesL ∪ timesH →
      ∃ q ∈ P, q ∉ s.lowerPlane.planeSet ∧ q ∉ s.upperPlane.planeSet ∧
        (q ∈ (mkS tStar hwStar).lowerPlane.planeSet ∨
          q ∈ (mkS tStar hwStar).upperPlane.planeSet) := by
    intro tStar hwStar htU
    rcases Finset.mem_union.mp htU with htL | htH
    · rcases Finset.mem_image.mp htL with ⟨q, hqS, hq_eq⟩
      have hq_flt := Finset.mem_filter.mp hqS
      have hq_off := Finset.mem_filter.mp hq_flt.1
      have hb_ne : bL q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq_flt; exact lt_irrefl 0 hq_flt.2
      refine ⟨q, hq_off.1, hq_off.2.1, hq_off.2.2, Or.inl ?_⟩
      have hv := hmkS_lo tStar hwStar q
      have hzero : aL q + tStar * bL q = 0 := by
        rw [← hq_eq, div_mul_cancel₀ _ hb_ne]; ring
      rw [SliceClassifier.mem_lowerPlane_planeSet]; linarith
    · rcases Finset.mem_image.mp htH with ⟨q, hqS, hq_eq⟩
      have hq_flt := Finset.mem_filter.mp hqS
      have hq_off := Finset.mem_filter.mp hq_flt.1
      have hb_ne : bH q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq_flt; exact lt_irrefl 0 hq_flt.2
      refine ⟨q, hq_off.1, hq_off.2.1, hq_off.2.2, Or.inr ?_⟩
      have hv := hmkS_hi tStar hwStar q
      have hzero : aH q + tStar * bH q = 0 := by
        rw [← hq_eq, div_mul_cancel₀ _ hb_ne]; ring
      rw [SliceClassifier.mem_upperPlane_planeSet]; linarith
  rcases hdir with hdw_neg | ⟨hdw_zero, _, _, _, _⟩
  · let t_col : ℝ := -w0 / dw
    have ht_col_pos : 0 < t_col := div_pos_of_neg_of_neg (by linarith) hdw_neg
    let allTimes : Finset ℝ := insert t_col (timesL ∪ timesH)
    have hall_ne : allTimes.Nonempty := ⟨t_col, Finset.mem_insert_self _ _⟩
    let tStar : ℝ := allTimes.inf' hall_ne id
    rcases Finset.exists_mem_eq_inf' hall_ne id with ⟨t_win, ht_win_mem, ht_win_eq⟩
    have ht_le_col : tStar ≤ t_col := Finset.inf'_le id (Finset.mem_insert_self _ _)
    have hwStar : 0 ≤ w0 + tStar * dw := by
      have hmul : t_col * dw ≤ tStar * dw := mul_le_mul_of_nonpos_right ht_le_col hdw_neg.le
      have hcalc : t_col * dw = -w0 := div_mul_cancel₀ (-w0) hdw_neg.ne
      linarith
    have htStar_pos : 0 < tStar := by
      rw [show tStar = t_win from ht_win_eq]
      rcases Finset.mem_insert.mp ht_win_mem with rfl | hxU
      · exact ht_col_pos
      · exact htimes_pos t_win hxU
    have hsp := hsp_of_le_times tStar htStar_pos hwStar
      (fun x hx ↦ Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
      (fun x hx ↦ Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
    have hfixes := hmkS_fix tStar hwStar
    refine ⟨mkS tStar hwStar, hsp, hfixes.1, hfixes.2, ?_⟩
    rcases eq_or_lt_of_le hwStar with hw0' | hwpos'
    · left; have := hmkS_width tStar hwStar; linarith
    · right
      have hne_col : t_win ≠ t_col := by
        intro heq
        have h1 : tStar = t_col := by rw [← heq]; exact ht_win_eq
        rw [h1] at hwpos'
        have : t_col * dw = -w0 := div_mul_cancel₀ (-w0) hdw_neg.ne
        linarith
      have hlo_lt_hi : (mkS tStar hwStar).lo < (mkS tStar hwStar).hi := by
        have := hmkS_width tStar hwStar; linarith
      have htStar_U : tStar ∈ timesL ∪ timesH := by
        rw [show tStar = t_win from ht_win_eq]
        exact (Finset.mem_insert.mp ht_win_mem).resolve_left hne_col
      exact ⟨hlo_lt_hi, hhit_from_union tStar hwStar htStar_U⟩
  · by_cases hU : (timesL ∪ timesH).Nonempty
    · let tStar : ℝ := (timesL ∪ timesH).inf' hU id
      rcases Finset.exists_mem_eq_inf' hU id with ⟨t_win, ht_win_mem, ht_win_eq⟩
      have hdw0 : dw = 0 := hdw_zero
      have hwStar : 0 ≤ w0 + tStar * dw := by rw [hdw0, mul_zero, add_zero]; exact hw0_pos.le
      have htStar_U : tStar ∈ timesL ∪ timesH := by rwa [show tStar = t_win from ht_win_eq]
      have htStar_pos : 0 < tStar := htimes_pos tStar htStar_U
      have hsp := hsp_of_le_times tStar htStar_pos hwStar
        (fun x hx ↦ Finset.inf'_le id (Finset.mem_union_left _ hx))
        (fun x hx ↦ Finset.inf'_le id (Finset.mem_union_right _ hx))
      have hfixes := hmkS_fix tStar hwStar
      have hlo_lt_hi : (mkS tStar hwStar).lo < (mkS tStar hwStar).hi := by
        have := hmkS_width tStar hwStar
        rw [hdw0, mul_zero, add_zero] at this; linarith
      exact ⟨mkS tStar hwStar, hsp, hfixes.1, hfixes.2,
        Or.inr ⟨hlo_lt_hi, hhit_from_union tStar hwStar htStar_U⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hU
      have hSL0 : SL = ∅ := Finset.image_eq_empty.mp hU.1
      have hSH0 : SH = ∅ := Finset.image_eq_empty.mp hU.2
      have hup12 : inner ℝ u p₁ = inner ℝ u p₂ := by
        have : inner ℝ u p₂ - inner ℝ u p₁ = 0 := by simpa [dw, inner_sub_right] using hdw_zero
        linarith
      let h_thin : Plane3 := ⟨u, inner ℝ u p₁, hu⟩
      refine ⟨h_thin.toThinSlice, ?_, ?_, ?_, Or.inl h_thin.toThinSlice_lo_eq_hi⟩
      · intro q hqP
        constructor
        · intro hmem
          rw [Plane3.toThinSlice_region, Plane3.mem_planeSet]
          simp only [h_thin]
          by_cases honL : q ∈ s.lowerPlane.planeSet
          · have := hfix_lo q hqP honL; simp only [inner_sub_right] at this; linarith
          · by_cases honH : q ∈ s.upperPlane.planeSet
            · have := hfix_hi q hqP honH; simp only [inner_sub_right] at this; linarith
            · have hqoff : q ∈ P_off := Finset.mem_filter.mpr ⟨hqP, honL, honH⟩
              rw [SliceClassifier.mem_region] at hmem
              have haL_pos : 0 < aL q := by
                have hne : inner ℝ s.normal q ≠ s.lo :=
                  mt SliceClassifier.mem_lowerPlane_planeSet.mpr honL
                rw [haL_eq q]
                have := lt_of_le_of_ne hmem.1 hne.symm
                linarith
              have haH_neg : aH q < 0 := by
                have hne : inner ℝ s.normal q ≠ s.hi :=
                  mt SliceClassifier.mem_upperPlane_planeSet.mpr honH
                rw [haH_eq q]
                have := lt_of_le_of_ne hmem.2 hne
                linarith
              have hb_eq : bL q = bH q := by simp only [bL, bH, inner_sub_right, hup12]
              have h1 : ¬ (aL q * bL q < 0) := by
                intro hlt'; have : q ∈ SL := Finset.mem_filter.mpr ⟨hqoff, hlt'⟩
                rw [hSL0] at this; exact Finset.notMem_empty q this
              have h2 : ¬ (aH q * bH q < 0) := by
                intro hlt'; have : q ∈ SH := Finset.mem_filter.mpr ⟨hqoff, hlt'⟩
                rw [hSH0] at this; exact Finset.notMem_empty q this
              have hb0 : bL q = 0 := by rw [← hb_eq] at h2; nlinarith
              simp only [bL, inner_sub_right] at hb0; linarith
        · intro hint
          rw [Plane3.toThinSlice_interior] at hint
          exact absurd hint (Set.notMem_empty q)
      · intro q hqP honL
        have := hfix_lo q hqP honL
        simp only [inner_sub_right] at this
        rw [Plane3.toThinSlice_lowerPlane, Plane3.mem_planeSet]
        simp only [h_thin]; linarith
      · intro q hqP honH
        have := hfix_hi q hqP honH
        simp only [inner_sub_right] at this
        rw [SliceClassifier.mem_upperPlane_planeSet]
        simp only [Plane3.toThinSlice, h_thin]; linarith

/-- Tighten a zero-thickness slice `s` (`s.lo = s.hi`) to one passing through at least 3 distinct
points of `P`. -/
private theorem thin_slice_tighten_three (P : Finset Point3) (hP : 3 ≤ P.card)
    (s : SliceClassifier) (heq : s.lo = s.hi) :
    ∃ s' : SliceClassifier, SliceSignPreserving P s s' ∧
      s'.lo = s'.hi ∧ 3 ≤ onPlaneCount P s'.lowerPlane := by
  let h : Plane3 := s.lowerPlane
  have hs_eq : s.region = h.planeSet := by
    ext p
    rw [SliceClassifier.mem_region, Plane3.mem_planeSet]
    simp only [h, SliceClassifier.lowerPlane_normal, SliceClassifier.lowerPlane_offset, heq]
    constructor
    · rintro ⟨a, b⟩; linarith
    · intro e; exact ⟨e.ge, e.le⟩
  rcases tighten_plane_three_points P hP h with ⟨h', hsp, h3⟩
  refine ⟨h'.toThinSlice, ?_, h'.toThinSlice_lo_eq_hi, ?_⟩
  · intro p hpP
    constructor
    · intro hmem
      rw [Plane3.toThinSlice_region]
      rw [hs_eq] at hmem
      exact hsp.mem_planeSet hpP hmem
    · intro hint
      rw [Plane3.toThinSlice_interior] at hint
      exact absurd hint (Set.notMem_empty p)
  · rwa [Plane3.toThinSlice_lowerPlane]

/-- Canonical slice predicate used by Repaired Lemma 3.1 and Theorem 5.3. -/
@[expose] public def IsCanonicalSlice (P : Finset Point3) (s' : SliceClassifier) : Prop :=
  (s'.lo = s'.hi ∧ 3 ≤ onPlaneCount P s'.lowerPlane) ∨
  (s'.lo < s'.hi ∧
    ((∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P, ∃ q ∈ P,
        p₁ ∈ s'.lowerPlane.planeSet ∧ p₂ ∈ s'.lowerPlane.planeSet ∧
        p₃ ∈ s'.lowerPlane.planeSet ∧ q ∈ s'.upperPlane.planeSet ∧
        cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0) ∨
     (∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P, ∃ q ∈ P,
        p₁ ∈ s'.upperPlane.planeSet ∧ p₂ ∈ s'.upperPlane.planeSet ∧
        p₃ ∈ s'.upperPlane.planeSet ∧ q ∈ s'.lowerPlane.planeSet ∧
        cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0) ∨
     (∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P, ∃ p₄ ∈ P,
        p₁ ∈ s'.lowerPlane.planeSet ∧ p₂ ∈ s'.lowerPlane.planeSet ∧
        p₃ ∈ s'.upperPlane.planeSet ∧ p₄ ∈ s'.upperPlane.planeSet ∧
        cross3 (p₂ - p₁) (p₄ - p₃) ≠ 0)))

/-- Step 3 helper for Lemma 3.1: from 2 distinct points on `lowerPlane` and 1 on `upperPlane`,
tighten to a canonical optimal slice. -/
private theorem slice_step3_lower (mode : OutlierMode) (R B : Finset Point3)
    (hcard : 4 ≤ (R ∪ B).card) (s s₂ : SliceClassifier)
    (hopt : IsOptimalClassifier SliceClassifier.region mode R B s)
    (hsp2 : SliceSignPreserving (R ∪ B) s s₂) (hlt2 : s₂.lo < s₂.hi)
    (p₁ p₂ p₃ : Point3) (hp₁P : p₁ ∈ R ∪ B) (hp₂P : p₂ ∈ R ∪ B) (hp₃P : p₃ ∈ R ∪ B)
    (hne12 : p₁ ≠ p₂)
    (hp₁L : p₁ ∈ s₂.lowerPlane.planeSet) (hp₂L : p₂ ∈ s₂.lowerPlane.planeSet)
    (hp₃H : p₃ ∈ s₂.upperPlane.planeSet) :
    ∃ s' : SliceClassifier,
      IsOptimalClassifier SliceClassifier.region mode R B s' ∧
      IsCanonicalSlice (R ∪ B) s' := by
  classical
  let P := R ∪ B
  have hP3 : 3 ≤ P.card := by change 3 ≤ (R ∪ B).card; omega
  by_cases hexL : ∃ q ∈ P, q ∈ s₂.lowerPlane.planeSet ∧ cross3 (p₂ - p₁) (q - p₁) ≠ 0
  · rcases hexL with ⟨q, hqP, hqL, hcr⟩
    have hout := hsp2.outliers_le
    exact ⟨s₂, isOptimalClassifier_of_le hopt hout.1 hout.2,
      Or.inr ⟨hlt2, Or.inl ⟨p₁, hp₁P, p₂, hp₂P, q, hqP, p₃, hp₃P, hp₁L, hp₂L, hqL, hp₃H, hcr⟩⟩⟩
  · by_cases hexH : ∃ q ∈ P, q ∈ s₂.upperPlane.planeSet ∧ cross3 (p₂ - p₁) (q - p₃) ≠ 0
    · rcases hexH with ⟨q, hqP, hqH, hcr⟩
      have hout := hsp2.outliers_le
      exact ⟨s₂, isOptimalClassifier_of_le hopt hout.1 hout.2,
        Or.inr ⟨hlt2, Or.inr (Or.inr ⟨p₁, hp₁P, p₂, hp₂P, p₃, hp₃P, q, hqP, hp₁L, hp₂L, hp₃H,
          hqH, hcr⟩)⟩⟩
    · push Not at hexL hexH
      let u₀ : Point3 := cross3 s₂.normal (p₂ - p₁)
      have hperp12 : inner ℝ s₂.normal (p₂ - p₁) = 0 := by
        rw [inner_sub_right]
        have h1 := SliceClassifier.mem_lowerPlane_planeSet.mp hp₁L
        have h2 := SliceClassifier.mem_lowerPlane_planeSet.mp hp₂L
        linarith
      have hu0_ne : u₀ ≠ 0 := by
        intro h0
        have hsq := inner_cross3_self s₂.normal (p₂ - p₁)
        change inner ℝ u₀ u₀ = _ at hsq
        rw [h0, inner_zero_left, hperp12, sq, mul_zero, sub_zero] at hsq
        have h1 : 0 < inner ℝ s₂.normal s₂.normal := by
          rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr s₂.normal_ne_zero)
        have h2 : 0 < inner ℝ (p₂ - p₁) (p₂ - p₁) := by
          rw [real_inner_self_eq_norm_sq]
          exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne12.symm))
        nlinarith
      have hortho0 : inner ℝ s₂.normal u₀ = 0 := by
        rw [real_inner_comm]; exact inner_cross3_left s₂.normal (p₂ - p₁)
      have hfixL0 : ∀ q ∈ P, q ∈ s₂.lowerPlane.planeSet → inner ℝ u₀ (q - p₁) = 0 := by
        intro q hqP hqL
        have hcr := hexL q hqP hqL
        rw [cross3_eq_zero_iff] at hcr
        rcases hcr with h0 | ⟨t, ht⟩
        · exact absurd h0 (sub_ne_zero.mpr hne12.symm)
        · rw [ht, real_inner_smul_right, inner_cross3_right, mul_zero]
      have hfixH0 : ∀ q ∈ P, q ∈ s₂.upperPlane.planeSet → inner ℝ u₀ (q - p₃) = 0 := by
        intro q hqP hqH
        have hcr := hexH q hqP hqH
        rw [cross3_eq_zero_iff] at hcr
        rcases hcr with h0 | ⟨t, ht⟩
        · exact absurd h0 (sub_ne_zero.mpr hne12.symm)
        · rw [ht, real_inner_smul_right, inner_cross3_right, mul_zero]
      have hchoose : ∃ u : Point3, u ≠ 0 ∧ inner ℝ s₂.normal u = 0 ∧
          (∀ q ∈ P, q ∈ s₂.lowerPlane.planeSet → inner ℝ u (q - p₁) = 0) ∧
          (∀ q ∈ P, q ∈ s₂.upperPlane.planeSet → inner ℝ u (q - p₃) = 0) ∧
          (inner ℝ u (p₃ - p₁) < 0 ∨ inner ℝ u (p₃ - p₁) = 0) := by
        rcases lt_trichotomy (inner ℝ u₀ (p₃ - p₁)) 0 with hlt | heq | hgt
        · exact ⟨u₀, hu0_ne, hortho0, hfixL0, hfixH0, Or.inl hlt⟩
        · exact ⟨u₀, hu0_ne, hortho0, hfixL0, hfixH0, Or.inr heq⟩
        · refine ⟨-u₀, neg_ne_zero.mpr hu0_ne, by simp [inner_neg_right, hortho0],
            fun q hq hon ↦ by simp [inner_neg_left, hfixL0 q hq hon],
            fun q hq hon ↦ by simp [inner_neg_left, hfixH0 q hq hon],
            Or.inl (by simp [inner_neg_left, hgt])⟩
      rcases hchoose with ⟨u, hu, hortho, hfixL, hfixH, hdir_le⟩
      by_cases hoff : ∃ q ∈ P, q ∉ s₂.lowerPlane.planeSet ∧ q ∉ s₂.upperPlane.planeSet
      · have hdir : inner ℝ u (p₃ - p₁) < 0 ∨
            (inner ℝ u (p₃ - p₁) = 0 ∧
              ∃ q ∈ P, q ∉ s₂.lowerPlane.planeSet ∧ q ∉ s₂.upperPlane.planeSet) :=
          hdir_le.imp id (fun h0 ↦ ⟨h0, hoff⟩)
        rcases slice_tilt_step P s₂ hlt2 p₁ p₃ hp₁L hp₃H u hu hortho hfixL hfixH hdir with
          ⟨s₃, hsp3, hkeepL, hkeepH, hres3⟩
        rcases hres3 with heq3 | ⟨hlt3, q, hqP, hq_notL, hq_notH, hq_hit⟩
        · rcases thin_slice_tighten_three P hP3 s₃ heq3 with ⟨s₄, hsp4, heq4, h3_4⟩
          have hout := ((hsp2.trans hsp3).trans hsp4).outliers_le
          exact ⟨s₄, isOptimalClassifier_of_le hopt hout.1 hout.2, Or.inl ⟨heq4, h3_4⟩⟩
        · have hout := (hsp2.trans hsp3).outliers_le
          have hp₁L3 := hkeepL p₁ hp₁P hp₁L
          have hp₂L3 := hkeepL p₂ hp₂P hp₂L
          have hp₃H3 := hkeepH p₃ hp₃P hp₃H
          rcases hq_hit with hqL3 | hqH3
          · have hcr : cross3 (p₂ - p₁) (q - p₁) ≠ 0 := by
              intro h0
              rw [cross3_eq_zero_iff] at h0
              rcases h0 with h | ⟨t, ht⟩
              · exact sub_ne_zero.mpr hne12.symm h
              · apply hq_notL
                rw [SliceClassifier.mem_lowerPlane_planeSet]
                have hq_eq : q = p₁ + t • (p₂ - p₁) := by rw [← ht]; abel
                rw [hq_eq, inner_add_right, real_inner_smul_right, hperp12, mul_zero, add_zero]
                exact SliceClassifier.mem_lowerPlane_planeSet.mp hp₁L
            exact ⟨s₃, isOptimalClassifier_of_le hopt hout.1 hout.2,
              Or.inr ⟨hlt3, Or.inl ⟨p₁, hp₁P, p₂, hp₂P, q, hqP, p₃, hp₃P, hp₁L3, hp₂L3, hqL3,
                hp₃H3, hcr⟩⟩⟩
          · have hcr : cross3 (p₂ - p₁) (q - p₃) ≠ 0 := by
              intro h0
              rw [cross3_eq_zero_iff] at h0
              rcases h0 with h | ⟨t, ht⟩
              · exact sub_ne_zero.mpr hne12.symm h
              · apply hq_notH
                rw [SliceClassifier.mem_upperPlane_planeSet]
                have hq_eq : q = p₃ + t • (p₂ - p₁) := by rw [← ht]; abel
                rw [hq_eq, inner_add_right, real_inner_smul_right, hperp12, mul_zero, add_zero]
                exact SliceClassifier.mem_upperPlane_planeSet.mp hp₃H
            exact ⟨s₃, isOptimalClassifier_of_le hopt hout.1 hout.2,
              Or.inr ⟨hlt3, Or.inr (Or.inr ⟨p₁, hp₁P, p₂, hp₂P, p₃, hp₃P, q, hqP, hp₁L3, hp₂L3,
                hp₃H3, hqH3, hcr⟩)⟩⟩
      · push Not at hoff
        let n_all : Point3 := cross3 (p₂ - p₁) (p₃ - p₁)
        have hne_all : n_all ≠ 0 := by
          intro h0
          rw [cross3_eq_zero_iff] at h0
          rcases h0 with h | ⟨t, ht⟩
          · exact sub_ne_zero.mpr hne12.symm h
          · have hp3_eq : p₃ = p₁ + t • (p₂ - p₁) := by rw [← ht]; abel
            have h1 := SliceClassifier.mem_lowerPlane_planeSet.mp hp₁L
            have h3 := SliceClassifier.mem_upperPlane_planeSet.mp hp₃H
            rw [hp3_eq, inner_add_right, real_inner_smul_right, hperp12, mul_zero, add_zero] at h3
            linarith
        let h_all : Plane3 := ⟨n_all, inner ℝ n_all p₁, hne_all⟩
        have hall_on : ∀ q ∈ P, q ∈ h_all.planeSet := by
          intro q hqP
          rw [Plane3.mem_planeSet]
          simp only [h_all]
          by_cases hqL : q ∈ s₂.lowerPlane.planeSet
          · have hcr := hexL q hqP hqL
            rw [cross3_eq_zero_iff] at hcr
            rcases hcr with h0 | ⟨t, ht⟩
            · exact absurd h0 (sub_ne_zero.mpr hne12.symm)
            · have hq_eq : q = p₁ + t • (p₂ - p₁) := by rw [← ht]; abel
              rw [hq_eq, inner_add_right, real_inner_smul_right, inner_cross3_left, mul_zero,
                add_zero]
          · have hqH : q ∈ s₂.upperPlane.planeSet := hoff q hqP hqL
            have hcr := hexH q hqP hqH
            rw [cross3_eq_zero_iff] at hcr
            rcases hcr with h0 | ⟨t, ht⟩
            · exact absurd h0 (sub_ne_zero.mpr hne12.symm)
            · have hq_eq : q = p₁ + (p₃ - p₁) + t • (p₂ - p₁) := by rw [← ht]; abel
              rw [hq_eq, inner_add_right, inner_add_right, real_inner_smul_right,
                inner_cross3_right, inner_cross3_left, mul_zero, add_zero, add_zero]
        have hsp_all : SliceSignPreserving P s₂ h_all.toThinSlice := by
          intro q hqP
          constructor
          · intro _; rw [Plane3.toThinSlice_region]; exact hall_on q hqP
          · intro hint
            rw [Plane3.toThinSlice_interior] at hint
            exact absurd hint (Set.notMem_empty q)
        have hout := (hsp2.trans hsp_all).outliers_le
        refine ⟨h_all.toThinSlice, isOptimalClassifier_of_le hopt hout.1 hout.2,
          Or.inl ⟨h_all.toThinSlice_lo_eq_hi, ?_⟩⟩
        rw [Plane3.toThinSlice_lowerPlane, onPlaneCount_eq_card_of_forall hall_on]
        exact hP3

/-- **Repaired Lemma 3.1 (Canonical slice characterization)** (`lem:3pointsforslice`,
`main.tex:697-704`): for any `mode`, `4 ≤ (R ∪ B).card`, and optimal slice `s`, there exists an
optimal slice `s'` satisfying `IsCanonicalSlice (R ∪ B) s'`. -/
public theorem lemma_3_1_repaired_canonical_slice (mode : OutlierMode) (R B : Finset Point3)
    (hcard : 4 ≤ (R ∪ B).card) (s : SliceClassifier)
    (hopt : IsOptimalClassifier SliceClassifier.region mode R B s) :
    ∃ s' : SliceClassifier,
      IsOptimalClassifier SliceClassifier.region mode R B s' ∧
      IsCanonicalSlice (R ∪ B) s' := by
  classical
  let P := R ∪ B
  have hP4 : 4 ≤ P.card := hcard
  have hP3 : 3 ≤ P.card := by omega
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hstep3_upper : ∀ (s₂ : SliceClassifier), SliceSignPreserving P s s₂ →
      s₂.lo < s₂.hi →
      ∀ (p₁ p₂ p₃ : Point3), p₁ ∈ P → p₂ ∈ P → p₃ ∈ P → p₁ ≠ p₂ →
        p₁ ∈ s₂.upperPlane.planeSet → p₂ ∈ s₂.upperPlane.planeSet →
        p₃ ∈ s₂.lowerPlane.planeSet →
        ∃ s' : SliceClassifier,
          IsOptimalClassifier SliceClassifier.region mode R B s' ∧ IsCanonicalSlice P s' := by
    intro s₂ hsp2 hlt2 p₁ p₂ p₃ hp₁P hp₂P hp₃P hne12 hp₁H hp₂H hp₃L
    let s₂_flip : SliceClassifier :=
      ⟨-s₂.normal, -s₂.hi, -s₂.lo, neg_le_neg s₂.lo_le_hi, neg_ne_zero.mpr s₂.normal_ne_zero⟩
    have hreg : s₂_flip.region = s₂.region := by
      ext x
      simp only [SliceClassifier.mem_region, s₂_flip, inner_neg_left]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    have hsp_flip : SliceSignPreserving P s s₂_flip := by
      intro p hpP; have := hsp2 p hpP; rwa [hreg]
    have hp₁L' : p₁ ∈ s₂_flip.lowerPlane.planeSet := by
      rw [SliceClassifier.mem_lowerPlane_planeSet]
      have h := SliceClassifier.mem_upperPlane_planeSet.mp hp₁H
      simp only [s₂_flip, inner_neg_left, neg_inj]; exact h
    have hp₂L' : p₂ ∈ s₂_flip.lowerPlane.planeSet := by
      rw [SliceClassifier.mem_lowerPlane_planeSet]
      have h := SliceClassifier.mem_upperPlane_planeSet.mp hp₂H
      simp only [s₂_flip, inner_neg_left, neg_inj]; exact h
    have hp₃H' : p₃ ∈ s₂_flip.upperPlane.planeSet := by
      rw [SliceClassifier.mem_upperPlane_planeSet]
      have h := SliceClassifier.mem_lowerPlane_planeSet.mp hp₃L
      simp only [s₂_flip, inner_neg_left, neg_inj]; exact h
    exact slice_step3_lower mode R B hcard s s₂_flip hopt hsp_flip (neg_lt_neg hlt2) p₁ p₂ p₃
      hp₁P hp₂P hp₃P hne12 hp₁L' hp₂L' hp₃H'
  rcases slice_step1 P hPne s with ⟨s₁, hsp1, hres1⟩
  rcases hres1 with heq1 | ⟨hlt1, ⟨p₁, hp₁P, hp₁L⟩, ⟨p₂, hp₂P, hp₂H⟩⟩
  · rcases thin_slice_tighten_three P hP3 s₁ heq1 with ⟨s', hsp', heq', h3'⟩
    have hout := (hsp1.trans hsp').outliers_le
    exact ⟨s', isOptimalClassifier_of_le hopt hout.1 hout.2, Or.inl ⟨heq', h3'⟩⟩
  · by_cases hexL : ∃ q ∈ P, q ≠ p₁ ∧ q ∈ s₁.lowerPlane.planeSet
    · rcases hexL with ⟨q, hqP, hne, hqL⟩
      exact slice_step3_lower mode R B hcard s s₁ hopt hsp1 hlt1 p₁ q p₂ hp₁P hqP hp₂P hne.symm
        hp₁L hqL hp₂H
    · by_cases hexH : ∃ q ∈ P, q ≠ p₂ ∧ q ∈ s₁.upperPlane.planeSet
      · rcases hexH with ⟨q, hqP, hne, hqH⟩
        exact hstep3_upper s₁ hsp1 hlt1 p₂ q p₁ hp₂P hqP hp₁P hne.symm hp₂H hqH hp₁L
      · push Not at hexL hexH
        rcases exists_ortho_nonzero s₁.normal s₁.normal_ne_zero with ⟨u₀, hu₀, hortho₀⟩
        have hfixL0 : ∀ q ∈ P, q ∈ s₁.lowerPlane.planeSet → inner ℝ u₀ (q - p₁) = 0 := by
          intro q hqP hqL
          have : q = p₁ := by by_contra hne; exact hexL q hqP hne hqL
          simp [this]
        have hfixH0 : ∀ q ∈ P, q ∈ s₁.upperPlane.planeSet → inner ℝ u₀ (q - p₂) = 0 := by
          intro q hqP hqH
          have : q = p₂ := by by_contra hne; exact hexH q hqP hne hqH
          simp [this]
        have hoff : ∃ q ∈ P, q ∉ s₁.lowerPlane.planeSet ∧ q ∉ s₁.upperPlane.planeSet := by
          have hpair : ({p₁, p₂} : Finset Point3).card ≤ 2 := Finset.card_le_two
          have hlt : ({p₁, p₂} : Finset Point3).card < P.card := by omega
          rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨q, hqP, hqne⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqne
          exact ⟨q, hqP, hexL q hqP hqne.1, hexH q hqP hqne.2⟩
        have hchoose : ∃ u : Point3, u ≠ 0 ∧ inner ℝ s₁.normal u = 0 ∧
            (∀ q ∈ P, q ∈ s₁.lowerPlane.planeSet → inner ℝ u (q - p₁) = 0) ∧
            (∀ q ∈ P, q ∈ s₁.upperPlane.planeSet → inner ℝ u (q - p₂) = 0) ∧
            (inner ℝ u (p₂ - p₁) < 0 ∨
              (inner ℝ u (p₂ - p₁) = 0 ∧
                ∃ q ∈ P, q ∉ s₁.lowerPlane.planeSet ∧ q ∉ s₁.upperPlane.planeSet)) := by
          rcases lt_trichotomy (inner ℝ u₀ (p₂ - p₁)) 0 with hlt | heq | hgt
          · exact ⟨u₀, hu₀, hortho₀, hfixL0, hfixH0, Or.inl hlt⟩
          · exact ⟨u₀, hu₀, hortho₀, hfixL0, hfixH0, Or.inr ⟨heq, hoff⟩⟩
          · refine ⟨-u₀, neg_ne_zero.mpr hu₀, by simp [inner_neg_right, hortho₀],
              fun q hq hon ↦ by simp [inner_neg_left, hfixL0 q hq hon],
              fun q hq hon ↦ by simp [inner_neg_left, hfixH0 q hq hon],
              Or.inl (by simp [inner_neg_left, hgt])⟩
        rcases hchoose with ⟨u, hu, hortho, hfixL, hfixH, hdir⟩
        rcases slice_tilt_step P s₁ hlt1 p₁ p₂ hp₁L hp₂H u hu hortho hfixL hfixH hdir with
          ⟨s₂, hsp2, hkeepL, hkeepH, hres2⟩
        rcases hres2 with heq2 | ⟨hlt2, q, hqP, hq_notL, hq_notH, hq_hit⟩
        · rcases thin_slice_tighten_three P hP3 s₂ heq2 with ⟨s', hsp', heq', h3'⟩
          have hout := ((hsp1.trans hsp2).trans hsp').outliers_le
          exact ⟨s', isOptimalClassifier_of_le hopt hout.1 hout.2, Or.inl ⟨heq', h3'⟩⟩
        · have hp₁L2 := hkeepL p₁ hp₁P hp₁L
          have hp₂H2 := hkeepH p₂ hp₂P hp₂H
          rcases hq_hit with hqL2 | hqH2
          · have hne : p₁ ≠ q := fun e ↦ hq_notL (e ▸ hp₁L)
            exact slice_step3_lower mode R B hcard s s₂ hopt (hsp1.trans hsp2) hlt2 p₁ q p₂
              hp₁P hqP hp₂P hne hp₁L2 hqL2 hp₂H2
          · have hne : p₂ ≠ q := fun e ↦ hq_notH (e ▸ hp₂H)
            exact hstep3_upper s₂ (hsp1.trans hsp2) hlt2 p₂ q p₁ hp₂P hqP hp₁P hne hp₂H2 hqH2 hp₁L2

end Papers.arxiv_2607_19754
