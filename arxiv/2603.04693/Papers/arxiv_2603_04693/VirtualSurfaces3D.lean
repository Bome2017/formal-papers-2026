module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.MaximalSurfaces3D

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Basic

/-!
# Advancing Virtual Maximal Surfaces in Dimension 3

This module formalizes Lemma `\label{lem:maxsurface1}` and its virtual-maximal-surface extension
corollaries from Section 5 of Su Gao and Steve Jackson, *On regulated
partitions* (`arXiv:2603.04693v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_04693.exists_maximal_upper_vms3`:
  every virtual maximal surface from `d₁` to `d₂` extends to a largest upper level `d₂' ≥ d₂`.
- `Papers.arxiv_2603_04693.next_maximal_or_virtual_surface3`:
  a maximally extended virtual maximal surface `M₁` from `d₁` to `d₂ < R.upper 2` either extends
  strictly to a unique maximal surface on level `d₂` or advances to a larger virtual maximal
  surface from `d₂` to some `d₃ > d₂` expanding in a single coordinate.
- `Papers.arxiv_2603_04693.exists_next_virtualMaximalSurface3`:
  unified corollary producing the next strictly larger virtual maximal surface `M₂` above `d₂`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 5: `\label{lem:maxsurface1}` (lines 1002–1093).
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set

section VirtualSurfaces3D

/-! ### 1. Basic 2D/3D Coordinate and Box Helpers -/

private lemma box_face2_lower (Q : Box (Fin 3)) (i : Fin 2) :
    (Q.face 2).lower i = Q.lower i.castSucc := by fin_cases i <;> rfl

private lemma box_face2_upper (Q : Box (Fin 3)) (i : Fin 2) :
    (Q.face 2).upper i = Q.upper i.castSucc := by fin_cases i <;> rfl

private lemma snoc_2 (y : Fin 2 → ℝ) (z : ℝ) : (Fin.snoc y z : Fin 3 → ℝ) 2 = z :=
  Fin.snoc_last (α := fun _ ↦ ℝ) z y

private lemma snoc_castSucc (y : Fin 2 → ℝ) (z : ℝ) (i : Fin 2) :
    (Fin.snoc y z : Fin 3 → ℝ) i.castSucc = y i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) z y i

private lemma snoc_mem_boxIcc_iff {Q : Box (Fin 3)} {y : Fin 2 → ℝ} {z : ℝ} :
    (Fin.snoc y z : Fin 3 → ℝ) ∈ Box.Icc Q ↔
      y ∈ Box.Icc (Q.face 2) ∧ Q.lower 2 ≤ z ∧ z ≤ Q.upper 2 := by
  simp only [mem_boxIcc_iff, box_face2_lower, box_face2_upper]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [snoc_castSucc] using h i.castSucc,
    by simpa [snoc_2] using h (2 : Fin 3)⟩, fun ⟨hy, hz⟩ i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
  · change Q.lower 2 ≤ (Fin.snoc y z : Fin 3 → ℝ) 2 ∧ (Fin.snoc y z : Fin 3 → ℝ) 2 ≤ Q.upper 2
    simpa [snoc_2] using hz
  · simpa [snoc_castSucc] using hy j

private lemma snoc_mem_boxIoo_iff {Q : Box (Fin 3)} {y : Fin 2 → ℝ} {z : ℝ} :
    (Fin.snoc y z : Fin 3 → ℝ) ∈ Box.Ioo Q ↔
      y ∈ Box.Ioo (Q.face 2) ∧ Q.lower 2 < z ∧ z < Q.upper 2 := by
  simp only [mem_boxIoo_iff, box_face2_lower, box_face2_upper]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [snoc_castSucc] using h i.castSucc,
    by simpa [snoc_2] using h (2 : Fin 3)⟩, fun ⟨hy, hz⟩ i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
  · change Q.lower 2 < (Fin.snoc y z : Fin 3 → ℝ) 2 ∧ (Fin.snoc y z : Fin 3 → ℝ) 2 < Q.upper 2
    simpa [snoc_2] using hz
  · simpa [snoc_castSucc] using hy j

private lemma isOpen_boxIoo {n : ℕ} (B : Box (Fin n)) : IsOpen (Box.Ioo B) := by
  rw [← interior_boxIcc B]; exact isOpen_interior

private lemma isConnected_boxIoo {n : ℕ} (B : Box (Fin n)) : IsConnected (Box.Ioo B) := by
  refine ⟨⟨fun i ↦ (B.lower i + B.upper i) / 2, mem_boxIoo_iff.mpr fun i ↦ ?_⟩, ?_⟩
  · have := B.lower_lt_upper i; constructor <;> linarith
  · exact isPreconnected_univ_pi fun _ ↦ isPreconnected_Ioo

private lemma exists_between {a b : ℝ} (h : a < b) : ∃ t : ℝ, a < t ∧ t < b :=
  ⟨(a + b) / 2, by linarith, by linarith⟩

private lemma exists_gap_gt (F : Finset ℝ) (a : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ F, a < t → a + ε < t := by
  classical
  let S := F.filter fun t ↦ a < t
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : a < m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    exact ⟨(m - a) / 2, by linarith, fun t ht hlt ↦ by
      have : m ≤ t := Finset.min'_le S t (Finset.mem_filter.mpr ⟨ht, hlt⟩); linarith⟩
  · exact ⟨1, by norm_num, fun t ht hlt ↦ absurd ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩ hS⟩

private lemma exists_box_avoid_radius {n : ℕ} (T : Finset (Box (Fin n))) (x : Fin n → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Q ∈ T, x ∉ Box.Icc Q →
      ∀ y : Fin n → ℝ, (∀ i, |y i - x i| ≤ ε) → y ∉ Box.Icc Q := by
  classical
  let G : Finset ℝ := T.biUnion fun Q ↦ Finset.univ.biUnion fun i : Fin n ↦
    {Q.lower i - x i, x i - Q.upper i}
  obtain ⟨ε, hε, hgap⟩ := exists_gap_gt G 0
  refine ⟨ε, hε, fun Q hQT hnot y hy hyQ ↦ hnot (mem_boxIcc_iff.mpr fun i ↦ ?_)⟩
  have hyi := mem_boxIcc_iff.mp hyQ i; have habs := abs_le.mp (hy i)
  constructor
  · by_contra hlt; push Not at hlt
    have hmem : Q.lower i - x i ∈ G := Finset.mem_biUnion.mpr ⟨Q, hQT,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩
    linarith [hgap _ hmem (sub_pos.mpr hlt)]
  · by_contra hlt; push Not at hlt
    have hmem : x i - Q.upper i ∈ G := Finset.mem_biUnion.mpr ⟨Q, hQT,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩
    linarith [hgap _ hmem (sub_pos.mpr hlt)]

/-- No open box of a partition intersects the frontier of any box in the same partition. -/
private lemma not_mem_biUnion_frontier_of_mem_boxIoo {R : Box (Fin 3)}
    {P : Finset (Box (Fin 3))} (hpart : IsLocallyRegulatedPartition R P)
    {Q : Box (Fin 3)} (hQ : Q ∈ P) {x : Fin 3 → ℝ} (hx : x ∈ Box.Ioo Q) :
    x ∉ ⋃ Q' ∈ P, frontier (Box.Icc Q') := by
  intro hmem
  obtain ⟨Q', hQ', hxQ'⟩ := Set.mem_iUnion₂.mp hmem
  rw [frontier_boxIcc] at hxQ'
  by_cases hEq : Q = Q'
  · subst hEq; exact hxQ'.2 hx
  · have hcl : x ∈ closure (Box.Ioo Q') := by rw [closure_boxIoo]; exact hxQ'.1
    obtain ⟨w, hwQ, hwQ'⟩ := mem_closure_iff.mp hcl (Box.Ioo Q) (isOpen_boxIoo Q) hx
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hQ hQ' hEq) hwQ hwQ'

/-- The other coordinate in `Fin 2`. -/
private def otherCoord (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private lemma otherCoord_ne (i : Fin 2) : otherCoord i ≠ i := by fin_cases i <;> decide

private lemma otherCoord_otherCoord (i : Fin 2) : otherCoord (otherCoord i) = i := by
  fin_cases i <;> decide

private lemma fin2_eq_or_other (i k : Fin 2) : k = i ∨ k = otherCoord i := by
  fin_cases i <;> fin_cases k <;> decide

/-- The coordinate value of side `(i, b)` of a 2D box `M`. -/
private def sideCoord (M : Box (Fin 2)) (i : Fin 2) (b : Bool) : ℝ :=
  if b then M.upper i else M.lower i

/-- The point in `ℝ²` with coordinate `i` equal to `e` and the other coordinate equal to `t`. -/
private def mkPt2 (i : Fin 2) (e t : ℝ) : Fin 2 → ℝ :=
  fun k ↦ if k = i then e else t

private lemma mkPt2_self (i : Fin 2) (e t : ℝ) : mkPt2 i e t i = e := by simp [mkPt2]

private lemma mkPt2_other (i : Fin 2) (e t : ℝ) : mkPt2 i e t (otherCoord i) = t := by
  simp [mkPt2, otherCoord_ne i]

private lemma mkPt2_mem_boxIcc_iff {B : Box (Fin 2)} {i : Fin 2} {e t : ℝ} :
    mkPt2 i e t ∈ Box.Icc B ↔
      (B.lower i ≤ e ∧ e ≤ B.upper i) ∧
      (B.lower (otherCoord i) ≤ t ∧ t ≤ B.upper (otherCoord i)) := by
  rw [mem_boxIcc_iff]
  constructor
  · intro h; exact ⟨by simpa [mkPt2_self] using h i, by simpa [mkPt2_other] using h (otherCoord i)⟩
  · rintro ⟨he, ht⟩ k
    rcases fin2_eq_or_other i k with hki | hkj
    · rw [hki]; simpa [mkPt2_self] using he
    · rw [hkj]; simpa [mkPt2_other] using ht

private lemma mkPt2_mem_boxIoo_iff {B : Box (Fin 2)} {i : Fin 2} {e t : ℝ} :
    mkPt2 i e t ∈ Box.Ioo B ↔
      (B.lower i < e ∧ e < B.upper i) ∧
      (B.lower (otherCoord i) < t ∧ t < B.upper (otherCoord i)) := by
  rw [mem_boxIoo_iff]
  constructor
  · intro h; exact ⟨by simpa [mkPt2_self] using h i, by simpa [mkPt2_other] using h (otherCoord i)⟩
  · rintro ⟨he, ht⟩ k
    rcases fin2_eq_or_other i k with hki | hkj
    · rw [hki]; simpa [mkPt2_self] using he
    · rw [hkj]; simpa [mkPt2_other] using ht

private lemma mkPt2_mem_boxFace_iff {M : Box (Fin 2)} {i : Fin 2} {b : Bool} {t : ℝ} :
    mkPt2 i (sideCoord M i b) t ∈ boxFace M i b ↔
      M.lower (otherCoord i) ≤ t ∧ t ≤ M.upper (otherCoord i) := by
  rw [mem_boxFace_iff, mkPt2_mem_boxIcc_iff, mkPt2_self]
  have hle : M.lower i ≤ sideCoord M i b ∧ sideCoord M i b ≤ M.upper i := by
    cases b <;> simp [sideCoord, (M.lower_lt_upper i).le]
  rw [show (sideCoord M i b = if b = true then M.upper i else M.lower i) ↔ True by
    simp [sideCoord]]
  simp [hle]

private lemma boxFace_subset_frontier {M : Box (Fin 2)} {i : Fin 2} {b : Bool} :
    boxFace M i b ⊆ frontier (Box.Icc M) := by
  intro y hy
  rw [mem_boxFace_iff] at hy
  rw [mem_frontier_boxIcc_iff]
  refine ⟨hy.1, i, ?_⟩
  cases b <;> simp_all

/-! ### 2. Maximal Upper Level of a Virtual Maximal Surface -/

private noncomputable def zEndpoints (R : Box (Fin 3)) (P : Finset (Box (Fin 3))) : Finset ℝ := by
  classical
  exact insert (R.upper 2) ((P.image fun Q ↦ Q.lower 2) ∪ (P.image fun Q ↦ Q.upper 2))

private lemma mem_zEndpoints_upper {R : Box (Fin 3)} {P : Finset (Box (Fin 3))} :
    R.upper 2 ∈ zEndpoints R P := by classical simp [zEndpoints]

private lemma mem_zEndpoints_of_lower {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    {Q : Box (Fin 3)} (hQ : Q ∈ P) : Q.lower 2 ∈ zEndpoints R P := by
  classical
  simp only [zEndpoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inl ⟨Q, hQ, rfl⟩)

private lemma mem_zEndpoints_of_upper {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    {Q : Box (Fin 3)} (hQ : Q ∈ P) : Q.upper 2 ∈ zEndpoints R P := by
  classical
  simp only [zEndpoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inr ⟨Q, hQ, rfl⟩)

/-- Between two consecutive $z$-endpoints of `P`, if `(y, z₀)` lies in `⋃ Q ∈ P, frontier Q` for
one interior height `z₀ ∈ (a, b)`, then `(y, z)` lies in `⋃ Q ∈ P, frontier Q` for all
`z ∈ [a, b]`. -/
private lemma snoc_mem_frontier_Icc_of_gap {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    {a b z₀ : ℝ} (hgap : ∀ t ∈ zEndpoints R P, ¬(a < t ∧ t < b))
    (hz₀ : z₀ ∈ Set.Ioo a b) {y : Fin 2 → ℝ}
    (hmem : (Fin.snoc y z₀ : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q)) :
    ∀ z ∈ Set.Icc a b, (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q) := by
  obtain ⟨Q, hQP, hfr⟩ := Set.mem_iUnion₂.mp hmem
  rw [frontier_boxIcc] at hfr
  obtain ⟨hyQ, hlo, hhi⟩ := snoc_mem_boxIcc_iff.mp hfr.1
  have hlo_le : Q.lower 2 ≤ a := by
    by_contra hlt; push Not at hlt
    exact hgap _ (mem_zEndpoints_of_lower hQP) ⟨hlt, hlo.trans_lt hz₀.2⟩
  have hhi_ge : b ≤ Q.upper 2 := by
    by_contra hlt; push Not at hlt
    exact hgap _ (mem_zEndpoints_of_upper hQP) ⟨hz₀.1.trans_le hhi, hlt⟩
  have hnotIoo : y ∉ Box.Ioo (Q.face 2) := fun hyIoo ↦
    hfr.2 (snoc_mem_boxIoo_iff.mpr ⟨hyIoo, hlo_le.trans_lt hz₀.1, hz₀.2.trans_le hhi_ge⟩)
  intro z hz
  refine Set.mem_biUnion hQP (frontier_boxIcc Q ▸ ⟨snoc_mem_boxIcc_iff.mpr
    ⟨hyQ, hlo_le.trans hz.1, hz.2.trans hhi_ge⟩,
    fun hIoo ↦ hnotIoo (snoc_mem_boxIoo_iff.mp hIoo).1⟩)

/-- Every virtual maximal surface `M₁` from `d₁` to `d₂` extends to a largest upper level
`d₂' ∈ [d₂, R.upper 2]`. -/
theorem exists_maximal_upper_vms3 {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    {d₁ d₂ : ℝ} {M₁ : Box (Fin 2)}
    (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁) :
    ∃ d₂' : ℝ, d₂ ≤ d₂' ∧ d₂' ≤ R.upper 2 ∧
      IsVirtualMaximalSurface3 R P d₁ d₂' M₁ ∧
      ∀ d' > d₂', ¬ IsVirtualMaximalSurface3 R P d₁ d' M₁ := by
  classical
  let Z : Finset ℝ := (insert d₂ (zEndpoints R P)).filter fun z ↦
    d₂ ≤ z ∧ z ≤ R.upper 2 ∧ IsVirtualMaximalSurface3 R P d₁ z M₁
  have hd₂Z : d₂ ∈ Z := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _, le_rfl, (isVirtualMaximalSurface3_def R P d₁ d₂ M₁ ▸ hvm).2.2.1,
      hvm⟩
  have hZne : Z.Nonempty := ⟨d₂, hd₂Z⟩
  let d₂' : ℝ := Z.max' hZne
  have hd₂'Z : d₂' ∈ Z := Finset.max'_mem Z hZne
  obtain ⟨_, hd₂le, hd₂'hi, hvm'⟩ := Finset.mem_filter.mp hd₂'Z
  refine ⟨d₂', hd₂le, hd₂'hi, hvm', fun d' hd' hvm_d' ↦ ?_⟩
  have hd'hi : d' ≤ R.upper 2 := (isVirtualMaximalSurface3_def R P d₁ d' M₁ ▸ hvm_d').2.2.1
  have hd₂'_lt_hi : d₂' < R.upper 2 := hd'.trans_le hd'hi
  let Above : Finset ℝ := (zEndpoints R P).filter fun t ↦ d₂' < t
  have hAboveNe : Above.Nonempty :=
    ⟨R.upper 2, Finset.mem_filter.mpr ⟨mem_zEndpoints_upper, hd₂'_lt_hi⟩⟩
  let b : ℝ := Above.min' hAboveNe
  have hbA : b ∈ Above := Finset.min'_mem Above hAboveNe
  obtain ⟨hbF, hd₂'b⟩ := Finset.mem_filter.mp hbA
  have hbhi : b ≤ R.upper 2 :=
    Finset.min'_le Above (R.upper 2) (Finset.mem_filter.mpr ⟨mem_zEndpoints_upper, hd₂'_lt_hi⟩)
  have hgap : ∀ t ∈ zEndpoints R P, ¬(d₂' < t ∧ t < b) := fun t ht ⟨h1, h2⟩ ↦ by
    have : b ≤ t := Finset.min'_le Above t (Finset.mem_filter.mpr ⟨ht, h1⟩); linarith
  let z₀ : ℝ := min d' ((d₂' + b) / 2)
  have hz₀_lo : d₂' < z₀ := lt_min hd' (by linarith)
  have hz₀_hi : z₀ < b := (min_le_right _ _).trans_lt (by linarith)
  have hz₀_Icc : z₀ ∈ Set.Icc d₁ d' :=
    ⟨(isVirtualMaximalSurface3_def R P d₁ d₂' M₁ ▸ hvm').2.1.le.trans hz₀_lo.le, min_le_left _ _⟩
  have hvm_b : IsVirtualMaximalSurface3 R P d₁ b M₁ := by
    rw [isVirtualMaximalSurface3_def]
    obtain ⟨h1, h2, _, hsub, hwall⟩ := isVirtualMaximalSurface3_def R P d₁ d₂' M₁ ▸ hvm'
    obtain ⟨_, _, _, _, hwall'⟩ := isVirtualMaximalSurface3_def R P d₁ d' M₁ ▸ hvm_d'
    refine ⟨h1, h2.trans hd₂'b, hbhi, hsub, fun y hy z hz ↦ ?_⟩
    by_cases hle : z ≤ d₂'
    · exact hwall y hy z ⟨hz.1, hle⟩
    · push Not at hle
      exact snoc_mem_frontier_Icc_of_gap hgap ⟨hz₀_lo, hz₀_hi⟩ (hwall' y hy z₀ hz₀_Icc)
        z ⟨hle.le, hz.2⟩
  have hbZ : b ∈ Z := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem hbF, hd₂le.trans hd₂'b.le, hbhi, hvm_b⟩
  have hble : b ≤ d₂' := Finset.le_max' Z b hbZ
  linarith

/-! ### 3. Uncrossed Sides Extend Upward and Are Never Pierced by Maximal Surfaces -/

/-- Side `(i, b)` of `M₁` is crossed at level `d₂` if some box in `levelAbove3 P d₂` has its
open 2D projection intersecting `boxFace M₁ i b`. -/
private def SideCrossed (P : Finset (Box (Fin 3))) (d₂ : ℝ) (M₁ : Box (Fin 2))
    (i : Fin 2) (b : Bool) : Prop :=
  ∃ Q ∈ levelAbove3 P d₂, (Box.Ioo (Q.face 2) ∩ boxFace M₁ i b).Nonempty

/-- The first $z$-endpoint of `P` (or `R.upper 2`) strictly above `d₂`. -/
private lemma exists_next_zEndpoint {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    {d₂ : ℝ} (hd₂ : d₂ < R.upper 2) :
    ∃ d_next : ℝ, d₂ < d_next ∧ d_next ≤ R.upper 2 ∧
      ∀ t ∈ zEndpoints R P, ¬(d₂ < t ∧ t < d_next) := by
  classical
  let Above := (zEndpoints R P).filter fun t ↦ d₂ < t
  have hne : Above.Nonempty := ⟨R.upper 2, Finset.mem_filter.mpr ⟨mem_zEndpoints_upper, hd₂⟩⟩
  let d_next := Above.min' hne
  have hmem := Finset.mem_filter.mp (Finset.min'_mem Above hne)
  refine ⟨d_next, hmem.2,
    Finset.min'_le Above (R.upper 2) (Finset.mem_filter.mpr ⟨mem_zEndpoints_upper, hd₂⟩),
    fun t ht ⟨h1, h2⟩ ↦ ?_⟩
  have := Finset.min'_le Above t (Finset.mem_filter.mpr ⟨ht, h1⟩); linarith

/-- Any uncrossed side `boxFace M₁ i b` extends vertically into `⋃ Q ∈ P, frontier (Box.Icc Q)`
up to the next $z$-endpoint `d_next > d₂`. -/
private lemma uncrossed_side_wall_above {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition R P) {d₁ d₂ d_next : ℝ} {M₁ : Box (Fin 2)}
    (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁)
    (hdnext : d₂ < d_next) (hdnext_le : d_next ≤ R.upper 2)
    (hgap : ∀ t ∈ zEndpoints R P, ¬(d₂ < t ∧ t < d_next))
    {i : Fin 2} {b : Bool} (huncross : ¬ SideCrossed P d₂ M₁ i b) :
    ∀ y ∈ boxFace M₁ i b, ∀ z ∈ Set.Icc d₂ d_next,
      (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q) := by
  obtain ⟨hd₁lo, hd₁d₂, _, hMsubR, hwall⟩ := isVirtualMaximalSurface3_def R P d₁ d₂ M₁ ▸ hvm
  intro y hy
  obtain ⟨z₀, hz₀1, hz₀2⟩ := exists_between hdnext
  have hz₀ : z₀ ∈ Set.Ioo d₂ d_next := ⟨hz₀1, hz₀2⟩
  have hmem0 : (Fin.snoc y z₀ : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q) := by
    by_contra hnot
    have hyR : (Fin.snoc y z₀ : Fin 3 → ℝ) ∈ Box.Icc R := snoc_mem_boxIcc_iff.mpr
      ⟨hMsubR (mem_boxFace_iff.mp hy).1, hd₁lo.trans (hd₁d₂.le.trans hz₀.1.le),
        hz₀.2.le.trans hdnext_le⟩
    rw [← hpart.isCover.biUnion_Icc] at hyR
    obtain ⟨Q, hQP, hQmem⟩ := Set.mem_iUnion₂.mp hyR
    have hQioo : (Fin.snoc y z₀ : Fin 3 → ℝ) ∈ Box.Ioo Q := by
      by_contra hnotIoo
      exact hnot (Set.mem_biUnion hQP (frontier_boxIcc Q ▸ ⟨hQmem, hnotIoo⟩))
    obtain ⟨hyQ, hQlo, hQhi⟩ := snoc_mem_boxIoo_iff.mp hQioo
    have hQlo_le : Q.lower 2 ≤ d₂ := by
      by_contra hlt; push Not at hlt
      exact hgap _ (mem_zEndpoints_of_lower hQP) ⟨hlt, hQlo.trans hz₀.2⟩
    rcases lt_or_eq_of_le hQlo_le with hlt | heq
    · obtain ⟨z', hz'1, hz'2⟩ := exists_between (max_lt hd₁d₂ hlt)
      have hz'Q : (Fin.snoc y z' : Fin 3 → ℝ) ∈ Box.Ioo Q := snoc_mem_boxIoo_iff.mpr
        ⟨hyQ, (le_max_right _ _).trans_lt hz'1, hz'2.trans (hz₀.1.trans hQhi)⟩
      have hz'wall := hwall y (boxFace_subset_frontier hy) z'
        ⟨(le_max_left _ _).trans hz'1.le, hz'2.le⟩
      exact not_mem_biUnion_frontier_of_mem_boxIoo hpart hQP hz'Q hz'wall
    · exact huncross ⟨Q, mem_levelAbove3_iff.mpr ⟨hQP, heq⟩, ⟨y, hyQ, hy⟩⟩
  exact snoc_mem_frontier_Icc_of_gap hgap hz₀ hmem0

/-- By maximality of `d₂`, at least one side of `M₁` is crossed at level `d₂`. -/
private lemma exists_sideCrossed {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition R P) {d₁ d₂ : ℝ} {M₁ : Box (Fin 2)}
    (hd₂ : d₂ < R.upper 2) (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁)
    (hmax : ∀ d' > d₂, ¬ IsVirtualMaximalSurface3 R P d₁ d' M₁) :
    ∃ (i : Fin 2) (b : Bool), SideCrossed P d₂ M₁ i b := by
  by_contra hnone; push Not at hnone
  obtain ⟨d_next, hdnext, hdnext_le, hgap⟩ := exists_next_zEndpoint (P := P) hd₂
  obtain ⟨hd₁lo, hd₁d₂, _, hMsubR, hwall⟩ := isVirtualMaximalSurface3_def R P d₁ d₂ M₁ ▸ hvm
  refine hmax d_next hdnext ?_
  rw [isVirtualMaximalSurface3_def]
  refine ⟨hd₁lo, hd₁d₂.trans hdnext, hdnext_le, hMsubR, fun y hy z hz ↦ ?_⟩
  by_cases hzd : z ≤ d₂
  · exact hwall y hy z ⟨hz.1, hzd⟩
  · push Not at hzd
    obtain ⟨hyM, i, hi | hi⟩ := mem_frontier_boxIcc_iff.mp hy
    · exact uncrossed_side_wall_above hpart hvm hdnext hdnext_le hgap (hnone i false)
        y (mem_boxFace_iff.mpr ⟨hyM, by simpa using hi⟩) z ⟨hzd.le, hz.2⟩
    · exact uncrossed_side_wall_above hpart hvm hdnext hdnext_le hgap (hnone i true)
        y (mem_boxFace_iff.mpr ⟨hyM, by simpa using hi⟩) z ⟨hzd.le, hz.2⟩

/-- No box extending strictly below `d₂` can cross a side of `M₁` in its open projection. -/
private lemma not_cross_side_below {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition R P) {d₁ d₂ : ℝ} {M₁ : Box (Fin 2)}
    (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁) {i : Fin 2} {b : Bool}
    {Q : Box (Fin 3)} (hQP : Q ∈ P) (hlo2 : Q.lower 2 < d₂) (hhi2 : d₂ ≤ Q.upper 2)
    {t : ℝ} (ht : t ∈ Set.Ioo (M₁.lower (otherCoord i)) (M₁.upper (otherCoord i)))
    (he : sideCoord M₁ i b ∈ Set.Ioo (Q.lower i.castSucc) (Q.upper i.castSucc))
    (htQ : t ∈ Set.Icc (Q.lower (otherCoord i).castSucc) (Q.upper (otherCoord i).castSucc)) :
    False := by
  obtain ⟨_, hd₁d₂, _, _, hwall⟩ := isVirtualMaximalSurface3_def R P d₁ d₂ M₁ ▸ hvm
  set j := otherCoord i
  have hlo_lt_hi : max (M₁.lower j) (Q.lower j.castSucc) < min (M₁.upper j) (Q.upper j.castSucc) :=
    lt_min (max_lt (M₁.lower_lt_upper j) (htQ.1.trans_lt ht.2))
      (max_lt (ht.1.trans_le htQ.2) (Q.lower_lt_upper j.castSucc))
  obtain ⟨t', ht'1, ht'2⟩ := exists_between hlo_lt_hi
  have ht'M : M₁.lower j ≤ t' ∧ t' ≤ M₁.upper j :=
    ⟨(le_max_left _ _).trans ht'1.le, ht'2.le.trans (min_le_left _ _)⟩
  have ht'Q : Q.lower j.castSucc < t' ∧ t' < Q.upper j.castSucc :=
    ⟨(le_max_right _ _).trans_lt ht'1, ht'2.trans_le (min_le_right _ _)⟩
  obtain ⟨z', hz'lo, hz'hi⟩ := exists_between (max_lt hd₁d₂ hlo2)
  have hmemIoo : (Fin.snoc (mkPt2 i (sideCoord M₁ i b) t') z' : Fin 3 → ℝ) ∈ Box.Ioo Q :=
    snoc_mem_boxIoo_iff.mpr ⟨mkPt2_mem_boxIoo_iff.mpr
      ⟨by rw [box_face2_lower, box_face2_upper]; exact he,
       by rw [box_face2_lower, box_face2_upper]; exact ht'Q⟩,
      (le_max_right _ _).trans_lt hz'lo, hz'hi.trans_le hhi2⟩
  have hmemWall := hwall (mkPt2 i (sideCoord M₁ i b) t')
    (boxFace_subset_frontier (b := b) (mkPt2_mem_boxFace_iff.mpr ht'M)) z'
    ⟨(le_max_left _ _).trans hz'lo.le, hz'hi.le⟩
  exact not_mem_biUnion_frontier_of_mem_boxIoo hpart hQP hmemIoo hmemWall

/-- An uncrossed side of `M₁` is never intersected by the open interior of any maximal surface
on level `d₂`. -/
private lemma disjoint_boxIoo_boxFace_of_not_sideCrossed {R : Box (Fin 3)}
    {P : Finset (Box (Fin 3))} (hmin : IsMinimalLocallyRegulated R P)
    {d₁ d₂ : ℝ} {M₁ N : Box (Fin 2)} (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁)
    (hN : IsMaximalSurface3 R P d₂ (Box.Icc N))
    {i : Fin 2} {b : Bool} (huncross : ¬ SideCrossed P d₂ M₁ i b) :
    Disjoint (Box.Ioo N) (boxFace M₁ i b) := by
  classical
  have hpart : IsLocallyRegulatedPartition R P := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  have hminpt := (isMinimalLocallyRegulated_def R P ▸ hmin).2
  obtain ⟨_, _, _, hMsubR, _⟩ := isVirtualMaximalSurface3_def R P d₁ d₂ M₁ ▸ hvm
  obtain ⟨hd₂lo, hd₂hi, _⟩ := isLevel3_def R P d₂ ▸ (isMaximalSurface3_def R P d₂ _ ▸ hN).1
  rw [Set.disjoint_left]
  intro y hyN hyF
  set j := otherCoord i
  set e := sideCoord M₁ i b
  have hye : y i = e := (mem_boxFace_iff.mp hyF).2
  have hyM : M₁.lower j ≤ y j ∧ y j ≤ M₁.upper j :=
    mem_boxIcc_iff.mp (mem_boxFace_iff.mp hyF).1 j
  have hyN_i := mem_boxIoo_iff.mp hyN i
  have hyN_j := mem_boxIoo_iff.mp hyN j
  have heN : N.lower i < e ∧ e < N.upper i := by simpa [hye] using hyN_i
  have hlo_lt_hi : max (M₁.lower j) (N.lower j) < min (M₁.upper j) (N.upper j) :=
    lt_min (max_lt (M₁.lower_lt_upper j) (hyN_j.1.trans_le hyM.2))
      (max_lt (hyM.1.trans_lt hyN_j.2) (N.lower_lt_upper j))
  let E : Finset ℝ := (P.image fun Q ↦ Q.lower j.castSucc) ∪ (P.image fun Q ↦ Q.upper j.castSucc)
  have hinf : (Set.Ioo (max (M₁.lower j) (N.lower j)) (min (M₁.upper j) (N.upper j)) \
      (E : Set ℝ)).Nonempty :=
    ((Set.Ioo_infinite hlo_lt_hi).sdiff E.finite_toSet).nonempty
  obtain ⟨t, htIoo, htE⟩ := hinf
  have htM : t ∈ Set.Ioo (M₁.lower j) (M₁.upper j) :=
    ⟨(le_max_left _ _).trans_lt htIoo.1, htIoo.2.trans_le (min_le_left _ _)⟩
  have htN : t ∈ Set.Ioo (N.lower j) (N.upper j) :=
    ⟨(le_max_right _ _).trans_lt htIoo.1, htIoo.2.trans_le (min_le_right _ _)⟩
  let x₂ : Fin 2 → ℝ := mkPt2 i e t
  let x : Fin 3 → ℝ := Fin.snoc x₂ d₂
  have hNsubR : Box.Icc N ⊆ Box.Icc (R.face 2) := by
    refine (isMaximalSurface3_def R P d₂ _ ▸ hN).2.1.trans ?_
    rw [levelUnion3_def]
    exact Set.iUnion₂_subset fun Q hQ ↦
      Box.le_iff_Icc.mp (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelow3_iff.mp hQ).1) 2)
  have hxR : x ∈ Box.Ioo R := snoc_mem_boxIoo_iff.mpr ⟨mem_boxIoo_iff.mpr fun k ↦ by
    rcases fin2_eq_or_other i k with hki | hkj
    · rw [hki]
      have h1 := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hNsubR)
      exact ⟨lt_of_le_of_lt (h1.1 i) (by simpa [x₂, mkPt2_self] using heN.1),
        lt_of_lt_of_le (by simpa [x₂, mkPt2_self] using heN.2) (h1.2 i)⟩
    · rw [hkj]
      have h1 := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hMsubR)
      exact ⟨lt_of_le_of_lt (h1.1 j) (by simpa [x₂, j, mkPt2_other] using htM.1),
        lt_of_lt_of_le (by simpa [x₂, j, mkPt2_other] using htM.2) (h1.2 j)⟩, hd₂lo, hd₂hi⟩
  have hnotBdy : ¬ IsBoundaryVec (P : Set (Box (Fin 3))) x j.castSucc := by
    rw [isBoundaryVec_def]
    rintro ⟨Q, hQP, _, hne⟩
    have hxQ : x j.castSucc = Q.lower j.castSucc ∨ x j.castSucc = Q.upper j.castSucc := by
      rw [boundaryIncidence_def] at hne
      split_ifs at hne with h1 h2
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd rfl hne
    have hxj : x j.castSucc = t := by simp [x, x₂, j, mkPt2_other]
    rw [hxj] at hxQ
    refine htE (Finset.mem_coe.mpr (Finset.mem_union.mpr ?_))
    rcases hxQ with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨Q, hQP, h.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨Q, hQP, h.symm⟩)
  have hbr_le : boundaryRank (P : Set (Box (Fin 3))) x ≤ 2 := by
    rw [boundaryRank_def]
    have hsub : boundaryVecs (P : Set (Box (Fin 3))) x ⊆ Finset.univ.erase j.castSucc := by
      intro k hk
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hnotBdy (hEq ▸ (mem_boundaryVecs_iff.mp hk)),
        Finset.mem_univ k⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hnu_le3 : partitionNum (P : Set (Box (Fin 3))) x ≤ 3 := by
    rw [hminpt x hxR]; omega
  obtain ⟨ε₀, hε₀, hfar⟩ := exists_box_avoid_radius P x
  let G : Finset ℝ := {ε₀, e - N.lower i, N.upper i - e}
  obtain ⟨δ, hδpos, hgap⟩ := exists_gap_gt G 0
  have hδle : δ ≤ ε₀ := by linarith [hgap ε₀ (by simp [G]) hε₀]
  have hδlo : N.lower i < e - δ := by
    linarith [hgap (e - N.lower i) (by simp [G]) (sub_pos.mpr heN.1)]
  have hδhi : e + δ < N.upper i := by
    linarith [hgap (N.upper i - e) (by simp [G]) (sub_pos.mpr heN.2)]
  have hptN : ∀ s : Bool, mkPt2 i (if s then e + δ else e - δ) t ∈ levelUnion3 P d₂ := fun s ↦
    (isMaximalSurface3_def R P d₂ _ ▸ hN).2.1 (Box.Ioo_subset_Icc N (mkPt2_mem_boxIoo_iff.mpr
      ⟨by cases s <;> simp <;> constructor <;> linarith, htN⟩))
  have hclose : ∀ s : Bool, ∀ k : Fin 3,
      |(Fin.snoc (mkPt2 i (if s then e + δ else e - δ) t) d₂ : Fin 3 → ℝ) k - x k| ≤ ε₀ := by
    intro s k
    refine Fin.lastCases ?_ (fun m ↦ ?_) k
    · change |(Fin.snoc _ d₂ : Fin 3 → ℝ) 2 - (Fin.snoc _ d₂ : Fin 3 → ℝ) 2| ≤ ε₀
      simp [snoc_2, hε₀.le]
    · simp only [x, x₂, snoc_castSucc]
      rcases fin2_eq_or_other i m with hmi | hmj
      · rw [hmi]; cases s <;> simp [mkPt2_self, abs_of_pos hδpos, hδle]
      · rw [hmj]; simp [mkPt2_other, hε₀.le]
  have hpickB : ∀ s : Bool, ∃ Q ∈ levelBelow3 P d₂,
      mkPt2 i (if s then e + δ else e - δ) t ∈ Box.Icc (Q.face 2) ∧ x ∈ Box.Icc Q := by
    intro s
    obtain ⟨Q, hQ, hmem⟩ := Set.mem_iUnion₂.mp (levelUnion3_def P d₂ ▸ hptN s)
    obtain ⟨hQP, hQup⟩ := mem_levelBelow3_iff.mp hQ
    refine ⟨Q, hQ, hmem, ?_⟩
    by_contra hnot
    exact hfar Q hQP hnot _ (hclose s) (snoc_mem_boxIcc_iff.mpr
      ⟨hmem, hQup ▸ (Q.lower_lt_upper 2).le, hQup.ge⟩)
  have hpickA : ∀ s : Bool, ∃ Q ∈ levelAbove3 P d₂,
      mkPt2 i (if s then e + δ else e - δ) t ∈ Box.Icc (Q.face 2) ∧ x ∈ Box.Icc Q := by
    intro s
    have hptA := levelUnion3_eq_levelAbove3 hpart ⟨hd₂lo, hd₂hi⟩ ▸ hptN s
    obtain ⟨Q, hQ, hmem⟩ := Set.mem_iUnion₂.mp hptA
    obtain ⟨hQP, hQlo⟩ := mem_levelAbove3_iff.mp hQ
    refine ⟨Q, hQ, hmem, ?_⟩
    by_contra hnot
    exact hfar Q hQP hnot _ (hclose s) (snoc_mem_boxIcc_iff.mpr
      ⟨hmem, hQlo.le, hQlo ▸ (Q.lower_lt_upper 2).le⟩)
  obtain ⟨B₁, hB₁, hB₁p, hxB₁⟩ := hpickB true
  obtain ⟨B₂, hB₂, hB₂p, hxB₂⟩ := hpickB false
  obtain ⟨A₁, hA₁, hA₁p, hxA₁⟩ := hpickA true
  obtain ⟨A₂, hA₂, hA₂p, hxA₂⟩ := hpickA false
  have hBne : B₁ ≠ B₂ := by
    rintro rfl
    have h1 := mem_boxIcc_iff.mp hB₁p i; have h2 := mem_boxIcc_iff.mp hB₂p i
    simp only [mkPt2_self, ↓reduceIte, Bool.false_eq_true,
      box_face2_lower, box_face2_upper] at h1 h2
    have hxB := mem_boxIcc_iff.mp hxB₁ j.castSucc
    simp only [x, x₂, j, snoc_castSucc, mkPt2_other] at hxB
    exact not_cross_side_below hpart hvm (mem_levelBelow3_iff.mp hB₁).1
      ((mem_levelBelow3_iff.mp hB₁).2 ▸ B₁.lower_lt_upper 2)
      (mem_levelBelow3_iff.mp hB₁).2.ge htM ⟨by linarith, by linarith⟩ hxB
  have hAne : A₁ ≠ A₂ := by
    rintro rfl
    have h1 := mem_boxIcc_iff.mp hA₁p i; have h2 := mem_boxIcc_iff.mp hA₂p i
    simp only [mkPt2_self, ↓reduceIte, Bool.false_eq_true,
      box_face2_lower, box_face2_upper] at h1 h2
    have hxAj := mem_boxIcc_iff.mp hxA₁ j.castSucc
    simp only [x, x₂, j, snoc_castSucc, mkPt2_other] at hxAj
    have hlo_ne : t ≠ A₁.lower j.castSucc := fun hEq ↦ htE (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨A₁, (mem_levelAbove3_iff.mp hA₁).1, hEq.symm⟩)))
    have hhi_ne : t ≠ A₁.upper j.castSucc := fun hEq ↦ htE (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨A₁, (mem_levelAbove3_iff.mp hA₁).1, hEq.symm⟩)))
    refine huncross ⟨A₁, hA₁, x₂, mkPt2_mem_boxIoo_iff.mpr
      ⟨by rw [box_face2_lower, box_face2_upper]; exact ⟨by linarith, by linarith⟩,
       by rw [box_face2_lower, box_face2_upper]
          exact ⟨lt_of_le_of_ne hxAj.1 hlo_ne.symm, lt_of_le_of_ne hxAj.2 hhi_ne⟩⟩,
      mkPt2_mem_boxFace_iff.mpr ⟨htM.1.le, htM.2.le⟩⟩
  have hBA : ∀ B A : Box (Fin 3), B ∈ levelBelow3 P d₂ → A ∈ levelAbove3 P d₂ → B ≠ A := by
    intro B A hB hA hEq; subst hEq
    linarith [(mem_levelBelow3_iff.mp hB).2, (mem_levelAbove3_iff.mp hA).2, B.lower_lt_upper 2]
  let F : Finset (Box (Fin 3)) := {B₁, B₂, A₁, A₂}
  have hFcard : F.card = 4 := by
    have h13 := hBA _ _ hB₁ hA₁; have h14 := hBA _ _ hB₁ hA₂
    have h23 := hBA _ _ hB₂ hA₁; have h24 := hBA _ _ hB₂ hA₂
    simp [F, hBne, hAne, h13, h14, h23, h24]
  have hFsub : F ⊆ P.filter fun Q ↦ x ∈ Box.Icc Q := by
    intro Q hQ; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨(mem_levelBelow3_iff.mp hB₁).1, hxB₁⟩
    · exact Finset.mem_filter.mpr ⟨(mem_levelBelow3_iff.mp hB₂).1, hxB₂⟩
    · exact Finset.mem_filter.mpr ⟨(mem_levelAbove3_iff.mp hA₁).1, hxA₁⟩
    · exact Finset.mem_filter.mpr ⟨(mem_levelAbove3_iff.mp hA₂).1, hxA₂⟩
  have h4le : 4 ≤ partitionNum (P : Set (Box (Fin 3))) x := by
    rw [partitionNum_finset]; simpa [hFcard] using Finset.card_le_card hFsub
  omega

/-! ### 4. Crossed Sides Are Completely Covered by `levelAbove3` Crossers -/

/-- Local 5-box step (Figure 4): if `Q₁ ∈ levelAbove3 P d₂` crosses side `(i, b)` of `M₁` and
has an edge at `t₀ ∈ (M₁.lower j, M₁.upper j)`, then some `Q₂ ∈ levelAbove3 P d₂` crosses side
`(i, b)` from the opposite side of `t₀`. -/
private lemma exists_adjacent_crosser {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hmin : IsMinimalLocallyRegulated R P) {d₁ d₂ : ℝ} {M₁ : Box (Fin 2)}
    (hd₂ : d₂ < R.upper 2) (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁)
    {i : Fin 2} {b : Bool} {Q₁ : Box (Fin 3)} (hQ₁ : Q₁ ∈ levelAbove3 P d₂)
    (heQ₁ : sideCoord M₁ i b ∈ Set.Ioo (Q₁.lower i.castSucc) (Q₁.upper i.castSucc))
    {s : Bool} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (M₁.lower (otherCoord i)) (M₁.upper (otherCoord i)))
    (hside : if s then Q₁.upper (otherCoord i).castSucc = t₀
      else Q₁.lower (otherCoord i).castSucc = t₀) :
    ∃ Q₂ ∈ levelAbove3 P d₂,
      sideCoord M₁ i b ∈ Set.Ioo (Q₂.lower i.castSucc) (Q₂.upper i.castSucc) ∧
      (if s then Q₂.lower (otherCoord i).castSucc = t₀ ∧ t₀ < Q₂.upper (otherCoord i).castSucc
       else Q₂.upper (otherCoord i).castSucc = t₀ ∧ Q₂.lower (otherCoord i).castSucc < t₀) := by
  classical
  have hpart : IsLocallyRegulatedPartition R P := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  have hminpt := (isMinimalLocallyRegulated_def R P ▸ hmin).2
  obtain ⟨hd₁lo, hd₁d₂, _, hMsubR, _⟩ := isVirtualMaximalSurface3_def R P d₁ d₂ M₁ ▸ hvm
  obtain ⟨hQ₁P, hQ₁lo2⟩ := mem_levelAbove3_iff.mp hQ₁
  set j := otherCoord i
  set e := sideCoord M₁ i b
  let x₂ : Fin 2 → ℝ := mkPt2 i e t₀
  let x : Fin 3 → ℝ := Fin.snoc x₂ d₂
  have hQ₁R := Box.le_iff_bounds.mp (hpart.isCover.le_of_mem hQ₁P)
  have hMR := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hMsubR)
  have hxR : x ∈ Box.Ioo R := snoc_mem_boxIoo_iff.mpr ⟨mem_boxIoo_iff.mpr fun k ↦ by
    rcases fin2_eq_or_other i k with hki | hkj
    · rw [hki, box_face2_lower, box_face2_upper]
      exact ⟨lt_of_le_of_lt (hQ₁R.1 i.castSucc) (by simpa [x₂, mkPt2_self] using heQ₁.1),
        lt_of_lt_of_le (by simpa [x₂, mkPt2_self] using heQ₁.2) (hQ₁R.2 i.castSucc)⟩
    · rw [hkj]
      exact ⟨lt_of_le_of_lt (hMR.1 j) (by simpa [x₂, j, mkPt2_other] using ht₀.1),
        lt_of_lt_of_le (by simpa [x₂, j, mkPt2_other] using ht₀.2) (hMR.2 j)⟩,
    hd₁lo.trans_lt hd₁d₂, hd₂⟩
  have hnu_le4 : partitionNum (P : Set (Box (Fin 3))) x ≤ 4 := by
    rw [hminpt x hxR]; have := boundaryRank_le (P : Set (Box (Fin 3))) x; omega
  obtain ⟨ε₀, hε₀, hfar⟩ := exists_box_avoid_radius P x
  let G : Finset ℝ :=
    {ε₀, e - Q₁.lower i.castSucc, Q₁.upper i.castSucc - e,
     Q₁.upper j.castSucc - Q₁.lower j.castSucc, Q₁.upper 2 - d₂,
     e - R.lower i.castSucc, R.upper i.castSucc - e,
     t₀ - R.lower j.castSucc, R.upper j.castSucc - t₀,
     d₂ - R.lower 2, R.upper 2 - d₂}
  obtain ⟨δ, hδpos, hgap⟩ := exists_gap_gt G 0
  have hδ_le_ε : δ ≤ ε₀ := by linarith [hgap ε₀ (by simp [G]) hε₀]
  have hδ_e1 : Q₁.lower i.castSucc < e - δ := by
    linarith [hgap (e - Q₁.lower i.castSucc) (by simp [G]) (sub_pos.mpr heQ₁.1)]
  have hδ_e2 : e + δ < Q₁.upper i.castSucc := by
    linarith [hgap (Q₁.upper i.castSucc - e) (by simp [G]) (sub_pos.mpr heQ₁.2)]
  have hδ_j : δ < Q₁.upper j.castSucc - Q₁.lower j.castSucc := by
    linarith [hgap (Q₁.upper j.castSucc - Q₁.lower j.castSucc) (by simp [G])
      (sub_pos.mpr (Q₁.lower_lt_upper j.castSucc))]
  have hδ_z : d₂ + δ < Q₁.upper 2 := by
    linarith [hgap (Q₁.upper 2 - d₂) (by simp [G]) (sub_pos.mpr (hQ₁lo2 ▸ Q₁.lower_lt_upper 2))]
  let oct (a b' c : Bool) : Fin 3 → ℝ :=
    Fin.snoc (mkPt2 i (if a then e + δ else e - δ) (if b' then t₀ + δ else t₀ - δ))
      (if c then d₂ + δ else d₂ - δ)
  have hδ_R : ∀ a b' c : Bool, oct a b' c ∈ Box.Icc R := by
    intro a b' c
    refine snoc_mem_boxIcc_iff.mpr ⟨mkPt2_mem_boxIcc_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [box_face2_lower, box_face2_upper]
      have h1 := hgap (e - R.lower i.castSucc) (by simp [G])
        (sub_pos.mpr ((hQ₁R.1 i.castSucc).trans_lt heQ₁.1))
      have h2 := hgap (R.upper i.castSucc - e) (by simp [G])
        (sub_pos.mpr (heQ₁.2.trans_le (hQ₁R.2 i.castSucc)))
      cases a <;> simp <;> constructor <;> linarith
    · rw [box_face2_lower, box_face2_upper]
      have hxRj := mem_boxIoo_iff.mp hxR j.castSucc
      simp only [x, x₂, j, snoc_castSucc, mkPt2_other] at hxRj
      have h1 := hgap (t₀ - R.lower j.castSucc) (by simp [G]) (sub_pos.mpr hxRj.1)
      have h2 := hgap (R.upper j.castSucc - t₀) (by simp [G]) (sub_pos.mpr hxRj.2)
      cases b' <;> simp <;> constructor <;> linarith
    · have h1 := hgap (d₂ - R.lower 2) (by simp [G]) (sub_pos.mpr (hd₁lo.trans_lt hd₁d₂))
      have h2 := hgap (R.upper 2 - d₂) (by simp [G]) (sub_pos.mpr hd₂)
      cases c <;> simp <;> constructor <;> linarith
  have hpick : ∀ a b' c : Bool, ∃ Q ∈ P, oct a b' c ∈ Box.Icc Q ∧ x ∈ Box.Icc Q := by
    intro a b' c
    have hmemR : oct a b' c ∈ Box.Icc R := hδ_R a b' c
    rw [← hpart.isCover.biUnion_Icc] at hmemR
    obtain ⟨Q, hQP, hQmem⟩ := Set.mem_iUnion₂.mp hmemR
    refine ⟨Q, hQP, hQmem, ?_⟩
    by_contra hnot
    refine hfar Q hQP hnot (oct a b' c) (fun k ↦ Fin.lastCases ?_ (fun m ↦ ?_) k) hQmem
    · change |(oct a b' c) 2 - x 2| ≤ ε₀
      cases c <;> simp [oct, x, snoc_2, abs_of_pos hδpos, hδ_le_ε]
    · simp only [oct, x, x₂, snoc_castSucc]
      rcases fin2_eq_or_other i m with hmi | hmj
      · rw [hmi]; cases a <;> simp [mkPt2_self, abs_of_pos hδpos, hδ_le_ε]
      · rw [hmj]; cases b' <;> simp [mkPt2_other, abs_of_pos hδpos, hδ_le_ε]
  have hoct_Q₁ : ∀ a : Bool, oct a (!s) true ∈ Box.Ioo Q₁ := fun a ↦ by
    refine snoc_mem_boxIoo_iff.mpr ⟨mkPt2_mem_boxIoo_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [box_face2_lower, box_face2_upper]; cases a <;> simp <;> constructor <;> linarith
    · rw [box_face2_lower, box_face2_upper]
      cases s <;> simp at hside ⊢ <;> constructor <;> linarith
    · simp; constructor <;> linarith
  obtain ⟨Bp, hBpP, hBpo, hxBp⟩ := hpick true s true
  obtain ⟨Bm, hBmP, hBmo, hxBm⟩ := hpick false s true
  obtain ⟨Cp, hCpP, hCpo, hxCp⟩ := hpick true (!s) false
  obtain ⟨Cm, hCmP, hCmo, hxCm⟩ := hpick false (!s) false
  have hxQ₁ : x ∈ Box.Icc Q₁ := snoc_mem_boxIcc_iff.mpr ⟨mkPt2_mem_boxIcc_iff.mpr
    ⟨by rw [box_face2_lower, box_face2_upper]; exact ⟨heQ₁.1.le, heQ₁.2.le⟩,
     by rw [box_face2_lower, box_face2_upper]
        cases s <;> simp at hside <;> constructor <;> linarith [Q₁.lower_lt_upper j.castSucc]⟩,
    hQ₁lo2.le, hQ₁lo2 ▸ (Q₁.lower_lt_upper 2).le⟩
  have hQ₁_ne_B : ∀ {a : Bool} {Q : Box (Fin 3)}, oct a s true ∈ Box.Icc Q → Q₁ ≠ Q := by
    rintro a Q hQ rfl
    have h := mem_boxIcc_iff.mp hQ j.castSucc; simp only [oct, j, snoc_castSucc, mkPt2_other] at h
    cases s <;> simp at hside h <;> linarith
  have hQ₁_ne_C : ∀ {a : Bool} {Q : Box (Fin 3)}, oct a (!s) false ∈ Box.Icc Q → Q₁ ≠ Q := by
    rintro a Q hQ rfl
    have h := mem_boxIcc_iff.mp hQ 2; simp only [oct, snoc_2, Bool.false_eq_true, ↓reduceIte] at h
    linarith
  have hQ₁_ne_Bp : Q₁ ≠ Bp := hQ₁_ne_B hBpo
  have hQ₁_ne_Bm : Q₁ ≠ Bm := hQ₁_ne_B hBmo
  have hQ₁_ne_Cp : Q₁ ≠ Cp := hQ₁_ne_C hCpo
  have hQ₁_ne_Cm : Q₁ ≠ Cm := hQ₁_ne_C hCmo
  have hCp_side : Cp.lower i.castSucc = e := by
    have h1 := mem_boxIcc_iff.mp hxCp i.castSucc; have h2 := mem_boxIcc_iff.mp hCpo i.castSucc
    have h3 := mem_boxIcc_iff.mp hxCp 2; have h4 := mem_boxIcc_iff.mp hCpo 2
    simp only [x, x₂, oct, snoc_castSucc, snoc_2, mkPt2_self, ↓reduceIte,
      Bool.false_eq_true] at h1 h2 h3 h4
    refine le_antisymm h1.1 ?_; by_contra hlt; push Not at hlt
    have hxCpj := mem_boxIcc_iff.mp hxCp j.castSucc
    simp only [x, x₂, j, snoc_castSucc, mkPt2_other] at hxCpj
    exact not_cross_side_below hpart hvm hCpP (by linarith) h3.2 ht₀ ⟨hlt, by linarith⟩ hxCpj
  have hCm_side : Cm.upper i.castSucc = e := by
    have h1 := mem_boxIcc_iff.mp hxCm i.castSucc; have h2 := mem_boxIcc_iff.mp hCmo i.castSucc
    have h3 := mem_boxIcc_iff.mp hxCm 2; have h4 := mem_boxIcc_iff.mp hCmo 2
    simp only [x, x₂, oct, snoc_castSucc, snoc_2, mkPt2_self, ↓reduceIte,
      Bool.false_eq_true] at h1 h2 h3 h4
    refine le_antisymm ?_ h1.2; by_contra hlt; push Not at hlt
    have hxCmj := mem_boxIcc_iff.mp hxCm j.castSucc
    simp only [x, x₂, j, snoc_castSucc, mkPt2_other] at hxCmj
    exact not_cross_side_below hpart hvm hCmP (by linarith) h3.2 ht₀ ⟨by linarith, hlt⟩ hxCmj
  have hCp_ne_Cm : Cp ≠ Cm := by rintro rfl; linarith [Cp.lower_lt_upper i.castSucc]
  have hCp_ne_Bm : Cp ≠ Bm := by
    rintro rfl; have h := mem_boxIcc_iff.mp hBmo i.castSucc
    simp only [oct, snoc_castSucc, mkPt2_self, Bool.false_eq_true, ↓reduceIte] at h; linarith
  have hCm_ne_Bp : Cm ≠ Bp := by
    rintro rfl; have h := mem_boxIcc_iff.mp hBpo i.castSucc
    simp only [oct, snoc_castSucc, mkPt2_self, ↓reduceIte] at h; linarith
  have hC_ne_B : ∀ (a : Bool) {C B : Box (Fin 3)}, C ∈ P → Q₁ ≠ C →
      oct a (!s) false ∈ Box.Icc C → oct a s true ∈ Box.Icc B → C ≠ B := by
    rintro a C B hCP hne hCo hBo rfl
    have hmem : oct a (!s) true ∈ Box.Icc C := mem_boxIcc_iff.mpr fun k ↦ by
      refine Fin.lastCases ?_ (fun m ↦ ?_) k
      · have h := mem_boxIcc_iff.mp hBo 2; simpa [oct, snoc_2] using h
      · rcases fin2_eq_or_other i m with hmi | hmj
        · rw [hmi]; have h := mem_boxIcc_iff.mp hBo i.castSucc
          simpa [oct, snoc_castSucc, mkPt2_self] using h
        · rw [hmj]; have h := mem_boxIcc_iff.mp hCo j.castSucc
          simpa [oct, j, snoc_castSucc, mkPt2_other] using h
    have hcl : oct a (!s) true ∈ closure (Box.Ioo C) := by rw [closure_boxIoo]; exact hmem
    obtain ⟨w, hwQ₁, hwC⟩ :=
      mem_closure_iff.mp hcl (Box.Ioo Q₁) (isOpen_boxIoo Q₁) (hoct_Q₁ a)
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hQ₁P hCP hne) hwQ₁ hwC
  have hCp_ne_Bp : Cp ≠ Bp := hC_ne_B true hCpP hQ₁_ne_Cp hCpo hBpo
  have hCm_ne_Bm : Cm ≠ Bm := hC_ne_B false hCmP hQ₁_ne_Cm hCmo hBmo
  have hBp_eq_Bm : Bp = Bm := by
    by_contra hne
    let F : Finset (Box (Fin 3)) := {Q₁, Bp, Bm, Cp, Cm}
    have hFcard : F.card = 5 := by
      simp [F, hQ₁_ne_Bp, hQ₁_ne_Bm, hQ₁_ne_Cp, hQ₁_ne_Cm, hne,
        hCp_ne_Bp.symm, hCm_ne_Bp.symm, hCp_ne_Bm.symm, hCm_ne_Bm.symm, hCp_ne_Cm]
    have hFsub : F ⊆ P.filter fun Q ↦ x ∈ Box.Icc Q := by
      intro Q hQ; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hQ₁P, hxQ₁⟩
      · exact Finset.mem_filter.mpr ⟨hBpP, hxBp⟩
      · exact Finset.mem_filter.mpr ⟨hBmP, hxBm⟩
      · exact Finset.mem_filter.mpr ⟨hCpP, hxCp⟩
      · exact Finset.mem_filter.mpr ⟨hCmP, hxCm⟩
    have h5le : 5 ≤ partitionNum (P : Set (Box (Fin 3))) x := by
      rw [partitionNum_finset]; simpa [hFcard] using Finset.card_le_card hFsub
    omega
  subst hBp_eq_Bm
  have heBp : e ∈ Set.Ioo (Bp.lower i.castSucc) (Bp.upper i.castSucc) := by
    have h1 := mem_boxIcc_iff.mp hBpo i.castSucc
    have h2 := mem_boxIcc_iff.mp hBmo i.castSucc
    simp only [oct, snoc_castSucc, mkPt2_self, ↓reduceIte, Bool.false_eq_true] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hBp_lo2 : Bp.lower 2 = d₂ := by
    have hx2 := mem_boxIcc_iff.mp hxBp 2
    simp only [x, snoc_2] at hx2
    refine le_antisymm hx2.1 ?_
    by_contra hlt; push Not at hlt
    have hxBp_j := mem_boxIcc_iff.mp hxBp j.castSucc
    simp only [x, x₂, j, snoc_castSucc, mkPt2_other] at hxBp_j
    exact not_cross_side_below hpart hvm hBpP hlt hx2.2 ht₀ heBp hxBp_j
  have hBp_j : if s then Bp.lower j.castSucc = t₀ ∧ t₀ < Bp.upper j.castSucc
      else Bp.upper j.castSucc = t₀ ∧ Bp.lower j.castSucc < t₀ := by
    have hxj := mem_boxIcc_iff.mp hxBp j.castSucc
    have hoj := mem_boxIcc_iff.mp hBpo j.castSucc
    simp only [x, x₂, oct, j, snoc_castSucc, mkPt2_other] at hxj hoj
    have hnot_overlap : ¬(max (Q₁.lower j.castSucc) (Bp.lower j.castSucc) <
        min (Q₁.upper j.castSucc) (Bp.upper j.castSucc)) := by
      intro hlt
      have h2_ov : d₂ < min (Q₁.upper 2) (Bp.upper 2) :=
        lt_min (hQ₁lo2 ▸ Q₁.lower_lt_upper 2) (hBp_lo2 ▸ Bp.lower_lt_upper 2)
      obtain ⟨tj, htj1, htj2⟩ := exists_between hlt
      obtain ⟨tz, htz1, htz2⟩ := exists_between h2_ov
      let p : Fin 3 → ℝ := Fin.snoc (mkPt2 i e tj) tz
      have hpQ₁ : p ∈ Box.Ioo Q₁ := snoc_mem_boxIoo_iff.mpr ⟨mkPt2_mem_boxIoo_iff.mpr
        ⟨by rw [box_face2_lower, box_face2_upper]; exact heQ₁,
         by rw [box_face2_lower, box_face2_upper]
            exact ⟨(le_max_left _ _).trans_lt htj1, htj2.trans_le (min_le_left _ _)⟩⟩,
        hQ₁lo2 ▸ htz1, htz2.trans_le (min_le_left _ _)⟩
      have hpBp : p ∈ Box.Ioo Bp := snoc_mem_boxIoo_iff.mpr ⟨mkPt2_mem_boxIoo_iff.mpr
        ⟨by rw [box_face2_lower, box_face2_upper]; exact heBp,
         by rw [box_face2_lower, box_face2_upper]
            exact ⟨(le_max_right _ _).trans_lt htj1, htj2.trans_le (min_le_right _ _)⟩⟩,
        hBp_lo2 ▸ htz1, htz2.trans_le (min_le_right _ _)⟩
      exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hQ₁P hBpP hQ₁_ne_Bp) hpQ₁ hpBp
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte] at hside hoj ⊢
      refine ⟨le_antisymm ?_ hxj.2, by linarith⟩
      by_contra hlt; push Not at hlt
      exact hnot_overlap (lt_min (max_lt (Q₁.lower_lt_upper j.castSucc) (by linarith))
        (max_lt (by linarith) (by linarith)))
    · simp only [↓reduceIte] at hside hoj ⊢
      refine ⟨le_antisymm hxj.1 ?_, by linarith⟩
      by_contra hlt; push Not at hlt
      exact hnot_overlap (lt_min (max_lt (Q₁.lower_lt_upper j.castSucc) (by linarith))
        (max_lt (by linarith) (by linarith)))
  exact ⟨Bp, mem_levelAbove3_iff.mpr ⟨hBpP, hBp_lo2⟩, heBp, hBp_j⟩

/-- If side `(i, b)` of `M₁` is crossed at level `d₂`, then the entire relative interior of
`boxFace M₁ i b` lies in `Box.Ioo N` for a maximal surface `N` on level `d₂`. -/
private lemma exists_maxSurface_containing_crossed_side {R : Box (Fin 3)}
    {P : Finset (Box (Fin 3))} (hmin : IsMinimalLocallyRegulated R P)
    {d₁ d₂ : ℝ} {M₁ : Box (Fin 2)} (hd₂ : d₂ < R.upper 2)
    (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁)
    {i : Fin 2} {b : Bool} (hcross : SideCrossed P d₂ M₁ i b) :
    ∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧
      N.lower i < sideCoord M₁ i b ∧ sideCoord M₁ i b < N.upper i ∧
      N.lower (otherCoord i) ≤ M₁.lower (otherCoord i) ∧
      M₁.upper (otherCoord i) ≤ N.upper (otherCoord i) := by
  classical
  have hpart : IsLocallyRegulatedPartition R P := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  obtain ⟨hd₁lo, hd₁d₂, _, _, _⟩ := isVirtualMaximalSurface3_def R P d₁ d₂ M₁ ▸ hvm
  have hd₂lo : R.lower 2 < d₂ := hd₁lo.trans_lt hd₁d₂
  set j := otherCoord i
  have hj_ne : j ≠ i := otherCoord_ne i
  set e := sideCoord M₁ i b
  let S : Finset (Box (Fin 3)) :=
    (levelAbove3 P d₂).filter fun Q ↦ Q.lower i.castSucc < e ∧ e < Q.upper i.castSucc
  obtain ⟨Q₀, hQ₀a, y₀, hy₀Q, hy₀F⟩ := hcross
  have hQ₀S : Q₀ ∈ S := Finset.mem_filter.mpr ⟨hQ₀a, by
    have h := mem_boxIoo_iff.mp hy₀Q i
    rw [box_face2_lower, box_face2_upper, (mem_boxFace_iff.mp hy₀F).2] at h
    exact h⟩
  have hlev : IsLevel3 R P d₂ :=
    (isLevel3_iff_exists_lower hpart ⟨hd₂lo, hd₂⟩).mpr ⟨Q₀, (mem_levelAbove3_iff.mp hQ₀a).1,
      (mem_levelAbove3_iff.mp hQ₀a).2⟩
  let I_S : Set ℝ := ⋃ Q ∈ S, Set.Icc (Q.lower j.castSucc) (Q.upper j.castSucc)
  have ht₁_ex : ∃ t₁ ∈ Set.Ioo (M₁.lower j) (M₁.upper j), t₁ ∈ I_S := by
    have hQ₀j := mem_boxIoo_iff.mp hy₀Q j
    rw [box_face2_lower, box_face2_upper] at hQ₀j
    have hMj := mem_boxIcc_iff.mp (mem_boxFace_iff.mp hy₀F).1 j
    have hlt : max (M₁.lower j) (Q₀.lower j.castSucc) < min (M₁.upper j) (Q₀.upper j.castSucc) :=
      lt_min (max_lt (M₁.lower_lt_upper j) (hQ₀j.1.trans_le hMj.2))
        (max_lt (hMj.1.trans_lt hQ₀j.2) (Q₀.lower_lt_upper j.castSucc))
    obtain ⟨t₁, ht₁1, ht₁2⟩ := exists_between hlt
    refine ⟨t₁, ⟨(le_max_left _ _).trans_lt ht₁1, ht₁2.trans_le (min_le_left _ _)⟩,
      Set.mem_biUnion hQ₀S ⟨(le_max_right _ _).trans ht₁1.le, ht₁2.le.trans (min_le_right _ _)⟩⟩
  obtain ⟨t₁, ht₁M, ht₁I⟩ := ht₁_ex
  have hIoo_sub : Set.Ioo (M₁.lower j) (M₁.upper j) ⊆ I_S := by
    intro t₂ ht₂M
    by_contra hnot
    rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
    · obtain ⟨Q₁, hQ₁S, hQ₁t₁⟩ := Set.mem_iUnion₂.mp ht₁I
      have hQ₁lt : Q₁.upper j.castSucc < t₂ := by
        by_contra hle; push Not at hle
        exact hnot (Set.mem_biUnion hQ₁S ⟨hQ₁t₁.1.trans h12.le, hle⟩)
      let T := S.filter fun Q ↦ t₁ ≤ Q.upper j.castSucc ∧ Q.upper j.castSucc < t₂
      have hTne : T.Nonempty := ⟨Q₁, Finset.mem_filter.mpr ⟨hQ₁S, hQ₁t₁.2, hQ₁lt⟩⟩
      let f : Box (Fin 3) → ℝ := fun Q ↦ Q.upper j.castSucc
      set t₀ : ℝ := (T.image f).max' (hTne.image f)
      obtain ⟨Qm, hQmT, hQmeq⟩ := Finset.mem_image.mp (Finset.max'_mem (T.image f) (hTne.image f))
      have hQmeq' : Qm.upper j.castSucc = t₀ := hQmeq
      obtain ⟨hQmS, hQm_ge, hQm_lt⟩ := Finset.mem_filter.mp hQmT
      obtain ⟨hQma, hQme⟩ := Finset.mem_filter.mp hQmS
      have ht₀M : t₀ ∈ Set.Ioo (M₁.lower j) (M₁.upper j) :=
        ⟨ht₁M.1.trans_le (hQmeq' ▸ hQm_ge), (hQmeq' ▸ hQm_lt).trans ht₂M.2⟩
      obtain ⟨Qn, hQna, hQne, hQnlo, hQnhi⟩ := exists_adjacent_crosser hmin hd₂ hvm hQma hQme
        (s := true) ht₀M hQmeq'
      have hQnS : Qn ∈ S := Finset.mem_filter.mpr ⟨hQna, hQne⟩
      have hQn_lt : Qn.upper j.castSucc < t₂ := by
        by_contra hle; push Not at hle
        exact hnot (Set.mem_biUnion hQnS ⟨hQnlo.le.trans (hQmeq' ▸ hQm_lt).le, hle⟩)
      have hQnT : Qn ∈ T := Finset.mem_filter.mpr
        ⟨hQnS, (hQmeq' ▸ hQm_ge).trans hQnhi.le, hQn_lt⟩
      have := Finset.le_max' (T.image f) (f Qn) (Finset.mem_image_of_mem f hQnT)
      dsimp only [f] at this; linarith
    · exact hnot ht₁I
    · obtain ⟨Q₁, hQ₁S, hQ₁t₁⟩ := Set.mem_iUnion₂.mp ht₁I
      have hQ₁gt : t₂ < Q₁.lower j.castSucc := by
        by_contra hle; push Not at hle
        exact hnot (Set.mem_biUnion hQ₁S ⟨hle, h21.le.trans hQ₁t₁.2⟩)
      let T := S.filter fun Q ↦ t₂ < Q.lower j.castSucc ∧ Q.lower j.castSucc ≤ t₁
      have hTne : T.Nonempty := ⟨Q₁, Finset.mem_filter.mpr ⟨hQ₁S, hQ₁gt, hQ₁t₁.1⟩⟩
      let f : Box (Fin 3) → ℝ := fun Q ↦ Q.lower j.castSucc
      set t₀ : ℝ := (T.image f).min' (hTne.image f)
      obtain ⟨Qm, hQmT, hQmeq⟩ := Finset.mem_image.mp (Finset.min'_mem (T.image f) (hTne.image f))
      have hQmeq' : Qm.lower j.castSucc = t₀ := hQmeq
      obtain ⟨hQmS, hQm_gt, hQm_le⟩ := Finset.mem_filter.mp hQmT
      obtain ⟨hQma, hQme⟩ := Finset.mem_filter.mp hQmS
      have ht₀M : t₀ ∈ Set.Ioo (M₁.lower j) (M₁.upper j) :=
        ⟨ht₂M.1.trans (hQmeq' ▸ hQm_gt), (hQmeq' ▸ hQm_le).trans_lt ht₁M.2⟩
      obtain ⟨Qn, hQna, hQne, hQnhi, hQnlo⟩ := exists_adjacent_crosser hmin hd₂ hvm hQma hQme
        (s := false) ht₀M hQmeq'
      have hQnS : Qn ∈ S := Finset.mem_filter.mpr ⟨hQna, hQne⟩
      have hQn_gt : t₂ < Qn.lower j.castSucc := by
        by_contra hle; push Not at hle
        exact hnot (Set.mem_biUnion hQnS ⟨hle, (hQmeq' ▸ hQm_gt).le.trans hQnhi.ge⟩)
      have hQnT : Qn ∈ T := Finset.mem_filter.mpr
        ⟨hQnS, hQn_gt, hQnlo.le.trans (hQmeq' ▸ hQm_le)⟩
      have := Finset.min'_le (T.image f) (f Qn) (Finset.mem_image_of_mem f hQnT)
      dsimp only [f] at this; linarith
  let G : Finset ℝ := S.biUnion fun Q ↦ {e - Q.lower i.castSucc, Q.upper i.castSucc - e}
  obtain ⟨δ, hδpos, hgap⟩ := exists_gap_gt G 0
  let Strip : Box (Fin 2) :=
    ⟨fun k ↦ if k = i then e - δ else M₁.lower j,
     fun k ↦ if k = i then e + δ else M₁.upper j,
     fun k ↦ by by_cases hk : k = i <;> simp [hk, M₁.lower_lt_upper j]; linarith⟩
  have hStrip_sub : Box.Ioo Strip ⊆ levelUnion3 P d₂ := by
    intro y hy
    rw [← levelUnion3_eq_levelAbove3 hpart ⟨hd₂lo, hd₂⟩]
    have hyi := mem_boxIoo_iff.mp hy i
    have hyj := mem_boxIoo_iff.mp hy j
    simp only [Strip, ↓reduceIte, hj_ne] at hyi hyj
    obtain ⟨Q, hQS, hyQj⟩ := Set.mem_iUnion₂.mp (hIoo_sub hyj)
    obtain ⟨hQa, hQe⟩ := Finset.mem_filter.mp hQS
    have h1 : δ < e - Q.lower i.castSucc := by
      have hmem : e - Q.lower i.castSucc ∈ G := Finset.mem_biUnion.mpr ⟨Q, hQS, by simp⟩
      linarith [hgap _ hmem (sub_pos.mpr hQe.1)]
    have h2 : δ < Q.upper i.castSucc - e := by
      have hmem : Q.upper i.castSucc - e ∈ G := Finset.mem_biUnion.mpr ⟨Q, hQS, by simp⟩
      linarith [hgap _ hmem (sub_pos.mpr hQe.2)]
    refine Set.mem_biUnion hQa (mem_boxIcc_iff.mpr fun k ↦ ?_)
    rcases fin2_eq_or_other i k with hki | hkj
    · rw [hki, box_face2_lower, box_face2_upper]; constructor <;> linarith
    · rw [hkj, box_face2_lower, box_face2_upper]; exact hyQj
  have hStrip_int : Box.Ioo Strip ⊆ interior (levelUnion3 P d₂) :=
    interior_maximal hStrip_sub (isOpen_boxIoo Strip)
  let mid : Fin 2 → ℝ := mkPt2 i e ((M₁.lower j + M₁.upper j) / 2)
  have hmidStrip : mid ∈ Box.Ioo Strip := mkPt2_mem_boxIoo_iff.mpr
    ⟨by simp [Strip, hδpos],
     by simp only [Strip, otherCoord_ne i, ↓reduceIte]
        constructor <;> linarith [M₁.lower_lt_upper j]⟩
  have hmidInt : mid ∈ interior (levelUnion3 P d₂) := hStrip_int hmidStrip
  let C := closure (connectedComponentIn (interior (levelUnion3 P d₂)) mid)
  have hCmax : IsMaximalSurface3 R P d₂ C :=
    (isMaximalSurface3_iff_connectedComponent R P d₂ C).mpr ⟨hlev, mid, hmidInt, rfl⟩
  obtain ⟨N, hNC⟩ := isBox_of_isMaximalSurface3 hmin hCmax
  have hNmax : IsMaximalSurface3 R P d₂ (Box.Icc N) := hNC ▸ hCmax
  have hStrip_N : Box.Ioo Strip ⊆ Box.Icc N := by
    rw [← hNC]
    exact ((isConnected_boxIoo Strip).2.subset_connectedComponentIn hmidStrip hStrip_int).trans
      subset_closure
  have hStrip_Icc_N : Box.Icc Strip ⊆ Box.Icc N := by
    rw [← closure_boxIoo Strip]
    exact (Box.isCompact_Icc N).isClosed.closure_subset_iff.mpr hStrip_N
  have hbounds := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hStrip_Icc_N)
  have hbi := hbounds.1 i; have hbu := hbounds.2 i
  have hbj1 := hbounds.1 j; have hbj2 := hbounds.2 j
  simp only [Strip, ↓reduceIte, hj_ne] at hbi hbu hbj1 hbj2
  exact ⟨N, hNmax, by linarith, by linarith, hbj1, hbj2⟩

/-! ### 5. Uniqueness of Maximal Surfaces and Proof of `\label{lem:maxsurface1}` -/

private lemma boxIoo_subset_connectedComponent_of_isMaximalSurface3 {R : Box (Fin 3)}
    {P : Finset (Box (Fin 3))} {d : ℝ} {N : Box (Fin 2)} {y : Fin 2 → ℝ}
    (hN : IsMaximalSurface3 R P d (Box.Icc N)) (hy : y ∈ interior (levelUnion3 P d))
    (hEq : Box.Icc N = closure (connectedComponentIn (interior (levelUnion3 P d)) y)) :
    Box.Ioo N ⊆ connectedComponentIn (interior (levelUnion3 P d)) y := by
  have hsub : Box.Ioo N ⊆ interior (levelUnion3 P d) :=
    interior_maximal ((Box.Ioo_subset_Icc N).trans (isMaximalSurface3_def R P d _ ▸ hN).2.1)
      (isOpen_boxIoo N)
  have hopen : IsOpen (connectedComponentIn (interior (levelUnion3 P d)) y) := by
    rw [isOpen_iff_forall_mem_open]
    intro u hu
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u
      (connectedComponentIn_subset _ _ hu)
    let B : Box (Fin 2) := ⟨fun k ↦ u k - ε / 2, fun k ↦ u k + ε / 2, fun _ ↦ by linarith⟩
    refine ⟨Box.Ioo B, ?_, isOpen_boxIoo B, mem_boxIoo_iff.mpr fun _ ↦ by
      dsimp [B]; constructor <;> linarith⟩
    rw [connectedComponentIn_eq hu]
    exact (isConnected_boxIoo B).2.subset_connectedComponentIn
      (mem_boxIoo_iff.mpr fun _ ↦ by dsimp [B]; constructor <;> linarith)
      fun v hv ↦ hball (by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro k; have hvk := mem_boxIoo_iff.mp hv k
        rw [Real.dist_eq, abs_lt]; dsimp [B] at hvk; constructor <;> linarith)
  have hcl : y ∈ closure (Box.Ioo N) := by
    rw [closure_boxIoo, hEq]; exact subset_closure (mem_connectedComponentIn hy)
  obtain ⟨z, hzC, hzN⟩ := mem_closure_iff.mp hcl _ hopen (mem_connectedComponentIn hy)
  rw [connectedComponentIn_eq hzC]
  exact (isConnected_boxIoo N).2.subset_connectedComponentIn hzN hsub

private lemma eq_of_isMaximalSurface3_of_inter_boxIoo {R : Box (Fin 3)}
    {P : Finset (Box (Fin 3))} {d : ℝ} {N₁ N₂ : Box (Fin 2)}
    (h₁ : IsMaximalSurface3 R P d (Box.Icc N₁)) (h₂ : IsMaximalSurface3 R P d (Box.Icc N₂))
    (hinter : (Box.Ioo N₁ ∩ Box.Ioo N₂).Nonempty) : N₁ = N₂ := by
  obtain ⟨_, y₁, hy₁, hEq₁⟩ := (isMaximalSurface3_iff_connectedComponent R P d _).mp h₁
  obtain ⟨_, y₂, hy₂, hEq₂⟩ := (isMaximalSurface3_iff_connectedComponent R P d _).mp h₂
  obtain ⟨w, hw₁, hw₂⟩ := hinter
  have h1 := boxIoo_subset_connectedComponent_of_isMaximalSurface3 h₁ hy₁ hEq₁ hw₁
  have h2 := boxIoo_subset_connectedComponent_of_isMaximalSurface3 h₂ hy₂ hEq₂ hw₂
  have hcomp : connectedComponentIn (interior (levelUnion3 P d)) y₁ =
      connectedComponentIn (interior (levelUnion3 P d)) y₂ := by
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
  exact Box.Icc.injective (hEq₁.trans ((congrArg closure hcomp).trans hEq₂.symm))

/-- Helper assembling conclusion (ii) for a single-axis extension `[lo, hi]` along `i` with
`[M₁.lower j, M₁.upper j]` unchanged along `j = otherCoord i`. -/
private lemma mk_single_axis_vms {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    {d₁ d₂ d₃ : ℝ} {M₁ : Box (Fin 2)} {i : Fin 2} {lo hi : ℝ}
    (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁)
    (hd₃gt : d₂ < d₃) (hd₃le : d₃ ≤ R.upper 2)
    (hlo_le : lo ≤ M₁.lower i) (hhi_ge : M₁.upper i ≤ hi)
    (hstrict : lo < M₁.lower i ∨ M₁.upper i < hi)
    (hlo_R : (R.face 2).lower i ≤ lo) (hhi_R : hi ≤ (R.face 2).upper i)
    (hwall_lo : ∀ y : Fin 2 → ℝ, y i = lo →
      M₁.lower (otherCoord i) ≤ y (otherCoord i) → y (otherCoord i) ≤ M₁.upper (otherCoord i) →
      ∀ z ∈ Set.Icc d₂ d₃, (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q))
    (hwall_hi : ∀ y : Fin 2 → ℝ, y i = hi →
      M₁.lower (otherCoord i) ≤ y (otherCoord i) → y (otherCoord i) ≤ M₁.upper (otherCoord i) →
      ∀ z ∈ Set.Icc d₂ d₃, (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q))
    (hwall_j : ∀ b : Bool, ∀ y : Fin 2 → ℝ,
      lo ≤ y i → y i ≤ hi → y (otherCoord i) = sideCoord M₁ (otherCoord i) b →
      ∀ z ∈ Set.Icc d₂ d₃, (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q))
    (hcov_lo : ∀ a : Fin 2 → ℝ, lo ≤ a i → a i < M₁.lower i →
      M₁.lower (otherCoord i) ≤ a (otherCoord i) → a (otherCoord i) ≤ M₁.upper (otherCoord i) →
      ∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧
        a ∈ Box.Icc N ∧ (Box.Ioo N ∩ Box.Ioo M₁).Nonempty)
    (hcov_hi : ∀ a : Fin 2 → ℝ, M₁.upper i < a i → a i ≤ hi →
      M₁.lower (otherCoord i) ≤ a (otherCoord i) → a (otherCoord i) ≤ M₁.upper (otherCoord i) →
      ∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧
        a ∈ Box.Icc N ∧ (Box.Ioo N ∩ Box.Ioo M₁).Nonempty)
    (hmax_N : ∀ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) →
      (Box.Ioo N ∩ Box.Ioo M₁).Nonempty →
      lo ≤ N.lower i ∧ N.upper i ≤ hi ∧
      M₁.lower (otherCoord i) ≤ N.lower (otherCoord i) ∧
      N.upper (otherCoord i) ≤ M₁.upper (otherCoord i)) :
    ∃ d₃' : ℝ, ∃ M₂ : Box (Fin 2),
      d₂ < d₃' ∧ d₃' ≤ R.upper 2 ∧ IsVirtualMaximalSurface3 R P d₂ d₃' M₂ ∧
      Box.Icc M₁ ⊂ Box.Icc M₂ ∧
      (∃! k : Fin 2, (M₁.lower k, M₁.upper k) ≠ (M₂.lower k, M₂.upper k)) ∧
      (∀ a ∈ Box.Icc M₂ \ Box.Icc M₁,
        ∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧
          a ∈ Box.Icc N ∧ (Box.Ioo N ∩ Box.Ioo M₁).Nonempty) ∧
      (∀ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) →
        (Box.Ioo N ∩ Box.Ioo M₁).Nonempty → Box.Icc N ⊆ Box.Icc M₂) := by
  obtain ⟨hd₁lo, hd₁d₂, _, hMsubR, _⟩ := isVirtualMaximalSurface3_def R P d₁ d₂ M₁ ▸ hvm
  set j := otherCoord i
  have hj_ne : j ≠ i := otherCoord_ne i
  let M₂ : Box (Fin 2) :=
    ⟨fun k ↦ if k = i then lo else M₁.lower j,
     fun k ↦ if k = i then hi else M₁.upper j,
     fun k ↦ by
       by_cases hk : k = i <;> simp [hk, M₁.lower_lt_upper j]
       linarith [M₁.lower_lt_upper i]⟩
  have hM₂_li : M₂.lower i = lo := by simp [M₂]
  have hM₂_ui : M₂.upper i = hi := by simp [M₂]
  have hM₂_lj : M₂.lower j = M₁.lower j := by simp [M₂, hj_ne]
  have hM₂_uj : M₂.upper j = M₁.upper j := by simp [M₂, hj_ne]
  have hM₂subR : Box.Icc M₂ ⊆ Box.Icc (R.face 2) := by
    have hm := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hMsubR)
    refine Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun k ↦ ?_, fun k ↦ ?_⟩)
    · rcases fin2_eq_or_other i k with hki | hkj
      · rw [hki, hM₂_li]; exact hlo_R
      · rw [hkj, hM₂_lj]; exact hm.1 j
    · rcases fin2_eq_or_other i k with hki | hkj
      · rw [hki, hM₂_ui]; exact hhi_R
      · rw [hkj, hM₂_uj]; exact hm.2 j
  have hvm₂ : IsVirtualMaximalSurface3 R P d₂ d₃ M₂ := by
    rw [isVirtualMaximalSurface3_def]
    refine ⟨hd₁lo.trans hd₁d₂.le, hd₃gt, hd₃le, hM₂subR, fun y hy z hz ↦ ?_⟩
    obtain ⟨hyM₂, k, hk⟩ := mem_frontier_boxIcc_iff.mp hy
    have hyi := mem_boxIcc_iff.mp hyM₂ i; rw [hM₂_li, hM₂_ui] at hyi
    have hyj := mem_boxIcc_iff.mp hyM₂ j; rw [hM₂_lj, hM₂_uj] at hyj
    rcases hk with hk | hk
    · rcases fin2_eq_or_other i k with hki | hkj
      · rw [hki, hM₂_li] at hk; exact hwall_lo y hk hyj.1 hyj.2 z hz
      · rw [hkj, hM₂_lj] at hk
        exact hwall_j false y hyi.1 hyi.2 (by simpa [sideCoord] using hk) z hz
    · rcases fin2_eq_or_other i k with hki | hkj
      · rw [hki, hM₂_ui] at hk; exact hwall_hi y hk hyj.1 hyj.2 z hz
      · rw [hkj, hM₂_uj] at hk
        exact hwall_j true y hyi.1 hyi.2 (by simpa [sideCoord] using hk) z hz
  refine ⟨d₃, M₂, hd₃gt, hd₃le, hvm₂, ?_, ?_, ?_, ?_⟩
  · refine ⟨Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun k ↦ ?_, fun k ↦ ?_⟩), fun hsub ↦ ?_⟩
    · rcases fin2_eq_or_other i k with hki | hkj
      · rw [hki, hM₂_li]; exact hlo_le
      · rw [hkj, hM₂_lj]
    · rcases fin2_eq_or_other i k with hki | hkj
      · rw [hki, hM₂_ui]; exact hhi_ge
      · rw [hkj, hM₂_uj]
    · have hb := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hsub)
      have h1 := hb.1 i; have h2 := hb.2 i; rw [hM₂_li] at h1; rw [hM₂_ui] at h2
      rcases hstrict with h | h <;> linarith
  · refine ⟨i, fun hEq ↦ ?_, fun k hk ↦ ?_⟩
    · have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      rw [hM₂_li] at h1; rw [hM₂_ui] at h2
      rcases hstrict with h | h <;> linarith
    · rcases fin2_eq_or_other i k with hki | hkj; · exact hki
      · exfalso; exact hk (by rw [hkj, hM₂_lj, hM₂_uj])
  · intro a ⟨haM₂, haNotM₁⟩
    have hai := mem_boxIcc_iff.mp haM₂ i; rw [hM₂_li, hM₂_ui] at hai
    have haj := mem_boxIcc_iff.mp haM₂ j; rw [hM₂_lj, hM₂_uj] at haj
    by_cases hlt : a i < M₁.lower i
    · exact hcov_lo a hai.1 hlt haj.1 haj.2
    · push Not at hlt
      have hgt : M₁.upper i < a i := by
        by_contra hle; push Not at hle
        exact haNotM₁ (mem_boxIcc_iff.mpr fun k ↦ by
          rcases fin2_eq_or_other i k with hki | hkj
          · rw [hki]; exact ⟨hlt, hle⟩
          · rw [hkj]; exact haj)
      exact hcov_hi a hgt hai.2 haj.1 haj.2
  · intro N hN hinter
    obtain ⟨h1, h2, h3, h4⟩ := hmax_N N hN hinter
    refine Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun k ↦ ?_, fun k ↦ ?_⟩)
    · rcases fin2_eq_or_other i k with hki | hkj
      · rw [hki, hM₂_li]; exact h1
      · rw [hkj, hM₂_lj]; exact h3
    · rcases fin2_eq_or_other i k with hki | hkj
      · rw [hki, hM₂_ui]; exact h2
      · rw [hkj, hM₂_uj]; exact h4

/-- Helper for the single-axis case of `\label{lem:maxsurface1}`: both sides along `otherCoord i`
are uncrossed, while at least one side of coordinate `i` is crossed. -/
private lemma next_surface_single_axis {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hmin : IsMinimalLocallyRegulated R P) {d₁ d₂ : ℝ} {M₁ : Box (Fin 2)}
    (hd₂ : d₂ < R.upper 2) (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁)
    (i : Fin 2) (hcross_i : ∃ b : Bool, SideCrossed P d₂ M₁ i b)
    (huncross_j : ∀ b : Bool, ¬ SideCrossed P d₂ M₁ (otherCoord i) b) :
    (∃! M₂ : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc M₂) ∧ Box.Icc M₁ ⊂ Box.Icc M₂) ∨
    (∃ d₃ : ℝ, ∃ M₂ : Box (Fin 2),
      d₂ < d₃ ∧ d₃ ≤ R.upper 2 ∧ IsVirtualMaximalSurface3 R P d₂ d₃ M₂ ∧
      Box.Icc M₁ ⊂ Box.Icc M₂ ∧
      (∃! k : Fin 2, (M₁.lower k, M₁.upper k) ≠ (M₂.lower k, M₂.upper k)) ∧
      (∀ a ∈ Box.Icc M₂ \ Box.Icc M₁,
        ∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧
          a ∈ Box.Icc N ∧ (Box.Ioo N ∩ Box.Ioo M₁).Nonempty) ∧
      (∀ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) →
        (Box.Ioo N ∩ Box.Ioo M₁).Nonempty → Box.Icc N ⊆ Box.Icc M₂)) := by
  classical
  have hpart : IsLocallyRegulatedPartition R P := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  obtain ⟨_, _, _, hMsubR, _⟩ := isVirtualMaximalSurface3_def R P d₁ d₂ M₁ ▸ hvm
  set j := otherCoord i
  have hN_j_bounds : ∀ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) →
      (Box.Ioo N ∩ Box.Ioo M₁).Nonempty → M₁.lower j ≤ N.lower j ∧ N.upper j ≤ M₁.upper j := by
    intro N hN ⟨w, hwN, hwM⟩
    have hwNi := mem_boxIoo_iff.mp hwN i; have hwMi := mem_boxIoo_iff.mp hwM i
    have hwNj := mem_boxIoo_iff.mp hwN j; have hwMj := mem_boxIoo_iff.mp hwM j
    constructor
    · by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp
        (disjoint_boxIoo_boxFace_of_not_sideCrossed hmin hvm hN (huncross_j false))
        (mkPt2_mem_boxIoo_iff.mpr ⟨⟨hlt, hwMj.1.trans hwNj.2⟩,
          by simpa [j, otherCoord_otherCoord] using hwNi⟩)
        (mkPt2_mem_boxFace_iff.mpr (by simpa [j, otherCoord_otherCoord] using
          ⟨hwMi.1.le, hwMi.2.le⟩))
    · by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp
        (disjoint_boxIoo_boxFace_of_not_sideCrossed hmin hvm hN (huncross_j true))
        (mkPt2_mem_boxIoo_iff.mpr ⟨⟨hwNj.1.trans hwMj.2, hlt⟩,
          by simpa [j, otherCoord_otherCoord] using hwNi⟩)
        (mkPt2_mem_boxFace_iff.mpr (by simpa [j, otherCoord_otherCoord] using
          ⟨hwMi.1.le, hwMi.2.le⟩))
  have hcase_i : ∀ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) →
      Box.Icc M₁ ⊂ Box.Icc N →
      ∃! M₂ : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc M₂) ∧ Box.Icc M₁ ⊂ Box.Icc M₂ := by
    intro N hN hss
    refine ⟨N, ⟨hN, hss⟩, fun N' ⟨hN', hss'⟩ ↦ ?_⟩
    obtain ⟨w, hw⟩ := (isConnected_boxIoo M₁).1
    have h1 : w ∈ Box.Ioo N := by
      rw [← interior_boxIcc]; exact interior_mono hss.1 (interior_boxIcc M₁ ▸ hw)
    have h2 : w ∈ Box.Ioo N' := by
      rw [← interior_boxIcc]; exact interior_mono hss'.1 (interior_boxIcc M₁ ▸ hw)
    exact eq_of_isMaximalSurface3_of_inter_boxIoo hN' hN ⟨w, h2, h1⟩
  have hcross_surface : ∀ b : Bool, SideCrossed P d₂ M₁ i b →
      ∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧
        N.lower i < sideCoord M₁ i b ∧ sideCoord M₁ i b < N.upper i ∧
        N.lower j = M₁.lower j ∧ N.upper j = M₁.upper j ∧
        (Box.Ioo N ∩ Box.Ioo M₁).Nonempty := by
    intro b hcb
    obtain ⟨N, hN, hlo, hhi, hjl, hju⟩ := exists_maxSurface_containing_crossed_side hmin hd₂ hvm hcb
    have hinter : (Box.Ioo N ∩ Box.Ioo M₁).Nonempty := by
      obtain ⟨t, ht1, ht2⟩ := exists_between (M₁.lower_lt_upper j)
      have htM : M₁.lower j < t ∧ t < M₁.upper j := ⟨ht1, ht2⟩
      have htN : N.lower j < t ∧ t < N.upper j := ⟨hjl.trans_lt ht1, ht2.trans_le hju⟩
      cases b
      · simp only [sideCoord, Bool.false_eq_true, ↓reduceIte] at hlo hhi
        obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min (M₁.lower_lt_upper i) hhi)
        exact ⟨mkPt2 i s t, mkPt2_mem_boxIoo_iff.mpr
          ⟨⟨hlo.trans hs1, hs2.trans_le (min_le_right _ _)⟩, htN⟩,
          mkPt2_mem_boxIoo_iff.mpr ⟨⟨hs1, hs2.trans_le (min_le_left _ _)⟩, htM⟩⟩
      · simp only [sideCoord, ↓reduceIte] at hlo hhi
        obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt (M₁.lower_lt_upper i) hlo)
        exact ⟨mkPt2 i s t, mkPt2_mem_boxIoo_iff.mpr
          ⟨⟨(le_max_right _ _).trans_lt hs1, hs2.trans hhi⟩, htN⟩,
          mkPt2_mem_boxIoo_iff.mpr ⟨⟨(le_max_left _ _).trans_lt hs1, hs2⟩, htM⟩⟩
    have hj_in := hN_j_bounds N hN hinter
    exact ⟨N, hN, hlo, hhi, le_antisymm hjl hj_in.1, le_antisymm hj_in.2 hju, hinter⟩
  obtain ⟨d_next, hdnext, hdnext_le, hgap⟩ := exists_next_zEndpoint (P := P) hd₂
  have hmem2 : ∀ (B : Box (Fin 2)) (y : Fin 2 → ℝ),
      B.lower i ≤ y i ∧ y i ≤ B.upper i → B.lower j ≤ y j ∧ y j ≤ B.upper j → y ∈ Box.Icc B :=
    fun B y hi hj ↦ mem_boxIcc_iff.mpr fun k ↦ by
      rcases fin2_eq_or_other i k with hki | hkj
      · rw [hki]; exact hi
      · rw [hkj]; exact hj
  have hsc : ∀ (B : Box (Fin 2)) (b : Bool),
      B.lower j ≤ sideCoord B j b ∧ sideCoord B j b ≤ B.upper j :=
    fun B b ↦ by cases b <;> simp [sideCoord, (B.lower_lt_upper j).le]
  have hsub2 : ∀ (A B : Box (Fin 2)), B.lower i ≤ A.lower i → A.upper i ≤ B.upper i →
      B.lower j ≤ A.lower j → A.upper j ≤ B.upper j → Box.Icc A ⊆ Box.Icc B :=
    fun A B h1 h2 h3 h4 ↦ Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr
      ⟨fun k ↦ by rcases fin2_eq_or_other i k with rfl | rfl <;> assumption,
       fun k ↦ by rcases fin2_eq_or_other i k with rfl | rfl <;> assumption⟩)
  have hwall_unc_j : ∀ b y, M₁.lower i ≤ y i → y i ≤ M₁.upper i → y j = sideCoord M₁ j b →
      ∀ z ∈ Set.Icc d₂ d_next, (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q) :=
    fun b y hy1 hy2 hyj z hz ↦ uncrossed_side_wall_above hpart hvm hdnext hdnext_le hgap
      (huncross_j b) y (mem_boxFace_iff.mpr ⟨hmem2 M₁ y ⟨hy1, hy2⟩ (hyj ▸ hsc M₁ b),
        by simpa [sideCoord] using hyj⟩) z hz
  have hlo_data :
      (∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧ Box.Icc M₁ ⊂ Box.Icc N) ∨
      ∃ (lo d_lo : ℝ), lo ≤ M₁.lower i ∧ d₂ < d_lo ∧ d_lo ≤ R.upper 2 ∧
        (R.face 2).lower i ≤ lo ∧ (SideCrossed P d₂ M₁ i false → lo < M₁.lower i) ∧
        (∀ y : Fin 2 → ℝ, y i = lo → M₁.lower j ≤ y j → y j ≤ M₁.upper j →
          ∀ z ∈ Set.Icc d₂ d_lo, (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q)) ∧
        (∀ b : Bool, ∀ y : Fin 2 → ℝ, lo ≤ y i → y i ≤ M₁.lower i → y j = sideCoord M₁ j b →
          ∀ z ∈ Set.Icc d₂ d_lo, (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q)) ∧
        (∀ a : Fin 2 → ℝ, lo ≤ a i → a i < M₁.lower i → M₁.lower j ≤ a j → a j ≤ M₁.upper j →
          ∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧
            a ∈ Box.Icc N ∧ (Box.Ioo N ∩ Box.Ioo M₁).Nonempty) ∧
        (∀ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) →
          (Box.Ioo N ∩ Box.Ioo M₁).Nonempty → lo ≤ N.lower i) := by
    by_cases hc0 : SideCrossed P d₂ M₁ i false
    · obtain ⟨N₀, hN₀, hlo, hhi, hjl, hju, hint⟩ := hcross_surface false hc0
      simp only [sideCoord, Bool.false_eq_true, ↓reduceIte] at hlo hhi
      by_cases hreach : M₁.upper i ≤ N₀.upper i
      · exact Or.inl ⟨N₀, hN₀, hsub2 M₁ N₀ hlo.le hreach hjl.le hju.ge, fun hsub ↦
          by linarith [(Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hsub)).1 i]⟩
      · push Not at hreach
        obtain ⟨d₁', d₀, _, hd₁'lt, hd₀gt, hd₀le, hvm₀⟩ :=
          exists_isVirtualMaximalSurface3_of_isMaximalSurface3 hmin hN₀
        obtain ⟨_, _, _, hN₀subR, hwall₀⟩ := isVirtualMaximalSurface3_def R P d₁' d₀ N₀ ▸ hvm₀
        refine Or.inr ⟨N₀.lower i, d₀, hlo.le, hd₀gt, hd₀le,
          (Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hN₀subR)).1 i, fun _ ↦ hlo,
          fun y hyi hyj1 hyj2 z hz ↦ hwall₀ y (mem_frontier_boxIcc_iff.mpr
            ⟨hmem2 N₀ y ⟨hyi.ge, hyi ▸ (N₀.lower_lt_upper i).le⟩
              ⟨hjl.le.trans hyj1, hyj2.trans hju.ge⟩, i, Or.inl hyi⟩)
            z ⟨hd₁'lt.le.trans hz.1, hz.2⟩,
          fun b y hyi1 hyi2 hyj z hz ↦ hwall₀ y (mem_frontier_boxIcc_iff.mpr
            ⟨hmem2 N₀ y ⟨hyi1, hyi2.trans hhi.le⟩
              (by rw [hjl, hju]; exact hyj ▸ hsc M₁ b),
             j, by cases b <;> simp only [sideCoord, Bool.false_eq_true, ↓reduceIte] at hyj
                   · exact Or.inl (hyj.trans hjl.symm)
                   · exact Or.inr (hyj.trans hju.symm)⟩) z ⟨hd₁'lt.le.trans hz.1, hz.2⟩,
          fun a ha1 ha2 haj1 haj2 ↦ ⟨N₀, hN₀, hmem2 N₀ a ⟨ha1, ha2.le.trans hhi.le⟩
            ⟨hjl.le.trans haj1, haj2.trans hju.ge⟩, hint⟩,
          fun N hN ⟨w, hwN, hwM⟩ ↦ by
            by_cases hlt : N.lower i < M₁.lower i
            · have hwNi := mem_boxIoo_iff.mp hwN i; have hwMi := mem_boxIoo_iff.mp hwM i
              have hwNj := mem_boxIoo_iff.mp hwN j; have hwMj := mem_boxIoo_iff.mp hwM j
              rw [eq_of_isMaximalSurface3_of_inter_boxIoo hN hN₀ ⟨mkPt2 i (M₁.lower i) (w j),
                mkPt2_mem_boxIoo_iff.mpr ⟨⟨hlt, hwMi.1.trans hwNi.2⟩, hwNj⟩,
                mkPt2_mem_boxIoo_iff.mpr ⟨⟨hlo, hhi⟩, ⟨hjl.symm ▸ hwMj.1, hju.symm ▸ hwMj.2⟩⟩⟩]
            · push Not at hlt; exact hlo.le.trans hlt⟩
    · refine Or.inr ⟨M₁.lower i, d_next, le_rfl, hdnext, hdnext_le,
        (Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hMsubR)).1 i, fun h ↦ absurd h hc0,
        fun y hyi hyj1 hyj2 z hz ↦ uncrossed_side_wall_above hpart hvm hdnext hdnext_le hgap hc0 y
          (mem_boxFace_iff.mpr ⟨hmem2 M₁ y ⟨hyi.ge, hyi ▸ (M₁.lower_lt_upper i).le⟩ ⟨hyj1, hyj2⟩,
            by simpa using hyi⟩) z hz,
        fun b y hyi1 hyi2 hyj z hz ↦ hwall_unc_j b y hyi1 (hyi2.trans (M₁.lower_lt_upper i).le)
          hyj z hz,
        fun _ ha1 ha2 _ _ ↦ by linarith,
        fun N hN ⟨w, hwN, hwM⟩ ↦ by
          by_contra hlt; push Not at hlt
          have hwNi := mem_boxIoo_iff.mp hwN i; have hwMi := mem_boxIoo_iff.mp hwM i
          have hwNj := mem_boxIoo_iff.mp hwN j; have hwMj := mem_boxIoo_iff.mp hwM j
          exact Set.disjoint_left.mp
            (disjoint_boxIoo_boxFace_of_not_sideCrossed hmin hvm hN hc0)
            (mkPt2_mem_boxIoo_iff.mpr ⟨⟨hlt, hwMi.1.trans hwNi.2⟩, hwNj⟩)
            (mkPt2_mem_boxFace_iff.mpr ⟨hwMj.1.le, hwMj.2.le⟩)⟩
  have hhi_data :
      (∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧ Box.Icc M₁ ⊂ Box.Icc N) ∨
      ∃ (hi d_hi : ℝ), M₁.upper i ≤ hi ∧ d₂ < d_hi ∧ d_hi ≤ R.upper 2 ∧
        hi ≤ (R.face 2).upper i ∧ (SideCrossed P d₂ M₁ i true → M₁.upper i < hi) ∧
        (∀ y : Fin 2 → ℝ, y i = hi → M₁.lower j ≤ y j → y j ≤ M₁.upper j →
          ∀ z ∈ Set.Icc d₂ d_hi, (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q)) ∧
        (∀ b : Bool, ∀ y : Fin 2 → ℝ, M₁.upper i ≤ y i → y i ≤ hi → y j = sideCoord M₁ j b →
          ∀ z ∈ Set.Icc d₂ d_hi, (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q)) ∧
        (∀ a : Fin 2 → ℝ, M₁.upper i < a i → a i ≤ hi → M₁.lower j ≤ a j → a j ≤ M₁.upper j →
          ∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧
            a ∈ Box.Icc N ∧ (Box.Ioo N ∩ Box.Ioo M₁).Nonempty) ∧
        (∀ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) →
          (Box.Ioo N ∩ Box.Ioo M₁).Nonempty → N.upper i ≤ hi) := by
    by_cases hc1 : SideCrossed P d₂ M₁ i true
    · obtain ⟨N₁, hN₁, hlo, hhi, hjl, hju, hint⟩ := hcross_surface true hc1
      simp only [sideCoord, ↓reduceIte] at hlo hhi
      by_cases hreach : N₁.lower i ≤ M₁.lower i
      · exact Or.inl ⟨N₁, hN₁, hsub2 M₁ N₁ hreach hhi.le hjl.le hju.ge, fun hsub ↦
          by linarith [(Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hsub)).2 i]⟩
      · push Not at hreach
        obtain ⟨d₁', d₁'', _, hd₁'lt, hd₁''gt, hd₁''le, hvm₁⟩ :=
          exists_isVirtualMaximalSurface3_of_isMaximalSurface3 hmin hN₁
        obtain ⟨_, _, _, hN₁subR, hwall₁⟩ := isVirtualMaximalSurface3_def R P d₁' d₁'' N₁ ▸ hvm₁
        refine Or.inr ⟨N₁.upper i, d₁'', hhi.le, hd₁''gt, hd₁''le,
          (Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hN₁subR)).2 i, fun _ ↦ hhi,
          fun y hyi hyj1 hyj2 z hz ↦ hwall₁ y (mem_frontier_boxIcc_iff.mpr
            ⟨hmem2 N₁ y ⟨hyi ▸ (N₁.lower_lt_upper i).le, hyi.le⟩
              ⟨hjl.le.trans hyj1, hyj2.trans hju.ge⟩, i, Or.inr hyi⟩)
            z ⟨hd₁'lt.le.trans hz.1, hz.2⟩,
          fun b y hyi1 hyi2 hyj z hz ↦ hwall₁ y (mem_frontier_boxIcc_iff.mpr
            ⟨hmem2 N₁ y ⟨hlo.le.trans hyi1, hyi2⟩
              (by rw [hjl, hju]; exact hyj ▸ hsc M₁ b),
             j, by cases b <;> simp only [sideCoord, Bool.false_eq_true, ↓reduceIte] at hyj
                   · exact Or.inl (hyj.trans hjl.symm)
                   · exact Or.inr (hyj.trans hju.symm)⟩) z ⟨hd₁'lt.le.trans hz.1, hz.2⟩,
          fun a ha1 ha2 haj1 haj2 ↦ ⟨N₁, hN₁, hmem2 N₁ a ⟨hlo.le.trans ha1.le, ha2⟩
            ⟨hjl.le.trans haj1, haj2.trans hju.ge⟩, hint⟩,
          fun N hN ⟨w, hwN, hwM⟩ ↦ by
            by_cases hgt : M₁.upper i < N.upper i
            · have hwNi := mem_boxIoo_iff.mp hwN i; have hwMi := mem_boxIoo_iff.mp hwM i
              have hwNj := mem_boxIoo_iff.mp hwN j; have hwMj := mem_boxIoo_iff.mp hwM j
              rw [eq_of_isMaximalSurface3_of_inter_boxIoo hN hN₁ ⟨mkPt2 i (M₁.upper i) (w j),
                mkPt2_mem_boxIoo_iff.mpr ⟨⟨hwNi.1.trans hwMi.2, hgt⟩, hwNj⟩,
                mkPt2_mem_boxIoo_iff.mpr ⟨⟨hlo, hhi⟩, ⟨hjl.symm ▸ hwMj.1, hju.symm ▸ hwMj.2⟩⟩⟩]
            · push Not at hgt; exact hgt.trans hhi.le⟩
    · refine Or.inr ⟨M₁.upper i, d_next, le_rfl, hdnext, hdnext_le,
        (Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hMsubR)).2 i, fun h ↦ absurd h hc1,
        fun y hyi hyj1 hyj2 z hz ↦ uncrossed_side_wall_above hpart hvm hdnext hdnext_le hgap hc1 y
          (mem_boxFace_iff.mpr ⟨hmem2 M₁ y ⟨hyi ▸ (M₁.lower_lt_upper i).le, hyi.le⟩ ⟨hyj1, hyj2⟩,
            by simpa using hyi⟩) z hz,
        fun b y hyi1 hyi2 hyj z hz ↦ hwall_unc_j b y ((M₁.lower_lt_upper i).le.trans hyi1) hyi2
          hyj z hz,
        fun _ ha1 ha2 _ _ ↦ by linarith,
        fun N hN ⟨w, hwN, hwM⟩ ↦ by
          by_contra hlt; push Not at hlt
          have hwNi := mem_boxIoo_iff.mp hwN i; have hwMi := mem_boxIoo_iff.mp hwM i
          have hwNj := mem_boxIoo_iff.mp hwN j; have hwMj := mem_boxIoo_iff.mp hwM j
          exact Set.disjoint_left.mp
            (disjoint_boxIoo_boxFace_of_not_sideCrossed hmin hvm hN hc1)
            (mkPt2_mem_boxIoo_iff.mpr ⟨⟨hwNi.1.trans hwMi.2, hlt⟩, hwNj⟩)
            (mkPt2_mem_boxFace_iff.mpr ⟨hwMj.1.le, hwMj.2.le⟩)⟩
  rcases hlo_data with ⟨N, hN, hss⟩ |
    ⟨lo, d_lo, hlo_le, hdlo_gt, _, hlo_R, hlo_str, hwall_lo, hwall_jlo, hcov_lo, hmax_lo⟩
  · exact Or.inl (hcase_i N hN hss)
  · rcases hhi_data with ⟨N, hN, hss⟩ |
      ⟨hi, d_hi, hhi_ge, hdhi_gt, _, hhi_R, hhi_str, hwall_hi, hwall_jhi, hcov_hi, hmax_hi⟩
    · exact Or.inl (hcase_i N hN hss)
    · let d₃ : ℝ := min (min d_lo d_hi) d_next
      have hd₃gt : d₂ < d₃ := lt_min (lt_min hdlo_gt hdhi_gt) hdnext
      have hd₃le : d₃ ≤ R.upper 2 := (min_le_right _ _).trans hdnext_le
      have hstr : lo < M₁.lower i ∨ M₁.upper i < hi := by
        obtain ⟨b, hb⟩ := hcross_i
        cases b <;> [exact Or.inl (hlo_str hb); exact Or.inr (hhi_str hb)]
      refine Or.inr (mk_single_axis_vms hvm hd₃gt hd₃le hlo_le hhi_ge hstr hlo_R hhi_R
        (fun y hyi h1 h2 z hz ↦
          hwall_lo y hyi h1 h2 z ⟨hz.1, hz.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩)
        (fun y hyi h1 h2 z hz ↦
          hwall_hi y hyi h1 h2 z ⟨hz.1, hz.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩)
        (fun b y hy1 hy2 hyj z hz ↦ by
          by_cases h1 : y i ≤ M₁.lower i
          · exact hwall_jlo b y hy1 h1 hyj z
              ⟨hz.1, hz.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
          · by_cases h2 : M₁.upper i ≤ y i
            · exact hwall_jhi b y h2 hy2 hyj z
                ⟨hz.1, hz.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
            · push Not at h1 h2
              exact hwall_unc_j b y h1.le h2.le hyj z ⟨hz.1, hz.2.trans (min_le_right _ _)⟩)
        hcov_lo hcov_hi fun N hN hint ↦
          ⟨hmax_lo N hN hint, hmax_hi N hN hint, (hN_j_bounds N hN hint).1,
            (hN_j_bounds N hN hint).2⟩)

/-- Advancing a maximally extended virtual maximal surface:
if `M₁` is a virtual maximal surface from `d₁` to `d₂ < R.upper 2` with `d₂` maximal, then either
(i) there is a unique maximal surface `M₂` on level `d₂` strictly containing `M₁`, or
(ii) there is `d₃ > d₂` and a virtual maximal surface `M₂` from `d₂` to `d₃` strictly containing
`M₁`, changing in exactly one coordinate, whose exterior `M₂ \ M₁` is covered by maximal surfaces
on level `d₂` meeting `int(M₁)`, and containing every maximal surface on level `d₂` meeting
`int(M₁)`. -/
theorem next_maximal_or_virtual_surface3 {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hmin : IsMinimalLocallyRegulated R P) {M₁ : Box (Fin 2)} {d₁ d₂ : ℝ}
    (_hd₁ : R.lower 2 ≤ d₁) (_hd₁d₂ : d₁ < d₂) (hd₂ : d₂ < R.upper 2)
    (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁)
    (hmax : ∀ d' > d₂, ¬ IsVirtualMaximalSurface3 R P d₁ d' M₁) :
    (∃! M₂ : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc M₂) ∧ Box.Icc M₁ ⊂ Box.Icc M₂) ∨
    (∃ d₃ : ℝ, ∃ M₂ : Box (Fin 2),
      d₂ < d₃ ∧ d₃ ≤ R.upper 2 ∧ IsVirtualMaximalSurface3 R P d₂ d₃ M₂ ∧
      Box.Icc M₁ ⊂ Box.Icc M₂ ∧
      (∃! i : Fin 2, (M₁.lower i, M₁.upper i) ≠ (M₂.lower i, M₂.upper i)) ∧
      (∀ a ∈ Box.Icc M₂ \ Box.Icc M₁,
        ∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧
          a ∈ Box.Icc N ∧ (Box.Ioo N ∩ Box.Ioo M₁).Nonempty) ∧
      (∀ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) →
        (Box.Ioo N ∩ Box.Ioo M₁).Nonempty → Box.Icc N ⊆ Box.Icc M₂)) := by
  have hpart : IsLocallyRegulatedPartition R P := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  by_cases h0 : ∃ b : Bool, SideCrossed P d₂ M₁ 0 b
  · by_cases h1 : ∃ b : Bool, SideCrossed P d₂ M₁ 1 b
    · obtain ⟨b₀, hb₀⟩ := h0
      obtain ⟨b₁, hb₁⟩ := h1
      obtain ⟨N₀, hN₀, h0lo, h0hi, h0jl, h0ju⟩ :=
        exists_maxSurface_containing_crossed_side hmin hd₂ hvm hb₀
      obtain ⟨N₁, hN₁, h1lo, h1hi, h1jl, h1ju⟩ :=
        exists_maxSurface_containing_crossed_side hmin hd₂ hvm hb₁
      have h01 : otherCoord 0 = 1 := rfl
      have h10 : otherCoord 1 = 0 := rfl
      rw [h01] at h0jl h0ju; rw [h10] at h1jl h1ju
      have hx0 : ∃ x₀ : ℝ, x₀ ∈ Set.Ioo (N₀.lower 0) (N₀.upper 0) ∧
          x₀ ∈ Set.Ioo (N₁.lower 0) (N₁.upper 0) := by
        cases b₀
        · simp only [sideCoord, Bool.false_eq_true, ↓reduceIte] at h0lo h0hi
          obtain ⟨x₀, hx1, hx2⟩ := exists_between (lt_min h0hi (M₁.lower_lt_upper 0))
          exact ⟨x₀, ⟨h0lo.trans hx1, hx2.trans_le (min_le_left _ _)⟩,
            ⟨h1jl.trans_lt hx1, (hx2.trans_le (min_le_right _ _)).trans_le h1ju⟩⟩
        · simp only [sideCoord, ↓reduceIte] at h0lo h0hi
          obtain ⟨x₀, hx1, hx2⟩ := exists_between (max_lt h0lo (M₁.lower_lt_upper 0))
          exact ⟨x₀, ⟨(le_max_left _ _).trans_lt hx1, hx2.trans h0hi⟩,
            ⟨h1jl.trans_lt ((le_max_right _ _).trans_lt hx1), hx2.trans_le h1ju⟩⟩
      have hx1 : ∃ x₁ : ℝ, x₁ ∈ Set.Ioo (N₀.lower 1) (N₀.upper 1) ∧
          x₁ ∈ Set.Ioo (N₁.lower 1) (N₁.upper 1) := by
        cases b₁
        · simp only [sideCoord, Bool.false_eq_true, ↓reduceIte] at h1lo h1hi
          obtain ⟨x₁, hy1, hy2⟩ := exists_between (lt_min h1hi (M₁.lower_lt_upper 1))
          exact ⟨x₁, ⟨h0jl.trans_lt hy1, (hy2.trans_le (min_le_right _ _)).trans_le h0ju⟩,
            ⟨h1lo.trans hy1, hy2.trans_le (min_le_left _ _)⟩⟩
        · simp only [sideCoord, ↓reduceIte] at h1lo h1hi
          obtain ⟨x₁, hy1, hy2⟩ := exists_between (max_lt h1lo (M₁.lower_lt_upper 1))
          exact ⟨x₁, ⟨h0jl.trans_lt ((le_max_right _ _).trans_lt hy1), hy2.trans_le h0ju⟩,
            ⟨(le_max_left _ _).trans_lt hy1, hy2.trans h1hi⟩⟩
      obtain ⟨x₀, hx₀0, hx₀1⟩ := hx0
      obtain ⟨x₁, hx₁0, hx₁1⟩ := hx1
      have hEq : N₀ = N₁ := eq_of_isMaximalSurface3_of_inter_boxIoo hN₀ hN₁
        ⟨mkPt2 0 x₀ x₁, mkPt2_mem_boxIoo_iff.mpr ⟨hx₀0, by simpa [h01] using hx₁0⟩,
          mkPt2_mem_boxIoo_iff.mpr ⟨hx₀1, by simpa [h01] using hx₁1⟩⟩
      subst hEq
      have hss : Box.Icc M₁ ⊂ Box.Icc N₀ := by
        refine ⟨Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun k ↦ ?_, fun k ↦ ?_⟩), fun hsub ↦ ?_⟩
        · fin_cases k; exacts [h1jl, h0jl]
        · fin_cases k; exacts [h1ju, h0ju]
        · have hle := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hsub)
          cases b₀ <;> simp only [sideCoord, Bool.false_eq_true, ↓reduceIte] at h0lo h0hi
          · linarith [hle.1 0]
          · linarith [hle.2 0]
      refine Or.inl ⟨N₀, ⟨hN₀, hss⟩, fun N' ⟨hN', hss'⟩ ↦ ?_⟩
      obtain ⟨w, hw⟩ := (isConnected_boxIoo M₁).1
      have h1' : w ∈ Box.Ioo N₀ := by
        rw [← interior_boxIcc]; exact interior_mono hss.1 (interior_boxIcc M₁ ▸ hw)
      have h2' : w ∈ Box.Ioo N' := by
        rw [← interior_boxIcc]; exact interior_mono hss'.1 (interior_boxIcc M₁ ▸ hw)
      exact eq_of_isMaximalSurface3_of_inter_boxIoo hN' hN₀ ⟨w, h2', h1'⟩
    · push Not at h1
      exact next_surface_single_axis hmin hd₂ hvm 0 h0 h1
  · push Not at h0
    obtain ⟨i, b, hcb⟩ := exists_sideCrossed hpart hd₂ hvm hmax
    have h1 : ∃ b : Bool, SideCrossed P d₂ M₁ 1 b := by
      fin_cases i
      · exact absurd hcb (h0 b)
      · exact ⟨b, hcb⟩
    exact next_surface_single_axis hmin hd₂ hvm 1 h1 h0

/-- Unified corollary of `\label{lem:maxsurface1}`: every maximally extended virtual maximal
surface `M₁` from `d₁` to `d₂ < R.upper 2` advances to a strictly larger virtual maximal surface
`M₂` from `d₂` to some `d₃ > d₂` whose exterior is covered by maximal surfaces on level `d₂`
meeting `int(M₁)` and which contains every maximal surface on level `d₂` meeting `int(M₁)`. -/
theorem exists_next_virtualMaximalSurface3 {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hmin : IsMinimalLocallyRegulated R P) {M₁ : Box (Fin 2)} {d₁ d₂ : ℝ}
    (hd₁ : R.lower 2 ≤ d₁) (hd₁d₂ : d₁ < d₂) (hd₂ : d₂ < R.upper 2)
    (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M₁)
    (hmax : ∀ d' > d₂, ¬ IsVirtualMaximalSurface3 R P d₁ d' M₁) :
    ∃ d₃ : ℝ, ∃ M₂ : Box (Fin 2),
      d₂ < d₃ ∧ d₃ ≤ R.upper 2 ∧ IsVirtualMaximalSurface3 R P d₂ d₃ M₂ ∧
      Box.Icc M₁ ⊂ Box.Icc M₂ ∧
      (∀ a ∈ Box.Icc M₂ \ Box.Icc M₁,
        ∃ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) ∧
          a ∈ Box.Icc N ∧ (Box.Ioo N ∩ Box.Ioo M₁).Nonempty) ∧
      (∀ N : Box (Fin 2), IsMaximalSurface3 R P d₂ (Box.Icc N) →
        (Box.Ioo N ∩ Box.Ioo M₁).Nonempty → Box.Icc N ⊆ Box.Icc M₂) := by
  rcases next_maximal_or_virtual_surface3 hmin hd₁ hd₁d₂ hd₂ hvm hmax with
    ⟨M₂, ⟨hM₂, hss⟩, _⟩ | ⟨d₃, M₂, hd₃gt, hd₃le, hvm₂, hss, _, hiic, hiid⟩
  · obtain ⟨d₁', d₃, _, hd₁'lt, hd₃gt, hd₃le, hvm₂'⟩ :=
      exists_isVirtualMaximalSurface3_of_isMaximalSurface3 hmin hM₂
    obtain ⟨_, _, _, hM₂subR, hwall₂⟩ := isVirtualMaximalSurface3_def R P d₁' d₃ M₂ ▸ hvm₂'
    have hvm₂ : IsVirtualMaximalSurface3 R P d₂ d₃ M₂ := by
      rw [isVirtualMaximalSurface3_def]
      exact ⟨hd₁.trans hd₁d₂.le, hd₃gt, hd₃le, hM₂subR,
        fun y hy z hz ↦ hwall₂ y hy z ⟨hd₁'lt.le.trans hz.1, hz.2⟩⟩
    obtain ⟨w, hw⟩ := (isConnected_boxIoo M₁).1
    have hwM₂ : w ∈ Box.Ioo M₂ := by
      rw [← interior_boxIcc]; exact interior_mono hss.1 (interior_boxIcc M₁ ▸ hw)
    refine ⟨d₃, M₂, hd₃gt, hd₃le, hvm₂, hss,
      fun a ha ↦ ⟨M₂, hM₂, ha.1, ⟨w, hwM₂, hw⟩⟩,
      fun N hN ⟨u, huN, huM₁⟩ ↦ ?_⟩
    have huM₂ : u ∈ Box.Ioo M₂ := by
      rw [← interior_boxIcc]; exact interior_mono hss.1 (interior_boxIcc M₁ ▸ huM₁)
    rw [eq_of_isMaximalSurface3_of_inter_boxIoo hN hM₂ ⟨u, huN, huM₂⟩]
  · exact ⟨d₃, M₂, hd₃gt, hd₃le, hvm₂, hss, hiic, hiid⟩

end VirtualSurfaces3D

end Papers.arxiv_2603_04693
