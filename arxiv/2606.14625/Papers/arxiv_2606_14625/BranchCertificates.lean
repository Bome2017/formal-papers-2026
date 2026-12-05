module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wacharin Wichiramala, Chatchawan Panraksa,
   "Wetzel's 30-60-90 Triangle Covers Unit Arcs", arXiv:2606.14625,
   https://arxiv.org/abs/2606.14625. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14625.CertTypes
public import Papers.arxiv_2606_14625.CertData01
public import Papers.arxiv_2606_14625.CertData02
public import Papers.arxiv_2606_14625.CertData03
public import Papers.arxiv_2606_14625.CertData04
public import Papers.arxiv_2606_14625.CertData05
public import Papers.arxiv_2606_14625.CertData06
public import Papers.arxiv_2606_14625.CertData07
public import Papers.arxiv_2606_14625.CertData08
public import Papers.arxiv_2606_14625.CertData09
public import Papers.arxiv_2606_14625.CertData10
public import Papers.arxiv_2606_14625.CertData11
public import Papers.arxiv_2606_14625.CertData12
public import Papers.arxiv_2606_14625.CertData13
public import Papers.arxiv_2606_14625.SupportGeometry
public import Papers.arxiv_2606_14625.PerturbationCert
public import Papers.arxiv_2606_14625.RowAudit
public import PaperLib.Analysis.Complex.CauchySymmetrization
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Branch Certificates, Support-Face Escape Forcing, and Planar Area of Wetzel's Triangle

This module bridges the `599 + 24` kernel-verified SOCP dual certificates (`CertData01`..`13`,
`PerturbationCert`, `RowAudit`) to geometric support-contact configurations on any compact set
`K ⊆ Plane` not covered by `wetzelTriangle`, and establishes homothety invariance of support
contacts together with the exact planar Lebesgue area of `wetzelTriangle` and its scaled copy
`scaledCoverFactor • wetzelTriangle`.

## Main declarations

- `Papers.arxiv_2606_14625.allCertifiedBranchKinds`,
  `Papers.arxiv_2606_14625.allCertifiedBranchKinds_length`,
  `Papers.arxiv_2606_14625.allCertifiedBranchKinds_verified`: master `599`-model list and
  unified certificate lookup across `CertData01`..`CertData12`.
- `Papers.arxiv_2606_14625.case21_mem_allCertified`,
  `Papers.arxiv_2606_14625.case22_mem_allCertified`,
  `Papers.arxiv_2606_14625.case3_mem_allCertified`: permutation-closed membership in the
  certified catalog.
- `Papers.arxiv_2606_14625.canonical_escape_on_support_face`: support-face strengthening of
  `canonical_escape_test`.
- `Papers.arxiv_2606_14625.anchorXL`, `Papers.arxiv_2606_14625.anchorXR`,
  `Papers.arxiv_2606_14625.anchorYS`, `Papers.arxiv_2606_14625.anchorYT`,
  `Papers.arxiv_2606_14625.anchorXU`, `Papers.arxiv_2606_14625.anchorXV`,
  `Papers.arxiv_2606_14625.anchorXW`, `Papers.arxiv_2606_14625.anchorYW`: explicit anchor
  coordinates forced by oriented support contacts, with `anchorXL_online`..`anchorW_online`.
- `Papers.arxiv_2606_14625.branch_cert_case11`,
  `Papers.arxiv_2606_14625.branch_cert_case11b`,
  `Papers.arxiv_2606_14625.branch_cert_case11c`,
  `Papers.arxiv_2606_14625.branch_cert_case12`,
  `Papers.arxiv_2606_14625.branch_cert_case13`,
  `Papers.arxiv_2606_14625.branch_cert_case21`,
  `Papers.arxiv_2606_14625.branch_cert_case22`,
  `Papers.arxiv_2606_14625.branch_cert_case3`: geometric chain-length lower bounds (`> 1.0048`)
  for every leaf of the case tree.
- `Papers.arxiv_2606_14625.touchesSupport_smul_iff`,
  `Papers.arxiv_2606_14625.volume_wetzelTriangle`,
  `Papers.arxiv_2606_14625.volume_real_wetzelTriangle`,
  `Papers.arxiv_2606_14625.volume_real_scaledWetzelTriangle_lt_sector`: homothety contact
  invariance and planar Lebesgue area strictly below `π / 12`.

## Source correspondence

- `arXiv:2606.14625`, Section 3 (`lem:canonical-tests`, `lem:forced-placements`): support-face
  escape and forced canonical wedge anchors.
- `arXiv:2606.14625`, Section 4 (`prop:case-tree`, `thm:socp-cert`, `prop:dual-certificate`):
  certified `1.0048` polygonal chain lower bounds across all branch families.
- `arXiv:2606.14625`, Section 5 (`prop:scale`, `prop:scaled-cover`): homothety invariance and
  planar area bound.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_14625

open MeasureTheory Set
open scoped Pointwise

/-! ### 1. Master 599-model catalog and permutation membership -/

/-- Concatenation of all `599` certified closed `BranchKind` tags across `CertData01`..`12`. -/
def allCertifiedBranchKinds : List BranchKind :=
  certBatch01Kinds ++ certBatch02Kinds ++ certBatch03Kinds ++ certBatch04Kinds ++
    certBatch05Kinds ++ certBatch06Kinds ++ certBatch07Kinds ++ certBatch08Kinds ++
    certBatch09Kinds ++ certBatch10Kinds ++ certBatch11Kinds ++ certBatch12Kinds

/-- The master catalog contains exactly `599` closed branch models. -/
theorem allCertifiedBranchKinds_length : allCertifiedBranchKinds.length = 599 := by
  simp only [allCertifiedBranchKinds, List.length_append]; rfl

/-- Every branch tag in `allCertifiedBranchKinds` possesses a kernel-verified `DualWitness`. -/
theorem allCertifiedBranchKinds_verified (b : BranchKind) (hb : b ∈ allCertifiedBranchKinds) :
    ∃ w : DualWitness, verifyDualWitness (buildBranchModel b) w = true := by
  simp only [allCertifiedBranchKinds, List.mem_append] at hb
  rcases hb with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact certBatch01_verified b h
  · exact certBatch02_verified b h
  · exact certBatch03_verified b h
  · exact certBatch04_verified b h
  · exact certBatch05_verified b h
  · exact certBatch06_verified b h
  · exact certBatch07_verified b h
  · exact certBatch08_verified b h
  · exact certBatch09_verified b h
  · exact certBatch10_verified b h
  · exact certBatch11_verified b h
  · exact certBatch12_verified b h

private def memAnyCertBatch (b : BranchKind) : Bool :=
  certBatch01Kinds.contains b || certBatch02Kinds.contains b ||
    certBatch03Kinds.contains b || certBatch04Kinds.contains b ||
    certBatch05Kinds.contains b || certBatch06Kinds.contains b ||
    certBatch07Kinds.contains b || certBatch08Kinds.contains b ||
    certBatch09Kinds.contains b || certBatch10Kinds.contains b ||
    certBatch11Kinds.contains b || certBatch12Kinds.contains b

private lemma mem_allCertified_of_memAnyCertBatch {b : BranchKind}
    (h : memAnyCertBatch b = true) : b ∈ allCertifiedBranchKinds := by
  simp only [memAnyCertBatch, Bool.or_eq_true, List.contains_iff_mem] at h
  simp only [allCertifiedBranchKinds, List.mem_append]
  exact h

private lemma mem_allCertified_of_batch01 {b : BranchKind} (hb : b ∈ certBatch01Kinds) :
    b ∈ allCertifiedBranchKinds := by
  simp only [allCertifiedBranchKinds, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))))))))

/-- `BranchKind.case11a` belongs to `allCertifiedBranchKinds`. -/
theorem case11a_mem_allCertified : BranchKind.case11a ∈ allCertifiedBranchKinds :=
  mem_allCertified_of_batch01 (by decide)

/-- `BranchKind.case11b` belongs to `allCertifiedBranchKinds`. -/
theorem case11b_mem_allCertified : BranchKind.case11b ∈ allCertifiedBranchKinds :=
  mem_allCertified_of_batch01 (by decide)

/-- `BranchKind.case11c` belongs to `allCertifiedBranchKinds`. -/
theorem case11c_mem_allCertified : BranchKind.case11c ∈ allCertifiedBranchKinds :=
  mem_allCertified_of_batch01 (by decide)

/-- `BranchKind.case12` belongs to `allCertifiedBranchKinds`. -/
theorem case12_mem_allCertified : BranchKind.case12 ∈ allCertifiedBranchKinds :=
  mem_allCertified_of_batch01 (by decide)

/-- `BranchKind.case13` belongs to `allCertifiedBranchKinds`. -/
theorem case13_mem_allCertified : BranchKind.case13 ∈ allCertifiedBranchKinds :=
  mem_allCertified_of_batch01 (by decide)

private lemma perm_one_eq {α : Type*} {l : List α} {a : α} (h : l.Perm [a]) : l = [a] :=
  (List.Perm.singleton_eq h.symm).symm

private lemma perm_two_mem {α : Type*} {l : List α} {a b : α} (h : l.Perm [a, b]) :
    l ∈ ([[a, b], [b, a]] : List (List α)) := by
  cases l with
  | nil => cases h.length_eq
  | cons u us =>
      have hu : u = a ∨ u = b := by simpa using h.mem_iff.mp List.mem_cons_self
      rcases hu with rfl | rfl
      · rw [perm_one_eq h.cons_inv]; exact List.mem_cons_self
      · have h' : (u :: us).Perm [u, a] := h.trans (List.Perm.swap u a [])
        rw [perm_one_eq h'.cons_inv]
        exact List.mem_cons_of_mem _ List.mem_cons_self

private def perms3 {α : Type*} (a b c : α) : List (List α) :=
  [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]

private lemma perm_three_mem {α : Type*} {l : List α} {a b c : α} (h : l.Perm [a, b, c]) :
    l ∈ perms3 a b c := by
  cases l with
  | nil => cases h.length_eq
  | cons u us =>
      have hu : u = a ∨ u = b ∨ u = c := by simpa using h.mem_iff.mp List.mem_cons_self
      rcases hu with rfl | rfl | rfl
      · have hus := perm_two_mem h.cons_inv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hus
        rcases hus with rfl | rfl <;> simp [perms3]
      · have h' : (u :: us).Perm [u, a, c] := h.trans (List.Perm.swap u a [c])
        have hus := perm_two_mem h'.cons_inv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hus
        rcases hus with rfl | rfl <;> simp [perms3]
      · have h1 : [a, b, u].Perm [a, u, b] := (List.Perm.swap u b []).cons a
        have h' : (u :: us).Perm [u, a, b] := (h.trans h1).trans (List.Perm.swap u a [b])
        have hus := perm_two_mem h'.cons_inv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hus
        rcases hus with rfl | rfl <;> simp [perms3]

private def perms4 {α : Type*} (a b c d : α) : List (List α) :=
  (perms3 b c d).map (a :: ·) ++ (perms3 a c d).map (b :: ·) ++
    (perms3 a b d).map (c :: ·) ++ (perms3 a b c).map (d :: ·)

private lemma perm_four_mem {α : Type*} {l : List α} {a b c d : α} (h : l.Perm [a, b, c, d]) :
    l ∈ perms4 a b c d := by
  cases l with
  | nil => cases h.length_eq
  | cons u us =>
      have hu : u = a ∨ u = b ∨ u = c ∨ u = d := by
        simpa using h.mem_iff.mp List.mem_cons_self
      simp only [perms4, List.mem_append]
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (List.mem_map_of_mem (perm_three_mem h.cons_inv))))
      · have h' : (u :: us).Perm [u, a, c, d] := h.trans (List.Perm.swap u a [c, d])
        exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem (perm_three_mem h'.cons_inv))))
      · have h1 : [a, b, u, d].Perm [a, u, b, d] := (List.Perm.swap u b [d]).cons a
        have h' : (u :: us).Perm [u, a, b, d] := (h.trans h1).trans (List.Perm.swap u a [b, d])
        exact Or.inl (Or.inr (List.mem_map_of_mem (perm_three_mem h'.cons_inv)))
      · have h1 : [a, b, c, u].Perm [a, b, u, c] := ((List.Perm.swap u c []).cons b).cons a
        have h2 : [a, b, u, c].Perm [a, u, b, c] := (List.Perm.swap u b [c]).cons a
        have h' : (u :: us).Perm [u, a, b, c] :=
          ((h.trans h1).trans h2).trans (List.Perm.swap u a [b, c])
        exact Or.inr (List.mem_map_of_mem (perm_three_mem h'.cons_inv))

/-- Every permutation `rp` of `[8, 14, 16]` yields `BranchKind.case21 rp ∈ allCertifiedBranchKinds`.
-/
theorem case21_mem_allCertified {rp : List Int} (hrp : rp.Perm [8, 14, 16]) :
    BranchKind.case21 rp ∈ allCertifiedBranchKinds := by
  have hmem := perm_three_mem hrp
  have hall : ∀ l ∈ perms3 (8 : Int) 14 16, BranchKind.case21 l ∈ certBatch01Kinds := by decide
  exact mem_allCertified_of_batch01 (hall rp hmem)

private lemma mem_of_getListAt? {α : Type*} {xs : List α} {k : Nat} {b : α}
    (h : getListAt? xs k = some b) : b ∈ xs := by
  induction xs generalizing k with
  | nil => cases h
  | cons _ _ ih =>
      cases k with
      | zero => cases h; exact List.Mem.head _
      | succ j => exact List.Mem.tail _ (ih h)

/-- Every permutation `rp` of `[8, 14, 16]` yields
`AuxBranchKind.case21Inner rp ∈ certBatch13Kinds`. -/
theorem case21Inner_mem_certBatch13 {rp : List Int} (hrp : rp.Perm [8, 14, 16]) :
    AuxBranchKind.case21Inner rp ∈ certBatch13Kinds := by
  have hmem := perm_three_mem hrp
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_of_getListAt? (k := 18) rfl
  · exact mem_of_getListAt? (k := 19) rfl
  · exact mem_of_getListAt? (k := 20) rfl
  · exact mem_of_getListAt? (k := 21) rfl
  · exact mem_of_getListAt? (k := 22) rfl
  · exact mem_of_getListAt? (k := 23) rfl

/-- Every `leftAlt : Bool` and permutation `rp` of `[8, 14, 16]` yields
`BranchKind.case22 leftAlt rp ∈ allCertifiedBranchKinds`. -/
theorem case22_mem_allCertified (leftAlt : Bool) {rp : List Int} (hrp : rp.Perm [8, 14, 16]) :
    BranchKind.case22 leftAlt rp ∈ allCertifiedBranchKinds := by
  have hmem := perm_three_mem hrp
  cases leftAlt
  · have hall : ∀ l ∈ perms3 (8 : Int) 14 16,
        BranchKind.case22 false l ∈ certBatch01Kinds := by decide
    exact mem_allCertified_of_batch01 (hall rp hmem)
  · have hall : ∀ l ∈ perms3 (8 : Int) 14 16,
        BranchKind.case22 true l ∈ certBatch01Kinds := by decide
    exact mem_allCertified_of_batch01 (hall rp hmem)

private def case3RowOk (l : List Int) : Bool :=
  (perms4 (8 : Int) 10 14 16).all fun r ↦ memAnyCertBatch (.case3 l r)

private lemma case3_slice0 :
    (((perms4 (-16 : Int) (-14) (-10) (-8)).take 3).all case3RowOk) = true := by decide
private lemma case3_slice1 :
    ((((perms4 (-16 : Int) (-14) (-10) (-8)).drop 3).take 3).all case3RowOk) = true := by decide
private lemma case3_slice2 :
    ((((perms4 (-16 : Int) (-14) (-10) (-8)).drop 6).take 3).all case3RowOk) = true := by decide
private lemma case3_slice3 :
    ((((perms4 (-16 : Int) (-14) (-10) (-8)).drop 9).take 3).all case3RowOk) = true := by decide
private lemma case3_slice4 :
    ((((perms4 (-16 : Int) (-14) (-10) (-8)).drop 12).take 3).all case3RowOk) = true := by decide
private lemma case3_slice5 :
    ((((perms4 (-16 : Int) (-14) (-10) (-8)).drop 15).take 3).all case3RowOk) = true := by decide
private lemma case3_slice6 :
    ((((perms4 (-16 : Int) (-14) (-10) (-8)).drop 18).take 3).all case3RowOk) = true := by decide
private lemma case3_slice7 :
    (((perms4 (-16 : Int) (-14) (-10) (-8)).drop 21).all case3RowOk) = true := by decide

private lemma list_all_of_take_drop {α : Type*} (p : α → Bool) (xs : List α) (n : Nat)
    (h1 : (xs.take n).all p = true) (h2 : (xs.drop n).all p = true) : xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, h1, h2]; rfl

/-- Every pair of permutations `lp` of `[-16, -14, -10, -8]` and `rp` of `[8, 10, 14, 16]` yields
`BranchKind.case3 lp rp ∈ allCertifiedBranchKinds`. -/
theorem case3_mem_allCertified {lp rp : List Int} (hlp : lp.Perm [-16, -14, -10, -8])
    (hrp : rp.Perm [8, 10, 14, 16]) :
    BranchKind.case3 lp rp ∈ allCertifiedBranchKinds := by
  have d18 := list_all_of_take_drop _ _ 3 case3_slice6 case3_slice7
  have d15 := list_all_of_take_drop _ _ 3 case3_slice5 d18
  have d12 := list_all_of_take_drop _ _ 3 case3_slice4 d15
  have d9 := list_all_of_take_drop _ _ 3 case3_slice3 d12
  have d6 := list_all_of_take_drop _ _ 3 case3_slice2 d9
  have d3 := list_all_of_take_drop _ _ 3 case3_slice1 d6
  have hall := list_all_of_take_drop _ _ 3 case3_slice0 d3
  have hrow := List.all_eq_true.mp hall lp (perm_four_mem hlp)
  exact mem_allCertified_of_memAnyCertBatch
    (List.all_eq_true.mp hrow rp (perm_four_mem hrp))

/-! ### 2. Support-face canonical escape and explicit anchor forcing -/

private lemma unitDir_eq_supportNormal_of_add {φ θ : ℝ} (h : θ = φ + Real.pi / 2) :
    unitDir φ = supportNormal θ := by
  ext i; fin_cases i
  · change Real.cos φ = Real.sin θ; rw [h, Real.sin_add_pi_div_two]
  · change Real.sin φ = -Real.cos θ; rw [h, Real.cos_add_pi_div_two, neg_neg]

private lemma unitDir_eq_supportNormal_of_sub {φ θ : ℝ}
    (h : θ = φ + Real.pi / 2 - 2 * Real.pi) : unitDir φ = supportNormal θ := by
  ext i; fin_cases i
  · change Real.cos φ = Real.sin θ; rw [h, Real.sin_sub_two_pi, Real.sin_add_pi_div_two]
  · change Real.sin φ = -Real.cos θ; rw [h, Real.cos_sub_two_pi, Real.cos_add_pi_div_two, neg_neg]

/-- Outward short-side normal of `T_L` (`30°`) equals `supportNormal (deg 120)`. -/
theorem unitDir_shortNormal_T_L : unitDir (shortNormalAngle .T_L) = supportNormal (deg 120) :=
  unitDir_eq_supportNormal_of_add (by change deg 120 = deg 30 + Real.pi / 2; simp [deg_def]; ring)

/-- Outward short-side normal of `T_L'` (`0°`) equals `supportNormal (deg 90)`. -/
theorem unitDir_shortNormal_T_L' : unitDir (shortNormalAngle .T_L') = supportNormal (deg 90) :=
  unitDir_eq_supportNormal_of_add (by change deg 90 = deg 0 + Real.pi / 2; simp [deg_def]; ring)

/-- Outward short-side normal of `T_R` (`150°`) equals `supportNormal (deg (-120))`. -/
theorem unitDir_shortNormal_T_R : unitDir (shortNormalAngle .T_R) = supportNormal (deg (-120)) :=
  unitDir_eq_supportNormal_of_sub
    (by change deg (-120) = deg 150 + Real.pi / 2 - 2 * Real.pi; simp [deg_def]; ring)

/-- Outward short-side normal of `T_R'` (`180°`) equals `supportNormal (deg (-90))`. -/
theorem unitDir_shortNormal_T_R' : unitDir (shortNormalAngle .T_R') = supportNormal (deg (-90)) :=
  unitDir_eq_supportNormal_of_sub
    (by change deg (-90) = deg 180 + Real.pi / 2 - 2 * Real.pi; simp [deg_def]; ring)

/-- Outward short-side normal of `T_S` (`-90°`) equals `supportNormal 0`. -/
theorem unitDir_shortNormal_T_S : unitDir (shortNormalAngle .T_S) = supportNormal 0 :=
  unitDir_eq_supportNormal_of_add
    (by change (0 : ℝ) = deg (-90) + Real.pi / 2; simp [deg_def]; ring)

/-- Outward short-side normal of `T_T` (`-90°`) equals `supportNormal 0`. -/
theorem unitDir_shortNormal_T_T : unitDir (shortNormalAngle .T_T) = supportNormal 0 :=
  unitDir_eq_supportNormal_of_add
    (by change (0 : ℝ) = deg (-90) + Real.pi / 2; simp [deg_def]; ring)

/-- Outward short-side normal of `T_U` (`-30°`) equals `supportNormal (deg 60)`. -/
theorem unitDir_shortNormal_T_U : unitDir (shortNormalAngle .T_U) = supportNormal (deg 60) :=
  unitDir_eq_supportNormal_of_add (by change deg 60 = deg (-30) + Real.pi / 2; simp [deg_def]; ring)

/-- Outward short-side normal of `T_V` (`-150°`) equals `supportNormal (deg (-60))`. -/
theorem unitDir_shortNormal_T_V : unitDir (shortNormalAngle .T_V) = supportNormal (deg (-60)) :=
  unitDir_eq_supportNormal_of_add
    (by change deg (-60) = deg (-150) + Real.pi / 2; simp [deg_def]; ring)

/-- Outward short-side normal of `T_V'` (`180°`) equals `supportNormal (deg (-90))`. -/
theorem unitDir_shortNormal_T_V' : unitDir (shortNormalAngle .T_V') = supportNormal (deg (-90)) :=
  unitDir_eq_supportNormal_of_sub
    (by change deg (-90) = deg 180 + Real.pi / 2 - 2 * Real.pi; simp [deg_def]; ring)

/-- Outward short-side normal of `T_W` (`-75°`) equals `supportNormal (deg 15)`. -/
theorem unitDir_shortNormal_T_W : unitDir (shortNormalAngle .T_W) = supportNormal (deg 15) :=
  unitDir_eq_supportNormal_of_add (by change deg 15 = deg (-75) + Real.pi / 2; simp [deg_def]; ring)

/-- Outward short-side normal of `T_W'` (`-105°`) equals `supportNormal (deg (-15))`. -/
theorem unitDir_shortNormal_T_W' : unitDir (shortNormalAngle .T_W') = supportNormal (deg (-15)) :=
  unitDir_eq_supportNormal_of_add
    (by change deg (-15) = deg (-105) + Real.pi / 2; simp [deg_def]; ring)

/-- When `K` is compact, not covered by `wetzelTriangle`, contained in `canonicalWedgeCone o A`,
and `unitDir (shortNormalAngle o) = supportNormal θ`, every support contact `TouchesSupport K θ X`
strictly escapes across the short side (`sideB < dirDist (X - A) (shortNormalAngle o)`). -/
theorem canonical_escape_on_support_face {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {o : CanonicalOrientation} {A : Plane}
    (hcone : K ⊆ canonicalWedgeCone o A) {θ : ℝ}
    (hdir : unitDir (shortNormalAngle o) = supportNormal θ) {X : Plane}
    (hX : TouchesSupport K θ X) : sideB < dirDist (X - A) (shortNormalAngle o) := by
  obtain ⟨Y, hYK, hYgt⟩ := canonical_escape_test o A huncov hcone
  have hmax : supportProj Y θ ≤ supportProj X θ := ((touchesSupport_iff_forall_le hK).mp hX).2 Y hYK
  have h0 : Real.cos (shortNormalAngle o) = Real.sin θ := congrArg (fun p : Plane ↦ p 0) hdir
  have h1 : Real.sin (shortNormalAngle o) = -Real.cos θ := congrArg (fun p : Plane ↦ p 1) hdir
  have hdiff : dirDist (X - A) (shortNormalAngle o) -
      dirDist (Y - A) (shortNormalAngle o) = supportProj X θ - supportProj Y θ := by
    simp only [dirDist_def, supportProj_def, PiLp.sub_apply, h0, h1]; ring
  linarith

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- Horizontal anchor `x_L = x(P_L) - √3 y(P_L)` forced by `L_0` and `L_{-150°}`. -/
noncomputable def anchorXL (PL : Plane) : ℝ := PL 0 - Real.sqrt 3 * PL 1

/-- Horizontal anchor `x_R = x(P_R) + √3 y(P_R)` forced by `L_0` and `L_{150°}`. -/
noncomputable def anchorXR (PR : Plane) : ℝ := PR 0 + Real.sqrt 3 * PR 1

/-- Vertical anchor `y_S = y(P_S) + √3 (x(P_S) - x_{-6})` forced by `L_{-90°}` and `L_{120°}`. -/
noncomputable def anchorYS (xMin6 : ℝ) (PS : Plane) : ℝ := PS 1 + Real.sqrt 3 * (PS 0 - xMin6)

/-- Vertical anchor `y_T = y(P_T) + √3 (x_6 - x(P_T))` forced by `L_{90°}` and `L_{-120°}`. -/
noncomputable def anchorYT (xMax6 : ℝ) (PT : Plane) : ℝ := PT 1 + Real.sqrt 3 * (xMax6 - PT 0)

/-- Horizontal anchor `x_U = x(P_U) - √3 (y_0 - y(P_U))` forced by `L_{180°}` and `L_{-30°}`. -/
noncomputable def anchorXU (y0 : ℝ) (PU : Plane) : ℝ := PU 0 - Real.sqrt 3 * (y0 - PU 1)

/-- Horizontal anchor `x_V = x(P_V) + √3 (y_0 - y(P_V))` forced by `L_{180°}` and `L_{30°}`. -/
noncomputable def anchorXV (y0 : ℝ) (PV : Plane) : ℝ := PV 0 + Real.sqrt 3 * (y0 - PV 1)

/-- Horizontal coordinate `x_W` of the top symmetric wedge vertex `W` forced by `L_{±105°}`. -/
noncomputable def anchorXW (PWl PWr : Plane) : ℝ :=
  (PWl 0 + PWr 0 + (2 - Real.sqrt 3) * (PWr 1 - PWl 1)) / 2

/-- Vertical coordinate `y_W` of the top symmetric wedge vertex `W` forced by `L_{±105°}`. -/
noncomputable def anchorYW (PWl PWr : Plane) : ℝ :=
  (PWl 1 + PWr 1 + (2 + Real.sqrt 3) * (PWr 0 - PWl 0)) / 2

/-- Side-incidence identity for `anchorXL` along the `30°` ray from `(anchorXL PL, 0)`. -/
theorem anchorXL_online (PL : Plane) : (Real.sqrt 3 / 3) * (PL 0 - anchorXL PL) - PL 1 = 0 := by
  simp only [anchorXL]; linear_combination (PL 1 / 3) * sqrt3_sq

/-- Side-incidence identity for `anchorXR` along the `150°` ray from `(anchorXR PR, 0)`. -/
theorem anchorXR_online (PR : Plane) : (Real.sqrt 3 / 3) * (anchorXR PR - PR 0) - PR 1 = 0 := by
  simp only [anchorXR]; linear_combination (PR 1 / 3) * sqrt3_sq

/-- Side-incidence identity for `anchorYS` along the `-60°` ray from
`(xMin6, anchorYS xMin6 PS)`. -/
theorem anchorYS_online (xMin6 : ℝ) (PS : Plane) :
    anchorYS xMin6 PS - PS 1 - Real.sqrt 3 * (PS 0 - xMin6) = 0 := by
  simp only [anchorYS]; ring

/-- Side-incidence identity for `anchorYT` along the `-120°` ray from
`(xMax6, anchorYT xMax6 PT)`. -/
theorem anchorYT_online (xMax6 : ℝ) (PT : Plane) :
    anchorYT xMax6 PT - PT 1 - Real.sqrt 3 * (xMax6 - PT 0) = 0 := by
  simp only [anchorYT]; ring

/-- Side-incidence identity for `anchorXU` along the `-150°` ray from `(anchorXU y0 PU, y0)`. -/
theorem anchorXU_online (y0 : ℝ) (PU : Plane) :
    y0 - PU 1 - (Real.sqrt 3 / 3) * (PU 0 - anchorXU y0 PU) = 0 := by
  simp only [anchorXU]; linear_combination -((y0 - PU 1) / 3) * sqrt3_sq

/-- Side-incidence identity for `anchorXV` along the `-30°` ray from `(anchorXV y0 PV, y0)`. -/
theorem anchorXV_online (y0 : ℝ) (PV : Plane) :
    y0 - PV 1 + (Real.sqrt 3 / 3) * (PV 0 - anchorXV y0 PV) = 0 := by
  simp only [anchorXV]; linear_combination -((y0 - PV 1) / 3) * sqrt3_sq

/-- Side-incidence identities for `(anchorXW PWl PWr, anchorYW PWl PWr)` along the `±75°` rays. -/
theorem anchorW_online (PWl PWr : Plane) :
    anchorYW PWl PWr - PWl 1 + (2 + Real.sqrt 3) * (PWl 0 - anchorXW PWl PWr) = 0 ∧
      anchorYW PWl PWr - PWr 1 - (2 + Real.sqrt 3) * (PWr 0 - anchorXW PWl PWr) = 0 := by
  simp only [anchorXW, anchorYW]
  exact ⟨by linear_combination ((PWr 1 - PWl 1) / 2) * sqrt3_sq,
    by linear_combination -((PWr 1 - PWl 1) / 2) * sqrt3_sq⟩

/-- Every point of `K` has nonnegative `y`-coordinate when `Pbase` touches `L_0(K)` on `y = 0`. -/
theorem y_nonneg_of_touchesSupport_zero {K : Set Plane} (hK : IsCompact K) {Pbase : Plane}
    (hbase : TouchesSupport K 0 Pbase) (hy : Pbase 1 = 0) : ∀ Y ∈ K, 0 ≤ Y 1 := fun Y hY ↦ by
  have hle := ((touchesSupport_iff_forall_le hK).mp hbase).2 Y hY
  simp only [supportProj_def, Real.sin_zero, Real.cos_zero, hy] at hle; linarith

/-- Every point of `K` has `y ≤ Ptop 1` when `Ptop` touches `L_π(K)`. -/
theorem y_le_of_touchesSupport_pi {K : Set Plane} (hK : IsCompact K) {Ptop : Plane}
    (htop : TouchesSupport K Real.pi Ptop) : ∀ Y ∈ K, Y 1 ≤ Ptop 1 := fun Y hY ↦ by
  have hle := ((touchesSupport_iff_forall_le hK).mp htop).2 Y hY
  simp only [supportProj_def, Real.sin_pi, Real.cos_pi] at hle; linarith

/-- Every point of `K` has `Pleft 0 ≤ x` when `Pleft` touches `L_{-90°}(K)`. -/
theorem x_ge_of_touchesSupport_neg90 {K : Set Plane} (hK : IsCompact K) {Pleft : Plane}
    (hleft : TouchesSupport K (deg (-90)) Pleft) : ∀ Y ∈ K, Pleft 0 ≤ Y 0 := fun Y hY ↦ by
  have hle := ((touchesSupport_iff_forall_le hK).mp hleft).2 Y hY
  have hd : deg (-90) = -(Real.pi / 2) := by rw [deg_def]; ring
  simp only [supportProj_def, hd, Real.sin_neg, Real.cos_neg,
    Real.sin_pi_div_two, Real.cos_pi_div_two] at hle; linarith

/-- Every point of `K` has `x ≤ Pright 0` when `Pright` touches `L_{90°}(K)`. -/
theorem x_le_of_touchesSupport_90 {K : Set Plane} (hK : IsCompact K) {Pright : Plane}
    (hright : TouchesSupport K (deg 90) Pright) : ∀ Y ∈ K, Y 0 ≤ Pright 0 := fun Y hY ↦ by
  have hle := ((touchesSupport_iff_forall_le hK).mp hright).2 Y hY
  have hd : deg 90 = Real.pi / 2 := by rw [deg_def]; ring
  simp only [supportProj_def, hd, Real.sin_pi_div_two, Real.cos_pi_div_two] at hle; linarith

/-- Support contacts at `0` (on `y = 0`) and `deg (-150)` force `K` into the `.T_L` and `.T_L'`
canonical wedge cones anchored at `!₂[anchorXL PL, 0]`. -/
theorem subset_canonicalWedgeCone_L {K : Set Plane} (hK : IsCompact K) {Pbase PL : Plane}
    (hbase : TouchesSupport K 0 Pbase) (hbase_y : Pbase 1 = 0)
    (hPL : TouchesSupport K (deg (-150)) PL) :
    K ⊆ canonicalWedgeCone .T_L !₂[anchorXL PL, 0] ∧
      K ⊆ canonicalWedgeCone .T_L' !₂[anchorXL PL, 0] := by
  have hd : deg (-150) = -(Real.pi - Real.pi / 6) := by rw [deg_def]; ring
  have hsin : Real.sin (deg (-150)) = -(1 / 2) := by
    rw [hd, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hcos : Real.cos (deg (-150)) = -(Real.sqrt 3 / 2) := by
    rw [hd, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hcone : ∀ Y ∈ K, 0 ≤ Y 1 ∧ Real.sqrt 3 * (Y 1 - 0) ≤ Y 0 - anchorXL PL := fun Y hY ↦ by
    have hle := ((touchesSupport_iff_forall_le hK).mp hPL).2 Y hY
    simp only [supportProj_def, hsin, hcos] at hle
    exact ⟨y_nonneg_of_touchesSupport_zero hK hbase hbase_y Y hY, by simp only [anchorXL]; linarith⟩
  exact ⟨fun Y hY ↦ (mem_canonicalWedgeCone_iff .T_L _ Y).mpr (hcone Y hY),
    fun Y hY ↦ (mem_canonicalWedgeCone_iff .T_L' _ Y).mpr (hcone Y hY)⟩

/-- Support contacts at `0` (on `y = 0`) and `deg 150` force `K` into the `.T_R` and `.T_R'`
canonical wedge cones anchored at `!₂[anchorXR PR, 0]`. -/
theorem subset_canonicalWedgeCone_R {K : Set Plane} (hK : IsCompact K) {Pbase PR : Plane}
    (hbase : TouchesSupport K 0 Pbase) (hbase_y : Pbase 1 = 0)
    (hPR : TouchesSupport K (deg 150) PR) :
    K ⊆ canonicalWedgeCone .T_R !₂[anchorXR PR, 0] ∧
      K ⊆ canonicalWedgeCone .T_R' !₂[anchorXR PR, 0] := by
  have hd : deg 150 = Real.pi - Real.pi / 6 := by rw [deg_def]; ring
  have hsin : Real.sin (deg 150) = 1 / 2 := by rw [hd, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hcos : Real.cos (deg 150) = -(Real.sqrt 3 / 2) := by
    rw [hd, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hcone : ∀ Y ∈ K, 0 ≤ Y 1 ∧ Real.sqrt 3 * (Y 1 - 0) ≤ anchorXR PR - Y 0 := fun Y hY ↦ by
    have hle := ((touchesSupport_iff_forall_le hK).mp hPR).2 Y hY
    simp only [supportProj_def, hsin, hcos] at hle
    exact ⟨y_nonneg_of_touchesSupport_zero hK hbase hbase_y Y hY, by simp only [anchorXR]; linarith⟩
  exact ⟨fun Y hY ↦ (mem_canonicalWedgeCone_iff .T_R _ Y).mpr (hcone Y hY),
    fun Y hY ↦ (mem_canonicalWedgeCone_iff .T_R' _ Y).mpr (hcone Y hY)⟩

/-- Support contacts at `deg (-90)` and `deg 120` force `K` into `canonicalWedgeCone .T_S`
anchored at `!₂[Pleft 0, anchorYS (Pleft 0) PS]`. -/
theorem subset_canonicalWedgeCone_S {K : Set Plane} (hK : IsCompact K) {Pleft PS : Plane}
    (hleft : TouchesSupport K (deg (-90)) Pleft) (hPS : TouchesSupport K (deg 120) PS) :
    K ⊆ canonicalWedgeCone .T_S !₂[Pleft 0, anchorYS (Pleft 0) PS] := by
  have hd : deg 120 = Real.pi - Real.pi / 3 := by rw [deg_def]; ring
  have hsin : Real.sin (deg 120) = Real.sqrt 3 / 2 := by
    rw [hd, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos : Real.cos (deg 120) = -(1 / 2) := by rw [hd, Real.cos_pi_sub, Real.cos_pi_div_three]
  intro Y hY; rw [mem_canonicalWedgeCone_iff]
  have hle := ((touchesSupport_iff_forall_le hK).mp hPS).2 Y hY
  simp only [supportProj_def, hsin, hcos] at hle
  refine ⟨x_ge_of_touchesSupport_neg90 hK hleft Y hY, ?_⟩
  change Real.sqrt 3 * (Y 0 - Pleft 0) ≤ anchorYS (Pleft 0) PS - Y 1
  simp only [anchorYS]; linarith

/-- Support contacts at `deg 90` and `deg (-120)` force `K` into `canonicalWedgeCone .T_T`
anchored at `!₂[Pright 0, anchorYT (Pright 0) PT]`. -/
theorem subset_canonicalWedgeCone_T {K : Set Plane} (hK : IsCompact K) {Pright PT : Plane}
    (hright : TouchesSupport K (deg 90) Pright) (hPT : TouchesSupport K (deg (-120)) PT) :
    K ⊆ canonicalWedgeCone .T_T !₂[Pright 0, anchorYT (Pright 0) PT] := by
  have hd : deg (-120) = -(Real.pi - Real.pi / 3) := by rw [deg_def]; ring
  have hsin : Real.sin (deg (-120)) = -(Real.sqrt 3 / 2) := by
    rw [hd, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos : Real.cos (deg (-120)) = -(1 / 2) := by
    rw [hd, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
  intro Y hY; rw [mem_canonicalWedgeCone_iff]
  have hle := ((touchesSupport_iff_forall_le hK).mp hPT).2 Y hY
  simp only [supportProj_def, hsin, hcos] at hle
  refine ⟨x_le_of_touchesSupport_90 hK hright Y hY, ?_⟩
  change Real.sqrt 3 * (Pright 0 - Y 0) ≤ anchorYT (Pright 0) PT - Y 1
  simp only [anchorYT]; linarith

/-- Support contacts at `π` and `deg (-30)` force `K` into `canonicalWedgeCone .T_U` anchored at
`!₂[anchorXU (Ptop 1) PU, Ptop 1]`. -/
theorem subset_canonicalWedgeCone_U {K : Set Plane} (hK : IsCompact K) {Ptop PU : Plane}
    (htop : TouchesSupport K Real.pi Ptop) (hPU : TouchesSupport K (deg (-30)) PU) :
    K ⊆ canonicalWedgeCone .T_U !₂[anchorXU (Ptop 1) PU, Ptop 1] := by
  have hd : deg (-30) = -(Real.pi / 6) := by rw [deg_def]; ring
  have hsin : Real.sin (deg (-30)) = -(1 / 2) := by rw [hd, Real.sin_neg, Real.sin_pi_div_six]
  have hcos : Real.cos (deg (-30)) = Real.sqrt 3 / 2 := by
    rw [hd, Real.cos_neg, Real.cos_pi_div_six]
  intro Y hY; rw [mem_canonicalWedgeCone_iff]
  have hle := ((touchesSupport_iff_forall_le hK).mp hPU).2 Y hY
  simp only [supportProj_def, hsin, hcos] at hle
  refine ⟨y_le_of_touchesSupport_pi hK htop Y hY, ?_⟩
  change Real.sqrt 3 * (Ptop 1 - Y 1) ≤ Y 0 - anchorXU (Ptop 1) PU
  simp only [anchorXU]; linarith

/-- Support contacts at `π` and `deg 30` force `K` into `canonicalWedgeCone .T_V` and `.T_V'`
anchored at `!₂[anchorXV (Ptop 1) PV, Ptop 1]`. -/
theorem subset_canonicalWedgeCone_V {K : Set Plane} (hK : IsCompact K) {Ptop PV : Plane}
    (htop : TouchesSupport K Real.pi Ptop) (hPV : TouchesSupport K (deg 30) PV) :
    K ⊆ canonicalWedgeCone .T_V !₂[anchorXV (Ptop 1) PV, Ptop 1] ∧
      K ⊆ canonicalWedgeCone .T_V' !₂[anchorXV (Ptop 1) PV, Ptop 1] := by
  have hd : deg 30 = Real.pi / 6 := by rw [deg_def]; ring
  have hsin : Real.sin (deg 30) = 1 / 2 := by rw [hd, Real.sin_pi_div_six]
  have hcos : Real.cos (deg 30) = Real.sqrt 3 / 2 := by rw [hd, Real.cos_pi_div_six]
  have hcone : ∀ Y ∈ K, Y 1 ≤ Ptop 1 ∧ Real.sqrt 3 * (Ptop 1 - Y 1) ≤ anchorXV (Ptop 1) PV - Y 0 :=
    fun Y hY ↦ by
      have hle := ((touchesSupport_iff_forall_le hK).mp hPV).2 Y hY
      simp only [supportProj_def, hsin, hcos] at hle
      exact ⟨y_le_of_touchesSupport_pi hK htop Y hY, by simp only [anchorXV]; linarith⟩
  exact ⟨fun Y hY ↦ (mem_canonicalWedgeCone_iff .T_V _ Y).mpr (hcone Y hY),
    fun Y hY ↦ (mem_canonicalWedgeCone_iff .T_V' _ Y).mpr (hcone Y hY)⟩

/-- Support contacts at `deg (-105)` and `deg 105` force `K` into `canonicalWedgeCone .T_W` and
`.T_W'` anchored at `!₂[anchorXW PWl PWr, anchorYW PWl PWr]`. -/
theorem subset_canonicalWedgeCone_W {K : Set Plane} (hK : IsCompact K) {PWl PWr : Plane}
    (hPWl : TouchesSupport K (deg (-105)) PWl)
    (hPWr : TouchesSupport K (deg 105) PWr) :
    K ⊆ canonicalWedgeCone .T_W !₂[anchorXW PWl PWr, anchorYW PWl PWr] ∧
      K ⊆ canonicalWedgeCone .T_W' !₂[anchorXW PWl PWr, anchorYW PWl PWr] := by
  obtain ⟨htan75, _⟩ := sin_deg_75_eq_mul_cos
  obtain ⟨hwl_eq, hwr_eq⟩ := anchorW_online PWl PWr
  have hd1 : deg (-105) = -(Real.pi - deg 75) := by simp only [deg_def]; ring
  have hd2 : deg 105 = Real.pi - deg 75 := by simp only [deg_def]; ring
  have hsin_l : Real.sin (deg (-105)) = -Real.sin (deg 75) := by
    rw [hd1, Real.sin_neg, Real.sin_pi_sub]
  have hcos_l : Real.cos (deg (-105)) = -Real.cos (deg 75) := by
    rw [hd1, Real.cos_neg, Real.cos_pi_sub]
  have hsin_r : Real.sin (deg 105) = Real.sin (deg 75) := by rw [hd2, Real.sin_pi_sub]
  have hcos_r : Real.cos (deg 105) = -Real.cos (deg 75) := by rw [hd2, Real.cos_pi_sub]
  set xW := anchorXW PWl PWr
  set yW := anchorYW PWl PWr
  have hcone : ∀ Y ∈ K, Real.sin (deg 75) * (Y 0 - xW) ≤ Real.cos (deg 75) * (yW - Y 1) ∧
      Real.sin (deg 75) * (xW - Y 0) ≤ Real.cos (deg 75) * (yW - Y 1) := by
    intro Y hY
    have hl := ((touchesSupport_iff_forall_le hK).mp hPWl).2 Y hY
    have hr := ((touchesSupport_iff_forall_le hK).mp hPWr).2 Y hY
    simp only [supportProj_def, hsin_l, hcos_l, hsin_r, hcos_r] at hl hr
    constructor
    · have hid : Real.cos (deg 75) * (yW - Y 1) - Real.sin (deg 75) * (Y 0 - xW) =
          (PWr 0 * Real.sin (deg 75) - PWr 1 * -Real.cos (deg 75)) -
            (Y 0 * Real.sin (deg 75) - Y 1 * -Real.cos (deg 75)) := by
        calc Real.cos (deg 75) * (yW - Y 1) - Real.sin (deg 75) * (Y 0 - xW)
            = Real.cos (deg 75) * (yW - PWr 1 - (2 + Real.sqrt 3) * (PWr 0 - xW)) +
                ((PWr 0 * Real.sin (deg 75) - PWr 1 * -Real.cos (deg 75)) -
                  (Y 0 * Real.sin (deg 75) - Y 1 * -Real.cos (deg 75))) := by
                rw [htan75]; ring
          _ = _ := by rw [hwr_eq, mul_zero, zero_add]
      linarith
    · have hid : Real.cos (deg 75) * (yW - Y 1) - Real.sin (deg 75) * (xW - Y 0) =
          (PWl 0 * -Real.sin (deg 75) - PWl 1 * -Real.cos (deg 75)) -
            (Y 0 * -Real.sin (deg 75) - Y 1 * -Real.cos (deg 75)) := by
        calc Real.cos (deg 75) * (yW - Y 1) - Real.sin (deg 75) * (xW - Y 0)
            = Real.cos (deg 75) * (yW - PWl 1 + (2 + Real.sqrt 3) * (PWl 0 - xW)) +
                ((PWl 0 * -Real.sin (deg 75) - PWl 1 * -Real.cos (deg 75)) -
                  (Y 0 * -Real.sin (deg 75) - Y 1 * -Real.cos (deg 75))) := by
                rw [htan75]; ring
          _ = _ := by rw [hwl_eq, mul_zero, zero_add]
      linarith
  exact ⟨fun Y hY ↦ (mem_canonicalWedgeCone_iff .T_W _ Y).mpr (hcone Y hY),
    fun Y hY ↦ (mem_canonicalWedgeCone_iff .T_W' _ Y).mpr (hcone Y hY)⟩

/-! ### 3. Per-branch geometric certificate theorems -/

private lemma nonneg_mul_twelve_sub {a b : ℝ} (h : b < a) : 0 ≤ 12 * (a - b) := by
  linarith

private lemma modelFeasible_of_eqs_ineqs {m1 m2 : BranchModel} {z : Nat → ℝ}
    (heq : m1.eqs12 = m2.eqs12) (hineq : m1.ineqs12 = m2.ineqs12)
    (hz : ModelFeasible m1 z) : ModelFeasible m2 z :=
  ⟨heq ▸ hz.1, hineq ▸ hz.2⟩

private lemma mem_pts21_of_inner {rp : List Int} {k2 : Int}
    (hk : k2 ∈ ([-6, -10, -4, -2, 0, 6] : List Int) ++ rp) :
    k2 ∈ ([-10, -6, -4, -2, 0, 6] : List Int) ++ rp := by
  rcases List.mem_append.mp hk with hl | hr
  · refine List.mem_append_left _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact List.mem_append_right _ hr

private def isSub11Chain : AuxBranchKind → Bool
  | .case11Sub c => c.all fun k2 ↦
      ([-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12] : List Int).contains k2
  | .case21Inner _ => true

private lemma certBatch13_all_sub11 : certBatch13Kinds.all isSub11Chain = true := by decide

private lemma case11Sub_subset_pts11a {chainPts2 : List Int}
    (hb : AuxBranchKind.case11Sub chainPts2 ∈ certBatch13Kinds) :
    ∀ k2 ∈ chainPts2, k2 ∈ ([-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12] : List Int) := by
  have hall := List.all_eq_true.mp certBatch13_all_sub11 _ hb
  intro k2 hk
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hall k2 hk)

private abbrev vacFalse {Q : Prop} (h : false = true) : Q := Bool.noConfusion h

private abbrev pts11a : List Int := [-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12]

private abbrev vars11a : List VarTag :=
  buildVarList pts11a false true true true true true true false false true

private abbrev pts11b : List Int := [-13, -12, -6, -4, -2, 2, 4, 6, 7, 12]

private abbrev vars11b : List VarTag :=
  buildVarList pts11b false true true true true true true false false true

private abbrev pts11c : List Int := [-13, -12, -6, -4, -2, 2, 4, 6, 12, 13]

private abbrev vars11c : List VarTag :=
  buildVarList pts11c false true true true true true true false false true

private lemma case11_common_cones {K : Set Plane} (hK : IsCompact K) {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hPm2 : TouchesSupport K (deg (-150)) (P (-2))) (hP2 : TouchesSupport K (deg 150) (P 2))
    (hPm4 : TouchesSupport K (deg (-120)) (P (-4))) (hP4 : TouchesSupport K (deg 120) (P 4))
    (hPm12 : TouchesSupport K (deg (-90)) (P (-12))) (hP12 : TouchesSupport K (deg 90) (P 12)) :
    let xL := anchorXL (P (-2)); let xR := anchorXR (P 2)
    let yS := anchorYS ((P (-12)) 0) (P 4); let yT := anchorYT ((P 12) 0) (P (-4))
    (K ⊆ canonicalWedgeCone .T_L !₂[xL, 0] ∧ K ⊆ canonicalWedgeCone .T_L' !₂[xL, 0]) ∧
      (K ⊆ canonicalWedgeCone .T_R !₂[xR, 0] ∧ K ⊆ canonicalWedgeCone .T_R' !₂[xR, 0]) ∧
      K ⊆ canonicalWedgeCone .T_S !₂[(P (-12)) 0, yS] ∧
      K ⊆ canonicalWedgeCone .T_T !₂[(P 12) 0, yT] := by
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  exact ⟨subset_canonicalWedgeCone_L hK hPneg6_touch hPn1 hPm2,
    subset_canonicalWedgeCone_R hK hPneg6_touch hPn1 hP2,
    subset_canonicalWedgeCone_S hK hPm12 hP4,
    subset_canonicalWedgeCone_T hK hP12 hPm4⟩

private lemma case11_common_eqs {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6_y : (P 6) 1 = 0)
    (hxm2 : .px (-2) ∈ vars) (hym2 : .py (-2) ∈ vars) (hx2 : .px 2 ∈ vars) (hy2 : .py 2 ∈ vars)
    (hxm4 : .px (-4) ∈ vars) (hym4 : .py (-4) ∈ vars) (hx4 : .px 4 ∈ vars) (hy4 : .py 4 ∈ vars)
    (hxm : .px (-12) ∈ vars) (hxp : .px 12 ∈ vars)
    (hL : .xL ∈ vars) (hR : .xR ∈ vars) (hS : .yS ∈ vars) (hT : .yT ∈ vars)
    {xL xR yS yT : ℝ} (hxL : xL = anchorXL (P (-2))) (hxR : xR = anchorXR (P 2))
    (hyS : yS = anchorYS ((P (-12)) 0) (P 4)) (hyT : yT = anchorYT ((P 12) 0) (P (-4)))
    (xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW) (rowOnlineL vars (-2)) = 0 ∧
      evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW) (rowOnlineR vars 2) = 0 ∧
      evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW) (rowOnlineT vars (-4)) = 0 ∧
      evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW) (rowOnlineS vars 4) = 0 := by
  subst hxL hxR hyS hyT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [evalKRow_rowOnlineL hPneg6 hP6_y (fun _ ↦ hxm2) (fun _ _ ↦ hym2) hL,
      anchorXL_online, mul_zero]
  · rw [evalKRow_rowOnlineR hPneg6 hP6_y (fun _ ↦ hx2) (fun _ _ ↦ hy2) hR,
      anchorXR_online, mul_zero]
  · rw [evalKRow_rowOnlineT hPneg6 hP6_y (fun _ ↦ hxm4) (fun _ _ ↦ hym4) hxp hT,
      anchorYT_online, mul_zero]
  · rw [evalKRow_rowOnlineS hPneg6 hP6_y (fun _ ↦ hx4) (fun _ _ ↦ hy4) hxm hS,
      anchorYS_online, mul_zero]

private lemma case11_common_ineqs {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hP6_y : (P 6) 1 = 0) (hP6_touch : TouchesSupport K 0 (P 6))
    (hPm2 : TouchesSupport K (deg (-150)) (P (-2))) (hP2 : TouchesSupport K (deg 150) (P 2))
    (hPm4 : TouchesSupport K (deg (-120)) (P (-4))) (hP4 : TouchesSupport K (deg 120) (P 4))
    (hPm12 : TouchesSupport K (deg (-90)) (P (-12))) (hP12 : TouchesSupport K (deg 90) (P 12))
    (hxm4 : .px (-4) ∈ vars) (hym4 : .py (-4) ∈ vars) (hx4 : .px 4 ∈ vars) (hy4 : .py 4 ∈ vars)
    (hxm : .px (-12) ∈ vars) (hxp : .px 12 ∈ vars)
    (hL : .xL ∈ vars) (hR : .xR ∈ vars) (hS : .yS ∈ vars) (hT : .yT ∈ vars)
    {xL xR yS yT : ℝ} (hxL : xL = anchorXL (P (-2))) (hxR : xR = anchorXR (P 2))
    (hyS : yS = anchorYS ((P (-12)) 0) (P 4)) (hyT : yT = anchorYT ((P 12) 0) (P (-4)))
    (xW yW : ℝ) :
    0 ≤ evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW)
        (encodeRow vars [(.px 12, kOne12), (.xL, kNegOne12)]) + kNegB12.toReal ∧
      0 ≤ evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW)
        (encodeRow vars [(.xR, kOne12), (.px (-12), kNegOne12)]) + kNegB12.toReal ∧
      0 ≤ evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW)
        (encodeRow vars [(.yT, kOne12)]) + kNegB12.toReal ∧
      0 ≤ evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW)
        (encodeRow vars [(.yS, kOne12)]) + kNegB12.toReal ∧
      0 ≤ evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW) (rowFarR vars (-4)).1 +
        (rowFarR vars (-4)).2.toReal ∧
      0 ≤ evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW) (rowFarL vars 4).1 +
        (rowFarL vars 4).2.toReal := by
  subst hxL hxR hyS hyT
  obtain ⟨⟨hcL, hcL'⟩, ⟨hcR, hcR'⟩, hcS, hcT⟩ :=
    case11_common_cones hK hPneg6 hPneg6_touch hPm2 hP2 hPm4 hP4 hPm12 hP12
  have hg := evalKRow_delimiter_guards (vars := vars) (P := P) hP6_y
    (anchorXL (P (-2))) (anchorXR (P 2))
    (anchorYS ((P (-12)) 0) (P 4)) (anchorYT ((P 12) 0) (P (-4))) 0 0 xW yW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg.1 hxp hL]
    exact nonneg_mul_twelve_sub
      (canonical_escape_on_support_face hK huncov hcL' unitDir_shortNormal_T_L' hP12)
  · rw [hg.2.1 hR hxm]
    exact nonneg_mul_twelve_sub
      (canonical_escape_on_support_face hK huncov hcR' unitDir_shortNormal_T_R' hPm12)
  · rw [hg.2.2.1 hT]
    exact nonneg_mul_twelve_sub
      (canonical_escape_on_support_face hK huncov hcT unitDir_shortNormal_T_T hP6_touch)
  · rw [hg.2.2.2.1 hS]
    exact nonneg_mul_twelve_sub
      (canonical_escape_on_support_face hK huncov hcS unitDir_shortNormal_T_S hP6_touch)
  · rw [evalKRow_rowFarR hPneg6 hP6_y (fun _ ↦ hxm4) (fun _ _ ↦ hym4) hR]
    exact nonneg_mul_twelve_sub
      (canonical_escape_on_support_face hK huncov hcR unitDir_shortNormal_T_R hPm4)
  · rw [evalKRow_rowFarL hPneg6 hP6_y (fun _ ↦ hx4) (fun _ _ ↦ hy4) hL]
    exact nonneg_mul_twelve_sub
      (canonical_escape_on_support_face hK huncov hcL unitDir_shortNormal_T_L hP4)

private abbrev coreEqs11 (v : List VarTag) : List (List (Nat × KInt)) :=
  [rowOnlineL v (-2), rowOnlineR v 2, rowOnlineT v (-4), rowOnlineS v 4]

private abbrev coreIneqs11 (v : List VarTag) : List (List (Nat × KInt) × KInt) :=
  [(encodeRow v [(.px 12, kOne12), (.xL, kNegOne12)], kNegB12),
   (encodeRow v [(.xR, kOne12), (.px (-12), kNegOne12)], kNegB12),
   (encodeRow v [(.yT, kOne12)], kNegB12),
   (encodeRow v [(.yS, kOne12)], kNegB12),
   rowFarR v (-4), rowFarL v 4]

private lemma case11_branch_lower_bound {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {P : Int → Plane} (hPK : ∀ k2, P k2 ∈ K)
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hP6_y : (P 6) 1 = 0) (hP6_x : 0 ≤ (P 6) 0) (hP6_touch : TouchesSupport K 0 (P 6))
    (hPm2 : TouchesSupport K (deg (-150)) (P (-2))) (hP2 : TouchesSupport K (deg 150) (P 2))
    (hPm4 : TouchesSupport K (deg (-120)) (P (-4))) (hP4 : TouchesSupport K (deg 120) (P 4))
    (hPm12 : TouchesSupport K (deg (-90)) (P (-12))) (hP12 : TouchesSupport K (deg 90) (P 12))
    (b : BranchKind) (hb_mem : b ∈ allCertifiedBranchKinds)
    (pts2 : List Int) (hcorePts : ∀ k2 ∈ ([-4, -2, 2, 4] : List Int), k2 ∈ pts2)
    (extraEqs : List VarTag → List (List (Nat × KInt)))
    (extraIneqs : List VarTag → List (List (Nat × KInt) × KInt))
    (hb_def : buildBranchModel b =
      assembleModel pts2 false true true true true true true false false true
        (fun v ↦ coreEqs11 v ++ extraEqs v) (fun v ↦ coreIneqs11 v ++ extraIneqs v))
    (xW yW : ℝ) (hcW : K ⊆ canonicalWedgeCone .T_W !₂[xW, yW])
    (hextraEqs : let vars := buildVarList pts2 false true true true true true true false false true
      let xL := anchorXL (P (-2)); let xR := anchorXR (P 2)
      let yS := anchorYS ((P (-12)) 0) (P 4); let yT := anchorYT ((P 12) 0) (P (-4))
      (∀ k2 ∈ pts2, k2 ≠ -6 → .px k2 ∈ vars) →
      (∀ k2 ∈ pts2, k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars) →
      .xW ∈ vars → .yW ∈ vars →
      ∀ row ∈ extraEqs vars, evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW) row = 0)
    (hextraIneqs :
      let vars := buildVarList pts2 false true true true true true true false false true
      let xL := anchorXL (P (-2)); let xR := anchorXR (P 2)
      let yS := anchorYS ((P (-12)) 0) (P 4); let yT := anchorYT ((P 12) 0) (P (-4))
      (∀ k2 ∈ pts2, k2 ≠ -6 → .px k2 ∈ vars) →
      (∀ k2 ∈ pts2, k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars) →
      .xW ∈ vars → .yW ∈ vars →
      ∀ entry ∈ extraIneqs vars,
        0 ≤ evalKRow (coordVec vars P xL xR yS yT 0 0 xW yW) entry.1 + entry.2.toReal) :
    let vars := buildVarList pts2 false true true true true true true false false true
    let xL := anchorXL (P (-2)); let xR := anchorXR (P 2)
    let yS := anchorYS ((P (-12)) 0) (P 4); let yT := anchorYT ((P 12) 0) (P (-4))
    let z := coordVec vars P xL xR yS yT 0 0 xW yW
    ModelFeasible (buildBranchModel b) z ∧ (10048 : ℝ) / 10000 < polyChainLength (pts2.map P) := by
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  obtain ⟨⟨hcL, _⟩, ⟨hcR, _⟩, hcS, hcT⟩ :=
    case11_common_cones hK hPneg6 hPneg6_touch hPm2 hP2 hPm4 hP4 hPm12 hP12
  let xL := anchorXL (P (-2)); let xR := anchorXR (P 2)
  let yS := anchorYS ((P (-12)) 0) (P 4); let yT := anchorYT ((P 12) 0) (P (-4))
  let vars := buildVarList pts2 false true true true true true true false false true
  let z := coordVec vars P xL xR yS yT 0 0 xW yW
  have hfl := flag_mem_buildVarList pts2 false true true true true true true false false true
  have hx := fun k2 (hk : k2 ∈ pts2) (hne : k2 ≠ -6) ↦
    px_mem_buildVarList hk hne false true true true true true true false false true
  have hy := fun k2 (hk : k2 ∈ pts2) (e1 : k2 ≠ -6) (e2 : k2 ≠ 6) ↦
    py_mem_buildVarList hk e1 e2 false true true true true true true false false true
  obtain ⟨hmWx, hmWy⟩ := hfl.2.2.2.2.2.2.2.2.2 rfl
  have hcEq := case11_common_eqs hPneg6 hP6_y
    (hx (-2) (hcorePts (-2) (by decide)) (by omega))
    (hy (-2) (hcorePts (-2) (by decide)) (by omega) (by omega))
    (hx 2 (hcorePts 2 (by decide)) (by omega))
    (hy 2 (hcorePts 2 (by decide)) (by omega) (by omega))
    (hx (-4) (hcorePts (-4) (by decide)) (by omega))
    (hy (-4) (hcorePts (-4) (by decide)) (by omega) (by omega))
    (hx 4 (hcorePts 4 (by decide)) (by omega))
    (hy 4 (hcorePts 4 (by decide)) (by omega) (by omega))
    (hfl.2.1 rfl) (hfl.2.2.1 rfl) (hfl.2.2.2.1 rfl)
    (hfl.2.2.2.2.1 rfl) (hfl.2.2.2.2.2.1 rfl) (hfl.2.2.2.2.2.2.1 rfl)
    (xL := xL) (xR := xR) (yS := yS) (yT := yT) rfl rfl rfl rfl xW yW
  have hcIn := case11_common_ineqs hK huncov hPneg6 hPneg6_touch hP6_y hP6_touch
    hPm2 hP2 hPm4 hP4 hPm12 hP12
    (hx (-4) (hcorePts (-4) (by decide)) (by omega))
    (hy (-4) (hcorePts (-4) (by decide)) (by omega) (by omega))
    (hx 4 (hcorePts 4 (by decide)) (by omega))
    (hy 4 (hcorePts 4 (by decide)) (by omega) (by omega))
    (hfl.2.1 rfl) (hfl.2.2.1 rfl) (hfl.2.2.2.1 rfl)
    (hfl.2.2.2.2.1 rfl) (hfl.2.2.2.2.2.1 rfl) (hfl.2.2.2.2.2.2.1 rfl)
    (xL := xL) (xR := xR) (yS := yS) (yT := yT) rfl rfl rfl rfl xW yW
  obtain ⟨hz, hlen⟩ := assembleModel_feasible pts2
    false true true true true true true false false true
    (fun v ↦ coreEqs11 v ++ extraEqs v) (fun v ↦ coreIneqs11 v ++ extraIneqs v)
    (xL := xL) (xR := xR) (yS := yS) (yT := yT) (xU := 0) (xV := 0) (xW := xW) (yW := yW)
    hPneg6 hP6_y (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl) vacFalse vacFalse
    (fun k2 _ ↦ y_nonneg_of_touchesSupport_zero hK hPneg6_touch hPn1 _ (hPK k2)) (fun _ ↦ hP6_x)
    vacFalse (fun _ k2 _ ↦ x_ge_of_touchesSupport_neg90 hK hPm12 _ (hPK k2))
    (fun _ k2 _ ↦ x_le_of_touchesSupport_90 hK hP12 _ (hPK k2))
    (fun _ k2 _ ↦ hcL (hPK k2)) (fun _ k2 _ ↦ hcR (hPK k2))
    (fun _ k2 _ ↦ hcS (hPK k2)) (fun _ k2 _ ↦ hcT (hPK k2))
    vacFalse vacFalse (fun _ k2 _ ↦ hcW (hPK k2))
    (fun row hrow ↦ by
      rcases List.mem_append.mp hrow with hc | he
      · simp only [coreEqs11, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h | h | h | h
        · rw [h]; exact hcEq.1
        · rw [h]; exact hcEq.2.1
        · rw [h]; exact hcEq.2.2.1
        · rw [h]; exact hcEq.2.2.2
      · exact hextraEqs hx hy hmWx hmWy row he)
    (fun entry hentry ↦ by
      rcases List.mem_append.mp hentry with hc | he
      · simp only [coreIneqs11, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h | h | h | h | h | h
        · rw [h]; dsimp only; exact hcIn.1
        · rw [h]; dsimp only; exact hcIn.2.1
        · rw [h]; dsimp only; exact hcIn.2.2.1
        · rw [h]; dsimp only; exact hcIn.2.2.2.1
        · rw [h]; exact hcIn.2.2.2.2.1
        · rw [h]; exact hcIn.2.2.2.2.2
      · exact hextraIneqs hx hy hmWx hmWy entry he)
  have hzb : ModelFeasible (buildBranchModel b) z := by rw [hb_def]; exact hz
  have hlenb : modelChainLength (buildBranchModel b) z = polyChainLength (pts2.map P) := by
    rw [hb_def]; exact hlen
  have hgt := dual_lower_bound_certificate b (allCertifiedBranchKinds_verified b hb_mem) z hzb
  rw [hlenb] at hgt
  exact ⟨hzb, hgt⟩

/-- Under the normalized base gauge and oriented support contacts at `-150°, 150°, -120°, 120°,
-105°, 105°, -15°, 15°, -90°, 90°`, `.case11a` is feasible and both its canonical chain and every
companion order `AuxBranchKind.case11Sub chainPts2 ∈ certBatch13Kinds` strictly exceed `1.0048`. -/
theorem branch_cert_case11 {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {P : Int → Plane} (hPK : ∀ k2, P k2 ∈ K)
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hP6_y : (P 6) 1 = 0) (hP6_x : 0 ≤ (P 6) 0) (hP6_touch : TouchesSupport K 0 (P 6))
    (hPm2 : TouchesSupport K (deg (-150)) (P (-2))) (hP2 : TouchesSupport K (deg 150) (P 2))
    (hPm4 : TouchesSupport K (deg (-120)) (P (-4))) (hP4 : TouchesSupport K (deg 120) (P 4))
    (hPm5 : TouchesSupport K (deg (-105)) (P (-5))) (hP5 : TouchesSupport K (deg 105) (P 5))
    (hPm7 : TouchesSupport K (deg (-15)) (P (-7))) (hP7 : TouchesSupport K (deg 15) (P 7))
    (hPm12 : TouchesSupport K (deg (-90)) (P (-12))) (hP12 : TouchesSupport K (deg 90) (P 12)) :
    (∃ z, ModelFeasible (buildBranchModel .case11a) z) ∧
      (10048 : ℝ) / 10000 <
        polyChainLength ([-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12].map P) ∧
      (∀ chainPts2, AuxBranchKind.case11Sub chainPts2 ∈ certBatch13Kinds →
        (10048 : ℝ) / 10000 < polyChainLength (chainPts2.map P)) := by
  obtain ⟨hcW, hcW'⟩ := subset_canonicalWedgeCone_W hK hPm5 hP5
  obtain ⟨hwl_on, hwr_on⟩ := anchorW_online (P (-5)) (P 5)
  let xL := anchorXL (P (-2)); let xR := anchorXR (P 2)
  let yS := anchorYS ((P (-12)) 0) (P 4); let yT := anchorYT ((P 12) 0) (P (-4))
  let xW := anchorXW (P (-5)) (P 5); let yW := anchorYW (P (-5)) (P 5)
  let z := coordVec vars11a P xL xR yS yT 0 0 xW yW
  obtain ⟨hz11a, hgt⟩ := case11_branch_lower_bound hK huncov hPK hPneg6 hPneg6_touch hP6_y hP6_x
    hP6_touch hPm2 hP2 hPm4 hP4 hPm12 hP12 .case11a case11a_mem_allCertified pts11a (by decide)
    (fun v ↦ [rowOnlineWl v (-5), rowOnlineWr v 5]) (fun v ↦ [rowFarWr v 7, rowFarWl v (-7)])
    rfl xW yW hcW
    (fun hx hy hmWx hmWy row hrow ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl
      · rw [evalKRow_rowOnlineWl hPneg6 hP6_y (hx (-5) (by decide)) (hy (-5) (by decide))
          hmWx hmWy, hwl_on, mul_zero]
      · rw [evalKRow_rowOnlineWr hPneg6 hP6_y (hx 5 (by decide)) (hy 5 (by decide))
          hmWx hmWy, hwr_on, mul_zero])
    (fun hx hy hmWx hmWy entry hentry ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
      rcases hentry with rfl | rfl
      · rw [evalKRow_rowFarWr hPneg6 hP6_y (hx 7 (by decide)) (hy 7 (by decide)) hmWx hmWy]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcW unitDir_shortNormal_T_W hP7)
      · rw [evalKRow_rowFarWl hPneg6 hP6_y (hx (-7) (by decide)) (hy (-7) (by decide)) hmWx hmWy]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcW' unitDir_shortNormal_T_W' hPm7))
  refine ⟨⟨z, hz11a⟩, hgt, fun chainPts2 hsub ↦ ?_⟩
  have hsub_pts := case11Sub_subset_pts11a hsub
  have hx := fun k2 (hk : k2 ∈ chainPts2) (hne : k2 ≠ -6) ↦
    px_mem_buildVarList (hsub_pts k2 hk) hne false true true true true true true false false true
  have hy := fun k2 (hk : k2 ∈ chainPts2) (e1 : k2 ≠ -6) (e2 : k2 ≠ 6) ↦
    py_mem_buildVarList (hsub_pts k2 hk) e1 e2 false true true true true true true false false true
  have haux_gt := aux_dual_lower_bound_certificate (.case11Sub chainPts2) hsub z
    (modelFeasible_of_eqs_ineqs rfl rfl hz11a)
  have haux_len : modelChainLength (buildAuxBranchModel (.case11Sub chainPts2)) z =
      polyChainLength (chainPts2.map P) :=
    modelChainLength_eq_polyChainLength (vars := vars11a) (pts2 := chainPts2)
      hPneg6 hP6_y hx hy (buildBranchModel .case11a).numVars (buildBranchModel .case11a).eqs12
      (buildBranchModel .case11a).ineqs12 xL xR yS yT 0 0 xW yW
  rwa [haux_len] at haux_gt

/-- Under the normalized base gauge and oriented support contacts (including late left wedge contact
`P (-13)` at `-105°`, right wedge contact `PWr` at `105°`, and `P 7` at `15°`), `.case11b` is
feasible and `polyChainLength ([-13, -12, -6, -4, -2, 2, 4, 6, 7, 12].map P) > 1.0048`. -/
theorem branch_cert_case11b {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {P : Int → Plane} (hPK : ∀ k2, P k2 ∈ K)
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hP6_y : (P 6) 1 = 0) (hP6_x : 0 ≤ (P 6) 0) (hP6_touch : TouchesSupport K 0 (P 6))
    (hPm2 : TouchesSupport K (deg (-150)) (P (-2))) (hP2 : TouchesSupport K (deg 150) (P 2))
    (hPm4 : TouchesSupport K (deg (-120)) (P (-4))) (hP4 : TouchesSupport K (deg 120) (P 4))
    (hPm13 : TouchesSupport K (deg (-105)) (P (-13)))
    {PWr : Plane} (hPWr : TouchesSupport K (deg 105) PWr)
    (hP7 : TouchesSupport K (deg 15) (P 7))
    (hPm12 : TouchesSupport K (deg (-90)) (P (-12))) (hP12 : TouchesSupport K (deg 90) (P 12)) :
    (∃ z, ModelFeasible (buildBranchModel .case11b) z) ∧
      (10048 : ℝ) / 10000 <
        polyChainLength ([-13, -12, -6, -4, -2, 2, 4, 6, 7, 12].map P) := by
  obtain ⟨hcW, _⟩ := subset_canonicalWedgeCone_W hK hPm13 hPWr
  obtain ⟨hwl_on, _⟩ := anchorW_online (P (-13)) PWr
  obtain ⟨hz11b, hgt⟩ := case11_branch_lower_bound hK huncov hPK hPneg6 hPneg6_touch hP6_y hP6_x
    hP6_touch hPm2 hP2 hPm4 hP4 hPm12 hP12 .case11b case11b_mem_allCertified pts11b (by decide)
    (fun v ↦ [rowOnlineWl v (-13)]) (fun v ↦ [rowFarWr v 7])
    rfl (anchorXW (P (-13)) PWr) (anchorYW (P (-13)) PWr) hcW
    (fun hx hy hmWx hmWy row hrow ↦ by
      simp only [List.mem_singleton] at hrow; subst hrow
      rw [evalKRow_rowOnlineWl hPneg6 hP6_y (hx (-13) (by decide)) (hy (-13) (by decide))
        hmWx hmWy, hwl_on, mul_zero])
    (fun hx hy hmWx hmWy entry hentry ↦ by
      simp only [List.mem_singleton] at hentry; subst hentry
      rw [evalKRow_rowFarWr hPneg6 hP6_y (hx 7 (by decide)) (hy 7 (by decide)) hmWx hmWy]
      exact nonneg_mul_twelve_sub
        (canonical_escape_on_support_face hK huncov hcW unitDir_shortNormal_T_W hP7))
  exact ⟨⟨_, hz11b⟩, hgt⟩

/-- Under the normalized base gauge and oriented support contacts (including both late wedge
contacts `P (-13), P 13` at `±105°` and `±15°`), `.case11c` is feasible and
`polyChainLength ([-13, -12, -6, -4, -2, 2, 4, 6, 12, 13].map P) > 1.0048`. -/
theorem branch_cert_case11c {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {P : Int → Plane} (hPK : ∀ k2, P k2 ∈ K)
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hP6_y : (P 6) 1 = 0) (hP6_x : 0 ≤ (P 6) 0) (hP6_touch : TouchesSupport K 0 (P 6))
    (hPm2 : TouchesSupport K (deg (-150)) (P (-2))) (hP2 : TouchesSupport K (deg 150) (P 2))
    (hPm4 : TouchesSupport K (deg (-120)) (P (-4))) (hP4 : TouchesSupport K (deg 120) (P 4))
    (hPm13 : TouchesSupport K (deg (-105)) (P (-13))) (hP13 : TouchesSupport K (deg 105) (P 13))
    (hPm13_esc : TouchesSupport K (deg (-15)) (P (-13)))
    (hP13_esc : TouchesSupport K (deg 15) (P 13))
    (hPm12 : TouchesSupport K (deg (-90)) (P (-12))) (hP12 : TouchesSupport K (deg 90) (P 12)) :
    (∃ z, ModelFeasible (buildBranchModel .case11c) z) ∧
      (10048 : ℝ) / 10000 <
        polyChainLength ([-13, -12, -6, -4, -2, 2, 4, 6, 12, 13].map P) := by
  obtain ⟨hcW, hcW'⟩ := subset_canonicalWedgeCone_W hK hPm13 hP13
  obtain ⟨hwl_on, hwr_on⟩ := anchorW_online (P (-13)) (P 13)
  obtain ⟨hz11c, hgt⟩ := case11_branch_lower_bound hK huncov hPK hPneg6 hPneg6_touch hP6_y hP6_x
    hP6_touch hPm2 hP2 hPm4 hP4 hPm12 hP12 .case11c case11c_mem_allCertified pts11c (by decide)
    (fun v ↦ [rowOnlineWl v (-13), rowOnlineWr v 13])
    (fun v ↦ [rowFarWl v (-13), rowFarWr v 13])
    rfl (anchorXW (P (-13)) (P 13)) (anchorYW (P (-13)) (P 13)) hcW
    (fun hx hy hmWx hmWy row hrow ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl
      · rw [evalKRow_rowOnlineWl hPneg6 hP6_y (hx (-13) (by decide)) (hy (-13) (by decide))
          hmWx hmWy, hwl_on, mul_zero]
      · rw [evalKRow_rowOnlineWr hPneg6 hP6_y (hx 13 (by decide)) (hy 13 (by decide))
          hmWx hmWy, hwr_on, mul_zero])
    (fun hx hy hmWx hmWy entry hentry ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
      rcases hentry with rfl | rfl
      · rw [evalKRow_rowFarWl hPneg6 hP6_y (hx (-13) (by decide)) (hy (-13) (by decide))
          hmWx hmWy]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcW' unitDir_shortNormal_T_W' hPm13_esc)
      · rw [evalKRow_rowFarWr hPneg6 hP6_y (hx 13 (by decide)) (hy 13 (by decide)) hmWx hmWy]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcW unitDir_shortNormal_T_W hP13_esc))
  exact ⟨⟨_, hz11c⟩, hgt⟩

/-- When `P (-2), P 2, P (-4), P 14` touch `K` at `deg (-150), deg 150, deg (-120), deg 120`,
`.case12` is feasible and `polyChainLength ([-6, -4, -2, 2, 6, 14].map P) > 1.0048`. -/
theorem branch_cert_case12 {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {P : Int → Plane} (hPK : ∀ k2, P k2 ∈ K)
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hP6_y : (P 6) 1 = 0) (hP6_x : 0 ≤ (P 6) 0)
    (hPm2 : TouchesSupport K (deg (-150)) (P (-2))) (hP2 : TouchesSupport K (deg 150) (P 2))
    (hPm4 : TouchesSupport K (deg (-120)) (P (-4))) (hP14 : TouchesSupport K (deg 120) (P 14)) :
    (∃ z, ModelFeasible (buildBranchModel .case12) z) ∧
      (10048 : ℝ) / 10000 < polyChainLength ([-6, -4, -2, 2, 6, 14].map P) := by
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  obtain ⟨hcL, _⟩ := subset_canonicalWedgeCone_L hK hPneg6_touch hPn1 hPm2
  obtain ⟨hcR, _⟩ := subset_canonicalWedgeCone_R hK hPneg6_touch hPn1 hP2
  let pts := ([-6, -4, -2, 2, 6, 14] : List Int)
  let vars := buildVarList pts false false false true true false false false false false
  let z := coordVec vars P (anchorXL (P (-2))) (anchorXR (P 2)) 0 0 0 0 0 0
  have hfl := flag_mem_buildVarList pts false false false true true false false false false false
  have hx := fun k2 (hk : k2 ∈ pts) (hne : k2 ≠ -6) ↦
    px_mem_buildVarList hk hne false false false true true false false false false false
  have hy := fun k2 (hk : k2 ∈ pts) (e1 : k2 ≠ -6) (e2 : k2 ≠ 6) ↦
    py_mem_buildVarList hk e1 e2 false false false true true false false false false false
  obtain ⟨hz, hlen⟩ := assembleModel_feasible pts
    false false false true true false false false false false
    (fun v ↦ [rowOnlineL v (-2), rowOnlineR v 2]) (fun v ↦ [rowFarR v (-4), rowFarL v 14])
    (xL := anchorXL (P (-2))) (xR := anchorXR (P 2))
    (yS := 0) (yT := 0) (xU := 0) (xV := 0) (xW := 0) (yW := 0)
    hPneg6 hP6_y vacFalse vacFalse vacFalse vacFalse
    (fun k2 _ ↦ y_nonneg_of_touchesSupport_zero hK hPneg6_touch hPn1 _ (hPK k2))
    (fun _ ↦ hP6_x) vacFalse vacFalse vacFalse
    (fun _ k2 _ ↦ hcL (hPK k2)) (fun _ k2 _ ↦ hcR (hPK k2))
    vacFalse vacFalse vacFalse vacFalse vacFalse
    (by
      intro row hrow; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl
      · rw [evalKRow_rowOnlineL hPneg6 hP6_y (hx (-2) (by decide)) (hy (-2) (by decide))
          (hfl.2.2.2.1 rfl), anchorXL_online, mul_zero]
      · rw [evalKRow_rowOnlineR hPneg6 hP6_y (hx 2 (by decide)) (hy 2 (by decide))
          (hfl.2.2.2.2.1 rfl), anchorXR_online, mul_zero])
    (by
      intro entry hentry; simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
      rcases hentry with rfl | rfl
      · rw [evalKRow_rowFarR hPneg6 hP6_y (hx (-4) (by decide)) (hy (-4) (by decide))
          (hfl.2.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcR unitDir_shortNormal_T_R hPm4)
      · rw [evalKRow_rowFarL hPneg6 hP6_y (hx 14 (by decide)) (hy 14 (by decide))
          (hfl.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcL unitDir_shortNormal_T_L hP14))
  have hz12 : ModelFeasible (buildBranchModel .case12) z := hz
  have hlen12 : modelChainLength (buildBranchModel .case12) z = polyChainLength (pts.map P) := hlen
  have hgt := dual_lower_bound_certificate .case12
    (allCertifiedBranchKinds_verified .case12 case12_mem_allCertified) z hz12
  rw [hlen12] at hgt; exact ⟨⟨z, hz12⟩, hgt⟩

/-- When `P (-2), P 2, P (-14), P 14` touch `K` at `deg (-150), deg 150, deg (-120), deg 120`,
`.case13` is feasible and `polyChainLength ([-14, -6, -2, 2, 6, 14].map P) > 1.0048`. -/
theorem branch_cert_case13 {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {P : Int → Plane} (hPK : ∀ k2, P k2 ∈ K)
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hP6_y : (P 6) 1 = 0) (hP6_x : 0 ≤ (P 6) 0)
    (hPm2 : TouchesSupport K (deg (-150)) (P (-2))) (hP2 : TouchesSupport K (deg 150) (P 2))
    (hPm14 : TouchesSupport K (deg (-120)) (P (-14))) (hP14 : TouchesSupport K (deg 120) (P 14)) :
    (∃ z, ModelFeasible (buildBranchModel .case13) z) ∧
      (10048 : ℝ) / 10000 < polyChainLength ([-14, -6, -2, 2, 6, 14].map P) := by
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  obtain ⟨hcL, _⟩ := subset_canonicalWedgeCone_L hK hPneg6_touch hPn1 hPm2
  obtain ⟨hcR, _⟩ := subset_canonicalWedgeCone_R hK hPneg6_touch hPn1 hP2
  let pts := ([-14, -6, -2, 2, 6, 14] : List Int)
  let vars := buildVarList pts false false false true true false false false false false
  let z := coordVec vars P (anchorXL (P (-2))) (anchorXR (P 2)) 0 0 0 0 0 0
  have hfl := flag_mem_buildVarList pts false false false true true false false false false false
  have hx := fun k2 (hk : k2 ∈ pts) (hne : k2 ≠ -6) ↦
    px_mem_buildVarList hk hne false false false true true false false false false false
  have hy := fun k2 (hk : k2 ∈ pts) (e1 : k2 ≠ -6) (e2 : k2 ≠ 6) ↦
    py_mem_buildVarList hk e1 e2 false false false true true false false false false false
  obtain ⟨hz, hlen⟩ := assembleModel_feasible pts
    false false false true true false false false false false
    (fun v ↦ [rowOnlineL v (-2), rowOnlineR v 2]) (fun v ↦ [rowFarR v (-14), rowFarL v 14])
    (xL := anchorXL (P (-2))) (xR := anchorXR (P 2))
    (yS := 0) (yT := 0) (xU := 0) (xV := 0) (xW := 0) (yW := 0)
    hPneg6 hP6_y vacFalse vacFalse vacFalse vacFalse
    (fun k2 _ ↦ y_nonneg_of_touchesSupport_zero hK hPneg6_touch hPn1 _ (hPK k2))
    (fun _ ↦ hP6_x) vacFalse vacFalse vacFalse
    (fun _ k2 _ ↦ hcL (hPK k2)) (fun _ k2 _ ↦ hcR (hPK k2))
    vacFalse vacFalse vacFalse vacFalse vacFalse
    (by
      intro row hrow; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl
      · rw [evalKRow_rowOnlineL hPneg6 hP6_y (hx (-2) (by decide)) (hy (-2) (by decide))
          (hfl.2.2.2.1 rfl), anchorXL_online, mul_zero]
      · rw [evalKRow_rowOnlineR hPneg6 hP6_y (hx 2 (by decide)) (hy 2 (by decide))
          (hfl.2.2.2.2.1 rfl), anchorXR_online, mul_zero])
    (by
      intro entry hentry; simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
      rcases hentry with rfl | rfl
      · rw [evalKRow_rowFarR hPneg6 hP6_y (hx (-14) (by decide)) (hy (-14) (by decide))
          (hfl.2.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcR unitDir_shortNormal_T_R hPm14)
      · rw [evalKRow_rowFarL hPneg6 hP6_y (hx 14 (by decide)) (hy 14 (by decide))
          (hfl.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcL unitDir_shortNormal_T_L hP14))
  have hz13 : ModelFeasible (buildBranchModel .case13) z := hz
  have hlen13 : modelChainLength (buildBranchModel .case13) z = polyChainLength (pts.map P) := hlen
  have hgt := dual_lower_bound_certificate .case13
    (allCertifiedBranchKinds_verified .case13 case13_mem_allCertified) z hz13
  rw [hlen13] at hgt; exact ⟨⟨z, hz13⟩, hgt⟩

/-- For every permutation `rp` of `[8, 14, 16]`, `.case21 rp` is feasible and both
`([-10, -6, -4, -2, 0, 6] ++ rp).map P` and `([-6, -10, -4, -2, 0, 6] ++ rp).map P` have polygonal
chain length strictly exceeding `1.0048`. -/
theorem branch_cert_case21 {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {P : Int → Plane} (hPK : ∀ k2, P k2 ∈ K)
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hP6_y : (P 6) 1 = 0) (hP6_x : 0 ≤ (P 6) 0) (hP0_touch : TouchesSupport K Real.pi (P 0))
    (hPm2 : TouchesSupport K (deg (-150)) (P (-2))) (hP16 : TouchesSupport K (deg 150) (P 16))
    (hPm4 : TouchesSupport K (deg (-120)) (P (-4))) (hP14 : TouchesSupport K (deg 120) (P 14))
    (hP8 : TouchesSupport K (deg 30) (P 8)) (hPm10 : TouchesSupport K (deg (-60)) (P (-10)))
    {rp : List Int} (hrp : rp.Perm [8, 14, 16]) :
    BranchKind.case21 rp ∈ allCertifiedBranchKinds ∧
      (∃ z, ModelFeasible (buildBranchModel (.case21 rp)) z) ∧
      (10048 : ℝ) / 10000 < polyChainLength (([-10, -6, -4, -2, 0, 6] ++ rp).map P) ∧
      (10048 : ℝ) / 10000 < polyChainLength (([-6, -10, -4, -2, 0, 6] ++ rp).map P) := by
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  obtain ⟨hcL, _⟩ := subset_canonicalWedgeCone_L hK hPneg6_touch hPn1 hPm2
  obtain ⟨hcR, _⟩ := subset_canonicalWedgeCone_R hK hPneg6_touch hPn1 hP16
  obtain ⟨hcV, _⟩ := subset_canonicalWedgeCone_V hK hP0_touch hP8
  let pts := ([-10, -6, -4, -2, 0, 6] : List Int) ++ rp
  let vars := buildVarList pts true false false true true false false false true false
  let z := coordVec vars P (anchorXL (P (-2))) (anchorXR (P 16)) 0 0 0
    (anchorXV ((P 0) 1) (P 8)) 0 0
  have hfl := flag_mem_buildVarList pts true false false true true false false false true false
  have hx := fun k2 (hk : k2 ∈ pts) (hne : k2 ≠ -6) ↦
    px_mem_buildVarList hk hne true false false true true false false false true false
  have hy := fun k2 (hk : k2 ∈ pts) (e1 : k2 ≠ -6) (e2 : k2 ≠ 6) ↦
    py_mem_buildVarList hk e1 e2 true false false true true false false false true false
  have h8 : (8 : Int) ∈ pts := List.mem_append_right _ (hrp.mem_iff.mpr (by decide))
  have h14 : (14 : Int) ∈ pts := List.mem_append_right _ (hrp.mem_iff.mpr (by decide))
  have h16 : (16 : Int) ∈ pts := List.mem_append_right _ (hrp.mem_iff.mpr (by decide))
  have hm2 : (-2 : Int) ∈ pts := List.mem_append_left _ (by decide)
  have hm4 : (-4 : Int) ∈ pts := List.mem_append_left _ (by decide)
  have hm10 : (-10 : Int) ∈ pts := List.mem_append_left _ (by decide)
  obtain ⟨hz, hlen⟩ := assembleModel_feasible pts
    true false false true true false false false true false
    (fun v ↦ [rowOnlineL v (-2), rowOnlineR v 16, rowOnlineV v])
    (fun v ↦ [rowFarR v (-4), rowFarL v 14, rowFarV v])
    (xL := anchorXL (P (-2))) (xR := anchorXR (P 16))
    (yS := 0) (yT := 0) (xU := 0) (xV := anchorXV ((P 0) 1) (P 8)) (xW := 0) (yW := 0)
    hPneg6 hP6_y vacFalse vacFalse vacFalse (fun _ ↦ Or.inl rfl)
    (fun k2 _ ↦ y_nonneg_of_touchesSupport_zero hK hPneg6_touch hPn1 _ (hPK k2)) (fun _ ↦ hP6_x)
    (fun _ ↦ ⟨fun k2 _ ↦ y_le_of_touchesSupport_pi hK hP0_touch _ (hPK k2),
      y_nonneg_of_touchesSupport_zero hK hPneg6_touch hPn1 _ (hPK 0)⟩)
    vacFalse vacFalse (fun _ k2 _ ↦ hcL (hPK k2)) (fun _ k2 _ ↦ hcR (hPK k2))
    vacFalse vacFalse vacFalse (fun _ k2 _ ↦ hcV (hPK k2)) vacFalse
    (by
      intro row hrow; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl | rfl
      · rw [evalKRow_rowOnlineL hPneg6 hP6_y (hx (-2) hm2) (hy (-2) hm2) (hfl.2.2.2.1 rfl),
          anchorXL_online, mul_zero]
      · rw [evalKRow_rowOnlineR hPneg6 hP6_y (hx 16 h16) (hy 16 h16) (hfl.2.2.2.2.1 rfl),
          anchorXR_online, mul_zero]
      · rw [evalKRow_rowOnlineV (hx 8 h8 (by omega)) (hy 8 h8 (by omega) (by omega))
          (hfl.1 rfl) (hfl.2.2.2.2.2.2.2.2.1 rfl), anchorXV_online, mul_zero])
    (by
      intro entry hentry; simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
      rcases hentry with rfl | rfl | rfl
      · rw [evalKRow_rowFarR hPneg6 hP6_y (hx (-4) hm4) (hy (-4) hm4) (hfl.2.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcR unitDir_shortNormal_T_R hPm4)
      · rw [evalKRow_rowFarL hPneg6 hP6_y (hx 14 h14) (hy 14 h14) (hfl.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcL unitDir_shortNormal_T_L hP14)
      · rw [evalKRow_rowFarV (hx (-10) hm10 (by omega)) (hy (-10) hm10 (by omega) (by omega))
          (hfl.1 rfl) (hfl.2.2.2.2.2.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcV unitDir_shortNormal_T_V hPm10))
  have hz21 : ModelFeasible (buildBranchModel (.case21 rp)) z := hz
  have hlen21 : modelChainLength (buildBranchModel (.case21 rp)) z = polyChainLength (pts.map P) :=
    hlen
  have hmem := case21_mem_allCertified hrp
  have hgt := dual_lower_bound_certificate (.case21 rp)
    (allCertifiedBranchKinds_verified _ hmem) z hz21
  rw [hlen21] at hgt
  have haux_gt := aux_dual_lower_bound_certificate (.case21Inner rp)
    (case21Inner_mem_certBatch13 hrp) z (modelFeasible_of_eqs_ineqs rfl rfl hz21)
  have haux_len : modelChainLength (buildAuxBranchModel (.case21Inner rp)) z =
      polyChainLength ((([-6, -10, -4, -2, 0, 6] : List Int) ++ rp).map P) :=
    modelChainLength_eq_polyChainLength (vars := vars)
      (pts2 := ([-6, -10, -4, -2, 0, 6] : List Int) ++ rp) hPneg6 hP6_y
      (fun k2 hk ↦ hx k2 (mem_pts21_of_inner hk)) (fun k2 hk ↦ hy k2 (mem_pts21_of_inner hk))
      (buildBranchModel (.case21 rp)).numVars (buildBranchModel (.case21 rp)).eqs12
      (buildBranchModel (.case21 rp)).ineqs12
      (anchorXL (P (-2))) (anchorXR (P 16)) 0 0 0 (anchorXV ((P 0) 1) (P 8)) 0 0
  rw [haux_len] at haux_gt; exact ⟨hmem, ⟨z, hz21⟩, hgt, haux_gt⟩

/-- For every `leftAlt : Bool` and permutation `rp` of `[8, 14, 16]`, `.case22 leftAlt rp` is
feasible and its polygonal chain length strictly exceeds `1.0048`. -/
theorem branch_cert_case22 {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {P : Int → Plane} (hPK : ∀ k2, P k2 ∈ K)
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hP6_y : (P 6) 1 = 0) (hP6_x : 0 ≤ (P 6) 0) (hP0_touch : TouchesSupport K Real.pi (P 0))
    (hPm2 : TouchesSupport K (deg (-150)) (P (-2))) (hP16 : TouchesSupport K (deg 150) (P 16))
    (hPm14 : TouchesSupport K (deg (-120)) (P (-14))) (hP14 : TouchesSupport K (deg 120) (P 14))
    (hP8 : TouchesSupport K (deg 30) (P 8)) (hPm12 : TouchesSupport K (deg (-90)) (P (-12)))
    (leftAlt : Bool) {rp : List Int} (hrp : rp.Perm [8, 14, 16]) :
    BranchKind.case22 leftAlt rp ∈ allCertifiedBranchKinds ∧
      (∃ z, ModelFeasible (buildBranchModel (.case22 leftAlt rp)) z) ∧
      (10048 : ℝ) / 10000 < polyChainLength
        (((if leftAlt then [-12, -14, -6] else [-14, -12, -6]) ++ [-2, 0, 6] ++ rp).map P) := by
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  obtain ⟨hcL, _⟩ := subset_canonicalWedgeCone_L hK hPneg6_touch hPn1 hPm2
  obtain ⟨hcR, _⟩ := subset_canonicalWedgeCone_R hK hPneg6_touch hPn1 hP16
  obtain ⟨hcV, hcV'⟩ := subset_canonicalWedgeCone_V hK hP0_touch hP8
  let lp : List Int := if leftAlt then [-12, -14, -6] else [-14, -12, -6]
  let pts := lp ++ [-2, 0, 6] ++ rp
  let vars := buildVarList pts true true false true true false false false true false
  let z := coordVec vars P (anchorXL (P (-2))) (anchorXR (P 16)) 0 0 0
    (anchorXV ((P 0) 1) (P 8)) 0 0
  have hfl := flag_mem_buildVarList pts true true false true true false false false true false
  have hx := fun k2 (hk : k2 ∈ pts) (hne : k2 ≠ -6) ↦
    px_mem_buildVarList hk hne true true false true true false false false true false
  have hy := fun k2 (hk : k2 ∈ pts) (e1 : k2 ≠ -6) (e2 : k2 ≠ 6) ↦
    py_mem_buildVarList hk e1 e2 true true false true true false false false true false
  have h8 : (8 : Int) ∈ pts := List.mem_append_right _ (hrp.mem_iff.mpr (by decide))
  have h14 : (14 : Int) ∈ pts := List.mem_append_right _ (hrp.mem_iff.mpr (by decide))
  have h16 : (16 : Int) ∈ pts := List.mem_append_right _ (hrp.mem_iff.mpr (by decide))
  have hm2 : (-2 : Int) ∈ pts := List.mem_append_left _ (List.mem_append_right _ (by decide))
  have hm14 : (-14 : Int) ∈ pts := by
    refine List.mem_append_left _ (List.mem_append_left _ ?_); dsimp [lp]; cases leftAlt <;> decide
  have hguards := evalKRow_delimiter_guards (vars := vars) hP6_y
    (anchorXL (P (-2))) (anchorXR (P 16)) 0 0 0 (anchorXV ((P 0) 1) (P 8)) 0 0
  obtain ⟨hz, hlen⟩ := assembleModel_feasible pts
    true true false true true false false false true false
    (fun v ↦ [rowOnlineL v (-2), rowOnlineR v 16, rowOnlineV v])
    (fun v ↦ [rowFarR v (-14), rowFarL v 14,
      (encodeRow v [(.xV, kOne12), (.px (-12), kNegOne12)], kNegB12)])
    (xL := anchorXL (P (-2))) (xR := anchorXR (P 16))
    (yS := 0) (yT := 0) (xU := 0) (xV := anchorXV ((P 0) 1) (P 8)) (xW := 0) (yW := 0)
    hPneg6 hP6_y vacFalse vacFalse vacFalse (fun _ ↦ Or.inl rfl)
    (fun k2 _ ↦ y_nonneg_of_touchesSupport_zero hK hPneg6_touch hPn1 _ (hPK k2)) (fun _ ↦ hP6_x)
    (fun _ ↦ ⟨fun k2 _ ↦ y_le_of_touchesSupport_pi hK hP0_touch _ (hPK k2),
      y_nonneg_of_touchesSupport_zero hK hPneg6_touch hPn1 _ (hPK 0)⟩)
    (fun _ k2 _ ↦ x_ge_of_touchesSupport_neg90 hK hPm12 _ (hPK k2)) vacFalse
    (fun _ k2 _ ↦ hcL (hPK k2)) (fun _ k2 _ ↦ hcR (hPK k2))
    vacFalse vacFalse vacFalse (fun _ k2 _ ↦ hcV (hPK k2)) vacFalse
    (by
      intro row hrow; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl | rfl
      · rw [evalKRow_rowOnlineL hPneg6 hP6_y (hx (-2) hm2) (hy (-2) hm2) (hfl.2.2.2.1 rfl),
          anchorXL_online, mul_zero]
      · rw [evalKRow_rowOnlineR hPneg6 hP6_y (hx 16 h16) (hy 16 h16) (hfl.2.2.2.2.1 rfl),
          anchorXR_online, mul_zero]
      · rw [evalKRow_rowOnlineV (hx 8 h8 (by omega)) (hy 8 h8 (by omega) (by omega))
          (hfl.1 rfl) (hfl.2.2.2.2.2.2.2.2.1 rfl), anchorXV_online, mul_zero])
    (by
      intro entry hentry; simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
      rcases hentry with rfl | rfl | rfl
      · rw [evalKRow_rowFarR hPneg6 hP6_y (hx (-14) hm14) (hy (-14) hm14) (hfl.2.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcR unitDir_shortNormal_T_R hPm14)
      · rw [evalKRow_rowFarL hPneg6 hP6_y (hx 14 h14) (hy 14 h14) (hfl.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcL unitDir_shortNormal_T_L hP14)
      · rw [hguards.2.2.2.2 (hfl.2.2.2.2.2.2.2.2.1 rfl) (hfl.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcV' unitDir_shortNormal_T_V' hPm12))
  have hz22 : ModelFeasible (buildBranchModel (.case22 leftAlt rp)) z := hz
  have hlen22 : modelChainLength (buildBranchModel (.case22 leftAlt rp)) z =
      polyChainLength (pts.map P) := hlen
  have hmem := case22_mem_allCertified leftAlt hrp
  have hgt := dual_lower_bound_certificate (.case22 leftAlt rp)
    (allCertifiedBranchKinds_verified _ hmem) z hz22
  rw [hlen22] at hgt; exact ⟨hmem, ⟨z, hz22⟩, hgt⟩

/-- For every pair of permutations `lp` of `[-16, -14, -10, -8]` and `rp` of `[8, 10, 14, 16]`,
`.case3 lp rp` is feasible and `polyChainLength ((lp ++ [-6, 0, 6] ++ rp).map P) > 1.0048`. -/
theorem branch_cert_case3 {K : Set Plane} (hK : IsCompact K)
    (huncov : ¬ IsCoveredBy wetzelTriangle K) {P : Int → Plane} (hPK : ∀ k2, P k2 ∈ K)
    (hPneg6 : P (-6) = !₂[0, 0]) (hPneg6_touch : TouchesSupport K 0 (P (-6)))
    (hP6_y : (P 6) 1 = 0) (hP6_x : 0 ≤ (P 6) 0) (hP0_touch : TouchesSupport K Real.pi (P 0))
    (hPm16 : TouchesSupport K (deg (-150)) (P (-16))) (hP16 : TouchesSupport K (deg 150) (P 16))
    (hPm14 : TouchesSupport K (deg (-120)) (P (-14))) (hP14 : TouchesSupport K (deg 120) (P 14))
    (hPm8 : TouchesSupport K (deg (-30)) (P (-8))) (hP8 : TouchesSupport K (deg 30) (P 8))
    (hPm10 : TouchesSupport K (deg (-60)) (P (-10))) (hP10 : TouchesSupport K (deg 60) (P 10))
    {lp rp : List Int} (hlp : lp.Perm [-16, -14, -10, -8]) (hrp : rp.Perm [8, 10, 14, 16]) :
    BranchKind.case3 lp rp ∈ allCertifiedBranchKinds ∧
      (∃ z, ModelFeasible (buildBranchModel (.case3 lp rp)) z) ∧
      (10048 : ℝ) / 10000 < polyChainLength ((lp ++ [-6, 0, 6] ++ rp).map P) := by
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  obtain ⟨hcL, _⟩ := subset_canonicalWedgeCone_L hK hPneg6_touch hPn1 hPm16
  obtain ⟨hcR, _⟩ := subset_canonicalWedgeCone_R hK hPneg6_touch hPn1 hP16
  have hcU := subset_canonicalWedgeCone_U hK hP0_touch hPm8
  obtain ⟨hcV, _⟩ := subset_canonicalWedgeCone_V hK hP0_touch hP8
  let pts := lp ++ [-6, 0, 6] ++ rp
  let vars := buildVarList pts true false false true true false false true true false
  let z := coordVec vars P (anchorXL (P (-16))) (anchorXR (P 16)) 0 0
    (anchorXU ((P 0) 1) (P (-8))) (anchorXV ((P 0) 1) (P 8)) 0 0
  have hfl := flag_mem_buildVarList pts true false false true true false false true true false
  have hx := fun k2 (hk : k2 ∈ pts) (hne : k2 ≠ -6) ↦
    px_mem_buildVarList hk hne true false false true true false false true true false
  have hy := fun k2 (hk : k2 ∈ pts) (e1 : k2 ≠ -6) (e2 : k2 ≠ 6) ↦
    py_mem_buildVarList hk e1 e2 true false false true true false false true true false
  have hmL : ∀ k2 : Int, k2 ∈ ([-16, -14, -10, -8] : List Int) → k2 ∈ pts := fun k2 hk ↦
    List.mem_append_left _ (List.mem_append_left _ (hlp.mem_iff.mpr hk))
  have hmR : ∀ k2 : Int, k2 ∈ ([8, 10, 14, 16] : List Int) → k2 ∈ pts := fun k2 hk ↦
    List.mem_append_right _ (hrp.mem_iff.mpr hk)
  obtain ⟨hz, hlen⟩ := assembleModel_feasible pts
    true false false true true false false true true false
    (fun v ↦ [rowOnlineL v (-16), rowOnlineR v 16, rowOnlineU v, rowOnlineV v])
    (fun v ↦ [rowFarR v (-14), rowFarL v 14, rowFarU v, rowFarV v])
    (xL := anchorXL (P (-16))) (xR := anchorXR (P 16)) (yS := 0) (yT := 0)
    (xU := anchorXU ((P 0) 1) (P (-8))) (xV := anchorXV ((P 0) 1) (P 8)) (xW := 0) (yW := 0)
    hPneg6 hP6_y vacFalse vacFalse (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl)
    (fun k2 _ ↦ y_nonneg_of_touchesSupport_zero hK hPneg6_touch hPn1 _ (hPK k2)) (fun _ ↦ hP6_x)
    (fun _ ↦ ⟨fun k2 _ ↦ y_le_of_touchesSupport_pi hK hP0_touch _ (hPK k2),
      y_nonneg_of_touchesSupport_zero hK hPneg6_touch hPn1 _ (hPK 0)⟩)
    vacFalse vacFalse (fun _ k2 _ ↦ hcL (hPK k2)) (fun _ k2 _ ↦ hcR (hPK k2))
    vacFalse vacFalse (fun _ k2 _ ↦ hcU (hPK k2)) (fun _ k2 _ ↦ hcV (hPK k2)) vacFalse
    (by
      intro row hrow; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl | rfl | rfl
      · rw [evalKRow_rowOnlineL hPneg6 hP6_y (hx (-16) (hmL _ (by decide)))
          (hy (-16) (hmL _ (by decide))) (hfl.2.2.2.1 rfl), anchorXL_online, mul_zero]
      · rw [evalKRow_rowOnlineR hPneg6 hP6_y (hx 16 (hmR _ (by decide)))
          (hy 16 (hmR _ (by decide))) (hfl.2.2.2.2.1 rfl), anchorXR_online, mul_zero]
      · rw [evalKRow_rowOnlineU (hx (-8) (hmL _ (by decide)) (by omega))
          (hy (-8) (hmL _ (by decide)) (by omega) (by omega))
          (hfl.1 rfl) (hfl.2.2.2.2.2.2.2.1 rfl), anchorXU_online, mul_zero]
      · rw [evalKRow_rowOnlineV (hx 8 (hmR _ (by decide)) (by omega))
          (hy 8 (hmR _ (by decide)) (by omega) (by omega))
          (hfl.1 rfl) (hfl.2.2.2.2.2.2.2.2.1 rfl), anchorXV_online, mul_zero])
    (by
      intro entry hentry; simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
      rcases hentry with rfl | rfl | rfl | rfl
      · rw [evalKRow_rowFarR hPneg6 hP6_y (hx (-14) (hmL _ (by decide)))
          (hy (-14) (hmL _ (by decide))) (hfl.2.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcR unitDir_shortNormal_T_R hPm14)
      · rw [evalKRow_rowFarL hPneg6 hP6_y (hx 14 (hmR _ (by decide)))
          (hy 14 (hmR _ (by decide))) (hfl.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcL unitDir_shortNormal_T_L hP14)
      · rw [evalKRow_rowFarU (hx 10 (hmR _ (by decide)) (by omega))
          (hy 10 (hmR _ (by decide)) (by omega) (by omega)) (hfl.1 rfl) (hfl.2.2.2.2.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcU unitDir_shortNormal_T_U hP10)
      · rw [evalKRow_rowFarV (hx (-10) (hmL _ (by decide)) (by omega))
          (hy (-10) (hmL _ (by decide)) (by omega) (by omega))
          (hfl.1 rfl) (hfl.2.2.2.2.2.2.2.2.1 rfl)]
        exact nonneg_mul_twelve_sub
          (canonical_escape_on_support_face hK huncov hcV unitDir_shortNormal_T_V hPm10))
  have hz3 : ModelFeasible (buildBranchModel (.case3 lp rp)) z := hz
  have hlen3 : modelChainLength (buildBranchModel (.case3 lp rp)) z =
      polyChainLength (pts.map P) := hlen
  have hmem := case3_mem_allCertified hlp hrp
  have hgt := dual_lower_bound_certificate (.case3 lp rp)
    (allCertifiedBranchKinds_verified _ hmem) z hz3
  rw [hlen3] at hgt; exact ⟨hmem, ⟨z, hz3⟩, hgt⟩

/-! ### 4. Homothety contact invariance and planar Lebesgue area -/

/-- Oriented support contacts are preserved under positive homothety `X ↦ s • X`. -/
theorem touchesSupport_smul_iff {s : ℝ} (hs : 0 < s) {K : Set Plane} (hK : IsCompact K)
    (θ : ℝ) (X : Plane) : TouchesSupport (s • K) θ (s • X) ↔ TouchesSupport K θ X := by
  have hK_smul : IsCompact (s • K) := by
    rw [← Set.image_smul]; exact hK.image (continuous_const_smul s)
  rw [touchesSupport_iff_forall_le hK_smul, touchesSupport_iff_forall_le hK,
    smul_mem_smul_set_iff₀ hs.ne']
  have hproj : ∀ Z : Plane, supportProj (s • Z) θ = s * supportProj Z θ := fun Z ↦ by
    simp only [supportProj_def, PiLp.smul_apply, smul_eq_mul]; ring
  refine and_congr_right fun _ ↦ ⟨fun h Y hY ↦ ?_, fun h Z hZ ↦ ?_⟩
  · have hle := h (s • Y) (Set.smul_mem_smul_set hY)
    rw [hproj, hproj] at hle; exact le_of_mul_le_mul_left hle hs
  · rcases hZ with ⟨Y, hY, rfl⟩
    rw [hproj, hproj]; exact mul_le_mul_of_nonneg_left (h Y hY) hs.le

/-- Exact planar Lebesgue `volume` of `wetzelTriangle`. -/
theorem volume_wetzelTriangle : volume wetzelTriangle = ENNReal.ofReal wetzelArea := by
  let f : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hpre : wetzelTriangle = f ⁻¹' (f '' wetzelTriangle) :=
    (Set.preimage_image_eq wetzelTriangle f.injective).symm
  have hmeas : NullMeasurableSet (f '' wetzelTriangle) volume :=
    (isCompact_wetzelTriangle.image f.continuous).isClosed.measurableSet.nullMeasurableSet
  have hvol_eq : volume wetzelTriangle = volume (f '' wetzelTriangle) := by
    conv_lhs => rw [hpre]
    exact f.measurePreserving.measure_preimage hmeas
  have himg : f '' wetzelTriangle =
      convexHull ℝ ({f wetzelV0, f wetzelV1, f wetzelV2} : Set ℂ) := by
    change f.toLinearMap '' convexHull ℝ ({wetzelV0, wetzelV1, wetzelV2} : Set Plane) = _
    rw [f.toLinearMap.image_convexHull]; simp [Set.image_insert_eq]
  have hf0 : f wetzelV0 = 0 := by
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    change ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0; simp
  have hf1 : f wetzelV1 = (sideC : ℂ) := by
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    change (sideC : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (sideC : ℂ); simp
  have hf2 : f wetzelV2 = (Real.sqrt 3 / 2 * sideB : ℝ) + (1 / 2 * sideB : ℝ) * Complex.I := by
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]; rfl
  rw [hvol_eq, himg, hf0, hf1, hf2, Complex.volume_convexHull_triple_complex]
  congr 1
  have him_val : (star ((sideC : ℂ) - 0) *
      (((Real.sqrt 3 / 2 * sideB : ℝ) + (1 / 2 * sideB : ℝ) * Complex.I) - 0)).im =
      sideC * (1 / 2 * sideB) := by simp
  have hprod_pos : 0 ≤ sideC * (1 / 2 * sideB) :=
    mul_nonneg sideC_pos.le (mul_nonneg (by norm_num) sideB_pos.le)
  rw [him_val, abs_of_nonneg hprod_pos, sideC_eq_two_mul_sideA, wetzelArea_eq]; ring

/-- Real-valued planar Lebesgue area of `wetzelTriangle`. -/
theorem volume_real_wetzelTriangle : volume.real wetzelTriangle = wetzelArea := by
  have harea_nn : 0 ≤ wetzelArea := by
    rw [wetzelArea_eq]; exact mul_nonneg (mul_nonneg (by norm_num) sideA_pos.le) sideB_pos.le
  rw [measureReal_def, volume_wetzelTriangle, ENNReal.toReal_ofReal harea_nn]

/-- Exact planar Lebesgue `volume` of the scaled triangle `scaledCoverFactor • wetzelTriangle`. -/
theorem volume_scaledWetzelTriangle :
    volume (scaledCoverFactor • wetzelTriangle) =
      ENNReal.ofReal (scaledCoverFactor ^ 2 * wetzelArea) := by
  have hhom : scaledCoverFactor • wetzelTriangle =
      AffineMap.homothety (0 : Plane) scaledCoverFactor '' wetzelTriangle := by
    rw [← Set.image_smul]; congr 1; ext p; simp [AffineMap.homothety_apply]
  have hfin : Module.finrank ℝ Plane = 2 := by simp
  rw [hhom, Measure.addHaar_image_homothety, hfin, abs_of_nonneg (sq_nonneg _),
    volume_wetzelTriangle, ← ENNReal.ofReal_mul (sq_nonneg _)]

/-- Real-valued planar Lebesgue area of `scaledCoverFactor • wetzelTriangle`. -/
theorem volume_real_scaledWetzelTriangle :
    volume.real (scaledCoverFactor • wetzelTriangle) = scaledCoverFactor ^ 2 * wetzelArea := by
  have hnn : 0 ≤ scaledCoverFactor ^ 2 * wetzelArea := by
    rw [wetzelArea_eq]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) sideA_pos.le) sideB_pos.le)
  rw [measureReal_def, volume_scaledWetzelTriangle, ENNReal.toReal_ofReal hnn]

/-- The scaled triangle `scaledCoverFactor • wetzelTriangle` has planar Lebesgue area strictly less
than `π / 12`. -/
theorem volume_real_scaledWetzelTriangle_lt_sector :
    volume.real (scaledCoverFactor • wetzelTriangle) < Real.pi / 12 := by
  rw [volume_real_scaledWetzelTriangle]; exact scaledWetzelArea_lt_sectorArea

end Papers.arxiv_2606_14625
