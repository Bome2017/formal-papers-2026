module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.BorelBoundaries
public import Papers.arxiv_2603_04693.PartialTiling3D
public import Papers.arxiv_2603_04693.VirtualSurfaces3D

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Polish

/-!
# Discrete Virtual Maximal Surfaces in Dimension 3

This module defines discrete virtual maximal surfaces (`IsIntVms3`) and maximally extended
discrete virtual maximal surfaces (`IsMaxTopIntVms3`) for rectangular partitions of
$\mathbb{Z}^3$, proves their Borel measurability on the Bernoulli free part
$F(2^{\mathbb{Z}^3})$, and builds the continuous-to-discrete surface dictionary on restricted
integer cubes.

## Main declarations

- `Papers.arxiv_2603_04693.IsIntVms3`, `Papers.arxiv_2603_04693.IsMaxTopIntVms3`:
  discrete virtual maximal surfaces and maximally extended discrete virtual maximal surfaces of a
  rectangular partition of $\mathbb{Z}^3$.
- `Papers.arxiv_2603_04693.measurableSet_isIntVms3`,
  `Papers.arxiv_2603_04693.measurableSet_isMaxTopIntVms3`:
  Borel measurability of discrete virtual maximal surfaces on $F(2^{\mathbb{Z}^3})$.
- `Papers.arxiv_2603_04693.isVirtualMaximalSurface3_of_isIntVms3`,
  `Papers.arxiv_2603_04693.isIntVms3_of_isVirtualMaximalSurface3`:
  dictionary between discrete and continuous virtual maximal surfaces on restricted integer cubes.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 8.2: discrete virtual maximal surfaces, measurability on $F(2^{\mathbb{Z}^3})$, and
    translation between integer rectangular partitions and restricted continuous box partitions.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Filter Set TopologicalSpace
open Combinatorics.Grid (GenIntRect stdBasisVec)
open scoped Topology

local notation "FreeSpace " n:max => Descriptive.addFreePart Bool (Fin n → ℤ)

/-! ### 1. Discrete Virtual Maximal Surfaces and Measurability -/

section DiscreteVms

/-- Discrete virtual maximal surface of a rectangular partition `Q` of $\mathbb{Z}^3$: a 2D
integer rectangle `S` with $d_1 < d_2$ whose four side faces over $z \in (d_1, d_2]$ lie in the
outward directional boundaries $\partial_{\pm e_i} Q$. -/
def IsIntVms3 (Q : Set (GenIntRect 3)) (d₁ d₂ : ℤ) (S : GenIntRect 2) : Prop :=
  d₁ < d₂ ∧
    ∀ z : ℤ, d₁ < z → z ≤ d₂ →
      (∀ y : ℤ, S.lower 1 ≤ y → y ≤ S.upper 1 →
        ![S.lower 0, y, z] ∈ intPartBoundaryDir (-stdBasisVec 3 0) Q ∧
        ![S.upper 0, y, z] ∈ intPartBoundaryDir (stdBasisVec 3 0) Q) ∧
      (∀ x : ℤ, S.lower 0 ≤ x → x ≤ S.upper 0 →
        ![x, S.lower 1, z] ∈ intPartBoundaryDir (-stdBasisVec 3 1) Q ∧
        ![x, S.upper 1, z] ∈ intPartBoundaryDir (stdBasisVec 3 1) Q)

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsIntVms3`. -/
lemma isIntVms3_def (Q : Set (GenIntRect 3)) (d₁ d₂ : ℤ) (S : GenIntRect 2) :
    IsIntVms3 Q d₁ d₂ S =
      (d₁ < d₂ ∧
        ∀ z : ℤ, d₁ < z → z ≤ d₂ →
          (∀ y : ℤ, S.lower 1 ≤ y → y ≤ S.upper 1 →
            ![S.lower 0, y, z] ∈ intPartBoundaryDir (-stdBasisVec 3 0) Q ∧
            ![S.upper 0, y, z] ∈ intPartBoundaryDir (stdBasisVec 3 0) Q) ∧
          (∀ x : ℤ, S.lower 0 ≤ x → x ≤ S.upper 0 →
            ![x, S.lower 1, z] ∈ intPartBoundaryDir (-stdBasisVec 3 1) Q ∧
            ![x, S.upper 1, z] ∈ intPartBoundaryDir (stdBasisVec 3 1) Q)) := by
  rfl

/-- Maximally extended discrete virtual maximal surface: `IsIntVms3 Q d₁ d₂ S` whose upper height
`d₂` cannot be increased to `d₂ + 1` (equivalently, to any `d' > d₂`). -/
def IsMaxTopIntVms3 (Q : Set (GenIntRect 3)) (d₁ d₂ : ℤ) (S : GenIntRect 2) : Prop :=
  IsIntVms3 Q d₁ d₂ S ∧ ¬ IsIntVms3 Q d₁ (d₂ + 1) S

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsMaxTopIntVms3`. -/
lemma isMaxTopIntVms3_def (Q : Set (GenIntRect 3)) (d₁ d₂ : ℤ) (S : GenIntRect 2) :
    IsMaxTopIntVms3 Q d₁ d₂ S = (IsIntVms3 Q d₁ d₂ S ∧ ¬ IsIntVms3 Q d₁ (d₂ + 1) S) := by
  rfl

/-- Signed coordinate unit vector $\pm e_i$ in $\mathbb{Z}^3$ (`+e_i` for `true`, `-e_i` for
`false`). -/
def signedBasis3 (i : Fin 2) (b : Bool) : Fin 3 → ℤ :=
  if b then stdBasisVec 3 i.castSucc else -stdBasisVec 3 i.castSucc

/-- Definitional unfolding of `Papers.arxiv_2603_04693.signedBasis3`. -/
lemma signedBasis3_def (i : Fin 2) (b : Bool) :
    signedBasis3 i b = if b then stdBasisVec 3 i.castSucc else -stdBasisVec 3 i.castSucc := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2603_04693.signedBasis3`. -/
@[simp]
lemma signedBasis3_apply (i : Fin 2) (b : Bool) (k : Fin 3) :
    signedBasis3 i b k =
      if b then stdBasisVec 3 i.castSucc k else -stdBasisVec 3 i.castSucc k := by
  cases b <;> rfl

/-- Every point on a lateral side face of a discrete virtual maximal surface lies in the
corresponding outward directional boundary. -/
lemma isIntVms3_mem_side {Q : Set (GenIntRect 3)} {d₁ d₂ : ℤ} {S : GenIntRect 2}
    (h : IsIntVms3 Q d₁ d₂ S) {z : ℤ} (hz₁ : d₁ < z) (hz₂ : z ≤ d₂)
    (i : Fin 2) (b : Bool) {p : Fin 2 → ℤ} (hp : p ∈ S.toSet)
    (hside : p i = if b then S.upper i else S.lower i) :
    ![p 0, p 1, z] ∈ intPartBoundaryDir (signedBasis3 i b) Q := by
  have hz := h.2 z hz₁ hz₂
  fin_cases i <;> cases b <;>
    simp only [signedBasis3_def, Bool.false_eq_true, ↓reduceIte] at hside ⊢
  · change p 0 = S.lower 0 at hside; rw [hside]; exact (hz.1 (p 1) (hp 1).1 (hp 1).2).1
  · change p 0 = S.upper 0 at hside; rw [hside]; exact (hz.1 (p 1) (hp 1).1 (hp 1).2).2
  · change p 1 = S.lower 1 at hside; rw [hside]; exact (hz.2 (p 0) (hp 0).1 (hp 0).2).1
  · change p 1 = S.upper 1 at hside; rw [hside]; exact (hz.2 (p 0) (hp 0).1 (hp 0).2).2

private lemma measurableSet_orbit_boundaryDir {P : Set (Set (FreeSpace 3))}
    (hP : IsBorelRegulatedPartition 3 P) (u v : Fin 3 → ℤ) :
    MeasurableSet {x : FreeSpace 3 | v ∈ intPartBoundaryDir u (orbitIntPartition 3 x P)} := by
  have hact := (isBorelRegulatedPartition_def 3 P ▸ hP).1
  have heq : {x : FreeSpace 3 | v ∈ intPartBoundaryDir u (orbitIntPartition 3 x P)} =
      Descriptive.freeShift v ⁻¹' partBoundaryDir u P := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage,
      mem_intPartBoundaryDir_orbitIntPartition_iff (isFreeAddAction_addFreePart 3) hact x u v,
      Descriptive.vadd_addFreePart_eq_freeShift]
  rw [heq]
  exact (measurableSet_partBoundaryDir hP u).preimage
    (Descriptive.continuous_freeShift v).measurable

/-- For a Borel regulated partition `P` of $F(2^{\mathbb{Z}^3})$, the set of configurations `x`
for which `S` is a discrete virtual maximal surface from `d₁` to `d₂` is Borel measurable. -/
theorem measurableSet_isIntVms3 {P : Set (Set (FreeSpace 3))}
    (hP : IsBorelRegulatedPartition 3 P) (d₁ d₂ : ℤ) (S : GenIntRect 2) :
    MeasurableSet {x : FreeSpace 3 | IsIntVms3 (orbitIntPartition 3 x P) d₁ d₂ S} := by
  by_cases hlt : d₁ < d₂
  · let B (u v : Fin 3 → ℤ) : Set (FreeSpace 3) :=
      {x : FreeSpace 3 | v ∈ intPartBoundaryDir u (orbitIntPartition 3 x P)}
    have hBm := measurableSet_orbit_boundaryDir hP
    have heq : {x : FreeSpace 3 | IsIntVms3 (orbitIntPartition 3 x P) d₁ d₂ S} =
        ⋂ z ∈ Finset.Ioc d₁ d₂,
          ((⋂ y ∈ Finset.Icc (S.lower 1) (S.upper 1),
              B (-stdBasisVec 3 0) ![S.lower 0, y, z] ∩ B (stdBasisVec 3 0) ![S.upper 0, y, z]) ∩
           (⋂ a ∈ Finset.Icc (S.lower 0) (S.upper 0),
              B (-stdBasisVec 3 1) ![a, S.lower 1, z] ∩ B (stdBasisVec 3 1) ![a, S.upper 1, z])) :=
      by
        ext x
        simp only [B, Set.mem_ofPred_eq, isIntVms3_def, hlt, true_and, Set.mem_iInter,
          Finset.mem_Ioc, Finset.mem_Icc, Set.mem_inter_iff, and_imp]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun _ _ ↦ MeasurableSet.inter ?_ ?_
    · exact Finset.measurableSet_biInter _ fun _ _ ↦ (hBm _ _).inter (hBm _ _)
    · exact Finset.measurableSet_biInter _ fun _ _ ↦ (hBm _ _).inter (hBm _ _)
  · have heq : {x : FreeSpace 3 | IsIntVms3 (orbitIntPartition 3 x P) d₁ d₂ S} = ∅ := by
      ext x; simp [isIntVms3_def, hlt]
    rw [heq]; exact MeasurableSet.empty

/-- For a Borel regulated partition `P` of $F(2^{\mathbb{Z}^3})$, the set of configurations `x`
for which `S` is a maximally extended discrete virtual maximal surface from `d₁` to `d₂` is Borel
measurable. -/
theorem measurableSet_isMaxTopIntVms3 {P : Set (Set (FreeSpace 3))}
    (hP : IsBorelRegulatedPartition 3 P) (d₁ d₂ : ℤ) (S : GenIntRect 2) :
    MeasurableSet {x : FreeSpace 3 | IsMaxTopIntVms3 (orbitIntPartition 3 x P) d₁ d₂ S} := by
  have heq : {x : FreeSpace 3 | IsMaxTopIntVms3 (orbitIntPartition 3 x P) d₁ d₂ S} =
      {x : FreeSpace 3 | IsIntVms3 (orbitIntPartition 3 x P) d₁ d₂ S} ∩
      {x : FreeSpace 3 | IsIntVms3 (orbitIntPartition 3 x P) d₁ (d₂ + 1) S}ᶜ := by ext x; rfl
  rw [heq]
  exact (measurableSet_isIntVms3 hP d₁ d₂ S).inter (measurableSet_isIntVms3 hP d₁ (d₂ + 1) S).compl

private lemma mem_intPartBoundaryDir_freeShift_iff {P : Set (Set (FreeSpace 3))}
    (hP : IsActionRegulatedPartition 3 P) (x : FreeSpace 3) (g u v : Fin 3 → ℤ) :
    v ∈ intPartBoundaryDir u (orbitIntPartition 3 (Descriptive.freeShift g x) P) ↔
      v + g ∈ intPartBoundaryDir u (orbitIntPartition 3 x P) := by
  rw [mem_intPartBoundaryDir_orbitIntPartition_iff (isFreeAddAction_addFreePart 3) hP,
    mem_intPartBoundaryDir_orbitIntPartition_iff (isFreeAddAction_addFreePart 3) hP,
    ← Descriptive.vadd_addFreePart_eq_freeShift, add_vadd]

private lemma vec3_add_z (a b c d : ℤ) :
    (![a, b, c] : Fin 3 → ℤ) + ![0, 0, d] = ![a, b, c + d] := by
  ext i; fin_cases i <;> simp

private lemma isIntVms3_freeShift_z_iff {P : Set (Set (FreeSpace 3))}
    (hP : IsActionRegulatedPartition 3 P) (x : FreeSpace 3) (d₁ d₂ dz : ℤ) (S : GenIntRect 2) :
    IsIntVms3 (orbitIntPartition 3 (Descriptive.freeShift ![0, 0, -dz] x) P) d₁ d₂ S ↔
      IsIntVms3 (orbitIntPartition 3 x P) (d₁ - dz) (d₂ - dz) S := by
  simp only [isIntVms3_def, mem_intPartBoundaryDir_freeShift_iff hP x ![0, 0, -dz], vec3_add_z]
  constructor
  · rintro ⟨hlt, hall⟩
    exact ⟨by omega, fun z hz₁ hz₂ ↦ by
      simpa [add_neg_cancel_right] using hall (z + dz) (by omega) (by omega)⟩
  · rintro ⟨hlt, hall⟩
    exact ⟨by omega, fun z hz₁ hz₂ ↦ by
      simpa [sub_eq_add_neg] using hall (z - dz) (by omega) (by omega)⟩

/-- Vertical shift equivariance for maximally extended discrete virtual maximal surfaces on
$F(2^{\mathbb{Z}^3})$. -/
lemma isMaxTopIntVms3_freeShift_z_iff {P : Set (Set (FreeSpace 3))}
    (hP : IsActionRegulatedPartition 3 P) (x : FreeSpace 3) (d₁ d₂ : ℤ) (S : GenIntRect 2) :
    IsMaxTopIntVms3 (orbitIntPartition 3 (Descriptive.freeShift ![0, 0, -d₂] x) P) d₁ d₂ S ↔
      IsMaxTopIntVms3 (orbitIntPartition 3 x P) (d₁ - d₂) 0 S := by
  rw [isMaxTopIntVms3_def, isMaxTopIntVms3_def, isIntVms3_freeShift_z_iff hP,
    isIntVms3_freeShift_z_iff hP, sub_self, show d₂ + 1 - d₂ = 0 + 1 by ring]

/-- Countability of integer rectangles `GenIntRect n`. -/
lemma countable_genIntRect (n : ℕ) : Countable (GenIntRect n) := by
  refine Function.Injective.countable (f := fun S : GenIntRect n ↦ (S.lower, S.upper)) ?_
  intro S₁ S₂ h; cases S₁; cases S₂; simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩; rfl

end DiscreteVms

/-! ### 2. Integer-Cube Restriction and Continuous-to-Discrete Surface Dictionary -/

section IntegerBoxBridge

private lemma real_le_of_int {a b : ℤ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr h
private lemma real_lt_of_int {a b : ℤ} (h : a < b) : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr h
private lemma int_le_of_real {a b : ℤ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := Int.cast_le.mp h
private lemma int_lt_of_real {a b : ℤ} (h : (a : ℝ) < (b : ℝ)) : a < b := Int.cast_lt.mp h

/-- Lower bound of the $2$-face projection of a 3D box. -/
lemma box_face2_lower (Q : Box (Fin 3)) (i : Fin 2) :
    (Q.face 2).lower i = Q.lower i.castSucc := by fin_cases i <;> rfl

/-- Upper bound of the $2$-face projection of a 3D box. -/
lemma box_face2_upper (Q : Box (Fin 3)) (i : Fin 2) :
    (Q.face 2).upper i = Q.upper i.castSucc := by fin_cases i <;> rfl

private lemma snoc_last (y : Fin 2 → ℝ) (z : ℝ) : (Fin.snoc y z : Fin 3 → ℝ) (Fin.last 2) = z :=
  Fin.snoc_last (α := fun _ ↦ ℝ) z y

private lemma snoc_castSucc (y : Fin 2 → ℝ) (z : ℝ) (i : Fin 2) :
    (Fin.snoc y z : Fin 3 → ℝ) i.castSucc = y i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) z y i

/-- Extensionality of boxes from lower and upper bound functions. -/
lemma box_eq_of_bounds {n : ℕ} {B₁ B₂ : Box (Fin n)}
    (hlo : ∀ i, B₁.lower i = B₂.lower i) (hup : ∀ i, B₁.upper i = B₂.upper i) : B₁ = B₂ := by
  cases B₁; cases B₂; simp only [Box.mk.injEq]; exact ⟨funext hlo, funext hup⟩

private lemma isOpen_boxIoo {n : ℕ} (B : Box (Fin n)) : IsOpen (Box.Ioo B) := by
  rw [← interior_boxIcc B]; exact isOpen_interior

private lemma isConnected_boxIoo {n : ℕ} (B : Box (Fin n)) : IsConnected (Box.Ioo B) := by
  refine ⟨⟨fun i ↦ (B.lower i + B.upper i) / 2, mem_boxIoo_iff.mpr fun i ↦ ?_⟩,
    isPreconnected_univ_pi fun _ ↦ isPreconnected_Ioo⟩
  have := B.lower_lt_upper i; constructor <;> linarith

/-- Integer lattice points of a rectangle lie in the interior of its unit-thickening cube. -/
lemma mem_boxIoo_intRectCube_of_mem_toSet {n : ℕ} {T : GenIntRect n} {v : Fin n → ℤ}
    (hv : v ∈ T.toSet) : (fun i ↦ (v i : ℝ)) ∈ Box.Ioo (intRectCube T) :=
  mem_boxIoo_iff.mpr fun i ↦ by
    simp only [intRectCube_lower, intRectCube_upper]
    constructor <;> linarith [real_le_of_int (hv i).1, real_le_of_int (hv i).2]

/-- Integer lattice points in the closed unit-thickening cube belong to the integer rectangle. -/
lemma mem_toSet_of_mem_boxIcc_intRectCube {n : ℕ} {T : GenIntRect n} {v : Fin n → ℤ}
    (hv : (fun i ↦ (v i : ℝ)) ∈ Box.Icc (intRectCube T)) : v ∈ T.toSet := fun i ↦ by
  have hi := mem_boxIcc_iff.mp hv i; simp only [intRectCube_lower, intRectCube_upper] at hi
  have h1 : T.lower i - 1 < v i := int_lt_of_real (by push_cast; linarith)
  have h2 : v i < T.upper i + 1 := int_lt_of_real (by push_cast; linarith)
  omega

/-- Every minimal regulated integer partition is an integer rectangular partition. -/
lemma isIntRectPartition_of_min {Q : Set (GenIntRect 3)} (hmin : IsMinimalRegulatedInt Q) :
    IsIntRectPartition Q :=
  (isGammaRegulatedInt_def 4 Q ▸ (isMinimalRegulatedInt_def Q ▸ hmin)).1

/-- Directional boundary and directional interior are disjoint for any integer rectangular
partition. -/
lemma intPartBoundaryDir_disjoint_intPartInteriorDir {n : ℕ} {Q : Set (GenIntRect n)}
    (hQ : IsIntRectPartition Q) (v : Fin n → ℤ) :
    Disjoint (intPartBoundaryDir v Q) (intPartInteriorDir v Q) := by
  have hQ' := isIntRectPartition_def Q ▸ hQ
  rw [Set.disjoint_left]
  intro x h1 h2
  rcases mem_intPartBoundaryDir_iff.mp h1 with ⟨A, hAQ, hxA, hvxA⟩
  rcases mem_intPartInteriorDir_iff.mp h2 with ⟨B, hBQ, hxB, hvxB⟩
  have hAB : A = B := by by_contra hne; exact Set.disjoint_left.mp (hQ'.2 hAQ hBQ hne) hxA hxB
  exact hvxA (hAB ▸ hvxB)

private lemma mem_intPartBoundaryDir_neg_iff {n : ℕ} {Q : Set (GenIntRect n)}
    (hQ : IsIntRectPartition Q) (v x : Fin n → ℤ) :
    v + x ∈ intPartBoundaryDir (-v) Q ↔ x ∈ intPartBoundaryDir v Q := by
  have hQ' := isIntRectPartition_def Q ▸ hQ
  simp only [mem_intPartBoundaryDir_iff]
  constructor
  · rintro ⟨A, hAQ, hvxA, hxA⟩
    obtain ⟨B, hBQ, hxB⟩ := hQ'.1 x
    have hBA : B ≠ A := fun h ↦ hxA (by simpa [h] using hxB)
    exact ⟨B, hBQ, hxB, fun hvxB ↦ Set.disjoint_left.mp (hQ'.2 hBQ hAQ hBA) hvxB hvxA⟩
  · rintro ⟨A, hAQ, hxA, hvxA⟩
    obtain ⟨B, hBQ, hvxB⟩ := hQ'.1 (v + x)
    have hBA : B ≠ A := fun h ↦ hvxA (h ▸ hvxB)
    exact ⟨B, hBQ, hvxB, fun hxB ↦
      Set.disjoint_left.mp (hQ'.2 hBQ hAQ hBA) (by simpa using hxB) hxA⟩

/-- Any real point in the overlap of closed and open half-integer thickenings captures a common
integer coordinate. -/
lemma exists_int_mem_Icc_of_real_mem {a b lo hi : ℤ} {t : ℝ}
    (ht : (a : ℝ) - 1 / 2 ≤ t ∧ t ≤ (b : ℝ) + 1 / 2)
    (hA : (lo : ℝ) - 1 / 2 < t ∧ t < (hi : ℝ) + 1 / 2) (hab : a ≤ b) :
    ∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ lo ≤ k ∧ k ≤ hi := by
  by_cases heq : t = (b : ℝ) + 1 / 2
  · rw [heq] at hA
    have hlo : lo < b + 1 := int_lt_of_real (by push_cast; linarith)
    have hhi : b < hi := int_lt_of_real (by linarith)
    exact ⟨b, hab, le_rfl, by omega, by omega⟩
  · have hlt : t < (b : ℝ) + 1 / 2 := lt_of_le_of_ne ht.2 heq
    let k : ℤ := ⌊t + 1 / 2⌋
    have ha : a ≤ k := Int.le_floor.mpr (by linarith)
    have hb : k < b + 1 := int_lt_of_real ((Int.floor_le _).trans_lt (by push_cast; linarith))
    have hlo : lo ≤ k := Int.le_floor.mpr (by linarith)
    have hhi : k < hi + 1 := int_lt_of_real ((Int.floor_le _).trans_lt (by push_cast; linarith))
    exact ⟨k, ha, by omega, hlo, by omega⟩

/-- Restricting the induced real partition of a minimal regulated integer partition to an integer
cube yields a minimal locally regulated partition. -/
lemma exists_restrict_minimal {Q : Set (GenIntRect 3)} (hminQ : IsMinimalRegulatedInt Q)
    (R_Z : GenIntRect 3) :
    ∃ P_R : Finset (Box (Fin 3)),
      (P_R : Set (Box (Fin 3))) = restrictSet (inducedRealPartition Q) (intRectCube R_Z) ∧
      IsMinimalLocallyRegulated (intRectCube R_Z) P_R := by
  have hQ := isIntRectPartition_of_min hminQ
  have hminR : IsMinimalRegulated (inducedRealPartition Q) := by
    rw [isMinimalRegulated_def]
    exact (isGammaRegulatedInt_def 4 Q ▸ (isMinimalRegulatedInt_def Q ▸ hminQ)).2
  obtain ⟨P_R, hset, hpart, hpres⟩ := isLocallyRegulatedPartition_restrictSet
    (isRegulatedPartition_inducedRealPartition hQ) (intRectCube R_Z)
  refine ⟨P_R, hset, isMinimalLocallyRegulated_def _ _ ▸ ⟨hpart, fun x hx ↦ ?_⟩⟩
  rw [(hpres x hx).1, (hpres x hx).2.2]
  exact partitionNum_eq_boundaryRank_add_one_of_isMinimalRegulated hminR x

private lemma exists_box_mem_restrictSet_of_boxIoo {Q : Set (GenIntRect 3)} {R_Z A : GenIntRect 3}
    {P_R : Finset (Box (Fin 3))}
    (hset : (P_R : Set (Box (Fin 3))) = restrictSet (inducedRealPartition Q) (intRectCube R_Z))
    (hAQ : A ∈ Q) {p : Fin 3 → ℝ} (hpA : p ∈ Box.Ioo (intRectCube A))
    (hpR : p ∈ Box.Ioo (intRectCube R_Z)) :
    ∃ B ∈ P_R, p ∈ Box.Ioo B := by
  obtain ⟨B, hBsome, _⟩ := exists_interBox_of_mem_boxIoo (Box.Ioo_subset_Icc _ hpA) hpR
  have hBIcc := interBox_eq_some_iff.mp hBsome
  refine ⟨B, ?_, ?_⟩
  · have : B ∈ (P_R : Set (Box (Fin 3))) :=
      hset.symm ▸ mem_restrictSet_iff.mpr
        ⟨intRectCube A, inducedRealPartition_def Q ▸ ⟨A, hAQ, rfl⟩, hBIcc⟩
    exact this
  · rw [← interior_boxIcc, hBIcc, interior_inter, interior_boxIcc, interior_boxIcc]
    exact ⟨hpA, hpR⟩

private lemma restrictSet_box_eq_intRectCube {Q : Set (GenIntRect 3)} {R_Z : GenIntRect 3}
    {B : Box (Fin 3)} (hB : B ∈ restrictSet (inducedRealPartition Q) (intRectCube R_Z)) :
    ∃ A' : GenIntRect 3, B = intRectCube A' := by
  rcases mem_restrictSet_iff.mp hB with ⟨_, hmem, hIcc⟩
  rcases inducedRealPartition_def Q ▸ hmem with ⟨A, _, rfl⟩
  have hbounds : ∀ i : Fin 3,
      B.lower i = max ((A.lower i : ℝ) - 1 / 2) ((R_Z.lower i : ℝ) - 1 / 2) ∧
      B.upper i = min ((A.upper i : ℝ) + 1 / 2) ((R_Z.upper i : ℝ) + 1 / 2) := by
    have hIcc' : Box.Icc B = Set.Icc
        (fun i ↦ max ((A.lower i : ℝ) - 1 / 2) ((R_Z.lower i : ℝ) - 1 / 2))
        (fun i ↦ min ((A.upper i : ℝ) + 1 / 2) ((R_Z.upper i : ℝ) + 1 / 2)) := by
      rw [hIcc]; ext y
      simp only [Set.mem_inter_iff, mem_boxIcc_iff, intRectCube_lower, intRectCube_upper,
        Set.mem_Icc, Pi.le_def, max_le_iff, le_min_iff]
      exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h.1 i).1, (h.2 i).1⟩, fun i ↦ ⟨(h.1 i).2, (h.2 i).2⟩⟩,
        fun h ↦ ⟨fun i ↦ ⟨(h.1 i).1, (h.2 i).1⟩, fun i ↦ ⟨(h.1 i).2, (h.2 i).2⟩⟩⟩
    have hEq := (Set.Icc_eq_Icc_iff fun i ↦ (B.lower_lt_upper i).le).mp hIcc'
    exact fun i ↦ ⟨congr_fun hEq.1 i, congr_fun hEq.2 i⟩
  have hle : ∀ i : Fin 3, max (A.lower i) (R_Z.lower i) ≤ min (A.upper i) (R_Z.upper i) := fun i ↦
    by
      have hlt := B.lower_lt_upper i
      rw [(hbounds i).1, (hbounds i).2, max_sub_sub_right, min_add_add_right] at hlt
      have : max (A.lower i) (R_Z.lower i) < min (A.upper i) (R_Z.upper i) + 1 :=
        int_lt_of_real (by push_cast; linarith)
      omega
  refine ⟨⟨fun i ↦ max (A.lower i) (R_Z.lower i), fun i ↦ min (A.upper i) (R_Z.upper i), hle⟩,
    box_eq_of_bounds (fun i ↦ ?_) (fun i ↦ ?_)⟩
  · rw [(hbounds i).1, intRectCube_lower, Int.cast_max, max_sub_sub_right]
  · rw [(hbounds i).2, intRectCube_upper, Int.cast_min, min_add_add_right]

private lemma exists_gap_gt_finset (F : Finset ℝ) (a : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ F, a < t → a + ε < t := by
  classical
  let S := F.filter fun t ↦ a < t
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : a < m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    exact ⟨(m - a) / 2, by linarith, fun t ht hlt ↦ by
      have : m ≤ t := Finset.min'_le S t (Finset.mem_filter.mpr ⟨ht, hlt⟩); linarith⟩
  · exact ⟨1, by norm_num, fun t ht hlt ↦ absurd ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩ hS⟩

private lemma exists_Ioo_notMem_finset {a b : ℝ} (hab : a < b) (F : Finset ℝ) :
    ∃ t : ℝ, t ∈ Set.Ioo a b ∧ t ∉ F := by
  obtain ⟨t, ht1, ht2⟩ := ((Set.Ioo_infinite hab).sdiff F.finite_toSet).nonempty
  exact ⟨t, ht1, ht2⟩

private lemma boxIcc_face_subset_of_isMaximalSurface3 {R : Box (Fin 3)}
    {P_R : Finset (Box (Fin 3))} {d : ℝ} {N : Box (Fin 2)}
    (hM : IsMaximalSurface3 R P_R d (Box.Icc N)) {B : Box (Fin 3)}
    (hB : B ∈ levelBelow3 P_R d) (hmeet : (Box.Ioo (B.face 2) ∩ Box.Ioo N).Nonempty) :
    Box.Icc (B.face 2) ⊆ Box.Icc N := by
  obtain ⟨_, y₀, _, hNeq⟩ := (isMaximalSurface3_iff_connectedComponent R P_R d (Box.Icc N)).mp hM
  obtain ⟨y, hyB, hyN⟩ := hmeet
  obtain ⟨w, hwB, hwC⟩ := mem_closure_iff.mp (hNeq ▸ Box.Ioo_subset_Icc N hyN)
    (Box.Ioo (B.face 2)) (isOpen_boxIoo (B.face 2)) hyB
  have hBint : Box.Ioo (B.face 2) ⊆ interior (levelUnion3 P_R d) :=
    interior_maximal (fun z hz ↦ by
      rw [levelUnion3_def]; exact Set.mem_biUnion hB (Box.Ioo_subset_Icc _ hz)) (isOpen_boxIoo _)
  rw [← closure_boxIoo (B.face 2), hNeq]
  exact closure_mono (connectedComponentIn_eq hwC ▸
    (isConnected_boxIoo (B.face 2)).2.subset_connectedComponentIn hwB hBint)

private lemma exists_levelBelow_touching_side {R : Box (Fin 3)} {P_R : Finset (Box (Fin 3))}
    {d : ℝ} {N : Box (Fin 2)} (hM : IsMaximalSurface3 R P_R d (Box.Icc N))
    (i : Fin 2) (b : Bool) :
    ∃ B ∈ levelBelow3 P_R d,
      (if b then (B.face 2).upper i else (B.face 2).lower i) =
        (if b then N.upper i else N.lower i) := by
  classical
  let F := levelBelow3 P_R d
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  let E_i : Finset ℝ := F.image (fun B ↦ (B.face 2).lower i) ∪
    F.image (fun B ↦ (B.face 2).upper i) ∪ {N.lower i, N.upper i}
  let E_j : Finset ℝ := F.image (fun B ↦ (B.face 2).lower j) ∪
    F.image (fun B ↦ (B.face 2).upper j)
  obtain ⟨t, htIoo, htNot⟩ := exists_Ioo_notMem_finset (N.lower_lt_upper j) E_j
  have hstep : ∀ {s : ℝ} (_ : N.lower i < s ∧ s < N.upper i) (_ : s ∉ E_i),
      ∃ B ∈ F, Box.Icc (B.face 2) ⊆ Box.Icc N ∧ (B.face 2).lower i < s ∧ s < (B.face 2).upper i :=
    by
      intro s hsN hsNot
      let y : Fin 2 → ℝ := fun k ↦ if k = i then s else t
      have hyN : y ∈ Box.Ioo N := mem_boxIoo_iff.mpr fun k ↦ by
        by_cases hki : k = i
        · subst hki; simpa [y] using hsN
        · have hkj : k = j := by fin_cases i <;> fin_cases k <;> simp_all [j]
          subst hkj; simpa [y, hij.symm] using htIoo
      have hyU := (isMaximalSurface3_def _ _ _ _ ▸ hM).2.1 (Box.Ioo_subset_Icc N hyN)
      rw [levelUnion3_def] at hyU
      obtain ⟨B, hBF, hyB⟩ := Set.mem_iUnion₂.mp hyU
      have hyBIoo : y ∈ Box.Ioo (B.face 2) := mem_boxIoo_iff.mpr fun k ↦ by
        have hk := mem_boxIcc_iff.mp hyB k
        by_cases hki : k = i
        · subst hki; simp only [y, ↓reduceIte] at hk ⊢
          refine ⟨lt_of_le_of_ne hk.1 fun h ↦ hsNot ?_, lt_of_le_of_ne hk.2 fun h ↦ hsNot ?_⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨B, hBF, h⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨B, hBF, h.symm⟩))
        · have hkj : k = j := by fin_cases i <;> fin_cases k <;> simp_all [j]
          subst hkj; simp only [y, hij.symm, ↓reduceIte] at hk ⊢
          refine ⟨lt_of_le_of_ne hk.1 fun h ↦ htNot ?_, lt_of_le_of_ne hk.2 fun h ↦ htNot ?_⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B, hBF, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B, hBF, h.symm⟩)
      have hi := mem_boxIoo_iff.mp hyBIoo i; simp only [y, ↓reduceIte] at hi
      exact ⟨B, hBF, boxIcc_face_subset_of_isMaximalSurface3 hM hBF ⟨y, hyBIoo, hyN⟩, hi.1, hi.2⟩
  cases b
  · obtain ⟨ε, hε, hgap⟩ := exists_gap_gt_finset E_i (N.lower i)
    have hεlt := hgap (N.upper i) (by simp [E_i]) (N.lower_lt_upper i)
    obtain ⟨s, hsIoo, hsNot⟩ :=
      exists_Ioo_notMem_finset (show N.lower i < N.lower i + ε by linarith) E_i
    obtain ⟨B, hBF, hsub, hlo, _⟩ := hstep ⟨hsIoo.1, hsIoo.2.trans hεlt⟩ hsNot
    have hle := (Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hsub)).1 i
    refine ⟨B, hBF, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine le_antisymm ?_ hle
    by_contra hnot; push Not at hnot
    have hmem : (B.face 2).lower i ∈ E_i := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hBF))
    linarith [hgap _ hmem hnot, hsIoo.2]
  · obtain ⟨ε, hε, hgap⟩ := exists_gap_gt_finset (E_i.image (- ·)) (-N.upper i)
    have hεgt : N.lower i < N.upper i - ε := by
      have := hgap (-N.lower i) (Finset.mem_image_of_mem _ (by simp [E_i]))
        (by linarith [N.lower_lt_upper i])
      linarith
    obtain ⟨s, hsIoo, hsNot⟩ :=
      exists_Ioo_notMem_finset (show N.upper i - ε < N.upper i by linarith) E_i
    obtain ⟨B, hBF, hsub, _, hup⟩ := hstep ⟨hεgt.trans hsIoo.1, hsIoo.2⟩ hsNot
    have hle := (Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hsub)).2 i
    refine ⟨B, hBF, ?_⟩
    simp only [↓reduceIte]
    refine le_antisymm hle ?_
    by_contra hnot; push Not at hnot
    have hmem : (B.face 2).upper i ∈ E_i := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hBF))
    have := hgap (-(B.face 2).upper i) (Finset.mem_image_of_mem _ hmem) (by linarith)
    linarith [hsIoo.1]

/-- Any boxy maximal surface in the restricted partition of an integer partition is the
unit-thickening cube of a 2D integer rectangle. -/
lemma maximalSurface3_eq_intRectCube {Q : Set (GenIntRect 3)} {R_Z : GenIntRect 3}
    {P_R : Finset (Box (Fin 3))}
    (hset : (P_R : Set (Box (Fin 3))) = restrictSet (inducedRealPartition Q) (intRectCube R_Z))
    {d : ℝ} {N : Box (Fin 2)} (hM : IsMaximalSurface3 (intRectCube R_Z) P_R d (Box.Icc N)) :
    ∃ T : GenIntRect 2, N = intRectCube T := by
  have hloZ : ∀ i : Fin 2, ∃ k : ℤ, N.lower i = (k : ℝ) - 1 / 2 := fun i ↦ by
    obtain ⟨B, hBF, hEq⟩ := exists_levelBelow_touching_side hM i false
    simp only [Bool.false_eq_true, ↓reduceIte] at hEq
    have hBm : B ∈ restrictSet (inducedRealPartition Q) (intRectCube R_Z) :=
      hset ▸ Finset.mem_coe.mpr (mem_levelBelow3_iff.mp hBF).1
    obtain ⟨A', rfl⟩ := restrictSet_box_eq_intRectCube hBm
    exact ⟨A'.lower i.castSucc, by rw [← hEq, box_face2_lower, intRectCube_lower]⟩
  have hupZ : ∀ i : Fin 2, ∃ k : ℤ, N.upper i = (k : ℝ) + 1 / 2 := fun i ↦ by
    obtain ⟨B, hBF, hEq⟩ := exists_levelBelow_touching_side hM i true
    simp only [↓reduceIte] at hEq
    have hBm : B ∈ restrictSet (inducedRealPartition Q) (intRectCube R_Z) :=
      hset ▸ Finset.mem_coe.mpr (mem_levelBelow3_iff.mp hBF).1
    obtain ⟨A', rfl⟩ := restrictSet_box_eq_intRectCube hBm
    exact ⟨A'.upper i.castSucc, by rw [← hEq, box_face2_upper, intRectCube_upper]⟩
  choose lo hlo using hloZ; choose up hup using hupZ
  have hle : ∀ i : Fin 2, lo i ≤ up i := fun i ↦ by
    have hlt := N.lower_lt_upper i; rw [hlo i, hup i] at hlt
    have : lo i < up i + 1 := int_lt_of_real (by push_cast; linarith)
    omega
  exact ⟨⟨lo, up, hle⟩, box_eq_of_bounds (fun i ↦ by rw [hlo i, intRectCube_lower])
    (fun i ↦ by rw [hup i, intRectCube_upper])⟩

/-- Any maximal surface lies inside the $2$-face of the ambient box. -/
lemma isMaximalSurface3_subset_face2 {R : Box (Fin 3)} {P_R : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition R P_R) {d : ℝ} {S : Set (Fin 2 → ℝ)}
    (hM : IsMaximalSurface3 R P_R d S) : S ⊆ Box.Icc (R.face 2) := by
  have h1 := (isMaximalSurface3_def _ _ _ _ ▸ hM).2.1
  rw [levelUnion3_def] at h1
  exact h1.trans (Set.iUnion₂_subset fun B hB ↦
    Box.le_iff_Icc.mp (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelow3_iff.mp hB).1) 2))

/-- Lattice points on a maximal surface at half-integer height `d + 1 / 2` belong to the vertical
directional boundaries at heights `d` and `d + 1`. -/
lemma maximalSurface3_mem_boundary_z {Q : Set (GenIntRect 3)}
    (hQ : IsIntRectPartition Q) {R_Z : GenIntRect 3} {P_R : Finset (Box (Fin 3))}
    (hset : (P_R : Set (Box (Fin 3))) = restrictSet (inducedRealPartition Q) (intRectCube R_Z))
    (hpart : IsLocallyRegulatedPartition (intRectCube R_Z) P_R) {d : ℤ}
    (hdlo : R_Z.lower 2 ≤ d) (hdhi : d < R_Z.upper 2) {T : GenIntRect 2}
    (hM : IsMaximalSurface3 (intRectCube R_Z) P_R ((d : ℝ) + 1 / 2) (Box.Icc (intRectCube T)))
    {u v : ℤ} (huv : ![u, v] ∈ T.toSet) :
    ![u, v, d] ∈ intPartBoundaryDir (stdBasisVec 3 2) Q ∧
    ![u, v, d + 1] ∈ intPartBoundaryDir (-stdBasisVec 3 2) Q := by
  have hpos : ![u, v, d] ∈ intPartBoundaryDir (stdBasisVec 3 2) Q := by
    obtain ⟨A, hAQ, hdA⟩ := (isIntRectPartition_def Q ▸ hQ).1 ![u, v, d]
    refine mem_intPartBoundaryDir_iff.mpr ⟨A, hAQ, hdA, fun hd1A ↦ ?_⟩
    have hTb := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr (isMaximalSurface3_subset_face2 hpart hM))
    let y : Fin 2 → ℝ := fun i ↦ ((![u, v] : Fin 2 → ℤ) i : ℝ)
    have hyT : y ∈ Box.Ioo (intRectCube T) := mem_boxIoo_intRectCube_of_mem_toSet huv
    have hyU := (isMaximalSurface3_def _ _ _ _ ▸ hM).2.1 (Box.Ioo_subset_Icc _ hyT)
    rw [levelUnion3_def] at hyU
    obtain ⟨B', hB'b, hyB'⟩ := Set.mem_iUnion₂.mp hyU
    obtain ⟨hB'P, hB'up⟩ := mem_levelBelow3_iff.mp hB'b
    let p : Fin 3 → ℝ := Fin.snoc y ((d : ℝ) + 1 / 2)
    have hpR : p ∈ Box.Ioo (intRectCube R_Z) := mem_boxIoo_iff.mpr fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · dsimp only [p]; rw [snoc_last, intRectCube_lower, intRectCube_upper]
        change (R_Z.lower 2 : ℝ) - 1 / 2 < _ ∧ _ < (R_Z.upper 2 : ℝ) + 1 / 2
        constructor <;> linarith [real_le_of_int hdlo, real_lt_of_int hdhi]
      · dsimp only [p]; rw [snoc_castSucc]
        have hj := mem_boxIoo_iff.mp hyT j
        have hl := hTb.1 j; have hu := hTb.2 j
        rw [box_face2_lower] at hl; rw [box_face2_upper] at hu
        exact ⟨hl.trans_lt hj.1, hj.2.trans_le hu⟩
    have hpA : p ∈ Box.Ioo (intRectCube A) := mem_boxIoo_iff.mpr fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · dsimp only [p]; rw [snoc_last, intRectCube_lower, intRectCube_upper]
        change (A.lower 2 : ℝ) - 1 / 2 < _ ∧ _ < (A.upper 2 : ℝ) + 1 / 2
        have hz2 := (hd1A 2).2
        simp only [Pi.add_apply, Combinatorics.Grid.stdBasisVec_self, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] at hz2
        have h1 : (A.lower 2 : ℝ) ≤ (d : ℝ) := real_le_of_int (by simpa using (hdA 2).1)
        have h2 : (d : ℝ) + 1 ≤ (A.upper 2 : ℝ) := by
          have := real_le_of_int (show d + 1 ≤ A.upper 2 by omega); push_cast at this; exact this
        exact ⟨by linarith, by linarith⟩
      · dsimp only [p]; rw [snoc_castSucc, intRectCube_lower, intRectCube_upper]
        have hj := hdA j.castSucc
        have hEq : (![u, v] : Fin 2 → ℤ) j = (![u, v, d] : Fin 3 → ℤ) j.castSucc := by
          fin_cases j <;> rfl
        rw [← hEq] at hj
        constructor <;> linarith [real_le_of_int hj.1, real_le_of_int hj.2]
    obtain ⟨B, hBP, hpB⟩ := exists_box_mem_restrictSet_of_boxIoo hset hAQ hpA hpR
    have hne : B ≠ B' := fun hEq ↦ by
      subst hEq; have := (mem_boxIoo_iff.mp hpB 2).2
      have hlast : p 2 = (d : ℝ) + 1 / 2 := snoc_last y _; linarith
    have hpB' : p ∈ closure (Box.Ioo B') := by
      rw [closure_boxIoo]; refine mem_boxIcc_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · dsimp only [p]; rw [snoc_last]
        change B'.lower 2 ≤ (d : ℝ) + 1 / 2 ∧ (d : ℝ) + 1 / 2 ≤ B'.upper 2
        rw [← hB'up]; exact ⟨(B'.lower_lt_upper 2).le, le_rfl⟩
      · dsimp only [p]; rw [snoc_castSucc, ← box_face2_lower, ← box_face2_upper]
        exact mem_boxIcc_iff.mp hyB' j
    obtain ⟨w, hwB, hwB'⟩ := mem_closure_iff.mp hpB' (Box.Ioo B) (isOpen_boxIoo B) hpB
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hBP hB'P hne) hwB hwB'
  refine ⟨hpos, ?_⟩
  have hvec : stdBasisVec 3 2 + ![u, v, d] = ![u, v, d + 1] := by
    ext i; fin_cases i <;> simp [Combinatorics.Grid.stdBasisVec_apply, add_comm]
  rw [← hvec]
  exact (mem_intPartBoundaryDir_neg_iff hQ (stdBasisVec 3 2) ![u, v, d]).mpr hpos

/-- A discrete virtual maximal surface inside an integer box induces a continuous virtual maximal
surface at half-integer heights. -/
lemma isVirtualMaximalSurface3_of_isIntVms3 {Q : Set (GenIntRect 3)}
    (hQ : IsIntRectPartition Q) {R_Z : GenIntRect 3} {P_R : Finset (Box (Fin 3))}
    (hset : (P_R : Set (Box (Fin 3))) = restrictSet (inducedRealPartition Q) (intRectCube R_Z))
    (hpart : IsLocallyRegulatedPartition (intRectCube R_Z) P_R)
    {d₁ d₂ : ℤ} {S : GenIntRect 2} (hvm : IsIntVms3 Q d₁ d₂ S)
    (hd₁ : R_Z.lower 2 ≤ d₁ + 1) (hd₂ : d₂ ≤ R_Z.upper 2)
    (hS : ∀ i : Fin 2, R_Z.lower i.castSucc ≤ S.lower i ∧ S.upper i ≤ R_Z.upper i.castSucc) :
    IsVirtualMaximalSurface3 (intRectCube R_Z) P_R ((d₁ : ℝ) + 1 / 2) ((d₂ : ℝ) + 1 / 2)
      (intRectCube S) := by
  have hd₁le : (intRectCube R_Z).lower 2 ≤ (d₁ : ℝ) + 1 / 2 := by
    rw [intRectCube_lower]
    have := real_le_of_int hd₁; push_cast at this; linarith
  have hd₁₂ : (d₁ : ℝ) + 1 / 2 < (d₂ : ℝ) + 1 / 2 := by linarith [real_lt_of_int hvm.1]
  have hd₂le : (d₂ : ℝ) + 1 / 2 ≤ (intRectCube R_Z).upper 2 := by
    rw [intRectCube_upper]; linarith [real_le_of_int hd₂]
  have hSsub : Box.Icc (intRectCube S) ⊆ Box.Icc ((intRectCube R_Z).face 2) :=
    Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun i ↦ by
      rw [box_face2_lower, intRectCube_lower, intRectCube_lower]
      linarith [real_le_of_int (hS i).1],
      fun i ↦ by
      rw [box_face2_upper, intRectCube_upper, intRectCube_upper]
      linarith [real_le_of_int (hS i).2]⟩)
  rw [isVirtualMaximalSurface3_def]
  refine ⟨hd₁le, hd₁₂, hd₂le, hSsub, fun y hy z hz ↦ ?_⟩
  let p : Fin 3 → ℝ := Fin.snoc y z
  have hpR : p ∈ Box.Icc (intRectCube R_Z) := mem_boxIcc_iff.mpr fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only [p]; rw [snoc_last]; exact ⟨hd₁le.trans hz.1, hz.2.trans hd₂le⟩
    · dsimp only [p]; rw [snoc_castSucc, ← box_face2_lower, ← box_face2_upper]
      exact mem_boxIcc_iff.mp (hSsub (frontier_boxIcc _ ▸ hy).1) j
  rw [← hpart.isCover.biUnion_Icc] at hpR
  obtain ⟨B, hBP, hpB⟩ := Set.mem_iUnion₂.mp hpR
  refine Set.mem_biUnion hBP (frontier_boxIcc B ▸ ⟨hpB, fun hpBIoo ↦ ?_⟩)
  have hBm : B ∈ restrictSet (inducedRealPartition Q) (intRectCube R_Z) :=
    hset ▸ Finset.mem_coe.mpr hBP
  rcases mem_restrictSet_iff.mp hBm with ⟨_, hmem, hBIcc⟩
  rcases inducedRealPartition_def Q ▸ hmem with ⟨A, hAQ, rfl⟩
  have hpA : p ∈ Box.Ioo (intRectCube A) := by
    rw [← interior_boxIcc, hBIcc, interior_inter, interior_boxIcc, interior_boxIcc] at hpBIoo
    exact hpBIoo.1
  have hzA := mem_boxIoo_iff.mp hpA (Fin.last 2)
  dsimp only [p] at hzA; rw [snoc_last, intRectCube_lower, intRectCube_upper] at hzA
  obtain ⟨z₀, hz₀_lo, hz₀_hi, hAz_lo, hAz_hi⟩ := exists_int_mem_Icc_of_real_mem
    (a := d₁ + 1) (b := d₂) ⟨by push_cast; linarith [hz.1], hz.2⟩ hzA
    (Int.add_one_le_of_lt hvm.1)
  obtain ⟨hyS, i, hi⟩ := mem_frontier_boxIcc_iff.mp hy
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have hyjS := mem_boxIcc_iff.mp hyS j; simp only [intRectCube_lower, intRectCube_upper] at hyjS
  have hyjA := mem_boxIoo_iff.mp hpA j.castSucc
  dsimp only [p] at hyjA; rw [snoc_castSucc, intRectCube_lower, intRectCube_upper] at hyjA
  obtain ⟨t₀, ht₀_lo, ht₀_hi, hAt_lo, hAt_hi⟩ := exists_int_mem_Icc_of_real_mem hyjS hyjA (S.le j)
  have hyiA := mem_boxIoo_iff.mp hpA i.castSucc
  dsimp only [p] at hyiA; rw [snoc_castSucc, intRectCube_lower, intRectCube_upper] at hyiA
  have hcontra : ∀ (b : Bool),
      y i = (if b then (S.upper i : ℝ) + 1 / 2 else (S.lower i : ℝ) - 1 / 2) → False := by
    intro b hEq
    rw [hEq] at hyiA
    let q : Fin 2 → ℤ := fun k ↦ if k = i then (if b then S.upper i else S.lower i) else t₀
    have hqS : q ∈ S.toSet := fun k ↦ by
      by_cases hki : k = i
      · subst hki; cases b <;> simp [q, S.le]
      · have hkj : k = j := by fin_cases i <;> fin_cases k <;> simp_all [j]
        subst hkj; simp [q, hij.symm, ht₀_lo, ht₀_hi]
    have hbd := isIntVms3_mem_side hvm (by omega) hz₀_hi i b hqS (by simp [q])
    have hi_bounds : A.lower i.castSucc ≤ q i ∧ q i ≤ A.upper i.castSucc ∧
        A.lower i.castSucc ≤ q i + (if b then 1 else -1) ∧
        q i + (if b then 1 else -1) ≤ A.upper i.castSucc := by
      cases b <;> simp only [q, ↓reduceIte, Bool.false_eq_true] at hyiA ⊢
      · have h1 := int_lt_of_real (show (A.lower i.castSucc : ℝ) < (S.lower i : ℝ) by linarith)
        have h2 := int_lt_of_real (show ((S.lower i - 1 : ℤ) : ℝ) < (A.upper i.castSucc : ℝ) by
          push_cast; linarith)
        omega
      · have h1 := int_lt_of_real (show (A.lower i.castSucc : ℝ) < ((S.upper i + 1 : ℤ) : ℝ) by
          push_cast; linarith)
        have h2 := int_lt_of_real (show (S.upper i : ℝ) < (A.upper i.castSucc : ℝ) by linarith)
        omega
    have hmem1 : ![q 0, q 1, z₀] ∈ A.toSet := fun k ↦ by
      refine Fin.lastCases ⟨hAz_lo, hAz_hi⟩ (fun c ↦ ?_) k
      have hEqc : (![q 0, q 1, z₀] : Fin 3 → ℤ) c.castSucc = q c := by fin_cases c <;> rfl
      rw [hEqc]
      by_cases hci : c = i
      · subst hci; exact ⟨hi_bounds.1, hi_bounds.2.1⟩
      · have hcj : c = j := by fin_cases i <;> fin_cases c <;> simp_all [j]
        subst hcj; simp [q, hij.symm, hAt_lo, hAt_hi]
    have hmem2 : signedBasis3 i b + ![q 0, q 1, z₀] ∈ A.toSet := fun k ↦ by
      refine Fin.lastCases ?_ (fun c ↦ ?_) k
      · have hlast : (signedBasis3 i b + ![q 0, q 1, z₀]) (Fin.last 2) = z₀ := by
          fin_cases i <;> cases b <;>
            simp [Pi.add_apply, signedBasis3_def, Combinatorics.Grid.stdBasisVec_apply]
        rw [hlast]; exact ⟨hAz_lo, hAz_hi⟩
      · by_cases hci : c = i
        · subst hci
          have hstep : (signedBasis3 c b + ![q 0, q 1, z₀]) c.castSucc =
              q c + (if b then 1 else -1) := by
            fin_cases c <;> cases b <;> simp [signedBasis3_def, add_comm]
          rw [hstep]; exact ⟨hi_bounds.2.2.1, hi_bounds.2.2.2⟩
        · have hcj : c = j := by fin_cases i <;> fin_cases c <;> simp_all [j]
          subst hcj
          have hother : (signedBasis3 i b + ![q 0, q 1, z₀]) j.castSucc = t₀ := by
            fin_cases i <;> cases b <;>
              simp [Pi.add_apply, signedBasis3_def, Combinatorics.Grid.stdBasisVec_apply, j, q]
          rw [hother]; exact ⟨hAt_lo, hAt_hi⟩
    exact Set.disjoint_left.mp (intPartBoundaryDir_disjoint_intPartInteriorDir hQ _) hbd
      (mem_intPartInteriorDir_iff.mpr ⟨A, hAQ, hmem1, hmem2⟩)
  rcases hi with hEq | hEq
  · rw [intRectCube_lower] at hEq; exact hcontra false (by simpa using hEq)
  · rw [intRectCube_upper] at hEq; exact hcontra true (by simpa using hEq)

private lemma not_mem_biUnion_frontier_of_mem_boxIoo {R : Box (Fin 3)}
    {P_R : Finset (Box (Fin 3))} (hpart : IsLocallyRegulatedPartition R P_R)
    {B : Box (Fin 3)} (hB : B ∈ P_R) {x : Fin 3 → ℝ} (hx : x ∈ Box.Ioo B) :
    x ∉ ⋃ B' ∈ P_R, frontier (Box.Icc B') := by
  intro hmem
  obtain ⟨B', hB', hxB'⟩ := Set.mem_iUnion₂.mp hmem
  rw [frontier_boxIcc] at hxB'
  by_cases hEq : B = B'
  · subst hEq; exact hxB'.2 hx
  · obtain ⟨w, hwB, hwB'⟩ := mem_closure_iff.mp (closure_boxIoo B' ▸ hxB'.1)
      (Box.Ioo B) (isOpen_boxIoo B) hx
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hB hB' hEq) hwB hwB'

/-- A continuous virtual maximal surface on the restricted partition induces a discrete virtual
maximal surface on the enclosed integer heights. -/
lemma isIntVms3_of_isVirtualMaximalSurface3 {Q : Set (GenIntRect 3)}
    (hQ : IsIntRectPartition Q) {R_Z : GenIntRect 3} {P_R : Finset (Box (Fin 3))}
    (hset : (P_R : Set (Box (Fin 3))) = restrictSet (inducedRealPartition Q) (intRectCube R_Z))
    (hpart : IsLocallyRegulatedPartition (intRectCube R_Z) P_R)
    {d₁ d₂ : ℤ} {d' : ℝ} {S : GenIntRect 2}
    (hvm : IsVirtualMaximalSurface3 (intRectCube R_Z) P_R ((d₁ : ℝ) + 1 / 2) d' (intRectCube S))
    (hd₁₂ : d₁ < d₂) (hd' : (d₂ : ℝ) - 1 / 2 < d')
    (hd₁R : R_Z.lower 2 ≤ d₁ + 1) (hd₂R : d₂ ≤ R_Z.upper 2)
    (hS : ∀ i : Fin 2, R_Z.lower i.castSucc < S.lower i ∧ S.upper i < R_Z.upper i.castSucc) :
    IsIntVms3 Q d₁ d₂ S := by
  have hwall := (isVirtualMaximalSurface3_def _ _ _ _ _ ▸ hvm).2.2.2.2
  have hside : ∀ {z : ℤ} (_ : d₁ < z) (_ : z ≤ d₂) (i : Fin 2) (b : Bool) {q : Fin 2 → ℤ}
      (_ : q ∈ S.toSet) (_ : q i = if b then S.upper i else S.lower i),
      ![q 0, q 1, z] ∈ intPartBoundaryDir (signedBasis3 i b) Q := by
    intro z hz₁ hz₂ i b q hq hqi
    obtain ⟨A, hAQ, hmem⟩ := (isIntRectPartition_def Q ▸ hQ).1 ![q 0, q 1, z]
    refine mem_intPartBoundaryDir_iff.mpr ⟨A, hAQ, hmem, fun hmem2 ↦ ?_⟩
    let y : Fin 2 → ℝ := fun k ↦
      if k = i then (if b then (S.upper i : ℝ) + 1 / 2 else (S.lower i : ℝ) - 1 / 2)
      else (q k : ℝ)
    have hyF : y ∈ frontier (Box.Icc (intRectCube S)) := by
      refine mem_frontier_boxIcc_iff.mpr ⟨mem_boxIcc_iff.mpr fun k ↦ ?_, i, ?_⟩
      · simp only [intRectCube_lower, intRectCube_upper]
        by_cases hki : k = i
        · subst hki
          cases b <;> simp only [y, ↓reduceIte, Bool.false_eq_true] <;>
            constructor <;> linarith [real_le_of_int (S.le k)]
        · simp only [y, hki, ↓reduceIte]
          constructor <;> linarith [real_le_of_int (hq k).1, real_le_of_int (hq k).2]
      · cases b
        · exact Or.inl (by simp [y, intRectCube_lower])
        · exact Or.inr (by simp [y, intRectCube_upper])
    have hloz : (d₁ : ℝ) + 1 / 2 ≤ (z : ℝ) - 1 / 2 := by
      have := real_le_of_int (show d₁ + 1 ≤ z by omega); push_cast at this; linarith
    have hhiz : (z : ℝ) - 1 / 2 < min d' ((z : ℝ) + 1 / 2) :=
      lt_min (by linarith [real_le_of_int hz₂]) (by linarith)
    let zr : ℝ := (((z : ℝ) - 1 / 2) + min d' ((z : ℝ) + 1 / 2)) / 2
    have hzr1 : (z : ℝ) - 1 / 2 < zr := by dsimp [zr]; linarith
    have hzr2 : zr < min d' ((z : ℝ) + 1 / 2) := by dsimp [zr]; linarith
    have hzr_up : zr < (z : ℝ) + 1 / 2 := hzr2.trans_le (min_le_right _ _)
    let p : Fin 3 → ℝ := Fin.snoc y zr
    have hpR : p ∈ Box.Ioo (intRectCube R_Z) := mem_boxIoo_iff.mpr fun k ↦ by
      refine Fin.lastCases ?_ (fun c ↦ ?_) k
      · dsimp only [p]; rw [snoc_last, intRectCube_lower, intRectCube_upper]
        change (R_Z.lower 2 : ℝ) - 1 / 2 < _ ∧ _ < (R_Z.upper 2 : ℝ) + 1 / 2
        constructor <;>
          linarith [real_le_of_int (show R_Z.lower 2 ≤ z by omega),
            real_le_of_int (show z ≤ R_Z.upper 2 by omega)]
      · dsimp only [p]; rw [snoc_castSucc, intRectCube_lower, intRectCube_upper]
        by_cases hci : c = i
        · subst hci
          cases b <;> simp only [y, ↓reduceIte, Bool.false_eq_true] <;> constructor <;>
            linarith [real_lt_of_int (hS c).1, real_le_of_int (S.le c), real_lt_of_int (hS c).2]
        · simp only [y, hci, ↓reduceIte]; constructor <;>
            linarith [real_lt_of_int (lt_of_lt_of_le (hS c).1 (hq c).1),
              real_lt_of_int (lt_of_le_of_lt (hq c).2 (hS c).2)]
    have hpA : p ∈ Box.Ioo (intRectCube A) := mem_boxIoo_iff.mpr fun k ↦ by
      refine Fin.lastCases ?_ (fun c ↦ ?_) k
      · dsimp only [p]; rw [snoc_last, intRectCube_lower, intRectCube_upper]
        change (A.lower 2 : ℝ) - 1 / 2 < zr ∧ zr < (A.upper 2 : ℝ) + 1 / 2
        have hloA : (A.lower 2 : ℝ) ≤ (z : ℝ) := real_le_of_int (by simpa using (hmem 2).1)
        have hhiA : (z : ℝ) ≤ (A.upper 2 : ℝ) := real_le_of_int (by simpa using (hmem 2).2)
        exact ⟨by linarith [hzr1, hloA], by linarith [hzr_up, hhiA]⟩
      · dsimp only [p]; rw [snoc_castSucc, intRectCube_lower, intRectCube_upper]
        have hmc := hmem c.castSucc
        have hEqc : (![q 0, q 1, z] : Fin 3 → ℤ) c.castSucc = q c := by fin_cases c <;> rfl
        rw [hEqc] at hmc
        by_cases hci : c = i
        · subst hci
          have hmc2 := hmem2 c.castSucc
          have hEq2 : (signedBasis3 c b + ![q 0, q 1, z]) c.castSucc =
              q c + (if b then 1 else -1) := by
            fin_cases c <;> cases b <;> simp [signedBasis3_def, add_comm]
          rw [hEq2, hqi] at hmc2; rw [hqi] at hmc
          cases b <;> simp only [y, ↓reduceIte, Bool.false_eq_true] at hmc hmc2 ⊢
          · have h1 := real_le_of_int (show A.lower c.castSucc ≤ S.lower c - 1 by omega)
            push_cast at h1; constructor <;> linarith [real_le_of_int hmc.2]
          · have h2 := real_le_of_int (show S.upper c + 1 ≤ A.upper c.castSucc by omega)
            push_cast at h2; constructor <;> linarith [real_le_of_int hmc.1]
        · simp only [y, hci, ↓reduceIte]
          constructor <;> linarith [real_le_of_int hmc.1, real_le_of_int hmc.2]
    obtain ⟨B, hBP, hpB⟩ := exists_box_mem_restrictSet_of_boxIoo hset hAQ hpA hpR
    exact not_mem_biUnion_frontier_of_mem_boxIoo hpart hBP hpB
      (hwall y hyF zr ⟨hloz.trans hzr1.le, (hzr2.trans_le (min_le_left _ _)).le⟩)
  refine ⟨hd₁₂, fun z hz₁ hz₂ ↦ ⟨fun y hy₁ hy₂ ↦ ⟨?_, ?_⟩, fun x hx₁ hx₂ ↦ ⟨?_, ?_⟩⟩⟩
  · exact hside hz₁ hz₂ 0 false (q := ![S.lower 0, y])
      (fun k ↦ by fin_cases k <;> simp [S.le, hy₁, hy₂]) rfl
  · exact hside hz₁ hz₂ 0 true (q := ![S.upper 0, y])
      (fun k ↦ by fin_cases k <;> simp [S.le, hy₁, hy₂]) rfl
  · exact hside hz₁ hz₂ 1 false (q := ![x, S.lower 1])
      (fun k ↦ by fin_cases k <;> simp [S.le, hx₁, hx₂]) rfl
  · exact hside hz₁ hz₂ 1 true (q := ![x, S.upper 1])
      (fun k ↦ by fin_cases k <;> simp [S.le, hx₁, hx₂]) rfl

end IntegerBoxBridge

end Papers.arxiv_2603_04693
