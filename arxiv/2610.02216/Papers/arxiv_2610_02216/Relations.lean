module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enkai Zhang, "Exact diameter compression
   for four-point sumset cardinalities", arXiv:2610.02216, https://arxiv.org/abs/2610.02216.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02216.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
/-!
# Relation Lattice, Representation Fibers, and Rank Bounds

Formalizes the homogeneous relation lattice `relLattice`, coordinate positive/negative parts
`posPart`/`negPart`, relation degree `relDeg`, active relations `IsActiveRel`/`activeRelFinset`,
unsigned directions `unsignedDir`/`unsignedActiveDirs`, active rank `activeRank`, representation
simplex `repSimplex`, fibers `repFiber`, padding bijection, chain-head defect bound, product
diameter bound `product_diameter_bound`, translation height `transHeight`, few-direction fiber
structure `fibers_with_few_active_directions`, triangle height duality `triangle_height_sum`,
triple fiber counts `card_tripleFibers_translate_eq`, and rank `≤ 1` cardinality formulas
`rank_le_one_card` under standard Lean axioms.

## Source correspondence

* `relations.tex`: `\label{sec:coverage}`, `\label{lem:rankone}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216
/-! ### Relation Lattice, Positive/Negative Parts, and Degree -/
section RelationLattice
/-- Homogeneous relation lattice `L_v = {z : Fin 4 → ℤ | ∑ i, z i = 0 ∧ ∑ i, z i * v i = 0}`. -/
def relLattice (v : Fin 4 → ℤ) : Submodule ℤ (Fin 4 → ℤ) where
  carrier := {z : Fin 4 → ℤ | ∑ i, z i = 0 ∧ ∑ i, z i * v i = 0}
  add_mem' {a b} ha hb := ⟨by simp [Finset.sum_add_distrib, ha.1, hb.1],
    by simp [add_mul, Finset.sum_add_distrib, ha.2, hb.2]⟩
  zero_mem' := by simp
  smul_mem' c {x} hx :=
    ⟨by simp [← Finset.mul_sum, hx.1], by simp [mul_assoc, ← Finset.mul_sum, hx.2]⟩
/-- Definitional unfolding of `relLattice`. -/
theorem relLattice_def (v : Fin 4 → ℤ) :
    (relLattice v : Set (Fin 4 → ℤ)) = {z | ∑ i, z i = 0 ∧ ∑ i, z i * v i = 0} := rfl

/-- Membership characterization for `relLattice`. -/
@[simp, grind =]
theorem mem_relLattice_iff {v z : Fin 4 → ℤ} :
    z ∈ relLattice v ↔ ∑ i, z i = 0 ∧ ∑ i, z i * v i = 0 := Iff.rfl
private lemma mem_relLattice_fourVec_iff {a b D : ℕ} {z : Fin 4 → ℤ} :
    z ∈ relLattice (fourVec a b D) ↔
      z 0 + z 1 + z 2 + z 3 = 0 ∧ z 1 * a + z 2 * b + z 3 * D = 0 := by
  rw [mem_relLattice_iff, Fin.sum_univ_four, Fin.sum_univ_four,
    fourVec_zero, fourVec_one, fourVec_two, fourVec_three]; ring_nf

/-- Positive part `z_i^+ = max(z_i, 0)` of an integer relation vector `z`. -/
def posPart (z : Fin 4 → ℤ) (i : Fin 4) : ℕ := (z i).toNat
/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (z : Fin 4 → ℤ) (i : Fin 4) : posPart z i = (z i).toNat := rfl

/-- Negative part `z_i^- = max(-z_i, 0)` of an integer relation vector `z`. -/
def negPart (z : Fin 4 → ℤ) (i : Fin 4) : ℕ := (-z i).toNat
/-- Definitional unfolding of `negPart`. -/
theorem negPart_def (z : Fin 4 → ℤ) (i : Fin 4) : negPart z i = (-z i).toNat := rfl

/-- Relation degree `\rho(z) = ∑ i, posPart z i`. -/
def relDeg (z : Fin 4 → ℤ) : ℕ := ∑ i, posPart z i
/-- Definitional unfolding of `relDeg`. -/
theorem relDeg_def (z : Fin 4 → ℤ) : relDeg z = ∑ i, posPart z i := rfl

/-- Decomposition `z_i = z_i^+ - z_i^-` in `ℤ`. -/
theorem posPart_sub_negPart (z : Fin 4 → ℤ) (i : Fin 4) :
    (posPart z i : ℤ) - (negPart z i : ℤ) = z i := by rw [posPart_def, negPart_def]; omega

/-- Coordinatewise identity `z_i^+ + z_i^- = |z_i|` in `ℕ`. -/
theorem posPart_add_negPart (z : Fin 4 → ℤ) (i : Fin 4) :
    posPart z i + negPart z i = (z i).natAbs := by rw [posPart_def, negPart_def]; omega

/-- For any zero-sum vector `z`, the negative mass equals the relation degree. -/
theorem sum_negPart_eq_relDeg {z : Fin 4 → ℤ} (hz : ∑ i, z i = 0) :
    ∑ i, negPart z i = relDeg z := by rw [relDeg_def]; exact_mod_cast (sub_eq_zero.mp (by
    rw [← Finset.sum_sub_distrib]; simpa only [posPart_sub_negPart] using hz :
    (∑ i, (posPart z i : ℤ)) - ∑ i, (negPart z i : ℤ) = 0)).symm

/-- For any zero-sum vector `z`, `2 * relDeg z = ∑ i, (z i).natAbs`. -/
theorem two_mul_relDeg_eq_sum_natAbs {z : Fin 4 → ℤ} (hz : ∑ i, z i = 0) :
    2 * relDeg z = ∑ i, (z i).natAbs := by
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ posPart_add_negPart z i
  rw [Finset.sum_add_distrib, ← relDeg_def, sum_negPart_eq_relDeg hz] at hsum; omega

/-- Negation preserves `relDeg` on zero-sum vectors. -/
theorem relDeg_neg {z : Fin 4 → ℤ} (hz : ∑ i, z i = 0) : relDeg (-z) = relDeg z :=
  (relDeg_def (-z)).trans (sum_negPart_eq_relDeg hz)

/-- Subadditivity of `relDeg` under addition. -/
theorem relDeg_add_le (u w : Fin 4 → ℤ) : relDeg (u + w) ≤ relDeg u + relDeg w := by
  rw [relDeg_def, relDeg_def, relDeg_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by simp only [posPart_def, Pi.add_apply]; omega

/-- Subadditivity of `relDeg` under subtraction when the second vector has zero sum. -/
theorem relDeg_sub_le {u w : Fin 4 → ℤ} (hw : ∑ i, w i = 0) :
    relDeg (u - w) ≤ relDeg u + relDeg w := by
  rw [sub_eq_add_neg, ← relDeg_neg hw]; exact relDeg_add_le u (-w)
private lemma toNat_mul_nonneg {a b : ℤ} (ha : 0 ≤ a) : (a * b).toNat = a.natAbs * b.toNat := by
  rcases le_or_gt 0 b with hb | hb
  · exact_mod_cast (by rw [Int.toNat_of_nonneg (mul_nonneg ha hb), Int.natCast_natAbs,
      abs_of_nonneg ha,
      Int.toNat_of_nonneg hb] : ((a * b).toNat : ℤ) = (a.natAbs : ℤ) * (b.toNat : ℤ))
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (le_of_lt hb)),
      Int.toNat_of_nonpos (le_of_lt hb), mul_zero]

/-- Homogeneity `relDeg (k • z) = k.natAbs * relDeg z` on zero-sum vectors. -/
theorem relDeg_smul (k : ℤ) {z : Fin 4 → ℤ} (hz : ∑ i, z i = 0) :
    relDeg (k • z) = k.natAbs * relDeg z := by
  by_cases hk : 0 ≤ k
  · simp only [relDeg_def, posPart_def, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ toNat_mul_nonneg hk, ← Finset.mul_sum]
  · rw [relDeg_def, ← sum_negPart_eq_relDeg hz]
    simp only [posPart_def, negPart_def, Pi.smul_apply, smul_eq_mul]
    have hmul : ∀ i : Fin 4, (k * z i).toNat = k.natAbs * ((-z) i).toNat := fun i ↦ by
      rw [Pi.neg_apply, show k * z i = (-k) * (-z i) by ring, ← Int.natAbs_neg k]
      exact toNat_mul_nonneg (by omega)
    simp only [Pi.neg_apply] at hmul; rw [Finset.sum_congr rfl fun i _ ↦ hmul i, ← Finset.mul_sum]

/-- Every nonzero relation in `relLattice v` has strictly positive degree. -/
theorem relDeg_pos_of_ne_zero {v z : Fin 4 → ℤ} (hzL : z ∈ relLattice v) (hz0 : z ≠ 0) :
    0 < relDeg z := by
  by_contra hle; have hzero : relDeg z = 0 := by omega
  have hsum := two_mul_relDeg_eq_sum_natAbs (mem_relLattice_iff.mp hzL).1
  rw [hzero, mul_zero, eq_comm, Finset.sum_eq_zero_iff] at hsum
  exact hz0 (funext fun i ↦ Int.natAbs_eq_zero.mp (hsum i (Finset.mem_univ i)))
private lemma abs_sum_subset_le_relDeg_of_sum_eq_zero {z : Fin 4 → ℤ} (hz : ∑ i, z i = 0)
    (I : Finset (Fin 4)) : |∑ i ∈ I, z i| ≤ (relDeg z : ℤ) := by
  have hup : ∑ i ∈ I, z i ≤ (relDeg z : ℤ) :=
    (Finset.sum_le_sum fun i _ ↦ (by rw [posPart_def]; omega : z i ≤ (posPart z i : ℤ))).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans_eq
        (by rw [relDeg_def, Nat.cast_sum]))
  have hdn : ∑ i ∈ I, (-z i) ≤ (relDeg z : ℤ) :=
    (Finset.sum_le_sum fun i _ ↦ (by rw [negPart_def]; omega : -z i ≤ (negPart z i : ℤ))).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans_eq
        (by rw [← sum_negPart_eq_relDeg hz, Nat.cast_sum]))
  rw [Finset.sum_neg_distrib] at hdn; exact abs_le.mpr ⟨by omega, hup⟩

/-- Subset-mass bound: for `z ∈ relLattice v` and `I ⊆ Fin 4`, `|∑ i ∈ I, z i| ≤ relDeg z`. -/
theorem abs_sum_subset_le_relDeg {v z : Fin 4 → ℤ} (hz : z ∈ relLattice v) (I : Finset (Fin 4)) :
    |∑ i ∈ I, z i| ≤ (relDeg z : ℤ) :=
  abs_sum_subset_le_relDeg_of_sum_eq_zero (mem_relLattice_iff.mp hz).1 I
end RelationLattice
/-! ### Active Relations, Unsigned Directions, and Active Rank -/
section ActiveDirections
/-- A relation `z` is active at degree `h` for `v` if `z ∈ relLattice v`, `z ≠ 0`, and
`relDeg z ≤ h`. -/
def IsActiveRel (h : ℕ) (v z : Fin 4 → ℤ) : Prop := z ∈ relLattice v ∧ z ≠ 0 ∧ relDeg z ≤ h
/-- Definitional unfolding of `IsActiveRel`. -/
theorem isActiveRel_def (h : ℕ) (v z : Fin 4 → ℤ) :
    IsActiveRel h v z = (z ∈ relLattice v ∧ z ≠ 0 ∧ relDeg z ≤ h) := rfl

/-- Logical characterization of `IsActiveRel`. -/
@[simp, grind =]
theorem isActiveRel_iff {h : ℕ} {v z : Fin 4 → ℤ} :
    IsActiveRel h v z ↔ z ∈ relLattice v ∧ z ≠ 0 ∧ relDeg z ≤ h := Iff.rfl

/-- Finite set of active relations of degree at most `h` for `v`. -/
def activeRelFinset (h : ℕ) (v : Fin 4 → ℤ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(h : ℤ)) (h : ℤ)).filter
    (fun z ↦ (∑ i, z i = 0 ∧ ∑ i, z i * v i = 0) ∧ z ≠ 0 ∧ relDeg z ≤ h)
/-- Definitional unfolding of `activeRelFinset`. -/
theorem activeRelFinset_def (h : ℕ) (v : Fin 4 → ℤ) :
    activeRelFinset h v = (Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(h : ℤ)) (h : ℤ)).filter
      (fun z ↦ (∑ i, z i = 0 ∧ ∑ i, z i * v i = 0) ∧ z ≠ 0 ∧ relDeg z ≤ h) := rfl

/-- Membership characterization for `activeRelFinset`. -/
@[simp, grind =]
theorem mem_activeRelFinset {h : ℕ} {v z : Fin 4 → ℤ} :
    z ∈ activeRelFinset h v ↔ IsActiveRel h v z := by
  rw [activeRelFinset_def, Finset.mem_filter, isActiveRel_iff, mem_relLattice_iff]
  refine ⟨fun hz ↦ hz.2, fun ⟨hzL, hz0, hdeg⟩ ↦
    ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (abs_le.mp ((by
      simpa using abs_sum_subset_le_relDeg (mem_relLattice_iff.mpr hzL) {i} :
      |z i| ≤ (relDeg z : ℤ)).trans (Int.ofNat_le.mpr hdeg))), hzL, hz0, hdeg⟩⟩
private lemma neg_mem_activeRelFinset {h : ℕ} {v z : Fin 4 → ℤ} (hz : z ∈ activeRelFinset h v) :
    -z ∈ activeRelFinset h v :=
  have ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
  mem_activeRelFinset.mpr ⟨(relLattice v).neg_mem hzL, neg_ne_zero.mpr hz0,
    (relDeg_neg (mem_relLattice_iff.mp hzL).1).symm ▸ hdeg⟩

/-- Unsigned direction `{z, -z}` associated with a relation vector `z`. -/
def unsignedDir (z : Fin 4 → ℤ) : Finset (Fin 4 → ℤ) := {z, -z}
/-- Definitional unfolding of `unsignedDir`. -/
theorem unsignedDir_def (z : Fin 4 → ℤ) : unsignedDir z = {z, -z} := rfl
private lemma unsignedDir_eq_iff {u w : Fin 4 → ℤ} :
    unsignedDir u = unsignedDir w ↔ u = w ∨ u = -w := by
  rw [unsignedDir_def, unsignedDir_def]
  refine ⟨fun heq ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using
    (heq ▸ Finset.mem_insert_self u {-u} : u ∈ ({w, -w} : Finset (Fin 4 → ℤ))),
    fun h ↦ h.elim (fun h1 ↦ h1 ▸ rfl) (fun h2 ↦ by rw [h2, neg_neg, Finset.pair_comm])⟩

/-- Finite set of unsigned active directions of degree at most `h` for `v`. -/
def unsignedActiveDirs (h : ℕ) (v : Fin 4 → ℤ) : Finset (Finset (Fin 4 → ℤ)) :=
  (activeRelFinset h v).image unsignedDir
/-- Definitional unfolding of `unsignedActiveDirs`. -/
theorem unsignedActiveDirs_def (h : ℕ) (v : Fin 4 → ℤ) :
    unsignedActiveDirs h v = (activeRelFinset h v).image unsignedDir := rfl

/-- Membership characterization for `unsignedActiveDirs`. -/
@[simp, grind =]
theorem mem_unsignedActiveDirs {h : ℕ} {v : Fin 4 → ℤ} {d : Finset (Fin 4 → ℤ)} :
    d ∈ unsignedActiveDirs h v ↔ ∃ z ∈ activeRelFinset h v, unsignedDir z = d := Finset.mem_image

/-- Every unsigned active direction corresponds to two opposite active relations, so
`(activeRelFinset h v).card = 2 * (unsignedActiveDirs h v).card`. -/
theorem card_activeRelFinset_eq_two_mul (h : ℕ) (v : Fin 4 → ℤ) :
    (activeRelFinset h v).card = 2 * (unsignedActiveDirs h v).card := by
  rw [unsignedActiveDirs_def, Finset.card_eq_sum_card_fiberwise (f := unsignedDir)
    (t := (activeRelFinset h v).image unsignedDir) fun z hz ↦ Finset.mem_image_of_mem _ hz]
  have hfiber : ∀ d ∈ (activeRelFinset h v).image unsignedDir,
      ((activeRelFinset h v).filter (fun z ↦ unsignedDir z = d)).card = 2 := by
    intro d hd; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
    have hzne : z ≠ -z := fun heq ↦ (mem_activeRelFinset.mp hz).2.1 (funext fun i ↦ by
      rw [Pi.zero_apply]; have hi : z i = -z i := congrFun heq i; omega)
    have hset : (activeRelFinset h v).filter (fun w ↦ unsignedDir w = unsignedDir z) = {z, -z} := by
      ext w; rw [Finset.mem_filter, unsignedDir_eq_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hw ↦ hw.2, fun hw ↦ hw.elim (fun h1 ↦ by subst h1; exact ⟨hz, Or.inl rfl⟩)
        (fun h2 ↦ by subst h2; exact ⟨neg_mem_activeRelFinset hz, Or.inr rfl⟩)⟩
    rw [hset, Finset.card_pair hzne]
  rw [Finset.sum_congr rfl fun d hd ↦ hfiber d hd, Finset.sum_const, smul_eq_mul, mul_comm]
private lemma castReal_eq_zero_iff (z : Fin 4 → ℤ) : (fun i : Fin 4 ↦ (z i : ℝ)) = 0 ↔ z = 0 :=
    by simp [funext_iff]

/-- Real subspace of `Fin 4 → ℝ` spanned by all active relations of degree at most `h`. -/
def activeRealSubspace (h : ℕ) (v : Fin 4 → ℤ) : Submodule ℝ (Fin 4 → ℝ) :=
  Submodule.span ℝ {x : Fin 4 → ℝ | ∃ z ∈ activeRelFinset h v, (fun i ↦ (z i : ℝ)) = x}
/-- Definitional unfolding of `activeRealSubspace`. -/
theorem activeRealSubspace_def (h : ℕ) (v : Fin 4 → ℤ) : activeRealSubspace h v =
    Submodule.span ℝ {x : Fin 4 → ℝ | ∃ z ∈ activeRelFinset h v, (fun i ↦ (z i : ℝ)) = x} := rfl

/-- Active rank: real dimension of `activeRealSubspace h v`. -/
noncomputable def activeRank (h : ℕ) (v : Fin 4 → ℤ) : ℕ :=
  Module.finrank ℝ (activeRealSubspace h v)
/-- Definitional unfolding of `activeRank`. -/
theorem activeRank_def (h : ℕ) (v : Fin 4 → ℤ) :
    activeRank h v = Module.finrank ℝ (activeRealSubspace h v) := rfl

/-- Whenever `v` has at least two distinct entries, `activeRank h v ≤ 2`. -/
theorem activeRank_le_two {h : ℕ} {v : Fin 4 → ℤ} (hv : ∃ i j : Fin 4, v i ≠ v j) :
    activeRank h v ≤ 2 := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![∑ i, x i, ∑ i, x i * (v i : ℝ)]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp [Finset.mul_sum, mul_assoc] }
  have hsub : activeRealSubspace h v ≤ LinearMap.ker L :=
    activeRealSubspace_def h v ▸ Submodule.span_le.mpr fun x ⟨z, hz, hzx⟩ ↦ by
      subst hzx; obtain ⟨h0, hv0⟩ := mem_relLattice_iff.mp (mem_activeRelFinset.mp hz).1
      rw [SetLike.mem_coe, LinearMap.mem_ker]; ext k; fin_cases k
      · change ∑ i : Fin 4, (z i : ℝ) = 0; exact_mod_cast h0
      · change ∑ i : Fin 4, (z i : ℝ) * (v i : ℝ) = 0; exact_mod_cast hv0
  obtain ⟨i, j, hij⟩ := hv; have hrange : LinearMap.range L = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    have hLsingle : ∀ idx : Fin 4, L (Pi.single idx (1 : ℝ)) = ![1, (v idx : ℝ)] := fun idx ↦ by
      ext k; fin_cases k
      · simp [L]
      · change ∑ m : Fin 4, (Pi.single idx 1 : Fin 4 → ℝ) m * (v m : ℝ) = (v idx : ℝ)
        rw [Finset.sum_eq_single idx (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm]) (by simp),
          Pi.single_eq_same, one_mul]
    let d : ℝ := (v j : ℝ) - (v i : ℝ)
    have hd : d ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hij.symm)
    let c₂ : ℝ := (y 1 - y 0 * (v i : ℝ)) / d; let c₁ : ℝ := y 0 - c₂
    refine ⟨c₁ • Pi.single i (1 : ℝ) + c₂ • Pi.single j (1 : ℝ), ?_⟩
    rw [map_add, map_smul, map_smul, hLsingle i, hLsingle j]; ext k; fin_cases k
    · change c₁ * 1 + c₂ * 1 = y 0; simp [c₁]
    · change c₁ * (v i : ℝ) + c₂ * (v j : ℝ) = y 1
      have hmul : c₂ * d = y 1 - y 0 * (v i : ℝ) := div_mul_cancel₀ _ hd
      calc _ = y 0 * (v i : ℝ) + c₂ * d := by simp [d]; ring
        _ = y 1 := by rw [hmul]; ring
  have hnull := (LinearMap.ker L).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq L.quotKerEquivRange, hrange, finrank_top,
    Module.finrank_fin_fun, Module.finrank_fin_fun] at hnull
  have hker : Module.finrank ℝ (LinearMap.ker L) = 2 := by omega
  rw [activeRank_def, ← hker]; exact Submodule.finrank_mono hsub

/-- For `0 < a < b < D`, `activeRank h (fourVec a b D) ≤ 2`. -/
theorem activeRank_fourVec_le_two {a b D : ℕ} (hab : a < b) (h : ℕ) :
    activeRank h (fourVec a b D) ≤ 2 :=
  activeRank_le_two ⟨1, 2, by rw [fourVec_one, fourVec_two]; omega⟩

/-- `activeRank h v = 0` if and only if there are no active relations of degree at most `h`. -/
theorem activeRank_eq_zero_iff (h : ℕ) (v : Fin 4 → ℤ) :
    activeRank h v = 0 ↔ activeRelFinset h v = ∅ := by
  rw [activeRank_def, Submodule.finrank_eq_zero, activeRealSubspace_def, Submodule.span_eq_bot]
  refine ⟨fun hbot ↦ Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
    (mem_activeRelFinset.mp hz).2.1 ((castReal_eq_zero_iff z).mp (hbot _ ⟨z, hz, rfl⟩)),
    fun hempty x ⟨z, hz, _⟩ ↦ by rw [hempty] at hz; exact False.elim (Finset.notMem_empty z hz)⟩
private lemma mem_span_singleton_of_not_linearIndependent {x y : Fin 4 → ℝ} (hx : x ≠ 0)
    (hdep : ¬ LinearIndependent ℝ ![x, y]) : y ∈ Submodule.span ℝ {x} := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hsum, k, hck⟩ := hdep; rw [Fin.sum_univ_two] at hsum; have hc1 : c 1 ≠ 0 := fun h0 ↦ by
    fin_cases k
    · simp only [h0, zero_smul, add_zero, smul_eq_zero] at hsum; exact hsum.elim hck hx
    · exact hck h0
  have h1 : c 1 • y = (-c 0) • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
  rw [show y = (-(c 1)⁻¹ * c 0) • x from by
    calc y = (c 1)⁻¹ • (c 1 • y) := (inv_smul_smul₀ hc1 _).symm
      _ = (-(c 1)⁻¹ * c 0) • x := by rw [h1, smul_smul]; ring_nf]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- `activeRank h v = 2` (when `∃ i j, v i ≠ v j`) if and only if there exist two active
relations of degree at most `h` that are linearly independent over `ℝ`. -/
theorem activeRank_eq_two_iff {h : ℕ} {v : Fin 4 → ℤ} (hv : ∃ i j : Fin 4, v i ≠ v j) :
    activeRank h v = 2 ↔ ∃ u ∈ activeRelFinset h v, ∃ w ∈ activeRelFinset h v,
        LinearIndependent ℝ ![fun i ↦ (u i : ℝ), fun i ↦ (w i : ℝ)] := by
  refine ⟨fun hrank ↦ ?_, fun ⟨u, hu, w, hw, hli⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ : (activeRelFinset h v).Nonempty := Finset.nonempty_iff_ne_empty.mpr
      fun hemp ↦ by rw [← activeRank_eq_zero_iff, hrank] at hemp; omega
    by_contra hno; push Not at hno
    have hu0 : (fun i : Fin 4 ↦ (u i : ℝ)) ≠ 0 :=
      mt (castReal_eq_zero_iff u).mp (mem_activeRelFinset.mp hu).2.1
    have hle : activeRealSubspace h v ≤ Submodule.span ℝ {fun i : Fin 4 ↦ (u i : ℝ)} :=
      activeRealSubspace_def h v ▸ Submodule.span_le.mpr fun x ⟨w, hw, hwx⟩ ↦
        hwx ▸ mem_span_singleton_of_not_linearIndependent hu0 (hno u hu w hw)
    have hfin : Module.finrank ℝ (activeRealSubspace h v) ≤ 1 :=
      (Submodule.finrank_mono hle).trans (finrank_span_singleton hu0).le
    rw [← activeRank_def, hrank] at hfin; omega
  · let ur : Fin 4 → ℝ := fun i ↦ (u i : ℝ); let wr : Fin 4 → ℝ := fun i ↦ (w i : ℝ)
    have hle : Submodule.span ℝ (Set.range ![ur, wr]) ≤ activeRealSubspace h v :=
      Submodule.span_le.mpr fun x ⟨i, hi⟩ ↦ hi ▸ activeRealSubspace_def h v ▸
        (by fin_cases i <;> exact Submodule.subset_span ⟨_, by assumption, rfl⟩)
    exact le_antisymm (activeRank_le_two hv) (by
      rw [activeRank_def, ← show Module.finrank ℝ (Submodule.span ℝ (Set.range ![ur, wr])) = 2
        from by rw [finrank_span_eq_card hli, Fintype.card_fin]]
      exact Submodule.finrank_mono hle)
private lemma exists_collinear_generator {u₀ : Fin 4 → ℤ} (hu₀ : u₀ ≠ 0) :
    ∃ z : Fin 4 → ℤ, ∃ c₀ : ℝ, c₀ ≠ 0 ∧ (fun i ↦ (z i : ℝ)) = c₀ • (fun i ↦ (u₀ i : ℝ)) ∧
      ∀ w : Fin 4 → ℤ, (∃ c : ℝ, (fun i ↦ (w i : ℝ)) = c • (fun i ↦ (u₀ i : ℝ))) →
        ∃ k : ℤ, w = k • z := by
  let u₀r : Fin 4 → ℝ := fun i ↦ (u₀ i : ℝ)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, u₀ i₀ ≠ 0 := by by_contra h; push Not at h; exact hu₀ (funext h)
  let P : ℕ → Prop := fun n ↦ 0 < n ∧
    ∃ w : Fin 4 → ℤ, (∃ c : ℝ, (fun i ↦ (w i : ℝ)) = c • u₀r) ∧ (w i₀).natAbs = n
  have hPex : ∃ n, P n :=
    ⟨(u₀ i₀).natAbs, Int.natAbs_pos.mpr hi₀, u₀, ⟨1, (one_smul ℝ u₀r).symm⟩, rfl⟩
  classical
  let n₀ : ℕ := Nat.find hPex; obtain ⟨hn₀_pos, z, ⟨c₀, hc₀⟩, hzi₀⟩ := Nat.find_spec hPex
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hc₀; have hz0 : z i₀ = 0 := (castReal_eq_zero_iff z).mp hc₀ ▸ rfl; omega
  refine ⟨z, c₀, hc₀_ne, hc₀, fun w ⟨c, hc⟩ ↦ ?_⟩
  let q : ℤ := w i₀ / z i₀; let w' : Fin 4 → ℤ := w - q • z
  have hw'_col : ∃ c' : ℝ, (fun i ↦ (w' i : ℝ)) = c' • u₀r := ⟨c - (q : ℝ) * c₀, funext fun i ↦ by
    simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
      congrFun hc i, congrFun hc₀ i]; ring⟩
  have hrem_abs : (w' i₀).natAbs < n₀ := by
    have hzi₀_ne : z i₀ ≠ 0 := fun h0 ↦ by omega
    have hrem : w' i₀ = w i₀ % z i₀ := by
      simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q]
      rw [sub_eq_iff_eq_add, add_comm, mul_comm, Int.mul_ediv_add_emod]
    have hlt := Int.emod_lt (w i₀) hzi₀_ne; rw [hzi₀] at hlt; exact Int.ofNat_lt.mp
      (by rw [hrem, Int.natAbs_of_nonneg (Int.emod_nonneg _ hzi₀_ne)]; exact hlt)
  have hw'_zero : w' i₀ = 0 := by
    by_contra hne0; exact Nat.find_min hPex hrem_abs ⟨Int.natAbs_pos.mpr hne0, w', hw'_col, rfl⟩
  obtain ⟨c', hc'⟩ := hw'_col; have hc'_zero : c' = 0 := by
    have hi_eq : (w' i₀ : ℝ) = c' * u₀r i₀ := congrFun hc' i₀; rw [hw'_zero, Int.cast_zero] at hi_eq
    exact (mul_eq_zero.mp hi_eq.symm).resolve_right (Int.cast_ne_zero.mpr hi₀)
  rw [hc'_zero, zero_smul, castReal_eq_zero_iff] at hc'; exact ⟨q, sub_eq_zero.mp hc'⟩

/-- `activeRank h v = 1` if and only if there is an active relation `z` of degree at most `h`
whose integer multiples exhaust `activeRelFinset h v`. -/
theorem activeRank_eq_one_iff (h : ℕ) (v : Fin 4 → ℤ) :
    activeRank h v = 1 ↔
      ∃ z ∈ activeRelFinset h v, ∀ w ∈ activeRelFinset h v, ∃ k : ℤ, w = k • z := by
  refine ⟨fun hrank ↦ ?_, fun ⟨z, hz, hgen⟩ ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ : (activeRelFinset h v).Nonempty := Finset.nonempty_iff_ne_empty.mpr
      fun hemp ↦ by rw [← activeRank_eq_zero_iff, hrank] at hemp; omega
    have hu₀_ne : u₀ ≠ 0 := (mem_activeRelFinset.mp hu₀).2.1
    let u₀r : Fin 4 → ℝ := fun i ↦ (u₀ i : ℝ)
    have hspan_eq : Submodule.span ℝ {u₀r} = activeRealSubspace h v :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨u₀, hu₀, rfl⟩)))
        (by rw [finrank_span_singleton (mt (castReal_eq_zero_iff u₀).mp hu₀_ne),
          ← activeRank_def, hrank])
    have hcol : ∀ w ∈ activeRelFinset h v, ∃ c : ℝ, (fun i : Fin 4 ↦ (w i : ℝ)) = c • u₀r :=
      fun w hw ↦ (Submodule.mem_span_singleton.mp
        (hspan_eq ▸ Submodule.subset_span ⟨w, hw, rfl⟩)).imp fun _ hc ↦ hc.symm
    obtain ⟨z, c₀, hc₀_ne, hc₀, hgen⟩ := exists_collinear_generator hu₀_ne
    obtain ⟨k₀, hk₀⟩ := hgen u₀ ⟨1, (one_smul ℝ u₀r).symm⟩
    have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ hu₀_ne (by simpa [h0] using hk₀)
    have hzL : z ∈ relLattice v := by
      obtain ⟨hsum0, hsumv⟩ := mem_relLattice_iff.mp (mem_activeRelFinset.mp hu₀).1
      have h1 : ∀ i, (z i : ℝ) = c₀ * u₀r i := fun i ↦ congrFun hc₀ i
      refine mem_relLattice_iff.mpr ⟨(by exact_mod_cast (by
        simp_rw [h1, ← Finset.mul_sum, show (∑ i : Fin 4, u₀r i) = 0 from by
          dsimp only [u₀r]; exact_mod_cast hsum0, mul_zero] : (∑ i : Fin 4, (z i : ℝ)) = 0)),
        (by exact_mod_cast (by simp_rw [h1, mul_assoc, ← Finset.mul_sum,
          show (∑ i : Fin 4, u₀r i * (v i : ℝ)) = 0 from by
            dsimp only [u₀r]; exact_mod_cast hsumv, mul_zero] :
          (∑ i : Fin 4, (z i : ℝ) * (v i : ℝ)) = 0))⟩
    have hz0 : z ≠ 0 := fun h0 ↦ hc₀_ne (by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, u₀ i₀ ≠ 0 := by
        by_contra ha; push Not at ha; exact hu₀_ne (funext ha)
      have h1 : (0 : ℝ) = c₀ * u₀r i₀ := by simpa [h0, u₀r] using congrFun hc₀ i₀
      exact (mul_eq_zero.mp h1.symm).resolve_right (Int.cast_ne_zero.mpr hi₀))
    have hzdeg : relDeg z ≤ h := by
      have hu₀deg := (mem_activeRelFinset.mp hu₀).2.2
      have hsmul : relDeg u₀ = k₀.natAbs * relDeg z :=
        hk₀ ▸ relDeg_smul k₀ (mem_relLattice_iff.mp hzL).1
      have := Int.natAbs_pos.mpr hk₀_ne; nlinarith
    exact ⟨z, mem_activeRelFinset.mpr ⟨hzL, hz0, hzdeg⟩, fun w hw ↦ hgen w (hcol w hw)⟩
  · let zr : Fin 4 → ℝ := fun i ↦ (z i : ℝ)
    have hz0 : zr ≠ 0 := mt (castReal_eq_zero_iff z).mp (mem_activeRelFinset.mp hz).2.1
    have hsub : activeRealSubspace h v = Submodule.span ℝ {zr} := le_antisymm
      (activeRealSubspace_def h v ▸ Submodule.span_le.mpr fun x ⟨w, hw, hwx⟩ ↦ by
        obtain ⟨k, rfl⟩ := hgen w hw
        rw [← hwx, show (fun i : Fin 4 ↦ ((k • z) i : ℝ)) = (k : ℝ) • zr by ext i; simp [zr]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨z, hz, rfl⟩)))
    rw [activeRank_def, hsub, finrank_span_singleton hz0]
end ActiveDirections
/-! ### Representation Simplex, Fibers, and Padding Bijection -/
section RepresentationSimplex
/-- Representation simplex `U_h = {t : Fin 4 → ℕ | ∑ i, t i = h}`. -/
def repSimplex (h : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (h + 1)).filter (fun t ↦ ∑ i, t i = h)
/-- Definitional unfolding of `repSimplex`. -/
theorem repSimplex_def (h : ℕ) : repSimplex h =
    (Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (h + 1)).filter (fun t ↦ ∑ i, t i = h) := rfl

/-- Membership characterization for `repSimplex`. -/
@[simp, grind =]
theorem mem_repSimplex {h : ℕ} {t : Fin 4 → ℕ} : t ∈ repSimplex h ↔ ∑ i, t i = h := by
  rw [repSimplex_def, Finset.mem_filter]
  exact ⟨fun ht ↦ ht.2, fun hsum ↦ ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
    (by have := Finset.single_le_sum (f := t) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega),
    hsum⟩⟩
private lemma triple_eq_of_lt {a₀ a₁ a₂ b₀ b₁ b₂ : ℕ}
    (ha01 : a₀ < a₁) (ha12 : a₁ < a₂) (hb01 : b₀ < b₁) (hb12 : b₁ < b₂)
    (heq : ({a₀, a₁, a₂} : Finset ℕ) = {b₀, b₁, b₂}) : a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have ha : ∀ x ∈ ({a₀, a₁, a₂} : Finset ℕ), x = b₀ ∨ x = b₁ ∨ x = b₂ := fun x hx ↦ by
    rw [heq] at hx; simpa using hx
  have hb : ∀ x ∈ ({b₀, b₁, b₂} : Finset ℕ), x = a₀ ∨ x = a₁ ∨ x = a₂ := fun x hx ↦ by
    rw [← heq] at hx; simpa using hx
  rcases ha a₀ (by simp) with h0 | h0 | h0 <;> rcases hb b₀ (by simp) with h0' | h0' | h0' <;>
    rcases ha a₁ (by simp) with h1 | h1 | h1 <;> rcases hb b₁ (by simp) with h1' | h1' | h1' <;>
    rcases ha a₂ (by simp) with h2 | h2 | h2 <;> omega
private def starsAndBars (t : Fin 4 → ℕ) : Finset ℕ := {t 0, t 0 + t 1 + 1, t 0 + t 1 + t 2 + 2}

private lemma starsAndBars_injOn (h : ℕ) :
    Set.InjOn starsAndBars (repSimplex h : Set (Fin 4 → ℕ)) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
  rw [Finset.mem_coe, mem_repSimplex, Fin.sum_univ_four] at ht₁ ht₂
  obtain ⟨h0, h1, h2⟩ := triple_eq_of_lt (by omega : t₁ 0 < t₁ 0 + t₁ 1 + 1)
    (by omega : t₁ 0 + t₁ 1 + 1 < t₁ 0 + t₁ 1 + t₁ 2 + 2) (by omega : t₂ 0 < t₂ 0 + t₂ 1 + 1)
    (by omega : t₂ 0 + t₂ 1 + 1 < t₂ 0 + t₂ 1 + t₂ 2 + 2) heq
  ext i; fin_cases i <;> dsimp <;> omega

/-- Cardinality of `repSimplex h`: `(repSimplex h).card = multisetCount h`. -/
theorem card_repSimplex (h : ℕ) : (repSimplex h).card = multisetCount h := by
  rw [multisetCount_def, ← Finset.card_range (h + 3), ← Finset.card_powersetCard 3]
  refine Finset.card_bij (fun t _ ↦ starsAndBars t) ?_ (starsAndBars_injOn h) ?_
  · intro t ht; rw [mem_repSimplex, Fin.sum_univ_four] at ht
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
      by rw [starsAndBars, Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]⟩
    simp only [starsAndBars, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]; rcases hx with rfl | rfl | rfl <;> omega
  · intro S hS; obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
    let e : Fin 3 ≃o S := S.orderIsoOfFin hScard
    have hs01 : (e 0 : ℕ) < (e 1 : ℕ) := Subtype.coe_lt_coe.mpr (e.strictMono (by decide))
    have hs12 : (e 1 : ℕ) < (e 2 : ℕ) := Subtype.coe_lt_coe.mpr (e.strictMono (by decide))
    have hs2h : (e 2 : ℕ) < h + 3 := Finset.mem_range.mp (hSsub (e 2).2)
    have h1 : (e 0 : ℕ) + ((e 1 : ℕ) - (e 0 : ℕ) - 1) + 1 = (e 1 : ℕ) := by omega
    have h2 : (e 0 : ℕ) + ((e 1 : ℕ) - (e 0 : ℕ) - 1) + ((e 2 : ℕ) - (e 1 : ℕ) - 1) + 2 =
        (e 2 : ℕ) := by omega
    let t : Fin 4 → ℕ :=
      ![(e 0 : ℕ), (e 1 : ℕ) - (e 0 : ℕ) - 1, (e 2 : ℕ) - (e 1 : ℕ) - 1, h + 2 - (e 2 : ℕ)]
    refine ⟨t, mem_repSimplex.mpr (by
      rw [Fin.sum_univ_four]
      simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega), ?_⟩
    ext x; simp only [starsAndBars, t, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hx ↦ by
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      have hxi : x = (e i : ℕ) := congrArg Subtype.val hi.symm; fin_cases i <;> simp [hxi, h1, h2]⟩
    rintro (rfl | rfl | rfl) <;> first | exact (e 0).2 | (rw [h1]; exact (e 1).2) |
      (rw [h2]; exact (e 2).2)

/-- Evaluation map `t ↦ ∑ i, (t i : ℤ) * v i` on representation vectors `t : Fin 4 → ℕ`. -/
def repEval (v : Fin 4 → ℤ) (t : Fin 4 → ℕ) : ℤ := ∑ i, (t i : ℤ) * v i
/-- Definitional unfolding of `repEval`. -/
theorem repEval_def (v : Fin 4 → ℤ) (t : Fin 4 → ℕ) : repEval v t = ∑ i, (t i : ℤ) * v i := rfl

private lemma repEval_fourVec (a b D : ℕ) (t : Fin 4 → ℕ) :
    repEval (fourVec a b D) t = (t 1 : ℤ) * a + (t 2 : ℤ) * b + (t 3 : ℤ) * D := by
  rw [repEval_def, Fin.sum_univ_four, fourVec_zero, fourVec_one, fourVec_two, fourVec_three]; ring

private lemma repEval_sub_eq (v : Fin 4 → ℤ) (t t' : Fin 4 → ℕ) :
    repEval v t' - repEval v t = ∑ i, ((t' i : ℤ) - (t i : ℤ)) * v i := by
  rw [repEval_def, repEval_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Representation fiber of `s : ℤ` in `repSimplex h` under `repEval v`. -/
def repFiber (h : ℕ) (v : Fin 4 → ℤ) (s : ℤ) : Finset (Fin 4 → ℕ) :=
  (repSimplex h).filter (fun t ↦ repEval v t = s)
/-- Definitional unfolding of `repFiber`. -/
theorem repFiber_def (h : ℕ) (v : Fin 4 → ℤ) (s : ℤ) :
    repFiber h v s = (repSimplex h).filter (fun t ↦ repEval v t = s) := rfl

/-- Membership characterization for `repFiber`. -/
@[simp, grind =]
theorem mem_repFiber {h : ℕ} {v : Fin 4 → ℤ} {s : ℤ} {t : Fin 4 → ℕ} :
    t ∈ repFiber h v s ↔ t ∈ repSimplex h ∧ repEval v t = s := Finset.mem_filter

private lemma image_repSimplex_fourVec_eq_nsmul_aux (a b D h : ℕ) :
    (repSimplex h).image (repEval (fourVec a b D)) = h • fourSet a b D := by
  ext s; rw [Finset.mem_image]; constructor
  · rintro ⟨t, ht, rfl⟩; rw [mem_repSimplex, Fin.sum_univ_four] at ht; rw [repEval_fourVec]
    have hm : ∀ k : ℕ, ∀ x ∈ fourSet a b D, k • x ∈ k • fourSet a b D :=
    fun _ _ ↦ Finset.nsmul_mem_nsmul
    have hmem := Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
      (hm (t 0) _ (mem_fourSet.mpr (Or.inl rfl)))
      (hm (t 1) _ (mem_fourSet.mpr (Or.inr (Or.inl rfl)))))
      (hm (t 2) _ (mem_fourSet.mpr (Or.inr (Or.inr (Or.inl rfl))))))
      (hm (t 3) _ (mem_fourSet.mpr (Or.inr (Or.inr (Or.inr rfl)))))
    rw [← add_nsmul, ← add_nsmul, ← add_nsmul, ht] at hmem
    rwa [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_zero, zero_add] at hmem
  · induction h generalizing s with
    | zero =>
      intro hs; rw [zero_nsmul, Finset.mem_zero] at hs; subst hs
      exact ⟨fun _ ↦ 0, mem_repSimplex.mpr (by simp), by simp [repEval_def]⟩
    | succ k ih =>
      intro hs; rw [succ_nsmul] at hs
      obtain ⟨s₀, hs₀, x, hx, rfl⟩ := Finset.mem_add.mp hs; obtain ⟨t, ht, rfl⟩ := ih s₀ hs₀
      rw [fourSet_eq_image_fourVec, Finset.mem_image] at hx; obtain ⟨i₀, _, rfl⟩ := hx
      let t' : Fin 4 → ℕ := Function.update t i₀ (t i₀ + 1); refine ⟨t', mem_repSimplex.mpr ?_, ?_⟩
      · rw [show ∑ i, t' i = ∑ i, (t i + if i = i₀ then 1 else 0) from
    Finset.sum_congr rfl fun i _ ↦
            by dsimp only [t']; rw [Function.update_apply]; split_ifs with hi <;> simp [hi],
          Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀))),
      mem_repSimplex.mp ht]
      · rw [repEval_def, repEval_def,
          show ∑ i, (t' i : ℤ) * fourVec a b D i =
            ∑ i, ((t i : ℤ) * fourVec a b D i + if i = i₀ then fourVec a b D i₀ else 0) from
            Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [t']; rw [Function.update_apply]; split_ifs with hi <;> simp [hi, add_mul],
          Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀)))]

/-- The image of `repSimplex h` under `repEval (fourVec a b D)` equals `h • fourSet a b D`. -/
theorem image_repSimplex_fourVec_eq_nsmul (a b D h : ℕ) :
    (repSimplex h).image (repEval (fourVec a b D)) = h • fourSet a b D :=
  image_repSimplex_fourVec_eq_nsmul_aux a b D h

/-- Cardinality of `h • fourSet a b D` expressed via the image of `repSimplex h`. -/
theorem card_nsmul_fourSet_eq_card_image (a b D h : ℕ) :
    (h • fourSet a b D).card = ((repSimplex h).image (repEval (fourVec a b D))).card := by
  rw [image_repSimplex_fourVec_eq_nsmul a b D h]

private lemma defect_fourSet_eq_sum_card_fiber_sub_one (a b D h : ℕ) :
    defect h (fourSet a b D) = ∑ s ∈ (repSimplex h).image (repEval (fourVec a b D)),
        ((repFiber h (fourVec a b D) s).card - 1) := by
  let v := fourVec a b D; let S := (repSimplex h).image (repEval v)
  have hpart := Finset.card_eq_sum_card_fiberwise (f := repEval v) (s := repSimplex h) (t := S)
    fun t ht ↦ Finset.mem_image_of_mem _ ht
  have hsum_eq : (repSimplex h).card = S.card + ∑ s ∈ S, ((repFiber h v s).card - 1) := by
    rw [hpart, show S.card = ∑ _s ∈ S, 1 from by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s hs ↦ by
      obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hs
      have hpos : 0 < (repFiber h v s).card := Finset.card_pos.mpr ⟨t, mem_repFiber.mpr ⟨ht, hts⟩⟩
      rw [← repFiber_def]; omega
  rw [defect_def, ← card_repSimplex, card_nsmul_fourSet_eq_card_image a b D h]
  change (repSimplex h).card - S.card = ∑ s ∈ S, ((repFiber h v s).card - 1); omega

/-- Padding bijection: for `z ∈ relLattice v` with `relDeg z ≤ h` and `t ∈ repSimplex h`,
`t' - t = z` iff `t = γ + z⁻` and `t' = γ + z⁺` for some `γ ∈ repSimplex (h - relDeg z)`. -/
theorem repSimplex_sub_iff_exists_padding {h : ℕ} {v z : Fin 4 → ℤ} (hzL : z ∈ relLattice v)
    (hdeg : relDeg z ≤ h) {t t' : Fin 4 → ℕ} (ht : t ∈ repSimplex h) :
    (∀ i, (t' i : ℤ) - (t i : ℤ) = z i) ↔ ∃ γ ∈ repSimplex (h - relDeg z),
        (∀ i, t i = γ i + negPart z i) ∧ (∀ i, t' i = γ i + posPart z i) := by
  have hzsum : ∑ i, z i = 0 := (mem_relLattice_iff.mp hzL).1
  refine ⟨fun hdiff ↦ ?_, fun ⟨γ, _, ht_eq, ht'_eq⟩ i ↦ by
    rw [ht_eq i, ht'_eq i, Nat.cast_add, Nat.cast_add]; have := posPart_sub_negPart z i; omega⟩
  have hneg_le : ∀ i, negPart z i ≤ t i := fun i ↦ by have hi := hdiff i; rw [negPart_def]; omega
  let γ : Fin 4 → ℕ := fun i ↦ t i - negPart z i
  refine ⟨γ, mem_repSimplex.mpr ?_, fun i ↦ (Nat.sub_add_cancel (hneg_le i)).symm, fun i ↦ ?_⟩
  · have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ Nat.sub_add_cancel (hneg_le i)
    rw [Finset.sum_add_distrib, sum_negPart_eq_relDeg hzsum, mem_repSimplex.mp ht] at hsum
    change ∑ i, (t i - negPart z i) = h - relDeg z; omega
  · have hi := hdiff i; have := posPart_sub_negPart z i
    have hti : (t i : ℤ) = (γ i : ℤ) + (negPart z i : ℤ) :=
      by exact_mod_cast (Nat.sub_add_cancel (hneg_le i)).symm
    omega

private lemma mem_activeRelFinset_of_repFiber {h : ℕ} {v : Fin 4 → ℤ} {s : ℤ}
    {t t' : Fin 4 → ℕ} (ht : t ∈ repFiber h v s) (ht' : t' ∈ repFiber h v s) (hne : t ≠ t') :
    (fun i ↦ (t' i : ℤ) - (t i : ℤ)) ∈ activeRelFinset h v := by
  rw [mem_repFiber] at ht ht'
  exact mem_activeRelFinset.mpr ⟨mem_relLattice_iff.mpr ⟨by simp only [Finset.sum_sub_distrib,
    ← Nat.cast_sum, mem_repSimplex.mp ht.1, mem_repSimplex.mp ht'.1, sub_self],
    by rw [← repEval_sub_eq, ht.2, ht'.2, sub_self]⟩,
    fun hz0 ↦ hne (funext fun i ↦ by
      have hi : (t' i : ℤ) - (t i : ℤ) = 0 := congrFun hz0 i; omega),
    relDeg_def _ ▸ (Finset.sum_le_sum (f := fun i ↦ posPart (fun j ↦ (t' j : ℤ) - (t j : ℤ)) i)
      (g := fun i ↦ t' i) fun i _ ↦ (by
        rw [posPart_def]; omega :
        posPart (fun j ↦ (t' j : ℤ) - (t j : ℤ)) i ≤ t' i)).trans_eq
      (mem_repSimplex.mp ht'.1)⟩

private lemma chainHeads_spec {h : ℕ} {v z : Fin 4 → ℤ} (hz : z ∈ activeRelFinset h v) :
    let Uhead := (repSimplex h).filter (fun t ↦ ¬ ∀ i, posPart z i ≤ t i)
    Uhead.card = multisetCount h - multisetCount (h - relDeg z) ∧
      (repSimplex h).image (repEval v) = Uhead.image (repEval v) := by
  obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
  let U := repSimplex h; let Uhead := U.filter (fun t ↦ ¬ ∀ i, posPart z i ≤ t i)
  let Ugood := U.filter (fun t ↦ ∀ i, posPart z i ≤ t i)
  have hgood_card : multisetCount (h - relDeg z) = Ugood.card := by
    rw [← card_repSimplex]; refine Finset.card_bij (fun γ _ i ↦ γ i + posPart z i)
      (fun γ hγ ↦ Finset.mem_filter.mpr ⟨mem_repSimplex.mpr (by
        rw [Finset.sum_add_distrib, mem_repSimplex.mp hγ, (relDeg_def z).symm,
          Nat.sub_add_cancel hdeg]), fun i ↦ Nat.le_add_left _ _⟩)
      (fun γ₁ _ γ₂ _ heq ↦ funext fun i ↦ by have hi := congrFun heq i; omega) (fun t ht ↦ by
        rw [Finset.mem_filter, mem_repSimplex] at ht
        have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ Nat.sub_add_cancel (ht.2 i)
        rw [Finset.sum_add_distrib, ht.1, (relDeg_def z).symm] at hsum
        exact ⟨fun i ↦ t i - posPart z i, mem_repSimplex.mpr (by omega),
          funext fun i ↦ Nat.sub_add_cancel (ht.2 i)⟩)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, 0 < posPart z i₀ := by
    by_contra hall; push Not at hall; have := relDeg_pos_of_ne_zero hzL hz0
    have h0 : relDeg z = 0 := relDeg_def z ▸ Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
    omega
  have hreach : ∀ (n : ℕ) (t : Fin 4 → ℕ), t ∈ U → t i₀ = n →
      ∃ t' ∈ Uhead, repEval v t' = repEval v t := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t htU hti; by_cases hgood : ∀ i, posPart z i ≤ t i
      · let t₁ : Fin 4 → ℕ := fun i ↦ t i - posPart z i + negPart z i
        have ht₁U : t₁ ∈ U := by
          have hsum :=
            Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ Nat.sub_add_cancel (hgood i)
          rw [Finset.sum_add_distrib, mem_repSimplex.mp htU, (relDeg_def z).symm] at hsum
          rw [mem_repSimplex, Finset.sum_add_distrib,
            sum_negPart_eq_relDeg (mem_relLattice_iff.mp hzL).1]; omega
        have heval₁ : repEval v t₁ = repEval v t := sub_eq_zero.mp (by
          rw [← neg_zero, ← (mem_relLattice_iff.mp hzL).2, ← Finset.sum_neg_distrib, repEval_sub_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hle := hgood i; have hdiff := posPart_sub_negPart z i
          have hti' : (t₁ i : ℤ) = (t i : ℤ) - (posPart z i : ℤ) + (negPart z i : ℤ) := by
            simp only [t₁]; omega
          rw [hti', ← hdiff]; ring)
        have hlt : t₁ i₀ < n := by
          have hneg0 : negPart z i₀ = 0 := by
            have hpi : (0 : ℤ) < posPart z i₀ := Nat.cast_pos.mpr hi₀
            rw [posPart_def] at hpi; rw [negPart_def]; omega
          have hle0 := hgood i₀; simp only [t₁, hneg0, add_zero]; omega
        obtain ⟨t', ht'head, heval'⟩ := ih (t₁ i₀) hlt t₁ ht₁U rfl
        exact ⟨t', ht'head, heval'.trans heval₁⟩
      · exact ⟨t, Finset.mem_filter.mpr ⟨htU, hgood⟩, rfl⟩
  have hpart := U.card_filter_add_card_filter_not (fun t ↦ ∀ i, posPart z i ≤ t i)
  change Ugood.card + Uhead.card = U.card at hpart
  have hhead_eq : Uhead.card = multisetCount h - multisetCount (h - relDeg z) := by
    change Ugood.card + Uhead.card = (repSimplex h).card at hpart
    rw [card_repSimplex h] at hpart; omega
  refine ⟨hhead_eq, Finset.Subset.antisymm (fun s hs ↦ by
    obtain ⟨t, htU, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht'head, heval'⟩ := hreach (t i₀) t htU rfl
    exact Finset.mem_image.mpr ⟨t', ht'head, heval'⟩)
    (Finset.image_subset_image (Finset.filter_subset _ _))⟩

/-- Chain-head lower bound: for any active relation `z` of degree at most `h` for `fourVec a b D`,
`multisetCount (h - relDeg z) ≤ defect h (fourSet a b D)`. -/
theorem multisetCount_sub_relDeg_le_defect {a b D h : ℕ}
    {z : Fin 4 → ℤ} (hz : z ∈ activeRelFinset h (fourVec a b D)) :
    multisetCount (h - relDeg z) ≤ defect h (fourSet a b D) := by
  obtain ⟨hcard, himg⟩ := chainHeads_spec hz; have hle : (h • fourSet a b D).card ≤
      ((repSimplex h).filter (fun t ↦ ¬ ∀ i, posPart z i ≤ t i)).card := by
    rw [card_nsmul_fourSet_eq_card_image a b D h, himg]; exact Finset.card_image_le
  have hle_m : multisetCount (h - relDeg z) ≤ multisetCount h :=
    multisetCount_mono (Nat.sub_le h _)
  rw [defect_def]; omega
end RepresentationSimplex
/-! ### Product Diameter Bound -/
section ProductDiameterBound
private lemma abs_add_le_of_mul_nonneg {x y r : ℤ} (hprod : 0 ≤ x * y) (hxy : |x + y| ≤ r) :
    |x| + |y| ≤ r := by
  rcases mul_nonneg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]; rwa [abs_of_nonneg (add_nonneg h1 h2)] at hxy
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]; rw [abs_of_nonpos (add_nonpos h1 h2)] at hxy; linarith

private lemma minor_abs_le_mul_relDeg {u v : Fin 4 → ℤ} (hu : ∑ i, u i = 0)
    (hv : ∑ i, v i = 0) :
    |u 1 * v 2 - u 2 * v 1| ≤ (relDeg u : ℤ) * (relDeg v : ℤ) := by
  let r₁ : ℤ := relDeg u; let r₂ : ℤ := relDeg v
  have hr₁ : 0 ≤ r₁ := Nat.cast_nonneg _; have hr₂ : 0 ≤ r₂ := Nat.cast_nonneg _
  have h1s : ∀ w : Fin 4 → ℤ, ∑ i, w i = 0 → ∀ i, |w i| ≤ (relDeg w : ℤ) :=
    fun w hw i ↦ by simpa using abs_sum_subset_le_relDeg_of_sum_eq_zero hw {i}
  have h12 : ∀ w : Fin 4 → ℤ, ∑ i, w i = 0 → |w 1 + w 2| ≤ (relDeg w : ℤ) := fun w hw ↦ by
    simpa [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] using
      abs_sum_subset_le_relDeg_of_sum_eq_zero hw {1, 2}
  have hu1 := h1s u hu 1; have hu2 := h1s u hu 2; have hv1 := h1s v hv 1; have hv2 := h1s v hv 2
  rcases le_or_gt 0 (u 1 * u 2) with huprod | huprod
  · have := abs_add_le_of_mul_nonneg huprod (h12 u hu)
    have : |u 1 * v 2 - u 2 * v 1| ≤ |u 1| * |v 2| + |u 2| * |v 1| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
    nlinarith [abs_nonneg (u 1), abs_nonneg (u 2)]
  · rcases le_or_gt 0 (v 1 * v 2) with hvprod | hvprod
    · have := abs_add_le_of_mul_nonneg hvprod (h12 v hv)
      have : |u 1 * v 2 - u 2 * v 1| ≤ |u 1| * |v 2| + |u 2| * |v 1| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
      nlinarith [abs_nonneg (v 1), abs_nonneg (v 2)]
    · obtain ⟨_, _⟩ := abs_le.mp hu1; obtain ⟨_, _⟩ := abs_le.mp hu2
      obtain ⟨_, _⟩ := abs_le.mp hv1; obtain ⟨_, _⟩ := abs_le.mp hv2
      rcases mul_nonpos_iff.mp (le_of_lt huprod) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases mul_nonpos_iff.mp (le_of_lt hvprod) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma comb_det_zero {c₀₀ c₁₀ c₀₁ c₁₁ : ℤ} {e₁ e₂ : Fin 4 → ℤ}
    (hdet0 : c₀₀ * c₁₁ - c₁₀ * c₀₁ = 0) :
    c₁₁ • (c₀₀ • e₁ + c₁₀ • e₂) + (-c₁₀) • (c₀₁ • e₁ + c₁₁ • e₂) = 0 := by
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  calc _ = (c₀₀ * c₁₁ - c₁₀ * c₀₁) * e₁ i := by ring
    _ = 0 := by rw [hdet0, zero_mul]

private lemma basis_relLattice_fourVec {a b D : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) :
    let g := Nat.gcd a b; let a₁ := a / g; let b₁ := b / g
    let p := Int.gcdA (a₁ : ℤ) (b₁ : ℤ); let q := Int.gcdB (a₁ : ℤ) (b₁ : ℤ)
    let e₁Vec : Fin 4 → ℤ := ![(b₁ : ℤ) - (a₁ : ℤ), -(b₁ : ℤ), (a₁ : ℤ), 0]
    let e₂Vec : Fin 4 → ℤ := ![(D : ℤ) * (p + q) - (g : ℤ), -(D : ℤ) * p, -(D : ℤ) * q, (g : ℤ)]
    ∃ bL : Module.Basis (Fin 2) ℤ (relLattice (fourVec a b D)), (bL 0 : Fin 4 → ℤ) = e₁Vec ∧
      (bL 1 : Fin 4 → ℤ) = e₂Vec ∧ e₁Vec 1 * e₂Vec 2 - e₁Vec 2 * e₂Vec 1 = (D : ℤ) := by
  intro g a₁ b₁ p q e₁Vec e₂Vec; have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ha_eq : a = g * a₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * b₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have ha₁_pos : 0 < a₁ := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg_pos
  have hb₁_pos : 0 < b₁ := by nlinarith
  have hcop_ab : Nat.gcd a₁ b₁ = 1 :=
    (Nat.gcd_div (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)).trans (Nat.div_self hg_pos)
  have hbezout : (a₁ : ℤ) * p + (b₁ : ℤ) * q = 1 :=
    (Int.gcd_eq_gcd_ab (a₁ : ℤ) (b₁ : ℤ)).symm.trans (by exact_mod_cast hcop_ab)
  let L := relLattice (fourVec a b D)
  have ha' : (a : ℤ) = (g : ℤ) * (a₁ : ℤ) := by exact_mod_cast ha_eq
  have hb' : (b : ℤ) = (g : ℤ) * (b₁ : ℤ) := by exact_mod_cast hb_eq
  have he₁L : e₁Vec ∈ L :=
    mem_relLattice_fourVec_iff.mpr (by dsimp [e₁Vec]; rw [ha', hb']; exact ⟨by ring, by ring⟩)
  have he₂L : e₂Vec ∈ L := mem_relLattice_fourVec_iff.mpr (by
    dsimp [e₂Vec]; rw [ha', hb']; refine ⟨by ring, ?_⟩
    calc _ = (g : ℤ) * (D : ℤ) * (1 - ((a₁ : ℤ) * p + (b₁ : ℤ) * q)) := by ring
      _ = 0 := by rw [hbezout, sub_self, mul_zero])
  let e₁ : L := ⟨e₁Vec, he₁L⟩; let e₂ : L := ⟨e₂Vec, he₂L⟩
  have hliL : LinearIndependent ℤ ![e₁, e₂] := Fintype.linearIndependent_iff.mpr fun f hf ↦ by
    rw [Fin.sum_univ_two] at hf
    have h3 : f 0 * 0 + f 1 * (g : ℤ) = 0 := congrFun (congrArg Subtype.val hf) 3
    have hf1 : f 1 = 0 := by nlinarith
    have h2 : f 0 * (a₁ : ℤ) + f 1 * (-(D : ℤ) * q) = 0 := congrFun (congrArg Subtype.val hf) 2
    rw [hf1, zero_mul, add_zero] at h2
    have hf0 : f 0 = 0 := (mul_eq_zero.mp h2).resolve_right (by omega : (a₁ : ℤ) ≠ 0)
    intro i; fin_cases i <;> assumption
  have hspL : ⊤ ≤ Submodule.span ℤ (Set.range ![e₁, e₂]) := fun ⟨z, hzL⟩ _ ↦ by
    obtain ⟨hzsum, hzdot⟩ := mem_relLattice_fourVec_iff.mp hzL; have hdvd_g : (g : ℤ) ∣ z 3 :=
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hgcd) :
        IsCoprime (g : ℤ) (D : ℤ)).dvd_of_dvd_mul_right
        ⟨-(z 1 * (a₁ : ℤ) + z 2 * (b₁ : ℤ)), by rw [ha', hb'] at hzdot; linarith⟩
    obtain ⟨k, hk⟩ := hdvd_g; let z' : Fin 4 → ℤ := z - k • e₂Vec
    obtain ⟨hz'sum, hz'dot0⟩ := mem_relLattice_fourVec_iff.mp (L.sub_mem hzL (L.smul_mem k he₂L))
    change z' 1 * a + z' 2 * b + z' 3 * D = 0 at hz'dot0
    have hz'3 : z' 3 = 0 := by change z 3 - k * (g : ℤ) = 0; rw [hk, mul_comm, sub_self]
    have hz'dot : z' 1 * (a₁ : ℤ) + z' 2 * (b₁ : ℤ) = 0 := by
      rw [hz'3, zero_mul, add_zero, ha', hb'] at hz'dot0; exact (mul_eq_zero.mp (by linarith :
        (g : ℤ) * (z' 1 * (a₁ : ℤ) + z' 2 * (b₁ : ℤ)) = 0)).resolve_left (by omega : (g : ℤ) ≠ 0)
    have hdvd_b₁ : (b₁ : ℤ) ∣ -z' 1 :=
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using Nat.coprime_comm.mp hcop_ab) :
        IsCoprime (b₁ : ℤ) (a₁ : ℤ)).dvd_of_dvd_mul_right ⟨z' 2, by linarith⟩
    obtain ⟨m, hm⟩ := hdvd_b₁; have hz'1 : z' 1 = m * (-(b₁ : ℤ)) := by linarith
    have hz'2 : z' 2 = m * (a₁ : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp (by
      rw [hz'1] at hz'dot; linarith : (b₁ : ℤ) * (z' 2 - m * (a₁ : ℤ)) = 0)).resolve_left
      (by omega : (b₁ : ℤ) ≠ 0))
    have hz'0 : z' 0 = m * ((b₁ : ℤ) - (a₁ : ℤ)) := by linarith
    have hz_eq : (⟨z, hzL⟩ : L) = m • e₁ + k • e₂ := Subtype.ext (funext fun i ↦ by
      have h0 : z' 0 = z 0 - k * ((D : ℤ) * (p + q) - (g : ℤ)) := rfl
      have h1 : z' 1 = z 1 - k * (-(D : ℤ) * p) := rfl
      have h2 : z' 2 = z 2 - k * (-(D : ℤ) * q) := rfl
      fin_cases i
      · change z 0 = m * ((b₁ : ℤ) - (a₁ : ℤ)) + k * ((D : ℤ) * (p + q) - (g : ℤ)); linarith
      · change z 1 = m * (-(b₁ : ℤ)) + k * (-(D : ℤ) * p); linarith
      · change z 2 = m * (a₁ : ℤ) + k * (-(D : ℤ) * q); linarith
      · change z 3 = m * 0 + k * (g : ℤ); rw [hk]; ring)
    rw [hz_eq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  refine ⟨Module.Basis.mk hliL hspL, by simp [e₁], by simp [e₂], ?_⟩
  change (-(b₁ : ℤ)) * (-(D : ℤ) * q) - (a₁ : ℤ) * (-(D : ℤ) * p) = (D : ℤ)
  calc _ = (D : ℤ) * ((a₁ : ℤ) * p + (b₁ : ℤ) * q) := by ring
    _ = (D : ℤ) := by rw [hbezout, mul_one]

private lemma relIndex_span_relLattice_mul_D {a b D : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) {u v : Fin 4 → ℤ}
    (hu : u ∈ relLattice (fourVec a b D)) (hv : v ∈ relLattice (fourVec a b D))
    (hli : LinearIndependent ℤ ![u, v]) :
    1 ≤ (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex
        (relLattice (fourVec a b D)).toAddSubgroup ∧
      (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex
        (relLattice (fourVec a b D)).toAddSubgroup * D = (u 1 * v 2 - u 2 * v 1).natAbs := by
  obtain ⟨bL0, hb0, hb1, hminor_base⟩ := basis_relLattice_fourVec ha hab hgcd
  let L := relLattice (fourVec a b D); let e₁Vec := (bL0 0 : Fin 4 → ℤ)
  let e₂Vec := (bL0 1 : Fin 4 → ℤ); let S := Submodule.span ℤ (Set.range ![u, v])
  have hS_eq : S = Submodule.span ℤ {u, v} := congrArg (Submodule.span ℤ)
    (Set.ext fun x ↦ by rw [Set.mem_range, Fin.exists_fin_two]; simp [eq_comm])
  have hSL : S ≤ L :=
    Submodule.span_le.mpr fun x ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> assumption
  let bS0 := Module.Basis.span hli
  let bS := bS0.map (LinearEquiv.ofEq S S.toAddSubgroup.toIntSubmodule (SetLike.coe_injective rfl))
  let bL := bL0.map (LinearEquiv.ofEq L L.toAddSubgroup.toIntSubmodule (SetLike.coe_injective rfl))
  let x₀ : L := ⟨bS0 0, hSL (bS0 0).2⟩; let x₁ : L := ⟨bS0 1, hSL (bS0 1).2⟩
  let c₀₀ := bL0.repr x₀ 0; let c₁₀ := bL0.repr x₀ 1
  let c₀₁ := bL0.repr x₁ 0; let c₁₁ := bL0.repr x₁ 1
  have hdet_eq : bL.det (fun i ↦ ⟨bS i, hSL (SetLike.coe_mem _)⟩) = c₀₀ * c₁₁ - c₁₀ * c₀₁ := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    change c₀₀ * c₁₁ - c₀₁ * c₁₀ = c₀₀ * c₁₁ - c₁₀ * c₀₁; ring
  have hidx : (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex L.toAddSubgroup =
      (c₀₀ * c₁₁ - c₁₀ * c₀₁).natAbs :=
    hS_eq ▸ hdet_eq ▸ AddSubgroup.relIndex_eq_natAbs_det S.toAddSubgroup L.toAddSubgroup hSL bS bL
  have hcoe_rep : ∀ x : L, (x : Fin 4 → ℤ) = bL0.repr x 0 • e₁Vec + bL0.repr x 1 • e₂Vec :=
    fun x ↦ (congrArg Subtype.val ((bL0.sum_repr x).symm.trans (Fin.sum_univ_two _)) : _).trans rfl
  have hu_eq : u = c₀₀ • e₁Vec + c₁₀ • e₂Vec := (show (x₀ : Fin 4 → ℤ) = u from by
    change ((Module.Basis.span hli 0 : S) : Fin 4 → ℤ) = u
    rw [Module.Basis.span_apply]; rfl).symm.trans (hcoe_rep x₀)
  have hv_eq : v = c₀₁ • e₁Vec + c₁₁ • e₂Vec := (show (x₁ : Fin 4 → ℤ) = v from by
    change ((Module.Basis.span hli 1 : S) : Fin 4 → ℤ) = v
    rw [Module.Basis.span_apply]; rfl).symm.trans (hcoe_rep x₁)
  have hdet_ne : c₀₀ * c₁₁ - c₁₀ * c₀₁ ≠ 0 := fun hdet0 ↦ by
    rw [Fintype.linearIndependent_iff] at hli
    have hcomb1 : c₁₁ • u + (-c₁₀) • v = 0 := by rw [hu_eq, hv_eq]; exact comb_det_zero hdet0
    have hcomb2 : (-c₀₁) • u + c₀₀ • v = 0 := by
      rw [hu_eq, hv_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc _ = (c₀₀ * c₁₁ - c₁₀ * c₀₁) * e₂Vec i := by ring
        _ = 0 := by rw [hdet0, zero_mul]
    have hf1 := hli ![c₁₁, -c₁₀] (by simpa [Fin.sum_univ_two] using hcomb1)
    have hf2 := hli ![-c₀₁, c₀₀] (by simpa [Fin.sum_univ_two] using hcomb2)
    have hu0 : u = 0 := by simp [hu_eq, neg_eq_zero.mp (hf1 1), show c₀₀ = 0 from hf2 1]
    exact one_ne_zero (hli ![1, 0] (by simp [Fin.sum_univ_two, hu0]) 0)
  have hminor : u 1 * v 2 - u 2 * v 1 = (c₀₀ * c₁₁ - c₁₀ * c₀₁) * (D : ℤ) := by
    rw [hu_eq, hv_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (by ring : (c₀₀ * e₁Vec 1 + c₁₀ * e₂Vec 1) * (c₀₁ * e₁Vec 2 + c₁₁ * e₂Vec 2) -
      (c₀₀ * e₁Vec 2 + c₁₀ * e₂Vec 2) * (c₀₁ * e₁Vec 1 + c₁₁ * e₂Vec 1) =
      (c₀₀ * c₁₁ - c₁₀ * c₀₁) * (e₁Vec 1 * e₂Vec 2 - e₁Vec 2 * e₂Vec 1)).trans
      (by dsimp only [e₁Vec, e₂Vec]; rw [hb0, hb1, hminor_base])
  have habs := congrArg Int.natAbs hminor; rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
  exact ⟨hidx ▸ Int.natAbs_pos.mpr hdet_ne, hidx ▸ habs.symm⟩

/-- For linearly independent `u, v ∈ relLattice (fourVec a b D)`, the sublattice `ℤ u + ℤ v`
has positive finite index in `relLattice (fourVec a b D)`. -/
theorem one_le_relIndex_span_relLattice {a b D : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) {u v : Fin 4 → ℤ}
    (hu : u ∈ relLattice (fourVec a b D)) (hv : v ∈ relLattice (fourVec a b D))
    (hli : LinearIndependent ℤ ![u, v]) :
    1 ≤ (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex
      (relLattice (fourVec a b D)).toAddSubgroup :=
  (relIndex_span_relLattice_mul_D ha hab hgcd hu hv hli).1

/-- Product diameter bound: for linearly independent `u, v ∈ relLattice (fourVec a b D)`,
`[L_A : ℤ u + ℤ v] * D ≤ relDeg u * relDeg v`. -/
theorem product_diameter_bound {a b D : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) {u v : Fin 4 → ℤ}
    (hu : u ∈ relLattice (fourVec a b D)) (hv : v ∈ relLattice (fourVec a b D))
    (hli : LinearIndependent ℤ ![u, v]) :
    (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex
      (relLattice (fourVec a b D)).toAddSubgroup * D ≤ relDeg u * relDeg v := by
  rw [(relIndex_span_relLattice_mul_D ha hab hgcd hu hv hli).2]
  zify; exact minor_abs_le_mul_relDeg (mem_relLattice_iff.mp hu).1 (mem_relLattice_iff.mp hv).1

/-- If `activeRank h (fourVec a b D) = 2`, then `D ≤ h ^ 2`. -/
theorem diam_le_sq_of_activeRank_eq_two {a b D h : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hrank : activeRank h (fourVec a b D) = 2) :
    D ≤ h ^ 2 := by
  obtain ⟨u, hu, w, hw, hliR⟩ :=
    (activeRank_eq_two_iff ⟨1, 2, by rw [fourVec_one, fourVec_two]; omega⟩).mp hrank
  obtain ⟨huL, _, hudeg⟩ := mem_activeRelFinset.mp hu
  obtain ⟨hwL, _, hwdeg⟩ := mem_activeRelFinset.mp hw
  have hliZ : LinearIndependent ℤ ![u, w] := Fintype.linearIndependent_iff.mpr fun f hf i ↦ by
    rw [Fintype.linearIndependent_iff] at hliR
    have hreal : ∑ j : Fin 2, (f j : ℝ) • ![fun k ↦ (u k : ℝ), fun k ↦ (w k : ℝ)] j = 0 := by
      rw [Fin.sum_univ_two] at hf ⊢; ext k; have hk := congrFun hf k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hk ⊢; exact_mod_cast hk
    exact Int.cast_injective ((hliR (fun j ↦ (f j : ℝ)) hreal i).trans Int.cast_zero.symm)
  exact ((one_mul D).symm.trans_le (Nat.mul_le_mul_right D
    (one_le_relIndex_span_relLattice ha hab hgcd huL hwL hliZ))).trans
    ((product_diameter_bound ha hab hgcd huL hwL hliZ).trans
      ((Nat.mul_le_mul hudeg hwdeg).trans_eq (sq h).symm))
end ProductDiameterBound
/-! ### Translation Height, Few-Direction Fiber Tools, and Rank-One Formula -/
section FiberToolsAndRankOne
/-- Translation height `H(S) = -∑ i, min_{s ∈ S} s_i` of a finite set `S : Finset (Fin 4 → ℤ)`. -/
def transHeight (S : Finset (Fin 4 → ℤ)) : ℤ :=
  if hS : S.Nonempty then -∑ i, S.inf' hS (fun s ↦ s i) else 0
/-- Definitional unfolding of `transHeight`. -/
theorem transHeight_def (S : Finset (Fin 4 → ℤ)) :
    transHeight S = if hS : S.Nonempty then -∑ i, S.inf' hS (fun s ↦ s i) else 0 := rfl

/-- Evaluation of `transHeight` on a nonempty finset. -/
theorem transHeight_of_nonempty {S : Finset (Fin 4 → ℤ)} (hS : S.Nonempty) :
    transHeight S = -∑ i, S.inf' hS (fun s ↦ s i) := by rw [transHeight_def]; split_ifs; rfl

private lemma transHeight_nonneg {S : Finset (Fin 4 → ℤ)} (hS : S.Nonempty)
    (hsum : ∀ s ∈ S, ∑ i, s i = 0) : 0 ≤ transHeight S := by
  obtain ⟨s₀, hs₀⟩ := id hS; rw [transHeight_of_nonempty hS]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.inf'_le (fun s ↦ s i) hs₀
  rw [hsum s₀ hs₀] at this; omega

/-- A nonempty finite set `S` of zero-sum vectors has a translate inside `repSimplex h` if and
only if `transHeight S ≤ h`. -/
theorem mem_repSimplex_add_iff_transHeight_le {h : ℕ} {S : Finset (Fin 4 → ℤ)}
    (hS : S.Nonempty) (hsum : ∀ s ∈ S, ∑ i, s i = 0) :
    (∃ t₀ : Fin 4 → ℤ, ∀ s ∈ S, ∃ t ∈ repSimplex h, (fun i ↦ (t i : ℤ)) = t₀ + s) ↔
      transHeight S ≤ (h : ℤ) := by
  rw [transHeight_of_nonempty hS]; refine ⟨fun ⟨t₀, ht₀⟩ ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨s₀, hs₀⟩ := id hS; obtain ⟨t₁, ht₁, ht₁_eq⟩ := ht₀ s₀ hs₀
    have hsum_t₀ : ∑ i, t₀ i = (h : ℤ) := by
      have h1 : ∑ i, (t₁ i : ℤ) = (h : ℤ) := by exact_mod_cast mem_repSimplex.mp ht₁
      have h2 : ∑ i, (t₁ i : ℤ) = ∑ i, (t₀ i + s₀ i) :=
        Finset.sum_congr rfl fun i _ ↦ congrFun ht₁_eq i
      rw [Finset.sum_add_distrib, hsum s₀ hs₀, add_zero] at h2; exact h2.symm.trans h1
    have hmin_le : ∀ i, -t₀ i ≤ S.inf' hS (fun s ↦ s i) := fun i ↦
      Finset.le_inf' hS _ fun s hs ↦ by
        obtain ⟨t, _, ht_eq⟩ := ht₀ s hs
        have hi : (t i : ℤ) = t₀ i + s i := congrFun ht_eq i; omega
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hmin_le i
    rw [Finset.sum_neg_distrib, hsum_t₀] at hsum_le; omega
  · let m : Fin 4 → ℤ := fun i ↦ S.inf' hS (fun s ↦ s i)
    let rem : ℤ := (h : ℤ) + ∑ i, m i; have hrem : 0 ≤ rem := by dsimp only [rem, m]; omega
    let t₀ : Fin 4 → ℤ := fun i ↦ -m i + if i = 0 then rem else 0; refine ⟨t₀, fun s hs ↦ ?_⟩
    have hnonneg : ∀ i, 0 ≤ t₀ i + s i := fun i ↦ by
      have hms : m i ≤ s i := Finset.inf'_le (fun s ↦ s i) hs
      dsimp only [t₀, rem, m] at *; split_ifs <;> omega
    refine ⟨fun i ↦ (t₀ i + s i).toNat, mem_repSimplex.mpr ?_,
      funext fun i ↦ Int.toNat_of_nonneg (hnonneg i)⟩
    exact_mod_cast (by
      rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnonneg i),
        Finset.sum_add_distrib, hsum s hs, add_zero]
      simp only [t₀, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, rem]
      ring : ((∑ i : Fin 4, (t₀ i + s i).toNat : ℕ) : ℤ) = (h : ℤ))

/-- Unordered 2-element collision edges `{t, t'} ⊆ repSimplex h` with
`repEval v t = repEval v t'`. -/
def collisionEdges (h : ℕ) (v : Fin 4 → ℤ) : Finset (Finset (Fin 4 → ℕ)) :=
  ((repSimplex h).powersetCard 2).filter (fun e ↦ ∀ t ∈ e, ∀ t' ∈ e, repEval v t = repEval v t')
/-- Definitional unfolding of `collisionEdges`. -/
theorem collisionEdges_def (h : ℕ) (v : Fin 4 → ℤ) :
    collisionEdges h v = ((repSimplex h).powersetCard 2).filter
        (fun e ↦ ∀ t ∈ e, ∀ t' ∈ e, repEval v t = repEval v t') := rfl

/-- Membership characterization for `collisionEdges`. -/
@[simp, grind =]
theorem mem_collisionEdges {h : ℕ} {v : Fin 4 → ℤ} {e : Finset (Fin 4 → ℕ)} :
    e ∈ collisionEdges h v ↔
      e ⊆ repSimplex h ∧ e.card = 2 ∧ ∀ t ∈ e, ∀ t' ∈ e, repEval v t = repEval v t' := by
  rw [collisionEdges_def, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- Unordered 3-element subsets of `repSimplex h` on which `repEval v` is constant. -/
def tripleFibers (h : ℕ) (v : Fin 4 → ℤ) : Finset (Finset (Fin 4 → ℕ)) :=
  ((repSimplex h).powersetCard 3).filter (fun T ↦ ∀ t ∈ T, ∀ t' ∈ T, repEval v t = repEval v t')
/-- Definitional unfolding of `tripleFibers`. -/
theorem tripleFibers_def (h : ℕ) (v : Fin 4 → ℤ) :
    tripleFibers h v = ((repSimplex h).powersetCard 3).filter
        (fun T ↦ ∀ t ∈ T, ∀ t' ∈ T, repEval v t = repEval v t') := rfl

/-- Membership characterization for `tripleFibers`. -/
@[simp, grind =]
theorem mem_tripleFibers {h : ℕ} {v : Fin 4 → ℤ} {T : Finset (Fin 4 → ℕ)} :
    T ∈ tripleFibers h v ↔
      T ⊆ repSimplex h ∧ T.card = 3 ∧ ∀ t ∈ T, ∀ t' ∈ T, repEval v t = repEval v t' := by
  rw [tripleFibers_def, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- Degree of an unsigned direction `d`: `d.sup relDeg`. -/
def dirDeg (d : Finset (Fin 4 → ℤ)) : ℕ := d.sup relDeg
/-- Definitional unfolding of `dirDeg`. -/
theorem dirDeg_def (d : Finset (Fin 4 → ℤ)) : dirDeg d = d.sup relDeg := rfl

/-- On an unsigned direction `{z, -z}` with `z ∈ relLattice v`, `dirDeg` equals `relDeg z`. -/
theorem dirDeg_unsignedDir {v z : Fin 4 → ℤ} (hz : z ∈ relLattice v) :
    dirDeg (unsignedDir z) = relDeg z := by
  rw [dirDeg_def, unsignedDir_def, Finset.sup_insert, Finset.sup_singleton,
    relDeg_neg (mem_relLattice_iff.mp hz).1, max_self]

private lemma card_constSubsets_eq_sum_choose {k : ℕ} (hk : 1 ≤ k) (h : ℕ) (v : Fin 4 → ℤ) :
    (((repSimplex h).powersetCard k).filter
      (fun T ↦ ∀ t ∈ T, ∀ t' ∈ T, repEval v t = repEval v t')).card =
      ∑ s ∈ (repSimplex h).image (repEval v), Nat.choose (repFiber h v s).card k := by
  let S := (repSimplex h).image (repEval v); have heq : ((repSimplex h).powersetCard k).filter
      (fun T ↦ ∀ t ∈ T, ∀ t' ∈ T, repEval v t = repEval v t') =
      S.biUnion (fun s ↦ (repFiber h v s).powersetCard k) := by
    ext T; rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion]; constructor
    · rintro ⟨⟨hTsub, hTcard⟩, hconst⟩
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact ⟨repEval v t₀, Finset.mem_image_of_mem _ (hTsub ht₀), Finset.mem_powersetCard.mpr
        ⟨fun t ht ↦ mem_repFiber.mpr ⟨hTsub ht, hconst t ht t₀ ht₀⟩, hTcard⟩⟩
    · rintro ⟨s, _, hT⟩; rw [Finset.mem_powersetCard] at hT
      refine ⟨⟨hT.1.trans (Finset.filter_subset _ _), hT.2⟩, fun t ht t' ht' ↦ ?_⟩
      rw [(mem_repFiber.mp (hT.1 ht)).2, (mem_repFiber.mp (hT.1 ht')).2]
  have hdisj : Set.PairwiseDisjoint (S : Set ℤ) (fun s ↦ (repFiber h v s).powersetCard k) :=
    fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ by
      rw [Finset.mem_powersetCard] at hT₁ hT₂
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact hne ((mem_repFiber.mp (hT₁.1 ht₀)).2.symm.trans (mem_repFiber.mp (hT₂.1 ht₀)).2)
  rw [heq, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.card_powersetCard k (repFiber h v s)

private def edgeDir (e : Finset (Fin 4 → ℕ)) : Finset (Fin 4 → ℤ) :=
  ((e ×ˢ e).image (fun p i ↦ (p.2 i : ℤ) - (p.1 i : ℤ))).erase 0

private lemma edgeDir_pair {t t' : Fin 4 → ℕ} (hne : t ≠ t') :
    edgeDir {t, t'} = unsignedDir (fun i ↦ (t' i : ℤ) - (t i : ℤ)) := by
  let z : Fin 4 → ℤ := fun i ↦ (t' i : ℤ) - (t i : ℤ)
  have hz0 : z ≠ 0 := fun h0 ↦ hne (funext fun i ↦ by
    have hi : (t' i : ℤ) - (t i : ℤ) = 0 := congrFun h0 i; omega)
  ext w; rw [edgeDir, Finset.mem_erase, Finset.mem_image, unsignedDir_def, Finset.mem_insert,
    Finset.mem_singleton]; constructor
  · rintro ⟨hw0, ⟨x, y⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨hx | hx, hy | hy⟩ <;> dsimp only at hx hy
    · exact absurd (funext fun i ↦ by rw [hx, hy]; simp) hw0
    · exact Or.inl (funext fun i ↦ by rw [hx, hy])
    · exact Or.inr (funext fun i ↦ by rw [hx, hy]; simp)
    · exact absurd (funext fun i ↦ by rw [hx, hy]; simp) hw0
  · rintro (rfl | rfl)
    · exact ⟨hz0, (t, t'), Finset.mem_product.mpr ⟨by simp, by simp⟩, rfl⟩
    · exact ⟨neg_ne_zero.mpr hz0, (t', t), Finset.mem_product.mpr ⟨by simp, by simp⟩,
        by ext i; simp⟩

private lemma card_collisionEdges_eq_sum_multisetCount (h : ℕ) (v : Fin 4 → ℤ) :
    (collisionEdges h v).card = ∑ d ∈ unsignedActiveDirs h v, multisetCount (h - dirDeg d) := by
  have hmaps : ∀ e ∈ collisionEdges h v, edgeDir e ∈ unsignedActiveDirs h v := fun e he ↦ by
    obtain ⟨heSub, heCard, heConst⟩ := mem_collisionEdges.mp he
    obtain ⟨t, t', hne, rfl⟩ := Finset.card_eq_two.mp heCard
    exact mem_unsignedActiveDirs.mpr ⟨_, mem_activeRelFinset_of_repFiber
      (mem_repFiber.mpr ⟨heSub (by simp), rfl⟩)
      (mem_repFiber.mpr ⟨heSub (by simp), (heConst t (by simp) t' (by simp)).symm⟩) hne,
      (edgeDir_pair hne).symm⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨z, hz, rfl⟩ := mem_unsignedActiveDirs.mp hd
  obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
  let pairOf : (Fin 4 → ℕ) → Finset (Fin 4 → ℕ) :=
    fun γ ↦ {fun i ↦ γ i + negPart z i, fun i ↦ γ i + posPart z i}
  have hinj : Set.InjOn pairOf (repSimplex (h - relDeg z) : Set (Fin 4 → ℕ)) := by
    intro γ₁ _ γ₂ _ heq
    have hmem : (fun i ↦ γ₁ i + negPart z i) ∈ pairOf γ₂ := heq ▸ Finset.mem_insert_self _ _
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hmem; rcases hmem with h1 | h2
    · exact funext fun i ↦ by have hi := congrFun h1 i; omega
    · have hmem' : (fun i ↦ γ₁ i + posPart z i) ∈ pairOf γ₂ :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with h3 | h4
      · exact absurd (funext fun i ↦ by
          have hi1 := congrFun h2 i; have hi2 := congrFun h3 i
          have hsub := posPart_sub_negPart z i; change z i = 0; omega) hz0
      · exact funext fun i ↦ by have hi := congrFun h4 i; omega
  have himg : (repSimplex (h - relDeg z)).image pairOf =
      (collisionEdges h v).filter (fun e ↦ edgeDir e = unsignedDir z) := by
    ext e; rw [Finset.mem_image, Finset.mem_filter, mem_collisionEdges]; refine ⟨?_, ?_⟩
    · rintro ⟨γ, hγ, rfl⟩
      let t : Fin 4 → ℕ := fun i ↦ γ i + negPart z i
      let t' : Fin 4 → ℕ := fun i ↦ γ i + posPart z i
      have hdiff : ∀ i, (t' i : ℤ) - (t i : ℤ) = z i := fun i ↦ by
        have hsub := posPart_sub_negPart z i; simp only [t, t']; omega
      have hne : t ≠ t' := fun heq ↦ hz0 (funext fun i ↦ by
        change z i = 0; have hi := congrFun heq.symm i; have hd := hdiff i; omega)
      have heval : repEval v t = repEval v t' := sub_eq_zero.mp (by
        rw [← neg_zero, ← (mem_relLattice_iff.mp hzL).2, ← Finset.sum_neg_distrib, repEval_sub_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← hdiff i]; ring)
      refine ⟨⟨fun x hx ↦ ?_, Finset.card_pair hne, fun x hx y hy ↦ ?_⟩,
        by rw [edgeDir_pair hne, show (fun i ↦ (t' i : ℤ) - (t i : ℤ)) = z from funext hdiff]⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [mem_repSimplex, Finset.sum_add_distrib, mem_repSimplex.mp hγ,
            sum_negPart_eq_relDeg (mem_relLattice_iff.mp hzL).1, Nat.sub_add_cancel hdeg]
        · rw [Finset.mem_singleton.mp hx, mem_repSimplex, Finset.sum_add_distrib,
            mem_repSimplex.mp hγ, (relDeg_def z).symm, Nat.sub_add_cancel hdeg]
      · simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | rfl | exact heval | exact heval.symm
    · rintro ⟨⟨heSub, heCard, _⟩, heDir⟩; obtain ⟨t, t', hne, rfl⟩ := Finset.card_eq_two.mp heCard
      rw [edgeDir_pair hne, unsignedDir_eq_iff] at heDir; rcases heDir with hdiff | hdiff
      · obtain ⟨γ, hγ, ht_eq, ht'_eq⟩ := (repSimplex_sub_iff_exists_padding hzL hdeg
          (heSub (by simp))).mp (fun i ↦ congrFun hdiff i)
        exact ⟨γ, hγ, by rw [funext ht_eq, funext ht'_eq]⟩
      · have hdiff' : ∀ i, (t i : ℤ) - (t' i : ℤ) = z i := fun i ↦ by
          have hi := congrFun hdiff i; simp only [Pi.neg_apply] at hi; omega
        obtain ⟨γ, hγ, ht'_eq, ht_eq⟩ :=
          (repSimplex_sub_iff_exists_padding hzL hdeg (heSub (by simp))).mp hdiff'
        exact ⟨γ, hγ, by rw [Finset.pair_comm, funext ht'_eq, funext ht_eq]⟩
  rw [dirDeg_unsignedDir hzL, ← card_repSimplex, ← Finset.card_image_of_injOn hinj, himg]

private lemma ordered_pair_eq {a₁ b₁ a₂ b₂ : Fin 4} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hset : ({a₁, b₁} : Finset (Fin 4)) = {a₂, b₂}) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ ∈ ({a₂, b₂} : Finset (Fin 4)) := hset ▸ Finset.mem_insert_self a₁ {b₁}
  have hb : b₁ ∈ ({a₂, b₂} : Finset (Fin 4)) :=
    hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h | h <;> omega

private lemma shared_vertex_contradiction {h : ℕ} {v : Fin 4 → ℤ} {s : ℤ}
    (hmin : ∀ z ∈ relLattice v, z ≠ 0 → h < 2 * relDeg z)
    {x y z' : Fin 4 → ℕ} (hx : x ∈ repFiber h v s) (hy : y ∈ repFiber h v s)
    (hz' : z' ∈ repFiber h v s) (hxy : x ≠ y)
    (hdiff : ∀ i, (y i : ℤ) - (x i : ℤ) = (z' i : ℤ) - (y i : ℤ)) : False := by
  let u : Fin 4 → ℤ := fun i ↦ (y i : ℤ) - (x i : ℤ)
  obtain ⟨huL, hu0, _⟩ := mem_activeRelFinset.mp (mem_activeRelFinset_of_repFiber hx hy hxy)
  have h2u : (fun i ↦ (z' i : ℤ) - (x i : ℤ)) = (2 : ℤ) • u := funext fun i ↦ by
    change (z' i : ℤ) - (x i : ℤ) = (2 : ℤ) * ((y i : ℤ) - (x i : ℤ)); have hi := hdiff i; omega
  have h2u_deg : relDeg ((2 : ℤ) • u) ≤ h := (relDeg_def _).trans_le
    ((Finset.sum_le_sum fun i _ ↦ by
      rw [← h2u, posPart_def]; omega).trans_eq (mem_repSimplex.mp (mem_repFiber.mp hz').1))
  rw [relDeg_smul (2 : ℤ) (mem_relLattice_iff.mp huL).1] at h2u_deg
  have hmin_u : h < 2 * relDeg (fun i ↦ (y i : ℤ) - (x i : ℤ)) := hmin u huL hu0
  have habs2 : (2 : ℤ).natAbs = 2 := rfl; rw [habs2] at h2u_deg; omega

private lemma card_repFiber_le_three_of_few_dirs {h : ℕ} {v : Fin 4 → ℤ}
    (hmin : ∀ z ∈ relLattice v, z ≠ 0 → h < 2 * relDeg z)
    (hdirs : (unsignedActiveDirs h v).card ≤ 4) (s : ℤ) : (repFiber h v s).card ≤ 3 := by
  by_contra hlt; obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (by omega : 4 ≤ (repFiber h v s).card)
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
  let t : Fin 4 → Fin 4 → ℕ := fun i ↦ (e i : Fin 4 → ℕ)
  have ht_mem : ∀ i, t i ∈ repFiber h v s := fun i ↦ hTsub (e i).2
  have ht_inj : Function.Injective t := fun i j hij ↦ e.injective (Subtype.ext hij)
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)
  have hpairs_card : pairs.card = 6 := by decide
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne, hdir_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by omega : (unsignedActiveDirs h v).card < pairs.card) (fun p hp ↦
      mem_unsignedActiveDirs.mpr ⟨_, mem_activeRelFinset_of_repFiber (ht_mem p.1) (ht_mem p.2)
        (fun heq ↦ absurd (ht_inj heq) (ne_of_lt (Finset.mem_filter.mp hp).2)), rfl⟩)
  have hlt₁ := (Finset.mem_filter.mp hp₁).2; have hlt₂ := (Finset.mem_filter.mp hp₂).2
  rw [unsignedDir_eq_iff] at hdir_eq; have hex_quad : ∃ c₁ d₁ c₂ d₂ : Fin 4,
      c₁ ≠ d₁ ∧ c₂ ≠ d₂ ∧ ({c₁, d₁} : Finset (Fin 4)) ≠ {c₂, d₂} ∧
        ∀ i, (t d₁ i : ℤ) - (t c₁ i : ℤ) = (t d₂ i : ℤ) - (t c₂ i : ℤ) := by
    rcases hdir_eq with heq | heq
    · exact ⟨p₁.1, p₁.2, p₂.1, p₂.2, ne_of_lt hlt₁, ne_of_lt hlt₂, fun hset ↦
        have ⟨hc, hd⟩ := ordered_pair_eq hlt₁ hlt₂ hset; hpne (Prod.ext hc hd),
        fun i ↦ congrFun heq i⟩
    · refine ⟨p₁.1, p₁.2, p₂.2, p₂.1, ne_of_lt hlt₁, (ne_of_lt hlt₂).symm, fun hset ↦ ?_,
        fun i ↦ by have hi := congrFun heq i; simp only [Pi.neg_apply] at hi; omega⟩
      rw [Finset.pair_comm p₂.2 p₂.1] at hset
      have ⟨hc, hd⟩ := ordered_pair_eq hlt₁ hlt₂ hset; exact hpne (Prod.ext hc hd)
  obtain ⟨c₁, d₁, c₂, d₂, hcd₁, hcd₂, hset_ne, hdiff⟩ := hex_quad
  by_cases hc : c₁ = c₂
  · subst hc; exact hset_ne (congrArg ({c₁, ·}) (ht_inj (funext fun i ↦ by have := hdiff i; omega)))
  by_cases hd : d₁ = d₂
  · subst hd; exact hset_ne (congrArg ({·, d₁}) (ht_inj (funext fun i ↦ by have := hdiff i; omega)))
  by_cases hdc : d₁ = c₂
  · subst hdc; exact shared_vertex_contradiction hmin (ht_mem c₁) (ht_mem d₁) (ht_mem d₂)
      (fun heq ↦ hcd₁ (ht_inj heq)) hdiff
  by_cases hcd : c₁ = d₂
  · subst hcd; exact shared_vertex_contradiction hmin (ht_mem c₂) (ht_mem c₁) (ht_mem d₁)
      (fun heq ↦ hcd₂ (ht_inj heq)) (fun i ↦ (hdiff i).symm)
  let u₁ : Fin 4 → ℤ := fun i ↦ (t d₁ i : ℤ) - (t c₁ i : ℤ)
  let u₂ : Fin 4 → ℤ := fun i ↦ (t c₂ i : ℤ) - (t c₁ i : ℤ)
  obtain ⟨hu₁L, hu₁0, _⟩ := mem_activeRelFinset.mp
    (mem_activeRelFinset_of_repFiber (ht_mem c₁) (ht_mem d₁) (fun heq ↦ hcd₁ (ht_inj heq)))
  obtain ⟨hu₂L, hu₂0, _⟩ := mem_activeRelFinset.mp
    (mem_activeRelFinset_of_repFiber (ht_mem c₁) (ht_mem c₂) (fun heq ↦ hc (ht_inj heq)))
  have hdeg_le : relDeg u₁ + relDeg u₂ ≤ h := by
    rw [← sum_negPart_eq_relDeg (mem_relLattice_iff.mp hu₁L).1,
      ← sum_negPart_eq_relDeg (mem_relLattice_iff.mp hu₂L).1, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun i _ ↦ by simp only [negPart_def]; have := hdiff i; omega).trans_eq
      (mem_repSimplex.mp (mem_repFiber.mp (ht_mem c₁)).1)
  have h1 := hmin u₁ hu₁L hu₁0; have h2 := hmin u₂ hu₂L hu₂0; omega

/-- Fiber structure under few active directions: if every nonzero relation has `h < 2 * relDeg z`
and `(unsignedActiveDirs h (fourVec a b D)).card ≤ 4`, then every active relation is primitive
with no active proper multiples, every representation fiber has at most `3` points,
`defect h A + (tripleFibers h v).card = (collisionEdges h v).card`, and
`(collisionEdges h v).card = ∑ d ∈ unsignedActiveDirs h v, multisetCount (h - dirDeg d)`. -/
theorem fibers_with_few_active_directions {a b D h : ℕ}
    (hmin : ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h < 2 * relDeg z)
    (hdirs : (unsignedActiveDirs h (fourVec a b D)).card ≤ 4) :
    (∀ z ∈ activeRelFinset h (fourVec a b D),
      (∀ k : ℤ, ∀ w ∈ relLattice (fourVec a b D), z = k • w → k.natAbs = 1) ∧
      (∀ k : ℤ, 1 < k.natAbs → k • z ∉ activeRelFinset h (fourVec a b D))) ∧
    (∀ s : ℤ, (repFiber h (fourVec a b D) s).card ≤ 3) ∧
    defect h (fourSet a b D) + (tripleFibers h (fourVec a b D)).card =
      (collisionEdges h (fourVec a b D)).card ∧
    (collisionEdges h (fourVec a b D)).card =
      ∑ d ∈ unsignedActiveDirs h (fourVec a b D), multisetCount (h - dirDeg d) := by
  let v := fourVec a b D; have hfib := card_repFiber_le_three_of_few_dirs hmin hdirs
  refine ⟨fun z hz ↦ ?_, hfib, ?_, card_collisionEdges_eq_sum_multisetCount h v⟩
  · obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz; refine ⟨?_, ?_⟩
    · rintro k w hwL rfl; have hk0 : k ≠ 0 := fun h0 ↦ hz0 (by simp [h0])
      have hw0 : w ≠ 0 := fun h0 ↦ hz0 (by simp [h0])
      have := hmin w hwL hw0; rw [relDeg_smul k (mem_relLattice_iff.mp hwL).1] at hdeg
      have := relDeg_pos_of_ne_zero hwL hw0; have := Int.natAbs_pos.mpr hk0; nlinarith
    · intro k hk hkz; have hkz_deg := (mem_activeRelFinset.mp hkz).2.2
      rw [relDeg_smul k (mem_relLattice_iff.mp hzL).1] at hkz_deg
      have := hmin z hzL hz0; have := relDeg_pos_of_ne_zero hzL hz0; nlinarith
  · rw [defect_fourSet_eq_sum_card_fiber_sub_one a b D h, tripleFibers_def,
      card_constSubsets_eq_sum_choose (by decide : 1 ≤ 3), collisionEdges_def,
      card_constSubsets_eq_sum_choose (by decide : 1 ≤ 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; have := hfib s
    interval_cases (repFiber h v s).card <;> rfl

private lemma inf'_triple (a b c : Fin 4 → ℤ) (i : Fin 4) :
    ({a, b, c} : Finset (Fin 4 → ℤ)).inf' ⟨a, by simp⟩ (fun s ↦ s i) =
      min (a i) (min (b i) (c i)) :=
  le_antisymm (le_min (Finset.inf'_le _ (by simp))
    (le_min (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp))))
    (Finset.le_inf' ⟨a, by simp⟩ _ fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl <;>
        first | exact min_le_left _ _ | exact min_le_of_right_le (min_le_left _ _) |
          exact min_le_of_right_le (min_le_right _ _))

/-- Triangle height sum identity: for zero-sum vectors `u, v : Fin 4 → ℤ`,
`transHeight {0, u, v} + transHeight {0, -u, -v} = relDeg u + relDeg v + relDeg (u - v)`. -/
theorem triangle_height_sum {u v : Fin 4 → ℤ} (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    transHeight {0, u, v} + transHeight {0, -u, -v} =
      (relDeg u : ℤ) + (relDeg v : ℤ) + (relDeg (u - v) : ℤ) := by
  rw [transHeight_of_nonempty ⟨0, by simp⟩, transHeight_of_nonempty ⟨0, by simp⟩]
  simp_rw [inf'_triple, Pi.zero_apply, Pi.neg_apply]
  have h2u : (2 : ℤ) * (relDeg u : ℤ) = ∑ i, ((u i).natAbs : ℤ) := by
    exact_mod_cast two_mul_relDeg_eq_sum_natAbs hu
  have h2v : (2 : ℤ) * (relDeg v : ℤ) = ∑ i, ((v i).natAbs : ℤ) := by
    exact_mod_cast two_mul_relDeg_eq_sum_natAbs hv
  have h2uv : (2 : ℤ) * (relDeg (u - v) : ℤ) = ∑ i, (((u - v) i).natAbs : ℤ) := by
    exact_mod_cast two_mul_relDeg_eq_sum_natAbs
      (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, hu, hv, sub_zero])
  have hsum_all : (2 : ℤ) * (-∑ i, min 0 (min (u i) (v i)) + -∑ i, min 0 (min (-u i) (-v i))) =
      (2 : ℤ) * ((relDeg u : ℤ) + (relDeg v : ℤ) + (relDeg (u - v) : ℤ)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_congr rfl (fun i _ ↦ by simp only [Pi.sub_apply]; omega :
        ∀ i ∈ Finset.univ, (2 : ℤ) * (-min 0 (min (u i) (v i)) + -min 0 (min (-u i) (-v i))) =
          ((u i).natAbs : ℤ) + ((v i).natAbs : ℤ) + (((u - v) i).natAbs : ℤ)),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← h2u, ← h2v, ← h2uv]; ring
  omega

private lemma image_padTri_eq {u v t₀ : Fin 4 → ℤ} {base : (Fin 4 → ℤ) → (Fin 4 → ℕ)}
    {γ : Fin 4 → ℕ} (hγ : ∀ s ∈ ({0, u, v} : Finset (Fin 4 → ℤ)),
      ∀ i, ((γ i + base s i : ℕ) : ℤ) = t₀ i + s i) :
    ({fun i ↦ γ i + base 0 i, fun i ↦ γ i + base u i, fun i ↦ γ i + base v i} :
      Finset (Fin 4 → ℕ)).image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) =
      ({0, u, v} : Finset (Fin 4 → ℤ)).image (t₀ + ·) := by
  ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro ⟨t, rfl | rfl | rfl, rfl⟩
    · exact ⟨0, Or.inl rfl, funext fun i ↦ by simp [hγ 0 (by simp) i]⟩
    · exact ⟨u, Or.inr (Or.inl rfl), funext fun i ↦ by simp [hγ u (by simp) i]⟩
    · exact ⟨v, Or.inr (Or.inr rfl), funext fun i ↦ by simp [hγ v (by simp) i]⟩
  · rintro ⟨s, hs | hs | hs, rfl⟩
    · rw [hs]; exact ⟨_, Or.inl rfl, funext fun i ↦ by simp [hγ 0 (by simp) i]⟩
    · rw [hs]; exact ⟨_, Or.inr (Or.inl rfl), funext fun i ↦ by simp [hγ u (by simp) i]⟩
    · rw [hs]; exact ⟨_, Or.inr (Or.inr rfl), funext fun i ↦ by simp [hγ v (by simp) i]⟩

private lemma inj_padTri_aux {u v : Fin 4 → ℤ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) {a b : Fin 4 → ℤ}
    (heq : ({a, a + u, a + v} : Finset (Fin 4 → ℤ)) = {b, b + u, b + v}) : a = b := by
  have hmem : ∀ x ∈ ({a, a + u, a + v} : Finset (Fin 4 → ℤ)), x = b ∨ x = b + u ∨ x = b + v :=
    fun x hx ↦ by rw [heq] at hx; simpa using hx
  have ha := hmem a (by simp); have hau := hmem (a + u) (by simp)
  have hav := hmem (a + v) (by simp); rcases ha with rfl | h0 | h0
  · rfl
  · exfalso; rw [h0] at hau hav; rcases hau with h1 | h1 | h1
    · exact hu0 (funext fun i ↦ by
        have hi := congrFun h1 i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; omega)
    · exact hu0 (funext fun i ↦ by
        have hi := congrFun h1 i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; omega)
    · rcases hav with h2 | h2 | h2 <;> apply hu0 <;> ext i <;>
        have hi1 := congrFun h1 i <;> have hi2 := congrFun h2 i <;>
        simp only [Pi.add_apply, Pi.zero_apply] at hi1 hi2 ⊢ <;> omega
  · exfalso; rw [h0] at hau hav; rcases hav with h1 | h1 | h1
    · exact hv0 (funext fun i ↦ by
        have hi := congrFun h1 i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; omega)
    · rcases hau with h2 | h2 | h2 <;> apply hv0 <;> ext i <;>
        have hi1 := congrFun h1 i <;> have hi2 := congrFun h2 i <;>
        simp only [Pi.add_apply, Pi.zero_apply] at hi1 hi2 ⊢ <;> omega
    · exact hv0 (funext fun i ↦ by
        have hi := congrFun h1 i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; omega)

/-- Triple fiber count for a fixed triangle orientation `{0, u, v}`: if `u, v ∈ relLattice w` are
nonzero and distinct with `H = (transHeight {0, u, v}).toNat ≤ h`, then the number of triple
fibers in `tripleFibers h w` that are translates of `{0, u, v}` equals `multisetCount (h - H)`. -/
theorem card_tripleFibers_translate_eq {h : ℕ} {w u v : Fin 4 → ℤ}
    (huL : u ∈ relLattice w) (hvL : v ∈ relLattice w) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (huv : u ≠ v) (hH : (transHeight {0, u, v}).toNat ≤ h) :
    (@Finset.filter (Finset (Fin 4 → ℕ)) (fun T ↦ ∃ t₀ : Fin 4 → ℤ,
        T.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) =
          ({0, u, v} : Finset (Fin 4 → ℤ)).image (t₀ + ·))
      (Classical.decPred _) (tripleFibers h w)).card =
      multisetCount (h - (transHeight {0, u, v}).toNat) := by
  let S : Finset (Fin 4 → ℤ) := {0, u, v}; have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have hsumS : ∀ s ∈ S, ∑ i, s i = 0 := fun s hs ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;>
      first | simp | exact (mem_relLattice_iff.mp huL).1 | exact (mem_relLattice_iff.mp hvL).1
  let H : ℕ := (transHeight S).toNat; let m : Fin 4 → ℤ := fun i ↦ S.inf' hS (fun s ↦ s i)
  have hH_cast : (H : ℤ) = transHeight S := Int.toNat_of_nonneg (transHeight_nonneg hS hsumS)
  have hm_sum : -∑ i, m i = (H : ℤ) := by rw [hH_cast, transHeight_of_nonempty hS]
  let base : (Fin 4 → ℤ) → (Fin 4 → ℕ) := fun s i ↦ (s i - m i).toNat
  have hbase_cast : ∀ s ∈ S, ∀ i, (base s i : ℤ) = s i - m i := fun s hs i ↦
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le (fun u ↦ u i) hs))
  have hbase_sum : ∀ s ∈ S, ∑ i, base s i = H := fun s hs ↦ by exact_mod_cast (by
    rw [Nat.cast_sum]; simp_rw [hbase_cast s hs, Finset.sum_sub_distrib, hsumS s hs, zero_sub]
    exact hm_sum : ((∑ i, base s i : ℕ) : ℤ) = (H : ℤ))
  have hbase_ne : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → ∀ γ : Fin 4 → ℕ,
      (fun i ↦ γ i + base s₁ i) ≠ (fun i ↦ γ i + base s₂ i) := fun s₁ hs₁ s₂ hs₂ hne γ heq ↦
    hne (funext fun i ↦ by
      have hi : ((γ i + base s₁ i : ℕ) : ℤ) = ((γ i + base s₂ i : ℕ) : ℤ) :=
        congrArg (Nat.cast : ℕ → ℤ) (congrFun heq i)
      simp only [Nat.cast_add, hbase_cast s₁ hs₁ i, hbase_cast s₂ hs₂ i] at hi; omega)
  let padTri : (Fin 4 → ℕ) → Finset (Fin 4 → ℕ) := fun γ ↦
    {fun i ↦ γ i + base 0 i, fun i ↦ γ i + base u i, fun i ↦ γ i + base v i}
  have hp_cast : ∀ γ : Fin 4 → ℕ, ∀ s ∈ S, ∀ i,
      ((γ i + base s i : ℕ) : ℤ) = (γ i : ℤ) - m i + s i :=
    fun γ s hs i ↦ by simp [hbase_cast s hs i]; ring
  have hinj : Set.InjOn padTri (repSimplex (h - H) : Set (Fin 4 → ℕ)) := fun γ₁ _ γ₂ _ heq ↦ by
    have himg12 := congrArg (Finset.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ))) heq
    have hset : ∀ t₀ : Fin 4 → ℤ, ({0, u, v} : Finset (Fin 4 → ℤ)).image (t₀ + ·) =
      {t₀, t₀ + u, t₀ + v} := fun t₀ ↦ by ext x; simp [eq_comm]
    rw [image_padTri_eq (hp_cast γ₁), image_padTri_eq (hp_cast γ₂), hset, hset] at himg12
    have hab := inj_padTri_aux hu0 hv0 himg12; ext i; have hi := congrFun hab i; omega
  have himg : (repSimplex (h - H)).image padTri = @Finset.filter (Finset (Fin 4 → ℕ))
      (fun T ↦ ∃ t₀ : Fin 4 → ℤ, T.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) =
        ({0, u, v} : Finset (Fin 4 → ℤ)).image (t₀ + ·))
      (Classical.decPred _) (tripleFibers h w) := by
    ext T; rw [Finset.mem_image, @Finset.mem_filter _ _ (Classical.decPred _), mem_tripleFibers]
    refine ⟨fun ⟨γ, hγ, hT⟩ ↦ ?_, fun ⟨⟨hTsub, _, _⟩, t₀, himgT⟩ ↦ ?_⟩
    · subst hT
      have heval_s : ∀ s ∈ S, s ∈ relLattice w →
          repEval w (fun i ↦ γ i + base s i) = repEval w (fun i ↦ γ i + base 0 i) :=
        fun s hs hsL ↦ sub_eq_zero.mp (by
          rw [repEval_sub_eq]
          have hsum_eq : ∑ i, (((γ i + base s i : ℕ) : ℤ) - ((γ i + base 0 i : ℕ) : ℤ)) * w i =
              ∑ i, s i * w i := Finset.sum_congr rfl fun i _ ↦ by
            have h1 := hp_cast γ s hs i; have h2 := hp_cast γ 0 (by simp [S]) i
            simp only [Pi.zero_apply] at h2; rw [h1, h2]; ring
          exact hsum_eq.trans (mem_relLattice_iff.mp hsL).2)
      have hall : ∀ z ∈ padTri γ, repEval w z = repEval w (fun i ↦ γ i + base 0 i) := fun z hz ↦ by
        simp only [padTri, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;>
          first | rfl | exact heval_s u (by simp [S]) huL | exact heval_s v (by simp [S]) hvL
      refine ⟨⟨fun x hx ↦ ?_, ?_, fun x hx y hy ↦ (hall x hx).trans (hall y hy).symm⟩,
        ⟨fun i ↦ (γ i : ℤ) - m i, image_padTri_eq (hp_cast γ)⟩⟩
      · simp only [padTri, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact mem_repSimplex.mpr (by
          rw [Finset.sum_add_distrib, mem_repSimplex.mp hγ, hbase_sum _ (by simp [S]),
            Nat.sub_add_cancel hH])
      · rw [Finset.card_insert_of_notMem (by simp [hbase_ne 0 (by simp [S]) u (by simp [S])
            hu0.symm γ, hbase_ne 0 (by simp [S]) v (by simp [S]) hv0.symm γ]),
          Finset.card_insert_of_notMem (by simp [hbase_ne u (by simp [S]) v (by simp [S]) huv γ]),
          Finset.card_singleton]
    · have hnonneg : ∀ i, 0 ≤ t₀ i + m i := fun i ↦ by
        have hle_m : -t₀ i ≤ S.inf' hS (fun s ↦ s i) := Finset.le_inf' hS _ fun s hs ↦ by
          obtain ⟨t, _, ht_eq⟩ := Finset.mem_image.mp (himgT ▸ Finset.mem_image_of_mem _ hs)
          have hi : (t i : ℤ) = t₀ i + s i := congrFun ht_eq i; omega
        dsimp only [m]; omega
      let γ : Fin 4 → ℕ := fun i ↦ (t₀ i + m i).toNat
      have hγ_cast : ∀ i, (γ i : ℤ) = t₀ i + m i := fun i ↦ Int.toNat_of_nonneg (hnonneg i)
      have hsum_t₀ : ∑ i, t₀ i = (h : ℤ) := by
        obtain ⟨t, htT, ht_eq⟩ := Finset.mem_image.mp
          (himgT ▸ Finset.mem_image_of_mem _ (Finset.mem_insert_self 0 {u, v}))
        exact (Finset.sum_congr rfl fun i _ ↦ by simpa using (congrFun ht_eq i).symm).trans
          (by exact_mod_cast mem_repSimplex.mp (hTsub htT))
      have hHh : H ≤ h := hH
      refine ⟨γ, mem_repSimplex.mpr (by exact_mod_cast (by
        rw [Nat.cast_sum]; simp_rw [hγ_cast, Finset.sum_add_distrib, hsum_t₀,
          show ∑ i, m i = -(H : ℤ) from by omega]
        omega : ((∑ i, γ i : ℕ) : ℤ) = (h : ℤ) - (H : ℤ))), Finset.image_injective
        (fun t₁ t₂ h12 ↦ funext fun i ↦ Int.natCast_inj.mp (congrFun h12 i)) ?_⟩
      rw [himgT]; exact image_padTri_eq (fun s hs i ↦ by
        rw [Nat.cast_add, hγ_cast i, hbase_cast s hs i]; ring)
  rw [← himg, Finset.card_image_of_injOn hinj, card_repSimplex]

private lemma exists_unique_pos_of_sum_eq_one {f : Fin 4 → ℕ} (hf : ∑ i, f i = 1) :
    ∃ i₀ : Fin 4, f i₀ = 1 ∧ ∀ j, j ≠ i₀ → f j = 0 := by
  have hlt : ∀ i, f i ≤ 1 := fun i ↦
    (Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hf
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, f i₀ = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i, f i = 0 := Finset.sum_eq_zero fun i _ ↦ by have := hlt i; have := hall i; omega
    omega
  exact ⟨i₀, hi₀, fun j hj ↦ by
    have := Finset.add_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i₀) (Finset.mem_univ j) hj.symm
    omega⟩

private lemma two_le_relDeg_of_fourVec {a b D : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    {z : Fin 4 → ℤ} (hzL : z ∈ relLattice (fourVec a b D)) (hz0 : z ≠ 0) : 2 ≤ relDeg z := by
  have := relDeg_pos_of_ne_zero hzL hz0; by_contra hlt; have hdeg1 : relDeg z = 1 := by omega
  obtain ⟨i₁, hi₁, hpos0⟩ := exists_unique_pos_of_sum_eq_one hdeg1
  obtain ⟨i₀, hi₀, hneg0⟩ := exists_unique_pos_of_sum_eq_one
    ((sum_negPart_eq_relDeg (mem_relLattice_iff.mp hzL).1).trans hdeg1)
  have hdot : ∑ i, z i * fourVec a b D i = fourVec a b D i₁ - fourVec a b D i₀ := by
    simp_rw [show ∀ i : Fin 4, z i * fourVec a b D i = (posPart z i : ℤ) * fourVec a b D i -
      (negPart z i : ℤ) * fourVec a b D i from fun i ↦ by rw [← posPart_sub_negPart z i]; ring,
      Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i₁ (fun j _ hj ↦ by simp [hpos0 j hj]) (by simp), hi₁,
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hneg0 j hj]) (by simp), hi₀,
      Nat.cast_one, one_mul, one_mul]
  rw [(mem_relLattice_iff.mp hzL).2, eq_comm, sub_eq_zero] at hdot
  have hval : ∀ i : Fin 4, fourVec a b D i =
      if i = 0 then 0 else if i = 1 then a else if i = 2 then b else D := fun i ↦ by
    fin_cases i <;> simp [fourVec_zero, fourVec_one, fourVec_two, fourVec_three]
  obtain rfl : i₁ = i₀ := by
    rw [hval i₁, hval i₀] at hdot; fin_cases i₁ <;> fin_cases i₀ <;> simp at hdot ⊢ <;> omega
  apply hz0; ext j; by_cases hj : j = i₁
  · rw [hj, ← posPart_sub_negPart z i₁, hi₁, hi₀, sub_self, Pi.zero_apply]
  · rw [← posPart_sub_negPart z j, hpos0 j hj, hneg0 j hj, Nat.cast_zero, sub_self, Pi.zero_apply]

private lemma posPart_le_of_sub_eq_mul (a b : ℕ) {k z : ℤ} (hk : 1 ≤ k)
    (hdiff : (b : ℤ) - (a : ℤ) = k * z) : z.toNat ≤ b := by
  rcases le_or_gt 0 z with hz | hz
  · have : z ≤ k * z := by nlinarith
    omega
  · omega

/-- Rank-zero and rank-one cardinality formulas for `fourSet a b D` (`0 < a < b < D`). -/
theorem rank_le_one_card {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D) :
    (activeRank h (fourVec a b D) = 0 → (h • fourSet a b D).card = multisetCount h) ∧
    (activeRank h (fourVec a b D) = 1 → ∃ r : ℕ, 2 ≤ r ∧ r ≤ h ∧
        (h • fourSet a b D).card = multisetCount h - multisetCount (h - r)) := by
  let v := fourVec a b D; refine ⟨fun hrank0 ↦ ?_, fun hrank1 ↦ ?_⟩
  · have hempty := (activeRank_eq_zero_iff h v).mp hrank0
    rw [card_nsmul_fourSet_eq_card_image a b D h, Finset.card_image_of_injOn ?_,
      card_repSimplex]
    intro t₁ ht₁ t₂ ht₂ heval; by_contra hne; have hmem := mem_activeRelFinset_of_repFiber
      (mem_repFiber.mpr ⟨ht₁, rfl⟩) (mem_repFiber.mpr ⟨ht₂, heval.symm⟩) hne
    rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
  · obtain ⟨z, hz, hgen⟩ := (activeRank_eq_one_iff h v).mp hrank1
    obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
    refine ⟨relDeg z, two_le_relDeg_of_fourVec ha hab hbD hzL hz0, hdeg, ?_⟩
    obtain ⟨hhead_card, himg_eq⟩ := chainHeads_spec hz
    let Uhead := (repSimplex h).filter (fun t ↦ ¬ ∀ i, posPart z i ≤ t i)
    have hinj : Set.InjOn (repEval v) (Uhead : Set (Fin 4 → ℕ)) := fun t₁ ht₁ t₂ ht₂ heval ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂; by_contra hne
      obtain ⟨k, hk⟩ := hgen _ (mem_activeRelFinset_of_repFiber
        (mem_repFiber.mpr ⟨ht₁.1, rfl⟩) (mem_repFiber.mpr ⟨ht₂.1, heval.symm⟩) hne)
      have hk0 : k ≠ 0 := fun h0 ↦ hne (funext fun i ↦ by
        have hi := congrFun hk i; simp [h0] at hi; omega)
      rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
      · exact ht₁.2 fun i ↦ posPart_le_of_sub_eq_mul (t₂ i) (t₁ i) (by omega : 1 ≤ -k)
          (by have hi := congrFun hk i; simp only [Pi.smul_apply, smul_eq_mul] at hi; linarith)
      · exact ht₂.2 fun i ↦ posPart_le_of_sub_eq_mul (t₁ i) (t₂ i) hk_pos (congrFun hk i)
    rw [card_nsmul_fourSet_eq_card_image a b D h, himg_eq]
    exact (Finset.card_image_of_injOn hinj).trans hhead_card
end FiberToolsAndRankOne
end Papers.arxiv_2610_02216
end
