module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import Papers.arxiv_2606_21363.PolytopeAsymptotics
public import Papers.arxiv_2606_21363.SimplexHalfspaceVolume
public import Papers.arxiv_2606_21363.VarsiAlgorithm
public import Papers.arxiv_2606_21363.ZombiePolytope

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The 5-Atom, 19-Bond Molecular Valence Schema

Concrete specialization of `ValenceSchema` to the molecular graph assembly system with `5` atom
types (`C, N, O, S, Cl` of valences `4, 3, 2, 2, 1`) and `19` bond types for `arXiv:2606.21363v3`,
proved under standard Lean axioms.

## Main declarations

* `molecularDemandList`, `molecularDemandRows`, `molecularSchema`: the `5 × 19` molecular valence
  schema.
* `molecularCoeffRatList`, `molecularSchema_linearCoeffRat_eq`,
  `molecularSchema_linearCoeffRat_ofFn`, `ncard_efficient_molecularSchema`,
  `ncard_neutral_molecularSchema`, `ncard_zombieGenerator_molecularSchema`,
  `molecularSchema_linearCoeffRat_le_one`, `molecularSchema_linearCoeffRat_eq_one_iff`: exact
  rational linear coefficients, `7 / 3 / 9` block partition, and maximality at `O=S` and `S=S`.
* `allCC_isValenceFeasible`, `keteneGraph`, `keteneComp`, `keteneGraph_connected`,
  `keteneComp_isValenceFeasible`, `soDouble_isZombie`: infinite pure `C-C` feasibility family,
  connected weighted-multigraph realization of `C-C=O`, and concrete zombie witness.
* `weight12`, `padMod`, `resPenalty`, `isValenceFeasible_molecularSchema_iff`: exact mod-12
  ceiling characterization of `IsValenceFeasible molecularSchema`.
* `zombie_fraction_molecularSchema_tendsto`, `asymptoticZombieFraction_molecularSchema_pos`,
  `asymptoticZombieFraction_molecularSchema_eq`, `asymptoticZombieFraction_molecularSchema_bounds`,
  `asymptoticZombieFraction_molecularSchema_lt_one`: convergence, exact rational asymptotic
  molecular zombie fraction `1045775949940091 / 1111446023688000` (`≈ 0.9409147`), strict
  two-sided bounds `(0.9409, 0.9410)`, and strict interior bounds `0 < z_∞ < 1`.

## Source correspondence (`zombie_compositions_arxiv.tex`)

* Corollary 13, Table 1, Table 2:
  `molecularSchema`, `molecularSchema_linearCoeffRat_ofFn`, `ncard_efficient_molecularSchema`,
  `ncard_neutral_molecularSchema`, `ncard_zombieGenerator_molecularSchema`,
  `molecularSchema_linearCoeffRat_eq_one_iff`, `zombie_fraction_molecularSchema_tendsto`,
  `asymptoticZombieFraction_molecularSchema_pos`, `asymptoticZombieFraction_molecularSchema_eq`,
  `asymptoticZombieFraction_molecularSchema_bounds`.
* Remark 7: `allCC_isValenceFeasible`, `keteneComp_isValenceFeasible`,
  `asymptoticZombieFraction_molecularSchema_lt_one`.
* Proposition 11: `isValenceFeasible_molecularSchema_iff`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Graph Topology

namespace Papers.arxiv_2606_21363

/-! ### Section 1: Molecular Demand Matrix and Valence Schema -/

section SchemaDefs

/-- Row-wise 1D degree-demand list for atom type `t : Fin 5` across the `19` bond types
(`C-C, C-N, N-N, C-O, C-S, N-O, N-S, C=C, O-S, S-S, C=N, C-Cl, N=N, C≡C, C=O, C=S, N=O, O=S, S=S`).
-/
def molecularDemandList (t : Fin 5) : List ℕ :=
  match t.1 with
  | 0 => [2, 1, 0, 1, 1, 0, 0, 4, 0, 0, 2, 1, 0, 6, 2, 2, 0, 0, 0]
  | 1 => [0, 1, 2, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 0, 0, 0, 2, 0, 0]
  | 2 => [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0]
  | 3 => [0, 0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 4]
  | _ => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

/-- Definitional unfolding of `molecularDemandList`. -/
theorem molecularDemandList_def (t : Fin 5) :
    molecularDemandList t =
      match t.1 with
      | 0 => [2, 1, 0, 1, 1, 0, 0, 4, 0, 0, 2, 1, 0, 6, 2, 2, 0, 0, 0]
      | 1 => [0, 1, 2, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 0, 0, 0, 2, 0, 0]
      | 2 => [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0]
      | 3 => [0, 0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 4]
      | _ => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] := rfl

/-- Entry `(t, i)` of the molecular degree-demand matrix indexed cleanly from 1D lists. -/
def molecularDemandRows (t : Fin 5) (i : Fin 19) : ℕ :=
  (molecularDemandList t).getD i.1 0

/-- Definitional unfolding of `molecularDemandRows`. -/
@[simp] theorem molecularDemandRows_apply (t : Fin 5) (i : Fin 19) :
    molecularDemandRows t i = (molecularDemandList t).getD i.1 0 := rfl

/-- The `5`-atom, `19`-bond molecular valence schema with atom valences `[4, 3, 2, 2, 1]`
for `C, N, O, S, Cl`. -/
def molecularSchema : ValenceSchema 5 19 where
  valence := ![4, 3, 2, 2, 1]
  valence_pos := by decide
  demandMat := Matrix.of molecularDemandRows

/-- Unfolding of `molecularSchema.valence`. -/
@[simp] theorem molecularSchema_valence (t : Fin 5) :
    molecularSchema.valence t = ![4, 3, 2, 2, 1] t := rfl

/-- Unfolding of `molecularSchema.demandMat`. -/
@[simp] theorem molecularSchema_demandMat (t : Fin 5) (i : Fin 19) :
    molecularSchema.demandMat t i = molecularDemandRows t i := rfl

end SchemaDefs

/-! ### Section 2: Exact Linear Coefficients and Efficient/Neutral/Zombie Partition -/

section Coefficients

/-- Exact rational linear zombie-generator coefficients across the `19` bond types. -/
def molecularCoeffRatList : List ℚ :=
  [-1 / 2, -5 / 12, -1 / 3, -1 / 4, -1 / 4, -1 / 6, -1 / 6,
    0, 0, 0,
    1 / 6, 1 / 4, 1 / 3, 1 / 2, 1 / 2, 1 / 2, 2 / 3, 1, 1]

/-- Definitional unfolding of `molecularCoeffRatList`. -/
theorem molecularCoeffRatList_def :
    molecularCoeffRatList =
      [-1 / 2, -5 / 12, -1 / 3, -1 / 4, -1 / 4, -1 / 6, -1 / 6,
        0, 0, 0,
        1 / 6, 1 / 4, 1 / 3, 1 / 2, 1 / 2, 1 / 2, 2 / 3, 1, 1] := rfl

/-- Every bond type `i : Fin 19` has exact rational coefficient given by `molecularCoeffRatList`. -/
theorem molecularSchema_linearCoeffRat_eq (i : Fin 19) :
    linearCoeffRat molecularSchema i = molecularCoeffRatList.getD i.1 0 := by
  fin_cases i <;>
    norm_num [linearCoeffRat_def, molecularCoeffRatList, molecularDemandRows, molecularDemandList,
      Fin.sum_univ_five]

/-- Full list of exact rational linear coefficients for `molecularSchema`. -/
theorem molecularSchema_linearCoeffRat_ofFn :
    List.ofFn (linearCoeffRat molecularSchema) = molecularCoeffRatList := by
  refine List.ext_getElem (by simp [molecularCoeffRatList]) fun n hn1 hn2 ↦ ?_
  have hn : n < 19 := by simpa using hn1
  rw [List.getElem_ofFn, molecularSchema_linearCoeffRat_eq ⟨n, hn⟩, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hn2]; rfl

/-- Bond `i` is efficient (`c_i < 0`) iff `i.1 < 7` (`C-C` through `N-S`). -/
theorem isEfficientBlock_molecularSchema_iff (i : Fin 19) :
    IsEfficientBlock molecularSchema i ↔ i.1 < 7 := by
  rw [isEfficientBlock_iff_rat, molecularSchema_linearCoeffRat_eq]
  fin_cases i <;> norm_num [molecularCoeffRatList]

/-- Bond `i` is neutral (`c_i = 0`) iff `7 ≤ i.1 ∧ i.1 < 10` (`C=C`, `O-S`, `S-S`). -/
theorem isNeutralBlock_molecularSchema_iff (i : Fin 19) :
    IsNeutralBlock molecularSchema i ↔ 7 ≤ i.1 ∧ i.1 < 10 := by
  rw [isNeutralBlock_def, ← linearCoeffRat_cast]
  have hcast : ((linearCoeffRat molecularSchema i : ℝ) = 0) ↔
      linearCoeffRat molecularSchema i = 0 := by exact_mod_cast Iff.rfl
  rw [hcast, molecularSchema_linearCoeffRat_eq]
  fin_cases i <;> norm_num [molecularCoeffRatList]

/-- Bond `i` is a zombie generator (`c_i > 0`) iff `10 ≤ i.1` (`C=N` through `S=S`). -/
theorem isZombieGenerator_molecularSchema_iff (i : Fin 19) :
    IsZombieGenerator molecularSchema i ↔ 10 ≤ i.1 := by
  rw [isZombieGenerator_iff_rat, molecularSchema_linearCoeffRat_eq]
  fin_cases i <;> norm_num [molecularCoeffRatList]

/-- Exactly `7` of the `19` molecular bond types are efficient (`c_i < 0`). -/
theorem ncard_efficient_molecularSchema :
    {i : Fin 19 | IsEfficientBlock molecularSchema i}.ncard = 7 := by
  rw [show {i : Fin 19 | IsEfficientBlock molecularSchema i} =
      ((Finset.univ.filter fun i : Fin 19 ↦ i.1 < 7 : Finset (Fin 19)) : Set (Fin 19)) from
    Set.ext fun i ↦ by simp [isEfficientBlock_molecularSchema_iff], Set.ncard_coe_finset]
  decide

/-- Exactly `3` of the `19` molecular bond types are neutral (`c_i = 0`). -/
theorem ncard_neutral_molecularSchema :
    {i : Fin 19 | IsNeutralBlock molecularSchema i}.ncard = 3 := by
  rw [show {i : Fin 19 | IsNeutralBlock molecularSchema i} =
      ((Finset.univ.filter fun i : Fin 19 ↦ 7 ≤ i.1 ∧ i.1 < 10 : Finset (Fin 19)) :
        Set (Fin 19)) from
    Set.ext fun i ↦ by simp [isNeutralBlock_molecularSchema_iff], Set.ncard_coe_finset]
  decide

/-- Exactly `9` of the `19` molecular bond types are zombie generators (`c_i > 0`). -/
theorem ncard_zombieGenerator_molecularSchema :
    {i : Fin 19 | IsZombieGenerator molecularSchema i}.ncard = 9 := by
  rw [show {i : Fin 19 | IsZombieGenerator molecularSchema i} =
      ((Finset.univ.filter fun i : Fin 19 ↦ 10 ≤ i.1 : Finset (Fin 19)) : Set (Fin 19)) from
    Set.ext fun i ↦ by simp [isZombieGenerator_molecularSchema_iff], Set.ncard_coe_finset]
  decide

/-- Rational `Finset.card` verification of the `7` efficient bond types. -/
theorem card_efficient_rat_molecularSchema :
    (Finset.univ.filter fun i : Fin 19 ↦ linearCoeffRat molecularSchema i < 0).card = 7 := by
  rw [show (Finset.univ.filter fun i : Fin 19 ↦ linearCoeffRat molecularSchema i < 0) =
      Finset.univ.filter fun i : Fin 19 ↦ i.1 < 7 from
    Finset.ext fun i ↦ by simp [← isEfficientBlock_iff_rat, isEfficientBlock_molecularSchema_iff]]
  decide

/-- Rational `Finset.card` verification of the `3` neutral bond types. -/
theorem card_neutral_rat_molecularSchema :
    (Finset.univ.filter fun i : Fin 19 ↦ linearCoeffRat molecularSchema i = 0).card = 3 := by
  have h0 (i : Fin 19) :
      linearCoeffRat molecularSchema i = 0 ↔ IsNeutralBlock molecularSchema i := by
    rw [isNeutralBlock_def, ← linearCoeffRat_cast]; exact_mod_cast Iff.rfl
  rw [show (Finset.univ.filter fun i : Fin 19 ↦ linearCoeffRat molecularSchema i = 0) =
      Finset.univ.filter fun i : Fin 19 ↦ 7 ≤ i.1 ∧ i.1 < 10 from
    Finset.ext fun i ↦ by simp [h0, isNeutralBlock_molecularSchema_iff]]
  decide

/-- Rational `Finset.card` verification of the `9` zombie-generator bond types. -/
theorem card_zombieGenerator_rat_molecularSchema :
    (Finset.univ.filter fun i : Fin 19 ↦ 0 < linearCoeffRat molecularSchema i).card = 9 := by
  rw [show (Finset.univ.filter fun i : Fin 19 ↦ 0 < linearCoeffRat molecularSchema i) =
      Finset.univ.filter fun i : Fin 19 ↦ 10 ≤ i.1 from
    Finset.ext fun i ↦ by simp [← isZombieGenerator_iff_rat, isZombieGenerator_molecularSchema_iff]]
  decide

/-- The `O=S` double bond (index `17`) has linear coefficient `1`. -/
theorem molecularSchema_linearCoeffRat_17 : linearCoeffRat molecularSchema 17 = 1 := by
  rw [molecularSchema_linearCoeffRat_eq]; norm_num [molecularCoeffRatList]

/-- The `S=S` double bond (index `18`) has linear coefficient `1`. -/
theorem molecularSchema_linearCoeffRat_18 : linearCoeffRat molecularSchema 18 = 1 := by
  rw [molecularSchema_linearCoeffRat_eq]; norm_num [molecularCoeffRatList]

/-- Every molecular bond type has `linearCoeffRat ≤ 1`. -/
theorem molecularSchema_linearCoeffRat_le_one (i : Fin 19) :
    linearCoeffRat molecularSchema i ≤ 1 := by
  rw [molecularSchema_linearCoeffRat_eq]
  fin_cases i <;> norm_num [molecularCoeffRatList]

/-- Every molecular bond type has `linearCoeff ≤ 1`. -/
theorem molecularSchema_linearCoeff_le_one (i : Fin 19) :
    linearCoeff molecularSchema i ≤ 1 := by
  rw [← linearCoeffRat_cast]
  exact_mod_cast molecularSchema_linearCoeffRat_le_one i

/-- `O=S` (`17`) and `S=S` (`18`) are precisely the molecular bond types maximizing
`linearCoeffRat` at `1`. -/
theorem molecularSchema_linearCoeffRat_eq_one_iff (i : Fin 19) :
    linearCoeffRat molecularSchema i = 1 ↔ i = 17 ∨ i = 18 := by
  rw [molecularSchema_linearCoeffRat_eq]
  fin_cases i <;> norm_num [molecularCoeffRatList]

end Coefficients

/-! ### Section 3: Feasibility Witnesses and Connected Weighted-Multigraph Realization -/

section Witnesses

/-- Pure `C-C` single-bond chains `Pi.single 0 S` are valence-feasible for every size `S : ℕ`. -/
theorem allCC_isValenceFeasible (S : ℕ) :
    IsValenceFeasible molecularSchema (Pi.single 0 S) := by
  rw [isValenceFeasible_def]
  have hsum : ∑ i : Fin 19, (Pi.single 0 S : Fin 19 → ℕ) i = S := by simp
  have hdem : ∀ t : Fin 5, degreeDemand molecularSchema (Pi.single 0 S) t =
      if t = 0 then 2 * S else 0 := fun t ↦ by
    rw [degreeDemand_apply, Finset.sum_eq_single 0]
    · fin_cases t <;> simp [molecularDemandRows, molecularDemandList]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  rw [hsum, Fin.sum_univ_five]
  simp only [hdem, ↓reduceIte, Fin.reduceEq, molecularSchema_valence, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hc0 : ceilDiv (2 * S) 4 ≤ S + 1 := (ceilDiv_le_iff (by norm_num)).mpr (by omega)
  have hz3 : ceilDiv 0 3 = 0 := (ceilDiv_eq_zero_iff (by norm_num)).mpr rfl
  have hz2 : ceilDiv 0 2 = 0 := (ceilDiv_eq_zero_iff (by norm_num)).mpr rfl
  have hz1 : ceilDiv 0 1 = 0 := (ceilDiv_eq_zero_iff (by norm_num)).mpr rfl
  rw [hz3, hz2, hz1]; omega

/-- Two `O=S` double bonds (`Pi.single 17 2`) form a zombie composition (`4 > 2 + 1`). -/
theorem soDouble_isZombie : IsZombie molecularSchema (Pi.single 17 2) := by
  rw [isZombie_iff_not_isValenceFeasible, isValenceFeasible_def]
  decide

/-- Concrete 3-vertex connected multigraph modeling the `C-C=O` skeleton (`0-C`, `1-C`, `2-O`)
with two edges (`0` for `C-C` linking `0` and `1`, `1` for `C=O` linking `1` and `2`). -/
def keteneGraph : Graph (Fin 3) (Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    (e = 0 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
    (e = 1 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h1 h2
    rcases h1 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases h2 with ⟨h0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      simp_all
  edge_mem_iff_exists_isLink := by
    intro e
    fin_cases e
    · simp only [Set.mem_univ, true_iff]; exact ⟨0, 1, .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
    · simp only [Set.mem_univ, true_iff]; exact ⟨1, 2, .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

/-- Composition vector `![1, 0, ..., 1, ...]` with one `C-C` bond (`0`) and one `C=O` bond (`14`).
-/
def keteneComp : Fin 19 → ℕ :=
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]

/-- Definitional unfolding of `keteneComp`. -/
@[simp] theorem keteneComp_apply (i : Fin 19) :
    keteneComp i = ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] i := rfl

/-- `keteneGraph` is a connected multigraph on `3` vertices. -/
theorem keteneGraph_connected : keteneGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
  have h01 : keteneGraph.Reachable 0 1 :=
    (Graph.IsLink.toWalk (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩ : keteneGraph.IsLink 0 0 1)).reachable
      (Set.mem_univ 0)
  have h12 : keteneGraph.Reachable 1 2 :=
    (Graph.IsLink.toWalk (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩ : keteneGraph.IsLink 1 1 2)).reachable
      (Set.mem_univ 1)
  have h02 : keteneGraph.Reachable 0 2 := h01.trans h12
  fin_cases x <;> fin_cases y
  exacts [Graph.Reachable.refl (Set.mem_univ 0), h01, h02, h01.symm,
    Graph.Reachable.refl (Set.mem_univ 1), h12, h02.symm, h12.symm,
    Graph.Reachable.refl (Set.mem_univ 2)]

private lemma oriented_endpoint_sum {α β : Type*} [DecidableEq α] (G : Graph α β)
    (o : G.Orientation) (e : E(G)) (a b v : V(G)) (hab : G.IsLink e.1 a.1 b.1)
    (hne : a ≠ b) (w : ℕ) :
    (if o.head e = v then w else 0) + (if o.tail e = v then w else 0) =
      if v = a ∨ v = b then w else 0 := by
  have haux : ∀ x y : V(G), x ≠ y → o.tail e = x → o.head e = y →
      (if o.head e = v then w else 0) + (if o.tail e = v then w else 0) =
        if v = x ∨ v = y then w else 0 := by
    intro x y hxy ht hh; subst ht hh
    by_cases h1 : o.head e = v <;> by_cases h2 : o.tail e = v
    · exact absurd (h2.trans h1.symm) hxy
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  rcases (o.isLink e).eq_and_eq_or_eq_and_eq hab with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact haux a b hne (Subtype.ext ht) (Subtype.ext hh)
  · exact (haux b a hne.symm (Subtype.ext ht) (Subtype.ext hh)).trans (by simp [or_comm])

/-- `keteneComp` (`C-C` plus `C=O`) is valence-feasible, proved via weighted multigraph soundness
on `keteneGraph`. -/
theorem keteneComp_isValenceFeasible : IsValenceFeasible molecularSchema keteneComp := by
  classical
  let vtype : V(keteneGraph) → Fin 5 := fun v ↦ if v.1 = 2 then 2 else 0
  let etype : E(keteneGraph) → Fin 19 := fun e ↦ if e.1 = 0 then 0 else 14
  let w : E(keteneGraph) → ℕ := fun e ↦ if e.1 = 0 then 1 else 2
  refine isValenceFeasible_of_connected_weightedGraph molecularSchema keteneGraph
    keteneGraph_connected vtype etype w keteneComp ?_ ?_ ?_
  · intro i
    have hcard : (Finset.univ.filter fun e : E(keteneGraph) ↦ etype e = i).card =
        (Finset.univ.filter fun e : Fin 2 ↦ (if e = 0 then (0 : Fin 19) else 14) = i).card :=
      Finset.card_bij (fun e _ ↦ e.1) (fun _ he ↦ by simpa using he)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ⟨⟨e, Set.mem_univ e⟩, by simpa using he, rfl⟩)
    rw [hcard]; fin_cases i <;> decide
  · intro e u v huv t
    rcases e with ⟨e, _⟩; rcases u with ⟨u, _⟩; rcases v with ⟨v, _⟩
    have huv' : (e = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
        (e = 1 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) := huv
    simp only [vtype, etype, w, keteneGraph] at huv' ⊢
    fin_cases e <;> fin_cases u <;> fin_cases v <;> simp at huv' <;>
      fin_cases t <;> simp [molecularDemandRows, molecularDemandList]
  · intro v
    let o := Graph.Orientation.ofEdgeEnds keteneGraph
    let hequiv : Fin 2 ≃ E(keteneGraph) :=
      ⟨fun e ↦ ⟨e, Set.mem_univ e⟩, fun e ↦ e.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let v0 : V(keteneGraph) := ⟨0, Set.mem_univ 0⟩
    let v1 : V(keteneGraph) := ⟨1, Set.mem_univ 1⟩
    let v2 : V(keteneGraph) := ⟨2, Set.mem_univ 2⟩
    have h0 := oriented_endpoint_sum keteneGraph o ⟨0, Set.mem_univ 0⟩ v0 v1 v
      (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩) (by decide) (w ⟨0, Set.mem_univ 0⟩)
    have h1 := oriented_endpoint_sum keteneGraph o ⟨1, Set.mem_univ 1⟩ v1 v2 v
      (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩) (by decide) (w ⟨1, Set.mem_univ 1⟩)
    have hdeg : weightedEndpointDeg keteneGraph w v =
        (if v = v0 ∨ v = v1 then 1 else 0) + (if v = v1 ∨ v = v2 then 2 else 0) := by
      have hsum_deg : weightedEndpointDeg keteneGraph w v =
          ∑ e : E(keteneGraph),
            ((if o.head e = v then w e else 0) + (if o.tail e = v then w e else 0)) :=
        Finset.sum_congr rfl fun e _ ↦ by congr 1 <;> split_ifs <;> rfl
      rw [hsum_deg, ← Equiv.sum_comp hequiv, Fin.sum_univ_two]
      simpa [o, w, hequiv] using congrArg₂ (· + ·) h0 h1
    rw [hdeg]; rcases v with ⟨v, _⟩
    simp only [vtype, molecularSchema_valence, Subtype.ext_iff, v0, v1, v2]
    fin_cases v <;> norm_num

end Witnesses

/-! ### Section 4: Mod-12 Ceiling Characterization -/

section Mod12Characterization

/-- Integer weight `12 * c_i` for bond type `i : Fin 19`. -/
def weight12 (i : Fin 19) : ℤ :=
  (3 * molecularDemandRows 0 i + 4 * molecularDemandRows 1 i +
   6 * molecularDemandRows 2 i + 6 * molecularDemandRows 3 i +
   12 * molecularDemandRows 4 i : ℤ) - 12

/-- Definitional unfolding of `weight12`. -/
@[simp] theorem weight12_apply (i : Fin 19) :
    weight12 i =
      (3 * molecularDemandRows 0 i + 4 * molecularDemandRows 1 i +
       6 * molecularDemandRows 2 i + 6 * molecularDemandRows 3 i +
       12 * molecularDemandRows 4 i : ℤ) - 12 := rfl

/-- Remainder padding `padMod b r` equal to `0` when `r = 0` and `b - r` otherwise. -/
def padMod (b r : ℕ) : ℕ := if r = 0 then 0 else b - r

/-- Definitional unfolding of `padMod`. -/
@[simp] theorem padMod_apply (b r : ℕ) : padMod b r = if r = 0 then 0 else b - r := rfl

/-- Residue ceiling penalty `3 * pad4 r0 + 4 * pad3 r1 + 6 * r2 + 6 * r3` in `ℕ`. -/
def resPenalty (r0 : Fin 4) (r1 : Fin 3) (r2 r3 : Fin 2) : ℕ :=
  3 * padMod 4 r0.1 + 4 * padMod 3 r1.1 + 6 * r2.1 + 6 * r3.1

/-- Definitional unfolding of `resPenalty`. -/
@[simp] theorem resPenalty_apply (r0 : Fin 4) (r1 : Fin 3) (r2 r3 : Fin 2) :
    resPenalty r0 r1 r2 r3 = 3 * padMod 4 r0.1 + 4 * padMod 3 r1.1 + 6 * r2.1 + 6 * r3.1 := rfl

/-- `12 * linearCoeffRat molecularSchema i = weight12 i`. -/
theorem twelve_mul_linearCoeffRat (i : Fin 19) :
    12 * linearCoeffRat molecularSchema i = (weight12 i : ℚ) := by
  fin_cases i <;>
    norm_num [linearCoeffRat_def, weight12, molecularDemandRows, molecularDemandList,
      Fin.sum_univ_five]

/-- Every bond type satisfies `-6 ≤ weight12 i`. -/
theorem neg_six_le_weight12 (i : Fin 19) : (-6 : ℤ) ≤ weight12 i := by
  fin_cases i <;> decide

/-- Bond types `i < 10` satisfy `weight12 i ≤ 0`. -/
theorem weight12_nonpos_of_lt_ten {i : Fin 19} (hi : i.1 < 10) : weight12 i ≤ 0 := by
  fin_cases i <;> simp at hi <;> decide

/-- Bond types `10 ≤ i` satisfy `0 < weight12 i`. -/
theorem weight12_pos_of_ten_le {i : Fin 19} (hi : 10 ≤ i.1) : 0 < weight12 i := by
  fin_cases i <;> simp at hi <;> decide

/-- Exact divisibility identity `b * ceilDiv a b = a + padMod b (a % b)` for `0 < b`. -/
theorem mul_ceilDiv_eq_add_padMod {a b : ℕ} (hb : 0 < b) :
    b * ceilDiv a b = a + padMod b (a % b) := by
  rw [ceilDiv_def, padMod_apply]
  have hmod : a % b < b := Nat.mod_lt a hb
  by_cases hr : a % b = 0
  · simp only [hr, ↓reduceIte, add_zero]
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
    cases k with
    | zero => simp [Nat.div_eq_of_lt (by omega : b - 1 < b)]
    | succ m =>
      have ha1 : b * (m + 1) + b - 1 = b * (m + 1) + (b - 1) := by omega
      rw [ha1, Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega : b - 1 < b), add_zero]
  · simp only [hr, ↓reduceIte]
    have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hrem : 1 ≤ a % b := Nat.pos_of_ne_zero hr
    have ha1 : a + b - 1 = b * (a / b + 1) + (a % b - 1) := by
      rw [mul_add, mul_one]; omega
    rw [ha1, Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega : a % b - 1 < b), add_zero,
      mul_add, mul_one]; omega

/-- Upper bound `resPenalty ≤ 29` across all residue combinations. -/
theorem resPenalty_le_29 (r0 : Fin 4) (r1 : Fin 3) (r2 r3 : Fin 2) :
    resPenalty r0 r1 r2 r3 ≤ 29 := by
  fin_cases r0 <;> fin_cases r1 <;> fin_cases r2 <;> fin_cases r3 <;> decide

/-- Exact mod-12 equivalence for `IsValenceFeasible molecularSchema α`. -/
theorem isValenceFeasible_molecularSchema_iff (α : Fin 19 → ℕ) :
    IsValenceFeasible molecularSchema α ↔
      (resPenalty
          ⟨degreeDemand molecularSchema α 0 % 4, Nat.mod_lt _ (by decide)⟩
          ⟨degreeDemand molecularSchema α 1 % 3, Nat.mod_lt _ (by decide)⟩
          ⟨degreeDemand molecularSchema α 2 % 2, Nat.mod_lt _ (by decide)⟩
          ⟨degreeDemand molecularSchema α 3 % 2, Nat.mod_lt _ (by decide)⟩ : ℤ) +
        (∑ i : Fin 19, weight12 i * (α i : ℤ)) ≤ 12 := by
  rw [isValenceFeasible_def]
  have h12 : (∑ t : Fin 5, ceilDiv (degreeDemand molecularSchema α t) (molecularSchema.valence t)) ≤
      (∑ i : Fin 19, α i) + 1 ↔
      12 * ∑ t : Fin 5, ceilDiv (degreeDemand molecularSchema α t) (molecularSchema.valence t) ≤
        12 * ((∑ i : Fin 19, α i) + 1) := by omega
  rw [h12, Finset.mul_sum, Fin.sum_univ_five]
  have h0 : 12 * ceilDiv (degreeDemand molecularSchema α 0) (molecularSchema.valence 0) =
      3 * degreeDemand molecularSchema α 0 +
        3 * padMod 4 (degreeDemand molecularSchema α 0 % 4) := by
    change 12 * ceilDiv _ 4 = _
    rw [show (12 : ℕ) = 3 * 4 by norm_num, mul_assoc, mul_ceilDiv_eq_add_padMod (by norm_num),
      mul_add]
  have h1 : 12 * ceilDiv (degreeDemand molecularSchema α 1) (molecularSchema.valence 1) =
      4 * degreeDemand molecularSchema α 1 +
        4 * padMod 3 (degreeDemand molecularSchema α 1 % 3) := by
    change 12 * ceilDiv _ 3 = _
    rw [show (12 : ℕ) = 4 * 3 by norm_num, mul_assoc, mul_ceilDiv_eq_add_padMod (by norm_num),
      mul_add]
  have h2 : 12 * ceilDiv (degreeDemand molecularSchema α 2) (molecularSchema.valence 2) =
      6 * degreeDemand molecularSchema α 2 +
        6 * (degreeDemand molecularSchema α 2 % 2) := by
    change 12 * ceilDiv _ 2 = _
    have hm := Nat.mod_lt (degreeDemand molecularSchema α 2) (by norm_num : 0 < 2)
    have hpad : padMod 2 (degreeDemand molecularSchema α 2 % 2) =
        degreeDemand molecularSchema α 2 % 2 := by rw [padMod_apply]; split_ifs <;> omega
    rw [show (12 : ℕ) = 6 * 2 by norm_num, mul_assoc, mul_ceilDiv_eq_add_padMod (by norm_num),
      hpad, mul_add]
  have h3 : 12 * ceilDiv (degreeDemand molecularSchema α 3) (molecularSchema.valence 3) =
      6 * degreeDemand molecularSchema α 3 +
        6 * (degreeDemand molecularSchema α 3 % 2) := by
    change 12 * ceilDiv _ 2 = _
    have hm := Nat.mod_lt (degreeDemand molecularSchema α 3) (by norm_num : 0 < 2)
    have hpad : padMod 2 (degreeDemand molecularSchema α 3 % 2) =
        degreeDemand molecularSchema α 3 % 2 := by rw [padMod_apply]; split_ifs <;> omega
    rw [show (12 : ℕ) = 6 * 2 by norm_num, mul_assoc, mul_ceilDiv_eq_add_padMod (by norm_num),
      hpad, mul_add]
  have h4 : 12 * ceilDiv (degreeDemand molecularSchema α 4) (molecularSchema.valence 4) =
      12 * degreeDemand molecularSchema α 4 := by
    change 12 * ceilDiv _ 1 = _; rw [ceilDiv_def]; simp
  rw [h0, h1, h2, h3, h4]
  have hz : ∀ a b : ℕ, (a ≤ b ↔ (a : ℤ) ≤ (b : ℤ)) := fun _ _ ↦ by exact_mod_cast Iff.rfl
  rw [hz]
  have hdem_sum :
      ((3 * degreeDemand molecularSchema α 0 + 4 * degreeDemand molecularSchema α 1 +
        6 * degreeDemand molecularSchema α 2 + 6 * degreeDemand molecularSchema α 3 +
        12 * degreeDemand molecularSchema α 4 : ℕ) : ℤ) -
        (12 * (∑ i : Fin 19, α i) : ℤ) =
        ∑ i : Fin 19, weight12 i * (α i : ℤ) := by
    simp only [degreeDemand_apply, molecularSchema_demandMat, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [weight12_apply]; ring
  simp only [resPenalty_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  push_cast at hdem_sum ⊢
  constructor <;> intro h <;> linarith [hdem_sum]

end Mod12Characterization

/-! ### Section 5: Asymptotic Zombie Fraction Bounds for the Molecular Schema -/

section AsymptoticMolecular

/-- For `molecularSchema`, `zombieFraction molecularSchema S` converges to
`asymptoticZombieFraction molecularSchema` as `S → ∞`. -/
theorem zombie_fraction_molecularSchema_tendsto :
    Filter.Tendsto (zombieFraction molecularSchema) Filter.atTop
      (nhds (asymptoticZombieFraction molecularSchema)) := by
  refine zombie_fraction_tendsto molecularSchema ⟨18, ?_⟩
  rw [← linearCoeffRat_cast, molecularSchema_linearCoeffRat_18]
  norm_num

/-- Strict conservativity for `molecularSchema`: `asymptoticZombieFraction molecularSchema < 1`. -/
theorem asymptoticZombieFraction_molecularSchema_lt_one :
    asymptoticZombieFraction molecularSchema < 1 :=
  (efficient_block_pos_cone_volume molecularSchema
    ((isEfficientBlock_molecularSchema_iff 0).mpr (by decide))).2

/-- Whenever a valence schema possesses a zombie generator (`0 < linearCoeff V j₀`), the
asymptotic zombie fraction is strictly positive (`0 < asymptoticZombieFraction V`). -/
theorem zombieGenerator_pos_zombie_fraction {p n : ℕ} (V : ValenceSchema p (n + 1))
    {j₀ : Fin (n + 1)} (hgen : IsZombieGenerator V j₀) :
    0 < asymptoticZombieFraction V := by
  let u0 : Fin n → ℝ := Fin.cases 0 (fun i₀ ↦ Pi.single i₀ (1 : ℝ)) j₀
  have hu0_simp : u0 ∈ TauCeti.Hyperboloid.stdSimplexSet n := by
    cases j₀ using Fin.cases with
    | zero => simp [u0]
    | succ i₀ =>
      rw [TauCeti.Hyperboloid.mem_stdSimplexSet]
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp [u0]; by_cases h : i = i₀ <;> simp [h]
      · dsimp [u0]; simp
  have hu0_coords := TauCeti.Hyperboloid.mem_stdSimplexSet.mp hu0_simp
  have hbary_u0 : TauCeti.Hyperboloid.baryCoord u0 = Pi.single j₀ (1 : ℝ) := by
    cases j₀ using Fin.cases with
    | zero =>
      ext j; cases j using Fin.cases with
      | zero => simp [u0, TauCeti.Hyperboloid.baryCoord_zero]
      | succ i => simp [u0, TauCeti.Hyperboloid.baryCoord_succ]
    | succ i₀ =>
      ext j; cases j using Fin.cases with
      | zero => simp [u0, TauCeti.Hyperboloid.baryCoord_zero]
      | succ i =>
        rw [TauCeti.Hyperboloid.baryCoord_succ]
        by_cases hi : i = i₀
        · subst hi; simp [u0]
        · have hne : i.succ ≠ i₀.succ := fun h ↦ hi (Fin.succ_injective _ h)
          simp [u0, hi, hne]
  have hu0_val : coneLinearFun V u0 = linearCoeff V j₀ := by
    rw [coneLinearFun_def, hbary_u0, Finset.sum_eq_single j₀
      (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun hm ↦ absurd (Finset.mem_univ j₀) hm)]
    simp
  let w : Fin n → ℝ := fun _ ↦ 1 / ((n : ℝ) + 2)
  have hw_sum : ∑ i : Fin n, w i < 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    linarith
  have hc_pos : 0 < coneLinearFun V u0 := hu0_val ▸ hgen
  let M : ℝ := |coneLinearFun V w| + |coneLinearFun V u0| + 1
  let t : ℝ := min (1 / 2) (coneLinearFun V u0 / (2 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let u1 : Fin n → ℝ := (1 - t) • u0 + t • w
  let U : Set (Fin n → ℝ) :=
    {u | (∀ i : Fin n, 0 < u i) ∧ ∑ i : Fin n, u i < 1 ∧ 0 < coneLinearFun V u}
  have hUopen : IsOpen U := by
    rw [show U = (⋂ i : Fin n, {u : Fin n → ℝ | 0 < u i}) ∩
        {u : Fin n → ℝ | ∑ i : Fin n, u i < 1} ∩
        {u : Fin n → ℝ | 0 < coneLinearFun V u} by ext u; simp [U, and_assoc]]
    exact ((isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter
      (isOpen_lt continuous_const (continuous_coneLinearFun V))
  have hu1_pos : ∀ i : Fin n, 0 < u1 i := fun i ↦ by
    have h1 : 0 ≤ (1 - t) * u0 i := mul_nonneg (sub_pos.mpr ht_lt1).le (hu0_coords.1 i)
    have h2 : 0 < t * w i := mul_pos ht_pos (by positivity)
    change 0 < (1 - t) * u0 i + t * w i; linarith
  have hu1_sum : ∑ i : Fin n, u1 i < 1 := by
    have hsum : ∑ i : Fin n, u1 i = (1 - t) * ∑ i, u0 i + t * ∑ i, w i := by
      simp only [u1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    rw [hsum]; nlinarith [mul_le_of_le_one_right (sub_pos.mpr ht_lt1).le hu0_coords.2, hw_sum]
  have hu1_lin : 0 < coneLinearFun V u1 := by
    rw [coneLinearFun_affine_comb V (by ring : (1 - t) + t = 1)]
    have hdiff : coneLinearFun V u0 - coneLinearFun V w ≤ M := by
      have := le_abs_self (coneLinearFun V u0); have := neg_le_abs (coneLinearFun V w)
      dsimp [M]; linarith
    have ht_le0 : t ≤ coneLinearFun V u0 / (2 * M) := min_le_right _ _
    have ht_le : t * M ≤ coneLinearFun V u0 / 2 := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp ht_le0
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff ht_pos.le
    linarith
  have hU_sub : U ⊆ TauCeti.Hyperboloid.stdSimplexSet n \ projectedConeSimplex V := fun u hu ↦
    ⟨TauCeti.Hyperboloid.mem_stdSimplexSet.mpr ⟨fun i ↦ (hu.1 i).le, hu.2.1.le⟩,
      fun hmem ↦ not_le_of_gt hu.2.2 ((mem_projectedConeSimplex V).mp hmem).2⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen u1 ⟨hu1_pos, hu1_sum, hu1_lin⟩
  have hdiff_pos : 0 < volume (TauCeti.Hyperboloid.stdSimplexSet n \ projectedConeSimplex V) :=
    (Metric.measure_ball_pos volume u1 hr).trans_le (measure_mono (hball.trans hU_sub))
  have hsim_fin : volume (TauCeti.Hyperboloid.stdSimplexSet n) ≠ ⊤ :=
    (TauCeti.Hyperboloid.isBounded_stdSimplexSet n).measure_lt_top.ne
  have hcone_sub : projectedConeSimplex V ⊆ TauCeti.Hyperboloid.stdSimplexSet n :=
    fun _ h ↦ ((mem_projectedConeSimplex V).mp h).1
  have hcone_meas : MeasurableSet (projectedConeSimplex V) :=
    projectedThresholdSlice_zero V ▸ measurableSet_projectedThresholdSlice V 0
  have hlt_vol :
      volume (projectedConeSimplex V) < volume (TauCeti.Hyperboloid.stdSimplexSet n) := by
    have hsplit : volume (projectedConeSimplex V) +
        volume (TauCeti.Hyperboloid.stdSimplexSet n \ projectedConeSimplex V) =
        volume (TauCeti.Hyperboloid.stdSimplexSet n) := by
      rw [← measure_union (disjoint_sdiff_self_right) (TauCeti.Hyperboloid.isClosed_stdSimplexSet
        n |>.measurableSet.diff hcone_meas), Set.union_sdiff_cancel hcone_sub]
    rw [← hsplit]
    exact ENNReal.lt_add_right (ne_top_of_le_ne_top hsim_fin (measure_mono hcone_sub))
      hdiff_pos.ne'
  have hlt_real : volume.real (projectedConeSimplex V) <
      volume.real (TauCeti.Hyperboloid.stdSimplexSet n) :=
    ENNReal.toReal_strict_mono hsim_fin hlt_vol
  have hsim_pos : 0 < volume.real (TauCeti.Hyperboloid.stdSimplexSet n) := by
    rw [Measure.real_def, TauCeti.Hyperboloid.volume_stdSimplexSet]; positivity
  rw [asymptoticZombieFraction_def, sub_pos, div_lt_one hsim_pos]
  exact hlt_real

/-- For `molecularSchema`, the asymptotic zombie fraction is strictly positive (`0 < z_∞`). -/
theorem asymptoticZombieFraction_molecularSchema_pos :
    0 < asymptoticZombieFraction molecularSchema :=
  zombieGenerator_pos_zombie_fraction molecularSchema
    ((isZombieGenerator_molecularSchema_iff 18).mpr (by decide))

/-- Exact rational value of the asymptotic molecular zombie fraction:
`z_∞ = 1045775949940091 / 1111446023688000` (`≈ 0.9409147`). -/
theorem asymptoticZombieFraction_molecularSchema_eq :
    asymptoticZombieFraction molecularSchema =
      (1045775949940091 : ℝ) / 1111446023688000 := by
  let neg : List ℚ := [-1 / 2, -5 / 12, -1 / 3, -1 / 4, -1 / 4, -1 / 6, -1 / 6]
  let pos : List ℚ := [1 / 6, 1 / 4, 1 / 3, 1 / 2, 1 / 2, 1 / 2, 2 / 3, 1, 1]
  have hneg : ∀ a ∈ neg, a < 0 := by
    intro a ha
    simp only [neg, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hpos : ∀ b ∈ pos, 0 < b := by
    intro b hb
    simp only [pos, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hne : neg ≠ [] ∨ pos ≠ [] := Or.inl (by simp [neg])
  have hcoeff_eq : molecularCoeffRatList = neg ++ ([0, 0, 0] ++ pos) := rfl
  have hof : List.ofFn (linearCoeff molecularSchema) =
      molecularCoeffRatList.map (Rat.cast (K := ℝ)) := by
    rw [← molecularSchema_linearCoeffRat_ofFn]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [linearCoeffRat_cast]
  have hperm : (List.ofFn (linearCoeff molecularSchema)).Perm
      (neg.map (↑) ++ pos.map (↑) ++ List.replicate 3 (0 : ℝ)) := by
    rw [hof, hcoeff_eq, List.map_append, List.map_append, List.append_assoc]
    refine List.Perm.append_left _ ?_
    simpa [List.replicate_succ] using
      (List.perm_append_comm (l₁ := ([0, 0, 0] : List ℚ).map (Rat.cast (K := ℝ)))
        (l₂ := pos.map (Rat.cast (K := ℝ))))
  let posRev : List ℚ := [1, 1, 2 / 3, 1 / 2, 1 / 2, 1 / 2, 1 / 3, 1 / 4, 1 / 6]
  have hrev : ([1 / 6, 1 / 4, 1 / 3, 1 / 2, 1 / 2, 1 / 2, 2 / 3, 1, 1] : List ℚ).reverse =
      posRev := by simp [posRev]
  have hr0 : varsiTable posRev [] = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    simp [varsiTable_nil, posRev, List.replicate_succ]
  have hr1 : varsiTable posRev [-1 / 6] =
      [1 / 7, 1 / 49, 1 / 245, 1 / 980, 1 / 3920, 1 / 15680, 1 / 47040, 1 / 117600,
        1 / 235200] := by
    rw [varsiTable_cons, hr0]; simp only [posRev, varsiRow_cons, varsiRow_nil]; norm_num
  have hr2 : varsiTable posRev [-1 / 6, -1 / 6] =
      [13 / 49, 19 / 343, 123 / 8575, 597 / 137200, 351 / 274400, 807 / 2195200,
        2701 / 19756800, 2953 / 49392000, 3163 / 98784000] := by
    rw [varsiTable_cons, hr1]; simp only [posRev, varsiRow_cons, varsiRow_nil]; norm_num
  have hr3 : varsiTable posRev [-1 / 4, -1 / 6, -1 / 6] =
      [101 / 245, 1087 / 8575, 849 / 18865, 13509 / 754600, 10293 / 1509200, 30407 / 12073600,
        125773 / 108662400, 165337 / 271656000, 205363 / 543312000] := by
    rw [varsiTable_cons, hr2]; simp only [posRev, varsiRow_cons, varsiRow_nil]; norm_num
  have hr4 : varsiTable posRev [-1 / 4, -1 / 4, -1 / 6, -1 / 6] =
      [649 / 1225, 8891 / 42875, 463203 / 5187875, 865269 / 20751500, 765551 / 41503000,
        2598931 / 332024000, 12000881 / 2988216000, 3454897 / 1494108000,
        183907 / 119528640] := by
    rw [varsiTable_cons, hr3]; simp only [posRev, varsiRow_cons, varsiRow_nil]; norm_num
  have hr5 : varsiTable posRev [-1 / 3, -1 / 4, -1 / 4, -1 / 6, -1 / 6] =
      [793 / 1225, 13607 / 42875, 2572853 / 15563625, 5674049 / 62254500, 5917231 / 124509000,
        4722643 / 199214400, 41420263 / 2988216000, 13315031 / 1494108000,
        19285933 / 2988216000] := by
    rw [varsiTable_cons, hr4]; simp only [posRev, varsiRow_cons, varsiRow_nil]; norm_num
  have hr6 : varsiTable posRev [-5 / 12, -1 / 3, -1 / 4, -1 / 4, -1 / 6, -1 / 6] =
      [15641 / 20825, 5513003 / 12390875, 15954536581 / 58472539125,
        20317961099 / 116945078250, 2230353071 / 21262741500, 249499979501 / 4116466754400,
        22136048880577 / 555723011844000, 15692192766073 / 555723011844000,
        1529182707289 / 69465376480500] := by
    rw [varsiTable_cons, hr5]; simp only [posRev, varsiRow_cons, varsiRow_nil]; norm_num
  have hr7 : varsiTable posRev [-1 / 2, -5 / 12, -1 / 3, -1 / 4, -1 / 4, -1 / 6, -1 / 6] =
      [17369 / 20825, 7120187 / 12390875, 23516947669 / 58472539125,
        67351856437 / 233890156500, 45942870109 / 233890156500,
        5290472467097 / 41164667544000, 103414493071433 / 1111446023688000,
        19851114306251 / 277861505922000, 65670073747909 / 1111446023688000] := by
    rw [varsiTable_cons, hr6]; simp only [posRev, varsiRow_cons, varsiRow_nil]; norm_num
  have hvarsi : varsiDP neg pos = 65670073747909 / 1111446023688000 := by
    dsimp only [neg, pos]; rw [varsiDP_cons_cons, hrev, hr7]; simp
  have hfrac : simplexHalfFrac (linearCoeff molecularSchema) =
      ((65670073747909 / 1111446023688000 : ℚ) : ℝ) := by
    rw [simplexHalfFrac_eq_varsiDP (linearCoeff molecularSchema) neg pos 3 hneg hpos hne hperm,
      hvarsi]
  rw [asymptoticZombieFraction_eq_one_sub_simplexHalfFrac, hfrac]
  norm_num

/-- Two-sided interval `0.9409 < z_∞ < 0.9410` for the asymptotic molecular zombie fraction
(`≈ 94.09%`, confirming the ~`94.1%` estimate of `tab:zombie-fractions` and
`cor:zombies-cronin`). -/
theorem asymptoticZombieFraction_molecularSchema_bounds :
    (0.9409 : ℝ) < asymptoticZombieFraction molecularSchema ∧
      asymptoticZombieFraction molecularSchema < 0.9410 := by
  rw [asymptoticZombieFraction_molecularSchema_eq]
  constructor <;> norm_num

end AsymptoticMolecular

end Papers.arxiv_2606_21363
