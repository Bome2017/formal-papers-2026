module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03763.Reduction

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Return State, Prescribed Coset Extensions, and Adjacent Cut Realization

This module formalizes the return state, prescribed coset extension predicate, and adjacent-cut
path construction on finite two-generator Cayley digraphs with a normal difference subgroup:

1. **Return state and residue** (`stateB`, `returnResidue`):
   definitions, invariance `(r - 1) * stateB = 0`, and unit properties of `coordR a b`.
2. **Prescribed coset choices** (`PrescribedCosetExtension`, `HasPrescribedExtension`):
   complementary nonterminal coset choices with both terminal vertices in `diffSubgroup a b`.
3. **Realization of adjacent cuts and index-one specialization**:
   explicit path construction realizing `natDist s v ≤ 1` for `s ∈ cutSpectrum q A`,
   `v ∈ cutSpectrum q (A - B)` (`exists_prescribedCosetExtension_of_cutSpectrum`) together with
   the cyclic index-one realization (`areArcDisjointHamiltonPaths_of_index_one`).

## Main declarations

* `Papers.arxiv_2610_03763.stateB`, `Papers.arxiv_2610_03763.returnResidue`,
  `Papers.arxiv_2610_03763.sub_one_mul_stateB_eq_zero`,
  `Papers.arxiv_2610_03763.isUnit_coordR`
* `Papers.arxiv_2610_03763.PrescribedCosetExtension`,
  `Papers.arxiv_2610_03763.HasPrescribedExtension`
* `Papers.arxiv_2610_03763.exists_prescribedCosetExtension_of_cutSpectrum`,
  `Papers.arxiv_2610_03763.areArcDisjointHamiltonPaths_of_index_one`

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
* `\label{eq:returns}`, `\label{eq:B-invariant}`:
  `stateB`, `returnResidue`, `sub_one_mul_stateB_eq_zero`, `isUnit_coordR`,
  `pow_coordR_sub_one_mul_stateB`.
* `\label{sec:intro}`, `\label{sec:reduction}`:
  `PrescribedCosetExtension`, `HasPrescribedExtension`.
* `\label{lem:realization}` and `\label{thm:existence}` (`g = 1` case):
  `exists_prescribedCosetExtension_of_cutSpectrum`, `areArcDisjointHamiltonPaths_of_index_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2610_03763

/-! ### Section 1: Return State, Return Residue, and Invariance -/

section ReturnState

/-- The return state `B = 2 * t + ∑ j ∈ Finset.range g, r ^ j` in `ZMod q`. -/
def stateB (q g : ℕ) (r t : ZMod q) : ZMod q :=
  2 * t + ∑ j ∈ Finset.range g, r ^ j

/-- Definitional unfolding of `stateB`. -/
lemma stateB_def (q g : ℕ) (r t : ZMod q) :
    stateB q g r t = 2 * t + ∑ j ∈ Finset.range g, r ^ j := rfl

/-- The return residue `u_E = t + ∑ j ∈ E, r ^ j` in `ZMod q` associated to a subset `E` of
nonterminal coset indices. -/
def returnResidue (q : ℕ) (r t : ZMod q) (E : Finset ℕ) : ZMod q :=
  t + ∑ j ∈ E, r ^ j

/-- Definitional unfolding of `returnResidue`. -/
lemma returnResidue_def (q : ℕ) (r t : ZMod q) (E : Finset ℕ) :
    returnResidue q r t E = t + ∑ j ∈ E, r ^ j := rfl

/-- When `r ^ g = 1` and `(r - 1) * t = 0`, the return state `stateB q g r t` satisfies
`(r - 1) * stateB q g r t = 0`. -/
theorem sub_one_mul_stateB_eq_zero {q g : ℕ} {r t : ZMod q}
    (hr : r ^ g = 1) (hrt : (r - 1) * t = 0) :
    (r - 1) * stateB q g r t = 0 := by
  rw [stateB_def, mul_add, mul_left_comm (r - 1) 2 t, hrt, mul_zero, zero_add,
    mul_comm (r - 1), geom_sum_mul, hr, sub_self]

/-- Multiplying by `r` leaves `stateB q g r t` invariant when `r ^ g = 1` and `(r - 1) * t = 0`. -/
theorem mul_stateB_eq_self {q g : ℕ} {r t : ZMod q}
    (hr : r ^ g = 1) (hrt : (r - 1) * t = 0) :
    r * stateB q g r t = stateB q g r t :=
  eq_of_sub_eq_zero <| by
    calc r * stateB q g r t - stateB q g r t
        = (r - 1) * stateB q g r t := by ring
      _ = 0 := sub_one_mul_stateB_eq_zero hr hrt

/-- Multiplying by `r ^ k` leaves `stateB q g r t` invariant when `r ^ g = 1` and
`(r - 1) * t = 0`. -/
theorem pow_mul_stateB_eq_self {q g : ℕ} {r t : ZMod q}
    (hr : r ^ g = 1) (hrt : (r - 1) * t = 0) (k : ℕ) :
    r ^ k * stateB q g r t = stateB q g r t := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, mul_stateB_eq_self hr hrt]

/-- When `r ^ g = 1` and `(r - 1) * t = 0`, `(r ^ k - 1) * stateB q g r t = 0` for all `k`. -/
theorem pow_sub_one_mul_stateB_eq_zero {q g : ℕ} {r t : ZMod q}
    (hr : r ^ g = 1) (hrt : (r - 1) * t = 0) (k : ℕ) :
    (r ^ k - 1) * stateB q g r t = 0 := by
  calc (r ^ k - 1) * stateB q g r t
      = r ^ k * stateB q g r t - stateB q g r t := by ring
    _ = 0 := sub_eq_zero.mpr (pow_mul_stateB_eq_self hr hrt k)

/-- Relation between `returnResidue`, its complement in `Finset.Ico 1 g`, and `stateB`:
`returnResidue q r t E + returnResidue q r t (Finset.Ico 1 g \ E) = stateB q g r t - 1`
whenever `E ⊆ Finset.Ico 1 g` and `1 ≤ g`. -/
theorem returnResidue_add_sdiff {q g : ℕ} (hg : 1 ≤ g) (r t : ZMod q)
    {E : Finset ℕ} (hE : E ⊆ Finset.Ico 1 g) :
    returnResidue q r t E + returnResidue q r t (Finset.Ico 1 g \ E) = stateB q g r t - 1 := by
  have hsum : ∑ j ∈ E, r ^ j + ∑ j ∈ Finset.Ico 1 g \ E, r ^ j =
      ∑ j ∈ Finset.Ico 1 g, r ^ j := by
    rw [add_comm, Finset.sum_sdiff hE]
  have hsplit : Finset.range g = insert 0 (Finset.Ico 1 g) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0 : (0 : ℕ) ∉ Finset.Ico 1 g := by simp
  have hrange : ∑ j ∈ Finset.range g, r ^ j = 1 + ∑ j ∈ Finset.Ico 1 g, r ^ j := by
    rw [hsplit, Finset.sum_insert h0, pow_zero]
  rw [returnResidue_def, returnResidue_def, stateB_def, hrange]
  calc (t + ∑ j ∈ E, r ^ j) + (t + ∑ j ∈ Finset.Ico 1 g \ E, r ^ j)
      = 2 * t + (∑ j ∈ E, r ^ j + ∑ j ∈ Finset.Ico 1 g \ E, r ^ j) := by ring
    _ = 2 * t + ∑ j ∈ Finset.Ico 1 g, r ^ j := by rw [hsum]
    _ = (2 * t + (1 + ∑ j ∈ Finset.Ico 1 g, r ^ j)) - 1 := by ring

/-- In a finite group with normal difference subgroup, `coordR a b` is a unit modulo
`orderOf (b * a⁻¹)`. -/
theorem isUnit_coordR {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] : IsUnit (coordR a b) := by
  have hg : 1 ≤ (diffSubgroup a b).index :=
    Nat.pos_of_ne_zero (NeZero.ne (diffSubgroup a b).index)
  refine IsUnit.of_mul_eq_one (coordR a b ^ ((diffSubgroup a b).index - 1)) ?_
  calc coordR a b * coordR a b ^ ((diffSubgroup a b).index - 1)
      = coordR a b ^ (1 + ((diffSubgroup a b).index - 1)) := by rw [pow_add, pow_one]
    _ = coordR a b ^ (diffSubgroup a b).index := by rw [Nat.add_sub_cancel' hg]
    _ = 1 := pow_coordR_index_eq_one a b

/-- Every power `(coordR a b) ^ k` is a unit modulo `orderOf (b * a⁻¹)`. -/
theorem isUnit_coordR_pow {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (k : ℕ) : IsUnit (coordR a b ^ k) :=
  (isUnit_coordR a b).pow k

/-- In a finite group with normal difference subgroup, `(coordR a b ^ k - 1) * B = 0` for the
canonical return state `B`. -/
theorem pow_coordR_sub_one_mul_stateB {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (k : ℕ) :
    (coordR a b ^ k - 1) *
        stateB (orderOf (b * a⁻¹)) (diffSubgroup a b).index (coordR a b) (coordT a b) = 0 :=
  pow_sub_one_mul_stateB_eq_zero (pow_coordR_index_eq_one a b) (coordR_sub_one_mul_coordT a b) k

/-- In a finite group with normal difference subgroup, `(coordR a b) ^ k * B = B` for the
canonical return state `B`. -/
theorem pow_coordR_mul_stateB {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (k : ℕ) :
    coordR a b ^ k *
        stateB (orderOf (b * a⁻¹)) (diffSubgroup a b).index (coordR a b) (coordT a b) =
      stateB (orderOf (b * a⁻¹)) (diffSubgroup a b).index (coordR a b) (coordT a b) :=
  pow_mul_stateB_eq_self (pow_coordR_index_eq_one a b) (coordR_sub_one_mul_coordT a b) k

end ReturnState

/-! ### Section 2: Prescribed Coset Choices and Extensions -/

section PrescribedCosetExtension

/-- Two lists `P₀, P₁` form a prescribed coset extension for `(a, b, E)` if they are arc-disjoint
Hamiltonian paths in `Digraph.cayley G {a, b}`, both terminate in `diffSubgroup a b`, and on
every nonterminal left coset `a ^ j • diffSubgroup a b` (`1 ≤ j < (diffSubgroup a b).index`),
`P₀` uses `b` and `P₁` uses `a` when `j ∈ E`, while `P₀` uses `a` and `P₁` uses `b` when
`j ∉ E`. -/
def PrescribedCosetExtension {G : Type*} [Group G] [Fintype G] (a b : G)
    (E : Finset ℕ) (P₀ P₁ : List G) : Prop :=
  AreArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) P₀ P₁ ∧
    (∃ y₀ ∈ diffSubgroup a b, P₀.getLast? = some y₀) ∧
    (∃ y₁ ∈ diffSubgroup a b, P₁.getLast? = some y₁) ∧
    ∀ j : ℕ, 1 ≤ j → j < (diffSubgroup a b).index →
      ∀ y ∈ a ^ j • (diffSubgroup a b : Set G),
        if j ∈ E then (y, y * b) ∈ pathArcSet P₀ ∧ (y, y * a) ∈ pathArcSet P₁
        else (y, y * a) ∈ pathArcSet P₀ ∧ (y, y * b) ∈ pathArcSet P₁

/-- Definitional unfolding of `PrescribedCosetExtension`. -/
lemma prescribedCosetExtension_def {G : Type*} [Group G] [Fintype G] (a b : G)
    (E : Finset ℕ) (P₀ P₁ : List G) :
    PrescribedCosetExtension a b E P₀ P₁ =
      (AreArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) P₀ P₁ ∧
        (∃ y₀ ∈ diffSubgroup a b, P₀.getLast? = some y₀) ∧
        (∃ y₁ ∈ diffSubgroup a b, P₁.getLast? = some y₁) ∧
        ∀ j : ℕ, 1 ≤ j → j < (diffSubgroup a b).index →
          ∀ y ∈ a ^ j • (diffSubgroup a b : Set G),
            if j ∈ E then (y, y * b) ∈ pathArcSet P₀ ∧ (y, y * a) ∈ pathArcSet P₁
            else (y, y * a) ∈ pathArcSet P₀ ∧ (y, y * b) ∈ pathArcSet P₁) := rfl

/-- Characterization of `PrescribedCosetExtension`. -/
@[simp, grind =] theorem prescribedCosetExtension_iff {G : Type*} [Group G] [Fintype G]
    {a b : G} {E : Finset ℕ} {P₀ P₁ : List G} :
    PrescribedCosetExtension a b E P₀ P₁ ↔
      AreArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) P₀ P₁ ∧
        (∃ y₀ ∈ diffSubgroup a b, P₀.getLast? = some y₀) ∧
        (∃ y₁ ∈ diffSubgroup a b, P₁.getLast? = some y₁) ∧
        ∀ j : ℕ, 1 ≤ j → j < (diffSubgroup a b).index →
          ∀ y ∈ a ^ j • (diffSubgroup a b : Set G),
            if j ∈ E then (y, y * b) ∈ pathArcSet P₀ ∧ (y, y * a) ∈ pathArcSet P₁
            else (y, y * a) ∈ pathArcSet P₀ ∧ (y, y * b) ∈ pathArcSet P₁ := .rfl

/-- Existence of a prescribed coset extension for `(a, b, E)`. -/
def HasPrescribedExtension {G : Type*} [Group G] [Fintype G] (a b : G)
    (E : Finset ℕ) : Prop :=
  ∃ P₀ P₁ : List G, PrescribedCosetExtension a b E P₀ P₁

/-- Definitional unfolding of `HasPrescribedExtension`. -/
lemma hasPrescribedExtension_def {G : Type*} [Group G] [Fintype G] (a b : G)
    (E : Finset ℕ) :
    HasPrescribedExtension a b E =
      ∃ P₀ P₁ : List G, PrescribedCosetExtension a b E P₀ P₁ := rfl

/-- Characterization of `HasPrescribedExtension`. -/
@[simp, grind =] theorem hasPrescribedExtension_iff {G : Type*} [Group G] [Fintype G]
    {a b : G} {E : Finset ℕ} :
    HasPrescribedExtension a b E ↔
      ∃ P₀ P₁ : List G, PrescribedCosetExtension a b E P₀ P₁ := .rfl

/-- A prescribed coset extension immediately yields `HasTwoArcDisjointHamiltonPaths`. -/
theorem HasPrescribedExtension.hasTwoArcDisjointHamiltonPaths {G : Type*} [Group G] [Fintype G]
    {a b : G} {E : Finset ℕ} (h : HasPrescribedExtension a b E) :
    HasTwoArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) :=
  let ⟨P₀, P₁, hP⟩ := h
  ⟨P₀, P₁, hP.1⟩

end PrescribedCosetExtension

/-! ### Section 3: Realization of Adjacent Cuts and Index-One Specialization -/

section CutRealization

private def cutPathList (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) : List (ZMod q) :=
  (List.range q).map fun i ↦ ((cutClosure q D s) ^ (i + 1)) 0

private lemma cutPathList_length (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) :
    (cutPathList q D s).length = q := by
  simp [cutPathList]

private lemma cutPathList_ne_nil (q : ℕ) [NeZero q] (D : ZMod q) (s : ℕ) :
    cutPathList q D s ≠ [] :=
  List.ne_nil_of_length_pos (by rw [cutPathList_length]; exact NeZero.pos q)

private lemma minimalPeriod_cutClosure_eq {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ}
    (hs : s ∈ cutSpectrum q D) :
    Function.minimalPeriod (cutClosure q D s) 0 = q := by
  obtain ⟨_, _, horb⟩ := mem_cutSpectrum_iff.mp hs
  have hall : ∀ x y : ZMod q, (cutClosure q D s).SameCycle x y :=
    TauCeti.orbitCount_le_one_iff.mp horb.le
  rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle _ (hall 0),
    Nat.card_eq_fintype_card, ZMod.card]

private lemma cutPathList_isSpanningDirectedPath {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ}
    (hs : s ∈ cutSpectrum q D) :
    IsSpanningDirectedPath (cutDigraph q D s) (cutPathList q D s) := by
  obtain ⟨hs1, hsq, _⟩ := mem_cutSpectrum_iff.mp hs
  have hper := minimalPeriod_cutClosure_eq hs
  set Q := cutClosure q D s
  have hnd : (cutPathList q D s).Nodup := by
    refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj hEq ↦ ?_
    rw [List.mem_range] at hi hj
    have hpow : Q (Q^[i] 0) = Q (Q^[j] 0) := by
      simpa [← Equiv.Perm.coe_pow, pow_succ', Equiv.Perm.mul_apply] using hEq
    exact Function.iterate_injOn_Iio_minimalPeriod
      (by rw [hper]; exact hi) (by rw [hper]; exact hj) (Q.injective hpow)
  have hchain : (cutPathList q D s).IsChain (cutDigraph q D s).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [cutPathList_length] at hi
    simp only [cutPathList, List.getElem_map, List.getElem_range]
    have hne0 : (Q ^ (i + 1)) 0 ≠ 0 := by
      intro h0
      have hpt : Q^[i + 1] 0 = 0 := by simpa [Equiv.Perm.coe_pow] using h0
      have hdvd : Function.minimalPeriod Q 0 ∣ (i + 1) :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hpt
      rw [hper] at hdvd
      exact absurd (Nat.le_of_dvd (Nat.succ_pos i) hdvd) (Nat.not_le_of_lt hi)
    rw [cutDigraph_adj, cutMap_eq_some_cutClosure D hs1 hsq hne0]
    congr 1
    calc cutClosure q D s ((Q ^ (i + 1)) 0)
        = (Q * Q ^ (i + 1)) 0 := (Equiv.Perm.mul_apply ..).symm
      _ = (cutClosure q D s ^ (i + 1 + 1)) 0 := by rw [← pow_succ']
  refine ⟨⟨cutPathList_ne_nil q D s, hnd, hchain⟩, ?_⟩
  rw [cutPathList_length, ZMod.card]

private lemma cutPathList_getLast? {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ}
    (hs : s ∈ cutSpectrum q D) :
    (cutPathList q D s).getLast? = some 0 := by
  have hne := cutPathList_ne_nil q D s
  have hqpos : 0 < q := NeZero.pos q
  have hper := minimalPeriod_cutClosure_eq hs
  have hiter : (⇑(cutClosure q D s))^[q] 0 = 0 :=
    (congrArg (fun n ↦ (⇑(cutClosure q D s))^[n] 0) hper.symm).trans
      Function.iterate_minimalPeriod
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  simp only [cutPathList, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range, Equiv.Perm.coe_pow]
  rw [Nat.sub_add_cancel hqpos, hiter]

private lemma mem_cutPathList {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ}
    (hs : s ∈ cutSpectrum q D) (z : ZMod q) :
    z ∈ cutPathList q D s :=
  mem_of_isSpanningDirectedPath (cutPathList_isSpanningDirectedPath hs) z

private lemma mem_pathArcSet_cutPathList_iff {q : ℕ} [NeZero q] {D : ZMod q} {s : ℕ}
    (hs : s ∈ cutSpectrum q D) {z w : ZMod q} :
    (z, w) ∈ pathArcSet (cutPathList q D s) ↔ cutMap q D s z = some w := by
  have hP := cutPathList_isSpanningDirectedPath hs
  constructor
  · intro hzw
    exact (cutDigraph_adj).mp (adj_of_mem_pathArcSet hP.isChain hzw)
  · intro hmap
    have hz0 : z ≠ 0 := by
      rintro rfl; rw [cutMap_zero] at hmap; simp at hmap
    have hlast : (cutPathList q D s).getLast hP.ne_nil = 0 := by
      rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hP.ne_nil]
      exact cutPathList_getLast? hs
    obtain ⟨w', hw'⟩ := exists_mem_pathArcSet_of_ne_getLast hP.ne_nil
      (mem_cutPathList hs z) (hlast ▸ hz0)
    have hmap' : cutMap q D s z = some w' :=
      (cutDigraph_adj).mp (adj_of_mem_pathArcSet hP.isChain hw')
    have heq : w = w' := Option.some.inj (hmap.symm.trans hmap')
    exact heq ▸ hw'

private def terminalCutCoord (q s v : ℕ) : ZMod q :=
  if v < s then ((s - 1 : ℕ) : ZMod q) else (s : ZMod q)

/-- Natural-number value of `(a : ZMod q) - z` when `a < q` and `z ≠ 0`. -/
theorem val_natCast_sub {q a : ℕ} [NeZero q] (ha : a < q) {z : ZMod q} (hz0 : z ≠ 0) :
    ((a : ZMod q) - z).val = if z.val ≤ a then a - z.val else q + a - z.val := by
  have hzpos : 1 ≤ z.val := Nat.pos_of_ne_zero fun h ↦ hz0 ((ZMod.val_eq_zero z).mp h)
  have hzq : z.val < q := ZMod.val_lt z
  have : NeZero z := ⟨hz0⟩
  have hsub : ((a : ZMod q) - z).val = (a + (q - z.val)) % q := by
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_natCast_of_lt ha, ZMod.val_neg_of_ne_zero z]
  rw [hsub]
  split_ifs with hle
  · rw [show a + (q - z.val) = q + (a - z.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show a + (q - z.val) = q + a - z.val by omega, Nat.mod_eq_of_lt (by omega)]

private lemma val_sub_lt_iff_of_natDist_le_one {q s v : ℕ} [NeZero q]
    (hs1 : 1 ≤ s) (hsq : s ≤ q) (hv1 : 1 ≤ v) (hvq : v ≤ q) (hd : natDist s v ≤ 1)
    {z : ZMod q} (hz0 : z ≠ 0) (hzh : z ≠ terminalCutCoord q s v) :
    z.val < s ↔ (terminalCutCoord q s v - z).val < v := by
  have hzpos : 1 ≤ z.val := Nat.pos_of_ne_zero fun h ↦ hz0 ((ZMod.val_eq_zero z).mp h)
  have hzq : z.val < q := ZMod.val_lt z
  have hd_cases : v = s ∨ v = s + 1 ∨ v + 1 = s := by rw [natDist_def] at hd; omega
  rcases hd_cases with rfl | rfl | hvs
  · simp only [terminalCutCoord, lt_irrefl, ↓reduceIte] at hzh ⊢
    by_cases hvq_eq : v = q
    · subst hvq_eq; simp [hzq, ZMod.val_lt]
    · have hltq : v < q := lt_of_le_of_ne hvq hvq_eq
      have hne : z.val ≠ v := fun h ↦
        hzh (ZMod.val_injective q (h.trans (ZMod.val_natCast_of_lt hltq).symm))
      rw [val_natCast_sub hltq hz0]; split_ifs <;> omega
  · simp only [terminalCutCoord, show ¬ (s + 1 < s) by omega, ↓reduceIte] at hzh ⊢
    have hltq : s < q := by omega
    have hne : z.val ≠ s := fun h ↦
      hzh (ZMod.val_injective q (h.trans (ZMod.val_natCast_of_lt hltq).symm))
    rw [val_natCast_sub hltq hz0]; split_ifs <;> omega
  · have hlt : v < s := by omega
    simp only [terminalCutCoord, hlt, ↓reduceIte] at hzh ⊢
    have hltq : s - 1 < q := by omega
    have hne : z.val ≠ s - 1 := fun h ↦
      hzh (ZMod.val_injective q (h.trans (ZMod.val_natCast_of_lt hltq).symm))
    rw [val_natCast_sub hltq hz0]; split_ifs <;> omega

private lemma pathArcSet_reflect_cutPathList {q : ℕ} [NeZero q] {C : ZMod q} {v : ℕ}
    (hv : v ∈ cutSpectrum q C) (h : ZMod q) :
    let L := (cutPathList q C v).map fun x ↦ h - x
    L.length = q ∧ L.Nodup ∧ L.getLast? = some h ∧
      ∀ {z w : ZMod q}, (z, w) ∈ pathArcSet L ↔
        z ≠ h ∧ w = z - C - (if (h - z).val < v then 0 else 1) := by
  intro L
  have hP := cutPathList_isSpanningDirectedPath hv
  have hlen : L.length = q := by rw [List.length_map, cutPathList_length]
  have hnd : L.Nodup := hP.nodup.map fun x₁ x₂ hEq ↦ sub_right_injective hEq
  have hlast : L.getLast? = some h := by
    rw [List.getLast?_map, cutPathList_getLast? hv]; simp
  refine ⟨hlen, hnd, hlast, fun {z w} ↦ ?_⟩
  rw [pathArcSet_map]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hEq⟩
    have hx : h - x = z := congrArg Prod.fst hEq
    have hy : h - y = w := congrArg Prod.snd hEq
    have hmap := (mem_pathArcSet_cutPathList_iff hv).mp hxy
    have hx0 : x ≠ 0 := by rintro rfl; rw [cutMap_zero] at hmap; simp at hmap
    have hx_eq : x = h - z := by rw [← hx]; ring
    have hzh : z ≠ h := fun h' ↦ hx0 (by rw [hx_eq, h', sub_self])
    refine ⟨hzh, ?_⟩
    rw [cutMap_def] at hmap
    simp only [hx0, ↓reduceIte] at hmap
    split_ifs at hmap with hlt
    · have hy_eq : y = x + C := (Option.some.inj hmap).symm
      rw [hx_eq] at hlt; simp only [hlt, ↓reduceIte, ← hy, hy_eq, hx_eq]; ring
    · have hy_eq : y = x + C + 1 := (Option.some.inj hmap).symm
      rw [hx_eq] at hlt; simp only [hlt, ↓reduceIte, ← hy, hy_eq, hx_eq]; ring
  · rintro ⟨hzh, rfl⟩
    have hx0 : h - z ≠ 0 := sub_ne_zero.mpr hzh.symm
    by_cases hlt : (h - z).val < v
    · refine ⟨(h - z, (h - z) + C), ?_, Prod.ext (by simp) ?_⟩
      · rw [mem_pathArcSet_cutPathList_iff hv, cutMap_of_ne_zero_of_val_lt hx0 hlt]
      · simp only [hlt, ↓reduceIte, Prod.map_snd]; ring
    · refine ⟨(h - z, (h - z) + C + 1), ?_, Prod.ext (by simp) ?_⟩
      · rw [mem_pathArcSet_cutPathList_iff hv, cutMap_of_ne_zero_of_le_val hx0 (Nat.not_lt.mp hlt)]
      · simp only [hlt, ↓reduceIte, Prod.map_snd]; ring

/-- Direct realization on cyclic groups of index `1`: when `(diffSubgroup a b).index = 1`,
`a ≠ b`, and `cutSpectrum q (coordT a b)` and `cutSpectrum q (-coordT a b - 1)` contain cuts `s, v`
with `natDist s v ≤ 1`, `Digraph.cayley G {a, b}` has two arc-disjoint Hamiltonian paths. -/
theorem areArcDisjointHamiltonPaths_of_index_one {G : Type*} [Group G] [Fintype G]
    {a b : G} (hab : a ≠ b) [(diffSubgroup a b).Normal]
    (hgen : Subgroup.closure {a, b} = ⊤) (hg : (diffSubgroup a b).index = 1)
    {s v : ℕ} (hs : s ∈ cutSpectrum (orderOf (b * a⁻¹)) (coordT a b))
    (hv : v ∈ cutSpectrum (orderOf (b * a⁻¹)) (-coordT a b - 1))
    (hd : natDist s v ≤ 1) :
    HasTwoArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) := by
  set q := orderOf (b * a⁻¹)
  set t := coordT a b
  obtain ⟨hs1, hsq, _⟩ := mem_cutSpectrum_iff.mp hs
  obtain ⟨hv1, hvq, _⟩ := mem_cutSpectrum_iff.mp hv
  let h : ZMod q := terminalCutCoord q s v
  let L₀ : List (ZMod q) := cutPathList q t s
  let L₁ : List (ZMod q) := (cutPathList q (-t - 1) v).map fun x ↦ h - x
  have hL₀ := cutPathList_isSpanningDirectedPath hs
  obtain ⟨hL₁_len, hL₁_nd, _, hL₁_arc⟩ := pathArcSet_reflect_cutPathList hv h
  have hL₁_ne : L₁ ≠ [] := List.ne_nil_of_length_pos (by rw [hL₁_len]; exact NeZero.pos q)
  let φ : ZMod q → G := fun z ↦ coordEquiv a b hgen (z, ⟨0, hg ▸ Nat.one_pos⟩)
  have hφ_inj : Function.Injective φ := fun z₁ z₂ hEq ↦
    congrArg Prod.fst ((coordEquiv a b hgen).injective hEq)
  have hφ_a : ∀ z : ZMod q, φ z * a = φ (z + t) := fun z ↦ by
    dsimp [φ]; rw [coordEquiv_mul_a]; congr 1
    exact Prod.ext (by simp [hg, t]) (Fin.ext (by simp [hg]))
  have hφ_b : ∀ z : ZMod q, φ z * b = φ (z + t + 1) := fun z ↦ by
    dsimp [φ]; rw [coordEquiv_mul_b]; congr 1
    exact Prod.ext (by simp [hg, t]) (Fin.ext (by simp [hg]))
  have hcard : Fintype.card G = q := by rw [← orderOf_diff_mul_index a b, hg, mul_one]
  let P₀ := L₀.map φ
  let P₁ := L₁.map φ
  have hP₀ : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P₀ := by
    refine ⟨⟨fun heq ↦ hL₀.ne_nil (List.map_eq_nil_iff.mp heq), hL₀.nodup.map hφ_inj, ?_⟩,
      by rw [List.length_map, hL₀.length_eq, ZMod.card, hcard]⟩
    rw [List.isChain_iff_getElem]
    intro i hi; rw [List.length_map] at hi
    have hzw : (L₀[i]'(Nat.lt_of_succ_lt hi), L₀[i + 1]'hi) ∈ pathArcSet L₀ :=
      mem_pathArcSet_iff_exists_getElem.mpr ⟨i, hi, rfl, rfl⟩
    have hmap := (mem_pathArcSet_cutPathList_iff hs).mp hzw
    have hz0 : L₀[i]'(Nat.lt_of_succ_lt hi) ≠ 0 := by
      rintro h0; rw [h0, cutMap_zero] at hmap; simp at hmap
    simp only [P₀, List.getElem_map, cayley_pair_adj]
    rw [cutMap_def] at hmap
    simp only [hz0, ↓reduceIte] at hmap
    split_ifs at hmap
    · left; rw [← Option.some.inj hmap, hφ_a]
    · right; rw [← Option.some.inj hmap, hφ_b]
  have hP₁ : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P₁ := by
    refine ⟨⟨fun heq ↦ hL₁_ne (List.map_eq_nil_iff.mp heq), hL₁_nd.map hφ_inj, ?_⟩,
      by rw [List.length_map, hL₁_len, hcard]⟩
    rw [List.isChain_iff_getElem]
    intro i hi; rw [List.length_map] at hi
    have hzw : (L₁[i]'(Nat.lt_of_succ_lt hi), L₁[i + 1]'hi) ∈ pathArcSet L₁ :=
      mem_pathArcSet_iff_exists_getElem.mpr ⟨i, hi, rfl, rfl⟩
    obtain ⟨_, hw⟩ := hL₁_arc.mp hzw
    simp only [P₁, List.getElem_map, cayley_pair_adj, hw]
    split_ifs
    · right; rw [hφ_b]; congr 1; ring
    · left; rw [hφ_a]; congr 1; ring
  refine ⟨P₀, P₁, hP₀, hP₁, ?_⟩
  rw [Set.disjoint_left]
  rintro ⟨u, v'⟩ he₀ he₁
  rw [pathArcSet_map] at he₀ he₁
  obtain ⟨⟨z, w⟩, hzw₀, hEq₀⟩ := he₀
  obtain ⟨⟨z', w'⟩, hzw₁, hEq₁⟩ := he₁
  have hzz' : z = z' := hφ_inj ((congrArg Prod.fst hEq₀).trans (congrArg Prod.fst hEq₁).symm)
  subst hzz'
  have hww' : w = w' := hφ_inj ((congrArg Prod.snd hEq₀).trans (congrArg Prod.snd hEq₁).symm)
  have hmap₀ := (mem_pathArcSet_cutPathList_iff hs).mp hzw₀
  obtain ⟨hzh, hw'⟩ := hL₁_arc.mp hzw₁
  have hz0 : z ≠ 0 := by rintro rfl; rw [cutMap_zero] at hmap₀; simp at hmap₀
  have hiff := val_sub_lt_iff_of_natDist_le_one hs1 hsq hv1 hvq hd hz0 hzh
  have hfact : Fact (1 < q) := ⟨two_le_orderOf_diff hab⟩
  rw [cutMap_def] at hmap₀
  simp only [hz0, ↓reduceIte] at hmap₀
  split_ifs at hmap₀ with hlt
  · have hlt' : (h - z).val < v := hiff.mp hlt
    simp only [hlt', ↓reduceIte] at hw'
    have hw₀ : w = z + t := (Option.some.inj hmap₀).symm
    have hw₁ : w' = z + t + 1 := by rw [hw']; ring
    have h01 : (0 : ZMod q) = 1 := by
      calc (0 : ZMod q) = (z + t) - (z + t) := (sub_self _).symm
        _ = (z + t + 1) - (z + t) := by rw [← hw₁, ← hww', ← hw₀]
        _ = 1 := by ring
    exact one_ne_zero h01.symm
  · have hlt' : ¬ (h - z).val < v := fun c ↦ hlt (hiff.mpr c)
    simp only [hlt', ↓reduceIte] at hw'
    have hw₀ : w = z + t + 1 := (Option.some.inj hmap₀).symm
    have hw₁ : w' = z + t := by rw [hw']; ring
    have h01 : (0 : ZMod q) = 1 := by
      calc (0 : ZMod q) = (z + t) - (z + t) := (sub_self _).symm
        _ = (z + t + 1) - (z + t) := by rw [← hw₀, hww', ← hw₁]
        _ = 1 := by ring
    exact one_ne_zero h01.symm

private lemma pathArcSet_append_of_ne_nil {V : Type*} (X Y : List V)
    (hX : X ≠ []) (hY : Y ≠ []) :
    pathArcSet (X ++ Y) =
      pathArcSet X ∪ {(X.getLast hX, Y.head hY)} ∪ pathArcSet Y := by
  ext ⟨u, v⟩
  rw [Set.mem_union, Set.mem_union, Set.mem_singleton_iff, mem_pathArcSet_iff_exists_getElem,
    mem_pathArcSet_iff_exists_getElem, mem_pathArcSet_iff_exists_getElem]
  have hXpos : 0 < X.length := List.length_pos_iff.mpr hX
  have hYpos : 0 < Y.length := List.length_pos_iff.mpr hY
  constructor
  · rintro ⟨k, hk, hu, hv⟩
    rw [List.length_append] at hk
    by_cases hk1 : k + 1 < X.length
    · left; left
      exact ⟨k, hk1, by rwa [List.getElem_append_left (by omega)] at hu,
        by rwa [List.getElem_append_left hk1] at hv⟩
    · by_cases hk2 : k < X.length
      · have hk_eq : k = X.length - 1 := by omega
        left; right
        have hu' : X[k] = u := by rwa [List.getElem_append_left hk2] at hu
        have hv' : Y[0] = v := by
          rw [List.getElem_append_right (by omega)] at hv
          convert hv using 2; omega
        have hlast : X.getLast hX = X[X.length - 1] := List.getLast_eq_getElem hX
        have hhead : Y.head hY = Y[0] := List.head_eq_getElem_zero hY
        rw [hlast, hhead]
        subst hk_eq
        exact Prod.ext hu'.symm hv'.symm
      · right
        refine ⟨k - X.length, by omega, ?_, ?_⟩
        · rwa [List.getElem_append_right (by omega)] at hu
        · rw [List.getElem_append_right (by omega)] at hv
          convert hv using 2; omega
  · rintro ((⟨k, hk, hu, hv⟩ | hbridge) | ⟨k, hk, hu, hv⟩)
    · refine ⟨k, by rw [List.length_append]; omega, ?_, ?_⟩
      · rwa [List.getElem_append_left (by omega)]
      · rwa [List.getElem_append_left hk]
    · refine ⟨X.length - 1, by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem hX]
        exact (congrArg Prod.fst hbridge).symm
      · rw [List.getElem_append_right (by omega)]
        have hhead : Y.head hY = Y[0] := List.head_eq_getElem_zero hY
        convert (congrArg Prod.snd hbridge).symm using 1
        rw [hhead]
        congr 1; omega
    · refine ⟨X.length + k, by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        convert hu using 2; omega
      · rw [List.getElem_append_right (by omega)]
        convert hv using 2; omega

private lemma isChain_append_of_ne_nil {V : Type*} {R : V → V → Prop} {X Y : List V}
    (hX : X ≠ []) (hY : Y ≠ []) (hXc : X.IsChain R) (hYc : Y.IsChain R)
    (hbridge : R (X.getLast hX) (Y.head hY)) : (X ++ Y).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hXc, hYc, fun x hx y hy ↦ ?_⟩
  rw [List.getLast?_eq_some_getLast hX, Option.mem_def, Option.some_inj] at hx
  rw [List.head?_eq_some_head hY, Option.mem_def, Option.some_inj] at hy
  rw [← hx, ← hy]
  exact hbridge

private def nontermTailShift {q : ℕ} (g : ℕ) (t : ZMod q) (step : ℕ → ZMod q)
    (m : Fin g) : ZMod q :=
  if m.val = g - 1 then 0 else t + ∑ j ∈ Finset.Ico (m.val + 1) g, step j

private def cosetIdx (g : ℕ) [NeZero g] (m : Fin g) : Fin g :=
  ⟨(m.val + 1) % g, Nat.mod_lt _ (NeZero.pos g)⟩

private lemma cosetIdx_injective (g : ℕ) [NeZero g] : Function.Injective (cosetIdx g) := by
  intro m₁ m₂ h
  have hmod : (m₁.val + 1) % g = (m₂.val + 1) % g := congrArg Fin.val h
  by_cases h₁ : m₁.val + 1 < g <;> by_cases h₂ : m₂.val + 1 < g
  · rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hmod
    exact Fin.ext (by omega)
  · have hm₂ : m₂.val + 1 = g := by omega
    rw [Nat.mod_eq_of_lt h₁, hm₂, Nat.mod_self] at hmod
    omega
  · have hm₁ : m₁.val + 1 = g := by omega
    rw [hm₁, Nat.mod_self, Nat.mod_eq_of_lt h₂] at hmod
    omega
  · have hm₁ : m₁.val + 1 = g := by omega
    have hm₂ : m₂.val + 1 = g := by omega
    exact Fin.ext (by omega)

private lemma nontermTailShift_zero {q : ℕ} (g : ℕ) (hg : 2 ≤ g) (t : ZMod q)
    (step : ℕ → ZMod q) :
    nontermTailShift g t step ⟨0, by omega⟩ = t + ∑ j ∈ Finset.Ico 1 g, step j := by
  simp [nontermTailShift, show (0 : ℕ) ≠ g - 1 by omega]

private lemma nontermTailShift_last {q : ℕ} (g : ℕ) (hg : 1 ≤ g) (t : ZMod q)
    (step : ℕ → ZMod q) :
    nontermTailShift g t step ⟨g - 1, by omega⟩ = 0 := by
  simp [nontermTailShift]

private lemma nontermTailShift_step {q : ℕ} (g : ℕ) (t : ZMod q) (step : ℕ → ZMod q)
    {m : ℕ} (hm : m + 1 < g) :
    nontermTailShift g t step ⟨m, by omega⟩ =
      step (m + 1) + (if m + 1 = g - 1 then t else 0) +
        nontermTailShift g t step ⟨m + 1, hm⟩ := by
  by_cases hlast : m + 1 = g - 1
  · have hIco : Finset.Ico (m + 1) g = {m + 1} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    simp only [nontermTailShift, show m ≠ g - 1 by omega, ↓reduceIte]
    rw [hIco, Finset.sum_singleton]
    simp only [hlast, ↓reduceIte, add_zero]; ring
  · have hIco : Finset.Ico (m + 1) g = insert (m + 1) (Finset.Ico (m + 2) g) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ico (m + 2) g := by simp
    simp only [nontermTailShift, show m ≠ g - 1 by omega, hlast, ↓reduceIte, hIco,
      Finset.sum_insert hnot]
    ring

private noncomputable def liftSegment {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (step : ℕ → ZMod (orderOf (b * a⁻¹))) (z : ZMod (orderOf (b * a⁻¹))) : List G :=
  (List.finRange (diffSubgroup a b).index).map fun m ↦
    coordEquiv a b hgen (z - nontermTailShift (diffSubgroup a b).index (coordT a b) step m,
      cosetIdx (diffSubgroup a b).index m)

private lemma liftSegment_length {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (step : ℕ → ZMod (orderOf (b * a⁻¹))) (z : ZMod (orderOf (b * a⁻¹))) :
    (liftSegment a b hgen step z).length = (diffSubgroup a b).index := by
  simp [liftSegment]

private lemma liftSegment_ne_nil {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (step : ℕ → ZMod (orderOf (b * a⁻¹))) (z : ZMod (orderOf (b * a⁻¹))) :
    liftSegment a b hgen step z ≠ [] :=
  List.ne_nil_of_length_pos (by
    rw [liftSegment_length]; exact NeZero.pos (diffSubgroup a b).index)

private lemma liftSegment_head {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (hg : 2 ≤ (diffSubgroup a b).index) (step : ℕ → ZMod (orderOf (b * a⁻¹)))
    (z : ZMod (orderOf (b * a⁻¹))) :
    (liftSegment a b hgen step z).head (liftSegment_ne_nil a b hgen step z) =
      coordEquiv a b hgen
        (z - (coordT a b + ∑ j ∈ Finset.Ico 1 (diffSubgroup a b).index, step j),
          ⟨1, by omega⟩) := by
  rw [List.head_eq_getElem_zero]
  simp only [liftSegment, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  congr 1; rw [nontermTailShift_zero _ hg]; congr 1
  simp [cosetIdx, Nat.mod_eq_of_lt hg]

private lemma liftSegment_getLast {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (step : ℕ → ZMod (orderOf (b * a⁻¹))) (z : ZMod (orderOf (b * a⁻¹))) :
    (liftSegment a b hgen step z).getLast (liftSegment_ne_nil a b hgen step z) =
      coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) := by
  have hg1 : 1 ≤ (diffSubgroup a b).index := NeZero.one_le
  rw [List.getLast_eq_getElem]
  simp only [liftSegment, List.getElem_map, List.getElem_finRange, List.length_map,
    List.length_finRange, Fin.cast_mk]
  congr 1; rw [nontermTailShift_last _ hg1, sub_zero]; congr 1
  apply Fin.ext; simp only [cosetIdx]; rw [Nat.sub_add_cancel hg1, Nat.mod_self]

private lemma liftSegment_inj {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (step : ℕ → ZMod (orderOf (b * a⁻¹)))
    {z₁ z₂ : ZMod (orderOf (b * a⁻¹))} {m₁ m₂ : Fin (diffSubgroup a b).index}
    (hEq : coordEquiv a b hgen
      (z₁ - nontermTailShift (diffSubgroup a b).index (coordT a b) step m₁,
        cosetIdx (diffSubgroup a b).index m₁) =
      coordEquiv a b hgen
        (z₂ - nontermTailShift (diffSubgroup a b).index (coordT a b) step m₂,
          cosetIdx (diffSubgroup a b).index m₂)) :
    z₁ = z₂ ∧ m₁ = m₂ := by
  have hprod := (coordEquiv a b hgen).injective hEq
  have hm : m₁ = m₂ := cosetIdx_injective _ (congrArg Prod.snd hprod)
  subst hm
  exact ⟨sub_left_injective (congrArg Prod.fst hprod), rfl⟩

private lemma liftSegment_nodup_disjoint {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (step : ℕ → ZMod (orderOf (b * a⁻¹))) (L : List (ZMod (orderOf (b * a⁻¹))))
    (hL : L.Nodup) :
    (L.flatMap (liftSegment a b hgen step)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun z _ ↦ ?_, ?_⟩
  · refine List.Nodup.map (fun m₁ m₂ hEq ↦ ?_) (List.nodup_finRange _)
    exact (liftSegment_inj a b hgen step hEq).2
  · refine hL.pairwise_of_forall_ne fun z₁ _ z₂ _ hne w hw₁ hw₂ ↦ ?_
    simp only [liftSegment, List.mem_map, List.mem_finRange] at hw₁ hw₂
    obtain ⟨m₁, _, rfl⟩ := hw₁
    obtain ⟨m₂, _, hEq⟩ := hw₂
    exact hne (liftSegment_inj a b hgen step hEq.symm).1

private lemma liftSegment_chain_and_arcs {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (_hg : 2 ≤ (diffSubgroup a b).index) (useB : ℕ → Bool)
    (z : ZMod (orderOf (b * a⁻¹))) :
    let step : ℕ → ZMod (orderOf (b * a⁻¹)) :=
      fun j ↦ if useB j then coordR a b ^ j else 0
    (liftSegment a b hgen step z).IsChain (Digraph.cayley G {a, b}).Adj ∧
      ∀ e ∈ pathArcSet (liftSegment a b hgen step z),
        ∃ (j : ℕ) (_hj1 : 1 ≤ j) (hjg : j < (diffSubgroup a b).index)
          (w : ZMod (orderOf (b * a⁻¹))),
          e = (coordEquiv a b hgen (w, ⟨j, hjg⟩),
            coordEquiv a b hgen (w, ⟨j, hjg⟩) * (if useB j then b else a)) := by
  intro step
  have hstep_arc : ∀ (m : ℕ) (hm : m + 1 < (diffSubgroup a b).index),
      coordEquiv a b hgen
          (z - nontermTailShift (diffSubgroup a b).index (coordT a b) step ⟨m + 1, hm⟩,
            cosetIdx (diffSubgroup a b).index ⟨m + 1, hm⟩) =
        coordEquiv a b hgen
          (z - nontermTailShift (diffSubgroup a b).index (coordT a b) step ⟨m, by omega⟩,
            cosetIdx (diffSubgroup a b).index ⟨m, by omega⟩) *
            (if useB (m + 1) then b else a) := by
    intro m hm
    have hcidx : (cosetIdx (diffSubgroup a b).index ⟨m, by omega⟩).val = m + 1 := by
      simp [cosetIdx, Nat.mod_eq_of_lt hm]
    have hcidx' : cosetIdx (diffSubgroup a b).index ⟨m + 1, hm⟩ =
        ⟨((cosetIdx (diffSubgroup a b).index ⟨m, by omega⟩).val + 1) %
            (diffSubgroup a b).index,
          Nat.mod_lt _ (NeZero.pos _)⟩ := by
      apply Fin.ext; simp [cosetIdx]
    have hshift := nontermTailShift_step (diffSubgroup a b).index (coordT a b) step hm
    by_cases hub : useB (m + 1)
    · simp only [hub, ↓reduceIte, coordEquiv_mul_b, ← hcidx']
      congr 1; refine Prod.ext ?_ rfl
      rw [hcidx, hshift]; simp [step, hub]; ring
    · simp only [hub, Bool.false_eq_true, ↓reduceIte, coordEquiv_mul_a, ← hcidx']
      congr 1; refine Prod.ext ?_ rfl
      rw [hcidx, hshift]; simp [step, hub]; ring
  constructor
  · rw [List.isChain_iff_getElem]
    intro m hm; rw [liftSegment_length] at hm
    simp only [liftSegment, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [hstep_arc m hm, cayley_pair_adj]
    split_ifs <;> [right; left] <;> rfl
  · intro ⟨u, v⟩ huv
    obtain ⟨m, hm, rfl, rfl⟩ := mem_pathArcSet_iff_exists_getElem.mp huv
    rw [liftSegment_length] at hm
    simp only [liftSegment, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hcidx : cosetIdx (diffSubgroup a b).index ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
      apply Fin.ext; simp [cosetIdx, Nat.mod_eq_of_lt hm]
    refine ⟨m + 1, by omega, hm,
      z - nontermTailShift (diffSubgroup a b).index (coordT a b) step ⟨m, by omega⟩, ?_⟩
    rw [hstep_arc m hm, hcidx]

private lemma liftSegment_mem_arc_at {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (_hg : 2 ≤ (diffSubgroup a b).index) (useB : ℕ → Bool)
    (L : List (ZMod (orderOf (b * a⁻¹)))) (hL_all : ∀ z, z ∈ L)
    {j : ℕ} (hj1 : 1 ≤ j) (hjg : j < (diffSubgroup a b).index)
    (y : G) (hy : y ∈ a ^ j • (diffSubgroup a b : Set G)) :
    (y, y * (if useB j then b else a)) ∈
      pathArcSet (L.flatMap
        (liftSegment a b hgen fun k ↦ if useB k then coordR a b ^ k else 0)) := by
  let g := (diffSubgroup a b).index
  let step : ℕ → ZMod (orderOf (b * a⁻¹)) := fun k ↦ if useB k then coordR a b ^ k else 0
  obtain ⟨⟨w, j'⟩, hj'⟩ := (coordEquiv a b hgen).surjective y
  have hj_eq : j'.val = j := (coordEquiv_mem_pow_smul_iff a b hgen hjg w j').mp (hj'.symm ▸ hy)
  have hj'_fin : j' = ⟨j, hjg⟩ := Fin.ext hj_eq
  subst hj'_fin
  rw [← hj']
  let m : Fin g := ⟨j - 1, by omega⟩
  let z : ZMod (orderOf (b * a⁻¹)) := w + nontermTailShift g (coordT a b) step m
  have hseg_sub : pathArcSet (liftSegment a b hgen step z) ⊆
      pathArcSet (L.flatMap (liftSegment a b hgen step)) := by
    have hzL := hL_all z
    clear hy hj' hL_all
    induction L with
    | nil => simp at hzL
    | cons x xs ih =>
      rw [List.flatMap_cons]
      cases xs with
      | nil =>
        simp only [List.flatMap_nil, List.append_nil, List.mem_singleton] at hzL ⊢
        rw [hzL]
      | cons x₂ xs' =>
        have hne_xs : (x₂ :: xs').flatMap (liftSegment a b hgen step) ≠ [] := by
          rw [List.flatMap_cons]
          exact List.append_ne_nil_of_left_ne_nil (liftSegment_ne_nil a b hgen step x₂) _
        rw [pathArcSet_append_of_ne_nil _ _ (liftSegment_ne_nil a b hgen step x) hne_xs]
        rcases List.mem_cons.mp hzL with rfl | hzxs
        · intro e he; exact Or.inl (Or.inl he)
        · intro e he; exact Or.inr (ih hzxs he)
  apply hseg_sub
  rw [mem_pathArcSet_iff_exists_getElem]
  refine ⟨j - 1, by rw [liftSegment_length]; omega, ?_, ?_⟩
  · simp only [liftSegment, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    congr 1; apply Prod.ext
    · change z - nontermTailShift g (coordT a b) step m = w
      dsimp [z]; ring
    · apply Fin.ext; simp [cosetIdx, Nat.sub_add_cancel hj1, Nat.mod_eq_of_lt hjg]
  · simp only [liftSegment, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hstep := nontermTailShift_step g (coordT a b) step (m := j - 1) (by omega)
    have hm1 : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    have hcoset : cosetIdx g ⟨j - 1 + 1, by omega⟩ =
        ⟨(j + 1) % g, Nat.mod_lt _ (NeZero.pos g)⟩ := by
      apply Fin.ext; simp [cosetIdx, hm1]
    by_cases hub : useB j
    · simp only [hub, ↓reduceIte, coordEquiv_mul_b]
      congr 1; apply Prod.ext _ (by simpa [hm1] using hcoset)
      have hnt : nontermTailShift g (coordT a b) step m =
          step j + (if j = g - 1 then coordT a b else 0) +
            nontermTailShift g (coordT a b) step ⟨j - 1 + 1, by omega⟩ := by
        simpa [m, hm1] using hstep
      dsimp [z]; rw [hnt]; simp [step, hub]; ring
    · simp only [hub, Bool.false_eq_true, ↓reduceIte, coordEquiv_mul_a]
      congr 1; apply Prod.ext _ (by simpa [hm1] using hcoset)
      have hnt : nontermTailShift g (coordT a b) step m =
          step j + (if j = g - 1 then coordT a b else 0) +
            nontermTailShift g (coordT a b) step ⟨j - 1 + 1, by omega⟩ := by
        simpa [m, hm1] using hstep
      dsimp [z]; rw [hnt]; simp [step, hub]; ring

private lemma flatMap_liftSegment_ne_nil {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (step : ℕ → ZMod (orderOf (b * a⁻¹))) {M : List (ZMod (orderOf (b * a⁻¹)))} (hM : M ≠ []) :
    M.flatMap (liftSegment a b hgen step) ≠ [] := by
  cases M with
  | nil => exact absurd rfl hM
  | cons x xs =>
    rw [List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (liftSegment_ne_nil a b hgen step x) _

private lemma flatMap_liftSegment_core {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (hg : 2 ≤ (diffSubgroup a b).index) (useB : ℕ → Bool)
    (M : List (ZMod (orderOf (b * a⁻¹)))) (hM : M ≠ [])
    (hM_step : ∀ {z₁ z₂ : ZMod (orderOf (b * a⁻¹))}, (z₁, z₂) ∈ pathArcSet M →
      ∃ ch : Bool,
        z₂ = z₁ + (coordT a b + ∑ j ∈ Finset.Ico 1 (diffSubgroup a b).index,
          (if useB j then coordR a b ^ j else 0)) + (if ch then 1 else 0)) :
    let step : ℕ → ZMod (orderOf (b * a⁻¹)) :=
      fun j ↦ if useB j then coordR a b ^ j else 0
    let PM := M.flatMap (liftSegment a b hgen step)
    PM.IsChain (Digraph.cayley G {a, b}).Adj ∧
      PM.length = M.length * (diffSubgroup a b).index ∧
      PM.head (flatMap_liftSegment_ne_nil a b hgen step hM) =
        (liftSegment a b hgen step (M.head hM)).head (liftSegment_ne_nil a b hgen step _) ∧
      PM.getLast? = M.getLast?.map (fun z ↦ coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩)) ∧
      ∀ e ∈ pathArcSet PM,
        (∃ (j : ℕ) (_hj1 : 1 ≤ j) (hjg : j < (diffSubgroup a b).index)
          (w : ZMod (orderOf (b * a⁻¹))),
          e = (coordEquiv a b hgen (w, ⟨j, hjg⟩),
            coordEquiv a b hgen (w, ⟨j, hjg⟩) * (if useB j then b else a))) ∨
        (∃ z₁ z₂ : ZMod (orderOf (b * a⁻¹)), (z₁, z₂) ∈ pathArcSet M ∧
          e.1 = coordEquiv a b hgen (z₁, ⟨0, NeZero.pos _⟩) ∧
          (∃ ch : Bool,
            z₂ = z₁ + (coordT a b + ∑ j ∈ Finset.Ico 1 (diffSubgroup a b).index, step j) +
              (if ch then 1 else 0) ∧
            e.2 = e.1 * (if ch then b else a))) := by
  intro step
  induction M with
  | nil => exact absurd rfl hM
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hseg := liftSegment_chain_and_arcs a b hgen hg useB x
      refine ⟨?_, ?_, ?_, ?_, fun e he ↦
          .inl (hseg.2 e (by simpa [List.flatMap_singleton] using he))⟩
      · simpa [List.flatMap_singleton] using hseg.1
      · simp [liftSegment_length]
      · simp
      · simp only [List.flatMap_singleton, List.getLast?_singleton, Option.map_some,
          List.getLast?_eq_some_getLast (liftSegment_ne_nil a b hgen step x)]
        congr 1; exact liftSegment_getLast a b hgen step x
    | cons y ys =>
      have hys_ne : y :: ys ≠ [] := List.cons_ne_nil _ _
      have hsub_step : ∀ {z₁ z₂ : ZMod (orderOf (b * a⁻¹))},
          (z₁, z₂) ∈ pathArcSet (y :: ys) →
          ∃ ch : Bool,
            z₂ = z₁ + (coordT a b + ∑ j ∈ Finset.Ico 1 (diffSubgroup a b).index,
              (if useB j then coordR a b ^ j else 0)) + (if ch then 1 else 0) := fun hzw ↦
        hM_step (by
          rw [mem_pathArcSet_iff, List.tail_cons, List.zip_cons_cons, List.mem_cons]
          exact .inr hzw)
      obtain ⟨hPM_chain, hPM_len, hPM_head, hPM_last, hPM_arcs⟩ := ih hys_ne hsub_step
      have hxy_arc : (x, y) ∈ pathArcSet (x :: y :: ys) := by
        rw [mem_pathArcSet_iff, List.tail_cons, List.zip_cons_cons]; exact List.mem_cons_self ..
      obtain ⟨ch, hch⟩ := hM_step hxy_arc
      have hch_hd :
          (liftSegment a b hgen step y).head (liftSegment_ne_nil a b hgen step y) =
            (liftSegment a b hgen step x).getLast (liftSegment_ne_nil a b hgen step x) *
              (if ch then b else a) := by
        rw [liftSegment_head a b hgen hg, liftSegment_getLast a b hgen]
        cases ch
        · simp only [Bool.false_eq_true, ↓reduceIte, coordEquiv_mul_a]
          congr 1; apply Prod.ext
          · simp only [show (0 : ℕ) ≠ (diffSubgroup a b).index - 1 by omega, ↓reduceIte, add_zero]
            rw [hch]; simp [step]
          · apply Fin.ext; simp [Nat.mod_eq_of_lt hg]
        · simp only [↓reduceIte, coordEquiv_mul_b]
          congr 1; apply Prod.ext
          · simp only [show (0 : ℕ) ≠ (diffSubgroup a b).index - 1 by omega, ↓reduceIte, pow_zero]
            rw [hch]; simp [step]; ring
          · apply Fin.ext; simp [Nat.mod_eq_of_lt hg]
      have hseg := liftSegment_chain_and_arcs a b hgen hg useB x
      have hPM_ne := flatMap_liftSegment_ne_nil a b hgen step hys_ne
      have hbridge : (Digraph.cayley G {a, b}).Adj
          ((liftSegment a b hgen step x).getLast (liftSegment_ne_nil a b hgen step x))
          (((y :: ys).flatMap (liftSegment a b hgen step)).head hPM_ne) := by
        rw [hPM_head, List.head_cons, hch_hd, cayley_pair_adj]
        cases ch <;> [left; right] <;> simp
      refine ⟨isChain_append_of_ne_nil (liftSegment_ne_nil a b hgen step x) hPM_ne hseg.1 hPM_chain
          hbridge,
        ?_, ?_, ?_, ?_⟩
      · rw [List.flatMap_cons, List.length_append, liftSegment_length, hPM_len]
        simp only [List.length_cons]; ring
      · simp only [List.head_cons]
        exact List.head_append_of_ne_nil (liftSegment_ne_nil a b hgen step x)
      · rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _ hPM_ne, hPM_last,
          List.getLast?_cons_cons]
      · intro e he
        rw [List.flatMap_cons,
          pathArcSet_append_of_ne_nil _ _ (liftSegment_ne_nil a b hgen step x) hPM_ne] at he
        rcases he with ((he | he) | he)
        · exact .inl (hseg.2 e he)
        · right
          refine ⟨x, y, hxy_arc, ?_, ch, hch, ?_⟩
          · rw [he, liftSegment_getLast]
          · rw [he, hPM_head, List.head_cons, hch_hd]
        · rcases hPM_arcs e he with h | ⟨z₁, z₂, hzw, hz₁, ch', hch', he₂⟩
          · exact .inl h
          · right
            refine ⟨z₁, z₂, ?_, hz₁, ch', hch', he₂⟩
            rw [mem_pathArcSet_iff, List.tail_cons, List.zip_cons_cons, List.mem_cons]
            exact .inr hzw

private lemma flatMap_liftSegment_isSpanningDirectedPath {G : Type*} [Group G] [Fintype G]
    (a b : G) [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (hg : 2 ≤ (diffSubgroup a b).index) (useB : ℕ → Bool)
    (L : List (ZMod (orderOf (b * a⁻¹)))) (hL_len : L.length = orderOf (b * a⁻¹))
    (hL_nd : L.Nodup)
    (hL_step : ∀ {z₁ z₂ : ZMod (orderOf (b * a⁻¹))}, (z₁, z₂) ∈ pathArcSet L →
      ∃ ch : Bool,
        z₂ = z₁ + (coordT a b + ∑ j ∈ Finset.Ico 1 (diffSubgroup a b).index,
          (if useB j then coordR a b ^ j else 0)) + (if ch then 1 else 0)) :
    let step : ℕ → ZMod (orderOf (b * a⁻¹)) :=
      fun j ↦ if useB j then coordR a b ^ j else 0
    let P := L.flatMap (liftSegment a b hgen step)
    IsSpanningDirectedPath (Digraph.cayley G {a, b}) P ∧
      P.getLast? = L.getLast?.map (fun z ↦ coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩)) ∧
      ∀ e ∈ pathArcSet P,
        (∃ (j : ℕ) (_hj1 : 1 ≤ j) (hjg : j < (diffSubgroup a b).index)
          (w : ZMod (orderOf (b * a⁻¹))),
          e = (coordEquiv a b hgen (w, ⟨j, hjg⟩),
            coordEquiv a b hgen (w, ⟨j, hjg⟩) * (if useB j then b else a))) ∨
        (∃ z₁ z₂ : ZMod (orderOf (b * a⁻¹)), (z₁, z₂) ∈ pathArcSet L ∧
          e.1 = coordEquiv a b hgen (z₁, ⟨0, NeZero.pos _⟩) ∧
          (∃ ch : Bool,
            z₂ = z₁ + (coordT a b + ∑ j ∈ Finset.Ico 1 (diffSubgroup a b).index, step j) +
              (if ch then 1 else 0) ∧
            e.2 = e.1 * (if ch then b else a))) := by
  intro step P
  have hL_ne : L ≠ [] :=
    List.ne_nil_of_length_pos (by rw [hL_len]; exact NeZero.pos (orderOf (b * a⁻¹)))
  obtain ⟨hP_chain, hP_len, _, hP_last, hP_arcs⟩ :=
    flatMap_liftSegment_core a b hgen hg useB L hL_ne hL_step
  refine ⟨⟨⟨flatMap_liftSegment_ne_nil a b hgen step hL_ne,
    liftSegment_nodup_disjoint a b hgen step L hL_nd, hP_chain⟩, ?_⟩, hP_last, hP_arcs⟩
  rw [hP_len, hL_len, orderOf_diff_mul_index]

/-- Realization of adjacent cuts: if `s ∈ cutSpectrum q A` and `v ∈ cutSpectrum q (A - B)` with
`natDist s v ≤ 1`, then `E` extends to two arc-disjoint Hamiltonian paths in
`Digraph.cayley G {a, b}` terminating at `1` and `(b * a⁻¹) ^ h.val` in `diffSubgroup a b`. -/
theorem exists_prescribedCosetExtension_of_cutSpectrum {G : Type*} [Group G] [Fintype G]
    {a b : G} (hab : a ≠ b) [(diffSubgroup a b).Normal]
    (hgen : Subgroup.closure {a, b} = ⊤) (hg : 2 ≤ (diffSubgroup a b).index)
    (E : Finset ℕ) {s v : ℕ}
    (hs : s ∈ cutSpectrum (orderOf (b * a⁻¹))
      (returnResidue (orderOf (b * a⁻¹)) (coordR a b) (coordT a b)
        (E ∩ Finset.Ico 1 (diffSubgroup a b).index)))
    (hv : v ∈ cutSpectrum (orderOf (b * a⁻¹))
      (returnResidue (orderOf (b * a⁻¹)) (coordR a b) (coordT a b)
          (E ∩ Finset.Ico 1 (diffSubgroup a b).index) -
        stateB (orderOf (b * a⁻¹)) (diffSubgroup a b).index (coordR a b) (coordT a b)))
    (hd : natDist s v ≤ 1) :
    ∃ P₀ P₁ : List G, PrescribedCosetExtension a b E P₀ P₁ ∧
      P₀.getLast? = some 1 ∧
      P₁.getLast? = some ((b * a⁻¹) ^
        (if v < s then ((s - 1 : ℕ) : ZMod (orderOf (b * a⁻¹)))
         else (s : ZMod (orderOf (b * a⁻¹)))).val) := by
  classical
  set g := (diffSubgroup a b).index
  set q := orderOf (b * a⁻¹)
  set r := coordR a b
  set t := coordT a b
  set E' := E ∩ Finset.Ico 1 g
  set A := returnResidue q r t E'
  set B := stateB q g r t
  set C := A - B
  obtain ⟨hs1, hsq, _⟩ := mem_cutSpectrum_iff.mp hs
  obtain ⟨hv1, hvq, _⟩ := mem_cutSpectrum_iff.mp hv
  let useB₀ : ℕ → Bool := fun j ↦ decide (j ∈ E)
  let useB₁ : ℕ → Bool := fun j ↦ decide (j ∉ E)
  have hS₀ : t + ∑ j ∈ Finset.Ico 1 g, (if useB₀ j then r ^ j else 0) = A := by
    have hsum : ∑ j ∈ Finset.Ico 1 g, (if useB₀ j then r ^ j else 0) = ∑ j ∈ E', r ^ j := by
      rw [← Finset.sum_filter]; congr 1; ext j; simp [useB₀, E', and_comm]
    rw [hsum]; dsimp [A]; rw [returnResidue_def]
  have hS₁ : t + ∑ j ∈ Finset.Ico 1 g, (if useB₁ j then r ^ j else 0) = B - 1 - A := by
    have hsum : ∑ j ∈ Finset.Ico 1 g, (if useB₁ j then r ^ j else 0) =
        ∑ j ∈ Finset.Ico 1 g \ E', r ^ j := by
      rw [← Finset.sum_filter]; congr 1; ext j; simp [useB₁, E']
    have hadd := returnResidue_add_sdiff (q := q) (by omega : 1 ≤ g) r t
      (Finset.inter_subset_right : E' ⊆ Finset.Ico 1 g)
    rw [returnResidue_def, returnResidue_def] at hadd
    rw [hsum]; exact eq_sub_of_add_eq' hadd
  let L₀ := cutPathList q A s
  let h := terminalCutCoord q s v
  let L₁ := (cutPathList q C v).map fun x ↦ h - x
  have hL₀_span := cutPathList_isSpanningDirectedPath hs
  have hL₀_len : L₀.length = q := by rw [cutPathList_length]
  have hL₀_last := cutPathList_getLast? hs
  have hL₀_step : ∀ {z₁ z₂ : ZMod q}, (z₁, z₂) ∈ pathArcSet L₀ →
      ∃ ch : Bool, z₂ = z₁ + A + (if ch then 1 else 0) := by
    intro z₁ z₂ hzw
    have hmap := (mem_pathArcSet_cutPathList_iff hs).mp hzw
    have hz0 : z₁ ≠ 0 := by rintro rfl; rw [cutMap_zero] at hmap; simp at hmap
    by_cases hlt : z₁.val < s
    · rw [cutMap_of_ne_zero_of_val_lt hz0 hlt] at hmap
      exact ⟨false, (Option.some.inj hmap).symm.trans (by simp)⟩
    · rw [cutMap_of_ne_zero_of_le_val hz0 (Nat.not_lt.mp hlt)] at hmap
      exact ⟨true, (Option.some.inj hmap).symm.trans (by simp)⟩
  obtain ⟨hL₁_len, hL₁_nd, hL₁_last, hL₁_arc⟩ := pathArcSet_reflect_cutPathList hv h
  have hL₁_step : ∀ {z₁ z₂ : ZMod q}, (z₁, z₂) ∈ pathArcSet L₁ →
      ∃ ch : Bool, z₂ = z₁ + (B - 1 - A) + (if ch then 1 else 0) := by
    intro z₁ z₂ hzw
    obtain ⟨_, hz₂⟩ := hL₁_arc.mp hzw
    by_cases hlt : (h - z₁).val < v
    · simp only [hlt, ↓reduceIte] at hz₂
      refine ⟨true, hz₂.trans ?_⟩
      dsimp [C]; ring
    · simp only [hlt, ↓reduceIte] at hz₂
      refine ⟨false, hz₂.trans ?_⟩
      dsimp [C]; ring
  obtain ⟨hP₀_span, hP₀_last, hP₀_arcs⟩ :=
    flatMap_liftSegment_isSpanningDirectedPath a b hgen hg useB₀ L₀ hL₀_len hL₀_span.nodup
      (fun hzw ↦ by obtain ⟨ch, hch⟩ := hL₀_step hzw; exact ⟨ch, by rw [hS₀]; exact hch⟩)
  obtain ⟨hP₁_span, hP₁_last, hP₁_arcs⟩ :=
    flatMap_liftSegment_isSpanningDirectedPath a b hgen hg useB₁ L₁ hL₁_len hL₁_nd
      (fun hzw ↦ by obtain ⟨ch, hch⟩ := hL₁_step hzw; exact ⟨ch, by rw [hS₁]; exact hch⟩)
  set P₀ := L₀.flatMap (liftSegment a b hgen fun j ↦ if useB₀ j then r ^ j else 0)
  set P₁ := L₁.flatMap (liftSegment a b hgen fun j ↦ if useB₁ j then r ^ j else 0)
  have hlast₀ : P₀.getLast? = some 1 := by
    rw [hP₀_last, hL₀_last, Option.map_some, coordEquiv_apply]
    simp
  have hlast₁ : P₁.getLast? = some ((b * a⁻¹) ^ h.val) := by
    rw [hP₁_last, hL₁_last, Option.map_some, coordEquiv_apply]
    simp
  have hfact : Fact (1 < q) := ⟨two_le_orderOf_diff hab⟩
  have hdisj : Disjoint (pathArcSet P₀) (pathArcSet P₁) := by
    rw [Set.disjoint_left]
    intro e he₀ he₁
    rcases hP₀_arcs e he₀ with
        ⟨j₀, hj₀1, hj₀g, w₀, he₀_eq⟩ | ⟨z₀, z₀', hzw₀, he₁_0, ch₀, hch₀, he₂_0⟩ <;>
      rcases hP₁_arcs e he₁ with
        ⟨j₁, hj₁1, hj₁g, w₁, hEq⟩ | ⟨z₁, z₁', hzw₁, he₁_1, ch₁, hch₁, he₂_1⟩
    · have hEq' := he₀_eq.symm.trans hEq
      have htail := (coordEquiv a b hgen).injective (congrArg Prod.fst hEq')
      have hw_eq : w₀ = w₁ := congrArg Prod.fst htail
      have hj_eq : j₀ = j₁ := Fin.mk.inj (congrArg Prod.snd htail)
      subst hw_eq hj_eq
      have hhead := mul_left_cancel (congrArg Prod.snd hEq')
      by_cases hjE : j₀ ∈ E
      · simp only [useB₀, useB₁, hjE, decide_true, ↓reduceIte] at hhead
        exact hab hhead.symm
      · simp only [useB₀, useB₁, hjE, decide_false, Bool.false_eq_true, ↓reduceIte] at hhead
        exact hab hhead
    · have htail := (coordEquiv a b hgen).injective (he₁_1.symm.trans (congrArg Prod.fst he₀_eq))
      have hj_eq : 0 = j₀ := congrArg Fin.val (congrArg Prod.snd htail)
      omega
    · have htail := (coordEquiv a b hgen).injective (he₁_0.symm.trans (congrArg Prod.fst hEq))
      have hj_eq : 0 = j₁ := congrArg Fin.val (congrArg Prod.snd htail)
      omega
    · have hz_eq : z₀ = z₁ :=
        congrArg Prod.fst ((coordEquiv a b hgen).injective (he₁_0.symm.trans he₁_1))
      subst hz_eq
      have hhead := mul_left_cancel (he₂_0.symm.trans he₂_1)
      have hmap₀ := (mem_pathArcSet_cutPathList_iff hs).mp hzw₀
      obtain ⟨hzh, hz₁'⟩ := hL₁_arc.mp hzw₁
      have hz0 : z₀ ≠ 0 := by rintro rfl; rw [cutMap_zero] at hmap₀; simp at hmap₀
      have hiff := val_sub_lt_iff_of_natDist_le_one hs1 hsq hv1 hvq hd hz0 hzh
      have hch₀_val : ch₀ = decide (¬ z₀.val < s) := by
        rw [hS₀] at hch₀
        by_cases hlt : z₀.val < s
        · rw [cutMap_of_ne_zero_of_val_lt hz0 hlt] at hmap₀
          have hz₀' : z₀' = z₀ + A := (Option.some.inj hmap₀).symm
          rw [hz₀'] at hch₀; cases ch₀
          · simp [hlt]
          · simp only [↓reduceIte] at hch₀
            exact absurd (by calc (1 : ZMod q) = (z₀ + A + 1) - (z₀ + A) := by ring
              _ = (z₀ + A) - (z₀ + A) := by rw [← hch₀]
              _ = 0 := sub_self _) one_ne_zero
        · rw [cutMap_of_ne_zero_of_le_val hz0 (Nat.not_lt.mp hlt)] at hmap₀
          have hz₀' : z₀' = z₀ + A + 1 := (Option.some.inj hmap₀).symm
          rw [hz₀'] at hch₀; cases ch₀
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hch₀
            exact absurd (by calc (1 : ZMod q) = (z₀ + A + 1) - (z₀ + A) := by ring
              _ = (z₀ + A) - (z₀ + A) := by rw [hch₀]
              _ = 0 := sub_self _) one_ne_zero
          · simp [hlt]
      have hch₁_val : ch₁ = decide ((h - z₀).val < v) := by
        rw [hS₁] at hch₁
        by_cases hlt : (h - z₀).val < v
        · simp only [hlt, ↓reduceIte] at hz₁'; rw [hz₁'] at hch₁; cases ch₁
          · dsimp [C] at hch₁
            exact absurd (by calc (1 : ZMod q) =
                (z₀ - (A - B) - 0) - (z₀ + (B - 1 - A) + 0) := by ring
              _ = 0 := sub_eq_zero.mpr hch₁) one_ne_zero
          · simp [hlt]
        · simp only [hlt, ↓reduceIte] at hz₁'; rw [hz₁'] at hch₁; cases ch₁
          · simp [hlt]
          · dsimp [C] at hch₁
            exact absurd (by calc (1 : ZMod q) =
                (z₀ + (B - 1 - A) + 1) - (z₀ - (A - B) - 1) := by ring
              _ = 0 := sub_eq_zero.mpr hch₁.symm) one_ne_zero
      rw [hch₀_val, hch₁_val] at hhead
      by_cases hlt : z₀.val < s
      · have hlt' : (h - z₀).val < v := hiff.mp hlt
        simp only [hlt, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hlt',
          decide_true] at hhead
        exact hab hhead
      · have hlt' : ¬ (h - z₀).val < v := fun c ↦ hlt (hiff.mpr c)
        simp only [hlt, not_false_eq_true, decide_true, ↓reduceIte, hlt', decide_false,
          Bool.false_eq_true] at hhead
        exact hab hhead.symm
  refine ⟨P₀, P₁, ⟨⟨hP₀_span, hP₁_span, hdisj⟩, ⟨1, (diffSubgroup a b).one_mem, hlast₀⟩,
    ⟨(b * a⁻¹) ^ h.val, Subgroup.npow_mem_zpowers _ _, hlast₁⟩, ?_⟩, hlast₀, hlast₁⟩
  intro j hj1 hjg y hy
  have hL₀_all : ∀ z : ZMod q, z ∈ L₀ := mem_cutPathList hs
  have hL₁_all : ∀ z : ZMod q, z ∈ L₁ := fun z ↦
    List.mem_map.mpr ⟨h - z, mem_cutPathList hv _, by ring⟩
  have ha₀ := liftSegment_mem_arc_at a b hgen hg useB₀ L₀ hL₀_all hj1 hjg y hy
  have ha₁ := liftSegment_mem_arc_at a b hgen hg useB₁ L₁ hL₁_all hj1 hjg y hy
  by_cases hjE : j ∈ E
  · simp only [hjE, ↓reduceIte]
    simp only [useB₀, useB₁, hjE, decide_true, ↓reduceIte] at ha₀ ha₁
    exact ⟨ha₀, ha₁⟩
  · simp only [hjE, ↓reduceIte]
    simp only [useB₀, useB₁, hjE, decide_false, Bool.false_eq_true, ↓reduceIte] at ha₀ ha₁
    exact ⟨ha₀, ha₁⟩

end CutRealization

end Papers.arxiv_2610_03763
