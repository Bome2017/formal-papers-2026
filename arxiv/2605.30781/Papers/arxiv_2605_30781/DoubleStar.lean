module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bilal Ahmad Rather, "The NF-operator and the NF-Numbers of Simplicial Complexes",
   arXiv:2605.30781 (v1), https://arxiv.org/abs/2605.30781. Original paper copyright (c) 2026
   Bilal Ahmad Rather, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensor is implied. See README.md. -/

public import Papers.arxiv_2605_30781.DumbbellOrbit

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Double Stars, First Four $\delta_{\mathcal{NF}}$-Iterates, and NF-Number Formula

This module formalizes Section 5 of Bilal Ahmad Rather, *"The NF-operator and the NF-Numbers of
Simplicial Complexes"* (`arXiv:2605.30781v1`), including the double star family $D_{p,q}$ on
$p + q + 2$ vertices, its first three $\delta_{\mathcal{NF}}$-iterates, the Alexander-duality
bridge at step $4$ to the dumbbell graph $B_{p+1,q+1}$, the complete NF-number and labeled-period
determination for all $p, q \ge 1$ (`\label{thm:NFnumber-double-star}` via `DumbbellOrbit`), the
path specialization $D_{1,1} \cong P_4$, the $7$-step orbit of $D_{2,1}$, and explicit
counterexamples to Steps (1) and (4) of the source proof of Theorem 5.7.

## Main declarations

- `Papers.«arxiv-2605.30781».doubleStarGraph`, `Papers.«arxiv-2605.30781».doubleStarLeft`,
  `Papers.«arxiv-2605.30781».doubleStarRight`,
  `Papers.«arxiv-2605.30781».doubleStarLeavesA`, `Papers.«arxiv-2605.30781».doubleStarLeavesB`,
  `Papers.«arxiv-2605.30781».doubleStarBipMinusGraph`,
  `Papers.«arxiv-2605.30781».doubleStarDumbbellGraph`: $D_{p,q}$ on
  `Fin (p + 1) ⊕ Fin (q + 1)`, its vertex blocks, $K_{p+1,q+1} \setminus \{uv\}$, and $B_{p+1,q+1}$.
- `Papers.«arxiv-2605.30781».minCoverFinset_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».facetFinset_nfOperator_edgeComplex_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».minCoverFinset_nfOperator_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».facetFinset_iterate_two_edgeComplex_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».minCoverFinset_iterate_two_edgeComplex_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».facetFinset_iterate_three_edgeComplex_doubleStarGraph`: minimal covers
  and facets across the first three $\delta_{\mathcal{NF}}$-iterates of $D_{p,q}$.
- `Papers.«arxiv-2605.30781».iterate_three_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual`,
  `Papers.«arxiv-2605.30781».iterate_four_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual`,
  `Papers.«arxiv-2605.30781».doubleStarDumbbellGraph_eq_dumbbellGraph`,
  `Papers.«arxiv-2605.30781».nfNumber_doubleStarGraph_eq_nfNumber_doubleStarDumbbellGraph`,
  `labeledNFPeriod_doubleStarGraph_eq_labeledNFPeriod_doubleStarDumbbellGraph`:
  Alexander-duality bridge at steps $3$ and $4$ to `dumbbellGraph (p + 1) (q + 1)`.
- `Papers.«arxiv-2605.30781».nfNumber_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».nfNumber_doubleStarGraph_of_ne`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_doubleStarGraph_of_ne`: exact NF-number and labeled
  NF-period of $D_{p,q}$ for all $p, q \ge 1$ (`1` and `2` at `(1, 1)`, and `p + q + 4` elsewhere).
- `Papers.«arxiv-2605.30781».doubleStarOneOneIsoPathFour`,
  `Papers.«arxiv-2605.30781».nfNumber_doubleStarGraph_one_one`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_doubleStarGraph_one_one`: $D_{1,1} \cong P_4$,
  $\mathcal{NF}(D_{1,1}) = 1$, and labeled period $2$.
- `Papers.«arxiv-2605.30781».facetFinset_edgeComplex_doubleStarTwoOne` through
  `Papers.«arxiv-2605.30781».iterate_seven_edgeComplex_doubleStarTwoOne`,
  `Papers.«arxiv-2605.30781».nfNumber_doubleStarTwoOne`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_doubleStarTwoOne`:
  full $7$-step trace of $D_{2,1}$ and $\mathcal{NF}(D_{2,1}) = 7$.
- `Papers.«arxiv-2605.30781».leftRightPermSubgroup`,
  `Papers.«arxiv-2605.30781».not_isSubgroupInvariant_edgeComplex_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».not_isSubgroupInvariant_iterate_nfOperator_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».exists_same_block_card_facet_and_notMem_doubleStarTwoOne`,
  `Papers.«arxiv-2605.30781».doubleStarSourceWord`,
  `Papers.«arxiv-2605.30781».doubleStarSourceWord_length_and_counts`:
  counterexamples to Step (1) and the Step (4) boundary-word length claim of the source proof of
  Theorem 5.7.

## Source correspondence

Source file: `Nf_number_of_simplicial_complex.tex`.

- `\label{section 5}` (lines 962–964): `Papers.«arxiv-2605.30781».doubleStarGraph`,
  `Papers.«arxiv-2605.30781».doubleStarLeft`, `Papers.«arxiv-2605.30781».doubleStarRight`,
  `Papers.«arxiv-2605.30781».doubleStarLeavesA`,
  `Papers.«arxiv-2605.30781».doubleStarLeavesB`.
- `\label{lem:mincov-double-star}` (lines 965–995):
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_doubleStarGraph_iff`,
  `Papers.«arxiv-2605.30781».minCoverFinset_doubleStarGraph`.
- `\label{prop:NF1-double-star}` (lines 999–1030):
  `Papers.«arxiv-2605.30781».facetFinset_nfOperator_edgeComplex_doubleStarGraph`.
- `\label{lem:mincov-Delta1}` (lines 1034–1074):
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_nfOperator_doubleStarGraph_iff`,
  `Papers.«arxiv-2605.30781».minCoverFinset_nfOperator_doubleStarGraph`.
- Unlabelled Proposition (lines 1078–1092):
  `Papers.«arxiv-2605.30781».mem_facetFinset_iterate_two_edgeComplex_doubleStarGraph_iff`,
  `Papers.«arxiv-2605.30781».facetFinset_iterate_two_edgeComplex_doubleStarGraph`.
- `\label{lem:mincov-Delta2}` (lines 1099–1165):
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_iterate_two_edgeComplex_doubleStarGraph_iff`,
  `Papers.«arxiv-2605.30781».minCoverFinset_iterate_two_edgeComplex_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».minCoverFinset_iterate_two_doubleStarGraph_eq_facetFinset`.
- Unlabelled Proposition (lines 1169–1183):
  `Papers.«arxiv-2605.30781».mem_facetFinset_iterate_three_edgeComplex_doubleStarGraph_iff`,
  `Papers.«arxiv-2605.30781».facetFinset_iterate_three_edgeComplex_doubleStarGraph`.
- `\label{thm:NFnumber-double-star}` (lines 1187–1272):
  `Papers.«arxiv-2605.30781».nfNumber_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».nfNumber_doubleStarGraph_of_ne`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_doubleStarGraph_of_ne`,
  `Papers.«arxiv-2605.30781».doubleStarOneOneIsoPathFour`,
  `Papers.«arxiv-2605.30781».nfNumber_doubleStarGraph_one_one`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_doubleStarGraph_one_one`, and proof-step refutations
  `Papers.«arxiv-2605.30781».not_isSubgroupInvariant_edgeComplex_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».not_isSubgroupInvariant_iterate_nfOperator_doubleStarGraph`,
  `Papers.«arxiv-2605.30781».doubleStarSourceWord_length_and_counts`.
- `\label{ex:D21}` (lines 1295–1376): complete `k = 0..7` trace and
  `Papers.«arxiv-2605.30781».nfNumber_doubleStarTwoOne`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_doubleStarTwoOne`.
-/

public section

namespace Papers.arxiv_2605_30781

/-! ### 1. Double Star Graph, Auxiliary Graphs, and Vertex Partitions -/

section DoubleStarDefs

/-- The double star graph $D_{p,q}$ on `Fin (p + 1) ⊕ Fin (q + 1)`, with central vertices
$v = \mathrm{inl}\,0$ and $u = \mathrm{inr}\,0$, leaves $a_{i+1} = \mathrm{inl}\,i.\mathrm{succ}$
adjacent to $u$, leaves $b_{j+1} = \mathrm{inr}\,j.\mathrm{succ}$ adjacent to $v$, and bridge
$\{v, u\}$. -/
def doubleStarGraph (p q : ℕ) : SimpleGraph (Fin (p + 1) ⊕ Fin (q + 1)) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => i = 0 ∨ j = 0
    | Sum.inr j, Sum.inl i => i = 0 ∨ j = 0
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Definitional formula for `Papers.«arxiv-2605.30781».doubleStarGraph`. -/
lemma doubleStarGraph_def (p q : ℕ) :
    doubleStarGraph p q =
      { Adj := fun x y ↦ match x, y with
          | Sum.inl i, Sum.inr j => i = 0 ∨ j = 0 | Sum.inr j, Sum.inl i => i = 0 ∨ j = 0
          | Sum.inl _, Sum.inl _ => False | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
        loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ } := (rfl)

@[simp, grind =] lemma doubleStarGraph_adj_inl_inl {p q : ℕ} (i₁ i₂ : Fin (p + 1)) :
    (doubleStarGraph p q).Adj (Sum.inl i₁) (Sum.inl i₂) ↔ False := Iff.rfl
@[simp, grind =] lemma doubleStarGraph_adj_inr_inr {p q : ℕ} (j₁ j₂ : Fin (q + 1)) :
    (doubleStarGraph p q).Adj (Sum.inr j₁) (Sum.inr j₂) ↔ False := Iff.rfl
@[simp, grind =] lemma doubleStarGraph_adj_inl_inr {p q : ℕ} (i : Fin (p + 1)) (j : Fin (q + 1)) :
    (doubleStarGraph p q).Adj (Sum.inl i) (Sum.inr j) ↔ i = 0 ∨ j = 0 := Iff.rfl
@[simp, grind =] lemma doubleStarGraph_adj_inr_inl {p q : ℕ} (j : Fin (q + 1)) (i : Fin (p + 1)) :
    (doubleStarGraph p q).Adj (Sum.inr j) (Sum.inl i) ↔ i = 0 ∨ j = 0 := Iff.rfl

/-- Almost-complete bipartite graph $K_{p+1,q+1} \setminus \{uv\}$ on `Fin (p + 1) ⊕ Fin (q + 1)`.
-/
def doubleStarBipMinusGraph (p q : ℕ) : SimpleGraph (Fin (p + 1) ⊕ Fin (q + 1)) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => ¬ (i = 0 ∧ j = 0) | Sum.inr j, Sum.inl i => ¬ (i = 0 ∧ j = 0)
    | Sum.inl _, Sum.inl _ => False | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Definitional formula for `Papers.«arxiv-2605.30781».doubleStarBipMinusGraph`. -/
lemma doubleStarBipMinusGraph_def (p q : ℕ) :
    doubleStarBipMinusGraph p q =
      { Adj := fun x y ↦ match x, y with
          | Sum.inl i, Sum.inr j => ¬ (i = 0 ∧ j = 0) | Sum.inr j, Sum.inl i => ¬ (i = 0 ∧ j = 0)
          | Sum.inl _, Sum.inl _ => False | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
        loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ } := (rfl)

@[simp, grind =] lemma doubleStarBipMinusGraph_adj_inl_inl {p q : ℕ} (i₁ i₂ : Fin (p + 1)) :
    (doubleStarBipMinusGraph p q).Adj (Sum.inl i₁) (Sum.inl i₂) ↔ False := Iff.rfl
@[simp, grind =] lemma doubleStarBipMinusGraph_adj_inr_inr {p q : ℕ} (j₁ j₂ : Fin (q + 1)) :
    (doubleStarBipMinusGraph p q).Adj (Sum.inr j₁) (Sum.inr j₂) ↔ False := Iff.rfl
@[simp, grind =] lemma doubleStarBipMinusGraph_adj_inl_inr {p q : ℕ}
    (i : Fin (p + 1)) (j : Fin (q + 1)) :
    (doubleStarBipMinusGraph p q).Adj (Sum.inl i) (Sum.inr j) ↔ ¬ (i = 0 ∧ j = 0) := Iff.rfl
@[simp, grind =] lemma doubleStarBipMinusGraph_adj_inr_inl {p q : ℕ}
    (j : Fin (q + 1)) (i : Fin (p + 1)) :
    (doubleStarBipMinusGraph p q).Adj (Sum.inr j) (Sum.inl i) ↔ ¬ (i = 0 ∧ j = 0) := Iff.rfl

/-- Dumbbell graph $B_{p+1,q+1}$ on `Fin (p + 1) ⊕ Fin (q + 1)` with cliques on both summands
and bridge `{Sum.inl 0, Sum.inr 0}`. -/
def doubleStarDumbbellGraph (p q : ℕ) : SimpleGraph (Fin (p + 1) ⊕ Fin (q + 1)) where
  Adj x y := match x, y with
    | Sum.inl i₁, Sum.inl i₂ => i₁ ≠ i₂ | Sum.inr j₁, Sum.inr j₂ => j₁ ≠ j₂
    | Sum.inl i, Sum.inr j => i = 0 ∧ j = 0 | Sum.inr j, Sum.inl i => i = 0 ∧ j = 0
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [ne_comm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h rfl⟩

/-- Definitional formula for `Papers.«arxiv-2605.30781».doubleStarDumbbellGraph`. -/
lemma doubleStarDumbbellGraph_def (p q : ℕ) :
    doubleStarDumbbellGraph p q =
      { Adj := fun x y ↦ match x, y with
          | Sum.inl i₁, Sum.inl i₂ => i₁ ≠ i₂ | Sum.inr j₁, Sum.inr j₂ => j₁ ≠ j₂
          | Sum.inl i, Sum.inr j => i = 0 ∧ j = 0 | Sum.inr j, Sum.inl i => i = 0 ∧ j = 0
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [ne_comm]⟩
        loopless := ⟨fun x h ↦ by cases x <;> exact h rfl⟩ } := (rfl)

@[simp, grind =] lemma doubleStarDumbbellGraph_adj_inl_inl {p q : ℕ} (i₁ i₂ : Fin (p + 1)) :
    (doubleStarDumbbellGraph p q).Adj (Sum.inl i₁) (Sum.inl i₂) ↔ i₁ ≠ i₂ := Iff.rfl
@[simp, grind =] lemma doubleStarDumbbellGraph_adj_inr_inr {p q : ℕ} (j₁ j₂ : Fin (q + 1)) :
    (doubleStarDumbbellGraph p q).Adj (Sum.inr j₁) (Sum.inr j₂) ↔ j₁ ≠ j₂ := Iff.rfl
@[simp, grind =] lemma doubleStarDumbbellGraph_adj_inl_inr {p q : ℕ}
    (i : Fin (p + 1)) (j : Fin (q + 1)) :
    (doubleStarDumbbellGraph p q).Adj (Sum.inl i) (Sum.inr j) ↔ i = 0 ∧ j = 0 := Iff.rfl
@[simp, grind =] lemma doubleStarDumbbellGraph_adj_inr_inl {p q : ℕ}
    (j : Fin (q + 1)) (i : Fin (p + 1)) :
    (doubleStarDumbbellGraph p q).Adj (Sum.inr j) (Sum.inl i) ↔ i = 0 ∧ j = 0 := Iff.rfl

/-- Left vertex block $L = A \cup \{v\}$ of `doubleStarGraph p q`. -/
def doubleStarLeft (p q : ℕ) : Finset (Fin (p + 1) ⊕ Fin (q + 1)) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».doubleStarLeft`. -/
lemma doubleStarLeft_def (p q : ℕ) :
    doubleStarLeft p q = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := (rfl)
@[simp, grind =] lemma mem_doubleStarLeft {p q : ℕ} {x : Fin (p + 1) ⊕ Fin (q + 1)} :
    x ∈ doubleStarLeft p q ↔ ∃ i : Fin (p + 1), x = Sum.inl i := by
  simp [doubleStarLeft_def, eq_comm]
@[simp] lemma card_doubleStarLeft (p q : ℕ) : (doubleStarLeft p q).card = p + 1 := by
  simp [doubleStarLeft_def]

/-- Right vertex block $R = B \cup \{u\}$ of `doubleStarGraph p q`. -/
def doubleStarRight (p q : ℕ) : Finset (Fin (p + 1) ⊕ Fin (q + 1)) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».doubleStarRight`. -/
lemma doubleStarRight_def (p q : ℕ) :
    doubleStarRight p q = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := (rfl)
@[simp, grind =] lemma mem_doubleStarRight {p q : ℕ} {x : Fin (p + 1) ⊕ Fin (q + 1)} :
    x ∈ doubleStarRight p q ↔ ∃ j : Fin (q + 1), x = Sum.inr j := by
  simp [doubleStarRight_def, eq_comm]
@[simp] lemma card_doubleStarRight (p q : ℕ) : (doubleStarRight p q).card = q + 1 := by
  simp [doubleStarRight_def]

/-- Left leaf set $A = \{a_1, \dots, a_p\}$ of `doubleStarGraph p q`. -/
def doubleStarLeavesA (p q : ℕ) : Finset (Fin (p + 1) ⊕ Fin (q + 1)) :=
  Finset.univ.map ⟨fun i : Fin p ↦ Sum.inl i.succ, fun _ _ h ↦ Fin.succ_inj.mp (Sum.inl.inj h)⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».doubleStarLeavesA`. -/
lemma doubleStarLeavesA_def (p q : ℕ) :
    doubleStarLeavesA p q = Finset.univ.map
      ⟨fun i : Fin p ↦ Sum.inl i.succ, fun _ _ h ↦ Fin.succ_inj.mp (Sum.inl.inj h)⟩ := (rfl)
@[simp, grind =] lemma mem_doubleStarLeavesA {p q : ℕ} {x : Fin (p + 1) ⊕ Fin (q + 1)} :
    x ∈ doubleStarLeavesA p q ↔ ∃ i : Fin p, x = Sum.inl i.succ := by
  rw [doubleStarLeavesA_def, Finset.mem_map]
  exact exists_congr fun _ ↦ ⟨fun h ↦ h.2.symm, fun h ↦ ⟨Finset.mem_univ _, h.symm⟩⟩
@[simp] lemma card_doubleStarLeavesA (p q : ℕ) : (doubleStarLeavesA p q).card = p := by
  simp [doubleStarLeavesA_def]

/-- Right leaf set $B = \{b_1, \dots, b_q\}$ of `doubleStarGraph p q`. -/
def doubleStarLeavesB (p q : ℕ) : Finset (Fin (p + 1) ⊕ Fin (q + 1)) :=
  Finset.univ.map ⟨fun j : Fin q ↦ Sum.inr j.succ, fun _ _ h ↦ Fin.succ_inj.mp (Sum.inr.inj h)⟩
/-- Definitional formula for `Papers.«arxiv-2605.30781».doubleStarLeavesB`. -/
lemma doubleStarLeavesB_def (p q : ℕ) :
    doubleStarLeavesB p q = Finset.univ.map
      ⟨fun j : Fin q ↦ Sum.inr j.succ, fun _ _ h ↦ Fin.succ_inj.mp (Sum.inr.inj h)⟩ := (rfl)
@[simp, grind =] lemma mem_doubleStarLeavesB {p q : ℕ} {x : Fin (p + 1) ⊕ Fin (q + 1)} :
    x ∈ doubleStarLeavesB p q ↔ ∃ j : Fin q, x = Sum.inr j.succ := by
  rw [doubleStarLeavesB_def, Finset.mem_map]
  exact exists_congr fun _ ↦ ⟨fun h ↦ h.2.symm, fun h ↦ ⟨Finset.mem_univ _, h.symm⟩⟩
@[simp] lemma card_doubleStarLeavesB (p q : ℕ) : (doubleStarLeavesB p q).card = q := by
  simp [doubleStarLeavesB_def]

@[simp] lemma insert_inl_zero_doubleStarLeavesA (p q : ℕ) :
    insert (Sum.inl 0) (doubleStarLeavesA p q) = doubleStarLeft p q := by
  ext x; simp only [Finset.mem_insert, mem_doubleStarLeavesA, mem_doubleStarLeft]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ hi ▸ Fin.cases (Or.inl rfl) (fun k ↦ Or.inr ⟨k, rfl⟩) i⟩
  rintro (rfl | ⟨i, rfl⟩)
  · exact ⟨0, rfl⟩
  · exact ⟨i.succ, rfl⟩

@[simp] lemma insert_inr_zero_doubleStarLeavesB (p q : ℕ) :
    insert (Sum.inr 0) (doubleStarLeavesB p q) = doubleStarRight p q := by
  ext x; simp only [Finset.mem_insert, mem_doubleStarLeavesB, mem_doubleStarRight]
  refine ⟨?_, fun ⟨j, hj⟩ ↦ hj ▸ Fin.cases (Or.inl rfl) (fun k ↦ Or.inr ⟨k, rfl⟩) j⟩
  rintro (rfl | ⟨j, rfl⟩)
  · exact ⟨0, rfl⟩
  · exact ⟨j.succ, rfl⟩

@[simp] lemma sdiff_doubleStarLeft (p q : ℕ) :
    Finset.univ \ doubleStarLeft p q = doubleStarRight p q := by ext x; cases x <;> simp

@[simp] lemma sdiff_doubleStarRight (p q : ℕ) :
    Finset.univ \ doubleStarRight p q = doubleStarLeft p q := by ext x; cases x <;> simp

lemma sdiff_pair_zero_doubleStar (p q : ℕ) :
    Finset.univ \ ({Sum.inl 0, Sum.inr 0} : Finset (Fin (p + 1) ⊕ Fin (q + 1))) =
      doubleStarLeavesA p q ∪ doubleStarLeavesB p q := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, Finset.mem_union, mem_doubleStarLeavesA, mem_doubleStarLeavesB]
  cases x with
  | inl i => rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
      simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  | inr j => rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩ <;>
      simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

lemma disjoint_doubleStarLeft_doubleStarRight (p q : ℕ) :
    Disjoint (doubleStarLeft p q) (doubleStarRight p q) :=
  Finset.disjoint_left.mpr fun _ hxL hxR ↦ by
    obtain ⟨_, rfl⟩ := mem_doubleStarLeft.mp hxL
    obtain ⟨_, hj⟩ := mem_doubleStarRight.mp hxR; cases hj

private lemma isComplexCover_iff' {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : LowerSet (Finset V)} {C : Finset V} :
    IsComplexCover Δ C ↔ ∀ F ∈ facetFinset Δ, (C ∩ F).Nonempty := by convert isComplexCover_iff

private lemma mem_facetFinset_edgeComplex_iff' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset V} :
    F ∈ facetFinset (edgeComplex G) ↔ ∃ u v, G.Adj u v ∧ F = {u, v} := by
  convert mem_facetFinset_edgeComplex_iff

private lemma pair_mem_edgeComplex_iff' {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    ({u, v} : Finset V) ∈ edgeComplex G ↔ G.Adj u v := by convert pair_mem_edgeComplex_iff hne

private lemma eq_other_of_subset_pair_not_mem {V : Type*} [DecidableEq V]
    {w x y : V} {D : Finset V} (hwC : w ∈ ({x, y} : Finset V))
    (hDC : D ⊆ {x, y}) (hwD : w ∉ D) :
    ∀ z ∈ D, z = (if w = x then y else x) := fun z hzD ↦ by
  have hzC : z = x ∨ z = y := by simpa using hDC hzD
  have hzw : z ≠ w := fun h ↦ hwD (h ▸ hzD)
  split_ifs with hwx
  · subst hwx; exact hzC.resolve_left hzw
  · have hwy : w = y := (Finset.mem_insert.mp hwC).resolve_left hwx |> Finset.mem_singleton.mp
    subst hwy; exact hzC.resolve_right hzw

private lemma facetFinset_nfOperator_eq_image {V : Type*} [Fintype V] [DecidableEq V]
    (Δ : LowerSet (Finset V)) :
    facetFinset (nfOperator Δ) = (minCoverFinset Δ).image (fun C ↦ Finset.univ \ C) := by
  ext F; rw [facetFinset_nfOperator]; simp [Finset.ext_iff]

private lemma facetFinset_finsetAlexanderDual_nfOperator_eq_image {V : Type*} [Fintype V]
    [DecidableEq V] (Δ : LowerSet (Finset V)) :
    facetFinset (finsetAlexanderDual (nfOperator Δ)) =
      (facetFinset Δ).image (fun F ↦ Finset.univ \ F) := by
  ext G; rw [facetFinset_finsetAlexanderDual_nfOperator]; simp [Finset.ext_iff]

private lemma minCoverFinset_eq_of_checks {V : Type*} [Fintype V]
    {Δ : LowerSet (Finset V)} {M : Finset (Finset V)}
    (hcov : ∀ C ∈ M, IsComplexCover Δ C)
    (hmin : ∀ C ∈ M, ∀ ⦃D : Finset V⦄, D ⊆ C → ¬ C ⊆ D → ¬ IsComplexCover Δ D)
    (hsub : ∀ C : Finset V, IsComplexCover Δ C → ∃ D ∈ M, D ⊆ C) :
    minCoverFinset Δ = M := by
  ext C; rw [mem_minCoverFinset_iff, isMinComplexCover_iff]
  refine ⟨fun ⟨hC, hCmin⟩ ↦ ?_, fun hCM ↦ ⟨hcov C hCM, fun D hD hDC ↦ ?_⟩⟩
  · obtain ⟨D, hDM, hDC⟩ := hsub C hC
    exact (Finset.Subset.antisymm (hCmin (hcov D hDM) hDC) hDC) ▸ hDM
  · by_contra hnot; exact hmin C hCM hDC hnot hD

end DoubleStarDefs

/-! ### 2. Minimal Covers, First Three Iterates, and Alexander-Duality Bridge -/

section DoubleStarIterates

private lemma isVertexCover_doubleStarGraph_iff {p q : ℕ}
    {C : Finset (Fin (p + 1) ⊕ Fin (q + 1))} :
    (doubleStarGraph p q).IsVertexCover (C : Set (Fin (p + 1) ⊕ Fin (q + 1))) ↔
      (Sum.inl 0 ∈ C ∨ Sum.inr 0 ∈ C) ∧
      (∀ i : Fin p, Sum.inr 0 ∈ C ∨ Sum.inl i.succ ∈ C) ∧
      (∀ j : Fin q, Sum.inl 0 ∈ C ∨ Sum.inr j.succ ∈ C) := by
  refine ⟨fun h ↦ ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨h0, hA, hB⟩ x y hadj ↦ ?_⟩
  · simpa [Finset.mem_coe] using h ((doubleStarGraph_adj_inl_inr 0 0).mpr (Or.inl rfl))
  · simpa [Finset.mem_coe, or_comm] using h
      ((doubleStarGraph_adj_inl_inr i.succ 0).mpr (Or.inr rfl))
  · simpa [Finset.mem_coe] using h ((doubleStarGraph_adj_inl_inr 0 j.succ).mpr (Or.inl rfl))
  · cases x <;> cases y
    · simp at hadj
    · rename_i i j
      rcases (doubleStarGraph_adj_inl_inr i j).mp hadj with rfl | rfl
      · exact Fin.cases (by simpa [Finset.mem_coe] using h0)
          (fun k ↦ by simpa [Finset.mem_coe] using hB k) j
      · exact Fin.cases (by simpa [Finset.mem_coe] using h0)
          (fun k ↦ by simpa [Finset.mem_coe, or_comm] using hA k) i
    · rename_i j i
      rcases (doubleStarGraph_adj_inr_inl j i).mp hadj with rfl | rfl
      · exact Fin.cases (by simpa [Finset.mem_coe, or_comm] using h0)
          (fun k ↦ by simpa [Finset.mem_coe, or_comm] using hB k) j
      · exact Fin.cases (by simpa [Finset.mem_coe, or_comm] using h0)
          (fun k ↦ by simpa [Finset.mem_coe] using hA k) i
    · simp at hadj

/-- Minimal vertex covers of the double star $D_{p,q}$ ($p, q \ge 1$) are `{v, u}`,
`{u} ∪ B`, and `{v} ∪ A`. -/
theorem minCoverFinset_doubleStarGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    minCoverFinset (edgeComplex (doubleStarGraph p q)) =
      {({Sum.inl 0, Sum.inr 0} : Finset (Fin (p + 1) ⊕ Fin (q + 1))),
        doubleStarRight p q, doubleStarLeft p q} := by
  refine minCoverFinset_eq_of_checks ?_ ?_ ?_
  · intro C hC
    rw [isComplexCover_edgeComplex_iff, isVertexCover_doubleStarGraph_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact ⟨Or.inl (by simp), fun _ ↦ Or.inl (by simp), fun _ ↦ Or.inl (by simp)⟩
    · exact ⟨Or.inr (by simp), fun _ ↦ Or.inl (by simp), fun _ ↦ Or.inr (by simp)⟩
    · exact ⟨Or.inl (by simp), fun _ ↦ Or.inr (by simp), fun _ ↦ Or.inl (by simp)⟩
  · intro C hC D hDC hnot hcov
    obtain ⟨x, hxC, hxD⟩ := Finset.not_subset.mp hnot
    rw [isComplexCover_edgeComplex_iff, isVertexCover_doubleStarGraph_iff] at hcov
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
      rcases hxC with rfl | rfl
      · rcases hcov.2.2 ⟨0, hq⟩ with h | h <;> [exact hxD h;
          exact absurd (hDC h) (by simp)]
      · rcases hcov.2.1 ⟨0, hp⟩ with h | h <;> [exact hxD h;
          exact absurd (hDC h) (by simp)]
    · obtain ⟨j, rfl⟩ := mem_doubleStarRight.mp hxC
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
        [rcases hcov.1 with h | h; rcases hcov.2.2 k with h | h]
      · cases (mem_doubleStarRight.mp (hDC h)).choose_spec
      · exact hxD h
      · cases (mem_doubleStarRight.mp (hDC h)).choose_spec
      · exact hxD h
    · obtain ⟨i, rfl⟩ := mem_doubleStarLeft.mp hxC
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
        [rcases hcov.1 with h | h; rcases hcov.2.1 k with h | h]
      · exact hxD h
      · cases (mem_doubleStarLeft.mp (hDC h)).choose_spec
      · cases (mem_doubleStarLeft.mp (hDC h)).choose_spec
      · exact hxD h
  · intro C hC
    rw [isComplexCover_edgeComplex_iff, isVertexCover_doubleStarGraph_iff] at hC
    by_cases hu : Sum.inr 0 ∈ C
    · by_cases hv : Sum.inl 0 ∈ C
      · refine ⟨{Sum.inl 0, Sum.inr 0}, by simp, fun x hx ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · refine ⟨doubleStarRight p q, by simp, fun x hx ↦ ?_⟩
        obtain ⟨j, rfl⟩ := mem_doubleStarRight.mp hx
        exact Fin.cases hu (fun k ↦ (hC.2.2 k).resolve_left hv) j
    · refine ⟨doubleStarLeft p q, by simp, fun x hx ↦ ?_⟩
      obtain ⟨i, rfl⟩ := mem_doubleStarLeft.mp hx
      exact Fin.cases (hC.1.resolve_right hu) (fun k ↦ (hC.2.1 k).resolve_left hu) i

/-- Characterization of minimal vertex covers of `edgeComplex (doubleStarGraph p q)`. -/
theorem mem_minCoverFinset_doubleStarGraph_iff {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {C : Finset (Fin (p + 1) ⊕ Fin (q + 1))} :
    C ∈ minCoverFinset (edgeComplex (doubleStarGraph p q)) ↔
      C = {Sum.inl 0, Sum.inr 0} ∨
        C = insert (Sum.inr 0) (doubleStarLeavesB p q) ∨
        C = insert (Sum.inl 0) (doubleStarLeavesA p q) := by
  rw [minCoverFinset_doubleStarGraph hp hq, insert_inr_zero_doubleStarLeavesB,
    insert_inl_zero_doubleStarLeavesA]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Facets of the first NF-iterate $\Delta_1 = \delta_{\mathcal{NF}}(\Delta(D_{p,q}))$ are
`A ∪ B`, `A ∪ {v}`, and `B ∪ {u}`. -/
theorem facetFinset_nfOperator_edgeComplex_doubleStarGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    facetFinset (nfOperator (edgeComplex (doubleStarGraph p q))) =
      {doubleStarLeavesA p q ∪ doubleStarLeavesB p q, doubleStarLeft p q, doubleStarRight p q} := by
  rw [facetFinset_nfOperator_eq_image, minCoverFinset_doubleStarGraph hp hq]
  simp only [Finset.image_insert, Finset.image_singleton, sdiff_pair_zero_doubleStar,
    sdiff_doubleStarRight, sdiff_doubleStarLeft]

private lemma mem_facetFinset_edgeComplex_doubleStarBipMinusGraph_iff {p q : ℕ}
    {C : Finset (Fin (p + 1) ⊕ Fin (q + 1))} :
    C ∈ facetFinset (edgeComplex (doubleStarBipMinusGraph p q)) ↔
      (∃ i : Fin p, C = {Sum.inr 0, Sum.inl i.succ}) ∨
      (∃ j : Fin q, C = {Sum.inl 0, Sum.inr j.succ}) ∨
      (∃ (i : Fin p) (j : Fin q), C = {Sum.inl i.succ, Sum.inr j.succ}) := by
  rw [mem_facetFinset_edgeComplex_iff']
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hadj, rfl⟩
    cases x <;> cases y
    · simp at hadj
    · rename_i i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
      · simp at hadj
      · exact Or.inr (Or.inl ⟨l, rfl⟩)
      · exact Or.inl ⟨k, Finset.pair_comm _ _⟩
      · exact Or.inr (Or.inr ⟨k, l, rfl⟩)
    · rename_i j i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
      · simp at hadj
      · exact Or.inr (Or.inl ⟨l, Finset.pair_comm _ _⟩)
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr (Or.inr ⟨k, l, Finset.pair_comm _ _⟩)
    · simp at hadj
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact ⟨Sum.inr 0, Sum.inl i.succ, by simp [Fin.succ_ne_zero], rfl⟩
    · exact ⟨Sum.inl 0, Sum.inr j.succ, by simp [Fin.succ_ne_zero], rfl⟩
    · exact ⟨Sum.inl i.succ, Sum.inr j.succ, by simp [Fin.succ_ne_zero], rfl⟩

/-- Minimal vertex covers of $\Delta_1 = \delta_{\mathcal{NF}}(\Delta(D_{p,q}))$ coincide with the
edge facets of $K_{p+1,q+1} \setminus \{uv\}$. -/
theorem minCoverFinset_nfOperator_doubleStarGraph_eq_facetFinset {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    minCoverFinset (nfOperator (edgeComplex (doubleStarGraph p q))) =
      facetFinset (edgeComplex (doubleStarBipMinusGraph p q)) := by
  refine minCoverFinset_eq_of_checks ?_ ?_ ?_
  · intro C hC
    rw [isComplexCover_iff']
    intro F hF
    simp only [facetFinset_nfOperator_edgeComplex_doubleStarGraph hp hq, Finset.mem_insert,
      Finset.mem_singleton] at hF
    rcases mem_facetFinset_edgeComplex_doubleStarBipMinusGraph_iff.mp hC with
      ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩ <;>
      rcases hF with rfl | rfl | rfl
    · exact ⟨Sum.inl i.succ, Finset.mem_inter.mpr ⟨by simp, Finset.mem_union_left _ (by simp)⟩⟩
    · exact ⟨Sum.inl i.succ, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
    · exact ⟨Sum.inr 0, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
    · exact ⟨Sum.inr j.succ, Finset.mem_inter.mpr ⟨by simp, Finset.mem_union_right _ (by simp)⟩⟩
    · exact ⟨Sum.inl 0, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
    · exact ⟨Sum.inr j.succ, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
    · exact ⟨Sum.inl i.succ, Finset.mem_inter.mpr ⟨by simp, Finset.mem_union_left _ (by simp)⟩⟩
    · exact ⟨Sum.inl i.succ, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
    · exact ⟨Sum.inr j.succ, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
  · intro C hC D hDC hnot hcov
    obtain ⟨w, hwC, hwD⟩ := Finset.not_subset.mp hnot
    obtain ⟨x, y, _, rfl⟩ := mem_facetFinset_edgeComplex_iff'.mp hC
    rw [isComplexCover_iff', facetFinset_nfOperator_edgeComplex_doubleStarGraph hp hq] at hcov
    have hD_sub := eq_other_of_subset_pair_not_mem hwC hDC hwD
    cases hpt : (if w = x then y else x) with
    | inl i =>
      obtain ⟨z, hz⟩ := hcov (doubleStarRight p q) (by simp)
      rw [Finset.mem_inter, mem_doubleStarRight] at hz
      have hzeq := hD_sub z hz.1
      rw [hpt] at hzeq; obtain ⟨_, hj⟩ := hz.2; cases hzeq.symm.trans hj
    | inr j =>
      obtain ⟨z, hz⟩ := hcov (doubleStarLeft p q) (by simp)
      rw [Finset.mem_inter, mem_doubleStarLeft] at hz
      have hzeq := hD_sub z hz.1
      rw [hpt] at hzeq; obtain ⟨_, hi⟩ := hz.2; cases hzeq.symm.trans hi
  · intro C hC
    rw [isComplexCover_iff', facetFinset_nfOperator_edgeComplex_doubleStarGraph hp hq] at hC
    obtain ⟨z, hz⟩ := hC (doubleStarLeavesA p q ∪ doubleStarLeavesB p q) (by simp)
    rw [Finset.mem_inter, Finset.mem_union] at hz
    rcases hz.2 with hzA | hzB
    · obtain ⟨k, rfl⟩ := mem_doubleStarLeavesA.mp hzA
      obtain ⟨y, hy⟩ := hC (doubleStarRight p q) (by simp)
      rw [Finset.mem_inter, mem_doubleStarRight] at hy
      obtain ⟨j, rfl⟩ := hy.2
      refine ⟨{Sum.inl k.succ, Sum.inr j}, mem_facetFinset_edgeComplex_iff'.mpr
        ⟨Sum.inl k.succ, Sum.inr j, by simp [Fin.succ_ne_zero], rfl⟩, fun w hw ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> first | exact hz.1 | exact hy.1
    · obtain ⟨l, rfl⟩ := mem_doubleStarLeavesB.mp hzB
      obtain ⟨x, hx⟩ := hC (doubleStarLeft p q) (by simp)
      rw [Finset.mem_inter, mem_doubleStarLeft] at hx
      obtain ⟨i, rfl⟩ := hx.2
      refine ⟨{Sum.inl i, Sum.inr l.succ}, mem_facetFinset_edgeComplex_iff'.mpr
        ⟨Sum.inl i, Sum.inr l.succ, by simp [Fin.succ_ne_zero], rfl⟩, fun w hw ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> first | exact hx.1 | exact hz.1

/-- Minimal vertex covers of $\Delta_1 = \delta_{\mathcal{NF}}(\Delta(D_{p,q}))$ are the pairs
`{u, a_i}`, `{v, b_j}`, and `{a_i, b_j}`. -/
theorem mem_minCoverFinset_nfOperator_doubleStarGraph_iff {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {C : Finset (Fin (p + 1) ⊕ Fin (q + 1))} :
    C ∈ minCoverFinset (nfOperator (edgeComplex (doubleStarGraph p q))) ↔
      (∃ i : Fin p, C = {Sum.inr 0, Sum.inl i.succ}) ∨
      (∃ j : Fin q, C = {Sum.inl 0, Sum.inr j.succ}) ∨
      (∃ (i : Fin p) (j : Fin q), C = {Sum.inl i.succ, Sum.inr j.succ}) := by
  rw [minCoverFinset_nfOperator_doubleStarGraph_eq_facetFinset hp hq,
    mem_facetFinset_edgeComplex_doubleStarBipMinusGraph_iff]

/-- Explicit finite-union form of `minCoverFinset (nfOperator (edgeComplex (doubleStarGraph p q)))`.
-/
theorem minCoverFinset_nfOperator_doubleStarGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    minCoverFinset (nfOperator (edgeComplex (doubleStarGraph p q))) =
      ((Finset.univ : Finset (Fin p)).image fun i ↦ ({Sum.inr 0, Sum.inl i.succ} : Finset _)) ∪
      ((Finset.univ : Finset (Fin q)).image fun j ↦ ({Sum.inl 0, Sum.inr j.succ} : Finset _)) ∪
      ((Finset.univ : Finset (Fin p × Fin q)).image fun ij ↦
        ({Sum.inl ij.1.succ, Sum.inr ij.2.succ} : Finset _)) := by
  ext C; rw [mem_minCoverFinset_nfOperator_doubleStarGraph_iff hp hq]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  tauto

/-- Second NF-iterate $\Delta_2(D_{p,q})$ equals `finsetAlexanderDual (nfOperator (edgeComplex H))`
where $H = K_{p+1,q+1} \setminus \{uv\}$. -/
theorem iterate_two_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nfOperator^[2] (edgeComplex (doubleStarGraph p q)) =
      finsetAlexanderDual (nfOperator (edgeComplex (doubleStarBipMinusGraph p q))) := by
  apply facetFinset_inj.mp
  rw [Function.iterate_succ_apply' nfOperator 1, Function.iterate_one,
    facetFinset_nfOperator_eq_image,
    minCoverFinset_nfOperator_doubleStarGraph_eq_facetFinset hp hq,
    facetFinset_finsetAlexanderDual_nfOperator_eq_image]

/-- Characterization of facets of $\Delta_2 = \delta_{\mathcal{NF}}^{(2)}(D_{p,q})$. -/
theorem mem_facetFinset_iterate_two_edgeComplex_doubleStarGraph_iff {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {F : Finset (Fin (p + 1) ⊕ Fin (q + 1))} :
    F ∈ facetFinset (nfOperator^[2] (edgeComplex (doubleStarGraph p q))) ↔
      (∃ i : Fin p, F = Finset.univ \ {Sum.inr 0, Sum.inl i.succ}) ∨
      (∃ j : Fin q, F = Finset.univ \ {Sum.inl 0, Sum.inr j.succ}) ∨
      (∃ (i : Fin p) (j : Fin q), F = Finset.univ \ {Sum.inl i.succ, Sum.inr j.succ}) := by
  rw [Function.iterate_succ_apply' nfOperator 1, Function.iterate_one,
    facetFinset_nfOperator_eq_image, Finset.mem_image]
  simp only [mem_minCoverFinset_nfOperator_doubleStarGraph_iff hp hq]
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC, rfl⟩
    rcases hC with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩ <;>
      [exact Or.inl ⟨i, rfl⟩; exact Or.inr (Or.inl ⟨j, rfl⟩); exact Or.inr (Or.inr ⟨i, j, rfl⟩)]
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩) <;>
      [exact ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩; exact ⟨_, Or.inr (Or.inl ⟨j, rfl⟩), rfl⟩;
       exact ⟨_, Or.inr (Or.inr ⟨i, j, rfl⟩), rfl⟩]

/-- Facet set of the second NF-iterate $\Delta_2 = \delta_{\mathcal{NF}}^{(2)}(D_{p,q})$. -/
theorem facetFinset_iterate_two_edgeComplex_doubleStarGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    facetFinset (nfOperator^[2] (edgeComplex (doubleStarGraph p q))) =
      ((Finset.univ : Finset (Fin p)).image
        fun i ↦ Finset.univ \ ({Sum.inr 0, Sum.inl i.succ} : Finset _)) ∪
      ((Finset.univ : Finset (Fin q)).image
        fun j ↦ Finset.univ \ ({Sum.inl 0, Sum.inr j.succ} : Finset _)) ∪
      ((Finset.univ : Finset (Fin p × Fin q)).image
        fun ij ↦ Finset.univ \ ({Sum.inl ij.1.succ, Sum.inr ij.2.succ} : Finset _)) := by
  ext F; rw [mem_facetFinset_iterate_two_edgeComplex_doubleStarGraph_iff hp hq]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, eq_comm]
  tauto

private lemma mem_facetFinset_edgeComplex_doubleStarDumbbellGraph_iff {p q : ℕ}
    {C : Finset (Fin (p + 1) ⊕ Fin (q + 1))} :
    C ∈ facetFinset (edgeComplex (doubleStarDumbbellGraph p q)) ↔
      (C ⊆ doubleStarLeft p q ∧ C.card = 2) ∨
      (C ⊆ doubleStarRight p q ∧ C.card = 2) ∨
      C = {Sum.inl 0, Sum.inr 0} := by
  rw [mem_facetFinset_edgeComplex_iff']
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hadj, rfl⟩
    cases x <;> cases y
    · refine Or.inl ⟨fun w hw ↦ ?_, Finset.card_pair hadj.ne⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp
    · rename_i i₁ j
      rcases (doubleStarDumbbellGraph_adj_inl_inr i₁ j).mp hadj with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr rfl)
    · rename_i j₁ i
      rcases (doubleStarDumbbellGraph_adj_inr_inl j₁ i).mp hadj with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · refine Or.inr (Or.inl ⟨fun w hw ↦ ?_, Finset.card_pair hadj.ne⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp
  · rintro (⟨hsub, hcard⟩ | ⟨hsub, hcard⟩ | rfl)
    · obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨i₁, hi₁⟩ := mem_doubleStarLeft.mp (hsub (by simp : x ∈ ({x, y} : Finset _)))
      obtain ⟨i₂, hi₂⟩ := mem_doubleStarLeft.mp (hsub (by simp : y ∈ ({x, y} : Finset _)))
      subst hi₁; subst hi₂; exact ⟨Sum.inl i₁, Sum.inl i₂, fun h ↦ hne (congrArg Sum.inl h), rfl⟩
    · obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨j₁, hj₁⟩ := mem_doubleStarRight.mp (hsub (by simp : x ∈ ({x, y} : Finset _)))
      obtain ⟨j₂, hj₂⟩ := mem_doubleStarRight.mp (hsub (by simp : y ∈ ({x, y} : Finset _)))
      subst hj₁; subst hj₂; exact ⟨Sum.inr j₁, Sum.inr j₂, fun h ↦ hne (congrArg Sum.inr h), rfl⟩
    · exact ⟨Sum.inl 0, Sum.inr 0, ⟨rfl, rfl⟩, rfl⟩

private lemma isComplexCover_iterate_two_doubleStarGraph_iff {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {C : Finset (Fin (p + 1) ⊕ Fin (q + 1))} :
    IsComplexCover (nfOperator^[2] (edgeComplex (doubleStarGraph p q))) C ↔
      ∀ e ∈ facetFinset (edgeComplex (doubleStarBipMinusGraph p q)), ¬ C ⊆ e := by
  rw [isComplexCover_iff', iterate_two_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual hp hq,
    facetFinset_finsetAlexanderDual_nfOperator_eq_image]
  simp only [Finset.mem_image]
  refine ⟨fun h e he hsub ↦ ?_, fun h _ ⟨e, he, hFeq⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (Finset.univ \ e) ⟨e, he, rfl⟩
    rw [Finset.mem_inter, Finset.mem_sdiff] at hx; exact hx.2.2 (hsub hx.1)
  · subst hFeq; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine h e he fun x hxC ↦ by_contra fun hxe ↦ ?_
    have hmem : x ∈ C ∩ (Finset.univ \ e) :=
      Finset.mem_inter.mpr ⟨hxC, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxe⟩⟩
    rw [hemp] at hmem; simp at hmem

private lemma exists_edge_containing_doubleStarBipMinusGraph {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (x : Fin (p + 1) ⊕ Fin (q + 1)) :
    ∃ e ∈ facetFinset (edgeComplex (doubleStarBipMinusGraph p q)), x ∈ e := by
  cases x with
  | inl i =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact ⟨{Sum.inl 0, Sum.inr (⟨0, hq⟩ : Fin q).succ}, mem_facetFinset_edgeComplex_iff'.mpr
        ⟨Sum.inl 0, Sum.inr (⟨0, hq⟩ : Fin q).succ, by simp, rfl⟩, by simp⟩
    · exact ⟨{Sum.inl k.succ, Sum.inr 0}, mem_facetFinset_edgeComplex_iff'.mpr
        ⟨Sum.inl k.succ, Sum.inr 0, by simp, rfl⟩, by simp⟩
  | inr j =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
    · exact ⟨{Sum.inl (⟨0, hp⟩ : Fin p).succ, Sum.inr 0}, mem_facetFinset_edgeComplex_iff'.mpr
        ⟨Sum.inl (⟨0, hp⟩ : Fin p).succ, Sum.inr 0, by simp, rfl⟩, by simp⟩
    · exact ⟨{Sum.inl 0, Sum.inr l.succ}, mem_facetFinset_edgeComplex_iff'.mpr
        ⟨Sum.inl 0, Sum.inr l.succ, by simp, rfl⟩, by simp⟩

private lemma not_doubleStarBipMinusGraph_adj_of_dumbbell_adj {p q : ℕ}
    {x y : Fin (p + 1) ⊕ Fin (q + 1)}
    (hd : (doubleStarDumbbellGraph p q).Adj x y) :
    ¬ (doubleStarBipMinusGraph p q).Adj x y := by
  cases x <;> cases y <;> simp_all

/-- Minimal vertex covers of $\Delta_2 = \delta_{\mathcal{NF}}^{(2)}(D_{p,q})$ coincide with the
edge facets of the dumbbell graph $B_{p+1,q+1}$. -/
theorem minCoverFinset_iterate_two_doubleStarGraph_eq_facetFinset {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    minCoverFinset (nfOperator^[2] (edgeComplex (doubleStarGraph p q))) =
      facetFinset (edgeComplex (doubleStarDumbbellGraph p q)) := by
  refine minCoverFinset_eq_of_checks ?_ ?_ ?_
  · intro C hC
    rw [isComplexCover_iterate_two_doubleStarGraph_iff hp hq]
    intro e he hCe
    obtain ⟨x, y, hadj, rfl⟩ := mem_facetFinset_edgeComplex_iff'.mp hC
    obtain ⟨a, b, hab, rfl⟩ := mem_facetFinset_edgeComplex_iff'.mp he
    have hEq : ({x, y} : Finset _) = {a, b} :=
      Finset.eq_of_subset_of_card_le hCe
        (by rw [Finset.card_pair hadj.ne, Finset.card_pair hab.ne])
    have hx : x = a ∨ x = b := by
      have hmem : x ∈ ({a, b} : Finset _) := hEq ▸ (by simp)
      simpa using hmem
    have hy : y = a ∨ y = b := by
      have hmem : y ∈ ({a, b} : Finset _) := hEq ▸ (by simp)
      simpa using hmem
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hadj.ne rfl
    · exact not_doubleStarBipMinusGraph_adj_of_dumbbell_adj hadj hab
    · exact not_doubleStarBipMinusGraph_adj_of_dumbbell_adj hadj hab.symm
    · exact hadj.ne rfl
  · intro C hC D hDC hnot hcov
    obtain ⟨w, hwC, hwD⟩ := Finset.not_subset.mp hnot
    obtain ⟨x, y, _, rfl⟩ := mem_facetFinset_edgeComplex_iff'.mp hC
    rw [isComplexCover_iterate_two_doubleStarGraph_iff hp hq] at hcov
    have hD_sub := eq_other_of_subset_pair_not_mem hwC hDC hwD
    obtain ⟨e, he, hpte⟩ :=
      exists_edge_containing_doubleStarBipMinusGraph hp hq (if w = x then y else x)
    exact hcov e he fun z hz ↦ (hD_sub z hz) ▸ hpte
  · intro C hC
    rw [isComplexCover_iterate_two_doubleStarGraph_iff hp hq] at hC
    have hge2 : 2 ≤ C.card := by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : C.card ≤ 1) with h0 | h1
      · rw [Finset.card_eq_zero.mp h0] at hC
        obtain ⟨e, he, _⟩ := exists_edge_containing_doubleStarBipMinusGraph hp hq (Sum.inl 0)
        exact hC e he (Finset.empty_subset e)
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        obtain ⟨e, he, hxe⟩ := exists_edge_containing_doubleStarBipMinusGraph hp hq x
        exact hC e he (Finset.singleton_subset_iff.mpr hxe)
    rcases eq_or_lt_of_le hge2 with h2 | h3
    · obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp h2.symm
      refine ⟨{x, y}, mem_facetFinset_edgeComplex_iff'.mpr ⟨x, y, ?_, rfl⟩, Finset.Subset.rfl⟩
      cases x <;> cases y
      · exact fun h ↦ hne (congrArg Sum.inl h)
      · rename_i i₁ j
        by_contra hnot
        exact hC {Sum.inl i₁, Sum.inr j}
          (mem_facetFinset_edgeComplex_iff'.mpr ⟨Sum.inl i₁, Sum.inr j, hnot, rfl⟩)
          Finset.Subset.rfl
      · rename_i j₁ i
        by_contra hnot
        exact hC {Sum.inr j₁, Sum.inl i}
          (mem_facetFinset_edgeComplex_iff'.mpr ⟨Sum.inr j₁, Sum.inl i, hnot, rfl⟩)
          Finset.Subset.rfl
      · exact fun h ↦ hne (congrArg Sum.inr h)
    · have hpart : (C ∩ doubleStarLeft p q).card + (C ∩ doubleStarRight p q).card = C.card := by
        rw [← Finset.card_union_of_disjoint ((disjoint_doubleStarLeft_doubleStarRight p q).mono
          Finset.inter_subset_right Finset.inter_subset_right)]
        congr 1; ext x; cases x <;> simp
      rcases (by omega : 2 ≤ (C ∩ doubleStarLeft p q).card ∨
          2 ≤ (C ∩ doubleStarRight p q).card) with hL | hR
      · obtain ⟨D, hDL, hDcard⟩ := Finset.exists_subset_card_eq hL
        exact ⟨D, mem_facetFinset_edgeComplex_doubleStarDumbbellGraph_iff.mpr
          (Or.inl ⟨hDL.trans Finset.inter_subset_right, hDcard⟩),
          hDL.trans Finset.inter_subset_left⟩
      · obtain ⟨D, hDR, hDcard⟩ := Finset.exists_subset_card_eq hR
        exact ⟨D, mem_facetFinset_edgeComplex_doubleStarDumbbellGraph_iff.mpr
          (Or.inr (Or.inl ⟨hDR.trans Finset.inter_subset_right, hDcard⟩)),
          hDR.trans Finset.inter_subset_left⟩

/-- Characterization of minimal vertex covers of $\Delta_2 = \delta_{\mathcal{NF}}^{(2)}(D_{p,q})$.
-/
theorem mem_minCoverFinset_iterate_two_edgeComplex_doubleStarGraph_iff {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {C : Finset (Fin (p + 1) ⊕ Fin (q + 1))} :
    C ∈ minCoverFinset (nfOperator^[2] (edgeComplex (doubleStarGraph p q))) ↔
      (C ⊆ doubleStarLeft p q ∧ C.card = 2) ∨
      (C ⊆ doubleStarRight p q ∧ C.card = 2) ∨
      C = {Sum.inl 0, Sum.inr 0} := by
  rw [minCoverFinset_iterate_two_doubleStarGraph_eq_facetFinset hp hq,
    mem_facetFinset_edgeComplex_doubleStarDumbbellGraph_iff]

/-- Minimal vertex covers of $\Delta_2 = \delta_{\mathcal{NF}}^{(2)}(D_{p,q})$ equal
$\binom{A \cup \{v\}}{2} \cup \binom{B \cup \{u\}}{2} \cup \{\{u, v\}\}$. -/
theorem minCoverFinset_iterate_two_edgeComplex_doubleStarGraph {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    minCoverFinset (nfOperator^[2] (edgeComplex (doubleStarGraph p q))) =
      (doubleStarLeft p q).powersetCard 2 ∪
      (doubleStarRight p q).powersetCard 2 ∪
      ({{Sum.inl 0, Sum.inr 0}} : Finset (Finset (Fin (p + 1) ⊕ Fin (q + 1)))) := by
  ext C; rw [mem_minCoverFinset_iterate_two_edgeComplex_doubleStarGraph_iff hp hq]
  simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_singleton, or_assoc]

/-- Characterization of facets of $\Delta_3 = \delta_{\mathcal{NF}}^{(3)}(D_{p,q})$. -/
theorem mem_facetFinset_iterate_three_edgeComplex_doubleStarGraph_iff {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {F : Finset (Fin (p + 1) ⊕ Fin (q + 1))} :
    F ∈ facetFinset (nfOperator^[3] (edgeComplex (doubleStarGraph p q))) ↔
      (∃ e ∈ (doubleStarLeft p q).powersetCard 2, F = Finset.univ \ e) ∨
      (∃ e ∈ (doubleStarRight p q).powersetCard 2, F = Finset.univ \ e) ∨
      F = Finset.univ \ {Sum.inl 0, Sum.inr 0} := by
  rw [Function.iterate_succ_apply' nfOperator 2, facetFinset_nfOperator_eq_image, Finset.mem_image]
  simp only [minCoverFinset_iterate_two_edgeComplex_doubleStarGraph hp hq, Finset.mem_union,
    Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC, rfl⟩
    rcases hC with (hL | hR) | rfl <;>
      [exact Or.inl ⟨C, hL, rfl⟩; exact Or.inr (Or.inl ⟨C, hR, rfl⟩); exact Or.inr (Or.inr rfl)]
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl) <;>
      [exact ⟨e, Or.inl (Or.inl he), rfl⟩; exact ⟨e, Or.inl (Or.inr he), rfl⟩;
       exact ⟨_, Or.inr rfl, rfl⟩]

/-- Facets of the third NF-iterate $\Delta_3 = \delta_{\mathcal{NF}}^{(3)}(D_{p,q})$. -/
theorem facetFinset_iterate_three_edgeComplex_doubleStarGraph {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    facetFinset (nfOperator^[3] (edgeComplex (doubleStarGraph p q))) =
      ((doubleStarLeft p q).powersetCard 2).image (fun e ↦ Finset.univ \ e) ∪
      ((doubleStarRight p q).powersetCard 2).image (fun e ↦ Finset.univ \ e) ∪
      ({Finset.univ \ {Sum.inl 0, Sum.inr 0}} :
        Finset (Finset (Fin (p + 1) ⊕ Fin (q + 1)))) := by
  ext F; rw [mem_facetFinset_iterate_three_edgeComplex_doubleStarGraph_iff hp hq]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, eq_comm, or_assoc]

/-- Alexander-duality bridge at step $3$: $\delta_{\mathcal{NF}}^{(3)}(\Delta(D_{p,q}))$ equals
`finsetAlexanderDual (nfOperator (edgeComplex (doubleStarDumbbellGraph p q)))`. -/
theorem iterate_three_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nfOperator^[3] (edgeComplex (doubleStarGraph p q)) =
      finsetAlexanderDual (nfOperator (edgeComplex (doubleStarDumbbellGraph p q))) := by
  apply facetFinset_inj.mp
  rw [Function.iterate_succ_apply' nfOperator 2, facetFinset_nfOperator_eq_image,
    minCoverFinset_iterate_two_doubleStarGraph_eq_facetFinset hp hq,
    facetFinset_finsetAlexanderDual_nfOperator_eq_image]

/-- Alexander-duality bridge at step $4$: $\delta_{\mathcal{NF}}^{(4)}(\Delta(D_{p,q}))$ equals
`finsetAlexanderDual (edgeComplex (doubleStarDumbbellGraph p q))`. -/
theorem iterate_four_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nfOperator^[4] (edgeComplex (doubleStarGraph p q)) =
      finsetAlexanderDual (edgeComplex (doubleStarDumbbellGraph p q)) := by
  rw [Function.iterate_succ_apply' nfOperator 3,
    iterate_three_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual hp hq]
  simpa only [Function.iterate_one] using
    nfOperator_finsetAlexanderDual_iterate 1 (edgeComplex (doubleStarDumbbellGraph p q))

/-- Exact equality between `doubleStarDumbbellGraph p q` and `dumbbellGraph (p + 1) (q + 1)` on
`Fin (p + 1) ⊕ Fin (q + 1)`. -/
theorem doubleStarDumbbellGraph_eq_dumbbellGraph (p q : ℕ) :
    doubleStarDumbbellGraph p q = dumbbellGraph (p + 1) (q + 1) := by
  ext x y; cases x <;> cases y <;> simp

/-- Exact NF-number identity between the double star $D_{p,q}$ and the dumbbell graph
$B_{p+1,q+1}$ for all $p, q \ge 1$. -/
theorem nfNumber_doubleStarGraph_eq_nfNumber_doubleStarDumbbellGraph {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nfNumber (edgeComplex (doubleStarGraph p q)) =
      nfNumber (edgeComplex (doubleStarDumbbellGraph p q)) := by
  rw [← nfNumber_iterate_nfOperator 4,
    iterate_four_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual hp hq,
    nfNumber_finsetAlexanderDual]

private lemma labeledNFPeriod_nfOperator {V : Type*} [Fintype V] (Δ : LowerSet (Finset V)) :
    labeledNFPeriod (nfOperator Δ) = labeledNFPeriod Δ := by
  have hiff : ∀ q : ℕ, nfOperator^[q] (nfOperator Δ) = nfOperator Δ ↔ nfOperator^[q] Δ = Δ :=
    fun q ↦ by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
        nfOperator_injective.eq_iff]
  exact le_antisymm
    (labeledNFPeriod_le_of_eq (labeledNFPeriod_pos _) ((hiff _).mpr (iterate_labeledNFPeriod_eq _)))
    (labeledNFPeriod_le_of_eq (labeledNFPeriod_pos _) ((hiff _).mp (iterate_labeledNFPeriod_eq _)))

private lemma labeledNFPeriod_iterate_nfOperator {V : Type*} [Fintype V] (k : ℕ)
    (Δ : LowerSet (Finset V)) :
    labeledNFPeriod (nfOperator^[k] Δ) = labeledNFPeriod Δ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', labeledNFPeriod_nfOperator, ih]

private lemma labeledNFPeriod_finsetAlexanderDual {V : Type*} [Fintype V]
    (Δ : LowerSet (Finset V)) :
    labeledNFPeriod (finsetAlexanderDual Δ) = labeledNFPeriod Δ := by
  have hiff : ∀ q : ℕ,
      nfOperator^[q] (finsetAlexanderDual Δ) = finsetAlexanderDual Δ ↔
        nfOperator^[q] Δ = Δ := fun q ↦
    ⟨fun h ↦ finsetAlexanderDual_inj.mp <| (nfOperator_injective.iterate q)
        ((nfOperator_finsetAlexanderDual_iterate q Δ).trans h.symm),
     fun h ↦ by simpa [h] using nfOperator_finsetAlexanderDual_iterate q Δ⟩
  exact le_antisymm
    (labeledNFPeriod_le_of_eq (labeledNFPeriod_pos _) ((hiff _).mpr (iterate_labeledNFPeriod_eq _)))
    (labeledNFPeriod_le_of_eq (labeledNFPeriod_pos _) ((hiff _).mp (iterate_labeledNFPeriod_eq _)))

/-- Exact labeled NF-period identity between the double star $D_{p,q}$ and the dumbbell graph
$B_{p+1,q+1}$ for all $p, q \ge 1$. -/
theorem labeledNFPeriod_doubleStarGraph_eq_labeledNFPeriod_doubleStarDumbbellGraph {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    labeledNFPeriod (edgeComplex (doubleStarGraph p q)) =
      labeledNFPeriod (edgeComplex (doubleStarDumbbellGraph p q)) := by
  rw [← labeledNFPeriod_iterate_nfOperator 4,
    iterate_four_edgeComplex_doubleStarGraph_eq_finsetAlexanderDual hp hq,
    labeledNFPeriod_finsetAlexanderDual]

/-- Complete NF-number formula for the double star $D_{p,q}$ ($p, q \ge 1$):
$\mathcal{NF}(D_{1,1}) = 1$, and $\mathcal{NF}(D_{p,q}) = p + q + 4$ for $(p, q) \neq (1, 1)$. -/
theorem nfNumber_doubleStarGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    nfNumber (edgeComplex (doubleStarGraph p q)) = if p = 1 ∧ q = 1 then 1 else p + q + 4 := by
  rw [nfNumber_doubleStarGraph_eq_nfNumber_doubleStarDumbbellGraph hp hq,
    doubleStarDumbbellGraph_eq_dumbbellGraph,
    nfNumber_dumbbellGraph_eq (by omega : 2 ≤ p + 1) (by omega : 2 ≤ q + 1)]
  split_ifs with h1 h2 <;> simp_all
  omega

/-- For $p, q \ge 1$ with $(p, q) \neq (1, 1)$, $\mathcal{NF}(D_{p,q}) = p + q + 4$. -/
theorem nfNumber_doubleStarGraph_of_ne {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : (p, q) ≠ (1, 1)) :
    nfNumber (edgeComplex (doubleStarGraph p q)) = p + q + 4 := by
  rw [nfNumber_doubleStarGraph hp hq]
  simp only [ne_eq, Prod.mk.injEq] at hpq
  simp [hpq]

/-- Complete labeled NF-period formula for the double star $D_{p,q}$ ($p, q \ge 1$):
equals `2` for $(p, q) = (1, 1)$ and `p + q + 4` otherwise. -/
theorem labeledNFPeriod_doubleStarGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    labeledNFPeriod (edgeComplex (doubleStarGraph p q)) =
      if p = 1 ∧ q = 1 then 2 else p + q + 4 := by
  rw [labeledNFPeriod_doubleStarGraph_eq_labeledNFPeriod_doubleStarDumbbellGraph hp hq,
    doubleStarDumbbellGraph_eq_dumbbellGraph,
    labeledNFPeriod_dumbbellGraph_eq (by omega : 2 ≤ p + 1) (by omega : 2 ≤ q + 1)]
  split_ifs with h1 h2 <;> simp_all
  omega

/-- For $p, q \ge 1$ with $(p, q) \neq (1, 1)$, the labeled NF-period of $D_{p,q}$ is
$p + q + 4$. -/
theorem labeledNFPeriod_doubleStarGraph_of_ne {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : (p, q) ≠ (1, 1)) :
    labeledNFPeriod (edgeComplex (doubleStarGraph p q)) = p + q + 4 := by
  rw [labeledNFPeriod_doubleStarGraph hp hq]
  simp only [ne_eq, Prod.mk.injEq] at hpq
  simp [hpq]

end DoubleStarIterates

/-! ### 3. The Base Case $D_{1,1} \cong P_4$ -/

section DoubleStarOneOne

private def doubleStarOneOneEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inl 1 => 0 | Sum.inr 0 => 1 | Sum.inl 0 => 2 | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 1 | 1 => Sum.inr 0 | 2 => Sum.inl 0 | 3 => Sum.inr 1
  left_inv x := by cases x with | inl i => fin_cases i <;> rfl | inr j => fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Explicit graph isomorphism $D_{1,1} \cong P_4$ sending `inl 1 ↦ 0`, `inr 0 ↦ 1`,
`inl 0 ↦ 2`, `inr 1 ↦ 3`. -/
def doubleStarOneOneIsoPathFour : doubleStarGraph 1 1 ≃g pathFourGraph where
  toEquiv := doubleStarOneOneEquiv
  map_rel_iff' {x y} := by
    rw [pathFourGraph_def]
    cases x <;> cases y <;> rename_i a b <;>
      fin_cases a <;> fin_cases b <;> simp [doubleStarOneOneEquiv]

/-- The double star $D_{1,1}$ has unlabeled NF-number `1`. -/
theorem nfNumber_doubleStarGraph_one_one :
    nfNumber (edgeComplex (doubleStarGraph 1 1)) = 1 := by
  have hiso : IsComplexIso (edgeComplex (doubleStarGraph 1 1)) (edgeComplex pathFourGraph) :=
    isComplexIso_edgeComplex_iff.mpr ⟨doubleStarOneOneIsoPathFour⟩
  rw [nfNumber_eq_of_isComplexIso hiso, nfNumber_pathFourGraph]

/-- The double star $D_{1,1}$ has labeled NF-period `2` on `Fin 2 ⊕ Fin 2`. -/
theorem labeledNFPeriod_doubleStarGraph_one_one :
    labeledNFPeriod (edgeComplex (doubleStarGraph 1 1)) = 2 := by
  have hiso := mapEquiv_edgeComplex_of_iso doubleStarOneOneIsoPathFour
  have hiff : ∀ q : ℕ,
      nfOperator^[q] (edgeComplex (doubleStarGraph 1 1)) = edgeComplex (doubleStarGraph 1 1) ↔
        nfOperator^[q] (edgeComplex pathFourGraph) = edgeComplex pathFourGraph := fun q ↦ by
    rw [← hiso, mapEquiv_iterate_nfOperator]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by
      have := congrArg (mapEquiv doubleStarOneOneIsoPathFour.toEquiv.symm) h
      simpa using this⟩
  refine labeledNFPeriod_eq_iff.mpr ⟨by decide, ?_, fun k hk0 hk ↦ ?_⟩
  · rw [hiff, ← labeledNFPeriod_pathFourGraph]; exact iterate_labeledNFPeriod_eq _
  · rw [ne_eq, hiff]; obtain rfl : k = 1 := by omega
    intro h1; have hlt := labeledNFPeriod_le_of_eq Nat.one_pos h1
    rw [labeledNFPeriod_pathFourGraph] at hlt; omega

end DoubleStarOneOne

/-! ### 4. Complete $7$-Step Trace of $D_{2,1}$ -/

section ExampleD21

private def finsetOfFiveBools (b0 b1 b2 b3 b4 : Bool) : Finset (Fin 3 ⊕ Fin 2) :=
  (if b0 then {Sum.inl 0} else ∅) ∪ (if b1 then {Sum.inl 1} else ∅) ∪
  (if b2 then {Sum.inl 2} else ∅) ∪ (if b3 then {Sum.inr 0} else ∅) ∪
  (if b4 then {Sum.inr 1} else ∅)

private lemma eq_finsetOfFiveBools (C : Finset (Fin 3 ⊕ Fin 2)) :
    C = finsetOfFiveBools (decide (Sum.inl 0 ∈ C)) (decide (Sum.inl 1 ∈ C))
      (decide (Sum.inl 2 ∈ C)) (decide (Sum.inr 0 ∈ C)) (decide (Sum.inr 1 ∈ C)) := by
  ext x; cases x <;> rename_i a <;> fin_cases a <;>
    simp only [finsetOfFiveBools, Finset.mem_union, decide_eq_true_eq] <;> split_ifs <;> simp_all

private lemma minCoverFinset_doubleStarTwoOne_of_concrete
    {Δ : LowerSet (Finset (Fin 3 ⊕ Fin 2))} {S M : Finset (Finset (Fin 3 ⊕ Fin 2))}
    (hS : facetFinset Δ = S)
    (hcov : ∀ C ∈ M, ∀ F ∈ S, (C ∩ F).Nonempty)
    (hmin : ∀ C ∈ M, ∀ x ∈ C, ¬ ∀ F ∈ S, ((C.erase x) ∩ F).Nonempty)
    (hsub : ∀ b0 b1 b2 b3 b4 : Bool,
      (∀ F ∈ S, (finsetOfFiveBools b0 b1 b2 b3 b4 ∩ F).Nonempty) →
        ∃ D ∈ M, D ⊆ finsetOfFiveBools b0 b1 b2 b3 b4) :
    minCoverFinset Δ = M := by
  refine minCoverFinset_eq_of_checks (fun C hC ↦ ?_) (fun C hC D hDC hnot hc ↦ ?_) (fun C hC ↦ ?_)
  · rw [isComplexCover_iff', hS]; exact hcov C hC
  · obtain ⟨x, hxC, hxD⟩ := Finset.not_subset.mp hnot
    rw [isComplexCover_iff', hS] at hc
    exact hmin C hC x hxC fun F hF ↦ let ⟨z, hz⟩ := hc F hF; ⟨z, Finset.mem_inter.mpr
      ⟨Finset.mem_erase.mpr ⟨fun h ↦ hxD (h ▸ (Finset.mem_inter.mp hz).1),
        hDC (Finset.mem_inter.mp hz).1⟩, (Finset.mem_inter.mp hz).2⟩⟩
  · rw [isComplexCover_iff', hS] at hC; rw [eq_finsetOfFiveBools C] at hC ⊢; exact hsub _ _ _ _ _ hC

/-- Step 0 facets of `D_{2,1}`: `{u, v}`, `{u, a_1}`, `{u, a_2}`, `{v, b_1}`. -/
theorem facetFinset_edgeComplex_doubleStarTwoOne :
    facetFinset (edgeComplex (doubleStarGraph 2 1)) =
      {{Sum.inr 0, Sum.inl 0}, {Sum.inr 0, Sum.inl 1},
        {Sum.inr 0, Sum.inl 2}, {Sum.inl 0, Sum.inr 1}} := by
  ext F; rw [mem_facetFinset_edgeComplex_iff']
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hadj, rfl⟩
    cases x <;> cases y <;> rename_i a b
    · simp at hadj
    · fin_cases a <;> fin_cases b <;> simp at hadj <;> decide
    · fin_cases a <;> fin_cases b <;> simp at hadj <;> decide
    · simp at hadj
  · intro hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl
    · exact ⟨Sum.inr 0, Sum.inl 0, by simp, rfl⟩
    · exact ⟨Sum.inr 0, Sum.inl 1, by simp, rfl⟩
    · exact ⟨Sum.inr 0, Sum.inl 2, by simp, rfl⟩
    · exact ⟨Sum.inl 0, Sum.inr 1, by simp, rfl⟩

/-- Step 0 minimal vertex covers of `D_{2,1}`: `{u, v}`, `{u, b_1}`, `{v, a_1, a_2}`. -/
theorem minCoverFinset_edgeComplex_doubleStarTwoOne :
    minCoverFinset (edgeComplex (doubleStarGraph 2 1)) =
      {{Sum.inr 0, Sum.inl 0}, {Sum.inr 0, Sum.inr 1}, {Sum.inl 0, Sum.inl 1, Sum.inl 2}} := by
  rw [minCoverFinset_doubleStarGraph (by decide) (by decide)]; decide

/-- Step 1 facets of `D_{2,1}`: `{a_1, a_2, b_1}`, `{a_1, a_2, v}`, `{u, b_1}`. -/
theorem facetFinset_iterate_one_doubleStarTwoOne :
    facetFinset (nfOperator^[1] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inl 1, Sum.inl 2, Sum.inr 1}, {Sum.inl 1, Sum.inl 2, Sum.inl 0},
        {Sum.inr 0, Sum.inr 1}} := by
  rw [Function.iterate_one, facetFinset_nfOperator_eq_image,
    minCoverFinset_edgeComplex_doubleStarTwoOne]; decide

/-- Step 1 minimal vertex covers of `D_{2,1}`. -/
theorem minCoverFinset_iterate_one_doubleStarTwoOne :
    minCoverFinset (nfOperator^[1] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inr 0, Sum.inl 1}, {Sum.inr 0, Sum.inl 2}, {Sum.inl 0, Sum.inr 1},
        {Sum.inl 1, Sum.inr 1}, {Sum.inl 2, Sum.inr 1}} := by
  rw [Function.iterate_one, minCoverFinset_nfOperator_doubleStarGraph (by decide) (by decide)]
  decide

/-- Step 2 facets of `D_{2,1}`. -/
theorem facetFinset_iterate_two_doubleStarTwoOne :
    facetFinset (nfOperator^[2] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inl 0, Sum.inl 2, Sum.inr 1}, {Sum.inl 0, Sum.inl 1, Sum.inr 1},
        {Sum.inr 0, Sum.inl 1, Sum.inl 2}, {Sum.inr 0, Sum.inl 0, Sum.inl 2},
        {Sum.inr 0, Sum.inl 0, Sum.inl 1}} := by
  rw [Function.iterate_succ_apply' nfOperator 1, facetFinset_nfOperator_eq_image,
    minCoverFinset_iterate_one_doubleStarTwoOne]; decide

/-- Step 2 minimal vertex covers of `D_{2,1}`. -/
theorem minCoverFinset_iterate_two_doubleStarTwoOne :
    minCoverFinset (nfOperator^[2] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inl 1, Sum.inl 2}, {Sum.inl 1, Sum.inl 0}, {Sum.inl 2, Sum.inl 0},
        {Sum.inr 0, Sum.inr 1}, {Sum.inr 0, Sum.inl 0}} := by
  rw [minCoverFinset_iterate_two_edgeComplex_doubleStarGraph (by decide) (by decide)]; decide

/-- Step 3 facets of `D_{2,1}`. -/
theorem facetFinset_iterate_three_doubleStarTwoOne :
    facetFinset (nfOperator^[3] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inr 0, Sum.inl 0, Sum.inr 1}, {Sum.inr 0, Sum.inl 2, Sum.inr 1},
        {Sum.inr 0, Sum.inl 1, Sum.inr 1}, {Sum.inl 1, Sum.inl 2, Sum.inl 0},
        {Sum.inl 1, Sum.inl 2, Sum.inr 1}} := by
  rw [Function.iterate_succ_apply' nfOperator 2, facetFinset_nfOperator_eq_image,
    minCoverFinset_iterate_two_doubleStarTwoOne]; decide

/-- Step 3 minimal vertex covers of `D_{2,1}`. -/
theorem minCoverFinset_iterate_three_doubleStarTwoOne :
    minCoverFinset (nfOperator^[3] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inl 1, Sum.inr 1}, {Sum.inl 2, Sum.inr 1}, {Sum.inl 1, Sum.inr 0},
        {Sum.inl 2, Sum.inr 0}, {Sum.inr 1, Sum.inl 0}, {Sum.inl 1, Sum.inl 2, Sum.inl 0}} :=
  minCoverFinset_doubleStarTwoOne_of_concrete facetFinset_iterate_three_doubleStarTwoOne
    (by decide) (by decide) (by decide)

/-- Step 4 facets of `D_{2,1}`. -/
theorem facetFinset_iterate_four_doubleStarTwoOne :
    facetFinset (nfOperator^[4] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inr 0, Sum.inl 0, Sum.inl 2}, {Sum.inr 0, Sum.inl 0, Sum.inl 1},
        {Sum.inl 0, Sum.inl 2, Sum.inr 1}, {Sum.inl 0, Sum.inl 1, Sum.inr 1},
        {Sum.inr 0, Sum.inl 1, Sum.inl 2}, {Sum.inr 0, Sum.inr 1}} := by
  rw [Function.iterate_succ_apply' nfOperator 3, facetFinset_nfOperator_eq_image,
    minCoverFinset_iterate_three_doubleStarTwoOne]; decide

/-- Step 4 minimal vertex covers of `D_{2,1}`. -/
theorem minCoverFinset_iterate_four_doubleStarTwoOne :
    minCoverFinset (nfOperator^[4] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inr 0, Sum.inr 1}, {Sum.inr 0, Sum.inl 0}, {Sum.inl 1, Sum.inl 2, Sum.inr 1},
        {Sum.inl 1, Sum.inl 2, Sum.inr 0}, {Sum.inl 1, Sum.inr 1, Sum.inl 0},
        {Sum.inl 2, Sum.inr 1, Sum.inl 0}} :=
  minCoverFinset_doubleStarTwoOne_of_concrete facetFinset_iterate_four_doubleStarTwoOne
    (by decide) (by decide) (by decide)

/-- Step 5 facets of `D_{2,1}`. -/
theorem facetFinset_iterate_five_doubleStarTwoOne :
    facetFinset (nfOperator^[5] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inl 1, Sum.inl 2, Sum.inl 0}, {Sum.inl 1, Sum.inl 2, Sum.inr 1},
        {Sum.inr 0, Sum.inl 0}, {Sum.inl 0, Sum.inr 1},
        {Sum.inr 0, Sum.inl 2}, {Sum.inr 0, Sum.inl 1}} := by
  rw [Function.iterate_succ_apply' nfOperator 4, facetFinset_nfOperator_eq_image,
    minCoverFinset_iterate_four_doubleStarTwoOne]; decide

/-- Step 5 minimal vertex covers of `D_{2,1}`. -/
theorem minCoverFinset_iterate_five_doubleStarTwoOne :
    minCoverFinset (nfOperator^[5] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inl 1, Sum.inl 2, Sum.inl 0}, {Sum.inl 1, Sum.inr 1, Sum.inr 0},
        {Sum.inl 1, Sum.inr 0, Sum.inl 0}, {Sum.inl 2, Sum.inr 1, Sum.inr 0},
        {Sum.inl 2, Sum.inr 0, Sum.inl 0}, {Sum.inr 1, Sum.inr 0, Sum.inl 0}} :=
  minCoverFinset_doubleStarTwoOne_of_concrete facetFinset_iterate_five_doubleStarTwoOne
    (by decide) (by decide) (by decide)

/-- Step 6 facets of `D_{2,1}`. -/
theorem facetFinset_iterate_six_doubleStarTwoOne :
    facetFinset (nfOperator^[6] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inr 0, Sum.inr 1}, {Sum.inl 2, Sum.inl 0}, {Sum.inl 2, Sum.inr 1},
        {Sum.inl 1, Sum.inl 0}, {Sum.inl 1, Sum.inr 1}, {Sum.inl 1, Sum.inl 2}} := by
  rw [Function.iterate_succ_apply' nfOperator 5, facetFinset_nfOperator_eq_image,
    minCoverFinset_iterate_five_doubleStarTwoOne]; decide

/-- Step 6 minimal vertex covers of `D_{2,1}`. -/
theorem minCoverFinset_iterate_six_doubleStarTwoOne :
    minCoverFinset (nfOperator^[6] (edgeComplex (doubleStarGraph 2 1))) =
      {{Sum.inl 1, Sum.inl 2, Sum.inr 1}, {Sum.inl 1, Sum.inl 2, Sum.inr 0},
        {Sum.inl 1, Sum.inr 1, Sum.inl 0}, {Sum.inl 2, Sum.inr 1, Sum.inl 0}} :=
  minCoverFinset_doubleStarTwoOne_of_concrete facetFinset_iterate_six_doubleStarTwoOne
    (by decide) (by decide) (by decide)

/-- Step 7 facets of `D_{2,1}` coincide with the initial edges of `D_{2,1}`. -/
theorem facetFinset_iterate_seven_doubleStarTwoOne :
    facetFinset (nfOperator^[7] (edgeComplex (doubleStarGraph 2 1))) =
      facetFinset (edgeComplex (doubleStarGraph 2 1)) := by
  rw [Function.iterate_succ_apply' nfOperator 6, facetFinset_nfOperator_eq_image,
    minCoverFinset_iterate_six_doubleStarTwoOne, facetFinset_edgeComplex_doubleStarTwoOne]; decide

/-- Iterating $\delta_{\mathcal{NF}}$ seven times returns strictly to $\Delta(D_{2,1})$. -/
theorem iterate_seven_edgeComplex_doubleStarTwoOne :
    nfOperator^[7] (edgeComplex (doubleStarGraph 2 1)) = edgeComplex (doubleStarGraph 2 1) :=
  facetFinset_inj.mp facetFinset_iterate_seven_doubleStarTwoOne

private lemma not_isComplexIso_doubleStarTwoOne_of_facet {k : ℕ}
    (F : Finset (Fin 3 ⊕ Fin 2))
    (hF : F ∈ facetFinset (nfOperator^[k] (edgeComplex (doubleStarGraph 2 1))))
    (hcard : 3 ≤ F.card) :
    ¬ IsComplexIso (nfOperator^[k] (edgeComplex (doubleStarGraph 2 1)))
      (edgeComplex (doubleStarGraph 2 1)) :=
  not_isComplexIso_edgeComplex_of_two_le_complexDim <|
    two_le_complexDim_iff.mpr ⟨F, (isFinsetFacet_iff.mp (mem_facetFinset_iff.mp hF)).1, hcard⟩

/-- The double star $D_{2,1}$ has NF-number `7` ($2 + 1 + 4 = 7$). -/
theorem nfNumber_doubleStarTwoOne : nfNumber (edgeComplex (doubleStarGraph 2 1)) = 7 := by
  refine nfNumber_eq_iff.mpr ⟨by decide, ?_, fun k hk0 hk ↦ ?_⟩
  · rw [iterate_seven_edgeComplex_doubleStarTwoOne]; exact isComplexIso_refl _
  · interval_cases k
    · exact not_isComplexIso_doubleStarTwoOne_of_facet {Sum.inl 1, Sum.inl 2, Sum.inr 1}
        (by rw [facetFinset_iterate_one_doubleStarTwoOne]; decide) (by decide)
    · exact not_isComplexIso_doubleStarTwoOne_of_facet {Sum.inl 0, Sum.inl 2, Sum.inr 1}
        (by rw [facetFinset_iterate_two_doubleStarTwoOne]; decide) (by decide)
    · exact not_isComplexIso_doubleStarTwoOne_of_facet {Sum.inr 0, Sum.inl 0, Sum.inr 1}
        (by rw [facetFinset_iterate_three_doubleStarTwoOne]; decide) (by decide)
    · exact not_isComplexIso_doubleStarTwoOne_of_facet {Sum.inr 0, Sum.inl 0, Sum.inl 2}
        (by rw [facetFinset_iterate_four_doubleStarTwoOne]; decide) (by decide)
    · exact not_isComplexIso_doubleStarTwoOne_of_facet {Sum.inl 1, Sum.inl 2, Sum.inl 0}
        (by rw [facetFinset_iterate_five_doubleStarTwoOne]; decide) (by decide)
    · rw [isComplexIso_iff]
      rintro ⟨e, he⟩
      have hcard :
          (facetFinset (nfOperator^[6] (edgeComplex (doubleStarGraph 2 1)))).card =
            (facetFinset (edgeComplex (doubleStarGraph 2 1))).card := by
        conv_rhs => rw [← he, facetFinset_mapEquiv, Finset.card_map]
      rw [facetFinset_iterate_six_doubleStarTwoOne, facetFinset_edgeComplex_doubleStarTwoOne]
        at hcard
      revert hcard; decide

/-- The double star $D_{2,1}$ has labeled NF-period `7`. -/
theorem labeledNFPeriod_doubleStarTwoOne :
    labeledNFPeriod (edgeComplex (doubleStarGraph 2 1)) = 7 := by
  refine le_antisymm
    (labeledNFPeriod_le_of_eq (by decide) iterate_seven_edgeComplex_doubleStarTwoOne) ?_
  rw [← nfNumber_doubleStarTwoOne]; exact nfNumber_le_labeledNFPeriod _

end ExampleD21

/-! ### 5. Counterexamples to Step (1) of the Source Proof of Theorem 5.7 -/

section StepOneCounterexample

/-- Permutation subgroup $\mathfrak{S}_L \times \mathfrak{S}_R \le \mathfrak{S}_V$ preserving the
two vertex blocks `doubleStarLeft p q` and `doubleStarRight p q`. -/
def leftRightPermSubgroup (p q : ℕ) :
    Subgroup (Equiv.Perm (Fin (p + 1) ⊕ Fin (q + 1))) where
  carrier := {g | ∀ x, (g x).isLeft = x.isLeft}
  mul_mem' {a b} ha hb x := by simp [ha (b x), hb x]
  one_mem' x := rfl
  inv_mem' {a} ha x := by simpa using (ha (a⁻¹ x)).symm

/-- Definitional formula for `Papers.«arxiv-2605.30781».leftRightPermSubgroup`. -/
lemma leftRightPermSubgroup_def (p q : ℕ) :
    leftRightPermSubgroup p q =
      { carrier := {g | ∀ x, (g x).isLeft = x.isLeft}
        mul_mem' := fun {a b} ha hb x ↦ by simp [ha (b x), hb x]
        one_mem' := fun x ↦ rfl
        inv_mem' := fun {a} ha x ↦ by simpa using (ha (a⁻¹ x)).symm } := (rfl)

@[simp, grind =] lemma mem_leftRightPermSubgroup_iff {p q : ℕ}
    {g : Equiv.Perm (Fin (p + 1) ⊕ Fin (q + 1))} :
    g ∈ leftRightPermSubgroup p q ↔ ∀ x, (g x).isLeft = x.isLeft := Iff.rfl

/-- Refutation of $\mathfrak{S}_L \times \mathfrak{S}_R$-invariance for the double star
$D_{p,q}$: for every $p, q \ge 1$, swapping $v$ and $a_1$ lies in
$\mathfrak{S}_L \times \mathfrak{S}_R$ and does not preserve $\Delta(D_{p,q})$. -/
theorem not_isSubgroupInvariant_edgeComplex_doubleStarGraph {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ¬ IsSubgroupInvariant (leftRightPermSubgroup p q) (edgeComplex (doubleStarGraph p q)) := by
  rw [isSubgroupInvariant_def]
  intro hinv
  let a₁ : Fin (p + 1) := (⟨0, hp⟩ : Fin p).succ
  let b₁ : Fin (q + 1) := (⟨0, hq⟩ : Fin q).succ
  let g : Equiv.Perm (Fin (p + 1) ⊕ Fin (q + 1)) :=
    Equiv.swap (Sum.inl (0 : Fin (p + 1))) (Sum.inl a₁)
  have hg : g ∈ leftRightPermSubgroup p q := fun x ↦ by
    simp only [g, Equiv.swap_apply_def]; split_ifs <;> simp_all
  have hface : ({Sum.inl 0, Sum.inr b₁} : Finset (Fin (p + 1) ⊕ Fin (q + 1))) ∈
      edgeComplex (doubleStarGraph p q) :=
    (pair_mem_edgeComplex_iff' (by simp)).mpr ((doubleStarGraph_adj_inl_inr 0 b₁).mpr (Or.inl rfl))
  have himg : ({Sum.inl a₁, Sum.inr b₁} : Finset (Fin (p + 1) ⊕ Fin (q + 1))) ∈
      edgeComplex (doubleStarGraph p q) := by
    have h := (mem_mapEquiv_map_iff (e := g)).mpr hface
    rw [hinv g hg] at h
    simpa [Finset.map_insert, g, Equiv.swap_apply_of_ne_of_ne] using h
  rw [pair_mem_edgeComplex_iff' (by simp), doubleStarGraph_adj_inl_inr] at himg
  rcases himg with ha | hb <;> exact Fin.succ_ne_zero _ ‹_›

/-- For every $p, q \ge 1$ and every $k \ge 0$, the iterate
$\delta_{\mathcal{NF}}^{(k)}(\Delta(D_{p,q}))$ is not invariant under
$\mathfrak{S}_L \times \mathfrak{S}_R$. -/
theorem not_isSubgroupInvariant_iterate_nfOperator_doubleStarGraph {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (k : ℕ) :
    ¬ IsSubgroupInvariant (leftRightPermSubgroup p q)
      (nfOperator^[k] (edgeComplex (doubleStarGraph p q))) := by
  intro hk
  obtain ⟨m, hm, hper⟩ := exists_pos_iterate_nfOperator_eq (edgeComplex (doubleStarGraph p q))
  have hmul : ∀ n : ℕ,
      nfOperator^[n * m] (edgeComplex (doubleStarGraph p q)) =
        edgeComplex (doubleStarGraph p q) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
  have hle : k ≤ (k + 1) * m := by nlinarith
  have hback := hk.iterate_nfOperator ((k + 1) * m - k)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmul (k + 1)] at hback
  exact not_isSubgroupInvariant_edgeComplex_doubleStarGraph hp hq hback

/-- Concrete witness on $D_{2,1}$ at $k = 0$ and $k = 1$ showing that facets do not occur in full
$(|F \cap L|, |F \cap R|)$ type-classes: at $k = 0$, `{v, b_1}` is a facet of cardinalities `(1, 1)`
while `{a_1, b_1}` is not a face; at $k = 1$, `{a_1, a_2, b_1}` is a facet of cardinalities
`(2, 1)` while `{v, a_1, b_1}` is not a face. -/
theorem exists_same_block_card_facet_and_notMem_doubleStarTwoOne :
    ∃ (F₀ F₀' : Finset (Fin 3 ⊕ Fin 2)),
      (F₀ ∩ doubleStarLeft 2 1).card = (F₀' ∩ doubleStarLeft 2 1).card ∧
      (F₀ ∩ doubleStarRight 2 1).card = (F₀' ∩ doubleStarRight 2 1).card ∧
      F₀ ∈ facetFinset (edgeComplex (doubleStarGraph 2 1)) ∧
      F₀' ∉ edgeComplex (doubleStarGraph 2 1) ∧
    ∃ (F₁ F₁' : Finset (Fin 3 ⊕ Fin 2)),
      (F₁ ∩ doubleStarLeft 2 1).card = (F₁' ∩ doubleStarLeft 2 1).card ∧
      (F₁ ∩ doubleStarRight 2 1).card = (F₁' ∩ doubleStarRight 2 1).card ∧
      F₁ ∈ facetFinset (nfOperator (edgeComplex (doubleStarGraph 2 1))) ∧
      F₁' ∉ nfOperator (edgeComplex (doubleStarGraph 2 1)) := by
  refine ⟨{Sum.inl 0, Sum.inr 1}, {Sum.inl 1, Sum.inr 1}, by decide, by decide, ?_, ?_,
    {Sum.inl 1, Sum.inl 2, Sum.inr 1}, {Sum.inl 0, Sum.inl 1, Sum.inr 1},
    by decide, by decide, ?_, ?_⟩
  · rw [facetFinset_edgeComplex_doubleStarTwoOne]; decide
  · intro h; rw [pair_mem_edgeComplex_iff' (by simp), doubleStarGraph_adj_inl_inr] at h
    revert h; decide
  · rw [facetFinset_nfOperator_edgeComplex_doubleStarGraph (by decide) (by decide)]; decide
  · rw [mem_nfOperator_iff, facetFinset_edgeComplex_doubleStarTwoOne]
    intro h; have hsub := h {Sum.inl 0, Sum.inr 1} (by simp); revert hsub; decide

/-- The boundary word $w_0 = E^{p+1} S E S^{q+1} E$ encoded in `List Bool`
(`true` for $E$, `false` for $S$). -/
def doubleStarSourceWord (p q : ℕ) : List Bool :=
  List.replicate (p + 1) true ++ [false, true] ++ List.replicate (q + 1) false ++ [true]

/-- Definitional formula for `Papers.«arxiv-2605.30781».doubleStarSourceWord`. -/
lemma doubleStarSourceWord_def (p q : ℕ) :
    doubleStarSourceWord p q =
      List.replicate (p + 1) true ++ [false, true] ++ List.replicate (q + 1) false ++ [true] :=
  (rfl)

/-- Length and step counts of $w_0 = E^{p+1} S E S^{q+1} E$: it has total length
$p + q + 5 \neq p + q + 4$, containing $p + 3$ eastward steps ($E$) and $q + 2$ southward steps
($S$). -/
theorem doubleStarSourceWord_length_and_counts (p q : ℕ) :
    (doubleStarSourceWord p q).length = p + q + 5 ∧
      (doubleStarSourceWord p q).length ≠ p + q + 4 ∧
      (doubleStarSourceWord p q).count true = p + 3 ∧
      (doubleStarSourceWord p q).count false = q + 2 := by
  simp only [doubleStarSourceWord_def, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, List.count_append, List.count_replicate,
    List.count_cons, List.count_nil, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true,
    Bool.true_eq_false, ite_true, ite_false]
  exact ⟨by omega, by omega, trivial, by omega⟩

end StepOneCounterexample

end Papers.arxiv_2605_30781

end
