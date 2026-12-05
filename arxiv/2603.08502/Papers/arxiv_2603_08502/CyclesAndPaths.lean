module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Hibi, Selvi Kara, Dalena Vien,
   "Pseudo-Gorenstein$^{*}$ Graphs", arXiv:2603.08502 (v1), https://arxiv.org/abs/2603.08502v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2603_08502.Preliminaries

import Mathlib.Tactic.FinCases

/-!
# Pseudo-Gorenstein$^{*}$ Cycles and Paths

This module formalizes Section 2 (`Pseudo-Gorenstein$^{*}$ Cycles and Paths`) of Takayuki Hibi,
Selvi Kara, and Dalena Vien, *"Pseudo-Gorenstein$^{*}$ Graphs"* (`arXiv:2603.08502v1`), proved
under standard Lean axioms.

We establish the vertex-deletion and closed-neighborhood deletion graph isomorphisms for paths
and cycles, deduce exact formulas for their independence numbers $\alpha(P_n) = \lceil n/2 \rceil$
and $\alpha(C_n) = \lfloor n/2 \rfloor$ as well as the independence polynomial recursions,
determine the $6$-periodic evaluations $P_{P_n}(-1)$ and $P_{C_n}(-1)$, classify all
pseudo-Gorenstein$^{*}$ cycles and paths modulo $12$, and record the $12$-periodic signed values
$a_n = (-1)^{\lfloor n/2 \rfloor} P_{C_n}(-1)$ and
$b_n = (-1)^{\lceil n/2 \rceil} P_{P_n}(-1)$ together with concrete witnesses.

## Main declarations

- **Deletion isomorphisms, independence numbers, and recursions**:
  `deleteVertex_pathGraph_last_iso`, `deleteClosedNeighbor_pathGraph_last_iso`,
  `deleteVertex_cycleGraph_zero_iso`, `deleteClosedNeighbor_cycleGraph_zero_iso`,
  `indepNum_pathGraph`, `indepNum_cycleGraph`, `independencePolynomial_pathGraph_add_two`,
  `independencePolynomial_cycleGraph_add_three`.
- **Evaluations at $x = -1$**: `pathEvalNegOne`, `pathEvalNegOne_def`, `pathEvalNegOne_zero`,
  `pathEvalNegOne_one`, `pathEvalNegOne_add_two`, `pathEvalNegOne_add_six`,
  `pathEvalNegOne_mod_six`, `cycleEvalNegOne`, `cycleEvalNegOne_def`, `cycleEvalNegOne_eq_sub`,
  `cycleEvalNegOne_add_six`, `cycleEvalNegOne_mod_six`.
- **Classifications of pseudo-Gorenstein$^{*}$ cycles and paths**:
  `isPseudoGorensteinStar_cycleGraph_iff`, `isPseudoGorensteinStar_pathGraph_iff`.
- **Signed values and witnesses**: `cycleSignedValue`, `cycleSignedValue_def`, `pathSignedValue`,
  `pathSignedValue_def`, `cycleSignedValue_eq_hCoeff`, `pathSignedValue_eq_hCoeff`,
  `cycleSignedValue_add_twelve`, `pathSignedValue_add_twelve`, `cycleSignedValue_mod_twelve`,
  `pathSignedValue_mod_twelve`, `isPseudoGorensteinStar_cycleGraph_five`,
  `cycleSignedValue_five`, `not_isPseudoGorensteinStar_cycleGraph_six`, `cycleSignedValue_six`,
  `isPseudoGorensteinStar_cycleGraph_ten`, `cycleSignedValue_ten`,
  `isPseudoGorensteinStar_pathGraph_nine`, `pathSignedValue_nine`,
  `not_isPseudoGorensteinStar_pathGraph_four`, `pathSignedValue_four`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:cycles_paths}`, lines 329–486) of
`main_paper1.tex`:
- `\label{lem:path-minus-one}`: `pathEvalNegOne`, `pathEvalNegOne_zero`, `pathEvalNegOne_one`,
  `pathEvalNegOne_add_two`, `pathEvalNegOne_add_six`, `pathEvalNegOne_mod_six`.
- `\label{lem:cycle-minus-one}`: `cycleEvalNegOne`, `cycleEvalNegOne_eq_sub`,
  `cycleEvalNegOne_add_six`, `cycleEvalNegOne_mod_six`.
- `\label{thm:cycle}`: `isPseudoGorensteinStar_cycleGraph_iff`.
- `\label{thm:path}`: `isPseudoGorensteinStar_pathGraph_iff`.
- `\label{cor:path-cycle-signed-values}`: `cycleSignedValue`, `pathSignedValue`,
  `cycleSignedValue_eq_hCoeff`, `pathSignedValue_eq_hCoeff`, `cycleSignedValue_add_twelve`,
  `pathSignedValue_add_twelve`, `cycleSignedValue_mod_twelve`, `pathSignedValue_mod_twelve`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_08502

/-! ### 1. Deletion Isomorphisms, Independence Numbers, and Recursions -/

section DeletionIsos

private lemma fin_add_one_eq_iff_of_ne_zero {m : ℕ} {x y : Fin (m + 1)} (hx : x.1 ≠ 0) :
    x = y + 1 ↔ x.1 = y.1 + 1 := by
  have h1 : x = y + 1 ↔ x.1 = (y + 1).1 := Fin.ext_iff
  have h2 : (y + 1).1 = if y = Fin.last m then 0 else y.1 + 1 := Fin.val_add_one y
  rw [h1, h2]
  split_ifs with hy
  · have hyval : y.1 = m := (Fin.ext_iff.mp hy).trans (Fin.val_last m)
    omega
  · rfl

private lemma fin_add_one_eq_zero_iff {m : ℕ} (y : Fin (m + 1)) :
    y + 1 = 0 ↔ y.1 = m := by
  have h1 : y + 1 = 0 ↔ (y + 1).1 = (0 : Fin (m + 1)).1 := Fin.ext_iff
  have h2 : (y + 1).1 = if y = Fin.last m then 0 else y.1 + 1 := Fin.val_add_one y
  have h3 : (0 : Fin (m + 1)).1 = 0 := Fin.val_zero (m + 1)
  rw [h1, h2, h3]
  split_ifs with hy
  · have hyval : y.1 = m := (Fin.ext_iff.mp hy).trans (Fin.val_last m)
    exact ⟨fun _ ↦ hyval, fun _ ↦ rfl⟩
  · have hyval : y.1 ≠ m := fun h ↦ hy (Fin.ext (h.trans (Fin.val_last m).symm))
    exact ⟨False.elim, fun h ↦ (hyval h).elim⟩

private lemma fin_sub_one_eq_one_iff_of_ne_zero {m : ℕ} {x y : Fin (m + 1)}
    (hx : x.1 ≠ 0) :
    x - y = 1 ↔ x.1 = y.1 + 1 := by
  refine (sub_eq_iff_eq_add (a := x) (b := y) (c := 1)).trans ?_
  rw [add_comm 1 y]
  exact fin_add_one_eq_iff_of_ne_zero hx

/-- Deleting the last vertex from `pathGraph (n + 1)` yields a graph isomorphic to `pathGraph n`. -/
@[expose] def deleteVertex_pathGraph_last_iso (n : ℕ) :
    (SimpleGraph.pathGraph (n + 1)).deleteVertex (Fin.last n) ≃g SimpleGraph.pathGraph n where
  toFun w := ⟨w.1.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.1.2)
    (fun h ↦ w.2 (Fin.ext (h.trans (Fin.val_last n).symm)))⟩
  invFun i := ⟨Fin.castSucc i, Fin.castSucc_ne_last i⟩
  left_inv w := Subtype.ext (Fin.ext rfl)
  right_inv i := Fin.ext rfl
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.deleteVertex_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
    rfl

/-- Forward map of `deleteVertex_pathGraph_last_iso` preserves the underlying vertex index. -/
@[simp]
lemma deleteVertex_pathGraph_last_iso_apply (n : ℕ)
    (w : {w : Fin (n + 1) // w ≠ Fin.last n}) :
    (deleteVertex_pathGraph_last_iso n w).1 = w.1.1 := rfl

/-- Inverse map of `deleteVertex_pathGraph_last_iso` embeds via `Fin.castSucc`. -/
@[simp]
lemma deleteVertex_pathGraph_last_iso_symm_apply (n : ℕ) (i : Fin n) :
    ((deleteVertex_pathGraph_last_iso n).symm i).1 = Fin.castSucc i := rfl

/-- Deleting the closed neighborhood of the last vertex from `pathGraph (n + 2)` yields a graph
isomorphic to `pathGraph n`. -/
@[expose] def deleteClosedNeighbor_pathGraph_last_iso (n : ℕ) :
    (SimpleGraph.pathGraph (n + 2)).deleteClosedNeighborhood (Fin.last (n + 1)) ≃g
      SimpleGraph.pathGraph n where
  toFun w := ⟨w.1.1, by
    have hw := (SimpleGraph.mem_closedNeighborSet _ (Fin.last (n + 1)) w.1).not.mp w.2
    rw [not_or, SimpleGraph.pathGraph_adj] at hw
    have h1 : w.1.1 ≠ n + 1 := fun h ↦ hw.1 (Fin.ext (h.trans (Fin.val_last (n + 1)).symm))
    have h2 : ¬ ((n + 1) + 1 = w.1.1 ∨ w.1.1 + 1 = n + 1) := hw.2
    omega⟩
  invFun i := ⟨⟨i.1, by omega⟩, by
    rw [SimpleGraph.mem_closedNeighborSet, SimpleGraph.pathGraph_adj]
    rintro (h | h)
    · have h' : i.1 = n + 1 := (Fin.ext_iff.mp h).trans (Fin.val_last (n + 1))
      omega
    · change (n + 1) + 1 = i.1 ∨ i.1 + 1 = n + 1 at h
      omega⟩
  left_inv w := Subtype.ext (Fin.ext rfl)
  right_inv i := Fin.ext rfl
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.deleteClosedNeighborhood_adj, SimpleGraph.pathGraph_adj,
      SimpleGraph.pathGraph_adj]
    rfl

/-- Forward map of `deleteClosedNeighbor_pathGraph_last_iso` preserves the underlying vertex
index. -/
@[simp]
lemma deleteClosedNeighbor_pathGraph_last_iso_apply (n : ℕ)
    (w : {w : Fin (n + 2) //
      w ∉ (SimpleGraph.pathGraph (n + 2)).closedNeighborSet (Fin.last (n + 1))}) :
    (deleteClosedNeighbor_pathGraph_last_iso n w).1 = w.1.1 := rfl

/-- Inverse map of `deleteClosedNeighbor_pathGraph_last_iso` preserves the underlying vertex
index. -/
@[simp]
lemma deleteClosedNeighbor_pathGraph_last_iso_symm_apply (n : ℕ) (i : Fin n) :
    ((deleteClosedNeighbor_pathGraph_last_iso n).symm i).1.1 = i.1 := rfl

/-- Deleting vertex `0` from `cycleGraph (n + 4)` yields a graph isomorphic to
`pathGraph (n + 3)`. -/
@[expose] def deleteVertex_cycleGraph_zero_iso (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 4)).deleteVertex 0 ≃g SimpleGraph.pathGraph (n + 3) where
  toFun w := ⟨w.1.1 - 1, by
    have hw : w.1.1 ≠ 0 := fun h ↦ w.2 (Fin.ext (h.trans (Fin.val_zero (n + 4)).symm))
    omega⟩
  invFun i := ⟨⟨i.1 + 1, by omega⟩,
    fun h ↦ Nat.succ_ne_zero i.1 ((Fin.ext_iff.mp h).trans (Fin.val_zero (n + 4)))⟩
  left_inv w := by
    have hw : w.1.1 ≠ 0 := fun h ↦ w.2 (Fin.ext (h.trans (Fin.val_zero (n + 4)).symm))
    refine Subtype.ext (Fin.ext ?_)
    dsimp only
    omega
  right_inv i := by
    refine Fin.ext ?_
    dsimp only
    omega
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.deleteVertex_adj, SimpleGraph.cycleGraph_adj, SimpleGraph.pathGraph_adj]
    have ha0 : a.1.1 ≠ 0 := fun h ↦ a.2 (Fin.ext (h.trans (Fin.val_zero (n + 4)).symm))
    have hb0 : b.1.1 ≠ 0 := fun h ↦ b.2 (Fin.ext (h.trans (Fin.val_zero (n + 4)).symm))
    rw [fin_sub_one_eq_one_iff_of_ne_zero ha0, fin_sub_one_eq_one_iff_of_ne_zero hb0]
    simp only [Equiv.coe_fn_mk]
    omega

/-- Forward map of `deleteVertex_cycleGraph_zero_iso` shifts vertex indices down by `1`. -/
@[simp]
lemma deleteVertex_cycleGraph_zero_iso_apply (n : ℕ)
    (w : {w : Fin (n + 4) // w ≠ 0}) :
    (deleteVertex_cycleGraph_zero_iso n w).1 = w.1.1 - 1 := rfl

/-- Inverse map of `deleteVertex_cycleGraph_zero_iso` shifts vertex indices up by `1`. -/
@[simp]
lemma deleteVertex_cycleGraph_zero_iso_symm_apply (n : ℕ) (i : Fin (n + 3)) :
    ((deleteVertex_cycleGraph_zero_iso n).symm i).1.1 = i.1 + 1 := rfl

/-- Deleting the closed neighborhood of vertex `0` from `cycleGraph (n + 4)` yields a graph
isomorphic to `pathGraph (n + 1)`. -/
@[expose] def deleteClosedNeighbor_cycleGraph_zero_iso (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 4)).deleteClosedNeighborhood 0 ≃g
      SimpleGraph.pathGraph (n + 1) where
  toFun w := ⟨w.1.1 - 2, by
    have hw := (SimpleGraph.mem_closedNeighborSet _ 0 w.1).not.mp w.2
    rw [not_or, SimpleGraph.cycleGraph_adj, not_or] at hw
    have hw0 : w.1.1 ≠ 0 := fun h ↦ hw.1 (Fin.ext (h.trans (Fin.val_zero (n + 4)).symm))
    have hw_last : w.1.1 ≠ n + 3 := by
      intro h
      rw [← fin_add_one_eq_zero_iff w.1] at h
      apply hw.2.1
      rw [sub_eq_iff_eq_add (a := (0 : Fin (n + 4))) (b := w.1) (c := 1), add_comm 1 w.1, h]
    have hw_one : w.1.1 ≠ 1 := by
      intro h
      apply hw.2.2
      rw [sub_zero, Fin.ext_iff, Fin.val_one]
      exact h
    omega⟩
  invFun i :=
    let v : Fin (n + 4) := ⟨i.1 + 2, by omega⟩
    ⟨v, by
      rw [SimpleGraph.mem_closedNeighborSet, SimpleGraph.cycleGraph_adj]
      rintro (h | h | h)
      · exact Nat.succ_ne_zero (i.1 + 1) ((Fin.ext_iff.mp h).trans (Fin.val_zero _))
      · rw [sub_eq_iff_eq_add (a := (0 : Fin (n + 4))) (b := v) (c := 1),
          add_comm 1 v, eq_comm, fin_add_one_eq_zero_iff] at h
        dsimp only [v] at h
        omega
      · rw [sub_zero, Fin.ext_iff, Fin.val_one] at h
        dsimp only [v] at h
        omega⟩
  left_inv w := by
    have hw := (SimpleGraph.mem_closedNeighborSet _ 0 w.1).not.mp w.2
    rw [not_or, SimpleGraph.cycleGraph_adj, not_or] at hw
    have hw0 : w.1.1 ≠ 0 := fun h ↦ hw.1 (Fin.ext (h.trans (Fin.val_zero (n + 4)).symm))
    have hw1 : w.1.1 ≠ 1 := by
      intro h
      apply hw.2.2
      rw [sub_zero, Fin.ext_iff, Fin.val_one]
      exact h
    refine Subtype.ext (Fin.ext ?_)
    dsimp only
    omega
  right_inv i := by
    refine Fin.ext ?_
    dsimp only
    omega
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.deleteClosedNeighborhood_adj, SimpleGraph.cycleGraph_adj,
      SimpleGraph.pathGraph_adj]
    have ha := (SimpleGraph.mem_closedNeighborSet _ 0 a.1).not.mp a.2
    have hb := (SimpleGraph.mem_closedNeighborSet _ 0 b.1).not.mp b.2
    rw [not_or, SimpleGraph.cycleGraph_adj, not_or] at ha hb
    have ha0 : a.1.1 ≠ 0 := fun h ↦ ha.1 (Fin.ext (h.trans (Fin.val_zero (n + 4)).symm))
    have hb0 : b.1.1 ≠ 0 := fun h ↦ hb.1 (Fin.ext (h.trans (Fin.val_zero (n + 4)).symm))
    have ha1 : a.1.1 ≠ 1 := fun h ↦ ha.2.2 (by rw [sub_zero, Fin.ext_iff, Fin.val_one]; exact h)
    have hb1 : b.1.1 ≠ 1 := fun h ↦ hb.2.2 (by rw [sub_zero, Fin.ext_iff, Fin.val_one]; exact h)
    rw [fin_sub_one_eq_one_iff_of_ne_zero ha0, fin_sub_one_eq_one_iff_of_ne_zero hb0]
    simp only [Equiv.coe_fn_mk]
    omega

/-- Forward map of `deleteClosedNeighbor_cycleGraph_zero_iso` shifts vertex indices down by `2`. -/
@[simp]
lemma deleteClosedNeighbor_cycleGraph_zero_iso_apply (n : ℕ)
    (w : {w : Fin (n + 4) // w ∉ (SimpleGraph.cycleGraph (n + 4)).closedNeighborSet 0}) :
    (deleteClosedNeighbor_cycleGraph_zero_iso n w).1 = w.1.1 - 2 := rfl

/-- Inverse map of `deleteClosedNeighbor_cycleGraph_zero_iso` shifts vertex indices up by `2`. -/
@[simp]
lemma deleteClosedNeighbor_cycleGraph_zero_iso_symm_apply (n : ℕ) (i : Fin (n + 1)) :
    ((deleteClosedNeighbor_cycleGraph_zero_iso n).symm i).1.1 = i.1 + 2 := rfl

private lemma indepNum_pathGraph_zero : (SimpleGraph.pathGraph 0).indepNum = 0 := by
  have hbot : SimpleGraph.pathGraph 0 = ⊥ := Subsingleton.elim _ _
  rw [hbot, SimpleGraph.indepNum_bot, Nat.card_fin]

private lemma indepNum_pathGraph_one : (SimpleGraph.pathGraph 1).indepNum = 1 := by
  have hbot : SimpleGraph.pathGraph 1 = ⊥ := Subsingleton.elim _ _
  rw [hbot, SimpleGraph.indepNum_bot, Nat.card_fin]

/-- The independence number of the path graph $P_n$ is $\alpha(P_n) = \lceil n/2 \rceil$. -/
theorem indepNum_pathGraph (n : ℕ) : (SimpleGraph.pathGraph n).indepNum = (n + 1) / 2 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact indepNum_pathGraph_zero
  | one =>
    exact indepNum_pathGraph_one
  | more k ih0 ih1 =>
    rw [indepNum_eq_max_deleteVertex_succ_deleteClosedNeighbor
      (SimpleGraph.pathGraph (k + 2)) (Fin.last (k + 1)),
      SimpleGraph.indepNum_eq_of_iso (deleteVertex_pathGraph_last_iso (k + 1)),
      SimpleGraph.indepNum_eq_of_iso (deleteClosedNeighbor_pathGraph_last_iso k),
      ih1, ih0]
    omega

/-- The independence number of the cycle graph $C_n$ ($n \ge 3$) is
$\alpha(C_n) = \lfloor n/2 \rfloor$. -/
theorem indepNum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).indepNum = n / 2 := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.indepNum_top_of_nonempty]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [indepNum_eq_max_deleteVertex_succ_deleteClosedNeighbor
      (SimpleGraph.cycleGraph (m + 4)) 0,
      SimpleGraph.indepNum_eq_of_iso (deleteVertex_cycleGraph_zero_iso m),
      SimpleGraph.indepNum_eq_of_iso (deleteClosedNeighbor_cycleGraph_zero_iso m),
      indepNum_pathGraph (m + 3), indepNum_pathGraph (m + 1)]
    omega

private lemma indepPoly_rec {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype {x : V // x ≠ v}] [Fintype {x : V // x ∉ G.closedNeighborSet v}] :
    G.independencePolynomial =
      (G.deleteVertex v).independencePolynomial +
        Polynomial.X * (G.deleteClosedNeighborhood v).independencePolynomial :=
  PaperLib.SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood
    G v

/-- Vertex-deletion recursion for the independence polynomial of $P_{n+2}$:
$P_{P_{n+2}}(x) = P_{P_{n+1}}(x) + x\,P_{P_n}(x)$. -/
theorem independencePolynomial_pathGraph_add_two (n : ℕ) :
    (SimpleGraph.pathGraph (n + 2)).independencePolynomial =
      (SimpleGraph.pathGraph (n + 1)).independencePolynomial +
        Polynomial.X * (SimpleGraph.pathGraph n).independencePolynomial := by
  classical
  rw [indepPoly_rec (SimpleGraph.pathGraph (n + 2)) (Fin.last (n + 1)),
    (deleteVertex_pathGraph_last_iso (n + 1)).independencePolynomial_eq,
    (deleteClosedNeighbor_pathGraph_last_iso n).independencePolynomial_eq]

private lemma indepFinsets_pathGraph_zero :
    (SimpleGraph.pathGraph 0).indepFinsets = {∅} := by
  ext I
  rw [SimpleGraph.mem_indepFinsets, Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim I ∅, fun h ↦ h ▸ by simp [SimpleGraph.IsIndepSet]⟩

private lemma indepFinsets_pathGraph_one :
    (SimpleGraph.pathGraph 1).indepFinsets = {∅, {0}} := by
  ext I
  rw [SimpleGraph.mem_indepFinsets, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    have hsub : I ⊆ ({0} : Finset (Fin 1)) := fun x _ ↦ by
      fin_cases x
      exact Finset.mem_singleton_self 0
    exact Finset.subset_singleton_iff.mp hsub
  · rintro (rfl | rfl) <;> simp [SimpleGraph.IsIndepSet]

private lemma indepFinsets_pathGraph_two :
    (SimpleGraph.pathGraph 2).indepFinsets = {∅, {0}, {1}} := by
  ext I
  rw [SimpleGraph.mem_indepFinsets, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hI
    by_cases h0 : (0 : Fin 2) ∈ I
    · by_cases h1 : (1 : Fin 2) ∈ I
      · exact absurd (by simp [SimpleGraph.pathGraph_adj]) (hI h0 h1 (by decide))
      · refine Or.inr (Or.inl (Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun x hx ↦ ?_⟩))
        fin_cases x
        · rfl
        · exact (h1 hx).elim
    · by_cases h1 : (1 : Fin 2) ∈ I
      · refine Or.inr (Or.inr (Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, fun x hx ↦ ?_⟩))
        fin_cases x
        · exact (h0 hx).elim
        · rfl
      · refine Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
        fin_cases x
        · exact h0 hx
        · exact h1 hx
  · rintro (rfl | rfl | rfl) <;> simp [SimpleGraph.IsIndepSet]

private lemma indepFinsets_cycleGraph_three :
    (SimpleGraph.cycleGraph 3).indepFinsets = {∅, {0}, {1}, {2}} := by
  ext I
  rw [SimpleGraph.mem_indepFinsets]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hI
    by_cases h0 : (0 : Fin 3) ∈ I
    · refine Or.inr (Or.inl (Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun x hx ↦ ?_⟩))
      fin_cases x
      · rfl
      · exact absurd (by decide) (hI h0 hx (by decide))
      · exact absurd (by decide) (hI h0 hx (by decide))
    · by_cases h1 : (1 : Fin 3) ∈ I
      · refine Or.inr (Or.inr (Or.inl
          (Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, fun x hx ↦ ?_⟩)))
        fin_cases x
        · exact (h0 hx).elim
        · rfl
        · exact absurd (by decide) (hI h1 hx (by decide))
      · by_cases h2 : (2 : Fin 3) ∈ I
        · refine Or.inr (Or.inr (Or.inr
            (Finset.eq_singleton_iff_unique_mem.mpr ⟨h2, fun x hx ↦ ?_⟩)))
          fin_cases x
          · exact (h0 hx).elim
          · exact (h1 hx).elim
          · rfl
        · refine Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
          fin_cases x
          · exact h0 hx
          · exact h1 hx
          · exact h2 hx
  · rintro (rfl | rfl | rfl | rfl) <;> simp [SimpleGraph.IsIndepSet]

/-- Vertex-deletion recursion for the independence polynomial of $C_{n+3}$:
$P_{C_{n+3}}(x) = P_{P_{n+2}}(x) + x\,P_{P_n}(x)$. -/
theorem independencePolynomial_cycleGraph_add_three (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).independencePolynomial =
      (SimpleGraph.pathGraph (n + 2)).independencePolynomial +
        Polynomial.X * (SimpleGraph.pathGraph n).independencePolynomial := by
  cases n with
  | zero =>
    have hc3 : (SimpleGraph.cycleGraph 3).independencePolynomial = 1 + 3 * Polynomial.X := by
      rw [SimpleGraph.independencePolynomial_def, indepFinsets_cycleGraph_three,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]
      ring
    have hp2 : (SimpleGraph.pathGraph 2).independencePolynomial = 1 + 2 * Polynomial.X := by
      rw [SimpleGraph.independencePolynomial_def, indepFinsets_pathGraph_two,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]
      ring
    have hp0 : (SimpleGraph.pathGraph 0).independencePolynomial = 1 := by
      rw [SimpleGraph.independencePolynomial_def, indepFinsets_pathGraph_zero,
        Finset.sum_singleton, Finset.card_empty, pow_zero]
    rw [hc3, hp2, hp0]
    ring
  | succ m =>
    classical
    rw [indepPoly_rec (SimpleGraph.cycleGraph (m + 4)) 0,
      (deleteVertex_cycleGraph_zero_iso m).independencePolynomial_eq,
      (deleteClosedNeighbor_cycleGraph_zero_iso m).independencePolynomial_eq]

end DeletionIsos

/-! ### 2. Evaluation of $P_{P_n}(-1)$ and $P_{C_n}(-1)$ -/

section EvaluationsAtNegOne

/-- The evaluation $p_n = P_{P_n}(-1)$ of the independence polynomial of the path graph $P_n$
at $x = -1$. -/
@[expose] noncomputable def pathEvalNegOne (n : ℕ) : ℤ :=
  (SimpleGraph.pathGraph n).independencePolynomial.eval (-1)

/-- Definitional unfolding of `pathEvalNegOne`. -/
lemma pathEvalNegOne_def (n : ℕ) :
    pathEvalNegOne n = (SimpleGraph.pathGraph n).independencePolynomial.eval (-1) := rfl

/-- Base value $p_0 = P_{P_0}(-1) = 1$. -/
theorem pathEvalNegOne_zero : pathEvalNegOne 0 = 1 := by
  rw [pathEvalNegOne_def, SimpleGraph.independencePolynomial_def, indepFinsets_pathGraph_zero]
  simp

/-- Base value $p_1 = P_{P_1}(-1) = 0$. -/
theorem pathEvalNegOne_one : pathEvalNegOne 1 = 0 := by
  rw [pathEvalNegOne_def, SimpleGraph.independencePolynomial_def, indepFinsets_pathGraph_one]
  simp

/-- Linear recurrence $p_{n+2} = p_{n+1} - p_n$ for $P_{P_n}(-1)$. -/
theorem pathEvalNegOne_add_two (n : ℕ) :
    pathEvalNegOne (n + 2) = pathEvalNegOne (n + 1) - pathEvalNegOne n := by
  rw [pathEvalNegOne_def, pathEvalNegOne_def, pathEvalNegOne_def,
    independencePolynomial_pathGraph_add_two, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X]
  ring

/-- Periodicity $p_{n+6} = p_n$ for $P_{P_n}(-1)$. -/
theorem pathEvalNegOne_add_six (n : ℕ) :
    pathEvalNegOne (n + 6) = pathEvalNegOne n := by
  have h2 := pathEvalNegOne_add_two n
  have h3 := pathEvalNegOne_add_two (n + 1)
  have h4 := pathEvalNegOne_add_two (n + 2)
  have h5 := pathEvalNegOne_add_two (n + 3)
  have h6 := pathEvalNegOne_add_two (n + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4 h5 h6
  omega

private lemma pathEvalNegOne_six_mul_add (k r : ℕ) :
    pathEvalNegOne (6 * k + r) = pathEvalNegOne r := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [show 6 * (k + 1) + r = (6 * k + r) + 6 from by omega, pathEvalNegOne_add_six, ih]

/-- Explicit residue classification modulo $6$ for $p_n = P_{P_n}(-1)$. -/
theorem pathEvalNegOne_mod_six (n : ℕ) :
    pathEvalNegOne n =
      if n % 6 = 0 ∨ n % 6 = 5 then 1
      else if n % 6 = 1 ∨ n % 6 = 4 then 0
      else -1 := by
  have h0 : pathEvalNegOne 0 = 1 := pathEvalNegOne_zero
  have h1 : pathEvalNegOne 1 = 0 := pathEvalNegOne_one
  have h2 : pathEvalNegOne 2 = -1 := by
    have h := pathEvalNegOne_add_two 0
    simp only [Nat.zero_add] at h
    omega
  have h3 : pathEvalNegOne 3 = -1 := by
    have h := pathEvalNegOne_add_two 1
    simp only [Nat.reduceAdd] at h
    omega
  have h4 : pathEvalNegOne 4 = 0 := by
    have h := pathEvalNegOne_add_two 2
    simp only [Nat.reduceAdd] at h
    omega
  have h5 : pathEvalNegOne 5 = 1 := by
    have h := pathEvalNegOne_add_two 3
    simp only [Nat.reduceAdd] at h
    omega
  have hdecomp : pathEvalNegOne n = pathEvalNegOne (n % 6) := by
    conv_lhs => rw [← Nat.div_add_mod n 6, pathEvalNegOne_six_mul_add]
  rw [hdecomp]
  have hr : n % 6 < 6 := Nat.mod_lt n (by decide)
  rcases (by omega :
      n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with
    h | h | h | h | h | h <;> simp [h, h0, h1, h2, h3, h4, h5]

/-- The evaluation $c_n = P_{C_n}(-1)$ of the independence polynomial of the cycle graph $C_n$
at $x = -1$. -/
@[expose] noncomputable def cycleEvalNegOne (n : ℕ) : ℤ :=
  (SimpleGraph.cycleGraph n).independencePolynomial.eval (-1)

/-- Definitional unfolding of `cycleEvalNegOne`. -/
lemma cycleEvalNegOne_def (n : ℕ) :
    cycleEvalNegOne n = (SimpleGraph.cycleGraph n).independencePolynomial.eval (-1) := rfl

/-- Expression $c_n = p_{n-1} - p_{n-3}$ for $n \ge 3$. -/
theorem cycleEvalNegOne_eq_sub {n : ℕ} (hn : 3 ≤ n) :
    cycleEvalNegOne n = pathEvalNegOne (n - 1) - pathEvalNegOne (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [cycleEvalNegOne_def, pathEvalNegOne_def, pathEvalNegOne_def,
    show m + 3 - 1 = m + 2 from by omega, show m + 3 - 3 = m from by omega,
    independencePolynomial_cycleGraph_add_three, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X]
  ring

/-- Periodicity $c_{n+6} = c_n$ for $n \ge 3$. -/
theorem cycleEvalNegOne_add_six {n : ℕ} (hn : 3 ≤ n) :
    cycleEvalNegOne (n + 6) = cycleEvalNegOne n := by
  rw [cycleEvalNegOne_eq_sub (by omega), cycleEvalNegOne_eq_sub hn,
    show n + 6 - 1 = (n - 1) + 6 from by omega,
    show n + 6 - 3 = (n - 3) + 6 from by omega,
    pathEvalNegOne_add_six, pathEvalNegOne_add_six]

/-- Explicit residue classification modulo $6$ for $c_n = P_{C_n}(-1)$ ($n \ge 3$). -/
theorem cycleEvalNegOne_mod_six {n : ℕ} (hn : 3 ≤ n) :
    cycleEvalNegOne n =
      if n % 6 = 0 then 2
      else if n % 6 = 1 ∨ n % 6 = 5 then 1
      else if n % 6 = 2 ∨ n % 6 = 4 then -1
      else -2 := by
  rw [cycleEvalNegOne_eq_sub hn, pathEvalNegOne_mod_six (n - 1), pathEvalNegOne_mod_six (n - 3)]
  have hr : n % 6 < 6 := Nat.mod_lt n (by decide)
  rcases (by omega :
      n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with
    h | h | h | h | h | h
  · have h1 : (n - 1) % 6 = 5 := by omega
    have h3 : (n - 3) % 6 = 3 := by omega
    simp [h, h1, h3]
  · have h1 : (n - 1) % 6 = 0 := by omega
    have h3 : (n - 3) % 6 = 4 := by omega
    simp [h, h1, h3]
  · have h1 : (n - 1) % 6 = 1 := by omega
    have h3 : (n - 3) % 6 = 5 := by omega
    simp [h, h1, h3]
  · have h1 : (n - 1) % 6 = 2 := by omega
    have h3 : (n - 3) % 6 = 0 := by omega
    simp [h, h1, h3]
  · have h1 : (n - 1) % 6 = 3 := by omega
    have h3 : (n - 3) % 6 = 1 := by omega
    simp [h, h1, h3]
  · have h1 : (n - 1) % 6 = 4 := by omega
    have h3 : (n - 3) % 6 = 2 := by omega
    simp [h, h1, h3]

end EvaluationsAtNegOne

/-! ### 3. Classifications of Pseudo-Gorenstein$^{*}$ Cycles and Paths -/

section Classifications

private lemma neg_one_pow_eq_mod_two (k : ℕ) :
    (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k % 2) := by
  conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul]
  norm_num

private lemma neg_one_pow_div_two_eq (n : ℕ) :
    (-1 : ℤ) ^ (n / 2) = (-1 : ℤ) ^ ((n % 12) / 2) := by
  rw [neg_one_pow_eq_mod_two (n / 2), neg_one_pow_eq_mod_two ((n % 12) / 2),
    show (n / 2) % 2 = ((n % 12) / 2) % 2 from by omega]

private lemma neg_one_pow_succ_div_two_eq (n : ℕ) :
    (-1 : ℤ) ^ ((n + 1) / 2) = (-1 : ℤ) ^ ((n % 12 + 1) / 2) := by
  rw [neg_one_pow_eq_mod_two ((n + 1) / 2), neg_one_pow_eq_mod_two ((n % 12 + 1) / 2),
    show ((n + 1) / 2) % 2 = ((n % 12 + 1) / 2) % 2 from by omega]

private lemma mod_twelve_cases (n : ℕ) :
    n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨
    n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by
  omega

/-- A cycle $C_n$ ($n \ge 3$) is pseudo-Gorenstein$^{*}$ if and only if
$n \equiv 1, 2, 5, 10 \pmod{12}$. -/
theorem isPseudoGorensteinStar_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    IsPseudoGorensteinStar (SimpleGraph.cycleGraph n) ↔
      n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 10 := by
  rw [isPseudoGorensteinStar_iff, ← cycleEvalNegOne_def, indepNum_cycleGraph hn,
    cycleEvalNegOne_mod_six hn, neg_one_pow_div_two_eq n, show n % 6 = (n % 12) % 6 from by omega]
  rcases mod_twelve_cases n with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- A path $P_n$ is pseudo-Gorenstein$^{*}$ if and only if
$n \equiv 0, 2, 9, 11 \pmod{12}$. -/
theorem isPseudoGorensteinStar_pathGraph_iff (n : ℕ) :
    IsPseudoGorensteinStar (SimpleGraph.pathGraph n) ↔
      n % 12 = 0 ∨ n % 12 = 2 ∨ n % 12 = 9 ∨ n % 12 = 11 := by
  rw [isPseudoGorensteinStar_iff, ← pathEvalNegOne_def, indepNum_pathGraph n,
    pathEvalNegOne_mod_six n, neg_one_pow_succ_div_two_eq n,
    show n % 6 = (n % 12) % 6 from by omega]
  rcases mod_twelve_cases n with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

end Classifications

/-! ### 4. Signed Values and Concrete Witnesses -/

section SignedValuesAndWitnesses

/-- The signed evaluation $a_n = (-1)^{\lfloor n/2 \rfloor} P_{C_n}(-1)$ for the cycle $C_n$. -/
@[expose] noncomputable def cycleSignedValue (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n / 2) * (SimpleGraph.cycleGraph n).independencePolynomial.eval (-1)

/-- Definitional unfolding of `cycleSignedValue`. -/
lemma cycleSignedValue_def (n : ℕ) :
    cycleSignedValue n =
      (-1 : ℤ) ^ (n / 2) * (SimpleGraph.cycleGraph n).independencePolynomial.eval (-1) := rfl

/-- The signed evaluation $b_n = (-1)^{\lceil n/2 \rceil} P_{P_n}(-1)$ for the path $P_n$. -/
@[expose] noncomputable def pathSignedValue (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((n + 1) / 2) * (SimpleGraph.pathGraph n).independencePolynomial.eval (-1)

/-- Definitional unfolding of `pathSignedValue`. -/
lemma pathSignedValue_def (n : ℕ) :
    pathSignedValue n =
      (-1 : ℤ) ^ ((n + 1) / 2) * (SimpleGraph.pathGraph n).independencePolynomial.eval (-1) := rfl

/-- For $n \ge 3$, `cycleSignedValue n` equals the top $h$-polynomial coefficient
$h_{\alpha(C_n)}(C_n)$. -/
theorem cycleSignedValue_eq_hCoeff {n : ℕ} (hn : 3 ≤ n) :
    cycleSignedValue n = hCoeff (SimpleGraph.cycleGraph n) (SimpleGraph.cycleGraph n).indepNum := by
  rw [cycleSignedValue_def, hCoeff_indepNum_eq, indepNum_cycleGraph hn]

/-- For every $n$, `pathSignedValue n` equals the top $h$-polynomial coefficient
$h_{\alpha(P_n)}(P_n)$. -/
theorem pathSignedValue_eq_hCoeff (n : ℕ) :
    pathSignedValue n = hCoeff (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph n).indepNum := by
  rw [pathSignedValue_def, hCoeff_indepNum_eq, indepNum_pathGraph n]

/-- Periodicity $a_{n+12} = a_n$ for $n \ge 3$. -/
theorem cycleSignedValue_add_twelve {n : ℕ} (hn : 3 ≤ n) :
    cycleSignedValue (n + 12) = cycleSignedValue n := by
  rw [cycleSignedValue_def, cycleSignedValue_def, ← cycleEvalNegOne_def, ← cycleEvalNegOne_def]
  have hc : cycleEvalNegOne (n + 12) = cycleEvalNegOne n := by
    rw [show n + 12 = (n + 6) + 6 from rfl, cycleEvalNegOne_add_six (by omega),
      cycleEvalNegOne_add_six hn]
  have hp : (-1 : ℤ) ^ ((n + 12) / 2) = (-1 : ℤ) ^ (n / 2) := by
    rw [neg_one_pow_eq_mod_two ((n + 12) / 2), neg_one_pow_eq_mod_two (n / 2),
      show (n + 12) / 2 % 2 = n / 2 % 2 from by omega]
  rw [hc, hp]

/-- Periodicity $b_{n+12} = b_n$ for all $n$. -/
theorem pathSignedValue_add_twelve (n : ℕ) :
    pathSignedValue (n + 12) = pathSignedValue n := by
  rw [pathSignedValue_def, pathSignedValue_def, ← pathEvalNegOne_def, ← pathEvalNegOne_def]
  have hp_eval : pathEvalNegOne (n + 12) = pathEvalNegOne n := by
    rw [show n + 12 = (n + 6) + 6 from rfl, pathEvalNegOne_add_six, pathEvalNegOne_add_six]
  have hp_pow : (-1 : ℤ) ^ ((n + 12 + 1) / 2) = (-1 : ℤ) ^ ((n + 1) / 2) := by
    rw [neg_one_pow_eq_mod_two ((n + 12 + 1) / 2), neg_one_pow_eq_mod_two ((n + 1) / 2),
      show (n + 12 + 1) / 2 % 2 = (n + 1) / 2 % 2 from by omega]
  rw [hp_eval, hp_pow]

/-- Explicit residue classification modulo $12$ for
$a_n = (-1)^{\lfloor n/2 \rfloor} P_{C_n}(-1)$ ($n \ge 3$). -/
theorem cycleSignedValue_mod_twelve {n : ℕ} (hn : 3 ≤ n) :
    cycleSignedValue n =
      if n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 10 then 1
      else if n % 12 = 4 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 11 then -1
      else if n % 12 = 0 ∨ n % 12 = 3 then 2
      else -2 := by
  rw [cycleSignedValue_def, ← cycleEvalNegOne_def, cycleEvalNegOne_mod_six hn,
    neg_one_pow_div_two_eq n, show n % 6 = (n % 12) % 6 from by omega]
  rcases mod_twelve_cases n with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- Explicit residue classification modulo $12$ for
$b_n = (-1)^{\lceil n/2 \rceil} P_{P_n}(-1)$. -/
theorem pathSignedValue_mod_twelve (n : ℕ) :
    pathSignedValue n =
      if n % 12 = 0 ∨ n % 12 = 2 ∨ n % 12 = 9 ∨ n % 12 = 11 then 1
      else if n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 8 then -1
      else 0 := by
  rw [pathSignedValue_def, ← pathEvalNegOne_def, pathEvalNegOne_mod_six n,
    neg_one_pow_succ_div_two_eq n, show n % 6 = (n % 12) % 6 from by omega]
  rcases mod_twelve_cases n with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- Concrete witness: the $5$-cycle $C_5$ is pseudo-Gorenstein$^{*}$. -/
theorem isPseudoGorensteinStar_cycleGraph_five :
    IsPseudoGorensteinStar (SimpleGraph.cycleGraph 5) := by
  rw [isPseudoGorensteinStar_cycleGraph_iff (by decide)]
  decide

/-- Concrete witness: $a_5 = 1$. -/
theorem cycleSignedValue_five : cycleSignedValue 5 = 1 := by
  rw [cycleSignedValue_mod_twelve (by decide)]
  decide

/-- Concrete witness: the $6$-cycle $C_6$ is not pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_cycleGraph_six :
    ¬ IsPseudoGorensteinStar (SimpleGraph.cycleGraph 6) := by
  rw [isPseudoGorensteinStar_cycleGraph_iff (by decide)]
  decide

/-- Concrete witness: $a_6 = -2$. -/
theorem cycleSignedValue_six : cycleSignedValue 6 = -2 := by
  rw [cycleSignedValue_mod_twelve (by decide)]
  decide

/-- Concrete witness: the $10$-cycle $C_{10}$ is pseudo-Gorenstein$^{*}$. -/
theorem isPseudoGorensteinStar_cycleGraph_ten :
    IsPseudoGorensteinStar (SimpleGraph.cycleGraph 10) := by
  rw [isPseudoGorensteinStar_cycleGraph_iff (by decide)]
  decide

/-- Concrete witness: $a_{10} = 1$. -/
theorem cycleSignedValue_ten : cycleSignedValue 10 = 1 := by
  rw [cycleSignedValue_mod_twelve (by decide)]
  decide

/-- Concrete witness: the $9$-path $P_9$ is pseudo-Gorenstein$^{*}$. -/
theorem isPseudoGorensteinStar_pathGraph_nine :
    IsPseudoGorensteinStar (SimpleGraph.pathGraph 9) := by
  rw [isPseudoGorensteinStar_pathGraph_iff]
  decide

/-- Concrete witness: $b_9 = 1$. -/
theorem pathSignedValue_nine : pathSignedValue 9 = 1 := by
  rw [pathSignedValue_mod_twelve]
  decide

/-- Concrete witness: the $4$-path $P_4$ is not pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_pathGraph_four :
    ¬ IsPseudoGorensteinStar (SimpleGraph.pathGraph 4) := by
  rw [isPseudoGorensteinStar_pathGraph_iff]
  decide

/-- Concrete witness: $b_4 = 0$. -/
theorem pathSignedValue_four : pathSignedValue 4 = 0 := by
  rw [pathSignedValue_mod_twelve]
  decide

end SignedValuesAndWitnesses

end Papers.arxiv_2603_08502
