module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   "Induced paths and cycles in factor graphs of split graphs", arXiv:2603.14061,
   https://arxiv.org/abs/2603.14061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Papers.arxiv_2603_14061.InducedPaths

import Mathlib.Tactic.FinCases

/-!
# Induced Cycles in Factor Graphs of Split Graphs

This module formalizes Section 3 of Schvöllner and Pastine (`arXiv:2603.14061`), characterizing
possible induced cycle lengths in the factor graph `Φ(S)` of a finite split graph `(S, K, I)`.

## Main declarations

- `Papers.arxiv_2603_14061.hasInducedCycle_le_five`: any induced cycle in `Φ(S)` has at most `5`
  vertices.
- `Papers.arxiv_2603_14061.not_hasInducedCycle_five`: `Φ(S)` contains no induced `5`-cycle.
- `Papers.arxiv_2603_14061.hasInducedCycle_le_four`,
  `Papers.arxiv_2603_14061.not_hasInducedCycle_of_five_le`,
  `Papers.arxiv_2603_14061.isCycle_isChordless_length_le_four`,
  `Papers.arxiv_2603_14061.isCycle_isChordless_length_eq_three_or_four`: upper bound `n ≤ 4` for
  all induced (and walk-level chordless) cycles in `Φ(S)`.
- `Papers.arxiv_2603_14061.exists_factorSimpleGraph_hasInducedCycle_three`,
  `Papers.arxiv_2603_14061.exists_factorSimpleGraph_hasInducedCycle_four`: concrete realizability
  witnesses showing that both `C₃` and `C₄` occur as induced cycles.

## Source correspondence

Compiled source (`arXiv:2603.14061`):
`Induced_paths_and_cycles_in_factor_graphs_of_split_graphs.tex`.

- `\label{no.hay.C_5.en.Phi.con.|C|<6}`: `hasInducedCycle_le_five`.
- `\label{no.hay.C_5.en.Phi}`: `not_hasInducedCycle_five`.
- `\label{ciclos.inducidos.en.Phi}`: `hasInducedCycle_le_four`, `not_hasInducedCycle_of_five_le`,
  `isCycle_isChordless_length_le_four`, `isCycle_isChordless_length_eq_three_or_four`.
- Section 3 realizability (`C₃`, `C₄`): `exists_factorSimpleGraph_hasInducedCycle_three`,
  `exists_factorSimpleGraph_hasInducedCycle_four`.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2603_14061

section CycleHelpers

private def cycleGraphRotate (n : ℕ) [NeZero n] (r : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toFun i := i + r
  invFun i := i - r
  left_inv i := add_sub_cancel_right i r
  right_inv i := sub_add_cancel i r
  map_rel_iff' {a b} := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    cases m with
    | zero => simp [SimpleGraph.cycleGraph_one_adj]
    | succ k =>
      change (SimpleGraph.cycleGraph (k + 2)).Adj (a + r) (b + r) ↔
        (SimpleGraph.cycleGraph (k + 2)).Adj a b
      simp only [SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]

private def cycleGraphNeg (n : ℕ) [NeZero n] :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toFun i := -i
  invFun i := -i
  left_inv := neg_neg
  right_inv := neg_neg
  map_rel_iff' {a b} := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    cases m with
    | zero => simp [SimpleGraph.cycleGraph_one_adj]
    | succ k =>
      change (SimpleGraph.cycleGraph (k + 2)).Adj (-a) (-b) ↔
        (SimpleGraph.cycleGraph (k + 2)).Adj a b
      simp only [SimpleGraph.cycleGraph_adj, neg_sub_neg, or_comm]

private lemma fin_sub_val_eq_one_iff {n : ℕ} (hn : 3 ≤ n) {a b : Fin (n - 1)} :
    ((⟨a.val, by omega⟩ - ⟨b.val, by omega⟩ : Fin n)).val = 1 ↔ b.val + 1 = a.val := by
  let a' : Fin n := ⟨a.val, by omega⟩
  let b' : Fin n := ⟨b.val, by omega⟩
  change (a' - b').val = 1 ↔ b.val + 1 = a.val
  have ha : a.val < n - 1 := a.isLt
  have hb : b.val < n - 1 := b.isLt
  rcases le_or_gt b' a' with hle | hlt
  · rw [Fin.sub_val_of_le hle]
    have hle' : b.val ≤ a.val := hle
    dsimp [a', b']
    omega
  · rw [Fin.coe_sub_iff_lt.mpr hlt]
    have hlt' : a.val < b.val := hlt
    dsimp [a', b']
    omega

private def pathGraphToCycleGraph (n : ℕ) (hn : 3 ≤ n) :
    SimpleGraph.pathGraph (n - 1) ↪g SimpleGraph.cycleGraph n where
  toFun i := ⟨i.val, by omega⟩
  inj' a b hab := Fin.ext (Fin.mk.inj hab)
  map_rel_iff' {a b} := by
    change (SimpleGraph.cycleGraph n).Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ↔
      (SimpleGraph.pathGraph (n - 1)).Adj a b
    rw [SimpleGraph.cycleGraph_adj', SimpleGraph.pathGraph_adj,
      fin_sub_val_eq_one_iff hn, fin_sub_val_eq_one_iff hn, or_comm]

private lemma exists_max_zero_cycle_embedding {V : Type*} {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ} [NeZero n]
    (C : SimpleGraph.cycleGraph n ↪g factorSimpleGraph S K I hKI) :
    ∃ C' : SimpleGraph.cycleGraph n ↪g factorSimpleGraph S K I hKI,
      ∀ j : Fin n, S.degree (C' j).1 ≤ S.degree (C' 0).1 := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun j ↦ S.degree (C j).1) ⟨0, Finset.mem_univ _⟩
  refine ⟨C.comp (cycleGraphRotate n i₀).toEmbedding, fun j ↦ ?_⟩
  change S.degree (C (j + i₀)).1 ≤ S.degree (C (0 + i₀)).1
  rw [zero_add]
  exact hi₀ (j + i₀) (Finset.mem_univ _)

private def embeddingCycleGraphOfIsChordless {W : Type*} {G : SimpleGraph W} {u : W}
    {c : G.Walk u u} (hc : c.IsCycle) (hcl : c.IsChordless) :
    SimpleGraph.cycleGraph c.length ↪g G where
  toFun i := c.getVert i.val
  inj' _ _ hij := Fin.ext <| hc.getVert_injOn' (by simp; omega) (by simp; omega) hij
  map_rel_iff' {i j} := by
    have h3 : 3 ≤ c.length := hc.three_le_length
    have key {a b : Fin c.length} (hab : (b - a).val = 1) :
        G.Adj (c.getVert a) (c.getVert b) := by
      rcases Nat.lt_or_ge b.val a.val with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
        rw [show a.val = c.length - 1 by omega, show b.val = 0 by omega,
          SimpleGraph.Walk.getVert_zero]
        exact c.adj_penultimate hc.not_nil
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
        exact (show b.val = a.val + 1 by omega) ▸ c.adj_getVert_succ a.isLt
    refine ⟨fun hadj ↦ ?_, fun hcg ↦
      (SimpleGraph.cycleGraph_adj'.mp hcg).elim (fun h ↦ (key h).symm) key⟩
    obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp
      (hcl.mem_edges (c.getVert_mem_support i.val) (c.getVert_mem_support j.val) hadj)
    have step {a b : Fin c.length} (ha : c.getVert k = c.getVert a.val)
        (hb : c.getVert (k + 1) = c.getVert b.val) : (b - a).val = 1 := by
      have hka : k = a.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) ha
      rw [hka] at hb
      by_cases hlast : a.val + 1 = c.length
      · rw [hlast, c.getVert_length] at hb
        have hb0 : 0 = b.val := hc.getVert_injOn' (by simp) (by simp; omega)
          (c.getVert_zero.trans hb)
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
      · have hb1 : a.val + 1 = b.val :=
          hc.getVert_injOn' (by simp; omega) (by simp; omega) hb
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    exact SimpleGraph.cycleGraph_adj'.mpr ((Sym2.eq_iff.mp heq).elim
      (fun ⟨hi, hj⟩ ↦ .inr (step hi hj)) (fun ⟨hj, hi⟩ ↦ .inl (step hj hi)))

end CycleHelpers

section InducedCycleBounds

variable {V : Type*}

/-- Any induced cycle in `factorSimpleGraph S K I hKI` has at most `5` vertices. -/
theorem hasInducedCycle_le_five [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {n : ℕ}
    (hC : (factorSimpleGraph S K I hKI).HasInducedCycle n) : n ≤ 5 := by
  classical
  have : S.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  by_contra! hgt
  have hn6 : 6 ≤ n := hgt
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C₀⟩ := hC
  obtain ⟨C, hmax⟩ := exists_max_zero_cycle_embedding C₀
  let P : SimpleGraph.pathGraph (n - 1) ↪g factorSimpleGraph S K I hKI :=
    C.comp (pathGraphToCycleGraph n (by omega))
  let P' : SimpleGraph.pathGraph (n - 1) ↪g factorSimpleGraph S K I hKI :=
    C.comp ((cycleGraphNeg n).toEmbedding.comp (pathGraphToCycleGraph n (by omega)))
  have hP_eval : ∀ j : Fin (n - 1), P j = C ⟨j.val, by omega⟩ := fun _ ↦ rfl
  have hP'_eval : ∀ j : Fin (n - 1), P' j = C (-⟨j.val, by omega⟩) := fun _ ↦ rfl
  have hmaxP : ∀ j : Fin (n - 1),
      S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1 := by
    intro j
    rw [hP_eval, hP_eval, show (⟨0, by omega⟩ : Fin n) = 0 from Fin.ext rfl]
    exact hmax _
  have hmaxP' : ∀ j : Fin (n - 1),
      S.degree (P' j).1 ≤ S.degree (P' ⟨0, by omega⟩).1 := by
    intro j
    rw [hP'_eval, hP'_eval, show (⟨0, by omega⟩ : Fin n) = 0 from Fin.ext rfl, neg_zero]
    exact hmax _
  have hsub1 :
      S.neighborSet (C ⟨n - 2, by omega⟩).1 ⊆ S.neighborSet (C ⟨2, by omega⟩).1 := by
    have hres := (inducedPath_degree_ge_and_neighborSet_subset (by omega : 2 ≤ n - 1) P hmaxP
      ⟨2, by omega⟩ ⟨n - 2, by omega⟩ (by simp; omega)).2
    rwa [hP_eval, hP_eval] at hres
  have hneg2 : -(⟨2, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := by
    refine neg_eq_of_add_eq_zero_right (Fin.ext ?_)
    rw [Fin.val_add, Fin.val_zero, show 2 + (n - 2) = n by omega, Nat.mod_self]
  have hneg_n2 : -(⟨n - 2, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by
    rw [← hneg2, neg_neg]
  have hsub2 :
      S.neighborSet (C ⟨2, by omega⟩).1 ⊆ S.neighborSet (C ⟨n - 2, by omega⟩).1 := by
    have hres := (inducedPath_degree_ge_and_neighborSet_subset (by omega : 2 ≤ n - 1) P' hmaxP'
      ⟨2, by omega⟩ ⟨n - 2, by omega⟩ (by simp; omega)).2
    rwa [hP'_eval, hP'_eval, hneg2, hneg_n2] at hres
  have hNeq :
      S.neighborSet (C ⟨2, by omega⟩).1 = S.neighborSet (C ⟨n - 2, by omega⟩).1 :=
    Set.Subset.antisymm hsub2 hsub1
  have hPhiNeq := factorSimpleGraph_neighborSet_eq_of_neighborSet_eq S K I hKI hNeq
  have hadj12 : (SimpleGraph.cycleGraph n).Adj ⟨2, by omega⟩ ⟨1, by omega⟩ := by
    rw [SimpleGraph.cycleGraph_adj']
    left
    rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp))]
    simp
  have hmem : C ⟨1, by omega⟩ ∈
      (factorSimpleGraph S K I hKI).neighborSet (C ⟨2, by omega⟩) :=
    C.map_adj_iff.mpr hadj12
  rw [hPhiNeq, SimpleGraph.mem_neighborSet, C.map_adj_iff, SimpleGraph.cycleGraph_adj'] at hmem
  rcases hmem with h | h
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp; omega))] at h
    dsimp only at h
    omega
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by simp; omega))] at h
    dsimp only at h
    omega

/-- The factor graph `factorSimpleGraph S K I hKI` contains no induced `5`-cycle. -/
theorem not_hasInducedCycle_five [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) :
    ¬ (factorSimpleGraph S K I hKI).HasInducedCycle 5 := by
  classical
  have : S.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  rintro ⟨C₀⟩
  obtain ⟨C, hmax⟩ := exists_max_zero_cycle_embedding C₀
  let P : SimpleGraph.pathGraph 4 ↪g factorSimpleGraph S K I hKI :=
    C.comp (pathGraphToCycleGraph 5 (by decide))
  let P' : SimpleGraph.pathGraph 4 ↪g factorSimpleGraph S K I hKI :=
    C.comp ((cycleGraphNeg 5).toEmbedding.comp (pathGraphToCycleGraph 5 (by decide)))
  have hP_eval : ∀ j : Fin 4, P j = C ⟨j.val, by omega⟩ := fun _ ↦ rfl
  have hP'_eval : ∀ j : Fin 4, P' j = C (-⟨j.val, by omega⟩) := fun _ ↦ rfl
  have hmaxP : ∀ j : Fin 4, S.degree (P j).1 ≤ S.degree (P ⟨0, by decide⟩).1 := by
    intro j
    rw [hP_eval, hP_eval, show (⟨0, by omega⟩ : Fin 5) = 0 from Fin.ext rfl]
    exact hmax _
  have hmaxP' : ∀ j : Fin 4, S.degree (P' j).1 ≤ S.degree (P' ⟨0, by decide⟩).1 := by
    intro j
    rw [hP'_eval, hP'_eval, show (⟨0, by omega⟩ : Fin 5) = 0 from Fin.ext rfl, neg_zero]
    exact hmax _
  have h31 : S.neighborSet (C 3).1 ⊆ S.neighborSet (C 1).1 := by
    have hres := (inducedPath_degree_ge_and_neighborSet_subset (by decide : 2 ≤ 4) P hmaxP
      1 3 (by decide)).2
    rw [hP_eval, hP_eval] at hres
    exact hres
  have h24 : S.neighborSet (C 2).1 ⊆ S.neighborSet (C 4).1 := by
    have hres := (inducedPath_degree_ge_and_neighborSet_subset (by decide : 2 ≤ 4) P' hmaxP'
      1 3 (by decide)).2
    rw [hP'_eval, hP'_eval] at hres
    have hm1 : -(⟨(1 : Fin 4).val, by omega⟩ : Fin 5) = 4 := by decide
    have hm3 : -(⟨(3 : Fin 4).val, by omega⟩ : Fin 5) = 2 := by decide
    rwa [hm1, hm3] at hres
  have hn14 : ¬ (factorSimpleGraph S K I hKI).Adj (C 1) (C 4) :=
    mt C.map_adj_iff.mp (by decide)
  rcases (not_factorSimpleGraph_adj_iff_subset_or_subset S K I hKI (C 1) (C 4)).mp hn14 with
    h14 | h41
  · have h34 : S.neighborSet (C 3).1 ⊆ S.neighborSet (C 4).1 := h31.trans h14
    have hn34 :=
      ((not_factorSimpleGraph_adj_iff_subset_or_subset S K I hKI (C 3) (C 4)).mpr (.inl h34))
    exact hn34 (C.map_adj_iff.mpr (by decide))
  · have h21 : S.neighborSet (C 2).1 ⊆ S.neighborSet (C 1).1 := h24.trans h41
    have hn21 :=
      ((not_factorSimpleGraph_adj_iff_subset_or_subset S K I hKI (C 2) (C 1)).mpr (.inl h21))
    exact hn21 (C.map_adj_iff.mpr (by decide))

/-- Every induced cycle in `factorSimpleGraph S K I hKI` has at most `4` vertices. -/
theorem hasInducedCycle_le_four [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {n : ℕ}
    (hC : (factorSimpleGraph S K I hKI).HasInducedCycle n) : n ≤ 4 := by
  have h5 : n ≤ 5 := hasInducedCycle_le_five S K I hKI hC
  by_contra! h4
  have hn : n = 5 := by omega
  subst hn
  exact not_hasInducedCycle_five S K I hKI hC

/-- For `n ≥ 5`, `factorSimpleGraph S K I hKI` has no induced `n`-cycle. -/
theorem not_hasInducedCycle_of_five_le [Finite V] (S : SimpleGraph V) (K I : Set V)
    (hKI : S.IsSplitPartition K I) {n : ℕ} (hn : 5 ≤ n) :
    ¬ (factorSimpleGraph S K I hKI).HasInducedCycle n :=
  fun hC ↦ absurd (hasInducedCycle_le_four S K I hKI hC) (by omega)

/-- Walk-level form: every chordless simple cycle in `factorSimpleGraph S K I hKI` has length at
most `4`. -/
theorem isCycle_isChordless_length_le_four [Finite V] {S : SimpleGraph V}
    {K I : Set V} {hKI : S.IsSplitPartition K I} {u : ↑I}
    {c : (factorSimpleGraph S K I hKI).Walk u u} (hc : c.IsCycle) (hcl : c.IsChordless) :
    c.length ≤ 4 :=
  hasInducedCycle_le_four S K I hKI ⟨embeddingCycleGraphOfIsChordless hc hcl⟩

/-- Every chordless simple cycle in `factorSimpleGraph S K I hKI` has length `3` or `4`. -/
theorem isCycle_isChordless_length_eq_three_or_four [Finite V] {S : SimpleGraph V}
    {K I : Set V} {hKI : S.IsSplitPartition K I} {u : ↑I}
    {c : (factorSimpleGraph S K I hKI).Walk u u} (hc : c.IsCycle) (hcl : c.IsChordless) :
    c.length = 3 ∨ c.length = 4 := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have h4 : c.length ≤ 4 := isCycle_isChordless_length_le_four hc hcl
  omega

end InducedCycleBounds

section RealizabilityWitnesses

private def cycle3SplitGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
      (u = 0 ∧ v = 3) ∨ (v = 0 ∧ u = 3) ∨
      (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4) ∨
      (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, huv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hv, hu, huv.symm⟩
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private instance : DecidableRel cycle3SplitGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨ _))

private lemma isSplitPartition_cycle3SplitGraph :
    cycle3SplitGraph.IsSplitPartition ({3, 4, 5} : Set (Fin 6)) ({0, 1, 2} : Set (Fin 6)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    intro x ⟨hxK, hxI⟩
    fin_cases x <;> simp at hxK hxI
  · ext x
    fin_cases x <;> simp
  · intro x hx y hy hxy
    fin_cases x <;> fin_cases y <;> simp_all [cycle3SplitGraph]
  · intro x hx y hy _ hadj
    fin_cases x <;> fin_cases y <;> simp_all [cycle3SplitGraph]

/-- Realizability of `C₃`: there exists a finite split graph whose factor graph contains an
induced `3`-cycle. -/
theorem exists_factorSimpleGraph_hasInducedCycle_three :
    ∃ (S : SimpleGraph (Fin 6)) (K I : Set (Fin 6)) (hKI : S.IsSplitPartition K I),
      (factorSimpleGraph S K I hKI).HasInducedCycle 3 := by
  let f : Fin 3 → ↥({0, 1, 2} : Set (Fin 6)) := fun
    | 0 => ⟨0, by simp⟩
    | 1 => ⟨1, by simp⟩
    | 2 => ⟨2, by simp⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hmap : ∀ {a b : Fin 3},
      (factorSimpleGraph cycle3SplitGraph {3, 4, 5} {0, 1, 2}
        isSplitPartition_cycle3SplitGraph).Adj (f a) (f b) ↔
        (SimpleGraph.cycleGraph 3).Adj a b := by
    intro a b
    rw [factorSimpleGraph_adj_iff, factorGraph_adj_iff]
    fin_cases a <;> fin_cases b
    · simp [f]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨3, ?_⟩, ⟨4, ?_⟩⟩ (by decide) <;>
        simp [f, cycle3SplitGraph]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨3, ?_⟩, ⟨5, ?_⟩⟩ (by decide) <;>
        simp [f, cycle3SplitGraph]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨4, ?_⟩, ⟨3, ?_⟩⟩ (by decide) <;>
        simp [f, cycle3SplitGraph]
    · simp [f]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨4, ?_⟩, ⟨5, ?_⟩⟩ (by decide) <;>
        simp [f, cycle3SplitGraph]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨5, ?_⟩, ⟨3, ?_⟩⟩ (by decide) <;>
        simp [f, cycle3SplitGraph]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨5, ?_⟩, ⟨4, ?_⟩⟩ (by decide) <;>
        simp [f, cycle3SplitGraph]
    · simp [f]
  exact ⟨cycle3SplitGraph, {3, 4, 5}, {0, 1, 2}, isSplitPartition_cycle3SplitGraph,
    ⟨⟨⟨f, hinj⟩, hmap⟩⟩⟩

private def cycle4SplitGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    (4 ≤ u.val ∧ 4 ≤ v.val ∧ u ≠ v) ∨
      (u = 0 ∧ v = 4) ∨ (v = 0 ∧ u = 4) ∨
      (u = 1 ∧ v = 5) ∨ (v = 1 ∧ u = 5) ∨
      (u = 2 ∧ (v = 4 ∨ v = 6)) ∨ (v = 2 ∧ (u = 4 ∨ u = 6)) ∨
      (u = 3 ∧ (v = 5 ∨ v = 6 ∨ v = 7)) ∨ (v = 3 ∧ (u = 5 ∨ u = 6 ∨ u = 7))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, huv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · exact .inl ⟨hv, hu, huv.symm⟩
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hv⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hu⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hv⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hu⟩)))))))⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private instance : DecidableRel cycle4SplitGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((4 ≤ u.val ∧ 4 ≤ v.val ∧ u ≠ v) ∨ _))

private lemma isSplitPartition_cycle4SplitGraph :
    cycle4SplitGraph.IsSplitPartition ({4, 5, 6, 7} : Set (Fin 8))
      ({0, 1, 2, 3} : Set (Fin 8)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    intro x ⟨hxK, hxI⟩
    fin_cases x <;> simp at hxK hxI
  · ext x
    fin_cases x <;> simp
  · intro x hx y hy hxy
    fin_cases x <;> fin_cases y <;> simp_all [cycle4SplitGraph]
  · intro x hx y hy _ hadj
    fin_cases x <;> fin_cases y <;> simp_all [cycle4SplitGraph]

/-- Realizability of `C₄`: there exists a finite split graph whose factor graph contains an
induced `4`-cycle. -/
theorem exists_factorSimpleGraph_hasInducedCycle_four :
    ∃ (S : SimpleGraph (Fin 8)) (K I : Set (Fin 8)) (hKI : S.IsSplitPartition K I),
      (factorSimpleGraph S K I hKI).HasInducedCycle 4 := by
  let f : Fin 4 → ↥({0, 1, 2, 3} : Set (Fin 8)) := fun
    | 0 => ⟨0, by simp⟩
    | 1 => ⟨1, by simp⟩
    | 2 => ⟨2, by simp⟩
    | 3 => ⟨3, by simp⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hmap : ∀ {a b : Fin 4},
      (factorSimpleGraph cycle4SplitGraph {4, 5, 6, 7} {0, 1, 2, 3}
        isSplitPartition_cycle4SplitGraph).Adj (f a) (f b) ↔
        (SimpleGraph.cycleGraph 4).Adj a b := by
    intro a b
    rw [factorSimpleGraph_adj_iff, factorGraph_adj_iff]
    fin_cases a <;> fin_cases b
    · simp [f]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨4, ?_⟩, ⟨5, ?_⟩⟩ (by decide) <;>
        simp [f, cycle4SplitGraph]
    · refine iff_of_false (fun ⟨_, _, ⟨x, hx⟩, _⟩ ↦ ?_) (by decide)
      fin_cases x <;> simp [f, cycle4SplitGraph] at hx
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨4, ?_⟩, ⟨5, ?_⟩⟩ (by decide) <;>
        simp [f, cycle4SplitGraph]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨5, ?_⟩, ⟨4, ?_⟩⟩ (by decide) <;>
        simp [f, cycle4SplitGraph]
    · simp [f]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨5, ?_⟩, ⟨4, ?_⟩⟩ (by decide) <;>
        simp [f, cycle4SplitGraph]
    · refine iff_of_false (fun ⟨_, _, ⟨x, hx⟩, _⟩ ↦ ?_) (by decide)
      fin_cases x <;> simp [f, cycle4SplitGraph] at hx
    · refine iff_of_false (fun ⟨_, _, _, ⟨x, hx⟩⟩ ↦ ?_) (by decide)
      fin_cases x <;> simp [f, cycle4SplitGraph] at hx
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨4, ?_⟩, ⟨5, ?_⟩⟩ (by decide) <;>
        simp [f, cycle4SplitGraph]
    · simp [f]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨4, ?_⟩, ⟨5, ?_⟩⟩ (by decide) <;>
        simp [f, cycle4SplitGraph]
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨5, ?_⟩, ⟨4, ?_⟩⟩ (by decide) <;>
        simp [f, cycle4SplitGraph]
    · refine iff_of_false (fun ⟨_, _, _, ⟨x, hx⟩⟩ ↦ ?_) (by decide)
      fin_cases x <;> simp [f, cycle4SplitGraph] at hx
    · refine iff_of_true ⟨by simp [f], by simp [f], ⟨5, ?_⟩, ⟨4, ?_⟩⟩ (by decide) <;>
        simp [f, cycle4SplitGraph]
    · simp [f]
  exact ⟨cycle4SplitGraph, {4, 5, 6, 7}, {0, 1, 2, 3}, isSplitPartition_cycle4SplitGraph,
    ⟨⟨⟨f, hinj⟩, hmap⟩⟩⟩

end RealizabilityWitnesses

end Papers.arxiv_2603_14061
