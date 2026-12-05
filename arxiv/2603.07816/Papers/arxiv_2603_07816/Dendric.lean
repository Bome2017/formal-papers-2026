module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.MorseHedlund

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Papers.arxiv_2603_07816.RauzyFlowMatrix
import Papers.arxiv_2603_07816.Tijdeman

/-!
# Extension Graphs, Dendric Words, and Dendricity of Tijdeman-Minimal Words

This module formalizes Chapter 2, Section 5 (`th:dendric` and its corollary) and Chapter 3,
Section 4 (`sect:dendric_proof`) of Mélodie Andrieu's lecture notes *Infinite Words with very Low
Factor Complexity: an introduction to Combinatorics on Words* (`arXiv:2603.07816`), proved under
standard Lean axioms.

## Source correspondence (`Valpo_Lecture.tex`)

* Ch. 3 §4, Examples & Recurrence (L1872–1929): `isDendric_constOneWord`, `word1122`,
  `word1122_def`, `word1122_apply`, `not_isAcyclic_extensionGraph_word1122_nil`,
  `not_isDendric_word1122`, `word2111`, `word2111_def`, `word2111_zero`, `word2111_succ`,
  `not_connected_extensionGraph_word2111_nil`, `not_isDendric_word2111`, `IsDendric.isRecurrent`,
  `biWord21`, `biWord21_def`, `biWord21_apply`, `not_recurrent_biWord21`,
  `isDendricBiInfinite_biWord21`.
* Ch. 3 §4, Second-Difference & Characterizations (L1931–1968):
  `ncard_edgeSet_extensionGraph_eq_sum`, `complexity_second_diff_eq_sum_extensionGraph`,
  `IsDendric.oneSidedComplexity_eq`, `isDendric_iff_complexity_and_connected`,
  `isDendric_iff_complexity_and_isAcyclic`, `IsSturmian.isDendric`.
* Ch. 3 §4, Vertex-Splitting `G'` & Flow Matrix `M'` (L2063–2107): `SplitRauzyVertex`,
  `card_splitRauzyVertex`, `splitRauzySrc`, `splitRauzyTgt`, `splitRauzyDigraph`,
  `splitFlowMatrix`, `lemma_connectedness_Gprime`, `finrank_ker_splitFlowMatrix_eq`,
  `mulVec_splitFlowMatrix_eq_zero`, `lemma_three_lemmas_adapted`.
* Ch. 2 §5 & Ch. 3 §4, `th:dendric` & Corollary (L1357–1364, L1499, L1844, L1976–2111):
  `isDendric_of_tijdeman_minimal_of_isDAry`, `isDendric_of_tijdeman_minimal`,
  `isDendric_of_tijdeman_minimal_fin`, `tijdeman_minimal_iff_isDendric_of_isDAry`,
  `tijdeman_minimal_iff_isDendric`, `tijdeman_minimal_iff_isDendric_fin`.

## Formalization Notes: None.
-/

public section

open Filter InfiniteWord Matrix Set SimpleGraph Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Examples and Exercise on Dendricity and Recurrence (L1872–1929) -/

section ExamplesAndRecurrence

/-- Any 2-vertex graph whose two distinct vertices are adjacent is a tree (`K_{1, 1}`). -/
private lemma isTree_of_card_two_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 2) {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) : G.IsTree := by
  classical
  have huniv : ∀ v : V, v = x ∨ v = y := by
    intro v
    by_contra! hv
    have hc := Finset.card_le_card (Finset.subset_univ ({x, y, v} : Finset V))
    have hc3 : ({x, y, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hv.1.symm]), Finset.card_pair hv.2.symm]
    rw [Finset.card_univ, hcard, hc3] at hc
    omega
  refine ⟨?_, IsAcyclic.of_card_le_two (by rw [ENat.card_eq_coe_fintype_card, hcard]; norm_num)⟩
  rw [connected_iff]
  refine ⟨fun u w ↦ ?_, ⟨x⟩⟩
  rcases huniv u with rfl | rfl <;> rcases huniv w with rfl | rfl
  · exact Reachable.refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact Reachable.refl _

/-- Example (Ch. 3 §4, L1872): the constant unary word `w_1 = 11111...` (`constOneWord`) is
dendric, as every factor's extension graph is `K_{1, 1}`. -/
theorem isDendric_constOneWord : IsDendric constOneWord := by
  classical
  have hall : ∀ v : List (Fin 1), v ∈ oneSidedWordFactors constOneWord := fun v ↦
    ⟨0, List.ext_getElem (by simp) fun _ _ _ ↦ Subsingleton.elim _ _⟩
  rw [isDendric_iff]
  intro u _
  have hL0 : (0 : Fin 1) ∈ langLeftExtensions (oneSidedWordFactors constOneWord) u :=
    mem_langLeftExtensions_iff.mpr (hall _)
  have hR0 : (0 : Fin 1) ∈ langRightExtensions (oneSidedWordFactors constOneWord) u :=
    mem_langRightExtensions_iff.mpr (hall _)
  have hcard : Fintype.card (ExtensionVertex (oneSidedWordFactors constOneWord) u) = 2 := by
    rw [Fintype.card_sum,
      Fintype.card_eq_one_iff.mpr ⟨⟨0, hL0⟩, fun a ↦ Subtype.ext (Subsingleton.elim a.1 0)⟩,
      Fintype.card_eq_one_iff.mpr ⟨⟨0, hR0⟩, fun b ↦ Subtype.ext (Subsingleton.elim b.1 0)⟩]
  refine isTree_of_card_two_adj hcard (x := .inl ⟨0, hL0⟩) (y := .inr ⟨0, hR0⟩) Sum.inl_ne_inr ?_
  rw [extensionGraph_def, extensionGraphOfLang_adj_inl_inr]
  exact hall _

/-- Periodic binary word `w_2 = 11221122...` encoded on `Fin 2` (`0` = letter `1`,
`1` = letter `2`). -/
def word1122 (n : ℕ) : Fin 2 := if n % 4 < 2 then 0 else 1

/-- Definitional expansion of `word1122`. -/
theorem word1122_def (n : ℕ) : word1122 n = if n % 4 < 2 then 0 else 1 := by rfl

@[simp] theorem word1122_apply (n : ℕ) : word1122 n = if n % 4 < 2 then 0 else 1 := by rfl

/-- Example (Ch. 3 §4, L1873): the extension graph of the empty word in `word1122` is not acyclic
(it is the 4-cycle `K_{2, 2}`). -/
theorem not_isAcyclic_extensionGraph_word1122_nil :
    ¬ (extensionGraph word1122 []).IsAcyclic := by
  have h2 : ∀ a b : Fin 2, [a, b] ∈ oneSidedWordFactors word1122 := by
    intro a b
    rw [mem_oneSidedWordFactors_iff]
    fin_cases a <;> fin_cases b
    · exact ⟨0, by rw [List.length_cons, List.length_singleton, infSlice_two]; decide⟩
    · exact ⟨1, by rw [List.length_cons, List.length_singleton, infSlice_two]; decide⟩
    · exact ⟨3, by rw [List.length_cons, List.length_singleton, infSlice_two]; decide⟩
    · exact ⟨2, by rw [List.length_cons, List.length_singleton, infSlice_two]; decide⟩
  have h1 : ∀ a : Fin 2, [a] ∈ oneSidedWordFactors word1122 := fun a ↦
    mem_oneSidedWordFactors_of_append_right (u := [a]) (v := [0]) (h2 a 0)
  let l0' : langLeftExtensions (oneSidedWordFactors word1122) [] :=
    ⟨0, mem_langLeftExtensions_iff.mpr (h1 0)⟩
  let l1' : langLeftExtensions (oneSidedWordFactors word1122) [] :=
    ⟨1, mem_langLeftExtensions_iff.mpr (h1 1)⟩
  let r0' : langRightExtensions (oneSidedWordFactors word1122) [] :=
    ⟨0, mem_langRightExtensions_iff.mpr (h1 0)⟩
  let r1' : langRightExtensions (oneSidedWordFactors word1122) [] :=
    ⟨1, mem_langRightExtensions_iff.mpr (h1 1)⟩
  let l0 : ExtensionVertex (oneSidedWordFactors word1122) [] := .inl l0'
  let l1 : ExtensionVertex (oneSidedWordFactors word1122) [] := .inl l1'
  let r0 : ExtensionVertex (oneSidedWordFactors word1122) [] := .inr r0'
  let r1 : ExtensionVertex (oneSidedWordFactors word1122) [] := .inr r1'
  have hadj : ∀ a b, (extensionGraph word1122 []).Adj (.inl a) (.inr b) := fun a b ↦ by
    rw [extensionGraph_def, extensionGraphOfLang_adj_inl_inr]; exact h2 a.1 b.1
  let c : (extensionGraph word1122 []).Walk l0 l0 :=
    .cons (hadj l0' r0') (.cons (hadj l1' r0').symm
      (.cons (hadj l1' r1') (.cons (hadj l0' r1').symm .nil)))
  intro hacyc
  refine hacyc c ?_
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp [c], ?_⟩
  · simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true, Sym2.eq_iff,
      l0, l0', l1', r0', r1', Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      Subtype.mk.injEq, zero_ne_one, one_ne_zero, and_false, not_false_eq_true, and_self]
  · simp only [c, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      l0, l0', l1', r0', r1', Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      Subtype.mk.injEq, zero_ne_one, one_ne_zero, not_false_eq_true, and_self]

/-- Example (Ch. 3 §4, L1873): the periodic word `w_2 = 11221122...` is not dendric. -/
theorem not_isDendric_word1122 : ¬ IsDendric word1122 := fun hd ↦
  not_isAcyclic_extensionGraph_word1122_nil
    ((isDendric_iff.mp hd [] ⟨0, by simp⟩).isAcyclic)

/-- Ultimately constant binary word `w_1 = 211111...` encoded on `Fin 2` (`0` = letter `1`,
`1` = letter `2`). -/
def word2111 (n : ℕ) : Fin 2 := if n = 0 then 1 else 0

/-- Definitional expansion of `word2111`. -/
theorem word2111_def (n : ℕ) : word2111 n = if n = 0 then 1 else 0 := by rfl

@[simp] theorem word2111_zero : word2111 0 = 1 := by rfl

@[simp] theorem word2111_succ (n : ℕ) : word2111 (n + 1) = 0 := by rfl

/-- In `word2111`, the extension graph of the empty word is disconnected because right-extension
vertex `2` (encoded as `1`) has degree `0`. -/
theorem not_connected_extensionGraph_word2111_nil :
    ¬ (extensionGraph word2111 []).Connected := by
  have hL0 : (0 : Fin 2) ∈ langLeftExtensions (oneSidedWordFactors word2111) [] :=
    mem_langLeftExtensions_iff.mpr ⟨1, by simp⟩
  have hR1 : (1 : Fin 2) ∈ langRightExtensions (oneSidedWordFactors word2111) [] :=
    mem_langRightExtensions_iff.mpr ⟨0, by simp⟩
  intro hconn
  refine not_reachable_of_neighborSet_right_eq_empty (G := extensionGraph word2111 [])
    Sum.inl_ne_inr ?_ (hconn (.inl ⟨0, hL0⟩) (.inr ⟨1, hR1⟩))
  ext x
  simp only [mem_neighborSet, mem_empty_iff_false, iff_false]
  rcases x with a | b
  · rw [extensionGraph_def, extensionGraphOfLang_adj_inr_inl]
    rintro ⟨i, hi⟩
    have hget := congrArg (·[1]?) hi
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
    simp only [getElem_infSlice, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
      word2111_succ, Option.some.injEq] at hget
    exact Fin.zero_ne_one hget
  · rw [extensionGraph_def]; exact extensionGraphOfLang_adj_inr_inr _ _ _ _

/-- Exercise (Ch. 3 §4, L1925, part 1): `word2111 = 211111...` is not dendric. -/
theorem not_isDendric_word2111 : ¬ IsDendric word2111 := fun hd ↦
  not_connected_extensionGraph_word2111_nil
    ((isDendric_iff.mp hd [] ⟨0, by simp⟩).connected)

/-- Exercise (Ch. 3 §4, L1926, part 2): every one-sided dendric infinite word is recurrent. -/
theorem IsDendric.isRecurrent {α : Type*} {w : ℕ → α} (hw : IsDendric w) :
    InfiniteWord.IsRecurrentOneSided w := by
  classical
  by_contra hnot
  obtain ⟨N, hN⟩ := exists_prefixWord_unique_occ_of_not_isRecurrent hnot
  have hex : ∃ n : ℕ, 1 ≤ n ∧
      ∃ p ∈ oneSidedWordFactors w, p.length = n ∧ leftExtensions w p = ∅ := by
    refine ⟨N + 1, by omega, prefixWord w (N + 1), ⟨0, by simp [prefixWord_def]⟩,
      length_prefixWord w (N + 1), ?_⟩
    ext a
    simp only [mem_leftExtensions_iff, mem_oneSidedWordFactors_iff, mem_empty_iff_false, iff_false]
    rintro ⟨j, hj⟩
    have hdrop := congrArg (List.drop 1) hj
    rw [infSlice_drop, List.length_cons, length_prefixWord, Nat.add_sub_cancel,
      List.drop_succ_cons, List.drop_zero] at hdrop
    have h0 := hN (N + 1) (by omega) (j + 1) hdrop
    omega
  let n : ℕ := Nat.find hex
  obtain ⟨hn1, p, hp_fac, hp_len, hp_empty⟩ := Nat.find_spec hex
  let u : List α := p.take (n - 1)
  let b : α := p[n - 1]'(by omega)
  have hu_len : u.length = n - 1 := by
    dsimp only [u]; rw [List.length_take, hp_len]; exact Nat.min_eq_left (by omega)
  have hp_eq : u ++ [b] = p := by
    refine List.ext_getElem
      (by rw [List.length_append, List.length_singleton, hu_len, hp_len]
          exact Nat.sub_add_cancel hn1)
      fun j hj _ ↦ ?_
    rw [List.getElem_append]
    split_ifs with hlt
    · dsimp only [u]; rw [List.getElem_take]
    · simp only [List.length_append, List.length_singleton, hu_len] at hj hlt
      have hjn : n - 1 = j := by omega
      simp only [List.getElem_singleton, hjn, b]
  have hu_fac : u ∈ oneSidedWordFactors w :=
    mem_oneSidedWordFactors_of_append_right (hp_eq ▸ hp_fac)
  have hL_ne : (leftExtensions w u).Nonempty := by
    rcases eq_or_lt_of_le hn1 with hn_eq | hn2
    · have hu_nil : u = [] :=
        List.eq_nil_of_length_eq_zero (by dsimp only [n] at hu_len; omega)
      exact ⟨w 0, by rw [hu_nil, mem_leftExtensions_iff]; exact ⟨0, by simp⟩⟩
    · by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact Nat.find_min hex (m := n - 1) (by dsimp only [n]; omega)
        ⟨by dsimp only [n]; omega, u, hu_fac, hu_len, hempty⟩
  obtain ⟨a, ha⟩ := hL_ne
  have hb : b ∈ langRightExtensions (oneSidedWordFactors w) u := by
    rw [mem_langRightExtensions_iff, hp_eq]; exact hp_fac
  have ha' : a ∈ langLeftExtensions (oneSidedWordFactors w) u :=
    mem_langLeftExtensions_iff.mpr (mem_leftExtensions_iff.mp ha)
  refine not_reachable_of_neighborSet_right_eq_empty (G := extensionGraph w u)
    Sum.inl_ne_inr ?_ ((isDendric_iff.mp hw u hu_fac).connected (.inl ⟨a, ha'⟩) (.inr ⟨b, hb⟩))
  ext x
  simp only [mem_neighborSet, mem_empty_iff_false, iff_false]
  rcases x with c | c
  · rw [extensionGraph_def, extensionGraphOfLang_adj_inr_inl]
    intro hmem; rw [hp_eq] at hmem
    have hc : c.1 ∈ leftExtensions w p := mem_leftExtensions_iff.mpr hmem
    rwa [hp_empty] at hc
  · rw [extensionGraph_def]; exact extensionGraphOfLang_adj_inr_inr _ _ _ _

/-- Bi-infinite binary word `w_2 = ...1112111...` encoded on `Fin 2` (`1` at `0`, `0` elsewhere). -/
def biWord21 (z : ℤ) : Fin 2 := if z = 0 then 1 else 0

/-- Definitional expansion of `biWord21`. -/
theorem biWord21_def (z : ℤ) : biWord21 z = if z = 0 then 1 else 0 := by rfl

@[simp] theorem biWord21_apply (z : ℤ) : biWord21 z = if z = 0 then 1 else 0 := by rfl

/-- Exercise (Ch. 3 §4, L1927, part 3a): `biWord21` is non-recurrent (the factor `[1]` occurs
exclusively at index `0`). -/
theorem not_recurrent_biWord21 :
    [1] ∈ InfiniteWord.biLanguage biWord21 ∧
      ¬ ∃ z : ℤ, z ≠ 0 ∧ InfiniteWord.biSlice biWord21 z 1 = [1] := by
  refine ⟨⟨0, by simp⟩, ?_⟩
  rintro ⟨z, hz, heq⟩
  rw [biSlice_one, biWord21_apply, ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)] at heq
  exact Fin.zero_ne_one (List.cons.inj heq).1

private lemma biSlice_biWord21_eq_replicate {i : ℤ} {n : ℕ}
    (h : ¬ (i ≤ 0 ∧ 0 < i + (n : ℤ))) : biSlice biWord21 i n = List.replicate n (0 : Fin 2) := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [length_biSlice] at hj
  rw [getElem_biSlice, List.getElem_replicate, biWord21_apply]
  exact ite_eq_right_iff.mpr fun h0 ↦ by omega

private lemma mem_biLanguage_biWord21_replicate (n : ℕ) :
    List.replicate n (0 : Fin 2) ∈ biLanguage biWord21 := by
  rw [mem_biLanguage_iff, List.length_replicate]
  exact ⟨1, biSlice_biWord21_eq_replicate (by omega)⟩

private lemma not_two_ones_mem_biLanguage_biWord21 {u : List (Fin 2)}
    (hu : u ∈ biLanguage biWord21) {j₁ j₂ : ℕ} (h1 : j₁ < u.length) (h2 : j₂ < u.length)
    (hu1 : u[j₁] = 1) (hu2 : u[j₂] = 1) : j₁ = j₂ := by
  obtain ⟨i, hi⟩ := hu
  have hu1' : (biSlice biWord21 i u.length)[j₁]'(by simpa using h1) = 1 := by simp [hi, hu1]
  have hu2' : (biSlice biWord21 i u.length)[j₂]'(by simpa using h2) = 1 := by simp [hi, hu2]
  rw [getElem_biSlice, biWord21_apply] at hu1' hu2'
  have hi1 : i + (j₁ : ℤ) = 0 := by by_contra h; simp [h] at hu1'
  have hi2 : i + (j₂ : ℤ) = 0 := by by_contra h; simp [h] at hu2'
  omega

private lemma isTree_path_four {V : Type*} {G : SimpleGraph V}
    {v0 v1 v2 v3 : V}
    (huniv : ∀ v : V, v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hadj01 : G.Adj v0 v1) (hadj12 : G.Adj v1 v2) (hadj23 : G.Adj v2 v3)
    (honly : ∀ x y : V, G.Adj x y →
      (x = v0 ∧ y = v1) ∨ (x = v1 ∧ y = v0) ∨
      (x = v1 ∧ y = v2) ∨ (x = v2 ∧ y = v1) ∨
      (x = v2 ∧ y = v3) ∨ (x = v3 ∧ y = v2)) : G.IsTree := by
  classical
  let f : Fin 4 ≃ V :=
    { toFun := ![v0, v1, v2, v3]
      invFun := fun v ↦ if v = v0 then 0 else if v = v1 then 1 else if v = v2 then 2 else 3
      left_inv := fun i ↦ by
        fin_cases i <;> simp [h01.symm, h02.symm, h12.symm, h03.symm, h13.symm, h23.symm]
      right_inv := fun v ↦ by
        rcases huniv v with rfl | rfl | rfl | rfl <;>
          simp [h01.symm, h02.symm, h12.symm, h03.symm, h13.symm, h23.symm] }
  let iso : pathGraph 4 ≃g G :=
    { toEquiv := f
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j
        refine ⟨fun hadj ↦ ?_, fun hadjP ↦ ?_⟩
        · rcases honly (f i) (f j) hadj with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain rfl : i = 0 := f.injective h1; obtain rfl : j = 1 := f.injective h2
            simp [pathGraph_adj]
          · obtain rfl : i = 1 := f.injective h1; obtain rfl : j = 0 := f.injective h2
            simp [pathGraph_adj]
          · obtain rfl : i = 1 := f.injective h1; obtain rfl : j = 2 := f.injective h2
            simp [pathGraph_adj]
          · obtain rfl : i = 2 := f.injective h1; obtain rfl : j = 1 := f.injective h2
            simp [pathGraph_adj]
          · obtain rfl : i = 2 := f.injective h1; obtain rfl : j = 3 := f.injective h2
            simp [pathGraph_adj]
          · obtain rfl : i = 3 := f.injective h1; obtain rfl : j = 2 := f.injective h2
            simp [pathGraph_adj]
        · fin_cases i <;> fin_cases j <;> simp only [pathGraph_adj] at hadjP <;>
            first | omega | exact hadj01 | exact hadj01.symm | exact hadj12 |
              exact hadj12.symm | exact hadj23 | exact hadj23.symm }
  exact iso.isTree_iff.mp (isTree_pathGraph_add_one 3)

/-- Exercise (Ch. 3 §4, L1927, part 3b): the non-recurrent bi-infinite word
`biWord21 = ...1112111...` is dendric. -/
theorem isDendricBiInfinite_biWord21 : IsDendricBiInfinite biWord21 := by
  classical
  rw [isDendricBiInfinite_iff]
  intro u hu
  by_cases hone : (1 : Fin 2) ∈ u
  · obtain ⟨k, hk, huk⟩ := List.mem_iff_getElem.mp hone
    obtain ⟨i, hi⟩ := hu
    have hik : i + (k : ℤ) = 0 := by
      have huk' : (biSlice biWord21 i u.length)[k]'(by simpa using hk) = 1 := by simp [hi, huk]
      rw [getElem_biSlice, biWord21_apply] at huk'
      by_contra h; simp [h] at huk'
    have h0L : (0 : Fin 2) ∈ langLeftExtensions (biLanguage biWord21) u := by
      rw [mem_langLeftExtensions_iff, mem_biLanguage_iff, List.length_cons]
      exact ⟨i - 1, by
        rw [Nat.add_comm u.length 1, biSlice_add, biSlice_one, Nat.cast_one, sub_add_cancel,
          biWord21_apply, ite_eq_right_iff.mpr (fun h ↦ by omega), hi, List.singleton_append]⟩
    have h0R : (0 : Fin 2) ∈ langRightExtensions (biLanguage biWord21) u := by
      rw [mem_langRightExtensions_iff, mem_biLanguage_iff,
        List.length_append, List.length_singleton]
      exact ⟨i, by
        rw [biSlice_add, biSlice_one, hi, biWord21_apply, ite_eq_right_iff.mpr (fun h ↦ by omega)]⟩
    have hcard : Fintype.card (ExtensionVertex (biLanguage biWord21) u) = 2 := by
      rw [Fintype.card_sum,
        Fintype.card_eq_one_iff.mpr ⟨⟨0, h0L⟩, fun ⟨a, ha⟩ ↦ Subtype.ext (by
          fin_cases a
          · rfl
          · exact absurd (not_two_ones_mem_biLanguage_biWord21 (mem_langLeftExtensions_iff.mp ha)
              (j₁ := 0) (j₂ := k + 1) (by simp) (by simp [hk]) (by simp) (by simp [huk]))
              (by omega))⟩,
        Fintype.card_eq_one_iff.mpr ⟨⟨0, h0R⟩, fun ⟨b, hb⟩ ↦ Subtype.ext (by
          fin_cases b
          · rfl
          · exact absurd (not_two_ones_mem_biLanguage_biWord21 (mem_langRightExtensions_iff.mp hb)
              (j₁ := k) (j₂ := u.length) (by simp; omega) (by simp)
              (by simp [List.getElem_append_left hk, huk]) (by simp)) (by omega))⟩]
    refine isTree_of_card_two_adj hcard (x := .inl ⟨0, h0L⟩) (y := .inr ⟨0, h0R⟩) Sum.inl_ne_inr ?_
    rw [extensionGraphOfLang_adj_inl_inr, mem_biLanguage_iff, List.length_cons,
      List.length_append, List.length_singleton]
    refine ⟨i - 1, ?_⟩
    rw [show u.length + 1 + 1 = 1 + (u.length + 1) by omega, biSlice_add, biSlice_one,
      Nat.cast_one, sub_add_cancel, biSlice_add, biSlice_one, biWord21_apply,
      ite_eq_right_iff.mpr (fun h ↦ by omega), biWord21_apply,
      ite_eq_right_iff.mpr (fun h ↦ by omega), hi, List.singleton_append]
  · have hu_rep : u = List.replicate u.length (0 : Fin 2) := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      rw [List.getElem_replicate]
      rcases Fin.exists_fin_two.mp ⟨u[j], rfl⟩ with h | h
      · exact h
      · exact (hone (h ▸ List.getElem_mem hj)).elim
    let n := u.length
    have h00 : (0 : Fin 2) :: (u ++ [0]) ∈ biLanguage biWord21 := by
      have h := mem_biLanguage_biWord21_replicate (n + 2)
      rwa [show n + 2 = 1 + (n + 1) by omega, List.replicate_add, List.replicate_one,
        List.singleton_append, List.replicate_add, List.replicate_one, ← hu_rep] at h
    have h10 : (1 : Fin 2) :: (u ++ [0]) ∈ biLanguage biWord21 := by
      rw [mem_biLanguage_iff, List.length_cons, List.length_append, List.length_singleton]
      exact ⟨0, by
        rw [show n + 1 + 1 = 1 + (n + 1) by omega, biSlice_add, biSlice_one, zero_add,
          Nat.cast_one, biWord21_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          List.singleton_append, biSlice_biWord21_eq_replicate (by omega),
          List.replicate_add, List.replicate_one, hu_rep]⟩
    have h01 : (0 : Fin 2) :: (u ++ [1]) ∈ biLanguage biWord21 := by
      rw [mem_biLanguage_iff, List.length_cons, List.length_append, List.length_singleton]
      exact ⟨-((n : ℤ) + 1), by
        rw [show n + 1 + 1 = (n + 1) + 1 by omega, biSlice_add, biSlice_one,
          show -((n : ℤ) + 1) + ((n + 1 : ℕ) : ℤ) = 0 by push_cast; ring, biWord21_apply,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), biSlice_biWord21_eq_replicate (by omega),
          show n + 1 = 1 + n by omega, List.replicate_add, List.replicate_one,
          List.singleton_append, hu_rep, List.cons_append]⟩
    have hnot11 : (1 : Fin 2) :: (u ++ [1]) ∉ biLanguage biWord21 := fun h11 ↦
      absurd (not_two_ones_mem_biLanguage_biWord21 h11 (j₁ := 0) (j₂ := n + 1)
        (by simp) (by simp [n]) (by simp)
        (by simp [n, List.getElem_append_right (le_rfl)])) (by omega)
    have hL0 : (0 : Fin 2) ∈ langLeftExtensions (biLanguage biWord21) u := by
      rw [mem_langLeftExtensions_iff, hu_rep, ← List.replicate_succ]
      exact mem_biLanguage_biWord21_replicate (n + 1)
    have hL1 : (1 : Fin 2) ∈ langLeftExtensions (biLanguage biWord21) u := by
      obtain ⟨i, hi⟩ := h10
      rw [mem_langLeftExtensions_iff, mem_biLanguage_iff, List.length_cons]
      refine ⟨i, ?_⟩
      have ht := congrArg (List.take (n + 1)) hi
      rw [biSlice_take, List.length_cons, List.length_append, List.length_singleton,
        Nat.min_eq_left (Nat.le_succ (n + 1)), List.take_succ_cons,
        List.take_append_of_le_length (by simp [n]), List.take_length] at ht
      exact ht
    have hR0 : (0 : Fin 2) ∈ langRightExtensions (biLanguage biWord21) u := by
      rw [mem_langRightExtensions_iff, hu_rep, ← List.replicate_one, ← List.replicate_add]
      exact mem_biLanguage_biWord21_replicate (n + 1)
    have hR1 : (1 : Fin 2) ∈ langRightExtensions (biLanguage biWord21) u := by
      obtain ⟨i, hi⟩ := h01
      rw [mem_langRightExtensions_iff, mem_biLanguage_iff,
        List.length_append, List.length_singleton]
      refine ⟨i + 1, ?_⟩
      simpa [biSlice_drop] using congrArg (List.drop 1) hi
    let v0 : ExtensionVertex (biLanguage biWord21) u := .inl ⟨1, hL1⟩
    let v1 : ExtensionVertex (biLanguage biWord21) u := .inr ⟨0, hR0⟩
    let v2 : ExtensionVertex (biLanguage biWord21) u := .inl ⟨0, hL0⟩
    let v3 : ExtensionVertex (biLanguage biWord21) u := .inr ⟨1, hR1⟩
    refine isTree_path_four (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) ?_
      Sum.inl_ne_inr (by simp [v0, v2]) Sum.inl_ne_inr Sum.inr_ne_inl (by simp [v1, v3])
      Sum.inl_ne_inr ((extensionGraphOfLang_adj_inl_inr _ _ _ _).mpr h10)
      ((extensionGraphOfLang_adj_inr_inl _ _ _ _).mpr h00)
      ((extensionGraphOfLang_adj_inl_inr _ _ _ _).mpr h01) ?_
    · rintro (⟨a, _⟩ | ⟨b, _⟩)
      · fin_cases a <;> simp [v0, v2]
      · fin_cases b <;> simp [v1, v3]
    · rintro (⟨a, _⟩ | ⟨b, _⟩) (⟨a', _⟩ | ⟨b', _⟩) hadj
      · exact absurd hadj (extensionGraphOfLang_adj_inl_inl _ _ _ _)
      · rw [extensionGraphOfLang_adj_inl_inr] at hadj
        fin_cases a <;> fin_cases b' <;> first | exact (hnot11 hadj).elim | simp [v0, v1, v2, v3]
      · rw [extensionGraphOfLang_adj_inr_inl] at hadj
        fin_cases b <;> fin_cases a' <;> first | exact (hnot11 hadj).elim | simp [v0, v1, v2, v3]
      · exact absurd hadj (extensionGraphOfLang_adj_inr_inr _ _ _ _)

end ExamplesAndRecurrence

/-! ### 2. Second-Difference Identity, Characterizations, and Sturmian Dendricity (L1931–1968) -/

section CharacterizationsAndSturmian

variable {α : Type*}

private lemma extensionVertex_nonempty (w : ℕ → α) {u : List α}
    (hu : u ∈ oneSidedWordFactors w) :
    Nonempty (ExtensionVertex (oneSidedWordFactors w) u) := by
  obtain ⟨b, hb⟩ := rightExtensions_nonempty w hu
  exact ⟨.inr ⟨b, mem_langRightExtensions_iff.mpr (mem_rightExtensions_iff.mp hb)⟩⟩

private lemma natCard_extensionVertex_eq [Finite α] (w : ℕ → α) (u : List α) :
    Nat.card (ExtensionVertex (oneSidedWordFactors w) u) =
      (leftExtensions w u).ncard + (rightExtensions w u).ncard := by
  cases nonempty_fintype α
  classical
  have heqL : langLeftExtensions (oneSidedWordFactors w) u = leftExtensions w u := by ext; simp
  have heqR : langRightExtensions (oneSidedWordFactors w) u = rightExtensions w u := by ext; simp
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq, heqL, heqR]

/-- For every factor `u` of `w` over a finite alphabet, the number of edges of `extensionGraph w u`
equals `∑_{a ∈ L_w(u)} |R_w(a :: u)|`. -/
theorem ncard_edgeSet_extensionGraph_eq_sum [Finite α] (w : ℕ → α) (u : List α) :
    (extensionGraph w u).edgeSet.ncard =
      ∑ a ∈ (Set.toFinite (leftExtensions w u)).toFinset, (rightExtensions w (a :: u)).ncard := by
  cases nonempty_fintype α
  classical
  let P := {p : langLeftExtensions (oneSidedWordFactors w) u ×
      langRightExtensions (oneSidedWordFactors w) u //
      p.1.1 :: (u ++ [p.2.1]) ∈ oneSidedWordFactors w}
  let toEdge : P → (extensionGraph w u).edgeSet := fun p ↦
    ⟨s(.inl p.1.1, .inr p.1.2), by
      rw [mem_edgeSet, extensionGraph_def, extensionGraphOfLang_adj_inl_inr]; exact p.2⟩
  have hbij : Function.Bijective toEdge := by
    refine ⟨fun ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hs := congrArg Subtype.val heq
      dsimp only [toEdge] at hs
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · exact (Sum.inl_ne_inr h1).elim
    · induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, extensionGraph_def] at he
        rcases x with a | b <;> rcases y with a' | b'
        · exact absurd he (extensionGraphOfLang_adj_inl_inl _ _ _ _)
        · exact ⟨⟨(a, b'), by rwa [extensionGraphOfLang_adj_inl_inr] at he⟩, rfl⟩
        · exact ⟨⟨(a', b), by rwa [extensionGraphOfLang_adj_inr_inl] at he⟩,
            Subtype.ext Sym2.eq_swap⟩
        · exact absurd he (extensionGraphOfLang_adj_inr_inr _ _ _ _)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij]
  let S : Finset (α × α) :=
    (Set.toFinite (leftExtensions w u)).toFinset.biUnion fun a ↦
      ((Set.toFinite (rightExtensions w (a :: u))).toFinset).map
        ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have heqS : Fintype.card P = S.card := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_of_bijective (f := fun p : P ↦ (⟨(p.1.1.1, p.1.2.1), ?_⟩ : S)) ⟨?_, ?_⟩
    · simp only [S, Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_map]
      exact ⟨p.1.1.1, mem_leftExtensions_iff.mpr (mem_langLeftExtensions_iff.mp p.1.1.2),
        p.1.2.1, mem_rightExtensions_iff.mpr p.2, rfl⟩
    · intro _ _ h
      have hp := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj hp).1) (Subtype.ext (Prod.mk.inj hp).2))
    · rintro ⟨⟨a, b⟩, hab⟩
      simp only [S, Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_map] at hab
      obtain ⟨a', ha', b', hb', heq⟩ := hab
      rcases Prod.mk.inj heq with ⟨ha_eq, hb_eq⟩; subst ha_eq hb_eq
      have hb_fac : a' :: (u ++ [b']) ∈ oneSidedWordFactors w := by
        simpa using mem_rightExtensions_iff.mp hb'
      exact ⟨⟨(⟨a', mem_langLeftExtensions_iff.mpr (mem_leftExtensions_iff.mp ha')⟩,
        ⟨b', mem_langRightExtensions_iff.mpr
          (mem_oneSidedWordFactors_of_append_left (u := [a']) (by simpa using hb_fac))⟩),
        hb_fac⟩, rfl⟩
  rw [heqS, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      simp only [Finset.mem_map] at hx₁ hx₂
      obtain ⟨_, -, rfl⟩ := hx₁; obtain ⟨_, -, heq⟩ := hx₂
      exact hne (Prod.mk.inj heq).1.symm

/-- Equation `\eqref{eq:second_derivative}` (L1953–1955): for every infinite word `w` over a finite
alphabet and every length `n : ℕ`, the second discrete derivative of complexity satisfies
`(p_w(n + 2) - p_w(n + 1)) - (p_w(n + 1) - p_w(n)) =
  ∑_{u ∈ L_n(w)} (|B(u)| - |V(Ext(u))| + 1)` in `ℤ`. -/
theorem complexity_second_diff_eq_sum_extensionGraph [Finite α] (w : ℕ → α) (n : ℕ) :
    ((oneSidedComplexity w (n + 2) : ℤ) - (oneSidedComplexity w (n + 1) : ℤ)) -
        ((oneSidedComplexity w (n + 1) : ℤ) - (oneSidedComplexity w n : ℤ)) =
      ∑ u ∈ (oneSidedLanguageOfLength_finite w n).toFinset,
        (((extensionGraph w u).edgeSet.ncard : ℤ) -
          (Nat.card (ExtensionVertex (oneSidedWordFactors w) u) : ℤ) + 1) := by
  classical
  have hd_cast : ∀ m : ℕ,
      (oneSidedComplexity w (m + 1) : ℤ) - (oneSidedComplexity w m : ℤ) =
        ∑ u ∈ (oneSidedLanguageOfLength_finite w m).toFinset,
          (((rightExtensions w u).ncard : ℤ) - 1) := fun m ↦ by
    rw [← Int.ofNat_sub (oneSidedComplexity_mono w (Nat.le_succ m)),
      oneSidedComplexity_sub_eq_sum_rightExtensions_sub_one, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Set.Finite.mem_toFinset] at hu
    exact Int.ofNat_sub (Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
      (rightExtensions_nonempty w (mem_oneSidedLanguageOfLength_iff_factors.mp hu).1)))
  have hbiU : (oneSidedLanguageOfLength_finite w (n + 1)).toFinset =
      (oneSidedLanguageOfLength_finite w n).toFinset.biUnion
        (fun u ↦ (Set.toFinite (leftExtensions w u)).toFinset.image (fun a ↦ a :: u)) := by
    ext v
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_image,
      mem_leftExtensions_iff]
    refine ⟨?_, fun ⟨u, hu, a, ha, h⟩ ↦ h ▸ mem_oneSidedLanguageOfLength_iff_factors.mpr
      ⟨ha, by simp [length_eq_of_mem_oneSidedLanguageOfLength hu]⟩⟩
    rintro ⟨i, rfl⟩
    refine ⟨infSlice w (i + 1) n, ⟨i + 1, rfl⟩, w i, ⟨i, ?_⟩, ?_⟩
    · rw [List.length_cons, length_infSlice, Nat.add_comm n 1, infSlice_add, infSlice_one,
        List.singleton_append]
    · rw [Nat.add_comm n 1, infSlice_add, infSlice_one, List.singleton_append]
  have hdisj : Set.PairwiseDisjoint
      ((oneSidedLanguageOfLength_finite w n).toFinset : Set (List α))
      (fun u ↦ (Set.toFinite (leftExtensions w u)).toFinset.image (fun a ↦ a :: u)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
      simp only [Finset.mem_image] at hv₁ hv₂
      obtain ⟨_, -, rfl⟩ := hv₁; obtain ⟨_, -, heq⟩ := hv₂
      exact hne (List.cons.inj heq).2.symm
  rw [hd_cast (n + 1), hbiU, Finset.sum_biUnion hdisj, hd_cast n, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).1), Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
    ← ncard_edgeSet_extensionGraph_eq_sum w u, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    natCard_extensionVertex_eq w u, Nat.cast_add]
  ring

private lemma second_diff_eq_zero_of_linear {p : ℕ → ℕ} {d : ℕ}
    (hp : ∀ n : ℕ, p n = (d - 1) * n + 1) (n : ℕ) :
    ((p (n + 2) : ℤ) - (p (n + 1) : ℤ)) - ((p (n + 1) : ℤ) - (p n : ℤ)) = 0 := by
  rw [hp (n + 2), hp (n + 1), hp n]; push_cast; ring

/-- Direct complexity consequence of dendricity (Bitea–Dolce–Dvořáková–Leroy–Perrin, proved in
`prop:charac_dendric`, L1959): every `d`-ary dendric word has complexity
`p_w(n) = (d - 1) * n + 1` for all `n : ℕ`. -/
theorem IsDendric.oneSidedComplexity_eq [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) (hd : IsDendric w) (n : ℕ) :
    oneSidedComplexity w n = (d - 1) * n + 1 := by
  have hd_pos : 1 ≤ d := by rw [← isDAry_iff.mp hw]; exact oneSidedComplexity_pos w 1
  have hstep : ∀ k : ℕ,
      (oneSidedComplexity w (k + 1) : ℤ) - (oneSidedComplexity w k : ℤ) = (d : ℤ) - 1 := by
    intro k
    induction k with
    | zero => rw [isDAry_iff.mp hw, oneSidedComplexity_zero, Nat.cast_one]
    | succ k ih =>
      have hdiff := complexity_second_diff_eq_sum_extensionGraph w k
      have hzero : ∑ u ∈ (oneSidedLanguageOfLength_finite w k).toFinset,
          (((extensionGraph w u).edgeSet.ncard : ℤ) -
            (Nat.card (ExtensionVertex (oneSidedWordFactors w) u) : ℤ) + 1) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [Set.Finite.mem_toFinset] at hu
        have hcard := (isDendric_iff.mp hd u
          (mem_oneSidedLanguageOfLength_iff_factors.mp hu).1).ncard_edgeSet_add_one
        omega
      rw [hzero] at hdiff; linarith
  induction n with
  | zero => simp
  | succ m ihm =>
    have hs := hstep m
    have hcast : (oneSidedComplexity w (m + 1) : ℤ) = ((d - 1) * (m + 1) + 1 : ℕ) := by
      rw [ihm] at hs; push_cast [hd_pos] at hs ⊢; linarith
    exact Int.ofNat.inj hcast

/-- **Proposition `prop:charac_dendric`** (Ch. 3 §4, L1936–1938): an infinite `d`-ary word `w`
over a finite alphabet is dendric if and only if its complexity is `n ↦ (d - 1) * n + 1` and the
extension graph of every factor of `w` is connected. -/
theorem isDendric_iff_complexity_and_connected [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) :
    IsDendric w ↔
      (∀ n : ℕ, oneSidedComplexity w n = (d - 1) * n + 1) ∧
        ∀ u ∈ oneSidedWordFactors w, (extensionGraph w u).Connected := by
  classical
  refine ⟨fun hd ↦ ⟨IsDendric.oneSidedComplexity_eq hw hd,
      fun u hu ↦ (isDendric_iff.mp hd u hu).connected⟩, ?_⟩
  rintro ⟨hcomp, hconn⟩
  rw [isDendric_iff]
  intro u hu
  let n := u.length
  have hu_mem : u ∈ (oneSidedLanguageOfLength_finite w n).toFinset :=
    (Set.Finite.mem_toFinset _).mpr (mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hu, rfl⟩)
  have hdiff := complexity_second_diff_eq_sum_extensionGraph w n
  rw [second_diff_eq_zero_of_linear hcomp n] at hdiff
  have hnonneg : ∀ v ∈ (oneSidedLanguageOfLength_finite w n).toFinset,
      0 ≤ ((extensionGraph w v).edgeSet.ncard : ℤ) -
        (Nat.card (ExtensionVertex (oneSidedWordFactors w) v) : ℤ) + 1 := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    have hle := (hconn v
      (mem_oneSidedLanguageOfLength_iff_factors.mp hv).1).card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at hle; omega
  have hu_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff.symm u hu_mem
  obtain ⟨_⟩ := nonempty_fintype α
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq]
  exact ⟨hconn u hu, by omega⟩

/-- **Exercise (Ch. 3 §4, L1966–1968)**: an infinite `d`-ary word `w` over a finite alphabet is
dendric if and only if its complexity is `n ↦ (d - 1) * n + 1` and the extension graph of every
factor of `w` is acyclic. -/
theorem isDendric_iff_complexity_and_isAcyclic [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) :
    IsDendric w ↔
      (∀ n : ℕ, oneSidedComplexity w n = (d - 1) * n + 1) ∧
        ∀ u ∈ oneSidedWordFactors w, (extensionGraph w u).IsAcyclic := by
  classical
  refine ⟨fun hd ↦ ⟨IsDendric.oneSidedComplexity_eq hw hd,
      fun u hu ↦ (isDendric_iff.mp hd u hu).isAcyclic⟩, ?_⟩
  rintro ⟨hcomp, hacyc⟩
  rw [isDendric_iff]
  intro u hu
  let n := u.length
  have hu_mem : u ∈ (oneSidedLanguageOfLength_finite w n).toFinset :=
    (Set.Finite.mem_toFinset _).mpr (mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hu, rfl⟩)
  have hdiff := complexity_second_diff_eq_sum_extensionGraph w n
  rw [second_diff_eq_zero_of_linear hcomp n] at hdiff
  obtain ⟨_⟩ := nonempty_fintype α
  have hnonpos : ∀ v ∈ (oneSidedLanguageOfLength_finite w n).toFinset,
      0 ≤ -(((extensionGraph w v).edgeSet.ncard : ℤ) -
        (Nat.card (ExtensionVertex (oneSidedWordFactors w) v) : ℤ) + 1) := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    have hv_fac := (mem_oneSidedLanguageOfLength_iff_factors.mp hv).1
    have : Nonempty (ExtensionVertex (oneSidedWordFactors w) v) := extensionVertex_nonempty w hv_fac
    have hle := (hacyc v hv_fac).ncard_edgeSet_add_one_le_card; omega
  have hsum_neg : ∑ v ∈ (oneSidedLanguageOfLength_finite w n).toFinset,
      -(((extensionGraph w v).edgeSet.ncard : ℤ) -
        (Nat.card (ExtensionVertex (oneSidedWordFactors w) v) : ℤ) + 1) = 0 := by
    rw [Finset.sum_neg_distrib, ← hdiff, neg_zero]
  have hu_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonpos).mp hsum_neg u hu_mem
  rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
  exact ⟨hacyc u hu, by omega⟩

/-- **Exercise (Ch. 3 §4, L1931–1932)**: every Sturmian word over a finite alphabet is dendric
(proved using `prop:basics` from Chapter 1 as indicated). -/
theorem IsSturmian.isDendric [Finite α] {w : ℕ → α} (hw : IsSturmian w) :
    IsDendric w := by
  classical
  have hd2 : IsDAry 2 w := hw.isDAry_two
  have hrec : IsRecurrentOneSided w := hw.isRecurrent
  have hcomp : ∀ n : ℕ, oneSidedComplexity w n = (2 - 1) * n + 1 := fun n ↦ by
    simpa using isSturmian_iff.mp hw n
  rw [isDendric_iff_complexity_and_connected hd2]
  refine ⟨hcomp, fun u hu ↦ ?_⟩
  have hconn_of_unique_right : ∀ v ∈ oneSidedWordFactors w, (rightExtensions w v).ncard = 1 →
      (extensionGraph w v).Connected := by
    intro v _ hcard1
    obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp hcard1
    have hb : b ∈ langRightExtensions (oneSidedWordFactors w) v :=
      mem_langRightExtensions_iff.mpr (mem_rightExtensions_iff.mp (hb_eq ▸ Set.mem_singleton b))
    have hUR : Unique (langRightExtensions (oneSidedWordFactors w) v) :=
      ⟨⟨⟨b, hb⟩⟩, fun b' ↦ Subtype.ext (by
        have hb' : b'.1 ∈ rightExtensions w v :=
          mem_rightExtensions_iff.mpr (mem_langRightExtensions_iff.mp b'.2)
        rwa [hb_eq, Set.mem_singleton_iff] at hb')⟩
    have hadj_all : ∀ a : langLeftExtensions (oneSidedWordFactors w) v,
        (extensionGraph w v).Adj (.inl a) (.inr ⟨b, hb⟩) := by
      intro a
      obtain ⟨c, hc⟩ := rightExtensions_nonempty w (mem_langLeftExtensions_iff.mp a.2)
      rw [mem_rightExtensions_iff] at hc
      have hcR : c ∈ rightExtensions w v := mem_rightExtensions_iff.mpr
        (mem_oneSidedWordFactors_of_append_left (u := [a.1]) (by simpa using hc))
      have hcb : c = b := by rwa [hb_eq, Set.mem_singleton_iff] at hcR
      subst hcb; rw [extensionGraph_def, extensionGraphOfLang_adj_inl_inr]; exact hc
    rw [connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨.inr ⟨b, hb⟩⟩⟩
    rcases x with a | b₁ <;> rcases y with a' | b₂
    · exact (hadj_all a).reachable.trans (hadj_all a').symm.reachable
    · rw [Subsingleton.elim b₂ ⟨b, hb⟩]; exact (hadj_all a).reachable
    · rw [Subsingleton.elim b₁ ⟨b, hb⟩]; exact (hadj_all a').symm.reachable
    · rw [Subsingleton.elim b₁ b₂]
  by_cases hR1 : (rightExtensions w u).ncard = 1
  · exact hconn_of_unique_right u hu hR1
  · let n := u.length
    have huL_n : u ∈ oneSidedLanguageOfLength w n :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hu, rfl⟩
    have hR_pos : 1 ≤ (rightExtensions w u).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr (rightExtensions_nonempty w hu))
    have hR_le2 : (rightExtensions w u).ncard ≤ 2 :=
      (Set.ncard_le_ncard (rightExtensions_subset_usedLetters w u) (Set.toFinite _)).trans
        ((ncard_usedLetters_eq_complexity_one w).trans (isDAry_iff.mp hd2)).le
    have hR2 : (rightExtensions w u).ncard = 2 := by omega
    obtain ⟨u₀, _, huniq⟩ := hw.existsUnique_rightSpecial n
    have hu_eq : u = u₀ := huniq u ⟨huL_n, (isRightSpecial_iff_two_le_ncard).mpr ⟨hu, by omega⟩⟩
    have hothers : ∀ v ∈ (oneSidedLanguageOfLength_finite w n).toFinset, v ≠ u →
        ((extensionGraph w v).edgeSet.ncard : ℤ) -
          (Nat.card (ExtensionVertex (oneSidedWordFactors w) v) : ℤ) + 1 = 0 := by
      intro v hv hvu
      rw [Set.Finite.mem_toFinset] at hv
      have hv_fac := (mem_oneSidedLanguageOfLength_iff_factors.mp hv).1
      have hv_Rpos : 1 ≤ (rightExtensions w v).ncard :=
        Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr (rightExtensions_nonempty w hv_fac))
      have hv_not_rs : ¬ IsRightSpecial w v := fun hrs ↦
        hvu ((huniq v ⟨hv, hrs⟩).trans hu_eq.symm)
      rw [isRightSpecial_iff_two_le_ncard] at hv_not_rs
      have hv_Rlt2 : ¬ 2 ≤ (rightExtensions w v).ncard := fun h2 ↦ hv_not_rs ⟨hv_fac, h2⟩
      have hv_R1 : (rightExtensions w v).ncard = 1 := by omega
      obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp hv_R1
      have hB_eq : (extensionGraph w v).edgeSet.ncard = (leftExtensions w v).ncard := by
        rw [ncard_edgeSet_extensionGraph_eq_sum, Set.ncard_eq_toFinset_card _ (Set.toFinite _),
          Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Set.Finite.mem_toFinset] at ha
        obtain ⟨c, hc⟩ := rightExtensions_nonempty w (mem_leftExtensions_iff.mp ha)
        have hcR : c ∈ rightExtensions w v := mem_rightExtensions_iff.mpr
          (mem_oneSidedWordFactors_of_append_left (u := [a])
            (by simpa using mem_rightExtensions_iff.mp hc))
        have hc_eq : rightExtensions w (a :: v) = {c} := by
          refine Set.Subset.antisymm (fun d hd ↦ ?_) (Set.singleton_subset_iff.mpr hc)
          have hdR : d ∈ rightExtensions w v := mem_rightExtensions_iff.mpr
            (mem_oneSidedWordFactors_of_append_left (u := [a])
              (by simpa using mem_rightExtensions_iff.mp hd))
          rw [hb_eq, Set.mem_singleton_iff] at hcR hdR; simp [hdR, hcR]
        rw [hc_eq, Set.ncard_singleton]
      rw [hB_eq, natCard_extensionVertex_eq, hv_R1]; omega
    have hu_mem : u ∈ (oneSidedLanguageOfLength_finite w n).toFinset :=
      (Set.Finite.mem_toFinset _).mpr huL_n
    have hdiff := complexity_second_diff_eq_sum_extensionGraph w n
    rw [second_diff_eq_zero_of_linear hcomp n, ← Finset.add_sum_erase _ _ hu_mem,
      Finset.sum_eq_zero (fun v hv ↦ hothers v (Finset.mem_of_mem_erase hv)
        (Finset.ne_of_mem_erase hv))] at hdiff
    have hL_pos : 1 ≤ (leftExtensions w u).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
        (leftExtensions_nonempty_of_recurrent hrec hu))
    have hL_le2 : (leftExtensions w u).ncard ≤ 2 :=
      (Set.ncard_le_ncard (leftExtensions_subset_usedLetters w u) (Set.toFinite _)).trans
        ((ncard_usedLetters_eq_complexity_one w).trans (isDAry_iff.mp hd2)).le
    have hdeg_L : ∀ a : langLeftExtensions (oneSidedWordFactors w) u,
        ∃ b : langRightExtensions (oneSidedWordFactors w) u,
          (extensionGraph w u).Adj (.inl a) (.inr b) := fun a ↦ by
      obtain ⟨b, hb⟩ := rightExtensions_nonempty w (mem_langLeftExtensions_iff.mp a.2)
      rw [mem_rightExtensions_iff] at hb
      refine ⟨⟨b, mem_langRightExtensions_iff.mpr
        (mem_oneSidedWordFactors_of_append_left (u := [a.1]) (by simpa using hb))⟩, ?_⟩
      rw [extensionGraph_def, extensionGraphOfLang_adj_inl_inr]; exact hb
    have hdeg_R : ∀ b : langRightExtensions (oneSidedWordFactors w) u,
        ∃ a : langLeftExtensions (oneSidedWordFactors w) u,
          (extensionGraph w u).Adj (.inl a) (.inr b) := fun b ↦ by
      obtain ⟨a, ha⟩ :=
        leftExtensions_nonempty_of_recurrent hrec (mem_langRightExtensions_iff.mp b.2)
      rw [mem_leftExtensions_iff] at ha
      refine ⟨⟨a, mem_langLeftExtensions_iff.mpr
        (mem_oneSidedWordFactors_of_append_right (u := a :: u) (v := [b.1])
          (by simpa using ha))⟩, ?_⟩
      rw [extensionGraph_def, extensionGraphOfLang_adj_inl_inr]; simpa using ha
    have hB_eq : (extensionGraph w u).edgeSet.ncard = (leftExtensions w u).ncard + 1 := by
      rw [natCard_extensionVertex_eq, hR2] at hdiff; omega
    have heqL : langLeftExtensions (oneSidedWordFactors w) u = leftExtensions w u := by ext; simp
    have heqR : langRightExtensions (oneSidedWordFactors w) u = rightExtensions w u := by ext; simp
    rcases eq_or_lt_of_le hL_pos with hL1 | hL2
    · obtain ⟨a₀, ha₀_eq⟩ := Set.ncard_eq_one.mp hL1.symm
      have ha₀ : a₀ ∈ langLeftExtensions (oneSidedWordFactors w) u :=
        heqL ▸ (ha₀_eq ▸ Set.mem_singleton a₀)
      have hUL : Unique (langLeftExtensions (oneSidedWordFactors w) u) :=
        ⟨⟨⟨a₀, ha₀⟩⟩, fun a' ↦ Subtype.ext (by
          have ha' : a'.1 ∈ leftExtensions w u := heqL ▸ a'.2
          rwa [ha₀_eq, Set.mem_singleton_iff] at ha')⟩
      have hadj_all : ∀ b : langRightExtensions (oneSidedWordFactors w) u,
          (extensionGraph w u).Adj (.inl ⟨a₀, ha₀⟩) (.inr b) := fun b ↦ by
        obtain ⟨a, ha⟩ := hdeg_R b; rwa [Subsingleton.elim a ⟨a₀, ha₀⟩] at ha
      rw [connected_iff]
      refine ⟨fun x y ↦ ?_, ⟨.inl ⟨a₀, ha₀⟩⟩⟩
      rcases x with a | b <;> rcases y with a' | b'
      · rw [Subsingleton.elim a a']
      · rw [Subsingleton.elim a ⟨a₀, ha₀⟩]; exact (hadj_all b').reachable
      · rw [Subsingleton.elim a' ⟨a₀, ha₀⟩]; exact (hadj_all b).symm.reachable
      · exact (hadj_all b).symm.reachable.trans (hadj_all b').reachable
    · have hL_eq2 : (leftExtensions w u).ncard = 2 := by omega
      obtain ⟨_⟩ := nonempty_fintype α
      have hL_card : Fintype.card (langLeftExtensions (oneSidedWordFactors w) u) = 2 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, heqL]; exact hL_eq2
      have hR_card : Fintype.card (langRightExtensions (oneSidedWordFactors w) u) = 2 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, heqR]; exact hR2
      have hdeg_sum : ∑ a : langLeftExtensions (oneSidedWordFactors w) u,
          (Finset.univ.filter fun b : langRightExtensions (oneSidedWordFactors w) u ↦
            (extensionGraph w u).Adj (.inl a) (.inr b)).card = 3 := by
        have h1 := ncard_edgeSet_extensionGraph_eq_sum w u
        rw [hB_eq, hL_eq2] at h1
        have hfib : ∑ a : langLeftExtensions (oneSidedWordFactors w) u,
            (Finset.univ.filter fun b : langRightExtensions (oneSidedWordFactors w) u ↦
              (extensionGraph w u).Adj (.inl a) (.inr b)).card =
            ∑ a ∈ (Set.toFinite (leftExtensions w u)).toFinset,
              (rightExtensions w (a :: u)).ncard := by
          refine Finset.sum_bij (fun a _ ↦ a.1)
            (fun a _ ↦ (Set.Finite.mem_toFinset _).mpr (heqL ▸ a.2))
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun a ha ↦ ⟨⟨a, heqL ▸ (Set.Finite.mem_toFinset _).mp ha⟩, Finset.mem_univ _, rfl⟩)
            (fun a _ ↦ ?_)
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          refine Finset.card_bij (fun b _ ↦ b.1)
            (fun b hb ↦ by
              have hadj := (Finset.mem_filter.mp hb).2
              rw [extensionGraph_def, extensionGraphOfLang_adj_inl_inr] at hadj
              exact (Set.Finite.mem_toFinset _).mpr
                (mem_rightExtensions_iff.mpr (by simpa using hadj)))
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun b hb ↦ ?_)
          have hb' : a.1 :: (u ++ [b]) ∈ oneSidedWordFactors w := by
            simpa using mem_rightExtensions_iff.mp ((Set.Finite.mem_toFinset _).mp hb)
          exact ⟨⟨b, mem_langRightExtensions_iff.mpr
            (mem_oneSidedWordFactors_of_append_left (u := [a.1]) (by simpa using hb'))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [extensionGraph_def, extensionGraphOfLang_adj_inl_inr]; exact hb'⟩, rfl⟩
        rw [hfib, ← h1]
      have hex_a2 : ∃ a₂ : langLeftExtensions (oneSidedWordFactors w) u,
          ∀ b : langRightExtensions (oneSidedWordFactors w) u,
            (extensionGraph w u).Adj (.inl a₂) (.inr b) := by
        by_contra! hno
        have hle1 : ∀ a : langLeftExtensions (oneSidedWordFactors w) u,
            (Finset.univ.filter fun b : langRightExtensions (oneSidedWordFactors w) u ↦
              (extensionGraph w u).Adj (.inl a) (.inr b)).card ≤ 1 := fun a ↦ by
          obtain ⟨b₀, hb₀⟩ := hno a
          have hsub : (Finset.univ.filter fun b : langRightExtensions (oneSidedWordFactors w) u ↦
              (extensionGraph w u).Adj (.inl a) (.inr b)) ⊆ Finset.univ.erase b₀ := fun b hb ↦
            Finset.mem_erase.mpr
              ⟨fun h ↦ hb₀ (h ▸ (Finset.mem_filter.mp hb).2), Finset.mem_univ b⟩
          exact (Finset.card_le_card hsub).trans
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, hR_card])
        have hsum_le : ∑ a : langLeftExtensions (oneSidedWordFactors w) u,
            (Finset.univ.filter fun b : langRightExtensions (oneSidedWordFactors w) u ↦
              (extensionGraph w u).Adj (.inl a) (.inr b)).card ≤ 2 :=
          (Finset.sum_le_sum fun a _ ↦ hle1 a).trans (by simp [hL_card])
        omega
      obtain ⟨a₂, ha₂⟩ := hex_a2
      have hreach_a2 : ∀ x : ExtensionVertex (oneSidedWordFactors w) u,
          (extensionGraph w u).Reachable (.inl a₂) x := by
        rintro (a | b)
        · obtain ⟨b, hb⟩ := hdeg_L a; exact (ha₂ b).reachable.trans hb.symm.reachable
        · exact (ha₂ b).reachable
      rw [connected_iff]
      exact ⟨fun x y ↦ (hreach_a2 x).symm.trans (hreach_a2 y), ⟨.inl a₂⟩⟩

end CharacterizationsAndSturmian

/-! ### 3. Vertex-Splitting Graph `G'` and Modified Flow Matrix `M'` (L1976–2107) -/

section VertexSplitting

variable {α : Type*}

/-- Vertex set `V' = (L_n(w) \ {u₀}) ⊔ {u₁, u₂}` of the split Rauzy multigraph `G'` obtained by
splitting `u₀ ∈ L_n(w)` into two copies `u₁` (`.inr false`) and `u₂` (`.inr true`) (L2064). -/
abbrev SplitRauzyVertex (w : ℕ → α) (n : ℕ) (u₀ : List α) : Type _ :=
  {v : oneSidedLanguageOfLength w n // v.1 ≠ u₀} ⊕ Bool

/-- Cardinality `|V'| = p_w(n) + 1` when `u₀ ∈ L_n(w)` (L2068). -/
theorem card_splitRauzyVertex [Finite α] (w : ℕ → α) (n : ℕ) {u₀ : List α}
    (hu₀ : u₀ ∈ oneSidedLanguageOfLength w n) :
    Nat.card (SplitRauzyVertex w n u₀) = oneSidedComplexity w n + 1 := by
  classical
  have hfin : Finite (oneSidedLanguageOfLength w n) :=
    (oneSidedLanguageOfLength_finite w n).to_subtype
  cases nonempty_fintype (oneSidedLanguageOfLength w n)
  let u₀' : oneSidedLanguageOfLength w n := ⟨u₀, hu₀⟩
  have hsplit : Fintype.card {v : oneSidedLanguageOfLength w n // v.1 ≠ u₀} + 1 =
      Fintype.card (oneSidedLanguageOfLength w n) := by
    rw [Fintype.card_congr
          (Equiv.subtypeEquivRight (q := fun v ↦ ¬ v = u₀') fun v ↦
            not_congr Subtype.ext_iff.symm),
        Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card (oneSidedLanguageOfLength w n) := Fintype.card_pos_iff.mpr ⟨u₀'⟩
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_bool, oneSidedComplexity_def,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  omega

/-- Source vertex map `e ↦ src'(e)` of `G'` (L2065): edges departing from `u₀` of the form
`u₀ ++ [b]` go from `u₁` (`.inr false`) if `b ∈ R₁` and from `u₂` (`.inr true`) otherwise. -/
noncomputable def splitRauzySrc (w : ℕ → α) (n : ℕ) (u₀ : List α) (R₁ : Set α)
    (e : oneSidedLanguageOfLength w (n + 1)) : SplitRauzyVertex w n u₀ := by
  classical
  exact if h : e.1.take n = u₀ then
    .inr (decide (e.1[n]'(by
      have := length_eq_of_mem_oneSidedLanguageOfLength e.2; omega) ∉ R₁))
  else
    .inl ⟨rauzySrc w n e, by rwa [val_rauzySrc]⟩

/-- Target vertex map `e ↦ tgt'(e)` of `G'` (L2065): edges arriving at `u₀` of the form
`a :: u₀` go to `u₁` (`.inr false`) if `a ∈ L₁` and to `u₂` (`.inr true`) otherwise. -/
noncomputable def splitRauzyTgt (w : ℕ → α) (n : ℕ) (u₀ : List α) (L₁ : Set α)
    (e : oneSidedLanguageOfLength w (n + 1)) : SplitRauzyVertex w n u₀ := by
  classical
  exact if h : e.1.drop 1 = u₀ then
    .inr (decide (e.1[0]'(by
      have := length_eq_of_mem_oneSidedLanguageOfLength e.2; omega) ∉ L₁))
  else
    .inl ⟨rauzyTgt w n e, by rwa [val_rauzyTgt]⟩

/-- The split Rauzy directed graph `G'` on `SplitRauzyVertex w n u₀` (L2063–2066). -/
noncomputable def splitRauzyDigraph (w : ℕ → α) (n : ℕ) (u₀ : List α) (L₁ R₁ : Set α) :
    Digraph (SplitRauzyVertex w n u₀) :=
  incidenceDigraph (splitRauzySrc w n u₀ R₁) (splitRauzyTgt w n u₀ L₁)

/-- The modified flow matrix `M'` of size `|V'| × |E'|` for the split Rauzy graph `G'` (L2078). -/
noncomputable def splitFlowMatrix (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ) (u₀ : List α)
    (L₁ R₁ : Set α) :
    Matrix (SplitRauzyVertex w n u₀) (oneSidedLanguageOfLength w (n + 1)) K :=
  incidenceFlowMatrix K (splitRauzySrc w n u₀ R₁) (splitRauzyTgt w n u₀ L₁)

private lemma splitRauzySrc_of_eq_u₀ (w : ℕ → α) (n : ℕ) (u₀ : List α) (R₁ : Set α)
    (e : oneSidedLanguageOfLength w (n + 1)) (h : e.1.take n = u₀) :
    ∃ b : Bool, splitRauzySrc w n u₀ R₁ e = .inr b ∧
      (b = false ↔ e.1[n]'(by
        have := length_eq_of_mem_oneSidedLanguageOfLength e.2; omega) ∈ R₁) := by
  classical
  rw [splitRauzySrc, dite_eq_left h]; exact ⟨_, rfl, by simp⟩

private lemma splitRauzySrc_of_ne_u₀ (w : ℕ → α) (n : ℕ) (u₀ : List α) (R₁ : Set α)
    (e : oneSidedLanguageOfLength w (n + 1)) (h : e.1.take n ≠ u₀) :
    splitRauzySrc w n u₀ R₁ e = .inl ⟨rauzySrc w n e, by rwa [val_rauzySrc]⟩ := by
  classical
  rw [splitRauzySrc, dite_eq_right h]

private lemma splitRauzyTgt_of_eq_u₀ (w : ℕ → α) (n : ℕ) (u₀ : List α) (L₁ : Set α)
    (e : oneSidedLanguageOfLength w (n + 1)) (h : e.1.drop 1 = u₀) :
    ∃ b : Bool, splitRauzyTgt w n u₀ L₁ e = .inr b ∧
      (b = false ↔ e.1[0]'(by
        have := length_eq_of_mem_oneSidedLanguageOfLength e.2; omega) ∈ L₁) := by
  classical
  rw [splitRauzyTgt, dite_eq_left h]; exact ⟨_, rfl, by simp⟩

private lemma splitRauzyTgt_of_ne_u₀ (w : ℕ → α) (n : ℕ) (u₀ : List α) (L₁ : Set α)
    (e : oneSidedLanguageOfLength w (n + 1)) (h : e.1.drop 1 ≠ u₀) :
    splitRauzyTgt w n u₀ L₁ e = .inl ⟨rauzyTgt w n e, by rwa [val_rauzyTgt]⟩ := by
  classical
  rw [splitRauzyTgt, dite_eq_right h]

private lemma bool_eq_of_iff_false {b₁ b₂ : Bool} {P : Prop}
    (h1 : b₁ = false ↔ P) (h2 : b₂ = false ↔ P) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all

private lemma adj_extensionGraph_of_clopen_mem_iff {w : ℕ → α} {u₀ : List α}
    {V₁ : Set (ExtensionVertex (oneSidedWordFactors w) u₀)}
    (hsep : ∀ x ∈ V₁, ∀ y ∈ V₁ᶜ, ¬ (extensionGraph w u₀).Adj x y)
    {a b : α} (hfac : a :: (u₀ ++ [b]) ∈ oneSidedWordFactors w) :
    a ∈ {x | ∃ hx, .inl ⟨x, hx⟩ ∈ V₁} ↔ b ∈ {y | ∃ hy, .inr ⟨y, hy⟩ ∈ V₁} := by
  have ha : a ∈ langLeftExtensions (oneSidedWordFactors w) u₀ := mem_langLeftExtensions_iff.mpr
    (mem_oneSidedWordFactors_of_append_right (u := a :: u₀) (v := [b]) (by simpa using hfac))
  have hb : b ∈ langRightExtensions (oneSidedWordFactors w) u₀ := mem_langRightExtensions_iff.mpr
    (mem_oneSidedWordFactors_of_append_left (u := [a]) (by simpa using hfac))
  have hadj : (extensionGraph w u₀).Adj (.inl ⟨a, ha⟩) (.inr ⟨b, hb⟩) := by
    rw [extensionGraph_def, extensionGraphOfLang_adj_inl_inr]; exact hfac
  exact ⟨fun ⟨_, hV⟩ ↦ by by_contra hbR; exact hsep _ hV _ (fun h ↦ hbR ⟨hb, h⟩) hadj,
    fun ⟨_, hV⟩ ↦ by by_contra haL; exact hsep _ hV _ (fun h ↦ haL ⟨ha, h⟩) hadj.symm⟩

private lemma splitRauzyDigraph_reflTransGen_tgt_to_src (w : ℕ → α) (n : ℕ) (u₀ : List α)
    (V₁ : Set (ExtensionVertex (oneSidedWordFactors w) u₀))
    (hsep : ∀ x ∈ V₁, ∀ y ∈ V₁ᶜ, ¬ (extensionGraph w u₀).Adj x y)
    {i j : ℕ} (hij : i < j) :
    let L₁ : Set α := {a | ∃ ha, .inl ⟨a, ha⟩ ∈ V₁}
    let R₁ : Set α := {b | ∃ hb, .inr ⟨b, hb⟩ ∈ V₁}
    Relation.ReflTransGen (splitRauzyDigraph w n u₀ L₁ R₁).Adj
      (splitRauzyTgt w n u₀ L₁ ⟨infSlice w i (n + 1), ⟨i, rfl⟩⟩)
      (splitRauzySrc w n u₀ R₁ ⟨infSlice w j (n + 1), ⟨j, rfl⟩⟩) := by
  intro L₁ R₁
  have hstep_eq : ∀ m : ℕ,
      splitRauzyTgt w n u₀ L₁ ⟨infSlice w m (n + 1), ⟨m, rfl⟩⟩ =
        splitRauzySrc w n u₀ R₁ ⟨infSlice w (m + 1) (n + 1), ⟨m + 1, rfl⟩⟩ := by
    intro m
    have hmid : (infSlice w m (n + 1)).drop 1 = (infSlice w (m + 1) (n + 1)).take n := by
      rw [infSlice_drop, infSlice_take, Nat.add_sub_cancel, Nat.min_eq_left (Nat.le_succ n)]
    by_cases hu : (infSlice w m (n + 1)).drop 1 = u₀
    · have hu' : (infSlice w (m + 1) (n + 1)).take n = u₀ := hmid.symm.trans hu
      obtain ⟨b1, hb1, hiff1⟩ :=
        splitRauzyTgt_of_eq_u₀ w n u₀ L₁ ⟨infSlice w m (n + 1), ⟨m, rfl⟩⟩ hu
      obtain ⟨b2, hb2, hiff2⟩ :=
        splitRauzySrc_of_eq_u₀ w n u₀ R₁ ⟨infSlice w (m + 1) (n + 1), ⟨m + 1, rfl⟩⟩ hu'
      rw [hb1, hb2]; congr 1
      let a : α := (infSlice w m (n + 1))[0]'(by simp)
      let b : α := (infSlice w (m + 1) (n + 1))[n]'(by simp)
      have hu₀_len : u₀.length = n := by rw [← hu]; simp
      have hfac : a :: (u₀ ++ [b]) ∈ oneSidedWordFactors w := by
        refine ⟨m, ?_⟩
        rw [List.length_cons, List.length_append, List.length_singleton, hu₀_len,
          show n + 1 + 1 = 1 + (n + 1) by omega, infSlice_add, infSlice_one,
          List.singleton_append, show a = w m by simp [a, getElem_infSlice],
          ← List.take_append_drop n (infSlice w (m + 1) (n + 1)), hu']
        congr 2
        refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
        rw [List.length_drop, length_infSlice] at hk
        have hk0 : k = 0 := by omega
        subst hk0; simp [b, List.getElem_drop]
      exact bool_eq_of_iff_false hiff1
        (hiff2.trans (adj_extensionGraph_of_clopen_mem_iff hsep hfac).symm)
    · have hu' : (infSlice w (m + 1) (n + 1)).take n ≠ u₀ := fun h ↦ hu (hmid.trans h)
      rw [splitRauzyTgt_of_ne_u₀ w n u₀ L₁ _ hu, splitRauzySrc_of_ne_u₀ w n u₀ R₁ _ hu']
      exact congrArg Sum.inl
        (Subtype.ext (Subtype.ext (by rw [val_rauzyTgt, val_rauzySrc]; exact hmid)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction k with
  | zero => rw [hstep_eq i]
  | succ k ih =>
    let eMid : oneSidedLanguageOfLength w (n + 1) :=
      ⟨infSlice w (i + k + 1) (n + 1), ⟨i + k + 1, rfl⟩⟩
    have hadj : (splitRauzyDigraph w n u₀ L₁ R₁).Adj
        (splitRauzySrc w n u₀ R₁ eMid) (splitRauzyTgt w n u₀ L₁ eMid) := by
      rw [splitRauzyDigraph, incidenceDigraph_adj]; exact ⟨eMid, rfl, rfl⟩
    have h2 := hstep_eq (i + k + 1)
    rw [show i + k + 1 + 1 = i + (k + 1) + 1 by omega] at h2
    exact ((ih (by omega)).tail hadj).trans (h2 ▸ .refl)

private lemma exists_inc_splitRauzyVertex_of_partition (w : ℕ → α) (n : ℕ) {u₀ : List α}
    (hu₀ : u₀ ∈ oneSidedLanguageOfLength w n)
    (V₁ : Set (ExtensionVertex (oneSidedWordFactors w) u₀))
    (hV₁ : V₁.Nonempty) (hV₂ : V₁ᶜ.Nonempty) :
    ∀ x : SplitRauzyVertex w n u₀,
      ∃ e : oneSidedLanguageOfLength w (n + 1),
        splitRauzySrc w n u₀ {b | ∃ hb, .inr ⟨b, hb⟩ ∈ V₁} e = x ∨
          splitRauzyTgt w n u₀ {a | ∃ ha, .inl ⟨a, ha⟩ ∈ V₁} e = x := by
  let L₁ : Set α := {a | ∃ ha, .inl ⟨a, ha⟩ ∈ V₁}
  let R₁ : Set α := {b | ∃ hb, .inr ⟨b, hb⟩ ∈ V₁}
  have hu₀_len : u₀.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu₀
  rintro (v | b0)
  · obtain ⟨i, hi⟩ := v.1.2
    let e : oneSidedLanguageOfLength w (n + 1) := ⟨infSlice w i (n + 1), ⟨i, rfl⟩⟩
    have htake : e.1.take n = v.1.1 := by
      dsimp only [e]; rw [infSlice_take, Nat.min_eq_left (Nat.le_succ n), hi]
    refine ⟨e, Or.inl ?_⟩
    rw [splitRauzySrc_of_ne_u₀ w n u₀ R₁ e (htake.symm ▸ v.2)]
    exact congrArg Sum.inl (Subtype.ext (Subtype.ext (by rw [val_rauzySrc]; exact htake)))
  · have hex_copy : ∀ (b : Bool) (z : ExtensionVertex (oneSidedWordFactors w) u₀),
        (z ∈ V₁ ↔ b = false) →
        ∃ e : oneSidedLanguageOfLength w (n + 1),
          splitRauzySrc w n u₀ R₁ e = .inr b ∨ splitRauzyTgt w n u₀ L₁ e = .inr b := by
      intro b z hz
      rcases z with ⟨a, ha⟩ | ⟨c, hc⟩
      · have ha_len : (a :: u₀).length = n + 1 := by simp [hu₀_len]
        let e : oneSidedLanguageOfLength w (n + 1) :=
          ⟨a :: u₀, mem_oneSidedLanguageOfLength_iff_factors.mpr
            ⟨mem_langLeftExtensions_iff.mp ha, ha_len⟩⟩
        obtain ⟨b', hb', hiff⟩ := splitRauzyTgt_of_eq_u₀ w n u₀ L₁ e rfl
        exact ⟨e, Or.inr (by rw [hb']; exact congrArg Sum.inr (bool_eq_of_iff_false hiff
          ⟨fun hb0 ↦ ⟨ha, hz.mpr hb0⟩, fun ⟨_, hV⟩ ↦ hz.mp hV⟩))⟩
      · have hc_len : (u₀ ++ [c]).length = n + 1 := by simp [hu₀_len]
        let e : oneSidedLanguageOfLength w (n + 1) :=
          ⟨u₀ ++ [c], mem_oneSidedLanguageOfLength_iff_factors.mpr
            ⟨mem_langRightExtensions_iff.mp hc, hc_len⟩⟩
        have htake : e.1.take n = u₀ := by dsimp only [e]; rw [← hu₀_len, List.take_left]
        obtain ⟨b', hb', hiff⟩ := splitRauzySrc_of_eq_u₀ w n u₀ R₁ e htake
        have hget : e.1[n]'(by dsimp only [e]; omega) = c := by
          change (u₀ ++ [c])[n]'(by simp [hc_len]) = c
          rw [List.getElem_append_right (by omega)]; simp [hu₀_len]
        exact ⟨e, Or.inl (by rw [hb']; exact congrArg Sum.inr (bool_eq_of_iff_false hiff
          ⟨fun hb0 ↦ hget ▸ ⟨hc, hz.mpr hb0⟩,
           fun hcR ↦ hz.mp (by rw [hget] at hcR; obtain ⟨_, hV⟩ := hcR; exact hV)⟩))⟩
    cases b0 with
    | false => obtain ⟨z, hz⟩ := hV₁; exact hex_copy false z ⟨fun _ ↦ rfl, fun _ ↦ hz⟩
    | true => obtain ⟨z, hz⟩ := hV₂; exact hex_copy true z ⟨fun h ↦ (hz h).elim, fun h ↦ by cases h⟩

/-- **Lemma `lemma:connectedness_Gprime`** (Ch. 3 §4, L2070–2076): for any factor `u₀ ∈ L_n(w)`
and any nonempty disconnected partition `V₁ ⊔ V₁ᶜ` of `Ext(u₀)`, the split Rauzy digraph `G'` is
semi-connected. -/
theorem lemma_connectedness_Gprime (w : ℕ → α) (n : ℕ) {u₀ : List α}
    (hu₀ : u₀ ∈ oneSidedLanguageOfLength w n)
    (V₁ : Set (ExtensionVertex (oneSidedWordFactors w) u₀))
    (hV₁ : V₁.Nonempty) (hV₂ : V₁ᶜ.Nonempty)
    (hsep : ∀ x ∈ V₁, ∀ y ∈ V₁ᶜ, ¬ (extensionGraph w u₀).Adj x y) :
    IsSemiConnected (splitRauzyDigraph w n u₀
      {a | ∃ ha, .inl ⟨a, ha⟩ ∈ V₁} {b | ∃ hb, .inr ⟨b, hb⟩ ∈ V₁}) := by
  let L₁ : Set α := {a | ∃ ha, .inl ⟨a, ha⟩ ∈ V₁}
  let R₁ : Set α := {b | ∃ hb, .inr ⟨b, hb⟩ ∈ V₁}
  let G' := splitRauzyDigraph w n u₀ L₁ R₁
  let eOf : ℕ → oneSidedLanguageOfLength w (n + 1) := fun k ↦ ⟨infSlice w k (n + 1), ⟨k, rfl⟩⟩
  have hadj_e : ∀ k, G'.Adj (splitRauzySrc w n u₀ R₁ (eOf k)) (splitRauzyTgt w n u₀ L₁ (eOf k)) :=
    fun k ↦ by rw [show G' = splitRauzyDigraph w n u₀ L₁ R₁ from rfl, splitRauzyDigraph,
      incidenceDigraph_adj]; exact ⟨eOf k, rfl, rfl⟩
  have hlt_reach : ∀ {i j : ℕ} {a b : SplitRauzyVertex w n u₀}, i < j →
      (splitRauzySrc w n u₀ R₁ (eOf i) = a ∨ splitRauzyTgt w n u₀ L₁ (eOf i) = a) →
      (splitRauzySrc w n u₀ R₁ (eOf j) = b ∨ splitRauzyTgt w n u₀ L₁ (eOf j) = b) →
      Relation.ReflTransGen G'.Adj a b := by
    intro i j a b hij ha hb
    have hmid := splitRauzyDigraph_reflTransGen_tgt_to_src w n u₀ V₁ hsep hij
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (Relation.ReflTransGen.single (hadj_e i)).trans hmid
    · exact ((Relation.ReflTransGen.single (hadj_e i)).trans hmid).tail (hadj_e j)
    · exact hmid
    · exact hmid.tail (hadj_e j)
  have hinc := exists_inc_splitRauzyVertex_of_partition w n hu₀ V₁ hV₁ hV₂
  rw [isSemiConnected_iff]; intro x y
  obtain ⟨ex, hx⟩ := hinc x; obtain ⟨ey, hy⟩ := hinc y
  obtain ⟨i, hi⟩ := ex.2; obtain ⟨j, hj⟩ := ey.2
  have hxi : splitRauzySrc w n u₀ R₁ (eOf i) = x ∨ splitRauzyTgt w n u₀ L₁ (eOf i) = x := by
    have : eOf i = ex := Subtype.ext hi; rwa [this]
  have hyj : splitRauzySrc w n u₀ R₁ (eOf j) = y ∨ splitRauzyTgt w n u₀ L₁ (eOf j) = y := by
    have : eOf j = ey := Subtype.ext hj; rwa [this]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Or.inl (hlt_reach hij hxi hyj)
  · rcases hxi with rfl | rfl <;> rcases hyj with rfl | rfl
    · exact Or.inl .refl
    · exact Or.inl (Relation.ReflTransGen.single (hadj_e i))
    · exact Or.inr (Relation.ReflTransGen.single (hadj_e i))
    · exact Or.inl .refl
  · exact Or.inr (hlt_reach hji hyj hxi)

/-- **Lemma `lemma:three_lemmas_adapted`, part 1** (Ch. 3 §4, L2083): when `G'` is semi-connected,
`u₀ ∈ L_n(w)`, and `p_w(n + 1) - p_w(n) = d - 1` (`d ≥ 1`), the rational kernel of `M'` has
dimension `dim ker_ℚ(M') = |E'| - |V'| + 1 = d - 1`. -/
theorem finrank_ker_splitFlowMatrix_eq [Finite α] (w : ℕ → α) (n : ℕ)
    [Fintype (oneSidedLanguageOfLength w (n + 1))]
    {u₀ : List α} (hu₀ : u₀ ∈ oneSidedLanguageOfLength w n) (L₁ R₁ : Set α)
    (hconn : IsSemiConnected (splitRauzyDigraph w n u₀ L₁ R₁))
    {d : ℕ} (hjump : oneSidedComplexity w (n + 1) - oneSidedComplexity w n = d - 1) :
    Module.finrank ℚ
        (LinearMap.ker (splitFlowMatrix ℚ w n u₀ L₁ R₁).mulVecLin) = d - 1 := by
  have hfinN : Finite (oneSidedLanguageOfLength w n) :=
    (oneSidedLanguageOfLength_finite w n).to_subtype
  cases nonempty_fintype (oneSidedLanguageOfLength w n)
  have hfinV : Finite (SplitRauzyVertex w n u₀) := inferInstance
  cases nonempty_fintype (SplitRauzyVertex w n u₀)
  have hneV : Nonempty (SplitRauzyVertex w n u₀) := ⟨.inr false⟩
  have hadd := finrank_ker_incidenceFlowMatrix_add_card ℚ
    (splitRauzySrc w n u₀ R₁) (splitRauzyTgt w n u₀ L₁) hconn
  have hmono : oneSidedComplexity w n ≤ oneSidedComplexity w (n + 1) :=
    oneSidedComplexity_mono w (Nat.le_succ n)
  simp only [Fintype.card_eq_nat_card, card_splitRauzyVertex w n hu₀, Nat.card_coe_set_eq] at hadd
  simp only [oneSidedComplexity_def] at hadd hjump hmono
  have hfin_congr :
      Module.finrank ℚ
          (LinearMap.ker (incidenceFlowMatrix ℚ
            (splitRauzySrc w n u₀ R₁) (splitRauzyTgt w n u₀ L₁)).mulVecLin) =
        Module.finrank ℚ (LinearMap.ker (splitFlowMatrix ℚ w n u₀ L₁ R₁).mulVecLin) := by
    dsimp only [splitFlowMatrix]; congr!
  rw [hfin_congr] at hadd; omega

private lemma getElem_last_of_drop_one_eq {n : ℕ} {l₁ l₂ : List α}
    (hl₁ : l₁.length = n + 1) (hl₂ : l₂.length = n + 2) (h : l₂.drop 1 = l₁) :
    l₁[n]'(by omega) = l₂[n + 1]'(by omega) := by
  have := congrArg (·[n]?) h
  rw [List.getElem?_eq_getElem (by simp [hl₂]), List.getElem?_eq_getElem (by omega)] at this
  simpa using (Option.some.inj this).symm

private lemma getElem_zero_of_take_eq {n : ℕ} {l₁ l₂ : List α}
    (hl₁ : l₁.length = n + 1) (hl₂ : l₂.length = n + 2) (h : l₂.take (n + 1) = l₁) :
    l₁[0]'(by omega) = l₂[0]'(by omega) := by
  have := congrArg (·[0]?) h
  rw [List.getElem?_eq_getElem (by simp [hl₂]), List.getElem?_eq_getElem (by omega)] at this
  simpa using (Option.some.inj this).symm

/-- **Lemma `lemma:three_lemmas_adapted`, part 2** (Ch. 3 §4, L2084–2107): for any disconnected
clopen partition `V₁ ⊔ V₁ᶜ` of `Ext(u₀)`, every subsequential limit `f_fac` of empirical
length-`(n + 1)` factor frequencies lies in `ker_ℝ(M')`. -/
theorem mulVec_splitFlowMatrix_eq_zero [Finite α] (w : ℕ → α) (n : ℕ)
    [Fintype (oneSidedLanguageOfLength w (n + 1))]
    {u₀ : List α} (hu₀ : u₀ ∈ oneSidedLanguageOfLength w n)
    (V₁ : Set (ExtensionVertex (oneSidedWordFactors w) u₀))
    (hsep : ∀ x ∈ V₁, ∀ y ∈ V₁ᶜ, ¬ (extensionGraph w u₀).Adj x y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f_fac : oneSidedLanguageOfLength w (n + 1) → ℝ}
    (hfac : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f_fac v))) :
    (splitFlowMatrix ℝ w n u₀
        {a | ∃ ha, .inl ⟨a, ha⟩ ∈ V₁} {b | ∃ hb, .inr ⟨b, hb⟩ ∈ V₁}).mulVec f_fac = 0 := by
  classical
  let L₁ : Set α := {a | ∃ ha, .inl ⟨a, ha⟩ ∈ V₁}
  let R₁ : Set α := {b | ∃ hb, .inr ⟨b, hb⟩ ∈ V₁}
  have hu₀_len : u₀.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu₀
  have hfin2 : Finite (oneSidedLanguageOfLength w (n + 2)) :=
    (oneSidedLanguageOfLength_finite w (n + 2)).to_subtype
  cases nonempty_fintype (oneSidedLanguageOfLength w (n + 2))
  let x2 : ℕ → oneSidedLanguageOfLength w (n + 2) → ℝ :=
    fun l z ↦ (factorCountInPrefix w z.1 (φ l) : ℝ) / (φ l : ℝ)
  have hmem2 : ∀ l : ℕ,
      x2 l ∈ Set.univ.pi (fun _ : oneSidedLanguageOfLength w (n + 2) ↦ Set.Icc (0 : ℝ) 1) :=
    fun l z _ ↦ ⟨by positivity, div_le_one_of_le₀
      (by exact_mod_cast factorCountInPrefix_le w z.1 (φ l)) (Nat.cast_nonneg _)⟩
  obtain ⟨g, -, ψ, hψ, hg_lim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hmem2
  have hg : ∀ z : oneSidedLanguageOfLength w (n + 2),
      Tendsto (fun l ↦ (factorCountInPrefix w z.1 ((φ ∘ ψ) l) : ℝ) / ((φ ∘ ψ) l : ℝ))
        atTop (𝓝 (g z)) := fun z ↦ (tendsto_pi_nhds.mp hg_lim) z
  have hfac' : ∀ v : oneSidedLanguageOfLength w (n + 1),
      Tendsto (fun l ↦ (factorCountInPrefix w v.1 ((φ ∘ ψ) l) : ℝ) / ((φ ∘ ψ) l : ℝ))
        atTop (𝓝 (f_fac v)) := fun v ↦ (hfac v).comp hψ.tendsto_atTop
  have hf_right : ∀ v : oneSidedLanguageOfLength w (n + 1),
      f_fac v = ∑ z ∈ Finset.univ.filter
        (fun z : oneSidedLanguageOfLength w (n + 2) ↦ z.1.take (n + 1) = v.1), g z := fun v ↦
    tendsto_nhds_unique (hfac' v) (tendsto_factorFreq_right w (n + 1) (hφ.comp hψ) hg v)
  have hf_left : ∀ v : oneSidedLanguageOfLength w (n + 1),
      f_fac v = ∑ z ∈ Finset.univ.filter
        (fun z : oneSidedLanguageOfLength w (n + 2) ↦ z.1.drop 1 = v.1), g z := fun v ↦
    tendsto_nhds_unique (hfac' v) (tendsto_factorFreq_left w (n + 1) (hφ.comp hψ) hg v)
  ext r
  simp only [Matrix.mulVec, dotProduct, splitFlowMatrix, incidenceFlowMatrix_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Pi.zero_apply, ← Finset.sum_filter]
  rcases r with ⟨u, hu_ne⟩ | b0
  · have hsrc_eq : (Finset.univ.filter fun v : oneSidedLanguageOfLength w (n + 1) ↦
        splitRauzySrc w n u₀ R₁ v = .inl ⟨u, hu_ne⟩) =
        Finset.univ.filter fun v : oneSidedLanguageOfLength w (n + 1) ↦ v.1.take n = u.1 := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hv : v.1.take n = u₀
      · obtain ⟨b', hb', _⟩ := splitRauzySrc_of_eq_u₀ w n u₀ R₁ v hv
        rw [hb']; simp [hv, hu_ne.symm]
      · rw [splitRauzySrc_of_ne_u₀ w n u₀ R₁ v hv, Sum.inl.injEq, Subtype.mk.injEq,
          Subtype.ext_iff, val_rauzySrc]
    have htgt_eq : (Finset.univ.filter fun v : oneSidedLanguageOfLength w (n + 1) ↦
        splitRauzyTgt w n u₀ L₁ v = .inl ⟨u, hu_ne⟩) =
        Finset.univ.filter fun v : oneSidedLanguageOfLength w (n + 1) ↦ v.1.drop 1 = u.1 := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hv : v.1.drop 1 = u₀
      · obtain ⟨b', hb', _⟩ := splitRauzyTgt_of_eq_u₀ w n u₀ L₁ v hv
        rw [hb']; simp [hv, hu_ne.symm]
      · rw [splitRauzyTgt_of_ne_u₀ w n u₀ L₁ v hv, Sum.inl.injEq, Subtype.mk.injEq,
          Subtype.ext_iff, val_rauzyTgt]
    rw [hsrc_eq, htgt_eq]
    exact sub_eq_zero.mpr (sum_right_eq_sum_left_of_tendsto_factorFreq w n hφ hfac u)
  · have hdisj : ∀ (P : oneSidedLanguageOfLength w (n + 1) → Prop) [DecidablePred P]
        (f : List α → List α),
        (Finset.univ.filter P : Set (oneSidedLanguageOfLength w (n + 1))).PairwiseDisjoint
          (fun v ↦ Finset.univ.filter fun z : oneSidedLanguageOfLength w (n + 2) ↦ f z.1 = v.1) :=
      fun _ _ f _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        exact hne (Subtype.ext (hz₁.symm.trans hz₂))
    have hsum_src :
        (∑ v ∈ Finset.univ.filter (fun v : oneSidedLanguageOfLength w (n + 1) ↦
            splitRauzySrc w n u₀ R₁ v = .inr b0), f_fac v) =
          ∑ z ∈ Finset.univ.filter (fun z : oneSidedLanguageOfLength w (n + 2) ↦
            (z.1.drop 1).take n = u₀ ∧
              (b0 = false ↔ z.1[n + 1]'(by
                have := length_eq_of_mem_oneSidedLanguageOfLength z.2; omega) ∈ R₁)), g z := by
      simp_rw [hf_left]
      rw [← Finset.sum_biUnion (hdisj _ (List.drop 1))]
      refine Finset.sum_congr (Finset.ext fun z ↦ ?_) fun _ _ ↦ rfl
      have hz_len : z.1.length = n + 2 := length_eq_of_mem_oneSidedLanguageOfLength z.2
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨hdrop_take, hb⟩ ↦ ?_⟩
      · rintro ⟨v, hv_src, hdrop⟩
        have hv_len : v.1.length = n + 1 := length_eq_of_mem_oneSidedLanguageOfLength v.2
        by_cases hv : v.1.take n = u₀
        · obtain ⟨b', hb', hiff⟩ := splitRauzySrc_of_eq_u₀ w n u₀ R₁ v hv
          rw [hb', Sum.inr.injEq] at hv_src; subst hv_src
          exact ⟨by rw [hdrop, hv], (getElem_last_of_drop_one_eq hv_len hz_len hdrop) ▸ hiff⟩
        · rw [splitRauzySrc_of_ne_u₀ w n u₀ R₁ v hv] at hv_src
          exact (Sum.inl_ne_inr hv_src).elim
      · let v : oneSidedLanguageOfLength w (n + 1) := rauzyTgt w (n + 1) z
        have hv_len : v.1.length = n + 1 := length_eq_of_mem_oneSidedLanguageOfLength v.2
        have hv_eq : v.1 = z.1.drop 1 := val_rauzyTgt w (n + 1) z
        obtain ⟨b', hb', hiff⟩ := splitRauzySrc_of_eq_u₀ w n u₀ R₁ v (by rw [hv_eq, hdrop_take])
        exact ⟨v, (by
          rw [hb', Sum.inr.injEq]
          exact bool_eq_of_iff_false hiff
            ((getElem_last_of_drop_one_eq hv_len hz_len hv_eq.symm) ▸ hb)), hv_eq.symm⟩
    have hsum_tgt :
        (∑ v ∈ Finset.univ.filter (fun v : oneSidedLanguageOfLength w (n + 1) ↦
            splitRauzyTgt w n u₀ L₁ v = .inr b0), f_fac v) =
          ∑ z ∈ Finset.univ.filter (fun z : oneSidedLanguageOfLength w (n + 2) ↦
            (z.1.drop 1).take n = u₀ ∧
              (b0 = false ↔ z.1[0]'(by
                have := length_eq_of_mem_oneSidedLanguageOfLength z.2; omega) ∈ L₁)), g z := by
      simp_rw [hf_right]
      rw [← Finset.sum_biUnion (hdisj _ (List.take (n + 1)))]
      refine Finset.sum_congr (Finset.ext fun z ↦ ?_) fun _ _ ↦ rfl
      have hz_len : z.1.length = n + 2 := length_eq_of_mem_oneSidedLanguageOfLength z.2
      have hmid_eq : (z.1.take (n + 1)).drop 1 = (z.1.drop 1).take n := by
        rw [List.drop_take, Nat.add_sub_cancel]
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨hdrop_take, hb⟩ ↦ ?_⟩
      · rintro ⟨v, hv_tgt, htake⟩
        have hv_len : v.1.length = n + 1 := length_eq_of_mem_oneSidedLanguageOfLength v.2
        have hv_drop : v.1.drop 1 = (z.1.drop 1).take n := by rw [← htake, hmid_eq]
        by_cases hv : v.1.drop 1 = u₀
        · obtain ⟨b', hb', hiff⟩ := splitRauzyTgt_of_eq_u₀ w n u₀ L₁ v hv
          rw [hb', Sum.inr.injEq] at hv_tgt; subst hv_tgt
          exact ⟨hv_drop.symm.trans hv, (getElem_zero_of_take_eq hv_len hz_len htake) ▸ hiff⟩
        · rw [splitRauzyTgt_of_ne_u₀ w n u₀ L₁ v hv] at hv_tgt
          exact (Sum.inl_ne_inr hv_tgt).elim
      · let v : oneSidedLanguageOfLength w (n + 1) := rauzySrc w (n + 1) z
        have hv_len : v.1.length = n + 1 := length_eq_of_mem_oneSidedLanguageOfLength v.2
        have hv_eq : v.1 = z.1.take (n + 1) := val_rauzySrc w (n + 1) z
        obtain ⟨b', hb', hiff⟩ :=
          splitRauzyTgt_of_eq_u₀ w n u₀ L₁ v (by rw [hv_eq, hmid_eq, hdrop_take])
        exact ⟨v, (by
          rw [hb', Sum.inr.injEq]
          exact bool_eq_of_iff_false hiff
            ((getElem_zero_of_take_eq hv_len hz_len hv_eq.symm) ▸ hb)), hv_eq.symm⟩
    dsimp only [L₁, R₁] at hsum_src hsum_tgt
    rw [hsum_src, hsum_tgt, sub_eq_zero]
    refine Finset.sum_congr (Finset.ext fun z ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
    intro hmid
    have hz_len : z.1.length = n + 2 := length_eq_of_mem_oneSidedLanguageOfLength z.2
    have hmid_len : ((z.1.drop 1).take n).length = n := by rw [hmid, hu₀_len]
    let a : α := z.1[0]'(by omega)
    let b : α := z.1[n + 1]'(by omega)
    have hz_decomp : z.1 = a :: (u₀ ++ [b]) := by
      refine List.ext_getElem (by simp [hu₀_len, hz_len]) fun j hj _ ↦ ?_
      cases j with
      | zero => simp [a]
      | succ k =>
        by_cases hk : k < n
        · have hk_mid := congrArg (·[k]?) hmid
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hk_mid
          have hval : z.1[k + 1]'(by omega) = u₀[k]'(by omega) := by
            simpa [Nat.add_comm 1 k] using Option.some.inj hk_mid
          simp [List.getElem_append_left (hu₀_len ▸ hk), hval]
        · have hkn : k = n := by simp [hz_len] at hj; omega
          subst hkn; simp [b, ← hu₀_len]
    exact iff_congr Iff.rfl (adj_extensionGraph_of_clopen_mem_iff hsep
      (hz_decomp ▸ (mem_oneSidedLanguageOfLength_iff_factors.mp z.2).1)).symm

/-- **Lemma `lemma:three_lemmas_adapted`** (Ch. 3 §4, L2080–2087): under the partition of `Ext(u₀)`
into disconnected nonempty parts `V₁` and `V₁ᶜ`, `M'` satisfies `dim ker_ℚ(M') = d - 1` and
`M' · f_fac = 0`. -/
theorem lemma_three_lemmas_adapted [Finite α] (w : ℕ → α) (n : ℕ)
    [Fintype (oneSidedLanguageOfLength w (n + 1))]
    {u₀ : List α} (hu₀ : u₀ ∈ oneSidedLanguageOfLength w n)
    (V₁ : Set (ExtensionVertex (oneSidedWordFactors w) u₀))
    (hV₁ : V₁.Nonempty) (hV₂ : V₁ᶜ.Nonempty)
    (hsep : ∀ x ∈ V₁, ∀ y ∈ V₁ᶜ, ¬ (extensionGraph w u₀).Adj x y)
    {d : ℕ} (hjump : oneSidedComplexity w (n + 1) - oneSidedComplexity w n = d - 1)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f_fac : oneSidedLanguageOfLength w (n + 1) → ℝ}
    (hfac : ∀ v, Tendsto (fun l ↦ (factorCountInPrefix w v.1 (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f_fac v))) :
    Module.finrank ℚ
        (LinearMap.ker (splitFlowMatrix ℚ w n u₀
          {a | ∃ ha, .inl ⟨a, ha⟩ ∈ V₁} {b | ∃ hb, .inr ⟨b, hb⟩ ∈ V₁}).mulVecLin) = d - 1 ∧
      (splitFlowMatrix ℝ w n u₀
        {a | ∃ ha, .inl ⟨a, ha⟩ ∈ V₁} {b | ∃ hb, .inr ⟨b, hb⟩ ∈ V₁}).mulVec f_fac = 0 :=
  ⟨finrank_ker_splitFlowMatrix_eq w n hu₀ _ _
    (lemma_connectedness_Gprime w n hu₀ V₁ hV₁ hV₂ hsep) hjump,
    mulVec_splitFlowMatrix_eq_zero w n hu₀ V₁ hsep hφ hfac⟩

end VertexSplitting

/-! ### 4. Dendricity of Tijdeman-Minimal Words (`th:dendric`, L1357–1364) -/

section TijdemanMinimalDendric

variable {α : Type*}

/-- **Theorem `th:dendric` / `th:dendric_chap3` (general `[Finite α]` form)** (Andrieu–Cassaigne,
Ch. 2 §5 L1357 and Ch. 3 §4 L1499, L1844, L1976–2111): every `d`-ary infinite word `w` over a
finite alphabet with rationally independent used-letter frequencies and complexity
`p_w(n) = (d - 1) * n + 1` for all `n ≥ 1` is dendric. -/
theorem isDendric_of_tijdeman_minimal_of_isDAry [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) (hfreq : HasLetterFreqs w)
    (hind : AreRationallyIndependent (fun a : usedLetters w ↦ letterFreq w a.1))
    (hcomp : ∀ n : ℕ, 1 ≤ n → oneSidedComplexity w n = (d - 1) * n + 1) :
    IsDendric w := by
  cases nonempty_fintype α; classical
  have hd_pos : 1 ≤ d := by rw [← isDAry_iff.mp hw]; exact oneSidedComplexity_pos w 1
  have hcomp_all : ∀ n : ℕ, oneSidedComplexity w n = (d - 1) * n + 1 := fun n ↦ by
    cases n with | zero => simp | succ m => exact hcomp (m + 1) (Nat.succ_pos m)
  rw [isDendric_iff_complexity_and_connected hw]
  refine ⟨hcomp_all, fun u₀ hu₀_fac ↦ ?_⟩
  by_contra hnotconn
  let n : ℕ := u₀.length
  obtain ⟨x₀⟩ := extensionVertex_nonempty w hu₀_fac
  let V₁ : Set (ExtensionVertex (oneSidedWordFactors w) u₀) :=
    {x | (extensionGraph w u₀).Reachable x₀ x}
  have hV₂ : V₁ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have hall : ∀ z, z ∈ V₁ := fun z ↦ hemp.symm ▸ Set.mem_univ z
    apply hnotconn; rw [connected_iff]
    exact ⟨fun x y ↦ (hall x).symm.trans (hall y), ⟨x₀⟩⟩
  obtain ⟨φ, hφ, hlet, f_fac, hfac⟩ := exists_subseq_factorFreq_of_mem_subseqFreqLimitSet w n
    (by rw [subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs hfreq, Set.mem_singleton_iff])
  have hfin0 : Finite (oneSidedLanguageOfLength w n) :=
    (oneSidedLanguageOfLength_finite w n).to_subtype
  have hfin1 : Finite (oneSidedLanguageOfLength w (n + 1)) :=
    (oneSidedLanguageOfLength_finite w (n + 1)).to_subtype
  cases nonempty_fintype (oneSidedLanguageOfLength w (n + 1))
  have hjump : oneSidedComplexity w (n + 1) - oneSidedComplexity w n = d - 1 := by
    rw [hcomp_all (n + 1), hcomp_all n]
    have : (d - 1) * (n + 1) = (d - 1) * n + (d - 1) := by ring
    omega
  obtain ⟨hker_dim, hker_R⟩ := lemma_three_lemmas_adapted w n
    (mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hu₀_fac, rfl⟩)
    V₁ ⟨x₀, Reachable.rfl⟩ hV₂ (fun _ hx _ hy hadj ↦ hy (hx.trans hadj.reachable)) hjump hφ hfac
  let L₁ : Set α := {a | ∃ ha, .inl ⟨a, ha⟩ ∈ V₁}
  let R₁ : Set α := {b | ∃ hb, .inr ⟨b, hb⟩ ∈ V₁}
  have hker_Q : ((splitFlowMatrix ℚ w n u₀ L₁ R₁).map (algebraMap ℚ ℝ)).mulVec f_fac = 0 := by
    dsimp only [splitFlowMatrix]; rw [incidenceFlowMatrix_map (algebraMap ℚ ℝ) _ _]; exact hker_R
  have hdim_le : freqIrratDim (letterFreq w) ≤ d - 1 :=
    hker_dim ▸ freqIrratDim_le_finrank_ker_of_mulVec_eq_zero w n _ hφ hfac hlet hker_Q
  have hdim_eq : freqIrratDim (letterFreq w) = d :=
    freqIrratDim_letterFreq_eq_of_isDAry_rationallyIndependent hw hind
  omega

/-- **Theorem `th:dendric` / `th:dendric_chap3` (`[Fintype α]` form)** (Ch. 2 §5, Ch. 3 §4). -/
theorem isDendric_of_tijdeman_minimal [Fintype α] {w : ℕ → α}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w))
    (hcomp : ∀ n : ℕ, 1 ≤ n → oneSidedComplexity w n = (Fintype.card α - 1) * n + 1) :
    IsDendric w :=
  isDendric_of_tijdeman_minimal_of_isDAry (isDAry_of_rationallyIndependent_letterFreq hfreq hind)
    hfreq (areRationallyIndependent_iff.mpr
      ((areRationallyIndependent_iff.mp hind).comp Subtype.val Subtype.val_injective)) hcomp

/-- **Theorem `th:dendric` / `th:dendric_chap3` (`Fin d` form)** (Ch. 2 §5 L1357, Ch. 3 §4). -/
theorem isDendric_of_tijdeman_minimal_fin {d : ℕ} {w : ℕ → Fin d}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w))
    (hcomp : ∀ n : ℕ, 1 ≤ n → oneSidedComplexity w n = (d - 1) * n + 1) :
    IsDendric w :=
  isDendric_of_tijdeman_minimal hfreq hind (by simpa only [Fintype.card_fin] using hcomp)

/-- **Corollary (Ch. 2 §5, L1362–1364, general `[Finite α]` form)**. -/
theorem tijdeman_minimal_iff_isDendric_of_isDAry [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) (hfreq : HasLetterFreqs w)
    (hind : AreRationallyIndependent (fun a : usedLetters w ↦ letterFreq w a.1)) :
    (∀ n : ℕ, 1 ≤ n → oneSidedComplexity w n = (d - 1) * n + 1) ↔ IsDendric w :=
  ⟨isDendric_of_tijdeman_minimal_of_isDAry hw hfreq hind,
    fun hd n _ ↦ IsDendric.oneSidedComplexity_eq hw hd n⟩

/-- **Corollary (Ch. 2 §5, L1362–1364, `[Fintype α]` form)**. -/
theorem tijdeman_minimal_iff_isDendric [Fintype α] {w : ℕ → α}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w)) :
    (∀ n : ℕ, 1 ≤ n → oneSidedComplexity w n = (Fintype.card α - 1) * n + 1) ↔ IsDendric w :=
  tijdeman_minimal_iff_isDendric_of_isDAry (isDAry_of_rationallyIndependent_letterFreq hfreq hind)
    hfreq (areRationallyIndependent_iff.mpr
      ((areRationallyIndependent_iff.mp hind).comp Subtype.val Subtype.val_injective))

/-- **Corollary (Ch. 2 §5, L1362–1364, `Fin d` form)**. -/
theorem tijdeman_minimal_iff_isDendric_fin {d : ℕ} {w : ℕ → Fin d}
    (hfreq : HasLetterFreqs w) (hind : AreRationallyIndependent (letterFreq w)) :
    (∀ n : ℕ, 1 ≤ n → oneSidedComplexity w n = (d - 1) * n + 1) ↔ IsDendric w := by
  simpa only [Fintype.card_fin] using tijdeman_minimal_iff_isDendric hfreq hind

end TijdemanMinimalDendric

end Papers.arxiv_2603_07816
