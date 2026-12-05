module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feifei Li, Xiao Chen, Xiaoyu Sun, Xi Xiao,
   Shaohua Wang, Yong Ding, Sheng Wen, Qing Li, "Context-Free Grammar Inference for Complex
   Programming Languages in Black Box Settings", arXiv:2601.12385,
   https://arxiv.org/abs/2601.12385. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sublists

import Mathlib.Tactic.Linarith

/-!
# Decomposition Forest and Dynamic Search (`arXiv:2601.12385`, Section 3.1)

This module formalizes the decomposition forest data structure, its three subsequence-reduction
strategies, and the dynamic recursive search procedure from Section 3.1 (`main.tex:296-312`):

- **Decomposition strategies** (`main.tex:305-308`):
  1. Maximum subsequence deletion (`maxSubseqDeletions`, `maxSubseqStrategy`);
  2. Binary maximum subsequence deletion (`binaryMaxSubseqDeletions`, `binaryMaxSubseqStrategy`);
  3. Proper subsequence replacement (`subseqReplacements`, `subseqReplaceStrategy`);
  and their union (`crucioDecompositionStrategy`).
- **Dynamic search** (`main.tex:311`): `searchTree` and `searchForest`, proved terminating via
  strict length decrease (`length_lt`), sound (`searchTree_satisfies`), complexity-nonincreasing
  (`searchTree_length_le`), subsequence-preserving (`searchTree_sublist`), and locally minimal
  (`searchTree_locally_minimal`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_12385

section SubsequenceOperations

/-- Delete the contiguous slice `[i, j)` from `w`, returning `w.take i ++ w.drop j`. -/
@[expose] def subseqDelete {T : Type*} (w : List T) (i j : ℕ) : List T :=
  w.take i ++ w.drop j

/-- Deleting a nonempty slice starting within `w` strictly reduces the list length. -/
theorem subseqDelete_length_lt {T : Type*} {w : List T} {i j : ℕ}
    (hij : i < j) (hi : i < w.length) :
    (subseqDelete w i j).length < w.length := by
  simp only [subseqDelete, List.length_append, List.length_take, List.length_drop]
  omega

/-- Deleting slice `[i, j)` with `i ≤ j` yields a sublist of `w`. -/
theorem subseqDelete_sublist {T : Type*} {w : List T} {i j : ℕ} (hij : i ≤ j) :
    List.Sublist (subseqDelete w i j) w := by
  have h1 : w = w.take i ++ (w.drop i).take (j - i) ++ w.drop j := by
    rw [List.append_assoc]
    have hjj : w.drop j = (w.drop i).drop (j - i) := by
      rw [List.drop_drop, Nat.add_sub_of_le hij]
    rw [hjj, List.take_append_drop, List.take_append_drop]
  conv_rhs => rw [h1]
  rw [subseqDelete, List.append_assoc]
  exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)

/-- Interleave two lists alternately, used by binary maximum subsequence deletion
(`main.tex:306`). -/
@[expose] def interleave {T : Type*} : List T → List T → List T
  | [], ys => ys
  | x :: xs, ys => x :: interleave ys xs
termination_by xs ys => xs.length + ys.length

/-- Membership characterization for `interleave`. -/
theorem mem_interleave {T : Type*} {xs ys : List T} {z : T} :
    z ∈ interleave xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction hn : xs.length + ys.length using Nat.strong_induction_on generalizing xs ys with
  | _ n ih =>
    cases xs with
    | nil =>
      unfold interleave
      simp
    | cons x xs =>
      unfold interleave
      simp only [List.mem_cons]
      have hlt : ys.length + xs.length < n := by
        simp only [List.length_cons] at hn
        omega
      rw [ih (ys.length + xs.length) hlt rfl]
      tauto

/-- **Maximum subsequence deletion** (`main.tex:307`): enumerate deletions of nonempty contiguous
slices from `w`, ordered from largest slice width down to width `1`. -/
@[expose] def maxSubseqDeletions {T : Type*} (w : List T) : List (List T) :=
  ((List.range w.length).reverse).flatMap fun k ↦
    let d := k + 1
    (List.range (w.length + 1 - d)).map fun i ↦ subseqDelete w i (i + d)

/-- Every child produced by `maxSubseqDeletions` is strictly shorter than `w`. -/
theorem maxSubseqDeletions_length_lt {T : Type*} {w c : List T}
    (hc : c ∈ maxSubseqDeletions w) : c.length < w.length := by
  simp only [maxSubseqDeletions, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_map] at hc
  rcases hc with ⟨k, hk, i, hi, rfl⟩
  exact subseqDelete_length_lt (by omega) (by omega)

/-- Every child produced by `maxSubseqDeletions` is a sublist of `w`. -/
theorem maxSubseqDeletions_sublist {T : Type*} {w c : List T}
    (hc : c ∈ maxSubseqDeletions w) : List.Sublist c w := by
  simp only [maxSubseqDeletions, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_map] at hc
  rcases hc with ⟨k, _, i, _, rfl⟩
  exact subseqDelete_sublist (by omega)

/-- **Binary maximum subsequence deletion** (`main.tex:306`): split `w` into two halves and
alternately apply maximum subsequence deletion to the first or second half. -/
@[expose] def binaryMaxSubseqDeletions {T : Type*} (w : List T) : List (List T) :=
  let mid := w.length / 2
  let left := w.take mid
  let right := w.drop mid
  interleave ((maxSubseqDeletions left).map (· ++ right))
    ((maxSubseqDeletions right).map (left ++ ·))

/-- Every child produced by `binaryMaxSubseqDeletions` is strictly shorter than `w`. -/
theorem binaryMaxSubseqDeletions_length_lt {T : Type*} {w c : List T}
    (hc : c ∈ binaryMaxSubseqDeletions w) : c.length < w.length := by
  simp only [binaryMaxSubseqDeletions, mem_interleave, List.mem_map] at hc
  have hsplit : (w.take (w.length / 2)).length + (w.drop (w.length / 2)).length = w.length := by
    rw [← List.length_append, List.take_append_drop]
  rcases hc with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
  · have hlt := maxSubseqDeletions_length_lt hu
    simp only [List.length_append]
    omega
  · have hlt := maxSubseqDeletions_length_lt hv
    simp only [List.length_append]
    omega

/-- Every child produced by `binaryMaxSubseqDeletions` is a sublist of `w`. -/
theorem binaryMaxSubseqDeletions_sublist {T : Type*} {w c : List T}
    (hc : c ∈ binaryMaxSubseqDeletions w) : List.Sublist c w := by
  simp only [binaryMaxSubseqDeletions, mem_interleave, List.mem_map] at hc
  have hsplit : w = w.take (w.length / 2) ++ w.drop (w.length / 2) :=
    (List.take_append_drop _ w).symm
  conv_rhs => rw [hsplit]
  rcases hc with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
  · exact List.Sublist.append (maxSubseqDeletions_sublist hu) (List.Sublist.refl _)
  · exact List.Sublist.append (List.Sublist.refl _) (maxSubseqDeletions_sublist hv)

/-- **Subsequence replacement** (`main.tex:308`): replace a contiguous slice `[i, j)` of `w` with
a strictly shorter contiguous sub-slice `[a, b)` of itself. -/
@[expose] def subseqReplacements {T : Type*} (w : List T) : List (List T) :=
  (List.range (w.length + 1)).flatMap fun i ↦
    (List.range (w.length + 1)).flatMap fun j ↦
      if i < j then
        let u := (w.drop i).take (j - i)
        (List.range (u.length + 1)).flatMap fun a ↦
          (List.range (u.length + 1)).filterMap fun b ↦
            if a ≤ b ∧ b - a < u.length then
              some (w.take i ++ (u.drop a).take (b - a) ++ w.drop j)
            else none
      else []

/-- Every child produced by `subseqReplacements` is strictly shorter than `w`. -/
theorem subseqReplacements_length_lt {T : Type*} {w c : List T}
    (hc : c ∈ subseqReplacements w) : c.length < w.length := by
  simp only [subseqReplacements, List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨i, hi, j, hj, hrest⟩
  split_ifs at hrest with hij
  · simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hrest
    rcases hrest with ⟨a, ha, b, hb, hopt⟩
    split_ifs at hopt with hab
    · simp only [Option.some.injEq] at hopt
      subst hopt
      have hulen : ((w.drop i).take (j - i)).length = j - i := by
        simp only [List.length_take, List.length_drop]
        omega
      simp only [List.length_append, List.length_take, List.length_drop] at hab ⊢
      omega
  · simp at hrest

/-- Every child produced by `subseqReplacements` is a sublist of `w`. -/
theorem subseqReplacements_sublist {T : Type*} {w c : List T}
    (hc : c ∈ subseqReplacements w) : List.Sublist c w := by
  simp only [subseqReplacements, List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨i, hi, j, hj, hrest⟩
  split_ifs at hrest with hij
  · simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hrest
    rcases hrest with ⟨a, _, b, _, hopt⟩
    split_ifs at hopt with hab
    · simp only [Option.some.injEq] at hopt
      subst hopt
      set u := (w.drop i).take (j - i)
      have hw : w = w.take i ++ u ++ w.drop j := by
        rw [List.append_assoc]
        have hdrop : u ++ w.drop j = w.drop i := by
          change (w.drop i).take (j - i) ++ w.drop j = w.drop i
          have hjj : w.drop j = (w.drop i).drop (j - i) := by
            rw [List.drop_drop, Nat.add_sub_of_le (le_of_lt hij)]
          rw [hjj, List.take_append_drop]
        rw [hdrop, List.take_append_drop]
      have hu : List.Sublist ((u.drop a).take (b - a)) u :=
        (List.take_sublist _ _).trans (List.drop_sublist _ _)
      conv_rhs => rw [hw]
      exact List.Sublist.append
        (List.Sublist.append (List.Sublist.refl _) hu)
        (List.Sublist.refl _)
  · simp at hrest

end SubsequenceOperations

section StrategyAndSearch

/-- A decomposition strategy generating strictly shorter subsequence children for each node in a
decomposition tree (`main.tex:300,305-308`). -/
@[ext]
structure DecompositionStrategy (T : Type*) where
  /-- Dynamically expanded child nodes of a sample `w`. -/
  children : List T → List (List T)
  /-- Every child has strictly lower length (complexity) than its parent (`main.tex:300`). -/
  length_lt : ∀ w c, c ∈ children w → c.length < w.length
  /-- Every child is a subsequence (`List.Sublist`) of its parent. -/
  sublist : ∀ w c, c ∈ children w → List.Sublist c w

/-- The maximum subsequence deletion strategy (`main.tex:307`). -/
def maxSubseqStrategy (T : Type*) : DecompositionStrategy T where
  children := maxSubseqDeletions
  length_lt := fun _ _ h ↦ maxSubseqDeletions_length_lt h
  sublist := fun _ _ h ↦ maxSubseqDeletions_sublist h

/-- The binary maximum subsequence deletion strategy (`main.tex:306`). -/
def binaryMaxSubseqStrategy (T : Type*) : DecompositionStrategy T where
  children := binaryMaxSubseqDeletions
  length_lt := fun _ _ h ↦ binaryMaxSubseqDeletions_length_lt h
  sublist := fun _ _ h ↦ binaryMaxSubseqDeletions_sublist h

/-- The subsequence replacement strategy (`main.tex:308`). -/
def subseqReplaceStrategy (T : Type*) : DecompositionStrategy T where
  children := subseqReplacements
  length_lt := fun _ _ h ↦ subseqReplacements_length_lt h
  sublist := fun _ _ h ↦ subseqReplacements_sublist h

/-- Combined CRUCIO decomposition strategy uniting all three paper strategies
(`main.tex:305-308`). -/
def crucioDecompositionStrategy (T : Type*) : DecompositionStrategy T where
  children := fun w ↦
    binaryMaxSubseqDeletions w ++ maxSubseqDeletions w ++ subseqReplacements w
  length_lt := fun _ _ h ↦ by
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact binaryMaxSubseqDeletions_length_lt h
    · exact maxSubseqDeletions_length_lt h
    · exact subseqReplacements_length_lt h
  sublist := fun _ _ h ↦ by
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact binaryMaxSubseqDeletions_sublist h
    · exact maxSubseqDeletions_sublist h
    · exact subseqReplacements_sublist h

/-- Child list generated by `crucioDecompositionStrategy`. -/
theorem crucioDecompositionStrategy_children (T : Type*) (w : List T) :
    (crucioDecompositionStrategy T).children w =
      binaryMaxSubseqDeletions w ++ maxSubseqDeletions w ++ subseqReplacements w := by
  rfl

/-- Dynamic depth-first search over a single decomposition tree (`main.tex:311`): if the root
satisfies `P`, recursively descends to the first child satisfying `P`; if no child satisfies `P`,
returns the current node. Terminates unconditionally by strict length decrease. -/
def searchTree {T : Type*} (strat : DecompositionStrategy T) (P : List T → Bool)
    (w : List T) : Option (List T) :=
  if P w then
    match (strat.children w).attach.findSome? fun ⟨c, hc⟩ ↦
      have : c.length < w.length := strat.length_lt w c hc
      searchTree strat P c with
    | some u => some u
    | none => some w
  else
    none
termination_by w.length

/-- Search across a decomposition forest of input roots (`main.tex:311`). -/
def searchForest {T : Type*} (strat : DecompositionStrategy T) (P : List T → Bool)
    (roots : List (List T)) : List (List T) :=
  roots.filterMap (searchTree strat P)

/-- `searchTree` succeeds iff the root satisfies `P` (`main.tex:311`). -/
theorem searchTree_isSome_iff {T : Type*} (strat : DecompositionStrategy T) (P : List T → Bool)
    (w : List T) : (searchTree strat P w).isSome ↔ P w = true := by
  unfold searchTree
  split_ifs with hw
  · cases h : (strat.children w).attach.findSome? fun ⟨c, hc⟩ ↦ searchTree strat P c <;>
      simp [hw]
  · simp [hw]

private lemma searchTree_all_props {T : Type*} (strat : DecompositionStrategy T)
    (P : List T → Bool) :
    ∀ w u : List T, searchTree strat P w = some u →
      P u = true ∧ u.length ≤ w.length ∧ List.Sublist u w ∧
        ∀ c ∈ strat.children u, P c = false := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro u hu
    unfold searchTree at hu
    split_ifs at hu with hw
    cases hfind : (strat.children w).attach.findSome? fun ⟨c, hc⟩ ↦ searchTree strat P c with
    | none =>
      rw [hfind] at hu
      simp only [Option.some.injEq] at hu
      subst hu
      refine ⟨hw, by omega, List.Sublist.refl _, ?_⟩
      intro c hc
      have hnone : searchTree strat P c = none := by
        rw [List.findSome?_eq_none_iff] at hfind
        exact hfind ⟨c, hc⟩ (List.mem_attach _ ⟨c, hc⟩)
      cases hPc : P c with
      | false => rfl
      | true =>
        have hsome := (searchTree_isSome_iff strat P c).mpr hPc
        rw [hnone] at hsome
        simp at hsome
    | some v =>
      rw [hfind] at hu
      simp only [Option.some.injEq] at hu
      subst hu
      rw [List.findSome?_eq_some_iff] at hfind
      rcases hfind with ⟨_, ⟨c, hc⟩, _, _, hcv, _⟩
      have hlt : c.length < w.length := strat.length_lt w c hc
      rcases ih c.length (hn ▸ hlt) c rfl v hcv with ⟨hP, hlen, hsub, hmin⟩
      exact ⟨hP, by omega, hsub.trans (strat.sublist w c hc), hmin⟩

/-- **Decomposition Search Soundness (`main.tex:311`)**: Any sample returned by `searchTree`
satisfies the target predicate `P`. -/
theorem searchTree_satisfies {T : Type*} (strat : DecompositionStrategy T) (P : List T → Bool)
    (w u : List T) (hu : searchTree strat P w = some u) : P u = true :=
  (searchTree_all_props strat P w u hu).1

/-- **Decomposition Complexity Reduction (`main.tex:300-301,311`)**: Any sample returned by
`searchTree` has length at most that of the root. -/
theorem searchTree_length_le {T : Type*} (strat : DecompositionStrategy T) (P : List T → Bool)
    (w u : List T) (hu : searchTree strat P w = some u) : u.length ≤ w.length :=
  (searchTree_all_props strat P w u hu).2.1

/-- Any sample returned by `searchTree` is a subsequence (`List.Sublist`) of the root. -/
theorem searchTree_sublist {T : Type*} (strat : DecompositionStrategy T) (P : List T → Bool)
    (w u : List T) (hu : searchTree strat P w = some u) : List.Sublist u w :=
  (searchTree_all_props strat P w u hu).2.2.1

/-- **Decomposition Local Minimality (`main.tex:311`)**: No child of a node returned by
`searchTree` satisfies `P`. -/
theorem searchTree_locally_minimal {T : Type*} (strat : DecompositionStrategy T)
    (P : List T → Bool) (w u : List T) (hu : searchTree strat P w = some u) :
    ∀ c ∈ strat.children u, P c = false :=
  (searchTree_all_props strat P w u hu).2.2.2

/-- Forest-level soundness, complexity reduction, and local minimality (`main.tex:311`). -/
theorem searchForest_spec {T : Type*} (strat : DecompositionStrategy T) (P : List T → Bool)
    (roots : List (List T)) {u : List T} (hu : u ∈ searchForest strat P roots) :
    P u = true ∧ (∀ c ∈ strat.children u, P c = false) ∧
      ∃ w ∈ roots, List.Sublist u w ∧ u.length ≤ w.length := by
  simp only [searchForest, List.mem_filterMap] at hu
  rcases hu with ⟨w, hw, hwu⟩
  exact ⟨searchTree_satisfies strat P w u hwu,
    searchTree_locally_minimal strat P w u hwu,
    w, hw, searchTree_sublist strat P w u hwu, searchTree_length_le strat P w u hwu⟩

end StrategyAndSearch

end Papers.arxiv_2601_12385
