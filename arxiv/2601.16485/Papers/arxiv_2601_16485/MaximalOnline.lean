module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Resource
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2601_16485.MaximalGroups
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Online Computation of Maximal Palindromes in a Trie (Section 3)

This module formalizes the state-transition specification, online realization, time/space bounds,
and `min(log h, σ)` counterexample for Section 3 of `arXiv:2601.16485`:

- **Specification & Realization** (`dynamicMaxPalTrieSpec`, `MaxPalState`, `maxPalStep`,
  `MaxPalRep`, `maxPalImpl`): faithful online maintenance of all maximal palindromes in a dynamic
  trie supporting leaf insertions and leaf deletions via `Cslib.DataStructure.StateTransitionImpl`.
- **Linear Space Bound** (`MaxPalRep.totalGroups_le`): total stored AP groups `≤ 2 * N - L`.
- **Repaired Corollary 1** (`col_dynamicMPal_repaired`, `col:dynamicMPal`, `main.tex:747-751`):
  worst-case `≤ 24 * Nat.log 2 (T.height + 1) + 28` (`O(log h)`) group operations per update.
- **Repaired Theorem 1** (`thm_MPalOnline_repaired`, `thm:MPalOnline`, `main.tex:741-743`,
  matching the paper's Conclusion at `main.tex:1338`): `O(N log h)` total time and `O(N)` space
  over an unordered alphabet.
- **Refutation of the `O(min(log h, σ))` worst-case explicit update bound**
  (`cor1_min_log_sigma_counterexample`): over `Bool` (`σ = 2`), inserting a single leaf beneath
  `binPal (2 * k + 1)` extends `≥ k` maximal palindromes and produces `≥ k + 1` AP groups.
- **Non-vacuity witness** (`section3_online_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.Algorithms.Lean.KMP Cslib.DataStructure

section OnlineAlgorithm

variable {α : Type*}

/-- Operations on the dynamic maximal-palindrome trie data structure (Section 3). -/
inductive DynamicTrieOp (α : Type*)
  /-- Insert a fresh leaf `u ++ [c]` under existing node `u`. -/
  | insertLeaf (u : List α) (c : α)
  /-- Delete an existing leaf `v`. -/
  | deleteLeaf (v : List α)
  /-- Query the set of all maximal palindrome occurrences in the current trie. -/
  | queryMaxPals

/-- Result type for each `DynamicTrieOp`. -/
abbrev DynamicTrieOp.Result (α : Type*) : DynamicTrieOp α → Type _
  | .insertLeaf _ _ => PUnit
  | .deleteLeaf _ => PUnit
  | .queryMaxPals => Finset (List α × List α)

/-- Validity predicate for `DynamicTrieOp` on a `Trie α`. -/
@[expose] def dynamicTrieValid (T : Trie α) : DynamicTrieOp α → Prop
  | .insertLeaf u c => u ∈ T.nodes ∧ u ++ [c] ∉ T.nodes
  | .deleteLeaf v => T.IsLeaf v
  | .queryMaxPals => True

/-- Functional transition of the abstract dynamic maximal-palindrome trie specification. -/
@[expose] def dynamicMaxPalStepFn [DecidableEq α] (T : Trie α) :
    (o : DynamicTrieOp α) → Trie α × o.Result α
  | .insertLeaf u c =>
    if hu : u ∈ T.nodes then (T.insertLeaf u c hu, PUnit.unit) else (T, PUnit.unit)
  | .deleteLeaf v =>
    if hv : T.IsLeaf v then (T.deleteLeaf v hv, PUnit.unit) else (T, PUnit.unit)
  | .queryMaxPals => (T, T.maximalPalindromes)

/-- Abstract `Cslib.DataStructure.StateTransitionSpec` for online maintenance of maximal
palindromes in a dynamic trie supporting leaf insertions and leaf deletions. -/
abbrev dynamicMaxPalTrieSpec (α : Type*) [DecidableEq α] : StateTransitionSpec :=
  StateTransitionSpec.ofFn (dynamicMaxPalStepFn (α := α)) (dynamicTrieValid (α := α))

/-- Concrete state of Section 3's online maximal-palindrome algorithm: stores the trie together
with the AP-group list `groups v` of maximal palindromes ending at each node `v`. -/
structure MaxPalState (α : Type*) where
  /-- Current dynamic trie. -/
  trie : Trie α
  /-- Canonical AP groups of non-empty maximal palindromes ending at each node `v`. -/
  groups : List α → List APGroup

/-- Initial concrete state for the root-only trie (`N = 0`). -/
@[expose] def MaxPalState.init : MaxPalState α where
  trie := Trie.rootOnly
  groups := fun _ ↦ []

/-- Reconstruct all maximal palindrome occurrences from `MaxPalState`:
non-empty occurrences decoded from `st.groups v` (`(v.take (v.length - l), v)`) plus length-0
maximal palindromes at internal non-root nodes `v` whose parent edge label has no matching
child. -/
@[expose] def MaxPalState.decodeMaxPals [DecidableEq α] (st : MaxPalState α) :
    Finset (List α × List α) :=
  let nonEmpty : Finset (List α × List α) :=
    st.trie.nodes.biUnion fun v ↦
      (((st.groups v).map APGroup.toList).flatten).toFinset.image fun l ↦
        (v.take (v.length - l), v)
  let zeroLen : Finset (List α × List α) :=
    (st.trie.internals.filter fun v ↦
      if h : v ≠ [] then decide (v ++ [v.getLast h] ∉ st.trie.nodes) else false).image
      fun v ↦ (v, v)
  nonEmpty ∪ zeroLen

/-- Total space (number of stored AP groups across all nodes of `st.trie`). -/
@[expose] def MaxPalState.totalGroups (st : MaxPalState α) : ℕ :=
  st.trie.nodes.sum fun v ↦ (st.groups v).length

/-- Concrete online step function for Section 3's algorithm, returning the updated state, answer,
and exact number of AP-group operations performed (with `0` for queries, or `O(log h)` for leaf
insertions/deletions). -/
@[expose] def maxPalStep [DecidableEq α] (st : MaxPalState α) :
    (o : DynamicTrieOp α) → StepResult (MaxPalState α) (ULift ℕ) (o.Result α)
  | .insertLeaf u c =>
    if hu : u ∈ st.trie.nodes then
      let (newU, newLeaf, cost) := insertGroupsStep u c (st.groups u)
      let T' := st.trie.insertLeaf u c hu
      let g' : List α → List APGroup := fun v ↦
        if v = u ++ [c] then newLeaf else if v = u then newU else st.groups v
      ⟨⟨T', g'⟩, PUnit.unit, ULift.up cost⟩
    else
      ⟨st, PUnit.unit, ULift.up 0⟩
  | .deleteLeaf v =>
    if hv : st.trie.IsLeaf v then
      let u := v.dropLast
      let (newU, cost) := deleteGroupsStep (st.groups u) (st.groups v)
      let T' := st.trie.deleteLeaf v hv
      let g' : List α → List APGroup := fun w ↦
        if w = v then [] else if w = u then newU else st.groups w
      ⟨⟨T', g'⟩, PUnit.unit, ULift.up cost⟩
    else
      ⟨st, PUnit.unit, ULift.up 0⟩
  | .queryMaxPals =>
    ⟨st, st.decodeMaxPals, ULift.up 0⟩

/-- Representation invariant coupling abstract `T : Trie α` with concrete `st : MaxPalState α`:
at every node `v ∈ T.nodes`, `st.groups v` equals the canonical AP-group list
`groupByDiff (T.maxPalEndsAt v)`. -/
@[expose] def MaxPalRep [DecidableEq α] (T : Trie α) (st : MaxPalState α) : Prop :=
  st.trie = T ∧ ∀ v ∈ T.nodes, st.groups v = groupByDiff (T.maxPalEndsAt v)

/-- The initial state represents `Trie.rootOnly`. -/
theorem maxPalRep_init [DecidableEq α] : MaxPalRep (Trie.rootOnly (α := α)) MaxPalState.init := by
  refine ⟨rfl, fun v hv ↦ ?_⟩
  simp only [Trie.rootOnly_nodes, Finset.mem_singleton] at hv
  subst hv
  simp [MaxPalState.init]

/-- **Exact Linear Space Bound (`O(N)` space)**:
under `MaxPalRep T st`, the total number of stored AP groups across all nodes of `T` is at most
`T.maximalPalindromes.card = 2 * N - L ≤ 2 * N`. -/
theorem MaxPalRep.totalGroups_le [DecidableEq α] {T : Trie α} {st : MaxPalState α}
    (hr : MaxPalRep T st) :
    st.totalGroups ≤ 2 * T.numEdges - T.numLeaves := by
  rw [← T.card_maximalPalindromes, MaxPalState.totalGroups, hr.1]
  have hnode : ∀ v ∈ T.nodes, (st.groups v).length ≤ (T.maxPalEndsAt v).length := by
    intro v hv
    rw [hr.2 v hv]
    have hflat := groupByDiff_flatten (T.maxPalEndsAt v)
    conv_rhs => rw [← hflat]
    have haux : ∀ gs : List APGroup, (∀ g ∈ gs, 1 ≤ g.count) →
        gs.length ≤ (gs.map APGroup.toList).flatten.length := by
      intro gs hpos
      induction gs with
      | nil => simp
      | cons g rest ih =>
        simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append,
          APGroup.length_toList]
        have h1 := hpos g List.mem_cons_self
        have h2 := ih (fun g' hg' ↦ hpos g' (List.mem_cons_of_mem _ hg'))
        omega
    exact haux _ (fun g hg ↦ groupRunsAux_count_pos hg)
  have hsum_le : T.nodes.sum (fun v ↦ (st.groups v).length) ≤
      T.nodes.sum (fun v ↦ ((T.maxPalEndsAt v).toFinset).card) := by
    apply Finset.sum_le_sum
    intro v hv
    rw [List.toFinset_card_of_nodup ((T.pairwise_lt_maxPalEndsAt v).imp ne_of_lt)]
    exact hnode v hv
  let nonEmpty : Finset (List α × List α) :=
    T.nodes.biUnion fun v ↦
      ((T.maxPalEndsAt v).toFinset).image fun l ↦ (v.take (v.length - l), v)
  have hcard_ne : nonEmpty.card = T.nodes.sum (fun v ↦ ((T.maxPalEndsAt v).toFinset).card) := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v _
      apply Finset.card_image_of_injOn
      intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_coe, List.mem_toFinset, Trie.mem_maxPalEndsAt_iff] at hl₁ hl₂
      have h1 := congrArg (fun p : List α × List α ↦ p.1.length) heq
      simp only [List.length_take_of_le (show v.length - l₁ ≤ v.length by omega),
        List.length_take_of_le (show v.length - l₂ ≤ v.length by omega)] at h1
      have hle₁ := hl₁.1.2.1; have hle₂ := hl₂.1.2.1
      omega
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (congrArg Prod.snd heq).symm
  have hsub : nonEmpty ⊆ T.maximalPalindromes := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨v, hv, hpv⟩ := hp
    rw [Finset.mem_image] at hpv
    obtain ⟨l, hl, rfl⟩ := hpv
    rw [List.mem_toFinset] at hl
    rw [Trie.mem_maximalPalindromes_iff]
    exact ((T.isMaxPalOcc_take_iff_mem_maxPalEndsAt hv).mpr hl).2.2
  exact hsum_le.trans (hcard_ne ▸ Finset.card_le_card hsub)

/-- Exactness of `decodeMaxPals` under `MaxPalRep`. -/
theorem MaxPalRep.decodeMaxPals_eq [DecidableEq α] {T : Trie α} {st : MaxPalState α}
    (hr : MaxPalRep T st) :
    st.decodeMaxPals = T.maximalPalindromes := by
  ext ⟨u, v⟩
  simp only [MaxPalState.decodeMaxPals, hr.1, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_filter, Trie.mem_maximalPalindromes_iff]
  constructor
  · rintro (⟨w, hw, l, hl, heq⟩ | ⟨w, ⟨hw_int, hw_no⟩, heq⟩)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [hr.2 w hw, groupByDiff_flatten, List.mem_toFinset] at hl
      exact ((T.isMaxPalOcc_take_iff_mem_maxPalEndsAt hw).mpr hl).2.2
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [Trie.mem_internals_iff] at hw_int
      rw [dite_eq_left hw_int.2.1] at hw_no
      simp only [decide_eq_true_eq] at hw_no
      refine ⟨hw_int.1, hw_int.1, List.prefix_refl w, by simp [List.Palindrome.nil],
        Or.inr (Or.inr ⟨hw_int.2.1, hw_int.2.2, fun c hc hpal ↦ ?_⟩)⟩
      have hdrop : (w ++ [c]).drop (w.length - 1) = [w.getLast hw_int.2.1, c] := by
        have hw_eq : w = w.dropLast ++ [w.getLast hw_int.2.1] :=
          (List.dropLast_append_getLast hw_int.2.1).symm
        have hlen : w.length - 1 = w.dropLast.length := by simp [List.length_dropLast]
        rw [hlen]
        conv_lhs => arg 2; arg 1; rw [hw_eq]
        rw [List.append_assoc, List.drop_left]
        rfl
      rw [hdrop] at hpal
      have hrev := hpal.reverse_eq
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      have hceq : c = w.getLast hw_int.2.1 := (List.cons.inj hrev).1
      exact hw_no (hceq ▸ hc)
  · intro hocc
    by_cases huv : u = v
    · subst huv
      right
      refine ⟨u, ⟨?_, ?_⟩, rfl⟩
      · rw [Trie.mem_internals_iff]
        rcases hocc.2.2.2.2 with ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨hne, hch, _⟩
        · exact absurd rfl hne
        · exact absurd rfl hne
        · exact ⟨hocc.1, hne, hch⟩
      · rcases hocc.2.2.2.2 with ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _, hnoext⟩
        · exact absurd rfl hne
        · exact absurd rfl hne
        · rw [dite_eq_left hne, decide_eq_true_eq]
          intro hmem
          apply hnoext (u.getLast hne) hmem
          have hdrop : (u ++ [u.getLast hne]).drop (u.length - 1) =
              [u.getLast hne, u.getLast hne] := by
            have hu_eq : u = u.dropLast ++ [u.getLast hne] :=
              (List.dropLast_append_getLast hne).symm
            have hlen : u.length - 1 = u.dropLast.length := by simp [List.length_dropLast]
            rw [hlen]
            conv_lhs => arg 2; arg 1; rw [hu_eq]
            rw [List.append_assoc, List.drop_left]
            rfl
          rw [hdrop]
          exact List.Palindrome.cons_concat _ List.Palindrome.nil
    · left
      have hle : u.length ≤ v.length := hocc.2.2.1.length_le
      have hlt : u.length < v.length := Nat.lt_of_le_of_ne hle (fun heq ↦ by
        have ht := List.prefix_iff_eq_take.mp hocc.2.2.1
        rw [heq, List.take_length] at ht; exact huv ht)
      set l := v.length - u.length
      have hu_eq : v.take (v.length - l) = u := by
        rw [show v.length - l = u.length by omega]
        exact (List.prefix_iff_eq_take.mp hocc.2.2.1).symm
      refine ⟨v, hocc.2.1, l, ?_, Prod.ext hu_eq rfl⟩
      rw [hr.2 v hocc.2.1, groupByDiff_flatten, List.mem_toFinset]
      exact (T.isMaxPalOcc_take_iff_mem_maxPalEndsAt hocc.2.1).mp
        ⟨by omega, by omega, by rwa [hu_eq]⟩

/-- Helper: every group in `groupByDiff S` satisfies `g.diff ≤ g.start`. -/
private theorem diff_le_start_of_mem_groupByDiff {S : List ℕ}
    {grp : APGroup} (hgrp : grp ∈ groupByDiff S) : grp.diff ≤ grp.start := by
  have hpm : ∀ xs : List (ℕ × ℕ), (∀ p ∈ xs, p.2 ≤ p.1) →
      ∀ gr ∈ groupRunsAux xs, gr.diff ≤ gr.start := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons hd rest ih =>
      rcases hd with ⟨s0, d0⟩
      rw [groupRunsAux_cons]
      cases hr : groupRunsAux rest with
      | nil =>
        intro gr hgr; rw [List.mem_singleton] at hgr; subst hgr
        exact hxs (s0, d0) List.mem_cons_self
      | cons g0 gs0 =>
        dsimp only; split_ifs
        · intro gr hgr
          rcases List.mem_cons.mp hgr with rfl | ht
          · exact hxs (s0, d0) List.mem_cons_self
          · exact ih (fun p hp ↦ hxs p (List.mem_cons_of_mem _ hp)) gr
              (by rw [hr]; exact List.mem_cons_of_mem _ ht)
        · intro gr hgr
          rcases List.mem_cons.mp hgr with rfl | ht
          · exact hxs (s0, d0) List.mem_cons_self
          · exact ih (fun p hp ↦ hxs p (List.mem_cons_of_mem _ hp)) gr
              (by rw [hr]; exact ht)
  apply hpm _ _ grp hgrp
  intro ⟨a0, b0⟩ hab
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hab
  have hjS : j < S.length := by
    simp only [List.length_zip, length_progDiffs, min_self] at hj; exact hj
  rw [List.getElem_zip] at hjeq
  have ha0 : a0 = S[j]'hjS := (congrArg Prod.fst hjeq).symm
  have hb0 : b0 = (progDiffs S)[j]'(by rw [length_progDiffs]; exact hjS) :=
    (congrArg Prod.snd hjeq).symm
  rw [ha0, hb0, getElem_progDiffs S j hjS]
  split_ifs with h0
  · subst h0; omega
  · omega

/-- **Full Semantic Realization** of `dynamicMaxPalTrieSpec` by Section 3's online AP-group
algorithm (`Cslib.DataStructure.StateTransitionImpl`). -/
@[expose] def maxPalImpl [DecidableEq α] :
    StateTransitionImpl (dynamicMaxPalTrieSpec α) (Execution.ofStep (maxPalStep (α := α))) :=
  StateTransitionImpl.ofStep (D := dynamicMaxPalTrieSpec α) MaxPalRep maxPalStep fun {T st} o
    hr hv ↦ by
    obtain ⟨rfl, hgrp⟩ := hr
    cases o with
    | queryMaxPals =>
      exact ⟨MaxPalRep.decodeMaxPals_eq ⟨rfl, hgrp⟩, rfl, hgrp⟩
    | insertLeaf u c =>
      obtain ⟨hu, hfresh⟩ := hv
      simp only [maxPalStep, dynamicMaxPalTrieSpec, dynamicMaxPalStepFn, hu, ↓reduceDIte]
      refine ⟨trivial, rfl, ?_⟩
      intro v hv'
      simp only [Trie.insertLeaf_nodes, Finset.mem_insert] at hv'
      have hvalid_u : ∀ g ∈ st.groups u,
          1 ≤ g.count ∧ 0 < g.diff ∧ ∀ l ∈ g.toList, IsMaxPalEnd u u.length l := by
        intro g hg
        rw [hgrp u hu] at hg
        exact groupByDiff_maxPalEndsAt_valid st.trie u hg
      have hsp := splitGroups_exact (a := c) hvalid_u
      have hsp_pos := splitGroups_count_pos u c (st.groups u) (fun g hg ↦ (hvalid_u g hg).1)
      by_cases hv_leaf : v = u ++ [c]
      · subst hv_leaf
        simp only [↓reduceIte, insertGroupsStep_snd_fst]
        have hpref_pos : ∀ g ∈ (if u.getLast? = some c then [⟨1, 1, 2⟩] else [⟨1, 1, 1⟩] :
            List APGroup), 1 ≤ g.count := by
          split_ifs <;> simp
        rw [normalizeGroups_eq_groupByDiff _ (fun g hg ↦ by
          rcases List.mem_append.mp hg with h1 | h2
          · exact hpref_pos g h1
          · exact hsp_pos.1 g h2)]
        congr 1
        have hleaf_is : (st.trie.insertLeaf u c hu).IsLeaf (u ++ [c]) := by
          refine ⟨Finset.mem_insert_self _ _, by simp, fun d hd ↦ ?_⟩
          simp only [Trie.insertLeaf_nodes, Finset.mem_insert] at hd
          rcases hd with heq | hdT
          · have := congrArg List.length heq; simp at this
          · exact hfresh (st.trie.prefix_closed (List.prefix_append (u ++ [c]) [d]) hdT)
        rw [Trie.maxPalEndsAt_of_isLeaf hleaf_is]
        have hflat_eq : (((if u.getLast? = some c then [⟨1, 1, 2⟩] else [⟨1, 1, 1⟩] :
            List APGroup) ++ (splitGroups u c (st.groups u)).1).map APGroup.toList).flatten =
            (if u.getLast? = some c then [1, 2] else [1]) ++
            (((st.trie.maxPalEndsAt u).filter
              (fun l ↦ decide (precChar u u.length l = some c))).map (· + 2)) := by
          rw [List.map_append, List.flatten_append, hsp.1, hgrp u hu, groupByDiff_flatten]
          congr 1
          split_ifs <;> rfl
        rw [hflat_eq]
        apply list_eq_of_pairwise_lt_mem_iff
        · rw [List.pairwise_append]
          refine ⟨by split_ifs <;> decide, ?_, ?_⟩
          · rw [List.pairwise_map]
            exact (List.Pairwise.filter _ (st.trie.pairwise_lt_maxPalEndsAt u)).imp
              (fun {x y} hxy ↦ by omega)
          · intro x hx y hy
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
            have hl1 : 1 ≤ l :=
              (Trie.mem_maxPalEndsAt_iff.mp (List.mem_filter.mp hl).1).1.1
            split_ifs at hx <;> simp at hx <;> omega
        · exact pairwise_lt_maxPalEndLengths _ _
        · intro m
          rw [mem_maxPalEndLengths_append_iff hfresh, List.mem_append, List.mem_map]
          simp only [List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro (hm12 | ⟨l, ⟨hl, hpc⟩, rfl⟩)
            · split_ifs at hm12 with hlast
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm12
                rcases hm12 with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl ⟨rfl, hlast⟩)
              · simp only [List.mem_singleton] at hm12
                exact Or.inl hm12
            · have hl1 : 1 ≤ l := (Trie.mem_maxPalEndsAt_iff.mp hl).1.1
              right; right
              refine ⟨by omega, ?_, ?_⟩
              · simpa using hl
              · simpa using hpc
          · rintro (rfl | ⟨rfl, hlast⟩ | ⟨hm3, hl, hpc⟩)
            · left; split_ifs <;> simp
            · left; simp [hlast]
            · right; exact ⟨m - 2, ⟨hl, hpc⟩, by omega⟩
      · simp only [hv_leaf, ↓reduceIte]
        by_cases hv_u : v = u
        · subst hv_u
          simp only [↓reduceIte, insertGroupsStep_fst]
          rw [normalizeGroups_eq_groupByDiff _ hsp_pos.2, hsp.2, hgrp v hu, groupByDiff_flatten,
            Trie.maxPalEndsAt_insertLeaf_parent]
        · simp only [hv_u, ↓reduceIte]
          have hvT : v ∈ st.trie.nodes := hv'.resolve_left hv_leaf
          rw [hgrp v hvT, Trie.maxPalEndsAt_insertLeaf_other st.trie hu hv_u]
    | deleteLeaf v =>
      have hv' : st.trie.IsLeaf v := hv
      simp only [maxPalStep, dynamicMaxPalTrieSpec, dynamicMaxPalStepFn, hv', ↓reduceDIte]
      refine ⟨trivial, rfl, ?_⟩
      set u := v.dropLast
      set a := v.getLast hv'.2.1
      have hv_eq : v = u ++ [a] := (List.dropLast_append_getLast hv'.2.1).symm
      have hu_mem : u ∈ (st.trie.deleteLeaf v hv').nodes := by
        rw [Trie.deleteLeaf_nodes, Finset.mem_erase]
        refine ⟨?_, st.trie.prefix_closed (List.dropLast_prefix v) hv'.1⟩
        intro heq; have := congrArg List.length heq
        rw [List.length_dropLast] at this
        have := List.length_pos_of_ne_nil hv'.2.1; omega
      have hT_recon : (st.trie.deleteLeaf v hv').insertLeaf u a hu_mem = st.trie :=
        st.trie.insertLeaf_deleteLeaf hv'
      have hfresh_del : u ++ [a] ∉ (st.trie.deleteLeaf v hv').nodes := by
        rw [← hv_eq, Trie.deleteLeaf_nodes, Finset.mem_erase]; intro h; exact h.1 rfl
      intro w hw
      have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hw).1
      have hw_T : w ∈ st.trie.nodes := (Finset.mem_erase.mp hw).2
      simp only [hw_ne_v, ↓reduceIte]
      by_cases hwu : w = u
      · subst hwu
        simp only [↓reduceIte, deleteGroupsStep_fst]
        have hv_grp : st.groups v = maxPalGroups (u ++ [a]) (u ++ [a]).length := by
          rw [hgrp v hv'.1, Trie.maxPalEndsAt_of_isLeaf hv', hv_eq, maxPalGroups_eq_groupByDiff]
        have hu_grp : st.groups u = groupByDiff (st.trie.maxPalEndsAt u) :=
          hgrp u (Finset.mem_erase.mp hu_mem).2
        have hun_valid : ∀ g ∈ maxPalGroups (u ++ [a]) (u ++ [a]).length,
            1 ≤ g.start ∧ 1 ≤ g.diff := by
          intro g hg
          have hc := groupRunsAux_count_pos hg
          have hs0 : g.start ∈ g.toList := APGroup.mem_toList_iff.mpr ⟨0, hc, by simp⟩
          have hs1 := (mem_maxPalEndLengths_iff.mp (mem_maxPalEndLengths_of_mem_group hg hs0)).1
          exact ⟨hs1, diff_pos_of_mem_maxPalGroups hg⟩
        have hun_pos : ∀ g ∈ unshiftGroups (st.groups v), 1 ≤ g.count ∧ 0 < g.diff := by
          intro g hg
          rw [hv_grp, mem_unshiftGroups_iff] at hg
          obtain ⟨g0, hg0, heq⟩ := hg
          have hcd := unshiftGroup_count_pos_and_diff heq
          exact ⟨hcd.1, hcd.2.symm ▸ diff_pos_of_mem_maxPalGroups hg0⟩
        have hu_pos : ∀ g ∈ st.groups u, 1 ≤ g.count ∧ 0 < g.diff := by
          intro g hg
          rw [hu_grp] at hg
          have h := groupByDiff_maxPalEndsAt_valid st.trie u hg
          exact ⟨h.1, h.2.1⟩
        have hmerged_pos : ∀ g ∈ mergeDisjointGroups (st.groups u) (unshiftGroups (st.groups v)),
            1 ≤ g.count := by
          intro g hg
          rcases mem_mergeDisjointGroups_iff.mp hg with h1 | h2
          · exact (hu_pos g h1).1
          · exact (hun_pos g h2).1
        rw [normalizeGroups_eq_groupByDiff _ hmerged_pos]
        congr 1
        have hdisj : ∀ gx ∈ st.groups u, ∀ gy ∈ unshiftGroups (st.groups v),
            gx.last < gy.start ∨ gy.last < gx.start := by
          intro gx hgx gy hgy
          rw [hv_grp, mem_unshiftGroups_iff] at hgy
          obtain ⟨g0, hg0, hun0⟩ := hgy
          rw [hu_grp] at hgx
          have hgx_v := groupByDiff_maxPalEndsAt_valid st.trie u hgx
          have hgx_mem : ∀ l ∈ gx.toList, l ∈ st.trie.maxPalEndsAt u := by
            intro l hl
            rw [← groupByDiff_flatten (st.trie.maxPalEndsAt u), List.mem_flatten]
            exact ⟨gx.toList, List.mem_map.mpr ⟨gx, hgx, rfl⟩, hl⟩
          have hgx_ne_a : ∀ l ∈ gx.toList, precChar u u.length l ≠ some a := by
            intro l hl hpc
            exact (Trie.mem_maxPalEndsAt_iff.mp (hgx_mem l hl)).2 a hpc (hv_eq ▸ hv.1)
          have hgy_eq_a : ∀ l ∈ gy.toList, precChar u u.length l = some a := by
            intro l hl
            have hfl := unshiftGroups_exact hun_valid
            have hl_in : l ∈ ((unshiftGroups (maxPalGroups (u ++ [a]) (u ++ [a]).length)).map
                APGroup.toList).flatten :=
              List.mem_flatten.mpr ⟨gy.toList,
                List.mem_map.mpr ⟨gy, List.mem_filterMap.mpr ⟨g0, hg0, hun0⟩, rfl⟩, hl⟩
            rw [hfl, maxPalGroups_flatten, List.mem_map] at hl_in
            obtain ⟨m, hm, rfl⟩ := hl_in
            rw [List.mem_filter, decide_eq_true_eq] at hm
            exact ((isMaxPalEnd_append_ge_three_iff hm.2).mp (mem_maxPalEndLengths_iff.mp hm.1)).2
          have hgx_st_mem : gx.start ∈ gx.toList :=
            APGroup.mem_toList_iff.mpr ⟨0, hgx_v.1, by simp⟩
          have hgx_last_mem : gx.last ∈ gx.toList :=
            APGroup.mem_toList_iff.mpr ⟨gx.count - 1, by omega, rfl⟩
          have hgy_pos := hun_pos gy (by rw [hv_grp]; exact List.mem_filterMap.mpr ⟨g0, hg0, hun0⟩)
          have hgy_st_mem : gy.start ∈ gy.toList :=
            APGroup.mem_toList_iff.mpr ⟨0, hgy_pos.1, by simp⟩
          have hgy_last_mem : gy.last ∈ gy.toList :=
            APGroup.mem_toList_iff.mpr ⟨gy.count - 1, by omega, rfl⟩
          by_contra hnot
          push Not at hnot
          obtain ⟨h1, h2⟩ := hnot
          by_cases hA : gy.start ≤ gx.start ∧ gx.start ≤ gy.last
          · rcases eq_or_lt_of_le hA.1 with hEq | hlo
            · exact hgx_ne_a gx.start hgx_st_mem (hEq ▸ hgy_eq_a gy.start hgy_st_mem)
            · rcases eq_or_lt_of_le hA.2 with hEq | hhi
              · exact hgx_ne_a gx.start hgx_st_mem (hEq ▸ hgy_eq_a gy.last hgy_last_mem)
              · exact hgx_ne_a gx.start hgx_st_mem
                  (no_interleave_shifted_group (by simpa [List.length_append] using hg0) hun0
                    (hgx_v.2.2 gx.start hgx_st_mem) hlo hhi)
          · by_cases hB : gy.start ≤ gx.last ∧ gx.last ≤ gy.last
            · rcases eq_or_lt_of_le hB.1 with hEq | hlo
              · exact hgx_ne_a gx.last hgx_last_mem (hEq ▸ hgy_eq_a gy.start hgy_st_mem)
              · rcases eq_or_lt_of_le hB.2 with hEq | hhi
                · exact hgx_ne_a gx.last hgx_last_mem (hEq ▸ hgy_eq_a gy.last hgy_last_mem)
                · exact hgx_ne_a gx.last hgx_last_mem
                    (no_interleave_shifted_group (by simpa [List.length_append] using hg0) hun0
                      (hgx_v.2.2 gx.last hgx_last_mem) hlo hhi)
            · have hgx_st_lt : gx.start < gy.start := by omega
              have hgy_lt_last : gy.start < gx.last := by
                have := gy.start_le_last
                omega
              let dx := gx.diff
              let kx := (gy.start - gx.start) / dx
              have hkx_lt : kx + 1 < gx.count := by
                rw [APGroup.last_eq_add] at hgy_lt_last
                have hdiv : kx < gx.count - 1 := by
                  change (gy.start - gx.start) / gx.diff < gx.count - 1
                  rw [Nat.div_lt_iff_lt_mul hgx_v.2.1]; omega
                omega
              let x₁ := gx.start + kx * dx
              let z₁ := gx.start + (kx + 1) * dx
              have hx₁_mem : x₁ ∈ gx.toList := APGroup.mem_toList_iff.mpr ⟨kx, by omega, rfl⟩
              have hz₁_mem : z₁ ∈ gx.toList := APGroup.mem_toList_iff.mpr ⟨kx + 1, hkx_lt, rfl⟩
              have hx₁_le : x₁ ≤ gy.start := by
                change gx.start + ((gy.start - gx.start) / gx.diff) * gx.diff ≤ gy.start
                have := Nat.div_mul_le_self (gy.start - gx.start) gx.diff; omega
              have hgy_lt_z₁ : gy.start < z₁ := by
                change gy.start < gx.start + ((gy.start - gx.start) / gx.diff + 1) * gx.diff
                have hmod := Nat.mod_lt (gy.start - gx.start) hgx_v.2.1
                have hdiv := Nat.div_add_mod (gy.start - gx.start) gx.diff
                rw [Nat.mul_comm] at hdiv
                rw [Nat.add_mul, Nat.one_mul]; omega
              have hx₁_lt : x₁ < gy.start := by
                rcases eq_or_lt_of_le hx₁_le with hEq | hlt
                · exfalso; exact hgx_ne_a x₁ hx₁_mem (hEq ▸ hgy_eq_a gy.start hgy_st_mem)
                · exact hlt
              have hdx_le_x₁ : dx ≤ x₁ := by
                have := diff_le_start_of_mem_groupByDiff hgx
                dsimp only [dx, x₁]; omega
              set r := z₁ - gy.start
              have hmp_x₁ := hgx_v.2.2 x₁ hx₁_mem
              have hmp_z₁ := hgx_v.2.2 z₁ hz₁_mem
              have hmp_gy : IsMaxPalEnd u u.length gy.start := by
                have hfl := unshiftGroups_exact hun_valid
                have hl_in : gy.start ∈
                    ((unshiftGroups (maxPalGroups (u ++ [a]) (u ++ [a]).length)).map
                      APGroup.toList).flatten :=
                  List.mem_flatten.mpr ⟨gy.toList,
                    List.mem_map.mpr ⟨gy, List.mem_filterMap.mpr ⟨g0, hg0, hun0⟩, rfl⟩,
                    hgy_st_mem⟩
                rw [hfl, maxPalGroups_flatten, List.mem_map] at hl_in
                obtain ⟨m, hm, hmeq⟩ := hl_in
                rw [List.mem_filter, decide_eq_true_eq] at hm
                rw [← hmeq]
                exact ((isMaxPalEnd_append_ge_three_iff hm.2).mp
                  (mem_maxPalEndLengths_iff.mp hm.1)).1
              have hdx_r : dx = z₁ - x₁ := by
                dsimp only [dx, x₁, z₁]; rw [Nat.add_mul, Nat.one_mul]; omega
              have hper_dx : IsPeriod (u.extract (u.length - z₁) u.length) dx := by
                rw [hdx_r]
                exact palindrome_suffix_isPeriod (by omega) hmp_z₁.2.1 (le_refl _)
                  hmp_x₁.2.2.2.1 hmp_z₁.2.2.2.1
              have hper_r : IsPeriod (u.extract (u.length - z₁) u.length) r :=
                palindrome_suffix_isPeriod hgy_lt_z₁ hmp_z₁.2.1 (le_refl _)
                  hmp_gy.2.2.2.1 hmp_z₁.2.2.2.1
              have hlen_z₁ : (u.extract (u.length - z₁) u.length).length = z₁ := by
                simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
                have := hmp_z₁.2.1; omega
              have hper_g := isPeriod_gcd hgx_v.2.1 (show 0 < r by omega) hper_dx hper_r
                (by rw [hlen_z₁]; omega)
              obtain ⟨q, hq⟩ := Nat.dvd_sub (Nat.gcd_dvd_left dx r) (Nat.gcd_dvd_right dx r)
              have hper_dr : IsPeriod (u.extract (u.length - z₁) u.length) (dx - r) := by
                rw [hq, Nat.mul_comm]; exact isPeriod_mul hper_g q
              have hstep := hper_dr (r - 1) (by rw [hlen_z₁]; omega)
              have hget : ∀ idx (hidx : idx < z₁),
                  (u.extract (u.length - z₁) u.length)[idx]'(by rw [hlen_z₁]; exact hidx) =
                    u[u.length - z₁ + idx]'(by have := hmp_z₁.2.1; omega) := by
                intro idx hidx
                have hq' : (u.extract (u.length - z₁) u.length)[idx]? = u[u.length - z₁ + idx]? :=
                  by
                    rw [List.extract_eq_take_drop,
                      List.getElem?_take_of_lt (by have := hmp_z₁.2.1; omega), List.getElem?_drop]
                rw [List.getElem?_eq_getElem (by rw [hlen_z₁]; exact hidx),
                  List.getElem?_eq_getElem (by have := hmp_z₁.2.1; omega)] at hq'
                exact Option.some.inj hq'
              rw [hget (r - 1) (by omega), hget (r - 1 + (dx - r)) (by omega)] at hstep
              have hpc_eq : precChar u u.length gy.start = precChar u u.length x₁ := by
                have hz₁_le : z₁ ≤ u.length := hmp_z₁.2.1
                rw [precChar_of_lt (by omega), precChar_of_lt (by omega)]
                rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
                congr 1
                have h1 : u.length - gy.start - 1 = u.length - z₁ + (r - 1) := by omega
                have h2 : u.length - x₁ - 1 = u.length - z₁ + (r - 1 + (dx - r)) := by omega
                simp only [h1, h2]
                exact hstep
              exact hgx_ne_a x₁ hx₁_mem (hpc_eq ▸ hgy_eq_a gy.start hgy_st_mem)
        have hpw_u : (((st.groups u).map APGroup.toList).flatten).Pairwise (· < ·) := by
          rw [hu_grp, groupByDiff_flatten]; exact st.trie.pairwise_lt_maxPalEndsAt u
        have hpw_un :
            (((unshiftGroups (st.groups v)).map APGroup.toList).flatten).Pairwise (· < ·) := by
          rw [hv_grp, unshiftGroups_exact hun_valid, maxPalGroups_flatten, List.pairwise_map]
          have hf := List.Pairwise.filter (fun m ↦ decide (3 ≤ m))
            (pairwise_lt_maxPalEndLengths (u ++ [a]) (u ++ [a]).length)
          refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
          have hlt := List.pairwise_iff_getElem.mp hf i j hi hj hij
          have h3 : 3 ≤ ((maxPalEndLengths (u ++ [a]) (u ++ [a]).length).filter
              (fun m ↦ decide (3 ≤ m)))[i] := by
            have := (List.mem_filter.mp (List.getElem_mem hi)).2
            simpa using this
          omega
        apply list_eq_of_pairwise_lt_mem_iff
        · exact pairwise_lt_mergeDisjointGroups hpw_u hpw_un hu_pos hun_pos hdisj
        · exact (st.trie.deleteLeaf v hv).pairwise_lt_maxPalEndsAt u
        · intro l
          rw [List.mem_flatten]
          constructor
          · rintro ⟨ls, hls, hll⟩
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hls
            rcases mem_mergeDisjointGroups_iff.mp hg with hgu | hgv
            · have hlT : l ∈ st.trie.maxPalEndsAt u := by
                rw [← groupByDiff_flatten (st.trie.maxPalEndsAt u), ← hu_grp, List.mem_flatten]
                exact ⟨g.toList, List.mem_map.mpr ⟨g, hgu, rfl⟩, hll⟩
              rw [← hT_recon, Trie.maxPalEndsAt_insertLeaf_parent] at hlT
              exact (List.mem_filter.mp hlT).1
            · have hl_in : l ∈ ((unshiftGroups (maxPalGroups (u ++ [a]) (u ++ [a]).length)).map
                  APGroup.toList).flatten :=
                List.mem_flatten.mpr ⟨g.toList, List.mem_map.mpr ⟨g, by rwa [← hv_grp], rfl⟩, hll⟩
              rw [unshiftGroups_exact hun_valid, maxPalGroups_flatten, List.mem_map] at hl_in
              obtain ⟨m, hm, rfl⟩ := hl_in
              rw [List.mem_filter, decide_eq_true_eq] at hm
              exact ((mem_maxPalEndLengths_append_iff hfresh_del).mp hm.1).elim
                (fun h1 ↦ by omega) (fun h2 ↦ h2.elim (fun h2' ↦ by omega) (fun h3 ↦ h3.2.1))
          · intro hl_del
            by_cases hpc : precChar u u.length l = some a
            · have hl1 : 1 ≤ l := (Trie.mem_maxPalEndsAt_iff.mp hl_del).1.1
              have hm_mem : l + 2 ∈ maxPalEndLengths (u ++ [a]) (u ++ [a]).length := by
                rw [mem_maxPalEndLengths_append_iff hfresh_del]
                right; right
                exact ⟨by omega, by simpa using hl_del, by simpa using hpc⟩
              have hl_un : l ∈ ((unshiftGroups (st.groups v)).map APGroup.toList).flatten := by
                rw [hv_grp, unshiftGroups_exact hun_valid, maxPalGroups_flatten, List.mem_map]
                exact ⟨l + 2, List.mem_filter.mpr ⟨hm_mem, by simp; omega⟩, by omega⟩
              rw [List.mem_flatten] at hl_un
              obtain ⟨ls, hls, hll⟩ := hl_un
              obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hls
              exact ⟨g.toList,
                List.mem_map.mpr ⟨g, mem_mergeDisjointGroups_iff.mpr (Or.inr hg), rfl⟩, hll⟩
            · have hlT : l ∈ st.trie.maxPalEndsAt u := by
                rw [← hT_recon, Trie.maxPalEndsAt_insertLeaf_parent, List.mem_filter]
                exact ⟨hl_del, by simp [hpc]⟩
              rw [← groupByDiff_flatten (st.trie.maxPalEndsAt u), ← hu_grp,
                List.mem_flatten] at hlT
              obtain ⟨ls, hls, hll⟩ := hlT
              obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hls
              exact ⟨g.toList,
                List.mem_map.mpr ⟨g, mem_mergeDisjointGroups_iff.mpr (Or.inl hg), rfl⟩, hll⟩
      · simp only [hwu, ↓reduceIte]
        rw [hgrp w hw_T]
        congr 1
        conv_lhs => rw [← hT_recon]
        exact Trie.maxPalEndsAt_insertLeaf_other _ hu_mem hwu

/-- **Repaired Corollary 1** (`col:dynamicMPal`, `main.tex:747-751`):
the set of maximal palindromes in a dynamic trie supporting both leaf insertions and leaf
deletions can be maintained online in worst-case `O(log h)` group operations per update
(concretely `≤ 24 * Nat.log 2 (T.height + 1) + 28`) and `O(N)` space (`≤ 2 * N - L` AP groups). -/
theorem col_dynamicMPal_repaired [DecidableEq α] :
    Bound (maxPalImpl (α := α)) ULift.down (fun T _ ↦ 24 * Nat.log 2 (T.height + 1) + 28) := by
  intro T st o r st' cost hr hv he
  have hcost : cost = (maxPalStep st o).trace := (congrArg StepResult.trace he).symm
  rw [hcost]
  obtain ⟨rfl, hgrp⟩ := hr
  cases o with
  | queryMaxPals =>
    simp [maxPalStep]
  | insertLeaf u c =>
    obtain ⟨hu, _⟩ := hv
    simp only [maxPalStep, hu, ↓reduceDIte, insertGroupsStep_snd_snd]
    have hsp := length_splitGroups_le u c (st.trie.maxPalEndsAt u |> groupByDiff)
    rw [← hgrp u hu] at hsp
    have hlen_u := length_groupByDiff_maxPalEndsAt_le st.trie u
    rw [← hgrp u hu] at hlen_u
    have hlog_mono : Nat.log 2 u.length ≤ Nat.log 2 (st.trie.height + 1) :=
      Nat.log_mono_right (Nat.le_succ_of_le (st.trie.length_le_height hu))
    omega
  | deleteLeaf v =>
    have hv' : st.trie.IsLeaf v := hv
    simp only [maxPalStep, hv', ↓reduceDIte, deleteGroupsStep_snd]
    rw [length_mergeDisjointGroups]
    have hu_mem : v.dropLast ∈ st.trie.nodes :=
      st.trie.prefix_closed (List.dropLast_prefix v) hv'.1
    have hlen_u := length_groupByDiff_maxPalEndsAt_le st.trie v.dropLast
    have hlen_v := length_groupByDiff_maxPalEndsAt_le st.trie v
    rw [← hgrp v.dropLast hu_mem] at hlen_u
    rw [← hgrp v hv'.1] at hlen_v
    have hun := length_unshiftGroups_le (st.groups v)
    have hlog_u : Nat.log 2 v.dropLast.length ≤ Nat.log 2 (st.trie.height + 1) :=
      Nat.log_mono_right (Nat.le_succ_of_le (st.trie.length_le_height hu_mem))
    have hlog_v : Nat.log 2 v.length ≤ Nat.log 2 (st.trie.height + 1) :=
      Nat.log_mono_right (Nat.le_succ_of_le (st.trie.length_le_height hv'.1))
    omega

/-- **Repaired Theorem 1** (`thm:MPalOnline`, `main.tex:741-743`, matching `main.tex:1338`):
executing any valid adaptive client of `N` operations on `maxPalImpl` where every intermediate
trie state has height `≤ h` computes exact maximal palindromes at every step in total time
`≤ N * (24 * Nat.log 2 (h + 1) + 28) = O(N log h)` and maintains `O(N)` space (`≤ 2 * N_cur - L_cur`
stored AP groups). -/
theorem thm_MPalOnline_repaired [DecidableEq α] {β : Type _}
    (p : (dynamicMaxPalTrieSpec α).Client β) (h : ℕ)
    (hv : (dynamicMaxPalTrieSpec α).ValidHistory Trie.rootOnly
      ((dynamicMaxPalTrieSpec α).clientHistory Trie.rootOnly p))
    (hheight : ∀ st ∈ (dynamicMaxPalTrieSpec α).canonicalTranscript Trie.rootOnly
      ((dynamicMaxPalTrieSpec α).clientHistory Trie.rootOnly p), st.nextState.height ≤ h) :
    let run := Execution.run (maxPalStep (α := α)) MaxPalState.init p
    let (val, T_fin, hist) := (dynamicMaxPalTrieSpec α).runClient Trie.rootOnly p
    run.value = val ∧ MaxPalRep T_fin run.state ∧
      run.state.totalGroups ≤ 2 * T_fin.numEdges - T_fin.numLeaves ∧
      total ULift.down run.traces ≤ hist.length * (24 * Nat.log 2 (h + 1) + 28) := by
  have hexec := Execution.executes_run (maxPalStep (α := α)) p MaxPalState.init
  have hcorr := (maxPalImpl (α := α)).correct_client maxPalRep_init hv hexec
  have hbound := Bound.client (col_dynamicMPal_repaired (α := α)) maxPalRep_init hv hexec
  have hspace := hcorr.2.totalGroups_le
  let ch : Trie α → DynamicTrieOp α → ℕ := fun T _ ↦ 24 * Nat.log 2 (T.height + 1) + 28
  have hcost_le :
      (dynamicMaxPalTrieSpec α).totalCost ch Trie.rootOnly
        ((dynamicMaxPalTrieSpec α).clientHistory Trie.rootOnly p) ≤
      ((dynamicMaxPalTrieSpec α).clientHistory Trie.rootOnly p).length *
        (24 * Nat.log 2 (h + 1) + 28) := by
    have haux : ∀ (s : Trie α) (ops : List (DynamicTrieOp α)),
        s.height ≤ h →
        (∀ st ∈ (dynamicMaxPalTrieSpec α).canonicalTranscript s ops, st.nextState.height ≤ h) →
        (dynamicMaxPalTrieSpec α).totalCost ch s ops ≤
          ops.length * (24 * Nat.log 2 (h + 1) + 28) := by
      intro s ops
      induction ops generalizing s with
      | nil => intro _ _; simp [StateTransitionSpec.totalCost]
      | cons o os ih =>
        intro hs_le htr
        simp only [StateTransitionSpec.totalCost, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hnext_le : ((dynamicMaxPalTrieSpec α).stepFn s o).1.height ≤ h :=
          htr _ List.mem_cons_self
        have h1 : ch s o ≤ 24 * Nat.log 2 (h + 1) + 28 := by
          have : Nat.log 2 (s.height + 1) ≤ Nat.log 2 (h + 1) :=
            Nat.log_mono_right (Nat.succ_le_succ hs_le)
          dsimp only [ch]; omega
        have h2 := ih ((dynamicMaxPalTrieSpec α).stepFn s o).1 hnext_le
          (fun st hst ↦ htr st (List.mem_cons_of_mem _ hst))
        omega
    have hroot0 : (Trie.rootOnly (α := α)).height ≤ h := by
      simp
    exact haux Trie.rootOnly _ hroot0 hheight
  exact ⟨hcorr.1, hcorr.2, hspace, hbound.trans hcost_le⟩

/-- **Refutation of the `O(min(log h, σ))` worst-case explicit update bound in Corollary 1**:
over the binary alphabet `Bool` (`σ = 2`), for every `k`, extending the path string
`u = binPal (2 * k + 1)` (height `h = 2^{2k+2} - 1`) by a single leaf `u ++ [false]` causes at
least `k` distinct maximal palindromes (`binPal 1, binPal 3, ..., binPal (2k - 1)`) to extend from
`u` to the new leaf, creating at least `k + 1` distinct AP groups at the new leaf (`Ω(log h)`
while `σ = 2`). -/
theorem cor1_min_log_sigma_counterexample (k : ℕ) :
    let u := binPal (2 * k + 1)
    let ext := (maxPalEndLengths u u.length).filter
      (fun l ↦ decide (precChar u u.length l = some false))
    k ≤ ext.length ∧ k + 1 ≤ (maxPalGroups (u ++ [false]) (u ++ [false]).length).length := by
  intro u ext
  have hmem_ext : ∀ j < k, 2 ^ (2 * j + 2) - 1 ∈ ext := by
    intro j hj
    rw [List.mem_filter, mem_maxPalEndLengths_iff, isMaxPalEnd_binPal_iff, decide_eq_true_eq]
    refine ⟨⟨2 * j + 1, by omega, rfl⟩, ?_⟩
    have hlt : 2 * j + 1 < 2 * k + 1 := by omega
    have hlen_lt : (binPal (2 * j + 1)).length < u.length := by
      rw [length_binPal, length_binPal, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
        show 2 * j + 1 + 1 = 2 * j + 2 by omega]
      have := Nat.pow_lt_pow_right (by omega : 1 < 2) (show 2 * j + 2 < 2 * k + 2 by omega)
      have := Nat.one_le_two_pow (n := 2 * j + 2)
      omega
    have hprec := binPal_prec_sep hlt
    rw [← length_binPal (2 * j + 1), precChar_of_lt hlen_lt]
    rw [List.getElem?_eq_getElem (by omega), hprec]
    simp
  have hcard_ext : k ≤ ext.length := by
    have hinj : Finset.image (fun j ↦ 2 ^ (2 * j + 2) - 1) (Finset.range k) ⊆ ext.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [List.mem_toFinset]
      exact hmem_ext j (Finset.mem_range.mp hj)
    have hcard_img : (Finset.image (fun j ↦ 2 ^ (2 * j + 2) - 1) (Finset.range k)).card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a _ b _ hab
      dsimp only at hab
      have h1a : 1 ≤ 2 ^ (2 * a + 2) := Nat.one_le_two_pow
      have h1b : 1 ≤ 2 ^ (2 * b + 2) := Nat.one_le_two_pow
      have hpow : 2 ^ (2 * a + 2) = 2 ^ (2 * b + 2) := by omega
      have := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
      omega
    calc k = (Finset.image (fun j ↦ 2 ^ (2 * j + 2) - 1) (Finset.range k)).card := hcard_img.symm
      _ ≤ ext.toFinset.card := Finset.card_le_card hinj
      _ ≤ ext.length := List.toFinset_card_le ext
  refine ⟨hcard_ext, ?_⟩
  have hS_eq : maxPalEndLengths (u ++ [false]) (u ++ [false]).length =
      1 :: 2 :: (List.range k).map (fun j ↦ 2 ^ (2 * j + 2) + 1) := by
    have hpw_rhs :
        (1 :: 2 :: (List.range k).map (fun j ↦ 2 ^ (2 * j + 2) + 1)).Pairwise (· < ·) := by
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx'
          have : 2 ^ 2 ≤ 2 ^ (2 * j + 2) :=
            Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ 2 * j + 2 by omega)
          omega
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        have : 2 ^ 2 ≤ 2 ^ (2 * j + 2) :=
          Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ 2 * j + 2 by omega)
        omega
      · rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun {a b} hab ↦ by
          have := Nat.pow_lt_pow_right (by omega : 1 < 2) (show 2 * a + 2 < 2 * b + 2 by omega)
          omega
    apply list_eq_of_pairwise_lt_mem_iff (pairwise_lt_maxPalEndLengths _ _) hpw_rhs
    intro m
    have hlast_u : u.getLast? = some false := by
      have hsuf : binPal 0 <:+ u := binPal_suffix_of_le (Nat.zero_le _)
      obtain ⟨pre, hpre⟩ := hsuf
      rw [← hpre, binPal_zero, List.getLast?_concat]
    rw [mem_maxPalEndLengths_iff]
    by_cases hm0 : m = 0
    · subst hm0; simp
    by_cases hm1 : m = 1
    · subst hm1
      simp only [List.mem_cons, true_or, iff_true]
      exact isMaxPalEnd_append_one u false
    by_cases hm2 : m = 2
    · subst hm2
      simp only [List.mem_cons, show ¬(2 = 1) by omega, true_or, or_true, iff_true]
      exact (isMaxPalEnd_append_two_iff u false).mpr hlast_u
    have hm3 : 3 ≤ m := by omega
    rw [isMaxPalEnd_append_ge_three_iff hm3, isMaxPalEnd_binPal_iff]
    simp only [List.mem_cons, List.mem_map, List.mem_range, show m ≠ 1 by omega,
      show m ≠ 2 by omega, false_or]
    constructor
    · rintro ⟨⟨t, ht, htm⟩, hpc⟩
      have ht_lt : t < 2 * k + 1 := by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exfalso
          have hlen_eq : m - 2 = u.length := by rw [htm, length_binPal]
          rw [hlen_eq, precChar_self] at hpc; cases hpc
        · exact hlt
      have hlen_lt : (binPal t).length < u.length := by
        rw [length_binPal, length_binPal, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
        have := Nat.pow_lt_pow_right (by omega : 1 < 2) (show t + 1 < 2 * k + 2 by omega)
        have := Nat.one_le_two_pow (n := t + 1)
        omega
      have hprec := binPal_prec_sep ht_lt
      rw [← length_binPal t] at htm
      rw [htm, precChar_of_lt hlen_lt] at hpc
      rw [List.getElem?_eq_getElem (by omega), hprec, Option.some.injEq] at hpc
      have ht_odd : t % 2 = 1 := by
        by_contra hev
        have : t % 2 = 0 := by omega
        simp [this] at hpc
      refine ⟨t / 2, by omega, ?_⟩
      have ht_eq : 2 * (t / 2) + 2 = t + 1 := by omega
      rw [ht_eq]
      have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
      rw [length_binPal] at htm
      omega
    · rintro ⟨j, hj, rfl⟩
      have h1 : 2 ^ 2 ≤ 2 ^ (2 * j + 2) :=
        Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ 2 * j + 2 by omega)
      have hlen_sub : 2 ^ (2 * j + 2) + 1 - 2 = 2 ^ (2 * j + 1 + 1) - 1 := by
        rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega]; omega
      refine ⟨⟨2 * j + 1, by omega, hlen_sub⟩, ?_⟩
      have hlt : 2 * j + 1 < 2 * k + 1 := by omega
      have hlen_lt : (binPal (2 * j + 1)).length < u.length := by
        rw [length_binPal, length_binPal, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
          show 2 * j + 1 + 1 = 2 * j + 2 by omega]
        have := Nat.pow_lt_pow_right (by omega : 1 < 2) (show 2 * j + 2 < 2 * k + 2 by omega)
        omega
      have hprec := binPal_prec_sep hlt
      rw [show 2 ^ (2 * j + 2) + 1 - 2 = (binPal (2 * j + 1)).length by
        rw [length_binPal, show 2 * j + 1 + 1 = 2 * j + 2 by omega]; omega]
      rw [precChar_of_lt hlen_lt]
      rw [List.getElem?_eq_getElem (by omega), hprec]
      simp
  rw [maxPalGroups_eq_groupByDiff, hS_eq, groupByDiff_eq_runs]
  have hpd : progDiffs (1 :: 2 :: (List.range k).map (fun j ↦ 2 ^ (2 * j + 2) + 1)) =
      1 :: 1 :: (List.range k).map (fun j ↦ 3 * 4 ^ j) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      rw [getElem_progDiffs _ idx (by simpa using h1)]
      cases idx with
      | zero => rfl
      | succ idx' =>
        cases idx' with
        | zero => rfl
        | succ m =>
          simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Nat.add_sub_cancel]
          cases m with
          | zero => simp
          | succ m' =>
            simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
            have h4 : ∀ n, 2 ^ (2 * n + 2) = 4 * 4 ^ n := by
              intro n; induction n with
              | zero => rfl
              | succ n ihn =>
                rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add, ihn, pow_succ]
                omega
            rw [h4 (m' + 1), h4 m', pow_succ]
            omega
  rw [hpd]
  have htail_len : ∀ xs : List (ℕ × ℕ), (xs.map Prod.snd).Pairwise (· < ·) →
      (groupRunsAux xs).length = xs.length := by
    intro xs hpw
    induction xs with
    | nil => simp
    | cons hd rest ih =>
      rcases hd with ⟨s0, d0⟩
      cases rest with
      | nil => simp
      | cons hd2 rest2 =>
        rcases hd2 with ⟨s2, d2⟩
        have hpw_tail : (((s2, d2) :: rest2).map Prod.snd).Pairwise (· < ·) :=
          (List.pairwise_cons.mp hpw).2
        have hlt : d0 < d2 := (List.pairwise_cons.mp hpw).1 d2 List.mem_cons_self
        have hhead : ∃ c2 gs, groupRunsAux ((s2, d2) :: rest2) = ⟨s2, d2, c2⟩ :: gs := by
          rw [groupRunsAux_cons]
          cases groupRunsAux rest2 with
          | nil => exact ⟨1, [], rfl⟩
          | cons g0 gs0 => dsimp only; split_ifs <;> exact ⟨_, _, rfl⟩
        obtain ⟨c2, gs, hgr⟩ := hhead
        have hih := ih hpw_tail
        change (match groupRunsAux ((s2, d2) :: rest2) with
          | g :: gs => if g.diff = d0 ∧ s0 + d0 = g.start then
                (⟨s0, d0, g.count + 1⟩ : APGroup) :: gs
              else (⟨s0, d0, 1⟩ : APGroup) :: g :: gs
          | [] => [(⟨s0, d0, 1⟩ : APGroup)]).length = _
        rw [hgr]; dsimp only
        have hne : ¬ (d2 = d0 ∧ s0 + d0 = s2) := fun h ↦ by omega
        rw [ite_eq_right hne]
        rw [hgr] at hih
        simp only [List.length_cons] at hih ⊢
        omega
  have hzip_tail : ((List.range k).map (fun j ↦ 2 ^ (2 * j + 2) + 1)).zip
      ((List.range k).map (fun j ↦ 3 * 4 ^ j)) =
      (List.range k).map (fun j ↦ (2 ^ (2 * j + 2) + 1, 3 * 4 ^ j)) := by
    apply List.ext_getElem <;> simp
  simp only [List.zip_cons_cons, hzip_tail]
  set tail := (List.range k).map (fun j ↦ (2 ^ (2 * j + 2) + 1, 3 * 4 ^ j))
  have hpw_sub : (((2, 1) :: tail).map Prod.snd).Pairwise (· < ·) := by
    simp only [List.map_cons, List.pairwise_cons, tail, List.map_map, Function.comp_def,
      List.pairwise_map]
    refine ⟨fun x hx ↦ ?_, List.pairwise_lt_range.imp fun {a b} hab ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      have : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
      omega
    · have : 4 ^ a < 4 ^ b := Nat.pow_lt_pow_right (by omega) hab
      omega
  have hlen_sub := htail_len ((2, 1) :: tail) hpw_sub
  have hhead_sub : ∃ c2 gs, groupRunsAux ((2, 1) :: tail) = ⟨2, 1, c2⟩ :: gs := by
    rw [groupRunsAux_cons]
    cases groupRunsAux tail with
    | nil => exact ⟨1, [], rfl⟩
    | cons g0 gs0 => dsimp only; split_ifs <;> exact ⟨_, _, rfl⟩
  obtain ⟨c2, gs, hgr⟩ := hhead_sub
  change k + 1 ≤ (match groupRunsAux ((2, 1) :: tail) with
    | g :: gs => if g.diff = 1 ∧ 1 + 1 = g.start then (⟨1, 1, g.count + 1⟩ : APGroup) :: gs
        else (⟨1, 1, 1⟩ : APGroup) :: g :: gs
    | [] => [(⟨1, 1, 1⟩ : APGroup)]).length
  rw [hgr] at hlen_sub ⊢
  dsimp only
  simp only [true_and, ↓reduceIte, List.length_cons, tail, List.length_map,
    List.length_range] at hlen_sub ⊢
  omega

/-- Non-vacuity witness for Section 3's online maximal-palindrome data structure: runs a concrete
sequence of 5 leaf insertions and 1 leaf deletion on `maxPalImpl` and verifies exact maximal
palindrome reconstruction and space/cost bounds. -/
theorem section3_online_nonvacuity_witness :
    let D := dynamicMaxPalTrieSpec (Fin 3)
    let ops : List (DynamicTrieOp (Fin 3)) :=
      [.insertLeaf [] 0, .insertLeaf [0] 1, .insertLeaf [0, 1] 0,
       .insertLeaf [0, 1, 0] 2, .insertLeaf [0, 1, 0] 0, .deleteLeaf [0, 1, 0, 2]]
    let prog : D.Client (Finset (List (Fin 3) × List (Fin 3))) :=
      ops.foldr (fun o k ↦ PFunctor.FreeM.liftBind o fun _ ↦ k)
        (PFunctor.FreeM.liftBind .queryMaxPals PFunctor.FreeM.pure)
    let run := Execution.run (maxPalStep (α := Fin 3)) MaxPalState.init prog
    run.value.card = 7 ∧ run.state.totalGroups ≤ 7 := by
  let D := dynamicMaxPalTrieSpec (Fin 3)
  let ops : List (DynamicTrieOp (Fin 3)) :=
    [.insertLeaf [] 0, .insertLeaf [0] 1, .insertLeaf [0, 1] 0,
     .insertLeaf [0, 1, 0] 2, .insertLeaf [0, 1, 0] 0, .deleteLeaf [0, 1, 0, 2]]
  let prog : D.Client (Finset (List (Fin 3) × List (Fin 3))) :=
    ops.foldr (fun o k ↦ PFunctor.FreeM.liftBind o fun _ ↦ k)
      (PFunctor.FreeM.liftBind .queryMaxPals PFunctor.FreeM.pure)
  have h1 : ([] : List (Fin 3)) ∈ (Trie.rootOnly (α := Fin 3)).nodes ∧
      [0] ∉ (Trie.rootOnly (α := Fin 3)).nodes := by simp
  let T1 := (Trie.rootOnly (α := Fin 3)).insertLeaf [] 0 h1.1
  have hT1 : T1.nodes = {[0], []} := rfl
  have h2 : ([0] : List (Fin 3)) ∈ T1.nodes ∧ [0, 1] ∉ T1.nodes := by simp [hT1]
  let T2 := T1.insertLeaf [0] 1 h2.1
  have hT2 : T2.nodes = {[0, 1], [0], []} := by simp [T2, hT1]
  have h3 : ([0, 1] : List (Fin 3)) ∈ T2.nodes ∧ [0, 1, 0] ∉ T2.nodes := by simp [hT2]
  let T3 := T2.insertLeaf [0, 1] 0 h3.1
  have hT3 : T3.nodes = {[0, 1, 0], [0, 1], [0], []} := by simp [T3, hT2]
  have h4 : ([0, 1, 0] : List (Fin 3)) ∈ T3.nodes ∧ [0, 1, 0, 2] ∉ T3.nodes := by simp [hT3]
  let T4 := T3.insertLeaf [0, 1, 0] 2 h4.1
  have hT4 : T4.nodes = {[0, 1, 0, 2], [0, 1, 0], [0, 1], [0], []} := by
    simp [T4, hT3]
  have h5 : ([0, 1, 0] : List (Fin 3)) ∈ T4.nodes ∧ [0, 1, 0, 0] ∉ T4.nodes := by simp [hT4]
  let T5 := T4.insertLeaf [0, 1, 0] 0 h5.1
  have hT5 : T5.nodes = {[0, 1, 0, 0], [0, 1, 0, 2], [0, 1, 0], [0, 1], [0], []} := by
    simp [T5, hT4]
  have h6 : T5.IsLeaf [0, 1, 0, 2] := by
    refine ⟨by simp [hT5], by simp, fun c hc ↦ ?_⟩
    simp [hT5] at hc
  have hvalid : D.ValidHistory Trie.rootOnly (D.clientHistory Trie.rootOnly prog) := by
    dsimp only [D, ops, prog, List.foldr, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, StateTransitionSpec.ValidHistory,
      StateTransitionSpec.ofFn_valid, StateTransitionSpec.stepFn,
      dynamicMaxPalTrieSpec, dynamicTrieValid, dynamicMaxPalStepFn]
    refine ⟨h1, ?_⟩
    rw [dite_eq_left h1.1]; refine ⟨h2, ?_⟩
    rw [dite_eq_left h2.1]; refine ⟨h3, ?_⟩
    rw [dite_eq_left h3.1]; refine ⟨h4, ?_⟩
    rw [dite_eq_left h4.1]; refine ⟨h5, ?_⟩
    rw [dite_eq_left h5.1]; refine ⟨h6, trivial, trivial⟩
  have hrun := (maxPalImpl (α := Fin 3)).correct_client maxPalRep_init hvalid
    (Execution.executes_run maxPalStep prog MaxPalState.init)
  have hsp := hrun.2.totalGroups_le
  have hcard : (D.clientState Trie.rootOnly prog).numEdges = 4 ∧
      (D.clientState Trie.rootOnly prog).numLeaves = 1 := by
    have hnodes : (D.clientState Trie.rootOnly prog).nodes =
        {[], [0], [0, 1], [0, 1, 0], [0, 1, 0, 0]} := by
      dsimp only [D, ops, prog, List.foldr, StateTransitionSpec.clientState,
        StateTransitionSpec.runClient, StateTransitionSpec.stepFn,
        dynamicMaxPalTrieSpec, dynamicMaxPalStepFn]
      rw [dite_eq_left h1.1, dite_eq_left h2.1, dite_eq_left h3.1,
        dite_eq_left h4.1, dite_eq_left h5.1, dite_eq_left h6]
      change T5.nodes.erase [0, 1, 0, 2] = _
      rw [hT5]
      decide
    refine ⟨by rw [Trie.numEdges_eq_card_sub_one, hnodes]; decide, ?_⟩
    have hleaves : (D.clientState Trie.rootOnly prog).leaves = {[0, 1, 0, 0]} := by
      ext v
      simp only [Trie.mem_leaves_iff, Trie.isLeaf_iff, hnodes, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hne, hno⟩
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · exact absurd (Or.inr (Or.inr (Or.inl rfl))) (hno 1)
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (hno 0)
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (hno 0)
        · rfl
      · rintro rfl
        refine ⟨by simp, by simp, fun c hc ↦ ?_⟩
        simp at hc
    rw [Trie.numLeaves_eq_card_leaves, hleaves]; decide
  refine ⟨?_, ?_⟩
  · rw [hrun.1]
    have hval_eq : D.clientResult Trie.rootOnly prog =
        (D.clientState Trie.rootOnly prog).maximalPalindromes := rfl
    rw [hval_eq, Trie.card_maximalPalindromes, hcard.1, hcard.2]
  · rw [hcard.1, hcard.2] at hsp
    exact hsp

end OnlineAlgorithm

end Papers.arxiv_2601_16485
