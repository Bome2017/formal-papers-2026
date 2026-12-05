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

public import Papers.arxiv_2601_16485.ColoredPredAVL
public import Papers.arxiv_2601_16485.EertreeSpecs
public import Papers.arxiv_2601_16485.MaximalOnline
public import Papers.arxiv_2601_16485.SuffixTreeOnline

/-!
# Online Distinct Palindromes via Backward-Trie Suffix Trees (Corollaries 6 and 7)

This module formalizes Section 4.2's suffix-tree-based online distinct-palindrome algorithms
(`main.tex:1159-1186`, `1302-1308`), concrete unconditional AVL instantiations of Theorems 5–6
and Corollaries 6–7, and a Section 4.2 non-vacuity witness:

- **Extracting `lps v` from maximal-palindrome AP groups** (`MaxPalState.lpsAtLeaf`,
  `MaxPalRep.lpsAtLeaf_eq`): at any leaf `v` of `T`, the last element of the last AP group in
  `st.groups v` equals `(lps v).length`.
- **Leaf-deletion uniqueness criterion** (`Trie.lps_not_mem_deleteLeaf_iff_stParent_length_lt`,
  `Trie.distinctPalindromes_deleteLeaf_eq_ite`): deleting a leaf `v` removes `lps v` from
  `T.distinctPalindromes` iff `|(T.stParent (backwardStr v)).getD []| < |lps v|`.
- **Repaired Corollary 7 (`cor_dist_pal_del_repaired`, `cor:dist_pal_del`, `main.tex:1302-1308`)**:
  combining Theorem 6 (`stDynamicModule`) with Section 3's maximal-palindrome structure
  (`maxPalLpsImpl`) maintains `T.distinctPalindromes` under leaf insertions and deletions in
  `O(CP(N, σ) + log h)` worst-case time per update and `O(N)` space (with `log h` replacing the
  refuted `min(log h, σ)` from Lemma 2 / Corollary 1).
- **Repaired Corollary 6 (`cor_dist_pal_repaired`, `cor_dist_pal_total_repaired`, `cor:dist_pal`,
  `main.tex:1184-1186`)**: online construction in `O(CP_incr(N, σ) + log h)` per insertion and
  `O(N * (CP_incr(N, σ) + log h))` cumulative adaptive client time in `O(N)` space.
- **Unconditional concrete AVL + ancestor-walk LCA instantiations** (`avlDynamicSuffixTreeImpl`,
  `avlIncrSuffixTreeImpl`, `avlDistinctPalDynamicSTImpl`, `avlDistinctPalIncrSTImpl`) and
  **Section 4.2 non-vacuity witness** (`section4_suffixtree_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section LpsFromMaxPalAndSuffixTree

variable {α : Type} [DecidableEq α]

/-- Read the longest palindromic suffix of a leaf `v` directly from the last AP group in
`st.groups v` (`main.tex:1167-1168`). -/
@[expose] def MaxPalState.lpsAtLeaf (st : MaxPalState α) (v : List α) : List α :=
  let len := match (st.groups v).getLast? with
    | some g => g.last
    | none => 0
  v.drop (v.length - len)

private theorem getLast?_eq_some_of_pairwise_lt_max {L : List ℕ} (hpw : L.Pairwise (· < ·))
    {m : ℕ} (hm : m ∈ L) (hmax : ∀ x ∈ L, x ≤ m) :
    L.getLast? = some m := by
  induction L with
  | nil => simp at hm
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hm
      subst hm; rfl
    | cons b bs =>
      rw [List.getLast?_cons_cons]
      have hpw' : (b :: bs).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hab : a < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      have hm_rest : m ∈ b :: bs := by
        rcases List.mem_cons.mp hm with rfl | hrest
        · have hbm := hmax b (List.mem_cons_of_mem _ List.mem_cons_self)
          omega
        · exact hrest
      exact ih hpw' hm_rest (fun x hx ↦ hmax x (List.mem_cons_of_mem _ hx))

private theorem getLast?_APGroup_toList {g : APGroup} (hc : 1 ≤ g.count) :
    g.toList.getLast? = some g.last := by
  have hne : g.toList ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [APGroup.length_toList] at hlen; simp at hlen; omega
  rw [List.getLast?_eq_some_getLast hne]
  congr 1
  rw [List.getLast_eq_getElem]
  have hlt1 : g.toList.length - 1 < g.toList.length := by rw [APGroup.length_toList]; omega
  have hlt2 : g.toList.length - 1 < g.count := by rw [APGroup.length_toList]; omega
  rw [show g.toList[g.toList.length - 1]'hlt1 =
      ((List.range g.count).map fun k ↦ g.start + k * g.diff)[g.toList.length - 1]'(by
        simpa [APGroup.length_toList] using hlt2) from rfl]
  simp [APGroup.length_toList, APGroup.last_eq_add]

private theorem getLast?_flatten_groups {gs : List APGroup} (hpos : ∀ g ∈ gs, 1 ≤ g.count) :
    ((gs.map APGroup.toList).flatten).getLast? = (gs.getLast?).map APGroup.last := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.getLast?_singleton, Option.map_some]
      exact getLast?_APGroup_toList (hpos g List.mem_cons_self)
    | cons g2 gs2 =>
      have hne_tail : (((g2 :: gs2).map APGroup.toList).flatten) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.map_cons, List.flatten_cons, List.length_append, APGroup.length_toList,
          List.length_nil] at hlen
        have h2 := hpos g2 (List.mem_cons_of_mem _ List.mem_cons_self)
        omega
      rw [List.map_cons, List.flatten_cons, List.getLast?_append_of_ne_nil _ hne_tail]
      have hih := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
      rw [hih, List.getLast?_cons_cons]

/-- Under `MaxPalRep T st`, `st.lpsAtLeaf v` computes the exact longest palindromic suffix `lps v`
for every leaf `v` of `T`. -/
theorem MaxPalRep.lpsAtLeaf_eq {T : Trie α} {st : MaxPalState α} (hr : MaxPalRep T st)
    {v : List α} (hv : T.IsLeaf v) :
    st.lpsAtLeaf v = lps v := by
  have h1_le : 1 ≤ (lps v).length := lps_length_pos hv.2.1
  have hlps_le : (lps v).length ≤ v.length := (lps_isSuffix v).length_le
  have hdrop_lps : v.drop (v.length - (lps v).length) = lps v :=
    (List.suffix_iff_eq_drop.mp (lps_isSuffix v)).symm
  have hlps_mem : (lps v).length ∈ maxPalEndLengths v v.length := by
    rw [mem_maxPalEndLengths_iff, isMaxPalEnd_length_iff]
    refine ⟨h1_le, hlps_le, ?_⟩
    rw [hdrop_lps]; exact palindrome_lps v
  have hlps_max : ∀ l ∈ maxPalEndLengths v v.length, l ≤ (lps v).length := by
    intro l hl
    obtain ⟨_, hle, hpal⟩ := isMaxPalEnd_length_iff.mp (mem_maxPalEndLengths_iff.mp hl)
    have hlen_drop : (v.drop (v.length - l)).length = l := by simp; omega
    have h := length_le_lps_of_isSuffix (List.drop_suffix (v.length - l) v) hpal
    omega
  have hlast_S : (maxPalEndLengths v v.length).getLast? = some (lps v).length :=
    getLast?_eq_some_of_pairwise_lt_max (pairwise_lt_maxPalEndLengths v v.length) hlps_mem hlps_max
  have hgrp_eq : st.groups v = groupByDiff (maxPalEndLengths v v.length) := by
    rw [hr.2 v hv.1, Trie.maxPalEndsAt_of_isLeaf hv]
  have hpos : ∀ g ∈ st.groups v, 1 ≤ g.count := by
    intro g hg; rw [hgrp_eq] at hg; exact groupRunsAux_count_pos hg
  have hflat := getLast?_flatten_groups hpos
  rw [hgrp_eq, groupByDiff_flatten, hlast_S] at hflat
  cases hgl : (groupByDiff (maxPalEndLengths v v.length)).getLast? with
  | none => simp [hgl] at hflat
  | some g =>
    simp only [hgl, Option.map_some, Option.some.injEq] at hflat
    simp only [MaxPalState.lpsAtLeaf, hgrp_eq, hgl, ← hflat]
    exact hdrop_lps

/-- **Leaf-deletion palindromic uniqueness criterion** (`main.tex:1170-1174`, `1302-1308`):
when deleting leaf `v` from `T`, its longest palindromic suffix `lps v` disappears from
`distinctPalindromes` iff `|(T.stParent (backwardStr v)).getD []| < |lps v|`. -/
theorem Trie.lps_not_mem_deleteLeaf_iff_stParent_length_lt {T : Trie α} {v : List α}
    (hv : T.IsLeaf v) :
    lps v ∉ (T.deleteLeaf v hv).distinctPalindromes ↔
      ((T.stParent (backwardStr v)).getD []).length < (lps v).length := by
  set u := v.dropLast
  set c := v.getLast hv.2.1
  have hv_eq : u ++ [c] = v := List.dropLast_append_getLast hv.2.1
  have hu_mem : u ∈ (T.deleteLeaf v hv).nodes := by
    rw [Trie.deleteLeaf_nodes, Finset.mem_erase]
    refine ⟨?_, T.prefix_closed (List.dropLast_prefix v) hv.1⟩
    intro heq
    have hlen := congrArg List.length heq
    rw [List.length_dropLast] at hlen
    have hpos := List.length_pos_of_ne_nil hv.2.1
    omega
  have hfresh : u ++ [c] ∉ (T.deleteLeaf v hv).nodes := by
    rw [hv_eq, Trie.deleteLeaf_nodes, Finset.mem_erase]; intro h; exact h.1 rfl
  have hrecon : (T.deleteLeaf v hv).insertLeaf u c hu_mem = T := T.insertLeaf_deleteLeaf hv
  have hiff := (T.deleteLeaf v hv).lps_not_mem_iff_stParent_length_lt hu_mem hfresh
  dsimp only at hiff
  rw [hrecon, hv_eq] at hiff
  exact hiff

/-- Exact update formula for `distinctPalindromes` under leaf deletion using the suffix-tree
parent length comparison (`Corollary 7`). -/
theorem Trie.distinctPalindromes_deleteLeaf_eq_ite {T : Trie α} {v : List α} (hv : T.IsLeaf v) :
    (T.deleteLeaf v hv).distinctPalindromes =
      if ((T.stParent (backwardStr v)).getD []).length < (lps v).length then
        T.distinctPalindromes.erase (lps v)
      else T.distinctPalindromes := by
  set u := v.dropLast
  set c := v.getLast hv.2.1
  have hv_eq : u ++ [c] = v := List.dropLast_append_getLast hv.2.1
  have hu_mem : u ∈ (T.deleteLeaf v hv).nodes := by
    rw [Trie.deleteLeaf_nodes, Finset.mem_erase]
    refine ⟨?_, T.prefix_closed (List.dropLast_prefix v) hv.1⟩
    intro heq
    have hlen := congrArg List.length heq
    rw [List.length_dropLast] at hlen
    have hpos := List.length_pos_of_ne_nil hv.2.1
    omega
  have hdp_eq : T.distinctPalindromes = insert (lps v) (T.deleteLeaf v hv).distinctPalindromes := by
    conv_lhs => rw [← T.insertLeaf_deleteLeaf hv]
    rw [Trie.distinctPalindromes_insertLeaf, hv_eq]
  have huniq := T.lps_not_mem_deleteLeaf_iff_stParent_length_lt hv
  split_ifs with hlt
  · have hnot : lps v ∉ (T.deleteLeaf v hv).distinctPalindromes := huniq.mpr hlt
    rw [hdp_eq, Finset.erase_insert hnot]
  · have hmem : lps v ∈ (T.deleteLeaf v hv).distinctPalindromes := by
      by_contra hnot; exact hlt (huniq.mp hnot)
    rw [hdp_eq, Finset.insert_eq_of_mem hmem]

/-- Helper: inserting a leaf increases `T.height` by at most `1`. -/
theorem Trie.height_insertLeaf_le (T : Trie α) {u : List α} {c : α} (hu : u ∈ T.nodes) :
    (T.insertLeaf u c hu).height ≤ T.height + 1 := by
  simp only [Trie.height_eq_sup, Trie.insertLeaf_nodes, Finset.sup_insert, sup_le_iff]
  refine ⟨?_, Nat.le_succ _⟩
  have hlu : u.length ≤ T.nodes.sup List.length := T.length_le_height hu
  simp only [List.length_append, List.length_singleton]
  omega

end LpsFromMaxPalAndSuffixTree

section MaxPalLpsSpec

/-- Operations on the maximal-palindrome + leaf-`lps` component used by Section 4.2. -/
inductive MaxPalLpsOp (α : Type)
  /-- Insert fresh leaf `u ++ [c]` under existing node `u`. -/
  | insertLeaf (u : List α) (c : α)
  /-- Delete existing leaf `v`. -/
  | deleteLeaf (v : List α)
  /-- Query `lps v` for an existing leaf `v`. -/
  | queryLpsAtLeaf (v : List α)

/-- Result type for `MaxPalLpsOp`. -/
abbrev MaxPalLpsOp.Result (α : Type) : MaxPalLpsOp α → Type
  | .insertLeaf _ _ => Unit
  | .deleteLeaf _ => Unit
  | .queryLpsAtLeaf _ => List α

/-- Validity predicate for `MaxPalLpsOp`. -/
@[expose] def maxPalLpsValid {α : Type} (T : Trie α) : MaxPalLpsOp α → Prop
  | .insertLeaf u c => u ∈ T.nodes ∧ u ++ [c] ∉ T.nodes
  | .deleteLeaf v => T.IsLeaf v
  | .queryLpsAtLeaf v => T.IsLeaf v

/-- Pure transition function for `MaxPalLpsOp`. -/
@[expose] def maxPalLpsStepFn {α : Type} [DecidableEq α] (T : Trie α) :
    (o : MaxPalLpsOp α) → Trie α × o.Result α
  | .insertLeaf u c => if hu : u ∈ T.nodes then (T.insertLeaf u c hu, ()) else (T, ())
  | .deleteLeaf v => if hv : T.IsLeaf v then (T.deleteLeaf v hv, ()) else (T, ())
  | .queryLpsAtLeaf v => (T, lps v)

/-- Abstract `StateTransitionSpec` for dynamic maximal-palindrome AP groups with leaf `lps`
readout. -/
abbrev dynamicMaxPalLpsSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (maxPalLpsStepFn (α := α)) (maxPalLpsValid (α := α))

/-- Incremental restriction of `MaxPalLpsOp` (insertions and leaf-`lps` queries only). -/
inductive IncrMaxPalLpsOp (α : Type)
  /-- Insert fresh leaf `u ++ [c]` under existing node `u`. -/
  | insertLeaf (u : List α) (c : α)
  /-- Query `lps v` for an existing leaf `v`. -/
  | queryLpsAtLeaf (v : List α)

/-- Embed `IncrMaxPalLpsOp` into `MaxPalLpsOp`. -/
abbrev IncrMaxPalLpsOp.toFull {α : Type} : IncrMaxPalLpsOp α → MaxPalLpsOp α
  | .insertLeaf u c => .insertLeaf u c
  | .queryLpsAtLeaf v => .queryLpsAtLeaf v

/-- Result type for `IncrMaxPalLpsOp`. -/
abbrev IncrMaxPalLpsOp.Result (α : Type) (o : IncrMaxPalLpsOp α) : Type := o.toFull.Result α

/-- Abstract `StateTransitionSpec` for incremental maximal-palindrome AP groups + leaf `lps`. -/
abbrev incrMaxPalLpsSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn
    (fun T (o : IncrMaxPalLpsOp α) ↦ maxPalLpsStepFn T o.toFull)
    (fun T (o : IncrMaxPalLpsOp α) ↦ maxPalLpsValid T o.toFull)

variable {α : Type} [DecidableEq α]

/-- Concrete step function realizing `dynamicMaxPalLpsSpec α` via `maxPalStep` and `lpsAtLeaf`. -/
@[expose] def maxPalLpsStep (st : MaxPalState α) :
    (o : MaxPalLpsOp α) → StepResult (MaxPalState α) ℕ (o.Result α)
  | .insertLeaf u c =>
    let r := maxPalStep st (.insertLeaf u c)
    ⟨r.state, (), r.trace.down⟩
  | .deleteLeaf v =>
    let r := maxPalStep st (.deleteLeaf v)
    ⟨r.state, (), r.trace.down⟩
  | .queryLpsAtLeaf v =>
    ⟨st, st.lpsAtLeaf v, (st.groups v).length + 1⟩

/-- Concrete realization of `dynamicMaxPalLpsSpec α` on `MaxPalState α`. -/
@[expose] def maxPalLpsImpl :
    StateTransitionImpl (dynamicMaxPalLpsSpec α)
      (Execution.ofStep (S := (dynamicMaxPalLpsSpec α).signature) (maxPalLpsStep (α := α))) :=
  StateTransitionImpl.ofStep (D := dynamicMaxPalLpsSpec α) MaxPalRep maxPalLpsStep
    fun {T st} o hr hv ↦ by
      cases o with
      | insertLeaf u c =>
        have h := (maxPalImpl (α := α)).correct hr
          (show (dynamicMaxPalTrieSpec α).valid T (.insertLeaf u c) from hv)
          (by rfl : Execution.ofStep (S := (dynamicMaxPalTrieSpec α).signature)
            (maxPalStep (α := α)) st (.insertLeaf u c) _ _ _)
        obtain ⟨T', hstep, hr'⟩ := h
        have heq := ((dynamicMaxPalTrieSpec α).step_iff_stepFn T (.insertLeaf u c) T' _).mp hstep
        rcases Prod.mk.inj heq with ⟨rfl, _⟩
        exact ⟨rfl, hr'⟩
      | deleteLeaf v =>
        have h := (maxPalImpl (α := α)).correct hr
          (show (dynamicMaxPalTrieSpec α).valid T (.deleteLeaf v) from hv)
          (by rfl : Execution.ofStep (S := (dynamicMaxPalTrieSpec α).signature)
            (maxPalStep (α := α)) st (.deleteLeaf v) _ _ _)
        obtain ⟨T', hstep, hr'⟩ := h
        have heq := ((dynamicMaxPalTrieSpec α).step_iff_stepFn T (.deleteLeaf v) T' _).mp hstep
        rcases Prod.mk.inj heq with ⟨rfl, _⟩
        exact ⟨rfl, hr'⟩
      | queryLpsAtLeaf v =>
        exact ⟨hr.lpsAtLeaf_eq hv, hr⟩

/-- Uniform `O(log h)` worst-case bound (`≤ 24 * Nat.log 2 (T.height + 1) + 28`) for all three
operations of `maxPalLpsImpl`. -/
theorem maxPalLpsImpl_bound :
    Bound (maxPalLpsImpl (α := α)) id (fun T _ ↦ 24 * Nat.log 2 (T.height + 1) + 28) := by
  intro T st o a st' cost hr hv he
  have hcost : cost = (maxPalLpsStep st o).trace := (congrArg StepResult.trace he).symm
  rw [hcost]
  cases o with
  | insertLeaf u c =>
    have hb := col_dynamicMPal_repaired hr
      (show (dynamicMaxPalTrieSpec α).valid T (.insertLeaf u c) from hv)
      (by rfl : Execution.ofStep (S := (dynamicMaxPalTrieSpec α).signature)
        (maxPalStep (α := α)) st (.insertLeaf u c) _ _ _)
    exact hb
  | deleteLeaf v =>
    have hb := col_dynamicMPal_repaired hr
      (show (dynamicMaxPalTrieSpec α).valid T (.deleteLeaf v) from hv)
      (by rfl : Execution.ofStep (S := (dynamicMaxPalTrieSpec α).signature)
        (maxPalStep (α := α)) st (.deleteLeaf v) _ _ _)
    exact hb
  | queryLpsAtLeaf v =>
    have hv' : T.IsLeaf v := hv
    simp only [maxPalLpsStep, id_eq]
    rw [hr.2 v hv'.1]
    have hlen := length_groupByDiff_maxPalEndsAt_le T v
    have hlog : Nat.log 2 v.length ≤ Nat.log 2 (T.height + 1) :=
      Nat.log_mono_right (Nat.le_succ_of_le (T.length_le_height hv'.1))
    omega

/-- Concrete incremental step function for `incrMaxPalLpsSpec α`. -/
@[expose] def incrMaxPalLpsStep (st : MaxPalState α) (o : IncrMaxPalLpsOp α) :
    StepResult (MaxPalState α) ℕ (o.Result α) :=
  maxPalLpsStep st o.toFull

/-- Concrete incremental realization of `incrMaxPalLpsSpec α`. -/
@[expose] def incrMaxPalLpsImpl :
    StateTransitionImpl (incrMaxPalLpsSpec α)
      (Execution.ofStep (S := (incrMaxPalLpsSpec α).signature) (incrMaxPalLpsStep (α := α))) :=
  StateTransitionImpl.ofStep (D := incrMaxPalLpsSpec α) MaxPalRep incrMaxPalLpsStep
    fun {T st} o hr hv ↦ by
      have h := (maxPalLpsImpl (α := α)).correct hr hv
        (by rfl : Execution.ofStep (S := (dynamicMaxPalLpsSpec α).signature)
          (maxPalLpsStep (α := α)) st o.toFull _ _ _)
      obtain ⟨T', hstep, hr'⟩ := h
      have heq := ((dynamicMaxPalLpsSpec α).step_iff_stepFn T o.toFull T' _).mp hstep
      rcases Prod.mk.inj heq with ⟨rfl, ha⟩
      exact ⟨ha, hr'⟩

/-- Uniform `O(log h)` worst-case bound for `incrMaxPalLpsImpl`. -/
theorem incrMaxPalLpsImpl_bound :
    Bound (incrMaxPalLpsImpl (α := α)) id (fun T _ ↦ 24 * Nat.log 2 (T.height + 1) + 28) := by
  intro T st o a st' cost hr hv he
  exact maxPalLpsImpl_bound hr hv
    (show Execution.ofStep (S := (dynamicMaxPalLpsSpec α).signature)
      (maxPalLpsStep (α := α)) st o.toFull a st' cost from he)

end MaxPalLpsSpec

section DistinctPalViaSuffixTree

/-- Operations for fully dynamic online distinct-palindrome maintenance (`Corollary 7`). -/
inductive DynamicDistinctPalOp (α : Type)
  /-- Insert fresh leaf `u ++ [c]` under existing node `u`. -/
  | insertLeaf (u : List α) (c : α)
  /-- Delete existing leaf `v`. -/
  | deleteLeaf (v : List α)
  /-- Query the set of all distinct palindromic substrings `T.distinctPalindromes`. -/
  | queryDistinctPals

/-- Result type for `DynamicDistinctPalOp`. -/
abbrev DynamicDistinctPalOp.Result (α : Type) : DynamicDistinctPalOp α → Type
  | .insertLeaf _ _ => Unit
  | .deleteLeaf _ => Unit
  | .queryDistinctPals => Finset (List α)

/-- Validity predicate for `DynamicDistinctPalOp`. -/
@[expose] def dynamicDistinctPalValid {α : Type} (T : Trie α) : DynamicDistinctPalOp α → Prop
  | .insertLeaf u c => u ∈ T.nodes ∧ u ++ [c] ∉ T.nodes
  | .deleteLeaf v => T.IsLeaf v
  | .queryDistinctPals => True

/-- Pure transition function for `DynamicDistinctPalOp`. -/
@[expose] def dynamicDistinctPalStepFn {α : Type} [DecidableEq α] (T : Trie α) :
    (o : DynamicDistinctPalOp α) → Trie α × o.Result α
  | .insertLeaf u c => if hu : u ∈ T.nodes then (T.insertLeaf u c hu, ()) else (T, ())
  | .deleteLeaf v => if hv : T.IsLeaf v then (T.deleteLeaf v hv, ()) else (T, ())
  | .queryDistinctPals => (T, T.distinctPalindromes)

/-- Abstract `StateTransitionSpec` for dynamic online distinct palindromes (`Corollary 7`). -/
abbrev dynamicDistinctPalSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (dynamicDistinctPalStepFn (α := α)) (dynamicDistinctPalValid (α := α))

/-- Incremental operations for online distinct-palindrome construction (`Corollary 6`). -/
inductive IncrDistinctPalOp (α : Type)
  /-- Insert fresh leaf `u ++ [c]` under existing node `u`. -/
  | insertLeaf (u : List α) (c : α)
  /-- Query `T.distinctPalindromes`. -/
  | queryDistinctPals

/-- Embed `IncrDistinctPalOp` into `DynamicDistinctPalOp`. -/
abbrev IncrDistinctPalOp.toFull {α : Type} : IncrDistinctPalOp α → DynamicDistinctPalOp α
  | .insertLeaf u c => .insertLeaf u c
  | .queryDistinctPals => .queryDistinctPals

/-- Result type for `IncrDistinctPalOp`. -/
abbrev IncrDistinctPalOp.Result (α : Type) (o : IncrDistinctPalOp α) : Type := o.toFull.Result α

/-- Abstract `StateTransitionSpec` for incremental online distinct palindromes (`Corollary 6`). -/
abbrev incrDistinctPalSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn
    (fun T (o : IncrDistinctPalOp α) ↦ dynamicDistinctPalStepFn T o.toFull)
    (fun T (o : IncrDistinctPalOp α) ↦ dynamicDistinctPalValid T o.toFull)

/-- Lower specification for Corollary 7: dynamic suffix tree + dynamic maximal-palindrome AP
groups + `O(1)` set store holding `T.distinctPalindromes`. -/
abbrev DPalSTLowerSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  withStoreSpec (pairSpec (dynamicSuffixTreeSpec α) (dynamicMaxPalLpsSpec α))
    Unit (Finset (List α))

/-- Lower specification for Corollary 6: incremental suffix tree + incremental maximal-palindrome
AP groups + `O(1)` set store holding `T.distinctPalindromes`. -/
abbrev DPalSTIncrLowerSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  withStoreSpec (pairSpec (incrSuffixTreeSpec α) (incrMaxPalLpsSpec α))
    Unit (Finset (List α))

/-- Initial lower state for `DPalSTLowerSpec α` representing `Trie.rootOnly`. -/
@[expose] def dpalSTLowerInit (α : Type) [DecidableEq α] : (DPalSTLowerSpec α).State :=
  ((Trie.rootOnly, Trie.rootOnly), fun _ ↦ {[]})

variable {α : Type} [DecidableEq α]

/-- Representation invariant coupling `T : Trie α` with `(T_st, T_mp, store)`: both component tries
equal `T`, and `store () = T.distinctPalindromes`. -/
@[expose] def DPalSTRep (T : Trie α) (e : (DPalSTLowerSpec α).State) : Prop :=
  e.1.1 = T ∧ e.1.2 = T ∧ e.2 () = T.distinctPalindromes

/-- Space bound for `DPalSTRep`: the stored distinct-palindrome set has cardinality `≤ N + 1`
(Lemma 4), while the suffix tree and maximal-palindrome structures each occupy `O(N)` space. -/
theorem DPalSTRep.distinctPalindromes_card_le {T : Trie α} {e : (DPalSTLowerSpec α).State}
    (hr : DPalSTRep T e) :
    (e.2 ()).card ≤ T.numEdges + 1 := by
  rw [hr.2.2]
  exact T.card_distinctPalindromes_le

/-- `dpalSTLowerInit` satisfies `DPalSTRep Trie.rootOnly`. -/
theorem dpalSTRep_init : DPalSTRep (Trie.rootOnly (α := α)) (dpalSTLowerInit α) := by
  refine ⟨rfl, rfl, ?_⟩
  ext p
  simp only [dpalSTLowerInit, Finset.mem_singleton, Trie.mem_distinctPalindromes_iff_suffix,
    Trie.rootOnly_nodes]
  constructor
  · rintro rfl; exact ⟨List.Palindrome.nil, [], rfl, List.nil_suffix⟩
  · rintro ⟨_, _, rfl, hsuf⟩; exact List.suffix_nil.mp hsuf

/-- Dynamic reduction methods implementing Corollary 7 (`main.tex:1163-1176`, `1302-1308`). -/
@[expose] def dpalSTDynamicMethods :
    (o : DynamicDistinctPalOp α) → (DPalSTLowerSpec α).Client (o.Result α)
  | .insertLeaf u c =>
    .liftBind (.inl (.inl (.insertLeaf u c))) fun _ ↦
      .liftBind (.inl (.inr (.insertLeaf u c))) fun _ ↦
        .liftBind (.inl (.inr (.queryLpsAtLeaf (u ++ [c])))) fun P ↦
          .liftBind (.inl (.inl (.queryParent (backwardStr (u ++ [c]))))) fun op ↦
            .liftBind (.inr (.get ())) fun pals ↦
              if (op.getD []).length < P.length then
                (DPalSTLowerSpec α).call (.inr (.set () (insert P pals)))
              else .pure ()
  | .deleteLeaf v =>
    .liftBind (.inl (.inr (.queryLpsAtLeaf v))) fun P ↦
      .liftBind (.inl (.inl (.queryParent (backwardStr v)))) fun op ↦
        .liftBind (.inl (.inl (.deleteLeaf v))) fun _ ↦
          .liftBind (.inl (.inr (.deleteLeaf v))) fun _ ↦
            .liftBind (.inr (.get ())) fun pals ↦
              if (op.getD []).length < P.length then
                (DPalSTLowerSpec α).call (.inr (.set () (pals.erase P)))
              else .pure ()
  | .queryDistinctPals =>
    (DPalSTLowerSpec α).call (.inr (.get ()))

/-- Incremental reduction methods implementing Corollary 6 (`main.tex:1163-1186`). -/
@[expose] def dpalSTIncrMethods :
    (o : IncrDistinctPalOp α) → (DPalSTIncrLowerSpec α).Client (o.Result α)
  | .insertLeaf u c =>
    .liftBind (.inl (.inl (.insertLeaf u c))) fun _ ↦
      .liftBind (.inl (.inr (.insertLeaf u c))) fun _ ↦
        .liftBind (.inl (.inr (.queryLpsAtLeaf (u ++ [c])))) fun P ↦
          .liftBind (.inl (.inl (.queryParent (backwardStr (u ++ [c]))))) fun op ↦
            .liftBind (.inr (.get ())) fun pals ↦
              if (op.getD []).length < P.length then
                (DPalSTIncrLowerSpec α).call (.inr (.set () (insert P pals)))
              else .pure ()
  | .queryDistinctPals =>
    (DPalSTIncrLowerSpec α).call (.inr (.get ()))

/-- Helper: `u ++ [c]` is a leaf of `T.insertLeaf u c hu` when `u ++ [c] ∉ T.nodes`. -/
private theorem isLeaf_insertLeaf_fresh {T : Trie α} {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) :
    (T.insertLeaf u c hu).IsLeaf (u ++ [c]) := by
  refine ⟨Finset.mem_insert_self _ _, by simp, fun d hd ↦ ?_⟩
  rcases Finset.mem_insert.mp hd with heq | hdT
  · have := congrArg List.length heq; simp at this
  · exact hfresh (T.prefix_closed (List.prefix_append (u ++ [c]) [d]) hdT)

private theorem spec_vh_liftBind {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {β : Type} {s s' : E.State} {o : E.Op} {r : E.Result o} {k : E.Result o → E.Client β}
    (hstep : E.stepFn s o = (s', r)) :
    E.ValidHistory s (E.clientHistory s (.liftBind o k)) ↔
      E.valid s o ∧ E.ValidHistory s' (E.clientHistory s' (k r)) := by
  simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient, hstep,
    StateTransitionSpec.ValidHistory]

private theorem spec_st_liftBind {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {β : Type} {s s' : E.State} {o : E.Op} {r : E.Result o} {k : E.Result o → E.Client β}
    (hstep : E.stepFn s o = (s', r)) :
    E.clientState s (.liftBind o k) = E.clientState s' (k r) := by
  simp only [StateTransitionSpec.clientState, StateTransitionSpec.runClient, hstep]

private theorem spec_st_call {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {s s' : E.State} {o : E.Op} {r : E.Result o} (hstep : E.stepFn s o = (s', r)) :
    E.clientState s (E.call o) = s' := by
  change (E.stepFn s o).1 = s'
  rw [hstep]

private theorem spec_cost_liftBind {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {β : Type} (ch : E.State → E.Op → ℕ)
    {s s' : E.State} {o : E.Op} {r : E.Result o} {k : E.Result o → E.Client β}
    (hstep : E.stepFn s o = (s', r)) :
    E.totalCost ch s (E.clientHistory s (.liftBind o k)) =
      ch s o + E.totalCost ch s' (E.clientHistory s' (k r)) := by
  simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient, hstep,
    StateTransitionSpec.totalCost]

private theorem spec_cost_call {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    (ch : E.State → E.Op → ℕ) (s : E.State) (o : E.Op) :
    E.totalCost ch s (E.clientHistory s (E.call o)) = ch s o := by
  simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
    StateTransitionSpec.totalCost, Nat.add_zero]

private theorem dpal_step_st_ins {T T2 : Trie α} {store : Unit → Finset (List α)}
    {u : List α} {c : α} (hu : u ∈ T.nodes) :
    (DPalSTLowerSpec α).stepFn ((T, T2), store) (.inl (.inl (.insertLeaf u c))) =
      (((T.insertLeaf u c hu, T2), store), ()) := by
  change ((((dynamicSuffixTreeStepFn T (.insertLeaf u c)).1, T2), store),
    (dynamicSuffixTreeStepFn T (.insertLeaf u c)).2) = _
  rw [dynamicSuffixTreeStepFn_insertLeaf, dite_eq_left hu]

private theorem dpal_step_st_del {T T2 : Trie α} {store : Unit → Finset (List α)}
    {v : List α} (hv : T.IsLeaf v) :
    (DPalSTLowerSpec α).stepFn ((T, T2), store) (.inl (.inl (.deleteLeaf v))) =
      (((T.deleteLeaf v hv, T2), store), ()) := by
  change ((((dynamicSuffixTreeStepFn T (.deleteLeaf v)).1, T2), store),
    (dynamicSuffixTreeStepFn T (.deleteLeaf v)).2) = _
  rw [dynamicSuffixTreeStepFn_deleteLeaf, dite_eq_left hv]

private theorem dpal_step_st_par (T1 T2 : Trie α) (store : Unit → Finset (List α))
    (x : List (Option α)) :
    (DPalSTLowerSpec α).stepFn ((T1, T2), store) (.inl (.inl (.queryParent x))) =
      (((T1, T2), store), T1.stParent x) := rfl

private theorem dpal_step_mp_ins {T1 T : Trie α} {store : Unit → Finset (List α)}
    {u : List α} {c : α} (hu : u ∈ T.nodes) :
    (DPalSTLowerSpec α).stepFn ((T1, T), store) (.inl (.inr (.insertLeaf u c))) =
      (((T1, T.insertLeaf u c hu), store), ()) := by
  change (((T1, (maxPalLpsStepFn T (.insertLeaf u c)).1), store),
    (maxPalLpsStepFn T (.insertLeaf u c)).2) = _
  simp only [maxPalLpsStepFn, hu, ↓reduceDIte]

private theorem dpal_step_mp_del {T1 T : Trie α} {store : Unit → Finset (List α)}
    {v : List α} (hv : T.IsLeaf v) :
    (DPalSTLowerSpec α).stepFn ((T1, T), store) (.inl (.inr (.deleteLeaf v))) =
      (((T1, T.deleteLeaf v hv), store), ()) := by
  change (((T1, (maxPalLpsStepFn T (.deleteLeaf v)).1), store),
    (maxPalLpsStepFn T (.deleteLeaf v)).2) = _
  simp only [maxPalLpsStepFn, hv, ↓reduceDIte]

private theorem dpal_step_mp_lps (T1 T2 : Trie α) (store : Unit → Finset (List α)) (v : List α) :
    (DPalSTLowerSpec α).stepFn ((T1, T2), store) (.inl (.inr (.queryLpsAtLeaf v))) =
      (((T1, T2), store), lps v) := rfl

private theorem dpal_step_get (T1 T2 : Trie α) (store : Unit → Finset (List α)) :
    (DPalSTLowerSpec α).stepFn ((T1, T2), store) (.inr (.get ())) =
      (((T1, T2), store), store ()) := rfl

private theorem dpal_step_set (T1 T2 : Trie α) (store : Unit → Finset (List α))
    (v : Finset (List α)) :
    (DPalSTLowerSpec α).stepFn ((T1, T2), store) (.inr (.set () v)) =
      (((T1, T2), Function.update store () v), ()) := rfl

private theorem dpalIncr_step_st_ins {T T2 : Trie α} {store : Unit → Finset (List α)}
    {u : List α} {c : α} (hu : u ∈ T.nodes) :
    (DPalSTIncrLowerSpec α).stepFn ((T, T2), store) (.inl (.inl (.insertLeaf u c))) =
      (((T.insertLeaf u c hu, T2), store), ()) := by
  change ((((dynamicSuffixTreeStepFn T (.insertLeaf u c)).1, T2), store),
    (dynamicSuffixTreeStepFn T (.insertLeaf u c)).2) = _
  rw [dynamicSuffixTreeStepFn_insertLeaf, dite_eq_left hu]

private theorem dpalIncr_step_st_par (T1 T2 : Trie α) (store : Unit → Finset (List α))
    (x : List (Option α)) :
    (DPalSTIncrLowerSpec α).stepFn ((T1, T2), store) (.inl (.inl (.queryParent x))) =
      (((T1, T2), store), T1.stParent x) := rfl

private theorem dpalIncr_step_mp_ins {T1 T : Trie α} {store : Unit → Finset (List α)}
    {u : List α} {c : α} (hu : u ∈ T.nodes) :
    (DPalSTIncrLowerSpec α).stepFn ((T1, T), store) (.inl (.inr (.insertLeaf u c))) =
      (((T1, T.insertLeaf u c hu), store), ()) := by
  change (((T1, (maxPalLpsStepFn T (.insertLeaf u c)).1), store),
    (maxPalLpsStepFn T (.insertLeaf u c)).2) = _
  simp only [maxPalLpsStepFn, hu, ↓reduceDIte]

private theorem dpalIncr_step_mp_lps (T1 T2 : Trie α) (store : Unit → Finset (List α))
    (v : List α) :
    (DPalSTIncrLowerSpec α).stepFn ((T1, T2), store) (.inl (.inr (.queryLpsAtLeaf v))) =
      (((T1, T2), store), lps v) := rfl

private theorem dpalIncr_step_get (T1 T2 : Trie α) (store : Unit → Finset (List α)) :
    (DPalSTIncrLowerSpec α).stepFn ((T1, T2), store) (.inr (.get ())) =
      (((T1, T2), store), store ()) := rfl

private theorem dpalIncr_step_set (T1 T2 : Trie α) (store : Unit → Finset (List α))
    (v : Finset (List α)) :
    (DPalSTIncrLowerSpec α).stepFn ((T1, T2), store) (.inr (.set () v)) =
      (((T1, T2), Function.update store () v), ()) := rfl

/-- **Corollary 7 (`cor:dist_pal_del`, `main.tex:1302-1308`) — Dynamic Semantic Module**:
reduces `dynamicDistinctPalSpec α` to `DPalSTLowerSpec α`. -/
@[expose] def dpalSTDynamicModule :
    Module (dynamicDistinctPalSpec α) (DPalSTLowerSpec α) :=
  Module.ofFn dpalSTDynamicMethods DPalSTRep
    (fun {T e} o hr hv ↦ by
      rcases e with ⟨⟨Tst, Tmp⟩, store⟩
      obtain ⟨h1, h2, hst⟩ :=
        (show Tst = T ∧ Tmp = T ∧ store () = T.distinctPalindromes from hr)
      subst Tst; subst Tmp
      cases o with
      | insertLeaf u c =>
        obtain ⟨hu, hfresh⟩ := hv
        have hleaf : (T.insertLeaf u c hu).IsLeaf (u ++ [c]) := isLeaf_insertLeaf_fresh hu hfresh
        have hbw : backwardStr (u ++ [c]) ∈ (T.insertLeaf u c hu).stNodes :=
          (T.insertLeaf u c hu).stLeaves_subset_stNodes
            (Finset.mem_image.mpr ⟨u ++ [c], Finset.mem_insert_self _ _, rfl⟩)
        dsimp only [dpalSTDynamicMethods]
        rw [spec_vh_liftBind (dpal_step_st_ins hu), spec_vh_liftBind (dpal_step_mp_ins hu),
          spec_vh_liftBind (dpal_step_mp_lps _ _ _ _),
          spec_vh_liftBind (dpal_step_st_par _ _ _ _),
          spec_vh_liftBind (dpal_step_get _ _ _)]
        refine ⟨⟨hu, hfresh⟩, ⟨hu, hfresh⟩, hleaf, hbw, trivial, ?_⟩
        split_ifs
        · exact ⟨trivial, trivial⟩
        · exact trivial
      | deleteLeaf v =>
        have hv' : T.IsLeaf v := hv
        have hbw : backwardStr v ∈ T.stNodes :=
          T.stLeaves_subset_stNodes (Finset.mem_image.mpr ⟨v, hv'.1, rfl⟩)
        dsimp only [dpalSTDynamicMethods]
        rw [spec_vh_liftBind (dpal_step_mp_lps _ _ _ _),
          spec_vh_liftBind (dpal_step_st_par _ _ _ _),
          spec_vh_liftBind (dpal_step_st_del hv'), spec_vh_liftBind (dpal_step_mp_del hv'),
          spec_vh_liftBind (dpal_step_get _ _ _)]
        refine ⟨hv', hbw, hv', hv', trivial, ?_⟩
        split_ifs
        · exact ⟨trivial, trivial⟩
        · exact trivial
      | queryDistinctPals =>
        exact ⟨trivial, trivial⟩)
    (fun {T e} o hr hv ↦ by
      rcases e with ⟨⟨Tst, Tmp⟩, store⟩
      obtain ⟨h1, h2, hst⟩ :=
        (show Tst = T ∧ Tmp = T ∧ store () = T.distinctPalindromes from hr)
      subst Tst; subst Tmp
      cases o with
      | insertLeaf u c =>
        obtain ⟨hu, hfresh⟩ := hv
        refine ⟨Subsingleton.elim _ _, ?_⟩
        dsimp only [dpalSTDynamicMethods]
        rw [spec_st_liftBind (dpal_step_st_ins hu), spec_st_liftBind (dpal_step_mp_ins hu),
          spec_st_liftBind (dpal_step_mp_lps _ _ _ _),
          spec_st_liftBind (dpal_step_st_par _ _ _ _),
          spec_st_liftBind (dpal_step_get _ _ _)]
        change DPalSTRep (dynamicDistinctPalStepFn T (.insertLeaf u c)).1 _
        simp only [dynamicDistinctPalStepFn, hu, ↓reduceDIte]
        by_cases hlt : (((T.insertLeaf u c hu).stParent (backwardStr (u ++ [c]))).getD []).length <
            (lps (u ++ [c])).length
        · rw [ite_eq_left hlt, spec_st_call (dpal_step_set _ _ _ _)]
          refine ⟨rfl, rfl, ?_⟩
          dsimp only
          rw [Function.update_self, hst, T.distinctPalindromes_insertLeaf hu]
          rfl
        · rw [ite_eq_right hlt]
          have hmem : lps (u ++ [c]) ∈ T.distinctPalindromes := by
            by_contra hnot
            exact hlt ((T.lps_not_mem_iff_stParent_length_lt hu hfresh).mp hnot)
          refine ⟨rfl, rfl, ?_⟩
          change store () = _
          rw [hst, T.distinctPalindromes_insertLeaf hu, Finset.insert_eq_of_mem hmem]
      | deleteLeaf v =>
        have hv' : T.IsLeaf v := hv
        refine ⟨Subsingleton.elim _ _, ?_⟩
        dsimp only [dpalSTDynamicMethods]
        rw [spec_st_liftBind (dpal_step_mp_lps _ _ _ _),
          spec_st_liftBind (dpal_step_st_par _ _ _ _),
          spec_st_liftBind (dpal_step_st_del hv'), spec_st_liftBind (dpal_step_mp_del hv'),
          spec_st_liftBind (dpal_step_get _ _ _)]
        change DPalSTRep (dynamicDistinctPalStepFn T (.deleteLeaf v)).1 _
        simp only [dynamicDistinctPalStepFn, hv', ↓reduceDIte]
        by_cases hlt : ((T.stParent (backwardStr v)).getD []).length < (lps v).length
        · rw [ite_eq_left hlt, spec_st_call (dpal_step_set _ _ _ _)]
          refine ⟨rfl, rfl, ?_⟩
          dsimp only
          rw [Function.update_self, hst, T.distinctPalindromes_deleteLeaf_eq_ite hv',
            ite_eq_left hlt]
        · rw [ite_eq_right hlt]
          refine ⟨rfl, rfl, ?_⟩
          change store () = _
          rw [hst, T.distinctPalindromes_deleteLeaf_eq_ite hv', ite_eq_right hlt]
      | queryDistinctPals =>
        exact ⟨hst, rfl, rfl, hst⟩)

/-- **Corollary 6 (`cor:dist_pal`, `main.tex:1184-1186`) — Incremental Semantic Module**:
reduces `incrDistinctPalSpec α` to `DPalSTIncrLowerSpec α`. -/
@[expose] def dpalSTIncrModule :
    Module (incrDistinctPalSpec α) (DPalSTIncrLowerSpec α) :=
  Module.ofFn dpalSTIncrMethods DPalSTRep
    (fun {T e} o hr hv ↦ by
      rcases e with ⟨⟨Tst, Tmp⟩, store⟩
      obtain ⟨h1, h2, hst⟩ :=
        (show Tst = T ∧ Tmp = T ∧ store () = T.distinctPalindromes from hr)
      subst Tst; subst Tmp
      cases o with
      | insertLeaf u c =>
        obtain ⟨hu, hfresh⟩ := hv
        have hleaf : (T.insertLeaf u c hu).IsLeaf (u ++ [c]) := isLeaf_insertLeaf_fresh hu hfresh
        have hbw : backwardStr (u ++ [c]) ∈ (T.insertLeaf u c hu).stNodes :=
          (T.insertLeaf u c hu).stLeaves_subset_stNodes
            (Finset.mem_image.mpr ⟨u ++ [c], Finset.mem_insert_self _ _, rfl⟩)
        dsimp only [dpalSTIncrMethods]
        rw [spec_vh_liftBind (dpalIncr_step_st_ins hu),
          spec_vh_liftBind (dpalIncr_step_mp_ins hu),
          spec_vh_liftBind (dpalIncr_step_mp_lps _ _ _ _),
          spec_vh_liftBind (dpalIncr_step_st_par _ _ _ _),
          spec_vh_liftBind (dpalIncr_step_get _ _ _)]
        refine ⟨⟨hu, hfresh⟩, ⟨hu, hfresh⟩, hleaf, hbw, trivial, ?_⟩
        by_cases hlt : (((T.insertLeaf u c hu).stParent (backwardStr (u ++ [c]))).getD []).length <
            (lps (u ++ [c])).length
        · rw [ite_eq_left hlt]; exact ⟨trivial, trivial⟩
        · rw [ite_eq_right hlt]; exact trivial
      | queryDistinctPals =>
        exact ⟨trivial, trivial⟩)
    (fun {T e} o hr hv ↦ by
      rcases e with ⟨⟨Tst, Tmp⟩, store⟩
      obtain ⟨h1, h2, hst⟩ :=
        (show Tst = T ∧ Tmp = T ∧ store () = T.distinctPalindromes from hr)
      subst Tst; subst Tmp
      cases o with
      | insertLeaf u c =>
        obtain ⟨hu, hfresh⟩ := hv
        refine ⟨Subsingleton.elim _ _, ?_⟩
        dsimp only [dpalSTIncrMethods]
        rw [spec_st_liftBind (dpalIncr_step_st_ins hu),
          spec_st_liftBind (dpalIncr_step_mp_ins hu),
          spec_st_liftBind (dpalIncr_step_mp_lps _ _ _ _),
          spec_st_liftBind (dpalIncr_step_st_par _ _ _ _),
          spec_st_liftBind (dpalIncr_step_get _ _ _)]
        change DPalSTRep (dynamicDistinctPalStepFn T (.insertLeaf u c)).1 _
        simp only [dynamicDistinctPalStepFn, hu, ↓reduceDIte]
        by_cases hlt : (((T.insertLeaf u c hu).stParent (backwardStr (u ++ [c]))).getD []).length <
            (lps (u ++ [c])).length
        · rw [ite_eq_left hlt, spec_st_call (dpalIncr_step_set _ _ _ _)]
          refine ⟨rfl, rfl, ?_⟩
          dsimp only
          rw [Function.update_self, hst, T.distinctPalindromes_insertLeaf hu]
          rfl
        · rw [ite_eq_right hlt]
          have hmem : lps (u ++ [c]) ∈ T.distinctPalindromes := by
            by_contra hnot
            exact hlt ((T.lps_not_mem_iff_stParent_length_lt hu hfresh).mp hnot)
          refine ⟨rfl, rfl, ?_⟩
          change store () = _
          rw [hst, T.distinctPalindromes_insertLeaf hu, Finset.insert_eq_of_mem hmem]
      | queryDistinctPals =>
        exact ⟨hst, rfl, rfl, hst⟩)

/-- **Repaired Corollary 7 (`cor:dist_pal_del`, `main.tex:1302-1308`)**:
combining Theorem 6 (`stDynamicModule`) with Section 3's `maxPalLpsImpl` maintains
`T.distinctPalindromes` under leaf insertions and deletions in worst-case time
`≤ 20 * cpCost (8 * (N + 1) + 47) + 8 * lcaCost (2 * (N + 1) + 47) + 8 * dictCost +
  48 * Nat.log 2 (h + 2) + 116` (`= O(CP(N, σ) + log h)`) and `O(N)` space. -/
theorem cor_dist_pal_del_repaired
    {C_cp τ_cp C_lca τ_lca C_ed τ_ed : Type}
    {exec_cp : Execution (coloredPredecessorSpec (EulerTok (List (Option α))) α) C_cp τ_cp}
    {exec_lca : Execution (dynamicLCASpec (List (Option α))) C_lca τ_lca}
    {exec_ed : Execution (edgeDictSpec (List (Option α)) α) C_ed τ_ed}
    (R_cp : StateTransitionImpl (coloredPredecessorSpec (EulerTok (List (Option α))) α) exec_cp)
    (R_lca : StateTransitionImpl (dynamicLCASpec (List (Option α))) exec_lca)
    (R_ed : StateTransitionImpl (edgeDictSpec (List (Option α)) α) exec_ed)
    {w_cp : τ_cp → ℕ}
    {ch_cp : ColoredListState (EulerTok (List (Option α))) α →
      ColoredPredOp (EulerTok (List (Option α))) α → ℕ}
    {w_lca : τ_lca → ℕ}
    {ch_lca : RootedTree (List (Option α)) → DynamicLCAOp (List (Option α)) → ℕ}
    {w_ed : τ_ed → ℕ}
    {ch_ed : (List (Option α) → α → Option (List (Option α))) →
      EdgeDictOp (List (Option α)) α → ℕ}
    (B_cp : Bound R_cp w_cp ch_cp) (B_lca : Bound R_lca w_lca ch_lca)
    (B_ed : Bound R_ed w_ed ch_ed)
    (cpCost lcaCost : ℕ → ℕ) (hmono_cp : Monotone cpCost) (hmono_lca : Monotone lcaCost)
    (dictCost : ℕ)
    (hcp : ∀ s o, ch_cp s o ≤ cpCost s.totalSize)
    (hlca : ∀ t o, ch_lca t o ≤ lcaCost t.nodes.card)
    (hed : ∀ d o, ch_ed d o ≤ dictCost) :
    Bound ((dpalSTDynamicModule (α := α)).realize
        (withStoreImpl
          (pairImpl
            ((stDynamicModule (α := α)).realize
              (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α)))
            (maxPalLpsImpl (α := α)))
          Unit (Finset (List α))))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim
            (total fun t' ↦ match t' with
              | .inl tr' => Sum.elim (Sum.elim w_cp w_lca) w_ed tr'
              | .inr () => 1)
            id tr
        | .inr () => 1)
      (fun T _ ↦
        20 * cpCost (8 * (T.nodes.card + 1) + 47) +
        8 * lcaCost (2 * (T.nodes.card + 1) + 47) +
        8 * dictCost +
        48 * Nat.log 2 (T.height + 2) + 116) := by
  intro T c o a c' tr hr hv he
  have hBst : Bound ((stDynamicModule (α := α)).realize
      (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α))) _ _ :=
    thm_strie_del R_cp R_lca R_ed B_cp B_lca B_ed cpCost lcaCost hmono_cp hmono_lca
      dictCost hcp hlca hed
  have hle_out := (dpalSTDynamicModule (α := α)).bound
    (withStoreImpl
      (pairImpl
        ((stDynamicModule (α := α)).realize
          (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α)))
        (maxPalLpsImpl (α := α)))
      Unit (Finset (List α)))
    (withStore_bound (pair_bound hBst (maxPalLpsImpl_bound (α := α))) Unit (Finset (List α)))
    (fun T _ ↦
      20 * cpCost (8 * (T.nodes.card + 1) + 47) +
      8 * lcaCost (2 * (T.nodes.card + 1) + 47) +
      8 * dictCost +
      48 * Nat.log 2 (T.height + 2) + 116)
    (fun {T e} o hr hv ↦ by
      rcases e with ⟨⟨Tst, Tmp⟩, store⟩
      dsimp only [dpalSTDynamicModule, Module.ofFn, DPalSTRep] at hr
      obtain ⟨h1, h2, hst⟩ := hr
      subst Tst; subst Tmp
      cases o with
      | insertLeaf u c =>
        obtain ⟨hu, hfresh⟩ := hv
        have hcard : (T.insertLeaf u c hu).nodes.card ≤ T.nodes.card + 1 :=
          Finset.card_insert_le _ _
        have hht : (T.insertLeaf u c hu).height ≤ T.height + 1 := T.height_insertLeaf_le hu
        have hcp1 : cpCost (8 * T.nodes.card + 47) ≤ cpCost (8 * (T.nodes.card + 1) + 47) :=
          hmono_cp (by omega)
        have hcp2 : cpCost (8 * (T.insertLeaf u c hu).nodes.card + 47) ≤
            cpCost (8 * (T.nodes.card + 1) + 47) := hmono_cp (by omega)
        have hlca1 : lcaCost (2 * T.nodes.card + 47) ≤ lcaCost (2 * (T.nodes.card + 1) + 47) :=
          hmono_lca (by omega)
        have hlca2 : lcaCost (2 * (T.insertLeaf u c hu).nodes.card + 47) ≤
            lcaCost (2 * (T.nodes.card + 1) + 47) := hmono_lca (by omega)
        have hlog1 : Nat.log 2 (T.height + 1) ≤ Nat.log 2 (T.height + 2) :=
          Nat.log_mono_right (by omega)
        have hlog2 : Nat.log 2 ((T.insertLeaf u c hu).height + 1) ≤
            Nat.log 2 (T.height + 2) := Nat.log_mono_right (by omega)
        change (DPalSTLowerSpec α).totalCost _ ((T, T), store)
          ((DPalSTLowerSpec α).clientHistory ((T, T), store)
            (dpalSTDynamicMethods (.insertLeaf u c))) ≤ _
        dsimp only [dpalSTDynamicMethods]
        rw [spec_cost_liftBind _ (dpal_step_st_ins hu), spec_cost_liftBind _ (dpal_step_mp_ins hu),
          spec_cost_liftBind _ (dpal_step_mp_lps _ _ _ _),
          spec_cost_liftBind _ (dpal_step_st_par _ _ _ _),
          spec_cost_liftBind _ (dpal_step_get _ _ _)]
        split_ifs
        · rw [spec_cost_call]; dsimp only; omega
        · change _ + (_ + (_ + (_ + (_ + 0)))) ≤ _; dsimp only; omega
      | deleteLeaf v =>
        have hv' : T.IsLeaf v := hv
        have hcp1 : cpCost (8 * T.nodes.card + 47) ≤ cpCost (8 * (T.nodes.card + 1) + 47) :=
          hmono_cp (by omega)
        have hlca1 : lcaCost (2 * T.nodes.card + 47) ≤ lcaCost (2 * (T.nodes.card + 1) + 47) :=
          hmono_lca (by omega)
        have hlog1 : Nat.log 2 (T.height + 1) ≤ Nat.log 2 (T.height + 2) :=
          Nat.log_mono_right (by omega)
        change (DPalSTLowerSpec α).totalCost _ ((T, T), store)
          ((DPalSTLowerSpec α).clientHistory ((T, T), store)
            (dpalSTDynamicMethods (.deleteLeaf v))) ≤ _
        dsimp only [dpalSTDynamicMethods]
        rw [spec_cost_liftBind _ (dpal_step_mp_lps _ _ _ _),
          spec_cost_liftBind _ (dpal_step_st_par _ _ _ _),
          spec_cost_liftBind _ (dpal_step_st_del hv'), spec_cost_liftBind _ (dpal_step_mp_del hv'),
          spec_cost_liftBind _ (dpal_step_get _ _ _)]
        split_ifs
        · rw [spec_cost_call]; dsimp only; omega
        · change _ + (_ + (_ + (_ + (_ + 0)))) ≤ _; dsimp only; omega
      | queryDistinctPals =>
        change (DPalSTLowerSpec α).totalCost _ ((T, T), store)
          ((DPalSTLowerSpec α).clientHistory ((T, T), store)
            (dpalSTDynamicMethods .queryDistinctPals)) ≤ _
        simp only [dpalSTDynamicMethods, StateTransitionSpec.clientHistory,
          StateTransitionSpec.runClient, StateTransitionSpec.call,
          StateTransitionSpec.totalCost]
        omega) hr hv he
  refine le_trans (le_of_eq ?_) hle_out
  congr 1; funext t; rcases t with tr | ⟨⟩
  · cases tr <;> rfl
  · rfl

/-- **Repaired Corollary 6 (`cor:dist_pal`, `main.tex:1184-1186`) — Per-Operation Bound**:
combining Theorem 5 (`stIncrModule`) with `incrMaxPalLpsImpl` computes all distinct palindromes
online in `≤ 20 * cpIncrCost (8 * (N + 1) + 47) + 8 * lcaCost (2 * (N + 1) + 47) + 8 * dictCost +
  48 * Nat.log 2 (h + 2) + 116` (`= O(CP_incr(N, σ) + log h)`) per operation and `O(N)` space. -/
theorem cor_dist_pal_repaired
    {C_cp τ_cp C_lca τ_lca C_ed τ_ed : Type}
    {exec_cp : Execution (incrColoredPredecessorSpec (EulerTok (List (Option α))) α) C_cp τ_cp}
    {exec_lca : Execution (incrDynamicLCASpec (List (Option α))) C_lca τ_lca}
    {exec_ed : Execution (incrEdgeDictSpec (List (Option α)) α) C_ed τ_ed}
    (R_cp : StateTransitionImpl (incrColoredPredecessorSpec (EulerTok (List (Option α))) α) exec_cp)
    (R_lca : StateTransitionImpl (incrDynamicLCASpec (List (Option α))) exec_lca)
    (R_ed : StateTransitionImpl (incrEdgeDictSpec (List (Option α)) α) exec_ed)
    {w_cp : τ_cp → ℕ}
    {ch_cp : ColoredListState (EulerTok (List (Option α))) α →
      IncrColoredPredOp (EulerTok (List (Option α))) α → ℕ}
    {w_lca : τ_lca → ℕ}
    {ch_lca : RootedTree (List (Option α)) → IncrDynamicLCAOp (List (Option α)) → ℕ}
    {w_ed : τ_ed → ℕ}
    {ch_ed : (List (Option α) → α → Option (List (Option α))) →
      IncrEdgeDictOp (List (Option α)) α → ℕ}
    (B_cp : Bound R_cp w_cp ch_cp) (B_lca : Bound R_lca w_lca ch_lca)
    (B_ed : Bound R_ed w_ed ch_ed)
    (cpIncrCost lcaCost : ℕ → ℕ) (hmono_cp : Monotone cpIncrCost) (hmono_lca : Monotone lcaCost)
    (dictCost : ℕ)
    (hcp : ∀ s o, ch_cp s o ≤ cpIncrCost s.totalSize)
    (hlca : ∀ t o, ch_lca t o ≤ lcaCost t.nodes.card)
    (hed : ∀ d o, ch_ed d o ≤ dictCost) :
    Bound ((dpalSTIncrModule (α := α)).realize
        (withStoreImpl
          (pairImpl
            ((stIncrModule (α := α)).realize
              (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α)))
            (incrMaxPalLpsImpl (α := α)))
          Unit (Finset (List α))))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim
            (total fun t' ↦ match t' with
              | .inl tr' => Sum.elim (Sum.elim w_cp w_lca) w_ed tr'
              | .inr () => 1)
            id tr
        | .inr () => 1)
      (fun T _ ↦
        20 * cpIncrCost (8 * (T.nodes.card + 1) + 47) +
        8 * lcaCost (2 * (T.nodes.card + 1) + 47) +
        8 * dictCost +
        48 * Nat.log 2 (T.height + 2) + 116) := by
  intro T c o a c' tr hr hv he
  have hBst : Bound ((stIncrModule (α := α)).realize
      (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α))) _ _ :=
    thm_strie R_cp R_lca R_ed B_cp B_lca B_ed cpIncrCost lcaCost hmono_cp hmono_lca
      dictCost hcp hlca hed
  have hle_out := (dpalSTIncrModule (α := α)).bound
    (withStoreImpl
      (pairImpl
        ((stIncrModule (α := α)).realize
          (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α)))
        (incrMaxPalLpsImpl (α := α)))
      Unit (Finset (List α)))
    (withStore_bound (pair_bound hBst (incrMaxPalLpsImpl_bound (α := α))) Unit (Finset (List α)))
    (fun T _ ↦
      20 * cpIncrCost (8 * (T.nodes.card + 1) + 47) +
      8 * lcaCost (2 * (T.nodes.card + 1) + 47) +
      8 * dictCost +
      48 * Nat.log 2 (T.height + 2) + 116)
    (fun {T e} o hr hv ↦ by
      rcases e with ⟨⟨Tst, Tmp⟩, store⟩
      dsimp only [dpalSTIncrModule, Module.ofFn, DPalSTRep] at hr
      obtain ⟨h1, h2, hst⟩ := hr
      subst Tst; subst Tmp
      cases o with
      | insertLeaf u c =>
        obtain ⟨hu, hfresh⟩ := hv
        have hcard : (T.insertLeaf u c hu).nodes.card ≤ T.nodes.card + 1 :=
          Finset.card_insert_le _ _
        have hht : (T.insertLeaf u c hu).height ≤ T.height + 1 := T.height_insertLeaf_le hu
        have hcp1 : cpIncrCost (8 * T.nodes.card + 47) ≤
            cpIncrCost (8 * (T.nodes.card + 1) + 47) := hmono_cp (by omega)
        have hcp2 : cpIncrCost (8 * (T.insertLeaf u c hu).nodes.card + 47) ≤
            cpIncrCost (8 * (T.nodes.card + 1) + 47) := hmono_cp (by omega)
        have hlca1 : lcaCost (2 * T.nodes.card + 47) ≤ lcaCost (2 * (T.nodes.card + 1) + 47) :=
          hmono_lca (by omega)
        have hlca2 : lcaCost (2 * (T.insertLeaf u c hu).nodes.card + 47) ≤
            lcaCost (2 * (T.nodes.card + 1) + 47) := hmono_lca (by omega)
        have hlog1 : Nat.log 2 (T.height + 1) ≤ Nat.log 2 (T.height + 2) :=
          Nat.log_mono_right (by omega)
        have hlog2 : Nat.log 2 ((T.insertLeaf u c hu).height + 1) ≤
            Nat.log 2 (T.height + 2) := Nat.log_mono_right (by omega)
        change (DPalSTIncrLowerSpec α).totalCost _ ((T, T), store)
          ((DPalSTIncrLowerSpec α).clientHistory ((T, T), store)
            (dpalSTIncrMethods (.insertLeaf u c))) ≤ _
        dsimp only [dpalSTIncrMethods]
        rw [spec_cost_liftBind _ (dpalIncr_step_st_ins hu),
          spec_cost_liftBind _ (dpalIncr_step_mp_ins hu),
          spec_cost_liftBind _ (dpalIncr_step_mp_lps _ _ _ _),
          spec_cost_liftBind _ (dpalIncr_step_st_par _ _ _ _),
          spec_cost_liftBind _ (dpalIncr_step_get _ _ _)]
        by_cases hlt : (((T.insertLeaf u c hu).stParent (backwardStr (u ++ [c]))).getD []).length <
            (lps (u ++ [c])).length
        · rw [ite_eq_left hlt, spec_cost_call]; dsimp only; omega
        · rw [ite_eq_right hlt]; change _ + (_ + (_ + (_ + (_ + 0)))) ≤ _; dsimp only; omega
      | queryDistinctPals =>
        change (DPalSTIncrLowerSpec α).totalCost _ ((T, T), store)
          ((DPalSTIncrLowerSpec α).clientHistory ((T, T), store)
            (dpalSTIncrMethods .queryDistinctPals)) ≤ _
        simp only [dpalSTIncrMethods, StateTransitionSpec.clientHistory,
          StateTransitionSpec.runClient, StateTransitionSpec.call,
          StateTransitionSpec.totalCost]
        omega) hr hv he
  refine le_trans (le_of_eq ?_) hle_out
  congr 1; funext t; rcases t with tr | ⟨⟩
  · cases tr <;> rfl
  · rfl

/-- **Repaired Corollary 6 (`cor:dist_pal`, `main.tex:1184-1186`) — Cumulative Adaptive Client
Bound**: executing any valid adaptive incremental client `p` of `k` operations starting from
`Trie.rootOnly` whose intermediate tries have height `≤ h` computes all distinct palindromes in
total time `O(k * (CP_incr(k, σ) + log h))` and `O(k)` space. -/
theorem cor_dist_pal_total_repaired
    {C_cp τ_cp C_lca τ_lca C_ed τ_ed β : Type}
    {exec_cp : Execution (incrColoredPredecessorSpec (EulerTok (List (Option α))) α) C_cp τ_cp}
    {exec_lca : Execution (incrDynamicLCASpec (List (Option α))) C_lca τ_lca}
    {exec_ed : Execution (incrEdgeDictSpec (List (Option α)) α) C_ed τ_ed}
    (R_cp : StateTransitionImpl (incrColoredPredecessorSpec (EulerTok (List (Option α))) α) exec_cp)
    (R_lca : StateTransitionImpl (incrDynamicLCASpec (List (Option α))) exec_lca)
    (R_ed : StateTransitionImpl (incrEdgeDictSpec (List (Option α)) α) exec_ed)
    {w_cp : τ_cp → ℕ}
    {ch_cp : ColoredListState (EulerTok (List (Option α))) α →
      IncrColoredPredOp (EulerTok (List (Option α))) α → ℕ}
    {w_lca : τ_lca → ℕ}
    {ch_lca : RootedTree (List (Option α)) → IncrDynamicLCAOp (List (Option α)) → ℕ}
    {w_ed : τ_ed → ℕ}
    {ch_ed : (List (Option α) → α → Option (List (Option α))) →
      IncrEdgeDictOp (List (Option α)) α → ℕ}
    (B_cp : Bound R_cp w_cp ch_cp) (B_lca : Bound R_lca w_lca ch_lca)
    (B_ed : Bound R_ed w_ed ch_ed)
    (cpIncrCost lcaCost : ℕ → ℕ) (hmono_cp : Monotone cpIncrCost) (hmono_lca : Monotone lcaCost)
    (dictCost : ℕ)
    (hcp : ∀ s o, ch_cp s o ≤ cpIncrCost s.totalSize)
    (hlca : ∀ t o, ch_lca t o ≤ lcaCost t.nodes.card)
    (hed : ∀ d o, ch_ed d o ≤ dictCost)
    (p : (incrDistinctPalSpec α).Client β) (h : ℕ)
    {c c' : ((((C_cp × C_lca) × C_ed) × (STMetaKey α → STMetaVal α)) × MaxPalState α) ×
      (Unit → Finset (List α))}
    {a : β} {ts}
    (hr : ((dpalSTIncrModule (α := α)).realize
      (withStoreImpl
        (pairImpl
          ((stIncrModule (α := α)).realize
            (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α)))
          (incrMaxPalLpsImpl (α := α)))
        Unit (Finset (List α)))).rep Trie.rootOnly c)
    (hv : (incrDistinctPalSpec α).ValidHistory Trie.rootOnly
      ((incrDistinctPalSpec α).clientHistory Trie.rootOnly p))
    (hheight : ∀ st ∈ (incrDistinctPalSpec α).canonicalTranscript Trie.rootOnly
      ((incrDistinctPalSpec α).clientHistory Trie.rootOnly p), st.nextState.height ≤ h)
    (hexec : Executes (fun c o a c' tr ↦
      Executes
        (withStoreExec
          (pairExec
            (fun c o a c' tr ↦
              Executes (withStoreExec (pairExec (pairExec exec_cp exec_lca) exec_ed)
                (STMetaKey α) (STMetaVal α)) (stIncrMethods o) c a c' tr)
            (Execution.ofStep (S := (incrMaxPalLpsSpec α).signature) (incrMaxPalLpsStep (α := α))))
          Unit (Finset (List α)))
        (dpalSTIncrMethods o) c a c' tr) p c a c' ts) :
    let (val, T_fin, hist) := (incrDistinctPalSpec α).runClient Trie.rootOnly p
    a = val ∧
    ((dpalSTIncrModule (α := α)).realize
      (withStoreImpl
        (pairImpl
          ((stIncrModule (α := α)).realize
            (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α)))
          (incrMaxPalLpsImpl (α := α)))
        Unit (Finset (List α)))).rep T_fin c' ∧
    T_fin.distinctPalindromes.card ≤ T_fin.numEdges + 1 ∧
    total (total fun t ↦ match t with
      | .inl tr => Sum.elim
          (total fun t' ↦ match t' with
            | .inl tr' => Sum.elim (Sum.elim w_cp w_lca) w_ed tr'
            | .inr () => 1)
          id tr
      | .inr () => 1) ts ≤
      hist.length *
        (20 * cpIncrCost (8 * (hist.length + 2) + 47) +
         8 * lcaCost (2 * (hist.length + 2) + 47) +
         8 * dictCost +
         48 * Nat.log 2 (h + 2) + 116) := by
  have hcorr := ((dpalSTIncrModule (α := α)).realize
    (withStoreImpl
      (pairImpl
        ((stIncrModule (α := α)).realize
          (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α)))
        (incrMaxPalLpsImpl (α := α)))
      Unit (Finset (List α)))).correct_client hr hv hexec
  have hbd := Bound.client (cor_dist_pal_repaired R_cp R_lca R_ed B_cp B_lca B_ed cpIncrCost lcaCost
    hmono_cp hmono_lca dictCost hcp hlca hed) hr hv hexec
  let ch : Trie α → IncrDistinctPalOp α → ℕ := fun T _ ↦
    20 * cpIncrCost (8 * (T.nodes.card + 1) + 47) +
    8 * lcaCost (2 * (T.nodes.card + 1) + 47) +
    8 * dictCost +
    48 * Nat.log 2 (T.height + 2) + 116
  have haux : ∀ (s : Trie α) (ops : List (IncrDistinctPalOp α)),
      s.height ≤ h →
      (∀ st ∈ (incrDistinctPalSpec α).canonicalTranscript s ops, st.nextState.height ≤ h) →
      (incrDistinctPalSpec α).totalCost ch s ops ≤
        ops.length *
          (20 * cpIncrCost (8 * (s.nodes.card + ops.length + 1) + 47) +
           8 * lcaCost (2 * (s.nodes.card + ops.length + 1) + 47) +
           8 * dictCost +
           48 * Nat.log 2 (h + 2) + 116) := by
    intro s ops
    induction ops generalizing s with
    | nil => intro _ _; simp [StateTransitionSpec.totalCost]
    | cons o os ih =>
      intro hs_h htr
      simp only [StateTransitionSpec.totalCost, List.length_cons, Nat.add_mul, Nat.one_mul]
      set s₁ := ((incrDistinctPalSpec α).stepFn s o).1
      have hs₁_h : s₁.height ≤ h := htr _ List.mem_cons_self
      have hs₁_card : s₁.nodes.card ≤ s.nodes.card + 1 := by
        cases o with
        | insertLeaf u c =>
          dsimp only [s₁, StateTransitionSpec.stepFn, IncrDistinctPalOp.toFull,
            dynamicDistinctPalStepFn]
          split_ifs with hu
          · rw [Trie.insertLeaf_nodes]; exact Finset.card_insert_le _ _
          · exact Nat.le_succ _
        | queryDistinctPals => exact Nat.le_succ _
      have h1_cp : cpIncrCost (8 * (s.nodes.card + 1) + 47) ≤
          cpIncrCost (8 * (s.nodes.card + (os.length + 1) + 1) + 47) := hmono_cp (by omega)
      have h1_lca : lcaCost (2 * (s.nodes.card + 1) + 47) ≤
          lcaCost (2 * (s.nodes.card + (os.length + 1) + 1) + 47) := hmono_lca (by omega)
      have h1_log : Nat.log 2 (s.height + 2) ≤ Nat.log 2 (h + 2) :=
        Nat.log_mono_right (by omega)
      have h2_cp : cpIncrCost (8 * (s₁.nodes.card + os.length + 1) + 47) ≤
          cpIncrCost (8 * (s.nodes.card + (os.length + 1) + 1) + 47) := hmono_cp (by omega)
      have h2_lca : lcaCost (2 * (s₁.nodes.card + os.length + 1) + 47) ≤
          lcaCost (2 * (s.nodes.card + (os.length + 1) + 1) + 47) := hmono_lca (by omega)
      have hih := ih s₁ hs₁_h (fun st hst ↦ htr st (List.mem_cons_of_mem _ hst))
      have hmul : os.length *
          (20 * cpIncrCost (8 * (s₁.nodes.card + os.length + 1) + 47) +
           8 * lcaCost (2 * (s₁.nodes.card + os.length + 1) + 47) +
           8 * dictCost + 48 * Nat.log 2 (h + 2) + 116) ≤
          os.length *
          (20 * cpIncrCost (8 * (s.nodes.card + (os.length + 1) + 1) + 47) +
           8 * lcaCost (2 * (s.nodes.card + (os.length + 1) + 1) + 47) +
           8 * dictCost + 48 * Nat.log 2 (h + 2) + 116) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [ch] at hih ⊢
      omega
  have hroot_h : (Trie.rootOnly (α := α)).height ≤ h := by simp
  have hroot_card : (Trie.rootOnly (α := α)).nodes.card = 1 := by simp
  have hcost := haux Trie.rootOnly ((incrDistinctPalSpec α).clientHistory Trie.rootOnly p)
    hroot_h hheight
  rw [hroot_card] at hcost
  have hadd : 1 + ((incrDistinctPalSpec α).clientHistory Trie.rootOnly p).length + 1 =
      ((incrDistinctPalSpec α).clientHistory Trie.rootOnly p).length + 2 := by omega
  rw [hadd] at hcost
  exact ⟨hcorr.1, hcorr.2, Trie.card_distinctPalindromes_le _, hbd.trans hcost⟩

end DistinctPalViaSuffixTree

section ConcreteAVLInstantiationsAndWitness

/-- Convert `Option α` into `WithBot α` explicitly for lexicographic lifting. -/
@[expose] def optToWithBot {α : Type} (x : Option α) : WithBot α :=
  match x with
  | none => ⊥
  | some a => (a : WithBot α)

/-- Local lexicographic `LinearOrder` on `List (Option α)` lifted from `PalStr (WithBot α)`
without adding any orphan instance on `List` or `Option`. -/
@[instance_reducible, expose] def listOptionLinearOrder (α : Type) [LinearOrder α] :
    LinearOrder (List (Option α)) :=
  { le := fun a b ↦ (⟨a.map optToWithBot⟩ : PalStr (WithBot α)) ≤ ⟨b.map optToWithBot⟩
    lt := fun a b ↦ (⟨a.map optToWithBot⟩ : PalStr (WithBot α)) < ⟨b.map optToWithBot⟩
    le_refl := fun _ ↦ le_refl _
    le_trans := fun _ _ _ ↦ le_trans
    le_antisymm := fun _ _ h1 h2 ↦
      List.map_injective_iff.mpr (fun a b h ↦ by cases a <;> cases b <;> simp_all [optToWithBot])
        (congrArg PalStr.str (le_antisymm h1 h2))
    le_total := fun _ _ ↦ le_total _ _
    lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge
    toDecidableLE := fun a b ↦
      inferInstanceAs (Decidable ((⟨a.map optToWithBot⟩ : PalStr (WithBot α)) ≤
        ⟨b.map optToWithBot⟩))
    toDecidableEq := inferInstance
    toDecidableLT := fun a b ↦
      inferInstanceAs (Decidable ((⟨a.map optToWithBot⟩ : PalStr (WithBot α)) <
        ⟨b.map optToWithBot⟩))
    compare := fun a b ↦
      if (⟨a.map optToWithBot⟩ : PalStr (WithBot α)) < ⟨b.map optToWithBot⟩ then .lt
      else if a = b then .eq else .gt
    compare_eq_compareOfLessAndEq := fun _ _ ↦ rfl }

variable {α : Type} [LinearOrder α]

/-- Unconditional concrete AVL + ancestor-walk LCA realization of Theorem 6
(`dynamicSuffixTreeSpec`). -/
abbrev avlDynamicSuffixTreeImpl :=
  (stDynamicModule (α := α)).realize
    (withStoreImpl
      (pairImpl
        (pairImpl (avlColoredPredImpl (ι := EulerTok (List (Option α))) (σ := α))
          (concreteDynamicLCAImpl (List (Option α))))
        (@avlEdgeDictImpl (List (Option α)) α _ _ (listOptionLinearOrder α)))
      (STMetaKey α) (STMetaVal α))

/-- Unconditional concrete bound for `avlDynamicSuffixTreeImpl` under standard Lean axioms. -/
theorem avlDynamicSuffixTree_bound [Fintype α] :
    Bound (avlDynamicSuffixTreeImpl (α := α))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim (Sum.elim id id) id tr
        | .inr () => 1)
      (fun T _ ↦
        10 * ((1 + Fintype.card α) * (8 * Nat.log 2 (8 * T.nodes.card + 48))) +
        4 * (2 * T.nodes.card + 48) +
        4 * (6 * Nat.log 2 (Fintype.card α + 1)) + 29) := by
  intro T c o a c' tr hr hv he
  have h := thm_strie_del
    (avlColoredPredImpl (ι := EulerTok (List (Option α))) (σ := α))
    (concreteDynamicLCAImpl (List (Option α)))
    (@avlEdgeDictImpl (List (Option α)) α _ _ (listOptionLinearOrder α))
    (lemma5_part3_coloredPred_bound (ι := EulerTok (List (Option α))) (σ := α))
    (concreteDynamicLCAImpl_bound (List (Option α)))
    (@avlEdgeDict_bound (List (Option α)) α _ _ _ (listOptionLinearOrder α))
    (fun m ↦ (1 + Fintype.card α) * (8 * Nat.log 2 (m + 1)))
    (fun k ↦ k + 1)
    (fun _ _ hle ↦ Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega))))
    (fun _ _ hle ↦ Nat.add_le_add_right hle 1)
    (6 * Nat.log 2 (Fintype.card α + 1))
    (fun s o ↦ by
      cases o with
      | delete e =>
        have hc : (s.colors e).card ≤ Fintype.card α := Finset.card_le_univ _
        exact Nat.mul_le_mul_right _ (by dsimp only; omega)
      | _ => exact Nat.mul_le_mul_right _ (by dsimp only; omega))
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hr hv he
  dsimp only at h ⊢
  simp only [Nat.add_assoc, show 47 + 1 = 48 from rfl] at h ⊢
  refine le_trans (le_of_eq ?_) h
  congr 1; funext t; rcases t with tr | ⟨⟩ <;> rfl

/-- Unconditional concrete AVL + ancestor-walk LCA realization of Theorem 5
(`incrSuffixTreeSpec`). -/
abbrev avlIncrSuffixTreeImpl :=
  (stIncrModule (α := α)).realize
    (withStoreImpl
      (pairImpl
        (pairImpl (avlIncrColoredPredImpl (ι := EulerTok (List (Option α))) (σ := α))
          (concreteIncrDynamicLCAImpl (List (Option α))))
        (@avlIncrEdgeDictImpl (List (Option α)) α _ _ (listOptionLinearOrder α)))
      (STMetaKey α) (STMetaVal α))

/-- Unconditional concrete bound for `avlIncrSuffixTreeImpl` under standard Lean axioms. -/
theorem avlIncrSuffixTree_bound [Fintype α] :
    Bound (avlIncrSuffixTreeImpl (α := α))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim (Sum.elim id id) id tr
        | .inr () => 1)
      (fun T _ ↦
        10 * (8 * Nat.log 2 (8 * T.nodes.card + 48)) +
        4 * (2 * T.nodes.card + 48) +
        4 * (6 * Nat.log 2 (Fintype.card α + 1)) + 29) := by
  intro T c o a c' tr hr hv he
  have h := thm_strie
    (avlIncrColoredPredImpl (ι := EulerTok (List (Option α))) (σ := α))
    (concreteIncrDynamicLCAImpl (List (Option α)))
    (@avlIncrEdgeDictImpl (List (Option α)) α _ _ (listOptionLinearOrder α))
    (lemma5_part3_incr_bound (ι := EulerTok (List (Option α))) (σ := α))
    (concreteIncrDynamicLCAImpl_bound (List (Option α)))
    (@avlIncrEdgeDict_bound (List (Option α)) α _ _ _ (listOptionLinearOrder α))
    (fun m ↦ 8 * Nat.log 2 (m + 1))
    (fun k ↦ k + 1)
    (fun _ _ hle ↦ Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega)))
    (fun _ _ hle ↦ Nat.add_le_add_right hle 1)
    (6 * Nat.log 2 (Fintype.card α + 1))
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hr hv he
  dsimp only at h ⊢
  simp only [Nat.add_assoc, show 47 + 1 = 48 from rfl] at h ⊢
  refine le_trans (le_of_eq ?_) h
  congr 1; funext t; rcases t with tr | ⟨⟩ <;> rfl

/-- Unconditional concrete realization of Repaired Corollary 7 (`dynamicDistinctPalSpec`). -/
abbrev avlDistinctPalDynamicSTImpl :=
  (dpalSTDynamicModule (α := α)).realize
    (withStoreImpl
      (pairImpl (avlDynamicSuffixTreeImpl (α := α)) (maxPalLpsImpl (α := α)))
      Unit (Finset (List α)))

/-- Unconditional concrete bound for `avlDistinctPalDynamicSTImpl` under standard Lean axioms. -/
theorem avlDistinctPalDynamicST_bound [Fintype α] :
    Bound (avlDistinctPalDynamicSTImpl (α := α))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim
            (total fun t' ↦ match t' with
              | .inl tr' => Sum.elim (Sum.elim id id) id tr'
              | .inr () => 1)
            id tr
        | .inr () => 1)
      (fun T _ ↦
        20 * ((1 + Fintype.card α) * (8 * Nat.log 2 (8 * (T.nodes.card + 1) + 48))) +
        8 * (2 * (T.nodes.card + 1) + 48) +
        8 * (6 * Nat.log 2 (Fintype.card α + 1)) +
        48 * Nat.log 2 (T.height + 2) + 116) := by
  intro T c o a c' tr hr hv he
  have h := cor_dist_pal_del_repaired
    (avlColoredPredImpl (ι := EulerTok (List (Option α))) (σ := α))
    (concreteDynamicLCAImpl (List (Option α)))
    (@avlEdgeDictImpl (List (Option α)) α _ _ (listOptionLinearOrder α))
    (lemma5_part3_coloredPred_bound (ι := EulerTok (List (Option α))) (σ := α))
    (concreteDynamicLCAImpl_bound (List (Option α)))
    (@avlEdgeDict_bound (List (Option α)) α _ _ _ (listOptionLinearOrder α))
    (fun m ↦ (1 + Fintype.card α) * (8 * Nat.log 2 (m + 1)))
    (fun k ↦ k + 1)
    (fun _ _ hle ↦ Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega))))
    (fun _ _ hle ↦ Nat.add_le_add_right hle 1)
    (6 * Nat.log 2 (Fintype.card α + 1))
    (fun s o ↦ by
      cases o with
      | delete e =>
        have hc : (s.colors e).card ≤ Fintype.card α := Finset.card_le_univ _
        exact Nat.mul_le_mul_right _ (by dsimp only; omega)
      | _ => exact Nat.mul_le_mul_right _ (by dsimp only; omega))
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hr hv he
  dsimp only at h ⊢
  simp only [Nat.add_assoc, show 47 + 1 = 48 from rfl] at h ⊢
  refine le_trans (le_of_eq ?_) h
  congr 1; funext t; rcases t with tr | ⟨⟩
  · cases tr with
    | inl tr1 =>
      simp only [Sum.elim_inl]
      congr 1; funext t'; rcases t' with _ | ⟨⟩ <;> rfl
    | inr _ => rfl
  · rfl

/-- Unconditional concrete realization of Repaired Corollary 6 (`incrDistinctPalSpec`). -/
abbrev avlDistinctPalIncrSTImpl :=
  (dpalSTIncrModule (α := α)).realize
    (withStoreImpl
      (pairImpl (avlIncrSuffixTreeImpl (α := α)) (incrMaxPalLpsImpl (α := α)))
      Unit (Finset (List α)))

/-- Unconditional concrete bound for `avlDistinctPalIncrSTImpl` under standard Lean axioms. -/
theorem avlDistinctPalIncrST_bound [Fintype α] :
    Bound (avlDistinctPalIncrSTImpl (α := α))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim
            (total fun t' ↦ match t' with
              | .inl tr' => Sum.elim (Sum.elim id id) id tr'
              | .inr () => 1)
            id tr
        | .inr () => 1)
      (fun T _ ↦
        20 * (8 * Nat.log 2 (8 * (T.nodes.card + 1) + 48)) +
        8 * (2 * (T.nodes.card + 1) + 48) +
        8 * (6 * Nat.log 2 (Fintype.card α + 1)) +
        48 * Nat.log 2 (T.height + 2) + 116) := by
  intro T c o a c' tr hr hv he
  have h := cor_dist_pal_repaired
    (avlIncrColoredPredImpl (ι := EulerTok (List (Option α))) (σ := α))
    (concreteIncrDynamicLCAImpl (List (Option α)))
    (@avlIncrEdgeDictImpl (List (Option α)) α _ _ (listOptionLinearOrder α))
    (lemma5_part3_incr_bound (ι := EulerTok (List (Option α))) (σ := α))
    (concreteIncrDynamicLCAImpl_bound (List (Option α)))
    (@avlIncrEdgeDict_bound (List (Option α)) α _ _ _ (listOptionLinearOrder α))
    (fun m ↦ 8 * Nat.log 2 (m + 1))
    (fun k ↦ k + 1)
    (fun _ _ hle ↦ Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega)))
    (fun _ _ hle ↦ Nat.add_le_add_right hle 1)
    (6 * Nat.log 2 (Fintype.card α + 1))
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hr hv he
  dsimp only at h ⊢
  simp only [Nat.add_assoc, show 47 + 1 = 48 from rfl] at h ⊢
  refine le_trans (le_of_eq ?_) h
  congr 1; funext t; rcases t with tr | ⟨⟩
  · cases tr with
    | inl tr1 =>
      simp only [Sum.elim_inl]
      congr 1; funext t'; rcases t' with _ | ⟨⟩ <;> rfl
    | inr _ => rfl
  · rfl

/-- **Section 4.2 Non-Vacuity Witness**: builds a branching trie over `Fin 2` containing paths
`0-1-0` (`"aba"`) and `0-1-1` (`"abb"`), deletes leaf `[0, 1, 0]`, and verifies:
1. `STRep Trie.rootOnly (stLowerInit (α := Fin 2))` and
   `DPalSTRep Trie.rootOnly (dpalSTLowerInit (Fin 2))`,
2. Exact suffix-tree parent lengths and distinct-palindrome counts before (`5`) and after (`4`)
   deleting `[0, 1, 0]` (`lps = [0, 1, 0]` disappears since `|parent([0,1,0,$])| = 1 < 3`),
3. Concrete instantiation of **Lemma 7** (`lem_isomorphic_subtrees_trie`) on `([], [some 0])`
   in the branching trie's suffix tree. -/
theorem section4_suffixtree_nonvacuity_witness :
    let T0 : Trie (Fin 2) := Trie.rootOnly
    let s1 := (dynamicDistinctPalSpec (Fin 2)).stepFn T0 (.insertLeaf [] 0)
    let s2 := (dynamicDistinctPalSpec (Fin 2)).stepFn s1.1 (.insertLeaf [0] 1)
    let s3 := (dynamicDistinctPalSpec (Fin 2)).stepFn s2.1 (.insertLeaf [0, 1] 0)
    let s4 := (dynamicDistinctPalSpec (Fin 2)).stepFn s3.1 (.insertLeaf [0, 1] 1)
    let s5 := (dynamicDistinctPalSpec (Fin 2)).stepFn s4.1 (.deleteLeaf [0, 1, 0])
    STRep T0 (stLowerInit (α := Fin 2)) ∧
    DPalSTRep T0 (dpalSTLowerInit (Fin 2)) ∧
    s4.1.stNodes.card ≤ 2 * s4.1.nodes.card ∧
    ((s4.1.stParent (backwardStr ([0, 1, 0] : List (Fin 2)))).getD []).length = 1 ∧
    s4.1.distinctPalindromes.card = 5 ∧
    s5.1.distinctPalindromes.card = 4 ∧
    (∀ y, y ∈ s4.1.stContractedNodes [] (0 : Fin 2) ↔
      some (0 : Fin 2) :: y ∈ s4.1.stSubtree [some 0]) := by
  let T0 : Trie (Fin 2) := Trie.rootOnly
  let s1 := (dynamicDistinctPalSpec (Fin 2)).stepFn T0 (.insertLeaf [] 0)
  let s2 := (dynamicDistinctPalSpec (Fin 2)).stepFn s1.1 (.insertLeaf [0] 1)
  let s3 := (dynamicDistinctPalSpec (Fin 2)).stepFn s2.1 (.insertLeaf [0, 1] 0)
  let s4 := (dynamicDistinctPalSpec (Fin 2)).stepFn s3.1 (.insertLeaf [0, 1] 1)
  have hv_mem : ([some (0 : Fin 2)] : List (Option (Fin 2))) ∈ s4.1.stNodes := by decide
  have hlem7 := lem_isomorphic_subtrees_trie s4.1 (0 : Fin 2) s4.1.nil_mem_stNodes hv_mem rfl
  refine ⟨stRep_init (α := Fin 2), dpalSTRep_init, s4.1.card_stNodes_le, ?_, ?_, ?_, hlem7.1⟩
  · decide
  · decide
  · decide

end ConcreteAVLInstantiationsAndWitness

end Papers.arxiv_2601_16485
