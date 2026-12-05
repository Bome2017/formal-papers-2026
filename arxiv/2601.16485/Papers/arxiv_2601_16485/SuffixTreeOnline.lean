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

public import Papers.arxiv_2601_16485.SuffixTreeOnlineOps

/-!
# Online Suffix-Tree Construction and Dynamic Maintenance (Theorems 5 and 6)

This module proves full semantic correctness and worst-case / cumulative complexity bounds for
Section 4.2's online backward-trie suffix tree algorithms (`main.tex:1180-1300`):

- **`stDynamicModule`**: genuine `Cslib.DataStructure.Module` reducing `dynamicSuffixTreeSpec α`
  to `STLowerSpec α` (dynamic colored predecessor + dynamic LCA + Weiner-link dictionary + `O(1)`
  metadata store), with `O(N)` space (`STRep.space_bounds`).
- **Theorem 6 (`thm_strie_del`, `main.tex:1296-1300`)**: lifting any dynamic colored predecessor
  realization (`≤ cpCost m`), dynamic LCA realization (`≤ lcaCost k`, `O(1)` via Cole–Hariharan),
  and Weiner-link dictionary (`≤ dictCost`) maintains `ST(T)` under leaf insertions and deletions
  in `≤ 10 * cpCost (8 * N + 47) + 4 * lcaCost (2 * N + 47) + 4 * dictCost + 29` worst-case time
  (`= O(CP(N, σ))`) and `O(N)` space.
- **`stIncrModule`**: genuine `Cslib.DataStructure.Module` reducing `incrSuffixTreeSpec α` to
  `STIncrLowerSpec α`.
- **Theorem 5 (`thm_strie`, `thm_strie_total`, `main.tex:1180-1182`)**: per-insertion
  `O(CP_incr(N, σ))` bound and adaptive client cumulative `O(N * CP_incr(N, σ))` total time over
  `N` insertions in `O(N)` space.
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section STStepSizeBounds

variable {α : Type} [DecidableEq α]

private theorem length_insertAfterList_le {ι : Type} [DecidableEq ι] (prev : Option ι) (new : ι)
    (L : List ι) : (insertAfterList prev new L).length ≤ L.length + 1 := by
  cases prev with
  | none => simp
  | some p =>
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [insertAfterList_some_cons]
      split_ifs <;> simp; omega

private theorem map_sum_insertAfterList_le {ι : Type} [DecidableEq ι] (prev : Option ι) (new : ι)
    (L : List ι) (f : ι → ℕ) :
    ((insertAfterList prev new L).map f).sum ≤ (L.map f).sum + f new := by
  cases prev with
  | none => simp; omega
  | some p =>
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [insertAfterList_some_cons]
      split_ifs <;> simp <;> omega

private theorem map_sum_update_insert_le {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    {L : List ι} (hnd : L.Nodup) (cols : ι → Finset σ) (e : ι) (c : σ) :
    (L.map fun x ↦ ((Function.update cols e (insert c (cols e))) x).card).sum ≤
      (L.map fun x ↦ (cols x).card).sum + 1 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hxe : x = e
    · subst hxe
      rw [Function.update_self]
      have htail : (xs.map fun y ↦ ((Function.update cols x (insert c (cols x))) y).card) =
          xs.map fun y ↦ (cols y).card :=
        List.map_congr_left fun y hy ↦ by
          rw [Function.update_of_ne (fun h : y = x ↦ hnd.1 (h ▸ hy))]
      rw [htail]
      have hle := Finset.card_insert_le c (cols x)
      omega
    · rw [Function.update_of_ne hxe]
      have hih := ih hnd.2
      omega

private theorem map_sum_sublist_le {ι : Type} {L₁ L₂ : List ι} (hsub : L₁.Sublist L₂)
    {f g : ι → ℕ} (hle : ∀ x, f x ≤ g x) :
    (L₁.map f).sum ≤ (L₂.map g).sum := by
  induction hsub with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := hle a; omega

/-- Every single step of `STLowerSpec α` increases `cp.totalSize` and `lca.nodes.card` by at
most `1`. -/
private theorem st_step_size_le (s : (STLowerSpec α).State) (o : (STLowerSpec α).Op) :
    ((STLowerSpec α).stepFn s o).1.1.1.1.totalSize ≤ s.1.1.1.totalSize + 1 ∧
    ((STLowerSpec α).stepFn s o).1.1.1.2.nodes.card ≤ s.1.1.2.nodes.card + 1 := by
  rcases s with ⟨⟨⟨cp, lca⟩, dict⟩, tbl⟩
  rcases o with ((op | op) | op) | op
  · refine ⟨?_, Nat.le_succ _⟩
    change (coloredPredStepFn cp op).1.totalSize ≤ cp.totalSize + 1
    cases op with
    | insertAfter prev new =>
      rw [coloredPredStepFn_insertAfter]
      split_ifs with hv
      · simp only [ColoredListState.totalSize_eq_add]
        have hlen := length_insertAfterList_le prev new cp.elems
        have hsum := map_sum_insertAfterList_le prev new cp.elems (fun e ↦ (cp.colors e).card)
        have hzero : (cp.colors new).card = 0 := by
          rw [cp.colors_outside new hv.1, Finset.card_empty]
        omega
      · exact Nat.le_succ _
    | delete e =>
      simp only [coloredPredStepFn_delete, ColoredListState.totalSize_eq_add]
      have hlen := @List.length_erase_le _ instBEqOfDecidableEq e cp.elems
      have hsub := @List.erase_sublist _ instBEqOfDecidableEq e cp.elems
      have hsum := map_sum_sublist_le hsub (f := fun x ↦ (Function.update cp.colors e ∅ x).card)
        (g := fun x ↦ (cp.colors x).card) (fun x ↦ by
          by_cases h : x = e
          · subst h; simp
          · rw [Function.update_of_ne h])
      omega
    | color e c =>
      rw [coloredPredStepFn_color]
      split_ifs with he
      · simp only [ColoredListState.totalSize_eq_add]
        have hsum := map_sum_update_insert_le cp.nodup cp.colors e c
        omega
      · exact Nat.le_succ _
    | uncolor e c =>
      simp only [coloredPredStepFn_uncolor, ColoredListState.totalSize_eq_add]
      have hsum := map_sum_sublist_le (List.Sublist.refl cp.elems)
        (f := fun x ↦ (Function.update cp.colors e ((cp.colors e).erase c) x).card)
        (g := fun x ↦ (cp.colors x).card) (fun x ↦ by
          by_cases h : x = e
          · subst h; rw [Function.update_self]; exact Finset.card_erase_le
          · rw [Function.update_of_ne h])
      omega
    | pred _ _ => exact Nat.le_succ _
    | succ _ _ => exact Nat.le_succ _
  · refine ⟨Nat.le_succ _, ?_⟩
    change (dynamicLCAStepFn lca op).1.nodes.card ≤ lca.nodes.card + 1
    cases op with
    | insertLeaf p u =>
      rw [dynamicLCAStepFn_insertLeaf]
      split_ifs with hv
      · rw [RootedTree.insertLeaf_nodes]; exact Finset.card_insert_le u lca.nodes
      · exact Nat.le_succ _
    | splitEdge w u =>
      rw [dynamicLCAStepFn_splitEdge]
      split_ifs with hv
      · rw [RootedTree.splitEdge_nodes]; exact Finset.card_insert_le u lca.nodes
      · exact Nat.le_succ _
    | deleteLeaf v =>
      rw [dynamicLCAStepFn_deleteLeaf]
      split_ifs with hv
      · rw [RootedTree.deleteLeaf_nodes]; exact Finset.card_erase_le.trans (Nat.le_succ _)
      · exact Nat.le_succ _
    | contractNode v =>
      rw [dynamicLCAStepFn_contractNode]
      split_ifs with hv
      · rw [RootedTree.contractNode_nodes]; exact Finset.card_erase_le.trans (Nat.le_succ _)
      · exact Nat.le_succ _
    | parent _ => exact Nat.le_succ _
    | lca _ _ => exact Nat.le_succ _
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · cases op <;> exact ⟨Nat.le_succ _, Nat.le_succ _⟩

/-- Along any history `h` of `STLowerSpec α`, `totalCost` under a state-dependent charge `ch`
is bounded by `totalCost` under a capped charge whenever `ch` respects the cap up to
`s.totalSize + h.length` and `s.nodes.card + h.length`. -/
private theorem st_totalCost_le_of_cap
    (ch ch' : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ)
    (s : (STLowerSpec α).State) (h : List (STLowerSpec α).Op)
    (hle : ∀ st op,
      st.1.1.1.totalSize ≤ s.1.1.1.totalSize + h.length →
      st.1.1.2.nodes.card ≤ s.1.1.2.nodes.card + h.length →
      ch st op ≤ ch' st op) :
    (STLowerSpec α).totalCost ch s h ≤ (STLowerSpec α).totalCost ch' s h := by
  induction h generalizing s with
  | nil => exact le_refl 0
  | cons o os ih =>
    simp only [StateTransitionSpec.totalCost, List.length_cons] at hle ⊢
    have hhead : ch s o ≤ ch' s o := hle s o (by omega) (by omega)
    have hstep := st_step_size_le s o
    have htail := ih ((STLowerSpec α).stepFn s o).1 fun st op h1 h2 ↦
      hle st op (by omega) (by omega)
    omega

/-- `totalCost (fun _ _ ↦ 1) s h = h.length` on `STLowerSpec α`. -/
private theorem st_totalCost_ones (s : (STLowerSpec α).State) (h : List (STLowerSpec α).Op) :
    (STLowerSpec α).totalCost (fun _ _ ↦ 1) s h = h.length := by
  induction h generalizing s with
  | nil => rfl
  | cons o os ih =>
    simp only [StateTransitionSpec.totalCost, List.length_cons, ih]
    omega

end STStepSizeBounds

section STModulesAndTheorems

variable {α : Type} [DecidableEq α]

/-- **Theorem 6 (`thm:strie_del`, `main.tex:1296-1300`) — Dynamic Semantic Module**:
reduces `dynamicSuffixTreeSpec α` to `STLowerSpec α` via `STRep` and `stDynamicMethods`. -/
@[expose] def stDynamicModule :
    Module (dynamicSuffixTreeSpec α) (STLowerSpec α) :=
  Module.ofFn stDynamicMethods STRep
    (fun {T s} o hr hv ↦ by
      cases o with
      | insertLeaf u c => exact (stDynamic_insertLeaf_spec hr hv.1 hv.2).1
      | deleteLeaf v => exact (stDynamic_deleteLeaf_spec hr hv).1
      | queryNodes => exact ⟨trivial, trivial⟩
      | queryParent x =>
        change x ∈ s.1.1.2.nodes ∧ True
        exact ⟨hr.lca_nodes ▸ hv, trivial⟩
      | queryLca x y =>
        change (x ∈ s.1.1.2.nodes ∧ y ∈ s.1.1.2.nodes) ∧ True
        exact ⟨⟨hr.lca_nodes ▸ hv.1, hr.lca_nodes ▸ hv.2⟩, trivial⟩)
    (fun {T s} o hr hv ↦ by
      cases o with
      | insertLeaf u c =>
        have hv1 : u ∈ T.nodes := hv.1
        simp only [dynamicSuffixTreeStepFn_insertLeaf, hv1, ↓reduceDIte]
        exact ⟨trivial, (stDynamic_insertLeaf_spec hr hv1 hv.2).2.1⟩
      | deleteLeaf v =>
        have hv' : T.IsLeaf v := hv
        simp only [dynamicSuffixTreeStepFn_deleteLeaf, hv', ↓reduceDIte]
        exact ⟨trivial, (stDynamic_deleteLeaf_spec hr hv').2.1⟩
      | queryNodes =>
        refine ⟨?_, hr⟩
        change stDecodeNodeSet (s.2 .nodesKey) = T.stNodes
        rw [hr.nodes_eq]; rfl
      | queryParent x =>
        refine ⟨?_, hr⟩
        change s.1.1.2.parent x = T.stParent x
        exact hr.lca_parent x hv
      | queryLca x y =>
        refine ⟨?_, hr⟩
        change s.1.1.2.lca x y = lcp x y
        exact stRootedTree_lca_eq_lcp hr.lca_nodes hr.lca_parent hv.1 hv.2)

/-- **Theorem 6 (`thm:strie_del`, `main.tex:1296-1300`)**:
lifting ANY dynamic colored predecessor realization `R_cp` (cost `≤ cpCost m`), ANY dynamic LCA
realization `R_lca` (cost `≤ lcaCost k`, `O(1)` via Cole–Hariharan 2005), and ANY Weiner-link
dictionary `R_ed` (cost `≤ dictCost`) maintains the backward-trie suffix tree `ST(T)` under leaf
insertions and deletions in worst-case time
`≤ 10 * cpCost (8 * N + 47) + 4 * lcaCost (2 * N + 47) + 4 * dictCost + 29` (`= O(CP(N, σ))` when
`lcaCost = O(1)` and `dictCost = O(CP(N, σ))`) and `O(N)` space (`STRep.space_bounds`). -/
theorem thm_strie_del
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
    Bound ((stDynamicModule (α := α)).realize
        (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α)))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim (Sum.elim w_cp w_lca) w_ed tr
        | .inr () => 1)
      (fun T _ ↦
        10 * cpCost (8 * T.nodes.card + 47) +
        4 * lcaCost (2 * T.nodes.card + 47) +
        4 * dictCost + 29) := by
  intro T c o a c' tr hr hv he
  have hle_out := (stDynamicModule (α := α)).bound
    (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α))
    (withStore_bound (pair_bound (pair_bound B_cp B_lca) B_ed) (STMetaKey α) (STMetaVal α))
    (fun T _ ↦
      10 * cpCost (8 * T.nodes.card + 47) +
      4 * lcaCost (2 * T.nodes.card + 47) +
      4 * dictCost + 29)
    (fun {T e} o hr hv ↦ by
      set hist := (STLowerSpec α).clientHistory e (stDynamicMethods o)
      have hlen : hist.length ≤ 47 := by
        rw [← st_totalCost_ones e hist]
        have h1 := stDynamicMethods_cost_le (fun _ _ ↦ 1) 1 1 1
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hr o hv
        omega
      have hsp := hr.space_bounds
      let chCap : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ := fun _ op ↦
        match op with
        | .inl (.inl (.inl _)) => cpCost (8 * T.nodes.card + 47)
        | .inl (.inl (.inr _)) => lcaCost (2 * T.nodes.card + 47)
        | .inl (.inr _) => dictCost
        | .inr _ => 1
      have hcap := st_totalCost_le_of_cap
        (fun st op ↦ match op with
          | .inl eo => match eo with
            | .inl o₁ => match o₁ with
              | .inl ocp => ch_cp st.1.1.1 ocp
              | .inr olca => ch_lca st.1.1.2 olca
            | .inr oed => ch_ed st.1.2 oed
          | .inr _ => 1)
        chCap e hist (fun st op h1 h2 ↦ by
          rcases op with ((o' | o') | o') | o'
          · exact (hcp st.1.1.1 o').trans (hmono_cp (by omega))
          · exact (hlca st.1.1.2 o').trans (hmono_lca (by omega))
          · exact hed st.1.2 o'
          · exact le_rfl)
      have hbd := stDynamicMethods_cost_le chCap
        (cpCost (8 * T.nodes.card + 47)) (lcaCost (2 * T.nodes.card + 47)) dictCost
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hr o hv
      change (STLowerSpec α).totalCost _ e hist ≤ _
      refine le_trans (le_of_eq ?_) (hcap.trans hbd)
      congr 1; funext st op; rcases op with ((_ | _) | _) | _ <;> rfl) hr hv he
  refine le_trans (le_of_eq ?_) hle_out
  congr 1; funext t; rcases t with tr | ⟨⟩
  · rcases tr with (t1 | t2) | t3 <;> rfl
  · rfl

/-- **Theorem 5 (`thm:strie`, `main.tex:1180-1182`) — Incremental Semantic Module**:
reduces `incrSuffixTreeSpec α` to `STIncrLowerSpec α` via `STRep` and `stIncrMethods`. -/
@[expose] def stIncrModule :
    Module (incrSuffixTreeSpec α) (STIncrLowerSpec α) :=
  Module.ofFn stIncrMethods STRep
    (fun {T s} o hr hv ↦ by
      rw [(stIncrEmbedClient_spec s (stIncrMethods o)).1, stIncrEmbedClient_methods]
      exact ((STLowerSpec α).demonicValid_iff_validHistory_runClient s _).mp
        ((stDynamicModule (α := α)).valid o.toFull hr hv))
    (fun {T s} o hr hv ↦ by
      have hrun := stIncrEmbedClient_spec s (stIncrMethods o)
      rw [hrun.2.1, hrun.2.2.1, stIncrEmbedClient_methods]
      have hval := ((STLowerSpec α).demonicValid_iff_validHistory_runClient s _).mp
        ((stDynamicModule (α := α)).valid o.toFull hr hv)
      have hcr := ((STLowerSpec α).clientRun_iff_runClient s _ _ _ _).mpr ⟨hval, rfl, rfl, rfl⟩
      obtain ⟨T', hstep, hr'⟩ := (stDynamicModule (α := α)).correct o.toFull hr hv hcr
      have heq := ((dynamicSuffixTreeSpec α).step_iff_stepFn T o.toFull T' _).mp hstep
      rcases Prod.mk.inj heq with ⟨rfl, hans⟩
      exact ⟨hans, hr'⟩)

/-- **Theorem 5 (`thm:strie`, `main.tex:1180-1182`) — Per-Operation Bound**:
lifting ANY incremental colored predecessor realization `R_cp` (`≤ cpIncrCost m`), ANY incremental
dynamic LCA realization `R_lca` (`≤ lcaCost k`, `O(1)` via Cole–Hariharan 2005), and ANY
incremental Weiner-link dictionary `R_ed` (`≤ dictCost`) builds `ST(T)` online in
`≤ 10 * cpIncrCost (8 * N + 47) + 4 * lcaCost (2 * N + 47) + 4 * dictCost + 29`
(`= O(CP_incr(N, σ))`) per insertion and `O(N)` space (`STRep.space_bounds`). -/
theorem thm_strie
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
    Bound ((stIncrModule (α := α)).realize
        (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α)))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim (Sum.elim w_cp w_lca) w_ed tr
        | .inr () => 1)
      (fun T _ ↦
        10 * cpIncrCost (8 * T.nodes.card + 47) +
        4 * lcaCost (2 * T.nodes.card + 47) +
        4 * dictCost + 29) := by
  intro T c o a c' tr hr hv he
  have hle_out := (stIncrModule (α := α)).bound
    (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α))
    (withStore_bound (pair_bound (pair_bound B_cp B_lca) B_ed) (STMetaKey α) (STMetaVal α))
    (fun T _ ↦
      10 * cpIncrCost (8 * T.nodes.card + 47) +
      4 * lcaCost (2 * T.nodes.card + 47) +
      4 * dictCost + 29)
    (fun {T e} o hr hv ↦ by
      let chFull : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ := fun st op ↦
        match op with
        | .inl (.inl (.inl (.insertAfter p n))) => ch_cp st.1.1.1 (.insertAfter p n)
        | .inl (.inl (.inl (.color x c))) => ch_cp st.1.1.1 (.color x c)
        | .inl (.inl (.inl (.pred x c))) => ch_cp st.1.1.1 (.pred x c)
        | .inl (.inl (.inl (.succ x c))) => ch_cp st.1.1.1 (.succ x c)
        | .inl (.inl (.inl _)) => 0
        | .inl (.inl (.inr (.insertLeaf p u))) => ch_lca st.1.1.2 (.insertLeaf p u)
        | .inl (.inl (.inr (.splitEdge w u))) => ch_lca st.1.1.2 (.splitEdge w u)
        | .inl (.inl (.inr (.parent v))) => ch_lca st.1.1.2 (.parent v)
        | .inl (.inl (.inr (.lca u v))) => ch_lca st.1.1.2 (.lca u v)
        | .inl (.inl (.inr _)) => 0
        | .inl (.inr (.lookup u c)) => ch_ed st.1.2 (.lookup u c)
        | .inl (.inr (.insert u c v)) => ch_ed st.1.2 (.insert u c v)
        | .inl (.inr (.delete _ _)) => 0
        | .inr _ => 1
      have hrew :
          (STIncrLowerSpec α).totalCost
            (fun st op ↦ match op with
              | .inl eo => match eo with
                | .inl o₁ => match o₁ with
                  | .inl ocp => ch_cp st.1.1.1 ocp
                  | .inr olca => ch_lca st.1.1.2 olca
                | .inr oed => ch_ed st.1.2 oed
              | .inr _ => 1)
            e ((STIncrLowerSpec α).clientHistory e (stIncrMethods o)) =
          (STLowerSpec α).totalCost chFull e
            ((STLowerSpec α).clientHistory e (stDynamicMethods o.toFull)) := by
        rw [← stIncrEmbedClient_methods,
          ← (stIncrEmbedClient_spec e (stIncrMethods o)).2.2.2 chFull]
        congr 1; funext st op
        rcases op with ((o' | o') | o') | o'
        · cases o' <;> rfl
        · cases o' <;> rfl
        · cases o' <;> rfl
        · rfl
      set hist := (STLowerSpec α).clientHistory e (stDynamicMethods o.toFull)
      have hlen : hist.length ≤ 47 := by
        rw [← st_totalCost_ones e hist]
        have h1 := stDynamicMethods_cost_le (fun _ _ ↦ 1) 1 1 1
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hr o.toFull hv
        omega
      have hsp := hr.space_bounds
      let chCap : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ := fun _ op ↦
        match op with
        | .inl (.inl (.inl _)) => cpIncrCost (8 * T.nodes.card + 47)
        | .inl (.inl (.inr _)) => lcaCost (2 * T.nodes.card + 47)
        | .inl (.inr _) => dictCost
        | .inr _ => 1
      have hcap := st_totalCost_le_of_cap chFull chCap e hist (fun st op h1 h2 ↦ by
        rcases op with ((o' | o') | o') | o'
        · cases o' with
          | insertAfter p n => exact (hcp st.1.1.1 (.insertAfter p n)).trans (hmono_cp (by omega))
          | color x c => exact (hcp st.1.1.1 (.color x c)).trans (hmono_cp (by omega))
          | pred x c => exact (hcp st.1.1.1 (.pred x c)).trans (hmono_cp (by omega))
          | succ x c => exact (hcp st.1.1.1 (.succ x c)).trans (hmono_cp (by omega))
          | delete _ => exact Nat.zero_le _
          | uncolor _ _ => exact Nat.zero_le _
        · cases o' with
          | insertLeaf p u => exact (hlca st.1.1.2 (.insertLeaf p u)).trans (hmono_lca (by omega))
          | splitEdge w u => exact (hlca st.1.1.2 (.splitEdge w u)).trans (hmono_lca (by omega))
          | parent v => exact (hlca st.1.1.2 (.parent v)).trans (hmono_lca (by omega))
          | lca u v => exact (hlca st.1.1.2 (.lca u v)).trans (hmono_lca (by omega))
          | deleteLeaf _ => exact Nat.zero_le _
          | contractNode _ => exact Nat.zero_le _
        · cases o' with
          | lookup u c => exact hed st.1.2 (.lookup u c)
          | insert u c v => exact hed st.1.2 (.insert u c v)
          | delete _ _ => exact Nat.zero_le _
        · exact le_rfl)
      have hbd := stDynamicMethods_cost_le chCap
        (cpIncrCost (8 * T.nodes.card + 47)) (lcaCost (2 * T.nodes.card + 47)) dictCost
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hr o.toFull hv
      change (STIncrLowerSpec α).totalCost _ e
        ((STIncrLowerSpec α).clientHistory e (stIncrMethods o)) ≤ _
      refine le_trans (le_of_eq ?_) (hrew.le.trans (hcap.trans hbd))
      congr 1; funext st op; rcases op with ((_ | _) | _) | _ <;> rfl) hr hv he
  refine le_trans (le_of_eq ?_) hle_out
  congr 1; funext t; rcases t with tr | ⟨⟩
  · rcases tr with (t1 | t2) | t3 <;> rfl
  · rfl

/-- **Theorem 5 (`thm:strie`, `main.tex:1180-1182`) — Cumulative Adaptive Client Bound**:
executing any valid adaptive incremental client `p` of `k` operations starting from `Trie.rootOnly`
builds `ST(T)` online in total time
`≤ k * (10 * cpIncrCost (8 * (k + 1) + 47) + 4 * lcaCost (2 * (k + 1) + 47) + 4 * dictCost + 29)`
(`= O(N * CP_incr(N, σ))` when `lcaCost = O(1)` and `dictCost = O(CP_incr(N, σ))`) and `O(N)`
space. -/
theorem thm_strie_total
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
    (p : (incrSuffixTreeSpec α).Client β) {c c' : ((C_cp × C_lca) × C_ed) × (STMetaKey α →
      STMetaVal α)}
    {a : β} {ts}
    (hr : ((stIncrModule (α := α)).realize
      (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α))).rep
      Trie.rootOnly c)
    (hv : (incrSuffixTreeSpec α).ValidHistory Trie.rootOnly
      ((incrSuffixTreeSpec α).clientHistory Trie.rootOnly p))
    (hexec : Executes (fun c o a c' tr ↦
      Executes (withStoreExec (pairExec (pairExec exec_cp exec_lca) exec_ed)
        (STMetaKey α) (STMetaVal α)) (stIncrMethods o) c a c' tr) p c a c' ts) :
    let (val, T_fin, hist) := (incrSuffixTreeSpec α).runClient Trie.rootOnly p
    a = val ∧
    ((stIncrModule (α := α)).realize
      (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed) (STMetaKey α) (STMetaVal α))).rep
      T_fin c' ∧
    total (total fun t ↦ match t with
      | .inl tr => Sum.elim (Sum.elim w_cp w_lca) w_ed tr
      | .inr () => 1) ts ≤
      hist.length *
        (10 * cpIncrCost (8 * (hist.length + 1) + 47) +
         4 * lcaCost (2 * (hist.length + 1) + 47) +
         4 * dictCost + 29) := by
  have hcorr := ((stIncrModule (α := α)).realize
    (withStoreImpl (pairImpl (pairImpl R_cp R_lca) R_ed)
      (STMetaKey α) (STMetaVal α))).correct_client hr hv hexec
  have hbd := Bound.client (thm_strie R_cp R_lca R_ed B_cp B_lca B_ed cpIncrCost lcaCost
    hmono_cp hmono_lca dictCost hcp hlca hed) hr hv hexec
  let ch : Trie α → IncrSuffixTreeOp α → ℕ := fun T _ ↦
    10 * cpIncrCost (8 * T.nodes.card + 47) +
    4 * lcaCost (2 * T.nodes.card + 47) +
    4 * dictCost + 29
  have haux : ∀ (s : Trie α) (ops : List (IncrSuffixTreeOp α)),
      (incrSuffixTreeSpec α).totalCost ch s ops ≤
        ops.length *
          (10 * cpIncrCost (8 * (s.nodes.card + ops.length) + 47) +
           4 * lcaCost (2 * (s.nodes.card + ops.length) + 47) +
           4 * dictCost + 29) := by
    intro s ops
    induction ops generalizing s with
    | nil => simp [StateTransitionSpec.totalCost]
    | cons o os ih =>
      simp only [StateTransitionSpec.totalCost, List.length_cons, Nat.add_mul, Nat.one_mul]
      set s₁ := ((incrSuffixTreeSpec α).stepFn s o).1
      have hs₁_le : s₁.nodes.card ≤ s.nodes.card + 1 := by
        cases o with
        | insertLeaf u ch =>
          change (dynamicSuffixTreeStepFn s (.insertLeaf u ch)).1.nodes.card ≤ s.nodes.card + 1
          rw [dynamicSuffixTreeStepFn_insertLeaf]
          split_ifs with hu
          · rw [Trie.insertLeaf_nodes]; exact Finset.card_insert_le _ _
          · exact Nat.le_succ _
        | queryNodes => exact Nat.le_succ _
        | queryParent _ => exact Nat.le_succ _
        | queryLca _ _ => exact Nat.le_succ _
      have h1_cp : cpIncrCost (8 * s.nodes.card + 47) ≤
          cpIncrCost (8 * (s.nodes.card + (os.length + 1)) + 47) := hmono_cp (by omega)
      have h1_lca : lcaCost (2 * s.nodes.card + 47) ≤
          lcaCost (2 * (s.nodes.card + (os.length + 1)) + 47) := hmono_lca (by omega)
      have h2_cp : cpIncrCost (8 * (s₁.nodes.card + os.length) + 47) ≤
          cpIncrCost (8 * (s.nodes.card + (os.length + 1)) + 47) := hmono_cp (by omega)
      have h2_lca : lcaCost (2 * (s₁.nodes.card + os.length) + 47) ≤
          lcaCost (2 * (s.nodes.card + (os.length + 1)) + 47) := hmono_lca (by omega)
      have hih := ih s₁
      have hmul : os.length *
          (10 * cpIncrCost (8 * (s₁.nodes.card + os.length) + 47) +
           4 * lcaCost (2 * (s₁.nodes.card + os.length) + 47) + 4 * dictCost + 29) ≤
          os.length *
          (10 * cpIncrCost (8 * (s.nodes.card + (os.length + 1)) + 47) +
           4 * lcaCost (2 * (s.nodes.card + (os.length + 1)) + 47) + 4 * dictCost + 29) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [ch] at hih ⊢
      omega
  have hroot_card : (Trie.rootOnly (α := α)).nodes.card = 1 := by simp
  have hcost := haux Trie.rootOnly ((incrSuffixTreeSpec α).clientHistory Trie.rootOnly p)
  rw [hroot_card, Nat.add_comm 1 _] at hcost
  exact ⟨hcorr.1, hcorr.2, hbd.trans hcost⟩

end STModulesAndTheorems

end Papers.arxiv_2601_16485
