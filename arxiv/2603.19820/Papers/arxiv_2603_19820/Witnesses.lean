module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvio G. Amparore, "Range-Based Set
   Reconciliation via Range-Summarizable Order-Statistics Stores", arXiv:2603.19820,
   https://arxiv.org/abs/2603.19820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19820.Bounds

/-!
# Non-Degenerate Joint Non-Vacuity Witnesses

Concrete, non-degenerate joint non-vacuity witnesses for the aggregate-augmented B+-tree RSOS
realization (Theorem 5.2), complete two-peer RBSR execution (Proposition 4.1), and
execution-sensitive cost bounds (Appendix B) of Elvio G. Amparore, *"Range-Based Set
Reconciliation via Range-Summarizable Order-Statistics Stores"* (`arXiv:2603.19820`).

## Main results

- `witness_multilevel_store`: constructs a multi-level (`height ≥ 2`) aggregate-augmented B+-tree
  of minimum degree `t = 2` (page capacity `B = 4`) via `insertStoreM` and updates it via
  `deleteStoreM`, verifying `StoreInv`, exact `toFinset`, and exact `rootAgg`.
- `witness_rbsr_execution`: executes `runRBSR` to completion over two multi-level (`height ≥ 2`)
  aggregate-augmented B+-tree stores with an unconditionally collision-free summary map
  (`φ(x) = 2 ^ x`), exercising `Split`, `Skip`, and `IdList` nodes (`1 ≤ I`, `1 ≤ L_skip`,
  `1 ≤ L_id`), recovering `Δ(X, Y) = {4, 5}`, and satisfying Theorem B.3.

## References

- E. G. Amparore, *Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores*,
  arXiv:2603.19820 (2026).
-/

public section

namespace Papers.arxiv_2603_19820

section Witnesses

/-- Helper: inserting a list of keys into an `AugBPlusStore` via `insertStoreM`. -/
private def insertMany (t : ℕ) {M : Type} [AddMonoid M] (φ : ℕ → M)
    (s : AugBPlusStore ℕ M) : List ℕ → AugBPlusStore ℕ M
  | [] => s
  | x :: xs => insertMany t φ (AugBPlusTree.insertStoreM t φ s x).ret xs

private theorem storeInv_insertMany {t : ℕ} {M : Type} [AddMonoid M] (φ : ℕ → M)
    {s : AugBPlusStore ℕ M} (hs : AugBPlusTree.StoreInv t φ s) (xs : List ℕ) :
    AugBPlusTree.StoreInv t φ (insertMany t φ s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x tl ih => exact ih (AugBPlusTree.storeInv_insertStoreM hs x)

private theorem toFinset_insertMany {t : ℕ} {M : Type} [AddMonoid M] (φ : ℕ → M)
    {s : AugBPlusStore ℕ M} (hs : AugBPlusTree.StoreInv t φ s) (xs : List ℕ) :
    (insertMany t φ s xs).tree.toFinset = s.tree.toFinset ∪ xs.toFinset := by
  induction xs generalizing s with
  | nil => simp [insertMany]
  | cons x tl ih =>
    rw [insertMany, ih (AugBPlusTree.storeInv_insertStoreM hs x),
      AugBPlusTree.toFinset_insertStoreM hs x]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
    tauto

/-- **Joint non-vacuity witness 1**: a multi-level (`height ≥ 2`) aggregate-augmented B+-tree
store of minimum degree `t = 2` (page capacity `B = 4`) built via `insertStoreM` and updated via
`deleteStoreM`, satisfying `StoreInv`, exact `toFinset`, exact `rootAgg`, and Theorem 5.2. -/
theorem witness_multilevel_store :
    ∃ s₅ s₄ : AugBPlusStore ℕ ℕ,
      AugBPlusTree.StoreInv 2 id s₅ ∧
      AugBPlusTree.StoreInv 2 id s₄ ∧
      2 ≤ s₅.tree.height ∧
      s₅.tree.toFinset = {10, 20, 30, 40, 50} ∧
      s₄.tree.toFinset = {10, 30, 40, 50} ∧
      s₅.rootAgg = ⟨5, 150⟩ ∧
      s₄.rootAgg = ⟨4, 130⟩ := by
  let s₅ := insertMany 2 id AugBPlusTree.emptyStore [10, 20, 30, 40, 50]
  have hs₅ : AugBPlusTree.StoreInv 2 id s₅ :=
    storeInv_insertMany id (AugBPlusTree.storeInv_empty (le_refl 2) id) [10, 20, 30, 40, 50]
  have hfin₅ : s₅.tree.toFinset = {10, 20, 30, 40, 50} := by
    rw [toFinset_insertMany id (AugBPlusTree.storeInv_empty (le_refl 2) id)]
    ext x
    simp [AugBPlusTree.toFinset_emptyStore]
  let s₄ := (AugBPlusTree.deleteStoreM 2 id s₅ 20).ret
  have hs₄ : AugBPlusTree.StoreInv 2 id s₄ := AugBPlusTree.storeInv_deleteStoreM hs₅ 20
  have hfin₄ : s₄.tree.toFinset = {10, 30, 40, 50} := by
    rw [AugBPlusTree.toFinset_deleteStoreM hs₅ 20, hfin₅]
    decide
  have hh₅ : 2 ≤ s₅.tree.height := by
    have hcard : s₅.tree.toFinset.card = 5 := by rw [hfin₅]; decide
    have hthm := (theorem_5_2_exact (le_refl 2) id hs₅).2.2.2.2.2.2.2 (by omega)
    have hlog : Nat.log (2 * 2) 5 = 1 := by decide
    rw [hcard, hlog] at hthm
    omega
  have hagg₅ : s₅.rootAgg = ⟨5, 150⟩ := by
    have h1 := hs₅.rootAgg_eq
    rw [← AugBPlusTree.sort_toFinset_eq_toList hs₅.wf.bptree.sorted, ← rangeAggregate_eq_list,
      hfin₅] at h1
    rw [h1]
    ext
    · rw [rangeAggregate_count]; decide
    · rw [rangeAggregate_summary, summary_eq_sum]; decide
  have hagg₄ : s₄.rootAgg = ⟨4, 130⟩ := by
    have h1 := hs₄.rootAgg_eq
    rw [← AugBPlusTree.sort_toFinset_eq_toList hs₄.wf.bptree.sorted, ← rangeAggregate_eq_list,
      hfin₄] at h1
    rw [h1]
    ext
    · rw [rangeAggregate_count]; decide
    · rw [rangeAggregate_summary, summary_eq_sum]; decide
  exact ⟨s₅, s₄, hs₅, hs₄, hh₅, hfin₅, hfin₄, hagg₅, hagg₄⟩

private theorem sum_range_two_pow (n : ℕ) : ∑ x ∈ Finset.range n, 2 ^ x = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Elementary binary uniqueness: two finite subsets of `ℕ` with equal sums of `2 ^ x` are equal.
Used to construct an unconditionally collision-free summary map in `witness_rbsr_execution`. -/
private theorem finset_eq_of_sum_two_pow_eq :
    ∀ n : ℕ, ∀ S T : Finset ℕ,
      (∀ x ∈ S, x < n) → (∀ x ∈ T, x < n) →
      (∑ x ∈ S, 2 ^ x) = (∑ x ∈ T, 2 ^ x) → S = T
  | 0, S, T, hS, hT, _ => by
    ext x
    exact ⟨fun hx ↦ absurd (hS x hx) (Nat.not_lt_zero _),
      fun hx ↦ absurd (hT x hx) (Nat.not_lt_zero _)⟩
  | n + 1, S, T, hS, hT, hsum => by
    have hbound : ∀ U : Finset ℕ, (∀ x ∈ U, x < n) → (∑ x ∈ U, 2 ^ x) < 2 ^ n := by
      intro U hU
      have hsub : U ⊆ Finset.range n := fun x hx ↦ Finset.mem_range.mpr (hU x hx)
      calc (∑ x ∈ U, 2 ^ x) ≤ ∑ x ∈ Finset.range n, 2 ^ x :=
            Finset.sum_le_sum_of_subset hsub
        _ = 2 ^ n - 1 := sum_range_two_pow n
        _ < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) (by omega)
    let S' := S.erase n
    let T' := T.erase n
    have hS' : ∀ x ∈ S', x < n := fun x hx ↦ by
      have h1 := hS x (Finset.mem_of_mem_erase hx)
      have h2 := Finset.ne_of_mem_erase hx
      omega
    have hT' : ∀ x ∈ T', x < n := fun x hx ↦ by
      have h1 := hT x (Finset.mem_of_mem_erase hx)
      have h2 := Finset.ne_of_mem_erase hx
      omega
    have hS'_lt := hbound S' hS'
    have hT'_lt := hbound T' hT'
    by_cases hnS : n ∈ S <;> by_cases hnT : n ∈ T
    · have hS_eq : ∑ x ∈ S, 2 ^ x = 2 ^ n + ∑ x ∈ S', 2 ^ x :=
        (Finset.add_sum_erase S (fun x ↦ 2 ^ x) hnS).symm
      have hT_eq : ∑ x ∈ T, 2 ^ x = 2 ^ n + ∑ x ∈ T', 2 ^ x :=
        (Finset.add_sum_erase T (fun x ↦ 2 ^ x) hnT).symm
      have hsub_eq : S' = T' :=
        finset_eq_of_sum_two_pow_eq n S' T' hS' hT' (by omega)
      ext x
      by_cases hxn : x = n
      · subst hxn; exact ⟨fun _ ↦ hnT, fun _ ↦ hnS⟩
      · have := Finset.ext_iff.mp hsub_eq x
        simpa [S', T', Finset.mem_erase, hxn] using this
    · have hS_eq : ∑ x ∈ S, 2 ^ x = 2 ^ n + ∑ x ∈ S', 2 ^ x :=
        (Finset.add_sum_erase S (fun x ↦ 2 ^ x) hnS).symm
      have hT_eq : T' = T := Finset.erase_eq_of_notMem hnT
      rw [hT_eq] at hT'_lt
      omega
    · have hT_eq : ∑ x ∈ T, 2 ^ x = 2 ^ n + ∑ x ∈ T', 2 ^ x :=
        (Finset.add_sum_erase T (fun x ↦ 2 ^ x) hnT).symm
      have hS_eq : S' = S := Finset.erase_eq_of_notMem hnS
      rw [hS_eq] at hS'_lt
      omega
    · have hS_eq : S' = S := Finset.erase_eq_of_notMem hnS
      have hT_eq : T' = T := Finset.erase_eq_of_notMem hnT
      rw [hS_eq] at hS'
      rw [hT_eq] at hT'
      exact finset_eq_of_sum_two_pow_eq n S T hS' hT' hsum

/-- Unconditional collision-freeness of `φ(x) = 2 ^ x` on finite subsets of `ℕ`: equal range
aggregates imply equal range slices (`SoundSkip` holds for every `[l, u)`). -/
private theorem soundSkip_two_pow (X Y : Finset ℕ) (l u : Bound ℕ) :
    SoundSkip (fun x : ℕ ↦ 2 ^ x) id X Y l u := by
  refine SoundSkip.of_imp fun heq ↦ ?_
  have hsum : (∑ x ∈ rangeSlice X l u, 2 ^ x) = (∑ x ∈ rangeSlice Y l u, 2 ^ x) := by
    have h := congrArg RangeAggregate.summary heq
    simpa [rangeAggregate_summary, summary_eq_sum] using h
  let n := ((rangeSlice X l u ∪ rangeSlice Y l u).sup id) + 1
  refine finset_eq_of_sum_two_pow_eq n _ _ ?_ ?_ hsum
  · intro x hx
    have hle : x ≤ (rangeSlice X l u ∪ rangeSlice Y l u).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_left _ hx)
    omega
  · intro x hx
    have hle : x ≤ (rangeSlice X l u ∪ rangeSlice Y l u).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_right _ hx)
    omega

/-- Helper: a reconciliation tree with zero `IdList` leaves resolves to `∅`. -/
private theorem resolvedDiff_eq_empty_of_no_idList {M' : Type} [AddMonoid M'] {φ : ℕ → M'}
    (OX OY : RSOS ℕ M' φ) (sX : OX.State) (sY : OY.State) :
    ∀ U : ReconTree ℕ, U.numIdListLeaves = 0 → U.resolvedDiff OX OY sX sY = ∅
  | .skip _ _ _, _ => ReconTree.resolvedDiff_skip OX OY sX sY _ _ _
  | .idList _ _ _ _, hU => by simp at hU
  | .split _ _ _ cs, hU => by
    simp only [ReconTree.numIdListLeaves_split, List.sum_eq_zero_iff, List.mem_map] at hU
    rw [ReconTree.resolvedDiff_split]
    have hcz : ∀ c ∈ cs, c.resolvedDiff OX OY sX sY = ∅ := fun c hc ↦
      resolvedDiff_eq_empty_of_no_idList OX OY sX sY c (hU c.numIdListLeaves ⟨c, hc, rfl⟩)
    clear hU
    induction cs with
    | nil => rfl
    | cons c tl iht =>
      simp only [List.foldr_cons, hcz c (List.mem_cons_self ..),
        iht fun d hd ↦ hcz d (List.mem_cons_of_mem _ hd), Finset.empty_union]

/-- Sorting `{1, 2, 3, 4}` yields `[1, 2, 3, 4]`. -/
private theorem sort_1234 : ({1, 2, 3, 4} : Finset ℕ).sort (· ≤ ·) = [1, 2, 3, 4] := by
  have hp : ([1, 2, 3, 4] : List ℕ).Pairwise (· < ·) := by decide
  have hnodup : ([1, 2, 3, 4] : List ℕ).Nodup := hp.imp fun h ↦ h.ne
  have hperm : List.Perm (({1, 2, 3, 4} : Finset ℕ).sort (· ≤ ·)) [1, 2, 3, 4] := by
    rw [List.perm_ext_iff_of_nodup (({1, 2, 3, 4} : Finset ℕ).sort_nodup (· ≤ ·)) hnodup]
    intro x
    simp
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl _))
    (pairwise_lt_sort ({1, 2, 3, 4} : Finset ℕ)) hp

/-- **Joint non-vacuity witness 2**: a complete, non-degenerate two-peer RBSR execution over
multi-level (`height ≥ 2`) aggregate-augmented B+-tree RSOS stores (`t_deg = 2`, `b = 2`,
`t_thr = 1`, `X = {1, 2, 3, 4}`, `Y = {1, 2, 3, 5}`) that:
- builds both multi-level stores via `insertStoreM`;
- runs `runRBSR` to completion under `SoundSkip`;
- exercises `Split`, `Skip`, and `IdList` nodes (`1 ≤ I`, `1 ≤ L_skip`, `1 ≤ L_id`);
- recovers the exact symmetric difference `Δ(X, Y) = {4, 5}` (Proposition 4.1);
- satisfies Theorem B.3 on the produced `ReconRun`. -/
theorem witness_rbsr_execution :
    let φ : ℕ → ℕ := fun x ↦ 2 ^ x
    let O := augBPlusTreeTimedRSOS 2 (le_refl 2) φ
    ∃ R : ReconRun ℕ ℕ (RangeAggregate ℕ) 2 (le_refl 2) φ id,
      R.b = 2 ∧
      R.t_thr = 1 ∧
      2 ≤ R.sX.1.tree.height ∧
      2 ≤ R.sY.1.tree.height ∧
      R.sX.1.tree.toFinset = {1, 2, 3, 4} ∧
      R.sY.1.tree.toFinset = {1, 2, 3, 5} ∧
      1 ≤ R.tree.numInternal ∧
      1 ≤ R.tree.numSkipLeaves ∧
      1 ≤ R.tree.numIdListLeaves ∧
      R.tree.resolvedDiff O.toRSOS O.toRSOS R.sX.1 R.sY.1 = {4, 5} ∧
      R.cost ≤ 88 * 2 * (R.b + R.t_thr) * (R.tree.numQueries * R.height) := by
  let φ : ℕ → ℕ := fun x ↦ 2 ^ x
  let sX := insertMany 2 φ AugBPlusTree.emptyStore [1, 2, 3, 4]
  let sY := insertMany 2 φ AugBPlusTree.emptyStore [1, 2, 3, 5]
  have hsX : AugBPlusTree.StoreInv 2 φ sX :=
    storeInv_insertMany φ (AugBPlusTree.storeInv_empty (le_refl 2) φ) [1, 2, 3, 4]
  have hsY : AugBPlusTree.StoreInv 2 φ sY :=
    storeInv_insertMany φ (AugBPlusTree.storeInv_empty (le_refl 2) φ) [1, 2, 3, 5]
  have hfinX : sX.tree.toFinset = {1, 2, 3, 4} := by
    rw [toFinset_insertMany φ (AugBPlusTree.storeInv_empty (le_refl 2) φ)]
    ext x; simp [AugBPlusTree.toFinset_emptyStore]
  have hfinY : sY.tree.toFinset = {1, 2, 3, 5} := by
    rw [toFinset_insertMany φ (AugBPlusTree.storeInv_empty (le_refl 2) φ)]
    ext x; simp [AugBPlusTree.toFinset_emptyStore]
  have hhX : 2 ≤ sX.tree.height := by
    have hcard : sX.tree.toFinset.card = 4 := by rw [hfinX]; decide
    have hthm := (theorem_5_2_exact (le_refl 2) φ hsX).2.2.2.2.2.2.2 (by omega)
    have hlog : Nat.log (2 * 2) 4 = 1 := by decide
    rw [hcard, hlog] at hthm
    omega
  have hhY : 2 ≤ sY.tree.height := by
    have hcard : sY.tree.toFinset.card = 4 := by rw [hfinY]; decide
    have hthm := (theorem_5_2_exact (le_refl 2) φ hsY).2.2.2.2.2.2.2 (by omega)
    have hlog : Nat.log (2 * 2) 4 = 1 := by decide
    rw [hcard, hlog] at hthm
    omega
  let T := runRBSR (augBPlusTreeRSOS 2 (le_refl 2) φ) (augBPlusTreeRSOS 2 (le_refl 2) φ)
    sX sY hsX hsY id 2 1 (le_refl 2) (le_refl 1) .x ⊥ ⊤ bot_le
  have hval : T.Valid (augBPlusTreeRSOS 2 (le_refl 2) φ) (augBPlusTreeRSOS 2 (le_refl 2) φ)
      sX sY id 2 1 :=
    runRBSR_valid (augBPlusTreeRSOS 2 (le_refl 2) φ) (augBPlusTreeRSOS 2 (le_refl 2) φ)
      sX sY hsX hsY id 2 1 (le_refl 2) (le_refl 1) .x ⊥ ⊤ bot_le
  have hcorr : T.resolvedDiff (augBPlusTreeRSOS 2 (le_refl 2) φ)
      (augBPlusTreeRSOS 2 (le_refl 2) φ) sX sY = {4, 5} := by
    rw [runRBSR_correct (augBPlusTreeRSOS 2 (le_refl 2) φ) (augBPlusTreeRSOS 2 (le_refl 2) φ)
      sX sY hsX hsY id 2 1 (le_refl 2) (le_refl 1) .x (fun l u ↦ soundSkip_two_pow _ _ l u)]
    change symmDiff sX.tree.toFinset sY.tree.toFinset = {4, 5}
    rw [hfinX, hfinY]
    decide
  have hroot_aggX : (augBPlusTreeRSOS 2 (le_refl 2) φ).aggregate sX ⊥ ⊤ = ⟨4, 30⟩ := by
    rw [(augBPlusTreeRSOS 2 (le_refl 2) φ).aggregate_spec sX hsX ⊥ ⊤]
    change rangeAggregate φ (rangeSlice sX.tree.toFinset ⊥ ⊤) = ⟨4, 30⟩
    rw [hfinX, rangeSlice_bot_top]
    ext
    · rw [rangeAggregate_count]; decide
    · rw [rangeAggregate_summary, summary_eq_sum]; decide
  have hroot_aggY : (augBPlusTreeRSOS 2 (le_refl 2) φ).aggregate sY ⊥ ⊤ = ⟨4, 46⟩ := by
    rw [(augBPlusTreeRSOS 2 (le_refl 2) φ).aggregate_spec sY hsY ⊥ ⊤]
    change rangeAggregate φ (rangeSlice sY.tree.toFinset ⊥ ⊤) = ⟨4, 46⟩
    rw [hfinY, rangeSlice_bot_top]
    ext
    · rw [rangeAggregate_count]; decide
    · rw [rangeAggregate_summary, summary_eq_sum]; decide
  have hcut_eq : splitByRank (augBPlusTreeRSOS 2 (le_refl 2) φ) sX ⊥ ⊤ 2 =
      [⊥, Bound.ofKey 3, ⊤] := by
    have hm : (rangeSlice ((augBPlusTreeRSOS 2 (le_refl 2) φ).toFinset sX) ⊥ ⊤).card ≠ 0 := by
      change (rangeSlice sX.tree.toFinset ⊥ ⊤).card ≠ 0
      rw [hfinX, rangeSlice_bot_top]; decide
    rw [splitByRank_eq_normalizeCuts (augBPlusTreeRSOS 2 (le_refl 2) φ) hsX bot_le (by omega) hm]
    set P := canonicalBalancedPartition ((augBPlusTreeRSOS 2 (le_refl 2) φ).toFinset sX)
      (l := (⊥ : Bound ℕ)) (u := ⊤) bot_le (b := 2) (by omega)
    have hc0 : P.cut 0 = ⊥ := P.cut_zero
    have hc2 : P.cut (Fin.last 2) = ⊤ := P.cut_last
    have hc1 : P.cut ⟨1, by omega⟩ = Bound.ofKey 3 := by
      rw [canonicalBalancedPartition_cut_interior _ bot_le (b := 2) (by omega) hm
        (j := ⟨1, by omega⟩) (by decide) (by decide)]
      have hcard4 : (rangeSlice ((augBPlusTreeRSOS 2 (le_refl 2) φ).toFinset sX) ⊥ ⊤).card = 4 := by
        change (rangeSlice sX.tree.toFinset ⊥ ⊤).card = 4
        rw [hfinX, rangeSlice_bot_top]; decide
      have hrank0 : setRank ((augBPlusTreeRSOS 2 (le_refl 2) φ).toFinset sX) ⊥ = 0 := by
        change setRank sX.tree.toFinset ⊥ = 0
        rw [setRank_eq_card_filter, hfinX]; decide
      have hsel_eq : setSelect? ((augBPlusTreeRSOS 2 (le_refl 2) φ).toFinset sX)
          (setRank ((augBPlusTreeRSOS 2 (le_refl 2) φ).toFinset sX) ⊥ +
            1 * (rangeSlice ((augBPlusTreeRSOS 2 (le_refl 2) φ).toFinset sX) ⊥ ⊤).card / 2) =
          some 3 := by
        rw [hrank0, hcard4]
        change setSelect? sX.tree.toFinset (0 + 1 * 4 / 2) = some 3
        rw [setSelect?_eq_getElem?, hfinX, sort_1234]
        rfl
      have hsel_some := setSelect?_eq_some
        (setSelect_add_setRank_mem_rangeSlice (X := (augBPlusTreeRSOS 2 (le_refl 2) φ).toFinset sX)
          (l := (⊥ : Bound ℕ)) (u := ⊤) bot_le (quantile_lt_card (j := 1) (b := 2) (by omega)
            (by omega) hm)).1
      rw [hsel_eq] at hsel_some
      exact congrArg Bound.ofKey (Option.some.inj hsel_some.symm)
    have hofFn : List.ofFn P.cut = [⊥, Bound.ofKey 3, ⊤] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      exact congrArg (· :: _) hc0 ▸ congrArg (fun a ↦ _ :: a :: _) hc1 ▸
        congrArg (fun a ↦ _ :: _ :: [a]) hc2
    rw [hofFn]
    have hlt1 : (⊥ : Bound ℕ) < Bound.ofKey 3 := Bound.bot_lt_ofKey 3
    have hlt2 : Bound.ofKey 3 < (⊤ : Bound ℕ) := Bound.ofKey_lt_top 3
    simp [normalizeCuts_cons_cons, normalizeCuts_singleton, hlt1.ne, hlt2.ne]
  have hroot_resp : respond (augBPlusTreeRSOS 2 (le_refl 2) φ) sX id ⊥ ⊤
      (id ((augBPlusTreeRSOS 2 (le_refl 2) φ).aggregate sY ⊥ ⊤)) 2 1 =
      Response.split (summarizeRanges (augBPlusTreeRSOS 2 (le_refl 2) φ) sX id
        (consecutiveRanges [⊥, Bound.ofKey 3, ⊤])) := by
    rw [respond_eq_split_of_gt, hcut_eq]
    · rw [hroot_aggX, hroot_aggY]
      intro h
      have hsum := congrArg RangeAggregate.summary h
      simp at hsum
    · rw [hroot_aggX]; decide
  obtain ⟨cs, hT_eq, hcs_mem⟩ := runRBSR_split_x (augBPlusTreeRSOS 2 (le_refl 2) φ)
    (augBPlusTreeRSOS 2 (le_refl 2) φ) sX sY hsX hsY id 2 1 (le_refl 2) (le_refl 1)
    ⊥ ⊤ bot_le hroot_resp
  have hI : 1 ≤ T.numInternal := by
    dsimp only [T]
    rw [hT_eq]
    simp
  have hLid : 1 ≤ T.numIdListLeaves := by
    by_contra h0
    have h0' : T.numIdListLeaves = 0 := by omega
    have hempty := resolvedDiff_eq_empty_of_no_idList (augBPlusTreeRSOS 2 (le_refl 2) φ)
      (augBPlusTreeRSOS 2 (le_refl 2) φ) sX sY T h0'
    rw [hcorr] at hempty
    have : (4 : ℕ) ∈ ({4, 5} : Finset ℕ) := by decide
    rw [hempty] at this
    exact Finset.notMem_empty 4 this
  have hLskip : 1 ≤ T.numSkipLeaves := by
    have hfirst_mem : (⊥, Bound.ofKey 3,
        id ((augBPlusTreeRSOS 2 (le_refl 2) φ).aggregate sX ⊥ (Bound.ofKey 3))) ∈
        summarizeRanges (augBPlusTreeRSOS 2 (le_refl 2) φ) sX id
          (consecutiveRanges [⊥, Bound.ofKey 3, ⊤]) := by
      simp [consecutiveRanges_cons_cons, summarizeRanges_cons]
    obtain ⟨hr, hchild_in⟩ := hcs_mem _ hfirst_mem
    have hskip_child : respond (augBPlusTreeRSOS 2 (le_refl 2) φ) sY id ⊥ (Bound.ofKey 3)
        (id ((augBPlusTreeRSOS 2 (le_refl 2) φ).aggregate sX ⊥ (Bound.ofKey 3))) 2 1 =
        Response.skip ⊥ (Bound.ofKey 3) := by
      apply respond_eq_skip_of_fp_eq
      rw [(augBPlusTreeRSOS 2 (le_refl 2) φ).aggregate_spec sY hsY ⊥ (Bound.ofKey 3),
        (augBPlusTreeRSOS 2 (le_refl 2) φ).aggregate_spec sX hsX ⊥ (Bound.ofKey 3)]
      have heq : rangeSlice sY.tree.toFinset ⊥ (Bound.ofKey 3) =
          rangeSlice sX.tree.toFinset ⊥ (Bound.ofKey 3) := by
        rw [hfinX, hfinY]
        ext x
        simp only [mem_rangeSlice, Finset.mem_insert, Finset.mem_singleton, bot_le, true_and,
          Bound.ofKey_lt_ofKey]
        omega
      simp [heq]
    have hchild_eq := runRBSR_eq_skip_y (augBPlusTreeRSOS 2 (le_refl 2) φ)
      (augBPlusTreeRSOS 2 (le_refl 2) φ) sX sY hsX hsY id 2 1 (le_refl 2) (le_refl 1)
      ⊥ (Bound.ofKey 3) hr hskip_child
    rw [hchild_eq] at hchild_in
    dsimp only [T]
    rw [hT_eq, ReconTree.numSkipLeaves_split]
    have h1 : (ReconTree.skip .y ⊥ (Bound.ofKey 3)).numSkipLeaves ≤
        (cs.map ReconTree.numSkipLeaves).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_, hchild_in, rfl⟩)
    simpa using h1
  let R : ReconRun ℕ ℕ (RangeAggregate ℕ) 2 (le_refl 2) φ id :=
    ⟨⟨sX, hsX⟩, ⟨sY, hsY⟩, 2, Nat.le_succ 1, 1, T, hval⟩
  refine ⟨R, rfl, rfl, hhX, hhY, hfinX, hfinY, hI, hLskip, hLid, hcorr, ?_⟩
  exact theorem_B_3_bounded_threshold_exact (le_refl 2) φ hsX hsY id R.hb hval

end Witnesses

end Papers.arxiv_2603_19820
