module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, "Verification of Stochastic
   Dominance Envy-Freeness in Time Proportional to Input Size", arXiv:2606.16816,
   https://arxiv.org/abs/2606.16816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16816.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# Algorithm 1, Invariant 1, and Functional Correctness

This module formalizes Algorithm 1 (`alg:sdef1_verify`, `main.tex:362-412`), Invariant 1
(`inv:1`, `main.tex:295-316`), and the correctness part of Theorem 1 (`main.tex:288-320`) from
`arXiv:2606.16816`.

## Main definitions

* `AgentState`, `OuterState`: the arrays `dirty` and `count`, the running maximum counter `ptr`,
  and the violation flag `violates` / acceptance flag `ok`.
* `innerStep`, `runInner`, `finalizeAgent`, `runAgent`, `runOuter`, `verifyAllocation`:
  functional formalization of Algorithm 1 parameterized by `sdef : Bool` (`true` for SD-EF,
  `false` for SD-EF1).
* `prefixGoods`, `firstGood`, `effBundle`: prefix sets of an agent's ordered weak-preference list,
  the first (most preferred) good in another agent's nonempty bundle, and the effective compared
  bundle (`A_j` for SD-EF, `A_j \ {firstGood}` for SD-EF1).

## Main results

* `ptr_nat_eq_int_check`: proves that maintaining `ptr : ℕ` initialized at `0` produces the exact
  same prefix-dominance comparisons as maintaining `ptr : ℤ` initialized at `-1` (`main.tex:380`).
* `invariant1_holds`: formalizes Invariant 1 (`inv:1`, `main.tex:295-316`) across all three cases
  (Case 1: `j = i`; Case 2: `j ≠ i`, SD-EF; Case 3: `j ≠ i`, SD-EF1) at every tier boundary.
* `verifyAllocation_sdef_iff`: `verifyAllocation true I = true ↔ I.IsSDEF`.
* `verifyAllocation_sdef1_iff`: `verifyAllocation false I = true ↔ I.IsSDEF1`.
-/

public section

namespace Papers.arxiv_2606_16816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Prefix sets, first-encountered goods, and effective bundles -/

/-- The first `t` goods in ordered weak preference `o`: `{g | (o.order.symm g).val < t}`. -/
def prefixGoods {m : ℕ} (o : OrderedWeakPreference m) (t : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun g : Fin m ↦ (o.order.symm g).val < t

theorem mem_prefixGoods {m : ℕ} (o : OrderedWeakPreference m) (t : ℕ) (g : Fin m) :
    g ∈ prefixGoods o t ↔ (o.order.symm g).val < t := by
  simp [prefixGoods]

@[simp]
theorem prefixGoods_zero {m : ℕ} (o : OrderedWeakPreference m) : prefixGoods o 0 = ∅ := by
  ext g
  simp [mem_prefixGoods]

theorem prefixGoods_all {m : ℕ} (o : OrderedWeakPreference m) : prefixGoods o m = Finset.univ := by
  ext g
  simp [mem_prefixGoods]

theorem prefixGoods_succ {m : ℕ} (o : OrderedWeakPreference m) {t : ℕ} (ht : t < m) :
    prefixGoods o (t + 1) = insert (o.order ⟨t, ht⟩) (prefixGoods o t) := by
  ext g
  simp only [mem_prefixGoods, Finset.mem_insert]
  constructor
  · intro hlt
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with hEq | hlt'
    · left
      have hfin : o.order.symm g = ⟨t, ht⟩ := Fin.ext hEq
      simpa using congrArg o.order hfin
    · exact Or.inr hlt'
  · rintro (rfl | hlt')
    · simp
    · omega

theorem notMem_prefixGoods_self {m : ℕ} (o : OrderedWeakPreference m) {t : ℕ} (ht : t < m) :
    o.order ⟨t, ht⟩ ∉ prefixGoods o t := by
  simp [mem_prefixGoods]

theorem prefixGoods_eq_upperContour_of_isTierEnd {m : ℕ} (o : OrderedWeakPreference m)
    {k : Fin m} (hk : o.IsTierEnd k) :
    prefixGoods o (k.val + 1) = o.toWeakPreference.upperContour (o.order k) := by
  ext g
  rw [mem_prefixGoods, o.mem_upperContour_of_isTierEnd hk, Fin.le_iff_val_le_val]
  exact Nat.lt_succ_iff

/-- The first good of a nonempty bundle `A_j` encountered while iterating through agent `i`'s
preference list `I.prefs i`. -/
def firstGood (I : VerificationInstance) (i j : Fin I.n) (hne : (I.alloc.bundle j).Nonempty) :
    Fin I.m :=
  (I.prefs i).order (((I.alloc.bundle j).image (I.prefs i).order.symm).min' (hne.image _))

theorem firstGood_mem (I : VerificationInstance) (i j : Fin I.n)
    (hne : (I.alloc.bundle j).Nonempty) :
    firstGood I i j hne ∈ I.alloc.bundle j := by
  unfold firstGood
  have hmem := Finset.min'_mem ((I.alloc.bundle j).image (I.prefs i).order.symm) (hne.image _)
  obtain ⟨g, hg, hEq⟩ := Finset.mem_image.1 hmem
  rw [← hEq, Equiv.apply_symm_apply]
  exact hg

theorem firstGood_pos_le (I : VerificationInstance) (i j : Fin I.n)
    (hne : (I.alloc.bundle j).Nonempty) {g : Fin I.m} (hg : g ∈ I.alloc.bundle j) :
    (I.prefs i).order.symm (firstGood I i j hne) ≤ (I.prefs i).order.symm g := by
  unfold firstGood
  rw [Equiv.symm_apply_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hg)

/-- `firstGood I i j hne` is a most preferred good in `A_j` for agent `i`. -/
theorem firstGood_is_most_preferred (I : VerificationInstance) (i j : Fin I.n)
    (hne : (I.alloc.bundle j).Nonempty) :
    ¬ ∃ g' ∈ I.alloc.bundle j, (I.weakPrefs i).strict g' (firstGood I i j hne) := by
  rintro ⟨g', hg', hstrict⟩
  have hpos : (I.prefs i).order.symm (firstGood I i j hne) ≤ (I.prefs i).order.symm g' :=
    firstGood_pos_le I i j hne hg'
  have hrel : (I.weakPrefs i).rel (firstGood I i j hne) g' := by
    rw [VerificationInstance.weakPrefs_eq, OrderedWeakPreference.toWeakPreference_rel]
    exact (I.prefs i).tier_mono hpos
  exact ((I.weakPrefs i).strict_iff _ _).1 hstrict |>.2 hrel

theorem firstGood_mem_prefixGoods_iff (I : VerificationInstance) (i j : Fin I.n)
    (hne : (I.alloc.bundle j).Nonempty) (t : ℕ) :
    firstGood I i j hne ∈ prefixGoods (I.prefs i) t ↔
      (prefixGoods (I.prefs i) t ∩ I.alloc.bundle j).Nonempty := by
  constructor
  · intro hmem
    exact ⟨firstGood I i j hne, Finset.mem_inter.2 ⟨hmem, firstGood_mem I i j hne⟩⟩
  · rintro ⟨g, hg⟩
    rcases Finset.mem_inter.1 hg with ⟨hgP, hgJ⟩
    rw [mem_prefixGoods] at hgP ⊢
    have hle := Fin.le_iff_val_le_val.1 (firstGood_pos_le I i j hne hgJ)
    omega

/-- Effective compared bundle for agent `j` during agent `i`'s pass: `A_j` for SD-EF
(`sdef = true`), `A_i` when `j = i`, and `A_j \ {firstGood}` for `j ≠ i` under SD-EF1
(`sdef = false`). -/
def effBundle (sdef : Bool) (I : VerificationInstance) (i j : Fin I.n) : Finset (Fin I.m) :=
  if sdef ∨ j = i then
    I.alloc.bundle j
  else if h : (I.alloc.bundle j).Nonempty then
    I.alloc.bundle j \ {firstGood I i j h}
  else
    ∅

theorem effBundle_sdef (I : VerificationInstance) (i j : Fin I.n) :
    effBundle true I i j = I.alloc.bundle j := by
  simp [effBundle]

theorem effBundle_self (sdef : Bool) (I : VerificationInstance) (i : Fin I.n) :
    effBundle sdef I i i = I.alloc.bundle i := by
  simp [effBundle]

theorem effBundle_sdef1_ne (I : VerificationInstance) {i j : Fin I.n} (hji : j ≠ i)
    (hne : (I.alloc.bundle j).Nonempty) :
    effBundle false I i j = I.alloc.bundle j \ {firstGood I i j hne} := by
  simp [effBundle, hji, hne]

theorem effBundle_sdef1_empty (I : VerificationInstance) {i j : Fin I.n} (hji : j ≠ i)
    (hemp : I.alloc.bundle j = ∅) :
    effBundle false I i j = ∅ := by
  simp [effBundle, hji, hemp]

theorem card_prefixGoods_inter_effBundle_sdef1 (I : VerificationInstance) {i j : Fin I.n}
    (hji : j ≠ i) {t : ℕ} (hne_t : (prefixGoods (I.prefs i) t ∩ I.alloc.bundle j).Nonempty) :
    (prefixGoods (I.prefs i) t ∩ effBundle false I i j).card =
      (prefixGoods (I.prefs i) t ∩ I.alloc.bundle j).card - 1 := by
  have hne : (I.alloc.bundle j).Nonempty := hne_t.mono Finset.inter_subset_right
  rw [effBundle_sdef1_ne I hji hne]
  have hf_mem : firstGood I i j hne ∈ prefixGoods (I.prefs i) t ∩ I.alloc.bundle j :=
    Finset.mem_inter.2 ⟨(firstGood_mem_prefixGoods_iff I i j hne t).2 hne_t,
      firstGood_mem I i j hne⟩
  have hEq : prefixGoods (I.prefs i) t ∩ (I.alloc.bundle j \ {firstGood I i j hne}) =
      (prefixGoods (I.prefs i) t ∩ I.alloc.bundle j).erase (firstGood I i j hne) := by
    ext g
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
    tauto
  rw [hEq, Finset.card_erase_of_mem hf_mem]

/-! ### Algorithm 1 (`alg:sdef1_verify`, `main.tex:362-412`) -/

/-- State maintained during a single agent's inner loop in Algorithm 1 (`main.tex:376-409`).
The `dirty` array uses 1-based agent stamps `i.val + 1` (with `0` meaning unvisited). -/
@[ext]
structure AgentState (n : ℕ) where
  /-- Lazy-initialization timestamp array `dirty`. -/
  dirty : Fin n → ℕ
  /-- Goods counter array `count`. -/
  count : Fin n → ℕ
  /-- Running maximum counter `ptr` among visited agents `j ≠ i` (`0` before any positive count).
  -/
  ptr : ℕ
  /-- Whether a prefix-dominance violation has been detected for the current agent. -/
  violates : Bool

/-- Maintaining `ptr : ℕ` initialized to `0` produces the exact same prefix-dominance checks as
Algorithm 1's signed `ptr : ℤ` initialized to `-1` (`main.tex:380`, `384`, `403`). -/
theorem ptr_nat_eq_int_check (c p : ℕ) (seen : Bool) :
    ((c : ℤ) < if seen then (p : ℤ) else -1) ↔ c < if seen then p else 0 := by
  cases seen <;> simp

/-- Initialization of an agent's pass in Algorithm 1 (`main.tex:377-380`). -/
def initAgentState {n : ℕ} (dirty count : Fin n → ℕ) (i : Fin n) : AgentState n where
  dirty := Function.update dirty i (i.val + 1)
  count := Function.update count i 0
  ptr := 0
  violates := false

/-- One iteration `k` of Algorithm 1's inner loop (`main.tex:382-402`) for agent `i`. -/
def innerStep (sdef : Bool) (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m)
    (st : AgentState I.n) : AgentState I.n :=
  let violates₁ := st.violates || ((I.prefs i).isStrictBreak k && decide (st.count i < st.ptr))
  let owner := I.owner ((I.prefs i).order k)
  let initVal : ℕ := if sdef then 1 else 0
  let cNew := if st.dirty owner ≠ i.val + 1 then initVal else st.count owner + 1
  let dirty' := Function.update st.dirty owner (i.val + 1)
  let count' := Function.update st.count owner cNew
  let ptr' := if owner ≠ i then max st.ptr cNew else st.ptr
  { dirty := dirty', count := count', ptr := ptr', violates := violates₁ }

/-- Executing the first `t` iterations (`0 ≤ t ≤ I.m`) of Algorithm 1's inner loop for agent `i`.
-/
def runInner (sdef : Bool) (I : VerificationInstance) (i : Fin I.n) (st : AgentState I.n) :
    (t : ℕ) → t ≤ I.m → AgentState I.n
  | 0, _ => st
  | t + 1, ht => innerStep sdef I i ⟨t, by omega⟩ (runInner sdef I i st t (by omega))

/-- End-of-list prefix-dominance check (`main.tex:403-405`). -/
def finalizeAgent {n : ℕ} (i : Fin n) (st : AgentState n) : AgentState n :=
  { st with violates := st.violates || decide (st.count i < st.ptr) }

/-- Full single-agent verification pass (`main.tex:377-405`). -/
def runAgent (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    (dirty count : Fin I.n → ℕ) : AgentState I.n :=
  finalizeAgent i (runInner sdef I i (initAgentState dirty count i) I.m le_rfl)

/-- State maintained across the outer loop over agents (`main.tex:374-410`). -/
@[ext]
structure OuterState (n : ℕ) where
  /-- Persistent timestamp array `dirty` (reused across agents via lazy initialization). -/
  dirty : Fin n → ℕ
  /-- Persistent goods counter array `count`. -/
  count : Fin n → ℕ
  /-- Whether all agents checked so far passed the prefix-dominance test. -/
  ok : Bool

/-- Executing the first `t` agents (`0 ≤ t ≤ I.n`) of Algorithm 1's outer loop (`main.tex:376-410`).
-/
def runOuter (sdef : Bool) (I : VerificationInstance) : (t : ℕ) → t ≤ I.n → OuterState I.n
  | 0, _ => { dirty := fun _ ↦ 0, count := fun _ ↦ 0, ok := true }
  | t + 1, ht =>
    let prev := runOuter sdef I t (by omega)
    if !prev.ok then
      prev
    else
      let st := runAgent sdef I ⟨t, by omega⟩ prev.dirty prev.count
      { dirty := st.dirty, count := st.count, ok := !st.violates }

/-- Top-level decision returned by Algorithm 1 (`alg:sdef1_verify`, `main.tex:362-412`):
`true` iff the allocation passes the SD-EF (`sdef = true`) or SD-EF1 (`sdef = false`) test. -/
def verifyAllocation (sdef : Bool) (I : VerificationInstance) : Bool :=
  (runOuter sdef I I.n le_rfl).ok

/-! ### Invariant 1 (`inv:1`, `main.tex:295-316`) and inductive proof -/

/-- Strong prefix invariant maintained by `runInner sdef I i` after processing the first `t` goods
of agent `i`'s ordered weak-preference list. -/
structure InnerLoopInvariant (sdef : Bool) (I : VerificationInstance) (i : Fin I.n) (t : ℕ)
    (st : AgentState I.n) : Prop where
  /-- All timestamps are at most `i.val + 1`. -/
  dirty_le : ∀ r : Fin I.n, st.dirty r ≤ i.val + 1
  /-- Agent `i` is marked active in its own pass. -/
  dirty_self : st.dirty i = i.val + 1
  /-- Case 1 of Invariant 1: `count[i] = |prefix_t ∩ A_i|`. -/
  count_self : st.count i = (prefixGoods (I.prefs i) t ∩ I.alloc.bundle i).card
  /-- Cases 2 & 3 (unvisited branch): `dirty[j] ≠ i + 1` iff `prefix_t ∩ A_j = ∅`. -/
  dirty_ne_of_empty : ∀ j : Fin I.n, j ≠ i →
    prefixGoods (I.prefs i) t ∩ I.alloc.bundle j = ∅ → st.dirty j < i.val + 1
  /-- Cases 2 & 3 (visited branch): when `prefix_t ∩ A_j` is nonempty, `dirty[j] = i + 1` and
  `count[j]` equals `|prefix_t ∩ effBundle sdef I i j|`. -/
  visited_spec : ∀ j : Fin I.n, j ≠ i →
    (prefixGoods (I.prefs i) t ∩ I.alloc.bundle j).Nonempty →
      st.dirty j = i.val + 1 ∧
        st.count j = (prefixGoods (I.prefs i) t ∩ effBundle sdef I i j).card
  /-- `ptr` upper-bounds every other agent's effective prefix count. -/
  le_ptr : ∀ j : Fin I.n, j ≠ i →
    (prefixGoods (I.prefs i) t ∩ effBundle sdef I i j).card ≤ st.ptr
  /-- Any positive `ptr` is attained by some visited agent `j ≠ i`. -/
  ptr_attained : 0 < st.ptr → ∃ j : Fin I.n, j ≠ i ∧ st.dirty j = i.val + 1 ∧ st.count j = st.ptr
  /-- `violates = true` iff some completed tier strictly before position `t` violated prefix
  dominance. -/
  violates_iff : st.violates = true ↔
    ∃ k : Fin I.m, k.val + 1 < t ∧ (I.prefs i).IsTierEnd k ∧
      ∃ j : Fin I.n,
        ((I.weakPrefs i).upperContour ((I.prefs i).order k) ∩ I.alloc.bundle i).card <
          ((I.weakPrefs i).upperContour ((I.prefs i).order k) ∩ effBundle sdef I i j).card

/-- Auxiliary equivalence relating `st.count i < st.ptr` to an actual prefix violation under
`InnerLoopInvariant`. -/
theorem InnerLoopInvariant.count_lt_ptr_iff {sdef : Bool} {I : VerificationInstance} {i : Fin I.n}
    {t : ℕ} {st : AgentState I.n} (hinv : InnerLoopInvariant sdef I i t st) :
    st.count i < st.ptr ↔
      ∃ j : Fin I.n,
        (prefixGoods (I.prefs i) t ∩ I.alloc.bundle i).card <
          (prefixGoods (I.prefs i) t ∩ effBundle sdef I i j).card := by
  constructor
  · intro hlt
    have hpos : 0 < st.ptr := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    obtain ⟨j, hji, hdj, hcj⟩ := hinv.ptr_attained hpos
    have hne : (prefixGoods (I.prefs i) t ∩ I.alloc.bundle j).Nonempty := by
      by_contra hemp
      have he : prefixGoods (I.prefs i) t ∩ I.alloc.bundle j = ∅ :=
        Finset.not_nonempty_iff_eq_empty.1 hemp
      have hlt' := hinv.dirty_ne_of_empty j hji he
      omega
    have hspec := (hinv.visited_spec j hji hne).2
    refine ⟨j, ?_⟩
    rw [← hinv.count_self, ← hspec, hcj]
    exact hlt
  · rintro ⟨j, hlt⟩
    have hji : j ≠ i := by
      intro hEq
      subst hEq
      rw [effBundle_self] at hlt
      exact lt_irrefl _ hlt
    rw [hinv.count_self]
    exact lt_of_lt_of_le hlt (hinv.le_ptr j hji)

private theorem initAgentState_invariant (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    {dirty count : Fin I.n → ℕ} (hdirty : ∀ r : Fin I.n, dirty r < i.val + 1) :
    InnerLoopInvariant sdef I i 0 (initAgentState dirty count i) where
  dirty_le r := by
    by_cases hri : r = i
    · subst hri; simp [initAgentState]
    · simp only [initAgentState, Function.update_of_ne hri]
      exact (hdirty r).le
  dirty_self := by simp [initAgentState]
  count_self := by simp [initAgentState]
  dirty_ne_of_empty j hji _ := by
    simp only [initAgentState, Function.update_of_ne hji]
    exact hdirty j
  visited_spec j _ hne := by
    simp at hne
  le_ptr j _ := by
    simp [initAgentState]
  ptr_attained hpos := by
    simp [initAgentState] at hpos
  violates_iff := by
    simp [initAgentState]

private theorem innerStep_invariant (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    {t : ℕ} (ht : t < I.m) {st : AgentState I.n}
    (hinv : InnerLoopInvariant sdef I i t st) :
    InnerLoopInvariant sdef I i (t + 1) (innerStep sdef I i ⟨t, ht⟩ st) := by
  let g : Fin I.m := (I.prefs i).order ⟨t, ht⟩
  let ow : Fin I.n := I.owner g
  let initVal : ℕ := if sdef then 1 else 0
  let cNew : ℕ := if st.dirty ow ≠ i.val + 1 then initVal else st.count ow + 1
  have hg_notmem : g ∉ prefixGoods (I.prefs i) t := notMem_prefixGoods_self (I.prefs i) ht
  have hprefix_eq : prefixGoods (I.prefs i) (t + 1) = insert g (prefixGoods (I.prefs i) t) :=
    prefixGoods_succ (I.prefs i) ht
  have hcard_inter : ∀ (j : Fin I.n),
      (prefixGoods (I.prefs i) (t + 1) ∩ I.alloc.bundle j).card =
        (prefixGoods (I.prefs i) t ∩ I.alloc.bundle j).card + if j = ow then 1 else 0 := by
    intro j
    rw [hprefix_eq]
    by_cases hjo : j = ow
    · subst hjo
      have hg_in : g ∈ I.alloc.bundle ow := I.mem_bundle_owner g
      have hEq : insert g (prefixGoods (I.prefs i) t) ∩ I.alloc.bundle ow =
          insert g (prefixGoods (I.prefs i) t ∩ I.alloc.bundle ow) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxP, hxB⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxP, hxB⟩
        · rintro (rfl | ⟨hxP, hxB⟩)
          · exact ⟨Or.inl rfl, hg_in⟩
          · exact ⟨Or.inr hxP, hxB⟩
      have hnot : g ∉ prefixGoods (I.prefs i) t ∩ I.alloc.bundle ow :=
        fun h ↦ hg_notmem (Finset.mem_inter.1 h).1
      rw [ite_eq_left rfl, hEq, Finset.card_insert_of_notMem hnot]
    · have hg_out : g ∉ I.alloc.bundle j := by
        rw [I.mem_bundle_iff_owner_eq]
        exact Ne.symm hjo
      have hEq : insert g (prefixGoods (I.prefs i) t) ∩ I.alloc.bundle j =
          prefixGoods (I.prefs i) t ∩ I.alloc.bundle j := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxP, hxB⟩
          · exact (hg_out hxB).elim
          · exact ⟨hxP, hxB⟩
        · rintro ⟨hxP, hxB⟩
          exact ⟨Or.inr hxP, hxB⟩
      rw [ite_eq_right hjo, hEq, add_zero]
  have heff_card_other : ∀ {j : Fin I.n}, j ≠ ow →
      (prefixGoods (I.prefs i) (t + 1) ∩ effBundle sdef I i j).card =
        (prefixGoods (I.prefs i) t ∩ effBundle sdef I i j).card := by
    intro j hjo
    rw [hprefix_eq]
    have hg_out_bundle : g ∉ I.alloc.bundle j := by
      rw [I.mem_bundle_iff_owner_eq]
      exact Ne.symm hjo
    have hg_out : g ∉ effBundle sdef I i j := by
      unfold effBundle
      split_ifs with h1 h2
      · exact hg_out_bundle
      · intro hm; exact hg_out_bundle (Finset.mem_sdiff.1 hm).1
      · simp
    have hEq : insert g (prefixGoods (I.prefs i) t) ∩ effBundle sdef I i j =
        prefixGoods (I.prefs i) t ∩ effBundle sdef I i j := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxP, hxB⟩
        · exact (hg_out hxB).elim
        · exact ⟨hxP, hxB⟩
      · rintro ⟨hxP, hxB⟩
        exact ⟨Or.inr hxP, hxB⟩
    rw [hEq]
  have hcNew_spec : ow ≠ i →
      cNew = (prefixGoods (I.prefs i) (t + 1) ∩ effBundle sdef I i ow).card := by
    intro hoi
    have hne_next : (prefixGoods (I.prefs i) (t + 1) ∩ I.alloc.bundle ow).Nonempty :=
      ⟨g, Finset.mem_inter.2 ⟨by rw [hprefix_eq]; exact Finset.mem_insert_self _ _,
        I.mem_bundle_owner g⟩⟩
    by_cases hfresh : st.dirty ow ≠ i.val + 1
    · have hemp_prev : prefixGoods (I.prefs i) t ∩ I.alloc.bundle ow = ∅ := by
        by_contra hne_prev
        have hne' := Finset.nonempty_iff_ne_empty.2 hne_prev
        exact hfresh (hinv.visited_spec ow hoi hne').1
      have hcard_next : (prefixGoods (I.prefs i) (t + 1) ∩ I.alloc.bundle ow).card = 1 := by
        rw [hcard_inter ow, hemp_prev, Finset.card_empty, ite_eq_left rfl]
      simp only [cNew, ite_eq_left hfresh, initVal]
      cases sdef with
      | true =>
        rw [effBundle_sdef, hcard_next]
        rfl
      | false =>
        rw [card_prefixGoods_inter_effBundle_sdef1 I hoi hne_next, hcard_next]
        rfl
    · have hdirty_eq : st.dirty ow = i.val + 1 := not_ne_iff.1 hfresh
      have hne_prev : (prefixGoods (I.prefs i) t ∩ I.alloc.bundle ow).Nonempty := by
        by_contra hemp
        have he := Finset.not_nonempty_iff_eq_empty.1 hemp
        have hlt := hinv.dirty_ne_of_empty ow hoi he
        omega
      have hprev_cnt : st.count ow =
          (prefixGoods (I.prefs i) t ∩ effBundle sdef I i ow).card :=
        (hinv.visited_spec ow hoi hne_prev).2
      simp only [cNew, ite_eq_right hfresh, hprev_cnt]
      cases sdef with
      | true =>
        rw [effBundle_sdef, hcard_inter ow, ite_eq_left rfl]
      | false =>
        rw [card_prefixGoods_inter_effBundle_sdef1 I hoi hne_next,
          card_prefixGoods_inter_effBundle_sdef1 I hoi hne_prev, hcard_inter ow, ite_eq_left rfl]
        have hpos : 0 < (prefixGoods (I.prefs i) t ∩ I.alloc.bundle ow).card :=
          Finset.card_pos.2 hne_prev
        omega
  refine
    { dirty_le := ?_
      dirty_self := ?_
      count_self := ?_
      dirty_ne_of_empty := ?_
      visited_spec := ?_
      le_ptr := ?_
      ptr_attained := ?_
      violates_iff := ?_ }
  · intro r
    dsimp only [innerStep]
    change Function.update st.dirty ow (i.val + 1) r ≤ i.val + 1
    by_cases hro : r = ow
    · rw [hro, Function.update_self]
    · rw [Function.update_of_ne hro]
      exact hinv.dirty_le r
  · dsimp only [innerStep]
    change Function.update st.dirty ow (i.val + 1) i = i.val + 1
    by_cases hio : i = ow
    · rw [hio, Function.update_self]
    · rw [Function.update_of_ne hio]
      exact hinv.dirty_self
  · dsimp only [innerStep]
    change Function.update st.count ow cNew i =
      (prefixGoods (I.prefs i) (t + 1) ∩ I.alloc.bundle i).card
    rw [hcard_inter i]
    by_cases hio : i = ow
    · have hnot : ¬ st.dirty ow ≠ i.val + 1 := by rw [← hio]; exact not_not.2 hinv.dirty_self
      rw [hio, Function.update_self, ite_eq_left rfl]
      simp only [cNew, ite_eq_right hnot, ← hio, hinv.count_self]
    · rw [Function.update_of_ne hio, ite_eq_right hio, add_zero]
      exact hinv.count_self
  · intro j hji hemp
    have hjo : j ≠ ow := by
      intro hEq
      have hm : g ∈ prefixGoods (I.prefs i) (t + 1) ∩ I.alloc.bundle j :=
        Finset.mem_inter.2 ⟨by rw [hprefix_eq]; exact Finset.mem_insert_self _ _,
          hEq ▸ I.mem_bundle_owner g⟩
      rw [hemp] at hm
      exact Finset.notMem_empty _ hm
    have hemp_prev : prefixGoods (I.prefs i) t ∩ I.alloc.bundle j = ∅ := by
      refine Finset.subset_empty.1 ?_
      rw [← hemp, hprefix_eq]
      exact Finset.inter_subset_inter_right (Finset.subset_insert _ _)
    dsimp only [innerStep]
    change Function.update st.dirty ow (i.val + 1) j < i.val + 1
    rw [Function.update_of_ne hjo]
    exact hinv.dirty_ne_of_empty j hji hemp_prev
  · intro j hji hne_next
    dsimp only [innerStep]
    change Function.update st.dirty ow (i.val + 1) j = i.val + 1 ∧
      Function.update st.count ow cNew j =
        (prefixGoods (I.prefs i) (t + 1) ∩ effBundle sdef I i j).card
    by_cases hjo : j = ow
    · rw [hjo, Function.update_self, Function.update_self]
      exact ⟨rfl, hcNew_spec (hjo ▸ hji)⟩
    · have hcard_eq : (prefixGoods (I.prefs i) (t + 1) ∩ I.alloc.bundle j).card =
          (prefixGoods (I.prefs i) t ∩ I.alloc.bundle j).card := by
        rw [hcard_inter j, ite_eq_right hjo, add_zero]
      have hne_prev : (prefixGoods (I.prefs i) t ∩ I.alloc.bundle j).Nonempty :=
        Finset.card_pos.1 (by rw [← hcard_eq]; exact Finset.card_pos.2 hne_next)
      rw [Function.update_of_ne hjo, Function.update_of_ne hjo, heff_card_other hjo]
      exact hinv.visited_spec j hji hne_prev
  · intro j hji
    dsimp only [innerStep]
    change (prefixGoods (I.prefs i) (t + 1) ∩ effBundle sdef I i j).card ≤
      if ow ≠ i then max st.ptr cNew else st.ptr
    by_cases hoi : ow = i
    · have hjo : j ≠ ow := hoi.symm ▸ hji
      rw [ite_eq_right (not_not.2 hoi), heff_card_other hjo]
      exact hinv.le_ptr j hji
    · rw [ite_eq_left hoi]
      by_cases hjo : j = ow
      · rw [hjo, ← hcNew_spec hoi]
        exact le_max_right _ _
      · rw [heff_card_other hjo]
        exact (hinv.le_ptr j hji).trans (le_max_left _ _)
  · intro hpos
    dsimp only [innerStep] at hpos ⊢
    change 0 < (if ow ≠ i then max st.ptr cNew else st.ptr) at hpos
    change ∃ j : Fin I.n, j ≠ i ∧
      Function.update st.dirty ow (i.val + 1) j = i.val + 1 ∧
      Function.update st.count ow cNew j = if ow ≠ i then max st.ptr cNew else st.ptr
    by_cases hoi : ow = i
    · rw [ite_eq_right (not_not.2 hoi)] at hpos ⊢
      obtain ⟨j, hji, hdj, hcj⟩ := hinv.ptr_attained hpos
      have hjo : j ≠ ow := hoi.symm ▸ hji
      exact ⟨j, hji, by rw [Function.update_of_ne hjo]; exact hdj,
        by rw [Function.update_of_ne hjo]; exact hcj⟩
    · rw [ite_eq_left hoi] at hpos ⊢
      by_cases hlt : st.ptr < cNew
      · refine ⟨ow, hoi, Function.update_self _ _ _, ?_⟩
        rw [Function.update_self]
        exact (max_eq_right hlt.le).symm
      · have hmax : max st.ptr cNew = st.ptr := max_eq_left (not_lt.1 hlt)
        rw [hmax] at hpos ⊢
        obtain ⟨j, hji, hdj, hcj⟩ := hinv.ptr_attained hpos
        have hjo : j ≠ ow := by
          intro hEq
          have hdj' : st.dirty ow = i.val + 1 := hEq ▸ hdj
          have hcj' : st.count ow = st.ptr := hEq ▸ hcj
          have hnot : ¬ st.dirty ow ≠ i.val + 1 := not_not.2 hdj'
          have hc : cNew = st.count ow + 1 := by simp [cNew, ite_eq_right hnot]
          omega
        exact ⟨j, hji, by rw [Function.update_of_ne hjo]; exact hdj,
          by rw [Function.update_of_ne hjo]; exact hcj⟩
  · dsimp only [innerStep]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hinv.violates_iff,
      hinv.count_lt_ptr_iff]
    constructor
    · rintro (⟨k, hklt, hte, j, hj⟩ | ⟨hbrk, j, hj⟩)
      · exact ⟨k, Nat.lt_succ_of_lt hklt, hte, j, hj⟩
      · have htpos : 0 < t := by
          by_contra h0
          have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
          subst ht0
          rw [(I.prefs i).break_zero ht] at hbrk
          exact Bool.false_ne_true hbrk
        let k : Fin I.m := ⟨t - 1, by omega⟩
        have hksucc : k.val + 1 = t := Nat.sub_add_cancel htpos
        have hte : (I.prefs i).IsTierEnd k := by
          rw [OrderedWeakPreference.isTierEnd_iff]
          intro hlt'
          have hfin : (⟨k.val + 1, hlt'⟩ : Fin I.m) = ⟨t, ht⟩ := Fin.ext hksucc
          rw [hfin]
          exact hbrk
        have hpref : prefixGoods (I.prefs i) t =
            (I.weakPrefs i).upperContour ((I.prefs i).order k) := by
          rw [← hksucc, VerificationInstance.weakPrefs_eq]
          exact prefixGoods_eq_upperContour_of_isTierEnd (I.prefs i) hte
        rw [hpref] at hj
        exact ⟨k, by omega, hte, j, hj⟩
    · rintro ⟨k, hklt, hte, j, hj⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hklt) with hEq | hlt'
      · right
        have hbrk : (I.prefs i).isStrictBreak ⟨t, ht⟩ = true := by
          have h := (OrderedWeakPreference.isTierEnd_iff _ _).1 hte (by omega)
          have hfin : (⟨k.val + 1, by omega⟩ : Fin I.m) = ⟨t, ht⟩ := Fin.ext hEq
          rwa [← hfin]
        have hpref : prefixGoods (I.prefs i) t =
            (I.weakPrefs i).upperContour ((I.prefs i).order k) := by
          rw [← hEq, VerificationInstance.weakPrefs_eq]
          exact prefixGoods_eq_upperContour_of_isTierEnd (I.prefs i) hte
        rw [hpref]
        exact ⟨hbrk, j, hj⟩
      · exact Or.inl ⟨k, hlt', hte, j, hj⟩

/-- `runInner` maintains `InnerLoopInvariant` at every prefix length `t ≤ I.m`. -/
theorem runInner_invariant (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    (dirty count : Fin I.n → ℕ) (hdirty : ∀ r : Fin I.n, dirty r < i.val + 1) :
    ∀ (t : ℕ) (ht : t ≤ I.m),
      InnerLoopInvariant sdef I i t (runInner sdef I i (initAgentState dirty count i) t ht)
  | 0, _ => initAgentState_invariant sdef I i hdirty
  | t + 1, ht => innerStep_invariant sdef I i (by omega)
      (runInner_invariant sdef I i dirty count hdirty t (by omega))

/-- **Invariant 1** (`inv:1`, `main.tex:295-316`): after processing all goods through any
indifference-tier endpoint `k` (`(I.prefs i).IsTierEnd k`, i.e., after completing the `p`-th
partition `P_p` of agent `i`'s preferences with `U = {g' | g' ≽_i P_p}`), the three cases of
Invariant 1 hold:
1. `count[i] = |U ∩ A_i|`;
2. for `j ≠ i` under SD-EF (`sdef = true`), if `dirty[j] = i + 1` then `count[j] = |U ∩ A_j|`
   (and otherwise `U ∩ A_j = ∅`);
3. for `j ≠ i` under SD-EF1 (`sdef = false`), if `dirty[j] = i + 1` then
   `∃ g'' ∈ A_j`, `count[j] = |U ∩ (A_j \ {g''})| = |U ∩ A_j| - 1` (and otherwise `U ∩ A_j = ∅`).
-/
theorem invariant1_holds (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    {dirty count : Fin I.n → ℕ} (hdirty : ∀ r : Fin I.n, dirty r < i.val + 1)
    {k : Fin I.m} (hk : (I.prefs i).IsTierEnd k) :
    let st := runInner sdef I i (initAgentState dirty count i) (k.val + 1)
      (Nat.succ_le_of_lt k.isLt)
    let U := (I.weakPrefs i).upperContour ((I.prefs i).order k)
    st.count i = (U ∩ I.alloc.bundle i).card ∧
      (∀ j : Fin I.n, j ≠ i →
        (st.dirty j ≠ i.val + 1 → U ∩ I.alloc.bundle j = ∅) ∧
        (st.dirty j = i.val + 1 →
          if sdef then
            st.count j = (U ∩ I.alloc.bundle j).card
          else
            ∃ g'' ∈ I.alloc.bundle j,
              st.count j = (U ∩ (I.alloc.bundle j \ {g''})).card ∧
              st.count j = (U ∩ I.alloc.bundle j).card - 1)) := by
  have hinv :=
    runInner_invariant sdef I i dirty count hdirty (k.val + 1) (Nat.succ_le_of_lt k.isLt)
  have hU : prefixGoods (I.prefs i) (k.val + 1) =
      (I.weakPrefs i).upperContour ((I.prefs i).order k) := by
    rw [VerificationInstance.weakPrefs_eq]
    exact prefixGoods_eq_upperContour_of_isTierEnd (I.prefs i) hk
  refine ⟨by simpa only [hU] using hinv.count_self, fun j hji ↦ ⟨?_, ?_⟩⟩
  · intro hne_dirty
    by_contra hne_empty
    have hne : (prefixGoods (I.prefs i) (k.val + 1) ∩ I.alloc.bundle j).Nonempty := by
      rw [hU]
      exact Finset.nonempty_iff_ne_empty.2 hne_empty
    exact hne_dirty (hinv.visited_spec j hji hne).1
  · intro heq_dirty
    have hne : (prefixGoods (I.prefs i) (k.val + 1) ∩ I.alloc.bundle j).Nonempty := by
      by_contra hemp
      have hlt := hinv.dirty_ne_of_empty j hji (Finset.not_nonempty_iff_eq_empty.1 hemp)
      omega
    have hcnt := (hinv.visited_spec j hji hne).2
    cases sdef with
    | true =>
      simp only [↓reduceIte]
      simpa only [effBundle_sdef, hU] using hcnt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne_j : (I.alloc.bundle j).Nonempty := hne.mono Finset.inter_subset_right
      refine ⟨firstGood I i j hne_j, firstGood_mem I i j hne_j, ?_, ?_⟩
      · simpa only [effBundle_sdef1_ne I hji hne_j, hU] using hcnt
      · rw [hcnt, card_prefixGoods_inter_effBundle_sdef1 I hji hne, hU]

/-! ### Correctness of `runAgent`, `runOuter`, and `verifyAllocation` -/

/-- Exact characterization of a single agent's verification pass (`runAgent`): `violates = false`
iff agent `i`'s bundle stochastically dominates every agent `j`'s effective bundle. -/
theorem runAgent_violates_eq_false_iff (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    {dirty count : Fin I.n → ℕ} (hdirty : ∀ r : Fin I.n, dirty r < i.val + 1) :
    (runAgent sdef I i dirty count).violates = false ↔
      ∀ j : Fin I.n, SDDominates (I.weakPrefs i) (I.alloc.bundle i) (effBundle sdef I i j) := by
  have hinv := runInner_invariant sdef I i dirty count hdirty I.m le_rfl
  unfold runAgent finalizeAgent
  dsimp only
  rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq,
    decide_eq_true_eq, hinv.violates_iff, hinv.count_lt_ptr_iff]
  constructor
  · rintro ⟨hno_early, hno_last⟩ j
    rw [sdDominates_iff]
    intro g
    obtain ⟨k, _, hte, htier⟩ := (I.prefs i).exists_tierEnd_same_tier ((I.prefs i).order.symm g)
    have hUeq : (I.weakPrefs i).upperContour g =
        (I.weakPrefs i).upperContour ((I.prefs i).order k) := by
      refine (I.weakPrefs i).upperContour_eq_of_indiff (((I.weakPrefs i).indiff_iff _ _).2 ⟨?_, ?_⟩)
      · rw [VerificationInstance.weakPrefs_eq, OrderedWeakPreference.toWeakPreference_rel,
          Equiv.symm_apply_apply, htier]
      · rw [VerificationInstance.weakPrefs_eq, OrderedWeakPreference.toWeakPreference_rel,
          Equiv.symm_apply_apply, htier]
    rw [hUeq]
    by_cases hlt : k.val + 1 < I.m
    · by_contra hgt
      exact hno_early ⟨k, hlt, hte, j, not_le.1 hgt⟩
    · have hEqm : k.val + 1 = I.m := by have := k.isLt; omega
      have hpref : prefixGoods (I.prefs i) I.m =
          (I.weakPrefs i).upperContour ((I.prefs i).order k) := by
        rw [VerificationInstance.weakPrefs_eq]
        exact (congrArg (prefixGoods (I.prefs i)) hEqm.symm).trans
          (prefixGoods_eq_upperContour_of_isTierEnd (I.prefs i) hte)
      rw [← hpref]
      by_contra hgt
      exact hno_last ⟨j, not_le.1 hgt⟩
  · intro hall
    refine ⟨?_, ?_⟩
    · rintro ⟨k, _, _, j, hlt⟩
      exact hlt.not_ge ((hall j).card_le ((I.prefs i).order k))
    · rintro ⟨j, hlt⟩
      cases hm : I.m with
      | zero =>
        have hempty : prefixGoods (I.prefs i) I.m = ∅ := by
          ext g; simp [hm]
        rw [hempty] at hlt
        simp at hlt
      | succ m' =>
        let klast : Fin I.m := ⟨m', by omega⟩
        have hte : (I.prefs i).IsTierEnd klast := by
          rw [OrderedWeakPreference.isTierEnd_iff]
          intro hlt'
          dsimp only [klast] at hlt'
          omega
        have hpref : prefixGoods (I.prefs i) I.m =
            (I.weakPrefs i).upperContour ((I.prefs i).order klast) := by
          have heqm : klast.val + 1 = I.m := by dsimp only [klast]; omega
          rw [VerificationInstance.weakPrefs_eq]
          exact (congrArg (prefixGoods (I.prefs i)) heqm.symm).trans
            (prefixGoods_eq_upperContour_of_isTierEnd (I.prefs i) hte)
        rw [hpref] at hlt
        exact hlt.not_ge ((hall j).card_le ((I.prefs i).order klast))

theorem runAgent_dirty_le (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    {dirty count : Fin I.n → ℕ} (hdirty : ∀ r : Fin I.n, dirty r < i.val + 1) (r : Fin I.n) :
    (runAgent sdef I i dirty count).dirty r ≤ i.val + 1 :=
  (runInner_invariant sdef I i dirty count hdirty I.m le_rfl).dirty_le r

private theorem runOuter_spec (sdef : Bool) (I : VerificationInstance) :
    ∀ (t : ℕ) (ht : t ≤ I.n),
      (∀ r : Fin I.n, (runOuter sdef I t ht).dirty r ≤ t) ∧
      ((runOuter sdef I t ht).ok = true ↔
        ∀ i : Fin I.n, i.val < t →
          ∀ j : Fin I.n, SDDominates (I.weakPrefs i) (I.alloc.bundle i) (effBundle sdef I i j))
  | 0, _ => by
    refine ⟨fun _ ↦ le_rfl, ?_⟩
    simp [runOuter]
  | t + 1, ht => by
    obtain ⟨hdirty_prev, hok_prev⟩ := runOuter_spec sdef I t (by omega)
    let prev := runOuter sdef I t (by omega)
    have hlt_prev : ∀ r : Fin I.n, prev.dirty r < t + 1 := fun r ↦
      Nat.lt_succ_of_le (hdirty_prev r)
    unfold runOuter
    dsimp only
    by_cases hok : prev.ok = true
    · have hnot : (!prev.ok) = false := by simp [hok]
      rw [hnot]
      have hdirty_next : ∀ r : Fin I.n,
          (runAgent sdef I ⟨t, by omega⟩ prev.dirty prev.count).dirty r ≤ t + 1 :=
        runAgent_dirty_le sdef I ⟨t, by omega⟩ hlt_prev
      refine ⟨hdirty_next, ?_⟩
      change (!((runAgent sdef I ⟨t, by omega⟩ prev.dirty prev.count).violates)) = true ↔ _
      rw [Bool.not_eq_true', runAgent_violates_eq_false_iff sdef I ⟨t, by omega⟩ hlt_prev]
      constructor
      · intro ht_dom i hi j
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hi) with hEq | hlt'
        · have hfin : i = ⟨t, by omega⟩ := Fin.ext hEq
          rw [hfin]
          exact ht_dom j
        · exact (hok_prev.1 hok) i hlt' j
      · intro hall j
        exact hall ⟨t, by omega⟩ (Nat.lt_succ_self t) j
    · have hnot : (!prev.ok) = true := by
        cases hp : prev.ok
        · rfl
        · exact (hok hp).elim
      rw [hnot]
      refine ⟨fun r ↦ (hdirty_prev r).trans (Nat.le_succ t), ?_⟩
      refine ⟨fun hp ↦ (hok hp).elim, fun hall ↦ ?_⟩
      exact hok_prev.2 fun i hi j ↦ hall i (Nat.lt_succ_of_lt hi) j

/-- **Correctness of Algorithm 1 for SD-EF** (`main.tex:288-320`, `362-412`):
`verifyAllocation true I = true` iff `I` is SD-EF. -/
theorem verifyAllocation_sdef_iff (I : VerificationInstance) :
    verifyAllocation true I = true ↔ I.IsSDEF := by
  unfold verifyAllocation
  rw [(runOuter_spec true I I.n le_rfl).2, VerificationInstance.isSDEF_iff, isSDEF_iff]
  constructor
  · intro h i j
    simpa only [effBundle_sdef] using h i i.isLt j
  · intro h i _ j
    simpa only [effBundle_sdef] using h i j

/-- **Correctness of Algorithm 1 for SD-EF1** (`main.tex:288-320`, `362-412`):
`verifyAllocation false I = true` iff `I` is SD-EF1. -/
theorem verifyAllocation_sdef1_iff (I : VerificationInstance) :
    verifyAllocation false I = true ↔ I.IsSDEF1 := by
  unfold verifyAllocation
  rw [(runOuter_spec false I I.n le_rfl).2, VerificationInstance.isSDEF1_iff, isSDEF1_iff]
  constructor
  · intro h i j
    have hdom := h i i.isLt j
    by_cases hji : j = i
    · subst hji
      rcases (I.alloc.bundle j).eq_empty_or_nonempty with hemp | ⟨g, hg⟩
      · exact Or.inl hemp
      · exact Or.inr ⟨g, hg, (SDDominates.refl _).mono_right Finset.sdiff_subset⟩
    · rcases (I.alloc.bundle j).eq_empty_or_nonempty with hemp | hne
      · exact Or.inl hemp
      · rw [effBundle_sdef1_ne I hji hne] at hdom
        exact Or.inr ⟨firstGood I i j hne, firstGood_mem I i j hne, hdom⟩
  · intro h i _ j
    by_cases hji : j = i
    · subst hji
      rw [effBundle_self]
      exact SDDominates.refl _
    · rcases (I.alloc.bundle j).eq_empty_or_nonempty with hemp | hne
      · rw [effBundle_sdef1_empty I hji hemp]
        exact SDDominates.empty_right _
      · rw [effBundle_sdef1_ne I hji hne]
        rcases h i j with hemp' | hex
        · exact (hne.ne_empty hemp').elim
        · exact (sdDominates_erase_most_preferred_iff (I.weakPrefs i) (I.alloc.bundle i)
            (I.alloc.bundle j) (firstGood_mem I i j hne)
            (firstGood_is_most_preferred I i j hne)).1 hex

/-! ### Step-level equations and word-range bounds for Word RAM simulation -/

theorem initAgentState_dirty {n : ℕ} (dirty count : Fin n → ℕ) (i : Fin n) :
    (initAgentState dirty count i).dirty = Function.update dirty i (i.val + 1) := by rfl

theorem initAgentState_count {n : ℕ} (dirty count : Fin n → ℕ) (i : Fin n) :
    (initAgentState dirty count i).count = Function.update count i 0 := by rfl

theorem initAgentState_ptr {n : ℕ} (dirty count : Fin n → ℕ) (i : Fin n) :
    (initAgentState dirty count i).ptr = 0 := by rfl

theorem initAgentState_violates {n : ℕ} (dirty count : Fin n → ℕ) (i : Fin n) :
    (initAgentState dirty count i).violates = false := by rfl

theorem innerStep_dirty (sdef : Bool) (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m)
    (st : AgentState I.n) :
    (innerStep sdef I i k st).dirty =
      Function.update st.dirty (I.owner ((I.prefs i).order k)) (i.val + 1) := by rfl

theorem innerStep_count (sdef : Bool) (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m)
    (st : AgentState I.n) :
    (innerStep sdef I i k st).count =
      Function.update st.count (I.owner ((I.prefs i).order k))
        (if st.dirty (I.owner ((I.prefs i).order k)) ≠ i.val + 1 then
          (if sdef then 1 else 0)
        else
          st.count (I.owner ((I.prefs i).order k)) + 1) := by rfl

theorem innerStep_ptr (sdef : Bool) (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m)
    (st : AgentState I.n) :
    (innerStep sdef I i k st).ptr =
      if I.owner ((I.prefs i).order k) ≠ i then
        max st.ptr
          (if st.dirty (I.owner ((I.prefs i).order k)) ≠ i.val + 1 then
            (if sdef then 1 else 0)
          else
            st.count (I.owner ((I.prefs i).order k)) + 1)
      else
        st.ptr := by rfl

theorem innerStep_violates (sdef : Bool) (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m)
    (st : AgentState I.n) :
    (innerStep sdef I i k st).violates =
      (st.violates || ((I.prefs i).isStrictBreak k && decide (st.count i < st.ptr))) := by rfl

theorem runInner_zero (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    (st : AgentState I.n) :
    runInner sdef I i st 0 (Nat.zero_le I.m) = st := by rfl

theorem runInner_succ (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    (st : AgentState I.n) {t : ℕ} (ht : t + 1 ≤ I.m) :
    runInner sdef I i st (t + 1) ht =
      innerStep sdef I i ⟨t, by omega⟩ (runInner sdef I i st t (by omega)) := by rfl

theorem finalizeAgent_dirty {n : ℕ} (i : Fin n) (st : AgentState n) :
    (finalizeAgent i st).dirty = st.dirty := by rfl

theorem finalizeAgent_count {n : ℕ} (i : Fin n) (st : AgentState n) :
    (finalizeAgent i st).count = st.count := by rfl

theorem finalizeAgent_violates {n : ℕ} (i : Fin n) (st : AgentState n) :
    (finalizeAgent i st).violates = (st.violates || decide (st.count i < st.ptr)) := by rfl

theorem runAgent_eq (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    (dirty count : Fin I.n → ℕ) :
    runAgent sdef I i dirty count =
      finalizeAgent i (runInner sdef I i (initAgentState dirty count i) I.m le_rfl) := by rfl

theorem runOuter_zero (sdef : Bool) (I : VerificationInstance) :
    runOuter sdef I 0 (Nat.zero_le I.n) =
      { dirty := fun _ ↦ 0, count := fun _ ↦ 0, ok := true } := by rfl

theorem runOuter_succ (sdef : Bool) (I : VerificationInstance) {t : ℕ} (ht : t + 1 ≤ I.n) :
    runOuter sdef I (t + 1) ht =
      let prev := runOuter sdef I t (by omega)
      if !prev.ok then
        prev
      else
        let st := runAgent sdef I ⟨t, by omega⟩ prev.dirty prev.count
        { dirty := st.dirty, count := st.count, ok := !st.violates } := by rfl

theorem verifyAllocation_eq (sdef : Bool) (I : VerificationInstance) :
    verifyAllocation sdef I = (runOuter sdef I I.n le_rfl).ok := by rfl

/-- All `count` entries stay bounded by `I.m` throughout `runInner` (given initial bound `≤ I.m`).
-/
theorem runInner_count_le (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    {dirty count : Fin I.n → ℕ} (hdirty : ∀ r : Fin I.n, dirty r < i.val + 1)
    (hcnt : ∀ r : Fin I.n, count r ≤ I.m) :
    ∀ (t : ℕ) (ht : t ≤ I.m) (r : Fin I.n),
      (runInner sdef I i (initAgentState dirty count i) t ht).count r ≤ I.m := by
  intro t ht
  induction t with
  | zero =>
    intro r
    rw [runInner_zero, initAgentState_count]
    by_cases hri : r = i
    · rw [hri, Function.update_self]; exact Nat.zero_le _
    · rw [Function.update_of_ne hri]; exact hcnt r
  | succ t ih =>
    intro r
    have hinv := runInner_invariant sdef I i dirty count hdirty (t + 1) ht
    by_cases hdr : (runInner sdef I i (initAgentState dirty count i) (t + 1) ht).dirty r =
        i.val + 1
    · by_cases hri : r = i
      · rw [hri, hinv.count_self]
        exact (Finset.card_le_univ _).trans (by simp)
      · have hne : (prefixGoods (I.prefs i) (t + 1) ∩ I.alloc.bundle r).Nonempty := by
          by_contra hemp
          have hlt := hinv.dirty_ne_of_empty r hri (Finset.not_nonempty_iff_eq_empty.1 hemp)
          omega
        rw [(hinv.visited_spec r hri hne).2]
        exact (Finset.card_le_univ _).trans (by simp)
    · rw [runInner_succ, innerStep_dirty] at hdr
      have hro : r ≠ I.owner ((I.prefs i).order ⟨t, by omega⟩) := by
        intro hEq; rw [hEq, Function.update_self] at hdr; exact hdr rfl
      rw [runInner_succ, innerStep_count, Function.update_of_ne hro]
      exact ih (by omega) r

/-- Every `count` entry stays bounded by `I.m` and every `dirty` entry stays bounded by `t` across
`runOuter`. -/
theorem runOuter_bounds (sdef : Bool) (I : VerificationInstance) :
    ∀ (t : ℕ) (ht : t ≤ I.n),
      (∀ r : Fin I.n, (runOuter sdef I t ht).dirty r ≤ t) ∧
      (∀ r : Fin I.n, (runOuter sdef I t ht).count r ≤ I.m)
  | 0, _ => ⟨fun _ ↦ le_rfl, fun _ ↦ Nat.zero_le _⟩
  | t + 1, ht => by
    obtain ⟨hd, hc⟩ := runOuter_bounds sdef I t (by omega)
    rw [runOuter_succ]
    dsimp only
    split_ifs
    · exact ⟨fun r ↦ (hd r).trans (Nat.le_succ _), hc⟩
    · have hlt : ∀ r : Fin I.n, (runOuter sdef I t (by omega)).dirty r < t + 1 :=
        fun r ↦ Nat.lt_succ_of_le (hd r)
      refine ⟨runAgent_dirty_le sdef I ⟨t, by omega⟩ hlt, fun r ↦ ?_⟩
      rw [runAgent_eq, finalizeAgent_count]
      exact runInner_count_le sdef I ⟨t, by omega⟩ hlt hc I.m le_rfl r

/-- `ptr` never exceeds `t` (hence never exceeds `I.m`) during `runInner`. -/
theorem runInner_ptr_le (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    {dirty count : Fin I.n → ℕ} (hdirty : ∀ r : Fin I.n, dirty r < i.val + 1)
    {t : ℕ} (ht : t ≤ I.m) :
    (runInner sdef I i (initAgentState dirty count i) t ht).ptr ≤ I.m := by
  have hinv := runInner_invariant sdef I i dirty count hdirty t ht
  by_cases hpos : 0 < (runInner sdef I i (initAgentState dirty count i) t ht).ptr
  · obtain ⟨j, hji, hdj, hcj⟩ := hinv.ptr_attained hpos
    have hne : (prefixGoods (I.prefs i) t ∩ I.alloc.bundle j).Nonempty := by
      by_contra hemp
      have hlt := hinv.dirty_ne_of_empty j hji (Finset.not_nonempty_iff_eq_empty.1 hemp)
      omega
    rw [← hcj, (hinv.visited_spec j hji hne).2]
    exact (Finset.card_le_univ _).trans (by simp)
  · omega

end Papers.arxiv_2606_16816

end
