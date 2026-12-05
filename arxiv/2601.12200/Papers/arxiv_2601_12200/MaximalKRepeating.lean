module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Adiesha Liyanage, Braeden
   Sopp, Binhai Zhu, "Computing Maximal Repeating Subsequences in a String", arXiv:2601.12200,
   https://arxiv.org/abs/2601.12200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2601_12200.ConstrainedMCS
public import Papers.arxiv_2601_12200.Defs
public import Papers.arxiv_2601_12200.OccTable
public import Papers.arxiv_2601_12200.SigmaStarts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Computing a Maximal `k`-Repeating Subsequence

This module formalizes Section 4.3 of Gong, Liyanage, Sopp, and Zhu (`arXiv:2601.12200`),
including Algorithm 3 (`ExtendkRepSubseq`), Theorem 4.1 (`thm:kextendcorrectness`), Corollary 4.1
(`cor:correctnessoffindone`), the abstract upper bound `k * choose (2k - 1) k < k * 4^k`, and
concrete non-vacuity ground witnesses for `k = 3`.

## Main definitions

- `splitAtFirstM`: splits `X` at its first occurrence of `σ` in linear time.
- `nextPtM`, `prevPtM`: linear-time `TimeM` evaluators for `nextPt` and `prevPt`.
- `checkSigmaSplitPointM`: verifies whether a `k`-tuple `α` is a `σ`-split point for `(A, B)` and
  returns the exact `prevPt` and `nextPt` tuples.
- `extendKRepSubseqM`: Algorithm 3 (`ExtendkRepSubseq`), extending any nonempty `k`-repeating
  subsequence `X` containing `σ` to a maximal `k`-repeating subsequence of `S`.
- `findMaximalKRepeatingM`: Corollary 4.1 algorithm computing a maximal `k`-repeating subsequence
  of an arbitrary string `S` for any `k ≥ 1`.

## Main results

- `theorem_4_1_extendKRepSubseq`: Theorem 4.1 (`thm:kextendcorrectness`), proving maximality,
  containment `X <+ Y`, and the `O(choose (R + k) k * k * n * log n)` time bound.
- `corollary_4_1_findMaximalKRepeating`: Corollary 4.1 (`cor:correctnessoffindone`), proving
  maximality and the `O(k * choose (2k - 1) k * n * log n)` time bound.
- `k_mul_choose_lt_k_mul_four_pow`: abstract inequality `k * choose (2k - 1) k < k * 4^k`.
- `k_repeating_witness_k3`: concrete verified ground witness for `k = 3`.
-/

namespace Papers.arxiv_2601_12200

open Cslib.Algorithms.Lean
open scoped List

public section

section LinearHelpers

variable {α : Type} [LinearOrder α]

/-- Splits `X` at its first occurrence of `σ` into `(A, B)` with `X = A ++ [σ] ++ B` and
`σ ∉ A` whenever `σ ∈ X`, in time `≤ X.length`. -/
def splitAtFirstM (σ : α) : List α → TimeM ℕ (List α × List α)
  | [] => return ([], [])
  | x :: xs => do
    TimeM.tick 1
    if x = σ then
      return ([], xs)
    else
      let (A, B) ← splitAtFirstM σ xs
      return (x :: A, B)

/-- Specification of `splitAtFirstM`: when `σ ∈ X`, `X = A ++ [σ] ++ B` and `σ ∉ A`. -/
theorem splitAtFirstM_spec (σ : α) {X : List α} (hσ : σ ∈ X) :
    X = (splitAtFirstM σ X).ret.1 ++ [σ] ++ (splitAtFirstM σ X).ret.2 ∧
    σ ∉ (splitAtFirstM σ X).ret.1 := by
  induction X with
  | nil => simp at hσ
  | cons x xs ih =>
    unfold splitAtFirstM
    by_cases h : x = σ
    · subst h
      simp
    · simp only [TimeM.ret_bind, TimeM.ret_pure, h, ↓reduceIte]
      have hσ' : σ ∈ xs := by
        rcases List.mem_cons.mp hσ with rfl | hmem
        · exact absurd rfl h
        · exact hmem
      rcases ih hσ' with ⟨heq, hnot⟩
      refine ⟨?_, ?_⟩
      · simpa [List.cons_append] using congrArg (x :: ·) heq
      · simp [h, hnot, Ne.symm]

/-- Running time of `splitAtFirstM` is at most `X.length`. -/
theorem splitAtFirstM_time_le (σ : α) (X : List α) :
    (splitAtFirstM σ X).time ≤ X.length := by
  induction X with
  | nil => simp [splitAtFirstM]
  | cons x xs ih =>
    unfold splitAtFirstM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    by_cases h : x = σ
    · simp only [h, ↓reduceIte, TimeM.time_pure]; omega
    · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, Nat.add_zero]; omega

/-- Linear-time `TimeM` computation of `nextPt S X i`, running in `≤ S.length + 1` steps. -/
def nextPtM (S X : List α) (i : ℕ) : TimeM ℕ (Option ℕ) :=
  if i < S.length then do
    TimeM.tick i
    let res ← greedyPrefixLenM (S.drop (i + 1)) X
    return res.map (fun len ↦ len + i)
  else
    return none

/-- Return value of `nextPtM` equals `nextPt`. -/
theorem nextPtM_ret (S X : List α) (i : ℕ) :
    (nextPtM S X i).ret = nextPt S X i := by
  unfold nextPtM
  by_cases hi : i < S.length
  · rw [nextPt_eq_of_lt S X hi]
    simp only [hi, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, greedyPrefixLenM_ret]
  · rw [nextPt_eq_none_of_ge S X hi]
    simp [hi]

/-- Running time of `nextPtM` is at most `S.length + 1`. -/
theorem nextPtM_time_le (S X : List α) (i : ℕ) :
    (nextPtM S X i).time ≤ S.length + 1 := by
  unfold nextPtM
  by_cases hi : i < S.length
  · simp only [hi, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    have h1 := greedyPrefixLenM_time_le (S.drop (i + 1)) X
    rw [List.length_drop] at h1
    omega
  · simp [hi]

/-- Linear-time `TimeM` computation of `prevPt S X i`, running in `≤ 3 * (S.length + 1)` steps. -/
def prevPtM (S X : List α) (i : ℕ) : TimeM ℕ (Option ℕ) :=
  if i < S.length then
    if X.length ≤ i then do
      TimeM.tick (i + X.length)
      let res ← greedyPrefixLenM (S.take i).reverse X.reverse
      return res.map (fun len ↦ i - len)
    else do
      TimeM.tick 1
      return none
  else
    return none

/-- Return value of `prevPtM` equals `prevPt`. -/
theorem prevPtM_ret (S X : List α) (i : ℕ) :
    (prevPtM S X i).ret = prevPt S X i := by
  unfold prevPtM
  by_cases hi : i < S.length
  · rw [prevPt_eq_of_lt S X hi]
    simp only [hi, ↓reduceIte]
    by_cases hX : X.length ≤ i
    · simp only [hX, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, greedyPrefixLenM_ret]
    · simp only [hX, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      symm
      rw [Option.map_eq_none_iff, greedyPrefixLen_eq_none_iff, List.reverse_sublist]
      intro hsub
      have hlen := hsub.length_le
      rw [List.length_take_of_le (le_of_lt hi)] at hlen
      omega
  · rw [prevPt_eq_none_of_ge S X hi]
    simp [hi]

/-- Running time of `prevPtM` is at most `3 * (S.length + 1)`. -/
theorem prevPtM_time_le (S X : List α) (i : ℕ) :
    (prevPtM S X i).time ≤ 3 * (S.length + 1) := by
  unfold prevPtM
  by_cases hi : i < S.length
  · simp only [hi, ↓reduceIte]
    by_cases hX : X.length ≤ i
    · simp only [hX, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
      have h1 := greedyPrefixLenM_time_le (S.take i).reverse X.reverse
      rw [List.length_reverse, List.length_take_of_le (le_of_lt hi)] at h1
      omega
    · simp only [hX, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
      omega
  · simp [hi]

/-- Helper evaluating a `Fin k`-indexed `TimeM` family sequentially, charging the exact sum of
step counts. -/
private def finMapKRepM {β : Type} : {k : ℕ} → (Fin k → TimeM ℕ β) → TimeM ℕ (Fin k → β)
  | 0, _ => return Fin.elim0
  | _ + 1, f => do
    let x ← f 0
    let rest ← finMapKRepM (fun i ↦ f i.succ)
    return Fin.cons x rest

private theorem finMapKRepM_ret {β : Type} {k : ℕ} (f : Fin k → TimeM ℕ β) (i : Fin k) :
    (finMapKRepM f).ret i = (f i).ret := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    unfold finMapKRepM
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [ih]

private theorem finMapKRepM_time {β : Type} {k : ℕ} (f : Fin k → TimeM ℕ β) :
    (finMapKRepM f).time = ∑ i : Fin k, (f i).time := by
  induction k with
  | zero => simp [finMapKRepM]
  | succ k ih =>
    unfold finMapKRepM
    simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero, ih, Fin.sum_univ_succ]

/-- Linear-time verifier checking whether `α : Fin k → ℕ` is a `σ`-split point for `(A, B)` in `S`,
returning `some (ls, js)` with exact `prevPt` and `nextPt` tuples if so, and `none` otherwise. -/
def checkSigmaSplitPointM {k : ℕ} (S A B : List α) (σ : α) (αs : Fin k → ℕ) :
    TimeM ℕ (Option ((Fin k → ℕ) × (Fin k → ℕ))) := do
  let sArr := S.toArray
  TimeM.tick S.length
  let prevs ← finMapKRepM (fun i ↦ prevPtM S A (αs i))
  let nexts ← finMapKRepM (fun i ↦ nextPtM S B (αs i))
  TimeM.tick k
  let okChars : Bool :=
    (List.finRange k).all fun i ↦ (sArr[αs i]? == some σ)
  let okPts : Bool :=
    (List.finRange k).all fun i ↦ (prevs i).isSome && (nexts i).isSome
  let okOrder : Bool :=
    (List.finRange k).all fun i ↦
      if hi : i.val + 1 < k then
        decide ((nexts i).getD 0 < (prevs ⟨i.val + 1, hi⟩).getD 0)
      else true
  if okChars && okPts && okOrder then
    return some (fun i ↦ (prevs i).getD 0, fun i ↦ (nexts i).getD 0)
  else
    return none

/-- Exact specification of `checkSigmaSplitPointM`. -/
theorem checkSigmaSplitPointM_spec {k : ℕ} (S A B : List α) (σ : α) (αs : Fin k → ℕ) :
    (∀ ls js, (checkSigmaSplitPointM S A B σ αs).ret = some (ls, js) →
      IsSigmaSplitPoint k S A B σ αs ∧
      (∀ i : Fin k, prevPt S A (αs i) = some (ls i)) ∧
      (∀ i : Fin k, nextPt S B (αs i) = some (js i))) ∧
    ((checkSigmaSplitPointM S A B σ αs).ret = none ↔ ¬ IsSigmaSplitPoint k S A B σ αs) := by
  have hret_body : ∀ i : Fin k,
      (finMapKRepM (fun j ↦ prevPtM S A (αs j))).ret i = prevPt S A (αs i) ∧
      (finMapKRepM (fun j ↦ nextPtM S B (αs j))).ret i = nextPt S B (αs i) := by
    intro i
    rw [finMapKRepM_ret, finMapKRepM_ret, prevPtM_ret, nextPtM_ret]
    exact ⟨rfl, rfl⟩
  have harr_get : ∀ idx : ℕ, S.toArray[idx]? = S[idx]? := by
    intro idx
    by_cases h : idx < S.length
    · simp [h]
    · simp [h]
  have hiff :
      ((List.finRange k).all (fun i ↦ (S.toArray[αs i]? == some σ)) &&
       (List.finRange k).all (fun i ↦
         ((finMapKRepM (fun j ↦ prevPtM S A (αs j))).ret i).isSome &&
         ((finMapKRepM (fun j ↦ nextPtM S B (αs j))).ret i).isSome) &&
       (List.finRange k).all (fun i ↦
         if hi : i.val + 1 < k then
           decide (((finMapKRepM (fun j ↦ nextPtM S B (αs j))).ret i).getD 0 <
             ((finMapKRepM (fun j ↦ prevPtM S A (αs j))).ret ⟨i.val + 1, hi⟩).getD 0)
         else true)) = true ↔ IsSigmaSplitPoint k S A B σ αs := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, harr_get,
      beq_iff_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        have hch := h1 i
        have hlt : αs i < S.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hch
          cases hch
        exact ⟨hlt, hch⟩
      · intro i
        rcases h2 i with ⟨hp, hn⟩
        rw [(hret_body i).1] at hp
        rw [(hret_body i).2] at hn
        exact ⟨hp, hn⟩
      · intro i hi
        have hord := h3 i
        simp only [hi, ↓reduceDIte, decide_eq_true_eq, (hret_body i).2,
          (hret_body ⟨i.val + 1, hi⟩).1] at hord
        rcases h2 i with ⟨_, hn⟩
        rcases h2 ⟨i.val + 1, hi⟩ with ⟨hp, _⟩
        rw [(hret_body i).2] at hn
        rw [(hret_body ⟨i.val + 1, hi⟩).1] at hp
        rcases Option.isSome_iff_exists.mp hn with ⟨j, hj⟩
        rcases Option.isSome_iff_exists.mp hp with ⟨l, hl⟩
        rw [hj, hl, Option.getD_some, Option.getD_some] at hord
        exact ⟨j, l, hj, hl, hord⟩
    · intro hsp
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i; exact (hsp.1 i).2
      · intro i
        rw [(hret_body i).1, (hret_body i).2]
        exact hsp.2.1 i
      · intro i
        by_cases hi : i.val + 1 < k
        · simp only [hi, ↓reduceDIte, decide_eq_true_eq, (hret_body i).2,
            (hret_body ⟨i.val + 1, hi⟩).1]
          rcases hsp.2.2 i hi with ⟨j, l, hj, hl, hjl⟩
          rw [hj, hl, Option.getD_some, Option.getD_some]
          exact hjl
        · simp [hi]
  constructor
  · intro ls js hsome
    unfold checkSigmaSplitPointM at hsome
    simp only [TimeM.ret_bind] at hsome
    split_ifs at hsome with hcond
    · simp only [TimeM.ret_pure] at hsome
      have hsp := hiff.mp hcond
      have hpair := Option.some.inj hsome
      have hls : (fun i ↦ ((finMapKRepM (fun j ↦ prevPtM S A (αs j))).ret i).getD 0) = ls :=
        congrArg Prod.fst hpair
      have hjs : (fun i ↦ ((finMapKRepM (fun j ↦ nextPtM S B (αs j))).ret i).getD 0) = js :=
        congrArg Prod.snd hpair
      refine ⟨hsp, ?_, ?_⟩
      · intro i
        rcases Option.isSome_iff_exists.mp (hsp.2.1 i).1 with ⟨l, hl⟩
        have hli := congrFun hls i
        rw [(hret_body i).1, hl, Option.getD_some] at hli
        rwa [← hli]
      · intro i
        rcases Option.isSome_iff_exists.mp (hsp.2.1 i).2 with ⟨j, hj⟩
        have hji := congrFun hjs i
        rw [(hret_body i).2, hj, Option.getD_some] at hji
        rwa [← hji]
    · simp only [TimeM.ret_pure] at hsome
      cases hsome
  · unfold checkSigmaSplitPointM
    simp only [TimeM.ret_bind]
    split_ifs with hcond
    · simp only [TimeM.ret_pure, reduceCtorEq, false_iff, not_not]
      exact hiff.mp hcond
    · simp only [TimeM.ret_pure, true_iff]
      intro hsp
      exact hcond (hiff.mpr hsp)

/-- Running time of `checkSigmaSplitPointM` is at most `6 * k * (S.length + 1)` for `k > 0`. -/
theorem checkSigmaSplitPointM_time_le {k : ℕ} (hk : 0 < k) (S A B : List α) (σ : α)
    (αs : Fin k → ℕ) :
    (checkSigmaSplitPointM S A B σ αs).time ≤ 6 * k * (S.length + 1) := by
  unfold checkSigmaSplitPointM
  simp only [TimeM.time_bind, TimeM.time_tick, finMapKRepM_time]
  have hp : ∑ i : Fin k, (prevPtM S A (αs i)).time ≤ ∑ _i : Fin k, (3 * (S.length + 1)) :=
    Finset.sum_le_sum (fun i _ ↦ prevPtM_time_le S A (αs i))
  have hn : ∑ i : Fin k, (nextPtM S B (αs i)).time ≤ ∑ _i : Fin k, (S.length + 1) :=
    Finset.sum_le_sum (fun i _ ↦ nextPtM_time_le S B (αs i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp hn
  have h1 : S.length + k * (3 * (S.length + 1)) + k * (S.length + 1) + k ≤
      6 * k * (S.length + 1) := by
    have hk1 : 1 ≤ k := hk
    nlinarith
  split_ifs <;> simp only [TimeM.time_pure, Nat.add_zero] <;> nlinarith

end LinearHelpers

section Algorithm3

variable {α : Type} [LinearOrder α]

omit [LinearOrder α] in
/-- Sum of lengths of pairwise disjoint slices `[a i, b i)` inside `[0, S.length]` is at most
`S.length`. -/
private theorem sum_disjoint_slices_le {k : ℕ} (S : List α) (a b : Fin k → ℕ)
    (hab : ∀ i : Fin k, a i ≤ b i) (hbS : ∀ i : Fin k, b i ≤ S.length)
    (hstep : ∀ (i : Fin k) (hi : i.val + 1 < k), b i ≤ a ⟨i.val + 1, hi⟩) :
    totalLen (fun i : Fin k ↦ slice S (a i) (b i)) ≤ S.length := by
  rw [totalLen_eq_sum]
  have hlen : ∀ i : Fin k, (slice S (a i) (b i)).length = b i - a i := fun i ↦
    length_slice_of_le S (hbS i)
  simp_rw [hlen]
  have haux : ∀ (m : ℕ) (a' b' : Fin m → ℕ),
      (∀ i, a' i ≤ b' i) →
      (∀ (i : Fin m) (hi : i.val + 1 < m), b' i ≤ a' ⟨i.val + 1, hi⟩) →
      ∑ i : Fin m, (b' i - a' i) ≤ if h0 : 0 < m then b' ⟨m - 1, by omega⟩ else 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro a' b' hab' hstep'
      rw [Fin.sum_univ_castSucc]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
      have ih' := ih (fun i ↦ a' i.castSucc) (fun i ↦ b' i.castSucc)
        (fun i ↦ hab' i.castSucc)
        (fun i hi ↦ by
          have := hstep' i.castSucc (by simp)
          simpa using this)
      cases m with
      | zero =>
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_add]
        exact Nat.sub_le _ _
      | succ m' =>
        simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at ih'
        have hst := hstep' ⟨m', by omega⟩ (Nat.lt_succ_self (m' + 1))
        dsimp only at hst
        have hle := hab' ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩
        have hcast : (⟨m', by omega⟩ : Fin (m' + 1)).castSucc = ⟨m', by omega⟩ := rfl
        have hlast : (Fin.last (m' + 1)) = ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ := rfl
        rw [hcast] at ih'
        rw [hlast]
        omega
  have h1 := haux k a b hab hstep
  split_ifs at h1 with h0
  · exact le_trans h1 (hbS ⟨k - 1, by omega⟩)
  · exact le_trans h1 (Nat.zero_le _)

/-- Single iteration of Algorithm 3 (`ExtendkRepSubseq`, lines 5–10) for candidate `σ`-start
`αs`. -/
def extendKRepStepM {k : ℕ} (hk : 0 < k) (S : List α) (σ : α)
    (A B : List α) (αs : Fin k → ℕ) : TimeM ℕ (List α × List α) := do
  let chk ← checkSigmaSplitPointM S A B σ αs
  match chk with
  | none => return (A, B)
  | some (ls, _) =>
    let e : Fin k → ℕ := fun i ↦
      if hi : i.val + 1 < k then ls ⟨i.val + 1, hi⟩ else S.length
    let B' ← mkcsM hk (fun i ↦ slice S (αs i + 1) (e i)) B
    let nexts' ← finMapKRepM (fun i ↦ nextPtM S B' (αs i))
    let s : Fin k → ℕ := fun i ↦
      if h0 : 0 < i.val then (nexts' ⟨i.val - 1, by omega⟩).getD 0 + 1 else 0
    let A' ← mkcsM hk (fun i ↦ slice S (s i) (αs i)) A
    return (A', B')

/-- Main loop of Algorithm 3 (`ExtendkRepSubseq`, lines 4–11) folding `extendKRepStepM` over a list
of candidate `σ`-starts. -/
def extendKRepLoopM {k : ℕ} (hk : 0 < k) (S : List α) (σ : α) :
    List α → List α → List (Fin k → ℕ) → TimeM ℕ (List α × List α)
  | A, B, [] => return (A, B)
  | A, B, αs :: rest => do
    let (A', B') ← extendKRepStepM hk S σ A B αs
    extendKRepLoopM hk S σ A' B' rest

/-- Algorithm 3 (`ExtendkRepSubseq`): given a string `S`, a nonempty `k`-repeating subsequence `X`,
and a character `σ ∈ X`, returns a maximal `k`-repeating subsequence `Y` of `S` containing `X`. -/
def extendKRepSubseqM {k : ℕ} (hk : 0 < k) (S X : List α) (σ : α) : TimeM ℕ (List α) := do
  let (A₀, B₀) ← splitAtFirstM σ X
  let pos ← occPositionsM S σ
  let starts ← enumPotentialSigmaStartsM (X.count σ) k pos.toArray
  let (A, B) ← extendKRepLoopM hk S σ A₀ B₀ starts
  TimeM.tick (A.length + 1 + B.length)
  return A ++ [σ] ++ B

/-- Specification and per-iteration time bound of one step of Algorithm 3 (`extendKRepStepM`). -/
private theorem extendKRepStepM_spec {k : ℕ} (hk : 0 < k) (S : List α) (σ : α)
    (A B : List α) (αs : Fin k → ℕ) :
    let res := extendKRepStepM hk S σ A B αs
    A <+ res.ret.1 ∧
    B <+ res.ret.2 ∧
    (IsKRepeating k S (A ++ [σ] ++ B) → IsKRepeating k S (res.ret.1 ++ [σ] ++ res.ret.2)) ∧
    (IsSigmaSplitPoint k S A B σ αs →
      ∃ (ls js' : Fin k → ℕ),
        (∀ i : Fin k, prevPt S A (αs i) = some (ls i)) ∧
        (∀ i : Fin k, nextPt S res.ret.2 (αs i) = some (js' i)) ∧
        IsMaximalCommonSubseqFamily
          (fun i : Fin k ↦ slice S (αs i + 1)
            (if hi : i.val + 1 < k then ls ⟨i.val + 1, hi⟩ else S.length))
          res.ret.2 ∧
        IsMaximalCommonSubseqFamily
          (fun i : Fin k ↦ slice S
            (if h0 : 0 < i.val then js' ⟨i.val - 1, by omega⟩ + 1 else 0) (αs i))
          res.ret.1) ∧
    res.time ≤ 40 * k * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1) := by
  unfold extendKRepStepM
  simp only [TimeM.ret_bind, TimeM.time_bind]
  have hchk_spec := checkSigmaSplitPointM_spec S A B σ αs
  have hchk_time := checkSigmaSplitPointM_time_le hk S A B σ αs
  set n := S.length
  set L := Nat.clog 2 (n + 1)
  cases hchk : (checkSigmaSplitPointM S A B σ αs).ret with
  | none =>
    simp only [TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
    refine ⟨List.Sublist.refl A, List.Sublist.refl B, id, ?_, ?_⟩
    · intro hsp
      exact absurd hsp (hchk_spec.2.mp hchk)
    · have h1 : 6 * k * (n + 1) ≤ 40 * k * (n + 1) * (L + 1) := by nlinarith
      omega
  | some p =>
    rcases p with ⟨ls, js⟩
    rcases hchk_spec.1 ls js hchk with ⟨hsp, hprev, hnext⟩
    let e : Fin k → ℕ := fun i ↦ if hi : i.val + 1 < k then ls ⟨i.val + 1, hi⟩ else S.length
    have hprev_le : ∀ i : Fin k, ls i ≤ αs i ∧ A <+ slice S (ls i) (αs i) := by
      intro i
      rcases (prevPt_eq_some_iff S A (hsp.1 i).1).mp (hprev i) with ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
    have hnext_le : ∀ i : Fin k, αs i ≤ js i ∧ js i < S.length ∧
        B <+ slice S (αs i + 1) (js i + 1) := by
      intro i
      rcases (nextPt_eq_some_iff S B (hsp.1 i).1).mp (hnext i) with ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3⟩
    have hjl : ∀ (i : Fin k) (hi : i.val + 1 < k), js i < ls ⟨i.val + 1, hi⟩ := by
      intro i hi
      rcases hsp.2.2 i hi with ⟨j, l, hj, hl, hlt⟩
      have hjeq : j = js i := Option.some.inj (hj.symm.trans (hnext i))
      have hleq : l = ls ⟨i.val + 1, hi⟩ := Option.some.inj (hl.symm.trans (hprev ⟨i.val + 1, hi⟩))
      omega
    have he_gt : ∀ i : Fin k, αs i < e i ∧ e i ≤ S.length := by
      intro i
      dsimp only [e]
      split_ifs with hi
      · have h1 := (hnext_le i).1
        have h2 := hjl i hi
        have h3 := (hprev_le ⟨i.val + 1, hi⟩).1
        have h4 := (hsp.1 ⟨i.val + 1, hi⟩).1
        omega
      · exact ⟨(hsp.1 i).1, le_rfl⟩
    have hcommB : IsCommonSubseqFamily (fun i ↦ slice S (αs i + 1) (e i)) B := by
      intro i
      have hsub := (hnext_le i).2.2
      have hle : js i + 1 ≤ e i := by
        dsimp only [e]
        split_ifs with hi
        · exact hjl i hi
        · exact (hnext_le i).2.1
      exact hsub.trans (slice_sublist_of_le S le_rfl hle)
    have htotB : totalLen (fun i ↦ slice S (αs i + 1) (e i)) ≤ n := by
      refine sum_disjoint_slices_le S (fun i ↦ αs i + 1) e
        (fun i ↦ (he_gt i).1) (fun i ↦ (he_gt i).2) ?_
      intro i hi
      dsimp only [e]
      simp only [hi, ↓reduceDIte]
      have := (hprev_le ⟨i.val + 1, hi⟩).1
      omega
    have hmcsB := mkcsM_correct hk (fun i ↦ slice S (αs i + 1) (e i)) B hcommB
    have htimeB : (mkcsM hk (fun i ↦ slice S (αs i + 1) (e i)) B).time ≤
        16 * k * (n + 1) * (L + 1) := by
      refine le_trans (mkcsM_time_le hk _ B hcommB) ?_
      have hc : Nat.clog 2 (totalLen (fun i ↦ slice S (αs i + 1) (e i)) + 1) ≤ L :=
        Nat.clog_monotone 2 (Nat.add_le_add_right htotB 1)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left (16 * k) (Nat.add_le_add_right htotB 1))
        (Nat.add_le_add_right hc 1)
    set B' := (mkcsM hk (fun i ↦ slice S (αs i + 1) (e i)) B).ret
    -- Establish `nextPt S B' (αs i) = some (js' i)` with `js' i < e i`
    have hnextB' : ∀ i : Fin k, ∃ j', nextPt S B' (αs i) = some j' ∧ αs i ≤ j' ∧ j' < e i := by
      intro i
      have hsubB' : B' <+ slice S (αs i + 1) (e i) := hmcsB.1.1 i
      by_cases hB' : B' = []
      · exact ⟨αs i, by rw [hB', nextPt_nil S (hsp.1 i).1], le_rfl, (he_gt i).1⟩
      · have hgt : αs i + 1 < e i := by
          by_contra hle
          have hnil : slice S (αs i + 1) (e i) = [] := slice_eq_nil_of_le S (by omega)
          rw [hnil, List.sublist_nil] at hsubB'
          exact hB' hsubB'
        have hdrop : B' <+ S.drop (αs i + 1) := by
          rw [← slice_length_end]
          exact hsubB'.trans (slice_sublist_of_le S le_rfl (he_gt i).2)
        cases hj' : nextPt S B' (αs i) with
        | none => exact absurd hdrop ((nextPt_eq_none_iff S B' (hsp.1 i).1).mp hj')
        | some j' =>
          rcases (nextPt_eq_some_iff S B' (hsp.1 i).1).mp hj' with ⟨h1, _, _, hmin⟩
          refine ⟨j', rfl, h1, ?_⟩
          by_contra hge
          have hsub' : B' <+ slice S (αs i + 1) ((e i - 1) + 1) := by
            rwa [Nat.sub_add_cancel (by omega)]
          exact hmin (e i - 1) (by omega) (by omega) hsub'
    choose js' hjs'_eq hjs'_ge hjs'_lt using hnextB'
    have hnexts'_eq : ∀ i : Fin k,
        (finMapKRepM (fun j ↦ nextPtM S B' (αs j))).ret i = some (js' i) := by
      intro i
      rw [finMapKRepM_ret, nextPtM_ret, hjs'_eq i]
    let s : Fin k → ℕ := fun i ↦
      if h0 : 0 < i.val then
        ((finMapKRepM (fun j ↦ nextPtM S B' (αs j))).ret ⟨i.val - 1, by omega⟩).getD 0 + 1
      else 0
    have hs_eq : ∀ i : Fin k, s i =
        if h0 : 0 < i.val then js' ⟨i.val - 1, by omega⟩ + 1 else 0 := by
      intro i
      dsimp only [s]
      split_ifs with h0
      · rw [hnexts'_eq, Option.getD_some]
      · rfl
    have hs_le_ls : ∀ i : Fin k, s i ≤ ls i := by
      intro i
      rw [hs_eq i]
      split_ifs with h0
      · have hlt := hjs'_lt ⟨i.val - 1, by omega⟩
        have hidx : (i.val - 1) + 1 < k := by omega
        have he_prev : e ⟨i.val - 1, by omega⟩ = ls i := by
          dsimp only [e]
          simp only [hidx, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
        rw [he_prev] at hlt
        omega
      · exact Nat.zero_le _
    have hcommA : IsCommonSubseqFamily (fun i ↦ slice S (s i) (αs i)) A := by
      intro i
      exact (hprev_le i).2.trans (slice_sublist_of_le S (hs_le_ls i) le_rfl)
    have htotA : totalLen (fun i ↦ slice S (s i) (αs i)) ≤ n := by
      refine sum_disjoint_slices_le S s αs
        (fun i ↦ le_trans (hs_le_ls i) (hprev_le i).1)
        (fun i ↦ le_of_lt (hsp.1 i).1) ?_
      intro i hi
      rw [hs_eq ⟨i.val + 1, hi⟩]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
      have hfin : (⟨i.val, by omega⟩ : Fin k) = i := rfl
      rw [hfin]
      have := hjs'_ge i
      omega
    have hmcsA := mkcsM_correct hk (fun i ↦ slice S (s i) (αs i)) A hcommA
    have htimeA : (mkcsM hk (fun i ↦ slice S (s i) (αs i)) A).time ≤
        16 * k * (n + 1) * (L + 1) := by
      refine le_trans (mkcsM_time_le hk _ A hcommA) ?_
      have hc : Nat.clog 2 (totalLen (fun i ↦ slice S (s i) (αs i)) + 1) ≤ L :=
        Nat.clog_monotone 2 (Nat.add_le_add_right htotA 1)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left (16 * k) (Nat.add_le_add_right htotA 1))
        (Nat.add_le_add_right hc 1)
    set A' := (mkcsM hk (fun i ↦ slice S (s i) (αs i)) A).ret
    -- Establish `IsSigmaSplitPoint k S A' B' σ αs`
    have hprevA' : ∀ i : Fin k, ∃ l', prevPt S A' (αs i) = some l' ∧ s i ≤ l' ∧ l' ≤ αs i := by
      intro i
      have hsubA' : A' <+ slice S (s i) (αs i) := hmcsA.1.1 i
      have htake : A' <+ S.take (αs i) := by
        rw [← slice_zero]
        exact hsubA'.trans (slice_sublist_of_le S (Nat.zero_le _) le_rfl)
      cases hl' : prevPt S A' (αs i) with
      | none => exact absurd htake ((prevPt_eq_none_iff S A' (hsp.1 i).1).mp hl')
      | some l' =>
        rcases (prevPt_eq_some_iff S A' (hsp.1 i).1).mp hl' with ⟨h1, _, hmax⟩
        refine ⟨l', rfl, ?_, h1⟩
        by_contra hlt
        exact hmax (s i) (by omega) (le_trans (hs_le_ls i) (hprev_le i).1) hsubA'
    have hsp' : IsSigmaSplitPoint k S A' B' σ αs := by
      refine ⟨hsp.1, ?_, ?_⟩
      · intro i
        rcases hprevA' i with ⟨l', hl', _, _⟩
        exact ⟨by rw [hl']; rfl, by rw [hjs'_eq i]; rfl⟩
      · intro i hi
        rcases hprevA' ⟨i.val + 1, hi⟩ with ⟨l', hl', hsl', _⟩
        rw [hs_eq ⟨i.val + 1, hi⟩] at hsl'
        simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at hsl'
        have hfin : (⟨i.val, by omega⟩ : Fin k) = i := rfl
        rw [hfin] at hsl'
        exact ⟨js' i, l', hjs'_eq i, hl', by omega⟩
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
    refine ⟨hmcsA.2, hmcsB.2, ?_, ?_, ?_⟩
    · intro _
      exact (lemma_4_2_isKRepeating_iff_exists_sigmaSplitPoint hk S A' B' σ).mpr ⟨αs, hsp'⟩
    · intro _
      refine ⟨ls, js', hprev, hjs'_eq, hmcsB.1, ?_⟩
      have hfun : (fun i : Fin k ↦
          slice S (if h0 : 0 < i.val then js' ⟨i.val - 1, by omega⟩ + 1 else 0) (αs i)) =
          (fun i : Fin k ↦ slice S (s i) (αs i)) := by
        funext i; rw [hs_eq i]
      rw [hfun]
      exact hmcsA.1
    · rw [finMapKRepM_time]
      have hnext_time : ∑ i : Fin k, (nextPtM S B' (αs i)).time ≤ k * (n + 1) := by
        have h1 : ∑ i : Fin k, (nextPtM S B' (αs i)).time ≤ ∑ _i : Fin k, (n + 1) :=
          Finset.sum_le_sum (fun i _ ↦ nextPtM_time_le S B' (αs i))
        simpa [Finset.sum_const] using h1
      have hlin : 6 * k * (n + 1) + k * (n + 1) ≤ 8 * k * (n + 1) * (L + 1) := by nlinarith
      change (checkSigmaSplitPointM S A B σ αs).time +
          ((mkcsM hk (fun i ↦ slice S (αs i + 1) (e i)) B).time +
            ((∑ i : Fin k, (nextPtM S B' (αs i)).time) +
              (mkcsM hk (fun i ↦ slice S (s i) (αs i)) A).time)) ≤
          40 * k * (n + 1) * (L + 1)
      linarith

/-- Loop invariant for `extendKRepLoopM`: monotone growth of `(A, B)`, preservation of
`k`-repeatingness, per-element post-visit witness, and linear-in-`starts.length` time bound. -/
private theorem extendKRepLoopM_spec {k : ℕ} (hk : 0 < k) (S : List α) (σ : α)
    (starts : List (Fin k → ℕ)) :
    ∀ (A B : List α),
      let res := extendKRepLoopM hk S σ A B starts
      A <+ res.ret.1 ∧
      B <+ res.ret.2 ∧
      (IsKRepeating k S (A ++ [σ] ++ B) → IsKRepeating k S (res.ret.1 ++ [σ] ++ res.ret.2)) ∧
      (∀ p ∈ starts, ∃ A_p B_p : List α,
        A <+ A_p ∧ B <+ B_p ∧
        (extendKRepStepM hk S σ A_p B_p p).ret.1 <+ res.ret.1 ∧
        (extendKRepStepM hk S σ A_p B_p p).ret.2 <+ res.ret.2) ∧
      res.time ≤ starts.length * (40 * k * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1)) := by
  induction starts with
  | nil =>
    intro A B
    simp only [extendKRepLoopM, TimeM.ret_pure, TimeM.time_pure, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.length_nil, Nat.zero_mul]
    exact ⟨List.Sublist.refl A, List.Sublist.refl B, id, trivial, le_rfl⟩
  | cons αs rest ih =>
    intro A B
    unfold extendKRepLoopM
    simp only [TimeM.ret_bind, TimeM.time_bind]
    have hstep := extendKRepStepM_spec hk S σ A B αs
    set step := (extendKRepStepM hk S σ A B αs).ret
    have hih := ih step.1 step.2
    refine ⟨hstep.1.trans hih.1, hstep.2.1.trans hih.2.1,
      fun h ↦ hih.2.2.1 (hstep.2.2.1 h), ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨A, B, List.Sublist.refl A, List.Sublist.refl B, hih.1, hih.2.1⟩
      · rcases hih.2.2.2.1 p hmem with ⟨A_p, B_p, h1, h2, h3, h4⟩
        exact ⟨A_p, B_p, hstep.1.trans h1, hstep.2.1.trans h2, h3, h4⟩
    · have ht1 := hstep.2.2.2.2
      have ht2 := hih.2.2.2.2
      rw [List.length_cons]
      have hmul : (rest.length + 1) * (40 * k * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1)) =
          rest.length * (40 * k * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1)) +
          40 * k * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1) := by ring
      omega

/-- Theorem 4.1 (`thm:kextendcorrectness`): given `k > 0`, a string `S`, a `k`-repeating
subsequence `X` of `S`, and `σ ∈ X`, Algorithm 3 (`extendKRepSubseqM`) returns a maximal
`k`-repeating subsequence `Y` of `S` containing `X` in
`O(choose (R + k) k * k * n * log n)` time, where `R = S.count σ - k * X.count σ`. -/
theorem theorem_4_1_extendKRepSubseq {k : ℕ} (hk : 0 < k) {S X : List α} {σ : α}
    (hX : IsKRepeating k S X) (hσ : σ ∈ X) :
    let res := extendKRepSubseqM hk S X σ
    IsMaximalKRepeating k S res.ret ∧
    X <+ res.ret ∧
    res.time ≤
      48 * Nat.choose (S.count σ - k * X.count σ + k) k *
        k * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1) := by
  have hr : 0 < X.count σ := List.count_pos_iff.mpr hσ
  have hkr : k * X.count σ ≤ S.count σ := by
    have h1 := hX.2.count_le σ
    rwa [count_repeatList] at h1
  have hsplit := splitAtFirstM_spec σ hσ
  set A₀ := (splitAtFirstM σ X).ret.1
  set B₀ := (splitAtFirstM σ X).ret.2
  have hA1 := lemma_A_1_enumPotentialSigmaStarts hk hr S σ
  set starts := (enumPotentialSigmaStartsM (X.count σ) k (occPositions S σ).toArray).ret
  have hloop := extendKRepLoopM_spec hk S σ starts A₀ B₀
  set A := (extendKRepLoopM hk S σ A₀ B₀ starts).ret.1
  set B := (extendKRepLoopM hk S σ A₀ B₀ starts).ret.2
  have hret_eq : (extendKRepSubseqM hk S X σ).ret = A ++ [σ] ++ B := by
    unfold extendKRepSubseqM
    simp only [TimeM.ret_bind, TimeM.ret_pure, occPositionsM_ret]
    rfl
  have hX_sub_AB : X <+ A ++ [σ] ++ B := by
    rw [hsplit.1]
    exact (hloop.1.append (List.Sublist.refl [σ])).append hloop.2.1
  have hAB_krep : IsKRepeating k S (A ++ [σ] ++ B) := by
    apply hloop.2.2.1
    rw [← hsplit.1]
    exact hX
  refine ⟨⟨hret_eq ▸ hAB_krep, ?_⟩, hret_eq ▸ hX_sub_AB, ?_⟩
  · intro Y hYkrep hABY
    rw [hret_eq] at hABY ⊢
    rcases observation_4_1_prefix_suffix_extend A B Y σ hABY with ⟨A', B', rfl, hAA', hBB'⟩
    rcases (lemma_4_2_isKRepeating_iff_exists_sigmaSplitPoint hk S A' B' σ).mp hYkrep with ⟨p, hp'⟩
    have hp_mem : p ∈ starts :=
      (corollary_A_1_enumPotentialSigmaStarts_of_kRepeating hk hX hσ).2
        A₀ B₀ A' B' hsplit.1 hsplit.2 (hloop.1.trans hAA') (hloop.2.1.trans hBB') p hp'
    rcases hloop.2.2.2.1 p hp_mem with ⟨A_p, B_p, _, _, hApA, hBpB⟩
    have hstep := extendKRepStepM_spec hk S σ A_p B_p p
    set A_p' := (extendKRepStepM hk S σ A_p B_p p).ret.1
    set B_p' := (extendKRepStepM hk S σ A_p B_p p).ret.2
    have hp_mid : IsSigmaSplitPoint k S A_p B_p σ p :=
      lemma_4_3_sigmaSplitPoint_of_sublist (hstep.1.trans (hApA.trans hAA'))
        (hstep.2.1.trans (hBpB.trans hBB')) hp'
    rcases hstep.2.2.2.1 hp_mid with ⟨ls, js', hprev_p, hnext_p', hmcsB', hmcsA'⟩
    -- Step 1: Show `B' = B_p'`, hence `B = B'`
    have hcommB' : IsCommonSubseqFamily
        (fun i : Fin k ↦ slice S (p i + 1)
          (if hi : i.val + 1 < k then ls ⟨i.val + 1, hi⟩ else S.length)) B' := by
      intro i
      rcases Option.isSome_iff_exists.mp (hp'.2.1 i).2 with ⟨j', hj'⟩
      rcases (nextPt_eq_some_iff S B' (hp'.1 i).1).mp hj' with ⟨_, hj'S, hB'sub, _⟩
      by_cases hi : i.val + 1 < k
      · simp only [hi, ↓reduceDIte]
        rcases hp'.2.2 i hi with ⟨j1, l1, hj1, hl1, hj1l1⟩
        have hjeq : j1 = j' := Option.some.inj (hj1.symm.trans hj')
        subst hjeq
        rcases prevPt_antitone (hp'.1 ⟨i.val + 1, hi⟩).1 (hstep.1.trans (hApA.trans hAA')) hl1 with
          ⟨l_p, hlp_eq, hl1_le⟩
        have hlpeq : l_p = ls ⟨i.val + 1, hi⟩ :=
          Option.some.inj (hlp_eq.symm.trans (hprev_p ⟨i.val + 1, hi⟩))
        exact hB'sub.trans (slice_sublist_of_le S le_rfl (by omega))
      · simp only [hi, ↓reduceDIte]
        exact hB'sub.trans (slice_sublist_of_le S le_rfl hj'S)
    have hB'eq : B' = B_p' := hmcsB'.2 B' hcommB' (hBpB.trans hBB')
    have hBeq : B = B' := by
      have hlen1 : B.length ≤ B'.length := hBB'.length_le
      have hlen2 : B'.length ≤ B.length := by rw [hB'eq]; exact hBpB.length_le
      exact hBB'.eq_of_length (le_antisymm hlen1 hlen2)
    -- Step 2: Show `A' = A_p'`, hence `A = A'`
    have hcommA' : IsCommonSubseqFamily
        (fun i : Fin k ↦ slice S
          (if h0 : 0 < i.val then js' ⟨i.val - 1, by omega⟩ + 1 else 0) (p i)) A' := by
      intro i
      rcases Option.isSome_iff_exists.mp (hp'.2.1 i).1 with ⟨l', hl'⟩
      rcases (prevPt_eq_some_iff S A' (hp'.1 i).1).mp hl' with ⟨_, hA'sub, _⟩
      by_cases h0 : 0 < i.val
      · simp only [h0, ↓reduceDIte]
        have hi_prev : (i.val - 1) + 1 < k := by omega
        rcases hp'.2.2 ⟨i.val - 1, by omega⟩ hi_prev with ⟨j1, l1, hj1, hl1, hj1l1⟩
        have hidx : (⟨(⟨i.val - 1, by omega⟩ : Fin k).val + 1, hi_prev⟩ : Fin k) = i := by
          ext; dsimp only; omega
        rw [hidx] at hl1
        have hleq : l1 = l' := Option.some.inj (hl1.symm.trans hl')
        have hjeq : j1 = js' ⟨i.val - 1, by omega⟩ := by
          have hj_p' : nextPt S B_p' (p ⟨i.val - 1, by omega⟩) =
              some (js' ⟨i.val - 1, by omega⟩) := hnext_p' ⟨i.val - 1, by omega⟩
          rw [← hB'eq] at hj_p'
          exact Option.some.inj (hj1.symm.trans hj_p')
        exact hA'sub.trans (slice_sublist_of_le S (by omega) le_rfl)
      · simp only [h0, ↓reduceDIte]
        exact hA'sub.trans (slice_sublist_of_le S (Nat.zero_le l') le_rfl)
    have hA'eq : A' = A_p' := hmcsA'.2 A' hcommA' (hApA.trans hAA')
    have hAeq : A = A' := by
      have hlen1 : A.length ≤ A'.length := hAA'.length_le
      have hlen2 : A'.length ≤ A.length := by rw [hA'eq]; exact hApA.length_le
      exact hAA'.eq_of_length (le_antisymm hlen1 hlen2)
    rw [hAeq, hBeq]
  · unfold extendKRepSubseqM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero,
      occPositionsM_time, occPositionsM_ret]
    set n := S.length
    set L := Nat.clog 2 (n + 1)
    set C := Nat.choose (S.count σ - k * X.count σ + k) k
    have hC_pos : 1 ≤ C := Nat.choose_pos (Nat.le_add_left k _)
    have ht_split : (splitAtFirstM σ X).time ≤ n :=
      le_trans (splitAtFirstM_time_le σ X) hX.1.length_le
    have ht_enum : (enumPotentialSigmaStartsM (X.count σ) k (occPositions S σ).toArray).time ≤
        4 * k * C := hA1.2.2.2
    have hstarts_len : starts.length = C := by
      have hlen := hA1.2.2.1
      simp only [hkr, ↓reduceIte] at hlen
      exact hlen
    have ht_loop : (extendKRepLoopM hk S σ A₀ B₀ starts).time ≤
        40 * C * k * (n + 1) * (L + 1) := by
      have h1 := hloop.2.2.2.2
      rw [hstarts_len] at h1
      have hrew : C * (40 * k * (n + 1) * (L + 1)) = 40 * C * k * (n + 1) * (L + 1) := by ring
      omega
    have hAB_len : A.length + 1 + B.length ≤ n := by
      have h1 := hAB_krep.1.length_le
      simp only [List.length_append, List.length_singleton] at h1
      omega
    have hrem : n + (n + 1) + 4 * k * C + n ≤ 8 * C * k * (n + 1) * (L + 1) := by
      have h1 : 3 * n + 1 ≤ 4 * (n + 1) := by omega
      have h2 : 4 * (n + 1) ≤ 4 * C * k * (n + 1) * (L + 1) := by
        have hck : 1 ≤ C * k := Nat.mul_pos hC_pos hk
        have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
        have h3 : 1 ≤ C * k * (L + 1) := Nat.mul_pos hck hL1
        have h4 : 4 * (n + 1) * 1 ≤ 4 * (n + 1) * (C * k * (L + 1)) :=
          Nat.mul_le_mul_left _ h3
        linarith
      have h3 : 4 * k * C ≤ 4 * C * k * (n + 1) * (L + 1) := by
        have h4 : 1 ≤ (n + 1) * (L + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos L)
        have h5 : 4 * k * C * 1 ≤ 4 * k * C * ((n + 1) * (L + 1)) := Nat.mul_le_mul_left _ h4
        linarith
      linarith
    linarith

/-- Corollary 4.1 algorithm: computes a maximal `k`-repeating subsequence of an arbitrary string
`S` for any `k ≥ 1`. -/
def findMaximalKRepeatingM {k : ℕ} (hk : 0 < k) (S : List α) : TimeM ℕ (List α) := do
  let opt ← findRepeatedLetterM k S
  match opt with
  | none => return []
  | some σ =>
    let pos ← occPositionsM S σ
    let r := pos.length / k
    extendKRepSubseqM hk S (List.replicate r σ) σ

/-- Corollary 4.1 (`cor:correctnessoffindone`): for any `k ≥ 1` and string `S` of length `n`,
`findMaximalKRepeatingM hk S` computes a maximal `k`-repeating subsequence of `S` in
`O(k * choose (2k - 1) k * n * log n)` time. -/
theorem corollary_4_1_findMaximalKRepeating {k : ℕ} (hk : 0 < k) (S : List α) :
    let res := findMaximalKRepeatingM hk S
    IsMaximalKRepeating k S res.ret ∧
    res.time ≤
      54 * k * Nat.choose (2 * k - 1) k * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1) := by
  unfold findMaximalKRepeatingM
  simp only [TimeM.ret_bind, TimeM.time_bind]
  set n := S.length
  set L := Nat.clog 2 (n + 1)
  have ht_find_le : (findRepeatedLetterM k S).time ≤ 4 * (n + 1) * (L + 1) := by
    have h1 := findRepeatedLetterM_time_le k S
    have hc : Nat.clog 2 n ≤ L := Nat.clog_monotone 2 (Nat.le_succ n)
    have h2 : n * Nat.clog 2 n ≤ n * L := Nat.mul_le_mul_left n hc
    nlinarith
  have hC_pos : 1 ≤ Nat.choose (2 * k - 1) k := Nat.choose_pos (by omega)
  cases hopt : (findRepeatedLetterM k S).ret with
  | none =>
    simp only [TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
    refine ⟨⟨⟨List.nil_sublist S, ?_⟩, ?_⟩, ?_⟩
    · rw [repeatList_nil]
      exact List.nil_sublist S
    · intro Y hY _
      cases Y with
      | nil => rfl
      | cons a Y' =>
        exfalso
        have h1 := hY.2.count_le a
        rw [count_repeatList, List.count_cons_self] at h1
        have hlt : S.count a < k := findRepeatedLetterM_eq_none hk hopt a
        have hge : k ≤ k * (Y'.count a + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos _)
        omega
    · have h1 : 1 ≤ k * Nat.choose (2 * k - 1) k := Nat.mul_pos hk hC_pos
      have h2 : 4 * (n + 1) * (L + 1) * 1 ≤
          4 * (n + 1) * (L + 1) * (k * Nat.choose (2 * k - 1) k) := Nat.mul_le_mul_left _ h1
      nlinarith
  | some σ =>
    simp only [TimeM.ret_bind, TimeM.time_bind, occPositionsM_ret, occPositionsM_time]
    have hσ_cnt : k ≤ S.count σ := findRepeatedLetterM_eq_some hk hopt
    have hpos_len : (occPositions S σ).length = S.count σ := length_occPositions S σ
    set r := (occPositions S σ).length / k
    have hr_eq : r = S.count σ / k := by dsimp only [r]; rw [hpos_len]
    have hr_pos : 0 < r := by
      rw [hr_eq]
      exact Nat.div_pos hσ_cnt hk
    have hkr_le : k * r ≤ S.count σ := by
      rw [hr_eq]
      exact Nat.mul_div_le (S.count σ) k
    have hX_krep : IsKRepeating k S (List.replicate r σ) := by
      refine ⟨(replicate_sublist_iff_le_count S σ r).mpr ?_, ?_⟩
      · have h1 : r ≤ k * r := Nat.le_mul_of_pos_left r hk
        omega
      · rw [repeatList_replicate, replicate_sublist_iff_le_count]
        exact hkr_le
    have hσ_mem : σ ∈ List.replicate r σ := List.mem_replicate.mpr ⟨by omega, rfl⟩
    have hthm := theorem_4_1_extendKRepSubseq hk hX_krep hσ_mem
    refine ⟨hthm.1, ?_⟩
    have hcnt_X : (List.replicate r σ).count σ = r := List.count_replicate_self
    have hR_le : S.count σ - k * (List.replicate r σ).count σ + k ≤ 2 * k - 1 := by
      rw [hcnt_X]
      have hdiv : S.count σ = k * r + S.count σ % k := by
        rw [hr_eq]
        exact (Nat.div_add_mod (S.count σ) k).symm
      have hmod : S.count σ % k < k := Nat.mod_lt (S.count σ) hk
      omega
    have hchoose_le : Nat.choose (S.count σ - k * (List.replicate r σ).count σ + k) k ≤
        Nat.choose (2 * k - 1) k := Nat.choose_le_choose k hR_le
    have ht_ext : (extendKRepSubseqM hk S (List.replicate r σ) σ).time ≤
        48 * k * Nat.choose (2 * k - 1) k * (n + 1) * (L + 1) := by
      refine le_trans hthm.2.2 ?_
      have hmul := Nat.mul_le_mul_right (k * (n + 1) * (L + 1))
        (Nat.mul_le_mul_left 48 hchoose_le)
      linarith
    have hrem : 4 * (n + 1) * (L + 1) + (n + 1) ≤
        6 * k * Nat.choose (2 * k - 1) k * (n + 1) * (L + 1) := by
      have h1 : 1 ≤ k * Nat.choose (2 * k - 1) k := Nat.mul_pos hk hC_pos
      have h2 : n + 1 ≤ (n + 1) * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
      have h3 : 5 * (n + 1) * (L + 1) * 1 ≤
          5 * (n + 1) * (L + 1) * (k * Nat.choose (2 * k - 1) k) := Nat.mul_le_mul_left _ h1
      linarith
    linarith

/-- Abstract / Section 1 inequality: for every `k ≥ 1`, `k * choose (2k - 1) k < k * 4^k`
(since `2 * choose (2k - 1) k = choose (2k) k ≤ 2^(2k) = 4^k`). -/
theorem k_mul_choose_lt_k_mul_four_pow {k : ℕ} (hk : 0 < k) :
    k * Nat.choose (2 * k - 1) k < k * 4 ^ k := by
  have h2c : 2 * Nat.choose (2 * k - 1) k = Nat.choose (2 * k) k := by
    cases k with
    | zero => omega
    | succ m =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h2, h1]
      have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have h3 := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rwa [hsub] at h3
      rw [Nat.choose_succ_succ (2 * m + 1) m, Nat.succ_eq_add_one, hsymm]
      omega
  have hle_pow : Nat.choose (2 * k) k ≤ 4 ^ k := by
    have hsum := Nat.sum_range_choose (2 * k)
    have hmem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    have hsingle : Nat.choose (2 * k) k ≤ ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    rw [hsum] at hsingle
    have hpow : 2 ^ (2 * k) = 4 ^ k := by
      rw [pow_mul]
      norm_num
    rwa [hpow] at hsingle
  have hpos : 0 < Nat.choose (2 * k - 1) k := Nat.choose_pos (by omega)
  have hlt : Nat.choose (2 * k - 1) k < 4 ^ k := by omega
  exact Nat.mul_lt_mul_of_pos_left hlt hk

end Algorithm3

section GroundWitness

/-- Non-vacuity ground witness for `k = 3`: on `S = [0, 1, 2, 0, 1, 2, 0, 1, 2]` (alphabet `Fin 3`),
`X = [0]` is `3`-repeating, `extendKRepSubseqM` returns a maximal `3`-repeating subsequence
containing `[0]`, and `findMaximalKRepeatingM` returns a maximal `3`-repeating subsequence
within the proven time bound. -/
theorem k_repeating_witness_k3 :
    let S : List (Fin 3) := [0, 1, 2, 0, 1, 2, 0, 1, 2]
    let X : List (Fin 3) := [0]
    IsKRepeating 3 S X ∧
    IsMaximalKRepeating 3 S (extendKRepSubseqM (k := 3) (by decide) S X 0).ret ∧
    X <+ (extendKRepSubseqM (k := 3) (by decide) S X 0).ret ∧
    IsMaximalKRepeating 3 S (findMaximalKRepeatingM (k := 3) (by decide) S).ret := by
  intro S X
  have hX : IsKRepeating 3 S X := by
    refine ⟨?_, ?_⟩
    · exact List.Sublist.cons_cons 0 (List.nil_sublist _)
    · change [0, 0, 0] <+ [0, 1, 2, 0, 1, 2, 0, 1, 2]
      exact List.Sublist.cons_cons 0 (List.Sublist.cons 1 (List.Sublist.cons 2
        (List.Sublist.cons_cons 0 (List.Sublist.cons 1 (List.Sublist.cons 2
          (List.Sublist.cons_cons 0 (List.nil_sublist _)))))))
  have h0 : (0 : Fin 3) ∈ X := by simp [X]
  have hthm := theorem_4_1_extendKRepSubseq (k := 3) (by decide) hX h0
  have hcor := corollary_4_1_findMaximalKRepeating (k := 3) (by decide) S
  exact ⟨hX, hthm.1, hthm.2.1, hcor.1⟩

end GroundWitness

end

end Papers.arxiv_2601_12200
