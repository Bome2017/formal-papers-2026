module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Low-Pathwidth GRAND:
   Exact Likelihood-Ordered Enumeration for BPSK Transmission over Correlated Gaussian Noise",
   arXiv:2607.28363, https://arxiv.org/abs/2607.28363v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28363.DecoderTrellis
public import Papers.arxiv_2607_28363.PathDecomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Suffix-Guided Best-First Enumeration and Output-Sensitive Queue Accounting

Formalizes the suffix-guided best-first (exact A*) trellis enumerator, insertion-index
deterministic tie-breaking, exactness under arbitrary real-valued (including negative) branch
costs, backward suffix dynamic-programming state and branch complexity, output-sensitive online
priority-queue accounting, and worst-case codebook-membership query bounds from
`arXiv:2607.28363v1` under standard Lean axioms.

## Main declarations
- `suffixDP`, `suffixCompletionCost`, `suffixDP_le_suffixCompletionCost`,
  `exists_suffixCompletionCost_eq_suffixDP`, `suffixDP_eq_min_completion`
- `TrellisPrefix`, `card_trellisPrefix`, `emptyPrefix`, `completePrefix`, `prefixToWord`,
  `extendPrefix`, `parentPrefix`, `lastBit`, `prefixEndState`, `partialPathCost`, `astarKey`,
  `astarKey_le_extendPrefix`, `min_astarKey_extendPrefix`, `ExtendsPrefix`,
  `astarKey_eq_min_quadMetric_extending`
- `QueueEntry`, `QueueEntry.LexLt`, `BestFirstState`, `bestFirstInitState`, `bestFirstStep`,
  `bestFirstSearch`, `bestFirstEmitted`, `bestFirstEmitted_monotone`,
  `bestFirstEmitted_monotone_quadMetric`, `bestFirstEmitted_nodup`, `bestFirstEmitted_complete`,
  `bestFirstSeq`, `bestFirstSeq_bijective`, `bestFirstSeq_isMetricOrderedEnumeration`,
  `lpGrand_bestFirstSeq_ml_and_map_optimal`
- `suffixDP_table_card`, `suffixDP_branch_eval_card`, `bestFirstTrace`, `removalsUntilEmission`,
  `expansionsUntilEmission`, `childInsertionsUntilEmission`, `peakQueueSize`,
  `online_queue_accounting`, `worst_case_firstHitQueryIndex`, `worst_case_bestFirstSeq_queries`,
  `worst_case_pathDecomp_queries`, `bestFirst_benchmark_witness`

## Source correspondence
- Backward suffix DP (`arXiv:2607.28363v1`): `app:k_shortest_paths`, `eq:suffix_dp`,
  `rem:pathwidth_accounting`
- Partial prefixes, costs, transitions, A* keys: `eq:partial_path_cost`, `eq:astar_key`,
  `eq:child_state`, `eq:child_cost`
- Best-first search, tie-breaking, exactness: `app:k_shortest_paths`, `alg:lp_grand`, `thm:trellis`
- Complexity, queue accounting, worst-case queries: `rem:pathwidth_accounting`,
  `rem:output_sensitive_cost`, `app:k_shortest_paths`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_28363

open scoped BigOperators Matrix

section SuffixDynamicProgramming

/-- Backward suffix dynamic-programming cost-to-go `J_i(u)` under arbitrary real branch costs. -/
noncomputable def suffixDP {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : Fin (n + 1) → BandedState ν → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0) fun i ih u ↦
    min (bandedBranchCost Q r ν i u 0 + ih (bandedTransition ν u 0))
        (bandedBranchCost Q r ν i u 1 + ih (bandedTransition ν u 1))
theorem suffixDP_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n))
    (ν : ℕ) : suffixDP Q r ν = Fin.reverseInduction (fun _ ↦ 0) fun i ih u ↦
      min (bandedBranchCost Q r ν i u 0 + ih (bandedTransition ν u 0))
          (bandedBranchCost Q r ν i u 1 + ih (bandedTransition ν u 1)) := by rfl

/-- Terminal boundary condition `J_n(u) = 0` at `Fin.last n`. -/
@[simp] theorem suffixDP_last {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (u : BandedState ν) :
    suffixDP Q r ν (Fin.last n) u = 0 := by
  rw [congrFun (suffixDP_def Q r ν) (Fin.last n), Fin.reverseInduction_last]
/-- Backward dynamic-programming Bellman recurrence across nonterminal layer `i : Fin n`. -/
@[simp] theorem suffixDP_castSucc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (u : BandedState ν) :
    suffixDP Q r ν i.castSucc u =
      min (bandedBranchCost Q r ν i u 0 + suffixDP Q r ν i.succ (bandedTransition ν u 0))
          (bandedBranchCost Q r ν i u 1 +
            suffixDP Q r ν i.succ (bandedTransition ν u 1)) := by
  rw [congrFun (suffixDP_def Q r ν) i.castSucc, Fin.reverseInduction_castSucc]; rfl

/-- Total branch cost of completing layers `i, ..., n - 1` from `u : BandedState ν` along `tail`. -/
noncomputable def suffixCompletionCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    (i : Fin (n + 1)) → BandedState ν → ({k : Fin n // (i : ℕ) ≤ (k : ℕ)} → ZMod 2) → ℝ :=
  Fin.reverseInduction
    (motive := fun i ↦ BandedState ν → ({k : Fin n // (i : ℕ) ≤ (k : ℕ)} → ZMod 2) → ℝ)
    (fun _ _ ↦ 0) fun i ih u tail ↦
      let b := tail ⟨i, le_rfl⟩
      bandedBranchCost Q r ν i u b +
        ih (bandedTransition ν u b) fun ⟨k, hk⟩ ↦ tail ⟨k, Nat.le_of_succ_le hk⟩
theorem suffixCompletionCost_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : suffixCompletionCost Q r ν =
      Fin.reverseInduction
        (motive := fun i ↦ BandedState ν → ({k : Fin n // (i : ℕ) ≤ (k : ℕ)} → ZMod 2) → ℝ)
        (fun _ _ ↦ 0) fun i ih u tail ↦
          let b := tail ⟨i, le_rfl⟩
          bandedBranchCost Q r ν i u b +
            ih (bandedTransition ν u b) fun ⟨k, hk⟩ ↦ tail ⟨k, Nat.le_of_succ_le hk⟩ := by rfl
@[simp] theorem suffixCompletionCost_last {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (u : BandedState ν)
    (tail : {k : Fin n // (Fin.last n : ℕ) ≤ (k : ℕ)} → ZMod 2) :
    suffixCompletionCost Q r ν (Fin.last n) u tail = 0 := by
  rw [congrFun (suffixCompletionCost_def Q r ν) (Fin.last n), Fin.reverseInduction_last]
@[simp] theorem suffixCompletionCost_castSucc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (u : BandedState ν)
    (tail : {k : Fin n // (i.castSucc : ℕ) ≤ (k : ℕ)} → ZMod 2) :
    suffixCompletionCost Q r ν i.castSucc u tail =
      bandedBranchCost Q r ν i u (tail ⟨i, le_rfl⟩) +
        suffixCompletionCost Q r ν i.succ (bandedTransition ν u (tail ⟨i, le_rfl⟩))
          (fun ⟨k, hk⟩ ↦ tail ⟨k, Nat.le_of_succ_le hk⟩) := by
  rw [congrFun (suffixCompletionCost_def Q r ν) i.castSucc, Fin.reverseInduction_castSucc]; rfl

private theorem zmod_two_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have := ZMod.val_lt b
  rcases (by omega : b.val = 0 ∨ b.val = 1) with h | h
  · exact Or.inl (ZMod.val_injective 2 h)
  · exact Or.inr (ZMod.val_injective 2 h)

/-- Lower-bound optimality of `suffixDP` over all suffix branch completions `tail`. -/
theorem suffixDP_le_suffixCompletionCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin (n + 1)) (u : BandedState ν)
    (tail : {k : Fin n // (i : ℕ) ≤ (k : ℕ)} → ZMod 2) :
    suffixDP Q r ν i u ≤ suffixCompletionCost Q r ν i u tail := by
  induction i using Fin.reverseInduction generalizing u with
  | last => simp
  | cast i ih =>
    rw [suffixDP_castSucc, suffixCompletionCost_castSucc]; set b := tail ⟨i, le_rfl⟩
    have hstep := ih (bandedTransition ν u b) fun ⟨k, hk⟩ ↦ tail ⟨k, Nat.le_of_succ_le hk⟩
    rcases zmod_two_eq_zero_or_one b with hb | hb <;> rw [hb] at hstep ⊢
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)

/-- Attainment of `suffixDP` by an explicit suffix branch completion `tail`. -/
theorem exists_suffixCompletionCost_eq_suffixDP {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin (n + 1)) (u : BandedState ν) :
    ∃ tail : {k : Fin n // (i : ℕ) ≤ (k : ℕ)} → ZMod 2,
      suffixCompletionCost Q r ν i u tail = suffixDP Q r ν i u := by
  induction i using Fin.reverseInduction generalizing u with
  | last =>
    refine ⟨fun k ↦ Fin.elim0 ⟨k.1, ?_⟩, by simp⟩
    have := k.1.isLt; have : n ≤ (k.1 : ℕ) := by simpa using k.2
    omega
  | cast i ih =>
    have hcons (b : ZMod 2) (t : {k : Fin n // (i.succ : ℕ) ≤ (k : ℕ)} → ZMod 2) :
        ∃ tail : {k : Fin n // (i.castSucc : ℕ) ≤ (k : ℕ)} → ZMod 2,
          suffixCompletionCost Q r ν i.castSucc u tail =
            bandedBranchCost Q r ν i u b +
              suffixCompletionCost Q r ν i.succ (bandedTransition ν u b) t :=
      let tail : {k : Fin n // (i.castSucc : ℕ) ≤ (k : ℕ)} → ZMod 2 := fun ⟨k, _⟩ ↦
        if hk : (i.succ : ℕ) ≤ (k : ℕ) then t ⟨k, hk⟩ else b
      ⟨tail, by
        rw [suffixCompletionCost_castSucc, show tail ⟨i, le_rfl⟩ = b by simp [tail],
          show (fun ⟨k, hk⟩ ↦ tail ⟨k, Nat.le_of_succ_le hk⟩) = t by
            funext ⟨k, hk⟩; dsimp only [tail]; split_ifs; rfl]⟩
    rw [suffixDP_castSucc]
    rcases le_total
      (bandedBranchCost Q r ν i u 0 + suffixDP Q r ν i.succ (bandedTransition ν u 0))
      (bandedBranchCost Q r ν i u 1 + suffixDP Q r ν i.succ (bandedTransition ν u 1)) with h | h
    · obtain ⟨t₀, ht₀⟩ := ih (bandedTransition ν u 0)
      obtain ⟨tail, htail⟩ := hcons 0 t₀; exact ⟨tail, by rw [min_eq_left h, htail, ht₀]⟩
    · obtain ⟨t₁, ht₁⟩ := ih (bandedTransition ν u 1)
      obtain ⟨tail, htail⟩ := hcons 1 t₁; exact ⟨tail, by rw [min_eq_right h, htail, ht₁]⟩

/-- Exact cost-to-go optimality of `suffixDP` for arbitrary real branch costs. -/
theorem suffixDP_eq_min_completion {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin (n + 1)) (u : BandedState ν) :
    (∀ tail : {k : Fin n // (i : ℕ) ≤ (k : ℕ)} → ZMod 2,
      suffixDP Q r ν i u ≤ suffixCompletionCost Q r ν i u tail) ∧
    (∃ tail : {k : Fin n // (i : ℕ) ≤ (k : ℕ)} → ZMod 2,
      suffixCompletionCost Q r ν i u tail = suffixDP Q r ν i u) :=
  ⟨suffixDP_le_suffixCompletionCost Q r ν i u, exists_suffixCompletionCost_eq_suffixDP Q r ν i u⟩

/-- Evaluating `suffixCompletionCost` from `bandedLayerState ν z i` along `z` sums branch costs
over `k : Fin n` with `(i : ℕ) ≤ (k : ℕ)`. -/
theorem suffixCompletionCost_bandedLayerState {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (z : Fin n → ZMod 2) (i : Fin (n + 1)) :
    suffixCompletionCost Q r ν i (bandedLayerState ν z i) (fun k ↦ z k.1) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ)),
        bandedBranchCost Q r ν k (bandedLayerState ν z k.castSucc) (z k) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [suffixCompletionCost_last]; symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hk
    exact absurd hk (not_le_of_gt k.isLt)
  | cast i ih =>
    rw [suffixCompletionCost_castSucc]; dsimp only; rw [← bandedLayerState_succ ν z i, ih]
    have hsplit : Finset.univ.filter (fun k : Fin n ↦ (i.castSucc : ℕ) ≤ (k : ℕ)) =
        insert i (Finset.univ.filter (fun k : Fin n ↦ (i.succ : ℕ) ≤ (k : ℕ))) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp [Fin.val_succ])]

end SuffixDynamicProgramming

section PartialPathPrefixesAndAStar

/-- Partial path prefix `p_i = (z_0, ..., z_{i-1})` of length at most `n` in the banded trellis. -/
@[ext] structure TrellisPrefix (n ν : ℕ) where
  /-- Sequence of branch labels along the visited prefix layers. -/
  bits : List (ZMod 2)
  /-- Prefix length bound `bits.length ≤ n`. -/
  length_le : bits.length ≤ n

/-- Prefix length `p.len : Fin (n + 1)` as a layer boundary index in `{0, ..., n}`. -/
def TrellisPrefix.len {n ν : ℕ} (p : TrellisPrefix n ν) : Fin (n + 1) :=
  ⟨p.bits.length, Nat.lt_succ_of_le p.length_le⟩
theorem TrellisPrefix.len_def {n ν : ℕ} (p : TrellisPrefix n ν) :
    p.len = ⟨p.bits.length, Nat.lt_succ_of_le p.length_le⟩ := by rfl
@[simp] theorem TrellisPrefix.val_len {n ν : ℕ} (p : TrellisPrefix n ν) :
    (p.len : ℕ) = p.bits.length := by rfl

/-- Canonical equivalence between `TrellisPrefix n ν` and `Σ i : Fin (n + 1), (Fin i → ZMod 2)`. -/
def trellisPrefixSigmaEquiv (n ν : ℕ) :
    TrellisPrefix n ν ≃ Σ i : Fin (n + 1), (Fin (i : ℕ) → ZMod 2) :=
  ({ toFun := fun p ↦ ⟨⟨p.bits.length, Nat.lt_succ_of_le p.length_le⟩, ⟨p.bits, rfl⟩⟩
     invFun := fun s ↦ ⟨s.2.1, by rw [s.2.2]; exact Fin.is_le s.1⟩
     left_inv := fun _ ↦ by ext1; rfl
     right_inv := by rintro ⟨⟨m, hm⟩, ⟨l, hl⟩⟩; dsimp only at hl; subst hl; rfl } :
    TrellisPrefix n ν ≃ Σ i : Fin (n + 1), {l : List (ZMod 2) // l.length = (i : ℕ)}).trans
  (Equiv.sigmaCongrRight fun _ ↦
    { toFun := fun v j ↦ v.1[j.val]'(v.2.symm ▸ j.isLt)
      invFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
      left_inv := by rintro ⟨l, hl⟩; ext1; exact List.ext_getElem (by simp [hl]) fun _ _ _ ↦ by simp
      right_inv := fun f ↦ by funext j; exact List.getElem_ofFn _ })

instance instDecidableEqTrellisPrefix (n ν : ℕ) : DecidableEq (TrellisPrefix n ν) :=
  fun p₁ p₂ ↦ decidable_of_iff (p₁.bits = p₂.bits) TrellisPrefix.ext_iff.symm
instance instFintypeTrellisPrefix (n ν : ℕ) : Fintype (TrellisPrefix n ν) :=
  Fintype.ofEquiv _ (trellisPrefixSigmaEquiv n ν).symm

private theorem sum_two_pow_fin (n : ℕ) :
    (∑ i : Fin (n + 1), 2 ^ (i : ℕ)) = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
    omega

/-- Total number of partial path prefixes of length at most `n` equals `2 ^ (n + 1) - 1`. -/
@[simp] theorem card_trellisPrefix (n ν : ℕ) :
    Fintype.card (TrellisPrefix n ν) = 2 ^ (n + 1) - 1 := by
  rw [Fintype.card_congr (trellisPrefixSigmaEquiv n ν), Fintype.card_sigma]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact sum_two_pow_fin n

/-- Empty trellis prefix `p_0` of length `0`. -/
def emptyPrefix {n ν : ℕ} : TrellisPrefix n ν := ⟨[], Nat.zero_le n⟩
theorem emptyPrefix_def {n ν : ℕ} :
    (emptyPrefix : TrellisPrefix n ν) = ⟨[], Nat.zero_le n⟩ := by rfl
@[simp] theorem emptyPrefix_bits {n ν : ℕ} : (emptyPrefix : TrellisPrefix n ν).bits = [] := by rfl
@[simp] theorem emptyPrefix_len {n ν : ℕ} : (emptyPrefix : TrellisPrefix n ν).len = 0 :=
  Fin.ext (by simp [TrellisPrefix.len_def])

/-- Unique length-`0` prefix characterization: `(p.len : ℕ) = 0 ↔ p = emptyPrefix`. -/
theorem len_eq_zero_iff_eq_emptyPrefix {n ν : ℕ} (p : TrellisPrefix n ν) :
    (p.len : ℕ) = 0 ↔ p = emptyPrefix := by
  rw [TrellisPrefix.ext_iff, emptyPrefix_bits, TrellisPrefix.val_len, List.length_eq_zero_iff]

/-- Complete length-`n` trellis prefix `p_n` corresponding to `z : Fin n → ZMod 2`. -/
def completePrefix {n ν : ℕ} (z : Fin n → ZMod 2) : TrellisPrefix n ν :=
  ⟨List.ofFn z, le_of_eq List.length_ofFn⟩
theorem completePrefix_def {n ν : ℕ} (z : Fin n → ZMod 2) :
    completePrefix (ν := ν) z = ⟨List.ofFn z, le_of_eq List.length_ofFn⟩ := by rfl
@[simp] theorem completePrefix_bits {n ν : ℕ} (z : Fin n → ZMod 2) :
    (completePrefix (ν := ν) z).bits = List.ofFn z := by rfl
@[simp] theorem completePrefix_len {n ν : ℕ} (z : Fin n → ZMod 2) :
    (completePrefix (ν := ν) z).len = Fin.last n := by
  exact Fin.ext (by simp [TrellisPrefix.len_def])
theorem completePrefix_injective {n ν : ℕ} :
    Function.Injective (completePrefix (n := n) (ν := ν)) := by
  intro _ _ h; exact List.ofFn_injective (congrArg TrellisPrefix.bits h)

/-- Extracts the full binary noise-effect word `Fin n → ZMod 2` from a complete prefix. -/
def prefixToWord {n ν : ℕ} (p : TrellisPrefix n ν) (hp : (p.len : ℕ) = n) : Fin n → ZMod 2 :=
  fun i ↦ p.bits[i.val]'(by rw [← TrellisPrefix.val_len, hp]; exact i.isLt)
theorem prefixToWord_def {n ν : ℕ} (p : TrellisPrefix n ν) (hp : (p.len : ℕ) = n) :
    prefixToWord p hp =
      fun i ↦ p.bits[i.val]'(by rw [← TrellisPrefix.val_len, hp]; exact i.isLt) := by rfl
@[simp] theorem prefixToWord_apply {n ν : ℕ} (p : TrellisPrefix n ν) (hp : (p.len : ℕ) = n)
    (i : Fin n) : prefixToWord p hp i =
      p.bits[i.val]'(by rw [← TrellisPrefix.val_len, hp]; exact i.isLt) := by rfl
@[simp] theorem prefixToWord_completePrefix {n ν : ℕ} (z : Fin n → ZMod 2)
    (hp : ((completePrefix (ν := ν) z).len : ℕ) = n) :
    prefixToWord (completePrefix (ν := ν) z) hp = z := by
  ext i; simp [prefixToWord_apply, completePrefix_bits]
@[simp] theorem completePrefix_prefixToWord {n ν : ℕ} (p : TrellisPrefix n ν)
    (hp : (p.len : ℕ) = n) : completePrefix (ν := ν) (prefixToWord p hp) = p := by
  ext1; rw [completePrefix_bits]
  exact List.ext_getElem (by rw [List.length_ofFn, ← TrellisPrefix.val_len, hp]) fun _ _ _ ↦ by
    simp [prefixToWord_apply]

/-- One-step child extension `p_{i+1} = (z_0, ..., z_{i-1}, b)` of a nonterminal prefix `p`. -/
def extendPrefix {n ν : ℕ} (p : TrellisPrefix n ν) (hp : (p.len : ℕ) < n)
    (b : ZMod 2) : TrellisPrefix n ν :=
  ⟨p.bits ++ [b], by
    rw [List.length_append, List.length_singleton, ← TrellisPrefix.val_len]
    exact Nat.succ_le_of_lt hp⟩
theorem extendPrefix_def {n ν : ℕ} (p : TrellisPrefix n ν) (hp : (p.len : ℕ) < n) (b : ZMod 2) :
    extendPrefix p hp b = ⟨p.bits ++ [b], by
      rw [List.length_append, List.length_singleton, ← TrellisPrefix.val_len]
      exact Nat.succ_le_of_lt hp⟩ := by rfl
@[simp] theorem extendPrefix_bits {n ν : ℕ} (p : TrellisPrefix n ν) (hp : (p.len : ℕ) < n)
    (b : ZMod 2) : (extendPrefix p hp b).bits = p.bits ++ [b] := by rfl
@[simp] theorem extendPrefix_len {n ν : ℕ} (p : TrellisPrefix n ν) (hp : (p.len : ℕ) < n)
    (b : ZMod 2) : (extendPrefix p hp b).len = (⟨(p.len : ℕ), hp⟩ : Fin n).succ := by
  exact Fin.ext (by simp [TrellisPrefix.len_def, extendPrefix_bits])

/-- Unique parent prefix `(z_0, ..., z_{i-2})` of any nonempty prefix `p` (`0 < p.len`). -/
def parentPrefix {n ν : ℕ} (p : TrellisPrefix n ν) (hp : 0 < (p.len : ℕ)) : TrellisPrefix n ν :=
  ⟨p.bits.take ((p.len : ℕ) - 1), by
    have hlt : (p.len : ℕ) - 1 < n := by
      have := p.length_le; rw [TrellisPrefix.val_len] at hp; omega
    exact le_trans (List.length_take_le _ _) hlt.le⟩
theorem parentPrefix_def {n ν : ℕ} (p : TrellisPrefix n ν) (hp : 0 < (p.len : ℕ)) :
    parentPrefix p hp = ⟨p.bits.dropLast, by
      have := p.length_le; rw [List.length_dropLast]; omega⟩ := by
  ext1; simp [parentPrefix, List.dropLast_eq_take]
@[simp] theorem parentPrefix_bits {n ν : ℕ} (p : TrellisPrefix n ν) (hp : 0 < (p.len : ℕ)) :
    (parentPrefix p hp).bits = p.bits.dropLast := by
  simp [parentPrefix, List.dropLast_eq_take]
theorem parentPrefix_len_lt {n ν : ℕ} (p : TrellisPrefix n ν) (hp : 0 < (p.len : ℕ)) :
    ((parentPrefix p hp).len : ℕ) < n := by
  have := p.length_le; simp only [TrellisPrefix.val_len, parentPrefix_bits, List.length_dropLast]
  rw [TrellisPrefix.val_len] at hp; omega
/-- Final branch bit `z_{i-1}` of a nonempty prefix `p` (`0 < p.len`). -/
def lastBit {n ν : ℕ} (p : TrellisPrefix n ν) (hp : 0 < (p.len : ℕ)) : ZMod 2 :=
  p.bits.getLast (List.ne_nil_of_length_pos (by rwa [← TrellisPrefix.val_len]))
theorem lastBit_def {n ν : ℕ} (p : TrellisPrefix n ν) (hp : 0 < (p.len : ℕ)) :
    lastBit p hp =
      p.bits.getLast (List.ne_nil_of_length_pos (by rwa [← TrellisPrefix.val_len])) := by rfl
@[simp] theorem parentPrefix_extendPrefix {n ν : ℕ} (p : TrellisPrefix n ν) (hp : (p.len : ℕ) < n)
    (b : ZMod 2) (hpos : 0 < ((extendPrefix p hp b).len : ℕ)) :
    parentPrefix (extendPrefix p hp b) hpos = p := by ext1; simp [extendPrefix_bits]
@[simp] theorem lastBit_extendPrefix {n ν : ℕ} (p : TrellisPrefix n ν) (hp : (p.len : ℕ) < n)
    (b : ZMod 2) (hpos : 0 < ((extendPrefix p hp b).len : ℕ)) :
    lastBit (extendPrefix p hp b) hpos = b := by rw [lastBit_def]; simp [extendPrefix_bits]
@[simp] theorem extendPrefix_parentPrefix_lastBit {n ν : ℕ} (p : TrellisPrefix n ν)
    (hp : 0 < (p.len : ℕ)) :
    extendPrefix (parentPrefix p hp) (parentPrefix_len_lt p hp) (lastBit p hp) = p := by
  ext1; rw [extendPrefix_bits, parentPrefix_bits, lastBit_def]
  exact List.dropLast_append_getLast (List.ne_nil_of_length_pos (by rwa [← TrellisPrefix.val_len]))
/-- Terminal trellis state `u_i` reached at the end of partial path prefix `p`. -/
def prefixEndState {n ν : ℕ} (p : TrellisPrefix n ν) : BandedState ν :=
  p.bits.foldl (bandedTransition ν) (bandedInitState ν)
theorem prefixEndState_def {n ν : ℕ} (p : TrellisPrefix n ν) :
    prefixEndState p = p.bits.foldl (bandedTransition ν) (bandedInitState ν) := by rfl
/-- Accumulated partial path cost `g(p_i) = ∑_{ℓ < i} γ_ℓ(u_ℓ, z_ℓ)` along prefix `p`. -/
noncomputable def partialPathCost {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (p : TrellisPrefix n ν) : ℝ :=
  ∑ j : Fin p.bits.length,
    bandedBranchCost Q r ν ⟨j.val, lt_of_lt_of_le j.isLt p.length_le⟩
      ((p.bits.take j.val).foldl (bandedTransition ν) (bandedInitState ν)) p.bits[j.val]
theorem partialPathCost_def {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (p : TrellisPrefix n ν) : partialPathCost Q r p =
      ∑ j : Fin p.bits.length,
        bandedBranchCost Q r ν ⟨j.val, lt_of_lt_of_le j.isLt p.length_le⟩
          ((p.bits.take j.val).foldl (bandedTransition ν) (bandedInitState ν))
          p.bits[j.val] := by rfl
/-- Exact A* priority key `f(p_i) = g(p_i) + J_i(u_i)`. -/
noncomputable def astarKey {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (p : TrellisPrefix n ν) : ℝ :=
  partialPathCost Q r p + suffixDP Q r ν p.len (prefixEndState p)
theorem astarKey_def {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n))
    (p : TrellisPrefix n ν) :
    astarKey Q r p = partialPathCost Q r p + suffixDP Q r ν p.len (prefixEndState p) := by rfl
@[simp] theorem prefixEndState_emptyPrefix {n ν : ℕ} :
    prefixEndState (emptyPrefix : TrellisPrefix n ν) = bandedInitState ν := by
  simp [prefixEndState_def]
@[simp] theorem partialPathCost_emptyPrefix {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    partialPathCost Q r (emptyPrefix : TrellisPrefix n ν) = 0 := by simp [partialPathCost_def]
@[simp] theorem astarKey_emptyPrefix {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    astarKey Q r (emptyPrefix : TrellisPrefix n ν) =
      suffixDP Q r ν 0 (bandedInitState ν) := by simp [astarKey_def]

/-- Child state-transition update `u_{i+1} = T(u_i, b)` for `extendPrefix p hp b`. -/
@[simp] theorem prefixEndState_extendPrefix {n ν : ℕ} (p : TrellisPrefix n ν)
    (hp : (p.len : ℕ) < n) (b : ZMod 2) :
    prefixEndState (extendPrefix p hp b) = bandedTransition ν (prefixEndState p) b := by
  simp [prefixEndState_def, extendPrefix_bits]

/-- Child accumulated-cost update `g(p_{i+1}) = g(p_i) + γ_i(u_i, b)` for `extendPrefix p hp b`. -/
@[simp] theorem partialPathCost_extendPrefix {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (p : TrellisPrefix n ν) (hp : (p.len : ℕ) < n) (b : ZMod 2) :
    partialPathCost Q r (extendPrefix p hp b) = partialPathCost Q r p +
      bandedBranchCost Q r ν ⟨(p.len : ℕ), hp⟩ (prefixEndState p) b := by
  rw [partialPathCost_def, partialPathCost_def]
  have hlen : (extendPrefix p hp b).bits.length = p.bits.length + 1 := by simp
  let e : Fin (p.bits.length + 1) ≃ Fin (extendPrefix p hp b).bits.length := finCongr hlen.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_val : (e j.castSucc).val = j.val := rfl
    simp only [hj_val, extendPrefix_bits, List.take_append_of_le_length j.isLt.le,
      List.getElem_append_left j.isLt]
  · have hlast_val : (e (Fin.last p.bits.length)).val = p.bits.length := rfl
    simp only [hlast_val, extendPrefix_bits, List.take_left, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_singleton, ← prefixEndState_def, TrellisPrefix.val_len]

/-- Exact extension-minimum identity `min_{b ∈ {0, 1}} f(extendPrefix p hp b) = f(p)`. -/
theorem min_astarKey_extendPrefix {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (p : TrellisPrefix n ν) (hp : (p.len : ℕ) < n) :
    min (astarKey Q r (extendPrefix p hp 0)) (astarKey Q r (extendPrefix p hp 1)) =
      astarKey Q r p := by
  rw [astarKey_def, astarKey_def, astarKey_def, partialPathCost_extendPrefix,
    partialPathCost_extendPrefix, prefixEndState_extendPrefix, prefixEndState_extendPrefix,
    extendPrefix_len, extendPrefix_len]
  set i : Fin n := ⟨(p.len : ℕ), hp⟩
  rw [show p.len = i.castSucc from Fin.ext rfl, suffixDP_castSucc]; simp only [add_assoc, add_min]

/-- Key monotonicity along prefix extensions, unconditionally even for negative branch costs. -/
theorem astarKey_le_extendPrefix {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (p : TrellisPrefix n ν) (hp : (p.len : ℕ) < n) (b : ZMod 2) :
    astarKey Q r p ≤ astarKey Q r (extendPrefix p hp b) := by
  rw [← min_astarKey_extendPrefix Q r p hp]
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Predicate stating that a complete word `z : Fin n → ZMod 2` extends partial prefix `p`. -/
def ExtendsPrefix {n ν : ℕ} (p : TrellisPrefix n ν) (z : Fin n → ZMod 2) : Prop :=
  ∀ (j : ℕ) (hj : j < p.bits.length), z ⟨j, lt_of_lt_of_le hj p.length_le⟩ = p.bits[j]
theorem extendsPrefix_def {n ν : ℕ} (p : TrellisPrefix n ν) (z : Fin n → ZMod 2) :
    ExtendsPrefix p z ↔ ∀ (j : ℕ) (hj : j < p.bits.length),
      z ⟨j, lt_of_lt_of_le hj p.length_le⟩ = p.bits[j] := by rfl
@[simp] theorem extendsPrefix_emptyPrefix {n ν : ℕ} (z : Fin n → ZMod 2) :
    ExtendsPrefix (emptyPrefix : TrellisPrefix n ν) z := by intro _ hj; simp at hj
@[simp] theorem extendsPrefix_completePrefix_iff {n ν : ℕ} (z w : Fin n → ZMod 2) :
    ExtendsPrefix (completePrefix (ν := ν) z) w ↔ w = z := by
  rw [extendsPrefix_def]; refine ⟨fun h ↦ funext fun i ↦ ?_, fun h j hj ↦ ?_⟩
  · simpa [completePrefix_bits] using h i.val (by simp)
  · subst h; simp [completePrefix_bits]

/-- Prefix induction principle constructing any `p : TrellisPrefix n ν` from `emptyPrefix`. -/
theorem TrellisPrefix.inductionOn {n ν : ℕ} {motive : TrellisPrefix n ν → Prop}
    (h_empty : motive emptyPrefix)
    (h_extend : ∀ (p : TrellisPrefix n ν) (hp : (p.len : ℕ) < n) (b : ZMod 2),
      motive p → motive (extendPrefix p hp b))
    (p : TrellisPrefix n ν) : motive p := by
  have aux : ∀ (m : ℕ) (q : TrellisPrefix n ν), q.bits.length = m → motive q := fun m ↦ by
    induction m with
    | zero =>
      intro q h0; rw [← TrellisPrefix.val_len] at h0; rwa [(len_eq_zero_iff_eq_emptyPrefix q).mp h0]
    | succ k ih =>
      intro q hk; have hpos : 0 < (q.len : ℕ) := by rw [TrellisPrefix.val_len, hk]; omega
      rw [(extendPrefix_parentPrefix_lastBit q hpos).symm]
      exact h_extend _ _ _ (ih _ (by simp [hk]))
  exact aux p.bits.length p rfl

private theorem extendsPrefix_of_extendPrefix {n ν : ℕ} {p : TrellisPrefix n ν}
    {hp : (p.len : ℕ) < n} {b : ZMod 2} {z : Fin n → ZMod 2}
    (hz : ExtendsPrefix (extendPrefix p hp b) z) :
    ExtendsPrefix p z ∧ z ⟨(p.len : ℕ), hp⟩ = b := by
  rw [extendsPrefix_def] at hz; refine ⟨(extendsPrefix_def p z).mpr fun j hj ↦ ?_, ?_⟩
  · simpa [extendPrefix_bits, List.getElem_append_left hj] using hz j (by simp; omega)
  · simpa [extendPrefix_bits, TrellisPrefix.val_len] using hz p.bits.length (by simp)

/-- For any word `z` extending `p`, `prefixEndState p` equals `bandedLayerState ν z p.len`. -/
theorem prefixEndState_eq_bandedLayerState {n ν : ℕ} (p : TrellisPrefix n ν)
    {z : Fin n → ZMod 2} (hz : ExtendsPrefix p z) :
    prefixEndState p = bandedLayerState ν z p.len := by
  induction p using TrellisPrefix.inductionOn with
  | h_empty => rw [prefixEndState_emptyPrefix, emptyPrefix_len, bandedLayerState_zero]
  | h_extend p hp b ih =>
    obtain ⟨hzp, hzb⟩ := extendsPrefix_of_extendPrefix hz
    rw [prefixEndState_extendPrefix, ih hzp, extendPrefix_len]
    set i : Fin n := ⟨(p.len : ℕ), hp⟩
    rw [← (show i.castSucc = p.len from Fin.ext rfl), ← hzb, bandedLayerState_succ]

/-- For any word `z` extending `p`, `partialPathCost Q r p` sums branch costs over `k < p.len`. -/
theorem partialPathCost_eq_sum_lt {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (p : TrellisPrefix n ν)
    {z : Fin n → ZMod 2} (hz : ExtendsPrefix p z) :
    partialPathCost Q r p =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (p.len : ℕ)),
        bandedBranchCost Q r ν k (bandedLayerState ν z k.castSucc) (z k) := by
  induction p using TrellisPrefix.inductionOn with
  | h_empty =>
    rw [partialPathCost_emptyPrefix, emptyPrefix_len]; symm
    exact Finset.sum_eq_zero fun k hk ↦ by simp at hk
  | h_extend p hp b ih =>
    obtain ⟨hzp, hzb⟩ := extendsPrefix_of_extendPrefix hz
    rw [partialPathCost_extendPrefix, ih hzp, prefixEndState_eq_bandedLayerState p hzp,
      extendPrefix_len]
    set i : Fin n := ⟨(p.len : ℕ), hp⟩
    rw [← (show i.castSucc = p.len from Fin.ext rfl), ← hzb]
    have hsplit : Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (i.succ : ℕ)) =
        insert i (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (i.castSucc : ℕ))) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp [Fin.val_castSucc]), add_comm]

@[simp] theorem astarKey_completePrefix {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    astarKey Q r (completePrefix (ν := ν) z) =
      partialPathCost Q r (completePrefix (ν := ν) z) := by simp [astarKey_def]

/-- `partialPathCost` on `completePrefix z` equals `bandedTrellisPathCost` along `z`. -/
theorem partialPathCost_completePrefix_eq_trellisCost {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    partialPathCost Q r (completePrefix (ν := ν) z) =
      bandedTrellisPathCost Q r (BandedTrellisPath.ofLabels (ν := ν) z) := by
  rw [partialPathCost_eq_sum_lt Q r _ ((extendsPrefix_completePrefix_iff z z).mpr rfl),
    bandedTrellisPathCost_def]
  simp only [completePrefix_len, Fin.val_last, BandedTrellisPath.ofLabels_states,
    BandedTrellisPath.ofLabels_labels]
  rw [Finset.filter_true_of_mem fun k _ ↦ k.isLt]

/-- Under `Matrix.HasBandwidth Q ν`, `partialPathCost (completePrefix z) = quadMetric Q r z`. -/
theorem partialPathCost_completePrefix_eq_quadMetric {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    partialPathCost Q r (completePrefix (ν := ν) z) = quadMetric Q r z := by
  rw [partialPathCost_completePrefix_eq_trellisCost, bandedTrellisPathCost_eq_quadMetric hBW,
    BandedTrellisPath.ofLabels_labels]

/-- Under `Matrix.HasBandwidth Q ν`, `astarKey Q r (completePrefix z) = quadMetric Q r z`. -/
theorem astarKey_completePrefix_eq_quadMetric {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    astarKey Q r (completePrefix (ν := ν) z) = quadMetric Q r z := by
  rw [astarKey_completePrefix, partialPathCost_completePrefix_eq_quadMetric hBW]

private def splicePrefixTail {n ν : ℕ} (p : TrellisPrefix n ν)
    (tail : {k : Fin n // (p.len : ℕ) ≤ (k : ℕ)} → ZMod 2) (k : Fin n) : ZMod 2 :=
  if hk : (k : ℕ) < p.bits.length then p.bits[k.val]
  else tail ⟨k, by rw [TrellisPrefix.val_len]; exact le_of_not_gt hk⟩

private theorem partialPathCost_completePrefix_eq_add_suffixCompletionCost {n ν : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (p : TrellisPrefix n ν)
    {z : Fin n → ZMod 2} (hz : ExtendsPrefix p z) :
    partialPathCost Q r (completePrefix (ν := ν) z) =
      partialPathCost Q r p +
        suffixCompletionCost Q r ν p.len (prefixEndState p) (fun k ↦ z k.1) := by
  rw [partialPathCost_eq_sum_lt Q r p hz, prefixEndState_eq_bandedLayerState p hz,
    suffixCompletionCost_bandedLayerState, partialPathCost_completePrefix_eq_trellisCost,
    bandedTrellisPathCost_def]
  simp only [BandedTrellisPath.ofLabels_states, BandedTrellisPath.ofLabels_labels]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin n ↦ (k : ℕ) < (p.len : ℕ))
    (fun k ↦ bandedBranchCost Q r ν k (bandedLayerState ν z k.castSucc) (z k))
  rw [show Finset.univ.filter (fun k : Fin n ↦ ¬ (k : ℕ) < (p.len : ℕ)) =
    Finset.univ.filter (fun k : Fin n ↦ (p.len : ℕ) ≤ (k : ℕ)) by ext k; simp] at hpart
  exact hpart.symm

/-- Exact A* key optimality over complete extensions (unconditionally for all real branch costs). -/
theorem astarKey_eq_min_completePrefix_extending {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (p : TrellisPrefix n ν) :
    (∀ z : Fin n → ZMod 2, ExtendsPrefix p z →
      astarKey Q r p ≤ partialPathCost Q r (completePrefix (ν := ν) z)) ∧
    (∃ z : Fin n → ZMod 2, ExtendsPrefix p z ∧
      partialPathCost Q r (completePrefix (ν := ν) z) = astarKey Q r p) := by
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [astarKey_def, partialPathCost_completePrefix_eq_add_suffixCompletionCost Q r p hz]
    linarith [suffixDP_le_suffixCompletionCost Q r ν p.len (prefixEndState p) (fun k ↦ z k.1)]
  · obtain ⟨tail, htail⟩ := exists_suffixCompletionCost_eq_suffixDP Q r ν p.len (prefixEndState p)
    let z := splicePrefixTail p tail
    have hz : ExtendsPrefix p z :=
      (extendsPrefix_def p z).mpr fun j hj ↦ by simp [z, splicePrefixTail, hj]
    have htail_eq : (fun k : {k : Fin n // (p.len : ℕ) ≤ (k : ℕ)} ↦ z k.1) = tail := by
      funext ⟨k, hk⟩
      simp [z, splicePrefixTail, show ¬ (k : ℕ) < p.bits.length by
        rw [← TrellisPrefix.val_len]; exact not_lt_of_ge hk]
    exact ⟨z, hz, by rw [partialPathCost_completePrefix_eq_add_suffixCompletionCost Q r p hz,
      htail_eq, htail, astarKey_def]⟩

/-- Under `Matrix.HasBandwidth Q ν`, `astarKey Q r p` equals the minimum of `quadMetric Q r z` over
all `z : Fin n → ZMod 2` extending `p` and is attained, even when branch costs are negative. -/
theorem astarKey_eq_min_quadMetric_extending {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) (p : TrellisPrefix n ν) :
    (∀ z : Fin n → ZMod 2, ExtendsPrefix p z → astarKey Q r p ≤ quadMetric Q r z) ∧
    (∃ z : Fin n → ZMod 2, ExtendsPrefix p z ∧ quadMetric Q r z = astarKey Q r p) := by
  obtain ⟨hle, z, hz, heq⟩ := astarKey_eq_min_completePrefix_extending Q r p
  refine ⟨fun w hw ↦ ?_, z, hz, ?_⟩
  · rw [← partialPathCost_completePrefix_eq_quadMetric hBW r w]; exact hle w hw
  · rw [← partialPathCost_completePrefix_eq_quadMetric hBW r z, heq]

end PartialPathPrefixesAndAStar

section BestFirstSearch

/-- Priority-queue entry `(p_i, f(p_i), s(p_i))` storing a partial trellis prefix, its A*
priority key, and its unique insertion index for deterministic tie-breaking. -/
@[ext] structure QueueEntry (n ν : ℕ) where
  /-- Partial trellis path prefix stored in the entry. -/
  pref : TrellisPrefix n ν
  /-- Primary A* priority key `f(p_i)`. -/
  key : ℝ
  /-- Tie-breaking insertion index `s(p_i)` assigned in increasing order. -/
  insIdx : ℕ

/-- Strict lexicographic priority comparison on `(key, insIdx)`. -/
def QueueEntry.LexLt {n ν : ℕ} (e₁ e₂ : QueueEntry n ν) : Prop :=
  e₁.key < e₂.key ∨ (e₁.key = e₂.key ∧ e₁.insIdx < e₂.insIdx)
theorem QueueEntry.lexLt_def {n ν : ℕ} (e₁ e₂ : QueueEntry n ν) :
    QueueEntry.LexLt e₁ e₂ ↔ e₁.key < e₂.key ∨ (e₁.key = e₂.key ∧ e₁.insIdx < e₂.insIdx) := by rfl
@[simp] theorem QueueEntry.lexLt_iff {n ν : ℕ} (e₁ e₂ : QueueEntry n ν) :
    QueueEntry.LexLt e₁ e₂ ↔ e₁.key < e₂.key ∨ (e₁.key = e₂.key ∧ e₁.insIdx < e₂.insIdx) := by rfl

/-- Lexicographic order code `(key, insIdx, equivFin pref)` embedding `QueueEntry n ν` injectively
into a canonical linear order. -/
noncomputable def QueueEntry.orderCode {n ν : ℕ} (e : QueueEntry n ν) :
    ℝ ×ₗ (ℕ ×ₗ Fin (Fintype.card (TrellisPrefix n ν))) :=
  toLex (e.key, toLex (e.insIdx, Fintype.equivFin (TrellisPrefix n ν) e.pref))
theorem QueueEntry.orderCode_def {n ν : ℕ} (e : QueueEntry n ν) : e.orderCode =
    toLex (e.key, toLex (e.insIdx, Fintype.equivFin (TrellisPrefix n ν) e.pref)) := by rfl
theorem QueueEntry.orderCode_injective {n ν : ℕ} :
    Function.Injective (QueueEntry.orderCode (n := n) (ν := ν)) := fun _ _ h ↦ by
  have h₁ := Prod.ext_iff.mp (congrArg ofLex h); have h₂ := Prod.ext_iff.mp (congrArg ofLex h₁.2)
  dsimp only [QueueEntry.orderCode, ofLex_toLex] at h₁ h₂
  exact QueueEntry.ext ((Fintype.equivFin (TrellisPrefix n ν)).injective h₂.2) h₁.1 h₂.1

/-- Canonical `LinearOrder` on `QueueEntry n ν` refining lexicographic `(key, insIdx)` order. -/
noncomputable instance instLinearOrderQueueEntry (n ν : ℕ) : LinearOrder (QueueEntry n ν) :=
  LinearOrder.lift' QueueEntry.orderCode QueueEntry.orderCode_injective

/-- Primary key monotonicity of the queue order: `e₁ ≤ e₂ → e₁.key ≤ e₂.key`. -/
theorem QueueEntry.key_le_of_le {n ν : ℕ} {e₁ e₂ : QueueEntry n ν} (h : e₁ ≤ e₂) :
    e₁.key ≤ e₂.key := by
  change e₁.orderCode ≤ e₂.orderCode at h
  simp only [QueueEntry.orderCode_def, Prod.Lex.toLex_le_toLex] at h
  exact h.elim le_of_lt fun ⟨heq, _⟩ ↦ le_of_eq heq

/-- On entries with distinct insertion indices `insIdx`, `<` coincides with `QueueEntry.LexLt`. -/
theorem QueueEntry.lt_iff_lexLt_of_insIdx_ne {n ν : ℕ} {e₁ e₂ : QueueEntry n ν}
    (hne : e₁.insIdx ≠ e₂.insIdx) : e₁ < e₂ ↔ QueueEntry.LexLt e₁ e₂ := by
  change e₁.orderCode < e₂.orderCode ↔ _
  simp only [QueueEntry.orderCode_def, Prod.Lex.toLex_lt_toLex, QueueEntry.lexLt_iff, hne,
    false_and, or_false]

/-- Execution state of the suffix-guided best-first trellis enumerator. -/
@[ext] structure BestFirstState (n ν : ℕ) where
  /-- Active priority queue of unexpanded/unemitted entries. -/
  queue : Finset (QueueEntry n ν)
  /-- Next available insertion index `s(p_i)`. -/
  nextInsIdx : ℕ
  /-- Complete binary noise-effect patterns emitted so far, in emission order. -/
  emitted : List (Fin n → ZMod 2)

/-- Initial best-first search state seeded with `emptyPrefix` at `insIdx = 0` and
`nextInsIdx = 1`. -/
noncomputable def bestFirstInitState {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : BestFirstState n ν :=
  ⟨{⟨(emptyPrefix : TrellisPrefix n ν), astarKey Q r (emptyPrefix : TrellisPrefix n ν), 0⟩}, 1, []⟩
theorem bestFirstInitState_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : bestFirstInitState Q r ν =
      ⟨{⟨(emptyPrefix : TrellisPrefix n ν),
        astarKey Q r (emptyPrefix : TrellisPrefix n ν), 0⟩}, 1, []⟩ := by rfl
@[simp] theorem bestFirstInitState_emitted {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : (bestFirstInitState Q r ν).emitted = [] := by rfl

/-- Deterministic single step of suffix-guided best-first search: extracts the minimum entry
under `(key, insIdx)`, emitting its word if complete or inserting children `b = 0, 1` otherwise. -/
noncomputable def bestFirstStep {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (st : BestFirstState n ν) : BestFirstState n ν :=
  if hq : st.queue.Nonempty then
    let e := st.queue.min' hq
    if hp : (e.pref.len : ℕ) < n then
      let c (b : ZMod 2) (s : ℕ) : QueueEntry n ν :=
        ⟨extendPrefix e.pref hp b, astarKey Q r (extendPrefix e.pref hp b), s⟩
      ⟨insert (c 1 (st.nextInsIdx + 1)) (insert (c 0 st.nextInsIdx) (st.queue.erase e)),
        st.nextInsIdx + 2, st.emitted⟩
    else
      ⟨st.queue.erase e, st.nextInsIdx,
        st.emitted ++ [prefixToWord e.pref (le_antisymm (Fin.is_le e.pref.len) (le_of_not_gt hp))]⟩
  else st
theorem bestFirstStep_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n))
    (ν : ℕ) (st : BestFirstState n ν) : bestFirstStep Q r ν st =
      if hq : st.queue.Nonempty then
        let e := st.queue.min' hq
        if hp : (e.pref.len : ℕ) < n then
          let c (b : ZMod 2) (s : ℕ) : QueueEntry n ν :=
            ⟨extendPrefix e.pref hp b, astarKey Q r (extendPrefix e.pref hp b), s⟩
          ⟨insert (c 1 (st.nextInsIdx + 1)) (insert (c 0 st.nextInsIdx) (st.queue.erase e)),
            st.nextInsIdx + 2, st.emitted⟩
        else
          ⟨st.queue.erase e, st.nextInsIdx, st.emitted ++
            [prefixToWord e.pref (le_antisymm (Fin.is_le e.pref.len) (le_of_not_gt hp))]⟩
      else st := by rfl
@[simp] theorem bestFirstStep_of_empty {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) {st : BestFirstState n ν} (hq : st.queue = ∅) :
    bestFirstStep Q r ν st = st := by simp [bestFirstStep_def, hq]

private structure QueueValid {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (emitted : List (Fin n → ZMod 2))
    (expanded : Finset (TrellisPrefix n ν)) (q : Finset (QueueEntry n ν)) (M : ℕ) : Prop where
  key_eq : ∀ x ∈ q, x.key = astarKey Q r x.pref
  insIdx_lt : ∀ x ∈ q, x.insIdx < M
  insIdx_inj : ∀ x ∈ q, ∀ y ∈ q, x.insIdx = y.insIdx → x = y
  pref_inj : ∀ x ∈ q, ∀ y ∈ q, x.pref = y.pref → x = y
  disj_exp : Disjoint expanded (q.image QueueEntry.pref)
  disj_emit : Disjoint (emitted.toFinset.image (completePrefix (ν := ν))) (q.image QueueEntry.pref)
  emitted_le : ∀ z ∈ emitted, ∀ x ∈ q, partialPathCost Q r (completePrefix (ν := ν) z) ≤ x.key

private theorem queueValid_insert {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n)} {ν : ℕ} {emitted : List (Fin n → ZMod 2)}
    {expanded : Finset (TrellisPrefix n ν)} {q : Finset (QueueEntry n ν)} {M : ℕ}
    (hq : QueueValid Q r ν emitted expanded q M) {p : TrellisPrefix n ν}
    (hp_exp : p ∉ expanded) (hp_emit : p ∉ emitted.toFinset.image (completePrefix (ν := ν)))
    (hp_q : p ∉ q.image QueueEntry.pref)
    (hle : ∀ z ∈ emitted, partialPathCost Q r (completePrefix (ν := ν) z) ≤ astarKey Q r p) :
    let c : QueueEntry n ν := ⟨p, astarKey Q r p, M⟩
    c ∉ q ∧ QueueValid Q r ν emitted expanded (insert c q) (M + 1) := by
  intro c; refine ⟨fun hm ↦ Nat.lt_irrefl M (hq.insIdx_lt c hm),
    ⟨fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ rfl) (hq.key_eq x),
     fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ by subst h; dsimp only [c]; omega)
       fun hx ↦ by have := hq.insIdx_lt x hx; omega,
     fun x hx y hy hxy ↦ by
       rcases Finset.mem_insert.mp hx with rfl | hx <;>
         rcases Finset.mem_insert.mp hy with rfl | hy
       · rfl
       · have := hq.insIdx_lt y hy; dsimp only [c] at hxy; omega
       · have := hq.insIdx_lt x hx; dsimp only [c] at hxy; omega
       · exact hq.insIdx_inj x hx y hy hxy,
     fun x hx y hy hxy ↦ by
       rcases Finset.mem_insert.mp hx with rfl | hx <;>
         rcases Finset.mem_insert.mp hy with rfl | hy
       · rfl
       · exact absurd (Finset.mem_image.mpr ⟨y, hy, hxy.symm⟩) hp_q
       · exact absurd (Finset.mem_image.mpr ⟨x, hx, hxy⟩) hp_q
       · exact hq.pref_inj x hx y hy hxy,
     by rw [Finset.image_insert, Finset.disjoint_insert_right]; exact ⟨hp_exp, hq.disj_exp⟩,
     by rw [Finset.image_insert, Finset.disjoint_insert_right]; exact ⟨hp_emit, hq.disj_emit⟩,
     fun z hz x hx ↦
       (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hle z hz) (hq.emitted_le z hz x)⟩⟩

private structure ValidSearchState {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (expanded : Finset (TrellisPrefix n ν))
    (st : BestFirstState n ν) : Prop where
  qvalid : QueueValid Q r ν st.emitted expanded st.queue st.nextInsIdx
  emitted_nodup : st.emitted.Nodup
  expanded_lt : ∀ p ∈ expanded, (p.len : ℕ) < n
  tree_closed : ∀ q : TrellisPrefix n ν,
    (q ∈ expanded ∨ q ∈ st.emitted.toFinset.image (completePrefix (ν := ν)) ∨
      q ∈ st.queue.image QueueEntry.pref) ↔
    (q = emptyPrefix ∨ ∃ hq : 0 < (q.len : ℕ), parentPrefix q hq ∈ expanded)
  nextInsIdx_eq : st.nextInsIdx = 1 + 2 * expanded.card
  queue_card_eq : expanded.card + st.emitted.length + st.queue.card = 1 + 2 * expanded.card
  emitted_mono : st.emitted.Pairwise fun z₁ z₂ ↦
    partialPathCost Q r (completePrefix (ν := ν) z₁) ≤
      partialPathCost Q r (completePrefix (ν := ν) z₂)

private theorem validSearchState_nextInsIdx_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n)} {ν : ℕ} {expanded : Finset (TrellisPrefix n ν)}
    {st : BestFirstState n ν} (hv : ValidSearchState Q r ν expanded st) :
    st.nextInsIdx ≤ 2 ^ (n + 1) - 1 := by
  let emitP := st.emitted.toFinset.image (completePrefix (ν := ν))
  let queueP := st.queue.image QueueEntry.pref
  have hd1 : Disjoint expanded emitP := Finset.disjoint_left.mpr fun p hp hex ↦ by
    rcases Finset.mem_image.mp hex with ⟨_, _, rfl⟩; have hlt := hv.expanded_lt _ hp; simp at hlt
  have hd2 : Disjoint (expanded ∪ emitP) queueP :=
    Finset.disjoint_union_left.mpr ⟨hv.qvalid.disj_exp, hv.qvalid.disj_emit⟩
  have hc_emit : emitP.card = st.emitted.length := by
    rw [Finset.card_image_of_injective _ completePrefix_injective,
      List.toFinset_card_of_nodup hv.emitted_nodup]
  have hc_queue : queueP.card = st.queue.card :=
    Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h ↦ hv.qvalid.pref_inj e₁ h₁ e₂ h₂ h
  have hle : ((expanded ∪ emitP) ∪ queueP).card ≤ Fintype.card (TrellisPrefix n ν) :=
    Finset.card_le_univ _
  rwa [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hc_emit, hc_queue,
    hv.queue_card_eq, ← hv.nextInsIdx_eq, card_trellisPrefix] at hle

private theorem validSearchState_init {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    ValidSearchState Q r ν ∅ (bestFirstInitState Q r ν) :=
  ⟨⟨by simp [bestFirstInitState_def], by simp [bestFirstInitState_def],
    by simp [bestFirstInitState_def], by simp [bestFirstInitState_def], by simp,
    by simp [bestFirstInitState_def], by simp [bestFirstInitState_def]⟩,
   by simp, by simp, fun _ ↦ by simp [bestFirstInitState_def],
   by simp [bestFirstInitState_def], by simp [bestFirstInitState_def], by simp⟩

private noncomputable def nextExpanded {n ν : ℕ} (expanded : Finset (TrellisPrefix n ν))
    (st : BestFirstState n ν) : Finset (TrellisPrefix n ν) :=
  if hq : st.queue.Nonempty then
    if ((st.queue.min' hq).pref.len : ℕ) < n then insert (st.queue.min' hq).pref expanded
    else expanded
  else expanded

private theorem validSearchState_step {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n)} {ν : ℕ} {expanded : Finset (TrellisPrefix n ν)}
    {st : BestFirstState n ν} (hv : ValidSearchState Q r ν expanded st) :
    ValidSearchState Q r ν (nextExpanded expanded st) (bestFirstStep Q r ν st) := by
  rw [bestFirstStep_def]; unfold nextExpanded
  by_cases hq : st.queue.Nonempty
  · simp only [hq, ↓reduceDIte]; set e := st.queue.min' hq
    have he_mem : e ∈ st.queue := Finset.min'_mem st.queue hq
    have he_key : e.key = astarKey Q r e.pref := hv.qvalid.key_eq e he_mem
    have he_in_q : e.pref ∈ st.queue.image QueueEntry.pref := Finset.mem_image_of_mem _ he_mem
    have he_not_exp : e.pref ∉ expanded := Finset.disjoint_right.mp hv.qvalid.disj_exp he_in_q
    have hq_pos : 1 ≤ st.queue.card := Finset.card_pos.mpr hq
    set qRest := st.queue.erase e
    have himg_rest : qRest.image QueueEntry.pref =
        (st.queue.image QueueEntry.pref).erase e.pref := by
      ext p; simp only [qRest, Finset.mem_image, Finset.mem_erase]
      exact ⟨fun ⟨x, ⟨hne, hx⟩, hxp⟩ ↦
          ⟨fun hpe ↦ hne (hv.qvalid.pref_inj x hx e he_mem (hxp.trans hpe)), x, hx, hxp⟩,
        fun ⟨hpne, x, hx, hxp⟩ ↦ ⟨x, ⟨fun hxe ↦ hpne (hxp ▸ congrArg _ hxe), hx⟩, hxp⟩⟩
    by_cases hp : (e.pref.len : ℕ) < n
    · simp only [hp, ↓reduceDIte, ↓reduceIte]
      set p₀ := extendPrefix e.pref hp 0; set p₁ := extendPrefix e.pref hp 1
      have hp_fresh (b : ZMod 2) : extendPrefix e.pref hp b ∉ insert e.pref expanded ∧
          extendPrefix e.pref hp b ∉ st.emitted.toFinset.image (completePrefix (ν := ν)) ∧
          extendPrefix e.pref hp b ∉ st.queue.image QueueEntry.pref := by
        set pb := extendPrefix e.pref hp b; have hpos : 0 < (pb.len : ℕ) := by simp [pb]
        have hne_emp : pb ≠ emptyPrefix := fun h ↦ by rw [h] at hpos; simp at hpos
        have hne_e : pb ≠ e.pref := fun h ↦ by
          have := congrArg (fun x ↦ (x.len : ℕ)) h; simp [pb] at this
        have hnot_u : ¬ (pb ∈ expanded ∨
            pb ∈ st.emitted.toFinset.image (completePrefix (ν := ν)) ∨
            pb ∈ st.queue.image QueueEntry.pref) := by
          rw [hv.tree_closed pb]
          exact fun h ↦ h.elim hne_emp fun ⟨hq0, hpar⟩ ↦
            he_not_exp ((parentPrefix_extendPrefix e.pref hp b hq0) ▸ hpar)
        exact ⟨fun h ↦ (Finset.mem_insert.mp h).elim hne_e fun h' ↦ hnot_u (Or.inl h'),
          fun h ↦ hnot_u (Or.inr (Or.inl h)), fun h ↦ hnot_u (Or.inr (Or.inr h))⟩
      have hp₀_ne_p₁ : p₀ ≠ p₁ := fun h ↦ by
        have hpos₀ : 0 < (p₀.len : ℕ) := by simp [p₀]
        have hpos₁ : 0 < (p₁.len : ℕ) := by simp [p₁]
        exact zero_ne_one ((lastBit_extendPrefix e.pref hp 0 hpos₀).symm.trans
          ((by congr! : lastBit p₀ hpos₀ = lastBit p₁ hpos₁).trans
            (lastBit_extendPrefix e.pref hp 1 hpos₁)))
      have hqv_rest : QueueValid Q r ν st.emitted (insert e.pref expanded) qRest st.nextInsIdx :=
        ⟨fun x hx ↦ hv.qvalid.key_eq x (Finset.mem_of_mem_erase hx),
         fun x hx ↦ hv.qvalid.insIdx_lt x (Finset.mem_of_mem_erase hx),
         fun x hx y hy ↦ hv.qvalid.insIdx_inj x (Finset.mem_of_mem_erase hx) y
           (Finset.mem_of_mem_erase hy),
         fun x hx y hy ↦ hv.qvalid.pref_inj x (Finset.mem_of_mem_erase hx) y
           (Finset.mem_of_mem_erase hy),
         by rw [himg_rest, Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase _ _,
              hv.qvalid.disj_exp.mono_right (Finset.erase_subset _ _)⟩,
         by rw [himg_rest]; exact hv.qvalid.disj_emit.mono_right (Finset.erase_subset _ _),
         fun z hz x hx ↦ hv.qvalid.emitted_le z hz x (Finset.mem_of_mem_erase hx)⟩
      obtain ⟨hc₀_not, hqv₀⟩ := queueValid_insert hqv_rest (hp_fresh 0).1 (hp_fresh 0).2.1
        (by rw [himg_rest]; exact fun hm ↦ (hp_fresh 0).2.2 (Finset.mem_of_mem_erase hm))
        fun z hz ↦ le_trans (hv.qvalid.emitted_le z hz e he_mem)
          (he_key ▸ astarKey_le_extendPrefix Q r e.pref hp 0)
      obtain ⟨hc₁_not, hqv₁⟩ := queueValid_insert hqv₀ (hp_fresh 1).1 (hp_fresh 1).2.1
        (by rw [Finset.image_insert, himg_rest, Finset.mem_insert]
            exact fun h ↦ h.elim (fun h10 ↦ hp₀_ne_p₁ h10.symm) fun hm ↦
              (hp_fresh 1).2.2 (Finset.mem_of_mem_erase hm))
        fun z hz ↦ le_trans (hv.qvalid.emitted_le z hz e he_mem)
          (he_key ▸ astarKey_le_extendPrefix Q r e.pref hp 1)
      refine ⟨hqv₁, hv.emitted_nodup,
        fun p hpm ↦ (Finset.mem_insert.mp hpm).elim (fun h ↦ h ▸ hp) (hv.expanded_lt p),
        fun q ↦ ?_,
        by dsimp only; rw [Finset.card_insert_of_notMem he_not_exp, hv.nextInsIdx_eq]; omega,
        by dsimp only; rw [Finset.card_insert_of_notMem he_not_exp,
             Finset.card_insert_of_notMem hc₁_not, Finset.card_insert_of_notMem hc₀_not,
             Finset.card_erase_of_mem he_mem]; have := hv.queue_card_eq; omega, hv.emitted_mono⟩
      dsimp only; rw [Finset.image_insert, Finset.image_insert, himg_rest]
      trans (q = p₀ ∨ q = p₁ ∨ (q ∈ expanded ∨
        q ∈ st.emitted.toFinset.image (completePrefix (ν := ν)) ∨
        q ∈ st.queue.image QueueEntry.pref))
      · simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hqe : q = e.pref <;> [subst hqe; skip] <;> tauto
      · rw [hv.tree_closed q]; refine ⟨?_, ?_⟩
        · rintro (rfl | rfl | hold)
          · exact Or.inr ⟨by simp [p₀], by rw [parentPrefix_extendPrefix]; simp⟩
          · exact Or.inr ⟨by simp [p₁], by rw [parentPrefix_extendPrefix]; simp⟩
          · exact hold.imp id fun ⟨hq0, hpar⟩ ↦ ⟨hq0, Finset.mem_insert_of_mem hpar⟩
        · rintro (rfl | ⟨hq0, hpar⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases Finset.mem_insert.mp hpar with hpar_eq | hpar_old
            · have hrec := (extendPrefix_parentPrefix_lastBit q hq0).symm
              rcases zmod_two_eq_zero_or_one (lastBit q hq0) with hb0 | hb1
              · left; rw [hrec, hb0]; dsimp only [p₀]; congr!
              · right; left; rw [hrec, hb1]; dsimp only [p₁]; congr!
            · exact Or.inr (Or.inr (Or.inr ⟨hq0, hpar_old⟩))
    · simp only [hp, ↓reduceDIte, ↓reduceIte]
      have hlen : (e.pref.len : ℕ) = n := le_antisymm (Fin.is_le e.pref.len) (le_of_not_gt hp)
      set zNew := prefixToWord e.pref hlen
      have hzNew_pref : completePrefix (ν := ν) zNew = e.pref :=
        completePrefix_prefixToWord e.pref hlen
      have hzNew_not_mem : zNew ∉ st.emitted := fun hz_in ↦
        Finset.disjoint_left.mp hv.qvalid.disj_emit
          (hzNew_pref ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hz_in)) he_in_q
      have he_cost : e.key = partialPathCost Q r (completePrefix (ν := ν) zNew) := by
        rw [he_key, ← hzNew_pref, astarKey_completePrefix]
      have himg_emit : (st.emitted ++ [zNew]).toFinset.image (completePrefix (ν := ν)) =
          insert e.pref (st.emitted.toFinset.image (completePrefix (ν := ν))) := by
        simp [List.toFinset_append, Finset.image_insert, hzNew_pref]
      refine ⟨⟨fun x hx ↦ hv.qvalid.key_eq x (Finset.mem_of_mem_erase hx),
        fun x hx ↦ hv.qvalid.insIdx_lt x (Finset.mem_of_mem_erase hx),
        fun x hx y hy ↦ hv.qvalid.insIdx_inj x (Finset.mem_of_mem_erase hx) y
          (Finset.mem_of_mem_erase hy),
        fun x hx y hy ↦ hv.qvalid.pref_inj x (Finset.mem_of_mem_erase hx) y
          (Finset.mem_of_mem_erase hy),
        by rw [himg_rest]; exact hv.qvalid.disj_exp.mono_right (Finset.erase_subset _ _),
        by rw [himg_emit, himg_rest, Finset.disjoint_insert_left]
           exact ⟨Finset.notMem_erase _ _,
             hv.qvalid.disj_emit.mono_right (Finset.erase_subset _ _)⟩,
        fun z hz x hx ↦ (List.mem_append.mp hz).elim
          (fun hzo ↦ hv.qvalid.emitted_le z hzo x (Finset.mem_of_mem_erase hx)) fun hzn ↦ by
            rw [List.mem_singleton.mp hzn, ← he_cost]
            exact QueueEntry.key_le_of_le
              (Finset.min'_le st.queue x (Finset.mem_of_mem_erase hx))⟩,
        List.nodup_append.mpr ⟨hv.emitted_nodup, List.nodup_singleton _,
          fun x hx y hy hxy ↦ hzNew_not_mem (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩,
        hv.expanded_lt, fun q ↦ by
          dsimp only; rw [himg_emit, himg_rest, ← hv.tree_closed q]
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hqe : q = e.pref <;> [subst hqe; skip] <;> tauto,
        hv.nextInsIdx_eq,
        by dsimp only
           rw [List.length_append, List.length_singleton, Finset.card_erase_of_mem he_mem]
           have := hv.queue_card_eq; omega,
        by dsimp only; rw [List.pairwise_append]
           refine ⟨hv.emitted_mono, List.pairwise_singleton _ _, fun z hz w hw ↦ ?_⟩
           rw [List.mem_singleton.mp hw, ← he_cost]; exact hv.qvalid.emitted_le z hz e he_mem⟩
  · simp [hq, hv]

private def BestFirstInvariant {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (st : BestFirstState n ν) : Prop :=
  ∃ expanded : Finset (TrellisPrefix n ν), ValidSearchState Q r ν expanded st

private theorem bestFirstInvariant_init {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    BestFirstInvariant Q r ν (bestFirstInitState Q r ν) := ⟨∅, validSearchState_init Q r ν⟩

private theorem bestFirstInvariant_step {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n)} {ν : ℕ} {st : BestFirstState n ν}
    (hinv : BestFirstInvariant Q r ν st) :
    BestFirstInvariant Q r ν (bestFirstStep Q r ν st) :=
  let ⟨expanded, hv⟩ := hinv; ⟨nextExpanded expanded st, validSearchState_step hv⟩

/-- Potential function `2 * (2 ^ (n + 1) - 1 - st.nextInsIdx) + st.queue.card` strictly
decreasing at every active step of `bestFirstStep`. -/
def bestFirstMeasure {n ν : ℕ} (st : BestFirstState n ν) : ℕ :=
  2 * (2 ^ (n + 1) - 1 - st.nextInsIdx) + st.queue.card
theorem bestFirstMeasure_def {n ν : ℕ} (st : BestFirstState n ν) :
    bestFirstMeasure st = 2 * (2 ^ (n + 1) - 1 - st.nextInsIdx) + st.queue.card := by rfl

private theorem bestFirstMeasure_step_lt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n)} {ν : ℕ} {st : BestFirstState n ν}
    (hinv : BestFirstInvariant Q r ν st) (hq : st.queue.Nonempty) :
    bestFirstMeasure (bestFirstStep Q r ν st) < bestFirstMeasure st := by
  obtain ⟨expanded, hv⟩ := hinv
  have hv_next := validSearchState_step hv; have hnext_le := validSearchState_nextInsIdx_le hv_next
  have hq_pos : 1 ≤ st.queue.card := Finset.card_pos.mpr hq
  rw [bestFirstMeasure_def, bestFirstMeasure_def]
  have hcard_old := hv.queue_card_eq; have hcard_new := hv_next.queue_card_eq
  have hidx_old := hv.nextInsIdx_eq; have hidx_new := hv_next.nextInsIdx_eq
  rw [bestFirstStep_def] at hnext_le hcard_new hidx_new ⊢
  simp only [hq, ↓reduceDIte] at hnext_le hcard_new hidx_new ⊢
  by_cases hp : ((st.queue.min' hq).pref.len : ℕ) < n
  · simp only [hp, ↓reduceDIte] at hnext_le hcard_new hidx_new ⊢; omega
  · simp only [hp, ↓reduceDIte, List.length_append, List.length_singleton]
      at hnext_le hcard_new hidx_new ⊢; omega

/-- Well-founded search loop iterating `bestFirstStep` until queue exhaustion. -/
noncomputable def bestFirstSearchFrom {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (st : BestFirstState n ν) : BestFirstState n ν :=
  if st.queue.Nonempty then
    let st' := bestFirstStep Q r ν st
    dite (bestFirstMeasure st' < bestFirstMeasure st)
      (fun _ ↦ bestFirstSearchFrom Q r ν st') (fun _ ↦ st')
  else st
termination_by bestFirstMeasure st
decreasing_by assumption

private theorem bestFirstSearchFrom_spec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (st : BestFirstState n ν)
    (hinv : BestFirstInvariant Q r ν st) :
    BestFirstInvariant Q r ν (bestFirstSearchFrom Q r ν st) ∧
      (bestFirstSearchFrom Q r ν st).queue = ∅ ∧
      ∃ T : ℕ, bestFirstSearchFrom Q r ν st = (bestFirstStep Q r ν)^[T] st := by
  rw [bestFirstSearchFrom]
  by_cases hq : st.queue.Nonempty
  · have hdec := bestFirstMeasure_step_lt hinv hq
    simp only [hq, hdec, ↓reduceIte, ↓reduceDIte]
    obtain ⟨hinv', hempty, T, hT⟩ :=
      bestFirstSearchFrom_spec Q r ν (bestFirstStep Q r ν st) (bestFirstInvariant_step hinv)
    exact ⟨hinv', hempty, T + 1, by rw [Function.iterate_succ_apply, hT]⟩
  · simp only [hq, ↓reduceIte]; exact ⟨hinv, Finset.not_nonempty_iff_eq_empty.mp hq, 0, rfl⟩
termination_by bestFirstMeasure st
decreasing_by exact bestFirstMeasure_step_lt hinv hq

/-- Complete execution of suffix-guided best-first search until priority-queue exhaustion. -/
noncomputable def bestFirstSearch {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : BestFirstState n ν :=
  bestFirstSearchFrom Q r ν (bestFirstInitState Q r ν)
theorem bestFirstSearch_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    bestFirstSearch Q r ν = bestFirstSearchFrom Q r ν (bestFirstInitState Q r ν) := by rfl
@[simp] theorem bestFirstSearch_queue_empty {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : (bestFirstSearch Q r ν).queue = ∅ :=
  (bestFirstSearchFrom_spec Q r ν _ (bestFirstInvariant_init Q r ν)).2.1
/-- Complete list of binary noise-effect patterns emitted by `bestFirstSearch Q r ν`. -/
noncomputable def bestFirstEmitted {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : List (Fin n → ZMod 2) :=
  (bestFirstSearch Q r ν).emitted
theorem bestFirstEmitted_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    bestFirstEmitted Q r ν = (bestFirstSearch Q r ν).emitted := by rfl

/-- No-duplicate guarantee: `bestFirstEmitted Q r ν` emits no pattern more than once. -/
theorem bestFirstEmitted_nodup {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : (bestFirstEmitted Q r ν).Nodup :=
  (bestFirstSearchFrom_spec Q r ν _ (bestFirstInvariant_init Q r ν)).1.choose_spec.emitted_nodup

/-- Nondecreasing emitted-cost guarantee under arbitrary real (including negative) branch costs. -/
theorem bestFirstEmitted_monotone {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    (bestFirstEmitted Q r ν).Pairwise fun z₁ z₂ ↦
      partialPathCost Q r (completePrefix (ν := ν) z₁) ≤
        partialPathCost Q r (completePrefix (ν := ν) z₂) :=
  (bestFirstSearchFrom_spec Q r ν _ (bestFirstInvariant_init Q r ν)).1.choose_spec.emitted_mono

/-- Under `Matrix.HasBandwidth Q ν`, `bestFirstEmitted Q r ν` has nondecreasing `quadMetric Q r`. -/
theorem bestFirstEmitted_monotone_quadMetric {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) :
    (bestFirstEmitted Q r ν).Pairwise fun z₁ z₂ ↦ quadMetric Q r z₁ ≤ quadMetric Q r z₂ := by
  refine (bestFirstEmitted_monotone Q r ν).imp fun {z₁ z₂} hle ↦ ?_
  rwa [partialPathCost_completePrefix_eq_quadMetric hBW r z₁,
    partialPathCost_completePrefix_eq_quadMetric hBW r z₂] at hle

/-- Complete-enumeration guarantee: `bestFirstEmitted Q r ν` contains every word and has length
`2 ^ n`. -/
theorem bestFirstEmitted_complete {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    (∀ z : Fin n → ZMod 2, z ∈ bestFirstEmitted Q r ν) ∧
      (bestFirstEmitted Q r ν).length = 2 ^ n := by
  obtain ⟨⟨expanded, hv⟩, hq_emp, _⟩ :=
    bestFirstSearchFrom_spec Q r ν (bestFirstInitState Q r ν) (bestFirstInvariant_init Q r ν)
  rw [← bestFirstSearch_def] at hv hq_emp
  have hall_pref : ∀ q : TrellisPrefix n ν,
      q ∈ expanded ∨ q ∈ (bestFirstEmitted Q r ν).toFinset.image (completePrefix (ν := ν)) := by
    intro q; induction q using TrellisPrefix.inductionOn with
    | h_empty =>
      have h0 := (hv.tree_closed emptyPrefix).mpr (Or.inl rfl)
      rw [hq_emp, ← bestFirstEmitted_def] at h0; simpa using h0
    | h_extend p hp b ih =>
      rcases ih with hp_exp | hp_em
      · have hchild := (hv.tree_closed (extendPrefix p hp b)).mpr
          (Or.inr ⟨by simp, by rwa [parentPrefix_extendPrefix]⟩)
        rw [hq_emp, ← bestFirstEmitted_def] at hchild; simpa using hchild
      · rcases Finset.mem_image.mp hp_em with ⟨z, _, hz_eq⟩; rw [← hz_eq] at hp; simp at hp
  have hmem : ∀ z : Fin n → ZMod 2, z ∈ bestFirstEmitted Q r ν := fun z ↦ by
    rcases hall_pref (completePrefix (ν := ν) z) with hexp | hem
    · have hlt := hv.expanded_lt _ hexp; simp at hlt
    · rcases Finset.mem_image.mp hem with ⟨w, hw, hw_eq⟩
      exact completePrefix_injective hw_eq ▸ List.mem_toFinset.mp hw
  refine ⟨hmem, ?_⟩
  have htoFinset : (bestFirstEmitted Q r ν).toFinset = Finset.univ := by ext z; simp [hmem z]
  have hlen := List.toFinset_card_of_nodup (bestFirstEmitted_nodup Q r ν)
  rw [htoFinset] at hlen; simpa using hlen.symm

/-- Indexed complete enumeration `bestFirstSeq Q r ν : Fin (2 ^ n) → (Fin n → ZMod 2)`. -/
noncomputable def bestFirstSeq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (q : Fin (2 ^ n)) : Fin n → ZMod 2 :=
  (bestFirstEmitted Q r ν)[q.val]'(by rw [(bestFirstEmitted_complete Q r ν).2]; exact q.isLt)
theorem bestFirstSeq_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (q : Fin (2 ^ n)) : bestFirstSeq Q r ν q =
      (bestFirstEmitted Q r ν)[q.val]'(by
        rw [(bestFirstEmitted_complete Q r ν).2]; exact q.isLt) := by rfl

/-- Bijectivity of `bestFirstSeq Q r ν` (unconditionally for any `Q, r, ν`). -/
theorem bestFirstSeq_bijective {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : Function.Bijective (bestFirstSeq Q r ν) := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h ↦ Fin.ext ((bestFirstEmitted_nodup Q r ν).getElem_inj_iff.mp h), by simp⟩

/-- Monotonicity of `partialPathCost Q r (completePrefix ·)` along `bestFirstSeq Q r ν`. -/
theorem bestFirstSeq_monotone_partialPathCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    Monotone (fun q ↦
      partialPathCost Q r (completePrefix (ν := ν) (bestFirstSeq Q r ν q))) := by
  intro q₁ q₂ hle; rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (bestFirstEmitted_monotone Q r ν)) q₁.val q₂.val _ _ hlt

/-- Exact enumerator contract theorem: under `Matrix.HasBandwidth Q ν`, `bestFirstSeq Q r ν`
satisfies `IsMetricOrderedEnumeration (quadMetric Q r) (bestFirstSeq Q r ν)` even when branch
costs are negative. -/
theorem bestFirstSeq_isMetricOrderedEnumeration {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) :
    IsMetricOrderedEnumeration (quadMetric Q r) (bestFirstSeq Q r ν) := by
  rw [isMetricOrderedEnumeration_iff]; refine ⟨bestFirstSeq_bijective Q r ν, fun q₁ q₂ hle ↦ ?_⟩
  change quadMetric Q r (bestFirstSeq Q r ν q₁) ≤ quadMetric Q r (bestFirstSeq Q r ν q₂)
  rw [← partialPathCost_completePrefix_eq_quadMetric hBW r,
    ← partialPathCost_completePrefix_eq_quadMetric hBW r]
  exact bestFirstSeq_monotone_partialPathCost Q r ν hle

/-- End-to-end ML and MAP optimality of LP-GRAND driven by `bestFirstSeq cov⁻¹ r ν`. -/
theorem lpGrand_bestFirstSeq_ml_and_map_optimal {n ν : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (hBW : Matrix.HasBandwidth cov⁻¹ ν) (r : EuclideanSpace ℝ (Fin n))
    {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty) :
    let seq := bestFirstSeq cov⁻¹ r ν
    let qStar := firstHitQueryIndex r C hC seq (bestFirstSeq_bijective cov⁻¹ r ν)
    let cHat := candidateWord (hardDecision r) (seq qStar)
    lpGrandDecode r C seq (2 ^ n) = some cHat ∧ IsMinEnergyCodeword cov⁻¹ r C cHat ∧
      IsMLCodeword cov r C cHat ∧ IsMAPCodeword cov r C cHat := by
  intro seq qStar cHat
  obtain ⟨_, hdec, _, hminE, hml, hmap⟩ :=
    lpGrand_ml_and_map_optimal hcov r hC (bestFirstSeq_isMetricOrderedEnumeration hBW r)
  exact ⟨hdec, hminE, hml, hmap⟩

end BestFirstSearch

section ComplexityAndQueueAccounting

/-- Full-state backward suffix DP stores `(n + 1) * 2 ^ ν` table entries across layers `0..n`. -/
theorem suffixDP_table_card (n ν : ℕ) :
    (Finset.univ : Finset (Fin (n + 1) × BandedState ν)).card = (n + 1) * 2 ^ ν := by
  rw [Finset.card_univ, card_bandedAllLayerStates]

/-- Backward suffix DP evaluates `n * 2 ^ (ν + 1)` branches across `n * 2 ^ ν` state-layers. -/
theorem suffixDP_branch_eval_card (n ν : ℕ) :
    (Finset.univ : Finset (Fin n × BandedState ν)).card = n * 2 ^ ν ∧
      (Finset.univ : Finset (Fin n × BandedState ν × ZMod 2)).card = n * 2 ^ (ν + 1) := by
  exact ⟨by simp, by rw [Finset.card_univ, card_bandedAllBranches]⟩

/-- Step-indexed online execution trace of `bestFirstStep` from `bestFirstInitState Q r ν`. -/
noncomputable def bestFirstTrace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (t : ℕ) : BestFirstState n ν :=
  (bestFirstStep Q r ν)^[t] (bestFirstInitState Q r ν)
theorem bestFirstTrace_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n))
    (ν t : ℕ) :
    bestFirstTrace Q r ν t = (bestFirstStep Q r ν)^[t] (bestFirstInitState Q r ν) := by rfl
@[simp] theorem bestFirstTrace_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    bestFirstTrace Q r ν 0 = bestFirstInitState Q r ν := by rfl
@[simp] theorem bestFirstTrace_succ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν t : ℕ) :
    bestFirstTrace Q r ν (t + 1) = bestFirstStep Q r ν (bestFirstTrace Q r ν t) :=
  Function.iterate_succ_apply' (bestFirstStep Q r ν) t (bestFirstInitState Q r ν)

private noncomputable def traceExpanded {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) : ℕ → Finset (TrellisPrefix n ν)
  | 0 => ∅
  | t + 1 => nextExpanded (traceExpanded Q r ν t) (bestFirstTrace Q r ν t)

private theorem validSearchState_trace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν t : ℕ) :
    ValidSearchState Q r ν (traceExpanded Q r ν t) (bestFirstTrace Q r ν t) := by
  induction t with
  | zero => exact validSearchState_init Q r ν
  | succ _ ih => rw [bestFirstTrace_succ]; exact validSearchState_step ih

/-- Predicate stating that online step `t` removes and expands a nonterminal prefix (`len < n`). -/
def IsExpansionStep {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n))
    (ν t : ℕ) : Prop :=
  ∃ hq : (bestFirstTrace Q r ν t).queue.Nonempty,
    (((bestFirstTrace Q r ν t).queue.min' hq).pref.len : ℕ) < n
theorem isExpansionStep_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν t : ℕ) : IsExpansionStep Q r ν t ↔
      ∃ hq : (bestFirstTrace Q r ν t).queue.Nonempty,
        (((bestFirstTrace Q r ν t).queue.min' hq).pref.len : ℕ) < n := by rfl

private theorem emitted_length_step_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν t : ℕ) :
    (bestFirstTrace Q r ν (t + 1)).emitted.length ≤
      (bestFirstTrace Q r ν t).emitted.length + 1 := by
  rw [bestFirstTrace_succ, bestFirstStep_def]
  by_cases hq : (bestFirstTrace Q r ν t).queue.Nonempty
  · simp only [hq, ↓reduceDIte]; split_ifs <;> simp
  · simp [hq]

/-- For every `K ≤ 2 ^ n`, some online trace step `B` has emitted exactly `K` complete words. -/
theorem exists_trace_emitted_length_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) {K : ℕ} (hK : K ≤ 2 ^ n) :
    ∃ B : ℕ, (bestFirstTrace Q r ν B).emitted.length = K := by
  obtain ⟨_, _, T, hT⟩ :=
    bestFirstSearchFrom_spec Q r ν (bestFirstInitState Q r ν) (bestFirstInvariant_init Q r ν)
  have hT_len : K ≤ (bestFirstTrace Q r ν T).emitted.length := by
    rwa [bestFirstTrace_def, ← hT, ← bestFirstSearch_def, ← bestFirstEmitted_def,
      (bestFirstEmitted_complete Q r ν).2]
  have step_iv : ∀ M : ℕ, K ≤ (bestFirstTrace Q r ν M).emitted.length →
      ∃ B ≤ M, (bestFirstTrace Q r ν B).emitted.length = K := fun M ↦ by
    induction M with
    | zero =>
      intro h0; refine ⟨0, le_rfl, ?_⟩
      simp only [bestFirstTrace_zero, bestFirstInitState_emitted, List.length_nil] at h0 ⊢; omega
    | succ m ih =>
      intro hm; rcases le_or_gt K (bestFirstTrace Q r ν m).emitted.length with hle | hgt
      · obtain ⟨B, hBm, hB⟩ := ih hle; exact ⟨B, Nat.le_succ_of_le hBm, hB⟩
      · have := emitted_length_step_le Q r ν m; exact ⟨m + 1, le_rfl, by omega⟩
  obtain ⟨B, _, hB⟩ := step_iv T hT_len; exact ⟨B, hB⟩

/-- Number of priority-queue removals `B_K` performed up to and including the `K`-th emission. -/
noncomputable def removalsUntilEmission {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν K : ℕ) (hK : K ≤ 2 ^ n) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_trace_emitted_length_eq Q r ν hK)
theorem removalsUntilEmission_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν K : ℕ) (hK : K ≤ 2 ^ n) : removalsUntilEmission Q r ν K hK =
      @Nat.find _ (Classical.decPred _) (exists_trace_emitted_length_eq Q r ν hK) := by rfl

/-- Number of nonterminal prefix expansions `E_K` among the first `B_K` removals. -/
noncomputable def expansionsUntilEmission {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν K : ℕ) (hK : K ≤ 2 ^ n) : ℕ :=
  (@Finset.filter ℕ (IsExpansionStep Q r ν) (Classical.decPred _)
    (Finset.range (removalsUntilEmission Q r ν K hK))).card
theorem expansionsUntilEmission_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν K : ℕ) (hK : K ≤ 2 ^ n) :
    expansionsUntilEmission Q r ν K hK = (@Finset.filter ℕ (IsExpansionStep Q r ν)
      (Classical.decPred _) (Finset.range (removalsUntilEmission Q r ν K hK))).card := by rfl

/-- Total child insertions performed across the first `B_K` priority-queue removals. -/
noncomputable def childInsertionsUntilEmission {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν K : ℕ) (hK : K ≤ 2 ^ n) : ℕ :=
  ∑ t ∈ Finset.range (removalsUntilEmission Q r ν K hK),
    @ite ℕ (IsExpansionStep Q r ν t) (Classical.propDecidable _) 2 0
theorem childInsertionsUntilEmission_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν K : ℕ) (hK : K ≤ 2 ^ n) :
    childInsertionsUntilEmission Q r ν K hK = ∑ t ∈ Finset.range
      (removalsUntilEmission Q r ν K hK),
      @ite ℕ (IsExpansionStep Q r ν t) (Classical.propDecidable _) 2 0 := by rfl

/-- Peak priority-queue occupancy `H_K` across all steps `0 ≤ t ≤ B_K`. -/
noncomputable def peakQueueSize {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν K : ℕ) (hK : K ≤ 2 ^ n) : ℕ :=
  (Finset.range (removalsUntilEmission Q r ν K hK + 1)).sup
    fun t ↦ (bestFirstTrace Q r ν t).queue.card
theorem peakQueueSize_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν K : ℕ) (hK : K ≤ 2 ^ n) : peakQueueSize Q r ν K hK =
      (Finset.range (removalsUntilEmission Q r ν K hK + 1)).sup
        fun t ↦ (bestFirstTrace Q r ν t).queue.card := by rfl

private theorem trace_accounting_aux {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    ∀ B : ℕ, (∀ t < B, (bestFirstTrace Q r ν t).queue.Nonempty) →
      (traceExpanded Q r ν B).card =
        (@Finset.filter ℕ (IsExpansionStep Q r ν) (Classical.decPred _) (Finset.range B)).card ∧
      (bestFirstTrace Q r ν B).emitted.length + (traceExpanded Q r ν B).card = B := by
  classical
  have hcongr (k : ℕ) :
      @Finset.filter ℕ (IsExpansionStep Q r ν) (Classical.decPred _) (Finset.range k) =
        (Finset.range k).filter (IsExpansionStep Q r ν) := Finset.filter_congr fun _ _ ↦ Iff.rfl
  intro B; induction B with
  | zero => intro _; simp [traceExpanded]
  | succ m ih =>
    intro hne; obtain ⟨hcard_m, hsum_m⟩ := ih fun t ht ↦ hne t (Nat.lt_succ_of_lt ht)
    rw [hcongr m] at hcard_m; rw [hcongr (m + 1)]
    have hqm : (bestFirstTrace Q r ν m).queue.Nonempty := hne m (Nat.lt_succ_self m)
    have hvm := validSearchState_trace Q r ν m
    rw [bestFirstTrace_succ, bestFirstStep_def]
    simp only [traceExpanded, nextExpanded, hqm, ↓reduceDIte]
    set e := (bestFirstTrace Q r ν m).queue.min' hqm
    by_cases hp : (e.pref.len : ℕ) < n
    · have hexp_m : IsExpansionStep Q r ν m := ⟨hqm, hp⟩
      have he_not : e.pref ∉ traceExpanded Q r ν m := Finset.disjoint_right.mp hvm.qvalid.disj_exp
        (Finset.mem_image_of_mem _ (Finset.min'_mem _ hqm))
      have hm_not : m ∉ (Finset.range m).filter (IsExpansionStep Q r ν) := by simp
      simp only [hp, ↓reduceDIte, ↓reduceIte, Finset.card_insert_of_notMem he_not,
        Finset.range_add_one, Finset.filter_insert, hexp_m, Finset.card_insert_of_notMem hm_not]
      omega
    · have hnot_exp : ¬ IsExpansionStep Q r ν m := fun ⟨_, hp'⟩ ↦ hp hp'
      simp only [hp, ↓reduceDIte, ↓reduceIte, List.length_append, List.length_singleton,
        Finset.range_add_one, Finset.filter_insert, hnot_exp]; omega

/-- Exact online priority-queue accounting up to the `K`-th emitted complete path (`1 ≤ K ≤ 2 ^ n`):
`K + E_K = B_K` (`E_K = B_K - K`), child insertions `2 * (B_K - K)`, generated prefixes
`1 + 2 * (B_K - K)`, queue occupancy `1 + B_K - 2 * K`, and `1 + B_K ≤ H_K + 2 * K`. -/
theorem online_queue_accounting {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) {K : ℕ} (hK₁ : 1 ≤ K) (hK₂ : K ≤ 2 ^ n) :
    let B := removalsUntilEmission Q r ν K hK₂
    let E := expansionsUntilEmission Q r ν K hK₂
    let H := peakQueueSize Q r ν K hK₂
    1 ≤ B ∧ (bestFirstTrace Q r ν B).emitted.length = K ∧
      (∀ t < B, (bestFirstTrace Q r ν t).emitted.length < K) ∧ K + E = B ∧ E = B - K ∧
      childInsertionsUntilEmission Q r ν K hK₂ = 2 * (B - K) ∧
      (bestFirstTrace Q r ν B).nextInsIdx = 1 + 2 * (B - K) ∧ 2 * K ≤ 1 + B ∧
      (bestFirstTrace Q r ν B).queue.card = 1 + B - 2 * K ∧
      (∀ t ≤ B, (bestFirstTrace Q r ν t).queue.card ≤ H) ∧ 1 + B ≤ H + 2 * K := by
  intro B E H
  let _ : DecidablePred (fun s ↦ (bestFirstTrace Q r ν s).emitted.length = K) :=
    Classical.decPred _
  have hB_spec : (bestFirstTrace Q r ν B).emitted.length = K :=
    Nat.find_spec (exists_trace_emitted_length_eq Q r ν hK₂)
  have hB_min : ∀ t < B, (bestFirstTrace Q r ν t).emitted.length ≠ K :=
    fun t ht ↦ Nat.find_min (exists_trace_emitted_length_eq Q r ν hK₂) ht
  have hB_pos : 1 ≤ B := by
    by_contra h0; rw [show B = 0 by omega] at hB_spec; simp at hB_spec; omega
  have hlt_K : ∀ t < B, (bestFirstTrace Q r ν t).emitted.length < K := fun t ↦ by
    induction t with
    | zero => intro _; simp; omega
    | succ m ih =>
      intro hm; have := ih (Nat.lt_of_succ_lt hm); have := emitted_length_step_le Q r ν m
      have := hB_min (m + 1) hm; omega
  have hne_before : ∀ t < B, (bestFirstTrace Q r ν t).queue.Nonempty := fun t ht ↦ by
    by_contra hemp
    have hq0 : (bestFirstTrace Q r ν t).queue = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hfix : ∀ d : ℕ, bestFirstTrace Q r ν (t + d) = bestFirstTrace Q r ν t := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih => rw [Nat.add_succ, bestFirstTrace_succ, ih, bestFirstStep_of_empty Q r ν hq0]
    have hBeq := hfix (B - t); rw [Nat.add_sub_of_le (le_of_lt ht)] at hBeq
    exact (hlt_K t ht).ne (hBeq ▸ hB_spec)
  obtain ⟨hcard_exp, hsum_B⟩ := trace_accounting_aux Q r ν B hne_before
  have hE_eq : (traceExpanded Q r ν B).card = E := by
    dsimp only [E]; rw [expansionsUntilEmission_def]; exact hcard_exp
  have hKE : K + E = B := by rw [← hE_eq, ← hB_spec]; exact hsum_B
  have hEBK : E = B - K := by omega
  have hchild : childInsertionsUntilEmission Q r ν K hK₂ = 2 * (B - K) := by
    rw [childInsertionsUntilEmission_def, ← hEBK]; dsimp only [E]
    rw [expansionsUntilEmission_def, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hvB := validSearchState_trace Q r ν B
  have hnext : (bestFirstTrace Q r ν B).nextInsIdx = 1 + 2 * (B - K) := by
    rw [hvB.nextInsIdx_eq, hE_eq, hEBK]
  have hqcard_rel := hvB.queue_card_eq; rw [hB_spec, hE_eq] at hqcard_rel
  have hpeak_le : ∀ t ≤ B, (bestFirstTrace Q r ν t).queue.card ≤ H := fun t ht ↦
    Finset.le_sup (f := fun s ↦ (bestFirstTrace Q r ν s).queue.card)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have := hpeak_le B le_rfl
  exact ⟨hB_pos, hB_spec, hlt_K, hKE, hEBK, hchild, hnext, by omega, by omega, hpeak_le, by omega⟩

/-- Worst-case query bound for any complete enumeration `seq : Fin (2 ^ n) → (Fin n → ZMod 2)`:
on the singleton codebook containing only the last enumerated candidate word, the first hit
occurs at `0`-based index `2 ^ n - 1` (requiring all `2 ^ n` membership queries). -/
theorem worst_case_firstHitQueryIndex {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    {seq : Fin (2 ^ n) → (Fin n → ZMod 2)} (hbij : Function.Bijective seq) :
    let lastIdx : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (pow_pos two_pos n) one_pos⟩
    let cLast := candidateWord (hardDecision r) (seq lastIdx)
    let C : Finset (Fin n → ZMod 2) := {cLast}
    (firstHitQueryIndex r C (Finset.singleton_nonempty cLast) seq hbij : ℕ) = 2 ^ n - 1 ∧
      (∀ τ < 2 ^ n, lpGrandDecode r C seq τ = none) ∧
      lpGrandDecode r C seq (2 ^ n) = some cLast := by
  intro lastIdx cLast C
  have hmem_iff (q : Fin (2 ^ n)) : candidateWord (hardDecision r) (seq q) ∈ C ↔ q = lastIdx := by
    simp only [C, cLast, Finset.mem_singleton]; refine ⟨fun h ↦ hbij.injective ?_, fun h ↦ h ▸ rfl⟩
    calc seq q = candidateWord (hardDecision r) (candidateWord (hardDecision r) (seq q)) :=
          (candidateWord_involutive (hardDecision r) (seq q)).symm
      _ = candidateWord (hardDecision r) (candidateWord (hardDecision r) (seq lastIdx)) := by rw [h]
      _ = seq lastIdx := candidateWord_involutive (hardDecision r) (seq lastIdx)
  have hqStar : firstHitQueryIndex r C (Finset.singleton_nonempty cLast) seq hbij = lastIdx :=
    le_antisymm (firstHitQueryIndex_le r C (Finset.singleton_nonempty cLast) seq hbij
      ((hmem_iff lastIdx).mpr rfl)) (le_of_eq ((hmem_iff _).mp
        (candidateWord_firstHitQueryIndex_mem r C (Finset.singleton_nonempty cLast) seq hbij)).symm)
  refine ⟨by rw [hqStar], fun τ hτ ↦ ?_, ?_⟩
  · rw [lpGrandDecode_eq_none_iff]; intro q hqlt hqC; obtain rfl := (hmem_iff q).mp hqC
    have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega); dsimp only [lastIdx] at hqlt; omega
  · rw [lpGrandDecode_of_budget_ge r C (Finset.singleton_nonempty cLast) seq hbij le_rfl, hqStar]

/-- Specialization of the worst-case query bound to `bestFirstSeq Q r ν`: fixed half-bandwidth
`ν` does not prevent LP-GRAND from testing all `2 ^ n` noise-effect patterns. -/
theorem worst_case_bestFirstSeq_queries {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) :
    ∃ (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty),
      (firstHitQueryIndex r C hC (bestFirstSeq Q r ν)
        (bestFirstSeq_bijective Q r ν) : ℕ) = 2 ^ n - 1 ∧
      ∀ τ < 2 ^ n, lpGrandDecode r C (bestFirstSeq Q r ν) τ = none := by
  let lastIdx : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (pow_pos two_pos n) one_pos⟩
  obtain ⟨hidx, hnone, _⟩ := worst_case_firstHitQueryIndex r (bestFirstSeq_bijective Q r ν)
  exact ⟨{candidateWord (hardDecision r) (bestFirstSeq Q r ν lastIdx)},
    Finset.singleton_nonempty _, hidx, hnone⟩

/-- Worst-case query bound for any path-decomposition enumeration `Pseq : Fin (2 ^ n) →
PathDecompPath X`: bounded pathwidth does not prevent LP-GRAND from testing all `2 ^ n`
noise-effect patterns in the worst case. -/
theorem worst_case_pathDecomp_queries {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {X : Fin m → Finset (Fin n)}
    (hX : (precisionGraph Q).IsPathDecomposition (fun t ↦ (X t : Set (Fin n))))
    (r : EuclideanSpace ℝ (Fin n)) {Pseq : Fin (2 ^ n) → PathDecompPath X}
    (hbij : Function.Bijective Pseq) :
    let seq : Fin (2 ^ n) → (Fin n → ZMod 2) := fun q ↦ pathDecompPathEquiv hX (Pseq q)
    ∃ (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty),
      (firstHitQueryIndex r C hC seq ((pathDecompPathEquiv hX).bijective.comp hbij) : ℕ) =
        2 ^ n - 1 ∧
      ∀ τ < 2 ^ n, lpGrandDecode r C seq τ = none := by
  intro seq; have hseq_bij : Function.Bijective seq := (pathDecompPathEquiv hX).bijective.comp hbij
  let lastIdx : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (pow_pos two_pos n) one_pos⟩
  obtain ⟨hidx, hnone, _⟩ := worst_case_firstHitQueryIndex r hseq_bij
  exact ⟨{candidateWord (hardDecision r) (seq lastIdx)}, Finset.singleton_nonempty _, hidx, hnone⟩

end ComplexityAndQueueAccounting

section BenchmarkWitness

private theorem benchmark_coeffs_eval :
    unaryCoeff benchmarkPrecision benchmarkObs 0 = -1 / 2 ∧
      unaryCoeff benchmarkPrecision benchmarkObs 1 = 1 / 4 ∧
      pairwiseCoeff benchmarkPrecision benchmarkObs 0 1 = 4 := by
  have hs0 : hardDecisionRef benchmarkObs 0 = 1 := by simp [hardDecisionRef_apply]
  have hs1 : hardDecisionRef benchmarkObs 1 = -1 := by simp [hardDecisionRef_apply]; norm_num
  have ha0 : residualRef benchmarkObs 0 = -7 / 8 := by
    rw [residualRef_apply, hs0, benchmarkObs_apply]; norm_num
  have ha1 : residualRef benchmarkObs 1 = 1 / 2 := by
    rw [residualRef_apply, hs1, benchmarkObs_apply]; norm_num
  have hQa0 : (benchmarkPrecision *ᵥ (residualRef benchmarkObs).ofLp) 0 = -9 / 4 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkPrecision_apply]
    change (if (0 : Fin 2) = 0 then (2 : ℝ) else -1) * residualRef benchmarkObs 0 +
      (if (0 : Fin 2) = 1 then (2 : ℝ) else -1) * residualRef benchmarkObs 1 = -9 / 4
    rw [ha0, ha1]; norm_num
  have hQa1 : (benchmarkPrecision *ᵥ (residualRef benchmarkObs).ofLp) 1 = 15 / 8 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkPrecision_apply]
    change (if (1 : Fin 2) = 0 then (2 : ℝ) else -1) * residualRef benchmarkObs 0 +
      (if (1 : Fin 2) = 1 then (2 : ℝ) else -1) * residualRef benchmarkObs 1 = 15 / 8
    rw [ha0, ha1]; norm_num
  exact ⟨by rw [unaryCoeff_def, hs0, hQa0]; simp [benchmarkPrecision_apply]; norm_num,
    by rw [unaryCoeff_def, hs1, hQa1]; simp [benchmarkPrecision_apply]; norm_num,
    by rw [pairwiseCoeff_def, hs0, hs1, benchmarkPrecision_apply]; norm_num⟩

private theorem benchmark_quadMetric_eval (z : Fin 2 → ZMod 2) :
    quadMetric benchmarkPrecision benchmarkObs z = (-1 / 2 : ℝ) * bitToReal (z 0) +
      (1 / 4 : ℝ) * bitToReal (z 1) + 4 * bitToReal (z 0) * bitToReal (z 1) := by
  obtain ⟨hu0, hu1, hp01⟩ := benchmark_coeffs_eval
  rw [quadMetric_def, Fin.sum_univ_two, hu0, hu1, Fin.sum_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
  rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty, add_zero, hp01]

/-- Non-vacuity benchmark witness instantiating `suffixDP`, `astarKey`, and `bestFirstSeq` on
`benchmarkPrecision` (`n = 2`, `ν = 1`) and `benchmarkObs`, where branch cost `γ_0(0, 1) = -1/2`
is strictly negative, verifying `suffixDP = -1/2`, `astarKey emptyPrefix = -1/2`,
`IsMetricOrderedEnumeration`, first emitted pattern `(1, 0)`, and ML/MAP LP-GRAND decoding. -/
theorem bestFirst_benchmark_witness :
    Matrix.HasBandwidth benchmarkPrecision 1 ∧
      bandedBranchCost benchmarkPrecision benchmarkObs 1 0 (bandedInitState 1) 1 = -1 / 2 ∧
      suffixDP benchmarkPrecision benchmarkObs 1 0 (bandedInitState 1) = -1 / 2 ∧
      astarKey benchmarkPrecision benchmarkObs (emptyPrefix : TrellisPrefix 2 1) = -1 / 2 ∧
      IsMetricOrderedEnumeration (quadMetric benchmarkPrecision benchmarkObs)
        (bestFirstSeq benchmarkPrecision benchmarkObs 1) ∧
      bestFirstSeq benchmarkPrecision benchmarkObs 1 0 = (fun i : Fin 2 ↦ if i = 0 then 1 else 0) ∧
      lpGrandDecode benchmarkObs (linearCodeFinset benchmarkLinearCode)
        (bestFirstSeq benchmarkPrecision benchmarkObs 1) 4 = some (fun _ ↦ 1) := by
  have hBW : Matrix.HasBandwidth benchmarkPrecision 1 := benchmark_witness.2.2.1
  obtain ⟨hu0, hu1, hp01⟩ := benchmark_coeffs_eval
  have hbc0 (u : BandedState 1) :
      bandedBranchCost benchmarkPrecision benchmarkObs 1 0 u 1 = -1 / 2 := by
    rw [bandedBranchCost_def, hu0]
    have hemp : (Finset.Icc 1 (min 1 ((0 : Fin 2) : ℕ))).attach = ∅ := by decide
    rw [hemp, Finset.sum_empty, bitToReal_one]; norm_num
  have hdp1 (u : BandedState 1) :
      suffixDP benchmarkPrecision benchmarkObs 1 ((1 : Fin 2).castSucc) u = 0 := by
    rw [suffixDP_castSucc, show (1 : Fin 2).succ = Fin.last 2 from rfl,
      bandedBranchCost_zero_right, suffixDP_last, suffixDP_last, add_zero, add_zero]
    refine min_eq_left ?_; rw [bandedBranchCost_def, hu1, bitToReal_one]
    refine add_nonneg (by norm_num) (Finset.sum_nonneg fun d _ ↦ ?_)
    have hd1 : d.1 = 1 := by have := Finset.mem_Icc.mp d.2; simp at this; omega
    have hidx : (⟨((1 : Fin 2) : ℕ) - d.1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (1 : Fin 2).isLt⟩ : Fin 2) = 0 := by ext; simp [hd1]
    rw [hidx, hp01]
    have := bitToReal_nonneg (u ⟨1 - d.1, by have := Finset.mem_Icc.mp d.2; omega⟩); positivity
  have hdp0 : suffixDP benchmarkPrecision benchmarkObs 1 0 (bandedInitState 1) = -1 / 2 := by
    change suffixDP benchmarkPrecision benchmarkObs 1 ((0 : Fin 2).castSucc) (bandedInitState 1) =
      -1 / 2
    rw [suffixDP_castSucc, show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl,
      hdp1, hdp1, bandedBranchCost_zero_right, hbc0]; norm_num
  have henum := bestFirstSeq_isMetricOrderedEnumeration hBW benchmarkObs
  let z₀ : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  have hseq0 : bestFirstSeq benchmarkPrecision benchmarkObs 1 0 = z₀ := by
    obtain ⟨q₀, hq₀⟩ := henum.bijective.surjective z₀
    have hle : quadMetric benchmarkPrecision benchmarkObs
        (bestFirstSeq benchmarkPrecision benchmarkObs 1 0) ≤
        quadMetric benchmarkPrecision benchmarkObs z₀ := hq₀ ▸ henum.monotone (Fin.zero_le q₀)
    set w := bestFirstSeq benchmarkPrecision benchmarkObs 1 0
    rw [benchmark_quadMetric_eval w, benchmark_quadMetric_eval z₀] at hle
    change _ ≤ (-1 / 2 : ℝ) * bitToReal 1 + (1 / 4 : ℝ) * bitToReal 0 +
      4 * bitToReal 1 * bitToReal 0 at hle; rw [bitToReal_one, bitToReal_zero] at hle
    rcases zmod_two_eq_zero_or_one (w 0) with hw0 | hw0 <;>
      rcases zmod_two_eq_zero_or_one (w 1) with hw1 | hw1
    · rw [hw0, hw1, bitToReal_zero] at hle; norm_num at hle
    · rw [hw0, hw1, bitToReal_zero, bitToReal_one] at hle; norm_num at hle
    · ext i; fin_cases i <;> assumption
    · rw [hw0, hw1, bitToReal_one] at hle; norm_num at hle
  have hdec : lpGrandDecode benchmarkObs (linearCodeFinset benchmarkLinearCode)
      (bestFirstSeq benchmarkPrecision benchmarkObs 1) 4 = some (fun _ ↦ 1) := by
    rw [lpGrandDecode_eq_some_iff]
    have hc0 : candidateWord (hardDecision benchmarkObs) z₀ = fun _ ↦ 1 := by
      ext i; fin_cases i
      · simp [candidateWord_apply, hardDecision_apply, z₀]
      · rw [candidateWord_apply, hardDecision_apply, benchmarkObs_apply]
        simp [show ¬ ((0 : ℝ) ≤ -1 / 2) by norm_num, z₀]
    have hPC : benchmarkLinearCode.IsParityCheckMatrix benchmarkParityCheck := by
      rw [benchmarkLinearCode_def]; exact Matrix.isParityCheckMatrix_checkedBy benchmarkParityCheck
    have hmem : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ∈ linearCodeFinset benchmarkLinearCode := by
      rw [mem_linearCodeFinset, TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hPC]
      ext i; fin_cases i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkParityCheck_apply, mul_one]
      decide
    exact ⟨0, by decide, hseq0.symm ▸ hc0.symm ▸ hmem,
      fun q hq ↦ False.elim (Nat.not_lt_zero q.val hq), by rw [hseq0, hc0]⟩
  exact ⟨hBW, hbc0 _, hdp0, by rw [astarKey_emptyPrefix, hdp0], henum, hseq0, hdec⟩

end BenchmarkWitness

end Papers.arxiv_2607_28363
