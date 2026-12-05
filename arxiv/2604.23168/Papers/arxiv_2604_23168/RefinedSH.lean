module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Suzuki, Yutaro Yamaguchi, "Approximate
   Maintenance of Maximum Subarray Sum in the Sliding Window Model", arXiv:2604.23168,
   https://arxiv.org/abs/2604.23168. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2604_23168.DecayBounds
public import Papers.arxiv_2604_23168.Defs
public import Papers.arxiv_2604_23168.Kadane
public import Papers.arxiv_2604_23168.SmoothHistogram
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refined Smooth Histogram and Main Result (`thm:main`)

Formalization of the refined Smooth Histogram algorithm and its analysis (Sections 1.3, 4.3,
and 4.4) from Ryo Suzuki and Yutaro Yamaguchi, *Approximate Maintenance of Maximum Subarray Sum
in the Sliding Window Model* (`arXiv:2604.23168`).

## Main definitions

* `Papers.arxiv_2604_23168.refinedSHAlg`, `Papers.arxiv_2604_23168.refinedSHBoundedAlg`:
  the refined Smooth Histogram streaming algorithm checking both `f` and `Suf` when pruning
  (Section 4.4).
* `Papers.arxiv_2604_23168.refinedUpdateT`, `Papers.arxiv_2604_23168.refinedUpdateBoundedT`:
  `TimeM ℕ`-instrumented update steps.
* `Papers.arxiv_2604_23168.refinedSpaceBits`, `Papers.arxiv_2604_23168.refinedUpdateOps`:
  explicit non-asymptotic bit-space and per-update operation bounds.

## Main results

* `Papers.arxiv_2604_23168.pruning_stability` (`lem:pruning`, Section 4.3):
  if `f(B) ≥ (1 - ε) f(A)` and `Suf(B) ≥ (1 - ε) Suf(A)`, then `f(B ++ C) ≥ (1 - ε) f(A ++ C)`
  for any adjacent interval `C`.
* `Papers.arxiv_2604_23168.refinedSHAlg_approx`: one-sided `(1 - ε)`-approximation at every
  step for any `n ≥ 1` and `ε ≥ 0`.
* `Papers.arxiv_2604_23168.refinedSH_lemma` (Lemma 4.3, Section 4.4):
  for any `0 < ε < 1`, the literal refined Smooth Histogram algorithm maintains a
  `(1 ± ε)`-approximation in `O(ε⁻¹ (log n)^2)` bits of space (`SpaceLE`) and
  `O(ε⁻¹ log n)` operations per update (`TimeM ℕ`).
* `Papers.arxiv_2604_23168.main_theorem` (`thm:main`, Section 1.3) and
  `Papers.arxiv_2604_23168.main_theorem_uniform`:
  for any `ε > 0`, a `(1 ± ε)`-approximation of `maxSubarraySum` over sliding windows of size `n`
  using `O(ε⁻¹ (log n)^2)` bits of space and `O(ε⁻¹ log n)` operations per update (with both
  asymptotic `IsBigO` and uniform-in-`(ε, n)` explicit constants on `0 < ε ≤ 1, 2 ≤ n`).
-/

public section

namespace Papers.arxiv_2604_23168

open Cslib.Algorithms.Lean Filter

/-! ### Lemma 4.2 (`lem:pruning`): Stability under Dual Pruning -/

/-- **Lemma 4.2 (`lem:pruning`, Section 4.3)**:
if `0 ≤ ε`, `f(B) ≥ (1 - ε) f(A)`, and `Suf(B) ≥ (1 - ε) Suf(A)`, then for every adjacent
interval `C`, `f(B ++ C) ≥ (1 - ε) f(A ++ C)`. -/
theorem pruning_stability {ε : ℝ} (hε : 0 ≤ ε) {A B : List ℤ} (C : List ℤ)
    (hf : (1 - ε) * (maxSubarraySum A : ℝ) ≤ (maxSubarraySum B : ℝ))
    (hsuf : (1 - ε) * (maxSuffixSum A : ℝ) ≤ (maxSuffixSum B : ℝ)) :
    (1 - ε) * (maxSubarraySum (A ++ C) : ℝ) ≤ (maxSubarraySum (B ++ C) : ℝ) := by
  have hA := maxSubarraySum_append A C
  have hB := maxSubarraySum_append B C
  have hB_ge_B : (maxSubarraySum B : ℝ) ≤ (maxSubarraySum (B ++ C) : ℝ) := by
    exact_mod_cast (by rw [hB]; exact le_max_left _ _ :
      maxSubarraySum B ≤ maxSubarraySum (B ++ C))
  have hB_ge_C : (maxSubarraySum C : ℝ) ≤ (maxSubarraySum (B ++ C) : ℝ) := by
    exact_mod_cast (by rw [hB]; exact (le_max_left _ _).trans (le_max_right _ _) :
      maxSubarraySum C ≤ maxSubarraySum (B ++ C))
  have hB_ge_cross :
      (maxSuffixSum B : ℝ) + (maxPrefixSum C : ℝ) ≤ (maxSubarraySum (B ++ C) : ℝ) := by
    exact_mod_cast (by rw [hB]; exact (le_max_right _ _).trans (le_max_right _ _) :
      maxSuffixSum B + maxPrefixSum C ≤ maxSubarraySum (B ++ C))
  have hcases : maxSubarraySum (A ++ C) = maxSubarraySum A ∨
      maxSubarraySum (A ++ C) = maxSubarraySum C ∨
      maxSubarraySum (A ++ C) = maxSuffixSum A + maxPrefixSum C := by
    rw [hA]
    rcases max_choice (maxSubarraySum A)
        (max (maxSubarraySum C) (maxSuffixSum A + maxPrefixSum C)) with h1 | h1
    · exact Or.inl h1
    · rw [h1]
      rcases max_choice (maxSubarraySum C) (maxSuffixSum A + maxPrefixSum C) with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h2)
  rcases hcases with h1 | h2 | h3
  · -- Case 2: f(A ++ C) = f(A)
    rw [h1]
    exact hf.trans hB_ge_B
  · -- Case 1: f(A ++ C) = f(C)
    rw [h2]
    have hle : (1 - ε) * (maxSubarraySum C : ℝ) ≤ (maxSubarraySum C : ℝ) := by
      have := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) (maxSubarraySum C))
      linarith
    exact hle.trans hB_ge_C
  · -- Case 3: f(A ++ C) = Suf(A) + Pre(C)
    rw [h3, Nat.cast_add]
    have hpre_nn : 0 ≤ ε * (maxPrefixSum C : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
    have hstep : (1 - ε) * ((maxSuffixSum A : ℝ) + (maxPrefixSum C : ℝ)) ≤
        (maxSuffixSum B : ℝ) + (maxPrefixSum C : ℝ) := by linarith
    exact hstep.trans hB_ge_cross

/-! ### Refined Smooth Histogram Algorithm (Section 4.4) -/

/-- Dual pruning condition of Section 4.4: `next` can replace `cur` between `prev` and `next`
when both `f(next) ≥ (1 - ε) f(prev)` and `Suf(next) ≥ (1 - ε) Suf(prev)`. -/
def refinedPruneCond (ε : ℝ) (prev next : KadaneState) : Prop :=
  (1 - ε) * (prev.mss : ℝ) ≤ (next.mss : ℝ) ∧
    (1 - ε) * (prev.suf : ℝ) ≤ (next.suf : ℝ)

/-- Single-pass left-to-right dual pruning pass (Step 3 of Section 4.4). -/
noncomputable def refinedPruneAux (ε : ℝ) :
    SHInstance KadaneState → List (SHInstance KadaneState) → List (SHInstance KadaneState)
  | prev, [] => [prev]
  | prev, [last] => [prev, last]
  | prev, cur :: next :: rest =>
    by
      classical
      exact if refinedPruneCond ε prev.state next.state then
        refinedPruneAux ε prev (next :: rest)
      else
        prev :: refinedPruneAux ε cur (next :: rest)

/-- Dual pruning pass on a list of Kadane instances. -/
noncomputable def refinedPrune (ε : ℝ) :
    List (SHInstance KadaneState) → List (SHInstance KadaneState)
  | [] => []
  | a :: rest => refinedPruneAux ε a rest

/-- One-element update of the refined Smooth Histogram algorithm (Steps 1–4 of Section 4.4). -/
noncomputable def refinedUpdate (n : ℕ) (ε : ℝ)
    (L : List (SHInstance KadaneState)) (x : ℤ) : List (SHInstance KadaneState) :=
  let updated : List (SHInstance KadaneState) :=
    L.map fun inst ↦ { state := kadaneStep inst.state x, age := min (inst.age + 1) n }
  let withNew : List (SHInstance KadaneState) :=
    updated ++ [{ state := kadaneStep ⟨0, 0⟩ x, age := 0 }]
  shExpire n (refinedPrune ε withNew)

/-- The refined Smooth Histogram algorithm over `ℤ` as a deterministic
`Cslib.Streaming.Algorithm`. -/
noncomputable def refinedSHAlg (n : ℕ) (ε : ℝ) :
    Cslib.Streaming.Algorithm (List (SHInstance KadaneState)) ℤ ℕ where
  init := []
  update := refinedUpdate n ε
  output := shOutput n (fun st ↦ st.mss)

/-- The refined Smooth Histogram algorithm restricted to bounded integers `Set.Icc (-M : ℤ) M`. -/
noncomputable def refinedSHBoundedAlg (n M : ℕ) (ε : ℝ) :
    Cslib.Streaming.Algorithm (List (SHInstance KadaneState)) (Set.Icc (-(M : ℤ)) (M : ℤ)) ℕ where
  init := []
  update L x := refinedUpdate n ε L x.1
  output := shOutput n (fun st ↦ st.mss)

/-- State of `refinedSHBoundedAlg` equals the state of `refinedSHAlg` on the underlying `ℤ` list. -/
theorem refinedSHBoundedAlg_state (n M : ℕ) (ε : ℝ)
    (s : List (Set.Icc (-(M : ℤ)) (M : ℤ))) :
    (refinedSHBoundedAlg n M ε).state s = (refinedSHAlg n ε).state (s.map Subtype.val) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s x ih =>
    rw [List.map_append, List.map_singleton, Cslib.Streaming.Algorithm.state_append,
      Cslib.Streaming.Algorithm.state_append, ih]
    rfl

/-- Output of `refinedSHBoundedAlg` equals the output of `refinedSHAlg` on the underlying `ℤ`
list. -/
theorem refinedSHBoundedAlg_run (n M : ℕ) (ε : ℝ)
    (s : List (Set.Icc (-(M : ℤ)) (M : ℤ))) :
    (refinedSHBoundedAlg n M ε).run s = (refinedSHAlg n ε).run (s.map Subtype.val) := by
  rw [Cslib.Streaming.Algorithm.run, Cslib.Streaming.Algorithm.run, refinedSHBoundedAlg_state]
  rfl

/-- Initial state of `refinedSHBoundedAlg` is empty. -/
@[simp] theorem refinedSHBoundedAlg_state_nil (n M : ℕ) (ε : ℝ) :
    (refinedSHBoundedAlg n M ε).state [] = [] := by rfl

/-- Step recurrence for `refinedSHBoundedAlg.state`. -/
theorem refinedSHBoundedAlg_state_append_singleton (n M : ℕ) (ε : ℝ)
    (s : List (Set.Icc (-(M : ℤ)) (M : ℤ))) (x : Set.Icc (-(M : ℤ)) (M : ℤ)) :
    (refinedSHBoundedAlg n M ε).state (s ++ [x]) =
      refinedUpdate n ε ((refinedSHBoundedAlg n M ε).state s) x.1 := by
  rw [Cslib.Streaming.Algorithm.state_append]
  rfl

/-- Output projection of `refinedSHBoundedAlg`. -/
theorem refinedSHBoundedAlg_output_eq (n M : ℕ) (ε : ℝ)
    (s : List (Set.Icc (-(M : ℤ)) (M : ℤ))) :
    shOutput n (fun k ↦ k.mss) ((refinedSHBoundedAlg n M ε).state s) =
      (refinedSHAlg n ε).run (s.map Subtype.val) := by
  rw [← refinedSHBoundedAlg_run]
  rfl

/-! #### `TimeM ℕ`-Instrumented Refined Smooth Histogram Update -/

/-- `TimeM ℕ`-instrumented dual pruning pass (`1` tick per step). -/
noncomputable def refinedPruneAuxT (ε : ℝ) :
    SHInstance KadaneState → List (SHInstance KadaneState) →
      TimeM ℕ (List (SHInstance KadaneState))
  | prev, [] => do
    TimeM.tick 1
    return [prev]
  | prev, [last] => do
    TimeM.tick 1
    return [prev, last]
  | prev, cur :: next :: rest => do
    TimeM.tick 1
    by
      classical
      exact if refinedPruneCond ε prev.state next.state then
        refinedPruneAuxT ε prev (next :: rest)
      else do
        let tail ← refinedPruneAuxT ε cur (next :: rest)
        return prev :: tail

/-- `TimeM ℕ`-instrumented one-element update matching `refinedUpdate`. -/
noncomputable def refinedUpdateT (n : ℕ) (ε : ℝ)
    (L : List (SHInstance KadaneState)) (x : ℤ) : TimeM ℕ (List (SHInstance KadaneState)) := do
  let updated ← shUpdateAllT n kadaneStepT x L
  let fresh ← kadaneStepT ⟨0, 0⟩ x
  let withNew ← listAppendSingletonT ({ state := fresh, age := 0 } : SHInstance KadaneState) updated
  let pruned ← match withNew with
    | [] => pure []
    | a :: rest => refinedPruneAuxT ε a rest
  shExpireT n pruned

/-- `TimeM ℕ`-instrumented update for bounded integer inputs `Set.Icc (-M : ℤ) M`. -/
noncomputable def refinedUpdateBoundedT (n M : ℕ) (ε : ℝ)
    (L : List (SHInstance KadaneState)) (x : Set.Icc (-(M : ℤ)) (M : ℤ)) :
    TimeM ℕ (List (SHInstance KadaneState)) :=
  refinedUpdateT n ε L x.1

private theorem refinedPruneAuxT_ret (ε : ℝ) :
    ∀ (prev : SHInstance KadaneState) (tail : List (SHInstance KadaneState)),
      (refinedPruneAuxT ε prev tail).ret = refinedPruneAux ε prev tail
  | _, [] => rfl
  | _, [_] => rfl
  | prev, cur :: next :: rest => by
    unfold refinedPruneAuxT refinedPruneAux
    classical
    simp only [TimeM.ret_bind]
    split_ifs
    · exact refinedPruneAuxT_ret ε prev (next :: rest)
    · simp only [TimeM.ret_bind, TimeM.ret_pure, refinedPruneAuxT_ret ε cur (next :: rest)]

private theorem refinedPruneAuxT_time (ε : ℝ) :
    ∀ (prev : SHInstance KadaneState) (tail : List (SHInstance KadaneState)),
      (refinedPruneAuxT ε prev tail).time ≤ tail.length + 1
  | _, [] => by simp [refinedPruneAuxT]
  | _, [_] => by simp [refinedPruneAuxT]
  | prev, cur :: next :: rest => by
    unfold refinedPruneAuxT
    classical
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · have ih := refinedPruneAuxT_time ε prev (next :: rest)
      simp only [List.length_cons] at ih
      omega
    · have ih := refinedPruneAuxT_time ε cur (next :: rest)
      simp only [TimeM.time_bind, TimeM.time_pure, List.length_cons] at ih ⊢
      omega

private theorem refinedPruneAux_length_le (ε : ℝ) :
    ∀ (prev : SHInstance KadaneState) (tail : List (SHInstance KadaneState)),
      (refinedPruneAux ε prev tail).length ≤ tail.length + 1
  | _, [] => by simp [refinedPruneAux]
  | _, [_] => by simp [refinedPruneAux]
  | prev, cur :: next :: rest => by
    unfold refinedPruneAux
    classical
    split_ifs
    · have ih := refinedPruneAux_length_le ε prev (next :: rest)
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := refinedPruneAux_length_le ε cur (next :: rest)
      simp only [List.length_cons] at ih ⊢
      omega

/-- `refinedUpdateT` computes the exact same state as `refinedUpdate`. -/
theorem refinedUpdateT_ret (n : ℕ) (ε : ℝ)
    (L : List (SHInstance KadaneState)) (x : ℤ) :
    (refinedUpdateT n ε L x).ret = refinedUpdate n ε L x := by
  unfold refinedUpdateT refinedUpdate
  have hupd := shUpdateAllT_ret n kadaneAlg kadaneStepT kadaneStepT_ret x L
  simp only [kadaneAlg_update] at hupd
  simp only [TimeM.ret_bind, hupd, kadaneStepT_ret, listAppendSingletonT_ret]
  set withNew : List (SHInstance KadaneState) :=
    (L.map fun inst ↦ { state := kadaneStep inst.state x, age := min (inst.age + 1) n }) ++
      [{ state := kadaneStep ⟨0, 0⟩ x, age := 0 }]
  cases withNew with
  | nil => simp [refinedPrune, shExpireT_ret]
  | cons a rest => simp [refinedPrune, refinedPruneAuxT_ret, shExpireT_ret]

/-- Per-update operation bound for `refinedUpdateT`: at most `5 * (L.length + 1) + 1` operations. -/
theorem refinedUpdateT_time_le (n : ℕ) (ε : ℝ)
    (L : List (SHInstance KadaneState)) (x : ℤ) :
    (refinedUpdateT n ε L x).time ≤ 5 * (L.length + 1) + 1 := by
  unfold refinedUpdateT
  have hupd := shUpdateAllT_ret n kadaneAlg kadaneStepT kadaneStepT_ret x L
  simp only [kadaneAlg_update] at hupd
  simp only [TimeM.time_bind, hupd, kadaneStepT_ret, kadaneStepT_time,
    listAppendSingletonT_ret]
  have ht1 : (shUpdateAllT n kadaneStepT x L).time ≤ L.length * (1 + 1) :=
    shUpdateAllT_time n kadaneStepT (fun st y ↦ by rw [kadaneStepT_time]) x L
  let upd : List (SHInstance KadaneState) :=
    L.map fun inst ↦ { state := kadaneStep inst.state x, age := min (inst.age + 1) n }
  have ht3 := listAppendSingletonT_time
    ({ state := kadaneStep ⟨0, 0⟩ x, age := 0 } : SHInstance KadaneState) upd
  have hupd_len : upd.length = L.length := List.length_map _
  rw [hupd_len] at ht3
  set withNew : List (SHInstance KadaneState) :=
    upd ++ [{ state := kadaneStep ⟨0, 0⟩ x, age := 0 }]
  have hlen_wn : withNew.length = L.length + 1 := by simp [withNew, hupd_len]
  cases hwn : withNew with
  | nil =>
    rw [hwn] at hlen_wn
    simp at hlen_wn
  | cons a rest =>
    rw [hwn] at hlen_wn
    simp only [List.length_cons] at hlen_wn
    have ht4 := refinedPruneAuxT_time ε a rest
    have hpr_ret := refinedPruneAuxT_ret ε a rest
    have hpr_len := refinedPruneAux_length_le ε a rest
    have ht5 := shExpireT_time n (refinedPruneAuxT ε a rest).ret
    simp only [TimeM.time_bind]
    rw [hpr_ret] at ht5 ⊢
    dsimp only [upd] at ht3
    omega

/-- `refinedUpdateBoundedT` computes the exact same state as `refinedUpdate`. -/
theorem refinedUpdateBoundedT_ret (n M : ℕ) (ε : ℝ)
    (L : List (SHInstance KadaneState)) (x : Set.Icc (-(M : ℤ)) (M : ℤ)) :
    (refinedUpdateBoundedT n M ε L x).ret = refinedUpdate n ε L x.1 :=
  refinedUpdateT_ret n ε L x.1

/-- Per-update operation bound for `refinedUpdateBoundedT`. -/
theorem refinedUpdateBoundedT_time_le (n M : ℕ) (ε : ℝ)
    (L : List (SHInstance KadaneState)) (x : Set.Icc (-(M : ℤ)) (M : ℤ)) :
    (refinedUpdateBoundedT n M ε L x).time ≤ 5 * (L.length + 1) + 1 :=
  refinedUpdateT_time_le n ε L x.1

/-! #### Ghost-Index Invariant and Correctness of Refined Smooth Histogram -/

private noncomputable def refinedPruneGhost (ε : ℝ) :
    (ℕ × SHInstance KadaneState) → List (ℕ × SHInstance KadaneState) →
      List (ℕ × SHInstance KadaneState)
  | prev, [] => [prev]
  | prev, [last] => [prev, last]
  | prev, cur :: next :: rest =>
    by
      classical
      exact if refinedPruneCond ε prev.2.state next.2.state then
        refinedPruneGhost ε prev (next :: rest)
      else
        prev :: refinedPruneGhost ε cur (next :: rest)

private theorem refinedPruneGhost_map_snd (ε : ℝ) :
    ∀ (prev : ℕ × SHInstance KadaneState) (tail : List (ℕ × SHInstance KadaneState)),
      (refinedPruneGhost ε prev tail).map Prod.snd =
        refinedPruneAux ε prev.2 (tail.map Prod.snd)
  | _, [] => rfl
  | _, [_] => rfl
  | prev, cur :: next :: rest => by
    simp only [List.map_cons]
    unfold refinedPruneGhost refinedPruneAux
    classical
    split_ifs
    · simpa only [List.map_cons] using refinedPruneGhost_map_snd ε prev (next :: rest)
    · simpa only [List.map_cons] using
        congrArg (prev.2 :: ·) (refinedPruneGhost_map_snd ε cur (next :: rest))

private theorem refinedPruneGhost_ne_nil (ε : ℝ) :
    ∀ (prev : ℕ × SHInstance KadaneState) (tail : List (ℕ × SHInstance KadaneState)),
      refinedPruneGhost ε prev tail ≠ []
  | _, [] => by simp [refinedPruneGhost]
  | _, [_] => by simp [refinedPruneGhost]
  | prev, cur :: next :: rest => by
    unfold refinedPruneGhost
    classical
    split_ifs
    · exact refinedPruneGhost_ne_nil ε prev (next :: rest)
    · exact List.cons_ne_nil _ _

private theorem refinedPruneGhost_head (ε : ℝ) :
    ∀ (prev : ℕ × SHInstance KadaneState) (tail : List (ℕ × SHInstance KadaneState)),
      (refinedPruneGhost ε prev tail).head (refinedPruneGhost_ne_nil ε prev tail) = prev
  | _, [] => by simp [refinedPruneGhost]
  | _, [_] => by simp [refinedPruneGhost]
  | prev, cur :: next :: rest => by
    unfold refinedPruneGhost
    classical
    split_ifs
    · exact refinedPruneGhost_head ε prev (next :: rest)
    · rfl

private theorem refinedPruneGhost_getLast (ε : ℝ) :
    ∀ (prev : ℕ × SHInstance KadaneState) (tail : List (ℕ × SHInstance KadaneState)),
      (refinedPruneGhost ε prev tail).getLast (refinedPruneGhost_ne_nil ε prev tail) =
        (prev :: tail).getLast (List.cons_ne_nil prev tail)
  | _, [] => by simp [refinedPruneGhost]
  | _, [_] => by simp [refinedPruneGhost]
  | prev, cur :: next :: rest => by
    unfold refinedPruneGhost
    classical
    split_ifs
    · simpa using refinedPruneGhost_getLast ε prev (next :: rest)
    · have ih := refinedPruneGhost_getLast ε cur (next :: rest)
      rw [List.getLast_cons (refinedPruneGhost_ne_nil ε cur (next :: rest)), ih]
      simp

private theorem refinedPruneGhost_sublist (ε : ℝ) :
    ∀ (prev : ℕ × SHInstance KadaneState) (tail : List (ℕ × SHInstance KadaneState)),
      List.Sublist (refinedPruneGhost ε prev tail) (prev :: tail)
  | _, [] => List.Sublist.refl _
  | _, [_] => List.Sublist.refl _
  | prev, cur :: next :: rest => by
    unfold refinedPruneGhost
    classical
    split_ifs
    · exact (refinedPruneGhost_sublist ε prev (next :: rest)).trans
        (List.Sublist.cons_cons prev (List.Sublist.cons cur (List.Sublist.refl _)))
    · exact List.Sublist.cons_cons prev (refinedPruneGhost_sublist ε cur (next :: rest))

private theorem refinedPruneGhost_isChain_of_sublist (ε : ℝ)
    (G2 : List (ℕ × SHInstance KadaneState))
    (R : (ℕ × SHInstance KadaneState) → (ℕ × SHInstance KadaneState) → Prop)
    (hclose : ∀ a b, a ∈ G2 → b ∈ G2 → a.1 < b.1 →
      refinedPruneCond ε a.2.state b.2.state → R a b) :
    ∀ (prev : ℕ × SHInstance KadaneState) (tail : List (ℕ × SHInstance KadaneState)),
      List.Sublist (prev :: tail) G2 →
      (prev :: tail).Pairwise (fun a b ↦ a.1 < b.1) →
      (prev :: tail).IsChain R →
      (refinedPruneGhost ε prev tail).IsChain R
  | _, [], _, _, hc => hc
  | _, [_], _, _, hc => hc
  | prev, cur :: next :: rest, hsub, hp, hc => by
    unfold refinedPruneGhost
    classical
    split_ifs with hcond
    · have hstep : List.Sublist (prev :: next :: rest) (prev :: cur :: next :: rest) :=
        List.Sublist.cons_cons prev (List.Sublist.cons cur (List.Sublist.refl _))
      have hc' : (prev :: next :: rest).IsChain R :=
        List.isChain_cons_cons.mpr
          ⟨hclose prev next (hsub.subset (by simp)) (hsub.subset (by simp))
              (List.rel_of_pairwise_cons hp (by simp)) hcond,
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).2⟩
      exact refinedPruneGhost_isChain_of_sublist ε G2 R hclose prev (next :: rest)
        (hstep.trans hsub) (hp.sublist hstep) hc'
    · have hsub' : List.Sublist (cur :: next :: rest) G2 :=
        (List.Sublist.cons prev (List.Sublist.refl _)).trans hsub
      have hc_tail := refinedPruneGhost_isChain_of_sublist ε G2 R hclose cur (next :: rest)
        hsub' (List.Pairwise.of_cons hp) (List.isChain_cons_cons.mp hc).2
      have hhd := refinedPruneGhost_head ε cur (next :: rest)
      cases hres : refinedPruneGhost ε cur (next :: rest) with
      | nil => exact absurd hres (refinedPruneGhost_ne_nil _ _ _)
      | cons u us =>
        simp only [hres, List.head_cons] at hhd
        rw [hres] at hc_tail
        subst hhd
        exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hc).1, hc_tail⟩

private theorem refinedPruneGhost_step_two_decay (ε : ℝ) :
    ∀ (prev : ℕ × SHInstance KadaneState) (tail : List (ℕ × SHInstance KadaneState)),
      (prev :: tail).Pairwise
        (fun a b ↦ b.2.state.mss ≤ a.2.state.mss ∧ b.2.state.suf ≤ a.2.state.suf) →
      ∀ i (hi : i + 2 < (refinedPruneGhost ε prev tail).length),
        (((refinedPruneGhost ε prev tail)[i + 2]).2.state.mss : ℝ) <
            (1 - ε) * (((refinedPruneGhost ε prev tail)[i]).2.state.mss : ℝ) ∨
          (((refinedPruneGhost ε prev tail)[i + 2]).2.state.suf : ℝ) <
            (1 - ε) * (((refinedPruneGhost ε prev tail)[i]).2.state.suf : ℝ)
  | _, [], _, i, hi => by simp [refinedPruneGhost] at hi
  | _, [_], _, i, hi => by simp [refinedPruneGhost] at hi
  | prev, cur :: next :: rest, hpair, i, hi => by
    unfold refinedPruneGhost at hi ⊢
    classical
    split_ifs at hi ⊢ with hcond
    · have hsub : List.Sublist (prev :: next :: rest) (prev :: cur :: next :: rest) :=
        List.Sublist.cons_cons prev (List.Sublist.cons cur (List.Sublist.refl _))
      exact refinedPruneGhost_step_two_decay ε prev (next :: rest) (hpair.sublist hsub) i hi
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ]
        have hlen_r : 1 < (refinedPruneGhost ε cur (next :: rest)).length := by
          simp only [List.length_cons] at hi; omega
        have hsub := refinedPruneGhost_sublist ε cur (next :: rest)
        have hhd := refinedPruneGhost_head ε cur (next :: rest)
        obtain ⟨hd, tl, hres⟩ :=
          List.exists_cons_of_ne_nil (refinedPruneGhost_ne_nil ε cur (next :: rest))
        have hhd_eq : hd = cur := by
          have h1 := hhd
          simp only [hres, List.head_cons] at h1
          exact h1
        rw [hhd_eq] at hres
        have htl_pos : 0 < tl.length := by rw [hres, List.length_cons] at hlen_r; omega
        have htl_sub : List.Sublist tl (next :: rest) := by
          rw [hres] at hsub
          exact List.cons_sublist_cons.mp hsub
        have hmem : tl[0]'htl_pos ∈ next :: rest := htl_sub.subset (List.getElem_mem htl_pos)
        have hle : (tl[0]'htl_pos).2.state.mss ≤ next.2.state.mss ∧
            (tl[0]'htl_pos).2.state.suf ≤ next.2.state.suf := by
          rcases List.mem_cons.mp hmem with heq | hmem'
          · rw [heq]; exact ⟨le_rfl, le_rfl⟩
          · exact List.rel_of_pairwise_cons
              (List.Pairwise.of_cons (List.Pairwise.of_cons hpair)) hmem'
        have hget : (refinedPruneGhost ε cur (next :: rest))[1]'hlen_r = tl[0]'htl_pos := by
          simp [hres]
        rw [hget]
        unfold refinedPruneCond at hcond
        rw [not_and_or, not_le, not_le] at hcond
        rcases hcond with h1 | h2
        · left
          exact lt_of_le_of_lt (by exact_mod_cast hle.1) h1
        · right
          exact lt_of_le_of_lt (by exact_mod_cast hle.2) h2
      | succ k =>
        simp only [List.length_cons] at hi
        exact refinedPruneGhost_step_two_decay ε cur (next :: rest)
          (List.Pairwise.of_cons hpair) k (by omega)

private def refExpireGhost (n : ℕ) :
    List (ℕ × SHInstance KadaneState) → List (ℕ × SHInstance KadaneState)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if n ≤ b.2.age then refExpireGhost n (b :: rest) else a :: b :: rest

private theorem refExpireGhost_map_snd (n : ℕ) :
    ∀ G : List (ℕ × SHInstance KadaneState),
      (refExpireGhost n G).map Prod.snd = shExpire n (G.map Prod.snd)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [List.map_cons]
    unfold refExpireGhost shExpire
    split_ifs
    · simpa only [List.map_cons] using refExpireGhost_map_snd n (b :: rest)
    · simp only [List.map_cons]

private theorem refExpireGhost_suffix (n : ℕ) :
    ∀ G : List (ℕ × SHInstance KadaneState), refExpireGhost n G <:+ G
  | [] => List.suffix_refl _
  | [_] => List.suffix_refl _
  | a :: b :: rest => by
    unfold refExpireGhost
    split_ifs
    · exact (refExpireGhost_suffix n (b :: rest)).trans (List.suffix_cons a _)
    · exact List.suffix_refl _

private theorem refExpireGhost_ne_nil (n : ℕ) :
    ∀ {G : List (ℕ × SHInstance KadaneState)}, G ≠ [] → refExpireGhost n G ≠ []
  | [], h => absurd rfl h
  | [_], _ => List.cons_ne_nil _ _
  | a :: b :: rest, _ => by
    unfold refExpireGhost
    split_ifs
    · exact refExpireGhost_ne_nil n (List.cons_ne_nil b rest)
    · exact List.cons_ne_nil _ _

private theorem refExpireGhost_getLast (n : ℕ) :
    ∀ {G : List (ℕ × SHInstance KadaneState)} (hne : G ≠ []),
      (refExpireGhost n G).getLast (refExpireGhost_ne_nil n hne) = G.getLast hne
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: rest, _ => by
    unfold refExpireGhost
    split_ifs
    · exact (refExpireGhost_getLast n (List.cons_ne_nil b rest)).trans
        (List.getLast_cons (List.cons_ne_nil b rest)).symm
    · rfl

private theorem refExpireGhost_second_active (n : ℕ) :
    ∀ {G : List (ℕ × SHInstance KadaneState)} (h : 1 < (refExpireGhost n G).length),
      ((refExpireGhost n G)[1]).2.age < n
  | [], h => by simp [refExpireGhost] at h
  | [_], h => by simp [refExpireGhost] at h
  | a :: b :: rest, h => by
    unfold refExpireGhost at h ⊢
    split_ifs at h ⊢ with hge
    · exact refExpireGhost_second_active n h
    · simpa using Nat.lt_of_not_le hge

private theorem refExpireGhost_head_eq_of_lt (n : ℕ) :
    ∀ {G : List (ℕ × SHInstance KadaneState)},
      (∀ p ∈ G, p.2.age < n) → refExpireGhost n G = G
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hall => by
    unfold refExpireGhost
    have hb : b.2.age < n := hall b (by simp)
    simp [not_le.mpr hb]

private theorem refExpireGhost_head_expired (n : ℕ) :
    ∀ {G : List (ℕ × SHInstance KadaneState)} (hne : G ≠ []),
      n ≤ (G.head hne).2.age →
      n ≤ ((refExpireGhost n G).head (refExpireGhost_ne_nil n hne)).2.age
  | [], h, _ => absurd rfl h
  | [_], _, h => h
  | a :: b :: rest, _, h => by
    unfold refExpireGhost
    split_ifs with hge
    · exact refExpireGhost_head_expired n (List.cons_ne_nil b rest) hge
    · exact h

private def refinedAdjRel (ε : ℝ) (s : List ℤ) (d₁ d₂ : ℕ) : Prop :=
  d₂ = d₁ + 1 ∨
    ∃ k, d₂ < k ∧ k ≤ s.length ∧
      (1 - ε) * (maxSubarraySum ((s.take k).drop d₁) : ℝ) ≤
        (maxSubarraySum ((s.take k).drop d₂) : ℝ) ∧
      (1 - ε) * (maxSuffixSum ((s.take k).drop d₁) : ℝ) ≤
        (maxSuffixSum ((s.take k).drop d₂) : ℝ)

private theorem refinedAdjRel_append_singleton {ε : ℝ} {s : List ℤ} {x : ℤ} {d₁ d₂ : ℕ}
    (h : refinedAdjRel ε s d₁ d₂) : refinedAdjRel ε (s ++ [x]) d₁ d₂ := by
  rcases h with h1 | ⟨k, hk1, hk2, hbound1, hbound2⟩
  · exact Or.inl h1
  · refine Or.inr ⟨k, hk1, by rw [List.length_append]; omega, ?_, ?_⟩
    · rwa [List.take_append_of_le_length hk2]
    · rwa [List.take_append_of_le_length hk2]

private structure RefinedGhostInv (n : ℕ) (ε : ℝ) (s : List ℤ)
    (G : List (ℕ × SHInstance KadaneState)) : Prop where
  ne_nil : G ≠ []
  pairwise_lt : G.Pairwise (fun a b ↦ a.1 < b.1)
  last_eq : (G.getLast ne_nil).1 = s.length - 1
  elem_ok : ∀ p ∈ G, p.1 < s.length ∧
    p.2.state = ⟨maxSuffixSum (s.drop p.1), maxSubarraySum (s.drop p.1)⟩ ∧
    p.2.age = min (s.length - 1 - p.1) n
  head_small : s.length ≤ n → (G.head ne_nil).1 = 0
  head_expired : n < s.length →
    (G.head ne_nil).1 < s.length - n ∧
      ∃ h1 : 1 < G.length, s.length - n ≤ (G[1]).1
  adj_chain : G.IsChain (fun a b ↦ refinedAdjRel ε s a.1 b.1)
  step_two_decay : ∀ i (hi : i + 2 < G.length),
    (maxSubarraySum (s.drop (G[i + 2]).1) : ℝ) <
        (1 - ε) * (maxSubarraySum (s.drop (G[i]).1) : ℝ) ∨
      (maxSuffixSum (s.drop (G[i + 2]).1) : ℝ) <
        (1 - ε) * (maxSuffixSum (s.drop (G[i]).1) : ℝ)

private theorem refinedSHAlg_ghost_invariant {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    ∀ s : List ℤ, s ≠ [] →
      ∃ G : List (ℕ × SHInstance KadaneState),
        G.map Prod.snd = (refinedSHAlg n ε).state s ∧ RefinedGhostInv n ε s G := by
  intro s hs
  induction s using List.reverseRecOn with
  | nil => exact absurd rfl hs
  | append_singleton s x ih =>
    by_cases hs0 : s = []
    · subst hs0
      refine ⟨[(0, { state := kadaneStep ⟨0, 0⟩ x, age := 0 })], ?_, ?_⟩
      · simp [Cslib.Streaming.Algorithm.state, refinedSHAlg, refinedUpdate,
          refinedPrune, refinedPruneAux]
      · refine ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          refine ⟨by simp, ?_, by simp⟩
          rw [kadaneStep_zero]
          simp
        · intro _; rfl
        · intro hgt; simp at hgt; omega
        · exact List.isChain_singleton _
        · intro i hi; simp at hi
    · obtain ⟨G, hG_map, hInv⟩ := ih hs0
      have hs_pos : 0 < s.length := List.length_pos_of_ne_nil hs0
      set s' := s ++ [x]
      have hs'_len : s'.length = s.length + 1 := by simp [s']
      set G1 : List (ℕ × SHInstance KadaneState) :=
        G.map fun p ↦ (p.1, { state := kadaneStep p.2.state x, age := min (p.2.age + 1) n })
      set G2 : List (ℕ × SHInstance KadaneState) :=
        G1 ++ [(s.length, { state := kadaneStep ⟨0, 0⟩ x, age := 0 })]
      have hG2_map : G2.map Prod.snd =
          ((refinedSHAlg n ε).state s).map (fun inst ↦
            ({ state := kadaneStep inst.state x, age := min (inst.age + 1) n } :
              SHInstance KadaneState)) ++
            [{ state := kadaneStep ⟨0, 0⟩ x, age := 0 }] := by
        rw [← hG_map]
        simp [G2, G1, List.map_map, Function.comp_def]
      have hG2_ne : G2 ≠ [] := by simp [G2]
      have hG2_elem : ∀ p ∈ G2, p.1 < s'.length ∧
          p.2.state = ⟨maxSuffixSum (s'.drop p.1), maxSubarraySum (s'.drop p.1)⟩ ∧
          p.2.age = min (s'.length - 1 - p.1) n := by
        intro p hp
        simp only [G2, G1, List.mem_append, List.mem_map, List.mem_singleton] at hp
        rcases hp with ⟨q, hqG, rfl⟩ | rfl
        · obtain ⟨hq_lt, hq_st, hq_age⟩ := hInv.elem_ok q hqG
          refine ⟨by omega, ?_, ?_⟩
          · dsimp only
            rw [hq_st, List.drop_append, Nat.sub_eq_zero_of_le (le_of_lt hq_lt), List.drop_zero]
            ext
            · rw [kadaneStep_suf, maxSuffixSum_append_singleton]
            · rw [kadaneStep_mss, maxSubarraySum_append_singleton, maxSuffixSum_append_singleton]
          · dsimp only; rw [hq_age]; omega
        · refine ⟨by omega, ?_, ?_⟩
          · dsimp only
            rw [List.drop_append, List.drop_eq_nil_of_le le_rfl, Nat.sub_self, List.drop_zero,
              List.nil_append, kadaneStep_zero]
            simp
          · simp [s']
      have hG2_pair_lt : G2.Pairwise (fun a b ↦ a.1 < b.1) := by
        rw [List.pairwise_append]
        refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
        · exact List.pairwise_map.mpr (hInv.pairwise_lt.imp fun h ↦ h)
        · intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          obtain ⟨q, hqG, rfl⟩ := List.mem_map.mp ha
          exact (hInv.elem_ok q hqG).1
      have hG2_pair_val : G2.Pairwise
          (fun a b ↦ b.2.state.mss ≤ a.2.state.mss ∧ b.2.state.suf ≤ a.2.state.suf) := by
        refine hG2_pair_lt.imp_of_mem fun {a b} ha hb hlt ↦ ?_
        have ha_st := (hG2_elem a ha).2.1
        have hb_st := (hG2_elem b hb).2.1
        have hsuf : s'.drop b.1 <:+ s'.drop a.1 := by
          have hsplit : (s'.drop a.1).drop (b.1 - a.1) = s'.drop b.1 := by
            rw [List.drop_drop]; congr 1; omega
          rw [← hsplit]; exact List.drop_suffix _ _
        rw [ha_st, hb_st]
        exact ⟨maxSubarraySum_mono_suffix hsuf, maxSuffixSum_mono_suffix hsuf⟩
      have hG1_ne : G1 ≠ [] := by simp [G1, hInv.ne_nil]
      have hG2_chain : G2.IsChain (fun a b ↦ refinedAdjRel ε s' a.1 b.1) := by
        have hG1_chain : G1.IsChain (fun a b ↦ refinedAdjRel ε s' a.1 b.1) := by
          rw [List.isChain_map]
          exact hInv.adj_chain.imp (fun _ _ h ↦ refinedAdjRel_append_singleton h)
        have hG1_last : (G1.getLast hG1_ne).1 = s.length - 1 := by
          rw [List.getLast_map hG1_ne]
          exact hInv.last_eq
        refine List.isChain_append.mpr ⟨hG1_chain, List.isChain_singleton _, ?_⟩
        intro a ha b hb
        simp only [List.getLast?_eq_some_getLast hG1_ne, Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst ha hb
        exact Or.inl (by dsimp only; omega)
      cases hG2_cons : G2 with
      | nil => exact absurd hG2_cons hG2_ne
      | cons hd tl =>
        set G3 := refinedPruneGhost ε hd tl
        set G4 := refExpireGhost n G3
        have hG3_sub : List.Sublist G3 G2 := by rw [hG2_cons]; exact refinedPruneGhost_sublist _ _ _
        have hG4_suf : G4 <:+ G3 := refExpireGhost_suffix n G3
        have hG4_sub : List.Sublist G4 G2 := hG4_suf.sublist.trans hG3_sub
        have hG3_ne : G3 ≠ [] := refinedPruneGhost_ne_nil _ _ _
        have hG4_ne : G4 ≠ [] := refExpireGhost_ne_nil n hG3_ne
        refine ⟨G4, ?_, ?_⟩
        · rw [Cslib.Streaming.Algorithm.state_append]
          change G4.map Prod.snd = refinedUpdate n ε ((refinedSHAlg n ε).state s) x
          unfold refinedUpdate
          dsimp only
          rw [← hG2_map, hG2_cons, List.map_cons, refinedPrune]
          rw [← refinedPruneGhost_map_snd, ← refExpireGhost_map_snd]
        · have hG4_elem : ∀ p ∈ G4, p.1 < s'.length ∧
              p.2.state = ⟨maxSuffixSum (s'.drop p.1), maxSubarraySum (s'.drop p.1)⟩ ∧
              p.2.age = min (s'.length - 1 - p.1) n :=
            fun p hp ↦ hG2_elem p (hG4_sub.subset hp)
          have hG3_last : (G3.getLast hG3_ne).1 = s'.length - 1 := by
            have h1 := refinedPruneGhost_getLast ε hd tl
            have h2 : (hd :: tl).getLast (List.cons_ne_nil hd tl) = G2.getLast hG2_ne := by
              simp [hG2_cons]
            rw [h1, h2]
            simp [G2, s']
          have hG4_last : (G4.getLast hG4_ne).1 = s'.length - 1 := by
            rw [refExpireGhost_getLast n hG3_ne, hG3_last]
          have hG2_head : hd.1 = (G.head hInv.ne_nil).1 := by
            have h1 : G2.head hG2_ne = G1.head hG1_ne := List.head_append_of_ne_nil hG1_ne
            rw [List.head_map] at h1
            have h2 : G2.head hG2_ne = hd := by simp [hG2_cons]
            rw [← h2, h1]
          have hG3_head : (G3.head hG3_ne).1 = (G.head hInv.ne_nil).1 := by
            rw [refinedPruneGhost_head, hG2_head]
          have hG3_chain : G3.IsChain (fun a b ↦ refinedAdjRel ε s' a.1 b.1) := by
            refine refinedPruneGhost_isChain_of_sublist ε G2
              (fun a b ↦ refinedAdjRel ε s' a.1 b.1) ?_ hd tl (by rw [← hG2_cons])
              (by rwa [← hG2_cons]) (by rwa [← hG2_cons])
            intro a b ha hb _ hcond
            refine Or.inr ⟨s'.length, (hG2_elem b hb).1, le_rfl, ?_, ?_⟩
            · rw [List.take_length]
              have h1 := hcond.1
              rw [(hG2_elem a ha).2.1, (hG2_elem b hb).2.1] at h1
              exact h1
            · rw [List.take_length]
              have h2 := hcond.2
              rw [(hG2_elem a ha).2.1, (hG2_elem b hb).2.1] at h2
              exact h2
          have hG4_chain : G4.IsChain (fun a b ↦ refinedAdjRel ε s' a.1 b.1) := by
            obtain ⟨P, hP⟩ := hG4_suf
            rw [← hP] at hG3_chain
            exact (List.isChain_append.mp hG3_chain).2.1
          have hG3_decay : ∀ i (hi : i + 2 < G3.length),
              (maxSubarraySum (s'.drop (G3[i + 2]).1) : ℝ) <
                  (1 - ε) * (maxSubarraySum (s'.drop (G3[i]).1) : ℝ) ∨
                (maxSuffixSum (s'.drop (G3[i + 2]).1) : ℝ) <
                  (1 - ε) * (maxSuffixSum (s'.drop (G3[i]).1) : ℝ) := by
            intro i hi
            have hdec := refinedPruneGhost_step_two_decay ε hd tl (by rwa [← hG2_cons]) i hi
            have h1 := (hG2_elem (G3[i + 2]) (hG3_sub.subset (List.getElem_mem hi))).2.1
            have h2 := (hG2_elem (G3[i]) (hG3_sub.subset (List.getElem_mem (by omega)))).2.1
            rwa [h1, h2] at hdec
          have hG4_decay : ∀ i (hi : i + 2 < G4.length),
              (maxSubarraySum (s'.drop (G4[i + 2]).1) : ℝ) <
                  (1 - ε) * (maxSubarraySum (s'.drop (G4[i]).1) : ℝ) ∨
                (maxSuffixSum (s'.drop (G4[i + 2]).1) : ℝ) <
                  (1 - ε) * (maxSuffixSum (s'.drop (G4[i]).1) : ℝ) := by
            obtain ⟨P, hP⟩ := hG4_suf
            intro i hi
            have hlen3 : P.length + G4.length = G3.length := by rw [← hP, List.length_append]
            have hdec := hG3_decay (P.length + i) (by omega)
            have hg1 : G3[P.length + i + 2]'(by omega) = G4[i + 2] := by
              have hidx : P.length + i + 2 = P.length + (i + 2) := by omega
              simp only [← hP, hidx, List.getElem_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left]
            have hg2 : G3[P.length + i]'(by omega) = G4[i]'(by omega) := by
              simp only [← hP, List.getElem_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left]
            rwa [hg1, hg2] at hdec
          refine ⟨hG4_ne, hG2_pair_lt.sublist hG4_sub, hG4_last, hG4_elem, ?_, ?_,
            hG4_chain, hG4_decay⟩
          · intro hle
            have hall_lt : ∀ p ∈ G3, p.2.age < n := by
              intro p hp
              rw [(hG2_elem p (hG3_sub.subset hp)).2.2]
              omega
            have hG4_eq : G4 = G3 := refExpireGhost_head_eq_of_lt n hall_lt
            have hhd_eq : (G4.head hG4_ne).1 = (G3.head hG3_ne).1 := by simp [hG4_eq]
            rw [hhd_eq, hG3_head]
            exact hInv.head_small (by omega)
          · intro hgt
            have hG3_hd_age : n ≤ (G3.head hG3_ne).2.age := by
              rw [(hG2_elem (G3.head hG3_ne) (hG3_sub.subset (List.head_mem hG3_ne))).2.2, hG3_head]
              by_cases hsn : s.length ≤ n
              · rw [hInv.head_small hsn]; omega
              · have hlt := (hInv.head_expired (by omega)).1; omega
            have hG4_hd_age : n ≤ (G4.head hG4_ne).2.age :=
              refExpireGhost_head_expired n hG3_ne hG3_hd_age
            have hG4_hd_lt : (G4.head hG4_ne).1 < s'.length - n := by
              rw [(hG4_elem (G4.head hG4_ne) (List.head_mem hG4_ne)).2.2] at hG4_hd_age
              omega
            have hG4_len : 1 < G4.length := by
              by_contra hlen1
              have hlen_eq : G4.length = 1 := by
                have hpos := List.length_pos_of_ne_nil hG4_ne; omega
              have hhd_last : G4.head hG4_ne = G4.getLast hG4_ne := by
                obtain ⟨a, hG4_eq⟩ := List.length_eq_one_iff.mp hlen_eq
                simp [hG4_eq]
              have h1 := congrArg Prod.fst hhd_last
              rw [hG4_last] at h1
              omega
            have hG4_snd_age : (G4[1]'hG4_len).2.age < n :=
              refExpireGhost_second_active n hG4_len
            have hG4_snd_ge : s'.length - n ≤ (G4[1]'hG4_len).1 := by
              rw [(hG4_elem (G4[1]'hG4_len) (List.getElem_mem hG4_len)).2.2] at hG4_snd_age
              omega
            exact ⟨hG4_hd_lt, hG4_len, hG4_snd_ge⟩

/-- Core correctness theorem for the refined Smooth Histogram algorithm (Section 4.4):
for every `n ≥ 1`, `ε ≥ 0`, and integer stream `s`,
`(1 - ε) f(W_t) ≤ (refinedSHAlg n ε).run s ≤ f(W_t)`. -/
theorem refinedSHAlg_approx {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (s : List ℤ) :
    (1 - ε) * (maxSubarraySum (activeWindow n s) : ℝ) ≤ ((refinedSHAlg n ε).run s : ℝ) ∧
      ((refinedSHAlg n ε).run s : ℝ) ≤ (maxSubarraySum (activeWindow n s) : ℝ) := by
  by_cases hs : s = []
  · subst hs
    simp [Cslib.Streaming.Algorithm.run, Cslib.Streaming.Algorithm.state, refinedSHAlg]
  · obtain ⟨G, hG_map, hInv⟩ := refinedSHAlg_ghost_invariant hn ε s hs
    have hrun : (refinedSHAlg n ε).run s =
        shOutput n (fun st ↦ st.mss) (G.map Prod.snd) := by
      rw [Cslib.Streaming.Algorithm.run, ← hG_map]; rfl
    rw [hrun]
    by_cases hsn : s.length ≤ n
    · have hhd0 := hInv.head_small hsn
      have hhd_age : (G.head hInv.ne_nil).2.age < n := by
        rw [(hInv.elem_ok _ (List.head_mem hInv.ne_nil)).2.2, hhd0]; omega
      have hout : shOutput n (fun st ↦ st.mss) (G.map Prod.snd) =
          maxSubarraySum (activeWindow n s) := by
        cases G with
        | nil => exact absurd rfl hInv.ne_nil
        | cons a tl =>
          simp only [List.head_cons] at hhd0 hhd_age
          have hast := (hInv.elem_ok a (by simp)).2.1
          cases tl with
          | nil =>
            simp only [List.map_cons, List.map_nil, shOutput_singleton]
            rw [hast, hhd0, List.drop_zero, activeWindow_eq_self hsn]
          | cons b tl' =>
            simp only [List.map_cons, shOutput_cons_cons, hhd_age, ↓reduceIte]
            rw [hast, hhd0, List.drop_zero, activeWindow_eq_self hsn]
      rw [hout]
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (maxSubarraySum (activeWindow n s))], le_rfl⟩
    · have hgt : n < s.length := by omega
      obtain ⟨hhd_lt, hG_len, hsnd_ge⟩ := hInv.head_expired hgt
      cases G with
      | nil => exact absurd rfl hInv.ne_nil
      | cons a tl =>
        cases tl with
        | nil => simp at hG_len
        | cons b tl' =>
          simp only [List.head_cons] at hhd_lt
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hsnd_ge
          have ha_age : a.2.age = n := by rw [(hInv.elem_ok a (by simp)).2.2]; omega
          have hb_st := (hInv.elem_ok b (by simp)).2.1
          have hout : shOutput n (fun st ↦ st.mss) ((a :: b :: tl').map Prod.snd) =
              maxSubarraySum (s.drop b.1) := by
            simp only [List.map_cons, shOutput_cons_cons, ha_age, lt_irrefl, ↓reduceIte]
            rw [hb_st]
          rw [hout]
          have hW_suf_a : activeWindow n s <:+ s.drop a.1 :=
            activeWindow_isSuffix_drop (by omega)
          have hb_suf_W : s.drop b.1 <:+ activeWindow n s :=
            drop_isSuffix_activeWindow hsnd_ge
          have hhi : (maxSubarraySum (s.drop b.1) : ℝ) ≤
              (maxSubarraySum (activeWindow n s) : ℝ) := by
            exact_mod_cast maxSubarraySum_mono_suffix hb_suf_W
          have hlo : (1 - ε) * (maxSubarraySum (activeWindow n s) : ℝ) ≤
              (maxSubarraySum (s.drop b.1) : ℝ) := by
            have hadj : refinedAdjRel ε s a.1 b.1 :=
              (List.isChain_cons_cons.mp hInv.adj_chain).1
            rcases hadj with hsucc | ⟨k, hk1, hk2, hbf, hbs⟩
            · have hb_eq : b.1 = s.length - n := by omega
              rw [hb_eq]
              change (1 - ε) * (maxSubarraySum (s.drop (s.length - n)) : ℝ) ≤
                (maxSubarraySum (s.drop (s.length - n)) : ℝ)
              nlinarith [Nat.cast_nonneg (α := ℝ) (maxSubarraySum (s.drop (s.length - n)))]
            · have hba_lt : a.1 < b.1 := List.rel_of_pairwise_cons hInv.pairwise_lt (by simp)
              have hext := pruning_stability hε (s.drop k) hbf hbs
              have ha_eq : (s.take k).drop a.1 ++ s.drop k = s.drop a.1 := by
                have h2 := congrArg (List.drop a.1) (List.take_append_drop k s)
                rw [List.drop_append, List.length_take, Nat.min_eq_left hk2,
                  Nat.sub_eq_zero_of_le (by omega), List.drop_zero] at h2
                exact h2
              have hb_eq : (s.take k).drop b.1 ++ s.drop k = s.drop b.1 := by
                have h2 := congrArg (List.drop b.1) (List.take_append_drop k s)
                rw [List.drop_append, List.length_take, Nat.min_eq_left hk2,
                  Nat.sub_eq_zero_of_le (by omega), List.drop_zero] at h2
                exact h2
              rw [ha_eq, hb_eq] at hext
              by_cases hε1 : ε ≤ 1
              · have hmono : (maxSubarraySum (activeWindow n s) : ℝ) ≤
                    (maxSubarraySum (s.drop a.1) : ℝ) := by
                  exact_mod_cast maxSubarraySum_mono_suffix hW_suf_a
                calc (1 - ε) * (maxSubarraySum (activeWindow n s) : ℝ)
                    ≤ (1 - ε) * (maxSubarraySum (s.drop a.1) : ℝ) :=
                      mul_le_mul_of_nonneg_left hmono (by linarith)
                  _ ≤ (maxSubarraySum (s.drop b.1) : ℝ) := hext
              · have hneg : (1 - ε) * (maxSubarraySum (activeWindow n s) : ℝ) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
                exact hneg.trans (Nat.cast_nonneg _)
          exact ⟨hlo, hhi⟩

/-! ### Explicit Space and Update-Time Bounds (Section 4.4) -/

/-- Effective value bound `⌈((n + 1) * M) / (1 - ε)⌉₊` for every maintained instance of the
refined Smooth Histogram algorithm. -/
noncomputable def refinedValueBound (n M : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((((n + 1) * M : ℕ) : ℝ) / (1 - ε))

/-- Upper bound on the number of maintained instances of the refined Smooth Histogram:
`6 + 4 * ⌊ε⁻¹ * log (max 1 (refinedValueBound n M ε))⌋₊`. -/
noncomputable def refinedMaxInstances (n M : ℕ) (ε : ℝ) : ℕ :=
  6 + 4 * ⌊ε⁻¹ * Real.log (max 1 (refinedValueBound n M ε : ℝ))⌋₊

/-- Explicit bit-space bound for `refinedSHBoundedAlg n M ε`. -/
@[expose] noncomputable def refinedSpaceBits (n M : ℕ) (ε : ℝ) : ℕ :=
  refinedMaxInstances n M ε *
    (2 * Nat.clog 2 (refinedValueBound n M ε + 1) + Nat.clog 2 (n + 1) + 1)

/-- Explicit per-update operation bound for `refinedUpdateBoundedT n M ε`. -/
@[expose] noncomputable def refinedUpdateOps (n M : ℕ) (ε : ℝ) : ℕ :=
  5 * (refinedMaxInstances n M ε + 1) + 1

/-- Monotonicity bound connecting instance count `q ≤ refinedMaxInstances n M ε` to
`refinedUpdateOps n M ε`. -/
theorem refinedUpdateOps_ge {n M q : ℕ} {ε : ℝ} (hq : q ≤ refinedMaxInstances n M ε) :
    5 * (q + 1) + 1 ≤ refinedUpdateOps n M ε := by
  unfold refinedUpdateOps
  omega

/-- State invariants for `refinedSHBoundedAlg n M ε` (`0 < ε < 1`, `n ≥ 1`):
bounded instance count `≤ refinedMaxInstances n M ε`, capped ages `≤ n`, and Kadane values
`≤ refinedValueBound n M ε`. -/
theorem refinedSHBoundedAlg_state_bounds {n M : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (s : List (Set.Icc (-(M : ℤ)) (M : ℤ))) :
    ((refinedSHBoundedAlg n M ε).state s).length ≤ refinedMaxInstances n M ε ∧
      ∀ inst ∈ (refinedSHBoundedAlg n M ε).state s,
        inst.age ≤ n ∧
          inst.state.suf ≤ refinedValueBound n M ε ∧
          inst.state.mss ≤ refinedValueBound n M ε := by
  rw [refinedSHBoundedAlg_state]
  set zs : List ℤ := s.map Subtype.val
  have hM_zs : ∀ x ∈ zs, |x| ≤ (M : ℤ) := by
    intro x hx
    obtain ⟨⟨y, hy1, hy2⟩, _, rfl⟩ := List.mem_map.mp hx
    exact abs_le.mpr ⟨hy1, hy2⟩
  have hdrop_bound : ∀ d : ℕ, (zs.drop d).length ≤ n + 1 →
      maxSubarraySum (zs.drop d) ≤ (n + 1) * M := by
    intro d hd
    calc maxSubarraySum (zs.drop d)
        ≤ (zs.drop d).length * M :=
          maxSubarraySum_le_length_mul (fun x hx ↦ hM_zs x (List.mem_of_mem_drop hx))
      _ ≤ (n + 1) * M := Nat.mul_le_mul_right M hd
  by_cases hs : zs = []
  · rw [hs]
    simp [Cslib.Streaming.Algorithm.state, refinedSHAlg, refinedMaxInstances]
  · obtain ⟨G, hG_map, hInv⟩ := refinedSHAlg_ghost_invariant hn ε zs hs
    have h1ε : 0 < 1 - ε := by linarith
    have hB_le : (n + 1) * M ≤ refinedValueBound n M ε := by
      have hle : (((n + 1) * M : ℕ) : ℝ) ≤ (((n + 1) * M : ℕ) : ℝ) / (1 - ε) := by
        rw [le_div_iff₀ h1ε]
        nlinarith [Nat.cast_nonneg (α := ℝ) ((n + 1) * M)]
      exact_mod_cast hle.trans (Nat.le_ceil _)
    have hhd_val : maxSubarraySum (zs.drop (G.head hInv.ne_nil).1) ≤ refinedValueBound n M ε := by
      by_cases hsn : zs.length ≤ n
      · have hlen : (zs.drop (G.head hInv.ne_nil).1).length ≤ n + 1 := by
          rw [List.length_drop]; omega
        exact (hdrop_bound _ hlen).trans hB_le
      · have hgt : n < zs.length := by omega
        obtain ⟨hhd_lt, hG_len, hsnd_ge⟩ := hInv.head_expired hgt
        cases G with
        | nil => exact absurd rfl hInv.ne_nil
        | cons a tl =>
          cases tl with
          | nil => simp at hG_len
          | cons b tl' =>
            simp only [List.head_cons] at hhd_lt ⊢
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hsnd_ge
            have hadj : refinedAdjRel ε zs a.1 b.1 :=
              (List.isChain_cons_cons.mp hInv.adj_chain).1
            rcases hadj with hsucc | ⟨k, hk1, hk2, hbf, hbs⟩
            · have hlen : (zs.drop a.1).length ≤ n + 1 := by rw [List.length_drop]; omega
              exact (hdrop_bound _ hlen).trans hB_le
            · have hba_lt : a.1 < b.1 := List.rel_of_pairwise_cons hInv.pairwise_lt (by simp)
              have hext := pruning_stability (le_of_lt hε0) (zs.drop k) hbf hbs
              have ha_eq : (zs.take k).drop a.1 ++ zs.drop k = zs.drop a.1 := by
                have h2 := congrArg (List.drop a.1) (List.take_append_drop k zs)
                rw [List.drop_append, List.length_take, Nat.min_eq_left hk2,
                  Nat.sub_eq_zero_of_le (by omega), List.drop_zero] at h2
                exact h2
              have hb_eq : (zs.take k).drop b.1 ++ zs.drop k = zs.drop b.1 := by
                have h2 := congrArg (List.drop b.1) (List.take_append_drop k zs)
                rw [List.drop_append, List.length_take, Nat.min_eq_left hk2,
                  Nat.sub_eq_zero_of_le (by omega), List.drop_zero] at h2
                exact h2
              rw [ha_eq, hb_eq] at hext
              have hb_len : (zs.drop b.1).length ≤ n + 1 := by rw [List.length_drop]; omega
              have hb_B : (maxSubarraySum (zs.drop b.1) : ℝ) ≤ (((n + 1) * M : ℕ) : ℝ) := by
                exact_mod_cast hdrop_bound _ hb_len
              have hdiv : (maxSubarraySum (zs.drop a.1) : ℝ) ≤
                  (((n + 1) * M : ℕ) : ℝ) / (1 - ε) := by
                rw [le_div_iff₀ h1ε]
                linarith
              exact_mod_cast hdiv.trans (Nat.le_ceil _)
    have hall_mss : ∀ p ∈ G, maxSubarraySum (zs.drop p.1) ≤ refinedValueBound n M ε := by
      intro p hp
      have hge : (G.head hInv.ne_nil).1 ≤ p.1 := by
        cases G with
        | nil => exact absurd rfl hInv.ne_nil
        | cons a tl =>
          simp only [List.head_cons]
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_rfl
          · exact le_of_lt (List.rel_of_pairwise_cons hInv.pairwise_lt hp')
      have hsuf : zs.drop p.1 <:+ zs.drop (G.head hInv.ne_nil).1 := by
        have hsplit : (zs.drop (G.head hInv.ne_nil).1).drop (p.1 - (G.head hInv.ne_nil).1) =
            zs.drop p.1 := by
          rw [List.drop_drop]; congr 1; omega
        rw [← hsplit]; exact List.drop_suffix _ _
      exact (maxSubarraySum_mono_suffix hsuf).trans hhd_val
    have hall_suf : ∀ p ∈ G, maxSuffixSum (zs.drop p.1) ≤ refinedValueBound n M ε :=
      fun p hp ↦ (maxSuffixSum_le_maxSubarraySum _).trans (hall_mss p hp)
    have hpair_mss : (G.map fun p ↦ maxSubarraySum (zs.drop p.1)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]
      refine hInv.pairwise_lt.imp fun {a b} hlt ↦ ?_
      have hsuf : zs.drop b.1 <:+ zs.drop a.1 := by
        have hsplit : (zs.drop a.1).drop (b.1 - a.1) = zs.drop b.1 := by
          rw [List.drop_drop]; congr 1; omega
        rw [← hsplit]; exact List.drop_suffix _ _
      exact maxSubarraySum_mono_suffix hsuf
    have hpair_suf : (G.map fun p ↦ maxSuffixSum (zs.drop p.1)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]
      refine hInv.pairwise_lt.imp fun {a b} hlt ↦ ?_
      have hsuf : zs.drop b.1 <:+ zs.drop a.1 := by
        have hsplit : (zs.drop a.1).drop (b.1 - a.1) = zs.drop b.1 := by
          rw [List.drop_drop]; congr 1; omega
        rw [← hsplit]; exact List.drop_suffix _ _
      exact maxSuffixSum_mono_suffix hsuf
    have hlen_bound : G.length ≤ refinedMaxInstances n M ε := by
      have hdec := length_le_of_dual_step_two_decay hε0 hε1 (B := refinedValueBound n M ε)
        (L₁ := G.map fun p ↦ maxSubarraySum (zs.drop p.1))
        (L₂ := G.map fun p ↦ maxSuffixSum (zs.drop p.1))
        (by simp) hpair_mss hpair_suf
        (fun x hx ↦ by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hall_mss p hp)
        (fun x hx ↦ by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hall_suf p hp)
        (fun i hi ↦ by
          rw [List.length_map] at hi
          simpa [List.getElem_map] using hInv.step_two_decay i hi)
      simpa [List.length_map, refinedMaxInstances] using hdec
    rw [← hG_map]
    refine ⟨by rwa [List.length_map], ?_⟩
    intro inst hinst
    obtain ⟨p, hpG, rfl⟩ := List.mem_map.mp hinst
    obtain ⟨_, hp_st, hp_age⟩ := hInv.elem_ok p hpG
    refine ⟨by rw [hp_age]; exact Nat.min_le_right _ _, ?_, ?_⟩
    · rw [hp_st]; exact hall_suf p hpG
    · rw [hp_st]; exact hall_mss p hpG

/-- Explicit bit-space bound (`SpaceLE`) for `refinedSHBoundedAlg n M ε`, holding uniformly
for ALL stream lengths `m`. -/
theorem refinedSHBoundedAlg_spaceLE {n M m : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (refinedSHBoundedAlg n M ε).SpaceLE m (refinedSpaceBits n M ε) := by
  let B' := refinedValueBound n M ε
  let E : Finset (SHInstance KadaneState) :=
    (kadaneStateBox B' ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image fun p ↦ ⟨p.1, p.2.1⟩
  have hE_card : E.card ≤ 2 ^ (2 * Nat.clog 2 (B' + 1) + Nat.clog 2 (n + 1)) := by
    have h1 : E.card ≤ (kadaneStateBox B').card * (n + 1) := by
      calc E.card
          ≤ (kadaneStateBox B' ×ˢ (Finset.univ : Finset (Fin (n + 1)))).card := Finset.card_image_le
        _ = (kadaneStateBox B').card * (n + 1) := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h2 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    calc E.card
        ≤ (kadaneStateBox B').card * (n + 1) := h1
      _ ≤ 2 ^ (2 * Nat.clog 2 (B' + 1)) * 2 ^ Nat.clog 2 (n + 1) :=
          Nat.mul_le_mul (card_kadaneStateBox_le B') h2
      _ = 2 ^ (2 * Nat.clog 2 (B' + 1) + Nat.clog 2 (n + 1)) := (pow_add 2 _ _).symm
  obtain ⟨S, hS_mem, hS_card⟩ :=
    exists_finset_lists_card_le E hE_card (refinedMaxInstances n M ε)
  refine Cslib.Streaming.Algorithm.spaceLE_of_subset_finset (T := S) ?_ hS_card
  rintro _ ⟨s, _, rfl⟩
  obtain ⟨hlen, hinsts⟩ := refinedSHBoundedAlg_state_bounds hn hε0 hε1 s
  refine Finset.mem_coe.mpr (hS_mem _ hlen fun inst hinst ↦ ?_)
  obtain ⟨hage, hsuf, hmss⟩ := hinsts inst hinst
  refine Finset.mem_image.mpr ⟨(inst.state, ⟨inst.age, Nat.lt_succ_of_le hage⟩),
    Finset.mem_product.mpr ⟨mem_kadaneStateBox hsuf hmss, Finset.mem_univ _⟩, ?_⟩
  ext <;> rfl

/-- Explicit non-asymptotic growth bounds on `refinedSpaceBits` and `refinedUpdateOps`
when `M(n) ≤ C * n ^ d` and `2 ≤ n`. -/
theorem refined_bounds_explicit {C d : ℕ} (hC : 1 ≤ C) (M : ℕ → ℕ)
    (hM : ∀ n, M n ≤ C * n ^ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ} (hn : 2 ≤ n) :
    let A : ℝ := Real.log ((1 - ε)⁻¹ * C + 1) / Real.log 2 + 2 * (d + 1 : ℕ) + 1
    (refinedSpaceBits n (M n) ε : ℝ) ≤
      ((6 / Real.log 2 + 4 * A) * (2 * (1 + A) / Real.log 2 + 6 / Real.log 2)) *
        (ε⁻¹ * (Real.log (n : ℝ)) ^ 2) ∧
    (refinedUpdateOps n (M n) ε : ℝ) ≤
      (5 * (6 / Real.log 2 + 4 * A) + 6 / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ)) := by
  intro A
  have h1ε : 0 < 1 - ε := by linarith
  have hK : 1 ≤ (1 - ε)⁻¹ := (one_le_inv₀ h1ε).mpr (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_n
  have hε_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr (le_of_lt hε1)
  have hA_nn : 0 ≤ A := by
    have hKC : 1 ≤ (1 - ε)⁻¹ * C + 1 := by
      have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      nlinarith
    have := Real.log_nonneg hKC
    positivity
  have hB_poly : (n + 1) * M n ≤ C * (n + 1) ^ (d + 1) := by
    calc (n + 1) * M n ≤ (n + 1) * (C * n ^ d) := Nat.mul_le_mul_left _ (hM n)
      _ ≤ (n + 1) * (C * (n + 1) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) d))
      _ = C * (n + 1) ^ (d + 1) := by rw [pow_succ]; ring
  have hB_le : (refinedValueBound n (M n) ε : ℝ) ≤
      (Nat.ceil ((1 - ε)⁻¹ * ((C * (n + 1) ^ (d + 1) : ℕ) : ℝ)) : ℝ) := by
    exact_mod_cast Nat.ceil_mono (by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB_poly)
        (inv_nonneg.mpr (le_of_lt h1ε)))
  have hlog_B : Real.log (max 1 (refinedValueBound n (M n) ε : ℝ)) ≤ A * Real.log (n : ℝ) := by
    calc Real.log (max 1 (refinedValueBound n (M n) ε : ℝ))
        ≤ Real.log (max 1 ((Nat.ceil ((1 - ε)⁻¹ *
            ((C * (n + 1) ^ (d + 1) : ℕ) : ℝ)) : ℕ) : ℝ)) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
            (max_le (le_max_left _ _) (hB_le.trans (le_max_right _ _)))
      _ ≤ A * Real.log (n : ℝ) := real_log_poly_le (d := d + 1) hC hK hn
  have h1_le_log : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, one_le_div hlog2]; exact hlog_n
  have h1_le_eps_log : (1 : ℝ) ≤ (1 / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ ε⁻¹ * ((1 / Real.log 2) * Real.log (n : ℝ)) := by nlinarith
    linarith [show ε⁻¹ * ((1 / Real.log 2) * Real.log (n : ℝ)) =
      (1 / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ)) by ring]
  have hQ_le : (refinedMaxInstances n (M n) ε : ℝ) ≤
      (6 / Real.log 2 + 4 * A) * (ε⁻¹ * Real.log (n : ℝ)) := by
    have hfl : (⌊ε⁻¹ * Real.log (max 1 (refinedValueBound n (M n) ε : ℝ))⌋₊ : ℝ) ≤
        ε⁻¹ * (A * Real.log (n : ℝ)) := by
      have hnn : 0 ≤ ε⁻¹ * Real.log (max 1 (refinedValueBound n (M n) ε : ℝ)) :=
        mul_nonneg (inv_nonneg.mpr (le_of_lt hε0)) (Real.log_nonneg (le_max_left _ _))
      exact (Nat.floor_le hnn).trans
        (mul_le_mul_of_nonneg_left hlog_B (inv_nonneg.mpr (le_of_lt hε0)))
    simp only [refinedMaxInstances, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h6 : (6 : ℝ) ≤ (6 / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ)) := by
      linarith [show (6 / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ)) =
        6 * ((1 / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ))) by ring]
    linarith
  have hlog_B1 : Real.log ((refinedValueBound n (M n) ε + 1 : ℕ) : ℝ) ≤
      (1 + A) * Real.log (n : ℝ) := by
    have h1 : ((refinedValueBound n (M n) ε + 1 : ℕ) : ℝ) ≤
        2 * max 1 (refinedValueBound n (M n) ε : ℝ) := by
      push_cast
      linarith [le_max_left (1 : ℝ) (refinedValueBound n (M n) ε : ℝ),
        le_max_right (1 : ℝ) (refinedValueBound n (M n) ε : ℝ)]
    calc Real.log ((refinedValueBound n (M n) ε + 1 : ℕ) : ℝ)
        ≤ Real.log (2 * max 1 (refinedValueBound n (M n) ε : ℝ)) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log 2 + Real.log (max 1 (refinedValueBound n (M n) ε : ℝ)) :=
          Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log (n : ℝ) + A * Real.log (n : ℝ) := by linarith
      _ = (1 + A) * Real.log (n : ℝ) := by ring
  have hclog_B : (Nat.clog 2 (refinedValueBound n (M n) ε + 1) : ℝ) ≤
      1 + ((1 + A) / Real.log 2) * Real.log (n : ℝ) := by
    have h1 := clog_two_le_real_log (m := refinedValueBound n (M n) ε + 1) (by omega)
    have h2 : Real.log ((refinedValueBound n (M n) ε + 1 : ℕ) : ℝ) / Real.log 2 ≤
        ((1 + A) / Real.log 2) * Real.log (n : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hlog_B1 (le_of_lt hlog2)
    linarith
  have hclog_n : (Nat.clog 2 (n + 1) : ℝ) ≤ 1 + (2 / Real.log 2) * Real.log (n : ℝ) := by
    have h1 := clog_two_le_real_log (m := n + 1) (by omega)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
    have h2 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log ((n + 1 : ℕ) : ℝ)
          ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hn1
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have h3 : Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h2 (le_of_lt hlog2)
    linarith
  have hper_inst :
      (2 * (Nat.clog 2 (refinedValueBound n (M n) ε + 1) : ℝ) +
        (Nat.clog 2 (n + 1) : ℝ) + 1) ≤
      (2 * (1 + A) / Real.log 2 + 6 / Real.log 2) * Real.log (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (4 / Real.log 2) * Real.log (n : ℝ) := by
      linarith [show (4 / Real.log 2) * Real.log (n : ℝ) =
        4 * ((1 / Real.log 2) * Real.log (n : ℝ)) by ring]
    have hsum_eq :
        2 * (((1 + A) / Real.log 2) * Real.log (n : ℝ)) +
          (2 / Real.log 2) * Real.log (n : ℝ) + (4 / Real.log 2) * Real.log (n : ℝ) =
        (2 * (1 + A) / Real.log 2 + 6 / Real.log 2) * Real.log (n : ℝ) := by ring
    linarith [h4, hsum_eq, hclog_B, hclog_n]
  constructor
  · simp only [refinedSpaceBits, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    calc (refinedMaxInstances n (M n) ε : ℝ) *
          (2 * (Nat.clog 2 (refinedValueBound n (M n) ε + 1) : ℝ) +
            (Nat.clog 2 (n + 1) : ℝ) + 1)
        ≤ ((6 / Real.log 2 + 4 * A) * (ε⁻¹ * Real.log (n : ℝ))) *
            ((2 * (1 + A) / Real.log 2 + 6 / Real.log 2) * Real.log (n : ℝ)) :=
          mul_le_mul hQ_le hper_inst (by positivity) (by positivity)
      _ = ((6 / Real.log 2 + 4 * A) * (2 * (1 + A) / Real.log 2 + 6 / Real.log 2)) *
            (ε⁻¹ * (Real.log (n : ℝ)) ^ 2) := by ring
  · simp only [refinedUpdateOps, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have h6 : (6 : ℝ) ≤ (6 / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ)) := by
      linarith [show (6 / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ)) =
        6 * ((1 / Real.log 2) * (ε⁻¹ * Real.log (n : ℝ))) by ring]
    linarith

/-- **Lemma 4.3 (Section 4.4, lines 484–507)**:
for any `0 < ε < 1` and polynomially bounded integer inputs `M(n) ≤ C * n ^ d`, the literal
refined Smooth Histogram algorithm `refinedSHBoundedAlg n (M n) ε` maintains a
`(1 ± ε)`-approximation of `maxSubarraySum` over the sliding window of size `n ≥ 1`, using
`O(ε⁻¹ (log n)^2)` bits of space (`SpaceLE`, for all stream lengths `m`) and `O(ε⁻¹ log n)`
operations per update (`TimeM ℕ`). -/
theorem refinedSH_lemma {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {C d : ℕ} (hC : 1 ≤ C) (M : ℕ → ℕ) (hM : ∀ n, M n ≤ C * n ^ d) :
    (∀ n : ℕ, 1 ≤ n →
      let alg := refinedSHBoundedAlg n (M n) ε
      (∀ s : List (Set.Icc (-(M n : ℤ)) (M n)),
        IsApprox ε (maxSubarraySum (activeWindow n (s.map Subtype.val))) (alg.run s)) ∧
      (∀ m : ℕ, alg.SpaceLE m (refinedSpaceBits n (M n) ε)) ∧
      (∀ s : List (Set.Icc (-(M n : ℤ)) (M n)), ∀ x : Set.Icc (-(M n : ℤ)) (M n),
        (refinedUpdateBoundedT n (M n) ε (alg.state s) x).ret = alg.state (s ++ [x]) ∧
        (refinedUpdateBoundedT n (M n) ε (alg.state s) x).time ≤ refinedUpdateOps n (M n) ε)) ∧
    ((fun n : ℕ ↦ (refinedSpaceBits n (M n) ε : ℝ)) =O[atTop]
      fun n : ℕ ↦ ε⁻¹ * (Real.log (n : ℝ)) ^ 2) ∧
    ((fun n : ℕ ↦ (refinedUpdateOps n (M n) ε : ℝ)) =O[atTop]
      fun n : ℕ ↦ ε⁻¹ * Real.log (n : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [refinedSHBoundedAlg_run]
      obtain ⟨hlo, hhi⟩ := refinedSHAlg_approx hn (le_of_lt hε0) (s.map Subtype.val)
      exact isApprox_of_one_sided (le_of_lt hε0) (Nat.cast_nonneg _) hlo hhi
    · intro m
      exact refinedSHBoundedAlg_spaceLE hn hε0 hε1
    · intro s x
      have hret :
          (refinedUpdateBoundedT n (M n) ε ((refinedSHBoundedAlg n (M n) ε).state s) x).ret =
          (refinedSHBoundedAlg n (M n) ε).state (s ++ [x]) := by
        rw [refinedUpdateBoundedT, refinedUpdateT_ret, Cslib.Streaming.Algorithm.state_append]
        rfl
      have hlen := (refinedSHBoundedAlg_state_bounds hn hε0 hε1 s).1
      have ht := refinedUpdateT_time_le n ε ((refinedSHBoundedAlg n (M n) ε).state s) x.1
      exact ⟨hret, ht.trans (by unfold refinedUpdateOps; omega)⟩
  · set A : ℝ := Real.log ((1 - ε)⁻¹ * C + 1) / Real.log 2 + 2 * (d + 1 : ℕ) + 1
    rw [Asymptotics.isBigO_iff]
    refine ⟨(6 / Real.log 2 + 4 * A) * (2 * (1 + A) / Real.log 2 + 6 / Real.log 2), ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_n_pos : 0 < Real.log (n : ℝ) :=
      lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have hRHS_nn : 0 ≤ ε⁻¹ * (Real.log (n : ℝ)) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hRHS_nn]
    exact (refined_bounds_explicit hC M hM hε0 hε1 hn).1
  · set A : ℝ := Real.log ((1 - ε)⁻¹ * C + 1) / Real.log 2 + 2 * (d + 1 : ℕ) + 1
    rw [Asymptotics.isBigO_iff]
    refine ⟨5 * (6 / Real.log 2 + 4 * A) + 6 / Real.log 2, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_n_pos : 0 < Real.log (n : ℝ) :=
      lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have hRHS_nn : 0 ≤ ε⁻¹ * Real.log (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hRHS_nn]
    exact (refined_bounds_explicit hC M hM hε0 hε1 hn).2

/-- **Theorem 1.1 (`thm:main`, Section 1.3)**:
for **any** `ε > 0` and polynomially bounded integer inputs `M(n) ≤ C * n ^ d`, there exists a
deterministic sliding-window streaming algorithm (instantiating the refined Smooth Histogram
at `ε_eff = min ε (1 / 2)`) that maintains a `(1 ± ε)`-approximation of the maximum subarray sum
over the sliding window of size `n ≥ 1`, using `O(ε⁻¹ (log n)^2)` bits of space (`SpaceLE`,
uniformly over all stream lengths `m`) and `O(ε⁻¹ log n)` operations per update (`TimeM ℕ`). -/
theorem main_theorem {ε : ℝ} (hε : 0 < ε)
    {C d : ℕ} (hC : 1 ≤ C) (M : ℕ → ℕ) (hM : ∀ n, M n ≤ C * n ^ d) :
    ∃ (spaceBits updateOps : ℕ → ℕ),
      (∀ n : ℕ, 1 ≤ n →
        let ε_eff : ℝ := min ε (1 / 2)
        let alg := refinedSHBoundedAlg n (M n) ε_eff
        (∀ s : List (Set.Icc (-(M n : ℤ)) (M n)),
          IsApprox ε (maxSubarraySum (activeWindow n (s.map Subtype.val))) (alg.run s)) ∧
        (∀ m : ℕ, alg.SpaceLE m (spaceBits n)) ∧
        (∀ s : List (Set.Icc (-(M n : ℤ)) (M n)), ∀ x : Set.Icc (-(M n : ℤ)) (M n),
          (refinedUpdateBoundedT n (M n) ε_eff (alg.state s) x).ret = alg.state (s ++ [x]) ∧
          (refinedUpdateBoundedT n (M n) ε_eff (alg.state s) x).time ≤ updateOps n)) ∧
      ((fun n : ℕ ↦ (spaceBits n : ℝ)) =O[atTop] fun n : ℕ ↦ ε⁻¹ * (Real.log (n : ℝ)) ^ 2) ∧
      ((fun n : ℕ ↦ (updateOps n : ℝ)) =O[atTop] fun n : ℕ ↦ ε⁻¹ * Real.log (n : ℝ)) := by
  set ε_eff : ℝ := min ε (1 / 2)
  have hε0 : 0 < ε_eff := lt_min hε (by norm_num)
  have hε1 : ε_eff < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_le : ε_eff ≤ ε := min_le_left _ _
  have hlem := refinedSH_lemma hε0 hε1 hC M hM
  refine ⟨fun n ↦ refinedSpaceBits n (M n) ε_eff,
    fun n ↦ refinedUpdateOps n (M n) ε_eff, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨happrox, hspace, htime⟩ := hlem.1 n hn
    exact ⟨fun s ↦ (happrox s).mono hε_le (Nat.cast_nonneg _), hspace, htime⟩
  · have hscale : (fun n : ℕ ↦ ε_eff⁻¹ * (Real.log (n : ℝ)) ^ 2) =O[atTop]
        fun n : ℕ ↦ ε⁻¹ * (Real.log (n : ℝ)) ^ 2 := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨ε_eff⁻¹ * ε, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with n _
      have hnn1 : 0 ≤ ε_eff⁻¹ * (Real.log (n : ℝ)) ^ 2 := by positivity
      have hnn2 : 0 ≤ ε⁻¹ * (Real.log (n : ℝ)) ^ 2 := by positivity
      rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
      have heq : (ε_eff⁻¹ * ε) * (ε⁻¹ * (Real.log (n : ℝ)) ^ 2) =
          ε_eff⁻¹ * (Real.log (n : ℝ)) ^ 2 := by
        rw [mul_assoc, ← mul_assoc ε, mul_inv_cancel₀ (ne_of_gt hε), one_mul]
      rw [heq]
    exact hlem.2.1.trans hscale
  · have hscale : (fun n : ℕ ↦ ε_eff⁻¹ * Real.log (n : ℝ)) =O[atTop]
        fun n : ℕ ↦ ε⁻¹ * Real.log (n : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨ε_eff⁻¹ * ε, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_n : 0 ≤ Real.log (n : ℝ) :=
        le_trans (le_of_lt hlog2) (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
      have hnn1 : 0 ≤ ε_eff⁻¹ * Real.log (n : ℝ) := by positivity
      have hnn2 : 0 ≤ ε⁻¹ * Real.log (n : ℝ) := by positivity
      rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
      have heq : (ε_eff⁻¹ * ε) * (ε⁻¹ * Real.log (n : ℝ)) =
          ε_eff⁻¹ * Real.log (n : ℝ) := by
        rw [mul_assoc, ← mul_assoc ε, mul_inv_cancel₀ (ne_of_gt hε), one_mul]
      rw [heq]
    exact hlem.2.2.trans hscale

/-- **Uniform-constant form of Theorem 1.1 (`thm:main`)**:
there exist constants `C_space, C_time > 0` depending **only** on the input polynomial parameters
`(C, d)` (independent of both `ε ∈ (0, 1]` and `n ≥ 2`) such that the refined Smooth Histogram at
`ε_eff = min ε (1 / 2)` uses at most `C_space * ε⁻¹ * (log n)^2` bits of space (`SpaceLE`) and
at most `C_time * ε⁻¹ * log n` operations per update (`TimeM ℕ`). -/
theorem main_theorem_uniform {C d : ℕ} (hC : 1 ≤ C) (M : ℕ → ℕ) (hM : ∀ n, M n ≤ C * n ^ d) :
    ∃ (C_space C_time : ℝ), 0 < C_space ∧ 0 < C_time ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {n : ℕ}, 2 ≤ n →
        let ε_eff : ℝ := min ε (1 / 2)
        (refinedSpaceBits n (M n) ε_eff : ℝ) ≤ C_space * (ε⁻¹ * (Real.log (n : ℝ)) ^ 2) ∧
        (refinedUpdateOps n (M n) ε_eff : ℝ) ≤ C_time * (ε⁻¹ * Real.log (n : ℝ)) := by
  set A0 : ℝ := Real.log (2 * C + 1) / Real.log 2 + 2 * (d + 1 : ℕ) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0_pos : 0 < A0 := by
    have h2C : 1 ≤ (2 : ℝ) * C + 1 := by
      have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      linarith
    have := Real.log_nonneg h2C
    positivity
  set Cs : ℝ := 2 * ((6 / Real.log 2 + 4 * A0) * (2 * (1 + A0) / Real.log 2 + 6 / Real.log 2))
  set Ct : ℝ := 2 * (5 * (6 / Real.log 2 + 4 * A0) + 6 / Real.log 2)
  refine ⟨Cs, Ct, by positivity, by positivity, ?_⟩
  intro ε hε0 hε1 n hn
  dsimp only
  set ε_eff : ℝ := min ε (1 / 2)
  have hε0' : 0 < ε_eff := lt_min hε0 (by norm_num)
  have hε_half : ε_eff ≤ 1 / 2 := min_le_right _ _
  have hε1' : ε_eff < 1 := lt_of_le_of_lt hε_half (by norm_num)
  have h1_inv : (1 - ε_eff)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hA_le :
      Real.log ((1 - ε_eff)⁻¹ * C + 1) / Real.log 2 + 2 * (d + 1 : ℕ) + 1 ≤ A0 := by
    have hlog_le : Real.log ((1 - ε_eff)⁻¹ * C + 1) ≤ Real.log (2 * C + 1) := by
      refine Real.log_le_log (by positivity) ?_
      have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
      nlinarith
    have hdiv_le := div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2)
    dsimp only [A0]
    linarith
  have hε_inv_le : ε_eff⁻¹ ≤ 2 * ε⁻¹ := by
    by_cases h : ε ≤ 1 / 2
    · have heq : ε_eff = ε := min_eq_left h
      rw [heq]
      have : 0 ≤ ε⁻¹ := inv_nonneg.mpr (le_of_lt hε0)
      linarith
    · have heq : ε_eff = 1 / 2 := min_eq_right (le_of_not_ge h)
      rw [heq]
      have h1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
      norm_num
      linarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  obtain ⟨hs, ht⟩ := refined_bounds_explicit hC M hM hε0' hε1' hn
  set A : ℝ := Real.log ((1 - ε_eff)⁻¹ * C + 1) / Real.log 2 + 2 * (d + 1 : ℕ) + 1
  have hA_nn : 0 ≤ A := by
    have h1 : 1 ≤ (1 - ε_eff)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
    have h2 : 1 ≤ (1 - ε_eff)⁻¹ * C + 1 := by
      have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      nlinarith
    have := Real.log_nonneg h2
    positivity
  constructor
  · have hcoef :
        (6 / Real.log 2 + 4 * A) * (2 * (1 + A) / Real.log 2 + 6 / Real.log 2) ≤
        (6 / Real.log 2 + 4 * A0) * (2 * (1 + A0) / Real.log 2 + 6 / Real.log 2) := by
      refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
      have := div_le_div_of_nonneg_right (show 2 * (1 + A) ≤ 2 * (1 + A0) by linarith)
        (le_of_lt hlog2)
      linarith
    calc (refinedSpaceBits n (M n) ε_eff : ℝ)
        ≤ ((6 / Real.log 2 + 4 * A) * (2 * (1 + A) / Real.log 2 + 6 / Real.log 2)) *
            (ε_eff⁻¹ * (Real.log (n : ℝ)) ^ 2) := hs
      _ ≤ ((6 / Real.log 2 + 4 * A0) * (2 * (1 + A0) / Real.log 2 + 6 / Real.log 2)) *
            (2 * ε⁻¹ * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul hcoef (mul_le_mul_of_nonneg_right hε_inv_le (by positivity))
            (by positivity) (by positivity)
      _ = Cs * (ε⁻¹ * (Real.log (n : ℝ)) ^ 2) := by dsimp only [Cs]; ring
  · have hcoef : 5 * (6 / Real.log 2 + 4 * A) + 6 / Real.log 2 ≤
        5 * (6 / Real.log 2 + 4 * A0) + 6 / Real.log 2 := by linarith
    calc (refinedUpdateOps n (M n) ε_eff : ℝ)
        ≤ (5 * (6 / Real.log 2 + 4 * A) + 6 / Real.log 2) * (ε_eff⁻¹ * Real.log (n : ℝ)) := ht
      _ ≤ (5 * (6 / Real.log 2 + 4 * A0) + 6 / Real.log 2) *
            (2 * ε⁻¹ * Real.log (n : ℝ)) :=
          mul_le_mul hcoef (mul_le_mul_of_nonneg_right hε_inv_le (le_of_lt hlog_n_pos))
            (by positivity) (by positivity)
      _ = Ct * (ε⁻¹ * Real.log (n : ℝ)) := by dsimp only [Ct]; ring

end Papers.arxiv_2604_23168

