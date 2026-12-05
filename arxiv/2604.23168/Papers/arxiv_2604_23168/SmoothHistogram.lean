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
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth Histogram Framework and Constant-Factor Approximation

Formalization of the Smooth Histogram (SH) framework of Braverman and Ostrovsky (Section 3,
`thm:SH`), the relaxed smoothness of maximum subarray sum (Section 4.2, `lem:constant_smooth`),
and the resulting constant-factor sliding-window approximation, from Ryo Suzuki and
Yutaro Yamaguchi, *Approximate Maintenance of Maximum Subarray Sum in the Sliding Window Model*
(`arXiv:2604.23168`).

## Main definitions

* `Papers.arxiv_2604_23168.SHInstance`: a single maintained Smooth Histogram instance
  `(state, age)` with capped age in `{0, …, n}`.
* `Papers.arxiv_2604_23168.shAlg`, `Papers.arxiv_2604_23168.shUpdateT`:
  the deterministic Smooth Histogram streaming algorithm and its `TimeM ℕ`-instrumented update.

## Main results

* `Papers.arxiv_2604_23168.maxSubarraySum_isSmooth` (`lem:constant_smooth`):
  for every `0 < β < 1`, `maxSubarraySum` is `(1 / (2 - β), β)`-smooth.
* `Papers.arxiv_2604_23168.braverman_ostrovsky_smooth_histogram` (`thm:SH`):
  for any `(α, β)`-smooth function `f` with an exact base algorithm of space `g` and update
  time `h`, the Smooth Histogram maintains a `(1 ± α)`-approximation in explicit
  `O(β⁻¹ (g + log n) log n)` bits of space (`SpaceLE`) and `O(β⁻¹ h log n)` update operations
  (`TimeM ℕ`), together with the asymptotic `IsBigO` statement
  `Papers.arxiv_2604_23168.braverman_ostrovsky_smooth_histogram_asymptotic`.
* `Papers.arxiv_2604_23168.maxSubarraySum_const_factor_approx`:
  for any `1 / 2 < α < 1`, a `(1 ± α)`-approximation of `maxSubarraySum` in
  `O((log n)^2)` bits of space and `O(log n)` update operations (Section 4.2).
-/

public section

namespace Papers.arxiv_2604_23168

open Cslib.Algorithms.Lean Filter

/-! ### Lemma 4.1 (`lem:constant_smooth`): Relaxed Smoothness of Maximum Subarray Sum -/

/-- **Lemma 4.1 (`lem:constant_smooth`, Section 4.2)**:
for any `0 < β < 1`, the maximum subarray sum `maxSubarraySum` is
`(1 / (2 - β), β)`-smooth. -/
theorem maxSubarraySum_isSmooth {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsSmooth (1 / (2 - β)) β maxSubarraySum where
  beta_pos := hβ0
  beta_le_alpha := by
    have h2β : 0 < 2 - β := by linarith
    rw [le_div_iff₀ h2β]
    nlinarith [sq_nonneg (1 - β)]
  alpha_lt_one := by
    have h2β : 0 < 2 - β := by linarith
    rw [div_lt_one h2β]
    linarith
  mono_suffix h := maxSubarraySum_mono_suffix h
  ext_stable := by
    intro A B C _ hAB
    have h2β : 0 < 2 - β := by linarith
    have hcoeff : 1 - 1 / (2 - β) = (1 - β) / (2 - β) := by
      field_simp
      ring
    have hcoeff_le : 1 - 1 / (2 - β) ≤ 1 - β := by
      have hle : β ≤ 1 / (2 - β) := by
        rw [le_div_iff₀ h2β]
        nlinarith [sq_nonneg (1 - β)]
      linarith
    have hcoeff_le_one : 1 - 1 / (2 - β) ≤ 1 := by
      have hpos : 0 < 1 / (2 - β) := div_pos one_pos h2β
      linarith
    have hA_decomp := maxSubarraySum_append A C
    have hB_decomp := maxSubarraySum_append B C
    have hB_ge_B : (maxSubarraySum B : ℝ) ≤ (maxSubarraySum (B ++ C) : ℝ) := by
      exact_mod_cast (by rw [hB_decomp]; exact le_max_left _ _ :
        maxSubarraySum B ≤ maxSubarraySum (B ++ C))
    have hB_ge_C : (maxSubarraySum C : ℝ) ≤ (maxSubarraySum (B ++ C) : ℝ) := by
      exact_mod_cast (by rw [hB_decomp]; exact (le_max_left _ _).trans (le_max_right _ _) :
        maxSubarraySum C ≤ maxSubarraySum (B ++ C))
    have hA_le : (maxSubarraySum (A ++ C) : ℝ) =
        max (maxSubarraySum A : ℝ)
          (max (maxSubarraySum C : ℝ) ((maxSuffixSum A : ℝ) + (maxPrefixSum C : ℝ))) := by
      rw [hA_decomp]
      push_cast
      rfl
    rw [hA_le]
    have hcoeff_nn : 0 ≤ 1 - 1 / (2 - β) := by
      rw [hcoeff]
      exact div_nonneg (by linarith) (le_of_lt h2β)
    rw [mul_max_of_nonneg _ _ hcoeff_nn, mul_max_of_nonneg _ _ hcoeff_nn]
    refine max_le ?_ (max_le ?_ ?_)
    · calc (1 - 1 / (2 - β)) * (maxSubarraySum A : ℝ)
          ≤ (1 - β) * (maxSubarraySum A : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg _)
        _ ≤ (maxSubarraySum B : ℝ) := hAB
        _ ≤ (maxSubarraySum (B ++ C) : ℝ) := hB_ge_B
    · calc (1 - 1 / (2 - β)) * (maxSubarraySum C : ℝ)
          ≤ 1 * (maxSubarraySum C : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff_le_one (Nat.cast_nonneg _)
        _ = (maxSubarraySum C : ℝ) := one_mul _
        _ ≤ (maxSubarraySum (B ++ C) : ℝ) := hB_ge_C
    · have hsuf : (1 - β) * (maxSuffixSum A : ℝ) ≤ (maxSubarraySum (B ++ C) : ℝ) := by
        have h1 : (maxSuffixSum A : ℝ) ≤ (maxSubarraySum A : ℝ) := by
          exact_mod_cast maxSuffixSum_le_maxSubarraySum A
        calc (1 - β) * (maxSuffixSum A : ℝ)
            ≤ (1 - β) * (maxSubarraySum A : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
          _ ≤ (maxSubarraySum B : ℝ) := hAB
          _ ≤ (maxSubarraySum (B ++ C) : ℝ) := hB_ge_B
      have hpre : (maxPrefixSum C : ℝ) ≤ (maxSubarraySum (B ++ C) : ℝ) := by
        have h1 : (maxPrefixSum C : ℝ) ≤ (maxSubarraySum C : ℝ) := by
          exact_mod_cast maxPrefixSum_le_maxSubarraySum C
        exact h1.trans hB_ge_C
      rw [hcoeff, div_mul_eq_mul_div, div_le_iff₀ h2β]
      nlinarith

/-! ### Standard Smooth Histogram Algorithm (Section 3, `thm:SH`) -/

/-- A single maintained Smooth Histogram instance, storing the base algorithm state and
its capped age `min (t - s_i) n ∈ {0, …, n}`. -/
@[ext] structure SHInstance (σ : Type*) where
  /-- Current base-algorithm state over the interval `[s_i, t]`. -/
  state : σ
  /-- Capped age `min (t - s_i) n`; equals `n` iff the starting element `p_{s_i}` has expired. -/
  age : ℕ
  deriving DecidableEq

/-- Single-pass left-to-right pruning of Smooth Histogram instances: removes `cur` whenever
`output next.state ≥ (1 - β) * output prev.state`. -/
noncomputable def shPruneAux {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    SHInstance σ → List (SHInstance σ) → List (SHInstance σ)
  | prev, [] => [prev]
  | prev, [last] => [prev, last]
  | prev, cur :: next :: rest =>
    by
      classical
      exact if (1 - β) * (output prev.state : ℝ) ≤ (output next.state : ℝ) then
        shPruneAux output β prev (next :: rest)
      else
        prev :: shPruneAux output β cur (next :: rest)

/-- Pruning pass for the Smooth Histogram algorithm. -/
noncomputable def shPrune {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    List (SHInstance σ) → List (SHInstance σ)
  | [] => []
  | a :: rest => shPruneAux output β a rest

/-- Expiry pass for the Smooth Histogram algorithm: drops leading expired instances until
at most the first instance has `age = n` (expired) and the second has `age < n` (active). -/
@[expose] def shExpire {σ : Type*} (n : ℕ) : List (SHInstance σ) → List (SHInstance σ)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if n ≤ b.age then shExpire n (b :: rest) else a :: b :: rest

@[simp] theorem shExpire_singleton {σ : Type*} (n : ℕ) (a : SHInstance σ) :
    shExpire n [a] = [a] := by rfl

/-- One-element update of the Smooth Histogram algorithm (Section 3). -/
noncomputable def shUpdate {σ γ : Type*} (n : ℕ) (β : ℝ)
    (base : Cslib.Streaming.Algorithm σ γ ℕ)
    (L : List (SHInstance σ)) (x : γ) : List (SHInstance σ) :=
  let updated : List (SHInstance σ) :=
    L.map fun inst ↦ { state := base.update inst.state x, age := min (inst.age + 1) n }
  let withNew : List (SHInstance σ) := updated ++ [{ state := base.update base.init x, age := 0 }]
  shExpire n (shPrune base.output β withNew)

/-- Output of the Smooth Histogram algorithm: value of the first active instance (`I_1` if
`age < n`, otherwise `I_2`). -/
@[expose] def shOutput {σ : Type*} (n : ℕ) (output : σ → ℕ) : List (SHInstance σ) → ℕ
  | [] => 0
  | [a] => output a.state
  | a :: b :: _ => if a.age < n then output a.state else output b.state

@[simp] theorem shOutput_nil {σ : Type*} (n : ℕ) (output : σ → ℕ) :
    shOutput n output [] = 0 := by rfl

@[simp] theorem shOutput_singleton {σ : Type*} (n : ℕ) (output : σ → ℕ) (a : SHInstance σ) :
    shOutput n output [a] = output a.state := by rfl

/-- Value of `shOutput` on a list of at least two instances. -/
theorem shOutput_cons_cons {σ : Type*} (n : ℕ) (output : σ → ℕ)
    (a b : SHInstance σ) (rest : List (SHInstance σ)) :
    shOutput n output (a :: b :: rest) =
      if a.age < n then output a.state else output b.state := by rfl

/-- The Braverman–Ostrovsky Smooth Histogram as a deterministic `Cslib.Streaming.Algorithm`. -/
noncomputable def shAlg {σ γ : Type*} (n : ℕ) (β : ℝ)
    (base : Cslib.Streaming.Algorithm σ γ ℕ) :
    Cslib.Streaming.Algorithm (List (SHInstance σ)) γ ℕ where
  init := []
  update := shUpdate n β base
  output := shOutput n base.output

/-! #### `TimeM ℕ`-Instrumented Smooth Histogram Update -/

/-- `TimeM ℕ`-instrumented Step 1: update every maintained instance using `baseUpdateT`. -/
def shUpdateAllT {σ γ : Type*} (n : ℕ) (baseUpdateT : σ → γ → TimeM ℕ σ)
    (x : γ) : List (SHInstance σ) → TimeM ℕ (List (SHInstance σ))
  | [] => pure []
  | inst :: rest => do
    let st' ← baseUpdateT inst.state x
    TimeM.tick 1
    let rest' ← shUpdateAllT n baseUpdateT x rest
    return { state := st', age := min (inst.age + 1) n } :: rest'

/-- `TimeM ℕ`-instrumented pruning pass (`1` tick per step). -/
noncomputable def shPruneAuxT {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    SHInstance σ → List (SHInstance σ) → TimeM ℕ (List (SHInstance σ))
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
      exact if (1 - β) * (output prev.state : ℝ) ≤ (output next.state : ℝ) then
        shPruneAuxT output β prev (next :: rest)
      else do
        let tail ← shPruneAuxT output β cur (next :: rest)
        return prev :: tail

/-- `TimeM ℕ`-instrumented expiry pass (`1` tick per step). -/
def shExpireT {σ : Type*} (n : ℕ) : List (SHInstance σ) → TimeM ℕ (List (SHInstance σ))
  | [] => do
    TimeM.tick 1
    return []
  | [a] => do
    TimeM.tick 1
    return [a]
  | a :: b :: rest => do
    TimeM.tick 1
    if n ≤ b.age then shExpireT n (b :: rest) else return a :: b :: rest

/-- `TimeM ℕ`-instrumented Smooth Histogram update matching `shUpdate`. -/
noncomputable def shUpdateT {σ γ : Type*} (n : ℕ) (β : ℝ)
    (base : Cslib.Streaming.Algorithm σ γ ℕ)
    (baseUpdateT : σ → γ → TimeM ℕ σ)
    (L : List (SHInstance σ)) (x : γ) : TimeM ℕ (List (SHInstance σ)) := do
  let updated ← shUpdateAllT n baseUpdateT x L
  let fresh ← baseUpdateT base.init x
  let withNew ← listAppendSingletonT ({ state := fresh, age := 0 } : SHInstance σ) updated
  let pruned ← match withNew with
    | [] => pure []
    | a :: rest => shPruneAuxT base.output β a rest
  shExpireT n pruned

/-- Return value of `shUpdateAllT`. -/
theorem shUpdateAllT_ret {σ γ : Type*} (n : ℕ)
    (base : Cslib.Streaming.Algorithm σ γ ℕ) (baseUpdateT : σ → γ → TimeM ℕ σ)
    (hret : ∀ st x, (baseUpdateT st x).ret = base.update st x) (x : γ) :
    ∀ L : List (SHInstance σ),
      (shUpdateAllT n baseUpdateT x L).ret =
        L.map fun inst ↦ ({ state := base.update inst.state x, age := min (inst.age + 1) n } :
          SHInstance σ)
  | [] => rfl
  | inst :: rest => by
    simp [shUpdateAllT, hret, shUpdateAllT_ret n base baseUpdateT hret x rest]

/-- Operation count bound for `shUpdateAllT`. -/
theorem shUpdateAllT_time {σ γ : Type*} (n : ℕ)
    (baseUpdateT : σ → γ → TimeM ℕ σ) {h : ℕ}
    (htime : ∀ st x, (baseUpdateT st x).time ≤ h) (x : γ) :
    ∀ L : List (SHInstance σ),
      (shUpdateAllT n baseUpdateT x L).time ≤ L.length * (h + 1)
  | [] => by simp [shUpdateAllT]
  | inst :: rest => by
    have ih := shUpdateAllT_time n baseUpdateT htime x rest
    have h1 := htime inst.state x
    simp only [shUpdateAllT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
    nlinarith

private theorem shPruneAuxT_ret {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    ∀ (prev : SHInstance σ) (tail : List (SHInstance σ)),
      (shPruneAuxT output β prev tail).ret = shPruneAux output β prev tail
  | prev, [] => rfl
  | prev, [last] => rfl
  | prev, cur :: next :: rest => by
    unfold shPruneAuxT shPruneAux
    classical
    simp only [TimeM.ret_bind]
    split_ifs
    · exact shPruneAuxT_ret output β prev (next :: rest)
    · simp only [TimeM.ret_bind, TimeM.ret_pure, shPruneAuxT_ret output β cur (next :: rest)]

private theorem shPruneAuxT_time {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    ∀ (prev : SHInstance σ) (tail : List (SHInstance σ)),
      (shPruneAuxT output β prev tail).time ≤ tail.length + 1
  | prev, [] => by simp [shPruneAuxT]
  | prev, [last] => by simp [shPruneAuxT]
  | prev, cur :: next :: rest => by
    unfold shPruneAuxT
    classical
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · have ih := shPruneAuxT_time output β prev (next :: rest)
      simp only [List.length_cons] at ih
      omega
    · have ih := shPruneAuxT_time output β cur (next :: rest)
      simp only [TimeM.time_bind, TimeM.time_pure, List.length_cons] at ih ⊢
      omega

private theorem shPruneAux_length_le {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    ∀ (prev : SHInstance σ) (tail : List (SHInstance σ)),
      (shPruneAux output β prev tail).length ≤ tail.length + 1
  | _, [] => by simp [shPruneAux]
  | _, [_] => by simp [shPruneAux]
  | prev, cur :: next :: rest => by
    unfold shPruneAux
    classical
    split_ifs
    · have ih := shPruneAux_length_le output β prev (next :: rest)
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := shPruneAux_length_le output β cur (next :: rest)
      simp only [List.length_cons] at ih ⊢
      omega

/-- Return value of `shExpireT`. -/
theorem shExpireT_ret {σ : Type*} (n : ℕ) :
    ∀ L : List (SHInstance σ), (shExpireT n L).ret = shExpire n L
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest => by
    unfold shExpireT shExpire
    simp only [TimeM.ret_bind]
    split_ifs
    · exact shExpireT_ret n (b :: rest)
    · rfl

/-- Operation count bound for `shExpireT`. -/
theorem shExpireT_time {σ : Type*} (n : ℕ) :
    ∀ L : List (SHInstance σ), (shExpireT n L).time ≤ L.length + 1
  | [] => by simp [shExpireT]
  | [a] => by simp [shExpireT]
  | a :: b :: rest => by
    unfold shExpireT
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · have ih := shExpireT_time n (b :: rest)
      simp only [List.length_cons] at ih
      omega
    · simp

/-- `shUpdateT` computes the exact same state as `shUpdate`. -/
theorem shUpdateT_ret {σ γ : Type*} (n : ℕ) (β : ℝ)
    (base : Cslib.Streaming.Algorithm σ γ ℕ) (baseUpdateT : σ → γ → TimeM ℕ σ)
    (hret : ∀ st x, (baseUpdateT st x).ret = base.update st x)
    (L : List (SHInstance σ)) (x : γ) :
    (shUpdateT n β base baseUpdateT L x).ret = shUpdate n β base L x := by
  unfold shUpdateT shUpdate
  simp only [TimeM.ret_bind, shUpdateAllT_ret n base baseUpdateT hret, hret,
    listAppendSingletonT_ret]
  set withNew : List (SHInstance σ) :=
    (L.map fun inst ↦ { state := base.update inst.state x, age := min (inst.age + 1) n }) ++
      [{ state := base.update base.init x, age := 0 }]
  cases withNew with
  | nil => simp [shPrune, shExpireT_ret]
  | cons a rest => simp [shPrune, shPruneAuxT_ret, shExpireT_ret]

/-- Per-update operation bound for `shUpdateT`: at most `(L.length + 1) * (h + 4) + 1` operations
when `baseUpdateT` takes at most `h` operations. -/
theorem shUpdateT_time_le {σ γ : Type*} (n : ℕ) (β : ℝ)
    (base : Cslib.Streaming.Algorithm σ γ ℕ) (baseUpdateT : σ → γ → TimeM ℕ σ)
    {h : ℕ} (hret : ∀ st x, (baseUpdateT st x).ret = base.update st x)
    (htime : ∀ st x, (baseUpdateT st x).time ≤ h)
    (L : List (SHInstance σ)) (x : γ) :
    (shUpdateT n β base baseUpdateT L x).time ≤ (L.length + 1) * (h + 4) + 1 := by
  unfold shUpdateT
  simp only [TimeM.time_bind, shUpdateAllT_ret n base baseUpdateT hret, hret,
    listAppendSingletonT_ret]
  have ht1 := shUpdateAllT_time n baseUpdateT htime x L
  have ht2 := htime base.init x
  let upd : List (SHInstance σ) :=
    L.map fun inst ↦ { state := base.update inst.state x, age := min (inst.age + 1) n }
  have ht3 := listAppendSingletonT_time ({ state := base.update base.init x, age := 0 } :
    SHInstance σ) upd
  have hupd_len : upd.length = L.length := List.length_map _
  rw [hupd_len] at ht3
  set withNew : List (SHInstance σ) := upd ++ [{ state := base.update base.init x, age := 0 }]
  have hlen_wn : withNew.length = L.length + 1 := by simp [withNew, hupd_len]
  cases hwn : withNew with
  | nil =>
    rw [hwn] at hlen_wn
    simp at hlen_wn
  | cons a rest =>
    rw [hwn] at hlen_wn
    simp only [List.length_cons] at hlen_wn
    have ht4 := shPruneAuxT_time base.output β a rest
    have hpr_ret := shPruneAuxT_ret base.output β a rest
    have hpr_len := shPruneAux_length_le base.output β a rest
    have ht5 := shExpireT_time n (shPruneAuxT base.output β a rest).ret
    simp only [TimeM.time_bind]
    rw [hpr_ret] at ht5 ⊢
    dsimp only [upd] at ht3
    nlinarith

/-! #### Ghost-Index Invariant and Correctness of Smooth Histogram -/

private noncomputable def shPruneGhost {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    (ℕ × SHInstance σ) → List (ℕ × SHInstance σ) → List (ℕ × SHInstance σ)
  | prev, [] => [prev]
  | prev, [last] => [prev, last]
  | prev, cur :: next :: rest =>
    by
      classical
      exact if (1 - β) * (output prev.2.state : ℝ) ≤ (output next.2.state : ℝ) then
        shPruneGhost output β prev (next :: rest)
      else
        prev :: shPruneGhost output β cur (next :: rest)

private theorem shPruneGhost_map_snd {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    ∀ (prev : ℕ × SHInstance σ) (tail : List (ℕ × SHInstance σ)),
      (shPruneGhost output β prev tail).map Prod.snd =
        shPruneAux output β prev.2 (tail.map Prod.snd)
  | prev, [] => rfl
  | prev, [last] => rfl
  | prev, cur :: next :: rest => by
    simp only [List.map_cons]
    unfold shPruneGhost shPruneAux
    classical
    split_ifs
    · simpa only [List.map_cons] using shPruneGhost_map_snd output β prev (next :: rest)
    · simpa only [List.map_cons] using
        congrArg (prev.2 :: ·) (shPruneGhost_map_snd output β cur (next :: rest))

private theorem shPruneGhost_ne_nil {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    ∀ (prev : ℕ × SHInstance σ) (tail : List (ℕ × SHInstance σ)),
      shPruneGhost output β prev tail ≠ []
  | _, [] => by simp [shPruneGhost]
  | _, [_] => by simp [shPruneGhost]
  | prev, cur :: next :: rest => by
    unfold shPruneGhost
    classical
    split_ifs
    · exact shPruneGhost_ne_nil output β prev (next :: rest)
    · exact List.cons_ne_nil _ _

private theorem shPruneGhost_head {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    ∀ (prev : ℕ × SHInstance σ) (tail : List (ℕ × SHInstance σ)),
      (shPruneGhost output β prev tail).head (shPruneGhost_ne_nil output β prev tail) = prev
  | _, [] => by simp [shPruneGhost]
  | _, [_] => by simp [shPruneGhost]
  | prev, cur :: next :: rest => by
    unfold shPruneGhost
    classical
    split_ifs
    · exact shPruneGhost_head output β prev (next :: rest)
    · rfl

private theorem shPruneGhost_getLast {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    ∀ (prev : ℕ × SHInstance σ) (tail : List (ℕ × SHInstance σ)),
      (shPruneGhost output β prev tail).getLast (shPruneGhost_ne_nil output β prev tail) =
        (prev :: tail).getLast (List.cons_ne_nil prev tail)
  | _, [] => by simp [shPruneGhost]
  | _, [_] => by simp [shPruneGhost]
  | prev, cur :: next :: rest => by
    unfold shPruneGhost
    classical
    split_ifs
    · simpa using shPruneGhost_getLast output β prev (next :: rest)
    · have ih := shPruneGhost_getLast output β cur (next :: rest)
      rw [List.getLast_cons (shPruneGhost_ne_nil output β cur (next :: rest)), ih]
      simp

private theorem shPruneGhost_sublist {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    ∀ (prev : ℕ × SHInstance σ) (tail : List (ℕ × SHInstance σ)),
      List.Sublist (shPruneGhost output β prev tail) (prev :: tail)
  | _, [] => List.Sublist.refl _
  | _, [_] => List.Sublist.refl _
  | prev, cur :: next :: rest => by
    unfold shPruneGhost
    classical
    split_ifs
    · exact (shPruneGhost_sublist output β prev (next :: rest)).trans
        (List.Sublist.cons_cons prev (List.Sublist.cons cur (List.Sublist.refl _)))
    · exact List.Sublist.cons_cons prev (shPruneGhost_sublist output β cur (next :: rest))

private theorem shPruneGhost_isChain_of_sublist {σ : Type*} (output : σ → ℕ) (β : ℝ)
    (G2 : List (ℕ × SHInstance σ))
    (R : (ℕ × SHInstance σ) → (ℕ × SHInstance σ) → Prop)
    (hclose : ∀ a b, a ∈ G2 → b ∈ G2 → a.1 < b.1 →
      (1 - β) * (output a.2.state : ℝ) ≤ (output b.2.state : ℝ) → R a b) :
    ∀ (prev : ℕ × SHInstance σ) (tail : List (ℕ × SHInstance σ)),
      List.Sublist (prev :: tail) G2 →
      (prev :: tail).Pairwise (fun a b ↦ a.1 < b.1) →
      (prev :: tail).IsChain R →
      (shPruneGhost output β prev tail).IsChain R
  | _, [], _, _, hc => hc
  | _, [_], _, _, hc => hc
  | prev, cur :: next :: rest, hsub, hp, hc => by
    unfold shPruneGhost
    classical
    split_ifs with hcond
    · have hstep : List.Sublist (prev :: next :: rest) (prev :: cur :: next :: rest) :=
        List.Sublist.cons_cons prev (List.Sublist.cons cur (List.Sublist.refl _))
      have hprev_mem : prev ∈ G2 := hsub.subset (by simp)
      have hnext_mem : next ∈ G2 := hsub.subset (by simp)
      have hlt_pn : prev.1 < next.1 := List.rel_of_pairwise_cons hp (by simp)
      have hc' : (prev :: next :: rest).IsChain R :=
        List.isChain_cons_cons.mpr
          ⟨hclose prev next hprev_mem hnext_mem hlt_pn hcond,
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).2⟩
      exact shPruneGhost_isChain_of_sublist output β G2 R hclose prev (next :: rest)
        (hstep.trans hsub) (hp.sublist hstep) hc'
    · have hsub' : List.Sublist (cur :: next :: rest) G2 :=
        (List.Sublist.cons prev (List.Sublist.refl _)).trans hsub
      have hc_tail := shPruneGhost_isChain_of_sublist output β G2 R hclose cur (next :: rest)
        hsub' (List.Pairwise.of_cons hp) (List.isChain_cons_cons.mp hc).2
      have hhd := shPruneGhost_head output β cur (next :: rest)
      cases hres : shPruneGhost output β cur (next :: rest) with
      | nil => exact absurd hres (shPruneGhost_ne_nil _ _ _ _)
      | cons u us =>
        simp only [hres, List.head_cons] at hhd
        rw [hres] at hc_tail
        subst hhd
        exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hc).1, hc_tail⟩

private theorem shPruneGhost_step_two_decay {σ : Type*} (output : σ → ℕ) (β : ℝ) :
    ∀ (prev : ℕ × SHInstance σ) (tail : List (ℕ × SHInstance σ)),
      (prev :: tail).Pairwise (fun a b ↦ output b.2.state ≤ output a.2.state) →
      ∀ i (hi : i + 2 < (shPruneGhost output β prev tail).length),
        (output ((shPruneGhost output β prev tail)[i + 2]).2.state : ℝ) <
          (1 - β) * (output ((shPruneGhost output β prev tail)[i]).2.state : ℝ)
  | _, [], _, i, hi => by simp [shPruneGhost] at hi
  | _, [_], _, i, hi => by simp [shPruneGhost] at hi
  | prev, cur :: next :: rest, hpair, i, hi => by
    unfold shPruneGhost at hi ⊢
    classical
    split_ifs at hi ⊢ with hcond
    · have hsub : List.Sublist (prev :: next :: rest) (prev :: cur :: next :: rest) :=
        List.Sublist.cons_cons prev (List.Sublist.cons cur (List.Sublist.refl _))
      exact shPruneGhost_step_two_decay output β prev (next :: rest) (hpair.sublist hsub) i hi
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ]
        have hlt : (output next.2.state : ℝ) < (1 - β) * (output prev.2.state : ℝ) := by
          linarith
        have hlen_r : 1 < (shPruneGhost output β cur (next :: rest)).length := by
          simp only [List.length_cons] at hi; omega
        have hsub := shPruneGhost_sublist output β cur (next :: rest)
        have hhd := shPruneGhost_head output β cur (next :: rest)
        obtain ⟨hd, tl, hres⟩ :=
          List.exists_cons_of_ne_nil (shPruneGhost_ne_nil output β cur (next :: rest))
        have hhd_eq : hd = cur := by
          have h1 := hhd
          simp only [hres, List.head_cons] at h1
          exact h1
        rw [hhd_eq] at hres
        have htl_pos : 0 < tl.length := by rw [hres, List.length_cons] at hlen_r; omega
        have htl_sub : List.Sublist tl (next :: rest) := by
          rw [hres] at hsub
          exact List.cons_sublist_cons.mp hsub
        have hmem : tl[0]'htl_pos ∈ next :: rest :=
          htl_sub.subset (List.getElem_mem htl_pos)
        have hle : output (tl[0]'htl_pos).2.state ≤ output next.2.state := by
          rcases List.mem_cons.mp hmem with heq | hmem'
          · rw [heq]
          · exact List.rel_of_pairwise_cons
              (List.Pairwise.of_cons (List.Pairwise.of_cons hpair)) hmem'
        have hget : (shPruneGhost output β cur (next :: rest))[1]'hlen_r = tl[0]'htl_pos := by
          simp [hres]
        rw [hget]
        have hle' : (output (tl[0]'htl_pos).2.state : ℝ) ≤ (output next.2.state : ℝ) := by
          exact_mod_cast hle
        exact lt_of_le_of_lt hle' hlt
      | succ k =>
        simp only [List.length_cons] at hi
        exact shPruneGhost_step_two_decay output β cur (next :: rest)
          (List.Pairwise.of_cons hpair) k (by omega)

private def shExpireGhost {σ : Type*} (n : ℕ) :
    List (ℕ × SHInstance σ) → List (ℕ × SHInstance σ)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if n ≤ b.2.age then shExpireGhost n (b :: rest) else a :: b :: rest

private theorem shExpireGhost_map_snd {σ : Type*} (n : ℕ) :
    ∀ G : List (ℕ × SHInstance σ),
      (shExpireGhost n G).map Prod.snd = shExpire n (G.map Prod.snd)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [List.map_cons]
    unfold shExpireGhost shExpire
    split_ifs
    · simpa only [List.map_cons] using shExpireGhost_map_snd n (b :: rest)
    · simp only [List.map_cons]

private theorem shExpireGhost_suffix {σ : Type*} (n : ℕ) :
    ∀ G : List (ℕ × SHInstance σ), shExpireGhost n G <:+ G
  | [] => List.suffix_refl _
  | [_] => List.suffix_refl _
  | a :: b :: rest => by
    unfold shExpireGhost
    split_ifs
    · exact (shExpireGhost_suffix n (b :: rest)).trans (List.suffix_cons a _)
    · exact List.suffix_refl _

private theorem shExpireGhost_ne_nil {σ : Type*} (n : ℕ) :
    ∀ {G : List (ℕ × SHInstance σ)}, G ≠ [] → shExpireGhost n G ≠ []
  | [], h => absurd rfl h
  | [_], _ => List.cons_ne_nil _ _
  | a :: b :: rest, _ => by
    unfold shExpireGhost
    split_ifs
    · exact shExpireGhost_ne_nil n (List.cons_ne_nil b rest)
    · exact List.cons_ne_nil _ _

private theorem shExpireGhost_getLast {σ : Type*} (n : ℕ) :
    ∀ {G : List (ℕ × SHInstance σ)} (hne : G ≠ []),
      (shExpireGhost n G).getLast (shExpireGhost_ne_nil n hne) = G.getLast hne
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: rest, _ => by
    unfold shExpireGhost
    split_ifs
    · exact (shExpireGhost_getLast n (List.cons_ne_nil b rest)).trans
        (List.getLast_cons (List.cons_ne_nil b rest)).symm
    · rfl

private theorem shExpireGhost_second_active {σ : Type*} (n : ℕ) :
    ∀ {G : List (ℕ × SHInstance σ)} (h : 1 < (shExpireGhost n G).length),
      ((shExpireGhost n G)[1]).2.age < n
  | [], h => by simp [shExpireGhost] at h
  | [_], h => by simp [shExpireGhost] at h
  | a :: b :: rest, h => by
    unfold shExpireGhost at h ⊢
    split_ifs at h ⊢ with hge
    · exact shExpireGhost_second_active n h
    · simpa using Nat.lt_of_not_le hge

private theorem shExpireGhost_head_eq_of_lt {σ : Type*} (n : ℕ) :
    ∀ {G : List (ℕ × SHInstance σ)},
      (∀ p ∈ G, p.2.age < n) → shExpireGhost n G = G
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hall => by
    unfold shExpireGhost
    have hb : b.2.age < n := hall b (by simp)
    simp [not_le.mpr hb]

private theorem shExpireGhost_head_expired {σ : Type*} (n : ℕ) :
    ∀ {G : List (ℕ × SHInstance σ)} (hne : G ≠ []),
      n ≤ (G.head hne).2.age →
      n ≤ ((shExpireGhost n G).head (shExpireGhost_ne_nil n hne)).2.age
  | [], h, _ => absurd rfl h
  | [_], _, h => h
  | a :: b :: rest, _, h => by
    unfold shExpireGhost
    split_ifs with hge
    · exact shExpireGhost_head_expired n (List.cons_ne_nil b rest) hge
    · exact h

private def shAdjRel {γ : Type*} (β : ℝ) (f : List γ → ℕ) (s : List γ) (d₁ d₂ : ℕ) : Prop :=
  d₂ = d₁ + 1 ∨
    ∃ k, d₂ < k ∧ k ≤ s.length ∧
      (1 - β) * (f ((s.take k).drop d₁) : ℝ) ≤ (f ((s.take k).drop d₂) : ℝ)

private theorem shAdjRel_append_singleton {γ : Type*} {β : ℝ} {f : List γ → ℕ}
    {s : List γ} {x : γ} {d₁ d₂ : ℕ} (h : shAdjRel β f s d₁ d₂) :
    shAdjRel β f (s ++ [x]) d₁ d₂ := by
  rcases h with h1 | ⟨k, hk1, hk2, hbound⟩
  · exact Or.inl h1
  · refine Or.inr ⟨k, hk1, by rw [List.length_append]; omega, ?_⟩
    rwa [List.take_append_of_le_length hk2]

private structure SHGhostInv {σ γ : Type*} (n : ℕ) (β : ℝ) (f : List γ → ℕ)
    (base : Cslib.Streaming.Algorithm σ γ ℕ) (s : List γ) (G : List (ℕ × SHInstance σ)) : Prop where
  ne_nil : G ≠ []
  pairwise_lt : G.Pairwise (fun a b ↦ a.1 < b.1)
  last_eq : (G.getLast ne_nil).1 = s.length - 1
  elem_ok : ∀ p ∈ G, p.1 < s.length ∧
    p.2.state = base.state (s.drop p.1) ∧
    p.2.age = min (s.length - 1 - p.1) n
  head_small : s.length ≤ n → (G.head ne_nil).1 = 0
  head_expired : n < s.length →
    (G.head ne_nil).1 < s.length - n ∧
      ∃ h1 : 1 < G.length, s.length - n ≤ (G[1]).1
  adj_chain : G.IsChain (fun a b ↦ shAdjRel β f s a.1 b.1)
  step_two_decay : ∀ i (hi : i + 2 < G.length),
    (f (s.drop (G[i + 2]).1) : ℝ) < (1 - β) * (f (s.drop (G[i]).1) : ℝ)

private theorem shAlg_ghost_invariant {σ γ : Type*} {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    {f : List γ → ℕ} (hf : IsSmooth α β f) (base : Cslib.Streaming.Algorithm σ γ ℕ)
    (hbase : ∀ w, base.run w = f w) :
    ∀ s : List γ, s ≠ [] →
      ∃ G : List (ℕ × SHInstance σ),
        G.map Prod.snd = (shAlg n β base).state s ∧ SHGhostInv n β f base s G := by
  intro s hs
  induction s using List.reverseRecOn with
  | nil => exact absurd rfl hs
  | append_singleton s x ih =>
    by_cases hs0 : s = []
    · subst hs0
      refine ⟨[(0, { state := base.update base.init x, age := 0 })], ?_, ?_⟩
      · simp [Cslib.Streaming.Algorithm.state, shAlg, shUpdate, shPrune, shPruneAux]
      · refine ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          exact ⟨by simp, rfl, by simp⟩
        · intro _; rfl
        · intro hgt; simp at hgt; omega
        · exact List.isChain_singleton _
        · intro i hi; simp at hi
    · obtain ⟨G, hG_map, hInv⟩ := ih hs0
      have hs_pos : 0 < s.length := List.length_pos_of_ne_nil hs0
      set s' := s ++ [x]
      have hs'_len : s'.length = s.length + 1 := by simp [s']
      set G1 : List (ℕ × SHInstance σ) :=
        G.map fun p ↦ (p.1, { state := base.update p.2.state x, age := min (p.2.age + 1) n })
      set G2 : List (ℕ × SHInstance σ) :=
        G1 ++ [(s.length, { state := base.update base.init x, age := 0 })]
      have hG2_map : G2.map Prod.snd =
          ((shAlg n β base).state s).map (fun inst ↦
            ({ state := base.update inst.state x, age := min (inst.age + 1) n } : SHInstance σ)) ++
            [{ state := base.update base.init x, age := 0 }] := by
        rw [← hG_map]
        simp [G2, G1, List.map_map, Function.comp_def]
      have hG2_ne : G2 ≠ [] := by simp [G2]
      have hG2_elem : ∀ p ∈ G2, p.1 < s'.length ∧
          p.2.state = base.state (s'.drop p.1) ∧
          p.2.age = min (s'.length - 1 - p.1) n := by
        intro p hp
        simp only [G2, G1, List.mem_append, List.mem_map, List.mem_singleton] at hp
        rcases hp with ⟨q, hqG, rfl⟩ | rfl
        · obtain ⟨hq_lt, hq_st, hq_age⟩ := hInv.elem_ok q hqG
          refine ⟨by omega, ?_, ?_⟩
          · dsimp only
            rw [hq_st, List.drop_append, Nat.sub_eq_zero_of_le (le_of_lt hq_lt), List.drop_zero,
              Cslib.Streaming.Algorithm.state_append]
            rfl
          · dsimp only
            rw [hq_age]
            omega
        · refine ⟨by omega, ?_, ?_⟩
          · dsimp only
            rw [List.drop_append, List.drop_eq_nil_of_le le_rfl, Nat.sub_self, List.drop_zero,
              List.nil_append]
            rfl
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
      have hG2_pair_val :
          G2.Pairwise (fun a b ↦ base.output b.2.state ≤ base.output a.2.state) := by
        refine hG2_pair_lt.imp_of_mem fun {a b} ha hb hlt ↦ ?_
        have ha_st := (hG2_elem a ha).2.1
        have hb_st := (hG2_elem b hb).2.1
        change base.output b.2.state ≤ base.output a.2.state
        rw [ha_st, hb_st]
        change base.run (s'.drop b.1) ≤ base.run (s'.drop a.1)
        rw [hbase, hbase]
        have hsuf : s'.drop b.1 <:+ s'.drop a.1 := by
          have hsplit : (s'.drop a.1).drop (b.1 - a.1) = s'.drop b.1 := by
            rw [List.drop_drop]; congr 1; omega
          rw [← hsplit]; exact List.drop_suffix _ _
        exact hf.mono_suffix hsuf
      have hG1_ne : G1 ≠ [] := by simp [G1, hInv.ne_nil]
      have hG2_chain : G2.IsChain (fun a b ↦ shAdjRel β f s' a.1 b.1) := by
        have hG1_chain : G1.IsChain (fun a b ↦ shAdjRel β f s' a.1 b.1) := by
          rw [List.isChain_map]
          exact hInv.adj_chain.imp (fun _ _ h ↦ shAdjRel_append_singleton h)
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
        set G3 := shPruneGhost base.output β hd tl
        set G4 := shExpireGhost n G3
        have hG3_sub : List.Sublist G3 G2 := by rw [hG2_cons]; exact shPruneGhost_sublist _ _ _ _
        have hG4_suf : G4 <:+ G3 := shExpireGhost_suffix n G3
        have hG4_sub : List.Sublist G4 G2 := hG4_suf.sublist.trans hG3_sub
        have hG3_ne : G3 ≠ [] := shPruneGhost_ne_nil _ _ _ _
        have hG4_ne : G4 ≠ [] := shExpireGhost_ne_nil n hG3_ne
        refine ⟨G4, ?_, ?_⟩
        · rw [Cslib.Streaming.Algorithm.state_append]
          change G4.map Prod.snd = shUpdate n β base ((shAlg n β base).state s) x
          unfold shUpdate
          dsimp only
          rw [← hG2_map, hG2_cons, List.map_cons, shPrune]
          rw [← shPruneGhost_map_snd, ← shExpireGhost_map_snd]
        · have hG4_elem : ∀ p ∈ G4, p.1 < s'.length ∧
              p.2.state = base.state (s'.drop p.1) ∧
              p.2.age = min (s'.length - 1 - p.1) n :=
            fun p hp ↦ hG2_elem p (hG4_sub.subset hp)
          have hG3_last : (G3.getLast hG3_ne).1 = s'.length - 1 := by
            have h1 := shPruneGhost_getLast base.output β hd tl
            have h2 : (hd :: tl).getLast (List.cons_ne_nil hd tl) = G2.getLast hG2_ne := by
              simp [hG2_cons]
            rw [h1, h2]
            simp [G2, s']
          have hG4_last : (G4.getLast hG4_ne).1 = s'.length - 1 := by
            rw [shExpireGhost_getLast n hG3_ne, hG3_last]
          have hG2_head : hd.1 = (G.head hInv.ne_nil).1 := by
            have h1 : G2.head hG2_ne = G1.head hG1_ne := List.head_append_of_ne_nil hG1_ne
            rw [List.head_map] at h1
            have h2 : G2.head hG2_ne = hd := by simp [hG2_cons]
            rw [← h2, h1]
          have hG3_head : (G3.head hG3_ne).1 = (G.head hInv.ne_nil).1 := by
            rw [shPruneGhost_head, hG2_head]
          have hG3_chain : G3.IsChain (fun a b ↦ shAdjRel β f s' a.1 b.1) := by
            refine shPruneGhost_isChain_of_sublist base.output β G2
              (fun a b ↦ shAdjRel β f s' a.1 b.1) ?_ hd tl (by rw [← hG2_cons])
              (by rwa [← hG2_cons]) (by rwa [← hG2_cons])
            intro a b ha hb _ hle
            refine Or.inr ⟨s'.length, (hG2_elem b hb).1, le_rfl, ?_⟩
            rw [List.take_length]
            rw [(hG2_elem a ha).2.1, (hG2_elem b hb).2.1] at hle
            change (1 - β) * (base.run (s'.drop a.1) : ℝ) ≤ (base.run (s'.drop b.1) : ℝ) at hle
            rwa [hbase, hbase] at hle
          have hG4_chain : G4.IsChain (fun a b ↦ shAdjRel β f s' a.1 b.1) := by
            obtain ⟨P, hP⟩ := hG4_suf
            rw [← hP] at hG3_chain
            exact (List.isChain_append.mp hG3_chain).2.1
          have hG3_decay : ∀ i (hi : i + 2 < G3.length),
              (f (s'.drop (G3[i + 2]).1) : ℝ) < (1 - β) * (f (s'.drop (G3[i]).1) : ℝ) := by
            intro i hi
            have hdec := shPruneGhost_step_two_decay base.output β hd tl
              (by rwa [← hG2_cons]) i hi
            have h1 := (hG2_elem (G3[i + 2]) (hG3_sub.subset (List.getElem_mem hi))).2.1
            have h2 := (hG2_elem (G3[i]) (hG3_sub.subset (List.getElem_mem (by omega)))).2.1
            rw [h1, h2] at hdec
            change (base.run (s'.drop (G3[i + 2]).1) : ℝ) <
              (1 - β) * (base.run (s'.drop (G3[i]).1) : ℝ) at hdec
            rwa [hbase, hbase] at hdec
          have hG4_decay : ∀ i (hi : i + 2 < G4.length),
              (f (s'.drop (G4[i + 2]).1) : ℝ) < (1 - β) * (f (s'.drop (G4[i]).1) : ℝ) := by
            obtain ⟨P, hP⟩ := hG4_suf
            intro i hi
            have hlen3 : P.length + G4.length = G3.length := by
              rw [← hP, List.length_append]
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
            have hG4_eq : G4 = G3 := shExpireGhost_head_eq_of_lt n hall_lt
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
              shExpireGhost_head_expired n hG3_ne hG3_hd_age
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
              shExpireGhost_second_active n hG4_len
            have hG4_snd_ge : s'.length - n ≤ (G4[1]'hG4_len).1 := by
              rw [(hG4_elem (G4[1]'hG4_len) (List.getElem_mem hG4_len)).2.2] at hG4_snd_age
              omega
            exact ⟨hG4_hd_lt, hG4_len, hG4_snd_ge⟩

/-- Core correctness theorem for the Smooth Histogram algorithm (Section 3):
for any `(α, β)`-smooth function `f`, window size `n ≥ 1`, and exact base algorithm `base`,
the Smooth Histogram maintains a one-sided `(1 - α)`-approximation
`(1 - α) f(W_t) ≤ shAlg.run s ≤ f(W_t)` at every time step. -/
theorem shAlg_approx {σ γ : Type*} {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    {f : List γ → ℕ} (hf : IsSmooth α β f) (base : Cslib.Streaming.Algorithm σ γ ℕ)
    (hbase : ∀ w, base.run w = f w) (hf_nil : f [] = 0) (s : List γ) :
    (1 - α) * (f (activeWindow n s) : ℝ) ≤ ((shAlg n β base).run s : ℝ) ∧
      ((shAlg n β base).run s : ℝ) ≤ (f (activeWindow n s) : ℝ) := by
  by_cases hs : s = []
  · subst hs
    simp [Cslib.Streaming.Algorithm.run, Cslib.Streaming.Algorithm.state, shAlg, hf_nil]
  · obtain ⟨G, hG_map, hInv⟩ := shAlg_ghost_invariant hn hf base hbase s hs
    have hrun : (shAlg n β base).run s = shOutput n base.output (G.map Prod.snd) := by
      rw [Cslib.Streaming.Algorithm.run, ← hG_map]; rfl
    rw [hrun]
    by_cases hsn : s.length ≤ n
    · have hhd0 := hInv.head_small hsn
      have hhd_age : (G.head hInv.ne_nil).2.age < n := by
        rw [(hInv.elem_ok _ (List.head_mem hInv.ne_nil)).2.2, hhd0]; omega
      have hout : shOutput n base.output (G.map Prod.snd) = f (activeWindow n s) := by
        cases G with
        | nil => exact absurd rfl hInv.ne_nil
        | cons a tl =>
          simp only [List.head_cons] at hhd0 hhd_age
          have hast := (hInv.elem_ok a (by simp)).2.1
          cases tl with
          | nil =>
            simp only [List.map_cons, List.map_nil, shOutput]
            rw [hast, hhd0, List.drop_zero]
            change base.run s = f (activeWindow n s)
            rw [hbase, activeWindow_eq_self hsn]
          | cons b tl' =>
            simp only [List.map_cons, shOutput, hhd_age, ↓reduceIte]
            rw [hast, hhd0, List.drop_zero]
            change base.run s = f (activeWindow n s)
            rw [hbase, activeWindow_eq_self hsn]
      rw [hout]
      have hα : 0 ≤ α := le_trans (le_of_lt hf.beta_pos) hf.beta_le_alpha
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (f (activeWindow n s))], le_rfl⟩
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
          have hout : shOutput n base.output ((a :: b :: tl').map Prod.snd) = f (s.drop b.1) := by
            simp only [List.map_cons, shOutput, ha_age, lt_irrefl, ↓reduceIte]
            rw [hb_st]
            exact hbase (s.drop b.1)
          rw [hout]
          have hW_suf_a : activeWindow n s <:+ s.drop a.1 :=
            activeWindow_isSuffix_drop (by omega)
          have hb_suf_W : s.drop b.1 <:+ activeWindow n s :=
            drop_isSuffix_activeWindow hsnd_ge
          have hhi : (f (s.drop b.1) : ℝ) ≤ (f (activeWindow n s) : ℝ) := by
            exact_mod_cast hf.mono_suffix hb_suf_W
          have hlo : (1 - α) * (f (activeWindow n s) : ℝ) ≤ (f (s.drop b.1) : ℝ) := by
            have hadj : shAdjRel β f s a.1 b.1 := (List.isChain_cons_cons.mp hInv.adj_chain).1
            rcases hadj with hsucc | ⟨k, hk1, hk2, hbound⟩
            · have hb_eq : b.1 = s.length - n := by omega
              rw [hb_eq]
              change (1 - α) * (f (s.drop (s.length - n)) : ℝ) ≤ (f (s.drop (s.length - n)) : ℝ)
              have hα : 0 ≤ α := le_trans (le_of_lt hf.beta_pos) hf.beta_le_alpha
              nlinarith [Nat.cast_nonneg (α := ℝ) (f (s.drop (s.length - n)))]
            · have hba_lt : a.1 < b.1 := List.rel_of_pairwise_cons hInv.pairwise_lt (by simp)
              have htk_suf : (s.take k).drop b.1 <:+ (s.take k).drop a.1 := by
                have hsplit : ((s.take k).drop a.1).drop (b.1 - a.1) = (s.take k).drop b.1 := by
                  rw [List.drop_drop]; congr 1; omega
                rw [← hsplit]; exact List.drop_suffix _ _
              have hext := hf.ext_stable (s.drop k) htk_suf hbound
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
              have hmono : (f (activeWindow n s) : ℝ) ≤ (f (s.drop a.1) : ℝ) := by
                exact_mod_cast hf.mono_suffix hW_suf_a
              calc (1 - α) * (f (activeWindow n s) : ℝ)
                  ≤ (1 - α) * (f (s.drop a.1) : ℝ) :=
                    mul_le_mul_of_nonneg_left hmono (by linarith [hf.alpha_lt_one])
                _ ≤ (f (s.drop b.1) : ℝ) := hext
          exact ⟨hlo, hhi⟩

/-- Effective value bound `B' = ⌈B / (1 - α)⌉₊` satisfied by every maintained Smooth Histogram
instance (including the single expired sentinel `I_1`). -/
noncomputable def shValueBound (B : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil ((B : ℝ) / (1 - α))

/-- Maximum number of maintained Smooth Histogram instances:
`4 + 2 * ⌊β⁻¹ * log (max 1 (shValueBound B α))⌋₊`. -/
noncomputable def shMaxInstances (B : ℕ) (α β : ℝ) : ℕ :=
  4 + 2 * ⌊β⁻¹ * Real.log (max 1 (shValueBound B α : ℝ))⌋₊

/-- Every maintained instance in `shAlg` has value at most `shValueBound B α` and capped age
at most `n`, and the total number of maintained instances is at most `shMaxInstances B α β`. -/
theorem shAlg_state_bounds {σ γ : Type*} {n B : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    {f : List γ → ℕ} (hf : IsSmooth α β f) (hB : ∀ A : List γ, A.length ≤ n + 1 → f A ≤ B)
    (base : Cslib.Streaming.Algorithm σ γ ℕ) (hbase : ∀ w, base.run w = f w) (s : List γ) :
    ((shAlg n β base).state s).length ≤ shMaxInstances B α β ∧
      ∀ inst ∈ (shAlg n β base).state s,
        inst.age ≤ n ∧ ∃ w : List γ, w.length ≤ s.length ∧
          f w ≤ shValueBound B α ∧ inst.state = base.state w := by
  by_cases hs : s = []
  · subst hs
    simp [Cslib.Streaming.Algorithm.state, shAlg, shMaxInstances]
  · obtain ⟨G, hG_map, hInv⟩ := shAlg_ghost_invariant hn hf base hbase s hs
    have h1α : 0 < 1 - α := by linarith [hf.alpha_lt_one]
    have hB_le : B ≤ shValueBound B α := by
      have hle : (B : ℝ) ≤ (B : ℝ) / (1 - α) := by
        rw [le_div_iff₀ h1α]
        have hα : 0 ≤ α := le_trans (le_of_lt hf.beta_pos) hf.beta_le_alpha
        nlinarith [Nat.cast_nonneg (α := ℝ) B]
      exact_mod_cast hle.trans (Nat.le_ceil ((B : ℝ) / (1 - α)))
    have hhd_val : f (s.drop (G.head hInv.ne_nil).1) ≤ shValueBound B α := by
      by_cases hsn : s.length ≤ n
      · have hlen : (s.drop (G.head hInv.ne_nil).1).length ≤ n + 1 := by
          rw [List.length_drop]; omega
        exact (hB _ hlen).trans hB_le
      · have hgt : n < s.length := by omega
        obtain ⟨hhd_lt, hG_len, hsnd_ge⟩ := hInv.head_expired hgt
        cases G with
        | nil => exact absurd rfl hInv.ne_nil
        | cons a tl =>
          cases tl with
          | nil => simp at hG_len
          | cons b tl' =>
            simp only [List.head_cons] at hhd_lt ⊢
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hsnd_ge
            have hadj : shAdjRel β f s a.1 b.1 := (List.isChain_cons_cons.mp hInv.adj_chain).1
            rcases hadj with hsucc | ⟨k, hk1, hk2, hbound⟩
            · have hlen : (s.drop a.1).length ≤ n + 1 := by rw [List.length_drop]; omega
              exact (hB _ hlen).trans hB_le
            · have hba_lt : a.1 < b.1 := List.rel_of_pairwise_cons hInv.pairwise_lt (by simp)
              have htk_suf : (s.take k).drop b.1 <:+ (s.take k).drop a.1 := by
                have hsplit : ((s.take k).drop a.1).drop (b.1 - a.1) = (s.take k).drop b.1 := by
                  rw [List.drop_drop]; congr 1; omega
                rw [← hsplit]; exact List.drop_suffix _ _
              have hext := hf.ext_stable (s.drop k) htk_suf hbound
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
              have hb_len : (s.drop b.1).length ≤ n + 1 := by rw [List.length_drop]; omega
              have hb_B : (f (s.drop b.1) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB _ hb_len
              have hdiv : (f (s.drop a.1) : ℝ) ≤ (B : ℝ) / (1 - α) := by
                rw [le_div_iff₀ h1α]
                linarith
              exact_mod_cast hdiv.trans (Nat.le_ceil _)
    have hall_val : ∀ p ∈ G, f (s.drop p.1) ≤ shValueBound B α := by
      intro p hp
      have hge : (G.head hInv.ne_nil).1 ≤ p.1 := by
        cases G with
        | nil => exact absurd rfl hInv.ne_nil
        | cons a tl =>
          simp only [List.head_cons]
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_rfl
          · exact le_of_lt (List.rel_of_pairwise_cons hInv.pairwise_lt hp')
      have hsuf : s.drop p.1 <:+ s.drop (G.head hInv.ne_nil).1 := by
        have hsplit : (s.drop (G.head hInv.ne_nil).1).drop (p.1 - (G.head hInv.ne_nil).1) =
            s.drop p.1 := by
          rw [List.drop_drop]; congr 1; omega
        rw [← hsplit]; exact List.drop_suffix _ _
      exact (hf.mono_suffix hsuf).trans hhd_val
    have hvals_pair : (G.map fun p ↦ f (s.drop p.1)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]
      refine hInv.pairwise_lt.imp fun {a b} hlt ↦ ?_
      have hsuf : s.drop b.1 <:+ s.drop a.1 := by
        have hsplit : (s.drop a.1).drop (b.1 - a.1) = s.drop b.1 := by
          rw [List.drop_drop]; congr 1; omega
        rw [← hsplit]; exact List.drop_suffix _ _
      exact hf.mono_suffix hsuf
    have hlen_bound : G.length ≤ shMaxInstances B α β := by
      have hβ1 : β < 1 := lt_of_le_of_lt hf.beta_le_alpha hf.alpha_lt_one
      have hdec := length_le_of_step_two_decay hf.beta_pos hβ1 (B := shValueBound B α)
        hvals_pair
        (fun x hx ↦ by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hall_val p hp)
        (fun i hi ↦ by
          rw [List.length_map] at hi
          simpa [List.getElem_map] using hInv.step_two_decay i hi)
      simpa [List.length_map, shMaxInstances] using hdec
    rw [← hG_map]
    refine ⟨by rwa [List.length_map], ?_⟩
    intro inst hinst
    obtain ⟨p, hpG, rfl⟩ := List.mem_map.mp hinst
    obtain ⟨_, hp_st, hp_age⟩ := hInv.elem_ok p hpG
    refine ⟨by rw [hp_age]; exact Nat.min_le_right _ _, s.drop p.1,
      List.length_drop.trans_le (Nat.sub_le _ _), hall_val p hpG, hp_st⟩

/-- Explicit bit-space bound for Smooth Histogram (`SpaceLE`) under a value-bounded base
algorithm state space of size `≤ 2 ^ g` (holds uniformly for ALL stream lengths `m`). -/
theorem shAlg_spaceLE_of_valueBound {σ γ : Type*} {n B g m : ℕ} (hn : 1 ≤ n)
    {α β : ℝ} {f : List γ → ℕ} (hf : IsSmooth α β f)
    (hB : ∀ A : List γ, A.length ≤ n + 1 → f A ≤ B)
    (base : Cslib.Streaming.Algorithm σ γ ℕ) (hbase : ∀ w, base.run w = f w)
    (T : Finset σ) (hT_sub : ∀ w : List γ, f w ≤ shValueBound B α → base.state w ∈ T)
    (hT_card : T.card ≤ 2 ^ g) :
    (shAlg n β base).SpaceLE m (shMaxInstances B α β * (g + Nat.clog 2 (n + 1) + 1)) := by
  classical
  let E : Finset (SHInstance σ) :=
    (T ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image fun p ↦ ⟨p.1, p.2.1⟩
  have hE_card : E.card ≤ 2 ^ (g + Nat.clog 2 (n + 1)) := by
    have h1 : E.card ≤ T.card * (n + 1) := by
      calc E.card
          ≤ (T ×ˢ (Finset.univ : Finset (Fin (n + 1)))).card := Finset.card_image_le
        _ = T.card * (n + 1) := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h2 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    calc E.card
        ≤ T.card * (n + 1) := h1
      _ ≤ 2 ^ g * 2 ^ Nat.clog 2 (n + 1) := Nat.mul_le_mul hT_card h2
      _ = 2 ^ (g + Nat.clog 2 (n + 1)) := (pow_add 2 g _).symm
  obtain ⟨S, hS_mem, hS_card⟩ := exists_finset_lists_card_le E hE_card (shMaxInstances B α β)
  refine Cslib.Streaming.Algorithm.spaceLE_of_subset_finset (T := S) ?_ hS_card
  rintro _ ⟨s, _, rfl⟩
  obtain ⟨hlen, hinsts⟩ := shAlg_state_bounds hn hf hB base hbase s
  refine Finset.mem_coe.mpr (hS_mem _ hlen fun inst hinst ↦ ?_)
  obtain ⟨hage, w, _, hfw, hst⟩ := hinsts inst hinst
  refine Finset.mem_image.mpr ⟨(inst.state, ⟨inst.age, Nat.lt_succ_of_le hage⟩),
    Finset.mem_product.mpr ⟨by rw [hst]; exact hT_sub w hfw, Finset.mem_univ _⟩, ?_⟩
  ext <;> rfl

/-- **Theorem 3.2 (Braverman and Ostrovsky 2007, `thm:SH`, explicit non-asymptotic form)**:
for any `(α, β)`-smooth function `f` with `f [] = 0`, window bound `B` on intervals of length
at most `n + 1`, and an exact base algorithm using at most `g` bits of state (on intervals with
`f ≤ ⌈B / (1 - α)⌉₊`) and at most `h` operations per update, the Smooth Histogram maintains a
`(1 ± α)`-approximation of `f` over sliding windows of size `n ≥ 1`, using at most
`shMaxInstances B α β * (g + Nat.clog 2 (n + 1) + 1)` bits of space (for all stream lengths `m`)
and at most `(shMaxInstances B α β + 1) * (h + 4) + 1` operations per update. -/
theorem braverman_ostrovsky_smooth_histogram {σ γ : Type*} {n B g h : ℕ}
    (hn : 1 ≤ n) {α β : ℝ} {f : List γ → ℕ} (hf : IsSmooth α β f) (hf_nil : f [] = 0)
    (hB : ∀ A : List γ, A.length ≤ n + 1 → f A ≤ B)
    (base : Cslib.Streaming.Algorithm σ γ ℕ) (hbase : ∀ w, base.run w = f w)
    (baseUpdateT : σ → γ → TimeM ℕ σ)
    (hret : ∀ st x, (baseUpdateT st x).ret = base.update st x)
    (htime : ∀ st x, (baseUpdateT st x).time ≤ h)
    (T : Finset σ) (hT_sub : ∀ w : List γ, f w ≤ shValueBound B α → base.state w ∈ T)
    (hT_card : T.card ≤ 2 ^ g) :
    (∀ s : List γ, IsApprox α (f (activeWindow n s)) ((shAlg n β base).run s)) ∧
    (∀ m : ℕ, (shAlg n β base).SpaceLE m
      (shMaxInstances B α β * (g + Nat.clog 2 (n + 1) + 1))) ∧
    (∀ s : List γ, ∀ x : γ,
      (shUpdateT n β base baseUpdateT ((shAlg n β base).state s) x).ret =
        (shAlg n β base).state (s ++ [x]) ∧
      (shUpdateT n β base baseUpdateT ((shAlg n β base).state s) x).time ≤
        (shMaxInstances B α β + 1) * (h + 4) + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨hlo, hhi⟩ := shAlg_approx hn hf base hbase hf_nil s
    exact isApprox_of_one_sided (le_trans (le_of_lt hf.beta_pos) hf.beta_le_alpha)
      (Nat.cast_nonneg _) hlo hhi
  · intro m
    exact shAlg_spaceLE_of_valueBound hn hf hB base hbase T hT_sub hT_card
  · intro s x
    have hret_eq : (shUpdateT n β base baseUpdateT ((shAlg n β base).state s) x).ret =
        (shAlg n β base).state (s ++ [x]) := by
      rw [shUpdateT_ret n β base baseUpdateT hret, Cslib.Streaming.Algorithm.state_append]
      rfl
    have hlen := (shAlg_state_bounds hn hf hB base hbase s).1
    have ht := shUpdateT_time_le n β base baseUpdateT hret htime ((shAlg n β base).state s) x
    exact ⟨hret_eq, ht.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hlen 1)) 1)⟩

/-- Asymptotic form of **Theorem 3.2 (`thm:SH`, Braverman and Ostrovsky 2007)**:
for any fixed `0 < β ≤ α < 1`, polynomial bound `B(n) ≤ C * (n + 1)^d`, base space `g(n)`,
and base update time `h(n) ≥ 1`, the Smooth Histogram space bound is
`O(β⁻¹ * (g(n) + log n) * log n)` bits and its update time bound is
`O(β⁻¹ * h(n) * log n)` operations as `n → ∞`. -/
theorem braverman_ostrovsky_smooth_histogram_asymptotic {α β : ℝ}
    (hβ0 : 0 < β) (hβα : β ≤ α) (hα1 : α < 1)
    {C d : ℕ} (hC : 1 ≤ C) (B g h : ℕ → ℕ)
    (hB_poly : ∀ n, B n ≤ C * (n + 1) ^ d) (hh_pos : ∀ n, 1 ≤ h n) :
    ((fun n : ℕ ↦ ((shMaxInstances (B n) α β * (g n + Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ))
        =O[atTop]
      fun n : ℕ ↦ β⁻¹ * ((g n : ℝ) + Real.log (n : ℝ)) * Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦ (((shMaxInstances (B n) α β + 1) * (h n + 4) + 1 : ℕ) : ℝ))
        =O[atTop]
      fun n : ℕ ↦ β⁻¹ * (h n : ℝ) * Real.log (n : ℝ)) := by
  have h1α : 0 < 1 - α := by linarith
  have hK : 1 ≤ (1 - α)⁻¹ := by
    rw [one_le_inv₀ h1α]
    have hα0 : 0 ≤ α := le_trans (le_of_lt hβ0) hβα
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : ℝ := Real.log ((1 - α)⁻¹ * C + 1) / Real.log 2 + 2 * d + 1
  have hA_nn : 0 ≤ A := by
    have hKC : 1 ≤ (1 - α)⁻¹ * C + 1 := by
      have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      nlinarith
    have := Real.log_nonneg hKC
    positivity
  have hQ_bound : ∀ n : ℕ, 2 ≤ n →
      (shMaxInstances (B n) α β : ℝ) ≤ (4 / Real.log 2 + 2 * A) * (β⁻¹ * Real.log (n : ℝ)) := by
    intro n hn
    have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hB_le : (shValueBound (B n) α : ℝ) ≤
        (Nat.ceil ((1 - α)⁻¹ * ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℝ) := by
      exact_mod_cast Nat.ceil_mono (by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB_poly n)
          (inv_nonneg.mpr (le_of_lt h1α)))
    have hlog_B : Real.log (max 1 (shValueBound (B n) α : ℝ)) ≤ A * Real.log (n : ℝ) := by
      calc Real.log (max 1 (shValueBound (B n) α : ℝ))
          ≤ Real.log (max 1 ((Nat.ceil ((1 - α)⁻¹ *
              ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℕ) : ℝ)) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
              (max_le (le_max_left _ _) (hB_le.trans (le_max_right _ _)))
        _ ≤ A * Real.log (n : ℝ) := real_log_poly_le (d := d) hC hK hn
    have hfl : (⌊β⁻¹ * Real.log (max 1 (shValueBound (B n) α : ℝ))⌋₊ : ℝ) ≤
        β⁻¹ * (A * Real.log (n : ℝ)) := by
      have hnn : 0 ≤ β⁻¹ * Real.log (max 1 (shValueBound (B n) α : ℝ)) :=
        mul_nonneg (inv_nonneg.mpr (le_of_lt hβ0)) (Real.log_nonneg (le_max_left _ _))
      exact (Nat.floor_le hnn).trans
        (mul_le_mul_of_nonneg_left hlog_B (inv_nonneg.mpr (le_of_lt hβ0)))
    have hβ_ge : 1 ≤ β⁻¹ := (one_le_inv₀ hβ0).mpr (le_of_lt (lt_of_le_of_lt hβα hα1))
    have h4 : (4 : ℝ) ≤ (4 / Real.log 2) * (β⁻¹ * Real.log (n : ℝ)) := by
      have h1 : (1 : ℝ) ≤ β⁻¹ * (Real.log (n : ℝ) / Real.log 2) := by
        have h2 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlog_n
        nlinarith
      calc (4 : ℝ) = 4 * 1 := (mul_one _).symm
        _ ≤ 4 * (β⁻¹ * (Real.log (n : ℝ) / Real.log 2)) := by linarith
        _ = (4 / Real.log 2) * (β⁻¹ * Real.log (n : ℝ)) := by ring
    simp only [shMaxInstances, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(4 / Real.log 2 + 2 * A) * (2 / Real.log 2 + 2 / Real.log 2 + 1), ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_n
    have hclog : (Nat.clog 2 (n + 1) : ℝ) ≤ 1 + 2 * Real.log (n : ℝ) / Real.log 2 := by
      have h1 := clog_two_le_real_log (m := n + 1) (by omega)
      have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; nlinarith
      have h2 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        calc Real.log ((n + 1 : ℕ) : ℝ)
            ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hn1
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      have h3 : Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right h2 (le_of_lt hlog2)
      linarith
    have hfactor : ((g n : ℝ) + (Nat.clog 2 (n + 1) : ℝ) + 1) ≤
        (2 / Real.log 2 + 2 / Real.log 2 + 1) * ((g n : ℝ) + Real.log (n : ℝ)) := by
      have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      have hg_nn : (0 : ℝ) ≤ (g n : ℝ) := Nat.cast_nonneg _
      have hc_nn : (0 : ℝ) ≤ (2 / Real.log 2 + 2 / Real.log 2) * (g n : ℝ) := by positivity
      have h2eq : 2 * Real.log (n : ℝ) / Real.log 2 = (2 / Real.log 2) * Real.log (n : ℝ) := by ring
      linarith
    have hQ := hQ_bound n hn
    have hRHS_nn : 0 ≤ β⁻¹ * ((g n : ℝ) + Real.log (n : ℝ)) * Real.log (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hRHS_nn]
    push_cast
    calc (shMaxInstances (B n) α β : ℝ) * ((g n : ℝ) + (Nat.clog 2 (n + 1) : ℝ) + 1)
        ≤ ((4 / Real.log 2 + 2 * A) * (β⁻¹ * Real.log (n : ℝ))) *
            ((2 / Real.log 2 + 2 / Real.log 2 + 1) * ((g n : ℝ) + Real.log (n : ℝ))) :=
          mul_le_mul hQ hfactor (by positivity) (by positivity)
      _ = (4 / Real.log 2 + 2 * A) * (2 / Real.log 2 + 2 / Real.log 2 + 1) *
            (β⁻¹ * ((g n : ℝ) + Real.log (n : ℝ)) * Real.log (n : ℝ)) := by ring
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(4 / Real.log 2 + 2 * A + 2 / Real.log 2) * 6, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_n
    have hβ_ge : 1 ≤ β⁻¹ := (one_le_inv₀ hβ0).mpr (le_of_lt (lt_of_le_of_lt hβα hα1))
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * (β⁻¹ * Real.log (n : ℝ)) := by
      have h2 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlog_n
      have h3 : (1 : ℝ) ≤ β⁻¹ * (Real.log (n : ℝ) / Real.log 2) := by nlinarith
      linarith [show β⁻¹ * (Real.log (n : ℝ) / Real.log 2) =
        (1 / Real.log 2) * (β⁻¹ * Real.log (n : ℝ)) by ring]
    have hQ := hQ_bound n hn
    have hh1 : (1 : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hh_pos n
    have hRHS_nn : 0 ≤ β⁻¹ * (h n : ℝ) * Real.log (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hRHS_nn]
    push_cast
    have hprod : ((shMaxInstances (B n) α β : ℝ) + 1) * ((h n : ℝ) + 4) + 1 ≤
        ((shMaxInstances (B n) α β : ℝ) + 2) * (6 * (h n : ℝ)) := by nlinarith
    have hQ2 : (shMaxInstances (B n) α β : ℝ) + 2 ≤
        (4 / Real.log 2 + 2 * A + 2 / Real.log 2) * (β⁻¹ * Real.log (n : ℝ)) := by
      linarith [show (2 / Real.log 2) * (β⁻¹ * Real.log (n : ℝ)) =
        2 * ((1 / Real.log 2) * (β⁻¹ * Real.log (n : ℝ))) by ring]
    calc ((shMaxInstances (B n) α β : ℝ) + 1) * ((h n : ℝ) + 4) + 1
        ≤ ((shMaxInstances (B n) α β : ℝ) + 2) * (6 * (h n : ℝ)) := hprod
      _ ≤ ((4 / Real.log 2 + 2 * A + 2 / Real.log 2) * (β⁻¹ * Real.log (n : ℝ))) *
            (6 * (h n : ℝ)) :=
          mul_le_mul_of_nonneg_right hQ2 (by positivity)
      _ = (4 / Real.log 2 + 2 * A + 2 / Real.log 2) * 6 *
            (β⁻¹ * (h n : ℝ) * Real.log (n : ℝ)) := by ring

/-! ### Section 4.2 Corollary: Constant-Factor Approximation of Maximum Subarray Sum -/

/-- **Section 4.2 Corollary (Constant-Factor Approximation via Standard SH)**:
for any constant `α` with `1 / 2 < α < 1` and polynomial input bound `M(n) ≤ C * n ^ d`,
combining Lemma 4.1 (`maxSubarraySum_isSmooth`), Kadane's algorithm (`kadaneBoundedAlg`),
and Theorem 3.2 (`braverman_ostrovsky_smooth_histogram`) yields a deterministic sliding-window
streaming algorithm maintaining a `(1 ± α)`-approximation of `maxSubarraySum` using
`O((log n)^2)` bits of space (`SpaceLE`) and `O(log n)` operations per update (`TimeM ℕ`). -/
theorem maxSubarraySum_const_factor_approx {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    {C d : ℕ} (hC : 1 ≤ C) (M : ℕ → ℕ) (hM : ∀ n, M n ≤ C * n ^ d) :
    ∃ (spaceBits updateOps : ℕ → ℕ),
      (∀ n : ℕ, 1 ≤ n →
        let β : ℝ := 2 - α⁻¹
        let alg := shAlg n β (kadaneBoundedAlg (M n))
        (∀ s : List (Set.Icc (-(M n : ℤ)) (M n)),
          IsApprox α (maxSubarraySum (activeWindow n (s.map Subtype.val))) (alg.run s)) ∧
        (∀ m : ℕ, alg.SpaceLE m (spaceBits n)) ∧
        (∀ s : List (Set.Icc (-(M n : ℤ)) (M n)), ∀ x : Set.Icc (-(M n : ℤ)) (M n),
          (shUpdateT n β (kadaneBoundedAlg (M n))
            (fun st y ↦ kadaneStepT st y.1) (alg.state s) x).ret = alg.state (s ++ [x]) ∧
          (shUpdateT n β (kadaneBoundedAlg (M n))
            (fun st y ↦ kadaneStepT st y.1) (alg.state s) x).time ≤ updateOps n)) ∧
      ((fun n : ℕ ↦ (spaceBits n : ℝ)) =O[atTop] fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) ∧
      ((fun n : ℕ ↦ (updateOps n : ℝ)) =O[atTop] fun n : ℕ ↦ Real.log (n : ℝ)) := by
  set β : ℝ := 2 - α⁻¹
  have hα_pos : 0 < α := by linarith
  have hβ0 : 0 < β := by
    have : α⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ hα_pos]; linarith
    linarith
  have hβ1 : β < 1 := by
    have : 1 < α⁻¹ := (one_lt_inv₀ hα_pos).mpr hα_hi
    linarith
  have hα_eq : 1 / (2 - β) = α := by
    have h2β : 2 - β = α⁻¹ := by simp [β]
    rw [h2β, one_div, inv_inv]
  set B : ℕ → ℕ := fun n ↦ (n + 1) * M n
  set g : ℕ → ℕ := fun n ↦ 2 * Nat.clog 2 (shValueBound (B n) α + 1)
  have hB_poly : ∀ n, B n ≤ C * (n + 1) ^ (d + 1) := by
    intro n
    calc (n + 1) * M n ≤ (n + 1) * (C * n ^ d) := Nat.mul_le_mul_left _ (hM n)
      _ ≤ (n + 1) * (C * (n + 1) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) d))
      _ = C * (n + 1) ^ (d + 1) := by rw [pow_succ]; ring
  have hms := maxSubarraySum_isSmooth hβ0 hβ1
  rw [hα_eq] at hms
  refine ⟨fun n ↦ shMaxInstances (B n) α β * (g n + Nat.clog 2 (n + 1) + 1),
    fun n ↦ (shMaxInstances (B n) α β + 1) * (1 + 4) + 1, ?_, ?_, ?_⟩
  · intro n hn
    dsimp only
    let fBounded : List (Set.Icc (-(M n : ℤ)) (M n)) → ℕ :=
      fun w ↦ maxSubarraySum (w.map Subtype.val)
    have hf_smooth : IsSmooth α β fBounded :=
      ⟨hms.beta_pos, hms.beta_le_alpha, hms.alpha_lt_one,
        fun h ↦ hms.mono_suffix (h.map Subtype.val),
        fun C h hle ↦ by
          simpa [fBounded, List.map_append] using
            hms.ext_stable (C.map Subtype.val) (h.map Subtype.val) hle⟩
    have hB_ok : ∀ A : List (Set.Icc (-(M n : ℤ)) (M n)), A.length ≤ n + 1 → fBounded A ≤ B n := by
      intro A hA
      have hmem : ∀ x ∈ A.map Subtype.val, |x| ≤ (M n : ℤ) := by
        intro x hx
        obtain ⟨⟨y, hy1, hy2⟩, _, rfl⟩ := List.mem_map.mp hx
        exact abs_le.mpr ⟨hy1, hy2⟩
      calc fBounded A ≤ (A.map Subtype.val).length * M n := maxSubarraySum_le_length_mul hmem
        _ = A.length * M n := by rw [List.length_map]
        _ ≤ (n + 1) * M n := Nat.mul_le_mul_right _ hA
    have hT_sub : ∀ w : List (Set.Icc (-(M n : ℤ)) (M n)),
        fBounded w ≤ shValueBound (B n) α →
        (kadaneBoundedAlg (M n)).state w ∈ kadaneStateBox (shValueBound (B n) α) := by
      intro w hw
      rw [kadaneBoundedAlg_state, kadaneAlg_state]
      exact mem_kadaneStateBox ((maxSuffixSum_le_maxSubarraySum _).trans hw) hw
    have hmain := braverman_ostrovsky_smooth_histogram hn hf_smooth (by simp [fBounded]) hB_ok
      (kadaneBoundedAlg (M n)) (kadaneBoundedAlg_run (M n))
      (fun st y ↦ kadaneStepT st y.1)
      (fun st y ↦ kadaneStepT_ret st y.1)
      (fun st y ↦ by rw [kadaneStepT_time])
      (kadaneStateBox (shValueBound (B n) α)) hT_sub (card_kadaneStateBox_le _)
    refine ⟨?_, hmain.2.1, hmain.2.2⟩
    intro s
    rw [← activeWindow_map Subtype.val n s]
    exact hmain.1 s
  · have hasymp := (braverman_ostrovsky_smooth_histogram_asymptotic hms.beta_pos hms.beta_le_alpha
      hms.alpha_lt_one hC B g (fun _ ↦ 1) hB_poly (fun _ ↦ le_rfl)).1
    have hg_O : (fun n : ℕ ↦ (g n : ℝ)) =O[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
      have h1α : 0 < 1 - α := by linarith
      have hK : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1α).mpr (by linarith)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      set A : ℝ := Real.log ((1 - α)⁻¹ * C + 1) / Real.log 2 + 2 * (d + 1 : ℕ) + 1
      rw [Asymptotics.isBigO_iff]
      refine ⟨2 * (1 / Real.log 2 + (1 + A) / Real.log 2), ?_⟩
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_n
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (le_of_lt hlog_n_pos)]
      have hclog := clog_two_le_real_log (m := shValueBound (B n) α + 1) (by omega)
      have hB_le : (shValueBound (B n) α : ℝ) ≤
          (Nat.ceil ((1 - α)⁻¹ * ((C * (n + 1) ^ (d + 1) : ℕ) : ℝ)) : ℝ) := by
        exact_mod_cast Nat.ceil_mono (by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB_poly n)
            (inv_nonneg.mpr (le_of_lt h1α)))
      have hlog_plus : Real.log ((shValueBound (B n) α + 1 : ℕ) : ℝ) ≤
          Real.log 2 + A * Real.log (n : ℝ) := by
        have h1 : ((shValueBound (B n) α + 1 : ℕ) : ℝ) ≤
            2 * max 1 (shValueBound (B n) α : ℝ) := by
          push_cast
          linarith [le_max_left (1 : ℝ) (shValueBound (B n) α : ℝ),
            le_max_right (1 : ℝ) (shValueBound (B n) α : ℝ)]
        have h2 : Real.log (max 1 (shValueBound (B n) α : ℝ)) ≤ A * Real.log (n : ℝ) := by
          calc Real.log (max 1 (shValueBound (B n) α : ℝ))
              ≤ Real.log (max 1 ((Nat.ceil ((1 - α)⁻¹ *
                  ((C * (n + 1) ^ (d + 1) : ℕ) : ℝ)) : ℕ) : ℝ)) :=
                Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
                  (max_le (le_max_left _ _) (hB_le.trans (le_max_right _ _)))
            _ ≤ A * Real.log (n : ℝ) := real_log_poly_le (d := d + 1) hC hK hn
        calc Real.log ((shValueBound (B n) α + 1 : ℕ) : ℝ)
            ≤ Real.log (2 * max 1 (shValueBound (B n) α : ℝ)) :=
              Real.log_le_log (by positivity) h1
          _ = Real.log 2 + Real.log (max 1 (shValueBound (B n) α : ℝ)) :=
              Real.log_mul (by norm_num) (by positivity)
          _ ≤ Real.log 2 + A * Real.log (n : ℝ) := by linarith
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, one_mul, one_le_div hlog2]; exact hlog_n
      have hlog2_le : Real.log 2 + A * Real.log (n : ℝ) ≤ (1 + A) * Real.log (n : ℝ) := by
        linarith
      simp only [g, Nat.cast_mul, Nat.cast_ofNat]
      have hdiv_le : Real.log ((shValueBound (B n) α + 1 : ℕ) : ℝ) / Real.log 2 ≤
          ((1 + A) / Real.log 2) * Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (hlog_plus.trans hlog2_le) (le_of_lt hlog2)
      linarith
    have hprod : (fun n : ℕ ↦ β⁻¹ * ((g n : ℝ) + Real.log (n : ℝ)) * Real.log (n : ℝ)) =O[atTop]
        fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 := by
      have hsum := hg_O.add (Asymptotics.isBigO_refl (fun n : ℕ ↦ Real.log (n : ℝ)) atTop)
      have hmul := (hsum.const_mul_left β⁻¹).mul
        (Asymptotics.isBigO_refl (fun n : ℕ ↦ Real.log (n : ℝ)) atTop)
      simpa [sq, mul_assoc] using hmul
    exact hasymp.trans hprod
  · have hasymp := (braverman_ostrovsky_smooth_histogram_asymptotic hms.beta_pos hms.beta_le_alpha
      hms.alpha_lt_one hC B g (fun _ ↦ 1) hB_poly (fun _ ↦ le_rfl)).2
    have hconst : (fun n : ℕ ↦ β⁻¹ * ((1 : ℕ) : ℝ) * Real.log (n : ℝ)) =O[atTop]
        fun n : ℕ ↦ Real.log (n : ℝ) := by
      simpa using (Asymptotics.isBigO_refl (fun n : ℕ ↦ Real.log (n : ℝ)) atTop).const_mul_left β⁻¹
    exact hasymp.trans hconst

end Papers.arxiv_2604_23168
