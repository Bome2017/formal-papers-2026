module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Vaughn, "A Simple Las Vegas
   Algorithm for Sparse Nonnegative Convolution", arXiv:2608.16123,
   https://arxiv.org/abs/2608.16123. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16123.StageProgress
public import Papers.arxiv_2608_16123.LinearSieve

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `LiftedTrial` and Lemma `lem:lifted_trial`

Algorithm 2 (`alg:lifted_trial`) and Lemma `lem:lifted_trial` from Section 5 (`sec:recovery_trial`)
of Trevor Vaughn, "A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution"
(`arXiv:2608.16123`).

## Main definitions

- `numStages`, `ceilStageBound`, `numFinalPasses`: schedule parameters of `LiftedTrial`.
- `liftedTrialPMF`: Algorithm 2 (`alg:lifted_trial`), combining $L$ geometric stages, the final
  stage, mass certification, and `coalesceSortedM` output aggregation.

## Main results

- `liftedTrialPMF_sound`, `liftedTrialPMF_time_le_nat`, `liftedTrialPMF_success_prob_gt`,
  `liftedTrial_spec` (`lem:lifted_trial`): when $n \le T^c$ and $T \ge \max\{a, b, 2\}$,
  `liftedTrialPMF` runs in $O_c(T \log(T + 2))$ operations, never returns an incorrect answer, and
  returns $A \star B$ with probability strictly greater than $9/10$ whenever $T \ge t$.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean
open scoped ENNReal

/-! ### Algorithm 2 (`alg:lifted_trial`) and Lemma `lem:lifted_trial` -/

/-- Number of geometric stages $L = \lceil \log_2(r_0 / \beta) \rceil$ (`main.tex:473`). -/
def numStages (n T : ℕ) : ℕ :=
  let β := liftBeta T
  let d := liftDim n T
  let r₀ := 2 ^ d * T
  Nat.clog 2 ((r₀ + β - 1) / β)

/-- Ceiling $\lceil r_i \rceil = \lceil 2^{-i} r_0 \rceil$ for stage `i`. -/
def ceilStageBound (r₀ i : ℕ) : ℕ :=
  (r₀ + 2 ^ i - 1) / 2 ^ i

/-- Number of final passes $\lceil 3 \log_{64}(T + 2) \rceil = \lceil \log_{64}((T+2)^3) \rceil$
(`main.tex:508`). -/
def numFinalPasses (T : ℕ) : ℕ :=
  Nat.clog 64 ((T + 2) ^ 3)

/-- Run geometric stages `i, i + 1, ..., L - 1` sequentially, each with `i + 1` capped passes. -/
private noncomputable def runGeometricStagesPMF (β d r₀ L : ℕ) (nextP : ℕ → ℕ)
    (A_sp B_sp : SparseVec) :
    ℕ → RecoveredList β d → PMF (TimeM ℕ (Option (RecoveredList β d)))
  | 0, R => PMF.pure (pure (some R))
  | rem + 1, R =>
    let i := L - (rem + 1)
    let p := max 2 (nextP (64 * ceilStageBound r₀ i))
    have hp : 0 < p := by omega
    have : NeZero p := ⟨by omega⟩
    (runStageCappedPMF β d p hp A_sp B_sp r₀ (i + 1) R).bind fun res₁ ↦
      match res₁.ret with
      | none => PMF.pure ⟨none, res₁.time⟩
      | some R' =>
        (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp rem R').map fun res₂ ↦
          ⟨res₂.ret, res₁.time + res₂.time⟩

/-- **Algorithm 2 (`alg:lifted_trial`, Vaughn `main.tex:480-531`)**:
Las Vegas recovery trial for polynomial universe length $n \le T^c$. Returns `some C_sp`
(certified correct sparse representation of $A \star B$) or `none` ($\mathsf{fail}$), along with
its exact operation count in `TimeM ℕ`. -/
noncomputable def liftedTrialPMF (n T : ℕ) (A_sp B_sp : SparseVec) :
    PMF (TimeM ℕ (Option SparseVec)) :=
  if A_sp.isEmpty || B_sp.isEmpty then
    PMF.pure ⟨some [], 1⟩
  else
    let β := liftBeta T
    let d := liftDim n T
    let r₀ := 2 ^ d * T
    let L := numStages n T
    let sieveRes := nextPrimeTableM (128 * r₀)
    let nextP := sieveRes.ret
    let pStar := max 2 (nextP (64 * β))
    have hpStar : 0 < pStar := by omega
    have : NeZero pStar := ⟨by omega⟩
    (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp L []).bind fun geomRes ↦
      match geomRes.ret with
      | none => PMF.pure ⟨none, sieveRes.time + geomRes.time⟩
      | some R₁ =>
        (runStageCappedPMF β d pStar hpStar A_sp B_sp r₀ (numFinalPasses T) R₁).map fun finRes ↦
          let baseTime := sieveRes.time + geomRes.time + finRes.time
          match finRes.ret with
          | none => ⟨none, baseTime⟩
          | some R₂ =>
            let massR := (R₂.map Prod.snd).sum
            let massA := (A_sp.map Prod.snd).sum
            let massB := (B_sp.map Prod.snd).sum
            let certTime := A_sp.length + B_sp.length + R₂.length + 2
            if massR ≠ massA * massB then
              ⟨none, baseTime + certTime⟩
            else
              let mapped : List (ℕ × ℕ) :=
                R₂.map fun kv ↦ (digitVal β (liftedBoxVal kv.1), kv.2)
              let mapTime := (2 * d + 1) * R₂.length
              let agg := coalesceSortedM mapped
              ⟨some agg.ret, baseTime + certTime + mapTime + agg.time⟩

/-! ### Auxiliary lemmas for `lem:lifted_trial` -/

private theorem ceilStageBound_le_r0 (r₀ i : ℕ) : ceilStageBound r₀ i ≤ r₀ := by
  unfold ceilStageBound
  have hp : 0 < 2 ^ i := pow_pos (by norm_num) i
  have h1 : r₀ + 2 ^ i - 1 ≤ r₀ * 2 ^ i + (2 ^ i - 1) := by
    have : r₀ ≤ r₀ * 2 ^ i := Nat.le_mul_of_pos_right r₀ hp
    omega
  rw [Nat.div_le_iff_le_mul_add_pred hp, mul_comm (2 ^ i) r₀]
  exact h1

private theorem le_ceilStageBound_mul_pow (r₀ i : ℕ) : r₀ ≤ ceilStageBound r₀ i * 2 ^ i := by
  unfold ceilStageBound
  have hp : 0 < 2 ^ i := pow_pos (by norm_num) i
  have hdiv := Nat.div_add_mod (r₀ + 2 ^ i - 1) (2 ^ i)
  have hmod := Nat.mod_lt (r₀ + 2 ^ i - 1) hp
  rw [mul_comm (2 ^ i)] at hdiv
  omega

private theorem ceilStageBound_ge_beta {n T i : ℕ} (hi : i < numStages n T) :
    liftBeta T ≤ ceilStageBound (2 ^ liftDim n T * T) i := by
  set β := liftBeta T
  set r₀ := 2 ^ liftDim n T * T
  have hβ_pos : 0 < β := by have := two_le_liftBeta T; omega
  have hlt : 2 ^ i < (r₀ + β - 1) / β :=
    (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hi
  have hmul : 2 ^ i * β < r₀ := by
    by_contra hge
    push Not at hge
    have hdiv : (r₀ + β - 1) / β ≤ 2 ^ i := by
      rw [Nat.div_le_iff_le_mul_add_pred hβ_pos, mul_comm β (2 ^ i)]
      omega
    omega
  unfold ceilStageBound
  have hp : 0 < 2 ^ i := pow_pos (by norm_num) i
  have hle : β * 2 ^ i ≤ r₀ + 2 ^ i - 1 := by
    rw [mul_comm β (2 ^ i)]
    omega
  exact (Nat.le_div_iff_mul_le hp).mpr hle

private theorem stage_final_bound_le_beta {n T : ℕ} :
    (2 ^ liftDim n T * T : ℝ) / (2 : ℝ) ^ numStages n T ≤ (liftBeta T : ℝ) := by
  set β := liftBeta T
  set r₀ := 2 ^ liftDim n T * T
  have hβ_pos : 0 < β := by have := two_le_liftBeta T; omega
  have hclog : (r₀ + β - 1) / β ≤ 2 ^ numStages n T :=
    Nat.le_pow_clog (by norm_num : 1 < 2) _
  have hmul_nat : r₀ ≤ β * 2 ^ numStages n T := by
    have h1 : r₀ ≤ ((r₀ + β - 1) / β) * β := by
      have hdiv := Nat.div_add_mod (r₀ + β - 1) β
      have hmod := Nat.mod_lt (r₀ + β - 1) hβ_pos
      rw [mul_comm β] at hdiv
      omega
    calc r₀ ≤ ((r₀ + β - 1) / β) * β := h1
      _ ≤ 2 ^ numStages n T * β := Nat.mul_le_mul_right β hclog
      _ = β * 2 ^ numStages n T := mul_comm _ _
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ numStages n T := by positivity
  rw [div_le_iff₀ hpow_pos]
  exact_mod_cast hmul_nat

private theorem runGeometricStagesPMF_sound {β d n r₀ L : ℕ}
    (hβ : 0 < β) (hn : n ≤ β ^ d) {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) (nextP : ℕ → ℕ) :
    ∀ rem ≤ L, ∀ {R : RecoveredList β d},
      ValidRecovered (liftedConv β d A B) R → R.length ≤ r₀ →
      ∀ res ∈ (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp rem R).support,
        ∀ R', res.ret = some R' → ValidRecovered (liftedConv β d A B) R' ∧ R'.length ≤ r₀ := by
  intro rem
  induction rem with
  | zero =>
    intro _ R hR hRlen res hres R' hret
    simp only [runGeometricStagesPMF, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres
    have hEq : R = R' := Option.some.inj hret
    subst hEq
    exact ⟨hR, hRlen⟩
  | succ rem ih =>
    intro hrem R hR hRlen res hres R' hret
    simp only [runGeometricStagesPMF, PMF.mem_support_bind_iff] at hres
    obtain ⟨res₁, hres₁, hres₂⟩ := hres
    cases hret₁ : res₁.ret with
    | none =>
      rw [hret₁] at hres₂
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hres₂
      subst hres₂; simp at hret
    | some R₁ =>
      rw [hret₁] at hres₂
      simp only [PMF.mem_support_map_iff] at hres₂
      obtain ⟨res₂, hres₂, rfl⟩ := hres₂
      have : NeZero (max 2 (nextP (64 * ceilStageBound r₀ (L - (rem + 1))))) := ⟨by omega⟩
      have ⟨hR₁, hR₁len⟩ := runStageCappedPMF_sound (by omega) hβ hn hA hB r₀
        (L - (rem + 1) + 1) hR hRlen res₁ hres₁ R₁ hret₁
      exact ih (by omega) hR₁ hR₁len res₂ hres₂ R' hret

private theorem runGeometricStagesPMF_length_le {β d r₀ L : ℕ}
    (nextP : ℕ → ℕ) (A_sp B_sp : SparseVec) :
    ∀ rem ≤ L, ∀ {R : RecoveredList β d}, R.length ≤ r₀ →
      ∀ res ∈ (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp rem R).support,
        ∀ R', res.ret = some R' → R'.length ≤ r₀ := by
  intro rem
  induction rem with
  | zero =>
    intro _ R hRlen res hres R' hret
    simp only [runGeometricStagesPMF, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres; exact (Option.some.inj hret) ▸ hRlen
  | succ rem ih =>
    intro hrem R hRlen res hres R' hret
    simp only [runGeometricStagesPMF, PMF.mem_support_bind_iff] at hres
    obtain ⟨res₁, hres₁, hres₂⟩ := hres
    cases hret₁ : res₁.ret with
    | none =>
      rw [hret₁] at hres₂
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hres₂
      subst hres₂; simp at hret
    | some R₁ =>
      rw [hret₁] at hres₂
      simp only [PMF.mem_support_map_iff] at hres₂
      obtain ⟨res₂, hres₂, rfl⟩ := hres₂
      have : NeZero (max 2 (nextP (64 * ceilStageBound r₀ (L - (rem + 1))))) := ⟨by omega⟩
      have hR₁len := runStageCappedPMF_length_le (by omega) A_sp B_sp r₀
        (L - (rem + 1) + 1) hRlen res₁ hres₁ R₁ hret₁
      exact ih (by omega) hR₁len res₂ hres₂ R' hret

private theorem runGeometricStagesPMF_time_le {β d r₀ L : ℕ} (hd : 1 ≤ d)
    (nextP : ℕ → ℕ) (A_sp B_sp : SparseVec) :
    ∀ rem ≤ L, ∀ {R : RecoveredList β d}, R.length ≤ r₀ →
      ∀ res ∈ (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp rem R).support,
        res.time ≤ ∑ j ∈ Finset.Ico (L - rem) L,
          let p := max 2 (nextP (64 * ceilStageBound r₀ j))
          (j + 1) * (8 * d * (A_sp.length + B_sp.length + r₀) +
            585 * d * p * Nat.log 2 (p + 2) + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro _ R _ res hres
    simp only [runGeometricStagesPMF, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres; simp
  | succ rem ih =>
    intro hrem R hRlen res hres
    simp only [runGeometricStagesPMF, PMF.mem_support_bind_iff] at hres
    obtain ⟨res₁, hres₁, hres₂⟩ := hres
    set i := L - (rem + 1)
    set p := max 2 (nextP (64 * ceilStageBound r₀ i))
    have : NeZero p := ⟨by omega⟩
    have h1 := runStageCappedPMF_time_le (β := β) (p := p) (by omega) hd A_sp B_sp r₀ (i + 1)
      hRlen res₁ hres₁
    have hsplit : (∑ j ∈ Finset.Ico i L,
        let pj := max 2 (nextP (64 * ceilStageBound r₀ j))
        (j + 1) * (8 * d * (A_sp.length + B_sp.length + r₀) +
          585 * d * pj * Nat.log 2 (pj + 2) + 1)) =
        (i + 1) * (8 * d * (A_sp.length + B_sp.length + r₀) +
          585 * d * p * Nat.log 2 (p + 2) + 1) +
        (∑ j ∈ Finset.Ico (L - rem) L,
        let pj := max 2 (nextP (64 * ceilStageBound r₀ j))
        (j + 1) * (8 * d * (A_sp.length + B_sp.length + r₀) +
          585 * d * pj * Nat.log 2 (pj + 2) + 1)) := by
      have hi_lt : i < L := by omega
      have hsucc : i + 1 = L - rem := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hi_lt, hsucc]
    cases hret₁ : res₁.ret with
    | none =>
      rw [hret₁] at hres₂
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hres₂
      subst hres₂
      rw [hsplit]
      exact h1.trans (Nat.le_add_right _ _)
    | some R₁ =>
      rw [hret₁] at hres₂
      simp only [PMF.mem_support_map_iff] at hres₂
      obtain ⟨res₂, hres₂, rfl⟩ := hres₂
      have hR₁len := runStageCappedPMF_length_le (p := p) (by omega) A_sp B_sp r₀ (i + 1) hRlen
        res₁ hres₁ R₁ hret₁
      have h2 := ih (by omega) hR₁len res₂ hres₂
      rw [hsplit]
      exact Nat.add_le_add h1 h2

private theorem sum_succ_mul_half_pow (L : ℕ) :
    ∑ i ∈ Finset.range L, ((i + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i =
      4 - (2 * (L : ℝ) + 4) * (1 / 2 : ℝ) ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

private theorem sum_inv_64_pow_succ_le (L : ℕ) :
    ∑ i ∈ Finset.range L, 2 * (64 : ℝ≥0∞)⁻¹ ^ (i + 1) ≤ (2 : ℝ≥0∞) / 63 := by
  have hreal : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 : ℝ) * ((1 / 64 : ℝ) ^ (i + 1)) ≤ 2 / 63 := by
    intro n
    have hclosed : ∑ i ∈ Finset.range n, (2 : ℝ) * ((1 / 64 : ℝ) ^ (i + 1)) =
        (2 / 63 : ℝ) * (1 - (1 / 64 : ℝ) ^ n) := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [hclosed]
    have hpos : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ n := by positivity
    nlinarith
  have hcast : ∑ i ∈ Finset.range L, 2 * (64 : ℝ≥0∞)⁻¹ ^ (i + 1) =
      ENNReal.ofReal (∑ i ∈ Finset.range L, (2 : ℝ) * ((1 / 64 : ℝ) ^ (i + 1))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [hcast]
  calc ENNReal.ofReal (∑ i ∈ Finset.range L, (2 : ℝ) * ((1 / 64 : ℝ) ^ (i + 1)))
      ≤ ENNReal.ofReal (2 / 63 : ℝ) := ENNReal.ofReal_le_ofReal (hreal L)
    _ = (2 : ℝ≥0∞) / 63 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num

private theorem clog_two_le_log_add_one (m : ℕ) : Nat.clog 2 m ≤ Nat.log 2 m + 1 :=
  (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr
    (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m))

private theorem pow_pred_clog_lt_self {m : ℕ} (hm : 1 < m) : 2 ^ (Nat.clog 2 m - 1) < m := by
  by_contra hge
  push Not at hge
  have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
  have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hm
  omega

private theorem clog_sq_le_four_mul (m : ℕ) : (Nat.clog 2 m) ^ 2 ≤ 4 * m := by
  by_cases hm : m ≤ 8
  · interval_cases m <;> decide
  · have hk_ge : 4 ≤ Nat.clog 2 m := by
      have hlt : 2 ^ 3 < m := by omega
      have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr hlt
      omega
    have hpow : 2 ^ (Nat.clog 2 m - 1) < m := pow_pred_clog_lt_self (by omega)
    have haux : ∀ k ≥ 4, k ^ 2 ≤ 4 * 2 ^ (k - 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hstep : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
          have : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [this, pow_succ']
        rw [hstep]
        nlinarith
    have h1 := haux (Nat.clog 2 m) hk_ge
    omega

private theorem numStages_le (n T : ℕ) :
    numStages n T ≤ liftDim n T + Nat.clog 2 (Nat.clog 2 (T + 2)) := by
  unfold numStages
  set β := liftBeta T
  set d := liftDim n T
  set r₀ := 2 ^ d * T
  have hβ_pos : 0 < β := by have := two_le_liftBeta T; omega
  have hmul : r₀ ≤ 2 ^ d * Nat.clog 2 (T + 2) * β := by
    have hT := le_liftBeta_mul_clog T
    calc r₀ = 2 ^ d * T := rfl
      _ ≤ 2 ^ d * (β * Nat.clog 2 (T + 2)) := Nat.mul_le_mul_left _ hT
      _ = 2 ^ d * Nat.clog 2 (T + 2) * β := by ring
  have hdiv : (r₀ + β - 1) / β ≤ 2 ^ d * Nat.clog 2 (T + 2) := by
    rw [Nat.div_le_iff_le_mul_add_pred hβ_pos, mul_comm β]
    omega
  have hpow : 2 ^ d * Nat.clog 2 (T + 2) ≤ 2 ^ (d + Nat.clog 2 (Nat.clog 2 (T + 2))) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num : 1 < 2) _)
  exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (hdiv.trans hpow)

private theorem numFinalPasses_le {T : ℕ} (hT : 2 ≤ T) :
    numFinalPasses T ≤ 2 * Nat.log 2 (T + 2) := by
  unfold numFinalPasses
  have hclog : Nat.clog 64 ((T + 2) ^ 3) ≤ Nat.clog 2 (T + 2) := by
    rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 64)]
    have h1 : T + 2 ≤ 2 ^ Nat.clog 2 (T + 2) := Nat.le_pow_clog (by norm_num : 1 < 2) (T + 2)
    calc (T + 2) ^ 3 ≤ (2 ^ Nat.clog 2 (T + 2)) ^ 3 := Nat.pow_le_pow_left h1 3
      _ ≤ (2 ^ Nat.clog 2 (T + 2)) ^ 6 := Nat.pow_le_pow_right (by positivity) (by norm_num)
      _ = (2 ^ 6) ^ Nat.clog 2 (T + 2) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 64 ^ Nat.clog 2 (T + 2) := by norm_num
  have hclog_le : Nat.clog 2 (T + 2) ≤ Nat.log 2 (T + 2) + 1 := clog_two_le_log_add_one (T + 2)
  have hlog_pos : 1 ≤ Nat.log 2 (T + 2) :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
  omega

/-- Zero-error soundness of `liftedTrialPMF`: whenever it returns `some C_sp`, `C_sp` faithfully
represents `conv A B`. -/
theorem liftedTrialPMF_sound {n T : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) :
    ∀ res ∈ (liftedTrialPMF n T A_sp B_sp).support,
      ∀ C_sp, res.ret = some C_sp → Represents C_sp (conv A B) := by
  unfold liftedTrialPMF
  by_cases hemp : (A_sp.isEmpty || B_sp.isEmpty) = true
  · simp only [hemp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff]
    intro res hres C_sp hret
    subst hres
    have hC : C_sp = [] := (Option.some.inj hret).symm
    subst hC
    rw [Bool.or_eq_true] at hemp
    rcases hemp with hA0 | hB0
    · rw [hA.isEmpty_iff.mp hA0, conv_zero_left]
      exact represents_nil_zero _
    · rw [hB.isEmpty_iff.mp hB0, conv_zero_right]
      exact represents_nil_zero _
  · set β := liftBeta T
    set d := liftDim n T
    set r₀ := 2 ^ d * T
    set L := numStages n T
    have hβ_pos : 0 < β := by have := two_le_liftBeta T; omega
    have hn : n ≤ β ^ d := le_liftBeta_pow_liftDim n T
    simp only [hemp, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff]
    intro res ⟨geomRes, hgeom, hfin⟩ C_sp hret
    cases hgeom_ret : geomRes.ret with
    | none =>
      rw [hgeom_ret] at hfin
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hfin
      subst hfin; simp at hret
    | some R₁ =>
      rw [hgeom_ret] at hfin
      simp only [PMF.mem_support_map_iff] at hfin
      obtain ⟨finRes, hfin_supp, rfl⟩ := hfin
      cases hfin_ret : finRes.ret with
      | none => rw [hfin_ret] at hret; simp at hret
      | some R₂ =>
        rw [hfin_ret] at hret
        dsimp only at hret
        by_cases hmass :
            (R₂.map Prod.snd).sum = (A_sp.map Prod.snd).sum * (B_sp.map Prod.snd).sum
        · simp only [hmass, ne_eq, not_true_eq_false, ↓reduceIte] at hret
          have hC_eq := (Option.some.inj hret).symm
          subst hC_eq
          have ⟨hR₁, hR₁len⟩ := runGeometricStagesPMF_sound hβ_pos hn hA hB
            (nextPrimeTableM (128 * r₀)).ret L (le_refl L) (validRecovered_nil _) (by simp)
            geomRes hgeom R₁ hgeom_ret
          have : NeZero (max 2 ((nextPrimeTableM (128 * r₀)).ret (64 * β))) := ⟨by omega⟩
          have hR₂ := (runStageCappedPMF_sound (by omega) hβ_pos hn hA hB r₀
            (numFinalPasses T) hR₁ hR₁len finRes hfin_supp R₂ hfin_ret).1
          rw [hA.sum_snd_eq_l1Norm, hB.sum_snd_eq_l1Norm] at hmass
          have hcomp : ∀ u ∈ liftedSupp (liftedConv β d A B), u ∈ R₂.map Prod.fst :=
            (mass_certificate_iff hβ_pos hn A B hR₂).mpr hmass
          set D := liftedConv β d A B
          apply coalesceSortedM_represents
          · intro p hp
            obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hp
            have ⟨heq, hpos⟩ := hR₂.mem hkv
            have hDpos : 0 < liftedConv β d A B kv.1 := by dsimp only [D] at heq; omega
            rw [liftedConv_eq_sum_fin hβ_pos hn] at hDpos
            obtain ⟨x, -, h1⟩ := Finset.sum_pos_iff.mp hDpos
            obtain ⟨y, -, h2⟩ := Finset.sum_pos_iff.mp h1
            split_ifs at h2 with hadd
            · dsimp only
              rw [← hadd, digitVal_addDigitBox, digitBoxVal_toDigitBox, digitBoxVal_toDigitBox,
                digitVal_toDigits (lt_of_lt_of_le x.isLt hn),
                digitVal_toDigits (lt_of_lt_of_le y.isLt hn)]
              omega
            · omega
          · intro z
            rw [conv_eq_sum_liftedConv hβ_pos hn A B z]
            have hsum_R₂ : sparseEval (R₂.map fun kv ↦ (digitVal β (liftedBoxVal kv.1),
              kv.2)) z.val =
                ∑ u ∈ (R₂.map Prod.fst).toFinset.filter (fun u ↦ digitVal β (liftedBoxVal u) =
                  z.val),
                  D u := by
              clear hcomp hmass hfin_ret hfin_supp hret
              induction R₂ with
              | nil => simp
              | cons kv rest ih =>
                have hnd := List.nodup_cons.mp hR₂.nodup
                have hrest : ValidRecovered D rest :=
                  (validRecovered_iff D rest).mpr
                    ⟨fun q hq ↦ hR₂.mem (List.mem_cons_of_mem _ hq), hnd.2⟩
                have hkv := hR₂.mem (kv := kv) List.mem_cons_self
                rw [List.map_cons, sparseEval_cons, ih hrest, List.map_cons, List.toFinset_cons,
                  Finset.filter_insert]
                by_cases hz : digitVal β (liftedBoxVal kv.1) = z.val
                · simp only [hz, ↓reduceIte]
                  rw [Finset.sum_insert]
                  · rw [hkv.1]
                  · intro hm
                    exact hnd.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
                · simp only [hz, ↓reduceIte, zero_add]
            rw [hsum_R₂]
            apply Finset.sum_subset
            · intro u hu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
            · intro u hu hnot
              by_contra hDu
              have hu_supp : u ∈ liftedSupp D := mem_liftedSupp_iff.mpr hDu
              have hu_R₂ : u ∈ (R₂.map Prod.fst).toFinset := List.mem_toFinset.mpr (hcomp u hu_supp)
              exact hnot (Finset.mem_filter.mpr ⟨hu_R₂, (Finset.mem_filter.mp hu).2⟩)
        · simp only [hmass, ne_eq, not_false_eq_true, ↓reduceIte] at hret
          simp at hret

private theorem clog_two_add_two_le_two_mul {T : ℕ} (hT : 2 ≤ T) :
    Nat.clog 2 (T + 2) ≤ 2 * T := by
  by_cases hT4 : T ≤ 4
  · interval_cases T <;> decide
  · have hlt := pow_pred_clog_lt_self (by omega : 1 < T + 2)
    have hlin : ∀ k : ℕ, k ≤ 2 ^ (k - 1) + 1 := by
      intro k
      cases k with
      | zero => norm_num
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have := Nat.lt_two_pow_self (n := k)
        omega
    have := hlin (Nat.clog 2 (T + 2))
    omega

/-- Worst-case operation bound of `liftedTrialPMF`: explicit polynomial-in-`2^d` constant times
`T * Nat.log 2 (T + 2)`. -/
theorem liftedTrialPMF_time_le_nat {n T : ℕ} (hT : 2 ≤ T)
    {A_sp B_sp : SparseVec} (hAlen : A_sp.length ≤ T) (hBlen : B_sp.length ≤ T) :
    let d := liftDim n T
    ∀ res ∈ (liftedTrialPMF n T A_sp B_sp).support,
      res.time ≤ 10000000 * d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) := by
  dsimp only
  set β := liftBeta T
  set d := liftDim n T
  set r₀ := 2 ^ d * T
  set L := numStages n T
  have hd : 1 ≤ d := one_le_liftDim n T
  have hβ2 : 2 ≤ β := two_le_liftBeta T
  have hβT : β ≤ T := liftBeta_le hT
  have hlogT : 1 ≤ Nat.log 2 (T + 2) :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
  have hclog_le : Nat.clog 2 (T + 2) ≤ 2 * Nat.log 2 (T + 2) := by
    have := clog_two_le_log_add_one (T + 2); omega
  have hr₀_ge_T : T ≤ r₀ := Nat.le_mul_of_pos_left T (pow_pos (by norm_num) d)
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hunit_pos : 1 ≤ d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) := by
    have h0 : 0 < d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) := by positivity
    omega
  have hr0_unit_le : r₀ ≤ d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) := by
    have hd1 : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
    calc r₀ = 1 * r₀ * 1 := by ring
      _ ≤ d ^ 3 * r₀ * Nat.log 2 (T + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right r₀ hd1) hlogT
      _ = d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) := by dsimp [r₀]; ring
  unfold liftedTrialPMF
  by_cases hemp : (A_sp.isEmpty || B_sp.isEmpty) = true
  · simp only [hemp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff]
    intro res hres; subst hres
    dsimp only
    calc (1 : ℕ) ≤ d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) := hunit_pos
      _ ≤ 10000000 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) :=
          Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 10000000 * d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) := by ring
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff]
    intro res ⟨geomRes, hgeom, hfin⟩
    set nextP := (nextPrimeTableM (128 * r₀)).ret
    have hsieve : (nextPrimeTableM (128 * (2 ^ liftDim n T * T))).time ≤ 768 * r₀ + 1 := by
      have := nextPrimeTableM_time_le (128 * (2 ^ liftDim n T * T))
      dsimp only [r₀, d] at *
      omega
    -- Bound geometric stages time
    have hgeom_time : geomRes.time ≤ 6100000 * d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) := by
      have hraw := runGeometricStagesPMF_time_le (β := β) (r₀ := r₀) (L := L) hd nextP
        A_sp B_sp L (le_refl L) (by simp) geomRes hgeom
      clear hfin hgeom
      simp only [Nat.sub_self, Nat.Ico_zero_eq_range] at hraw
      -- Split into two sums
      have hsplit : (∑ j ∈ Finset.range L,
          let pj := max 2 (nextP (64 * ceilStageBound r₀ j))
          (j + 1) * (8 * d * (A_sp.length + B_sp.length + r₀) +
            585 * d * pj * Nat.log 2 (pj + 2) + 1)) =
          (∑ j ∈ Finset.range L, (j + 1) * (8 * d * (A_sp.length + B_sp.length + r₀) + 1)) +
          (∑ j ∈ Finset.range L,
            let pj := max 2 (nextP (64 * ceilStageBound r₀ j))
            (j + 1) * (585 * d * pj * Nat.log 2 (pj + 2))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      -- Part 1: O(d * r₀ * L^2)
      have hL_le : L ≤ d + Nat.clog 2 (Nat.clog 2 (T + 2)) := numStages_le n T
      have hL2 : L * (L + 1) ≤ (4 * d ^ 2 + 34) * Nat.log 2 (T + 2) := by
        have hc2 := clog_sq_le_four_mul (Nat.clog 2 (T + 2))
        have hsq : L ^ 2 ≤ 2 * d ^ 2 + 2 * (Nat.clog 2 (Nat.clog 2 (T + 2))) ^ 2 := by
          have : (d + Nat.clog 2 (Nat.clog 2 (T + 2))) ^ 2 ≤
              2 * d ^ 2 + 2 * (Nat.clog 2 (Nat.clog 2 (T + 2))) ^ 2 := by
            zify; nlinarith [sq_nonneg ((d : ℤ) - (Nat.clog 2 (Nat.clog 2 (T + 2)) : ℤ))]
          exact (Nat.pow_le_pow_left hL_le 2).trans this
        have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
        nlinarith
      have hsum_idx : ∑ j ∈ Finset.range L, (j + 1) ≤ L * (L + 1) := by
        calc ∑ j ∈ Finset.range L, (j + 1) ≤ ∑ _j ∈ Finset.range L, (L + 1) :=
              Finset.sum_le_sum fun j hj ↦ by have := Finset.mem_range.mp hj; omega
          _ = L * (L + 1) := by simp
      have hpart1 : (∑ j ∈ Finset.range L,
          (j + 1) * (8 * d * (A_sp.length + B_sp.length + r₀) + 1)) ≤
          1000 * d ^ 3 * r₀ * Nat.log 2 (T + 2) := by
        rw [← Finset.sum_mul]
        have h1 : 8 * d * (A_sp.length + B_sp.length + r₀) + 1 ≤ 25 * d * r₀ := by
          have : 1 ≤ d * r₀ := by nlinarith
          nlinarith
        have h2 : (4 * d ^ 2 + 34) ≤ 38 * d ^ 2 := by
          have : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
          nlinarith
        calc (∑ j ∈ Finset.range L, (j + 1)) * (8 * d * (A_sp.length + B_sp.length + r₀) + 1)
            ≤ (L * (L + 1)) * (25 * d * r₀) := Nat.mul_le_mul hsum_idx h1
          _ ≤ ((38 * d ^ 2) * Nat.log 2 (T + 2)) * (25 * d * r₀) := by
              have : L * (L + 1) ≤ (38 * d ^ 2) * Nat.log 2 (T + 2) := by nlinarith
              exact Nat.mul_le_mul_right _ this
          _ = 950 * (d ^ 3 * r₀ * Nat.log 2 (T + 2)) := by ring
          _ ≤ 1000 * (d ^ 3 * r₀ * Nat.log 2 (T + 2)) :=
              Nat.mul_le_mul_right _ (by norm_num)
          _ = 1000 * d ^ 3 * r₀ * Nat.log 2 (T + 2) := by ring
      -- Part 2: geometric sum bounded via ℝ
      have hpart2 : (∑ j ∈ Finset.range L,
          let pj := max 2 (nextP (64 * ceilStageBound r₀ j))
          (j + 1) * (585 * d * pj * Nat.log 2 (pj + 2))) ≤
          6000000 * d ^ 2 * r₀ * Nat.log 2 (T + 2) := by
        clear hraw hsplit hpart1 hL_le hL2 hsum_idx hsieve hclog_le hunit_pos hr0_unit_le
        have hlog_pj : ∀ j ∈ Finset.range L,
            let pj := max 2 (nextP (64 * ceilStageBound r₀ j))
            pj ≤ 128 * ceilStageBound r₀ j ∧
            Nat.log 2 (pj + 2) ≤ (d + 9) * Nat.log 2 (T + 2) := by
          intro j hj
          have hjL : j < L := Finset.mem_range.mp hj
          have hc_ge : 2 ≤ ceilStageBound r₀ j := hβ2.trans (ceilStageBound_ge_beta hjL)
          have hc_le : ceilStageBound r₀ j ≤ r₀ := ceilStageBound_le_r0 r₀ j
          have hb := nextPrimeTableM_bertrand (M := 128 * r₀) (k := 64 * ceilStageBound r₀ j)
            (by omega) (by omega)
          have hpj_le : max 2 (nextP (64 * ceilStageBound r₀ j)) ≤ 128 * ceilStageBound r₀ j := by
            have hnext : nextP (64 * ceilStageBound r₀ j) ≤ 128 * ceilStageBound r₀ j := by
              have := hb.2.2; dsimp only [nextP]; omega
            exact max_le (by omega) hnext
          refine ⟨hpj_le, ?_⟩
          have hpow_le : max 2 (nextP (64 * ceilStageBound r₀ j)) + 2 ≤
              2 ^ (d + 8) * (T + 2) := by
            have h1 : 128 * ceilStageBound r₀ j + 2 ≤ 128 * r₀ + 2 := by omega
            have h2 : 128 * r₀ + 2 ≤ 256 * 2 ^ d * (T + 2) := by
              dsimp [r₀]; nlinarith
            have h3 : 256 * 2 ^ d * (T + 2) = 2 ^ (d + 8) * (T + 2) := by
              rw [pow_add]; ring
            omega
          have hlog_bound : Nat.log 2 (max 2 (nextP (64 * ceilStageBound r₀ j)) + 2) ≤
              Nat.log 2 (T + 2) + (d + 8) := by
            have hlt : max 2 (nextP (64 * ceilStageBound r₀ j)) + 2 <
                2 ^ (Nat.log 2 (T + 2) + 1 + (d + 8)) := by
              rw [pow_add, mul_comm (2 ^ (Nat.log 2 (T + 2) + 1))]
              have hTlt : T + 2 < 2 ^ (Nat.log 2 (T + 2) + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (T + 2)
              calc max 2 (nextP (64 * ceilStageBound r₀ j)) + 2
                  ≤ 2 ^ (d + 8) * (T + 2) := hpow_le
                _ < 2 ^ (d + 8) * 2 ^ (Nat.log 2 (T + 2) + 1) :=
                    Nat.mul_lt_mul_of_pos_left hTlt (pow_pos (by norm_num) _)
            have := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by omega)).mpr hlt
            omega
          calc Nat.log 2 (max 2 (nextP (64 * ceilStageBound r₀ j)) + 2)
              ≤ Nat.log 2 (T + 2) + (d + 8) := hlog_bound
            _ ≤ Nat.log 2 (T + 2) + (d + 8) * Nat.log 2 (T + 2) :=
                Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hlogT) _
            _ = (d + 9) * Nat.log 2 (T + 2) := by ring
        have hreal_bound : ((∑ j ∈ Finset.range L,
            let pj := max 2 (nextP (64 * ceilStageBound r₀ j))
            (j + 1) * (585 * d * pj * Nat.log 2 (pj + 2)) : ℕ) : ℝ) ≤
            (6000000 * d ^ 2 * r₀ * Nat.log 2 (T + 2) : ℕ) := by
          rw [Nat.cast_sum]
          calc ∑ j ∈ Finset.range L,
                (((j + 1) * (585 * d * max 2 (nextP (64 * ceilStageBound r₀ j)) *
                  Nat.log 2 (max 2 (nextP (64 * ceilStageBound r₀ j)) + 2)) : ℕ) : ℝ)
              ≤ ∑ j ∈ Finset.range L,
                ((j + 1 : ℕ) : ℝ) * (585 * (d : ℝ) *
                  (128 * (2 * (r₀ : ℝ) * (1 / 2 : ℝ) ^ j)) *
                  (((d + 9) * Nat.log 2 (T + 2) : ℕ) : ℝ)) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have ⟨hpj, hlpj⟩ := hlog_pj j hj
                have hjL : j < L := Finset.mem_range.mp hj
                have h2j_le : 2 ^ j ≤ r₀ := by
                  have hlt : 2 ^ j < (r₀ + β - 1) / β :=
                    (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hjL
                  have hdiv_le : (r₀ + β - 1) / β ≤ r₀ := by
                    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
                    have : r₀ ≤ β * r₀ := Nat.le_mul_of_pos_left r₀ (by omega)
                    omega
                  omega
                have hceil_real : (ceilStageBound r₀ j : ℝ) ≤ 2 * (r₀ : ℝ) * (1 / 2 : ℝ) ^ j := by
                  have hnat : ceilStageBound r₀ j * 2 ^ j ≤ r₀ + 2 ^ j := by
                    unfold ceilStageBound
                    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ 1)
                  have h2 : ((ceilStageBound r₀ j : ℝ)) * (2 : ℝ) ^ j ≤ 2 * (r₀ : ℝ) := by
                    have hnat2 : ceilStageBound r₀ j * 2 ^ j ≤ 2 * r₀ := by omega
                    exact_mod_cast hnat2
                  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
                  exact h2
                have hpj_real : ((max 2 (nextP (64 * ceilStageBound r₀ j)) : ℕ) : ℝ) ≤
                    128 * (2 * (r₀ : ℝ) * (1 / 2 : ℝ) ^ j) := by
                  have h1 : ((max 2 (nextP (64 * ceilStageBound r₀ j)) : ℕ) : ℝ) ≤
                      128 * (ceilStageBound r₀ j : ℝ) := by exact_mod_cast hpj
                  linarith
                have hlpj_real : ((Nat.log 2 (max 2 (nextP (64 * ceilStageBound r₀ j)) +
                  2) : ℕ) : ℝ) ≤
                    ((d + 9 : ℕ) : ℝ) * (Nat.log 2 (T + 2) : ℝ) := by
                  rw [← Nat.cast_mul]; exact_mod_cast hlpj
                simp only [Nat.cast_mul, Nat.cast_ofNat]
                gcongr
            _ = (585 * 128 * 2 * (d : ℝ) * (r₀ : ℝ) * (((d + 9) * Nat.log 2 (T + 2) : ℕ) : ℝ)) *
                  (∑ j ∈ Finset.range L, ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ ≤ (585 * 128 * 2 * (d : ℝ) * (r₀ : ℝ) * (((d + 9) * Nat.log 2 (T +
              2) : ℕ) : ℝ)) * 4 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [sum_succ_mul_half_pow]
                exact sub_le_self 4 (by positivity)
            _ ≤ ((6000000 * d ^ 2 * r₀ * Nat.log 2 (T + 2) : ℕ) : ℝ) := by
                have hd9 : (d : ℝ) + 9 ≤ 10 * (d : ℝ) := by
                  have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                  linarith
                have hnn : (0 : ℝ) ≤ (d : ℝ) * (r₀ : ℝ) * (Nat.log 2 (T + 2) : ℝ) := by positivity
                push_cast
                calc (585 * 128 * 2 * (d : ℝ) * (r₀ : ℝ) *
                        (((d : ℝ) + 9) * (Nat.log 2 (T + 2) : ℝ))) * 4
                    = 599040 * ((d : ℝ) + 9) * ((d : ℝ) * (r₀ : ℝ) * (Nat.log 2 (T + 2) : ℝ)) := by
                        ring
                  _ ≤ 599040 * (10 * (d : ℝ)) *
                        ((d : ℝ) * (r₀ : ℝ) * (Nat.log 2 (T + 2) : ℝ)) :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hd9 (by norm_num)) hnn
                  _ = 5990400 * ((d : ℝ) ^ 2 * (r₀ : ℝ) * (Nat.log 2 (T + 2) : ℝ)) := by ring
                  _ ≤ 6000000 * ((d : ℝ) ^ 2 * (r₀ : ℝ) * (Nat.log 2 (T + 2) : ℝ)) :=
                        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
                  _ = 6000000 * (d : ℝ) ^ 2 * (r₀ : ℝ) * (Nat.log 2 (T + 2) : ℝ) := by ring
        exact_mod_cast hreal_bound
      have hd_cube : d ^ 2 ≤ d ^ 3 := Nat.pow_le_pow_right hd (by norm_num)
      have htot : geomRes.time ≤ (1000 * d ^ 3 + 6000000 * d ^ 2) * r₀ * Nat.log 2 (T + 2) := by
        rw [hsplit] at hraw
        have hsum_le : geomRes.time ≤
            1000 * d ^ 3 * r₀ * Nat.log 2 (T + 2) + 6000000 * d ^ 2 * r₀ * Nat.log 2 (T + 2) :=
          hraw.trans (Nat.add_le_add hpart1 hpart2)
        have hring : 1000 * d ^ 3 * r₀ * Nat.log 2 (T + 2) +
            6000000 * d ^ 2 * r₀ * Nat.log 2 (T + 2) =
            (1000 * d ^ 3 + 6000000 * d ^ 2) * r₀ * Nat.log 2 (T + 2) := by ring
        omega
      calc geomRes.time
          ≤ (1000 * d ^ 3 + 6000000 * d ^ 3) * r₀ * Nat.log 2 (T + 2) := by
            have : 1000 * d ^ 3 + 6000000 * d ^ 2 ≤ 1000 * d ^ 3 + 6000000 * d ^ 3 := by omega
            exact htot.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
        _ = 6001000 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by dsimp [r₀]; ring
        _ ≤ 6100000 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = 6100000 * d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) := by ring
    -- Now handle the two branches of geomRes.ret
    cases hgeom_ret : geomRes.ret with
    | none =>
      rw [hgeom_ret] at hfin
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hfin
      subst hfin
      dsimp only
      have hassoc : 10000000 * d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) =
          10000000 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by ring
      have hassoc2 : 6100000 * d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) =
          6100000 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by ring
      omega
    | some R₁ =>
      rw [hgeom_ret] at hfin
      simp only [PMF.mem_support_map_iff] at hfin
      obtain ⟨finRes, hfin_supp, rfl⟩ := hfin
      -- Bound R₁.length ≤ r₀
      have hR₁len : R₁.length ≤ r₀ :=
        runGeometricStagesPMF_length_le nextP A_sp B_sp L (le_refl L) (by simp) geomRes hgeom R₁
          hgeom_ret
      -- Bound final stage time
      set pStar := max 2 (nextP (64 * β))
      have : NeZero pStar := ⟨by omega⟩
      have hpStar_le : pStar ≤ 128 * β := by
        have hβr₀ : 2 * (64 * β) ≤ 128 * r₀ := by
          have : β ≤ r₀ := hβT.trans hr₀_ge_T
          omega
        have hb := nextPrimeTableM_bertrand (M := 128 * r₀) (k := 64 * β) (by omega) hβr₀
        have hnext : nextP (64 * β) ≤ 128 * β := by
          have := hb.2.2; dsimp only [nextP]; omega
        exact max_le (by omega) hnext
      have hfin_raw := runStageCappedPMF_time_le (β := β) (p := pStar) (by omega) hd A_sp B_sp r₀
        (numFinalPasses T) hR₁len finRes hfin_supp
      have hlog_pStar : Nat.log 2 (pStar + 2) ≤ 9 * Nat.log 2 (T + 2) := by
        have h1 : pStar + 2 ≤ 2 ^ 8 * (T + 2) := by omega
        have h2 : pStar + 2 < 2 ^ (Nat.log 2 (T + 2) + 1 + 8) := by
          rw [pow_add, mul_comm (2 ^ (Nat.log 2 (T + 2) + 1))]
          have hTlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (T + 2)
          calc pStar + 2 ≤ 2 ^ 8 * (T + 2) := h1
            _ < 2 ^ 8 * 2 ^ (Nat.log 2 (T + 2) + 1) :=
                Nat.mul_lt_mul_of_pos_left hTlt (by norm_num)
        have h3 := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by omega)).mpr h2
        omega
      have hclog_le_2T : Nat.clog 2 (T + 2) ≤ 2 * T := clog_two_add_two_le_two_mul hT
      have hβlog_le : pStar * Nat.log 2 (pStar + 2) ≤ 5760 * T := by
        have h1 : β * Nat.clog 2 (T + 2) ≤ 5 * T := by
          have := liftBeta_mul_clog_le T
          dsimp only [β]
          omega
        have h2 : Nat.log 2 (T + 2) ≤ Nat.clog 2 (T + 2) := Nat.log_le_clog 2 (T + 2)
        have h3 : β * Nat.log 2 (T + 2) ≤ 5 * T :=
          (Nat.mul_le_mul_left β h2).trans h1
        calc pStar * Nat.log 2 (pStar + 2)
            ≤ (128 * β) * (9 * Nat.log 2 (T + 2)) := Nat.mul_le_mul hpStar_le hlog_pStar
          _ = 1152 * (β * Nat.log 2 (T + 2)) := by ring
          _ ≤ 1152 * (5 * T) := Nat.mul_le_mul_left 1152 h3
          _ = 5760 * T := by ring
      have hKfin : numFinalPasses T ≤ 2 * Nat.log 2 (T + 2) := numFinalPasses_le hT
      have hfin_time : finRes.time ≤ 3500000 * d * 2 ^ d * T * Nat.log 2 (T + 2) := by
        have h2_le_2d : 2 ≤ 2 ^ d := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
        have hpass : 8 * d * (A_sp.length + B_sp.length + r₀) +
            585 * d * pStar * Nat.log 2 (pStar + 2) + 1 ≤ 1750000 * d * 2 ^ d * T := by
          have h1 : 585 * d * pStar * Nat.log 2 (pStar + 2) =
              585 * d * (pStar * Nat.log 2 (pStar + 2)) := by ring
          have h2 : 585 * d * (pStar * Nat.log 2 (pStar + 2)) ≤ 585 * d * (5760 * T) :=
            Nat.mul_le_mul_left _ hβlog_le
          have h3 : 585 * d * (5760 * T) ≤ 1684800 * (d * 2 ^ d * T) := by
            calc 585 * d * (5760 * T) = 1684800 * (d * 2 * T) := by ring
              _ ≤ 1684800 * (d * 2 ^ d * T) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right T (Nat.mul_le_mul_left d h2_le_2d))
          have h4 : 8 * d * (A_sp.length + B_sp.length + r₀) + 1 ≤ 25 * (d * 2 ^ d * T) := by
            have hlen3 : A_sp.length + B_sp.length + r₀ ≤ 3 * r₀ := by omega
            have h1le : 1 ≤ d * r₀ := by
              have : 0 < d * r₀ := by positivity
              omega
            calc 8 * d * (A_sp.length + B_sp.length + r₀) + 1
                ≤ 8 * d * (3 * r₀) + d * r₀ :=
                  Nat.add_le_add (Nat.mul_le_mul_left _ hlen3) h1le
              _ = 25 * (d * 2 ^ d * T) := by dsimp [r₀]; ring
          have h5 : 1750000 * d * 2 ^ d * T = 1750000 * (d * 2 ^ d * T) := by ring
          omega
        calc finRes.time
            ≤ numFinalPasses T * (1750000 * d * 2 ^ d * T) :=
              hfin_raw.trans (Nat.mul_le_mul_left _ hpass)
          _ ≤ (2 * Nat.log 2 (T + 2)) * (1750000 * d * 2 ^ d * T) :=
              Nat.mul_le_mul_right _ hKfin
          _ = 3500000 * d * 2 ^ d * T * Nat.log 2 (T + 2) := by ring
      have hd3 : d ≤ d ^ 3 := Nat.le_self_pow (by norm_num) d
      have hfin_unit : finRes.time ≤ 3500000 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by
        have hmul : d * 2 ^ d * T * Nat.log 2 (T + 2) ≤
            d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd3))
        calc finRes.time ≤ 3500000 * (d * 2 ^ d * T * Nat.log 2 (T + 2)) := by
              have : 3500000 * d * 2 ^ d * T * Nat.log 2 (T + 2) =
                  3500000 * (d * 2 ^ d * T * Nat.log 2 (T + 2)) := by ring
              omega
          _ ≤ 3500000 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) :=
              Nat.mul_le_mul_left _ hmul
      have hgeom_unit : geomRes.time ≤ 6100000 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by
        have : 6100000 * d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) =
            6100000 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by ring
        omega
      have hgoal_assoc : 10000000 * d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2) =
          10000000 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by ring
      cases hfin_ret : finRes.ret with
      | none =>
        dsimp only
        omega
      | some R₂ =>
        dsimp only
        have hR₂len : R₂.length ≤ r₀ :=
          runStageCappedPMF_length_le (p := pStar) (by omega) A_sp B_sp r₀ (numFinalPasses T)
            hR₁len finRes hfin_supp R₂ hfin_ret
        have hcert : A_sp.length + B_sp.length + R₂.length + 2 ≤
            5 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by omega
        split_ifs
        · dsimp only
          omega
        · dsimp only
          have hagg := coalesceSortedM_time_le
            (R₂.map fun kv ↦ (digitVal (liftBeta T) (liftedBoxVal kv.1), kv.2))
          rw [List.length_map] at hagg
          have hclog_R₂ : Nat.clog 2 R₂.length ≤ (d + 2) * Nat.log 2 (T + 2) := by
            have h1 : R₂.length ≤ 2 ^ (d + Nat.clog 2 (T + 2)) := by
              rw [pow_add]
              have hT2 : T ≤ 2 ^ Nat.clog 2 (T + 2) :=
                le_trans (by omega) (Nat.le_pow_clog (by norm_num : 1 < 2) (T + 2))
              exact hR₂len.trans (Nat.mul_le_mul_left _ hT2)
            have h2 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h1
            have hd_log : d ≤ d * Nat.log 2 (T + 2) := Nat.le_mul_of_pos_right d hlogT
            have hdist : (d + 2) * Nat.log 2 (T + 2) =
                d * Nat.log 2 (T + 2) + 2 * Nat.log 2 (T + 2) := by ring
            omega
          have hagg_le : (coalesceSortedM (R₂.map fun kv ↦
              (digitVal (liftBeta T) (liftedBoxVal kv.1), kv.2))).time ≤
              10 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by
            have hmul : R₂.length * Nat.clog 2 R₂.length ≤
                r₀ * ((d + 2) * Nat.log 2 (T + 2)) := Nat.mul_le_mul hR₂len hclog_R₂
            have hd2 : d + 2 ≤ 3 * d ^ 3 := by
              have : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
              omega
            have hprod : r₀ * ((d + 2) * Nat.log 2 (T + 2)) ≤
                3 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by
              dsimp [r₀]
              calc 2 ^ d * T * ((d + 2) * Nat.log 2 (T + 2))
                  = (d + 2) * (2 ^ d * T * Nat.log 2 (T + 2)) := by ring
                _ ≤ (3 * d ^ 3) * (2 ^ d * T * Nat.log 2 (T + 2)) :=
                    Nat.mul_le_mul_right _ hd2
                _ = 3 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by ring
            omega
          have hmap_le : (2 * liftDim n T + 1) * R₂.length ≤
              3 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by
            have h1 : 2 * d + 1 ≤ 3 * d ^ 3 := by
              have : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
              omega
            calc (2 * liftDim n T + 1) * R₂.length
                ≤ (3 * d ^ 3) * r₀ := Nat.mul_le_mul h1 hR₂len
              _ = 3 * (d ^ 3 * r₀ * 1) := by ring
              _ ≤ 3 * (d ^ 3 * r₀ * Nat.log 2 (T + 2)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlogT)
              _ = 3 * (d ^ 3 * 2 ^ d * T * Nat.log 2 (T + 2)) := by dsimp [r₀]; ring
          omega

/-- Success probability of `liftedTrialPMF`: whenever `T ≥ max t 2`, it returns `some C_sp`
with probability strictly greater than `9 / 10`. -/
theorem liftedTrialPMF_success_prob_gt {n T : ℕ} (hT : 2 ≤ T)
    {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B)
    (hTt : (supp (conv A B)).card ≤ T) :
    (9 : ℝ≥0∞) / 10 <
      (liftedTrialPMF n T A_sp B_sp).toOuterMeasure {res | res.ret.isSome} := by
  classical
  unfold liftedTrialPMF
  by_cases hemp : (A_sp.isEmpty || B_sp.isEmpty) = true
  · simp only [hemp, ↓reduceIte]
    have h1 : (PMF.pure (⟨some [], 1⟩ : TimeM ℕ (Option SparseVec))).toOuterMeasure
        {res | res.ret.isSome} = 1 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      simp
    rw [h1]
    exact ENNReal.div_lt_of_lt_mul (by norm_num)
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    set β := liftBeta T
    set d := liftDim n T
    set r₀ := 2 ^ d * T
    set L := numStages n T
    set nextP := (nextPrimeTableM (128 * r₀)).ret
    set pStar := max 2 (nextP (64 * β))
    set D := liftedConv β d A B
    have hβ2 : 2 ≤ β := two_le_liftBeta T
    have hβ_pos : 0 < β := by omega
    have hβT : β ≤ T := liftBeta_le hT
    have hn : n ≤ β ^ d := le_liftBeta_pow_liftDim n T
    have hd : 1 ≤ d := one_le_liftDim n T
    have hsupp_le : (liftedSupp D).card ≤ r₀ :=
      (card_liftedSupp_liftedConv_le hβ2 hn A B).trans (Nat.mul_le_mul_left (2 ^ d) hTt)
    let goodAt : ℕ → Option (RecoveredList β d) → Prop := fun i opt ↦
      ∃ R, opt = some R ∧ ValidRecovered D R ∧
        ((liftedSupp (residualVec D R)).card : ℝ) ≤ (r₀ : ℝ) / (2 : ℝ) ^ i
    -- Failure probability of geometric stages
    have hgeom_fail : ∀ rem ≤ L, ∀ (R : RecoveredList β d),
        ValidRecovered D R →
        ((liftedSupp (residualVec D R)).card : ℝ) ≤ (r₀ : ℝ) / (2 : ℝ) ^ (L - rem) →
        (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp rem R).toOuterMeasure
          {res | ¬goodAt L res.ret} ≤
          ∑ j ∈ Finset.Ico (L - rem) L, 2 * (64 : ℝ≥0∞)⁻¹ ^ (j + 1) := by
      intro rem
      induction rem with
      | zero =>
        intro _ R hR hcard
        simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, runGeometricStagesPMF]
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine le_of_eq (tsum_eq_zero_iff.mpr fun x ↦ ?_)
        by_cases hx : x = pure (some R)
        · subst hx
          have hg : goodAt L (some R) := ⟨R, rfl, hR, hcard⟩
          simp [hg]
        · simp [PMF.pure_apply, hx]
      | succ rem ih =>
        intro hrem R hR hcard
        set i := L - (rem + 1)
        have hiL : i < L := by omega
        have hi_succ : i + 1 = L - rem := by omega
        have hc_ge : β ≤ ceilStageBound r₀ i := ceilStageBound_ge_beta hiL
        have hc_le : ceilStageBound r₀ i ≤ r₀ := ceilStageBound_le_r0 r₀ i
        have hb := nextPrimeTableM_bertrand (M := 128 * r₀) (k := 64 * ceilStageBound r₀ i)
          (by omega) (by omega)
        set pi := max 2 (nextP (64 * ceilStageBound r₀ i))
        have : NeZero pi := ⟨by omega⟩
        have hpi_gt : 64 * ceilStageBound r₀ i < nextP (64 * ceilStageBound r₀ i) := hb.2.1
        have hpi_eq : pi = nextP (64 * ceilStageBound r₀ i) := max_eq_right (by omega)
        have hpi_prime : pi.Prime := hpi_eq ▸ hb.1
        have : Fact pi.Prime := ⟨hpi_prime⟩
        have hpi_2β : 2 * β < pi := by omega
        have hpi_64r : 64 * ((r₀ : ℝ) / (2 : ℝ) ^ i) ≤ (pi : ℝ) := by
          have h1 : (r₀ : ℝ) ≤ (ceilStageBound r₀ i : ℝ) * (2 : ℝ) ^ i := by
            exact_mod_cast le_ceilStageBound_mul_pow r₀ i
          have h2 : (r₀ : ℝ) / (2 : ℝ) ^ i ≤ (ceilStageBound r₀ i : ℝ) :=
            (div_le_iff₀ (by positivity)).mpr h1
          have h3 : (64 * ceilStageBound r₀ i : ℝ) ≤ (pi : ℝ) := by
            exact_mod_cast (by omega : 64 * ceilStageBound r₀ i ≤ pi)
          linarith
        have hstep_fail :
            (runStageCappedPMF β d pi (by omega) A_sp B_sp r₀ (i + 1) R).toOuterMeasure
              {res | ¬goodAt (i + 1) res.ret} ≤ 2 * (64 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
          rw [runStageCappedPMF_eq_of_supp_le (by omega) hβ_pos hn hA hB hsupp_le (i + 1) hR]
          have hmap : ((runStagePMF β d pi (by omega) A_sp B_sp (i + 1) R).map fun res ↦
              (⟨some res.ret, res.time + (i +
                1)⟩ : TimeM ℕ (Option (RecoveredList β d)))).toOuterMeasure
                {res | ¬goodAt (i + 1) res.ret} ≤
              (runStagePMF β d pi (by omega) A_sp B_sp (i + 1) R).toOuterMeasure
                {res | (r₀ : ℝ) / (2 : ℝ) ^ i / 2 <
                  ((liftedSupp (residualVec D res.ret)).card : ℝ)} := by
            rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
              Cslib.Probability.PMF.tsum_map_mul,
              Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
            refine tsum_le_tsum fun res ↦ ?_
            by_cases hsupp_res : res ∈ (runStagePMF β d pi (by omega) A_sp B_sp (i + 1) R).support
            · gcongr
              have hsound := (runStagePMF_sound (by omega) hβ_pos hn hA hB (i +
                1) hR res hsupp_res).1
              by_cases hbad : ¬goodAt (i + 1) (some res.ret)
              · have hgt : (r₀ : ℝ) / (2 : ℝ) ^ i / 2 <
                    ((liftedSupp (residualVec D res.ret)).card : ℝ) := by
                  by_contra hle
                  push Not at hle
                  have hdiv2 : (r₀ : ℝ) / (2 : ℝ) ^ i / 2 = (r₀ : ℝ) / (2 : ℝ) ^ (i + 1) := by
                    rw [div_div, pow_succ]
                  exact hbad ⟨res.ret, rfl, hsound, hdiv2 ▸ hle⟩
                simp [hbad, hgt]
              · simp [hbad]
            · rw [PMF.mem_support_iff, not_not] at hsupp_res
              simp [hsupp_res]
          exact hmap.trans (stage_progress_prob_le hpi_2β hβ_pos hn hA hB (i + 1) hR
            (by positivity) hcard hpi_64r)
        unfold runGeometricStagesPMF
        have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
          (runStageCappedPMF β d pi (by omega) A_sp B_sp r₀ (i + 1) R)
          (fun res₁ : TimeM ℕ (Option (RecoveredList β d)) ↦ match res₁.ret with
            | none => PMF.pure (⟨none, res₁.time⟩ : TimeM ℕ (Option (RecoveredList β d)))
            | some R' => (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp rem R').map fun res₂ ↦
                (⟨res₂.ret, res₁.time + res₂.time⟩ : TimeM ℕ (Option (RecoveredList β d))))
          {res₁ | goodAt (i + 1) res₁.ret}
          {res : TimeM ℕ (Option (RecoveredList β d)) | ¬goodAt L res.ret}
          (∑ j ∈ Finset.Ico (i + 1) L, 2 * (64 : ℝ≥0∞)⁻¹ ^ (j + 1))
          (fun res₁ _ hgood ↦ by
            obtain ⟨R', hret, hR', hcard'⟩ := hgood
            rw [hret]
            have hmap : ((runGeometricStagesPMF β d r₀ L nextP A_sp B_sp rem R').map fun res₂ ↦
                (⟨res₂.ret, res₁.time +
                  res₂.time⟩ : TimeM ℕ (Option (RecoveredList β d)))).toOuterMeasure
                  {res | ¬goodAt L res.ret} =
                (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp rem R').toOuterMeasure
                  {res | ¬goodAt L res.ret} := by
              rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
                Cslib.Probability.PMF.tsum_map_mul,
                Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
              rfl
            rw [hmap, hi_succ]
            exact ih (by omega) R' hR' (hi_succ ▸ hcard'))
        rw [Finset.sum_eq_sum_Ico_succ_bot hiL]
        calc _ ≤ (runStageCappedPMF β d pi (by omega) A_sp B_sp r₀ (i + 1) R).toOuterMeasure
                {res₁ | goodAt (i + 1) res₁.ret}ᶜ +
              ∑ j ∈ Finset.Ico (i + 1) L, 2 * (64 : ℝ≥0∞)⁻¹ ^ (j + 1) := hbind
          _ ≤ 2 * (64 : ℝ≥0∞)⁻¹ ^ (i + 1) +
              ∑ j ∈ Finset.Ico (i + 1) L, 2 * (64 : ℝ≥0∞)⁻¹ ^ (j + 1) := by
            gcongr
            exact hstep_fail
    have hgeom_bound : (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp L []).toOuterMeasure
        {res | ¬goodAt L res.ret} ≤ (2 : ℝ≥0∞) / 63 := by
      have h0 : ((liftedSupp (residualVec D [])).card : ℝ) ≤ (r₀ : ℝ) / (2 : ℝ) ^ (L - L) := by
        simp only [Nat.sub_self, pow_zero, div_one]
        have hEq : liftedSupp (residualVec D []) = liftedSupp D := by
          rw [residualVec_nil]
        rw [hEq]
        exact_mod_cast hsupp_le
      have h1 := hgeom_fail L (le_refl L) [] (validRecovered_nil D) h0
      simp only [Nat.sub_self, Nat.Ico_zero_eq_range] at h1
      exact h1.trans (sum_inv_64_pow_succ_le L)
    -- Final stage failure probability given goodAt L
    have hβr₀ : β ≤ r₀ := hβT.trans (Nat.le_mul_of_pos_left T (pow_pos (by norm_num) d))
    have hpStar_b := nextPrimeTableM_bertrand (M := 128 * r₀) (k := 64 * β)
      (by omega) (by omega)
    have hpStar_gt : 64 * β < nextP (64 * β) := hpStar_b.2.1
    have hpStar_eq : pStar = nextP (64 * β) := max_eq_right (by omega)
    have : NeZero pStar := ⟨by omega⟩
    have hpStar_prime : pStar.Prime := hpStar_eq ▸ hpStar_b.1
    have : Fact pStar.Prime := ⟨hpStar_prime⟩
    have hpStar_2β : 2 * β < pStar := by omega
    let finMap (t₀ : ℕ) (finRes : TimeM ℕ (Option (RecoveredList β d))) :
        TimeM ℕ (Option SparseVec) :=
      let baseTime := (nextPrimeTableM (128 * r₀)).time + t₀ + finRes.time
      match finRes.ret with
      | none => ⟨none, baseTime⟩
      | some R₂ =>
        let massR := (R₂.map Prod.snd).sum
        let massA := (A_sp.map Prod.snd).sum
        let massB := (B_sp.map Prod.snd).sum
        let certTime := A_sp.length + B_sp.length + R₂.length + 2
        if massR ≠ massA * massB then ⟨none, baseTime + certTime⟩
        else
          let mapped := R₂.map fun kv : LiftedBox β d × ℕ ↦
            (digitVal β (liftedBoxVal kv.1), kv.2)
          let mapTime := (2 * d + 1) * R₂.length
          let agg := coalesceSortedM mapped
          ⟨some agg.ret, baseTime + certTime + mapTime + agg.time⟩
    have hfin_fail : ∀ (t₀ : ℕ) (R₁ : RecoveredList β d), goodAt L (some R₁) →
        ((runStageCappedPMF β d pStar (by omega) A_sp B_sp r₀ (numFinalPasses T) R₁).map
          (finMap t₀)).toOuterMeasure
          {res | res.ret.isNone} ≤ (16 : ℝ≥0∞)⁻¹ := by
      intro t₀ R₁ ⟨R₁', hR₁eq, hR₁, hcard₁⟩
      cases hR₁eq
      have hstage : (r₀ : ℝ) / (2 : ℝ) ^ L ≤ (β : ℝ) := by
        simpa [r₀, L, β] using stage_final_bound_le_beta (n := n) (T := T)
      have hcardβ : ((liftedSupp (residualVec D R₁)).card : ℝ) ≤ (β : ℝ) :=
        hcard₁.trans hstage
      have hcardβ_nat : (liftedSupp (residualVec D R₁)).card ≤ β := by exact_mod_cast hcardβ
      rw [runStageCappedPMF_eq_of_supp_le (by omega) hβ_pos hn hA hB hsupp_le
          (numFinalPasses T) hR₁,
        PMF.map_comp]
      set μ := runStagePMF β d pStar (by omega) A_sp B_sp (numFinalPasses T) R₁
      set U₁ := liftedSupp (residualVec D R₁)
      have hle_union :
          (μ.map (finMap t₀ ∘ fun res : TimeM ℕ (RecoveredList β d) ↦
            ⟨some res.ret, res.time + numFinalPasses T⟩)).toOuterMeasure {res | res.ret.isNone} ≤
          μ.toOuterMeasure (⋃ u ∈ U₁, {res | u ∈ liftedSupp (residualVec D res.ret)}) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
          Cslib.Probability.PMF.tsum_map_mul,
          Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_le_tsum fun res ↦ ?_
        by_cases hsupp_res : res ∈ μ.support
        · gcongr
          have ⟨hsound, hsub⟩ := runStagePMF_sound (by omega) hβ_pos hn hA hB
            (numFinalPasses T) hR₁ res hsupp_res
          by_cases hne : (liftedSupp (residualVec D res.ret)).Nonempty
          · obtain ⟨u, hu⟩ := hne
            have hmem : res ∈ ⋃ u ∈ U₁, {res' | u ∈ liftedSupp (residualVec D res'.ret)} :=
              Set.mem_biUnion (hsub hu) hu
            rw [Set.indicator_of_mem hmem, Pi.one_apply, Set.indicator_apply]
            split_ifs <;> simp
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            have hall : ∀ u ∈ liftedSupp D, u ∈ res.ret.map Prod.fst := by
              intro u hu
              by_contra hnot
              have : u ∈ liftedSupp (residualVec D res.ret) :=
                mem_liftedSupp_residualVec_iff.mpr ⟨hu, hnot⟩
              rw [hne] at this; simp at this
            have hmass : (res.ret.map Prod.snd).sum =
                (A_sp.map Prod.snd).sum * (B_sp.map Prod.snd).sum := by
              rw [hA.sum_snd_eq_l1Norm, hB.sum_snd_eq_l1Norm]
              exact (mass_certificate_iff hβ_pos hn A B hsound).mp hall
            simp [finMap, hmass]
        · rw [PMF.mem_support_iff, not_not] at hsupp_res
          simp [hsupp_res]
      have hrat : ENNReal.ofReal (β : ℝ) * (pStar : ℝ≥0∞)⁻¹ ≤ (64 : ℝ≥0∞)⁻¹ := by
        have hp_ne0 : (pStar : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hp_ne_top : (pStar : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top pStar
        rw [ENNReal.mul_inv_le_iff hp_ne0 hp_ne_top]
        rw [show (64 : ℝ≥0∞)⁻¹ * (pStar : ℝ≥0∞) = (pStar : ℝ≥0∞) / 64 by
            rw [mul_comm, div_eq_mul_inv],
          ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          mul_comm _ (64 : ℝ≥0∞), show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num]
        have h64 : 64 * β ≤ pStar := by omega
        calc ENNReal.ofReal 64 * ENNReal.ofReal (β : ℝ) = ENNReal.ofReal (64 * (β : ℝ)) :=
              (ENNReal.ofReal_mul (by norm_num)).symm
          _ ≤ ENNReal.ofReal (pStar : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast h64)
          _ = (pStar : ℝ≥0∞) := ENNReal.ofReal_natCast pStar
      have hpow64 : (64 : ℝ≥0∞)⁻¹ ^ numFinalPasses T ≤ ((T + 2 : ℝ≥0∞) ^ 3)⁻¹ := by
        rw [← ENNReal.inv_pow]
        apply ENNReal.inv_le_inv.mpr
        have hnat : (T + 2) ^ 3 ≤ 64 ^ numFinalPasses T :=
          Nat.le_pow_clog (by norm_num : 1 < 64) ((T + 2) ^ 3)
        exact_mod_cast hnat
      calc (μ.map (finMap t₀ ∘ fun res : TimeM ℕ (RecoveredList β d) ↦
            ⟨some res.ret, res.time + numFinalPasses T⟩)).toOuterMeasure {res | res.ret.isNone}
          ≤ μ.toOuterMeasure (⋃ u ∈ U₁, {res | u ∈ liftedSupp (residualVec D res.ret)}) :=
            hle_union
        _ ≤ ∑ u ∈ U₁, μ.toOuterMeasure {res | u ∈ liftedSupp (residualVec D res.ret)} :=
            MeasureTheory.measure_biUnion_finset_le _ _
        _ ≤ ∑ _u ∈ U₁, (64 : ℝ≥0∞)⁻¹ ^ numFinalPasses T := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            exact (term_survival_prob_le hpStar_2β hβ_pos hn hA hB (numFinalPasses T) hR₁
              hcardβ hu).trans (pow_le_pow_left' hrat _)
        _ = (U₁.card : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ ^ numFinalPasses T := by simp
        _ ≤ (T + 2 : ℝ≥0∞) * ((T + 2 : ℝ≥0∞) ^ 3)⁻¹ := by
            gcongr
            exact_mod_cast (hcardβ_nat.trans (hβT.trans (by omega : T ≤ T + 2)))
        _ = ((T + 2 : ℝ≥0∞) ^ 2)⁻¹ := by
            have hTne0 : (T + 2 : ℝ≥0∞) ≠ 0 := by positivity
            have hTne_top : (T + 2 : ℝ≥0∞) ≠ ⊤ := by finiteness
            rw [show (T + 2 : ℝ≥0∞) ^ 3 = (T + 2) * (T + 2) ^ 2 by ring,
              ENNReal.mul_inv (Or.inl hTne0) (Or.inl hTne_top), ← mul_assoc,
              ENNReal.mul_inv_cancel hTne0 hTne_top, one_mul]
        _ ≤ (16 : ℝ≥0∞)⁻¹ := by
            apply ENNReal.inv_le_inv.mpr
            have h16 : 16 ≤ (T + 2) ^ 2 := by nlinarith
            exact_mod_cast h16
    let trialStep (geomRes : TimeM ℕ (Option (RecoveredList β d))) :
        PMF (TimeM ℕ (Option SparseVec)) :=
      match geomRes.ret with
      | none => PMF.pure ⟨none, (nextPrimeTableM (128 * r₀)).time + geomRes.time⟩
      | some R₁ =>
        (runStageCappedPMF β d pStar (by omega) A_sp B_sp r₀ (numFinalPasses T) R₁).map
          (finMap geomRes.time)
    set trialPMF : PMF (TimeM ℕ (Option SparseVec)) :=
      (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp L []).bind trialStep
    have hfail_tot : trialPMF.toOuterMeasure {res | res.ret.isNone} ≤
        (2 : ℝ≥0∞) / 63 + (16 : ℝ≥0∞)⁻¹ := by
      have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
        (runGeometricStagesPMF β d r₀ L nextP A_sp B_sp L [])
        trialStep
        {geomRes | goodAt L geomRes.ret}
        {res | res.ret.isNone}
        (16 : ℝ≥0∞)⁻¹
        (fun geomRes _ hgood ↦ by
          obtain ⟨R₁, hret, hR₁, hcard₁⟩ := hgood
          dsimp only [trialStep]
          rw [hret]
          exact hfin_fail geomRes.time R₁ ⟨R₁, rfl, hR₁, hcard₁⟩)
      exact hbind.trans (by gcongr; exact hgeom_bound)
    have hfail_lt : (2 : ℝ≥0∞) / 63 + (16 : ℝ≥0∞)⁻¹ < (1 : ℝ≥0∞) / 10 := by
      have hreal : (2 : ℝ) / 63 + 1 / 16 < 1 / 10 := by norm_num
      have hlhs : (2 : ℝ≥0∞) / 63 + (16 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ) / 63 + 1 / 16) := by
        rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num), one_div,
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      have hrhs : (1 : ℝ≥0∞) / 10 = ENNReal.ofReal ((1 : ℝ) / 10) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      rw [hlhs, hrhs]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hreal
    have hcompl :
        {res : TimeM ℕ (Option SparseVec) | res.ret.isSome}ᶜ = {res | res.ret.isNone} := by
      ext res; simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
    have hsum1 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal trialPMF
      {res | res.ret.isSome}
    rw [hcompl] at hsum1
    have h910 : (9 : ℝ≥0∞) / 10 + (1 : ℝ≥0∞) / 10 = 1 := by
      rw [← ENNReal.add_div, show (9 : ℝ≥0∞) + 1 = 10 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]
    have hlt_tot : trialPMF.toOuterMeasure {res | res.ret.isNone} < (1 : ℝ≥0∞) / 10 :=
      lt_of_le_of_lt hfail_tot hfail_lt
    change (9 : ℝ≥0∞) / 10 < trialPMF.toOuterMeasure {res | res.ret.isSome}
    by_contra hle
    push Not at hle
    have hlt1 : trialPMF.toOuterMeasure {res | res.ret.isSome} +
        trialPMF.toOuterMeasure {res | res.ret.isNone} < 1 := by
      have hne_top : trialPMF.toOuterMeasure {res | res.ret.isSome} ≠ ⊤ :=
        ne_top_of_le_ne_top (by finiteness) hle
      calc _ < (9 : ℝ≥0∞) / 10 + (1 : ℝ≥0∞) / 10 :=
        ENNReal.add_lt_add_of_le_of_lt hne_top hle hlt_tot
        _ = 1 := h910
    exact (ne_of_lt hlt1) hsum1

/-- Any sparse vector returned by `liftedTrialPMF` has length at most `2 ^ liftDim n T * T`. -/
theorem liftedTrialPMF_ret_length_le {n T : ℕ} {A_sp B_sp : SparseVec}
    (res : TimeM ℕ (Option SparseVec)) (hres : res ∈ (liftedTrialPMF n T A_sp B_sp).support)
    (C_sp : SparseVec) (hret : res.ret = some C_sp) :
    C_sp.length ≤ 2 ^ liftDim n T * T := by
  unfold liftedTrialPMF at hres
  by_cases hzero : (A_sp.isEmpty || B_sp.isEmpty) = true
  · simp only [hzero, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres
    have hC : C_sp = [] := (Option.some.inj hret).symm
    subst hC
    simp
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff] at hres
    obtain ⟨geomRes, hgeom, hfin⟩ := hres
    cases hgeom_ret : geomRes.ret with
    | none =>
      rw [hgeom_ret] at hfin
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hfin
      subst hfin; simp at hret
    | some R₁ =>
      rw [hgeom_ret] at hfin
      simp only [PMF.mem_support_map_iff] at hfin
      obtain ⟨finRes, hfin_supp, rfl⟩ := hfin
      cases hfin_ret : finRes.ret with
      | none =>
        rw [hfin_ret] at hret; simp at hret
      | some R₂ =>
        rw [hfin_ret] at hret
        dsimp only at hret
        by_cases hmass :
            (R₂.map Prod.snd).sum = (A_sp.map Prod.snd).sum * (B_sp.map Prod.snd).sum
        · simp only [hmass, ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq] at hret
          subst hret
          have hR₁len : R₁.length ≤ 2 ^ liftDim n T * T :=
            runGeometricStagesPMF_length_le _ A_sp B_sp _ (le_refl _) (by simp) geomRes hgeom
              R₁ hgeom_ret
          have : NeZero (max 2 ((nextPrimeTableM (128 * (2 ^ liftDim n T * T))).ret
              (64 * liftBeta T))) := ⟨by omega⟩
          have hR₂len : R₂.length ≤ 2 ^ liftDim n T * T :=
            runStageCappedPMF_length_le (by omega) A_sp B_sp _ _ hR₁len finRes hfin_supp R₂ hfin_ret
          exact (coalesceSortedM_length_le _).trans (by simpa using hR₂len)
        · simp only [hmass, ne_eq, not_false_eq_true, ↓reduceIte] at hret
          simp at hret

/-- **Lemma `lem:lifted_trial` (Recovery trial, Vaughn `main.tex:562-569`)**:
Fix a constant `c : ℕ`, and suppose `n ≤ T ^ c` and `T ≥ max a (max b 2)`. Then
`liftedTrialPMF` takes $O_c(T \log(T + 2))$ operations, never returns an incorrect answer, and
when `T ≥ t`, returns `A ⋆ B` with probability strictly greater than `9 / 10`. -/
theorem liftedTrial_spec (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ {n T : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ},
        Represents A_sp A → Represents B_sp B →
        n ≤ T ^ c → max (supp A).card (max (supp B).card 2) ≤ T →
        (∀ res ∈ (liftedTrialPMF n T A_sp B_sp).support,
          res.time ≤ C * T * Nat.log 2 (T + 2) ∧
          ∀ C_sp, res.ret = some C_sp → Represents C_sp (conv A B)) ∧
        ((supp (conv A B)).card ≤ T →
          (9 : ℝ≥0∞) / 10 <
            (liftedTrialPMF n T A_sp B_sp).toOuterMeasure {res | res.ret.isSome}) := by
  let dMax := max 1 (8 * c)
  refine ⟨10000000 * dMax ^ 3 * 2 ^ dMax, by positivity, ?_⟩
  intro n T A_sp B_sp A B hA hB hnc hTmax
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hTmax)
  have hAlen : A_sp.length ≤ T := by
    rw [hA.length_eq_card_supp]; exact le_trans (le_max_left _ _) hTmax
  have hBlen : B_sp.length ≤ T := by
    rw [hB.length_eq_card_supp]; exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) hTmax)
  have hd_le : liftDim n T ≤ dMax := liftDim_le_of_le_pow hnc
  refine ⟨fun res hres ↦ ⟨?_, liftedTrialPMF_sound hA hB res hres⟩,
    fun hTt ↦ liftedTrialPMF_success_prob_gt hT2 hA hB hTt⟩
  have ht := liftedTrialPMF_time_le_nat (n := n) hT2 hAlen hBlen res hres
  have h1 : (liftDim n T) ^ 3 ≤ dMax ^ 3 := Nat.pow_le_pow_left hd_le 3
  have h2 : 2 ^ liftDim n T ≤ 2 ^ dMax := Nat.pow_le_pow_right (by norm_num) hd_le
  have h3 : 10000000 * (liftDim n T) ^ 3 * 2 ^ liftDim n T ≤ 10000000 * dMax ^ 3 * 2 ^ dMax :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3))

end Papers.arxiv_2608_16123
