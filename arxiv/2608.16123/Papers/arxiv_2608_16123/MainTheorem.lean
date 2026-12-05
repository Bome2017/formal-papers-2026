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

public import Papers.arxiv_2608_16123.LengthReduction
public import Papers.arxiv_2608_16123.LasVegasCombinators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Simple Las Vegas Sparse Nonnegative Convolution

Final Las Vegas doubling-and-cap algorithms, expected running time, tail bound, and Theorem
`thm:main` (`main.tex:66-76`, `864-955`) of Trevor Vaughn, "A Simple Las Vegas Algorithm for
Sparse Nonnegative Convolution" (`arXiv:2608.16123`).

## Main definitions

- `validSparseBool`, `lasVegasConvWithRepsPMF`, `lasVegasConvPMF`, `tailReps`,
  `lasVegasConvScheduledPMF`: the geometric doubling Las Vegas algorithms capped at $U = 2n$.

## Main results

- `sparse_nonnegative_convolution`: **Theorem `thm:main` (`main.tex:66-76`)** — zero-error Las
  Vegas computation of `A ⋆ B` in $O(t \log(t + 2))$ expected time, and scheduled termination
  within $O(t \log(t + 2) \log(1 / \delta))$ time with probability at least $1 - \delta$ for
  every $0 < \delta \le 1/2$.
- `main_theorem_nondegenerate_witness`: concrete non-degenerate intended-domain joint witness
  confirming non-vacuity of all hypotheses and conclusions.

## References

- Trevor Vaughn, *A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution*,
  `arXiv:2608.16123` (2026), Introduction and Proof of Theorem 1.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean
open scoped ENNReal

/-- Decidable check that `L` is a valid sparse list for length `n`. -/
def validSparseBool (n : ℕ) (L : SparseVec) : Bool :=
  L.all (fun p ↦ decide (p.1 < n ∧ 0 < p.2)) && decide (L.map Prod.fst).Nodup

private theorem validSparseBool_eq_true_iff (n : ℕ) (L : SparseVec) :
    validSparseBool n L = true ↔ ValidSparse n L := by
  unfold validSparseBool
  rw [validSparse_iff]
  simp [Bool.and_eq_true, List.all_eq_true]

private theorem cap_trial_pos {n : ℕ} {A_sp B_sp : SparseVec}
    (hval : validSparseBool n A_sp = true ∧ validSparseBool n B_sp = true)
    (hne : (A_sp.isEmpty || B_sp.isEmpty) = false) :
    0 < (convolutionTrialPMF n (2 * n) A_sp B_sp).toOuterMeasure {r | r.ret.isSome} := by
  have hAv : ValidSparse n A_sp := (validSparseBool_eq_true_iff n A_sp).mp hval.1
  have hBv : ValidSparse n B_sp := (validSparseBool_eq_true_iff n B_sp).mp hval.2
  have hA := hAv.represents_denseOfSparse
  have hB := hBv.represents_denseOfSparse
  have hAnil : A_sp ≠ [] := by
    intro h0; simp [h0] at hne
  have hn_pos : 1 ≤ n := by
    cases h : A_sp with
    | nil => exact absurd h hAnil
    | cons p _ => have := (hAv.bounds (h ▸ List.mem_cons_self)).1; omega
  have ha_le : (supp (denseOfSparse n A_sp)).card ≤ n := by
    calc (supp (denseOfSparse n A_sp)).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hb_le : (supp (denseOfSparse n B_sp)).card ≤ n := by
    calc (supp (denseOfSparse n B_sp)).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have ht_le : (supp (conv (denseOfSparse n A_sp) (denseOfSparse n B_sp))).card ≤ 2 * n := by
    calc (supp (conv (denseOfSparse n A_sp) (denseOfSparse n B_sp))).card
        ≤ (Finset.univ : Finset (Fin (2 * n - 1))).card := Finset.card_le_univ _
      _ = 2 * n - 1 := Fintype.card_fin _
      _ ≤ 2 * n := by omega
  have hTmax : max (supp (denseOfSparse n A_sp)).card
      (max (supp (denseOfSparse n B_sp)).card 2) ≤ 2 * n := by omega
  have hgt := convolutionTrialPMF_success_prob_gt hA hB hTmax ht_le
  exact lt_trans (ENNReal.div_pos (by norm_num) (by norm_num)) hgt

/-- Parameterized Las Vegas algorithm running `q` independent trials at each doubling scale below
`2 * n` and repeating at `2 * n` until certified success (`main.tex:869-945`). -/
noncomputable def lasVegasConvWithRepsPMF (n q : ℕ) (A_sp B_sp : SparseVec) :
    PMF (TimeM ℕ SparseVec) :=
  if hzero : A_sp.isEmpty || B_sp.isEmpty then
    PMF.pure ⟨[], 1⟩
  else if hval : validSparseBool n A_sp = true ∧ validSparseBool n B_sp = true then
    let s := max A_sp.length (max B_sp.length 2)
    let scales := repeatEach q (doublingScales s (2 * n))
    let trials := scales.map fun T ↦ convolutionTrialPMF n T A_sp B_sp
    let hne : (A_sp.isEmpty || B_sp.isEmpty) = false := Bool.eq_false_iff.mpr hzero
    let tail := repeatUntilSuccess (convolutionTrialPMF n (2 * n) A_sp B_sp)
      (cap_trial_pos hval hne)
    runSchedule trials tail
  else
    PMF.pure ⟨[], 0⟩

/-- Main Las Vegas sparse nonnegative convolution algorithm (`q = 1`, expected time
$O(t \log(t + 2))$). -/
noncomputable def lasVegasConvPMF (n : ℕ) (A_sp B_sp : SparseVec) : PMF (TimeM ℕ SparseVec) :=
  lasVegasConvWithRepsPMF n 1 A_sp B_sp

/-- Repetition count $q_\delta = \max(1, \lceil \log_{10}(1/\delta) \rceil)$ for tail probability
$1 - \delta$ (`main.tex:935`). -/
noncomputable def tailReps (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (1 / δ) / Real.log 10))

/-- Tail-scheduled Las Vegas sparse nonnegative convolution algorithm (`q = q_δ`, terminating
within $O(t \log(t + 2) \log(1/\delta))$ time with probability $\ge 1 - \delta$). -/
noncomputable def lasVegasConvScheduledPMF (n : ℕ) (δ : ℝ) (A_sp B_sp : SparseVec) :
    PMF (TimeM ℕ SparseVec) :=
  lasVegasConvWithRepsPMF n (tailReps δ) A_sp B_sp

/-! ### Soundness and zero-input behavior -/

/-- Zero-error Las Vegas soundness of `lasVegasConvWithRepsPMF`: every outcome in the support
faithfully represents `conv A B`. -/
theorem lasVegasConvWithRepsPMF_sound {n q : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B)
    (res : TimeM ℕ SparseVec) (hres : res ∈ (lasVegasConvWithRepsPMF n q A_sp B_sp).support) :
    Represents res.ret (conv A B) := by
  unfold lasVegasConvWithRepsPMF at hres
  by_cases hzero : A_sp.isEmpty || B_sp.isEmpty
  · simp only [hzero, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres
    have hAB0 : conv A B = 0 := by
      rcases Bool.or_eq_true_iff.mp hzero with hAz | hBz
      · rw [hA.isEmpty_iff.mp hAz, conv_zero_left]
      · rw [hB.isEmpty_iff.mp hBz, conv_zero_right]
    rw [hAB0]; exact represents_nil_zero (2 * n - 1)
  · have hval : validSparseBool n A_sp = true ∧ validSparseBool n B_sp = true :=
      ⟨(validSparseBool_eq_true_iff n A_sp).mpr hA.valid,
       (validSparseBool_eq_true_iff n B_sp).mpr hB.valid⟩
    simp only [hzero, Bool.false_eq_true, ↓reduceDIte, hval.1, hval.2, and_self] at hres
    refine runSchedule_sound (P := fun C_sp ↦ Represents C_sp (conv A B)) _ _ ?_ ?_ res hres
    · intro μ hμ x hx C_sp hret
      obtain ⟨T, -, rfl⟩ := List.mem_map.mp hμ
      exact convolutionTrialPMF_sound hA hB x hx C_sp hret
    · intro y hy
      obtain ⟨t, ht⟩ := repeatUntilSuccess_sound _ y hy
      exact convolutionTrialPMF_sound hA hB ⟨some y.ret, t⟩ ht y.ret rfl

/-- Zero-input early return (`main.tex:135-136`): when `A = 0 ∨ B = 0`, `lasVegasConvWithRepsPMF`
returns `⟨[], 1⟩` deterministically in 1 step. -/
theorem lasVegasConvWithRepsPMF_zero_input {n q : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) (hzero : A = 0 ∨ B = 0) :
    lasVegasConvWithRepsPMF n q A_sp B_sp = PMF.pure ⟨[], 1⟩ := by
  have hb : (A_sp.isEmpty || B_sp.isEmpty) = true := by
    rcases hzero with rfl | rfl
    · simp [hA.isEmpty_iff.mpr rfl]
    · simp [hB.isEmpty_iff.mpr rfl]
  unfold lasVegasConvWithRepsPMF
  simp [hb]

/-! ### Expected-time and tail-bound analysis (`main.tex:866-955`) -/

private theorem nat_log_two_mul_pow_le {T : ℕ} (hT2 : 2 ≤ T) (j : ℕ) :
    Nat.log 2 (2 ^ j * T + 2) ≤ (j + 1) * Nat.log 2 (T + 2) := by
  have hlog2 : 2 ≤ Nat.log 2 (T + 2) :=
    Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ T + 2)
  have hlt : 2 ^ j * T + 2 < 2 ^ ((j + 1) * Nat.log 2 (T + 2) + 1) := by
    have hTlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (T + 2)
    have h1 : 2 ^ j * T + 2 ≤ 2 ^ j * (T + 2) := by
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      nlinarith
    have hexp : j + (Nat.log 2 (T + 2) + 1) ≤ (j + 1) * Nat.log 2 (T + 2) + 1 := by nlinarith
    calc 2 ^ j * T + 2 ≤ 2 ^ j * (T + 2) := h1
      _ < 2 ^ j * 2 ^ (Nat.log 2 (T + 2) + 1) := Nat.mul_lt_mul_of_pos_left hTlt (by positivity)
      _ = 2 ^ (j + (Nat.log 2 (T + 2) + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((j + 1) * Nat.log 2 (T + 2) + 1) := Nat.pow_le_pow_right (by norm_num) hexp
  exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)

private theorem succ_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega


private theorem list_sum_map_range (f : ℕ → ℕ) (K : ℕ) :
    ((List.range K).map f).sum = ∑ i ∈ Finset.range K, f i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem sum_succ_mul_half_pow_main (L : ℕ) :
    ∑ i ∈ Finset.range L, ((i + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i =
      4 - (2 * (L : ℝ) + 4) * (1 / 2 : ℝ) ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

private theorem fail_prob_le_one_tenth {n T : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B)
    (hTmax : max (supp A).card (max (supp B).card 2) ≤ T)
    (hTt : (supp (conv A B)).card ≤ T) :
    (convolutionTrialPMF n T A_sp B_sp).toOuterMeasure {x | x.ret.isNone} ≤ (1 : ℝ≥0∞) / 10 := by
  set μ := convolutionTrialPMF n T A_sp B_sp
  have hgt := convolutionTrialPMF_success_prob_gt hA hB hTmax hTt
  have hsum := prob_isSome_add_isNone μ
  have h910 : (9 : ℝ≥0∞) / 10 + (1 : ℝ≥0∞) / 10 = 1 := by
    rw [← ENNReal.add_div, show (9 : ℝ≥0∞) + 1 = 10 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  by_contra hgt1
  push Not at hgt1
  have hlt1 : 1 < μ.toOuterMeasure {x | x.ret.isSome} + μ.toOuterMeasure {x | x.ret.isNone} := by
    calc (1 : ℝ≥0∞) = (9 : ℝ≥0∞) / 10 + (1 : ℝ≥0∞) / 10 := h910.symm
      _ < μ.toOuterMeasure {x | x.ret.isSome} + μ.toOuterMeasure {x | x.ret.isNone} :=
          ENNReal.add_lt_add hgt hgt1
  exact (ne_of_gt hlt1) hsum

private theorem sum_pow_two_mul_lt (s k : ℕ) :
    (∑ i ∈ Finset.range k, 2 ^ i * s) ≤ 2 ^ k * s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith

private theorem nat_log_le_real_log_div (m : ℕ) :
    (Nat.log 2 (m + 2) : ℝ) ≤ (Real.log 2)⁻¹ * Real.log ((m : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ Nat.log 2 (m + 2) ≤ (m : ℝ) + 2 := by
    have hnat : 2 ^ Nat.log 2 (m + 2) ≤ m + 2 := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast hnat
  have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 (m + 2)) ≤ Real.log ((m : ℝ) + 2) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog_le
  rw [inv_mul_eq_div, le_div_iff₀ hlog2]
  exact hlog_le

/-- Expected running time bound for `lasVegasConvPMF` (`main.tex:866-929`):
there is a universal constant `C > 0` such that for all nonzero `A, B : Fin n → ℕ`,
`expectedTime (lasVegasConvPMF n A_sp B_sp) ≤ ENNReal.ofReal (C * t * Real.log (t + 2))`. -/
theorem sparse_nonnegative_convolution_expected_time :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ},
        Represents A_sp A → Represents B_sp B → A ≠ 0 → B ≠ 0 →
        expectedTime (lasVegasConvPMF n A_sp B_sp) ≤
          ENNReal.ofReal (C * ((supp (conv A B)).card : ℝ) *
            Real.log (((supp (conv A B)).card : ℝ) + 2)) := by
  let Cconv : ℕ := 10000000 * 112 ^ 3 * 2 ^ 112
  refine ⟨32 * (Cconv : ℝ) * (Real.log 2)⁻¹, by positivity, ?_⟩
  intro n A_sp B_sp A B hA hB hAne hBne
  set t := (supp (conv A B)).card
  have ht_pos : 1 ≤ t := Finset.Nonempty.card_pos (by
    obtain ⟨x, hx⟩ := supp_nonempty_iff.mpr hAne
    obtain ⟨y, hy⟩ := supp_nonempty_iff.mpr hBne
    exact ⟨⟨x.val + y.val, by omega⟩, mem_supp_conv_iff.mpr ⟨x, hx, y, hy, rfl⟩⟩)
  have hzero : ¬ (A_sp.isEmpty || B_sp.isEmpty) = true := by
    simp [Bool.or_eq_true, hA.isEmpty_iff, hB.isEmpty_iff, hAne, hBne]
  have hval : validSparseBool n A_sp = true ∧ validSparseBool n B_sp = true :=
    ⟨(validSparseBool_eq_true_iff n A_sp).mpr hA.valid,
     (validSparseBool_eq_true_iff n B_sp).mpr hB.valid⟩
  have hne : (A_sp.isEmpty || B_sp.isEmpty) = false := Bool.eq_false_iff.mpr hzero
  set s := max A_sp.length (max B_sp.length 2)
  set U := 2 * n
  have hs_eq : s = max (supp A).card (max (supp B).card 2) := by
    dsimp [s]; rw [hA.length_eq_card_supp, hB.length_eq_card_supp]
  have hs2 : 2 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs_le_2t : s ≤ 2 * t := by
    have hmax := (input_support_bounds hAne hBne).2.2
    rw [hs_eq]; omega
  have ht_le_U : t ≤ U := by
    calc t ≤ (Finset.univ : Finset (Fin (2 * n - 1))).card := Finset.card_le_univ _
      _ = 2 * n - 1 := Fintype.card_fin _
      _ ≤ U := by omega
  have hn_pos : 1 ≤ n := by
    obtain ⟨x, _⟩ := supp_nonempty_iff.mpr hAne; exact Nat.pos_of_ne_zero (by omega)
  have hs_le_U : s ≤ U := by
    have ha_le : (supp A).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    have hb_le : (supp B).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    rw [hs_eq]; omega
  -- Helper: expected time at cap U
  have hcap_exp : expectedTime (repeatUntilSuccess (convolutionTrialPMF n U A_sp B_sp)
      (cap_trial_pos hval hne)) ≤
      2 * ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞) := by
    have hB_U : ∀ x ∈ (convolutionTrialPMF n U A_sp B_sp).support,
        x.time ≤ Cconv * U * Nat.log 2 (U + 2) :=
      convolutionTrialPMF_time_le hs_le_U
    have hp_gt := convolutionTrialPMF_success_prob_gt hA hB (hs_eq ▸ hs_le_U) ht_le_U
    have hexp := repeatUntilSuccess_expected_time_le (cap_trial_pos hval hne) hB_U
    have hinv_le : ((convolutionTrialPMF n U A_sp B_sp).toOuterMeasure {x | x.ret.isSome})⁻¹ ≤
      2 := by
      have hhalf : (1 : ℝ≥0∞) / 2 ≤
          (convolutionTrialPMF n U A_sp B_sp).toOuterMeasure {x | x.ret.isSome} := by
        have h12 : (1 : ℝ≥0∞) / 2 ≤ (9 : ℝ≥0∞) / 10 := by
          have hr : (1 : ℝ) / 2 ≤ 9 / 10 := by norm_num
          have h1 : (1 : ℝ≥0∞) / 2 = ENNReal.ofReal ((1 : ℝ) / 2) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
          have h2 : (9 : ℝ≥0∞) / 10 = ENNReal.ofReal ((9 : ℝ) / 10) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
          rw [h1, h2]; exact ENNReal.ofReal_le_ofReal hr
        exact h12.trans hp_gt.le
      calc _ ≤ ((1 : ℝ≥0∞) / 2)⁻¹ := ENNReal.inv_le_inv.mpr hhalf
        _ = 2 := by rw [one_div, inv_inv]
    calc _ ≤ ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞) *
            ((convolutionTrialPMF n U A_sp B_sp).toOuterMeasure {x | x.ret.isSome})⁻¹ := by
          simpa [div_eq_mul_inv] using hexp
      _ ≤ ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞) * 2 := by gcongr
      _ = 2 * ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞) := mul_comm _ _
  -- Decompose doublingScales s U
  obtain ⟨K, hscales, hltU, hgeU⟩ := doublingScales_eq_map_range s U (by omega)
  have hrep1 : repeatEach 1 (doublingScales s U) = doublingScales s U :=
    repeatEach_one (doublingScales s U)
  have hmain_eq : lasVegasConvPMF n A_sp B_sp =
      runSchedule ((doublingScales s U).map fun T ↦ convolutionTrialPMF n T A_sp B_sp)
        (repeatUntilSuccess (convolutionTrialPMF n U A_sp B_sp) (cap_trial_pos hval hne)) := by
    unfold lasVegasConvPMF lasVegasConvWithRepsPMF
    simp only [hzero, Bool.false_eq_true, ↓reduceDIte, hval.1, hval.2, and_self]
    change runSchedule ((repeatEach 1 (doublingScales s U)).map _) _ = _
    rw [hrep1]
  rw [hmain_eq, hscales]
  -- Core bound in terms of T* ≤ 2 * t
  have hcore : ∃ Tstar : ℕ, 2 ≤ Tstar ∧ Tstar ≤ 2 * t ∧
      expectedTime (runSchedule
          (((List.range K).map fun i ↦ 2 ^ i * s).map fun T ↦ convolutionTrialPMF n T A_sp B_sp)
          (repeatUntilSuccess (convolutionTrialPMF n U A_sp B_sp) (cap_trial_pos hval hne))) ≤
        8 * ((Cconv * Tstar * Nat.log 2 (Tstar + 2) : ℕ) : ℝ≥0∞) := by
    -- Split into Case A (all scales < t) vs Case B (some scale i < K satisfies t ≤ 2^i * s)
    by_cases hall : ∀ i < K, 2 ^ i * s < t
    · -- Case A: T* = U ≤ 2 * t
      have hU_le_2t : U ≤ 2 * t := by
        cases K with
        | zero => simp at hgeU; omega
        | succ K' =>
          have hprev := hall K' (Nat.lt_succ_self K')
          calc U ≤ 2 ^ (K' + 1) * s := hgeU
            _ = 2 * (2 ^ K' * s) := by rw [pow_succ']; ring
            _ ≤ 2 * t := by omega
      refine ⟨U, by omega, hU_le_2t, ?_⟩
      let Bs := (List.range K).map fun i ↦ Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2)
      have hF2 : List.Forall₂ (fun μ B ↦ ∀ x ∈ μ.support, x.time ≤ B)
          (((List.range K).map fun i ↦ 2 ^ i * s).map fun T ↦ convolutionTrialPMF n T A_sp B_sp)
          Bs := by
        rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun i _ ↦ ?_
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
        exact convolutionTrialPMF_time_le (by nlinarith : s ≤ 2 ^ i * s)
      have hpre := expectedTime_prefix_le _ Bs
        (repeatUntilSuccess (convolutionTrialPMF n U A_sp B_sp) (cap_trial_pos hval hne)) hF2
      have hBs_sum : Bs.sum ≤ 2 * (Cconv * U * Nat.log 2 (U + 2)) := by
        have hsum_eq : Bs.sum =
            ∑ i ∈ Finset.range K, Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2) := by
          dsimp [Bs]; rw [list_sum_map_range]
        rw [hsum_eq]
        have h1 : (∑ i ∈ Finset.range K, Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2)) ≤
            ∑ i ∈ Finset.range K, Cconv * (2 ^ i * s) * Nat.log 2 (U + 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have := hltU i (Finset.mem_range.mp hi)
          exact Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega))
        have h2 : (∑ i ∈ Finset.range K, Cconv * (2 ^ i * s) * Nat.log 2 (U + 2)) =
            Cconv * Nat.log 2 (U + 2) * (∑ i ∈ Finset.range K, 2 ^ i * s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        have h3 : ∑ i ∈ Finset.range K, 2 ^ i * s ≤ 2 * U := by
          cases K with
          | zero => simp
          | succ K' =>
            have hprev := hltU K' (Nat.lt_succ_self K')
            calc ∑ i ∈ Finset.range (K' + 1), 2 ^ i * s
                ≤ 2 ^ (K' + 1) * s := sum_pow_two_mul_lt s (K' + 1)
              _ = 2 * (2 ^ K' * s) := by rw [pow_succ']; ring
              _ ≤ 2 * U := by omega
        calc Bs.sum ≤ Cconv * Nat.log 2 (U + 2) * (2 * U) := by
              rw [hsum_eq]; exact h1.trans (h2 ▸ Nat.mul_le_mul_left _ h3)
          _ = 2 * (Cconv * U * Nat.log 2 (U + 2)) := by ring
      calc _ ≤ (Bs.sum : ℝ≥0∞) + 2 * ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞) :=
            hpre.trans (by gcongr)
        _ ≤ 2 * ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞) +
            2 * ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞) := by
            gcongr; exact_mod_cast hBs_sum
        _ ≤ 8 * ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞) := by
            have : (2 : ℝ≥0∞) + 2 ≤ 8 := by norm_num
            calc _ = ((2 : ℝ≥0∞) + 2) * ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞) := by ring
              _ ≤ 8 * ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞) := by gcongr
    · -- Case B: let k* be the smallest index < K with t ≤ 2^k* * s
      push Not at hall
      let kstar := Nat.find hall
      have hkstar_spec : kstar < K ∧ t ≤ 2 ^ kstar * s := Nat.find_spec hall
      have hkstar_min : ∀ i < kstar, 2 ^ i * s < t := by
        intro i hi
        have := Nat.find_min hall hi
        push Not at this
        exact this (lt_trans hi hkstar_spec.1)
      set Tstar := 2 ^ kstar * s
      have hTstar_ge2 : 2 ≤ Tstar :=
        hs2.trans (Nat.le_mul_of_pos_left s (Nat.one_le_pow kstar 2 (by norm_num)))
      have hTstar_le_2t : Tstar ≤ 2 * t := by
        cases hk0 : kstar with
        | zero => simpa [Tstar, hk0] using hs_le_2t
        | succ k' =>
          have hprev := hkstar_min k' (by omega)
          calc Tstar = 2 ^ (k' + 1) * s := by simp [Tstar, hk0]
            _ = 2 * (2 ^ k' * s) := by rw [pow_succ']; ring
            _ ≤ 2 * t := by omega
      refine ⟨Tstar, hTstar_ge2, hTstar_le_2t, ?_⟩
      set q := K - kstar
      have hK_eq : K = kstar + q := by omega
      have hrange_split : List.range K =
          List.range kstar ++ (List.range q).map (fun j ↦ kstar + j) := by
        rw [hK_eq, List.range_add]
      rw [hrange_split, List.map_append, List.map_append, runSchedule_append]
      -- Prefix bound (indices 0 .. kstar - 1)
      let Bpre := (List.range kstar).map fun i ↦ Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2)
      have hFpre : List.Forall₂ (fun μ B ↦ ∀ x ∈ μ.support, x.time ≤ B)
          (((List.range kstar).map fun i ↦ 2 ^ i * s).map fun T ↦ convolutionTrialPMF n T A_sp B_sp)
          Bpre := by
        rw [List.map_map]
        refine List.Forall₂.imp (fun _ _ h ↦ h) (List.forall₂_map_left_iff.mpr ?_)
        rw [List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun i _ ↦ ?_
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
        exact convolutionTrialPMF_time_le (by nlinarith : s ≤ 2 ^ i * s)
      have hpre_exp := expectedTime_prefix_le _ Bpre
        (runSchedule
          ((((List.range q).map fun j ↦ kstar + j).map fun i ↦ 2 ^ i * s).map
            fun T ↦ convolutionTrialPMF n T A_sp B_sp)
          (repeatUntilSuccess (convolutionTrialPMF n U A_sp B_sp) (cap_trial_pos hval hne)))
        hFpre
      have hBpre_sum : Bpre.sum ≤ Cconv * Tstar * Nat.log 2 (Tstar + 2) := by
        have hsum_eq : Bpre.sum =
            ∑ i ∈ Finset.range kstar, Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2) := by
          dsimp [Bpre]; rw [list_sum_map_range]
        rw [hsum_eq]
        have h1 : (∑ i ∈ Finset.range kstar, Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2)) ≤
            ∑ i ∈ Finset.range kstar, Cconv * (2 ^ i * s) * Nat.log 2 (Tstar + 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hle : 2 ^ i * s ≤ Tstar :=
            Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num)
              (le_of_lt (Finset.mem_range.mp hi)))
          exact Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega))
        have h2 : (∑ i ∈ Finset.range kstar, Cconv * (2 ^ i * s) * Nat.log 2 (Tstar + 2)) =
            Cconv * Nat.log 2 (Tstar + 2) * (∑ i ∈ Finset.range kstar, 2 ^ i * s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        calc _ ≤ Cconv * Nat.log 2 (Tstar + 2) * Tstar :=
              h1.trans (h2 ▸ Nat.mul_le_mul_left _ (sum_pow_two_mul_lt s kstar))
          _ = Cconv * Tstar * Nat.log 2 (Tstar + 2) := by ring
      -- Suffix bound (indices kstar + j for j = 0 .. q - 1)
      let Bsuf := (List.range q).map fun j ↦
        Cconv * (2 ^ j * Tstar) * Nat.log 2 (2 ^ j * Tstar + 2)
      have hsuf_trials_eq :
          (((List.range q).map fun j ↦ kstar + j).map fun i ↦ 2 ^ i * s).map
            (fun T ↦ convolutionTrialPMF n T A_sp B_sp) =
          (List.range q).map fun j ↦ convolutionTrialPMF n (2 ^ j * Tstar) A_sp B_sp := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun j _ ↦ ?_
        have heq : 2 ^ (kstar + j) * s = 2 ^ j * Tstar := by
          dsimp [Tstar]; rw [pow_add]; ring
        simp only [Function.comp, heq]
      rw [hsuf_trials_eq] at hpre_exp ⊢
      have hFsuf : List.Forall₂ (fun μ B ↦
          (∀ x ∈ μ.support, x.time ≤ B) ∧ μ.toOuterMeasure {x | x.ret.isNone} ≤ (1 : ℝ≥0∞) / 10)
          ((List.range q).map fun j ↦ convolutionTrialPMF n (2 ^ j * Tstar) A_sp B_sp) Bsuf := by
        refine List.Forall₂.imp (fun _ _ h ↦ h) (List.forall₂_map_left_iff.mpr ?_)
        rw [List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun j _ ↦ ?_
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        have hgeTstar : Tstar ≤ 2 ^ j * Tstar := Nat.le_mul_of_pos_left Tstar h1
        have hges : s ≤ 2 ^ j * Tstar :=
          (Nat.le_mul_of_pos_left s (Nat.one_le_pow kstar 2 (by norm_num))).trans hgeTstar
        exact ⟨convolutionTrialPMF_time_le hges,
          fail_prob_le_one_tenth hA hB (hs_eq ▸ hges) (hkstar_spec.2.trans hgeTstar)⟩
      have hsuf_exp := expectedTime_suffix_le ((1 : ℝ≥0∞) / 10) _ Bsuf
        (repeatUntilSuccess (convolutionTrialPMF n U A_sp B_sp) (cap_trial_pos hval hne)) hFsuf
      have hBsuf_len : Bsuf.length = q := by simp [Bsuf]
      rw [hBsuf_len] at hsuf_exp
      set base : ℝ≥0∞ := ((Cconv * Tstar * Nat.log 2 (Tstar + 2) : ℕ) : ℝ≥0∞)
      -- Bound suffix sum ≤ 4 * base
      have hsuf_sum_le :
          (∑ j ∈ Finset.range q, ((1 : ℝ≥0∞) / 10) ^ j * ((Bsuf.getD j 0 : ℕ) : ℝ≥0∞)) ≤
            4 * base := by
        have hterm_le : ∀ j ∈ Finset.range q,
            ((1 : ℝ≥0∞) / 10) ^ j * ((Bsuf.getD j 0 : ℕ) : ℝ≥0∞) ≤
              ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) * base := by
          intro j hj
          have hjq : j < q := Finset.mem_range.mp hj
          have hget : Bsuf.getD j 0 = Cconv * (2 ^ j * Tstar) * Nat.log 2 (2 ^ j * Tstar + 2) := by
            simp [Bsuf, List.getD_eq_getElem?_getD, hjq]
          rw [hget]
          have hlogj := nat_log_two_mul_pow_le hTstar_ge2 j
          have hBnat : Cconv * (2 ^ j * Tstar) * Nat.log 2 (2 ^ j * Tstar + 2) ≤
              2 ^ j * (j + 1) * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) := by
            calc _ ≤ Cconv * (2 ^ j * Tstar) * ((j + 1) * Nat.log 2 (Tstar + 2)) :=
                  Nat.mul_le_mul_left _ hlogj
              _ = 2 ^ j * (j + 1) * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) := by ring
          have h15 : ((1 : ℝ≥0∞) / 10) ^ j * ((2 ^ j * (j + 1) : ℕ) : ℝ≥0∞) ≤
              ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by
            have hl : ((1 : ℝ≥0∞) / 10) ^ j * ((2 ^ j * (j + 1) : ℕ) : ℝ≥0∞) =
                ENNReal.ofReal (((1 : ℝ) / 10) ^ j * ((2 ^ j * (j + 1) : ℕ) : ℝ)) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
                ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast]
              norm_num
            rw [hl]
            apply ENNReal.ofReal_le_ofReal
            have h15_le : ((1 : ℝ) / 10) ^ j * (2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ j := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
            push_cast
            have hjpos : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
            nlinarith
          calc ((1 : ℝ≥0∞) / 10) ^ j * ((Cconv * (2 ^ j * Tstar) *
                  Nat.log 2 (2 ^ j * Tstar + 2) : ℕ) : ℝ≥0∞)
              ≤ ((1 : ℝ≥0∞) / 10) ^ j * (((2 ^ j * (j + 1) : ℕ) : ℝ≥0∞) * base) := by
                gcongr; dsimp [base]; exact_mod_cast hBnat
            _ = (((1 : ℝ≥0∞) / 10) ^ j * ((2 ^ j * (j + 1) : ℕ) : ℝ≥0∞)) * base := by ring
            _ ≤ ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) * base := by gcongr
        calc _ ≤ ∑ j ∈ Finset.range q, ENNReal.ofReal (((j +
          1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) * base :=
              Finset.sum_le_sum hterm_le
          _ = (∑ j ∈ Finset.range q, ENNReal.ofReal (((j +
            1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j)) * base := by
              rw [Finset.sum_mul]
          _ = ENNReal.ofReal (∑ j ∈ Finset.range q, ((j +
            1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) * base := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
          _ ≤ ENNReal.ofReal 4 * base := by
              gcongr
              rw [sum_succ_mul_half_pow_main]
              have hnn : (0 : ℝ) ≤ (2 * (q : ℝ) + 4) * (1 / 2 : ℝ) ^ q := by positivity
              linarith
          _ = 4 * base := by norm_num
      -- Bound capped tail contribution ≤ 2 * base
      have htail_le : ((1 : ℝ≥0∞) / 10) ^ q *
          expectedTime (repeatUntilSuccess (convolutionTrialPMF n U A_sp B_sp)
            (cap_trial_pos hval hne)) ≤ 2 * base := by
        have hU_le : U ≤ 2 ^ q * Tstar := by
          calc U ≤ 2 ^ K * s := hgeU
            _ = 2 ^ (kstar + q) * s := by rw [hK_eq]
            _ = 2 ^ q * Tstar := by dsimp [Tstar]; rw [pow_add]; ring
        have hlogU : Nat.log 2 (U + 2) ≤ (q + 1) * Nat.log 2 (Tstar + 2) :=
          (Nat.log_mono_right (by omega : U + 2 ≤ 2 ^ q * Tstar + 2)).trans
            (nat_log_two_mul_pow_le hTstar_ge2 q)
        have hUnat : Cconv * U * Nat.log 2 (U + 2) ≤
            2 ^ q * (q + 1) * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) := by
          calc Cconv * U * Nat.log 2 (U + 2)
              ≤ Cconv * (2 ^ q * Tstar) * ((q + 1) * Nat.log 2 (Tstar + 2)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hU_le) hlogU
            _ = 2 ^ q * (q + 1) * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) := by ring
        have hq_le1 : ((1 : ℝ≥0∞) / 10) ^ q * ((2 ^ q * (q + 1) : ℕ) : ℝ≥0∞) ≤ 1 := by
          have hl : ((1 : ℝ≥0∞) / 10) ^ q * ((2 ^ q * (q + 1) : ℕ) : ℝ≥0∞) =
              ENNReal.ofReal (((1 : ℝ) / 10) ^ q * ((2 ^ q * (q + 1) : ℕ) : ℝ)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast]
            norm_num
          rw [hl, ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have hqpow : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast succ_le_two_pow q
          calc ((1 : ℝ) / 10) ^ q * ((2 ^ q * (q + 1) : ℕ) : ℝ)
              = ((1 : ℝ) / 10) ^ q * (2 : ℝ) ^ q * ((q + 1 : ℕ) : ℝ) := by push_cast; ring
            _ ≤ ((1 : ℝ) / 10) ^ q * (2 : ℝ) ^ q * (2 : ℝ) ^ q :=
                mul_le_mul_of_nonneg_left hqpow (by positivity)
            _ = (4 / 10 : ℝ) ^ q := by rw [← mul_pow, ← mul_pow]; norm_num
            _ ≤ 1 ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
            _ = 1 := one_pow q
        calc ((1 : ℝ≥0∞) / 10) ^ q * expectedTime _
            ≤ ((1 : ℝ≥0∞) / 10) ^ q * (2 * ((Cconv * U * Nat.log 2 (U + 2) : ℕ) : ℝ≥0∞)) := by
              gcongr
          _ ≤ ((1 : ℝ≥0∞) / 10) ^ q * (2 * (((2 ^ q * (q + 1) : ℕ) : ℝ≥0∞) * base)) := by
              gcongr; dsimp [base]; exact_mod_cast hUnat
          _ = 2 * (((1 : ℝ≥0∞) / 10) ^ q * ((2 ^ q * (q + 1) : ℕ) : ℝ≥0∞)) * base := by ring
          _ ≤ 2 * 1 * base := by gcongr
          _ = 2 * base := by ring
      calc _ ≤ (Bpre.sum : ℝ≥0∞) + expectedTime _ := hpre_exp
        _ ≤ base + (4 * base + 2 * base) :=
            add_le_add (by dsimp [base]; exact_mod_cast hBpre_sum)
              (hsuf_exp.trans (add_le_add hsuf_sum_le htail_le))
        _ ≤ 8 * base := by
            have : (1 : ℝ≥0∞) + (4 + 2) ≤ 8 := by norm_num
            calc base + (4 * base + 2 * base) = ((1 : ℝ≥0∞) + (4 + 2)) * base := by ring
              _ ≤ 8 * base := by gcongr
  -- Convert 8 * Cconv * T* * log_2(T* + 2) to ENNReal.ofReal (32 * Cconv / log 2 * t * log(t+2))
  obtain ⟨Tstar, _, hTstar_le_2t, hbound⟩ := hcore
  refine hbound.trans ?_
  have hreal : (8 * (Cconv * Tstar * Nat.log 2 (Tstar + 2) : ℕ) : ℝ) ≤
      32 * (Cconv : ℝ) * (Real.log 2)⁻¹ * (t : ℝ) * Real.log ((t : ℝ) + 2) := by
    have hlog_Tstar : (Nat.log 2 (Tstar + 2) : ℝ) ≤
        (Real.log 2)⁻¹ * Real.log ((Tstar : ℝ) + 2) := nat_log_le_real_log_div Tstar
    have hTstar_sq : (Tstar : ℝ) + 2 ≤ ((t : ℝ) + 2) ^ 2 := by
      have h1 : (Tstar : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hTstar_le_2t
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht_pos
      nlinarith
    have hlog_sq : Real.log ((Tstar : ℝ) + 2) ≤ 2 * Real.log ((t : ℝ) + 2) := by
      have := Real.log_le_log (by positivity) hTstar_sq
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlog_comb : (Nat.log 2 (Tstar + 2) : ℝ) ≤
        2 * (Real.log 2)⁻¹ * Real.log ((t : ℝ) + 2) := by
      have hinv_pos : 0 ≤ (Real.log 2)⁻¹ := by positivity
      calc (Nat.log 2 (Tstar + 2) : ℝ)
          ≤ (Real.log 2)⁻¹ * Real.log ((Tstar : ℝ) + 2) := hlog_Tstar
        _ ≤ (Real.log 2)⁻¹ * (2 * Real.log ((t : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hlog_sq hinv_pos
        _ = 2 * (Real.log 2)⁻¹ * Real.log ((t : ℝ) + 2) := by ring
    have hTstar_real : (Tstar : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hTstar_le_2t
    have hlog_nonneg : 0 ≤ Real.log ((t : ℝ) + 2) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht_pos; linarith)
    have hCpos : (0 : ℝ) ≤ Cconv := by positivity
    push_cast
    calc 8 * ((Cconv : ℝ) * (Tstar : ℝ) * (Nat.log 2 (Tstar + 2) : ℝ))
        ≤ 8 * ((Cconv : ℝ) * (2 * (t : ℝ)) * (2 * (Real.log 2)⁻¹ * Real.log ((t : ℝ) + 2))) := by
          gcongr
      _ = 32 * (Cconv : ℝ) * (Real.log 2)⁻¹ * (t : ℝ) * Real.log ((t : ℝ) + 2) := by ring
  have hcast : 8 * ((Cconv * Tstar * Nat.log 2 (Tstar + 2) : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (8 * (Cconv * Tstar * Nat.log 2 (Tstar + 2) : ℕ) : ℝ) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; norm_num
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Tail running time bound for `lasVegasConvScheduledPMF` (`main.tex:933-955`):
there is a universal constant `C > 0` such that for all nonzero `A, B : Fin n → ℕ` and every
`0 < δ ≤ 1 / 2`, `lasVegasConvScheduledPMF n δ A_sp B_sp` terminates within
`C * t * Real.log (t + 2) * Real.log (1 / δ)` time with probability at least `1 - δ`. -/
theorem sparse_nonnegative_convolution_tail_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ} {δ : ℝ},
        Represents A_sp A → Represents B_sp B → A ≠ 0 → B ≠ 0 →
        0 < δ → δ ≤ 1 / 2 →
        ENNReal.ofReal (1 - δ) ≤
          (lasVegasConvScheduledPMF n δ A_sp B_sp).toOuterMeasure
            {res | (res.time : ℝ) ≤ C * ((supp (conv A B)).card : ℝ) *
              Real.log (((supp (conv A B)).card : ℝ) + 2) * Real.log (1 / δ)} := by
  let Cconv : ℕ := 10000000 * 112 ^ 3 * 2 ^ 112
  let Ctail : ℝ := 16 * (Cconv : ℝ) * (Real.log 2)⁻¹ * ((Real.log 10)⁻¹ + (Real.log 2)⁻¹)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨Ctail, by positivity, ?_⟩
  intro n A_sp B_sp A B δ hA hB hAne hBne hδpos hδhalf
  set t := (supp (conv A B)).card
  have ht_pos : 1 ≤ t := Finset.Nonempty.card_pos (by
    obtain ⟨x, hx⟩ := supp_nonempty_iff.mpr hAne
    obtain ⟨y, hy⟩ := supp_nonempty_iff.mpr hBne
    exact ⟨⟨x.val + y.val, by omega⟩, mem_supp_conv_iff.mpr ⟨x, hx, y, hy, rfl⟩⟩)
  have hzero : ¬ (A_sp.isEmpty || B_sp.isEmpty) = true := by
    simp [Bool.or_eq_true, hA.isEmpty_iff, hB.isEmpty_iff, hAne, hBne]
  have hval : validSparseBool n A_sp = true ∧ validSparseBool n B_sp = true :=
    ⟨(validSparseBool_eq_true_iff n A_sp).mpr hA.valid,
     (validSparseBool_eq_true_iff n B_sp).mpr hB.valid⟩
  have hne : (A_sp.isEmpty || B_sp.isEmpty) = false := Bool.eq_false_iff.mpr hzero
  set s := max A_sp.length (max B_sp.length 2)
  set U := 2 * n
  set qδ := tailReps δ
  have hs_eq : s = max (supp A).card (max (supp B).card 2) := by
    dsimp [s]; rw [hA.length_eq_card_supp, hB.length_eq_card_supp]
  have hs2 : 2 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs_le_2t : s ≤ 2 * t := by
    have hmax := (input_support_bounds hAne hBne).2.2
    rw [hs_eq]; omega
  have ht_le_U : t ≤ U := by
    calc t ≤ (Finset.univ : Finset (Fin (2 * n - 1))).card := Finset.card_le_univ _
      _ = 2 * n - 1 := Fintype.card_fin _
      _ ≤ U := by omega
  have hn_pos : 1 ≤ n := by
    obtain ⟨x, _⟩ := supp_nonempty_iff.mpr hAne; exact Nat.pos_of_ne_zero (by omega)
  have hs_le_U : s ≤ U := by
    have ha_le : (supp A).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    have hb_le : (supp B).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    rw [hs_eq]; omega
  -- Key properties of qδ = max 1 ⌈log(1/δ) / log 10⌉
  have h10_pow : ((1 : ℝ≥0∞) / 10) ^ qδ ≤ ENNReal.ofReal δ := by
    have hceil : Real.log (1 / δ) / Real.log 10 ≤ (qδ : ℝ) := by
      have h1 : Real.log (1 / δ) / Real.log 10 ≤ (Nat.ceil (Real.log (1 / δ) / Real.log 10) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.log (1 / δ) / Real.log 10) : ℝ) ≤ (qδ : ℝ) := by
        exact_mod_cast le_max_right 1 _
      exact h1.trans h2
    have hlog_le : Real.log (1 / δ) ≤ Real.log ((10 : ℝ) ^ qδ) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog10_pos).mp hceil
    have hexp : 1 / δ ≤ (10 : ℝ) ^ qδ := by
      have := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at this
    have hreal : ((1 : ℝ) / 10) ^ qδ ≤ δ := by
      rw [one_div, inv_pow, ← one_div]
      exact (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ hδpos).mp hexp |> fun h ↦ by linarith)
    have hl : ((1 : ℝ≥0∞) / 10) ^ qδ = ENNReal.ofReal (((1 : ℝ) / 10) ^ qδ) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [hl]
    exact ENNReal.ofReal_le_ofReal hreal
  have hqδ_le : (qδ : ℝ) ≤ ((Real.log 10)⁻¹ + (Real.log 2)⁻¹) * Real.log (1 / δ) := by
    have h2_le : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδpos]; linarith
    have hlog2_le : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h2_le
    have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log (1 / δ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hlog2_pos, one_mul]; exact hlog2_le
    have hceil_lt : (Nat.ceil (Real.log (1 / δ) / Real.log 10) : ℝ) ≤
        Real.log (1 / δ) / Real.log 10 + 1 := by
      have hnn : 0 ≤ Real.log (1 / δ) / Real.log 10 :=
        div_nonneg (hlog2_pos.le.trans hlog2_le) hlog10_pos.le
      exact le_of_lt (Nat.ceil_lt_add_one hnn)
    have hmax_le : (qδ : ℝ) ≤ max 1 (Real.log (1 / δ) / Real.log 10 + 1) := by
      dsimp [qδ, tailReps]
      push_cast
      exact max_le_max_left 1 hceil_lt
    have hsum_le : max 1 (Real.log (1 / δ) / Real.log 10 + 1) ≤
        Real.log (1 / δ) / Real.log 10 + 1 :=
      max_le (by linarith [div_nonneg (hlog2_pos.le.trans hlog2_le) hlog10_pos.le]) le_rfl
    calc (qδ : ℝ) ≤ Real.log (1 / δ) / Real.log 10 + 1 := hmax_le.trans hsum_le
      _ ≤ (Real.log 10)⁻¹ * Real.log (1 / δ) + (Real.log 2)⁻¹ * Real.log (1 / δ) := by
          rw [div_eq_inv_mul]; gcongr
      _ = ((Real.log 10)⁻¹ + (Real.log 2)⁻¹) * Real.log (1 / δ) := by ring
  -- Unfold lasVegasConvScheduledPMF and show Pr[time > 4 * qδ * Cconv * T* * log_2(T* + 2)] ≤ δ
  obtain ⟨K, hscales, hltU, hgeU⟩ := doublingScales_eq_map_range s U (by omega)
  have hmain_eq : lasVegasConvScheduledPMF n δ A_sp B_sp =
      runSchedule ((repeatEach qδ ((List.range K).map fun i ↦ 2 ^ i * s)).map
          fun T ↦ convolutionTrialPMF n T A_sp B_sp)
        (repeatUntilSuccess (convolutionTrialPMF n U A_sp B_sp) (cap_trial_pos hval hne)) := by
    unfold lasVegasConvScheduledPMF lasVegasConvWithRepsPMF
    simp only [hzero, Bool.false_eq_true, ↓reduceDIte, hval.1, hval.2, and_self]
    change runSchedule ((repeatEach qδ (doublingScales s U)).map _) _ = _
    rw [hscales]
  have htail_core : ∃ Tstar : ℕ, Tstar ≤ 2 * t ∧
      (lasVegasConvScheduledPMF n δ A_sp B_sp).toOuterMeasure
        {res | 4 * qδ * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) < res.time} ≤
        ENNReal.ofReal δ := by
    rw [hmain_eq]
    by_cases hall : ∀ i < K, 2 ^ i * s < t
    · -- Case A: T* = U ≤ 2 * t; prefix scales all < U, cap U gives qδ trials
      have hU_le_2t : U ≤ 2 * t := by
        cases K with
        | zero => simp at hgeU; omega
        | succ K' =>
          have hprev := hall K' (Nat.lt_succ_self K')
          calc U ≤ 2 ^ (K' + 1) * s := hgeU
            _ = 2 * (2 ^ K' * s) := by rw [pow_succ']; ring
            _ ≤ 2 * t := by omega
      refine ⟨U, hU_le_2t, ?_⟩
      let scPre := repeatEach qδ ((List.range K).map fun i ↦ 2 ^ i * s)
      let Bpre := scPre.map fun T ↦ Cconv * T * Nat.log 2 (T + 2)
      have hFpre : List.Forall₂ (fun μ B ↦ ∀ x ∈ μ.support, x.time ≤ B)
          (scPre.map fun T ↦ convolutionTrialPMF n T A_sp B_sp) Bpre := by
        refine List.Forall₂.imp (fun _ _ h ↦ h) (List.forall₂_map_left_iff.mpr ?_)
        rw [List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun T hT ↦ ?_
        have hTs : s ≤ T := by
          have hmem := mem_of_mem_repeatEach hT
          simp only [List.mem_map, List.mem_range] at hmem
          obtain ⟨i, -, rfl⟩ := hmem
          exact Nat.le_mul_of_pos_left s (Nat.one_le_pow i 2 (by norm_num))
        exact convolutionTrialPMF_time_le hTs
      have hBpre_sum : Bpre.sum ≤ 2 * qδ * (Cconv * U * Nat.log 2 (U + 2)) := by
        have hflat : Bpre.sum = qδ * ((List.range K).map fun i ↦
            Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2)).sum := by
          dsimp [Bpre, scPre]
          rw [sum_map_repeatEach, List.map_map]
          rfl
        rw [hflat, list_sum_map_range]
        have h1 : (∑ i ∈ Finset.range K, Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2)) ≤
            2 * (Cconv * U * Nat.log 2 (U + 2)) := by
          have ha : (∑ i ∈ Finset.range K, Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2)) ≤
              ∑ i ∈ Finset.range K, Cconv * (2 ^ i * s) * Nat.log 2 (U + 2) :=
            Finset.sum_le_sum fun i hi ↦ by
              have hlt := hltU i (Finset.mem_range.mp hi)
              exact Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega))
          have hb : (∑ i ∈ Finset.range K, Cconv * (2 ^ i * s) * Nat.log 2 (U + 2)) =
              Cconv * Nat.log 2 (U + 2) * (∑ i ∈ Finset.range K, 2 ^ i * s) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          have hc : ∑ i ∈ Finset.range K, 2 ^ i * s ≤ 2 * U := by
            cases K with
            | zero => simp
            | succ K' =>
              have hprev := hltU K' (Nat.lt_succ_self K')
              calc _ ≤ 2 ^ (K' + 1) * s := sum_pow_two_mul_lt s (K' + 1)
                _ = 2 * (2 ^ K' * s) := by rw [pow_succ']; ring
                _ ≤ 2 * U := by omega
          calc _ ≤ Cconv * Nat.log 2 (U + 2) * (2 * U) := ha.trans (hb ▸ Nat.mul_le_mul_left _ hc)
            _ = 2 * (Cconv * U * Nat.log 2 (U + 2)) := by ring
        calc qδ * _ ≤ qδ * (2 * (Cconv * U * Nat.log 2 (U + 2))) := Nat.mul_le_mul_left qδ h1
          _ = 2 * qδ * (Cconv * U * Nat.log 2 (U + 2)) := by ring
      have hmono :
          {res : TimeM ℕ SparseVec | 4 * qδ * (Cconv * U * Nat.log 2 (U + 2)) < res.time} ⊆
          {res | Bpre.sum + qδ * (Cconv * U * Nat.log 2 (U + 2)) < res.time} := by
        intro res hres
        simp only [Set.mem_ofPred_eq] at hres ⊢
        have h2q : 2 * qδ * (Cconv * U * Nat.log 2 (U + 2)) =
            2 * (qδ * (Cconv * U * Nat.log 2 (U + 2))) := by ring
        have h4q : 4 * qδ * (Cconv * U * Nat.log 2 (U + 2)) =
            4 * (qδ * (Cconv * U * Nat.log 2 (U + 2))) := by ring
        omega
      have hfail_U := fail_prob_le_one_tenth hA hB (hs_eq ▸ hs_le_U) ht_le_U
      refine (MeasureTheory.measure_mono hmono).trans ?_
      refine (tail_prob_prefix_le _ Bpre _ (qδ * (Cconv * U * Nat.log 2 (U + 2))) hFpre).trans ?_
      have h3 := repeatUntilSuccess_tail_prob_le (cap_trial_pos hval hne)
        (convolutionTrialPMF_time_le hs_le_U) qδ
      exact h3.trans ((pow_le_pow_left' hfail_U qδ).trans h10_pow)
    · -- Case B: k* < K with T* = 2^k* * s ≥ t and T* ≤ 2 * t
      push Not at hall
      let kstar := Nat.find hall
      have hkstar_spec : kstar < K ∧ t ≤ 2 ^ kstar * s := Nat.find_spec hall
      have hkstar_min : ∀ i < kstar, 2 ^ i * s < t := by
        intro i hi
        have := Nat.find_min hall hi; push Not at this
        exact this (lt_trans hi hkstar_spec.1)
      set Tstar := 2 ^ kstar * s
      have hTstar_le_2t : Tstar ≤ 2 * t := by
        cases hk0 : kstar with
        | zero => simpa [Tstar, hk0] using hs_le_2t
        | succ k' =>
          have hprev := hkstar_min k' (by omega)
          calc Tstar = 2 ^ (k' + 1) * s := by simp [Tstar, hk0]
            _ = 2 * (2 ^ k' * s) := by rw [pow_succ']; ring
            _ ≤ 2 * t := by omega
      refine ⟨Tstar, hTstar_le_2t, ?_⟩
      set qrem := K - (kstar + 1)
      have hK_eq : K = kstar + (1 + qrem) := by omega
      have hrange_split : List.range K =
          List.range kstar ++ (kstar :: (List.range qrem).map (fun j ↦ kstar + 1 + j)) := by
        rw [hK_eq, List.range_add, List.range_add]
        simp [List.range_one, add_assoc]
      have hrep_split :
          repeatEach qδ ((List.range K).map fun i ↦ 2 ^ i * s) =
          repeatEach qδ ((List.range kstar).map fun i ↦ 2 ^ i * s) ++
            List.replicate qδ Tstar ++
            repeatEach qδ (((List.range qrem).map fun j ↦ kstar + 1 +
              j).map fun i ↦ 2 ^ i * s) := by
        rw [hrange_split, List.map_append, List.map_cons, repeatEach_append, repeatEach_cons,
          List.append_assoc]
      rw [hrep_split, List.map_append, List.map_append, runSchedule_append, runSchedule_append,
        List.map_replicate]
      let scPre := repeatEach qδ ((List.range kstar).map fun i ↦ 2 ^ i * s)
      let Bpre := scPre.map fun T ↦ Cconv * T * Nat.log 2 (T + 2)
      have hFpre : List.Forall₂ (fun μ B ↦ ∀ x ∈ μ.support, x.time ≤ B)
          (scPre.map fun T ↦ convolutionTrialPMF n T A_sp B_sp) Bpre := by
        refine List.Forall₂.imp (fun _ _ h ↦ h) (List.forall₂_map_left_iff.mpr ?_)
        rw [List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun T hT ↦ ?_
        have hTs : s ≤ T := by
          have hmem := mem_of_mem_repeatEach hT
          simp only [List.mem_map, List.mem_range] at hmem
          obtain ⟨i, -, rfl⟩ := hmem
          exact Nat.le_mul_of_pos_left s (Nat.one_le_pow i 2 (by norm_num))
        exact convolutionTrialPMF_time_le hTs
      have hBpre_sum : Bpre.sum ≤ qδ * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) := by
        have hflat : Bpre.sum = qδ * ((List.range kstar).map fun i ↦
            Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2)).sum := by
          dsimp [Bpre, scPre]
          rw [sum_map_repeatEach, List.map_map]
          rfl
        rw [hflat, list_sum_map_range]
        have h1 : (∑ i ∈ Finset.range kstar, Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2)) ≤
            Cconv * Tstar * Nat.log 2 (Tstar + 2) := by
          have ha : (∑ i ∈ Finset.range kstar, Cconv * (2 ^ i * s) * Nat.log 2 (2 ^ i * s + 2)) ≤
              ∑ i ∈ Finset.range kstar, Cconv * (2 ^ i * s) * Nat.log 2 (Tstar + 2) :=
            Finset.sum_le_sum fun i hi ↦
              Nat.mul_le_mul_left _ (Nat.log_mono_right (by
                have hle : 2 ^ i * s ≤ Tstar :=
                  Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num)
                    (le_of_lt (Finset.mem_range.mp hi)))
                omega))
          have hb : (∑ i ∈ Finset.range kstar, Cconv * (2 ^ i * s) * Nat.log 2 (Tstar + 2)) =
              Cconv * Nat.log 2 (Tstar + 2) * (∑ i ∈ Finset.range kstar, 2 ^ i * s) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          calc _ ≤ Cconv * Nat.log 2 (Tstar + 2) * Tstar :=
                ha.trans (hb ▸ Nat.mul_le_mul_left _ (sum_pow_two_mul_lt s kstar))
            _ = Cconv * Tstar * Nat.log 2 (Tstar + 2) := by ring
        exact Nat.mul_le_mul_left qδ h1
      have hmono :
          {res : TimeM ℕ SparseVec | 4 * qδ * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) < res.time} ⊆
          {res | Bpre.sum + qδ * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) < res.time} := by
        intro res hres
        simp only [Set.mem_ofPred_eq] at hres ⊢
        have h4q : 4 * qδ * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) =
            4 * (qδ * (Cconv * Tstar * Nat.log 2 (Tstar + 2))) := by ring
        omega
      have hs_le_Tstar : s ≤ Tstar :=
        Nat.le_mul_of_pos_left s (Nat.one_le_pow kstar 2 (by norm_num))
      have hfail_Tstar := fail_prob_le_one_tenth hA hB (hs_eq ▸ hs_le_Tstar) hkstar_spec.2
      refine (MeasureTheory.measure_mono hmono).trans ?_
      refine (tail_prob_prefix_le _ Bpre _
        (qδ * (Cconv * Tstar * Nat.log 2 (Tstar + 2))) hFpre).trans ?_
      refine (tail_prob_replicate_le (convolutionTrialPMF n Tstar A_sp B_sp) _
        (convolutionTrialPMF_time_le hs_le_Tstar) qδ).trans ?_
      exact (pow_le_pow_left' hfail_Tstar qδ).trans h10_pow
  -- Convert complement event {time ≤ ...} ≥ 1 - δ
  obtain ⟨Tstar, hTstar_le_2t, hbad_le⟩ := htail_core
  have hreal_bound :
      ((4 * qδ * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) : ℕ) : ℝ) ≤
        Ctail * (t : ℝ) * Real.log ((t : ℝ) + 2) * Real.log (1 / δ) := by
    have hlog_Tstar := nat_log_le_real_log_div Tstar
    have hTstar_sq : (Tstar : ℝ) + 2 ≤ ((t : ℝ) + 2) ^ 2 := by
      have h1 : (Tstar : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hTstar_le_2t
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht_pos
      nlinarith
    have hlog_sq : Real.log ((Tstar : ℝ) + 2) ≤ 2 * Real.log ((t : ℝ) + 2) := by
      have := Real.log_le_log (by positivity) hTstar_sq
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlog_comb : (Nat.log 2 (Tstar + 2) : ℝ) ≤
        2 * (Real.log 2)⁻¹ * Real.log ((t : ℝ) + 2) := by
      calc (Nat.log 2 (Tstar + 2) : ℝ)
          ≤ (Real.log 2)⁻¹ * Real.log ((Tstar : ℝ) + 2) := hlog_Tstar
        _ ≤ (Real.log 2)⁻¹ * (2 * Real.log ((t : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = 2 * (Real.log 2)⁻¹ * Real.log ((t : ℝ) + 2) := by ring
    have hTstar_real : (Tstar : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hTstar_le_2t
    have hlog_nonneg : 0 ≤ Real.log ((t : ℝ) + 2) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht_pos; linarith)
    have hlogδ_nonneg : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδpos]; linarith)
    push_cast
    calc 4 * (qδ : ℝ) * ((Cconv : ℝ) * (Tstar : ℝ) * (Nat.log 2 (Tstar + 2) : ℝ))
        ≤ 4 * (((Real.log 10)⁻¹ + (Real.log 2)⁻¹) * Real.log (1 / δ)) *
            ((Cconv : ℝ) * (2 * (t : ℝ)) * (2 * (Real.log 2)⁻¹ * Real.log ((t : ℝ) + 2))) := by
          gcongr
      _ = Ctail * (t : ℝ) * Real.log ((t : ℝ) + 2) * Real.log (1 / δ) := by dsimp [Ctail]; ring
  set goodSet : Set (TimeM ℕ SparseVec) :=
    {res | (res.time : ℝ) ≤ Ctail * (t : ℝ) * Real.log ((t : ℝ) + 2) * Real.log (1 / δ)}
  have hcompl_sub : goodSetᶜ ⊆
      {res | 4 * qδ * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) < res.time} := by
    intro res hres
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, goodSet, not_le] at hres ⊢
    by_contra hle
    push Not at hle
    have hleR : (res.time : ℝ) ≤ ((4 * qδ * (Cconv * Tstar * Nat.log 2 (Tstar + 2)) : ℕ) : ℝ) := by
      exact_mod_cast hle
    exact not_lt.mpr (hleR.trans hreal_bound) hres
  have hbad_good : (lasVegasConvScheduledPMF n δ A_sp B_sp).toOuterMeasure goodSetᶜ ≤
      ENNReal.ofReal δ :=
    (MeasureTheory.measure_mono hcompl_sub).trans hbad_le
  have hsum1 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
    (lasVegasConvScheduledPMF n δ A_sp B_sp) goodSet
  have h1sub : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hδpos.le, sub_add_cancel, ENNReal.ofReal_one]
  by_contra hlt
  push Not at hlt
  have hlt1 : (lasVegasConvScheduledPMF n δ A_sp B_sp).toOuterMeasure goodSet +
      (lasVegasConvScheduledPMF n δ A_sp B_sp).toOuterMeasure goodSetᶜ < 1 := by
    calc _ < ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbad_good)
            hlt hbad_good
      _ = 1 := h1sub
  exact (ne_of_lt hlt1) hsum1

/-- **Theorem `thm:main` (Sparse nonnegative convolution, Vaughn `main.tex:66-76`, `864-955`)**:
There are universal constants `C₁, C₂ > 0` such that for all `n : ℕ`, all nonnegative vectors
`A, B : Fin n → ℕ` with sparse representations `A_sp, B_sp`, and `t = |supp (A ⋆ B)|`:
1. **Zero-error Las Vegas soundness**: `lasVegasConvPMF n A_sp B_sp` and
   `lasVegasConvScheduledPMF n δ A_sp B_sp` terminate with probability `1` and every outcome in
   their support faithfully represents `conv A B`.
2. **Zero-input early return**: when `A = 0 ∨ B = 0`, both algorithms return `⟨[], 1⟩`
   deterministically in `1` step.
3. **Expected time**: when `A ≠ 0` and `B ≠ 0`, `lasVegasConvPMF n A_sp B_sp` has expected
   running time at most `C₁ * t * Real.log (t + 2)`.
4. **Tail bound**: when `A ≠ 0` and `B ≠ 0`, for every `0 < δ ≤ 1 / 2`,
   `lasVegasConvScheduledPMF n δ A_sp B_sp` terminates within
   `C₂ * t * Real.log (t + 2) * Real.log (1 / δ)` time with probability at least `1 - δ`. -/
theorem sparse_nonnegative_convolution :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {n : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ},
        Represents A_sp A → Represents B_sp B →
        (∀ res ∈ (lasVegasConvPMF n A_sp B_sp).support, Represents res.ret (conv A B)) ∧
        (∀ δ : ℝ, ∀ res ∈ (lasVegasConvScheduledPMF n δ A_sp B_sp).support,
          Represents res.ret (conv A B)) ∧
        ((A = 0 ∨ B = 0) →
          lasVegasConvPMF n A_sp B_sp = PMF.pure ⟨[], 1⟩ ∧
          ∀ δ : ℝ, lasVegasConvScheduledPMF n δ A_sp B_sp = PMF.pure ⟨[], 1⟩) ∧
        (A ≠ 0 → B ≠ 0 →
          expectedTime (lasVegasConvPMF n A_sp B_sp) ≤
            ENNReal.ofReal (C₁ * ((supp (conv A B)).card : ℝ) *
              Real.log (((supp (conv A B)).card : ℝ) + 2)) ∧
          ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
            ENNReal.ofReal (1 - δ) ≤
              (lasVegasConvScheduledPMF n δ A_sp B_sp).toOuterMeasure
                {res | (res.time : ℝ) ≤ C₂ * ((supp (conv A B)).card : ℝ) *
                  Real.log (((supp (conv A B)).card : ℝ) + 2) * Real.log (1 / δ)}) := by
  obtain ⟨C₁, hC₁, hexp⟩ := sparse_nonnegative_convolution_expected_time
  obtain ⟨C₂, hC₂, htail⟩ := sparse_nonnegative_convolution_tail_bound
  refine ⟨C₁, C₂, hC₁, hC₂, fun hA hB ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact lasVegasConvWithRepsPMF_sound hA hB
  · intro δ; exact lasVegasConvWithRepsPMF_sound hA hB
  · intro hzero
    exact ⟨lasVegasConvWithRepsPMF_zero_input hA hB hzero,
      fun δ ↦ lasVegasConvWithRepsPMF_zero_input hA hB hzero⟩
  · intro hAne hBne
    exact ⟨hexp hA hB hAne hBne, fun hδpos hδhalf ↦ htail hA hB hAne hBne hδpos hδhalf⟩

/-! ### Non-degenerate intended-domain joint witness -/

/-- Concrete non-degenerate joint witness on `n = 5`, `A = ![0, 3, 0, 2, 0]`,
`B = ![1, 0, 4, 0, 0]`: both vectors are strictly sparse and nonzero (`a = 2, b = 2, t = 3`,
with nontrivial collision at index `3` where `(A ⋆ B)_3 = 3 * 4 + 2 * 1 = 14`), verifying joint
non-vacuity of all hypotheses of `sparse_nonnegative_convolution`, `convolutionTrial_spec`, and
`liftedTrial_spec` on genuine intended-domain objects. -/
theorem main_theorem_nondegenerate_witness :
    let A : Fin 5 → ℕ := ![0, 3, 0, 2, 0]
    let B : Fin 5 → ℕ := ![1, 0, 4, 0, 0]
    let A_sp : SparseVec := toSparse A
    let B_sp : SparseVec := toSparse B
    Represents A_sp A ∧ Represents B_sp B ∧ A ≠ 0 ∧ B ≠ 0 ∧
      (supp A).card = 2 ∧ (supp B).card = 2 ∧ (supp (conv A B)).card = 3 ∧
      (∃ res ∈ (lasVegasConvPMF 5 A_sp B_sp).support, Represents res.ret (conv A B)) := by
  intro A B A_sp B_sp
  have hA : Represents A_sp A := toSparse_represents A
  have hB : Represents B_sp B := toSparse_represents B
  have hAne : A ≠ 0 := by intro h; have := congrFun h 1; simp [A] at this
  have hBne : B ≠ 0 := by intro h; have := congrFun h 0; simp [B] at this
  have hsuppA_eq : supp A = ({1, 3} : Finset (Fin 5)) := by
    ext i; fin_cases i <;> simp [mem_supp_iff, A]
  have hsuppA : (supp A).card = 2 := by rw [hsuppA_eq]; decide
  have hsuppB_eq : supp B = ({0, 2} : Finset (Fin 5)) := by
    ext i; fin_cases i <;> simp [mem_supp_iff, B]
  have hsuppB : (supp B).card = 2 := by rw [hsuppB_eq]; decide
  have hsuppC_eq : supp (conv A B) = ({1, 3, 5} : Finset (Fin 9)) := by
    ext z; fin_cases z <;> simp [mem_supp_iff, conv_apply, Fin.sum_univ_five, A, B]
  have hsuppC : (supp (conv A B)).card = 3 := by rw [hsuppC_eq]; decide
  have hnonempty : (lasVegasConvPMF 5 A_sp B_sp).support.Nonempty :=
    PMF.support_nonempty _
  obtain ⟨res, hres⟩ := hnonempty
  exact ⟨hA, hB, hAne, hBne, hsuppA, hsuppB, hsuppC, res, hres,
    lasVegasConvWithRepsPMF_sound hA hB res hres⟩

end Papers.arxiv_2608_16123
