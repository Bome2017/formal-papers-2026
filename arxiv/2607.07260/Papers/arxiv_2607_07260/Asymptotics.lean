module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Hovhannes Harutyunyan,
   "Sparse Relaxed Broadcast Graphs", arXiv:2607.07260, https://arxiv.org/abs/2607.07260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2607_07260.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics of `F(s)` and Refutation of Lemma 2.1

Analyzes `f(s, m) = ∑_{i=0}^m C(s - m, i)` and `F(s) = max_{0 ≤ m ≤ s} f(s, m)` from Lemma 2.1
(`lem:technical-asymp-1`, `main.tex:383-395`) of Fraigniaud and Harutyunyan,
*Sparse Relaxed Broadcast Graphs* (`arXiv:2607.07260`).

## Main results

- `maxTruncBinom_le_fib`: elementary universal upper bound `F(s) ≤ Nat.fib (s + 1)`.
- `not_tendsto_maxTruncBinom_div_goldenRatio_pow_one`: **Case-2 refutation** of the literal claim
  `F(s) = (1 ± o(1)) φ^s` in Lemma 2.1 (`main.tex:388`).
- `maxTruncBinom_lower_bound` and `maxTruncBinom_upper_bound`: sharp asymptotic scaling
  `c₁ φ^s / √s ≤ F(s) ≤ c₂ φ^s / √s` for all `s ≥ 1`.
- `tendsto_maxTruncBinom_div_goldenRatio_pow_zero`: `F(s) / φ^s → 0` as `s → ∞`.
- `tendsto_maxTruncBinom_argmax`: the valid second part of Lemma 2.1 (`main.tex:390-394`), showing
  every maximizer sequence `m_s ≤ s` with `f(s, m_s) = F(s)` satisfies `m_s / s → β`.
-/

public section

namespace Papers.arxiv_2607_07260

open Filter Topology

/-! ### Elementary Fibonacci Upper Bound and Case-2 Disproof of Lemma 2.1 -/

/-- Shallow diagonal sum of Pascal's triangle equals `Nat.fib (s + 1)`. -/
theorem sum_choose_sub_eq_fib (s : ℕ) :
    ∑ i ∈ Finset.range (s + 1), (s - i).choose i = Nat.fib (s + 1) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    match s with
    | 0 => simp [Nat.fib]
    | 1 => simp [Finset.sum_range_succ, Nat.fib]
    | s + 2 =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right]
      have hterm : ∀ i ∈ Finset.range (s + 2),
          (s + 2 - (i + 1)).choose (i + 1) = (s + 1 - i).choose (i + 1) := fun i _ ↦ by
        congr 1; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
      have hlast : (s + 1 - (s + 1)).choose (s + 1 + 1) = 0 := by simp
      rw [hlast, add_zero]
      have hpascal : ∀ i ∈ Finset.range (s + 1),
          (s + 1 - i).choose (i + 1) = (s - i).choose i + (s - i).choose (i + 1) := by
        intro i hi
        have hlt : i < s + 1 := Finset.mem_range.mp hi
        have hsub : s + 1 - i = (s - i) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ]
      rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib]
      have h1 : ∑ i ∈ Finset.range (s + 1), (s - i).choose i = Nat.fib (s + 1) :=
        ih s (by omega)
      have h2 : ∑ i ∈ Finset.range (s + 1), (s - i).choose (i + 1) + 1 = Nat.fib (s + 2) := by
        have ih1 := ih (s + 1) (by omega)
        rw [Finset.sum_range_succ'] at ih1
        simp only [Nat.sub_zero, Nat.choose_zero_right] at ih1
        have hcongr : ∀ i ∈ Finset.range (s + 1),
            (s + 1 - (i + 1)).choose (i + 1) = (s - i).choose (i + 1) := fun i _ ↦ by
          congr 1; omega
        rw [Finset.sum_congr rfl hcongr] at ih1
        exact ih1
      have hfib3 : Nat.fib (s + 2 + 1) = Nat.fib (s + 1) + Nat.fib (s + 2) := Nat.fib_add_two
      omega

/-- For every `m ≤ s`, `f(s, m) ≤ Nat.fib (s + 1)`. -/
theorem truncBinomCount_le_fib {s m : ℕ} (hm : m ≤ s) :
    truncBinomCount s m ≤ Nat.fib (s + 1) := by
  rw [truncBinomCount_eq]
  calc ∑ i ∈ Finset.range (m + 1), (s - m).choose i
      ≤ ∑ i ∈ Finset.range (m + 1), (s - i).choose i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact Nat.choose_le_choose i (by omega)
    _ ≤ ∑ i ∈ Finset.range (s + 1), (s - i).choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hm))
    _ = Nat.fib (s + 1) := sum_choose_sub_eq_fib s

/-- For every `s : ℕ`, `F(s) ≤ Nat.fib (s + 1)`. -/
theorem maxTruncBinom_le_fib (s : ℕ) : maxTruncBinom s ≤ Nat.fib (s + 1) := by
  obtain ⟨m, hm, hmax⟩ := exists_eq_maxTruncBinom s
  rw [← hmax]
  exact truncBinomCount_le_fib hm

/-- Limit of `Nat.fib (s + 1) / φ ^ s` is `φ / √5 < 1`. -/
theorem tendsto_fib_succ_div_goldenRatio_pow :
    Tendsto (fun s : ℕ ↦ (Nat.fib (s + 1) : ℝ) / Real.goldenRatio ^ s) atTop
      (𝓝 (Real.goldenRatio / Real.sqrt 5)) := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hratio_abs : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, abs_of_pos hphi_pos, div_lt_one hphi_pos, abs_lt]
    constructor
    · linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
    · linarith [Real.goldenConj_neg, Real.one_lt_goldenRatio]
  have hpow : Tendsto (fun s : ℕ ↦ (Real.goldenConj / Real.goldenRatio) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio_abs
  have hlim : Tendsto
      (fun s : ℕ ↦ (Real.goldenRatio -
        Real.goldenConj * (Real.goldenConj / Real.goldenRatio) ^ s) / Real.sqrt 5)
      atTop (𝓝 ((Real.goldenRatio - Real.goldenConj * 0) / Real.sqrt 5)) := by
    exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)).div_const _)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr fun s ↦ ?_
  rw [Real.coe_fib_eq (s + 1)]
  have hphi_ne : Real.goldenRatio ^ s ≠ 0 := pow_ne_zero s hphi_pos.ne'
  rw [pow_succ', pow_succ', div_pow]
  field_simp [hphi_ne]

/-- **Case-2 Refutation of Lemma 2.1 (`lem:technical-asymp-1`, `main.tex:383-395`)**:
The literal claim `F(s) = (1 ± o(1)) · φ^s` as `s → +∞` is false, because
`F(s) ≤ Nat.fib (s + 1)` implies `limsup (F(s) / φ^s) ≤ φ / √5 < 1` (and in fact
`F(s) / φ^s → 0`, as shown by `tendsto_maxTruncBinom_div_goldenRatio_pow_zero`). -/
theorem not_tendsto_maxTruncBinom_div_goldenRatio_pow_one :
    ¬ Tendsto (fun s : ℕ ↦ (maxTruncBinom s : ℝ) / Real.goldenRatio ^ s) atTop (𝓝 1) := by
  intro hlim
  have hle : ∀ s : ℕ, (maxTruncBinom s : ℝ) / Real.goldenRatio ^ s ≤
      (Nat.fib (s + 1) : ℝ) / Real.goldenRatio ^ s := fun s ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxTruncBinom_le_fib s))
      (pow_nonneg Real.goldenRatio_pos.le s)
  have h1 : (1 : ℝ) ≤ Real.goldenRatio / Real.sqrt 5 :=
    le_of_tendsto_of_tendsto hlim tendsto_fib_succ_div_goldenRatio_pow (Eventually.of_forall hle)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 5 ≤ Real.goldenRatio := (one_le_div hsqrt5_pos).mp h1
  have h3 : 1 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold Real.goldenRatio at h2
  linarith

/-! ### Stirling Bounds and Entropy Calculus for `Θ(φ^s / √s)` -/

/-- Global Stirling upper bound `n! ≤ e · √n · (n / e)^n` for all `n ≥ 1`. -/
private theorem factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hanti : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
    change Stirling.stirlingSeq (n - 1 + 1) ≤ Stirling.stirlingSeq 1 at h
    rwa [Nat.sub_add_cancel hn] at h
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hmul := (div_le_iff₀ hdenom_pos).mp hanti
  have hsqrt : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n :=
    Real.sqrt_mul (by norm_num) n
  rw [hsqrt] at hmul
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  calc (Nat.factorial n : ℝ) ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt n *
          ((n : ℝ) / Real.exp 1) ^ n) := hmul
    _ = Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by field_simp [hsq2_ne]

/-- Exact algebraic bounds on `√5`: `22 / 10 < √5` and `√5 < 9 / 4`. -/
private theorem sqrt_five_bounds : (22 / 10 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 9 / 4 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- `goldenBeta` lies strictly in `(1 / 4, 3 / 10)`. -/
theorem goldenBeta_bounds : (1 / 4 : ℝ) < goldenBeta ∧ goldenBeta < 3 / 10 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  have hpos : 0 < Real.sqrt 5 := by linarith
  rw [goldenBeta_eq]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- Key identity `1 - 2 * goldenBeta = 1 / √5`. -/
private theorem one_sub_two_goldenBeta : 1 - 2 * goldenBeta = 1 / Real.sqrt 5 := by
  have hpos : Real.sqrt 5 ≠ 0 := by positivity
  rw [goldenBeta_eq]
  field_simp [hpos]
  ring

/-- Key identity `(1 - goldenBeta) / (1 - 2 * goldenBeta) = φ`. -/
private theorem one_sub_goldenBeta_div :
    (1 - goldenBeta) / (1 - 2 * goldenBeta) = Real.goldenRatio := by
  have hpos : Real.sqrt 5 ≠ 0 := by positivity
  rw [one_sub_two_goldenBeta, goldenBeta_eq]
  unfold Real.goldenRatio
  field_simp [hpos]
  ring

/-- Key identity `(1 - 2 * goldenBeta) / goldenBeta = φ`. -/
private theorem one_sub_two_goldenBeta_div :
    (1 - 2 * goldenBeta) / goldenBeta = Real.goldenRatio := by
  have hpos : Real.sqrt 5 ≠ 0 := by positivity
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 - 1 ≠ 0 := by linarith [sqrt_five_bounds.1]
  rw [one_sub_two_goldenBeta, goldenBeta_eq]
  unfold Real.goldenRatio
  field_simp [hpos, hne]
  nlinarith [hsq]

/-- Key quadratic identity `(1 - 2 * goldenBeta) ^ 2 = goldenBeta * (1 - goldenBeta)`. -/
private theorem goldenBeta_stationarity :
    (1 - 2 * goldenBeta) ^ 2 = goldenBeta * (1 - goldenBeta) := by
  have h1 := one_sub_goldenBeta_div
  have h2 := one_sub_two_goldenBeta_div
  have hgb_pos : 0 < goldenBeta := by linarith [goldenBeta_bounds.1]
  have h12_pos : 0 < 1 - 2 * goldenBeta := by linarith [goldenBeta_bounds.2]
  have heq : (1 - goldenBeta) / (1 - 2 * goldenBeta) = (1 - 2 * goldenBeta) / goldenBeta :=
    h1.trans h2.symm
  have := (div_eq_div_iff h12_pos.ne' hgb_pos.ne').mp heq
  nlinarith

/-- Binary entropy profile governing `C(s - m, m)`:
`g(t) = (1 - t) log(1 - t) - t log t - (1 - 2t) log(1 - 2t)`. -/
private noncomputable def binomEntropy (t : ℝ) : ℝ :=
  (1 - t) * Real.log (1 - t) - t * Real.log t - (1 - 2 * t) * Real.log (1 - 2 * t)

/-- Value of `binomEntropy` at the golden maximizer `β`: `g(β) = log φ`. -/
private theorem binomEntropy_goldenBeta : binomEntropy goldenBeta = Real.log Real.goldenRatio := by
  have hgb_pos : 0 < goldenBeta := by linarith [goldenBeta_bounds.1]
  have h1_pos : 0 < 1 - goldenBeta := by linarith [goldenBeta_bounds.2]
  have h12_pos : 0 < 1 - 2 * goldenBeta := by linarith [goldenBeta_bounds.2]
  have h1 : Real.log (1 - goldenBeta) - Real.log (1 - 2 * goldenBeta) =
      Real.log Real.goldenRatio := by
    rw [← Real.log_div h1_pos.ne' h12_pos.ne', one_sub_goldenBeta_div]
  have h2 : Real.log (1 - 2 * goldenBeta) - Real.log goldenBeta =
      Real.log Real.goldenRatio := by
    rw [← Real.log_div h12_pos.ne' hgb_pos.ne', one_sub_two_goldenBeta_div]
  unfold binomEntropy
  calc (1 - goldenBeta) * Real.log (1 - goldenBeta) - goldenBeta * Real.log goldenBeta -
        (1 - 2 * goldenBeta) * Real.log (1 - 2 * goldenBeta)
      = (1 - goldenBeta) * (Real.log (1 - goldenBeta) - Real.log (1 - 2 * goldenBeta)) +
        goldenBeta * (Real.log (1 - 2 * goldenBeta) - Real.log goldenBeta) := by ring
    _ = (1 - goldenBeta) * Real.log Real.goldenRatio +
        goldenBeta * Real.log Real.goldenRatio := by rw [h1, h2]
    _ = Real.log Real.goldenRatio := by ring

/-- First derivative of `binomEntropy` on `(0, 1 / 2)`. -/
private noncomputable def binomEntropyDeriv (t : ℝ) : ℝ :=
  Real.log ((1 - 2 * t) ^ 2 / (t * (1 - t)))

/-- `binomEntropy` has derivative `binomEntropyDeriv` on `(0, 1 / 2)`. -/
private theorem hasDerivAt_binomEntropy {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    HasDerivAt binomEntropy (binomEntropyDeriv t) t := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 - 2 * t := by linarith
  have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t :=
    hsub1.mul (hsub1.log h1.ne')
  have hd2 : HasDerivAt (fun x : ℝ ↦ x * Real.log x)
      (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
  have hsub2 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) t := by
    have hmul : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    simpa using hmul.const_sub (1 : ℝ)
  have hd3 : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x) * Real.log (1 - 2 * x))
      ((-2) * Real.log (1 - 2 * t) + (1 - 2 * t) * ((-2) / (1 - 2 * t))) t :=
    hsub2.mul (hsub2.log h2.ne')
  have hcomb : HasDerivAt binomEntropy
      (((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) -
        (1 * Real.log t + t * t⁻¹) -
        ((-2) * Real.log (1 - 2 * t) + (1 - 2 * t) * ((-2) / (1 - 2 * t)))) t :=
    (hd1.sub hd2).sub hd3
  have heq :
      (((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) -
        (1 * Real.log t + t * t⁻¹) -
        ((-2) * Real.log (1 - 2 * t) + (1 - 2 * t) * ((-2) / (1 - 2 * t)))) =
      binomEntropyDeriv t := by
    unfold binomEntropyDeriv
    rw [Real.log_div (pow_ne_zero 2 h2.ne') (mul_ne_zero ht0.ne' h1.ne'),
      Real.log_pow, Real.log_mul ht0.ne' h1.ne']
    have hc1 : (1 - t) * (-1 / (1 - t)) = -1 := by field_simp [h1.ne']
    have hc2 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
    have hc3 : (1 - 2 * t) * (-2 / (1 - 2 * t)) = -2 := by field_simp [h2.ne']
    rw [hc1, hc2, hc3]
    push_cast
    ring
  rwa [heq] at hcomb

/-- `binomEntropyDeriv` has derivative `-1 / (t * (1 - t) * (1 - 2 * t))` on `(0, 1 / 2)`. -/
private theorem hasDerivAt_binomEntropyDeriv {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    HasDerivAt binomEntropyDeriv (-1 / (t * (1 - t) * (1 - 2 * t))) t := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 - 2 * t := by linarith
  have hsub2 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) t := by
    have hmul : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    simpa using hmul.const_sub (1 : ℝ)
  have hd_num : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x) ^ 2) (-4 * (1 - 2 * t)) t := by
    have hp := hsub2.pow 2
    have hval : (2 : ℕ) * (1 - 2 * t) ^ (2 - 1) * (-2) = -4 * (1 - 2 * t) := by
      norm_num; ring
    rwa [hval] at hp
  have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hd_den : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * t) t := by
    have hm := (hasDerivAt_id t).mul hsub1
    dsimp only [id] at hm
    have hval : (1 : ℝ) * (1 - t) + t * (-1) = 1 - 2 * t := by ring
    rwa [hval] at hm
  have hden_ne : t * (1 - t) ≠ 0 := mul_ne_zero ht0.ne' h1.ne'
  have hnum_ne : (1 - 2 * t) ^ 2 ≠ 0 := pow_ne_zero 2 h2.ne'
  have hq := (hd_num.div hd_den hden_ne).log (div_ne_zero hnum_ne hden_ne)
  dsimp only [Pi.div_apply] at hq
  have hval : ((-4 * (1 - 2 * t) * (t * (1 - t)) - (1 - 2 * t) ^ 2 * (1 - 2 * t)) /
      (t * (1 - t)) ^ 2) / ((1 - 2 * t) ^ 2 / (t * (1 - t))) =
      -1 / (t * (1 - t) * (1 - 2 * t)) := by
    field_simp [ht0.ne', h1.ne', h2.ne']
    ring
  rwa [hval] at hq

/-- `binomEntropyDeriv` vanishes at `goldenBeta`. -/
private theorem binomEntropyDeriv_goldenBeta : binomEntropyDeriv goldenBeta = 0 := by
  have hgb_pos : 0 < goldenBeta := by linarith [goldenBeta_bounds.1]
  have h1_pos : 0 < 1 - goldenBeta := by linarith [goldenBeta_bounds.2]
  unfold binomEntropyDeriv
  rw [goldenBeta_stationarity, div_self (mul_ne_zero hgb_pos.ne' h1_pos.ne'), Real.log_one]

/-- Strict quadratic upper bound `g(t) ≤ log φ - 2 (t - β)^2` for all `t ∈ (0, 1 / 2)`. -/
private theorem binomEntropy_le_sub_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    binomEntropy t ≤ Real.log Real.goldenRatio - 2 * (t - goldenBeta) ^ 2 := by
  let h : ℝ → ℝ := fun x ↦ binomEntropy x + 2 * (x - goldenBeta) ^ 2
  let h' : ℝ → ℝ := fun x ↦ binomEntropyDeriv x + 4 * (x - goldenBeta)
  have hh_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt h (h' x) x := by
    intro x hx
    have hsq : HasDerivAt (fun y : ℝ ↦ 2 * (y - goldenBeta) ^ 2) (4 * (x - goldenBeta)) x := by
      have hd := (((hasDerivAt_id x).sub_const goldenBeta).pow 2).const_mul 2
      dsimp only [id] at hd
      have hval : 2 * ((2 : ℕ) * (x - goldenBeta) ^ (2 - 1) * 1) = 4 * (x - goldenBeta) := by
        norm_num; ring
      rwa [hval] at hd
    exact (hasDerivAt_binomEntropy hx.1 hx.2).add hsq
  have hh'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt h' (-1 / (x * (1 - x) * (1 - 2 * x)) + 4) x := by
    intro x hx
    have hlin : HasDerivAt (fun y : ℝ ↦ 4 * (y - goldenBeta)) 4 x := by
      have hd := ((hasDerivAt_id x).sub_const goldenBeta).const_mul 4
      have hval : (4 : ℝ) * 1 = 4 := mul_one 4
      rwa [hval] at hd
    exact (hasDerivAt_binomEntropyDeriv hx.1 hx.2).add hlin
  have hh'_anti : AntitoneOn h' (Set.Ioo 0 (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (1 / 2)) ?_ ?_ ?_
    · exact fun x hx ↦ (hh'_deriv x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun x hx ↦ (hh'_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hh'_deriv x hx).deriv]
      have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
      have hprod_pos : 0 < x * (1 - x) * (1 - 2 * x) := by positivity
      have hprod_le : x * (1 - x) * (1 - 2 * x) ≤ 1 / 4 := by
        have h1 : x * (1 - x) ≤ 1 / 4 := by nlinarith
        have h2 : 1 - 2 * x ≤ 1 := by linarith
        nlinarith
      have hinv : 4 ≤ 1 / (x * (1 - x) * (1 - 2 * x)) := by
        rw [le_div_iff₀ hprod_pos]
        linarith
      rw [neg_div]
      linarith
  have hβ_mem : goldenBeta ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [goldenBeta_bounds.1], by linarith [goldenBeta_bounds.2]⟩
  have hh'_β : h' goldenBeta = 0 := by simp [h', binomEntropyDeriv_goldenBeta]
  have hle : h t ≤ h goldenBeta := by
    rcases le_total t goldenBeta with htβ | hβt
    · have hmono : MonotoneOn h (Set.Ioc 0 goldenBeta) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 goldenBeta) ?_ ?_ ?_
        · intro x hx
          exact (hh_deriv x ⟨hx.1, lt_of_le_of_lt hx.2 hβ_mem.2⟩).continuousAt.continuousWithinAt
        · rw [interior_Ioc]
          intro x hx
          exact (hh_deriv x ⟨hx.1, lt_trans hx.2 hβ_mem.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Ioc]
          intro x hx
          rw [(hh_deriv x ⟨hx.1, lt_trans hx.2 hβ_mem.2⟩).deriv]
          have := hh'_anti ⟨hx.1, lt_trans hx.2 hβ_mem.2⟩ hβ_mem hx.2.le
          linarith
      exact hmono ⟨ht0, htβ⟩ ⟨hβ_mem.1, le_rfl⟩ htβ
    · have hanti : AntitoneOn h (Set.Ico goldenBeta (1 / 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ico goldenBeta (1 / 2)) ?_ ?_ ?_
        · intro x hx
          exact (hh_deriv x ⟨lt_of_lt_of_le hβ_mem.1 hx.1, hx.2⟩).continuousAt.continuousWithinAt
        · rw [interior_Ico]
          intro x hx
          exact (hh_deriv x ⟨lt_trans hβ_mem.1 hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Ico]
          intro x hx
          rw [(hh_deriv x ⟨lt_trans hβ_mem.1 hx.1, hx.2⟩).deriv]
          have := hh'_anti hβ_mem ⟨lt_trans hβ_mem.1 hx.1, hx.2⟩ hx.1.le
          linarith
      exact hanti ⟨le_rfl, hβ_mem.2⟩ ⟨hβt, ht1⟩ hβt
  have hh_β : h goldenBeta = Real.log Real.goldenRatio := by
    simp [h, binomEntropy_goldenBeta]
  linarith

/-- Quadratic lower bound `log φ - 15 (t - β)^2 ≤ g(t)` on `[1 / 5, 1 / 3]`. -/
private theorem binomEntropy_ge_sub_sq {t : ℝ} (ht0 : 1 / 5 ≤ t) (ht1 : t ≤ 1 / 3) :
    Real.log Real.goldenRatio - 15 * (t - goldenBeta) ^ 2 ≤ binomEntropy t := by
  let k : ℝ → ℝ := fun x ↦ binomEntropy x + 15 * (x - goldenBeta) ^ 2
  let k' : ℝ → ℝ := fun x ↦ binomEntropyDeriv x + 30 * (x - goldenBeta)
  have hk_deriv : ∀ x ∈ Set.Icc (1 / 5 : ℝ) (1 / 3), HasDerivAt k (k' x) x := by
    intro x hx
    have hsq : HasDerivAt (fun y : ℝ ↦ 15 * (y - goldenBeta) ^ 2) (30 * (x - goldenBeta)) x := by
      have hd := (((hasDerivAt_id x).sub_const goldenBeta).pow 2).const_mul 15
      dsimp only [id] at hd
      have hval : 15 * ((2 : ℕ) * (x - goldenBeta) ^ (2 - 1) * 1) = 30 * (x - goldenBeta) := by
        norm_num; ring
      rwa [hval] at hd
    exact (hasDerivAt_binomEntropy (by linarith [hx.1]) (by linarith [hx.2])).add hsq
  have hk'_deriv : ∀ x ∈ Set.Icc (1 / 5 : ℝ) (1 / 3),
      HasDerivAt k' (-1 / (x * (1 - x) * (1 - 2 * x)) + 30) x := by
    intro x hx
    have hlin : HasDerivAt (fun y : ℝ ↦ 30 * (y - goldenBeta)) 30 x := by
      have hd := ((hasDerivAt_id x).sub_const goldenBeta).const_mul 30
      have hval : (30 : ℝ) * 1 = 30 := mul_one 30
      rwa [hval] at hd
    exact (hasDerivAt_binomEntropyDeriv (by linarith [hx.1]) (by linarith [hx.2])).add hlin
  have hk'_mono : MonotoneOn k' (Set.Icc (1 / 5) (1 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 5) (1 / 3)) ?_ ?_ ?_
    · exact fun x hx ↦ (hk'_deriv x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx ↦ (hk'_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hk'_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hx1 : (1 / 5 : ℝ) ≤ x := hx.1.le
      have hx2 : (2 / 3 : ℝ) ≤ 1 - x := by linarith [hx.2]
      have hx3 : (1 / 3 : ℝ) ≤ 1 - 2 * x := by linarith [hx.2]
      have hprod_ge : (2 / 45 : ℝ) ≤ x * (1 - x) * (1 - 2 * x) := by
        have h12 : (2 / 15 : ℝ) ≤ x * (1 - x) := by nlinarith
        nlinarith
      have hprod_pos : 0 < x * (1 - x) * (1 - 2 * x) := by linarith
      have hinv : 1 / (x * (1 - x) * (1 - 2 * x)) ≤ 30 := by
        rw [div_le_iff₀ hprod_pos]
        linarith
      rw [neg_div]
      linarith
  have hβ_mem : goldenBeta ∈ Set.Icc (1 / 5 : ℝ) (1 / 3) :=
    ⟨by linarith [goldenBeta_bounds.1], by linarith [goldenBeta_bounds.2]⟩
  have hk'_β : k' goldenBeta = 0 := by simp [k', binomEntropyDeriv_goldenBeta]
  have hge : k goldenBeta ≤ k t := by
    rcases le_total t goldenBeta with htβ | hβt
    · have hanti : AntitoneOn k (Set.Icc (1 / 5) goldenBeta) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 5) goldenBeta) ?_ ?_ ?_
        · intro x hx
          exact (hk_deriv x ⟨hx.1, hx.2.trans hβ_mem.2⟩).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          intro x hx
          exact (hk_deriv x
            ⟨hx.1.le, hx.2.le.trans hβ_mem.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro x hx
          rw [(hk_deriv x ⟨hx.1.le, hx.2.le.trans hβ_mem.2⟩).deriv]
          have := hk'_mono ⟨hx.1.le, hx.2.le.trans hβ_mem.2⟩ hβ_mem hx.2.le
          linarith
      exact hanti ⟨ht0, htβ⟩ ⟨hβ_mem.1, le_rfl⟩ htβ
    · have hmono : MonotoneOn k (Set.Icc goldenBeta (1 / 3)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc goldenBeta (1 / 3)) ?_ ?_ ?_
        · intro x hx
          exact (hk_deriv x ⟨hβ_mem.1.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          intro x hx
          exact (hk_deriv x
            ⟨hβ_mem.1.trans hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro x hx
          rw [(hk_deriv x ⟨hβ_mem.1.trans hx.1.le, hx.2.le⟩).deriv]
          have := hk'_mono hβ_mem ⟨hβ_mem.1.trans hx.1.le, hx.2.le⟩ hx.1.le
          linarith
      exact hmono ⟨le_rfl, hβ_mem.2⟩ ⟨hβt, ht1⟩ hβt
  have hk_β : k goldenBeta = Real.log Real.goldenRatio := by
    simp [k, binomEntropy_goldenBeta]
  linarith

/-! ### Stirling Bounds for `C(s - m, m)` and Geometric Tail Sum -/

/-- Exact exponential identity relating the Stirling power ratio to `binomEntropy (m / s)`. -/
private theorem pow_div_eq_exp_binomEntropy {s m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m < s) :
    (((s - m : ℕ) : ℝ) / Real.exp 1) ^ (s - m) /
      ((((m : ℝ) / Real.exp 1) ^ m) * (((s - 2 * m : ℕ) : ℝ) / Real.exp 1) ^ (s - 2 * m)) =
      Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsm_pos : (0 : ℝ) < (s - m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hs2m_pos : (0 : ℝ) < (s - 2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsm_eq : ((s - m : ℕ) : ℝ) = (s : ℝ) - m := by
    rw [Nat.cast_sub (by omega)]
  have hs2m_eq : ((s - 2 * m : ℕ) : ℝ) = (s : ℝ) - 2 * m := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have h1 : (1 : ℝ) - (m : ℝ) / s = ((s - m : ℕ) : ℝ) / s := by
    rw [hsm_eq]; field_simp [hs_pos.ne']
  have h2 : (1 : ℝ) - 2 * ((m : ℝ) / s) = ((s - 2 * m : ℕ) : ℝ) / s := by
    rw [hs2m_eq]; field_simp [hs_pos.ne']
  have hlhs_pos : 0 < (((s - m : ℕ) : ℝ) / Real.exp 1) ^ (s - m) /
      ((((m : ℝ) / Real.exp 1) ^ m) * (((s - 2 * m : ℕ) : ℝ) / Real.exp 1) ^ (s - 2 * m)) := by
    positivity
  rw [← Real.exp_log hlhs_pos]
  congr 1
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_div hsm_pos.ne' (Real.exp_pos 1).ne',
    Real.log_div hm_pos.ne' (Real.exp_pos 1).ne',
    Real.log_div hs2m_pos.ne' (Real.exp_pos 1).ne',
    Real.log_exp]
  unfold binomEntropy
  rw [h1, h2,
    Real.log_div hsm_pos.ne' hs_pos.ne',
    Real.log_div hm_pos.ne' hs_pos.ne',
    Real.log_div hs2m_pos.ne' hs_pos.ne']
  rw [hsm_eq, hs2m_eq]
  field_simp [hs_pos.ne']
  ring

/-- Two-sided Stirling bounds on `C(s - m, m)` in terms of `binomEntropy (m / s)`. -/
private theorem choose_sub_stirling_bounds {s m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m < s) :
    (Real.sqrt (2 * Real.pi) / Real.exp 2) *
        Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) *
        Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s)) ≤ ((s - m).choose m : ℝ) ∧
    ((s - m).choose m : ℝ) ≤
      (Real.exp 1 / (2 * Real.pi)) *
        Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) *
        Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s)) := by
  have hm_le : m ≤ s - m := by omega
  have hsub : s - m - m = s - 2 * m := by omega
  have hchoose_eq : ((s - m).choose m : ℝ) =
      (Nat.factorial (s - m) : ℝ) /
        ((Nat.factorial m : ℝ) * (Nat.factorial (s - 2 * m) : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hm_le
    rw [hsub] at hnat
    have hcast : ((s - m).choose m : ℝ) * (Nat.factorial m : ℝ) *
        (Nat.factorial (s - 2 * m) : ℝ) = (Nat.factorial (s - m) : ℝ) := by
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < (Nat.factorial m : ℝ) * (Nat.factorial (s - 2 * m) : ℝ) := by
      positivity
    rw [eq_div_iff hden_pos.ne']
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsm_pos : (0 : ℝ) < (s - m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hs2m_pos : (0 : ℝ) < (s - 2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hpow := pow_div_eq_exp_binomEntropy hm h2m
  have hsq_div : Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) =
      Real.sqrt ((s - m : ℕ) : ℝ) / (Real.sqrt m * Real.sqrt ((s - 2 * m : ℕ) : ℝ)) := by
    rw [Real.sqrt_div hsm_pos.le, Real.sqrt_mul hm_pos.le]
  constructor
  · have hnum : Real.sqrt (2 * Real.pi * ((s - m : ℕ) : ℝ)) *
        (((s - m : ℕ) : ℝ) / Real.exp 1) ^ (s - m) ≤ (Nat.factorial (s - m) : ℝ) :=
      Stirling.le_factorial_stirling (s - m)
    have hden1 := factorial_le_stirling_upper hm
    have hden2 := factorial_le_stirling_upper (n := s - 2 * m) (by omega)
    have hden_le : (Nat.factorial m : ℝ) * (Nat.factorial (s - 2 * m) : ℝ) ≤
        (Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m) *
        (Real.exp 1 * Real.sqrt ((s - 2 * m : ℕ) : ℝ) *
          (((s - 2 * m : ℕ) : ℝ) / Real.exp 1) ^ (s - 2 * m)) :=
      mul_le_mul hden1 hden2 (by positivity) (by positivity)
    rw [hchoose_eq]
    calc (Real.sqrt (2 * Real.pi) / Real.exp 2) *
            Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) *
            Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s))
        = (Real.sqrt (2 * Real.pi * ((s - m : ℕ) : ℝ)) *
            (((s - m : ℕ) : ℝ) / Real.exp 1) ^ (s - m)) /
          ((Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m) *
            (Real.exp 1 * Real.sqrt ((s - 2 * m : ℕ) : ℝ) *
              (((s - 2 * m : ℕ) : ℝ) / Real.exp 1) ^ (s - 2 * m))) := by
          rw [← hpow, hsq_div, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
          have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          rw [hexp2]
          field_simp
      _ ≤ (Nat.factorial (s - m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial (s - 2 * m) : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_le
  · have hnum := factorial_le_stirling_upper (n := s - m) (by omega)
    have hden1 : Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m ≤
        (Nat.factorial m : ℝ) := Stirling.le_factorial_stirling m
    have hden2 : Real.sqrt (2 * Real.pi * ((s - 2 * m : ℕ) : ℝ)) *
        (((s - 2 * m : ℕ) : ℝ) / Real.exp 1) ^ (s - 2 * m) ≤
        (Nat.factorial (s - 2 * m) : ℝ) := Stirling.le_factorial_stirling (s - 2 * m)
    have hden_ge : (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
        (Real.sqrt (2 * Real.pi * ((s - 2 * m : ℕ) : ℝ)) *
          (((s - 2 * m : ℕ) : ℝ) / Real.exp 1) ^ (s - 2 * m)) ≤
        (Nat.factorial m : ℝ) * (Nat.factorial (s - 2 * m) : ℝ) :=
      mul_le_mul hden1 hden2 (by positivity) (by positivity)
    rw [hchoose_eq]
    calc (Nat.factorial (s - m) : ℝ) /
          ((Nat.factorial m : ℝ) * (Nat.factorial (s - 2 * m) : ℝ))
        ≤ (Real.exp 1 * Real.sqrt ((s - m : ℕ) : ℝ) *
            (((s - m : ℕ) : ℝ) / Real.exp 1) ^ (s - m)) /
          ((Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
            (Real.sqrt (2 * Real.pi * ((s - 2 * m : ℕ) : ℝ)) *
              (((s - 2 * m : ℕ) : ℝ) / Real.exp 1) ^ (s - 2 * m))) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      _ = (Real.exp 1 / (2 * Real.pi)) *
            Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) *
            Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s)) := by
          rw [← hpow, hsq_div,
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
          have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
            Real.mul_self_sqrt (by positivity)
          have hsq2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
          field_simp [hsq2pi_ne]
          linarith [hsq2pi]

/-- Geometric tail bound: whenever `25 * m ≤ 8 * s`, `f(s, m) ≤ 9 * C(s - m, m)`. -/
private theorem truncBinomCount_le_nine_mul_choose {s m : ℕ} (hm : 25 * m ≤ 8 * s) :
    (truncBinomCount s m : ℝ) ≤ 9 * ((s - m).choose m : ℝ) := by
  have hstep : ∀ j ≤ m,
      ((s - m).choose (m - j) : ℝ) ≤ (8 / 9 : ℝ) ^ j * ((s - m).choose m : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hjm
      have h1 := ih (Nat.le_of_succ_le hjm)
      have hrec := Nat.choose_succ_right_eq (s - m) (m - (j + 1))
      have hsub : m - (j + 1) + 1 = m - j := by omega
      rw [hsub] at hrec
      have hcast : ((s - m).choose (m - j) : ℝ) * ((m - j : ℕ) : ℝ) =
          ((s - m).choose (m - (j + 1)) : ℝ) * ((s - m - (m - (j + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hrec
      have hden_pos : (0 : ℝ) < ((s - m - (m - (j + 1)) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      have hratio : ((m - j : ℕ) : ℝ) ≤ (8 / 9 : ℝ) * ((s - m - (m - (j + 1)) : ℕ) : ℝ) := by
        have hnat : 9 * (m - j) ≤ 8 * (s - m - (m - (j + 1))) := by omega
        have hcast' : (9 : ℝ) * ((m - j : ℕ) : ℝ) ≤
            8 * ((s - m - (m - (j + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : ((s - m).choose (m - (j + 1)) : ℝ) * ((s - m - (m - (j + 1)) : ℕ) : ℝ) ≤
          ((8 / 9 : ℝ) ^ (j + 1) * ((s - m).choose m : ℝ)) *
            ((s - m - (m - (j + 1)) : ℕ) : ℝ) := by
        calc ((s - m).choose (m - (j + 1)) : ℝ) * ((s - m - (m - (j + 1)) : ℕ) : ℝ)
            = ((s - m).choose (m - j) : ℝ) * ((m - j : ℕ) : ℝ) := hcast.symm
          _ ≤ ((8 / 9 : ℝ) ^ j * ((s - m).choose m : ℝ)) *
              ((8 / 9 : ℝ) * ((s - m - (m - (j + 1)) : ℕ) : ℝ)) :=
              mul_le_mul h1 hratio (by positivity) (by positivity)
          _ = ((8 / 9 : ℝ) ^ (j + 1) * ((s - m).choose m : ℝ)) *
              ((s - m - (m - (j + 1)) : ℕ) : ℝ) := by ring
      exact le_of_mul_le_mul_right h2 hden_pos
  have hsum_rev : (truncBinomCount s m : ℝ) =
      ∑ j ∈ Finset.range (m + 1), ((s - m).choose (m - j) : ℝ) := by
    rw [truncBinomCount_eq, Nat.cast_sum]
    exact (Finset.sum_range_reflect (fun i ↦ ((s - m).choose i : ℝ)) (m + 1)).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero])
  rw [hsum_rev]
  calc ∑ j ∈ Finset.range (m + 1), ((s - m).choose (m - j) : ℝ)
      ≤ ∑ j ∈ Finset.range (m + 1), (8 / 9 : ℝ) ^ j * ((s - m).choose m : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ hstep j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (∑ j ∈ Finset.range (m + 1), (8 / 9 : ℝ) ^ j) * ((s - m).choose m : ℝ) := by
        rw [Finset.sum_mul]
    _ ≤ 9 * ((s - m).choose m : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [geom_sum_eq (by norm_num : (8 / 9 : ℝ) ≠ 1)]
        have hpow_nonneg : (0 : ℝ) ≤ (8 / 9 : ℝ) ^ (m + 1) := by positivity
        have hrew : ((8 / 9 : ℝ) ^ (m + 1) - 1) / (8 / 9 - 1) =
            9 * (1 - (8 / 9 : ℝ) ^ (m + 1)) := by ring
        linarith

/-- Elementary decay bound: for `0 < r < 1` and all `s : ℕ`, `r ^ s * √s ≤ 1 / (-log r)`. -/
private theorem pow_mul_sqrt_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (s : ℕ) :
    r ^ s * Real.sqrt s ≤ 1 / (-Real.log r) := by
  have hx : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hsqrt_le : Real.sqrt s ≤ (s : ℝ) := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · have h1 : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
      calc Real.sqrt s ≤ Real.sqrt ((s : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (s : ℝ) := Real.sqrt_sq (by linarith)
  have hrpow : r ^ s = Real.exp (-(s : ℝ) * (-Real.log r)) := by
    conv_lhs => rw [← Real.exp_log hr0]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hexp : 1 + (s : ℝ) * (-Real.log r) ≤ Real.exp ((s : ℝ) * (-Real.log r)) := by
    linarith [Real.add_one_le_exp ((s : ℝ) * (-Real.log r))]
  have hmul : r ^ s * ((s : ℝ) * (-Real.log r)) ≤ 1 := by
    rw [hrpow]
    have hprod : Real.exp (-(s : ℝ) * (-Real.log r)) * Real.exp ((s : ℝ) * (-Real.log r)) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-(s : ℝ) * (-Real.log r)) * ((s : ℝ) * (-Real.log r))
        ≤ Real.exp (-(s : ℝ) * (-Real.log r)) * Real.exp ((s : ℝ) * (-Real.log r)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := hprod
  calc r ^ s * Real.sqrt s
      ≤ r ^ s * (s : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg hr0.le s)
    _ ≤ 1 / (-Real.log r) := by
        rw [le_div_iff₀ hx]
        linarith

/-- Key numerical separation `2 ^ (17 / 25) < φ`. -/
private theorem two_rpow_17_div_25_lt_goldenRatio :
    (2 : ℝ) ^ ((17 : ℝ) / 25) < Real.goldenRatio := by
  have hphi5 : (11 : ℝ) < Real.goldenRatio ^ 5 := by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have h5 : Real.goldenRatio ^ 5 = 5 * Real.goldenRatio + 3 := by
      calc Real.goldenRatio ^ 5
          = (Real.goldenRatio ^ 2) ^ 2 * Real.goldenRatio := by ring
        _ = (Real.goldenRatio + 1) ^ 2 * Real.goldenRatio := by rw [hsq]
        _ = Real.goldenRatio ^ 2 * Real.goldenRatio + 2 * Real.goldenRatio ^ 2 +
            Real.goldenRatio := by ring
        _ = (Real.goldenRatio + 1) * Real.goldenRatio + 2 * (Real.goldenRatio + 1) +
            Real.goldenRatio := by rw [hsq]
        _ = Real.goldenRatio ^ 2 + 4 * Real.goldenRatio + 2 := by ring
        _ = 5 * Real.goldenRatio + 3 := by rw [hsq]; ring
    rw [h5]
    unfold Real.goldenRatio
    linarith [sqrt_five_bounds.1]
  have hpow25 : ((2 : ℝ) ^ ((17 : ℝ) / 25)) ^ (25 : ℕ) < Real.goldenRatio ^ (25 : ℕ) := by
    have hlhs : ((2 : ℝ) ^ ((17 : ℝ) / 25)) ^ (25 : ℕ) = (2 : ℝ) ^ (17 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hlhs]
    have h11 : (11 : ℝ) ^ (5 : ℕ) < (Real.goldenRatio ^ 5) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hphi5 (by norm_num) (by norm_num)
    have hrhs : (Real.goldenRatio ^ 5) ^ (5 : ℕ) = Real.goldenRatio ^ (25 : ℕ) := by ring
    rw [hrhs] at h11
    linarith [show (2 : ℝ) ^ (17 : ℕ) < (11 : ℝ) ^ (5 : ℕ) by norm_num]
  by_contra hge
  push Not at hge
  have hcontra := pow_le_pow_left₀ Real.goldenRatio_pos.le hge 25
  linarith

/-! ### Main Sharp Asymptotic Theorems (`Θ(φ^s / √s)` and `m_s / s → β`) -/

/-- Sharp lower bound: there exists `c₁ > 0` such that `c₁ · φ^s / √s ≤ F(s)` for all `s ≥ 1`. -/
theorem maxTruncBinom_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ s : ℕ, 1 ≤ s →
      c₁ * (Real.goldenRatio ^ s / Real.sqrt s) ≤ (maxTruncBinom s : ℝ) := by
  let c0 : ℝ := Real.sqrt (2 * Real.pi) / Real.exp 2 * Real.exp (-1)
  have hc0_pos : 0 < c0 := by positivity
  let cSmall : ℝ := Real.goldenRatio ^ (20 : ℕ)
  have hcSmall_pos : 0 < cSmall := by positivity
  refine ⟨min c0 (1 / cSmall), lt_min hc0_pos (by positivity), fun s hs ↦ ?_⟩
  by_cases hs20 : s < 20
  · have hF1 : (1 : ℝ) ≤ (maxTruncBinom s : ℝ) := by exact_mod_cast one_le_maxTruncBinom s
    have hphi_le : Real.goldenRatio ^ s ≤ cSmall :=
      pow_le_pow_right₀ Real.one_lt_goldenRatio.le hs20.le
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt s := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hs
    have hdiv_le : Real.goldenRatio ^ s / Real.sqrt s ≤ cSmall := by
      calc Real.goldenRatio ^ s / Real.sqrt s
          ≤ Real.goldenRatio ^ s / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt_ge
        _ = Real.goldenRatio ^ s := div_one _
        _ ≤ cSmall := hphi_le
    calc min c0 (1 / cSmall) * (Real.goldenRatio ^ s / Real.sqrt s)
        ≤ (1 / cSmall) * cSmall :=
          mul_le_mul (min_le_right _ _) hdiv_le (by positivity) (by positivity)
      _ = 1 := one_div_mul_cancel hcSmall_pos.ne'
      _ ≤ (maxTruncBinom s : ℝ) := hF1
  · push Not at hs20
    let m : ℕ := Nat.floor (goldenBeta * s)
    have hgb_lo := goldenBeta_bounds.1
    have hgb_hi := goldenBeta_bounds.2
    have hm_le_real : (m : ℝ) ≤ goldenBeta * s := Nat.floor_le (by positivity)
    have hm_gt_real : goldenBeta * s - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hs_real : (20 : ℝ) ≤ s := by exact_mod_cast hs20
    have hm_ge1 : 1 ≤ m := by
      have : (1 : ℝ) < (m : ℝ) := by nlinarith
      exact_mod_cast this.le
    have h2m_lt : 2 * m < s := by
      have : (2 * m : ℝ) < (s : ℝ) := by nlinarith
      exact_mod_cast this
    have hm_le_s : m ≤ s := by omega
    have ht_lo : (1 / 5 : ℝ) ≤ (m : ℝ) / s := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have ht_hi : (m : ℝ) / s ≤ 1 / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hdiff_le : |(m : ℝ) / s - goldenBeta| ≤ 1 / (s : ℝ) := by
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, ← sub_eq_neg_add, le_div_iff₀ (by linarith)]
        have : (goldenBeta - 1 / (s : ℝ)) * s = goldenBeta * s - 1 := by
          field_simp [show (s : ℝ) ≠ 0 by linarith]
        linarith
      · have : (m : ℝ) / s ≤ goldenBeta := (div_le_iff₀ (by linarith)).mpr hm_le_real
        linarith [show (0 : ℝ) ≤ 1 / (s : ℝ) by positivity]
    have hsq_le : ((m : ℝ) / s - goldenBeta) ^ 2 ≤ (1 / (s : ℝ)) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))]
      exact hdiff_le
    have hent := binomEntropy_ge_sub_sq ht_lo ht_hi
    have hs_ent : (s : ℝ) * Real.log Real.goldenRatio - 1 ≤
        (s : ℝ) * binomEntropy ((m : ℝ) / s) := by
      have h15 : (s : ℝ) * (15 * ((m : ℝ) / s - goldenBeta) ^ 2) ≤ 1 := by
        calc (s : ℝ) * (15 * ((m : ℝ) / s - goldenBeta) ^ 2)
            ≤ (s : ℝ) * (15 * (1 / (s : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) (by linarith)
          _ = 15 / (s : ℝ) := by field_simp [show (s : ℝ) ≠ 0 by linarith]
          _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    have hexp_ge : Real.exp (-1) * Real.goldenRatio ^ s ≤
        Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s)) := by
      have hphi_pow : Real.exp ((s : ℝ) * Real.log Real.goldenRatio) = Real.goldenRatio ^ s := by
        rw [mul_comm, ← Real.rpow_def_of_pos Real.goldenRatio_pos, Real.rpow_natCast]
      calc Real.exp (-1) * Real.goldenRatio ^ s
          = Real.exp ((s : ℝ) * Real.log Real.goldenRatio - 1) := by
            rw [sub_eq_add_neg, Real.exp_add, hphi_pow, mul_comm]
        _ ≤ Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s)) := Real.exp_le_exp.mpr hs_ent
    have hsqrt_ge : 1 / Real.sqrt s ≤
        Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) := by
      have hsm_eq : ((s - m : ℕ) : ℝ) = (s : ℝ) - m := by rw [Nat.cast_sub hm_le_s]
      have hs2m_eq : ((s - 2 * m : ℕ) : ℝ) = (s : ℝ) - 2 * m := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      refine Real.sqrt_le_sqrt ?_
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hs2m_pos : (0 : ℝ) < (s - 2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      rw [hsm_eq, hs2m_eq]
      have hm_le_s3 : (m : ℝ) ≤ (s : ℝ) / 3 := by
        have h := (div_le_iff₀ (by linarith : (0 : ℝ) < s)).mp ht_hi
        linarith
      have hprod : (m : ℝ) * ((s : ℝ) - 2 * m) ≤ (s : ℝ) * ((s : ℝ) - m) := by nlinarith
      linarith
    have hchoose_ge := (choose_sub_stirling_bounds hm_ge1 h2m_lt).1
    have hchoose_le_F : ((s - m).choose m : ℝ) ≤ (maxTruncBinom s : ℝ) := by
      have h1 : (s - m).choose m ≤ truncBinomCount s m := by
        rw [truncBinomCount_eq]
        exact Finset.single_le_sum (f := fun i ↦ (s - m).choose i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact_mod_cast h1.trans (truncBinomCount_le_maxTruncBinom hm_le_s)
    calc min c0 (1 / cSmall) * (Real.goldenRatio ^ s / Real.sqrt s)
        ≤ c0 * (Real.goldenRatio ^ s / Real.sqrt s) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (Real.sqrt (2 * Real.pi) / Real.exp 2) * (1 / Real.sqrt s) *
          (Real.exp (-1) * Real.goldenRatio ^ s) := by simp only [c0]; ring
      _ ≤ (Real.sqrt (2 * Real.pi) / Real.exp 2) *
          Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) *
          Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)) hexp_ge
            (by positivity) (by positivity)
      _ ≤ ((s - m).choose m : ℝ) := hchoose_ge
      _ ≤ (maxTruncBinom s : ℝ) := hchoose_le_F

/-- Sharp upper bound: there exists `c₂ > 0` such that `F(s) ≤ c₂ · φ^s / √s` for all `s ≥ 1`. -/
theorem maxTruncBinom_upper_bound :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ s : ℕ, 1 ≤ s →
      (maxTruncBinom s : ℝ) ≤ c₂ * (Real.goldenRatio ^ s / Real.sqrt s) := by
  let r1 : ℝ := (2 : ℝ) ^ ((17 : ℝ) / 25) / Real.goldenRatio
  have hr1_pos : 0 < r1 := by positivity
  have hr1_lt : r1 < 1 := (div_lt_one Real.goldenRatio_pos).mpr two_rpow_17_div_25_lt_goldenRatio
  let r2 : ℝ := Real.exp (-2 * (1 / 10 : ℝ) ^ 2)
  have hr2_pos : 0 < r2 := Real.exp_pos _
  have hr2_lt : r2 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let cMid : ℝ := 9 * (Real.exp 1 / (2 * Real.pi)) * 6
  let cLow : ℝ := 9 * (Real.exp 1 / (2 * Real.pi)) * 2 * (1 / (-Real.log r2))
  let cHi : ℝ := 1 / (-Real.log r1)
  let cZero : ℝ := 1 / (-Real.log (1 / Real.goldenRatio))
  have hcMid_pos : 0 < cMid := by positivity
  have hlog_r1 : 0 < -Real.log r1 := neg_pos.mpr (Real.log_neg hr1_pos hr1_lt)
  have hlog_r2 : 0 < -Real.log r2 := neg_pos.mpr (Real.log_neg hr2_pos hr2_lt)
  have hinv_phi_lt : 1 / Real.goldenRatio < 1 :=
    (div_lt_one Real.goldenRatio_pos).mpr Real.one_lt_goldenRatio
  have hlog_phi : 0 < -Real.log (1 / Real.goldenRatio) :=
    neg_pos.mpr (Real.log_neg (by positivity) hinv_phi_lt)
  let c₂ : ℝ := max (max cMid cLow) (max cHi cZero)
  refine ⟨c₂, lt_of_lt_of_le hcMid_pos ((le_max_left _ _).trans (le_max_left _ _)), fun s hs ↦ ?_⟩
  obtain ⟨m, hm_le, hmax⟩ := exists_eq_maxTruncBinom s
  rw [← hmax]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  -- Case 1: `m = 0`, so `f(s, 0) = 1`.
  by_cases hm0 : m = 0
  · subst hm0
    have hf0 : (truncBinomCount s 0 : ℝ) = 1 := by simp [truncBinomCount_zero]
    rw [hf0]
    have hdec := pow_mul_sqrt_le (r := 1 / Real.goldenRatio) (by positivity) hinv_phi_lt s
    have hrew : (1 / Real.goldenRatio) ^ s * Real.sqrt s =
        Real.sqrt s / Real.goldenRatio ^ s := by
      rw [one_div_pow, one_div_mul_eq_div]
    rw [hrew, div_le_iff₀ (pow_pos Real.goldenRatio_pos s)] at hdec
    have hcZ : cZero ≤ c₂ := (le_max_right _ _).trans (le_max_right _ _)
    calc (1 : ℝ) ≤ cZero * (Real.goldenRatio ^ s / Real.sqrt s) := by
          rw [mul_div_assoc', le_div_iff₀ hsqrt_pos, one_mul]
          exact hdec
      _ ≤ c₂ * (Real.goldenRatio ^ s / Real.sqrt s) :=
          mul_le_mul_of_nonneg_right hcZ (by positivity)
  -- Case 2: `8 * s < 25 * m`, so `f(s, m) ≤ 2^(s - m) ≤ (2^(17/25))^s`.
  by_cases hbig : 8 * s < 25 * m
  · have hf_le_pow : (truncBinomCount s m : ℝ) ≤ (2 : ℝ) ^ (s - m) := by
      have hnat : truncBinomCount s m ≤ 2 ^ (s - m) := by
        rw [truncBinomCount_eq]
        calc ∑ i ∈ Finset.range (m + 1), (s - m).choose i
            ≤ ∑ i ∈ Finset.range ((s - m) + 1), (s - m).choose i := by
              by_cases hms : m ≤ s - m
              · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hms))
              · have hsplit : Finset.range (m + 1) =
                    Finset.range ((s - m) + 1) ∪
                      (Finset.range (m + 1) \ Finset.range ((s - m) + 1)) :=
                  (Finset.union_sdiff_of_subset
                    (Finset.range_mono (Nat.succ_le_succ (by omega)))).symm
                rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
                have hzero : ∑ i ∈ Finset.range (m + 1) \ Finset.range ((s - m) + 1),
                    (s - m).choose i = 0 := by
                  refine Finset.sum_eq_zero fun i hi ↦ ?_
                  have hnot := (Finset.mem_sdiff.mp hi).2
                  rw [Finset.mem_range] at hnot
                  exact Nat.choose_eq_zero_of_lt (by omega)
                rw [hzero, add_zero]
          _ = 2 ^ (s - m) := Nat.sum_range_choose (s - m)
      exact_mod_cast hnat
    have hsm_le : ((s - m : ℕ) : ℝ) ≤ (17 / 25 : ℝ) * s := by
      have hnat : 25 * (s - m) ≤ 17 * s := by omega
      have hcast : (25 : ℝ) * ((s - m : ℕ) : ℝ) ≤ 17 * s := by exact_mod_cast hnat
      linarith
    have hpow_le : (2 : ℝ) ^ (s - m) ≤ ((2 : ℝ) ^ ((17 : ℝ) / 25)) ^ s := by
      rw [← Real.rpow_natCast (2 : ℝ) (s - m), ← Real.rpow_natCast _ s,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsm_le
    have hdec := pow_mul_sqrt_le hr1_pos hr1_lt s
    have hrew : r1 ^ s * Real.sqrt s =
        (((2 : ℝ) ^ ((17 : ℝ) / 25)) ^ s * Real.sqrt s) / Real.goldenRatio ^ s := by
      simp only [r1, div_pow, div_mul_eq_mul_div]
    rw [hrew, div_le_iff₀ (pow_pos Real.goldenRatio_pos s)] at hdec
    have hcH : cHi ≤ c₂ := (le_max_left _ _).trans (le_max_right _ _)
    calc (truncBinomCount s m : ℝ)
        ≤ ((2 : ℝ) ^ ((17 : ℝ) / 25)) ^ s := hf_le_pow.trans hpow_le
      _ ≤ cHi * (Real.goldenRatio ^ s / Real.sqrt s) := by
          rw [mul_div_assoc', le_div_iff₀ hsqrt_pos]
          exact hdec
      _ ≤ c₂ * (Real.goldenRatio ^ s / Real.sqrt s) :=
          mul_le_mul_of_nonneg_right hcH (by positivity)
  -- Case 3: `1 ≤ m` and `25 * m ≤ 8 * s`.
  · push Not at hbig
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have h2m : 2 * m < s := by omega
    have hgeom := truncBinomCount_le_nine_mul_choose hbig
    have hstir := (choose_sub_stirling_bounds hm1 h2m).2
    have ht0 : 0 < (m : ℝ) / s := by positivity
    have ht1 : (m : ℝ) / s < 1 / 2 := by
      rw [div_lt_iff₀ hs_pos]
      have : (2 * m : ℝ) < s := by exact_mod_cast h2m
      linarith
    have hent := binomEntropy_le_sub_sq ht0 ht1
    have hs2m_ge : (36 / 100 : ℝ) * s ≤ ((s - 2 * m : ℕ) : ℝ) := by
      have hnat : 25 * (s - 2 * m) ≥ 9 * s := by omega
      have hcast : (9 : ℝ) * s ≤ 25 * ((s - 2 * m : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hsm_le_s : ((s - m : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s m
    have hphi_pow : Real.exp ((s : ℝ) * Real.log Real.goldenRatio) = Real.goldenRatio ^ s := by
      rw [mul_comm, ← Real.rpow_def_of_pos Real.goldenRatio_pos, Real.rpow_natCast]
    by_cases hmid : s ≤ 10 * m
    · -- Subcase 3a: `s / 10 ≤ m ≤ 0.32 s`, use `g(t) ≤ log φ` and `√((s-m)/(m(s-2m))) ≤ 6 / √s`.
      have hexp_le : Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s)) ≤ Real.goldenRatio ^ s := by
        rw [← hphi_pow]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs_pos.le)
        nlinarith [sq_nonneg ((m : ℝ) / s - goldenBeta)]
      have hsqrt_le :
          Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) ≤ 6 / Real.sqrt s := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6), ← Real.sqrt_div (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hs2m_pos : (0 : ℝ) < (s - 2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
        have hm_ge : (s : ℝ) / 10 ≤ (m : ℝ) := by
          have : (s : ℝ) ≤ 10 * m := by exact_mod_cast hmid
          linarith
        rw [div_le_div_iff₀ (by positivity) hs_pos]
        have hden_ge : (36 / 1000 : ℝ) * (s : ℝ) ^ 2 ≤ (m : ℝ) * ((s - 2 * m : ℕ) : ℝ) := by
          nlinarith
        nlinarith
      have hcM : cMid ≤ c₂ := (le_max_left _ _).trans (le_max_left _ _)
      calc (truncBinomCount s m : ℝ)
          ≤ 9 * ((s - m).choose m : ℝ) := hgeom
        _ ≤ 9 * ((Real.exp 1 / (2 * Real.pi)) *
              Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) *
              Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s))) :=
            mul_le_mul_of_nonneg_left hstir (by norm_num)
        _ ≤ 9 * ((Real.exp 1 / (2 * Real.pi)) * (6 / Real.sqrt s) * Real.goldenRatio ^ s) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hexp_le
              (by positivity) (by positivity)
        _ = cMid * (Real.goldenRatio ^ s / Real.sqrt s) := by simp only [cMid]; ring
        _ ≤ c₂ * (Real.goldenRatio ^ s / Real.sqrt s) :=
            mul_le_mul_of_nonneg_right hcM (by positivity)
    · -- Subcase 3b: `1 ≤ m < s / 10`, exponential decay beats `√s`.
      push Not at hmid
      have ht_lt : (m : ℝ) / s < 1 / 10 := by
        rw [div_lt_iff₀ hs_pos]
        have : (10 * m : ℝ) < s := by exact_mod_cast hmid
        linarith
      have hsq_ge : (1 / 10 : ℝ) ^ 2 ≤ ((m : ℝ) / s - goldenBeta) ^ 2 := by
        have hdiff : (1 / 10 : ℝ) ≤ goldenBeta - (m : ℝ) / s := by linarith [goldenBeta_bounds.1]
        nlinarith
      have hexp_le : Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s)) ≤
          r2 ^ s * Real.goldenRatio ^ s := by
        have hr2_pow : r2 ^ s = Real.exp ((s : ℝ) * (-2 * (1 / 10 : ℝ) ^ 2)) := by
          simp only [r2, ← Real.exp_nat_mul]
        rw [hr2_pow, ← hphi_pow, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hstep : binomEntropy ((m : ℝ) / s) ≤
            Real.log Real.goldenRatio + (-2 * (1 / 10 : ℝ) ^ 2) := by linarith
        nlinarith
      have hsqrt_le :
          Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.sqrt_le_sqrt ?_
        have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        have hs2m_pos : (0 : ℝ) < (s - 2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hdec := pow_mul_sqrt_le hr2_pos hr2_lt s
      have hr2_le : r2 ^ s ≤ (1 / (-Real.log r2)) / Real.sqrt s :=
        (le_div_iff₀ hsqrt_pos).mpr hdec
      have hcL : cLow ≤ c₂ := (le_max_right _ _).trans (le_max_left _ _)
      calc (truncBinomCount s m : ℝ)
          ≤ 9 * ((s - m).choose m : ℝ) := hgeom
        _ ≤ 9 * ((Real.exp 1 / (2 * Real.pi)) *
              Real.sqrt (((s - m : ℕ) : ℝ) / ((m : ℝ) * ((s - 2 * m : ℕ) : ℝ))) *
              Real.exp ((s : ℝ) * binomEntropy ((m : ℝ) / s))) :=
            mul_le_mul_of_nonneg_left hstir (by norm_num)
        _ ≤ 9 * ((Real.exp 1 / (2 * Real.pi)) * 2 * (r2 ^ s * Real.goldenRatio ^ s)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hexp_le
              (by positivity) (by positivity)
        _ ≤ 9 * ((Real.exp 1 / (2 * Real.pi)) * 2 *
              (((1 / (-Real.log r2)) / Real.sqrt s) * Real.goldenRatio ^ s)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hr2_le (by positivity)
        _ = cLow * (Real.goldenRatio ^ s / Real.sqrt s) := by simp only [cLow]; ring
        _ ≤ c₂ * (Real.goldenRatio ^ s / Real.sqrt s) :=
            mul_le_mul_of_nonneg_right hcL (by positivity)

/-- `F(s) / φ^s → 0` as `s → ∞`, strengthening the refutation of Lemma 2.1 (`main.tex:388`). -/
theorem tendsto_maxTruncBinom_div_goldenRatio_pow_zero :
    Tendsto (fun s : ℕ ↦ (maxTruncBinom s : ℝ) / Real.goldenRatio ^ s) atTop (𝓝 0) := by
  obtain ⟨c₂, hc₂_pos, hupper⟩ := maxTruncBinom_upper_bound
  have hsqrt_top : Tendsto (fun s : ℕ ↦ Real.sqrt s) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun s : ℕ ↦ c₂ / Real.sqrt s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  refine squeeze_zero' (Eventually.of_forall fun s ↦ by positivity) ?_ hzero
  refine eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩
  have h1 := hupper s hs
  have hphi_pos : 0 < Real.goldenRatio ^ s := pow_pos Real.goldenRatio_pos s
  rw [div_le_iff₀ hphi_pos]
  calc (maxTruncBinom s : ℝ) ≤ c₂ * (Real.goldenRatio ^ s / Real.sqrt s) := h1
    _ = c₂ / Real.sqrt s * Real.goldenRatio ^ s := by ring

/-- Valid second assertion of **Lemma 2.1** (`lem:technical-asymp-1`, `main.tex:390-394`):
every sequence of maximizers `m s` attaining `f(s, m s) = F(s)` satisfies
`m s / s → β = (√5 - 1) / (2 √5)`. -/
theorem tendsto_maxTruncBinom_argmax (m : ℕ → ℕ)
    (hm_max : ∀ s, truncBinomCount s (m s) = maxTruncBinom s) :
    Tendsto (fun s : ℕ ↦ (m s : ℝ) / (s : ℝ)) atTop (𝓝 goldenBeta) := by
  obtain ⟨c₁, hc₁_pos, hlower⟩ := maxTruncBinom_lower_bound
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let r1 : ℝ := (2 : ℝ) ^ ((17 : ℝ) / 25) / Real.goldenRatio
  have hr1_pos : 0 < r1 := by positivity
  have hr1_lt : r1 < 1 := (div_lt_one Real.goldenRatio_pos).mpr two_rpow_17_div_25_lt_goldenRatio
  let rδ : ℝ := Real.exp (-2 * δ ^ 2)
  have hrδ_pos : 0 < rδ := Real.exp_pos _
  have hrδ_lt : rδ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hδ])
  have hlim1 : Tendsto (fun s : ℕ ↦ r1 ^ s * Real.sqrt s) atTop (𝓝 0) := by
    have hsqrt_le : ∀ s : ℕ,
        r1 ^ s * Real.sqrt s ≤ (Real.sqrt r1) ^ s * (1 / (-Real.log (Real.sqrt r1))) := by
      intro s
      have hsr_pos : 0 < Real.sqrt r1 := Real.sqrt_pos.mpr hr1_pos
      have hsr_lt : Real.sqrt r1 < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; linarith
      have hsplit : r1 ^ s = (Real.sqrt r1) ^ s * (Real.sqrt r1) ^ s := by
        rw [← mul_pow, Real.mul_self_sqrt hr1_pos.le]
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_mul_sqrt_le hsr_pos hsr_lt s) (by positivity)
    have hsr_lt : Real.sqrt r1 < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
    have h0 : Tendsto (fun s : ℕ ↦ (Real.sqrt r1) ^ s * (1 / (-Real.log (Real.sqrt r1))))
        atTop (𝓝 (0 * (1 / (-Real.log (Real.sqrt r1))))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hsr_lt).mul tendsto_const_nhds
    rw [zero_mul] at h0
    exact squeeze_zero (fun s ↦ by positivity) hsqrt_le h0
  have hlimδ : Tendsto (fun s : ℕ ↦ 18 * (Real.exp 1 / (2 * Real.pi)) * (rδ ^ s * Real.sqrt s))
      atTop (𝓝 0) := by
    have hsr_pos : 0 < Real.sqrt rδ := Real.sqrt_pos.mpr hrδ_pos
    have hsr_lt : Real.sqrt rδ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
    have hsub : Tendsto (fun s : ℕ ↦ rδ ^ s * Real.sqrt s) atTop (𝓝 0) := by
      have hle : ∀ s : ℕ, rδ ^ s * Real.sqrt s ≤
          (Real.sqrt rδ) ^ s * (1 / (-Real.log (Real.sqrt rδ))) := by
        intro s
        have hsplit : rδ ^ s = (Real.sqrt rδ) ^ s * (Real.sqrt rδ) ^ s := by
          rw [← mul_pow, Real.mul_self_sqrt hrδ_pos.le]
        rw [hsplit, mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_mul_sqrt_le hsr_pos hsr_lt s) (by positivity)
      have h0 : Tendsto (fun s : ℕ ↦ (Real.sqrt rδ) ^ s * (1 / (-Real.log (Real.sqrt rδ))))
          atTop (𝓝 (0 * (1 / (-Real.log (Real.sqrt rδ))))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hsr_lt).mul tendsto_const_nhds
      rw [zero_mul] at h0
      exact squeeze_zero (fun s ↦ by positivity) hle h0
    simpa only [mul_zero] using hsub.const_mul (18 * (Real.exp 1 / (2 * Real.pi)))
  have hlim0 : Tendsto (fun s : ℕ ↦ Real.sqrt s / Real.goldenRatio ^ s) atTop (𝓝 0) := by
    have hinv_pos : 0 < 1 / Real.goldenRatio := by positivity
    have hinv_lt : 1 / Real.goldenRatio < 1 :=
      (div_lt_one Real.goldenRatio_pos).mpr Real.one_lt_goldenRatio
    have hsr_pos : 0 < Real.sqrt (1 / Real.goldenRatio) := Real.sqrt_pos.mpr hinv_pos
    have hsr_lt : Real.sqrt (1 / Real.goldenRatio) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    have hle : ∀ s : ℕ, Real.sqrt s / Real.goldenRatio ^ s ≤
        (Real.sqrt (1 / Real.goldenRatio)) ^ s *
          (1 / (-Real.log (Real.sqrt (1 / Real.goldenRatio)))) := by
      intro s
      have hrew : Real.sqrt s / Real.goldenRatio ^ s =
          (1 / Real.goldenRatio) ^ s * Real.sqrt s := by
        rw [one_div_pow, one_div_mul_eq_div]
      rw [hrew]
      have hsplit : (1 / Real.goldenRatio) ^ s =
          (Real.sqrt (1 / Real.goldenRatio)) ^ s * (Real.sqrt (1 / Real.goldenRatio)) ^ s := by
        rw [← mul_pow, Real.mul_self_sqrt hinv_pos.le]
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_mul_sqrt_le hsr_pos hsr_lt s) (by positivity)
    have h0 : Tendsto (fun s : ℕ ↦ (Real.sqrt (1 / Real.goldenRatio)) ^ s *
        (1 / (-Real.log (Real.sqrt (1 / Real.goldenRatio))))) atTop
        (𝓝 (0 * (1 / (-Real.log (Real.sqrt (1 / Real.goldenRatio)))))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hsr_lt).mul tendsto_const_nhds
    rw [zero_mul] at h0
    exact squeeze_zero (fun s ↦ by positivity) hle h0
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hlim1) c₁ hc₁_pos
  obtain ⟨Nδ, hNδ⟩ := (Metric.tendsto_atTop.mp hlimδ) c₁ hc₁_pos
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hlim0) c₁ hc₁_pos
  refine ⟨max (max N1 Nδ) (max N0 1), fun s hs ↦ ?_⟩
  have hs1 : 1 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hsN1 : N1 ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hsNδ : Nδ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hsN0 : N0 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hF_lo : c₁ * (Real.goldenRatio ^ s / Real.sqrt s) ≤ (truncBinomCount s (m s) : ℝ) := by
    rw [hm_max s]
    exact hlower s hs1
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hphi_pos : 0 < Real.goldenRatio ^ s := pow_pos Real.goldenRatio_pos s
  rw [Real.dist_eq]
  by_contra hfar
  push Not at hfar
  -- Case 1: `m s = 0`
  by_cases hm0 : m s = 0
  · have hf0 : (truncBinomCount s (m s) : ℝ) = 1 := by simp [hm0, truncBinomCount_zero]
    rw [hf0] at hF_lo
    have h0lt : Real.sqrt s / Real.goldenRatio ^ s < c₁ := by
      have := hN0 s hsN0
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    have : (1 : ℝ) < c₁ * (Real.goldenRatio ^ s / Real.sqrt s) := by
      rw [mul_div_assoc', lt_div_iff₀ hsqrt_pos, one_mul]
      have := (div_lt_iff₀ hphi_pos).mp h0lt
      linarith
    linarith
  -- Case 2: `8 * s < 25 * m s`
  by_cases hbig : 8 * s < 25 * m s
  · have hf_le_pow : (truncBinomCount s (m s) : ℝ) ≤ (2 : ℝ) ^ (s - m s) := by
      have hnat : truncBinomCount s (m s) ≤ 2 ^ (s - m s) := by
        rw [truncBinomCount_eq]
        calc ∑ i ∈ Finset.range (m s + 1), (s - m s).choose i
            ≤ ∑ i ∈ Finset.range ((s - m s) + 1), (s - m s).choose i := by
              by_cases hms : m s ≤ s - m s
              · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hms))
              · have hsplit : Finset.range (m s + 1) =
                    Finset.range ((s - m s) + 1) ∪
                      (Finset.range (m s + 1) \ Finset.range ((s - m s) + 1)) :=
                  (Finset.union_sdiff_of_subset
                    (Finset.range_mono (Nat.succ_le_succ (by omega)))).symm
                rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
                have hzero : ∑ i ∈ Finset.range (m s + 1) \ Finset.range ((s - m s) + 1),
                    (s - m s).choose i = 0 := by
                  refine Finset.sum_eq_zero fun i hi ↦ ?_
                  have hnot := (Finset.mem_sdiff.mp hi).2
                  rw [Finset.mem_range] at hnot
                  exact Nat.choose_eq_zero_of_lt (by omega)
                rw [hzero, add_zero]
          _ = 2 ^ (s - m s) := Nat.sum_range_choose (s - m s)
      exact_mod_cast hnat
    have hsm_le : ((s - m s : ℕ) : ℝ) ≤ (17 / 25 : ℝ) * s := by
      have hnat : 25 * (s - m s) ≤ 17 * s := by omega
      have hcast : (25 : ℝ) * ((s - m s : ℕ) : ℝ) ≤ 17 * s := by exact_mod_cast hnat
      linarith
    have hpow_le : (2 : ℝ) ^ (s - m s) ≤ ((2 : ℝ) ^ ((17 : ℝ) / 25)) ^ s := by
      rw [← Real.rpow_natCast (2 : ℝ) (s - m s), ← Real.rpow_natCast _ s,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsm_le
    have h1lt : r1 ^ s * Real.sqrt s < c₁ := by
      have := hN1 s hsN1
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    have hlt_F : ((2 : ℝ) ^ ((17 : ℝ) / 25)) ^ s < c₁ * (Real.goldenRatio ^ s / Real.sqrt s) := by
      rw [mul_div_assoc', lt_div_iff₀ hsqrt_pos]
      have hrew : r1 ^ s * Real.sqrt s =
          (((2 : ℝ) ^ ((17 : ℝ) / 25)) ^ s * Real.sqrt s) / Real.goldenRatio ^ s := by
        simp only [r1, div_pow, div_mul_eq_mul_div]
      rw [hrew, div_lt_iff₀ hphi_pos] at h1lt
      linarith
    linarith [hf_le_pow.trans hpow_le]
  -- Case 3: `1 ≤ m s` and `25 * m s ≤ 8 * s`
  · push Not at hbig
    have hm1 : 1 ≤ m s := Nat.one_le_iff_ne_zero.mpr hm0
    have h2m : 2 * m s < s := by omega
    have hgeom := truncBinomCount_le_nine_mul_choose hbig
    have hstir := (choose_sub_stirling_bounds hm1 h2m).2
    have ht0 : 0 < (m s : ℝ) / s := by positivity
    have ht1 : (m s : ℝ) / s < 1 / 2 := by
      rw [div_lt_iff₀ hs_pos]
      have : (2 * m s : ℝ) < s := by exact_mod_cast h2m
      linarith
    have hent := binomEntropy_le_sub_sq ht0 ht1
    have hsq_ge : δ ^ 2 ≤ ((m s : ℝ) / s - goldenBeta) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg hδ.le]
      exact hfar
    have hphi_pow : Real.exp ((s : ℝ) * Real.log Real.goldenRatio) = Real.goldenRatio ^ s := by
      rw [mul_comm, ← Real.rpow_def_of_pos Real.goldenRatio_pos, Real.rpow_natCast]
    have hexp_le : Real.exp ((s : ℝ) * binomEntropy ((m s : ℝ) / s)) ≤
        rδ ^ s * Real.goldenRatio ^ s := by
      have hr_pow : rδ ^ s = Real.exp ((s : ℝ) * (-2 * δ ^ 2)) := by
        simp only [rδ, ← Real.exp_nat_mul]
      rw [hr_pow, ← hphi_pow, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hsqrt_le :
        Real.sqrt (((s - m s : ℕ) : ℝ) / ((m s : ℝ) * ((s - 2 * m s : ℕ) : ℝ))) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.sqrt_le_sqrt ?_
      have hm_ge1 : (1 : ℝ) ≤ m s := by exact_mod_cast hm1
      have hs2m_ge : (36 / 100 : ℝ) * s ≤ ((s - 2 * m s : ℕ) : ℝ) := by
        have hnat : 25 * (s - 2 * m s) ≥ 9 * s := by omega
        have hcast : (9 : ℝ) * s ≤ 25 * ((s - 2 * m s : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hsm_le_s : ((s - m s : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s (m s)
      have hs2m_pos : (0 : ℝ) < (s - 2 * m s : ℕ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hf_ub : (truncBinomCount s (m s) : ℝ) ≤
        18 * (Real.exp 1 / (2 * Real.pi)) * (rδ ^ s * Real.goldenRatio ^ s) := by
      calc (truncBinomCount s (m s) : ℝ)
          ≤ 9 * ((s - m s).choose (m s) : ℝ) := hgeom
        _ ≤ 9 * ((Real.exp 1 / (2 * Real.pi)) *
              Real.sqrt (((s - m s : ℕ) : ℝ) / ((m s : ℝ) * ((s - 2 * m s : ℕ) : ℝ))) *
              Real.exp ((s : ℝ) * binomEntropy ((m s : ℝ) / s))) :=
            mul_le_mul_of_nonneg_left hstir (by norm_num)
        _ ≤ 9 * ((Real.exp 1 / (2 * Real.pi)) * 2 * (rδ ^ s * Real.goldenRatio ^ s)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hexp_le
              (by positivity) (by positivity)
        _ = 18 * (Real.exp 1 / (2 * Real.pi)) * (rδ ^ s * Real.goldenRatio ^ s) := by ring
    have hδlt : 18 * (Real.exp 1 / (2 * Real.pi)) * (rδ ^ s * Real.sqrt s) < c₁ := by
      have := hNδ s hsNδ
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    have hlt_F : 18 * (Real.exp 1 / (2 * Real.pi)) * (rδ ^ s * Real.goldenRatio ^ s) <
        c₁ * (Real.goldenRatio ^ s / Real.sqrt s) := by
      have hmul := mul_lt_mul_of_pos_right hδlt hphi_pos
      have hlhs : 18 * (Real.exp 1 / (2 * Real.pi)) * (rδ ^ s * Real.goldenRatio ^ s) *
          Real.sqrt s =
          18 * (Real.exp 1 / (2 * Real.pi)) * (rδ ^ s * Real.sqrt s) * Real.goldenRatio ^ s := by
        ring
      conv_rhs => rw [← mul_div_assoc]
      rw [lt_div_iff₀ hsqrt_pos, hlhs]
      exact hmul
    linarith

end Papers.arxiv_2607_07260
