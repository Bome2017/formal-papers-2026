module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete Renewal Equations, Power Series, and Exponential Convergence

Formalization of Appendix A.1--A.2 (`eq:renewal equation appendix`, radius of convergence lemma,
and `thm:renewal appendix`) of Severin Schraven and Simone Warzel, *"Fractional Quantum Hall
States: Infinite Matrix Product Representation and its Implications"* (`arXiv:2601.12165v1`).

## Formalization Notes

None. For the Appendix A.1 radius lemma (`FQHS_as_MPS_Arxiv.tex`, lines 2059--2064), the formula
`r = min { R_β, min { t ∈ [0, R_α] : α(t) = 1 } }` implicitly requires a non-trivial `β`
sequence (`∃ n ≥ 1, 0 < β_n`) and `1 ≤ α(t)` for some `t < R_α` (or `α(R_α) ≥ 1`); both
branches and boundary witnesses are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_2601_12165

open Filter Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

section RenewalSeries

/-- Discrete renewal recurrence `(2044)`:
`seqC n = ∑ j ∈ Finset.Ico 1 n, alpha j * seqC (n - j) + beta n` for all `n ≥ 1`. -/
def IsDiscreteRenewalSeq (alpha beta seqC : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → seqC n = ∑ j ∈ Finset.Ico 1 n, alpha j * seqC (n - j) + beta n

/-- Canonical solution of the discrete renewal recurrence `(2044)` for `alpha` and `beta`. -/
def renewalSeqOf (alpha beta : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    (∑ j ∈ (Finset.Ico 1 n).attach, alpha j.1 * renewalSeqOf alpha beta (n - j.1)) + beta n
termination_by n
decreasing_by have hj := Finset.mem_Ico.mp j.2; omega

/-- `renewalSeqOf alpha beta` satisfies `IsDiscreteRenewalSeq alpha beta`. -/
theorem isDiscreteRenewalSeq_renewalSeqOf (alpha beta : ℕ → ℝ) :
    IsDiscreteRenewalSeq alpha beta (renewalSeqOf alpha beta) := fun n hn ↦ by
  rw [renewalSeqOf, ite_eq_right (fun h ↦ absurd h (by omega)),
    Finset.sum_attach (Finset.Ico 1 n) fun j ↦ alpha j * renewalSeqOf alpha beta (n - j)]

/-- Complex generating power series `∑_{n=1}^∞ a n * z ^ n`, omitting index `0`. -/
def renewalSum (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else (a n : ℂ) * z ^ n

/-- Real generating power series `∑_{n=1}^∞ a n * t ^ n`, omitting index `0`. -/
def renewalSumReal (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else a n * t ^ n

/-- Definitional unfolding of `renewalSumReal`. -/
theorem renewalSumReal_def (a : ℕ → ℝ) (t : ℝ) :
    renewalSumReal a t = ∑' n : ℕ, if n = 0 then 0 else a n * t ^ n := rfl

/-- Radius of convergence of the generating power series `∑_{n=1}^∞ a n * z ^ n` in `ℝ≥0∞`. -/
def seriesRadius (a : ℕ → ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ t : ℝ≥0, r ≤ (t : ℝ≥0∞) ∧
    Summable fun n : ℕ ↦ if n = 0 then 0 else |a n| * (t : ℝ) ^ n}

/-- At `n = 1`, a discrete renewal sequence satisfies `seqC 1 = beta 1`. -/
theorem IsDiscreteRenewalSeq.one {alpha beta seqC : ℕ → ℝ}
    (hC : IsDiscreteRenewalSeq alpha beta seqC) : seqC 1 = beta 1 := by simpa using hC 1 le_rfl

/-- Nonnegativity of `alpha` and `beta` on `n ≥ 1` implies nonnegativity of `seqC` on `n ≥ 1`. -/
theorem IsDiscreteRenewalSeq.nonneg {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) : ∀ n, 1 ≤ n → 0 ≤ seqC n := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; rw [hC n hn]
    refine add_nonneg (Finset.sum_nonneg fun j hj ↦ ?_) (hβ n hn)
    rw [Finset.mem_Ico] at hj
    exact mul_nonneg (hα j hj.1) (ih (n - j) (Nat.sub_lt hn hj.1) (by omega))

/-- For nonnegative `alpha` and `beta`, every `n ≥ 1` satisfies `beta n ≤ seqC n`. -/
theorem IsDiscreteRenewalSeq.ge_beta {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) {n : ℕ} (hn : 1 ≤ n) : beta n ≤ seqC n := by
  have hnn := hC.nonneg hα hβ; rw [hC n hn]
  refine le_add_of_nonneg_left (Finset.sum_nonneg fun j hj ↦ ?_)
  rw [Finset.mem_Ico] at hj; exact mul_nonneg (hα j hj.1) (hnn (n - j) (by omega))

/-- For nonnegative `alpha` and `beta`, `alpha k * seqC m ≤ seqC (k + m)` for `k, m ≥ 1`. -/
theorem IsDiscreteRenewalSeq.mul_le_add {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    alpha k * seqC m ≤ seqC (k + m) := by
  have hnn := hC.nonneg hα hβ; rw [hC (k + m) (by omega)]
  have h1 : alpha k * seqC m ≤ ∑ j ∈ Finset.Ico 1 (k + m), alpha j * seqC (k + m - j) := by
    have hs := Finset.single_le_sum (f := fun j ↦ alpha j * seqC (k + m - j))
      (s := Finset.Ico 1 (k + m))
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact mul_nonneg (hα j hj.1) (hnn (k + m - j) (by omega)))
      (Finset.mem_Ico.mpr ⟨hk, by omega⟩)
    simpa [Nat.add_sub_cancel_left] using hs
  exact h1.trans (le_add_of_nonneg_right (hβ (k + m) (by omega)))

/-- If `beta n = 0` for all `n ≥ 1`, then `seqC n = 0` for all `n ≥ 1`. -/
theorem IsDiscreteRenewalSeq.eq_zero_of_beta_zero {alpha beta seqC : ℕ → ℝ}
    (hβ : ∀ n, 1 ≤ n → beta n = 0) (hC : IsDiscreteRenewalSeq alpha beta seqC) :
    ∀ n, 1 ≤ n → seqC n = 0 := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; rw [hC n hn, hβ n hn, add_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj; rw [ih (n - j) (Nat.sub_lt hn hj.1) (by omega), mul_zero]

/-- Evaluating the complex generating series at `z = 0` yields `0`. -/
@[simp] theorem renewalSum_zero (a : ℕ → ℝ) : renewalSum a 0 = 0 :=
  (tsum_congr fun n ↦ by split_ifs with hn <;> simp [hn]).trans tsum_zero

/-- Evaluating the real generating series at `t = 0` yields `0`. -/
@[simp] theorem renewalSumReal_zero (a : ℕ → ℝ) : renewalSumReal a 0 = 0 :=
  (tsum_congr fun n ↦ by split_ifs with hn <;> simp [hn]).trans tsum_zero

/-- Real and complex evaluation of `renewalSum` agree on real arguments. -/
theorem renewalSum_ofReal (a : ℕ → ℝ) (t : ℝ) :
    renewalSum a (t : ℂ) = (renewalSumReal a t : ℂ) := by
  rw [renewalSumReal, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by split_ifs <;> simp

/-- A real generating series with nonnegative terms is nonnegative on `[0, ∞)`. -/
theorem renewalSumReal_nonneg {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ renewalSumReal a t :=
  tsum_nonneg fun n ↦ by
    split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (ha n (Nat.pos_of_ne_zero h)) (pow_nonneg ht n)

private lemma enorm_lt_ofReal {z : ℂ} {a : ℝ} (h : ‖z‖ < a) : ‖z‖ₑ < ENNReal.ofReal a := by
  have ha := (norm_nonneg z).trans_lt h
  rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal ha.le, ENNReal.coe_lt_coe]; exact h

private lemma sum_range_ite_zero {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ n ∈ Finset.range N, (if n = 0 then 0 else f n) = ∑ n ∈ Finset.Ico 1 N, f n := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  rw [show Finset.range N = insert 0 (Finset.Ico 1 N) by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [Finset.mem_Ico] at hn; exact ite_eq_right fun h ↦ absurd h (by omega)

private def renewalFMS (a : ℕ → ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n ↦ if n = 0 then (0 : ℂ) else (a n : ℂ)

private lemma renewalFMS_apply (a : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    renewalFMS a n (fun _ ↦ z) = if n = 0 then (0 : ℂ) else (a n : ℂ) * z ^ n := by
  rw [renewalFMS, FormalMultilinearSeries.ofScalars_apply_eq]
  split_ifs <;> simp [smul_eq_mul, mul_comm]

private lemma renewalFMS_norm (a : ℕ → ℝ) (n : ℕ) :
    ‖renewalFMS a n‖ = if n = 0 then 0 else |a n| := by
  rw [renewalFMS, FormalMultilinearSeries.ofScalars_norm]
  split_ifs <;> simp [Complex.norm_real]

/-- If `∑' n, (if n = 0 then 0 else |a n| * t ^ n)` converges for `t : ℝ≥0`, then
`t ≤ seriesRadius a`. -/
theorem le_seriesRadius_of_summable {a : ℕ → ℝ} {t : ℝ≥0}
    (ht : Summable fun n : ℕ ↦ if n = 0 then 0 else |a n| * (t : ℝ) ^ n) :
    (t : ℝ≥0∞) ≤ seriesRadius a := le_sSup ⟨t, le_rfl, ht⟩

/-- Real-valued version of `le_seriesRadius_of_summable` for `0 ≤ t`. -/
theorem le_seriesRadius_of_summable_real {a : ℕ → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : Summable fun n : ℕ ↦ if n = 0 then 0 else |a n| * t ^ n) :
    ENNReal.ofReal t ≤ seriesRadius a := by
  lift t to ℝ≥0 using ht0; simpa [ENNReal.ofReal_coe_nnreal] using le_seriesRadius_of_summable ht

/-- Absolute convergence holds at every `0 ≤ t` strictly inside `seriesRadius a`. -/
theorem summable_abs_mul_pow_of_lt_seriesRadius {a : ℕ → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ENNReal.ofReal t < seriesRadius a) :
    Summable fun n : ℕ ↦ if n = 0 then 0 else |a n| * t ^ n := by
  obtain ⟨_, ⟨s, hrs, hs⟩, htr⟩ := lt_sSup_iff.mp ht
  have hts : t ≤ (s : ℝ) := by
    have hlt := htr.trans_le hrs; lift t to ℝ≥0 using ht0
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_lt_coe] at hlt; exact hlt.le
  refine hs.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
  split_ifs with h <;> [exact le_rfl; gcongr]

/-- Norm-summability of the complex series terms for `‖z‖ₑ < seriesRadius a`. -/
theorem summable_norm_term_of_lt_seriesRadius {a : ℕ → ℝ} {z : ℂ} (hz : ‖z‖ₑ < seriesRadius a) :
    Summable fun n : ℕ ↦ ‖if n = 0 then (0 : ℂ) else (a n : ℂ) * z ^ n‖ :=
  (summable_abs_mul_pow_of_lt_seriesRadius (norm_nonneg z) (by simpa using hz)).congr fun n ↦ by
    split_ifs <;> simp [Complex.norm_real]

/-- Complex summability of `renewalSum a z` for `‖z‖ₑ < seriesRadius a`. -/
theorem summable_renewalSum_of_lt_seriesRadius {a : ℕ → ℝ} {z : ℂ} (hz : ‖z‖ₑ < seriesRadius a) :
    Summable fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (a n : ℂ) * z ^ n :=
  (summable_norm_term_of_lt_seriesRadius hz).of_norm

/-- Real summability of `renewalSumReal a t` for `ENNReal.ofReal |t| < seriesRadius a`. -/
theorem summable_renewalSumReal_of_lt_seriesRadius {a : ℕ → ℝ} {t : ℝ}
    (ht : ENNReal.ofReal |t| < seriesRadius a) :
    Summable fun n : ℕ ↦ if n = 0 then 0 else a n * t ^ n :=
  (summable_abs_mul_pow_of_lt_seriesRadius (abs_nonneg t) ht).of_norm_bounded fun n ↦ by
    split_ifs <;> simp [Real.norm_eq_abs]

/-- Failure of absolute convergence at `t ≥ 0` bounds `seriesRadius a ≤ ENNReal.ofReal t`. -/
theorem seriesRadius_le_of_not_summable {a : ℕ → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (hnt : ¬ Summable fun n : ℕ ↦ if n = 0 then 0 else |a n| * t ^ n) :
    seriesRadius a ≤ ENNReal.ofReal t := by
  by_contra! hlt; exact hnt (summable_abs_mul_pow_of_lt_seriesRadius ht0 hlt)

/-- Monotonicity of `seriesRadius` under termwise absolute bounds. -/
theorem seriesRadius_le_of_le {a b : ℕ → ℝ} (h : ∀ n, 1 ≤ n → |a n| ≤ |b n|) :
    seriesRadius b ≤ seriesRadius a := by
  refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ le_seriesRadius_of_summable ?_
  refine (summable_abs_mul_pow_of_lt_seriesRadius t.2 (by simpa using ht)).of_nonneg_of_le
    (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
  split_ifs with hn
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right (h n (Nat.pos_of_ne_zero hn)) (pow_nonneg t.2 n)

private lemma seriesRadius_eq_fms_radius (a : ℕ → ℝ) :
    seriesRadius a = (renewalFMS a).radius := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ (renewalFMS a).le_radius_of_summable_norm ?_
    exact (summable_abs_mul_pow_of_lt_seriesRadius t.2 (by simpa using ht)).congr fun n ↦ by
      rw [renewalFMS_norm]; split_ifs <;> simp
  · refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ le_seriesRadius_of_summable ?_
    exact ((renewalFMS a).summable_norm_mul_pow ht).congr fun n ↦ by
      rw [renewalFMS_norm]; split_ifs <;> simp

private lemma analyticOnNhd_renewalSum {a : ℕ → ℝ} (hr : 0 < seriesRadius a) :
    AnalyticOnNhd ℂ (renewalSum a) (Metric.eball 0 (seriesRadius a)) := by
  have hball := (renewalFMS a).hasFPowerSeriesOnBall (seriesRadius_eq_fms_radius a ▸ hr)
  have hsum : (renewalFMS a).sum = renewalSum a := by
    ext z; exact tsum_congr fun n ↦ renewalFMS_apply a n z
  rw [hsum, ← seriesRadius_eq_fms_radius a] at hball; exact hball.analyticOnNhd

/-- Continuity of `renewalSumReal a` on `[0, t]` whenever `ENNReal.ofReal t < seriesRadius a`. -/
theorem continuousOn_renewalSumReal {a : ℕ → ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ENNReal.ofReal t < seriesRadius a) : ContinuousOn (renewalSumReal a) (Set.Icc 0 t) := by
  refine continuousOn_tsum (u := fun n ↦ if n = 0 then 0 else |a n| * t ^ n)
    (fun n ↦ by split_ifs <;> [exact continuousOn_const; fun_prop])
    (summable_abs_mul_pow_of_lt_seriesRadius ht0 ht) fun n x hx ↦ ?_
  split_ifs with hn
  · simp
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) (abs_nonneg _)

/-- Strict monotonicity of `renewalSumReal a` on `[0, seriesRadius a)` when `a ≥ 0` and some
`a m > 0` (`m ≥ 1`). -/
theorem renewalSumReal_strictMono {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hpos : ∃ m, 1 ≤ m ∧ 0 < a m) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂)
    (ht₂ : ENNReal.ofReal t₂ < seriesRadius a) :
    renewalSumReal a t₁ < renewalSumReal a t₂ := by
  obtain ⟨m, hm1, hm⟩ := hpos
  have hs₁ := summable_renewalSumReal_of_lt_seriesRadius <| by
    rw [abs_of_nonneg ht₁]; exact (ENNReal.ofReal_le_ofReal ht₁₂.le).trans_lt ht₂
  have hs₂ := summable_renewalSumReal_of_lt_seriesRadius
    (by rwa [abs_of_nonneg (ht₁.trans ht₁₂.le)])
  refine hs₁.tsum_lt_tsum (i := m) (fun n ↦ ?_) ?_ hs₂
  · split_ifs with hn
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht₁ ht₁₂.le n) (ha n (Nat.pos_of_ne_zero hn))
  · simp only [show m ≠ 0 by omega, ↓reduceIte]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ht₁₂ ht₁ (by omega)) hm

/-- Monotonicity of `renewalSumReal a` on `[0, seriesRadius a)` when `a ≥ 0`. -/
theorem renewalSumReal_mono {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : ENNReal.ofReal t₂ < seriesRadius a) :
    renewalSumReal a t₁ ≤ renewalSumReal a t₂ := by
  have hs₁ := summable_renewalSumReal_of_lt_seriesRadius <| by
    rw [abs_of_nonneg ht₁]; exact (ENNReal.ofReal_le_ofReal ht₁₂).trans_lt ht₂
  have hs₂ := summable_renewalSumReal_of_lt_seriesRadius (by rwa [abs_of_nonneg (ht₁.trans ht₁₂)])
  refine hs₁.tsum_le_tsum (fun n ↦ ?_) hs₂
  split_ifs with hn
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₁ ht₁₂ n) (ha n (Nat.pos_of_ne_zero hn))

private lemma cauchy_term_eq {alpha beta seqC : ℕ → ℝ}
    (hC : IsDiscreteRenewalSeq alpha beta seqC) (z : ℂ) (n : ℕ) :
    let f : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (alpha k : ℂ) * z ^ k
    let g : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (seqC k : ℂ) * z ^ k
    g n - ∑ k ∈ Finset.range (n + 1), f k * g (n - k) =
      if n = 0 then 0 else (beta n : ℂ) * z ^ n := by
  intro f g; rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [f, g]
  have hsum : ∑ k ∈ Finset.range (n + 1), f k * g (n - k) =
      ((∑ j ∈ Finset.Ico 1 n, alpha j * seqC (n - j) : ℝ) : ℂ) * z ^ n := by
    rw [Finset.sum_range_succ, show n - n = 0 by omega]
    simp only [g, ↓reduceIte, mul_zero, add_zero]
    rw [show Finset.range n = insert 0 (Finset.Ico 1 n) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp only [f, ↓reduceIte, zero_mul, zero_add, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    simp only [show j ≠ 0 by omega, show n - j ≠ 0 by omega, ↓reduceIte, Complex.ofReal_mul]
    calc ((alpha j : ℂ) * z ^ j) * ((seqC (n - j) : ℂ) * z ^ (n - j))
        = ((alpha j : ℂ) * (seqC (n - j) : ℂ)) * (z ^ j * z ^ (n - j)) := by ring
      _ = ((alpha j : ℂ) * (seqC (n - j) : ℂ)) * z ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hj.2.le]
  simp only [g, hn.ne', ↓reduceIte, hsum]; rw [hC n hn]; push_cast; ring

/-- Generating power series identity `(2055)`: `C(z) * (1 - α(z)) = β(z)` whenever `α(z)` and
`C(z)` converge absolutely at `z`. -/
theorem renewalSum_mul_one_sub_eq {alpha beta seqC : ℕ → ℝ}
    (hC : IsDiscreteRenewalSeq alpha beta seqC) {z : ℂ}
    (hαs : Summable fun n : ℕ ↦ if n = 0 then 0 else |alpha n| * ‖z‖ ^ n)
    (hCs : Summable fun n : ℕ ↦ if n = 0 then 0 else |seqC n| * ‖z‖ ^ n) :
    renewalSum seqC z * (1 - renewalSum alpha z) = renewalSum beta z := by
  let f : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (alpha k : ℂ) * z ^ k
  let g : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (seqC k : ℂ) * z ^ k
  have hf : Summable fun k ↦ ‖f k‖ :=
    hαs.congr fun k ↦ by dsimp [f]; split_ifs <;> simp [Complex.norm_real]
  have hg : Summable fun k ↦ ‖g k‖ :=
    hCs.congr fun k ↦ by dsimp [g]; split_ifs <;> simp [Complex.norm_real]
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg
  have hconv := (summable_norm_sum_mul_range_of_summable_norm hf hg).of_norm
  have hfg : renewalSum seqC z * (1 - renewalSum alpha z) =
      (∑' n, g n) - (∑' n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) := by
    calc renewalSum seqC z * (1 - renewalSum alpha z)
        = (∑' n, g n) - (∑' n, f n) * (∑' n, g n) := by simp [renewalSum, f, g]; ring
      _ = (∑' n, g n) - (∑' n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) := by rw [hprod]
  rw [hfg, ← hg.of_norm.tsum_sub hconv]; exact tsum_congr (cauchy_term_eq hC z)

/-- Generating power series identity `(2055)` inside the joint radius of convergence. -/
theorem renewalSum_mul_one_sub_eq_of_lt_radius {alpha beta seqC : ℕ → ℝ}
    (hC : IsDiscreteRenewalSeq alpha beta seqC) {z : ℂ}
    (hzα : ‖z‖ₑ < seriesRadius alpha) (hzC : ‖z‖ₑ < seriesRadius seqC) :
    renewalSum seqC z * (1 - renewalSum alpha z) = renewalSum beta z :=
  renewalSum_mul_one_sub_eq hC
    (summable_abs_mul_pow_of_lt_seriesRadius (norm_nonneg z) (by simpa using hzα))
    (summable_abs_mul_pow_of_lt_seriesRadius (norm_nonneg z) (by simpa using hzC))

/-- Real generating power series identity `C(t) * (1 - α(t)) = β(t)`. -/
theorem renewalSumReal_mul_one_sub_eq {alpha beta seqC : ℕ → ℝ}
    (hC : IsDiscreteRenewalSeq alpha beta seqC) {t : ℝ}
    (hαs : Summable fun n : ℕ ↦ if n = 0 then 0 else |alpha n| * |t| ^ n)
    (hCs : Summable fun n : ℕ ↦ if n = 0 then 0 else |seqC n| * |t| ^ n) :
    renewalSumReal seqC t * (1 - renewalSumReal alpha t) = renewalSumReal beta t := by
  have hz := renewalSum_mul_one_sub_eq hC (z := (t : ℂ))
    (by simpa [Complex.norm_real] using hαs) (by simpa [Complex.norm_real] using hCs)
  simp only [renewalSum_ofReal] at hz; exact Complex.ofReal_injective (by simpa using hz)

end RenewalSeries

section RadiusLemma

/-- Under nonnegativity, `seriesRadius seqC ≤ seriesRadius beta`. -/
theorem seriesRadius_le_beta {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) : seriesRadius seqC ≤ seriesRadius beta :=
  seriesRadius_le_of_le fun n hn ↦ by
    rw [abs_of_nonneg (hβ n hn), abs_of_nonneg (hC.nonneg hα hβ n hn)]; exact hC.ge_beta hα hβ hn

/-- Under nonnegativity and `∃ n ≥ 1, 0 < beta n`, `seriesRadius seqC ≤ seriesRadius alpha`. -/
theorem seriesRadius_le_alpha {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) (hβpos : ∃ n, 1 ≤ n ∧ 0 < beta n) :
    seriesRadius seqC ≤ seriesRadius alpha := by
  obtain ⟨m, hm1, hm⟩ := hβpos
  have hCnn := hC.nonneg hα hβ
  refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht0; · exact zero_le
  have htpos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  have hCs : Summable fun n : ℕ ↦ if n = 0 then 0 else seqC n * (t : ℝ) ^ n :=
    (summable_abs_mul_pow_of_lt_seriesRadius t.2 (by simpa using ht)).congr fun n ↦ by
      split_ifs with hn
      · rfl
      · rw [abs_of_nonneg (hCnn n (Nat.pos_of_ne_zero hn))]; rfl
  have hm0 : ∀ k : ℕ, k + m ≠ 0 := fun k ↦ by omega
  have hshift : Summable fun k : ℕ ↦ seqC (k + m) * (t : ℝ) ^ (k + m) :=
    (hCs.comp_injective fun _ _ h ↦ Nat.add_right_cancel h).congr fun k ↦ by
      dsimp; rw [ite_eq_right fun h ↦ absurd h (hm0 k)]
  have hcpos : 0 < seqC m * (t : ℝ) ^ m :=
    mul_pos (lt_of_lt_of_le hm (hC.ge_beta hα hβ hm1)) (pow_pos htpos m)
  refine le_seriesRadius_of_summable ?_
  have hdom : Summable fun k : ℕ ↦
      (seqC m * (t : ℝ) ^ m) * (if k = 0 then 0 else |alpha k| * (t : ℝ) ^ k) := by
    refine hshift.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
    split_ifs with hk
    · subst hk; simp only [mul_zero]
      exact mul_nonneg (hCnn (0 + m) (by omega)) (pow_nonneg t.2 _)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [abs_of_nonneg (hα k hk1), pow_add, mul_comm (seqC m)]
      calc ((t : ℝ) ^ m * seqC m) * (alpha k * (t : ℝ) ^ k)
          = (alpha k * seqC m) * ((t : ℝ) ^ k * (t : ℝ) ^ m) := by ring
        _ ≤ seqC (k + m) * ((t : ℝ) ^ k * (t : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right (hC.mul_le_add hα hβ hk1 hm1) (by positivity)
  simpa using (hdom.mul_left (seqC m * (t : ℝ) ^ m)⁻¹).congr fun k ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]

/-- If `α(t) < 1` and `t < min R_α R_β`, then `∑ seqC n * t ^ n` converges (`Summable`). -/
theorem summable_seqC_of_renewalSumReal_lt_one {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) {t : ℝ} (ht0 : 0 ≤ t)
    (htα : ENNReal.ofReal t < seriesRadius alpha)
    (htβ : ENNReal.ofReal t < seriesRadius beta)
    (hlt1 : renewalSumReal alpha t < 1) :
    Summable fun n : ℕ ↦ if n = 0 then 0 else seqC n * t ^ n := by
  have hCnn := hC.nonneg hα hβ
  have hαs := summable_renewalSumReal_of_lt_seriesRadius (a := alpha) (by rwa [abs_of_nonneg ht0])
  have hβs := summable_renewalSumReal_of_lt_seriesRadius (a := beta) (by rwa [abs_of_nonneg ht0])
  refine summable_of_sum_range_le (c := renewalSumReal beta t / (1 - renewalSumReal alpha t))
    (fun n ↦ by
      split_ifs with hn <;> [exact le_rfl;
        exact mul_nonneg (hCnn n (Nat.pos_of_ne_zero hn)) (pow_nonneg ht0 n)]) fun N ↦ ?_
  rw [sum_range_ite_zero]
  set S : ℝ := ∑ n ∈ Finset.Ico 1 N, seqC n * t ^ n
  have hconv : ∑ n ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Ico 1 n,
      (alpha j * t ^ j) * (seqC (n - j) * t ^ (n - j)) ≤
      (∑ j ∈ Finset.Ico 1 N, alpha j * t ^ j) * S := by
    have hsub : ∀ n ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Ico 1 n,
        (alpha j * t ^ j) * (seqC (n - j) * t ^ (n - j)) =
        ∑ j ∈ Finset.Ico 1 N,
          if j < n then (alpha j * t ^ j) * (seqC (n - j) * t ^ (n - j)) else 0 := fun n hn ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr (by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
        have := (Finset.mem_Ico.mp hn).2; omega) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
    rw [← Finset.sum_filter, show (Finset.Ico 1 N).filter (j < ·) = Finset.Ico (j + 1) N by
      ext n; simp only [Finset.mem_filter, Finset.mem_Ico]; omega, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hα j hj.1) (pow_nonneg ht0 j))
    have hinj : Set.InjOn (· - j) (Finset.Ico (j + 1) N : Set ℕ) := fun a ha b hb hab ↦ by
      simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
      dsimp only at hab
      omega
    calc ∑ n ∈ Finset.Ico (j + 1) N, seqC (n - j) * t ^ (n - j)
        = ∑ m ∈ (Finset.Ico (j + 1) N).image (· - j), seqC m * t ^ m :=
          (Finset.sum_image (f := fun m ↦ seqC m * t ^ m) hinj).symm
      _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
          rw [Finset.mem_Ico] at hn ⊢; omega) fun m hm _ ↦ by
          rw [Finset.mem_Ico] at hm; exact mul_nonneg (hCnn m hm.1) (pow_nonneg ht0 m)
  have hrec : S = ∑ n ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Ico 1 n,
      (alpha j * t ^ j) * (seqC (n - j) * t ^ (n - j)) +
      ∑ n ∈ Finset.Ico 1 N, beta n * t ^ n := by
    dsimp [S]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn; rw [hC n hn.1, add_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
    calc (alpha j * seqC (n - j)) * t ^ n
        = (alpha j * seqC (n - j)) * (t ^ j * t ^ (n - j)) := by
          rw [← pow_add, Nat.add_sub_cancel' hj.2.le]
      _ = (alpha j * t ^ j) * (seqC (n - j) * t ^ (n - j)) := by ring
  have hα_le : ∑ j ∈ Finset.Ico 1 N, alpha j * t ^ j ≤ renewalSumReal alpha t := by
    rw [← sum_range_ite_zero]
    exact hαs.sum_le_tsum _ fun n _ ↦ by
      split_ifs with hn <;> [exact le_rfl;
        exact mul_nonneg (hα n (Nat.pos_of_ne_zero hn)) (pow_nonneg ht0 n)]
  have hβ_le : ∑ n ∈ Finset.Ico 1 N, beta n * t ^ n ≤ renewalSumReal beta t := by
    rw [← sum_range_ite_zero]
    exact hβs.sum_le_tsum _ fun n _ ↦ by
      split_ifs with hn <;> [exact le_rfl;
        exact mul_nonneg (hβ n (Nat.pos_of_ne_zero hn)) (pow_nonneg ht0 n)]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n hn ↦ by
    rw [Finset.mem_Ico] at hn; exact mul_nonneg (hCnn n hn.1) (pow_nonneg ht0 n)
  have hkey := calc S = _ := hrec
    _ ≤ (∑ j ∈ Finset.Ico 1 N, alpha j * t ^ j) * S + renewalSumReal beta t :=
        add_le_add hconv hβ_le
    _ ≤ renewalSumReal alpha t * S + renewalSumReal beta t :=
        add_le_add (mul_le_mul_of_nonneg_right hα_le hS0) le_rfl
  rw [le_div_iff₀ (sub_pos.mpr hlt1)]; linarith

/-- If `seqC(t)` converges at `0 ≤ t < R_α` and some `beta m > 0` (`m ≥ 1`), then `α(t) < 1`. -/
theorem renewalSumReal_alpha_lt_one_of_summable {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) (hβpos : ∃ n, 1 ≤ n ∧ 0 < beta n)
    {t : ℝ} (ht0 : 0 ≤ t) (htα : ENNReal.ofReal t < seriesRadius alpha)
    (hCs : Summable fun n : ℕ ↦ if n = 0 then 0 else seqC n * t ^ n) :
    renewalSumReal alpha t < 1 := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos; · simp
  have hCnn := hC.nonneg hα hβ
  have hid := renewalSumReal_mul_one_sub_eq hC
    (by rw [abs_of_nonneg ht0]; exact summable_abs_mul_pow_of_lt_seriesRadius ht0 htα)
    (hCs.congr fun n ↦ by
      split_ifs with hn <;> [rfl;
        rw [abs_of_nonneg (hCnn n (Nat.pos_of_ne_zero hn)), abs_of_nonneg ht0]])
  obtain ⟨m, hm1, hm⟩ := hβpos
  have hβs : Summable fun n : ℕ ↦ if n = 0 then 0 else beta n * t ^ n :=
    hCs.of_nonneg_of_le (fun n ↦ by
      split_ifs with hn <;> [exact le_rfl;
        exact mul_nonneg (hβ n (Nat.pos_of_ne_zero hn)) (pow_nonneg ht0 n)]) fun n ↦ by
      split_ifs with hn <;> [exact le_rfl;
        exact mul_le_mul_of_nonneg_right (hC.ge_beta hα hβ (Nat.pos_of_ne_zero hn))
          (pow_nonneg ht0 n)]
  have hle := hβs.le_tsum m fun n _ ↦ by
    split_ifs with hn <;> [exact le_rfl;
      exact mul_nonneg (hβ n (Nat.pos_of_ne_zero hn)) (pow_nonneg ht0 n)]
  rw [ite_eq_right (fun h ↦ absurd h (by omega))] at hle
  have hβtpos : 0 < renewalSumReal beta t := (mul_pos hm (pow_pos htpos m)).trans_le hle
  have hsub_pos : 0 < 1 - renewalSumReal alpha t := by
    by_contra! hle'
    exact (hid ▸ hβtpos).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (renewalSumReal_nonneg hCnn ht0) hle')
  linarith

/-- Subcritical-interior branch of Appendix A.1 radius lemma: when `α(t) < 1` on `[0, R_α)`,
`seriesRadius seqC = min (seriesRadius beta) (seriesRadius alpha)`. -/
theorem seriesRadius_eq_min_of_forall_lt_one {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) (hβpos : ∃ n, 1 ≤ n ∧ 0 < beta n)
    (hlt1 : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < seriesRadius alpha → renewalSumReal alpha t < 1) :
    seriesRadius seqC = min (seriesRadius beta) (seriesRadius alpha) := by
  refine le_antisymm
    (le_min (seriesRadius_le_beta hα hβ hC) (seriesRadius_le_alpha hα hβ hC hβpos))
    (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ le_seriesRadius_of_summable ?_)
  have htβ : ENNReal.ofReal (t : ℝ) < seriesRadius beta := by
    simpa [ENNReal.ofReal_coe_nnreal] using lt_of_lt_of_le ht (min_le_left _ _)
  have htα : ENNReal.ofReal (t : ℝ) < seriesRadius alpha := by
    simpa [ENNReal.ofReal_coe_nnreal] using lt_of_lt_of_le ht (min_le_right _ _)
  refine (summable_seqC_of_renewalSumReal_lt_one hα hβ hC t.2 htα htβ (hlt1 t t.2 htα)).congr
    fun n ↦ ?_
  split_ifs with hn
  · rfl
  · rw [abs_of_nonneg (hC.nonneg hα hβ n (Nat.pos_of_ne_zero hn))]; rfl

/-- Crossing branch of Appendix A.1 radius lemma (`L2059`--`L2072`): if `0 < α_1` and some
`t ∈ [0, R_α)` satisfies `1 ≤ α(t)`, there is a unique `t₀ ∈ (0, R_α)` with `α(t₀) = 1`,
`t₀ ≤ α_1⁻¹`, and `r = min R_β t₀ ≤ min R_β α_1⁻¹`. -/
theorem seriesRadius_eq_min_of_exists_ge_one {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) (hβpos : ∃ n, 1 ≤ n ∧ 0 < beta n)
    (hα1 : 0 < alpha 1)
    (hex : ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < seriesRadius alpha ∧ 1 ≤ renewalSumReal alpha t) :
    (∃! t₀ : ℝ, 0 ≤ t₀ ∧ ENNReal.ofReal t₀ < seriesRadius alpha ∧ renewalSumReal alpha t₀ = 1) ∧
    ∀ t₀ : ℝ, 0 ≤ t₀ → ENNReal.ofReal t₀ < seriesRadius alpha → renewalSumReal alpha t₀ = 1 →
      0 < t₀ ∧ t₀ ≤ (alpha 1)⁻¹ ∧
        seriesRadius seqC = min (seriesRadius beta) (ENNReal.ofReal t₀) ∧
        seriesRadius seqC ≤ min (seriesRadius beta) (ENNReal.ofReal (alpha 1)⁻¹) := by
  obtain ⟨t₁, ht₁0, ht₁α, ht₁ge⟩ := hex
  have h1mem : (1 : ℝ) ∈ Icc (renewalSumReal alpha 0) (renewalSumReal alpha t₁) := by
    rw [renewalSumReal_zero]; exact ⟨zero_le_one, ht₁ge⟩
  obtain ⟨t₀, ht₀mem, ht₀eq⟩ :=
    intermediate_value_Icc ht₁0 (continuousOn_renewalSumReal ht₁0 ht₁α) h1mem
  have ht₀α : ENNReal.ofReal t₀ < seriesRadius alpha :=
    (ENNReal.ofReal_le_ofReal ht₀mem.2).trans_lt ht₁α
  have huniq : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < seriesRadius alpha →
      renewalSumReal alpha t = 1 → t = t₀ := fun t ht0 htα hteq ↦ by
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact absurd (hteq.symm.trans_lt ((renewalSumReal_strictMono hα ⟨1, le_rfl, hα1⟩ ht0 hlt
        ht₀α).trans_eq ht₀eq)) (lt_irrefl _)
    · rfl
    · exact absurd (ht₀eq.symm.trans_lt ((renewalSumReal_strictMono hα ⟨1, le_rfl, hα1⟩ ht₀mem.1
        hgt htα).trans_eq hteq)) (lt_irrefl _)
  refine ⟨⟨t₀, ⟨ht₀mem.1, ht₀α, ht₀eq⟩, fun t ⟨ht0, htα, hteq⟩ ↦ huniq t ht0 htα hteq⟩, ?_⟩
  intro s hs0 hsα hseq; obtain rfl : t₀ = s := (huniq s hs0 hsα hseq).symm
  have ht₀pos : 0 < t₀ := lt_of_le_of_ne ht₀mem.1 fun h ↦ by
    rw [← h, renewalSumReal_zero] at ht₀eq; norm_num at ht₀eq
  have ht₀s := summable_renewalSumReal_of_lt_seriesRadius (by rwa [abs_of_nonneg ht₀mem.1])
  have hα1_le : alpha 1 * t₀ ≤ 1 := by
    have h1 := ht₀s.le_tsum 1 fun n _ ↦ by
      split_ifs with hn <;> [exact le_rfl;
        exact mul_nonneg (hα n (Nat.pos_of_ne_zero hn)) (pow_nonneg ht₀mem.1 n)]
    rw [← renewalSumReal] at h1
    exact (by simpa using h1 : alpha 1 * t₀ ≤ renewalSumReal alpha t₀).trans_eq ht₀eq
  have ht₀_inv : t₀ ≤ (alpha 1)⁻¹ := by rw [← one_div, le_div_iff₀ hα1]; linarith
  have hrad : seriesRadius seqC = min (seriesRadius beta) (ENNReal.ofReal t₀) := by
    refine le_antisymm (le_min (seriesRadius_le_beta hα hβ hC) ?_)
      (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ le_seriesRadius_of_summable ?_)
    · by_contra! hlt
      have hCs : Summable fun n : ℕ ↦ if n = 0 then 0 else seqC n * t₀ ^ n :=
        (summable_abs_mul_pow_of_lt_seriesRadius ht₀mem.1 hlt).congr fun n ↦ by
          split_ifs with hn; · rfl
          · rw [abs_of_nonneg (hC.nonneg hα hβ n (Nat.pos_of_ne_zero hn))]
      exact (renewalSumReal_alpha_lt_one_of_summable hα hβ hC hβpos ht₀mem.1 ht₀α hCs).ne ht₀eq
    · have htβ : ENNReal.ofReal (t : ℝ) < seriesRadius beta := by
        simpa [ENNReal.ofReal_coe_nnreal] using lt_of_lt_of_le ht (min_le_left _ _)
      have htt₀ : (t : ℝ) < t₀ := by
        have hlt := lt_of_lt_of_le ht (min_le_right _ _)
        lift t₀ to ℝ≥0 using ht₀mem.1 with t₀nn; simpa [ENNReal.ofReal_coe_nnreal] using hlt
      have htα : ENNReal.ofReal (t : ℝ) < seriesRadius alpha :=
        (ENNReal.ofReal_le_ofReal htt₀.le).trans_lt ht₀α
      have hαlt : renewalSumReal alpha t < 1 :=
        (renewalSumReal_strictMono hα ⟨1, le_rfl, hα1⟩ t.2 htt₀ ht₀α).trans_eq ht₀eq
      refine (summable_seqC_of_renewalSumReal_lt_one hα hβ hC t.2 htα htβ hαlt).congr fun n ↦ ?_
      split_ifs with hn
      · rfl
      · rw [abs_of_nonneg (hC.nonneg hα hβ n (Nat.pos_of_ne_zero hn))]; rfl
  exact ⟨ht₀pos, ht₀_inv, hrad, hrad ▸ min_le_min_left _ (ENNReal.ofReal_le_ofReal ht₀_inv)⟩

/-- Sufficient condition `(alpha 1)⁻¹ < seriesRadius alpha` for the crossing branch of the
Appendix A.1 radius lemma. -/
theorem seriesRadius_eq_min_of_inv_lt_radius {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) (hβpos : ∃ n, 1 ≤ n ∧ 0 < beta n)
    (hα1 : 0 < alpha 1) (hinv : ENNReal.ofReal (alpha 1)⁻¹ < seriesRadius alpha) :
    (∃! t₀ : ℝ, 0 ≤ t₀ ∧ ENNReal.ofReal t₀ < seriesRadius alpha ∧ renewalSumReal alpha t₀ = 1) ∧
    ∀ t₀ : ℝ, 0 ≤ t₀ → ENNReal.ofReal t₀ < seriesRadius alpha → renewalSumReal alpha t₀ = 1 →
      0 < t₀ ∧ t₀ ≤ (alpha 1)⁻¹ ∧
        seriesRadius seqC = min (seriesRadius beta) (ENNReal.ofReal t₀) ∧
        seriesRadius seqC ≤ min (seriesRadius beta) (ENNReal.ofReal (alpha 1)⁻¹) := by
  have hs := summable_renewalSumReal_of_lt_seriesRadius
    (by rwa [abs_of_nonneg (inv_nonneg.mpr hα1.le)])
  have hle := hs.le_tsum 1 fun n _ ↦ by
    split_ifs with hn <;> [exact le_rfl;
      exact mul_nonneg (hα n (Nat.pos_of_ne_zero hn)) (pow_nonneg (inv_nonneg.mpr hα1.le) n)]
  have h1 : (1 : ℝ) ≤ renewalSumReal alpha (alpha 1)⁻¹ :=
    (by simp [mul_inv_cancel₀ hα1.ne'] :
      (1 : ℝ) ≤ if 1 = 0 then 0 else alpha 1 * (alpha 1)⁻¹ ^ 1).trans hle
  exact seriesRadius_eq_min_of_exists_ge_one hα hβ hC hβpos hα1
    ⟨(alpha 1)⁻¹, inv_nonneg.mpr hα1.le, hinv, h1⟩

/-- Boundary case `(a)` for Appendix A.1: if `beta n = 0` for all `n ≥ 1`, then `seqC` vanishes
on `n ≥ 1` and `seriesRadius seqC = ⊤`. -/
theorem seriesRadius_eq_top_of_beta_zero {alpha beta seqC : ℕ → ℝ}
    (hβ : ∀ n, 1 ≤ n → beta n = 0) (hC : IsDiscreteRenewalSeq alpha beta seqC) :
    seriesRadius seqC = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun _ ↦ le_seriesRadius_of_summable <|
    (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)).congr fun n ↦ by
      split_ifs with hn <;> [rfl;
        rw [hC.eq_zero_of_beta_zero hβ n (Nat.pos_of_ne_zero hn), abs_zero, zero_mul]]

/-- Boundary case `(b)` for Appendix A.1: taking `alpha n = 1 / (10 * n^2)` (`n ≥ 1`) and
`beta 1 = 1` (`beta n = 0` for `n ≥ 2`) gives `0 < alpha 1`, `0 < beta 1`,
`seriesRadius alpha = 1`, `seriesRadius seqC = 1`, yet `renewalSumReal alpha t < 1` for every
`0 ≤ t ≤ 1`. -/
theorem exists_renewal_alpha_lt_one_on_closed_radius :
    ∃ alpha beta seqC : ℕ → ℝ,
      (∀ n, 1 ≤ n → 0 ≤ alpha n) ∧ (∀ n, 1 ≤ n → 0 ≤ beta n) ∧
      IsDiscreteRenewalSeq alpha beta seqC ∧ 0 < beta 1 ∧ 0 < alpha 1 ∧
      seriesRadius alpha = 1 ∧ seriesRadius seqC = 1 ∧
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ≤ seriesRadius alpha → renewalSumReal alpha t < 1 := by
  let alpha : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1 / (10 * (n : ℝ) ^ 2)
  let beta : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  let seqC : ℕ → ℝ := renewalSeqOf alpha beta
  have hC := isDiscreteRenewalSeq_renewalSeqOf alpha beta
  have hα : ∀ n, 1 ≤ n → 0 ≤ alpha n := fun n hn ↦ by
    simp only [alpha, show n ≠ 0 by omega, ↓reduceIte]; positivity
  have hβ : ∀ n, 1 ≤ n → 0 ≤ beta n := fun n _ ↦ by dsimp [beta]; split_ifs <;> norm_num
  have hα_s1 : Summable fun n : ℕ ↦ if n = 0 then 0 else |alpha n| * (1 : ℝ) ^ n :=
    ((Real.summable_nat_pow_inv.2 one_lt_two).mul_left (10 : ℝ)⁻¹).of_nonneg_of_le
      (fun n ↦ by split_ifs <;> positivity) fun n ↦ by
        split_ifs with hn <;> [positivity; simp only [alpha, hn, ↓reduceIte, one_pow, mul_one]]
        rw [abs_of_nonneg (by positivity), one_div, mul_inv, mul_comm]
  have hRα : seriesRadius alpha = 1 := by
    refine le_antisymm ?_
      (by simpa using le_seriesRadius_of_summable (t := 1) (by simpa using hα_s1))
    by_contra! hgt
    obtain ⟨t, ht1, htR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hgt
    rw [← ENNReal.ofReal_coe_nnreal] at htR
    refine (seriesRadius_le_of_not_summable (a := alpha) t.2 fun hs ↦ ?_).not_gt htR
    have ht1' : (1 : ℝ) < t := by simpa [ENNReal.coe_lt_coe] using ht1
    have hdiv := tendsto_pow_const_div_const_pow_of_one_lt 2 ht1'
    have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ if n = 0 then 0 else |alpha n| * (t : ℝ) ^ n := by
      filter_upwards [hdiv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
        eventually_ge_atTop 1] with n hn hn1
      have hn0 : n ≠ 0 := by omega
      simp only [alpha, hn0, ↓reduceIte, one_div,
        abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 10 * (n : ℝ) ^ 2))]
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      rw [div_lt_iff₀ (pow_pos (by linarith) n)] at hn; linarith
    exact absurd
      (le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_atTop_zero hev) (by norm_num)
  have hRβ : seriesRadius beta = ⊤ := ENNReal.eq_top_of_forall_nnreal_le fun _ ↦
    le_seriesRadius_of_summable <| summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn; split_ifs with h0 <;> [rfl; simp [beta, hn]]
  have hsum1 : renewalSumReal alpha 1 ≤ 1 / 5 := by
    refine Real.tsum_le_of_sum_range_le (fun n ↦ by split_ifs <;> positivity) fun N ↦ ?_
    rcases N with _ | _ | K
    · simp
    · simp [alpha]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htele : ∑ k ∈ Finset.range K, (10 * ((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          ∑ k ∈ Finset.range K, ((10 * ((k + 1 : ℕ) : ℝ))⁻¹ - (10 * ((k + 2 : ℕ) : ℝ))⁻¹) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div,
            div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          have : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          nlinarith [show (0 : ℝ) < (k + 1 : ℕ) by positivity]
      have hsub : ∑ k ∈ Finset.range K,
          ((10 * ((k + 1 : ℕ) : ℝ))⁻¹ - (10 * ((k + 2 : ℕ) : ℝ))⁻¹) =
          1 / 10 - (10 * ((K + 1 : ℕ) : ℝ))⁻¹ := by
        have h := Finset.sum_range_sub' (fun m : ℕ ↦ (10 * ((m + 1 : ℕ) : ℝ))⁻¹) K
        simpa [add_assoc, one_add_one_eq_two] using h
      simp only [alpha, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        one_pow, mul_one, zero_add, add_zero, Nat.cast_one, one_div]
      simp_rw [show ∀ k : ℕ, (10 * ((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ = (10 * ((k + 2 : ℕ) : ℝ) ^ 2)⁻¹
        from fun k ↦ rfl]
      linarith [htele.trans_eq hsub, show (0 : ℝ) ≤ (10 * ((K + 1 : ℕ) : ℝ))⁻¹ by positivity]
  have hlt1 : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ≤ seriesRadius alpha →
      renewalSumReal alpha t < 1 := by
    intro t ht0 htR
    have ht1 : t ≤ 1 := by rw [hRα] at htR; simpa using ENNReal.ofReal_le_one.mp htR
    have hs1 : Summable fun n : ℕ ↦ if n = 0 then 0 else alpha n * (1 : ℝ) ^ n :=
      hα_s1.congr fun n ↦ by
        split_ifs with hn
        · rfl
        · rw [abs_of_nonneg (hα n (Nat.pos_of_ne_zero hn))]
    have hle : ∀ n : ℕ, (if n = 0 then 0 else alpha n * t ^ n) ≤
        if n = 0 then 0 else alpha n * (1 : ℝ) ^ n := fun n ↦ by
      split_ifs with hn
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left
          (by simp [pow_le_one₀ ht0 ht1]) (hα n (Nat.pos_of_ne_zero hn))
    exact ((hs1.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) hle).tsum_le_tsum
      hle hs1).trans_lt (hsum1.trans_lt (by norm_num))
  have hRC : seriesRadius seqC = 1 := by
    rw [seriesRadius_eq_min_of_forall_lt_one hα hβ hC ⟨1, le_rfl, by simp [beta]⟩
      (fun t ht0 htR ↦ hlt1 t ht0 htR.le), hRβ, hRα, min_top_left]
  exact ⟨alpha, beta, seqC, hα, hβ, hC, by simp [beta], by simp [alpha], hRα, hRC, hlt1⟩

end RadiusLemma

section ExponentialConvergence

private lemma exists_pos_beta_of_seriesRadius_ne_top {alpha beta seqC : ℕ → ℝ}
    (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n) (hC : IsDiscreteRenewalSeq alpha beta seqC)
    (hne : seriesRadius seqC ≠ ⊤) : ∃ n, 1 ≤ n ∧ 0 < beta n := by
  by_contra! hle
  exact hne (seriesRadius_eq_top_of_beta_zero (fun n hn ↦ le_antisymm (hle n hn) (hβ n hn)) hC)

private lemma exp_le_seriesRadius_of_exp_bound {alpha : ℕ → ℝ} {c C : ℝ}
    (hC : 0 < C) (hbound : ∀ n, 1 ≤ n → |alpha n| ≤ C * Real.exp (-c * (n - 1 : ℝ))) :
    ENNReal.ofReal (Real.exp c) ≤ seriesRadius alpha := by
  refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ le_seriesRadius_of_summable ?_
  have ht_lt : (t : ℝ) < Real.exp c := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos c)] at ht
  have hu1 : (t : ℝ) * Real.exp (-c) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos c)]; exact ht_lt
  refine ((summable_geometric_of_lt_one (mul_nonneg t.2 (Real.exp_pos _).le) hu1).mul_left
    (C * Real.exp c)).of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
  split_ifs with hn
  · exact mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)
      (pow_nonneg (mul_nonneg t.2 (Real.exp_pos _).le) n)
  · have hexp : Real.exp c * Real.exp ((n : ℝ) * -c) = Real.exp (-c * (n - 1 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |alpha n| * (t : ℝ) ^ n
        ≤ (C * Real.exp (-c * (n - 1 : ℝ))) * (t : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (hbound n (Nat.pos_of_ne_zero hn)) (pow_nonneg t.2 n)
      _ = (C * Real.exp c) * ((t : ℝ) * Real.exp (-c)) ^ n := by
          rw [mul_pow, ← Real.exp_nat_mul, ← hexp]; ring

private lemma renewalSumReal_at_radius_eq_one {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) (hβpos : ∃ n, 1 ≤ n ∧ 0 < beta n)
    {r : ℝ} (hr0 : 0 ≤ r) (hrC : ENNReal.ofReal r = seriesRadius seqC)
    (hrα : ENNReal.ofReal r < seriesRadius alpha) (hrβ : ENNReal.ofReal r < seriesRadius beta) :
    renewalSumReal alpha r = 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨s, hrs, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hrα hrβ)
    have hrs_real : r < (s : ℝ) := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0] at hrs
    have hsα : ENNReal.ofReal (s : ℝ) < seriesRadius alpha := by
      simpa [ENNReal.ofReal_coe_nnreal] using lt_of_lt_of_le hs (min_le_left _ _)
    have hsβ : ENNReal.ofReal (s : ℝ) < seriesRadius beta := by
      simpa [ENNReal.ofReal_coe_nnreal] using lt_of_lt_of_le hs (min_le_right _ _)
    obtain ⟨δ, hδ, hδ_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (continuousOn_renewalSumReal s.2 hsα r ⟨hr0, hrs_real.le⟩)
        (1 - renewalSumReal alpha r) (sub_pos.mpr hlt)
    let t := r + min ((s - r) / 2) (δ / 2)
    have hrt : r < t := lt_add_of_pos_right r (lt_min (by linarith) (by linarith))
    have hts : t ≤ s := by linarith [min_le_left ((s - r) / 2) (δ / 2)]
    have hdist : dist t r < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrt)]
      linarith [min_le_right ((s - r) / 2) (δ / 2)]
    have hlt1 : renewalSumReal alpha t < 1 := by
      have hd := hδ_ball ⟨hr0.trans hrt.le, hts⟩ hdist
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    have ht_le := le_seriesRadius_of_summable_real (hr0.trans hrt.le)
      ((summable_seqC_of_renewalSumReal_lt_one hα hβ hC (hr0.trans hrt.le)
        ((ENNReal.ofReal_le_ofReal hts).trans_lt hsα)
        ((ENNReal.ofReal_le_ofReal hts).trans_lt hsβ) hlt1).congr fun n ↦ by
        split_ifs with hn
        · rfl
        · rw [abs_of_nonneg (hC.nonneg hα hβ n (Nat.pos_of_ne_zero hn))])
    rw [← hrC] at ht_le
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).mpr hrt).not_ge ht_le
  · have h1mem : (1 : ℝ) ∈ Icc (renewalSumReal alpha 0) (renewalSumReal alpha r) := by
      rw [renewalSumReal_zero]; exact ⟨zero_le_one, hgt.le⟩
    obtain ⟨t₀, ht₀mem, ht₀eq⟩ :=
      intermediate_value_Icc hr0 (continuousOn_renewalSumReal hr0 hrα) h1mem
    have ht₀_lt_r : t₀ < r := lt_of_le_of_ne ht₀mem.2 fun h ↦ hgt.ne (by rw [← h, ht₀eq])
    have ht0 : 0 ≤ (t₀ + r) / 2 := by linarith [ht₀mem.1]
    have htr : (t₀ + r) / 2 < r := by linarith
    have htC : ENNReal.ofReal |(t₀ + r) / 2| < seriesRadius seqC := by
      rw [abs_of_nonneg ht0, ← hrC]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mpr htr
    have htα : ENNReal.ofReal ((t₀ + r) / 2) < seriesRadius alpha :=
      (ENNReal.ofReal_le_ofReal htr.le).trans_lt hrα
    have hlt1 := renewalSumReal_alpha_lt_one_of_summable hα hβ hC hβpos ht0 htα
      (summable_renewalSumReal_of_lt_seriesRadius htC)
    have hle1 : 1 ≤ renewalSumReal alpha ((t₀ + r) / 2) :=
      ht₀eq.symm.trans_le (renewalSumReal_mono hα ht₀mem.1 (by linarith) htα)
    linarith

/-- Under the hypotheses of `thm:renewal appendix`, `r < min R_α R_β`, `α(r) = 1`, and the
mean `μ = ∑_{n=1}^∞ n α_n r^n` is finite (`Summable`) and strictly positive. -/
theorem renewal_mean_summable_pos {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1) (hr_eq : ENNReal.ofReal r = seriesRadius seqC)
    (hβ1 : 1 ≤ seriesRadius beta) {c C : ℝ} (hc : 0 < c) (hCpos : 0 < C)
    (hbound : ∀ n, 1 ≤ n → alpha n ≤ C * Real.exp (-c * (n - 1 : ℝ))) :
    ENNReal.ofReal r < seriesRadius alpha ∧ ENNReal.ofReal r < seriesRadius beta ∧
    renewalSumReal alpha r = 1 ∧
    Summable (fun n : ℕ ↦ if n = 0 then 0 else (n : ℝ) * alpha n * r ^ n) ∧
    0 < ∑' n : ℕ, (if n = 0 then 0 else (n : ℝ) * alpha n * r ^ n) := by
  have hexp_rad : ENNReal.ofReal (Real.exp c) ≤ seriesRadius alpha :=
    exp_le_seriesRadius_of_exp_bound hCpos fun n hn ↦ by
      rw [abs_of_nonneg (hα n hn)]; exact hbound n hn
  have hrα : ENNReal.ofReal r < seriesRadius alpha :=
    ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos c)).mpr
      (hr_lt.trans (Real.one_lt_exp_iff.mpr hc))).trans_le hexp_rad
  have hrβ : ENNReal.ofReal r < seriesRadius beta :=
    (ENNReal.ofReal_lt_one.mpr hr_lt).trans_le hβ1
  have hβpos := exists_pos_beta_of_seriesRadius_ne_top hβ hC (hr_eq ▸ ENNReal.ofReal_ne_top)
  have hαr := renewalSumReal_at_radius_eq_one hα hβ hC hβpos hr_pos.le hr_eq hrα hrβ
  have hu0 : 0 ≤ r * Real.exp (-c) := mul_nonneg hr_pos.le (Real.exp_pos _).le
  have hu1 : r * Real.exp (-c) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos c)]
    exact hr_lt.trans (Real.one_lt_exp_iff.mpr hc)
  have hgeom := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r * Real.exp (-c))
    (by simpa [Real.norm_of_nonneg hu0] using hu1)).mul_left (C * Real.exp c)
  have hμ_sum : Summable fun n : ℕ ↦ if n = 0 then 0 else (n : ℝ) * alpha n * r ^ n := by
    refine hgeom.of_nonneg_of_le (fun n ↦ by
      split_ifs with hn
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hα n (Nat.pos_of_ne_zero hn)))
          (pow_nonneg hr_pos.le n)) fun n ↦ ?_
    split_ifs with hn
    · exact mul_nonneg (mul_nonneg hCpos.le (Real.exp_pos _).le)
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 1) (pow_nonneg hu0 n))
    · have hexp : Real.exp c * Real.exp ((n : ℝ) * -c) = Real.exp (-c * (n - 1 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (n : ℝ) * alpha n * r ^ n
          ≤ (n : ℝ) * (C * Real.exp (-c * (n - 1 : ℝ))) * r ^ n := by
            gcongr; exact hbound n (Nat.pos_of_ne_zero hn)
        _ = (C * Real.exp c) * ((n : ℝ) ^ 1 * (r * Real.exp (-c)) ^ n) := by
            rw [mul_pow, ← Real.exp_nat_mul, ← hexp, pow_one]; ring
  have hμ_pos : 0 < ∑' n : ℕ, (if n = 0 then 0 else (n : ℝ) * alpha n * r ^ n) := by
    have hne0 : ∃ n, (if n = 0 then 0 else alpha n * r ^ n) ≠ 0 := by
      by_contra! hall
      have h0 : renewalSumReal alpha r = 0 := (tsum_congr hall).trans tsum_zero
      linarith [h0, hαr]
    obtain ⟨n₀, hn₀⟩ := hne0
    have hn₀0 : n₀ ≠ 0 := fun h ↦ by simp [h] at hn₀
    have hp0 : 0 < alpha n₀ * r ^ n₀ := lt_of_le_of_ne
      (mul_nonneg (hα n₀ (Nat.pos_of_ne_zero hn₀0)) (pow_nonneg hr_pos.le n₀))
      (by simpa [hn₀0] using hn₀.symm)
    have hle := hμ_sum.le_tsum n₀ fun n _ ↦ by
      split_ifs with hn <;> [exact le_rfl;
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hα n (Nat.pos_of_ne_zero hn)))
          (pow_nonneg hr_pos.le n)]
    rw [ite_eq_right (fun h ↦ absurd h hn₀0)] at hle
    exact (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀0)) hp0).trans_le
      (by simpa [mul_assoc] using hle)
  exact ⟨hrα, hrβ, hαr, hμ_sum, hμ_pos⟩

private def tailProb (p : ℕ → ℝ) (k : ℕ) : ℝ := ∑' m : ℕ, p (k + 1 + m)

private lemma tailProb_zero {p : ℕ → ℝ} (hp0 : p 0 = 0) (hs : Summable p) (h1 : ∑' n, p n = 1) :
    tailProb p 0 = 1 := by
  have h := hs.tsum_eq_zero_add; rw [hp0, zero_add] at h
  simpa [tailProb, add_comm 1] using h.symm.trans h1

private lemma tailProb_succ {p : ℕ → ℝ} (hs : Summable p) (k : ℕ) :
    tailProb p k = p (k + 1) + tailProb p (k + 1) := by
  have hs' : Summable fun m ↦ p (k + 1 + m) := hs.comp_injective fun _ _ h ↦ by omega
  calc tailProb p k
      = ∑' m : ℕ, p (k + 1 + m) := rfl
    _ = p (k + 1 + 0) + ∑' m : ℕ, p (k + 1 + (m + 1)) := hs'.tsum_eq_zero_add
    _ = p (k + 1) + tailProb p (k + 1) := by
        rw [add_zero]; congr 1; exact tsum_congr fun m ↦ congrArg p (by omega)

private lemma tailProb_le_of_exp {alpha : ℕ → ℝ} {r c C : ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hr0 : 0 < r) (hr1 : r < 1)
    (hc : 0 < c) (hC : 0 < C) (hbound : ∀ n, 1 ≤ n → alpha n ≤ C * Real.exp (-c * (n - 1 : ℝ)))
    (k : ℕ) :
    tailProb (fun n ↦ if n = 0 then 0 else alpha n * r ^ n) k ≤
      (C / (1 - Real.exp (-c))) * (r * Real.exp (-c)) ^ k := by
  have hexp_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hgeom := (summable_geometric_of_lt_one (Real.exp_pos (-c)).le hexp_lt).mul_left
    (C * (r * Real.exp (-c)) ^ k)
  have hle : ∀ m : ℕ, (if k + 1 + m = 0 then 0 else alpha (k + 1 + m) * r ^ (k + 1 + m)) ≤
      (C * (r * Real.exp (-c)) ^ k) * (Real.exp (-c)) ^ m := fun m ↦ by
    rw [ite_eq_right (fun h ↦ absurd h (by omega))]
    have h2 : r ^ (k + 1 + m) ≤ r ^ k := by
      rw [add_assoc, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hr0.le k) (pow_le_one₀ hr0.le hr1.le)
    have hexp : Real.exp (-c * ((k + 1 + m : ℕ) - 1 : ℝ)) =
        (Real.exp (-c)) ^ k * (Real.exp (-c)) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    calc alpha (k + 1 + m) * r ^ (k + 1 + m)
        ≤ (C * Real.exp (-c * ((k + 1 + m : ℕ) - 1 : ℝ))) * r ^ k :=
          mul_le_mul (hbound (k + 1 + m) (by omega)) h2 (pow_nonneg hr0.le _) (by positivity)
      _ = (C * (r * Real.exp (-c)) ^ k) * (Real.exp (-c)) ^ m := by rw [hexp, mul_pow]; ring
  have hs := hgeom.of_nonneg_of_le (fun m ↦ by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (hα _ (by omega)) (pow_nonneg hr0.le _)]) hle
  calc tailProb (fun n ↦ if n = 0 then 0 else alpha n * r ^ n) k
      ≤ ∑' m : ℕ, (C * (r * Real.exp (-c)) ^ k) * (Real.exp (-c)) ^ m := hs.tsum_le_tsum hle hgeom
    _ = (C / (1 - Real.exp (-c))) * (r * Real.exp (-c)) ^ k := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos (-c)).le hexp_lt]; ring

private def natProdEquivSigmaFin : ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1) where
  toFun km := ⟨km.1 + km.2, ⟨km.1, Nat.lt_succ_of_le (Nat.le_add_right km.1 km.2)⟩⟩
  invFun s := (s.2.1, s.1 - s.2.1)
  left_inv km := Prod.ext rfl (by dsimp; omega)
  right_inv s := by
    rcases s with ⟨n, ⟨i, hi⟩⟩
    exact Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)

private lemma tsum_tailProb_eq_mean {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (hμ : Summable fun n : ℕ ↦ (n : ℝ) * p n) :
    Summable (tailProb p) ∧ ∑' k : ℕ, tailProb p k = ∑' n : ℕ, (n : ℝ) * p n := by
  let g : (Σ n : ℕ, Fin (n + 1)) → ℝ := fun s ↦ p (s.1 + 1)
  have hg_sum : Summable g := (summable_sigma_of_nonneg fun s ↦ hp (s.1 + 1)).mpr
    ⟨fun _ ↦ Summable.of_finite, (hμ.comp_injective Nat.succ_injective).congr fun n ↦ by
      simp [tsum_fintype]⟩
  have hprod_sum : Summable fun km : ℕ × ℕ ↦ p (km.1 + 1 + km.2) :=
    (natProdEquivSigmaFin.summable_iff.mpr hg_sum).congr fun km ↦ by
      simp [g, natProdEquivSigmaFin, add_assoc, add_comm 1]
  refine ⟨((summable_prod_of_nonneg fun km ↦ hp (km.1 + 1 + km.2)).mp hprod_sum).2, ?_⟩
  have h1 : ∑' k : ℕ, tailProb p k = ∑' km : ℕ × ℕ, p (km.1 + 1 + km.2) :=
    (hprod_sum.tsum_prod' fun k ↦ hprod_sum.prod_factor k).symm
  have h2 : ∑' km : ℕ × ℕ, p (km.1 + 1 + km.2) = ∑' s : Σ n : ℕ, Fin (n + 1), g s := by
    rw [← natProdEquivSigmaFin.tsum_eq g]
    exact tsum_congr fun km ↦ by simp [g, natProdEquivSigmaFin, add_assoc, add_comm 1]
  have h3 : ∑' s : Σ n : ℕ, Fin (n + 1), g s = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * p (n + 1) := by
    rw [Summable.tsum_sigma' (fun _ ↦ Summable.of_finite) hg_sum]
    exact tsum_congr fun n ↦ by simp [g, tsum_fintype]
  have h4 : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * p (n + 1) = ∑' n : ℕ, (n : ℝ) * p n := by
    have h := hμ.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_mul, zero_add] at h
    exact h.symm
  exact h1.trans (h2.trans (h3.trans h4))

private lemma tailProb_sub_succ_mul_pow {p : ℕ → ℝ} (hs : Summable p) (z : ℂ) (k : ℕ) :
    ((tailProb p k : ℂ) - (tailProb p (k + 1) : ℂ)) * z ^ (k + 1) =
      (p (k + 1) : ℂ) * z ^ (k + 1) := by
  have h : (tailProb p k : ℂ) = (p (k + 1) : ℂ) + (tailProb p (k + 1) : ℂ) := by
    exact_mod_cast tailProb_succ hs k
  rw [h, add_sub_cancel_right]

private lemma tailProb_succ_sub_mul_pow {p : ℕ → ℝ} (hs : Summable p) (z : ℂ) (k : ℕ) :
    ((tailProb p (k + 1) : ℂ) - (tailProb p k : ℂ)) * z ^ (k + 1) =
      -((p (k + 1) : ℂ) * z ^ (k + 1)) := by
  have h : (tailProb p k : ℂ) = (p (k + 1) : ℂ) + (tailProb p (k + 1) : ℂ) := by
    exact_mod_cast tailProb_succ hs k
  rw [h]; ring

private lemma one_sub_mul_one_add_G {p : ℕ → ℝ} (hp0 : p 0 = 0) (hs : Summable p)
    (h1 : ∑' n, p n = 1) {z : ℂ} (hGz : Summable fun k : ℕ ↦ (tailProb p k : ℂ) * z ^ k) :
    (1 - z) * ∑' k : ℕ, (tailProb p k : ℂ) * z ^ k = 1 - ∑' n : ℕ, (p n : ℂ) * z ^ n := by
  have hz_shift : Summable fun k : ℕ ↦ (tailProb p (k + 1) : ℂ) * z ^ (k + 1) :=
    hGz.comp_injective Nat.succ_injective
  have hz_mul : Summable fun k : ℕ ↦ (tailProb p k : ℂ) * z ^ (k + 1) :=
    (hGz.mul_right z).congr fun k ↦ by rw [pow_succ]; ring
  have hsplit := hGz.tsum_eq_zero_add
  rw [tailProb_zero hp0 hs h1, pow_zero, Complex.ofReal_one, mul_one] at hsplit
  have hmul : z * ∑' k : ℕ, (tailProb p k : ℂ) * z ^ k =
      ∑' k : ℕ, (tailProb p k : ℂ) * z ^ (k + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ]; ring
  have hdiff : (1 - z) * ∑' k : ℕ, (tailProb p k : ℂ) * z ^ k =
      1 + ∑' k : ℕ, ((tailProb p (k + 1) : ℂ) - (tailProb p k : ℂ)) * z ^ (k + 1) := by
    rw [sub_mul, one_mul, hmul, hsplit, add_sub_assoc]; congr 1
    rw [← hz_shift.tsum_sub hz_mul]; exact tsum_congr fun k ↦ by ring
  have hsucc : Summable fun k : ℕ ↦ (p (k + 1) : ℂ) * z ^ (k + 1) :=
    (hz_mul.sub hz_shift).congr fun k ↦ by
      rw [← tailProb_sub_succ_mul_pow hs z k]; ring
  have hpz_sum : Summable fun n : ℕ ↦ (p n : ℂ) * z ^ n :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (p n : ℂ) * z ^ n) 1).mp hsucc
  have hpz : ∑' n : ℕ, (p n : ℂ) * z ^ n = ∑' k : ℕ, (p (k + 1) : ℂ) * z ^ (k + 1) := by
    have hsp := hpz_sum.tsum_eq_zero_add
    rw [hp0, Complex.ofReal_zero, zero_mul, zero_add] at hsp; exact hsp
  rw [hdiff, hpz, sub_eq_add_neg, ← tsum_neg]
  congr 1; exact tsum_congr fun k ↦ tailProb_succ_sub_mul_pow hs z k

/-- Exponential convergence theorem `thm:renewal appendix` (`FQHS_as_MPS_Arxiv.tex`,
lines 2085--2154): under `0 < r < 1 ≤ R_β` and `α_n ≤ C exp(-c(n - 1))`, for every `0 < R`
strictly below `min (R_β / r) ((e^c / r) / (1 + C / (1 - e^{-c})))`, there exists `M > 0`
such that `|C_n r^n - β(r)/μ| ≤ M R^{-n}` for all `n ≥ 1`. -/
theorem renewal_exp_convergence {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1) (hr_eq : ENNReal.ofReal r = seriesRadius seqC)
    (hβ1 : 1 ≤ seriesRadius beta) {c C : ℝ} (hc : 0 < c) (hCpos : 0 < C)
    (hbound : ∀ n, 1 ≤ n → alpha n ≤ C * Real.exp (-c * (n - 1 : ℝ)))
    {R : ℝ} (hR_pos : 0 < R)
    (hR_lt : ENNReal.ofReal R < min (seriesRadius beta / ENNReal.ofReal r)
      (ENNReal.ofReal (Real.exp c / r / (1 + C / (1 - Real.exp (-c)))))) :
    let mu := ∑' n : ℕ, if n = 0 then 0 else (n : ℝ) * alpha n * r ^ n
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n →
      |seqC n * r ^ n - renewalSumReal beta r / mu| ≤ M * R ^ (-(n : ℤ)) := by
  intro mu
  obtain ⟨hrα, _, hαr, hμ_sum, hμ_pos⟩ :=
    renewal_mean_summable_pos hα hβ hC hr_pos hr_lt hr_eq hβ1 hc hCpos hbound
  let p : ℕ → ℝ := fun n ↦ if n = 0 then 0 else alpha n * r ^ n
  have hp_nn : ∀ n, 0 ≤ p n := fun n ↦ by
    dsimp [p]
    split_ifs with hn
    · exact le_rfl
    · exact mul_nonneg (hα n (Nat.pos_of_ne_zero hn)) (pow_nonneg hr_pos.le n)
  have htp_nn : ∀ k, 0 ≤ tailProb p k := fun k ↦ tsum_nonneg fun _ ↦ hp_nn _
  have hp0 : p 0 = 0 := rfl
  have hp_sum := summable_renewalSumReal_of_lt_seriesRadius (a := alpha)
    (by rwa [abs_of_nonneg hr_pos.le])
  have hμ_eq : ∑' n : ℕ, (n : ℝ) * p n = mu :=
    tsum_congr fun n ↦ by dsimp [p]; split_ifs with hn <;> [simp [hn]; ring]
  have htail_μ := tsum_tailProb_eq_mean hp_nn (hμ_sum.congr fun n ↦ by
    dsimp [p]; split_ifs with hn <;> [simp [hn]; ring])
  let A : ℝ := C / (1 - Real.exp (-c))
  have hA_pos : 0 < A := div_pos hCpos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)))
  let B : ℝ := Real.exp c / r / (1 + A)
  have hB_pos : 0 < B := div_pos (div_pos (Real.exp_pos c) hr_pos) (by linarith)
  have hB_lt_exp : B < Real.exp c / r :=
    div_lt_self (div_pos (Real.exp_pos c) hr_pos) (by linarith)
  let gSeq : ℕ → ℝ := fun k ↦ if k = 0 then 0 else tailProb p k
  let G : ℂ → ℂ := renewalSum gSeq
  have htail_bound := tailProb_le_of_exp hα hr_pos hr_lt hc hCpos hbound
  have hRg : ENNReal.ofReal (Real.exp c / r) ≤ seriesRadius gSeq := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ le_seriesRadius_of_summable ?_
    have ht_lt : (t : ℝ) < Real.exp c / r := by
      rwa [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.exp_pos c) hr_pos)] at ht
    have hu1 : (t : ℝ) * (r * Real.exp (-c)) < 1 := by
      calc (t : ℝ) * (r * Real.exp (-c))
          = ((t : ℝ) * r) / Real.exp c := by rw [Real.exp_neg]; ring
        _ < 1 := (div_lt_one (Real.exp_pos c)).mpr ((lt_div_iff₀ hr_pos).mp ht_lt)
    refine ((summable_geometric_of_lt_one (by positivity) hu1).mul_left A).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
    split_ifs with hk
    · exact mul_nonneg hA_pos.le
        (pow_nonneg (mul_nonneg t.2 (mul_nonneg hr_pos.le (Real.exp_pos _).le)) k)
    · simp only [gSeq, hk, ↓reduceIte, abs_of_nonneg (htp_nn k)]
      calc tailProb p k * (t : ℝ) ^ k
          ≤ (A * (r * Real.exp (-c)) ^ k) * (t : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (htail_bound k) (pow_nonneg t.2 k)
        _ = A * ((t : ℝ) * (r * Real.exp (-c))) ^ k := by rw [mul_assoc, ← mul_pow]; ring_nf
  have h1_add_G : ∀ z : ℂ, ‖z‖ < Real.exp c / r →
      (1 + G z = ∑' k : ℕ, (tailProb p k : ℂ) * z ^ k) ∧
      Summable (fun k : ℕ ↦ (tailProb p k : ℂ) * z ^ k) := fun z hz ↦ by
    have hGs := summable_renewalSum_of_lt_seriesRadius ((enorm_lt_ofReal hz).trans_le hRg)
    have htp0 := tailProb_zero hp0 hp_sum hαr
    have hsum_tail : Summable fun k : ℕ ↦ (tailProb p k : ℂ) * z ^ k := by
      refine (hGs.add (summable_of_ne_finset_zero (s := {0}) (f := fun k ↦
        if k = 0 then (1 : ℂ) else 0) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; exact ite_eq_right (fun h ↦ absurd h hk))).congr
        fun k ↦ by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp [htp0]
          · simp [gSeq, hk0]
    have hsplit := hsum_tail.tsum_eq_zero_add
    rw [htp0, pow_zero, Complex.ofReal_one, mul_one] at hsplit
    have hG_eq : G z = ∑' k : ℕ, (tailProb p (k + 1) : ℂ) * z ^ (k + 1) := by
      have hG_sp := hGs.tsum_eq_zero_add; simp only [gSeq, ↓reduceIte, zero_add] at hG_sp
      exact hG_sp.trans (tsum_congr fun k ↦ by simp)
    rw [hG_eq, ← hsplit]; exact ⟨rfl, hsum_tail⟩
  have hG_norm_lt : ∀ z : ℂ, ‖z‖ < B → ‖G z‖ < 1 := fun z hz ↦ by
    let u : ℝ := r * Real.exp (-c) * ‖z‖
    have hu1 : u < 1 / (1 + A) := by
      have hB_eq : B * (r * Real.exp (-c)) = 1 / (1 + A) := by
        dsimp [B]; rw [Real.exp_neg]; field_simp
      dsimp [u]; rw [← hB_eq, mul_comm (r * Real.exp (-c))]
      exact mul_lt_mul_of_pos_right hz (by positivity)
    have hu_lt1 : u < 1 := hu1.trans ((div_lt_one (by linarith)).mpr (by linarith))
    have hgeom : Summable fun k : ℕ ↦ if k = 0 then 0 else A * u ^ k :=
      ((summable_geometric_of_lt_one (by positivity) hu_lt1).mul_left A).of_nonneg_of_le
        (fun k ↦ by split_ifs <;> positivity) fun k ↦ by split_ifs <;> [positivity; exact le_rfl]
    have hnorm_sum := summable_norm_term_of_lt_seriesRadius
      ((enorm_lt_ofReal (hz.trans hB_lt_exp)).trans_le hRg)
    have hle1 : ‖G z‖ ≤ ∑' k : ℕ, if k = 0 then 0 else A * u ^ k := by
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum (fun k ↦ ?_) hgeom)
      split_ifs with hk
      · simp
      · simp only [gSeq, hk, ↓reduceIte, norm_mul, Complex.norm_real, norm_pow,
          Real.norm_of_nonneg (htp_nn k)]
        calc tailProb p k * ‖z‖ ^ k
            ≤ (A * (r * Real.exp (-c)) ^ k) * ‖z‖ ^ k :=
              mul_le_mul_of_nonneg_right (htail_bound k) (pow_nonneg (norm_nonneg z) k)
          _ = A * u ^ k := by dsimp [u]; rw [mul_pow]; ring
    have hgeom_val : ∑' k : ℕ, (if k = 0 then 0 else A * u ^ k) = A * u / (1 - u) := by
      have hsp := hgeom.tsum_eq_zero_add; simp only [↓reduceIte, zero_add] at hsp
      have hsh : ∑' k : ℕ, (if k + 1 = 0 then 0 else A * u ^ (k + 1)) =
          ∑' k : ℕ, (A * u) * u ^ k := tsum_congr fun k ↦ by simp [pow_succ]; ring
      rw [hsp, hsh, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hu_lt1]; ring
    have hlt : A * u / (1 - u) < 1 := by
      rw [div_lt_one (sub_pos.mpr hu_lt1)]; linarith [(lt_div_iff₀' (by linarith)).mp hu1]
    exact hle1.trans_lt (hgeom_val ▸ hlt)
  have h1_add_G_ne : ∀ z : ℂ, ‖z‖ < B → 1 + G z ≠ 0 := fun z hz h0 ↦
    lt_irrefl 1 (by simpa [eq_neg_of_add_eq_zero_right h0] using hG_norm_lt z hz)
  have hG_one : 1 + G 1 = (mu : ℂ) := by
    have h1_lt : (1 : ℝ) < Real.exp c / r := by
      rw [one_lt_div hr_pos]; exact hr_lt.trans (Real.one_lt_exp_iff.mpr hc)
    obtain ⟨hsum_eq, _⟩ := h1_add_G 1 (by simpa using h1_lt)
    rw [hsum_eq]; simp only [one_pow, mul_one, ← Complex.ofReal_tsum]
    exact congrArg Complex.ofReal (htail_μ.2.trans hμ_eq)
  let F : ℂ → ℂ := fun z ↦
    renewalSum beta ((r : ℂ) * z) / (1 + G z) - ((renewalSumReal beta r / mu : ℝ) : ℂ) * z
  have hF_one : F 1 = 0 := by
    dsimp [F]; rw [mul_one, renewalSum_ofReal, hG_one, mul_one]; push_cast; rw [sub_self]
  let x : ℕ → ℝ := fun n ↦ if n = 0 then 0 else seqC n * r ^ n - renewalSumReal beta r / mu
  have hX_eq : ∀ z : ℂ, ‖z‖ < min 1 B → renewalSum x z = - dslope F 1 z := fun z hz ↦ by
    have hz1 := lt_of_lt_of_le hz (min_le_left _ _)
    have hzB := lt_of_lt_of_le hz (min_le_right _ _)
    have hzne1 : z ≠ 1 := fun h ↦ by subst h; norm_num at hz1
    have hrze : ‖(r : ℂ) * z‖ₑ < seriesRadius seqC := by
      rw [← hr_eq]; refine enorm_lt_ofReal ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact mul_lt_of_lt_one_right hr_pos hz1
    have hrzα := hrze.trans_le (seriesRadius_le_alpha hα hβ hC
      (exists_pos_beta_of_seriesRadius_ne_top hβ hC (hr_eq ▸ ENNReal.ofReal_ne_top)))
    have hC_sum : Summable fun n : ℕ ↦
        if n = 0 then (0 : ℂ) else ((seqC n * r ^ n : ℝ) : ℂ) * z ^ n :=
      (summable_renewalSum_of_lt_seriesRadius hrze).congr fun n ↦ by
        split_ifs <;> [rfl; (push_cast; rw [mul_pow]; ring)]
    have hC_val : renewalSum seqC ((r : ℂ) * z) =
        ∑' n : ℕ, (if n = 0 then (0 : ℂ) else ((seqC n * r ^ n : ℝ) : ℂ) * z ^ n) :=
      tsum_congr fun n ↦ by split_ifs <;> [rfl; (push_cast; rw [mul_pow]; ring)]
    let c0 : ℂ := ((renewalSumReal beta r / mu : ℝ) : ℂ)
    have hgeom_c0 : Summable fun n : ℕ ↦ if n = 0 then (0 : ℂ) else c0 * z ^ n :=
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left ‖c0‖).of_norm_bounded
        fun n ↦ by
          split_ifs
          · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) n)
          · simp [norm_pow]
    have hgeom_val : (∑' n : ℕ, if n = 0 then (0 : ℂ) else c0 * z ^ n) = c0 * z / (1 - z) := by
      have hsp := hgeom_c0.tsum_eq_zero_add; simp only [↓reduceIte, zero_add] at hsp
      have hsh : ∑' n : ℕ, (if n + 1 = 0 then (0 : ℂ) else c0 * z ^ (n + 1)) =
          ∑' n : ℕ, (c0 * z) * z ^ n := tsum_congr fun n ↦ by simp [pow_succ]; ring
      rw [hsp, hsh, tsum_mul_left, tsum_geometric_of_norm_lt_one hz1, div_eq_mul_inv]
    have hX_split : renewalSum x z = renewalSum seqC ((r : ℂ) * z) - c0 * z / (1 - z) := by
      rw [hC_val, ← hgeom_val, ← hC_sum.tsum_sub hgeom_c0]
      exact tsum_congr fun n ↦ by
        split_ifs with hn
        · simp
        · dsimp [x, c0]; rw [ite_eq_right (fun h ↦ absurd h hn)]; push_cast; ring
    obtain ⟨h1G, hGs_z⟩ := h1_add_G z (hzB.trans hB_lt_exp)
    have h1_α : 1 - renewalSum alpha ((r : ℂ) * z) = (1 - z) * (1 + G z) := by
      rw [show renewalSum alpha ((r : ℂ) * z) = ∑' n : ℕ, (p n : ℂ) * z ^ n from
        tsum_congr fun n ↦ by
          dsimp [p]; split_ifs <;> [simp; (push_cast; rw [mul_pow]; ring)], h1G]
      exact (one_sub_mul_one_add_G hp0 hp_sum hαr hGs_z).symm
    have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hzne1.symm
    have h1G_ne : 1 + G z ≠ 0 := h1_add_G_ne z hzB
    have hCrz : renewalSum seqC ((r : ℂ) * z) =
        renewalSum beta ((r : ℂ) * z) / ((1 - z) * (1 + G z)) := by
      rw [← h1_α, eq_div_iff (h1_α ▸ mul_ne_zero h1z_ne h1G_ne)]
      exact renewalSum_mul_one_sub_eq_of_lt_radius hC hrzα hrze
    rw [hX_split, hCrz, dslope_of_ne F hzne1, slope_def_field, hF_one, sub_zero]
    dsimp [F, c0]; field_simp [h1z_ne, h1G_ne]; ring
  have hX_ext_diff : ∀ R' : ℝ≥0, (R' : ℝ≥0∞) < min (seriesRadius beta / ENNReal.ofReal r)
      (ENNReal.ofReal B) → DifferentiableOn ℂ (fun z ↦ - dslope F 1 z) (ball 0 R') := by
    intro R' hR'
    have hR'B_real : (R' : ℝ) < B := by
      have h := lt_of_lt_of_le hR' (min_le_right _ _)
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hB_pos] at h
    have hrR'_lt := ENNReal.mul_lt_of_lt_div' (lt_of_lt_of_le hR' (min_le_left _ _))
    have hβ_an := analyticOnNhd_renewalSum (lt_of_lt_of_le zero_lt_one hβ1)
    have hG_an := analyticOnNhd_renewalSum
      (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos c) hr_pos)) hRg)
    have hβ_comp : DifferentiableOn ℂ (fun z ↦ renewalSum beta ((r : ℂ) * z)) (ball 0 R') := by
      intro z hz
      have hnorm : ‖(r : ℂ) * z‖ < r * (R' : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr_pos
      have hrz_mem : (r : ℂ) * z ∈ eball 0 (seriesRadius beta) := mem_eball_zero_iff.mpr <|
        (enorm_lt_ofReal hnorm).trans (by
          rw [ENNReal.ofReal_mul hr_pos.le, ENNReal.ofReal_coe_nnreal]; exact hrR'_lt)
      exact ((hβ_an _ hrz_mem).differentiableAt.comp z
        ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt
    have hG_diff : DifferentiableOn ℂ (fun z ↦ 1 + G z) (ball 0 R') := fun z hz ↦
      ((hG_an _ (mem_eball_zero_iff.mpr ((enorm_lt_ofReal ((mem_ball_zero_iff.mp hz).trans
        (hR'B_real.trans hB_lt_exp))).trans_le hRg))).differentiableAt.const_add
        1).differentiableWithinAt
    have hF : DifferentiableOn ℂ F (ball 0 R') :=
      (hβ_comp.div hG_diff fun z hz ↦
          h1_add_G_ne z ((mem_ball_zero_iff.mp hz).trans hR'B_real)).sub
        ((differentiableOn_const _).mul differentiableOn_id)
    suffices DifferentiableOn ℂ (dslope F 1) (ball 0 R') from this.neg
    by_cases h1 : (1 : ℝ) < R'
    · exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds
        (by simpa [mem_ball_zero_iff] using h1 : (1 : ℂ) ∈ ball 0 R'))).mpr hF
    · refine DifferentiableOn.congr ((hF.sub (differentiableOn_const (F 1))).div
        (differentiableOn_id.sub (differentiableOn_const (1 : ℂ))) fun z hz h0 ↦ by
          dsimp at h0; rw [sub_eq_zero.mp h0, mem_ball_zero_iff, norm_one] at hz; linarith)
        fun z hz ↦ ?_
      have hne : z ≠ 1 := fun h ↦ by rw [h, mem_ball_zero_iff, norm_one] at hz; linarith
      rw [dslope_of_ne F hne, slope_def_field]; rfl
  obtain ⟨R', hRR', hR'X⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR_lt
  have hR'pos : (0 : ℝ) < R' := NNReal.coe_pos.mpr
    (ENNReal.coe_pos.mp ((ENNReal.ofReal_pos.mpr hR_pos).trans hRR'))
  have hR_lt_R' : R < (R' : ℝ) := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR'pos] at hRR'
  let R'' : ℝ≥0 := ⟨(R + R') / 2, by positivity⟩
  have hR''_lt : (R'' : ℝ) < R' := by change (R + R') / 2 < R'; linarith
  have hR''_pos : 0 < R'' := NNReal.coe_pos.mp (by change 0 < (R + R') / 2; positivity)
  have hfps_cauchy :=
    ((hX_ext_diff R' hR'X).mono (closedBall_subset_ball hR''_lt)).hasFPowerSeriesOnBall hR''_pos
  have h1_le_rad : (1 : ℝ≥0∞) ≤ (renewalFMS x).radius := by
    rw [← seriesRadius_eq_fms_radius x]
    refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ le_seriesRadius_of_summable ?_
    have ht1 : (t : ℝ) < 1 := by simpa using ht
    have hrt : ENNReal.ofReal (r * (t : ℝ)) < seriesRadius seqC := by
      rw [← hr_eq, ENNReal.ofReal_lt_ofReal_iff hr_pos]; exact mul_lt_of_lt_one_right hr_pos ht1
    refine ((summable_abs_mul_pow_of_lt_seriesRadius (by positivity) hrt).add
      ((summable_geometric_of_lt_one t.2 ht1).mul_left
        |renewalSumReal beta r / mu|)).of_nonneg_of_le
      (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
    split_ifs with hn
    · exact add_nonneg le_rfl (mul_nonneg (abs_nonneg _) (pow_nonneg t.2 n))
    · dsimp [x]; rw [ite_eq_right (fun h ↦ absurd h hn)]
      calc |seqC n * r ^ n - renewalSumReal beta r / mu| * (t : ℝ) ^ n
          ≤ (|seqC n| * r ^ n + |renewalSumReal beta r / mu|) * (t : ℝ) ^ n := by
            gcongr; refine (abs_sub _ _).trans_eq ?_
            rw [abs_mul, abs_pow, abs_of_nonneg hr_pos.le]
        _ = |seqC n| * (r * (t : ℝ)) ^ n + |renewalSumReal beta r / mu| * (t : ℝ) ^ n := by
            rw [mul_pow]; ring
  have hfps_x : HasFPowerSeriesOnBall (fun z ↦ - dslope F 1 z) (renewalFMS x) 0
      (min 1 (ENNReal.ofReal B)) := by
    refine ⟨(min_le_left _ _).trans h1_le_rad, lt_min zero_lt_one (ENNReal.ofReal_pos.mpr hB_pos),
      fun {z} hz ↦ ?_⟩
    rw [zero_add]
    rw [mem_eball_zero_iff, eNorm_eq_nnNorm, lt_min_iff,
      ENNReal.ofReal_eq_coe_nnreal hB_pos.le] at hz
    have hz_norm : ‖z‖ < min 1 B := lt_min
      (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_one_iff.mp hz.1))
      (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hz.2))
    rw [← hX_eq z hz_norm]
    have hzs := (renewalFMS x).summable (mem_eball_zero_iff.mpr <| by
      rw [eNorm_eq_nnNorm]; exact hz.1.trans_le h1_le_rad)
    have hcongr : (fun n : ℕ ↦ renewalFMS x n fun _ ↦ z) =
        fun n ↦ if n = 0 then (0 : ℂ) else (x n : ℂ) * z ^ n :=
      funext fun n ↦ renewalFMS_apply x n z
    exact hcongr ▸ hzs.hasSum
  let Rnn : ℝ≥0 := ⟨R, hR_pos.le⟩
  have hRnn_lt : (Rnn : ℝ≥0∞) < (renewalFMS x).radius :=
    (ENNReal.coe_lt_coe.mpr (show Rnn < R'' from by change R < (R + R') / 2; linarith)).trans_le
      (hfps_x.exchange_radius hfps_cauchy).r_le
  obtain ⟨M, hM_pos, hM⟩ := (renewalFMS x).norm_le_div_pow_of_pos_of_lt_radius
    (show 0 < Rnn from hR_pos) hRnn_lt
  refine ⟨M, hM_pos, fun n hn ↦ ?_⟩
  have hMn := hM n
  rw [renewalFMS_norm, ite_eq_right (fun h ↦ absurd h (by omega))] at hMn
  dsimp [x] at hMn; rw [ite_eq_right (fun h ↦ absurd h (by omega))] at hMn
  have hRn : (Rnn : ℝ) = R := rfl
  rw [hRn] at hMn
  simpa [div_eq_mul_inv, zpow_neg, zpow_natCast] using hMn

/-- Asymptotic `IsBigO` formulation of `thm:renewal appendix` (`FQHS_as_MPS_Arxiv.tex`,
eq. `(2092)`). -/
theorem renewal_exp_convergence_isBigO {alpha beta seqC : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 ≤ alpha n) (hβ : ∀ n, 1 ≤ n → 0 ≤ beta n)
    (hC : IsDiscreteRenewalSeq alpha beta seqC) {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1) (hr_eq : ENNReal.ofReal r = seriesRadius seqC)
    (hβ1 : 1 ≤ seriesRadius beta) {c C : ℝ} (hc : 0 < c) (hCpos : 0 < C)
    (hbound : ∀ n, 1 ≤ n → alpha n ≤ C * Real.exp (-c * (n - 1 : ℝ)))
    {R : ℝ} (hR_pos : 0 < R)
    (hR_lt : ENNReal.ofReal R < min (seriesRadius beta / ENNReal.ofReal r)
      (ENNReal.ofReal (Real.exp c / r / (1 + C / (1 - Real.exp (-c)))))) :
    let mu := ∑' n : ℕ, if n = 0 then 0 else (n : ℝ) * alpha n * r ^ n
    (fun n : ℕ ↦ seqC n * r ^ n - renewalSumReal beta r / mu) =O[atTop]
      (fun n : ℕ ↦ R ^ (-(n : ℤ))) := by
  obtain ⟨M, -, hM⟩ :=
    renewal_exp_convergence hα hβ hC hr_pos hr_lt hr_eq hβ1 hc hCpos hbound hR_pos hR_lt
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 ≤ R ^ (-(n : ℤ)) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos]
  exact hM n hn

end ExponentialConvergence

end

end Papers.arxiv_2601_12165
