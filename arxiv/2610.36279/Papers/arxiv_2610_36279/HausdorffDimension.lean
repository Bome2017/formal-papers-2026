module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Kewarth, "Boundary and Interior of
   Root Sets of Power Series", arXiv:2610.36279v1, https://arxiv.org/abs/2610.36279v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2610_36279.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find

/-!
# Hausdorff Measure, Dimension, and Open Set Condition

This module formalizes the Hausdorff measure, Hausdorff dimension, and Open Set Condition
results for the attractor sets $A_{\lambda, M}$ associated to nonreal points $\lambda$ in the
disk $\|\lambda\| \le (M + 1)^{-1/2}$ under uniform polynomial separation bounds, proved under
standard Lean axioms:
1. **Similarity exponent**: $s(\lambda) = \log(M + 1) / (-\log \|\lambda\|)$
   (`similarityExponent`) and the scaling identity $\|\lambda\|^{s(\lambda)} = (M + 1)^{-1}$
   (`rpow_similarityExponent_eq`).
2. **Uniform polynomial lower bound for leading coefficient $d \ge 2$**: for $M \ge 2$, nonreal
   $\lambda$ with $\|\lambda\| \le (M + 1)^{-1/2}$, and $d \in E_M$ with $d \ge 2$, any
   polynomial $P(z) = d + \sum_{j=1}^N p_j z^j$ with $p_j \in E_M$ satisfies $|P(\lambda)| \ge a$
   for a uniform constant $a > 0$ (`exists_pos_le_norm_eval_coeffPoly_of_two_le`).
3. **Hausdorff measure, Hausdorff dimension, and Open Set Condition**: when polynomials
   $P(z) = 1 + \sum_{j=1}^N p_j z^j$ ($p_j \in E_M$) satisfy $|P(\lambda)| \ge c \|\lambda\|^{N+1}$,
   the attractor $A_{\lambda, M}$ satisfies $0 < \mathcal{H}^{s(\lambda)}(A_{\lambda, M}) < \infty$
   and $\dim_H(A_{\lambda, M}) = s(\lambda)$, and the affine iterated function system
   $\{f_{s, \lambda}\}_{s \in T_M}$ satisfies the Open Set Condition via Schief's neighbor-count
   argument (`hausdorffMeasure_and_dimH_and_osc_of_poly_lower_bound`).

## Main declarations

- `similarityExponent`, `similarityExponent_def`, `similarityExponent_pos`,
  `rpow_similarityExponent_eq`
- `exists_pos_le_norm_eval_coeffPoly_of_two_le`
- `hausdorffMeasure_and_dimH_and_osc_of_poly_lower_bound`

## Source correspondence

- `Interiorpts.tex` (Section 5, similarity exponent): `similarityExponent`,
  `similarityExponent_pos`, `rpow_similarityExponent_eq`.
- `Interiorpts.tex` (Section 5, uniform bound for $d \ge 2$):
  `exists_pos_le_norm_eval_coeffPoly_of_two_le`.
- `Interiorpts.tex` (Section 5, Hausdorff measure, dimension, and Open Set Condition):
  `hausdorffMeasure_and_dimH_and_osc_of_poly_lower_bound`.
-/

public section

namespace Papers.arxiv_2610_36279

section SimilarityExponent

/-- The similarity exponent $s(\lambda) = \frac{\log(M + 1)}{-\log \|\lambda\|}$. -/
noncomputable def similarityExponent (M : ℕ) (lam : ℂ) : ℝ :=
  Real.log ((M : ℝ) + 1) / (-Real.log ‖lam‖)

/-- Definitional equality for `similarityExponent`. -/
lemma similarityExponent_def :
    similarityExponent =
      fun (M : ℕ) (lam : ℂ) ↦ Real.log ((M : ℝ) + 1) / (-Real.log ‖lam‖) := by
  ext M lam; dsimp [similarityExponent]

/-- Pointwise evaluation of `similarityExponent`. -/
@[simp, grind =]
lemma similarityExponent_apply (M : ℕ) (lam : ℂ) :
    similarityExponent M lam = Real.log ((M : ℝ) + 1) / (-Real.log ‖lam‖) := by
  dsimp [similarityExponent]

/-- Positivity of $s(\lambda)$ when $1 \le M$ and $0 < \|\lambda\| < 1$. -/
theorem similarityExponent_pos {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    0 < similarityExponent M lam := by
  rw [similarityExponent_apply]
  have hM1 : (1 : ℝ) < (M : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  exact div_pos (Real.log_pos hM1) (neg_pos.mpr (Real.log_neg hlam0 hlam1))

/-- Fundamental similarity scaling identity $\|\lambda\|^{s(\lambda)} = (M + 1)^{-1}$ for
$0 < \|\lambda\| < 1$. -/
theorem rpow_similarityExponent_eq {M : ℕ} {lam : ℂ}
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    ‖lam‖ ^ similarityExponent M lam = ((M : ℝ) + 1)⁻¹ := by
  rw [similarityExponent_apply, Real.rpow_def_of_pos hlam0]
  have hlog_ne : Real.log ‖lam‖ ≠ 0 := (Real.log_neg hlam0 hlam1).ne
  have hexp : Real.log ‖lam‖ * (Real.log ((M : ℝ) + 1) / (-Real.log ‖lam‖)) =
      -Real.log ((M : ℝ) + 1) := by
    field_simp [hlog_ne]
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]

private lemma pow_mul_rpow_similarityExponent_eq {M : ℕ} {lam : ℂ}
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) (hs : 0 < similarityExponent M lam)
    (n : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ((M : ℝ) + 1) ^ n * (‖lam‖ ^ n * D) ^ similarityExponent M lam =
      D ^ similarityExponent M lam := by
  rcases eq_or_lt_of_le hD with rfl | hDpos
  · rw [mul_zero, Real.zero_rpow hs.ne', mul_zero]
  · rw [Real.mul_rpow (by positivity) hD, ← Real.rpow_natCast ‖lam‖ n,
      ← Real.rpow_mul (norm_nonneg lam), mul_comm (n : ℝ),
      Real.rpow_mul (norm_nonneg lam), Real.rpow_natCast,
      rpow_similarityExponent_eq hlam0 hlam1, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]

end SimilarityExponent

section LeadingCoeffAtLeastTwo

open Filter
open scoped Topology

private lemma evalSeries_ne_zero_of_two_le {M : ℕ} (hM : 2 ≤ M) {lam : ℂ}
    (hlam_im : lam.im ≠ 0) (hlam_le : ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1))
    {q : ℕ → ℤ} (hq0_ge : 2 ≤ q 0) (hq : ∀ j, 1 ≤ j → q j ∈ coeffE M) :
    evalSeries q lam ≠ 0 := by
  intro hroot
  have hlam0 : lam ≠ 0 := by rintro rfl; simp at hlam_im
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1_ge3 : (3 : ℝ) ≤ (M : ℝ) + 1 := by linarith
  let R : ℝ := 1 / Real.sqrt 2
  have hR_pos : 0 < R := by positivity
  have hR2 : R ^ 2 = 1 / 2 := by
    dsimp [R]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hR_lt1 : R < 1 := by
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [R]; exact div_lt_one (by positivity) |>.mpr hsqrt2
  have hlam_lt_R : ‖lam‖ < R := by
    have hsqrt_lt : Real.sqrt 2 < Real.sqrt ((M : ℝ) + 1) :=
      Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    exact hlam_le.trans_lt (div_lt_div_of_pos_left zero_lt_one (by positivity) hsqrt_lt)
  have hlam_ball : lam ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hlam_lt_R.trans hR_lt1
  have hq0_ne : q 0 ≠ 0 := by omega
  obtain ⟨C, hqC⟩ := exists_bound_of_one_le_mem_coeffE hq
  have hf_an : AnalyticOnNhd ℂ (evalSeries q) (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_evalSeries hqC
  have hne_top : analyticOrderAt (evalSeries q) lam ≠ ⊤ := by
    refine hf_an.analyticOrderAt_ne_top_of_isPreconnected
      (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hlam_ball ?_
    have hf0 : evalSeries q 0 ≠ 0 := by simp [evalSeries_zero, hq0_ne]
    rw [(hf_an 0 (Metric.mem_ball_self zero_lt_one)).analyticOrderAt_eq_zero.mpr hf0]
    exact ENat.zero_ne_top
  set m := analyticOrderNatAt (evalSeries q) lam
  have hm_ge1 : 1 ≤ m := by
    by_contra! hm0
    have hm_eq : m = 0 := by omega
    have h0 : analyticOrderAt (evalSeries q) lam = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hne_top]; exact congrArg Nat.cast hm_eq
    exact ((hf_an lam hlam_ball).analyticOrderAt_eq_zero.mp h0) hroot
  have hjp := jensen_parseval_evalSeries_bound hq0_ne hq hlam0 hlam_im hlam_lt_R hR_lt1
  rw [hR2] at hjp
  have hlam_sq_le : ‖lam‖ ^ 2 ≤ 1 / ((M : ℝ) + 1) := by
    calc ‖lam‖ ^ 2 ≤ (1 / Real.sqrt ((M : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2
      _ = 1 / ((M : ℝ) + 1) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hratio_sq : ((M : ℝ) + 1) / 2 ≤ (R / ‖lam‖) ^ 2 := by
    rw [div_pow, hR2]
    calc ((M : ℝ) + 1) / 2 = (1 / 2) / (1 / ((M : ℝ) + 1)) := by
          field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ (1 / 2) / ‖lam‖ ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hlam_pos) hlam_sq_le
  have hratio_ge1 : (1 : ℝ) ≤ R / ‖lam‖ := (one_le_div hlam_pos).mpr hlam_lt_R.le
  have hlhs : ((M : ℝ) + 1) ^ 2 / 4 ≤ (R / ‖lam‖) ^ (4 * m) := by
    calc ((M : ℝ) + 1) ^ 2 / 4 = (((M : ℝ) + 1) / 2) ^ 2 := by ring
      _ ≤ ((R / ‖lam‖) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hratio_sq 2
      _ = (R / ‖lam‖) ^ 4 := by ring
      _ ≤ (R / ‖lam‖) ^ (4 * m) := pow_le_pow_right₀ hratio_ge1 (by omega)
  have hq0_sq : (4 : ℝ) ≤ (q 0 : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (q 0 : ℝ) := by exact_mod_cast hq0_ge
    nlinarith
  have hrhs : 1 + (M : ℝ) ^ 2 * (1 / 2) / ((q 0 : ℝ) ^ 2 * (1 - 1 / 2)) ≤
      1 + (M : ℝ) ^ 2 / 4 := by
    have hsimp : (M : ℝ) ^ 2 * (1 / 2) / ((q 0 : ℝ) ^ 2 * (1 - 1 / 2)) =
        (M : ℝ) ^ 2 / (q 0 : ℝ) ^ 2 := by ring
    rw [hsimp]
    gcongr
  have hquad : ((M : ℝ) + 1) ^ 2 / 4 ≤ 1 + (M : ℝ) ^ 2 / 4 := hlhs.trans (hjp.trans hrhs)
  linarith

/-- Uniform lower bound for polynomials $P(z) = d + \sum_{j=1}^N p_j z^j$ with $M \ge 2$,
$d, p_j \in E_M$, $d \ge 2$, and nonreal $\lambda$ satisfying $\|\lambda\| \le (M + 1)^{-1/2}$. -/
theorem exists_pos_le_norm_eval_coeffPoly_of_two_le {M : ℕ} (hM : 2 ≤ M) {lam : ℂ}
    (hlam_im : lam.im ≠ 0) (hlam_le : ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1)) :
    ∃ a > 0, ∀ N : ℕ, ∀ p : ℕ → ℤ, 2 ≤ p 0 → p 0 ∈ coeffE M →
      (∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) →
      a ≤ ‖Polynomial.eval lam (coeffPoly N p)‖ := by
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlam_lt1 : ‖lam‖ < 1 := by
    have h1 : (1 : ℝ) < Real.sqrt ((M : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    exact hlam_le.trans_lt ((div_lt_one (by positivity)).mpr h1)
  have hlam_ball : lam ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hlam_lt1
  by_contra! hnot
  have hseq : ∀ n : ℕ, ∃ (N : ℕ) (p : ℕ → ℤ),
      2 ≤ p 0 ∧ (∀ j, p j ∈ coeffE M) ∧
      evalSeries p lam = Polynomial.eval lam (coeffPoly N p) ∧
      ‖Polynomial.eval lam (coeffPoly N p)‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨N, p₀, hp0_ge, hp0_mem, hp_mem, hlt⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    let p : ℕ → ℤ := fun j ↦ if j ≤ N then p₀ j else 0
    refine ⟨N, p, by simpa [p] using hp0_ge, fun j ↦ ?_, ?_, ?_⟩
    · by_cases hj0 : j = 0
      · subst hj0; simpa [p] using hp0_mem
      · by_cases hjN : j ≤ N
        · simpa [p, hjN] using hp_mem j (by omega) hjN
        · simp [p, hjN]
    · rw [evalSeries_def, eval_coeffPoly_eq]
      refine (tsum_eq_sum fun j hj ↦ ?_).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
      · have hjN : ¬ j ≤ N := by
          have := Finset.mem_range.not.mp hj; omega
        simp [p, hjN]
      · have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [p, hjN]
    · convert hlt using 2
      simp only [eval_coeffPoly_eq]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [p, hjN]
  choose N p hp0_ge hp_mem heval_eq hlt using hseq
  obtain ⟨q, hq_mem, φ, hφ_mono, hφ_ev⟩ := exists_subseq_eq_of_mem_coeffE hp_mem
  have hq0_ge : 2 ≤ q 0 := by
    obtain ⟨k, hk⟩ := (hφ_ev 0).exists
    rw [← hk]; exact hp0_ge (φ k)
  have htend_q := tendsto_evalSeries_of_tendsto_coeff
    (fun n j _ ↦ hp_mem (φ n) j) (fun j _ ↦ hq_mem j) hφ_ev hlam_ball tendsto_const_nhds
  have htend_zero : Tendsto (fun k : ℕ ↦ evalSeries (p (φ k)) lam) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero, heval_eq (φ k)]
    have hk_le : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
    exact (hlt (φ k)).le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  exact evalSeries_ne_zero_of_two_le hM hlam_im hlam_le hq0_ge (fun j _ ↦ hq_mem j)
    (tendsto_nhds_unique htend_q htend_zero)

end LeadingCoeffAtLeastTwo

section WordOperationsAndCylinders

open Set MeasureTheory
open scoped ENNReal NNReal

private lemma sum_range_eq_add_sub {α : Type*} [AddCommMonoid α] {m n : ℕ} (hmn : m ≤ n)
    (f : ℕ → α) :
    ∑ j ∈ Finset.range n, f j =
      ∑ j ∈ Finset.range m, f j + ∑ j ∈ Finset.range (n - m), f (m + j) := by
  conv_lhs => rw [show n = m + (n - m) by omega]
  rw [Finset.sum_range_add]

private def wordCons {M n : ℕ} (s : Fin (M + 1)) (u : Fin n → Fin (M + 1)) :
    Fin (n + 1) → Fin (M + 1) :=
  fun i ↦ if hi : i.1 = 0 then s else u ⟨i.1 - 1, by omega⟩

@[simp]
private lemma wordCons_zero {M n : ℕ} (s : Fin (M + 1)) (u : Fin n → Fin (M + 1)) :
    wordCons s u 0 = s := rfl

@[simp]
private lemma wordCons_succ {M n : ℕ} (s : Fin (M + 1)) (u : Fin n → Fin (M + 1)) (j : Fin n) :
    wordCons s u ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = u j := rfl

private lemma wordCons_injective_right {M n : ℕ} (s : Fin (M + 1)) :
    Function.Injective (wordCons s : (Fin n → Fin (M + 1)) → _) := by
  intro u v huv
  refine funext fun j ↦ ?_
  have h := congr_fun huv ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  simpa using h

private def wordAppend {M n k : ℕ} (u : Fin n → Fin (M + 1)) (v : Fin k → Fin (M + 1)) :
    Fin (n + k) → Fin (M + 1) :=
  fun i ↦ if hi : i.1 < n then u ⟨i.1, hi⟩ else v ⟨i.1 - n, by omega⟩

private lemma wordAppend_left {M n k : ℕ} (u : Fin n → Fin (M + 1)) (v : Fin k → Fin (M + 1))
    (j : Fin n) : wordAppend u v ⟨j.1, Nat.lt_add_right k j.2⟩ = u j := by
  simp [wordAppend, j.2]

private lemma wordAppend_right {M n k : ℕ} (u : Fin n → Fin (M + 1)) (v : Fin k → Fin (M + 1))
    (j : Fin k) : wordAppend u v ⟨n + j.1, Nat.add_lt_add_left j.2 n⟩ = v j := by
  simp [wordAppend]

private lemma wordAppend_injective_right {M n k : ℕ} (u : Fin n → Fin (M + 1)) :
    Function.Injective (wordAppend u : (Fin k → Fin (M + 1)) → _) := by
  intro v₁ v₂ huv
  refine funext fun j ↦ ?_
  have h := congr_fun huv ⟨n + j.1, Nat.add_lt_add_left j.2 n⟩
  simpa [wordAppend_right] using h

private lemma wordCons_wordAppend {M n k : ℕ} (s : Fin (M + 1))
    (u : Fin n → Fin (M + 1)) (v : Fin k → Fin (M + 1)) (i : Fin (n + k + 1)) :
    wordCons s (wordAppend u v) i =
      wordAppend (wordCons s u) v ⟨i.1, by omega⟩ := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => simp [wordCons, wordAppend]
  | succ m =>
      by_cases hm : m < n
      · simp [wordCons, wordAppend, hm]
      · have hm' : ¬ (m + 1 < n + 1) := by omega
        simp only [wordCons, wordAppend, Nat.succ_ne_zero, ↓reduceDIte, hm, hm',
          Nat.add_sub_cancel]
        congr 1; ext; dsimp; omega

private def wordPrefix {M : ℕ} (m n : ℕ) (hmn : m ≤ n) (u : Fin n → Fin (M + 1)) :
    Fin m → Fin (M + 1) :=
  fun j ↦ u ⟨j.1, Nat.lt_of_lt_of_le j.2 hmn⟩

private def wordSuffix {M : ℕ} (m n : ℕ) (hmn : m ≤ n) (u : Fin n → Fin (M + 1)) :
    Fin (n - m) → Fin (M + 1) :=
  fun j ↦ u ⟨m + j.1, by omega⟩

private lemma wordAppend_wordPrefix_wordSuffix {M m n : ℕ} (hmn : m ≤ n)
    (u : Fin n → Fin (M + 1)) (i : Fin n) :
    wordAppend (wordPrefix m n hmn u) (wordSuffix m n hmn u) ⟨i.1, by omega⟩ = u i := by
  dsimp only [wordAppend, wordPrefix, wordSuffix]
  split_ifs with hi
  · rfl
  · congr 1; ext; dsimp; omega

private noncomputable def wordEval {M n : ℕ} (lam : ℂ) (u : Fin n → Fin (M + 1)) : ℂ :=
  ∑ j : Fin n, ((u j : ℕ) : ℂ) * lam ^ (j : ℕ)

private lemma wordEval_eq_sum_range {M n : ℕ} (lam : ℂ) (u : Fin n → Fin (M + 1)) :
    wordEval lam u =
      ∑ j ∈ Finset.range n,
        (if hj : j < n then ((u ⟨j, hj⟩ : ℕ) : ℂ) else 0) * lam ^ j := by
  rw [wordEval]
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.1) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr i.2
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    exact ⟨⟨j, hjn⟩, Finset.mem_univ _, rfl⟩
  · intro i _; simp [i.2]

private lemma wordEval_wordAppend {M n k : ℕ} (lam : ℂ)
    (u : Fin n → Fin (M + 1)) (v : Fin k → Fin (M + 1)) :
    wordEval lam (wordAppend u v) = wordEval lam u + lam ^ n * wordEval lam v := by
  simp only [wordEval_eq_sum_range, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hjnk : j < n + k := by omega
    simp [wordAppend, hjn, hjnk]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hnjk : n + j < n + k := by omega
    have hnnot : ¬ (n + j < n) := by omega
    simp only [hnjk, ↓reduceDIte, wordAppend, hnnot, hjk, Nat.add_sub_cancel_left, pow_add]
    ring

private lemma wordEval_eq_wordPrefix_add_wordSuffix {M m n : ℕ} (hmn : m ≤ n)
    (lam : ℂ) (u : Fin n → Fin (M + 1)) :
    wordEval lam u =
      wordEval lam (wordPrefix m n hmn u) + lam ^ m * wordEval lam (wordSuffix m n hmn u) := by
  simp only [wordEval_eq_sum_range]
  rw [sum_range_eq_add_sub hmn, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hjn : j < n := by omega
    simp [wordPrefix, hjm, hjn]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjnm : j < n - m := Finset.mem_range.mp hj
    have hmjn : m + j < n := by omega
    simp only [hmjn, ↓reduceDIte, wordSuffix, hjnm, pow_add]
    ring

private noncomputable def ifsWord {M : ℕ} (lam : ℂ) :
    ∀ {n : ℕ}, (Fin n → Fin (M + 1)) → ℂ → ℂ
  | 0, _, z => z
  | _ + 1, u, z => ifsMap lam (u ⟨0, Nat.succ_pos _⟩)
      (ifsWord lam (fun j ↦ u ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) z)

private lemma ifsWord_eq_wordEval_add {M n : ℕ} (lam : ℂ) (u : Fin n → Fin (M + 1)) (z : ℂ) :
    ifsWord lam u z = wordEval lam u + lam ^ n * z := by
  induction n with
  | zero => simp [ifsWord, wordEval]
  | succ m ih =>
      simp only [ifsWord, ifsMap_apply, ih]
      change lam * ((∑ j : Fin m, ((u ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : ℕ) : ℂ) * lam ^ (j : ℕ)) +
          lam ^ m * z) + ((u ⟨0, Nat.succ_pos m⟩ : ℕ) : ℂ) =
        (∑ j : Fin (m + 1), ((u j : ℕ) : ℂ) * lam ^ (j : ℕ)) + lam ^ (m + 1) * z
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.zero_eta, pow_zero, mul_one, Fin.val_succ, pow_succ']
      have hsum : ∑ x : Fin m, ((u x.succ : ℕ) : ℂ) * (lam * lam ^ (x : ℕ)) =
          lam * ∑ j : Fin m, ((u ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : ℕ) : ℂ) * lam ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ lam _
      rw [hsum, mul_add, add_comm (lam * _ + _), add_assoc, mul_assoc]

private lemma ifsWord_wordCons {M n : ℕ} (lam : ℂ) (s : Fin (M + 1))
    (u : Fin n → Fin (M + 1)) (z : ℂ) :
    ifsWord lam (wordCons s u) z = ifsMap lam s (ifsWord lam u z) := by
  simp only [ifsWord, Fin.zero_eta, wordCons_zero, wordCons_succ]

private lemma ifsWord_wordAppend {M n k : ℕ} (lam : ℂ)
    (u : Fin n → Fin (M + 1)) (v : Fin k → Fin (M + 1)) (z : ℂ) :
    ifsWord lam (wordAppend u v) z = ifsWord lam u (ifsWord lam v z) := by
  simp only [ifsWord_eq_wordEval_add, wordEval_wordAppend, pow_add]
  ring

private lemma ifsWord_wordCons_wordAppend {M n k : ℕ} (lam : ℂ) (s : Fin (M + 1))
    (u : Fin n → Fin (M + 1)) (v : Fin k → Fin (M + 1)) (z : ℂ) :
    ifsWord lam (wordCons s (wordAppend u v)) z =
      ifsWord lam (wordAppend (wordCons s u) v) z := by
  rw [ifsWord_wordCons, ifsWord_wordAppend, ifsWord_wordAppend, ifsWord_wordCons]

private lemma ifsWord_eq_wordPrefix_wordSuffix {M m n : ℕ} (hmn : m ≤ n)
    (lam : ℂ) (u : Fin n → Fin (M + 1)) (z : ℂ) :
    ifsWord lam u z =
      ifsWord lam (wordPrefix m n hmn u) (ifsWord lam (wordSuffix m n hmn u) z) := by
  simp only [ifsWord_eq_wordEval_add, wordEval_eq_wordPrefix_add_wordSuffix hmn]
  have hpow : lam ^ n = lam ^ m * lam ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [hpow]
  ring

private lemma dist_ifsWord {M n : ℕ} (lam : ℂ) (u : Fin n → Fin (M + 1)) (x y : ℂ) :
    dist (ifsWord lam u x) (ifsWord lam u y) = ‖lam‖ ^ n * dist x y := by
  simp only [ifsWord_eq_wordEval_add, Complex.dist_eq]
  rw [show wordEval lam u + lam ^ n * x - (wordEval lam u + lam ^ n * y) =
      lam ^ n * (x - y) by ring, norm_mul, norm_pow]

private lemma iUnion_ifsWord_attractorSet {M n : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1) :
    (⋃ u : Fin n → Fin (M + 1), ifsWord lam u '' attractorSet M lam) = attractorSet M lam := by
  induction n with
  | zero =>
      ext z
      simp only [ifsWord, Set.mem_iUnion, Set.mem_image, exists_eq_right]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨Fin.elim0, hz⟩⟩
  | succ m ih =>
      conv_rhs => rw [← attractorSet_eq_iUnion hlam, ← ih]
      ext z
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨u, x, hx, rfl⟩
        refine ⟨u ⟨0, Nat.succ_pos m⟩,
          ifsWord lam (fun j ↦ u ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) x,
          ⟨fun j ↦ u ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, x, hx, rfl⟩, rfl⟩
      · rintro ⟨s, _, ⟨u', x, hx, rfl⟩, rfl⟩
        refine ⟨wordCons s u', x, hx, ?_⟩
        rw [ifsWord_wordCons]

private lemma ifsWord_mem_attractorSet {M n : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1)
    (u : Fin n → Fin (M + 1)) {z : ℂ} (hz : z ∈ attractorSet M lam) :
    ifsWord lam u z ∈ attractorSet M lam := by
  rw [← iUnion_ifsWord_attractorSet (n := n) hlam]
  exact Set.mem_iUnion.mpr ⟨u, Set.mem_image_of_mem _ hz⟩

private lemma wordEval_mem_attractorSet {M n : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1)
    (u : Fin n → Fin (M + 1)) : wordEval lam u ∈ attractorSet M lam := by
  have h0 := ifsWord_mem_attractorSet hlam u (zero_mem_attractorSet M lam)
  rw [ifsWord_eq_wordEval_add, mul_zero, add_zero] at h0
  exact h0

private noncomputable def cylThick {M n : ℕ} (lam : ℂ) (ε : ℝ) (u : Fin n → Fin (M + 1)) :
    Set ℂ :=
  ifsWord lam u '' Metric.thickening ε (attractorSet M lam)

private lemma isOpen_cylThick {M n : ℕ} {lam : ℂ} (hlam0 : lam ≠ 0) (ε : ℝ)
    (u : Fin n → Fin (M + 1)) : IsOpen (cylThick lam ε u) := by
  have hpow_ne : lam ^ n ≠ 0 := pow_ne_zero n hlam0
  let e : ℂ ≃ₜ ℂ :=
    { toFun := ifsWord lam u
      invFun := fun w ↦ (lam ^ n)⁻¹ * (w - wordEval lam u)
      left_inv := fun x ↦ by
        simp only [ifsWord_eq_wordEval_add, add_sub_cancel_left]
        rw [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
      right_inv := fun w ↦ by
        simp only [ifsWord_eq_wordEval_add, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
        ring
      continuous_toFun := by
        have hfun : (ifsWord lam u : ℂ → ℂ) = fun x ↦ wordEval lam u + lam ^ n * x :=
          funext fun x ↦ ifsWord_eq_wordEval_add lam u x
        rw [hfun]
        fun_prop
      continuous_invFun := by fun_prop }
  have heq : cylThick lam ε u = e '' Metric.thickening ε (attractorSet M lam) := rfl
  rw [heq, e.isOpen_image]
  exact Metric.isOpen_thickening

private lemma cylThick_nonempty {M n : ℕ} (lam : ℂ) {ε : ℝ} (hε : 0 < ε)
    (u : Fin n → Fin (M + 1)) : (cylThick lam ε u).Nonempty :=
  ⟨ifsWord lam u 0, Set.mem_image_of_mem _
    (Metric.self_subset_thickening hε _ (zero_mem_attractorSet M lam))⟩

private lemma ifsMap_image_cylThick {M n : ℕ} (lam : ℂ) (ε : ℝ)
    (s : Fin (M + 1)) (u : Fin n → Fin (M + 1)) :
    ifsMap lam s '' cylThick lam ε u = cylThick lam ε (wordCons s u) := by
  ext z
  simp only [cylThick, Set.mem_image, ifsWord_wordCons]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨ifsWord lam u x, ⟨x, hx, rfl⟩, rfl⟩

private lemma cylThick_wordCons_wordAppend {M n k : ℕ} (lam : ℂ) (ε : ℝ)
    (s : Fin (M + 1)) (u : Fin n → Fin (M + 1)) (v : Fin k → Fin (M + 1)) :
    cylThick lam ε (wordCons s (wordAppend u v)) =
      cylThick lam ε (wordAppend (wordCons s u) v) := by
  ext z
  simp only [cylThick, Set.mem_image]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [ifsWord_wordCons_wordAppend]

private lemma cylThick_wordPrefix_subset {M m n : ℕ} (hmn : m ≤ n) {lam : ℂ} (hlam : ‖lam‖ < 1)
    (ε : ℝ) (u : Fin n → Fin (M + 1)) :
    cylThick lam ε u ⊆ cylThick lam ε (wordPrefix m n hmn u) := by
  rintro _ ⟨x, hx, rfl⟩
  dsimp only [cylThick]
  rw [ifsWord_eq_wordPrefix_wordSuffix hmn]
  refine Set.mem_image_of_mem _ ?_
  obtain ⟨a, haA, hxa⟩ := Metric.mem_thickening_iff.mp hx
  rw [Metric.mem_thickening_iff]
  refine ⟨ifsWord lam (wordSuffix m n hmn u) a, ifsWord_mem_attractorSet hlam _ haA, ?_⟩
  rw [dist_ifsWord]
  exact (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (norm_nonneg lam) hlam.le)).trans_lt hxa

private lemma cylThick_wordAppend_subset_thickening {M n : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1)
    (ε : ℝ) (u : Fin n → Fin (M + 1)) :
    cylThick lam ε u ⊆ Metric.thickening ε (attractorSet M lam) := by
  have h := cylThick_wordPrefix_subset (Nat.zero_le n) hlam ε u
  simpa [cylThick, ifsWord] using h

private lemma wordEval_separation {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam_im : lam.im ≠ 0) (hlam_le : ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1))
    {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ N : ℕ, ∀ p : ℕ → ℤ, p 0 = 1 →
      (∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) →
      c * ‖lam‖ ^ (N + 1) ≤ ‖Polynomial.eval lam (coeffPoly N p)‖) :
    ∃ C > 0, ∀ n : ℕ, ∀ u v : Fin n → Fin (M + 1), u ≠ v →
      C * ‖lam‖ ^ n ≤ ‖wordEval lam u - wordEval lam v‖ := by
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlam_lt1 : ‖lam‖ < 1 := by
    have h1 : (1 : ℝ) < Real.sqrt ((M : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    exact hlam_le.trans_lt ((div_lt_one (by positivity)).mpr h1)
  obtain ⟨C, hC_pos, hC_c, hC_two⟩ :
      ∃ C > 0, C ≤ c ∧
        (2 ≤ M → ∀ N : ℕ, ∀ p : ℕ → ℤ, 2 ≤ p 0 → p 0 ∈ coeffE M →
          (∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) →
          C ≤ ‖Polynomial.eval lam (coeffPoly N p)‖) := by
    by_cases hM2 : 2 ≤ M
    · obtain ⟨a, ha_pos, ha⟩ :=
        exists_pos_le_norm_eval_coeffPoly_of_two_le hM2 hlam_im hlam_le
      exact ⟨min c a, lt_min hc_pos ha_pos, min_le_left c a, fun _ N p hp0 hp0m hp ↦
        (min_le_right c a).trans (ha N p hp0 hp0m hp)⟩
    · exact ⟨c, hc_pos, le_rfl, fun h2 ↦ by omega⟩
  refine ⟨C, hC_pos, fun n u v huv ↦ ?_⟩
  suffices hord : ∀ a b : Fin n → Fin (M + 1),
      (∃ k : Fin n, (∀ j : Fin n, j < k → a j = b j) ∧ (b k : ℕ) < (a k : ℕ)) →
      C * ‖lam‖ ^ n ≤ ‖wordEval lam a - wordEval lam b‖ by
    have hex : ∃ i : Fin n, u i ≠ v i := by
      by_contra! hall; exact huv (funext hall)
    classical
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ u i ≠ v i)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let k : Fin n := S.min' hSne
    have hk_ne : u k ≠ v k := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    have hk_min : ∀ j : Fin n, j < k → u j = v j := by
      intro j hj
      by_contra hne
      exact not_lt_of_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) hj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_ne) with hlt | hgt
    · rw [norm_sub_rev]
      exact hord v u ⟨k, fun j hj ↦ (hk_min j hj).symm, hlt⟩
    · exact hord u v ⟨k, hk_min, hgt⟩
  intro a b ⟨k, hk_eq, hk_lt⟩
  let N : ℕ := n - 1 - k.1
  let p : ℕ → ℤ := fun j ↦
    if hj : k.1 + j < n then
      ((a ⟨k.1 + j, hj⟩ : ℕ) : ℤ) - ((b ⟨k.1 + j, hj⟩ : ℕ) : ℤ)
    else 0
  have hp0_ge1 : 1 ≤ p 0 := by
    simp only [p, Nat.add_zero, Fin.eta]
    split_ifs with hk0
    · omega
    · exact absurd k.2 hk0
  have hp_mem : ∀ j, j ≤ N → p j ∈ coeffE M := by
    intro j hj
    have hkj : k.1 + j < n := by omega
    simp only [p, hkj, ↓reduceDIte, mem_coeffE_iff]
    have ha_le : (a ⟨k.1 + j, hkj⟩ : ℕ) ≤ M := Nat.lt_succ_iff.mp (a ⟨k.1 + j, hkj⟩).2
    have hb_le : (b ⟨k.1 + j, hkj⟩ : ℕ) ≤ M := Nat.lt_succ_iff.mp (b ⟨k.1 + j, hkj⟩).2
    omega
  have hfactor : wordEval lam a - wordEval lam b =
      lam ^ k.1 * Polynomial.eval lam (coeffPoly N p) := by
    simp only [wordEval, eval_coeffPoly_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsplit : ∑ i : Fin n, (((a i : ℕ) : ℂ) - ((b i : ℕ) : ℂ)) * lam ^ (i : ℕ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.1 ≤ i.1),
          (((a i : ℕ) : ℂ) - ((b i : ℕ) : ℂ)) * lam ^ (i : ℕ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ k.1 ≤ i.1)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ k.1 ≤ i.1),
          (((a i : ℕ) : ℂ) - ((b i : ℕ) : ℂ)) * lam ^ (i : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : i < k := by
          have := (Finset.mem_filter.mp hi).2; exact Fin.lt_def.mpr (by omega)
        simp [hk_eq i hik]
      rw [hzero, add_zero]
    have hsplit' :
        ∑ x : Fin n, (((a x : ℕ) : ℂ) * lam ^ (x : ℕ) - ((b x : ℕ) : ℂ) * lam ^ (x : ℕ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.1 ≤ i.1),
          (((a i : ℕ) : ℂ) - ((b i : ℕ) : ℂ)) * lam ^ (i : ℕ) := by
      simpa only [sub_mul] using hsplit
    rw [hsplit']
    symm
    refine Finset.sum_bij
      (fun (j : ℕ) hj ↦
        (⟨k.1 + j, by
          have hjN : j < (n - 1 - k.1) + 1 := Finset.mem_range.mp hj
          omega⟩ : Fin n))
      ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right k.1 j⟩
    · intro j₁ _ j₂ _ h; exact Nat.add_left_cancel (Fin.ext_iff.mp h)
    · intro i hi
      have hik : k.1 ≤ i.1 := (Finset.mem_filter.mp hi).2
      refine ⟨i.1 - k.1, Finset.mem_range.mpr (by omega), ?_⟩
      ext; dsimp; omega
    · intro j hj
      have hjN : j < (n - 1 - k.1) + 1 := Finset.mem_range.mp hj
      have hkj : k.1 + j < n := by omega
      simp only [p, hkj, ↓reduceDIte, Int.cast_sub, Int.cast_natCast, pow_add]
      ring
  rw [hfactor, norm_mul, norm_pow]
  by_cases hp0_one : p 0 = 1
  · have hbound := hc N p hp0_one fun j _ hj ↦ hp_mem j hj
    calc C * ‖lam‖ ^ n ≤ c * ‖lam‖ ^ (k.1 + (N + 1)) := by
          rw [show k.1 + (N + 1) = n by omega]; gcongr
      _ = ‖lam‖ ^ k.1 * (c * ‖lam‖ ^ (N + 1)) := by rw [pow_add]; ring
      _ ≤ ‖lam‖ ^ k.1 * ‖Polynomial.eval lam (coeffPoly N p)‖ := by gcongr
  · have hp0_ge2 : 2 ≤ p 0 := by omega
    have hM2 : 2 ≤ M := by
      have hk0 : k.1 + 0 < n := by simp
      have ha_le : (a ⟨k.1 + 0, hk0⟩ : ℕ) ≤ M := Nat.lt_succ_iff.mp (a ⟨k.1 + 0, hk0⟩).2
      simp only [p, hk0, ↓reduceDIte] at hp0_ge2
      omega
    have hbound := hC_two hM2 N p hp0_ge2 (hp_mem 0 (Nat.zero_le N)) fun j _ hj ↦ hp_mem j hj
    have hpow_le : ‖lam‖ ^ n ≤ ‖lam‖ ^ k.1 :=
      pow_le_pow_of_le_one (norm_nonneg lam) hlam_lt1.le (by omega)
    calc C * ‖lam‖ ^ n ≤ C * ‖lam‖ ^ k.1 := by gcongr
      _ = ‖lam‖ ^ k.1 * C := mul_comm _ _
      _ ≤ ‖lam‖ ^ k.1 * ‖Polynomial.eval lam (coeffPoly N p)‖ := by gcongr

private lemma norm_wordEval_sub_wordPrefix_le {M m n : ℕ} (hmn : m ≤ n)
    {lam : ℂ} (hlam : ‖lam‖ < 1) (u : Fin n → Fin (M + 1)) :
    ‖wordEval lam u - wordEval lam (wordPrefix m n hmn u)‖ ≤
      ((M : ℝ) / (1 - ‖lam‖)) * ‖lam‖ ^ m := by
  have h1lam : 0 < 1 - ‖lam‖ := sub_pos.mpr hlam
  let b : ℕ → ℤ := fun j ↦ if hj : m + j < n then ((u ⟨m + j, hj⟩ : ℕ) : ℤ) else 0
  have hsub : wordEval lam u - wordEval lam (wordPrefix m n hmn u) =
      ∑ j ∈ Finset.range (n - m), (b j : ℂ) * lam ^ (m + j) := by
    rw [wordEval_eq_sum_range lam u, wordEval_eq_sum_range lam (wordPrefix m n hmn u),
      sum_range_eq_add_sub hmn]
    have heq_pref :
        ∑ j ∈ Finset.range m, (if hj : j < n then ((u ⟨j, hj⟩ : ℕ) : ℂ) else 0) * lam ^ j =
        ∑ j ∈ Finset.range m,
          (if hj : j < m then ((wordPrefix m n hmn u ⟨j, hj⟩ : ℕ) : ℂ) else 0) * lam ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hjn : j < n := by omega
      simp only [hjm, hjn, ↓reduceDIte, wordPrefix]
    rw [heq_pref, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmj : m + j < n := by
      have := Finset.mem_range.mp hj; omega
    simp [b, hmj]
  rw [hsub]
  calc ‖∑ j ∈ Finset.range (n - m), (b j : ℂ) * lam ^ (m + j)‖
      ≤ ∑ j ∈ Finset.range (n - m), ‖(b j : ℂ) * lam ^ (m + j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n - m), (M : ℝ) * ‖lam‖ ^ m * ‖lam‖ ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_pow, pow_add]
        have hb : ‖(b j : ℂ)‖ ≤ (M : ℝ) := by
          dsimp [b]
          split_ifs with hmj
          · simp only [Int.cast_natCast, Complex.norm_natCast]
            exact_mod_cast Nat.lt_succ_iff.mp (u ⟨m + j, hmj⟩).2
          · simp
        calc ‖(b j : ℂ)‖ * (‖lam‖ ^ m * ‖lam‖ ^ j)
            ≤ (M : ℝ) * (‖lam‖ ^ m * ‖lam‖ ^ j) := by gcongr
          _ = (M : ℝ) * ‖lam‖ ^ m * ‖lam‖ ^ j := by ring
    _ = (M : ℝ) * ‖lam‖ ^ m * ∑ j ∈ Finset.range (n - m), ‖lam‖ ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ (M : ℝ) * ‖lam‖ ^ m * ∑' j : ℕ, ‖lam‖ ^ j := by
        gcongr
        exact (summable_geometric_of_lt_one (norm_nonneg lam) hlam).sum_le_tsum
          (Finset.range (n - m)) fun _ _ ↦ by positivity
    _ = ((M : ℝ) / (1 - ‖lam‖)) * ‖lam‖ ^ m := by
        rw [tsum_geometric_of_lt_one (norm_nonneg lam) hlam]; ring

private lemma volume_ball_complex (z : ℂ) {R : ℝ} (hR : 0 < R) :
    MeasureTheory.volume (Metric.ball z R) =
      ENNReal.ofReal (R ^ 2) * MeasureTheory.volume (Metric.ball (0 : ℂ) 1) := by
  have himg : Metric.ball z R = (fun w : ℂ ↦ (R : ℂ) * w + z) '' Metric.ball (0 : ℂ) 1 := by
    ext w
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero, Set.mem_image]
    constructor
    · intro hw
      refine ⟨((R : ℂ))⁻¹ * (w - z), ?_, ?_⟩
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          inv_mul_lt_iff₀ hR, mul_one]
        exact hw
      · have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
        rw [← mul_assoc, mul_inv_cancel₀ hRne, one_mul]; ring
    · rintro ⟨u, hu, rfl⟩
      rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      simpa using mul_lt_mul_of_pos_left hu hR
  rw [himg, volume_smul_compl_add (R : ℂ) z (Metric.ball (0 : ℂ) 1)]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]

private lemma packing_card_le_of_separated {ι : Type*} (F : Finset ι) (f : ι → ℂ)
    (z : ℂ) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hsub : ∀ u ∈ F, f u ∈ Metric.ball z R)
    (hsep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → 2 * ρ ≤ dist (f u) (f v)) :
    (F.card : ℝ) * ρ ^ 2 ≤ (R + ρ) ^ 2 := by
  have hdisj : (F : Set ι).PairwiseDisjoint fun u ↦ Metric.ball (f u) ρ := by
    intro u hu v hv huv
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro w hwu hwv
    have hd1 : dist w (f u) < ρ := Metric.mem_ball.mp hwu
    have hd2 : dist w (f v) < ρ := Metric.mem_ball.mp hwv
    have htri : dist (f u) (f v) < 2 * ρ := by
      calc dist (f u) (f v) ≤ dist (f u) w + dist w (f v) := dist_triangle _ _ _
        _ = dist w (f u) + dist w (f v) := by rw [dist_comm]
        _ < ρ + ρ := add_lt_add hd1 hd2
        _ = 2 * ρ := by ring
    linarith [hsep u hu v hv huv]
  have hunion_sub : (⋃ u ∈ F, Metric.ball (f u) ρ) ⊆ Metric.ball z (R + ρ) := by
    intro w hw
    simp only [Set.mem_iUnion, exists_prop] at hw
    obtain ⟨u, huF, hwu⟩ := hw
    rw [Metric.mem_ball] at hwu ⊢
    have hfu : dist (f u) z < R := Metric.mem_ball.mp (hsub u huF)
    calc dist w z ≤ dist w (f u) + dist (f u) z := dist_triangle _ _ _
      _ < ρ + R := add_lt_add hwu hfu
      _ = R + ρ := add_comm _ _
  have hvol_le : MeasureTheory.volume (⋃ u ∈ F, Metric.ball (f u) ρ) ≤
      MeasureTheory.volume (Metric.ball z (R + ρ)) := MeasureTheory.measure_mono hunion_sub
  rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)] at hvol_le
  simp only [volume_ball_complex _ hρ, volume_ball_complex z (by linarith : 0 < R + ρ),
    Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hball1_pos : (0 : ℝ≥0∞) < MeasureTheory.volume (Metric.ball (0 : ℂ) 1) :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hball1_top : MeasureTheory.volume (Metric.ball (0 : ℂ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ProperSpace.isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
      (MeasureTheory.measure_mono Metric.ball_subset_closedBall)
  rw [← mul_assoc] at hvol_le
  have hmul_le := (ENNReal.mul_le_mul_iff_left hball1_pos.ne' hball1_top).mp hvol_le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hmul_le
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hmul_le

end WordOperationsAndCylinders

section HausdorffMeasureDimensionAndOSC

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

private lemma exists_scale_between {lam : ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ‖lam‖ ^ m ≤ r ∧ r < ‖lam‖ ^ (m - 1) := by
  classical
  have hex : ∃ k : ℕ, ‖lam‖ ^ k ≤ r :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).eventually
      (ge_mem_nhds hr0)).exists
  let m := Nat.find hex
  have hm_le : ‖lam‖ ^ m ≤ r := Nat.find_spec hex
  have hm_ne0 : m ≠ 0 := by
    intro hm0; rw [hm0, pow_zero] at hm_le; linarith
  have hm_ge1 : 1 ≤ m := by omega
  have hm_lt : r < ‖lam‖ ^ (m - 1) := by
    by_contra! hle
    have hlt : m - 1 < m := by omega
    exact Nat.find_min hex hlt hle
  exact ⟨m, hm_ge1, hm_le, hm_lt⟩

private lemma hausdorffMeasure_attractorSet_pos {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) {C : ℝ} (hC : 0 < C)
    (hsep : ∀ n : ℕ, ∀ u v : Fin n → Fin (M + 1), u ≠ v →
      C * ‖lam‖ ^ n ≤ ‖wordEval lam u - wordEval lam v‖) :
    0 < MeasureTheory.Measure.hausdorffMeasure (similarityExponent M lam) (attractorSet M lam) := by
  classical
  let s : ℝ := similarityExponent M lam
  have hs : 0 < s := similarityExponent_pos hM hlam0 hlam1
  let L : ℝ := (M : ℝ) / (1 - ‖lam‖)
  have hL : 0 ≤ L := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hlam1.le)
  let U₀ : ℝ := (1 + 2 * (1 + L) / (C * ‖lam‖)) ^ 2
  have hU₀ : 0 < U₀ := sq_pos_of_pos (by positivity)
  have hpack : ∀ (z : ℂ) (r : ℝ), 0 < r → r < 1 →
      ∀ (m n : ℕ), 1 ≤ m → ‖lam‖ ^ m ≤ r → r < ‖lam‖ ^ (m - 1) → m ≤ n →
      (((Finset.univ.filter (fun u : Fin n → Fin (M + 1) ↦
        wordEval lam u ∈ Metric.ball z r)).card : ℝ) ≤ U₀ * ((M : ℝ) + 1) ^ (n - m)) := by
    intro z r hr0 hr1 m n hm1 hmr hrm hmn
    let Wn : Finset (Fin n → Fin (M + 1)) :=
      Finset.univ.filter fun u ↦ wordEval lam u ∈ Metric.ball z r
    let F₀ : Finset (Fin m → Fin (M + 1)) := Wn.image (wordPrefix m n hmn)
    have hF₀_sub : ∀ u₀ ∈ F₀, wordEval lam u₀ ∈ Metric.ball z ((1 + L) * r) := by
      intro u₀ hu₀
      obtain ⟨u, huW, rfl⟩ := Finset.mem_image.mp hu₀
      have huz : dist (wordEval lam u) z < r := Metric.mem_ball.mp (Finset.mem_filter.mp huW).2
      have hdiff : dist (wordEval lam (wordPrefix m n hmn u)) (wordEval lam u) ≤ L * r := by
        rw [dist_comm, dist_eq_norm]
        exact (norm_wordEval_sub_wordPrefix_le hmn hlam1 u).trans
          (mul_le_mul_of_nonneg_left hmr hL)
      rw [Metric.mem_ball]
      calc dist (wordEval lam (wordPrefix m n hmn u)) z
          ≤ dist (wordEval lam (wordPrefix m n hmn u)) (wordEval lam u) +
              dist (wordEval lam u) z := dist_triangle _ _ _
        _ < L * r + r := add_lt_add_of_le_of_lt hdiff huz
        _ = (1 + L) * r := by ring
    have hF₀_sep : ∀ u₀ ∈ F₀, ∀ v₀ ∈ F₀, u₀ ≠ v₀ →
        2 * (C * r * ‖lam‖ / 2) ≤ dist (wordEval lam u₀) (wordEval lam v₀) := by
      intro u₀ _ v₀ _ huv
      have hrlam : r * ‖lam‖ ≤ ‖lam‖ ^ m := by
        calc r * ‖lam‖ ≤ ‖lam‖ ^ (m - 1) * ‖lam‖ := by gcongr
          _ = ‖lam‖ ^ (m - 1 + 1) := (pow_succ ‖lam‖ (m - 1)).symm
          _ = ‖lam‖ ^ m := by congr 1; omega
      rw [dist_eq_norm]
      calc 2 * (C * r * ‖lam‖ / 2) = C * (r * ‖lam‖) := by ring
        _ ≤ C * ‖lam‖ ^ m := by gcongr
        _ ≤ ‖wordEval lam u₀ - wordEval lam v₀‖ := hsep m u₀ v₀ huv
    have hF₀_card : (F₀.card : ℝ) ≤ U₀ := by
      have h := packing_card_le_of_separated F₀ (wordEval lam) z
        (mul_pos (by positivity) hr0) (by positivity : 0 < C * r * ‖lam‖ / 2) hF₀_sub hF₀_sep
      have hden : 0 < (C * r * ‖lam‖ / 2) ^ 2 := by positivity
      have hdiv := div_le_div_of_nonneg_right h hden.le
      rw [mul_div_cancel_right₀ _ hden.ne'] at hdiv
      have hr_ne : r ≠ 0 := hr0.ne'
      have hC_ne : C ≠ 0 := hC.ne'
      have hlam_ne : ‖lam‖ ≠ 0 := hlam0.ne'
      have halg : ((1 + L) * r + C * r * ‖lam‖ / 2) ^ 2 / (C * r * ‖lam‖ / 2) ^ 2 = U₀ := by
        dsimp [U₀]; field_simp [hr_ne, hC_ne, hlam_ne]; ring
      rwa [halg] at hdiv
    let φ : (Fin n → Fin (M + 1)) → (Fin m → Fin (M + 1)) × (Fin (n - m) → Fin (M + 1)) :=
      fun u ↦ (wordPrefix m n hmn u, wordSuffix m n hmn u)
    have hφ_inj : Function.Injective φ := by
      intro u₁ u₂ heq
      have hp : wordPrefix m n hmn u₁ = wordPrefix m n hmn u₂ := congr_arg Prod.fst heq
      have hsuf : wordSuffix m n hmn u₁ = wordSuffix m n hmn u₂ := congr_arg Prod.snd heq
      refine funext fun i ↦ ?_
      have h1 := wordAppend_wordPrefix_wordSuffix hmn u₁ i
      have h2 := wordAppend_wordPrefix_wordSuffix hmn u₂ i
      rw [← h1, ← h2]
      by_cases hi : i.1 < m
      · simp only [wordAppend, hi, ↓reduceDIte]
        exact congr_fun hp ⟨i.1, hi⟩
      · simp only [wordAppend, hi, ↓reduceDIte]
        exact congr_fun hsuf ⟨i.1 - m, by omega⟩
    have hWn_sub : Wn.image φ ⊆ F₀ ×ˢ Finset.univ := by
      intro p hp
      obtain ⟨u, huW, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ huW, Finset.mem_univ _⟩
    have hWn_card : Wn.card ≤ F₀.card * (M + 1) ^ (n - m) := by
      calc Wn.card = (Wn.image φ).card := (Finset.card_image_of_injective Wn hφ_inj).symm
        _ ≤ (F₀ ×ˢ (Finset.univ : Finset (Fin (n - m) → Fin (M + 1)))).card :=
            Finset.card_le_card hWn_sub
        _ = F₀.card * (M + 1) ^ (n - m) := by simp [Finset.card_product]
    have hWn_real : (Wn.card : ℝ) ≤ (F₀.card : ℝ) * ((M : ℝ) + 1) ^ (n - m) := by
      exact_mod_cast hWn_card
    calc (Wn.card : ℝ) ≤ (F₀.card : ℝ) * ((M : ℝ) + 1) ^ (n - m) := hWn_real
      _ ≤ U₀ * ((M : ℝ) + 1) ^ (n - m) := by gcongr
  have hgeom_sum : Summable (fun i : ℕ ↦ ((1 / 2 : ℝ) ^ s) ^ i) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by positivity) (by norm_num) hs)
  let G : ℝ := ∑' i : ℕ, ((1 / 2 : ℝ) ^ s) ^ i
  let c₀ : ℝ := 1 / (U₀ * (2 : ℝ) ^ s)
  have hc₀_pos : 0 < c₀ := by positivity
  suffices hlow : ENNReal.ofReal c₀ ≤
      MeasureTheory.Measure.hausdorffMeasure s (attractorSet M lam) from
    (ENNReal.ofReal_pos.mpr hc₀_pos).trans_le hlow
  rw [MeasureTheory.Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.mpr (by norm_num)) ?_
  refine le_iInf₂ fun t hcov ↦ le_iInf fun hdiam ↦ ?_
  by_cases htop : (∑' i : ℕ, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s) = ⊤
  · rw [htop]; exact le_top
  have hsum_fin : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      1 ≤ U₀ * (2 : ℝ) ^ s *
        ((∑' i : ℕ, if (t i).Nonempty then Metric.diam (t i) ^ s else 0) + ε ^ s * G) := by
    intro ε hε0 hε14
    let J := { i : ℕ // (t i).Nonempty }
    let z : J → ℂ := fun j ↦ j.2.some
    let r : J → ℝ := fun j ↦ Metric.diam (t j.1) + ε / (2 : ℝ) ^ j.1
    have hdiam_le : ∀ i : ℕ, Metric.diam (t i) ≤ 1 / 2 := by
      intro i
      have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam i)
      rw [Metric.diam, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr (hdiam i)
    have hr_pos : ∀ j : J, 0 < r j := fun j ↦ by
      dsimp [r]
      linarith [Metric.diam_nonneg (s := t j.1), show (0 : ℝ) < ε / (2 : ℝ) ^ j.1 by positivity]
    have hr_lt1 : ∀ j : J, r j < 1 := fun j ↦ by
      dsimp [r]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j.1 := one_le_pow₀ (by norm_num)
      have hεj : ε / (2 : ℝ) ^ j.1 ≤ 1 / 4 := by
        calc ε / (2 : ℝ) ^ j.1 ≤ ε / 1 := div_le_div_of_nonneg_left hε0.le zero_lt_one hpow
          _ = ε := div_one ε
          _ ≤ 1 / 4 := hε14
      linarith [hdiam_le j.1]
    have hball_cov : attractorSet M lam ⊆ ⋃ j : J, Metric.ball (z j) (r j) := by
      intro x hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov hx)
      let j : J := ⟨i, ⟨x, hxi⟩⟩
      refine Set.mem_iUnion.mpr ⟨j, Metric.mem_ball.mpr ?_⟩
      have hz_mem : z j ∈ t i := j.2.some_mem
      have hbnd_i : Bornology.IsBounded (t i) :=
        Metric.isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam i))
      have hdist_le : dist x (z j) ≤ Metric.diam (t i) :=
        Metric.dist_le_diam_of_mem hbnd_i hxi hz_mem
      dsimp [r]; linarith [show (0 : ℝ) < ε / (2 : ℝ) ^ i by positivity]
    obtain ⟨I, hI_cov⟩ := (isCompact_attractorSet hlam1).elim_finite_subcover
      (fun j : J ↦ Metric.ball (z j) (r j)) (fun _ ↦ Metric.isOpen_ball) hball_cov
    choose m hm1 hmr hrm using fun j : J ↦ exists_scale_between hlam0 hlam1 (hr_pos j) (hr_lt1 j)
    let n : ℕ := I.sup m
    have hmn : ∀ j ∈ I, m j ≤ n := fun j hj ↦ Finset.le_sup hj
    let Wn : J → Finset (Fin n → Fin (M + 1)) := fun j ↦
      Finset.univ.filter fun u ↦ wordEval lam u ∈ Metric.ball (z j) (r j)
    have huniv_sub : (Finset.univ : Finset (Fin n → Fin (M + 1))) ⊆ I.biUnion Wn := by
      intro u _
      obtain ⟨j, hjI, hju⟩ := Set.mem_iUnion₂.mp (hI_cov (wordEval_mem_attractorSet hlam1 u))
      exact Finset.mem_biUnion.mpr ⟨j, hjI, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hju⟩⟩
    have hcard_le : (M + 1) ^ n ≤ ∑ j ∈ I, (Wn j).card := by
      calc (M + 1) ^ n = (Finset.univ : Finset (Fin n → Fin (M + 1))).card := by simp
        _ ≤ (I.biUnion Wn).card := Finset.card_le_card huniv_sub
        _ ≤ ∑ j ∈ I, (Wn j).card := Finset.card_biUnion_le
    have hreal_le : ((M : ℝ) + 1) ^ n ≤ ∑ j ∈ I, U₀ * ((M : ℝ) + 1) ^ (n - m j) := by
      have h1 : (((M + 1) ^ n : ℕ) : ℝ) ≤ (∑ j ∈ I, (Wn j).card : ℕ) := by
        exact_mod_cast hcard_le
      push_cast at h1
      exact h1.trans (Finset.sum_le_sum fun j hj ↦
        hpack (z j) (r j) (hr_pos j) (hr_lt1 j) (m j) n (hm1 j) (hmr j) (hrm j) (hmn j hj))
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hdiv := div_le_div_of_nonneg_right hreal_le (pow_pos hM1_pos n).le
    rw [div_self (pow_pos hM1_pos n).ne', Finset.sum_div] at hdiv
    have hr_sum : 1 ≤ U₀ * ∑ j ∈ I, r j ^ s := by
      refine hdiv.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hpow_eq : ((M : ℝ) + 1) ^ (n - m j) / ((M : ℝ) + 1) ^ n =
          (((M : ℝ) + 1)⁻¹) ^ (m j) := by
        have hsum_exp : (n - m j) + m j = n := Nat.sub_add_cancel (hmn j hj)
        rw [inv_pow]
        field_simp [pow_ne_zero _ hM1_pos.ne']
        rw [← pow_add, hsum_exp]
      rw [mul_div_assoc, hpow_eq, ← rpow_similarityExponent_eq hlam0 hlam1, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg lam), mul_comm (similarityExponent M lam) (m j : ℝ),
        Real.rpow_mul (norm_nonneg lam), Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (pow_nonneg (norm_nonneg lam) _) (hmr j) hs.le) hU₀.le
    let f : ℕ → ℝ := fun i ↦ if (t i).Nonempty then Metric.diam (t i) ^ s else 0
    have hf_summable : Summable f := by
      have htoReal : ∀ i : ℕ,
          (⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s).toReal = f i := by
        intro i
        by_cases hti : (t i).Nonempty
        · simp [f, hti, Metric.diam, ENNReal.toReal_rpow]
        · dsimp [f]
          rw [iSup_eq_bot.mpr fun h ↦ absurd h hti, ite_eq_right_iff.mpr fun h ↦ absurd h hti]
          simp
      have hfun : (fun i : ℕ ↦ (⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s).toReal) = f :=
        funext htoReal
      rw [← hfun]
      exact ENNReal.summable_toReal htop
    have hr_bound : ∀ j : J, r j ^ s ≤ (2 : ℝ) ^ s * (f j.1 + ε ^ s * ((1 / 2 : ℝ) ^ s) ^ j.1) := by
      intro j
      have hd0 : 0 ≤ Metric.diam (t j.1) := Metric.diam_nonneg
      have hb0 : 0 ≤ ε / (2 : ℝ) ^ j.1 := by positivity
      have hmax : r j ≤ 2 * max (Metric.diam (t j.1)) (ε / (2 : ℝ) ^ j.1) := by
        dsimp [r]
        linarith [le_max_left (Metric.diam (t j.1)) (ε / (2 : ℝ) ^ j.1),
          le_max_right (Metric.diam (t j.1)) (ε / (2 : ℝ) ^ j.1)]
      calc r j ^ s ≤ (2 * max (Metric.diam (t j.1)) (ε / (2 : ℝ) ^ j.1)) ^ s :=
            Real.rpow_le_rpow (hr_pos j).le hmax hs.le
        _ = (2 : ℝ) ^ s * (max (Metric.diam (t j.1)) (ε / (2 : ℝ) ^ j.1)) ^ s :=
            Real.mul_rpow zero_le_two (le_max_of_le_left hd0)
        _ ≤ (2 : ℝ) ^ s * (Metric.diam (t j.1) ^ s + (ε / (2 : ℝ) ^ j.1) ^ s) := by
            gcongr
            rcases le_total (Metric.diam (t j.1)) (ε / (2 : ℝ) ^ j.1) with hle | hle
            · rw [max_eq_right hle]
              linarith [Real.rpow_nonneg hd0 s]
            · rw [max_eq_left hle]
              linarith [Real.rpow_nonneg hb0 s]
        _ = (2 : ℝ) ^ s * (f j.1 + ε ^ s * ((1 / 2 : ℝ) ^ s) ^ j.1) := by
            simp only [f, j.2, ↓reduceIte]
            congr 1
            have hhalf : ((2 : ℝ) ^ j.1)⁻¹ ^ s = ((1 / 2 : ℝ) ^ s) ^ j.1 := by
              rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by positivity),
                ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((1 / 2 : ℝ) ^ s),
                ← Real.rpow_mul (by positivity)]
              have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
              rw [h12, ← Real.rpow_mul (by positivity)]
              congr 1; ring
            rw [div_eq_mul_inv, Real.mul_rpow hε0.le (by positivity), hhalf]
    have hI_inj : Set.InjOn Subtype.val (I : Set J) := fun _ _ _ _ h ↦ Subtype.ext h
    have hsum_I : ∑ j ∈ I, r j ^ s ≤
        (2 : ℝ) ^ s * ((∑' i : ℕ, f i) + ε ^ s * G) := by
      calc ∑ j ∈ I, r j ^ s
          ≤ ∑ j ∈ I, (2 : ℝ) ^ s * (f j.1 + ε ^ s * ((1 / 2 : ℝ) ^ s) ^ j.1) :=
            Finset.sum_le_sum fun j _ ↦ hr_bound j
        _ = (2 : ℝ) ^ s * ∑ j ∈ I, (f j.1 + ε ^ s * ((1 / 2 : ℝ) ^ s) ^ j.1) := by
            rw [← Finset.mul_sum]
        _ = (2 : ℝ) ^ s * ∑ i ∈ I.image Subtype.val, (f i + ε ^ s * ((1 / 2 : ℝ) ^ s) ^ i) := by
            rw [Finset.sum_image hI_inj]
        _ ≤ (2 : ℝ) ^ s * ∑' i : ℕ, (f i + ε ^ s * ((1 / 2 : ℝ) ^ s) ^ i) := by
            gcongr
            exact (hf_summable.add (hgeom_sum.mul_left (ε ^ s))).sum_le_tsum _
              fun i _ ↦ by dsimp [f]; split_ifs <;> positivity
        _ = (2 : ℝ) ^ s * ((∑' i : ℕ, f i) + ε ^ s * G) := by
            rw [hf_summable.tsum_add (hgeom_sum.mul_left (ε ^ s)), tsum_mul_left]
    calc 1 ≤ U₀ * ∑ j ∈ I, r j ^ s := hr_sum
      _ ≤ U₀ * ((2 : ℝ) ^ s * ((∑' i : ℕ, f i) + ε ^ s * G)) := by gcongr
      _ = U₀ * (2 : ℝ) ^ s * ((∑' i : ℕ, f i) + ε ^ s * G) := by ring
  have h1_le : 1 ≤ U₀ * (2 : ℝ) ^ s *
      (∑' i : ℕ, if (t i).Nonempty then Metric.diam (t i) ^ s else 0) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hG_pos : 0 < G := hgeom_sum.tsum_pos (fun _ ↦ by positivity) 0 (by simp)
    let ε : ℝ := min (1 / 4) ((δ / (U₀ * (2 : ℝ) ^ s * G)) ^ s⁻¹)
    have hε0 : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have hε14 : ε ≤ 1 / 4 := min_le_left _ _
    have hε_pow : ε ^ s ≤ δ / (U₀ * (2 : ℝ) ^ s * G) := by
      calc ε ^ s ≤ ((δ / (U₀ * (2 : ℝ) ^ s * G)) ^ s⁻¹) ^ s :=
            Real.rpow_le_rpow hε0.le (min_le_right _ _) hs.le
        _ = δ / (U₀ * (2 : ℝ) ^ s * G) := Real.rpow_inv_rpow (by positivity) hs.ne'
    calc 1 ≤ U₀ * (2 : ℝ) ^ s *
          ((∑' i : ℕ, if (t i).Nonempty then Metric.diam (t i) ^ s else 0) + ε ^ s * G) :=
          hsum_fin ε hε0 hε14
      _ ≤ U₀ * (2 : ℝ) ^ s *
          ((∑' i : ℕ, if (t i).Nonempty then Metric.diam (t i) ^ s else 0) +
            (δ / (U₀ * (2 : ℝ) ^ s * G)) * G) := by gcongr
      _ = U₀ * (2 : ℝ) ^ s *
          (∑' i : ℕ, if (t i).Nonempty then Metric.diam (t i) ^ s else 0) + δ := by
          field_simp [hU₀.ne', (Real.rpow_pos_of_pos zero_lt_two s).ne', hG_pos.ne']
  have hc₀_le : c₀ ≤ ∑' i : ℕ, if (t i).Nonempty then Metric.diam (t i) ^ s else 0 := by
    dsimp [c₀]; rw [div_le_iff₀ (by positivity)]; linarith
  calc ENNReal.ofReal c₀
      ≤ ENNReal.ofReal (∑' i : ℕ, if (t i).Nonempty then Metric.diam (t i) ^ s else 0) :=
        ENNReal.ofReal_le_ofReal hc₀_le
    _ = ∑' i : ℕ, ENNReal.ofReal (if (t i).Nonempty then Metric.diam (t i) ^ s else 0) := by
        have hsumm :
            Summable (fun i : ℕ ↦ if (t i).Nonempty then Metric.diam (t i) ^ s else 0) := by
          have htoReal : ∀ i : ℕ,
              (⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s).toReal =
                if (t i).Nonempty then Metric.diam (t i) ^ s else 0 := by
            intro i
            by_cases hti : (t i).Nonempty
            · simp [hti, Metric.diam, ENNReal.toReal_rpow]
            · rw [iSup_eq_bot.mpr fun h ↦ absurd h hti, ite_eq_right_iff.mpr fun h ↦ absurd h hti]
              simp
          have hfun : (fun i : ℕ ↦ (⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s).toReal) =
              fun i : ℕ ↦ if (t i).Nonempty then Metric.diam (t i) ^ s else 0 :=
            funext htoReal
          rw [← hfun]
          exact ENNReal.summable_toReal htop
        exact ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by split_ifs <;> positivity) hsumm
    _ = ∑' i : ℕ, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s := by
        refine tsum_congr fun i ↦ ?_
        by_cases hti : (t i).Nonempty
        · simp only [hti, ↓reduceIte, Metric.diam, ciSup_pos]
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs.le,
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam i))]
        · rw [iSup_eq_bot.mpr fun h ↦ absurd h hti, ite_eq_right_iff.mpr fun h ↦ absurd h hti]
          simp

private lemma hausdorffMeasure_attractorSet_lt_top {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    MeasureTheory.Measure.hausdorffMeasure (similarityExponent M lam) (attractorSet M lam) < ⊤ := by
  let s : ℝ := similarityExponent M lam
  have hs : 0 < s := similarityExponent_pos hM hlam0 hlam1
  let D : ℝ := Metric.diam (attractorSet M lam)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hbnd : Bornology.IsBounded (attractorSet M lam) :=
    (isCompact_attractorSet hlam1).isBounded
  let T : (n : ℕ) → (Fin n → Fin (M + 1)) → Set ℂ :=
    fun n u ↦ ifsWord lam u '' attractorSet M lam
  have hdiam_T : ∀ n : ℕ, ∀ u : Fin n → Fin (M + 1),
      Metric.ediam (T n u) ≤ ENNReal.ofReal (‖lam‖ ^ n * D) := by
    intro n u
    refine Metric.ediam_le_iff.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [edist_dist, dist_ifsWord]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbnd hx hy) (by positivity))
  have hr_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖lam‖ ^ n * D)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).mul_const D
  have hliminf := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum s (attractorSet M lam)
    (fun n : ℕ ↦ ENNReal.ofReal (‖lam‖ ^ n * D)) hr_tend T
    (Filter.Eventually.of_forall fun n u ↦ hdiam_T n u)
    (Filter.Eventually.of_forall fun n ↦ (iUnion_ifsWord_attractorSet (n := n) hlam1).ge)
  have hsum_bound : ∀ n : ℕ,
      (∑ u : Fin n → Fin (M + 1), Metric.ediam (T n u) ^ s) ≤ ENNReal.ofReal (D ^ s) := by
    intro n
    calc ∑ u : Fin n → Fin (M + 1), Metric.ediam (T n u) ^ s
        ≤ ∑ _u : Fin n → Fin (M + 1), (ENNReal.ofReal (‖lam‖ ^ n * D)) ^ s :=
          Finset.sum_le_sum fun u _ ↦ ENNReal.rpow_le_rpow (hdiam_T n u) hs.le
      _ = ((M + 1) ^ n : ℕ) * ENNReal.ofReal ((‖lam‖ ^ n * D) ^ s) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]
      _ = ENNReal.ofReal (((M : ℝ) + 1) ^ n * (‖lam‖ ^ n * D) ^ s) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          push_cast; rfl
      _ = ENNReal.ofReal (D ^ s) := by
          rw [pow_mul_rpow_similarityExponent_eq hlam0 hlam1 hs n hD]
  exact (hliminf.trans (Filter.liminf_le_of_frequently_le
    (Filter.Eventually.of_forall hsum_bound).frequently)).trans_lt ENNReal.ofReal_lt_top

private lemma satisfiesOSC_of_wordEval_separation {M : ℕ} {lam : ℂ}
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) {C : ℝ} (hC : 0 < C)
    (hsep : ∀ n : ℕ, ∀ u v : Fin n → Fin (M + 1), u ≠ v →
      C * ‖lam‖ ^ n ≤ ‖wordEval lam u - wordEval lam v‖) :
    Dynamics.SatisfiesOSC (ifsMap (M := M) lam) := by
  classical
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam0
  let A : Set ℂ := attractorSet M lam
  let D : ℝ := Metric.diam A
  have hD : 0 ≤ D := Metric.diam_nonneg
  let IsNb : ∀ {n : ℕ}, (Fin n → Fin (M + 1)) → (Fin n → Fin (M + 1)) → Prop :=
    fun u v ↦ (cylThick lam 1 u ∩ cylThick lam 1 v).Nonempty
  let nbCount : ∀ {n : ℕ}, (Fin n → Fin (M + 1)) → ℕ :=
    fun {n} u ↦ (Finset.univ.filter fun v : Fin n → Fin (M + 1) ↦ IsNb u v).card
  let Kmax : ℕ := ⌊(1 + 2 * (2 + D) / C) ^ 2⌋₊
  have hnb_bound : ∀ (n : ℕ) (u : Fin n → Fin (M + 1)), nbCount u ≤ Kmax := by
    intro n u
    let F := Finset.univ.filter fun v : Fin n → Fin (M + 1) ↦ IsNb u v
    have hpow_pos : 0 < ‖lam‖ ^ n := pow_pos hlam0 n
    have hF_sub : ∀ v ∈ F, wordEval lam v ∈ Metric.ball (wordEval lam u) ((2 + D) * ‖lam‖ ^ n) := by
      intro v hv
      obtain ⟨w, hwu, hwv⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨x, hx, hwx⟩ := hwu
      obtain ⟨y, hy, hwy⟩ := hwv
      obtain ⟨a, haA, hxa⟩ := Metric.mem_thickening_iff.mp hx
      obtain ⟨b, hbA, hyb⟩ := Metric.mem_thickening_iff.mp hy
      have hab : dist a b ≤ D :=
        Metric.dist_le_diam_of_mem (isCompact_attractorSet hlam1).isBounded haA hbA
      have hxy : dist x y < 2 + D := by
        calc dist x y ≤ dist x a + dist a b + dist b y := dist_triangle4 _ _ _ _
          _ = dist x a + dist a b + dist y b := by rw [dist_comm b y]
          _ < 1 + D + 1 := by linarith
          _ = 2 + D := by ring
      have hdist_uv : dist (wordEval lam v) (wordEval lam u) = ‖lam‖ ^ n * dist x y := by
        have heq : wordEval lam u + lam ^ n * x = wordEval lam v + lam ^ n * y := by
          simpa [ifsWord_eq_wordEval_add] using hwx.trans hwy.symm
        rw [Complex.dist_eq, dist_eq_norm]
        have hsub : wordEval lam v - wordEval lam u = lam ^ n * (x - y) := by
          linear_combination -heq
        rw [hsub, norm_mul, norm_pow]
      rw [Metric.mem_ball, hdist_uv]
      calc ‖lam‖ ^ n * dist x y < ‖lam‖ ^ n * (2 + D) := mul_lt_mul_of_pos_left hxy hpow_pos
        _ = (2 + D) * ‖lam‖ ^ n := mul_comm _ _
    have hF_sep : ∀ v₁ ∈ F, ∀ v₂ ∈ F, v₁ ≠ v₂ →
        2 * (C * ‖lam‖ ^ n / 2) ≤ dist (wordEval lam v₁) (wordEval lam v₂) := by
      intro v₁ _ v₂ _ hv12
      rw [dist_eq_norm]
      calc 2 * (C * ‖lam‖ ^ n / 2) = C * ‖lam‖ ^ n := by ring
        _ ≤ ‖wordEval lam v₁ - wordEval lam v₂‖ := hsep n v₁ v₂ hv12
    have hpack := packing_card_le_of_separated F (wordEval lam) (wordEval lam u)
      (mul_pos (by positivity) hpow_pos) (by positivity : 0 < C * ‖lam‖ ^ n / 2) hF_sub hF_sep
    have hden : 0 < (C * ‖lam‖ ^ n / 2) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hpack hden.le
    rw [mul_div_cancel_right₀ _ hden.ne'] at hdiv
    have halg : ((2 + D) * ‖lam‖ ^ n + C * ‖lam‖ ^ n / 2) ^ 2 / (C * ‖lam‖ ^ n / 2) ^ 2 =
        (1 + 2 * (2 + D) / C) ^ 2 := by
      field_simp [hC.ne', hpow_pos.ne']; ring
    rw [halg] at hdiv
    exact Nat.le_floor hdiv
  let validCounts : Finset ℕ := (Finset.range (Kmax + 1)).filter fun k ↦
    ∃ (n : ℕ) (u : Fin n → Fin (M + 1)), nbCount u = k
  have hvalid_ne : validCounts.Nonempty := by
    let u0 : Fin 0 → Fin (M + 1) := Fin.elim0
    have hnb0 : nbCount u0 = 1 := by
      have hself : IsNb u0 u0 := by
        obtain ⟨z, hz⟩ := cylThick_nonempty lam zero_lt_one u0
        exact ⟨z, hz, hz⟩
      have heq : (Finset.univ.filter fun v : Fin 0 → Fin (M + 1) ↦ IsNb u0 v) = {u0} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · rintro rfl; exact hself
      dsimp [nbCount]; rw [heq, Finset.card_singleton]
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, 0, u0, hnb0⟩⟩
    have := hnb_bound 0 u0; omega
  let N₀ : ℕ := validCounts.max' hvalid_ne
  obtain ⟨n₀, u₀, hu₀_nb⟩ := (Finset.mem_filter.mp (validCounts.max'_mem hvalid_ne)).2
  have hN₀_max : ∀ (n : ℕ) (u : Fin n → Fin (M + 1)), nbCount u ≤ N₀ := by
    intro n u
    refine validCounts.le_max' (nbCount u) ?_
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hnb_bound n u)), n, u, rfl⟩
  let U : Set ℂ := ⋃ (k : ℕ) (w : Fin k → Fin (M + 1)), cylThick lam (1 / 2) (wordAppend w u₀)
  rw [Dynamics.satisfiesOSC_iff]
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_iUnion fun k ↦ isOpen_iUnion fun w ↦ isOpen_cylThick hlam_ne (1 / 2) _
  · obtain ⟨R, hR⟩ := (isCompact_attractorSet hlam1).isBounded.subset_closedBall (0 : ℂ)
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R + 1)).subset fun z hz ↦ ?_
    obtain ⟨k, w, hzw⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨a, haA, hza⟩ := Metric.mem_thickening_iff.mp
      (cylThick_wordAppend_subset_thickening hlam1 (1 / 2) (wordAppend w u₀) hzw)
    have haR : dist a 0 ≤ R := Metric.mem_closedBall.mp (hR haA)
    rw [Metric.mem_closedBall]
    linarith [dist_triangle z a 0]
  · obtain ⟨z, hz⟩ := cylThick_nonempty lam (by norm_num : (0 : ℝ) < 1 / 2)
      (wordAppend (Fin.elim0 : Fin 0 → Fin (M + 1)) u₀)
    exact ⟨z, Set.mem_iUnion₂.mpr ⟨0, Fin.elim0, hz⟩⟩
  · intro s z hz
    obtain ⟨y, hyU, rfl⟩ := hz
    obtain ⟨k, w, hyw⟩ := Set.mem_iUnion₂.mp hyU
    have hmem : ifsMap lam s y ∈ cylThick lam (1 / 2) (wordCons s (wordAppend w u₀)) := by
      rw [← ifsMap_image_cylThick]; exact Set.mem_image_of_mem _ hyw
    rw [cylThick_wordCons_wordAppend] at hmem
    exact Set.mem_iUnion₂.mpr ⟨k + 1, wordCons s w, hmem⟩
  · have hdisj_case : ∀ {s t : Fin (M + 1)} (hst : s ≠ t) {k₁ k₂ : ℕ}
        (w₁ : Fin k₁ → Fin (M + 1)) (w₂ : Fin k₂ → Fin (M + 1)) (hk : k₁ ≤ k₂) (z : ℂ),
        z ∈ cylThick lam (1 / 2) (wordAppend (wordCons s w₁) u₀) →
        z ∈ cylThick lam (1 / 2) (wordAppend (wordCons t w₂) u₀) → False := by
      intro s t hst k₁ k₂ w₁ w₂ hk z hz1 hz2
      let α : Fin ((k₁ + 1) + n₀) → Fin (M + 1) := wordAppend (wordCons s w₁) u₀
      let β : Fin ((k₁ + 1) + n₀) → Fin (M + 1) :=
        wordPrefix ((k₁ + 1) + n₀) ((k₂ + 1) + n₀) (by omega)
          (wordAppend (wordCons t w₂) u₀)
      have hsub_t : cylThick lam (1 / 2) (wordAppend (wordCons t w₂) u₀) ⊆
          cylThick lam (1 / 2) β :=
        cylThick_wordPrefix_subset (by omega) hlam1 (1 / 2) _
      have hthick_sub : ∀ {L : ℕ} (w : Fin L → Fin (M + 1)),
          cylThick lam (1 / 2) w ⊆ cylThick lam 1 w :=
        fun w ↦ Set.image_mono (Metric.thickening_mono (by norm_num) A)
      have hαβ : IsNb α β := ⟨z, hthick_sub α hz1, hthick_sub β (hsub_t hz2)⟩
      let F₀ := Finset.univ.filter fun v : Fin n₀ → Fin (M + 1) ↦ IsNb u₀ v
      let lift : (Fin n₀ → Fin (M + 1)) → (Fin ((k₁ + 1) + n₀) → Fin (M + 1)) :=
        fun v ↦ wordAppend (wordCons s w₁) v
      have hlift_sub : insert β (F₀.image lift) ⊆
          Finset.univ.filter fun w : Fin ((k₁ + 1) + n₀) → Fin (M + 1) ↦ IsNb α w := by
        intro w hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hαβ
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw'
          obtain ⟨y, hyu₀, hyv⟩ := (Finset.mem_filter.mp hv).2
          obtain ⟨x₁, hx₁, rfl⟩ := hyu₀
          obtain ⟨x₂, hx₂, hyx₂⟩ := hyv
          refine ⟨ifsWord lam (wordCons s w₁) (ifsWord lam u₀ x₁),
            ⟨x₁, hx₁, ifsWord_wordAppend lam (wordCons s w₁) u₀ x₁⟩,
            ⟨x₂, hx₂, ?_⟩⟩
          rw [ifsWord_wordAppend, hyx₂]
      have hβ_notMem : β ∉ F₀.image lift := by
        intro hmem
        obtain ⟨v, _, hveq⟩ := Finset.mem_image.mp hmem
        have h0 := congr_fun hveq ⟨0, by omega⟩
        simp only [β, lift, wordPrefix, wordAppend, wordCons, Nat.zero_lt_succ, ↓reduceDIte] at h0
        exact hst h0
      have hcard_ge : N₀ + 1 ≤ nbCount α := by
        calc N₀ + 1 = F₀.card + 1 := by dsimp [N₀]; rw [← hu₀_nb]
          _ = (F₀.image lift).card + 1 := by
              rw [Finset.card_image_of_injective F₀ (wordAppend_injective_right _)]
          _ = (insert β (F₀.image lift)).card := (Finset.card_insert_of_notMem hβ_notMem).symm
          _ ≤ nbCount α := Finset.card_le_card hlift_sub
      have := hN₀_max _ α
      omega
    intro s t hst
    rw [Set.disjoint_left]
    intro z hzs hzt
    obtain ⟨ys, hysU, rfl⟩ := hzs
    obtain ⟨k₁, w₁, hys⟩ := Set.mem_iUnion₂.mp hysU
    obtain ⟨yt, hytU, hyt_eq⟩ := hzt
    obtain ⟨k₂, w₂, hyt⟩ := Set.mem_iUnion₂.mp hytU
    have hz_s : ifsMap lam s ys ∈ cylThick lam (1 / 2) (wordAppend (wordCons s w₁) u₀) := by
      rw [← cylThick_wordCons_wordAppend, ← ifsMap_image_cylThick]
      exact Set.mem_image_of_mem _ hys
    have hz_t : ifsMap lam t yt ∈ cylThick lam (1 / 2) (wordAppend (wordCons t w₂) u₀) := by
      rw [← cylThick_wordCons_wordAppend, ← ifsMap_image_cylThick]
      exact Set.mem_image_of_mem _ hyt
    rcases le_total k₁ k₂ with h12 | h21
    · exact hdisj_case hst w₁ w₂ h12 (ifsMap lam s ys) hz_s (hyt_eq ▸ hz_t)
    · exact hdisj_case hst.symm w₂ w₁ h21 (ifsMap lam t yt) hz_t (hyt_eq.symm ▸ hz_s)

/-- Under a uniform polynomial lower bound $|P(\lambda)| \ge c \|\lambda\|^{N+1}$ for
$P(z) = 1 + \sum_{j=1}^N p_j z^j$ ($p_j \in E_M$) at a nonreal $\lambda$ with
$\|\lambda\| \le (M + 1)^{-1/2}$, the attractor $A_{\lambda, M}$ has positive finite
$s(\lambda)$-dimensional Hausdorff measure, Hausdorff dimension $s(\lambda)$, and the affine
iterated function system $\{f_{s, \lambda}\}_{s \in T_M}$ satisfies the Open Set Condition. -/
theorem hausdorffMeasure_and_dimH_and_osc_of_poly_lower_bound {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam_im : lam.im ≠ 0) (hlam_le : ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1))
    (hc : ∃ c > 0, ∀ N : ℕ, ∀ p : ℕ → ℤ, p 0 = 1 →
      (∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) →
      c * ‖lam‖ ^ (N + 1) ≤ ‖Polynomial.eval lam (coeffPoly N p)‖) :
    0 < MeasureTheory.Measure.hausdorffMeasure (similarityExponent M lam) (attractorSet M lam) ∧
      MeasureTheory.Measure.hausdorffMeasure (similarityExponent M lam) (attractorSet M lam) < ⊤ ∧
      dimH (attractorSet M lam) = ENNReal.ofReal (similarityExponent M lam) ∧
      Dynamics.SatisfiesOSC (ifsMap (M := M) lam) := by
  have hlam0_ne : lam ≠ 0 := by rintro rfl; simp at hlam_im
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0_ne
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlam1 : ‖lam‖ < 1 := by
    have h1 : (1 : ℝ) < Real.sqrt ((M : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    exact hlam_le.trans_lt ((div_lt_one (by positivity)).mpr h1)
  obtain ⟨c, hc_pos, hc_bound⟩ := hc
  obtain ⟨C, hC_pos, hsep⟩ := wordEval_separation hM hlam_im hlam_le hc_pos hc_bound
  have hpos := hausdorffMeasure_attractorSet_pos hM hlam0 hlam1 hC_pos hsep
  have hlt := hausdorffMeasure_attractorSet_lt_top hM hlam0 hlam1
  let s : ℝ := similarityExponent M lam
  have hs : 0 < s := similarityExponent_pos hM hlam0 hlam1
  have hdim : dimH (attractorSet M lam) = ENNReal.ofReal s := by
    have hcoe : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
    have hmu_ne0 :
        MeasureTheory.Measure.hausdorffMeasure (s.toNNReal : ℝ) (attractorSet M lam) ≠ 0 := by
      rw [hcoe]; exact hpos.ne'
    have hmu_ne_top :
        MeasureTheory.Measure.hausdorffMeasure (s.toNNReal : ℝ) (attractorSet M lam) ≠ ⊤ := by
      rw [hcoe]; exact hlt.ne
    exact dimH_of_hausdorffMeasure_ne_zero_ne_top hmu_ne0 hmu_ne_top
  exact ⟨hpos, hlt, hdim, satisfiesOSC_of_wordEval_separation hlam0 hlam1 hC_pos hsep⟩

end HausdorffMeasureDimensionAndOSC

end Papers.arxiv_2610_36279

end
