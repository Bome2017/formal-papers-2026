module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.AbsApprox
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Remez
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Bernstein Absolute-Value Approximation Constant and Symmetric Moment-Matching Laws

Formalization of the Bernstein polynomial approximation constant for `x ↦ |x|` on `[-1, 1]`,
the universal numerical constants for the rare-refresh checkerboard construction, and the
unconditional symmetric moment-matching probability measures `ν₀, ν₁` on `[-1, 1]` whose moments
match through degree `ℓ` and whose positive-part expectations differ by `γ_ℓ`.
-/

public section

open scoped BigOperators Polynomial NNReal ENNReal Real
open Finset MeasureTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. Best Uniform Approximation Error of `|x|` and Bernstein Constant `a_⋆` -/

section BernsteinConstant

/-- The degree-`j` best uniform polynomial approximation error `γ_j` of `x ↦ |x|` on `[-1, 1]`. -/
noncomputable def absApproxError (j : ℕ) : ℝ :=
  Polynomial.bestUniformError (-1) 1 j ContinuousMap.absIcc

/-- Definitional unfolding of `absApproxError`. -/
theorem absApproxError_def (j : ℕ) :
    absApproxError j = Polynomial.bestUniformError (-1) 1 j ContinuousMap.absIcc := by
  rfl

/-- `absApproxError j` is nonnegative for every degree `j`. -/
theorem absApproxError_nonneg (j : ℕ) : 0 ≤ absApproxError j :=
  Polynomial.bestUniformError_nonneg (-1) 1 j ContinuousMap.absIcc

/-- Exact degree-`0` best uniform error `γ_0 = 1 / 2`. -/
theorem absApproxError_zero : absApproxError 0 = 1 / 2 :=
  Polynomial.bestUniformError_absIcc_zero

/-- Exact degree-`1` best uniform error `γ_1 = 1 / 2`. -/
theorem absApproxError_one : absApproxError 1 = 1 / 2 :=
  Polynomial.bestUniformError_absIcc_one

/-- Exact degree-`2` best uniform error `γ_2 = 1 / 8`. -/
theorem absApproxError_two : absApproxError 2 = 1 / 8 :=
  Polynomial.bestUniformError_absIcc_two

/-- Exact degree-`3` best uniform error `γ_3 = 1 / 8`. -/
theorem absApproxError_three : absApproxError 3 = 1 / 8 :=
  Polynomial.bestUniformError_absIcc_three

/-- Even-parity degree reduction `γ_{2n+1} = γ_{2n}`. -/
theorem absApproxError_two_mul_add_one (n : ℕ) :
    absApproxError (2 * n + 1) = absApproxError (2 * n) :=
  Polynomial.bestUniformError_absIcc_two_mul_add_one n

private lemma one_div_four_one_add_sqrt_two_le_one_fourth :
    1 / (4 * (1 + √2)) ≤ (1 / 4 : ℝ) := by
  have hs : (0 : ℝ) < √2 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma one_div_four_one_add_sqrt_two_le_mul_absApproxError {j : ℕ} (hj : 1 ≤ j) :
    1 / (4 * (1 + √2)) ≤ (j : ℝ) * absApproxError j := by
  have hbase : 1 / (4 * (1 + √2)) ≤ (1 / 4 : ℝ) := one_div_four_one_add_sqrt_two_le_one_fourth
  by_cases hj4 : j < 4
  · interval_cases j
    · rw [absApproxError_one]; push_cast; linarith
    · rw [absApproxError_two]; push_cast; linarith
    · rw [absApproxError_three]; push_cast; linarith
  · push Not at hj4
    rcases Nat.even_or_odd j with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hn : 1 ≤ n := by omega
      have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hbern := Polynomial.lt_bestUniformError_absIcc_two_mul hn
      rw [← absApproxError_def] at hbern
      have hmul : (2 * (n : ℝ)) / (4 * (1 + √2) * (2 * (n : ℝ) - 1)) ≤
          ((n + n : ℕ) : ℝ) * absApproxError (n + n) := by
        have h1 := mul_le_mul_of_nonneg_left hbern.le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
        have hcast : ((n + n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
        have heq : n + n = 2 * n := by omega
        rw [hcast, heq]
        linarith [show 2 * (n : ℝ) * (1 / (4 * (1 + √2) * (2 * (n : ℝ) - 1))) =
          (2 * (n : ℝ)) / (4 * (1 + √2) * (2 * (n : ℝ) - 1)) by ring]
      refine le_trans ?_ hmul
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < 4 * (1 + √2) by positivity]
    · have hn : 1 ≤ n := by omega
      have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hbern := Polynomial.lt_bestUniformError_absIcc_two_mul hn
      rw [← absApproxError_def, ← absApproxError_two_mul_add_one] at hbern
      have hmul : (2 * (n : ℝ) + 1) / (4 * (1 + √2) * (2 * (n : ℝ) - 1)) ≤
          ((2 * n + 1 : ℕ) : ℝ) * absApproxError (2 * n + 1) := by
        have h1 := mul_le_mul_of_nonneg_left hbern.le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)
        have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith [show (2 * (n : ℝ) + 1) * (1 / (4 * (1 + √2) * (2 * (n : ℝ) - 1))) =
          (2 * (n : ℝ) + 1) / (4 * (1 + √2) * (2 * (n : ℝ) - 1)) by ring]
      refine le_trans ?_ hmul
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < 4 * (1 + √2) by positivity]

/-- The Bernstein approximation constant `a_⋆ := inf_{j ≥ 1} j * γ_j` for `|x|` on `[-1, 1]`. -/
noncomputable def bernsteinAbsConst : ℝ :=
  sInf {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ r = (j : ℝ) * absApproxError j}

/-- Definitional unfolding of `bernsteinAbsConst`. -/
theorem bernsteinAbsConst_def :
    bernsteinAbsConst = sInf {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ r = (j : ℝ) * absApproxError j} := by
  rfl

/-- Explicit Bernstein lower bound `1 / (4 * (1 + √2)) ≤ a_⋆`. -/
theorem one_div_four_one_add_sqrt_two_le_bernsteinAbsConst :
    1 / (4 * (1 + √2)) ≤ bernsteinAbsConst := by
  rw [bernsteinAbsConst_def]
  refine le_csInf ⟨(1 : ℕ) * absApproxError 1, 1, le_rfl, rfl⟩ ?_
  rintro r ⟨j, hj, rfl⟩
  exact one_div_four_one_add_sqrt_two_le_mul_absApproxError hj

/-- Strict positivity `0 < a_⋆` of the Bernstein approximation constant. -/
theorem bernsteinAbsConst_pos : 0 < bernsteinAbsConst :=
  lt_of_lt_of_le (by positivity) one_div_four_one_add_sqrt_two_le_bernsteinAbsConst

/-- For every `j ≥ 1`, `a_⋆ ≤ j * γ_j`. -/
theorem bernsteinAbsConst_le_mul_absApproxError {j : ℕ} (hj : 1 ≤ j) :
    bernsteinAbsConst ≤ (j : ℝ) * absApproxError j := by
  rw [bernsteinAbsConst_def]
  refine csInf_le ⟨0, ?_⟩ ⟨j, hj, rfl⟩
  rintro r ⟨k, hk, rfl⟩
  exact mul_nonneg (Nat.cast_nonneg k) (absApproxError_nonneg k)

/-- Universal inverse-degree lower bound `a_⋆ / j ≤ γ_j` for every `j ≥ 1`. -/
theorem bernsteinAbsConst_div_le_absApproxError {j : ℕ} (hj : 1 ≤ j) :
    bernsteinAbsConst / (j : ℝ) ≤ absApproxError j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  exact (div_le_iff₀ hj_pos).mpr (by linarith [bernsteinAbsConst_le_mul_absApproxError hj])

/-- Upper bound `a_⋆ ≤ 1 / 4` witnessed at degree `j = 2`. -/
theorem bernsteinAbsConst_le_one_fourth : bernsteinAbsConst ≤ 1 / 4 := by
  have h := bernsteinAbsConst_le_mul_absApproxError (j := 2) (by omega)
  rw [absApproxError_two] at h
  norm_num at h
  exact h

end BernsteinConstant

/-! ### 2. Universal Constants for the Rare-Refresh Checkerboard -/

section UniversalConstants

/-- Accuracy threshold constant `c_acc := exp(-320 / 49) * a_⋆ / 128`. -/
noncomputable def cAcc : ℝ :=
  Real.exp (-320 / 49) * bernsteinAbsConst / 128

/-- Definitional unfolding of `cAcc`. -/
theorem cAcc_def : cAcc = Real.exp (-320 / 49) * bernsteinAbsConst / 128 := by
  rfl

/-- Strict positivity `0 < c_acc`. -/
theorem cAcc_pos : 0 < cAcc := by
  rw [cAcc_def]
  have ha := bernsteinAbsConst_pos
  positivity

/-- Size threshold constant `C_size := 8 * log 80 / a_⋆^2`. -/
noncomputable def cSize : ℝ :=
  8 * Real.log 80 / bernsteinAbsConst ^ 2

/-- Definitional unfolding of `cSize`. -/
theorem cSize_def : cSize = 8 * Real.log 80 / bernsteinAbsConst ^ 2 := by
  rfl

/-- Strict positivity `0 < C_size`. -/
theorem cSize_pos : 0 < cSize := by
  rw [cSize_def]
  have ha := bernsteinAbsConst_pos
  have hlog : 0 < Real.log 80 := Real.log_pos (by norm_num)
  positivity

/-- Information lower-bound constant
`c_inf := ((16 / 5) * exp(-320 / 99))^2 * a_⋆^2 * (1 - 10^{-4}) / (2^{15} * exp 1)`. -/
noncomputable def cInf : ℝ :=
  ((16 / 5 : ℝ) * Real.exp (-320 / 99)) ^ 2 * bernsteinAbsConst ^ 2 *
    (1 - 1 / 10000) / (2 ^ 15 * Real.exp 1)

/-- Definitional unfolding of `cInf`. -/
theorem cInf_def :
    cInf = ((16 / 5 : ℝ) * Real.exp (-320 / 99)) ^ 2 * bernsteinAbsConst ^ 2 *
      (1 - 1 / 10000) / (2 ^ 15 * Real.exp 1) := by
  rfl

/-- Strict positivity `0 < c_inf`. -/
theorem cInf_pos : 0 < cInf := by
  rw [cInf_def]
  have ha := bernsteinAbsConst_pos
  positivity

end UniversalConstants

/-! ### 3. Symmetric Moment-Matching Construction on `[-1, 1]` -/

section MomentMatchingMeasures

private lemma exists_absEquiosc (ℓ : ℕ) :
    ∃ (p : ℝ[X]) (x : Fin (ℓ + 2) → ℝ) (σ : ℝ),
      p ∈ Polynomial.degreeLE ℝ ℓ ∧
      (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) ∧
      StrictMono x ∧
      (σ = 1 ∨ σ = -1) ∧
      ∀ k : Fin (ℓ + 2), |x k| - p.eval (x k) = σ * (-1) ^ (k : ℕ) * absApproxError ℓ := by
  obtain ⟨p, hp, hperr⟩ :=
    Polynomial.exists_bestUniformApproximant (-1) 1 ℓ ContinuousMap.absIcc
  have heq := (Polynomial.bestUniformError_eq_norm_iff_isEquioscillatingOn
    (by norm_num : (-1 : ℝ) < 1) ℓ ContinuousMap.absIcc hp).mp hperr
  obtain ⟨_, x, hx, σ, hx_mono, hσ, halt⟩ := Polynomial.isEquioscillatingOn_iff.mp heq
  refine ⟨p, x, σ, hp, hx, hx_mono, hσ, fun k ↦ ?_⟩
  have hk := halt k
  rw [hperr, ← absApproxError_def] at hk
  simpa [ContinuousMap.sub_apply, ContinuousMap.absIcc_apply,
    Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply] using hk

private noncomputable def absEquioscPoly (ℓ : ℕ) : ℝ[X] :=
  (exists_absEquiosc ℓ).choose

private noncomputable def absEquioscNodes (ℓ : ℕ) : Fin (ℓ + 2) → ℝ :=
  (exists_absEquiosc ℓ).choose_spec.choose

private noncomputable def absEquioscSign (ℓ : ℕ) : ℝ :=
  (exists_absEquiosc ℓ).choose_spec.choose_spec.choose

private lemma absEquioscPoly_mem_degreeLE (ℓ : ℕ) :
    absEquioscPoly ℓ ∈ Polynomial.degreeLE ℝ ℓ :=
  (exists_absEquiosc ℓ).choose_spec.choose_spec.choose_spec.1

private lemma absEquioscNodes_mem_Icc (ℓ : ℕ) (k : Fin (ℓ + 2)) :
    absEquioscNodes ℓ k ∈ Set.Icc (-1 : ℝ) 1 :=
  (exists_absEquiosc ℓ).choose_spec.choose_spec.choose_spec.2.1 k

private lemma absEquioscNodes_strictMono (ℓ : ℕ) :
    StrictMono (absEquioscNodes ℓ) :=
  (exists_absEquiosc ℓ).choose_spec.choose_spec.choose_spec.2.2.1

private lemma absEquioscSign_eq_one_or_neg_one (ℓ : ℕ) :
    absEquioscSign ℓ = 1 ∨ absEquioscSign ℓ = -1 :=
  (exists_absEquiosc ℓ).choose_spec.choose_spec.choose_spec.2.2.2.1

private lemma absEquiosc_spec (ℓ : ℕ) (k : Fin (ℓ + 2)) :
    |absEquioscNodes ℓ k| - (absEquioscPoly ℓ).eval (absEquioscNodes ℓ k) =
      absEquioscSign ℓ * (-1) ^ (k : ℕ) * absApproxError ℓ :=
  (exists_absEquiosc ℓ).choose_spec.choose_spec.choose_spec.2.2.2.2 k

private noncomputable def eqWeight (ℓ : ℕ) (k : Fin (ℓ + 2)) : ℝ :=
  Polynomial.remezConvexWeight (absEquioscNodes ℓ) k

private lemma eqWeight_pos (ℓ : ℕ) (k : Fin (ℓ + 2)) : 0 < eqWeight ℓ k :=
  Polynomial.remezConvexWeight_pos (absEquioscNodes_strictMono ℓ) k

private lemma sum_eqWeight (ℓ : ℕ) : ∑ k : Fin (ℓ + 2), eqWeight ℓ k = 1 :=
  Polynomial.sum_remezConvexWeight (absEquioscNodes_strictMono ℓ)

private lemma sum_eqWeight_mul_negOnePow_eval_eq_zero (ℓ : ℕ) {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLE ℝ ℓ) :
    ∑ k : Fin (ℓ + 2), eqWeight ℓ k * (-1) ^ (k : ℕ) * q.eval (absEquioscNodes ℓ k) = 0 := by
  have h1 := Polynomial.remezLevel_eq (-1) 1 ℓ ContinuousMap.absIcc (absEquioscNodes ℓ)
    (absEquioscNodes_strictMono ℓ) (absEquioscNodes_mem_Icc ℓ)
  have h2 := Polynomial.remezLevel_eq_sum_sub_eval (-1) 1 ℓ ContinuousMap.absIcc
    (absEquioscNodes ℓ) (absEquioscNodes_strictMono ℓ) (absEquioscNodes_mem_Icc ℓ) hq
  have hdiff : ∑ k : Fin (ℓ + 2),
      Polynomial.remezConvexWeight (absEquioscNodes ℓ) k * (-1) ^ (k : ℕ) *
        (ContinuousMap.absIcc ⟨absEquioscNodes ℓ k, absEquioscNodes_mem_Icc ℓ k⟩ -
          q.eval (absEquioscNodes ℓ k)) =
      ∑ k : Fin (ℓ + 2),
        Polynomial.remezConvexWeight (absEquioscNodes ℓ) k * (-1) ^ (k : ℕ) *
          ContinuousMap.absIcc ⟨absEquioscNodes ℓ k, absEquioscNodes_mem_Icc ℓ k⟩ := by
    rw [← h2, ← h1]
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff
  change ∑ k : Fin (ℓ + 2),
      Polynomial.remezConvexWeight (absEquioscNodes ℓ) k * (-1) ^ (k : ℕ) *
        q.eval (absEquioscNodes ℓ k) = 0
  linarith

private def evenIndices (ℓ : ℕ) : Finset (Fin (ℓ + 2)) :=
  Finset.univ.filter fun k : Fin (ℓ + 2) ↦ Even (k : ℕ)

private def oddIndices (ℓ : ℕ) : Finset (Fin (ℓ + 2)) :=
  Finset.univ.filter fun k : Fin (ℓ + 2) ↦ Odd (k : ℕ)

private lemma sum_even_add_sum_odd {ℓ : ℕ} (g : Fin (ℓ + 2) → ℝ) :
    (∑ k ∈ evenIndices ℓ, g k) + (∑ k ∈ oddIndices ℓ, g k) = ∑ k : Fin (ℓ + 2), g k := by
  have hodd : oddIndices ℓ = Finset.univ.filter fun k : Fin (ℓ + 2) ↦ ¬ Even (k : ℕ) := by
    ext k; simp [oddIndices, Nat.not_even_iff_odd]
  rw [evenIndices, hodd]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (ℓ + 2) ↦ Even (k : ℕ)) g

private lemma sum_evenIndices_eqWeight (ℓ : ℕ) :
    ∑ k ∈ evenIndices ℓ, eqWeight ℓ k = 1 / 2 := by
  have htot : (∑ k ∈ evenIndices ℓ, eqWeight ℓ k) + (∑ k ∈ oddIndices ℓ, eqWeight ℓ k) = 1 := by
    rw [sum_even_add_sum_odd, sum_eqWeight]
  have h1 : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ ℓ :=
    Polynomial.mem_degreeLE.mpr (by simp)
  have horth := sum_eqWeight_mul_negOnePow_eval_eq_zero ℓ h1
  simp only [Polynomial.eval_one, mul_one] at horth
  rw [← sum_even_add_sum_odd] at horth
  have heven : ∑ k ∈ evenIndices ℓ, eqWeight ℓ k * (-1 : ℝ) ^ (k : ℕ) =
      ∑ k ∈ evenIndices ℓ, eqWeight ℓ k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_even : Even (k : ℕ) := (Finset.mem_filter.mp hk).2
    rw [hk_even.neg_one_pow, mul_one]
  have hodd : ∑ k ∈ oddIndices ℓ, eqWeight ℓ k * (-1 : ℝ) ^ (k : ℕ) =
      - ∑ k ∈ oddIndices ℓ, eqWeight ℓ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_odd : Odd (k : ℕ) := (Finset.mem_filter.mp hk).2
    rw [hk_odd.neg_one_pow, mul_neg_one]
  rw [heven, hodd] at horth
  linarith

private lemma sum_oddIndices_eqWeight (ℓ : ℕ) :
    ∑ k ∈ oddIndices ℓ, eqWeight ℓ k = 1 / 2 := by
  have htot : (∑ k ∈ evenIndices ℓ, eqWeight ℓ k) + (∑ k ∈ oddIndices ℓ, eqWeight ℓ k) = 1 := by
    rw [sum_even_add_sum_odd, sum_eqWeight]
  linarith [sum_evenIndices_eqWeight ℓ]

private noncomputable def diracSum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y : ι → ℝ) :
    Measure ℝ :=
  ∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (y i)

private lemma diracSum_univ {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (y : ι → ℝ) :
    diracSum s a y Set.univ = ENNReal.ofReal (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diracSum]
  | insert i s hi ih =>
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hsum_nonneg : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg has
    rw [diracSum, Finset.sum_insert hi, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, Finset.sum_insert hi, ENNReal.ofReal_add hai hsum_nonneg]
    exact congrArg (ENNReal.ofReal (a i) + ·) (ih has)

private lemma diracSum_compl_eq_zero {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y : ι → ℝ)
    {E : Set ℝ} (hEm : MeasurableSet E) (hE : ∀ i ∈ s, y i ∈ E) :
    diracSum s a y Eᶜ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diracSum]
  | insert i s hi ih =>
    have hyi : y i ∉ Eᶜ := not_not.mpr (hE i (Finset.mem_insert_self i s))
    rw [diracSum, Finset.sum_insert hi, add_apply, smul_apply,
      Measure.dirac_apply' _ hEm.compl, Set.indicator_of_notMem hyi,
      smul_eq_mul, mul_zero, zero_add]
    exact ih fun j hj ↦ hE j (Finset.mem_insert_of_mem hj)

private lemma integrable_diracSum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y : ι → ℝ)
    (f : ℝ → ℝ) :
    Integrable f (diracSum s a y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diracSum]
  | insert i s hi ih =>
    simp only [diracSum, Finset.sum_insert hi]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private lemma integral_diracSum {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (y : ι → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(diracSum s a y) = ∑ i ∈ s, a i * f (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diracSum]
  | insert i s hi ih =>
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have h1 : Integrable f (ENNReal.ofReal (a i) • Measure.dirac (y i)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable f (diracSum s a y) := integrable_diracSum s a y f
    rw [diracSum, Finset.sum_insert hi]
    change ∫ x, f x ∂(ENNReal.ofReal (a i) • Measure.dirac (y i) + diracSum s a y) = _
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal hai, smul_eq_mul, ih has, Finset.sum_insert hi]

private lemma diracSum_map_neg {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y : ι → ℝ) :
    (diracSum s a y).map Neg.neg = diracSum s a (fun i ↦ -y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diracSum]
  | insert i s hi ih =>
    have h1 : ENNReal.ofReal (a i) • Measure.dirac (-y i) +
        Measure.map Neg.neg (diracSum s a y) =
        ENNReal.ofReal (a i) • Measure.dirac (-y i) + diracSum s a (fun i ↦ -y i) :=
      congrArg (ENNReal.ofReal (a i) • Measure.dirac (-y i) + ·) ih
    rw [diracSum, Finset.sum_insert hi, Measure.map_add _ _ measurable_neg, Measure.map_smul,
      Measure.map_dirac' measurable_neg]
    · rw [diracSum] at h1
      rw [h1, diracSum, diracSum, Finset.sum_insert hi]
    · exact measurable_neg.aemeasurable

private noncomputable def symmMeasure (ν : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • (ν + ν.map Neg.neg)

private lemma symmMeasure_univ {ν : Measure ℝ} (hν : ν Set.univ = 1) :
    symmMeasure ν Set.univ = 1 := by
  have hmap : ν.map Neg.neg Set.univ = 1 := by
    rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, hν]
  rw [symmMeasure, smul_apply, add_apply, hν, hmap, smul_eq_mul, ← two_mul, ← mul_assoc]
  rw [show ENNReal.ofReal (1 / 2) * 2 = 1 by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num, one_mul]

private lemma symmMeasure_compl_Icc_eq_zero {ν : Measure ℝ}
    (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    symmMeasure ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  have hpre : Neg.neg ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ = (Set.Icc (-1 : ℝ) 1)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc]
    constructor <;> intro h ⟨h1, h2⟩ <;> exact h ⟨by linarith, by linarith⟩
  have hmap : ν.map Neg.neg (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_neg (MeasurableSet.compl measurableSet_Icc), hpre, hν]
  simp [symmMeasure, hν, hmap]

private lemma symmMeasure_map_neg (ν : Measure ℝ) :
    (symmMeasure ν).map Neg.neg = symmMeasure ν := by
  simp only [symmMeasure]
  rw [Measure.map_smul, Measure.map_add _ _ measurable_neg,
    Measure.map_map measurable_neg measurable_neg]
  · have hcomp : (Neg.neg : ℝ → ℝ) ∘ Neg.neg = id := funext neg_neg
    rw [hcomp, Measure.map_id, add_comm]
  · exact measurable_neg.aemeasurable

private noncomputable def evenBaseMeasure (ℓ : ℕ) : Measure ℝ :=
  diracSum (evenIndices ℓ) (fun k ↦ 2 * eqWeight ℓ k) (absEquioscNodes ℓ)

private noncomputable def oddBaseMeasure (ℓ : ℕ) : Measure ℝ :=
  diracSum (oddIndices ℓ) (fun k ↦ 2 * eqWeight ℓ k) (absEquioscNodes ℓ)

private lemma evenBaseMeasure_univ (ℓ : ℕ) : evenBaseMeasure ℓ Set.univ = 1 := by
  rw [evenBaseMeasure, diracSum_univ _ fun k _ ↦ by linarith [eqWeight_pos ℓ k]]
  rw [← Finset.mul_sum, sum_evenIndices_eqWeight]
  norm_num

private lemma oddBaseMeasure_univ (ℓ : ℕ) : oddBaseMeasure ℓ Set.univ = 1 := by
  rw [oddBaseMeasure, diracSum_univ _ fun k _ ↦ by linarith [eqWeight_pos ℓ k]]
  rw [← Finset.mul_sum, sum_oddIndices_eqWeight]
  norm_num

private lemma evenBaseMeasure_compl_Icc_eq_zero (ℓ : ℕ) :
    evenBaseMeasure ℓ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
  diracSum_compl_eq_zero _ _ _ measurableSet_Icc fun k _ ↦ absEquioscNodes_mem_Icc ℓ k

private lemma oddBaseMeasure_compl_Icc_eq_zero (ℓ : ℕ) :
    oddBaseMeasure ℓ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
  diracSum_compl_eq_zero _ _ _ measurableSet_Icc fun k _ ↦ absEquioscNodes_mem_Icc ℓ k

private lemma integrable_symmDirac {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y : ι → ℝ)
    (f : ℝ → ℝ) :
    Integrable f (symmMeasure (diracSum s a y)) := by
  rw [symmMeasure, diracSum_map_neg]
  exact ((integrable_diracSum s a y f).add_measure
    (integrable_diracSum s a (fun i ↦ -y i) f)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_symmDirac {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (y : ι → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(symmMeasure (diracSum s a y)) =
      ((∫ x, f x ∂(diracSum s a y)) + (∫ x, f (-x) ∂(diracSum s a y))) / 2 := by
  have h1 : Integrable f (diracSum s a y) := integrable_diracSum s a y f
  have h2 : Integrable f ((diracSum s a y).map Neg.neg) := by
    rw [diracSum_map_neg]
    exact integrable_diracSum s a (fun i ↦ -y i) f
  have hmap : ∫ x, f x ∂((diracSum s a y).map Neg.neg) = ∫ x, f (-x) ∂(diracSum s a y) := by
    rw [diracSum_map_neg, integral_diracSum s ha, integral_diracSum s ha]
  rw [symmMeasure, integral_smul_measure, integral_add_measure h1 h2, hmap,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  ring

private lemma integral_symmDirac_of_even {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (y : ι → ℝ) (f : ℝ → ℝ) (heven : ∀ x, f (-x) = f x) :
    ∫ x, f x ∂(symmMeasure (diracSum s a y)) = ∫ x, f x ∂(diracSum s a y) := by
  rw [integral_symmDirac s ha y f]
  simp_rw [heven]
  ring

private lemma integral_symmDirac_of_odd {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (y : ι → ℝ) (f : ℝ → ℝ) (hodd : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂(symmMeasure (diracSum s a y)) = 0 := by
  rw [integral_symmDirac s ha y f]
  simp_rw [hodd, integral_neg]
  ring

private lemma integral_evenBaseMeasure (ℓ : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(evenBaseMeasure ℓ) =
      ∑ k ∈ evenIndices ℓ, (2 * eqWeight ℓ k) * f (absEquioscNodes ℓ k) :=
  integral_diracSum _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]) _ f

private lemma integral_oddBaseMeasure (ℓ : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(oddBaseMeasure ℓ) =
      ∑ k ∈ oddIndices ℓ, (2 * eqWeight ℓ k) * f (absEquioscNodes ℓ k) :=
  integral_diracSum _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]) _ f

private lemma integral_evenBaseMeasure_sub_oddBaseMeasure (ℓ : ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂(evenBaseMeasure ℓ)) - (∫ x, f x ∂(oddBaseMeasure ℓ)) =
      2 * ∑ k : Fin (ℓ + 2), eqWeight ℓ k * (-1) ^ (k : ℕ) * f (absEquioscNodes ℓ k) := by
  rw [integral_evenBaseMeasure, integral_oddBaseMeasure, ← sum_even_add_sum_odd]
  have heven : ∑ k ∈ evenIndices ℓ,
      eqWeight ℓ k * (-1 : ℝ) ^ (k : ℕ) * f (absEquioscNodes ℓ k) =
      ∑ k ∈ evenIndices ℓ, eqWeight ℓ k * f (absEquioscNodes ℓ k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [((Finset.mem_filter.mp hk).2).neg_one_pow, mul_one]
  have hodd : ∑ k ∈ oddIndices ℓ,
      eqWeight ℓ k * (-1 : ℝ) ^ (k : ℕ) * f (absEquioscNodes ℓ k) =
      - ∑ k ∈ oddIndices ℓ, eqWeight ℓ k * f (absEquioscNodes ℓ k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [((Finset.mem_filter.mp hk).2).neg_one_pow]; ring
  rw [heven, hodd]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

private lemma integral_pow_evenBaseMeasure_eq_oddBaseMeasure (ℓ : ℕ) {j : ℕ} (hj : j ≤ ℓ) :
    ∫ x, x ^ j ∂(evenBaseMeasure ℓ) = ∫ x, x ^ j ∂(oddBaseMeasure ℓ) := by
  have hmon : (Polynomial.monomial j (1 : ℝ)) ∈ Polynomial.degreeLE ℝ ℓ := by
    rw [Polynomial.mem_degreeLE]
    exact (Polynomial.degree_monomial_le j (1 : ℝ)).trans (Nat.cast_le.mpr hj)
  have horth := sum_eqWeight_mul_negOnePow_eval_eq_zero ℓ hmon
  simp only [Polynomial.eval_monomial, one_mul] at horth
  have hsub := integral_evenBaseMeasure_sub_oddBaseMeasure ℓ (fun x ↦ x ^ j)
  rw [horth, mul_zero] at hsub
  linarith

private lemma integral_abs_evenBaseMeasure_sub_oddBaseMeasure (ℓ : ℕ) :
    (∫ x, |x| ∂(evenBaseMeasure ℓ)) - (∫ x, |x| ∂(oddBaseMeasure ℓ)) =
      2 * absEquioscSign ℓ * absApproxError ℓ := by
  rw [integral_evenBaseMeasure_sub_oddBaseMeasure]
  have hsplit : ∀ k : Fin (ℓ + 2),
      eqWeight ℓ k * (-1) ^ (k : ℕ) * |absEquioscNodes ℓ k| =
        eqWeight ℓ k * (-1) ^ (k : ℕ) * (absEquioscPoly ℓ).eval (absEquioscNodes ℓ k) +
          eqWeight ℓ k * (absEquioscSign ℓ * absApproxError ℓ) := fun k ↦ by
    have hk : |absEquioscNodes ℓ k| =
        (absEquioscPoly ℓ).eval (absEquioscNodes ℓ k) +
          absEquioscSign ℓ * (-1) ^ (k : ℕ) * absApproxError ℓ := by
      linarith [absEquiosc_spec ℓ k]
    rw [hk]
    have hsq : ((-1 : ℝ) ^ (k : ℕ)) * ((-1 : ℝ) ^ (k : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc eqWeight ℓ k * (-1) ^ (k : ℕ) *
          ((absEquioscPoly ℓ).eval (absEquioscNodes ℓ k) +
            absEquioscSign ℓ * (-1) ^ (k : ℕ) * absApproxError ℓ)
        = eqWeight ℓ k * (-1) ^ (k : ℕ) * (absEquioscPoly ℓ).eval (absEquioscNodes ℓ k) +
            eqWeight ℓ k *
              (((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ)) * (absEquioscSign ℓ * absApproxError ℓ)) := by
          ring
      _ = eqWeight ℓ k * (-1) ^ (k : ℕ) * (absEquioscPoly ℓ).eval (absEquioscNodes ℓ k) +
            eqWeight ℓ k * (absEquioscSign ℓ * absApproxError ℓ) := by
          rw [hsq, one_mul]
  have hp_zero := sum_eqWeight_mul_negOnePow_eval_eq_zero ℓ (absEquioscPoly_mem_degreeLE ℓ)
  change ∑ k : Fin (ℓ + 2),
      eqWeight ℓ k * (-1) ^ (k : ℕ) * (absEquioscPoly ℓ).eval (absEquioscNodes ℓ k) = 0 at hp_zero
  change 2 * ∑ k : Fin (ℓ + 2), eqWeight ℓ k * (-1) ^ (k : ℕ) * |absEquioscNodes ℓ k| = _
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hp_zero, zero_add, ← Finset.sum_mul, sum_eqWeight, one_mul]
  ring

private lemma integral_posPart_symmDirac {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (y : ι → ℝ) :
    ∫ x, max x 0 ∂(symmMeasure (diracSum s a y)) = (1 / 2 : ℝ) * ∫ x, |x| ∂(diracSum s a y) := by
  have hrew : (fun x : ℝ ↦ max x 0) = fun x : ℝ ↦ (1 / 2 : ℝ) * |x| + (1 / 2 : ℝ) * x := by
    ext x
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
    · rw [max_eq_right hx, abs_of_nonpos hx]; ring
  rw [hrew, integral_add ((integrable_symmDirac s a y _).const_mul _)
    ((integrable_symmDirac s a y _).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_symmDirac_of_even s ha y (fun x ↦ |x|) abs_neg,
    integral_symmDirac_of_odd s ha y (fun x ↦ x) (fun _ ↦ rfl)]
  ring

/-- The first symmetric moment-matching probability law `ν₀` on `[-1, 1]` at degree `ℓ`. -/
noncomputable def momentMatchMeasure₀ (ℓ : ℕ) : Measure ℝ :=
  if absEquioscSign ℓ = 1 then symmMeasure (oddBaseMeasure ℓ)
  else symmMeasure (evenBaseMeasure ℓ)

/-- The second symmetric moment-matching probability law `ν₁` on `[-1, 1]` at degree `ℓ`. -/
noncomputable def momentMatchMeasure₁ (ℓ : ℕ) : Measure ℝ :=
  if absEquioscSign ℓ = 1 then symmMeasure (evenBaseMeasure ℓ)
  else symmMeasure (oddBaseMeasure ℓ)

/-- `momentMatchMeasure₀ ℓ` is a probability measure for every `ℓ : ℕ`. -/
instance isProbabilityMeasure_momentMatchMeasure₀ (ℓ : ℕ) :
    IsProbabilityMeasure (momentMatchMeasure₀ ℓ) where
  measure_univ := by
    dsimp [momentMatchMeasure₀]
    split_ifs
    · exact symmMeasure_univ (oddBaseMeasure_univ ℓ)
    · exact symmMeasure_univ (evenBaseMeasure_univ ℓ)

/-- `momentMatchMeasure₁ ℓ` is a probability measure for every `ℓ : ℕ`. -/
instance isProbabilityMeasure_momentMatchMeasure₁ (ℓ : ℕ) :
    IsProbabilityMeasure (momentMatchMeasure₁ ℓ) where
  measure_univ := by
    dsimp [momentMatchMeasure₁]
    split_ifs
    · exact symmMeasure_univ (evenBaseMeasure_univ ℓ)
    · exact symmMeasure_univ (oddBaseMeasure_univ ℓ)

/-- `momentMatchMeasure₀ ℓ` assigns zero mass outside `Set.Icc (-1 : ℝ) 1`. -/
theorem momentMatchMeasure₀_compl_Icc_eq_zero (ℓ : ℕ) :
    momentMatchMeasure₀ ℓ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  dsimp [momentMatchMeasure₀]
  split_ifs
  · exact symmMeasure_compl_Icc_eq_zero (oddBaseMeasure_compl_Icc_eq_zero ℓ)
  · exact symmMeasure_compl_Icc_eq_zero (evenBaseMeasure_compl_Icc_eq_zero ℓ)

/-- `momentMatchMeasure₁ ℓ` assigns zero mass outside `Set.Icc (-1 : ℝ) 1`. -/
theorem momentMatchMeasure₁_compl_Icc_eq_zero (ℓ : ℕ) :
    momentMatchMeasure₁ ℓ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  dsimp [momentMatchMeasure₁]
  split_ifs
  · exact symmMeasure_compl_Icc_eq_zero (evenBaseMeasure_compl_Icc_eq_zero ℓ)
  · exact symmMeasure_compl_Icc_eq_zero (oddBaseMeasure_compl_Icc_eq_zero ℓ)

/-- `momentMatchMeasure₀ ℓ` assigns full probability `1` to `Set.Icc (-1 : ℝ) 1`. -/
theorem momentMatchMeasure₀_Icc_eq_one (ℓ : ℕ) :
    momentMatchMeasure₀ ℓ (Set.Icc (-1 : ℝ) 1) = 1 := by
  have h := prob_compl_eq_zero_iff (μ := momentMatchMeasure₀ ℓ) (s := Set.Icc (-1 : ℝ) 1)
    measurableSet_Icc
  exact h.mp (momentMatchMeasure₀_compl_Icc_eq_zero ℓ)

/-- `momentMatchMeasure₁ ℓ` assigns full probability `1` to `Set.Icc (-1 : ℝ) 1`. -/
theorem momentMatchMeasure₁_Icc_eq_one (ℓ : ℕ) :
    momentMatchMeasure₁ ℓ (Set.Icc (-1 : ℝ) 1) = 1 := by
  have h := prob_compl_eq_zero_iff (μ := momentMatchMeasure₁ ℓ) (s := Set.Icc (-1 : ℝ) 1)
    measurableSet_Icc
  exact h.mp (momentMatchMeasure₁_compl_Icc_eq_zero ℓ)

/-- `momentMatchMeasure₀ ℓ` is symmetric under negation `x ↦ -x`. -/
theorem map_neg_momentMatchMeasure₀ (ℓ : ℕ) :
    (momentMatchMeasure₀ ℓ).map Neg.neg = momentMatchMeasure₀ ℓ := by
  dsimp [momentMatchMeasure₀]
  split_ifs <;> exact symmMeasure_map_neg _

/-- `momentMatchMeasure₁ ℓ` is symmetric under negation `x ↦ -x`. -/
theorem map_neg_momentMatchMeasure₁ (ℓ : ℕ) :
    (momentMatchMeasure₁ ℓ).map Neg.neg = momentMatchMeasure₁ ℓ := by
  dsimp [momentMatchMeasure₁]
  split_ifs <;> exact symmMeasure_map_neg _

/-- Every real-valued function is Bochner integrable with respect to `momentMatchMeasure₀ ℓ`. -/
theorem integrable_of_momentMatchMeasure₀ (ℓ : ℕ) (f : ℝ → ℝ) :
    Integrable f (momentMatchMeasure₀ ℓ) := by
  dsimp [momentMatchMeasure₀]
  split_ifs
  · exact integrable_symmDirac _ _ _ f
  · exact integrable_symmDirac _ _ _ f

/-- Every real-valued function is Bochner integrable with respect to `momentMatchMeasure₁ ℓ`. -/
theorem integrable_of_momentMatchMeasure₁ (ℓ : ℕ) (f : ℝ → ℝ) :
    Integrable f (momentMatchMeasure₁ ℓ) := by
  dsimp [momentMatchMeasure₁]
  split_ifs
  · exact integrable_symmDirac _ _ _ f
  · exact integrable_symmDirac _ _ _ f

/-- Every odd function has zero expectation under `momentMatchMeasure₀ ℓ`. -/
theorem integral_momentMatchMeasure₀_eq_zero_of_odd (ℓ : ℕ) {f : ℝ → ℝ}
    (hodd : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂(momentMatchMeasure₀ ℓ) = 0 := by
  dsimp [momentMatchMeasure₀]
  split_ifs
  · exact integral_symmDirac_of_odd _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]) _ f hodd
  · exact integral_symmDirac_of_odd _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]) _ f hodd

/-- Every odd function has zero expectation under `momentMatchMeasure₁ ℓ`. -/
theorem integral_momentMatchMeasure₁_eq_zero_of_odd (ℓ : ℕ) {f : ℝ → ℝ}
    (hodd : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂(momentMatchMeasure₁ ℓ) = 0 := by
  dsimp [momentMatchMeasure₁]
  split_ifs
  · exact integral_symmDirac_of_odd _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]) _ f hodd
  · exact integral_symmDirac_of_odd _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]) _ f hodd

/-- `momentMatchMeasure₀ ℓ` has mean zero. -/
theorem integral_id_momentMatchMeasure₀ (ℓ : ℕ) :
    ∫ x, x ∂(momentMatchMeasure₀ ℓ) = 0 :=
  integral_momentMatchMeasure₀_eq_zero_of_odd ℓ fun _ ↦ rfl

/-- `momentMatchMeasure₁ ℓ` has mean zero. -/
theorem integral_id_momentMatchMeasure₁ (ℓ : ℕ) :
    ∫ x, x ∂(momentMatchMeasure₁ ℓ) = 0 :=
  integral_momentMatchMeasure₁_eq_zero_of_odd ℓ fun _ ↦ rfl

/-- `momentMatchMeasure₀ ℓ` and `momentMatchMeasure₁ ℓ` have identical moments `E[Z^j]` for all
degrees `j ≤ ℓ`. -/
theorem integral_pow_momentMatchMeasure₀_eq (ℓ : ℕ) {j : ℕ} (hj : j ≤ ℓ) :
    ∫ x, x ^ j ∂(momentMatchMeasure₀ ℓ) = ∫ x, x ^ j ∂(momentMatchMeasure₁ ℓ) := by
  rcases Nat.even_or_odd j with hj_even | hj_odd
  · have hpow_even : ∀ x : ℝ, (-x) ^ j = x ^ j := fun x ↦ hj_even.neg_pow x
    have hbase := integral_pow_evenBaseMeasure_eq_oddBaseMeasure ℓ hj
    dsimp [momentMatchMeasure₀, momentMatchMeasure₁]
    split_ifs
    · rw [oddBaseMeasure, evenBaseMeasure,
        integral_symmDirac_of_even _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]) _
          (fun x ↦ x ^ j) hpow_even,
        integral_symmDirac_of_even _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]) _
          (fun x ↦ x ^ j) hpow_even]
      exact hbase.symm
    · rw [evenBaseMeasure, oddBaseMeasure,
        integral_symmDirac_of_even _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]) _
          (fun x ↦ x ^ j) hpow_even,
        integral_symmDirac_of_even _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]) _
          (fun x ↦ x ^ j) hpow_even]
      exact hbase
  · have hpow_odd : ∀ x : ℝ, (-x) ^ j = -x ^ j := fun x ↦ hj_odd.neg_pow x
    have h0 := integral_momentMatchMeasure₀_eq_zero_of_odd ℓ hpow_odd
    have h1 := integral_momentMatchMeasure₁_eq_zero_of_odd ℓ hpow_odd
    exact h0.trans h1.symm

/-- Exact positive-part hinge separation `E_{ν₁}[Z_+] - E_{ν₀}[Z_+] = γ_ℓ`. -/
theorem integral_posPart_momentMatchMeasure₁_sub_momentMatchMeasure₀ (ℓ : ℕ) :
    (∫ x, max x 0 ∂(momentMatchMeasure₁ ℓ)) - (∫ x, max x 0 ∂(momentMatchMeasure₀ ℓ)) =
      absApproxError ℓ := by
  have habs_diff := integral_abs_evenBaseMeasure_sub_oddBaseMeasure ℓ
  dsimp [momentMatchMeasure₀, momentMatchMeasure₁]
  rcases absEquioscSign_eq_one_or_neg_one ℓ with hσ1 | hσm1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hσ1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hσ1 h),
      evenBaseMeasure, oddBaseMeasure,
      integral_posPart_symmDirac _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]),
      integral_posPart_symmDirac _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k])]
    rw [hσ1] at habs_diff
    change (1 / 2 : ℝ) * ∫ x, |x| ∂(evenBaseMeasure ℓ) -
      (1 / 2 : ℝ) * ∫ x, |x| ∂(oddBaseMeasure ℓ) = _
    linarith
  · have hne : absEquioscSign ℓ ≠ 1 := by rw [hσm1]; norm_num
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      evenBaseMeasure, oddBaseMeasure,
      integral_posPart_symmDirac _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k]),
      integral_posPart_symmDirac _ (fun k _ ↦ by linarith [eqWeight_pos ℓ k])]
    rw [hσm1] at habs_diff
    change (1 / 2 : ℝ) * ∫ x, |x| ∂(oddBaseMeasure ℓ) -
      (1 / 2 : ℝ) * ∫ x, |x| ∂(evenBaseMeasure ℓ) = _
    linarith

/-- Combined positive-part hinge separation and Bernstein lower bound
`E_{ν₁}[Z_+] - E_{ν₀}[Z_+] = γ_ℓ ≥ a_⋆ / ℓ` for every `1 ≤ ℓ`. -/
theorem integral_posPart_momentMatchMeasure₁_sub_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    bernsteinAbsConst / (ℓ : ℝ) ≤
      (∫ x, max x 0 ∂(momentMatchMeasure₁ ℓ)) - (∫ x, max x 0 ∂(momentMatchMeasure₀ ℓ)) := by
  rw [integral_posPart_momentMatchMeasure₁_sub_momentMatchMeasure₀]
  exact bernsteinAbsConst_div_le_absApproxError hℓ

/-- `momentMatchMeasure₀ ℓ` is supported on a finite subset of `Set.Icc (-1 : ℝ) 1`. -/
theorem exists_finset_support_momentMatchMeasure₀ (ℓ : ℕ) :
    ∃ S : Finset ℝ,
      (∀ x ∈ S, x ∈ Set.Icc (-1 : ℝ) 1) ∧ momentMatchMeasure₀ ℓ (S : Set ℝ)ᶜ = 0 := by
  let S : Finset ℝ :=
    Finset.univ.image (absEquioscNodes ℓ) ∪ Finset.univ.image (fun k ↦ -absEquioscNodes ℓ k)
  refine ⟨S, fun y hy ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hy with hy1 | hy2
    · rcases Finset.mem_image.mp hy1 with ⟨k, _, rfl⟩
      exact absEquioscNodes_mem_Icc ℓ k
    · rcases Finset.mem_image.mp hy2 with ⟨k, _, rfl⟩
      exact ⟨by linarith [(absEquioscNodes_mem_Icc ℓ k).2],
        by linarith [(absEquioscNodes_mem_Icc ℓ k).1]⟩
  · have hpre : Neg.neg ⁻¹' (S : Set ℝ)ᶜ = (S : Set ℝ)ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h hex
        apply h
        rcases hex with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact Or.inr ⟨k, by linarith⟩
        · exact Or.inl ⟨k, by linarith⟩
      · intro h hex
        apply h
        rcases hex with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact Or.inr ⟨k, by linarith⟩
        · exact Or.inl ⟨k, by linarith⟩
    have hsub : ∀ k : Fin (ℓ + 2), absEquioscNodes ℓ k ∈ (S : Set ℝ) := fun k ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    have heven0 : evenBaseMeasure ℓ (S : Set ℝ)ᶜ = 0 :=
      diracSum_compl_eq_zero _ _ _ S.measurableSet fun k _ ↦ hsub k
    have hodd0 : oddBaseMeasure ℓ (S : Set ℝ)ᶜ = 0 :=
      diracSum_compl_eq_zero _ _ _ S.measurableSet fun k _ ↦ hsub k
    dsimp [momentMatchMeasure₀]
    split_ifs
    · have hmap : (oddBaseMeasure ℓ).map Neg.neg (S : Set ℝ)ᶜ = 0 := by
        rw [Measure.map_apply measurable_neg (MeasurableSet.compl S.measurableSet), hpre, hodd0]
      simp [symmMeasure, hodd0, hmap]
    · have hmap : (evenBaseMeasure ℓ).map Neg.neg (S : Set ℝ)ᶜ = 0 := by
        rw [Measure.map_apply measurable_neg (MeasurableSet.compl S.measurableSet), hpre, heven0]
      simp [symmMeasure, heven0, hmap]

/-- `momentMatchMeasure₁ ℓ` is supported on a finite subset of `Set.Icc (-1 : ℝ) 1`. -/
theorem exists_finset_support_momentMatchMeasure₁ (ℓ : ℕ) :
    ∃ S : Finset ℝ,
      (∀ x ∈ S, x ∈ Set.Icc (-1 : ℝ) 1) ∧ momentMatchMeasure₁ ℓ (S : Set ℝ)ᶜ = 0 := by
  let S : Finset ℝ :=
    Finset.univ.image (absEquioscNodes ℓ) ∪ Finset.univ.image (fun k ↦ -absEquioscNodes ℓ k)
  refine ⟨S, fun y hy ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hy with hy1 | hy2
    · rcases Finset.mem_image.mp hy1 with ⟨k, _, rfl⟩
      exact absEquioscNodes_mem_Icc ℓ k
    · rcases Finset.mem_image.mp hy2 with ⟨k, _, rfl⟩
      exact ⟨by linarith [(absEquioscNodes_mem_Icc ℓ k).2],
        by linarith [(absEquioscNodes_mem_Icc ℓ k).1]⟩
  · have hpre : Neg.neg ⁻¹' (S : Set ℝ)ᶜ = (S : Set ℝ)ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h hex
        apply h
        rcases hex with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact Or.inr ⟨k, by linarith⟩
        · exact Or.inl ⟨k, by linarith⟩
      · intro h hex
        apply h
        rcases hex with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact Or.inr ⟨k, by linarith⟩
        · exact Or.inl ⟨k, by linarith⟩
    have hsub : ∀ k : Fin (ℓ + 2), absEquioscNodes ℓ k ∈ (S : Set ℝ) := fun k ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    have heven0 : evenBaseMeasure ℓ (S : Set ℝ)ᶜ = 0 :=
      diracSum_compl_eq_zero _ _ _ S.measurableSet fun k _ ↦ hsub k
    have hodd0 : oddBaseMeasure ℓ (S : Set ℝ)ᶜ = 0 :=
      diracSum_compl_eq_zero _ _ _ S.measurableSet fun k _ ↦ hsub k
    dsimp [momentMatchMeasure₁]
    split_ifs
    · have hmap : (evenBaseMeasure ℓ).map Neg.neg (S : Set ℝ)ᶜ = 0 := by
        rw [Measure.map_apply measurable_neg (MeasurableSet.compl S.measurableSet), hpre, heven0]
      simp [symmMeasure, heven0, hmap]
    · have hmap : (oddBaseMeasure ℓ).map Neg.neg (S : Set ℝ)ᶜ = 0 := by
        rw [Measure.map_apply measurable_neg (MeasurableSet.compl S.measurableSet), hpre, hodd0]
      simp [symmMeasure, hodd0, hmap]

end MomentMatchingMeasures

end Papers.arxiv_2610_10860
end
