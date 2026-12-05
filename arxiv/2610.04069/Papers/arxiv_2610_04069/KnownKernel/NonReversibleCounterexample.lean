module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Papers.arxiv_2610_04069.KnownKernel.CLTAndSummability
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.MarkovChain.Period

import PaperLib.Probability.MonteCarlo.Ergodicity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Known-Kernel Look-Ahead Estimators: Non-Reversible Counterexample (Theorem 2.1, Part 3)

Formalizes Theorem 2.1, part 3 (`thm:monotone-amse` / `sssec:counterexample` in
`sec-theory-known-kernel.tex` and `appendix1.tex`, lines 658–671) in `arXiv:2610.04069v1`:

* **Counterexample chain** (`counterKernel`, `counterPi`): the 3-state Markov kernel on `Fin 3`
  with transition matrix `[[0, 1, 0], [0, 1/10, 9/10], [1, 0, 0]]` and stationary law
  `(9/28, 10/28, 9/28)`.
* **Ergodic and structural properties**: `isIrreducible_counterKernel`,
  `isAperiodic_counterKernel`, `isPositiveRecurrent_counterKernel`, `invariant_counterKernel`,
  `isDoeblinMinorized_counterKernel_pow_four`, `isUniformlyErgodic_counterKernel`, and
  `not_isReversible_counterKernel`.
* **Exact asymptotic variances via Poisson coboundaries**: `tsum_ptLagCov_eq_of_coboundary`,
  `asymptoticVarPt_eq_of_coboundary`, `counterCoboundary`, `asymptoticVarPt_counterKernel_one`,
  `asymptoticVarPt_counterKernel_two`, `tsum_asymptoticVarPt_counterKernel_one`, and
  `tsum_asymptoticVarPt_counterKernel_two` (`549 / 27440 < 13851 / 686000`).
* **Theorem 2.1, part 3**: `thm_2_1_nonreversible_counterexample`, showing strict increase of
  asymptotic variance and asymptotic MSE from `k = 1` to `k = 2`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Transition Kernel and Stationary Distribution -/

section ModelDefinitions

/-- Transition matrix entries `P(y | x)` for the 3-state non-reversible counterexample in
`appendix1.tex:660-666`. -/
def counterEntry (x y : Fin 3) : ℝ≥0 :=
  match x, y with
  | 0, 0 => 0 | 0, 1 => 1      | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 1 / 10 | 1, 2 => 9 / 10
  | 2, 0 => 1 | 2, 1 => 0      | 2, 2 => 0

/-- Definitional unfolding of `counterEntry`. -/
theorem counterEntry_def (x y : Fin 3) :
    counterEntry x y =
      match x, y with
      | 0, 0 => 0 | 0, 1 => 1      | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 / 10 | 1, 2 => 9 / 10
      | 2, 0 => 1 | 2, 1 => 0      | 2, 2 => 0 := by rfl

private lemma counterEntry_row_sum (i : Fin 3) :
    ∑ j : Fin 3, (Matrix.of counterEntry) i j = 1 := by
  fin_cases i
  · simp [Fin.sum_univ_three, counterEntry]
  · simp only [Fin.sum_univ_three, Matrix.of_apply, counterEntry]
    norm_num
  · simp [Fin.sum_univ_three, counterEntry]

private def counterStochastic : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨Matrix.of counterEntry, Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun _ _ ↦ bot_le, counterEntry_row_sum⟩⟩

/-- Three-state non-reversible Markov transition kernel `counterKernel` on `Fin 3`. -/
def counterKernel : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel counterStochastic

/-- Definitional unfolding of `counterKernel`. -/
theorem counterKernel_def :
    counterKernel = Matrix.rowStochastic.toKernel
      ⟨Matrix.of counterEntry, Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ bot_le, fun i ↦ by
        fin_cases i
        · simp [Fin.sum_univ_three, counterEntry]
        · simp only [Fin.sum_univ_three, Matrix.of_apply, counterEntry]
          norm_num
        · simp [Fin.sum_univ_three, counterEntry]⟩⟩ := by rfl

instance instIsMarkovKernelCounterKernel : IsMarkovKernel counterKernel :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel counterStochastic))

/-- Singleton transition mass `(counterKernel x) {y}` in `ℝ≥0∞`. -/
@[simp]
theorem counterKernel_apply_singleton (x y : Fin 3) :
    counterKernel x {y} = (counterEntry x y : ℝ≥0∞) :=
  (Matrix.rowStochastic.toKernel_apply_singleton counterStochastic x y).trans rfl

/-- Real singleton transition probability `(counterKernel x).real {y}`. -/
@[simp]
theorem counterKernel_apply_singleton_real (x y : Fin 3) :
    (counterKernel x).real {y} = (counterEntry x y : ℝ) := by
  rw [Measure.real, counterKernel_apply_singleton, ENNReal.coe_toReal]

/-- Stationary weights `(9/28, 10/28, 9/28)` of `counterKernel`. -/
def counterPiWeight : Fin 3 → ℝ≥0
  | 0 => 9 / 28 | 1 => 10 / 28 | 2 => 9 / 28

/-- Definitional unfolding of `counterPiWeight`. -/
theorem counterPiWeight_def (x : Fin 3) :
    counterPiWeight x =
      match x with
      | 0 => 9 / 28 | 1 => 10 / 28 | 2 => 9 / 28 := by
  fin_cases x <;> rfl

/-- Stationary probability distribution `counterPi` on `Fin 3` with weights
`(9/28, 10/28, 9/28)`. -/
def counterPi : Measure (Fin 3) :=
  (PMF.ofFintype (fun x ↦ (counterPiWeight x : ℝ≥0∞)) (by
    rw [Fin.sum_univ_three, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one,
      ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast
    norm_num [counterPiWeight])).toMeasure

/-- Definitional unfolding of `counterPi`. -/
theorem counterPi_def :
    counterPi = (PMF.ofFintype (fun x ↦ (counterPiWeight x : ℝ≥0∞)) (by
      rw [Fin.sum_univ_three, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one,
        ENNReal.coe_inj, ← NNReal.coe_inj]
      push_cast
      norm_num [counterPiWeight])).toMeasure := by rfl

instance instIsProbabilityMeasureCounterPi : IsProbabilityMeasure counterPi :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Singleton mass `counterPi {x}` in `ℝ≥0∞`. -/
@[simp]
theorem counterPi_singleton (x : Fin 3) :
    counterPi {x} = (counterPiWeight x : ℝ≥0∞) :=
  (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)).trans rfl

/-- Real singleton probability `counterPi.real {x}`. -/
@[simp]
theorem counterPi_singleton_real (x : Fin 3) :
    counterPi.real {x} = (counterPiWeight x : ℝ) := by
  rw [Measure.real, counterPi_singleton, ENNReal.coe_toReal]

private lemma counterKernel_pow_apply_singleton (n : ℕ) (x y : Fin 3) :
    (counterKernel ^ n) x {y} = (((counterStochastic.val ^ n) x y : ℝ≥0) : ℝ≥0∞) := by
  rw [← Kernel.coe_toMatrix_apply, Kernel.toMatrix_pow, counterKernel_def,
    Matrix.rowStochastic.toMatrix_toKernel]
  rfl

private lemma counterKernel_pow_apply_singleton_real (n : ℕ) (x y : Fin 3) :
    ((counterKernel ^ n) x).real {y} = (((counterStochastic.val ^ n) x y : ℝ≥0) : ℝ) := by
  rw [Measure.real, counterKernel_pow_apply_singleton, ENNReal.coe_toReal]

/-- Two-step transition probability entries `P²(y | x)` of `counterKernel`. -/
def counterTwoEntry (x y : Fin 3) : ℝ≥0 :=
  match x, y with
  | 0, 0 => 0      | 0, 1 => 1 / 10  | 0, 2 => 9 / 10
  | 1, 0 => 9 / 10 | 1, 1 => 1 / 100 | 1, 2 => 9 / 100
  | 2, 0 => 0      | 2, 1 => 1       | 2, 2 => 0

private lemma counterStochastic_sq_apply (x y : Fin 3) :
    (counterStochastic.val ^ 2) x y = counterTwoEntry x y := by
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases x <;> fin_cases y <;>
    simp [counterStochastic, counterEntry, counterTwoEntry] <;> norm_num

/-- One-step look-ahead contribution `lookAheadContrib counterKernel 1 x y`. -/
theorem lookAheadContrib_counterKernel_one (x y : Fin 3) :
    lookAheadContrib counterKernel 1 x y = (counterEntry y x : ℝ) := by
  rw [lookAheadContrib_def, pow_one, counterKernel_apply_singleton_real]

/-- Two-step look-ahead contribution `lookAheadContrib counterKernel 2 x y`. -/
theorem lookAheadContrib_counterKernel_two (x y : Fin 3) :
    lookAheadContrib counterKernel 2 x y = (counterTwoEntry y x : ℝ) := by
  rw [lookAheadContrib_def, counterKernel_pow_apply_singleton_real,
    counterStochastic_sq_apply]

/-- Explicit finite sum formula for `counterKernel.integralOp h y`. -/
theorem counterKernel_integralOp_eq (h : Fin 3 → ℝ) (y : Fin 3) :
    counterKernel.integralOp h y = ∑ z : Fin 3, (counterEntry y z : ℝ) * h z := by
  have hint : Integrable h (counterKernel y) :=
    Integrable.of_bound (measurable_of_countable h).aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty fun z ↦ |h z|) (.of_forall fun z ↦ by
        simpa only [Real.norm_eq_abs] using
          Finset.le_sup' (fun w ↦ |h w|) (Finset.mem_univ z))
  rw [Kernel.integralOp_apply, integral_countable hint, tsum_fintype]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [smul_eq_mul, counterKernel_apply_singleton_real]

end ModelDefinitions

/-! ### 2. Ergodicity, Positive Recurrence, Invariance, and Non-Reversibility -/

section MarkovProperties

/-- `counterKernel` is irreducible with respect to counting measure on `Fin 3`. -/
theorem isIrreducible_counterKernel : counterKernel.IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have h01 : counterKernel.Reaches 0 1 := Kernel.reaches_of_pos (by
    rw [counterKernel_apply_singleton, ENNReal.coe_pos]; norm_num [counterEntry])
  have h12 : counterKernel.Reaches 1 2 := Kernel.reaches_of_pos (by
    rw [counterKernel_apply_singleton, ENNReal.coe_pos]; norm_num [counterEntry])
  have h20 : counterKernel.Reaches 2 0 := Kernel.reaches_of_pos (by
    rw [counterKernel_apply_singleton, ENNReal.coe_pos]; norm_num [counterEntry])
  intro x y
  fin_cases x <;> fin_cases y
  · exact Kernel.Reaches.refl 0
  · exact h01
  · exact h01.trans h12
  · exact h12.trans h20
  · exact Kernel.Reaches.refl 1
  · exact h12
  · exact h20
  · exact h20.trans h01
  · exact Kernel.Reaches.refl 2

/-- `counterKernel` is aperiodic on `Fin 3`. -/
theorem isAperiodic_counterKernel : counterKernel.IsAperiodic := by
  have := isIrreducible_counterKernel
  rw [Kernel.isAperiodic_iff_period_eq_one (1 : Fin 3)]
  exact Kernel.period_eq_one_of_pos_apply (by
    rw [counterKernel_apply_singleton, ENNReal.coe_pos]; norm_num [counterEntry])

/-- Every state `x : Fin 3` of `counterKernel` is positive recurrent. -/
theorem isPositiveRecurrent_counterKernel (x : Fin 3) :
    counterKernel.IsPositiveRecurrent x :=
  have := isIrreducible_counterKernel
  counterKernel.isPositiveRecurrent_of_finite x

/-- `counterPi` is an invariant probability measure for `counterKernel`. -/
theorem invariant_counterKernel : counterKernel.Invariant counterPi := by
  rw [Kernel.invariant_iff_singleton]
  intro y
  rw [tsum_fintype, Fin.sum_univ_three]
  simp only [counterPi_singleton, counterKernel_apply_singleton, ← ENNReal.coe_mul,
    ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
  push_cast
  fin_cases y <;> norm_num [counterPiWeight, counterEntry]

/-- Four-step Doeblin minorization `IsDoeblinMinorized (counterKernel ^ 4) (1 / 100) (dirac 1)`.
-/
theorem isDoeblinMinorized_counterKernel_pow_four :
    IsDoeblinMinorized (counterKernel ^ 4) (1 / 100 : ℝ) (Measure.dirac 1) := by
  refine isDoeblinMinorized_iff.mpr ⟨by norm_num, inferInstance, fun x B hB ↦ ?_⟩
  rw [Measure.dirac_apply' _ hB]
  by_cases h1 : (1 : Fin 3) ∈ B
  · simp only [h1, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [show (1 / 100 : ℝ) = ((1 / 100 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
    refine le_trans ?_ (measure_mono (Set.singleton_subset_iff.mpr h1))
    rw [counterKernel_pow_apply_singleton, show (4 : ℕ) = 2 + 2 by norm_num, pow_add,
      Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [counterStochastic_sq_apply]
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    fin_cases x <;> norm_num [counterTwoEntry]
  · simp [h1]

/-- `counterKernel` is uniformly ergodic with respect to `counterPi`. -/
theorem isUniformlyErgodic_counterKernel :
    IsUniformlyErgodic counterKernel counterPi :=
  isUniformlyErgodic_of_isDoeblinMinorized isDoeblinMinorized_counterKernel_pow_four
    (by norm_num) (by norm_num) invariant_counterKernel

/-- `counterKernel` is not reversible with respect to `counterPi`. -/
theorem not_isReversible_counterKernel : ¬ counterKernel.IsReversible counterPi := by
  intro hrev
  have h01 := congrArg ENNReal.toReal ((Kernel.isReversible_iff_singleton.mp hrev) 0 1)
  simp only [ENNReal.toReal_mul] at h01
  change counterPi.real {0} * (counterKernel 0).real {1} =
      counterPi.real {1} * (counterKernel 1).real {0} at h01
  simp only [counterPi_singleton_real, counterKernel_apply_singleton_real] at h01
  norm_num [counterPiWeight, counterEntry] at h01

end MarkovProperties

/-! ### 3. Coboundary Telescoping and Exact Asymptotic Variances -/

section CoboundaryAndVariance

private lemma tsum_singleton_real_fin3 (π : Measure (Fin 3)) [IsProbabilityMeasure π] :
    ∑ y : Fin 3, π.real {y} = 1 := by
  have h := ENNReal.tsum_toReal_eq (fun y : Fin 3 ↦ measure_ne_top π {y})
  have hu : ∑' y : Fin 3, π {y} = π univ := by
    conv_rhs => rw [← Measure.sum_smul_dirac π]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    exact (tsum_congr fun _ ↦ by simp).symm
  rw [hu, measure_univ, ENNReal.toReal_one, tsum_fintype] at h
  change 1 = ∑ y : Fin 3, π.real {y} at h
  exact h.symm

private lemma tsum_pi_mul_lookAheadContrib_fin3 {P : Kernel (Fin 3) (Fin 3)} [IsMarkovKernel P]
    {π : Measure (Fin 3)} [IsProbabilityMeasure π] (hπ : P.Invariant π) (k : ℕ) (x : Fin 3) :
    ∑ y : Fin 3, π.real {y} * lookAheadContrib P k x y = π.real {x} := by
  have hint : Integrable (lookAheadContrib P k x) π :=
    Integrable.of_bound (measurable_lookAheadContrib P k x).aestronglyMeasurable 1
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lookAheadContrib_nonneg P k x y)]
        exact lookAheadContrib_le_one P k x y)
  have h1 := integral_lookAheadContrib_eq hπ k x
  rw [integral_countable hint, tsum_fintype] at h1
  simpa only [smul_eq_mul] using h1

private lemma integralOp_pow_indicator_fin3 (P : Kernel (Fin 3) (Fin 3)) (j : ℕ) (x y : Fin 3) :
    (P ^ j).integralOp (({x} : Set (Fin 3)).indicator 1) y = lookAheadContrib P j x y := by
  rw [Kernel.integralOp_apply, integral_indicator_one (measurableSet_singleton x),
    lookAheadContrib_def]

private lemma ptLagCov_eq_centered_fin3 {P : Kernel (Fin 3) (Fin 3)} [IsMarkovKernel P]
    {π : Measure (Fin 3)} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (k j : ℕ) (x : Fin 3) :
    ptLagCov P π k j x =
      ∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
        (lookAheadContrib P (j + k) x y - π.real {x}) := by
  have hzero : ∑ y : Fin 3, π.real {y} * (lookAheadContrib P (j + k) x y - π.real {x}) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, tsum_pi_mul_lookAheadContrib_fin3 hπ,
      ← Finset.sum_mul, tsum_singleton_real_fin3, one_mul, sub_self]
  rw [ptLagCov_def, tsum_fintype]
  calc ∑ y : Fin 3, π.real {y} * lookAheadContrib P k x y *
          (lookAheadContrib P (j + k) x y - π.real {x})
      = ∑ y : Fin 3, (π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
          (lookAheadContrib P (j + k) x y - π.real {x}) +
          π.real {x} * (π.real {y} * (lookAheadContrib P (j + k) x y - π.real {x}))) :=
        Finset.sum_congr rfl fun y _ ↦ by ring
    _ = (∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
          (lookAheadContrib P (j + k) x y - π.real {x})) +
          π.real {x} *
            ∑ y : Fin 3, π.real {y} * (lookAheadContrib P (j + k) x y - π.real {x}) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [hzero, mul_zero, add_zero]

/-- **Coboundary telescoping identity** on `Fin 3`: if `g : Fin 3 → ℝ` satisfies
`(I - P) g = P^k e_x - π(x)`, then `∑' i, ptLagCov P π k (i + 1) x` reduces to a finite sum
involving `P.integralOp g`. -/
theorem tsum_ptLagCov_eq_of_coboundary {P : Kernel (Fin 3) (Fin 3)} [IsMarkovKernel P]
    {π : Measure (Fin 3)} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) (k : ℕ) (x : Fin 3) {g : Fin 3 → ℝ}
    (hg : ∀ y : Fin 3, g y - P.integralOp g y = lookAheadContrib P k x y - π.real {x}) :
    ∑' i : ℕ, ptLagCov P π k (i + 1) x =
      ∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) * P.integralOp g y := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun y : Fin 3 ↦ |g y|
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (Finset.le_sup' (fun y ↦ |g y|) (Finset.mem_univ 0))
  have hg_bdd (y : Fin 3) : |g y| ≤ M := Finset.le_sup' (fun z ↦ |g z|) (Finset.mem_univ y)
  have hg_meas : Measurable g := measurable_of_countable g
  have hstep (j : ℕ) (y : Fin 3) :
      lookAheadContrib P (j + 1 + k) x y - π.real {x} =
        (P ^ (j + 1)).integralOp g y - (P ^ (j + 2)).integralOp g y := by
    have h1 : (P ^ (j + 1)).integralOp (fun z ↦ g z - P.integralOp g z) y =
        (P ^ (j + 1)).integralOp g y - (P ^ (j + 2)).integralOp g y := by
      have hint1 : Integrable g ((P ^ (j + 1)) y) :=
        Integrable.of_bound hg_meas.aestronglyMeasurable M
          (.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hg_bdd z)
      have hint2 : Integrable (P.integralOp g) ((P ^ (j + 1)) y) :=
        Integrable.of_bound (P.measurable_integralOp hg_meas).aestronglyMeasurable M
          (.of_forall fun z ↦ by
            simpa only [Real.norm_eq_abs] using P.abs_integralOp_le hM0 hg_bdd z)
      have hcomp : (P ^ (j + 2)).integralOp g y = (P ^ (j + 1)).integralOp (P.integralOp g) y := by
        rw [show j + 2 = 1 + (j + 1) by omega, Kernel.pow_add P 1 (j + 1), pow_one]
        exact Kernel.integralOp_comp P (P ^ (j + 1)) hg_meas hg_bdd y
      rw [Kernel.integralOp_apply, integral_sub hint1 hint2, ← Kernel.integralOp_apply,
        ← Kernel.integralOp_apply, hcomp]
    have h2 : (P ^ (j + 1)).integralOp (fun z ↦ g z - P.integralOp g z) y =
        lookAheadContrib P (j + 1 + k) x y - π.real {x} := by
      simp_rw [hg]
      have hlc_meas := measurable_lookAheadContrib P k x
      have hint_lc : Integrable (lookAheadContrib P k x) ((P ^ (j + 1)) y) :=
        Integrable.of_bound hlc_meas.aestronglyMeasurable 1 (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (lookAheadContrib_nonneg P k x z)]
          exact lookAheadContrib_le_one P k x z)
      have hcomp_lc : (P ^ (j + 1)).integralOp (lookAheadContrib P k x) y =
          lookAheadContrib P (j + 1 + k) x y := by
        have hfx : Measurable (({x} : Set (Fin 3)).indicator (1 : Fin 3 → ℝ)) :=
          measurable_const.indicator (measurableSet_singleton x)
        have hfx_bdd (z : Fin 3) : |(({x} : Set (Fin 3)).indicator (1 : Fin 3 → ℝ)) z| ≤ 1 := by
          by_cases hz : z = x <;> simp [hz]
        simp_rw [show lookAheadContrib P k x =
            (P ^ k).integralOp (({x} : Set (Fin 3)).indicator 1) from
          funext fun z ↦ (integralOp_pow_indicator_fin3 P k x z).symm]
        rw [← Kernel.integralOp_comp (P ^ k) (P ^ (j + 1)) hfx hfx_bdd y, ← Kernel.pow_add,
          add_comm k (j + 1), integralOp_pow_indicator_fin3]
      rw [Kernel.integralOp_apply, integral_sub hint_lc (integrable_const _),
        ← Kernel.integralOp_apply, hcomp_lc, integral_const, probReal_univ, one_smul]
    exact h2.symm.trans h1
  have hpartial (N : ℕ) :
      ∑ j ∈ Finset.range N, ptLagCov P π k (j + 1) x =
        ∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
          (P.integralOp g y - (P ^ (N + 1)).integralOp g y) := by
    simp_rw [ptLagCov_eq_centered_fin3 hπ, hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have htel := Finset.sum_range_sub' (fun j ↦ (P ^ (j + 1)).integralOp g y) N
    have hrew :
        ∑ j ∈ Finset.range N, ((P ^ (j + 1)).integralOp g y - (P ^ (j + 2)).integralOp g y) =
          ∑ j ∈ Finset.range N,
            ((P ^ (j + 1)).integralOp g y - (P ^ (j + 1 + 1)).integralOp g y) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [show j + 2 = j + 1 + 1 by omega]
    rw [hrew, htel, zero_add, pow_one]
  obtain ⟨C, _, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  have hpow_lim (y : Fin 3) :
      Tendsto (fun N : ℕ ↦ (P ^ (N + 1)).integralOp g y) atTop (𝓝 (∫ z, g z ∂π)) := by
    have hgeom : Tendsto (fun N : ℕ ↦ M * (C * ρ ^ (N + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
          (tendsto_add_atTop_nat 1)).const_mul C).const_mul M
    have hbd (N : ℕ) : |(P ^ (N + 1)).integralOp g y - ∫ z, g z ∂π| ≤ M * (C * ρ ^ (N + 1)) := by
      rw [Kernel.integralOp_apply]
      exact (abs_integral_sub_integral_le_mul_tvDist hg_meas hg_bdd).trans
        (mul_le_mul_of_nonneg_left (htv (N + 1) y) hM0)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by simpa only [Real.norm_eq_abs] using hbd N) hgeom)
  have hrhs_lim :
      Tendsto (fun N : ℕ ↦ ∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
          (P.integralOp g y - (P ^ (N + 1)).integralOp g y)) atTop
        (𝓝 (∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
          (P.integralOp g y - ∫ z, g z ∂π))) := by
    simp_rw [Fin.sum_univ_three]
    have ht (y : Fin 3) :
        Tendsto (fun N : ℕ ↦ π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
            (P.integralOp g y - (P ^ (N + 1)).integralOp g y)) atTop
          (𝓝 (π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
            (P.integralOp g y - ∫ z, g z ∂π))) :=
      ((tendsto_const_nhds.sub (hpow_lim y)).const_mul _)
    exact ((ht 0).add (ht 1)).add (ht 2)
  have hlim_eq :
      ∑' i : ℕ, ptLagCov P π k (i + 1) x =
        ∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
          (P.integralOp g y - ∫ z, g z ∂π) :=
    tendsto_nhds_unique ((summable_ptLagCov_nat_apply hP k x).hasSum.tendsto_sum_nat)
      (hrhs_lim.congr fun N ↦ (hpartial N).symm)
  have hmean_zero : ∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, tsum_pi_mul_lookAheadContrib_fin3 hπ,
      ← Finset.sum_mul, tsum_singleton_real_fin3, one_mul, sub_self]
  have hrhs_eq :
      (∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
          (P.integralOp g y - ∫ z, g z ∂π)) =
        ∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) * P.integralOp g y := by
    have hdiff :
        (∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) *
            (P.integralOp g y - ∫ z, g z ∂π)) -
          (∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) * P.integralOp g y) =
          -(∫ z, g z ∂π) *
            ∑ y : Fin 3, π.real {y} * (lookAheadContrib P k x y - π.real {x}) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hmean_zero, mul_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  exact hlim_eq.trans hrhs_eq

/-- Finite-sum formula for `asymptoticVarPt P π k x` given a coboundary `g`. -/
theorem asymptoticVarPt_eq_of_coboundary {P : Kernel (Fin 3) (Fin 3)} [IsMarkovKernel P]
    {π : Measure (Fin 3)} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) (k : ℕ) (x : Fin 3) {g : Fin 3 → ℝ}
    (hg : ∀ y : Fin 3, g y - P.integralOp g y = lookAheadContrib P k x y - π.real {x}) :
    asymptoticVarPt P π k x =
      (∑ y : Fin 3, π.real {y} * lookAheadContrib P k x y ^ 2) - π.real {x} ^ 2 +
        2 * ∑ y : Fin 3,
          π.real {y} * (lookAheadContrib P k x y - π.real {x}) * P.integralOp g y := by
  rw [asymptoticVarPt_eq_ptLagCov hπ k x, ptLagCov_zero hπ k x, tsum_fintype,
    tsum_ptLagCov_eq_of_coboundary hP hπ k x hg]

/-- Explicit rational coboundary solutions `g_{k, x}` for `k ∈ {1, 2}` and `x : Fin 3`. -/
def counterCoboundary (k : ℕ) (x y : Fin 3) : ℝ :=
  match k, x, y with
  | 1, 0, 0 => -19 / 28 | 1, 0, 1 => -5 / 14 | 1, 0, 2 => 0
  | 1, 1, 0 => 5 / 14   | 1, 1, 1 => -2 / 7  | 1, 1, 2 => 0
  | 1, 2, 0 => 9 / 28   | 1, 2, 1 => 9 / 14  | 1, 2, 2 => 0
  | 2, 0, 0 => 9 / 28   | 2, 0, 1 => 9 / 14  | 2, 0, 2 => 0
  | 2, 1, 0 => -9 / 14  | 2, 1, 1 => -27 / 70 | 2, 1, 2 => 0
  | 2, 2, 0 => 9 / 28   | 2, 2, 1 => -9 / 35 | 2, 2, 2 => 0
  | _, _, _ => 0

private lemma counterCoboundary_one_spec (x y : Fin 3) :
    counterCoboundary 1 x y - counterKernel.integralOp (counterCoboundary 1 x) y =
      lookAheadContrib counterKernel 1 x y - counterPi.real {x} := by
  rw [counterKernel_integralOp_eq, Fin.sum_univ_three, lookAheadContrib_counterKernel_one,
    counterPi_singleton_real]
  fin_cases x <;> fin_cases y <;>
    norm_num [counterCoboundary, counterEntry, counterPiWeight]

private lemma counterCoboundary_two_spec (x y : Fin 3) :
    counterCoboundary 2 x y - counterKernel.integralOp (counterCoboundary 2 x) y =
      lookAheadContrib counterKernel 2 x y - counterPi.real {x} := by
  rw [counterKernel_integralOp_eq, Fin.sum_univ_three, lookAheadContrib_counterKernel_two,
    counterPi_singleton_real]
  fin_cases x <;> fin_cases y <;>
    norm_num [counterCoboundary, counterEntry, counterTwoEntry, counterPiWeight]

/-- Exact pointwise asymptotic variance `σ₁²(x)` of `counterKernel` for each `x : Fin 3`. -/
theorem asymptoticVarPt_counterKernel_one (x : Fin 3) :
    asymptoticVarPt counterKernel counterPi 1 x =
      match x with
      | 0 => 45 / 10976
      | 1 => 9 / 3430
      | 2 => 729 / 54880 := by
  rw [asymptoticVarPt_eq_of_coboundary isUniformlyErgodic_counterKernel invariant_counterKernel 1 x
    (counterCoboundary_one_spec x)]
  simp_rw [counterKernel_integralOp_eq, lookAheadContrib_counterKernel_one,
    counterPi_singleton_real, Fin.sum_univ_three]
  fin_cases x <;> norm_num [counterCoboundary, counterEntry, counterPiWeight]

/-- Exact pointwise asymptotic variance `σ₂²(x)` of `counterKernel` for each `x : Fin 3`. -/
theorem asymptoticVarPt_counterKernel_two (x : Fin 3) :
    asymptoticVarPt counterKernel counterPi 2 x =
      match x with
      | 0 => 729 / 54880
      | 1 => 6561 / 1372000
      | 2 => 729 / 343000 := by
  rw [asymptoticVarPt_eq_of_coboundary isUniformlyErgodic_counterKernel invariant_counterKernel 2 x
    (counterCoboundary_two_spec x)]
  simp_rw [counterKernel_integralOp_eq, lookAheadContrib_counterKernel_two,
    counterPi_singleton_real, Fin.sum_univ_three]
  fin_cases x <;> norm_num [counterCoboundary, counterEntry, counterTwoEntry, counterPiWeight]

/-- Exact total asymptotic variance `∑ x, σ₁²(x) = 549 / 27440` for `counterKernel`. -/
theorem tsum_asymptoticVarPt_counterKernel_one :
    ∑' x : Fin 3, asymptoticVarPt counterKernel counterPi 1 x = 549 / 27440 := by
  rw [tsum_fintype, Fin.sum_univ_three]
  simp_rw [asymptoticVarPt_counterKernel_one]
  norm_num

/-- Exact total asymptotic variance `∑ x, σ₂²(x) = 13851 / 686000` for `counterKernel`. -/
theorem tsum_asymptoticVarPt_counterKernel_two :
    ∑' x : Fin 3, asymptoticVarPt counterKernel counterPi 2 x = 13851 / 686000 := by
  rw [tsum_fintype, Fin.sum_univ_three]
  simp_rw [asymptoticVarPt_counterKernel_two]
  norm_num

end CoboundaryAndVariance

/-! ### 4. Theorem 2.1, Part 3: Non-Reversible Counterexample -/

section Theorem2_1Part3

/-- **Theorem 2.1 (`thm:monotone-amse`), Part 3 (`sssec:counterexample`)**: `counterKernel` on
`Fin 3` is an irreducible, aperiodic, positive recurrent, uniformly ergodic Markov kernel with
stationary distribution `counterPi = (9/28, 10/28, 9/28)`, is non-reversible, and exhibits a
strict increase in both total asymptotic variance and asymptotic MSE from `k = 1` to `k = 2`. -/
theorem thm_2_1_nonreversible_counterexample :
    IsMarkovKernel counterKernel ∧
      counterKernel.IsIrreducible Measure.count ∧
      counterKernel.IsAperiodic ∧
      (∀ x : Fin 3, counterKernel.IsPositiveRecurrent x) ∧
      IsUniformlyErgodic counterKernel counterPi ∧
      counterKernel.Invariant counterPi ∧
      ¬ counterKernel.IsReversible counterPi ∧
      (∑' x : Fin 3, asymptoticVarPt counterKernel counterPi 1 x) <
        (∑' x : Fin 3, asymptoticVarPt counterKernel counterPi 2 x) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (X : ℕ → Ω → Fin 3),
        IsMarkovScheme X counterPi counterKernel Q ∧
          asymptoticMSE (fun n x ↦ lookAheadEst counterKernel X 1 n x) counterPi Q <
            asymptoticMSE (fun n x ↦ lookAheadEst counterKernel X 2 n x) counterPi Q) := by
  have hvar_lt :
      (∑' x : Fin 3, asymptoticVarPt counterKernel counterPi 1 x) <
        ∑' x : Fin 3, asymptoticVarPt counterKernel counterPi 2 x := by
    rw [tsum_asymptoticVarPt_counterKernel_one, tsum_asymptoticVarPt_counterKernel_two]
    norm_num
  refine ⟨inferInstance, isIrreducible_counterKernel, isAperiodic_counterKernel,
    isPositiveRecurrent_counterKernel, isUniformlyErgodic_counterKernel, invariant_counterKernel,
    not_isReversible_counterKernel, hvar_lt, ?_⟩
  let Ω := ℕ → Fin 3
  let Q : Measure Ω := markovChainLaw counterPi counterKernel
  let X : ℕ → Ω → Fin 3 := fun m ω ↦ ω (m - 1)
  have hX : IsMarkovScheme X counterPi counterKernel Q :=
    isMarkovScheme_iff.mpr ProbabilityTheory.HasLaw.id
  refine ⟨Ω, inferInstance, Q, X, hX, ?_⟩
  rw [asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme isUniformlyErgodic_counterKernel
      invariant_counterKernel hX 1,
    asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme isUniformlyErgodic_counterKernel
      invariant_counterKernel hX 2,
    tsum_asymptoticVarPt_counterKernel_one, tsum_asymptoticVarPt_counterKernel_two]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Theorem2_1Part3

end Papers.arxiv_2610_04069

end
