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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_04069.KnownKernel.FunctionalCLT

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Known-Kernel Look-Ahead Estimators: Pointwise CLT and Summability

Formalizes Proposition 2.3 (`prop:clt-pointwise`), Lemma 2.1 (`lem:summability`), and equation
(`eq:mseinfty:stationaryMC`) of Section 2 (`sec-theory-known-kernel.tex`) and Appendix 1
(`appendix1.tex`) in `arXiv:2610.04069v1`:

* **Proposition 2.3 (`prop:clt-pointwise`)**: `asymptoticVarPt`, `asymptoticVarPt_def`,
  `asymptoticVarPt_eq_asymptoticVarFun_indicator`, `asymptoticVarPt_nonneg`, and
  `prop_2_3_clt_pointwise`.
* **Pointwise lag-covariance and summability (`lem:summability`)**: `ptLagCov`, `ptLagCov_def`,
  `ptLagCov_eq_tsum_sub`, `ptLagCov_zero`, `asymptoticVarPt_eq_ptLagCov`, `summable_ptLagCov`,
  `summable_abs_ptLagCov`, `summable_abs_ptLagCov_prod`, `summable_ptLagCov_nat_apply`,
  `summable_ptLagCov_nat`, and `summable_asymptoticVarPt`.
* **Finite-`n` variance and asymptotic MSE (`eq:sumvar:markov:stationary`,
  `eq:mseinfty:stationaryMC`)**: `variance_lookAheadEst_eq_of_isMarkovScheme`,
  `totalVariance_lookAheadEst_eq_of_isMarkovScheme`, `lem_2_1_summability`,
  `tendsto_mul_totalVariance_of_isMarkovScheme`, and
  `asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_04069

section PointwiseAsymptoticDefs

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Pointwise asymptotic variance `σ_k^2(x)` of `lookAheadEst P X k n x` (`eq:formula:sigmakcarre`).
-/
def asymptoticVarPt (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ) (x : 𝒳) : ℝ :=
  (∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y ^ 2) - π.real {x} ^ 2 +
    2 * ∑' i : ℕ, ∑' y : 𝒳,
      π.real {y} * lookAheadContrib P k x y *
        (lookAheadContrib P (i + 1 + k) x y - π.real {x})

/-- Definitional unfolding of `asymptoticVarPt`. -/
theorem asymptoticVarPt_def (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ) (x : 𝒳) :
    asymptoticVarPt P π k x =
      (∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y ^ 2) - π.real {x} ^ 2 +
        2 * ∑' i : ℕ, ∑' y : 𝒳,
          π.real {y} * lookAheadContrib P k x y *
            (lookAheadContrib P (i + 1 + k) x y - π.real {x}) := by
  rfl

/-- Pointwise lag-`i` covariance term `F_i(x) = ∑_y π(y) P^k(x|y) (P^{i+k}(x|y) - π(x))`. -/
def ptLagCov (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (k i : ℕ) (x : 𝒳) : ℝ :=
  ∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y *
    (lookAheadContrib P (i + k) x y - π.real {x})

/-- Definitional unfolding of `ptLagCov`. -/
theorem ptLagCov_def (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (k i : ℕ) (x : 𝒳) :
    ptLagCov P π k i x =
      ∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y *
        (lookAheadContrib P (i + k) x y - π.real {x}) := by
  rfl

end PointwiseAsymptoticDefs

/-! ### 1. Proposition 2.3: Pointwise Central Limit Theorem -/

section Proposition2_3

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

omit [Countable 𝒳] in
private lemma integralOp_pow_indicator_singleton (P : Kernel 𝒳 𝒳) (j : ℕ) (x y : 𝒳) :
    (P ^ j).integralOp (({x} : Set 𝒳).indicator 1) y = lookAheadContrib P j x y := by
  rw [Kernel.integralOp_apply, integral_indicator_one (measurableSet_singleton x),
    lookAheadContrib_def]

private lemma tsum_pow_mul_lookAheadContrib_eq (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (i k : ℕ) (x y : 𝒳) :
    ∑' z : 𝒳, ((P ^ i) y).real {z} * lookAheadContrib P k x z =
      lookAheadContrib P (i + k) x y := by
  let fx : 𝒳 → ℝ := ({x} : Set 𝒳).indicator 1
  have hfx_meas : Measurable fx := measurable_const.indicator (measurableSet_singleton x)
  have hfx_bdd (z : 𝒳) : |fx z| ≤ 1 := by by_cases hz : z = x <;> simp [fx, hz]
  have hpow : (P ^ (i + k) : Kernel 𝒳 𝒳) = (P ^ k) ∘ₖ (P ^ i) := by
    rw [add_comm i k]; exact Kernel.pow_add P k i
  have hcomp := Kernel.integralOp_comp (P ^ k) (P ^ i) hfx_meas hfx_bdd y
  rw [← hpow] at hcomp
  rw [← integralOp_pow_indicator_singleton P (i + k) x y, hcomp, Kernel.integralOp_apply,
    integral_countable (Integrable.of_bound
      ((P ^ k).measurable_integralOp hfx_meas).aestronglyMeasurable 1 (.of_forall fun z ↦ by
        rw [integralOp_pow_indicator_singleton, Real.norm_eq_abs,
          abs_of_nonneg (lookAheadContrib_nonneg P k x z)]
        exact lookAheadContrib_le_one P k x z))]
  refine tsum_congr fun z ↦ ?_
  rw [smul_eq_mul, integralOp_pow_indicator_singleton]

/-- Specialization of `asymptoticVarFun` to the indicator `({x} : Set 𝒳).indicator 1` equals
`asymptoticVarPt P π k x`. -/
theorem asymptoticVarPt_eq_asymptoticVarFun_indicator {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) (k : ℕ) (x : 𝒳) :
    asymptoticVarPt P π k x = asymptoticVarFun P π k (({x} : Set 𝒳).indicator 1) := by
  let fx : 𝒳 → ℝ := ({x} : Set 𝒳).indicator 1
  have hfx_int : ∫ y, fx y ∂π = π.real {x} :=
    integral_indicator_one (measurableSet_singleton x)
  have hsum_pi : Summable fun y : 𝒳 ↦ π.real {y} := by
    have h := ENNReal.summable_toReal (f := fun y : 𝒳 ↦ π {y}) (by
      have hu : ∑' y : 𝒳, π {y} = π univ := by
        conv_rhs => rw [← Measure.sum_smul_dirac π]
        rw [Measure.sum_apply _ MeasurableSet.univ]
        exact (tsum_congr fun y ↦ by simp).symm
      rw [hu]; exact measure_ne_top π univ)
    simpa only [Measure.real] using h
  have h1 : ∀ y : 𝒳, (P ^ k).integralOp (({x} : Set 𝒳).indicator (1 : 𝒳 → ℝ)) y =
      lookAheadContrib P k x y :=
    integralOp_pow_indicator_singleton P k x
  rw [asymptoticVarPt_def, asymptoticVarFun_def, hfx_int]
  simp_rw [h1]
  congr 2
  refine tsum_congr fun i ↦ ?_
  have hinner (y : 𝒳) :
      (∑' z : 𝒳, π.real {y} * ((P ^ (i + 1)) y).real {z} *
        lookAheadContrib P k x y * lookAheadContrib P k x z) =
      π.real {y} * lookAheadContrib P k x y * lookAheadContrib P (i + 1 + k) x y := by
    calc ∑' z : 𝒳, π.real {y} * ((P ^ (i + 1)) y).real {z} *
            lookAheadContrib P k x y * lookAheadContrib P k x z
        = π.real {y} * lookAheadContrib P k x y *
            ∑' z : 𝒳, ((P ^ (i + 1)) y).real {z} * lookAheadContrib P k x z := by
          rw [← tsum_mul_left]
          exact tsum_congr fun z ↦ by ring
      _ = π.real {y} * lookAheadContrib P k x y * lookAheadContrib P (i + 1 + k) x y := by
          rw [tsum_pow_mul_lookAheadContrib_eq P (i + 1) k x y]
  simp_rw [hinner]
  have hs1 : Summable fun y : 𝒳 ↦
      π.real {y} * lookAheadContrib P k x y * lookAheadContrib P (i + 1 + k) x y :=
    hsum_pi.of_norm_bounded fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
        abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _),
        abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
      exact (mul_le_of_le_one_right
        (mul_nonneg measureReal_nonneg (lookAheadContrib_nonneg _ _ _ _))
        (lookAheadContrib_le_one _ _ _ _)).trans
        (mul_le_of_le_one_right measureReal_nonneg (lookAheadContrib_le_one _ _ _ _))
  have hs2 : Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P k x y * π.real {x} :=
    hsum_pi.of_norm_bounded fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
        abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _), abs_of_nonneg measureReal_nonneg]
      exact (mul_le_of_le_one_right
        (mul_nonneg measureReal_nonneg (lookAheadContrib_nonneg _ _ _ _)) measureReal_le_one).trans
        (mul_le_of_le_one_right measureReal_nonneg (lookAheadContrib_le_one _ _ _ _))
  have hint_pi : ∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y * π.real {x} =
      π.real {x} ^ 2 := by
    rw [tsum_mul_right]
    have hmean := integral_lookAheadContrib_eq hπ k x
    rw [integral_countable (Integrable.of_bound
      (measurable_lookAheadContrib P k x).aestronglyMeasurable 1 (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
        exact lookAheadContrib_le_one _ _ _ _))] at hmean
    simp_rw [smul_eq_mul] at hmean
    rw [hmean, sq]
  rw [← hint_pi, ← hs1.tsum_sub hs2]
  exact tsum_congr fun y ↦ mul_sub _ _ _

/-- Nonnegativity of `asymptoticVarPt P π k x`. -/
theorem asymptoticVarPt_nonneg {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    (k : ℕ) (x : 𝒳) : 0 ≤ asymptoticVarPt P π k x := by
  rw [asymptoticVarPt_eq_asymptoticVarFun_indicator hπ k x]
  let fx : 𝒳 → ℝ := ({x} : Set 𝒳).indicator 1
  have hmem : MemLp fx 2 π :=
    MemLp.of_bound (measurable_const.indicator (measurableSet_singleton x)).aestronglyMeasurable 1
      (.of_forall fun y ↦ by by_cases hy : y = x <;> simp [fx, hy])
  exact asymptoticVarFun_nonneg hP hπ hmem k

/-- **Proposition 2.3 (`prop:clt-pointwise`)**: under uniform ergodicity and stationary
`IsMarkovScheme X π P Q`, `√n (\hat{π}_n^k(x) - π(x))` converges in distribution to
`𝓝(0, σ_k^2(x))`. -/
theorem prop_2_3_clt_pointwise {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ) (x : 𝒳)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨asymptoticVarPt P π k x,
      asymptoticVarPt_nonneg hP hπ k x⟩) P') :
    (@TendstoInDistribution ℕ ℝ Ω' (fun _ ↦ Ω) (fun _ ↦ inferInstance) inferInstance inferInstance
      inferInstance inferInstance
      (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) * (lookAheadEst P X k n x ω - π.real {x}))
      atTop Z (fun _ ↦ Q) (fun _ ↦ hX.isProbabilityMeasure) P' inferInstance) := by
  let fx : 𝒳 → ℝ := ({x} : Set 𝒳).indicator 1
  have hfx_mem : MemLp fx 2 π :=
    MemLp.of_bound (measurable_const.indicator (measurableSet_singleton x)).aestronglyMeasurable 1
      (.of_forall fun y ↦ by by_cases hy : y = x <;> simp [fx, hy])
  have hfun_eq (n : ℕ) (ω : Ω) : lookAheadFunEst P X k n fx ω = lookAheadEst P X k n x ω := by
    rw [lookAheadFunEst_def, lookAheadEst_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integralOp_pow_indicator_singleton P k x (X i ω)
  have hmean_eq : ∫ y, fx y ∂π = π.real {x} := integral_indicator_one (measurableSet_singleton x)
  have hvar_eq : (⟨asymptoticVarPt P π k x, asymptoticVarPt_nonneg hP hπ k x⟩ : ℝ≥0) =
      ⟨asymptoticVarFun P π k fx, asymptoticVarFun_nonneg hP hπ hfx_mem k⟩ :=
    Subtype.ext (asymptoticVarPt_eq_asymptoticVarFun_indicator hπ k x)
  simpa only [hfun_eq, hmean_eq] using
    prop_2_9_clt_functional hP hπ hX k hfx_mem (hvar_eq ▸ hZ)

end Proposition2_3

/-! ### 2. Lemma 2.1: Summability and Asymptotic Variance Expansion -/

section Lemma2_1

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

private lemma summable_singleton_π {π : Measure 𝒳} [IsFiniteMeasure π] :
    Summable fun y : 𝒳 ↦ π.real {y} := by
  have h := ENNReal.summable_toReal (f := fun y : 𝒳 ↦ π {y}) (by
    have hu : ∑' y : 𝒳, π {y} = π univ := by
      conv_rhs => rw [← Measure.sum_smul_dirac π]
      rw [Measure.sum_apply _ MeasurableSet.univ]
      exact (tsum_congr fun y ↦ by simp).symm
    rw [hu]; exact measure_ne_top π univ)
  simpa only [Measure.real] using h

private lemma summable_ptLagCov_term_mul {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (k : ℕ) (x : 𝒳)
    {φ : 𝒳 → ℝ} (hφ : ∀ y, |φ y| ≤ 1) :
    Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P k x y * φ y :=
  summable_singleton_π.of_norm_bounded fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg (lookAheadContrib_nonneg P k x y)]
    exact (mul_le_of_le_one_right (mul_nonneg measureReal_nonneg (lookAheadContrib_nonneg _ _ _ _))
      (hφ y)).trans (mul_le_of_le_one_right measureReal_nonneg (lookAheadContrib_le_one _ _ _ _))

/-- Centered `P^k` covariance identity:
`ptLagCov P π k i x = (∑' y, π(y) P^k(x|y) P^{i+k}(x|y)) - π(x)^2`. -/
theorem ptLagCov_eq_tsum_sub {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (k i : ℕ) (x : 𝒳) :
    ptLagCov P π k i x =
      (∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y * lookAheadContrib P (i + k) x y) -
        π.real {x} ^ 2 := by
  have hs1 : Summable fun y : 𝒳 ↦
      π.real {y} * lookAheadContrib P k x y * lookAheadContrib P (i + k) x y :=
    summable_ptLagCov_term_mul k x fun y ↦ by
      rw [abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
      exact lookAheadContrib_le_one _ _ _ _
  have hs2 : Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P k x y * π.real {x} :=
    summable_ptLagCov_term_mul k x fun _ ↦ by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hmean : ∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y * π.real {x} = π.real {x} ^ 2 := by
    rw [tsum_mul_right]
    have h1 := integral_lookAheadContrib_eq hπ k x
    rw [integral_countable (Integrable.of_bound
      (measurable_lookAheadContrib P k x).aestronglyMeasurable 1 (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
        exact lookAheadContrib_le_one _ _ _ _))] at h1
    simp_rw [smul_eq_mul] at h1
    rw [h1, sq]
  rw [ptLagCov_def]
  simp_rw [mul_sub]
  rw [hs1.tsum_sub hs2, hmean]

/-- `ptLagCov P π k 0 x = ∑' y, π(y) P^k(x|y)^2 - π(x)^2`. -/
theorem ptLagCov_zero {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (k : ℕ) (x : 𝒳) :
    ptLagCov P π k 0 x = (∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y ^ 2) -
      π.real {x} ^ 2 := by
  rw [ptLagCov_eq_tsum_sub hπ k 0 x, zero_add]
  congr 1
  exact tsum_congr fun y ↦ by rw [mul_assoc, ← sq]

/-- Pointwise asymptotic variance expressed in terms of `ptLagCov`. -/
theorem asymptoticVarPt_eq_ptLagCov {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (k : ℕ) (x : 𝒳) :
    asymptoticVarPt P π k x =
      ptLagCov P π k 0 x + 2 * ∑' i : ℕ, ptLagCov P π k (i + 1) x := by
  rw [asymptoticVarPt_def, ptLagCov_zero hπ k x]
  rfl

private lemma ptLagCov_eq_tsum_pow_sub {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) (k i : ℕ) (x : 𝒳) :
    ptLagCov P π k i x =
      (∑' y : 𝒳, ∑' z : 𝒳,
        π.real {y} * ((P ^ i) y).real {z} *
          lookAheadContrib P k x y * lookAheadContrib P k x z) - π.real {x} ^ 2 := by
  rw [ptLagCov_eq_tsum_sub hπ k i x]
  congr 1
  refine tsum_congr fun y ↦ ?_
  symm
  calc ∑' z : 𝒳, π.real {y} * ((P ^ i) y).real {z} *
          lookAheadContrib P k x y * lookAheadContrib P k x z
      = π.real {y} * lookAheadContrib P k x y *
          ∑' z : 𝒳, ((P ^ i) y).real {z} * lookAheadContrib P k x z := by
        rw [← tsum_mul_left]
        exact tsum_congr fun z ↦ by ring
    _ = π.real {y} * lookAheadContrib P k x y * lookAheadContrib P (i + k) x y := by
        rw [tsum_pow_mul_lookAheadContrib_eq P i k x y]

/-- For every `i : ℕ`, `ptLagCov P π k i` is summable over `x : 𝒳` (without needing uniform
ergodicity). -/
theorem summable_ptLagCov {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (k i : ℕ) :
    Summable (ptLagCov P π k i) := by
  refine (summable_singleton_π (π := π)).of_norm_bounded fun x ↦ ?_
  rw [Real.norm_eq_abs, ptLagCov_def]
  have hs := summable_ptLagCov_term_mul (P := P) (π := π) k x
    (φ := fun y ↦ lookAheadContrib P (i + k) x y - π.real {x}) fun y ↦ abs_sub_le_iff.mpr
      ⟨by linarith [lookAheadContrib_le_one P (i + k) x y,
          (measureReal_nonneg : 0 ≤ π.real {x})],
        by linarith [lookAheadContrib_nonneg P (i + k) x y,
          (measureReal_le_one : π.real {x} ≤ 1)]⟩
  have h1 := norm_tsum_le_tsum_norm hs.norm
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hterm_le (y : 𝒳) :
      ‖π.real {y} * lookAheadContrib P k x y *
        (lookAheadContrib P (i + k) x y - π.real {x})‖ ≤
      π.real {y} * lookAheadContrib P k x y := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg (lookAheadContrib_nonneg P k x y)]
    refine mul_le_of_le_one_right (mul_nonneg measureReal_nonneg (lookAheadContrib_nonneg _ _ _ _))
      (abs_sub_le_iff.mpr ⟨by linarith [lookAheadContrib_le_one P (i + k) x y,
          (measureReal_nonneg : 0 ≤ π.real {x})],
        by linarith [lookAheadContrib_nonneg P (i + k) x y,
          (measureReal_le_one : π.real {x} ≤ 1)]⟩)
  have hs_k : Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P k x y := by
    simpa only [mul_one] using summable_ptLagCov_term_mul (P := P) (π := π) k x (φ := fun _ ↦ 1)
      fun _ ↦ by norm_num
  have h2 := hs.norm.tsum_le_tsum hterm_le hs_k
  have hmean := integral_lookAheadContrib_eq hπ k x
  rw [integral_countable (Integrable.of_bound
    (measurable_lookAheadContrib P k x).aestronglyMeasurable 1 (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
      exact lookAheadContrib_le_one _ _ _ _))] at hmean
  simp_rw [smul_eq_mul] at hmean
  exact h2.trans_eq hmean

private lemma tsum_abs_ptLagCov_le_of_tvDist {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] {C ρ : ℝ}
    (htv : ∀ (n : ℕ) (x : 𝒳), tvDist ((P ^ n) x) π ≤ C * ρ ^ n) (k i : ℕ) :
    Summable (fun x : 𝒳 ↦ |ptLagCov P π k i x|) ∧
      ∑' x : 𝒳, |ptLagCov P π k i x| ≤ C * ρ ^ (i + k) := by
  let g : 𝒳 → 𝒳 → ℝ := fun y x ↦ π.real {y} * |((P ^ (i + k)) y).real {x} - π.real {x}|
  have hg_nn : 0 ≤ Function.uncurry g := fun _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _)
  have hg_y (y : 𝒳) : Summable (g y) :=
    summable_abs_measureReal_singleton_sub.mul_left (π.real {y})
  have hg_tsum_y (y : 𝒳) : ∑' x : 𝒳, g y x ≤ π.real {y} * (C * ρ ^ (i + k)) := by
    dsimp only [g]
    rw [tsum_mul_left, ← tvDist_eq_tsum_abs_singleton]
    exact mul_le_mul_of_nonneg_left (htv (i + k) y) measureReal_nonneg
  have hg_outer : Summable fun y : 𝒳 ↦ ∑' x : 𝒳, g y x :=
    (summable_singleton_π.mul_right (C * ρ ^ (i + k))).of_nonneg_of_le
      (fun y ↦ tsum_nonneg fun x ↦ hg_nn (y, x)) hg_tsum_y
  have hg_prod : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg hg_nn).mpr ⟨hg_y, hg_outer⟩
  have hg_symm : Summable fun p : 𝒳 × 𝒳 ↦ Function.uncurry g p.swap := hg_prod.prod_symm
  have hg_x (x : 𝒳) : Summable fun y : 𝒳 ↦ g y x := hg_symm.prod_factor x
  have hg_swap : Summable fun x : 𝒳 ↦ ∑' y : 𝒳, g y x := hg_symm.prod
  have hpi_sum : ∑' y : 𝒳, π.real {y} = 1 := by
    have h := ENNReal.tsum_toReal_eq (fun y : 𝒳 ↦ measure_ne_top π {y})
    have hu : ∑' y : 𝒳, π {y} = π univ := by
      conv_rhs => rw [← Measure.sum_smul_dirac π]
      rw [Measure.sum_apply _ MeasurableSet.univ]
      exact (tsum_congr fun y ↦ by simp).symm
    rw [hu, measure_univ, ENNReal.toReal_one] at h
    simpa only [Measure.real] using h.symm
  have htsum_swap_le : ∑' x : 𝒳, ∑' y : 𝒳, g y x ≤ C * ρ ^ (i + k) := by
    rw [hg_prod.tsum_comm' hg_y hg_x]
    refine (hg_outer.tsum_le_tsum hg_tsum_y (summable_singleton_π.mul_right _)).trans_eq ?_
    rw [tsum_mul_right, hpi_sum, one_mul]
  have hpt_le (x : 𝒳) : |ptLagCov P π k i x| ≤ ∑' y : 𝒳, g y x := by
    have hs := summable_ptLagCov_term_mul (P := P) (π := π) k x
      (φ := fun y ↦ lookAheadContrib P (i + k) x y - π.real {x}) fun y ↦ abs_sub_le_iff.mpr
        ⟨by linarith [lookAheadContrib_le_one P (i + k) x y,
            (measureReal_nonneg : 0 ≤ π.real {x})],
          by linarith [lookAheadContrib_nonneg P (i + k) x y,
            (measureReal_le_one : π.real {x} ≤ 1)]⟩
    have hnorm := norm_tsum_le_tsum_norm hs.norm
    simp_rw [Real.norm_eq_abs] at hnorm
    rw [ptLagCov_def]
    refine hnorm.trans (hs.norm.tsum_le_tsum (fun y ↦ ?_) (hg_x x))
    rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
    calc π.real {y} * lookAheadContrib P k x y * |lookAheadContrib P (i + k) x y - π.real {x}|
        ≤ π.real {y} * 1 * |lookAheadContrib P (i + k) x y - π.real {x}| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (lookAheadContrib_le_one _ _ _ _) measureReal_nonneg)
            (abs_nonneg _)
      _ = g y x := by simp only [mul_one, g, lookAheadContrib_def]
  have hsum_abs : Summable fun x : 𝒳 ↦ |ptLagCov P π k i x| :=
    hg_swap.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt_le
  exact ⟨hsum_abs, (hsum_abs.tsum_le_tsum hpt_le hg_swap).trans htsum_swap_le⟩

/-- Absolute summability of `x ↦ |ptLagCov P π k i x|` under uniform ergodicity. -/
theorem summable_abs_ptLagCov {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (k i : ℕ) :
    Summable fun x : 𝒳 ↦ |ptLagCov P π k i x| := by
  obtain ⟨_, _, _, _, _, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  exact (tsum_abs_ptLagCov_le_of_tvDist htv k i).1

/-- Joint `𝒳 × ℕ` absolute summability of `(x, i) ↦ |ptLagCov P π k (i + 1) x|`. -/
theorem summable_abs_ptLagCov_prod {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (k : ℕ) :
    Summable fun p : 𝒳 × ℕ ↦ |ptLagCov P π k (p.2 + 1) p.1| := by
  obtain ⟨C, _, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  let h : ℕ → 𝒳 → ℝ := fun i x ↦ |ptLagCov P π k (i + 1) x|
  have hprod : Summable (Function.uncurry h) :=
    (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mpr
      ⟨fun i ↦ (tsum_abs_ptLagCov_le_of_tvDist htv k (i + 1)).1,
        (((summable_geometric_of_lt_one hρ0 hρ1).comp_injective
          fun a b hab ↦ by omega : Summable fun i : ℕ ↦ ρ ^ (i + 1 + k)).mul_left C).of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
          (fun i ↦ (tsum_abs_ptLagCov_le_of_tvDist htv k (i + 1)).2)⟩
  exact hprod.prod_symm

/-- Pointwise lag-covariance series `i ↦ ptLagCov P π k (i + 1) x` is summable at every `x`. -/
theorem summable_ptLagCov_nat_apply {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (k : ℕ) (x : 𝒳) :
    Summable fun i : ℕ ↦ ptLagCov P π k (i + 1) x :=
  ((summable_abs_ptLagCov_prod hP k).of_abs).prod_factor x

/-- Summability of `i ↦ ∑' x, ptLagCov P π k (i + 1) x` over `i : ℕ`. -/
theorem summable_ptLagCov_nat {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (k : ℕ) :
    Summable fun i : ℕ ↦ ∑' x : 𝒳, ptLagCov P π k (i + 1) x :=
  (((summable_abs_ptLagCov_prod hP k).of_abs).prod_symm).prod

/-- **Lemma 2.1 (`lem:summability`), part 1**: `∑_{x ∈ 𝒳} σ_k^2(x) < ∞`. -/
theorem summable_asymptoticVarPt {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (k : ℕ) :
    Summable (asymptoticVarPt P π k) := by
  have hprod : Summable fun p : 𝒳 × ℕ ↦ ptLagCov P π k (p.2 + 1) p.1 :=
    (summable_abs_ptLagCov_prod hP k).of_abs
  rw [show asymptoticVarPt P π k =
      fun x ↦ ptLagCov P π k 0 x + 2 * ∑' i : ℕ, ptLagCov P π k (i + 1) x from
    funext fun x ↦ asymptoticVarPt_eq_ptLagCov hπ k x]
  exact (summable_ptLagCov hπ k 0).add (hprod.prod.mul_left 2)

private lemma sum_Icc_abs_diff_eq (n : ℕ) (φ : ℕ → ℝ) :
    ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, φ (max a b - min a b) =
      (n : ℝ) * φ 0 + 2 * ∑ i ∈ Finset.Icc 1 n, ((n - i : ℕ) : ℝ) * φ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hrefl : ∑ a ∈ Finset.Icc 1 n, φ (n + 1 - a) = ∑ i ∈ Finset.Icc 1 n, φ i := by
      have h := Finset.sum_image (f := φ) (s := Finset.Icc 1 n) (g := fun a ↦ n + 1 - a)
        (fun a ha b hb hab ↦ by
          dsimp only at hab
          have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega)
      rw [show (Finset.Icc 1 n).image (fun a ↦ n + 1 - a) = Finset.Icc 1 n by
        ext i; simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨fun ⟨a, ha, hia⟩ ↦ by have ha' := ha; omega,
          fun hi ↦ ⟨n + 1 - i, by omega, by omega⟩⟩] at h
      exact h.symm
    have hmax_a : ∑ a ∈ Finset.Icc 1 n, φ (max a (n + 1) - min a (n + 1)) =
        ∑ a ∈ Finset.Icc 1 n, φ (n + 1 - a) := Finset.sum_congr rfl fun a ha ↦ by
      have := (Finset.mem_Icc.mp ha).2; rw [max_eq_right (by omega), min_eq_left (by omega)]
    have hmax_b : ∑ b ∈ Finset.Icc 1 n, φ (max (n + 1) b - min (n + 1) b) =
        ∑ b ∈ Finset.Icc 1 n, φ (n + 1 - b) := Finset.sum_congr rfl fun b hb ↦ by
      have := (Finset.mem_Icc.mp hb).2; rw [max_eq_left (by omega), min_eq_right (by omega)]
    have hrhs_step : ∑ i ∈ Finset.Icc 1 (n + 1), ((n + 1 - i : ℕ) : ℝ) * φ i =
        (∑ i ∈ Finset.Icc 1 n, ((n - i : ℕ) : ℝ) * φ i) + ∑ i ∈ Finset.Icc 1 n, φ i := by
      rw [hins, Finset.sum_insert hnot, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 := (Finset.mem_Icc.mp hi).2
      rw [show n + 1 - i = (n - i) + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    calc ∑ a ∈ Finset.Icc 1 (n + 1), ∑ b ∈ Finset.Icc 1 (n + 1), φ (max a b - min a b)
        = ∑ b ∈ insert (n + 1) (Finset.Icc 1 n), φ (max (n + 1) b - min (n + 1) b) +
            ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ insert (n + 1) (Finset.Icc 1 n), φ (max a b - min a b) := by
          rw [hins, Finset.sum_insert hnot]
      _ = (φ 0 + ∑ b ∈ Finset.Icc 1 n, φ (max (n + 1) b - min (n + 1) b)) +
            ∑ a ∈ Finset.Icc 1 n,
              (φ (max a (n + 1) - min a (n + 1)) +
                ∑ b ∈ Finset.Icc 1 n, φ (max a b - min a b)) := by
          rw [Finset.sum_insert hnot, max_self, min_self, Nat.sub_self]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_insert hnot
      _ = (φ 0 + ∑ b ∈ Finset.Icc 1 n, φ (n + 1 - b)) +
            ((∑ a ∈ Finset.Icc 1 n, φ (n + 1 - a)) +
              ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, φ (max a b - min a b)) := by
          rw [hmax_b, Finset.sum_add_distrib, hmax_a]
      _ = ((n + 1 : ℕ) : ℝ) * φ 0 +
            2 * ∑ i ∈ Finset.Icc 1 (n + 1), (((n + 1) - i : ℕ) : ℝ) * φ i := by
          rw [ih, hrefl, hrhs_step, Nat.cast_add, Nat.cast_one]; ring

/-- Exact finite-`n` pointwise variance formula for `lookAheadEst` under stationary
`IsMarkovScheme X π P Q`. -/
theorem variance_lookAheadEst_eq_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k n : ℕ) (x : 𝒳) :
    Var[lookAheadEst P X k n x; Q] =
      (n : ℝ)⁻¹ * ptLagCov P π k 0 x +
        2 * ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ((n : ℝ) - (i : ℝ)) * ptLagCov P π k i x := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show lookAheadEst P X k 0 x = (0 : Ω → ℝ) by
      ext ω; simp [lookAheadEst_def], variance_zero]
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let fx : 𝒳 → ℝ := ({x} : Set 𝒳).indicator 1
  have hfx_mem : MemLp fx 2 π :=
    MemLp.of_bound (measurable_const.indicator (measurableSet_singleton x)).aestronglyMeasurable 1
      (.of_forall fun y ↦ by by_cases hy : y = x <;> simp [fx, hy])
  have hest_eq : lookAheadEst P X k n x = fun ω ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, lookAheadContrib P k x (X i ω) := by
    ext ω; exact lookAheadEst_def P X k n x ω
  have hmem_i (i : ℕ) (hi : 1 ≤ i) : MemLp (fun ω ↦ lookAheadContrib P k x (X i ω)) 2 Q :=
    MemLp.of_bound ((measurable_lookAheadContrib P k x).comp_aemeasurable
      (hX.hasLaw_stationary hπ hi).aemeasurable).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
        exact lookAheadContrib_le_one _ _ _ _)
  rw [hest_eq, variance_const_mul,
    show (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, lookAheadContrib P k x (X i ω)) =
        ∑ i ∈ Finset.Icc 1 n, fun ω ↦ lookAheadContrib P k x (X i ω) by ext ω; simp,
    variance_sum' fun i hi ↦ hmem_i i (Finset.mem_Icc.mp hi).1, inv_pow]
  have hcov (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      cov[fun ω ↦ lookAheadContrib P k x (X a ω),
        fun ω ↦ lookAheadContrib P k x (X b ω); Q] = ptLagCov P π k (max a b - min a b) x := by
    have h1 := cov_lookAheadContrib_fun_eq_of_isMarkovScheme hπ hX hfx_mem k k ha hb
    simp_rw [fx, integralOp_pow_indicator_singleton,
      integral_indicator_one (measurableSet_singleton x)] at h1
    rw [h1]
    by_cases hab : a ≤ b
    · simp only [hab, ↓reduceIte]
      rw [max_eq_right hab, min_eq_left hab, ptLagCov_eq_tsum_pow_sub hπ k _ x]
    · have hba := le_of_not_ge hab
      simp only [hab, ↓reduceIte]
      rw [max_eq_left hba, min_eq_right hba, ptLagCov_eq_tsum_pow_sub hπ k _ x]
  have hsum_rew : ∑ i ∈ Finset.Icc 1 n, ((n - i : ℕ) : ℝ) * ptLagCov P π k i x =
      ∑ i ∈ Finset.Icc 1 n, ((n : ℝ) - (i : ℝ)) * ptLagCov P π k i x :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Nat.cast_sub (Finset.mem_Icc.mp hi).2]
  rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
      hcov a b (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1,
    sum_Icc_abs_diff_eq n (fun i ↦ ptLagCov P π k i x), hsum_rew, mul_add, ← mul_assoc,
    show ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) = (n : ℝ)⁻¹ by field_simp [hn_pos.ne']]
  ring

/-- Exact finite-`n` `totalVariance` formula for `lookAheadEst` under stationary
`IsMarkovScheme X π P Q`. -/
theorem totalVariance_lookAheadEst_eq_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k n : ℕ) :
    totalVariance (lookAheadEst P X k n) Q =
      (n : ℝ)⁻¹ * (∑' x : 𝒳, ptLagCov P π k 0 x) +
        2 * ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ((n : ℝ) - (i : ℝ)) *
          ∑' x : 𝒳, ptLagCov P π k i x := by
  have hvar (x : 𝒳) := variance_lookAheadEst_eq_of_isMarkovScheme hπ hX k n x
  have hs0 : Summable fun x : 𝒳 ↦ (n : ℝ)⁻¹ * ptLagCov P π k 0 x :=
    (summable_ptLagCov hπ k 0).mul_left _
  have hs_sum : Summable fun x : 𝒳 ↦
      2 * ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ((n : ℝ) - (i : ℝ)) * ptLagCov P π k i x :=
    (summable_sum fun i _ ↦ (summable_ptLagCov hπ k i).mul_left _).mul_left _
  rw [totalVariance_def]
  simp_rw [hvar]
  rw [hs0.tsum_add hs_sum, tsum_mul_left, tsum_mul_left,
    Summable.tsum_finsetSum fun i _ ↦ (summable_ptLagCov hπ k i).mul_left _]
  simp_rw [tsum_mul_left]

private lemma totalVariance_sub_asymptotic_eq_and_tendsto {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ) :
    ∃ E : ℕ → ℝ,
      Tendsto E atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < n →
        totalVariance (lookAheadEst P X k n) Q - (n : ℝ)⁻¹ * ∑' x : 𝒳, asymptoticVarPt P π k x =
          -2 * (n : ℝ)⁻¹ * E n := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  let S (i : ℕ) : ℝ := ∑' x : 𝒳, ptLagCov P π k i x
  let E (n : ℕ) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * S i + ∑' i : ℕ, S (i + n + 1)
  have hS_bd (i : ℕ) : |S i| ≤ C * ρ ^ (i + k) := by
    have hsum := tsum_abs_ptLagCov_le_of_tvDist htv k i
    have hnorm_sum : Summable fun x : 𝒳 ↦ ‖ptLagCov P π k i x‖ := by
      simpa only [Real.norm_eq_abs] using hsum.1
    have h1 := norm_tsum_le_tsum_norm hnorm_sum
    simpa only [Real.norm_eq_abs] using h1.trans hsum.2
  have hsum_S : Summable fun i : ℕ ↦ S (i + 1) := summable_ptLagCov_nat hP k
  have hsum_prod : Summable fun p : 𝒳 × ℕ ↦ ptLagCov P π k (p.2 + 1) p.1 :=
    (summable_abs_ptLagCov_prod hP k).of_abs
  have hV_eq : ∑' x : 𝒳, asymptoticVarPt P π k x = S 0 + 2 * ∑' i : ℕ, S (i + 1) := by
    simp_rw [asymptoticVarPt_eq_ptLagCov hπ k]
    rw [(summable_ptLagCov hπ k 0).tsum_add (hsum_prod.prod.mul_left 2), tsum_mul_left]
    congr 2
    exact (hsum_prod.tsum_comm' (fun x ↦ hsum_prod.prod_factor x) fun i ↦
      hsum_prod.prod_symm.prod_factor i).symm
  refine ⟨E, ?_, fun n hn ↦ ?_⟩
  · have hbound (n : ℕ) (hn : 1 ≤ n) : |E n| ≤
        (n : ℝ)⁻¹ * (C * ρ ^ k * (ρ / (1 - ρ) ^ 2)) + C * ρ ^ k * (1 - ρ)⁻¹ * ρ ^ (n + 1) := by
      have hterm1 : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * S i| ≤
          (n : ℝ)⁻¹ * (C * ρ ^ k * (ρ / (1 - ρ) ^ 2)) := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
        calc |∑ i ∈ Finset.Icc 1 n, (i : ℝ) * S i|
            ≤ ∑ i ∈ Finset.Icc 1 n, |(i : ℝ) * S i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * (C * ρ ^ (i + k)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
              exact mul_le_mul_of_nonneg_left (hS_bd i) (Nat.cast_nonneg i)
          _ = C * ρ ^ k * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * ρ ^ i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
          _ ≤ C * ρ ^ k * (ρ / (1 - ρ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (pow_nonneg hρ0 k))
              have hs_geom : Summable fun i : ℕ ↦ (i : ℝ) * ρ ^ i :=
                (hasSum_coe_mul_geometric_of_norm_lt_one (r := ρ)
                  (by simpa [Real.norm_eq_abs, abs_of_nonneg hρ0] using hρ1)).summable
              exact (hs_geom.sum_le_tsum (Finset.Icc 1 n) fun i _ ↦
                mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hρ0 i)).trans_eq
                (hasSum_coe_mul_geometric_of_norm_lt_one (r := ρ)
                  (by simpa [Real.norm_eq_abs, abs_of_nonneg hρ0] using hρ1)).tsum_eq
      have hterm2 : |∑' i : ℕ, S (i + n + 1)| ≤ C * ρ ^ k * (1 - ρ)⁻¹ * ρ ^ (n + 1) := by
        have hs_geom : Summable fun i : ℕ ↦ C * ρ ^ (i + n + 1 + k) := by
          have := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (C * ρ ^ (n + 1 + k))
          refine this.congr fun i ↦ ?_
          rw [show i + n + 1 + k = i + (n + 1 + k) by omega, pow_add]; ring
        have hs_abs : Summable fun i : ℕ ↦ |S (i + n + 1)| :=
          hs_geom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun i ↦ hS_bd (i + n + 1)
        have hnorm_shift : Summable fun i : ℕ ↦ ‖S (i + n + 1)‖ := by
          simpa only [Real.norm_eq_abs] using hs_abs
        have h1 : ‖∑' i : ℕ, S (i + n + 1)‖ ≤ ∑' i : ℕ, ‖S (i + n + 1)‖ :=
          norm_tsum_le_tsum_norm hnorm_shift
        rw [Real.norm_eq_abs] at h1
        simp_rw [Real.norm_eq_abs] at h1
        refine h1.trans ((hs_abs.tsum_le_tsum (fun i ↦ hS_bd (i + n + 1)) hs_geom).trans_eq ?_)
        have hrew : (fun i : ℕ ↦ C * ρ ^ (i + n + 1 + k)) =
            fun i : ℕ ↦ (C * ρ ^ k * ρ ^ (n + 1)) * ρ ^ i := by
          ext i; rw [show i + n + 1 + k = i + (n + 1 + k) by omega, pow_add, pow_add]; ring
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]; ring
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * (C * ρ ^ k * (ρ / (1 - ρ) ^ 2)) + C * ρ ^ k * (1 - ρ)⁻¹ * ρ ^ (n + 1))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (C * ρ ^ k * (ρ / (1 - ρ) ^ 2))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const _
      have h2 : Tendsto (fun n : ℕ ↦ C * ρ ^ k * (1 - ρ)⁻¹ * ρ ^ (n + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
            (tendsto_add_atTop_nat 1)).const_mul _
      simpa only [add_zero] using h1.add h2
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.mpr ⟨1, fun n hn ↦ by
          simpa only [sub_zero, Real.norm_eq_abs] using hbound n hn⟩)
        hlim_rhs
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsplit_S : ∑' i : ℕ, S (i + 1) =
        (∑ i ∈ Finset.Icc 1 n, S i) + ∑' i : ℕ, S (i + n + 1) := by
      rw [← hsum_S.sum_add_tsum_nat_add n]
      congr 1
      rw [Finset.range_eq_Ico, show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
      exact Finset.sum_Ico_add' S 0 n 1
    rw [totalVariance_lookAheadEst_eq_of_isMarkovScheme hπ hX k n, hV_eq, hsplit_S]
    have hsub_sum : ∑ i ∈ Finset.Icc 1 n, ((n : ℝ) - (i : ℝ)) * S i =
        (n : ℝ) * (∑ i ∈ Finset.Icc 1 n, S i) - ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * S i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsub_sum]
    dsimp only [E]
    field_simp [hn_pos.ne']
    ring

/-- **Lemma 2.1 (`lem:summability`), part 2 (`eq:sumvar:markov:stationary`)**:
`totalVariance (lookAheadEst P X k n) Q = n⁻¹ * ∑_x σ_k^2(x) + o(n⁻¹)`. -/
theorem lem_2_1_summability {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ) :
    (fun n : ℕ ↦
        totalVariance (lookAheadEst P X k n) Q - (n : ℝ)⁻¹ * ∑' x : 𝒳, asymptoticVarPt P π k x)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  obtain ⟨E, hE_lim, hE_eq⟩ := totalVariance_sub_asymptotic_eq_and_tendsto hP hπ hX k
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h2E : Tendsto (fun n : ℕ ↦ 2 * |E n|) atTop (𝓝 0) := by
    simpa only [mul_zero, abs_zero] using (hE_lim.abs).const_mul 2
  filter_upwards [(tendsto_order.mp h2E).2 c hc, eventually_ge_atTop 1] with n hn h1
  rw [hE_eq n h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg zero_le_two, mul_assoc, mul_comm |(n : ℝ)⁻¹| |E n|, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn.le (abs_nonneg _)

/-- Scaled total variance convergence `n * totalVariance → ∑' x, asymptoticVarPt P π k x`. -/
theorem tendsto_mul_totalVariance_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * totalVariance (lookAheadEst P X k n) Q) atTop
      (𝓝 (∑' x : 𝒳, asymptoticVarPt P π k x)) := by
  obtain ⟨E, hE_lim, hE_eq⟩ := totalVariance_sub_asymptotic_eq_and_tendsto hP hπ hX k
  have hdiff : Tendsto (fun n : ℕ ↦
      (n : ℝ) * totalVariance (lookAheadEst P X k n) Q - ∑' x : 𝒳, asymptoticVarPt P π k x)
      atTop (𝓝 0) := by
    have h2E : Tendsto (fun n : ℕ ↦ -2 * E n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hE_lim.const_mul (-2)
    refine h2E.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 := congrArg ((n : ℝ) * ·) (hE_eq n hn)
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h1
    dsimp only
    rw [h1]
    field_simp [hn_pos.ne']
  simpa only [zero_add, sub_add_cancel] using hdiff.add_const (∑' x : 𝒳, asymptoticVarPt P π k x)

/-- **Equation (`eq:mseinfty:stationaryMC`)**: under stationary `IsMarkovScheme X π P Q` and
uniform ergodicity, `asymptoticMSE (lookAheadEst P X k) π Q = ENNReal.ofReal (∑' x, σ_k^2(x))`. -/
theorem asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ) :
    asymptoticMSE (fun n x ↦ lookAheadEst P X k n x) π Q =
      ENNReal.ofReal (∑' x : 𝒳, asymptoticVarPt P π k x) := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hmse_eq : ∀ n : ℕ, 0 < n →
      totalMSE (lookAheadEst P X k n) π Q = totalVariance (lookAheadEst P X k n) Q := by
    intro n hn
    have hpt (x : 𝒳) : pointwiseMSE (lookAheadEst P X k n x) (π.real {x}) Q =
        Var[lookAheadEst P X k n x; Q] := by
      have hmem : MemLp (lookAheadEst P X k n x) 2 Q := by
        have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, lookAheadContrib P k x (X i ω)) 2 Q := by
          rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, lookAheadContrib P k x (X i ω)) =
              ∑ i ∈ Finset.Icc 1 n, fun ω ↦ lookAheadContrib P k x (X i ω) by ext ω; simp]
          exact memLp_finsetSum' _ fun i hi ↦ MemLp.of_bound
            ((measurable_lookAheadContrib P k x).comp_aemeasurable
              (hX.hasLaw_stationary hπ (Finset.mem_Icc.mp hi).1).aemeasurable).aestronglyMeasurable
            1 (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
              exact lookAheadContrib_le_one _ _ _ _)
        rw [show lookAheadEst P X k n x = fun ω ↦
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, lookAheadContrib P k x (X i ω) by
          ext ω; exact lookAheadEst_def P X k n x ω]
        exact hsum.const_mul _
      rw [pointwiseMSE_eq_sq_bias_add_variance (π.real {x}) hmem, pointwiseBias_def,
        integral_lookAheadEst_eq_of_isMarkovScheme hπ hX k hn x, sub_self, sq, mul_zero, zero_add]
    simp_rw [totalMSE_def, totalVariance_def, hpt]
  have hlim : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ) * totalMSE (lookAheadEst P X k n) π Q)) atTop
      (𝓝 (ENNReal.ofReal (∑' x : 𝒳, asymptoticVarPt P π k x))) := by
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_mul_totalVariance_of_isMarkovScheme hP hπ hX k)
    refine ht.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [Function.comp_def]
    rw [hmse_eq n hn]
  rw [asymptoticMSE_def]
  exact hlim.limsup_eq

end Lemma2_1

end Papers.arxiv_2610_04069
