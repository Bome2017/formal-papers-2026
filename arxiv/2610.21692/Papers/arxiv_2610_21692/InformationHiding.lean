module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Liang and Luo Luo,
   "On the Complexity of Finding Stationary Points in Stochastic (L_0, L_1)-Smooth Nonconvex
   Optimization", arXiv:2610.21692 (v1), https://arxiv.org/abs/2610.21692.
   Original paper copyright (c) 2026 Yanpeng Liang, Luo Luo (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode (Sec. 5 disclaimer of warranties;
   provided without warranties). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import Papers.arxiv_2610_21692.HardChain
public import Papers.arxiv_2610_21692.ProblemSetting

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Information-Hiding Masking Potential and Stochastic Zero-Chain Oracle

Formalization of the Bernoulli information-hiding perturbation $Q_T$ and the stochastic hard
zero-chain $\bar F_T$ from Section 4 (`\label{sec:lower-bound}`) and Appendix B.1 of Yanpeng Liang
and Luo Luo, *On the Complexity of Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth
Nonconvex Optimization* (`arXiv:2610.21692v1`), under standard Lean axioms:

1. **Bernoulli($q$) distribution and centered multiplier $(Z / q - 1)$**: explicit probability
   measure `bernoulliMeasure q` on `Bool`, Bochner integral formula on any real Banach space, and
   centered mean and $p$-th absolute moment bounds for `bernoulliFactor q z`.
2. **Probabilistic zero-chain characterization**: exact equivalence
   `isProbabilisticZeroChain_iff_prob` between `Optimization.IsProbabilisticZeroChain` and
   probability-space event formulations on `EuclideanSpace ℝ (Fin T)`.
3. **Tail-masked sum `maskingQ` ($Q_T$)**: $C^2$ regularity, product-rule gradient expansion,
   single-active-coordinate collapse at `m = coordProg (1 / 2) y`, and uniform Euclidean gradient
   bound `‖gradient (maskingQ T) y‖ ≤ 249`.
4. **Stochastic zero-chain `stochChain` ($\bar F_T$) and `stochChainGrad` ($g_T$)**: explicit
   gradient decomposition, joint Borel measurability, one-step coordinate support and truncation
   invariance for `Z = false` and `Z = true`, unbiasedness `𝔼_Z[g_T(y; Z)] = ∇ f̄_T(y)`, the
   probability-$q$ zero-chain property `IsProbabilisticZeroChain q (bernoulliMeasure q)
   (stochChainGrad T q)`, and sharpness ruling out any parameter `θ < q` when `1 ≤ T`.

## Main declarations

- **Bernoulli($q$) law & multiplier**: `bernoulliMeasure`, `bernoulliMeasure_def`,
  `isProbabilityMeasure_bernoulliMeasure`, `bernoulliMeasure_real_singleton_false`,
  `bernoulliMeasure_real_singleton_true`, `bernoulliMeasure_singleton_false_eq_zero`,
  `integral_bernoulliMeasure`, `bernoulliFactor`, `bernoulliFactor_def`, `bernoulliFactor_false`,
  `bernoulliFactor_true`, `bernoulliFactor_one_true`, `integral_bernoulliFactor_eq_zero`,
  `integral_abs_bernoulliFactor_rpow_eq`, `integral_abs_bernoulliFactor_rpow_le`,
  `integral_abs_bernoulliFactor_one_rpow`.
- **Probabilistic zero-chain characterization**: `isProbabilisticZeroChain_iff_prob`.
- **Tail-masked sum ($Q_T$)**: `maskingQ`, `maskingQ_def`, `maskingQ_apply`,
  `maskingQ_eq_sum_prod_gateSpline`, `contDiff_maskingQ`, `contDiff_one_maskingQ`,
  `differentiable_maskingQ`, `contDiff_one_gradient_maskingQ`, `gradient_maskingQ_eq_sum`,
  `gradient_maskingQ_eq_single`, `norm_gradient_maskingQ_le`.
- **Stochastic zero-chain ($\bar F_T$, $g_T$)**: `stochChain`, `stochChain_def`,
  `stochChain_apply`, `stochChain_false_eq_sum`, `stochChain_true_eq_sum`, `contDiff_stochChain`,
  `contDiff_one_stochChain`, `differentiable_stochChain`, `stochChainGrad`, `stochChainGrad_def`,
  `stochChainGrad_apply`, `stochChainGrad_eq`, `hasGradientAt_stochChain`,
  `measurable_uncurry_stochChainGrad`, `stochChainGrad_false_supp_and_trunc`,
  `coordProg_stochChainGrad_false_le`, `stochChainGrad_true_supp_and_trunc`,
  `coordProg_stochChainGrad_true_le`, `stochChain_mask_one_step`,
  `isProbabilisticZeroChain_stochChainGrad`, `integral_stochChainGrad_eq`,
  `information_hiding_properties`, `stochChainGrad_zero_false`,
  `stochChainGrad_zero_true_apply_zero`, `not_isProbabilisticZeroChain_stochChainGrad_of_lt`.

## Source correspondence

- `\label{def:probabilistic-zero-chain}`, `\eqref{eq:prob-zero-chain-no-progress}`,
  `\eqref{eq:prob-zero-chain-one-progress}`: `Optimization.IsProbabilisticZeroChain`,
  `isProbabilisticZeroChain_iff_prob`, `Optimization.coordTrunc_of_ge`.
- `\eqref{eq:stochastic-chain}`, `\eqref{eq:masking-Q}`, `\eqref{eq:masking-Q-decomposition}`:
  `bernoulliMeasure`, `bernoulliFactor`, `maskingQ`, `maskingQ_eq_sum_prod_gateSpline`,
  `stochChain`, `stochChainGrad`.
- `\eqref{eq:oracle-bernoulli-upper}`, `\eqref{eq:oracle-moment-q-one}`:
  `integral_bernoulliFactor_eq_zero`, `integral_abs_bernoulliFactor_rpow_eq`,
  `integral_abs_bernoulliFactor_rpow_le`, `integral_abs_bernoulliFactor_one_rpow`.
- `\label{lem:mask-one-step}`, `\eqref{eq:theta-tail-reduction}`, `\eqref{eq:theta-s-plus-one}`,
  `\eqref{eq:theta-no-tail-derivative}`, `\eqref{eq:A-tail-zero}`, `\eqref{eq:F-zero-first-s}`,
  `\eqref{eq:F-one-first-s-plus-one}`: `stochChainGrad_false_supp_and_trunc`,
  `coordProg_stochChainGrad_false_le`, `stochChainGrad_true_supp_and_trunc`,
  `coordProg_stochChainGrad_true_le`, `stochChain_mask_one_step`.
- `\label{lem:information-hiding}`, `\eqref{eq:grad-Bi}`, `\eqref{eq:Bi-right-zero}`,
  `\eqref{eq:Bi-left-zero-0}`, `\eqref{eq:Bi-left-zero}`, `\eqref{eq:single-active-B}`,
  `\eqref{eq:Q-gradient-bound}`: `gradient_maskingQ_eq_sum`, `gradient_maskingQ_eq_single`,
  `norm_gradient_maskingQ_le`, `isProbabilisticZeroChain_stochChainGrad`,
  `integral_stochChainGrad_eq`, `information_hiding_properties`.
-/

public section

namespace Papers.arxiv_2610_21692

open Finset MeasureTheory Optimization Set
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### 1. Bernoulli($q$) distribution on `Bool` and centered multiplier $(Z / q - 1)$ -/

/-- Bernoulli($q$) distribution on `Bool`, assigning mass `1 - q` to `false` ($Z = 0$) and mass
`q` to `true` ($Z = 1$). -/
noncomputable def bernoulliMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - q) • Measure.dirac false + ENNReal.ofReal q • Measure.dirac true

/-- Definitional unfolding of `bernoulliMeasure`. -/
theorem bernoulliMeasure_def (q : ℝ) :
    bernoulliMeasure q =
      ENNReal.ofReal (1 - q) • Measure.dirac false + ENNReal.ofReal q • Measure.dirac true := by
  rfl

/-- Measure of `{false}` under `bernoulliMeasure q` in `ℝ≥0∞`. -/
theorem bernoulliMeasure_singleton_false (q : ℝ) :
    bernoulliMeasure q {false} = ENNReal.ofReal (1 - q) := by
  rw [bernoulliMeasure_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton false)]

/-- Measure of `{true}` under `bernoulliMeasure q` in `ℝ≥0∞`. -/
theorem bernoulliMeasure_singleton_true (q : ℝ) :
    bernoulliMeasure q {true} = ENNReal.ofReal q := by
  rw [bernoulliMeasure_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton true)]

/-- At `q = 1`, `bernoulliMeasure 1` assigns zero mass to `{false}`. -/
@[simp]
theorem bernoulliMeasure_singleton_false_eq_zero :
    bernoulliMeasure 1 {false} = 0 := by
  rw [bernoulliMeasure_singleton_false]
  simp

/-- For `0 ≤ q ≤ 1`, `bernoulliMeasure q` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_bernoulliMeasure {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasure q) := by
  refine ⟨?_⟩
  rw [bernoulliMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq₁) hq₀, sub_add_cancel, ENNReal.ofReal_one]

/-- Real-valued probability `(bernoulliMeasure q).real {false} = 1 - q` for `0 ≤ q ≤ 1`. -/
theorem bernoulliMeasure_real_singleton_false {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (bernoulliMeasure q).real {false} = 1 - q := by
  have := isProbabilityMeasure_bernoulliMeasure hq₀ hq₁
  rw [Measure.real_def, bernoulliMeasure_singleton_false,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq₁)]

/-- Real-valued probability `(bernoulliMeasure q).real {true} = q` for `0 ≤ q ≤ 1`. -/
theorem bernoulliMeasure_real_singleton_true {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (bernoulliMeasure q).real {true} = q := by
  have := isProbabilityMeasure_bernoulliMeasure hq₀ hq₁
  rw [Measure.real_def, bernoulliMeasure_singleton_true, ENNReal.toReal_ofReal hq₀]

/-- Bochner integral evaluation against `bernoulliMeasure q` (`0 ≤ q ≤ 1`) in any real Banach
space `E`. -/
theorem integral_bernoulliMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (φ : Bool → E) :
    ∫ z, φ z ∂(bernoulliMeasure q) = (1 - q) • φ false + q • φ true := by
  have := isProbabilityMeasure_bernoulliMeasure hq₀ hq₁
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, add_comm]
  rw [bernoulliMeasure_real_singleton_false hq₀ hq₁, bernoulliMeasure_real_singleton_true hq₀ hq₁]

/-- Centered Bernoulli multiplier $Z / q - 1$ on `Bool`, taking value `-1` at `false` ($Z = 0$) and
`1 / q - 1` at `true` ($Z = 1$). -/
noncomputable def bernoulliFactor (q : ℝ) (z : Bool) : ℝ :=
  (if z then (1 : ℝ) else 0) / q - 1

/-- Definitional unfolding of `bernoulliFactor`. -/
theorem bernoulliFactor_def (q : ℝ) (z : Bool) :
    bernoulliFactor q z = (if z then (1 : ℝ) else 0) / q - 1 := by
  rfl

/-- Evaluation of `bernoulliFactor q` at `false`: `0 / q - 1 = -1`. -/
@[simp, grind =]
theorem bernoulliFactor_false (q : ℝ) : bernoulliFactor q false = -1 := by
  simp [bernoulliFactor_def]

/-- Evaluation of `bernoulliFactor q` at `true`: `1 / q - 1`. -/
@[simp, grind =]
theorem bernoulliFactor_true (q : ℝ) : bernoulliFactor q true = 1 / q - 1 := by
  simp [bernoulliFactor_def]

/-- At `q = 1` and `z = true`, the centered multiplier `bernoulliFactor 1 true` vanishes. -/
theorem bernoulliFactor_one_true : bernoulliFactor 1 true = 0 := by
  simp

/-- Zero-mean identity `∫ z, bernoulliFactor q z ∂(bernoulliMeasure q) = 0` for `0 < q ≤ 1`. -/
theorem integral_bernoulliFactor_eq_zero {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    ∫ z, bernoulliFactor q z ∂(bernoulliMeasure q) = 0 := by
  rw [integral_bernoulliMeasure hq₀.le hq₁]
  simp only [bernoulliFactor_false, bernoulliFactor_true, smul_eq_mul]
  field_simp [hq₀.ne']
  ring

/-- Exact $p$-th absolute moment formula for `bernoulliFactor q` (`0 < q ≤ 1`). -/
theorem integral_abs_bernoulliFactor_rpow_eq {q p : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    ∫ z, |bernoulliFactor q z| ^ p ∂(bernoulliMeasure q) =
      (1 - q) ^ p * q ^ (1 - p) + (1 - q) := by
  rw [integral_bernoulliMeasure hq₀.le hq₁]
  simp only [bernoulliFactor_false, bernoulliFactor_true, smul_eq_mul, abs_neg, abs_one,
    Real.one_rpow, mul_one]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
  have hdiv : 1 / q - 1 = (1 - q) / q := by field_simp [hq₀.ne']
  rw [hdiv, abs_of_nonneg (div_nonneg h1q hq₀.le), Real.div_rpow h1q hq₀.le p]
  have hq_pow : q * ((1 - q) ^ p / q ^ p) = (1 - q) ^ p * q ^ (1 - p) := by
    rw [show 1 - p = 1 + -p by ring, Real.rpow_add hq₀, Real.rpow_one, Real.rpow_neg hq₀.le]
    ring
  rw [hq_pow, add_comm]

/-- Upper bound `∫ z, |bernoulliFactor q z| ^ p ∂(bernoulliMeasure q) ≤ 2 * q ^ (1 - p)` for
`0 < q ≤ 1` and `1 < p`. -/
theorem integral_abs_bernoulliFactor_rpow_le {q p : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hp₁ : 1 < p) :
    ∫ z, |bernoulliFactor q z| ^ p ∂(bernoulliMeasure q) ≤ 2 * q ^ (1 - p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  rw [integral_abs_bernoulliFactor_rpow_eq hq₀ hq₁]
  have h1q_pow : (1 - q) ^ p ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr hq₁) (by linarith) hp₀.le
  have hq_ge_one : 1 ≤ q ^ (1 - p) := by
    rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hq₀.le, ← Real.inv_rpow hq₀.le]
    exact Real.one_le_rpow (one_le_inv₀ hq₀ |>.mpr hq₁) (by linarith)
  have hq_pos : 0 ≤ q ^ (1 - p) := Real.rpow_nonneg hq₀.le (1 - p)
  have hterm1 : (1 - q) ^ p * q ^ (1 - p) ≤ q ^ (1 - p) :=
    mul_le_of_le_one_left hq_pos h1q_pow
  linarith

/-- At `q = 1`, the $p$-th absolute moment of `bernoulliFactor 1` vanishes for every `0 < p`. -/
theorem integral_abs_bernoulliFactor_one_rpow {p : ℝ} (hp : 0 < p) :
    ∫ z, |bernoulliFactor 1 z| ^ p ∂(bernoulliMeasure 1) = 0 := by
  rw [integral_abs_bernoulliFactor_rpow_eq zero_lt_one le_rfl, sub_self,
    Real.zero_rpow hp.ne', zero_mul, add_zero]

/-! ### 2. Probabilistic zero-chain characterization on probability spaces -/

/-- Equivalence between `Optimization.IsProbabilisticZeroChain θ D g` on a probability space
`(Z, D)` and the two probability conditions `1 - θ ≤ D.real noStepSet` and `D.real oneStepSet = 1`
together with `θ ∈ [0, 1]`, joint measurability of `g`, and `D`-null-measurability of both
events. -/
theorem isProbabilisticZeroChain_iff_prob {T : ℕ} {Z : Type*} [MeasurableSpace Z] {θ : ℝ}
    {D : Measure Z} [IsProbabilityMeasure D]
    {g : EuclideanSpace ℝ (Fin T) → Z → EuclideanSpace ℝ (Fin T)} :
    IsProbabilisticZeroChain θ D g ↔
      θ ∈ Set.Icc (0 : ℝ) 1 ∧
      Measurable (Function.uncurry g) ∧
      NullMeasurableSet {z : Z | ∀ y, coordProg 0 (g y z) ≤ coordProg (1 / 4) y ∧
        g y z = g (coordTrunc (coordProg (1 / 4) y) y) z} D ∧
      1 - θ ≤ D.real {z : Z | ∀ y, coordProg 0 (g y z) ≤ coordProg (1 / 4) y ∧
        g y z = g (coordTrunc (coordProg (1 / 4) y) y) z} ∧
      NullMeasurableSet {z : Z | ∀ y, coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
        g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z} D ∧
      D.real {z : Z | ∀ y, coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
        g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z} = 1 := by
  rw [isProbabilisticZeroChain_iff, Set.mem_Icc]
  set oneStepSet : Set Z := {z : Z | ∀ y, coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
    g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z}
  refine ⟨fun ⟨h0, h1, hm, hnm0, hpr0, hc1⟩ ↦ ?_,
    fun ⟨⟨h0, h1⟩, hm, hnm0, hpr0, hnm1, hpr1⟩ ↦ ⟨h0, h1, hm, hnm0, hpr0, ?_⟩⟩
  · have hnm1 : NullMeasurableSet oneStepSet D := by
      rw [← compl_compl oneStepSet]
      exact (NullMeasurableSet.of_null hc1).compl
    have hD1 : D oneStepSet = 1 := by
      have hadd := measure_add_measure_compl₀ hnm1
      rw [hc1, add_zero, measure_univ] at hadd
      exact hadd
    exact ⟨⟨h0, h1⟩, hm, hnm0, hpr0, hnm1, by simp [Measure.real_def, hD1]⟩
  · have hD1 : D oneStepSet = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top D _), ← Measure.real_def, hpr1,
        ENNReal.ofReal_one]
    rw [measure_compl₀ hnm1 (measure_ne_top D _), measure_univ, hD1, tsub_self]

/-! ### 3. Tail-masked sum `maskingQ` ($Q_T$) and uniform gradient bound -/

private lemma exists_index_half_lt_abs_of_lt_coordProg {T : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    {i : Fin T} (hi : i.val < coordProg (1 / 2) y) :
    ∃ k : Fin T, i ≤ k ∧ 1 / 2 < |y k| := by
  rw [coordProg_def] at hi
  by_contra! hall
  have hle : (Finset.univ.filter fun k : Fin T ↦ (1 / 2 : ℝ) < |y k|).sup (fun k ↦ k.val + 1) ≤
      i.val := by
    refine Finset.sup_le fun k hk ↦ ?_
    have hgt : (1 / 2 : ℝ) < |y k| := (Finset.mem_filter.mp hk).2
    have hnot : ¬ i ≤ k := fun hik ↦ (hall k hik).not_gt hgt
    have hlt : k.val < i.val := lt_of_not_ge (fun hle' ↦ hnot (Fin.le_def.mpr hle'))
    omega
  omega

private lemma maskTheta_eq_zero_of_lt_coordProg {T : ℕ} {y : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (hi : i.val < coordProg (1 / 2) y) :
    maskTheta i y = 0 := by
  obtain ⟨k, hik, hk⟩ := exists_index_half_lt_abs_of_lt_coordProg hi
  rw [maskTheta_def]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hik⟩)
    (maskChi_eq_zero_of_half_le_abs hk.le)

private lemma gradient_maskTheta_eq_zero_of_lt_coordProg {T : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    {i : Fin T} (hi : i.val < coordProg (1 / 2) y) :
    gradient (maskTheta i) y = 0 := by
  obtain ⟨k, hik, hk⟩ := exists_index_half_lt_abs_of_lt_coordProg hi
  ext j
  rw [gradient_maskTheta_apply, PiLp.zero_apply]
  split_ifs with hij
  · by_cases hjk : j = k
    · subst hjk
      rw [deriv_maskChi_eq_zero_of_half_le_abs hk.le, zero_mul]
    · have hk_mem : k ∈ (Finset.univ.filter (fun m : Fin T ↦ i ≤ m)).erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hik⟩⟩
      rw [Finset.prod_eq_zero hk_mem (maskChi_eq_zero_of_half_le_abs hk.le), mul_zero]
  · rfl

/-- Tail-masked sum $Q_T(y) = \sum_{i : \mathrm{Fin}\,T} A_i(y)\,\Theta_i(y)$ on
`EuclideanSpace ℝ (Fin T)`. -/
noncomputable def maskingQ (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ i : Fin T, hardChainTerm i y * maskTheta i y

/-- Unapplied definitional unfolding of `maskingQ`. -/
theorem maskingQ_def (T : ℕ) :
    maskingQ T = fun y ↦ ∑ i : Fin T, hardChainTerm i y * maskTheta i y := by
  rfl

/-- Pointwise evaluation of `maskingQ`. -/
@[simp, grind =]
theorem maskingQ_apply (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    maskingQ T y = ∑ i : Fin T, hardChainTerm i y * maskTheta i y := by
  rfl

/-- Explicit expansion of `maskingQ T y` directly in terms of `hardChainTerm` and the quintic
spline `gateSpline`. -/
theorem maskingQ_eq_sum_prod_gateSpline (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    maskingQ T y =
      ∑ i : Fin T, hardChainTerm i y *
        ∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ i ≤ k), (1 - gateSpline (4 * |y k| - 1)) := by
  simp only [maskingQ_apply, maskTheta_def, maskChi_def]

/-- Twice continuous differentiability ($C^2$) of `maskingQ T`. -/
theorem contDiff_maskingQ (T : ℕ) : ContDiff ℝ 2 (maskingQ T) := by
  rw [maskingQ_def]
  exact ContDiff.sum fun i _ ↦ (contDiff_hardChainTerm i).mul (contDiff_maskTheta i)

/-- Continuous differentiability ($C^1$) of `maskingQ T`. -/
theorem contDiff_one_maskingQ (T : ℕ) : ContDiff ℝ 1 (maskingQ T) :=
  (contDiff_maskingQ T).of_le (by norm_num)

/-- Everywhere differentiability of `maskingQ T`. -/
theorem differentiable_maskingQ (T : ℕ) : Differentiable ℝ (maskingQ T) :=
  (contDiff_one_maskingQ T).differentiable one_ne_zero

/-- Continuous differentiability ($C^1$) of `gradient (maskingQ T)`. -/
theorem contDiff_one_gradient_maskingQ (T : ℕ) : ContDiff ℝ 1 (gradient (maskingQ T)) :=
  (contDiff_maskingQ T).gradient_right (by norm_num)

/-- Continuity of `gradient (maskingQ T)`. -/
theorem continuous_gradient_maskingQ (T : ℕ) : Continuous (gradient (maskingQ T)) :=
  (contDiff_one_gradient_maskingQ T).continuous

private lemma hasGradientAt_maskingQ_sum (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    HasGradientAt (maskingQ T)
      (∑ i : Fin T,
        (maskTheta i y • gradient (hardChainTerm i) y +
          hardChainTerm i y • gradient (maskTheta i) y)) y := by
  set D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T))
  rw [hasGradientAt_iff_hasFDerivAt, map_sum, maskingQ_def]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have ha := (differentiable_hardChainTerm i y).hasGradientAt.hasFDerivAt
  have ht := (differentiable_maskTheta i y).hasGradientAt.hasFDerivAt
  refine (ha.fun_mul ht).congr_fderiv ?_
  rw [map_add, map_smul, map_smul, add_comm]

/-- Product-rule expansion of `gradient (maskingQ T) y` over all coordinates `i : Fin T`. -/
theorem gradient_maskingQ_eq_sum (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    gradient (maskingQ T) y =
      ∑ i : Fin T,
        (maskTheta i y • gradient (hardChainTerm i) y +
          hardChainTerm i y • gradient (maskTheta i) y) :=
  (hasGradientAt_maskingQ_sum T y).gradient

/-- Single-active-term collapse of `gradient (maskingQ T) y` at the threshold-`1 / 2` progress
index `m = coordProg (1 / 2) y`: all summands with `i.val < m` vanish via `maskTheta`, and all
summands with `m < i.val` vanish via `hardChainTerm`. -/
theorem gradient_maskingQ_eq_single (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    gradient (maskingQ T) y =
      if hm : coordProg (1 / 2) y < T then
        let idx : Fin T := ⟨coordProg (1 / 2) y, hm⟩
        maskTheta idx y • gradient (hardChainTerm idx) y +
          hardChainTerm idx y • gradient (maskTheta idx) y
      else 0 := by
  rw [gradient_maskingQ_eq_sum]
  set m := coordProg (1 / 2) y
  have hvanish : ∀ i : Fin T, i.val ≠ m →
      maskTheta i y • gradient (hardChainTerm i) y +
        hardChainTerm i y • gradient (maskTheta i) y = 0 := fun i hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [maskTheta_eq_zero_of_lt_coordProg hlt, gradient_maskTheta_eq_zero_of_lt_coordProg hlt,
        zero_smul, smul_zero, add_zero]
    · have hi_pos : 0 < i.val := Nat.zero_le m |>.trans_lt hgt
      have hprev : |y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩| ≤ 1 / 2 :=
        abs_le_of_coordProg_le (le_refl m) (i := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩)
          (by change m ≤ i.val - 1; omega)
      rw [hardChainTerm_eq_zero_of_abs_le_half hi_pos hprev,
        gradient_hardChainTerm_eq_zero_of_abs_le_half hi_pos hprev,
        smul_zero, zero_smul, add_zero]
  by_cases hm : m < T
  · simp only [hm, ↓reduceDIte]
    exact Finset.sum_eq_single ⟨m, hm⟩
      (fun i _ hi ↦ hvanish i fun hv ↦ hi (Fin.ext hv))
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
  · simp only [hm, ↓reduceDIte]
    have hmT : m = T := le_antisymm (coordProg_le (1 / 2) y) (not_lt.mp hm)
    exact Finset.sum_eq_zero fun i _ ↦ hvanish i (by have := i.isLt; omega)

/-- Uniform gradient norm bound `‖gradient (maskingQ T) y‖ ≤ 249` for all dimensions `T : ℕ` and
points `y : EuclideanSpace ℝ (Fin T)`. -/
theorem norm_gradient_maskingQ_le (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    ‖gradient (maskingQ T) y‖ ≤ 249 := by
  rw [gradient_maskingQ_eq_single]
  by_cases hm : coordProg (1 / 2) y < T
  · simp only [hm, ↓reduceDIte]
    set idx : Fin T := ⟨coordProg (1 / 2) y, hm⟩
    obtain ⟨hθ0, hθ1⟩ := maskTheta_mem_Icc idx y
    have ha_val : |hardChainTerm idx y| ≤ 2 := abs_hardChainTerm_le_two idx y
    have ha_grad : ‖gradient (hardChainTerm idx) y‖ ≤ 9 :=
      norm_gradient_hardChainTerm_le_nine idx y
    have hθ_grad : ‖gradient (maskTheta idx) y‖ ≤ 120 := norm_gradient_maskTheta_le idx y
    have htri := norm_add_le (maskTheta idx y • gradient (hardChainTerm idx) y)
      (hardChainTerm idx y • gradient (maskTheta idx) y)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hθ0] at htri
    nlinarith [norm_nonneg (gradient (hardChainTerm idx) y),
      norm_nonneg (gradient (maskTheta idx) y), abs_nonneg (hardChainTerm idx y)]
  · simp only [hm, ↓reduceDIte, norm_zero]
    norm_num

/-! ### 4. Stochastic zero-chain `stochChain`, one-step masking, and information hiding -/

private lemma euclideanSpace_sum_apply {T : ℕ} {α : Type*} (s : Finset α)
    (v : α → EuclideanSpace ℝ (Fin T)) (j : Fin T) :
    (∑ a ∈ s, v a) j = ∑ a ∈ s, v a j :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) v s

/-- Stochastic zero-chain objective $\bar F_T(y; z) = \bar f_T(y) + (z / q - 1) Q_T(y)$ on
`EuclideanSpace ℝ (Fin T) × Bool`. -/
noncomputable def stochChain (T : ℕ) (q : ℝ) (y : EuclideanSpace ℝ (Fin T)) (z : Bool) : ℝ :=
  hardChain T y + bernoulliFactor q z * maskingQ T y

/-- Unapplied definitional unfolding of `stochChain`. -/
theorem stochChain_def (T : ℕ) (q : ℝ) :
    stochChain T q = fun y z ↦ hardChain T y + bernoulliFactor q z * maskingQ T y := by
  rfl

/-- Pointwise evaluation of `stochChain`. -/
@[simp, grind =]
theorem stochChain_apply (T : ℕ) (q : ℝ) (y : EuclideanSpace ℝ (Fin T)) (z : Bool) :
    stochChain T q y z = hardChain T y + bernoulliFactor q z * maskingQ T y := by
  rfl

/-- Componentwise expansion of `stochChain T q y false` as `∑ i, A_i(y) (1 - Θ_i(y))`. -/
theorem stochChain_false_eq_sum (T : ℕ) (q : ℝ) (y : EuclideanSpace ℝ (Fin T)) :
    stochChain T q y false = ∑ i : Fin T, hardChainTerm i y * (1 - maskTheta i y) := by
  rw [stochChain_apply, hardChain_def, maskingQ_apply, bernoulliFactor_false, neg_one_mul,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Componentwise expansion of `stochChain T q y true` as
`∑ i, A_i(y) (1 + (1 / q - 1) Θ_i(y))`. -/
theorem stochChain_true_eq_sum (T : ℕ) (q : ℝ) (y : EuclideanSpace ℝ (Fin T)) :
    stochChain T q y true =
      ∑ i : Fin T, hardChainTerm i y * (1 + (1 / q - 1) * maskTheta i y) := by
  rw [stochChain_apply, hardChain_def, maskingQ_apply, bernoulliFactor_true, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Twice continuous differentiability ($C^2$) of `y ↦ stochChain T q y z`. -/
theorem contDiff_stochChain (T : ℕ) (q : ℝ) (z : Bool) :
    ContDiff ℝ 2 (fun y ↦ stochChain T q y z) :=
  (contDiff_hardChain T).add (contDiff_const.mul (contDiff_maskingQ T))

/-- Continuous differentiability ($C^1$) of `y ↦ stochChain T q y z`. -/
theorem contDiff_one_stochChain (T : ℕ) (q : ℝ) (z : Bool) :
    ContDiff ℝ 1 (fun y ↦ stochChain T q y z) :=
  (contDiff_stochChain T q z).of_le (by norm_num)

/-- Everywhere differentiability of `y ↦ stochChain T q y z`. -/
theorem differentiable_stochChain (T : ℕ) (q : ℝ) (z : Bool) :
    Differentiable ℝ (fun y ↦ stochChain T q y z) :=
  (contDiff_one_stochChain T q z).differentiable one_ne_zero

/-- Stochastic gradient evaluation $g_T(y; z) = \nabla_y \bar F_T(y; z)$ on
`EuclideanSpace ℝ (Fin T)`. -/
noncomputable def stochChainGrad (T : ℕ) (q : ℝ) (y : EuclideanSpace ℝ (Fin T)) (z : Bool) :
    EuclideanSpace ℝ (Fin T) :=
  gradient (fun w ↦ stochChain T q w z) y

/-- Unapplied definitional unfolding of `stochChainGrad`. -/
theorem stochChainGrad_def (T : ℕ) (q : ℝ) :
    stochChainGrad T q = fun y z ↦ gradient (fun w ↦ stochChain T q w z) y := by
  rfl

/-- Pointwise evaluation of `stochChainGrad`. -/
@[simp, grind =]
theorem stochChainGrad_apply (T : ℕ) (q : ℝ) (y : EuclideanSpace ℝ (Fin T)) (z : Bool) :
    stochChainGrad T q y z = gradient (fun w ↦ stochChain T q w z) y := by
  rfl

private lemma hasGradientAt_stochChain_decomp (T : ℕ) (q : ℝ) (y : EuclideanSpace ℝ (Fin T))
    (z : Bool) :
    HasGradientAt (fun w ↦ stochChain T q w z)
      (gradient (hardChain T) y + bernoulliFactor q z • gradient (maskingQ T) y) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul]
  exact (differentiable_hardChain T y).hasGradientAt.hasFDerivAt.fun_add
    ((differentiable_maskingQ T y).hasGradientAt.hasFDerivAt.const_mul (bernoulliFactor q z))

/-- Explicit decomposition `stochChainGrad T q y z = gradient (hardChain T) y +
bernoulliFactor q z • gradient (maskingQ T) y`. -/
theorem stochChainGrad_eq (T : ℕ) (q : ℝ) (y : EuclideanSpace ℝ (Fin T)) (z : Bool) :
    stochChainGrad T q y z =
      gradient (hardChain T) y + bernoulliFactor q z • gradient (maskingQ T) y :=
  (hasGradientAt_stochChain_decomp T q y z).gradient

/-- `HasGradientAt` certificate for `w ↦ stochChain T q w z` at `y` with gradient
`stochChainGrad T q y z`. -/
theorem hasGradientAt_stochChain (T : ℕ) (q : ℝ) (y : EuclideanSpace ℝ (Fin T)) (z : Bool) :
    HasGradientAt (fun w ↦ stochChain T q w z) (stochChainGrad T q y z) y :=
  (differentiable_stochChain T q z y).hasGradientAt

/-- Joint Borel measurability of `Function.uncurry (stochChainGrad T q)` on
`EuclideanSpace ℝ (Fin T) × Bool`. -/
theorem measurable_uncurry_stochChainGrad (T : ℕ) (q : ℝ) :
    Measurable (Function.uncurry (stochChainGrad T q)) := by
  have hcont : ∀ z : Bool, Continuous (fun y : EuclideanSpace ℝ (Fin T) ↦ stochChainGrad T q y z) :=
    fun z ↦ by
      rw [funext fun y ↦ stochChainGrad_eq T q y z]
      exact (contDiff_one_gradient_hardChain T).continuous.add
        ((continuous_gradient_maskingQ T).const_smul (bernoulliFactor q z))
  have huncurry : Function.uncurry (stochChainGrad T q) =
      fun p : EuclideanSpace ℝ (Fin T) × Bool ↦
        if p.2 = true then stochChainGrad T q p.1 true
        else stochChainGrad T q p.1 false := by
    ext ⟨y, z⟩ i
    cases z <;> rfl
  rw [huncurry]
  exact Measurable.ite ((measurableSet_singleton true).preimage measurable_snd)
    ((hcont true).measurable.comp measurable_fst)
    ((hcont false).measurable.comp measurable_fst)

private lemma stochChainGrad_eq_sum_terms (T : ℕ) (q : ℝ) (y : EuclideanSpace ℝ (Fin T))
    (z : Bool) :
    stochChainGrad T q y z =
      ∑ i : Fin T,
        ((1 + bernoulliFactor q z * maskTheta i y) • gradient (hardChainTerm i) y +
          (bernoulliFactor q z * hardChainTerm i y) • gradient (maskTheta i) y) := by
  rw [stochChainGrad_eq, gradient_hardChain_eq_sum, gradient_maskingQ_eq_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_add, smul_smul, smul_smul, add_smul, one_smul, add_assoc]

private lemma maskChi_coordTrunc_eq_of_tail {T m : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (hy : ∀ k : Fin T, m ≤ k.val → |y k| ≤ 1 / 4) (k : Fin T) :
    maskChi (coordTrunc m y k) = maskChi (y k) := by
  rw [coordTrunc_apply]
  split_ifs with hk
  · rfl
  · rw [maskChi_eq_one_of_abs_le_quarter (by norm_num),
      maskChi_eq_one_of_abs_le_quarter (hy k (not_lt.mp hk))]

private lemma deriv_maskChi_coordTrunc_eq_of_tail {T m : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (hy : ∀ k : Fin T, m ≤ k.val → |y k| ≤ 1 / 4) (k : Fin T) :
    deriv maskChi (coordTrunc m y k) = deriv maskChi (y k) := by
  rw [coordTrunc_apply]
  split_ifs with hk
  · rfl
  · rw [deriv_maskChi_eq_zero_of_abs_le_quarter (by norm_num),
      deriv_maskChi_eq_zero_of_abs_le_quarter (hy k (not_lt.mp hk))]

private lemma maskTheta_coordTrunc_eq_of_tail {T m : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (hy : ∀ k : Fin T, m ≤ k.val → |y k| ≤ 1 / 4) (i : Fin T) :
    maskTheta i (coordTrunc m y) = maskTheta i y := by
  simp only [maskTheta_def, maskChi_coordTrunc_eq_of_tail hy]

private lemma gradient_maskTheta_coordTrunc_eq_of_tail {T m : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (hy : ∀ k : Fin T, m ≤ k.val → |y k| ≤ 1 / 4) (i : Fin T) :
    gradient (maskTheta i) (coordTrunc m y) = gradient (maskTheta i) y := by
  ext j
  simp only [gradient_maskTheta_apply, maskChi_coordTrunc_eq_of_tail hy,
    deriv_maskChi_coordTrunc_eq_of_tail hy]

private lemma maskTheta_eq_one_of_tail {T s : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4) {i : Fin T} (hi : s ≤ i.val) :
    maskTheta i y = 1 := by
  rw [maskTheta_def]
  exact Finset.prod_eq_one fun k hk ↦
    maskChi_eq_one_of_abs_le_quarter (hy k (hi.trans (Fin.le_def.mp (Finset.mem_filter.mp hk).2)))

private lemma gradient_maskTheta_apply_eq_zero_of_tail {T s : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4) (i : Fin T) {j : Fin T} (hj : s ≤ j.val) :
    gradient (maskTheta i) y j = 0 := by
  rw [gradient_maskTheta_apply]
  split_ifs
  · rw [deriv_maskChi_eq_zero_of_abs_le_quarter (hy j hj), zero_mul]
  · rfl

private lemma gradient_maskTheta_eq_zero_of_tail {T s : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4) {i : Fin T} (hi : s ≤ i.val) :
    gradient (maskTheta i) y = 0 := by
  ext j
  rw [PiLp.zero_apply, gradient_maskTheta_apply]
  split_ifs with hij
  · rw [deriv_maskChi_eq_zero_of_abs_le_quarter (hy j (hi.trans (Fin.le_def.mp hij))), zero_mul]
  · rfl

private lemma stochChainGrad_false_eq_prefix_sum {T s : ℕ} (hs : s < T) (q : ℝ)
    {y : EuclideanSpace ℝ (Fin T)} (hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4) :
    stochChainGrad T q y false =
      ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.val < s),
        ((1 - maskTheta i y) • gradient (hardChainTerm i) y -
          hardChainTerm i y • gradient (maskTheta i) y) := by
  let sIdx : Fin T := ⟨s, hs⟩
  rw [stochChainGrad_eq_sum_terms, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases his : i.val < s
  · simp only [his, ↓reduceIte, bernoulliFactor_false, neg_one_mul, sub_eq_add_neg, neg_smul]
  · simp only [his, ↓reduceIte]
    have hge : s ≤ i.val := not_lt.mp his
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hi_eq : i = sIdx := Fin.ext heq.symm
      rw [hi_eq, bernoulliFactor_false, maskTheta_eq_one_of_tail hy (le_refl sIdx.val),
        gradient_maskTheta_eq_zero_of_tail hy (le_refl sIdx.val)]
      simp
    · have hi_pos : 0 < i.val := Nat.zero_le s |>.trans_lt hgt
      have hprev : |y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩| ≤ 1 / 2 :=
        (hy ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
          (by change s ≤ i.val - 1; omega)).trans (by norm_num)
      rw [hardChainTerm_eq_zero_of_abs_le_half hi_pos hprev,
        gradient_hardChainTerm_eq_zero_of_abs_le_half hi_pos hprev]
      simp

private lemma stochChainGrad_true_eq_prefix_sum {T s : ℕ} (hs : s < T) (q : ℝ)
    {y : EuclideanSpace ℝ (Fin T)} (hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4) :
    stochChainGrad T q y true =
      ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i ≤ ⟨s, hs⟩),
        ((1 + (1 / q - 1) * maskTheta i y) • gradient (hardChainTerm i) y +
          ((1 / q - 1) * hardChainTerm i y) • gradient (maskTheta i) y) := by
  rw [stochChainGrad_eq_sum_terms, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases his : i ≤ ⟨s, hs⟩
  · simp only [his, ↓reduceIte, bernoulliFactor_true]
  · simp only [his, ↓reduceIte]
    have hgt : s < i.val := lt_of_not_ge fun hle ↦ his (Fin.le_def.mpr hle)
    have hi_pos : 0 < i.val := Nat.zero_le s |>.trans_lt hgt
    have hprev : |y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩| ≤ 1 / 2 :=
      (hy ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
        (by change s ≤ i.val - 1; omega)).trans (by norm_num)
    rw [hardChainTerm_eq_zero_of_abs_le_half hi_pos hprev,
      gradient_hardChainTerm_eq_zero_of_abs_le_half hi_pos hprev]
    simp

/-- **One-step masking for `Z = false`**: if `s < T` and `|y k| ≤ 1 / 4` for all `s ≤ k.val`, then
`stochChainGrad T q y false` is supported on coordinates `< s` and invariant under
`coordTrunc s`. -/
theorem stochChainGrad_false_supp_and_trunc {T s : ℕ} (hs : s < T) (q : ℝ)
    {y : EuclideanSpace ℝ (Fin T)} (hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4) :
    (∀ i ∈ vecSupp (stochChainGrad T q y false), i.val < s) ∧
      stochChainGrad T q y false = stochChainGrad T q (coordTrunc s y) false := by
  have hy_trunc : ∀ k : Fin T, s ≤ k.val → |coordTrunc s y k| ≤ 1 / 4 := fun k hk ↦ by
    rw [coordTrunc_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk.not_gt, abs_zero]
    norm_num
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · by_contra hge
    have hj_ge : s ≤ j.val := not_lt.mp hge
    have hzero : stochChainGrad T q y false j = 0 := by
      rw [stochChainGrad_false_eq_prefix_sum hs q hy, euclideanSpace_sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have his : i.val < s := (Finset.mem_filter.mp hi).2
      change (1 - maskTheta i y) * gradient (hardChainTerm i) y j -
        hardChainTerm i y * gradient (maskTheta i) y j = 0
      rw [gradient_hardChainTerm_apply_eq_zero_of_lt (his.trans_le hj_ge) y,
        gradient_maskTheta_apply_eq_zero_of_tail hy i hj_ge]
      ring
    exact (mem_vecSupp_iff.mp hj) hzero
  · rw [stochChainGrad_false_eq_prefix_sum hs q hy,
      stochChainGrad_false_eq_prefix_sum hs q hy_trunc]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i.val < s := (Finset.mem_filter.mp hi).2
    rw [hardChainTerm_coordTrunc_eq his y, gradient_hardChainTerm_coordTrunc_eq his y,
      maskTheta_coordTrunc_eq_of_tail hy i, gradient_maskTheta_coordTrunc_eq_of_tail hy i]

/-- Coordinate progress bound `coordProg 0 (stochChainGrad T q y false) ≤ s` when `s < T` and
`|y k| ≤ 1 / 4` for all `s ≤ k.val`. -/
theorem coordProg_stochChainGrad_false_le {T s : ℕ} (hs : s < T) (q : ℝ)
    {y : EuclideanSpace ℝ (Fin T)} (hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4) :
    coordProg 0 (stochChainGrad T q y false) ≤ s := by
  rw [coordProg_zero_eq_sup_vecSupp]
  exact Finset.sup_le fun i hi ↦
    Nat.succ_le_of_lt ((stochChainGrad_false_supp_and_trunc hs q hy).1 i hi)

/-- **One-step masking for `Z = true`**: if `s < T` and `|y k| ≤ 1 / 4` for all `s ≤ k.val`, then
`stochChainGrad T q y true` is supported on coordinates `< s + 1` and invariant under
`coordTrunc (s + 1)`. -/
theorem stochChainGrad_true_supp_and_trunc {T s : ℕ} (hs : s < T) (q : ℝ)
    {y : EuclideanSpace ℝ (Fin T)} (hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4) :
    (∀ i ∈ vecSupp (stochChainGrad T q y true), i.val < s + 1) ∧
      stochChainGrad T q y true = stochChainGrad T q (coordTrunc (s + 1) y) true := by
  have hy_s1 : ∀ k : Fin T, s + 1 ≤ k.val → |y k| ≤ 1 / 4 := fun k hk ↦
    hy k ((Nat.le_succ s).trans hk)
  have hy_trunc : ∀ k : Fin T, s ≤ k.val → |coordTrunc (s + 1) y k| ≤ 1 / 4 := fun k hk ↦ by
    rw [coordTrunc_apply]
    split_ifs with hlt
    · exact hy k hk
    · norm_num
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · by_contra hge
    have hj_ge : s + 1 ≤ j.val := not_lt.mp hge
    have hzero : stochChainGrad T q y true j = 0 := by
      rw [stochChainGrad_true_eq_prefix_sum hs q hy, euclideanSpace_sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have his : i.val < s + 1 :=
        Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hi).2)
      change (1 + (1 / q - 1) * maskTheta i y) * gradient (hardChainTerm i) y j +
        ((1 / q - 1) * hardChainTerm i y) * gradient (maskTheta i) y j = 0
      rw [gradient_hardChainTerm_apply_eq_zero_of_lt (his.trans_le hj_ge) y,
        gradient_maskTheta_apply_eq_zero_of_tail hy i ((Nat.le_succ s).trans hj_ge)]
      ring
    exact (mem_vecSupp_iff.mp hj) hzero
  · rw [stochChainGrad_true_eq_prefix_sum hs q hy,
      stochChainGrad_true_eq_prefix_sum hs q hy_trunc]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i.val < s + 1 :=
      Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hi).2)
    rw [hardChainTerm_coordTrunc_eq his y, gradient_hardChainTerm_coordTrunc_eq his y,
      maskTheta_coordTrunc_eq_of_tail hy_s1 i, gradient_maskTheta_coordTrunc_eq_of_tail hy_s1 i]

/-- Coordinate progress bound `coordProg 0 (stochChainGrad T q y true) ≤ s + 1` when `s < T` and
`|y k| ≤ 1 / 4` for all `s ≤ k.val`. -/
theorem coordProg_stochChainGrad_true_le {T s : ℕ} (hs : s < T) (q : ℝ)
    {y : EuclideanSpace ℝ (Fin T)} (hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4) :
    coordProg 0 (stochChainGrad T q y true) ≤ s + 1 := by
  rw [coordProg_zero_eq_sup_vecSupp]
  exact Finset.sup_le fun i hi ↦
    Nat.succ_le_of_lt ((stochChainGrad_true_supp_and_trunc hs q hy).1 i hi)

/-- **Combined one-step masking properties** for both `Z = false` and `Z = true` when `s < T` and
`|y k| ≤ 1 / 4` for all `s ≤ k.val`. -/
theorem stochChain_mask_one_step {T s : ℕ} (hs : s < T) (q : ℝ)
    {y : EuclideanSpace ℝ (Fin T)} (hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4) :
    ((∀ i ∈ vecSupp (stochChainGrad T q y false), i.val < s) ∧
      stochChainGrad T q y false = stochChainGrad T q (coordTrunc s y) false) ∧
    ((∀ i ∈ vecSupp (stochChainGrad T q y true), i.val < s + 1) ∧
      stochChainGrad T q y true = stochChainGrad T q (coordTrunc (s + 1) y) true) :=
  ⟨stochChainGrad_false_supp_and_trunc hs q hy, stochChainGrad_true_supp_and_trunc hs q hy⟩

/-- **Probability-$q$ zero-chain property of `stochChainGrad T q`** under `bernoulliMeasure q` for
`0 < q ≤ 1`. -/
theorem isProbabilisticZeroChain_stochChainGrad (T : ℕ) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    IsProbabilisticZeroChain q (bernoulliMeasure q) (stochChainGrad T q) := by
  have := isProbabilityMeasure_bernoulliMeasure hq₀.le hq₁
  let noStepSet : Set Bool := {z : Bool | ∀ y : EuclideanSpace ℝ (Fin T),
    coordProg 0 (stochChainGrad T q y z) ≤ coordProg (1 / 4) y ∧
      stochChainGrad T q y z = stochChainGrad T q (coordTrunc (coordProg (1 / 4) y) y) z}
  let oneStepSet : Set Bool := {z : Bool | ∀ y : EuclideanSpace ℝ (Fin T),
    coordProg 0 (stochChainGrad T q y z) ≤ 1 + coordProg (1 / 4) y ∧
      stochChainGrad T q y z = stochChainGrad T q (coordTrunc (1 + coordProg (1 / 4) y) y) z}
  have hfalse_no : false ∈ noStepSet := fun y ↦ by
    set s := coordProg (1 / 4) y
    by_cases hs : s < T
    · have hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4 :=
        fun k hk ↦ abs_le_of_coordProg_le (le_refl s) hk
      exact ⟨coordProg_stochChainGrad_false_le hs q hy,
        (stochChainGrad_false_supp_and_trunc hs q hy).2⟩
    · exact ⟨(coordProg_le 0 _).trans (not_lt.mp hs),
        by rw [coordTrunc_of_ge (not_lt.mp hs) y]⟩
  have hone_univ : oneStepSet = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    intro y
    set s := coordProg (1 / 4) y
    by_cases hs : s < T
    · have hy : ∀ k : Fin T, s ≤ k.val → |y k| ≤ 1 / 4 :=
        fun k hk ↦ abs_le_of_coordProg_le (le_refl s) hk
      cases z
      · have hy_trunc1 : ∀ k : Fin T, s ≤ k.val → |coordTrunc (1 + s) y k| ≤ 1 / 4 := fun k hk ↦ by
          rw [coordTrunc_apply]
          split_ifs
          · exact hy k hk
          · norm_num
        refine ⟨(coordProg_stochChainGrad_false_le hs q hy).trans (Nat.le_add_left s 1), ?_⟩
        calc stochChainGrad T q y false
            = stochChainGrad T q (coordTrunc s y) false :=
              (stochChainGrad_false_supp_and_trunc hs q hy).2
          _ = stochChainGrad T q (coordTrunc s (coordTrunc (1 + s) y)) false := by
              rw [coordTrunc_coordTrunc, min_eq_left (Nat.le_add_left s 1)]
          _ = stochChainGrad T q (coordTrunc (1 + s) y) false :=
              (stochChainGrad_false_supp_and_trunc hs q hy_trunc1).2.symm
      · rw [Nat.add_comm 1 s]
        exact ⟨coordProg_stochChainGrad_true_le hs q hy,
          (stochChainGrad_true_supp_and_trunc hs q hy).2⟩
    · have hTs : T ≤ 1 + s := (not_lt.mp hs).trans (Nat.le_add_left s 1)
      exact ⟨(coordProg_le 0 _).trans hTs, by rw [coordTrunc_of_ge hTs y]⟩
  rw [isProbabilisticZeroChain_iff]
  refine ⟨hq₀.le, hq₁, measurable_uncurry_stochChainGrad T q,
    MeasurableSet.of_discrete.nullMeasurableSet, ?_, ?_⟩
  · calc 1 - q
        = (bernoulliMeasure q).real {false} :=
          (bernoulliMeasure_real_singleton_false hq₀.le hq₁).symm
      _ ≤ (bernoulliMeasure q).real noStepSet :=
          measureReal_mono (Set.singleton_subset_iff.mpr hfalse_no)
  · change bernoulliMeasure q oneStepSetᶜ = 0
    rw [hone_univ, Set.compl_univ, measure_empty]

/-- **Unbiasedness of `stochChainGrad T q`** under `bernoulliMeasure q` (`0 < q ≤ 1`):
`∫ z, stochChainGrad T q y z ∂(bernoulliMeasure q) = gradient (hardChain T) y`. -/
theorem integral_stochChainGrad_eq (T : ℕ) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (y : EuclideanSpace ℝ (Fin T)) :
    ∫ z, stochChainGrad T q y z ∂(bernoulliMeasure q) = gradient (hardChain T) y := by
  rw [integral_bernoulliMeasure hq₀.le hq₁, stochChainGrad_eq, stochChainGrad_eq,
    bernoulliFactor_false, bernoulliFactor_true]
  rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
  have h1 : (1 - q) + q = 1 := sub_add_cancel 1 q
  have h0 : (1 - q) * (-1) + q * (1 / q - 1) = 0 := by
    field_simp [hq₀.ne']
    ring
  rw [h1, h0, one_smul, zero_smul, add_zero]

/-- **Information-hiding properties** of `maskingQ T` and `stochChainGrad T q` (`0 < q ≤ 1`):
uniform bound `‖gradient (maskingQ T) y‖ ≤ 249`, the probability-$q$ zero-chain property under
`bernoulliMeasure q`, and exact unbiasedness for `gradient (hardChain T)`. -/
theorem information_hiding_properties (T : ℕ) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    (∀ y : EuclideanSpace ℝ (Fin T), ‖gradient (maskingQ T) y‖ ≤ 249) ∧
    IsProbabilisticZeroChain q (bernoulliMeasure q) (stochChainGrad T q) ∧
    (∀ y : EuclideanSpace ℝ (Fin T),
      ∫ z, stochChainGrad T q y z ∂(bernoulliMeasure q) = gradient (hardChain T) y) :=
  ⟨norm_gradient_maskingQ_le T,
   isProbabilisticZeroChain_stochChainGrad T hq₀ hq₁,
   integral_stochChainGrad_eq T hq₀ hq₁⟩

/-- At the origin `0`, the masked gradient `stochChainGrad T q 0 false` vanishes identically for
every dimension `T : ℕ` and parameter `q : ℝ`. -/
theorem stochChainGrad_zero_false (T : ℕ) (q : ℝ) :
    stochChainGrad T q 0 false = 0 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · ext i
    exact Fin.elim0 i
  · have hsupp := (stochChainGrad_false_supp_and_trunc hT q (y := 0)
      (fun _ _ ↦ by simp)).1
    ext i
    rw [PiLp.zero_apply]
    by_contra hne
    exact Nat.not_lt_zero i.val (hsupp i (mem_vecSupp_iff.mpr hne))

/-- At the origin `0` (`1 ≤ T`), the revealed gradient `stochChainGrad T q 0 true` evaluates to
`-1 / q` on the initial coordinate `⟨0, hT⟩`. -/
theorem stochChainGrad_zero_true_apply_zero {T : ℕ} (hT : 1 ≤ T) (q : ℝ) :
    stochChainGrad T q 0 true ⟨0, hT⟩ = -(1 / q) := by
  let idx0 : Fin T := ⟨0, hT⟩
  have hhard0 : gradient (hardChain T) 0 idx0 = -1 := by
    rw [gradient_hardChain_apply]
    simp only [idx0, ↓reduceIte, PiLp.zero_apply, neg_zero, deriv_gatePhi, Real.cosh_zero,
      inv_one, one_pow, mul_one]
    rw [deriv_gatePsi_eq_zero_of_le_half (by norm_num)]
    split_ifs <;> ring
  have hmask0 : gradient (maskingQ T) 0 idx0 = -1 := by
    rw [gradient_maskingQ_eq_single]
    have hprog0 : coordProg (1 / 2) (0 : EuclideanSpace ℝ (Fin T)) = 0 :=
      coordProg_zero_vec (by norm_num)
    have hm : coordProg (1 / 2) (0 : EuclideanSpace ℝ (Fin T)) < T := by omega
    simp only [hm, ↓reduceDIte]
    have hidx_eq : (⟨coordProg (1 / 2) (0 : EuclideanSpace ℝ (Fin T)), hm⟩ : Fin T) = idx0 :=
      Fin.ext hprog0
    rw [hidx_eq, maskTheta_eq_one_of_tail (s := 0) (fun _ _ ↦ by simp) (Nat.zero_le _),
      gradient_maskTheta_eq_zero_of_tail (s := 0) (fun _ _ ↦ by simp) (Nat.zero_le _),
      one_smul, smul_zero, add_zero, gradient_hardChainTerm_apply]
    simp [idx0, deriv_gatePhi]
  rw [stochChainGrad_eq, PiLp.add_apply, PiLp.smul_apply, bernoulliFactor_true, hhard0, hmask0,
    smul_eq_mul]
  ring

/-- **Sharpness of the zero-chain probability `q`**: for every `1 ≤ T`, `0 < q ≤ 1`, and `θ < q`,
`stochChainGrad T q` fails `IsProbabilisticZeroChain θ (bernoulliMeasure q) (stochChainGrad T q)`
because `Z = true` reveals the first coordinate at `y = 0` with probability `q`. -/
theorem not_isProbabilisticZeroChain_stochChainGrad_of_lt {T : ℕ} (hT : 1 ≤ T) {q θ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hθ : θ < q) :
    ¬ IsProbabilisticZeroChain θ (bernoulliMeasure q) (stochChainGrad T q) := by
  intro hzc
  have := isProbabilityMeasure_bernoulliMeasure hq₀.le hq₁
  let noStepSet : Set Bool := {z : Bool | ∀ y : EuclideanSpace ℝ (Fin T),
    coordProg 0 (stochChainGrad T q y z) ≤ coordProg (1 / 4) y ∧
      stochChainGrad T q y z = stochChainGrad T q (coordTrunc (coordProg (1 / 4) y) y) z}
  have htrue_not : true ∉ noStepSet := fun htrue ↦ by
    have hle := (htrue 0).1
    rw [coordProg_zero_vec (by norm_num)] at hle
    have hgt : (0 : ℝ) < |stochChainGrad T q 0 true ⟨0, hT⟩| := by
      rw [stochChainGrad_zero_true_apply_zero hT q, abs_neg, abs_of_pos (one_div_pos.mpr hq₀)]
      exact one_div_pos.mpr hq₀
    have hpos := lt_coordProg_of_lt_abs (i := ⟨0, hT⟩) hgt
    omega
  have hsub : noStepSet ⊆ {false} := fun z hz ↦ by
    cases z
    · rfl
    · exact absurd hz htrue_not
  have hmeas_le : (bernoulliMeasure q).real noStepSet ≤ 1 - q :=
    (measureReal_mono hsub).trans_eq (bernoulliMeasure_real_singleton_false hq₀.le hq₁)
  have hge : 1 - θ ≤ (bernoulliMeasure q).real noStepSet :=
    (isProbabilisticZeroChain_iff.mp hzc).2.2.2.2.1
  linarith

end Papers.arxiv_2610_21692
