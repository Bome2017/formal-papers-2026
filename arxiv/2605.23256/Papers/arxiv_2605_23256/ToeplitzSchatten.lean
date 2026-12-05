module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.BerezinSchatten
public import Papers.arxiv_2605_23256.ToeplitzBoundedCompact

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten
import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge

/-!
# Schatten-Class Function-Symbol Toeplitz Operators on $\mathcal{PH}_\alpha^2(\mathbb{C}^n)$

Formalization of Proposition `prop:toeplitz-function-operator-shatten-class` (Subsection 3.3,
`L550–566`) of `Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`):

1. **Pointwise Fock & operator-norm bounds**: `opNorm_toeplitzMeasureOp_symbolMeasure_le` with
   the uniform constant `toeplitzLpOpNormConst α p n`, and `L^p(dA)` symbol helpers.
2. **Compact-support Schatten power bound**: `schattenQuasiGauge_rpow_toeplitzSymbol_compact_le`,
   using singular-value decomposition, weighted Jensen inequality, and Bessel's inequality on the
   reproducing kernel `pluriharmonicKernel`.
3. **Sharp general nonnegative-symbol Schatten bound and $L^p$ theorem (`L550–566`)**:
   - `schattenQuasiGauge_rpow_toeplitzSymbol_le` and `tsum_singularValue_rpow_toeplitzSymbol_le`:
     for `1 ≤ p` and `0 ≤ ψ ∈ L^p(ℂⁿ, dA)`,
     `∑' m, a_m(T_ψ)^p ≤ 2 * ((α * π)^n)^(p - 1) * ∫ ψ^p dA` (with the paper's missing
     `(α * π)^(n * (p - 1))` factor restored; proved via lower semicontinuity of
     `schattenQuasiGauge`).
   - `memSchatten_toeplitzSymbol_of_nonneg`, `memSchatten_toeplitzFunctionOp`, and
     `mem_schatten_toeplitzFunctionOp`: for every `p ≥ 1` and `φ ∈ L^p(ℂⁿ, dA)`,
     `toeplitzFunctionOp α n hp φ hφ` belongs to the Schatten class `S_p`.

(The $M \oplus N$ block decomposition, Schatten necessity, radial sufficiency,
`SchattenToeplitzConjecture`, Section 3.3 errata disproof, and domain witnesses are formalized
in `ToeplitzBlockDecomp.lean`, `ToeplitzSchattenRadial.lean`, and
`ToeplitzSchattenConjecture.lean`.)

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate InnerProduct

namespace Papers.arxiv_2605_23256

/-! ### 1. Pointwise Fock Bound and $L^p$ Schatten Membership (`L550–566`) -/

section FunctionSchatten

private lemma norm_mul_weight_le_of_pluriharmonicFock {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (f : PluriharmonicFock α n) (w : EuclideanSpace ℂ (Fin n)) :
    ‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α)) ≤
      2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) * ‖f‖ := by
  have hαpos : 0 < α := hα.out
  have hpe : ∀ g : HolomorphicFock α n,
      ‖g w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α)) ≤
        pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) * ‖g‖ := fun g ↦ by
    have heLp : (eLpNorm (g : EuclideanSpace ℂ (Fin n) → ℂ) (ENNReal.ofReal 2)
        (gaussianMeasure α 2 n)).toReal = ‖g‖ := by
      rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num,
        eLpNorm_congr_ae g.coeFn_ae_eq.symm, ← Lp.norm_def, g.norm_toLp]
    have hpe := pointEval_entire_global_le two_pos hαpos w g.differentiable
      (by simpa using g.memLp)
    rwa [heLp] at hpe
  have htri : ‖f w‖ ≤ ‖holoPart f w‖ + ‖antiHoloPart f w‖ := by
    rw [eq_holoPart_add_conj_antiHoloPart f w]
    exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])
  have hCnn : 0 ≤ pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (pointEvalEntireGlobalConst_pos n two_pos hαpos).le _
  calc ‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))
      ≤ (‖holoPart f w‖ + ‖antiHoloPart f w‖) * Real.exp (-‖w‖ ^ 2 / (2 * α)) :=
        mul_le_mul_of_nonneg_right htri (Real.exp_nonneg _)
    _ = ‖holoPart f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α)) +
          ‖antiHoloPart f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α)) := add_mul _ _ _
    _ ≤ pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) * ‖holoPart f‖ +
          pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) * ‖antiHoloPart f‖ :=
        add_le_add (hpe (holoPart f)) (hpe (antiHoloPart f))
    _ ≤ pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) * ‖f‖ +
          pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) * ‖f‖ := by
        gcongr
        · exact norm_holoPart_le f
        · exact norm_antiHoloPart_le f
    _ = 2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) * ‖f‖ := by ring

private lemma norm_sq_mul_exp_le_of_pluriharmonicFock {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    {f : PluriharmonicFock α n} (hf1 : ‖f‖ ≤ 1) (w : EuclideanSpace ℂ (Fin n)) :
    ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ≤
      (2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ)) ^ 2 := by
  have hαpos : 0 < α := hα.out
  have hCnn : 0 ≤ 2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg (pointEvalEntireGlobalConst_pos n two_pos hαpos).le _)
  have hfw : ‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α)) ≤
      2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) :=
    (norm_mul_weight_le_of_pluriharmonicFock f w).trans (mul_le_of_le_one_right hCnn hf1)
  have hs : (‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) ^ 2 ≤
      (2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ)) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_of_nonneg hCnn]; exact hfw)
  calc ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)
      = (‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    _ ≤ (2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ)) ^ 2 := hs

private lemma memLp_one_of_memLp_hasCompactSupport {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    {ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hψ : MemLp ψ (ENNReal.ofReal p) volume)
    (hsupp : HasCompactSupport ψ) :
    MemLp ψ (ENNReal.ofReal 1) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow : Integrable (fun z ↦ ‖ψ z‖ ^ p) volume := by
    have h := hψ.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hK : Integrable ((tsupport ψ).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const hsupp.measure_lt_top.ne).integrable_indicator hsupp.isClosed.measurableSet
  rw [ENNReal.ofReal_one]
  refine memLp_one_iff_integrable.mpr ((hK.add hpow).mono' hψ.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_))
  dsimp only [Pi.add_apply]
  by_cases hz : z ∈ tsupport ψ
  · rw [Set.indicator_of_mem hz]
    rcases le_or_gt ‖ψ z‖ 1 with h1 | h1
    · linarith [Real.rpow_nonneg (norm_nonneg (ψ z)) p]
    · calc ‖ψ z‖ = ‖ψ z‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖ψ z‖ ^ p := Real.rpow_le_rpow_of_exponent_le h1.le hp
        _ ≤ 1 + ‖ψ z‖ ^ p := le_add_of_nonneg_left zero_le_one
  · have hψ0 : ψ z = 0 := by_contra fun hne ↦ hz (subset_tsupport ψ hne)
    rw [Set.indicator_of_notMem hz, zero_add, hψ0, norm_zero, Real.zero_rpow hp0.ne']

/-- Pullback of `symbolMeasure ψ` integrability and Bochner integration to Lebesgue `volume`. -/
theorem integral_symbolMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} {n : ℕ} {ψ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hψ : MemLp ψ (ENNReal.ofReal p) volume) (hψ_nn : ∀ w, 0 ≤ ψ w)
    {H : EuclideanSpace ℂ (Fin n) → E} (hH : Integrable H (symbolMeasure ψ)) :
    Integrable (fun w ↦ ψ w • H w) volume ∧ ∫ w, H w ∂symbolMeasure ψ = ∫ w, ψ w • H w := by
  let ψ₀ : EuclideanSpace ℂ (Fin n) → ℝ := hψ.aestronglyMeasurable.mk ψ
  have hψ₀_meas : Measurable ψ₀ := hψ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hψ_ae : ψ =ᵐ[volume] ψ₀ := hψ.aestronglyMeasurable.ae_eq_mk
  rw [show symbolMeasure ψ = volume.withDensity fun w ↦ ENNReal.ofReal (ψ₀ w) from
    withDensity_congr_ae (hψ_ae.mono fun w hw ↦ by simp [hw])] at hH ⊢
  have hint_smul : Integrable (fun w ↦ (ENNReal.ofReal (ψ₀ w)).toReal • H w) volume :=
    (integrable_withDensity_iff_integrable_smul' hψ₀_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hH
  have heq_smul : (fun w ↦ (ENNReal.ofReal (ψ₀ w)).toReal • H w) =ᵐ[volume]
      fun w ↦ ψ w • H w := by
    filter_upwards [hψ_ae] with w hw
    rw [← hw, ENNReal.toReal_ofReal (hψ_nn w)]
  refine ⟨hint_smul.congr heq_smul, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hψ₀_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae heq_smul

private lemma integrable_norm_sq_exp_of_isCarleson {α : ℝ} {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ)
    (f : PluriharmonicFock α n) :
    Integrable (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) μ :=
  (integrable_weighted_rpow_of_isCarlesonMeasure two_pos hμ f.isPluriharmonic
    (by simpa using f.memLp)).congr (ae_of_all _ fun w ↦ by
      dsimp only
      rw [Real.rpow_two, mul_pow, ← Real.exp_nat_mul]; congr 2; ring)

/-- `μ`-integrability of `conj (g w) * f w * exp (-‖w‖^2 / α)` for `2`-Carleson `μ`. -/
theorem integrable_conj_mul_exp_of_isCarleson {α : ℝ} {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ)
    (g f : PluriharmonicFock α n) :
    Integrable (fun w ↦ conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ)) μ := by
  have hg_car := integrable_norm_sq_exp_of_isCarleson hμ g
  have hf_car := integrable_norm_sq_exp_of_isCarleson hμ f
  refine ((hg_car.add hf_car).div_const 2).mono'
    ((((Complex.continuous_conj.comp g.continuous).mul f.continuous).mul
      (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  nlinarith [sq_nonneg (‖g w‖ - ‖f w‖), Real.exp_nonneg (-‖w‖ ^ 2 / α)]

private lemma integrable_norm_sq_gaussianMeasure_volume {α : ℝ} (hα : 0 < α) {n : ℕ}
    (f : PluriharmonicFock α n) :
    Integrable (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) volume ∧
      ∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) = (α * Real.pi) ^ n * ‖f‖ ^ 2 := by
  have hmem : MemLp (f : EuclideanSpace ℂ (Fin n) → ℂ) 2 (gaussianMeasure α 2 n) := f.memLp
  have hint_g : Integrable (fun w ↦ ‖f w‖ ^ 2) (gaussianMeasure α 2 n) := by
    simpa [Real.rpow_two] using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hint_v : Integrable (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) volume := by
    refine ((integrable_gaussianMeasure_iff hα two_pos n).mp hint_g).congr (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 2; field_simp [hα.ne']
  have heq : ∫ w, ‖f w‖ ^ 2 ∂gaussianMeasure α 2 n =
      (1 / (Real.pi * α)) ^ n * ∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) := by
    rw [integral_gaussianMeasure hα two_pos n]
    simp only [smul_eq_mul]
    have hcoeff : (2 / (2 * Real.pi * α)) ^ n = (1 / (Real.pi * α)) ^ n := by
      congr 1; field_simp [Real.pi_pos.ne', hα.ne']
    rw [hcoeff]; congr 1
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only; rw [mul_comm]; congr 2; field_simp [hα.ne'])
  rw [← f.norm_sq_eq_integral] at heq
  refine ⟨hint_v, ?_⟩
  have hne : (1 / (Real.pi * α)) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  have hmul := congrArg (fun t ↦ (α * Real.pi) ^ n * t) heq
  calc ∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)
      = (α * Real.pi) ^ n * ((1 / (Real.pi * α)) ^ n *
          ∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) := by
          rw [← mul_assoc, ← mul_pow]; field_simp [Real.pi_pos.ne', hα.ne']; simp
    _ = (α * Real.pi) ^ n * ‖f‖ ^ 2 := hmul.symm

/-- Explicit uniform constant in the `L^p(dA)` operator-norm bound for
`toeplitzMeasureOp α n (symbolMeasure r)`. -/
def toeplitzLpOpNormConst (α p : ℝ) (n : ℕ) : ℝ :=
  let M₀ : ℝ := (2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ)) ^ 2
  if p = 1 then M₀
  else (M₀ ^ (p / (p - 1) - 1) * (α * Real.pi) ^ n) ^ (1 / (p / (p - 1)))

theorem toeplitzLpOpNormConst_nonneg (α p : ℝ) [hα : Fact (0 < α)] (n : ℕ) (_hp : 1 ≤ p) :
    0 ≤ toeplitzLpOpNormConst α p n := by
  have hαpos : 0 < α := hα.out
  dsimp [toeplitzLpOpNormConst]
  split_ifs <;> positivity

/-- Operator-norm bound `‖T_r‖ ≤ toeplitzLpOpNormConst α p n * ‖r‖_{L^p}` for nonnegative
`r ∈ L^p(ℂⁿ, dA)` (`1 ≤ p`). -/
theorem opNorm_toeplitzMeasureOp_symbolMeasure_le {α p : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (hp : 1 ≤ p) {r : EuclideanSpace ℂ (Fin n) → ℝ} (hr_nn : ∀ w, 0 ≤ r w)
    (hr : MemLp r (ENNReal.ofReal p) volume) :
    ‖toeplitzMeasureOp α n (symbolMeasure r)
        (isCarlesonMeasure_symbolMeasure_of_memLp hα.out (by norm_num) hp hr)‖ ≤
      toeplitzLpOpNormConst α p n * (eLpNorm r (ENNReal.ofReal p) volume).toReal := by
  have hαpos : 0 < α := hα.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc := isCarlesonMeasure_symbolMeasure_of_memLp (α := α) (q := 2) hαpos (by norm_num) hp hr
  set T := toeplitzMeasureOp α n (symbolMeasure r) hc
  have hpe_nn : 0 ≤ pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (pointEvalEntireGlobalConst_pos n two_pos hαpos).le _
  let M₀ : ℝ := (2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ)) ^ 2
  have hM₀_nn : 0 ≤ M₀ := sq_nonneg _
  have hK_nn : 0 ≤ toeplitzLpOpNormConst α p n := toeplitzLpOpNormConst_nonneg α p n hp
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hK_nn ENNReal.toReal_nonneg)
    fun f hf1 ↦ ?_
  by_cases hTf0 : T f = 0
  · rw [hTf0, norm_zero]; exact mul_nonneg hK_nn ENNReal.toReal_nonneg
  · let g : PluriharmonicFock α n := ‖T f‖⁻¹ • T f
    have hg1 : ‖g‖ = 1 := by
      dsimp [g]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTf0)]
    have hnorm_inner : ‖T f‖ = ‖⟪g, T f⟫_ℂ‖ := by
      dsimp [g]
      rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
        norm_mul, norm_pow, Complex.norm_real, RCLike.norm_ofReal,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        abs_of_nonneg (norm_nonneg _), sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTf0), one_mul]
    rw [hnorm_inner]
    have hint_sym := integrable_conj_mul_exp_of_isCarleson hc g f
    obtain ⟨hint_vol, hint_eq⟩ := integral_symbolMeasure_eq hr hr_nn hint_sym
    rw [inner_toeplitzMeasureOp, hint_eq]
    let u : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦
      (‖g w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) * (‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α)))
    have hu_cont : Continuous u :=
      (g.continuous.norm.mul (by fun_prop)).mul (f.continuous.norm.mul (by fun_prop))
    have hu_nn : ∀ w, 0 ≤ u w := fun w ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    have hu_le_M : ∀ w, u w ≤ M₀ := fun w ↦ by
      have hg_w := (norm_mul_weight_le_of_pluriharmonicFock g w).trans_eq (by rw [hg1, mul_one])
      have hf_w := (norm_mul_weight_le_of_pluriharmonicFock f w).trans_eq (by rw [hf1, mul_one])
      calc u w ≤ (2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ)) *
            (2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ)) :=
          mul_le_mul hg_w hf_w (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
            (mul_nonneg zero_le_two hpe_nn)
        _ = M₀ := by dsimp [M₀]; ring
    have heq_norm : ∀ w, ‖r w • (conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ))‖ =
        u w * r w := fun w ↦ by
      rw [Complex.real_smul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hr_nn w), Complex.norm_conj,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hexp : Real.exp (-‖w‖ ^ 2 / (2 * α)) * Real.exp (-‖w‖ ^ 2 / (2 * α)) =
          Real.exp (-‖w‖ ^ 2 / α) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp [u]
      calc r w * (‖g w‖ * ‖f w‖ * Real.exp (-‖w‖ ^ 2 / α))
          = (‖g w‖ * (Real.exp (-‖w‖ ^ 2 / (2 * α)) * Real.exp (-‖w‖ ^ 2 / (2 * α))) *
              ‖f w‖) * r w := by rw [hexp]; ring
        _ = (‖g w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) *
              (‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) * r w := by ring
    have hnorm_le_int : ‖∫ w, r w • (conj (g w) * f w *
        ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ))‖ ≤ ∫ w, u w * r w :=
      (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ heq_norm))
    have hur_int : Integrable (fun w ↦ u w * r w) volume :=
      hint_vol.norm.congr (ae_of_all _ heq_norm)
    have hur_enn : ENNReal.ofReal (∫ w, u w * r w) =
        ∫⁻ w, ENNReal.ofReal (u w) * ENNReal.ofReal (r w) := by
      rw [ofReal_integral_eq_lintegral_ofReal hur_int
        (ae_of_all _ fun w ↦ mul_nonneg (hu_nn w) (hr_nn w))]
      exact lintegral_congr fun w ↦ ENNReal.ofReal_mul (hu_nn w)
    rcases eq_or_lt_of_le hp with rfl | hp1
    · have hK_eq : toeplitzLpOpNormConst α 1 n = M₀ := by simp [toeplitzLpOpNormConst, M₀]
      rw [hK_eq]
      have hint_r : Integrable r volume :=
        memLp_one_iff_integrable.mp (by simpa [ENNReal.ofReal_one] using hr)
      calc ‖∫ w, r w • (conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ))‖
          ≤ ∫ w, u w * r w := hnorm_le_int
        _ ≤ ∫ w, M₀ * r w := integral_mono hur_int (hint_r.const_mul M₀) fun w ↦
            mul_le_mul_of_nonneg_right (hu_le_M w) (hr_nn w)
        _ = M₀ * ∫ w, r w := integral_const_mul M₀ r
        _ = M₀ * (eLpNorm r (ENNReal.ofReal 1) volume).toReal := by
            congr 1
            rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm,
              show (∫⁻ x, ‖r x‖ₑ) = ∫⁻ x, ENNReal.ofReal (r x) from
                lintegral_congr fun w ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hr_nn w)],
              ← ofReal_integral_eq_lintegral_ofReal hint_r (ae_of_all _ hr_nn),
              ENNReal.toReal_ofReal (integral_nonneg hr_nn)]
            exact hr.aestronglyMeasurable
    · have hK_eq : toeplitzLpOpNormConst α p n =
          (M₀ ^ (p / (p - 1) - 1) * (α * Real.pi) ^ n) ^ (1 / (p / (p - 1))) := by
        simp [toeplitzLpOpNormConst, hp1.ne', M₀]
      rw [hK_eq]
      let q : ℝ := p / (p - 1)
      have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
      have hq1 : 1 < q := hpq.symm.lt
      have hq0 : 0 < q := zero_lt_one.trans hq1
      obtain ⟨hg_int, hg_eq⟩ := integrable_norm_sq_gaussianMeasure_volume hαpos g
      obtain ⟨hf_int, hf_eq⟩ := integrable_norm_sq_gaussianMeasure_volume hαpos f
      have hu_int : Integrable u volume :=
        ((hg_int.add hf_int).div_const 2).mono' hu_cont.aestronglyMeasurable
          (ae_of_all _ fun w ↦ by
            rw [Real.norm_of_nonneg (hu_nn w)]
            dsimp only [Pi.add_apply, u]
            have hexp : Real.exp (-‖w‖ ^ 2 / (2 * α)) * Real.exp (-‖w‖ ^ 2 / (2 * α)) =
                Real.exp (-‖w‖ ^ 2 / α) := by
              rw [← Real.exp_add]; congr 1; ring
            calc ‖g w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α)) *
                  (‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α)))
                = (‖g w‖ * ‖f w‖) * Real.exp (-‖w‖ ^ 2 / α) := by rw [← hexp]; ring
              _ ≤ ((‖g w‖ ^ 2 + ‖f w‖ ^ 2) / 2) * Real.exp (-‖w‖ ^ 2 / α) := by
                  gcongr; nlinarith [sq_nonneg (‖g w‖ - ‖f w‖)]
              _ = (‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) +
                    ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) / 2 := by ring)
      have hu_int_le : ∫ w, u w ≤ (α * Real.pi) ^ n := by
        have hpt_u : ∀ w, u w ≤ (‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) +
            ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) / 2 := fun w ↦ by
          dsimp [u]
          have hexp : Real.exp (-‖w‖ ^ 2 / (2 * α)) * Real.exp (-‖w‖ ^ 2 / (2 * α)) =
              Real.exp (-‖w‖ ^ 2 / α) := by
            rw [← Real.exp_add]; congr 1; ring
          calc ‖g w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α)) *
                (‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α)))
              = (‖g w‖ * ‖f w‖) * Real.exp (-‖w‖ ^ 2 / α) := by rw [← hexp]; ring
            _ ≤ _ := by
                nlinarith [sq_nonneg (‖g w‖ - ‖f w‖), Real.exp_nonneg (-‖w‖ ^ 2 / α)]
        calc ∫ w, u w ≤ ∫ w, (‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) +
              ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) / 2 :=
            integral_mono hu_int ((hg_int.add hf_int).div_const 2) hpt_u
          _ = ((∫ w, ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) +
                (∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α))) / 2 := by
              rw [integral_div, integral_add hg_int hf_int]
          _ = ((α * Real.pi) ^ n * ‖g‖ ^ 2 + (α * Real.pi) ^ n * ‖f‖ ^ 2) / 2 := by
              rw [hg_eq, hf_eq]
          _ = (α * Real.pi) ^ n := by rw [hg1, hf1]; ring
      have hu_enn_q : (∫⁻ w, ENNReal.ofReal (u w) ^ q) ^ (1 / q) ≤
          ENNReal.ofReal ((M₀ ^ (q - 1) * (α * Real.pi) ^ n) ^ (1 / q)) := by
        have hq_pt : ∀ w, ENNReal.ofReal (u w) ^ q ≤
            ENNReal.ofReal (M₀ ^ (q - 1)) * ENNReal.ofReal (u w) := fun w ↦ by
          rw [ENNReal.ofReal_rpow_of_nonneg (hu_nn w) hq0.le, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow_le : u w ^ (q - 1) ≤ M₀ ^ (q - 1) :=
            Real.rpow_le_rpow (hu_nn w) (hu_le_M w) (sub_nonneg.mpr hq1.le)
          calc u w ^ q = u w ^ (q - 1 + 1) := by ring_nf
            _ = u w ^ (q - 1) * u w := by
                rw [Real.rpow_add_one' (hu_nn w) (by linarith : q - 1 + 1 ≠ 0)]
            _ ≤ M₀ ^ (q - 1) * u w := mul_le_mul_of_nonneg_right hpow_le (hu_nn w)
        have h1 : ∫⁻ w, ENNReal.ofReal (u w) ^ q ≤
            ENNReal.ofReal (M₀ ^ (q - 1) * (α * Real.pi) ^ n) := by
          calc ∫⁻ w, ENNReal.ofReal (u w) ^ q
              ≤ ∫⁻ w, ENNReal.ofReal (M₀ ^ (q - 1)) * ENNReal.ofReal (u w) := lintegral_mono hq_pt
            _ = ENNReal.ofReal (M₀ ^ (q - 1)) * ∫⁻ w, ENNReal.ofReal (u w) :=
                lintegral_const_mul _ hu_cont.measurable.ennreal_ofReal
            _ = ENNReal.ofReal (M₀ ^ (q - 1)) * ENNReal.ofReal (∫ w, u w) := by
                rw [ofReal_integral_eq_lintegral_ofReal hu_int (ae_of_all _ hu_nn)]
            _ ≤ ENNReal.ofReal (M₀ ^ (q - 1)) * ENNReal.ofReal ((α * Real.pi) ^ n) := by
                gcongr
            _ = ENNReal.ofReal (M₀ ^ (q - 1) * (α * Real.pi) ^ n) :=
                (ENNReal.ofReal_mul (by positivity)).symm
        calc (∫⁻ w, ENNReal.ofReal (u w) ^ q) ^ (1 / q)
            ≤ ENNReal.ofReal (M₀ ^ (q - 1) * (α * Real.pi) ^ n) ^ (1 / q) :=
              ENNReal.rpow_le_rpow h1 (by positivity)
          _ = ENNReal.ofReal ((M₀ ^ (q - 1) * (α * Real.pi) ^ n) ^ (1 / q)) :=
              ENNReal.ofReal_rpow_of_nonneg
                (mul_nonneg (Real.rpow_nonneg hM₀_nn _) (by positivity)) (by positivity)
      have hr_enn_p : (∫⁻ w, ENNReal.ofReal (r w) ^ p) ^ (1 / p) =
          eLpNorm r (ENNReal.ofReal p) volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
          hr.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
        congr 1; exact lintegral_congr fun w ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (hr_nn w)]
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm
        (f := fun w ↦ ENNReal.ofReal (u w)) (g := fun w ↦ ENNReal.ofReal (r w))
        hu_cont.measurable.ennreal_ofReal.aemeasurable
        hr.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      have hprod_enn : ENNReal.ofReal (∫ w, u w * r w) ≤
          ENNReal.ofReal ((M₀ ^ (q - 1) * (α * Real.pi) ^ n) ^ (1 / q) *
            (eLpNorm r (ENNReal.ofReal p) volume).toReal) := by
        rw [hur_enn]
        refine hholder.trans ?_
        rw [hr_enn_p, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hr.eLpNorm_lt_top.ne]
        gcongr
      have hprod_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hprod_enn
      exact hnorm_le_int.trans hprod_real

private lemma schattenQuasiGauge_rpow_toeplitzSymbol_compact_le {α p : ℝ} [hα : Fact (0 < α)]
    {n : ℕ} (hp : 1 ≤ p) {ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hψ_nn : ∀ w, 0 ≤ ψ w)
    (hψ : MemLp ψ (ENNReal.ofReal p) volume) (hsupp : HasCompactSupport ψ) :
    (toeplitzMeasureOp α n (symbolMeasure ψ)
      (isCarlesonMeasure_symbolMeasure_of_memLp hα.out (by norm_num) hp hψ)).schattenQuasiGauge
        p ^ p ≤
      ENNReal.ofReal (((α * Real.pi) ^ n) ^ (p - 1)) *
        ∫⁻ w, ENNReal.ofReal (ψ w ^ p * (2 - Real.exp (-‖w‖ ^ 2 / α))) := by
  classical
  have hαpos : 0 < α := hα.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc := isCarlesonMeasure_symbolMeasure_of_memLp (α := α) (q := 2) hαpos (by norm_num) hp hψ
  set T := toeplitzMeasureOp α n (symbolMeasure ψ) hc
  have hvan : IsVanishingCarlesonMeasure α 2 n (symbolMeasure ψ) :=
    isVanishingCarlesonMeasure_symbolMeasure_of_memLp_one_compact hαpos (by norm_num)
      (memLp_one_of_memLp_hasCompactSupport hp hψ hsupp) hsupp
  have hTc : IsCompactOperator T := (isCompactOperator_toeplitzMeasureOp_iff hc).mpr hvan
  obtain ⟨ι, e, f, σ, hι, he, hf, hσ_pos, hσ_tend, hsum, hsv⟩ :=
    hTc.exists_orthonormal_hasSum_rankOne
  have : Countable ι := hι
  let cα : ℝ := (α * Real.pi) ^ n
  have hcα_pos : 0 < cα := pow_pos (mul_pos hαpos Real.pi_pos) n
  let M₀ : ℝ := (2 * pointEvalEntireGlobalConst n 2 α ^ (1 / 2 : ℝ)) ^ 2
  have hσ_rpow : ∀ i : ι, σ i ^ p ≤ cα ^ (p - 1) *
      ∫ w, ψ w ^ p * ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α)) := fun i ↦ by
    have hfi_e : ⟪f i, T (e i)⟫_ℂ = (σ i : ℂ) := by
      have hseries : HasSum (fun j : ι ↦ (σ j : ℂ) * ⟪f i, f j⟫_ℂ * ⟪e j, e i⟫_ℂ)
          ⟪f i, T (e i)⟫_ℂ := by
        have h1 := hsum.mapL (ContinuousLinearMap.apply ℂ (PluriharmonicFock α n) (e i))
        have h2 := h1.mapL (innerSL ℂ (f i))
        refine h2.congr_fun fun j ↦ ?_
        simp only [ContinuousLinearMap.apply_apply, innerSL_apply_apply]
        rw [smul_apply, rankOne_apply, inner_smul_right, inner_smul_right]
        ac_rfl
      have hdiag : HasSum (fun j : ι ↦ (σ j : ℂ) * ⟪f i, f j⟫_ℂ * ⟪e j, e i⟫_ℂ) (σ i : ℂ) := by
        have hpt : (fun j : ι ↦ (σ j : ℂ) * ⟪f i, f j⟫_ℂ * ⟪e j, e i⟫_ℂ) =
            fun j ↦ if j = i then (σ i : ℂ) else 0 := funext fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [hf.1 j, he.1 j]
          · simp [hf.2 (Ne.symm hji), he.2 hji, hji]
        rw [hpt]
        exact hasSum_ite_eq i (σ i : ℂ)
      exact hseries.unique hdiag
    have hint_sym := integrable_conj_mul_exp_of_isCarleson hc (f i) (e i)
    obtain ⟨hint_vol, hint_eq⟩ := integral_symbolMeasure_eq hψ hψ_nn hint_sym
    have hσ_le_int : σ i ≤ ∫ w, ψ w *
        ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α)) := by
      have hnorm_σ : σ i = ‖⟪f i, T (e i)⟫_ℂ‖ := by
        rw [hfi_e, Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le]
      rw [hnorm_σ, inner_toeplitzMeasureOp, hint_eq]
      have hint_ub : Integrable (fun w ↦ ψ w *
          ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α))) volume := by
        obtain ⟨h1, _⟩ := integral_symbolMeasure_eq hψ hψ_nn
          (integrable_norm_sq_exp_of_isCarleson hc (f i))
        obtain ⟨h2, _⟩ := integral_symbolMeasure_eq hψ hψ_nn
          (integrable_norm_sq_exp_of_isCarleson hc (e i))
        exact ((h1.add h2).div_const 2).congr (ae_of_all _ fun w ↦ by
          dsimp only [Pi.add_apply, smul_eq_mul]; ring)
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hint_vol.norm hint_ub fun w ↦ ?_)
      rw [Complex.real_smul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hψ_nn w), Complex.norm_conj,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (hψ_nn w)
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (‖f i w‖ - ‖e i w‖)])
        (Real.exp_nonneg _)
    let wi : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦
      cα⁻¹ * ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α))
    let ν : Measure (EuclideanSpace ℂ (Fin n)) := volume.withDensity fun w ↦ ENNReal.ofReal (wi w)
    have hwi_cont : Continuous wi :=
      continuous_const.mul ((((f i).continuous.norm.pow 2).add
        ((e i).continuous.norm.pow 2)).div_const 2 |>.mul (by fun_prop))
    have hwi_nn : ∀ w, 0 ≤ wi w := fun w ↦ by dsimp [wi]; positivity
    have hwi_le_M : ∀ w, wi w ≤ cα⁻¹ * M₀ := fun w ↦ by
      have hsq1 := norm_sq_mul_exp_le_of_pluriharmonicFock (hf.1 i).le w
      have hsq2 := norm_sq_mul_exp_le_of_pluriharmonicFock (he.1 i).le w
      dsimp [wi]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcα_pos.le)
      linarith
    obtain ⟨hf_gint, hf_geq⟩ := integrable_norm_sq_gaussianMeasure_volume hαpos (f i)
    obtain ⟨he_gint, he_geq⟩ := integrable_norm_sq_gaussianMeasure_volume hαpos (e i)
    have hwi_int : Integrable wi volume :=
      (((hf_gint.add he_gint).div_const 2).const_mul cα⁻¹).congr (ae_of_all _ fun w ↦ by
        dsimp only [Pi.add_apply, wi]; ring)
    have hwi_total : ∫ w, wi w = 1 := by
      have heq_f : wi = fun w ↦ cα⁻¹ * ((‖f i w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) +
          ‖e i w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) / 2) := funext fun w ↦ by
        dsimp [wi]; ring
      rw [heq_f, integral_const_mul, integral_div, integral_add hf_gint he_gint, hf_geq, he_geq,
        hf.1 i, he.1 i, one_pow, mul_one]
      dsimp only [cα]
      field_simp [hcα_pos.ne']
      ring
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hwi_int (ae_of_all _ hwi_nn), hwi_total,
        ENNReal.ofReal_one]⟩
    have hψ_int_ν : Integrable ψ ν := by
      rw [integrable_withDensity_iff_integrable_smul' hwi_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have h1 : Integrable (fun w ↦ ψ w * wi w) volume := by
        obtain ⟨h1, _⟩ := integral_symbolMeasure_eq hψ hψ_nn
          (integrable_norm_sq_exp_of_isCarleson hc (f i))
        obtain ⟨h2, _⟩ := integral_symbolMeasure_eq hψ hψ_nn
          (integrable_norm_sq_exp_of_isCarleson hc (e i))
        exact (((h1.add h2).div_const 2).const_mul cα⁻¹).congr (ae_of_all _ fun w ↦ by
          dsimp only [Pi.add_apply, smul_eq_mul, wi]; ring)
      exact h1.congr (ae_of_all _ fun w ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hwi_nn w), smul_eq_mul, mul_comm])
    have hψp_vol : Integrable (fun w ↦ ψ w ^ p) volume := by
      have h := hψ.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h
      exact h.congr (ae_of_all _ fun w ↦ by dsimp only; rw [Real.norm_of_nonneg (hψ_nn w)])
    have hψp_int_ν : Integrable (fun w ↦ ψ w ^ p) ν := by
      rw [integrable_withDensity_iff_integrable_smul' hwi_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hψp_vol.const_mul (cα⁻¹ * M₀)).mono'
        (hwi_cont.measurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.mul
          hψp_vol.aestronglyMeasurable)
        (ae_of_all _ fun w ↦ ?_)
      rw [ENNReal.toReal_ofReal (hwi_nn w), smul_eq_mul, Real.norm_of_nonneg
        (mul_nonneg (hwi_nn w) (Real.rpow_nonneg (hψ_nn w) p)), mul_comm]
      exact (mul_le_mul_of_nonneg_left (hwi_le_M w) (Real.rpow_nonneg (hψ_nn w) p)).trans_eq
        (mul_comm _ _)
    have hjensen : (∫ w, ψ w ∂ν) ^ p ≤ ∫ w, ψ w ^ p ∂ν :=
      (convexOn_rpow hp).map_integral_le (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le)
        isClosed_Ici (ae_of_all _ hψ_nn) hψ_int_ν hψp_int_ν
    have hν_eq1 : ∫ w, ψ w ∂ν = cα⁻¹ * ∫ w, ψ w *
        ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α)) := by
      rw [integral_withDensity_eq_integral_toReal_smul hwi_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hwi_nn w), smul_eq_mul]; dsimp [wi]; ring)
    have hν_eqp : ∫ w, ψ w ^ p ∂ν = cα⁻¹ * ∫ w, ψ w ^ p *
        ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α)) := by
      rw [integral_withDensity_eq_integral_toReal_smul hwi_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hwi_nn w), smul_eq_mul]; dsimp [wi]; ring)
    have hσ_mul : σ i ≤ cα * ∫ w, ψ w ∂ν := by
      rw [hν_eq1, ← mul_assoc, mul_inv_cancel₀ hcα_pos.ne', one_mul]; exact hσ_le_int
    calc σ i ^ p ≤ (cα * ∫ w, ψ w ∂ν) ^ p :=
          Real.rpow_le_rpow (hσ_pos i).le hσ_mul hp0.le
      _ = cα ^ p * (∫ w, ψ w ∂ν) ^ p :=
          Real.mul_rpow hcα_pos.le (integral_nonneg fun _ ↦ hψ_nn _)
      _ ≤ cα ^ p * ∫ w, ψ w ^ p ∂ν := mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ = (cα ^ p * cα⁻¹) * ∫ w, ψ w ^ p *
            ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α)) := by
          rw [hν_eqp, mul_assoc]
      _ = cα ^ (p - 1) * ∫ w, ψ w ^ p *
            ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α)) := by
          congr 1; rw [Real.rpow_sub hcα_pos, Real.rpow_one, div_eq_mul_inv]
  have htsum_bessel : ∀ w : EuclideanSpace ℂ (Fin n),
      (∑' i : ι, ENNReal.ofReal ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2)) ≤
        ENNReal.ofReal (2 * Real.exp (‖w‖ ^ 2 / α) - 1) := fun w ↦ by
    have hf_s : Summable fun i ↦ ‖⟪f i, pluriharmonicKernel α n w⟫_ℂ‖ ^ 2 :=
      hf.inner_products_summable (x := pluriharmonicKernel α n w)
    have he_s : Summable fun i ↦ ‖⟪e i, pluriharmonicKernel α n w⟫_ℂ‖ ^ 2 :=
      he.inner_products_summable (x := pluriharmonicKernel α n w)
    have hsum_f : Summable fun i ↦ ‖f i w‖ ^ 2 := hf_s.congr fun i ↦ by
      rw [← inner_pluriharmonicKernel_left w (f i), norm_inner_symm]
    have hsum_e : Summable fun i ↦ ‖e i w‖ ^ 2 := he_s.congr fun i ↦ by
      rw [← inner_pluriharmonicKernel_left w (e i), norm_inner_symm]
    have htsum_f : (∑' i, ‖f i w‖ ^ 2) ≤ 2 * Real.exp (‖w‖ ^ 2 / α) - 1 := by
      have h1 := hf.tsum_inner_products_le (x := pluriharmonicKernel α n w)
      rw [norm_pluriharmonicKernel_sq] at h1
      refine (tsum_congr fun i ↦ ?_).le.trans h1
      rw [← inner_pluriharmonicKernel_left w (f i), norm_inner_symm]
    have htsum_e : (∑' i, ‖e i w‖ ^ 2) ≤ 2 * Real.exp (‖w‖ ^ 2 / α) - 1 := by
      have h1 := he.tsum_inner_products_le (x := pluriharmonicKernel α n w)
      rw [norm_pluriharmonicKernel_sq] at h1
      refine (tsum_congr fun i ↦ ?_).le.trans h1
      rw [← inner_pluriharmonicKernel_left w (e i), norm_inner_symm]
    have hsum_avg : Summable fun i ↦ (‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 :=
      (hsum_f.add hsum_e).div_const 2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hsum_avg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tsum_div_const, hsum_f.tsum_add hsum_e]
    linarith
  have hterm_enn : ∀ i : ι, ENNReal.ofReal (σ i) ^ p ≤
      ENNReal.ofReal (cα ^ (p - 1)) * ∫⁻ w, ENNReal.ofReal (ψ w ^ p *
        ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α))) := fun i ↦ by
    have hint_i : Integrable (fun w ↦ ψ w ^ p *
        ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α))) volume := by
      have hψp_vol : Integrable (fun w ↦ ψ w ^ p) volume := by
        have h := hψ.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hp0.le] at h
        exact h.congr (ae_of_all _ fun w ↦ by dsimp only; rw [Real.norm_of_nonneg (hψ_nn w)])
      refine (hψp_vol.const_mul M₀).mono' (hψp_vol.aestronglyMeasurable.mul
        (((((f i).continuous.norm.pow 2).add ((e i).continuous.norm.pow 2)).div_const 2).mul
          (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
      have hsq1 := norm_sq_mul_exp_le_of_pluriharmonicFock (hf.1 i).le w
      have hsq2 := norm_sq_mul_exp_le_of_pluriharmonicFock (he.1 i).le w
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hψ_nn w) p) (by positivity)),
        mul_comm M₀]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hψ_nn w) p)
      linarith
    rw [ENNReal.ofReal_rpow_of_nonneg (hσ_pos i).le hp0.le]
    refine (ENNReal.ofReal_le_ofReal (hσ_rpow i)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_i (ae_of_all _ fun w ↦ by
        exact mul_nonneg (Real.rpow_nonneg (hψ_nn w) p) (by positivity))]
  have hrearr : ∑' m : ℕ, (T.singularValue m : ℝ≥0∞) ^ p =
      ∑' i : ι, ENNReal.ofReal (σ i) ^ p := by
    rw [← TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun i ↦ (hσ_pos i).le) hσ_tend hp0]
    exact tsum_congr fun m ↦ by rw [← hsv m, ENNReal.ofReal_coe_nnreal]
  rw [T.schattenQuasiGauge_of_pos hp0, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, hrearr]
  calc ∑' i : ι, ENNReal.ofReal (σ i) ^ p
      ≤ ∑' i : ι, ENNReal.ofReal (cα ^ (p - 1)) * ∫⁻ w, ENNReal.ofReal (ψ w ^ p *
          ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α))) :=
        tsum_le_tsum hterm_enn
    _ = ENNReal.ofReal (cα ^ (p - 1)) * ∑' i : ι, ∫⁻ w, ENNReal.ofReal (ψ w ^ p *
          ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α))) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (cα ^ (p - 1)) * ∫⁻ w, ∑' i : ι, ENNReal.ofReal (ψ w ^ p *
          ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α))) := by
        congr 1
        refine (lintegral_tsum (fun i ↦ ?_)).symm
        have hcont_wi : Continuous fun w : EuclideanSpace ℂ (Fin n) ↦
            ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α)) := by fun_prop
        exact ((hψ.aestronglyMeasurable.aemeasurable.pow_const p).mul
          hcont_wi.measurable.aemeasurable).ennreal_ofReal
    _ ≤ ENNReal.ofReal (cα ^ (p - 1)) *
          ∫⁻ w, ENNReal.ofReal (ψ w ^ p * (2 - Real.exp (-‖w‖ ^ 2 / α))) := by
        gcongr with w
        have hfac : (fun i : ι ↦ ENNReal.ofReal (ψ w ^ p *
            ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2 * Real.exp (-‖w‖ ^ 2 / α)))) =
            fun i ↦ ENNReal.ofReal (ψ w ^ p * Real.exp (-‖w‖ ^ 2 / α)) *
              ENNReal.ofReal ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2) := funext fun i ↦ by
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hψ_nn w) p)
            (Real.exp_nonneg _))]
          congr 1; ring
        rw [hfac, ENNReal.tsum_mul_left]
        refine (show ENNReal.ofReal (ψ w ^ p * Real.exp (-‖w‖ ^ 2 / α)) *
            (∑' i : ι, ENNReal.ofReal ((‖f i w‖ ^ 2 + ‖e i w‖ ^ 2) / 2)) ≤
            ENNReal.ofReal (ψ w ^ p * Real.exp (-‖w‖ ^ 2 / α)) *
              ENNReal.ofReal (2 * Real.exp (‖w‖ ^ 2 / α) - 1) from by
            gcongr; exact htsum_bessel w).trans_eq ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hψ_nn w) p) (Real.exp_nonneg _))]
        congr 1
        calc ψ w ^ p * Real.exp (-‖w‖ ^ 2 / α) * (2 * Real.exp (‖w‖ ^ 2 / α) - 1)
            = ψ w ^ p * ((2 * Real.exp (‖w‖ ^ 2 / α) - 1) * Real.exp (-‖w‖ ^ 2 / α)) := by ring
          _ = ψ w ^ p * (2 - Real.exp (-‖w‖ ^ 2 / α)) := by rw [berezinWeight_eq]

/-- **Sharp Schatten `p`-gauge bound for nonnegative symbols `ψ ∈ L^p(ℂⁿ, dA)` (`1 ≤ p`)**
(`L561–565`, correcting the missing `(α * π)^(n * (p - 1))` factor from `L561`):
`‖T_ψ‖_{S_p}^p ≤ 2 * (α * π)^(n * (p - 1)) * ∫ (ψ w)^p dA(w)`. -/
theorem schattenQuasiGauge_rpow_toeplitzSymbol_le {α p : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (hp : 1 ≤ p) {ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hψ_nn : ∀ w, 0 ≤ ψ w)
    (hψ : MemLp ψ (ENNReal.ofReal p) volume) :
    (toeplitzMeasureOp α n (symbolMeasure ψ)
      (isCarlesonMeasure_symbolMeasure_of_memLp hα.out (by norm_num) hp hψ)).schattenQuasiGauge
        p ^ p ≤
      ENNReal.ofReal (2 * ((α * Real.pi) ^ n) ^ (p - 1)) *
        ∫⁻ w, ENNReal.ofReal (ψ w ^ p) := by
  have hαpos : 0 < α := hα.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc := isCarlesonMeasure_symbolMeasure_of_memLp (α := α) (q := 2) hαpos (by norm_num) hp hψ
  set T := toeplitzMeasureOp α n (symbolMeasure ψ) hc
  let B : ℝ≥0∞ := (ENNReal.ofReal (2 * ((α * Real.pi) ^ n) ^ (p - 1)) *
    ∫⁻ w, ENNReal.ofReal (ψ w ^ p)) ^ (1 / p)
  suffices hgauge : T.schattenQuasiGauge p ≤ B by
    have hr := ENNReal.rpow_le_rpow hgauge hp0.le
    dsimp [B] at hr
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hr
  let ψm : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun m ↦ (closedBall 0 (m : ℝ)).indicator ψ
  let rm : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun m ↦ (closedBall 0 (m : ℝ))ᶜ.indicator ψ
  have hψm_nn : ∀ m w, 0 ≤ ψm m w := fun m w ↦ Set.indicator_nonneg (fun _ _ ↦ hψ_nn _) _
  have hrm_nn : ∀ m w, 0 ≤ rm m w := fun m w ↦ Set.indicator_nonneg (fun _ _ ↦ hψ_nn _) _
  have hψm_lp : ∀ m, MemLp (ψm m) (ENNReal.ofReal p) volume := fun m ↦
    hψ.of_le (hψ.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (hψm_nn m w), Real.norm_of_nonneg (hψ_nn w)]
        exact Set.indicator_le_self' (fun _ _ ↦ hψ_nn _) w)
  have hrm_lp : ∀ m, MemLp (rm m) (ENNReal.ofReal p) volume := fun m ↦
    hψ.of_le (hψ.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet.compl)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (hrm_nn m w), Real.norm_of_nonneg (hψ_nn w)]
        exact Set.indicator_le_self' (fun _ _ ↦ hψ_nn _) w)
  have hψm_supp : ∀ m, HasCompactSupport (ψm m) := fun m ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (m : ℝ))
      fun w hw ↦ by
        by_contra hnot
        exact hw (Set.indicator_of_notMem hnot ψ)
  let Tm : ℕ → PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n := fun m ↦
    toeplitzMeasureOp α n (symbolMeasure (ψm m))
      (isCarlesonMeasure_symbolMeasure_of_memLp hαpos (by norm_num) hp (hψm_lp m))
  have hTm_bound : ∀ m, (Tm m).schattenQuasiGauge p ≤ B := fun m ↦ by
    have hcomp := schattenQuasiGauge_rpow_toeplitzSymbol_compact_le (α := α) hp (hψm_nn m)
      (hψm_lp m) (hψm_supp m)
    have hpt_le : ∫⁻ w, ENNReal.ofReal (ψm m w ^ p * (2 - Real.exp (-‖w‖ ^ 2 / α))) ≤
        ENNReal.ofReal 2 * ∫⁻ w, ENNReal.ofReal (ψ w ^ p) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun w ↦ ?_
      rw [← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw1 : ψm m w ^ p ≤ ψ w ^ p :=
        Real.rpow_le_rpow (hψm_nn m w) (Set.indicator_le_self' (fun _ _ ↦ hψ_nn _) w) hp0.le
      have hw2 : 2 - Real.exp (-‖w‖ ^ 2 / α) ≤ 2 := by linarith [Real.exp_pos (-‖w‖ ^ 2 / α)]
      calc ψm m w ^ p * (2 - Real.exp (-‖w‖ ^ 2 / α))
          ≤ ψ w ^ p * 2 := mul_le_mul hw1 hw2
            (by linarith [Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg ‖w‖)) hαpos.le)]) (Real.rpow_nonneg (hψ_nn w) p)
        _ = 2 * ψ w ^ p := mul_comm _ _
    have hpow_le : (Tm m).schattenQuasiGauge p ^ p ≤
        ENNReal.ofReal (2 * ((α * Real.pi) ^ n) ^ (p - 1)) * ∫⁻ w, ENNReal.ofReal (ψ w ^ p) := by
      refine hcomp.trans ((mul_le_mul_right hpt_le _).trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        mul_comm (((α * Real.pi) ^ n) ^ (p - 1))]
    have hr := ENNReal.rpow_le_rpow hpow_le (one_div_nonneg.mpr hp0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hr
    exact hr
  have hTm_tend : Tendsto Tm atTop (𝓝 T) := by
    let hcrm : ∀ m, IsCarlesonMeasure α 2 n (symbolMeasure (rm m)) := fun m ↦
      isCarlesonMeasure_symbolMeasure_of_memLp (α := α) (q := 2) hαpos (by norm_num) hp (hrm_lp m)
    have hdiff_eq : ∀ m,
        T - Tm m = toeplitzMeasureOp α n (symbolMeasure (rm m)) (hcrm m) := fun m ↦ by
      refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
      rw [sub_apply, inner_sub_right]
      obtain ⟨hi0, he0⟩ := integral_symbolMeasure_eq hψ hψ_nn
        (integrable_conj_mul_exp_of_isCarleson hc g f)
      obtain ⟨hi1, he1⟩ := integral_symbolMeasure_eq (hψm_lp m) (hψm_nn m)
        (integrable_conj_mul_exp_of_isCarleson
          (isCarlesonMeasure_symbolMeasure_of_memLp hαpos (by norm_num) hp (hψm_lp m)) g f)
      obtain ⟨hi2, he2⟩ := integral_symbolMeasure_eq (hrm_lp m) (hrm_nn m)
        (integrable_conj_mul_exp_of_isCarleson (hcrm m) g f)
      rw [inner_toeplitzMeasureOp, inner_toeplitzMeasureOp, inner_toeplitzMeasureOp,
        he0, he1, he2, ← integral_sub hi0 hi1]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [ψm, rm]
      by_cases hw : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (m : ℝ)
      · simp [hw]
      · simp [hw]
    have hψp_vol : Integrable (fun w ↦ ‖ψ w‖ ^ p) volume := by
      have h := hψ.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp0.le] at h
    have htend_tail : Tendsto (fun m : ℕ ↦
        ∫ w, ((closedBall (0 : EuclideanSpace ℂ (Fin n)) m)ᶜ).indicator
          (fun z ↦ ‖ψ z‖ ^ p) w) atTop (𝓝 0) := by
      refine (tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (fun z ↦ ‖ψ z‖ ^ p)
        (fun m ↦ hψp_vol.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet.compl)
        hψp_vol (fun m ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
          exact Set.indicator_le_self' (fun _ _ ↦ by positivity) z)
        (ae_of_all _ fun z ↦ ?_)).trans_eq (by simp)
      have hev : ∀ᶠ m : ℕ in atTop, z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) m :=
        eventually_atTop.mpr ⟨Nat.ceil ‖z‖, fun m hm ↦ by
          rw [mem_closedBall_zero_iff]; exact (Nat.le_ceil ‖z‖).trans (by exact_mod_cast hm)⟩
      exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦
        (Set.indicator_of_notMem (not_not.mpr hm) _).symm)
    have hrm_pow : ∀ m : ℕ, (eLpNorm (rm m) (ENNReal.ofReal p) volume).toReal ^ p =
        ∫ w, ((closedBall (0 : EuclideanSpace ℂ (Fin n)) m)ᶜ).indicator
          (fun z ↦ ‖ψ z‖ ^ p) w := fun m ↦ by
      have hrm_int : Integrable (fun w ↦ ‖rm m w‖ ^ p) volume := by
        have h := (hrm_lp m).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
        rwa [ENNReal.toReal_ofReal hp0.le] at h
      have h_enn : eLpNorm (rm m) (ENNReal.ofReal p) volume ^ p =
          ENNReal.ofReal (∫ w, ‖rm m w‖ ^ p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
            (hrm_lp m).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
          ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal hrm_int
            (ae_of_all _ fun _ ↦ by positivity)]
        refine lintegral_congr fun w ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      have htr := congrArg ENNReal.toReal h_enn
      rw [← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)] at htr
      rw [htr]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [rm]
      by_cases hw : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (m : ℝ)
      · simp [hw, Real.zero_rpow hp0.ne']
      · simp [hw]
    have hrm_tend : Tendsto (fun m ↦ (eLpNorm (rm m) (ENNReal.ofReal p) volume).toReal)
        atTop (𝓝 0) := by
      have ht := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).tendsto 0).comp
        (htend_tail.congr fun m ↦ (hrm_pow m).symm)
      rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at ht
      refine ht.congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero] using hrm_tend.const_mul (toeplitzLpOpNormConst α p n))
    rw [norm_sub_rev, hdiff_eq m]
    exact opNorm_toeplitzMeasureOp_symbolMeasure_le (α := α) hp (hrm_nn m) (hrm_lp m)
  have hclosed : IsClosed ((ContinuousLinearMap.schattenQuasiGauge p :
      (PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) → ℝ≥0∞) ⁻¹' Iic B) :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp
      (ContinuousLinearMap.lowerSemicontinuous_schattenQuasiGauge hp0)) B
  exact hclosed.mem_of_tendsto hTm_tend (Eventually.of_forall hTm_bound)

/-- Schatten `S_p` membership for `toeplitzMeasureOp` with nonnegative `ψ ∈ L^p(ℂⁿ, dA)`
(`1 ≤ p`). -/
theorem memSchatten_toeplitzSymbol_of_nonneg {α p : ℝ} [hα : Fact (0 < α)] {n : ℕ} (hp : 1 ≤ p)
    {ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hψ_nn : ∀ w, 0 ≤ ψ w)
    (hψ : MemLp ψ (ENNReal.ofReal p) volume) :
    (toeplitzMeasureOp α n (symbolMeasure ψ)
      (isCarlesonMeasure_symbolMeasure_of_memLp hα.out (by norm_num) hp hψ)).MemSchatten p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc := isCarlesonMeasure_symbolMeasure_of_memLp (α := α) (q := 2) hα.out (by norm_num) hp hψ
  set T := toeplitzMeasureOp α n (symbolMeasure ψ) hc
  have hψp_int : Integrable (fun w ↦ ψ w ^ p) volume := by
    have h := hψ.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (ae_of_all _ fun w ↦ by dsimp only; rw [Real.norm_of_nonneg (hψ_nn w)])
  have hfin_int : ∫⁻ w, ENNReal.ofReal (ψ w ^ p) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hψp_int
      (ae_of_all _ fun w ↦ Real.rpow_nonneg (hψ_nn w) p)]
    exact ENNReal.ofReal_lt_top
  have hpow_lt : T.schattenQuasiGauge p ^ p < ⊤ :=
    (schattenQuasiGauge_rpow_toeplitzSymbol_le hp hψ_nn hψ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_int)
  rw [ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top]
  rw [lt_top_iff_ne_top] at hpow_lt ⊢
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hp0] at hpow_lt
  exact hpow_lt rfl

/-- Real-valued singular-value power sum bound for nonnegative `ψ ∈ L^p(ℂⁿ, dA)` (`1 ≤ p`,
`L561–565`, with the missing `(α * π)^(n * (p - 1))` factor restored):
`∑' m, a_m(T_ψ)^p ≤ 2 * (α * π)^(n * (p - 1)) * ∫ ψ^p dA`. -/
theorem tsum_singularValue_rpow_toeplitzSymbol_le {α p : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (hp : 1 ≤ p) {ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hψ_nn : ∀ w, 0 ≤ ψ w)
    (hψ : MemLp ψ (ENNReal.ofReal p) volume) :
    ∑' m : ℕ, ((toeplitzMeasureOp α n (symbolMeasure ψ)
      (isCarlesonMeasure_symbolMeasure_of_memLp hα.out (by norm_num) hp hψ)).singularValue m :
        ℝ) ^ p ≤
      2 * ((α * Real.pi) ^ n) ^ (p - 1) * ∫ w, ψ w ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hαpos : 0 < α := hα.out
  have hS := memSchatten_toeplitzSymbol_of_nonneg (α := α) hp hψ_nn hψ
  have hbound := schattenQuasiGauge_rpow_toeplitzSymbol_le (α := α) hp hψ_nn hψ
  set T := toeplitzMeasureOp α n (symbolMeasure ψ)
    (isCarlesonMeasure_symbolMeasure_of_memLp hαpos (by norm_num) hp hψ)
  have hψp_int : Integrable (fun w ↦ ψ w ^ p) volume := by
    have h := hψ.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (ae_of_all _ fun w ↦ by dsimp only; rw [Real.norm_of_nonneg (hψ_nn w)])
  have hlhs : T.schattenQuasiGauge p ^ p =
      ENNReal.ofReal (∑' m : ℕ, (T.singularValue m : ℝ) ^ p) := by
    rw [T.schattenQuasiGauge_of_pos hp0, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hS.summable]
    exact tsum_congr fun m ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (T.singularValue m).coe_nonneg hp0.le,
        ENNReal.ofReal_coe_nnreal]
  have hrhs : ENNReal.ofReal (2 * ((α * Real.pi) ^ n) ^ (p - 1)) *
      ∫⁻ w, ENNReal.ofReal (ψ w ^ p) =
      ENNReal.ofReal (2 * ((α * Real.pi) ^ n) ^ (p - 1) * ∫ w, ψ w ^ p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hψp_int
        (ae_of_all _ fun w ↦ Real.rpow_nonneg (hψ_nn w) p),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hlhs, hrhs] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun w ↦ Real.rpow_nonneg (hψ_nn w) p))).mp hbound

private lemma memLp_max_zero_part {p : ℝ} {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : MemLp φ (ENNReal.ofReal p) volume) {ψ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hψm : AEStronglyMeasurable ψ volume) (hψle : ∀ z, |ψ z| ≤ ‖φ z‖) :
    MemLp (fun z ↦ max (ψ z) 0) (ENNReal.ofReal p) volume :=
  hφ.of_le (hψm.aemeasurable.sup aemeasurable_const |>.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hψle z)) (norm_nonneg _))

/-- **Proposition `prop:toeplitz-function-operator-shatten-class` (`L550–566`)**:
for every `p ≥ 1` and `φ ∈ L^p(ℂⁿ, dA)`, `toeplitzFunctionOp α n hp φ hφ` lies in the
Schatten class `S_p`. -/
theorem memSchatten_toeplitzFunctionOp (α : ℝ) [hα : Fact (0 < α)] {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (hφ : MemLp φ (ENNReal.ofReal p) volume) :
    (toeplitzFunctionOp α n hp φ hφ).MemSchatten p := by
  have hcre : AEStronglyMeasurable (fun z ↦ (φ z).re) volume :=
    Complex.continuous_re.comp_aestronglyMeasurable hφ.aestronglyMeasurable
  have hcim : AEStronglyMeasurable (fun z ↦ (φ z).im) volume :=
    Complex.continuous_im.comp_aestronglyMeasurable hφ.aestronglyMeasurable
  have hm1 := memLp_max_zero_part hφ hcre fun z ↦ Complex.abs_re_le_norm (φ z)
  have hm2 := memLp_max_zero_part hφ hcre.neg fun z ↦
    (abs_neg _).trans_le (Complex.abs_re_le_norm (φ z))
  have hm3 := memLp_max_zero_part hφ hcim fun z ↦ Complex.abs_im_le_norm (φ z)
  have hm4 := memLp_max_zero_part hφ hcim.neg fun z ↦
    (abs_neg _).trans_le (Complex.abs_im_le_norm (φ z))
  have h1 := memSchatten_toeplitzSymbol_of_nonneg (α := α) hp
    (fun z ↦ le_max_right (φ z).re 0) hm1
  have h2 := memSchatten_toeplitzSymbol_of_nonneg (α := α) hp
    (fun z ↦ le_max_right (-(φ z).re) 0) hm2
  have h3 := memSchatten_toeplitzSymbol_of_nonneg (α := α) hp
    (fun z ↦ le_max_right (φ z).im 0) hm3
  have h4 := memSchatten_toeplitzSymbol_of_nonneg (α := α) hp
    (fun z ↦ le_max_right (-(φ z).im) 0) hm4
  rw [toeplitzFunctionOp_def α n hp φ hφ
    (isCarlesonMeasure_symbolMeasure_of_memLp hα.out (by norm_num) hp hm1)
    (isCarlesonMeasure_symbolMeasure_of_memLp hα.out (by norm_num) hp hm2)
    (isCarlesonMeasure_symbolMeasure_of_memLp hα.out (by norm_num) hp hm3)
    (isCarlesonMeasure_symbolMeasure_of_memLp hα.out (by norm_num) hp hm4)]
  exact (h1.sub h2).add ((h3.sub h4).smul Complex.I)

/-- Schatten-ideal version of `memSchatten_toeplitzFunctionOp`. -/
theorem mem_schatten_toeplitzFunctionOp (α : ℝ) [Fact (0 < α)] {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (hφ : MemLp φ (ENNReal.ofReal p) volume) :
    toeplitzFunctionOp α n hp φ hφ ∈
      ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).operatorGauge
        (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule :=
  (ContinuousLinearMap.memSchatten_iff_mem_finiteSubmodule_schatten hp _).mp
    (memSchatten_toeplitzFunctionOp α hp φ hφ)

end FunctionSchatten

end Papers.arxiv_2605_23256
