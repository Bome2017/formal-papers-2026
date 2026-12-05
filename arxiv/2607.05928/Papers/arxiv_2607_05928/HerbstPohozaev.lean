module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2607_05928.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Lipschitz
import Papers.arxiv_2607_05928.HerbstAnnulusLipschitz
import Papers.arxiv_2607_05928.HerbstCutoffDiffeo
import Papers.arxiv_2607_05928.HerbstSystem

/-!
# Pohozaev-Type Criticality for Integrable Solutions of the Herbst System

Formalization of the Pohozaev-type necessary criticality condition $q_1 q_2 = 1$ (equivalently
$1 / (q_1 + 1) + 1 / (q_2 + 1) = 1$) for positive differentiable solutions of the Herbst-type
integral system on $\mathbb{R}^n \setminus \{0\}$ under $L^{q_1 + 1} \times L^{q_2 + 1}$ and
auxiliary $L^s$ integrability, from `arXiv:2607.05928v1` (*Reversed inequality of the Herbst-type
and the related Euler–Lagrange system* by Tiantian Zhou and Yutian Lei), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».herbst_system_critical_of_integrable`: any positive solution $(u, v)$
  of the Herbst-type system with $1 \le n$, $1 < \gamma < n$, $q_1, q_2 > 0$, differentiable on
  $\mathbb{R}^n \setminus \{0\}$ and satisfying either
  $u \in L^{q_1 + 1} \cap L^s$ ($s > n q_1 / (\gamma - 1)$), $v \in L^{q_2 + 1}$ or
  $u \in L^{q_1 + 1}$, $v \in L^{q_2 + 1} \cap L^s$ ($s > n q_2 / (\gamma - 1)$), must satisfy
  $q_1 q_2 = 1$.
- `Papers.«arxiv-2607.05928».herbst_system_isHerbstCritical_of_integrable`: equivalent formulation
  concluding `IsHerbstCritical q₁ q₂`.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Theorem 1.7 (`\label{th1.7}`, `L504-519`) and Section 8 (`L1816-2095`):
    `herbst_system_critical_of_integrable`, `herbst_system_isHerbstCritical_of_integrable`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

/-! ### Cutoff-dilation variational squeeze and Pohozaev criticality -/

private def jacobianMoment {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ) (β d R t : ℝ) : ℝ :=
  ∫ x, w x * (cutoffJacobian d R t x) ^ β

private def holderBound {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ) (α β d R t : ℝ) : ℝ :=
  (∫ x, w x) ^ (1 - α) * (jacobianMoment w β d R t) ^ α

private lemma integrable_mul_jacobian_rpow {n : ℕ} {d R t β : ℝ} (hd : 0 < d) (hR : 0 < R)
    (ht : |t| ≤ stepParamBound n) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_int : Integrable w volume) :
    Integrable (fun x ↦ w x * (cutoffJacobian d R t x) ^ β) volume := by
  let M_β : ℝ := max ((1 / 4 : ℝ) ^ β) ((4 : ℝ) ^ β)
  refine (hw_int.norm.const_mul M_β).mono' (hw_int.aestronglyMeasurable.mul
    (((continuous_cutoffJacobian d R t).measurable.pow_const β).aestronglyMeasurable))
    (.of_forall fun x ↦ ?_)
  obtain ⟨hlo, hhi⟩ := cutoffJacobian_bounds hd hR ht x
  have hpos : 0 < cutoffJacobian d R t x := by linarith
  have hjb : (cutoffJacobian d R t x) ^ β ≤ M_β := by
    rcases le_or_gt β 0 with hβ | hβ
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo hβ).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hpos.le hhi hβ.le).trans (le_max_right _ _)
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le β), mul_comm ‖w x‖]
  exact mul_le_mul_of_nonneg_right hjb (norm_nonneg _)

private lemma cutoff_holder_upper_bound {n : ℕ} (hn : 1 ≤ n) {d R t a b : ℝ} (hd : 0 < d)
    (hR : 0 < R) (ht : |t| ≤ stepParamBound n) (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEMeasurable f volume)
    (hf_pos : ∀ x, x ≠ 0 → 0 < f x) (hf_int : Integrable (fun x ↦ f x ^ (a + b)) volume) :
    Integrable (fun x ↦ f (cutoffDiffeo d R t x) ^ a * f x ^ b) volume ∧
      (∫ x, f (cutoffDiffeo d R t x) ^ a * f x ^ b) ≤
        holderBound (fun x ↦ f x ^ (a + b)) (b / (a + b)) (-a / b) d R t := by
  have hab : 0 < a + b := add_pos ha hb; let p : ℝ := (a + b) / a; let p' : ℝ := (a + b) / b
  have hpq : p.HolderConjugate p' := (Real.holderConjugate_iff).2 ⟨(one_lt_div ha).2 (by linarith),
    by dsimp only [p, p']; field_simp [ha.ne', hb.ne', hab.ne']⟩
  have hqmp := quasiMeasurePreserving_cutoffDiffeo hn hd hR ht
  have hj_pos : ∀ x, 0 < cutoffJacobian d R t x := fun x ↦ by
    linarith [cutoffJacobian_bounds hd hR ht x]
  let F₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (f (cutoffDiffeo d R t x) ^ a * (cutoffJacobian d R t x) ^ (a / (a + b)))
  let F₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (f x ^ b * (cutoffJacobian d R t x) ^ (-(a / (a + b))))
  have hF₁_meas : AEMeasurable F₁ volume := ENNReal.measurable_ofReal.comp_aemeasurable
    (((hf_meas.comp_quasiMeasurePreserving hqmp).pow_const a).mul
      ((continuous_cutoffJacobian d R t).measurable.pow_const _).aemeasurable)
  have hF₂_meas : AEMeasurable F₂ volume := ENNReal.measurable_ofReal.comp_aemeasurable
    ((hf_meas.pow_const b).mul
      ((continuous_cutoffJacobian d R t).measurable.pow_const _).aemeasurable)
  have hf_nn : 0 ≤ᵐ[volume] fun x ↦ f x ^ (a + b) :=
    (ae_ne_zero_euc hn).mono fun x hx0 ↦ Real.rpow_nonneg (hf_pos x hx0).le _
  have hprod_ae : (fun x ↦ ENNReal.ofReal (f (cutoffDiffeo d R t x) ^ a * f x ^ b)) =ᵐ[volume]
      fun x ↦ (F₁ * F₂) x := (ae_ne_zero_euc hn).mono fun x hx0 ↦ by
    have hψ0 : cutoffDiffeo d R t x ≠ 0 := cutoffDiffeo_ne_zero d R t hx0
    dsimp only [Pi.mul_apply, F₁, F₂]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hf_pos _ hψ0).le a)
      (Real.rpow_nonneg (hj_pos x).le _))]
    congr 1; have hc : (cutoffJacobian d R t x) ^ (a / (a + b)) *
        (cutoffJacobian d R t x) ^ (-(a / (a + b))) = 1 := by
      rw [← Real.rpow_add (hj_pos x), add_neg_cancel, Real.rpow_zero]
    calc f (cutoffDiffeo d R t x) ^ a * f x ^ b
        = f (cutoffDiffeo d R t x) ^ a * f x ^ b * ((cutoffJacobian d R t x) ^ (a / (a + b)) *
            (cutoffJacobian d R t x) ^ (-(a / (a + b)))) := by rw [hc, mul_one]
      _ = _ := by ring
  have hpow1 : (∫⁻ x, F₁ x ^ p) = ENNReal.ofReal (∫ z, f z ^ (a + b)) := by
    have hae1 : (fun x ↦ F₁ x ^ p) =ᵐ[volume] fun x ↦
        ENNReal.ofReal (f (cutoffDiffeo d R t x) ^ (a + b)) *
          ENNReal.ofReal (cutoffJacobian d R t x) := (ae_ne_zero_euc hn).mono fun x hx0 ↦ by
      have hψ0 : cutoffDiffeo d R t x ≠ 0 := cutoffDiffeo_ne_zero d R t hx0
      dsimp only [F₁, p]
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos (hf_pos _ hψ0) a)
          (Real.rpow_pos_of_pos (hj_pos x) _)),
        Real.mul_rpow (Real.rpow_nonneg (hf_pos _ hψ0).le a) (Real.rpow_nonneg (hj_pos x).le _),
        ← Real.rpow_mul (hf_pos _ hψ0).le, show a * ((a + b) / a) = a + b by field_simp [ha.ne'],
        ← Real.rpow_mul (hj_pos x).le,
        show (a / (a + b)) * ((a + b) / a) = 1 by field_simp [hab.ne', ha.ne'], Real.rpow_one,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hf_pos _ hψ0).le _)]
    rw [lintegral_congr_ae hae1,
      ← lintegral_comp_cutoffDiffeo hn hd hR ht (f := fun x ↦ ENNReal.ofReal (f x ^ (a + b)))
        (ENNReal.measurable_ofReal.comp_aemeasurable (hf_meas.pow_const (a + b))),
      ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  have hw_jm_int := integrable_mul_jacobian_rpow hd hR ht (β := -a / b) hf_int
  have hw_jm_nn : 0 ≤ᵐ[volume] fun x ↦ f x ^ (a + b) * (cutoffJacobian d R t x) ^ (-a / b) :=
    hf_nn.mono fun x hx ↦ mul_nonneg hx (Real.rpow_nonneg (hj_pos x).le _)
  have hpow2 : (∫⁻ x, F₂ x ^ p') =
      ENNReal.ofReal (jacobianMoment (fun x ↦ f x ^ (a + b)) (-a / b) d R t) := by
    have hae2 : (fun x ↦ F₂ x ^ p') =ᵐ[volume] fun x ↦
        ENNReal.ofReal (f x ^ (a + b) * (cutoffJacobian d R t x) ^ (-a / b)) :=
      (ae_ne_zero_euc hn).mono fun x hx0 ↦ by
        dsimp only [F₂, p']
        rw [ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos (hf_pos x hx0) b)
            (Real.rpow_pos_of_pos (hj_pos x) _)),
          Real.mul_rpow (Real.rpow_nonneg (hf_pos x hx0).le b) (Real.rpow_nonneg (hj_pos x).le _),
          ← Real.rpow_mul (hf_pos x hx0).le,
          show b * ((a + b) / b) = a + b by field_simp [hb.ne'], ← Real.rpow_mul (hj_pos x).le,
          show -(a / (a + b)) * ((a + b) / b) = -a / b by field_simp [hab.ne', hb.ne']]
    rw [lintegral_congr_ae hae2]
    exact (ofReal_integral_eq_lintegral_ofReal hw_jm_int hw_jm_nn).symm
  have hI0_nn : 0 ≤ ∫ z, f z ^ (a + b) := integral_nonneg_of_ae hf_nn
  have hJM_nn : 0 ≤ jacobianMoment (fun x ↦ f x ^ (a + b)) (-a / b) d R t :=
    integral_nonneg_of_ae hw_jm_nn
  have hle_lint : (∫⁻ x, ENNReal.ofReal (f (cutoffDiffeo d R t x) ^ a * f x ^ b)) ≤
      ENNReal.ofReal (holderBound (fun x ↦ f x ^ (a + b)) (b / (a + b)) (-a / b) d R t) := by
    rw [lintegral_congr_ae hprod_ae]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hF₁_meas hF₂_meas).trans_eq ?_
    have hp_inv : 1 / p = 1 - b / (a + b) := by dsimp only [p]; field_simp [hab.ne']; ring
    have hp'_inv : 1 / p' = b / (a + b) := by dsimp only [p']; field_simp [hab.ne']
    rw [hpow1, hpow2, hp_inv, hp'_inv,
      ENNReal.ofReal_rpow_of_nonneg hI0_nn (by rw [← hp_inv]; positivity),
      ENNReal.ofReal_rpow_of_nonneg hJM_nn (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hI0_nn _)]; rfl
  have hprod_nn : 0 ≤ᵐ[volume] fun x ↦ f (cutoffDiffeo d R t x) ^ a * f x ^ b :=
    (ae_ne_zero_euc hn).mono fun x hx0 ↦ mul_nonneg
      (Real.rpow_nonneg (hf_pos _ (cutoffDiffeo_ne_zero d R t hx0)).le a)
      (Real.rpow_nonneg (hf_pos x hx0).le b)
  have hprod_int : Integrable (fun x ↦ f (cutoffDiffeo d R t x) ^ a * f x ^ b) volume :=
    ⟨(((hf_meas.comp_quasiMeasurePreserving hqmp).pow_const a).mul
      (hf_meas.pow_const b)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hprod_nn).2 (hle_lint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hprod_int, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hI0_nn _)
    (Real.rpow_nonneg hJM_nn _))).1
    ((ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn).trans_le hle_lint)⟩

private lemma hasDerivAt_holderBound_zero {n : ℕ} {d R α β : ℝ} (hd : 0 < d) (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_int : Integrable w volume) (hI_pos : 0 < ∫ x, w x) :
    holderBound w α β d R 0 = ∫ x, w x ∧
      HasDerivAt (holderBound w α β d R) (α * β * ∫ x, w x * ((n : ℝ) * radialCutoff d R ‖x‖ +
        ‖x‖ * radialCutoffDeriv d R ‖x‖)) 0 := by
  have hJM0 : jacobianMoment w β d R 0 = ∫ x, w x := by
    dsimp only [jacobianMoment]; simp
  have hHB0 : holderBound w α β d R 0 = ∫ x, w x := by
    dsimp only [holderBound]; rw [hJM0, ← Real.rpow_add hI_pos, sub_add_cancel, Real.rpow_one]
  let t₀ := stepParamBound n; have ht₀ : 0 < t₀ := (stepParamBound_props n).1
  let s := Ioo (-t₀) t₀; have hs_nhds : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) ht₀
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ w x * (cutoffJacobian d R t x) ^ β
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
    w x * (β * (cutoffJacobian d R t x) ^ (β - 1) *
      (Real.exp ((n : ℝ) * t * radialCutoff d R ‖x‖) *
        (((n : ℝ) * radialCutoff d R ‖x‖) * (1 + t * ‖x‖ * radialCutoffDeriv d R ‖x‖) +
          ‖x‖ * radialCutoffDeriv d R ‖x‖)))
  let M_β : ℝ := max ((1 / 4 : ℝ) ^ (β - 1)) ((4 : ℝ) ^ (β - 1))
  let C_bd : ℝ := |β| * M_β * (4 * (n : ℝ) + 12)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Filter.eventually_of_mem hs_nhds fun t ht ↦ (integrable_mul_jacobian_rpow hd hR
      (abs_le.2 ⟨ht.1.le, ht.2.le⟩) hw_int).aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume :=
    integrable_mul_jacobian_rpow hd hR (by simp [t₀, ht₀.le]) hw_int
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
        (n : ℝ) * radialCutoff d R ‖x‖ + ‖x‖ * radialCutoffDeriv d R ‖x‖ :=
      (measurable_const.mul ((continuous_radialCutoff d R).comp continuous_norm).measurable).add
        (continuous_norm.measurable.mul
          ((continuous_radialCutoffDeriv d R).comp continuous_norm).measurable)
    exact (hw_int.aestronglyMeasurable.mul (hm.const_mul β).aemeasurable.aestronglyMeasurable
      ).congr (.of_forall fun x ↦ by dsimp only [F']; simp)
  have h_bound : ∀ᵐ x ∂volume, ∀ t ∈ s, ‖F' t x‖ ≤ C_bd * ‖w x‖ :=
    .of_forall fun x t ht ↦ by
      have ht_abs : |t| ≤ t₀ := abs_le.2 ⟨ht.1.le, ht.2.le⟩
      have hnt_le : (n : ℝ) * |t| ≤ 1 / 64 :=
        (mul_le_mul_of_nonneg_left ht_abs (Nat.cast_nonneg n)).trans (stepParamBound_props n).2.2
      obtain ⟨hlo, hhi⟩ := cutoffJacobian_bounds hd hR ht_abs x
      have hj_pos : 0 < cutoffJacobian d R t x := by linarith
      have hjb : (cutoffJacobian d R t x) ^ (β - 1) ≤ M_β := by
        rcases le_or_gt (β - 1) 0 with hβ | hβ
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo hβ).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow hj_pos.le hhi hβ.le).trans (le_max_right _ _)
      obtain ⟨hη0, hη1⟩ := radialCutoff_bounds d R ‖x‖
      have hexp_hi := (exp_radialCutoff_bounds (d := d) (R := R) (c := (n : ℝ)) (t := t)
        (r := ‖x‖) (by rw [abs_of_nonneg (Nat.cast_nonneg n)]; linarith)).2.1
      have htr : |t * ‖x‖ * radialCutoffDeriv d R ‖x‖| ≤ 6 * |t| := by
        rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg x), mul_comm 6]
        exact mul_le_mul_of_nonneg_left
          ((radialCutoff_support_props hd hR).2.2.2 (norm_nonneg x)) (abs_nonneg t)
      have h1_abs : |1 + t * ‖x‖ * radialCutoffDeriv d R ‖x‖| ≤ 2 := by
        have := ht_abs.trans (stepParamBound_props n).2.1
        linarith [abs_add_le (1 : ℝ) (t * ‖x‖ * radialCutoffDeriv d R ‖x‖),
          show |(1 : ℝ)| = 1 from abs_one]
      have hdrv_abs : |((n : ℝ) * radialCutoff d R ‖x‖) *
            (1 + t * ‖x‖ * radialCutoffDeriv d R ‖x‖) + ‖x‖ * radialCutoffDeriv d R ‖x‖| ≤
            2 * (n : ℝ) + 6 :=
        (abs_add_le _ _).trans (add_le_add (by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hη0)]
          exact (mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg n) hη1) h1_abs
            (abs_nonneg _) (Nat.cast_nonneg n)).trans_eq (by ring))
          (by rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
              exact (radialCutoff_support_props hd hR).2.2.2 (norm_nonneg x)))
      dsimp only [F', C_bd]; simp_rw [Real.norm_eq_abs, abs_mul]
      rw [abs_of_pos (Real.rpow_pos_of_pos hj_pos _), abs_of_pos (Real.exp_pos _)]
      have h1 : |β| * (cutoffJacobian d R t x) ^ (β - 1) ≤ |β| * M_β :=
        mul_le_mul_of_nonneg_left hjb (abs_nonneg β)
      have h2 : Real.exp ((n : ℝ) * t * radialCutoff d R ‖x‖) *
          |((n : ℝ) * radialCutoff d R ‖x‖) * (1 + t * ‖x‖ * radialCutoffDeriv d R ‖x‖) +
            ‖x‖ * radialCutoffDeriv d R ‖x‖| ≤ 4 * (n : ℝ) + 12 :=
        (mul_le_mul hexp_hi hdrv_abs (abs_nonneg _) zero_le_two).trans_eq (by ring)
      have hM_nn : 0 ≤ M_β := (Real.rpow_pos_of_pos hj_pos _).le.trans hjb
      calc |w x| * (|β| * (cutoffJacobian d R t x) ^ (β - 1) *
            (Real.exp ((n : ℝ) * t * radialCutoff d R ‖x‖) *
              |((n : ℝ) * radialCutoff d R ‖x‖) * (1 + t * ‖x‖ * radialCutoffDeriv d R ‖x‖) +
                ‖x‖ * radialCutoffDeriv d R ‖x‖|))
          ≤ |w x| * ((|β| * M_β) * (4 * (n : ℝ) + 12)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
              (abs_nonneg _)
        _ = |β| * M_β * (4 * (n : ℝ) + 12) * |w x| := by ring
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ s, HasDerivAt (F · x) (F' t x) t :=
    .of_forall fun x t ht ↦ by
      have hj_pos : 0 < cutoffJacobian d R t x := by
        linarith [cutoffJacobian_bounds hd hR (abs_le.2 ⟨ht.1.le, ht.2.le⟩) x]
      let a_x := (n : ℝ) * radialCutoff d R ‖x‖; let b_x := ‖x‖ * radialCutoffDeriv d R ‖x‖
      have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp ((n : ℝ) * u * radialCutoff d R ‖x‖))
          (Real.exp ((n : ℝ) * t * radialCutoff d R ‖x‖) * a_x) t := by
        simpa [a_x, mul_comm, mul_assoc] using
          (((hasDerivAt_id t).const_mul (n : ℝ)).mul_const (radialCutoff d R ‖x‖)).exp
      have hlin_d : HasDerivAt (fun u : ℝ ↦ 1 + u * ‖x‖ * radialCutoffDeriv d R ‖x‖) b_x t := by
        simpa [b_x, mul_assoc] using
          (((hasDerivAt_id t).mul_const ‖x‖).mul_const (radialCutoffDeriv d R ‖x‖)).const_add 1
      have hJ_d : HasDerivAt (cutoffJacobian d R · x)
          (Real.exp ((n : ℝ) * t * radialCutoff d R ‖x‖) *
            (a_x * (1 + t * ‖x‖ * radialCutoffDeriv d R ‖x‖) + b_x)) t := by
        simp_rw [cutoffJacobian_apply]
        exact (hexp_d.mul hlin_d).congr_deriv (by ring)
      exact ((hJ_d.rpow_const (Or.inl hj_pos.ne')).const_mul (w x)).congr_deriv
        (by dsimp only [F', a_x, b_x]; ring)
  obtain ⟨_, hJM_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas
    hF0_int hF'0_meas h_bound (hw_int.norm.const_mul C_bd) h_diff
  have hF0_eq : (∫ x, F 0 x) = ∫ x, w x := by dsimp only [F]; simp
  have hF'0_eq : (∫ x, F' 0 x) =
      β * ∫ x, w x * ((n : ℝ) * radialCutoff d R ‖x‖ + ‖x‖ * radialCutoffDeriv d R ‖x‖) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [F']; simp; ring)
  rw [hF'0_eq] at hJM_deriv
  have hHB_deriv := (hJM_deriv.rpow_const (p := α) (by
    rw [hF0_eq]; exact Or.inl hI_pos.ne')).const_mul ((∫ x, w x) ^ (1 - α))
  refine ⟨hHB0, hHB_deriv.congr_deriv ?_⟩; rw [hF0_eq]
  have hpow_cancel : (∫ x, w x) ^ (1 - α) * (∫ x, w x) ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hI_pos, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
  calc (∫ x, w x) ^ (1 - α) * (β * (∫ x, w x * ((n : ℝ) * radialCutoff d R ‖x‖ +
        ‖x‖ * radialCutoffDeriv d R ‖x‖)) * α * (∫ x, w x) ^ (α - 1))
      = α * β * ((∫ x, w x) ^ (1 - α) * (∫ x, w x) ^ (α - 1)) *
          ∫ x, w x * ((n : ℝ) * radialCutoff d R ‖x‖ + ‖x‖ * radialCutoffDeriv d R ‖x‖) := by ring
    _ = α * β * ∫ x, w x * ((n : ℝ) * radialCutoff d R ‖x‖ +
          ‖x‖ * radialCutoffDeriv d R ‖x‖) := by rw [hpow_cancel, mul_one]

private def posStepSeq (t₀ : ℝ) (m : ℕ) : ℝ := t₀ / ((m : ℝ) + 2)

private lemma posStepSeq_props {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (∀ m, 0 < posStepSeq t₀ m) ∧ (∀ m, |posStepSeq t₀ m| ≤ t₀) ∧
      Tendsto (posStepSeq t₀) atTop (𝓝 0) ∧
      Tendsto (posStepSeq t₀) atTop (𝓝[≠] (0 : ℝ)) := by
  have hp : ∀ m, 0 < posStepSeq t₀ m := fun m ↦ div_pos ht₀ (by positivity)
  have hle : ∀ m, |posStepSeq t₀ m| ≤ t₀ := fun m ↦ by
    rw [abs_of_pos (hp m)]
    exact div_le_self ht₀.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hl : Tendsto (posStepSeq t₀) atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ ↦ t₀ / ((m : ℝ) + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨hp, hle, hl,
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hl (.of_forall fun m ↦ (hp m).ne')⟩

private def dSeq (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
private def RSeq (k : ℕ) : ℝ := 16 * ((k : ℝ) + 1)

private lemma dSeq_RSeq_props {n : ℕ} :
    (∀ k, 0 < dSeq k ∧ 8 * dSeq k < RSeq k) ∧
      ∀ {x : EuclideanSpace ℝ (Fin n)}, x ≠ 0 →
        ∀ᶠ k : ℕ in atTop, x ∈ closedAnnulus n (2 * dSeq k) (RSeq k) := by
  refine ⟨fun k ↦ ?_, fun {x} hx0 ↦ ?_⟩
  · dsimp only [dSeq, RSeq]
    have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by positivity, by linarith⟩
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (2 / ‖x‖); obtain ⟨m₂, hm₂⟩ := exists_nat_gt ‖x‖
    refine eventually_atTop.2 ⟨max m₁ m₂, fun k hk ↦ mem_closedAnnulus.2 ⟨?_, ?_⟩⟩
    · have hk1 : (m₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left m₁ m₂).trans hk
      dsimp only [dSeq]; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact ((div_lt_iff₀ hx_pos).1 (hm₁.trans_le (by linarith))).le.trans_eq (mul_comm _ _)
    · have hk2 : (m₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right m₁ m₂).trans hk
      dsimp only [RSeq]; linarith

private lemma tendsto_holderBound_deriv_seq {n : ℕ} (hn : 1 ≤ n) (α β : ℝ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_int : Integrable w volume) :
    Tendsto (fun k : ℕ ↦ α * β * ∫ x, w x * ((n : ℝ) * radialCutoff (dSeq k) (RSeq k) ‖x‖ +
        ‖x‖ * radialCutoffDeriv (dSeq k) (RSeq k) ‖x‖))
      atTop (𝓝 (α * β * (n : ℝ) * ∫ x, w x)) := by
  let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ w x *
    ((n : ℝ) * radialCutoff (dSeq k) (RSeq k) ‖x‖ + ‖x‖ * radialCutoffDeriv (dSeq k) (RSeq k) ‖x‖)
  have hg_meas : ∀ k, AEStronglyMeasurable (g k) volume := fun k ↦
    hw_int.aestronglyMeasurable.mul
      (((measurable_const.mul ((continuous_radialCutoff _ _).comp continuous_norm).measurable).add
        (continuous_norm.measurable.mul
          ((continuous_radialCutoffDeriv _ _).comp continuous_norm).measurable))
        |>.aestronglyMeasurable)
  have hg_bd : ∀ k, ∀ᵐ x ∂volume, ‖g k x‖ ≤ ((n : ℝ) + 6) * ‖w x‖ := fun k ↦ by
    obtain ⟨hd, h8R⟩ := dSeq_RSeq_props (n := n).1 k
    refine .of_forall fun x ↦ ?_
    obtain ⟨hη0, hη1⟩ := radialCutoff_bounds (dSeq k) (RSeq k) ‖x‖
    have hdr := (radialCutoff_support_props (R := RSeq k) hd (by linarith)).2.2.2 (norm_nonneg x)
    dsimp only [g]; simp_rw [Real.norm_eq_abs]; rw [abs_mul, mul_comm |w x|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |(n : ℝ) * radialCutoff (dSeq k) (RSeq k) ‖x‖ +
          ‖x‖ * radialCutoffDeriv (dSeq k) (RSeq k) ‖x‖|
        ≤ (n : ℝ) * radialCutoff (dSeq k) (RSeq k) ‖x‖ +
            ‖x‖ * |radialCutoffDeriv (dSeq k) (RSeq k) ‖x‖| := (abs_add_le _ _).trans_eq (by
          rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hη0),
            abs_mul, abs_of_nonneg (norm_nonneg x)])
      _ ≤ (n : ℝ) + 6 := add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg n) hη1) hdr
  have hg_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ g k x) atTop (𝓝 ((n : ℝ) * w x)) :=
    (ae_ne_zero_euc hn).mono fun x hx0 ↦ by
      have hev := dSeq_RSeq_props.2 hx0
      refine tendsto_atTop_of_eventually_const (i₀ := (eventually_atTop.1 hev).choose) fun k hk ↦ ?_
      have hmem := (eventually_atTop.1 hev).choose_spec k hk
      obtain ⟨hd, h8R⟩ := dSeq_RSeq_props (n := n).1 k
      obtain ⟨hη, hη'⟩ := (radialCutoff_support_props hd (by linarith)).2.2.1
        (mem_closedAnnulus.1 hmem).1 (mem_closedAnnulus.1 hmem).2
      dsimp only [g]; rw [hη, hη']; ring
  have htend := tendsto_integral_of_dominated_convergence _ hg_meas
    (hw_int.norm.const_mul ((n : ℝ) + 6)) hg_bd hg_lim
  rw [integral_const_mul] at htend; simpa [g, mul_assoc] using htend.const_mul (α * β)

private lemma exists_hasDerivAt_cutoff_integral_zero {n : ℕ} (hn : 1 ≤ n) {d R a b : ℝ}
    (hd : 0 < d) (hR : 8 * d < R) (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : DifferentiableOn ℝ f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_pos : ∀ x, x ≠ 0 → 0 < f x) (hf_int : Integrable (fun x ↦ f x ^ (a + b)) volume)
    (hf_lip : ∃ L > 0, ∀ z₁ ∈ closedAnnulus n (d / 2) (4 * R),
      ∀ z₂ ∈ closedAnnulus n (d / 2) (4 * R), |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) :
    ∃ D₀ : ℝ, HasDerivAt (fun t ↦ ∫ x, f (cutoffDiffeo d R t x) ^ a * f x ^ b) D₀ 0 := by
  have hR_pos : 0 < R := by linarith
  have hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := hf_diff.continuousOn
  have hf_meas := ((MemLocLpTop.of_continuousOn hf_cont).aestronglyMeasurable_compl_zero
    hn).aemeasurable
  obtain ⟨L_f, hL_f0, hL_f⟩ := hf_lip; let A_big := closedAnnulus n (d / 2) (4 * R)
  obtain ⟨m_f, M_f, hm_f0, hm_le_M, hf_bd⟩ := exists_pos_bounds_on_closedAnnulus hn
    (half_pos hd) (by linarith : d / 2 ≤ 4 * R) hf_cont hf_pos
  let K_supp := closedAnnulus n d (2 * R)
  let t₀ := stepParamBound n; have ht₀ : 0 < t₀ := (stepParamBound_props n).1
  let s := Icc (-t₀) t₀; have hs_nhds : s ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) ht₀
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ f (cutoffDiffeo d R t x) ^ a * f x ^ b
  let C_lip : ℝ := a * max (m_f ^ (a - 1)) (M_f ^ (a - 1)) * L_f * (4 * R) * M_f ^ b
  have hC_lip0 : 0 ≤ C_lip := by
    have : 0 ≤ M_f := (hm_f0.trans_le hm_le_M).le
    have : 0 ≤ max (m_f ^ (a - 1)) (M_f ^ (a - 1)) :=
      (Real.rpow_pos_of_pos hm_f0 _).le.trans (le_max_left _ _)
    dsimp only [C_lip]; positivity
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := K_supp.indicator (fun _ ↦ C_lip)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff (measurableSet_closedAnnulus n d (2 * R))]
    refine integrableOn_const (hs := (lt_of_le_of_lt (measure_mono (μ := volume)
      (t := closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) fun x hx ↦ ?_)
      measure_closedBall_lt_top).ne)
    rw [mem_closedBall, dist_zero_right]; exact (mem_closedAnnulus.1 hx).2
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Filter.eventually_of_mem hs_nhds fun t ht ↦
      (cutoff_holder_upper_bound hn hd hR_pos (abs_le.2 ht) ha hb hf_meas hf_pos
        hf_int).1.aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume :=
    (cutoff_holder_upper_bound hn hd hR_pos (by simp [t₀, ht₀.le]) ha hb hf_meas hf_pos hf_int).1
  have h_lip : ∀ᵐ x ∂volume, LipschitzOnWith (Real.nnabs (bound x)) (F · x) s :=
      .of_forall fun x ↦ by
    by_cases hxK : x ∈ K_supp
    · have hb_eq : Real.nnabs (bound x) = ⟨C_lip, hC_lip0⟩ :=
        Subtype.ext (by simp [bound, hxK, abs_of_nonneg hC_lip0])
      rw [hb_eq]; refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
      have hψ₁ := (cutoffDiffeo_annulus_props hd hR_pos (abs_le.2 ht₁)).1 hxK
      have hψ₂ := (cutoffDiffeo_annulus_props hd hR_pos (abs_le.2 ht₂)).1 hxK
      have hxA : x ∈ A_big := mem_closedAnnulus.2
        ⟨by linarith [(mem_closedAnnulus.1 hxK).1], by linarith [(mem_closedAnnulus.1 hxK).2]⟩
      have hψ_dist : ‖cutoffDiffeo d R t₁ x - cutoffDiffeo d R t₂ x‖ ≤ 4 * R * |t₁ - t₂| := by
        obtain ⟨hη0, hη1⟩ := radialCutoff_bounds d R ‖x‖
        have hbd_e : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖deriv Real.exp u‖ ≤ 2 := fun u hu ↦ by
          rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos u).le]
          exact exp_le_two_of_le_half hu.2
        have hmem_e : ∀ {t : ℝ}, t ∈ s → t * radialCutoff d R ‖x‖ ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
          fun ht ↦ by
            have := abs_le.1 ((abs_le.2 ht).trans (stepParamBound_props n).2.1)
            exact ⟨by nlinarith, by nlinarith⟩
        have hexp_lip := (convex_Icc (-1 / 2 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
          (fun _ _ ↦ Real.differentiableAt_exp) hbd_e (hmem_e ht₂) (hmem_e ht₁)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hη0] at hexp_lip
        rw [cutoffDiffeo_apply, cutoffDiffeo_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
        calc |Real.exp (t₁ * radialCutoff d R ‖x‖) - Real.exp (t₂ * radialCutoff d R ‖x‖)| * ‖x‖
            ≤ (2 * |t₁ - t₂|) * (2 * R) := mul_le_mul (hexp_lip.trans (by
              nlinarith [abs_nonneg (t₁ - t₂)]))
              (mem_closedAnnulus.1 hxK).2 (norm_nonneg x) (by positivity)
          _ = 4 * R * |t₁ - t₂| := by ring
      have hmvt_a := abs_rpow_sub_rpow_le_Icc (α := a) hm_f0 (hf_bd _ hψ₁).1 (hf_bd _ hψ₁).2
        (hf_bd _ hψ₂).1 (hf_bd _ hψ₂).2
      rw [abs_of_pos ha] at hmvt_a
      have hfx_pos : 0 < f x := hf_pos x (closedAnnulus_subset_compl_zero hd hxK)
      rw [Real.dist_eq, Real.dist_eq]; dsimp only [F]
      rw [← sub_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hfx_pos b)]
      have hmax_nn : 0 ≤ max (m_f ^ (a - 1)) (M_f ^ (a - 1)) :=
        (Real.rpow_pos_of_pos hm_f0 _).le.trans (le_max_left _ _)
      calc |f (cutoffDiffeo d R t₁ x) ^ a - f (cutoffDiffeo d R t₂ x) ^ a| * f x ^ b
          ≤ (a * max (m_f ^ (a - 1)) (M_f ^ (a - 1)) * (L_f * (4 * R * |t₁ - t₂|))) * M_f ^ b :=
            mul_le_mul (hmvt_a.trans (mul_le_mul_of_nonneg_left
              ((hL_f _ hψ₁ _ hψ₂).trans (mul_le_mul_of_nonneg_left hψ_dist hL_f0.le))
              (by positivity))) (Real.rpow_le_rpow hfx_pos.le (hf_bd x hxA).2 hb.le)
              (Real.rpow_nonneg hfx_pos.le b) (by positivity)
        _ = C_lip * |t₁ - t₂| := by dsimp only [C_lip]; ring
    · have hη0 := ((cutoffDiffeo_annulus_props hd hR_pos (t := 0)
          (by simpa using (stepParamBound_props n).1.le)).2 hxK).1
      rw [show Real.nnabs (bound x) = 0 from NNReal.eq (by simp [bound, hxK])]
      exact LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ ↦ by simp [F, cutoffDiffeo_apply, hη0]
  let F' : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ deriv (fun t ↦ F t x) 0
  have h_diff : ∀ᵐ x ∂volume, HasDerivAt (F · x) (F' x) 0 := (ae_ne_zero_euc hn).mono fun x hx0 ↦ by
    have hψ_diff : DifferentiableAt ℝ (fun t : ℝ ↦ cutoffDiffeo d R t x) 0 :=
      differentiableAt_cutoffDiffeo d R x 0
    have hψ0 : cutoffDiffeo d R 0 x = x := cutoffDiffeo_zero d R x
    have hf_at : DifferentiableAt ℝ f (cutoffDiffeo d R 0 x) := by
      rw [hψ0]; exact (hf_diff x hx0).differentiableAt (isOpen_compl_singleton.mem_nhds hx0)
    exact (((hf_at.comp 0 hψ_diff).rpow_const (by
      dsimp only [Function.comp_def]; rw [hψ0]; exact Or.inl (hf_pos x hx0).ne')).mul_const
      (f x ^ b)).hasDerivAt
  have hF'_meas : AEStronglyMeasurable F' volume := by
    let hSeq : ℕ → ℝ := fun m ↦ t₀ / ((m : ℝ) + 2)
    have hh_pos : ∀ m, 0 < hSeq m := fun m ↦ div_pos ht₀ (by positivity)
    have hh_le : ∀ m, |hSeq m| ≤ t₀ := fun m ↦ by
      rw [abs_of_pos (hh_pos m)]
      exact div_le_self ht₀.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hh_tend : Tendsto hSeq atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within hSeq (by
        simpa [hSeq] using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (.of_forall fun m ↦ (hh_pos m).ne')
    let qSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x ↦ (hSeq m)⁻¹ * (F (hSeq m) x - F 0 x)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := qSeq) (fun m ↦
      (((cutoff_holder_upper_bound hn hd hR_pos (hh_le m) ha hb hf_meas hf_pos
        hf_int).1.aestronglyMeasurable.sub hF0_int.aestronglyMeasurable).const_mul (hSeq m)⁻¹)) ?_
    filter_upwards [h_diff] with x hx
    simpa [qSeq, smul_eq_mul, Function.comp_def] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hx).comp hh_tend
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_lip hs_nhds hF_meas hF0_int
    hF'_meas h_lip hbound_int h_diff
  exact ⟨∫ x, F' x, hderiv⟩

private def badPairSet (n : ℕ) (d R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (closedAnnulus n (2 * d) R ×ˢ closedAnnulus n (2 * d) R)ᶜ

private def remTerm {n : ℕ} (γ q₁ q₂ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (d R t : ℝ) : ℝ :=
  (∫⁻ p in badPairSet n d R,
    ENNReal.ofReal (u (cutoffDiffeo d R t p.1) ^ q₁ * v p.2 ^ q₂ * herbstKernel γ p.1 p.2)
    ∂(volume.prod volume)).toReal

private lemma double_integral_comparison {n : ℕ} (hn : 1 ≤ n) {γ q₁ q₂ d R t : ℝ} (hγ1 : 1 < γ)
    (hγn : γ < (n : ℝ)) (hq₁0 : 0 < q₁) (hq₂0 : 0 < q₂) (hd : 0 < d) (hR : 8 * d < R)
    (ht : |t| ≤ stepParamBound n) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_meas : AEMeasurable u volume) (hv_meas : AEMeasurable v volume)
    (hsol : IsHerbstSystemSolution n γ q₁ q₂ u v)
    (hu_int : Integrable (fun x ↦ u x ^ (q₁ + 1)) volume)
    (hv_int : Integrable (fun y ↦ v y ^ (q₂ + 1)) volume) :
    |(∫ y, v (cutoffDiffeo d R t y) * v y ^ q₂) - (∫ ξ, u (cutoffDiffeo d R t ξ) ^ q₁ * u ξ)| ≤
      kernelPerturbConst n γ * |t| * remTerm γ q₁ q₂ u v d R t := by
  have hR_pos : 0 < R := by linarith
  rcases (isHerbstSystemSolution_def n γ q₁ q₂ u v).1 hsol with ⟨hu_pos, hv_pos, _, _⟩
  have hqmp := quasiMeasurePreserving_cutoffDiffeo hn hd hR_pos ht
  have hG₁_int : Integrable (fun ξ ↦ u (cutoffDiffeo d R t ξ) ^ q₁ * u ξ) volume :=
    (cutoff_holder_upper_bound hn hd hR_pos ht hq₁0 zero_lt_one hu_meas hu_pos hu_int).1.congr
      (.of_forall fun ξ ↦ by simp)
  have hG₂_int : Integrable (fun y ↦ v (cutoffDiffeo d R t y) * v y ^ q₂) volume :=
    (cutoff_holder_upper_bound hn hd hR_pos ht zero_lt_one hq₂0 hv_meas hv_pos
      (hv_int.congr (.of_forall fun y ↦ by rw [add_comm]))).1.congr (.of_forall fun y ↦ by simp)
  let G₁_val := ∫ ξ, u (cutoffDiffeo d R t ξ) ^ q₁ * u ξ
  let G₂_val := ∫ y, v (cutoffDiffeo d R t y) * v y ^ q₂
  have hG₁_nn : 0 ≤ G₁_val := integral_nonneg_of_ae ((ae_ne_zero_euc hn).mono fun ξ hξ0 ↦
    mul_nonneg (Real.rpow_nonneg (hu_pos _ (cutoffDiffeo_ne_zero d R t hξ0)).le q₁)
      (hu_pos ξ hξ0).le)
  have hG₂_nn : 0 ≤ G₂_val := integral_nonneg_of_ae ((ae_ne_zero_euc hn).mono fun y hy0 ↦
    mul_nonneg (hv_pos _ (cutoffDiffeo_ne_zero d R t hy0)).le
      (Real.rpow_nonneg (hv_pos y hy0).le q₂))
  let Φ₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (u (cutoffDiffeo d R t p.1) ^ q₁ * v p.2 ^ q₂ * herbstKernel γ p.1 p.2)
  let Φ₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (u (cutoffDiffeo d R t p.1) ^ q₁ * v p.2 ^ q₂ *
      (herbstKernel γ (cutoffDiffeo d R t p.1) (cutoffDiffeo d R t p.2) *
        cutoffJacobian d R t p.1))
  have hΦ₁_meas : AEMeasurable Φ₁ (volume.prod volume) :=
    herbstProduct_aemeasurable hqmp hu_meas hv_meas
  have hΦ₂_meas : AEMeasurable Φ₂ (volume.prod volume) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((((hu_meas.comp_quasiMeasurePreserving hqmp).pow_const q₁).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        ((hv_meas.pow_const q₂).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul (((measurable_herbstKernel γ).comp
            (((continuous_cutoffDiffeo d R t).comp continuous_fst).prodMk
              ((continuous_cutoffDiffeo d R t).comp continuous_snd)).measurable).mul
            ((continuous_cutoffJacobian d R t).comp continuous_fst).measurable).aemeasurable)
  have hG₁_prod : ENNReal.ofReal G₁_val = ∫⁻ p, Φ₁ p ∂(volume.prod volume) := by
    rw [lintegral_prod Φ₁ hΦ₁_meas, ofReal_integral_eq_lintegral_ofReal hG₁_int
      ((ae_ne_zero_euc hn).mono fun ξ hξ0 ↦ mul_nonneg
        (Real.rpow_nonneg (hu_pos _ (cutoffDiffeo_ne_zero d R t hξ0)).le q₁)
        (hu_pos ξ hξ0).le)]
    refine lintegral_congr_ae ((ae_ne_zero_euc hn).mono fun ξ hξ0 ↦ ?_); dsimp only
    obtain ⟨⟨h1_int, h1_eq⟩, _, _⟩ := herbstSystem_bochner_eq hn hu_meas hv_meas hsol hξ0
    have hψξ0 : cutoffDiffeo d R t ξ ≠ 0 := cutoffDiffeo_ne_zero d R t hξ0
    have huψ_nn : 0 ≤ u (cutoffDiffeo d R t ξ) ^ q₁ :=
      Real.rpow_nonneg (hu_pos (cutoffDiffeo d R t ξ) hψξ0).le q₁
    rw [ENNReal.ofReal_mul huψ_nn, h1_eq, ofReal_integral_eq_lintegral_ofReal h1_int
      ((ae_ne_zero_euc hn).mono fun y hy0 ↦ mul_nonneg
        (Real.rpow_nonneg (hv_pos y hy0).le _) (herbstKernel_nonneg γ ξ y)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr_ae ((ae_ne_zero_euc hn).mono fun y _ ↦ by
      dsimp only [Φ₁]; rw [← ENNReal.ofReal_mul huψ_nn, mul_assoc])
  have hG₂_prod : ENNReal.ofReal G₂_val = ∫⁻ p, Φ₂ p ∂(volume.prod volume) := by
    rw [lintegral_prod_symm Φ₂ hΦ₂_meas, ofReal_integral_eq_lintegral_ofReal hG₂_int
      ((ae_ne_zero_euc hn).mono fun y hy0 ↦ mul_nonneg
        (hv_pos _ (cutoffDiffeo_ne_zero d R t hy0)).le
        (Real.rpow_nonneg (hv_pos y hy0).le q₂))]
    refine lintegral_congr_ae ((ae_ne_zero_euc hn).mono fun y hy0 ↦ ?_); dsimp only
    have hψy0 : cutoffDiffeo d R t y ≠ 0 := cutoffDiffeo_ne_zero d R t hy0
    obtain ⟨_, ⟨h2_int, h2_eq⟩, _⟩ := herbstSystem_bochner_eq hn hu_meas hv_meas hsol hψy0
    have hvy_nn := Real.rpow_nonneg (hv_pos y hy0).le q₂
    have hk_meas : AEMeasurable
        (fun x ↦ ENNReal.ofReal (u x ^ q₁ * herbstKernel γ x (cutoffDiffeo d R t y))) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable ((hu_meas.pow_const q₁).mul
        (((measurable_herbstKernel γ).comp (measurable_id.prodMk measurable_const))).aemeasurable)
    rw [mul_comm (v (cutoffDiffeo d R t y)), ENNReal.ofReal_mul hvy_nn, h2_eq,
      ofReal_integral_eq_lintegral_ofReal h2_int ((ae_ne_zero_euc hn).mono fun x hx0 ↦
        mul_nonneg (Real.rpow_nonneg (hu_pos x hx0).le _) (herbstKernel_nonneg γ x _)),
      lintegral_comp_cutoffDiffeo hn hd hR_pos ht hk_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((ae_ne_zero_euc hn).mono fun ξ hξ0 ↦ ?_)
    have hψξ0 : cutoffDiffeo d R t ξ ≠ 0 := cutoffDiffeo_ne_zero d R t hξ0
    have huψ_nn : 0 ≤ u (cutoffDiffeo d R t ξ) ^ q₁ :=
      Real.rpow_nonneg (hu_pos (cutoffDiffeo d R t ξ) hψξ0).le q₁
    dsimp only [Φ₂]
    rw [← ENNReal.ofReal_mul (mul_nonneg huψ_nn (herbstKernel_nonneg γ _ _)),
      ← ENNReal.ofReal_mul hvy_nn]
    congr 1; ring
  have hS_meas : MeasurableSet (badPairSet n d R) :=
    ((measurableSet_closedAnnulus n _ _).prod (measurableSet_closedAnnulus n _ _)).compl
  have hE_lt_top : (∫⁻ p in badPairSet n d R, Φ₁ p ∂(volume.prod volume)) < ⊤ :=
    (setLIntegral_le_lintegral _ _).trans_lt (hG₁_prod ▸ ENNReal.ofReal_lt_top)
  let C₁ := kernelPerturbConst n γ; have hC₁_pos := kernelPerturbConst_pos n hγ1 hγn
  have hpt_ae : ∀ᵐ p ∂(volume.prod volume),
      Φ₂ p ≤ Φ₁ p +
          (badPairSet n d R).indicator (fun q ↦ ENNReal.ofReal (C₁ * |t|) * Φ₁ q) p ∧
        Φ₁ p ≤ Φ₂ p +
          (badPairSet n d R).indicator (fun q ↦ ENNReal.ofReal (C₁ * |t|) * Φ₁ q) p := by
    filter_upwards [ae_prod_ne_diag_zero hn] with p ⟨hp1, hp2, hp12⟩
    obtain ⟨hgood, hbad⟩ := cutoffKernel_perturbation_bound hγ1 hγn hd hR ht hp2 hp12
    have hψ10 : cutoffDiffeo d R t p.1 ≠ 0 := cutoffDiffeo_ne_zero d R t hp1
    have huψ_nn : 0 ≤ u (cutoffDiffeo d R t p.1) ^ q₁ :=
      Real.rpow_nonneg (hu_pos (cutoffDiffeo d R t p.1) hψ10).le q₁
    have hvp_nn := Real.rpow_nonneg (hv_pos p.2 hp2).le q₂
    have hK_nn := herbstKernel_nonneg γ p.1 p.2
    have hN_nn : 0 ≤ herbstKernel γ (cutoffDiffeo d R t p.1) (cutoffDiffeo d R t p.2) *
        cutoffJacobian d R t p.1 := mul_nonneg (herbstKernel_nonneg _ _ _)
      (by linarith [(cutoffJacobian_bounds hd hR_pos ht p.1).1])
    by_cases hpS : p ∈ badPairSet n d R
    · simp only [hpS, indicator_of_mem, Φ₁, Φ₂]
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg huψ_nn hvp_nn) hK_nn)
          (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg huψ_nn hvp_nn) hK_nn)),
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg huψ_nn hvp_nn) hN_nn)
          (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg huψ_nn hvp_nn) hK_nn))]
      have habs := abs_le.1 hbad
      refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
      · have hm := mul_le_mul_of_nonneg_left (by linarith :
          herbstKernel γ (cutoffDiffeo d R t p.1) (cutoffDiffeo d R t p.2) *
            cutoffJacobian d R t p.1 ≤ herbstKernel γ p.1 p.2 + C₁ * |t| * herbstKernel γ p.1 p.2)
          (mul_nonneg huψ_nn hvp_nn)
        linarith
      · have hm := mul_le_mul_of_nonneg_left (by linarith :
          herbstKernel γ p.1 p.2 ≤ herbstKernel γ (cutoffDiffeo d R t p.1)
            (cutoffDiffeo d R t p.2) * cutoffJacobian d R t p.1 +
              C₁ * |t| * herbstKernel γ p.1 p.2) (mul_nonneg huψ_nn hvp_nn)
        linarith
    · have hp_good : p.1 ∈ closedAnnulus n (2 * d) R ∧ p.2 ∈ closedAnnulus n (2 * d) R := by
        simpa [badPairSet, and_assoc] using hpS
      simp only [hpS, not_false_eq_true, indicator_of_notMem, add_zero, Φ₁, Φ₂,
        hgood hp_good.1 hp_good.2, le_rfl, and_self]
  have hind_int : (∫⁻ p, (badPairSet n d R).indicator
      (fun q ↦ ENNReal.ofReal (C₁ * |t|) * Φ₁ q) p ∂(volume.prod volume)) =
      ENNReal.ofReal (C₁ * |t| * remTerm γ q₁ q₂ u v d R t) := by
    have hE_eq : (∫⁻ a in badPairSet n d R, Φ₁ a ∂(volume.prod volume)) =
        ENNReal.ofReal (remTerm γ q₁ q₂ u v d R t) := by
      dsimp only [remTerm, Φ₁]; exact (ENNReal.ofReal_toReal hE_lt_top.ne).symm
    rw [lintegral_indicator hS_meas, lintegral_const_mul'' _ hΦ₁_meas.restrict, hE_eq,
      ← ENNReal.ofReal_mul (mul_nonneg hC₁_pos.le (abs_nonneg t))]
  have hrem_nn : 0 ≤ remTerm γ q₁ q₂ u v d R t := ENNReal.toReal_nonneg
  have h_enn1 :
      ENNReal.ofReal G₂_val ≤ ENNReal.ofReal (G₁_val + C₁ * |t| * remTerm γ q₁ q₂ u v d R t) :=
    calc ENNReal.ofReal G₂_val = ∫⁻ p, Φ₂ p ∂(volume.prod volume) := hG₂_prod
      _ ≤ ∫⁻ p, Φ₁ p + (badPairSet n d R).indicator
            (fun q ↦ ENNReal.ofReal (C₁ * |t|) * Φ₁ q) p ∂(volume.prod volume) :=
          lintegral_mono_ae (hpt_ae.mono fun p hp ↦ hp.1)
      _ = (∫⁻ p, Φ₁ p ∂(volume.prod volume)) + ∫⁻ p, (badPairSet n d R).indicator
            (fun q ↦ ENNReal.ofReal (C₁ * |t|) * Φ₁ q) p ∂(volume.prod volume) :=
          lintegral_add_left' hΦ₁_meas _
      _ = ENNReal.ofReal G₁_val + ENNReal.ofReal (C₁ * |t| * remTerm γ q₁ q₂ u v d R t) := by
          rw [← hG₁_prod, hind_int]
      _ = ENNReal.ofReal (G₁_val + C₁ * |t| * remTerm γ q₁ q₂ u v d R t) :=
          (ENNReal.ofReal_add hG₁_nn (mul_nonneg (by positivity) hrem_nn)).symm
  have h_enn2 :
      ENNReal.ofReal G₁_val ≤ ENNReal.ofReal (G₂_val + C₁ * |t| * remTerm γ q₁ q₂ u v d R t) :=
    calc ENNReal.ofReal G₁_val = ∫⁻ p, Φ₁ p ∂(volume.prod volume) := hG₁_prod
      _ ≤ ∫⁻ p, Φ₂ p + (badPairSet n d R).indicator
            (fun q ↦ ENNReal.ofReal (C₁ * |t|) * Φ₁ q) p ∂(volume.prod volume) :=
          lintegral_mono_ae (hpt_ae.mono fun p hp ↦ hp.2)
      _ = (∫⁻ p, Φ₂ p ∂(volume.prod volume)) + ∫⁻ p, (badPairSet n d R).indicator
            (fun q ↦ ENNReal.ofReal (C₁ * |t|) * Φ₁ q) p ∂(volume.prod volume) :=
          lintegral_add_left' hΦ₂_meas _
      _ = ENNReal.ofReal G₂_val + ENNReal.ofReal (C₁ * |t| * remTerm γ q₁ q₂ u v d R t) := by
          rw [← hG₂_prod, hind_int]
      _ = ENNReal.ofReal (G₂_val + C₁ * |t| * remTerm γ q₁ q₂ u v d R t) :=
          (ENNReal.ofReal_add hG₂_nn (mul_nonneg (by positivity) hrem_nn)).symm
  have hr1 : G₂_val ≤ G₁_val + C₁ * |t| * remTerm γ q₁ q₂ u v d R t :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hG₁_nn (mul_nonneg (by positivity) hrem_nn))).1
      h_enn1
  have hr2 : G₁_val ≤ G₂_val + C₁ * |t| * remTerm γ q₁ q₂ u v d R t :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hG₂_nn (mul_nonneg (by positivity) hrem_nn))).1
      h_enn2
  change |G₂_val - G₁_val| ≤ C₁ * |t| * remTerm γ q₁ q₂ u v d R t
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma tendsto_remTerm_seq_zero {n : ℕ} (hn : 1 ≤ n) {γ q₁ q₂ d R : ℝ} (hq₁0 : 0 < q₁)
    (hd : 0 < d) (hR : 8 * d < R) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u {(0 : EuclideanSpace ℝ (Fin n))}ᶜ) (hv_meas : AEMeasurable v volume)
    (hsol : IsHerbstSystemSolution n γ q₁ q₂ u v)
    (hu_int : Integrable (fun x ↦ u x ^ (q₁ + 1)) volume)
    (hv_int : Integrable (fun y ↦ v y ^ (q₂ + 1)) volume)
    {tSeq : ℕ → ℝ} (ht_bd : ∀ m, |tSeq m| ≤ stepParamBound n)
    (ht_lim : Tendsto tSeq atTop (𝓝 0)) :
    Tendsto (fun m ↦ remTerm γ q₁ q₂ u v d R (tSeq m)) atTop
      (𝓝 (remTerm γ q₁ q₂ u v d R 0)) := by
  have hR_pos : 0 < R := by linarith
  rcases (isHerbstSystemSolution_def n γ q₁ q₂ u v).1 hsol with ⟨hu_pos, hv_pos, _, _⟩
  have hu_meas := ((MemLocLpTop.of_continuousOn hu_cont).aestronglyMeasurable_compl_zero
    hn).aemeasurable
  obtain ⟨_, _, hI_prod⟩ := herbstSystem_energy_identity hn hu_meas hv_meas hsol hu_int hv_int
  let A_big := closedAnnulus n (d / 2) (4 * R)
  obtain ⟨m_u, M_u, hm_u0, hm_le_M, hu_bd⟩ := exists_pos_bounds_on_closedAnnulus hn
    (half_pos hd) (by linarith : d / 2 ≤ 4 * R) hu_cont hu_pos
  let C_u : ℝ := (M_u / m_u) ^ q₁
  have hC_u1 : 1 ≤ C_u := Real.one_le_rpow ((one_le_div hm_u0).2 hm_le_M) hq₁0.le
  let μ_bad := (volume.prod volume :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).restrict (badPairSet n d R)
  let F_m : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun m p ↦
    ENNReal.ofReal (u (cutoffDiffeo d R (tSeq m) p.1) ^ q₁ * v p.2 ^ q₂ * herbstKernel γ p.1 p.2)
  let F_0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (u p.1 ^ q₁ * v p.2 ^ q₂ * herbstKernel γ p.1 p.2)
  let bound : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal C_u * F_0 p
  have hF_meas : ∀ m, AEMeasurable (F_m m) μ_bad := fun m ↦
    (herbstProduct_aemeasurable
      (quasiMeasurePreserving_cutoffDiffeo hn hd hR_pos (ht_bd m)) hu_meas hv_meas).restrict
  have hF0_meas : AEMeasurable F_0 (volume.prod volume) :=
    herbstProduct_aemeasurable (QuasiMeasurePreserving.id _) hu_meas hv_meas
  have h_bound : ∀ m, F_m m ≤ᵐ[μ_bad] bound := fun m ↦ by
    filter_upwards [ae_restrict_of_ae (ae_prod_ne_diag_zero hn)] with p ⟨hp1, hp2, _⟩
    dsimp only [F_m, bound, F_0]; rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu_dom : u (cutoffDiffeo d R (tSeq m) p.1) ^ q₁ ≤ C_u * u p.1 ^ q₁ := by
      by_cases hpK : p.1 ∈ closedAnnulus n d (2 * R)
      · have hψ_mem := (cutoffDiffeo_annulus_props hd hR_pos (ht_bd m)).1 hpK
        have hpA : p.1 ∈ A_big := mem_closedAnnulus.2
          ⟨by linarith [(mem_closedAnnulus.1 hpK).1], by linarith [(mem_closedAnnulus.1 hpK).2]⟩
        have h1 : u (cutoffDiffeo d R (tSeq m) p.1) ^ q₁ ≤ M_u ^ q₁ :=
          Real.rpow_le_rpow (hu_pos _ (cutoffDiffeo_ne_zero d R (tSeq m) hp1)).le
            (hu_bd _ hψ_mem).2 hq₁0.le
        have h2 : M_u ^ q₁ ≤ C_u * u p.1 ^ q₁ := by
          dsimp only [C_u]
          rw [Real.div_rpow (hm_u0.trans_le hm_le_M).le hm_u0.le, div_mul_eq_mul_div,
            le_div_iff₀ (Real.rpow_pos_of_pos hm_u0 q₁)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_u0.le (hu_bd p.1 hpA).1 hq₁0.le)
            (Real.rpow_nonneg (hm_u0.trans_le hm_le_M).le q₁)
        exact h1.trans h2
      · rw [((cutoffDiffeo_annulus_props hd hR_pos (ht_bd m)).2 hpK).2]
        exact le_mul_of_one_le_left (Real.rpow_nonneg (hu_pos p.1 hp1).le q₁) hC_u1
    have hmul := mul_le_mul_of_nonneg_right hu_dom
      (mul_nonneg (Real.rpow_nonneg (hv_pos p.2 hp2).le q₂) (herbstKernel_nonneg γ p.1 p.2))
    linarith
  have h_fin : (∫⁻ p, bound p ∂μ_bad) ≠ ⊤ := by
    dsimp only [bound, μ_bad]; rw [lintegral_const_mul'' _ hF0_meas.restrict]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((setLIntegral_le_lintegral _ _).trans_lt (hI_prod ▸ ENNReal.ofReal_lt_top))).ne
  have h_lim : ∀ᵐ p ∂μ_bad, Tendsto (fun m ↦ F_m m p) atTop (𝓝 (F_0 p)) := by
    filter_upwards [ae_restrict_of_ae (ae_prod_ne_diag_zero hn)] with p ⟨hp1, _, _⟩
    have hψ_tend : Tendsto (fun m ↦ cutoffDiffeo d R (tSeq m) p.1) atTop (𝓝 p.1) := by
      simpa [cutoffDiffeo_apply] using (Real.continuous_exp.continuousAt.tendsto.comp
        (ht_lim.mul_const (radialCutoff d R ‖p.1‖))).smul_const p.1
    have hpow_tend : Tendsto (fun m ↦ u (cutoffDiffeo d R (tSeq m) p.1) ^ q₁)
        atTop (𝓝 (u p.1 ^ q₁)) :=
      ((hu_cont.continuousAt (isOpen_compl_singleton.mem_nhds hp1)).tendsto.comp
        hψ_tend).rpow_const (Or.inl (hu_pos p.1 hp1).ne')
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hpow_tend.mul_const (v p.2 ^ q₂)).mul_const (herbstKernel γ p.1 p.2))
  have hF0_ne_top : (∫⁻ p, F_0 p ∂μ_bad) ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_lt (hI_prod ▸ ENNReal.ofReal_lt_top)).ne
  have hcongr0 : remTerm γ q₁ q₂ u v d R 0 = (∫⁻ p, F_0 p ∂μ_bad).toReal := by
    dsimp only [remTerm, F_0, μ_bad]; simp
  rw [hcongr0]
  exact (ENNReal.tendsto_toReal hF0_ne_top).comp
    (MeasureTheory.tendsto_lintegral_of_dominated_convergence' bound hF_meas h_bound h_fin h_lim)

private lemma tendsto_remTerm_zero_atTop {n : ℕ} (hn : 1 ≤ n) {γ q₁ q₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu_meas : AEMeasurable u volume)
    (hv_meas : AEMeasurable v volume) (hsol : IsHerbstSystemSolution n γ q₁ q₂ u v)
    (hu_int : Integrable (fun x ↦ u x ^ (q₁ + 1)) volume)
    (hv_int : Integrable (fun y ↦ v y ^ (q₂ + 1)) volume) :
    Tendsto (fun k : ℕ ↦ remTerm γ q₁ q₂ u v (dSeq k) (RSeq k) 0) atTop (𝓝 0) := by
  obtain ⟨_, _, hI_prod⟩ := herbstSystem_energy_identity hn hu_meas hv_meas hsol hu_int hv_int
  let F_0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (u p.1 ^ q₁ * v p.2 ^ q₂ * herbstKernel γ p.1 p.2)
  have hF0_meas : AEMeasurable F_0 (volume.prod volume) :=
    herbstProduct_aemeasurable (QuasiMeasurePreserving.id _) hu_meas hv_meas
  let G_k : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun k p ↦ (badPairSet n (dSeq k) (RSeq k)).indicator F_0 p
  have hG_meas : ∀ k, AEMeasurable (G_k k) (volume.prod volume) := fun k ↦
    hF0_meas.indicator
      (((measurableSet_closedAnnulus n _ _).prod (measurableSet_closedAnnulus n _ _)).compl)
  have h_lim : ∀ᵐ p ∂(volume.prod volume), Tendsto (fun k ↦ G_k k p) atTop (𝓝 0) :=
    (ae_prod_ne_diag_zero hn).mono fun p ⟨hp1, hp2, _⟩ ↦ by
      have hev := (dSeq_RSeq_props.2 hp1).and (dSeq_RSeq_props.2 hp2)
      refine tendsto_atTop_of_eventually_const
        (i₀ := (eventually_atTop.1 hev).choose) fun k hk ↦ ?_
      have hmem := (eventually_atTop.1 hev).choose_spec k hk
      exact indicator_of_notMem (by simp [badPairSet, hmem.1, hmem.2]) F_0
  have htend_lint := MeasureTheory.tendsto_lintegral_of_dominated_convergence' F_0 hG_meas
    (fun _ ↦ .of_forall fun p ↦ indicator_le_self _ _ p)
    (hI_prod ▸ ENNReal.ofReal_lt_top).ne h_lim
  rw [lintegral_zero] at htend_lint
  have hcongr : (fun k ↦ remTerm γ q₁ q₂ u v (dSeq k) (RSeq k) 0) =
      fun k ↦ (∫⁻ p, G_k k p ∂(volume.prod volume)).toReal := funext fun k ↦ by
    have hS : MeasurableSet (badPairSet n (dSeq k) (RSeq k)) :=
      ((measurableSet_closedAnnulus n _ _).prod (measurableSet_closedAnnulus n _ _)).compl
    dsimp only [remTerm, G_k, F_0]; simp [lintegral_indicator hS]
  rw [hcongr, ← ENNReal.toReal_zero]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_lint

private lemma deriv_eq_of_le_bound {G B : ℝ → ℝ} {t₀ D B' I₀ : ℝ} (ht₀ : 0 < t₀)
    (hG0 : G 0 = I₀) (hB0 : B 0 = I₀) (hle : ∀ t, |t| ≤ t₀ → G t ≤ B t)
    (hDG : HasDerivAt G D 0) (hDB : HasDerivAt B B' 0) : D = B' := by
  have hmin : IsLocalMin (fun t ↦ B t - G t) 0 :=
    Filter.eventually_of_mem (Icc_mem_nhds (by linarith : -t₀ < 0) ht₀) fun t ht ↦ by
      dsimp only; rw [hB0, hG0, sub_self]; linarith [hle t (abs_le.2 ht)]
  linarith [hmin.hasDerivAt_eq_zero (hDB.sub hDG)]

private lemma squeeze_deriv_diff_le {G₁ G₂ B₁ B₂ E : ℝ → ℝ} {t₀ B₁' B₂' C₁ I₀ : ℝ} (ht₀ : 0 < t₀)
    (_hC₁ : 0 ≤ C₁) (hG₁0 : G₁ 0 = I₀) (hG₂0 : G₂ 0 = I₀) (hB₁0 : B₁ 0 = I₀) (hB₂0 : B₂ 0 = I₀)
    (hG₁_le : ∀ t, |t| ≤ t₀ → G₁ t ≤ B₁ t) (hG₂_le : ∀ t, |t| ≤ t₀ → G₂ t ≤ B₂ t)
    (hDB₁ : HasDerivAt B₁ B₁' 0) (hDB₂ : HasDerivAt B₂ B₂' 0)
    (hdiff : ∀ t, |t| ≤ t₀ → |G₂ t - G₁ t| ≤ C₁ * |t| * E t)
    (hE_seq : ∀ tSeq : ℕ → ℝ, (∀ m, |tSeq m| ≤ t₀) → Tendsto tSeq atTop (𝓝 0) →
      Tendsto (fun m ↦ E (tSeq m)) atTop (𝓝 (E 0)))
    (h_case : (∃ D₂, HasDerivAt G₂ D₂ 0) ∨ (∃ D₁, HasDerivAt G₁ D₁ 0)) :
    B₂' - B₁' ≤ C₁ * E 0 := by
  let tPos : ℕ → ℝ := fun m ↦ t₀ / ((m : ℝ) + 2)
  have htPos_gt : ∀ m, 0 < tPos m := fun m ↦ div_pos ht₀ (by positivity)
  have htPos_abs : ∀ m, |tPos m| ≤ t₀ := fun m ↦ by
    rw [abs_of_pos (htPos_gt m)]
    exact div_le_self ht₀.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have htPos_lim0 : Tendsto tPos atTop (𝓝 0) := by
    simpa [tPos] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htPos_nhdsNe : Tendsto tPos atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tPos htPos_lim0
      (.of_forall fun m ↦ (htPos_gt m).ne')
  rcases h_case with ⟨D₂, hDG₂⟩ | ⟨D₁, hDG₁⟩
  · have hD₂_eq : D₂ = B₂' := deriv_eq_of_le_bound ht₀ hG₂0 hB₂0 hG₂_le hDG₂ hDB₂
    have h1_lim : Tendsto (fun m ↦ (tPos m)⁻¹ * (G₂ (tPos m) - I₀)) atTop (𝓝 B₂') := by
      rw [← hD₂_eq, ← hG₂0]
      simpa [smul_eq_mul, Function.comp_def] using
        (hasDerivAt_iff_tendsto_slope_zero.1 hDG₂).comp htPos_nhdsNe
    have hb1_lim : Tendsto (fun m ↦ (tPos m)⁻¹ * (B₁ (tPos m) - I₀)) atTop (𝓝 B₁') := by
      rw [← hB₁0]
      simpa [smul_eq_mul, Function.comp_def] using
        (hasDerivAt_iff_tendsto_slope_zero.1 hDB₁).comp htPos_nhdsNe
    have h2_lim := hb1_lim.add ((hE_seq tPos htPos_abs htPos_lim0).const_mul C₁)
    have hle_m : ∀ m, (tPos m)⁻¹ * (G₂ (tPos m) - I₀) ≤
        (tPos m)⁻¹ * (B₁ (tPos m) - I₀) + C₁ * E (tPos m) := fun m ↦ by
      have hp := htPos_gt m; have hd_m := (abs_le.1 (hdiff (tPos m) (htPos_abs m))).2
      rw [abs_of_pos hp] at hd_m; have hb_m := hG₁_le (tPos m) (htPos_abs m)
      calc (tPos m)⁻¹ * (G₂ (tPos m) - I₀)
          ≤ (tPos m)⁻¹ * ((B₁ (tPos m) - I₀) + C₁ * tPos m * E (tPos m)) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hp.le)
        _ = (tPos m)⁻¹ * (B₁ (tPos m) - I₀) + C₁ * E (tPos m) := by field_simp [hp.ne']
    linarith [le_of_tendsto_of_tendsto h1_lim h2_lim (.of_forall hle_m)]
  · have hD₁_eq : D₁ = B₁' := deriv_eq_of_le_bound ht₀ hG₁0 hB₁0 hG₁_le hDG₁ hDB₁
    let tNeg : ℕ → ℝ := fun m ↦ -tPos m
    have htNeg_abs : ∀ m, |tNeg m| ≤ t₀ := fun m ↦ by rw [abs_neg]; exact htPos_abs m
    have htNeg_lim0 : Tendsto tNeg atTop (𝓝 0) := by simpa [tNeg] using htPos_lim0.neg
    have htNeg_nhdsNe : Tendsto tNeg atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tNeg htNeg_lim0
        (.of_forall fun m ↦ neg_ne_zero.2 (htPos_gt m).ne')
    have hb2_lim : Tendsto (fun m ↦ (tNeg m)⁻¹ * (B₂ (tNeg m) - I₀)) atTop (𝓝 B₂') := by
      rw [← hB₂0]
      simpa [smul_eq_mul, Function.comp_def] using
        (hasDerivAt_iff_tendsto_slope_zero.1 hDB₂).comp htNeg_nhdsNe
    have h1_lim := hb2_lim.sub ((hE_seq tNeg htNeg_abs htNeg_lim0).const_mul C₁)
    have h2_lim : Tendsto (fun m ↦ (tNeg m)⁻¹ * (G₁ (tNeg m) - I₀)) atTop (𝓝 B₁') := by
      rw [← hD₁_eq, ← hG₁0]
      simpa [smul_eq_mul, Function.comp_def] using
        (hasDerivAt_iff_tendsto_slope_zero.1 hDG₁).comp htNeg_nhdsNe
    have hle_m : ∀ m, (tNeg m)⁻¹ * (B₂ (tNeg m) - I₀) - C₁ * E (tNeg m) ≤
        (tNeg m)⁻¹ * (G₁ (tNeg m) - I₀) := fun m ↦ by
      have hp := htPos_gt m; have hd_m := (abs_le.1 (hdiff (tNeg m) (htNeg_abs m))).1
      rw [abs_neg, abs_of_pos hp] at hd_m; have hb_m := hG₂_le (tNeg m) (htNeg_abs m)
      have hdiv := mul_le_mul_of_nonpos_left
        (by linarith : G₁ (tNeg m) - I₀ ≤ (B₂ (tNeg m) - I₀) + C₁ * tPos m * E (tNeg m))
        (inv_nonpos.2 (neg_nonpos.2 hp.le) : (tNeg m)⁻¹ ≤ 0)
      rwa [show (tNeg m)⁻¹ * ((B₂ (tNeg m) - I₀) + C₁ * tPos m * E (tNeg m)) =
        (tNeg m)⁻¹ * (B₂ (tNeg m) - I₀) - C₁ * E (tNeg m) by
          dsimp only [tNeg]; field_simp [hp.ne']; ring] at hdiv
    linarith [le_of_tendsto_of_tendsto h1_lim h2_lim (.of_forall hle_m)]

/-- Any positive solution $(u, v)$ of the Herbst-type integral system on $\mathbb{R}^n \setminus
\{0\}$ with $1 \le n$, $1 < \gamma < n$, and $\min\{q_1, q_2\} > 0$ that is differentiable on
$\mathbb{R}^n \setminus \{0\}$ and satisfies either
$(u, v) \in (L^{q_1 + 1}(\mathbb{R}^n) \cap L^s(\mathbb{R}^n)) \times L^{q_2 + 1}(\mathbb{R}^n)$
for some $s > n q_1 / (\gamma - 1)$ or
$(u, v) \in L^{q_1 + 1}(\mathbb{R}^n) \times (L^{q_2 + 1}(\mathbb{R}^n) \cap L^s(\mathbb{R}^n))$
for some $s > n q_2 / (\gamma - 1)$ must satisfy the critical scaling relation $q_1 q_2 = 1$. -/
theorem herbst_system_critical_of_integrable {n : ℕ} {γ q₁ q₂ : ℝ}
    (hn : 1 ≤ n) (hγ1 : 1 < γ) (hγn : γ < (n : ℝ)) (hq₁0 : 0 < q₁) (hq₂0 : 0 < q₂)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_diff : DifferentiableOn ℝ u {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hv_diff : DifferentiableOn ℝ v {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hsol : IsHerbstSystemSolution n γ q₁ q₂ u v)
    (hLp : (∃ s > (n : ℝ) * q₁ / (γ - 1),
        MemLp u (ENNReal.ofReal (q₁ + 1)) volume ∧
        MemLp u (ENNReal.ofReal s) volume ∧
        MemLp v (ENNReal.ofReal (q₂ + 1)) volume) ∨
      (∃ s > (n : ℝ) * q₂ / (γ - 1),
        MemLp u (ENNReal.ofReal (q₁ + 1)) volume ∧
        MemLp v (ENNReal.ofReal (q₂ + 1)) volume ∧
        MemLp v (ENNReal.ofReal s) volume)) :
    q₁ * q₂ = 1 := by
  have hu_cont : ContinuousOn u {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := hu_diff.continuousOn
  have hv_cont : ContinuousOn v {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := hv_diff.continuousOn
  have hu_loc := MemLocLpTop.of_continuousOn hu_cont
  have hv_loc := MemLocLpTop.of_continuousOn hv_cont
  have hbounds := pos_herbstSystemSolution_exponent_bounds hn (zero_lt_one.trans hγ1) hγn
    hq₁0 hq₂0 hu_loc hv_loc hsol
  rcases (isHerbstSystemSolution_def n γ q₁ q₂ u v).1 hsol with ⟨hu_pos, hv_pos, _, _⟩
  have hu_meas := (hu_loc.aestronglyMeasurable_compl_zero hn).aemeasurable
  have hv_meas := (hv_loc.aestronglyMeasurable_compl_zero hn).aemeasurable
  have hLp_base : MemLp u (ENNReal.ofReal (q₁ + 1)) volume ∧
      MemLp v (ENNReal.ofReal (q₂ + 1)) volume := by
    rcases hLp with ⟨_, _, h1, _, h2⟩ | ⟨_, _, h1, h2, _⟩ <;> exact ⟨h1, h2⟩
  have hu_int := integrable_rpow_of_memLp hn (by linarith) hu_pos hLp_base.1
  have hv_int := integrable_rpow_of_memLp hn (by linarith) hv_pos hLp_base.2
  obtain ⟨hI₀_pos, hI_eq, _⟩ := herbstSystem_energy_identity hn hu_meas hv_meas hsol hu_int hv_int
  let I₀ : ℝ := ∫ x, u x ^ (q₁ + 1); have hIv_pos : 0 < ∫ y, v y ^ (q₂ + 1) := hI_eq ▸ hI₀_pos
  let w_u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x ^ (q₁ + 1)
  let w_v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v y ^ (q₂ + 1)
  let α₁ : ℝ := 1 / (q₁ + 1); let β₁ : ℝ := -q₁
  let α₂ : ℝ := q₂ / (q₂ + 1); let β₂ : ℝ := -1 / q₂
  let B₁'_seq : ℕ → ℝ := fun k ↦ α₁ * β₁ * ∫ x, w_u x *
    ((n : ℝ) * radialCutoff (dSeq k) (RSeq k) ‖x‖ + ‖x‖ * radialCutoffDeriv (dSeq k) (RSeq k) ‖x‖)
  let B₂'_seq : ℕ → ℝ := fun k ↦ α₂ * β₂ * ∫ y, w_v y *
    ((n : ℝ) * radialCutoff (dSeq k) (RSeq k) ‖y‖ + ‖y‖ * radialCutoffDeriv (dSeq k) (RSeq k) ‖y‖)
  let C₁ : ℝ := kernelPerturbConst n γ; have hC₁_pos : 0 < C₁ := kernelPerturbConst_pos n hγ1 hγn
  have hstep_k : ∀ k : ℕ,
      B₂'_seq k - B₁'_seq k ≤ C₁ * remTerm γ q₁ q₂ u v (dSeq k) (RSeq k) 0 := fun k ↦ by
    obtain ⟨hd, h8R⟩ := dSeq_RSeq_props (n := n).1 k; have hR_pos : 0 < RSeq k := by linarith
    let d := dSeq k; let R := RSeq k
    let G₁ : ℝ → ℝ := fun t ↦ ∫ ξ, u (cutoffDiffeo d R t ξ) ^ q₁ * u ξ
    let G₂ : ℝ → ℝ := fun t ↦ ∫ y, v (cutoffDiffeo d R t y) * v y ^ q₂
    let B₁ : ℝ → ℝ := holderBound w_u α₁ β₁ d R; let B₂ : ℝ → ℝ := holderBound w_v α₂ β₂ d R
    have hG₁0 : G₁ 0 = I₀ := by
      dsimp only [G₁, I₀]
      exact integral_congr_ae ((ae_ne_zero_euc hn).mono fun x hx0 ↦ by
        simp [Real.rpow_add_one (hu_pos x hx0).ne' q₁])
    have hG₂0 : G₂ 0 = I₀ := by
      dsimp only [G₂, I₀]; rw [hI_eq]
      exact integral_congr_ae ((ae_ne_zero_euc hn).mono fun y hy0 ↦ by
        simp [Real.rpow_add_one (hv_pos y hy0).ne' q₂, mul_comm])
    obtain ⟨hB₁0, hDB₁⟩ := hasDerivAt_holderBound_zero (α := α₁) (β := β₁) hd hR_pos hu_int hI₀_pos
    obtain ⟨hB₂0, hDB₂⟩ := hasDerivAt_holderBound_zero (α := α₂) (β := β₂) hd hR_pos hv_int hIv_pos
    rw [← hI_eq] at hB₂0
    have hG₁_le : ∀ t, |t| ≤ stepParamBound n → G₁ t ≤ B₁ t := fun t ht ↦ by
      have h := (cutoff_holder_upper_bound hn hd hR_pos ht hq₁0 zero_lt_one hu_meas hu_pos
        hu_int).2
      have hcongr : (∫ ξ, u (cutoffDiffeo d R t ξ) ^ q₁ * u ξ ^ (1 : ℝ)) = G₁ t :=
        integral_congr_ae (.of_forall fun ξ ↦ by simp)
      have hb_eq : holderBound (fun x ↦ u x ^ (q₁ + 1)) (1 / (q₁ + 1)) (-q₁ / 1) d R t =
          B₁ t := by dsimp only [B₁, α₁, β₁, w_u]; rw [div_one]
      rwa [hcongr, hb_eq] at h
    have hG₂_le : ∀ t, |t| ≤ stepParamBound n → G₂ t ≤ B₂ t := fun t ht ↦ by
      have hv_int' : Integrable (fun y ↦ v y ^ (1 + q₂)) volume :=
        hv_int.congr (.of_forall fun y ↦ by rw [add_comm])
      have h := (cutoff_holder_upper_bound hn hd hR_pos ht zero_lt_one hq₂0 hv_meas hv_pos
        hv_int').2
      have hcongr : (∫ y, v (cutoffDiffeo d R t y) ^ (1 : ℝ) * v y ^ q₂) = G₂ t :=
        integral_congr_ae (.of_forall fun y ↦ by simp)
      have hb_eq : holderBound (fun y ↦ v y ^ (1 + q₂)) (q₂ / (1 + q₂)) (-1 / q₂) d R t =
          B₂ t := by
        dsimp only [B₂, α₂, β₂, w_v, holderBound, jacobianMoment]; simp_rw [add_comm 1 q₂]
      rwa [hcongr, hb_eq] at h
    have hcase_deriv : (∃ D₂, HasDerivAt G₂ D₂ 0) ∨ (∃ D₁, HasDerivAt G₁ D₁ 0) := by
      rcases hLp with ⟨s, hs, _, hu_s, _⟩ | ⟨s, hs, _, _, hv_s⟩
      · left
        have hv_lip := (uv_lipschitzOn_closedAnnulus hn hγ1 hγn hq₁0 hq₂0 (half_pos hd)
          (by linarith : d / 2 ≤ 4 * R) hu_cont hv_cont hsol).1 hs hu_s
        obtain ⟨D₂, hD₂⟩ := exists_hasDerivAt_cutoff_integral_zero hn hd h8R zero_lt_one hq₂0
          hv_diff hv_pos (hv_int.congr (.of_forall fun y ↦ by rw [add_comm])) hv_lip
        exact ⟨D₂, hD₂.congr_of_eventuallyEq (.of_forall fun t ↦
          integral_congr_ae (.of_forall fun y ↦ by dsimp only [G₂, d, R]; simp))⟩
      · right
        have hu_lip := (uv_lipschitzOn_closedAnnulus hn hγ1 hγn hq₁0 hq₂0 (half_pos hd)
          (by linarith : d / 2 ≤ 4 * R) hu_cont hv_cont hsol).2 hs hv_s
        obtain ⟨D₁, hD₁⟩ := exists_hasDerivAt_cutoff_integral_zero hn hd h8R hq₁0 zero_lt_one
          hu_diff hu_pos hu_int hu_lip
        exact ⟨D₁, hD₁.congr_of_eventuallyEq (.of_forall fun t ↦
          integral_congr_ae (.of_forall fun ξ ↦ by dsimp only [G₁, d, R]; simp))⟩
    exact squeeze_deriv_diff_le (stepParamBound_props n).1 hC₁_pos.le hG₁0 hG₂0 hB₁0 hB₂0
      hG₁_le hG₂_le hDB₁ hDB₂ (fun t ht ↦ double_integral_comparison hn hγ1 hγn hq₁0 hq₂0 hd h8R
        ht hu_meas hv_meas hsol hu_int hv_int) (fun tSeq ht_bd ht_lim ↦
        tendsto_remTerm_seq_zero hn hq₁0 hd h8R hu_cont hv_meas hsol hu_int hv_int ht_bd ht_lim)
      hcase_deriv
  have htend_B₁ := tendsto_holderBound_deriv_seq hn α₁ β₁ hu_int
  have htend_B₂ := tendsto_holderBound_deriv_seq hn α₂ β₂ hv_int; rw [← hI_eq] at htend_B₂
  have htend_rem :=
    (tendsto_remTerm_zero_atTop hn hu_meas hv_meas hsol hu_int hv_int).const_mul C₁
  rw [mul_zero] at htend_rem
  have hlim_ineq :=
    le_of_tendsto_of_tendsto (htend_B₂.sub htend_B₁) htend_rem (.of_forall hstep_k)
  have halg : α₂ * β₂ * (n : ℝ) * I₀ - α₁ * β₁ * (n : ℝ) * I₀ =
      (n : ℝ) * I₀ * (q₁ * q₂ - 1) / ((q₁ + 1) * (q₂ + 1)) := by
    dsimp only [α₁, β₁, α₂, β₂]; have h1 : q₁ + 1 ≠ 0 := by linarith
    have h2 : q₂ + 1 ≠ 0 := by linarith
    field_simp [hq₁0.ne', hq₂0.ne', h1, h2]; ring
  rw [halg] at hlim_ineq
  have hden_pos : 0 < (q₁ + 1) * (q₂ + 1) := by positivity
  have hnum_le : (n : ℝ) * I₀ * (q₁ * q₂ - 1) ≤ 0 := by
    have := mul_le_mul_of_nonneg_right hlim_ineq hden_pos.le
    rwa [div_mul_cancel₀ _ hden_pos.ne', zero_mul] at this
  have hpos_prod : 0 < (n : ℝ) * I₀ := mul_pos (by linarith) hI₀_pos
  exact le_antisymm (by nlinarith) hbounds.1

/-- Equivalent criticality formulation: under the hypotheses of
`herbst_system_critical_of_integrable`, the exponents $(q_1, q_2)$ satisfy
`IsHerbstCritical q₁ q₂` ($1 / (q_1 + 1) + 1 / (q_2 + 1) = 1$). -/
theorem herbst_system_isHerbstCritical_of_integrable {n : ℕ} {γ q₁ q₂ : ℝ}
    (hn : 1 ≤ n) (hγ1 : 1 < γ) (hγn : γ < (n : ℝ)) (hq₁0 : 0 < q₁) (hq₂0 : 0 < q₂)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_diff : DifferentiableOn ℝ u {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hv_diff : DifferentiableOn ℝ v {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hsol : IsHerbstSystemSolution n γ q₁ q₂ u v)
    (hLp : (∃ s > (n : ℝ) * q₁ / (γ - 1),
        MemLp u (ENNReal.ofReal (q₁ + 1)) volume ∧
        MemLp u (ENNReal.ofReal s) volume ∧
        MemLp v (ENNReal.ofReal (q₂ + 1)) volume) ∨
      (∃ s > (n : ℝ) * q₂ / (γ - 1),
        MemLp u (ENNReal.ofReal (q₁ + 1)) volume ∧
        MemLp v (ENNReal.ofReal (q₂ + 1)) volume ∧
        MemLp v (ENNReal.ofReal s) volume)) :
    IsHerbstCritical q₁ q₂ :=
  (isHerbstCritical_iff_mul_eq_one (by linarith) (by linarith)).2
    (herbst_system_critical_of_integrable hn hγ1 hγn hq₁0 hq₂0 hu_diff hv_diff hsol hLp)

end Papers.arxiv_2607_05928

end
