module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Power, "Robustness of random-walk
   Metropolis for steep potentials", arXiv:2608.20279, https://arxiv.org/abs/2608.20279v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20279.ExamplesPower

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regularized Power Potential (Example 11) and Separable Power Potential (Example 10)

Formalization of Examples 10 and 11 from Section 3.3 of Sam Power,
*Robustness of random-walk Metropolis for steep potentials* (`arXiv:2608.20279`):

- **Example 11** (`regPowerPotential`, $\widetilde{U}_p(x) = (1 + \|x\|^2)^{p/2}$ for $p > 2$):
  exact first and second Fréchet derivatives, operator norm bound
  $\|\nabla^2 \widetilde{U}_p(x)\|_{\mathrm{op}} \le p (p - 1) (1 + \|x\|^2)^{(p - 2)/2}$,
  $(L_{0, p}, L_{\beta, p}, \beta)$-smoothness with $\beta = (p - 2)/(p - 1)$,
  $L_{0, p} = p (p - 1) 2^{(p - 2)/2}$, and $L_{\beta, p} = (p - 1) p^{1 - \beta} 2^{\beta / 2}$
  (`isCurvatureForceSmooth_regPowerPotential`), and uniform acceptance at scale
  $\sigma = \eta(\beta, c_{d,\delta}) \min\{(L_{0,p} d)^{-1/2}, (L_{\beta, p} d)^{-(p - 1)/p}\}$
  (`regPowerPotential_acceptance_bound`).
- **Example 10** (`sepPowerPotential`, $U^{\mathrm{sep}}_p(x) = p^{-1} \sum_{i=1}^d |x_i|^p$ for
  $p > 2$):
  - Curvature-force smoothness with $G(s) = (p - 1) s^{(p - 2)/(p - 1)}$
    (`isCurvatureForceSmooth_sepPowerPotential`).
  - Coordinatewise second-order Taylor increment bound
    $\underline{\Delta}_\sigma(x, z) \le -\sigma |\langle \nabla U^{\mathrm{sep}}_p(x), z \rangle|
    + R_p(x, \sigma z)$ (`sepPowerPotential_antipodal_increment_le`) and nonasymptotic,
    state- and dimension-uniform acceptance lower bound
    $\underline{\alpha}_{\ell d^{-1/2}} \ge \frac{1}{8} \exp(-C_p \ell^p)$ at the classical
    product-target scaling $\sigma = \ell d^{-1/2}$
    (`sepPowerPotential_optimal_scaling_acceptance_bound`).

## Main declarations

- `Papers.arxiv_2608_20279.regPowerPotential`,
  `Papers.arxiv_2608_20279.isCurvatureForceSmooth_regPowerPotential`,
  `Papers.arxiv_2608_20279.regPowerPotential_acceptance_bound`.
- `Papers.arxiv_2608_20279.sepPowerPotential`,
  `Papers.arxiv_2608_20279.isCurvatureForceSmooth_sepPowerPotential`,
  `Papers.arxiv_2608_20279.sepPowerRemainder`,
  `Papers.arxiv_2608_20279.sepPowerPotential_antipodal_increment_le`,
  `Papers.arxiv_2608_20279.sepPowerPotential_optimal_scaling_acceptance_bound`.

## Source correspondence

- `steep_rwm_arxiv.tex`:
  - Example 10 (lines 685–721): `sepPowerPotential`,
    `isCurvatureForceSmooth_sepPowerPotential`, `sepPowerRemainder`,
    `sepPowerPotential_antipodal_increment_le`,
    `sepPowerPotential_optimal_scaling_acceptance_bound`.
  - Example 11 (lines 725–743): `regPowerPotential`,
    `isCurvatureForceSmooth_regPowerPotential`, `regPowerPotential_acceptance_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_20279

/-! ### Example 11: Regularized power potential $\widetilde{U}_p(x) = (1 + \|x\|^2)^{p/2}$ -/

/-- Regularized power potential $\widetilde{U}_p(x) := (1 + \|x\|^2)^{p/2}$ on a real Hilbert
space $E$. -/
def regPowerPotential {E : Type*} [NormedAddCommGroup E] (p : ℝ) (x : E) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (p / 2)

/-- First Fréchet derivative of `regPowerPotential p`:
$D \widetilde{U}_p(x)(v) = p (1 + \|x\|^2)^{(p - 2)/2} \langle x, v \rangle$. -/
theorem hasFDerivAt_regPowerPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) (x : E) :
    HasFDerivAt (regPowerPotential p)
      ((p * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2)) • innerSL ℝ x) x := by
  have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hbase : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [← h2, Nat.cast_smul_eq_nsmul]
    simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)
  have hpow := hbase.rpow_const (p := p / 2) (Or.inl h1.ne')
  refine hpow.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hexp : p / 2 - 1 = (p - 2) / 2 := by ring
  rw [hexp]
  ring

/-- Gradient of `regPowerPotential p`:
$\nabla \widetilde{U}_p(x) = p (1 + \|x\|^2)^{(p - 2)/2} x$. -/
theorem gradient_regPowerPotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (p : ℝ) (x : E) :
    gradient (regPowerPotential p) x = (p * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2)) • x := by
  dsimp only [gradient]
  rw [(hasFDerivAt_regPowerPotential p x).fderiv, map_smul]
  congr 1
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- Second Fréchet derivative of `regPowerPotential p`:
$D^2 \widetilde{U}_p(x)(h, v) = p (1 + \|x\|^2)^{(p - 2)/2} \langle h, v \rangle +
  p (p - 2) (1 + \|x\|^2)^{(p - 4)/2} \langle x, h \rangle \langle x, v \rangle$. -/
def regPowerHessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (x : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  let innerL : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ
  (p * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2)) • innerL +
    (p * (p - 2) * (1 + ‖x‖ ^ 2) ^ ((p - 4) / 2)) • ((innerL x).smulRight (innerL x))

theorem norm_regPowerHessian_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 2 < p) (x : E) :
    ‖regPowerHessian p x‖ ≤ p * (p - 1) * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [regPowerHessian, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hih : |⟪h, v⟫| ≤ ‖h‖ * ‖v‖ := abs_real_inner_le_norm h v
  have hixh : |⟪x, h⟫| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm x h
  have hixv : |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have hpow_le : (1 + ‖x‖ ^ 2) ^ ((p - 4) / 2) * (‖x‖ * ‖x‖) ≤
      (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) := by
    calc (1 + ‖x‖ ^ 2) ^ ((p - 4) / 2) * (‖x‖ * ‖x‖)
        ≤ (1 + ‖x‖ ^ 2) ^ ((p - 4) / 2) * (1 + ‖x‖ ^ 2) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg h1.le ((p - 4) / 2))
      _ = (1 + ‖x‖ ^ 2) ^ ((p - 4) / 2 + 1) := (Real.rpow_add h1 _ _).symm
      _ = (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) := by congr 1; ring
  calc |p * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) * ⟪h, v⟫ +
          p * (p - 2) * (1 + ‖x‖ ^ 2) ^ ((p - 4) / 2) * (⟪x, h⟫ * ⟪x, v⟫)|
      ≤ |p * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) * ⟪h, v⟫| +
          |p * (p - 2) * (1 + ‖x‖ ^ 2) ^ ((p - 4) / 2) * (⟪x, h⟫ * ⟪x, v⟫)| :=
        abs_add_le _ _
    _ = p * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) * |⟪h, v⟫| +
          p * (p - 2) * (1 + ‖x‖ ^ 2) ^ ((p - 4) / 2) * (|⟪x, h⟫| * |⟪x, v⟫|) := by
        simp only [abs_mul,
          abs_of_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg h1.le ((p - 2) / 2))),
          abs_of_nonneg (mul_nonneg (mul_nonneg hp_pos.le hp2.le)
            (Real.rpow_nonneg h1.le ((p - 4) / 2)))]
    _ ≤ p * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) * (‖h‖ * ‖v‖) +
          p * (p - 2) * (1 + ‖x‖ ^ 2) ^ ((p - 4) / 2) * ((‖x‖ * ‖h‖) * (‖x‖ * ‖v‖)) := by
        gcongr
    _ = (p * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) +
          p * (p - 2) * ((1 + ‖x‖ ^ 2) ^ ((p - 4) / 2) * (‖x‖ * ‖x‖))) * ‖h‖ * ‖v‖ := by ring
    _ ≤ (p * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) +
          p * (p - 2) * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2)) * ‖h‖ * ‖v‖ := by
        gcongr
    _ = p * (p - 1) * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) * ‖h‖ * ‖v‖ := by ring

theorem hasFDerivAt_fderiv_regPowerPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (p * (1 + ‖y‖ ^ 2) ^ ((p - 2) / 2)) • innerSL ℝ y)
      (regPowerHessian p x) x := by
  have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hbase : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [← h2, Nat.cast_smul_eq_nsmul]
    simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)
  have hcoeff : HasFDerivAt (fun y : E ↦ p * (1 + ‖y‖ ^ 2) ^ ((p - 2) / 2))
      ((p * (p - 2) * (1 + ‖x‖ ^ 2) ^ ((p - 4) / 2)) • innerSL ℝ x) x := by
    have hpow := (hbase.rpow_const (p := (p - 2) / 2) (Or.inl h1.ne')).const_mul p
    refine hpow.congr_fderiv ?_
    ext h
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hexp : (p - 2) / 2 - 1 = (p - 4) / 2 := by ring
    rw [hexp]; ring
  have hlin : HasFDerivAt (fun y : E ↦ innerSL ℝ y) (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)) x :=
    (innerSL ℝ).hasFDerivAt
  have hprod := hcoeff.smul hlin
  refine hprod.congr_fderiv ?_
  dsimp only [regPowerHessian]
  ext h v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul]
  have hxh : ((innerSL ℝ) x) h = ⟪x, h⟫ := rfl
  have hxv : ((innerSL ℝ) x) v = ⟪x, v⟫ := rfl
  rw [hxh, hxv]
  ring

private lemma continuous_inner_smulRight_inner_reg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (fun y : E ↦
      let innerL : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ
      (innerL y).smulRight (innerL y)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let B : ℝ := 2 * ‖x‖ + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hB), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy_lt1 : ‖y - x‖ < 1 := hy.trans_le (min_le_left _ _)
  have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
    calc ‖y‖ = ‖(y - x) + x‖ := by simp
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + ‖x‖ := by linarith
      _ = ‖x‖ + 1 := add_comm _ _
  have hop_diff :
      ‖(let innerL : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ; (innerL y).smulRight (innerL y)) -
        (let innerL : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ; (innerL x).smulRight (innerL x))‖ ≤
        B * ‖y - x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖⟪y, h⟫ * ⟪y, v⟫ - ⟪x, h⟫ * ⟪x, v⟫‖ ≤ B * ‖y - x‖ * ‖h‖ * ‖v‖
    have hid : ⟪y, h⟫ * ⟪y, v⟫ - ⟪x, h⟫ * ⟪x, v⟫ =
        ⟪y - x, h⟫ * ⟪y, v⟫ + ⟪x, h⟫ * ⟪y - x, v⟫ := by
      rw [inner_sub_left, inner_sub_left]; ring
    rw [hid]
    have h1 : |⟪y - x, h⟫| ≤ ‖y - x‖ * ‖h‖ := abs_real_inner_le_norm _ _
    have h2 : |⟪y, v⟫| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have h3 : |⟪x, h⟫| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm _ _
    have h4 : |⟪y - x, v⟫| ≤ ‖y - x‖ * ‖v‖ := abs_real_inner_le_norm _ _
    calc |⟪y - x, h⟫ * ⟪y, v⟫ + ⟪x, h⟫ * ⟪y - x, v⟫|
        ≤ |⟪y - x, h⟫ * ⟪y, v⟫| + |⟪x, h⟫ * ⟪y - x, v⟫| := abs_add_le _ _
      _ = |⟪y - x, h⟫| * |⟪y, v⟫| + |⟪x, h⟫| * |⟪y - x, v⟫| := by rw [abs_mul, abs_mul]
      _ ≤ (‖y - x‖ * ‖h‖) * (‖y‖ * ‖v‖) + (‖x‖ * ‖h‖) * (‖y - x‖ * ‖v‖) := by gcongr
      _ = (‖y‖ + ‖x‖) * ‖y - x‖ * ‖h‖ * ‖v‖ := by ring
      _ ≤ B * ‖y - x‖ * ‖h‖ * ‖v‖ := by
          have hsum_le : ‖y‖ + ‖x‖ ≤ B := by dsimp only [B]; linarith
          gcongr
  have hlt_eps : B * ‖y - x‖ < ε := by
    have hlt := hy.trans_le (min_le_right _ _)
    have hdiv : B * ‖y - x‖ < B * (ε / B) := mul_lt_mul_of_pos_left hlt hB
    rwa [mul_div_cancel₀ ε hB.ne'] at hdiv
  exact hop_diff.trans_lt hlt_eps

theorem continuous_regPowerHessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) :
    Continuous (regPowerHessian p (E := E)) := by
  have hbase : Continuous (fun y : E ↦ 1 + ‖y‖ ^ 2) := continuous_const.add (continuous_norm.pow 2)
  have hne : ∀ y : E, 1 + ‖y‖ ^ 2 ≠ 0 := fun y ↦ by positivity
  have h1 : Continuous (fun y : E ↦ p * (1 + ‖y‖ ^ 2) ^ ((p - 2) / 2)) :=
    continuous_const.mul (hbase.rpow_const fun y ↦ Or.inl (hne y))
  have h2 : Continuous (fun y : E ↦ p * (p - 2) * (1 + ‖y‖ ^ 2) ^ ((p - 4) / 2)) :=
    continuous_const.mul (hbase.rpow_const fun y ↦ Or.inl (hne y))
  exact (h1.smul continuous_const).add (h2.smul continuous_inner_smulRight_inner_reg)

/-- **Example 11 curvature-force smoothness**: for $p > 2$ and $\beta = (p - 2)/(p - 1)$,
$\widetilde{U}_p(x) = (1 + \|x\|^2)^{p/2}$ is $G$-smooth with
$G(s) = L_{0, p} + L_{\beta, p} s^\beta$, where
$L_{0, p} = p (p - 1) 2^{(p - 2)/2}$ and
$L_{\beta, p} = (p - 1) p^{1 - \beta} 2^{\beta / 2}$. -/
theorem isCurvatureForceSmooth_regPowerPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p : ℝ} (hp : 2 < p) :
    let β := (p - 2) / (p - 1)
    let L₀ := p * (p - 1) * (2 : ℝ) ^ ((p - 2) / 2)
    let Lβ := (p - 1) * p ^ (1 - β) * (2 : ℝ) ^ (β / 2)
    IsCurvatureForceSmooth (powerProfile L₀ Lβ β) (regPowerPotential p (E := E)) := by
  intro β L₀ Lβ
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hβ1 : β < 1 := by dsimp only [β]; rw [div_lt_one hp1_pos]; linarith
  have hc2 : ContDiff ℝ 2 (regPowerPotential p (E := E)) :=
    contDiff_two_of_hasFDerivAt (hasFDerivAt_regPowerPotential p)
      (hasFDerivAt_fderiv_regPowerPotential p) (continuous_regPowerHessian p)
  refine ⟨hc2, fun x ↦ ?_⟩
  let toDualSymm : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfgrad : fderiv ℝ (gradient (regPowerPotential p (E := E))) x =
      toDualSymm.comp (regPowerHessian p x) := by
    have heq : gradient (regPowerPotential p (E := E)) =
        toDualSymm ∘
          (fun y : E ↦ (p * (1 + ‖y‖ ^ 2) ^ ((p - 2) / 2)) • innerSL ℝ y) := by
      funext y
      dsimp only [gradient, Function.comp_def, toDualSymm,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
      rw [(hasFDerivAt_regPowerPotential p y).fderiv]
    rw [heq, fderiv_comp x toDualSymm.differentiableAt
      ((hasFDerivAt_fderiv_regPowerPotential p x).differentiableAt),
      (hasFDerivAt_fderiv_regPowerPotential p x).fderiv,
      ContinuousLinearMap.fderiv]
  have hop : ‖fderiv ℝ (gradient (regPowerPotential p (E := E))) x‖ ≤
      p * (p - 1) * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ ?_).trans
      (norm_regPowerHessian_le hp x)
    rw [hfgrad]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, toDualSymm,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.le_opNorm _ h
  have h1x : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hgrad_norm : ‖gradient (regPowerPotential p (E := E)) x‖ =
      p * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) * ‖x‖ := by
    rw [gradient_regPowerPotential p x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg h1x.le _))]
  rw [powerProfile_def]
  rcases le_total ‖x‖ 1 with hx1 | hx1
  · have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hle_L0 : p * (p - 1) * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) ≤ L₀ := by
      dsimp only [L₀]
      have hpow : (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) ≤ (2 : ℝ) ^ ((p - 2) / 2) :=
        Real.rpow_le_rpow h1x.le (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hnonneg : 0 ≤ Lβ * ‖gradient (regPowerPotential p (E := E)) x‖ ^ β := by
      dsimp only [Lβ]; positivity
    linarith
  · have hx_sq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    have hle_Lβ : p * (p - 1) * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) ≤
        Lβ * ‖gradient (regPowerPotential p (E := E)) x‖ ^ β := by
      rw [hgrad_norm, Real.mul_rpow (by positivity) (norm_nonneg x),
        Real.mul_rpow hp_pos.le (Real.rpow_nonneg h1x.le _),
        ← Real.rpow_mul h1x.le]
      dsimp only [Lβ]
      have hp_comb : p ^ (1 - β) * p ^ β = p := by
        rw [← Real.rpow_add hp_pos, sub_add_cancel, Real.rpow_one]
      have h2x_pow : (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ (2 : ℝ) ^ (β / 2) * ‖x‖ ^ β := by
        calc (1 + ‖x‖ ^ 2) ^ (β / 2)
            ≤ (2 * ‖x‖ ^ 2) ^ (β / 2) :=
              Real.rpow_le_rpow h1x.le (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (β / 2) * (‖x‖ ^ 2) ^ (β / 2) :=
              Real.mul_rpow zero_le_two (sq_nonneg _)
          _ = (2 : ℝ) ^ (β / 2) * ‖x‖ ^ β := by
              rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
              congr 2; push_cast; ring
      have hexp_comb : ((p - 2) / 2) * β + β / 2 = (p - 2) / 2 := by
        dsimp only [β]; field_simp [hp1_pos.ne']; ring
      have h1x_comb : (1 + ‖x‖ ^ 2) ^ (((p - 2) / 2) * β) * (1 + ‖x‖ ^ 2) ^ (β / 2) =
          (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2) := by
        rw [← Real.rpow_add h1x, hexp_comb]
      calc p * (p - 1) * (1 + ‖x‖ ^ 2) ^ ((p - 2) / 2)
          = (p - 1) * p * ((1 + ‖x‖ ^ 2) ^ (((p - 2) / 2) * β) *
              (1 + ‖x‖ ^ 2) ^ (β / 2)) := by rw [h1x_comb]; ring
        _ ≤ (p - 1) * p * ((1 + ‖x‖ ^ 2) ^ (((p - 2) / 2) * β) *
              ((2 : ℝ) ^ (β / 2) * ‖x‖ ^ β)) := by
            gcongr
        _ = (p - 1) * (p ^ (1 - β) * p ^ β) * (2 : ℝ) ^ (β / 2) *
              ((1 + ‖x‖ ^ 2) ^ (((p - 2) / 2) * β) * ‖x‖ ^ β) := by
            rw [hp_comb]; ring
        _ = (p - 1) * p ^ (1 - β) * (2 : ℝ) ^ (β / 2) *
              (p ^ β * (1 + ‖x‖ ^ 2) ^ (((p - 2) / 2) * β) * ‖x‖ ^ β) := by ring
    have hL0_nn : 0 ≤ L₀ := by dsimp only [L₀]; positivity
    linarith

/-- **Example 11 uniform acceptance bound**: for $\widetilde{U}_p(x) = (1 + \|x\|^2)^{p/2}$
($p > 2$) on $\mathbb{R}^d$ ($d \ge 2$), the step size
$\sigma = \eta(\beta, c_{d,\delta}) \min\{(L_{0, p} d)^{-1/2}, (L_{\beta, p} d)^{-(p - 1)/p}\}$
yields $\underline{\alpha}_\sigma > \frac{1}{6}(1 - \delta)$. -/
theorem regPowerPotential_acceptance_bound {d : ℕ} (hd : 2 ≤ d) {p δ : ℝ}
    (hp : 2 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let β := (p - 2) / (p - 1)
    let L₀ := p * (p - 1) * (2 : ℝ) ^ ((p - 2) / 2)
    let Lβ := (p - 1) * p ^ (1 - β) * (2 : ℝ) ^ (β / 2)
    let c := laurentMassartThreshold d δ
    let σ := powerStepPrefactor β c *
      min ((L₀ * d) ^ (-(1 / 2 : ℝ))) ((Lβ * d) ^ (-((p - 1) / p)))
    1 / 6 * (1 - δ) <
      rwmWorstCaseAccept (regPowerPotential p (E := EuclideanSpace ℝ (Fin d))) σ := by
  intro β L₀ Lβ c σ
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hβ1 : β < 1 := by dsimp only [β]; rw [div_lt_one hp1_pos]; linarith
  have hL0 : 0 < L₀ := by dsimp only [L₀]; positivity
  have hLβ : 0 < Lβ := by dsimp only [Lβ]; positivity
  have h2β : 2 - β = p / (p - 1) := by
    dsimp only [β]; field_simp [hp1_pos.ne']; ring
  have hinv2β : -(1 / (2 - β)) = -((p - 1) / p) := by
    rw [h2β]; field_simp [hp_pos.ne', hp1_pos.ne']
  have hc := one_lt_laurentMassartThreshold hd hδ0 hδ1
  have hK := scaledLocalizationConst_powerProfile_le_quarter hL0 hLβ hβ0 hβ1
    (zero_lt_one.trans hc) (by omega : 1 ≤ d)
  rw [hinv2β] at hK
  have hσ_pos : 0 < σ := mul_pos (powerStepPrefactor_pos hβ1 (zero_lt_one.trans hc))
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
  have hacc := acceptance_gt_one_sixth_of_le_quarter hd
    (isCurvatureProfile_powerProfile hL0.le hLβ.le hβ0 hβ1.le)
    (isCurvatureForceSmooth_regPowerPotential hp) hδ0 hδ1 hσ_pos hK
  exact hacc.1.trans_le hacc.2

/-! ### Example 10: Separable power potential $U^{\mathrm{sep}}_p(x) = p^{-1} \sum_i |x_i|^p$ -/

/-- One-dimensional scalar power potential $\phi_p(t) := p^{-1} |t|^p$. -/
def scalarPower (p t : ℝ) : ℝ := p⁻¹ * |t| ^ p

private lemma hasDerivAt_scalarPower {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (scalarPower p) (|t| ^ (p - 2) * t) t := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hopen : Iio (0 : ℝ) ∈ 𝓝 t := Iio_mem_nhds ht
    have hpow : HasDerivAt (fun s : ℝ ↦ p⁻¹ * (-s) ^ p) (|t| ^ (p - 2) * t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
      have h2 := (h1.rpow_const (p := p) (Or.inl (neg_pos.mpr ht).ne')).const_mul p⁻¹
      refine h2.congr_deriv ?_
      rw [abs_of_neg ht]
      have hpow_eq : (-t) ^ (p - 1) = (-t) ^ (p - 2) * (-t) := by
        rw [← Real.rpow_add_one' (neg_pos.mpr ht).le (by linarith : p - 2 + 1 ≠ 0)]
        congr 1; ring
      rw [hpow_eq]
      field_simp [hp_pos.ne']
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with s hs
    dsimp only [scalarPower]
    rw [abs_of_neg hs]
  · simp only [abs_zero, Real.zero_rpow hp2.ne', zero_mul]
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (Real.rpow_pos_of_pos (mul_pos hc hp_pos) (1 / (p - 1)))] with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [scalarPower, zero_add, abs_zero, Real.zero_rpow hp_pos.ne', mul_zero,
      smul_zero, sub_zero, Real.norm_eq_abs]
    have hpow_le : |h| ^ (p - 1) ≤ c * p := by
      calc |h| ^ (p - 1)
          ≤ ((c * p) ^ (1 / (p - 1))) ^ (p - 1) :=
            Real.rpow_le_rpow (abs_nonneg h) hh.le hp1.le
        _ = (c * p) ^ (1 / (p - 1) * (p - 1)) := by rw [← Real.rpow_mul (by positivity)]
        _ = c * p := by rw [one_div_mul_cancel hp1.ne', Real.rpow_one]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hp_pos.le) (Real.rpow_nonneg (abs_nonneg h) p))]
    calc p⁻¹ * |h| ^ p
        = p⁻¹ * (|h| ^ (p - 1) * |h|) := by
          rw [← Real.rpow_add_one' (abs_nonneg h) (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]
      _ ≤ p⁻¹ * ((c * p) * |h|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg h))
            (inv_nonneg.mpr hp_pos.le)
      _ = c * |h| := by field_simp [hp_pos.ne']
  · have hopen : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
    have hpow : HasDerivAt (fun s : ℝ ↦ p⁻¹ * s ^ p) (|t| ^ (p - 2) * t) t := by
      have h2 := ((hasDerivAt_id' t).rpow_const (p := p) (Or.inl ht.ne')).const_mul p⁻¹
      refine h2.congr_deriv ?_
      rw [abs_of_pos ht]
      have hpow_eq : t ^ (p - 1) = t ^ (p - 2) * t := by
        rw [← Real.rpow_add_one' ht.le (by linarith : p - 2 + 1 ≠ 0)]
        congr 1; ring
      rw [hpow_eq]
      field_simp [hp_pos.ne']
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with s hs
    dsimp only [scalarPower]
    rw [abs_of_pos hs]

private lemma hasDerivAt_deriv_scalarPower {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (p - 2) * s) ((p - 1) * |t| ^ (p - 2)) t := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hopen : Iio (0 : ℝ) ∈ 𝓝 t := Iio_mem_nhds ht
    have hpow : HasDerivAt (fun s : ℝ ↦ -((-s) ^ (p - 1))) ((p - 1) * |t| ^ (p - 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
      have h2 := (h1.rpow_const (p := p - 1) (Or.inl (neg_pos.mpr ht).ne')).neg
      refine h2.congr_deriv ?_
      rw [abs_of_neg ht]
      have hexp : p - 1 - 1 = p - 2 := by ring
      rw [hexp]; ring
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with s hs
    rw [abs_of_neg hs]
    have hpow_eq : (-s) ^ (p - 1) = (-s) ^ (p - 2) * (-s) := by
      rw [← Real.rpow_add_one' (neg_pos.mpr hs).le (by linarith : p - 2 + 1 ≠ 0)]
      congr 1; ring
    rw [hpow_eq]; ring
  · simp only [abs_zero, Real.zero_rpow hp2.ne', mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (Real.rpow_pos_of_pos hc (1 / (p - 2)))] with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [zero_add, abs_zero, Real.zero_rpow hp2.ne', zero_mul, smul_zero, sub_zero,
      Real.norm_eq_abs]
    have hpow_le : |h| ^ (p - 2) ≤ c := by
      calc |h| ^ (p - 2)
          ≤ (c ^ (1 / (p - 2))) ^ (p - 2) :=
            Real.rpow_le_rpow (abs_nonneg h) hh.le hp2.le
        _ = c ^ (1 / (p - 2) * (p - 2)) := by rw [← Real.rpow_mul hc.le]
        _ = c := by rw [one_div_mul_cancel hp2.ne', Real.rpow_one]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) (p - 2))]
    exact mul_le_mul_of_nonneg_right hpow_le (abs_nonneg h)
  · have hopen : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * |t| ^ (p - 2)) t := by
      have h2 := (hasDerivAt_id' t).rpow_const (p := p - 1) (Or.inl ht.ne')
      refine h2.congr_deriv ?_
      rw [abs_of_pos ht]
      have hexp : p - 1 - 1 = p - 2 := by ring
      rw [hexp]; ring
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with s hs
    rw [abs_of_pos hs]
    have hpow_eq : s ^ (p - 1) = s ^ (p - 2) * s := by
      rw [← Real.rpow_add_one' hs.le (by linarith : p - 2 + 1 ≠ 0)]
      congr 1; ring
    rw [hpow_eq]

/-- Coordinatewise second-order Taylor increment bound for $\phi_p(t) = p^{-1} |t|^p$ ($p > 2$):
$$\phi_p(t + \delta) - \phi_p(t) - \phi_p'(t)\,\delta \le
  (p - 1) 2^{p - 2} |t|^{p - 2} \delta^2 + (p - 1) 2^{p - 2} |\delta|^p.$$ -/
theorem scalarPower_increment_le {p : ℝ} (hp : 2 < p) (t δ : ℝ) :
    scalarPower p (t + δ) - scalarPower p t - |t| ^ (p - 2) * t * δ ≤
      (p - 1) * (2 : ℝ) ^ (p - 2) * |t| ^ (p - 2) * δ ^ 2 +
        (p - 1) * (2 : ℝ) ^ (p - 2) * |δ| ^ p := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  let f : ℝ → ℝ := fun s ↦ scalarPower p (t + s * δ) - scalarPower p t - |t| ^ (p - 2) * t * (s * δ)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f
      ((|t + s * δ| ^ (p - 2) * (t + s * δ) - |t| ^ (p - 2) * t) * δ) s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ t + u * δ) δ s := by
      simpa using ((hasDerivAt_id' s).mul_const δ).const_add t
    have h1 := (hasDerivAt_scalarPower hp (t + s * δ)).comp s hlin
    have h2 : HasDerivAt (fun u : ℝ ↦ scalarPower p t + |t| ^ (p - 2) * t * (u * δ))
        (|t| ^ (p - 2) * t * δ) s := by
      simpa using (((hasDerivAt_id' s).mul_const δ).const_mul (|t| ^ (p - 2) * t)).const_add
        (scalarPower p t)
    have hsub : HasDerivAt f
        ((|t + s * δ| ^ (p - 2) * (t + s * δ)) * δ - |t| ^ (p - 2) * t * δ) s :=
      (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
        dsimp only [f, Pi.sub_apply, Function.comp_apply]; ring)
    refine hsub.congr_deriv ?_
    ring
  obtain ⟨s, ⟨hs0, hs1⟩, hfmvt⟩ := exists_hasDerivAt_eq_slope f
    (fun s ↦ (|t + s * δ| ^ (p - 2) * (t + s * δ) - |t| ^ (p - 2) * t) * δ) zero_lt_one
    (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hf_deriv s)
  simp only [f, sub_zero, div_one, zero_mul, add_zero, mul_zero, sub_self] at hfmvt
  rw [one_mul] at hfmvt
  let g : ℝ → ℝ := fun u ↦ |t + u * δ| ^ (p - 2) * (t + u * δ)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g ((p - 1) * |t + u * δ| ^ (p - 2) * δ) u := fun u ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ t + r * δ) δ u := by
      simpa using ((hasDerivAt_id' u).mul_const δ).const_add t
    refine (((hasDerivAt_deriv_scalarPower hp (t + u * δ)).comp u hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp only [g, Function.comp_apply])).congr_deriv ?_
    ring
  obtain ⟨ξ, ⟨hξ0, hξs⟩, hgmvt⟩ := exists_hasDerivAt_eq_slope g
    (fun u ↦ (p - 1) * |t + u * δ| ^ (p - 2) * δ) hs0
    (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
    (fun u _ ↦ hg_deriv u)
  simp only [g, zero_mul, add_zero, sub_zero] at hgmvt
  have hgs : |t + s * δ| ^ (p - 2) * (t + s * δ) - |t| ^ (p - 2) * t =
      (p - 1) * |t + ξ * δ| ^ (p - 2) * δ * s := by
    rw [eq_div_iff hs0.ne'] at hgmvt
    exact hgmvt.symm
  have hinc_eq : scalarPower p (t + δ) - scalarPower p t - |t| ^ (p - 2) * t * δ =
      (p - 1) * |t + ξ * δ| ^ (p - 2) * δ ^ 2 * s := by
    rw [← hfmvt, hgs]; ring
  have hξ_bound : |t + ξ * δ| ^ (p - 2) ≤ (2 : ℝ) ^ (p - 2) * (|t| ^ (p - 2) + |δ| ^ (p - 2)) := by
    have htri : |t + ξ * δ| ≤ |t| + |δ| := by
      calc |t + ξ * δ| ≤ |t| + |ξ * δ| := abs_add_le _ _
        _ = |t| + |ξ| * |δ| := by rw [abs_mul]
        _ ≤ |t| + 1 * |δ| := by
            have hξ_abs : |ξ| ≤ 1 := by
              rw [abs_of_pos hξ0]; linarith
            gcongr
        _ = |t| + |δ| := by ring
    have hrpow_sum :
        (|t| + |δ|) ^ (p - 2) ≤ (2 : ℝ) ^ (p - 2) * (|t| ^ (p - 2) + |δ| ^ (p - 2)) := by
      set m := max |t| |δ|
      have hm_nn : 0 ≤ m := le_max_of_le_left (abs_nonneg t)
      calc (|t| + |δ|) ^ (p - 2) ≤ (2 * m) ^ (p - 2) :=
            Real.rpow_le_rpow (by positivity)
              (by linarith [le_max_left |t| |δ|, le_max_right |t| |δ|]) hp2.le
        _ = (2 : ℝ) ^ (p - 2) * m ^ (p - 2) := Real.mul_rpow zero_le_two hm_nn
        _ ≤ (2 : ℝ) ^ (p - 2) * (|t| ^ (p - 2) + |δ| ^ (p - 2)) := by
            have hm_rpow : m ^ (p - 2) ≤ |t| ^ (p - 2) + |δ| ^ (p - 2) := by
              dsimp only [m]
              rcases le_total |t| |δ| with hle | hle
              · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg t) (p - 2)]
              · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (abs_nonneg δ) (p - 2)]
            exact mul_le_mul_of_nonneg_left hm_rpow (Real.rpow_nonneg zero_le_two _)
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp2.le).trans hrpow_sum
  have hδ_pow : |δ| ^ (p - 2) * δ ^ 2 = |δ| ^ p := by
    rw [← sq_abs δ]
    rcases eq_or_ne δ 0 with rfl | hδ0
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← Real.rpow_natCast |δ| 2, ← Real.rpow_add (abs_pos.mpr hδ0)]
      congr 1; push_cast; ring
  have hp1 : 0 < p - 1 := by linarith
  rw [hinc_eq]
  have hs_le1 : (p - 1) * |t + ξ * δ| ^ (p - 2) * δ ^ 2 * s ≤
      (p - 1) * |t + ξ * δ| ^ (p - 2) * δ ^ 2 * 1 := by
    have hnn : 0 ≤ (p - 1) * |t + ξ * δ| ^ (p - 2) * δ ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left hs1.le hnn
  calc (p - 1) * |t + ξ * δ| ^ (p - 2) * δ ^ 2 * s
      ≤ (p - 1) * |t + ξ * δ| ^ (p - 2) * δ ^ 2 := by linarith
    _ ≤ (p - 1) * ((2 : ℝ) ^ (p - 2) * (|t| ^ (p - 2) + |δ| ^ (p - 2))) * δ ^ 2 := by
        gcongr
    _ = (p - 1) * (2 : ℝ) ^ (p - 2) * |t| ^ (p - 2) * δ ^ 2 +
          (p - 1) * (2 : ℝ) ^ (p - 2) * (|δ| ^ (p - 2) * δ ^ 2) := by ring
    _ = (p - 1) * (2 : ℝ) ^ (p - 2) * |t| ^ (p - 2) * δ ^ 2 +
          (p - 1) * (2 : ℝ) ^ (p - 2) * |δ| ^ p := by rw [hδ_pow]

/-- **Example 10 separable power potential**:
$U^{\mathrm{sep}}_p(x) := p^{-1} \sum_{i=1}^d |x_i|^p$ on $\mathbb{R}^d$. -/
def sepPowerPotential {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, scalarPower p (x i)

/-- Coordinate projection $x \mapsto x_i$ as a continuous linear form on $\mathbb{R}^d$. -/
abbrev coordProj (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i

/-- Fréchet derivative of `sepPowerPotential p`. -/
theorem hasFDerivAt_sepPowerPotential {d : ℕ} {p : ℝ} (hp : 2 < p)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (sepPowerPotential p)
      (∑ i : Fin d, (|x i| ^ (p - 2) * x i) • coordProj d i) x := by
  have hterm : ∀ i : Fin d, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ scalarPower p (y i))
      ((|x i| ^ (p - 2) * x i) • coordProj d i) x := fun i ↦ by
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (coordProj d i) x :=
      (coordProj d i).hasFDerivAt
    convert (hasDerivAt_scalarPower hp (x i)).comp_hasFDerivAt x hproj using 1
    rfl
  refine (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only [sepPowerPotential]
  rw [Finset.sum_apply]

/-- Inner product with the gradient of `sepPowerPotential p`:
$\langle \nabla U^{\mathrm{sep}}_p(x), z \rangle = \sum_{i=1}^d |x_i|^{p - 2} x_i z_i$. -/
theorem inner_gradient_sepPowerPotential {d : ℕ} {p : ℝ} (hp : 2 < p)
    (x z : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient (sepPowerPotential p) x, z⟫ = ∑ i : Fin d, |x i| ^ (p - 2) * x i * z i := by
  dsimp only [gradient]
  rw [InnerProductSpace.toDual_symm_apply, (hasFDerivAt_sepPowerPotential hp x).fderiv]
  simp only [sum_apply, smul_apply, coordProj, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ rfl

/-- Squared gradient norm of `sepPowerPotential p`:
$\|\nabla U^{\mathrm{sep}}_p(x)\|^2 = \sum_{i=1}^d |x_i|^{2 (p - 1)}$. -/
theorem norm_sq_gradient_sepPowerPotential {d : ℕ} {p : ℝ} (hp : 2 < p)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (sepPowerPotential p) x‖ ^ 2 = ∑ i : Fin d, |x i| ^ (2 * (p - 1)) := by
  have hgrad_coord : ∀ i : Fin d, gradient (sepPowerPotential p) x i = |x i| ^ (p - 2) * x i := by
    intro i
    have h1 := inner_gradient_sepPowerPotential hp x (EuclideanSpace.single i 1)
    rw [EuclideanSpace.inner_single_right] at h1
    simp only [one_mul, RCLike.conj_to_real] at h1
    rw [h1, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hgrad_coord i, Real.norm_eq_abs, sq_abs, mul_pow, ← sq_abs (x i)]
  rcases eq_or_ne (x i) 0 with h0 | hne
  · simp [h0, Real.zero_rpow (by linarith : p - 2 ≠ 0),
      Real.zero_rpow (by linarith : 2 * (p - 1) ≠ 0)]
  · have hpos : 0 < |x i| := abs_pos.mpr hne
    rw [← Real.rpow_natCast (|x i| ^ (p - 2)) 2, ← Real.rpow_mul hpos.le,
      ← Real.rpow_natCast |x i| 2, ← Real.rpow_add hpos]
    congr 1; push_cast; ring

/-- Second Fréchet derivative of `sepPowerPotential p`. -/
def sepPowerHessian {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  ∑ i : Fin d, ((p - 1) * |x i| ^ (p - 2)) •
    ((coordProj d i).smulRight (coordProj d i))

private lemma continuous_finset_sum_add {α M ι : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Example 10 curvature-force smoothness**: for $d \ge 1$ and $p > 2$,
$U^{\mathrm{sep}}_p(x) = p^{-1} \sum_{i=1}^d |x_i|^p$ is $G$-smooth with
$G(s) = (p - 1) s^{(p - 2)/(p - 1)}$. -/
theorem isCurvatureForceSmooth_sepPowerPotential {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 < p) :
    IsCurvatureForceSmooth (powerProfile 0 (p - 1) ((p - 2) / (p - 1)))
      (sepPowerPotential p (d := d)) := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  have hf2 : ∀ x : EuclideanSpace ℝ (Fin d), HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (|y i| ^ (p - 2) * y i) • coordProj d i)
      (sepPowerHessian p x) x := fun x ↦ by
    have hterm : ∀ i : Fin d, HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (|y i| ^ (p - 2) * y i) • coordProj d i)
        (((p - 1) * |x i| ^ (p - 2)) •
          ((coordProj d i).smulRight (coordProj d i))) x := fun i ↦ by
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (coordProj d i) x :=
        (coordProj d i).hasFDerivAt
      have hcomp := (hasDerivAt_deriv_scalarPower hp (x i)).comp_hasFDerivAt x hproj
      have hsmul := hcomp.smul_const (coordProj d i)
      refine hsmul.congr_fderiv ?_
      ext h v
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring
    refine (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [sepPowerHessian]
    rw [Finset.sum_apply]
  have hcont2 : Continuous (sepPowerHessian p (d := d)) := by
    refine continuous_finset_sum_add Finset.univ fun i _ ↦ ?_
    have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) := (coordProj d i).continuous
    exact (continuous_const.mul (hcoord.abs.rpow_const fun _ ↦ Or.inr hp2_pos.le)).smul
      continuous_const
  have hc2 : ContDiff ℝ 2 (sepPowerPotential p (d := d)) :=
    contDiff_two_of_hasFDerivAt (hasFDerivAt_sepPowerPotential hp) hf2 hcont2
  refine ⟨hc2, fun x ↦ ?_⟩
  let toDualSymm : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfgrad : fderiv ℝ (gradient (sepPowerPotential p (d := d))) x =
      toDualSymm.comp (sepPowerHessian p x) := by
    have heq : gradient (sepPowerPotential p (d := d)) =
        toDualSymm ∘
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            ∑ i : Fin d, (|y i| ^ (p - 2) * y i) • coordProj d i) := by
      funext y
      dsimp only [gradient, Function.comp_def, toDualSymm,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
      rw [(hasFDerivAt_sepPowerPotential hp y).fderiv]
    rw [heq, fderiv_comp x (ContinuousLinearMap.differentiableAt toDualSymm)
      (HasFDerivAt.differentiableAt (hf2 x)), (hf2 x).fderiv, ContinuousLinearMap.fderiv]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne (fun i : Fin d ↦ |x i| ^ (p - 2))
  have hM_nn : 0 ≤ M := Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, by omega⟩) (by positivity)
  have hop : ‖fderiv ℝ (gradient (sepPowerPotential p (d := d))) x‖ ≤ (p - 1) * M := by
    rw [hfgrad]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, toDualSymm,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [sepPowerHessian, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, coordProj, smul_eq_mul]
    have hcs : ∑ i : Fin d, |h i| * |v i| ≤ ‖h‖ * ‖v‖ := by
      have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |h i|) (fun i ↦ |v i|)
      have hh_sq : ∑ i : Fin d, |h i| ^ 2 = ‖h‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
      have hv_sq : ∑ i : Fin d, |v i| ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
      rw [hh_sq, hv_sq, ← mul_pow] at hsq_cs
      exact le_of_sq_le_sq hsq_cs (by positivity)
    calc |∑ i : Fin d, (p - 1) * |x i| ^ (p - 2) * (h i * v i)|
        ≤ ∑ i : Fin d, |(p - 1) * |x i| ^ (p - 2) * (h i * v i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, (p - 1) * M * (|h i| * |v i|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hiM : |x i| ^ (p - 2) ≤ M := Finset.le_sup' (fun j : Fin d ↦ |x j| ^ (p - 2))
            (Finset.mem_univ i)
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg hp1_pos.le, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hiM hp1_pos.le) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (p - 1) * M * ∑ i : Fin d, |h i| * |v i| := by rw [← Finset.mul_sum]
      _ ≤ (p - 1) * M * (‖h‖ * ‖v‖) := by gcongr
      _ = (p - 1) * M * ‖h‖ * ‖v‖ := by ring
  have hM_le_grad : M ≤ ‖gradient (sepPowerPotential p (d := d)) x‖ ^ ((p - 2) / (p - 1)) := by
    refine Finset.sup'_le hne _ fun i _ ↦ ?_
    have hi_le : |x i| ^ (2 * (p - 1)) ≤ ‖gradient (sepPowerPotential p (d := d)) x‖ ^ 2 := by
      rw [norm_sq_gradient_sepPowerPotential hp x]
      exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    have hi_rpow : (|x i| ^ (2 * (p - 1))) ^ ((p - 2) / (2 * (p - 1))) ≤
        (‖gradient (sepPowerPotential p (d := d)) x‖ ^ 2) ^ ((p - 2) / (2 * (p - 1))) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hi_le (by positivity)
    rw [← Real.rpow_mul (abs_nonneg _),
      show 2 * (p - 1) * ((p - 2) / (2 * (p - 1))) = p - 2 by
        field_simp [hp1_pos.ne'],
      ← Real.rpow_natCast ‖gradient (sepPowerPotential p (d := d)) x‖ 2,
      ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℕ) * ((p - 2) / (2 * (p - 1))) = (p - 2) / (p - 1) by
        push_cast; field_simp [hp1_pos.ne']] at hi_rpow
    exact hi_rpow
  rw [powerProfile_def]
  rw [zero_add]
  exact hop.trans (mul_le_mul_of_nonneg_left hM_le_grad hp1_pos.le)

/-- Coordinatewise Taylor remainder bound $R_p(x, r z)$ in Example 10:
$$R_p(x, r z) := A_p r^2 \sum_{i=1}^d |x_i|^{p - 2} z_i^2 +
  B_p r^p \sum_{i=1}^d |z_i|^p,$$
with $A_p = B_p = (p - 1) 2^{p - 2}$. -/
def sepPowerRemainder {d : ℕ} (p r : ℝ) (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let C := (p - 1) * (2 : ℝ) ^ (p - 2)
  C * r ^ 2 * (∑ i : Fin d, |x i| ^ (p - 2) * z i ^ 2) +
    C * r ^ p * (∑ i : Fin d, |z i| ^ p)

theorem sepPowerRemainder_nonneg {d : ℕ} {p r : ℝ} (hp : 2 < p) (hr : 0 ≤ r)
    (x z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sepPowerRemainder p r x z := by
  dsimp only [sepPowerRemainder]
  have hp1 : 0 < p - 1 := by linarith
  have h1 : 0 ≤ ∑ i : Fin d, |x i| ^ (p - 2) * z i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin d, |z i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrp : 0 ≤ r ^ p := Real.rpow_nonneg hr p
  positivity

theorem sepPowerRemainder_neg {d : ℕ} (p r : ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    sepPowerRemainder p r x (-z) = sepPowerRemainder p r x z := by
  simp [sepPowerRemainder, abs_neg]

/-- **Example 10 coordinatewise Taylor increment bound**: for $p > 2$ and any
$\sigma \in \mathbb{R}$,
$$\underline{\Delta}_\sigma(x, z) \le
  -|\sigma|\,|\langle \nabla U^{\mathrm{sep}}_p(x), z \rangle| + R_p(x, |\sigma|\,z).$$ -/
theorem sepPowerPotential_antipodal_increment_le {d : ℕ} {p : ℝ} (hp : 2 < p) (σ : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    antipodalEnergyIncrement (sepPowerPotential p) σ x z ≤
      -|σ| * |⟪gradient (sepPowerPotential p) x, z⟫| + sepPowerRemainder p |σ| x z := by
  have hstep : ∀ w : EuclideanSpace ℝ (Fin d),
      rwmEnergyIncrement (sepPowerPotential p) σ x w ≤
        σ * ⟪gradient (sepPowerPotential p) x, w⟫ + sepPowerRemainder p |σ| x w := by
    intro w
    rw [rwmEnergyIncrement_def]
    dsimp only [sepPowerPotential, sepPowerRemainder]
    rw [inner_gradient_sepPowerPotential hp x w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := scalarPower_increment_le hp (x i) (σ * w i)
    have hsq : (σ * w i) ^ 2 = |σ| ^ 2 * w i ^ 2 := by
      calc (σ * w i) ^ 2 = σ ^ 2 * w i ^ 2 := by ring
        _ = |σ| ^ 2 * w i ^ 2 := by rw [sq_abs]
    have hrpow : |σ * w i| ^ p = |σ| ^ p * |w i| ^ p := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hsq, hrpow] at h1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hz := hstep z
  have hnz := hstep (-z)
  rw [inner_neg_right, sepPowerRemainder_neg] at hnz
  rw [antipodalEnergyIncrement_def]
  rcases le_total 0 (σ * ⟪gradient (sepPowerPotential p) x, z⟫) with hpos | hnonpos
  · have habs : |σ| * |⟪gradient (sepPowerPotential p) x, z⟫| =
        σ * ⟪gradient (sepPowerPotential p) x, z⟫ := by
      rw [← abs_mul, abs_of_nonneg hpos]
    exact (min_le_right _ _).trans (by linarith)
  · have habs : |σ| * |⟪gradient (sepPowerPotential p) x, z⟫| =
        -(σ * ⟪gradient (sepPowerPotential p) x, z⟫) := by
      rw [← abs_mul, abs_of_nonpos hnonpos]
    exact (min_le_left _ _).trans (by linarith)

private lemma integrable_abs_rpow_gaussianReal {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun w : ℝ ↦ |w| ^ p) (gaussianReal 0 1) := by
  let k : ℕ := ⌈p⌉₊
  have hdom : Integrable
      (fun w : ℝ ↦ 1 + (k.factorial : ℝ) * (Real.exp (1 * w) + Real.exp ((-1) * w)))
      (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).add
      (((integrable_exp_mul_gaussianReal 1).add
        (integrable_exp_mul_gaussianReal (-1))).const_mul (k.factorial : ℝ))
  refine hdom.mono' ((continuous_abs.rpow_const fun _ ↦ Or.inr hp).aestronglyMeasurable)
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg w) p)]
  have hpow_le : |w| ^ p ≤ 1 + |w| ^ k := by
    rcases le_total |w| 1 with hw | hw
    · have h1 : |w| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg w) hw hp
      linarith [pow_nonneg (abs_nonneg w) k]
    · have h1 : |w| ^ p ≤ |w| ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hw (Nat.le_ceil p)
      rw [Real.rpow_natCast] at h1
      linarith
  have hfact : |w| ^ k ≤ (k.factorial : ℝ) * Real.exp |w| := by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg w) (k + 1)
    have hterm : |w| ^ k / (k.factorial : ℝ) ≤ Real.exp |w| :=
      (Finset.single_le_sum (fun j _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
    have hkpos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rwa [div_le_iff₀ hkpos, mul_comm] at hterm
  have hexp_abs : Real.exp |w| ≤ Real.exp (1 * w) + Real.exp ((-1) * w) := by
    rcases le_total 0 w with hw | hw
    · rw [abs_of_nonneg hw, one_mul]
      linarith [Real.exp_pos ((-1) * w)]
    · rw [abs_of_nonpos hw]
      have heq : -w = (-1) * w := by ring
      rw [heq]
      linarith [Real.exp_pos (1 * w)]
  have hk_nn : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg k.factorial
  nlinarith

private lemma integral_sq_gaussianReal_zero_one :
    ∫ w : ℝ, w ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

/-- $p$-th absolute moment $\mu_p := \mathbf{E}_{W \sim \mathcal{N}(0, 1)}[|W|^p]$ of a standard
1D normal variable. -/
noncomputable def gaussianAbsRpowMoment (p : ℝ) : ℝ :=
  ∫ w : ℝ, |w| ^ p ∂gaussianReal 0 1

theorem gaussianAbsRpowMoment_pos {p : ℝ} (hp : 0 ≤ p) :
    0 < gaussianAbsRpowMoment p := by
  dsimp only [gaussianAbsRpowMoment]
  have hint := integrable_abs_rpow_gaussianReal hp
  have hset : (1 : ℝ) * (gaussianReal 0 1).real (Icc 1 2) ≤
      ∫ w in Icc (1 : ℝ) 2, |w| ^ p ∂gaussianReal 0 1 := by
    calc (1 : ℝ) * (gaussianReal 0 1).real (Icc 1 2)
        = ∫ _ in Icc (1 : ℝ) 2, (1 : ℝ) ∂gaussianReal 0 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in Icc (1 : ℝ) 2, |w| ^ p ∂gaussianReal 0 1 := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            hint.integrableOn measurableSet_Icc fun w hw ↦ ?_
          have hw1 : 1 ≤ |w| := by
            rw [abs_of_nonneg (by linarith [hw.1])]; exact hw.1
          exact Real.one_le_rpow hw1 hp
  have hmono : ∫ w in Icc (1 : ℝ) 2, |w| ^ p ∂gaussianReal 0 1 ≤
      ∫ w : ℝ, |w| ^ p ∂gaussianReal 0 1 :=
    setIntegral_le_integral hint (ae_of_all _ fun w ↦ Real.rpow_nonneg (abs_nonneg w) p)
  have hprob : 0 < (gaussianReal 0 1).real (Icc 1 2) := by
    rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by norm_num : (1 : ℝ) ≤ 2) Ioo_subset_Icc_self Subset.rfl]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, sub_pos]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  linarith

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_sepPowerRemainder {d : ℕ} {p r : ℝ} (hp : 2 < p)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (sepPowerRemainder p r x) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ z : EuclideanSpace ℝ (Fin d), sepPowerRemainder p r x z
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        (p - 1) * (2 : ℝ) ^ (p - 2) * r ^ 2 * (∑ i : Fin d, |x i| ^ (p - 2)) +
          (p - 1) * (2 : ℝ) ^ (p - 2) * r ^ p * (d : ℝ) * gaussianAbsRpowMoment p := by
  have hcoord_law : ∀ i : Fin d, HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
      (gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro i
    have hu : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      rw [PiLp.norm_single, norm_one]
    have hlaw := hasLaw_inner_unit_stdGaussian hu
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫) =
        fun z : EuclideanSpace ℝ (Fin d) ↦ z i := by
      ext z; rw [EuclideanSpace.inner_single_left]; simp
    rwa [heq] at hlaw
  have h2' : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 1) := by
    have h2 : Integrable (fun w : ℝ ↦ |w| ^ (2 : ℝ)) (gaussianReal 0 1) :=
      integrable_abs_rpow_gaussianReal (by norm_num)
    refine h2.congr (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [Real.rpow_two, sq_abs]
  have hint_sq : ∀ i : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun i ↦
    (hcoord_law i).integrable_comp h2'
  have hint_rpow : ∀ i : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ |z i| ^ p)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun i ↦
    (hcoord_law i).integrable_comp (integrable_abs_rpow_gaussianReal (by linarith))
  have hval_sq : ∀ i : Fin d,
      ∫ z : EuclideanSpace ℝ (Fin d), z i ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 :=
    fun i ↦ by
      rw [← integral_sq_gaussianReal_zero_one]
      exact (hcoord_law i).integral_comp h2'.aestronglyMeasurable
  have hval_rpow : ∀ i : Fin d,
      ∫ z : EuclideanSpace ℝ (Fin d), |z i| ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        gaussianAbsRpowMoment p := fun i ↦
    (hcoord_law i).integral_comp
      (integrable_abs_rpow_gaussianReal (by linarith)).aestronglyMeasurable
  let C := (p - 1) * (2 : ℝ) ^ (p - 2)
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      C * r ^ 2 * ∑ i : Fin d, |x i| ^ (p - 2) * z i ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_finset_sum_real _ fun i _ ↦ (hint_sq i).const_mul _).const_mul _
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      C * r ^ p * ∑ i : Fin d, |z i| ^ p)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_finset_sum_real _ fun i _ ↦ hint_rpow i).const_mul _
  refine ⟨hint1.add hint2, ?_⟩
  dsimp only [sepPowerRemainder]
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_finset_sum_real _ fun i _ ↦ (hint_sq i).const_mul _,
    integral_finset_sum_real _ fun i _ ↦ hint_rpow i]
  simp only [integral_const_mul, hval_sq, hval_rpow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Explicit constant $C_p$ in Example 10 optimal-scaling acceptance bound:
$$C_p := \bigl(4 (p - 1) 2^{p - 2}\bigr)^{p - 1} 2^{p - 2} +
  4 (p - 1) 2^{p - 2} \mathbf{E}_{W \sim \mathcal{N}(0, 1)}[|W|^p].$$ -/
noncomputable def sepPowerOptimalScalingConst (p : ℝ) : ℝ :=
  let C := (p - 1) * (2 : ℝ) ^ (p - 2)
  (4 * C) ^ (p - 1) * (2 : ℝ) ^ (p - 2) + 4 * C * gaussianAbsRpowMoment p

theorem sepPowerOptimalScalingConst_pos {p : ℝ} (hp : 2 < p) :
    0 < sepPowerOptimalScalingConst p := by
  have hp1 : 0 < p - 1 := by linarith
  have hmom : 0 < gaussianAbsRpowMoment p := gaussianAbsRpowMoment_pos (by linarith)
  dsimp only [sepPowerOptimalScalingConst]
  positivity

/-- **Example 10 optimal-scaling uniform acceptance bound**: for $d \ge 1$, $p > 2$, and $\ell > 0$,
at the classical product-target scaling $\sigma = \ell d^{-1/2}$, the worst-case RWM acceptance
probability satisfies
$$\underline{\alpha}_{\ell d^{-1/2}}(U^{\mathrm{sep}}_p) \ge
  \frac{1}{8}\,\exp(-C_p \ell^p)$$
uniformly in the state $x \in \mathbb{R}^d$ and dimension $d \ge 1$. -/
theorem sepPowerPotential_optimal_scaling_acceptance_bound {d : ℕ} (hd : 1 ≤ d)
    {p ℓ : ℝ} (hp : 2 < p) (hℓ : 0 < ℓ) :
    1 / 8 * Real.exp (-sepPowerOptimalScalingConst p * ℓ ^ p) ≤
      rwmWorstCaseAccept (sepPowerPotential p (d := d)) (ℓ * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set σ : ℝ := ℓ * (d : ℝ) ^ (-(1 / 2 : ℝ))
  have hσ_pos : 0 < σ := by positivity
  have hp1_pos : 0 < p - 1 := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  have hU_cont : Continuous (sepPowerPotential p (d := d)) :=
    ((isCurvatureForceSmooth_sepPowerPotential hd hp).1.differentiable (by norm_num)).continuous
  refine le_rwmWorstCaseAccept fun x ↦ ?_
  let g := gradient (sepPowerPotential p (d := d)) x
  let u : EuclideanSpace ℝ (Fin d) :=
    if hg : g = 0 then EuclideanSpace.single ⟨0, by omega⟩ 1 else ‖g‖⁻¹ • g
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; split_ifs with hg
    · rw [PiLp.norm_single, norm_one]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  have hW_law : HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫)
      (gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    hasLaw_inner_unit_stdGaussian hu_norm
  let E₁ : Set (EuclideanSpace ℝ (Fin d)) := {z | 1 / 2 ≤ |⟪u, z⟫|}
  let μR : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), sepPowerRemainder p σ x z
    ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  let E₂ : Set (EuclideanSpace ℝ (Fin d)) := {z | sepPowerRemainder p σ x z ≤ 4 * μR}
  have hE₁_meas : MeasurableSet E₁ :=
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_const.inner continuous_id))).measurableSet
  have hrem_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ sepPowerRemainder p σ x z) := by
    dsimp only [sepPowerRemainder]
    refine (continuous_const.mul (continuous_finset_sum_add Finset.univ fun i _ ↦ ?_)).add
      (continuous_const.mul (continuous_finset_sum_add Finset.univ fun i _ ↦ ?_))
    · exact continuous_const.mul (((coordProj d i).continuous).pow 2)
    · exact ((coordProj d i).continuous).abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have hE₂_meas : MeasurableSet E₂ :=
    (isClosed_le hrem_cont continuous_const).measurableSet
  have hE₁_prob : 1 / 2 ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real E₁ := by
    have hcompl_sub : E₁ᶜ ⊆
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫) ⁻¹' Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      intro z hz
      simp only [E₁, mem_compl_iff, mem_ofPred_eq, not_le] at hz
      exact mem_Icc.mpr (abs_le.mp hz.le)
    have hgauss_half : (gaussianReal 0 1).real (Icc (-(1 / 2 : ℝ)) (1 / 2)) ≤ 1 / 2 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, Measure.real,
        withDensity_apply _ measurableSet_Icc]
      have hpdf_le : ∀ t : ℝ, gaussianPDF 0 1 t ≤ ENNReal.ofReal (1 / 2) := by
        intro t
        rw [gaussianPDF_def]
        dsimp only
        refine ENNReal.ofReal_le_ofReal ?_
        calc gaussianPDFReal 0 1 t
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
              simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
              have hexp_le : Real.exp (-t ^ 2 / 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by have := sq_nonneg t; linarith)
              calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
                  ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
                    mul_le_mul_of_nonneg_left hexp_le (by positivity)
                _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
          _ ≤ 1 / 2 := by
              have hpi : 2 ^ 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
              have hsq2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
                calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
                  _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt hpi
              rw [one_div, inv_le_inv₀ (by positivity) zero_lt_two]
              exact hsq2
      have hlint : ∫⁻ t in Icc (-(1 / 2 : ℝ)) (1 / 2), gaussianPDF 0 1 t ≤
          ENNReal.ofReal (1 / 2) := by
        calc ∫⁻ t in Icc (-(1 / 2 : ℝ)) (1 / 2), gaussianPDF 0 1 t
            ≤ ∫⁻ _ in Icc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal (1 / 2) :=
              setLIntegral_mono' measurableSet_Icc fun t _ ↦ hpdf_le t
          _ = ENNReal.ofReal (1 / 2) * volume (Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal (1 / 2) := by
              rw [Real.volume_Icc]
              norm_num
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans (by norm_num)
    have hcompl_le : (stdGaussian (EuclideanSpace ℝ (Fin d))).real E₁ᶜ ≤ 1 / 2 := by
      calc (stdGaussian (EuclideanSpace ℝ (Fin d))).real E₁ᶜ
          ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real
              ((fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫) ⁻¹' Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
            measureReal_mono hcompl_sub
        _ = (gaussianReal 0 1).real (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
            rw [Measure.real,
              ← Measure.map_apply (f := fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫)
                (continuous_const.inner continuous_id).measurable measurableSet_Icc,
              hW_law.map_eq, Measure.real]
        _ ≤ 1 / 2 := hgauss_half
    have hsum := measureReal_add_measureReal_compl
      (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) hE₁_meas
    have huniv : (stdGaussian (EuclideanSpace ℝ (Fin d))).real univ = 1 := by
      simp [Measure.real]
    linarith
  obtain ⟨hrem_int, hμR_eq⟩ := integral_sepPowerRemainder (d := d) (r := σ) hp x
  have hrem_nn : ∀ z : EuclideanSpace ℝ (Fin d), 0 ≤ sepPowerRemainder p σ x z := fun z ↦
    sepPowerRemainder_nonneg hp hσ_pos.le x z
  have hμR_nn : 0 ≤ μR := integral_nonneg hrem_nn
  have hE₂_compl_le : (stdGaussian (EuclideanSpace ℝ (Fin d))).real E₂ᶜ ≤ 1 / 4 := by
    have hsub : E₂ᶜ ⊆ {z : EuclideanSpace ℝ (Fin d) | 4 * μR ≤ sepPowerRemainder p σ x z} :=
      fun z hz ↦ by
        simp only [E₂, mem_compl_iff, mem_ofPred_eq, not_le] at hz
        exact hz.le
    rcases eq_or_lt_of_le hμR_nn with h0 | hpos
    · have hae_zero : sepPowerRemainder p σ x =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hrem_nn) hrem_int).mp h0.symm
      have hmeas_zero : (stdGaussian (EuclideanSpace ℝ (Fin d))) E₂ᶜ = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) hae_zero
        simp only [E₂, mem_compl_iff, mem_ofPred_eq, not_le, ← h0, mul_zero] at hz
        simp [hz.ne']
      simp [Measure.real, hmeas_zero]
    · have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hrem_nn) hrem_int (4 * μR)
      have hmono := measureReal_mono (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) hsub
      change (4 * μR) * (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {z : EuclideanSpace ℝ (Fin d) | 4 * μR ≤ sepPowerRemainder p σ x z} ≤ μR
        at hmarkov
      nlinarith
  have hA_prob : 1 / 4 ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (E₁ ∩ E₂) := by
    have hsub : E₁ ⊆ (E₁ ∩ E₂) ∪ E₂ᶜ := fun z hz ↦ by
      by_cases hz2 : z ∈ E₂
      · exact Or.inl ⟨hz, hz2⟩
      · exact Or.inr hz2
    have h1 := measureReal_mono (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) hsub
    have h2 := measureReal_union_le (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (E₁ ∩ E₂) E₂ᶜ
    linarith
  let C := (p - 1) * (2 : ℝ) ^ (p - 2)
  have hC_pos : 0 < C := by positivity
  have hA_bound : ∀ z ∈ E₁ ∩ E₂,
      antipodalEnergyIncrement (sepPowerPotential p (d := d)) σ x z ≤
        sepPowerOptimalScalingConst p * ℓ ^ p := by
    intro z ⟨hz1, hz2⟩
    have hz1' : 1 / 2 ≤ |⟪u, z⟫| := hz1
    have hz2' : sepPowerRemainder p σ x z ≤ 4 * μR := hz2
    have hgrad_inner : |⟪g, z⟫| = ‖g‖ * |⟪u, z⟫| := by
      dsimp only [u]; split_ifs with hg
      · simp [hg]
      · rw [inner_smul_left, RCLike.conj_to_real, abs_mul,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hg)), ← mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
    have hinc := sepPowerPotential_antipodal_increment_le (d := d) hp σ x z
    rw [abs_of_pos hσ_pos, hgrad_inner] at hinc
    have hlin_term : -σ * (‖g‖ * |⟪u, z⟫|) ≤ -(1 / 2 * σ * ‖g‖) := by
      have : 1 / 2 * ‖g‖ ≤ ‖g‖ * |⟪u, z⟫| := by nlinarith [norm_nonneg g]
      nlinarith
    have hσ_sq : σ ^ 2 = ℓ ^ 2 * (d : ℝ)⁻¹ := by
      dsimp only [σ]
      rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul hd_pos.le]
      norm_num [Real.rpow_neg_one]
    have hσ_rpow : σ ^ p = ℓ ^ p * (d : ℝ) ^ (-(p / 2)) := by
      dsimp only [σ]
      rw [Real.mul_rpow hℓ.le (Real.rpow_nonneg hd_pos.le _), ← Real.rpow_mul hd_pos.le]
      congr 2; ring
    have hterm2 : 4 * (C * σ ^ p * (d : ℝ) * gaussianAbsRpowMoment p) ≤
        4 * C * gaussianAbsRpowMoment p * ℓ ^ p := by
      have hd_pow : (d : ℝ) ^ (-(p / 2)) * (d : ℝ) = (d : ℝ) ^ (1 - p / 2) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]
        congr 1; ring
      have hd_le1 : (d : ℝ) ^ (1 - p / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hd_ge1 (by linarith)
      have hmom_nn : 0 ≤ gaussianAbsRpowMoment p := (gaussianAbsRpowMoment_pos (by linarith)).le
      calc 4 * (C * σ ^ p * (d : ℝ) * gaussianAbsRpowMoment p)
          = 4 * C * gaussianAbsRpowMoment p * ℓ ^ p * ((d : ℝ) ^ (-(p / 2)) * (d : ℝ)) := by
            rw [hσ_rpow]; ring
        _ = 4 * C * gaussianAbsRpowMoment p * ℓ ^ p * (d : ℝ) ^ (1 - p / 2) := by rw [hd_pow]
        _ ≤ 4 * C * gaussianAbsRpowMoment p * ℓ ^ p * 1 := by gcongr
        _ = 4 * C * gaussianAbsRpowMoment p * ℓ ^ p := by ring
    let β : ℝ := (p - 2) / (p - 1)
    have hβ_pos : 0 < β := by positivity
    have hβ_lt1 : β < 1 := by
      dsimp only [β]; rw [div_lt_one hp1_pos]; linarith
    have hholder : ∑ i : Fin d, |x i| ^ (p - 2) ≤
        ‖g‖ ^ β * (d : ℝ) ^ (p / (2 * (p - 1))) := by
      let q₁ : ℝ := 2 * (p - 1) / (p - 2)
      let q₂ : ℝ := 2 * (p - 1) / p
      have hconj : Real.HolderConjugate q₁ q₂ := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · dsimp only [q₁]; rw [one_lt_div hp2_pos]; linarith
        · dsimp only [q₁, q₂]
          field_simp [hp1_pos.ne', hp2_pos.ne', (show p ≠ 0 by linarith)]
          ring
      have hhol := Real.inner_le_Lp_mul_Lq Finset.univ
        (fun i : Fin d ↦ |x i| ^ (p - 2)) (fun _ : Fin d ↦ (1 : ℝ)) hconj
      simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hhol
      have hsum_eq : ∑ i : Fin d, |(|x i| ^ (p - 2))| ^ q₁ = ‖g‖ ^ 2 := by
        dsimp only [g]
        rw [norm_sq_gradient_sepPowerPotential hp x]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _)]
        congr 1
        dsimp only [q₁]
        field_simp [hp2_pos.ne']
      have h1_eq : (‖g‖ ^ 2) ^ (1 / q₁) = ‖g‖ ^ β := by
        rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul (norm_nonneg g)]
        congr 1
        dsimp only [q₁, β]
        push_cast
        field_simp [hp1_pos.ne', hp2_pos.ne']
      have h2_eq : (1 / q₂) = p / (2 * (p - 1)) := by
        dsimp only [q₂]
        field_simp [hp1_pos.ne', (show p ≠ 0 by linarith)]
      rw [hsum_eq, h1_eq, h2_eq] at hhol
      exact hhol
    have hterm1 : 4 * (C * σ ^ 2 * ∑ i : Fin d, |x i| ^ (p - 2)) ≤
        (4 * C) ^ (p - 1) * (2 : ℝ) ^ (p - 2) * ℓ ^ p + 1 / 2 * σ * ‖g‖ := by
      have hd_exp : (d : ℝ)⁻¹ * (d : ℝ) ^ (p / (2 * (p - 1))) =
          ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ β := by
        rw [← Real.rpow_neg_one (d : ℝ), ← Real.rpow_add hd_pos, ← Real.rpow_mul hd_pos.le]
        congr 1
        dsimp only [β]
        field_simp [hp1_pos.ne']
        ring
      have hscaled : 4 * (C * σ ^ 2 * ∑ i : Fin d, |x i| ^ (p - 2)) ≤
          (4 * C * ℓ ^ 2 * (2 / ℓ) ^ β) * (1 / 2 * σ * ‖g‖) ^ β := by
        calc 4 * (C * σ ^ 2 * ∑ i : Fin d, |x i| ^ (p - 2))
            ≤ 4 * (C * (ℓ ^ 2 * (d : ℝ)⁻¹) * (‖g‖ ^ β * (d : ℝ) ^ (p / (2 * (p - 1))))) := by
              rw [hσ_sq]; gcongr
          _ = 4 * C * ℓ ^ 2 * (‖g‖ ^ β * ((d : ℝ)⁻¹ * (d : ℝ) ^ (p / (2 * (p - 1))))) := by ring
          _ = 4 * C * ℓ ^ 2 * (‖g‖ ^ β * ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ β) := by rw [hd_exp]
          _ = (4 * C * ℓ ^ 2 * (2 / ℓ) ^ β) *
                ((1 / 2 * ℓ) ^ β * (‖g‖ ^ β * ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ β)) := by
              have hcancel : (2 / ℓ) ^ β * (1 / 2 * ℓ) ^ β = 1 := by
                rw [← Real.mul_rpow (by positivity) (by positivity)]
                have : 2 / ℓ * (1 / 2 * ℓ) = 1 := by field_simp [hℓ.ne']
                rw [this, Real.one_rpow]
              calc 4 * C * ℓ ^ 2 * (‖g‖ ^ β * ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ β)
                  = 4 * C * ℓ ^ 2 * 1 * (‖g‖ ^ β * ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ β) := by ring
                _ = 4 * C * ℓ ^ 2 * ((2 / ℓ) ^ β * (1 / 2 * ℓ) ^ β) *
                      (‖g‖ ^ β * ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ β) := by rw [hcancel]
                _ = (4 * C * ℓ ^ 2 * (2 / ℓ) ^ β) *
                      ((1 / 2 * ℓ) ^ β * (‖g‖ ^ β * ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ β)) := by ring
          _ = (4 * C * ℓ ^ 2 * (2 / ℓ) ^ β) * (1 / 2 * σ * ‖g‖) ^ β := by
              dsimp only [σ]
              rw [← Real.mul_rpow (norm_nonneg g) (Real.rpow_nonneg hd_pos.le _),
                ← Real.mul_rpow (by positivity) (by positivity)]
              congr 2; ring
      let A0 := (4 * C * ℓ ^ 2 * (2 / ℓ) ^ β) ^ (p - 1)
      have hA0_eq : A0 = (4 * C) ^ (p - 1) * (2 : ℝ) ^ (p - 2) * ℓ ^ p := by
        dsimp only [A0]
        have hβp : β * (p - 1) = p - 2 := by
          dsimp only [β]; field_simp [hp1_pos.ne']
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast ℓ 2, ← Real.rpow_mul hℓ.le,
          ← Real.rpow_mul (by positivity), hβp,
          Real.div_rpow zero_le_two hℓ.le, Real.rpow_sub zero_lt_two, Real.rpow_sub hℓ]
        have h2p : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 2) * 2 ^ 2 := by
          rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
        have hℓp : ℓ ^ ((2 : ℕ) * (p - 1)) = ℓ ^ p * ℓ ^ (p - 2) := by
          rw [← Real.rpow_add hℓ]; congr 1; push_cast; ring
        have hℓp2 : ℓ ^ p = ℓ ^ (p - 2) * ℓ ^ 2 := by
          rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_add hℓ]; congr 1; push_cast; ring
        have h2_ne : (2 : ℝ) ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        have hℓ_ne : ℓ ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hℓ _).ne'
        rw [h2p, hℓp, hℓp2]
        field_simp [h2_ne, hℓ_ne]
        norm_num
      have hyoung := Real.geom_mean_le_arith_mean2_weighted
        (show (0 : ℝ) ≤ 1 / (p - 1) by positivity)
        (show (0 : ℝ) ≤ β by positivity)
        (show (0 : ℝ) ≤ A0 by positivity)
        (show (0 : ℝ) ≤ 1 / 2 * σ * ‖g‖ by positivity)
        (by dsimp only [β]; field_simp [hp1_pos.ne']; ring)
      have hA0_pow : A0 ^ (1 / (p - 1)) = 4 * C * ℓ ^ 2 * (2 / ℓ) ^ β := by
        dsimp only [A0]
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
      rw [hA0_pow] at hyoung
      have hw1_le : 1 / (p - 1) * A0 ≤ A0 :=
        mul_le_of_le_one_left (by positivity) ((div_le_one hp1_pos).mpr (by linarith))
      have hw2_le : β * (1 / 2 * σ * ‖g‖) ≤ 1 / 2 * σ * ‖g‖ :=
        mul_le_of_le_one_left (by positivity) hβ_lt1.le
      nlinarith
    have h4μR : 4 * μR = 4 * (C * σ ^ 2 * ∑ i : Fin d, |x i| ^ (p - 2)) +
        4 * (C * σ ^ p * (d : ℝ) * gaussianAbsRpowMoment p) := by
      dsimp only [μR, C]
      rw [hμR_eq]
      ring
    dsimp only [sepPowerOptimalScalingConst, C]
    linarith
  have hacc := antipodal_acceptance_bound_of_event hU_cont x (hE₁_meas.inter hE₂_meas) hA_bound
  have hconst_nn : 0 ≤ sepPowerOptimalScalingConst p * ℓ ^ p :=
    mul_nonneg (sepPowerOptimalScalingConst_pos hp).le (Real.rpow_nonneg hℓ.le p)
  rw [max_eq_left hconst_nn, ← neg_mul] at hacc
  nlinarith [Real.exp_pos (-sepPowerOptimalScalingConst p * ℓ ^ p)]

end Papers.arxiv_2608_20279

end
