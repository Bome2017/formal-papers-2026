module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28853.Defs

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# OPE Moment Bounds, Gradient Estimates, and Variance-Cumulant Laplacian

This module formalizes the analytic estimates on operator product expansion (OPE) moments,
dynamical free energy gradients, and variance-cumulant Laplacians from Section 3.1.2 and
Appendix B of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `CrossingCorrelator.shiftedMomentIntegral`: shifted log-radial unnormalized moment integral
  $Z_{j,k}(\boldsymbol{u})$ and its parametric differentiation API.
- `CrossingCorrelator.moment_nonneg`, `CrossingCorrelator.moment_chiral`,
  `CrossingCorrelator.hasDerivAt_evalRho_exp_fst`: positivity, chiral symmetry, and parametric
  differentiation under the integral sign for radial OPE moments.
- `CrossingCorrelator.moment_one_zero_crossing`, `CrossingCorrelator.moment_one_zero_le`,
  `CrossingCorrelator.moment_zero_one_le`: exact crossing identity and sharp causal-diamond upper
  bounds on the first OPE moments.
- `CrossingCorrelator.contDiff_dynFreeEnergy`, `CrossingCorrelator.hasFDerivAt_dynFreeEnergy`,
  `CrossingCorrelator.uniform_grad_bound`, `CrossingCorrelator.abs_dynFreeEnergy_sub_le_l1`,
  `CrossingCorrelator.dynFreeEnergy_le_max`: smoothness, uniform gradient bounds, monotonicity,
  and Lipschitz continuity of the dynamical free energy density.
- `CrossingCorrelator.second_partial_zero_dynFreeEnergy`,
  `CrossingCorrelator.laplacian_dynFreeEnergy`, `CrossingCorrelator.moment_one_zero_sq_le`:
  variance-cumulant Laplacian formula and Jensen moment inequalities.

## Source correspondence

- `\label{totalfluctations}`: `CrossingCorrelator.second_partial_zero_dynFreeEnergy`,
  `CrossingCorrelator.second_partial_one_dynFreeEnergy`,
  `CrossingCorrelator.laplacian_dynFreeEnergy`, `CrossingCorrelator.moment_one_zero_sq_le`.
- `\label{sharpmomentbound}`: `CrossingCorrelator.moment_one_zero_crossing`,
  `CrossingCorrelator.moment_one_zero_le`, `CrossingCorrelator.moment_zero_one_le`.
- `\label{uniformgradbound}`: `CrossingCorrelator.partial_zero_dynFreeEnergy`,
  `CrossingCorrelator.partial_one_dynFreeEnergy`, `CrossingCorrelator.uniform_grad_bound`,
  `CrossingCorrelator.dynFreeEnergy_mono_coord`, `CrossingCorrelator.abs_dynFreeEnergy_sub_le_l1`,
  `CrossingCorrelator.dynFreeEnergy_le_max`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_28853

open Asymptotics Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ContDiff ENNReal

/-! ### 1. Shifted log-radial moment integrals and parametric differentiation -/

/-- Radial coordinate $\rho_* e^u$ lies in $(0, 1)$ whenever $u < s_*$. -/
theorem rhoStar_mul_exp_mem_Ioo {u : ℝ} (hu : u < sStar) :
    rhoStar * Real.exp u ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨mul_pos rhoStar_pos (Real.exp_pos u), ?_⟩
  calc rhoStar * Real.exp u < rhoStar * Real.exp sStar :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hu) rhoStar_pos
    _ = 1 := by rw [exp_sStar, mul_inv_cancel₀ rhoStar_ne_zero]

/-- For $r \in (0, 1)$, $\log(r / \rho_*) < s_*$. -/
theorem log_div_rhoStar_lt_sStar {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (r / rhoStar) < sStar := by
  rw [sStar_def]
  exact Real.log_lt_log (div_pos hr.1 rhoStar_pos)
    ((div_lt_iff₀ rhoStar_pos).mpr (by rw [inv_mul_cancel₀ rhoStar_ne_zero]; exact hr.2))

/-- Identity $\rho_* \exp(\log(r / \rho_*)) = r$ for $r > 0$. -/
theorem rhoStar_mul_exp_log_div {r : ℝ} (hr : 0 < r) :
    rhoStar * Real.exp (Real.log (r / rhoStar)) = r := by
  rw [Real.exp_log (div_pos hr rhoStar_pos), mul_div_cancel₀ _ rhoStar_ne_zero]

private lemma hasDerivAt_sMap (x : ℝ) :
    HasDerivAt sMap ((1 - rhoOfX x) / (1 + rhoOfX x)) x := by
  have heq : sMap = fun t ↦ Real.log (rhoOfX t) - Real.log rhoStar := by
    ext t; rw [sMap_apply, Real.log_div (rhoOfX_pos t).ne' rhoStar_ne_zero]
  rw [heq]
  exact (hasDerivAt_log_rhoOfX x).sub_const (Real.log rhoStar)

private lemma hasFDerivAt_vec2_simple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ vec2 (f y) (g y))
      (f'.smulRight (vec2 1 0) + g'.smulRight (vec2 0 1)) x := by
  have heq : (fun y ↦ vec2 (f y) (g y)) = fun y ↦ f y • vec2 1 0 + g y • vec2 0 1 := by
    ext y i; fin_cases i <;> simp
  rw [heq]
  exact (hf.smul_const (vec2 1 0)).add (hg.smul_const (vec2 0 1))

private lemma hasDerivAt_vec2_mk {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ vec2 (f s) (g s)) (vec2 f' g') t := by
  have heq : (fun s ↦ vec2 (f s) (g s)) = fun s ↦ f s • vec2 1 0 + g s • vec2 0 1 := by
    ext s i; fin_cases i <;> simp
  rw [heq]
  exact ((hf.smul_const (vec2 1 0)).add (hg.smul_const (vec2 0 1))).congr_deriv
    (by ext i; fin_cases i <;> simp)

private lemma opNorm_proj_le_one (i : Fin 2) :
    ‖(EuclideanSpace.proj i : R2 →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, PiLp.proj_apply, Real.norm_eq_abs, r2_norm_eq, ← Real.sqrt_sq (abs_nonneg _),
    sq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

namespace CrossingCorrelator

section MomentsAndDerivatives

variable {Δ : ℝ} (G : CrossingCorrelator Δ)

/-- Shifted log-radial unnormalized moment integral
$Z_{j,k}(\boldsymbol{u}) = \int h_0^j h_1^k e^{\langle \boldsymbol{u}, \boldsymbol{h}\rangle} \,
d\mu_{\mathrm{base}}(\boldsymbol{h})$. -/
noncomputable def shiftedMomentIntegral (j k : ℕ) (u : R2) : ℝ :=
  ∫ h : R2, h 0 ^ j * h 1 ^ k * Real.exp ⟪u, h⟫_ℝ ∂(G.baseMeasure : Measure R2)

theorem shiftedMomentIntegral_def (j k : ℕ) (u : R2) :
    G.shiftedMomentIntegral j k u =
      ∫ h : R2, h 0 ^ j * h 1 ^ k * Real.exp ⟪u, h⟫_ℝ ∂(G.baseMeasure : Measure R2) := by rfl

private lemma exp_inner_eq_radial {u : R2} (h : R2) :
    Real.exp ⟪u, h⟫_ℝ =
      ((rhoStar * Real.exp (u 0)) / rhoStar) ^ (h 0) *
        ((rhoStar * Real.exp (u 1)) / rhoStar) ^ (h 1) := by
  rw [mul_div_cancel_left₀ _ rhoStar_ne_zero, mul_div_cancel_left₀ _ rhoStar_ne_zero,
    Real.rpow_def_of_pos (Real.exp_pos (u 0)), Real.rpow_def_of_pos (Real.exp_pos (u 1)),
    Real.log_exp, Real.log_exp, ← Real.exp_add, r2_inner_eq]

/-- Integrability of shifted log-radial monomial moments for $u_0, u_1 < s_*$. -/
theorem integrable_shiftedMoment (j k : ℕ) {u : R2}
    (hu0 : u 0 < sStar) (hu1 : u 1 < sStar) :
    Integrable (fun h : R2 ↦ h 0 ^ j * h 1 ^ k * Real.exp ⟪u, h⟫_ℝ)
      (G.baseMeasure : Measure R2) := by
  have heq : (fun h : R2 ↦ h 0 ^ j * h 1 ^ k * Real.exp ⟪u, h⟫_ℝ) =
      fun h : R2 ↦ h 0 ^ j * h 1 ^ k *
        (((rhoStar * Real.exp (u 0)) / rhoStar) ^ (h 0) *
          ((rhoStar * Real.exp (u 1)) / rhoStar) ^ (h 1)) := by
    ext h; rw [exp_inner_eq_radial]
  rw [heq]
  exact G.integrable_moment_radial (rhoStar_mul_exp_mem_Ioo hu0) (rhoStar_mul_exp_mem_Ioo hu1) j k

/-- Identification $Z_{0,0}(\boldsymbol{u}) = \mathcal{G}(\rho_* e^{u_0}, \rho_* e^{u_1})$. -/
theorem shiftedMomentIntegral_zero_zero {u : R2} :
    G.shiftedMomentIntegral 0 0 u =
      G.evalRho (rhoStar * Real.exp (u 0)) (rhoStar * Real.exp (u 1)) := by
  rw [shiftedMomentIntegral_def, evalRho_def]
  congr 1 with h
  rw [exp_inner_eq_radial]; simp

/-- Normalization identity $Z_{j,k}(\boldsymbol{u}) = \mathcal{G}(\rho_* e^{u_0}, \rho_* e^{u_1})
\omega_{j,k}(\rho_* e^{u_0}, \rho_* e^{u_1})$. -/
theorem shiftedMomentIntegral_eq_evalRho_mul_moment (j k : ℕ) {u : R2}
    (hu0 : u 0 < sStar) (hu1 : u 1 < sStar) :
    G.shiftedMomentIntegral j k u =
      G.evalRho (rhoStar * Real.exp (u 0)) (rhoStar * Real.exp (u 1)) *
        G.moment (rhoStar * Real.exp (u 0)) (rhoStar * Real.exp (u 1)) j k := by
  have hr1 := rhoStar_mul_exp_mem_Ioo hu0
  have hr2 := rhoStar_mul_exp_mem_Ioo hu1
  rw [G.moment_eq_div hr1 hr2 j k, mul_div_cancel₀ _ (G.evalRho_pos hr1 hr2).ne',
    shiftedMomentIntegral_def]
  congr 1 with h
  rw [exp_inner_eq_radial]

/-- Value of `shiftedMomentIntegral` at the self-dual origin $\boldsymbol{u} = \boldsymbol{0}$. -/
theorem shiftedMomentIntegral_at_zero (j k : ℕ) :
    G.shiftedMomentIntegral j k 0 = G.moment rhoStar rhoStar j k := by
  rw [shiftedMomentIntegral_def, G.moment_selfDual]; simp

private lemma hasFDerivAt_shiftedMomentIntegral (j k : ℕ) {u₀ : R2}
    (hu0 : u₀ 0 < sStar) (hu1 : u₀ 1 < sStar) :
    HasFDerivAt (G.shiftedMomentIntegral j k)
      (innerSL ℝ (vec2 (G.shiftedMomentIntegral (j + 1) k u₀)
        (G.shiftedMomentIntegral j (k + 1) u₀))) u₀ := by
  set b₀ := (u₀ 0 + sStar) / 2
  set b₁ := (u₀ 1 + sStar) / 2
  have hb₀ : b₀ < sStar := by dsimp [b₀]; linarith
  have hb₁ : b₁ < sStar := by dsimp [b₁]; linarith
  set s : Set R2 := {u : R2 | u 0 < b₀ ∧ u 1 < b₁}
  have hs_open : IsOpen s :=
    (isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 1))
  have hu₀_mem : u₀ ∈ s := ⟨by dsimp [b₀]; linarith, by dsimp [b₁]; linarith⟩
  let L₀ : R2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L₁ : R2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let F : R2 → R2 → ℝ := fun u h ↦ h 0 ^ j * h 1 ^ k * Real.exp ⟪u, h⟫_ℝ
  let F' : R2 → R2 → R2 →L[ℝ] ℝ := fun u h ↦
    (h 0 ^ (j + 1) * h 1 ^ k * Real.exp ⟪u, h⟫_ℝ) • L₀ +
      (h 0 ^ j * h 1 ^ (k + 1) * Real.exp ⟪u, h⟫_ℝ) • L₁
  let bound : R2 → ℝ := fun h ↦
    h 0 ^ (j + 1) * h 1 ^ k * Real.exp ⟪vec2 b₀ b₁, h⟫_ℝ +
      h 0 ^ j * h 1 ^ (k + 1) * Real.exp ⟪vec2 b₀ b₁, h⟫_ℝ
  have hF_meas : ∀ u : R2, AEStronglyMeasurable (F u) (G.baseMeasure : Measure R2) := fun u ↦ by
    refine Continuous.aestronglyMeasurable ?_
    exact (((PiLp.continuous_apply 2 _ 0).pow j).mul
      ((PiLp.continuous_apply 2 _ 1).pow k)).mul
      (Real.continuous_exp.comp (continuous_const.inner continuous_id))
  have hF'_meas : AEStronglyMeasurable (F' u₀) (G.baseMeasure : Measure R2) := by
    refine Continuous.aestronglyMeasurable ?_
    have hc1 : Continuous (fun h : R2 ↦ h 0 ^ (j + 1) * h 1 ^ k * Real.exp ⟪u₀, h⟫_ℝ) :=
      (((PiLp.continuous_apply 2 _ 0).pow (j + 1)).mul
        ((PiLp.continuous_apply 2 _ 1).pow k)).mul
        (Real.continuous_exp.comp (continuous_const.inner continuous_id))
    have hc2 : Continuous (fun h : R2 ↦ h 0 ^ j * h 1 ^ (k + 1) * Real.exp ⟪u₀, h⟫_ℝ) :=
      (((PiLp.continuous_apply 2 _ 0).pow j).mul
        ((PiLp.continuous_apply 2 _ 1).pow (k + 1))).mul
        (Real.continuous_exp.comp (continuous_const.inner continuous_id))
    exact (hc1.smul continuous_const).add (hc2.smul continuous_const)
  have hbound_int : Integrable bound (G.baseMeasure : Measure R2) :=
    (G.integrable_shiftedMoment (j + 1) k (by simpa using hb₀) (by simpa using hb₁)).add
      (G.integrable_shiftedMoment j (k + 1) (by simpa using hb₀) (by simpa using hb₁))
  have hdom : ∀ᵐ h : R2 ∂(G.baseMeasure : Measure R2), ∀ u ∈ s, ‖F' u h‖ ≤ bound h := by
    filter_upwards [G.ae_nonneg] with h hh u hu
    have hexp_le : Real.exp ⟪u, h⟫_ℝ ≤ Real.exp ⟪vec2 b₀ b₁, h⟫_ℝ := by
      rw [r2_inner_eq, r2_inner_eq, vec2_zero, vec2_one]
      exact Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2, hh.1, hh.2])
    have hc1_nn : 0 ≤ h 0 ^ (j + 1) * h 1 ^ k * Real.exp ⟪u, h⟫_ℝ :=
      mul_nonneg (mul_nonneg (pow_nonneg hh.1 _) (pow_nonneg hh.2 _)) (Real.exp_pos _).le
    have hc2_nn : 0 ≤ h 0 ^ j * h 1 ^ (k + 1) * Real.exp ⟪u, h⟫_ℝ :=
      mul_nonneg (mul_nonneg (pow_nonneg hh.1 _) (pow_nonneg hh.2 _)) (Real.exp_pos _).le
    have hL0 : ‖L₀‖ ≤ 1 := opNorm_proj_le_one 0
    have hL1 : ‖L₁‖ ≤ 1 := opNorm_proj_le_one 1
    calc ‖F' u h‖
        ≤ ‖(h 0 ^ (j + 1) * h 1 ^ k * Real.exp ⟪u, h⟫_ℝ) • L₀‖ +
            ‖(h 0 ^ j * h 1 ^ (k + 1) * Real.exp ⟪u, h⟫_ℝ) • L₁‖ := norm_add_le _ _
      _ = (h 0 ^ (j + 1) * h 1 ^ k * Real.exp ⟪u, h⟫_ℝ) * ‖L₀‖ +
            (h 0 ^ j * h 1 ^ (k + 1) * Real.exp ⟪u, h⟫_ℝ) * ‖L₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1_nn, Real.norm_of_nonneg hc2_nn]
      _ ≤ h 0 ^ (j + 1) * h 1 ^ k * Real.exp ⟪u, h⟫_ℝ +
            h 0 ^ j * h 1 ^ (k + 1) * Real.exp ⟪u, h⟫_ℝ := by nlinarith
      _ ≤ bound h :=
          add_le_add
            (mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (pow_nonneg hh.1 (j + 1)) (pow_nonneg hh.2 k)))
            (mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (pow_nonneg hh.1 j) (pow_nonneg hh.2 (k + 1))))
  have hderiv : ∀ᵐ h : R2 ∂(G.baseMeasure : Measure R2),
      ∀ u ∈ s, HasFDerivAt (fun v ↦ F v h) (F' u h) u := by
    refine Filter.Eventually.of_forall fun h u _ ↦ ?_
    have hlin : HasFDerivAt (fun v : R2 ↦ ⟪v, h⟫_ℝ) (innerSL ℝ h) u := by
      have heq : (fun v : R2 ↦ ⟪v, h⟫_ℝ) = fun v : R2 ↦ innerSL ℝ h v := by
        ext v; rw [innerSL_apply_apply, real_inner_comm]
      rw [heq]; exact (innerSL ℝ h).hasFDerivAt
    have hexp : HasFDerivAt (fun v : R2 ↦ Real.exp ⟪v, h⟫_ℝ)
        (Real.exp ⟪u, h⟫_ℝ • innerSL ℝ h) u := hlin.exp
    refine (hexp.const_mul (h 0 ^ j * h 1 ^ k)).congr_fderiv ?_
    ext w
    simp only [F', smul_apply, add_apply, innerSL_apply_apply, L₀, L₁, PiLp.proj_apply,
      r2_inner_eq, smul_eq_mul]
    ring
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (hs_open.mem_nhds hu₀_mem) (Filter.Eventually.of_forall hF_meas)
    (G.integrable_shiftedMoment j k hu0 hu1) hF'_meas hdom hbound_int hderiv
  refine hint.congr_fderiv ?_
  have hint1 := G.integrable_shiftedMoment (j + 1) k hu0 hu1
  have hint2 := G.integrable_shiftedMoment j (k + 1) hu0 hu1
  rw [integral_add (hint1.smul_const L₀) (hint2.smul_const L₁),
    integral_smul_const, integral_smul_const]
  ext w
  simp only [add_apply, smul_apply, L₀, L₁, PiLp.proj_apply, innerSL_apply_apply, r2_inner_eq,
    vec2_zero, vec2_one, smul_eq_mul, shiftedMomentIntegral_def]

/-- First-coordinate derivative of `G.shiftedMomentIntegral j k`. -/
theorem hasDerivAt_shiftedMomentIntegral_fst (j k : ℕ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ < sStar) (hu₂ : u₂ < sStar) :
    HasDerivAt (fun v ↦ G.shiftedMomentIntegral j k (vec2 v u₂))
      (G.shiftedMomentIntegral (j + 1) k (vec2 u₁ u₂)) u₁ := by
  have hf := G.hasFDerivAt_shiftedMomentIntegral j k (u₀ := vec2 u₁ u₂)
    (by simpa using hu₁) (by simpa using hu₂)
  have hg : HasDerivAt (fun v : ℝ ↦ vec2 v u₂) (vec2 1 0) u₁ :=
    hasDerivAt_vec2_mk (hasDerivAt_id u₁) (hasDerivAt_const u₁ u₂)
  refine (hf.comp_hasDerivAt u₁ hg).congr_deriv ?_
  rw [innerSL_apply_apply, inner_vec2]; ring

/-- Second-coordinate derivative of `G.shiftedMomentIntegral j k`. -/
theorem hasDerivAt_shiftedMomentIntegral_snd (j k : ℕ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ < sStar) (hu₂ : u₂ < sStar) :
    HasDerivAt (fun v ↦ G.shiftedMomentIntegral j k (vec2 u₁ v))
      (G.shiftedMomentIntegral j (k + 1) (vec2 u₁ u₂)) u₂ := by
  have hf := G.hasFDerivAt_shiftedMomentIntegral j k (u₀ := vec2 u₁ u₂)
    (by simpa using hu₁) (by simpa using hu₂)
  have hg : HasDerivAt (fun v : ℝ ↦ vec2 u₁ v) (vec2 0 1) u₂ :=
    hasDerivAt_vec2_mk (hasDerivAt_const u₂ u₁) (hasDerivAt_id u₂)
  refine (hf.comp_hasDerivAt u₂ hg).congr_deriv ?_
  rw [innerSL_apply_apply, inner_vec2]; ring

private lemma hasFDerivAt_shiftedMoment_sMap (j k : ℕ) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ G.shiftedMomentIntegral j k (vec2 (sMap (y 0)) (sMap (y 1))))
      ((((1 - rhoOfX (x 0)) / (1 + rhoOfX (x 0))) *
          G.shiftedMomentIntegral (j + 1) k (vec2 (sMap (x 0)) (sMap (x 1)))) •
          (EuclideanSpace.proj 0 : R2 →L[ℝ] ℝ) +
        (((1 - rhoOfX (x 1)) / (1 + rhoOfX (x 1))) *
          G.shiftedMomentIntegral j (k + 1) (vec2 (sMap (x 0)) (sMap (x 1)))) •
          (EuclideanSpace.proj 1 : R2 →L[ℝ] ℝ)) x := by
  have hu0 : sMap (x 0) < sStar := sMax_eq_sStar ▸ sMap_lt_sMax (x 0)
  have hu1 : sMap (x 1) < sStar := sMax_eq_sStar ▸ sMap_lt_sMax (x 1)
  have hf := G.hasFDerivAt_shiftedMomentIntegral j k (u₀ := vec2 (sMap (x 0)) (sMap (x 1)))
    (by simpa using hu0) (by simpa using hu1)
  have hs0 : HasFDerivAt (fun y : R2 ↦ sMap (y 0))
      (((1 - rhoOfX (x 0)) / (1 + rhoOfX (x 0))) • (EuclideanSpace.proj 0 : R2 →L[ℝ] ℝ)) x := by
    exact ((hasDerivAt_sMap (x 0)).hasFDerivAt.comp x
      (EuclideanSpace.proj 0 : R2 →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
      (by ext w; simp [smul_eq_mul, mul_comm])
  have hs1 : HasFDerivAt (fun y : R2 ↦ sMap (y 1))
      (((1 - rhoOfX (x 1)) / (1 + rhoOfX (x 1))) • (EuclideanSpace.proj 1 : R2 →L[ℝ] ℝ)) x := by
    exact ((hasDerivAt_sMap (x 1)).hasFDerivAt.comp x
      (EuclideanSpace.proj 1 : R2 →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
      (by ext w; simp [smul_eq_mul, mul_comm])
  have hg := hasFDerivAt_vec2_simple hs0 hs1
  refine (hf.comp x hg).congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, PiLp.proj_apply, innerSL_apply_apply, r2_inner_eq, vec2_add, vec2_smul,
    vec2_zero, vec2_one, smul_eq_mul]
  ring

private lemma contDiff_nat_shiftedMoment_sMap :
    ∀ (m : ℕ) (j k : ℕ),
      ContDiff ℝ m
        (fun y : R2 ↦ G.shiftedMomentIntegral j k (vec2 (sMap (y 0)) (sMap (y 1))))
  | 0, j, k => by
      rw [Nat.cast_zero, contDiff_zero]
      exact Differentiable.continuous fun x ↦
        (G.hasFDerivAt_shiftedMoment_sMap j k x).differentiableAt
  | m + 1, j, k => by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun x ↦ (G.hasFDerivAt_shiftedMoment_sMap j k x).differentiableAt,
        fun h ↦ by simp at h, fun w ↦ ?_⟩
      have heq : (fun x : R2 ↦
          fderiv ℝ (fun y : R2 ↦ G.shiftedMomentIntegral j k (vec2 (sMap (y 0)) (sMap (y 1))))
            x w) =
          fun x : R2 ↦
            ((1 - rhoOfX (x 0)) / (1 + rhoOfX (x 0))) *
              G.shiftedMomentIntegral (j + 1) k (vec2 (sMap (x 0)) (sMap (x 1))) * w 0 +
            ((1 - rhoOfX (x 1)) / (1 + rhoOfX (x 1))) *
              G.shiftedMomentIntegral j (k + 1) (vec2 (sMap (x 0)) (sMap (x 1))) * w 1 := by
        ext x
        rw [(G.hasFDerivAt_shiftedMoment_sMap j k x).fderiv]
        simp [smul_eq_mul]
      rw [heq]
      have hfactor (i : Fin 2) : ContDiff ℝ m
          (fun x : R2 ↦ (1 - rhoOfX (x i)) / (1 + rhoOfX (x i))) := by
        have hsub : (fun x : R2 ↦ (1 - rhoOfX (x i)) / (1 + rhoOfX (x i))) =
            fun x : R2 ↦ (Real.sqrt (1 + Real.exp (x i)))⁻¹ := by
          ext x; exact one_sub_div_one_add_rhoOfX (x i)
        rw [hsub]
        have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ 1 + Real.exp (x i)) :=
          contDiff_const.add
            (Real.contDiff_exp.comp (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff)
        have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ Real.sqrt (1 + Real.exp (x i))) :=
          hexp.sqrt fun x ↦ (by positivity)
        exact (hsq.inv fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne').of_le
          (WithTop.coe_le_coe.mpr le_top)
      exact (((hfactor 0).mul (contDiff_nat_shiftedMoment_sMap m (j + 1) k)).mul
        contDiff_const).add
        (((hfactor 1).mul (contDiff_nat_shiftedMoment_sMap m j (k + 1))).mul contDiff_const)

/-- Chiral exchange pushes `G.opeMeasureAt r₁ r₂` forward to `G.opeMeasureAt r₂ r₁`. -/
theorem opeMeasureAt_chiral (r₁ r₂ : ℝ) :
    (G.opeMeasureAt r₁ r₂).map chiralSwap = G.opeMeasureAt r₂ r₁ := by
  ext s hs
  rw [Measure.map_apply measurable_chiralSwap hs, opeMeasureAt_def, opeMeasureAt_def,
    smul_apply, smul_apply, G.evalRho_chiral r₁ r₂, smul_eq_mul, smul_eq_mul]
  congr 1
  have hm1 : Measurable (fun h : R2 ↦
      ENNReal.ofReal ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))) :=
    ((measurable_const.pow (PiLp.continuous_apply 2 _ 0).measurable).mul
      (measurable_const.pow (PiLp.continuous_apply 2 _ 1).measurable)).ennreal_ofReal
  rw [withDensity_apply _ (hs.preimage measurable_chiralSwap), withDensity_apply _ hs]
  conv_lhs => rw [← G.chiral_symm]
  rw [setLIntegral_map (hs.preimage measurable_chiralSwap) hm1 measurable_chiralSwap]
  have hpre : chiralSwap ⁻¹' (chiralSwap ⁻¹' s) = s := by
    ext h; simp
  rw [hpre]
  congr 1 with h
  simp [mul_comm]

/-- Polynomial moments are integrable against `G.opeMeasureAt r₁ r₂` for all
$(r_1, r_2) \in (0, 1)^2$. -/
theorem integrable_moment_opeMeasureAt {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1)
    (hr₂ : r₂ ∈ Set.Ioo 0 1) (j k : ℕ) :
    Integrable (fun h : R2 ↦ h 0 ^ j * h 1 ^ k) (G.opeMeasureAt r₁ r₂) := by
  rw [opeMeasureAt_def]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  have hf_meas : Measurable (fun h : R2 ↦
      ENNReal.ofReal ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))) :=
    ((measurable_const.pow (PiLp.continuous_apply 2 _ 0).measurable).mul
      (measurable_const.pow (PiLp.continuous_apply 2 _ 1).measurable)).ennreal_ofReal
  rw [integrable_withDensity_iff hf_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (G.integrable_moment_radial hr₁ hr₂ j k).congr ?_
  filter_upwards with h
  have hnn : 0 ≤ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) :=
    mul_nonneg (Real.rpow_nonneg (div_pos hr₁.1 rhoStar_pos).le _)
      (Real.rpow_nonneg (div_pos hr₂.1 rhoStar_pos).le _)
  simp [ENNReal.toReal_ofReal hnn]

/-- Zeroth normalized OPE moment equals $1$ throughout $(0, 1)^2$. -/
@[simp] theorem moment_zero_zero {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    G.moment r₁ r₂ 0 0 = 1 := by
  have hprob := G.isProbabilityMeasure_opeMeasureAt hr₁ hr₂
  rw [moment_def]; simp

/-- Zeroth pure moment at the self-dual point equals $1$. -/
@[simp] theorem pureMoment_zero : G.pureMoment 0 = 1 := by
  rw [pureMoment_def]
  exact G.moment_zero_zero rhoStar_mem_Ioo rhoStar_mem_Ioo

/-- Non-negativity of all normalized OPE moments $\omega_{j,k}(r_1, r_2) \ge 0$ on $(0, 1)^2$. -/
theorem moment_nonneg {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) (j k : ℕ) :
    0 ≤ G.moment r₁ r₂ j k := by
  rw [G.moment_eq_div hr₁ hr₂ j k]
  refine div_nonneg (integral_nonneg_of_ae ?_) (G.evalRho_pos hr₁ hr₂).le
  filter_upwards [G.ae_nonneg] with h hh
  exact mul_nonneg (mul_nonneg (pow_nonneg hh.1 j) (pow_nonneg hh.2 k))
    (mul_nonneg (Real.rpow_nonneg (div_pos hr₁.1 rhoStar_pos).le _)
      (Real.rpow_nonneg (div_pos hr₂.1 rhoStar_pos).le _))

/-- Non-negativity of pure moments $\omega_k \ge 0$ at the self-dual point. -/
theorem pureMoment_nonneg (k : ℕ) : 0 ≤ G.pureMoment k := by
  rw [pureMoment_def]
  exact G.moment_nonneg rhoStar_mem_Ioo rhoStar_mem_Ioo k 0

/-- Chiral exchange identity $\omega_{k,j}(r_2, r_1) = \omega_{j,k}(r_1, r_2)$ for OPE moments. -/
theorem moment_chiral (r₁ r₂ : ℝ) (j k : ℕ) :
    G.moment r₂ r₁ k j = G.moment r₁ r₂ j k := by
  rw [moment_def, moment_def, ← G.opeMeasureAt_chiral r₁ r₂]
  have hm : Measurable (fun h : R2 ↦ h 0 ^ k * h 1 ^ j) :=
    ((PiLp.continuous_apply 2 _ 0).measurable.pow_const k).mul
      ((PiLp.continuous_apply 2 _ 1).measurable.pow_const j)
  rw [integral_map measurable_chiralSwap.aemeasurable hm.aestronglyMeasurable]
  congr 1 with h
  simp [mul_comm]

theorem moment_selfDual_zero_right (k : ℕ) :
    G.moment rhoStar rhoStar 0 k = G.pureMoment k := by
  rw [G.moment_chiral rhoStar rhoStar k 0, pureMoment_def]

/-- Parametric derivative with respect to $t = -s_1 < 0$ of $\mathcal{G}(e^t, r_2)$ equals
$\mathcal{G}(e^t, r_2) \, \omega_{1,0}(e^t, r_2)$. -/
theorem hasDerivAt_evalRho_exp_fst {t₁ r₂ : ℝ} (ht₁ : t₁ < 0) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t ↦ G.evalRho (Real.exp t) r₂)
      (G.evalRho (Real.exp t₁) r₂ * G.moment (Real.exp t₁) r₂ 1 0) t₁ := by
  set u₂ := Real.log (r₂ / rhoStar)
  have hu₂ : u₂ < sStar := log_div_rhoStar_lt_sStar hr₂
  have hu₁ : t₁ + sStar < sStar := by linarith
  have heq : (fun t ↦ G.evalRho (Real.exp t) r₂) =
      fun t ↦ G.shiftedMomentIntegral 0 0 (vec2 (t + sStar) u₂) := by
    ext t
    rw [G.shiftedMomentIntegral_zero_zero, vec2_zero, vec2_one,
      rhoStar_mul_exp_log_div hr₂.1]
    congr 1
    rw [Real.exp_add, exp_sStar, mul_comm rhoStar, mul_assoc, inv_mul_cancel₀ rhoStar_ne_zero,
      mul_one]
  rw [heq]
  have hd := (G.hasDerivAt_shiftedMomentIntegral_fst 0 0 hu₁ hu₂).comp t₁
    ((hasDerivAt_id t₁).add_const sStar)
  refine hd.congr_deriv ?_
  rw [mul_one, G.shiftedMomentIntegral_eq_evalRho_mul_moment 1 0 (by simpa using hu₁)
    (by simpa using hu₂), vec2_zero, vec2_one, rhoStar_mul_exp_log_div hr₂.1]
  have hr1 : rhoStar * Real.exp (t₁ + sStar) = Real.exp t₁ := by
    rw [Real.exp_add, exp_sStar, mul_comm rhoStar, mul_assoc, inv_mul_cancel₀ rhoStar_ne_zero,
      mul_one]
  rw [hr1]

/-- Parametric derivative with respect to $s_1 > 0$ of $\mathcal{G}(e^{-s_1}, r_2)$. -/
theorem hasDerivAt_evalRho_exp_neg_fst {s₁ r₂ : ℝ} (hs₁ : 0 < s₁) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    HasDerivAt (fun s ↦ G.evalRho (Real.exp (-s)) r₂)
      (-(G.evalRho (Real.exp (-s₁)) r₂ * G.moment (Real.exp (-s₁)) r₂ 1 0)) s₁ := by
  exact ((G.hasDerivAt_evalRho_exp_fst (neg_lt_zero.mpr hs₁) hr₂).comp s₁
    (hasDerivAt_id s₁).neg).congr_deriv (by ring)

/-! ### 2. Crossing identity and sharp first-moment bounds in the causal diamond -/

/-- Exact crossing identity for the first normalized OPE moment:
$\omega_{1,0}(r_1, r_2) = \Delta \frac{1 + r_1}{1 - r_1} -
\frac{2 \sqrt{r_1}}{1 - r_1} \omega_{1,0}(\hat{\rho}(r_1), \hat{\rho}(r_2))$ on $(0, 1)^2$. -/
theorem moment_one_zero_crossing {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    G.moment r₁ r₂ 1 0 =
      Δ * ((1 + r₁) / (1 - r₁)) -
        2 * Real.sqrt r₁ / (1 - r₁) * G.moment (rhoHat r₁) (rhoHat r₂) 1 0 := by
  set t₁ := Real.log r₁
  have ht₁ : t₁ < 0 := Real.log_neg hr₁.1 hr₁.2
  have hexp_t₁ : Real.exp t₁ = r₁ := Real.exp_log hr₁.1
  have hLHS : HasDerivAt (fun t ↦ Real.log (G.evalRho (Real.exp t) r₂))
      (G.moment r₁ r₂ 1 0) t₁ := by
    have hd := (G.hasDerivAt_evalRho_exp_fst ht₁ hr₂).log
      (G.evalRho_pos (hexp_t₁ ▸ hr₁) hr₂).ne'
    refine hd.congr_deriv ?_
    rw [hexp_t₁, mul_div_cancel_left₀ _ (G.evalRho_pos hr₁ hr₂).ne']
  have hchi : HasDerivAt (fun t ↦ Δ * Real.log (chiOfRho (Real.exp t)))
      (Δ * ((1 + r₁) / (1 - r₁))) t₁ := by
    have hd1 : HasDerivAt (fun t ↦ chiOfRho (Real.exp t))
        (deriv chiOfRho r₁ * r₁) t₁ := by
      have hc : HasDerivAt chiOfRho (deriv chiOfRho r₁) (Real.exp t₁) := by
        rw [hexp_t₁, deriv_chiOfRho hr₁.2.ne]; exact hasDerivAt_chiOfRho hr₁.2.ne
      have he : HasDerivAt Real.exp r₁ t₁ := hexp_t₁ ▸ Real.hasDerivAt_exp t₁
      exact hc.comp t₁ he
    have hd2 := (hd1.log (hexp_t₁ ▸ chiOfRho_pos hr₁).ne').const_mul Δ
    refine hd2.congr_deriv ?_
    rw [hexp_t₁, mul_comm (deriv chiOfRho r₁) r₁, log_deriv_chiOfRho hr₁]
  have hhat_mem : rhoHat r₁ ∈ Set.Ioo 0 1 := rhoHat_mem_Ioo hr₁
  have hhat2_mem : rhoHat r₂ ∈ Set.Ioo 0 1 := rhoHat_mem_Ioo hr₂
  have hhat_deriv : HasDerivAt (fun t ↦ Real.log (G.evalRho (rhoHat (Real.exp t)) (rhoHat r₂)))
      (-(2 * Real.sqrt r₁ / (1 - r₁)) * G.moment (rhoHat r₁) (rhoHat r₂) 1 0) t₁ := by
    have hcomp_eq : (fun t ↦ G.evalRho (rhoHat (Real.exp t)) (rhoHat r₂)) =ᶠ[𝓝 t₁]
        fun t ↦ G.evalRho (Real.exp (Real.log (rhoHat (Real.exp t)))) (rhoHat r₂) := by
      filter_upwards [isOpen_Iio.mem_nhds ht₁] with t ht
      have hrt : Real.exp t ∈ Set.Ioo 0 1 := ⟨Real.exp_pos t, Real.exp_lt_one_iff.mpr ht⟩
      rw [Real.exp_log (rhoHat_mem_Ioo hrt).1]
    have hlog_hat : HasDerivAt (fun t ↦ Real.log (rhoHat (Real.exp t)))
        (-(2 * Real.sqrt r₁ / (1 - r₁))) t₁ := by
      have hd_rh : HasDerivAt (fun t ↦ rhoHat (Real.exp t)) (deriv rhoHat r₁ * r₁) t₁ := by
        have hc : HasDerivAt rhoHat (deriv rhoHat r₁) (Real.exp t₁) := by
          rw [hexp_t₁, deriv_rhoHat hr₁.1]; exact hasDerivAt_rhoHat hr₁.1
        have he : HasDerivAt Real.exp r₁ t₁ := hexp_t₁ ▸ Real.hasDerivAt_exp t₁
        exact hc.comp t₁ he
      refine (hd_rh.log (hexp_t₁ ▸ hhat_mem.1).ne').congr_deriv ?_
      rw [hexp_t₁, mul_comm (deriv rhoHat r₁) r₁, log_deriv_rhoHat hr₁]; ring
    have hlog_neg : Real.log (rhoHat (Real.exp t₁)) < 0 := by
      rw [hexp_t₁]; exact Real.log_neg hhat_mem.1 hhat_mem.2
    have heval_hd := (G.hasDerivAt_evalRho_exp_fst hlog_neg hhat2_mem).comp t₁ hlog_hat
    have hcongr := heval_hd.congr_of_eventuallyEq hcomp_eq
    refine (hcongr.log (by rw [hexp_t₁]; exact (G.evalRho_pos hhat_mem hhat2_mem).ne')).congr_deriv
      ?_
    rw [hexp_t₁, Real.exp_log hhat_mem.1]
    have hpos_ne : G.evalRho (rhoHat r₁) (rhoHat r₂) ≠ 0 :=
      (G.evalRho_pos hhat_mem hhat2_mem).ne'
    field_simp [hpos_ne]
  have heq_nhds : (fun t ↦ Real.log (G.evalRho (Real.exp t) r₂)) =ᶠ[𝓝 t₁]
      fun t ↦ (Δ * Real.log (chiOfRho (Real.exp t)) + Δ * Real.log (chiOfRho r₂)) +
        Real.log (G.evalRho (rhoHat (Real.exp t)) (rhoHat r₂)) := by
    filter_upwards [isOpen_Iio.mem_nhds ht₁] with t ht
    have hrt : Real.exp t ∈ Set.Ioo 0 1 := ⟨Real.exp_pos t, Real.exp_lt_one_iff.mpr ht⟩
    have hc1 := chiOfRho_pos hrt
    have hc2 := chiOfRho_pos hr₂
    rw [G.evalRho_crossing hrt hr₂,
      Real.log_mul (Real.rpow_pos_of_pos (mul_pos hc1 hc2) Δ).ne'
        (G.evalRho_pos (rhoHat_mem_Ioo hrt) hhat2_mem).ne',
      Real.log_rpow (mul_pos hc1 hc2), Real.log_mul hc1.ne' hc2.ne', mul_add]
  have hRHS : HasDerivAt
      (fun t ↦ (Δ * Real.log (chiOfRho (Real.exp t)) + Δ * Real.log (chiOfRho r₂)) +
        Real.log (G.evalRho (rhoHat (Real.exp t)) (rhoHat r₂)))
      (Δ * ((1 + r₁) / (1 - r₁)) -
        2 * Real.sqrt r₁ / (1 - r₁) * G.moment (rhoHat r₁) (rhoHat r₂) 1 0) t₁ :=
    ((hchi.add_const (Δ * Real.log (chiOfRho r₂))).add hhat_deriv).congr_deriv (by ring)
  exact hLHS.unique (hRHS.congr_of_eventuallyEq heq_nhds)

/-- Sharp causal-diamond upper bound on the first OPE moment:
$\omega_{1,0}(r_1, r_2) \le \Delta \frac{1 + r_1}{1 - r_1}$ for all $(r_1, r_2) \in (0, 1)^2$. -/
theorem moment_one_zero_le {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    G.moment r₁ r₂ 1 0 ≤ Δ * ((1 + r₁) / (1 - r₁)) := by
  rw [G.moment_one_zero_crossing hr₁ hr₂]
  have hnn : 0 ≤ 2 * Real.sqrt r₁ / (1 - r₁) * G.moment (rhoHat r₁) (rhoHat r₂) 1 0 :=
    mul_nonneg (div_nonneg (by positivity) (by linarith [hr₁.2]))
      (G.moment_nonneg (rhoHat_mem_Ioo hr₁) (rhoHat_mem_Ioo hr₂) 1 0)
  linarith

/-- Sharp causal-diamond upper bound on the anti-chiral first OPE moment:
$\omega_{0,1}(r_1, r_2) \le \Delta \frac{1 + r_2}{1 - r_2}$ for all $(r_1, r_2) \in (0, 1)^2$. -/
theorem moment_zero_one_le {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    G.moment r₁ r₂ 0 1 ≤ Δ * ((1 + r₂) / (1 - r₂)) := by
  rw [G.moment_chiral r₂ r₁ 1 0]
  exact G.moment_one_zero_le hr₂ hr₁

/-! ### 3. Smoothness, gradient formulas, and uniform gradient bounds -/

private lemma evalX_eq_shiftedMoment_sMap (x : R2) :
    G.evalX x = G.shiftedMomentIntegral 0 0 (vec2 (sMap (x 0)) (sMap (x 1))) := by
  rw [evalX_def, G.shiftedMomentIntegral_zero_zero, vec2_zero, vec2_one,
    ← rhoOfX_eq_rhoStar_mul_exp_sMap, ← rhoOfX_eq_rhoStar_mul_exp_sMap]

/-- Smoothness (`C^∞`) of the normalized correlator `G.evalX` in logarithmic coordinates on
$\mathbb{R}^2$. -/
theorem contDiff_evalX : ContDiff ℝ (⊤ : ℕ∞) G.evalX := by
  rw [funext G.evalX_eq_shiftedMoment_sMap, contDiff_infty]
  exact fun m ↦ G.contDiff_nat_shiftedMoment_sMap m 0 0

/-- Smoothness (`C^∞`) of the dynamical free energy density `G.dynFreeEnergy` on
$\mathbb{R}^2$. -/
theorem contDiff_dynFreeEnergy : ContDiff ℝ (⊤ : ℕ∞) G.dynFreeEnergy := by
  rw [funext G.dynFreeEnergy_def]
  exact contDiff_const.mul (G.contDiff_evalX.log fun x ↦ (G.evalX_pos x).ne')

/-- Twice continuous differentiability (`C^2`) of `G.dynFreeEnergy` on $\mathbb{R}^2$. -/
theorem contDiff_two_dynFreeEnergy : ContDiff ℝ 2 G.dynFreeEnergy :=
  G.contDiff_dynFreeEnergy.of_le (by norm_cast)

/-- Fréchet derivative of `G.dynFreeEnergy` at $\boldsymbol{x} \in \mathbb{R}^2$ expressed via
the first OPE moments. -/
theorem hasFDerivAt_dynFreeEnergy (x : R2) :
    HasFDerivAt G.dynFreeEnergy
      (innerSL ℝ (vec2
        (Δ⁻¹ * ((1 - rhoOfX (x 0)) / (1 + rhoOfX (x 0))) *
          G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 1 0)
        (Δ⁻¹ * ((1 - rhoOfX (x 1)) / (1 + rhoOfX (x 1))) *
          G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 0 1))) x := by
  have hu0 : sMap (x 0) < sStar := sMax_eq_sStar ▸ sMap_lt_sMax (x 0)
  have hu1 : sMap (x 1) < sStar := sMax_eq_sStar ▸ sMap_lt_sMax (x 1)
  have heval : HasFDerivAt G.evalX
      ((((1 - rhoOfX (x 0)) / (1 + rhoOfX (x 0))) *
          (G.evalX x * G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 1 0)) •
          (EuclideanSpace.proj 0 : R2 →L[ℝ] ℝ) +
        (((1 - rhoOfX (x 1)) / (1 + rhoOfX (x 1))) *
          (G.evalX x * G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 0 1)) •
          (EuclideanSpace.proj 1 : R2 →L[ℝ] ℝ)) x := by
    have hsm := G.hasFDerivAt_shiftedMoment_sMap 0 0 x
    rw [← funext G.evalX_eq_shiftedMoment_sMap] at hsm
    refine hsm.congr_fderiv ?_
    rw [G.shiftedMomentIntegral_eq_evalRho_mul_moment 1 0 (by simpa using hu0)
      (by simpa using hu1),
      G.shiftedMomentIntegral_eq_evalRho_mul_moment 0 1 (by simpa using hu0)
      (by simpa using hu1),
      vec2_zero, vec2_one, ← rhoOfX_eq_rhoStar_mul_exp_sMap, ← rhoOfX_eq_rhoStar_mul_exp_sMap,
      ← evalX_def]
  have hlog := (heval.log (G.evalX_pos x).ne').const_mul Δ⁻¹
  rw [funext G.dynFreeEnergy_def]
  refine hlog.congr_fderiv ?_
  have hpos_ne : G.evalX x ≠ 0 := (G.evalX_pos x).ne'
  ext w
  simp only [smul_apply, add_apply, PiLp.proj_apply, innerSL_apply_apply, r2_inner_eq,
    vec2_zero, vec2_one, smul_eq_mul]
  field_simp [hpos_ne]

/-- Partial derivative of `G.dynFreeEnergy` with respect to the first coordinate $x_0$. -/
theorem hasDerivAt_dynFreeEnergy_fst (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ G.dynFreeEnergy (vec2 t x₁))
      (Δ⁻¹ * ((1 - rhoOfX x₀) / (1 + rhoOfX x₀)) * G.moment (rhoOfX x₀) (rhoOfX x₁) 1 0) x₀ := by
  have hf := G.hasFDerivAt_dynFreeEnergy (vec2 x₀ x₁)
  have hg : HasDerivAt (fun t : ℝ ↦ vec2 t x₁) (vec2 1 0) x₀ :=
    hasDerivAt_vec2_mk (hasDerivAt_id x₀) (hasDerivAt_const x₀ x₁)
  exact (hf.comp_hasDerivAt x₀ hg).congr_deriv (by simp)

/-- Partial derivative of `G.dynFreeEnergy` with respect to the second coordinate $x_1$. -/
theorem hasDerivAt_dynFreeEnergy_snd (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ G.dynFreeEnergy (vec2 x₀ t))
      (Δ⁻¹ * ((1 - rhoOfX x₁) / (1 + rhoOfX x₁)) * G.moment (rhoOfX x₀) (rhoOfX x₁) 0 1) x₁ := by
  have hf := G.hasFDerivAt_dynFreeEnergy (vec2 x₀ x₁)
  have hg : HasDerivAt (fun t : ℝ ↦ vec2 x₀ t) (vec2 0 1) x₁ :=
    hasDerivAt_vec2_mk (hasDerivAt_const x₁ x₀) (hasDerivAt_id x₁)
  exact (hf.comp_hasDerivAt x₁ hg).congr_deriv (by simp)

/-- Formula for $\partial_{x_0} \lambda(\boldsymbol{x})$ in terms of $\omega_{1,0}$. -/
theorem partial_zero_dynFreeEnergy (x : R2) :
    deriv (fun t ↦ G.dynFreeEnergy (vec2 t (x 1))) (x 0) =
      Δ⁻¹ * ((1 - rhoOfX (x 0)) / (1 + rhoOfX (x 0))) *
        G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 1 0 :=
  (G.hasDerivAt_dynFreeEnergy_fst (x 0) (x 1)).deriv

/-- Formula for $\partial_{x_1} \lambda(\boldsymbol{x})$ in terms of $\omega_{0,1}$. -/
theorem partial_one_dynFreeEnergy (x : R2) :
    deriv (fun t ↦ G.dynFreeEnergy (vec2 (x 0) t)) (x 1) =
      Δ⁻¹ * ((1 - rhoOfX (x 1)) / (1 + rhoOfX (x 1))) *
        G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 0 1 :=
  (G.hasDerivAt_dynFreeEnergy_snd (x 0) (x 1)).deriv

/-- Uniform gradient bound $0 \le \partial_{x_i} \lambda(\boldsymbol{x}) \le 1$ on
$\mathbb{R}^2$. -/
theorem uniform_grad_bound (x : R2) :
    0 ≤ deriv (fun t ↦ G.dynFreeEnergy (vec2 t (x 1))) (x 0) ∧
      deriv (fun t ↦ G.dynFreeEnergy (vec2 t (x 1))) (x 0) ≤ 1 ∧
      0 ≤ deriv (fun t ↦ G.dynFreeEnergy (vec2 (x 0) t)) (x 1) ∧
      deriv (fun t ↦ G.dynFreeEnergy (vec2 (x 0) t)) (x 1) ≤ 1 := by
  have hr0 := rhoOfX_mem_Ioo (x 0)
  have hr1 := rhoOfX_mem_Ioo (x 1)
  have hf0_pos : 0 < (1 - rhoOfX (x 0)) / (1 + rhoOfX (x 0)) :=
    div_pos (by linarith [hr0.2]) (by linarith [hr0.1])
  have hf1_pos : 0 < (1 - rhoOfX (x 1)) / (1 + rhoOfX (x 1)) :=
    div_pos (by linarith [hr1.2]) (by linarith [hr1.1])
  rw [G.partial_zero_dynFreeEnergy x, G.partial_one_dynFreeEnergy x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr G.dim_pos.le) hf0_pos.le)
      (G.moment_nonneg hr0 hr1 1 0)
  · calc Δ⁻¹ * ((1 - rhoOfX (x 0)) / (1 + rhoOfX (x 0))) *
          G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 1 0
        ≤ Δ⁻¹ * ((1 - rhoOfX (x 0)) / (1 + rhoOfX (x 0))) *
            (Δ * ((1 + rhoOfX (x 0)) / (1 - rhoOfX (x 0)))) :=
          mul_le_mul_of_nonneg_left (G.moment_one_zero_le hr0 hr1)
            (mul_nonneg (inv_nonneg.mpr G.dim_pos.le) hf0_pos.le)
      _ = 1 := by
          have h1 : Δ ≠ 0 := G.dim_pos.ne'
          have h2 : 1 - rhoOfX (x 0) ≠ 0 := sub_ne_zero.mpr hr0.2.ne'
          have h3 : 1 + rhoOfX (x 0) ≠ 0 := by linarith [hr0.1]
          field_simp [h1, h2, h3]
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr G.dim_pos.le) hf1_pos.le)
      (G.moment_nonneg hr0 hr1 0 1)
  · calc Δ⁻¹ * ((1 - rhoOfX (x 1)) / (1 + rhoOfX (x 1))) *
          G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 0 1
        ≤ Δ⁻¹ * ((1 - rhoOfX (x 1)) / (1 + rhoOfX (x 1))) *
            (Δ * ((1 + rhoOfX (x 1)) / (1 - rhoOfX (x 1)))) :=
          mul_le_mul_of_nonneg_left (G.moment_zero_one_le hr0 hr1)
            (mul_nonneg (inv_nonneg.mpr G.dim_pos.le) hf1_pos.le)
      _ = 1 := by
          have h1 : Δ ≠ 0 := G.dim_pos.ne'
          have h2 : 1 - rhoOfX (x 1) ≠ 0 := sub_ne_zero.mpr hr1.2.ne'
          have h3 : 1 + rhoOfX (x 1) ≠ 0 := by linarith [hr1.1]
          field_simp [h1, h2, h3]

/-- Coordinatewise monotonicity of `G.dynFreeEnergy` on $\mathbb{R}^2$. -/
theorem dynFreeEnergy_mono_coord {x y : R2} (hx₀ : x 0 ≤ y 0) (hx₁ : x 1 ≤ y 1) :
    G.dynFreeEnergy x ≤ G.dynFreeEnergy y := by
  have hm0 : Monotone (fun t ↦ G.dynFreeEnergy (vec2 t (x 1))) :=
    monotone_of_deriv_nonneg (fun t ↦ (G.hasDerivAt_dynFreeEnergy_fst t (x 1)).differentiableAt)
      fun t ↦ by simpa using (G.uniform_grad_bound (vec2 t (x 1))).1
  have hm1 : Monotone (fun t ↦ G.dynFreeEnergy (vec2 (y 0) t)) :=
    monotone_of_deriv_nonneg (fun t ↦ (G.hasDerivAt_dynFreeEnergy_snd (y 0) t).differentiableAt)
      fun t ↦ by simpa using (G.uniform_grad_bound (vec2 (y 0) t)).2.2.1
  calc G.dynFreeEnergy x = G.dynFreeEnergy (vec2 (x 0) (x 1)) := by rw [vec2_eta]
    _ ≤ G.dynFreeEnergy (vec2 (y 0) (x 1)) := hm0 hx₀
    _ ≤ G.dynFreeEnergy (vec2 (y 0) (y 1)) := hm1 hx₁
    _ = G.dynFreeEnergy y := by rw [vec2_eta]

/-- Coordinatewise monotonicity of `G.evalX` on $\mathbb{R}^2$. -/
theorem evalX_mono_coord {x y : R2} (hx₀ : x 0 ≤ y 0) (hx₁ : x 1 ≤ y 1) :
    G.evalX x ≤ G.evalX y := by
  have h := mul_le_mul_of_nonneg_left (G.dynFreeEnergy_mono_coord hx₀ hx₁) G.dim_pos.le
  rw [dynFreeEnergy_def, dynFreeEnergy_def, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ G.dim_pos.ne', one_mul, one_mul] at h
  exact (Real.log_le_log_iff (G.evalX_pos x) (G.evalX_pos y)).mp h

/-- Global $L^1$ Lipschitz continuity of `G.dynFreeEnergy` with constant $1$:
$|\lambda(\boldsymbol{x}) - \lambda(\boldsymbol{y})| \le |x_0 - y_0| + |x_1 - y_1|$. -/
theorem abs_dynFreeEnergy_sub_le_l1 (x y : R2) :
    |G.dynFreeEnergy x - G.dynFreeEnergy y| ≤ |x 0 - y 0| + |x 1 - y 1| := by
  have hlip0 : |G.dynFreeEnergy (vec2 (x 0) (x 1)) - G.dynFreeEnergy (vec2 (y 0) (x 1))| ≤
      |x 0 - y 0| := by
    simpa [Real.norm_eq_abs, one_mul] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := 1)
        (fun t _ ↦ (G.hasDerivAt_dynFreeEnergy_fst t (x 1)).hasDerivWithinAt)
        (fun t _ ↦ by
          have hb := G.uniform_grad_bound (vec2 t (x 1))
          rw [G.partial_zero_dynFreeEnergy] at hb
          simp only [vec2_zero, vec2_one, Real.norm_eq_abs] at hb ⊢
          exact abs_le.mpr ⟨by linarith [hb.1], hb.2.1⟩)
        convex_univ (Set.mem_univ (y 0)) (Set.mem_univ (x 0))
  have hlip1 : |G.dynFreeEnergy (vec2 (y 0) (x 1)) - G.dynFreeEnergy (vec2 (y 0) (y 1))| ≤
      |x 1 - y 1| := by
    simpa [Real.norm_eq_abs, one_mul] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := 1)
        (fun t _ ↦ (G.hasDerivAt_dynFreeEnergy_snd (y 0) t).hasDerivWithinAt)
        (fun t _ ↦ by
          have hb := G.uniform_grad_bound (vec2 (y 0) t)
          rw [G.partial_one_dynFreeEnergy] at hb
          simp only [vec2_zero, vec2_one, Real.norm_eq_abs] at hb ⊢
          exact abs_le.mpr ⟨by linarith [hb.2.2.1], hb.2.2.2⟩)
        convex_univ (Set.mem_univ (y 1)) (Set.mem_univ (x 1))
  calc |G.dynFreeEnergy x - G.dynFreeEnergy y|
      = |(G.dynFreeEnergy (vec2 (x 0) (x 1)) - G.dynFreeEnergy (vec2 (y 0) (x 1))) +
          (G.dynFreeEnergy (vec2 (y 0) (x 1)) - G.dynFreeEnergy (vec2 (y 0) (y 1)))| := by
        rw [vec2_eta x, vec2_eta y]; ring_nf
    _ ≤ |G.dynFreeEnergy (vec2 (x 0) (x 1)) - G.dynFreeEnergy (vec2 (y 0) (x 1))| +
          |G.dynFreeEnergy (vec2 (y 0) (x 1)) - G.dynFreeEnergy (vec2 (y 0) (y 1))| :=
        abs_add_le _ _
    _ ≤ |x 0 - y 0| + |x 1 - y 1| := add_le_add hlip0 hlip1

/-- Global Euclidean Lipschitz continuity of `G.dynFreeEnergy` with constant $\sqrt{2}$. -/
theorem abs_dynFreeEnergy_sub_le_norm (x y : R2) :
    |G.dynFreeEnergy x - G.dynFreeEnergy y| ≤ Real.sqrt 2 * ‖x - y‖ := by
  refine (G.abs_dynFreeEnergy_sub_le_l1 x y).trans ?_
  rw [r2_norm_eq, PiLp.sub_apply, PiLp.sub_apply, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hnn : 0 ≤ |x 0 - y 0| + |x 1 - y 1| := by positivity
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have hsq0 : |x 0 - y 0| ^ 2 = (x 0 - y 0) ^ 2 := sq_abs _
  have hsq1 : |x 1 - y 1| ^ 2 = (x 1 - y 1) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (|x 0 - y 0| - |x 1 - y 1|)]

/-- Universal upper bound $\lambda(\boldsymbol{x}) \le \max(0, x_0) + \max(0, x_1)$ on
$\mathbb{R}^2$. -/
theorem dynFreeEnergy_le_max (x : R2) :
    G.dynFreeEnergy x ≤ max 0 (x 0) + max 0 (x 1) := by
  set y := vec2 (max 0 (x 0)) (max 0 (x 1))
  calc G.dynFreeEnergy x ≤ G.dynFreeEnergy y :=
        G.dynFreeEnergy_mono_coord (by simp [y]) (by simp [y])
    _ ≤ |G.dynFreeEnergy y - G.dynFreeEnergy 0| := by
        rw [dynFreeEnergy_zero, sub_zero]; exact le_abs_self _
    _ ≤ |y 0 - 0| + |y 1 - 0| := by
        simpa using G.abs_dynFreeEnergy_sub_le_l1 y 0
    _ = max 0 (x 0) + max 0 (x 1) := by
        simp [y, abs_of_nonneg (le_max_left 0 (x 0)), abs_of_nonneg (le_max_left 0 (x 1))]

/-- Universal exponential upper bound $\mathcal{G}(\boldsymbol{x}) \le
e^{\Delta (\max(0, x_0) + \max(0, x_1))}$ on $\mathbb{R}^2$. -/
theorem evalX_le_exp_max (x : R2) :
    G.evalX x ≤ Real.exp (Δ * (max 0 (x 0) + max 0 (x 1))) := by
  have h := mul_le_mul_of_nonneg_left (G.dynFreeEnergy_le_max x) G.dim_pos.le
  rw [dynFreeEnergy_def, ← mul_assoc, mul_inv_cancel₀ G.dim_pos.ne', one_mul] at h
  rw [← Real.exp_log (G.evalX_pos x)]
  exact Real.exp_le_exp.mpr h

/-! ### 4. Second partial derivatives, variance-cumulant Laplacian, and Jensen bounds -/

/-- Jensen inequality $\omega_{1,0}(r_1, r_2)^2 \le \omega_{2,0}(r_1, r_2)$ on $(0, 1)^2$. -/
theorem moment_one_zero_sq_le {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    G.moment r₁ r₂ 1 0 ^ 2 ≤ G.moment r₁ r₂ 2 0 := by
  have hprob := G.isProbabilityMeasure_opeMeasureAt hr₁ hr₂
  set m := G.moment r₁ r₂ 1 0
  have hint1 : Integrable (fun h : R2 ↦ h 0) (G.opeMeasureAt r₁ r₂) := by
    simpa using G.integrable_moment_opeMeasureAt hr₁ hr₂ 1 0
  have hint2 : Integrable (fun h : R2 ↦ h 0 ^ 2) (G.opeMeasureAt r₁ r₂) := by
    simpa using G.integrable_moment_opeMeasureAt hr₁ hr₂ 2 0
  have hnn : 0 ≤ ∫ h : R2, (h 0 - m) ^ 2 ∂(G.opeMeasureAt r₁ r₂) :=
    integral_nonneg fun h ↦ sq_nonneg (h 0 - m)
  have hexp : (fun h : R2 ↦ (h 0 - m) ^ 2) =
      fun h : R2 ↦ (h 0 ^ 2 - 2 * m * h 0) + m ^ 2 := by ext h; ring
  rw [hexp, integral_add (f := fun h : R2 ↦ h 0 ^ 2 - 2 * m * h 0) (g := fun _ ↦ m ^ 2)
      (hint2.sub (hint1.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub (f := fun h : R2 ↦ h 0 ^ 2) (g := fun h : R2 ↦ 2 * m * h 0)
      hint2 (hint1.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  have hm_eq : ∫ h : R2, h 0 ∂(G.opeMeasureAt r₁ r₂) = m := by
    dsimp [m]; rw [moment_def]; simp
  have hm2_eq : ∫ h : R2, h 0 ^ 2 ∂(G.opeMeasureAt r₁ r₂) = G.moment r₁ r₂ 2 0 := by
    rw [moment_def]; simp
  rw [hm_eq, hm2_eq] at hnn
  linarith

/-- Anti-chiral Jensen inequality $\omega_{0,1}(r_1, r_2)^2 \le \omega_{0,2}(r_1, r_2)$ on
$(0, 1)^2$. -/
theorem moment_zero_one_sq_le {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    G.moment r₁ r₂ 0 1 ^ 2 ≤ G.moment r₁ r₂ 0 2 := by
  rw [G.moment_chiral r₂ r₁ 1 0, G.moment_chiral r₂ r₁ 2 0]
  exact G.moment_one_zero_sq_le hr₂ hr₁

/-- Parametric derivative of $t \mapsto \omega_{1,0}(\rho(t), \rho(x_1))$ with respect to $t$. -/
theorem hasDerivAt_moment_one_zero_rhoOfX (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ G.moment (rhoOfX t) (rhoOfX x₁) 1 0)
      ((Real.sqrt (1 + Real.exp x₀))⁻¹ *
        (G.moment (rhoOfX x₀) (rhoOfX x₁) 2 0 - G.moment (rhoOfX x₀) (rhoOfX x₁) 1 0 ^ 2)) x₀ := by
  have heq : (fun t ↦ G.moment (rhoOfX t) (rhoOfX x₁) 1 0) =
      fun t ↦ G.shiftedMomentIntegral 1 0 (vec2 (sMap t) (sMap x₁)) /
        G.shiftedMomentIntegral 0 0 (vec2 (sMap t) (sMap x₁)) := by
    ext t
    have hu0 : sMap t < sStar := sMax_eq_sStar ▸ sMap_lt_sMax t
    have hu1 : sMap x₁ < sStar := sMax_eq_sStar ▸ sMap_lt_sMax x₁
    rw [G.shiftedMomentIntegral_eq_evalRho_mul_moment 1 0 (by simpa using hu0)
      (by simpa using hu1), G.shiftedMomentIntegral_zero_zero, vec2_zero, vec2_one,
      ← rhoOfX_eq_rhoStar_mul_exp_sMap, ← rhoOfX_eq_rhoStar_mul_exp_sMap,
      mul_div_cancel_left₀ _ (G.evalRho_pos (rhoOfX_mem_Ioo t) (rhoOfX_mem_Ioo x₁)).ne']
  rw [heq]
  have hu0 : sMap x₀ < sStar := sMax_eq_sStar ▸ sMap_lt_sMax x₀
  have hu1 : sMap x₁ < sStar := sMax_eq_sStar ▸ sMap_lt_sMax x₁
  have hd_num := (G.hasDerivAt_shiftedMomentIntegral_fst 1 0 hu0 hu1).comp x₀
    (hasDerivAt_sMap x₀)
  have hd_den := (G.hasDerivAt_shiftedMomentIntegral_fst 0 0 hu0 hu1).comp x₀
    (hasDerivAt_sMap x₀)
  have hZ0_eq : G.shiftedMomentIntegral 0 0 (vec2 (sMap x₀) (sMap x₁)) =
      G.evalRho (rhoOfX x₀) (rhoOfX x₁) := by
    rw [G.shiftedMomentIntegral_zero_zero, vec2_zero, vec2_one,
      ← rhoOfX_eq_rhoStar_mul_exp_sMap, ← rhoOfX_eq_rhoStar_mul_exp_sMap]
  have hZ0_ne : G.shiftedMomentIntegral 0 0 (vec2 (sMap x₀) (sMap x₁)) ≠ 0 :=
    hZ0_eq ▸ (G.evalRho_pos (rhoOfX_mem_Ioo x₀) (rhoOfX_mem_Ioo x₁)).ne'
  refine (hd_num.div hd_den hZ0_ne).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [G.shiftedMomentIntegral_eq_evalRho_mul_moment 2 0 (by simpa using hu0) (by simpa using hu1),
    G.shiftedMomentIntegral_eq_evalRho_mul_moment 1 0 (by simpa using hu0) (by simpa using hu1),
    hZ0_eq, vec2_zero, vec2_one, ← rhoOfX_eq_rhoStar_mul_exp_sMap,
    ← rhoOfX_eq_rhoStar_mul_exp_sMap, one_sub_div_one_add_rhoOfX]
  have hne : G.evalRho (rhoOfX x₀) (rhoOfX x₁) ≠ 0 :=
    (G.evalRho_pos (rhoOfX_mem_Ioo x₀) (rhoOfX_mem_Ioo x₁)).ne'
  field_simp [hne]

/-- Exact second partial derivative $\partial_{x_0}^2 \lambda(\boldsymbol{x})$ in terms of the
variance $\omega_{2,0} - \omega_{1,0}^2$ and mean $\omega_{1,0}$. -/
theorem second_partial_zero_dynFreeEnergy (x : R2) :
    deriv (fun t ↦ deriv (fun s ↦ G.dynFreeEnergy (vec2 s (x 1))) t) (x 0) =
      Δ⁻¹ * ((1 + Real.exp (x 0))⁻¹ *
          (G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 2 0 -
            G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 1 0 ^ 2) -
        Real.exp (x 0) / (2 * (1 + Real.exp (x 0)) ^ ((3 : ℝ) / 2)) *
          G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 1 0) := by
  have heq : (fun t ↦ deriv (fun s ↦ G.dynFreeEnergy (vec2 s (x 1))) t) =
      fun t ↦ Δ⁻¹ * ((Real.sqrt (1 + Real.exp t))⁻¹ *
        G.moment (rhoOfX t) (rhoOfX (x 1)) 1 0) := by
    ext t
    simpa [one_sub_div_one_add_rhoOfX, mul_assoc] using
      G.partial_zero_dynFreeEnergy (vec2 t (x 1))
  rw [heq]
  set s₀ := Real.sqrt (1 + Real.exp (x 0))
  have h1p : 0 < 1 + Real.exp (x 0) := by positivity
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr h1p
  have hd_inv_sqrt : HasDerivAt (fun t ↦ (Real.sqrt (1 + Real.exp t))⁻¹)
      (-Real.exp (x 0) / (2 * s₀ ^ 3)) (x 0) := by
    have hd_sq : HasDerivAt (fun t ↦ Real.sqrt (1 + Real.exp t))
        (Real.exp (x 0) / (2 * s₀)) (x 0) :=
      ((Real.hasDerivAt_sqrt h1p.ne').comp (x 0)
        ((Real.hasDerivAt_exp (x 0)).const_add 1)).congr_deriv (by ring)
    exact (hd_sq.inv hs₀_pos.ne').congr_deriv (by field_simp [hs₀_pos.ne']; ring)
  have hd_prod : HasDerivAt
      (fun t ↦ Δ⁻¹ * ((Real.sqrt (1 + Real.exp t))⁻¹ *
        G.moment (rhoOfX t) (rhoOfX (x 1)) 1 0)) _ (x 0) :=
    (hd_inv_sqrt.mul (G.hasDerivAt_moment_one_zero_rhoOfX (x 0) (x 1))).const_mul Δ⁻¹
  rw [hd_prod.deriv]
  congr 1
  have hs₀_sq : s₀ ^ 2 = 1 + Real.exp (x 0) := Real.sq_sqrt h1p.le
  have hrpow : (1 + Real.exp (x 0)) ^ ((3 : ℝ) / 2) = s₀ ^ 3 := by
    rw [← hs₀_sq, ← Real.rpow_natCast s₀ 2, ← Real.rpow_mul hs₀_pos.le]
    norm_num
  rw [hrpow, show Real.sqrt (1 + Real.exp (x 0)) = s₀ from rfl]
  have hs₀_ne : s₀ ≠ 0 := hs₀_pos.ne'
  have h1p_ne : 1 + Real.exp (x 0) ≠ 0 := h1p.ne'
  field_simp [hs₀_ne, h1p_ne]
  rw [← hs₀_sq]; ring

/-- Exact second partial derivative $\partial_{x_1}^2 \lambda(\boldsymbol{x})$ in terms of the
anti-chiral variance $\omega_{0,2} - \omega_{0,1}^2$ and mean $\omega_{0,1}$. -/
theorem second_partial_one_dynFreeEnergy (x : R2) :
    deriv (fun t ↦ deriv (fun s ↦ G.dynFreeEnergy (vec2 (x 0) s)) t) (x 1) =
      Δ⁻¹ * ((1 + Real.exp (x 1))⁻¹ *
          (G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 0 2 -
            G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 0 1 ^ 2) -
        Real.exp (x 1) / (2 * (1 + Real.exp (x 1)) ^ ((3 : ℝ) / 2)) *
          G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 0 1) := by
  have heq : (fun t ↦ deriv (fun s ↦ G.dynFreeEnergy (vec2 (x 0) s)) t) =
      fun t ↦ deriv (fun s ↦ G.dynFreeEnergy (vec2 s ((chiralSwap x) 1))) t := by
    ext t; congr 1; ext s
    rw [chiralSwap_one_coord, ← chiralSwap_vec2, G.dynFreeEnergy_chiral]
  rw [heq, ← chiralSwap_zero_coord x, G.second_partial_zero_dynFreeEnergy (chiralSwap x),
    chiralSwap_zero_coord, chiralSwap_one_coord,
    G.moment_chiral (rhoOfX (x 0)) (rhoOfX (x 1)) 0 2,
    G.moment_chiral (rhoOfX (x 0)) (rhoOfX (x 1)) 0 1]

/-- Variance-cumulant Laplacian formula for $\nabla^2 \lambda(\boldsymbol{x}) =
\partial_{x_0}^2 \lambda(\boldsymbol{x}) + \partial_{x_1}^2 \lambda(\boldsymbol{x})$. -/
theorem laplacian_dynFreeEnergy (x : R2) :
    deriv (fun t ↦ deriv (fun s ↦ G.dynFreeEnergy (vec2 s (x 1))) t) (x 0) +
        deriv (fun t ↦ deriv (fun s ↦ G.dynFreeEnergy (vec2 (x 0) s)) t) (x 1) =
      Δ⁻¹ * (((1 + Real.exp (x 0))⁻¹ *
            (G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 2 0 -
              G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 1 0 ^ 2) -
          Real.exp (x 0) / (2 * (1 + Real.exp (x 0)) ^ ((3 : ℝ) / 2)) *
            G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 1 0) +
        ((1 + Real.exp (x 1))⁻¹ *
            (G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 0 2 -
              G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 0 1 ^ 2) -
          Real.exp (x 1) / (2 * (1 + Real.exp (x 1)) ^ ((3 : ℝ) / 2)) *
            G.moment (rhoOfX (x 0)) (rhoOfX (x 1)) 0 1)) := by
  rw [G.second_partial_zero_dynFreeEnergy x, G.second_partial_one_dynFreeEnergy x, ← mul_add]

end MomentsAndDerivatives

end CrossingCorrelator

end Papers.arxiv_2603_28853
