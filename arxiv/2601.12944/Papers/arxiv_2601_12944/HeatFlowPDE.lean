module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Spatial Regularity and Evolution PDEs along the Heat Flow

Spatial smoothness, differentiation under the integral sign, the linear heat equation and
initial-data convergence for $\phi_t = p_t * \phi_0$, the nonlinear evolution equation for the
transformed density $u_t = \phi_t^{1/(1+\delta)}$, and third-order spatial chain-rule expansions
for powers $\phi^r$:
- $\partial_t \phi_t = \Delta \phi_t$ for $t > 0$ (`hasDerivAt_heatFlow`,
  `isHeatEquationSolution_heatFlow`);
- $\lim_{t \to 0^+} \phi_t = \phi_0$ in $L^1(E)$ (`tendsto_eLpNorm_heatFlow_sub_zero`,
  `tendsto_integral_abs_heatFlow_sub_zero`) and pointwise at continuity points
  (`tendsto_heatFlow_at_continuousAt`);
- $\partial_t u_t = \Delta u_t + \delta \frac{\|\nabla u_t\|^2}{u_t}$ for $\delta \ne -1$, $t > 0$
  (`hasDerivAt_transformedDensity`);
- First-, second-, and third-order Fréchet derivative formulas for $\phi^r$
  (`fderiv_rpow_apply`, `iteratedFDeriv_two_rpow_apply`, `iteratedFDeriv_three_rpow_apply`).

## Main declarations

- `exists_norm_iteratedFDeriv_heatKernel_le_const`, `contDiff_heatFlow`,
  `fderiv_heatFlow`, `iteratedFDeriv_heatFlow`, `laplacian_heatFlow`, `hasDerivAt_heatFlow`,
  `isHeatEquationSolution_heatFlow`, `tendsto_eLpNorm_heatFlow_sub_zero`,
  `tendsto_integral_abs_heatFlow_sub_zero`, `tendsto_heatFlow_at_continuousAt`.
- `contDiff_transformedDensity`, `contDiff_sqrt_transformedDensity`,
  `hasDerivAt_transformedDensity`.
- `fderiv_rpow_apply`, `iteratedFDeriv_two_rpow_apply`, `iteratedFDeriv_three_rpow_apply`.

## Source correspondence

- `mm.tex`:
  - Section 2: Equation `\eqref{eq:ieee1}` (`hasDerivAt_heatFlow`,
    `isHeatEquationSolution_heatFlow`, `tendsto_eLpNorm_heatFlow_sub_zero`,
    `tendsto_integral_abs_heatFlow_sub_zero`, `tendsto_heatFlow_at_continuousAt`),
    Lemma 1 (`\label{eq:ieee2}`, `hasDerivAt_transformedDensity`).
  - Section 3: first-, second-, and third-order derivative formulas for
    $u_t = \phi_t^{1/(1+\delta)}$ and $\sqrt{u_t} = \phi_t^{1/(2(1+\delta))}$
    (`fderiv_rpow_apply`, `iteratedFDeriv_two_rpow_apply`, `iteratedFDeriv_three_rpow_apply`).
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section HeatKernelUniformBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For fixed $t > 0$ and order $m \in \mathbb{N}$, the $m$-th spatial Fréchet derivative of
`heatKernel t` is uniformly bounded in operator norm across $E$. -/
theorem exists_norm_iteratedFDeriv_heatKernel_le_const {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∃ C > 0, ∀ z : E, ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) z‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbd⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) m
  set M := (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2)
  refine ⟨C₀ * t ^ (-(m : ℝ) / 2) * M, by positivity, fun z ↦ ?_⟩
  calc ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) z‖
      ≤ C₀ * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) z := hbd t ht z
    _ ≤ C₀ * t ^ (-(m : ℝ) / 2) * M :=
        mul_le_mul_of_nonneg_left (heatKernel_le (by positivity) z) (by positivity)

/-- Uniform bound on `Δ (heatKernel s) z` for $s \in (t/2, 3t/2)$ when $t > 0$. -/
private theorem exists_abs_laplacian_heatKernel_loc_le [FiniteDimensional ℝ E]
    {t : ℝ} (ht : 0 < t) :
    ∃ B > 0, ∀ s ∈ ball t (t / 2), ∀ z : E, |Δ (heatKernel s : E → ℝ) z| ≤ B := by
  obtain ⟨C₂, hC₂, hbd₂⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) 2
  set d := (finrank ℝ E : ℝ)
  set M := (4 * π * t) ^ (-d / 2)
  refine ⟨d * C₂ * (t / 2) ^ (-(2 : ℝ) / 2) * M + 1, by positivity, fun s hs z ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have hs_lo : t / 2 < s := by linarith
  have hs_pos : 0 < s := by linarith
  have hK2s : heatKernel (2 * s) z ≤ M := by
    calc heatKernel (2 * s) z
        ≤ (4 * π * (2 * s)) ^ (-d / 2) := heatKernel_le (by positivity) z
      _ ≤ (4 * π * t) ^ (-d / 2) :=
          rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hsrpow : s ^ (-(2 : ℝ) / 2) ≤ (t / 2) ^ (-(2 : ℝ) / 2) :=
    rpow_le_rpow_of_nonpos (by positivity) hs_lo.le (by norm_num)
  have hlap : |Δ (heatKernel s : E → ℝ) z| ≤
      d * ‖iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) z‖ := by
    rw [← Real.norm_eq_abs, laplacian_eq_traceL_iteratedFDeriv]
    simp only [sum_apply, ContinuousMultilinearMap.apply_apply]
    calc ‖∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) z
            ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]‖
        ≤ ∑ i : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) z
            ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) z‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine ((iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) z).le_opNorm _).trans ?_
          have hprod : (∏ j : Fin 2, ‖(![stdOrthonormalBasis ℝ E i,
              stdOrthonormalBasis ℝ E i] : Fin 2 → E) j‖) = 1 := by
            simp [Fin.prod_univ_two, (stdOrthonormalBasis ℝ E).norm_eq_one i]
          rw [hprod, mul_one]
      _ = d * ‖iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) z‖ := by simp [d]
  calc |Δ (heatKernel s : E → ℝ) z|
      ≤ d * ‖iteratedFDeriv ℝ 2 (heatKernel s : E → ℝ) z‖ := hlap
    _ ≤ d * (C₂ * s ^ (-(2 : ℝ) / 2) * heatKernel (2 * s) z) :=
        mul_le_mul_of_nonneg_left (hbd₂ s hs_pos z) (Nat.cast_nonneg _)
    _ ≤ d * (C₂ * (t / 2) ^ (-(2 : ℝ) / 2) * M) := by
        have h1 : C₂ * s ^ (-(2 : ℝ) / 2) * heatKernel (2 * s) z ≤
            C₂ * (t / 2) ^ (-(2 : ℝ) / 2) * M := by
          have hb : 0 ≤ heatKernel (2 * s) z := (heatKernel_pos (by positivity) z).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsrpow hC₂.le) hK2s hb (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ d * C₂ * (t / 2) ^ (-(2 : ℝ) / 2) * M + 1 := by linarith

end HeatKernelUniformBounds

section ParametricSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- First-order Fréchet derivative of $x \mapsto \int_E \phi_0(y) \cdot F(x - y)\,dy$ when
$F : E \to \mathbb{R}$ is $C^1$ with bounded value and derivative and $\phi_0 \in L^1(E)$. -/
private lemma hasFDerivAt_integral_sub_mul {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {C₀ C₁ : ℝ} (hC₀ : ∀ z : E, |F z| ≤ C₀) (hC₁ : ∀ z : E, ‖fderiv ℝ F z‖ ≤ C₁)
    {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume) (x₀ : E) :
    HasFDerivAt (fun x : E ↦ ∫ y : E, φ₀ y * F (x - y))
      (∫ y : E, φ₀ y • fderiv ℝ F (x₀ - y)) x₀ := by
  let G : E → E → ℝ := fun x y ↦ φ₀ y * F (x - y)
  let G' : E → E → E →L[ℝ] ℝ := fun x y ↦ φ₀ y • fderiv ℝ F (x - y)
  have hdiffF : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hcontF : Continuous F := hF.continuous
  have hcontDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hmeas : ∀ x : E, AEStronglyMeasurable (G x) volume := fun x ↦
    hφ.aestronglyMeasurable.mul
      (hcontF.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint0 : Integrable (G x₀) volume := by
    refine Integrable.mono' (hφ.norm.const_mul C₀) (hmeas x₀) (Eventually.of_forall fun y ↦ ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₀ _) (abs_nonneg _)
  have hmeas' : AEStronglyMeasurable (G' x₀) volume :=
    hφ.aestronglyMeasurable.smul
      (hcontDF.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := G') univ_mem
    (Eventually.of_forall hmeas) hint0 hmeas'
    (Eventually.of_forall fun y x _ ↦ by
      dsimp only [G']
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC₁ _) (abs_nonneg _))
    (hφ.norm.const_mul C₁)
    (Eventually.of_forall fun y x _ ↦ by
      dsimp only [G, G']
      have hsub : HasFDerivAt (fun z : E ↦ z - y) (ContinuousLinearMap.id ℝ E) x := by
        simpa [sub_eq_add_neg] using (hasFDerivAt_id (𝕜 := ℝ) x).add_const (-y)
      have hcomp := (hdiffF (x - y)).hasFDerivAt.comp x hsub
      simpa [smul_eq_mul] using hcomp.const_mul (φ₀ y))
  simpa [G, G'] using key

omit [MeasurableSpace E] [BorelSpace E] in
private lemma clm_real_eq_sum_basis (L : E →L[ℝ] ℝ) :
    L = ∑ i : Fin (Module.finrank ℝ E),
      (L (stdOrthonormalBasis ℝ E i) : ℝ) • innerSL ℝ (stdOrthonormalBasis ℝ E i) := by
  ext v
  simp only [sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have h1 := (stdOrthonormalBasis ℝ E).sum_repr v
  conv_lhs => rw [← h1]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, (stdOrthonormalBasis ℝ E).repr_apply_apply v i]

/-- Higher-order smoothness and iterated derivative formula for scalar parametric convolutions
$x \mapsto \int_E \phi_0(y) F(x - y)\,dy$ against an integrable function $\phi_0$. -/
private lemma contDiff_and_iteratedFDeriv_integral_sub_mul (m : ℕ) :
    ∀ {F : E → ℝ}, ContDiff ℝ m F → (∀ k ≤ m, ∃ C, ∀ z : E, ‖iteratedFDeriv ℝ k F z‖ ≤ C) →
      ∀ {φ₀ : E → ℝ}, Integrable φ₀ volume →
      ContDiff ℝ m (fun x : E ↦ ∫ y : E, φ₀ y * F (x - y)) ∧
        ∀ x : E, iteratedFDeriv ℝ m (fun x : E ↦ ∫ y : E, φ₀ y * F (x - y)) x =
          ∫ y : E, φ₀ y • iteratedFDeriv ℝ m F (x - y) := by
  induction m with
  | zero =>
    intro F hF hbd φ₀ hφ
    obtain ⟨C₀, hC₀⟩ := hbd 0 le_rfl
    have hC₀' : ∀ z : E, |F z| ≤ C₀ := fun z ↦ by
      simpa [norm_iteratedFDeriv_zero] using hC₀ z
    have hmeas : ∀ x : E, AEStronglyMeasurable (fun y : E ↦ φ₀ y * F (x - y)) volume := fun x ↦
      hφ.aestronglyMeasurable.mul
        (hF.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    refine ⟨contDiff_zero.mpr ?_, fun x ↦ ?_⟩
    · refine continuous_of_dominated hmeas
        (fun x ↦ Eventually.of_forall fun y ↦ ?_)
        (hφ.norm.const_mul C₀) (Eventually.of_forall fun y ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC₀' _) (abs_nonneg _)
      · exact continuous_const.mul (hF.continuous.comp (continuous_id.sub continuous_const))
    · have hint0 : Integrable (fun y : E ↦ φ₀ y • iteratedFDeriv ℝ 0 F (x - y)) volume := by
        refine Integrable.mono' (hφ.norm.const_mul C₀) ?_ (Eventually.of_forall fun y ↦ ?_)
        · exact hφ.aestronglyMeasurable.smul
            ((hF.continuous_iteratedFDeriv le_rfl).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable
        · rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC₀ _) (abs_nonneg _)
      apply ContinuousMultilinearMap.ext
      intro v
      rw [ContinuousMultilinearMap.integral_apply hint0 v]
      simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro F hF hbd φ₀ hφ
    obtain ⟨C₀, hC₀⟩ := hbd 0 (Nat.zero_le _)
    obtain ⟨C₁, hC₁⟩ := hbd 1 (Nat.succ_le_succ (Nat.zero_le _))
    have hC₀' : ∀ z : E, |F z| ≤ C₀ := fun z ↦ by
      simpa [norm_iteratedFDeriv_zero] using hC₀ z
    have hC₁' : ∀ z : E, ‖fderiv ℝ F z‖ ≤ C₁ := fun z ↦ by
      simpa [norm_iteratedFDeriv_fderiv] using hC₁ z
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    have hderiv : ∀ x : E, HasFDerivAt (fun x : E ↦ ∫ y : E, φ₀ y * F (x - y))
        (∫ y : E, φ₀ y • fderiv ℝ F (x - y)) x :=
      hasFDerivAt_integral_sub_mul hF1 hC₀' hC₁' hφ
    have hfderiv_eq : fderiv ℝ (fun x : E ↦ ∫ y : E, φ₀ y * F (x - y)) =
        fun x : E ↦ ∫ y : E, φ₀ y • fderiv ℝ F (x - y) :=
      funext fun x ↦ (hderiv x).fderiv
    have hDF : ContDiff ℝ m (fderiv ℝ F) := hF.fderiv_right le_rfl
    have hDF_int : ∀ x : E, Integrable (fun y : E ↦ φ₀ y • fderiv ℝ F (x - y)) volume := by
      intro x
      refine Integrable.mono' (hφ.norm.const_mul C₁) ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact hφ.aestronglyMeasurable.smul
          ((hF.continuous_fderiv (by norm_num)).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC₁' _) (abs_nonneg _)
    have hdir : ∀ w : E,
        ContDiff ℝ m (fun x : E ↦ fderiv ℝ (fun z : E ↦ ∫ y : E, φ₀ y * F (z - y)) x w) ∧
        ∀ x : E, iteratedFDeriv ℝ m
          (fun x : E ↦ fderiv ℝ (fun z : E ↦ ∫ y : E, φ₀ y * F (z - y)) x w) x =
            ∫ y : E, φ₀ y • iteratedFDeriv ℝ m (fun z : E ↦ fderiv ℝ F z w) (x - y) := by
      intro w
      have hrew : (fun x : E ↦ fderiv ℝ (fun z : E ↦ ∫ y : E, φ₀ y * F (z - y)) x w) =
          fun x : E ↦ ∫ y : E, φ₀ y * (fderiv ℝ F (x - y) w) := by
        ext x
        rw [hfderiv_eq]
        dsimp only
        rw [ContinuousLinearMap.integral_apply (hDF_int x) w]
        simp [smul_eq_mul]
      rw [hrew]
      have hFw : ContDiff ℝ m (fun z : E ↦ fderiv ℝ F z w) :=
        (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp hDF
      have hFw_bd : ∀ k ≤ m, ∃ C, ∀ z : E,
          ‖iteratedFDeriv ℝ k (fun z : E ↦ fderiv ℝ F z w) z‖ ≤ C := by
        intro k hk
        obtain ⟨C, hC⟩ := hbd (k + 1) (Nat.succ_le_succ hk)
        refine ⟨C * ‖w‖, fun z ↦ ?_⟩
        have hcomp_it : iteratedFDeriv ℝ k (fun z : E ↦ fderiv ℝ F z w) z =
            (ContinuousLinearMap.apply ℝ ℝ w).compContinuousMultilinearMap
              (iteratedFDeriv ℝ k (fderiv ℝ F) z) :=
          (ContinuousLinearMap.apply ℝ ℝ w).iteratedFDeriv_comp_left hDF.contDiffAt
            (WithTop.coe_le_coe.mpr (by exact_mod_cast hk))
        rw [hcomp_it]
        calc ‖(ContinuousLinearMap.apply ℝ ℝ w).compContinuousMultilinearMap
                (iteratedFDeriv ℝ k (fderiv ℝ F) z)‖
            ≤ ‖ContinuousLinearMap.apply ℝ ℝ w‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ F) z‖ :=
              ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ ‖w‖ * C := by
              have hw : ‖ContinuousLinearMap.apply ℝ ℝ w‖ ≤ ‖w‖ :=
                ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun L ↦ by
                  simpa [mul_comm] using L.le_opNorm w
              have hDFk : ‖iteratedFDeriv ℝ k (fderiv ℝ F) z‖ ≤ C := by
                simpa [norm_iteratedFDeriv_fderiv] using hC z
              exact mul_le_mul hw hDFk (norm_nonneg _) (norm_nonneg w)
          _ = C * ‖w‖ := mul_comm _ _
      exact ih hFw hFw_bd hφ
    have hcd_m : ContDiff ℝ m (fderiv ℝ (fun z : E ↦ ∫ y : E, φ₀ y * F (z - y))) := by
      have hexp : fderiv ℝ (fun z : E ↦ ∫ y : E, φ₀ y * F (z - y)) =
          fun x : E ↦ ∑ i : Fin (Module.finrank ℝ E),
            (fderiv ℝ (fun z : E ↦ ∫ y : E, φ₀ y * F (z - y)) x (stdOrthonormalBasis ℝ E i) : ℝ) •
              innerSL ℝ (stdOrthonormalBasis ℝ E i) :=
        funext fun x ↦ clm_real_eq_sum_basis _
      rw [hexp]
      refine ContDiff.sum fun i _ ↦ ?_
      exact (hdir (stdOrthonormalBasis ℝ E i)).1.smul contDiff_const
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      exact ⟨fun x ↦ (hderiv x).differentiableAt, fun h ↦ by simp at h, hcd_m⟩
    · apply ContinuousMultilinearMap.ext
      intro v
      have hsucc_r : iteratedFDeriv ℝ (m + 1) (fun x : E ↦ ∫ y : E, φ₀ y * F (x - y)) x v =
          iteratedFDeriv ℝ m
            (fun x : E ↦ fderiv ℝ (fun z : E ↦ ∫ y : E, φ₀ y * F (z - y)) x (v (Fin.last m))) x
            (Fin.init v) := by
        rw [iteratedFDeriv_succ_apply_right]
        have hcomp_vl : iteratedFDeriv ℝ m
            (fun x : E ↦ fderiv ℝ (fun z : E ↦ ∫ y : E, φ₀ y * F (z - y)) x (v (Fin.last m))) x =
            (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last m))).compContinuousMultilinearMap
              (iteratedFDeriv ℝ m (fderiv ℝ (fun z : E ↦ ∫ y : E, φ₀ y * F (z - y))) x) :=
          (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last m))).iteratedFDeriv_comp_left
            hcd_m.contDiffAt le_rfl
        rw [hcomp_vl]
        rfl
      rw [hsucc_r, (hdir (v (Fin.last m))).2 x]
      have hint_w : Integrable
          (fun y : E ↦
            φ₀ y • iteratedFDeriv ℝ m (fun z : E ↦ fderiv ℝ F z (v (Fin.last m))) (x - y))
          volume := by
        obtain ⟨Ck, hCk⟩ := hbd (m + 1) le_rfl
        have hFw_cd : ContDiff ℝ m (fun z : E ↦ fderiv ℝ F z (v (Fin.last m))) :=
          (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last m))).contDiff.comp hDF
        refine Integrable.mono' (hφ.norm.const_mul (Ck * ‖v (Fin.last m)‖)) ?_
          (Eventually.of_forall fun y ↦ ?_)
        · exact hφ.aestronglyMeasurable.smul
            ((hFw_cd.continuous_iteratedFDeriv le_rfl).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable
        · rw [norm_smul, Real.norm_eq_abs, mul_comm]
          have hcomp_it :
              iteratedFDeriv ℝ m (fun z : E ↦ fderiv ℝ F z (v (Fin.last m))) (x - y) =
              (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last m))).compContinuousMultilinearMap
                (iteratedFDeriv ℝ m (fderiv ℝ F) (x - y)) :=
            (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last m))).iteratedFDeriv_comp_left
              hDF.contDiffAt le_rfl
          have hnorm_le :
              ‖iteratedFDeriv ℝ m (fun z : E ↦ fderiv ℝ F z (v (Fin.last m))) (x - y)‖ ≤
              Ck * ‖v (Fin.last m)‖ := by
            rw [hcomp_it]
            calc ‖(ContinuousLinearMap.apply ℝ ℝ (v (Fin.last m))).compContinuousMultilinearMap
                    (iteratedFDeriv ℝ m (fderiv ℝ F) (x - y))‖
                ≤ ‖ContinuousLinearMap.apply ℝ ℝ (v (Fin.last m))‖ *
                    ‖iteratedFDeriv ℝ m (fderiv ℝ F) (x - y)‖ :=
                  ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
              _ ≤ ‖v (Fin.last m)‖ * Ck := by
                  have hw : ‖ContinuousLinearMap.apply ℝ ℝ (v (Fin.last m))‖ ≤ ‖v (Fin.last m)‖ :=
                    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L ↦ by
                      simpa [mul_comm] using L.le_opNorm (v (Fin.last m))
                  have hDFk : ‖iteratedFDeriv ℝ m (fderiv ℝ F) (x - y)‖ ≤ Ck := by
                    simpa [norm_iteratedFDeriv_fderiv] using hCk (x - y)
                  exact mul_le_mul hw hDFk (norm_nonneg _) (norm_nonneg _)
              _ = Ck * ‖v (Fin.last m)‖ := mul_comm _ _
          exact mul_le_mul_of_nonneg_right hnorm_le (abs_nonneg _)
      obtain ⟨Cm1, hCm1⟩ := hbd (m + 1) le_rfl
      have hint_full : Integrable
          (fun y : E ↦ φ₀ y • iteratedFDeriv ℝ (m + 1) F (x - y)) volume := by
        refine Integrable.mono' (hφ.norm.const_mul Cm1) ?_ (Eventually.of_forall fun y ↦ ?_)
        · exact hφ.aestronglyMeasurable.smul
            ((hF.continuous_iteratedFDeriv le_rfl).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable
        · rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hCm1 _) (abs_nonneg _)
      rw [ContinuousMultilinearMap.integral_apply hint_w (Fin.init v),
        ContinuousMultilinearMap.integral_apply hint_full v]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have hcomp_it :
          iteratedFDeriv ℝ m (fun z : E ↦ fderiv ℝ F z (v (Fin.last m))) (x - y) =
          (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last m))).compContinuousMultilinearMap
            (iteratedFDeriv ℝ m (fderiv ℝ F) (x - y)) :=
        (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last m))).iteratedFDeriv_comp_left
          hDF.contDiffAt le_rfl
      simp [hcomp_it, iteratedFDeriv_succ_apply_right]

/-- Spatial $C^\infty$ smoothness of `heatFlow φ₀ t` for any $t > 0$ and integrable $\phi_0$. -/
theorem contDiff_heatFlow {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume)
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ (⊤ : ℕ∞) (heatFlow φ₀ t) := by
  rw [contDiff_infty]
  intro m
  have heq : heatFlow φ₀ t = fun x : E ↦ ∫ y : E, φ₀ y * heatKernel t (x - y) := by
    ext x
    simp [heatFlow_apply, mul_comm]
  rw [heq]
  refine (contDiff_and_iteratedFDeriv_integral_sub_mul m (contDiff_heatKernel t)
    (fun k _ ↦ ?_) hφ).1
  obtain ⟨C, _, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := E) ht k
  exact ⟨C, hC⟩

/-- Formula for the $m$-th spatial Fréchet derivative of `heatFlow φ₀ t` for $t > 0$. -/
theorem iteratedFDeriv_heatFlow {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume)
    {t : ℝ} (ht : 0 < t) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (heatFlow φ₀ t) x =
      ∫ y : E, φ₀ y • iteratedFDeriv ℝ m (heatKernel t : E → ℝ) (x - y) := by
  have heq : heatFlow φ₀ t = fun x : E ↦ ∫ y : E, φ₀ y * heatKernel t (x - y) := by
    ext z
    simp [heatFlow_apply, mul_comm]
  rw [heq]
  refine (contDiff_and_iteratedFDeriv_integral_sub_mul m (contDiff_heatKernel t)
    (fun k _ ↦ ?_) hφ).2 x
  obtain ⟨C, _, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := E) ht k
  exact ⟨C, hC⟩

/-- First-order Fréchet derivative of `heatFlow φ₀ t` for $t > 0$. -/
theorem fderiv_heatFlow {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume)
    {t : ℝ} (ht : 0 < t) (x : E) :
    fderiv ℝ (heatFlow φ₀ t) x =
      ∫ y : E, φ₀ y • fderiv ℝ (heatKernel t : E → ℝ) (x - y) := by
  have heq : heatFlow φ₀ t = fun x : E ↦ ∫ y : E, φ₀ y * heatKernel t (x - y) := by
    ext z
    simp [heatFlow_apply, mul_comm]
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := E) ht 0
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := E) ht 1
  rw [heq]
  exact (hasFDerivAt_integral_sub_mul (contDiff_heatKernel t)
    (fun z ↦ by simpa [norm_iteratedFDeriv_zero] using hC₀ z)
    (fun z ↦ by simpa [norm_iteratedFDeriv_fderiv] using hC₁ z) hφ x).fderiv

/-- Spatial Laplacian of `heatFlow φ₀ t` for $t > 0$:
$\Delta \phi_t(x) = \int_E \Delta p_t(x - y) \phi_0(y)\,dy$. -/
theorem laplacian_heatFlow {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume)
    {t : ℝ} (ht : 0 < t) (x : E) :
    Δ (heatFlow φ₀ t) x = ∫ y : E, Δ (heatKernel t : E → ℝ) (x - y) * φ₀ y := by
  rw [laplacian_eq_traceL_iteratedFDeriv, iteratedFDeriv_heatFlow hφ ht 2 x]
  set L : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ := ∑ i : Fin (finrank ℝ E),
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  obtain ⟨C₂, _, hC₂⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := E) ht 2
  have hint : Integrable
      (fun y : E ↦ φ₀ y • iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) (x - y)) volume := by
    refine Integrable.mono' (hφ.norm.const_mul C₂) ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact hφ.aestronglyMeasurable.smul
        (((contDiff_heatKernel t).continuous_iteratedFDeriv le_rfl).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC₂ _) (abs_nonneg _)
  rw [← L.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [L]
  rw [map_smul, smul_eq_mul, mul_comm, laplacian_eq_traceL_iteratedFDeriv]

/-- **Heat equation**: for any $t > 0$ and integrable $\phi_0$,
$\partial_t \phi_t(x) = \Delta \phi_t(x)$. -/
theorem hasDerivAt_heatFlow {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume)
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s : ℝ ↦ heatFlow φ₀ s x) (Δ (heatFlow φ₀ t) x) t := by
  obtain ⟨B, _, hB⟩ := exists_abs_laplacian_heatKernel_loc_le (E := E) ht
  have hball : ball t (t / 2) ∈ 𝓝 t := ball_mem_nhds t (half_pos ht)
  let F : ℝ → E → ℝ := fun s y ↦ heatKernel s (x - y) * φ₀ y
  let F' : ℝ → E → ℝ := fun s y ↦ Δ (heatKernel s : E → ℝ) (x - y) * φ₀ y
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦
      ((contDiff_heatKernel s (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := E) ht 0
  have hint0 : Integrable (F t) volume := by
    refine Integrable.mono' (hφ.norm.const_mul C₀) ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((contDiff_heatKernel t (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hφ.aestronglyMeasurable
    · dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul]
      have hK := hC₀ (x - y)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hK
      exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
  have hmeas' : AEStronglyMeasurable (F' t) volume :=
    (((contDiff_heatKernel t (k := 2)).continuous_laplacian).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    hball hmeas hint0 hmeas'
    (Eventually.of_forall fun y s hs ↦ by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB s hs _) (abs_nonneg _))
    (hφ.norm.const_mul B)
    (Eventually.of_forall fun y s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs_pos : 0 < s := by linarith
      dsimp only [F, F']
      exact (hasDerivAt_heatKernel hs_pos (x - y)).mul_const (φ₀ y))).2
  simpa [F, F', heatFlow_apply, laplacian_heatFlow hφ ht x] using key

/-- **Linear heat equation**: `heatFlow φ₀` satisfies
`InformationTheory.IsHeatEquationSolution`. -/
theorem isHeatEquationSolution_heatFlow {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume) :
    InformationTheory.IsHeatEquationSolution (heatFlow φ₀) :=
  fun _ ht x ↦ hasDerivAt_heatFlow hφ ht x

/-- **Initial-data $L^1$ convergence (`\eqref{eq:ieee1}`, $\lim_{t \to 0} \phi_t = \phi_0$)**:
for any integrable $\phi_0 : E \to \mathbb{R}$,
$\|\phi_t - \phi_0\|_{L^1(E)} \to 0$ in `eLpNorm` as $t \to 0^+$. -/
theorem tendsto_eLpNorm_heatFlow_sub_zero {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x : E ↦ heatFlow φ₀ t x - φ₀ x) 1 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by simp
  let f : Lp ℝ 1 volume := (memLp_one_iff_integrable.mpr hφ).toLp φ₀
  have htend_lp := TauCeti.tendsto_convolutionLp_heatKernel (E := E) (F := ℝ) hp1 f
  have htend_norm : Tendsto (fun t : ℝ ↦ ‖convolutionLp hp1 (heatKernel t) volume f - f‖)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htend_lp
  have htend_enn : Tendsto
      (fun t : ℝ ↦ ‖convolutionLp hp1 (heatKernel t) volume f - f‖ₑ)
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_norm
    rw [ENNReal.ofReal_zero] at hcomp
    exact hcomp.congr fun t ↦ by simp [ofReal_norm]
  refine htend_enn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  let t₀ : ℝ≥0 := ⟨t, ht_pos.le⟩
  have ht₀_ne : t₀ ≠ 0 := NNReal.coe_ne_zero.mp ht_pos.ne'
  have hsemi : convolutionLp hp1 (heatKernel t) volume f = heatSemigroup hp1 t₀ f := by
    change convolutionLp hp1 (heatKernel (t₀ : ℝ)) volume f = _
    rw [TauCeti.heatSemigroup_apply hp1 ht₀_ne]
  have hconv_ae : (⇑(convolutionLp hp1 (heatKernel t) volume f) : E → ℝ) =ᵐ[volume]
      heatFlow φ₀ t := by
    rw [hsemi, heatFlow_def]
    exact TauCeti.heatSemigroup_ae_eq_convolution hp1 ht₀_ne (memLp_one_iff_integrable.mpr hφ)
  have hf_ae : (⇑f : E → ℝ) =ᵐ[volume] φ₀ := (memLp_one_iff_integrable.mpr hφ).coeFn_toLp
  have hdiff_ae : (⇑(convolutionLp hp1 (heatKernel t) volume f - f) : E → ℝ) =ᵐ[volume]
      fun x : E ↦ heatFlow φ₀ t x - φ₀ x := by
    filter_upwards [Lp.coeFn_sub (convolutionLp hp1 (heatKernel t) volume f) f,
      hconv_ae, hf_ae] with x hsub hx₁ hx₂
    rw [hsub]
    simp only [Pi.sub_apply, hx₁, hx₂]
  rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
  exact eLpNorm_congr_ae hdiff_ae

/-- **Initial-data $L^1$ integral convergence (`\eqref{eq:ieee1}`)**:
for any integrable $\phi_0 : E \to \mathbb{R}$,
$\int_E |\phi_t(x) - \phi_0(x)|\,dx \to 0$ as $t \to 0^+$. -/
theorem tendsto_integral_abs_heatFlow_sub_zero {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume) :
    Tendsto (fun t : ℝ ↦ ∫ x : E, |heatFlow φ₀ t x - φ₀ x|) (𝓝[>] 0) (𝓝 0) := by
  have htend := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (tendsto_eLpNorm_heatFlow_sub_zero hφ)
  simp only [ENNReal.toReal_zero] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hint_t : Integrable (heatFlow φ₀ t) volume := by
    rw [heatFlow_def]
    exact (integrable_heatKernel ht_pos).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hφ
  have hsub_int : Integrable (fun x : E ↦ heatFlow φ₀ t x - φ₀ x) volume := hint_t.sub hφ
  dsimp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hsub_int,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [Real.norm_eq_abs]

/-- **Pointwise initial-data convergence (`\eqref{eq:ieee1}`)**:
for any integrable $\phi_0 : E \to \mathbb{R}$ and any point $x_0$ of continuity of $\phi_0$,
$\lim_{t \to 0^+} \phi_t(x_0) = \phi_0(x_0)$. -/
theorem tendsto_heatFlow_at_continuousAt {φ₀ : E → ℝ} (hφ : Integrable φ₀ volume)
    {x₀ : E} (hx₀ : ContinuousAt φ₀ x₀) :
    Tendsto (fun t : ℝ ↦ heatFlow φ₀ t x₀) (𝓝[>] 0) (𝓝 (φ₀ x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hx₀ (ε / 2) (half_pos hε)
  set d := (finrank ℝ E : ℝ)
  have hcompl : Tendsto (fun t : ℝ ↦ ∫ z in (ball (0 : E) r)ᶜ, heatKernel t z)
      (𝓝[>] 0) (𝓝 0) :=
    TauCeti.tendsto_setIntegral_compl_ball_heatKernel hr
  have hkernel_tail : Tendsto
      (fun t : ℝ ↦ (4 * π * t) ^ (-d / 2) * Real.exp (-r ^ 2 / (4 * t))) (𝓝[>] 0) (𝓝 0) := by
    have hinv_atTop : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hpow := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d / 2) (r ^ 2 / 4)
      (by positivity)).comp hinv_atTop
    have hscaled := (hpow.const_mul ((4 * π) ^ (-d / 2)))
    rw [mul_zero] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    dsimp only [Function.comp_apply]
    rw [Real.mul_rpow (by positivity) ht_pos.le, Real.inv_rpow ht_pos.le,
      ← Real.rpow_neg ht_pos.le, neg_div]
    have hexp : -(r ^ 2 / 4) * t⁻¹ = -r ^ 2 / (4 * t) := by ring
    rw [hexp]
    ring
  have htail_sum : Tendsto (fun t : ℝ ↦
      ((4 * π * t) ^ (-d / 2) * Real.exp (-r ^ 2 / (4 * t))) * (∫ y : E, |φ₀ y|) +
        |φ₀ x₀| * ∫ z in (ball (0 : E) r)ᶜ, heatKernel t z)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hkernel_tail.mul_const (∫ y : E, |φ₀ y|)).add (hcompl.const_mul |φ₀ x₀|)
  have htail_lt : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ((4 * π * t) ^ (-d / 2) * Real.exp (-r ^ 2 / (4 * t))) * (∫ y : E, |φ₀ y|) +
        |φ₀ x₀| * ∫ z in (ball (0 : E) r)ᶜ, heatKernel t z < ε / 2 :=
    htail_sum.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, htail_lt] with t ht htail
  have ht_pos : 0 < t := ht
  have hint1 : Integrable (fun z : E ↦ heatKernel t z * φ₀ (x₀ - z)) volume := by
    set M := (4 * π * t) ^ (-d / 2)
    have hφ_sub : Integrable (fun z : E ↦ φ₀ (x₀ - z)) volume :=
      (volume.measurePreserving_sub_left x₀).integrable_comp_emb
        (MeasurableEquiv.subLeft x₀).measurableEmbedding |>.mpr hφ
    refine (hφ_sub.norm.const_mul M).mono'
      ((contDiff_heatKernel t (k := 0)).continuous.aestronglyMeasurable.mul
        hφ_sub.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht_pos z), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (heatKernel_le ht_pos z) (abs_nonneg _)
  have hint2 : Integrable (fun z : E ↦ heatKernel t z * φ₀ x₀) volume :=
    (integrable_heatKernel ht_pos).mul_const _
  have hint_diff : Integrable (fun z : E ↦ heatKernel t z * (φ₀ (x₀ - z) - φ₀ x₀)) volume :=
    (hint1.sub hint2).congr (Eventually.of_forall fun z ↦ by simp [mul_sub])
  have heq_sub : heatFlow φ₀ t x₀ - φ₀ x₀ =
      ∫ z : E, heatKernel t z * (φ₀ (x₀ - z) - φ₀ x₀) := by
    have h1 : heatFlow φ₀ t x₀ = ∫ z : E, heatKernel t z * φ₀ (x₀ - z) := rfl
    have h2 : φ₀ x₀ = ∫ z : E, heatKernel t z * φ₀ x₀ := by
      rw [integral_mul_const, integral_heatKernel ht_pos, one_mul]
    conv_lhs => rw [h1, h2]
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    ring
  have hnorm_le : |heatFlow φ₀ t x₀ - φ₀ x₀| ≤
      ∫ z : E, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀| := by
    rw [heq_sub]
    calc |∫ z : E, heatKernel t z * (φ₀ (x₀ - z) - φ₀ x₀)|
        ≤ ∫ z : E, |heatKernel t z * (φ₀ (x₀ - z) - φ₀ x₀)| :=
          abs_integral_le_integral_abs
      _ = ∫ z : E, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀| := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_pos (heatKernel_pos ht_pos z)]
  have hint_abs : Integrable (fun z : E ↦ heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀|) volume :=
    hint_diff.norm.congr (Eventually.of_forall fun z ↦ by
      simp [Real.norm_eq_abs, abs_of_pos (heatKernel_pos ht_pos z)])
  have hsplit' : ∫ z : E, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀| =
      (∫ z in ball (0 : E) r, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀|) +
        (∫ z in (ball (0 : E) r)ᶜ, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀|) :=
    (integral_add_compl (s := ball (0 : E) r) measurableSet_ball hint_abs).symm
  have h_in_ball : ∫ z in ball (0 : E) r, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀| ≤ ε / 2 := by
    have hmono : ∫ z in ball (0 : E) r, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀| ≤
        ∫ z in ball (0 : E) r, heatKernel t z * (ε / 2) := by
      refine setIntegral_mono_on hint_abs.integrableOn
        ((integrable_heatKernel ht_pos).mul_const (ε / 2)).integrableOn
        measurableSet_ball fun z hz ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (heatKernel_pos ht_pos z).le
      have hdist : dist (x₀ - z) x₀ < r := by
        simpa [dist_eq_norm, Metric.mem_ball] using hz
      exact le_of_lt (by simpa [Real.dist_eq] using hball hdist)
    calc ∫ z in ball (0 : E) r, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀|
        ≤ ∫ z in ball (0 : E) r, heatKernel t z * (ε / 2) := hmono
      _ = (∫ z in ball (0 : E) r, heatKernel t z) * (ε / 2) := integral_mul_const _ _
      _ ≤ (∫ z : E, heatKernel t z) * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact setIntegral_le_integral (integrable_heatKernel ht_pos)
            (Eventually.of_forall fun z ↦ (heatKernel_pos ht_pos z).le)
      _ = ε / 2 := by rw [integral_heatKernel ht_pos, one_mul]
  have h_out_ball : ∫ z in (ball (0 : E) r)ᶜ, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀| ≤
      ((4 * π * t) ^ (-d / 2) * Real.exp (-r ^ 2 / (4 * t))) * (∫ y : E, |φ₀ y|) +
        |φ₀ x₀| * ∫ z in (ball (0 : E) r)ᶜ, heatKernel t z := by
    set C_tail := (4 * π * t) ^ (-d / 2) * Real.exp (-r ^ 2 / (4 * t))
    have hφ_sub : Integrable (fun z : E ↦ |φ₀ (x₀ - z)|) volume :=
      ((volume.measurePreserving_sub_left x₀).integrable_comp_emb
        (MeasurableEquiv.subLeft x₀).measurableEmbedding |>.mpr hφ).abs
    have hφ_sub_eq : ∫ z : E, |φ₀ (x₀ - z)| = ∫ y : E, |φ₀ y| :=
      integral_sub_left_eq_self (fun y : E ↦ |φ₀ y|) volume x₀
    have h1_int : Integrable (fun z : E ↦ C_tail * |φ₀ (x₀ - z)|) volume :=
      hφ_sub.const_mul C_tail
    have h2_int : Integrable (fun z : E ↦ |φ₀ x₀| * heatKernel t z) volume :=
      (integrable_heatKernel ht_pos).const_mul _
    have hmono : ∫ z in (ball (0 : E) r)ᶜ, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀| ≤
        ∫ z in (ball (0 : E) r)ᶜ, (C_tail * |φ₀ (x₀ - z)| + |φ₀ x₀| * heatKernel t z) := by
      refine setIntegral_mono_on hint_abs.integrableOn
        (h1_int.add h2_int).integrableOn measurableSet_ball.compl fun z hz ↦ ?_
      have hzr : r ≤ ‖z‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have hk_le : heatKernel t z ≤ C_tail := by
        rw [heatKernel_apply t z]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hzr) (by positivity)
      have htri : |φ₀ (x₀ - z) - φ₀ x₀| ≤ |φ₀ (x₀ - z)| + |φ₀ x₀| := abs_sub _ _
      calc heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀|
          ≤ heatKernel t z * (|φ₀ (x₀ - z)| + |φ₀ x₀|) :=
            mul_le_mul_of_nonneg_left htri (heatKernel_pos ht_pos z).le
        _ = heatKernel t z * |φ₀ (x₀ - z)| + |φ₀ x₀| * heatKernel t z := by ring
        _ ≤ C_tail * |φ₀ (x₀ - z)| + |φ₀ x₀| * heatKernel t z := by gcongr
    calc ∫ z in (ball (0 : E) r)ᶜ, heatKernel t z * |φ₀ (x₀ - z) - φ₀ x₀|
        ≤ ∫ z in (ball (0 : E) r)ᶜ, (C_tail * |φ₀ (x₀ - z)| + |φ₀ x₀| * heatKernel t z) := hmono
      _ = (∫ z in (ball (0 : E) r)ᶜ, C_tail * |φ₀ (x₀ - z)|) +
            (∫ z in (ball (0 : E) r)ᶜ, |φ₀ x₀| * heatKernel t z) :=
          integral_add h1_int.integrableOn h2_int.integrableOn
      _ ≤ (∫ z : E, C_tail * |φ₀ (x₀ - z)|) +
            (∫ z in (ball (0 : E) r)ᶜ, |φ₀ x₀| * heatKernel t z) :=
          add_le_add
            (setIntegral_le_integral h1_int
              (Eventually.of_forall fun z ↦ mul_nonneg (by positivity) (abs_nonneg _)))
            le_rfl
      _ = C_tail * (∫ y : E, |φ₀ y|) + |φ₀ x₀| * ∫ z in (ball (0 : E) r)ᶜ, heatKernel t z := by
          rw [integral_const_mul, hφ_sub_eq, integral_const_mul]
  rw [Real.dist_eq]
  linarith

end ParametricSmoothness

section TransformedDensityPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Spatial $C^\infty$ smoothness of `transformedDensity δ φ₀ t` for $t > 0$ and any probability
density $\phi_0$. -/
theorem contDiff_transformedDensity {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (transformedDensity δ φ₀ t) := by
  rw [contDiff_infty]
  intro m
  have heq : transformedDensity δ φ₀ t =
      (fun r : ℝ ↦ r ^ ((1 : ℝ) / (1 + δ))) ∘ heatFlow φ₀ t := by
    ext x
    rfl
  rw [heq]
  exact ((contDiff_heatFlow hφ.integrable ht).of_le
    (WithTop.coe_le_coe.mpr le_top)).rpow_const_of_ne
    fun x ↦ (heatFlow_pos hφ ht x).ne'

/-- Spatial $C^\infty$ smoothness of $\sqrt{u_t}$ for $t > 0$ and any probability
density $\phi_0$. -/
theorem contDiff_sqrt_transformedDensity {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E ↦ Real.sqrt (transformedDensity δ φ₀ t x)) := by
  have heq : (fun x : E ↦ Real.sqrt (transformedDensity δ φ₀ t x)) =
      (fun r : ℝ ↦ r ^ ((1 : ℝ) / (2 * (1 + δ)))) ∘ heatFlow φ₀ t := by
    ext x
    simp only [Function.comp_apply, transformedDensity_apply, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (heatFlow_nonneg hφ ht x)]
    congr 1
    field_simp
  rw [heq, contDiff_infty]
  intro m
  exact ((contDiff_heatFlow hφ.integrable ht).of_le
    (WithTop.coe_le_coe.mpr le_top)).rpow_const_of_ne
    fun x ↦ (heatFlow_pos hφ ht x).ne'

/-- **Nonlinear evolution PDE**: for $\delta \ne -1$, $t > 0$, and any
probability density $\phi_0$, $u_t = \phi_t^{1/(1+\delta)}$ satisfies
$\partial_t u_t = \Delta u_t + \delta \frac{\|\nabla u_t\|^2}{u_t}$. -/
theorem hasDerivAt_transformedDensity {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ : δ ≠ -1)
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s : ℝ ↦ transformedDensity δ φ₀ s x)
      (Δ (transformedDensity δ φ₀ t) x +
        δ * (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) t := by
  set p := (1 : ℝ) / (1 + δ)
  have hp : p ≠ 0 := one_div_ne_zero (by grind)
  set φ := heatFlow φ₀ t
  have hφ_pos : 0 < φ x := heatFlow_pos hφ ht x
  have hφ_cd : ContDiff ℝ 2 φ :=
    (contDiff_heatFlow hφ.integrable ht).of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ_diff : DifferentiableAt ℝ φ x := (hφ_cd.differentiable (by norm_num)).differentiableAt
  -- Time derivative: ∂_t u_t = p φ_t^{p-1} Δ φ_t
  have ht_deriv : HasDerivAt (fun s : ℝ ↦ transformedDensity δ φ₀ s x)
      (p * (φ x) ^ (p - 1) * Δ φ x) t := by
    have h1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hφ_pos.ne')
    have h2 := hasDerivAt_heatFlow hφ.integrable ht x
    change HasDerivAt ((fun r : ℝ ↦ r ^ p) ∘ fun s : ℝ ↦ heatFlow φ₀ s x) _ t
    convert h1.comp t h2 using 1
  -- Spatial gradient: ∇ u_t = p φ_t^{p-1} ∇ φ_t
  have hgrad_eq : ∇ (transformedDensity δ φ₀ t) x = (p * (φ x) ^ (p - 1)) • ∇ φ x := by
    have h1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hφ_pos.ne')
    have hcomp : HasFDerivAt (transformedDensity δ φ₀ t)
        ((p * (φ x) ^ (p - 1)) • fderiv ℝ φ x) x := by
      have hc := h1.comp_hasFDerivAt x hφ_diff.hasFDerivAt
      change HasFDerivAt ((fun r : ℝ ↦ r ^ p) ∘ heatFlow φ₀ t) _ x
      simpa [p, φ] using hc
    simp [gradient, hcomp.fderiv, map_smul]
  -- Spatial Laplacian: Δ u_t = p(p-1) φ_t^{p-2} ‖∇ φ_t‖² + p φ_t^{p-1} Δ φ_t
  have hF_cd : ContDiffAt ℝ 2 (fun r : ℝ ↦ r ^ p) (φ x) :=
    (contDiffAt_id (𝕜 := ℝ) (n := (2 : WithTop ℕ∞)) (x := φ x)).rpow_const_of_ne hφ_pos.ne'
  have hlap_eq : Δ (transformedDensity δ φ₀ t) x =
      p * (p - 1) * (φ x) ^ (p - 2) * ‖∇ φ x‖ ^ 2 + p * (φ x) ^ (p - 1) * Δ φ x := by
    have hcomp : Δ ((fun r : ℝ ↦ r ^ p) ∘ φ) x =
        deriv (deriv (fun r : ℝ ↦ r ^ p)) (φ x) * ‖∇ φ x‖ ^ 2 +
          deriv (fun r : ℝ ↦ r ^ p) (φ x) * Δ φ x :=
      hF_cd.laplacian_comp hφ_cd.contDiffAt
    have hd1 : deriv (fun r : ℝ ↦ r ^ p) =ᶠ[𝓝 (φ x)] fun r : ℝ ↦ p * r ^ (p - 1) := by
      filter_upwards [eventually_ne_nhds hφ_pos.ne'] with r hr
      exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hr)).deriv
    have hd1_at : deriv (fun r : ℝ ↦ r ^ p) (φ x) = p * (φ x) ^ (p - 1) :=
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hφ_pos.ne')).deriv
    have hd2_at : deriv (deriv (fun r : ℝ ↦ r ^ p)) (φ x) = p * (p - 1) * (φ x) ^ (p - 2) := by
      rw [hd1.deriv_eq]
      have h2 := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hφ_pos.ne')).const_mul p).deriv
      have hexp : p - 1 - 1 = p - 2 := by ring
      rw [h2, hexp]
      ring
    have hfun : (fun r : ℝ ↦ r ^ p) ∘ φ = transformedDensity δ φ₀ t := by
      ext z
      rfl
    rw [hfun] at hcomp
    rw [hcomp, hd1_at, hd2_at]
  -- Algebraic matching of nonlinear gradient term
  suffices hmatch : Δ (transformedDensity δ φ₀ t) x +
      δ * (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x) =
      p * (φ x) ^ (p - 1) * Δ φ x by
    rwa [hmatch]
  rw [hlap_eq, hgrad_eq, transformedDensity_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  change p * (p - 1) * (φ x) ^ (p - 2) * ‖∇ φ x‖ ^ 2 + p * (φ x) ^ (p - 1) * Δ φ x +
      δ * ((p * (φ x) ^ (p - 1)) ^ 2 * ‖∇ φ x‖ ^ 2 / (φ x) ^ p) =
      p * (φ x) ^ (p - 1) * Δ φ x
  have hpow1 : (φ x) ^ (p - 1) * (φ x) ^ (p - 1) = (φ x) ^ (2 * p - 2) := by
    rw [← Real.rpow_add hφ_pos]
    ring_nf
  have hpow2 : (φ x) ^ (2 * p - 2) / (φ x) ^ p = (φ x) ^ (p - 2) := by
    rw [← Real.rpow_sub hφ_pos]
    ring_nf
  have hδ_rel : δ = (1 - p) / p := by
    simp only [p]
    field_simp [show (1 : ℝ) + δ ≠ 0 by grind]
    ring
  calc p * (p - 1) * (φ x) ^ (p - 2) * ‖∇ φ x‖ ^ 2 + p * (φ x) ^ (p - 1) * Δ φ x +
        δ * ((p * (φ x) ^ (p - 1)) ^ 2 * ‖∇ φ x‖ ^ 2 / (φ x) ^ p)
      = p * (p - 1) * (φ x) ^ (p - 2) * ‖∇ φ x‖ ^ 2 + p * (φ x) ^ (p - 1) * Δ φ x +
          δ * (p ^ 2 * ((φ x) ^ (2 * p - 2) / (φ x) ^ p) * ‖∇ φ x‖ ^ 2) := by
          rw [mul_pow, sq ((φ x) ^ (p - 1)), hpow1]
          ring
    _ = p * (p - 1) * (φ x) ^ (p - 2) * ‖∇ φ x‖ ^ 2 + p * (φ x) ^ (p - 1) * Δ φ x +
          ((1 - p) / p) * (p ^ 2 * (φ x) ^ (p - 2) * ‖∇ φ x‖ ^ 2) := by
          rw [hpow2, hδ_rel]
    _ = p * (φ x) ^ (p - 1) * Δ φ x := by
          field_simp [hp]
          ring

end TransformedDensityPDE

section PowerChainRuleOrderThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order directional derivative of $y \mapsto (\phi(y))^r$ when $\phi$ is $C^1$ and
$\phi(x) > 0$. -/
theorem fderiv_rpow_apply {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {x : E} (hx : 0 < φ x)
    (r : ℝ) (v : E) :
    fderiv ℝ (fun y : E ↦ (φ y) ^ r) x v = r * (φ x) ^ (r - 1) * fderiv ℝ φ x v := by
  have hd : DifferentiableAt ℝ φ x := (hφ.differentiable one_ne_zero).differentiableAt
  have hc := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).comp_hasFDerivAt x hd.hasFDerivAt
  change fderiv ℝ ((fun z : ℝ ↦ z ^ r) ∘ φ) x v = _
  rw [hc.fderiv]
  simp [mul_assoc]

/-- Second-order Fréchet derivative of $y \mapsto (\phi(y))^r$ when $\phi$ is $C^2$ and
$\phi(x) > 0$. -/
theorem iteratedFDeriv_two_rpow_apply {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {x : E} (hx : 0 < φ x)
    (r : ℝ) (v₁ v₂ : E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ (φ y) ^ r) x ![v₁, v₂] =
      r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 2 φ x ![v₁, v₂] +
        r * (r - 1) * (φ x) ^ (r - 2) * fderiv ℝ φ x v₁ * fderiv ℝ φ x v₂ := by
  have hpos_nhds : ∀ᶠ y in 𝓝 x, 0 < φ y := hφ.continuous.continuousAt.eventually (lt_mem_nhds hx)
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfd : fderiv ℝ (fun y : E ↦ (φ y) ^ r) =ᶠ[𝓝 x]
      fun y : E ↦ (r * (φ y) ^ (r - 1)) • fderiv ℝ φ y := by
    filter_upwards [hpos_nhds] with y hy
    have hc := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hy.ne')).comp_hasFDerivAt
      y (hd1 y).hasFDerivAt
    exact hc.fderiv
  have hcoef : HasFDerivAt (fun y : E ↦ r * (φ y) ^ (r - 1))
      ((r * (r - 1) * (φ x) ^ (r - 2)) • fderiv ℝ φ x) x := by
    have hc := ((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl hx.ne')).const_mul r
      ).comp_hasFDerivAt x (hd1 x).hasFDerivAt
    change HasFDerivAt ((fun y : ℝ ↦ r * y ^ (r - 1)) ∘ φ) _ x
    convert hc using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    have hexp : r - 1 - 1 = r - 2 := by ring
    rw [hexp]
    ring
  rw [iteratedFDeriv_two_apply, hfd.fderiv_eq, fderiv_fun_smul hcoef.differentiableAt (hd2 x),
    hcoef.fderiv, iteratedFDeriv_two_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- Third-order Fréchet derivative of $y \mapsto (\phi(y))^r$ when $\phi$ is $C^3$ and
$\phi(x) > 0$, matching the coordinate third-derivative expansions in Lemma 4. -/
theorem iteratedFDeriv_three_rpow_apply {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ) {x : E} (hx : 0 < φ x)
    (r : ℝ) (v₁ v₂ v₃ : E) :
    iteratedFDeriv ℝ 3 (fun y : E ↦ (φ y) ^ r) x ![v₁, v₂, v₃] =
      r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 3 φ x ![v₁, v₂, v₃] +
        r * (r - 1) * (φ x) ^ (r - 2) *
          (iteratedFDeriv ℝ 2 φ x ![v₁, v₂] * fderiv ℝ φ x v₃ +
            iteratedFDeriv ℝ 2 φ x ![v₁, v₃] * fderiv ℝ φ x v₂ +
            iteratedFDeriv ℝ 2 φ x ![v₂, v₃] * fderiv ℝ φ x v₁) +
        r * (r - 1) * (r - 2) * (φ x) ^ (r - 3) *
          fderiv ℝ φ x v₁ * fderiv ℝ φ x v₂ * fderiv ℝ φ x v₃ := by
  have hpos_nhds : ∀ᶠ y in 𝓝 x, 0 < φ y := hφ.continuous.continuousAt.eventually (lt_mem_nhds hx)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hd3 : Differentiable ℝ (iteratedFDeriv ℝ 2 φ) :=
    (hφ.iteratedFDeriv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h2_nhds : (fun y : E ↦ iteratedFDeriv ℝ 2 (fun z : E ↦ (φ z) ^ r) y ![v₂, v₃]) =ᶠ[𝓝 x]
      fun y : E ↦ r * (φ y) ^ (r - 1) * iteratedFDeriv ℝ 2 φ y ![v₂, v₃] +
        r * (r - 1) * (φ y) ^ (r - 2) * fderiv ℝ φ y v₂ * fderiv ℝ φ y v₃ := by
    filter_upwards [hpos_nhds] with y hy
    exact iteratedFDeriv_two_rpow_apply hφ2 hy r v₂ v₃
  have hpow1 : HasFDerivAt (fun y : E ↦ r * (φ y) ^ (r - 1))
      ((r * (r - 1) * (φ x) ^ (r - 2)) • fderiv ℝ φ x) x := by
    have hc := ((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl hx.ne')).const_mul r
      ).comp_hasFDerivAt x (hd1 x).hasFDerivAt
    change HasFDerivAt ((fun y : ℝ ↦ r * y ^ (r - 1)) ∘ φ) _ x
    convert hc using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    have hexp : r - 1 - 1 = r - 2 := by ring
    rw [hexp]
    ring
  have hpow2 : HasFDerivAt (fun y : E ↦ r * (r - 1) * (φ y) ^ (r - 2))
      ((r * (r - 1) * (r - 2) * (φ x) ^ (r - 3)) • fderiv ℝ φ x) x := by
    have hc := ((Real.hasDerivAt_rpow_const (p := r - 2) (Or.inl hx.ne')).const_mul (r * (r - 1))
      ).comp_hasFDerivAt x (hd1 x).hasFDerivAt
    change HasFDerivAt ((fun y : ℝ ↦ r * (r - 1) * y ^ (r - 2)) ∘ φ) _ x
    convert hc using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    have hexp : r - 2 - 1 = r - 3 := by ring
    rw [hexp]
    ring
  have hd2_eval : DifferentiableAt ℝ (fun y : E ↦ iteratedFDeriv ℝ 2 φ y ![v₂, v₃]) x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₂, v₃]).differentiableAt.comp
      x (hd3 x)
  have hfd_v2 : DifferentiableAt ℝ (fun y : E ↦ fderiv ℝ φ y v₂) x :=
    (hd2 x).clm_apply (differentiableAt_const _)
  have hfd_v3 : DifferentiableAt ℝ (fun y : E ↦ fderiv ℝ φ y v₃) x :=
    (hd2 x).clm_apply (differentiableAt_const _)
  have hterm1 : DifferentiableAt ℝ
      (fun y : E ↦ r * (φ y) ^ (r - 1) * iteratedFDeriv ℝ 2 φ y ![v₂, v₃]) x :=
    hpow1.differentiableAt.mul hd2_eval
  have hterm2a : DifferentiableAt ℝ
      (fun y : E ↦ r * (r - 1) * (φ y) ^ (r - 2) * fderiv ℝ φ y v₂) x :=
    hpow2.differentiableAt.mul hfd_v2
  have hterm2 : DifferentiableAt ℝ
      (fun y : E ↦ r * (r - 1) * (φ y) ^ (r - 2) * fderiv ℝ φ y v₂ * fderiv ℝ φ y v₃) x :=
    hterm2a.mul hfd_v3
  have hcdAt3 : ContDiffAt ℝ 3 (fun y : E ↦ (φ y) ^ r) x :=
    (hφ.contDiffAt (x := x)).rpow_const_of_ne hx.ne'
  have hd_it2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (fun z : E ↦ (φ z) ^ r)) x :=
    (hcdAt3.iteratedFDeriv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hstep : iteratedFDeriv ℝ 3 (fun y : E ↦ (φ y) ^ r) x ![v₁, v₂, v₃] =
      fderiv ℝ (fun y : E ↦ iteratedFDeriv ℝ 2 (fun z : E ↦ (φ z) ^ r) y ![v₂, v₃]) x v₁ := by
    rw [iteratedFDeriv_succ_apply_left]
    have htail : Fin.tail (![v₁, v₂, v₃] : Fin 3 → E) = ![v₂, v₃] := by
      ext i
      fin_cases i <;> rfl
    have hhead : (![v₁, v₂, v₃] : Fin 3 → E) 0 = v₁ := rfl
    have happ : (fun y : E ↦ iteratedFDeriv ℝ 2 (fun z : E ↦ (φ z) ^ r) y ![v₂, v₃]) =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₂, v₃]) ∘
          iteratedFDeriv ℝ 2 (fun z : E ↦ (φ z) ^ r) := rfl
    rw [htail, hhead, happ, ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![v₂, v₃]).hasFDerivAt.comp x hd_it2.hasFDerivAt).fderiv]
    rfl
  rw [hstep, h2_nhds.fderiv_eq, fderiv_fun_add hterm1 hterm2, fderiv_fun_mul hpow1.differentiableAt
    hd2_eval, fderiv_fun_mul hterm2a hfd_v3, fderiv_fun_mul hpow2.differentiableAt hfd_v2,
    hpow1.fderiv, hpow2.fderiv]
  have hd_it2_φ : fderiv ℝ (fun y : E ↦ iteratedFDeriv ℝ 2 φ y ![v₂, v₃]) x v₁ =
      iteratedFDeriv ℝ 3 φ x ![v₁, v₂, v₃] := by
    have happ : (fun y : E ↦ iteratedFDeriv ℝ 2 φ y ![v₂, v₃]) =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₂, v₃]) ∘
          iteratedFDeriv ℝ 2 φ := rfl
    rw [happ, ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₂, v₃]).hasFDerivAt.comp
      x (hd3 x).hasFDerivAt).fderiv, iteratedFDeriv_succ_apply_left]
    have htail : Fin.tail (![v₁, v₂, v₃] : Fin 3 → E) = ![v₂, v₃] := by
      ext i
      fin_cases i <;> rfl
    have hhead : (![v₁, v₂, v₃] : Fin 3 → E) 0 = v₁ := rfl
    simp [htail, hhead]
  have hd_v2_φ : fderiv ℝ (fun y : E ↦ fderiv ℝ φ y v₂) x v₁ =
      iteratedFDeriv ℝ 2 φ x ![v₁, v₂] := by
    rw [fderiv_clm_apply (hd2 x) (differentiableAt_const _), iteratedFDeriv_two_apply]
    simp
  have hd_v3_φ : fderiv ℝ (fun y : E ↦ fderiv ℝ φ y v₃) x v₁ =
      iteratedFDeriv ℝ 2 φ x ![v₁, v₃] := by
    rw [fderiv_clm_apply (hd2 x) (differentiableAt_const _), iteratedFDeriv_two_apply]
    simp
  simp only [add_apply, smul_apply, smul_eq_mul, hd_it2_φ, hd_v2_φ, hd_v3_φ]
  ring

end PowerChainRuleOrderThree

end Papers.arxiv_2601_12944
