module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v1),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27767.WassersteinCalculus
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Potential and Interaction Energies on $\mathcal{P}_2(\mathbb{R}^d)$

This module formalizes the Wasserstein differential calculus and total convexity properties of
potential energies $\mathcal{V}(\mu) = \int V(x)\,d\mu(x)$ and interaction energies
$\mathcal{W}(\mu) = \frac{1}{2}\iint W(x - y)\,d\mu(x)\,d\mu(y)$ on $\mathcal{P}_2(\mathbb{R}^d)$
(Section 2, line 140; Section 4, line 445; Appendix C.1, lines 869–874) of Clément Bonet,
Pierre-Cyril Aubin-Frankowski, and Youssef Mroueh, *Difference of Convex Programming in the
Wasserstein Space with Applications to MMD Optimization* (`arXiv:2606.27767v1`).

## Main declarations

- **Potential energy $\mathcal{V}(\mu) = \int V(x)\,d\mu(x)$**:
  `Papers.arxiv_2606_27767.potentialEnergyP2`,
  `Papers.arxiv_2606_27767.isWassersteinGradAt_potentialEnergyP2`,
  `Papers.arxiv_2606_27767.isWDifferentiable_potentialEnergyP2`,
  `Papers.arxiv_2606_27767.wassersteinGrad_potentialEnergyP2_ae_eq`,
  `Papers.arxiv_2606_27767.hasLiftedGradAt_potentialEnergyP2`,
  `Papers.arxiv_2606_27767.isTotallyConvexOn_potentialEnergyP2`,
  `Papers.arxiv_2606_27767.isTotallyConvex_potentialEnergyP2`.
- **Interaction energy $\mathcal{W}(\mu) = \frac{1}{2}\iint W(x - y)\,d\mu(x)\,d\mu(y)$**:
  `Papers.arxiv_2606_27767.interactionEnergyP2`,
  `Papers.arxiv_2606_27767.kernelInteractionP2`,
  `Papers.arxiv_2606_27767.interactionEnergyP2_eq_kernelInteractionP2`,
  `Papers.arxiv_2606_27767.interactionGradVec`,
  `Papers.arxiv_2606_27767.isWassersteinGradAt_interactionEnergyP2`,
  `Papers.arxiv_2606_27767.isWDifferentiable_interactionEnergyP2`,
  `Papers.arxiv_2606_27767.wassersteinGrad_interactionEnergyP2_ae_eq`,
  `Papers.arxiv_2606_27767.hasLiftedGradAt_interactionEnergyP2`,
  `Papers.arxiv_2606_27767.isTotallyConvexOn_interactionEnergyP2`,
  `Papers.arxiv_2606_27767.isTotallyConvex_interactionEnergyP2`,
  `Papers.arxiv_2606_27767.interactionEnergyP2_bregman_abs_le`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped Convolution ENNReal NNReal Pointwise Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_27767

/-! ### 1. Potential and Interaction Energies on $\mathcal{P}_2(\mathbb{R}^d)$ -/

section PotentialAndInteraction

/-- Potential energy functional $\mathcal{V}(\mu) = \int V(x)\,d\mu(x)$ on
$\mathcal{P}_2(\mathbb{R}^d)$ (Section 2, line 140). -/
noncomputable def potentialEnergyP2 {d : ℕ} (V : Euc d → ℝ) (μ : P2 d) : ℝ :=
  ∫ x, V x ∂(μ : Measure (Euc d))

theorem potentialEnergyP2_def {d : ℕ} (V : Euc d → ℝ) (μ : P2 d) :
    potentialEnergyP2 V μ = ∫ x, V x ∂(μ : Measure (Euc d)) := by
  rw [potentialEnergyP2]

/-- Translation-invariant interaction energy functional
$\mathcal{W}(\mu) = \frac{1}{2}\iint W(x - y)\,d\mu(x)\,d\mu(y)$ on $\mathcal{P}_2(\mathbb{R}^d)$
(Section 2, line 140). -/
noncomputable def interactionEnergyP2 {d : ℕ} (W : Euc d → ℝ) (μ : P2 d) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ∫ y, W (x - y) ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d))

theorem interactionEnergyP2_def {d : ℕ} (W : Euc d → ℝ) (μ : P2 d) :
    interactionEnergyP2 W μ =
      (1 / 2 : ℝ) * ∫ x, ∫ y, W (x - y) ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) := by
  rw [interactionEnergyP2]

/-- General two-variable kernel interaction energy
$\mu \mapsto \frac{1}{2}\iint k(x, y)\,d\mu(x)\,d\mu(y)$ on $\mathcal{P}_2(\mathbb{R}^d)$. -/
noncomputable def kernelInteractionP2 {d : ℕ} (k : Euc d → Euc d → ℝ) (μ : P2 d) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ∫ y, k x y ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d))

theorem kernelInteractionP2_def {d : ℕ} (k : Euc d → Euc d → ℝ) (μ : P2 d) :
    kernelInteractionP2 k μ =
      (1 / 2 : ℝ) * ∫ x, ∫ y, k x y ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) := by
  rw [kernelInteractionP2]

theorem interactionEnergyP2_eq_kernelInteractionP2 {d : ℕ} (W : Euc d → ℝ) (μ : P2 d) :
    interactionEnergyP2 W μ = kernelInteractionP2 (fun x y ↦ W (x - y)) μ := by
  rw [interactionEnergyP2, kernelInteractionP2]

private lemma integrable_inner_of_memLp_two {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫) μ := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine ((hf2.const_mul (1 / 2 : ℝ)).add (hg2.const_mul (1 / 2 : ℝ))).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  have hcs := abs_real_inner_le_norm (f x) (g x)
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma integrable_sq_norm_P2 {d : ℕ} (μ : P2 d) :
    Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) (μ : Measure (Euc d)) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp μ.hasFiniteMoment.memLp_id

private lemma integrable_norm_P2 {d : ℕ} (μ : P2 d) :
    Integrable (fun x : Euc d ↦ ‖x‖) (μ : Measure (Euc d)) := by
  have hdom : Integrable (fun x : Euc d ↦ 1 + ‖x‖ ^ 2) (μ : Measure (Euc d)) :=
    (integrable_const (1 : ℝ)).add (integrable_sq_norm_P2 μ)
  refine hdom.mono' aestronglyMeasurable_id.norm (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg x)]
  nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]

private lemma integrable_of_quadratic_bound {d : ℕ} (μ : P2 d) {f : Euc d → ℝ}
    (hf_meas : AEStronglyMeasurable f (μ : Measure (Euc d))) {C : ℝ}
    (hf_bound : ∀ x : Euc d, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable f (μ : Measure (Euc d)) := by
  have hdom : Integrable (fun x : Euc d ↦ max C 0 * (1 + ‖x‖ ^ 2)) (μ : Measure (Euc d)) :=
    ((integrable_const (1 : ℝ)).add (integrable_sq_norm_P2 μ)).const_mul (max C 0)
  refine hdom.mono' hf_meas (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hf_bound x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))

private lemma memLp_of_linear_bound {d : ℕ} (μ : P2 d) {g : Euc d → Euc d}
    (hg_meas : AEStronglyMeasurable g (μ : Measure (Euc d))) {A B : ℝ}
    (hg_bound : ∀ x : Euc d, ‖g x‖ ≤ A + B * ‖x‖) :
    MemLp g 2 (μ : Measure (Euc d)) := by
  have h1 : MemLp (fun _ : Euc d ↦ max A 0) 2 (μ : Measure (Euc d)) :=
    memLp_const (max A 0)
  have h2 : MemLp (fun x : Euc d ↦ max B 0 * ‖x‖) 2 (μ : Measure (Euc d)) :=
    μ.hasFiniteMoment.memLp_id.norm.const_mul (max B 0)
  refine (h1.add h2).mono' hg_meas (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  have hA : A ≤ max A 0 := le_max_left A 0
  have hB : B * ‖x‖ ≤ max B 0 * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg x)
  linarith [hg_bound x]

private lemma norm_gradient_le_of_lip {d : ℕ} {V : Euc d → ℝ} {L : ℝ}
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖) (x : Euc d) :
    ‖∇ V x‖ ≤ ‖∇ V 0‖ + L * ‖x‖ := by
  have h := hV_lip x 0
  rw [sub_zero] at h
  linarith [norm_sub_norm_le (∇ V x) (∇ V 0)]

private lemma continuous_of_lip {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} {L : ℝ} (hL : 0 ≤ L) (hg : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro z
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds z (div_pos hε (by positivity : 0 < L + 1)))
    fun w hw ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hw
  rw [dist_eq_norm]
  calc ‖g w - g z‖ ≤ L * ‖w - z‖ := hg w z
    _ ≤ (L + 1) * ‖w - z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hw (by positivity)
    _ = ε := by field_simp

private lemma abs_sub_le_of_lip {d : ℕ} {V : Euc d → ℝ}
    (hV_diff : Differentiable ℝ V) {L : ℝ} (_hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖) (x y : Euc d) :
    |V y - V x - ⟪∇ V x, y - x⟫| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hV_t : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ V (x + s • (y - x)))
      ⟪∇ V (x + t • (y - x)), y - x⟫ t := fun t ↦ by
    have hcomp := (hV_diff (x + t • (y - x))).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hline t)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      using hcomp
  have hlin_t : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s * ⟪∇ V x, y - x⟫) ⟪∇ V x, y - x⟫ t := fun t ↦ by
    simpa using (hasDerivAt_id t).mul_const ⟪∇ V x, y - x⟫
  have hquad_t : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (L / 2) * ‖y - x‖ ^ 2 * s ^ 2)
      (L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖y - x‖ ^ 2) using 1
    ring
  have hbound : ∀ t : ℝ, 0 ≤ t →
      |⟪∇ V (x + t • (y - x)) - ∇ V x, y - x⟫| ≤ L * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    have hcs := abs_real_inner_le_norm (∇ V (x + t • (y - x)) - ∇ V x) (y - x)
    have hlip := hV_lip (x + t • (y - x)) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht] at hlip
    calc |⟪∇ V (x + t • (y - x)) - ∇ V x, y - x⟫|
        ≤ ‖∇ V (x + t • (y - x)) - ∇ V x‖ * ‖y - x‖ := hcs
      _ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = L * ‖y - x‖ ^ 2 * t := by ring
  let r : ℝ → ℝ := fun s ↦ V (x + s • (y - x)) - V x - s * ⟪∇ V x, y - x⟫
  have hr_d : ∀ t : ℝ, HasDerivAt r ⟪∇ V (x + t • (y - x)) - ∇ V x, y - x⟫ t := fun t ↦ by
    convert ((hV_t t).sub_const (V x)).sub (hlin_t t) using 1
    rw [inner_sub_left]
  have hr_cont : ContinuousOn r (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hr_d t).continuousAt).continuousOn
  have hB_cont : ContinuousOn (fun s : ℝ ↦ (L / 2) * ‖y - x‖ ^ 2 * s ^ 2) (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hquad_t t).continuousAt).continuousOn
  have hupper := image_le_of_deriv_right_le_deriv_boundary hr_cont
    (fun t _ ↦ (hr_d t).hasDerivWithinAt) (by simp [r]) hB_cont
    (fun t _ ↦ (hquad_t t).hasDerivWithinAt)
    (fun t ht ↦ (abs_le.mp (hbound t ht.1)).2) (Set.right_mem_Icc.2 zero_le_one)
  have hlower := image_le_of_deriv_right_le_deriv_boundary hr_cont.neg
    (fun t _ ↦ (hr_d t).neg.hasDerivWithinAt) (by simp [r]) hB_cont
    (fun t _ ↦ (hquad_t t).hasDerivWithinAt)
    (fun t ht ↦ by linarith [(abs_le.mp (hbound t ht.1)).1]) (Set.right_mem_Icc.2 zero_le_one)
  dsimp only [r] at hupper hlower
  simp only [Pi.neg_apply, one_smul, add_sub_cancel, one_mul, one_pow, mul_one] at hupper hlower
  exact abs_le.2 ⟨by linarith, hupper⟩

private lemma abs_sub_zero_le_of_lip {d : ℕ} {V : Euc d → ℝ}
    (hV_diff : Differentiable ℝ V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖) (x : Euc d) :
    |V x| ≤ (|V 0| + ‖∇ V 0‖ + L / 2) * (1 + ‖x‖ ^ 2) := by
  have h := abs_sub_le_of_lip hV_diff hL hV_lip 0 x
  rw [sub_zero] at h
  have htri1 : |V x| ≤ |V 0| + |V x - V 0| := by
    have := abs_add_le (V 0) (V x - V 0)
    rwa [add_sub_cancel] at this
  have htri2 : |V x - V 0| ≤ |⟪∇ V 0, x⟫| + |V x - V 0 - ⟪∇ V 0, x⟫| := by
    have := abs_add_le (⟪∇ V 0, x⟫) (V x - V 0 - ⟪∇ V 0, x⟫)
    rwa [add_sub_cancel] at this
  have hcs := abs_real_inner_le_norm (∇ V 0) x
  have hx : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  have hmul : ‖∇ V 0‖ * ‖x‖ ≤ ‖∇ V 0‖ * (1 + ‖x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hquad : (L / 2) * ‖x‖ ^ 2 ≤ (L / 2) * (1 + ‖x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖x‖]) (by positivity)
  have hconst : |V 0| ≤ |V 0| * (1 + ‖x‖ ^ 2) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg ‖x‖])
  calc |V x| ≤ |V 0| + ‖∇ V 0‖ * ‖x‖ + (L / 2) * ‖x‖ ^ 2 := by linarith
    _ ≤ |V 0| * (1 + ‖x‖ ^ 2) + ‖∇ V 0‖ * (1 + ‖x‖ ^ 2) + (L / 2) * (1 + ‖x‖ ^ 2) := by linarith
    _ = (|V 0| + ‖∇ V 0‖ + L / 2) * (1 + ‖x‖ ^ 2) := by ring

/-- Any $C^{1,1}$ gradient field $\nabla V \in L^2(\mu)$ lies in the Wasserstein tangent space
$T_\mu \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem memLp_gradient_mem_wassersteinTangentSpace {d : ℕ} (μ : P2 d) {V : Euc d → ℝ}
    (hV_cd : ContDiff ℝ 1 V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖)
    (hm : MemLp (∇ V) 2 (μ : Measure (Euc d))) :
    hm.toLp (∇ V) ∈ TauCeti.wassersteinTangentSpace (μ : Measure (Euc d)) := by
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable one_ne_zero
  let b₀ : ContDiffBump (0 : Euc d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb₀_grad_cont : Continuous (∇ b₀) :=
    (b₀.contDiff (n := 1)).continuous_gradient one_ne_zero
  obtain ⟨Mb, hMb, hMb_bound⟩ : ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ z : Euc d, ‖∇ b₀ z‖ ≤ Mb := by
    rcases (tsupport b₀).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun z ↦ by
        have h0 : ∇ b₀ = 0 := funext fun w ↦ TauCeti.gradient_of_notMem_tsupport (by simp [hemp])
        simp [h0]⟩
    · obtain ⟨z₀, _, hz₀⟩ :=
        b₀.hasCompactSupport.isCompact.exists_isMaxOn hne hb₀_grad_cont.norm.continuousOn
      refine ⟨max ‖∇ b₀ z₀‖ 0, le_max_right _ _, fun z ↦ ?_⟩
      by_cases hz : z ∈ tsupport b₀
      · exact (hz₀ hz).trans (le_max_left _ _)
      · rw [TauCeti.gradient_of_notMem_tsupport hz, norm_zero]
        exact le_max_right _ _
  let c : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by positivity
  let f : ℕ → Euc d → ℝ := fun n y ↦ b₀ ((c n)⁻¹ • y) * (V y - V 0)
  have hf_cd : ∀ n : ℕ, ContDiff ℝ 1 (f n) := fun n ↦
    ((b₀.contDiff (n := 1)).comp (contDiff_id.const_smul (c n)⁻¹)).mul (hV_cd.sub contDiff_const)
  have hf_supp : ∀ n : ℕ, HasCompactSupport (f n) := fun n ↦
    (b₀.hasCompactSupport.comp_smul (inv_ne_zero (hc_pos n).ne')).mul_right
  have hf_grad : ∀ n : ℕ, ∀ y : Euc d,
      ∇ (f n) y = (V y - V 0) • ((c n)⁻¹ • ∇ b₀ ((c n)⁻¹ • y)) +
        b₀ ((c n)⁻¹ • y) • ∇ V y := fun n y ↦ by
    have hb_grad : HasGradientAt (fun z : Euc d ↦ b₀ ((c n)⁻¹ • z))
        ((c n)⁻¹ • ∇ b₀ ((c n)⁻¹ • y)) y := by
      have h1 : HasGradientAt b₀ (∇ b₀ ((c n)⁻¹ • y)) ((c n)⁻¹ • y) :=
        ((b₀.contDiff (n := 1)).differentiable one_ne_zero _).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at h1 ⊢
      refine (h1.comp y ((hasFDerivAt_id y).const_smul (c n)⁻¹)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp
    have hV_sub : HasGradientAt (fun z : Euc d ↦ V z - V 0) (∇ V y) y :=
      hasGradientAt_iff_hasFDerivAt.2 ((hV_diff y).hasGradientAt.hasFDerivAt.sub_const (V 0))
    rw [hasGradientAt_iff_hasFDerivAt] at hb_grad hV_sub
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hb_grad.mul hV_sub).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
    ring
  have hf_ball : ∀ n : ℕ, ∀ y : Euc d, ‖y‖ < c n → ∇ (f n) y = ∇ V y := fun n y hy ↦ by
    have hev : f n =ᶠ[𝓝 y] fun z ↦ V z - V 0 := by
      filter_upwards [Metric.ball_mem_nhds y (sub_pos.2 hy)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzn : (c n)⁻¹ • z ∈ Metric.closedBall (0 : Euc d) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (hc_pos n).le), inv_mul_le_iff₀ (hc_pos n), mul_one]
        linarith [norm_sub_norm_le z y]
      simp [f, b₀.one_of_mem_closedBall hzn]
    rw [Filter.EventuallyEq.gradient_eq hev]
    exact (hasGradientAt_iff_hasFDerivAt.2
      ((hV_diff y).hasGradientAt.hasFDerivAt.sub_const (V 0))).gradient
  have hf_bound : ∀ n : ℕ, ∀ y : Euc d,
      ‖∇ (f n) y‖ ≤ (2 * Mb + 1) * (‖∇ V 0‖ + L * ‖y‖) := fun n y ↦ by
    by_cases hy : ‖y‖ ≤ 2 * c n
    · rw [hf_grad n y]
      have hV0_diff : |V y - V 0| ≤ (‖∇ V 0‖ + L * ‖y‖) * ‖y‖ := by
        have h := abs_sub_le_of_lip hV_diff hL hV_lip 0 y
        rw [sub_zero] at h
        have hcs := abs_real_inner_le_norm (∇ V 0) y
        have htri : |V y - V 0| ≤ |⟪∇ V 0, y⟫| + |V y - V 0 - ⟪∇ V 0, y⟫| := by
          have := abs_add_le (⟪∇ V 0, y⟫) (V y - V 0 - ⟪∇ V 0, y⟫)
          rwa [add_sub_cancel] at this
        nlinarith [sq_nonneg ‖y‖]
      have hb_le1 : |b₀ ((c n)⁻¹ • y)| ≤ 1 := by
        rw [abs_of_nonneg b₀.nonneg]
        exact b₀.le_one
      have hpos_v : 0 ≤ ‖∇ V 0‖ + L * ‖y‖ :=
        le_trans (norm_nonneg _) (norm_gradient_le_of_lip hV_lip y)
      have hterm1 : ‖(V y - V 0) • ((c n)⁻¹ • ∇ b₀ ((c n)⁻¹ • y))‖ ≤
          2 * Mb * (‖∇ V 0‖ + L * ‖y‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg (inv_nonneg.2 (hc_pos n).le)]
        calc |V y - V 0| * ((c n)⁻¹ * ‖∇ b₀ ((c n)⁻¹ • y)‖)
            ≤ ((‖∇ V 0‖ + L * ‖y‖) * ‖y‖) * ((c n)⁻¹ * Mb) :=
              mul_le_mul hV0_diff (mul_le_mul_of_nonneg_left (hMb_bound _) (by positivity))
                (by positivity) (by positivity)
          _ ≤ ((‖∇ V 0‖ + L * ‖y‖) * (2 * c n)) * ((c n)⁻¹ * Mb) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hpos_v) (by positivity)
          _ = 2 * Mb * (‖∇ V 0‖ + L * ‖y‖) := by
              have hne := (hc_pos n).ne'
              field_simp
      have hterm2 : ‖b₀ ((c n)⁻¹ • y) • ∇ V y‖ ≤ ‖∇ V 0‖ + L * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |b₀ ((c n)⁻¹ • y)| * ‖∇ V y‖
            ≤ 1 * (‖∇ V 0‖ + L * ‖y‖) :=
              mul_le_mul hb_le1 (norm_gradient_le_of_lip hV_lip y) (norm_nonneg _) zero_le_one
          _ = ‖∇ V 0‖ + L * ‖y‖ := one_mul _
      calc ‖(V y - V 0) • ((c n)⁻¹ • ∇ b₀ ((c n)⁻¹ • y)) + b₀ ((c n)⁻¹ • y) • ∇ V y‖
          ≤ ‖(V y - V 0) • ((c n)⁻¹ • ∇ b₀ ((c n)⁻¹ • y))‖ + ‖b₀ ((c n)⁻¹ • y) • ∇ V y‖ :=
            norm_add_le _ _
        _ ≤ 2 * Mb * (‖∇ V 0‖ + L * ‖y‖) + (‖∇ V 0‖ + L * ‖y‖) := add_le_add hterm1 hterm2
        _ = (2 * Mb + 1) * (‖∇ V 0‖ + L * ‖y‖) := by ring
    · rw [not_le] at hy
      have hev : f n =ᶠ[𝓝 y] 0 := by
        filter_upwards [Metric.ball_mem_nhds y (sub_pos.2 hy)] with z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hzn : 2 ≤ ‖(c n)⁻¹ • z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hc_pos n).le),
            le_inv_mul_iff₀ (hc_pos n)]
          linarith [norm_sub_norm_le y z, norm_sub_rev y z]
        have hnot : (c n)⁻¹ • z ∉ Function.support b₀ := by
          rw [b₀.support_eq, Metric.mem_ball, dist_zero_right, not_lt]
          exact hzn
        dsimp only [f]
        rw [Function.notMem_support.mp hnot, zero_mul]
        rfl
      have hgrad0 : ∇ (0 : Euc d → ℝ) y = 0 := by simp [gradient]
      rw [Filter.EventuallyEq.gradient_eq hev, hgrad0, norm_zero]
      have hpos1 : 0 ≤ ‖∇ V 0‖ + L * ‖y‖ :=
        le_trans (norm_nonneg _) (norm_gradient_le_of_lip hV_lip y)
      positivity
  let φ : ℕ → ContDiffBump (0 : Euc d) := fun n ↦
    ⟨(2 * c n)⁻¹, (c n)⁻¹, by positivity, by
      have : 0 < c n := hc_pos n
      exact inv_strictAnti₀ (by positivity) (by linarith)⟩
  let g : ℕ → Euc d → ℝ := fun n ↦
    ((φ n).normed MeasureTheory.volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] f n)
  have hg_cd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (g n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed (hf_cd n).continuous.locallyIntegrable
  have hg_cont : ∀ n : ℕ, Continuous (∇ (g n)) := fun n ↦
    (hg_cd n).continuous_gradient (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  have hg_supp : ∀ n : ℕ, HasCompactSupport (g n) := fun n ↦
    (φ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hf_supp n)
  have hg_grad : ∀ n : ℕ, ∀ x : Euc d,
      ∇ (g n) x = ((φ n).normed MeasureTheory.volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        MeasureTheory.volume] ∇ (f n)) x := fun n x ↦ by
    have hloc : LocallyIntegrable ((φ n).normed MeasureTheory.volume) MeasureTheory.volume :=
      (φ n).continuous_normed.locallyIntegrable
    have hfd := (hf_supp n).hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hloc (hf_cd n) x
    have hgrad_fn_cont : Continuous (∇ (f n)) :=
      (hf_cd n).continuous_gradient one_ne_zero
    have hint : Integrable (fun y : Euc d ↦ (φ n).normed MeasureTheory.volume y • ∇ (f n) (x - y))
        MeasureTheory.volume := by
      refine Continuous.integrable_of_hasCompactSupport
        ((φ n).continuous_normed.smul (hgrad_fn_cont.comp (continuous_const.sub continuous_id)))
        ((φ n).hasCompactSupport_normed.smul_right)
    have hint_fderiv := ((hf_supp n).fderiv ℝ).convolutionExists_right
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (Euc d)) hloc
      ((hf_cd n).continuous_fderiv one_ne_zero) x
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hfd.fderiv, MeasureTheory.convolution_def,
      MeasureTheory.convolution_def, ContinuousLinearMap.integral_apply hint_fderiv.integrable]
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [real_inner_comm v _, ← integral_inner hint v]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [inner_smul_right, real_inner_comm _ v, ← inner_gradient_left]
  have hg_bound : ∀ n : ℕ, ∀ x : Euc d,
      ‖∇ (g n) x‖ ≤ (2 * Mb + 1) * (‖∇ V 0‖ + L * (‖x‖ + 1)) := fun n x ↦ by
    rw [hg_grad n x, MeasureTheory.convolution_def]
    have hint_dom : Integrable
        (fun y : Euc d ↦ (φ n).normed MeasureTheory.volume y *
          ((2 * Mb + 1) * (‖∇ V 0‖ + L * (‖x‖ + 1))))
        MeasureTheory.volume :=
      ((φ n).continuous_normed.integrable_of_hasCompactSupport
        (φ n).hasCompactSupport_normed).mul_const _
    calc ‖∫ y, (φ n).normed MeasureTheory.volume y • ∇ (f n) (x - y) ∂MeasureTheory.volume‖
        ≤ ∫ y, ‖(φ n).normed MeasureTheory.volume y • ∇ (f n) (x - y)‖
            ∂MeasureTheory.volume := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (φ n).normed MeasureTheory.volume y *
            ((2 * Mb + 1) * (‖∇ V 0‖ + L * (‖x‖ + 1))) ∂MeasureTheory.volume := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_dom
            (.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed y)]
          by_cases hy : y ∈ Metric.ball (0 : Euc d) (φ n).rOut
          · have hy1 : ‖y‖ ≤ 1 := by
              rw [Metric.mem_ball, dist_zero_right] at hy
              have hinv : (c n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by dsimp [c]; linarith)
              exact hy.le.trans hinv
            have hxy : ‖x - y‖ ≤ ‖x‖ + 1 := (norm_sub_le x y).trans (by linarith)
            refine mul_le_mul_of_nonneg_left ((hf_bound n (x - y)).trans ?_)
              ((φ n).nonneg_normed y)
            gcongr
          · have hnot : y ∉ Function.support ((φ n).normed MeasureTheory.volume) := by
              rwa [(φ n).support_normed_eq]
            rw [Function.notMem_support.mp hnot]
            simp
      _ = (2 * Mb + 1) * (‖∇ V 0‖ + L * (‖x‖ + 1)) := by
          rw [integral_mul_const, (φ n).integral_normed, one_mul]
  have hg_tendsto : ∀ x : Euc d, Tendsto (fun n ↦ ∇ (g n) x) atTop (𝓝 (∇ V x)) := fun x ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + 2)
    have hinv_tend : Tendsto (fun n : ℕ ↦ L * (c n)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hinv_tend
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hN' : ‖x‖ + 2 < c n := by
      dsimp [c]
      exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    have hx_ball : ‖x‖ < c n := by linarith
    rw [hg_grad n x, ← hf_ball n x hx_ball, ← dist_eq_norm]
    refine (φ n).dist_normed_convolution_le
      ((hf_cd n).continuous_gradient one_ne_zero).aestronglyMeasurable fun y hy ↦ ?_
    rw [Metric.mem_ball] at hy
    have hy_ball : ‖y‖ < c n := by
      have hinv1 : (c n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by dsimp [c]; linarith)
      linarith [norm_sub_norm_le y x, dist_eq_norm y x]
    rw [dist_eq_norm, hf_ball n y hy_ball, hf_ball n x hx_ball]
    exact (hV_lip y x).trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy.le) hL)
  let hmg : ∀ n : ℕ, MemLp (∇ (g n)) 2 (μ : Measure (Euc d)) := fun n ↦
    (hg_supp n).memLp_gradient ((hg_cd n).of_le (by simp))
  let gLp : ℕ → Lp (Euc d) 2 (μ : Measure (Euc d)) := fun n ↦ (hmg n).toLp (∇ (g n))
  have hg_mem : ∀ n : ℕ, gLp n ∈ TauCeti.wassersteinTangentSpace (μ : Measure (Euc d)) :=
    fun n ↦ TauCeti.toLp_gradient_mem_wassersteinTangentSpace (hg_cd n) (hg_supp n) (hmg n)
  let dom : Euc d → ℝ := fun x ↦ ((2 * Mb + 1) * (‖∇ V 0‖ + L * (‖x‖ + 1)) + ‖∇ V x‖) ^ 2
  have hdom_int : Integrable dom (μ : Measure (Euc d)) := by
    have h1 : MemLp (fun x : Euc d ↦ (2 * Mb + 1) * (‖∇ V 0‖ + L * (‖x‖ + 1))) 2
        (μ : Measure (Euc d)) := by
      have hc1 : MemLp (fun _ : Euc d ↦ (2 * Mb + 1) * (‖∇ V 0‖ + L)) 2 (μ : Measure (Euc d)) :=
        memLp_const _
      have cx : MemLp (fun x : Euc d ↦ ((2 * Mb + 1) * L) * ‖x‖) 2 (μ : Measure (Euc d)) :=
        μ.hasFiniteMoment.memLp_id.norm.const_mul _
      exact (hc1.add cx).ae_eq (.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
    have hsum := h1.add hm.norm
    exact ((memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable).mp hsum).congr
      (.of_forall fun x ↦ by
        dsimp only [Pi.add_apply, dom]
        rw [Real.norm_of_nonneg (by positivity)])
  have hdom_le : ∀ n : ℕ, ∀ x : Euc d, ‖∇ (g n) x - ∇ V x‖ ≤
      (2 * Mb + 1) * (‖∇ V 0‖ + L * (‖x‖ + 1)) + ‖∇ V x‖ := fun n x ↦
    by linarith [norm_sub_le (∇ (g n) x) (∇ V x), hg_bound n x]
  have hint_tend : Tendsto (fun n ↦ ∫ x, ‖∇ (g n) x - ∇ V x‖ ^ 2 ∂(μ : Measure (Euc d)))
      atTop (𝓝 0) := by
    rw [← integral_zero (Euc d) ℝ (μ := (μ : Measure (Euc d)))]
    refine tendsto_integral_of_dominated_convergence
      (F := fun n x ↦ ‖∇ (g n) x - ∇ V x‖ ^ 2) dom
      (fun n ↦ ((hg_cont n).aestronglyMeasurable.sub hm.aestronglyMeasurable).norm.pow 2)
      hdom_int (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hdom_le n x) 2
    · simpa using ((hg_tendsto x).sub (tendsto_const_nhds (x := ∇ V x))).norm.pow 2
  have hnorm_tend : Tendsto (fun n ↦ ‖gLp n - hm.toLp (∇ V)‖) atTop (𝓝 0) := by
    have hsq : ∀ n, ‖gLp n - hm.toLp (∇ V)‖ ^ 2 =
        ∫ x, ‖∇ (g n) x - ∇ V x‖ ^ 2 ∂(μ : Measure (Euc d)) := fun n ↦ by
      rw [norm_Lp_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (gLp n) (hm.toLp (∇ V)), (hmg n).coeFn_toLp, hm.coeFn_toLp]
        with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hnorm : ∀ n, ‖gLp n - hm.toLp (∇ V)‖ =
        Real.sqrt (∫ x, ‖∇ (g n) x - ∇ V x‖ ^ 2 ∂(μ : Measure (Euc d))) := fun n ↦ by
      rw [← hsq n, Real.sqrt_sq (norm_nonneg _)]
    simpa [Function.comp_def, hnorm] using (Real.continuous_sqrt.tendsto 0).comp hint_tend
  exact (TauCeti.isClosed_wassersteinTangentSpace (μ : Measure (Euc d))).mem_of_tendsto
    (tendsto_iff_norm_sub_tendsto_zero.2 hnorm_tend) (.of_forall hg_mem)

/-- Wasserstein gradient of a $C^{1,1}$ potential energy $\mathcal{V}(\mu) = \int V\,d\mu$
(Section 2, line 140):
$\nabla_{W_2}\mathcal{V}(\mu) = \nabla V \in T_\mu\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem isWassersteinGradAt_potentialEnergyP2 {d : ℕ} {V : Euc d → ℝ}
    (hV_cd : ContDiff ℝ 1 V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖) (μ : P2 d)
    (hm : MemLp (∇ V) 2 (μ : Measure (Euc d))) :
    IsWassersteinGradAt (potentialEnergyP2 V) μ (hm.toLp (∇ V)) := by
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable one_ne_zero
  have hV_int : ∀ η : P2 d, Integrable V (η : Measure (Euc d)) := fun η ↦
    integrable_of_quadratic_bound η hV_cd.continuous.aestronglyMeasurable
      (abs_sub_zero_le_of_lip hV_diff hL hV_lip)
  rw [isWassersteinGradAt_iff]
  refine ⟨memLp_gradient_mem_wassersteinTangentSpace μ hV_cd hL hV_lip hm,
    fun ε hε ↦ ⟨2 * ε / (L + 1), by positivity, fun ν hν γ hγ ↦ ?_⟩⟩
  have h1_int : Integrable (fun z : Euc d × Euc d ↦ V z.2) γ :=
    hγ.toIsCoupling.integrable_comp_snd (hV_int ν)
  have h2_int : Integrable (fun z : Euc d × Euc d ↦ V z.1) γ :=
    hγ.toIsCoupling.integrable_comp_fst (hV_int μ)
  have h3_int : Integrable (fun z : Euc d × Euc d ↦ ⟪∇ V z.1, z.2 - z.1⟫) γ :=
    integrable_inner_of_memLp_two
      (hm.comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst)
      ((ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_snd).sub
        (μ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst))
  have hsq_int : Integrable (fun z : Euc d × Euc d ↦ (L / 2) * ‖z.2 - z.1‖ ^ 2) γ := by
    have hdiff_Lp := (ν.hasFiniteMoment.memLp_id.comp_measurePreserving
      hγ.toIsCoupling.measurePreserving_snd).sub
      (μ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst)
    exact ((memLp_two_iff_integrable_sq_norm hdiff_Lp.aestronglyMeasurable).mp hdiff_Lp).const_mul _
  have hae : (fun z : Euc d × Euc d ↦ ⟪(hm.toLp (∇ V) : Euc d → Euc d) z.1, z.2 - z.1⟫) =ᵐ[γ]
      fun z : Euc d × Euc d ↦ ⟪∇ V z.1, z.2 - z.1⟫ := by
    filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
      hm.coeFn_toLp] with z hz
    rw [hz]
  have hdiff : potentialEnergyP2 V ν - potentialEnergyP2 V μ -
      ∫ z, ⟪(hm.toLp (∇ V) : Euc d → Euc d) z.1, z.2 - z.1⟫ ∂γ =
      ∫ z, (V z.2 - V z.1 - ⟪∇ V z.1, z.2 - z.1⟫) ∂γ := by
    rw [potentialEnergyP2, potentialEnergyP2,
      ← hγ.toIsCoupling.integral_comp_snd (hV_int ν).aestronglyMeasurable,
      ← hγ.toIsCoupling.integral_comp_fst (hV_int μ).aestronglyMeasurable,
      integral_congr_ae hae, ← integral_sub h1_int h2_int]
    exact (integral_sub (h1_int.sub h2_int) h3_int).symm
  rw [hdiff]
  have habs : |∫ z, (V z.2 - V z.1 - ⟪∇ V z.1, z.2 - z.1⟫) ∂γ| ≤
      (L / 2) * dist μ ν ^ 2 := by
    calc |∫ z, (V z.2 - V z.1 - ⟪∇ V z.1, z.2 - z.1⟫) ∂γ|
        ≤ ∫ z, ‖V z.2 - V z.1 - ⟪∇ V z.1, z.2 - z.1⟫‖ ∂γ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ z, (L / 2) * ‖z.2 - z.1‖ ^ 2 ∂γ :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hsq_int
            (.of_forall fun z ↦ by
              dsimp only
              rw [Real.norm_eq_abs]
              exact abs_sub_le_of_lip hV_diff hL hV_lip z.1 z.2)
      _ = (L / 2) * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by
          rw [integral_const_mul]
          refine congrArg _ (integral_congr_ae (.of_forall fun z ↦ ?_))
          dsimp only; rw [norm_sub_rev]
      _ = (L / 2) * dist μ ν ^ 2 := by
          rw [← TauCeti.WassersteinSpace.dist_sq_eq_integral hγ]
  refine habs.trans ?_
  have hd0 : 0 ≤ dist μ ν := dist_nonneg
  have hd_lt : dist μ ν * (L + 1) < 2 * ε := (lt_div_iff₀ (by positivity)).1 hν
  nlinarith

theorem isWDifferentiable_potentialEnergyP2 {d : ℕ} {V : Euc d → ℝ}
    (hV_cd : ContDiff ℝ 1 V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖) :
    IsWDifferentiable (potentialEnergyP2 V) :=
  isWDifferentiable_iff.2 fun μ ↦ isWDifferentiableAt_iff.2
    ⟨_, isWassersteinGradAt_potentialEnergyP2 hV_cd hL hV_lip μ
      (memLp_of_linear_bound μ (hV_cd.continuous_gradient one_ne_zero).aestronglyMeasurable
        (norm_gradient_le_of_lip hV_lip))⟩

theorem wassersteinGrad_potentialEnergyP2_ae_eq {d : ℕ} {V : Euc d → ℝ}
    (hV_cd : ContDiff ℝ 1 V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖) (μ : P2 d) :
    (wassersteinGrad (potentialEnergyP2 V) μ : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] ∇ V := by
  have hm := memLp_of_linear_bound μ (hV_cd.continuous_gradient one_ne_zero).aestronglyMeasurable
    (norm_gradient_le_of_lip hV_lip)
  have hg := isWassersteinGradAt_potentialEnergyP2 hV_cd hL hV_lip μ hm
  have heq := (isWassersteinGradAt_iff_eq_wassersteinGrad
    (isWDifferentiable_iff.1 (isWDifferentiable_potentialEnergyP2 hV_cd hL hV_lip) μ) _).1 hg
  rw [← heq]
  exact hm.coeFn_toLp

private lemma ae_mem_of_pushforwardP2_mem_P2Supported {d : ℕ} {Ω : Set (Euc d)} {μ : P2 d}
    {S : Lp (Euc d) 2 (μ : Measure (Euc d))} (hS : pushforwardP2 μ S ∈ P2Supported Ω) :
    ∀ᵐ ω ∂(μ : Measure (Euc d)), S ω ∈ Ω := by
  rw [mem_P2Supported_iff, coe_pushforwardP2] at hS
  obtain ⟨N, hΩN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hS
  rw [Measure.map_apply_of_aemeasurable (Lp.aestronglyMeasurable S).aemeasurable hN_meas] at hN_null
  rw [ae_iff]
  exact measure_mono_null (fun ω (hω : S ω ∉ Ω) ↦ @hΩN (S ω) hω) hN_null

private lemma wassersteinBregmanDiv_potentialEnergyP2 {d : ℕ} {V : Euc d → ℝ}
    (hV_cd : ContDiff ℝ 1 V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖) (μ : P2 d)
    (T U : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    Integrable (fun ω ↦ V (T ω) - V (U ω) - ⟪∇ V (U ω), T ω - U ω⟫) (μ : Measure (Euc d)) ∧
      wassersteinBregmanDiv (potentialEnergyP2 V) μ T U =
        ∫ ω, (V (T ω) - V (U ω) - ⟪∇ V (U ω), T ω - U ω⟫) ∂(μ : Measure (Euc d)) := by
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable one_ne_zero
  have hV_int : ∀ η : P2 d, Integrable V (η : Measure (Euc d)) := fun η ↦
    integrable_of_quadratic_bound η hV_cd.continuous.aestronglyMeasurable
      (abs_sub_zero_le_of_lip hV_diff hL hV_lip)
  have hT_int : Integrable (fun ω ↦ V (T ω)) (μ : Measure (Euc d)) := by
    have hmap : Integrable V ((μ : Measure (Euc d)).map T) := by
      simpa only [coe_pushforwardP2] using hV_int (pushforwardP2 μ T)
    exact (integrable_map_measure hV_cd.continuous.aestronglyMeasurable
      (Lp.aestronglyMeasurable T).aemeasurable).mp hmap
  have hU_int : Integrable (fun ω ↦ V (U ω)) (μ : Measure (Euc d)) := by
    have hmap : Integrable V ((μ : Measure (Euc d)).map U) := by
      simpa only [coe_pushforwardP2] using hV_int (pushforwardP2 μ U)
    exact (integrable_map_measure hV_cd.continuous.aestronglyMeasurable
      (Lp.aestronglyMeasurable U).aemeasurable).mp hmap
  have hg_ae : (compLp U (wassersteinGrad (potentialEnergyP2 V) (pushforwardP2 μ U)) :
      Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] fun ω ↦ ∇ V (U ω) := by
    have hmap : (wassersteinGrad (potentialEnergyP2 V) (pushforwardP2 μ U) : Euc d → Euc d) =ᵐ[
        (μ : Measure (Euc d)).map U] ∇ V := by
      rw [← coe_pushforwardP2]
      exact wassersteinGrad_potentialEnergyP2_ae_eq hV_cd hL hV_lip (pushforwardP2 μ U)
    filter_upwards [compLp_ae_eq U (wassersteinGrad (potentialEnergyP2 V) (pushforwardP2 μ U)),
      ae_of_ae_map (Lp.aestronglyMeasurable U).aemeasurable hmap] with ω hx1 hx2
    rw [hx1, Function.comp_apply, hx2]
  have hinner_int : Integrable (fun ω ↦ ⟪∇ V (U ω), T ω - U ω⟫) (μ : Measure (Euc d)) :=
    integrable_inner_of_memLp_two
      ((Lp.memLp (compLp U (wassersteinGrad (potentialEnergyP2 V)
        (pushforwardP2 μ U)))).ae_eq hg_ae)
      ((Lp.memLp T).sub (Lp.memLp U))
  refine ⟨(hT_int.sub hU_int).sub hinner_int, ?_⟩
  rw [wassersteinBregmanDiv_def, potentialEnergyP2, potentialEnergyP2,
    coe_pushforwardP2, coe_pushforwardP2,
    integral_map (Lp.aestronglyMeasurable T).aemeasurable hV_cd.continuous.aestronglyMeasurable,
    integral_map (Lp.aestronglyMeasurable U).aemeasurable hV_cd.continuous.aestronglyMeasurable,
    L2.inner_def, ← integral_sub hT_int hU_int]
  have hlin_ae : (fun ω ↦ ⟪(compLp U (wassersteinGrad (potentialEnergyP2 V)
      (pushforwardP2 μ U)) : Euc d → Euc d) ω,
      ((T - U : Lp (Euc d) 2 _) : Euc d → Euc d) ω⟫) =ᵐ[(μ : Measure (Euc d))]
      fun ω ↦ ⟪∇ V (U ω), T ω - U ω⟫ := by
    filter_upwards [hg_ae, Lp.coeFn_sub T U] with ω hx1 hx2
    rw [hx1, hx2, Pi.sub_apply]
  rw [integral_congr_ae hlin_ae]
  exact (integral_sub (hT_int.sub hU_int) hinner_int).symm

theorem hasLiftedGradAt_potentialEnergyP2 {d : ℕ} {V : Euc d → ℝ}
    (hV_cd : ContDiff ℝ 1 V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖)
    (μ : P2 d) (S : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    HasLiftedGradAt (potentialEnergyP2 V) μ S := by
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable one_ne_zero
  rw [hasLiftedGradAt_iff]
  refine ⟨isWDifferentiable_iff.1
    (isWDifferentiable_potentialEnergyP2 hV_cd hL hV_lip) (pushforwardP2 μ S), ?_⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds S (div_pos (mul_pos two_pos hε) (by positivity : 0 < L + 1)))
    fun T hT ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hT
  have hsq_int : Integrable (fun x ↦ (L / 2) * ‖T x - S x‖ ^ 2) (μ : Measure (Euc d)) := by
    have hTS := (Lp.memLp T).sub (Lp.memLp S)
    exact ((memLp_two_iff_integrable_sq_norm hTS.aestronglyMeasurable).mp hTS).const_mul _
  have hnorm_sq : ∫ x, ‖T x - S x‖ ^ 2 ∂(μ : Measure (Euc d)) = ‖T - S‖ ^ 2 := by
    rw [norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub T S] with x hx
    rw [hx, Pi.sub_apply]
  have hdiff : liftedFunctional (potentialEnergyP2 V) μ T -
      liftedFunctional (potentialEnergyP2 V) μ S -
      innerSL ℝ (compLp S (wassersteinGrad (potentialEnergyP2 V) (pushforwardP2 μ S))) (T - S) =
      ∫ x, (V (T x) - V (S x) - ⟪∇ V (S x), T x - S x⟫) ∂(μ : Measure (Euc d)) := by
    simpa only [liftedFunctional_apply, innerSL_apply_apply, wassersteinBregmanDiv_def] using
      (wassersteinBregmanDiv_potentialEnergyP2 hV_cd hL hV_lip μ T S).2
  rw [hdiff, Real.norm_eq_abs]
  have habs : |∫ x, (V (T x) - V (S x) - ⟪∇ V (S x), T x - S x⟫) ∂(μ : Measure (Euc d))| ≤
      (L / 2) * ‖T - S‖ ^ 2 := by
    calc |∫ x, (V (T x) - V (S x) - ⟪∇ V (S x), T x - S x⟫) ∂(μ : Measure (Euc d))|
        ≤ ∫ x, ‖V (T x) - V (S x) - ⟪∇ V (S x), T x - S x⟫‖ ∂(μ : Measure (Euc d)) :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ x, (L / 2) * ‖T x - S x‖ ^ 2 ∂(μ : Measure (Euc d)) :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hsq_int
            (.of_forall fun x ↦ by
              dsimp only
              rw [Real.norm_eq_abs]
              exact abs_sub_le_of_lip hV_diff hL hV_lip (S x) (T x))
      _ = (L / 2) * ‖T - S‖ ^ 2 := by rw [integral_const_mul, hnorm_sq]
  refine habs.trans ?_
  have hd0 : 0 ≤ ‖T - S‖ := norm_nonneg _
  have hd_lt : ‖T - S‖ * (L + 1) < 2 * ε := (lt_div_iff₀ (by positivity)).1 hT
  nlinarith

/-- Total convexity on $\mathcal{P}_2(\Omega)$ of a $C^{1,1}$ potential energy whose potential $V$
is $\alpha$-strongly convex on $\Omega$. -/
theorem isTotallyConvexOn_potentialEnergyP2 {d : ℕ} {Ω : Set (Euc d)} {V : Euc d → ℝ} {α : ℝ}
    (hV_cd : ContDiff ℝ 1 V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖)
    (hV_sc : ∀ x ∈ Ω, ∀ y ∈ Ω, (α / 2) * ‖x - y‖ ^ 2 ≤ V x - V y - ⟪∇ V y, x - y⟫) :
    IsTotallyConvexOn (P2Supported Ω) α (potentialEnergyP2 V) := by
  rw [isTotallyConvexOn_iff]
  intro μ T U _ hTΩ hUΩ
  obtain ⟨hint_breg, hbreg⟩ := wassersteinBregmanDiv_potentialEnergyP2 hV_cd hL hV_lip μ T U
  have hsq_int : Integrable (fun ω ↦ (α / 2) * ‖T ω - U ω‖ ^ 2) (μ : Measure (Euc d)) := by
    have hTU := (Lp.memLp T).sub (Lp.memLp U)
    exact ((memLp_two_iff_integrable_sq_norm hTU.aestronglyMeasurable).mp hTU).const_mul _
  have hnorm_sq : ∫ ω, ‖T ω - U ω‖ ^ 2 ∂(μ : Measure (Euc d)) = ‖T - U‖ ^ 2 := by
    rw [norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub T U] with ω hx
    rw [hx, Pi.sub_apply]
  rw [hbreg, ← hnorm_sq, ← integral_const_mul]
  refine integral_mono_ae hsq_int hint_breg ?_
  filter_upwards [ae_mem_of_pushforwardP2_mem_P2Supported hTΩ,
    ae_mem_of_pushforwardP2_mem_P2Supported hUΩ] with ω hTω hUω
  exact hV_sc (T ω) hTω (U ω) hUω

theorem isTotallyConvex_potentialEnergyP2 {d : ℕ} {V : Euc d → ℝ} {α : ℝ}
    (hV_cd : ContDiff ℝ 1 V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖)
    (hV_sc : ∀ x y : Euc d, (α / 2) * ‖x - y‖ ^ 2 ≤ V x - V y - ⟪∇ V y, x - y⟫) :
    IsTotallyConvex α (potentialEnergyP2 V) := by
  rw [isTotallyConvex_iff]
  intro μ T U
  have hmem : ∀ η : P2 d, η ∈ P2Supported Set.univ := fun η ↦ by simp [mem_P2Supported_iff]
  exact (isTotallyConvexOn_iff.1 (isTotallyConvexOn_potentialEnergyP2 (Ω := Set.univ)
    hV_cd hL hV_lip fun x _ y _ ↦ hV_sc x y)) μ T U
    (hmem μ) (hmem (pushforwardP2 μ T)) (hmem (pushforwardP2 μ U))

/-- The convolution vector field $(\nabla W * \mu)(x) = \int \nabla W(x - y)\,d\mu(y)$ appearing
as the Wasserstein gradient of $\mathcal{W}(\mu) = \frac{1}{2}\iint W(x - y)\,d\mu(x)\,d\mu(y)$
(Section 2, line 140). -/
noncomputable def interactionGradVec {d : ℕ} (W : Euc d → ℝ) (μ : P2 d) (x : Euc d) : Euc d :=
  ∫ y, ∇ W (x - y) ∂(μ : Measure (Euc d))

@[simp]
theorem interactionGradVec_def {d : ℕ} (W : Euc d → ℝ) (μ : P2 d) (x : Euc d) :
    interactionGradVec W μ x = ∫ y, ∇ W (x - y) ∂(μ : Measure (Euc d)) := by rfl

private lemma gradient_neg_eq_neg_of_even {d : ℕ} {W : Euc d → ℝ}
    (hW_diff : Differentiable ℝ W) (hW_even : ∀ z : Euc d, W (-z) = W z) (z : Euc d) :
    ∇ W (-z) = -∇ W z := by
  have h1 : HasGradientAt (fun w : Euc d ↦ W (-w)) (-∇ W (-z)) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hW_diff (-z)).hasGradientAt.hasFDerivAt.comp z (hasFDerivAt_id z).neg).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  have heq : (fun w : Euc d ↦ W (-w)) = W := funext hW_even
  rw [heq] at h1
  rw [h1.gradient, neg_neg]

private lemma integrable_gradient_sub_P2 {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d) (x : Euc d) :
    Integrable (fun y : Euc d ↦ ∇ W (x - y)) (μ : Measure (Euc d)) := by
  have hdom : Integrable (fun y : Euc d ↦ (‖∇ W 0‖ + L * ‖x‖) + L * ‖y‖)
      (μ : Measure (Euc d)) :=
    (integrable_const _).add ((integrable_norm_P2 μ).const_mul L)
  refine hdom.mono' ((hW_cd.continuous_gradient one_ne_zero).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have h1 := norm_gradient_le_of_lip hW_lip (x - y)
  have h2 := norm_sub_le x y
  nlinarith

theorem interactionGradVec_lip {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d) (x₁ x₂ : Euc d) :
    ‖interactionGradVec W μ x₁ - interactionGradVec W μ x₂‖ ≤ L * ‖x₁ - x₂‖ := by
  rw [interactionGradVec, interactionGradVec,
    ← integral_sub (integrable_gradient_sub_P2 hW_cd hL hW_lip μ x₁)
      (integrable_gradient_sub_P2 hW_cd hL hW_lip μ x₂)]
  calc ‖∫ y, (∇ W (x₁ - y) - ∇ W (x₂ - y)) ∂(μ : Measure (Euc d))‖
      ≤ ∫ y, ‖∇ W (x₁ - y) - ∇ W (x₂ - y)‖ ∂(μ : Measure (Euc d)) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _y : Euc d, L * ‖x₁ - x₂‖ ∂(μ : Measure (Euc d)) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
          (.of_forall fun y ↦ by
            have := hW_lip (x₁ - y) (x₂ - y)
            rwa [sub_sub_sub_cancel_right] at this)
    _ = L * ‖x₁ - x₂‖ := by simp [MeasureTheory.integral_const]

private lemma interactionGradVec_norm_le {d : ℕ} {W : Euc d → ℝ}
    {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d) (x : Euc d) :
    ‖interactionGradVec W μ x‖ ≤ (‖∇ W 0‖ + L * ∫ y, ‖y‖ ∂(μ : Measure (Euc d))) + L * ‖x‖ := by
  rw [interactionGradVec]
  have hint : Integrable (fun y : Euc d ↦ (‖∇ W 0‖ + L * ‖x‖) + L * ‖y‖)
      (μ : Measure (Euc d)) :=
    (integrable_const _).add ((integrable_norm_P2 μ).const_mul L)
  calc ‖∫ y, ∇ W (x - y) ∂(μ : Measure (Euc d))‖
      ≤ ∫ y, ‖∇ W (x - y)‖ ∂(μ : Measure (Euc d)) := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ((‖∇ W 0‖ + L * ‖x‖) + L * ‖y‖) ∂(μ : Measure (Euc d)) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint (.of_forall fun y ↦ by
          have h1 := norm_gradient_le_of_lip hW_lip (x - y)
          have h2 := norm_sub_le x y
          nlinarith)
    _ = (‖∇ W 0‖ + L * ∫ y, ‖y‖ ∂(μ : Measure (Euc d))) + L * ‖x‖ := by
        rw [integral_add (integrable_const _) ((integrable_norm_P2 μ).const_mul L),
          integral_const_mul]
        simp [MeasureTheory.integral_const]; ring

theorem hasGradientAt_convolution_P2 {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d) (x : Euc d) :
    HasGradientAt (fun z : Euc d ↦ ∫ y, W (z - y) ∂(μ : Measure (Euc d)))
      (interactionGradVec W μ x) x := by
  have hW_diff : Differentiable ℝ W := hW_cd.differentiable one_ne_zero
  have hint_W : ∀ z : Euc d, Integrable (fun y : Euc d ↦ W (z - y)) (μ : Measure (Euc d)) :=
    fun z ↦ by
      have hdom : Integrable (fun y : Euc d ↦
          (|W 0| + ‖∇ W 0‖ + L / 2) * (1 + 2 * ‖z‖ ^ 2 + 2 * ‖y‖ ^ 2)) (μ : Measure (Euc d)) :=
        (((integrable_const (1 + 2 * ‖z‖ ^ 2)).add
          ((integrable_sq_norm_P2 μ).const_mul 2))).const_mul _ |>.congr
          (.of_forall fun y ↦ by dsimp only [Pi.add_apply])
      refine hdom.mono' (hW_cd.continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_sub_zero_le_of_lip hW_diff hL hW_lip (z - y)).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have htri := norm_sub_le z y
      nlinarith [sq_nonneg (‖z‖ - ‖y‖), sq_nonneg ‖z - y‖, norm_nonneg z, norm_nonneg y,
        norm_nonneg (z - y)]
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds x (div_pos (mul_pos two_pos hε) (by positivity : 0 < L + 1)))
    fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hinner_int : Integrable (fun y : Euc d ↦ ⟪∇ W (x - y), z - x⟫) (μ : Measure (Euc d)) := by
    have hdom : Integrable (fun y : Euc d ↦ ‖∇ W (x - y)‖ * ‖z - x‖) (μ : Measure (Euc d)) :=
      (integrable_gradient_sub_P2 hW_cd hL hW_lip μ x).norm.mul_const _
    refine hdom.mono' (((hW_cd.continuous_gradient one_ne_zero).comp
      (continuous_const.sub continuous_id)).inner continuous_const).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have hdiff : (∫ y, W (z - y) ∂(μ : Measure (Euc d))) -
      (∫ y, W (x - y) ∂(μ : Measure (Euc d))) -
      (InnerProductSpace.toDual ℝ (Euc d) (interactionGradVec W μ x)) (z - x) =
      ∫ y, (W (z - y) - W (x - y) - ⟪∇ W (x - y), z - x⟫) ∂(μ : Measure (Euc d)) := by
    have hinner_eq : ⟪∫ y, ∇ W (x - y) ∂(μ : Measure (Euc d)), z - x⟫ =
        ∫ y, ⟪∇ W (x - y), z - x⟫ ∂(μ : Measure (Euc d)) := by
      rw [real_inner_comm,
        ← integral_inner (integrable_gradient_sub_P2 hW_cd hL hW_lip μ x) (z - x)]
      refine integral_congr_ae (.of_forall fun y ↦ real_inner_comm _ _)
    rw [InnerProductSpace.toDual_apply_apply, interactionGradVec, hinner_eq,
      ← integral_sub (hint_W z) (hint_W x)]
    exact (integral_sub ((hint_W z).sub (hint_W x)) hinner_int).symm
  rw [hdiff, Real.norm_eq_abs]
  have habs : |∫ y, (W (z - y) - W (x - y) - ⟪∇ W (x - y), z - x⟫) ∂(μ : Measure (Euc d))| ≤
      (L / 2) * ‖z - x‖ ^ 2 := by
    calc |∫ y, (W (z - y) - W (x - y) - ⟪∇ W (x - y), z - x⟫) ∂(μ : Measure (Euc d))|
        ≤ ∫ y, ‖W (z - y) - W (x - y) - ⟪∇ W (x - y), z - x⟫‖ ∂(μ : Measure (Euc d)) :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ _y : Euc d, (L / 2) * ‖z - x‖ ^ 2 ∂(μ : Measure (Euc d)) :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (.of_forall fun y ↦ by
              dsimp only
              rw [Real.norm_eq_abs]
              have h := abs_sub_le_of_lip hW_diff hL hW_lip (x - y) (z - y)
              rwa [sub_sub_sub_cancel_right] at h)
      _ = (L / 2) * ‖z - x‖ ^ 2 := by simp [MeasureTheory.integral_const]
  refine habs.trans ?_
  have hd0 : 0 ≤ ‖z - x‖ := norm_nonneg _
  have hd_lt : ‖z - x‖ * (L + 1) < 2 * ε := (lt_div_iff₀ (by positivity)).1 hz
  nlinarith

theorem contDiff_convolution_P2 {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d) :
    ContDiff ℝ 1 (fun z : Euc d ↦ ∫ y, W (z - y) ∂(μ : Measure (Euc d))) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasGradientAt_convolution_P2 hW_cd hL hW_lip μ x).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (fun z : Euc d ↦ ∫ y, W (z - y) ∂(μ : Measure (Euc d))) = fun x ↦
      (InnerProductSpace.toDual ℝ (Euc d)).toContinuousLinearEquiv (interactionGradVec W μ x) :=
    funext fun x ↦ (hasGradientAt_convolution_P2 hW_cd hL hW_lip μ x).hasFDerivAt.fderiv
  rw [hfderiv_eq]
  exact (InnerProductSpace.toDual ℝ (Euc d)).toContinuousLinearEquiv.continuous.comp
    (continuous_of_lip hL (interactionGradVec_lip hW_cd hL hW_lip μ))

private lemma interactionGradVec_mem_tangentSpace {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d)
    (hm : MemLp (interactionGradVec W μ) 2 (μ : Measure (Euc d))) :
    hm.toLp (interactionGradVec W μ) ∈ TauCeti.wassersteinTangentSpace (μ : Measure (Euc d)) := by
  let Vμ : Euc d → ℝ := fun x ↦ ∫ y, W (x - y) ∂(μ : Measure (Euc d))
  have hgrad : ∀ x : Euc d, ∇ Vμ x = interactionGradVec W μ x := fun x ↦
    (hasGradientAt_convolution_P2 hW_cd hL hW_lip μ x).gradient
  have hVμ_cd : ContDiff ℝ 1 Vμ := contDiff_convolution_P2 hW_cd hL hW_lip μ
  have hVμ_lip : ∀ x y : Euc d, ‖∇ Vμ x - ∇ Vμ y‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    rw [hgrad x, hgrad y]
    exact interactionGradVec_lip hW_cd hL hW_lip μ x y
  have hm' : MemLp (∇ Vμ) 2 (μ : Measure (Euc d)) := hm.ae_eq (.of_forall fun x ↦ (hgrad x).symm)
  have hmem := memLp_gradient_mem_wassersteinTangentSpace μ hVμ_cd hL hVμ_lip hm'
  have heq : hm'.toLp (∇ Vμ) = hm.toLp (interactionGradVec W μ) := by
    ext1
    filter_upwards [hm'.coeFn_toLp, hm.coeFn_toLp] with x h1 h2
    rw [h1, h2, hgrad x]
  rwa [← heq]

/-- Wasserstein gradient of an even $C^{1,1}$ interaction energy
$\mathcal{W}(\mu) = \frac{1}{2}\iint W(x - y)\,d\mu(x)\,d\mu(y)$ (Section 2, line 140):
$\nabla_{W_2}\mathcal{W}(\mu)(x) = (\nabla W * \mu)(x) = \int \nabla W(x - y)\,d\mu(y)$. -/
private lemma interaction_bregman_identity {d : ℕ} {α : Type*} [MeasurableSpace α]
    {η : Measure α} [IsProbabilityMeasure η] {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖)
    {X Y : α → Euc d} (hX : MemLp X 2 η) (hY : MemLp Y 2 η) :
    Integrable (uncurry fun a b : α ↦ W (X a - X b)) (η.prod η) ∧
    Integrable (uncurry fun a b : α ↦ W (Y a - Y b)) (η.prod η) ∧
    Integrable (fun a : α ↦ ⟪∫ b, ∇ W (Y a - Y b) ∂η, X a - Y a⟫) η ∧
    Integrable (uncurry fun a b : α ↦ W (X a - X b) - W (Y a - Y b) -
      ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) (η.prod η) ∧
    ((1 / 2 : ℝ) * (∫ a, ∫ b, W (X a - X b) ∂η ∂η) -
      (1 / 2 : ℝ) * (∫ a, ∫ b, W (Y a - Y b) ∂η ∂η) -
      ∫ a, ⟪∫ b, ∇ W (Y a - Y b) ∂η, X a - Y a⟫ ∂η =
      (1 / 2 : ℝ) * ∫ a, ∫ b, (W (X a - X b) - W (Y a - Y b) -
        ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) ∂η ∂η) ∧
    |(1 / 2 : ℝ) * ∫ a, ∫ b, (W (X a - X b) - W (Y a - Y b) -
      ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) ∂η ∂η| ≤
      L * ∫ a, ‖X a - Y a‖ ^ 2 ∂η := by
  have hW_diff : Differentiable ℝ W := hW_cd.differentiable one_ne_zero
  have hX_sq : Integrable (fun a : α ↦ ‖X a‖ ^ 2) η :=
    (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hY_sq : Integrable (fun a : α ↦ ‖Y a‖ ^ 2) η :=
    (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY
  have hXY_sq : Integrable (fun a : α ↦ ‖X a‖ ^ 2 + ‖Y a‖ ^ 2) η := hX_sq.add hY_sq
  have hdom_prod : ∀ C : ℝ, Integrable (uncurry fun a b : α ↦
      C * (1 + 4 * (‖X a‖ ^ 2 + ‖Y a‖ ^ 2) + 4 * (‖X b‖ ^ 2 + ‖Y b‖ ^ 2))) (η.prod η) :=
    fun C ↦ by
      have hp1 : Integrable (fun p : α × α ↦ 4 * (‖X p.1‖ ^ 2 + ‖Y p.1‖ ^ 2)) (η.prod η) :=
        (hXY_sq.comp_fst η).const_mul 4
      have hp2 : Integrable (fun p : α × α ↦ 4 * (‖X p.2‖ ^ 2 + ‖Y p.2‖ ^ 2)) (η.prod η) :=
        (hXY_sq.comp_snd η).const_mul 4
      exact (((integrable_const (1 : ℝ)).add hp1).add hp2).const_mul C |>.congr
        (.of_forall fun p ↦ by dsimp only [uncurry, Pi.add_apply])
  have hX1 : AEStronglyMeasurable (fun p : α × α ↦ X p.1) (η.prod η) :=
    hX.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hX2 : AEStronglyMeasurable (fun p : α × α ↦ X p.2) (η.prod η) :=
    hX.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hY1 : AEStronglyMeasurable (fun p : α × α ↦ Y p.1) (η.prod η) :=
    hY.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hY2 : AEStronglyMeasurable (fun p : α × α ↦ Y p.2) (η.prod η) :=
    hY.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hW_pair_int : ∀ {Z₁ Z₂ : α × α → Euc d},
      AEStronglyMeasurable Z₁ (η.prod η) → AEStronglyMeasurable Z₂ (η.prod η) →
      (∀ p, ‖Z₁ p‖ ≤ ‖X p.1‖ + ‖Y p.1‖) → (∀ p, ‖Z₂ p‖ ≤ ‖X p.2‖ + ‖Y p.2‖) →
      Integrable (fun p : α × α ↦ W (Z₁ p - Z₂ p)) (η.prod η) :=
    fun {Z₁ Z₂} hZ₁ hZ₂ hb₁ hb₂ ↦ by
      refine (hdom_prod (|W 0| + ‖∇ W 0‖ + L / 2)).mono'
        (hW_cd.continuous.comp_aestronglyMeasurable (hZ₁.sub hZ₂)) (.of_forall fun p ↦ ?_)
      dsimp only [uncurry]
      rw [Real.norm_eq_abs]
      refine (abs_sub_zero_le_of_lip hW_diff hL hW_lip (Z₁ p - Z₂ p)).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have htri := norm_sub_le (Z₁ p) (Z₂ p)
      have h1p := hb₁ p; have h2p := hb₂ p
      have hn1 := norm_nonneg (Z₁ p); have hn2 := norm_nonneg (Z₂ p)
      have hn11 := norm_nonneg (X p.1); have hn12 := norm_nonneg (Y p.1)
      have hn21 := norm_nonneg (X p.2); have hn22 := norm_nonneg (Y p.2)
      have hsq1 : ‖Z₁ p - Z₂ p‖ ^ 2 ≤
          (‖X p.1‖ + ‖Y p.1‖ + ‖X p.2‖ + ‖Y p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (htri.trans (by linarith)) 2
      have hsq2 : (‖X p.1‖ + ‖Y p.1‖ + ‖X p.2‖ + ‖Y p.2‖) ^ 2 ≤
          4 * (‖X p.1‖ ^ 2 + ‖Y p.1‖ ^ 2 + ‖X p.2‖ ^ 2 + ‖Y p.2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖X p.1‖ - ‖Y p.1‖), sq_nonneg (‖X p.2‖ - ‖Y p.2‖),
          sq_nonneg (‖X p.1‖ - ‖X p.2‖), sq_nonneg (‖Y p.1‖ - ‖Y p.2‖),
          sq_nonneg (‖X p.1‖ - ‖Y p.2‖), sq_nonneg (‖Y p.1‖ - ‖X p.2‖)]
      linarith
  have hint_X : Integrable (uncurry fun a b : α ↦ W (X a - X b)) (η.prod η) :=
    hW_pair_int hX1 hX2 (fun p ↦ by linarith [norm_nonneg (Y p.1)])
      (fun p ↦ by linarith [norm_nonneg (Y p.2)])
  have hint_Y : Integrable (uncurry fun a b : α ↦ W (Y a - Y b)) (η.prod η) :=
    hW_pair_int hY1 hY2 (fun p ↦ by linarith [norm_nonneg (X p.1)])
      (fun p ↦ by linarith [norm_nonneg (X p.2)])
  have hint_lin : ∀ {Δ : α × α → Euc d}, AEStronglyMeasurable Δ (η.prod η) →
      (∀ p, ‖Δ p‖ ≤ ‖X p.1‖ + ‖Y p.1‖ + ‖X p.2‖ + ‖Y p.2‖) →
      Integrable (fun p : α × α ↦ ⟪∇ W (Y p.1 - Y p.2), Δ p⟫) (η.prod η) :=
    fun {Δ} hΔ hbΔ ↦ by
      refine (hdom_prod (2 * (1 + ‖∇ W 0‖ ^ 2 + L ^ 2))).mono'
        (((hW_cd.continuous_gradient one_ne_zero).comp_aestronglyMeasurable
          (hY1.sub hY2)).inner hΔ) (.of_forall fun p ↦ ?_)
      dsimp only [uncurry]
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hg1 := norm_gradient_le_of_lip hW_lip (Y p.1 - Y p.2)
      have hg2 := norm_sub_le (Y p.1) (Y p.2)
      have hd1 := hbΔ p
      have hn0 := norm_nonneg (∇ W 0); have hn_g := norm_nonneg (∇ W (Y p.1 - Y p.2))
      have hn_d := norm_nonneg (Δ p)
      have hu1 := norm_nonneg (X p.1); have hv1 := norm_nonneg (Y p.1)
      have hu2 := norm_nonneg (X p.2); have hv2 := norm_nonneg (Y p.2)
      have hA_sq : (‖∇ W 0‖ + L * (‖Y p.1‖ + ‖Y p.2‖)) ^ 2 ≤
          3 * (‖∇ W 0‖ ^ 2 + L ^ 2 * ‖Y p.1‖ ^ 2 + L ^ 2 * ‖Y p.2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖∇ W 0‖ - L * ‖Y p.1‖), sq_nonneg (‖∇ W 0‖ - L * ‖Y p.2‖),
          sq_nonneg (L * ‖Y p.1‖ - L * ‖Y p.2‖)]
      have hB_sq : (‖X p.1‖ + ‖Y p.1‖ + ‖X p.2‖ + ‖Y p.2‖) ^ 2 ≤
          4 * (‖X p.1‖ ^ 2 + ‖Y p.1‖ ^ 2 + ‖X p.2‖ ^ 2 + ‖Y p.2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖X p.1‖ - ‖Y p.1‖), sq_nonneg (‖X p.2‖ - ‖Y p.2‖),
          sq_nonneg (‖X p.1‖ - ‖X p.2‖), sq_nonneg (‖Y p.1‖ - ‖Y p.2‖),
          sq_nonneg (‖X p.1‖ - ‖Y p.2‖), sq_nonneg (‖Y p.1‖ - ‖X p.2‖)]
      have hAB : (‖∇ W 0‖ + L * (‖Y p.1‖ + ‖Y p.2‖)) * (‖X p.1‖ + ‖Y p.1‖ + ‖X p.2‖ + ‖Y p.2‖) ≤
          (1 / 2 : ℝ) * ((‖∇ W 0‖ + L * (‖Y p.1‖ + ‖Y p.2‖)) ^ 2 +
            (‖X p.1‖ + ‖Y p.1‖ + ‖X p.2‖ + ‖Y p.2‖) ^ 2) := by
        nlinarith [sq_nonneg ((‖∇ W 0‖ + L * (‖Y p.1‖ + ‖Y p.2‖)) -
          (‖X p.1‖ + ‖Y p.1‖ + ‖X p.2‖ + ‖Y p.2‖))]
      have hprod_le : ‖∇ W (Y p.1 - Y p.2)‖ * ‖Δ p‖ ≤
          (‖∇ W 0‖ + L * (‖Y p.1‖ + ‖Y p.2‖)) * (‖X p.1‖ + ‖Y p.1‖ + ‖X p.2‖ + ‖Y p.2‖) :=
        mul_le_mul (hg1.trans (by nlinarith)) hd1 hn_d (by positivity)
      nlinarith [sq_nonneg (‖∇ W 0‖), sq_nonneg (L * ‖Y p.1‖), sq_nonneg (L * ‖Y p.2‖)]
  have hint_lin1 : Integrable (uncurry fun a b : α ↦ ⟪∇ W (Y a - Y b), X a - Y a⟫) (η.prod η) :=
    hint_lin (hX1.sub hY1) fun p ↦
      (norm_sub_le _ _).trans (by linarith [norm_nonneg (X p.2), norm_nonneg (Y p.2)])
  have hint_lin2 : Integrable (uncurry fun a b : α ↦ ⟪∇ W (Y a - Y b), X b - Y b⟫) (η.prod η) :=
    hint_lin (hX2.sub hY2) fun p ↦
      (norm_sub_le _ _).trans (by linarith [norm_nonneg (X p.1), norm_nonneg (Y p.1)])
  have hY_norm_int : Integrable (fun b : α ↦ ‖Y b‖) η := by
    refine ((integrable_const (1 : ℝ)).add hY_sq).mono' hY.aestronglyMeasurable.norm
      (.of_forall fun b ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖Y b‖ - 1), norm_nonneg (Y b)]
  have hgrad_int_b : ∀ a : α, Integrable (fun b : α ↦ ∇ W (Y a - Y b)) η := fun a ↦ by
    have hdom : Integrable (fun b : α ↦ (‖∇ W 0‖ + L * ‖Y a‖) + L * ‖Y b‖) η :=
      (integrable_const _).add (hY_norm_int.const_mul L)
    refine hdom.mono' ((hW_cd.continuous_gradient one_ne_zero).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub hY.aestronglyMeasurable)) (.of_forall fun b ↦ ?_)
    have h1 := norm_gradient_le_of_lip hW_lip (Y a - Y b)
    have h2 := norm_sub_le (Y a) (Y b)
    nlinarith
  have h_lin_eq1 : (∫ a, ⟪∫ b, ∇ W (Y a - Y b) ∂η, X a - Y a⟫ ∂η) =
      ∫ a, ∫ b, ⟪∇ W (Y a - Y b), X a - Y a⟫ ∂η ∂η := by
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    rw [real_inner_comm, ← integral_inner (hgrad_int_b a) (X a - Y a)]
    refine integral_congr_ae (.of_forall fun b ↦ real_inner_comm _ _)
  have hint_outer1 : Integrable (fun a : α ↦ ⟪∫ b, ∇ W (Y a - Y b) ∂η, X a - Y a⟫) η := by
    refine hint_lin1.integral_prod_left.congr (.of_forall fun a ↦ ?_)
    dsimp only [uncurry]
    rw [real_inner_comm, ← integral_inner (hgrad_int_b a) (X a - Y a)]
    refine integral_congr_ae (.of_forall fun b ↦ real_inner_comm _ _)
  have h_lin_swap : (∫ a, ∫ b, ⟪∇ W (Y a - Y b), X a - Y a⟫ ∂η ∂η) =
      - ∫ a, ∫ b, ⟪∇ W (Y a - Y b), X b - Y b⟫ ∂η ∂η := by
    rw [integral_integral_swap hint_lin1, ← integral_neg]
    refine integral_congr_ae (.of_forall fun b ↦ ?_)
    dsimp only
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    have hev := gradient_neg_eq_neg_of_even hW_diff hW_even (Y b - Y a)
    rw [neg_sub] at hev
    rw [hev, inner_neg_left]
  have h_lin_half : (∫ a, ⟪∫ b, ∇ W (Y a - Y b) ∂η, X a - Y a⟫ ∂η) =
      (1 / 2 : ℝ) * ((∫ a, ∫ b, ⟪∇ W (Y a - Y b), X a - Y a⟫ ∂η ∂η) -
        (∫ a, ∫ b, ⟪∇ W (Y a - Y b), X b - Y b⟫ ∂η ∂η)) := by
    rw [h_lin_eq1]; linarith [h_lin_swap]
  have hint_rem : Integrable (uncurry fun a b : α ↦
      W (X a - X b) - W (Y a - Y b) - ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) (η.prod η) := by
    refine ((hint_X.sub hint_Y).sub (hint_lin1.sub hint_lin2)).congr (.of_forall fun p ↦ ?_)
    simp only [uncurry, Pi.sub_apply, inner_sub_right]
    ring
  have hdiff : (1 / 2 : ℝ) * (∫ a, ∫ b, W (X a - X b) ∂η ∂η) -
      (1 / 2 : ℝ) * (∫ a, ∫ b, W (Y a - Y b) ∂η ∂η) -
      ∫ a, ⟪∫ b, ∇ W (Y a - Y b) ∂η, X a - Y a⟫ ∂η =
      (1 / 2 : ℝ) * ∫ a, ∫ b, (W (X a - X b) - W (Y a - Y b) -
        ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) ∂η ∂η := by
    have hpX : (∫ a, ∫ b, W (X a - X b) ∂η ∂η) =
        ∫ p, uncurry (fun a b ↦ W (X a - X b)) p ∂(η.prod η) := (integral_prod _ hint_X).symm
    have hpY : (∫ a, ∫ b, W (Y a - Y b) ∂η ∂η) =
        ∫ p, uncurry (fun a b ↦ W (Y a - Y b)) p ∂(η.prod η) := (integral_prod _ hint_Y).symm
    have hpL1 : (∫ a, ∫ b, ⟪∇ W (Y a - Y b), X a - Y a⟫ ∂η ∂η) =
        ∫ p, uncurry (fun a b ↦ ⟪∇ W (Y a - Y b), X a - Y a⟫) p ∂(η.prod η) :=
      (integral_prod _ hint_lin1).symm
    have hpL2 : (∫ a, ∫ b, ⟪∇ W (Y a - Y b), X b - Y b⟫ ∂η ∂η) =
        ∫ p, uncurry (fun a b ↦ ⟪∇ W (Y a - Y b), X b - Y b⟫) p ∂(η.prod η) :=
      (integral_prod _ hint_lin2).symm
    have hpRem : (∫ a, ∫ b, (W (X a - X b) - W (Y a - Y b) -
        ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) ∂η ∂η) =
        ∫ p, uncurry (fun a b ↦ W (X a - X b) - W (Y a - Y b) -
          ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) p ∂(η.prod η) :=
      (integral_prod _ hint_rem).symm
    have hdiff_prod : (∫ p, uncurry (fun a b ↦ W (X a - X b)) p ∂(η.prod η)) -
        (∫ p, uncurry (fun a b ↦ W (Y a - Y b)) p ∂(η.prod η)) -
        ((∫ p, uncurry (fun a b ↦ ⟪∇ W (Y a - Y b), X a - Y a⟫) p ∂(η.prod η)) -
          (∫ p, uncurry (fun a b ↦ ⟪∇ W (Y a - Y b), X b - Y b⟫) p ∂(η.prod η))) =
        ∫ p, uncurry (fun a b ↦ W (X a - X b) - W (Y a - Y b) -
          ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) p ∂(η.prod η) := by
      have h1 : (∫ p, uncurry (fun a b ↦ W (X a - X b)) p ∂(η.prod η)) -
          (∫ p, uncurry (fun a b ↦ W (Y a - Y b)) p ∂(η.prod η)) =
          ∫ p, ((uncurry fun a b ↦ W (X a - X b)) -
            (uncurry fun a b ↦ W (Y a - Y b))) p ∂(η.prod η) :=
        (integral_sub hint_X hint_Y).symm
      have h2 : (∫ p, uncurry (fun a b ↦ ⟪∇ W (Y a - Y b), X a - Y a⟫) p ∂(η.prod η)) -
          (∫ p, uncurry (fun a b ↦ ⟪∇ W (Y a - Y b), X b - Y b⟫) p ∂(η.prod η)) =
          ∫ p, ((uncurry fun a b ↦ ⟪∇ W (Y a - Y b), X a - Y a⟫) -
            (uncurry fun a b ↦ ⟪∇ W (Y a - Y b), X b - Y b⟫)) p ∂(η.prod η) :=
        (integral_sub hint_lin1 hint_lin2).symm
      rw [h1, h2, ← integral_sub (hint_X.sub hint_Y) (hint_lin1.sub hint_lin2)]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp only [uncurry, Pi.sub_apply, inner_sub_right]
      ring
    rw [h_lin_half, hpX, hpY, hpL1, hpL2, hpRem, ← mul_sub, ← mul_sub, hdiff_prod]
  have hsq_η : Integrable (fun a : α ↦ ‖X a - Y a‖ ^ 2) η :=
    (memLp_two_iff_integrable_sq_norm (hX.sub hY).aestronglyMeasurable).mp (hX.sub hY)
  have hdom_rem : Integrable (uncurry fun a b : α ↦
      L * (‖X a - Y a‖ ^ 2 + ‖X b - Y b‖ ^ 2)) (η.prod η) :=
    ((hsq_η.comp_fst η).add (hsq_η.comp_snd η)).const_mul L
  have habs_le : |∫ a, ∫ b, (W (X a - X b) - W (Y a - Y b) -
      ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) ∂η ∂η| ≤
      ∫ a, ∫ b, L * (‖X a - Y a‖ ^ 2 + ‖X b - Y b‖ ^ 2) ∂η ∂η := by
    calc |∫ a, ∫ b, (W (X a - X b) - W (Y a - Y b) -
            ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) ∂η ∂η|
        ≤ ∫ a, ‖∫ b, (W (X a - X b) - W (Y a - Y b) -
            ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫) ∂η‖ ∂η :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ a, ∫ b, ‖W (X a - X b) - W (Y a - Y b) -
            ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫‖ ∂η ∂η :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            hint_rem.norm.integral_prod_left
            (.of_forall fun a ↦ norm_integral_le_integral_norm _)
      _ ≤ ∫ a, ∫ b, L * (‖X a - Y a‖ ^ 2 + ‖X b - Y b‖ ^ 2) ∂η ∂η := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            hdom_rem.integral_prod_left (.of_forall fun a ↦ ?_)
          dsimp only
          by_cases hint_a : Integrable (fun b : α ↦
              ‖W (X a - X b) - W (Y a - Y b) - ⟪∇ W (Y a - Y b), (X a - X b) - (Y a - Y b)⟫‖) η
          · refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (((integrable_const (‖X a - Y a‖ ^ 2)).add hsq_η).const_mul L) (.of_forall fun b ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs]
            refine (abs_sub_le_of_lip hW_diff hL hW_lip (Y a - Y b) (X a - X b)).trans ?_
            have heq_vec : (X a - X b) - (Y a - Y b) = (X a - Y a) - (X b - Y b) := by abel
            rw [heq_vec]
            have htri := norm_sub_le (X a - Y a) (X b - Y b)
            have hn1 := norm_nonneg (X a - Y a); have hn2 := norm_nonneg (X b - Y b)
            have hn12 := norm_nonneg ((X a - Y a) - (X b - Y b))
            have hsq_le : ‖(X a - Y a) - (X b - Y b)‖ ^ 2 ≤
                2 * (‖X a - Y a‖ ^ 2 + ‖X b - Y b‖ ^ 2) := by
              nlinarith [sq_nonneg (‖X a - Y a‖ - ‖X b - Y b‖),
                sq_nonneg (‖X a - Y a‖ + ‖X b - Y b‖ - ‖(X a - Y a) - (X b - Y b)‖)]
            exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by ring)
          · rw [integral_undef hint_a]
            exact integral_nonneg fun b ↦ by positivity
  have hdom_eval : (1 / 2 : ℝ) * ∫ a, ∫ b, L * (‖X a - Y a‖ ^ 2 + ‖X b - Y b‖ ^ 2) ∂η ∂η =
      L * ∫ a, ‖X a - Y a‖ ^ 2 ∂η := by
    have hinner_eq : ∀ a : α, (∫ b : α, L * (‖X a - Y a‖ ^ 2 + ‖X b - Y b‖ ^ 2) ∂η) =
        L * ‖X a - Y a‖ ^ 2 + L * ∫ b, ‖X b - Y b‖ ^ 2 ∂η := fun a ↦ by
      simp_rw [mul_add]
      rw [integral_add (integrable_const _) (hsq_η.const_mul L),
        integral_const, integral_const_mul]
      simp
    simp_rw [hinner_eq]
    rw [integral_add (hsq_η.const_mul L) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  refine ⟨hint_X, hint_Y, hint_outer1, hint_rem, hdiff, ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left habs_le (by positivity)).trans_eq hdom_eval

theorem isWassersteinGradAt_interactionEnergyP2 {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d)
    (hm : MemLp (interactionGradVec W μ) 2 (μ : Measure (Euc d))) :
    IsWassersteinGradAt (interactionEnergyP2 W) μ (hm.toLp (interactionGradVec W μ)) := by
  rw [isWassersteinGradAt_iff]
  refine ⟨interactionGradVec_mem_tangentSpace hW_cd hL hW_lip μ hm,
    fun ε hε ↦ ⟨ε / (L + 1), by positivity, fun ν hν γ hγ ↦ ?_⟩⟩
  have hγ_prob : IsProbabilityMeasure γ := hγ.toIsCoupling.isProbabilityMeasure
  have h1 : MemLp (Prod.fst : Euc d × Euc d → Euc d) 2 γ :=
    μ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst
  have h2 : MemLp (Prod.snd : Euc d × Euc d → Euc d) 2 γ :=
    ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_snd
  obtain ⟨hint_snd, hint_fst, _, _, hdiff_raw, hbound_raw⟩ :=
    interaction_bregman_identity hW_cd hW_even hL hW_lip h2 h1
  have hW_meas : Measurable (uncurry fun x y : Euc d ↦ W (x - y)) :=
    (hW_cd.continuous.comp (continuous_fst.sub continuous_snd)).measurable
  have h_energy_ν : interactionEnergyP2 W ν =
      (1 / 2 : ℝ) * ∫ z₁, ∫ z₂, W (z₁.2 - z₂.2) ∂γ ∂γ := by
    have hmap : ((γ.prod γ).map (Prod.map Prod.snd Prod.snd)) =
        (ν : Measure (Euc d)).prod (ν : Measure (Euc d)) := by
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_snd,
        hγ.toIsCoupling.measurePreserving_snd.map_eq]
    have hW_ν_int : Integrable (uncurry fun x y : Euc d ↦ W (x - y))
        ((ν : Measure (Euc d)).prod (ν : Measure (Euc d))) := by
      rw [← hmap]; exact (integrable_map_measure hW_meas.aestronglyMeasurable
        (measurable_snd.prodMap measurable_snd).aemeasurable).mpr hint_snd
    have hprod_ν : (∫ p, uncurry (fun x y : Euc d ↦ W (x - y)) p
        ∂((ν : Measure (Euc d)).prod (ν : Measure (Euc d)))) =
        ∫ x, ∫ y, W (x - y) ∂(ν : Measure (Euc d)) ∂(ν : Measure (Euc d)) :=
      integral_prod _ hW_ν_int
    have hprod_γ : (∫ p, uncurry (fun z₁ z₂ : Euc d × Euc d ↦ W (z₁.2 - z₂.2)) p ∂(γ.prod γ)) =
        ∫ z₁, ∫ z₂, W (z₁.2 - z₂.2) ∂γ ∂γ :=
      integral_prod _ hint_snd
    rw [interactionEnergyP2, ← hprod_ν, ← hmap,
      integral_map (measurable_snd.prodMap measurable_snd).aemeasurable
        hW_meas.aestronglyMeasurable, ← hprod_γ]
    rfl
  have h_energy_μ : interactionEnergyP2 W μ =
      (1 / 2 : ℝ) * ∫ z₁, ∫ z₂, W (z₁.1 - z₂.1) ∂γ ∂γ := by
    have hmap : ((γ.prod γ).map (Prod.map Prod.fst Prod.fst)) =
        (μ : Measure (Euc d)).prod (μ : Measure (Euc d)) := by
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst,
        hγ.toIsCoupling.measurePreserving_fst.map_eq]
    have hW_μ_int : Integrable (uncurry fun x y : Euc d ↦ W (x - y))
        ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) := by
      rw [← hmap]; exact (integrable_map_measure hW_meas.aestronglyMeasurable
        (measurable_fst.prodMap measurable_fst).aemeasurable).mpr hint_fst
    have hprod_μ : (∫ p, uncurry (fun x y : Euc d ↦ W (x - y)) p
        ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d)))) =
        ∫ x, ∫ y, W (x - y) ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) :=
      integral_prod _ hW_μ_int
    have hprod_γ : (∫ p, uncurry (fun z₁ z₂ : Euc d × Euc d ↦ W (z₁.1 - z₂.1)) p ∂(γ.prod γ)) =
        ∫ z₁, ∫ z₂, W (z₁.1 - z₂.1) ∂γ ∂γ :=
      integral_prod _ hint_fst
    rw [interactionEnergyP2, ← hprod_μ, ← hmap,
      integral_map (measurable_fst.prodMap measurable_fst).aemeasurable
        hW_meas.aestronglyMeasurable, ← hprod_γ]
    rfl
  have hgrad_γ : ∀ x : Euc d, interactionGradVec W μ x = ∫ z₂ : Euc d × Euc d, ∇ W (x - z₂.1) ∂γ :=
    fun x ↦ by
      have hint_g : AEStronglyMeasurable (fun y : Euc d ↦ ∇ W (x - y)) (γ.map Prod.fst) :=
        ((hW_cd.continuous_gradient one_ne_zero).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      rw [interactionGradVec, ← hγ.toIsCoupling.measurePreserving_fst.map_eq,
        integral_map measurable_fst.aemeasurable hint_g]
  have h_lin_eq : (∫ z : Euc d × Euc d, ⟪(hm.toLp (interactionGradVec W μ) : Euc d → Euc d) z.1,
      z.2 - z.1⟫ ∂γ) = ∫ z₁, ⟪∫ z₂, ∇ W (z₁.1 - z₂.1) ∂γ, z₁.2 - z₁.1⟫ ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
      hm.coeFn_toLp] with z hz
    rw [hz, hgrad_γ z.1]
  rw [h_energy_ν, h_energy_μ, h_lin_eq, hdiff_raw]
  refine hbound_raw.trans ?_
  have hdist_eq : ∫ z : Euc d × Euc d, ‖z.2 - z.1‖ ^ 2 ∂γ = dist μ ν ^ 2 := by
    rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hγ]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [norm_sub_rev]
  rw [hdist_eq]
  have hd0 : 0 ≤ dist μ ν := dist_nonneg
  have hd_lt : dist μ ν * (L + 1) < ε := (lt_div_iff₀ (by positivity)).1 hν
  nlinarith

theorem memLp_interactionGradVec {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d) :
    MemLp (interactionGradVec W μ) 2 (μ : Measure (Euc d)) :=
  memLp_of_linear_bound μ
    (continuous_of_lip hL (interactionGradVec_lip hW_cd hL hW_lip μ)).aestronglyMeasurable
    (interactionGradVec_norm_le hL hW_lip μ)

theorem isWDifferentiable_interactionEnergyP2 {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) :
    IsWDifferentiable (interactionEnergyP2 W) :=
  isWDifferentiable_iff.2 fun μ ↦ isWDifferentiableAt_iff.2
    ⟨_, isWassersteinGradAt_interactionEnergyP2 hW_cd hW_even hL hW_lip μ
      (memLp_interactionGradVec hW_cd hL hW_lip μ)⟩

theorem wassersteinGrad_interactionEnergyP2_ae_eq {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d) :
    (wassersteinGrad (interactionEnergyP2 W) μ : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))]
      interactionGradVec W μ := by
  have hm := memLp_interactionGradVec hW_cd hL hW_lip μ
  have hg := isWassersteinGradAt_interactionEnergyP2 hW_cd hW_even hL hW_lip μ hm
  have heq := (isWassersteinGradAt_iff_eq_wassersteinGrad
    (isWDifferentiable_iff.1 (isWDifferentiable_interactionEnergyP2 hW_cd hW_even hL hW_lip) μ)
    _).1 hg
  rw [← heq]
  exact hm.coeFn_toLp

private lemma interactionEnergyP2_pushforwardP2 {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    interactionEnergyP2 W (pushforwardP2 μ T) =
      (1 / 2 : ℝ) * ∫ ω₁, ∫ ω₂, W (T ω₁ - T ω₂) ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) := by
  obtain ⟨hint_T, _, _, _, _, _⟩ :=
    interaction_bregman_identity hW_cd hW_even hL hW_lip (Lp.memLp T) (Lp.memLp T)
  have hW_meas : Measurable (uncurry fun x y : Euc d ↦ W (x - y)) :=
    (hW_cd.continuous.comp (continuous_fst.sub continuous_snd)).measurable
  let T_mk := (Lp.aestronglyMeasurable T).mk T
  have hT_ae : (T : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] T_mk :=
    (Lp.aestronglyMeasurable T).ae_eq_mk
  have hT_meas : Measurable T_mk := (Lp.aestronglyMeasurable T).measurable_mk
  have hmap1 : (pushforwardP2 μ T : Measure (Euc d)) = (μ : Measure (Euc d)).map T_mk := by
    rw [coe_pushforwardP2]
    exact Measure.map_congr hT_ae
  have hmap2 : ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))).map (Prod.map T_mk T_mk) =
      ((pushforwardP2 μ T : Measure (Euc d)).prod (pushforwardP2 μ T : Measure (Euc d))) := by
    rw [hmap1, Measure.map_prod_map _ _ hT_meas hT_meas]
  have hint_Tmk : Integrable (uncurry fun ω₁ ω₂ : Euc d ↦ W (T_mk ω₁ - T_mk ω₂))
      ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) := by
    refine hint_T.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hT_ae,
      Measure.quasiMeasurePreserving_snd.ae hT_ae] with p h1 h2
    simp only [uncurry, h1, h2]
  have hW_int : Integrable (uncurry fun x y : Euc d ↦ W (x - y))
      ((pushforwardP2 μ T : Measure (Euc d)).prod (pushforwardP2 μ T : Measure (Euc d))) := by
    rw [← hmap2]
    exact (integrable_map_measure hW_meas.aestronglyMeasurable
      (hT_meas.prodMap hT_meas).aemeasurable).mpr hint_Tmk
  have hprod_W : (∫ p, uncurry (fun x y : Euc d ↦ W (x - y)) p
      ∂((pushforwardP2 μ T : Measure (Euc d)).prod (pushforwardP2 μ T : Measure (Euc d)))) =
      ∫ x, ∫ y, W (x - y) ∂(pushforwardP2 μ T : Measure (Euc d))
        ∂(pushforwardP2 μ T : Measure (Euc d)) :=
    integral_prod _ hW_int
  have hprod_Tmk : (∫ p, uncurry (fun ω₁ ω₂ : Euc d ↦ W (T_mk ω₁ - T_mk ω₂)) p
      ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d)))) =
      ∫ ω₁, ∫ ω₂, W (T_mk ω₁ - T_mk ω₂) ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) :=
    integral_prod _ hint_Tmk
  rw [interactionEnergyP2, ← hprod_W, ← hmap2,
    integral_map (hT_meas.prodMap hT_meas).aemeasurable hW_meas.aestronglyMeasurable]
  refine congrArg ((1 / 2 : ℝ) * ·) (hprod_Tmk.trans (integral_congr_ae ?_))
  filter_upwards [hT_ae] with ω₁ h1
  refine integral_congr_ae ?_
  filter_upwards [hT_ae] with ω₂ h2
  simp only [h1, h2]

theorem hasLiftedGradAt_interactionEnergyP2 {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d)
    (S : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    HasLiftedGradAt (interactionEnergyP2 W) μ S := by
  let g := compLp S (wassersteinGrad (interactionEnergyP2 W) (pushforwardP2 μ S))
  rw [hasLiftedGradAt_iff]
  refine ⟨isWDifferentiable_iff.1
    (isWDifferentiable_interactionEnergyP2 hW_cd hW_even hL hW_lip) (pushforwardP2 μ S), ?_⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds S (div_pos hε (by positivity : 0 < L + 1))) fun T hT ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hT
  obtain ⟨_, _, _, _, hdiff_raw, hbound_raw⟩ :=
    interaction_bregman_identity hW_cd hW_even hL hW_lip (Lp.memLp T) (Lp.memLp S)
  have hg_ae : (g : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))]
      fun ω ↦ ∫ ω₂, ∇ W (S ω - S ω₂) ∂(μ : Measure (Euc d)) := by
    have hmap : (wassersteinGrad (interactionEnergyP2 W) (pushforwardP2 μ S) : Euc d → Euc d) =ᵐ[
        (μ : Measure (Euc d)).map S] interactionGradVec W (pushforwardP2 μ S) := by
      rw [← coe_pushforwardP2]
      exact wassersteinGrad_interactionEnergyP2_ae_eq hW_cd hW_even hL hW_lip (pushforwardP2 μ S)
    filter_upwards [compLp_ae_eq S (wassersteinGrad (interactionEnergyP2 W) (pushforwardP2 μ S)),
      ae_of_ae_map (Lp.aestronglyMeasurable S).aemeasurable hmap] with ω hx1 hx2
    have hint_g : AEStronglyMeasurable (fun y : Euc d ↦ ∇ W (S ω - y))
        ((μ : Measure (Euc d)).map S) :=
      ((hW_cd.continuous_gradient one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    rw [hx1, Function.comp_apply, hx2, interactionGradVec, coe_pushforwardP2,
      integral_map (Lp.aestronglyMeasurable S).aemeasurable hint_g]
  have hinner_eq : innerSL ℝ g (T - S) =
      ∫ ω₁, ⟪∫ ω₂, ∇ W (S ω₁ - S ω₂) ∂(μ : Measure (Euc d)), T ω₁ - S ω₁⟫
        ∂(μ : Measure (Euc d)) := by
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae, Lp.coeFn_sub T S] with ω hx1 hx2
    rw [hx1, hx2, Pi.sub_apply]
  have hnorm_sq : ∫ ω, ‖T ω - S ω‖ ^ 2 ∂(μ : Measure (Euc d)) = ‖T - S‖ ^ 2 := by
    rw [norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub T S] with ω hx
    rw [hx, Pi.sub_apply]
  rw [liftedFunctional_apply, liftedFunctional_apply,
    interactionEnergyP2_pushforwardP2 hW_cd hW_even hL hW_lip μ T,
    interactionEnergyP2_pushforwardP2 hW_cd hW_even hL hW_lip μ S,
    hinner_eq, hdiff_raw]
  refine hbound_raw.trans ?_
  rw [hnorm_sq]
  have hd0 : 0 ≤ ‖T - S‖ := norm_nonneg _
  have hd_lt : ‖T - S‖ * (L + 1) < ε := (lt_div_iff₀ (by positivity)).1 hT
  nlinarith

private lemma wassersteinBregmanDiv_interactionEnergyP2 {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d)
    (T U : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    Integrable (uncurry fun ω₁ ω₂ : Euc d ↦ W (T ω₁ - T ω₂) - W (U ω₁ - U ω₂) -
      ⟪∇ W (U ω₁ - U ω₂), (T ω₁ - T ω₂) - (U ω₁ - U ω₂)⟫)
      ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) ∧
    (wassersteinBregmanDiv (interactionEnergyP2 W) μ T U =
      (1 / 2 : ℝ) * ∫ ω₁, ∫ ω₂, (W (T ω₁ - T ω₂) - W (U ω₁ - U ω₂) -
        ⟪∇ W (U ω₁ - U ω₂), (T ω₁ - T ω₂) - (U ω₁ - U ω₂)⟫)
        ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d))) ∧
    |wassersteinBregmanDiv (interactionEnergyP2 W) μ T U| ≤ L * ‖T - U‖ ^ 2 := by
  obtain ⟨_, _, _, hint_rem, hdiff_raw, hbound_raw⟩ :=
    interaction_bregman_identity hW_cd hW_even hL hW_lip (Lp.memLp T) (Lp.memLp U)
  have hg_ae : (compLp U (wassersteinGrad (interactionEnergyP2 W) (pushforwardP2 μ U)) :
      Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))]
      fun ω ↦ ∫ ω₂, ∇ W (U ω - U ω₂) ∂(μ : Measure (Euc d)) := by
    have hmap : (wassersteinGrad (interactionEnergyP2 W) (pushforwardP2 μ U) : Euc d → Euc d) =ᵐ[
        (μ : Measure (Euc d)).map U] interactionGradVec W (pushforwardP2 μ U) := by
      rw [← coe_pushforwardP2]
      exact wassersteinGrad_interactionEnergyP2_ae_eq hW_cd hW_even hL hW_lip (pushforwardP2 μ U)
    filter_upwards [compLp_ae_eq U (wassersteinGrad (interactionEnergyP2 W) (pushforwardP2 μ U)),
      ae_of_ae_map (Lp.aestronglyMeasurable U).aemeasurable hmap] with ω hx1 hx2
    have hint_g : AEStronglyMeasurable (fun y : Euc d ↦ ∇ W (U ω - y))
        ((μ : Measure (Euc d)).map U) :=
      ((hW_cd.continuous_gradient one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    rw [hx1, Function.comp_apply, hx2, interactionGradVec, coe_pushforwardP2,
      integral_map (Lp.aestronglyMeasurable U).aemeasurable hint_g]
  have hinner_eq : inner ℝ (compLp U (wassersteinGrad (interactionEnergyP2 W) (pushforwardP2 μ U)))
      (T - U) =
      ∫ ω₁, ⟪∫ ω₂, ∇ W (U ω₁ - U ω₂) ∂(μ : Measure (Euc d)), T ω₁ - U ω₁⟫
        ∂(μ : Measure (Euc d)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae, Lp.coeFn_sub T U] with ω hx1 hx2
    rw [hx1, hx2, Pi.sub_apply]
  have hbreg : wassersteinBregmanDiv (interactionEnergyP2 W) μ T U =
      (1 / 2 : ℝ) * ∫ ω₁, ∫ ω₂, (W (T ω₁ - T ω₂) - W (U ω₁ - U ω₂) -
        ⟪∇ W (U ω₁ - U ω₂), (T ω₁ - T ω₂) - (U ω₁ - U ω₂)⟫)
        ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) := by
    rw [wassersteinBregmanDiv_def,
      interactionEnergyP2_pushforwardP2 hW_cd hW_even hL hW_lip μ T,
      interactionEnergyP2_pushforwardP2 hW_cd hW_even hL hW_lip μ U,
      hinner_eq, hdiff_raw]
  have hnorm_sq : ∫ ω, ‖T ω - U ω‖ ^ 2 ∂(μ : Measure (Euc d)) = ‖T - U‖ ^ 2 := by
    rw [norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub T U] with ω hx
    rw [hx, Pi.sub_apply]
  refine ⟨hint_rem, hbreg, ?_⟩
  rw [hbreg, ← hnorm_sq]
  exact hbound_raw

theorem interactionEnergyP2_bregman_abs_le {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖) (μ : P2 d)
    (T U : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    |wassersteinBregmanDiv (interactionEnergyP2 W) μ T U| ≤ L * ‖T - U‖ ^ 2 :=
  (wassersteinBregmanDiv_interactionEnergyP2 hW_cd hW_even hL hW_lip μ T U).2.2

/-- Total convexity on $\mathcal{P}_2(\Omega)$ of an even $C^{1,1}$ interaction energy whose
kernel $W$ is convex on $\Omega - \Omega$. -/
theorem isTotallyConvexOn_interactionEnergyP2 {d : ℕ} {Ω : Set (Euc d)} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖)
    (hW_cvx : ∀ x ∈ Ω - Ω, ∀ y ∈ Ω - Ω, 0 ≤ W x - W y - ⟪∇ W y, x - y⟫) :
    IsTotallyConvexOn (P2Supported Ω) 0 (interactionEnergyP2 W) := by
  rw [isTotallyConvexOn_iff]
  intro μ T U _ hTΩ hUΩ
  rw [zero_div, zero_mul]
  obtain ⟨hint_rem, hbreg, _⟩ :=
    wassersteinBregmanDiv_interactionEnergyP2 hW_cd hW_even hL hW_lip μ T U
  rw [hbreg]
  refine mul_nonneg (by positivity) ?_
  have hprod_ae : ∀ᵐ p ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d))),
      0 ≤ W (T p.1 - T p.2) - W (U p.1 - U p.2) -
        ⟪∇ W (U p.1 - U p.2), (T p.1 - T p.2) - (U p.1 - U p.2)⟫ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_mem_of_pushforwardP2_mem_P2Supported hTΩ),
      Measure.quasiMeasurePreserving_snd.ae (ae_mem_of_pushforwardP2_mem_P2Supported hTΩ),
      Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_pushforwardP2_mem_P2Supported hUΩ),
      Measure.quasiMeasurePreserving_snd.ae (ae_mem_of_pushforwardP2_mem_P2Supported hUΩ)]
      with p hT1 hT2 hU1 hU2
    exact hW_cvx _ (Set.sub_mem_sub hT1 hT2) _ (Set.sub_mem_sub hU1 hU2)
  have hprod_eq : (∫ p, uncurry (fun ω₁ ω₂ : Euc d ↦
      W (T ω₁ - T ω₂) - W (U ω₁ - U ω₂) -
        ⟪∇ W (U ω₁ - U ω₂), (T ω₁ - T ω₂) - (U ω₁ - U ω₂)⟫) p
      ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d)))) =
      ∫ ω₁, ∫ ω₂, (W (T ω₁ - T ω₂) - W (U ω₁ - U ω₂) -
        ⟪∇ W (U ω₁ - U ω₂), (T ω₁ - T ω₂) - (U ω₁ - U ω₂)⟫)
        ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) :=
    integral_prod _ hint_rem
  rw [← hprod_eq]
  exact integral_nonneg_of_ae hprod_ae

theorem isTotallyConvex_interactionEnergyP2 {d : ℕ} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖)
    (hW_cvx : ∀ x y : Euc d, 0 ≤ W x - W y - ⟪∇ W y, x - y⟫) :
    IsTotallyConvex 0 (interactionEnergyP2 W) := by
  rw [isTotallyConvex_iff]
  intro μ T U
  have hmem : ∀ η : P2 d, η ∈ P2Supported Set.univ := fun η ↦ by simp [mem_P2Supported_iff]
  exact (isTotallyConvexOn_iff.1 (isTotallyConvexOn_interactionEnergyP2 (Ω := Set.univ)
    hW_cd hW_even hL hW_lip fun x _ y _ ↦ hW_cvx x y)) μ T U
    (hmem μ) (hmem (pushforwardP2 μ T)) (hmem (pushforwardP2 μ U))

end PotentialAndInteraction

end Papers.arxiv_2606_27767
