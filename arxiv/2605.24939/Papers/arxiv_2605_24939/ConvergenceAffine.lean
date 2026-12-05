module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2605_24939.NonUniformPL
public import Papers.arxiv_2605_24939.RadialUnboundedness

import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Global Gradient-Flow Existence and Linear Convergence for Affine Features

Value sublevel coercivity and compactness, local Lipschitz continuity of `-objGrad`, global
forward existence and uniform `paramBall` trapping (`lem:main:mdp:exist_sol_gf_affine`), the
initial Fisher information nonsingularity assumption (`asp:app:mdp:initial_singularity_mdp`), and
global linear convergence of softmax policy gradient flow for full affine span features
(`thm:main:lin_cov_affine`) in `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.valueRho_ge_neg_inv_add_tau_integral_klDiv`: KL lower bound on
  `valueRho` via `one_sub_mul_le_occupancyMeasure`.
- `Papers.arxiv_2605_24939.isBounded_valueRho_sublevel_affine`,
  `Papers.arxiv_2605_24939.isCompact_valueRho_sublevel_affine`: boundedness and compactness of
  value sublevel sets under `AspAffineMaxSet`.
- `Papers.arxiv_2605_24939.locallyLipschitzOn_neg_objGrad`,
  `Papers.arxiv_2605_24939.exist_sol_gf_affine`: local Lipschitz continuity of `-objGrad` and
  global forward gradient-flow existence with uniform log-density bound
  (`lem:main:mdp:exist_sol_gf_affine`).
- `Papers.arxiv_2605_24939.AspInitAffine`: initial statewise positive definiteness of `fimAt`
  (`asp:app:mdp:initial_singularity_mdp`).
- `Papers.arxiv_2605_24939.lin_cov_affine`,
  `Papers.arxiv_2605_24939.lin_cov_affine_appendix`: global linear convergence for full affine
  span features (`thm:main:lin_cov_affine`, without concentrability via `nonUniform_PL_affine_occ`
  and with explicit `M`-concentrability matching `L1340–1351`).

## Source correspondence

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- `lem:main:mdp:exist_sol_gf_affine` (`L363–367`, `L1307–1325`): `exist_sol_gf_affine`.
- `asp:app:mdp:initial_singularity_mdp` (`L371–373`): `AspInitAffine`.
- `thm:main:lin_cov_affine` (`L375–384`, `L1327–1360`): `lin_cov_affine` and
  `lin_cov_affine_appendix`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2605_24939

/-! ### Helper Lemmas -/

section Helpers

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

private lemma measurable_toReal_klDiv_softmaxPolicy_mu (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) :
    Measurable fun s ↦ (klDiv (softmaxPolicy μ f s) μ).toReal := by
  have h_eq : (fun s ↦ (klDiv (softmaxPolicy μ f s) μ).toReal) =
      fun s ↦ ∫ a, softmaxDensity μ f s a * logSoftmaxDensity μ f (s, a) ∂μ := funext fun s ↦ by
    rw [toReal_klDiv_softmaxPolicy_mu, integral_softmaxPolicy]
    rfl
  rw [h_eq]
  have hsm : StronglyMeasurable (Function.uncurry fun s a ↦
      softmaxDensity μ f s a * logSoftmaxDensity μ f (s, a)) :=
    ((measurable_softmaxDensity μ f).mul (logSoftmaxDensity μ f).measurable).stronglyMeasurable
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right hsm).measurable

private lemma integrable_toReal_klDiv_softmaxPolicy_mu (μ : Measure A) [IsProbabilityMeasure μ]
    (f : BoundedBorelMap (S × A) ℝ) (ν : Measure S) [IsFiniteMeasure ν] :
    Integrable (fun s ↦ (klDiv (softmaxPolicy μ f s) μ).toReal) ν := by
  refine Integrable.of_bound
    (measurable_toReal_klDiv_softmaxPolicy_mu μ f).aestronglyMeasurable
    ‖logSoftmaxDensity μ f‖ (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, toReal_klDiv_softmaxPolicy_mu]
  have hint : Integrable (fun a ↦ logSoftmaxDensity μ f (s, a)) (softmaxPolicy μ f s) :=
    ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
      (logSoftmaxDensity μ f)).integrable _).congr
      (.of_forall fun a ↦ BoundedBorelMap.compL_apply _ _ _ a)
  exact (integral_mono hint (integrable_const _) fun a ↦
    (le_abs_self _).trans ((logSoftmaxDensity μ f).norm_coe_le_norm (s, a))).trans_eq (by simp)

private lemma one_sub_mul_integral_rho_le_occupancyMeasure
    (P : Kernel (S × A) S) [IsMarkovKernel P] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : Measure S) (π : Kernel S A) [IsMarkovKernel π]
    {φ : S → ℝ} (hφ_nn : ∀ s, 0 ≤ φ s)
    (hφ_rho : Integrable φ ρ) (hφ_occ : Integrable φ (occupancyMeasure P γ ρ π)) :
    (1 - γ) * ∫ s, φ s ∂ρ ≤ ∫ s, φ s ∂(occupancyMeasure P γ ρ π) := by
  have hd_le : ENNReal.ofReal (1 - γ) • ρ ≤ occupancyMeasure P γ ρ π :=
    Measure.le_iff.mpr fun E hE ↦ by
      rw [smul_apply, smul_eq_mul]
      exact one_sub_mul_le_occupancyMeasure P hγ₀ hγ₁ ρ π hE
  have hlin : ENNReal.ofReal (1 - γ) * ∫⁻ s, ENNReal.ofReal (φ s) ∂ρ ≤
      ∫⁻ s, ENNReal.ofReal (φ s) ∂(occupancyMeasure P γ ρ π) := by
    simpa only [lintegral_smul_measure, smul_eq_mul] using lintegral_mono' hd_le le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hφ_rho (.of_forall hφ_nn),
    ← ofReal_integral_eq_lintegral_ofReal hφ_occ (.of_forall hφ_nn),
    ← ENNReal.ofReal_mul (sub_pos.mpr hγ₁).le] at hlin
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rwa [ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr hγ₁).le (integral_nonneg hφ_nn)),
    ENNReal.toReal_ofReal (integral_nonneg hφ_nn)] at htr

private lemma continuous_valueRho (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) :
    Continuous fun θ : EuclideanSpace ℝ (Fin p) ↦
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) :=
  continuous_iff_continuousAt.mpr fun θ ↦
    (hasGradientAt_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ).hasFDerivAt.continuousAt

private lemma integral_minEigenvalue_fimAt_pos_of_aspInitAffine [Nonempty (Fin p)]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {θ₀ : EuclideanSpace ℝ (Fin p)}
    (h_init : ∀ s : S, (fimAt g (piTheta μ g hg hg_bdd θ₀) s).PosDef)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    0 < ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue ∂ν := by
  let φ : S → ℝ := fun s ↦ (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue
  have hφ_pos : ∀ s, 0 < φ s := fun s ↦ (h_init s).minEigenvalue_pos
  have hφ_nn : (0 : S → ℝ) ≤ φ := fun s ↦ (hφ_pos s).le
  have hφ_int : Integrable φ ν :=
    integrable_minEigenvalue_fimAt g hg hg_bdd (piTheta μ g hg hg_bdd θ₀) ν
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hφ_nn hφ_int]
  have hsupp : Function.support φ = Set.univ := by
    ext s
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hφ_pos s).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma hasDerivWithinAt_valueRho_gap_comp (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {θ₀ : EuclideanSpace ℝ (Fin p)} {θ_traj : ℝ → EuclideanSpace ℝ (Fin p)}
    (h_sol : ODE.IsGlobalForwardODESol
      (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ θ_traj)
    {s : ℝ} (hs : s ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt
      (fun t ↦ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ)
      (-‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj s)‖ ^ 2) (Set.Ici s) s := by
  have hfd := (hasGradientAt_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj s)).hasFDerivAt
  have hcomp := hfd.comp_hasDerivWithinAt s (h_sol.hasDerivWithinAt_Ici hs)
  have hval :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj s)))
        (-objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj s)) =
      -‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj s)‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  exact (hcomp.congr_deriv hval).sub_const _

end Helpers

/-! ### Value Sublevel Coercivity and Compactness -/

section CoercivityAndCompactness

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Value-function coercivity lower bound in terms of expected KL divergence under `ρ`
(`L1312–1316`). -/
theorem valueRho_ge_neg_inv_add_tau_integral_klDiv
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) :
    -(1 - γ)⁻¹ + τ * ∫ s, (klDiv (piTheta μ g hg hg_bdd θ s) μ).toReal ∂ρ ≤
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) := by
  let f := featureScore g hg hg_bdd θ
  let π := softmaxPolicy μ f
  let dθ := occupancyMeasure P γ ρ π
  have : IsProbabilityMeasure dθ := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π
  have : IsMarkovKernel (occupancyKernel P γ π) := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π
  let stepCost := policyExpectedStepCost c τ μ f
  have hval_eq : valueRho P c γ τ hγ₀ hγ₁ μ ρ f = (1 - γ)⁻¹ * ∫ s, stepCost s ∂dθ := by
    rw [valueRho_def]
    have hfun : (fun s₀ ↦ valueFun P c γ τ hγ₀ hγ₁ μ f s₀) =
        fun s₀ ↦ (1 - γ)⁻¹ * ∫ s, stepCost s ∂(occupancyKernel P γ π s₀) := funext fun s₀ ↦ by
      rw [valueFun_apply]
    rw [hfun, integral_const_mul,
      ← integral_occupancyMeasure P hγ₀ hγ₁ ρ π (stepCost.integrable dθ)]
  let klFn : S → ℝ := fun s ↦ (klDiv (π s) μ).toReal
  have hkl_nn : ∀ s, 0 ≤ klFn s := fun _ ↦ ENNReal.toReal_nonneg
  have hkl_rho : Integrable klFn ρ := integrable_toReal_klDiv_softmaxPolicy_mu μ f ρ
  have hkl_occ : Integrable klFn dθ := integrable_toReal_klDiv_softmaxPolicy_mu μ f dθ
  have hstep_ge : ∀ s, -1 + τ * klFn s ≤ stepCost s := fun s ↦ by
    rw [policyExpectedStepCost_apply]
    have hc_int : Integrable (fun a ↦ c (s, a)) (π s) :=
      ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
        c).integrable _).congr (.of_forall fun a ↦ BoundedBorelMap.compL_apply _ _ _ a)
    have hl_int : Integrable (fun a ↦ τ * logSoftmaxDensity μ f (s, a)) (π s) :=
      ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
        (τ • logSoftmaxDensity μ f)).integrable _).congr
        (.of_forall fun a ↦ by simp only [BoundedBorelMap.compL_apply, BoundedBorelMap.smul_apply,
          smul_eq_mul])
    rw [integral_add hc_int hl_int, integral_const_mul, ← toReal_klDiv_softmaxPolicy_mu μ f s]
    have hc_low : -1 ≤ ∫ a, c (s, a) ∂(π s) := by
      have h_le : ∫ _a : A, (-1 : ℝ) ∂(π s) ≤ ∫ a, c (s, a) ∂(π s) :=
        integral_mono (integrable_const _) hc_int fun a ↦ by
          have habs : |c (s, a)| ≤ 1 := by
            simpa only [Real.norm_eq_abs] using (c.norm_coe_le_norm (s, a)).trans hc
          linarith [(abs_le.mp habs).1]
      simpa using h_le
    linarith
  have hint_step_ge : -1 + τ * ∫ s, klFn s ∂dθ ≤ ∫ s, stepCost s ∂dθ := by
    have h_le := integral_mono ((integrable_const (-1 : ℝ)).add (hkl_occ.const_mul τ))
      (stepCost.integrable dθ) hstep_ge
    change ∫ s, (-1 + τ * klFn s) ∂dθ ≤ ∫ s, stepCost s ∂dθ at h_le
    rw [integral_add (integrable_const _) (hkl_occ.const_mul τ), integral_const_mul] at h_le
    simpa using h_le
  have hkl_occ_ge : (1 - γ) * ∫ s, klFn s ∂ρ ≤ ∫ s, klFn s ∂dθ :=
    one_sub_mul_integral_rho_le_occupancyMeasure P hγ₀ hγ₁ ρ π hkl_nn hkl_rho hkl_occ
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h_occ_bound : -1 + τ * ((1 - γ) * ∫ s, klFn s ∂ρ) ≤ ∫ s, stepCost s ∂dθ := by
    linarith [mul_le_mul_of_nonneg_left hkl_occ_ge hτ.le]
  have h_mul := mul_le_mul_of_nonneg_left h_occ_bound (inv_pos.mpr h1g).le
  rw [← hval_eq] at h_mul
  have h_lhs : (1 - γ)⁻¹ * (-1 + τ * ((1 - γ) * ∫ s, klFn s ∂ρ)) =
      -(1 - γ)⁻¹ + τ * ∫ s, klFn s ∂ρ := by
    field_simp [h1g.ne']
  rw [h_lhs] at h_mul
  simpa only [klFn, π, piTheta_def] using h_mul

/-- Boundedness of `valueRho` sublevel sets `{θ | V_τ^{π_θ}(ρ) ≤ M}` under `AspAffineMaxSet`
(`L1312–1316`). -/
theorem isBounded_valueRho_sublevel_affine
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspAffineMaxSet μ g) (M : ℝ) :
    Bornology.IsBounded
      {θ : EuclideanSpace ℝ (Fin p) |
        valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) ≤ M} := by
  by_contra h_unb
  have h_ex : ∀ n : ℕ, ∃ θ : EuclideanSpace ℝ (Fin p),
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) ≤ M ∧ (n : ℝ) ≤ ‖θ‖ := by
    intro n
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin p))] at h_unb
    push Not at h_unb
    obtain ⟨θ, hθ_mem, hθ_not⟩ := Set.not_subset.mp (h_unb (n : ℝ))
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hθ_not
    exact ⟨θ, hθ_mem, hθ_not.le⟩
  choose θ hθ_val hθ_norm using h_ex
  have hnorm_top : Tendsto (fun n : ℕ ↦ ‖θ n‖) atTop atTop :=
    tendsto_atTop_mono hθ_norm tendsto_natCast_atTop_atTop
  have hθ_comap : Tendsto θ atTop (Filter.comap norm Filter.atTop) :=
    Filter.tendsto_comap_iff.mpr hnorm_top
  let f : ℕ → S → ℝ≥0∞ :=
    fun n s ↦ ENNReal.ofReal (klDiv (piTheta μ g hg hg_bdd (θ n) s) μ).toReal
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    ENNReal.measurable_ofReal.comp <| by
      simpa only [piTheta_def] using
        measurable_toReal_klDiv_softmaxPolicy_mu μ (featureScore g hg hg_bdd (θ n))
  have hf_lim : ∀ s : S, Filter.liminf (fun n ↦ f n s) atTop = ⊤ := fun s ↦ by
    have h_real : Tendsto (fun n ↦ (klDiv (piTheta μ g hg hg_bdd (θ n) s) μ).toReal)
        atTop atTop :=
      (tendsto_klDiv_piTheta_affine μ g hg hg_bdd h_asp s).comp hθ_comap
    exact (ENNReal.tendsto_ofReal_nhds_top.mpr h_real).liminf_eq
  have h_fatou := MeasureTheory.lintegral_liminf_le (u := atTop) hf_meas (μ := ρ)
  have h_lhs : ∫⁻ s, Filter.liminf (fun n ↦ f n s) atTop ∂ρ = ⊤ := by
    simp_rw [hf_lim, lintegral_const, measure_univ, mul_one]
  let B : ℝ := max 0 (τ⁻¹ * (M + (1 - γ)⁻¹))
  have h_le_B : ∀ n : ℕ, ∫⁻ s, f n s ∂ρ ≤ ENNReal.ofReal B := fun n ↦ by
    have h_coerc := valueRho_ge_neg_inv_add_tau_integral_klDiv P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd
      (θ n)
    have h_int_le : ∫ s, (klDiv (piTheta μ g hg hg_bdd (θ n) s) μ).toReal ∂ρ ≤ B := by
      have h1 : τ * ∫ s, (klDiv (piTheta μ g hg hg_bdd (θ n) s) μ).toReal ∂ρ ≤
          M + (1 - γ)⁻¹ := by
        linarith [hθ_val n]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hτ).le
      rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul] at h2
      exact h2.trans (le_max_right _ _)
    have h_int_kl : Integrable (fun s ↦ (klDiv (piTheta μ g hg hg_bdd (θ n) s) μ).toReal) ρ := by
      simpa only [piTheta_def] using
        integrable_toReal_klDiv_softmaxPolicy_mu μ (featureScore g hg hg_bdd (θ n)) ρ
    have h_eq : ∫⁻ s, f n s ∂ρ =
        ENNReal.ofReal (∫ s, (klDiv (piTheta μ g hg hg_bdd (θ n) s) μ).toReal ∂ρ) :=
      (ofReal_integral_eq_lintegral_ofReal h_int_kl
        (.of_forall fun _ ↦ ENNReal.toReal_nonneg)).symm
    rw [h_eq]
    exact ENNReal.ofReal_le_ofReal h_int_le
  have h_rhs : Filter.liminf (fun n ↦ ∫⁻ s, f n s ∂ρ) atTop ≤ ENNReal.ofReal B :=
    Filter.liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun _ hb ↦
      let ⟨n, hn⟩ := hb.exists
      hn.trans (h_le_B n)
  rw [h_lhs] at h_fatou
  exact ENNReal.ofReal_ne_top (top_unique (h_fatou.trans h_rhs))

/-- Compactness of `valueRho` sublevel sets `{θ | V_τ^{π_θ}(ρ) ≤ M}` under `AspAffineMaxSet`
(`L1312–1316`). -/
theorem isCompact_valueRho_sublevel_affine
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspAffineMaxSet μ g) (M : ℝ) :
    IsCompact
      {θ : EuclideanSpace ℝ (Fin p) |
        valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) ≤ M} :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_Iic.preimage (continuous_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd))
    (isBounded_valueRho_sublevel_affine P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd h_asp M)

end CoercivityAndCompactness

/-! ### Gradient Flow Local Lipschitz Continuity and Global Existence -/

section GradientFlowExistence

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Local Lipschitz continuity of the negative gradient flow vector field `-objGrad` on
`Set.univ`. -/
theorem locallyLipschitzOn_neg_objGrad
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) :
    LocallyLipschitzOn Set.univ
      (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) := by
  intro θ₀ _
  let R : ℝ := 2 * (‖θ₀‖ + 1)
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hR_nn : 0 ≤ R := by positivity
  let L : ℝ :=
    (1 - γ)⁻¹ * (γ * (5 + τ * R) / (1 - γ) + 6) * ((1 + γ * τ * R) / (1 - γ) + τ * R) +
      2 * τ / (1 - γ)
  have hL_nn : 0 ≤ L := by positivity
  refine ⟨⟨L, hL_nn⟩, Metric.ball θ₀ 1,
    nhdsWithin_univ (a := θ₀) ▸ Metric.ball_mem_nhds θ₀ zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  have h_ball : ∀ θ ∈ Metric.ball θ₀ 1, θ ∈ paramBall μ g hg hg_bdd R := fun θ hθ ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hθ
    rw [mem_paramBall_iff]
    have hnorm : ‖θ‖ ≤ ‖θ₀‖ + 1 := by
      calc ‖θ‖ = ‖(θ - θ₀) + θ₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖θ - θ₀‖ + ‖θ₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖θ₀‖ := add_le_add hθ.le le_rfl
        _ = ‖θ₀‖ + 1 := add_comm _ _
    exact (norm_logPiThetaDensity_le μ g hg hg_bdd θ).trans
      (mul_le_mul_of_nonneg_left hnorm zero_le_two)
  rw [dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev]
  exact norm_objGrad_sub_le P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd
    (h_ball θ₁ hθ₁) (h_ball θ₂ hθ₂)

/-- **Global existence and log-density boundedness of the gradient flow** for affine features
(`lem:main:mdp:exist_sol_gf_affine`, `L363–367`, `L1307–1325`). -/
theorem exist_sol_gf_affine
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspAffineMaxSet μ g) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ θ_traj : ℝ → EuclideanSpace ℝ (Fin p),
      ODE.IsGlobalForwardODESol
        (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ θ_traj ∧
      ∃ C_τ : ℝ, 0 ≤ C_τ ∧ (∀ t ≥ 0, ‖θ_traj t‖ ≤ C_τ) ∧
        ∀ t ≥ 0, θ_traj t ∈ paramBall μ g hg hg_bdd (2 * C_τ) := by
  let V : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun θ ↦ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ)
  let V' : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
    fun θ ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
      (objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ)
  let K : Set (EuclideanSpace ℝ (Fin p)) := {θ | V θ ≤ V θ₀}
  have hK_comp : IsCompact K :=
    isCompact_valueRho_sublevel_affine P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd h_asp (V θ₀)
  have hV' : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin p))), HasFDerivAt V (V' z) z :=
    fun z _ ↦ (hasGradientAt_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd z).hasFDerivAt
  have hdiss : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin p))),
      V' z (-objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd z) ≤ 0 := fun z _ ↦ by
    dsimp only [V']
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_nonpos.mpr (sq_nonneg _)
  obtain ⟨θ_traj, h_sol, h_mem, _, _⟩ :=
    ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt isOpen_univ
      (locallyLipschitzOn_neg_objGrad P hc hγ₀ hγ₁ hτ.le μ ρ g hg hg_bdd)
      hK_comp (Set.subset_univ K) (Set.mem_univ θ₀) (fun z hz ↦ hz.2) hV' hdiss
  obtain ⟨r₀, hr₀⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin p))
  let C_τ : ℝ := max r₀ 0
  have hC_nn : 0 ≤ C_τ := le_max_right _ _
  have h_norm : ∀ t ≥ 0, ‖θ_traj t‖ ≤ C_τ := fun t ht ↦ by
    have hball : θ_traj t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) r₀ :=
      hr₀ (h_mem t ht)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    exact hball.trans (le_max_left _ _)
  have h_param : ∀ t ≥ 0, θ_traj t ∈ paramBall μ g hg hg_bdd (2 * C_τ) := fun t ht ↦ by
    rw [mem_paramBall_iff]
    exact (norm_logPiThetaDensity_le μ g hg hg_bdd (θ_traj t)).trans
      (mul_le_mul_of_nonneg_left (h_norm t ht) zero_le_two)
  exact ⟨θ_traj, h_sol, C_τ, hC_nn, h_norm, h_param⟩

end GradientFlowExistence

/-! ### Initial Singularity Assumption and Linear Convergence (Affine Features) -/

section LinearConvergenceAffine

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Initial nonsingularity assumption (`asp:app:mdp:initial_singularity_mdp`, `L371–373`):
for every state `s : S`, the Fisher information matrix `G^{π_{θ₀}}(s)` is positive definite. -/
def AspInitAffine (g : S × A → EuclideanSpace ℝ (Fin p)) (μ : Measure A)
    [IsProbabilityMeasure μ] (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ₀ : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ s : S, (fimAt g (piTheta μ g hg hg_bdd θ₀) s).PosDef

theorem aspInitAffine_def (g : S × A → EuclideanSpace ℝ (Fin p)) (μ : Measure A)
    [IsProbabilityMeasure μ] (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    AspInitAffine g μ hg hg_bdd θ₀ =
      (∀ s : S, (fimAt g (piTheta μ g hg hg_bdd θ₀) s).PosDef) := by
  rfl

theorem aspInitAffine_iff (g : S × A → EuclideanSpace ℝ (Fin p)) (μ : Measure A)
    [IsProbabilityMeasure μ] (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    AspInitAffine g μ hg hg_bdd θ₀ ↔
      ∀ s : S, (fimAt g (piTheta μ g hg hg_bdd θ₀) s).PosDef :=
  Iff.rfl

theorem AspInitAffine.posDef {g : S × A → EuclideanSpace ℝ (Fin p)} {μ : Measure A}
    [IsProbabilityMeasure μ] {hg : Measurable g} {hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1}
    {θ₀ : EuclideanSpace ℝ (Fin p)} (h : AspInitAffine g μ hg hg_bdd θ₀) (s : S) :
    (fimAt g (piTheta μ g hg hg_bdd θ₀) s).PosDef :=
  h s

private lemma lin_cov_affine_nonempty [Nonempty (Fin p)]
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    (h_asp : AspAffineMaxSet μ g)
    {θ₀ : EuclideanSpace ℝ (Fin p)} (h_init : AspInitAffine g μ hg hg_bdd θ₀)
    {θ_traj : ℝ → EuclideanSpace ℝ (Fin p)}
    (h_sol : ODE.IsGlobalForwardODESol
      (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ θ_traj) :
    ∃ C > 0,
      (∀ t ≥ 0,
        valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
          optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
          C * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj t)‖ ^ 2) ∧
      ∀ t ≥ 0,
        0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
            optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
          valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
            optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
            Real.exp (-t * C⁻¹) *
              (valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ₀) -
                optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ) := by
  obtain ⟨θ_trap, hsol_trap, C_τ, _, _, h_ball_trap⟩ :=
    exist_sol_gf_affine P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd h_asp θ₀
  have h_eqOn : Set.EqOn θ_traj θ_trap (Set.Ici 0) :=
    ODE.eqOn_Ici_of_locallyLipschitzOn
      (locallyLipschitzOn_neg_objGrad P hc hγ₀ hγ₁ hτ.le μ ρ g hg hg_bdd) h_sol hsol_trap
  let R : ℝ := max (2 * C_τ)
    ‖logSoftmaxDensity μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ)‖
  have h_ball : ∀ t ≥ 0, θ_traj t ∈ paramBall μ g hg hg_bdd R := fun t ht ↦ by
    rw [h_eqOn ht, mem_paramBall_iff]
    exact ((mem_paramBall_iff μ g hg hg_bdd (2 * C_τ) (θ_trap t)).mp (h_ball_trap t ht)).trans
      (le_max_left _ _)
  let φ₀ : S → ℝ := fun s ↦ (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue
  let I₀ : ℝ := ∫ s, φ₀ s ∂ρ
  have hI₀_pos : 0 < I₀ :=
    integral_minEigenvalue_fimAt_pos_of_aspInitAffine μ g hg hg_bdd h_init.posDef ρ
  let lamOcc : ℝ := (1 - γ) * Real.exp (-R - 2 * ‖θ₀‖) * I₀
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlamOcc_pos : 0 < lamOcc := mul_pos (mul_pos h1g (Real.exp_pos _)) hI₀_pos
  let C : ℝ := (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) * lamOcc⁻¹ ^ 2
  have hC_pos : 0 < C :=
    mul_pos (div_pos h1g (by positivity)) (sq_pos_of_pos (inv_pos.mpr hlamOcc_pos))
  have hpl_bound : ∀ t ≥ 0,
      0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
          optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
        valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
          optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
          C * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj t)‖ ^ 2 := by
    intro t ht
    let π_t := piTheta μ g hg hg_bdd (θ_traj t)
    let d_t := occupancyMeasure P γ ρ π_t
    have : IsProbabilityMeasure d_t := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π_t
    have hφ₀_occ_ge : (1 - γ) * I₀ ≤ ∫ s, φ₀ s ∂d_t :=
      one_sub_mul_integral_rho_le_occupancyMeasure P hγ₀ hγ₁ ρ π_t
        (minEigenvalue_fimAt_nonneg g hg hg_bdd (piTheta μ g hg hg_bdd θ₀))
        (integrable_minEigenvalue_fimAt g hg hg_bdd (piTheta μ g hg hg_bdd θ₀) ρ)
        (integrable_minEigenvalue_fimAt g hg hg_bdd (piTheta μ g hg hg_bdd θ₀) d_t)
    let I_t : ℝ := ∫ s, (isHermitian_fimAt g π_t s).minEigenvalue ∂d_t
    have hI_t_ge : lamOcc ≤ I_t := by
      have h1 := integral_minEigenvalue_fimAt_piTheta_ge μ g hg hg_bdd (h_ball t ht) θ₀ d_t
      have h2 := mul_le_mul_of_nonneg_left hφ₀_occ_ge (Real.exp_pos (-R - 2 * ‖θ₀‖)).le
      have h_eq : Real.exp (-R - 2 * ‖θ₀‖) * ((1 - γ) * I₀) = lamOcc := by
        dsimp only [lamOcc]; ring
      exact h_eq ▸ h2.trans h1
    have hI_t_pos : 0 < I_t := lt_of_lt_of_le hlamOcc_pos hI_t_ge
    obtain ⟨hnn, hocc⟩ :=
      nonUniform_PL_affine_occ P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hQ (h_ball t ht) hI_t_pos
    refine ⟨hnn, hocc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
    rw [plConstAffineOcc_def]
    have hinv_le : I_t⁻¹ ≤ lamOcc⁻¹ := (inv_le_inv₀ hI_t_pos hlamOcc_pos).mpr hI_t_ge
    have hsq_le : I_t⁻¹ ^ 2 ≤ lamOcc⁻¹ ^ 2 :=
      sq_le_sq' (by linarith [inv_pos.mpr hI_t_pos, hinv_le]) hinv_le
    exact mul_le_mul_of_nonneg_left hsq_le (div_nonneg h1g.le (by positivity))
  let W : ℝ → ℝ := fun t ↦
    valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
      optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ
  let W' : ℝ → ℝ := fun t ↦ -‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj t)‖ ^ 2
  have hW_cont : ContinuousOn W (Set.Ici 0) :=
    ((continuous_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd).comp_continuousOn
      h_sol.continuousOn).sub continuousOn_const
  have hW_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Set.Ici s) s := fun s hs ↦
    hasDerivWithinAt_valueRho_gap_comp P c γ τ hγ₀ hγ₁ hτ μ ρ g hg hg_bdd h_sol hs
  have hW_le : ∀ s ∈ Set.Ici (0 : ℝ), W' s ≤ -C⁻¹ * W s := fun s hs ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hpl_bound s hs).2 (inv_pos.mpr hC_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul] at hmul
    dsimp only [W', W]
    linarith
  refine ⟨C, hC_pos, fun t ht ↦ (hpl_bound t ht).2, fun t ht ↦ ⟨(hpl_bound t ht).1, ?_⟩⟩
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_le ht
  dsimp only [W] at hgron
  rw [h_sol.apply_zero, sub_zero, mul_comm (valueRho _ _ _ _ _ _ _ _ _ - _)] at hgron
  rwa [neg_mul, mul_comm C⁻¹ t, ← neg_mul] at hgron

/-- **Main Theorem: Linear convergence of softmax policy gradient flow with affine features**
(`thm:main:lin_cov_affine`, `L375–384`, `L1327–1360`). -/
theorem lin_cov_affine
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    (h_asp : AspAffineMaxSet μ g)
    {θ₀ : EuclideanSpace ℝ (Fin p)} (h_init : AspInitAffine g μ hg hg_bdd θ₀)
    {θ_traj : ℝ → EuclideanSpace ℝ (Fin p)}
    (h_sol : ODE.IsGlobalForwardODESol
      (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ θ_traj) :
    ∃ C > 0,
      (∀ t ≥ 0,
        valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
          optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
          C * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj t)‖ ^ 2) ∧
      ∀ t ≥ 0,
        0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
            optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
          valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
            optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
            Real.exp (-t * C⁻¹) *
              (valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ₀) -
                optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ) := by
  by_cases hp : p = 0
  · subst hp
    obtain ⟨θStar, hθStar, _⟩ :=
      exists_optimalParam_of_qRealizability P c γ τ hγ₀ hγ₁ hτ μ g hg hg_bdd hQ
    have hgap_zero : ∀ θ : EuclideanSpace ℝ (Fin 0),
        valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
          optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ = 0 := fun θ ↦ by
      have hfeat : featureScore g hg hg_bdd θ = -(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ := by
        ext ⟨s, a⟩
        rw [featureScore_apply, Subsingleton.elim θ θStar, hθStar.1 s a,
          BoundedBorelMap.smul_apply, smul_eq_mul]
      rw [hfeat, optimalValueRho_eq_valueRho_optimalPolicy, sub_self]
    refine ⟨1, one_pos, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [hgap_zero]
      exact mul_nonneg zero_le_one (sq_nonneg _)
    · rw [hgap_zero, hgap_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  · have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
    exact lin_cov_affine_nonempty P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hQ h_asp h_init h_sol

/-- **Appendix explicit linear convergence rate (`L1340–1351`)** under explicit
`M`-concentrability `d_ρ^{π*} ≤ M • ρ`. -/
theorem lin_cov_affine_appendix [Nonempty (Fin p)]
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    (h_asp : AspAffineMaxSet μ g)
    {θ₀ : EuclideanSpace ℝ (Fin p)} (h_init : AspInitAffine g μ hg hg_bdd θ₀)
    (hM : ∀ E, MeasurableSet E →
      occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ) E ≤ ENNReal.ofReal M * ρ E)
    {θ_traj : ℝ → EuclideanSpace ℝ (Fin p)}
    (h_sol : ODE.IsGlobalForwardODESol
      (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ θ_traj) :
    ∃ R > 0,
      ‖logSoftmaxDensity μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ)‖ ≤ R ∧
      (∀ t ≥ 0, θ_traj t ∈ paramBall μ g hg hg_bdd R) ∧
      let dStar := occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)
      let lam := Real.exp (-R - 2 * ‖θ₀‖) *
        ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue ∂dStar
      let C_θ₀ := (2 * (1 - γ) * τ * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2 * lam⁻¹ ^ 2
      0 < lam ∧ 0 < C_θ₀ ∧
        (∀ t ≥ 0,
          lam ≤ ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd (θ_traj t)) s).minEigenvalue
            ∂dStar) ∧
        (∀ t ≥ 0,
          valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
            optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
            C_θ₀ * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj t)‖ ^ 2) ∧
        ∀ t ≥ 0,
          0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
              optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
            valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
              optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
              Real.exp (-t * C_θ₀⁻¹) *
                (valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ₀) -
                  optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ) := by
  obtain ⟨θ_trap, hsol_trap, C_τ, _, _, h_ball_trap⟩ :=
    exist_sol_gf_affine P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd h_asp θ₀
  have h_eqOn : Set.EqOn θ_traj θ_trap (Set.Ici 0) :=
    ODE.eqOn_Ici_of_locallyLipschitzOn
      (locallyLipschitzOn_neg_objGrad P hc hγ₀ hγ₁ hτ.le μ ρ g hg hg_bdd) h_sol hsol_trap
  let R : ℝ := max 1 (max (2 * C_τ)
    ‖logSoftmaxDensity μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ)‖)
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hR_star : ‖logSoftmaxDensity μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ)‖ ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h_ball : ∀ t ≥ 0, θ_traj t ∈ paramBall μ g hg hg_bdd R := fun t ht ↦ by
    rw [h_eqOn ht, mem_paramBall_iff]
    exact ((mem_paramBall_iff μ g hg hg_bdd (2 * C_τ) (θ_trap t)).mp (h_ball_trap t ht)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  let dStar := occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)
  have : IsProbabilityMeasure dStar :=
    isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)
  let lam := Real.exp (-R - 2 * ‖θ₀‖) *
    ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue ∂dStar
  have hI₀_pos :
      0 < ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue ∂dStar :=
    integral_minEigenvalue_fimAt_pos_of_aspInitAffine μ g hg hg_bdd h_init.posDef dStar
  have hlam_pos : 0 < lam := mul_pos (Real.exp_pos _) hI₀_pos
  let C_θ₀ := (2 * (1 - γ) * τ * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2 * lam⁻¹ ^ 2
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1M : 1 ≤ M := one_le_of_probMeasure_le_smul hM
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one h1M
  have hC_pos : 0 < C_θ₀ := by
    have hexp_pos : 0 < Real.exp (-plLogRadius γ τ R) := Real.exp_pos _
    have hlam_inv : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
    positivity
  have hlam_ge : ∀ t ≥ 0,
      lam ≤
        ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd (θ_traj t)) s).minEigenvalue ∂dStar :=
    fun t ht ↦ integral_minEigenvalue_fimAt_piTheta_ge μ g hg hg_bdd (h_ball t ht) θ₀ dStar
  have hpl_bound : ∀ t ≥ 0,
      0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
          optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
        valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
          optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
          C_θ₀ * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj t)‖ ^ 2 := by
    intro t ht
    let I_t :=
      ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd (θ_traj t)) s).minEigenvalue ∂dStar
    have hI_t_pos : 0 < I_t := lt_of_lt_of_le hlam_pos (hlam_ge t ht)
    obtain ⟨hnn, hocc⟩ :=
      nonUniform_PL_appendix_affine P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hQ (h_ball t ht) hM hI_t_pos
    refine ⟨hnn, hocc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
    have hinv_le : I_t⁻¹ ≤ lam⁻¹ := (inv_le_inv₀ hI_t_pos hlam_pos).mpr (hlam_ge t ht)
    have hsq_le : I_t⁻¹ ^ 2 ≤ lam⁻¹ ^ 2 :=
      sq_le_sq' (by linarith [inv_pos.mpr hI_t_pos, hinv_le]) hinv_le
    exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
  let W : ℝ → ℝ := fun t ↦
    valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
      optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ
  let W' : ℝ → ℝ := fun t ↦ -‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj t)‖ ^ 2
  have hW_cont : ContinuousOn W (Set.Ici 0) :=
    ((continuous_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd).comp_continuousOn
      h_sol.continuousOn).sub continuousOn_const
  have hW_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Set.Ici s) s := fun s hs ↦
    hasDerivWithinAt_valueRho_gap_comp P c γ τ hγ₀ hγ₁ hτ μ ρ g hg hg_bdd h_sol hs
  have hW_le : ∀ s ∈ Set.Ici (0 : ℝ), W' s ≤ -C_θ₀⁻¹ * W s := fun s hs ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hpl_bound s hs).2 (inv_pos.mpr hC_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul] at hmul
    dsimp only [W', W]
    linarith
  refine ⟨R, hR_pos, hR_star, h_ball, hlam_pos, hC_pos, hlam_ge,
    fun t ht ↦ (hpl_bound t ht).2, fun t ht ↦ ⟨(hpl_bound t ht).1, ?_⟩⟩
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_le ht
  dsimp only [W] at hgron
  rw [h_sol.apply_zero, sub_zero, mul_comm (valueRho _ _ _ _ _ _ _ _ _ - _)] at hgron
  rwa [neg_mul, mul_comm C_θ₀⁻¹ t, ← neg_mul] at hgron

end LinearConvergenceAffine

end Papers.arxiv_2605_24939

end
