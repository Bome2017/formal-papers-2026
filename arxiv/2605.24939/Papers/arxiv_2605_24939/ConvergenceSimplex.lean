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

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Global Existence and Linear Convergence of Gradient Flow (Simplex Features)

Hyperplane invariance along `onesVec p`, finite-time non-blowup Grönwall estimate, compactness of
value sublevel sets on the invariant affine hyperplane, global existence and uniform log-density
bounds for gradient flow (`lem:main:mdp:exist_sol_gf_simplex`), initial singularity assumption
(`asp:app:mdp:initial_singularity_simplex`), and global linear convergence
(`thm:main:lin_cov_simplex`) for `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.nonempty_fin_of_aspSimplexMaxSet`: deduction of `Nonempty (Fin p)`
  from `AspSimplexMaxSet` and probability measures `μ`, `ρ`.
- `Papers.arxiv_2605_24939.inner_objGrad_onesVec_eq_zero`,
  `Papers.arxiv_2605_24939.inner_traj_onesVec_eq`: orthogonality of `objGrad` to `onesVec p`
  and hyperplane invariance along local forward ODE trajectories.
- `Papers.arxiv_2605_24939.norm_sq_deriv_le_affine_growth_gf`,
  `Papers.arxiv_2605_24939.norm_sq_gronwall_bound_gf`: quadratic-norm differential inequality
  and finite-time Grönwall non-blowup bound along gradient flow (`L1471–1494`).
- `Papers.arxiv_2605_24939.isBounded_valueRho_sublevel_simplex`,
  `Papers.arxiv_2605_24939.isCompact_valueRho_sublevel_simplex`: boundedness and compactness of
  value sublevel sets intersected with the invariant hyperplane `{θ | ⟪θ, onesVec p⟫ = c₀}`.
- `Papers.arxiv_2605_24939.locallyLipschitzOn_neg_objGrad_simplex`,
  `Papers.arxiv_2605_24939.exist_sol_gf_simplex`: local Lipschitz continuity of `-objGrad`,
  global forward gradient-flow existence, and uniform parameter/log-density bounds
  (`lem:main:mdp:exist_sol_gf_simplex`).
- `Papers.arxiv_2605_24939.AspInitSimplex`: initial uncentered feature covariance
  positive-definiteness assumption (`asp:app:mdp:initial_singularity_simplex`).
- `Papers.arxiv_2605_24939.lin_cov_simplex`,
  `Papers.arxiv_2605_24939.lin_cov_simplex_appendix`: global linear convergence of entropy-
  regularized policy gradient flow (`thm:main:lin_cov_simplex`, `L455–464`, `L1534–1546`).

## Source correspondence

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- `lem:main:mdp:exist_sol_gf_simplex` (`L443–447`, `L1444–1518`).
- `asp:app:mdp:initial_singularity_simplex` (`L451–453`).
- `thm:main:lin_cov_simplex` (`L455–464`, `L1520–1555`).

## Formalization Notes

None beyond standard Lean conventions; formalized under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2605_24939

/-! ### Dimension Nonemptiness and Integration Helpers -/

section Helpers

/-- Under `AspSimplexMaxSet` and probability measures `μ` and `ρ`, the feature dimension `p`
is positive (`Nonempty (Fin p)`). -/
theorem nonempty_fin_of_aspSimplexMaxSet {S A : Type*} {p : ℕ}
    [TopologicalSpace A] [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (h_asp : AspSimplexMaxSet μ g) :
    Nonempty (Fin p) := by
  have hS : Nonempty S := by
    by_contra h
    have h0 : ρ Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty]
    exact zero_ne_one (h0.symm.trans measure_univ)
  have hA : Nonempty A := by
    by_contra h
    have h0 : μ Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty]
    exact zero_ne_one (h0.symm.trans measure_univ)
  obtain ⟨s₀⟩ := hS
  obtain ⟨a₀⟩ := hA
  have hsum := h_asp.sum_eq_one s₀ a₀
  by_contra hp
  have h0 : p = 0 := by
    by_contra hp0
    exact hp ⟨⟨0, Nat.pos_of_ne_zero hp0⟩⟩
  subst h0
  simp at hsum

private lemma inner_integral_right_eq_simplex {α : Type*} [MeasurableSpace α] {p : ℕ}
    {m : Measure α} {f : α → EuclideanSpace ℝ (Fin p)} (hf : Integrable f m)
    (v : EuclideanSpace ℝ (Fin p)) :
    ⟪v, ∫ x, f x ∂m⟫_ℝ = ∫ x, ⟪v, f x⟫_ℝ ∂m := by
  change (innerSL ℝ v) (∫ x, f x ∂m) = ∫ x, (innerSL ℝ v) (f x) ∂m
  exact ((innerSL ℝ v).integral_comp_comm hf).symm

private lemma norm_integral_le_of_prob_simplex {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : Measure α} [IsProbabilityMeasure m]
    {f : α → E} (hf : Integrable f m) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂m‖ ≤ C :=
  (norm_integral_le_integral_norm _).trans
    ((integral_mono hf.norm (integrable_const C) hC).trans_eq (by simp))

private lemma abs_integral_le_of_prob_simplex {α : Type*} [MeasurableSpace α]
    {m : Measure α} [IsProbabilityMeasure m] {f : α → ℝ} (hf : Integrable f m) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂m| ≤ C := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_prob_simplex hf (fun x ↦ by
    simpa only [Real.norm_eq_abs] using hC x)

private lemma measurable_integral_smul_cf_simplex {S A : Type*} {p : ℕ}
    [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) {u : S × A → ℝ} (hu : Measurable u) :
    Measurable (fun s ↦
      ∫ a, u (s, a) • centeredFeature g (piTheta μ g hg hg_bdd θ) s a
        ∂(piTheta μ g hg hg_bdd θ s)) := by
  have heq : (fun s ↦ ∫ a, u (s, a) • centeredFeature g (piTheta μ g hg hg_bdd θ) s a
        ∂(piTheta μ g hg hg_bdd θ s)) =
      fun s ↦ ∫ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a •
        (u (s, a) • centeredFeature g (piTheta μ g hg hg_bdd θ) s a) ∂μ := by
    funext s; rw [piTheta_def, integral_softmaxPolicy]
  rw [heq]
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right
    ((measurable_softmaxDensity μ (featureScore g hg hg_bdd θ)).smul
      (hu.smul (measurable_centeredFeature_piTheta μ g hg hg_bdd θ))).stronglyMeasurable
    ).measurable

private lemma integrable_smul_cf_at_simplex {S A : Type*} {p : ℕ}
    [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) (s : S) {u : S × A → ℝ} (hu : Measurable u)
    {M : ℝ} (hu_bdd : ∀ a, |u (s, a)| ≤ M) :
    Integrable (fun a ↦ u (s, a) • centeredFeature g (piTheta μ g hg hg_bdd θ) s a)
      (piTheta μ g hg hg_bdd θ s) :=
  Integrable.of_bound
    ((hu.comp (measurable_const.prodMk measurable_id)).smul
      (measurable_centeredFeature_at g hg (piTheta μ g hg hg_bdd θ) s)).aestronglyMeasurable
    (2 * M) (.of_forall fun a ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm 2 M]
      exact mul_le_mul (hu_bdd a) (norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
        (norm_nonneg _) (le_trans (abs_nonneg _) (hu_bdd a)))

private lemma norm_integral_smul_cf_le_simplex {S A : Type*} {p : ℕ}
    [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) (s : S) {u : S × A → ℝ} (hu : Measurable u)
    {M : ℝ} (hM : 0 ≤ M) (hu_bdd : ∀ a, |u (s, a)| ≤ M) :
    ‖∫ a, u (s, a) • centeredFeature g (piTheta μ g hg hg_bdd θ) s a
      ∂(piTheta μ g hg hg_bdd θ s)‖ ≤ M := by
  let πθ := piTheta μ g hg hg_bdd θ
  have hint_vec := integrable_smul_cf_at_simplex μ g hg hg_bdd θ s hu hu_bdd
  have hcf_meas := measurable_centeredFeature_at g hg πθ s
  have hint_cf : Integrable (fun a ↦ ‖centeredFeature g πθ s a‖) (πθ s) :=
    Integrable.of_bound hcf_meas.norm.aestronglyMeasurable 2 (.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
  calc ‖∫ a, u (s, a) • centeredFeature g πθ s a ∂(πθ s)‖
      ≤ ∫ a, ‖u (s, a) • centeredFeature g πθ s a‖ ∂(πθ s) := norm_integral_le_integral_norm _
    _ ≤ ∫ a, M * ‖centeredFeature g πθ s a‖ ∂(πθ s) :=
        integral_mono hint_vec.norm (hint_cf.const_mul M) fun a ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hu_bdd a) (norm_nonneg _)
    _ = M * ∫ a, ‖centeredFeature g πθ s a‖ ∂(πθ s) := integral_const_mul _ _
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left
        (integral_norm_centeredFeature_le_one g hg hg_bdd πθ s) hM
    _ = M := mul_one M

private lemma mul_integral_le_of_smul_le {S : Type*} [MeasurableSpace S]
    {ν₁ ν₂ : Measure S} {φ : S → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ENNReal.ofReal C • ν₁ ≤ ν₂) (hφ_nn : ∀ s, 0 ≤ φ s)
    (hφ₁ : Integrable φ ν₁) (hφ₂ : Integrable φ ν₂) :
    C * ∫ s, φ s ∂ν₁ ≤ ∫ s, φ s ∂ν₂ := by
  have hlin : ENNReal.ofReal C * ∫⁻ s, ENNReal.ofReal (φ s) ∂ν₁ ≤
      ∫⁻ s, ENNReal.ofReal (φ s) ∂ν₂ := by
    simpa only [lintegral_smul_measure, smul_eq_mul] using lintegral_mono' hle le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hφ₁ (.of_forall hφ_nn),
    ← ofReal_integral_eq_lintegral_ofReal hφ₂ (.of_forall hφ_nn),
    ← ENNReal.ofReal_mul hC] at hlin
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rwa [ENNReal.toReal_ofReal (mul_nonneg hC (integral_nonneg hφ_nn)),
    ENNReal.toReal_ofReal (integral_nonneg hφ_nn)] at htr

private lemma integral_le_mul_of_le_smul {S : Type*} [MeasurableSpace S]
    {ν₁ ν₂ : Measure S} {φ : S → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ν₁ ≤ ENNReal.ofReal C • ν₂) (hφ_nn : ∀ s, 0 ≤ φ s)
    (hφ₁ : Integrable φ ν₁) (hφ₂ : Integrable φ ν₂) :
    ∫ s, φ s ∂ν₁ ≤ C * ∫ s, φ s ∂ν₂ := by
  have hlin : ∫⁻ s, ENNReal.ofReal (φ s) ∂ν₁ ≤
      ENNReal.ofReal C * ∫⁻ s, ENNReal.ofReal (φ s) ∂ν₂ := by
    simpa only [lintegral_smul_measure, smul_eq_mul] using lintegral_mono' hle le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hφ₁ (.of_forall hφ_nn),
    ← ofReal_integral_eq_lintegral_ofReal hφ₂ (.of_forall hφ_nn),
    ← ENNReal.ofReal_mul hC] at hlin
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rwa [ENNReal.toReal_ofReal (integral_nonneg hφ_nn),
    ENNReal.toReal_ofReal (mul_nonneg hC (integral_nonneg hφ_nn))] at htr

end Helpers

/-! ### Hyperplane Invariance and Finite-Time Grönwall Bound -/

section HyperplaneAndGrowth

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- In the simplex setting `∀ s a, ∑ i, g (s, a) i = 1`, the policy gradient is orthogonal to
`onesVec p` everywhere (`L1496–1500`). -/
theorem inner_objGrad_onesVec_eq_zero (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1) (θ : EuclideanSpace ℝ (Fin p)) :
    ⟪objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ, onesVec p⟫_ℝ = 0 := by
  let πθ := piTheta μ g hg hg_bdd θ
  let dθ := occupancyMeasure P γ ρ πθ
  have : IsProbabilityMeasure dθ := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πθ
  let Qθ := qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)
  let ℓθ := logPiThetaDensity μ g hg hg_bdd θ
  let M : ℝ := ‖Qθ‖ + |τ| * ‖ℓθ‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hu_meas : Measurable (fun sa : S × A ↦ Qθ sa + τ * ℓθ sa) :=
    Qθ.measurable.add (ℓθ.measurable.const_mul τ)
  have hu_bdd : ∀ s a, |Qθ (s, a) + τ * ℓθ (s, a)| ≤ M := fun s a ↦
    (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact add_le_add (Qθ.norm_coe_le_norm (s, a))
        (mul_le_mul_of_nonneg_left (ℓθ.norm_coe_le_norm (s, a)) (abs_nonneg _)))
  let F : S → EuclideanSpace ℝ (Fin p) := fun s ↦
    ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) • centeredFeature g πθ s a ∂(πθ s)
  have hF_int : Integrable F dθ :=
    Integrable.of_bound
      (measurable_integral_smul_cf_simplex μ g hg hg_bdd θ hu_meas).aestronglyMeasurable M
      (.of_forall fun s ↦ norm_integral_smul_cf_le_simplex μ g hg hg_bdd θ s hu_meas hM
        (hu_bdd s))
  rw [objGrad_def, real_inner_comm, inner_smul_right,
    inner_integral_right_eq_simplex hF_int (onesVec p)]
  have hpt : ∀ s, ⟪onesVec p, F s⟫_ℝ = 0 := fun s ↦ by
    have hint_s := integrable_smul_cf_at_simplex μ g hg hg_bdd θ s hu_meas (hu_bdd s)
    dsimp only [F]
    rw [inner_integral_right_eq_simplex hint_s (onesVec p)]
    have hzero : (fun a ↦ ⟪onesVec p,
        (Qθ (s, a) + τ * ℓθ (s, a)) • centeredFeature g πθ s a⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
      ext a
      have hcf : ⟪onesVec p, centeredFeature g πθ s a⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact inner_centeredFeature_onesVec g hg hg_bdd πθ s (hg_sum s) a
      rw [inner_smul_right, hcf, mul_zero]
    rw [hzero, integral_zero]
  simp_rw [hpt, integral_zero, mul_zero]

/-- Along any local forward solution of gradient flow on `[0, T]`, the inner product
`t ↦ ⟪x t, onesVec p⟫_ℝ` is constant (`L1496–1501`). -/
theorem inner_traj_onesVec_eq (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1)
    {θ₀ : EuclideanSpace ℝ (Fin p)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin p)}
    (hx : ODE.IsLocalForwardODESol
      (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ T x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ⟪x t, onesVec p⟫_ℝ = ⟪θ₀, onesVec p⟫_ℝ := by
  let φ : ℝ → ℝ := fun u ↦ ⟪x u, onesVec p⟫_ℝ
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    (continuous_id.inner continuous_const).comp_continuousOn hx.continuousOn
  have hφ_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt φ 0 (Set.Ici s) s := fun s hs ↦ by
    have hc := (innerSL ℝ (onesVec p)).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs)
    have hval : (innerSL ℝ (onesVec p))
        (-objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (x s)) = 0 := by
      rw [innerSL_apply_apply, real_inner_comm, inner_neg_left,
        inner_objGrad_onesVec_eq_zero P c hγ₀ hγ₁ μ ρ g hg hg_bdd hg_sum (x s), neg_zero]
    have heq : (innerSL ℝ (onesVec p)) ∘ x = φ := by
      ext u; simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm, φ]
    rwa [heq, hval] at hc
  have hup := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := φ) (V' := fun _ ↦ 0)
    (lam := 0) hφ_cont hφ_deriv (fun _ _ ↦ by simp) ht
  have hlo := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := -φ) (V' := fun _ ↦ 0)
    (lam := 0) hφ_cont.neg (fun s hs ↦ ((hφ_deriv s hs).neg).congr_deriv neg_zero)
    (fun _ _ ↦ by simp) ht
  simp only [Pi.neg_apply, zero_mul, neg_zero, Real.exp_zero, mul_one] at hup hlo
  have hφ0 : φ 0 = ⟪θ₀, onesVec p⟫_ℝ := by simp only [φ, hx.apply_zero]
  linarith

private lemma neg_two_mul_inner_objGrad_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) :
    -2 * ⟪θ, objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ⟫_ℝ ≤
      ((1 - γ)⁻¹ + 8 * γ ^ 2 * τ ^ 2 * (1 - γ)⁻¹ ^ 3) * ‖θ‖ ^ 2 + 2 * (1 - γ)⁻¹ ^ 3 := by
  let πθ := piTheta μ g hg hg_bdd θ
  let dθ := occupancyMeasure P γ ρ πθ
  have : IsProbabilityMeasure dθ := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πθ
  let Qθ := qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)
  let ℓθ := logPiThetaDensity μ g hg hg_bdd θ
  let cf := centeredFeature g πθ
  let B : ℝ := (1 - γ)⁻¹ * (1 + 2 * γ * τ * ‖θ‖)
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr h1g.le
  have hB_nn : 0 ≤ B := mul_nonneg hinv_nn (by positivity)
  have hQ_bdd : ∀ s a, |Qθ (s, a)| ≤ B := fun s a ↦ by
    have hlog_le : ‖logSoftmaxDensity μ (featureScore g hg hg_bdd θ)‖ ≤ 2 * ‖θ‖ := by
      rw [← logPiThetaDensity_def]
      exact norm_logPiThetaDensity_le μ g hg hg_bdd θ
    calc |Qθ (s, a)| ≤ (1 - γ)⁻¹ *
          (1 + γ * τ * ‖logSoftmaxDensity μ (featureScore g hg hg_bdd θ)‖) :=
          abs_qValueFun_le P hc hγ₀ hγ₁ hτ μ (featureScore g hg hg_bdd θ) s a
      _ ≤ (1 - γ)⁻¹ * (1 + γ * τ * (2 * ‖θ‖)) := by gcongr
      _ = B := by dsimp only [B]; ring
  have hℓ_bdd : ∀ s a, |τ * ℓθ (s, a)| ≤ τ * (2 * ‖θ‖) := fun s a ↦ by
    rw [abs_mul, abs_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left
      ((ℓθ.norm_coe_le_norm (s, a)).trans (norm_logPiThetaDensity_le μ g hg hg_bdd θ)) hτ
  let F_Q : S → EuclideanSpace ℝ (Fin p) := fun s ↦ ∫ a, Qθ (s, a) • cf s a ∂(πθ s)
  let F_ℓ : S → EuclideanSpace ℝ (Fin p) := fun s ↦ ∫ a, (τ * ℓθ (s, a)) • cf s a ∂(πθ s)
  have hFQ_int : Integrable F_Q dθ :=
    Integrable.of_bound
      (measurable_integral_smul_cf_simplex μ g hg hg_bdd θ Qθ.measurable).aestronglyMeasurable
      B (.of_forall fun s ↦ norm_integral_smul_cf_le_simplex μ g hg hg_bdd θ s
        Qθ.measurable hB_nn (hQ_bdd s))
  have hFℓ_int : Integrable F_ℓ dθ :=
    Integrable.of_bound
      (measurable_integral_smul_cf_simplex μ g hg hg_bdd θ
        (ℓθ.measurable.const_mul τ)).aestronglyMeasurable
      (τ * (2 * ‖θ‖)) (.of_forall fun s ↦ norm_integral_smul_cf_le_simplex μ g hg hg_bdd θ s
        (ℓθ.measurable.const_mul τ) (by positivity) (hℓ_bdd s))
  have hgrad_split : objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ =
      (1 - γ)⁻¹ • (∫ s, F_Q s ∂dθ + ∫ s, F_ℓ s ∂dθ) := by
    rw [objGrad_def, ← integral_add hFQ_int hFℓ_int]
    congr 1
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only [F_Q, F_ℓ, Pi.add_apply]
    have h1 := integrable_smul_cf_at_simplex μ g hg hg_bdd θ s Qθ.measurable (hQ_bdd s)
    have h2 := integrable_smul_cf_at_simplex μ g hg hg_bdd θ s
      (ℓθ.measurable.const_mul τ) (hℓ_bdd s)
    rw [← integral_add h1 h2]
    exact integral_congr_ae (.of_forall fun a ↦ by dsimp only; rw [add_smul])
  have hFℓ_nonneg : 0 ≤ ⟪θ, ∫ s, F_ℓ s ∂dθ⟫_ℝ := by
    rw [inner_integral_right_eq_simplex hFℓ_int θ]
    refine integral_nonneg fun s ↦ ?_
    let c_s : ℝ := ⟪θ, meanFeature g πθ s⟫_ℝ -
      Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ) s)
    have hℓa : ∀ a, ℓθ (s, a) = ⟪θ, cf s a⟫_ℝ + c_s := fun a ↦ by
      dsimp only [ℓθ, cf, c_s]
      rw [logPiThetaDensity_apply, centeredFeature_def, inner_sub_right]
      ring
    have hint_s := integrable_smul_cf_at_simplex μ g hg hg_bdd θ s
      (ℓθ.measurable.const_mul τ) (hℓ_bdd s)
    have hcf_int : Integrable (fun a ↦ cf s a) (πθ s) :=
      Integrable.of_bound (measurable_centeredFeature_at g hg πθ s).aestronglyMeasurable 2
        (.of_forall fun a ↦ norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
    have hconst_int : Integrable (fun a ↦ (τ * c_s) • cf s a) (πθ s) := hcf_int.smul (τ * c_s)
    have hsq_int : Integrable (fun a ↦ (τ * ⟪θ, cf s a⟫_ℝ) • cf s a) (πθ s) :=
      (hint_s.sub hconst_int).congr (.of_forall fun a ↦ by
        change (τ * ℓθ (s, a)) • cf s a - (τ * c_s) • cf s a = (τ * ⟪θ, cf s a⟫_ℝ) • cf s a
        rw [hℓa a, mul_add, add_smul, add_sub_cancel_right])
    have hB_eq : F_ℓ s = ∫ a, (τ * ⟪θ, cf s a⟫_ℝ) • cf s a ∂(πθ s) := by
      have hc0 : ∫ a, (τ * c_s) • cf s a ∂(πθ s) = 0 := by
        rw [integral_smul, integral_centeredFeature g hg hg_bdd πθ s, smul_zero]
      dsimp only [F_ℓ]
      rw [← add_zero (∫ a, (τ * ⟪θ, cf s a⟫_ℝ) • cf s a ∂(πθ s)), ← hc0,
        ← integral_add hsq_int hconst_int]
      exact integral_congr_ae (.of_forall fun a ↦ by
        dsimp only
        rw [hℓa a, mul_add, add_smul])
    rw [hB_eq, inner_integral_right_eq_simplex hsq_int θ]
    refine integral_nonneg fun a ↦ ?_
    rw [inner_smul_right, mul_assoc, ← sq]
    exact mul_nonneg hτ (sq_nonneg _)
  have hFQ_norm : ‖∫ s, F_Q s ∂dθ‖ ≤ B :=
    norm_integral_le_of_prob_simplex hFQ_int fun s ↦
      norm_integral_smul_cf_le_simplex μ g hg hg_bdd θ s Qθ.measurable hB_nn (hQ_bdd s)
  have hinner_Q : -⟪θ, ∫ s, F_Q s ∂dθ⟫_ℝ ≤ ‖θ‖ * B :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hFQ_norm (norm_nonneg _)))
  have hstep1 : -2 * ⟪θ, objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ⟫_ℝ ≤
      (1 - γ)⁻¹ * (2 * ‖θ‖ * B) := by
    rw [hgrad_split, inner_smul_right, inner_add_right]
    have hmul : -2 * ((1 - γ)⁻¹ * ⟪θ, ∫ s, F_Q s ∂dθ⟫_ℝ) ≤ (1 - γ)⁻¹ * (2 * (‖θ‖ * B)) := by
      linarith [mul_le_mul_of_nonneg_left hinner_Q (mul_nonneg zero_le_two hinv_nn)]
    linarith [mul_le_mul_of_nonneg_left hFℓ_nonneg hinv_nn]
  have hyoung : 2 * ‖θ‖ * B ≤ ‖θ‖ ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (‖θ‖ - B)]
  have hB_sq : B ^ 2 ≤ 2 * (1 - γ)⁻¹ ^ 2 + 8 * γ ^ 2 * τ ^ 2 * (1 - γ)⁻¹ ^ 2 * ‖θ‖ ^ 2 := by
    have hadd_sq : (1 + 2 * γ * τ * ‖θ‖) ^ 2 ≤ 2 * (1 + (2 * γ * τ * ‖θ‖) ^ 2) := by
      nlinarith [sq_nonneg (1 - 2 * γ * τ * ‖θ‖)]
    calc B ^ 2 = (1 - γ)⁻¹ ^ 2 * (1 + 2 * γ * τ * ‖θ‖) ^ 2 := by dsimp only [B]; ring
      _ ≤ (1 - γ)⁻¹ ^ 2 * (2 * (1 + (2 * γ * τ * ‖θ‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left hadd_sq (sq_nonneg _)
      _ = 2 * (1 - γ)⁻¹ ^ 2 + 8 * γ ^ 2 * τ ^ 2 * (1 - γ)⁻¹ ^ 2 * ‖θ‖ ^ 2 := by ring
  calc -2 * ⟪θ, objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ⟫_ℝ
      ≤ (1 - γ)⁻¹ * (2 * ‖θ‖ * B) := hstep1
    _ ≤ (1 - γ)⁻¹ * (‖θ‖ ^ 2 + B ^ 2) := mul_le_mul_of_nonneg_left hyoung hinv_nn
    _ ≤ (1 - γ)⁻¹ * (‖θ‖ ^ 2 +
          (2 * (1 - γ)⁻¹ ^ 2 + 8 * γ ^ 2 * τ ^ 2 * (1 - γ)⁻¹ ^ 2 * ‖θ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hB_sq) hinv_nn
    _ = ((1 - γ)⁻¹ + 8 * γ ^ 2 * τ ^ 2 * (1 - γ)⁻¹ ^ 3) * ‖θ‖ ^ 2 + 2 * (1 - γ)⁻¹ ^ 3 := by
        ring

/-- Differential inequality `(d/dt) ‖x t‖^2 ≤ C₁ ‖x t‖^2 + C₂` along any local forward
gradient-flow solution on `[0, T]` (`L1471–1485`). -/
theorem norm_sq_deriv_le_affine_growth_gf (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {θ₀ : EuclideanSpace ℝ (Fin p)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin p)}
    (hx : ODE.IsLocalForwardODESol
      (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ T x)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (fun u ↦ ‖x u‖ ^ 2)
        (-2 * ⟪x t, objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (x t)⟫_ℝ) (Set.Ici t) t ∧
      -2 * ⟪x t, objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (x t)⟫_ℝ ≤
        ((1 - γ)⁻¹ + 8 * γ ^ 2 * τ ^ 2 * (1 - γ)⁻¹ ^ 3) * ‖x t‖ ^ 2 + 2 * (1 - γ)⁻¹ ^ 3 := by
  refine ⟨?_, neg_two_mul_inner_objGrad_le P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd (x t)⟩
  exact (ODE.hasDerivWithinAt_norm_sq (hx.hasDerivWithinAt_Ici ht)).congr_deriv
    (by rw [inner_neg_right]; ring)

/-- Explicit finite-time Grönwall non-blowup bound along any local forward gradient-flow solution
on `[0, T]` (`L1486–1494`). -/
theorem norm_sq_gronwall_bound_gf (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {θ₀ : EuclideanSpace ℝ (Fin p)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin p)}
    (hx : ODE.IsLocalForwardODESol
      (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ T x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let C₁ : ℝ := (1 - γ)⁻¹ + 8 * γ ^ 2 * τ ^ 2 * (1 - γ)⁻¹ ^ 3
    let C₂ : ℝ := 2 * (1 - γ)⁻¹ ^ 3
    ‖x t‖ ^ 2 ≤ Real.exp (C₁ * t) * ‖θ₀‖ ^ 2 + (C₂ / C₁) * (Real.exp (C₁ * t) - 1) ∧
      ‖x t‖ ≤ Real.sqrt (Real.exp (C₁ * t) * ‖θ₀‖ ^ 2 + (C₂ / C₁) * (Real.exp (C₁ * t) - 1)) := by
  let C₁ : ℝ := (1 - γ)⁻¹ + 8 * γ ^ 2 * τ ^ 2 * (1 - γ)⁻¹ ^ 3
  let C₂ : ℝ := 2 * (1 - γ)⁻¹ ^ 3
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hC₁ : 0 < C₁ := add_pos_of_pos_of_nonneg (inv_pos.mpr h1g) (by positivity)
  let V : ℝ → ℝ := fun u ↦ ‖x u‖ ^ 2 + C₂ / C₁
  let V' : ℝ → ℝ := fun u ↦ -2 * ⟪x u, objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (x u)⟫_ℝ
  have hV_cont : ContinuousOn V (Set.Icc 0 T) :=
    (hx.continuousOn.norm.pow 2).add continuousOn_const
  have hVd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    (norm_sq_deriv_le_affine_growth_gf P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hx hs).1.add_const _
  have hle : ∀ s ∈ Set.Ico 0 T, V' s ≤ -(-C₁) * V s := fun s hs ↦ by
    have hgr := (norm_sq_deriv_le_affine_growth_gf P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hx hs).2
    have hmul : C₁ * (C₂ / C₁) = C₂ := mul_div_cancel₀ C₂ hC₁.ne'
    dsimp only [V, V']
    linarith [show -(-C₁) * (‖x s‖ ^ 2 + C₂ / C₁) = C₁ * ‖x s‖ ^ 2 + C₁ * (C₂ / C₁) by ring]
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hVd hle ht
  simp only [V, hx.apply_zero, sub_zero, neg_mul, neg_neg] at hcomp
  have hsq_le : ‖x t‖ ^ 2 ≤ Real.exp (C₁ * t) * ‖θ₀‖ ^ 2 + (C₂ / C₁) * (Real.exp (C₁ * t) - 1) := by
    linarith
  exact ⟨hsq_le, Real.le_sqrt_of_sq_le hsq_le⟩

end HyperplaneAndGrowth

/-! ### Sublevel Compactness on the Invariant Hyperplane -/

section SublevelCompactness

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

private lemma measurable_toReal_klDiv_softmaxPolicy_simplex
    (μ : Measure A) [IsProbabilityMeasure μ] (f : BoundedBorelMap (S × A) ℝ) :
    Measurable (fun s ↦ (klDiv (softmaxPolicy μ f s) μ).toReal) := by
  have heq : (fun s ↦ (klDiv (softmaxPolicy μ f s) μ).toReal) =
      fun s ↦ ∫ a, softmaxDensity μ f s a * logSoftmaxDensity μ f (s, a) ∂μ := funext fun s ↦ by
    rw [toReal_klDiv_softmaxPolicy_mu, integral_softmaxPolicy]; rfl
  rw [heq]
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right
    ((measurable_softmaxDensity μ f).mul (logSoftmaxDensity μ f).measurable
      ).stronglyMeasurable).measurable

private lemma integrable_toReal_klDiv_softmaxPolicy_simplex
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure S) [IsProbabilityMeasure ν]
    (f : BoundedBorelMap (S × A) ℝ) :
    Integrable (fun s ↦ (klDiv (softmaxPolicy μ f s) μ).toReal) ν :=
  Integrable.of_bound (measurable_toReal_klDiv_softmaxPolicy_simplex μ f).aestronglyMeasurable
    ‖logSoftmaxDensity μ f‖ (.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, toReal_klDiv_softmaxPolicy_mu]
      refine abs_integral_le_of_prob_simplex ?_ fun a ↦
        (logSoftmaxDensity μ f).norm_coe_le_norm (s, a)
      exact ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
        (logSoftmaxDensity μ f)).integrable (softmaxPolicy μ f s)).congr
        (.of_forall fun a ↦ by simp))

private lemma valueRho_ge_neg_inv_add_tau_integral_klDiv_simplex (P : Kernel (S × A) S)
    [IsMarkovKernel P] {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (f : BoundedBorelMap (S × A) ℝ) :
    -(1 - γ)⁻¹ + τ * ∫ s, (klDiv (softmaxPolicy μ f s) μ).toReal ∂ρ ≤
      valueRho P c γ τ hγ₀ hγ₁ μ ρ f := by
  let π := softmaxPolicy μ f
  let dρ := occupancyMeasure P γ ρ π
  have : IsProbabilityMeasure dρ := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr h1g.le
  have hkl_int_ρ := integrable_toReal_klDiv_softmaxPolicy_simplex μ ρ f
  have hkl_int_dρ := integrable_toReal_klDiv_softmaxPolicy_simplex μ dρ f
  have hval_eq : valueRho P c γ τ hγ₀ hγ₁ μ ρ f =
      (1 - γ)⁻¹ * ∫ s, policyExpectedStepCost c τ μ f s ∂dρ := by
    rw [valueRho_def,
      integral_congr_ae (.of_forall fun s₀ ↦ valueFun_apply P c γ τ hγ₀ hγ₁ μ f s₀),
      integral_const_mul,
      ← integral_occupancyMeasure P hγ₀ hγ₁ ρ π ((policyExpectedStepCost c τ μ f).integrable _)]
  have hstep_ge : ∀ s, -1 + τ * (klDiv (π s) μ).toReal ≤ policyExpectedStepCost c τ μ f s := by
    intro s
    rw [policyExpectedStepCost_apply, toReal_klDiv_softmaxPolicy_mu]
    have hc_int : Integrable (fun a ↦ c (s, a)) (π s) :=
      ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id) c
        ).integrable (π s)).congr (.of_forall fun a ↦ by simp)
    have hl_int : Integrable (fun a ↦ τ * logSoftmaxDensity μ f (s, a)) (π s) :=
      ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
        (τ • logSoftmaxDensity μ f)).integrable (π s)).congr (.of_forall fun a ↦ by
          simp [smul_eq_mul])
    rw [integral_add hc_int hl_int, integral_const_mul]
    have hc_ge : -1 ≤ ∫ a, c (s, a) ∂(π s) := by
      rw [← show ∫ _a : A, (-1 : ℝ) ∂(π s) = -1 by simp]
      exact integral_mono (integrable_const _) hc_int fun a ↦
        neg_le_of_abs_le ((c.norm_coe_le_norm (s, a)).trans hc)
    linarith
  have hdρ_ge : ENNReal.ofReal (1 - γ) • ρ ≤ dρ := Measure.le_iff.mpr fun E hE ↦ by
    rw [smul_apply, smul_eq_mul]; exact one_sub_mul_le_occupancyMeasure P hγ₀ hγ₁ ρ π hE
  have hkl_occ : (1 - γ) * ∫ s, (klDiv (π s) μ).toReal ∂ρ ≤
      ∫ s, (klDiv (π s) μ).toReal ∂dρ :=
    mul_integral_le_of_smul_le h1g.le hdρ_ge (fun _ ↦ ENNReal.toReal_nonneg) hkl_int_ρ hkl_int_dρ
  have hstep_int : -1 + τ * ∫ s, (klDiv (π s) μ).toReal ∂dρ ≤
      ∫ s, policyExpectedStepCost c τ μ f s ∂dρ := by
    have hint := integral_mono ((integrable_const (-1 : ℝ)).add (hkl_int_dρ.const_mul τ))
      ((policyExpectedStepCost c τ μ f).integrable dρ) fun s ↦ hstep_ge s
    change ∫ s, (-1 + τ * (klDiv (π s) μ).toReal) ∂dρ ≤ _ at hint
    rwa [integral_add (integrable_const _) (hkl_int_dρ.const_mul τ), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint
  calc -(1 - γ)⁻¹ + τ * ∫ s, (klDiv (π s) μ).toReal ∂ρ
      = (1 - γ)⁻¹ * (-1 + τ * ((1 - γ) * ∫ s, (klDiv (π s) μ).toReal ∂ρ)) := by
        field_simp [h1g.ne']
    _ ≤ (1 - γ)⁻¹ * (-1 + τ * ∫ s, (klDiv (π s) μ).toReal ∂dρ) := by gcongr
    _ ≤ (1 - γ)⁻¹ * ∫ s, policyExpectedStepCost c τ μ f s ∂dρ :=
        mul_le_mul_of_nonneg_left hstep_int hinv_nn
    _ = valueRho P c γ τ hγ₀ hγ₁ μ ρ f := hval_eq.symm

/-- Boundedness of `valueRho` sublevel sets intersected with `{θ | ⟪θ, onesVec p⟫_ℝ = c₀}`
under `AspSimplexMaxSet` (`L1503–1509`). -/
theorem isBounded_valueRho_sublevel_simplex (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspSimplexMaxSet μ g) (M c₀ : ℝ) :
    Bornology.IsBounded {θ : EuclideanSpace ℝ (Fin p) |
      ⟪θ, onesVec p⟫_ℝ = c₀ ∧
        valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) ≤ M} := by
  let _ : Nonempty (Fin p) := nonempty_fin_of_aspSimplexMaxSet μ ρ g h_asp
  let K₀ : Set (EuclideanSpace ℝ (Fin p)) := {θ | ⟪θ, onesVec p⟫_ℝ = c₀ ∧
    valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) ≤ M}
  by_contra hnot
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin p))] at hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ θ ∈ K₀, (k : ℝ) < ‖θ‖ := fun k ↦ by
    obtain ⟨θ, hθ_mem, hθ_not⟩ := Set.not_subset.mp (hnot (k : ℝ))
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hθ_not
    exact ⟨θ, hθ_mem, hθ_not⟩
  choose θseq hθ_mem hθ_norm using hex
  let v : EuclideanSpace ℝ (Fin p) := ((p : ℝ)⁻¹ * c₀) • onesVec p
  have hperp_top : Tendsto (fun k : ℕ ↦ ‖perpOnes p (θseq k)‖) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    refine Filter.eventually_atTop.mpr ⟨⌈Real.sqrt (max R 0 ^ 2 + ‖v‖ ^ 2)⌉₊ + 1, fun k hk ↦ ?_⟩
    have hk_ge : Real.sqrt (max R 0 ^ 2 + ‖v‖ ^ 2) < (k : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hk)
    have hsplit : θseq k = perpOnes p (θseq k) + v := by
      dsimp only [v]; rw [← (hθ_mem k).1, perpOnes_def, sub_add_cancel]
    have horth : ⟪perpOnes p (θseq k), v⟫_ℝ = 0 := by
      dsimp only [v]; rw [real_inner_smul_right, inner_perpOnes_onesVec, mul_zero]
    have hpyth : ‖θseq k‖ ^ 2 = ‖perpOnes p (θseq k)‖ ^ 2 + ‖v‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth]; ring
    have hsq_lt : max R 0 ^ 2 + ‖v‖ ^ 2 < (k : ℝ) ^ 2 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ max R 0 ^ 2 + ‖v‖ ^ 2)
      nlinarith [Real.sqrt_nonneg (max R 0 ^ 2 + ‖v‖ ^ 2)]
    have hθ_sq : (k : ℝ) ^ 2 < ‖θseq k‖ ^ 2 := by
      nlinarith [hθ_norm k, Nat.cast_nonneg (α := ℝ) k]
    have hperp_sq : max R 0 ^ 2 ≤ ‖perpOnes p (θseq k)‖ ^ 2 := by linarith
    have hmax_le : max R 0 ≤ ‖perpOnes p (θseq k)‖ := by
      nlinarith [norm_nonneg (perpOnes p (θseq k)), le_max_right R 0]
    exact (le_max_left R 0).trans hmax_le
  let φ : ℕ → S → ℝ≥0∞ := fun k s ↦ klDiv (piTheta μ g hg hg_bdd (θseq k) s) μ
  have hφ_ne_top : ∀ k s, φ k s ≠ ∞ := fun k s ↦ by
    dsimp only [φ]; rw [piTheta_def]; exact klDiv_softmaxPolicy_mu_ne_top μ _ s
  have hφ_meas : ∀ k, Measurable (φ k) := fun k ↦ by
    have h_eq : φ k = fun s ↦ ENNReal.ofReal (φ k s).toReal :=
      funext fun s ↦ (ENNReal.ofReal_toReal (hφ_ne_top k s)).symm
    rw [h_eq]
    refine ENNReal.measurable_ofReal.comp ?_
    simpa only [φ, piTheta_def] using
      measurable_toReal_klDiv_softmaxPolicy_simplex μ (featureScore g hg hg_bdd (θseq k))
  have hliminf_top : ∀ s, Filter.liminf (fun k ↦ φ k s) atTop = ⊤ := fun s ↦ by
    have htend : Tendsto (fun k ↦ (φ k s).toReal) atTop atTop :=
      (tendsto_klDiv_piTheta_simplex μ g hg hg_bdd h_asp s).comp
        (Filter.tendsto_comap_iff.mpr hperp_top)
    refine eq_top_iff.mpr (le_of_forall_lt fun c hc_lt ↦ ?_)
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hc_lt.ne
    refine lt_of_lt_of_le hN (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [htend.eventually_ge_atTop (N : ℝ)] with k hk
    rw [← ENNReal.ofReal_toReal (hφ_ne_top k s), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hk
  have hfatou := MeasureTheory.lintegral_liminf_le (u := atTop) hφ_meas (μ := ρ)
  have h_lhs : ∫⁻ s, Filter.liminf (fun k ↦ φ k s) atTop ∂ρ = ⊤ := by
    simp_rw [hliminf_top, lintegral_const, measure_univ, mul_one]
  rw [h_lhs] at hfatou
  let B : ℝ := τ⁻¹ * (M + (1 - γ)⁻¹)
  have hbound : ∀ k, ∫⁻ s, φ k s ∂ρ ≤ ENNReal.ofReal B := fun k ↦ by
    have hkl_int : Integrable (fun s ↦ (φ k s).toReal) ρ := by
      simpa only [φ, piTheta_def] using
        integrable_toReal_klDiv_softmaxPolicy_simplex μ ρ (featureScore g hg hg_bdd (θseq k))
    have hlow := valueRho_ge_neg_inv_add_tau_integral_klDiv_simplex P hc hγ₀ hγ₁ hτ.le μ ρ
      (featureScore g hg hg_bdd (θseq k))
    have hM_le := (hθ_mem k).2
    have hint_le : ∫ s, (φ k s).toReal ∂ρ ≤ B := by
      have h1 : τ * ∫ s, (φ k s).toReal ∂ρ ≤ M + (1 - γ)⁻¹ := by
        dsimp only [φ]; rw [piTheta_def]; linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hτ).le
      rwa [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul] at hmul
    have hof := ofReal_integral_eq_lintegral_ofReal hkl_int
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have h_eq : ∫⁻ s, φ k s ∂ρ = ∫⁻ s, ENNReal.ofReal (φ k s).toReal ∂ρ :=
      lintegral_congr fun s ↦ (ENNReal.ofReal_toReal (hφ_ne_top k s)).symm
    rw [h_eq, ← hof]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hliminf_le : Filter.liminf (fun k ↦ ∫⁻ s, φ k s ∂ρ) atTop ≤ ENNReal.ofReal B :=
    Filter.liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun _ hb ↦
      let ⟨n, hn⟩ := hb.exists
      hn.trans (hbound n)
  exact ENNReal.ofReal_ne_top (top_unique (hfatou.trans hliminf_le))

/-- Compactness of `valueRho` sublevel sets intersected with `{θ | ⟪θ, onesVec p⟫_ℝ = c₀}`
under `AspSimplexMaxSet` (`L1503–1509`). -/
theorem isCompact_valueRho_sublevel_simplex (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspSimplexMaxSet μ g) (M c₀ : ℝ) :
    IsCompact {θ : EuclideanSpace ℝ (Fin p) |
      ⟪θ, onesVec p⟫_ℝ = c₀ ∧
        valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) ≤ M} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (isBounded_valueRho_sublevel_simplex P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd h_asp M c₀)
  have hcont_V : Continuous fun θ : EuclideanSpace ℝ (Fin p) ↦
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      (hasGradientAt_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ).continuousAt
  exact (isClosed_singleton.preimage (continuous_id.inner continuous_const)).inter
    (isClosed_Iic.preimage hcont_V)

end SublevelCompactness

/-! ### Global Gradient-Flow Existence and Uniform Log-Density Bound -/

section GlobalExistence

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Local Lipschitz continuity of `-objGrad` on `Set.univ`
(`prp:app:mdp:local_lipchitiz_conitinuity_mdp`). -/
theorem locallyLipschitzOn_neg_objGrad_simplex (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) :
    LocallyLipschitzOn Set.univ
      (fun θ : EuclideanSpace ℝ (Fin p) ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) := by
  intro θ _
  let R : ℝ := 2 * (‖θ‖ + 1)
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  let L : ℝ := (1 - γ)⁻¹ * (γ * (5 + τ * R) / (1 - γ) + 6) *
    ((1 + γ * τ * R) / (1 - γ) + τ * R) + 2 * τ / (1 - γ)
  have hL : 0 ≤ L := by positivity
  refine ⟨⟨L, hL⟩, Metric.ball θ 1,
    (by rw [nhdsWithin_univ]; exact Metric.ball_mem_nhds θ one_pos :
      Metric.ball θ 1 ∈ 𝓝[Set.univ] θ),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hmem : ∀ z ∈ Metric.ball θ 1, z ∈ paramBall μ g hg hg_bdd R := fun z hz ↦ by
    rw [mem_paramBall_iff]
    have hdz : ‖z - θ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzn : ‖z‖ ≤ ‖θ‖ + 1 :=
      calc ‖z‖ = ‖(z - θ) + θ‖ := by simp
        _ ≤ ‖z - θ‖ + ‖θ‖ := norm_add_le _ _
        _ ≤ ‖θ‖ + 1 := by linarith
    exact (norm_logPiThetaDensity_le μ g hg hg_bdd z).trans (by dsimp only [R]; linarith)
  rw [dist_eq_norm, dist_eq_norm, show -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd x -
      -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd y =
      -(objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd x -
        objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd y) by abel, norm_neg]
  exact norm_objGrad_sub_le P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd (hmem x hx) (hmem y hy)

/-- Global existence and uniform parameter/log-density bound for gradient flow with simplex
features (`lem:main:mdp:exist_sol_gf_simplex`, `L443–447`, `L1444–1518`). -/
theorem exist_sol_gf_simplex (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (h_asp : AspSimplexMaxSet μ g) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ θ_traj : ℝ → EuclideanSpace ℝ (Fin p),
      ODE.IsGlobalForwardODESol
        (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ θ_traj ∧
      ∃ C_τ : ℝ, 0 ≤ C_τ ∧ (∀ t ≥ 0, ‖θ_traj t‖ ≤ C_τ) ∧
        ∀ t ≥ 0, θ_traj t ∈ paramBall μ g hg hg_bdd (2 * C_τ) := by
  let V : EuclideanSpace ℝ (Fin p) → ℝ := fun θ ↦
    valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ)
  let K : Set (EuclideanSpace ℝ (Fin p)) := {θ | ⟪θ, onesVec p⟫_ℝ = ⟪θ₀, onesVec p⟫_ℝ ∧ V θ ≤ V θ₀}
  have hK_comp : IsCompact K :=
    isCompact_valueRho_sublevel_simplex P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd h_asp (V θ₀)
      ⟪θ₀, onesVec p⟫_ℝ
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun θ ↦
    (hasGradientAt_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ).continuousAt
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin p),
      ODE.IsLocalForwardODESol (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ)
        Set.univ θ₀ T x → ∀ t ∈ Set.Icc 0 T, x t ∈ K := by
    intro T _ x hx t ht
    refine ⟨inner_traj_onesVec_eq P c hγ₀ hγ₁ μ ρ g hg hg_bdd h_asp.sum_eq_one hx ht, ?_⟩
    have hVd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt (V ∘ x)
        (-‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (x s)‖ ^ 2) (Set.Ici s) s := fun s hs ↦ by
      have hc := (hasGradientAt_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (x s)
        ).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs)
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, inner_neg_right,
        real_inner_self_eq_norm_sq] using hc
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ x)
      (V' := fun s ↦ -‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (x s)‖ ^ 2) (lam := 0)
      (hV_cont.comp_continuousOn hx.continuousOn) hVd
      (fun s _ ↦ by simp only [neg_zero, zero_mul]; exact neg_nonpos.mpr (sq_nonneg _)) ht
    simpa only [Function.comp_def, hx.apply_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
      using hle
  obtain ⟨θ_traj, hsol, hmemK⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_neg_objGrad_simplex P hc hγ₀ hγ₁ hτ.le μ ρ g hg hg_bdd) hK_comp
    (Set.subset_univ K) ⟨rfl, le_rfl⟩ htrap
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall 0
  let C_τ : ℝ := max R₀ 0
  have hnorm_le : ∀ t ≥ 0, ‖θ_traj t‖ ≤ C_τ := fun t ht ↦ by
    have hmem := hR₀ (hmemK t ht)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  refine ⟨θ_traj, hsol, C_τ, le_max_right _ _, hnorm_le, fun t ht ↦ ?_⟩
  rw [mem_paramBall_iff]
  exact (norm_logPiThetaDensity_le μ g hg hg_bdd (θ_traj t)).trans (by linarith [hnorm_le t ht])

end GlobalExistence

/-! ### Initial Singularity and Global Linear Convergence -/

section LinearConvergence

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Initial singularity assumption in the simplex setting
(`asp:app:mdp:initial_singularity_simplex`, `L451–453`): the uncentered feature second-moment
matrix at `π_{θ₀}(· | s)` is positive definite for every state `s : S`. -/
def AspInitSimplex (g : S × A → EuclideanSpace ℝ (Fin p)) (μ : Measure A)
    [IsProbabilityMeasure μ] (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ₀ : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ s : S, (featureCovAt g (piTheta μ g hg hg_bdd θ₀) s).PosDef

theorem aspInitSimplex_def (g : S × A → EuclideanSpace ℝ (Fin p)) (μ : Measure A)
    [IsProbabilityMeasure μ] (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    AspInitSimplex g μ hg hg_bdd θ₀ =
      (∀ s : S, (featureCovAt g (piTheta μ g hg hg_bdd θ₀) s).PosDef) := by rfl

theorem aspInitSimplex_iff (g : S × A → EuclideanSpace ℝ (Fin p)) (μ : Measure A)
    [IsProbabilityMeasure μ] (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    AspInitSimplex g μ hg hg_bdd θ₀ ↔
      ∀ s : S, (featureCovAt g (piTheta μ g hg hg_bdd θ₀) s).PosDef :=
  Iff.rfl

private lemma integral_minEigenvalue_featureCovAt_pos_of_aspInit [Nonempty (Fin p)]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (μ : Measure A) [IsProbabilityMeasure μ]
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ₀ : EuclideanSpace ℝ (Fin p))
    (hinit : AspInitSimplex g μ hg hg_bdd θ₀) (ν : Measure S) [IsProbabilityMeasure ν] :
    0 < ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue ∂ν := by
  let φ : S → ℝ := fun s ↦ (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue
  have hpos : ∀ s, 0 < φ s := fun s ↦ (hinit s).minEigenvalue_pos
  have hnn : ∀ s, 0 ≤ φ s := fun s ↦ (hpos s).le
  have hint := integrable_minEigenvalue_featureCovAt g hg hg_bdd (piTheta μ g hg hg_bdd θ₀) ν
  refine lt_of_le_of_ne (integral_nonneg hnn) (fun h0 ↦ ?_)
  have hae : φ =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnn) hint).mp h0.symm
  have hnull : ν {s | ¬ φ s = 0} = 0 := ae_iff.mp hae
  rw [show {s | ¬ φ s = 0} = Set.univ from Set.eq_univ_of_forall fun s ↦ (hpos s).ne',
    measure_univ] at hnull
  exact one_ne_zero hnull

private lemma exp_decay_of_pl_bound (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) {γ τ C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (hC : 0 < C) (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {θ₀ : EuclideanSpace ℝ (Fin p)} {θ_traj : ℝ → EuclideanSpace ℝ (Fin p)}
    (hsol : ODE.IsGlobalForwardODESol
      (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ θ_traj)
    (hpl : ∀ t ≥ 0,
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
        C * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj t)‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
        Real.exp (-t * C⁻¹) *
          (valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ₀) -
            optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ) := by
  refine ⟨sub_nonneg.mpr (optimalValueRho_le_valueRho P c γ τ hγ₀ hγ₁ hτ μ ρ _), ?_⟩
  let Vgap : ℝ → ℝ := fun s ↦
    valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj s)) -
      optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ
  let Vgap' : ℝ → ℝ := fun s ↦ -‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj s)‖ ^ 2
  have hVgap_cont : ContinuousOn Vgap (Set.Ici 0) :=
    ((continuous_iff_continuousAt.mpr fun θ ↦
      (hasGradientAt_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ).continuousAt
      ).comp_continuousOn hsol.continuousOn).sub continuousOn_const
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt Vgap (Vgap' s) (Set.Ici s) s := fun s hs ↦ by
    have hc := (hasGradientAt_valueRho P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj s)
      ).hasFDerivAt.comp_hasDerivWithinAt s (hsol.hasDerivWithinAt_Ici hs)
    simpa only [Vgap, Vgap', Function.comp_def, InnerProductSpace.toDual_apply_apply,
      inner_neg_right, real_inner_self_eq_norm_sq] using
      hc.sub_const (optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ)
  have hle : ∀ s ∈ Set.Ici (0 : ℝ), Vgap' s ≤ -(C⁻¹) * Vgap s := fun s hs ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hpl s hs) (inv_pos.mpr hC).le
    rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hmul
    dsimp only [Vgap']
    linarith
  have hdec := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hVgap_cont hVd hle ht
  simpa only [Vgap, hsol.apply_zero, sub_zero, neg_mul, mul_comm C⁻¹ t,
    mul_comm _ (Real.exp (-(t * C⁻¹)))] using hdec

/-- **Main linear convergence theorem for simplex features** (`thm:main:lin_cov_simplex`,
`L455–464`): for any global forward solution `θ_traj` of gradient flow starting at `θ₀`,
there exists `C > 0` yielding both a uniform global PŁ bound and exponential decay
`V_τ^{π_{θ_t}}(ρ) - V_τ^*(ρ) ≤ e^{-t C⁻¹} (V_τ^{π_{θ_0}}(ρ) - V_τ^*(ρ))`. -/
theorem lin_cov_simplex (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    (h_asp : AspSimplexMaxSet μ g)
    {θ₀ : EuclideanSpace ℝ (Fin p)} (hinit : AspInitSimplex g μ hg hg_bdd θ₀)
    {θ_traj : ℝ → EuclideanSpace ℝ (Fin p)}
    (hsol : ODE.IsGlobalForwardODESol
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
  let _ : Nonempty (Fin p) := nonempty_fin_of_aspSimplexMaxSet μ ρ g h_asp
  obtain ⟨θ_ex, hsol_ex, C_τ, _, _, hball_ex⟩ :=
    exist_sol_gf_simplex P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd h_asp θ₀
  have heq_ex := ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitzOn_neg_objGrad_simplex P hc hγ₀ hγ₁ hτ.le μ ρ g hg hg_bdd) hsol hsol_ex
  let R : ℝ := 2 * C_τ
  have hball : ∀ t ≥ 0, θ_traj t ∈ paramBall μ g hg hg_bdd R := fun t ht ↦ by
    rw [heq_ex ht]; exact hball_ex t ht
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hpos_ρ : 0 < ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue
      ∂ρ := integral_minEigenvalue_featureCovAt_pos_of_aspInit g μ hg hg_bdd θ₀ hinit ρ
  let lam_ρ : ℝ := (1 - γ) * Real.exp (-R - 2 * ‖θ₀‖) *
    ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue ∂ρ
  have hlam_pos : 0 < lam_ρ := mul_pos (mul_pos h1g (Real.exp_pos _)) hpos_ρ
  let C : ℝ := (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) * lam_ρ⁻¹ ^ 2
  have hC_pos : 0 < C :=
    mul_pos (div_pos h1g (by positivity)) (sq_pos_of_pos (inv_pos.mpr hlam_pos))
  have hpl : ∀ t ≥ 0,
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
        C * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj t)‖ ^ 2 := by
    intro t ht
    let πt := piTheta μ g hg hg_bdd (θ_traj t)
    let dt := occupancyMeasure P γ ρ πt
    have : IsProbabilityMeasure dt := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πt
    have hint_ρ := integral_minEigenvalue_featureCovAt_piTheta_ge μ g hg hg_bdd (hball t ht) θ₀ ρ
    have hdt_ge : ENNReal.ofReal (1 - γ) • ρ ≤ dt := Measure.le_iff.mpr fun E hE ↦ by
      rw [smul_apply, smul_eq_mul]; exact one_sub_mul_le_occupancyMeasure P hγ₀ hγ₁ ρ πt hE
    have hint_dt : (1 - γ) * ∫ s, (isHermitian_featureCovAt g πt s).minEigenvalue ∂ρ ≤
        ∫ s, (isHermitian_featureCovAt g πt s).minEigenvalue ∂dt :=
      mul_integral_le_of_smul_le h1g.le hdt_ge (minEigenvalue_featureCovAt_nonneg g hg hg_bdd πt)
        (integrable_minEigenvalue_featureCovAt g hg hg_bdd πt ρ)
        (integrable_minEigenvalue_featureCovAt g hg hg_bdd πt dt)
    have hlam_le : lam_ρ ≤ ∫ s, (isHermitian_featureCovAt g πt s).minEigenvalue ∂dt := by
      dsimp only [lam_ρ]; rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hint_ρ h1g.le).trans hint_dt
    have hEig : 0 < ∫ s, (isHermitian_featureCovAt g πt s).minEigenvalue ∂dt :=
      hlam_pos.trans_le hlam_le
    obtain ⟨_, hocc⟩ := nonUniform_PL_simplex_occ P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd
      h_asp.sum_eq_one hQ (hball t ht) hEig
    refine hocc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [plConstSimplexOcc_def]
    have hinv_le : (∫ s, (isHermitian_featureCovAt g πt s).minEigenvalue ∂dt)⁻¹ ≤ lam_ρ⁻¹ :=
      inv_anti₀ hlam_pos hlam_le
    have hsq_le : (∫ s, (isHermitian_featureCovAt g πt s).minEigenvalue ∂dt)⁻¹ ^ 2 ≤
        lam_ρ⁻¹ ^ 2 :=
      sq_le_sq' (by linarith [inv_pos.mpr hEig, inv_pos.mpr hlam_pos]) hinv_le
    exact mul_le_mul_of_nonneg_left hsq_le (div_nonneg h1g.le (by positivity))
  exact ⟨C, hC_pos, hpl, fun t ht ↦ exp_decay_of_pl_bound P c hγ₀ hγ₁ hτ hC_pos μ ρ g hg hg_bdd
    hsol hpl ht⟩

/-- Appendix explicit rate version of `lin_cov_simplex` (`L1534–1546`) under explicit
`M`-concentrability `occupancyMeasure P γ ρ π* ≤ ENNReal.ofReal M • ρ`. -/
theorem lin_cov_simplex_appendix (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    (h_asp : AspSimplexMaxSet μ g)
    {θ₀ : EuclideanSpace ℝ (Fin p)} (hinit : AspInitSimplex g μ hg hg_bdd θ₀)
    (hM : ∀ E, MeasurableSet E →
      occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ) E ≤ ENNReal.ofReal M * ρ E)
    {θ_traj : ℝ → EuclideanSpace ℝ (Fin p)}
    (hsol : ODE.IsGlobalForwardODESol
      (fun θ ↦ -objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) Set.univ θ₀ θ_traj) :
    let _ : Nonempty (Fin p) := nonempty_fin_of_aspSimplexMaxSet μ ρ g h_asp
    ∃ R : ℝ, 0 < R ∧ (∀ t ≥ 0, θ_traj t ∈ paramBall μ g hg hg_bdd R) ∧
      let πStar := optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ
      let lam := Real.exp (-R - 2 * ‖θ₀‖) *
        ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue
          ∂(occupancyMeasure P γ ρ πStar)
      let C := (2 * τ * lam ^ 2 * (1 - γ) * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2
      0 < lam ∧ 0 < C ∧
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
  let _ : Nonempty (Fin p) := nonempty_fin_of_aspSimplexMaxSet μ ρ g h_asp
  obtain ⟨θ_ex, hsol_ex, C_τ, _, _, hball_ex⟩ :=
    exist_sol_gf_simplex P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd h_asp θ₀
  have heq_ex := ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitzOn_neg_objGrad_simplex P hc hγ₀ hγ₁ hτ.le μ ρ g hg hg_bdd) hsol hsol_ex
  let R : ℝ := max (2 * C_τ) 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hball : ∀ t ≥ 0, θ_traj t ∈ paramBall μ g hg hg_bdd R := fun t ht ↦ by
    rw [heq_ex ht]
    have h2 := hball_ex t ht
    rw [mem_paramBall_iff] at h2 ⊢
    exact h2.trans (le_max_left _ _)
  let πStar := optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ
  let dStar := occupancyMeasure P γ ρ πStar
  have : IsProbabilityMeasure dStar := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πStar
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (one_le_of_probMeasure_le_smul hM)
  have hpos_star : 0 <
      ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue ∂dStar :=
    integral_minEigenvalue_featureCovAt_pos_of_aspInit g μ hg hg_bdd θ₀ hinit dStar
  let lam : ℝ := Real.exp (-R - 2 * ‖θ₀‖) *
    ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ₀) s).minEigenvalue ∂dStar
  have hlam_pos : 0 < lam := mul_pos (Real.exp_pos _) hpos_star
  let C : ℝ := (2 * τ * lam ^ 2 * (1 - γ) * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2
  have hC_pos : 0 < C := mul_pos (inv_pos.mpr (by positivity)) (sq_pos_of_pos hM_pos)
  have hpl : ∀ t ≥ 0,
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd (θ_traj t)) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
        C * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd (θ_traj t)‖ ^ 2 := by
    intro t ht
    let πt := piTheta μ g hg hg_bdd (θ_traj t)
    let dt := occupancyMeasure P γ ρ πt
    have : IsProbabilityMeasure dt := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πt
    have hint_star : lam ≤ ∫ s, (isHermitian_featureCovAt g πt s).minEigenvalue ∂dStar :=
      integral_minEigenvalue_featureCovAt_piTheta_ge μ g hg hg_bdd (hball t ht) θ₀ dStar
    have hd_le : dStar ≤ ENNReal.ofReal (M / (1 - γ)) • dt := Measure.le_iff.mpr fun E hE ↦ by
      rw [smul_apply, smul_eq_mul]
      calc dStar E ≤ ENNReal.ofReal M * ρ E := hM E hE
        _ = ENNReal.ofReal (M / (1 - γ)) * (ENNReal.ofReal (1 - γ) * ρ E) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hM_pos.le h1g.le),
              div_mul_cancel₀ _ h1g.ne']
        _ ≤ ENNReal.ofReal (M / (1 - γ)) * dt E :=
            mul_le_mul_right (one_sub_mul_le_occupancyMeasure P hγ₀ hγ₁ ρ πt hE) _
    let I_t : ℝ := ∫ s, (isHermitian_featureCovAt g πt s).minEigenvalue ∂dt
    have hint_le : ∫ s, (isHermitian_featureCovAt g πt s).minEigenvalue ∂dStar ≤
        (M / (1 - γ)) * I_t :=
      integral_le_mul_of_le_smul (div_nonneg hM_pos.le h1g.le) hd_le
        (minEigenvalue_featureCovAt_nonneg g hg hg_bdd πt)
        (integrable_minEigenvalue_featureCovAt g hg hg_bdd πt dStar)
        (integrable_minEigenvalue_featureCovAt g hg hg_bdd πt dt)
    have hlow_It : (1 - γ) / M * lam ≤ I_t := by
      calc (1 - γ) / M * lam ≤ (1 - γ) / M * ((M / (1 - γ)) * I_t) :=
            mul_le_mul_of_nonneg_left (hint_star.trans hint_le) (div_pos h1g hM_pos).le
        _ = I_t := by field_simp [h1g.ne', hM_pos.ne']
    have hcoef_pos : 0 < (1 - γ) / M * lam := mul_pos (div_pos h1g hM_pos) hlam_pos
    have hEig : 0 < I_t := hcoef_pos.trans_le hlow_It
    obtain ⟨_, hocc⟩ := nonUniform_PL_simplex_occ P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd
      h_asp.sum_eq_one hQ (hball t ht) hEig
    refine hocc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hinv_le : I_t⁻¹ ≤ (M / (1 - γ)) * lam⁻¹ :=
      (inv_anti₀ hcoef_pos hlow_It).trans_eq (by field_simp [h1g.ne', hM_pos.ne', hlam_pos.ne'])
    have hsq_le : I_t⁻¹ ^ 2 ≤ ((M / (1 - γ)) * lam⁻¹) ^ 2 :=
      sq_le_sq' (by linarith [inv_pos.mpr hEig, hinv_le]) hinv_le
    rw [plConstSimplexOcc_def]
    calc (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) * I_t⁻¹ ^ 2
        ≤ (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) * ((M / (1 - γ)) * lam⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = C := by
          dsimp only [C]
          have hexp_ne : Real.exp (-plLogRadius γ τ R) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [h1g.ne', hτ.ne', hlam_pos.ne', hexp_ne]
  exact ⟨R, hR_pos, hball, hlam_pos, hC_pos, hpl,
    fun t ht ↦ exp_decay_of_pl_bound P c hγ₀ hγ₁ hτ hC_pos μ ρ g hg hg_bdd hsol hpl ht⟩

end LinearConvergence

end Papers.arxiv_2605_24939

end
