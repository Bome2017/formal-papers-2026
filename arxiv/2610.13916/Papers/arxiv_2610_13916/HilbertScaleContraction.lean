module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.HilbertScaleOperators

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Pointwise Hilbert-Scale Realizations, Contraction, and Commuting Markov Relaxation

This module formalizes the pointwise realization and Markov contraction theory of Section 3.3
(`hilbert_scale.tex`) of Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`):

1. **Pointwise power-space realizations (`PowerSpaceRealization`)**: measurable reproducing map
   $\overline{\phi}_\alpha : \mathcal{X} \to \mathcal{E}_\alpha$ with evaluation functional
   `evalFun f x = ⟪f, representer x⟫_ℝ` matching `f.toCenteredL2` $\pi$-a.e., centeredness
   $m_{\overline{\phi}_\alpha}(\pi) = 0$, Dirac and measure dual-norm identities, the
   $L^\infty$-embedding characterization, compact continuous realization bounds, and an explicit
   finite-space non-degenerate witness (`boolParityRealization`).
2. **Compatible level-one / power-space realizations (`IsCompatiblePowerRealization`)**:
   adjoint recovery $\overline{\phi} = \iota_\alpha^\ast \overline{\phi}_\alpha$, automatic
   compatibility under continuity and full support, level-$1$ MMD equality
   $\mathrm{MMD}_1 = \mathrm{MMD}_\phi$, and comparison bounds for $\alpha \in (0, 1]$.
3. **Hilbert-scale contraction (`IsHilbertScaleContracted`, Proposition 3.13, and Corollary 3.16)**:
   adjoint pushforward $P_\alpha^\ast m_{\overline{\phi}_\alpha}(\mu) =
   m_{\overline{\phi}_\alpha}(\mu P)$, one-step $\mathrm{MMD}_\alpha$ contraction, uniform
   geometric $\mathrm{MMD}_\alpha$ and $\mathrm{MMD}_\phi$ relaxation, commuting Markov
   restriction `commutingEffectiveMarkovOp` and induced power-space contraction
   `commutingPowerSpaceMarkovOp` with $\rho_\alpha = \|P|_{\mathcal{G}}\| \le \rho$, and automatic
   pointwise preservation under the Feller and full-support condition.

## Main declarations

- `PowerSpaceRealization`, `PowerSpaceRealization.integral_evalFun_eq_zero`,
  `PowerSpaceRealization.forall_norm_representer_le_iff`,
  `PowerSpaceRealization.iSup_norm_representer_eq`,
  `PowerSpaceRealization.exists_norm_representer_le_of_compact`,
  `PowerSpaceRealization.meanEmbedding_representer_pi`,
  `PowerSpaceRealization.mmd_representer_dirac_pi`,
  `PowerSpaceRealization.sSup_abs_integral_sub_eq_norm`, `boolParityRealization`.
- `IsCompatiblePowerRealization`, `IsCompatiblePowerRealization.centeredFeature_eq_adjoint`,
  `IsCompatiblePowerRealization.of_continuous_isOpenPosMeasure`,
  `IsCompatiblePowerRealization.mmd_one_eq_mmd`,
  `IsCompatiblePowerRealization.mmd_le_norm_centeredIntegralOp_mul`,
  `IsCompatiblePowerRealization.mmd_le_rpow_mul`.
- `IsHilbertScaleContracted`, `IsHilbertScaleContracted.adjoint_meanEmbedding`,
  `IsHilbertScaleContracted.mmd_comp_le`, `IsHilbertScaleContracted.isUniformMMDRelaxed`,
  `IsHilbertScaleContracted.mmd_pow_comp_le`,
  `IsHilbertScaleContracted.isUniformMMDRelaxed_feature`,
  `IsHilbertScaleContracted.mmd_feature_pow_comp_le`.
- `commutingEffectiveMarkovOp`, `commutingPowerSpaceMarkovOp`,
  `norm_commutingPowerSpaceMarkovOp`, `norm_commutingEffectiveMarkovOp_le`,
  `norm_commutingPowerSpaceMarkovOp_eq_markovSpectralRadius`,
  `isHilbertScaleContracted_of_commuting`,
  `commutingPowerSpaceMarkovOp_evalFun_eq_integral_of_continuous`.

## Source correspondence

- `hilbert_scale.tex:104-154, 158-296, 335-370`:
  `\label{eq:power-space-reproducing-property}`, `\label{eq:measure-dual-power-norm}`,
  `\label{eq:mmd-alpha-feature-map}`, `\label{eq:mmd-one-original-feature}`,
  `\label{ass:hilbert-scale-gap}`, `\label{eq:power-space-uniform-embedding}`,
  `\label{eq:centered-dirac-dual-norm}`, `\label{prop:mmd-alpha-bound}`,
  `\label{eq:mmd-alpha-decay}`, `\label{cor:commuting-hilbert-scale}`,
  `\label{eq:commuting-scale-contraction}`.

## Formalization notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Pointwise realization of $\mathcal{E}_\alpha$ -/

section PowerSpaceRealization

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H}

/-- Measurable pointwise reproducing realization of the centered Hilbert-scale power space
$\mathcal{E}_\alpha$ on $X$. -/
@[ext]
structure PowerSpaceRealization (hϕ : MemLp ϕ 2 π) (α : ℝ) where
  /-- Pointwise representer $\overline{\phi}_\alpha : X \to \mathcal{E}_\alpha$. -/
  representer : X → CenteredPowerSpace hϕ α
  /-- Pointwise evaluation functional $f \mapsto (x \mapsto f(x))$. -/
  evalFun : CenteredPowerSpace hϕ α → X → ℝ
  /-- Strong measurability of $\overline{\phi}_\alpha$. -/
  stronglyMeasurable_representer : StronglyMeasurable representer
  /-- Reproducing property $f(x) = \langle f, \overline{\phi}_\alpha(x) \rangle_\alpha$. -/
  evalFun_eq_inner : ∀ (f : CenteredPowerSpace hϕ α) (x : X), evalFun f x = ⟪f, representer x⟫_ℝ
  /-- Compatibility with the $L_0^2(\pi)$ class of $f \in \mathcal{E}_\alpha$. -/
  coeFn_toCenteredL2_ae_eq : ∀ f : CenteredPowerSpace hϕ α,
    ((CenteredPowerSpace.toCenteredL2 f : centeredL2 π) : Lp ℝ 2 π) =ᵐ[π] evalFun f

namespace PowerSpaceRealization

variable {hϕ : MemLp ϕ 2 π} {α : ℝ} (R : PowerSpaceRealization hϕ α)

@[simp, grind =]
theorem evalFun_zero (x : X) : R.evalFun 0 x = 0 := by
  rw [R.evalFun_eq_inner, inner_zero_left]

@[simp, grind =]
theorem evalFun_add (f g : CenteredPowerSpace hϕ α) (x : X) :
    R.evalFun (f + g) x = R.evalFun f x + R.evalFun g x := by
  rw [R.evalFun_eq_inner, inner_add_left, ← R.evalFun_eq_inner, ← R.evalFun_eq_inner]

@[simp, grind =]
theorem evalFun_sub (f g : CenteredPowerSpace hϕ α) (x : X) :
    R.evalFun (f - g) x = R.evalFun f x - R.evalFun g x := by
  rw [R.evalFun_eq_inner, inner_sub_left, ← R.evalFun_eq_inner, ← R.evalFun_eq_inner]

@[simp, grind =]
theorem evalFun_neg (f : CenteredPowerSpace hϕ α) (x : X) :
    R.evalFun (-f) x = -R.evalFun f x := by
  rw [R.evalFun_eq_inner, inner_neg_left, ← R.evalFun_eq_inner]

@[simp, grind =]
theorem evalFun_smul (c : ℝ) (f : CenteredPowerSpace hϕ α) (x : X) :
    R.evalFun (c • f) x = c * R.evalFun f x := by
  rw [R.evalFun_eq_inner, real_inner_smul_left, ← R.evalFun_eq_inner]

/-- Linear evaluation map `CenteredPowerSpace hϕ α →ₗ[ℝ] (X → ℝ)` associated with `R`. -/
@[expose]
def evalLinearMap : CenteredPowerSpace hϕ α →ₗ[ℝ] (X → ℝ) where
  toFun := R.evalFun
  map_add' f g := funext fun x ↦ R.evalFun_add f g x
  map_smul' c f := funext fun x ↦ R.evalFun_smul c f x

@[simp, grind =]
theorem evalLinearMap_apply (f : CenteredPowerSpace hϕ α) (x : X) :
    R.evalLinearMap f x = R.evalFun f x := rfl

theorem stronglyMeasurable_evalFun (f : CenteredPowerSpace hϕ α) :
    StronglyMeasurable (R.evalFun f) := by
  have hfun : R.evalFun f = fun x ↦ (innerSL ℝ f) (R.representer x) :=
    funext fun x ↦ R.evalFun_eq_inner f x
  rw [hfun]
  exact (innerSL ℝ f).continuous.comp_stronglyMeasurable R.stronglyMeasurable_representer

theorem measurable_evalFun (f : CenteredPowerSpace hϕ α) : Measurable (R.evalFun f) :=
  (R.stronglyMeasurable_evalFun f).measurable

theorem memLp_evalFun (f : CenteredPowerSpace hϕ α) : MemLp (R.evalFun f) 2 π :=
  (Lp.memLp (CenteredPowerSpace.toCenteredL2 f : Lp ℝ 2 π)).ae_eq (R.coeFn_toCenteredL2_ae_eq f)

theorem integrable_evalFun_of_integrable {μ : Measure X} (hμ : Integrable R.representer μ)
    (f : CenteredPowerSpace hϕ α) : Integrable (R.evalFun f) μ := by
  have hfun : R.evalFun f = fun x ↦ ⟪f, R.representer x⟫_ℝ :=
    funext fun x ↦ R.evalFun_eq_inner f x
  rw [hfun]
  exact (innerSL ℝ f).integrable_comp hμ

theorem integral_evalFun_eq_zero (f : CenteredPowerSpace hϕ α) :
    ∫ x, R.evalFun f x ∂π = 0 := by
  rw [← integral_congr_ae (R.coeFn_toCenteredL2_ae_eq f)]
  exact mem_centeredL2_iff.mp (CenteredPowerSpace.toCenteredL2 f).2

theorem abs_evalFun_le (f : CenteredPowerSpace hϕ α) (x : X) :
    |R.evalFun f x| ≤ ‖f‖ * ‖R.representer x‖ := by
  rw [R.evalFun_eq_inner]; exact abs_real_inner_le_norm f (R.representer x)

/-- **$L^\infty$-embedding equivalence (`eq:power-space-uniform-embedding`)**:
$\sup_x \|\overline{\phi}_\alpha(x)\|_\alpha \le \kappa_\alpha$ iff
$\sup_x |f(x)| \le \kappa_\alpha \|f\|_\alpha$ for all $f \in \mathcal{E}_\alpha$. -/
theorem forall_norm_representer_le_iff {κ_α : ℝ} (hκ : 0 ≤ κ_α) :
    (∀ x : X, ‖R.representer x‖ ≤ κ_α) ↔
      ∀ (f : CenteredPowerSpace hϕ α) (x : X), |R.evalFun f x| ≤ κ_α * ‖f‖ := by
  refine ⟨fun hbdd f x ↦ ?_, fun hsup x ↦ ?_⟩
  · exact (R.abs_evalFun_le f x).trans
      ((mul_le_mul_of_nonneg_left (hbdd x) (norm_nonneg f)).trans_eq (mul_comm _ _))
  · have h1 := hsup (R.representer x) x
    rw [R.evalFun_eq_inner, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h1
    rcases eq_or_lt_of_le (norm_nonneg (R.representer x)) with h0 | hpos
    · rw [← h0]; exact hκ
    · exact le_of_mul_le_mul_right h1 hpos

theorem sSup_evalFun_unitBall_eq_norm (x : X) :
    sSup ((fun f : CenteredPowerSpace hϕ α ↦ |R.evalFun f x|) '' {f | ‖f‖ ≤ 1}) =
      ‖R.representer x‖ := by
  set S : Set ℝ := (fun f : CenteredPowerSpace hϕ α ↦ |R.evalFun f x|) '' {f | ‖f‖ ≤ 1}
  have hne : S.Nonempty := ⟨|R.evalFun 0 x|, 0, by simp, rfl⟩
  have hbnd : BddAbove S := by
    refine ⟨‖R.representer x‖, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact (R.abs_evalFun_le f x).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact (R.abs_evalFun_le f x).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  · by_cases hx : R.representer x = 0
    · rw [hx, norm_zero]
      exact le_csSup hbnd ⟨0, by simp, by simp⟩
    · have hpos : 0 < ‖R.representer x‖ := norm_pos_iff.mpr hx
      set f : CenteredPowerSpace hϕ α := ‖R.representer x‖⁻¹ • R.representer x
      have hf1 : ‖f‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hval : |R.evalFun f x| = ‖R.representer x‖ := by
        rw [R.evalFun_eq_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul, abs_of_pos hpos]
      rw [← hval]
      exact le_csSup hbnd ⟨f, hf1, rfl⟩

/-- Supremum identity $\sup_x \|\overline{\phi}_\alpha(x)\|_\alpha =
\sup_x \sup_{\|f\|_\alpha \le 1} |f(x)|$. -/
theorem iSup_norm_representer_eq :
    ⨆ x : X, ‖R.representer x‖ =
      ⨆ x : X, sSup ((fun f : CenteredPowerSpace hϕ α ↦ |R.evalFun f x|) '' {f | ‖f‖ ≤ 1}) := by
  congr 1; ext x; exact (R.sSup_evalFun_unitBall_eq_norm x).symm

/-- **Compact continuity remark (`hilbert_scale.tex:191-192`)**: if $X$ is compact and
$x \mapsto \overline{\phi}_\alpha(x)$ is continuous, then every $f \in \mathcal{E}_\alpha$ has a
continuous realization $x \mapsto f(x)$ and $\overline{\phi}_\alpha$ is uniformly bounded. -/
theorem continuous_evalFun_of_continuous [TopologicalSpace X]
    (hc : Continuous R.representer) (f : CenteredPowerSpace hϕ α) :
    Continuous (R.evalFun f) := by
  have hfun : R.evalFun f = fun x ↦ (innerSL ℝ f) (R.representer x) :=
    funext fun x ↦ R.evalFun_eq_inner f x
  rw [hfun]
  exact (innerSL ℝ f).continuous.comp hc

theorem exists_norm_representer_le_of_compact [TopologicalSpace X] [CompactSpace X]
    (hc : Continuous R.representer) :
    ∃ κ_α : ℝ, 0 ≤ κ_α ∧ ∀ x : X, ‖R.representer x‖ ≤ κ_α := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨0, le_rfl, fun x ↦ (IsEmpty.false x).elim⟩
  · obtain ⟨x₀, -, hx₀⟩ :=
      IsCompact.exists_isMaxOn isCompact_univ Set.univ_nonempty (hc.norm.continuousOn)
    exact ⟨‖R.representer x₀‖, norm_nonneg _, fun x ↦ hx₀ trivial⟩

theorem integrable_representer_of_norm_le {μ : Measure X} [IsFiniteMeasure μ]
    {κ_α : ℝ} (hbdd : ∀ x : X, ‖R.representer x‖ ≤ κ_α) :
    Integrable R.representer μ :=
  Integrable.of_bound R.stronglyMeasurable_representer.aestronglyMeasurable κ_α
    (.of_forall hbdd)

/-- Centeredness of the Bochner mean embedding of $\overline{\phi}_\alpha$ under $\pi$:
$m_{\overline{\phi}_\alpha}(\pi) = 0$. -/
@[simp, grind =]
theorem meanEmbedding_representer_pi (hπ : Integrable R.representer π) :
    meanEmbedding R.representer π = 0 := by
  apply ext_inner_left ℝ; intro f
  rw [meanEmbedding_def, ← integral_inner (𝕜 := ℝ) hπ f, inner_zero_right,
    integral_congr_ae (.of_forall fun x ↦ (R.evalFun_eq_inner f x).symm)]
  exact R.integral_evalFun_eq_zero f

/-- **Centered Dirac dual-norm identity (`eq:centered-dirac-dual-norm`)**:
$\mathrm{MMD}_{\overline{\phi}_\alpha}(\delta_x, \pi) = \|\overline{\phi}_\alpha(x)\|_\alpha$. -/
@[simp, grind =]
theorem mmd_representer_dirac_pi (hπ : Integrable R.representer π) (x : X) :
    mmd R.representer (Measure.dirac x) π = ‖R.representer x‖ := by
  rw [mmd_eq_norm_meanEmbedding_sub
      (integrable_dirac' R.stronglyMeasurable_representer eNorm_lt_top) hπ,
    meanEmbedding_dirac_of_stronglyMeasurable R.stronglyMeasurable_representer x,
    R.meanEmbedding_representer_pi hπ, sub_zero]

theorem forall_mmd_dirac_pi_le_iff (hπ : Integrable R.representer π) (κ_α : ℝ) :
    (∀ x : X, mmd R.representer (Measure.dirac x) π ≤ κ_α) ↔
      ∀ x : X, ‖R.representer x‖ ≤ κ_α := by
  simp only [R.mmd_representer_dirac_pi hπ]

/-- **Measure dual-norm supremum identity (`eq:measure-dual-power-norm`)**:
$\sup_{\|f\|_\alpha \le 1} |\int f\,\mathrm{d}\mu - \int f\,\mathrm{d}\nu| =
  \|\int \overline{\phi}_\alpha\,\mathrm{d}\mu -
    \int \overline{\phi}_\alpha\,\mathrm{d}\nu\|_\alpha$. -/
theorem sSup_abs_integral_sub_eq_norm {μ ν : Measure X}
    (hμ : Integrable R.representer μ) (hν : Integrable R.representer ν) :
    sSup ((fun f : CenteredPowerSpace hϕ α ↦
        |∫ x, R.evalFun f x ∂μ - ∫ x, R.evalFun f x ∂ν|) '' {f | ‖f‖ ≤ 1}) =
      ‖∫ x, R.representer x ∂μ - ∫ x, R.representer x ∂ν‖ := by
  set v : CenteredPowerSpace hϕ α := ∫ x, R.representer x ∂μ - ∫ x, R.representer x ∂ν
  have heval (f : CenteredPowerSpace hϕ α) :
      ∫ x, R.evalFun f x ∂μ - ∫ x, R.evalFun f x ∂ν = ⟪f, v⟫_ℝ := by
    rw [integral_congr_ae (.of_forall fun x ↦ R.evalFun_eq_inner f x),
      integral_congr_ae (.of_forall fun x ↦ R.evalFun_eq_inner f x),
      integral_inner (𝕜 := ℝ) hμ f, integral_inner (𝕜 := ℝ) hν f, ← inner_sub_right]
  have hbnd : BddAbove ((fun f : CenteredPowerSpace hϕ α ↦
      |∫ x, R.evalFun f x ∂μ - ∫ x, R.evalFun f x ∂ν|) '' {f | ‖f‖ ≤ 1}) := by
    refine ⟨‖v‖, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    rw [heval]
    exact (abs_real_inner_le_norm f v).trans (mul_le_of_le_one_left (norm_nonneg v) hf)
  refine le_antisymm (csSup_le ⟨|∫ x, R.evalFun 0 x ∂μ - ∫ x, R.evalFun 0 x ∂ν|,
      0, by simp, rfl⟩ ?_) ?_
  · rintro _ ⟨f, hf, rfl⟩
    dsimp only
    rw [heval]
    exact (abs_real_inner_le_norm f v).trans (mul_le_of_le_one_left (norm_nonneg v) hf)
  · by_cases hv : v = 0
    · rw [hv, norm_zero]
      exact le_csSup hbnd ⟨0, by simp, by simp⟩
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set f : CenteredPowerSpace hϕ α := ‖v‖⁻¹ • v
      have hf1 : ‖f‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hval : |∫ x, R.evalFun f x ∂μ - ∫ x, R.evalFun f x ∂ν| = ‖v‖ := by
        rw [heval, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul, abs_of_pos hpos]
      rw [← hval]
      exact le_csSup hbnd ⟨f, hf1, rfl⟩

theorem sSup_abs_integral_sub_eq_mmd {μ ν : Measure X}
    (hμ : Integrable R.representer μ) (hν : Integrable R.representer ν) :
    sSup ((fun f : CenteredPowerSpace hϕ α ↦
        |∫ x, R.evalFun f x ∂μ - ∫ x, R.evalFun f x ∂ν|) '' {f | ‖f‖ ≤ 1}) =
      mmd R.representer μ ν := by
  rw [R.sSup_abs_integral_sub_eq_norm hμ hν, mmd_eq_norm_meanEmbedding_sub hμ hν]
  rfl

theorem sSup_abs_integral_sub_eq_norm_dualScale {μ ν : Measure X}
    (hμ : Integrable R.representer μ) (hν : Integrable R.representer ν) :
    sSup ((fun f : CenteredPowerSpace hϕ α ↦
        |∫ x, R.evalFun f x ∂μ - ∫ x, R.evalFun f x ∂ν|) '' {f | ‖f‖ ≤ 1}) =
      ‖(dualScaleIso hϕ α).symm
        (∫ x, R.representer x ∂μ - ∫ x, R.representer x ∂ν).preimage‖ := by
  rw [R.sSup_abs_integral_sub_eq_norm hμ hν, (dualScaleIso hϕ α).symm.norm_map]
  rfl

end PowerSpaceRealization

end PowerSpaceRealization

/-! #### In-module non-degenerate witness on a two-point space -/

section ConcreteWitness

/-- Symmetric Bernoulli probability measure on `Bool` for the in-module witness. -/
def boolUniformMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

instance instIsProbabilityMeasureBoolUniform :
    IsProbabilityMeasure boolUniformMeasure := by
  dsimp [boolUniformMeasure]; infer_instance

/-- Centered parity feature map $b \mapsto \pm 1$ on `Bool`. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Square-integrability of `boolSign` under `boolUniformMeasure`. -/
theorem memLp_boolSign : MemLp boolSign 2 boolUniformMeasure :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (.of_forall fun b ↦ by cases b <;> simp [boolSign])

private lemma integral_boolUniform (g : Bool → ℝ) :
    ∫ b : Bool, g b ∂boolUniformMeasure = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  dsimp [boolUniformMeasure]
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num

private lemma centeredFeature_boolSign (b : Bool) :
    centeredFeature boolUniformMeasure boolSign b = boolSign b := by
  have hm : meanEmbedding boolSign boolUniformMeasure = 0 := by
    rw [meanEmbedding_def, integral_boolUniform]
    simp [boolSign]
  rw [centeredFeature_apply, hm, sub_zero]

private lemma centeredIntegralOp_boolSign_eq_id :
    centeredIntegralOp memLp_boolSign =
      ContinuousLinearMap.id ℝ (centeredL2 boolUniformMeasure) := by
  ext1 f; apply Subtype.ext; rw [Lp.ext_iff]
  have hf_int : ∫ b : Bool, (f.1 : Bool → ℝ) b ∂boolUniformMeasure = 0 :=
    mem_centeredL2_iff.mp f.2
  rw [integral_boolUniform] at hf_int
  have hneg : (f.1 : Bool → ℝ) false = -((f.1 : Bool → ℝ) true) := by linarith
  have hadj : (centeredFeatureOp memLp_boolSign).adjoint f = (f.1 : Bool → ℝ) true := by
    rw [adjoint_centeredFeatureOp_eq_integral_smul memLp_boolSign f, integral_boolUniform]
    simp only [smul_eq_mul, boolSign, Bool.false_eq_true, ↓reduceIte, mul_one, hneg]
    ring
  rw [centeredIntegralOp_apply, hadj, ContinuousLinearMap.id_apply]
  filter_upwards [coeFn_centeredFeatureOp memLp_boolSign ((f.1 : Bool → ℝ) true)] with b hb
  rw [hb, centeredFeature_boolSign]
  cases b <;> simp [boolSign, hneg]

private lemma centeredEffectiveOp_boolSign_eq_id :
    centeredEffectiveOp memLp_boolSign =
      ContinuousLinearMap.id ℝ (centeredEffectiveSubspace memLp_boolSign) := by
  ext1 f; apply Subtype.ext
  rw [coe_centeredEffectiveOp_apply, centeredIntegralOp_boolSign_eq_id, id_apply]
  rfl

private lemma centeredEffectiveScaleOp_boolSign_eq_id (α : ℝ) :
    centeredEffectiveScaleOp memLp_boolSign α =
      ContinuousLinearMap.id ℝ (centeredEffectiveSubspace memLp_boolSign) := by
  rw [centeredEffectiveScaleOp_def, centeredEffectiveOp_boolSign_eq_id, ← one_def,
    ← map_one (algebraMap ℝ (centeredEffectiveSubspace memLp_boolSign →L[ℝ]
      centeredEffectiveSubspace memLp_boolSign)),
    cfc_algebraMap (R := ℝ), Real.one_rpow, map_one, one_def]

private def boolParityRep (α : ℝ) (x : Bool) :
    CenteredPowerSpace memLp_boolSign α :=
  scaleIsoPos memLp_boolSign α
    ⟨centeredFeatureOp memLp_boolSign (boolSign x),
      centeredFeatureOp_mem_centeredEffectiveSubspace memLp_boolSign _⟩

/-- Non-degenerate concrete `PowerSpaceRealization` witness on `Bool` under the symmetric
Bernoulli measure with centered feature map $b \mapsto \pm 1$. -/
def boolParityRealization (α : ℝ) :
    PowerSpaceRealization memLp_boolSign α where
  representer := boolParityRep α
  evalFun f x := ⟪f, boolParityRep α x⟫_ℝ
  stronglyMeasurable_representer := by
    have heq : boolParityRep α = fun b : Bool ↦
        if b ∈ ({true} : Set Bool) then boolParityRep α true else boolParityRep α false := by
      ext b; cases b <;> simp
    rw [heq]
    exact stronglyMeasurable_const.ite (measurableSet_singleton true) stronglyMeasurable_const
  evalFun_eq_inner _ _ := rfl
  coeFn_toCenteredL2_ae_eq f := by
    have hf_eq : f.toCenteredL2 = (f.preimage : centeredL2 boolUniformMeasure) := by
      rw [CenteredPowerSpace.toCenteredL2_def, CenteredPowerSpace.toEffectiveSubspace_def,
        centeredEffectiveScaleOp_boolSign_eq_id, id_apply]
    have hf_int : ∫ b : Bool, ((f.toCenteredL2 : centeredL2 boolUniformMeasure) :
        Lp ℝ 2 boolUniformMeasure) b ∂boolUniformMeasure = 0 :=
      mem_centeredL2_iff.mp f.toCenteredL2.2
    rw [integral_boolUniform] at hf_int
    have hneg : ((f.toCenteredL2 : centeredL2 boolUniformMeasure) :
        Lp ℝ 2 boolUniformMeasure) false =
        -(((f.toCenteredL2 : centeredL2 boolUniformMeasure) :
          Lp ℝ 2 boolUniformMeasure) true) := by
      linarith
    refine .of_forall fun x ↦ ?_
    have hinn : ⟪f, boolParityRep α x⟫_ℝ =
        ⟪(f.toCenteredL2 : Lp ℝ 2 boolUniformMeasure),
          (centeredFeatureOp memLp_boolSign (boolSign x) : Lp ℝ 2 boolUniformMeasure)⟫_ℝ := by
      change ⟪f.preimage, ⟨centeredFeatureOp memLp_boolSign (boolSign x),
        centeredFeatureOp_mem_centeredEffectiveSubspace memLp_boolSign _⟩⟫_ℝ = _
      rw [Submodule.coe_inner, hf_eq]
      rfl
    dsimp only
    rw [hinn, L2.inner_def]
    have hcongr : (fun y : Bool ↦ ⟪((f.toCenteredL2 : centeredL2 boolUniformMeasure) :
          Lp ℝ 2 boolUniformMeasure) y,
          ((centeredFeatureOp memLp_boolSign (boolSign x) : centeredL2 boolUniformMeasure) :
          Lp ℝ 2 boolUniformMeasure) y⟫_ℝ) =ᵐ[boolUniformMeasure]
        fun y : Bool ↦ ((f.toCenteredL2 : centeredL2 boolUniformMeasure) :
          Lp ℝ 2 boolUniformMeasure) y * (boolSign x * boolSign y) := by
      filter_upwards [coeFn_centeredFeatureOp memLp_boolSign (boolSign x)] with y hy
      rw [hy, centeredFeature_boolSign]
      simp [RCLike.inner_apply, mul_comm, mul_assoc]
    rw [integral_congr_ae hcongr, integral_boolUniform]
    cases x <;> simp [boolSign, hneg] <;> ring

theorem norm_boolParityRealization_representer (α : ℝ) (x : Bool) :
    ‖(boolParityRealization α).representer x‖ = 1 := by
  have hnorm : ‖(boolParityRealization α).representer x‖ =
      ‖(centeredFeatureOp memLp_boolSign (boolSign x) : Lp ℝ 2 boolUniformMeasure)‖ := by
    change ‖boolParityRep α x‖ = _
    rw [boolParityRep, norm_scaleIsoPos]
    rfl
  rw [hnorm]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (fun y : Bool ↦ ⟪((centeredFeatureOp memLp_boolSign (boolSign x) :
        centeredL2 boolUniformMeasure) : Lp ℝ 2 boolUniformMeasure) y,
        ((centeredFeatureOp memLp_boolSign (boolSign x) : centeredL2 boolUniformMeasure) :
        Lp ℝ 2 boolUniformMeasure) y⟫_ℝ) =ᵐ[boolUniformMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [coeFn_centeredFeatureOp memLp_boolSign (boolSign x)] with y hy
    rw [hy, centeredFeature_boolSign]
    cases x <;> cases y <;> simp [boolSign]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

end ConcreteWitness

/-! ### 2. Compatible level-one / power-space realizations -/

section CompatibleRealization

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H}
  {hϕ : MemLp ϕ 2 π}

/-- Pointwise compatibility of a power-space realization `R : PowerSpaceRealization hϕ α`
($\alpha \in (0, 1]$) with the centered feature map $\overline{\phi}$:
$f_{\iota_\alpha h}(x) = \langle h, \overline{\phi}(x) \rangle_{\mathcal{H}}$ for all $h, x$. -/
@[expose]
def IsCompatiblePowerRealization {α : ℝ} (R : PowerSpaceRealization hϕ α)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : Prop :=
  ∀ (h : H) (x : X), R.evalFun (featureInPowerSpace hϕ hα0 hα1 h) x = ⟪h, centeredFeature π ϕ x⟫_ℝ

theorem isCompatiblePowerRealization_def {α : ℝ} (R : PowerSpaceRealization hϕ α)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsCompatiblePowerRealization R hα0 hα1 =
      (∀ (h : H) (x : X),
        R.evalFun (featureInPowerSpace hϕ hα0 hα1 h) x = ⟪h, centeredFeature π ϕ x⟫_ℝ) := rfl

@[simp, grind =]
theorem isCompatiblePowerRealization_iff {α : ℝ} {R : PowerSpaceRealization hϕ α}
    {hα0 : 0 < α} {hα1 : α ≤ 1} :
    IsCompatiblePowerRealization R hα0 hα1 ↔
      ∀ (h : H) (x : X),
        R.evalFun (featureInPowerSpace hϕ hα0 hα1 h) x = ⟪h, centeredFeature π ϕ x⟫_ℝ :=
  Iff.rfl

/-- Under `IsCompatiblePowerRealization R hα0 hα1`, the centered feature map satisfies
$\overline{\phi}(x) = (\mathrm{featureInPowerSpace}\,h_\phi)^\ast(\overline{\phi}_\alpha(x))$. -/
theorem IsCompatiblePowerRealization.centeredFeature_eq_adjoint {α : ℝ}
    {R : PowerSpaceRealization hϕ α} {hα0 : 0 < α} {hα1 : α ≤ 1}
    (hcomp : IsCompatiblePowerRealization R hα0 hα1) (x : X) :
    centeredFeature π ϕ x = (featureInPowerSpace hϕ hα0 hα1).adjoint (R.representer x) := by
  apply ext_inner_left ℝ; intro h
  rw [adjoint_inner_right, ← R.evalFun_eq_inner, hcomp h x]

/-- Any continuous pointwise realization of a continuous feature map on a full-support measure
space ($\mathrm{supp}(\pi) = X$) is automatically compatible with $\overline{\phi}$. -/
theorem IsCompatiblePowerRealization.of_continuous_isOpenPosMeasure [TopologicalSpace X]
    [π.IsOpenPosMeasure] {α : ℝ} (R : PowerSpaceRealization hϕ α)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hcϕ : Continuous ϕ)
    (hcR : ∀ f : CenteredPowerSpace hϕ α, Continuous (R.evalFun f)) :
    IsCompatiblePowerRealization R hα0 hα1 := by
  intro h x
  have hae : R.evalFun (featureInPowerSpace hϕ hα0 hα1 h) =ᵐ[π]
      fun y ↦ ⟪h, centeredFeature π ϕ y⟫_ℝ := by
    refine (R.coeFn_toCenteredL2_ae_eq _).symm.trans ?_
    rw [toCenteredL2_featureInPowerSpace]
    exact coeFn_centeredFeatureOp hϕ h
  have hc_rhs : Continuous fun y ↦ ⟪h, centeredFeature π ϕ y⟫_ℝ :=
    (innerSL ℝ h).continuous.comp (hcϕ.sub continuous_const)
  have heq := (Continuous.ae_eq_iff_eq π (hcR _) hc_rhs).mp hae
  exact congrFun heq x

/-- Under `IsCompatiblePowerRealization`, the original centered feature map takes values
orthogonal to $\ker(\overline{S}_\phi)$ ("no component invisible in $L^2(\pi)$ yet visible
pointwise"). -/
theorem IsCompatiblePowerRealization.range_centeredFeature_subset_orthogonal_ker {α : ℝ}
    {R : PowerSpaceRealization hϕ α} {hα0 : 0 < α} {hα1 : α ≤ 1}
    (hcomp : IsCompatiblePowerRealization R hα0 hα1) :
    Set.range (centeredFeature π ϕ) ⊆ (LinearMap.ker (centeredFeatureOp hϕ).toLinearMap)ᗮ := by
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro h hh
  rw [LinearMap.mem_ker, coe_coe] at hh
  have hzero : featureInPowerSpace hϕ hα0 hα1 h = 0 :=
    CenteredPowerSpace.injective_toCenteredL2 <| by
      rw [toCenteredL2_featureInPowerSpace, hh, CenteredPowerSpace.toCenteredL2_zero]
  rw [← hcomp h x, hzero, R.evalFun_zero]

/-- On a full-support measure space, continuity of $\phi$ guarantees that
$\mathrm{range}(\overline{\phi}) \subseteq \ker(\overline{S}_\phi)^\perp$. -/
theorem range_centeredFeature_subset_orthogonal_ker_of_continuous [TopologicalSpace X]
    [π.IsOpenPosMeasure] (hϕ : MemLp ϕ 2 π) (hcϕ : Continuous ϕ) :
    Set.range (centeredFeature π ϕ) ⊆ (LinearMap.ker (centeredFeatureOp hϕ).toLinearMap)ᗮ := by
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro h hh
  rw [LinearMap.mem_ker, coe_coe] at hh
  have hae : (fun y ↦ ⟪h, centeredFeature π ϕ y⟫_ℝ) =ᵐ[π] (0 : X → ℝ) := by
    refine (coeFn_centeredFeatureOp hϕ h).symm.trans ?_
    rw [hh]
    exact Lp.coeFn_zero ℝ 2 π
  have hc : Continuous fun y ↦ ⟪h, centeredFeature π ϕ y⟫_ℝ :=
    (innerSL ℝ h).continuous.comp (hcϕ.sub continuous_const)
  have heq := (Continuous.ae_eq_iff_eq π hc continuous_const).mp hae
  exact congrFun heq x

private lemma adjoint_featureInPowerSpace_one_apply (hϕ : MemLp ϕ 2 π)
    (f : CenteredPowerSpace hϕ 1) :
    (featureInPowerSpace hϕ zero_lt_one le_rfl).adjoint f =
      centeredPolarIsometry hϕ f.preimage := by
  apply ext_inner_left ℝ; intro h
  rw [adjoint_inner_right]
  change ⟪(featureInPowerSpace hϕ zero_lt_one le_rfl h).preimage, f.preimage⟫_ℝ = _
  rw [preimage_featureInPowerSpace, sub_self, centeredEffectiveScaleOp_zero, id_apply,
    adjoint_inner_left]
  rfl

private lemma featureInPowerSpace_one_comp_adjoint (hϕ : MemLp ϕ 2 π)
    (f : CenteredPowerSpace hϕ 1) :
    featureInPowerSpace hϕ zero_lt_one le_rfl
      ((featureInPowerSpace hϕ zero_lt_one le_rfl).adjoint f) = f := by
  rw [adjoint_featureInPowerSpace_one_apply]
  apply CenteredPowerSpace.ext
  rw [preimage_featureInPowerSpace, sub_self, centeredEffectiveScaleOp_zero, id_apply]
  apply ext_inner_left ℝ; intro g
  rw [adjoint_inner_right]
  exact (centeredPolarIsometry hϕ).inner_map_map g f.preimage

private lemma norm_featureInPowerSpace_one_le (hϕ : MemLp ϕ 2 π) :
    ‖featureInPowerSpace hϕ zero_lt_one le_rfl‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun h ↦ ?_
  have h1 := norm_featureInPowerSpace_apply_le hϕ zero_lt_one le_rfl h
  simpa only [sub_self, zero_div, Real.rpow_zero] using h1

/-- At level $\alpha = 1$, a compatible pointwise realization recovers $\overline{\phi}_1$ as the
forward image `featureInPowerSpace hϕ zero_lt_one le_rfl (centeredFeature π ϕ x)`. -/
theorem IsCompatiblePowerRealization.featureInPowerSpace_one_centeredFeature
    {R : PowerSpaceRealization hϕ 1} (hcomp : IsCompatiblePowerRealization R zero_lt_one le_rfl)
    (x : X) :
    featureInPowerSpace hϕ zero_lt_one le_rfl (centeredFeature π ϕ x) = R.representer x := by
  rw [hcomp.centeredFeature_eq_adjoint x, featureInPowerSpace_one_comp_adjoint]

/-- **Level-1 MMD equality (`eq:mmd-one-original-feature`)**: under a compatible level-$1$
realization, $\mathrm{MMD}_1(\mu, \nu) = \mathrm{MMD}_\phi(\mu, \nu)$ for all probability measures
with integrable embeddings. -/
theorem IsCompatiblePowerRealization.mmd_one_eq_mmd {R : PowerSpaceRealization hϕ 1}
    (hcomp : IsCompatiblePowerRealization R zero_lt_one le_rfl)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμR : Integrable R.representer μ) (hνR : Integrable R.representer ν)
    (hμϕ : Integrable ϕ μ) (hνϕ : Integrable ϕ ν) :
    mmd R.representer μ ν = mmd ϕ μ ν := by
  have hμc : Integrable (centeredFeature π ϕ) μ := hμϕ.sub (integrable_const _)
  have hνc : Integrable (centeredFeature π ϕ) ν := hνϕ.sub (integrable_const _)
  have hle1 : mmd ϕ μ ν ≤ mmd R.representer μ ν := by
    rw [← mmd_centeredFeature π hμϕ hνϕ]
    have hfun : centeredFeature π ϕ =
        fun x ↦ (featureInPowerSpace hϕ zero_lt_one le_rfl).adjoint (R.representer x) + 0 := by
      ext x; rw [add_zero, hcomp.centeredFeature_eq_adjoint x]
    rw [hfun]
    refine (mmd_affine_le (featureInPowerSpace hϕ zero_lt_one le_rfl).adjoint 0 hμR hνR).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_left (mmd_nonneg _ _ _) (norm_featureInPowerSpace_one_le hϕ)
  have hle2 : mmd R.representer μ ν ≤ mmd ϕ μ ν := by
    rw [← mmd_centeredFeature π hμϕ hνϕ]
    have hfun : R.representer =
        fun x ↦ featureInPowerSpace hϕ zero_lt_one le_rfl (centeredFeature π ϕ x) + 0 := by
      ext x; rw [add_zero, hcomp.featureInPowerSpace_one_centeredFeature x]
    rw [hfun]
    refine (mmd_affine_le (featureInPowerSpace hϕ zero_lt_one le_rfl) 0 hμc hνc).trans ?_
    exact mul_le_of_le_one_left (mmd_nonneg _ _ _) (norm_featureInPowerSpace_one_le hϕ)
  exact le_antisymm hle2 hle1

theorem norm_featureInPowerSpace_le (hϕ : MemLp ϕ 2 π) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ‖featureInPowerSpace hϕ hα0 hα1‖ ≤ ‖centeredIntegralOp hϕ‖ ^ ((1 - α) / 2) :=
  opNorm_le_bound _ (Real.rpow_nonneg (norm_nonneg _) _)
    (norm_featureInPowerSpace_apply_le hϕ hα0 hα1)

/-- **Hilbert-scale MMD comparison bound (`hilbert_scale.tex:276-281`)**: for $\alpha \in (0, 1]$
and a compatible realization `R`, $\mathrm{MMD}_\phi(\mu, \nu) \le
\|\overline{L}_\phi\|^{(1 - \alpha)/2}\,\mathrm{MMD}_\alpha(\mu, \nu)$. -/
theorem IsCompatiblePowerRealization.mmd_le_norm_centeredIntegralOp_mul {α : ℝ}
    {R : PowerSpaceRealization hϕ α} {hα0 : 0 < α} {hα1 : α ≤ 1}
    (hcomp : IsCompatiblePowerRealization R hα0 hα1)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμR : Integrable R.representer μ) (hνR : Integrable R.representer ν)
    (hμϕ : Integrable ϕ μ) (hνϕ : Integrable ϕ ν) :
    mmd ϕ μ ν ≤ ‖centeredIntegralOp hϕ‖ ^ ((1 - α) / 2) * mmd R.representer μ ν := by
  rw [← mmd_centeredFeature π hμϕ hνϕ]
  have hfun : centeredFeature π ϕ =
      fun x ↦ (featureInPowerSpace hϕ hα0 hα1).adjoint (R.representer x) + 0 := by
    ext x; rw [add_zero, hcomp.centeredFeature_eq_adjoint x]
  rw [hfun]
  refine (mmd_affine_le (featureInPowerSpace hϕ hα0 hα1).adjoint 0 hμR hνR).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul_of_nonneg_right (norm_featureInPowerSpace_le hϕ hα0 hα1) (mmd_nonneg _ _ _)

/-- **Uniform feature-norm comparison bound (`hilbert_scale.tex:282-294`)**: if moreover
$\|\phi(x)\|_{\mathcal{H}} \le \kappa$ for all $x$, then
$\mathrm{MMD}_\phi(\mu, \nu) \le \kappa^{1 - \alpha} \mathrm{MMD}_\alpha(\mu, \nu)$. -/
theorem IsCompatiblePowerRealization.mmd_le_rpow_mul {α κ : ℝ}
    {R : PowerSpaceRealization hϕ α} {hα0 : 0 < α} {hα1 : α ≤ 1}
    (hcomp : IsCompatiblePowerRealization R hα0 hα1) (hκ : 0 ≤ κ) (hbdd : ∀ x : X, ‖ϕ x‖ ≤ κ)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμR : Integrable R.representer μ) (hνR : Integrable R.representer ν)
    (hμϕ : Integrable ϕ μ) (hνϕ : Integrable ϕ ν) :
    mmd ϕ μ ν ≤ κ ^ (1 - α) * mmd R.representer μ ν := by
  refine (hcomp.mmd_le_norm_centeredIntegralOp_mul hμR hνR hμϕ hνϕ).trans ?_
  have hL : ‖centeredIntegralOp hϕ‖ ≤ κ ^ 2 := norm_centeredIntegralOp_le_sq_of_norm_le hϕ hbdd
  have hrpow : ‖centeredIntegralOp hϕ‖ ^ ((1 - α) / 2) ≤ κ ^ (1 - α) := by
    calc ‖centeredIntegralOp hϕ‖ ^ ((1 - α) / 2)
        ≤ (κ ^ 2) ^ ((1 - α) / 2) :=
          Real.rpow_le_rpow (norm_nonneg _) hL (div_nonneg (sub_nonneg.mpr hα1) zero_le_two)
      _ = κ ^ (1 - α) := by
          rw [← Real.rpow_natCast κ 2, ← Real.rpow_mul hκ, Nat.cast_two,
            mul_div_cancel₀ _ two_ne_zero]
  exact mul_le_mul_of_nonneg_right hrpow (mmd_nonneg _ _ _)

end CompatibleRealization

/-! ### 3. Hilbert-scale contraction (Assumption 3.12, Proposition 3.13, Corollary 3.16) -/

section HilbertScaleContraction

section Core

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- **Assumption 3.12 (Hilbert-scale contraction, `ass:hilbert-scale-gap`)**:
$\alpha \ge 0$, $\rho_\alpha \in [0, 1)$, $\sup_x \|\overline{\phi}_\alpha(x)\|_\alpha \le
\kappa_\alpha$, and the Markov operator preserves `R` as a bounded linear operator
$P_\alpha : \mathcal{E}_\alpha \toL[\mathbb{R}] \mathcal{E}_\alpha$ with
$\|P_\alpha\| \le \rho_\alpha$. -/
@[expose]
def IsHilbertScaleContracted (P : Kernel X X) (π : Measure X) [IsProbabilityMeasure π]
    {ϕ : X → H} (hϕ : MemLp ϕ 2 π) (α : ℝ) (R : PowerSpaceRealization hϕ α)
    (ρ_α κ_α : ℝ) : Prop :=
  0 ≤ α ∧ 0 ≤ ρ_α ∧ ρ_α < 1 ∧ 0 ≤ κ_α ∧ (∀ x : X, ‖R.representer x‖ ≤ κ_α) ∧
    ∃ P_α : CenteredPowerSpace hϕ α →L[ℝ] CenteredPowerSpace hϕ α,
      ‖P_α‖ ≤ ρ_α ∧
        ∀ (f : CenteredPowerSpace hϕ α) (x : X), R.evalFun (P_α f) x = ∫ x', R.evalFun f x' ∂(P x)

theorem isHilbertScaleContracted_def (P : Kernel X X) (π : Measure X) [IsProbabilityMeasure π]
    {ϕ : X → H} (hϕ : MemLp ϕ 2 π) (α : ℝ) (R : PowerSpaceRealization hϕ α) (ρ_α κ_α : ℝ) :
    IsHilbertScaleContracted P π hϕ α R ρ_α κ_α =
      (0 ≤ α ∧ 0 ≤ ρ_α ∧ ρ_α < 1 ∧ 0 ≤ κ_α ∧ (∀ x : X, ‖R.representer x‖ ≤ κ_α) ∧
        ∃ P_α : CenteredPowerSpace hϕ α →L[ℝ] CenteredPowerSpace hϕ α,
          ‖P_α‖ ≤ ρ_α ∧
            ∀ (f : CenteredPowerSpace hϕ α) (x : X),
              R.evalFun (P_α f) x = ∫ x', R.evalFun f x' ∂(P x)) := rfl

@[simp, grind =]
theorem isHilbertScaleContracted_iff {P : Kernel X X} {π : Measure X} [IsProbabilityMeasure π]
    {ϕ : X → H} {hϕ : MemLp ϕ 2 π} {α : ℝ} {R : PowerSpaceRealization hϕ α}
    {ρ_α κ_α : ℝ} :
    IsHilbertScaleContracted P π hϕ α R ρ_α κ_α ↔
      0 ≤ α ∧ 0 ≤ ρ_α ∧ ρ_α < 1 ∧ 0 ≤ κ_α ∧ (∀ x : X, ‖R.representer x‖ ≤ κ_α) ∧
        ∃ P_α : CenteredPowerSpace hϕ α →L[ℝ] CenteredPowerSpace hϕ α,
          ‖P_α‖ ≤ ρ_α ∧
            ∀ (f : CenteredPowerSpace hϕ α) (x : X),
              R.evalFun (P_α f) x = ∫ x', R.evalFun f x' ∂(P x) :=
  Iff.rfl

end Core

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H}
  {hϕ : MemLp ϕ 2 π}

/-- **Adjoint pushforward identity (`hilbert_scale.tex:212-226`)**: if $P_\alpha$ implements the
Markov kernel $P$ pointwise on `R`, then $P_\alpha^\ast m_{\overline{\phi}_\alpha}(\mu) =
m_{\overline{\phi}_\alpha}(\mu P)$. -/
theorem PowerSpaceRealization.adjoint_meanEmbedding {α : ℝ} (R : PowerSpaceRealization hϕ α)
    (P : Kernel X X) (P_α : CenteredPowerSpace hϕ α →L[ℝ] CenteredPowerSpace hϕ α)
    (hmarkov : ∀ (f : CenteredPowerSpace hϕ α) (x : X),
      R.evalFun (P_α f) x = ∫ x', R.evalFun f x' ∂(P x))
    {μ : Measure X} (hμ : Integrable R.representer μ) (hPμ : Integrable R.representer (P ∘ₘ μ)) :
    P_α.adjoint (meanEmbedding R.representer μ) = meanEmbedding R.representer (P ∘ₘ μ) := by
  apply ext_inner_left ℝ; intro f
  rw [adjoint_inner_right, meanEmbedding_def, meanEmbedding_def,
    ← integral_inner (𝕜 := ℝ) hμ (P_α f), ← integral_inner (𝕜 := ℝ) hPμ f,
    integral_congr_ae (.of_forall fun x ↦ (R.evalFun_eq_inner (P_α f) x).symm),
    integral_congr_ae (.of_forall fun x ↦ (R.evalFun_eq_inner f x).symm)]
  have hint_const : Integrable (R.evalFun f) ((P ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact R.integrable_evalFun_of_integrable hPμ f
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint_const, Kernel.const_apply]
  exact integral_congr_ae (.of_forall fun x ↦ hmarkov f x)

/-- Adjoint pushforward identity under `IsHilbertScaleContracted` for any finite measure $\mu$. -/
theorem IsHilbertScaleContracted.adjoint_meanEmbedding {P : Kernel X X} [IsMarkovKernel P]
    {α : ℝ} {R : PowerSpaceRealization hϕ α} {κ_α : ℝ}
    {P_α : CenteredPowerSpace hϕ α →L[ℝ] CenteredPowerSpace hϕ α}
    (hbdd : ∀ x : X, ‖R.representer x‖ ≤ κ_α)
    (hmarkov : ∀ (f : CenteredPowerSpace hϕ α) (x : X),
      R.evalFun (P_α f) x = ∫ x', R.evalFun f x' ∂(P x))
    (μ : Measure X) [IsFiniteMeasure μ] :
    P_α.adjoint (meanEmbedding R.representer μ) = meanEmbedding R.representer (P ∘ₘ μ) :=
  R.adjoint_meanEmbedding P P_α hmarkov (R.integrable_representer_of_norm_le hbdd)
    (R.integrable_representer_of_norm_le hbdd)

/-- **One-step $\mathrm{MMD}_\alpha$ contraction (`hilbert_scale.tex:260-264`)**:
$\mathrm{MMD}_\alpha(\mu P, \nu P) \le \rho_\alpha\,\mathrm{MMD}_\alpha(\mu, \nu)$. -/
theorem IsHilbertScaleContracted.mmd_comp_le {P : Kernel X X} [IsMarkovKernel P]
    {α : ℝ} {R : PowerSpaceRealization hϕ α} {ρ_α κ_α : ℝ}
    (hcon : IsHilbertScaleContracted P π hϕ α R ρ_α κ_α)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mmd R.representer (P ∘ₘ μ) (P ∘ₘ ν) ≤ ρ_α * mmd R.representer μ ν := by
  obtain ⟨-, -, -, -, hbdd, P_α, hPα_norm, hmarkov⟩ := hcon
  have hμ : Integrable R.representer μ := R.integrable_representer_of_norm_le hbdd
  have hν : Integrable R.representer ν := R.integrable_representer_of_norm_le hbdd
  have hPμ : Integrable R.representer (P ∘ₘ μ) := R.integrable_representer_of_norm_le hbdd
  have hPν : Integrable R.representer (P ∘ₘ ν) := R.integrable_representer_of_norm_le hbdd
  rw [mmd_eq_norm_meanEmbedding_sub hPμ hPν, mmd_eq_norm_meanEmbedding_sub hμ hν,
    ← R.adjoint_meanEmbedding P P_α hmarkov hμ hPμ,
    ← R.adjoint_meanEmbedding P P_α hmarkov hν hPν, ← map_sub]
  refine (P_α.adjoint.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul_of_nonneg_right hPα_norm (norm_nonneg _)

/-- **Proposition 3.13 (Part 1, `prop:mmd-alpha-bound`, `eq:mmd-alpha-decay`)**:
Hilbert-scale contraction implies uniform geometric $\mathrm{MMD}_\alpha$ relaxation with
constant $\kappa_\alpha$ and contraction factor $\rho_\alpha$. -/
theorem IsHilbertScaleContracted.isUniformMMDRelaxed {P : Kernel X X} [IsMarkovKernel P]
    (hπ : P.Invariant π) {α : ℝ} {R : PowerSpaceRealization hϕ α} {ρ_α κ_α : ℝ}
    (hcon : IsHilbertScaleContracted P π hϕ α R ρ_α κ_α) :
    IsUniformMMDRelaxed P π R.representer κ_α ρ_α := by
  have hstep := fun (μ : Measure X) [IsProbabilityMeasure μ] ↦ hcon.mmd_comp_le μ π
  obtain ⟨-, hρ₀, hρ₁, hκ, hbdd, -, -, -⟩ := hcon
  have hπ_int : Integrable R.representer π := R.integrable_representer_of_norm_le hbdd
  refine IsUniformMMDRelaxed.of_norm_le R.stronglyMeasurable_representer hbdd hκ hρ₀ hρ₁ ?_
  intro n x
  induction n with
  | zero =>
    simpa only [pow_zero, Kernel.one_def, Kernel.id_apply, mul_one,
      R.mmd_representer_dirac_pi hπ_int x] using hbdd x
  | succ n ih =>
    have hsucc : (P ^ (n + 1)) x = P ∘ₘ ((P ^ n) x) := by
      rw [Nat.add_comm n 1, pow_add, pow_one]; rfl
    have hinv : mmd R.representer (P ∘ₘ ((P ^ n) x)) π ≤ ρ_α * mmd R.representer ((P ^ n) x) π := by
      simpa only [hπ.def] using hstep ((P ^ n) x)
    calc mmd R.representer ((P ^ (n + 1)) x) π
        = mmd R.representer (P ∘ₘ ((P ^ n) x)) π := by rw [hsucc]
      _ ≤ ρ_α * mmd R.representer ((P ^ n) x) π := hinv
      _ ≤ ρ_α * (κ_α * ρ_α ^ n) := mul_le_mul_of_nonneg_left ih hρ₀
      _ = κ_α * ρ_α ^ (n + 1) := by rw [pow_succ']; ring

/-- **Proposition 3.13 (Part 1, arbitrary initializations)**: for every $n \in \mathbb{N}$ and
probability measure $\mu$, $\mathrm{MMD}_\alpha(\mu P^n, \pi) \le \kappa_\alpha \rho_\alpha^n$. -/
theorem IsHilbertScaleContracted.mmd_pow_comp_le {P : Kernel X X} [IsMarkovKernel P]
    (hπ : P.Invariant π) {α : ℝ} {R : PowerSpaceRealization hϕ α} {ρ_α κ_α : ℝ}
    (hcon : IsHilbertScaleContracted P π hϕ α R ρ_α κ_α)
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    mmd R.representer ((P ^ n : Kernel X X) ∘ₘ μ) π ≤ κ_α * ρ_α ^ n :=
  (hcon.isUniformMMDRelaxed hπ).mmd_pow_comp_le R.stronglyMeasurable_representer μ n

/-- **Proposition 3.13 (Part 2)**: if $\alpha \in (0, 1]$, `R` is compatible with $\overline{\phi}$,
and $\|\phi(x)\|_{\mathcal{H}} \le \kappa$, then `P` satisfies uniform geometric
$\mathrm{MMD}_\phi$ relaxation with constant $\kappa^{1 - \alpha} \kappa_\alpha$ and rate
$\rho_\alpha$. -/
theorem IsHilbertScaleContracted.isUniformMMDRelaxed_feature {P : Kernel X X} [IsMarkovKernel P]
    (hπ : P.Invariant π) {α : ℝ} {R : PowerSpaceRealization hϕ α} {ρ_α κ_α κ : ℝ}
    (hcon : IsHilbertScaleContracted P π hϕ α R ρ_α κ_α)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hcomp : IsCompatiblePowerRealization R hα0 hα1)
    (hκ : 0 ≤ κ) (hϕ_meas : StronglyMeasurable ϕ) (hbdd : ∀ x : X, ‖ϕ x‖ ≤ κ) :
    IsUniformMMDRelaxed P π ϕ (κ ^ (1 - α) * κ_α) ρ_α := by
  have hrel := hcon.isUniformMMDRelaxed hπ
  obtain ⟨-, hρ₀, hρ₁, hκα, hbddR, -, -, -⟩ := hcon
  have hC : 0 ≤ κ ^ (1 - α) * κ_α := mul_nonneg (Real.rpow_nonneg hκ _) hκα
  refine IsUniformMMDRelaxed.of_norm_le hϕ_meas hbdd hC hρ₀ hρ₁ fun n x ↦ ?_
  have hR_pow : Integrable R.representer ((P ^ n) x) := R.integrable_representer_of_norm_le hbddR
  have hR_π : Integrable R.representer π := R.integrable_representer_of_norm_le hbddR
  have hϕ_pow : Integrable ϕ ((P ^ n) x) :=
    Integrable.of_bound hϕ_meas.aestronglyMeasurable κ (.of_forall hbdd)
  have hϕ_π : Integrable ϕ π := hϕ.integrable one_le_two
  calc mmd ϕ ((P ^ n) x) π
      ≤ κ ^ (1 - α) * mmd R.representer ((P ^ n) x) π :=
        hcomp.mmd_le_rpow_mul hκ hbdd hR_pow hR_π hϕ_pow hϕ_π
    _ ≤ κ ^ (1 - α) * (κ_α * ρ_α ^ n) :=
        mul_le_mul_of_nonneg_left (hrel.2.2.2.2.2 n x) (Real.rpow_nonneg hκ _)
    _ = κ ^ (1 - α) * κ_α * ρ_α ^ n := by ring

/-- **Proposition 3.13 (Part 2, arbitrary initializations)**: for every $n \in \mathbb{N}$ and
probability measure $\mu$, $\mathrm{MMD}_\phi(\mu P^n, \pi) \le
\kappa^{1 - \alpha} \kappa_\alpha \rho_\alpha^n$. -/
theorem IsHilbertScaleContracted.mmd_feature_pow_comp_le {P : Kernel X X} [IsMarkovKernel P]
    (hπ : P.Invariant π) {α : ℝ} {R : PowerSpaceRealization hϕ α} {ρ_α κ_α κ : ℝ}
    (hcon : IsHilbertScaleContracted P π hϕ α R ρ_α κ_α)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hcomp : IsCompatiblePowerRealization R hα0 hα1)
    (hκ : 0 ≤ κ) (hϕ_meas : StronglyMeasurable ϕ) (hbdd : ∀ x : X, ‖ϕ x‖ ≤ κ)
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    mmd ϕ ((P ^ n : Kernel X X) ∘ₘ μ) π ≤ κ ^ (1 - α) * κ_α * ρ_α ^ n :=
  (hcon.isUniformMMDRelaxed_feature hπ hα0 hα1 hcomp hκ hϕ_meas hbdd).mmd_pow_comp_le
    hϕ_meas μ n

/-! #### Corollary 3.16: Commuting Markov and feature operators -/

section CommutingMarkov

variable {P : Kernel X X} [IsMarkovKernel P] (hπ : P.Invariant π) (hϕ : MemLp ϕ 2 π)
  (hcomm : (centeredMarkovL2Op P hπ).comp (centeredIntegralOp hϕ) =
    (centeredIntegralOp hϕ).comp (centeredMarkovL2Op P hπ))

include hcomm in
/-- When `centeredMarkovL2Op P hπ` commutes with `centeredIntegralOp hϕ`, it leaves the closed
effective subspace $\mathcal{G} = \overline{\mathrm{Ran}(\overline{L}_\phi)}$ invariant. -/
theorem centeredMarkovL2Op_mem_centeredEffectiveSubspace {f : centeredL2 π}
    (hf : f ∈ centeredEffectiveSubspace hϕ) :
    centeredMarkovL2Op P hπ f ∈ centeredEffectiveSubspace hϕ := by
  let K : Submodule ℝ (centeredL2 π) :=
    (centeredEffectiveSubspace hϕ).comap (centeredMarkovL2Op P hπ).toLinearMap
  have hK_closed : IsClosed (K : Set (centeredL2 π)) := by
    change IsClosed ((centeredMarkovL2Op P hπ) ⁻¹'
      (centeredEffectiveSubspace hϕ : Set (centeredL2 π)))
    refine IsClosed.preimage (centeredMarkovL2Op P hπ).continuous ?_
    rw [centeredEffectiveSubspace_eq_topologicalClosure_range]
    exact Submodule.isClosed_topologicalClosure _
  have hrange : LinearMap.range (centeredIntegralOp hϕ).toLinearMap ≤ K := by
    rintro _ ⟨g, rfl⟩
    change centeredMarkovL2Op P hπ (centeredIntegralOp hϕ g) ∈ centeredEffectiveSubspace hϕ
    rw [← comp_apply, hcomm, comp_apply]
    exact centeredIntegralOp_mem_centeredEffectiveSubspace hϕ _
  have hsub : centeredEffectiveSubspace hϕ ≤ K := by
    rw [centeredEffectiveSubspace_eq_topologicalClosure_range]
    exact Submodule.topologicalClosure_minimal _ hrange hK_closed
  exact hsub hf

/-- Restriction $P|_{\mathcal{G}} : \mathcal{G} \toL[\mathbb{R}] \mathcal{G}$ of a commuting
centered Markov operator to the effective subspace $\mathcal{G}$. -/
@[expose]
def commutingEffectiveMarkovOp :
    centeredEffectiveSubspace hϕ →L[ℝ] centeredEffectiveSubspace hϕ :=
  ((centeredMarkovL2Op P hπ).comp (centeredEffectiveSubspace hϕ).subtypeL).codRestrict
    (centeredEffectiveSubspace hϕ)
    fun f ↦ centeredMarkovL2Op_mem_centeredEffectiveSubspace hπ hϕ hcomm f.2

@[simp, grind =]
theorem coe_commutingEffectiveMarkovOp_apply (f : centeredEffectiveSubspace hϕ) :
    (commutingEffectiveMarkovOp hπ hϕ hcomm f : centeredL2 π) = centeredMarkovL2Op P hπ f.1 := rfl

theorem commutingEffectiveMarkovOp_comm_centeredEffectiveOp :
    (commutingEffectiveMarkovOp hπ hϕ hcomm).comp (centeredEffectiveOp hϕ) =
      (centeredEffectiveOp hϕ).comp (commutingEffectiveMarkovOp hπ hϕ hcomm) := by
  ext1 f; apply Subtype.ext
  exact DFunLike.congr_fun hcomm f.1

theorem commutingEffectiveMarkovOp_comm_centeredEffectiveScaleOp (α : ℝ) :
    (commutingEffectiveMarkovOp hπ hϕ hcomm).comp (centeredEffectiveScaleOp hϕ α) =
      (centeredEffectiveScaleOp hϕ α).comp (commutingEffectiveMarkovOp hπ hϕ hcomm) := by
  have hcomm_mul : Commute (centeredEffectiveOp hϕ) (commutingEffectiveMarkovOp hπ hϕ hcomm) := by
    change (centeredEffectiveOp hϕ).comp (commutingEffectiveMarkovOp hπ hϕ hcomm) =
      (commutingEffectiveMarkovOp hπ hϕ hcomm).comp (centeredEffectiveOp hϕ)
    exact (commutingEffectiveMarkovOp_comm_centeredEffectiveOp hπ hϕ hcomm).symm
  have hcfc := hcomm_mul.cfc_real (fun t : ℝ ↦ t ^ (max α 0 / 2))
  change (centeredEffectiveScaleOp hϕ α).comp (commutingEffectiveMarkovOp hπ hϕ hcomm) =
    (commutingEffectiveMarkovOp hπ hϕ hcomm).comp (centeredEffectiveScaleOp hϕ α) at hcfc
  exact hcfc.symm

/-- Induced bounded operator $P_\alpha : \mathcal{E}_\alpha \toL[\mathbb{R}] \mathcal{E}_\alpha$
acting on preimages via `commutingEffectiveMarkovOp`. -/
@[expose]
def commutingPowerSpaceMarkovOp (α : ℝ) :
    CenteredPowerSpace hϕ α →L[ℝ] CenteredPowerSpace hϕ α :=
  (scaleIsoPos hϕ α).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((commutingEffectiveMarkovOp hπ hϕ hcomm).comp
      (scaleIsoPos hϕ α).symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp, grind =]
theorem preimage_commutingPowerSpaceMarkovOp (α : ℝ) (f : CenteredPowerSpace hϕ α) :
    (commutingPowerSpaceMarkovOp hπ hϕ hcomm α f).preimage =
      commutingEffectiveMarkovOp hπ hϕ hcomm f.preimage := rfl

theorem toEffectiveSubspace_commutingPowerSpaceMarkovOp (α : ℝ)
    (f : CenteredPowerSpace hϕ α) :
    (commutingPowerSpaceMarkovOp hπ hϕ hcomm α f).toEffectiveSubspace =
      commutingEffectiveMarkovOp hπ hϕ hcomm f.toEffectiveSubspace := by
  rw [CenteredPowerSpace.toEffectiveSubspace_def, preimage_commutingPowerSpaceMarkovOp,
    CenteredPowerSpace.toEffectiveSubspace_def, ← comp_apply,
    ← commutingEffectiveMarkovOp_comm_centeredEffectiveScaleOp, comp_apply]

@[simp, grind =]
theorem toCenteredL2_commutingPowerSpaceMarkovOp (α : ℝ) (f : CenteredPowerSpace hϕ α) :
    (commutingPowerSpaceMarkovOp hπ hϕ hcomm α f).toCenteredL2 =
      centeredMarkovL2Op P hπ f.toCenteredL2 := by
  rw [CenteredPowerSpace.toCenteredL2_def, toEffectiveSubspace_commutingPowerSpaceMarkovOp,
    coe_commutingEffectiveMarkovOp_apply, CenteredPowerSpace.toCenteredL2_def]

/-- **Corollary 3.16 norm identity (`eq:commuting-scale-contraction`)**:
$\|P_\alpha\|_{\mathcal{E}_\alpha} = \|P|_{\mathcal{G}}\|_{\mathcal{G}}$. -/
theorem norm_commutingPowerSpaceMarkovOp (α : ℝ) :
    ‖commutingPowerSpaceMarkovOp hπ hϕ hcomm α‖ =
      ‖commutingEffectiveMarkovOp hπ hϕ hcomm‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    change ‖(commutingPowerSpaceMarkovOp hπ hϕ hcomm α f).preimage‖ ≤ _
    rw [preimage_commutingPowerSpaceMarkovOp]
    exact (commutingEffectiveMarkovOp hπ hϕ hcomm).le_opNorm f.preimage
  · refine opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    have hle := (commutingPowerSpaceMarkovOp hπ hϕ hcomm α).le_opNorm (scaleIsoPos hϕ α g)
    change ‖(commutingPowerSpaceMarkovOp hπ hϕ hcomm α (scaleIsoPos hϕ α g)).preimage‖ ≤
      ‖commutingPowerSpaceMarkovOp hπ hϕ hcomm α‖ * ‖(scaleIsoPos hϕ α g).preimage‖ at hle
    simpa only [preimage_commutingPowerSpaceMarkovOp, preimage_scaleIsoPos] using hle

theorem norm_commutingEffectiveMarkovOp_le :
    ‖commutingEffectiveMarkovOp hπ hϕ hcomm‖ ≤ markovSpectralRadius P hπ := by
  refine opNorm_le_bound _ (markovSpectralRadius_nonneg P hπ) fun g ↦ ?_
  change ‖(commutingEffectiveMarkovOp hπ hϕ hcomm g : centeredL2 π)‖ ≤ _
  rw [coe_commutingEffectiveMarkovOp_apply, markovSpectralRadius_def]
  exact (centeredMarkovL2Op P hπ).le_opNorm g.1

theorem norm_commutingPowerSpaceMarkovOp_le (α : ℝ) :
    ‖commutingPowerSpaceMarkovOp hπ hϕ hcomm α‖ ≤ markovSpectralRadius P hπ :=
  (norm_commutingPowerSpaceMarkovOp hπ hϕ hcomm α).symm ▸
    norm_commutingEffectiveMarkovOp_le hπ hϕ hcomm

theorem norm_commutingEffectiveMarkovOp_eq_of_eq_top
    (htop : centeredEffectiveSubspace hϕ = ⊤) :
    ‖commutingEffectiveMarkovOp hπ hϕ hcomm‖ = markovSpectralRadius P hπ := by
  refine le_antisymm (norm_commutingEffectiveMarkovOp_le hπ hϕ hcomm) ?_
  rw [markovSpectralRadius_def]
  refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  let g : centeredEffectiveSubspace hϕ := ⟨f, htop ▸ Submodule.mem_top⟩
  have hle := (commutingEffectiveMarkovOp hπ hϕ hcomm).le_opNorm g
  change ‖centeredMarkovL2Op P hπ f‖ ≤ _ at hle
  exact hle

/-- **Corollary 3.16 equality when $\mathcal{G} = L_0^2(\pi)$**:
$\|P_\alpha\|_{\mathcal{E}_\alpha} = \rho$. -/
theorem norm_commutingPowerSpaceMarkovOp_eq_markovSpectralRadius (α : ℝ)
    (htop : centeredEffectiveSubspace hϕ = ⊤) :
    ‖commutingPowerSpaceMarkovOp hπ hϕ hcomm α‖ = markovSpectralRadius P hπ :=
  (norm_commutingPowerSpaceMarkovOp hπ hϕ hcomm α).trans
    (norm_commutingEffectiveMarkovOp_eq_of_eq_top hπ hϕ hcomm htop)

/-- **Corollary 3.16 (`cor:commuting-hilbert-scale`)** with contraction factor
$\rho_\alpha := \|P|_{\mathcal{G}}\| = \|P_\alpha\|_{\mathcal{E}_\alpha} \le \rho$. -/
theorem isHilbertScaleContracted_of_commuting {α κ_α : ℝ} (hα : 0 ≤ α)
    (R : PowerSpaceRealization hϕ α) (hκ : 0 ≤ κ_α) (hbdd : ∀ x : X, ‖R.representer x‖ ≤ κ_α)
    (hgap : markovSpectralRadius P hπ < 1)
    (hpres : ∀ (f : CenteredPowerSpace hϕ α) (x : X),
      R.evalFun (commutingPowerSpaceMarkovOp hπ hϕ hcomm α f) x = ∫ x', R.evalFun f x' ∂(P x)) :
    IsHilbertScaleContracted P π hϕ α R ‖commutingPowerSpaceMarkovOp hπ hϕ hcomm α‖ κ_α :=
  ⟨hα, norm_nonneg _,
    (norm_commutingPowerSpaceMarkovOp_le hπ hϕ hcomm α).trans_lt hgap,
    hκ, hbdd, commutingPowerSpaceMarkovOp hπ hϕ hcomm α, le_rfl, hpres⟩

/-- **Corollary 3.16 (`cor:commuting-hilbert-scale`)** stated directly with the ambient
$L^2(\pi)$ spectral radius $\rho = \mathrm{markovSpectralRadius}\,P\,h_\pi$. -/
theorem isHilbertScaleContracted_markovSpectralRadius_of_commuting {α κ_α : ℝ} (hα : 0 ≤ α)
    (R : PowerSpaceRealization hϕ α) (hκ : 0 ≤ κ_α) (hbdd : ∀ x : X, ‖R.representer x‖ ≤ κ_α)
    (hgap : markovSpectralRadius P hπ < 1)
    (hpres : ∀ (f : CenteredPowerSpace hϕ α) (x : X),
      R.evalFun (commutingPowerSpaceMarkovOp hπ hϕ hcomm α f) x = ∫ x', R.evalFun f x' ∂(P x)) :
    IsHilbertScaleContracted P π hϕ α R (markovSpectralRadius P hπ) κ_α :=
  ⟨hα, markovSpectralRadius_nonneg P hπ, hgap, hκ, hbdd,
    commutingPowerSpaceMarkovOp hπ hϕ hcomm α,
    norm_commutingPowerSpaceMarkovOp_le hπ hϕ hcomm α, hpres⟩

/-- **Feller + full-support pointwise preservation (`hilbert_scale.tex:369`)**: if
$\mathrm{supp}(\pi) = X$, every `R.evalFun f` is continuous, and $P$ maps `R.evalFun f` to a
continuous function, then `commutingPowerSpaceMarkovOp` satisfies the pointwise preservation
identity everywhere on $X$. -/
theorem commutingPowerSpaceMarkovOp_evalFun_eq_integral_of_continuous [TopologicalSpace X]
    [π.IsOpenPosMeasure] {α : ℝ} (R : PowerSpaceRealization hϕ α)
    (hcR : ∀ f : CenteredPowerSpace hϕ α, Continuous (R.evalFun f))
    (hcP : ∀ f : CenteredPowerSpace hϕ α, Continuous fun x ↦ ∫ x', R.evalFun f x' ∂(P x))
    (f : CenteredPowerSpace hϕ α) (x : X) :
    R.evalFun (commutingPowerSpaceMarkovOp hπ hϕ hcomm α f) x = ∫ x', R.evalFun f x' ∂(P x) := by
  have hae_comp : (R.evalFun f) =ᵐ[P ∘ₘ π]
      ((f.toCenteredL2 : centeredL2 π) : Lp ℝ 2 π) := by
    rw [hπ.def]; exact (R.coeFn_toCenteredL2_ae_eq f).symm
  have hae_int : (fun y ↦ ∫ x', ((f.toCenteredL2 : centeredL2 π) : Lp ℝ 2 π) x' ∂(P y)) =ᵐ[π]
      fun y ↦ ∫ x', R.evalFun f x' ∂(P y) := by
    filter_upwards [Measure.ae_ae_of_ae_comp hae_comp] with y hy
    exact integral_congr_ae (EventuallyEq.symm hy)
  have hae : R.evalFun (commutingPowerSpaceMarkovOp hπ hϕ hcomm α f) =ᵐ[π]
      fun y ↦ ∫ x', R.evalFun f x' ∂(P y) := by
    refine (R.coeFn_toCenteredL2_ae_eq _).symm.trans ?_
    rw [toCenteredL2_commutingPowerSpaceMarkovOp, coe_centeredMarkovL2Op_apply]
    exact (coeFn_markovL2Op P hπ f.toCenteredL2.1).trans hae_int
  have heq := (Continuous.ae_eq_iff_eq π (hcR _) (hcP f)).mp hae
  exact congrFun heq x

/-- Combined Corollary 3.16 under the Feller and full-support condition (`hilbert_scale.tex:369`).
-/
theorem isHilbertScaleContracted_of_commuting_continuous [TopologicalSpace X]
    [π.IsOpenPosMeasure] {α κ_α : ℝ} (hα : 0 ≤ α) (R : PowerSpaceRealization hϕ α)
    (hκ : 0 ≤ κ_α) (hbdd : ∀ x : X, ‖R.representer x‖ ≤ κ_α)
    (hgap : markovSpectralRadius P hπ < 1)
    (hcR : ∀ f : CenteredPowerSpace hϕ α, Continuous (R.evalFun f))
    (hcP : ∀ f : CenteredPowerSpace hϕ α, Continuous fun x ↦ ∫ x', R.evalFun f x' ∂(P x)) :
    IsHilbertScaleContracted P π hϕ α R ‖commutingPowerSpaceMarkovOp hπ hϕ hcomm α‖ κ_α :=
  isHilbertScaleContracted_of_commuting hπ hϕ hcomm hα R hκ hbdd hgap
    (commutingPowerSpaceMarkovOp_evalFun_eq_integral_of_continuous hπ hϕ hcomm R hcR hcP)

end CommutingMarkov

end HilbertScaleContraction

end Papers.arxiv_2610_13916
