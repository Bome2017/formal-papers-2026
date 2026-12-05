module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606, https://arxiv.org/abs/2608.05606. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.FormExtrapolation
public import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.Similarity
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Polymorphic Graph-Space and Evolution-Space Transfer Helpers

Internal polymorphic helper constructions for `Papers/arxiv-2608.05606/MQSSubsystem.lean`,
transferring closed dissipation operators, graph-space linear isometries, strong duals,
contraction semigroups, and parabolic evolution-space estimates across linear isometries.

Source discrepancies: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_05606

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti (EvolutionSpace HasWeakLineDerivOn)
open TauCeti.Semigroups (StronglyContinuousSemigroup ContractionSemigroup)
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

section BasicOp
variable {V H Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Unbounded linear operator $K : \mathrm{ran}(\iota) \subset H \to Y$ obtained by pushing
forward $\kappa : V \toL Y$ along an injective continuous linear map $\iota : V \toL H$. -/
@[expose] def mkDissipationOp (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι) :
    H →ₗ.[ℝ] Y where
  domain := LinearMap.range ι.toLinearMap
  toFun := κ.toLinearMap.comp (LinearEquiv.ofInjective ι.toLinearMap hι).symm.toLinearMap

/-- Evaluation of `mkDissipationOp ι κ hι` on $\iota(v)$. -/
theorem mkDissipationOp_apply (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (v : V) : mkDissipationOp ι κ hι ⟨ι v, ⟨v, rfl⟩⟩ = κ v := by
  change κ ((LinearEquiv.ofInjective ι.toLinearMap hι).symm
    (LinearEquiv.ofInjective ι.toLinearMap hι v)) = κ v
  rw [(LinearEquiv.ofInjective ι.toLinearMap hι).symm_apply_apply]

/-- Linear isometry equivalence between $V$ and the graph space of `mkDissipationOp ι κ hι`
when $\|v\|^2 = \|\iota v\|^2 + \|\kappa v\|^2$. -/
def mkGraphEquiv (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2) :
    V ≃ₗᵢ[ℝ] (mkDissipationOp ι κ hι).GraphSpace where
  toFun v := ⟨ι v, ⟨v, rfl⟩⟩
  invFun u := (LinearEquiv.ofInjective ι.toLinearMap hι).symm ⟨u.val, u.mem⟩
  left_inv v := (LinearEquiv.ofInjective ι.toLinearMap hι).symm_apply_apply v
  right_inv u := LinearPMap.GraphSpace.ext <|
    congrArg Subtype.val
      ((LinearEquiv.ofInjective ι.toLinearMap hι).apply_symm_apply ⟨u.val, u.mem⟩)
  map_add' u v := LinearPMap.GraphSpace.ext (map_add ι u v)
  map_smul' r v := LinearPMap.GraphSpace.ext (map_smul ι r v)
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [LinearPMap.norm_sq_graphSpace, LinearPMap.graphInclL_apply, LinearPMap.graphEvalL_apply]
    change ‖ι v‖ ^ 2 + ‖mkDissipationOp ι κ hι ⟨ι v, ⟨v, rfl⟩⟩‖ ^ 2 = ‖v‖ ^ 2
    rw [mkDissipationOp_apply, ← hnorm]

/-- `mkGraphEquiv` intertwines `ι` and `graphInclL`. -/
theorem mkGraphEquiv_incl (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2) (v : V) :
    (mkDissipationOp ι κ hι).graphInclL (mkGraphEquiv ι κ hι hnorm v) = ι v := by
  rw [LinearPMap.graphInclL_apply]; rfl

/-- `mkGraphEquiv` intertwines `κ` and `graphEvalL`. -/
theorem mkGraphEquiv_eval (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2) (v : V) :
    (mkDissipationOp ι κ hι).graphEvalL (mkGraphEquiv ι κ hι hnorm v) = κ v := by
  rw [LinearPMap.graphEvalL_apply]; exact mkDissipationOp_apply ι κ hι v

/-- Closedness of `mkDissipationOp ι κ hι` when $V$ is complete and carries the graph norm. -/
theorem mkDissipationOp_isClosed [CompleteSpace V] (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y)
    (hι : Function.Injective ι) (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2) :
    (mkDissipationOp ι κ hι).IsClosed := by
  let e := mkGraphEquiv ι κ hι hnorm
  have : CompleteSpace (mkDissipationOp ι κ hι).GraphSpace :=
    (e.isometry.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).mp
      inferInstance
  exact (mkDissipationOp ι κ hι).isClosed_of_completeSpace_graphSpace

end BasicOp

/-- Dual linear isometry equivalence induced by a linear isometry equivalence $e : E \simeqₗᵢ F$. -/
def mkDualEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ F where
  toFun ℓ := ℓ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  invFun ℓ := ℓ.comp e.toLinearIsometry.toContinuousLinearMap
  left_inv ℓ := by ext v; simp
  right_inv ℓ := by ext u; simp
  map_add' ℓ₁ ℓ₂ := by ext u; simp
  map_smul' r ℓ := by ext u; simp
  norm_map' ℓ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓ) fun u ↦ ?_
      change ‖ℓ (e.symm u)‖ ≤ ‖ℓ‖ * ‖u‖
      exact (ℓ.le_opNorm _).trans_eq (by rw [e.symm.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have hv : ℓ v = (ℓ.comp e.symm.toLinearIsometry.toContinuousLinearMap) (e v) := by simp
      rw [hv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [e.norm_map]; rfl)

/-- Pointwise evaluation formula for `mkDualEquiv`. -/
theorem mkDualEquiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    (ℓ : StrongDual ℝ E) (u : F) : mkDualEquiv e ℓ u = ℓ (e.symm u) := by rfl

/-- Pointwise evaluation formula for `(mkDualEquiv e).symm`. -/
theorem mkDualEquiv_symm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    (ℓ : StrongDual ℝ F) (v : E) : (mkDualEquiv e).symm ℓ v = ℓ (e v) := by rfl

/-- Negation of a densely defined self-adjoint unbounded operator is self-adjoint. -/
theorem isSelfAdjoint_neg_of_dense {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →ₗ.[ℝ] E}
    (hd : Dense (T.domain : Set E)) (hT : IsSelfAdjoint T) : IsSelfAdjoint (-T) := by
  have hd_neg : Dense ((-T).domain : Set E) := by simpa only [LinearPMap.neg_domain] using hd
  have hdomT : T.adjoint.domain = T.domain := congrArg LinearPMap.domain hT
  have hdom : (-T).adjoint.domain = (-T).domain := by
    ext x; constructor <;> intro hx
    · have hxT : x ∈ T.adjoint.domain :=
        LinearPMap.mem_adjoint_domain_of_exists (T := T) x ⟨-((-T).adjoint ⟨x, hx⟩), fun z ↦ by
          have hz := LinearPMap.adjoint_isFormalAdjoint hd_neg ⟨x, hx⟩ ⟨z.1, z.2⟩
          rw [LinearPMap.neg_apply, inner_neg_right] at hz
          rw [inner_neg_left, hz, neg_neg]; rfl⟩
      rwa [hdomT] at hxT
    · have hxT : x ∈ T.adjoint.domain := by rw [hdomT]; exact hx
      exact LinearPMap.mem_adjoint_domain_of_exists (T := -T) x ⟨-T.adjoint ⟨x, hxT⟩, fun z ↦ by
        have hz := LinearPMap.adjoint_isFormalAdjoint hd ⟨x, hxT⟩ ⟨z.1, z.2⟩
        rw [LinearPMap.neg_apply, inner_neg_left, inner_neg_right, hz]; rfl⟩
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  have hxT : x ∈ T.adjoint.domain := by rw [hdomT]; exact hx₂
  refine hd.eq_of_inner_left ℝ fun z hz ↦ ?_
  have h1 := LinearPMap.adjoint_isFormalAdjoint hd_neg ⟨x, hx₁⟩ ⟨z, hz⟩
  have h2 := LinearPMap.adjoint_isFormalAdjoint hd ⟨x, hxT⟩ ⟨z, hz⟩
  have h3 : T.adjoint ⟨x, hxT⟩ = T ⟨x, hx₂⟩ :=
    (show ∀ (S : E →ₗ.[ℝ] E), T.adjoint = S → ∀ (hS : x ∈ S.domain),
      T.adjoint ⟨x, hxT⟩ = S ⟨x, hS⟩ by rintro _ rfl _; rfl) T hT hx₂
  change ⟪(-T).adjoint ⟨x, hx₁⟩, (⟨z, hz⟩ : (-T).domain)⟫_ℝ = ⟪(-T) ⟨x, hx₂⟩, z⟫_ℝ
  rw [h1, LinearPMap.neg_apply, LinearPMap.neg_apply, inner_neg_right, inner_neg_left]
  congr 1; exact h2.symm.trans (congrArg (⟪·, z⟫_ℝ) h3)

/-- Transport of a `ContractionSemigroup` along a linear isometry equivalence. -/
def similarContraction {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : ContractionSemigroup E) (e : E ≃ₗᵢ[ℝ] F) :
    ContractionSemigroup F where
  toStronglyContinuousSemigroup :=
    S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv
  contracting t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    change ‖(S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv) t y‖ ≤ ‖y‖
    rw [StronglyContinuousSemigroup.similar_apply_apply]
    change ‖e (S t (e.symm y))‖ ≤ ‖y‖; rw [e.norm_map]
    calc ‖S t (e.symm y)‖
        ≤ ‖S t‖ * ‖e.symm y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖e.symm y‖ := mul_le_mul_of_nonneg_right (S.contracting t) (norm_nonneg _)
      _ = ‖y‖ := by rw [one_mul, e.symm.norm_map]

/-- Evaluation formula for `similarContraction` on nonnegative times. -/
theorem similarContraction_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : ContractionSemigroup E) (e : E ≃ₗᵢ[ℝ] F)
    (t : ℝ≥0) (y : F) : similarContraction S e t y = e (S t (e.symm y)) := by
  change (S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv) t y = _
  rw [StronglyContinuousSemigroup.similar_apply_apply]; rfl

/-- Evaluation formula for `similarContraction` along `e.symm` on nonnegative times. -/
theorem similarContraction_symm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : ContractionSemigroup F) (e : E ≃ₗᵢ[ℝ] F)
    (t : ℝ≥0) (x : E) : similarContraction S e.symm t x = e.symm (S t (e x)) := by
  rw [similarContraction_apply, LinearIsometryEquiv.symm_symm]

/-- Evaluation formula for `similarContraction` on real times via `realOperator`. -/
theorem similarContraction_realOperator_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (S : ContractionSemigroup E)
    (e : E ≃ₗᵢ[ℝ] F) (t : ℝ) (y : F) :
    (similarContraction S e).toStronglyContinuousSemigroup.realOperator t y =
      e (S.toStronglyContinuousSemigroup.realOperator t (e.symm y)) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, similarContraction_apply]

/-- Evaluation formula for `similarContraction` along `e.symm` on real times via `realOperator`. -/
theorem similarContraction_symm_realOperator_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (S : ContractionSemigroup F)
    (e : E ≃ₗᵢ[ℝ] F) (t : ℝ) (x : E) :
    (similarContraction S e.symm).toStronglyContinuousSemigroup.realOperator t x =
      e.symm (S.toStronglyContinuousSemigroup.realOperator t (e x)) := by
  rw [similarContraction_realOperator_apply, LinearIsometryEquiv.symm_symm]

/-- Generator transport for `similarContraction` along `e.symm`. -/
theorem similarContraction_symm_generator_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : ContractionSemigroup F) (e : E ≃ₗᵢ[ℝ] F) {x : E} {y : F}
    (hx : e x ∈ S.toStronglyContinuousSemigroup.generator.domain)
    (hy : S.toStronglyContinuousSemigroup.generator ⟨e x, hx⟩ = y) :
    ∃ hmem : x ∈ (similarContraction S e.symm).toStronglyContinuousSemigroup.generator.domain,
      (similarContraction S e.symm).toStronglyContinuousSemigroup.generator ⟨x, hmem⟩ =
        e.symm y := by
  let S' := S.toStronglyContinuousSemigroup
  let e' := e.symm.toContinuousLinearEquiv
  have he' : e'.symm x = e x := rfl
  have hmem_dom : x ∈ (S'.similar e').domain := by
    rw [S'.mem_similar_domain_iff, he', ← S'.generator_domain]; exact hx
  have hmem : x ∈ (similarContraction S e.symm).toStronglyContinuousSemigroup.generator.domain := by
    change x ∈ (S'.similar e').generator.domain
    rw [StronglyContinuousSemigroup.generator_domain]; exact hmem_dom
  refine ⟨hmem, ?_⟩
  change (S'.similar e').generator ⟨x, hmem⟩ = e.symm y
  rw [S'.similar_generator_apply e' hmem_dom]
  have hsub : (⟨e'.symm x, by
      rw [S'.generator_domain]; exact (S'.mem_similar_domain_iff e' _).mp hmem_dom⟩ :
      S'.generator.domain) = ⟨e x, hx⟩ := Subtype.ext he'
  rw [hsub, hy]; rfl

private lemma norm_compLp_isometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ} (e : E ≃ₗᵢ[ℝ] F)
    (u : Lp E 2 μ) : ‖e.toLinearIsometry.toContinuousLinearMap.compLp u‖ = ‖u‖ := by
  let eL := e.toLinearIsometry.toContinuousLinearMap
  let eSL := e.symm.toLinearIsometry.toContinuousLinearMap
  have h1 : ‖eL.compLp u‖ ≤ ‖u‖ := (eL.norm_compLp_le u).trans <| by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right e.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg u)
  have hid : eSL.compLp (eL.compLp u) = u := by
    apply Lp.ext
    filter_upwards [eSL.coeFn_compLp (eL.compLp u), eL.coeFn_compLp u] with t ht1 ht2
    rw [ht1, ht2]; exact e.symm_apply_apply (u t)
  have h2 : ‖u‖ ≤ ‖eL.compLp u‖ := by
    calc ‖u‖ = ‖eSL.compLp (eL.compLp u)‖ := congrArg norm hid.symm
      _ ≤ ‖eSL‖ * ‖eL.compLp u‖ := eSL.norm_compLp_le (eL.compLp u)
      _ ≤ 1 * ‖eL.compLp u‖ := mul_le_mul_of_nonneg_right
          e.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg (eL.compLp u))
      _ = ‖eL.compLp u‖ := one_mul _
  exact le_antisymm h1 h2

/-- Squared $L^2$ norm of `hf.toLp f` written as an integral of squared norms. -/
theorem memLp_toLp_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ τ, ‖f τ‖ ^ 2 ∂μ := by
  let g : Lp ℝ 2 μ := hf.norm.toLp (fun τ ↦ ‖f τ‖)
  have hnorm : ‖hf.toLp f‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_congr_ae hf.norm.coeFn_toLp,
      ← eLpNorm_norm f hf.aestronglyMeasurable]
  rw [hnorm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae <| hf.norm.coeFn_toLp.mono fun _ hτ ↦ by
    dsimp only; rw [hτ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Squared $L^2$ norm of an $L^2$ element written as an integral of squared norms. -/
theorem lp_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (u : Lp E 2 μ) : ‖u‖ ^ 2 = ∫ τ, ‖u τ‖ ^ 2 ∂μ := by
  have h := memLp_toLp_norm_sq_eq_integral (Lp.memLp u); rwa [Lp.toLp_coeFn] at h

section EvolutionTransfer
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma mkDualEquiv_gelfandDual {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H)
    (e : V₁ ≃ₗᵢ[ℝ] V₂) (hι : ∀ v, ι₂ (e v) = ι₁ v) (x : H) :
    mkDualEquiv e (ι₁.gelfandDual x) = ι₂.gelfandDual x := by
  ext u; change ι₁.gelfandDual x (e.symm u) = ι₂.gelfandDual x u
  rw [ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.gelfandDual_apply,
    ← hι (e.symm u), e.apply_symm_apply]

private def mkEvolutionFun {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂) (hι : ∀ v, ι₂ (e v) = ι₁ v)
    (T : ℝ) (u : EvolutionSpace ι₁ 0 T) : EvolutionSpace ι₂ 0 T :=
  let eL := e.toLinearIsometry.toContinuousLinearMap
  let e'L := (mkDualEquiv e).toLinearIsometry.toContinuousLinearMap
  EvolutionSpace.mk (eL.compLp (EvolutionSpace.value u))
    (e'L.compLp (EvolutionSpace.timeDeriv u)) <| by
      refine (((EvolutionSpace.hasWeakLineDerivOn u).clm_comp e'L).congr_ae ?_).congr_ae_deriv
        (e'L.coeFn_compLp' (EvolutionSpace.timeDeriv u)).symm
      filter_upwards [eL.coeFn_compLp (EvolutionSpace.value u)] with t ht
      change mkDualEquiv e (ι₁.gelfandDual (ι₁ (EvolutionSpace.value u t))) = _
      rw [mkDualEquiv_gelfandDual ι₁ ι₂ e hι, ht]; exact congrArg ι₂.gelfandDual (hι _).symm

private lemma mkEvolutionFun_value {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂) (hι : ∀ v, ι₂ (e v) = ι₁ v)
    (T : ℝ) (u : EvolutionSpace ι₁ 0 T) :
    EvolutionSpace.value (mkEvolutionFun ι₁ ι₂ e hι T u) =
      e.toLinearIsometry.toContinuousLinearMap.compLp (EvolutionSpace.value u) :=
  EvolutionSpace.value_mk _ _ _

private lemma mkEvolutionFun_timeDeriv {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂) (hι : ∀ v, ι₂ (e v) = ι₁ v)
    (T : ℝ) (u : EvolutionSpace ι₁ 0 T) :
    EvolutionSpace.timeDeriv (mkEvolutionFun ι₁ ι₂ e hι T u) =
      (mkDualEquiv e).toLinearIsometry.toContinuousLinearMap.compLp
        (EvolutionSpace.timeDeriv u) :=
  EvolutionSpace.timeDeriv_mk _ _ _

private lemma mkEvolutionFun_add {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂) (hι : ∀ v, ι₂ (e v) = ι₁ v)
    (T : ℝ) (u v : EvolutionSpace ι₁ 0 T) :
    mkEvolutionFun ι₁ ι₂ e hι T (u + v) =
      mkEvolutionFun ι₁ ι₂ e hι T u + mkEvolutionFun ι₁ ι₂ e hι T v := by
  apply EvolutionSpace.ext
  rw [mkEvolutionFun_value, EvolutionSpace.value_add, EvolutionSpace.value_add,
    mkEvolutionFun_value, mkEvolutionFun_value]
  let eL := e.toLinearIsometry.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [eL.coeFn_compLp (EvolutionSpace.value u + EvolutionSpace.value v),
    Lp.coeFn_add (EvolutionSpace.value u) (EvolutionSpace.value v),
    Lp.coeFn_add (eL.compLp (EvolutionSpace.value u)) (eL.compLp (EvolutionSpace.value v)),
    eL.coeFn_compLp (EvolutionSpace.value u), eL.coeFn_compLp (EvolutionSpace.value v)]
    with t h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, map_add]

private lemma mkEvolutionFun_smul {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂) (hι : ∀ v, ι₂ (e v) = ι₁ v)
    (T : ℝ) (r : ℝ) (u : EvolutionSpace ι₁ 0 T) :
    mkEvolutionFun ι₁ ι₂ e hι T (r • u) = r • mkEvolutionFun ι₁ ι₂ e hι T u := by
  apply EvolutionSpace.ext
  rw [mkEvolutionFun_value, EvolutionSpace.value_smul, EvolutionSpace.value_smul,
    mkEvolutionFun_value]
  let eL := e.toLinearIsometry.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [eL.coeFn_compLp (r • EvolutionSpace.value u),
    Lp.coeFn_smul r (EvolutionSpace.value u),
    Lp.coeFn_smul r (eL.compLp (EvolutionSpace.value u)),
    eL.coeFn_compLp (EvolutionSpace.value u)] with t h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, map_smul]

private lemma mkEvolutionFun_norm {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂) (hι : ∀ v, ι₂ (e v) = ι₁ v)
    (T : ℝ) (u : EvolutionSpace ι₁ 0 T) :
    ‖mkEvolutionFun ι₁ ι₂ e hι T u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hn1 := EvolutionSpace.norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq
    (mkEvolutionFun ι₁ ι₂ e hι T u)
  have hn2 := EvolutionSpace.norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq u
  rw [hn1, hn2, mkEvolutionFun_value, mkEvolutionFun_timeDeriv,
    norm_compLp_isometry e, norm_compLp_isometry (mkDualEquiv e)]

/-- Linear isometry equivalence between `EvolutionSpace ι₁ 0 T` and `EvolutionSpace ι₂ 0 T`
induced by a linear isometry equivalence intertwining `ι₁` and `ι₂`. -/
def mkEvolutionEquiv {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂) (hι : ∀ v, ι₂ (e v) = ι₁ v)
    (T : ℝ) : EvolutionSpace ι₁ 0 T ≃ₗᵢ[ℝ] EvolutionSpace ι₂ 0 T :=
  have hιs : ∀ v, ι₁ (e.symm v) = ι₂ v := fun v ↦ by rw [← hι, e.apply_symm_apply]
  { toFun := mkEvolutionFun ι₁ ι₂ e hι T
    invFun := mkEvolutionFun ι₂ ι₁ e.symm hιs T
    left_inv := fun u ↦ by
      apply EvolutionSpace.ext
      rw [mkEvolutionFun_value, mkEvolutionFun_value]
      apply Lp.ext
      filter_upwards [e.symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLp _,
        e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp _] with t h1 h2
      rw [h1, h2]; exact e.symm_apply_apply _
    right_inv := fun u ↦ by
      apply EvolutionSpace.ext
      rw [mkEvolutionFun_value, mkEvolutionFun_value]
      apply Lp.ext
      filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp _,
        e.symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLp _] with t h1 h2
      rw [h1, h2]; exact e.apply_symm_apply _
    map_add' := mkEvolutionFun_add ι₁ ι₂ e hι T
    map_smul' := mkEvolutionFun_smul ι₁ ι₂ e hι T
    norm_map' := mkEvolutionFun_norm ι₁ ι₂ e hι T }

/-- Pointwise a.e. value formula for `mkEvolutionEquiv`. -/
theorem mkEvolutionEquiv_value_ae {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂) (hι : ∀ v, ι₂ (e v) = ι₁ v)
    (T : ℝ) (u : EvolutionSpace ι₁ 0 T) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.value (mkEvolutionEquiv ι₁ ι₂ e hι T u) τ = e (EvolutionSpace.value u τ) := by
  have hv : EvolutionSpace.value (mkEvolutionEquiv ι₁ ι₂ e hι T u) =
      e.toLinearIsometry.toContinuousLinearMap.compLp (EvolutionSpace.value u) :=
    mkEvolutionFun_value ι₁ ι₂ e hι T u
  rw [hv]; exact e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp _

/-- Pointwise a.e. time-derivative formula for `mkEvolutionEquiv`. -/
theorem mkEvolutionEquiv_timeDeriv_ae {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂)
    (hι : ∀ v, ι₂ (e v) = ι₁ v) (T : ℝ) (u : EvolutionSpace ι₁ 0 T) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv (mkEvolutionEquiv ι₁ ι₂ e hι T u) τ =
        mkDualEquiv e (EvolutionSpace.timeDeriv u τ) := by
  have hd : EvolutionSpace.timeDeriv (mkEvolutionEquiv ι₁ ι₂ e hι T u) =
      (mkDualEquiv e).toLinearIsometry.toContinuousLinearMap.compLp
        (EvolutionSpace.timeDeriv u) :=
    mkEvolutionFun_timeDeriv ι₁ ι₂ e hι T u
  rw [hd]
  exact (mkDualEquiv e).toLinearIsometry.toContinuousLinearMap.coeFn_compLp _

variable [CompleteSpace H]

/-- `mkEvolutionEquiv` preserves the continuous $H$-valued representative. -/
theorem mkEvolutionEquiv_toContinuousMap {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [CompleteSpace V₂] (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂)
    (hι : ∀ v, ι₂ (e v) = ι₁ v) {T : ℝ} (hT : 0 < T) (u : EvolutionSpace ι₁ 0 T) :
    EvolutionSpace.toContinuousMap hT (mkEvolutionEquiv ι₁ ι₂ e hι T u) =
      EvolutionSpace.toContinuousMap hT u := by
  let g : C(Icc 0 T, H) := EvolutionSpace.toContinuousMap hT u
  change EvolutionSpace.toContinuousMap hT (mkEvolutionEquiv ι₁ ι₂ e hι T u) = g
  rw [EvolutionSpace.toContinuousMap_eq_iff]
  have h2 : (fun τ ↦ ι₁ (EvolutionSpace.value u τ)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun τ ↦ g (Set.projIcc 0 T hT.le τ) :=
    EvolutionSpace.value_ae_eq_toContinuousMap hT u
  filter_upwards [mkEvolutionEquiv_value_ae ι₁ ι₂ e hι T u, h2] with τ h1 h2
  rw [h1, hι, h2]

/-- `(mkEvolutionEquiv ...).symm` preserves the continuous $H$-valued representative. -/
theorem mkEvolutionEquiv_symm_toContinuousMap {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [CompleteSpace V₂] (ι₁ : V₁ →L[ℝ] H) (ι₂ : V₂ →L[ℝ] H) (e : V₁ ≃ₗᵢ[ℝ] V₂)
    (hι : ∀ v, ι₂ (e v) = ι₁ v) {T : ℝ} (hT : 0 < T) (v : EvolutionSpace ι₂ 0 T) :
    EvolutionSpace.toContinuousMap hT ((mkEvolutionEquiv ι₁ ι₂ e hι T).symm v) =
      EvolutionSpace.toContinuousMap hT v :=
  mkEvolutionEquiv_toContinuousMap ι₂ ι₁ e.symm (fun w ↦ by rw [← hι, e.apply_symm_apply]) hT v

private lemma abstract_energy_gronwall {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V}
    (hG : ∀ v : V, A v v + ‖ι v‖ ^ 2 = ‖v‖ ^ 2) {T : ℝ} (hT : 0 < T) {B₀ : H}
    {f : ℝ → StrongDual ℝ V} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {u : EvolutionSpace ι 0 T}
    (heq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv u τ + A (EvolutionSpace.value u τ) = f τ)
    (hu₀ : EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖EvolutionSpace.toContinuousMap hT u ⟨t, ht⟩‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ‖EvolutionSpace.value u s‖ ^ 2 ≤
    Real.exp (2 * t) * (‖B₀‖ ^ 2 + ‖hf.toLp f‖ ^ 2) := by
  let g : C(Icc 0 T, H) := EvolutionSpace.toContinuousMap hT u
  have hg₀ : g ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀ := hu₀
  have hgae : (fun τ ↦ ι (EvolutionSpace.value u τ)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun τ ↦ g (Set.projIcc 0 T hT.le τ) :=
    EvolutionSpace.value_ae_eq_toContinuousMap hT u
  have hGarding : ∀ᵐ _ ∂volume.restrict (Ioo 0 T), ∀ v : V,
      (1 : ℝ) * ‖v‖ ^ 2 - (1 : ℝ) * ‖ι v‖ ^ 2 ≤ A v v :=
    Eventually.of_forall fun _ v ↦ by linarith [hG v]
  have hE := (EvolutionSpace.hasWeakLineDerivOn u).norm_sq_add_mul_integral_le_of_gelfandDual
    (A := fun _ ↦ A) (α := 1) (β := 1)
    (Lp.memLp (EvolutionSpace.value u)) (Lp.memLp (EvolutionSpace.timeDeriv u)) hf
    one_pos zero_le_one hGarding heq
    (g.continuous.comp (continuous_projIcc (a := 0) (b := T) (h := hT.le))).continuousOn hgae ht
  simp only [Function.comp_apply, Set.projIcc_of_mem hT.le ht, Set.projIcc_left, hg₀, one_mul,
    mul_one, inv_one, sub_zero] at hE
  have hf_int : ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 := by
    rw [memLp_toLp_norm_sq_eq_integral hf, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_right ht.2))
  exact hE.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hf_int) (Real.exp_pos _).le)

/-- Abstract Gronwall a priori estimate for $\dot u + A u = f$ in `EvolutionSpace ι 0 T`. -/
theorem abstract_apriori_estimate {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V}
    (hA : ‖A‖ ≤ 1) (hG : ∀ v : V, A v v + ‖ι v‖ ^ 2 = ‖v‖ ^ 2) {T : ℝ} (hT : 0 < T) :
    ∃ C_T > 0, ∀ (B₀ : H) (f : ℝ → StrongDual ℝ V) (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
      (u : EvolutionSpace ι 0 T),
      (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        EvolutionSpace.timeDeriv u τ + A (EvolutionSpace.value u τ) = f τ) →
      EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀ →
      ‖EvolutionSpace.toContinuousMap hT u‖ + ‖EvolutionSpace.value u‖ +
          ‖EvolutionSpace.timeDeriv u‖ ≤ C_T * (‖B₀‖ + ‖hf.toLp f‖) := by
  let E : ℝ := Real.sqrt (Real.exp (2 * T))
  have hE_pos : 0 < E := Real.sqrt_pos.mpr (Real.exp_pos _)
  refine ⟨3 * E + 1, by linarith, fun B₀ f hf u heq hu₀ ↦ ?_⟩
  let g : C(Icc 0 T, H) := EvolutionSpace.toContinuousMap hT u
  have hsum_sq : ‖B₀‖ ^ 2 + ‖hf.toLp f‖ ^ 2 ≤ (‖B₀‖ + ‖hf.toLp f‖) ^ 2 := by
    nlinarith [norm_nonneg B₀, norm_nonneg (hf.toLp f)]
  have hC : ‖g‖ ≤ E * (‖B₀‖ + ‖hf.toLp f‖) := by
    rw [ContinuousMap.norm_le _ (mul_nonneg hE_pos.le (by positivity))]
    intro t
    have hbd : ‖g t‖ ^ 2 + ∫ s in (0 : ℝ)..(t : ℝ), ‖EvolutionSpace.value u s‖ ^ 2 ≤
        Real.exp (2 * (t : ℝ)) * (‖B₀‖ ^ 2 + ‖hf.toLp f‖ ^ 2) :=
      abstract_energy_gronwall hG hT hf heq hu₀ t.2
    have hU0 : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖EvolutionSpace.value u s‖ ^ 2 :=
      intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ sq_nonneg _
    have hexp : Real.exp (2 * (t : ℝ)) ≤ Real.exp (2 * T) :=
      Real.exp_le_exp.mpr (by linarith [t.2.2])
    have hsq : ‖g t‖ ^ 2 ≤ (E * (‖B₀‖ + ‖hf.toLp f‖)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
      exact (by linarith : ‖g t‖ ^ 2 ≤
          Real.exp (2 * (t : ℝ)) * (‖B₀‖ ^ 2 + ‖hf.toLp f‖ ^ 2)).trans
        (mul_le_mul hexp hsum_sq (by positivity) (Real.exp_pos _).le)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hE_pos.le (by positivity))).mp hsq
  have hV : ‖EvolutionSpace.value u‖ ≤ E * (‖B₀‖ + ‖hf.toLp f‖) := by
    have hbd : ‖g ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        ∫ s in (0 : ℝ)..T, ‖EvolutionSpace.value u s‖ ^ 2 ≤
        Real.exp (2 * T) * (‖B₀‖ ^ 2 + ‖hf.toLp f‖ ^ 2) :=
      abstract_energy_gronwall hG hT hf heq hu₀ (right_mem_Icc.mpr hT.le)
    have hval_sq : ‖EvolutionSpace.value u‖ ^ 2 =
        ∫ s in (0 : ℝ)..T, ‖EvolutionSpace.value u s‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo]
    have hsq : ‖EvolutionSpace.value u‖ ^ 2 ≤ (E * (‖B₀‖ + ‖hf.toLp f‖)) ^ 2 := by
      rw [hval_sq, mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
      exact (by linarith [sq_nonneg ‖g ⟨T, right_mem_Icc.mpr hT.le⟩‖] :
          ∫ s in (0 : ℝ)..T, ‖EvolutionSpace.value u s‖ ^ 2 ≤
            Real.exp (2 * T) * (‖B₀‖ ^ 2 + ‖hf.toLp f‖ ^ 2)).trans
        (mul_le_mul_of_nonneg_left hsum_sq (Real.exp_pos _).le)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hE_pos.le (by positivity))).mp hsq
  have hD : ‖EvolutionSpace.timeDeriv u‖ ≤ ‖hf.toLp f‖ + ‖EvolutionSpace.value u‖ := by
    have hsub : EvolutionSpace.timeDeriv u = hf.toLp f - A.compLp (EvolutionSpace.value u) := by
      apply Lp.ext
      filter_upwards [heq, hf.coeFn_toLp, A.coeFn_compLp (EvolutionSpace.value u),
        Lp.coeFn_sub (hf.toLp f) (A.compLp (EvolutionSpace.value u))] with τ hτ hfτ hAτ hsubτ
      rw [hsubτ, Pi.sub_apply, hfτ, hAτ, ← hτ, add_sub_cancel_right]
    have hcomp_sq : ‖A.compLp (EvolutionSpace.value u)‖ ^ 2 ≤ ‖EvolutionSpace.value u‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
      refine integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)) ?_
      filter_upwards [A.coeFn_compLp (EvolutionSpace.value u)] with τ hAτ
      rw [hAτ]
      have h1 : ‖A (EvolutionSpace.value u τ)‖ ≤ ‖EvolutionSpace.value u τ‖ :=
        (A.le_opNorm _).trans (by nlinarith [norm_nonneg (EvolutionSpace.value u τ)])
      exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr h1
    have hcomp : ‖A.compLp (EvolutionSpace.value u)‖ ≤ ‖EvolutionSpace.value u‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hcomp_sq
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hcomp)
  change ‖g‖ + ‖EvolutionSpace.value u‖ + ‖EvolutionSpace.timeDeriv u‖ ≤ _
  have := norm_nonneg B₀; have := norm_nonneg (hf.toLp f); linarith

/-- Abstract short-time $L^\infty$ estimate for zero initial data. -/
theorem abstract_linfty_estimate {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V}
    (hG : ∀ v : V, A v v + ‖ι v‖ ^ 2 = ‖v‖ ^ 2) {T₀ : ℝ} :
    ∃ C_T₀ > 0, ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ T₀ →
      ∀ (f : ℝ → StrongDual ℝ V), MemLp f ∞ (volume.restrict (Ioo 0 δ)) →
        ∀ (u : EvolutionSpace ι 0 δ),
        (∀ᵐ τ ∂volume.restrict (Ioo 0 δ),
          EvolutionSpace.timeDeriv u τ + A (EvolutionSpace.value u τ) = f τ) →
        EvolutionSpace.toContinuousMap hδ u ⟨0, left_mem_Icc.mpr hδ.le⟩ = 0 →
        ‖EvolutionSpace.toContinuousMap hδ u‖ ≤
          C_T₀ * Real.sqrt δ * (eLpNorm f ∞ (volume.restrict (Ioo 0 δ))).toReal := by
  let C : ℝ := Real.sqrt (Real.exp (2 * T₀))
  refine ⟨C, Real.sqrt_pos.mpr (Real.exp_pos _), fun {δ} hδ hδT₀ f hf_inf u heq hu₀ ↦ ?_⟩
  let g : C(Icc 0 δ, H) := EvolutionSpace.toContinuousMap hδ u
  have : IsFiniteMeasure (volume.restrict (Ioo 0 δ)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hf2 : MemLp f 2 (volume.restrict (Ioo 0 δ)) := hf_inf.mono_exponent le_top
  let M : ℝ := (eLpNorm f ∞ (volume.restrict (Ioo 0 δ))).toReal
  have hf2_le : ‖hf2.toLp f‖ ^ 2 ≤ δ * M ^ 2 := by
    rw [memLp_toLp_norm_sq_eq_integral hf2]
    have hae : ∀ᵐ τ ∂volume.restrict (Ioo 0 δ), ‖f τ‖ ^ 2 ≤ M ^ 2 := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Ioo 0 δ))] with τ hτ
      have h1 : ‖f τ‖ ≤ M := by
        have hτ' : ‖f τ‖ₑ ≤ eLpNorm f ∞ (volume.restrict (Ioo 0 δ)) := by
          rw [eLpNorm_exponent_top hf_inf.aestronglyMeasurable]
          exact hτ
        simpa only [toReal_eNorm] using ENNReal.toReal_mono hf_inf.eLpNorm_lt_top.ne hτ'
      exact sq_le_sq' (by linarith [norm_nonneg (f τ)]) h1
    calc ∫ τ in Ioo 0 δ, ‖f τ‖ ^ 2
        ≤ ∫ _ in Ioo 0 δ, M ^ 2 :=
          integral_mono_ae ((memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2)
            (integrable_const _) hae
      _ = δ * M ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hδ.le]
  change ‖g‖ ≤ C * Real.sqrt δ * M
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have hbd : ‖g t‖ ^ 2 + ∫ s in (0 : ℝ)..(t : ℝ), ‖EvolutionSpace.value u s‖ ^ 2 ≤
      Real.exp (2 * (t : ℝ)) * (‖(0 : H)‖ ^ 2 + ‖hf2.toLp f‖ ^ 2) :=
    abstract_energy_gronwall hG hδ hf2 heq hu₀ t.2
  rw [norm_zero, zero_pow two_ne_zero, zero_add] at hbd
  have hU0 : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖EvolutionSpace.value u s‖ ^ 2 :=
    intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ sq_nonneg _
  have hexp : Real.exp (2 * (t : ℝ)) ≤ Real.exp (2 * T₀) :=
    Real.exp_le_exp.mpr (by linarith [t.2.2])
  have hsq : ‖g t‖ ^ 2 ≤ (C * Real.sqrt δ * M) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos _).le, Real.sq_sqrt hδ.le]
    calc ‖g t‖ ^ 2
        ≤ Real.exp (2 * (t : ℝ)) * ‖hf2.toLp f‖ ^ 2 := by linarith
      _ ≤ Real.exp (2 * T₀) * (δ * M ^ 2) :=
          mul_le_mul hexp hf2_le (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * T₀) * δ * M ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Abstract integration-by-parts test-function identity for $\dot u + A u = f$ against
$\Phi \in C^1([0, T]; V)$ with $\Phi(T) = 0$. -/
theorem abstract_test_function_identity {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V}
    {T : ℝ} (hT : 0 < T) {B₀ : H} {f : ℝ → StrongDual ℝ V}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) {u : EvolutionSpace ι 0 T}
    (heq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv u τ + A (EvolutionSpace.value u τ) = f τ)
    (hu₀ : EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀)
    {Φ Φ' : ℝ → V} (hΦ_cont : ContinuousOn Φ (Icc 0 T)) (hΦ'_cont : ContinuousOn Φ' (Icc 0 T))
    (hΦ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Φ (Φ' t) t) (hΦ_T : Φ T = 0) :
    (∫ t in (0 : ℝ)..T,
        ⟪EvolutionSpace.toContinuousMap hT u (Set.projIcc 0 T hT.le t), ι (Φ' t)⟫_ℝ) +
      ⟪B₀, ι (Φ 0)⟫_ℝ =
    (∫ t in (0 : ℝ)..T, A (EvolutionSpace.value u t) (Φ t)) - ∫ t in (0 : ℝ)..T, f t (Φ t) := by
  have hΦ_mem : MemLp Φ 2 (volume.restrict (Ioo 0 T)) :=
    (hΦ_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self).mono_exponent le_top
  have hΦ'_mem : MemLp Φ' 2 (volume.restrict (Ioo 0 T)) :=
    (hΦ'_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self).mono_exponent le_top
  let J : V →L[ℝ] StrongDual ℝ V := ι.gelfandDual.comp ι
  have hJΦ'_mem : MemLp (fun t ↦ J (Φ' t)) 2 (volume.restrict (Ioo 0 T)) := J.comp_memLp' hΦ'_mem
  have hweak_Φ : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ J (Φ t)) (fun t ↦ J (Φ' t)) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((J.continuous.continuousOn.comp hΦ_cont (mapsTo_univ _ _)).mono Ioo_subset_Icc_self
        |>.locallyIntegrableOn measurableSet_Ioo)
      ((J.continuous.continuousOn.comp hΦ'_cont (mapsTo_univ _ _)).mono Ioo_subset_Icc_self
        |>.locallyIntegrableOn measurableSet_Ioo)
      fun t ht ↦ (HasFDerivAt.hasLineDerivAt
        (J.hasFDerivAt.comp_hasDerivAt t (hΦ_deriv t ht)).hasFDerivAt 1).congr_deriv (by simp)
  let v : EvolutionSpace ι 0 T :=
    EvolutionSpace.mk (hΦ_mem.toLp Φ) (hJΦ'_mem.toLp (fun t ↦ J (Φ' t)))
      ((hweak_Φ.congr_ae (hΦ_mem.coeFn_toLp.symm.mono fun _ ht ↦ congrArg J ht)).congr_ae_deriv
        hJΦ'_mem.coeFn_toLp.symm)
  have hv_val : EvolutionSpace.value v = hΦ_mem.toLp Φ := EvolutionSpace.value_mk _ _ _
  have hv_dt : EvolutionSpace.timeDeriv v = hJΦ'_mem.toLp (fun t ↦ J (Φ' t)) :=
    EvolutionSpace.timeDeriv_mk _ _ _
  let gU : C(Icc 0 T, H) := EvolutionSpace.toContinuousMap hT u
  let gV : C(Icc 0 T, H) := EvolutionSpace.toContinuousMap hT v
  have hv_cont : gV =
      ⟨fun t : Icc 0 T ↦ ι (Φ t),
        (ι.continuous.continuousOn.comp hΦ_cont (mapsTo_univ _ _)).domRestrict⟩ := by
    change EvolutionSpace.toContinuousMap hT v = _
    rw [EvolutionSpace.toContinuousMap_eq_iff]
    filter_upwards [hΦ_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [hv_val, ht, Set.projIcc_of_mem hT.le (Ioo_subset_Icc_self hmem)]; rfl
  let t0 : Icc 0 T := ⟨0, left_mem_Icc.mpr hT.le⟩
  let tT : Icc 0 T := ⟨T, right_mem_Icc.mpr hT.le⟩
  have hibp : ∫ τ in (0 : ℝ)..T, EvolutionSpace.timeDeriv u τ (EvolutionSpace.value v τ) =
      (⟪gU tT, gV tT⟫_ℝ - ⟪gU t0, gV t0⟫_ℝ) -
        ∫ τ in (0 : ℝ)..T, EvolutionSpace.timeDeriv v τ (EvolutionSpace.value u τ) :=
    EvolutionSpace.integral_timeDeriv_value_eq_sub hT u v t0 tT
  have hvT : gV tT = 0 := by rw [hv_cont]; change ι (Φ T) = 0; rw [hΦ_T, map_zero]
  have hv0 : gV t0 = ι (Φ 0) := by rw [hv_cont]; rfl
  have hgU0 : gU t0 = B₀ := hu₀
  have hI_f : IntervalIntegrable (fun t ↦ f t (Φ t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hf.integrable_apply hΦ_mem)
  have hI_a : IntervalIntegrable (fun t ↦ A (EvolutionSpace.value u t) (Φ t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      ((A.comp_memLp' (Lp.memLp (EvolutionSpace.value u))).integrable_apply hΦ_mem)
  have hLHS : ∫ t in (0 : ℝ)..T, EvolutionSpace.timeDeriv u t (EvolutionSpace.value v t) =
      (∫ t in (0 : ℝ)..T, f t (Φ t)) - ∫ t in (0 : ℝ)..T, A (EvolutionSpace.value u t) (Φ t) := by
    rw [← intervalIntegral.integral_sub hI_f hI_a, intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp heq,
      (ae_restrict_iff' measurableSet_Ioo).mp hΦ_mem.coeFn_toLp] with t ht hΦt htI
    rw [hv_val, hΦt htI]
    have h1 := congrArg (fun L : StrongDual ℝ V ↦ L (Φ t)) (ht htI)
    rw [add_apply] at h1; linarith only [h1]
  have hvalU : (fun t ↦ ι (EvolutionSpace.value u t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ gU (Set.projIcc 0 T hT.le t) :=
    EvolutionSpace.value_ae_eq_toContinuousMap hT u
  have hRHS : ∫ t in (0 : ℝ)..T, EvolutionSpace.timeDeriv v t (EvolutionSpace.value u t) =
      ∫ t in (0 : ℝ)..T, ⟪gU (Set.projIcc 0 T hT.le t), ι (Φ' t)⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hJΦ'_mem.coeFn_toLp,
      (ae_restrict_iff' measurableSet_Ioo).mp hvalU] with t ht hu_t htI
    rw [hv_dt, ht htI]
    change ι.gelfandDual (ι (Φ' t)) (EvolutionSpace.value u t) = _
    rw [ContinuousLinearMap.gelfandDual_apply, real_inner_comm, hu_t htI]
  rw [hvT, hv0, hgU0, inner_zero_right, zero_sub, hLHS, hRHS] at hibp
  change (∫ t in (0 : ℝ)..T, ⟪gU (Set.projIcc 0 T hT.le t), ι (Φ' t)⟫_ℝ) + ⟪B₀, ι (Φ 0)⟫_ℝ = _
  linarith only [hibp]

end EvolutionTransfer

section TransferredFormEvolution
variable {V H Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Form operator $A : V \toL V'$ transferred from `(mkDissipationOp ι κ hι).associatedFormL`. -/
def mkFormOpL (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2) : V →L[ℝ] StrongDual ℝ V :=
  ((mkDualEquiv (mkGraphEquiv ι κ hι hnorm)).symm.toLinearIsometry.toContinuousLinearMap.comp
    (mkDissipationOp ι κ hι).associatedFormL).comp
      (mkGraphEquiv ι κ hι hnorm).toLinearIsometry.toContinuousLinearMap

/-- Evaluation of `mkFormOpL`: $\langle A u, v \rangle = \langle \kappa u, \kappa v \rangle_Y$. -/
theorem mkFormOpL_apply (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2) (u v : V) :
    mkFormOpL ι κ hι hnorm u v = ⟪κ u, κ v⟫_ℝ := by
  rw [mkFormOpL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (mkDualEquiv (mkGraphEquiv ι κ hι hnorm)).symm
      ((mkDissipationOp ι κ hι).associatedFormL (mkGraphEquiv ι κ hι hnorm u)) v = _
  rw [mkDualEquiv_symm_apply, LinearPMap.associatedFormL_apply,
    mkGraphEquiv_eval, mkGraphEquiv_eval]

private lemma mkDualEquiv_mkFormOpL (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2) (u : V) :
    mkDualEquiv (mkGraphEquiv ι κ hι hnorm) (mkFormOpL ι κ hι hnorm u) =
      (mkDissipationOp ι κ hι).associatedFormL (mkGraphEquiv ι κ hι hnorm u) := by
  let e := mkGraphEquiv ι κ hι hnorm
  ext v
  rw [mkDualEquiv_apply, mkFormOpL_apply, LinearPMap.associatedFormL_apply, mkGraphEquiv_eval]
  have hv := mkGraphEquiv_eval ι κ hι hnorm (e.symm v)
  rw [e.apply_symm_apply] at hv; rw [hv]

/-- Operator-norm bound $\|A\|_{\mathcal L(V, V')} \le 1$ for `mkFormOpL`. -/
theorem norm_mkFormOpL_le (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2) :
    ‖mkFormOpL ι κ hι hnorm‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, ← (mkDualEquiv (mkGraphEquiv ι κ hι hnorm)).norm_map, mkDualEquiv_mkFormOpL]
  calc ‖(mkDissipationOp ι κ hι).associatedFormL (mkGraphEquiv ι κ hι hnorm u)‖
      ≤ ‖(mkDissipationOp ι κ hι).associatedFormL‖ * ‖mkGraphEquiv ι κ hι hnorm u‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖u‖ := by
        rw [(mkGraphEquiv ι κ hι hnorm).norm_map]
        exact mul_le_mul_of_nonneg_right
          (mkDissipationOp ι κ hι).norm_associatedFormL_le (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- Energy-norm identity $\langle A u, u \rangle + \|\iota u\|_H^2 = \|u\|_V^2$. -/
theorem mkFormOpL_add_field_sq (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2) (u : V) :
    mkFormOpL ι κ hι hnorm u u + ‖ι u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [mkFormOpL_apply, real_inner_self_eq_norm_sq, hnorm]; ring

private lemma pointwise_transferred_eq_iff (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y)
    (hι : Function.Injective ι) (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2)
    {d f : StrongDual ℝ V} {v : V}
    {d' : StrongDual ℝ (mkDissipationOp ι κ hι).GraphSpace}
    {v' : (mkDissipationOp ι κ hι).GraphSpace}
    (hv : v' = mkGraphEquiv ι κ hι hnorm v)
    (hd : d' = mkDualEquiv (mkGraphEquiv ι κ hι hnorm) d) :
    d + mkFormOpL ι κ hι hnorm v = f ↔
      d' + (mkDissipationOp ι κ hι).associatedFormL v' =
        mkDualEquiv (mkGraphEquiv ι κ hι hnorm) f := by
  subst hv; subst hd
  rw [← mkDualEquiv_mkFormOpL, ← map_add]
  exact (mkDualEquiv (mkGraphEquiv ι κ hι hnorm)).injective.eq_iff.symm

private lemma pointwise_norm_sq_of_eq {A B : Type*} [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] (f : A → B) {x y : A} {z : B} (hxy : x = y) (hfx : f y = z) :
    ‖f x‖ ^ 2 = ⟪z, z⟫_ℝ := by
  subst hxy; rw [hfx, real_inner_self_eq_norm_sq]

private lemma pointwise_eval_of_eq {A : Type*} (f : A → ℝ) {x y : A} {r : ℝ}
    (hxy : x = y) (hfy : f y = r) : f x = r := by
  subst hxy; exact hfy

private lemma transferred_eq_iff (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2) {T : ℝ}
    {f : ℝ → StrongDual ℝ V} (u : EvolutionSpace ι 0 T) :
    (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv u τ + mkFormOpL ι κ hι hnorm (EvolutionSpace.value u τ) = f τ) ↔
    (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv
        (mkEvolutionEquiv ι (mkDissipationOp ι κ hι).graphInclL (mkGraphEquiv ι κ hι hnorm)
          (mkGraphEquiv_incl ι κ hι hnorm) T u) τ +
        (mkDissipationOp ι κ hι).associatedFormL
          (EvolutionSpace.value
            (mkEvolutionEquiv ι (mkDissipationOp ι κ hι).graphInclL (mkGraphEquiv ι κ hι hnorm)
              (mkGraphEquiv_incl ι κ hι hnorm) T u) τ) =
          mkDualEquiv (mkGraphEquiv ι κ hι hnorm) (f τ)) := by
  have hv := mkEvolutionEquiv_value_ae ι (mkDissipationOp ι κ hι).graphInclL
    (mkGraphEquiv ι κ hι hnorm) (mkGraphEquiv_incl ι κ hι hnorm) T u
  have hd := mkEvolutionEquiv_timeDeriv_ae ι (mkDissipationOp ι κ hι).graphInclL
    (mkGraphEquiv ι κ hι hnorm) (mkGraphEquiv_incl ι κ hι hnorm) T u
  constructor <;> intro h
  · filter_upwards [h, hv, hd] with τ hτ hvt hdt
    exact (pointwise_transferred_eq_iff ι κ hι hnorm hvt hdt).mp hτ
  · filter_upwards [h, hv, hd] with τ hτ hvt hdt
    exact (pointwise_transferred_eq_iff ι κ hι hnorm hvt hdt).mpr hτ

variable [CompleteSpace V] [CompleteSpace H] [CompleteSpace Y]

/-- Transferred half-scale contraction semigroup $T_{1/2}$ on $V$. -/
def transferredHalfSemigroup (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2)
    (hd : Dense ((mkDissipationOp ι κ hι).domain : Set H)) : ContractionSemigroup V :=
  similarContraction
    ((mkDissipationOp ι κ hι).formHalfSemigroup (mkDissipationOp_isClosed ι κ hι hnorm) hd)
    (mkGraphEquiv ι κ hι hnorm).symm

/-- Transferred extrapolated contraction semigroup $T_{-1/2}$ on $V'$. -/
def transferredExtrapolatedSemigroup (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2)
    (hd : Dense ((mkDissipationOp ι κ hι).domain : Set H)) :
    ContractionSemigroup (StrongDual ℝ V) :=
  similarContraction
    ((mkDissipationOp ι κ hι).formExtrapolatedSemigroup (mkDissipationOp_isClosed ι κ hι hnorm) hd)
    (mkDualEquiv (mkGraphEquiv ι κ hι hnorm)).symm

/-- Intertwining between `transferredHalfSemigroup` and the base semigroup on $H$. -/
theorem transferredHalfSemigroup_intertwine (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y)
    (hι : Function.Injective ι) (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2)
    (hd : Dense ((mkDissipationOp ι κ hι).domain : Set H)) (t : ℝ≥0) (v : V) :
    ι (transferredHalfSemigroup ι κ hι hnorm hd t v) =
      (mkDissipationOp ι κ hι).negAdjointCompSemigroup
        (mkDissipationOp_isClosed ι κ hι hnorm) hd t (ι v) := by
  let e := mkGraphEquiv ι κ hι hnorm
  rw [transferredHalfSemigroup, similarContraction_symm_apply]
  have h1 := mkGraphEquiv_incl ι κ hι hnorm (e.symm
    ((mkDissipationOp ι κ hι).formHalfSemigroup (mkDissipationOp_isClosed ι κ hι hnorm) hd t (e v)))
  rw [e.apply_symm_apply] at h1
  rw [← h1, LinearPMap.formHalfSemigroup_intertwine, mkGraphEquiv_incl]

/-- Dual-action formula for `transferredExtrapolatedSemigroup`. -/
theorem transferredExtrapolatedSemigroup_apply (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y)
    (hι : Function.Injective ι) (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2)
    (hd : Dense ((mkDissipationOp ι κ hι).domain : Set H)) (t : ℝ≥0)
    (ℓ : StrongDual ℝ V) (v : V) :
    transferredExtrapolatedSemigroup ι κ hι hnorm hd t ℓ v =
      ℓ (transferredHalfSemigroup ι κ hι hnorm hd t v) := by
  rw [transferredExtrapolatedSemigroup, similarContraction_symm_apply, mkDualEquiv_symm_apply,
    LinearPMap.formExtrapolatedSemigroup_apply, mkDualEquiv_apply, transferredHalfSemigroup,
    similarContraction_symm_apply]

/-- `transferredExtrapolatedSemigroup` extends the base semigroup on $H$ via `ι.gelfandDual`. -/
theorem transferredExtrapolatedSemigroup_gelfandDual (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y)
    (hι : Function.Injective ι) (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2)
    (hd : Dense ((mkDissipationOp ι κ hι).domain : Set H)) (t : ℝ≥0) (x : H) :
    transferredExtrapolatedSemigroup ι κ hι hnorm hd t (ι.gelfandDual x) =
      ι.gelfandDual ((mkDissipationOp ι κ hι).negAdjointCompSemigroup
        (mkDissipationOp_isClosed ι κ hι hnorm) hd t x) := by
  have hg := mkDualEquiv_gelfandDual ι (mkDissipationOp ι κ hι).graphInclL
    (mkGraphEquiv ι κ hι hnorm) (mkGraphEquiv_incl ι κ hι hnorm)
  rw [transferredExtrapolatedSemigroup, similarContraction_symm_apply, hg x,
    LinearPMap.formExtrapolatedSemigroup_gelfandDual, ← hg, LinearIsometryEquiv.symm_apply_apply]

/-- Restriction of the extrapolated generator to $V$: $A_{-1/2}(\iota^* \iota v) = -A v$. -/
theorem transferredExtrapolatedSemigroup_generator_restrict (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y)
    (hι : Function.Injective ι) (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2)
    (hd : Dense ((mkDissipationOp ι κ hι).domain : Set H)) (v : V) :
    ∃ hmem : ι.gelfandDual (ι v) ∈
        (StronglyContinuousSemigroup.generator
          (transferredExtrapolatedSemigroup ι κ hι hnorm hd).toStronglyContinuousSemigroup).domain,
      StronglyContinuousSemigroup.generator
          (transferredExtrapolatedSemigroup ι κ hι hnorm hd).toStronglyContinuousSemigroup
          ⟨ι.gelfandDual (ι v), hmem⟩ = -mkFormOpL ι κ hι hnorm v := by
  let K := mkDissipationOp ι κ hι
  let e := mkGraphEquiv ι κ hι hnorm
  let S' := K.formExtrapolatedSemigroup (mkDissipationOp_isClosed ι κ hι hnorm) hd
  obtain ⟨hmem_g, hgen_g⟩ := K.formExtrapolatedSemigroup_generator_gelfandDual
    (mkDissipationOp_isClosed ι κ hι hnorm) hd (e v)
  have hfe : mkDualEquiv e (ι.gelfandDual (ι v)) =
      K.graphInclL.gelfandDual (K.graphInclL (e v)) := by
    rw [mkDualEquiv_gelfandDual ι K.graphInclL e (mkGraphEquiv_incl ι κ hι hnorm),
      mkGraphEquiv_incl]
  have hx : mkDualEquiv e (ι.gelfandDual (ι v)) ∈
      S'.toStronglyContinuousSemigroup.generator.domain := by
    rw [hfe]; exact hmem_g
  have hy : S'.toStronglyContinuousSemigroup.generator ⟨_, hx⟩ = -(K.associatedFormL (e v)) := by
    have hsub : (⟨_, hx⟩ : S'.toStronglyContinuousSemigroup.generator.domain) = ⟨_, hmem_g⟩ :=
      Subtype.ext hfe
    rw [hsub, hgen_g]
  obtain ⟨hmem, hgen⟩ := similarContraction_symm_generator_apply S' (mkDualEquiv e) hx hy
  refine ⟨hmem, hgen.trans ?_⟩
  rw [map_neg, ← mkDualEquiv_mkFormOpL ι κ hι hnorm v, LinearIsometryEquiv.symm_apply_apply]

private lemma existsUnique_of_equiv {α β : Type*} (e : α ≃ β) {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ a, P a ↔ Q (e a)) (hQ : ∃! b, Q b) : ∃! a, P a := by
  obtain ⟨b, hb, huniq⟩ := hQ
  refine ⟨e.symm b, (hPQ _).mpr (by rwa [e.apply_symm_apply]), fun a ha ↦ ?_⟩
  exact (e.symm_apply_apply a).symm.trans (congrArg e.symm (huniq (e a) ((hPQ a).mp ha)))

private lemma memLp_mkDualEquiv_comp {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (e : V₁ ≃ₗᵢ[ℝ] V₂) {T : ℝ}
    {f : ℝ → StrongDual ℝ V₁} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun τ ↦ mkDualEquiv e (f τ)) 2 (volume.restrict (Ioo 0 T)) :=
  (mkDualEquiv e).toLinearIsometry.toContinuousLinearMap.comp_memLp' hf

/-- Polymorphic existence and uniqueness for the transferred form evolution equation
$\dot u + A u = f$ with $u(0) = B_0$. -/
theorem existsUnique_transferred_formEvolution [SeparableSpace H] [SeparableSpace Y]
    (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y) (hι : Function.Injective ι)
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2)
    (hd : Dense ((mkDissipationOp ι κ hι).domain : Set H)) {T : ℝ} (hT : 0 < T) (B₀ : H)
    {f : ℝ → StrongDual ℝ V} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∃! u : EvolutionSpace ι 0 T,
      (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        EvolutionSpace.timeDeriv u τ + mkFormOpL ι κ hι hnorm (EvolutionSpace.value u τ) = f τ) ∧
      EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀ := by
  let K := mkDissipationOp ι κ hι
  let e := mkGraphEquiv ι κ hι hnorm
  let _ : CompleteSpace K.GraphSpace :=
    K.completeSpace_graphSpace (mkDissipationOp_isClosed ι κ hι hnorm)
  let ev := mkEvolutionEquiv ι K.graphInclL e (mkGraphEquiv_incl ι κ hι hnorm) T
  refine existsUnique_of_equiv ev.toEquiv (fun u ↦ ?_)
    (K.existsUnique_formEvolution (mkDissipationOp_isClosed ι κ hι hnorm) hd hT B₀
      (memLp_mkDualEquiv_comp e hf))
  refine and_congr (transferred_eq_iff ι κ hι hnorm u) ?_
  have hg := mkEvolutionEquiv_toContinuousMap ι K.graphInclL e (mkGraphEquiv_incl ι κ hι hnorm)
    hT u
  exact Eq.congr_left (congrArg (fun g : C(Icc 0 T, H) ↦ g ⟨0, left_mem_Icc.mpr hT.le⟩) hg.symm)

/-- Polymorphic variation-of-constants formula in $V'$ for the transferred form evolution. -/
theorem transferred_formEvolution_voc (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y)
    (hι : Function.Injective ι) (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2)
    (hd : Dense ((mkDissipationOp ι κ hι).domain : Set H)) {T : ℝ} (hT : 0 < T) {B₀ : H}
    {f : ℝ → StrongDual ℝ V} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {u : EvolutionSpace ι 0 T}
    (heq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv u τ + mkFormOpL ι κ hι hnorm (EvolutionSpace.value u τ) = f τ)
    (hu₀ : EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀)
    (t : Icc 0 T) :
    ι.gelfandDual (EvolutionSpace.toContinuousMap hT u t) =
      ι.gelfandDual (((mkDissipationOp ι κ hι).negAdjointCompSemigroup
        (mkDissipationOp_isClosed ι κ hι hnorm) hd).toStronglyContinuousSemigroup.realOperator
          (t : ℝ) B₀) +
      ∫ τ in (0 : ℝ)..(t : ℝ),
        StronglyContinuousSemigroup.realOperator
          (transferredExtrapolatedSemigroup ι κ hι hnorm hd).toStronglyContinuousSemigroup
          ((t : ℝ) - τ) (f τ) := by
  let K := mkDissipationOp ι κ hι
  let hcl := mkDissipationOp_isClosed ι κ hι hnorm
  let e := mkGraphEquiv ι κ hι hnorm
  let _ : CompleteSpace K.GraphSpace := K.completeSpace_graphSpace hcl
  let ev := mkEvolutionEquiv ι K.graphInclL e (mkGraphEquiv_incl ι κ hι hnorm) T
  let S'K := (K.formExtrapolatedSemigroup hcl hd).toStronglyContinuousSemigroup
  have hfK : MemLp (fun τ ↦ mkDualEquiv e (f τ)) 2 (volume.restrict (Ioo 0 T)) :=
    (mkDualEquiv e).toLinearIsometry.toContinuousLinearMap.comp_memLp' hf
  let g₁ : C(Icc 0 T, H) := EvolutionSpace.toContinuousMap hT (ev u)
  let g₂ : C(Icc 0 T, H) := EvolutionSpace.toContinuousMap hT u
  have hg : g₁ = g₂ :=
    mkEvolutionEquiv_toContinuousMap ι K.graphInclL e (mkGraphEquiv_incl ι κ hι hnorm) hT u
  have hvoc := K.formEvolution_eq_variationOfConstants hcl hd hT hfK
    ((transferred_eq_iff ι κ hι hnorm u).mp heq)
    (show g₁ ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀ by rw [hg]; exact hu₀) t.2
  have hdual : ∀ x : H, (mkDualEquiv e).symm (K.graphInclL.gelfandDual x) = ι.gelfandDual x :=
    fun x ↦ by
      rw [← mkDualEquiv_gelfandDual ι K.graphInclL e (mkGraphEquiv_incl ι κ hι hnorm) x,
        LinearIsometryEquiv.symm_apply_apply]
  have hmap : (mkDualEquiv e).symm (K.graphInclL.gelfandDual (g₁ t)) =
      (mkDualEquiv e).symm (K.graphInclL.gelfandDual
          ((K.negAdjointCompSemigroup hcl hd).toStronglyContinuousSemigroup.realOperator
            (t : ℝ) B₀) +
        ∫ τ in (0 : ℝ)..(t : ℝ), S'K.realOperator ((t : ℝ) - τ) (mkDualEquiv e (f τ))) :=
    congrArg (mkDualEquiv e).symm hvoc
  rw [hg, map_add] at hmap
  change ι.gelfandDual (g₂ t) = _
  have hleft : (mkDualEquiv e).symm (K.graphInclL.gelfandDual (g₂ t)) = ι.gelfandDual (g₂ t) :=
    hdual (g₂ t)
  have hright1 : (mkDualEquiv e).symm (K.graphInclL.gelfandDual
      ((K.negAdjointCompSemigroup hcl hd).toStronglyContinuousSemigroup.realOperator
        (t : ℝ) B₀)) =
      ι.gelfandDual
        ((K.negAdjointCompSemigroup hcl hd).toStronglyContinuousSemigroup.realOperator
          (t : ℝ) B₀) :=
    hdual _
  rw [hleft, hright1] at hmap
  have hInt : IntervalIntegrable
      (fun τ ↦ S'K.realOperator ((t : ℝ) - τ) (mkDualEquiv e (f τ))) volume 0 (t : ℝ) := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hmeas : AEStronglyMeasurable
        (fun τ ↦ S'K.realOperator ((t : ℝ) - τ) (mkDualEquiv e (f τ)))
        (volume.restrict (Ioo 0 T)) :=
      hfK.aestronglyMeasurable.apply_of_forall_of_continuousAt
        (g := fun τ ℓ ↦ S'K.realOperator ((t : ℝ) - τ) ℓ)
        (fun ℓ ↦ ((S'K.continuous_realOperator_apply ℓ).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun τ ↦ (S'K.realOperator ((t : ℝ) - τ)).continuous.continuousAt)
    have hint : IntegrableOn
        (fun τ ↦ S'K.realOperator ((t : ℝ) - τ) (mkDualEquiv e (f τ))) (Ioo 0 T) := by
      refine (hfK.integrable one_le_two).norm.mono' hmeas (Eventually.of_forall fun τ ↦ ?_)
      have hc := (K.formExtrapolatedSemigroup hcl hd).contracting_real ((t : ℝ) - τ)
      exact ((S'K.realOperator ((t : ℝ) - τ)).le_opNorm _).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1).mpr
      (hint.mono_set (Ioo_subset_Ioo_right t.2.2))
  have hcomm := (mkDualEquiv e).symm.toLinearIsometry.toContinuousLinearMap
    |>.intervalIntegral_comp_comm hInt
  rw [hmap]; congr 1
  change (mkDualEquiv e).symm.toLinearIsometry.toContinuousLinearMap
    (∫ τ in (0 : ℝ)..(t : ℝ), S'K.realOperator ((t : ℝ) - τ) (mkDualEquiv e (f τ))) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change (mkDualEquiv e).symm (S'K.realOperator ((t : ℝ) - τ) (mkDualEquiv e (f τ))) = _
  rw [transferredExtrapolatedSemigroup, similarContraction_symm_realOperator_apply]

private lemma intervalIntegral_congr_ae_Ioo {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᵐ τ ∂volume.restrict (Ioo 0 t), f τ = g τ) :
    ∫ τ in (0 : ℝ)..t, f τ = ∫ τ in (0 : ℝ)..t, g τ := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp h)

private lemma add_two_mul_congr {a₁ a₂ b₁ b₂ c d₁ d₂ : ℝ}
    (h : a₁ + 2 * b₁ = c + 2 * d₁) (ha : a₁ = a₂) (hb : b₁ = b₂) (hd : d₁ = d₂) :
    a₂ + 2 * b₂ = c + 2 * d₂ := by
  subst ha; subst hb; subst hd; exact h

/-- Polymorphic energy identity for the transferred form evolution equation. -/
theorem transferred_formEvolution_energy_identity (ι : V →L[ℝ] H) (κ : V →L[ℝ] Y)
    (hι : Function.Injective ι) (hnorm : ∀ v : V, ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + ‖κ v‖ ^ 2)
    {T : ℝ} (hT : 0 < T) {B₀ : H} {f : ℝ → StrongDual ℝ V}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) {u : EvolutionSpace ι 0 T}
    (heq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv u τ + mkFormOpL ι κ hι hnorm (EvolutionSpace.value u τ) = f τ)
    (hu₀ : EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀)
    (t : Icc 0 T) :
    ‖EvolutionSpace.toContinuousMap hT u t‖ ^ 2 +
      2 * ∫ τ in (0 : ℝ)..(t : ℝ), ⟪κ (EvolutionSpace.value u τ), κ (EvolutionSpace.value u τ)⟫_ℝ =
    ‖B₀‖ ^ 2 + 2 * ∫ τ in (0 : ℝ)..(t : ℝ), f τ (EvolutionSpace.value u τ) := by
  let K := mkDissipationOp ι κ hι
  let hcl := mkDissipationOp_isClosed ι κ hι hnorm
  let e := mkGraphEquiv ι κ hι hnorm
  let _ : CompleteSpace K.GraphSpace := K.completeSpace_graphSpace hcl
  let ev := mkEvolutionEquiv ι K.graphInclL e (mkGraphEquiv_incl ι κ hι hnorm) T
  have hfK : MemLp (fun τ ↦ mkDualEquiv e (f τ)) 2 (volume.restrict (Ioo 0 T)) :=
    (mkDualEquiv e).toLinearIsometry.toContinuousLinearMap.comp_memLp' hf
  let g₁ : C(Icc 0 T, H) := EvolutionSpace.toContinuousMap hT (ev u)
  let g₂ : C(Icc 0 T, H) := EvolutionSpace.toContinuousMap hT u
  have hg : g₁ = g₂ :=
    mkEvolutionEquiv_toContinuousMap ι K.graphInclL e (mkGraphEquiv_incl ι κ hι hnorm) hT u
  have hE : ‖g₁ t‖ ^ 2 +
      2 * ∫ τ in (0 : ℝ)..(t : ℝ), ‖K.graphEvalL (EvolutionSpace.value (ev u) τ)‖ ^ 2 =
    ‖B₀‖ ^ 2 + 2 * ∫ τ in (0 : ℝ)..(t : ℝ), mkDualEquiv e (f τ) (EvolutionSpace.value (ev u) τ) :=
    K.formEvolution_energy_identity hcl hT hfK ((transferred_eq_iff ι κ hι hnorm u).mp heq)
      (show g₁ ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀ by rw [hg]; exact hu₀) t.2
  have hval_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 (t : ℝ)),
      EvolutionSpace.value (ev u) τ = e (EvolutionSpace.value u τ) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
      (mkEvolutionEquiv_value_ae ι K.graphInclL e (mkGraphEquiv_incl ι κ hι hnorm) T u)
  have h1 : ∫ τ in (0 : ℝ)..(t : ℝ), ‖K.graphEvalL (EvolutionSpace.value (ev u) τ)‖ ^ 2 =
      ∫ τ in (0 : ℝ)..(t : ℝ), ⟪κ (EvolutionSpace.value u τ), κ (EvolutionSpace.value u τ)⟫_ℝ :=
    intervalIntegral_congr_ae_Ioo t.2.1 <| hval_ae.mono fun τ hτ ↦
      pointwise_norm_sq_of_eq (fun x ↦ K.graphEvalL x) hτ (mkGraphEquiv_eval ι κ hι hnorm _)
  have h2 : ∫ τ in (0 : ℝ)..(t : ℝ), mkDualEquiv e (f τ) (EvolutionSpace.value (ev u) τ) =
      ∫ τ in (0 : ℝ)..(t : ℝ), f τ (EvolutionSpace.value u τ) :=
    intervalIntegral_congr_ae_Ioo t.2.1 <| hval_ae.mono fun τ hτ ↦
      pointwise_eval_of_eq (fun x ↦ mkDualEquiv e (f τ) x) hτ
        (by rw [mkDualEquiv_apply, e.symm_apply_apply])
  exact add_two_mul_congr hE (congrArg (fun g : C(Icc 0 T, H) ↦ ‖g t‖ ^ 2) hg) h1 h2

end TransferredFormEvolution

end Papers.arxiv_2608_05606
