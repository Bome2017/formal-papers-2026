module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Oliver R. A. Dunbar,
   "Likelihood-informed dimension reduction across tempered Bayesian posteriors",
   arXiv:2605.21717 (v1), https://arxiv.org/abs/2605.21717. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.Probability.LogSobolev.SubspaceGaussian
public import Papers.arxiv_2605_21717.Defs

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Information-Theoretic Bounds, Whitening, and Subspace LSI Structure

Formalizes the probabilistic, geometric, and information-theoretic results of Arne Bouillon and
Oliver R. A. Dunbar, *Likelihood-informed dimension reduction across tempered Bayesian posteriors*
(`arXiv:2605.21717v1`) under standard Lean axioms: (1) Bayesian joint marginals and a.s. conditional
posterior, (2) coordinate splitting, disintegration of `reducedMarginalLikelihood`, the 1D Gaussian
counterexample to the `y'`-integral typo in `eq:bip:approx-post`, and repaired normalization,
(3) 1-sample Monte Carlo equivalence (Remark 1), (4) whitening and kernel/column-space duality
(Remark 2), (5) subspace LSI (`cor:joint`, `ass:joint → ass:prior`, linear-Gaussian), and
(6) Appendix A PMI chain rule, Gibbs nonnegativity, two-term KL bound, and `ENNReal` mutual
information decomposition.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2605_21717

/-! ### 1. Joint measure marginals and regular conditional Bayesian posterior -/

section JointPosterior

/-- The first marginal of `bayesianJointMeasure π₀ Γ G` recovers the prior `π₀`. -/
theorem map_fst_bayesianJointMeasure {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G) :
    (bayesianJointMeasure π₀ Γ G).map
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) = π₀ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [bayesianJointMeasure_def, Measure.map_map
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).continuous.measurable (by fun_prop)]
  change (π₀.prod (multivariateGaussian 0 Γ)).map Prod.fst = π₀
  rw [Measure.map_fst_prod]; simp

/-- Regular conditional distribution of `X` given `Y` under `bayesianJointMeasure π₀ Γ G`
equals `bayesianPosterior π₀ Γ G y` almost surely under `evidenceMeasure π₀ Γ G`. -/
theorem condDistrib_bayesianJointMeasure {ι κ : Type*} [Finite ι]
    [StandardBorelSpace (EuclideanSpace ℝ ι)] [Fintype κ] [DecidableEq κ]
    {π₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)] :
    condDistrib (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.fst)
        (fun z ↦ z.snd) (bayesianJointMeasure π₀ Γ G)
      =ᵐ[evidenceMeasure π₀ Γ G] fun y ↦ bayesianPosterior π₀ Γ G y := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let P := π₀.prod (multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ)
  let f : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →
      WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
    fun p ↦ WithLp.toLp 2 (p.1, G p.1 + p.2)
  have hf : Measurable f := by fun_prop
  have hfst : Measurable (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.fst) :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).continuous.measurable
  have hsndL : Measurable (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).continuous.measurable
  have hsnd : Measurable (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦ z.snd) :=
    hsndL
  have hsum : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ G p.1 + p.2) :=
    (hG.comp measurable_fst).add measurable_snd
  have hjoint : bayesianJointMeasure π₀ Γ G = P.map f := bayesianJointMeasure_def π₀ Γ G
  have hevid : evidenceMeasure π₀ Γ G = P.map (fun p ↦ G p.1 + p.2) := by
    rw [evidenceMeasure_def, hjoint, Measure.map_map hsndL hf]; rfl
  have hmap_snd : (bayesianJointMeasure π₀ Γ G).map (fun z ↦ z.snd) = evidenceMeasure π₀ Γ G :=
    (evidenceMeasure_def π₀ Γ G).symm
  have hP_fst : P.map Prod.fst = π₀ := by simp [P, Measure.map_fst_prod]
  have hP_snd : P.map Prod.snd = multivariateGaussian 0 Γ := by simp [P, Measure.map_snd_prod]
  have hind : IndepFun (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → _) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hP_fst, hP_snd]; simp [P]
  have h1 := (condDistrib_ae_eq_iff_measure_eq_compProd hsum.aemeasurable
    measurable_fst.aemeasurable _).mp
    (condDistrib_eq_anisotropicGibbsPosteriorKernel hΓ hG measurable_fst measurable_snd
      hP_fst hP_snd hind)
  have hcomp_prod : (bayesianJointMeasure π₀ Γ G).map (fun z ↦ (z.snd, z.fst)) =
      ((bayesianJointMeasure π₀ Γ G).map (fun z ↦ z.snd)) ⊗ₘ
        anisotropicGibbsPosteriorKernel π₀ hΓ.posSemidef hG := by
    rw [hmap_snd, hevid, ← h1, hjoint, Measure.map_map (hsnd.prodMk hfst) hf]; rfl
  have hae := (condDistrib_ae_eq_iff_measure_eq_compProd
    hsnd.aemeasurable hfst.aemeasurable _).mpr hcomp_prod
  rw [hmap_snd] at hae
  filter_upwards [hae] with y hy
  rw [hy, anisotropicGibbsPosteriorKernel_apply, bayesianPosterior_def]

end JointPosterior

/-! ### 2. Coordinate splitting, approximate marginal likelihood, and normalization -/

section CoordinateSplitting

/-- Reconstruction identity $U_r U_r^\top x + U_\perp U_\perp^\top x = x$. -/
theorem splitEquiv_reconstruct {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {U_r : Matrix α β ℝ} {U_perp : Matrix α γ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    (x : EuclideanSpace ℝ α) :
    U_r.toEuclideanLin (U_rᵀ.toEuclideanLin x) +
      U_perp.toEuclideanLin (U_perpᵀ.toEuclideanLin x) = x := by
  have h := (splitEquiv hU).symm_apply_apply x
  rw [splitEquiv_apply, splitEquiv_symm_apply] at h; exact h

private lemma multivariateGaussianPDFReal_le_const {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosDef) (m y : EuclideanSpace ℝ κ) :
    multivariateGaussianPDFReal m S y ≤
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [multivariateGaussianPDFReal_def]; dsimp only
  have hdet : 0 < S.det := hS.det_pos
  have hexp : Real.exp (-⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫_ℝ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hinner : ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫_ℝ =
        star (y - m).ofLp ⬝ᵥ (S⁻¹ *ᵥ (y - m).ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    linarith [hinner ▸ hS.inv.posSemidef.dotProduct_mulVec_nonneg (y - m).ofLp]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma measurable_gaussianPDFReal_mean {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) :
    Measurable fun m : EuclideanSpace ℝ κ ↦ multivariateGaussianPDFReal m S y := by
  have heq : (fun m : EuclideanSpace ℝ κ ↦ multivariateGaussianPDFReal m S y) =
      fun m ↦ (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫_ℝ / 2) := by
    ext m; rw [multivariateGaussianPDFReal_def]
  rw [heq]
  have hlin : Continuous (fun m : EuclideanSpace ℝ κ ↦ S⁻¹.toEuclideanLin (y - m)) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp (continuous_const.sub continuous_id)
  have hinner : Continuous (fun m : EuclideanSpace ℝ κ ↦ ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫_ℝ) :=
    (continuous_const.sub continuous_id).inner hlin
  exact measurable_const.mul ((hinner.measurable.neg.div_const 2).exp)

private lemma reducedPDF_meas_int {ι ι₁ ι₂ κ κ₁ : Type*}
    [Finite ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    {μ : Measure (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂)} [IsFiniteMeasure μ]
    (y : EuclideanSpace ℝ κ) :
    let f : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → ℝ := fun p ↦
      multivariateGaussianPDFReal
        (V_sᵀ.toEuclideanLin (G (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2)))
        (V_sᵀ * Γ * V_s) (V_sᵀ.toEuclideanLin y)
    Measurable f ∧ Integrable f μ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  intro f
  have hS : (V_sᵀ * Γ * V_s).PosDef := hV.posDef_conj hΓ
  have hrec : Measurable (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
      U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2) :=
    (U_r.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst).measurable.add
      (U_perp.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd).measurable
  have hf_m : Measurable f :=
    (measurable_gaussianPDFReal_mean (V_sᵀ * Γ * V_s) (V_sᵀ.toEuclideanLin y)).comp
      (V_sᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp (hG.comp hrec))
  refine ⟨hf_m, (integrable_const ((2 * Real.pi) ^ (-(Fintype.card κ₁ : ℝ) / 2) *
    (V_sᵀ * Γ * V_s).det ^ (-(1 : ℝ) / 2))).mono' hf_m.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)⟩
  rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)]
  exact multivariateGaussianPDFReal_le_const hS _ _

section ReducedLikelihood
variable {ι ι₁ ι₂ κ κ₁ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]

/-- Integrating `reducedMarginalLikelihood` against `π₀` recovers the `V_sᵀ`-marginal
evidence density $\pi_{Y_s}(V_s^\top y)$. -/
theorem reducedMarginalLikelihood_integral_eq_evidence_marginal
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀] (y : EuclideanSpace ℝ κ) :
    ∫ x, reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
        (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x) ∂π₀ =
      ∫ x, multivariateGaussianPDFReal
        (V_sᵀ.toEuclideanLin (G x)) (V_sᵀ * Γ * V_s) (V_sᵀ.toEuclideanLin y) ∂π₀ := by
  let f : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → ℝ := fun p ↦
    multivariateGaussianPDFReal
      (V_sᵀ.toEuclideanLin (G (U_r.toEuclideanLin p.1 + U_perp.toEuclideanLin p.2)))
      (V_sᵀ * Γ * V_s) (V_sᵀ.toEuclideanLin y)
  have hUr_m : Measurable U_rᵀ.toEuclideanLin :=
    U_rᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hUp_m : Measurable U_perpᵀ.toEuclideanLin :=
    U_perpᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have : IsFiniteMeasure (π₀.map fun x ↦ (U_rᵀ.toEuclideanLin x, U_perpᵀ.toEuclideanLin x)) :=
    Measure.isFiniteMeasure_map π₀ _
  obtain ⟨hf_m, hf_int⟩ := reducedPDF_meas_int hG hΓ U_r U_perp hV
    (μ := π₀.map fun x ↦ (U_rᵀ.toEuclideanLin x, U_perpᵀ.toEuclideanLin x)) y
  have hcomp_eq : (π₀.map U_rᵀ.toEuclideanLin) ⊗ₘ
      condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ =
      π₀.map fun x ↦ (U_rᵀ.toEuclideanLin x, U_perpᵀ.toEuclideanLin x) :=
    ((condDistrib_ae_eq_iff_measure_eq_compProd (μ := π₀) hUr_m.aemeasurable hUp_m.aemeasurable
      (condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀)).mp
      Filter.EventuallyEq.rfl).symm
  have h1 : ∫ x, reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
        (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x) ∂π₀ =
      ∫ x_r, (∫ x_perp, f (x_r, x_perp)
        ∂condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r)
        ∂(π₀.map U_rᵀ.toEuclideanLin) := by
    rw [integral_map hUr_m.aemeasurable
      (hf_int.aestronglyMeasurable.integral_condDistrib_map hUr_m.aemeasurable hUp_m.aemeasurable)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [reducedMarginalLikelihood_def]
  have hf_comp : Integrable f ((π₀.map U_rᵀ.toEuclideanLin) ⊗ₘ
      condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀) := hcomp_eq.symm ▸ hf_int
  rw [h1, ← Measure.integral_compProd hf_comp, hcomp_eq,
    integral_map (hUr_m.prodMk hUp_m).aemeasurable hf_m.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [f]; rw [splitEquiv_reconstruct hU x]

/-- Repaired normalizing partition for `reducedPosterior`: integrating over `x'` against `π₀` at
fixed `y` yields the `V_sᵀ`-marginal evidence density. -/
theorem reducedPosterior_normalizing_partition
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {U_r : Matrix ι ι₁ ℝ} {U_perp : Matrix ι ι₂ ℝ} (hU : IsOrthogonalSplit U_r U_perp)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀] (y : EuclideanSpace ℝ κ) :
    weightedGibbsPartition π₀
        (fun x ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
          (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x)) (fun _ ↦ 0) =
      ∫ x, multivariateGaussianPDFReal
        (V_sᵀ.toEuclideanLin (G x)) (V_sᵀ * Γ * V_s) (V_sᵀ.toEuclideanLin y) ∂π₀ := by
  rw [weightedGibbsPartition_def]
  simp only [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one]
  exact reducedMarginalLikelihood_integral_eq_evidence_marginal hG hΓ hU hV π₀ y

/-- The repaired `reducedPosterior` is a probability measure. -/
theorem isProbabilityMeasure_reducedPosterior
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀] (y : EuclideanSpace ℝ κ) :
    IsProbabilityMeasure (reducedPosterior π₀ Γ G U_r U_perp V_s y) := by
  rw [reducedPosterior_def]
  have hS : (V_sᵀ * Γ * V_s).PosDef := hV.posDef_conj hΓ
  have hUr_m : Measurable U_rᵀ.toEuclideanLin :=
    U_rᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hUp_m : Measurable U_perpᵀ.toEuclideanLin :=
    U_perpᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have : IsFiniteMeasure (π₀.map fun x ↦ (U_rᵀ.toEuclideanLin x, U_perpᵀ.toEuclideanLin x)) :=
    Measure.isFiniteMeasure_map π₀ _
  obtain ⟨hf_m, hf_int⟩ := reducedPDF_meas_int hG hΓ U_r U_perp hV
    (μ := π₀.map fun x ↦ (U_rᵀ.toEuclideanLin x, U_perpᵀ.toEuclideanLin x)) y
  have hA_int : Integrable (fun x ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
      (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x)) π₀ := by
    simpa only [reducedMarginalLikelihood_def] using
      hf_int.integral_condDistrib hUr_m.aemeasurable hUp_m.aemeasurable
  have hA_pos : ∀ᵐ x ∂π₀, 0 < reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
      (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x) := by
    refine ae_of_all _ fun x ↦ ?_
    rw [reducedMarginalLikelihood_def]
    let μx := condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ (U_rᵀ.toEuclideanLin x)
    let g : EuclideanSpace ℝ ι₂ → ℝ := fun x_perp ↦ multivariateGaussianPDFReal
      (V_sᵀ.toEuclideanLin (G (U_r.toEuclideanLin (U_rᵀ.toEuclideanLin x) +
        U_perp.toEuclideanLin x_perp))) (V_sᵀ * Γ * V_s) (V_sᵀ.toEuclideanLin y)
    have hgx_int : Integrable g μx := by
      refine (integrable_const ((2 * Real.pi) ^ (-(Fintype.card κ₁ : ℝ) / 2) *
        (V_sᵀ * Γ * V_s).det ^ (-(1 : ℝ) / 2))).mono'
        (hf_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x_perp ↦ ?_)
      rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)]
      exact multivariateGaussianPDFReal_le_const hS _ _
    have hsupp : Function.support g = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ (multivariateGaussianPDFReal_pos hS.det_pos _ _).ne'
    change 0 < ∫ x_perp, g x_perp ∂μx
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)
      hgx_int, hsupp, measure_univ]
    exact zero_lt_one
  exact isProbabilityMeasure_weightedGibbsPosterior hA_pos
    (by simpa [weightedGibbsLikelihood_def] using hA_int)

end ReducedLikelihood

/-- Integrating the Gaussian density multiplied by a constant `c` over `y'` yields `c`. -/
theorem integral_gaussianPDFReal_mul_const {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) (m : EuclideanSpace ℝ κ) (c : ℝ) :
    ∫ y', multivariateGaussianPDFReal m Γ y' * c ∂volume = c := by
  have hlint : ∫⁻ y', ENNReal.ofReal (multivariateGaussianPDFReal m Γ y') ∂volume = 1 := by
    have huniv : (multivariateGaussian m Γ) Set.univ = 1 := measure_univ
    rw [multivariateGaussian_eq_withDensity hΓ m,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    simpa only [multivariateGaussianPDF_def] using huniv
  have hpdf : ∫ y', multivariateGaussianPDFReal m Γ y' ∂volume = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y' ↦ multivariateGaussianPDFReal_nonneg m Γ y')
      (measurable_multivariateGaussianPDFReal m Γ).aestronglyMeasurable, hlint]
    simp
  rw [integral_mul_const, hpdf, one_mul]

/-- Concrete 1D Gaussian counterexample to the `y'`-integral normalizing constant in
`eq:bip:approx-post`: at $x = y = 0$ with $G = \mathrm{id}$, $\Gamma = 1$, $\pi_X = \mathcal{N}(0,
1)$, the `y'`-integral yields $(2\pi)^{-1/2}$ whereas $\pi_Y(0) = (4\pi)^{-1/2}$. -/
theorem approxPost_denominator_counterexample :
    (∫ y' : EuclideanSpace ℝ (Fin 1),
        multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          y' * multivariateGaussianPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ∂volume) ≠
      (∫ x' : EuclideanSpace ℝ (Fin 1),
        multivariateGaussianPDFReal x' (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 *
          multivariateGaussianPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) x' ∂volume) := by
  let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  have h1 : I1.PosDef := Matrix.PosDef.one
  have hhalf : ((2⁻¹ : ℝ) • I1).PosDef := h1.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  have hinv_half : ((2⁻¹ : ℝ) • I1)⁻¹ = (2 : ℝ) • I1 := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; norm_num
  have hlhs : (∫ y' : EuclideanSpace ℝ (Fin 1),
      multivariateGaussianPDFReal 0 I1 y' * multivariateGaussianPDFReal 0 I1 0 ∂volume) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    rw [integral_gaussianPDFReal_mul_const h1 0 _, multivariateGaussianPDFReal_def]; simp [I1]
  have hpoint : ∀ x' : EuclideanSpace ℝ (Fin 1),
      multivariateGaussianPDFReal x' I1 0 * multivariateGaussianPDFReal 0 I1 x' =
        multivariateGaussianPDFReal 0 ((2⁻¹ : ℝ) • I1) x' * (4 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    intro x'
    simp only [multivariateGaussianPDFReal_def, sub_zero, hinv_half, I1, Matrix.det_one,
      Real.one_rpow, mul_one, Fintype.card_fin, Nat.cast_one, Matrix.det_smul, pow_one,
      show ⟪x', ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x'⟫_ℝ = 2 * ‖x'‖ ^ 2 by
        simp [inner_smul_right],
      show ⟪(0 : EuclideanSpace ℝ (Fin 1)) - x',
        (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (0 - x')⟫_ℝ = ‖x'‖ ^ 2 by simp,
      show ⟪x', (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin x'⟫_ℝ = ‖x'‖ ^ 2 by simp]
    have hpow : (2⁻¹ : ℝ) ^ (-(1 : ℝ) / 2) * (4 * Real.pi) ^ (-(1 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
    have hexp : Real.exp (-‖x'‖ ^ 2 / 2) * Real.exp (-‖x'‖ ^ 2 / 2) =
        Real.exp (-(2 * ‖x'‖ ^ 2) / 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hpow, ← hexp]; ring
  have hrhs : (∫ x' : EuclideanSpace ℝ (Fin 1),
      multivariateGaussianPDFReal x' I1 0 * multivariateGaussianPDFReal 0 I1 x' ∂volume) =
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    simp_rw [hpoint]; exact integral_gaussianPDFReal_mul_const hhalf 0 _
  change (∫ y' : EuclideanSpace ℝ (Fin 1),
      multivariateGaussianPDFReal 0 I1 y' * multivariateGaussianPDFReal 0 I1 0 ∂volume) ≠
    ∫ x' : EuclideanSpace ℝ (Fin 1),
      multivariateGaussianPDFReal x' I1 0 * multivariateGaussianPDFReal 0 I1 x' ∂volume
  rw [hlhs, hrhs]
  exact (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith [Real.pi_pos]) (by norm_num)).ne'

end CoordinateSplitting

/-! ### 3. One-sample Monte Carlo equivalence (Remark 1) -/

section RemarkOne

/-- Under a single Dirac draw `Measure.dirac x_perp`, all four approximate-likelihood estimators
of Remark 1 coincide and equal `f (G x_perp)`. -/
theorem singleSample_mc_approaches_equiv {E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : E → F) (f : F → ℝ) (x_perp : E) (hpos : 0 < f (G x_perp)) :
    (∫ z, f (G z) ∂Measure.dirac x_perp = f (G x_perp)) ∧
    ((∫ z, Real.sqrt (f (G z)) ∂Measure.dirac x_perp) ^ 2 = f (G x_perp)) ∧
    (Real.exp (∫ z, Real.log (f (G z)) ∂Measure.dirac x_perp) = f (G x_perp)) ∧
    (f (∫ z, G z ∂Measure.dirac x_perp) = f (G x_perp)) :=
  ⟨integral_dirac _ x_perp,
    by rw [integral_dirac (fun z ↦ Real.sqrt (f (G z))) x_perp, Real.sq_sqrt hpos.le],
    by rw [integral_dirac (fun z ↦ Real.log (f (G z))) x_perp, Real.exp_log hpos],
    by rw [integral_dirac G x_perp]⟩

end RemarkOne

/-! ### 4. Whitening and subspace duality (Remark 2) -/

section Whitening

variable {ι κ α β γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Whitened input variable $\bar{x} = \Gamma_0^{-1/2} x$. -/
def whitenedInput {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  hΓ₀.invSqrt.toEuclideanLin x

theorem whitenedInput_def {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) :
    whitenedInput hΓ₀ = fun x ↦ hΓ₀.invSqrt.toEuclideanLin x := by rfl

@[simp]
theorem whitenedInput_apply {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) (x : EuclideanSpace ℝ ι) :
    whitenedInput hΓ₀ x = hΓ₀.invSqrt.toEuclideanLin x := by rfl

/-- Whitened output variable $\bar{y} = \Gamma^{-1/2} y$. -/
def whitenedOutput {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ := hΓ.invSqrt.toEuclideanLin y

theorem whitenedOutput_def {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) :
    whitenedOutput hΓ = fun y ↦ hΓ.invSqrt.toEuclideanLin y := by rfl

@[simp] theorem whitenedOutput_apply {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ κ) :
    whitenedOutput hΓ y = hΓ.invSqrt.toEuclideanLin y := by rfl

/-- Whitened forward map $\bar{G}(\bar{x}) = \Gamma^{-1/2} G(\Gamma_0^{1/2}\bar{x})$. -/
def whitenedForwardMap {Γ₀ : Matrix ι ι ℝ} (_ : Γ₀.PosDef) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (xBar : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ κ := hΓ.invSqrt.toEuclideanLin (G ((CFC.sqrt Γ₀).toEuclideanLin xBar))

theorem whitenedForwardMap_def {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) {Γ : Matrix κ κ ℝ}
    (hΓ : Γ.PosDef) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :
    whitenedForwardMap hΓ₀ hΓ G =
      fun xBar ↦ hΓ.invSqrt.toEuclideanLin (G ((CFC.sqrt Γ₀).toEuclideanLin xBar)) := by rfl

@[simp] theorem whitenedForwardMap_apply {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) {Γ : Matrix κ κ ℝ}
    (hΓ : Γ.PosDef) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (xBar : EuclideanSpace ℝ ι) :
    whitenedForwardMap hΓ₀ hΓ G xBar =
      hΓ.invSqrt.toEuclideanLin (G ((CFC.sqrt Γ₀).toEuclideanLin xBar)) := by rfl

/-- Evaluating `whitenedForwardMap` at `whitenedInput hΓ₀ x` yields `whitenedOutput hΓ (G x)`. -/
theorem whitenedForwardMap_whitenedInput {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) {Γ : Matrix κ κ ℝ}
    (hΓ : Γ.PosDef) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    whitenedForwardMap hΓ₀ hΓ G (whitenedInput hΓ₀ x) = whitenedOutput hΓ (G x) := by
  simp only [whitenedForwardMap_apply, whitenedInput_apply, whitenedOutput_apply]
  rw [show (CFC.sqrt Γ₀).toEuclideanLin (hΓ₀.invSqrt.toEuclideanLin x) = x by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same (p := 2), hΓ₀.sqrt_mul_invSqrt]; simp]

/-- Whitening $Y = G(X) + \eta$ yields $\bar{Y} = \bar{G}(\bar{X}) + \bar{\eta}$. -/
theorem whitenedOutput_add_model {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef) {Γ : Matrix κ κ ℝ}
    (hΓ : Γ.PosDef) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) (η : EuclideanSpace ℝ κ) :
    whitenedOutput hΓ (G x + η) =
      whitenedForwardMap hΓ₀ hΓ G (whitenedInput hΓ₀ x) + whitenedOutput hΓ η := by
  rw [whitenedForwardMap_whitenedInput, whitenedOutput_apply, whitenedOutput_apply,
    whitenedOutput_apply, map_add]

/-- Whitened Gaussian noise $\bar{\eta} = \Gamma^{-1/2}\eta$ has law $\mathcal{N}(0, I)$. -/
theorem whitenedGaussianNoise {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ).map (whitenedOutput hΓ) =
      multivariateGaussian (0 : EuclideanSpace ℝ κ) (1 : Matrix κ κ ℝ) := by
  have hmap := map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ κ) hΓ.posSemidef hΓ.invSqrt (0 : EuclideanSpace ℝ κ)
  simp only [add_zero, map_zero] at hmap
  rw [hΓ.isSymm_invSqrt.eq, hΓ.invSqrt_mul_self_mul_invSqrt] at hmap
  simpa only [whitenedOutput_def] using hmap

private lemma orthogonal_range_toEuclideanLin (M : Matrix α β ℝ) :
    (LinearMap.range M.toEuclideanLin)ᗮ = LinearMap.ker Mᵀ.toEuclideanLin := by
  ext v
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker,
    forall_exists_index, forall_apply_eq_imp_iff]
  have hadj : ∀ w : EuclideanSpace ℝ β, ⟪M.toEuclideanLin w, v⟫_ℝ = ⟪w, Mᵀ.toEuclideanLin v⟫_ℝ := by
    intro w
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change v.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = (Mᵀ *ᵥ v.ofLp) ⬝ᵥ w.ofLp
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  exact ⟨fun hv ↦ inner_self_eq_zero.mp (by simpa only [hadj] using hv (Mᵀ.toEuclideanLin v)),
    fun hv w ↦ by rw [hadj w, hv, inner_zero_right]⟩

/-- Kernel/column-space duality (`rem:intro:white`): for symmetric `A`,
$\ker(U^\top) = \ker(\bar{U}^\top A) \iff \mathrm{range}(U) = \mathrm{range}(A \bar{U})$. -/
theorem ker_transpose_eq_iff_range_eq {A : Matrix α α ℝ} (hA : A.IsSymm)
    (U : Matrix α β ℝ) (BarU : Matrix α γ ℝ) :
    LinearMap.ker Uᵀ.toEuclideanLin = LinearMap.ker (BarUᵀ * A).toEuclideanLin ↔
      LinearMap.range U.toEuclideanLin = LinearMap.range (A * BarU).toEuclideanLin := by
  have htr : (A * BarU)ᵀ = BarUᵀ * A := by rw [Matrix.transpose_mul, hA.eq]
  rw [← htr, ← orthogonal_range_toEuclideanLin U, ← orthogonal_range_toEuclideanLin (A * BarU)]
  constructor
  · intro h
    have h' := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ α) ↦ Sᗮ) h
    simpa only [Submodule.orthogonal_orthogonal] using h'
  · intro h
    exact congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ α) ↦ Sᗮ) h

/-- Specialization of kernel/column-space duality to $\Gamma^{-1/2}$. -/
theorem whitened_subspace_ker_iff_range {Γ : Matrix α α ℝ} (hΓ : Γ.PosDef)
    (U : Matrix α β ℝ) (BarU : Matrix α γ ℝ) :
    LinearMap.ker Uᵀ.toEuclideanLin = LinearMap.ker (BarUᵀ * hΓ.invSqrt).toEuclideanLin ↔
      LinearMap.range U.toEuclideanLin = LinearMap.range (hΓ.invSqrt * BarU).toEuclideanLin :=
  ker_transpose_eq_iff_range_eq hΓ.isSymm_invSqrt U BarU

end Whitening

/-! ### 5. Subspace LSI: Corollary `cor:joint`, `ass:joint → ass:prior`, and linear-Gaussian -/

section SubspaceLSIResults

/-- Corollary `cor:joint`: `JointSubspaceLSI π₀ Γ G C` implies that `X | V_sᵀ Y = y_s` satisfies
`LogSobolevInequality C` almost surely for every orthogonal split `[V_s, V_perp]`. -/
theorem cor_joint_condDistrib_lsi {ι κ κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {π₀ : Measure (EuclideanSpace ℝ ι)} {Γ : Matrix κ κ ℝ}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)] {C : ℝ}
    (hJoint : JointSubspaceLSI π₀ Γ G C)
    {V_s : Matrix κ κ₁ ℝ} {V_perp : Matrix κ κ₂ ℝ} (hV : IsOrthogonalSplit V_s V_perp) :
    ∀ᵐ y_s ∂((bayesianJointMeasure π₀ Γ G).map fun z ↦ V_sᵀ.toEuclideanLin z.snd),
      (condDistrib (fun z ↦ z.fst) (fun z ↦ V_sᵀ.toEuclideanLin z.snd)
        (bayesianJointMeasure π₀ Γ G) y_s).LogSobolevInequality C := by
  have h1 := (jointSubspaceLSI_iff π₀ Γ G C).mp hJoint
  have h2 := (isOrthogonalSplit_iff V_s V_perp).mp hV
  exact h1.ae_condDistrib_left_given_transpose_mul_right V_s V_perp h2.1 h2.2.1 h2.2.2.1 h2.2.2.2

/-- Assumption `ass:joint` implies Assumption `ass:prior`. -/
theorem JointSubspaceLSI.priorSubspaceLSI {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {π₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G)
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)] {C : ℝ}
    (hJoint : JointSubspaceLSI π₀ Γ G C) :
    PriorSubspaceLSI π₀ C := by
  rw [priorSubspaceLSI_iff]
  have hfst := ((jointSubspaceLSI_iff π₀ Γ G C).mp hJoint).map_fst
  convert hfst using 1
  exact (map_fst_bayesianJointMeasure π₀ Γ hG).symm

/-- Linear isometry equivalence between `EuclideanSpace ℝ (ι ⊕ κ)` and
`WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)`. -/
def sumEquivWithLp {ι κ : Type*} [Fintype ι] [Fintype κ] :
    EuclideanSpace ℝ (ι ⊕ κ) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) where
  toFun z := WithLp.toLp 2 (EuclideanSpace.sumEquivProd z)
  invFun p := EuclideanSpace.sumEquivProd.symm (WithLp.ofLp p)
  map_add' _ _ := by apply WithLp.ofLp_injective 2; simp
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; simp
  left_inv z := EuclideanSpace.sumEquivProd.symm_apply_apply z
  right_inv p := by
    apply WithLp.ofLp_injective 2; exact EuclideanSpace.sumEquivProd.apply_symm_apply _
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; rfl

@[simp]
theorem sumEquivWithLp_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    sumEquivWithLp z = WithLp.toLp 2 (EuclideanSpace.sumEquivProd z) := by rfl

private lemma fromBlocks_posSemidef_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {Γ₀ : Matrix ι ι ℝ} {Γ : Matrix κ κ ℝ} (hΓ₀ : Γ₀.PosSemidef) (hΓ : Γ.PosSemidef) :
    (Matrix.fromBlocks Γ₀ (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) Γ).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι; let _ : Fintype κ := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
      show Γ₀ᵀ = Γ₀ by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hΓ₀.isHermitian.eq,
      show Γᵀ = Γ by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian.eq]
  · have hq : star x ⬝ᵥ ((Matrix.fromBlocks Γ₀ 0 0 Γ) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (Γ₀ *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (Γ *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hq]; exact add_nonneg (hΓ₀.dotProduct_mulVec_nonneg _) (hΓ.dotProduct_mulVec_nonneg _)

/-- For a Gaussian prior $\mathcal{N}(m_0, \Gamma_0)$ and affine forward map $G(x) = Ax + b$,
`bayesianJointMeasure` is the isometric image of a joint multivariate Gaussian. -/
theorem bayesianJointMeasure_linear_gaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (m₀ : EuclideanSpace ℝ ι) {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosSemidef)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    bayesianJointMeasure (multivariateGaussian m₀ Γ₀) Γ (fun x ↦ A.toEuclideanLin x + b) =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m₀, A.toEuclideanLin m₀ + b))
        (Matrix.fromBlocks Γ₀ (Γ₀ * Aᵀ) (A * Γ₀) (A * Γ₀ * Aᵀ + Γ))).map sumEquivWithLp := by
  let S₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Γ₀ 0 0 Γ
  have hS₀ : S₀.PosSemidef := fromBlocks_posSemidef_diag hΓ₀ hΓ
  let m0 : EuclideanSpace ℝ (ι ⊕ κ) := EuclideanSpace.sumEquivProd.symm (m₀, 0)
  let μ₀ := multivariateGaussian m0 S₀
  have hind : IndepFun (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).1)
      (fun z ↦ (EuclideanSpace.sumEquivProd z).2) μ₀ := by
    rw [indepFun_sumEquivProd_multivariateGaussian_iff m0 hS₀]; ext i j; simp [S₀]
  have hfst_map : μ₀.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1) =
      multivariateGaussian m₀ Γ₀ := by
    change (multivariateGaussian m0 S₀).map (fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inl k)) = _
    rw [map_comp_multivariateGaussian m0 hS₀ Sum.inl]
    congr 1
  have hsnd_map : μ₀.map (fun z ↦ (EuclideanSpace.sumEquivProd z).2) =
      multivariateGaussian 0 Γ := by
    change (multivariateGaussian m0 S₀).map (fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inr k)) = _
    rw [map_comp_multivariateGaussian m0 hS₀ Sum.inr]
    congr 1
  have hprod : μ₀.map EuclideanSpace.sumEquivProd =
      (multivariateGaussian m₀ Γ₀).prod (multivariateGaussian 0 Γ) := by
    let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)
    have hm₁ : Measurable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (e z).1) :=
      continuous_fst.measurable.comp e.continuous.measurable
    have hm₂ : Measurable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (e z).2) :=
      continuous_snd.measurable.comp e.continuous.measurable
    simpa only [e, hfst_map, hsnd_map] using
      hind.map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 A 1
  let c : EuclideanSpace ℝ (ι ⊕ κ) := EuclideanSpace.sumEquivProd.symm (0, b)
  have hL_map : μ₀.map (fun z ↦ L.toEuclideanLin z + c) =
      multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m₀, A.toEuclideanLin m₀ + b))
        (Matrix.fromBlocks Γ₀ (Γ₀ * Aᵀ) (A * Γ₀) (A * Γ₀ * Aᵀ + Γ)) := by
    rw [map_affine_multivariateGaussian m0 hS₀ L c]
    congr 1
    · ext (i | j) <;> simp [L, m0, c, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, Fintype.sum_sum_type]
    · simp only [L, S₀, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have hcomp_fun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        WithLp.toLp 2 (p.1, A.toEuclideanLin p.1 + b + p.2)) ∘ EuclideanSpace.sumEquivProd =
      sumEquivWithLp ∘ fun z ↦ L.toEuclideanLin z + c := by
    funext z; apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · ext i; simp [L, c, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_sum_type]
    · ext j; simp [L, c, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Fintype.sum_sum_type]; ring
  rw [bayesianJointMeasure_def, ← hprod,
    Measure.map_map (by fun_prop) EuclideanSpace.sumEquivProd.continuous.measurable,
    hcomp_fun, ← Measure.map_map sumEquivWithLp.continuous.measurable (by fun_prop), hL_map]

/-- Linear-Gaussian models satisfy `JointSubspaceLSI` with constant equal to the operator norm
of the joint covariance matrix. -/
theorem jointSubspaceLSI_linear_gaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (m₀ : EuclideanSpace ℝ ι) {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosSemidef)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    [IsFiniteMeasure (bayesianJointMeasure (multivariateGaussian m₀ Γ₀) Γ
      (fun x ↦ A.toEuclideanLin x + b))] :
    JointSubspaceLSI (multivariateGaussian m₀ Γ₀) Γ (fun x ↦ A.toEuclideanLin x + b)
      ‖Matrix.fromBlocks Γ₀ (Γ₀ * Aᵀ) (A * Γ₀) (A * Γ₀ * Aᵀ + Γ)‖ := by
  let covJ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
    Matrix.fromBlocks Γ₀ (Γ₀ * Aᵀ) (A * Γ₀) (A * Γ₀ * Aᵀ + Γ)
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 A 1
  have hcovJ : covJ.PosSemidef := by
    rw [show covJ = L * Matrix.fromBlocks Γ₀ 0 0 Γ * Lᴴ by
      simp [covJ, L, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]]
    exact (fromBlocks_posSemidef_diag hΓ₀ hΓ).mul_mul_conjTranspose_same L
  have hmap :=
    (subspaceLogSobolevInequality_multivariateGaussian
      (EuclideanSpace.sumEquivProd.symm (m₀, A.toEuclideanLin m₀ + b)) hcovJ
    ).map_linearIsometryEquiv sumEquivWithLp
  have hlaw := bayesianJointMeasure_linear_gaussian m₀ hΓ₀ hΓ A b
  rw [jointSubspaceLSI_iff]; convert hmap using 1

/-- Any multivariate Gaussian prior satisfies `PriorSubspaceLSI` with constant `‖Γ₀‖`. -/
theorem priorSubspaceLSI_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ : EuclideanSpace ℝ ι) {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosSemidef) :
    PriorSubspaceLSI (multivariateGaussian m₀ Γ₀) ‖Γ₀‖ :=
  (priorSubspaceLSI_iff _ _).mpr (subspaceLogSobolevInequality_multivariateGaussian m₀ hΓ₀)

end SubspaceLSIResults

/-! ### 6. Appendix A: Pointwise mutual information and KL decomposition -/

section KLDecomposition

/-- Pointwise mutual information $i(x; y) = \log\frac{p_{XY}}{p_X p_Y}$. -/
def pmi (pXY pX pY : ℝ) : ℝ := Real.log (pXY / (pX * pY))

theorem pmi_def (pXY pX pY : ℝ) : pmi pXY pX pY = Real.log (pXY / (pX * pY)) := by rfl

/-- Conditional pointwise mutual information
$i(x; y \mid z) = \log\frac{p_{XY\mid Z}}{p_{X\mid Z} p_{Y\mid Z}}$. -/
def condPmi (pXY_Z pX_Z pY_Z : ℝ) : ℝ := Real.log (pXY_Z / (pX_Z * pY_Z))

theorem condPmi_def (pXY_Z pX_Z pY_Z : ℝ) :
    condPmi pXY_Z pX_Z pY_Z = Real.log (pXY_Z / (pX_Z * pY_Z)) := by rfl

/-- Log-density ratio between exact posterior $\pi(x\mid y)$ and reduced posterior
$\pi^*(x\mid y)$ equals $i(x; y) - i(x_r; y_s)$. -/
theorem log_posterior_ratio_eq_pmi_sub {p_xy p_x p_y p_xr p_ys p_xrys : ℝ}
    (hxy : 0 < p_xy) (hx : 0 < p_x) (hy : 0 < p_y)
    (hxr : 0 < p_xr) (hys : 0 < p_ys) (hxrys : 0 < p_xrys) :
    Real.log ((p_xy / p_y) / (((p_xrys / p_xr) * p_x) / p_ys)) =
      pmi p_xy p_x p_y - pmi p_xrys p_xr p_ys := by
  rw [pmi_def, pmi_def, ← Real.log_div (by positivity) (by positivity)]
  congr 1; field_simp

/-- Appendix A PMI chain-rule identity (`sec:tempered-deriv`):
$i(x; y) - i(x_r; y_s) = (i(x; y_\perp \mid y_s) - i(x_\perp; y_\perp \mid x_r, y_s))
+ i(x_\perp; y \mid x_r)$. -/
theorem pmi_sub_chain_rule {p_xy p_x p_y p_xr p_ys p_xrys p_xys p_xry : ℝ}
    (hxy : 0 < p_xy) (hx : 0 < p_x) (hy : 0 < p_y) (hxr : 0 < p_xr)
    (hys : 0 < p_ys) (hxrys : 0 < p_xrys) (hxys : 0 < p_xys) (hxry : 0 < p_xry) :
    pmi p_xy p_x p_y - pmi p_xrys p_xr p_ys =
      (condPmi (p_xy / p_ys) (p_xys / p_ys) (p_y / p_ys) -
        condPmi (p_xy / p_xrys) (p_xys / p_xrys) (p_xry / p_xrys)) +
      condPmi (p_xy / p_xr) (p_x / p_xr) (p_xry / p_xr) := by
  rw [pmi_def, pmi_def, condPmi_def, condPmi_def, condPmi_def,
    ← Real.log_div (by positivity) (by positivity),
    ← Real.log_div (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  congr 1; field_simp

/-- Conditional PMI cancellation
$i(x_\perp; y_\perp \mid x_r, y_s) = \log\frac{\pi(x_\perp\mid x_r, y)}{\pi(x_\perp\mid x_r,
y_s)}$. -/
theorem condPmi_eq_log_cond_density_ratio {p_xy p_xrys p_xys p_xry : ℝ}
    (hxy : 0 < p_xy) (hxrys : 0 < p_xrys) (hxys : 0 < p_xys) (hxry : 0 < p_xry) :
    condPmi (p_xy / p_xrys) (p_xys / p_xrys) (p_xry / p_xrys) =
      Real.log ((p_xy / p_xry) / (p_xys / p_xrys)) := by
  rw [condPmi_def]; congr 1; field_simp

/-- Gibbs' inequality for positive probability densities `p, q` with respect to `μ`. -/
theorem integral_mul_log_div_nonneg {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p q : E → ℝ} (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp1 : ∫ z, p z ∂μ = 1) (hq1 : ∫ z, q z ∂μ = 1)
    (hkl_int : Integrable (fun z ↦ p z * Real.log (p z / q z)) μ) :
    0 ≤ ∫ z, p z * Real.log (p z / q z) ∂μ := by
  have hpt : ∀ z, p z - q z ≤ p z * Real.log (p z / q z) := fun z ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hq z) (hp z))) (hp z).le
    have hneg : -(p z * Real.log (q z / p z)) = p z * Real.log (p z / q z) := by
      rw [Real.log_div (hq z).ne' (hp z).ne', Real.log_div (hp z).ne' (hq z).ne']; ring
    have hsimp : p z * (q z / p z - 1) = q z - p z := by
      have hp0 : p z ≠ 0 := (hp z).ne'; field_simp
    linarith
  exact (by rw [integral_sub hp_int hq_int, hp1, hq1, sub_self] :
      (0 : ℝ) = ∫ z, (p z - q z) ∂μ).trans_le (integral_mono (hp_int.sub hq_int) hkl_int hpt)

/-- Pointwise-in-`y` nonnegativity of the subtracted conditional PMI integral in Appendix A. -/
theorem integral_cond_pmi_nonneg {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂} {p_xr_y : E₁ → ℝ} {p_xp_xry p_xp_xrys : E₁ → E₂ → ℝ}
    (hxr_nn : ∀ x_r, 0 ≤ p_xr_y x_r) (hp_pos : ∀ x_r x_perp, 0 < p_xp_xry x_r x_perp)
    (hq_pos : ∀ x_r x_perp, 0 < p_xp_xrys x_r x_perp)
    (hp_int : ∀ x_r, Integrable (p_xp_xry x_r) μ₂) (hq_int : ∀ x_r, Integrable (p_xp_xrys x_r) μ₂)
    (hp1 : ∀ x_r, ∫ x_perp, p_xp_xry x_r x_perp ∂μ₂ = 1)
    (hq1 : ∀ x_r, ∫ x_perp, p_xp_xrys x_r x_perp ∂μ₂ = 1)
    (hkl_int : ∀ x_r, Integrable
      (fun z ↦ p_xp_xry x_r z * Real.log (p_xp_xry x_r z / p_xp_xrys x_r z)) μ₂) :
    0 ≤ ∫ x_r, p_xr_y x_r *
      (∫ z, p_xp_xry x_r z * Real.log (p_xp_xry x_r z / p_xp_xrys x_r z) ∂μ₂) ∂μ₁ :=
  integral_nonneg fun x_r ↦ mul_nonneg (hxr_nn x_r)
    (integral_mul_log_div_nonneg (hp_pos x_r) (hq_pos x_r) (hp_int x_r) (hq_int x_r)
      (hp1 x_r) (hq1 x_r) (hkl_int x_r))

/-- Expected KL two-term upper bound (`eq:diag:two-terms`) against any observation measure `ν`. -/
theorem kl_posterior_sub_reduced_le_two_terms {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] {μ : Measure E} {ν : Measure F} {π_post i_in i_out i_cond : F → E → ℝ}
    (hInt_in : ∀ y, Integrable (fun x ↦ π_post y x * i_in y x) μ)
    (hInt_out : ∀ y, Integrable (fun x ↦ π_post y x * i_out y x) μ)
    (hInt_cond : ∀ y, Integrable (fun x ↦ π_post y x * i_cond y x) μ)
    (hcond_nn : ∀ y, 0 ≤ ∫ x, π_post y x * i_cond y x ∂μ)
    (hKL_int : Integrable (fun y ↦ ∫ x, π_post y x * (i_in y x + i_out y x - i_cond y x) ∂μ) ν)
    (hT1_int : Integrable (fun y ↦ ∫ x, π_post y x * i_in y x ∂μ) ν)
    (hT2_int : Integrable (fun y ↦ ∫ x, π_post y x * i_out y x ∂μ) ν) :
    ∫ y, (∫ x, π_post y x * (i_in y x + i_out y x - i_cond y x) ∂μ) ∂ν ≤
      (∫ y, (∫ x, π_post y x * i_in y x ∂μ) ∂ν) +
        (∫ y, (∫ x, π_post y x * i_out y x ∂μ) ∂ν) := by
  rw [← integral_add hT1_int hT2_int]
  refine integral_mono hKL_int (hT1_int.add hT2_int) fun y ↦ ?_
  have heq : (fun x ↦ π_post y x * (i_in y x + i_out y x - i_cond y x)) =
      fun x ↦ (π_post y x * i_in y x + π_post y x * i_out y x) - π_post y x * i_cond y x := by
    ext x; ring
  have hadd : Integrable (fun x ↦ π_post y x * i_in y x + π_post y x * i_out y x) μ :=
    (hInt_in y).add (hInt_out y)
  rw [heq, integral_sub hadd (hInt_cond y), integral_add (hInt_in y) (hInt_out y)]
  linarith [hcond_nn y]

section MutualInfoBridge
variable {Ω α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
  [MeasurableSpace β₁] [MeasurableSpace β₂] [StandardBorelSpace α₁] [Nonempty α₁]
  [StandardBorelSpace α₂] [Nonempty α₂] [StandardBorelSpace β₁] [Nonempty β₁]
  [StandardBorelSpace β₂] [Nonempty β₂]

/-- Measure-theoretic `ENNReal` chain-rule decomposition of mutual information for `α = 0`. -/
theorem kl_decomposition_mutualInfoRV {P : Measure Ω} [IsProbabilityMeasure P]
    {X_r : Ω → α₁} {X_perp : Ω → α₂} {Y_s : Ω → β₁} {Y_perp : Ω → β₂}
    (hXr : AEMeasurable X_r P) (hXp : AEMeasurable X_perp P)
    (hYs : AEMeasurable Y_s P) (hYp : AEMeasurable Y_perp P) :
    mutualInfoRV (fun ω ↦ (X_perp ω, X_r ω)) (fun ω ↦ (Y_perp ω, Y_s ω)) P +
        condMutualInfoRV X_perp Y_perp (fun ω ↦ (Y_s ω, X_r ω)) P =
      mutualInfoRV X_r Y_s P + condMutualInfoRV X_perp (fun ω ↦ (Y_s ω, Y_perp ω)) X_r P +
        condMutualInfoRV (fun ω ↦ (X_perp ω, X_r ω)) Y_perp Y_s P := by
  rw [mutualInfoRV_prod_right_eq_add (hXp.prodMk hXr) hYp hYs,
    mutualInfoRV_prod_left_eq_add hXp hYs hXr,
    condMutualInfoRV_prod_right_eq_add hXp hYs hYp hXr]
  ac_rfl

/-- Two-term `ENNReal` mutual-information upper bound for `α = 0` from nonnegativity of
`condMutualInfoRV X_perp Y_perp (Y_s, X_r) P`. -/
theorem kl_decomposition_mutualInfoRV_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X_r : Ω → α₁} {X_perp : Ω → α₂} {Y_s : Ω → β₁} {Y_perp : Ω → β₂}
    (hXr : AEMeasurable X_r P) (hXp : AEMeasurable X_perp P)
    (hYs : AEMeasurable Y_s P) (hYp : AEMeasurable Y_perp P) :
    mutualInfoRV (fun ω ↦ (X_perp ω, X_r ω)) (fun ω ↦ (Y_perp ω, Y_s ω)) P -
        mutualInfoRV X_r Y_s P ≤
      condMutualInfoRV X_perp (fun ω ↦ (Y_s ω, Y_perp ω)) X_r P +
        condMutualInfoRV (fun ω ↦ (X_perp ω, X_r ω)) Y_perp Y_s P := by
  rw [tsub_le_iff_left, ← add_assoc, ← kl_decomposition_mutualInfoRV hXr hXp hYs hYp]
  exact le_self_add

end MutualInfoBridge

end KLDecomposition

end Papers.arxiv_2605_21717
