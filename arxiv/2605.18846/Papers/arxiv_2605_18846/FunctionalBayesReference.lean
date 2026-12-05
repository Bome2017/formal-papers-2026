/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Hayashi, "Lost and Found in
   Translation: Variational Diagnostics for Neural Codebook Channels", arXiv:2605.18846 (v1),
   https://arxiv.org/abs/2605.18846v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2605_18846.BregmanVoronoi

import PaperLib.InformationTheory.KullbackLeibler.DisintegrationChainRule
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Independence.Conditional

/-!
# Functional Bayes Reference, Gaussian-Mixture Posteriors, and Conditional Sufficiency

Formalizes the idealised functional Bayes fixed-point characterizations (`lem:joint-stationary`),
Gaussian-mixture densities and posteriors, prior-tilted posterior reweighting,
conditional-independence sufficiency (`CondIndepFun`), and posterior invariance under prior tilting
(`prop:geometric-reduction`, `prop:sufficient-statistic`) of Yusuke Hayashi, *Lost and Found in
Translation: Variational Diagnostics for Neural Codebook Channels* (`arXiv:2605.18846v1`), under
standard Lean axioms.

## Main declarations

- `nonparamJointKL`, `modelMarginal`, `modelCondPosterior`, `reverseEncoderCond`,
  `nonparamJointKL_eq_forward_decomp`, `nonparamJointKL_eq_reverse_decomp`,
  `nonparamJointKL_forward_opt`, `nonparamJointKL_reverse_opt`, `nonparamJointKL_eq_zero_iff`,
  `joint_stationary_fixed_point`, `joint_stationary_bayes_identities`: Lemma `lem:joint-stationary`.
- `gaussianMixDensity`, `gaussianMixPosterior`, `reweightPosterior`,
  `gaussianMixDensity_eq_exp`, `gaussianMixDensity_pos`, `gaussianMixPosterior_pos`:
  Gaussian-mixture densities, normalized posteriors, and prior-tilting formula.
- `ae_eq_condDistrib_of_condIndepFun`, `ae_eq_posterior_of_condIndepFun`:
  posterior equality from conditional-independence sufficiency (`CondIndepFun`).
- `reweightPosterior_pos`, `reweightPosterior_sum`, `tiltClusterJoint`,
  `isProbabilityMeasure_tiltClusterJoint`, `tiltClusterJoint_snd_absolutelyContinuous`,
  `snd_absolutelyContinuous_tiltClusterJoint`,
  `ae_eq_reweightPosterior_condDistrib_snd_tiltClusterJoint`,
  `ae_eq_reweightPosterior_condDistrib_comp_tiltClusterJoint`,
  `ae_eq_posterior_tiltClusterJoint_of_condIndepFun`: prior-tilted joint measures and Bayes
  posterior invariance.
- `gaussianMixJointMeasure`, `isProbabilityMeasure_gaussianMixJointMeasure`,
  `gaussianMixJointMeasure_fst_real_singleton`, `condDistrib_gaussianMixJointMeasure`,
  `reweightPosterior_gaussianMixPosterior`, `snd_gaussianMixJointMeasure_absolutelyContinuous`,
  `condIndepFun_bernoulliSigmoid_gaussianMixJointMeasure`,
  `condIndepFun_bernoulliSigmoid_projZero_gaussianMixJointMeasure`: Gaussian-mixture joint
  probability measures, conditional distributions, and non-injective sufficient-statistic
  instantiations.
-/

public section

namespace Papers.arxiv_2605_18846

open MeasureTheory ProbabilityTheory InformationTheory Set WithLp
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix

/-! ### Section 1: Idealised Functional Bayes Fixed Point (`lem:joint-stationary`) -/

section FunctionalReference

variable {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]

/-- Joint $\beta = 1$ KL objective
$D_{\mathrm{KL}}(p_{\mathrm{data}} \otimes q_\phi \Vert (p \otimes p_\theta)_{\mathrm{swap}})$. -/
noncomputable def nonparamJointKL (pData : Measure 𝓧) (pPrior : Measure 𝓩) (qEnc : Kernel 𝓧 𝓩)
    (pDec : Kernel 𝓩 𝓧) : ℝ≥0∞ := klDiv (pData ⊗ₘ qEnc) ((pPrior ⊗ₘ pDec).map Prod.swap)

/-- Definitional unfolding of `nonparamJointKL`. -/
theorem nonparamJointKL_def (pData : Measure 𝓧) (pPrior : Measure 𝓩) (qEnc : Kernel 𝓧 𝓩)
    (pDec : Kernel 𝓩 𝓧) : nonparamJointKL pData pPrior qEnc pDec =
      klDiv (pData ⊗ₘ qEnc) ((pPrior ⊗ₘ pDec).map Prod.swap) := by rfl

/-- Decoder model marginal $p_\theta(x) = \int p_\theta(x \mid z)\,p(dz)$. -/
noncomputable def modelMarginal (pPrior : Measure 𝓩) (pDec : Kernel 𝓩 𝓧) : Measure 𝓧 :=
  pDec ∘ₘ pPrior

/-- Definitional unfolding of `modelMarginal`. -/
theorem modelMarginal_def (pPrior : Measure 𝓩) (pDec : Kernel 𝓩 𝓧) :
    modelMarginal pPrior pDec = pDec ∘ₘ pPrior := by rfl

/-- Model posterior conditional kernel $p_\theta(\cdot \mid \mathbf{x})$. -/
noncomputable def modelCondPosterior [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pPrior : Measure 𝓩)
    [IsFiniteMeasure pPrior] (pDec : Kernel 𝓩 𝓧) [IsMarkovKernel pDec] : Kernel 𝓧 𝓩 :=
  ((pPrior ⊗ₘ pDec).map Prod.swap).condKernel

/-- Definitional unfolding of `modelCondPosterior`. -/
theorem modelCondPosterior_def [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pPrior : Measure 𝓩)
    [IsFiniteMeasure pPrior] (pDec : Kernel 𝓩 𝓧) [IsMarkovKernel pDec] :
    modelCondPosterior pPrior pDec = ((pPrior ⊗ₘ pDec).map Prod.swap).condKernel := by rfl

/-- Reverse encoder conditional kernel $q(\mathbf{x} \mid \mathbf{z})$. -/
noncomputable def reverseEncoderCond [StandardBorelSpace 𝓧] [Nonempty 𝓧] (pData : Measure 𝓧)
    [IsFiniteMeasure pData] (qEnc : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] : Kernel 𝓩 𝓧 :=
  ((pData ⊗ₘ qEnc).map Prod.swap).condKernel

/-- Definitional unfolding of `reverseEncoderCond`. -/
theorem reverseEncoderCond_def [StandardBorelSpace 𝓧] [Nonempty 𝓧] (pData : Measure 𝓧)
    [IsFiniteMeasure pData] (qEnc : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] :
    reverseEncoderCond pData qEnc = ((pData ⊗ₘ qEnc).map Prod.swap).condKernel := by rfl

private lemma isFiniteMeasure_map_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsFiniteMeasure μ] : IsFiniteMeasure (μ.map Prod.swap) :=
  have _ := (measurable_swap (α := α) (β := β)).aemeasurable (μ := μ); inferInstance

/-- `modelCondPosterior` is a Markov kernel. -/
instance instIsMarkovKernelModelCondPosterior [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (pPrior : Measure 𝓩) [IsFiniteMeasure pPrior] (pDec : Kernel 𝓩 𝓧) [IsMarkovKernel pDec] :
    IsMarkovKernel (modelCondPosterior pPrior pDec) := by
  have _ := isFiniteMeasure_map_swap (pPrior ⊗ₘ pDec); rw [modelCondPosterior_def]; infer_instance

/-- `reverseEncoderCond` is a Markov kernel. -/
instance instIsMarkovKernelReverseEncoderCond [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (pData : Measure 𝓧) [IsFiniteMeasure pData] (qEnc : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] :
    IsMarkovKernel (reverseEncoderCond pData qEnc) := by
  have _ := isFiniteMeasure_map_swap (pData ⊗ₘ qEnc); rw [reverseEncoderCond_def]; infer_instance

private lemma klDiv_swap_comm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν :=
  have _ := isFiniteMeasure_map_swap μ; have _ := isFiniteMeasure_map_swap ν
  le_antisymm (klDiv_map_le μ ν measurable_swap) <| by
    simpa [Measure.map_map measurable_swap measurable_swap] using
      klDiv_map_le (μ.map Prod.swap) (ν.map Prod.swap) measurable_swap

private lemma opt_of_decomp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β] (μ : Measure α) (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] {obj c : ℝ≥0∞}
    (hdec : obj = c + ∫⁻ x, klDiv (κ x) (η x) ∂μ) : c ≤ obj ∧ (c ≠ ⊤ →
      (obj = c ↔ ∀ᵐ x ∂μ, κ x = η x)) := ⟨hdec.symm ▸ le_self_add, fun hc ↦ by
  rw [hdec]; nth_rw 2 [← add_zero c]
  rw [ENNReal.add_right_inj hc, lintegral_eq_zero_iff (Kernel.measurable_klDiv κ η)]
  exact ⟨fun h ↦ h.mono fun _ ↦ klDiv_eq_zero_iff.mp,
    fun h ↦ h.mono fun _ ↦ klDiv_eq_zero_iff.mpr⟩⟩

section FunctionalLaws

variable (pData : Measure 𝓧) [IsFiniteMeasure pData] (pPrior : Measure 𝓩) [IsFiniteMeasure pPrior]
  (qEnc : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] (pDec : Kernel 𝓩 𝓧) [IsMarkovKernel pDec]

/-- **Forward factorization** (`lem:joint-stationary`). -/
theorem nonparamJointKL_eq_forward_decomp [StandardBorelSpace 𝓩] [Nonempty 𝓩] :
    nonparamJointKL pData pPrior qEnc pDec = klDiv pData (modelMarginal pPrior pDec) +
      ∫⁻ x, klDiv (qEnc x) (modelCondPosterior pPrior pDec x) ∂pData := by
  have _ := isFiniteMeasure_map_swap (pPrior ⊗ₘ pDec); rw [nonparamJointKL_def,
    TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel, Measure.fst_compProd,
    Measure.fst_map_swap, Measure.snd_compProd, ← modelMarginal_def, ← modelCondPosterior_def]
  exact congrArg _ <| lintegral_congr_ae <| (condKernel_compProd pData qEnc).mono fun _ h ↦
    congrArg (fun ν ↦ klDiv ν _) h

/-- **Reverse factorization** (`lem:joint-stationary`). -/
theorem nonparamJointKL_eq_reverse_decomp [StandardBorelSpace 𝓧] [Nonempty 𝓧] :
    nonparamJointKL pData pPrior qEnc pDec = klDiv (qEnc ∘ₘ pData) pPrior +
      ∫⁻ z, klDiv (reverseEncoderCond pData qEnc z) (pDec z) ∂(qEnc ∘ₘ pData) := by
  let ρ := (pData ⊗ₘ qEnc).map Prod.swap; have _ := isFiniteMeasure_map_swap (pData ⊗ₘ qEnc)
  have hc := TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel (ρ := ρ) (σ := pPrior ⊗ₘ pDec)
  rw [show ρ.fst = qEnc ∘ₘ pData by simp [ρ], Measure.fst_compProd, ← reverseEncoderCond_def,
    show klDiv ρ (pPrior ⊗ₘ pDec) = nonparamJointKL pData pPrior qEnc pDec by
      rw [nonparamJointKL_def, ← klDiv_swap_comm, Measure.map_map measurable_swap measurable_swap]
      simp] at hc
  by_cases hac : (qEnc ∘ₘ pData) ≪ pPrior
  · exact hc.trans <| congrArg _ <| lintegral_congr_ae <| (ae_iff.mpr (hac (ae_iff.mp
      (condKernel_compProd pPrior pDec)))).mono fun _ h ↦ congrArg (klDiv _) h
  · rw [hc, klDiv_of_not_ac hac, top_add, top_add]

/-- **Forward optimality** (`lem:joint-stationary`). -/
theorem nonparamJointKL_forward_opt [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓩] :
    nonparamJointKL pData pPrior (modelCondPosterior pPrior pDec) pDec = klDiv pData
      (modelMarginal pPrior pDec) ∧ nonparamJointKL pData pPrior (modelCondPosterior pPrior pDec)
      pDec ≤ nonparamJointKL pData pPrior qEnc pDec ∧
      (klDiv pData (modelMarginal pPrior pDec) ≠ ⊤ → (nonparamJointKL pData pPrior qEnc pDec =
        klDiv pData (modelMarginal pPrior pDec) ↔
          ∀ᵐ x ∂pData, qEnc x = modelCondPosterior pPrior pDec x)) :=
  have h1 : _ := by rw [nonparamJointKL_eq_forward_decomp]; simp [klDiv_self]
  have h2 := opt_of_decomp pData qEnc _ (nonparamJointKL_eq_forward_decomp pData pPrior qEnc pDec)
  ⟨h1, h1 ▸ h2.1, h2.2⟩

/-- **Reverse optimality** (`lem:joint-stationary`). -/
theorem nonparamJointKL_reverse_opt [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓩 𝓧] :
    nonparamJointKL pData pPrior qEnc (reverseEncoderCond pData qEnc) = klDiv (qEnc ∘ₘ pData)
        pPrior ∧ nonparamJointKL pData pPrior qEnc (reverseEncoderCond pData qEnc) ≤
        nonparamJointKL pData pPrior qEnc pDec ∧ (klDiv (qEnc ∘ₘ pData) pPrior ≠ ⊤ →
        (nonparamJointKL pData pPrior qEnc pDec = klDiv (qEnc ∘ₘ pData) pPrior ↔
          ∀ᵐ z ∂(qEnc ∘ₘ pData), pDec z = reverseEncoderCond pData qEnc z)) :=
  have h1 : _ := by rw [nonparamJointKL_eq_reverse_decomp]; simp [klDiv_self]
  have h2 := opt_of_decomp (qEnc ∘ₘ pData) _ pDec (nonparamJointKL_eq_reverse_decomp ..)
  ⟨h1, h1 ▸ h2.1, fun hf ↦ (h2.2 hf).trans
    ⟨fun h ↦ h.mono fun _ ↦ Eq.symm, fun h ↦ h.mono fun _ ↦ Eq.symm⟩⟩

/-- Global zero-KL characterization (`lem:joint-stationary`). -/
theorem nonparamJointKL_eq_zero_iff : nonparamJointKL pData pPrior qEnc pDec = 0 ↔
    pData ⊗ₘ qEnc = (pPrior ⊗ₘ pDec).map Prod.swap := by
  have _ := isFiniteMeasure_map_swap (pPrior ⊗ₘ pDec); rw [nonparamJointKL_def, klDiv_eq_zero_iff]

private lemma compProd_comp_reversible_of_joint_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [IsFiniteMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] (η : Kernel β α) [IsMarkovKernel η]
    (hjoint : μ ⊗ₘ κ = (ν ⊗ₘ η).map Prod.swap) :
    μ ⊗ₘ (η ∘ₖ κ) = (μ ⊗ₘ (η ∘ₖ κ)).map Prod.swap := by
  have hside (u v : Set α) (hu : MeasurableSet u) (hv : MeasurableSet v) :
      (μ ⊗ₘ (η ∘ₖ κ)) (u ×ˢ v) = ∫⁻ b, η b u * η b v ∂ν := by
    have hm1 : Measurable fun p : α × β ↦ η p.2 v := (η.measurable_coe hv).comp measurable_snd
    have hm2 : Measurable fun p : β × α ↦ η p.swap.2 v :=
      (η.measurable_coe hv).comp measurable_fst
    rw [Measure.compProd_apply_prod hu hv, setLIntegral_congr_fun hu fun a _ ↦ by
        rw [Kernel.comp_apply' _ _ _ hv, ← setLIntegral_univ], ← Measure.setLIntegral_compProd hm1
        hu .univ, hjoint, setLIntegral_map (hu.prod .univ) hm1 measurable_swap,
      Set.preimage_swap_prod, Measure.setLIntegral_compProd hm2 .univ hu, setLIntegral_univ]
    exact lintegral_congr fun _ ↦ by simp only [Prod.snd_swap, setLIntegral_const, mul_comm]
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply measurable_swap (hs.prod ht), Set.preimage_swap_prod, hside s t hs ht,
    hside t s ht hs]; exact lintegral_congr fun _ ↦ mul_comm _ _

/-- **Idealised functional Bayes fixed point** (`lem:joint-stationary`). -/
theorem joint_stationary_fixed_point (hopt : nonparamJointKL pData pPrior qEnc pDec = 0) :
    modelMarginal pPrior pDec = pData ∧ qEnc ∘ₘ pData = pPrior ∧ (pData ⊗ₘ qEnc).map Prod.swap =
      pPrior ⊗ₘ pDec ∧ pData ⊗ₘ (pDec ∘ₖ qEnc) = (pData ⊗ₘ (pDec ∘ₖ qEnc)).map Prod.swap ∧
      (qEnc ∘ₘ pData) ⊗ₘ (qEnc ∘ₖ pDec) = ((qEnc ∘ₘ pData) ⊗ₘ (qEnc ∘ₖ pDec)).map Prod.swap :=
  have hj := (nonparamJointKL_eq_zero_iff pData pPrior qEnc pDec).mp hopt
  have hq : qEnc ∘ₘ pData = pPrior := by simpa using congrArg Measure.snd hj
  have hdb : (pData ⊗ₘ qEnc).map Prod.swap = pPrior ⊗ₘ pDec := by
    rw [hj, Measure.map_map measurable_swap measurable_swap]; simp
  ⟨by simpa [← modelMarginal_def] using (congrArg Measure.fst hj).symm, hq, hdb,
    compProd_comp_reversible_of_joint_eq pData pPrior qEnc pDec hj,
    hq ▸ compProd_comp_reversible_of_joint_eq pPrior pData pDec qEnc hdb.symm⟩

/-- Forward and reverse Bayes identities at `nonparamJointKL = 0` (`lem:joint-stationary`). -/
theorem joint_stationary_bayes_identities [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓩]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓩 𝓧] (hopt : nonparamJointKL pData
      pPrior qEnc pDec = 0) : (∀ᵐ x ∂pData, qEnc x = modelCondPosterior pPrior pDec x) ∧
      (∀ᵐ z ∂(qEnc ∘ₘ pData), pDec z = reverseEncoderCond pData qEnc z) :=
  let ⟨hm, hq, _, _, _⟩ := joint_stationary_fixed_point _ _ _ _ hopt
  ⟨((nonparamJointKL_forward_opt pData pPrior qEnc pDec).2.2 (by simp [hm, klDiv_self])).mp
    (by rw [hopt, hm, klDiv_self]), ((nonparamJointKL_reverse_opt pData pPrior qEnc pDec).2.2
    (by simp [hq, klDiv_self])).mp (by rw [hopt, hq, klDiv_self])⟩

end FunctionalLaws

end FunctionalReference

/-! ### Section 2: Gaussian-Mixture Posteriors and Prior Reweighting -/

section GaussianMixtureBase

variable {K d : ℕ}

section GaussianMixDefs

variable (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
  (π : Fin K → ℝ)

/-- Unnormalized $K$-component Gaussian-mixture density of cluster `c` at `z`. -/
noncomputable def gaussianMixDensity (c : Fin K) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  π c * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ((S c).det) ^ (-(2⁻¹ : ℝ)) *
    Real.exp (-(2⁻¹ * mahalanobisSq (μ c) (S c) z)))

/-- Definitional unfolding of `gaussianMixDensity`. -/
theorem gaussianMixDensity_def (c : Fin K) : gaussianMixDensity μ S π c = fun z ↦
    π c * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ((S c).det) ^ (-(2⁻¹ : ℝ)) *
      Real.exp (-(2⁻¹ * mahalanobisSq (μ c) (S c) z))) := by rfl

/-- Pointwise evaluation of `gaussianMixDensity`. -/
theorem gaussianMixDensity_apply (c : Fin K) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianMixDensity μ S π c z = π c * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
      ((S c).det) ^ (-(2⁻¹ : ℝ)) * Real.exp (-(2⁻¹ * mahalanobisSq (μ c) (S c) z))) := by rfl

/-- Exact normalized Gaussian-mixture cluster posterior $p(c \mid z)$. -/
noncomputable def gaussianMixPosterior (z : EuclideanSpace ℝ (Fin d)) (c : Fin K) : ℝ :=
  gaussianMixDensity μ S π c z / ∑ j : Fin K, gaussianMixDensity μ S π j z

/-- Definitional unfolding of `gaussianMixPosterior`. -/
theorem gaussianMixPosterior_def : gaussianMixPosterior μ S π =
    fun z c ↦ gaussianMixDensity μ S π c z / ∑ j : Fin K, gaussianMixDensity μ S π j z := by rfl

/-- Pointwise evaluation of `gaussianMixPosterior`. -/
@[simp] theorem gaussianMixPosterior_apply (z : EuclideanSpace ℝ (Fin d)) (c : Fin K) :
    gaussianMixPosterior μ S π z c =
      gaussianMixDensity μ S π c z / ∑ j : Fin K, gaussianMixDensity μ S π j z := by rfl

end GaussianMixDefs

/-- Prior-tilted class posterior under a perturbed prior $\pi'$ given base prior $\pi$. -/
noncomputable def reweightPosterior (p π π' : Fin K → ℝ) (c : Fin K) : ℝ :=
  ((π' c / π c) * p c) / ∑ j : Fin K, (π' j / π j) * p j

/-- Definitional unfolding of `reweightPosterior`. -/
theorem reweightPosterior_def (p π π' : Fin K → ℝ) : reweightPosterior p π π' =
    fun c ↦ ((π' c / π c) * p c) / ∑ j : Fin K, (π' j / π j) * p j := by rfl

/-- Pointwise evaluation of `reweightPosterior`. -/
@[simp] theorem reweightPosterior_apply (p π π' : Fin K → ℝ) (c : Fin K) :
    reweightPosterior p π π' c = ((π' c / π c) * p c) / ∑ j : Fin K, (π' j / π j) * p j := by rfl

/-- Exponential-energy representation of `gaussianMixDensity`. -/
lemma gaussianMixDensity_eq_exp (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin d) (Fin d) ℝ} {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c)
    (hS : ∀ c, (S c).PosDef) (c : Fin K) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianMixDensity μ S π c z =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-gaussianMixEnergy μ S π c z) := by
  rw [gaussianMixDensity_apply, gaussianMixEnergy_apply, Real.rpow_def_of_pos (hS c).det_pos,
    show -(2⁻¹ * mahalanobisSq (μ c) (S c) z + 2⁻¹ * Real.log (S c).det - Real.log (π c)) =
      Real.log (π c) + (Real.log (S c).det * -2⁻¹ + -(2⁻¹ * mahalanobisSq (μ c) (S c) z))
      by ring, Real.exp_add, Real.exp_add, Real.exp_log (hπ c)]; ring

/-- Positivity of each unnormalized Gaussian-mixture component density. -/
lemma gaussianMixDensity_pos (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin d) (Fin d) ℝ} {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c)
    (hS : ∀ c, (S c).PosDef) (c : Fin K) (z : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianMixDensity μ S π c z := by rw [gaussianMixDensity_eq_exp μ hπ hS c z]; positivity

/-- Positivity of the normalized Gaussian-mixture cluster posterior. -/
lemma gaussianMixPosterior_pos [NeZero K] (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin d) (Fin d) ℝ} {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c)
    (hS : ∀ c, (S c).PosDef) (z : EuclideanSpace ℝ (Fin d)) (c : Fin K) :
    0 < gaussianMixPosterior μ S π z c := div_pos (gaussianMixDensity_pos μ hπ hS c z)
  (Finset.sum_pos (fun j _ ↦ gaussianMixDensity_pos μ hπ hS j z) Finset.univ_nonempty)

end GaussianMixtureBase

/-! ### Section 3: Sufficiency, Prior Tilting, and Gaussian-Mixture Joint Laws -/

section GaussianMixtureSufficiency

section ConditionalSufficiency

variable {𝓩 𝓦 : Type*} [MeasurableSpace 𝓩] [MeasurableSpace 𝓦] {K : ℕ}

/-- **Sufficiency implies equal conditional distributions**: if $C \perp\!\!\!\perp Z \mid d(Z)$
under $P$, then $P(C \in \cdot \mid Z = z) = P(C \in \cdot \mid d(Z) = d(z))$ for $P_Z$-a.e. $z$. -/
theorem ae_eq_condDistrib_of_condIndepFun [StandardBorelSpace 𝓩] [NeZero K]
    (P : Measure (Fin K × 𝓩)) [IsProbabilityMeasure P]
    {d : 𝓩 → 𝓦} (hd : Measurable d)
    (hsuff : Prod.fst ⟂ᵢ[d ∘ Prod.snd, hd.comp measurable_snd; P] Prod.snd) :
    condDistrib Prod.fst Prod.snd P =ᵐ[P.snd]
      fun z ↦ condDistrib Prod.fst (d ∘ Prod.snd) P (d z) := by
  let fPair : Fin K × 𝓩 → 𝓦 × 𝓩 := fun p ↦ (d p.2, p.2)
  have hfPair : Measurable fPair := (hd.comp measurable_snd).prodMk measurable_snd
  have hcomp : P.map (fun p ↦ (fPair p, p.1)) =
      P.map fPair ⊗ₘ (condDistrib Prod.fst (d ∘ Prod.snd) P).prodMkRight 𝓩 :=
    hsuff.symm.map_prod_eq_compProd_prodMkRight measurable_fst measurable_snd
      (hd.comp measurable_snd)
  let κ : Kernel 𝓩 (Fin K) := (condDistrib Prod.fst (d ∘ Prod.snd) P).comap d hd
  have hdis : P.map (fun p ↦ (p.2, p.1)) = P.map Prod.snd ⊗ₘ κ := by
    ext s hs
    let fprod : (𝓦 × 𝓩) × Fin K → 𝓩 × Fin K := fun q ↦ (q.1.2, q.2)
    have hprod : Measurable fprod := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hlhs : (P.map (fun p ↦ (p.2, p.1))) s =
        (P.map (fun p ↦ (fPair p, p.1))) (fprod ⁻¹' s) := by
      rw [Measure.map_apply (hfPair.prodMk measurable_fst) (hs.preimage hprod),
        Measure.map_apply (measurable_snd.prodMk measurable_fst) hs]
      rfl
    rw [hlhs, hcomp, Measure.compProd_apply (hs.preimage hprod), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hs.preimage hprod)) hfPair,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
    refine lintegral_congr fun p ↦ ?_
    simp only [κ, Kernel.comap_apply, Kernel.prodMkRight_apply, fprod, fPair]
    rfl
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd (μ := P)
    measurable_snd.aemeasurable measurable_fst.aemeasurable hdis
  filter_upwards [hcond] with z hz
  simpa [κ, Kernel.comap_apply] using hz

/-- **Sufficiency implies equal cluster posteriors** (`prop:sufficient-statistic`). -/
theorem ae_eq_posterior_of_condIndepFun [StandardBorelSpace 𝓩] [NeZero K]
    (P : Measure (Fin K × 𝓩)) [IsProbabilityMeasure P]
    {d : 𝓩 → 𝓦} (hd : Measurable d)
    (hsuff : Prod.fst ⟂ᵢ[d ∘ Prod.snd, hd.comp measurable_snd; P] Prod.snd) :
    ∀ᵐ z ∂P.snd, ∀ c : Fin K,
      (condDistrib Prod.fst Prod.snd P z).real {c} =
        (condDistrib Prod.fst (d ∘ Prod.snd) P (d z)).real {c} := by
  filter_upwards [ae_eq_condDistrib_of_condIndepFun P hd hsuff] with z hz c
  exact congrArg (fun ν : Measure (Fin K) ↦ ν.real {c}) hz

end ConditionalSufficiency

section ReweightPosteriorLemmas

variable {K : ℕ}

/-- Positivity of the normalizing denominator of `reweightPosterior` when at least one class
probability `p c` is strictly positive. -/
theorem reweightPosterior_denom_pos_of_exists {p π π' : Fin K → ℝ}
    (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c) (hp : ∀ c, 0 ≤ p c)
    (hex : ∃ c, 0 < p c) :
    0 < ∑ j : Fin K, (π' j / π j) * p j := by
  obtain ⟨c, hpc⟩ := hex
  exact lt_of_lt_of_le (mul_pos (div_pos (hπ' c) (hπ c)) hpc)
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (div_nonneg (hπ' j).le (hπ j).le) (hp j))
      (Finset.mem_univ c))

/-- Positivity of the normalizing denominator of `reweightPosterior` on the probability simplex. -/
theorem reweightPosterior_denom_pos {p π π' : Fin K → ℝ}
    (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c) (hp : ∀ c, 0 ≤ p c)
    (hs : ∑ c, p c = 1) :
    0 < ∑ j : Fin K, (π' j / π j) * p j := by
  have hex : ∃ c : Fin K, 0 < p c := by
    by_contra hno
    push Not at hno
    have hsum0 : ∑ c : Fin K, p c = 0 :=
      Finset.sum_eq_zero fun c _ ↦ le_antisymm (hno c) (hp c)
    linarith
  exact reweightPosterior_denom_pos_of_exists hπ hπ' hp hex

/-- Nonnegativity of `reweightPosterior`. -/
theorem reweightPosterior_nonneg {p π π' : Fin K → ℝ}
    (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c) (hp : ∀ c, 0 ≤ p c) (c : Fin K) :
    0 ≤ reweightPosterior p π π' c := by
  rw [reweightPosterior_apply]
  exact div_nonneg (mul_nonneg (div_nonneg (hπ' c).le (hπ c).le) (hp c))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hπ' j).le (hπ j).le) (hp j))

/-- Strict positivity of `reweightPosterior` at every class with `0 < p c`. -/
theorem reweightPosterior_pos {p π π' : Fin K → ℝ}
    (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c) (hp : ∀ c, 0 ≤ p c) {c : Fin K}
    (hpc : 0 < p c) :
    0 < reweightPosterior p π π' c := by
  rw [reweightPosterior_apply]
  exact div_pos (mul_pos (div_pos (hπ' c) (hπ c)) hpc)
    (reweightPosterior_denom_pos_of_exists hπ hπ' hp ⟨c, hpc⟩)

/-- Simplex normalization of `reweightPosterior` whenever some class has positive mass. -/
theorem reweightPosterior_sum_of_exists {p π π' : Fin K → ℝ}
    (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c) (hp : ∀ c, 0 ≤ p c)
    (hex : ∃ c, 0 < p c) :
    ∑ c : Fin K, reweightPosterior p π π' c = 1 := by
  simp_rw [reweightPosterior_apply, ← Finset.sum_div]
  exact div_self (reweightPosterior_denom_pos_of_exists hπ hπ' hp hex).ne'

/-- Simplex normalization of `reweightPosterior` on the probability simplex. -/
theorem reweightPosterior_sum {p π π' : Fin K → ℝ}
    (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c) (hp : ∀ c, 0 ≤ p c)
    (hs : ∑ c, p c = 1) :
    ∑ c : Fin K, reweightPosterior p π π' c = 1 := by
  simp_rw [reweightPosterior_apply, ← Finset.sum_div]
  exact div_self (reweightPosterior_denom_pos hπ hπ' hp hs).ne'

end ReweightPosteriorLemmas

section TiltClusterJoint

variable {𝓩 : Type*} [MeasurableSpace 𝓩] {K : ℕ}

/-- Prior-tilted joint distribution $P_{\pi'}(c, z) = \frac{\pi'(c)}{\pi(c)} P(c, z)$ obtained by
reweighting the cluster marginal from $\pi$ to $\pi'$. -/
noncomputable def tiltClusterJoint (P : Measure (Fin K × 𝓩)) (π π' : Fin K → ℝ) :
    Measure (Fin K × 𝓩) :=
  P.withDensity fun p ↦ ENNReal.ofReal (π' p.1 / π p.1)

/-- Definitional unfolding of `tiltClusterJoint`. -/
theorem tiltClusterJoint_def (P : Measure (Fin K × 𝓩)) (π π' : Fin K → ℝ) :
    tiltClusterJoint P π π' = P.withDensity fun p ↦ ENNReal.ofReal (π' p.1 / π p.1) := by rfl

private lemma measurable_tiltWeight (π π' : Fin K → ℝ) :
    Measurable fun p : Fin K × 𝓩 ↦ ENNReal.ofReal (π' p.1 / π p.1) :=
  (measurable_of_countable (fun c : Fin K ↦ ENNReal.ofReal (π' c / π c))).comp measurable_fst

/-- `tiltClusterJoint P π π'` is finite whenever `P` is finite. -/
instance instIsFiniteMeasureTiltClusterJoint (P : Measure (Fin K × 𝓩)) [IsFiniteMeasure P]
    (π π' : Fin K → ℝ) : IsFiniteMeasure (tiltClusterJoint P π π') := by
  refine ⟨?_⟩
  rw [tiltClusterJoint_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  let C : ℝ≥0∞ := ∑ c : Fin K, ENNReal.ofReal (π' c / π c)
  have hC_top : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  calc ∫⁻ p, ENNReal.ofReal (π' p.1 / π p.1) ∂P
      ≤ ∫⁻ _, C ∂P := lintegral_mono fun p ↦
        Finset.single_le_sum (f := fun c : Fin K ↦ ENNReal.ofReal (π' c / π c))
          (fun _ _ ↦ zero_le) (Finset.mem_univ p.1)
    _ = C * P Set.univ := lintegral_const C
    _ < ⊤ := ENNReal.mul_lt_top hC_top.lt_top (measure_lt_top P Set.univ)

private lemma tiltClusterJoint_fst_singleton (P : Measure (Fin K × 𝓩)) (π π' : Fin K → ℝ)
    (c : Fin K) :
    (tiltClusterJoint P π π').fst {c} = ENNReal.ofReal (π' c / π c) * P.fst {c} := by
  rw [tiltClusterJoint_def, Measure.fst_apply (measurableSet_singleton c),
    Measure.fst_apply (measurableSet_singleton c),
    withDensity_apply _ (measurable_fst (measurableSet_singleton c))]
  have hcongr : ∫⁻ p in Prod.fst ⁻¹' ({c} : Set (Fin K)), ENNReal.ofReal (π' p.1 / π p.1) ∂P =
      ∫⁻ _ in Prod.fst ⁻¹' ({c} : Set (Fin K)), ENNReal.ofReal (π' c / π c) ∂P := by
    refine setLIntegral_congr_fun (measurable_fst (measurableSet_singleton c)) fun p hp ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hp
    rw [hp]
  rw [hcongr, setLIntegral_const]

/-- Cluster marginal of `tiltClusterJoint P π π'` at singleton `{c}`. -/
theorem tiltClusterJoint_fst_real_singleton (P : Measure (Fin K × 𝓩))
    {π π' : Fin K → ℝ} (hPπ : ∀ c, P.fst.real {c} = π c) (hπ : ∀ c, 0 < π c)
    (hπ' : ∀ c, 0 ≤ π' c) (c : Fin K) :
    (tiltClusterJoint P π π').fst.real {c} = π' c := by
  rw [Measure.real, tiltClusterJoint_fst_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (hπ' c) (hπ c).le), ← Measure.real, hPπ c,
    div_mul_cancel₀ _ (hπ c).ne']

private lemma measure_univ_eq_sum_singleton (μ : Measure (Fin K)) :
    μ Set.univ = ∑ c : Fin K, μ {c} := by
  rw [show (Set.univ : Set (Fin K)) = ⋃ c : Fin K, ({c} : Set (Fin K)) by ext; simp,
    measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ ↦ measurableSet_singleton _), tsum_fintype]

/-- `tiltClusterJoint P π π'` is a probability measure whenever `P.fst` matches `π` and `π'` sums
to `1`. -/
theorem isProbabilityMeasure_tiltClusterJoint (P : Measure (Fin K × 𝓩)) [IsFiniteMeasure P]
    {π π' : Fin K → ℝ} (hPπ : ∀ c, P.fst.real {c} = π c) (hπ : ∀ c, 0 < π c)
    (hπ' : ∀ c, 0 < π' c) (hπ's : ∑ c : Fin K, π' c = 1) :
    IsProbabilityMeasure (tiltClusterJoint P π π') := by
  refine ⟨?_⟩
  have h1 : (tiltClusterJoint P π π') Set.univ = (tiltClusterJoint P π π').fst Set.univ := by
    rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ]
  rw [h1, measure_univ_eq_sum_singleton]
  have hterm : ∀ c : Fin K, (tiltClusterJoint P π π').fst {c} = ENNReal.ofReal (π' c) := fun c ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (tiltClusterJoint P π π').fst {c}),
      ← Measure.real, tiltClusterJoint_fst_real_singleton P hPπ hπ (fun j ↦ (hπ' j).le) c]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ (hπ' c).le), hπ's, ENNReal.ofReal_one]

/-- Absolute continuity of `tiltClusterJoint P π π'` with respect to `P`. -/
theorem tiltClusterJoint_absolutelyContinuous (P : Measure (Fin K × 𝓩)) (π π' : Fin K → ℝ) :
    tiltClusterJoint P π π' ≪ P :=
  withDensity_absolutelyContinuous _ _

/-- Absolute continuity of `(tiltClusterJoint P π π').snd` with respect to `P.snd`. -/
theorem tiltClusterJoint_snd_absolutelyContinuous (P : Measure (Fin K × 𝓩)) (π π' : Fin K → ℝ) :
    (tiltClusterJoint P π π').snd ≪ P.snd :=
  (tiltClusterJoint_absolutelyContinuous P π π').map measurable_snd

/-- Reverse absolute continuity `P ≪ tiltClusterJoint P π π'` when `π` and `π'` are positive. -/
theorem absolutelyContinuous_tiltClusterJoint (P : Measure (Fin K × 𝓩)) {π π' : Fin K → ℝ}
    (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c) :
    P ≪ tiltClusterJoint P π π' :=
  withDensity_absolutelyContinuous' (measurable_tiltWeight π π').aemeasurable <|
    Filter.Eventually.of_forall fun p ↦ (ENNReal.ofReal_pos.mpr (div_pos (hπ' p.1) (hπ p.1))).ne'

/-- Reverse absolute continuity `P.snd ≪ (tiltClusterJoint P π π').snd` when `π` and `π'` are
positive. -/
theorem snd_absolutelyContinuous_tiltClusterJoint (P : Measure (Fin K × 𝓩)) {π π' : Fin K → ℝ}
    (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c) :
    P.snd ≪ (tiltClusterJoint P π π').snd :=
  (absolutelyContinuous_tiltClusterJoint P hπ hπ').map measurable_snd

/-- General Bayes prior-tilting formula: for any measurable statistic `h : Fin K × 𝓩 → 𝓨`, the
conditional distribution of `Prod.fst` given `h` under `tiltClusterJoint P π π'` equals
`reweightPosterior` applied to the conditional distribution under `P`, `P.map h`-almost surely. -/
theorem ae_eq_reweightPosterior_condDistrib_tiltClusterJoint
    {𝓨 : Type*} [MeasurableSpace 𝓨] [NeZero K]
    (P : Measure (Fin K × 𝓩)) [IsFiniteMeasure P]
    {π π' : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c)
    {h : Fin K × 𝓩 → 𝓨} (hh : Measurable h) :
    ∀ᵐ y ∂(P.map h), ∀ c : Fin K,
      (condDistrib Prod.fst h (tiltClusterJoint P π π') y).real {c} =
        reweightPosterior (fun j ↦ (condDistrib Prod.fst h P y).real {j}) π π' c := by
  let Q := tiltClusterJoint P π π'
  let κP : Kernel 𝓨 (Fin K) := condDistrib Prod.fst h P
  let w : Fin K → ℝ≥0∞ := fun c ↦ ENNReal.ofReal (π' c / π c)
  have hw_meas : Measurable w := measurable_of_countable w
  have hw2 : Measurable (Function.uncurry fun (_ : 𝓨) c ↦ w c) := hw_meas.comp measurable_snd
  let κW : Kernel 𝓨 (Fin K) := κP.withDensity fun _ c ↦ w c
  have hκW_finite : IsFiniteKernel κW := by
    let C : ℝ≥0∞ := ∑ c : Fin K, w c
    have hC_top : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
    refine ⟨C, hC_top.lt_top, fun y ↦ ?_⟩
    rw [Kernel.withDensity_apply _ hw2, withDensity_apply _ .univ, setLIntegral_univ]
    calc ∫⁻ c, w c ∂κP y
        ≤ ∫⁻ _, C ∂κP y := lintegral_mono fun c ↦ Finset.single_le_sum (fun _ _ ↦ zero_le)
          (Finset.mem_univ c)
      _ = C * κP y Set.univ := lintegral_const C
      _ = C := by rw [measure_univ, mul_one]
  let Z : 𝓨 → ℝ≥0∞ := fun y ↦ κW y Set.univ
  have hZ_meas : Measurable Z := Kernel.measurable_coe κW MeasurableSet.univ
  have hZ_eq : ∀ y : 𝓨, Z y = ENNReal.ofReal (∑ j : Fin K, (π' j / π j) * (κP y).real {j}) := by
    intro y
    simp only [Z, κW, Kernel.withDensity_apply _ hw2]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_fintype]
    simp_rw [w, measureReal_def]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (hπ' j).le (hπ j).le) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_mul (div_nonneg (hπ' j).le (hπ j).le),
      ENNReal.ofReal_toReal (measure_ne_top (κP y) {j})]
  have hκP_sum : ∀ y : 𝓨, ∑ j : Fin K, (κP y).real {j} = 1 := fun y ↦ by
    have h := congrArg ENNReal.toReal (measure_univ_eq_sum_singleton (κP y))
    rw [measure_univ, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun j _ ↦ measure_ne_top (κP y) {j})] at h
    simpa [measureReal_def] using h.symm
  have hZ_pos : ∀ y : 𝓨, 0 < Z y := fun y ↦ by
    rw [hZ_eq y, ENNReal.ofReal_pos]
    exact reweightPosterior_denom_pos hπ hπ' (fun _ ↦ measureReal_nonneg) (hκP_sum y)
  have hZ_ne_top : ∀ y : 𝓨, Z y ≠ ⊤ := fun y ↦ by
    rw [hZ_eq y]; exact ENNReal.ofReal_ne_top
  let η : Kernel 𝓨 (Fin K) :=
    ⟨fun y ↦ (Z y)⁻¹ • κW y, Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simp_rw [_root_.smul_apply, smul_eq_mul]
      exact hZ_meas.inv.mul (Kernel.measurable_coe κW hs)⟩
  have hη_markov : IsMarkovKernel η := ⟨fun y ↦ ⟨by
    change (Z y)⁻¹ * κW y Set.univ = 1
    exact ENNReal.inv_mul_cancel (hZ_pos y).ne' (hZ_ne_top y)⟩⟩
  have hQ_joint : Q.map (fun p ↦ (h p, p.1)) =
      (P.map (fun p ↦ (h p, p.1))).withDensity (fun q : 𝓨 × Fin K ↦ w q.2) := by
    ext s hs
    dsimp only [Q]
    rw [Measure.map_apply (hh.prodMk measurable_fst) hs,
      withDensity_apply _ hs, tiltClusterJoint_def,
      withDensity_apply _ ((hh.prodMk measurable_fst) hs),
      ← lintegral_indicator ((hh.prodMk measurable_fst) hs), ← lintegral_indicator hs]
    symm
    exact lintegral_map ((hw_meas.comp measurable_snd).indicator hs) (hh.prodMk measurable_fst)
  have hP_dis : P.map (fun p ↦ (h p, p.1)) = P.map h ⊗ₘ κP :=
    (compProd_map_condDistrib hh.aemeasurable measurable_fst.aemeasurable).symm
  have hQ_compProd : Q.map (fun p ↦ (h p, p.1)) = P.map h ⊗ₘ κW := by
    rw [hQ_joint, hP_dis, Measure.compProd_withDensity hw2]
  have hQ_marg : Q.map h = (P.map h).withDensity Z := by
    ext t ht
    have h1 : Q.map h t = (Q.map (fun p ↦ (h p, p.1))) (t ×ˢ Set.univ) := by
      rw [Measure.map_apply hh ht, Measure.map_apply (hh.prodMk measurable_fst) (ht.prod .univ)]
      congr 1; ext a; simp
    rw [h1, hQ_compProd, Measure.compProd_apply_prod ht .univ, withDensity_apply _ ht]
  have hQ_dis : Q.map (fun p ↦ (h p, p.1)) = Q.map h ⊗ₘ η := by
    ext s hs
    rw [hQ_compProd, hQ_marg, Measure.compProd_apply hs, Measure.compProd_apply hs,
      lintegral_withDensity_eq_lintegral_mul _ hZ_meas
        (Kernel.measurable_kernel_prodMk_left (κ := η) hs)]
    refine lintegral_congr fun y ↦ ?_
    change κW y (Prod.mk y ⁻¹' s) = Z y * ((Z y)⁻¹ * κW y (Prod.mk y ⁻¹' s))
    rw [← mul_assoc, ENNReal.mul_inv_cancel (hZ_pos y).ne' (hZ_ne_top y), one_mul]
  have hcondQ : condDistrib Prod.fst h Q =ᵐ[Q.map h] η :=
    condDistrib_ae_eq_of_measure_eq_compProd hh.aemeasurable measurable_fst.aemeasurable hQ_dis
  have hac : P.map h ≪ Q.map h :=
    (absolutelyContinuous_tiltClusterJoint P hπ hπ').map hh
  filter_upwards [hac hcondQ] with y hy c
  have hηc : (η y).real {c} = reweightPosterior (fun j ↦ (κP y).real {j}) π π' c := by
    change ((Z y)⁻¹ * κW y {c}).toReal = _
    have hκWc : κW y {c} = ENNReal.ofReal ((π' c / π c) * (κP y).real {c}) := by
      simp only [κW, Kernel.withDensity_apply _ hw2]
      rw [withDensity_apply _ (measurableSet_singleton c), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac' _ hw_meas, smul_eq_mul]
      dsimp only [w]
      rw [mul_comm, ← ENNReal.ofReal_toReal (measure_ne_top (κP y) {c}), ← measureReal_def,
        ← ENNReal.ofReal_mul (div_nonneg (hπ' c).le (hπ c).le), mul_comm]
    rw [ENNReal.toReal_mul, hZ_eq y, hκWc, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (reweightPosterior_denom_pos hπ hπ' (fun _ ↦ measureReal_nonneg)
        (hκP_sum y)).le,
      ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (hπ' c).le (hπ c).le) measureReal_nonneg),
      reweightPosterior_apply, div_eq_inv_mul]
    ring
  rw [hy, hηc]

/-- Specialization of `ae_eq_reweightPosterior_condDistrib_tiltClusterJoint` to `Prod.snd`. -/
theorem ae_eq_reweightPosterior_condDistrib_snd_tiltClusterJoint [NeZero K]
    (P : Measure (Fin K × 𝓩)) [IsFiniteMeasure P]
    {π π' : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c) :
    ∀ᵐ z ∂P.snd, ∀ c : Fin K,
      (condDistrib Prod.fst Prod.snd (tiltClusterJoint P π π') z).real {c} =
        reweightPosterior (fun j ↦ (condDistrib Prod.fst Prod.snd P z).real {j}) π π' c :=
  ae_eq_reweightPosterior_condDistrib_tiltClusterJoint P hπ hπ' measurable_snd

/-- Specialization of `ae_eq_reweightPosterior_condDistrib_tiltClusterJoint` to `d ∘ Prod.snd`,
pulled back to `P.snd`-almost everywhere in `z`. -/
theorem ae_eq_reweightPosterior_condDistrib_comp_tiltClusterJoint
    {𝓦 : Type*} [MeasurableSpace 𝓦] [NeZero K]
    (P : Measure (Fin K × 𝓩)) [IsFiniteMeasure P]
    {π π' : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c)
    {d : 𝓩 → 𝓦} (hd : Measurable d) :
    ∀ᵐ z ∂P.snd, ∀ c : Fin K,
      (condDistrib Prod.fst (d ∘ Prod.snd) (tiltClusterJoint P π π') (d z)).real {c} =
        reweightPosterior
          (fun j ↦ (condDistrib Prod.fst (d ∘ Prod.snd) P (d z)).real {j}) π π' c := by
  have hae := ae_eq_reweightPosterior_condDistrib_tiltClusterJoint P hπ hπ'
    (hd.comp measurable_snd)
  rw [← Measure.map_map hd measurable_snd] at hae
  exact ae_of_ae_map hd.aemeasurable hae

/-- Under conditional-independence sufficiency `C ⟂ᵢ Z | d(Z)` for `P`, the tilted posteriors under
`tiltClusterJoint P π π'` given `Z` and given `d(Z)` still agree `P.snd`-almost everywhere. -/
theorem ae_eq_posterior_tiltClusterJoint_of_condIndepFun
    {𝓦 : Type*} [MeasurableSpace 𝓦] [StandardBorelSpace 𝓩] [NeZero K]
    (P : Measure (Fin K × 𝓩)) [IsProbabilityMeasure P]
    {d : 𝓩 → 𝓦} (hd : Measurable d)
    (hsuff : Prod.fst ⟂ᵢ[d ∘ Prod.snd, hd.comp measurable_snd; P] Prod.snd)
    {π π' : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπ' : ∀ c, 0 < π' c) :
    ∀ᵐ z ∂P.snd, ∀ c : Fin K,
      (condDistrib Prod.fst Prod.snd (tiltClusterJoint P π π') z).real {c} =
        (condDistrib Prod.fst (d ∘ Prod.snd) (tiltClusterJoint P π π') (d z)).real {c} := by
  filter_upwards [ae_eq_reweightPosterior_condDistrib_snd_tiltClusterJoint P hπ hπ',
    ae_eq_reweightPosterior_condDistrib_comp_tiltClusterJoint P hπ hπ' hd,
    ae_eq_posterior_of_condIndepFun P hd hsuff] with z hz1 hz2 hzs c
  rw [hz1 c, hz2 c]
  have hfun : (fun j ↦ (condDistrib Prod.fst Prod.snd P z).real {j}) =
      fun j ↦ (condDistrib Prod.fst (d ∘ Prod.snd) P (d z)).real {j} := funext hzs
  rw [hfun]

end TiltClusterJoint

section GaussianMixJoint

variable {K d : ℕ}

/-- Joint probability measure of a $K$-component Gaussian mixture on
`Fin K × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianMixJointMeasure
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (π : Fin K → ℝ) (_hπ : ∀ c, 0 < π c) (_hπs : ∑ c : Fin K, π c = 1) :
    Measure (Fin K × EuclideanSpace ℝ (Fin d)) :=
  ∑ c : Fin K, ENNReal.ofReal (π c) • (Measure.dirac c).prod (multivariateGaussian (μ c) (S c))

/-- Definitional unfolding of `gaussianMixJointMeasure`. -/
theorem gaussianMixJointMeasure_def
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (π : Fin K → ℝ) (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1) :
    gaussianMixJointMeasure μ S π hπ hπs =
      ∑ c : Fin K,
        ENNReal.ofReal (π c) • (Measure.dirac c).prod (multivariateGaussian (μ c) (S c)) := by
  rfl

/-- `gaussianMixJointMeasure` is a probability measure. -/
instance isProbabilityMeasure_gaussianMixJointMeasure
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (π : Fin K → ℝ) (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1) :
    IsProbabilityMeasure (gaussianMixJointMeasure μ S π hπ hπs) := by
  refine ⟨?_⟩
  rw [gaussianMixJointMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  simp only [_root_.smul_apply, smul_eq_mul, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ (hπ c).le), hπs, ENNReal.ofReal_one]

/-- The first marginal of `gaussianMixJointMeasure` assigns mass `π c` to `{c}`. -/
theorem gaussianMixJointMeasure_fst_real_singleton
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (π : Fin K → ℝ) (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1) (c : Fin K) :
    (gaussianMixJointMeasure μ S π hπ hπs).fst.real {c} = π c := by
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton c), gaussianMixJointMeasure_def,
    ← Measure.sum_fintype, Measure.sum_apply _ (measurable_fst (measurableSet_singleton c)),
    tsum_fintype]
  have hpre : (Prod.fst ⁻¹' ({c} : Set (Fin K)) : Set (Fin K × EuclideanSpace ℝ (Fin d))) =
      {c} ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  simp only [hpre, _root_.smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one,
    Measure.dirac_apply' _ (measurableSet_singleton c), Set.indicator_apply, Set.mem_singleton_iff,
    Pi.one_apply]
  have hsum : (∑ x : Fin K, ENNReal.ofReal (π x) * if x = c then 1 else 0) =
      ENNReal.ofReal (π c) := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hbc; simp [hbc]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [hsum, ENNReal.toReal_ofReal (hπ c).le]

private lemma gaussianMixDensity_eq_pi_mul_pdfReal (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) (c : Fin K)
    (z : EuclideanSpace ℝ (Fin d)) :
    gaussianMixDensity μ S π c z =
      π c * TauCeti.Probability.multivariateGaussianPDFReal (μ c) (S c) z := by
  rw [gaussianMixDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
    Fintype.card_fin, mahalanobisSq_def]
  congr 1; congr 1
  · congr 1; congr 1; ring
  · congr 1; ring

private lemma snd_gaussianMixJointMeasure_eq_sum
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (π : Fin K → ℝ) (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1) :
    (gaussianMixJointMeasure μ S π hπ hπs).snd =
      ∑ c : Fin K, ENNReal.ofReal (π c) • multivariateGaussian (μ c) (S c) := by
  ext s hs
  rw [Measure.snd_apply hs, gaussianMixJointMeasure_def, ← Measure.sum_fintype,
    Measure.sum_apply _ (measurable_snd hs), ← Measure.sum_fintype, Measure.sum_apply _ hs,
    tsum_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpre : (Prod.snd ⁻¹' s : Set (Fin K × EuclideanSpace ℝ (Fin d))) = Set.univ ×ˢ s := by
    ext ⟨a, b⟩; simp
  simp [hpre, Measure.prod_prod]

/-- Under positive-definite covariances, the latent marginal `(gaussianMixJointMeasure ...).snd` has
Lebesgue density `∑ c, gaussianMixDensity μ S π c z`. -/
theorem snd_gaussianMixJointMeasure_eq_withDensity
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {S : Fin K → Matrix (Fin d) (Fin d) ℝ}
    {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1)
    (hS : ∀ c, (S c).PosDef) :
    (gaussianMixJointMeasure μ S π hπ hπs).snd =
      volume.withDensity fun z ↦ ENNReal.ofReal (∑ c : Fin K, gaussianMixDensity μ S π c z) := by
  rw [snd_gaussianMixJointMeasure_eq_sum]
  have hcomp : ∀ c : Fin K, ENNReal.ofReal (π c) • multivariateGaussian (μ c) (S c) =
      volume.withDensity fun z ↦ ENNReal.ofReal (gaussianMixDensity μ S π c z) := fun c ↦ by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (hS c) (μ c),
      ← withDensity_smul _ (TauCeti.Probability.measurable_multivariateGaussianPDF (μ c) (S c))]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, TauCeti.Probability.multivariateGaussianPDF_def,
      ← ENNReal.ofReal_mul (hπ c).le]
    dsimp only
    rw [gaussianMixDensity_eq_pi_mul_pdfReal]
  simp_rw [hcomp]
  ext s hs
  rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype, withDensity_apply _ hs]
  simp_rw [withDensity_apply _ hs]
  have hm : ∀ c ∈ (Finset.univ : Finset (Fin K)),
      Measurable fun z ↦ ENNReal.ofReal (gaussianMixDensity μ S π c z) := fun c _ ↦ by
    rw [show gaussianMixDensity μ S π c =
        fun z ↦ π c * TauCeti.Probability.multivariateGaussianPDFReal (μ c) (S c) z from
      funext fun z ↦ gaussianMixDensity_eq_pi_mul_pdfReal μ S π c z]
    exact ((TauCeti.Probability.measurable_multivariateGaussianPDFReal (μ c) (S c)).const_mul
      (π c)).ennreal_ofReal
  rw [← lintegral_finsetSum Finset.univ hm]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  exact (ENNReal.ofReal_sum_of_nonneg fun c _ ↦ (gaussianMixDensity_pos μ hπ hS c z).le).symm

private lemma measurable_gaussianMixDensity (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) (c : Fin K) :
    Measurable (gaussianMixDensity μ S π c) := by
  rw [show gaussianMixDensity μ S π c =
      fun z ↦ π c * TauCeti.Probability.multivariateGaussianPDFReal (μ c) (S c) z from
    funext fun z ↦ gaussianMixDensity_eq_pi_mul_pdfReal μ S π c z]
  exact (TauCeti.Probability.measurable_multivariateGaussianPDFReal (μ c) (S c)).const_mul (π c)

private lemma measurable_gaussianMixPosterior (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ) (π : Fin K → ℝ) (c : Fin K) :
    Measurable fun z ↦ gaussianMixPosterior μ S π z c := by
  simp_rw [gaussianMixPosterior_apply]
  exact (measurable_gaussianMixDensity μ S π c).div
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_gaussianMixDensity μ S π j)

private lemma map_swap_gaussianMixJointMeasure [NeZero K]
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {S : Fin K → Matrix (Fin d) (Fin d) ℝ}
    {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1)
    (hS : ∀ c, (S c).PosDef) (κ : Kernel (EuclideanSpace ℝ (Fin d)) (Fin K))
    [IsSFiniteKernel κ]
    (hκ : ∀ z, κ z = ∑ c : Fin K, ENNReal.ofReal (gaussianMixPosterior μ S π z c) •
      Measure.dirac c) :
    (gaussianMixJointMeasure μ S π hπ hπs).map (fun p ↦ (p.2, p.1)) =
      (gaussianMixJointMeasure μ S π hπ hπs).snd ⊗ₘ κ := by
  classical
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.compProd_apply_prod hs ht,
    Measure.map_apply (measurable_snd.prodMk measurable_fst) (hs.prod ht)]
  have hpre : (fun p : Fin K × EuclideanSpace ℝ (Fin d) ↦ (p.2, p.1)) ⁻¹' (s ×ˢ t) =
      t ×ˢ s := by ext ⟨c, z⟩; exact and_comm
  conv_lhs =>
    rw [hpre, gaussianMixJointMeasure_def, ← Measure.sum_fintype,
      Measure.sum_apply _ (ht.prod hs), tsum_fintype]
  have hrhs : (∑ c : Fin K, (ENNReal.ofReal (π c) • (Measure.dirac c).prod
      (multivariateGaussian (μ c) (S c))) (t ×ˢ s)) =
      ∑ c : Fin K, if c ∈ t then
        ∫⁻ z in s, ENNReal.ofReal (gaussianMixDensity μ S π c z) ∂volume else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [_root_.smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.dirac_apply' _ ht, Set.indicator_apply, Pi.one_apply]
    split_ifs with hc
    · rw [one_mul, TauCeti.Probability.multivariateGaussian_eq_withDensity (hS c) (μ c),
        withDensity_apply _ hs, ← lintegral_const_mul _
          (TauCeti.Probability.measurable_multivariateGaussianPDF (μ c) (S c))]
      refine setLIntegral_congr_fun hs fun z _ ↦ ?_
      rw [TauCeti.Probability.multivariateGaussianPDF_def]
      change ENNReal.ofReal (π c) *
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal (μ c) (S c) z) = _
      rw [← ENNReal.ofReal_mul (hπ c).le, gaussianMixDensity_eq_pi_mul_pdfReal]
    · simp
  rw [hrhs, snd_gaussianMixJointMeasure_eq_withDensity μ hπ hπs hS,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_gaussianMixDensity μ S π j).ennreal_ofReal (Kernel.measurable_coe κ ht) hs]
  have hlhs : ∀ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (∑ j : Fin K, gaussianMixDensity μ S π j z) * κ z t =
        ∑ c : Fin K, if c ∈ t then ENNReal.ofReal (gaussianMixDensity μ S π c z) else 0 := by
    intro z
    let D := ∑ j : Fin K, gaussianMixDensity μ S π j z
    have hD : 0 < D := Finset.sum_pos (fun j _ ↦ gaussianMixDensity_pos μ hπ hS j z)
      Finset.univ_nonempty
    rw [hκ z, ← Measure.sum_fintype, Measure.sum_apply _ ht, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ ht, Set.indicator_apply,
      Pi.one_apply]
    split_ifs with hc
    · rw [mul_one, ← ENNReal.ofReal_mul hD.le, gaussianMixPosterior_apply,
        mul_div_cancel₀ _ hD.ne']
    · simp
  have hcongr : ∫⁻ x in s,
      ((fun x ↦ ENNReal.ofReal (∑ i : Fin K, gaussianMixDensity μ S π i x)) *
        fun a ↦ κ a t) x ∂volume =
      ∫⁻ z in s, ∑ c : Fin K,
        (if c ∈ t then ENNReal.ofReal (gaussianMixDensity μ S π c z) else 0) ∂volume :=
    setLIntegral_congr_fun hs fun z _ ↦ hlhs z
  rw [hcongr]
  have hm : ∀ c ∈ (Finset.univ : Finset (Fin K)),
      Measurable fun z ↦ if c ∈ t then ENNReal.ofReal (gaussianMixDensity μ S π c z) else 0 := by
    intro c _
    by_cases hc : c ∈ t
    · simp only [hc, ↓reduceIte]; exact (measurable_gaussianMixDensity μ S π c).ennreal_ofReal
    · simp only [hc, ↓reduceIte]; exact measurable_const
  rw [lintegral_finsetSum Finset.univ hm]
  exact Eq.symm (Finset.sum_congr rfl fun c _ ↦ by by_cases hc : c ∈ t <;> simp [hc])

/-- Exact conditional cluster distribution of `gaussianMixJointMeasure`: `condDistrib Prod.fst
Prod.snd` equals `gaussianMixPosterior μ S π` almost surely under the latent marginal. -/
theorem condDistrib_gaussianMixJointMeasure [NeZero K]
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {S : Fin K → Matrix (Fin d) (Fin d) ℝ}
    {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1)
    (hS : ∀ c, (S c).PosDef) :
    ∀ᵐ z ∂(gaussianMixJointMeasure μ S π hπ hπs).snd, ∀ c : Fin K,
      (condDistrib Prod.fst Prod.snd (gaussianMixJointMeasure μ S π hπ hπs) z).real {c} =
        gaussianMixPosterior μ S π z c := by
  let P := gaussianMixJointMeasure μ S π hπ hπs
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) (Fin K) :=
    ⟨fun z ↦ ∑ c : Fin K, ENNReal.ofReal (gaussianMixPosterior μ S π z c) • Measure.dirac c,
      Measure.measurable_of_measurable_coe _ fun s _ ↦ by
        rw [show (fun z ↦ (∑ c : Fin K, ENNReal.ofReal (gaussianMixPosterior μ S π z c) •
          Measure.dirac c) s) = fun z ↦ ∑ c : Fin K,
          (ENNReal.ofReal (gaussianMixPosterior μ S π z c) • Measure.dirac c) s by
            funext z; rw [← Measure.sum_fintype, Measure.sum_apply _ .of_discrete, tsum_fintype]]
        refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
        exact (measurable_gaussianMixPosterior μ S π c).ennreal_ofReal.mul measurable_const⟩
  have hκ_markov : IsMarkovKernel κ := ⟨fun z ↦ ⟨by
    change (∑ c : Fin K, ENNReal.ofReal (gaussianMixPosterior μ S π z c) • Measure.dirac c)
      Set.univ = 1
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ (gaussianMixPosterior_pos μ hπ hS z c).le]
    have hsum : ∑ c : Fin K, gaussianMixPosterior μ S π z c = 1 := by
      simp_rw [gaussianMixPosterior_apply, ← Finset.sum_div]
      exact div_self (Finset.sum_pos (fun j _ ↦ gaussianMixDensity_pos μ hπ hS j z)
        Finset.univ_nonempty).ne'
    rw [hsum, ENNReal.ofReal_one]⟩⟩
  let : IsMarkovKernel κ := hκ_markov
  have hdis : P.map (fun p ↦ (p.2, p.1)) = P.snd ⊗ₘ κ :=
    map_swap_gaussianMixJointMeasure μ hπ hπs hS κ fun _ ↦ rfl
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd (μ := P)
    measurable_snd.aemeasurable measurable_fst.aemeasurable hdis
  filter_upwards [hcond] with z hz c
  rw [hz]
  change (∑ j : Fin K, ENNReal.ofReal (gaussianMixPosterior μ S π z j) • Measure.dirac j).real {c}
    = gaussianMixPosterior μ S π z c
  rw [Measure.real, ← Measure.sum_fintype, Measure.sum_apply _ (measurableSet_singleton c),
    tsum_fintype]
  have hsum : (∑ j : Fin K, (ENNReal.ofReal (gaussianMixPosterior μ S π z j) • Measure.dirac j)
      {c}) = ENNReal.ofReal (gaussianMixPosterior μ S π z c) := by
    rw [Finset.sum_eq_single c]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton c)]
    · intro j _ hjc
      simp [Measure.dirac_apply' _ (measurableSet_singleton c), hjc.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [hsum, ENNReal.toReal_ofReal (gaussianMixPosterior_pos μ hπ hS z c).le]

/-- Prior tilting a `gaussianMixJointMeasure` from `π` to `π'` yields the `π'` mixture measure. -/
theorem gaussianMixJointMeasure_eq_tiltClusterJoint
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
    {π π' : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1)
    (hπ' : ∀ c, 0 < π' c) (hπ's : ∑ c : Fin K, π' c = 1) :
    gaussianMixJointMeasure μ S π' hπ' hπ's =
      tiltClusterJoint (gaussianMixJointMeasure μ S π hπ hπs) π π' := by
  ext s hs
  rw [tiltClusterJoint_def, withDensity_apply _ hs, gaussianMixJointMeasure_def,
    gaussianMixJointMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype,
    ← lintegral_indicator hs, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, lintegral_smul_measure, smul_eq_mul, Measure.dirac_prod,
    lintegral_map ((measurable_tiltWeight π π').indicator hs) (measurable_prodMk_left),
    Measure.map_apply (measurable_prodMk_left) hs]
  have hconst :
      ∫⁻ b, s.indicator (fun p ↦ ENNReal.ofReal (π' p.1 / π p.1)) (c, b)
        ∂multivariateGaussian (μ c) (S c) =
      ENNReal.ofReal (π' c / π c) *
        multivariateGaussian (μ c) (S c) (Prod.mk c ⁻¹' s) := by
    rw [← setLIntegral_const (Prod.mk c ⁻¹' s) (ENNReal.ofReal (π' c / π c)),
      ← lintegral_indicator (measurable_prodMk_left hs)]
    refine lintegral_congr fun b ↦ ?_
    by_cases hb : (c, b) ∈ s <;> simp [hb]
  rw [hconst, ← mul_assoc, ← ENNReal.ofReal_mul (hπ c).le, mul_div_cancel₀ _ (hπ c).ne']

/-- Exact algebraic consistency of `reweightPosterior` on `gaussianMixPosterior`: tilting the prior
from `π` to `π'` transforms `gaussianMixPosterior μ S π z` into `gaussianMixPosterior μ S π' z`. -/
theorem reweightPosterior_gaussianMixPosterior [NeZero K]
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {S : Fin K → Matrix (Fin d) (Fin d) ℝ}
    {π : Fin K → ℝ} (π' : Fin K → ℝ) (hπ : ∀ c, 0 < π c)
    (hS : ∀ c, (S c).PosDef) (z : EuclideanSpace ℝ (Fin d)) (c : Fin K) :
    reweightPosterior (gaussianMixPosterior μ S π z) π π' c =
      gaussianMixPosterior μ S π' z c := by
  let D := ∑ j : Fin K, gaussianMixDensity μ S π j z
  have hD : 0 < D := Finset.sum_pos (fun j _ ↦ gaussianMixDensity_pos μ hπ hS j z)
    Finset.univ_nonempty
  have hterm : ∀ j : Fin K,
      (π' j / π j) * gaussianMixPosterior μ S π z j =
        gaussianMixDensity μ S π' j z / D := fun j ↦ by
    rw [gaussianMixPosterior_apply, gaussianMixDensity_apply, gaussianMixDensity_apply]
    change (π' j / π j) * (π j * _ / D) = (π' j * _) / D
    field_simp [(hπ j).ne']
  rw [reweightPosterior_apply]
  simp_rw [hterm, ← Finset.sum_div, div_div_div_cancel_right₀ hD.ne']
  rfl

/-- Mutual absolute continuity of the latent marginals of `gaussianMixJointMeasure` under any two
strictly positive cluster priors `π` and `π'`. -/
theorem snd_gaussianMixJointMeasure_absolutelyContinuous
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
    {π π' : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1)
    (hπ' : ∀ c, 0 < π' c) (hπ's : ∑ c : Fin K, π' c = 1) :
    (gaussianMixJointMeasure μ S π' hπ' hπ's).snd ≪
      (gaussianMixJointMeasure μ S π hπ hπs).snd := by
  rw [gaussianMixJointMeasure_eq_tiltClusterJoint μ S hπ hπs hπ' hπ's]
  exact tiltClusterJoint_snd_absolutelyContinuous _ π π'

/-- Measurability of `bernoulliSigmoid` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_bernoulliSigmoid :
    Measurable (bernoulliSigmoid : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  rw [bernoulliSigmoid_def]
  refine Continuous.measurable ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  exact ((continuous_const.add
    (Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).neg))).inv₀
    fun θ ↦ ne_of_gt (add_pos one_pos (Real.exp_pos _))

/-- Measurability of `bernoulliLogit` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_bernoulliLogit :
    Measurable (bernoulliLogit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  rw [bernoulliLogit_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun k ↦ ?_)
  have hk : Measurable fun dVec : EuclideanSpace ℝ (Fin d) ↦ dVec k :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable
  exact (hk.div (measurable_const.sub hk)).log

/-- **Sufficiency of `bernoulliSigmoid`**: because `bernoulliLogit` inverts `bernoulliSigmoid`,
$C \perp\!\!\!\perp Z \mid \sigma(Z)$ holds unconditionally for every Gaussian mixture. -/
theorem condIndepFun_bernoulliSigmoid_gaussianMixJointMeasure
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
    {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1) :
    Prod.fst ⟂ᵢ[bernoulliSigmoid ∘ Prod.snd, measurable_bernoulliSigmoid.comp measurable_snd;
      gaussianMixJointMeasure μ S π hπ hπs] Prod.snd := by
  have heq : (Prod.snd : Fin K × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      bernoulliLogit ∘ (bernoulliSigmoid ∘ Prod.snd) := by
    ext ⟨_, z⟩ k
    simp [bernoulliLogit_bernoulliSigmoid]
  have hm : Measurable[MeasurableSpace.comap
      (bernoulliSigmoid ∘ (Prod.snd : Fin K × EuclideanSpace ℝ (Fin d) → _)) inferInstance]
      (bernoulliLogit ∘ (bernoulliSigmoid ∘ (Prod.snd : Fin K × EuclideanSpace ℝ (Fin d) → _))) :=
    measurable_bernoulliLogit.comp (Measurable.of_comap_le le_rfl)
  rw [← heq] at hm
  exact condIndepFun_of_measurable_right measurable_fst hm

/-- Measurability of the non-injective projection decoder `z ↦ bernoulliSigmoid (!₂[z 0, 0])`. -/
theorem measurable_bernoulliSigmoid_projZero :
    Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ bernoulliSigmoid (!₂[z 0, 0]) := by
  refine measurable_bernoulliSigmoid.comp ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  · exact measurable_const

/-- Non-injectivity of `z ↦ bernoulliSigmoid (!₂[z 0, 0])` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_injective_bernoulliSigmoid_projZero :
    ¬ Function.Injective fun z : EuclideanSpace ℝ (Fin 2) ↦ bernoulliSigmoid (!₂[z 0, 0]) := by
  intro hinj
  have heq := hinj (a₁ := !₂[(0 : ℝ), 0]) (a₂ := !₂[(0 : ℝ), 1]) (by simp)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  norm_num at h1

/-- **Non-injective sufficient statistic**: for 2D Gaussian mixtures with means `μ c 1 = 0` and
identity covariances `S c = 1`, the non-injective map `z ↦ bernoulliSigmoid (!₂[z 0, 0])` is a
sufficient statistic for the cluster label `C`, i.e. $C \perp\!\!\!\perp Z \mid d(Z)$. -/
theorem condIndepFun_bernoulliSigmoid_projZero_gaussianMixJointMeasure [NeZero K]
    (μ : Fin K → EuclideanSpace ℝ (Fin 2)) (S : Fin K → Matrix (Fin 2) (Fin 2) ℝ)
    {π : Fin K → ℝ} (hπ : ∀ c, 0 < π c) (hπs : ∑ c : Fin K, π c = 1)
    (hμ1 : ∀ c, μ c 1 = 0) (hS1 : ∀ c, S c = 1) :
    Prod.fst ⟂ᵢ[(fun z ↦ bernoulliSigmoid (!₂[z 0, 0])) ∘ Prod.snd,
      measurable_bernoulliSigmoid_projZero.comp measurable_snd;
      gaussianMixJointMeasure μ S π hπ hπs] Prod.snd := by
  classical
  let P := gaussianMixJointMeasure μ S π hπ hπs
  let dMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ bernoulliSigmoid (!₂[z 0, 0])
  have hdMap : Measurable dMap := measurable_bernoulliSigmoid_projZero
  have hS : ∀ c, (S c).PosDef := fun c ↦ hS1 c ▸ Matrix.PosDef.one
  have hpost_proj : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ c : Fin K,
      gaussianMixPosterior μ S π (!₂[z 0, 0]) c = gaussianMixPosterior μ S π z c := by
    intro z c
    have hmah (u : EuclideanSpace ℝ (Fin 2)) (j : Fin K) :
        mahalanobisSq (μ j) (S j) u = (u 0 - μ j 0) ^ 2 + (u 1) ^ 2 := by
      rw [hS1 j, mahalanobisSq_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [hμ1 j]
    let efac := Real.exp (-(2⁻¹ * (z 1) ^ 2))
    have hefac : 0 < efac := Real.exp_pos _
    have hdens (j : Fin K) :
        gaussianMixDensity μ S π j z = efac * gaussianMixDensity μ S π j (!₂[z 0, 0]) := by
      rw [gaussianMixDensity_apply, gaussianMixDensity_apply, hmah z j, hmah (!₂[z 0, 0]) j]
      rw [show ((!₂[z 0, 0] : EuclideanSpace ℝ (Fin 2)) 0) = z 0 from rfl,
        show ((!₂[z 0, 0] : EuclideanSpace ℝ (Fin 2)) 1) = 0 from rfl]
      rw [show -(2⁻¹ * ((z 0 - μ j 0) ^ 2 + z 1 ^ 2)) =
        -(2⁻¹ * z 1 ^ 2) + -(2⁻¹ * ((z 0 - μ j 0) ^ 2 + 0 ^ 2)) by ring, Real.exp_add]
      dsimp [efac]; ring
    simp_rw [gaussianMixPosterior_apply, hdens, ← Finset.mul_sum,
      mul_div_mul_left _ _ hefac.ne']
  let postK : Kernel (EuclideanSpace ℝ (Fin 2)) (Fin K) :=
    ⟨fun w ↦ ∑ c : Fin K, ENNReal.ofReal
        (gaussianMixPosterior μ S π (!₂[(bernoulliLogit w) 0, 0]) c) • Measure.dirac c,
      Measure.measurable_of_measurable_coe _ fun s _ ↦ by
        rw [show (fun w ↦ (∑ c : Fin K, ENNReal.ofReal
          (gaussianMixPosterior μ S π (!₂[(bernoulliLogit w) 0, 0]) c) • Measure.dirac c) s) =
          fun w ↦ ∑ c : Fin K, (ENNReal.ofReal
            (gaussianMixPosterior μ S π (!₂[(bernoulliLogit w) 0, 0]) c) • Measure.dirac c) s by
            funext w; rw [← Measure.sum_fintype, Measure.sum_apply _ .of_discrete, tsum_fintype]]
        refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
        have harg : Measurable fun w : EuclideanSpace ℝ (Fin 2) ↦
            (!₂[(bernoulliLogit w) 0, 0] : EuclideanSpace ℝ (Fin 2)) :=
          (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
            (measurable_pi_iff.mpr fun i ↦ by
              fin_cases i
              · exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).comp
                  measurable_bernoulliLogit
              · exact measurable_const)
        exact ((measurable_gaussianMixPosterior μ S π c).comp harg).ennreal_ofReal.mul
          measurable_const⟩
  have hpostK_eval : ∀ z : EuclideanSpace ℝ (Fin 2),
      postK (dMap z) =
        ∑ c : Fin K, ENNReal.ofReal (gaussianMixPosterior μ S π z c) • Measure.dirac c := by
    intro z
    refine Measure.ext fun s _ ↦ ?_
    simp only [postK, Kernel.coe_mk, dMap, bernoulliLogit_bernoulliSigmoid, hpost_proj]
  have hpostK_markov : IsMarkovKernel postK := ⟨fun w ↦ ⟨by
    change (∑ c : Fin K, ENNReal.ofReal
      (gaussianMixPosterior μ S π (!₂[(bernoulliLogit w) 0, 0]) c) • Measure.dirac c) Set.univ = 1
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ (gaussianMixPosterior_pos μ hπ hS _ c).le]
    have hsum : ∑ c : Fin K, gaussianMixPosterior μ S π (!₂[(bernoulliLogit w) 0, 0]) c = 1 := by
      simp_rw [gaussianMixPosterior_apply, ← Finset.sum_div]
      exact div_self (Finset.sum_pos (fun j _ ↦ gaussianMixDensity_pos μ hπ hS j _)
        Finset.univ_nonempty).ne'
    rw [hsum, ENNReal.ofReal_one]⟩⟩
  have hdis_base : P.map (fun p ↦ (p.2, p.1)) = P.snd ⊗ₘ (postK.comap dMap hdMap) :=
    map_swap_gaussianMixJointMeasure μ hπ hπs hS (postK.comap dMap hdMap) fun z ↦ by
      rw [Kernel.comap_apply, hpostK_eval z]
  let fPair : Fin K × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun p ↦ (dMap p.2, p.2)
  have hfPair : Measurable fPair := (hdMap.comp measurable_snd).prodMk measurable_snd
  have hdis_pair : P.map (fun p ↦ (fPair p, p.1)) =
      P.map fPair ⊗ₘ (postK.prodMkRight (EuclideanSpace ℝ (Fin 2))) := by
    ext A hA
    have hm1 : Measurable fun p : Fin K × EuclideanSpace ℝ (Fin 2) ↦ (fPair p, p.1) :=
      hfPair.prodMk measurable_fst
    have hm2 : Measurable fun q : EuclideanSpace ℝ (Fin 2) × Fin K ↦ ((dMap q.1, q.1), q.2) :=
      ((hdMap.comp measurable_fst).prodMk measurable_fst).prodMk measurable_snd
    rw [Measure.map_apply hm1 hA,
      show (fun p : Fin K × EuclideanSpace ℝ (Fin 2) ↦ (fPair p, p.1)) ⁻¹' A =
        (fun p ↦ (p.2, p.1)) ⁻¹' ((fun q : EuclideanSpace ℝ (Fin 2) × Fin K ↦
          ((dMap q.1, q.1), q.2)) ⁻¹' A) from rfl,
      ← Measure.map_apply (measurable_snd.prodMk measurable_fst) (hA.preimage hm2),
      hdis_base, Measure.compProd_apply (hA.preimage hm2), Measure.compProd_apply hA,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hfPair,
      show P.snd = P.map Prod.snd from rfl,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hA.preimage hm2)) measurable_snd]
    refine lintegral_congr fun p ↦ ?_
    simp only [Kernel.prodMkRight_apply, Kernel.comap_apply, fPair]
    rfl
  let fd : Fin K × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ dMap p.2
  have hfd : Measurable fd := hdMap.comp measurable_snd
  have hdis_d : P.map (fun p ↦ (fd p, p.1)) = P.map fd ⊗ₘ postK := by
    ext B hB
    let fB : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × Fin K →
        EuclideanSpace ℝ (Fin 2) × Fin K := fun q ↦ (q.1.1, q.2)
    have hmB : Measurable fB := measurable_fst.fst.prodMk measurable_snd
    have h1 : P.map (fun p ↦ (fd p, p.1)) B = P.map (fun p ↦ (fPair p, p.1)) (fB ⁻¹' B) := by
      rw [Measure.map_apply (hfd.prodMk measurable_fst) hB,
        Measure.map_apply (hfPair.prodMk measurable_fst) (hB.preimage hmB)]
      rfl
    rw [h1, hdis_pair, Measure.compProd_apply (hB.preimage hmB), Measure.compProd_apply hB,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hB.preimage hmB)) hfPair,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hB) hfd]
    refine lintegral_congr fun p ↦ ?_
    simp only [Kernel.prodMkRight_apply, fB, fPair, fd]
    rfl
  have hcond_d : condDistrib Prod.fst fd P =ᵐ[P.map fd] postK :=
    condDistrib_ae_eq_of_measure_eq_compProd hfd.aemeasurable measurable_fst.aemeasurable hdis_d
  have hcond_pair : condDistrib Prod.fst fPair P =ᵐ[P.map fPair]
      (postK.prodMkRight (EuclideanSpace ℝ (Fin 2))) :=
    condDistrib_ae_eq_of_measure_eq_compProd hfPair.aemeasurable measurable_fst.aemeasurable
      hdis_pair
  have hcond_rhs : (postK.prodMkRight (EuclideanSpace ℝ (Fin 2))) =ᵐ[P.map fPair]
      ((condDistrib Prod.fst fd P).prodMkRight (EuclideanSpace ℝ (Fin 2))) := by
    have hmap_fst : (P.map fPair).map Prod.fst = P.map fd := by
      rw [Measure.map_map measurable_fst hfPair]
      rfl
    have hpull := ae_of_ae_map measurable_fst.aemeasurable (hmap_fst.symm ▸ hcond_d)
    filter_upwards [hpull] with q hq
    simp [Kernel.prodMkRight_apply, hq]
  exact ((condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight measurable_fst measurable_snd
    hfd).mpr (hcond_pair.trans hcond_rhs)).symm

end GaussianMixJoint

end GaussianMixtureSufficiency

end Papers.arxiv_2605_18846
