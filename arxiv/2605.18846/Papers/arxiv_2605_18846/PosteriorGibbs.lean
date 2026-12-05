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

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import PaperLib.InformationTheory.KullbackLeibler.DisintegrationChainRule
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2605_18846.Defs
public import Papers.arxiv_2605_18846.VariationalCertificate

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Posterior-Gibbs Dynamics, Score-Flow Fisher Identity, and Finite-Horizon Diagnostics

Formalizes Appendix C (`app:posterior-gibbs`, lines 1606–1878) of Yusuke Hayashi,
*Lost and Found in Translation: Variational Diagnostics for Neural Codebook Channels*
(`arXiv:2605.18846v1`), under standard Lean axioms:

- Posterior joints $\Gamma_q, \Gamma_p$, reverse conditionals $r_q, r_p$, posterior-Gibbs kernels
  $\mathsf{K}_q, \mathsf{K}_p$, stationarity, and reverse KL chain rule (`app:posterior-joints`).
- One-step lifted-kernel DPI and $H$-linear finite-horizon path KL (`thm:attractor-codebook`).
- Path-space endpoint disagreement audit and $\bar p$-init remark (`cor:attractor-gap-bound`).
- Score-flow Dirac degeneracy and Gaussian-smoothed Fisher identity (`app:fisher-score-flow`).
- Basin-local Banach fixed-point stability (`prop:banach-attractor`).
- Lagged inter-symbol interference and cross-model bounds (`app:finite-horizon-cross`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_18846

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

/-! ### Appendix C.2: Posterior Joints, Reverse Conditionals, and Gibbs Kernels -/

section PosteriorJointsAndGibbs

variable {𝓧 𝓩 𝓚 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓚]

/-- Joint encoder distribution $\Gamma_q = p_{\mathrm{data}} \otimes_m q_\phi$
(`app:posterior-joints`). -/
noncomputable def jointEncoderMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Measure (𝓧 × 𝓩) :=
  sys.pData ⊗ₘ sys.qEnc
theorem jointEncoderMeasure_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    jointEncoderMeasure sys = sys.pData ⊗ₘ sys.qEnc := by rfl

/-- Joint model distribution $\Gamma_p = p_{\mathrm{data}} \otimes_m p_\theta$
(`app:posterior-joints`). -/
noncomputable def jointModelMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Measure (𝓧 × 𝓩) :=
  sys.pData ⊗ₘ sys.pPost
theorem jointModelMeasure_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    jointModelMeasure sys = sys.pData ⊗ₘ sys.pPost := by rfl

/-- The joint encoder measure is a probability measure. -/
lemma isProbabilityMeasure_jointEncoderMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    IsProbabilityMeasure (jointEncoderMeasure sys) := by
  have := sys.pData_prob; have := sys.qEnc_markov; rw [jointEncoderMeasure_def]; infer_instance

/-- The joint model measure is a probability measure. -/
lemma isProbabilityMeasure_jointModelMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    IsProbabilityMeasure (jointModelMeasure sys) := by
  have := sys.pData_prob; have := sys.pPost_markov; rw [jointModelMeasure_def]; infer_instance

@[simp] lemma fst_jointEncoderMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    (jointEncoderMeasure sys).fst = sys.pData := by
  have := sys.pData_prob; have := sys.qEnc_markov
  rw [jointEncoderMeasure_def, Measure.fst_compProd]

@[simp] lemma snd_jointEncoderMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    (jointEncoderMeasure sys).snd = aggEncoder sys := by
  have := sys.pData_prob; have := sys.qEnc_markov
  rw [jointEncoderMeasure_def, Measure.snd_compProd, aggEncoder_def]

@[simp] lemma fst_jointModelMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    (jointModelMeasure sys).fst = sys.pData := by
  have := sys.pData_prob; have := sys.pPost_markov
  rw [jointModelMeasure_def, Measure.fst_compProd]

@[simp] lemma snd_jointModelMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    (jointModelMeasure sys).snd = aggModelPosterior sys := by
  have := sys.pData_prob; have := sys.pPost_markov
  rw [jointModelMeasure_def, Measure.snd_compProd, aggModelPosterior_def]

/-- Joint relative entropy equals average variational gap:
$D_{\mathrm{KL}}(\Gamma_q \Vert \Gamma_p) = \bar\Delta$ (`eq:joint-kl-reverse-chain`). -/
theorem klDiv_jointEncoderMeasure_jointModelMeasure
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓩] (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    klDiv (jointEncoderMeasure sys) (jointModelMeasure sys) =
      avgVariationalGap sys.pData sys.qEnc sys.pPost := by
  have := sys.pData_prob; have := sys.qEnc_markov; have := sys.pPost_markov
  rw [jointEncoderMeasure_def, jointModelMeasure_def, TauCeti.klDiv_compProd_right,
    avgVariationalGap_def]
  simp_rw [variationalGap_def]

section ReverseAndGibbs

variable [StandardBorelSpace 𝓧] [Nonempty 𝓧]

/-- Reverse encoder conditional kernel $r_q(dx \mid z)$ disintegrating $\Gamma_q$ along $z$. -/
noncomputable def reverseEncoderKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Kernel 𝓩 𝓧 :=
  have := isProbabilityMeasure_jointEncoderMeasure sys
  ((jointEncoderMeasure sys).map Prod.swap).condKernel
theorem reverseEncoderKernel_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    [IsFiniteMeasure ((jointEncoderMeasure sys).map Prod.swap)] :
    reverseEncoderKernel sys = ((jointEncoderMeasure sys).map Prod.swap).condKernel := by rfl

/-- Reverse model conditional kernel $r_p(dx \mid z)$ disintegrating $\Gamma_p$ along $z$. -/
noncomputable def reverseModelKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Kernel 𝓩 𝓧 :=
  have := isProbabilityMeasure_jointModelMeasure sys
  ((jointModelMeasure sys).map Prod.swap).condKernel
theorem reverseModelKernel_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    [IsFiniteMeasure ((jointModelMeasure sys).map Prod.swap)] :
    reverseModelKernel sys = ((jointModelMeasure sys).map Prod.swap).condKernel := by rfl

/-- The reverse encoder conditional kernel is a Markov kernel. -/
lemma isMarkovKernel_reverseEncoderKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    IsMarkovKernel (reverseEncoderKernel sys) := by
  have := isProbabilityMeasure_jointEncoderMeasure sys
  rw [reverseEncoderKernel_def]; infer_instance

/-- The reverse model conditional kernel is a Markov kernel. -/
lemma isMarkovKernel_reverseModelKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    IsMarkovKernel (reverseModelKernel sys) := by
  have := isProbabilityMeasure_jointModelMeasure sys; rw [reverseModelKernel_def]; infer_instance

private lemma comp_swap_condKernel_snd (Γ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure Γ] :
    (Γ.map Prod.swap).condKernel ∘ₘ Γ.snd = Γ.fst := by
  have h := congrArg Measure.snd
    ((Γ.map Prod.swap).disintegrate (Γ.map Prod.swap).condKernel)
  simpa [Measure.snd_compProd, Measure.fst_map_swap, Measure.snd_map_swap] using h

/-- Reconstructing $p_{\mathrm{data}}$ via $r_q \circ_m \bar q = p_{\mathrm{data}}$. -/
theorem comp_reverseEncoderKernel_aggEncoder (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    reverseEncoderKernel sys ∘ₘ aggEncoder sys = sys.pData := by
  have := isProbabilityMeasure_jointEncoderMeasure sys
  rw [reverseEncoderKernel_def, ← snd_jointEncoderMeasure, comp_swap_condKernel_snd,
    fst_jointEncoderMeasure]

/-- Reconstructing $p_{\mathrm{data}}$ via $r_p \circ_m \bar p = p_{\mathrm{data}}$. -/
theorem comp_reverseModelKernel_aggModelPosterior (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    reverseModelKernel sys ∘ₘ aggModelPosterior sys = sys.pData := by
  have := isProbabilityMeasure_jointModelMeasure sys
  rw [reverseModelKernel_def, ← snd_jointModelMeasure, comp_swap_condKernel_snd,
    fst_jointModelMeasure]

/-- Encoder posterior-Gibbs kernel $\mathsf{K}_q = q_\phi \circ_k r_q$
(`eq:posterior-gibbs-kernels`). -/
noncomputable def encoderGibbsKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Kernel 𝓩 𝓩 :=
  sys.qEnc ∘ₖ reverseEncoderKernel sys
theorem encoderGibbsKernel_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    encoderGibbsKernel sys = sys.qEnc ∘ₖ reverseEncoderKernel sys := by rfl
@[simp] theorem encoderGibbsKernel_apply (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (z : 𝓩) :
    encoderGibbsKernel sys z = sys.qEnc ∘ₘ reverseEncoderKernel sys z :=
  Kernel.comp_apply sys.qEnc (reverseEncoderKernel sys) z

/-- Model posterior-Gibbs kernel $\mathsf{K}_p = p_\theta \circ_k r_p$
(`eq:posterior-gibbs-kernels`). -/
noncomputable def modelGibbsKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Kernel 𝓩 𝓩 :=
  sys.pPost ∘ₖ reverseModelKernel sys
theorem modelGibbsKernel_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    modelGibbsKernel sys = sys.pPost ∘ₖ reverseModelKernel sys := by rfl
@[simp] theorem modelGibbsKernel_apply (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (z : 𝓩) :
    modelGibbsKernel sys z = sys.pPost ∘ₘ reverseModelKernel sys z :=
  Kernel.comp_apply sys.pPost (reverseModelKernel sys) z

/-- The encoder posterior-Gibbs kernel is a Markov kernel. -/
lemma isMarkovKernel_encoderGibbsKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    IsMarkovKernel (encoderGibbsKernel sys) := by
  have := sys.qEnc_markov; have := isMarkovKernel_reverseEncoderKernel sys
  rw [encoderGibbsKernel_def]; infer_instance

/-- The model posterior-Gibbs kernel is a Markov kernel. -/
lemma isMarkovKernel_modelGibbsKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    IsMarkovKernel (modelGibbsKernel sys) := by
  have := sys.pPost_markov; have := isMarkovKernel_reverseModelKernel sys
  rw [modelGibbsKernel_def]; infer_instance

/-- Stationarity of $\bar q$ under $\mathsf{K}_q$ (`app:finite-horizon`, L1752–1753). -/
theorem invariant_encoderGibbsKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    (encoderGibbsKernel sys).Invariant (aggEncoder sys) := by
  have := sys.pData_prob; have := sys.qEnc_markov; have := isMarkovKernel_reverseEncoderKernel sys
  change encoderGibbsKernel sys ∘ₘ aggEncoder sys = aggEncoder sys
  rw [encoderGibbsKernel_def, ← Measure.comp_assoc, comp_reverseEncoderKernel_aggEncoder,
    aggEncoder_def]

/-- Stationarity of $\bar p$ under $\mathsf{K}_p$. -/
theorem invariant_modelGibbsKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    (modelGibbsKernel sys).Invariant (aggModelPosterior sys) := by
  have := sys.pData_prob; have := sys.pPost_markov; have := isMarkovKernel_reverseModelKernel sys
  change modelGibbsKernel sys ∘ₘ aggModelPosterior sys = aggModelPosterior sys
  rw [modelGibbsKernel_def, ← Measure.comp_assoc, comp_reverseModelKernel_aggModelPosterior,
    aggModelPosterior_def]

section ReverseKLChainRule

variable [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓩]

/-- **Reverse KL chain rule** (`eq:joint-kl-reverse-chain`):
$\bar\Delta = D_{\mathrm{KL}}(\bar q \Vert \bar p) +
\mathbb{E}_{\bar q}[D_{\mathrm{KL}}(r_q(\cdot \mid z) \Vert r_p(\cdot \mid z))]$. -/
theorem avgVariationalGap_eq_klDiv_agg_add_lintegral_reverse (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    avgVariationalGap sys.pData sys.qEnc sys.pPost =
      klDiv (aggEncoder sys) (aggModelPosterior sys) +
        ∫⁻ z, klDiv (reverseEncoderKernel sys z) (reverseModelKernel sys z)
          ∂(aggEncoder sys) := by
  have := sys.pData_prob; have := sys.qEnc_markov; have := sys.pPost_markov
  have := isProbabilityMeasure_jointEncoderMeasure sys
  have := isProbabilityMeasure_jointModelMeasure sys
  rw [avgVariationalGap_def]
  simpa only [variationalGap_def, aggEncoder_def, aggModelPosterior_def, reverseEncoderKernel_def,
    reverseModelKernel_def, jointEncoderMeasure_def, jointModelMeasure_def] using
    lintegral_klDiv_eq_klDiv_comp_add_lintegral sys.pData sys.qEnc sys.pPost

/-- Real-valued reverse conditional divergence under finite variational gap. -/
theorem toReal_lintegral_klDiv_reverse_eq_sub (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    (∫⁻ z, klDiv (reverseEncoderKernel sys z) (reverseModelKernel sys z)
        ∂(aggEncoder sys)).toReal =
      avgVariationalGapReal sys.pData sys.qEnc sys.pPost -
        (klDiv (aggEncoder sys) (aggModelPosterior sys)).toReal := by
  have hc := avgVariationalGap_eq_klDiv_agg_add_lintegral_reverse sys
  have hr := congrArg ENNReal.toReal hc
  rw [← avgVariationalGapReal_def,
    ENNReal.toReal_add (ne_top_of_le_ne_top hfin (hc ▸ le_self_add))
      (ne_top_of_le_ne_top hfin (hc ▸ le_add_self))] at hr
  linarith

end ReverseKLChainRule
end ReverseAndGibbs
end PosteriorJointsAndGibbs

/-! ### Theorem `thm:attractor-codebook`: One-Step and Finite-Horizon Kernel Bounds -/

section AttractorCodebook

variable {𝓧 𝓩 𝓚 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓚]
  [StandardBorelSpace 𝓧] [Nonempty 𝓧]

/-- Lifted one-step encoder kernel $L_q(z, dx, dz') = r_q(dx \mid z)\, q_\phi(dz' \mid x)$. -/
noncomputable def liftedEncoderKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Kernel 𝓩 (𝓧 × 𝓩) :=
  reverseEncoderKernel sys ⊗ₖ Kernel.prodMkLeft 𝓩 sys.qEnc
theorem liftedEncoderKernel_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    liftedEncoderKernel sys = reverseEncoderKernel sys ⊗ₖ Kernel.prodMkLeft 𝓩 sys.qEnc := by rfl

/-- Lifted one-step model kernel $L_p(z, dx, dz') = r_p(dx \mid z)\, p_\theta(dz' \mid x)$. -/
noncomputable def liftedModelKernel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Kernel 𝓩 (𝓧 × 𝓩) :=
  reverseModelKernel sys ⊗ₖ Kernel.prodMkLeft 𝓩 sys.pPost
theorem liftedModelKernel_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    liftedModelKernel sys = reverseModelKernel sys ⊗ₖ Kernel.prodMkLeft 𝓩 sys.pPost := by rfl

omit [StandardBorelSpace 𝓧] [Nonempty 𝓧] in
private lemma sectR_prodMkLeft {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel β γ) (a : α) :
    Kernel.sectR (Kernel.prodMkLeft α κ) a = κ := by
  ext b s hs; rw [Kernel.sectR_apply, Kernel.prodMkLeft_apply]

@[simp] theorem liftedEncoderKernel_apply (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (z : 𝓩) :
    liftedEncoderKernel sys z = (reverseEncoderKernel sys z) ⊗ₘ sys.qEnc := by
  have := sys.qEnc_markov; have := isMarkovKernel_reverseEncoderKernel sys
  rw [liftedEncoderKernel_def, Kernel.compProd_apply_eq_compProd_sectR, sectR_prodMkLeft]

@[simp] theorem liftedModelKernel_apply (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (z : 𝓩) :
    liftedModelKernel sys z = (reverseModelKernel sys z) ⊗ₘ sys.pPost := by
  have := sys.pPost_markov; have := isMarkovKernel_reverseModelKernel sys
  rw [liftedModelKernel_def, Kernel.compProd_apply_eq_compProd_sectR, sectR_prodMkLeft]

/-- Pointwise data processing from $L_q(z, \cdot)$ to its $z'$-marginal $\mathsf{K}_q(z, \cdot)$
(`eq:dp-kernel`). -/
theorem klDiv_encoderGibbsKernel_le_lifted (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (z : 𝓩) :
    klDiv (encoderGibbsKernel sys z) (modelGibbsKernel sys z) ≤
      klDiv (liftedEncoderKernel sys z) (liftedModelKernel sys z) := by
  have := sys.qEnc_markov; have := sys.pPost_markov
  have := isMarkovKernel_reverseEncoderKernel sys; have := isMarkovKernel_reverseModelKernel sys
  rw [← show (liftedEncoderKernel sys z).map Prod.snd = encoderGibbsKernel sys z from by
      rw [liftedEncoderKernel_apply, ← Measure.snd, Measure.snd_compProd,
        encoderGibbsKernel_apply],
    ← show (liftedModelKernel sys z).map Prod.snd = modelGibbsKernel sys z from by
      rw [liftedModelKernel_apply, ← Measure.snd, Measure.snd_compProd, modelGibbsKernel_apply],
    liftedEncoderKernel_apply, liftedModelKernel_apply]
  exact klDiv_map_le _ _ measurable_snd

section OneStepAndPathBounds

variable [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓩]

/-- Pointwise KL chain rule on lifted kernels (`app:one-step-kernel`). -/
theorem klDiv_liftedEncoderKernel_eq (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (z : 𝓩) :
    klDiv (liftedEncoderKernel sys z) (liftedModelKernel sys z) =
      klDiv (reverseEncoderKernel sys z) (reverseModelKernel sys z) +
        ∫⁻ x, klDiv (sys.qEnc x) (sys.pPost x) ∂(reverseEncoderKernel sys z) := by
  have := sys.qEnc_markov; have := sys.pPost_markov
  have := isMarkovKernel_reverseEncoderKernel sys; have := isMarkovKernel_reverseModelKernel sys
  rw [liftedEncoderKernel_apply, liftedModelKernel_apply, TauCeti.klDiv_compProd_eq_add_lintegral]

/-- Averaged lifted-kernel divergence identity (`eq:lifted-kl-average`). -/
theorem lintegral_klDiv_lifted_eq (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    ∫⁻ z, klDiv (liftedEncoderKernel sys z) (liftedModelKernel sys z) ∂(aggEncoder sys) =
      (∫⁻ z, klDiv (reverseEncoderKernel sys z) (reverseModelKernel sys z) ∂(aggEncoder sys)) +
        avgVariationalGap sys.pData sys.qEnc sys.pPost := by
  have := sys.qEnc_markov; have := sys.pPost_markov
  have := isMarkovKernel_reverseEncoderKernel sys; have := isMarkovKernel_reverseModelKernel sys
  simp_rw [klDiv_liftedEncoderKernel_eq]
  rw [lintegral_add_left (Kernel.measurable_klDiv _ _)]; congr 1
  rw [← Measure.lintegral_bind (Kernel.aemeasurable _)
    (Kernel.measurable_klDiv sys.qEnc sys.pPost).aemeasurable]
  change ∫⁻ x, klDiv (sys.qEnc x) (sys.pPost x) ∂(reverseEncoderKernel sys ∘ₘ aggEncoder sys) = _
  rw [comp_reverseEncoderKernel_aggEncoder, avgVariationalGap_def]; simp_rw [variationalGap_def]

/-- **Theorem `thm:attractor-codebook` (i)** (`eq:gibbs-one-step-bound`, `ℝ≥0∞` form):
$\mathbb{E}_{\bar q}[D_{\mathrm{KL}}(\mathsf{K}_q \Vert \mathsf{K}_p)] +
D_{\mathrm{KL}}(\bar q \Vert \bar p) \le 2 \bar\Delta$. -/
theorem lintegral_klDiv_gibbs_add_klDiv_agg_le (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    ∫⁻ z, klDiv (encoderGibbsKernel sys z) (modelGibbsKernel sys z) ∂(aggEncoder sys) +
        klDiv (aggEncoder sys) (aggModelPosterior sys) ≤
      2 * avgVariationalGap sys.pData sys.qEnc sys.pPost := by
  refine (add_le_add (lintegral_mono (μ := aggEncoder sys)
    fun z ↦ klDiv_encoderGibbsKernel_le_lifted sys z) le_rfl).trans ?_
  rw [lintegral_klDiv_lifted_eq, add_right_comm,
    add_comm (∫⁻ z, klDiv (reverseEncoderKernel sys z) (reverseModelKernel sys z)
      ∂(aggEncoder sys)) (klDiv (aggEncoder sys) (aggModelPosterior sys)),
    ← avgVariationalGap_eq_klDiv_agg_add_lintegral_reverse, ← two_mul]

/-- **Theorem `thm:attractor-codebook` (i)** (`eq:gibbs-one-step-bound`, `ℝ` subtraction form). -/
theorem toReal_lintegral_klDiv_gibbs_le (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    (∫⁻ z, klDiv (encoderGibbsKernel sys z) (modelGibbsKernel sys z)
        ∂(aggEncoder sys)).toReal ≤
      2 * avgVariationalGapReal sys.pData sys.qEnc sys.pPost -
        (klDiv (aggEncoder sys) (aggModelPosterior sys)).toReal := by
  have hle := lintegral_klDiv_gibbs_add_klDiv_agg_le sys
  have h2fin : 2 * avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin
  have hreal := ENNReal.toReal_mono h2fin hle
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top h2fin (le_self_add.trans hle))
      (ne_top_of_le_ne_top h2fin (le_add_self.trans hle)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← avgVariationalGapReal_def] at hreal
  linarith

end OneStepAndPathBounds

/-- $H$-step encoder posterior-Gibbs path measure $P_q^H$ initialized at $\bar q$. -/
noncomputable def encoderPathMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    Measure (Fin (H + 1) → 𝓩) := markovPathMeasure (aggEncoder sys) (encoderGibbsKernel sys) H
theorem encoderPathMeasure_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    encoderPathMeasure sys H =
      markovPathMeasure (aggEncoder sys) (encoderGibbsKernel sys) H := by rfl

/-- $H$-step model posterior-Gibbs path measure $P_p^H$ initialized at the common law $\bar q$. -/
noncomputable def modelPathMeasureFromEncoder (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    Measure (Fin (H + 1) → 𝓩) := markovPathMeasure (aggEncoder sys) (modelGibbsKernel sys) H
theorem modelPathMeasureFromEncoder_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    modelPathMeasureFromEncoder sys H =
      markovPathMeasure (aggEncoder sys) (modelGibbsKernel sys) H := by rfl

/-- $H$-step model posterior-Gibbs path measure initialized at $\bar p$
(`cor:attractor-gap-bound` remark). -/
noncomputable def modelPathMeasureFromModel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    Measure (Fin (H + 1) → 𝓩) :=
  markovPathMeasure (aggModelPosterior sys) (modelGibbsKernel sys) H
theorem modelPathMeasureFromModel_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    modelPathMeasureFromModel sys H =
      markovPathMeasure (aggModelPosterior sys) (modelGibbsKernel sys) H := by rfl

/-- The $H$-step encoder path measure is a probability measure. -/
lemma isProbabilityMeasure_encoderPathMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    IsProbabilityMeasure (encoderPathMeasure sys H) := by
  have := isProbabilityMeasure_aggEncoder sys; have := isMarkovKernel_encoderGibbsKernel sys
  rw [encoderPathMeasure_def]; infer_instance

/-- The $H$-step model path measure initialized at $\bar q$ is a probability measure. -/
lemma isProbabilityMeasure_modelPathMeasureFromEncoder (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (H : ℕ) : IsProbabilityMeasure (modelPathMeasureFromEncoder sys H) := by
  have := isProbabilityMeasure_aggEncoder sys; have := isMarkovKernel_modelGibbsKernel sys
  rw [modelPathMeasureFromEncoder_def]; infer_instance

/-- The $H$-step model path measure initialized at $\bar p$ is a probability measure. -/
lemma isProbabilityMeasure_modelPathMeasureFromModel (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (H : ℕ) : IsProbabilityMeasure (modelPathMeasureFromModel sys H) := by
  have := isProbabilityMeasure_aggModelPosterior sys; have := isMarkovKernel_modelGibbsKernel sys
  rw [modelPathMeasureFromModel_def]; infer_instance

/-- Every coordinate marginal of `encoderPathMeasure sys H` equals $\bar q$. -/
theorem map_eval_encoderPathMeasure (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) (t : Fin (H + 1)) :
    (encoderPathMeasure sys H).map (fun p ↦ p t) = aggEncoder sys := by
  have := isProbabilityMeasure_aggEncoder sys; have := isMarkovKernel_encoderGibbsKernel sys
  rw [encoderPathMeasure_def]
  exact map_eval_markovPathMeasure_of_invariant (invariant_encoderGibbsKernel sys) H t

/-- Every coordinate marginal of `modelPathMeasureFromModel sys H` equals $\bar p$. -/
theorem map_eval_modelPathMeasureFromModel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ)
    (t : Fin (H + 1)) :
    (modelPathMeasureFromModel sys H).map (fun p ↦ p t) = aggModelPosterior sys := by
  have := isProbabilityMeasure_aggModelPosterior sys; have := isMarkovKernel_modelGibbsKernel sys
  rw [modelPathMeasureFromModel_def]
  exact map_eval_markovPathMeasure_of_invariant (invariant_modelGibbsKernel sys) H t

section FiniteHorizonBounds

variable [MeasurableSpace.CountablyGenerated 𝓩]

/-- Path-space KL chain rule from common initial law $\bar q$ (`app:finite-horizon`). -/
theorem klDiv_encoderPathMeasure_modelPathMeasureFromEncoder_eq
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    klDiv (encoderPathMeasure sys H) (modelPathMeasureFromEncoder sys H) =
      (H : ℝ≥0∞) *
        ∫⁻ z, klDiv (encoderGibbsKernel sys z) (modelGibbsKernel sys z) ∂(aggEncoder sys) := by
  have := isProbabilityMeasure_aggEncoder sys
  have := isMarkovKernel_encoderGibbsKernel sys; have := isMarkovKernel_modelGibbsKernel sys
  rw [encoderPathMeasure_def, modelPathMeasureFromEncoder_def]
  exact klDiv_markovPathMeasure_same_invariant (invariant_encoderGibbsKernel sys) H

/-- **Theorem `thm:attractor-codebook` (ii)** (`eq:finite-horizon-kernel-main`, `ℝ≥0∞` form):
$D_{\mathrm{KL}}(P_q^H \Vert P_p^H) + H\, D_{\mathrm{KL}}(\bar q \Vert \bar p) \le
H (2\bar\Delta)$. -/
theorem klDiv_encoderPathMeasure_add_le (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    klDiv (encoderPathMeasure sys H) (modelPathMeasureFromEncoder sys H) +
        (H : ℝ≥0∞) * klDiv (aggEncoder sys) (aggModelPosterior sys) ≤
      (H : ℝ≥0∞) * (2 * avgVariationalGap sys.pData sys.qEnc sys.pPost) := by
  rw [klDiv_encoderPathMeasure_modelPathMeasureFromEncoder_eq, ← mul_add]
  exact mul_le_mul_right (lintegral_klDiv_gibbs_add_klDiv_agg_le sys) _

/-- **Theorem `thm:attractor-codebook` (ii)** (`eq:finite-horizon-kernel-main`, `ℝ` form). -/
theorem toReal_klDiv_encoderPathMeasure_le (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    (klDiv (encoderPathMeasure sys H) (modelPathMeasureFromEncoder sys H)).toReal ≤
      (H : ℝ) * (2 * avgVariationalGapReal sys.pData sys.qEnc sys.pPost -
        (klDiv (aggEncoder sys) (aggModelPosterior sys)).toReal) := by
  rw [klDiv_encoderPathMeasure_modelPathMeasureFromEncoder_eq, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  exact mul_le_mul_of_nonneg_left (toReal_lintegral_klDiv_gibbs_le sys hfin) (Nat.cast_nonneg H)

/-- Endpoint/path statistic DPI inheritance (`thm:attractor-codebook` (ii), `ℝ≥0∞` form). -/
theorem klDiv_map_encoderPathMeasure_add_le {𝓨 : Type*} [MeasurableSpace 𝓨]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) {T : (Fin (H + 1) → 𝓩) → 𝓨} (hT : Measurable T) :
    klDiv ((encoderPathMeasure sys H).map T) ((modelPathMeasureFromEncoder sys H).map T) +
        (H : ℝ≥0∞) * klDiv (aggEncoder sys) (aggModelPosterior sys) ≤
      (H : ℝ≥0∞) * (2 * avgVariationalGap sys.pData sys.qEnc sys.pPost) := by
  have := isProbabilityMeasure_encoderPathMeasure sys H
  have := isProbabilityMeasure_modelPathMeasureFromEncoder sys H
  exact (add_le_add (klDiv_map_le _ _ hT) le_rfl).trans (klDiv_encoderPathMeasure_add_le sys H)

private lemma klDiv_encoderPathMeasure_ne_top (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    klDiv (encoderPathMeasure sys H) (modelPathMeasureFromEncoder sys H) ≠ ⊤ := by
  have h2fin : 2 * avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin
  rw [klDiv_encoderPathMeasure_modelPathMeasureFromEncoder_eq]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top H)
    (ne_top_of_le_ne_top h2fin (le_self_add.trans (lintegral_klDiv_gibbs_add_klDiv_agg_le sys)))

/-- Endpoint/path statistic DPI inheritance (`thm:attractor-codebook` (ii), `ℝ` form). -/
theorem toReal_klDiv_map_encoderPathMeasure_le {𝓨 : Type*} [MeasurableSpace 𝓨]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) {T : (Fin (H + 1) → 𝓩) → 𝓨} (hT : Measurable T)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    (klDiv ((encoderPathMeasure sys H).map T)
        ((modelPathMeasureFromEncoder sys H).map T)).toReal ≤
      (H : ℝ) * (2 * avgVariationalGapReal sys.pData sys.qEnc sys.pPost -
        (klDiv (aggEncoder sys) (aggModelPosterior sys)).toReal) := by
  have := isProbabilityMeasure_encoderPathMeasure sys H
  have := isProbabilityMeasure_modelPathMeasureFromEncoder sys H
  exact (ENNReal.toReal_mono (klDiv_encoderPathMeasure_ne_top sys H hfin)
    (klDiv_map_le _ _ hT)).trans (toReal_klDiv_encoderPathMeasure_le sys H hfin)

/-- Path-space KL when initializing $\mathsf{K}_p$ at $\bar p$ instead of $\bar q$: adds
$D_{\mathrm{KL}}(\bar q \Vert \bar p)$ (`cor:attractor-gap-bound`, `app:finite-horizon`). -/
theorem klDiv_encoderPathMeasure_modelPathMeasureFromModel_eq
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    klDiv (encoderPathMeasure sys H) (modelPathMeasureFromModel sys H) =
      klDiv (aggEncoder sys) (aggModelPosterior sys) +
        klDiv (encoderPathMeasure sys H) (modelPathMeasureFromEncoder sys H) := by
  have := isProbabilityMeasure_aggEncoder sys; have := isProbabilityMeasure_aggModelPosterior sys
  have := isMarkovKernel_encoderGibbsKernel sys; have := isMarkovKernel_modelGibbsKernel sys
  rw [encoderPathMeasure_def, modelPathMeasureFromModel_def, klDiv_markovPathMeasure_eq_sum]
  congr 1; rw [← encoderPathMeasure_def, klDiv_encoderPathMeasure_modelPathMeasureFromEncoder_eq]
  simp [(invariant_encoderGibbsKernel sys).pow_comp, Finset.sum_const, nsmul_eq_mul]

/-- `ℝ≥0∞` bound when initializing $\mathsf{K}_p$ at $\bar p$. -/
theorem klDiv_encoderPathMeasure_fromModel_add_le (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    klDiv (encoderPathMeasure sys H) (modelPathMeasureFromModel sys H) +
        (H : ℝ≥0∞) * klDiv (aggEncoder sys) (aggModelPosterior sys) ≤
      klDiv (aggEncoder sys) (aggModelPosterior sys) +
        (H : ℝ≥0∞) * (2 * avgVariationalGap sys.pData sys.qEnc sys.pPost) := by
  rw [klDiv_encoderPathMeasure_modelPathMeasureFromModel_eq, add_assoc]
  exact add_le_add le_rfl (klDiv_encoderPathMeasure_add_le sys H)

/-- `ℝ` bound when initializing $\mathsf{K}_p$ at $\bar p$ under finite variational gap. -/
theorem toReal_klDiv_encoderPathMeasure_fromModel_le (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    (klDiv (encoderPathMeasure sys H) (modelPathMeasureFromModel sys H)).toReal ≤
      (klDiv (aggEncoder sys) (aggModelPosterior sys)).toReal +
        (H : ℝ) * (2 * avgVariationalGapReal sys.pData sys.qEnc sys.pPost -
          (klDiv (aggEncoder sys) (aggModelPosterior sys)).toReal) := by
  have hagg := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)
    (le_add_self.trans (lintegral_klDiv_gibbs_add_klDiv_agg_le sys))
  rw [klDiv_encoderPathMeasure_modelPathMeasureFromModel_eq,
    ENNReal.toReal_add hagg (klDiv_encoderPathMeasure_ne_top sys H hfin)]
  exact add_le_add le_rfl (toReal_klDiv_encoderPathMeasure_le sys H hfin)

end FiniteHorizonBounds

/-! ### Corollary `cor:attractor-gap-bound`: Path-Space Codebook Disagreement Audit -/

section PathSpaceAudit

omit [StandardBorelSpace 𝓧] [Nonempty 𝓧] in
private lemma measurableSet_pathAgree [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    MeasurableSet {p : Fin (H + 1) → 𝓩 | sys.cEnc (p (Fin.last H)) = sys.cDec (p (Fin.last H))} :=
  measurableSet_eq_fun (sys.measurable_cEnc.comp (measurable_pi_apply (Fin.last H)))
    (sys.measurable_cDec.comp (measurable_pi_apply (Fin.last H)))

omit [StandardBorelSpace 𝓧] [Nonempty 𝓧] in
private lemma measurableSet_pathDisagree [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    MeasurableSet {p : Fin (H + 1) → 𝓩 | sys.cEnc (p (Fin.last H)) ≠ sys.cDec (p (Fin.last H))} :=
  (measurableSet_pathAgree sys H).compl

/-- Endpoint codebook agreement $\mathcal{A}_H$ at horizon $H$ under $P_q^H$. -/
noncomputable def pathCodebookAgreement (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) : ℝ :=
  (encoderPathMeasure sys H).real
    {p : Fin (H + 1) → 𝓩 | sys.cEnc (p (Fin.last H)) = sys.cDec (p (Fin.last H))}
theorem pathCodebookAgreement_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    pathCodebookAgreement sys H = (encoderPathMeasure sys H).real
      {p : Fin (H + 1) → 𝓩 | sys.cEnc (p (Fin.last H)) = sys.cDec (p (Fin.last H))} := by rfl

/-- Endpoint model-posterior disagreement $\bar\eta_p^{(H)}$ at horizon $H$ under $P_p^H$
initialized at $\bar q$. -/
noncomputable def pathModelDisagree (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) : ℝ :=
  (modelPathMeasureFromEncoder sys H).real
    {p : Fin (H + 1) → 𝓩 | sys.cEnc (p (Fin.last H)) ≠ sys.cDec (p (Fin.last H))}
theorem pathModelDisagree_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    pathModelDisagree sys H = (modelPathMeasureFromEncoder sys H).real
      {p : Fin (H + 1) → 𝓩 | sys.cEnc (p (Fin.last H)) ≠ sys.cDec (p (Fin.last H))} := by rfl

/-- Endpoint model-posterior disagreement rate when initializing $\mathsf{K}_p$ at $\bar p$. -/
noncomputable def pathModelDisagreeFromModel (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) : ℝ :=
  (modelPathMeasureFromModel sys H).real
    {p : Fin (H + 1) → 𝓩 | sys.cEnc (p (Fin.last H)) ≠ sys.cDec (p (Fin.last H))}
theorem pathModelDisagreeFromModel_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    pathModelDisagreeFromModel sys H = (modelPathMeasureFromModel sys H).real
      {p : Fin (H + 1) → 𝓩 | sys.cEnc (p (Fin.last H)) ≠ sys.cDec (p (Fin.last H))} := by rfl

/-- The complement of horizon-$H$ codebook agreement lies in `[0, 1]`. -/
lemma one_sub_pathCodebookAgreement_mem_Icc (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    1 - pathCodebookAgreement sys H ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_encoderPathMeasure sys H; rw [pathCodebookAgreement_def]
  exact ⟨sub_nonneg.mpr measureReal_le_one, sub_le_self 1 measureReal_nonneg⟩

/-- The horizon-$H$ model-posterior disagreement rate lies in `[0, 1]`. -/
lemma pathModelDisagree_mem_Icc (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    pathModelDisagree sys H ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_modelPathMeasureFromEncoder sys H; rw [pathModelDisagree_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- By stationarity of $\mathsf{K}_q$, $\mathcal{A}_H = \mathcal{A}$ for every horizon $H$. -/
theorem pathCodebookAgreement_eq_codebookAgreement [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    pathCodebookAgreement sys H = codebookAgreement sys := by
  have hagree := measurableSet_agreeSet sys.measurable_cEnc sys.measurable_cDec
  have hpre : (fun p : Fin (H + 1) → 𝓩 ↦ p (Fin.last H)) ⁻¹' agreeSet sys.cEnc sys.cDec =
      {p | sys.cEnc (p (Fin.last H)) = sys.cDec (p (Fin.last H))} := by ext p; simp
  rw [pathCodebookAgreement_def, ← hpre, codebookAgreement_def,
    ← map_eval_encoderPathMeasure sys H (Fin.last H), Measure.real, Measure.real,
    Measure.map_apply (measurable_pi_apply (Fin.last H)) hagree]

/-- By stationarity of $\mathsf{K}_p$, initializing at $\bar p$ preserves $\bar\eta_p$. -/
theorem pathModelDisagreeFromModel_eq_avgModelDisagree [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    pathModelDisagreeFromModel sys H = avgModelDisagree sys := by
  have hdis := measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec
  have hpre : (fun p : Fin (H + 1) → 𝓩 ↦ p (Fin.last H)) ⁻¹' disagreeSet sys.cEnc sys.cDec =
      {p | sys.cEnc (p (Fin.last H)) ≠ sys.cDec (p (Fin.last H))} := by ext p; simp
  rw [pathModelDisagreeFromModel_def, ← hpre, avgModelDisagree_eq_aggModelPosterior,
    ← map_eval_modelPathMeasureFromModel sys H (Fin.last H), Measure.real, Measure.real,
    Measure.map_apply (measurable_pi_apply (Fin.last H)) hdis]

private lemma one_sub_pathCodebookAgreement_eq [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    1 - pathCodebookAgreement sys H = (encoderPathMeasure sys H).real
      {p : Fin (H + 1) → 𝓩 | sys.cEnc (p (Fin.last H)) ≠ sys.cDec (p (Fin.last H))} := by
  have := isProbabilityMeasure_encoderPathMeasure sys H
  rw [pathCodebookAgreement_def, ← probReal_univ (μ := encoderPathMeasure sys H),
    ← measureReal_compl (measurableSet_pathAgree sys H)]
  congr 1

/-- Binary-KL contraction from path space to endpoint disagreement (`cor:attractor-gap-bound`). -/
theorem binaryKL_pathCodebookAgreement_le_klDiv [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    binaryKL ⟨1 - pathCodebookAgreement sys H, one_sub_pathCodebookAgreement_mem_Icc sys H⟩
        ⟨pathModelDisagree sys H, pathModelDisagree_mem_Icc sys H⟩ ≤
      klDiv (encoderPathMeasure sys H) (modelPathMeasureFromEncoder sys H) := by
  have := isProbabilityMeasure_encoderPathMeasure sys H
  have := isProbabilityMeasure_modelPathMeasureFromEncoder sys H
  have h := binaryKL_measureReal_le_klDiv (encoderPathMeasure sys H)
    (modelPathMeasureFromEncoder sys H) (measurableSet_pathDisagree sys H)
  convert h using 2 <;> apply Subtype.ext <;>
    simp [one_sub_pathCodebookAgreement_eq, pathModelDisagree_def]

/-- **Corollary `cor:attractor-gap-bound`** (`ℝ≥0∞` form):
$d_{\mathrm{bin}}(1 - \mathcal{A}_H \Vert \bar\eta_p^{(H)}) + H\, D_{\mathrm{KL}}(\bar q \Vert
\bar p) \le H (2\bar\Delta)$. -/
theorem binaryKL_pathCodebookAgreement_add_le [MeasurableSpace.CountablyGenerated 𝓩]
    [MeasurableSingletonClass 𝓚] [Countable 𝓚] (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    binaryKL ⟨1 - pathCodebookAgreement sys H, one_sub_pathCodebookAgreement_mem_Icc sys H⟩
        ⟨pathModelDisagree sys H, pathModelDisagree_mem_Icc sys H⟩ +
        (H : ℝ≥0∞) * klDiv (aggEncoder sys) (aggModelPosterior sys) ≤
      (H : ℝ≥0∞) * (2 * avgVariationalGap sys.pData sys.qEnc sys.pPost) :=
  (add_le_add (binaryKL_pathCodebookAgreement_le_klDiv sys H) le_rfl).trans
    (klDiv_encoderPathMeasure_add_le sys H)

/-- **Corollary `cor:attractor-gap-bound`** (`ℝ` form): under finite variational gap and
$\bar\eta_p^{(H)} \in (0, 1)$,
$d_{\mathrm{bin}}(1 - \mathcal{A}_H \Vert \bar\eta_p^{(H)}) \le H(2\bar\Delta -
D_{\mathrm{KL}}(\bar q \Vert \bar p))$. -/
theorem binaryKLDiv_pathCodebookAgreement_le [MeasurableSpace.CountablyGenerated 𝓩]
    [MeasurableSingletonClass 𝓚] [Countable 𝓚] (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤)
    (hη : pathModelDisagree sys H ∈ Set.Ioo (0 : ℝ) 1) :
    binaryKLDiv (1 - pathCodebookAgreement sys H) (pathModelDisagree sys H) ≤
      (H : ℝ) * (2 * avgVariationalGapReal sys.pData sys.qEnc sys.pPost -
        (klDiv (aggEncoder sys) (aggModelPosterior sys)).toReal) := by
  have hb := (toReal_binaryKL_eq_binaryKLDiv
    ⟨1 - pathCodebookAgreement sys H, one_sub_pathCodebookAgreement_mem_Icc sys H⟩
    (q := ⟨pathModelDisagree sys H, pathModelDisagree_mem_Icc sys H⟩) hη.1 hη.2).symm
  rw [hb]
  exact (ENNReal.toReal_mono (klDiv_encoderPathMeasure_ne_top sys H hfin)
    (binaryKL_pathCodebookAgreement_le_klDiv sys H)).trans
    (toReal_klDiv_encoderPathMeasure_le sys H hfin)

/-- Remark in `cor:attractor-gap-bound` when initializing $\mathsf{K}_p$ at $\bar p$. -/
theorem binaryKL_codebookAgreement_fromModel_add_le [MeasurableSpace.CountablyGenerated 𝓩]
    [MeasurableSingletonClass 𝓚] [Countable 𝓚] (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (H : ℕ) :
    binaryKL ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
        ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ +
        (H : ℝ≥0∞) * klDiv (aggEncoder sys) (aggModelPosterior sys) ≤
      klDiv (aggEncoder sys) (aggModelPosterior sys) +
        (H : ℝ≥0∞) * (2 * avgVariationalGap sys.pData sys.qEnc sys.pPost) := by
  have := isProbabilityMeasure_encoderPathMeasure sys H
  have := isProbabilityMeasure_modelPathMeasureFromModel sys H
  have h := binaryKL_measureReal_le_klDiv (encoderPathMeasure sys H)
    (modelPathMeasureFromModel sys H) (measurableSet_pathDisagree sys H)
  have hkl : binaryKL ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
        ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ ≤
      klDiv (encoderPathMeasure sys H) (modelPathMeasureFromModel sys H) := by
    convert h using 2 <;> apply Subtype.ext <;>
      simp [← pathCodebookAgreement_eq_codebookAgreement sys H, one_sub_pathCodebookAgreement_eq,
        ← pathModelDisagreeFromModel_eq_avgModelDisagree sys H, pathModelDisagreeFromModel_def]
  exact (add_le_add hkl le_rfl).trans (klDiv_encoderPathMeasure_fromModel_add_le sys H)

end PathSpaceAudit
end AttractorCodebook

/-! ### Appendix C.5: Fisher-Level Identity for Conditional Score Flows -/

section FisherScoreFlow

/-- Gaussian-smoothed conditional score-flow kernel
$\mathsf{K}_{\bullet,\sigma}^{(x)}(z, \cdot) = \mathcal{N}(z + \eta S(x, z), \sigma^2 I)$
(`app:fisher-score-flow`). -/
noncomputable def scoreFlowKernel {𝓧 : Type*} {d : ℕ} (η : ℝ) (σSq : ℝ≥0)
    (S : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (z : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (z i + η * S x z i) σSq
theorem scoreFlowKernel_def {𝓧 : Type*} {d : ℕ} (η : ℝ) (σSq : ℝ≥0)
    (S : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (z : Fin d → ℝ) :
    scoreFlowKernel η σSq S x z =
      Measure.pi fun i ↦ gaussianReal (z i + η * S x z i) σSq := by rfl

/-- Per-example Fisher score-flow mismatch
$\mathcal{I}(x) = \mathbb{E}_{z \sim q_\phi(\cdot \mid x)}[\|S_q(x, z) - S_p(x, z)\|_2^2]$. -/
noncomputable def fisherFlowMismatch {𝓧 : Type*} {d : ℕ} [MeasurableSpace 𝓧]
    (qEnc : Kernel 𝓧 (Fin d → ℝ)) (Sq Sp : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) : ℝ :=
  ∫ z, ∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2 ∂(qEnc x)
theorem fisherFlowMismatch_def {𝓧 : Type*} {d : ℕ} [MeasurableSpace 𝓧]
    (qEnc : Kernel 𝓧 (Fin d → ℝ)) (Sq Sp : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) :
    fisherFlowMismatch qEnc Sq Sp x =
      ∫ z, ∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2 ∂(qEnc x) := by rfl

private lemma pi_dirac_eq_dirac {d : ℕ} (m : Fin d → ℝ) :
    (Measure.pi fun i ↦ Measure.dirac (m i)) = Measure.dirac m := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' m (MeasurableSet.univ_pi hs)]
  by_cases hm : m ∈ Set.univ.pi s
  · simp [Measure.dirac_apply' _ (hs _), fun i ↦ hm i trivial]
  · simp only [Set.mem_univ_pi, not_forall] at hm
    obtain ⟨i₀, hi₀⟩ := hm
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [Measure.dirac_apply' _ (hs i₀)]; simp [hi₀]),
      Set.indicator_of_notMem (by simpa [Set.mem_univ_pi] using ⟨i₀, hi₀⟩)]

/-- Deterministic ($\sigma^2 = 0$) score-flow kernel reduces to a Dirac point mass
(`app:fisher-score-flow`, L1774–1776). -/
theorem scoreFlowKernel_zero {𝓧 : Type*} {d : ℕ} (η : ℝ)
    (S : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (z : Fin d → ℝ) :
    scoreFlowKernel η 0 S x z = Measure.dirac fun i ↦ z i + η * S x z i := by
  simp only [scoreFlowKernel_def, gaussianReal_zero_var]; exact pi_dirac_eq_dirac _

/-- Between deterministic ($\sigma^2 = 0$) score-flow updates, KL is `0` on agreement and `⊤`
otherwise (`app:fisher-score-flow`, L1774–1776). -/
theorem klDiv_scoreFlowKernel_zero {𝓧 : Type*} {d : ℕ} (η : ℝ)
    (Sq Sp : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (z : Fin d → ℝ) :
    klDiv (scoreFlowKernel η 0 Sq x z) (scoreFlowKernel η 0 Sp x z) =
      if (fun i ↦ z i + η * Sq x z i) = (fun i ↦ z i + η * Sp x z i) then 0 else ⊤ := by
  rw [scoreFlowKernel_zero, scoreFlowKernel_zero]
  split_ifs with h
  · rw [h, klDiv_self]
  · refine klDiv_of_not_ac fun hac ↦ ?_
    have h0 : (Measure.dirac fun i ↦ z i + η * Sp x z i) {fun i ↦ z i + η * Sq x z i} = 0 := by
      simp [h]
    simpa using hac h0

/-- Pointwise Gaussian-smoothed score-flow KL identity (`ℝ` form, `app:fisher-score-flow`). -/
theorem toReal_klDiv_scoreFlowKernel_eq {𝓧 : Type*} {d : ℕ} (η : ℝ) {σSq : ℝ≥0} (hσ : σSq ≠ 0)
    (Sq Sp : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (z : Fin d → ℝ) :
    (klDiv (scoreFlowKernel η σSq Sq x z) (scoreFlowKernel η σSq Sp x z)).toReal =
      η ^ 2 / (2 * (σSq : ℝ)) * ∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2 := by
  have hσ' : (σSq : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hσ
  rw [scoreFlowKernel_def, scoreFlowKernel_def,
    toReal_klDiv_pi_gaussianReal _ _ (fun _ ↦ hσ) (fun _ ↦ hσ)]
  have hterm : ∀ i : Fin d, Real.log ((σSq : ℝ) / σSq) +
      ((σSq : ℝ) + ((z i + η * Sq x z i) - (z i + η * Sp x z i)) ^ 2) / σSq - 1 =
      η ^ 2 * (Sq x z i - Sp x z i) ^ 2 / σSq := fun i ↦ by
    rw [div_self hσ', Real.log_one, zero_add]; field_simp [hσ']; ring
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]; ring

/-- Pointwise Gaussian-smoothed score-flow KL identity (`ℝ≥0∞` form, `app:fisher-score-flow`). -/
theorem klDiv_scoreFlowKernel_eq {𝓧 : Type*} {d : ℕ} (η : ℝ) {σSq : ℝ≥0} (hσ : σSq ≠ 0)
    (Sq Sp : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (z : Fin d → ℝ) :
    klDiv (scoreFlowKernel η σSq Sq x z) (scoreFlowKernel η σSq Sp x z) =
      ENNReal.ofReal (η ^ 2 / (2 * (σSq : ℝ)) * ∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2) := by
  have hne : klDiv (scoreFlowKernel η σSq Sq x z) (scoreFlowKernel η σSq Sp x z) ≠ ⊤ := by
    rw [scoreFlowKernel_def, scoreFlowKernel_def]
    exact klDiv_pi_gaussianReal_ne_top _ _ (fun _ ↦ hσ) (fun _ ↦ hσ)
  rw [← ENNReal.ofReal_toReal hne, toReal_klDiv_scoreFlowKernel_eq η hσ]

/-- **Fisher-level identity for conditional score flows** (`app:fisher-score-flow`, L1781–1786):
for any kernel `qEnc` under measurability and integrability,
$\mathbb{E}_{q_\phi(z \mid x)}[D_{\mathrm{KL}}(\mathsf{K}_{q,\sigma}^{(x)}(z) \Vert
\mathsf{K}_{p,\sigma}^{(x)}(z))] = \frac{\eta^2}{2\sigma^2} \mathcal{I}(x)$. -/
theorem integral_toReal_klDiv_scoreFlowKernel_eq {𝓧 : Type*} {d : ℕ} [MeasurableSpace 𝓧]
    (qEnc : Kernel 𝓧 (Fin d → ℝ)) (η : ℝ) {σSq : ℝ≥0} (hσ : σSq ≠ 0)
    (Sq Sp : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧)
    (hSq : Measurable (Sq x)) (hSp : Measurable (Sp x))
    (hint : Integrable (fun z ↦ ∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2) (qEnc x)) :
    ∫ z, (klDiv (scoreFlowKernel η σSq Sq x z) (scoreFlowKernel η σSq Sp x z)).toReal ∂(qEnc x) =
      η ^ 2 / (2 * (σSq : ℝ)) * fisherFlowMismatch qEnc Sq Sp x := by
  have hmeas_sum : Measurable (fun z ↦ ∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp hSq).sub ((measurable_pi_apply i).comp hSp)).pow_const 2
  have hmeas_kl : Measurable (fun z ↦
      (klDiv (scoreFlowKernel η σSq Sq x z) (scoreFlowKernel η σSq Sp x z)).toReal) := by
    simp_rw [toReal_klDiv_scoreFlowKernel_eq η hσ]
    exact hmeas_sum.const_mul _
  have hkl_int : Integrable (fun z ↦
      (klDiv (scoreFlowKernel η σSq Sq x z) (scoreFlowKernel η σSq Sp x z)).toReal) (qEnc x) :=
    (hint.const_mul (η ^ 2 / (2 * (σSq : ℝ)))).mono' hmeas_kl.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [toReal_klDiv_scoreFlowKernel_eq η hσ, Real.norm_of_nonneg
          (mul_nonneg (div_nonneg (sq_nonneg η) (by positivity))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))])
  have hnn_sum : ∀ z, 0 ≤ ∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2 :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hof : ENNReal.ofReal (∫ z, (klDiv (scoreFlowKernel η σSq Sq x z)
      (scoreFlowKernel η σSq Sp x z)).toReal ∂(qEnc x)) =
      ENNReal.ofReal (η ^ 2 / (2 * (σSq : ℝ)) * fisherFlowMismatch qEnc Sq Sp x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hkl_int
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    have hne : ∀ z, klDiv (scoreFlowKernel η σSq Sq x z) (scoreFlowKernel η σSq Sp x z) ≠ ⊤ :=
      fun z ↦ by
        rw [scoreFlowKernel_def, scoreFlowKernel_def]
        exact klDiv_pi_gaussianReal_ne_top _ _ (fun _ ↦ hσ) (fun _ ↦ hσ)
    simp_rw [ENNReal.ofReal_toReal (hne _), klDiv_scoreFlowKernel_eq η hσ,
      ENNReal.ofReal_mul (div_nonneg (sq_nonneg η) (mul_nonneg zero_le_two σSq.coe_nonneg))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn_sum),
      fisherFlowMismatch_def]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
    (mul_nonneg (div_nonneg (sq_nonneg η) (mul_nonneg zero_le_two σSq.coe_nonneg))
      (integral_nonneg fun _ ↦ hnn_sum _))).mp hof

/-- `ℝ≥0∞` expectation version of the Fisher-level identity under integrable score mismatch. -/
theorem lintegral_klDiv_scoreFlowKernel_eq {𝓧 : Type*} {d : ℕ} [MeasurableSpace 𝓧]
    (qEnc : Kernel 𝓧 (Fin d → ℝ)) (η : ℝ) {σSq : ℝ≥0} (hσ : σSq ≠ 0)
    (Sq Sp : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧)
    (hint : Integrable (fun z ↦ ∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2) (qEnc x)) :
    ∫⁻ z, klDiv (scoreFlowKernel η σSq Sq x z) (scoreFlowKernel η σSq Sp x z) ∂(qEnc x) =
      ENNReal.ofReal (η ^ 2 / (2 * (σSq : ℝ)) * fisherFlowMismatch qEnc Sq Sp x) := by
  have hnn : ∀ z, 0 ≤ η ^ 2 / (2 * (σSq : ℝ)) * ∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2 :=
    fun _ ↦ mul_nonneg (div_nonneg (sq_nonneg η) (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp_rw [klDiv_scoreFlowKernel_eq η hσ]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (Filter.Eventually.of_forall hnn),
    integral_const_mul, fisherFlowMismatch_def]

/-- Unconditional `ℝ≥0∞` expectation version of the Fisher-level identity (covering the
`∞ = c * ∞` regime without an integrability hypothesis). -/
theorem lintegral_klDiv_scoreFlowKernel_eq_ennreal {𝓧 : Type*} {d : ℕ} [MeasurableSpace 𝓧]
    (qEnc : Kernel 𝓧 (Fin d → ℝ)) (η : ℝ) {σSq : ℝ≥0} (hσ : σSq ≠ 0)
    (Sq Sp : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) :
    ∫⁻ z, klDiv (scoreFlowKernel η σSq Sq x z) (scoreFlowKernel η σSq Sp x z) ∂(qEnc x) =
      ENNReal.ofReal (η ^ 2 / (2 * (σSq : ℝ))) *
        ∫⁻ z, ENNReal.ofReal (∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2) ∂(qEnc x) := by
  simp_rw [klDiv_scoreFlowKernel_eq η hσ,
    ENNReal.ofReal_mul (div_nonneg (sq_nonneg η) (mul_nonneg zero_le_two σSq.coe_nonneg))]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma measurable_scoreFlowKernel {𝓧 : Type*} {d : ℕ} (η : ℝ) (σSq : ℝ≥0)
    (S : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (hS : Measurable (S x)) :
    Measurable (scoreFlowKernel η σSq S x) := by
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 σSq
  let Φ : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) := fun p i ↦ p.1 i + η * S x p.1 i + p.2 i
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦
    (((measurable_pi_apply i).comp measurable_fst).add
      (measurable_const.mul ((measurable_pi_apply i).comp (hS.comp measurable_fst)))).add
      ((measurable_pi_apply i).comp measurable_snd)
  let κ : Kernel (Fin d → ℝ) (Fin d → ℝ) :=
    Kernel.map (Kernel.prod Kernel.id (Kernel.const (Fin d → ℝ) ν)) Φ
  have heq : ⇑κ = scoreFlowKernel η σSq S x := by
    funext z
    dsimp only [κ]
    rw [Kernel.map_apply _ hΦ, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hΦ measurable_prodMk_left]
    have hcomp : Φ ∘ Prod.mk z = fun ε i ↦ (z i + η * S x z i) + ε i := by
      ext ε i; rfl
    rw [hcomp, show ν = Measure.pi fun _ : Fin d ↦ gaussianReal 0 σSq from rfl,
      Measure.pi_map_pi (fun i ↦ (measurable_const_add _).aemeasurable)]
    simp_rw [gaussianReal_map_const_add, zero_add, scoreFlowKernel_def]
  exact heq ▸ κ.measurable

/-- Gaussian-smoothed conditional score-flow Markov kernel $\mathsf{K}_{\bullet,\sigma}^{(x)}$
on $\mathbb{R}^d$ for fixed $x \in \mathcal{X}$ with measurable score field $S(x, \cdot)$
(`app:fisher-score-flow`). -/
noncomputable def scoreFlowStepKernel {𝓧 : Type*} {d : ℕ} (η : ℝ) (σSq : ℝ≥0)
    (S : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (hS : Measurable (S x)) :
    Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun := scoreFlowKernel η σSq S x
  measurable' := measurable_scoreFlowKernel η σSq S x hS

/-- Pointwise evaluation of `scoreFlowStepKernel` agrees with `scoreFlowKernel`. -/
@[simp]
theorem scoreFlowStepKernel_apply {𝓧 : Type*} {d : ℕ} (η : ℝ) (σSq : ℝ≥0)
    (S : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (hS : Measurable (S x)) (z : Fin d → ℝ) :
    scoreFlowStepKernel η σSq S x hS z = scoreFlowKernel η σSq S x z :=
  congrFun (Kernel.coe_mk (scoreFlowKernel η σSq S x) _) z

/-- `scoreFlowStepKernel` is a Markov kernel. -/
instance instIsMarkovKernelScoreFlowStepKernel {𝓧 : Type*} {d : ℕ} (η : ℝ) (σSq : ℝ≥0)
    (S : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (hS : Measurable (S x)) :
    IsMarkovKernel (scoreFlowStepKernel η σSq S x hS) :=
  ⟨fun z ↦ by
    rw [scoreFlowStepKernel_apply, scoreFlowKernel_def]
    infer_instance⟩

/-- Joint composition-product Fisher-level identity for conditional score-flow Markov kernels
(`app:fisher-score-flow`, L1781–1786):
$D_{\mathrm{KL}}(q_\phi(\cdot \mid x) \otimes_m \mathsf{K}_{q,\sigma}^{(x)} \Vert
q_\phi(\cdot \mid x) \otimes_m \mathsf{K}_{p,\sigma}^{(x)}) =
\frac{\eta^2}{2\sigma^2} \mathcal{I}(x)$. -/
theorem toReal_klDiv_compProd_scoreFlowKernel_eq {𝓧 : Type*} {d : ℕ} [MeasurableSpace 𝓧]
    (qEnc : Kernel 𝓧 (Fin d → ℝ)) [IsMarkovKernel qEnc] (η : ℝ) {σSq : ℝ≥0} (hσ : σSq ≠ 0)
    (Sq Sp : 𝓧 → (Fin d → ℝ) → (Fin d → ℝ)) (x : 𝓧) (hSq : Measurable (Sq x))
    (hSp : Measurable (Sp x))
    (hint : Integrable (fun z ↦ ∑ i : Fin d, (Sq x z i - Sp x z i) ^ 2) (qEnc x)) :
    (klDiv ((qEnc x) ⊗ₘ scoreFlowStepKernel η σSq Sq x hSq)
        ((qEnc x) ⊗ₘ scoreFlowStepKernel η σSq Sp x hSp)).toReal =
      η ^ 2 / (2 * (σSq : ℝ)) * fisherFlowMismatch qEnc Sq Sp x := by
  have hnonneg : 0 ≤ η ^ 2 / (2 * (σSq : ℝ)) * fisherFlowMismatch qEnc Sq Sp x := by
    rw [fisherFlowMismatch_def]
    exact mul_nonneg (div_nonneg (sq_nonneg η) (by positivity))
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [TauCeti.klDiv_compProd_right]
  simp_rw [scoreFlowStepKernel_apply]
  rw [lintegral_klDiv_scoreFlowKernel_eq qEnc η hσ Sq Sp x hint, ENNReal.toReal_ofReal hnonneg]

end FisherScoreFlow

/-! ### Appendix C.7: Local Stability of Attractor Alignment (`prop:banach-attractor`) -/

section LocalStability

variable {E : Type*} [MetricSpace E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Restricting a $\lambda$-Lipschitz self-map of `B` yields a `ContractingWith` map on `B`. -/
lemma contractingWith_restrict_of_mapsTo {B : Set E} {G : E → E} {lam : ℝ}
    (hB_maps : MapsTo G B B) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hG_lip : ∀ x ∈ B, ∀ y ∈ B, dist (G x) (G y) ≤ lam * dist x y) :
    ContractingWith ⟨lam, hlam0⟩ (hB_maps.restrict G B B) :=
  ⟨hlam1, LipschitzWith.of_dist_le_mul fun x y ↦ hG_lip x.1 x.2 y.1 y.2⟩

section FixedPoint

variable {B : Set E} (hB_closed : IsClosed B) (hB_ne : B.Nonempty)
  {G : E → E} (hB_maps : MapsTo G B B) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
  (hG_lip : ∀ x ∈ B, ∀ y ∈ B, dist (G x) (G y) ≤ lam * dist x y)

/-- Unique Banach fixed point of a locally $\lambda$-contractive self-map $G : B \to B$ on a
nonempty closed subset $B \subseteq E$ (`prop:banach-attractor`). -/
noncomputable def localFixedPoint : E :=
  have : Nonempty B := hB_ne.to_subtype
  have : CompleteSpace B := hB_closed.isComplete.completeSpace_coe
  Subtype.val
    ((contractingWith_restrict_of_mapsTo hB_maps hlam0 hlam1 hG_lip).fixedPoint
      (hB_maps.restrict G B B))

theorem localFixedPoint_def [Nonempty B] [CompleteSpace B] :
    localFixedPoint hB_closed hB_ne hB_maps hlam0 hlam1 hG_lip =
      Subtype.val ((contractingWith_restrict_of_mapsTo hB_maps hlam0 hlam1 hG_lip).fixedPoint
        (hB_maps.restrict G B B)) := by rfl

/-- The local Banach fixed point belongs to the invariant closed set `B`. -/
lemma localFixedPoint_mem : localFixedPoint hB_closed hB_ne hB_maps hlam0 hlam1 hG_lip ∈ B := by
  have : Nonempty B := hB_ne.to_subtype
  have : CompleteSpace B := hB_closed.isComplete.completeSpace_coe
  rw [localFixedPoint_def]; exact Subtype.coe_prop _

/-- The local Banach fixed point satisfies `G z = z`. -/
theorem localFixedPoint_eq :
    G (localFixedPoint hB_closed hB_ne hB_maps hlam0 hlam1 hG_lip) =
      localFixedPoint hB_closed hB_ne hB_maps hlam0 hlam1 hG_lip := by
  have : Nonempty B := hB_ne.to_subtype
  have : CompleteSpace B := hB_closed.isComplete.completeSpace_coe
  rw [localFixedPoint_def]
  exact congrArg Subtype.val
    (contractingWith_restrict_of_mapsTo hB_maps hlam0 hlam1 hG_lip).fixedPoint_isFixedPt

/-- Any fixed point of `G` in `B` coincides with `localFixedPoint`. -/
theorem localFixedPoint_unique {z : E} (hzB : z ∈ B) (hz : G z = z) :
    z = localFixedPoint hB_closed hB_ne hB_maps hlam0 hlam1 hG_lip := by
  have : Nonempty B := hB_ne.to_subtype
  have : CompleteSpace B := hB_closed.isComplete.completeSpace_coe
  rw [localFixedPoint_def]
  exact congrArg Subtype.val
    ((contractingWith_restrict_of_mapsTo hB_maps hlam0 hlam1 hG_lip).fixedPoint_unique
      (x := ⟨z, hzB⟩) (Subtype.ext hz))

end FixedPoint

/-- **Proposition `prop:banach-attractor` (Local attractor stability)**:
on a nonempty closed basin $B_c$, two $\lambda$-contractive self-maps $G_{\mathrm{enc}},
G_{\mathrm{dec}}$ with $\sup_{z \in B_c} \mathrm{dist}(G_{\mathrm{enc}}(z), G_{\mathrm{dec}}(z))
\le \varepsilon$ admit unique fixed points $a_{\mathrm{enc}}, a_{\mathrm{dec}} \in B_c$
satisfying $\mathrm{dist}(a_{\mathrm{enc}}, a_{\mathrm{dec}}) \le \varepsilon / (1 - \lambda)$. -/
theorem local_attractor_stability {B : Set E} (hB_closed : IsClosed B) (hB_ne : B.Nonempty)
    {GEnc GDec : E → E} (hEnc_maps : MapsTo GEnc B B) (hDec_maps : MapsTo GDec B B)
    {lam ε : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hEnc_lip : ∀ x ∈ B, ∀ y ∈ B, dist (GEnc x) (GEnc y) ≤ lam * dist x y)
    (hDec_lip : ∀ x ∈ B, ∀ y ∈ B, dist (GDec x) (GDec y) ≤ lam * dist x y)
    (hclose : ∀ z ∈ B, dist (GEnc z) (GDec z) ≤ ε) :
    ∃ aEnc ∈ B, ∃ aDec ∈ B,
      (GEnc aEnc = aEnc ∧ ∀ z ∈ B, GEnc z = z → z = aEnc) ∧
      (GDec aDec = aDec ∧ ∀ z ∈ B, GDec z = z → z = aDec) ∧
      dist aEnc aDec ≤ ε / (1 - lam) := by
  have : Nonempty B := hB_ne.to_subtype
  have : CompleteSpace B := hB_closed.isComplete.completeSpace_coe
  have hEnc_c := contractingWith_restrict_of_mapsTo hEnc_maps hlam0 hlam1 hEnc_lip
  have hDec_c := contractingWith_restrict_of_mapsTo hDec_maps hlam0 hlam1 hDec_lip
  have hdist : dist (Subtype.val (hEnc_c.fixedPoint (hEnc_maps.restrict GEnc B B)))
      (Subtype.val (hDec_c.fixedPoint (hDec_maps.restrict GDec B B))) ≤ ε / (1 - lam) :=
    hEnc_c.fixedPoint_lipschitz_in_map hDec_c fun z ↦ hclose z.1 z.2
  exact ⟨_, localFixedPoint_mem hB_closed hB_ne hEnc_maps hlam0 hlam1 hEnc_lip,
    _, localFixedPoint_mem hB_closed hB_ne hDec_maps hlam0 hlam1 hDec_lip,
    ⟨localFixedPoint_eq hB_closed hB_ne hEnc_maps hlam0 hlam1 hEnc_lip, fun _ hzB hz ↦
      localFixedPoint_unique hB_closed hB_ne hEnc_maps hlam0 hlam1 hEnc_lip hzB hz⟩,
    ⟨localFixedPoint_eq hB_closed hB_ne hDec_maps hlam0 hlam1 hDec_lip, fun _ hzB hz ↦
      localFixedPoint_unique hB_closed hB_ne hDec_maps hlam0 hlam1 hDec_lip hzB hz⟩,
    by simpa only [localFixedPoint_def] using hdist⟩

end LocalStability

/-! ### Appendix C.8: Lagged Code Interference and Cross-Model Diagnostics -/

section LaggedAndCrossModel

section LaggedInterference

variable {Ω 𝓚 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓚]
  [StandardBorelSpace 𝓚] [Nonempty 𝓚]

/-- Lagged neural inter-symbol interference (`eq:neural-isi`):
$\mathrm{nISI}(\ell) := I(C^{\mathrm{enc}}_{t-\ell}; C^{\mathrm{dec}}_t \mid
C^{\mathrm{enc}}_t)$. The natural-number index `t - l` corresponds to the lagged time step
under `1 ≤ l ≤ t` (truncating to `0` if `l > t`). -/
noncomputable def laggedInterSymbolInfo (Cenc Cdec : ℕ → Ω → 𝓚) (P : Measure Ω)
    [IsFiniteMeasure P] (t l : ℕ) : ℝ≥0∞ :=
  condMutualInfoRV (Cenc (t - l)) (Cdec t) (Cenc t) P
theorem laggedInterSymbolInfo_def (Cenc Cdec : ℕ → Ω → 𝓚) (P : Measure Ω)
    [IsFiniteMeasure P] (t l : ℕ) :
    laggedInterSymbolInfo Cenc Cdec P t l =
      condMutualInfoRV (Cenc (t - l)) (Cdec t) (Cenc t) P := by rfl

/-- Real-valued lagged inter-symbol interference. -/
noncomputable def laggedInterSymbolInfoReal (Cenc Cdec : ℕ → Ω → 𝓚) (P : Measure Ω)
    [IsFiniteMeasure P] (t l : ℕ) : ℝ :=
  (laggedInterSymbolInfo Cenc Cdec P t l).toReal
theorem laggedInterSymbolInfoReal_def (Cenc Cdec : ℕ → Ω → 𝓚) (P : Measure Ω)
    [IsFiniteMeasure P] (t l : ℕ) :
    laggedInterSymbolInfoReal Cenc Cdec P t l =
      (laggedInterSymbolInfo Cenc Cdec P t l).toReal := by rfl

/-- Vanishing of $\mathrm{nISI}(\ell)$ characterizes conditional Markov independence
$C^{\mathrm{enc}}_{t - \ell} \perp C^{\mathrm{dec}}_t \mid C^{\mathrm{enc}}_t$. -/
theorem laggedInterSymbolInfo_eq_zero_iff_condIndepFun [StandardBorelSpace Ω]
    {Cenc Cdec : ℕ → Ω → 𝓚} {P : Measure Ω} [IsFiniteMeasure P] {t l : ℕ}
    (hPast : Measurable (Cenc (t - l))) (hDec : Measurable (Cdec t))
    (hCurr : Measurable (Cenc t)) :
    laggedInterSymbolInfo Cenc Cdec P t l = 0 ↔
      Cenc (t - l) ⟂ᵢ[Cenc t, hCurr; P] Cdec t := by
  rw [laggedInterSymbolInfo_def]; exact condMutualInfoRV_eq_zero_iff_condIndepFun hPast hDec hCurr

/-- Finite-alphabet Shannon cardinality bound on $\mathrm{nISI}(\ell)$. -/
theorem laggedInterSymbolInfo_le_log_card [Fintype 𝓚] [MeasurableSingletonClass 𝓚]
    (Cenc Cdec : ℕ → Ω → 𝓚) (P : Measure Ω) [IsProbabilityMeasure P] (t l : ℕ) :
    laggedInterSymbolInfo Cenc Cdec P t l ≤ ENNReal.ofReal (Real.log (Fintype.card 𝓚)) := by
  rw [laggedInterSymbolInfo_def]; exact condMutualInfoRV_le_log_card _ _ _ P

end LaggedInterference

section CrossModelDiagnostics

variable {𝓩₁ 𝓩₂ 𝓚₁ 𝓚₂ : Type*}

/-- Cross-model alignment agreement event
$\{z \in \mathcal{Z}_1 \mid \Pi_R(\alpha_1(z)) = \alpha_2(R(z))\}$. -/
def crossModelAgreeSet (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂) (R : 𝓩₁ → 𝓩₂) (projR : 𝓚₁ → 𝓚₂) :
    Set 𝓩₁ := {z | projR (α₁ z) = α₂ (R z)}

/-- Cross-model alignment disagreement event
$\{z \in \mathcal{Z}_1 \mid \Pi_R(\alpha_1(z)) \ne \alpha_2(R(z))\}$. -/
def crossModelDisagreeSet (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂) (R : 𝓩₁ → 𝓩₂) (projR : 𝓚₁ → 𝓚₂) :
    Set 𝓩₁ := {z | projR (α₁ z) ≠ α₂ (R z)}

@[simp] lemma mem_crossModelAgreeSet_iff (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂) (R : 𝓩₁ → 𝓩₂)
    (projR : 𝓚₁ → 𝓚₂) (z : 𝓩₁) :
    z ∈ crossModelAgreeSet α₁ α₂ R projR ↔ projR (α₁ z) = α₂ (R z) := by rfl

@[simp] lemma mem_crossModelDisagreeSet_iff (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂) (R : 𝓩₁ → 𝓩₂)
    (projR : 𝓚₁ → 𝓚₂) (z : 𝓩₁) :
    z ∈ crossModelDisagreeSet α₁ α₂ R projR ↔ projR (α₁ z) ≠ α₂ (R z) := by rfl

@[simp] lemma compl_crossModelAgreeSet (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂) (R : 𝓩₁ → 𝓩₂)
    (projR : 𝓚₁ → 𝓚₂) :
    (crossModelAgreeSet α₁ α₂ R projR)ᶜ = crossModelDisagreeSet α₁ α₂ R projR := by ext z; simp

section CrossModelMeasures

variable [MeasurableSpace 𝓩₁]

/-- Cross-model finite-horizon alignment agreement $\mathcal{A}^{\mathrm{cross}}_H(R)$
(`app:finite-horizon-cross`, L1865–1867). -/
noncomputable def crossModelAgreement (qBar₁ : Measure 𝓩₁) (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂)
    (R : 𝓩₁ → 𝓩₂) (projR : 𝓚₁ → 𝓚₂) : ℝ := qBar₁.real (crossModelAgreeSet α₁ α₂ R projR)
theorem crossModelAgreement_def (qBar₁ : Measure 𝓩₁) (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂)
    (R : 𝓩₁ → 𝓩₂) (projR : 𝓚₁ → 𝓚₂) :
    crossModelAgreement qBar₁ α₁ α₂ R projR =
      qBar₁.real (crossModelAgreeSet α₁ α₂ R projR) := by rfl

/-- Cross-model finite-horizon disagreement rate under reference law $\bar p_1$. -/
noncomputable def crossModelDisagree (pBar₁ : Measure 𝓩₁) (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂)
    (R : 𝓩₁ → 𝓩₂) (projR : 𝓚₁ → 𝓚₂) : ℝ := pBar₁.real (crossModelDisagreeSet α₁ α₂ R projR)
theorem crossModelDisagree_def (pBar₁ : Measure 𝓩₁) (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂)
    (R : 𝓩₁ → 𝓩₂) (projR : 𝓚₁ → 𝓚₂) :
    crossModelDisagree pBar₁ α₁ α₂ R projR =
      pBar₁.real (crossModelDisagreeSet α₁ α₂ R projR) := by rfl

/-- The complement of cross-model alignment agreement lies in `[0, 1]`. -/
lemma one_sub_crossModelAgreement_mem_Icc (qBar₁ : Measure 𝓩₁) [IsProbabilityMeasure qBar₁]
    (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂) (R : 𝓩₁ → 𝓩₂) (projR : 𝓚₁ → 𝓚₂) :
    1 - crossModelAgreement qBar₁ α₁ α₂ R projR ∈ Set.Icc (0 : ℝ) 1 := by
  rw [crossModelAgreement_def]
  exact ⟨sub_nonneg.mpr measureReal_le_one, sub_le_self 1 measureReal_nonneg⟩

/-- The cross-model disagreement rate lies in `[0, 1]`. -/
lemma crossModelDisagree_mem_Icc (pBar₁ : Measure 𝓩₁) [IsProbabilityMeasure pBar₁]
    (α₁ : 𝓩₁ → 𝓚₁) (α₂ : 𝓩₂ → 𝓚₂) (R : 𝓩₁ → 𝓩₂) (projR : 𝓚₁ → 𝓚₂) :
    crossModelDisagree pBar₁ α₁ α₂ R projR ∈ Set.Icc (0 : ℝ) 1 := by
  rw [crossModelDisagree_def]; exact ⟨measureReal_nonneg, measureReal_le_one⟩

section CrossModelBounds

variable [MeasurableSpace 𝓩₂] [MeasurableSpace 𝓚₁] [MeasurableSpace 𝓚₂]
  [MeasurableSingletonClass 𝓚₂] [Countable 𝓚₂]

private lemma measurableSet_crossModelAgreeSet {α₁ : 𝓩₁ → 𝓚₁} {α₂ : 𝓩₂ → 𝓚₂} {R : 𝓩₁ → 𝓩₂}
    {projR : 𝓚₁ → 𝓚₂} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) (hR : Measurable R)
    (hproj : Measurable projR) : MeasurableSet (crossModelAgreeSet α₁ α₂ R projR) :=
  measurableSet_eq_fun (hproj.comp hα₁) (hα₂.comp hR)

private lemma one_sub_crossModelAgreement_eq (qBar₁ : Measure 𝓩₁) [IsProbabilityMeasure qBar₁]
    {α₁ : 𝓩₁ → 𝓚₁} {α₂ : 𝓩₂ → 𝓚₂} {R : 𝓩₁ → 𝓩₂} {projR : 𝓚₁ → 𝓚₂}
    (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) (hR : Measurable R) (hproj : Measurable projR) :
    1 - crossModelAgreement qBar₁ α₁ α₂ R projR =
      qBar₁.real (crossModelDisagreeSet α₁ α₂ R projR) := by
  have hm := measurableSet_crossModelAgreeSet hα₁ hα₂ hR hproj
  rw [crossModelAgreement_def, ← compl_crossModelAgreeSet, measureReal_compl hm, probReal_univ]

/-- **Cross-model binary-KL variational bound** (`app:finite-horizon-cross`, L1868–1870):
$d_{\mathrm{bin}}\bigl(1 - \mathcal{A}^{\mathrm{cross}}_H(R) \,\big\|\,
\bar p_1(E^{\mathrm{cross}})\bigr) \le \bar\Delta_1$. -/
theorem binaryKL_crossModelAgreement_le_avgVariationalGap {𝓧₁ : Type*} [MeasurableSpace 𝓧₁]
    (pData₁ : Measure 𝓧₁) [IsProbabilityMeasure pData₁]
    (qEnc₁ pPost₁ : Kernel 𝓧₁ 𝓩₁) [IsMarkovKernel qEnc₁] [IsMarkovKernel pPost₁]
    {α₁ : 𝓩₁ → 𝓚₁} {α₂ : 𝓩₂ → 𝓚₂} {R : 𝓩₁ → 𝓩₂} {projR : 𝓚₁ → 𝓚₂}
    (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) (hR : Measurable R) (hproj : Measurable projR) :
    binaryKL ⟨1 - crossModelAgreement (qEnc₁ ∘ₘ pData₁) α₁ α₂ R projR,
        one_sub_crossModelAgreement_mem_Icc (qEnc₁ ∘ₘ pData₁) α₁ α₂ R projR⟩
        ⟨crossModelDisagree (pPost₁ ∘ₘ pData₁) α₁ α₂ R projR,
        crossModelDisagree_mem_Icc (pPost₁ ∘ₘ pData₁) α₁ α₂ R projR⟩ ≤
      avgVariationalGap pData₁ qEnc₁ pPost₁ := by
  have h := binaryKL_event_le_avgVariationalGap pData₁ qEnc₁ pPost₁
    (measurableSet_crossModelAgreeSet hα₁ hα₂ hR hproj).compl
  rw [compl_crossModelAgreeSet] at h
  convert h using 2 <;> apply Subtype.ext <;>
    simp [one_sub_crossModelAgreement_eq _ hα₁ hα₂ hR hproj, crossModelDisagree_def]

/-- Explicit Pinsker bound on cross-model disagreement $1 - \mathcal{A}^{\mathrm{cross}}_H(R)$. -/
theorem one_sub_crossModelAgreement_le_pinsker {𝓧₁ : Type*} [MeasurableSpace 𝓧₁]
    (pData₁ : Measure 𝓧₁) [IsProbabilityMeasure pData₁]
    (qEnc₁ pPost₁ : Kernel 𝓧₁ 𝓩₁) [IsMarkovKernel qEnc₁] [IsMarkovKernel pPost₁]
    {α₁ : 𝓩₁ → 𝓚₁} {α₂ : 𝓩₂ → 𝓚₂} {R : 𝓩₁ → 𝓩₂} {projR : 𝓚₁ → 𝓚₂}
    (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) (hR : Measurable R) (hproj : Measurable projR)
    (hfin : avgVariationalGap pData₁ qEnc₁ pPost₁ ≠ ⊤) :
    1 - crossModelAgreement (qEnc₁ ∘ₘ pData₁) α₁ α₂ R projR ≤
      crossModelDisagree (pPost₁ ∘ₘ pData₁) α₁ α₂ R projR +
        Real.sqrt (avgVariationalGapReal pData₁ qEnc₁ pPost₁ / 2) := by
  set a := 1 - crossModelAgreement (qEnc₁ ∘ₘ pData₁) α₁ α₂ R projR
  set b := crossModelDisagree (pPost₁ ∘ₘ pData₁) α₁ α₂ R projR
  have hle := (ofReal_two_mul_sq_sub_le_binaryKL
    ⟨a, one_sub_crossModelAgreement_mem_Icc _ _ _ _ _⟩
    ⟨b, crossModelDisagree_mem_Icc _ _ _ _ _⟩).trans
    (binaryKL_crossModelAgreement_le_avgVariationalGap pData₁ qEnc₁ pPost₁ hα₁ hα₂ hR hproj)
  have hreal : 2 * (a - b) ^ 2 ≤ avgVariationalGapReal pData₁ qEnc₁ pPost₁ :=
    avgVariationalGapReal_def pData₁ qEnc₁ pPost₁ ▸ (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  have habs := Real.sqrt_le_sqrt (by linarith :
    (a - b) ^ 2 ≤ avgVariationalGapReal pData₁ qEnc₁ pPost₁ / 2)
  rw [Real.sqrt_sq_eq_abs] at habs
  linarith [le_abs_self (a - b)]

end CrossModelBounds
end CrossModelMeasures
end CrossModelDiagnostics
end LaggedAndCrossModel

/-! ### Domain-Authentic Non-Vacuity Witnesses -/

section NonVacuityWitness

private noncomputable def gibbsWitnessVAE : VAECodebookSystem Bool Bool (Fin 2) where
  pData := uniformBoolMeasure
  qEnc := Kernel.deterministic id measurable_id
  pPost := Kernel.const Bool uniformBoolMeasure
  cEnc b := if b then 1 else 0
  cDec _ := 0
  pData_prob := inferInstance
  qEnc_markov := inferInstance
  pPost_markov := inferInstance
  measurable_cEnc := measurable_of_countable _
  measurable_cDec := measurable_const

/-- Witness exercising Gibbs stationarity, finite nonzero variational gap, score-flow KL,
Banach perturbation stability, and positive lagged inter-symbol interference. -/
theorem exists_posteriorGibbs_scoreFlow_banach_isi_witness :
    (∃ sys : VAECodebookSystem Bool Bool (Fin 2),
      0 < avgVariationalGap sys.pData sys.qEnc sys.pPost ∧
      avgVariationalGap sys.pData sys.qEnc sys.pPost < ⊤ ∧
      (encoderGibbsKernel sys).Invariant (aggEncoder sys)) ∧
    ((klDiv (scoreFlowKernel (d := 1) 1 1 (fun _ _ _ ↦ 1) () 0)
        (scoreFlowKernel (d := 1) 1 1 (fun _ _ _ ↦ 0) () 0)).toReal = 1 / 2) ∧
    (∃ aEnc ∈ Set.Icc (0 : ℝ) 1, ∃ aDec ∈ Set.Icc (0 : ℝ) 1,
      aEnc / 2 = aEnc ∧ aDec / 2 + 1 / 4 = aDec ∧ dist aEnc aDec = (1 / 4) / (1 - 1 / 2)) ∧
    (0 < laggedInterSymbolInfo (fun t p ↦ if t = 0 then p.1 else xor p.1 p.2)
        (fun _ p ↦ p.2) (uniformBoolMeasure.prod uniformBoolMeasure) 1 1) ∧
    (∃ qFlow : Kernel Unit (Fin 1 → ℝ), IsMarkovKernel qFlow ∧
      (∫ z, (klDiv (scoreFlowKernel (d := 1) 1 1 (fun _ z _ ↦ z 0 + 1) () z)
          (scoreFlowKernel (d := 1) 1 1 (fun _ z _ ↦ z 0) () z)).toReal ∂(qFlow ()) =
        1 / 2 * fisherFlowMismatch qFlow (fun _ z _ ↦ z 0 + 1) (fun _ z _ ↦ z 0) ()) ∧
      fisherFlowMismatch qFlow (fun _ z _ ↦ z 0 + 1) (fun _ z _ ↦ z 0) () = 1) := by
  have hne : ∀ b : Bool, uniformBoolMeasure {b} ≠ 0 := fun b ↦ by simp
  have hkl_pt : ∀ x : Bool, klDiv (gibbsWitnessVAE.qEnc x) (gibbsWitnessVAE.pPost x) =
      ENNReal.ofReal (Real.log 2) := fun x ↦ by
    change klDiv (Measure.dirac x) uniformBoolMeasure = ENNReal.ofReal (Real.log 2)
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne, probReal_univ, probReal_univ,
      show (∑ y : Bool, (Measure.dirac x).real {y} * Real.log ((Measure.dirac x).real {y} /
        uniformBoolMeasure.real {y})) = Real.log 2 from by cases x <;> simp [Measure.real],
      add_sub_cancel_right]
  have hgap : avgVariationalGap gibbsWitnessVAE.pData gibbsWitnessVAE.qEnc
      gibbsWitnessVAE.pPost = ENNReal.ofReal (Real.log 2) := by
    rw [avgVariationalGap_def]; simp_rw [variationalGap_def, hkl_pt]
    rw [lintegral_const, gibbsWitnessVAE.pData_prob.measure_univ, mul_one]
  refine ⟨⟨gibbsWitnessVAE, hgap ▸ ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two),
      hgap ▸ ENNReal.ofReal_lt_top, invariant_encoderGibbsKernel gibbsWitnessVAE⟩,
    by rw [toReal_klDiv_scoreFlowKernel_eq 1 one_ne_zero]; norm_num, ?_, ?_, ?_⟩
  · have hlip (c : ℝ) : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        dist (x / 2 + c) (y / 2 + c) ≤ (1 / 2 : ℝ) * dist x y := fun x _ y _ ↦ by
      rw [Real.dist_eq, Real.dist_eq, show (x / 2 + c) - (y / 2 + c) = (1 / 2) * (x - y) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    obtain ⟨aEnc, haEnc, aDec, haDec, ⟨_, hu1⟩, ⟨_, hu2⟩, _⟩ := local_attractor_stability
      (GEnc := fun z : ℝ ↦ z / 2) (GDec := fun z : ℝ ↦ z / 2 + 1 / 4) (ε := (1 / 4 : ℝ))
      isClosed_Icc ⟨0, le_rfl, zero_le_one⟩ (fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩) (by norm_num) (by norm_num)
      (by simpa using hlip 0) (hlip (1 / 4)) (fun z _ ↦ by rw [Real.dist_eq]; norm_num)
    have h0 : aEnc = 0 := (hu1 0 ⟨le_rfl, zero_le_one⟩ (by norm_num)).symm
    have hhalf : aDec = 1 / 2 := (hu2 (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)).symm
    refine ⟨aEnc, haEnc, aDec, haDec, by simp [h0], by norm_num [hhalf], ?_⟩
    rw [h0, hhalf, Real.dist_eq]; norm_num
  · rw [laggedInterSymbolInfo_def]; simp only [Nat.sub_self, ite_true]
    change 0 < condMutualInfoRV Prod.fst Prod.snd (fun p : Bool × Bool ↦ xor p.1 p.2)
      (uniformBoolMeasure.prod uniformBoolMeasure)
    rw [condMutualInfoRV_xor_bool, ENNReal.ofReal_pos]; exact Real.log_pos one_lt_two
  · refine ⟨Kernel.const Unit (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1), inferInstance, ?_, ?_⟩
    · have hSq : Measurable (fun (z : Fin 1 → ℝ) (_ : Fin 1) ↦ z 0 + 1) :=
        measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply 0).add_const 1
      have hSp : Measurable (fun (z : Fin 1 → ℝ) (_ : Fin 1) ↦ z 0) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0
      have hint : Integrable (fun z : Fin 1 → ℝ ↦ ∑ _ : Fin 1, (z 0 + 1 - z 0) ^ 2)
          (Kernel.const Unit (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) ()) := by simp
      simpa using integral_toReal_klDiv_scoreFlowKernel_eq
        (Kernel.const Unit (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) 1 one_ne_zero
        (fun _ z _ ↦ z 0 + 1) (fun _ z _ ↦ z 0) () hSq hSp hint
    · rw [fisherFlowMismatch_def]; simp

end NonVacuityWitness

end Papers.arxiv_2605_18846
