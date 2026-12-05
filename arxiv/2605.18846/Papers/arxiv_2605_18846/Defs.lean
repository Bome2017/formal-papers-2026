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

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.Kernel.Disintegration.Countable

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Core Definitions for the Neural Codebook Channel and Variational Free-Energy Gap

Formalizes the foundational definitions of Section 2 (`sec:agreement`), Step 1 of Appendix A
(`app:proof-universal`), and Remark `rem:beta-extension` of Yusuke Hayashi, *Lost and Found in
Translation: Variational Diagnostics for Neural Codebook Channels* (`arXiv:2605.18846v1`).

## Main declarations

- `Papers.arxiv_2605_18846.VAECodebookSystem`: data distribution `pData`, encoder Markov kernel
  `qEnc`, model posterior Markov kernel `pPost`, and measurable code maps `cEnc`, `cDec`.
- `Papers.arxiv_2605_18846.aggEncoder`, `Papers.arxiv_2605_18846.aggModelPosterior`:
  aggregate posteriors $\bar q = q_\phi \circ p_{\mathrm{data}}$ and
  $\bar p = p_\theta \circ p_{\mathrm{data}}$.
- `Papers.arxiv_2605_18846.disagreeSet`, `Papers.arxiv_2605_18846.agreeSet`,
  `Papers.arxiv_2605_18846.codebookAgreement`,
  `Papers.arxiv_2605_18846.interCodeInterference`,
  `Papers.arxiv_2605_18846.meanCodeAgreement`: disagreement event $E$, Codebook Agreement
  $\mathcal{A}$, inter-code interference $1 - \mathcal{A}$, and deterministic mean-code agreement
  $\mathcal{A}_\mu$.
- `Papers.arxiv_2605_18846.jointCodeTable`, `Papers.arxiv_2605_18846.codebookChannelEntry`,
  `Papers.arxiv_2605_18846.codebookChannelKernel`,
  `Papers.arxiv_2605_18846.effectiveCodeRate`: joint table $P_{\mathrm{ed}}$, row-normalized
  channel $\mathsf{K}_{e \to d}$, and effective code rate $R_{\mathrm{eff}} = I(C^{\mathrm{enc}};
  C^{\mathrm{dec}})$.
- `Papers.arxiv_2605_18846.perExampleEncoderDisagree`,
  `Papers.arxiv_2605_18846.perExampleModelDisagree`,
  `Papers.arxiv_2605_18846.avgEncoderDisagree`,
  `Papers.arxiv_2605_18846.avgModelDisagree`: $\eta_q(x)$, $\eta_p(x)$, $\bar\eta_q$,
  $\bar\eta_p$, and the Fubini identity $\bar\eta_q = 1 - \mathcal{A}$.
- `Papers.arxiv_2605_18846.variationalGap`, `Papers.arxiv_2605_18846.avgVariationalGap`,
  `Papers.arxiv_2605_18846.elboFreeEnergy`,
  `Papers.arxiv_2605_18846.freeEnergy_eq_evidence_add_variationalGap`,
  `Papers.arxiv_2605_18846.betaFreeEnergy`,
  `Papers.arxiv_2605_18846.betaFreeEnergy_diff_eq`: ELBO/evidence identity and $\beta$-VAE
  checkpoint decomposition.

## Source correspondence

- `neurips2026_main_v42.tex`:
  `\label{def:agreement}`, `\label{app:proof-universal}` (Step 1), `\label{rem:beta-extension}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_18846

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

/-- A variational encoder–decoder pair paired with measurable operational hard-code maps on latent
space (`sec:operational-maps`, `sec:agreement-defs`). -/
structure VAECodebookSystem (𝓧 𝓩 𝓚 : Type*) [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓚] where
  /-- Data distribution $p_{\mathrm{data}}$ on $\mathcal{X}$. -/
  pData : Measure 𝓧
  /-- Encoder Markov kernel $q_\phi(\cdot \mid x)$ from $\mathcal{X}$ to $\mathcal{Z}$. -/
  qEnc : Kernel 𝓧 𝓩
  /-- Model posterior Markov kernel $p_\theta(\cdot \mid x)$ from $\mathcal{X}$ to $\mathcal{Z}$. -/
  pPost : Kernel 𝓧 𝓩
  /-- Measurable encoder hard-code map $c^\star_{\mathrm{enc}} : \mathcal{Z} \to \mathcal{K}$. -/
  cEnc : 𝓩 → 𝓚
  /-- Measurable decoder hard-code map $c^\star_{\mathrm{dec}} : \mathcal{Z} \to \mathcal{K}$. -/
  cDec : 𝓩 → 𝓚
  /-- Probability normalization of $p_{\mathrm{data}}$. -/
  pData_prob : IsProbabilityMeasure pData
  /-- Markov property of $q_\phi$. -/
  qEnc_markov : IsMarkovKernel qEnc
  /-- Markov property of $p_\theta$. -/
  pPost_markov : IsMarkovKernel pPost
  /-- Measurability of $c^\star_{\mathrm{enc}}$. -/
  measurable_cEnc : Measurable cEnc
  /-- Measurability of $c^\star_{\mathrm{dec}}$. -/
  measurable_cDec : Measurable cDec

section CodebookSystem

variable {𝓧 𝓩 𝓚 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓚]

/-- Aggregate encoder posterior $\bar q = q_\phi \circ_m p_{\mathrm{data}}$ (`def:agreement`). -/
noncomputable def aggEncoder (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Measure 𝓩 :=
  sys.qEnc ∘ₘ sys.pData

theorem aggEncoder_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    aggEncoder sys = sys.qEnc ∘ₘ sys.pData := by rfl

/-- Aggregate model posterior $\bar p = p_\theta \circ_m p_{\mathrm{data}}$. -/
noncomputable def aggModelPosterior (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Measure 𝓩 :=
  sys.pPost ∘ₘ sys.pData

theorem aggModelPosterior_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    aggModelPosterior sys = sys.pPost ∘ₘ sys.pData := by rfl

/-- The aggregate encoder posterior is a probability measure. -/
lemma isProbabilityMeasure_aggEncoder (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    IsProbabilityMeasure (aggEncoder sys) := by
  have := sys.pData_prob
  have := sys.qEnc_markov
  rw [aggEncoder_def]
  infer_instance

/-- The aggregate model posterior is a probability measure. -/
lemma isProbabilityMeasure_aggModelPosterior (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    IsProbabilityMeasure (aggModelPosterior sys) := by
  have := sys.pData_prob
  have := sys.pPost_markov
  rw [aggModelPosterior_def]
  infer_instance

/-- Disagreement event $E = \{z \in \mathcal{Z} \mid c^\star_{\mathrm{enc}}(z) \ne
c^\star_{\mathrm{dec}}(z)\}$ (`def:agreement`, `def:disagreement-rates`). -/
def disagreeSet {𝓩 𝓚 : Type*} (cEnc cDec : 𝓩 → 𝓚) : Set 𝓩 :=
  {z | cEnc z ≠ cDec z}

/-- Agreement event $E^c = \{z \in \mathcal{Z} \mid c^\star_{\mathrm{enc}}(z) =
c^\star_{\mathrm{dec}}(z)\}$. -/
def agreeSet {𝓩 𝓚 : Type*} (cEnc cDec : 𝓩 → 𝓚) : Set 𝓩 :=
  {z | cEnc z = cDec z}

omit [MeasurableSpace 𝓩] [MeasurableSpace 𝓚] in
@[simp]
lemma mem_disagreeSet_iff (cEnc cDec : 𝓩 → 𝓚) (z : 𝓩) :
    z ∈ disagreeSet cEnc cDec ↔ cEnc z ≠ cDec z := by rfl

omit [MeasurableSpace 𝓩] [MeasurableSpace 𝓚] in
@[simp]
lemma mem_agreeSet_iff (cEnc cDec : 𝓩 → 𝓚) (z : 𝓩) :
    z ∈ agreeSet cEnc cDec ↔ cEnc z = cDec z := by rfl

omit [MeasurableSpace 𝓩] [MeasurableSpace 𝓚] in
@[simp]
lemma compl_disagreeSet (cEnc cDec : 𝓩 → 𝓚) :
    (disagreeSet cEnc cDec)ᶜ = agreeSet cEnc cDec := by
  ext z
  simp

omit [MeasurableSpace 𝓩] [MeasurableSpace 𝓚] in
@[simp]
lemma compl_agreeSet (cEnc cDec : 𝓩 → 𝓚) :
    (agreeSet cEnc cDec)ᶜ = disagreeSet cEnc cDec := by
  ext z
  simp

/-- The agreement event is measurable when the code maps are measurable into a countable space. -/
lemma measurableSet_agreeSet [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    {cEnc cDec : 𝓩 → 𝓚} (hEnc : Measurable cEnc) (hDec : Measurable cDec) :
    MeasurableSet (agreeSet cEnc cDec) :=
  measurableSet_eq_fun hEnc hDec

/-- The disagreement event is measurable when the code maps are measurable into a countable
space. -/
lemma measurableSet_disagreeSet [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    {cEnc cDec : 𝓩 → 𝓚} (hEnc : Measurable cEnc) (hDec : Measurable cDec) :
    MeasurableSet (disagreeSet cEnc cDec) :=
  (measurableSet_agreeSet hEnc hDec).compl

/-- Codebook Agreement $\mathcal{A} \equiv \mathcal{A}_q =
\Pr_{Z \sim \bar q}[c^\star_{\mathrm{enc}}(Z) = c^\star_{\mathrm{dec}}(Z)]$ (`def:agreement`). -/
noncomputable def codebookAgreement (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : ℝ :=
  (aggEncoder sys).real (agreeSet sys.cEnc sys.cDec)

theorem codebookAgreement_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    codebookAgreement sys = (aggEncoder sys).real (agreeSet sys.cEnc sys.cDec) := by rfl

/-- Inter-code interference $\mathcal{I}_{\mathrm{code}} = 1 - \mathcal{A} = \bar q(E)$
(`def:neural-codebook-channel`). -/
noncomputable def interCodeInterference (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : ℝ :=
  (aggEncoder sys).real (disagreeSet sys.cEnc sys.cDec)

theorem interCodeInterference_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    interCodeInterference sys = (aggEncoder sys).real (disagreeSet sys.cEnc sys.cDec) := by rfl

/-- Deterministic mean-code agreement $\mathcal{A}_\mu = \Pr_{\mathbf{x} \sim p_{\mathrm{data}}}
[c^\star_{\mathrm{enc}}(\mu_\phi(\mathbf{x})) = c^\star_{\mathrm{dec}}(\mu_\phi(\mathbf{x}))]$
(`def:agreement`). -/
noncomputable def meanCodeAgreement (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (μEnc : 𝓧 → 𝓩) : ℝ :=
  sys.pData.real {x | sys.cEnc (μEnc x) = sys.cDec (μEnc x)}

theorem meanCodeAgreement_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (μEnc : 𝓧 → 𝓩) :
    meanCodeAgreement sys μEnc = sys.pData.real {x | sys.cEnc (μEnc x) = sys.cDec (μEnc x)} := by
  rfl

/-- Codebook agreement is nonnegative. -/
lemma codebookAgreement_nonneg (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    0 ≤ codebookAgreement sys := measureReal_nonneg

/-- Codebook agreement is at most `1`. -/
lemma codebookAgreement_le_one (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    codebookAgreement sys ≤ 1 := by
  have := isProbabilityMeasure_aggEncoder sys
  exact measureReal_le_one

/-- Inter-code interference is nonnegative. -/
lemma interCodeInterference_nonneg (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    0 ≤ interCodeInterference sys := measureReal_nonneg

/-- Inter-code interference is at most `1`. -/
lemma interCodeInterference_le_one (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    interCodeInterference sys ≤ 1 := by
  have := isProbabilityMeasure_aggEncoder sys
  exact measureReal_le_one

/-- `codebookAgreement` and `interCodeInterference` sum to `1`. -/
theorem codebookAgreement_add_interference [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    codebookAgreement sys + interCodeInterference sys = 1 := by
  have := isProbabilityMeasure_aggEncoder sys
  have hm := measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec
  rw [codebookAgreement_def, interCodeInterference_def, ← compl_disagreeSet,
    measureReal_compl hm, probReal_univ]
  ring

/-- Expresses `interCodeInterference` as `1 - codebookAgreement`. -/
theorem interCodeInterference_eq_one_sub [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    interCodeInterference sys = 1 - codebookAgreement sys := by
  linarith [codebookAgreement_add_interference sys]

/-- Joint codebook table $P_{\mathrm{ed}}(i, j) = \Pr_{Z \sim \bar q}[C^{\mathrm{enc}}(Z) = i,
C^{\mathrm{dec}}(Z) = j]$ on $\mathcal{K} \times \mathcal{K}$ (`def:neural-codebook-channel`). -/
noncomputable def jointCodeTable (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : Measure (𝓚 × 𝓚) :=
  (aggEncoder sys).map fun z ↦ (sys.cEnc z, sys.cDec z)

theorem jointCodeTable_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    jointCodeTable sys = (aggEncoder sys).map fun z ↦ (sys.cEnc z, sys.cDec z) := by rfl

/-- The joint codebook table is a probability measure. -/
lemma isProbabilityMeasure_jointCodeTable (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    IsProbabilityMeasure (jointCodeTable sys) := by
  have := isProbabilityMeasure_aggEncoder sys
  rw [jointCodeTable_def]
  have _ := (sys.measurable_cEnc.prodMk sys.measurable_cDec).aemeasurable (μ := aggEncoder sys)
  infer_instance

/-- Joint codebook probability mass of a pair `(i, j)`. -/
noncomputable def jointCodeProb (P : Measure (𝓚 × 𝓚)) (i j : 𝓚) : ℝ :=
  P.real {(i, j)}

theorem jointCodeProb_def (P : Measure (𝓚 × 𝓚)) (i j : 𝓚) :
    jointCodeProb P i j = P.real {(i, j)} := by rfl

/-- Row-normalized neural codebook channel $\mathsf{K}_{e \to d}(j \mid i) = P_{\mathrm{ed}}(i, j) /
\sum_{j'} P_{\mathrm{ed}}(i, j')$ (`def:neural-codebook-channel`), returning `0` on empty rows. -/
noncomputable def codebookChannelEntry (P : Measure (𝓚 × 𝓚)) (i j : 𝓚) : ℝ :=
  if P.fst.real {i} = 0 then 0 else P.real {(i, j)} / P.fst.real {i}

theorem codebookChannelEntry_def (P : Measure (𝓚 × 𝓚)) (i j : 𝓚) :
    codebookChannelEntry P i j =
      if P.fst.real {i} = 0 then 0 else P.real {(i, j)} / P.fst.real {i} := by rfl

/-- Effective code rate $R_{\mathrm{eff}} = I(C^{\mathrm{enc}}; C^{\mathrm{dec}})$ in `ℝ≥0∞`
(`def:neural-codebook-channel`). -/
noncomputable def effectiveCodeRate (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : ℝ≥0∞ :=
  mutualInfo (jointCodeTable sys)

theorem effectiveCodeRate_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    effectiveCodeRate sys = mutualInfo (jointCodeTable sys) := by rfl

/-- Real-valued effective code rate $R_{\mathrm{eff}} \in \mathbb{R}$. -/
noncomputable def effectiveCodeRateReal (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : ℝ :=
  (effectiveCodeRate sys).toReal

theorem effectiveCodeRateReal_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    effectiveCodeRateReal sys = (effectiveCodeRate sys).toReal := by rfl

section FiniteAlphabet

variable [Fintype 𝓚]

/-- Raw codebook agreement $\mathcal{A}(P) = \sum_i P(i, i)$ for any joint table `P` on
`𝓚 × 𝓚`. -/
noncomputable def tableAgreement (P : Measure (𝓚 × 𝓚)) : ℝ :=
  ∑ i : 𝓚, P.real {(i, i)}

theorem tableAgreement_def (P : Measure (𝓚 × 𝓚)) :
    tableAgreement P = ∑ i : 𝓚, P.real {(i, i)} := by rfl

variable [MeasurableSingletonClass 𝓚]

/-- Table agreement equals the diagonal mass of `P`. -/
lemma tableAgreement_eq_measureReal_diag (P : Measure (𝓚 × 𝓚)) [IsFiniteMeasure P] :
    tableAgreement P = P.real {p : 𝓚 × 𝓚 | p.1 = p.2} := by
  have hset : {p : 𝓚 × 𝓚 | p.1 = p.2} = ⋃ i : 𝓚, {(i, i)} := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [tableAgreement_def, hset, measureReal_iUnion_fintype]
  · intro i j hij
    simp [hij]
  · intro i
    exact measurableSet_singleton (i, i)

/-- Diagonal mass identity: $\mathcal{A} = \sum_i P_{\mathrm{ed}}(i, i)$
(`def:neural-codebook-channel`). -/
theorem codebookAgreement_eq_sum_diag (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    codebookAgreement sys = ∑ i : 𝓚, (jointCodeTable sys).real {(i, i)} := by
  have := isProbabilityMeasure_jointCodeTable sys
  have hm : Measurable (fun z ↦ (sys.cEnc z, sys.cDec z)) :=
    sys.measurable_cEnc.prodMk sys.measurable_cDec
  rw [← tableAgreement_def, tableAgreement_eq_measureReal_diag, codebookAgreement_def,
    jointCodeTable_def, Measure.real, Measure.real,
    Measure.map_apply hm (measurableSet_eq_fun measurable_fst measurable_snd)]
  rfl

/-- Expresses `codebookChannelEntry P i j` as a ratio over the finite row sum on non-empty
rows. -/
lemma codebookChannelEntry_eq_div_sum (P : Measure (𝓚 × 𝓚)) [IsFiniteMeasure P] (i j : 𝓚)
    (hi : (∑ j' : 𝓚, P.real {(i, j')}) ≠ 0) :
    codebookChannelEntry P i j = P.real {(i, j)} / ∑ j' : 𝓚, P.real {(i, j')} := by
  have hfst : P.fst.real {i} = ∑ j' : 𝓚, P.real {(i, j')} := by
    have hpre : Prod.fst ⁻¹' ({i} : Set 𝓚) = ⋃ j' : 𝓚, {(i, j')} := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [Measure.real, Measure.fst_apply (measurableSet_singleton i), hpre,
      ← Measure.real, measureReal_iUnion_fintype]
    · intro a b hab
      simp [hab]
    · intro a
      exact measurableSet_singleton (i, a)
  rw [codebookChannelEntry_def, hfst]
  simp [hi]

/-- Measure-theoretic regular conditional kernel realization of $\mathsf{K}_{e \to d}$ via
disintegration of $P_{\mathrm{ed}}$. -/
noncomputable def codebookChannelKernel [Nonempty 𝓚] (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    Kernel 𝓚 𝓚 :=
  (jointCodeTable sys).countableCondKernel

lemma codebookChannelKernel_def [Nonempty 𝓚] (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    codebookChannelKernel sys = (jointCodeTable sys).countableCondKernel := by rfl

/-- The codebook channel kernel is a Markov kernel. -/
lemma isMarkovKernel_codebookChannelKernel [Nonempty 𝓚] (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    IsMarkovKernel (codebookChannelKernel sys) := by
  have := isProbabilityMeasure_jointCodeTable sys
  rw [codebookChannelKernel_def]
  infer_instance

/-- On rows of positive marginal mass, `codebookChannelKernel` agrees with `codebookChannelEntry`
on singletons. -/
lemma codebookChannelKernel_apply_singleton [Nonempty 𝓚] (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (i j : 𝓚) (hi : (jointCodeTable sys).fst {i} ≠ 0) :
    (codebookChannelKernel sys i).real {j} =
      codebookChannelEntry (jointCodeTable sys) i j := by
  have := isProbabilityMeasure_jointCodeTable sys
  have hfst_ne : ((jointCodeTable sys).fst {i}).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hi, measure_ne_top _ _⟩
  rw [codebookChannelKernel_def, Measure.real,
    Measure.countableCondKernel_apply_of_ne_zero hi {j},
    ENNReal.toReal_mul, ENNReal.toReal_inv, Set.singleton_prod_singleton,
    codebookChannelEntry_def, div_eq_mul_inv, mul_comm]
  simp only [Measure.real]
  exact (ite_eq_right hfst_ne).symm

end FiniteAlphabet

section DisagreementRates

/-- Per-example encoder disagreement rate $\eta_q(x) = q_\phi(E \mid x)$
(`def:disagreement-rates`). -/
noncomputable def perExampleEncoderDisagree (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (x : 𝓧) : ℝ :=
  (sys.qEnc x).real (disagreeSet sys.cEnc sys.cDec)

theorem perExampleEncoderDisagree_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (x : 𝓧) :
    perExampleEncoderDisagree sys x = (sys.qEnc x).real (disagreeSet sys.cEnc sys.cDec) := by rfl

/-- Per-example model-posterior disagreement rate $\eta_p(x) = p_\theta(E \mid x)$
(`def:disagreement-rates`). -/
noncomputable def perExampleModelDisagree (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (x : 𝓧) : ℝ :=
  (sys.pPost x).real (disagreeSet sys.cEnc sys.cDec)

theorem perExampleModelDisagree_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (x : 𝓧) :
    perExampleModelDisagree sys x = (sys.pPost x).real (disagreeSet sys.cEnc sys.cDec) := by rfl

/-- Average encoder disagreement rate $\bar\eta_q = \mathbb{E}_x[\eta_q(x)]$
(`def:disagreement-rates`). -/
noncomputable def avgEncoderDisagree (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : ℝ :=
  ∫ x, perExampleEncoderDisagree sys x ∂sys.pData

theorem avgEncoderDisagree_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    avgEncoderDisagree sys = ∫ x, perExampleEncoderDisagree sys x ∂sys.pData := by rfl

/-- Average model-posterior reference disagreement rate $\bar\eta_p = \mathbb{E}_x[\eta_p(x)]$
(`def:agreement`, `def:disagreement-rates`). -/
noncomputable def avgModelDisagree (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : ℝ :=
  ∫ x, perExampleModelDisagree sys x ∂sys.pData

theorem avgModelDisagree_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    avgModelDisagree sys = ∫ x, perExampleModelDisagree sys x ∂sys.pData := by rfl

private lemma integral_kernel_real_eq_comp_real (μ : Measure 𝓧)
    (κ : Kernel 𝓧 𝓩) [IsMarkovKernel κ] {E : Set 𝓩} (hE : MeasurableSet E) :
    ∫ x, (κ x).real E ∂μ = (κ ∘ₘ μ).real E := by
  have hm : Measurable fun x ↦ κ x E := Kernel.measurable_coe κ hE
  have hlt : ∀ x, κ x E ≤ 1 := fun x ↦ prob_le_one
  have hcomp : (κ ∘ₘ μ) E = ∫⁻ x, κ x E ∂μ := Measure.bind_apply hE κ.aemeasurable
  simp_rw [Measure.real, hcomp]
  rw [integral_toReal hm.aemeasurable]
  filter_upwards with x
  exact lt_of_le_of_lt (hlt x) ENNReal.one_lt_top

/-- Average encoder disagreement equals the disagreement mass under the aggregate encoder
posterior. -/
lemma avgEncoderDisagree_eq_aggEncoder [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    avgEncoderDisagree sys = (aggEncoder sys).real (disagreeSet sys.cEnc sys.cDec) := by
  have := sys.qEnc_markov
  rw [avgEncoderDisagree_def]
  simp_rw [perExampleEncoderDisagree_def]
  exact integral_kernel_real_eq_comp_real sys.pData sys.qEnc
    (measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec)

/-- Average model disagreement equals the disagreement mass under the aggregate model
posterior. -/
lemma avgModelDisagree_eq_aggModelPosterior [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    avgModelDisagree sys = (aggModelPosterior sys).real (disagreeSet sys.cEnc sys.cDec) := by
  have := sys.pPost_markov
  rw [avgModelDisagree_def]
  simp_rw [perExampleModelDisagree_def]
  exact integral_kernel_real_eq_comp_real sys.pData sys.pPost
    (measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec)

/-- Fubini identity of Definition `def:disagreement-rates`: $\bar\eta_q = 1 - \mathcal{A}_q$. -/
theorem avgEncoderDisagree_eq_one_sub_agreement [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    avgEncoderDisagree sys = 1 - codebookAgreement sys := by
  have := isProbabilityMeasure_aggEncoder sys
  have hm := measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec
  rw [avgEncoderDisagree_eq_aggEncoder, codebookAgreement_def, ← compl_disagreeSet,
    measureReal_compl hm, probReal_univ]
  ring

/-- Average encoder disagreement lies in `[0, 1]`. -/
lemma avgEncoderDisagree_mem_Icc [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    avgEncoderDisagree sys ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_aggEncoder sys
  rw [avgEncoderDisagree_eq_aggEncoder]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Average model disagreement lies in `[0, 1]`. -/
lemma avgModelDisagree_mem_Icc [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    avgModelDisagree sys ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_aggModelPosterior sys
  rw [avgModelDisagree_eq_aggModelPosterior]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

end DisagreementRates

end CodebookSystem

section VariationalFreeEnergy

variable {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]

/-- Per-example variational gap $\Delta(x) = D_{\mathrm{KL}}(q_\phi(\cdot \mid x) \Vert
p_\theta(\cdot \mid x))$ (`app:proof-universal`). -/
noncomputable def variationalGap (qEnc pPost : Kernel 𝓧 𝓩) (x : 𝓧) : ℝ≥0∞ :=
  klDiv (qEnc x) (pPost x)

theorem variationalGap_def (qEnc pPost : Kernel 𝓧 𝓩) (x : 𝓧) :
    variationalGap qEnc pPost x = klDiv (qEnc x) (pPost x) := by rfl

/-- Average variational gap $\bar\Delta = \mathbb{E}_{x \sim p_{\mathrm{data}}}[\Delta(x)]$
(`thm:universal`, `app:proof-universal`). -/
noncomputable def avgVariationalGap (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩) : ℝ≥0∞ :=
  ∫⁻ x, variationalGap qEnc pPost x ∂pData

theorem avgVariationalGap_def (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩) :
    avgVariationalGap pData qEnc pPost = ∫⁻ x, variationalGap qEnc pPost x ∂pData := by rfl

/-- Real-valued average variational gap $\bar\Delta.\mathrm{toReal}$. -/
noncomputable def avgVariationalGapReal (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩) : ℝ :=
  (avgVariationalGap pData qEnc pPost).toReal

theorem avgVariationalGapReal_def (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩) :
    avgVariationalGapReal pData qEnc pPost = (avgVariationalGap pData qEnc pPost).toReal := by rfl

/-- Pointwise variational free energy (negative ELBO) at input $x$:
$\mathcal{F}(x) = D_{\mathrm{KL}}(q_\phi(\cdot \mid x) \Vert p) -
\mathbb{E}_{z \sim q_\phi(\cdot \mid x)}[\log \ell(x, z)]$ (`app:proof-universal`, Step 1). -/
noncomputable def elboFreeEnergy (q : Measure 𝓩) (pPrior : Measure 𝓩)
    (logLik : 𝓩 → ℝ) : ℝ :=
  (klDiv q pPrior).toReal - ∫ z, logLik z ∂q

theorem elboFreeEnergy_def (q pPrior : Measure 𝓩) (logLik : 𝓩 → ℝ) :
    elboFreeEnergy q pPrior logLik = (klDiv q pPrior).toReal - ∫ z, logLik z ∂q := by rfl

/-- **ELBO / evidence identity** (`app:proof-universal`, Step 1): when the model posterior
$p_\theta(dz \mid x) = \frac{\ell(x, z)}{Z_\theta(x)} p(dz)$ with $Z_\theta(x) > 0$ satisfies
Bayes' rule, $\mathcal{F}(x) = -\log Z_\theta(x) + \Delta(x)$. -/
theorem freeEnergy_eq_evidence_add_variationalGap {q pPost pPrior : Measure 𝓩}
    [IsProbabilityMeasure q] [IsProbabilityMeasure pPost] [IsProbabilityMeasure pPrior]
    {logLik : 𝓩 → ℝ} {evidence : ℝ} (hpos : 0 < evidence)
    (hqPost : q ≪ pPost) (hqPrior : q ≪ pPrior)
    (hintPost : Integrable (llr q pPost) q) (hintPrior : Integrable (llr q pPrior) q)
    (hintLik : Integrable logLik q)
    (hbayes : ∀ᵐ z ∂q, Real.exp (llr q pPrior z - logLik z) = Real.exp (llr q pPost z) / evidence) :
    elboFreeEnergy q pPrior logLik = -Real.log evidence + (klDiv q pPost).toReal := by
  have hlog : ∀ᵐ z ∂q, llr q pPrior z - logLik z = llr q pPost z - Real.log evidence := by
    filter_upwards [hbayes] with z hz
    have h1 := congrArg Real.log hz
    rw [Real.log_exp, Real.log_div (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at h1
    exact h1
  have h1 : (klDiv q pPrior).toReal = ∫ z, llr q pPrior z ∂q :=
    toReal_klDiv_of_measure_eq hqPrior (by simp)
  have h2 : (klDiv q pPost).toReal = ∫ z, llr q pPost z ∂q :=
    toReal_klDiv_of_measure_eq hqPost (by simp)
  rw [elboFreeEnergy_def, h1, h2, ← integral_sub hintPrior hintLik, integral_congr_ae hlog,
    integral_sub hintPost (integrable_const (Real.log evidence)), integral_const]
  simp [sub_eq_add_neg, add_comm]

/-- Averaged ELBO / evidence identity $\mathcal{F} = \mathcal{H}_x + \bar\Delta$ over
$p_{\mathrm{data}}$ (`app:proof-universal`, Step 1). -/
theorem avgFreeEnergy_eq_dataEntropy_add_avgVariationalGap {pData : Measure 𝓧}
    {qEnc pPost : Kernel 𝓧 𝓩} {pPrior : Measure 𝓩}
    {logLik : 𝓧 → 𝓩 → ℝ} {evidence : 𝓧 → ℝ}
    (hintH : Integrable (fun x ↦ -Real.log (evidence x)) pData)
    (hintDelta : Integrable (fun x ↦ (klDiv (qEnc x) (pPost x)).toReal) pData)
    (hpt : ∀ᵐ x ∂pData,
      elboFreeEnergy (qEnc x) pPrior (logLik x) =
        -Real.log (evidence x) + (klDiv (qEnc x) (pPost x)).toReal) :
    ∫ x, elboFreeEnergy (qEnc x) pPrior (logLik x) ∂pData =
      (∫ x, -Real.log (evidence x) ∂pData) +
        ∫ x, (klDiv (qEnc x) (pPost x)).toReal ∂pData := by
  rw [integral_congr_ae hpt, integral_add hintH hintDelta]

/-- $\beta$-VAE average free energy $\mathcal{F}_\beta = \mathcal{F} + (\beta - 1)\bar R$
(`rem:beta-extension`). -/
noncomputable def betaFreeEnergy (F barR beta : ℝ) : ℝ :=
  F + (beta - 1) * barR

theorem betaFreeEnergy_def (F barR beta : ℝ) :
    betaFreeEnergy F barR beta = F + (beta - 1) * barR := by rfl

/-- Checkpoint difference identity for $\beta$-VAE free energy (`rem:beta-extension`):
$\delta \mathcal{F}_\beta = \delta[d_{\mathrm{bin}}] + \delta\mathcal{J} + \delta\bar\rho +
(\beta - 1)\delta\bar R$. -/
theorem betaFreeEnergy_diff_eq {F₁ F₂ d₁ d₂ J₁ J₂ rho₁ rho₂ Hx₁ Hx₂ R₁ R₂ beta : ℝ}
    (hF₁ : F₁ = Hx₁ + (d₁ + J₁ + rho₁)) (hF₂ : F₂ = Hx₂ + (d₂ + J₂ + rho₂)) :
    betaFreeEnergy F₂ R₂ beta - betaFreeEnergy F₁ R₁ beta =
      (Hx₂ - Hx₁) + (d₂ - d₁) + (J₂ - J₁) + (rho₂ - rho₁) + (beta - 1) * (R₂ - R₁) := by
  rw [hF₁, hF₂, betaFreeEnergy_def, betaFreeEnergy_def]
  ring

end VariationalFreeEnergy

section NonVacuityWitness

/-- Concrete nontrivial two-code `VAECodebookSystem` on `Bool` realizing $p_{\mathrm{data}}$
uniform, non-degenerate Markov kernels, and measurable encoder/decoder code maps. -/
noncomputable def nontrivialBoolVAE : VAECodebookSystem Bool Bool (Fin 2) where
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

/-- Non-vacuity witness showing there exists a `VAECodebookSystem` with codebook agreement and
average model disagreement both equal to `1 / 2`. -/
theorem exists_nontrivial_vaeCodebookSystem :
    ∃ sys : VAECodebookSystem Bool Bool (Fin 2),
      codebookAgreement sys = 1 / 2 ∧ avgModelDisagree sys = 1 / 2 := by
  refine ⟨nontrivialBoolVAE, ?_, ?_⟩
  · rw [codebookAgreement_def, aggEncoder_def]
    change ((Kernel.deterministic id measurable_id) ∘ₘ uniformBoolMeasure).real
        (agreeSet (fun b : Bool ↦ if b then (1 : Fin 2) else 0) (fun _ ↦ (0 : Fin 2))) = 1 / 2
    rw [Measure.deterministic_comp_eq_map, Measure.map_id]
    have hset : agreeSet (fun b : Bool ↦ if b then (1 : Fin 2) else 0) (fun _ ↦ (0 : Fin 2)) =
        {false} := by
      ext b
      cases b <;> simp
    rw [hset, Measure.real, uniformBoolMeasure_singleton]
    norm_num
  · rw [avgModelDisagree_def]
    have heq : perExampleModelDisagree nontrivialBoolVAE = fun _ ↦ (1 / 2 : ℝ) := by
      ext x
      rw [perExampleModelDisagree_def]
      change ((Kernel.const Bool uniformBoolMeasure) x).real
          (disagreeSet (fun b : Bool ↦ if b then (1 : Fin 2) else 0) (fun _ ↦ (0 : Fin 2))) =
        1 / 2
      rw [Kernel.const_apply]
      have hset : disagreeSet (fun b : Bool ↦ if b then (1 : Fin 2) else 0) (fun _ ↦ (0 : Fin 2)) =
          {true} := by
        ext b
        cases b <;> simp
      rw [hset, Measure.real, uniformBoolMeasure_singleton]
      norm_num
    have := nontrivialBoolVAE.pData_prob
    rw [heq, integral_const, probReal_univ]
    norm_num

end NonVacuityWitness

end Papers.arxiv_2605_18846
