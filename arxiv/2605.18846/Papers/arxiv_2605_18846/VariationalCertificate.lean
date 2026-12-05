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

public import Papers.arxiv_2605_18846.Defs
public import PaperLib.InformationTheory.KullbackLeibler.DisintegrationChainRule
public import PaperLib.InformationTheory.KullbackLeibler.EventProjection
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Sequential.InformationBound

import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
import Mathlib.Analysis.Convex.Integral

/-!
# Variational Audit Certificate and Explicit Codebook Bounds

Formalizes Section 4 (`sec:universal`), Appendix A.1–A.2 (`app:proof-universal`,
`app:proof-codebook-specialization`), and Appendices B.1, B.3, and B.4 (`app:cor18-proof`,
`cor:pinsker`, `cor:bh`, `cor:numerical-tightest`, `alg:bisection`, `cor:dpi-equality`,
`cor:fisher-necessity`) of Yusuke Hayashi, *Lost and Found in Translation: Variational Diagnostics
for Neural Codebook Channels* (`arXiv:2605.18846v1`).

## Main declarations

- `Papers.arxiv_2605_18846.postProcMarginalKL`, `postProcJensenSlack`, `fiberCondResidual`,
  `avgVariationalGap_eq_universal_decomp`, `fiberCondResidual_eq_zero_iff`,
  `postProcMarginalKL_comp_le`, `fiberCondResidual_le_of_comp`,
  `lintegral_klDiv_xdep_le_avgVariationalGap`: universal post-processing decomposition,
  sufficiency, coarsening, and $x$-dependent DPI.
- `Papers.arxiv_2605_18846.eventInd`, `binaryKL_event_le_avgVariationalGap`,
  `avgVariationalGap_eq_codebook_decomp`, `avgFreeEnergy_eq_codebook_four_terms`,
  `binaryKL_codebookAgreement_le_avgVariationalGap`: binary-event specialization
  (`thm:codebook-identity`, `cor:agreement`).
- `Papers.arxiv_2605_18846.one_sub_agreement_le_pinsker`,
  `one_sub_agreement_le_bretagnolleHuber`, `sqrt_one_sub_exp_neg_lt_pinsker`, `binaryKLUpper`,
  `one_sub_agreement_le_binaryKLUpper`, `binaryKLBisect`: explicit Pinsker, Bretagnolle–Huber,
  tightest binary-KL upper bound, and bisection.
- `Papers.arxiv_2605_18846.binaryKL_eq_avgVariationalGap_iff`, `eventJensenSlack_eq_zero_iff`,
  `neg_log_one_sub_le_avgVariationalGap_of_agreement_eq_one`: sharp DPI equality characterization
  and necessity of vanishing $\bar\eta_p$ for $\mathcal{A}=1$.

## Formalization Notes

See `Papers/arxiv_2605_18846/README.md#formalization-notes` (`cor:dpi-equality` when
$1 - \mathcal{A} = \bar\eta_p$).
-/

public section

namespace Papers.arxiv_2605_18846

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

/-! ### Section 4.1 & Appendix A.1: Universal Post-Processing Decomposition -/

section UniversalDecomposition

variable {𝓧 𝓩 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓨]

/-- Post-processed aggregate divergence $D_{\mathrm{KL}}(\bar q_T \Vert \bar p_T)$
(`thm:universal`). -/
noncomputable def postProcMarginalKL (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    (T : 𝓩 → 𝓨) : ℝ≥0∞ :=
  klDiv ((qEnc ∘ₘ pData).map T) ((pPost ∘ₘ pData).map T)

theorem postProcMarginalKL_def (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩) (T : 𝓩 → 𝓨) :
    postProcMarginalKL pData qEnc pPost T =
      klDiv ((qEnc ∘ₘ pData).map T) ((pPost ∘ₘ pData).map T) := by rfl

/-- Mixture Jensen slack $\mathcal{J}_T$ (`thm:universal`). -/
noncomputable def postProcJensenSlack (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    (T : 𝓩 → 𝓨) : ℝ≥0∞ :=
  (∫⁻ x, klDiv ((qEnc x).map T) ((pPost x).map T) ∂pData) - postProcMarginalKL pData qEnc pPost T

theorem postProcJensenSlack_def (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩) (T : 𝓩 → 𝓨) :
    postProcJensenSlack pData qEnc pPost T = (∫⁻ x, klDiv ((qEnc x).map T)
      ((pPost x).map T) ∂pData) - postProcMarginalKL pData qEnc pPost T := by rfl

/-- Average conditional fiber residual $\bar\rho_T$ along fibers of `T` (`thm:universal`). -/
noncomputable def fiberCondResidual [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    [IsMarkovKernel qEnc] [IsMarkovKernel pPost] (T : 𝓩 → 𝓨) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, klDiv (condFiberKernel qEnc T (x, y)) (condFiberKernel pPost T (x, y))
    ∂((qEnc x).map T) ∂pData

theorem fiberCondResidual_def [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    [IsMarkovKernel qEnc] [IsMarkovKernel pPost] (T : 𝓩 → 𝓨) :
    fiberCondResidual pData qEnc pPost T = ∫⁻ x, ∫⁻ y, klDiv (condFiberKernel qEnc T (x, y))
      (condFiberKernel pPost T (x, y)) ∂((qEnc x).map T) ∂pData := by rfl

/-- Real-valued post-processed aggregate divergence. -/
noncomputable def postProcMarginalKLReal (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    (T : 𝓩 → 𝓨) : ℝ := (postProcMarginalKL pData qEnc pPost T).toReal

theorem postProcMarginalKLReal_def (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    (T : 𝓩 → 𝓨) :
    postProcMarginalKLReal pData qEnc pPost T =
      (postProcMarginalKL pData qEnc pPost T).toReal := by rfl

/-- Real-valued mixture Jensen slack. -/
noncomputable def postProcJensenSlackReal (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    (T : 𝓩 → 𝓨) : ℝ := (postProcJensenSlack pData qEnc pPost T).toReal

theorem postProcJensenSlackReal_def (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    (T : 𝓩 → 𝓨) :
    postProcJensenSlackReal pData qEnc pPost T =
      (postProcJensenSlack pData qEnc pPost T).toReal := by rfl

/-- Real-valued conditional fiber residual. -/
noncomputable def fiberCondResidualReal [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    [IsMarkovKernel qEnc] [IsMarkovKernel pPost] (T : 𝓩 → 𝓨) : ℝ :=
  (fiberCondResidual pData qEnc pPost T).toReal

theorem fiberCondResidualReal_def [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    [IsMarkovKernel qEnc] [IsMarkovKernel pPost] (T : 𝓩 → 𝓨) :
    fiberCondResidualReal pData qEnc pPost T =
      (fiberCondResidual pData qEnc pPost T).toReal := by rfl

/-- Mixture Jensen inequality (`eq:jensen-T`):
`postProcMarginalKL ≤ ∫⁻ x, klDiv (q_T x) (p_T x)`. -/
theorem postProcMarginalKL_le_lintegral (pData : Measure 𝓧) [IsFiniteMeasure pData]
    (qEnc pPost : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] [IsMarkovKernel pPost]
    {T : 𝓩 → 𝓨} (hT : Measurable T) [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨] :
    postProcMarginalKL pData qEnc pPost T ≤
      ∫⁻ x, klDiv ((qEnc x).map T) ((pPost x).map T) ∂pData := by
  rw [postProcMarginalKL_def, Measure.map_comp pData qEnc hT, Measure.map_comp pData pPost hT]
  have := Kernel.IsMarkovKernel.map qEnc hT; have := Kernel.IsMarkovKernel.map pPost hT
  simpa only [Kernel.map_apply _ hT] using
    klDiv_comp_le_lintegral_klDiv pData (qEnc.map T) (pPost.map T)

/-- Real-valued Jensen slack equals the difference of expectations when finite (`eq:JT-def`). -/
theorem postProcJensenSlackReal_eq_sub (pData : Measure 𝓧) [IsFiniteMeasure pData]
    (qEnc pPost : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] [IsMarkovKernel pPost]
    {T : 𝓩 → 𝓨} (hT : Measurable T) [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (hfin : (∫⁻ x, klDiv ((qEnc x).map T) ((pPost x).map T) ∂pData) ≠ ⊤) :
    postProcJensenSlackReal pData qEnc pPost T =
      (∫⁻ x, klDiv ((qEnc x).map T) ((pPost x).map T) ∂pData).toReal -
        postProcMarginalKLReal pData qEnc pPost T := by
  rw [postProcJensenSlackReal_def, postProcJensenSlack_def, postProcMarginalKLReal_def,
    ENNReal.toReal_sub_of_le (postProcMarginalKL_le_lintegral pData qEnc pPost hT) hfin]

/-- Reverse-conditional representation of `postProcJensenSlack` on nonempty standard Borel `𝓧`. -/
theorem postProcJensenSlack_eq_lintegral_reverseCond (pData : Measure 𝓧) [IsFiniteMeasure pData]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] (qEnc pPost : Kernel 𝓧 𝓩)
    [IsMarkovKernel qEnc] [IsMarkovKernel pPost] {T : 𝓩 → 𝓨} (hT : Measurable T)
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (hfin : postProcMarginalKL pData qEnc pPost T ≠ ⊤) :
    postProcJensenSlack pData qEnc pPost T =
      ∫⁻ y, klDiv (((pData ⊗ₘ (qEnc.map T)).map Prod.swap).condKernel y)
        (((pData ⊗ₘ (pPost.map T)).map Prod.swap).condKernel y) ∂((qEnc ∘ₘ pData).map T) := by
  have := Kernel.IsMarkovKernel.map qEnc hT; have := Kernel.IsMarkovKernel.map pPost hT
  have hid := lintegral_klDiv_eq_klDiv_comp_add_lintegral pData (qEnc.map T) (pPost.map T)
  simp_rw [Kernel.map_apply _ hT, ← Measure.map_comp _ _ hT, ← postProcMarginalKL_def] at hid
  rw [postProcJensenSlack_def, hid, ENNReal.add_sub_cancel_left hfin]

/-- Pointwise post-processing decomposition (`eq:pointwise-T-decomp`). -/
theorem pointwise_variationalGap_decomp [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] (qEnc pPost : Kernel 𝓧 𝓩)
    [IsMarkovKernel qEnc] [IsMarkovKernel pPost] {T : 𝓩 → 𝓨} (hT : Measurable T) (x : 𝓧) :
    variationalGap qEnc pPost x = klDiv ((qEnc x).map T) ((pPost x).map T) +
      ∫⁻ y, klDiv (condFiberKernel qEnc T (x, y)) (condFiberKernel pPost T (x, y))
        ∂((qEnc x).map T) :=
  variationalGap_def qEnc pPost x ▸ klDiv_kernel_eq_klDiv_map_add_lintegral qEnc pPost hT x

/-- **Universal post-processing decomposition** (`thm:universal`, `eq:universal-identity`):
$\bar\Delta = D_{\mathrm{KL}}(\bar q_T \Vert \bar p_T) + \mathcal{J}_T + \bar\rho_T$. -/
theorem avgVariationalGap_eq_universal_decomp [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pData : Measure 𝓧) [IsFiniteMeasure pData]
    (qEnc pPost : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] [IsMarkovKernel pPost]
    {T : 𝓩 → 𝓨} (hT : Measurable T) :
    avgVariationalGap pData qEnc pPost =
      postProcMarginalKL pData qEnc pPost T + postProcJensenSlack pData qEnc pPost T +
        fiberCondResidual pData qEnc pPost T := by
  have := Kernel.IsMarkovKernel.map qEnc hT; have := Kernel.IsMarkovKernel.map pPost hT
  have hm1 : Measurable fun x ↦ klDiv ((qEnc x).map T) ((pPost x).map T) := by
    simpa only [Kernel.map_apply _ hT] using Kernel.measurable_klDiv (qEnc.map T) (pPost.map T)
  rw [avgVariationalGap_def,
    show (fun x ↦ variationalGap qEnc pPost x) = _ from
      funext (pointwise_variationalGap_decomp qEnc pPost hT),
    lintegral_add_left hm1, ← fiberCondResidual_def,
    ← add_tsub_cancel_of_le (postProcMarginalKL_le_lintegral pData qEnc pPost hT),
    ← postProcJensenSlack_def]

/-- Real-valued universal post-processing decomposition when $\bar\Delta < \infty$. -/
theorem avgVariationalGapReal_eq_universal_decomp
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pData : Measure 𝓧) [IsFiniteMeasure pData]
    (qEnc pPost : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] [IsMarkovKernel pPost]
    {T : 𝓩 → 𝓨} (hT : Measurable T) (hfin : avgVariationalGap pData qEnc pPost ≠ ⊤) :
    avgVariationalGapReal pData qEnc pPost =
      postProcMarginalKLReal pData qEnc pPost T + postProcJensenSlackReal pData qEnc pPost T +
        fiberCondResidualReal pData qEnc pPost T := by
  have hdec := avgVariationalGap_eq_universal_decomp pData qEnc pPost hT
  have h12 := ne_top_of_le_ne_top hfin (hdec ▸ le_self_add)
  rw [avgVariationalGapReal_def, hdec,
    ENNReal.toReal_add h12 (ne_top_of_le_ne_top hfin (hdec ▸ le_add_self)),
    ENNReal.toReal_add (ne_top_of_le_ne_top h12 le_self_add)
      (ne_top_of_le_ne_top h12 le_add_self),
    postProcMarginalKLReal_def, postProcJensenSlackReal_def, fiberCondResidualReal_def]

/-- Sufficient-statistic characterization (`sec:cert-scope`): $\bar\rho_T = 0$ iff conditional
fiber kernels agree almost everywhere. -/
theorem fiberCondResidual_eq_zero_iff [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    [IsMarkovKernel qEnc] [IsMarkovKernel pPost] {T : 𝓩 → 𝓨} (hT : Measurable T) :
    fiberCondResidual pData qEnc pPost T = 0 ↔
      ∀ᵐ x ∂pData, ∀ᵐ y ∂((qEnc x).map T),
        condFiberKernel qEnc T (x, y) = condFiberKernel pPost T (x, y) := by
  have hmx (x : 𝓧) : Measurable fun y ↦
      klDiv (condFiberKernel qEnc T (x, y)) (condFiberKernel pPost T (x, y)) :=
    (Kernel.measurable_klDiv (condFiberKernel qEnc T) (condFiberKernel pPost T)).comp
      measurable_prodMk_left
  rw [fiberCondResidual_def,
    lintegral_eq_zero_iff (measurable_lintegral_klDiv_condFiberKernel _ _ hT)]
  exact ⟨fun h ↦ h.mono fun x hx ↦ ((lintegral_eq_zero_iff (hmx x)).mp hx).mono
    fun y hy ↦ klDiv_eq_zero_iff.mp hy, fun h ↦ h.mono fun x hx ↦
    (lintegral_eq_zero_iff (hmx x)).mpr (hx.mono fun y hy ↦ klDiv_eq_zero_iff.mpr hy)⟩

/-- Data-processing equality for `T`: under finite pointwise pushed KL,
$\bar\Delta = \mathbb{E}_x[D_{\mathrm{KL}}(q_T(\cdot \mid x) \Vert p_T(\cdot \mid x))]$ iff `T`
is sufficient a.e. -/
theorem avgVariationalGap_eq_lintegral_map_iff [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pData : Measure 𝓧) [IsFiniteMeasure pData]
    (qEnc pPost : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] [IsMarkovKernel pPost]
    {T : 𝓩 → 𝓨} (hT : Measurable T)
    (hfin : (∫⁻ x, klDiv ((qEnc x).map T) ((pPost x).map T) ∂pData) ≠ ⊤) :
    avgVariationalGap pData qEnc pPost = ∫⁻ x, klDiv ((qEnc x).map T) ((pPost x).map T) ∂pData ↔
      ∀ᵐ x ∂pData, ∀ᵐ y ∂((qEnc x).map T),
        condFiberKernel qEnc T (x, y) = condFiberKernel pPost T (x, y) := by
  have hdec := avgVariationalGap_eq_universal_decomp pData qEnc pPost hT
  rw [postProcJensenSlack_def,
    add_tsub_cancel_of_le (postProcMarginalKL_le_lintegral pData qEnc pPost hT)] at hdec
  rw [hdec]
  nth_rw 2 [← add_zero (∫⁻ x, klDiv ((qEnc x).map T) ((pPost x).map T) ∂pData)]
  rw [ENNReal.add_right_inj hfin, fiberCondResidual_eq_zero_iff pData qEnc pPost hT]

/-- Coarsening hierarchy (`sec:cert-scope`), part 1: composing `T` with `f` contracts the
marginal KL term. -/
theorem postProcMarginalKL_comp_le {𝓦 : Type*} [MeasurableSpace 𝓦]
    (pData : Measure 𝓧) [IsFiniteMeasure pData] (qEnc pPost : Kernel 𝓧 𝓩)
    [IsMarkovKernel qEnc] [IsMarkovKernel pPost] {T : 𝓩 → 𝓨} {f : 𝓨 → 𝓦}
    (hT : Measurable T) (hf : Measurable f) :
    postProcMarginalKL pData qEnc pPost (f ∘ T) ≤ postProcMarginalKL pData qEnc pPost T := by
  rw [postProcMarginalKL_def, postProcMarginalKL_def, ← Measure.map_map hf hT,
    ← Measure.map_map hf hT]
  exact klDiv_map_le _ _ hf

/-- Coarsening hierarchy (`sec:cert-scope`), part 2: under finite pointwise pushed KL along `T`,
coarsening `S = f ∘ T` increases the within-fiber residual $\bar\rho_T \le \bar\rho_{f \circ T}$.
-/
theorem fiberCondResidual_le_of_comp {𝓦 : Type*} [MeasurableSpace 𝓦]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓦]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩] (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    [IsMarkovKernel qEnc] [IsMarkovKernel pPost] {T : 𝓩 → 𝓨} {f : 𝓨 → 𝓦}
    (hT : Measurable T) (hf : Measurable f)
    (hfin : ∀ᵐ x ∂pData, klDiv ((qEnc x).map T) ((pPost x).map T) ≠ ⊤) :
    fiberCondResidual pData qEnc pPost T ≤ fiberCondResidual pData qEnc pPost (f ∘ T) := by
  rw [fiberCondResidual_def, fiberCondResidual_def]
  refine lintegral_mono_ae (hfin.mono fun x hx ↦ (ENNReal.add_le_add_iff_left hx).mp ?_)
  have hd : klDiv ((qEnc x).map (f ∘ T)) ((pPost x).map (f ∘ T)) ≤
      klDiv ((qEnc x).map T) ((pPost x).map T) := by
    rw [← Measure.map_map hf hT, ← Measure.map_map hf hT]; exact klDiv_map_le _ _ hf
  exact (pointwise_variationalGap_decomp qEnc pPost hT x).symm.trans_le
    ((pointwise_variationalGap_decomp qEnc pPost (hf.comp hT) x).trans_le (add_le_add hd le_rfl))

/-- Pointwise disintegration identity for an $x$-dependent map `T : 𝓧 → 𝓩 → 𝓨`. -/
theorem variationalGap_eq_xdep_decomp [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (qEnc pPost : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] [IsMarkovKernel pPost]
    {T : 𝓧 → 𝓩 → 𝓨} (hT : ∀ x, Measurable (T x)) (x : 𝓧) :
    variationalGap qEnc pPost x = klDiv ((qEnc x).map (T x)) ((pPost x).map (T x)) +
      ∫⁻ y, klDiv (((qEnc x).map fun z ↦ (T x z, z)).condKernel y)
        (((pPost x).map fun z ↦ (T x z, z)).condKernel y) ∂((qEnc x).map (T x)) :=
  variationalGap_def qEnc pPost x ▸ klDiv_eq_klDiv_map_add_lintegral_condKernel _ _ (hT x)

/-- Averaged DPI bound for an $x$-dependent map `T : 𝓧 → 𝓩 → 𝓨` (`sec:cert-scope`). -/
theorem lintegral_klDiv_xdep_le_avgVariationalGap (pData : Measure 𝓧) (qEnc pPost : Kernel 𝓧 𝓩)
    [IsMarkovKernel qEnc] [IsMarkovKernel pPost] {T : 𝓧 → 𝓩 → 𝓨}
    (hT : ∀ x, Measurable (T x)) :
    ∫⁻ x, klDiv ((qEnc x).map (T x)) ((pPost x).map (T x)) ∂pData ≤
      avgVariationalGap pData qEnc pPost := by
  rw [avgVariationalGap_def]
  exact lintegral_mono fun x ↦ by rw [variationalGap_def]; exact klDiv_map_le _ _ (hT x)

end UniversalDecomposition

/-! ### Section 4.2 & Appendix A.2: Specialization to Binary Events & Disagreement -/

section CodebookSpecialization

/-- Binary indicator `eventInd E z = decide (z ∈ E)` (`sec:codebook-specialization`). -/
noncomputable def eventInd {𝓩 : Type*} (E : Set 𝓩) (z : 𝓩) : Bool := by
  classical exact decide (z ∈ E)

theorem eventInd_def {𝓩 : Type*} (E : Set 𝓩) (z : 𝓩) :
    eventInd E z = (by classical exact decide (z ∈ E)) := by rfl

@[simp] theorem eventInd_true_iff {𝓩 : Type*} (E : Set 𝓩) (z : 𝓩) :
    eventInd E z = true ↔ z ∈ E := by classical simp [eventInd_def]

@[simp] theorem eventInd_false_iff {𝓩 : Type*} (E : Set 𝓩) (z : 𝓩) :
    eventInd E z = false ↔ z ∉ E := by classical simp [eventInd_def]

variable {𝓧 𝓩 𝓚 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓚]

/-- The binary event indicator `eventInd E` is measurable whenever `E` is measurable. -/
lemma measurable_eventInd {E : Set 𝓩} (hE : MeasurableSet E) : Measurable (eventInd E) := by
  classical
  have : eventInd E = fun z ↦ if z ∈ E then true else false := by
    ext z; by_cases hz : z ∈ E <;> simp [hz]
  exact this ▸ Measurable.ite hE measurable_const measurable_const

/-- Pushforward of any probability measure `μ` under `eventInd E` is `bernoulliMeasure` with
parameter `μ.real E`. -/
theorem map_eventInd_eq_bernoulliMeasure (μ : Measure 𝓩) [IsProbabilityMeasure μ]
    {E : Set 𝓩} (hE : MeasurableSet E) :
    μ.map (eventInd E) = bernoulliMeasure true false ⟨μ.real E, ⟨measureReal_nonneg,
      measureReal_le_one⟩⟩ := by
  rw [Measure.ext_iff_singleton]; have hm := measurable_eventInd hE
  rintro (_ | _)
  · rw [Measure.map_apply hm (measurableSet_singleton false),
      (by ext z; simp : eventInd E ⁻¹' {false} = Eᶜ),
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
      ← ENNReal.ofReal_toReal (measure_ne_top μ Eᶜ), ← ENNReal.ofReal_coe_nnreal]
    congr 1; exact probReal_compl_eq_one_sub hE
  · rw [Measure.map_apply hm (measurableSet_singleton true),
      (by ext z; simp : eventInd E ⁻¹' {true} = E),
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      ← ENNReal.ofReal_toReal (measure_ne_top μ E), ← ENNReal.ofReal_coe_nnreal]; rfl

/-- General event binary-KL bound (`cor:agreement`):
$d_{\mathrm{bin}}(\Pr_{\bar q}[E] \Vert \Pr_{\bar p}[E]) \le \bar\Delta$. -/
theorem binaryKL_event_le_avgVariationalGap (pData : Measure 𝓧) [IsProbabilityMeasure pData]
    (qEnc pPost : Kernel 𝓧 𝓩) [IsMarkovKernel qEnc] [IsMarkovKernel pPost]
    {E : Set 𝓩} (hE : MeasurableSet E) :
    binaryKL ⟨(qEnc ∘ₘ pData).real E, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
      ⟨(pPost ∘ₘ pData).real E, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ ≤
      avgVariationalGap pData qEnc pPost := by
  have hm := measurable_eventInd hE
  have := Kernel.IsMarkovKernel.map qEnc hm; have := Kernel.IsMarkovKernel.map pPost hm
  rw [binaryKL_def, ← map_eventInd_eq_bernoulliMeasure (qEnc ∘ₘ pData) hE,
    ← map_eventInd_eq_bernoulliMeasure (pPost ∘ₘ pData) hE,
    Measure.map_comp pData qEnc hm, Measure.map_comp pData pPost hm]
  refine (klDiv_comp_le_lintegral_klDiv pData _ _).trans (by
    rw [avgVariationalGap_def]; exact lintegral_mono fun x ↦ by
      rw [Kernel.map_apply _ hm, Kernel.map_apply _ hm, variationalGap_def]
      exact klDiv_map_le (qEnc x) (pPost x) hm)

/-- Disagreement-event Jensen slack $\mathcal{J}_E$ (`thm:codebook-identity`). -/
noncomputable def eventJensenSlack (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : ℝ≥0∞ :=
  postProcJensenSlack sys.pData sys.qEnc sys.pPost (eventInd (disagreeSet sys.cEnc sys.cDec))

theorem eventJensenSlack_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    eventJensenSlack sys = postProcJensenSlack sys.pData sys.qEnc sys.pPost
      (eventInd (disagreeSet sys.cEnc sys.cDec)) := by rfl

/-- Real-valued disagreement-event Jensen slack $\mathcal{J}_E$. -/
noncomputable def eventJensenSlackReal (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : ℝ :=
  (eventJensenSlack sys).toReal

theorem eventJensenSlackReal_def (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    eventJensenSlackReal sys = (eventJensenSlack sys).toReal := by rfl

/-- Disagreement-event conditional fiber residual $\bar\rho_E$ (`thm:codebook-identity`). -/
noncomputable def eventFiberResidual [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : ℝ≥0∞ :=
  have := sys.qEnc_markov; have := sys.pPost_markov
  fiberCondResidual sys.pData sys.qEnc sys.pPost (eventInd (disagreeSet sys.cEnc sys.cDec))

theorem eventFiberResidual_def [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    eventFiberResidual sys = @fiberCondResidual _ _ _ _ _ _ inferInstance inferInstance _
      sys.pData sys.qEnc sys.pPost sys.qEnc_markov sys.pPost_markov
      (eventInd (disagreeSet sys.cEnc sys.cDec)) := by rfl

/-- Real-valued disagreement-event conditional fiber residual $\bar\rho_E$. -/
noncomputable def eventFiberResidualReal [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) : ℝ := (eventFiberResidual sys).toReal

theorem eventFiberResidualReal_def [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    eventFiberResidualReal sys = (eventFiberResidual sys).toReal := by rfl

section DisagreeFacts

variable [MeasurableSingletonClass 𝓚] [Countable 𝓚]

private lemma aggEncoder_real_disagree (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    (sys.qEnc ∘ₘ sys.pData).real (disagreeSet sys.cEnc sys.cDec) = 1 - codebookAgreement sys := by
  rw [← aggEncoder_def, ← interCodeInterference_def, interCodeInterference_eq_one_sub]

private lemma aggModelPosterior_real_disagree (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    (sys.pPost ∘ₘ sys.pData).real (disagreeSet sys.cEnc sys.cDec) = avgModelDisagree sys := by
  rw [← aggModelPosterior_def, avgModelDisagree_eq_aggModelPosterior]

/-- The complement of codebook agreement `1 - codebookAgreement sys` lies in `[0, 1]`. -/
lemma one_sub_agreement_mem_Icc (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    1 - codebookAgreement sys ∈ Set.Icc (0 : ℝ) 1 :=
  avgEncoderDisagree_eq_one_sub_agreement sys ▸ avgEncoderDisagree_mem_Icc sys

/-- Post-processing marginal KL for the disagreement indicator equals the binary KL divergence
between `1 - codebookAgreement sys` and `avgModelDisagree sys`. -/
lemma postProcMarginalKL_disagree_eq_binaryKL (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    postProcMarginalKL sys.pData sys.qEnc sys.pPost (eventInd (disagreeSet sys.cEnc sys.cDec)) =
      binaryKL ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
        ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ := by
  have := isProbabilityMeasure_aggEncoder sys; have := isProbabilityMeasure_aggModelPosterior sys
  have hE := measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec
  rw [postProcMarginalKL_def, ← aggEncoder_def, ← aggModelPosterior_def,
    map_eventInd_eq_bernoulliMeasure (aggEncoder sys) hE,
    map_eventInd_eq_bernoulliMeasure (aggModelPosterior sys) hE, binaryKL_def]
  congr 2 <;> apply Subtype.ext <;> simp [aggEncoder_def, aggModelPosterior_def,
    aggEncoder_real_disagree, aggModelPosterior_real_disagree]

/-- **Codebook disagreement decomposition** (`thm:codebook-identity`, `eq:main-identity`):
$\bar\Delta = d_{\mathrm{bin}}(1 - \mathcal{A} \Vert \bar\eta_p) + \mathcal{J}_E + \bar\rho_E$. -/
theorem avgVariationalGap_eq_codebook_decomp [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    avgVariationalGap sys.pData sys.qEnc sys.pPost =
      binaryKL ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
        ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ +
        eventJensenSlack sys + eventFiberResidual sys := by
  have := sys.pData_prob; have := sys.qEnc_markov; have := sys.pPost_markov
  have hm := measurable_eventInd
    (measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec)
  rw [avgVariationalGap_eq_universal_decomp sys.pData sys.qEnc sys.pPost hm,
    postProcMarginalKL_disagree_eq_binaryKL, eventJensenSlack_def, eventFiberResidual_def]

/-- Real-valued codebook disagreement decomposition (`thm:codebook-identity`). -/
theorem avgVariationalGapReal_eq_codebook_decomp [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    avgVariationalGapReal sys.pData sys.qEnc sys.pPost =
      (binaryKL ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
        ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩).toReal +
        eventJensenSlackReal sys + eventFiberResidualReal sys := by
  have := sys.pData_prob; have := sys.qEnc_markov; have := sys.pPost_markov
  have hm := measurable_eventInd
    (measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec)
  have h := avgVariationalGapReal_eq_universal_decomp sys.pData sys.qEnc sys.pPost hm hfin
  rwa [postProcMarginalKLReal_def, postProcMarginalKL_disagree_eq_binaryKL,
    postProcJensenSlackReal_def, ← eventJensenSlack_def,
    fiberCondResidualReal_def, ← eventFiberResidual_def] at h

/-- **Four-term ELBO / free-energy decomposition** (`thm:codebook-identity`):
$\mathcal{F} = \mathcal{H}_x + d_{\mathrm{bin}}(1 - \mathcal{A} \Vert \bar\eta_p) +
\mathcal{J}_E + \bar\rho_E$. -/
theorem avgFreeEnergy_eq_codebook_four_terms [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) {pPrior : Measure 𝓩} {logLik : 𝓧 → 𝓩 → ℝ}
    {evidence : 𝓧 → ℝ} (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤)
    (hη : avgModelDisagree sys ∈ Set.Ioo (0 : ℝ) 1)
    (hintH : Integrable (fun x ↦ -Real.log (evidence x)) sys.pData)
    (hpt : ∀ᵐ x ∂sys.pData, elboFreeEnergy (sys.qEnc x) pPrior (logLik x) =
      -Real.log (evidence x) + (klDiv (sys.qEnc x) (sys.pPost x)).toReal) :
    ∫ x, elboFreeEnergy (sys.qEnc x) pPrior (logLik x) ∂sys.pData =
      (∫ x, -Real.log (evidence x) ∂sys.pData) +
        (binaryKLDiv (1 - codebookAgreement sys) (avgModelDisagree sys) +
          eventJensenSlackReal sys + eventFiberResidualReal sys) := by
  have := sys.qEnc_markov; have := sys.pPost_markov
  have hm_kl := Kernel.measurable_klDiv sys.qEnc sys.pPost
  have hfin' : ∫⁻ x, klDiv (sys.qEnc x) (sys.pPost x) ∂sys.pData ≠ ⊤ := by
    simpa only [avgVariationalGap_def, variationalGap_def] using hfin
  have hid := avgFreeEnergy_eq_dataEntropy_add_avgVariationalGap hintH
    (integrable_toReal_of_lintegral_ne_top hm_kl.aemeasurable hfin') hpt
  have hreal : ∫ x, (klDiv (sys.qEnc x) (sys.pPost x)).toReal ∂sys.pData =
      avgVariationalGapReal sys.pData sys.qEnc sys.pPost := by
    rw [avgVariationalGapReal_def, avgVariationalGap_def]; simp_rw [variationalGap_def]
    exact integral_toReal hm_kl.aemeasurable (ae_lt_top hm_kl hfin')
  rw [hid, hreal, avgVariationalGapReal_eq_codebook_decomp sys hfin,
    toReal_binaryKL_eq_binaryKLDiv _ hη.1 hη.2]

/-- **Binary-KL variational bound** (`cor:agreement`(b), `eq:bound`):
$d_{\mathrm{bin}}(1 - \mathcal{A} \Vert \bar\eta_p) \le \bar\Delta$. -/
theorem binaryKL_codebookAgreement_le_avgVariationalGap (sys : VAECodebookSystem 𝓧 𝓩 𝓚) :
    binaryKL ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
      ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ ≤
      avgVariationalGap sys.pData sys.qEnc sys.pPost := by
  have := sys.pData_prob; have := sys.qEnc_markov; have := sys.pPost_markov
  convert binaryKL_event_le_avgVariationalGap sys.pData sys.qEnc sys.pPost
    (measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec) using 2 <;>
    apply Subtype.ext <;> simp [aggEncoder_real_disagree, aggModelPosterior_real_disagree]

/-- Real-valued binary-KL variational bound when $\bar\eta_p \in (0, 1)$ and
$\bar\Delta < \infty$. -/
theorem binaryKLDiv_codebookAgreement_le_avgVariationalGapReal (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hη : avgModelDisagree sys ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    binaryKLDiv (1 - codebookAgreement sys) (avgModelDisagree sys) ≤
      avgVariationalGapReal sys.pData sys.qEnc sys.pPost := by
  have h := (toReal_binaryKL_eq_binaryKLDiv
    ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
    (q := ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩) hη.1 hη.2).symm
  rw [h, avgVariationalGapReal_def]
  exact ENNReal.toReal_mono hfin (binaryKL_codebookAgreement_le_avgVariationalGap sys)

/-- Zero-gap specialization (`cor:agreement`(a)): when $\bar\Delta = 0$,
$1 - \mathcal{A} = \bar\eta_p$. -/
theorem one_sub_codebookAgreement_eq_of_avgVariationalGap_eq_zero (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (h0 : avgVariationalGap sys.pData sys.qEnc sys.pPost = 0) :
    1 - codebookAgreement sys = avgModelDisagree sys := by
  have hle := binaryKL_codebookAgreement_le_avgVariationalGap sys
  rw [h0, nonpos_iff_eq_zero, binaryKL_eq_zero_iff] at hle
  exact congrArg Subtype.val hle

end DisagreeFacts

end CodebookSpecialization

/-! ### Appendix B.3: Explicit Bounds & Numerical Bisection -/

section ExplicitBounds

variable {𝓧 𝓩 𝓚 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓚]

section SystemBounds

variable [MeasurableSingletonClass 𝓚] [Countable 𝓚]

/-- **Pinsker explicit bound** (`cor:pinsker`):
$|1 - \mathcal{A} - \bar\eta_p| \le \sqrt{\bar\Delta / 2}$. -/
theorem abs_one_sub_agreement_sub_avgModelDisagree_le_pinsker (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    |1 - codebookAgreement sys - avgModelDisagree sys| ≤
      Real.sqrt (avgVariationalGapReal sys.pData sys.qEnc sys.pPost / 2) := by
  have hle := (ofReal_two_mul_sq_sub_le_binaryKL
    ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
    ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩).trans
    (binaryKL_codebookAgreement_le_avgVariationalGap sys)
  have hreal : 2 * (1 - codebookAgreement sys - avgModelDisagree sys) ^ 2 ≤
      avgVariationalGapReal sys.pData sys.qEnc sys.pPost :=
    avgVariationalGapReal_def sys.pData sys.qEnc sys.pPost ▸
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

/-- **Pinsker explicit upper bound** (`cor:pinsker`):
$1 - \mathcal{A} \le \bar\eta_p + \sqrt{\bar\Delta / 2}$. -/
theorem one_sub_agreement_le_pinsker (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    1 - codebookAgreement sys ≤ avgModelDisagree sys +
      Real.sqrt (avgVariationalGapReal sys.pData sys.qEnc sys.pPost / 2) := by
  linarith [le_abs_self (1 - codebookAgreement sys - avgModelDisagree sys),
    abs_one_sub_agreement_sub_avgModelDisagree_le_pinsker sys hfin]

/-- **Bretagnolle–Huber explicit bound** (`cor:bh`):
$1 - \mathcal{A} \le \bar\eta_p + \sqrt{1 - e^{-\bar\Delta}}$. -/
theorem one_sub_agreement_le_bretagnolleHuber (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    1 - codebookAgreement sys ≤ avgModelDisagree sys +
      Real.sqrt (1 - Real.exp (-avgVariationalGapReal sys.pData sys.qEnc sys.pPost)) := by
  set p : unitInterval := ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
  set q : unitInterval := ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩
  have hkl_le := binaryKL_codebookAgreement_le_avgVariationalGap sys
  have hkl_ne : klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (by rwa [← binaryKL_def])
  have hbh := one_sub_sqrt_one_sub_exp_le_measureReal_compl_add hkl_ne
    (measurableSet_singleton true)
  rw [(by ext b; cases b <;> simp : ({true}ᶜ : Set Bool) = {false}),
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
    at hbh
  have hreal_le : (klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q)).toReal ≤
      avgVariationalGapReal sys.pData sys.qEnc sys.pPost := by
    rw [← binaryKL_def, avgVariationalGapReal_def]; exact ENNReal.toReal_mono hfin hkl_le
  have := Real.sqrt_le_sqrt (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hreal_le)) 1)
  dsimp only [p, q] at hbh; linarith

/-- Comparison showing Bretagnolle–Huber refines Pinsker for large gaps ($\bar\Delta \ge 2$). -/
theorem sqrt_one_sub_exp_neg_lt_pinsker {δ : ℝ} (hδ : 2 ≤ δ) :
    1 - Real.exp (-δ) < δ / 2 ∧ Real.sqrt (1 - Real.exp (-δ)) < Real.sqrt (δ / 2) :=
  have h : 1 - Real.exp (-δ) < δ / 2 := by linarith [Real.exp_pos (-δ)]
  ⟨h, Real.sqrt_lt_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) h⟩

end SystemBounds

/-! ### Tightest binary-KL upper root and bisection (`cor:numerical-tightest`, `alg:bisection`) -/

/-- Tightest upper root $p^\star(q, \delta) = 1 - \mathrm{binaryKLMin}(1 - q, \delta)$ solving
$d_{\mathrm{bin}}(p^\star \Vert q) = \delta$ (`cor:numerical-tightest`). -/
noncomputable def binaryKLUpper (q δ : ℝ) : ℝ := 1 - binaryKLMin (1 - q) δ

theorem binaryKLUpper_def (q δ : ℝ) : binaryKLUpper q δ = 1 - binaryKLMin (1 - q) δ := by rfl

/-- The upper binary-KL root `binaryKLUpper q δ` is nonnegative. -/
lemma binaryKLUpper_nonneg (q δ : ℝ) : 0 ≤ binaryKLUpper q δ := by
  rw [binaryKLUpper_def]; linarith [binaryKLMin_le_one (1 - q) δ]

/-- The upper binary-KL root `binaryKLUpper q δ` is at most `1`. -/
lemma binaryKLUpper_le_one (q δ : ℝ) : binaryKLUpper q δ ≤ 1 := by
  rw [binaryKLUpper_def]; linarith [binaryKLMin_nonneg (1 - q) δ]

/-- For `q ∈ [0, 1]`, the upper binary-KL root `binaryKLUpper q δ` is at least `q`. -/
lemma self_le_binaryKLUpper {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : q ≤ binaryKLUpper q δ := by
  rw [binaryKLUpper_def]
  linarith [binaryKLMin_le_self (δ := δ) (sub_nonneg.mpr hq1) (sub_le_self 1 hq0)]

/-- When $-\log q \le \delta$ for `0 < q ≤ 1`, `binaryKLUpper q δ = 1`. -/
theorem binaryKLUpper_eq_one_of_neg_log_le {q δ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hδ : -Real.log q ≤ δ) : binaryKLUpper q δ = 1 := by
  rw [binaryKLUpper_def]
  rcases hq1.eq_or_lt with rfl | hq1'
  · simp [binaryKLMin_eq_zero_of_le_zero le_rfl]
  · rw [binaryKLMin_eq_zero_of_neg_log_le (sub_nonneg.mpr hq1'.le) (sub_lt_self 1 hq0)
      (by simpa only [sub_sub_cancel] using hδ), sub_zero]

/-- For `0 < q < 1` and `0 ≤ δ < -Real.log q`, there is a unique `p ∈ [q, 1]` solving
`binaryKL p q = ENNReal.ofReal δ`. -/
theorem existsUnique_binaryKL_upper_eq {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < -Real.log q) :
    ∃! p : ℝ, ∃ hp : p ∈ Set.Icc q 1,
      binaryKL ⟨p, hq0.le.trans hp.1, hp.2⟩ ⟨q, hq0.le, hq1.le⟩ = ENNReal.ofReal δ := by
  obtain ⟨r, ⟨hr, hkl⟩, huniq⟩ := existsUnique_binaryKL_eq_of_lt_neg_log (sub_pos.mpr hq1)
    (sub_lt_self 1 hq0) hδ0 (by simpa only [sub_sub_cancel] using hδ1)
  refine ⟨1 - r, ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩, fun p ⟨hp, hklp⟩ ↦ ?_⟩
  · rw [← binaryKL_symm]
    convert hkl using 2 <;> apply Subtype.ext <;> simp [unitInterval.coe_symm_eq]
  · rw [← binaryKL_symm ⟨p, hq0.le.trans hp.1, hp.2⟩ ⟨q, hq0.le, hq1.le⟩] at hklp
    linarith [huniq (1 - p) ⟨⟨sub_nonneg.mpr hp.2, sub_le_sub_left hp.1 1⟩, by
      convert hklp using 2 <;> apply Subtype.ext <;> simp [unitInterval.coe_symm_eq]⟩]

/-- In the interior regime `0 < q < 1` and `0 ≤ δ < -Real.log q`, `binaryKLUpper q δ` attains
`binaryKL (binaryKLUpper q δ) q = ENNReal.ofReal δ`. -/
theorem binaryKL_binaryKLUpper_eq {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < -Real.log q) :
    binaryKL ⟨binaryKLUpper q δ, binaryKLUpper_nonneg q δ, binaryKLUpper_le_one q δ⟩
      ⟨q, hq0.le, hq1.le⟩ = ENNReal.ofReal δ := by
  have h := binaryKL_binaryKLMin_eq (sub_pos.mpr hq1) (sub_lt_self 1 hq0) hδ0
    (by simpa only [sub_sub_cancel] using hδ1)
  rw [← binaryKL_symm]
  convert h using 2 <;> apply Subtype.ext <;> simp [unitInterval.coe_symm_eq, binaryKLUpper_def]

/-- **Tightest binary-KL upper bound** (`cor:numerical-tightest`): for finite variational gap,
$1 - \mathcal{A} \le p^\star(\bar\eta_p, \bar\Delta)$. -/
theorem one_sub_agreement_le_binaryKLUpper [MeasurableSingletonClass 𝓚] [Countable 𝓚]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    1 - codebookAgreement sys ≤ binaryKLUpper (avgModelDisagree sys)
      (avgVariationalGapReal sys.pData sys.qEnc sys.pPost) := by
  have hkl : binaryKL ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
      ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ ≤
      ENNReal.ofReal (avgVariationalGapReal sys.pData sys.qEnc sys.pPost) := by
    rw [avgVariationalGapReal_def, ENNReal.ofReal_toReal hfin]
    exact binaryKL_codebookAgreement_le_avgVariationalGap sys
  have hq : 1 - avgModelDisagree sys ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (avgModelDisagree_mem_Icc sys).2,
      sub_le_self 1 (avgModelDisagree_mem_Icc sys).1⟩
  have hc : codebookAgreement sys ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [(one_sub_agreement_mem_Icc sys).2],
      by linarith [(one_sub_agreement_mem_Icc sys).1]⟩
  have hmem : binaryKL ⟨codebookAgreement sys, hc⟩ ⟨1 - avgModelDisagree sys, hq⟩ ≤
      ENNReal.ofReal (avgVariationalGapReal sys.pData sys.qEnc sys.pPost) := by
    rw [← binaryKL_symm ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
      ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩] at hkl
    convert hkl using 2 <;> apply Subtype.ext <;> simp [unitInterval.coe_symm_eq]
  have hmin : binaryKLMin (1 - avgModelDisagree sys)
      (avgVariationalGapReal sys.pData sys.qEnc sys.pPost) ≤ codebookAgreement sys := by
    rw [binaryKLMin_def]; split_ifs
    exact csInf_le ⟨0, fun r ⟨hr, _⟩ ↦ hr.1⟩ ⟨hc, hmem⟩
  rw [binaryKLUpper_def]; linarith

/-- Sharpness of `binaryKLUpper` (`cor:numerical-tightest`): for `q ∈ (0, 1)` and
`0 ≤ δ < -Real.log q`, a two-state Bernoulli system attains equality. -/
theorem exists_vaeSystem_attaining_binaryKLUpper {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < -Real.log q) :
    ∃ sys : VAECodebookSystem Unit Bool (Fin 2),
      avgModelDisagree sys = q ∧
      avgVariationalGapReal sys.pData sys.qEnc sys.pPost = δ ∧
      1 - codebookAgreement sys = binaryKLUpper q δ := by
  let pS : unitInterval := ⟨binaryKLUpper q δ, binaryKLUpper_nonneg q δ, binaryKLUpper_le_one q δ⟩
  let qU : unitInterval := ⟨q, hq0.le, hq1.le⟩
  let sys : VAECodebookSystem Unit Bool (Fin 2) :=
    { pData := Measure.dirac (), qEnc := Kernel.const Unit (bernoulliMeasure true false pS)
      pPost := Kernel.const Unit (bernoulliMeasure true false qU)
      cEnc := fun b ↦ if b then 1 else 0, cDec := fun _ ↦ 0
      pData_prob := inferInstance, qEnc_markov := inferInstance, pPost_markov := inferInstance
      measurable_cEnc := measurable_of_countable _, measurable_cDec := measurable_const }
  have hcomp (μ : Measure Bool) : (Kernel.const Unit μ) ∘ₘ Measure.dirac () = μ := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_dirac, Kernel.const_apply]
  have hdis : disagreeSet sys.cEnc sys.cDec = {true} := by ext b; cases b <;> simp [sys]
  have hagr : agreeSet sys.cEnc sys.cDec = {false} := by ext b; cases b <;> simp [sys]
  refine ⟨sys, ?_, ?_, ?_⟩
  · rw [avgModelDisagree_def, show perExampleModelDisagree sys = fun _ ↦ q from funext fun _ ↦ by
      rw [perExampleModelDisagree_def, hdis]; dsimp only [sys]
      rw [Kernel.const_apply, bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton true) rfl (by simp)],
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  · rw [avgVariationalGapReal_def, avgVariationalGap_def]
    simp only [variationalGap_def, sys, Kernel.const_apply, lintegral_dirac]
    rw [← binaryKL_def, binaryKL_binaryKLUpper_eq hq0 hq1 hδ0 hδ1, ENNReal.toReal_ofReal hδ0]
  · have hA : codebookAgreement sys = 1 - binaryKLUpper q δ := by
      rw [codebookAgreement_def, aggEncoder_def, hagr]; dsimp only [sys]
      rw [hcomp, bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
        (by simp) rfl]
    linarith

private lemma strictMonoOn_binaryKLDiv_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMonoOn (fun p ↦ binaryKLDiv p q) (Set.Icc q 1) := by
  have heq : (fun p ↦ binaryKLDiv p q) = fun p ↦ p * Real.log p + (1 - p) * Real.log (1 - p) -
      p * Real.log q - (1 - p) * Real.log (1 - q) := by
    ext p; rw [binaryKLDiv_def]
    by_cases hp0 : p = 0; · simp [hp0]
    · by_cases hp1 : p = 1; · simp [hp1]
      · rw [Real.log_div hp0 hq0.ne',
          Real.log_div (sub_ne_zero.mpr (Ne.symm hp1)) (sub_pos.mpr hq1).ne']; ring
  refine strictMonoOn_of_deriv_pos (convex_Icc q 1) (by rw [heq]; fun_prop) fun p hp ↦ ?_
  rw [interior_Icc] at hp
  have hd : HasDerivAt (fun x ↦ binaryKLDiv x q)
      (Real.log p - Real.log (1 - p) - Real.log q + Real.log (1 - q)) p := by
    rw [heq]
    have hcomb := (((Real.hasDerivAt_mul_log (hq0.trans hp.1).ne').add
      ((Real.hasDerivAt_mul_log (sub_pos.mpr hp.2).ne').comp p
        ((hasDerivAt_id p).const_sub 1))).sub
      ((hasDerivAt_id p).mul_const (Real.log q))).sub
      (((hasDerivAt_id p).const_sub 1).mul_const (Real.log (1 - q)))
    have hfun : (fun x ↦ x * Real.log x + (1 - x) * Real.log (1 - x) - x * Real.log q -
        (1 - x) * Real.log (1 - q)) = (fun x ↦ x * Real.log x) +
        (fun x ↦ x * Real.log x) ∘ HSub.hSub 1 - (fun y ↦ id y * Real.log q) -
        (fun y ↦ (1 - id y) * Real.log (1 - q)) := by ext x; simp [Function.comp_def]
    exact hfun ▸ hcomb.congr_deriv (by ring)
  rw [hd.deriv]
  linarith [Real.log_lt_log hq0 hp.1, Real.log_lt_log (sub_pos.mpr hp.2) (sub_lt_sub_left hp.1 1)]

/-- One step of bisection on `[lo, hi] ⊆ [q, 1]` for `binaryKLUpper q δ` (`alg:bisection`). -/
noncomputable def binaryKLBisectStep (q δ : ℝ) (ih : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (ih.1 + ih.2) / 2
  by classical exact if binaryKLDiv mid q ≤ δ then (mid, ih.2) else (ih.1, mid)

theorem binaryKLBisectStep_def (q δ : ℝ) (ih : ℝ × ℝ) :
    binaryKLBisectStep q δ ih =
      let mid := (ih.1 + ih.2) / 2
      (by classical exact if binaryKLDiv mid q ≤ δ then (mid, ih.2) else (ih.1, mid)) := by rfl

/-- `n` iterations of bisection starting at `(q, 1)` (`alg:bisection`). -/
noncomputable def binaryKLBisect (q δ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (q, 1)
  | n + 1 => binaryKLBisectStep q δ (binaryKLBisect q δ n)

@[simp] theorem binaryKLBisect_zero (q δ : ℝ) : binaryKLBisect q δ 0 = (q, 1) := by rfl

@[simp] theorem binaryKLBisect_succ (q δ : ℝ) (n : ℕ) :
    binaryKLBisect q δ (n + 1) = binaryKLBisectStep q δ (binaryKLBisect q δ n) := by rfl

/-- Exact interval width after `n` bisection steps (`alg:bisection`). -/
theorem binaryKLBisect_width (q δ : ℝ) : ∀ n : ℕ,
    (binaryKLBisect q δ n).2 - (binaryKLBisect q δ n).1 = (1 - q) / 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [binaryKLBisect_succ, binaryKLBisectStep_def]; dsimp only
    have ih := binaryKLBisect_width q δ n
    have hpow : (1 - q) / 2 ^ (n + 1) = ((1 - q) / 2 ^ n) / 2 := by rw [pow_succ]; ring
    split_ifs <;> linarith

/-- Loop invariant for `binaryKLBisect` (`alg:bisection`): for `0 < q < 1` and `0 ≤ δ`, every
step maintains `q ≤ lo ≤ binaryKLUpper q δ ≤ hi ≤ 1`. -/
theorem binaryKLBisect_bounds {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 ≤ δ) :
    ∀ n : ℕ, q ≤ (binaryKLBisect q δ n).1 ∧ (binaryKLBisect q δ n).1 ≤ binaryKLUpper q δ ∧
      binaryKLUpper q δ ≤ (binaryKLBisect q δ n).2 ∧ (binaryKLBisect q δ n).2 ≤ 1
  | 0 => ⟨le_rfl, self_le_binaryKLUpper hq0.le hq1.le, binaryKLUpper_le_one q δ, le_rfl⟩
  | n + 1 => by
    obtain ⟨hql, hlp, hph, hh1⟩ := binaryKLBisect_bounds hq0 hq1 hδ n
    let mid := ((binaryKLBisect q δ n).1 + (binaryKLBisect q δ n).2) / 2
    have hmid : mid ∈ Set.Icc q 1 := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    rw [binaryKLBisect_succ, binaryKLBisectStep_def]; dsimp only
    rcases le_or_gt (-Real.log q) δ with hlog | hlog
    · have hm := (strictMonoOn_binaryKLDiv_left hq0 hq1).monotoneOn hmid ⟨hq1.le, le_rfl⟩ hmid.2
      rw [binaryKLDiv_one_left] at hm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hm.trans hlog) h]
      exact ⟨hmid.1, (binaryKLUpper_eq_one_of_neg_log_le hq0 hq1.le hlog) ▸ hmid.2, hph, hh1⟩
    · have hpStar : binaryKLUpper q δ ∈ Set.Icc q 1 :=
        ⟨self_le_binaryKLUpper hq0.le hq1.le, binaryKLUpper_le_one q δ⟩
      have hdiv_eq : binaryKLDiv (binaryKLUpper q δ) q = δ := by
        have heq := toReal_binaryKL_eq_binaryKLDiv
          ⟨binaryKLUpper q δ, binaryKLUpper_nonneg q δ, binaryKLUpper_le_one q δ⟩
          (q := ⟨q, hq0.le, hq1.le⟩) hq0 hq1
        dsimp only at heq
        rw [← heq, binaryKL_binaryKLUpper_eq hq0 hq1 hδ hlog, ENNReal.toReal_ofReal hδ]
      split_ifs with hcond
      · exact ⟨hmid.1, ((strictMonoOn_binaryKLDiv_left hq0 hq1).le_iff_le hmid hpStar).mp
          (hdiv_eq.symm ▸ hcond), hph, hh1⟩
      · push Not at hcond
        exact ⟨hql, hlp, (((strictMonoOn_binaryKLDiv_left hq0 hq1).lt_iff_lt hpStar hmid).mp
          (hdiv_eq.symm ▸ hcond)).le, hmid.2⟩

/-- Explicit error bound for the lower endpoint of `binaryKLBisect`. -/
theorem abs_binaryKLBisect_fst_sub_le {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 ≤ δ)
    (n : ℕ) : |(binaryKLBisect q δ n).1 - binaryKLUpper q δ| ≤ (1 - q) / 2 ^ n := by
  obtain ⟨_, hlp, hph, _⟩ := binaryKLBisect_bounds hq0 hq1 hδ n
  rw [abs_sub_le_iff]; constructor <;> linarith [binaryKLBisect_width q δ n]

end ExplicitBounds

/-! ### Appendix B.4: DPI Equality Conditions & Necessity of Vanishing $\bar\eta_p$ -/

section EqualityAndNecessity

variable {𝓧 𝓩 𝓚 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓚]
  [MeasurableSingletonClass 𝓚] [Countable 𝓚]

/-- **DPI equality characterization** (`cor:dpi-equality`), part 1: under finite variational gap,
`binaryKL (1 - A) \bar\eta_p = \bar\Delta` iff both $\mathcal{J}_E = 0$ and $\bar\rho_E = 0$. -/
theorem binaryKL_eq_avgVariationalGap_iff [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤) :
    binaryKL ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
        ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ =
      avgVariationalGap sys.pData sys.qEnc sys.pPost ↔
      eventJensenSlack sys = 0 ∧ eventFiberResidual sys = 0 := by
  have hlt := ne_top_of_le_ne_top hfin (binaryKL_codebookAgreement_le_avgVariationalGap sys)
  rw [avgVariationalGap_eq_codebook_decomp sys, add_assoc]
  nth_rw 1 [← add_zero (binaryKL _ _)]
  rw [eq_comm, ENNReal.add_right_inj hlt, add_eq_zero]

omit [MeasurableSingletonClass 𝓚] [Countable 𝓚] in
private lemma perExampleEncoderDisagree_mem_Icc (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (x : 𝓧) :
    perExampleEncoderDisagree sys x ∈ Set.Icc (0 : ℝ) 1 :=
  have := sys.qEnc_markov
  perExampleEncoderDisagree_def sys x ▸ ⟨measureReal_nonneg, measureReal_le_one⟩

omit [MeasurableSingletonClass 𝓚] [Countable 𝓚] in
private lemma perExampleModelDisagree_mem_Icc (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (x : 𝓧) :
    perExampleModelDisagree sys x ∈ Set.Icc (0 : ℝ) 1 :=
  have := sys.pPost_markov
  perExampleModelDisagree_def sys x ▸ ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma eventInd_klDiv_eq (sys : VAECodebookSystem 𝓧 𝓩 𝓚) (x : 𝓧) :
    klDiv ((sys.qEnc x).map (eventInd (disagreeSet sys.cEnc sys.cDec)))
        ((sys.pPost x).map (eventInd (disagreeSet sys.cEnc sys.cDec))) =
      binaryKL ⟨perExampleEncoderDisagree sys x, perExampleEncoderDisagree_mem_Icc sys x⟩
        ⟨perExampleModelDisagree sys x, perExampleModelDisagree_mem_Icc sys x⟩ := by
  have := sys.qEnc_markov; have := sys.pPost_markov
  have hE := measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec
  rw [map_eventInd_eq_bernoulliMeasure _ hE, map_eventInd_eq_bernoulliMeasure _ hE, binaryKL_def]
  congr 2 <;> apply Subtype.ext <;>
    simp [perExampleEncoderDisagree_def, perExampleModelDisagree_def]

omit [MeasurableSingletonClass 𝓚] [Countable 𝓚] in
private lemma one_sub_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩

private lemma integral_one_sub_Icc {μ : Measure 𝓧} [IsProbabilityMeasure μ] {f : 𝓧 → ℝ}
    (hf_m : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, (1 - f x) ∂μ = 1 - ∫ x, f x ∂μ := by
  rw [integral_sub (integrable_const 1)
    (Integrable.of_mem_Icc 0 1 hf_m.aemeasurable (Filter.Eventually.of_forall hf_mem)),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma ae_eq_const_of_integral_eq_Icc {μ : Measure 𝓧} [IsProbabilityMeasure μ]
    {f : 𝓧 → ℝ} (hf_m : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, f x ∂μ = 0 → ∀ᵐ x ∂μ, f x = 0) ∧ (∫ x, f x ∂μ = 1 → ∀ᵐ x ∂μ, f x = 1) := by
  have hint : Integrable f μ :=
    Integrable.of_mem_Icc 0 1 hf_m.aemeasurable (Filter.Eventually.of_forall hf_mem)
  refine ⟨fun h0 ↦ (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ (hf_mem x).1) hint).mp h0, fun h1 ↦ ?_⟩
  have h0 : ∫ x, (1 - f x) ∂μ = 0 := by rw [integral_one_sub_Icc hf_m hf_mem, h1, sub_self]
  exact ((integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hf_mem x).2)
    ((integrable_const (μ := μ) 1).sub hint)).mp h0).mono fun x hx ↦ by
      simp only [Pi.zero_apply] at hx; linarith

omit [MeasurableSingletonClass 𝓚] [Countable 𝓚] in
private lemma binaryKL_ne_top_imp {a b : unitInterval} (h : binaryKL a b ≠ ⊤) :
    ((b : ℝ) = 0 → (a : ℝ) = 0) ∧ ((b : ℝ) = 1 → (a : ℝ) = 1) := by
  refine ⟨fun hb0 ↦ ?_, fun hb1 ↦ ?_⟩ <;> by_contra ha
  · rw [show b = 0 from Subtype.ext hb0, binaryKL_zero_right] at h
    split_ifs at h with h0; exacts [ha (congrArg Subtype.val h0), h rfl]
  · rw [show b = 1 from Subtype.ext hb1, binaryKL_one_right] at h
    split_ifs at h with h1; exacts [ha (congrArg Subtype.val h1), h rfl]

omit [MeasurableSingletonClass 𝓚] [Countable 𝓚] in
private lemma binaryKL_eq_ofReal_klFun_weighted {a b : unitInterval}
    (h0 : (b : ℝ) = 0 → (a : ℝ) = 0) (h1 : (b : ℝ) = 1 → (a : ℝ) = 1) :
    binaryKL a b = ENNReal.ofReal
      ((b : ℝ) * klFun (if (b : ℝ) = 0 then 0 else (a : ℝ) / b) +
        (1 - b) * klFun (if 1 - (b : ℝ) = 0 then 0 else (1 - a) / (1 - b))) := by
  rcases b.2.1.eq_or_lt with hb0 | hb0
  · rw [show a = 0 from Subtype.ext (h0 hb0.symm), show b = 0 from Subtype.ext hb0.symm,
      binaryKL_self]; simp [klFun_one]
  · rcases b.2.2.eq_or_lt with hb1 | hb1
    · rw [show a = 1 from Subtype.ext (h1 hb1), show b = 1 from Subtype.ext hb1, binaryKL_self]
      simp [klFun_one]
    · rw [binaryKL_eq_ofReal_binaryKLDiv a hb0 hb1, binaryKLDiv_eq_add_mul_klFun a ⟨hb0, hb1⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb0.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h (sub_pos.mpr hb1).ne']

private lemma klFun_weighted_jensen {μ : Measure 𝓧} [IsProbabilityMeasure μ]
    {w f : 𝓧 → ℝ} (hw_m : Measurable w) (hf_m : Measurable f)
    (hw_mem : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hw_bar_pos : 0 < ∫ x, w x ∂μ) (hf_ae0 : ∀ᵐ x ∂μ, w x = 0 → f x = 0)
    (hint_kl : Integrable (fun x ↦ w x * klFun (if w x = 0 then 0 else f x / w x)) μ) :
    (∫ x, w x ∂μ) * klFun ((∫ x, f x ∂μ) / (∫ x, w x ∂μ)) ≤
        ∫ x, w x * klFun (if w x = 0 then 0 else f x / w x) ∂μ ∧
      (∫ x, w x * klFun (if w x = 0 then 0 else f x / w x) ∂μ =
          (∫ x, w x ∂μ) * klFun ((∫ x, f x ∂μ) / (∫ x, w x ∂μ)) →
        ∀ᵐ x ∂μ, (∫ x, w x ∂μ) * f x = (∫ x, f x ∂μ) * w x) := by
  let wBar := ∫ x, w x ∂μ; let fBar := ∫ x, f x ∂μ
  let wNN : 𝓧 → ℝ≥0 := fun x ↦ ⟨w x, (hw_mem x).1⟩
  have hwNN_m : Measurable wNN := hw_m.subtype_mk
  let P : Measure 𝓧 := μ.withDensity (fun x ↦ (wNN x : ℝ≥0∞))
  have hint_w : Integrable w μ :=
    Integrable.of_mem_Icc 0 1 hw_m.aemeasurable (Filter.Eventually.of_forall hw_mem)
  have hP_u : P univ = ENNReal.ofReal wBar := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      show (fun x ↦ (wNN x : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (w x) from
        funext fun _ ↦ ENNReal.ofReal_coe_nnreal.symm,
      ← ofReal_integral_eq_lintegral_ofReal hint_w
        (Filter.Eventually.of_forall fun x ↦ (hw_mem x).1)]
  have hP_fin : IsFiniteMeasure P := ⟨hP_u ▸ ENNReal.ofReal_lt_top⟩
  have : NeZero P := ⟨fun h0 ↦ by
    have hu : P univ = 0 := h0 ▸ rfl
    rw [hP_u, ENNReal.ofReal_eq_zero] at hu; linarith⟩
  have hP_r : P.real univ = wBar := by
    rw [Measure.real, hP_u, ENNReal.toReal_ofReal hw_bar_pos.le]
  let r : 𝓧 → ℝ := fun x ↦ if w x = 0 then 0 else f x / w x
  have hr_nn : ∀ x, 0 ≤ r x := fun x ↦ by
    dsimp [r]; split_ifs; exacts [le_rfl, div_nonneg (hf_mem x).1 (hw_mem x).1]
  have hwr : ∀ᵐ x ∂μ, w x * r x = f x := hf_ae0.mono fun x h0 ↦ by
    dsimp [r]; split_ifs with h; exacts [by rw [h, zero_mul, (h0 h).symm], mul_div_cancel₀ _ h]
  have hr_int : Integrable r P := (integrable_withDensity_iff_integrable_coe_smul hwNN_m).mpr
    ((Integrable.of_mem_Icc 0 1 hf_m.aemeasurable
      (Filter.Eventually.of_forall hf_mem)).congr (hwr.mono fun _ hx ↦ hx.symm))
  have hkl_int : Integrable (fun x ↦ klFun (r x)) P :=
    (integrable_withDensity_iff_integrable_coe_smul hwNN_m).mpr hint_kl
  have hwith (g : 𝓧 → ℝ) : ∫ x, g x ∂P = ∫ x, w x * g x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hwNN_m.coe_nnreal_ennreal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]; rfl
  have havg_r : ⨍ x, r x ∂P = fBar / wBar := by
    rw [average_eq, hP_r, smul_eq_mul, hwith, integral_congr_ae hwr, inv_mul_eq_div]
  have havg_kl : ⨍ x, klFun (r x) ∂P = wBar⁻¹ * ∫ x, w x * klFun (r x) ∂μ := by
    rw [average_eq, hP_r, smul_eq_mul, hwith]
  constructor
  · have hj := convexOn_klFun.map_average_le continuous_klFun.continuousOn isClosed_Ici
      (Filter.Eventually.of_forall hr_nn) hr_int hkl_int
    rw [havg_r, havg_kl] at hj
    have hj' := mul_le_mul_of_nonneg_left hj hw_bar_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hw_bar_pos.ne', one_mul] at hj'
  · intro heq
    rcases strictConvexOn_klFun.ae_eq_const_or_map_average_lt continuous_klFun.continuousOn
        isClosed_Ici (Filter.Eventually.of_forall hr_nn) hr_int hkl_int with hconst | hlt
    · rw [Filter.EventuallyEq, ae_withDensity_iff hwNN_m.coe_nnreal_ennreal] at hconst
      filter_upwards [hconst, hf_ae0] with x hx h0
      by_cases hwx : w x = 0
      · rw [hwx, h0 hwx, mul_zero, mul_zero]
      · have hrx := hx (ENNReal.coe_ne_zero.mpr fun h ↦ hwx (congrArg NNReal.toReal h))
        simp only [Function.const_apply, havg_r, r, ite_eq_right_iff.mpr fun h ↦ absurd h hwx]
          at hrx
        dsimp only [fBar, wBar] at hrx; rw [div_eq_div_iff hwx hw_bar_pos.ne'] at hrx; linarith
    · rw [havg_r, havg_kl, heq, ← mul_assoc, inv_mul_cancel₀ hw_bar_pos.ne', one_mul] at hlt
      exact absurd hlt (lt_irrefl _)

/-- **Sharp DPI equality characterization** (`cor:dpi-equality`, with
`README.md#formalization-notes` fix):
under finite `binaryKL (1 - A) \bar\eta_p`, $\mathcal{J}_E = 0$ holds iff either
$\eta_q(x) = \eta_p(x)$ $p_{\mathrm{data}}$-a.e. or $(\eta_q(x), \eta_p(x)) = (1 - \mathcal{A},
\bar\eta_p)$ $p_{\mathrm{data}}$-a.e. -/
theorem eventJensenSlack_eq_zero_iff (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hfin : binaryKL ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
      ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ ≠ ⊤) :
    eventJensenSlack sys = 0 ↔
      (∀ᵐ x ∂sys.pData, perExampleEncoderDisagree sys x = perExampleModelDisagree sys x) ∨
      (∀ᵐ x ∂sys.pData, perExampleEncoderDisagree sys x = 1 - codebookAgreement sys ∧
        perExampleModelDisagree sys x = avgModelDisagree sys) := by
  have := sys.pData_prob; have := sys.qEnc_markov; have := sys.pPost_markov
  have hE := measurableSet_disagreeSet sys.measurable_cEnc sys.measurable_cDec
  have hmE := measurable_eventInd hE
  let Abar := 1 - codebookAgreement sys; let pbar := avgModelDisagree sys
  let ηq := perExampleEncoderDisagree sys; let ηp := perExampleModelDisagree sys
  have hηq_mem := perExampleEncoderDisagree_mem_Icc sys
  have hηp_mem := perExampleModelDisagree_mem_Icc sys
  have hm_ηq : Measurable ηq := by
    convert (Kernel.measurable_coe sys.qEnc hE).ennreal_toReal using 1
    ext x; simp [ηq, perExampleEncoderDisagree_def, Measure.real]
  have hm_ηp : Measurable ηp := by
    convert (Kernel.measurable_coe sys.pPost hE).ennreal_toReal using 1
    ext x; simp [ηp, perExampleModelDisagree_def, Measure.real]
  have hAbar_int : ∫ x, ηq x ∂sys.pData = Abar := by
    rw [← avgEncoderDisagree_def, avgEncoderDisagree_eq_one_sub_agreement]
  have hpbar_int : ∫ x, ηp x ∂sys.pData = pbar := by rw [← avgModelDisagree_def]
  constructor
  · intro hJ
    rw [eventJensenSlack_def, postProcJensenSlack_def, tsub_eq_zero_iff_le] at hJ
    have heq_lint : ∫⁻ x, binaryKL ⟨ηq x, hηq_mem x⟩ ⟨ηp x, hηp_mem x⟩ ∂sys.pData =
        binaryKL ⟨Abar, one_sub_agreement_mem_Icc sys⟩ ⟨pbar, avgModelDisagree_mem_Icc sys⟩ := by
      rw [← lintegral_congr fun x ↦ eventInd_klDiv_eq sys x,
        ← postProcMarginalKL_disagree_eq_binaryKL]
      exact le_antisymm hJ (postProcMarginalKL_le_lintegral sys.pData sys.qEnc sys.pPost hmE)
    rcases (avgModelDisagree_mem_Icc sys).1.eq_or_lt with hp0 | hp0
    · left
      have hp := (ae_eq_const_of_integral_eq_Icc hm_ηp hηp_mem).1 (hpbar_int.trans hp0.symm)
      have hq := (ae_eq_const_of_integral_eq_Icc hm_ηq hηq_mem).1
        (hAbar_int.trans ((binaryKL_ne_top_imp hfin).1 hp0.symm))
      filter_upwards [hq, hp] with x hxq hxp; exact hxq.trans hxp.symm
    · rcases (avgModelDisagree_mem_Icc sys).2.eq_or_lt with hp1 | hp1
      · left
        have hp := (ae_eq_const_of_integral_eq_Icc hm_ηp hηp_mem).2 (hpbar_int.trans hp1)
        have hq := (ae_eq_const_of_integral_eq_Icc hm_ηq hηq_mem).2
          (hAbar_int.trans ((binaryKL_ne_top_imp hfin).2 hp1))
        filter_upwards [hq, hp] with x hxq hxp; exact hxq.trans hxp.symm
      · have hm_bkl : Measurable fun x ↦ binaryKL ⟨ηq x, hηq_mem x⟩ ⟨ηp x, hηp_mem x⟩ := by
          have := Kernel.IsMarkovKernel.map sys.qEnc hmE
          have := Kernel.IsMarkovKernel.map sys.pPost hmE
          convert Kernel.measurable_klDiv
            (sys.qEnc.map (eventInd (disagreeSet sys.cEnc sys.cDec)))
            (sys.pPost.map (eventInd (disagreeSet sys.cEnc sys.cDec))) using 1
          ext x; rw [Kernel.map_apply _ hmE, Kernel.map_apply _ hmE, eventInd_klDiv_eq]
        have hlt_pt := ae_lt_top hm_bkl (heq_lint ▸ hfin)
        have h0_imp : ∀ᵐ x ∂sys.pData, ηp x = 0 → ηq x = 0 :=
          hlt_pt.mono fun x hx ↦ (binaryKL_ne_top_imp hx.ne).1
        have h1_imp : ∀ᵐ x ∂sys.pData, 1 - ηp x = 0 → 1 - ηq x = 0 :=
          hlt_pt.mono fun x hx h1p ↦ by linarith [(binaryKL_ne_top_imp hx.ne).2 (by linarith)]
        let g₁ x := ηp x * klFun (if ηp x = 0 then 0 else ηq x / ηp x)
        let g₀ x := (1 - ηp x) * klFun (if 1 - ηp x = 0 then 0 else (1 - ηq x) / (1 - ηp x))
        have hg_nn {u v : 𝓧 → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (x : 𝓧) :
            0 ≤ v x * klFun (if v x = 0 then 0 else u x / v x) :=
          mul_nonneg (hv x)
            (klFun_nonneg (by split_ifs; exacts [le_rfl, div_nonneg (hu x) (hv x)]))
        have hg₁_nn := hg_nn (fun x ↦ (hηq_mem x).1) (fun x ↦ (hηp_mem x).1)
        have hg₀_nn := hg_nn (fun x ↦ (one_sub_mem_Icc (hηq_mem x)).1)
          (fun x ↦ (one_sub_mem_Icc (hηp_mem x)).1)
        have hm_kl {u v : 𝓧 → ℝ} (hv : Measurable v) (hu : Measurable u) :
            Measurable fun x ↦ v x * klFun (if v x = 0 then 0 else u x / v x) :=
          hv.mul (measurable_klFun.comp (Measurable.ite (hv (measurableSet_singleton 0))
            measurable_const (hu.div hv)))
        have hm1p : Measurable fun x ↦ 1 - ηp x := measurable_const.sub hm_ηp
        have hm1q : Measurable fun x ↦ 1 - ηq x := measurable_const.sub hm_ηq
        have hm_g₁ := hm_kl hm_ηp hm_ηq; have hm_g₀ := hm_kl hm1p hm1q
        have hpt_eq : ∀ᵐ x ∂sys.pData,
            binaryKL ⟨ηq x, hηq_mem x⟩ ⟨ηp x, hηp_mem x⟩ = ENNReal.ofReal (g₁ x + g₀ x) := by
          filter_upwards [h0_imp, h1_imp] with x hx0 hx1
          exact binaryKL_eq_ofReal_klFun_weighted hx0 fun h ↦ by linarith [hx1 (by linarith)]
        have hlint_sum : ∫⁻ x, ENNReal.ofReal (g₁ x + g₀ x) ∂sys.pData =
            ENNReal.ofReal (binaryKLDiv Abar pbar) := by
          rw [← lintegral_congr_ae hpt_eq, heq_lint, binaryKL_eq_ofReal_binaryKLDiv _ hp0 hp1]
        have hint_sum : Integrable (fun x ↦ g₁ x + g₀ x) sys.pData :=
          ⟨(hm_g₁.add hm_g₀).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
            (Filter.Eventually.of_forall fun x ↦ add_nonneg (hg₁_nn x) (hg₀_nn x))).mpr
            (hlint_sum ▸ ENNReal.ofReal_lt_top)⟩
        have hint_mono {u : 𝓧 → ℝ} (hm : Measurable u) (hu : ∀ x, 0 ≤ u x)
            (hle : ∀ x, u x ≤ g₁ x + g₀ x) : Integrable u sys.pData :=
          hint_sum.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (hu x)]; exact hle x)
        have hint_g₁ := hint_mono hm_g₁ hg₁_nn fun x ↦ le_add_of_nonneg_right (hg₀_nn x)
        have hint_g₀ := hint_mono hm_g₀ hg₀_nn fun x ↦ le_add_of_nonneg_left (hg₁_nn x)
        have hsum_real : ∫ x, g₁ x ∂sys.pData + ∫ x, g₀ x ∂sys.pData =
            pbar * klFun (Abar / pbar) + (1 - pbar) * klFun ((1 - Abar) / (1 - pbar)) := by
          rw [← integral_add hint_g₁ hint_g₀, ← ENNReal.toReal_ofReal
            (integral_nonneg fun x ↦ add_nonneg (hg₁_nn x) (hg₀_nn x)),
            ofReal_integral_eq_lintegral_ofReal hint_sum
              (Filter.Eventually.of_forall fun x ↦ add_nonneg (hg₁_nn x) (hg₀_nn x)),
            hlint_sum, ENNReal.toReal_ofReal
              (binaryKLDiv_nonneg (one_sub_agreement_mem_Icc sys) ⟨hp0, hp1⟩),
            binaryKLDiv_eq_add_mul_klFun Abar ⟨hp0, hp1⟩]
        obtain ⟨hj₁, hlin₁⟩ := klFun_weighted_jensen hm_ηp hm_ηq hηp_mem hηq_mem
          (by rwa [hpbar_int]) h0_imp hint_g₁
        obtain ⟨hj₀, hlin₀⟩ := klFun_weighted_jensen hm1p hm1q
          (fun x ↦ one_sub_mem_Icc (hηp_mem x)) (fun x ↦ one_sub_mem_Icc (hηq_mem x))
          (by rw [integral_one_sub_Icc hm_ηp hηp_mem, hpbar_int]; exact sub_pos.mpr hp1)
          h1_imp hint_g₀
        rw [hpbar_int, hAbar_int] at hj₁ hlin₁
        rw [integral_one_sub_Icc hm_ηp hηp_mem, integral_one_sub_Icc hm_ηq hηq_mem, hpbar_int,
          hAbar_int] at hj₀ hlin₀
        have h1 := hlin₁ (by linarith); have h0 := hlin₀ (by linarith)
        by_cases hAp : Abar = pbar
        · left; filter_upwards [h1, h0] with x hx1 hx0; linarith
        · right; filter_upwards [h1, h0] with x hx1 hx0
          have hprod : (Abar - pbar) * (ηp x - pbar) = 0 := by nlinarith
          have hp_eq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hAp))
          exact ⟨by linarith, hp_eq⟩
  · rintro (hae | hae)
    · have hAp : Abar = pbar := by rw [← hAbar_int, ← hpbar_int]; exact integral_congr_ae hae
      rw [eventJensenSlack_def, postProcJensenSlack_def,
        lintegral_congr fun x ↦ eventInd_klDiv_eq sys x,
        lintegral_congr_ae (hae.mono fun x hx ↦
          show binaryKL ⟨ηq x, hηq_mem x⟩ ⟨ηp x, hηp_mem x⟩ = 0 by
          rw [show (⟨ηq x, hηq_mem x⟩ : unitInterval) = ⟨ηp x, hηp_mem x⟩ from Subtype.ext hx,
            binaryKL_self]),
        lintegral_zero, postProcMarginalKL_disagree_eq_binaryKL,
        show (⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩ : unitInterval) =
          ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ from Subtype.ext hAp,
        binaryKL_self, tsub_zero]
    · rw [eventJensenSlack_def, postProcJensenSlack_def,
        lintegral_congr fun x ↦ eventInd_klDiv_eq sys x,
        lintegral_congr_ae (hae.mono fun x ⟨hxq, hxp⟩ ↦
          show binaryKL ⟨ηq x, _⟩ ⟨ηp x, _⟩ = binaryKL ⟨Abar, _⟩ ⟨pbar, _⟩ from
            congrArg₂ binaryKL (Subtype.ext hxq) (Subtype.ext hxp)),
        lintegral_const, measure_univ, mul_one,
        postProcMarginalKL_disagree_eq_binaryKL, tsub_self]

/-- When $1 - \mathcal{A} \ne \bar\eta_p$ and `binaryKL (1 - A) \bar\eta_p ≠ ⊤`,
$\mathcal{J}_E = 0$ forces $(\eta_q(x), \eta_p(x))$ constant $p_{\mathrm{data}}$-a.e.
(`cor:dpi-equality`). -/
theorem ae_eq_const_of_eventJensenSlack_eq_zero_of_ne (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hfin : binaryKL ⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩
      ⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ ≠ ⊤)
    (hne : 1 - codebookAgreement sys ≠ avgModelDisagree sys) (hJ : eventJensenSlack sys = 0) :
    ∀ᵐ x ∂sys.pData, perExampleEncoderDisagree sys x = 1 - codebookAgreement sys ∧
      perExampleModelDisagree sys x = avgModelDisagree sys := by
  have := sys.pData_prob
  rcases (eventJensenSlack_eq_zero_iff sys hfin).mp hJ with hae | hae
  · exact absurd (by rw [← avgEncoderDisagree_eq_one_sub_agreement, avgEncoderDisagree_def,
      avgModelDisagree_def]; exact integral_congr_ae hae) hne
  · exact hae

/-- **Necessity of vanishing $\bar\eta_p$ for perfect agreement** (`cor:fisher-necessity`): if
$\mathcal{A} = 1$ and $\bar\eta_p < 1$, then $-\log(1 - \bar\eta_p) \le \bar\Delta$. -/
theorem neg_log_one_sub_le_avgVariationalGap_of_agreement_eq_one (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hA : codebookAgreement sys = 1) (hp1 : avgModelDisagree sys < 1) :
    ENNReal.ofReal (-Real.log (1 - avgModelDisagree sys)) ≤
      avgVariationalGap sys.pData sys.qEnc sys.pPost := by
  have hle := binaryKL_codebookAgreement_le_avgVariationalGap sys
  rwa [show (⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩ : unitInterval) = 0 from
    Subtype.ext (show 1 - codebookAgreement sys = 0 by linarith), binaryKL_zero_left hp1] at hle

/-- If $\mathcal{A} = 1$ and $\bar\eta_p > 0$, then $\bar\Delta > 0$ (`cor:fisher-necessity`). -/
theorem avgVariationalGap_pos_of_agreement_eq_one (sys : VAECodebookSystem 𝓧 𝓩 𝓚)
    (hA : codebookAgreement sys = 1) (hp0 : 0 < avgModelDisagree sys) :
    0 < avgVariationalGap sys.pData sys.qEnc sys.pPost := by
  rcases (avgModelDisagree_mem_Icc sys).2.eq_or_lt with hp1 | hp1
  · have hle := binaryKL_codebookAgreement_le_avgVariationalGap sys
    rw [show (⟨1 - codebookAgreement sys, one_sub_agreement_mem_Icc sys⟩ : unitInterval) = 0 from
        Subtype.ext (show 1 - codebookAgreement sys = 0 by linarith),
      show (⟨avgModelDisagree sys, avgModelDisagree_mem_Icc sys⟩ : unitInterval) = 1 from
        Subtype.ext hp1,
      binaryKL_one_right, ite_eq_right_iff.mpr fun h ↦ absurd h zero_ne_one] at hle
    exact top_le_iff.mp hle ▸ bot_lt_top
  · exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
      (neg_pos.mpr (Real.log_neg (sub_pos.mpr hp1) (by linarith))))
      (neg_log_one_sub_le_avgVariationalGap_of_agreement_eq_one sys hA hp1)

/-- Strict additive contribution of $-\log(1 - \bar\eta_p) > 0$ to free energy when
$\mathcal{A} = 1$ and $0 < \bar\eta_p < 1$ (`cor:fisher-necessity`). -/
theorem freeEnergy_strict_add_of_agreement_eq_one [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (sys : VAECodebookSystem 𝓧 𝓩 𝓚) {pPrior : Measure 𝓩} {logLik : 𝓧 → 𝓩 → ℝ}
    {evidence : 𝓧 → ℝ} (hA : codebookAgreement sys = 1)
    (hp : avgModelDisagree sys ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : avgVariationalGap sys.pData sys.qEnc sys.pPost ≠ ⊤)
    (hintH : Integrable (fun x ↦ -Real.log (evidence x)) sys.pData)
    (hpt : ∀ᵐ x ∂sys.pData, elboFreeEnergy (sys.qEnc x) pPrior (logLik x) =
      -Real.log (evidence x) + (klDiv (sys.qEnc x) (sys.pPost x)).toReal) :
    ∫ x, -Real.log (evidence x) ∂sys.pData <
      ∫ x, elboFreeEnergy (sys.qEnc x) pPrior (logLik x) ∂sys.pData ∧
    ∫ x, elboFreeEnergy (sys.qEnc x) pPrior (logLik x) ∂sys.pData =
      (∫ x, -Real.log (evidence x) ∂sys.pData) + (-Real.log (1 - avgModelDisagree sys) +
        eventJensenSlackReal sys + eventFiberResidualReal sys) := by
  have h4 := avgFreeEnergy_eq_codebook_four_terms sys hfin hp hintH hpt
  rw [hA, sub_self, binaryKLDiv_zero_left] at h4
  have hpos := neg_pos.mpr (Real.log_neg (sub_pos.mpr hp.2) (by linarith [hp.1]))
  have : 0 ≤ eventJensenSlackReal sys := ENNReal.toReal_nonneg
  have : 0 ≤ eventFiberResidualReal sys := ENNReal.toReal_nonneg
  exact ⟨by linarith, h4⟩

end EqualityAndNecessity

end Papers.arxiv_2605_18846
