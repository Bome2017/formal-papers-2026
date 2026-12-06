module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.UniformOn
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Measure-Theoretic Conditional Mutual Information, Chain Rules, and Finite Bounds

This module develops measure-theoretic conditional mutual information $I_P(X; Y \mid Z)$ via
regular conditional distributions (`ProbabilityTheory.condDistrib`) for *Learning Rules, Memorizing
Facts: An Information-Theoretic View of Hallucination* (`arXiv:2610.16233v1`) in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2610_16233.condMutualInfoRV`, `Papers.arxiv_2610_16233.condMutualInfoRVReal`:
  measure-theoretic conditional mutual information $I_P(X; Y \mid Z)$ in `ℝ≥0∞` and `ℝ`, fiber
  integral formula, and Gibbs characterizations of conditional independence.
* `Papers.arxiv_2610_16233.mutualInfoRV_prod_right_eq_add_condMutualInfoRV`,
  `Papers.arxiv_2610_16233.mutualInfoRV_prod_left_eq_add_condMutualInfoRV`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_prod_right_eq_add`:
  chain rules for mutual information and conditional mutual information.
* `Papers.arxiv_2610_16233.condMutualInfoRV_comm`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_of_indepFun`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_comp_left_le`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_comp_right_le`,
  `Papers.arxiv_2610_16233.mutualInfoRV_eq_of_condIndepFun`,
  `Papers.arxiv_2610_16233.mutualInfoRV_comp_eq_of_condIndepFun`:
  symmetry over arbitrary conditioning spaces, independence reduction, context-aware data
  processing inequalities, and Markov-chain mutual information identities.
* `Papers.arxiv_2610_16233.condMutualInfoRV_comp_self_left`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_comp_retraction_cond`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_prod_comp_self`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_eq_of_condIndepFun_pair`:
  vanishing on deterministic functions of the conditioning variable, measurable retraction
  invariance, and conditioning reduction under conditional independence.
* `Papers.arxiv_2610_16233.condMutualInfoRV_fintype_eq_sum`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_uniform_fintype_eq_sum`,
  `Papers.arxiv_2610_16233.mutualInfoRV_fintype_le_log_card`,
  `Papers.arxiv_2610_16233.condMutualInfoRV_fintype_le_log_card`,
  `Papers.arxiv_2610_16233.condMutualInfoRVReal_fintype_le_log_card`:
  discrete conditioning sum formula, uniform-index conditioning average, and $\log |\mathcal{A}|$
  finite-alphabet upper bounds.

## Source correspondence

* `Preliminaries.tex` (Section 2): CMI definition, chain rules,
  data-processing inequalities, and finite-alphabet bounds.
* `Appendix.tex` (Lines 469–475, 1141–1168): conditioning reduction
  and finite-index CMI expansion.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_16233

/-! ### 1. Measure-theoretic conditional mutual information and chain rules -/

section CondMutualInfo

private lemma isProbMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

variable {Ω α β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- **Measure-theoretic conditional mutual information** $I_P(X; Y \mid Z)$ in `ℝ≥0∞`, defined via
regular conditional distributions (`ProbabilityTheory.condDistrib`) as
$D_{\mathrm{KL}}(P_{Z, X, Y} \Vert P_Z \otimes_{\mathrm{m}} (P_{X \mid Z} \times_{\mathrm{k}}
P_{Y \mid Z}))$. -/
@[nolint defsWithUnderscore]
noncomputable def condMutualInfoRV [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  klDiv (P.map fun ω ↦ (Z ω, X ω, Y ω))
    ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P))

/-- Definitional unfolding of `condMutualInfoRV`. -/
theorem condMutualInfoRV_def [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    condMutualInfoRV X Y Z P =
      klDiv (P.map fun ω ↦ (Z ω, X ω, Y ω))
        ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P)) := by rfl

/-- Real-valued conditional mutual information `(condMutualInfoRV X Y Z P).toReal`. -/
@[nolint defsWithUnderscore]
noncomputable def condMutualInfoRVReal [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  (condMutualInfoRV X Y Z P).toReal

/-- Definitional unfolding of `condMutualInfoRVReal`. -/
theorem condMutualInfoRVReal_def [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    condMutualInfoRVReal X Y Z P = (condMutualInfoRV X Y Z P).toReal := by rfl

/-- Nonnegativity of `condMutualInfoRVReal`. -/
theorem condMutualInfoRVReal_nonneg [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    0 ≤ condMutualInfoRVReal X Y Z P := ENNReal.toReal_nonneg

/-- Disintegrated fiber integral representation of `condMutualInfoRV` on standard Borel spaces:
$I_P(X; Y \mid Z) = \int D_{\mathrm{KL}}(P_{(X, Y) \mid Z = z} \Vert P_{X \mid Z = z} \otimes
P_{Y \mid Z = z})\,\mathrm{d}P_Z(z)$. -/
theorem condMutualInfoRV_eq_lintegral [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y Z P =
      ∫⁻ z, klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z)
        ((condDistrib X Z P z).prod (condDistrib Y Z P z)) ∂(P.map Z) := by
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  rw [condMutualInfoRV_def, ← compProd_map_condDistrib hZ (hX.prodMk hY),
    TauCeti.klDiv_compProd_right]
  exact lintegral_congr fun z ↦ by rw [Kernel.prod_apply]

/-- Gibbs characterization of conditional independence via conditional distributions. -/
theorem condMutualInfoRV_eq_zero_iff [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y Z P = 0 ↔
      P.map (fun ω ↦ (Z ω, X ω, Y ω)) =
        (P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P) := by
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  have : IsProbabilityMeasure (P.map fun ω ↦ (Z ω, X ω, Y ω)) :=
    isProbMap (hZ.prodMk (hX.prodMk hY))
  exact klDiv_eq_zero_iff

/-- Gibbs characterization of `ProbabilityTheory.CondIndepFun` on a standard Borel sample space. -/
theorem condMutualInfoRV_eq_zero_iff_condIndepFun [StandardBorelSpace Ω]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfoRV X Y Z P = 0 ↔ X ⟂ᵢ[Z, hZ; P] Y := by
  rw [condMutualInfoRV_eq_zero_iff hX.aemeasurable hY.aemeasurable hZ.aemeasurable,
    condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX hY hZ,
    Measure.compProd_eq_comp_prod]

/-- Conditional mutual information with a deterministic function of the conditioning variable
vanishes: `I_P(f ∘ Z; Y ∣ Z) = 0`. -/
theorem condMutualInfoRV_comp_self_left [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : γ → α} (hf : Measurable f) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV (f ∘ Z) Y Z P = 0 := by
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  rw [condMutualInfoRV_eq_zero_iff (hf.comp_aemeasurable hZ) hY hZ]
  have hae : condDistrib (f ∘ Z) Z P ×ₖ condDistrib Y Z P =ᵐ[P.map Z]
      Kernel.deterministic f hf ×ₖ condDistrib Y Z P := by
    filter_upwards [condDistrib_comp_self hZ hf] with z hz
    rw [Kernel.prod_apply, Kernel.prod_apply, hz]
  rw [Measure.compProd_congr hae]
  have hmap : P.map (fun ω ↦ (Z ω, (f ∘ Z) ω, Y ω)) =
      (P.map fun ω ↦ (Z ω, Y ω)).map (fun p ↦ (p.1, f p.1, p.2)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hZ.prodMk hY)]; rfl
  rw [hmap, ← compProd_map_condDistrib hZ hY]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply ((by fun_prop : Measurable _) hs),
    Measure.compProd_apply hs]
  refine lintegral_congr fun z ↦ ?_
  rw [Kernel.deterministic_prod_apply' hf _ z (measurable_prodMk_left hs)]; rfl

/-- Symmetry of `condMutualInfoRV` in its first two arguments over any measurable conditioning
space `γ` (without requiring `StandardBorelSpace γ`). -/
theorem condMutualInfoRV_comm [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y Z P = condMutualInfoRV Y X Z P := by
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  have : IsProbabilityMeasure (P.map fun ω ↦ (Z ω, X ω, Y ω)) :=
    isProbMap (hZ.prodMk (hX.prodMk hY))
  let e : γ × α × β ≃ᵐ γ × β × α :=
    (MeasurableEquiv.refl γ).prodCongr MeasurableEquiv.prodComm
  have hmap_lhs : (P.map fun ω ↦ (Z ω, Y ω, X ω)) = (P.map fun ω ↦ (Z ω, X ω, Y ω)).map e := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hZ.prodMk (hX.prodMk hY))]
    rfl
  have hmap_rhs :
      (P.map Z) ⊗ₘ (condDistrib Y Z P ×ₖ condDistrib X Z P) =
        ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P)).map e := by
    have he : (e : γ × α × β → γ × β × α) = Prod.map id Prod.swap := rfl
    rw [he, ← Measure.compProd_map measurable_swap, Kernel.map_prod_swap]
  rw [condMutualInfoRV_def, condMutualInfoRV_def, hmap_lhs, hmap_rhs, klDiv_map_measurableEquiv]

/-- **Chain rule for mutual information and conditional mutual information**:
$I_P(X; (Z, Y)) = I_P(X; Z) + I_P(X; Y \mid Z)$. -/
theorem mutualInfoRV_prod_right_eq_add_condMutualInfoRV
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X (fun ω ↦ (Z ω, Y ω)) P =
      mutualInfoRV X Z P + condMutualInfoRV X Y Z P := by
  have : IsProbabilityMeasure (P.map X) := isProbMap hX
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  have : IsProbabilityMeasure (P.map fun ω ↦ (Z ω, Y ω)) := isProbMap (hZ.prodMk hY)
  have : IsProbabilityMeasure (P.map fun ω ↦ (Z ω, X ω)) := isProbMap (hZ.prodMk hX)
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Z ω, Y ω)) :=
    isProbMap (hX.prodMk (hZ.prodMk hY))
  let e : (α × γ × β) ≃ᵐ (γ × α × β) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl β)).trans
        MeasurableEquiv.prodAssoc)
  have h1 : (P.map fun ω ↦ (X ω, Z ω, Y ω)).map e = P.map fun ω ↦ (Z ω, X ω, Y ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hX.prodMk (hZ.prodMk hY))]
    rfl
  have h2 : ((P.map X).prod (P.map fun ω ↦ (Z ω, Y ω))).map e =
      (P.map Z) ⊗ₘ (Kernel.const γ (P.map X) ×ₖ condDistrib Y Z P) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.prod_apply (e.measurable hs),
      ← compProd_map_condDistrib hZ hY]
    simp_rw [Measure.compProd_apply (measurable_prodMk_left (e.measurable hs))]
    have hm_uncurry : Measurable (Function.uncurry fun (x : α) (z : γ) ↦
        condDistrib Y Z P z (Prod.mk z ⁻¹' (Prod.mk x ⁻¹' (e ⁻¹' s)))) := by
      have hm_in : Measurable (fun q : (α × γ) × β ↦ e (q.1.1, q.1.2, q.2)) := by fun_prop
      have h := (measurable_const (a := (1 : ℝ≥0∞)).indicator (hs.preimage hm_in))
        |>.lintegral_kernel_prod_right' (κ := (condDistrib Y Z P).comap Prod.snd measurable_snd)
      convert h using 1; ext ⟨x, z⟩
      have hsec_eq : (fun b : β ↦ ((fun q : (α × γ) × β ↦ e (q.1.1, q.1.2, q.2)) ⁻¹' s).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ((x, z), b)) =
          (Prod.mk z ⁻¹' (Prod.mk x ⁻¹' (e ⁻¹' s))).indicator (fun _ ↦ 1) := rfl
      rw [Kernel.comap_apply, hsec_eq,
        lintegral_indicator (measurable_prodMk_left (measurable_prodMk_left (e.measurable hs))),
        lintegral_const, Measure.restrict_apply_univ, one_mul]; rfl
    rw [lintegral_lintegral_swap hm_uncurry.aemeasurable, Measure.compProd_apply hs]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.prod_apply, Kernel.const_apply, Measure.prod_apply (measurable_prodMk_left hs)]; rfl
  have hmi_lhs : mutualInfoRV X (fun ω ↦ (Z ω, Y ω)) P =
      klDiv (P.map fun ω ↦ (Z ω, X ω, Y ω))
        ((P.map Z) ⊗ₘ (Kernel.const γ (P.map X) ×ₖ condDistrib Y Z P)) := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hX (hZ.prodMk hY),
      Measure.snd_map_prodMk₀ hX (hZ.prodMk hY), ← h1, ← h2, klDiv_map_measurableEquiv]
  have hmi_xz : mutualInfoRV X Z P =
      klDiv ((P.map Z) ⊗ₘ condDistrib X Z P) ((P.map Z) ⊗ₘ Kernel.const γ (P.map X)) := by
    rw [mutualInfoRV_comm hX hZ, mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk₀ hZ hX, Measure.snd_map_prodMk₀ hZ hX,
      compProd_map_condDistrib hZ hX, Measure.compProd_const]
  let e_assoc : (γ × α) × β ≃ᵐ γ × α × β := MeasurableEquiv.prodAssoc
  have h3_lhs : (((P.map Z) ⊗ₘ condDistrib X Z P) ⊗ₘ
      condDistrib Y (fun ω ↦ (Z ω, X ω)) P).map e_assoc = P.map fun ω ↦ (Z ω, X ω, Y ω) := by
    rw [compProd_map_condDistrib hZ hX, compProd_map_condDistrib (hZ.prodMk hX) hY,
      AEMeasurable.map_map_of_aemeasurable e_assoc.measurable.aemeasurable
        ((hZ.prodMk hX).prodMk hY)]; rfl
  have h3_prod (κ : Kernel γ α) [IsMarkovKernel κ] :
      (((P.map Z) ⊗ₘ κ) ⊗ₘ (condDistrib Y Z P).prodMkRight α).map e_assoc =
        (P.map Z) ⊗ₘ (κ ×ₖ condDistrib Y Z P) := by
    rw [Measure.compProd_assoc']
    congr 1; ext z s hs; rw [Kernel.compProd_apply hs, Kernel.prod_apply' _ _ _ hs]; rfl
  rw [hmi_lhs, ← h3_lhs, ← h3_prod (Kernel.const γ (P.map X)), klDiv_map_measurableEquiv,
    InformationTheory.klDiv_compProd_eq_add, ← hmi_xz,
    ← klDiv_map_measurableEquiv _ _ e_assoc, h3_lhs, h3_prod (condDistrib X Z P),
    ← condMutualInfoRV_def]

/-- Symmetric chain rule in the first argument:
$I_P((Z, X); Y) = I_P(Z; Y) + I_P(X; Y \mid Z)$. -/
theorem mutualInfoRV_prod_left_eq_add_condMutualInfoRV
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV (fun ω ↦ (Z ω, X ω)) Y P =
      mutualInfoRV Z Y P + condMutualInfoRV X Y Z P := by
  rw [mutualInfoRV_comm (hZ.prodMk hX) hY,
    mutualInfoRV_prod_right_eq_add_condMutualInfoRV hY hX hZ,
    mutualInfoRV_comm hY hZ, condMutualInfoRV_comm hY hX hZ]

/-- **Chain rule for conditional mutual information**:
$I_P(X; (Y_1, Y_2) \mid Z) = I_P(X; Y_1 \mid Z) + I_P(X; Y_2 \mid (Z, Y_1))$. -/
theorem condMutualInfoRV_prod_right_eq_add
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace δ] [Nonempty δ]
    {X : Ω → α} {Y₁ : Ω → β} {Y₂ : Ω → δ} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY₁ : AEMeasurable Y₁ P) (hY₂ : AEMeasurable Y₂ P)
    (hZ : AEMeasurable Z P) :
    condMutualInfoRV X (fun ω ↦ (Y₁ ω, Y₂ ω)) Z P =
      condMutualInfoRV X Y₁ Z P + condMutualInfoRV X Y₂ (fun ω ↦ (Z ω, Y₁ ω)) P := by
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  have : IsProbabilityMeasure (P.map fun ω ↦ (Z ω, Y₁ ω)) := isProbMap (hZ.prodMk hY₁)
  let e1a : γ × α × β × δ ≃ᵐ γ × (α × β) × δ :=
    (MeasurableEquiv.refl γ).prodCongr MeasurableEquiv.prodAssoc.symm
  let e1b : γ × (α × β) × δ ≃ᵐ γ × (β × α) × δ :=
    (MeasurableEquiv.refl γ).prodCongr
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl δ))
  let e1c : γ × (β × α) × δ ≃ᵐ γ × β × α × δ :=
    (MeasurableEquiv.refl γ).prodCongr MeasurableEquiv.prodAssoc
  let e1 : (γ × α × β × δ) ≃ᵐ ((γ × β) × α × δ) :=
    (e1a.trans (e1b.trans e1c)).trans MeasurableEquiv.prodAssoc.symm
  have h1_lhs : (P.map fun ω ↦ (Z ω, X ω, Y₁ ω, Y₂ ω)).map e1 =
      P.map fun ω ↦ ((Z ω, Y₁ ω), X ω, Y₂ ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable e1.measurable.aemeasurable
      (hZ.prodMk (hX.prodMk (hY₁.prodMk hY₂)))]; rfl
  have h1_rhs :
      ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib (fun ω ↦ (Y₁ ω, Y₂ ω)) Z P)).map e1 =
        (P.map fun ω ↦ (Z ω, Y₁ ω)) ⊗ₘ
          ((condDistrib X Z P).prodMkRight β ×ₖ condDistrib Y₂ (fun ω ↦ (Z ω, Y₁ ω)) P) := by
    have heq_y :
        ((P.map fun ω ↦ (Z ω, Y₁ ω)) ⊗ₘ condDistrib Y₂ (fun ω ↦ (Z ω, Y₁ ω)) P).map
          MeasurableEquiv.prodAssoc =
            (P.map Z) ⊗ₘ condDistrib (fun ω ↦ (Y₁ ω, Y₂ ω)) Z P := by
      rw [compProd_map_condDistrib (hZ.prodMk hY₁) hY₂,
        compProd_map_condDistrib hZ (hY₁.prodMk hY₂),
        AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
          ((hZ.prodMk hY₁).prodMk hY₂)]; rfl
    ext s hs
    rw [Measure.map_apply e1.measurable hs, Measure.compProd_apply (e1.measurable hs)]
    simp_rw [Kernel.prod_apply' _ _ _ (measurable_prodMk_left (e1.measurable hs))]
    have hswap_int (z : γ) :
        ∫⁻ x, condDistrib (fun ω ↦ (Y₁ ω, Y₂ ω)) Z P z
            (Prod.mk x ⁻¹' (Prod.mk z ⁻¹' (e1 ⁻¹' s))) ∂(condDistrib X Z P z) =
          ∫⁻ y12, ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((z, y12.1), x, y12.2)
            ∂(condDistrib X Z P z) ∂(condDistrib (fun ω ↦ (Y₁ ω, Y₂ ω)) Z P z) := by
      have hf_meas : Measurable (fun p : α × (β × δ) ↦ ((z, p.2.1), p.1, p.2.2)) := by fun_prop
      have hsec := lintegral_lintegral_swap
        (μ := condDistrib X Z P z) (ν := condDistrib (fun ω ↦ (Y₁ ω, Y₂ ω)) Z P z)
        (f := fun (x : α) (y12 : β × δ) ↦
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((z, y12.1), x, y12.2))
        ((measurable_const.indicator hs).comp hf_meas).aemeasurable
      rw [← hsec]; refine lintegral_congr fun x ↦ ?_
      have hsec_eq : (fun y12 : β × δ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((z, y12.1), x, y12.2)) =
          (Prod.mk x ⁻¹' (Prod.mk z ⁻¹' (e1 ⁻¹' s))).indicator (fun _ ↦ 1) := rfl
      rw [hsec_eq,
        lintegral_indicator (measurable_prodMk_left (measurable_prodMk_left (e1.measurable hs))),
        lintegral_const, Measure.restrict_apply_univ, one_mul]
    simp_rw [hswap_int]
    let g_int : γ × β × δ → ℝ≥0∞ := fun p ↦
      ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((p.1, p.2.1), x, p.2.2) ∂(condDistrib X Z P p.1)
    have hg_meas : Measurable g_int := by
      have hinner : Measurable (fun q : (γ × β × δ) × α ↦
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((q.1.1, q.1.2.1), q.2, q.1.2.2)) :=
        (measurable_const.indicator hs).comp (by fun_prop)
      exact hinner.lintegral_kernel_prod_right'
        (κ := (condDistrib X Z P).comap Prod.fst measurable_fst)
    change ∫⁻ z, ∫⁻ y12, g_int (z, y12) ∂(condDistrib (fun ω ↦ (Y₁ ω, Y₂ ω)) Z P z) ∂(P.map Z) = _
    rw [← Measure.lintegral_compProd hg_meas, ← heq_y,
      lintegral_map hg_meas MeasurableEquiv.prodAssoc.measurable]
    change ∫⁻ a, (g_int ∘ MeasurableEquiv.prodAssoc) a
        ∂(P.map (fun ω ↦ (Z ω, Y₁ ω)) ⊗ₘ condDistrib Y₂ (fun ω ↦ (Z ω, Y₁ ω)) P) = _
    rw [Measure.lintegral_compProd (hg_meas.comp MeasurableEquiv.prodAssoc.measurable),
      Measure.compProd_apply hs]
    refine lintegral_congr fun zy1 ↦ ?_
    rw [Kernel.prod_apply, Measure.prod_apply_symm (measurable_prodMk_left hs)]
    refine lintegral_congr fun y2 ↦ ?_
    have hassoc : MeasurableEquiv.prodAssoc (zy1, y2) = (zy1.1, zy1.2, y2) := rfl
    change g_int (MeasurableEquiv.prodAssoc (zy1, y2)) = _
    rw [hassoc]; dsimp [g_int]
    have hsec_eq2 : (fun x : α ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((zy1.1, zy1.2), x, y2)) =
        ((fun x ↦ (x, y2)) ⁻¹' (Prod.mk zy1 ⁻¹' s)).indicator (fun _ ↦ 1) := rfl
    rw [hsec_eq2,
      lintegral_indicator ((measurable_prodMk_left hs).preimage (by fun_prop)), lintegral_const,
      Measure.restrict_apply_univ, one_mul]
  let e_assoc : ((γ × β) × α) × δ ≃ᵐ (γ × β) × α × δ := MeasurableEquiv.prodAssoc
  have h2_lhs :
      (((P.map fun ω ↦ (Z ω, Y₁ ω)) ⊗ₘ condDistrib X (fun ω ↦ (Z ω, Y₁ ω)) P) ⊗ₘ
        condDistrib Y₂ (fun ω ↦ ((Z ω, Y₁ ω), X ω)) P).map e_assoc =
          P.map fun ω ↦ ((Z ω, Y₁ ω), X ω, Y₂ ω) := by
    rw [compProd_map_condDistrib (hZ.prodMk hY₁) hX,
      compProd_map_condDistrib ((hZ.prodMk hY₁).prodMk hX) hY₂,
      AEMeasurable.map_map_of_aemeasurable e_assoc.measurable.aemeasurable
        (((hZ.prodMk hY₁).prodMk hX).prodMk hY₂)]; rfl
  have h2_prod (κ : Kernel (γ × β) α) [IsMarkovKernel κ] :
      (((P.map fun ω ↦ (Z ω, Y₁ ω)) ⊗ₘ κ) ⊗ₘ
        (condDistrib Y₂ (fun ω ↦ (Z ω, Y₁ ω)) P).prodMkRight α).map e_assoc =
          (P.map fun ω ↦ (Z ω, Y₁ ω)) ⊗ₘ (κ ×ₖ condDistrib Y₂ (fun ω ↦ (Z ω, Y₁ ω)) P) := by
    rw [Measure.compProd_assoc']
    congr 1; ext zy1 s hs; rw [Kernel.compProd_apply hs, Kernel.prod_apply' _ _ _ hs]; rfl
  have hfirst :
      klDiv ((P.map fun ω ↦ (Z ω, Y₁ ω)) ⊗ₘ condDistrib X (fun ω ↦ (Z ω, Y₁ ω)) P)
        ((P.map fun ω ↦ (Z ω, Y₁ ω)) ⊗ₘ (condDistrib X Z P).prodMkRight β) =
          condMutualInfoRV X Y₁ Z P := by
    let e_sw : (γ × β) × α ≃ᵐ γ × α × β :=
      MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl γ).prodCongr MeasurableEquiv.prodComm)
    have hl : ((P.map fun ω ↦ (Z ω, Y₁ ω)) ⊗ₘ condDistrib X (fun ω ↦ (Z ω, Y₁ ω)) P).map e_sw =
        P.map fun ω ↦ (Z ω, X ω, Y₁ ω) := by
      rw [compProd_map_condDistrib (hZ.prodMk hY₁) hX,
        AEMeasurable.map_map_of_aemeasurable e_sw.measurable.aemeasurable
          ((hZ.prodMk hY₁).prodMk hX)]; rfl
    have hr : ((P.map fun ω ↦ (Z ω, Y₁ ω)) ⊗ₘ (condDistrib X Z P).prodMkRight β).map e_sw =
        (P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y₁ Z P) := by
      rw [← compProd_map_condDistrib hZ hY₁]
      have he_sw : (e_sw : (γ × β) × α → γ × α × β) =
          (Prod.map id Prod.swap) ∘ MeasurableEquiv.prodAssoc := rfl
      rw [he_sw, ← Measure.map_map (measurable_id.prodMap measurable_swap)
          MeasurableEquiv.prodAssoc.measurable, Measure.compProd_assoc']
      have hkp : condDistrib Y₁ Z P ⊗ₖ (condDistrib X Z P).prodMkRight β =
          condDistrib Y₁ Z P ×ₖ condDistrib X Z P := by
        ext z s hs; rw [Kernel.compProd_apply hs, Kernel.prod_apply' _ _ _ hs]; rfl
      rw [hkp, ← Measure.compProd_map measurable_swap, Kernel.map_prod_swap]
    rw [← klDiv_map_measurableEquiv _ _ e_sw, hl, hr, condMutualInfoRV_def]
  rw [condMutualInfoRV_def, ← klDiv_map_measurableEquiv _ _ e1, h1_lhs, h1_rhs,
    ← h2_lhs, ← h2_prod ((condDistrib X Z P).prodMkRight β), klDiv_map_measurableEquiv,
    InformationTheory.klDiv_compProd_eq_add, hfirst,
    ← klDiv_map_measurableEquiv _ _ e_assoc, h2_lhs,
    h2_prod (condDistrib X (fun ω ↦ (Z ω, Y₁ ω)) P), ← condMutualInfoRV_def]

/-- **Context-aware data processing inequality for conditional mutual information**: for any
measurable map `f : γ × α → δ`, $I_P(f(Z, X); Y \mid Z) \le I_P(X; Y \mid Z)$. -/
theorem condMutualInfoRV_comp_left_le
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace δ] [Nonempty δ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : γ × α → δ} (hf : Measurable f)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV (fun ω ↦ f (Z ω, X ω)) Y Z P ≤ condMutualInfoRV X Y Z P := by
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  have : IsProbabilityMeasure (P.map fun ω ↦ (Z ω, X ω, Y ω)) :=
    isProbMap (hZ.prodMk (hX.prodMk hY))
  let κ_f : Kernel γ δ := (Kernel.id ×ₖ condDistrib X Z P).map f
  have hκ_f : condDistrib (fun ω ↦ f (Z ω, X ω)) Z P =ᵐ[P.map Z] κ_f := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hZ (hf.comp_aemeasurable (hZ.prodMk hX)) ?_
    have hmap : P.map (fun ω ↦ (Z ω, f (Z ω, X ω))) =
        (P.map fun ω ↦ (Z ω, X ω)).map (fun p ↦ (p.1, f p)) := by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_fst.prodMk hf).aemeasurable
        (hZ.prodMk hX)]; rfl
    change P.map (fun ω ↦ (Z ω, f (Z ω, X ω))) = P.map Z ⊗ₘ κ_f
    rw [hmap, ← compProd_map_condDistrib hZ hX]
    ext s hs
    rw [Measure.map_apply (measurable_fst.prodMk hf) hs,
      Measure.compProd_apply ((measurable_fst.prodMk hf) hs), Measure.compProd_apply hs]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.map_apply' _ hf z (measurable_prodMk_left hs),
      Kernel.id_prod_apply' _ z (hf (measurable_prodMk_left hs))]; rfl
  let g : γ × α × β → γ × δ × β := fun ⟨z, x, y⟩ ↦ (z, f (z, x), y)
  have hg : Measurable g := by fun_prop
  have hlhs : (P.map fun ω ↦ (Z ω, X ω, Y ω)).map g = P.map fun ω ↦ (Z ω, f (Z ω, X ω), Y ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hZ.prodMk (hX.prodMk hY))]; rfl
  have hrhs : ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P)).map g =
      (P.map Z) ⊗ₘ (condDistrib (fun ω ↦ f (Z ω, X ω)) Z P ×ₖ condDistrib Y Z P) := by
    have hae_prod : condDistrib (fun ω ↦ f (Z ω, X ω)) Z P ×ₖ condDistrib Y Z P =ᵐ[P.map Z]
        κ_f ×ₖ condDistrib Y Z P := by
      filter_upwards [hκ_f] with z hz; rw [Kernel.prod_apply, Kernel.prod_apply, hz]
    rw [Measure.compProd_congr hae_prod]; ext s hs
    rw [Measure.map_apply hg hs, Measure.compProd_apply (hg hs), Measure.compProd_apply hs]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.prod_apply, Kernel.prod_apply,
      Measure.prod_apply (measurable_prodMk_left (hg hs)),
      Measure.prod_apply (measurable_prodMk_left hs)]
    let fz : α → δ := fun x ↦ f (z, x)
    have hfz : Measurable fz := hf.comp (measurable_const.prodMk measurable_id)
    have hmap_z : κ_f z = (condDistrib X Z P z).map fz := by
      ext t ht
      rw [Kernel.map_apply' _ hf z ht, Kernel.id_prod_apply' _ z (hf ht), Measure.map_apply hfz ht]
      rfl
    rw [hmap_z, lintegral_map (measurable_measure_prodMk_left (measurable_prodMk_left hs)) hfz]; rfl
  rw [condMutualInfoRV_def, condMutualInfoRV_def, ← hlhs, ← hrhs]; exact klDiv_map_le _ _ hg

/-- Context-aware data processing inequality for conditional mutual information in the second
argument: $I_P(X; g(Z, Y) \mid Z) \le I_P(X; Y \mid Z)$. -/
theorem condMutualInfoRV_comp_right_le
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace δ] [Nonempty δ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : γ × β → δ} (hg : Measurable g)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X (fun ω ↦ g (Z ω, Y ω)) Z P ≤ condMutualInfoRV X Y Z P := by
  have hgZ : AEMeasurable (fun ω ↦ g (Z ω, Y ω)) P := hg.comp_aemeasurable (hZ.prodMk hY)
  rw [condMutualInfoRV_comm hX hgZ hZ, condMutualInfoRV_comm hX hY hZ]
  exact condMutualInfoRV_comp_left_le hg hY hX hZ

/-- Unconditional data processing inequality for mutual information when a deterministic function is
computed from the partner variable: $I_P(X; f(Y)) \le I_P(X; Y)$. -/
theorem mutualInfoRV_comp_right_le
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : β → δ} (hf : Measurable f) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X (f ∘ Y) P ≤ mutualInfoRV X Y P := by
  simpa only [Function.id_comp] using
    InformationTheory.mutualInfoRV_comp_le (f := id) (g := f) hX hY measurable_id hf

/-- **Markov-chain mutual information identity**: on a standard Borel sample space, if
`X ⟂ᵢ[Z, hZ; P] Y`, then `I_P(X; (Z, Y)) = I_P(X; Z)`. -/
theorem mutualInfoRV_eq_of_condIndepFun [StandardBorelSpace Ω]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hci : X ⟂ᵢ[Z, hZ; P] Y) :
    mutualInfoRV X (fun ω ↦ (Z ω, Y ω)) P = mutualInfoRV X Z P := by
  rw [mutualInfoRV_prod_right_eq_add_condMutualInfoRV hX.aemeasurable hY.aemeasurable
      hZ.aemeasurable,
    (condMutualInfoRV_eq_zero_iff_condIndepFun hX hY hZ).mpr hci, add_zero]

/-- On a standard Borel sample space, if $S = g(U)$ deterministically and $W \perp\!\!\!\perp U
\mid S$, then $I_P(W; S) = I_P(W; U)$. -/
theorem mutualInfoRV_comp_eq_of_condIndepFun [StandardBorelSpace Ω]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {W : Ω → α} {U : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : β → γ} (hg : Measurable g) (hW : Measurable W) (hU : Measurable U)
    (hci : W ⟂ᵢ[g ∘ U, hg.comp hU; P] U) :
    mutualInfoRV W (g ∘ U) P = mutualInfoRV W U P := by
  rw [← mutualInfoRV_eq_of_condIndepFun hW hU (hg.comp hU) hci]
  let φ : β → γ × β := fun u ↦ (g u, u)
  have hφ : Measurable φ := hg.prodMk measurable_id
  exact le_antisymm (mutualInfoRV_comp_right_le hφ hW.aemeasurable hU.aemeasurable)
    (mutualInfoRV_comp_right_le (f := Prod.snd) measurable_snd hW.aemeasurable
      (hφ.comp hU).aemeasurable)

private lemma condDistrib_comap_retraction {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    {V : Ω → E} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : γ → δ} {r : δ → γ} (hι : Measurable ι) (hr : Measurable r) (hret : ∀ z, r (ι z) = z)
    (hV : AEMeasurable V P) (hZ : AEMeasurable Z P) :
    (condDistrib V (ι ∘ Z) P).comap ι hι =ᵐ[P.map Z] condDistrib V Z P := by
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  have : IsProbabilityMeasure (P.map (ι ∘ Z)) := isProbMap (hι.comp_aemeasurable hZ)
  have hcomp_eq : P.map (fun ω ↦ (ι (Z ω), V ω)) =
      P.map (ι ∘ Z) ⊗ₘ (condDistrib V Z P).comap r hr := by
    have hmap_eq : P.map (fun ω ↦ (ι (Z ω), V ω)) =
        (P.map Z ⊗ₘ condDistrib V Z P).map (Prod.map ι id) := by
      rw [compProd_map_condDistrib hZ hV,
        AEMeasurable.map_map_of_aemeasurable (hι.prodMap measurable_id).aemeasurable
          (hZ.prodMk hV)]; rfl
    rw [hmap_eq]; ext s hs
    rw [Measure.map_apply (hι.prodMap measurable_id) hs,
      Measure.compProd_apply ((hι.prodMap measurable_id) hs), Measure.compProd_apply hs,
      show P.map (ι ∘ Z) = (P.map Z).map ι from
        (AEMeasurable.map_map_of_aemeasurable hι.aemeasurable hZ).symm,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hι]
    refine lintegral_congr fun z ↦ ?_; rw [Kernel.comap_apply, hret z]; rfl
  have hae_ι := condDistrib_ae_eq_of_measure_eq_compProd (hι.comp_aemeasurable hZ) hV hcomp_eq
  have hae_z : ∀ᵐ z ∂(P.map Z),
      condDistrib V (ι ∘ Z) P (ι z) = ((condDistrib V Z P).comap r hr) (ι z) := by
    rw [show P.map (ι ∘ Z) = (P.map Z).map ι from
      (AEMeasurable.map_map_of_aemeasurable hι.aemeasurable hZ).symm] at hae_ι
    exact ae_of_ae_map hι.aemeasurable hae_ι
  filter_upwards [hae_z] with z hz; rw [Kernel.comap_apply, hz, Kernel.comap_apply, hret z]

/-- Invariance of `condMutualInfoRV` under measurable retractions on the conditioning variable: if
`r ∘ ι = id`, then `I_P(X; Y ∣ ι ∘ Z) = I_P(X; Y ∣ Z)`. -/
theorem condMutualInfoRV_comp_retraction_cond
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : γ → δ} {r : δ → γ} (hι : Measurable ι) (hr : Measurable r) (hret : ∀ z, r (ι z) = z)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y (ι ∘ Z) P = condMutualInfoRV X Y Z P := by
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  have : IsProbabilityMeasure (P.map (ι ∘ Z)) := isProbMap (hι.comp_aemeasurable hZ)
  have : IsProbabilityMeasure (P.map fun ω ↦ (Z ω, X ω, Y ω)) :=
    isProbMap (hZ.prodMk (hX.prodMk hY))
  have : IsProbabilityMeasure (P.map fun ω ↦ ((ι ∘ Z) ω, X ω, Y ω)) :=
    isProbMap ((hι.comp_aemeasurable hZ).prodMk (hX.prodMk hY))
  let F : γ × α × β → δ × α × β := Prod.map ι id
  let G : δ × α × β → γ × α × β := Prod.map r id
  have hF : Measurable F := hι.prodMap measurable_id
  have hG : Measurable G := hr.prodMap measurable_id
  have hlhs_F : (P.map fun ω ↦ (Z ω, X ω, Y ω)).map F = P.map fun ω ↦ ((ι ∘ Z) ω, X ω, Y ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable (hZ.prodMk (hX.prodMk hY))]; rfl
  have hlhs_G : (P.map fun ω ↦ ((ι ∘ Z) ω, X ω, Y ω)).map G = P.map fun ω ↦ (Z ω, X ω, Y ω) := by
    rw [← hlhs_F, Measure.map_map hG hF, show G ∘ F = id by ext ⟨z, x, y⟩ <;> simp [F, G, hret],
      Measure.map_id]
  have hrhs_F : ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P)).map F =
      (P.map (ι ∘ Z)) ⊗ₘ (condDistrib X (ι ∘ Z) P ×ₖ condDistrib Y (ι ∘ Z) P) := by
    have hae_prod : (condDistrib X Z P ×ₖ condDistrib Y Z P) =ᵐ[P.map Z]
        ((condDistrib X (ι ∘ Z) P).comap ι hι ×ₖ (condDistrib Y (ι ∘ Z) P).comap ι hι) := by
      filter_upwards [condDistrib_comap_retraction hι hr hret hX hZ,
        condDistrib_comap_retraction hι hr hret hY hZ] with z hXz hYz
      rw [Kernel.prod_apply, Kernel.prod_apply, hXz, hYz]
    rw [Measure.compProd_congr hae_prod]; ext s hs
    rw [Measure.map_apply hF hs, Measure.compProd_apply (hF hs), Measure.compProd_apply hs,
      show P.map (ι ∘ Z) = (P.map Z).map ι from
        (AEMeasurable.map_map_of_aemeasurable hι.aemeasurable hZ).symm,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hι]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]; rfl
  have hrhs_G :
      ((P.map (ι ∘ Z)) ⊗ₘ (condDistrib X (ι ∘ Z) P ×ₖ condDistrib Y (ι ∘ Z) P)).map G =
        (P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P) := by
    rw [← hrhs_F, Measure.map_map hG hF, show G ∘ F = id by ext ⟨z, x, y⟩ <;> simp [F, G, hret],
      Measure.map_id]
  refine le_antisymm ?_ ?_
  · rw [condMutualInfoRV_def, condMutualInfoRV_def, ← hlhs_F, ← hrhs_F]; exact klDiv_map_le _ _ hF
  · rw [condMutualInfoRV_def, condMutualInfoRV_def, ← hlhs_G, ← hrhs_G]; exact klDiv_map_le _ _ hG

/-- Adding a deterministic function `f ∘ Z` to the conditioning variable leaves conditional mutual
information unchanged: `I_P(X; Y ∣ (Z, f ∘ Z)) = I_P(X; Y ∣ Z)`. -/
theorem condMutualInfoRV_prod_comp_self
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : γ → δ} (hf : Measurable f)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y (fun ω ↦ (Z ω, f (Z ω))) P = condMutualInfoRV X Y Z P :=
  condMutualInfoRV_comp_retraction_cond (ι := fun z ↦ (z, f z)) (r := Prod.fst)
    (measurable_id.prodMk hf) measurable_fst (fun _ ↦ rfl) hX hY hZ

/-- Conditioning reduction under conditional independence: on a standard Borel sample space, if
`(X, Y) ⟂ᵢ[g ∘ Z; P] Z`, then `I_P(X; Y ∣ Z) = I_P(X; Y ∣ g ∘ Z)`. -/
theorem condMutualInfoRV_eq_of_condIndepFun_pair [StandardBorelSpace Ω]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : γ → δ} (hg : Measurable g)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hci : (fun ω ↦ (X ω, Y ω)) ⟂ᵢ[g ∘ Z, hg.comp hZ; P] Z) :
    condMutualInfoRV X Y Z P = condMutualInfoRV X Y (g ∘ Z) P := by
  let W : Ω → δ := g ∘ Z
  have hW : Measurable W := hg.comp hZ
  have h0_XY : condMutualInfoRV (fun ω ↦ (X ω, Y ω)) Z W P = 0 :=
    (condMutualInfoRV_eq_zero_iff_condIndepFun (hX.prodMk hY) hZ hW).mpr hci
  have h0_X : condMutualInfoRV X Z W P = 0 := by
    rw [← nonpos_iff_eq_zero, ← h0_XY]
    exact condMutualInfoRV_comp_left_le (P := P) (f := fun p : δ × (α × β) ↦ p.2.1) (by fun_prop)
      (hX.prodMk hY).aemeasurable hZ.aemeasurable hW.aemeasurable
  have h0_Y : condMutualInfoRV Y Z W P = 0 := by
    rw [← nonpos_iff_eq_zero, ← h0_XY]
    exact condMutualInfoRV_comp_left_le (P := P) (f := fun p : δ × (α × β) ↦ p.2.2) (by fun_prop)
      (hX.prodMk hY).aemeasurable hZ.aemeasurable hW.aemeasurable
  have hchain1 := condMutualInfoRV_prod_right_eq_add
    (P := P) (X := Z) (Y₁ := X) (Y₂ := Y) (Z := W)
    hZ.aemeasurable hX.aemeasurable hY.aemeasurable hW.aemeasurable
  rw [condMutualInfoRV_comm hZ.aemeasurable (hX.prodMk hY).aemeasurable hW.aemeasurable, h0_XY,
    condMutualInfoRV_comm hZ.aemeasurable hX.aemeasurable hW.aemeasurable, h0_X, zero_add,
    eq_comm] at hchain1
  have h0_ZWX : condMutualInfoRV Y Z (fun ω ↦ (W ω, X ω)) P = 0 := by
    rwa [condMutualInfoRV_comm hY.aemeasurable hZ.aemeasurable (hW.prodMk hX).aemeasurable]
  have hchain2 := condMutualInfoRV_prod_right_eq_add
    (P := P) (X := Y) (Y₁ := X) (Y₂ := Z) (Z := W)
    hY.aemeasurable hX.aemeasurable hZ.aemeasurable hW.aemeasurable
  rw [h0_ZWX, add_zero] at hchain2
  have hchain3 := condMutualInfoRV_prod_right_eq_add
    (P := P) (X := Y) (Y₁ := Z) (Y₂ := X) (Z := W)
    hY.aemeasurable hZ.aemeasurable hX.aemeasurable hW.aemeasurable
  have hswap_cond : condMutualInfoRV Y X (fun ω ↦ (W ω, Z ω)) P = condMutualInfoRV Y X Z P :=
    condMutualInfoRV_comp_retraction_cond (P := P) (ι := fun z ↦ (g z, z)) (r := Prod.snd)
      (hg.prodMk measurable_id) measurable_snd (fun _ ↦ rfl)
      hY.aemeasurable hX.aemeasurable hZ.aemeasurable
  have hswap_pair :
      condMutualInfoRV Y (fun ω ↦ (X ω, Z ω)) W P =
        condMutualInfoRV Y (fun ω ↦ (Z ω, X ω)) W P :=
    le_antisymm
      (condMutualInfoRV_comp_right_le (P := P) (g := fun p : δ × (γ × α) ↦ (p.2.2, p.2.1))
        (by fun_prop) hY.aemeasurable (hZ.prodMk hX).aemeasurable hW.aemeasurable)
      (condMutualInfoRV_comp_right_le (P := P) (g := fun p : δ × (α × γ) ↦ (p.2.2, p.2.1))
        (by fun_prop) hY.aemeasurable (hX.prodMk hZ).aemeasurable hW.aemeasurable)
  rw [hswap_pair, hchain3, h0_Y, zero_add, hswap_cond] at hchain2
  rw [condMutualInfoRV_comm hX.aemeasurable hY.aemeasurable hZ.aemeasurable,
    condMutualInfoRV_comm hX.aemeasurable hY.aemeasurable hW.aemeasurable, hchain2]

/-- If `Z` is independent of `(X, Y)`, then `I_P(X; Y ∣ Z) = I_P(X; Y)`. -/
theorem condMutualInfoRV_of_indepFun
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hind : (fun ω ↦ (X ω, Y ω)) ⟂ᵢ[P] Z) :
    condMutualInfoRV X Y Z P = mutualInfoRV X Y P := by
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  have : IsProbabilityMeasure (P.map X) := isProbMap hX
  have : IsProbabilityMeasure (P.map Y) := isProbMap hY
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω)) := isProbMap (hX.prodMk hY)
  have hcondX : condDistrib X Z P =ᵐ[P.map Z] Kernel.const γ (P.map X) :=
    condDistrib_ae_eq_of_measure_eq_compProd hZ hX
      (by rw [Measure.compProd_const,
            (hind.comp measurable_fst measurable_id).symm.map_prod_eq_prod_map_map hZ hX])
  have hcondY : condDistrib Y Z P =ᵐ[P.map Z] Kernel.const γ (P.map Y) :=
    condDistrib_ae_eq_of_measure_eq_compProd hZ hY
      (by rw [Measure.compProd_const,
            (hind.comp measurable_snd measurable_id).symm.map_prod_eq_prod_map_map hZ hY])
  have hprod_ae : condDistrib X Z P ×ₖ condDistrib Y Z P =ᵐ[P.map Z]
      Kernel.const γ ((P.map X).prod (P.map Y)) := by
    filter_upwards [hcondX, hcondY] with z hXz hYz
    rw [Kernel.prod_apply, hXz, hYz, Kernel.const_apply, Kernel.const_apply, Kernel.const_apply]
  rw [condMutualInfoRV_def, Measure.compProd_congr hprod_ae, Measure.compProd_const,
    hind.symm.map_prod_eq_prod_map_map hZ (hX.prodMk hY),
    Measure.klDiv_prod_right, measure_univ, one_mul, mutualInfoRV_def, mutualInfo_def,
    Measure.fst_map_prodMk₀ hX hY, Measure.snd_map_prodMk₀ hX hY]

/-- Conditioning on a constant variable reduces `condMutualInfoRV` to `mutualInfoRV`. -/
theorem condMutualInfoRV_const
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (c : γ) :
    condMutualInfoRV X Y (fun _ ↦ c) P = mutualInfoRV X Y P :=
  condMutualInfoRV_of_indepFun hX hY aemeasurable_const
    (indepFun_const_right (fun ω ↦ (X ω, Y ω)) c)

end CondMutualInfo

/-! ### 2. Finite-index conditioning average and finite-alphabet upper bounds -/

section FiniteBounds

variable {Ω α β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace ι]

private lemma condDistrib_apply_eq_map_cond [Finite ι] [MeasurableSingletonClass ι]
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {V : Ω → E} {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : Measurable V) (hK : Measurable K) {k : ι} (hk : P (K ⁻¹' {k}) ≠ 0) :
    condDistrib V K P k = (P[|K ⁻¹' {k}]).map V := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  let fη : ι → Measure E := fun i ↦
    if P (K ⁻¹' {i}) ≠ 0 then (P[|K ⁻¹' {i}]).map V else P.map V
  let η : Kernel ι E := Kernel.ofFunOfCountable fη
  have hη_app (i : ι) : η i = fη i := rfl
  have : IsMarkovKernel η := by
    refine ⟨fun i ↦ ?_⟩
    rw [hη_app]; dsimp only [fη]
    split_ifs with hi
    · have : IsProbabilityMeasure (P[|K ⁻¹' {i}]) := cond_isProbabilityMeasure hi
      exact isProbMap hV.aemeasurable
    · exact isProbMap hV.aemeasurable
  have hcomp : P.map K ⊗ₘ η = P.map (fun ω ↦ (K ω, V ω)) := by
    ext s hs
    rw [Measure.compProd_apply hs, lintegral_fintype,
      Measure.map_apply (hK.prodMk hV) hs]
    have hpart : ((fun ω ↦ (K ω, V ω)) ⁻¹' s) =
        ⋃ i : ι, (K ⁻¹' {i}) ∩ (V ⁻¹' (Prod.mk i ⁻¹' s)) := by
      ext ω; simp
    rw [hpart, measure_iUnion (fun i j hij ↦ Disjoint.mono inf_le_left inf_le_left
      (Disjoint.preimage K (disjoint_singleton.mpr hij)))
      (fun i ↦ (hK (measurableSet_singleton i)).inter (hV (measurable_prodMk_left hs))),
      tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_apply hK (measurableSet_singleton i)]
    by_cases hi : P (K ⁻¹' {i}) = 0
    · have h0 : P (K ⁻¹' {i} ∩ V ⁻¹' (Prod.mk i ⁻¹' s)) = 0 :=
        measure_mono_null inter_subset_left hi
      rw [hi, mul_zero, h0]
    · rw [hη_app]; dsimp only [fη]; rw [ite_eq_left hi,
        Measure.map_apply hV (measurable_prodMk_left hs),
        cond_apply (hK (measurableSet_singleton i)),
        mul_comm, ← mul_assoc,
        ENNReal.mul_inv_cancel hi (measure_ne_top P _), one_mul]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd hK.aemeasurable hV.aemeasurable hcomp.symm
  have hpos : (P.map K) {k} ≠ 0 := by
    rwa [Measure.map_apply hK (measurableSet_singleton k)]
  have hmem : condDistrib V K P k = η k := by
    by_contra hnot
    exact hpos (measure_mono_null (singleton_subset_iff.mpr hnot) hae)
  rw [hmem, hη_app]; dsimp only [fη]; exact ite_eq_left hk

/-- **Discrete conditioning decomposition of `condMutualInfoRV`**: for a finite conditioning type
`ι`, conditional mutual information equals the weighted sum of fiber mutual informations under the
elementary conditional measures `P[|K ⁻¹' {k}]`. -/
theorem condMutualInfoRV_fintype_eq_sum [Fintype ι] [MeasurableSingletonClass ι]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hK : Measurable K) :
    condMutualInfoRV X Y K P =
      ∑ k : ι, P (K ⁻¹' {k}) * mutualInfoRV X Y (P[|K ⁻¹' {k}]) := by
  rw [condMutualInfoRV_eq_lintegral hX.aemeasurable hY.aemeasurable hK.aemeasurable,
    lintegral_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.map_apply hK (measurableSet_singleton k), mul_comm]
  by_cases hk : P (K ⁻¹' {k}) = 0
  · simp [hk]
  · have : IsProbabilityMeasure (P[|K ⁻¹' {k}]) := cond_isProbabilityMeasure hk
    rw [condDistrib_apply_eq_map_cond (hX.prodMk hY) hK hk,
      condDistrib_apply_eq_map_cond hX hK hk,
      condDistrib_apply_eq_map_cond hY hK hk,
      mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk hX hY, Measure.snd_map_prodMk hX hY]

/-- **Uniform finite-index conditioning average**: when `K : Ω → ι` is independent of `W` and
uniformly distributed on a nonempty finite type `ι` (`P (K ⁻¹' {k}) = (Fintype.card ι)⁻¹` for every
`k`), conditional mutual information $I_P(X(W, K); Y(W, K) \mid K)$ equals the uniform average
$\frac{1}{|\iota|} \sum_k I_P(X(W, k); Y(W, k))$. -/
theorem condMutualInfoRV_uniform_fintype_eq_sum {W_sp : Type*} [MeasurableSpace W_sp]
    [Fintype ι] [MeasurableSingletonClass ι]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {W : Ω → W_sp} {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    {fx : W_sp × ι → α} {fy : W_sp × ι → β}
    (hW : Measurable W) (hK : Measurable K) (hfx : Measurable fx) (hfy : Measurable fy)
    (hind : W ⟂ᵢ[P] K) (hunif : ∀ k : ι, P (K ⁻¹' {k}) = (Fintype.card ι : ℝ≥0∞)⁻¹) :
    condMutualInfoRV (fun ω ↦ fx (W ω, K ω)) (fun ω ↦ fy (W ω, K ω)) K P =
      (Fintype.card ι : ℝ≥0∞)⁻¹ *
        ∑ k : ι, mutualInfoRV (fun ω ↦ fx (W ω, k)) (fun ω ↦ fy (W ω, k)) P := by
  have hmx : Measurable (fun ω ↦ fx (W ω, K ω)) := hfx.comp (hW.prodMk hK)
  have hmy : Measurable (fun ω ↦ fy (W ω, K ω)) := hfy.comp (hW.prodMk hK)
  rw [condMutualInfoRV_fintype_eq_sum hmx hmy hK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_ne : P (K ⁻¹' {k}) ≠ 0 := by
    rw [hunif k]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  rw [hunif k]; congr 1
  have hlaw_eq :
      (P[|K ⁻¹' {k}]).map (fun ω ↦ (fx (W ω, K ω), fy (W ω, K ω))) =
        P.map (fun ω ↦ (fx (W ω, k), fy (W ω, k))) := by
    let fk : W_sp → α × β := fun w ↦ (fx (w, k), fy (w, k))
    have hfk : Measurable fk :=
      (hfx.comp (measurable_id.prodMk measurable_const)).prodMk
        (hfy.comp (measurable_id.prodMk measurable_const))
    have hfkW : Measurable (fun ω ↦ (fx (W ω, k), fy (W ω, k))) := hfk.comp hW
    ext s hs
    rw [Measure.map_apply (hmx.prodMk hmy) hs, Measure.map_apply hfkW hs,
      cond_apply (hK (measurableSet_singleton k))]
    have hinter : K ⁻¹' {k} ∩ (fun ω ↦ (fx (W ω, K ω), fy (W ω, K ω))) ⁻¹' s =
        K ⁻¹' {k} ∩ W ⁻¹' (fk ⁻¹' s) := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, fk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩
    rw [hinter,
      hind.symm.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k) (hfk hs),
      ← mul_assoc, ENNReal.inv_mul_cancel hk_ne (measure_ne_top P _), one_mul]
    rfl
  rw [mutualInfoRV_def, mutualInfoRV_def, hlaw_eq]

/-- **Finite-alphabet mutual information upper bound**: if `α` is a nonempty `Fintype` with
measurable singletons, then $I(\rho) \le \log |\alpha|$ for any probability measure $\rho$ on
$\alpha \times \beta$. -/
theorem mutualInfo_fintype_left_le_log_card [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ ≤ ENNReal.ofReal (Real.log (Fintype.card α)) := by
  let u : Measure α := uniformOn Set.univ
  have : IsProbabilityMeasure u := instIsProbabilityMeasure_uniformOn_univ
  have hle_kl : mutualInfo ρ ≤ klDiv ρ (u.prod ρ.snd) := by
    rw [klDiv_prod_snd_eq_mutualInfo_add]; exact le_self_add
  refine hle_kl.trans ?_
  have hcard_ne0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_top : (Fintype.card α : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hu_sing (a : α) : u {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ, Measure.count_singleton, one_div]
  have hle_dom : ρ ≤ (Fintype.card α : ℝ≥0∞) • (u.prod ρ.snd) := by
    intro s
    calc ρ s ≤ ρ (toMeasurable (u.prod ρ.snd) s) := measure_mono (subset_toMeasurable _ _)
      _ ≤ ((Fintype.card α : ℝ≥0∞) • (u.prod ρ.snd)) (toMeasurable (u.prod ρ.snd) s) := by
          set t := toMeasurable (u.prod ρ.snd) s
          have ht : MeasurableSet t := measurableSet_toMeasurable _ _
          have hpart : t = ⋃ a : α, ({a} : Set α) ×ˢ (Prod.mk a ⁻¹' t) := by
            ext ⟨a, b⟩; simp
          rw [smul_apply, smul_eq_mul, Measure.prod_apply ht, lintegral_fintype, Finset.mul_sum]
          have hdisj : Pairwise fun a₁ a₂ : α ↦
              Disjoint (({a₁} : Set α) ×ˢ (Prod.mk a₁ ⁻¹' t))
                (({a₂} : Set α) ×ˢ (Prod.mk a₂ ⁻¹' t)) := by
            intro a₁ a₂ ha; rw [Set.disjoint_left]; rintro ⟨x, _⟩ ⟨rfl, _⟩ ⟨hx, _⟩
            exact ha (mem_singleton_iff.mp hx)
          conv_lhs =>
            rw [hpart, measure_iUnion hdisj
              (fun a ↦ (measurableSet_singleton a).prod (measurable_prodMk_left ht)),
              tsum_fintype]
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [mul_comm (ρ.snd _) (u {a}), hu_sing a, ← mul_assoc,
            ENNReal.mul_inv_cancel hcard_ne0 hcard_top, one_mul,
            Measure.snd_apply (measurable_prodMk_left ht)]
          exact measure_mono fun p hp ↦ hp.2
      _ = ((Fintype.card α : ℝ≥0∞) • (u.prod ρ.snd)) s := by
          simp only [smul_apply, smul_eq_mul, measure_toMeasurable]
  have hac : ρ ≪ u.prod ρ.snd := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    exact nonpos_iff_eq_zero.mp ((hle_dom s).trans (by simp [hs]))
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hrn_le : ∀ᵐ p ∂(u.prod ρ.snd), (ρ.rnDeriv (u.prod ρ.snd) p).toReal ≤ Fintype.card α := by
    have : IsFiniteMeasure ((Fintype.card α : ℝ≥0∞) • (u.prod ρ.snd)) := by
      refine ⟨?_⟩; simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hcard_top.lt_top (measure_lt_top _ _)
    have hac_smul : u.prod ρ.snd ≪ (Fintype.card α : ℝ≥0∞) • (u.prod ρ.snd) :=
      Measure.absolutelyContinuous_smul hcard_ne0
    filter_upwards [hac_smul.ae_le (Measure.rnDeriv_le_one_of_le hle_dom),
      Measure.rnDeriv_smul_right_of_ne_top ρ (u.prod ρ.snd) hcard_ne0 hcard_top] with p h1 hsm
    simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul] at h1 hsm
    rw [hsm, ENNReal.inv_mul_le_iff hcard_ne0 hcard_top, mul_one] at h1
    exact (ENNReal.toReal_mono hcard_top h1).trans_eq (ENNReal.toReal_natCast _)
  have hpt : ∀ᵐ p ∂(u.prod ρ.snd),
      klFun (ρ.rnDeriv (u.prod ρ.snd) p).toReal ≤
        (ρ.rnDeriv (u.prod ρ.snd) p).toReal * Real.log (Fintype.card α) + 1 -
          (ρ.rnDeriv (u.prod ρ.snd) p).toReal := by
    filter_upwards [hrn_le] with p hp
    set r := (ρ.rnDeriv (u.prod ρ.snd) p).toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    rw [klFun_apply]
    rcases hr0.eq_or_lt with h0 | hr_pos
    · simp [← h0]
    · have hlog : Real.log r ≤ Real.log (Fintype.card α) := Real.log_le_log hr_pos hp
      nlinarith
  have hint_u : Integrable (fun p ↦ (ρ.rnDeriv (u.prod ρ.snd) p).toReal) (u.prod ρ.snd) :=
    Measure.integrable_toReal_rnDeriv
  have hint_1 : Integrable
      (fun p ↦ (ρ.rnDeriv (u.prod ρ.snd) p).toReal * Real.log (Fintype.card α) + 1)
      (u.prod ρ.snd) :=
    (hint_u.mul_const _).add (integrable_const 1)
  have hint_rhs : Integrable
      (fun p ↦ (ρ.rnDeriv (u.prod ρ.snd) p).toReal * Real.log (Fintype.card α) + 1 -
        (ρ.rnDeriv (u.prod ρ.snd) p).toReal) (u.prod ρ.snd) := hint_1.sub hint_u
  have hnn_rhs : ∀ᵐ p ∂(u.prod ρ.snd),
      0 ≤ (ρ.rnDeriv (u.prod ρ.snd) p).toReal * Real.log (Fintype.card α) + 1 -
        (ρ.rnDeriv (u.prod ρ.snd) p).toReal :=
    hpt.mono fun _ hx ↦ (klFun_nonneg ENNReal.toReal_nonneg).trans hx
  refine (lintegral_mono_ae (hpt.mono fun _ ↦ ENNReal.ofReal_le_ofReal)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha1 := integral_sub hint_1 hint_u
  have ha2 := integral_add (hint_u.mul_const (Real.log (Fintype.card α))) (integrable_const 1)
  rw [ha1, ha2, integral_mul_const, Measure.integral_toReal_rnDeriv hac, integral_const]
  simp only [probReal_univ, smul_eq_mul]; linarith

/-- **Finite-alphabet upper bound for `mutualInfoRV`**: when `X : Ω → α` takes values in a nonempty
`Fintype` with measurable singletons, $I_P(X; Y) \le \log |\alpha|$. -/
theorem mutualInfoRV_fintype_le_log_card [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P ≤ ENNReal.ofReal (Real.log (Fintype.card α)) := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω)) := isProbMap (hX.prodMk hY)
  rw [mutualInfoRV_def]
  exact mutualInfo_fintype_left_le_log_card _

/-- **Finite-alphabet upper bound for `condMutualInfoRV`**: when `X : Ω → α` takes values in a
nonempty `Fintype` with measurable singletons, $I_P(X; Y \mid Z) \le \log |\alpha|$. -/
theorem condMutualInfoRV_fintype_le_log_card {γ : Type*} [MeasurableSpace γ]
    [Fintype α] [Nonempty α] [MeasurableSingletonClass α] [StandardBorelSpace α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y Z P ≤ ENNReal.ofReal (Real.log (Fintype.card α)) := by
  have : IsProbabilityMeasure (P.map Z) := isProbMap hZ
  rw [condMutualInfoRV_eq_lintegral hX hY hZ]
  have hae : ∀ᵐ z ∂(P.map Z),
      klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z)
        ((condDistrib X Z P z).prod (condDistrib Y Z P z)) ≤
          ENNReal.ofReal (Real.log (Fintype.card α)) := by
    have hfst : ∀ᵐ z ∂(P.map Z),
        (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z).fst = condDistrib X Z P z := by
      have hcomp : P.map Z ⊗ₘ (condDistrib (fun ω ↦ (X ω, Y ω)) Z P).map Prod.fst =
          P.map (fun ω ↦ (Z ω, X ω)) := by
        have h := Measure.compProd_map (μ := P.map Z)
          (κ := condDistrib (fun ω ↦ (X ω, Y ω)) Z P) measurable_fst
        rw [compProd_map_condDistrib hZ (hX.prodMk hY),
          AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap measurable_fst).aemeasurable
            (hZ.prodMk (hX.prodMk hY))] at h
        exact h
      filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hZ hX hcomp.symm] with z hz
      rw [hz, Kernel.map_apply _ measurable_fst]; rfl
    have hsnd : ∀ᵐ z ∂(P.map Z),
        (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z).snd = condDistrib Y Z P z := by
      have hcomp : P.map Z ⊗ₘ (condDistrib (fun ω ↦ (X ω, Y ω)) Z P).map Prod.snd =
          P.map (fun ω ↦ (Z ω, Y ω)) := by
        have h := Measure.compProd_map (μ := P.map Z)
          (κ := condDistrib (fun ω ↦ (X ω, Y ω)) Z P) measurable_snd
        rw [compProd_map_condDistrib hZ (hX.prodMk hY),
          AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap measurable_snd).aemeasurable
            (hZ.prodMk (hX.prodMk hY))] at h
        exact h
      filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hZ hY hcomp.symm] with z hz
      rw [hz, Kernel.map_apply _ measurable_snd]; rfl
    filter_upwards [hfst, hsnd] with z hfz hsz
    rw [← hfz, ← hsz, ← mutualInfo_def]
    exact mutualInfo_fintype_left_le_log_card _
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- Real-valued finite-alphabet upper bound $I_P(X; Y \mid Z) \le \log |\alpha|$. -/
theorem condMutualInfoRVReal_fintype_le_log_card {γ : Type*} [MeasurableSpace γ]
    [Fintype α] [Nonempty α] [MeasurableSingletonClass α] [StandardBorelSpace α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRVReal X Y Z P ≤ Real.log (Fintype.card α) := by
  have hlog_nn : 0 ≤ Real.log (Fintype.card α) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (condMutualInfoRV_fintype_le_log_card hX hY hZ)
  rwa [ENNReal.toReal_ofReal hlog_nn, ← condMutualInfoRVReal_def] at h

end FiniteBounds

end Papers.arxiv_2610_16233
