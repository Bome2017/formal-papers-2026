module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, "Minimax Quantile
Lower Bounds for Interactive Statistical Decision Making with Privacy", arXiv:2606.23096 (v1),
https://arxiv.org/abs/2606.23096. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2606_23096/README.md. -/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Papers.arxiv_2606_23096.Defs
public import Papers.arxiv_2606_23096.Fano
public import Papers.arxiv_2606_23096.LeCam
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Mutual-Information Privacy as a Constrained Admissible Decision Class

This module formalizes Section V.A, Remark 4, and Section V.B of
Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, *"Minimax Quantile
Lower Bounds for Interactive Statistical Decision Making with Privacy"* (`arXiv:2606.23096v1`):

1. **Two-stage and composed MI-private decision classes (Section V.A)**: two-stage joint and output
   laws `twoStageJointSY` and `twoStageOutputLaw`, kernel feasibility `IsMIFeasibleKernel`,
   `twoStagePrivateMinimaxQuantile`, composed admissibility
   `IsMIPrivateRule` and `MIPrivateClass`, private risk and quantiles `privateMinimaxRisk`,
   `privateStrictMinimaxQuantile`, `privateLowerMinimaxQuantile`, budget antitonicity, and
   two-stage equivalence.
2. **Relation to local differential privacy (Section V.A, Remark 4)**: measure-theoretic local DP
   kernels `IsLocalDPKernel`, the KL/MI bound `mutualInfo_compProd_le_of_isLocalDPKernel`, discrete
   pure-DP bridge `isLocalDPKernel_discreteChannelKernel`, admissible class inclusion, and minimax
   quantile comparisons `privateStrictMinimaxQuantile_le_ldpStrictMinimaxQuantile` and
   `privateLowerMinimaxQuantile_le_ldpLowerMinimaxQuantile`.
3. **Private minimax-quantile corollaries (Section V.B, Corollaries 1–4)**:
   `private_quantile_to_expectation`, `private_lower_minimax_quantile_relation`,
   `private_hp_interactive_fano`, and `private_hp_interactive_lecam`.

## Main declarations

- `Papers.arxiv_2606_23096.twoStageJointSY`, `Papers.arxiv_2606_23096.twoStageOutputLaw`,
  `Papers.arxiv_2606_23096.IsMIFeasibleKernel`,
  `Papers.arxiv_2606_23096.twoStagePrivateMinimaxQuantile`: two-stage MI-private minimax
  formulation.
- `Papers.arxiv_2606_23096.IsMIPrivateRule`, `Papers.arxiv_2606_23096.MIPrivateClass`,
  `Papers.arxiv_2606_23096.privateStrictMinimaxQuantile`,
  `Papers.arxiv_2606_23096.privateLowerMinimaxQuantile`,
  `Papers.arxiv_2606_23096.twoStagePrivateMinimaxQuantile_eq_privateStrictMinimaxQuantile`:
  composed MI-private decision class and equivalence with the two-stage architecture.
- `Papers.arxiv_2606_23096.IsLocalDPKernel`,
  `Papers.arxiv_2606_23096.mutualInfo_compProd_le_of_isLocalDPKernel`,
  `Papers.arxiv_2606_23096.privateStrictMinimaxQuantile_le_ldpStrictMinimaxQuantile`:
  LDP-to-MI inclusion and minimax quantile comparison (Section V.A, Remark 4).
- `Papers.arxiv_2606_23096.private_quantile_to_expectation`,
  `Papers.arxiv_2606_23096.private_lower_minimax_quantile_relation`,
  `Papers.arxiv_2606_23096.private_hp_interactive_fano`,
  `Papers.arxiv_2606_23096.private_hp_interactive_lecam`: MI-private minimax quantile
  corollaries (Section V.B, Corollaries 1–4).

## Source correspondence

- `\label{eq:mi-private-two-stage}` → `Papers.arxiv_2606_23096.twoStageJointSY`,
  `Papers.arxiv_2606_23096.twoStageOutputLaw`, `Papers.arxiv_2606_23096.IsMIFeasibleKernel`,
  `Papers.arxiv_2606_23096.twoStagePrivateMinimaxQuantile`
- `\label{eq:mi-private-composed}`, `\label{eq:mi-private-lower}` →
  `Papers.arxiv_2606_23096.IsMIPrivateRule`, `Papers.arxiv_2606_23096.MIPrivateClass`,
  `Papers.arxiv_2606_23096.privateOutputLaw`,
  `Papers.arxiv_2606_23096.privateStrictMinimaxQuantile`,
  `Papers.arxiv_2606_23096.privateLowerMinimaxQuantile`,
  `Papers.arxiv_2606_23096.twoStagePrivateMinimaxQuantile_eq_privateStrictMinimaxQuantile`
- `\label{sec:mi-private}` (Remark 4 & Corollary 3) →
  `Papers.arxiv_2606_23096.IsLocalDPKernel`,
  `Papers.arxiv_2606_23096.mutualInfo_compProd_le_of_isLocalDPKernel`,
  `Papers.arxiv_2606_23096.privateStrictMinimaxQuantile_le_ldpStrictMinimaxQuantile`,
  `Papers.arxiv_2606_23096.private_hp_interactive_fano`
- `\label{cor:private-quantile-to-expectation}` (Corollary 1) →
  `Papers.arxiv_2606_23096.private_quantile_to_expectation`
- `\label{cor:private-lower-minimax-quantile-relation}` (Corollary 2) →
  `Papers.arxiv_2606_23096.private_lower_minimax_quantile_relation`
- `\label{cor:private-hp-lecam}` (Corollary 4) →
  `Papers.arxiv_2606_23096.private_hp_interactive_lecam`,
  `Papers.arxiv_2606_23096.private_hp_interactive_lecam_tv`,
  `Papers.arxiv_2606_23096.private_hp_interactive_lecam_kl`

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_23096

/-! ### Section V.A: Two-stage MI-private formulation -/

section TwoStage

variable {𝓜 𝓓 𝓢 𝒳 𝓨 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝒳] [MeasurableSpace 𝓨]

/-- Joint distribution of `(S, Y)` induced in the two-stage architecture by a joint pre-release law
`P_SX M alg : Measure (𝓢 × 𝒳)` and a privacy mechanism `Q : Kernel 𝒳 𝓨` acting on `X`. -/
noncomputable def twoStageJointSY (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (M : 𝓜) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) : Measure (𝓢 × 𝓨) :=
  ((P_SX M alg) ⊗ₘ Q.prodMkLeft 𝓢).map (fun p ↦ (p.1.1, p.2))

theorem twoStageJointSY_def (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (M : 𝓜) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) :
    twoStageJointSY P_SX M alg Q =
      ((P_SX M alg) ⊗ₘ Q.prodMkLeft 𝓢).map (fun p ↦ (p.1.1, p.2)) := by rfl

/-- When `P_SX M alg` is a probability measure and `Q` is a Markov kernel,
`twoStageJointSY P_SX M alg Q` is a probability measure on `𝓢 × 𝓨`. -/
instance instIsProbabilityMeasureTwoStageJointSY (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (M : 𝓜)
    (alg : 𝓓) (Q : Kernel 𝒳 𝓨) [IsProbabilityMeasure (P_SX M alg)] [IsMarkovKernel Q] :
    IsProbabilityMeasure (twoStageJointSY P_SX M alg Q) where
  measure_univ := by
    have hmeas : Measurable (fun p : (𝓢 × 𝒳) × 𝓨 ↦ (p.1.1, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    rw [twoStageJointSY_def, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
      measure_univ]

/-- The first marginal of `twoStageJointSY P_SX M alg Q` equals `(P_SX M alg).fst`. -/
@[simp]
theorem fst_twoStageJointSY (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (M : 𝓜) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) [SFinite (P_SX M alg)] [IsMarkovKernel Q] :
    (twoStageJointSY P_SX M alg Q).fst = (P_SX M alg).fst := by
  have hmeas : Measurable (fun p : (𝓢 × 𝒳) × 𝓨 ↦ (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  rw [twoStageJointSY_def, Measure.fst, Measure.map_map measurable_fst hmeas]
  have hcomp : (Prod.fst ∘ fun p : (𝓢 × 𝒳) × 𝓨 ↦ (p.1.1, p.2)) = Prod.fst ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_fst]
  change ((P_SX M alg ⊗ₘ Q.prodMkLeft 𝓢).fst).fst = (P_SX M alg).fst
  rw [Measure.fst_compProd]

/-- The released-output marginal of `twoStageJointSY` equals `Q ∘ₘ (P_SX M alg).snd`. -/
@[simp]
theorem snd_twoStageJointSY (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (M : 𝓜) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) [SFinite (P_SX M alg)] [IsSFiniteKernel Q] :
    (twoStageJointSY P_SX M alg Q).snd = Q ∘ₘ (P_SX M alg).snd := by
  have hmeas : Measurable (fun p : (𝓢 × 𝒳) × 𝓨 ↦ (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  rw [twoStageJointSY_def, Measure.snd, Measure.map_map measurable_snd hmeas]
  have hcomp : (Prod.snd ∘ fun p : (𝓢 × 𝒳) × 𝓨 ↦ (p.1.1, p.2)) = Prod.snd := rfl
  rw [hcomp, ← Measure.snd, Measure.snd_compProd]
  ext s hs
  rw [Measure.bind_apply hs (Q.prodMkLeft 𝓢).aemeasurable, Measure.bind_apply hs Q.aemeasurable,
    Measure.snd, lintegral_map (Kernel.measurable_coe Q hs) measurable_snd]
  rfl

/-- Marginal released-output law `P_Y^{M, Q, \mathrm{ALG}}` induced by `P_SX M alg` and `Q`. -/
noncomputable def twoStageOutputLaw (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (M : 𝓜) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) : Measure 𝓨 := (twoStageJointSY P_SX M alg Q).snd

theorem twoStageOutputLaw_def (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (M : 𝓜) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) : twoStageOutputLaw P_SX M alg Q = (twoStageJointSY P_SX M alg Q).snd := by
  rfl

/-- `twoStageOutputLaw P_SX M alg Q` is a probability measure when `P_SX M alg` is a probability
measure and `Q` is a Markov kernel. -/
instance instIsProbabilityMeasureTwoStageOutputLaw (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (M : 𝓜)
    (alg : 𝓓) (Q : Kernel 𝒳 𝓨) [IsProbabilityMeasure (P_SX M alg)] [IsMarkovKernel Q] :
    IsProbabilityMeasure (twoStageOutputLaw P_SX M alg Q) := by
  rw [twoStageOutputLaw_def]; infer_instance

/-- Representation of `twoStageOutputLaw` as `Q ∘ₘ (P_SX M alg).snd`. -/
theorem twoStageOutputLaw_eq_comp (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (M : 𝓜) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) [SFinite (P_SX M alg)] [IsSFiniteKernel Q] :
    twoStageOutputLaw P_SX M alg Q = Q ∘ₘ (P_SX M alg).snd := snd_twoStageJointSY P_SX M alg Q

/-- Uniform `ε`-MI feasibility of a privacy mechanism `Q : Kernel 𝒳 𝓨` for `alg : 𝓓`. -/
def IsMIFeasibleKernel (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (ε : ℝ) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) : Prop :=
  ∀ M : 𝓜, InformationTheory.mutualInfo (twoStageJointSY P_SX M alg Q) ≤ ENNReal.ofReal ε

theorem isMIFeasibleKernel_def (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (ε : ℝ) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) :
    IsMIFeasibleKernel P_SX ε alg Q =
      (∀ M : 𝓜,
        InformationTheory.mutualInfo (twoStageJointSY P_SX M alg Q) ≤ ENNReal.ofReal ε) := by rfl

/-- Supremum characterization `\sup_M I(S; Y) \le \varepsilon` of `IsMIFeasibleKernel`. -/
theorem isMIFeasibleKernel_iff_iSup_le (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (ε : ℝ) (alg : 𝓓)
    (Q : Kernel 𝒳 𝓨) :
    IsMIFeasibleKernel P_SX ε alg Q ↔
      (⨆ M : 𝓜, InformationTheory.mutualInfo (twoStageJointSY P_SX M alg Q)) ≤
        ENNReal.ofReal ε := by
  rw [isMIFeasibleKernel_def]; exact iSup_le_iff.symm

/-- Monotonicity of `IsMIFeasibleKernel` with respect to the privacy budget `ε`. -/
theorem IsMIFeasibleKernel.mono {P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)} {ε₁ ε₂ : ℝ} {alg : 𝓓}
    {Q : Kernel 𝒳 𝓨} (h : IsMIFeasibleKernel P_SX ε₁ alg Q) (hε : ε₁ ≤ ε₂) :
    IsMIFeasibleKernel P_SX ε₂ alg Q :=
  fun M ↦ (h M).trans (ENNReal.ofReal_le_ofReal hε)

/-- Two-stage MI-private strict minimax quantile over `alg : 𝓓` and feasible `Q ∈ 𝒬`. -/
noncomputable def twoStagePrivateMinimaxQuantile (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳))
    (𝒬 : Set (Kernel 𝒳 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) : ℝ≥0∞ :=
  ⨅ alg : 𝓓, ⨅ (Q : Kernel 𝒳 𝓨) (_ : Q ∈ 𝒬 ∧ IsMIFeasibleKernel P_SX ε alg Q),
    ⨆ M : 𝓜, lossQuantile (twoStageOutputLaw P_SX M alg Q) (L M) δ

theorem twoStagePrivateMinimaxQuantile_def (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳))
    (𝒬 : Set (Kernel 𝒳 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) :
    twoStagePrivateMinimaxQuantile P_SX 𝒬 L δ ε =
      ⨅ alg : 𝓓, ⨅ (Q : Kernel 𝒳 𝓨) (_ : Q ∈ 𝒬 ∧ IsMIFeasibleKernel P_SX ε alg Q),
        ⨆ M : 𝓜, lossQuantile (twoStageOutputLaw P_SX M alg Q) (L M) δ := by rfl

end TwoStage

/-! ### Section V.A: Composed MI-private admissible class -/

section ComposedClass

variable {𝓜 𝓓 𝓢 𝓨 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓨]

/-- Uniform `ε`-mutual-information privacy predicate
`I_{P^{M, \mathrm{ALG}}}(S; Y) \le \varepsilon` for all `M : 𝓜`. -/
def IsMIPrivateRule (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (ε : ℝ) (alg : 𝓓) : Prop :=
  ∀ M : 𝓜, InformationTheory.mutualInfo (P_SY M alg) ≤ ENNReal.ofReal ε

theorem isMIPrivateRule_def (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (ε : ℝ) (alg : 𝓓) :
    IsMIPrivateRule P_SY ε alg =
      (∀ M : 𝓜, InformationTheory.mutualInfo (P_SY M alg) ≤ ENNReal.ofReal ε) := by rfl

@[simp]
theorem isMIPrivateRule_iff {P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)} {ε : ℝ} {alg : 𝓓} :
    IsMIPrivateRule P_SY ε alg ↔
      ∀ M : 𝓜, InformationTheory.mutualInfo (P_SY M alg) ≤ ENNReal.ofReal ε := by rfl

/-- Supremum characterization `\sup_M I(S; Y) \le \varepsilon` of `IsMIPrivateRule`. -/
theorem isMIPrivateRule_iff_iSup_le (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (ε : ℝ) (alg : 𝓓) :
    IsMIPrivateRule P_SY ε alg ↔
      (⨆ M : 𝓜, InformationTheory.mutualInfo (P_SY M alg)) ≤ ENNReal.ofReal ε := by
  rw [isMIPrivateRule_iff]; exact iSup_le_iff.symm

/-- Monotonicity of `IsMIPrivateRule` in the privacy budget `ε`. -/
theorem IsMIPrivateRule.mono {P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)} {ε₁ ε₂ : ℝ} {alg : 𝓓}
    (h : IsMIPrivateRule P_SY ε₁ alg) (hε : ε₁ ≤ ε₂) : IsMIPrivateRule P_SY ε₂ alg :=
  fun M ↦ (h M).trans (ENNReal.ofReal_le_ofReal hε)

/-- The MI-private admissible decision class `\mathcal{D}_\varepsilon^{\mathrm{priv}}`. -/
abbrev MIPrivateClass (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (ε : ℝ) : Type _ :=
  {alg : 𝓓 // IsMIPrivateRule P_SY ε alg}

/-- Released-output marginal law `P^{M, \mathrm{ALG}^{\mathrm{priv}}} \in \Delta(\mathcal{Y})`. -/
noncomputable def privateOutputLaw (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) {ε : ℝ} (M : 𝓜)
    (alg : MIPrivateClass P_SY ε) : Measure 𝓨 := (P_SY M alg.1).snd

theorem privateOutputLaw_def (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) {ε : ℝ} (M : 𝓜)
    (alg : MIPrivateClass P_SY ε) : privateOutputLaw P_SY M alg = (P_SY M alg.1).snd := by rfl

/-- `privateOutputLaw P_SY M alg` is a probability measure whenever `P_SY M alg.1` is. -/
instance instIsProbabilityMeasurePrivateOutputLaw (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) {ε : ℝ}
    (M : 𝓜) (alg : MIPrivateClass P_SY ε) [IsProbabilityMeasure (P_SY M alg.1)] :
    IsProbabilityMeasure (privateOutputLaw P_SY M alg) := by
  rw [privateOutputLaw_def]; infer_instance

/-- MI-private minimax risk `\mathfrak{M}(\varepsilon)` over `MIPrivateClass P_SY ε`. -/
noncomputable def privateMinimaxRisk (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞)
    (ε : ℝ) : ℝ≥0∞ := minimaxRisk (privateOutputLaw P_SY (ε := ε)) L

theorem privateMinimaxRisk_def (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞) (ε : ℝ) :
    privateMinimaxRisk P_SY L ε = minimaxRisk (privateOutputLaw P_SY (ε := ε)) L := by rfl

/-- MI-private strict minimax quantile `\mathfrak{M}(\delta; \varepsilon)`. -/
noncomputable def privateStrictMinimaxQuantile (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) : ℝ≥0∞ :=
  strictMinimaxQuantile (privateOutputLaw P_SY (ε := ε)) L δ

theorem privateStrictMinimaxQuantile_def (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) :
    privateStrictMinimaxQuantile P_SY L δ ε =
      strictMinimaxQuantile (privateOutputLaw P_SY (ε := ε)) L δ := by rfl

/-- MI-private lower minimax quantile `\mathfrak{M}_{-}(\delta; \varepsilon)`. -/
noncomputable def privateLowerMinimaxQuantile (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) : ℝ≥0∞ :=
  lowerMinimaxQuantile (privateOutputLaw P_SY (ε := ε)) L δ

theorem privateLowerMinimaxQuantile_def (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) :
    privateLowerMinimaxQuantile P_SY L δ ε =
      lowerMinimaxQuantile (privateOutputLaw P_SY (ε := ε)) L δ := by rfl

/-- Relaxing the privacy budget `ε₁ ≤ ε₂` cannot increase `privateMinimaxRisk`. -/
theorem antitone_privateMinimaxRisk (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞) :
    Antitone (privateMinimaxRisk P_SY L) := fun _ _ hε ↦ by
  rw [privateMinimaxRisk_def, privateMinimaxRisk_def, minimaxRisk_def, minimaxRisk_def]
  refine le_iInf fun alg ↦ le_trans (iInf_le _ ⟨alg.1, alg.2.mono hε⟩) ?_
  simp only [expectedLoss_def, privateOutputLaw_def]; exact le_rfl

/-- Relaxing the privacy budget `ε₁ ≤ ε₂` cannot increase `privateStrictMinimaxQuantile`:
`privateStrictMinimaxQuantile P_SY L δ ε₂ ≤ privateStrictMinimaxQuantile P_SY L δ ε₁`. -/
theorem antitone_privateStrictMinimaxQuantile_right (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ : ℝ) : Antitone (privateStrictMinimaxQuantile P_SY L δ) :=
  fun _ _ hε ↦ by
    rw [privateStrictMinimaxQuantile_def, privateStrictMinimaxQuantile_def,
      strictMinimaxQuantile_def, strictMinimaxQuantile_def]
    refine le_iInf fun alg ↦ le_trans (iInf_le _ ⟨alg.1, alg.2.mono hε⟩) ?_
    simp only [privateOutputLaw_def]; exact le_rfl

/-- Relaxing the privacy budget `ε₁ ≤ ε₂` cannot increase `privateLowerMinimaxQuantile`:
`privateLowerMinimaxQuantile P_SY L δ ε₂ ≤ privateLowerMinimaxQuantile P_SY L δ ε₁`. -/
theorem antitone_privateLowerMinimaxQuantile_right (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ : ℝ) : Antitone (privateLowerMinimaxQuantile P_SY L δ) :=
  fun _ _ hε ↦ by
    rw [privateLowerMinimaxQuantile_def, privateLowerMinimaxQuantile_def,
      lowerMinimaxQuantile_def, lowerMinimaxQuantile_def]
    refine sInf_le_sInf fun r hr ↦ ?_
    simp only [mem_ofPred_eq] at hr ⊢
    refine le_trans (le_iInf fun alg ↦ le_trans (iInf_le _ ⟨alg.1, alg.2.mono hε⟩) ?_) hr
    simp only [privateOutputLaw_def]; exact le_rfl

/-- `privateStrictMinimaxQuantile` is antitone in the confidence parameter `δ`. -/
theorem antitone_privateStrictMinimaxQuantile_left (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (ε : ℝ) : Antitone fun δ ↦ privateStrictMinimaxQuantile P_SY L δ ε :=
  antitone_strictMinimaxQuantile (privateOutputLaw P_SY (ε := ε)) L

/-- `privateLowerMinimaxQuantile` is antitone in the confidence parameter `δ`. -/
theorem antitone_privateLowerMinimaxQuantile_left (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (ε : ℝ) : Antitone fun δ ↦ privateLowerMinimaxQuantile P_SY L δ ε :=
  antitone_lowerMinimaxQuantile (privateOutputLaw P_SY (ε := ε)) L

end ComposedClass

section TwoStageEquivalence

variable {𝓜 𝓓 𝓢 𝒳 𝓨 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝒳] [MeasurableSpace 𝓨]

/-- Equivalence between `twoStagePrivateMinimaxQuantile` over `(alg, Q)` and
`privateStrictMinimaxQuantile` on the composed procedure space `𝓓 × 𝒬`. -/
theorem twoStagePrivateMinimaxQuantile_eq_privateStrictMinimaxQuantile
    (P_SX : 𝓜 → 𝓓 → Measure (𝓢 × 𝒳)) (𝒬 : Set (Kernel 𝒳 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) :
    twoStagePrivateMinimaxQuantile P_SX 𝒬 L δ ε =
      privateStrictMinimaxQuantile
        (fun M (p : 𝓓 × 𝒬) ↦ twoStageJointSY P_SX M p.1 p.2.1) L δ ε := by
  rw [twoStagePrivateMinimaxQuantile_def, privateStrictMinimaxQuantile_def,
    strictMinimaxQuantile_def, iInf_subtype, iInf_prod]
  refine iInf_congr fun alg ↦ ?_
  rw [iInf_subtype]
  refine iInf_congr fun Q ↦ ?_
  rw [iInf_and]
  exact iInf_congr fun _ ↦ iInf_congr fun _ ↦ rfl

end TwoStageEquivalence

/-! ### Section V.A, Remark 4: Relation to local differential privacy -/

section LocalDP

private lemma klFun_le_of_le_exp {r ε : ℝ} (hε : 0 ≤ ε) (hr₀ : 0 ≤ r) (hr_le : r ≤ Real.exp ε) :
    klFun r ≤ 1 + Real.exp ε * ε := by
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  rcases eq_or_lt_of_le hr₀ with rfl | hr_pos
  · rw [klFun_zero]; linarith [mul_nonneg hexp_pos.le hε]
  · rcases le_or_gt r 1 with hr1 | hr1
    · have hmul : r * Real.log r ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hr_pos.le (Real.log_nonpos hr_pos.le hr1)
      rw [klFun_apply]; linarith [mul_nonneg hexp_pos.le hε]
    · have hlog_le : Real.log r ≤ ε := (Real.log_le_log hr_pos hr_le).trans_eq (Real.log_exp ε)
      have hmul : r * Real.log r ≤ Real.exp ε * ε :=
        mul_le_mul hr_le hlog_le (Real.log_nonneg hr1.le) hexp_pos.le
      rw [klFun_apply]; linarith

private lemma klDiv_le_ofReal_of_measure_le_exp_mul {𝓨 : Type*} [MeasurableSpace 𝓨]
    (P Q : Measure 𝓨) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ∀ E : Set 𝓨, MeasurableSet E → P E ≤ ENNReal.ofReal (Real.exp ε) * Q E) :
    klDiv P Q ≤ ENNReal.ofReal ε := by
  let c : ℝ≥0 := ⟨Real.exp ε, (Real.exp_pos ε).le⟩
  have hc_ne : c ≠ 0 := (show (0 : ℝ≥0) < c from Real.exp_pos ε).ne'
  have hc_enn : (c : ℝ≥0∞) = ENNReal.ofReal (Real.exp ε) :=
    (ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos ε).le).symm
  have hPQ' : P ≤ (c : ℝ≥0∞) • Q :=
    Measure.le_iff.mpr fun E hE ↦ by rw [smul_apply, smul_eq_mul, hc_enn]; exact hle E hE
  have hac : P ≪ Q :=
    Measure.AbsolutelyContinuous.mk fun E hE hQE ↦
      nonpos_iff_eq_zero.mp (by simpa [hQE] using hle E hE)
  have : IsFiniteMeasure ((c : ℝ≥0∞) • Q) := by rw [Measure.coe_nnreal_smul]; infer_instance
  have hrn_one : P.rnDeriv ((c : ℝ≥0∞) • Q) ≤ᵐ[Q] 1 :=
    (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr hc_ne)).ae_le
      (Measure.rnDeriv_le_one_of_le hPQ')
  have hrn_smul :=
    Measure.rnDeriv_smul_right_of_ne_top P Q (ENNReal.coe_ne_zero.mpr hc_ne) ENNReal.coe_ne_top
  have htoReal_le_Q : ∀ᵐ y ∂Q, (P.rnDeriv Q y).toReal ≤ Real.exp ε := by
    filter_upwards [hrn_one, hrn_smul] with y hy1 hys
    rw [hys, Pi.smul_apply, smul_eq_mul] at hy1
    have hrn_le : P.rnDeriv Q y ≤ (c : ℝ≥0∞) := by
      calc
        P.rnDeriv Q y = (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * P.rnDeriv Q y) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hc_ne)
            ENNReal.coe_ne_top, one_mul]
        _ ≤ (c : ℝ≥0∞) * 1 := mul_le_mul_right hy1 (c : ℝ≥0∞)
        _ = (c : ℝ≥0∞) := mul_one _
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hrn_le
  have hint_klFun : Integrable (fun y ↦ klFun (P.rnDeriv Q y).toReal) Q := by
    refine (integrable_const (1 + Real.exp ε * ε)).mono'
      (measurable_klFun.comp (Measure.measurable_rnDeriv P Q).ennreal_toReal).aestronglyMeasurable
      ?_
    filter_upwards [htoReal_le_Q] with y hy
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
    exact klFun_le_of_le_exp hε ENNReal.toReal_nonneg hy
  have hint_llr : Integrable (llr P Q) P := (integrable_klFun_rnDeriv_iff hac).mp hint_klFun
  have hllr_le : llr P Q ≤ᵐ[P] fun _ ↦ ε := by
    filter_upwards [hac.ae_le htoReal_le_Q, Measure.rnDeriv_pos hac,
      hac.ae_le (Measure.rnDeriv_lt_top P Q)] with y hy_le hy_pos hy_lt
    exact (Real.log_le_log (ENNReal.toReal_pos hy_pos.ne' hy_lt.ne) hy_le).trans_eq
      (Real.log_exp ε)
  rw [klDiv_of_ac_of_integrable hac hint_llr, probReal_univ, probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal
    ((integral_mono_ae hint_llr (integrable_const ε) hllr_le).trans_eq (by simp))

variable {𝓜 𝓓 𝓢 𝓨 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓨]

/-- Measure-theoretic `ε`-local differential privacy predicate for a kernel `κ : Kernel 𝓢 𝓨`:
`κ s E ≤ exp(ε) * κ s' E` for all `s, s' : 𝓢` and measurable `E : Set 𝓨`. -/
def IsLocalDPKernel (κ : Kernel 𝓢 𝓨) (ε : ℝ) : Prop :=
  ∀ s s' : 𝓢, ∀ E : Set 𝓨, MeasurableSet E → κ s E ≤ ENNReal.ofReal (Real.exp ε) * κ s' E

theorem isLocalDPKernel_def (κ : Kernel 𝓢 𝓨) (ε : ℝ) :
    IsLocalDPKernel κ ε =
      (∀ s s' : 𝓢, ∀ E : Set 𝓨, MeasurableSet E →
        κ s E ≤ ENNReal.ofReal (Real.exp ε) * κ s' E) := by rfl

/-- Every `ε`-locally differentially private Markov kernel satisfies `I(S; Y) ≤ ε` for any input
probability measure `μ` on `𝓢` when `(𝓢, 𝓨)` is countable or countably generated. -/
theorem mutualInfo_compProd_le_of_isLocalDPKernel
    [MeasurableSpace.CountableOrCountablyGenerated 𝓢 𝓨] (μ : Measure 𝓢) [IsProbabilityMeasure μ]
    (κ : Kernel 𝓢 𝓨) [IsMarkovKernel κ] {ε : ℝ} (hLDP : IsLocalDPKernel κ ε) :
    InformationTheory.mutualInfo (μ ⊗ₘ κ) ≤ ENNReal.ofReal ε := by
  have hne : Nonempty 𝓢 := by
    by_contra! hemp
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans
      (by simp [eq_empty_of_isEmpty (univ : Set 𝓢)]))
  obtain ⟨s₀⟩ := hne
  have hε : 0 ≤ ε := by
    have huniv := hLDP s₀ s₀ univ MeasurableSet.univ
    simp only [measure_univ, mul_one] at huniv
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos ε).le,
      Real.one_le_exp_iff] at huniv
  have hkl_le : ∀ s : 𝓢, klDiv (κ s) (κ ∘ₘ μ) ≤ ENNReal.ofReal ε := fun s ↦
    klDiv_le_ofReal_of_measure_le_exp_mul (κ s) (κ ∘ₘ μ) hε fun E hE ↦ by
      calc
        κ s E = ∫⁻ _ : 𝓢, κ s E ∂μ := by simp
        _ ≤ ∫⁻ s' : 𝓢, ENNReal.ofReal (Real.exp ε) * κ s' E ∂μ :=
          lintegral_mono fun s' ↦ hLDP s s' E hE
        _ = ENNReal.ofReal (Real.exp ε) * (κ ∘ₘ μ) E := by
          rw [lintegral_const_mul _ (Kernel.measurable_coe κ hE),
            Measure.bind_apply hE κ.aemeasurable]
  rw [← channelMutualInfo_def, channelMutualInfo_eq_lintegral_klDiv μ κ]
  exact (lintegral_mono hkl_le).trans_eq (by simp)

/-- Markov kernel `Kernel 𝓢 𝓨` induced by a finite-alphabet discrete Markov transition matrix
`Q : 𝓢 → 𝓨 → ℝ` on a discrete measurable space `𝓢`. -/
noncomputable def discreteChannelKernel [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨] {Q : 𝓢 → 𝓨 → ℝ}
    (hQ : InformationTheory.IsDiscreteMarkovKernel Q) : Kernel 𝓢 𝓨 :=
  ⟨hQ.toMeasure, fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _⟩

@[simp]
theorem discreteChannelKernel_apply [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨] {Q : 𝓢 → 𝓨 → ℝ}
    (hQ : InformationTheory.IsDiscreteMarkovKernel Q) (s : 𝓢) :
    discreteChannelKernel hQ s = hQ.toMeasure s := by rfl

/-- `discreteChannelKernel hQ` is a Markov kernel. -/
instance instIsMarkovKernelDiscreteChannelKernel [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    {Q : 𝓢 → 𝓨 → ℝ} (hQ : InformationTheory.IsDiscreteMarkovKernel Q) :
    IsMarkovKernel (discreteChannelKernel hQ) := ⟨fun s ↦ hQ.toMeasure_isProbabilityMeasure s⟩

/-- Bridge from finite-alphabet pure DP `IsPureDP (fun _ _ ↦ True) Q ε` under complete adjacency to
`IsLocalDPKernel (discreteChannelKernel hQ) ε`. -/
theorem isLocalDPKernel_discreteChannelKernel [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    [MeasurableSingletonClass 𝓨] {Q : 𝓢 → 𝓨 → ℝ}
    (hQ : InformationTheory.IsDiscreteMarkovKernel Q) {ε : ℝ}
    (hDP : InformationTheory.IsPureDP (fun _ _ ↦ True) Q ε) :
    IsLocalDPKernel (discreteChannelKernel hQ) ε := by
  have hpt := (InformationTheory.isPureDP_iff_pointwise (fun _ _ : 𝓢 ↦ True) Q ε).mp hDP
  intro s s' E _
  have hreal : (hQ.toMeasure s).real E ≤ Real.exp ε * (hQ.toMeasure s').real E := by
    rw [hQ.measureReal_toMeasure_eq_sum s E, hQ.measureReal_toMeasure_eq_sum s' E, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ E
    · simp only [Set.indicator_of_mem hy]; exact hpt trivial y
    · simp [hy]
  calc
    discreteChannelKernel hQ s E = ENNReal.ofReal ((hQ.toMeasure s).real E) := by
      rw [discreteChannelKernel_apply, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp ε * (hQ.toMeasure s').real E) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (Real.exp ε) * discreteChannelKernel hQ s' E := by
      rw [ENNReal.ofReal_mul (Real.exp_pos ε).le, discreteChannelKernel_apply, ofReal_measureReal]

/-- Discrete-alphabet `ε`-LDP admissibility predicate `\mathcal{D}_\varepsilon^{\mathrm{LDP}}`. -/
def IsDiscreteLDPRule [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (ε : ℝ) (alg : 𝓓) : Prop :=
  ∃ (Q : 𝓢 → 𝓨 → ℝ) (hQ : InformationTheory.IsDiscreteMarkovKernel Q),
    InformationTheory.IsPureDP (fun _ _ ↦ True) Q ε ∧
    ∀ M : 𝓜, P_SY M alg = (P_SY M alg).fst ⊗ₘ discreteChannelKernel hQ

/-- Discrete-alphabet `ε`-LDP admissible decision class `\mathcal{D}_\varepsilon^{\mathrm{LDP}}`. -/
abbrev DiscreteLDPClass [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (ε : ℝ) : Type _ :=
  {alg : 𝓓 // IsDiscreteLDPRule P_SY ε alg}

/-- Released-output law restricted to `DiscreteLDPClass P_SY ε`. -/
noncomputable def ldpOutputLaw [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) {ε : ℝ} (M : 𝓜) (alg : DiscreteLDPClass P_SY ε) :
    Measure 𝓨 := (P_SY M alg.1).snd

theorem ldpOutputLaw_def [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) {ε : ℝ} (M : 𝓜) (alg : DiscreteLDPClass P_SY ε) :
    ldpOutputLaw P_SY M alg = (P_SY M alg.1).snd := by rfl

/-- Strict minimax quantile `\mathfrak{M}_{\mathrm{LDP}}(\delta; \varepsilon)` over
`DiscreteLDPClass P_SY ε`. -/
noncomputable def ldpStrictMinimaxQuantile [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) : ℝ≥0∞ :=
  strictMinimaxQuantile (ldpOutputLaw P_SY (ε := ε)) L δ

theorem ldpStrictMinimaxQuantile_def [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) :
    ldpStrictMinimaxQuantile P_SY L δ ε =
      strictMinimaxQuantile (ldpOutputLaw P_SY (ε := ε)) L δ := by rfl

/-- Lower minimax quantile `\mathfrak{M}_{\mathrm{LDP}, -}(\delta; \varepsilon)` over
`DiscreteLDPClass P_SY ε`. -/
noncomputable def ldpLowerMinimaxQuantile [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) : ℝ≥0∞ :=
  lowerMinimaxQuantile (ldpOutputLaw P_SY (ε := ε)) L δ

theorem ldpLowerMinimaxQuantile_def [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) :
    ldpLowerMinimaxQuantile P_SY L δ ε =
      lowerMinimaxQuantile (ldpOutputLaw P_SY (ε := ε)) L δ := by rfl

/-- Every discrete-alphabet `ε`-LDP rule satisfies `ε`-MI privacy (`IsMIPrivateRule`). -/
theorem IsDiscreteLDPRule.isMIPrivateRule [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨]
    [MeasurableSingletonClass 𝓨] {P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)} {ε : ℝ} {alg : 𝓓}
    [∀ M, IsProbabilityMeasure (P_SY M alg)] (h : IsDiscreteLDPRule P_SY ε alg) :
    IsMIPrivateRule P_SY ε alg := by
  rcases h with ⟨Q, hQ, hDP, hcomp⟩
  intro M; rw [hcomp M]
  exact mutualInfo_compProd_le_of_isLocalDPKernel (P_SY M alg).fst (discreteChannelKernel hQ)
    (isLocalDPKernel_discreteChannelKernel hQ hDP)

/-- Discrete-alphabet decision-class inclusion
`\mathcal{D}_\varepsilon^{\mathrm{LDP}} \subseteq \mathcal{D}_\varepsilon^{\mathrm{MI}}`. -/
theorem setOf_isDiscreteLDPRule_subset_isMIPrivateRule [DiscreteMeasurableSpace 𝓢]
    [Fintype 𝓨] [MeasurableSingletonClass 𝓨] (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    [∀ M alg, IsProbabilityMeasure (P_SY M alg)] (ε : ℝ) :
    {alg : 𝓓 | IsDiscreteLDPRule P_SY ε alg} ⊆ {alg : 𝓓 | IsMIPrivateRule P_SY ε alg} :=
  fun _ halg ↦ halg.isMIPrivateRule

/-- Discrete-alphabet LDP-to-MI strict minimax quantile comparison:
`\mathfrak{M}_{\mathrm{MI}}(\delta; \varepsilon) \le`
`\mathfrak{M}_{\mathrm{LDP}}(\delta; \varepsilon)`. -/
theorem privateStrictMinimaxQuantile_le_ldpStrictMinimaxQuantile
    [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨] [MeasurableSingletonClass 𝓨]
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) [∀ M alg, IsProbabilityMeasure (P_SY M alg)]
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) :
    privateStrictMinimaxQuantile P_SY L δ ε ≤ ldpStrictMinimaxQuantile P_SY L δ ε := by
  rw [privateStrictMinimaxQuantile_def, ldpStrictMinimaxQuantile_def,
    strictMinimaxQuantile_def, strictMinimaxQuantile_def]
  refine le_iInf fun alg ↦ le_trans (iInf_le _ ⟨alg.1, alg.2.isMIPrivateRule⟩) ?_
  simp only [privateOutputLaw_def, ldpOutputLaw_def]; exact le_rfl

/-- Discrete-alphabet LDP-to-MI lower minimax quantile comparison:
`\mathfrak{M}_{\mathrm{MI}, -}(\delta; \varepsilon) \le`
`\mathfrak{M}_{\mathrm{LDP}, -}(\delta; \varepsilon)`. -/
theorem privateLowerMinimaxQuantile_le_ldpLowerMinimaxQuantile
    [DiscreteMeasurableSpace 𝓢] [Fintype 𝓨] [MeasurableSingletonClass 𝓨]
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) [∀ M alg, IsProbabilityMeasure (P_SY M alg)]
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) :
    privateLowerMinimaxQuantile P_SY L δ ε ≤ ldpLowerMinimaxQuantile P_SY L δ ε := by
  rw [privateLowerMinimaxQuantile_def, ldpLowerMinimaxQuantile_def,
    lowerMinimaxQuantile_def, lowerMinimaxQuantile_def]
  refine sInf_le_sInf fun r hr ↦ ?_
  simp only [mem_ofPred_eq] at hr ⊢
  refine le_trans (le_iInf fun alg ↦ le_trans (iInf_le _ ⟨alg.1, alg.2.isMIPrivateRule⟩) ?_) hr
  simp only [privateOutputLaw_def, ldpOutputLaw_def]; exact le_rfl

end LocalDP

/-! ### Section V.B: Private minimax-quantile corollaries -/

section PrivateCorollaries

variable {𝓜 𝓓 𝓢 𝓨 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓨]

/-- Private quantile-to-expectation conversion:
`\delta \, \mathfrak{M}(\delta; \varepsilon) \le \mathfrak{M}(\varepsilon)`. -/
theorem private_quantile_to_expectation (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) {L : 𝓜 → 𝓨 → ℝ≥0∞}
    (hL : ∀ M : 𝓜, Measurable (L M)) (δ ε : ℝ) :
    ENNReal.ofReal δ * privateStrictMinimaxQuantile P_SY L δ ε ≤ privateMinimaxRisk P_SY L ε :=
  quantile_to_expectation (privateOutputLaw P_SY (ε := ε)) hL δ

/-- `\mathfrak{M}_{-}(\delta; \varepsilon) \le \mathfrak{M}(\delta; \varepsilon)`. -/
theorem privateLowerMinimaxQuantile_le_privateStrictMinimaxQuantile
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (L : 𝓜 → 𝓨 → ℝ≥0∞) (δ ε : ℝ) :
    privateLowerMinimaxQuantile P_SY L δ ε ≤ privateStrictMinimaxQuantile P_SY L δ ε :=
  lowerMinimaxQuantile_le_strictMinimaxQuantile (privateOutputLaw P_SY (ε := ε)) L δ

/-- Private lower minimax quantile relation: sandwiching inequalities, agreement outside a
countable set in `(0, 1]`, and strict-tail lower bound transfer over `MIPrivateClass P_SY ε`. -/
theorem private_lower_minimax_quantile_relation (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    (L : 𝓜 → 𝓨 → ℝ≥0∞) (ε : ℝ) :
    (∀ δ ∈ Ioc (0 : ℝ) 1, ∀ ξ ∈ Ioo (0 : ℝ) δ,
      privateLowerMinimaxQuantile P_SY L δ ε ≤ privateStrictMinimaxQuantile P_SY L δ ε ∧
        privateStrictMinimaxQuantile P_SY L δ ε ≤ privateLowerMinimaxQuantile P_SY L (δ - ξ) ε) ∧
    {δ ∈ Ioc (0 : ℝ) 1 |
      privateStrictMinimaxQuantile P_SY L δ ε ≠ privateLowerMinimaxQuantile P_SY L δ ε}.Countable ∧
    (∀ (δ : ℝ) (r : ℝ≥0∞),
      ENNReal.ofReal δ <
        (⨅ alg : MIPrivateClass P_SY ε, ⨆ M : 𝓜, privateOutputLaw P_SY M alg {y | r < L M y}) →
        r ≤ privateLowerMinimaxQuantile P_SY L δ ε ∧
          privateLowerMinimaxQuantile P_SY L δ ε ≤ privateStrictMinimaxQuantile P_SY L δ ε) :=
  lower_minimax_quantile_relation (privateOutputLaw P_SY (ε := ε)) L

/-- Optimal pointwise Fano threshold `\epsilon^\star_{\mathrm{priv}}` for `MIPrivateClass P_SY ε`.
-/
noncomputable def privateFanoOptEpsilon [MeasurableSpace 𝓜] (f : ℝ → ℝ)
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (μ : Measure 𝓜) (L : 𝓜 → 𝓨 → ℝ≥0∞) (Δ : ℝ≥0∞) (ε : ℝ) :
    ℝ := fanoOptEpsilon f (privateOutputLaw P_SY (ε := ε)) μ L Δ

theorem privateFanoOptEpsilon_def [MeasurableSpace 𝓜] (f : ℝ → ℝ)
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (μ : Measure 𝓜) (L : 𝓜 → 𝓨 → ℝ≥0∞) (Δ : ℝ≥0∞) (ε : ℝ) :
    privateFanoOptEpsilon f P_SY μ L Δ ε =
      fanoOptEpsilon f (privateOutputLaw P_SY (ε := ε)) μ L Δ := by rfl

/-- Optimal uniform-supremum Fano threshold `\epsilon^\star_{\mathrm{priv}, \sup}` for
`MIPrivateClass P_SY ε`. -/
noncomputable def privateFanoSupOptEpsilon [MeasurableSpace 𝓜] (f : ℝ → ℝ)
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (μ : Measure 𝓜) (L : 𝓜 → 𝓨 → ℝ≥0∞) (Δ : ℝ≥0∞) (ε : ℝ) :
    ℝ := fanoSupOptEpsilon f (privateOutputLaw P_SY (ε := ε)) μ L Δ

theorem privateFanoSupOptEpsilon_def [MeasurableSpace 𝓜] (f : ℝ → ℝ)
    (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨)) (μ : Measure 𝓜) (L : 𝓜 → 𝓨 → ℝ≥0∞) (Δ : ℝ≥0∞) (ε : ℝ) :
    privateFanoSupOptEpsilon f P_SY μ L Δ ε =
      fanoSupOptEpsilon f (privateOutputLaw P_SY (ε := ε)) μ L Δ := by rfl

/-- Private high-probability interactive Fano method (pointwise threshold form). -/
theorem private_hp_interactive_fano [MeasurableSpace 𝓜] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    [∀ M alg, IsProbabilityMeasure (P_SY M alg)] (μ : Measure 𝓜) [IsProbabilityMeasure μ]
    {L : 𝓜 → 𝓨 → ℝ≥0∞} (hL : Measurable (Function.uncurry L)) (Δ : ℝ≥0∞) (ε : ℝ)
    (hP_meas : ∀ alg : MIPrivateClass P_SY ε,
      Measurable (fun M ↦ (privateOutputLaw P_SY M alg).real {y | L M y ≤ Δ}))
    {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) (privateFanoOptEpsilon f P_SY μ L Δ ε)) :
    Δ ≤ privateLowerMinimaxQuantile P_SY L δ ε ∧ Δ ≤ privateStrictMinimaxQuantile P_SY L δ ε :=
  hp_interactive_fano hf hf1 (privateOutputLaw P_SY (ε := ε)) μ hL Δ hP_meas hδ

/-- Private high-probability interactive Fano method (uniform-supremum threshold form). -/
theorem private_hp_interactive_fano_sup [MeasurableSpace 𝓜] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    [∀ M alg, IsProbabilityMeasure (P_SY M alg)] (μ : Measure 𝓜) [IsProbabilityMeasure μ]
    {L : 𝓜 → 𝓨 → ℝ≥0∞} (hL : Measurable (Function.uncurry L)) (Δ : ℝ≥0∞) (ε : ℝ)
    (hP_meas : ∀ alg : MIPrivateClass P_SY ε,
      Measurable (fun M ↦ (privateOutputLaw P_SY M alg).real {y | L M y ≤ Δ}))
    {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) (privateFanoSupOptEpsilon f P_SY μ L Δ ε)) :
    Δ ≤ privateLowerMinimaxQuantile P_SY L δ ε ∧ Δ ≤ privateStrictMinimaxQuantile P_SY L δ ε :=
  hp_interactive_fano_sup hf hf1 (privateOutputLaw P_SY (ε := ε)) μ hL Δ hP_meas hδ

/-- Private high-probability interactive Le Cam method, total-variation form. -/
theorem private_hp_interactive_lecam_tv (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    [∀ M alg, IsProbabilityMeasure (P_SY M alg)] {L : 𝓜 → 𝓨 → ℝ≥0∞} (hL : ∀ M, Measurable (L M))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (ε : ℝ) {M₁ M₂ : 𝓜} {Δ : ℝ}
    (hsep : ∀ y : 𝓨, ENNReal.ofReal (2 * Δ) ≤ L M₁ y + L M₂ y)
    (htv : (⨆ alg : MIPrivateClass P_SY ε,
        ENNReal.ofReal (tvNorm (privateOutputLaw P_SY M₁ alg) (privateOutputLaw P_SY M₂ alg))) <
      ENNReal.ofReal (1 - 2 * δ)) :
    ENNReal.ofReal Δ ≤ privateLowerMinimaxQuantile P_SY L δ ε ∧
      ENNReal.ofReal Δ ≤ privateStrictMinimaxQuantile P_SY L δ ε :=
  hp_interactive_lecam_tv_iSup (privateOutputLaw P_SY (ε := ε)) hL hδ hsep htv

/-- Private high-probability interactive Le Cam method, Kullback–Leibler form. -/
theorem private_hp_interactive_lecam_kl (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    [∀ M alg, IsProbabilityMeasure (P_SY M alg)] {L : 𝓜 → 𝓨 → ℝ≥0∞} (hL : ∀ M, Measurable (L M))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (ε : ℝ) {M₁ M₂ : 𝓜} {Δ : ℝ}
    (hsep : ∀ y : 𝓨, ENNReal.ofReal (2 * Δ) ≤ L M₁ y + L M₂ y)
    (hkl : (⨆ alg : MIPrivateClass P_SY ε,
        klDiv (privateOutputLaw P_SY M₁ alg) (privateOutputLaw P_SY M₂ alg)) <
      ENNReal.ofReal (lecamLogBound δ)) :
    ENNReal.ofReal Δ ≤ privateLowerMinimaxQuantile P_SY L δ ε ∧
      ENNReal.ofReal Δ ≤ privateStrictMinimaxQuantile P_SY L δ ε :=
  hp_interactive_lecam_kl (privateOutputLaw P_SY (ε := ε)) hL hδ hsep hkl

/-- Bundled private high-probability interactive Le Cam theorem combining both total-variation and
Kullback–Leibler indistinguishability criteria over `MIPrivateClass P_SY ε`. -/
theorem private_hp_interactive_lecam (P_SY : 𝓜 → 𝓓 → Measure (𝓢 × 𝓨))
    [∀ M alg, IsProbabilityMeasure (P_SY M alg)] {L : 𝓜 → 𝓨 → ℝ≥0∞} (hL : ∀ M, Measurable (L M))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (ε : ℝ) {M₁ M₂ : 𝓜} {Δ : ℝ}
    (hsep : ∀ y : 𝓨, ENNReal.ofReal (2 * Δ) ≤ L M₁ y + L M₂ y) :
    (((⨆ alg : MIPrivateClass P_SY ε,
          ENNReal.ofReal (tvNorm (privateOutputLaw P_SY M₁ alg) (privateOutputLaw P_SY M₂ alg))) <
        ENNReal.ofReal (1 - 2 * δ)) →
      ENNReal.ofReal Δ ≤ privateLowerMinimaxQuantile P_SY L δ ε ∧
        ENNReal.ofReal Δ ≤ privateStrictMinimaxQuantile P_SY L δ ε) ∧
    (((⨆ alg : MIPrivateClass P_SY ε,
          klDiv (privateOutputLaw P_SY M₁ alg) (privateOutputLaw P_SY M₂ alg)) <
        ENNReal.ofReal (lecamLogBound δ)) →
      ENNReal.ofReal Δ ≤ privateLowerMinimaxQuantile P_SY L δ ε ∧
        ENNReal.ofReal Δ ≤ privateStrictMinimaxQuantile P_SY L δ ε) :=
  hp_interactive_lecam (privateOutputLaw P_SY (ε := ε)) hL hδ hsep

end PrivateCorollaries

end Papers.arxiv_2606_23096
