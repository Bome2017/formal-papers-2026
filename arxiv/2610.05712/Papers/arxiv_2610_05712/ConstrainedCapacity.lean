module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Benjamin D. Kim, Wanrong Zhang, Weitong Ruan,
Lav R. Varshney, Daniel Alabi, "SimpleMark: Fast Multi-Bit Text Watermarking under f-Divergence
Constraints", arXiv:2610.05712 (v1), https://arxiv.org/abs/2610.05712. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import PaperLib.InformationTheory.ChannelCapacity.Converse
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Papers.arxiv_2610_05712.TiltEmbedding

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# TV-Constrained Watermarking Channel Capacity, Vanishing-Distortion Limit, and Converse

This module formalizes Section 3.2 (`sections/theory.tex`, lines 125–212), Section 3.3
(`sections/theory.tex`, lines 213–241), and Appendix C.1 (`sections/appendix_theory.tex`,
lines 97–537) of SimpleMark (`arXiv:2610.05712v1`):

1. **Feasible Per-Key TV Channel Family and Single-Letter Constrained Capacities**
   (Section 3.2, Appendix C.1 Definitions 1, 2, 4, 5 `\label{def:universal-Ct}`):
   feasible per-key TV channel set `tvFeasibleChannels` using canonical
   `InformationTheory.pmfTVDist`, collapse to `{fun _ ↦ Q}` at $\varepsilon = 0$, feasibility of
   the closed-form two-scalar tilt, single-letter constrained capacities `tvConstrainedCapacity`
   ($C(\varepsilon)$) and `universalTvConstrainedCapacity` ($\widetilde{C}(\varepsilon)$), and
   compactness attainment of both suprema (Remark 1, `sections/appendix_theory.tex`, lines 525–536).
2. **Proposition 1: Perfect Distortion-Freeness and Vanishing Rate as
   $\varepsilon \to 0$** (`sections/theory.tex`, lines 129–199):
   zero mutual information of constant channels `channelMutualInfo_const`, exact collapse
   `tvConstrainedCapacity_zero` ($C(0) = 0$) and `universalTvConstrainedCapacity_zero`
   ($\widetilde{C}(0) = 0$), uniform-continuity vanishing limits
   `tendsto_tvConstrainedCapacity_zero` and `tendsto_universalTvConstrainedCapacity_zero`, and the
   resulting vanishing-rate squeeze corollaries for any rate family bounded by $C(\varepsilon)$ or
   $\widetilde{C}(\varepsilon)$.
3. **Proposition 2: Uniform Per-Key TV Distortion-Freeness**
   (`sections/appendix_theory.tex`, Definitions 1 and 3, lines 156–271):
   state-driven per-key embedding distribution `perKeyEmbeddingLaw`, uniform per-key TV bound
   `pmfTVDist_perKeyEmbeddingLaw_le`, bridge to `IsUniformPerKeyTVDistortionFree`, and
   specialization to the SimpleMark modular target-vertex shift
   `pmfTVDist_simpleMark_perKeyEmbeddingLaw_le`.
4. **Theorem 1 & Theorem 2:
   Converse under Uniform Per-Key TV Constraint** (`sections/theory.tex`, lines 216–240;
   `sections/appendix_theory.tex`, lines 140–154 and 302–451):
   conditional-memoryless token sequence law `watermarkSeqCondPMF`, joint token-and-side-information
   observation channel `watermarkObservationChannel`, uniform-message block decoding error
   `watermarkBlockError`, conditioning identity `channelMutualInfo_watermarkObservationChannel_eq`,
   chain-rule and Markov subadditivity `channelMutualInfo_watermarkSeqCondPMF_le_sum`, universal
   single-letter capacity bound `channelMutualInfo_watermarkObservationChannel_le_sum`,
   non-asymptotic Fano converse inequalities, and asymptotic $\limsup$ rate converse bounds.
5. **Theorem 3 and Remark 1: Achievability in the Idealized Induced
   DMC Model** (`sections/appendix_theory.tex`, lines 459–536):
   direct achievability under maximum and average block error of every rate $0 \le R < I(P_Z, W)$
   for any feasible channel family $W \in \mathcal{F}(\varepsilon)$, and existence of feasible
   channel families achieving any rate $0 \le R < C(\varepsilon)$ or
   $0 \le R < \widetilde{C}(\varepsilon)$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2610_05712`: `tvFeasibleChannels`,
`tvConstrainedCapacity`, `universalTvConstrainedCapacity`,
`isGreatest_image_channelMutualInfo_tvFeasibleChannels`,
`isGreatest_universalTvConstrainedCapacity_set`, `channelOutputPMF_const`,
`channelMutualInfo_const`, `tvConstrainedCapacity_zero`, `universalTvConstrainedCapacity_zero`,
`tendsto_tvConstrainedCapacity_zero`, `tendsto_universalTvConstrainedCapacity_zero`,
`tendsto_of_nonneg_of_le_tvConstrainedCapacity`,
`tendsto_of_nonneg_of_le_universalTvConstrainedCapacity`, `perKeyEmbeddingLaw`,
`pmfTVDist_perKeyEmbeddingLaw_le`, `isUniformPerKeyTVDistortionFree_perKeyEmbeddingLaw`,
`pmfTVDist_simpleMark_perKeyEmbeddingLaw_le`, `watermarkSeqCondPMF`,
`watermarkObservationChannel`, `watermarkCodewordError`, `watermarkBlockError`,
`channelMutualInfo_watermarkObservationChannel_eq`,
`channelMutualInfo_watermarkSeqCondPMF_le_sum`,
`channelMutualInfo_watermarkObservationChannel_le_sum`,
`one_sub_watermarkBlockError_mul_logb_card_le`,
`logb_card_le_sum_universalTvConstrainedCapacity_add`,
`rate_le_avg_universalTvConstrainedCapacity_add`,
`limsup_rate_le_limsup_avg_universalTvConstrainedCapacity`,
`limsup_watermarkRate_le_limsup_avg_universalTvConstrainedCapacity`,
`isAchievableMaxRate_of_lt_channelMutualInfo`, `isAchievableAvgRate_of_lt_channelMutualInfo`,
`exists_mem_tvFeasibleChannels_isAchievableMaxRate_of_lt_tvConstrainedCapacity`, and
`exists_mem_tvFeasibleChannels_isAchievableMaxRate_of_lt_universalTvConstrainedCapacity`.

## Source correspondence

- `sections/theory.tex`:
  - Section 3.2 (`\label{prop:rate-vanishes}`, lines 125–212).
  - Section 3.3 (`\label{thm:main-correct-converse}`, lines 213–241).
- `sections/appendix_theory.tex`:
  - Appendix C.1 (`\label{sec:capacity}`, Definitions 1–5 including `\label{def:universal-Ct}`,
    Proposition 2 `\label{prop:uniform-per-key-tv}`, Theorem 2 `\label{thm:correct-converse}`,
    Theorem 3 `\label{thm:tv-achievability}`, Remark 1, lines 97–537).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_05712

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### 1. Feasible Per-Key TV Channel Family and Single-Letter Constrained Capacities -/

section FeasibleChannelsAndCapacities

variable {Z X : Type*}

/-- Feasible per-key total-variation channel family
$\mathcal{F}(\varepsilon) = \{W : Z \to \mathrm{PMF}\,X \mid \forall z \in Z,\;
d_{\mathrm{TV}}(W(z), Q) \le \varepsilon\}$ around a base token distribution $Q : \mathrm{PMF}\,X$
(`sections/theory.tex`, line 133; `sections/appendix_theory.tex`, Definition 2, line 181). -/
def tvFeasibleChannels (Z : Type*) {X : Type*} [Fintype X] (Q : PMF X) (ε : ℝ) :
    Set (DiscreteChannel Z X) :=
  {W : DiscreteChannel Z X | ∀ z : Z, pmfTVDist (W z) Q ≤ ε}

/-- Definitional unfolding of `tvFeasibleChannels`. -/
theorem tvFeasibleChannels_def (Z : Type*) {X : Type*} [Fintype X] (Q : PMF X) (ε : ℝ) :
    tvFeasibleChannels Z Q ε =
      {W : DiscreteChannel Z X | ∀ z : Z, pmfTVDist (W z) Q ≤ ε} := by rfl

/-- Membership characterization for `tvFeasibleChannels Z Q ε`. -/
@[simp, grind =]
theorem mem_tvFeasibleChannels_iff [Fintype X] {Q : PMF X} {ε : ℝ} {W : DiscreteChannel Z X} :
    W ∈ tvFeasibleChannels Z Q ε ↔ ∀ z : Z, pmfTVDist (W z) Q ≤ ε := by rfl

/-- For $\varepsilon \ge 0$, the state-independent constant channel `fun _ ↦ Q` belongs to
`tvFeasibleChannels Z Q ε`. -/
theorem const_mem_tvFeasibleChannels [Fintype X] (Q : PMF X) {ε : ℝ} (hε : 0 ≤ ε) :
    (fun _ : Z ↦ Q) ∈ tvFeasibleChannels Z Q ε := by
  intro z
  simpa [pmfTVDist_self] using hε

/-- For $\varepsilon \ge 0$, `tvFeasibleChannels Z Q ε` is nonempty. -/
theorem tvFeasibleChannels_nonempty [Fintype X] (Q : PMF X) {ε : ℝ} (hε : 0 ≤ ε) :
    (tvFeasibleChannels Z Q ε).Nonempty :=
  ⟨fun _ ↦ Q, const_mem_tvFeasibleChannels Q hε⟩

/-- When $Z$ is nonempty and $\varepsilon < 0$, `tvFeasibleChannels Z Q ε` is empty. -/
theorem tvFeasibleChannels_eq_empty_of_lt_zero [Nonempty Z] [Fintype X] (Q : PMF X) {ε : ℝ}
    (hε : ε < 0) : tvFeasibleChannels Z Q ε = ∅ := by
  ext W
  simp only [mem_tvFeasibleChannels_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  exact ⟨z₀, not_le.mpr (hε.trans_le (pmfTVDist_nonneg (W z₀) Q))⟩

/-- Monotonicity of `tvFeasibleChannels Z Q ε` in the distortion budget $\varepsilon$. -/
theorem tvFeasibleChannels_mono [Fintype X] (Q : PMF X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    tvFeasibleChannels Z Q ε₁ ⊆ tvFeasibleChannels Z Q ε₂ :=
  fun _ hW z ↦ (hW z).trans hε

/-- At $\varepsilon = 0$, a channel family belongs to `tvFeasibleChannels Z Q 0` if and only if
every row equals the base distribution $Q$ (`sections/theory.tex`, lines 155–160). -/
theorem mem_tvFeasibleChannels_zero_iff [Fintype X] {Q : PMF X} {W : DiscreteChannel Z X} :
    W ∈ tvFeasibleChannels Z Q 0 ↔ W = fun _ ↦ Q := by
  rw [mem_tvFeasibleChannels_iff]
  refine ⟨fun h ↦ funext fun z ↦ pmfL1Dist_eq_zero_iff.mp ?_, fun h ↦ by subst h; simp⟩
  have hz := h z
  rw [pmfTVDist_eq_half_pmfL1Dist] at hz
  linarith [pmfL1Dist_nonneg (W z) Q]

/-- At $\varepsilon = 0$, `tvFeasibleChannels Z Q 0` collapses to the singleton `{fun _ ↦ Q}`. -/
@[simp, grind =]
theorem tvFeasibleChannels_zero (Z : Type*) {X : Type*} [Fintype X] (Q : PMF X) :
    tvFeasibleChannels Z Q 0 = {fun _ ↦ Q} := by
  ext W
  exact mem_tvFeasibleChannels_zero_iff

/-- Characterization of `tvFeasibleChannels` via the row-wise channel $\ell_1$ distance
`channelTVDist` when $Z$ is nonempty. -/
theorem mem_tvFeasibleChannels_iff_channelTVDist_le [Nonempty Z] [Fintype X] {Q : PMF X} {ε : ℝ}
    {W : DiscreteChannel Z X} :
    W ∈ tvFeasibleChannels Z Q ε ↔ (1 / 2 : ℝ) * channelTVDist W (fun _ ↦ Q) ≤ ε := by
  rw [mem_tvFeasibleChannels_iff]
  have hiff : (1 / 2 : ℝ) * channelTVDist W (fun _ ↦ Q) ≤ ε ↔
      channelTVDist W (fun _ ↦ Q) ≤ 2 * ε := by
    constructor <;> intro h <;> linarith
  rw [hiff, channelTVDist_le_iff]
  exact forall_congr' fun z ↦ by
    rw [pmfTVDist_eq_half_pmfL1Dist]
    constructor <;> intro h <;> linarith

/-- **Feasibility of the SimpleMark closed-form two-scalar tilt channel family**: given coloring
$\sigma : X \to Z$ with interior target-bin masses $0 < B(z) < 1$ for all $z \in Z$ and TV budget
$\varepsilon \ge 0$, the channel family assigning `twoScalarTilt` with target mass
`tvOptimalTargetMass (targetBinMass σ z Q) ε` to each vertex $z \in Z$ belongs to
`tvFeasibleChannels Z Q ε` (`sections/theory.tex`, lines 66–67). -/
theorem twoScalarTilt_tvOptimalTargetMass_mem_tvFeasibleChannels [Fintype X] [DecidableEq Z]
    (σ : X → Z) (Q : PMF X) {ε : ℝ}
    (hB0 : ∀ z : Z, 0 < targetBinMass σ z Q) (hB1 : ∀ z : Z, targetBinMass σ z Q < 1)
    (hε : 0 ≤ ε) :
    (fun z : Z ↦
      twoScalarTilt σ z Q (tvOptimalTargetMass (targetBinMass σ z Q) ε) (hB0 z) (hB1 z)
        (tvOptimalTargetMass_nonneg (hB0 z).le (hB1 z).le hε)
        (tvOptimalTargetMass_le_one (targetBinMass σ z Q) ε)) ∈
      tvFeasibleChannels Z Q ε :=
  fun z ↦ pmfTVDist_twoScalarTilt_tvOptimalTargetMass_le σ z Q (hB0 z) (hB1 z) hε

/-- **Feasibility of the $\alpha$-capped two-scalar tilt channel family**: the channel family
assigning `twoScalarTilt` with target mass
`cappedTvOptimalTargetMass (targetBinMass σ z Q) ε α_max` ($\alpha_{\max} \ge 1$) to each vertex
$z \in Z$ belongs to `tvFeasibleChannels Z Q ε`
(`sections/theory.tex`, line 67; Algorithm `\label{alg:pk-tv-encoder}`, line 37). -/
theorem twoScalarTilt_cappedTvOptimalTargetMass_mem_tvFeasibleChannels [Fintype X] [DecidableEq Z]
    (σ : X → Z) (Q : PMF X) {ε α_max : ℝ}
    (hB0 : ∀ z : Z, 0 < targetBinMass σ z Q) (hB1 : ∀ z : Z, targetBinMass σ z Q < 1)
    (hε : 0 ≤ ε) (hα : 1 ≤ α_max) :
    (fun z : Z ↦
      twoScalarTilt σ z Q
        (cappedTvOptimalTargetMass (targetBinMass σ z Q) ε α_max) (hB0 z) (hB1 z)
        (cappedTvOptimalTargetMass_nonneg (hB0 z).le (hB1 z).le hε hα)
        (cappedTvOptimalTargetMass_le_one (targetBinMass σ z Q) ε α_max)) ∈
      tvFeasibleChannels Z Q ε :=
  fun z ↦ pmfTVDist_twoScalarTilt_cappedTvOptimalTargetMass_le σ z Q (hB0 z) (hB1 z) hε hα

/-- Single-letter per-time constrained capacity
$C(\varepsilon) = \sup_{W \in \mathcal{F}(\varepsilon)} I(P_Z, W)$ for a fixed state distribution
$P_Z : \mathrm{PMF}\,Z$ and base token distribution $Q : \mathrm{PMF}\,X$
(`sections/theory.tex`, line 143; `sections/appendix_theory.tex`, Definition 4, line 276). -/
def tvConstrainedCapacity [Fintype Z] [Fintype X] (P_Z : PMF Z) (Q : PMF X) (ε : ℝ) : ℝ :=
  sSup ((fun W : DiscreteChannel Z X ↦ channelMutualInfo P_Z W) '' tvFeasibleChannels Z Q ε)

/-- Definitional unfolding of `tvConstrainedCapacity`. -/
theorem tvConstrainedCapacity_def [Fintype Z] [Fintype X] (P_Z : PMF Z) (Q : PMF X) (ε : ℝ) :
    tvConstrainedCapacity P_Z Q ε =
      sSup ((fun W : DiscreteChannel Z X ↦ channelMutualInfo P_Z W) ''
        tvFeasibleChannels Z Q ε) := by
  rfl

/-- Universal single-letter constrained capacity
$\widetilde{C}(\varepsilon) = \sup_{W \in \mathcal{F}(\varepsilon),\, P_Z \in \Delta(Z)} I(P_Z, W)$
optimizing jointly over feasible channel families $W \in \mathcal{F}(\varepsilon)$ and input state
distributions $P_Z : \mathrm{PMF}\,Z$
(`sections/appendix_theory.tex`, Definition 5 `\label{def:universal-Ct}`, line 291). -/
def universalTvConstrainedCapacity (Z : Type*) {X : Type*} [Fintype Z] [Fintype X]
    (Q : PMF X) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ W ∈ tvFeasibleChannels Z Q ε, ∃ P_Z : PMF Z, channelMutualInfo P_Z W = r}

/-- Definitional unfolding of `universalTvConstrainedCapacity`. -/
theorem universalTvConstrainedCapacity_def (Z : Type*) {X : Type*} [Fintype Z] [Fintype X]
    (Q : PMF X) (ε : ℝ) :
    universalTvConstrainedCapacity Z Q ε =
      sSup {r : ℝ | ∃ W ∈ tvFeasibleChannels Z Q ε,
        ∃ P_Z : PMF Z, channelMutualInfo P_Z W = r} := by
  rfl

/-- The mutual-information image `(channelMutualInfo P_Z ·) '' tvFeasibleChannels Z Q ε` is bounded
above by `Real.logb 2 (Fintype.card Z)`. -/
theorem bddAbove_image_channelMutualInfo_tvFeasibleChannels [Fintype Z] [Fintype X]
    (P_Z : PMF Z) (Q : PMF X) (ε : ℝ) :
    BddAbove ((fun W : DiscreteChannel Z X ↦ channelMutualInfo P_Z W) ''
      tvFeasibleChannels Z Q ε) :=
  ⟨Real.logb 2 (Fintype.card Z), by
    rintro _ ⟨W, _, rfl⟩
    exact channelMutualInfo_le_logb_card_left P_Z W⟩

/-- The defining set of `universalTvConstrainedCapacity Z Q ε` is bounded above by
`Real.logb 2 (Fintype.card Z)`. -/
theorem bddAbove_universalTvConstrainedCapacity_set (Z : Type*) {X : Type*} [Fintype Z] [Fintype X]
    (Q : PMF X) (ε : ℝ) :
    BddAbove {r : ℝ | ∃ W ∈ tvFeasibleChannels Z Q ε,
      ∃ P_Z : PMF Z, channelMutualInfo P_Z W = r} :=
  ⟨Real.logb 2 (Fintype.card Z), by
    rintro _ ⟨W, _, P_Z, rfl⟩
    exact channelMutualInfo_le_logb_card_left P_Z W⟩

/-- Every feasible channel $W \in \mathcal{F}(\varepsilon)$ satisfies
$I(P_Z, W) \le C(\varepsilon)$. -/
theorem channelMutualInfo_le_tvConstrainedCapacity [Fintype Z] [Fintype X]
    (P_Z : PMF Z) {Q : PMF X} {ε : ℝ} {W : DiscreteChannel Z X}
    (hW : W ∈ tvFeasibleChannels Z Q ε) :
    channelMutualInfo P_Z W ≤ tvConstrainedCapacity P_Z Q ε :=
  le_csSup (bddAbove_image_channelMutualInfo_tvFeasibleChannels P_Z Q ε) ⟨W, hW, rfl⟩

/-- Every feasible channel $W \in \mathcal{F}(\varepsilon)$ and state distribution
$P_Z : \mathrm{PMF}\,Z$ satisfy $I(P_Z, W) \le \widetilde{C}(\varepsilon)$
(`sections/appendix_theory.tex`, line 416). -/
theorem channelMutualInfo_le_universalTvConstrainedCapacity [Fintype Z] [Fintype X]
    (P_Z : PMF Z) {Q : PMF X} {ε : ℝ} {W : DiscreteChannel Z X}
    (hW : W ∈ tvFeasibleChannels Z Q ε) :
    channelMutualInfo P_Z W ≤ universalTvConstrainedCapacity Z Q ε :=
  le_csSup (bddAbove_universalTvConstrainedCapacity_set Z Q ε) ⟨W, hW, P_Z, rfl⟩

/-- Single-letter constrained capacity $C(\varepsilon)$ is always nonnegative. -/
theorem tvConstrainedCapacity_nonneg [Fintype Z] [Fintype X]
    (P_Z : PMF Z) (Q : PMF X) (ε : ℝ) :
    0 ≤ tvConstrainedCapacity P_Z Q ε := by
  rw [tvConstrainedCapacity_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨W, _, rfl⟩
  exact channelMutualInfo_nonneg P_Z W

/-- Universal single-letter constrained capacity $\widetilde{C}(\varepsilon)$ is always
nonnegative. -/
theorem universalTvConstrainedCapacity_nonneg (Z : Type*) {X : Type*} [Fintype Z] [Fintype X]
    (Q : PMF X) (ε : ℝ) :
    0 ≤ universalTvConstrainedCapacity Z Q ε := by
  rw [universalTvConstrainedCapacity_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨W, _, P_Z, rfl⟩
  exact channelMutualInfo_nonneg P_Z W

/-- For any fixed state distribution $P_Z : \mathrm{PMF}\,Z$, the fixed-input constrained capacity
never exceeds the universal constrained capacity:
$C(\varepsilon) \le \widetilde{C}(\varepsilon)$. -/
theorem tvConstrainedCapacity_le_universalTvConstrainedCapacity [Fintype Z] [Fintype X]
    (P_Z : PMF Z) (Q : PMF X) (ε : ℝ) :
    tvConstrainedCapacity P_Z Q ε ≤ universalTvConstrainedCapacity Z Q ε := by
  rw [tvConstrainedCapacity_def]
  refine Real.sSup_le ?_ (universalTvConstrainedCapacity_nonneg Z Q ε)
  rintro _ ⟨W, hW, rfl⟩
  exact channelMutualInfo_le_universalTvConstrainedCapacity P_Z hW

/-- Input-alphabet cardinality upper bound on `universalTvConstrainedCapacity`:
$\widetilde{C}(\varepsilon) \le \max(0, \log_2 |Z|)$. -/
theorem universalTvConstrainedCapacity_le_max_logb_card_left (Z : Type*) {X : Type*}
    [Fintype Z] [Fintype X] (Q : PMF X) (ε : ℝ) :
    universalTvConstrainedCapacity Z Q ε ≤ max 0 (Real.logb 2 (Fintype.card Z)) := by
  rw [universalTvConstrainedCapacity_def]
  refine Real.sSup_le ?_ (le_max_left 0 _)
  rintro _ ⟨W, _, P_Z, rfl⟩
  exact (channelMutualInfo_le_logb_card_left P_Z W).trans (le_max_right 0 _)

/-- When $Z$ is nonempty, every feasible channel $W \in \mathcal{F}(\varepsilon)$ satisfies
$\mathrm{infoCapacity}\,W \le \widetilde{C}(\varepsilon)$. -/
theorem infoCapacity_le_universalTvConstrainedCapacity [Fintype Z] [Nonempty Z] [Fintype X]
    {Q : PMF X} {ε : ℝ} {W : DiscreteChannel Z X} (hW : W ∈ tvFeasibleChannels Z Q ε) :
    infoCapacity W ≤ universalTvConstrainedCapacity Z Q ε := by
  rw [infoCapacity_def]
  exact csSup_le (Set.range_nonempty fun P_Z : PMF Z ↦ channelMutualInfo P_Z W)
    (by rintro _ ⟨P_Z, rfl⟩; exact channelMutualInfo_le_universalTvConstrainedCapacity P_Z hW)

/-- On a nonempty finite state alphabet $Z$, the universal constrained capacity equals the supremum
of `infoCapacity` across `tvFeasibleChannels Z Q ε`:
$\widetilde{C}(\varepsilon) = \sup_{W \in \mathcal{F}(\varepsilon)} C(W)$. -/
theorem universalTvConstrainedCapacity_eq_sSup_infoCapacity (Z : Type*) {X : Type*}
    [Fintype Z] [Nonempty Z] [Fintype X] (Q : PMF X) (ε : ℝ) :
    universalTvConstrainedCapacity Z Q ε =
      sSup (infoCapacity '' tvFeasibleChannels Z Q ε) := by
  have hbdd : BddAbove (infoCapacity '' tvFeasibleChannels Z Q ε) :=
    ⟨Real.logb 2 (Fintype.card Z), by
      rintro _ ⟨W, _, rfl⟩
      exact infoCapacity_le_logb_card_left W⟩
  have hnn_rhs : 0 ≤ sSup (infoCapacity '' tvFeasibleChannels Z Q ε) := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨W, _, rfl⟩
    exact infoCapacity_nonneg W
  refine le_antisymm ?_ ?_
  · rw [universalTvConstrainedCapacity_def]
    refine Real.sSup_le ?_ hnn_rhs
    rintro _ ⟨W, hW, P_Z, rfl⟩
    exact (channelMutualInfo_le_infoCapacity P_Z W).trans (le_csSup hbdd ⟨W, hW, rfl⟩)
  · refine Real.sSup_le ?_ (universalTvConstrainedCapacity_nonneg Z Q ε)
    rintro _ ⟨W, hW, rfl⟩
    exact infoCapacity_le_universalTvConstrainedCapacity hW

/-- Monotonicity of `tvConstrainedCapacity P_Z Q ε` in the distortion budget $\varepsilon$. -/
theorem tvConstrainedCapacity_mono [Fintype Z] [Fintype X]
    (P_Z : PMF Z) (Q : PMF X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    tvConstrainedCapacity P_Z Q ε₁ ≤ tvConstrainedCapacity P_Z Q ε₂ := by
  rw [tvConstrainedCapacity_def]
  refine Real.sSup_le ?_ (tvConstrainedCapacity_nonneg P_Z Q ε₂)
  rintro _ ⟨W, hW, rfl⟩
  exact channelMutualInfo_le_tvConstrainedCapacity P_Z (tvFeasibleChannels_mono Q hε hW)

/-- Monotonicity of `universalTvConstrainedCapacity Z Q ε` in the distortion budget
$\varepsilon$. -/
theorem universalTvConstrainedCapacity_mono (Z : Type*) {X : Type*} [Fintype Z] [Fintype X]
    (Q : PMF X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    universalTvConstrainedCapacity Z Q ε₁ ≤ universalTvConstrainedCapacity Z Q ε₂ := by
  rw [universalTvConstrainedCapacity_def]
  refine Real.sSup_le ?_ (universalTvConstrainedCapacity_nonneg Z Q ε₂)
  rintro _ ⟨W, hW, P_Z, rfl⟩
  exact channelMutualInfo_le_universalTvConstrainedCapacity P_Z (tvFeasibleChannels_mono Q hε hW)

private def tvFeasibleMatrixSet (Z : Type*) {X : Type*} [Fintype X] (Q : PMF X) (ε : ℝ) :
    Set (Z → X → ℝ) :=
  {w : Z → X → ℝ |
    (∀ z x, 0 ≤ w z x) ∧ (∀ z, ∑ x : X, w z x = 1) ∧
      (∀ z, (1 / 2 : ℝ) * ∑ x : X, |w z x - (Q x).toReal| ≤ ε)}

private lemma isCompact_tvFeasibleMatrixSet (Z : Type*) {X : Type*} [Fintype X]
    (Q : PMF X) (ε : ℝ) : IsCompact (tvFeasibleMatrixSet Z Q ε) := by
  have hclosed : IsClosed (tvFeasibleMatrixSet Z Q ε) := by
    have heq : tvFeasibleMatrixSet Z Q ε =
        (⋂ z : Z, ⋂ x : X, {w : Z → X → ℝ | 0 ≤ w z x}) ∩
        (⋂ z : Z, {w : Z → X → ℝ | ∑ x : X, w z x = 1}) ∩
        (⋂ z : Z, {w : Z → X → ℝ | (1 / 2 : ℝ) * ∑ x : X, |w z x - (Q x).toReal| ≤ ε}) := by
      ext w; simp [tvFeasibleMatrixSet, and_assoc]
    rw [heq]
    refine ((isClosed_iInter fun z ↦ isClosed_iInter fun x ↦
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun z ↦ isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun z ↦ isClosed_le (by fun_prop) continuous_const)
  have hsub : tvFeasibleMatrixSet Z Q ε ⊆ Set.Icc (0 : Z → X → ℝ) 1 := fun w ⟨h0, h1, _⟩ ↦
    ⟨h0, fun z x ↦ (Finset.single_le_sum (fun x' _ ↦ h0 z x') (Finset.mem_univ x)).trans_eq (h1 z)⟩
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private lemma nonempty_tvFeasibleMatrixSet (Z : Type*) {X : Type*} [Fintype X]
    (Q : PMF X) {ε : ℝ} (hε : 0 ≤ ε) : (tvFeasibleMatrixSet Z Q ε).Nonempty :=
  ⟨fun _ x ↦ (Q x).toReal, fun _ _ ↦ ENNReal.toReal_nonneg, fun _ ↦ Q.sum_toReal_eq_one,
    fun _ ↦ by simpa using hε⟩

private lemma exists_mem_tvFeasibleChannels_of_mem_matrixSet [Fintype X] {Q : PMF X} {ε : ℝ}
    {w : Z → X → ℝ} (hw : w ∈ tvFeasibleMatrixSet Z Q ε) :
    ∃ W ∈ tvFeasibleChannels Z Q ε, ∀ z x, (W z x).toReal = w z x := by
  rcases hw with ⟨h0, h1, htv⟩
  let W : DiscreteChannel Z X := fun z ↦ PMF.ofFintype (fun x ↦ ENNReal.ofReal (w z x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ h0 z x, h1 z, ENNReal.ofReal_one])
  have hW_eq : ∀ z x, (W z x).toReal = w z x := fun z x ↦ by
    simp only [W, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h0 z x)]
  refine ⟨W, fun z ↦ ?_, hW_eq⟩
  rw [pmfTVDist_eq_half_pmfL1Dist, pmfL1Dist_def]
  simpa [hW_eq] using htv z

private lemma matrix_mem_tvFeasibleMatrixSet [Fintype X] {Q : PMF X} {ε : ℝ}
    {W : DiscreteChannel Z X} (hW : W ∈ tvFeasibleChannels Z Q ε) :
    (fun z x ↦ (W z x).toReal) ∈ tvFeasibleMatrixSet Z Q ε := by
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun z ↦ (W z).sum_toReal_eq_one, fun z ↦ ?_⟩
  simpa [pmfTVDist_eq_half_pmfL1Dist, pmfL1Dist_def] using hW z

private lemma mutualInfoMatrix_eq_channelMutualInfo [Fintype Z] [Fintype X]
    (P_Z : PMF Z) (W : DiscreteChannel Z X) :
    ((∑ x : X, Real.negMulLog (∑ z : Z, (P_Z z).toReal * (W z x).toReal)) -
      ∑ z : Z, (P_Z z).toReal * ∑ x : X, Real.negMulLog (W z x).toReal) / Real.log 2 =
      channelMutualInfo P_Z W := by
  rw [channelMutualInfo_def, pmfShannonEntropyReal_def]
  simp_rw [← toReal_channelOutputPMF_apply, ← pmfShannonEntropyReal_def]

/-- **Remark 1: Compactness attainment of fixed-input constrained capacity $C(\varepsilon)$**
(`sections/appendix_theory.tex`, lines 525–536): on finite alphabets $Z, X$ with
$\varepsilon \ge 0$, `tvConstrainedCapacity P_Z Q ε` is attained by a feasible channel family
$W^\star \in \mathcal{F}(\varepsilon)$. -/
theorem isGreatest_image_channelMutualInfo_tvFeasibleChannels [Fintype Z] [Fintype X]
    (P_Z : PMF Z) (Q : PMF X) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest ((fun W : DiscreteChannel Z X ↦ channelMutualInfo P_Z W) ''
      tvFeasibleChannels Z Q ε) (tvConstrainedCapacity P_Z Q ε) := by
  let Φ : (Z → X → ℝ) → ℝ := fun w ↦
    ((∑ x : X, Real.negMulLog (∑ z : Z, (P_Z z).toReal * w z x)) -
      ∑ z : Z, (P_Z z).toReal * ∑ x : X, Real.negMulLog (w z x)) / Real.log 2
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := (isCompact_tvFeasibleMatrixSet Z Q ε).exists_isMaxOn
    (nonempty_tvFeasibleMatrixSet Z Q hε) hΦ_cont.continuousOn
  obtain ⟨W₀, hW₀_mem, hW₀_eq⟩ := exists_mem_tvFeasibleChannels_of_mem_matrixSet hw₀_mem
  have hΦ_eq : ∀ W : DiscreteChannel Z X, Φ (fun z x ↦ (W z x).toReal) = channelMutualInfo P_Z W :=
    fun W ↦ mutualInfoMatrix_eq_channelMutualInfo P_Z W
  have hΦ_W₀ : Φ w₀ = channelMutualInfo P_Z W₀ := by
    have hfun : (fun z x ↦ (W₀ z x).toReal) = w₀ := funext fun z ↦ funext (hW₀_eq z)
    rw [← hfun, hΦ_eq]
  have hgreat : IsGreatest ((fun W : DiscreteChannel Z X ↦ channelMutualInfo P_Z W) ''
      tvFeasibleChannels Z Q ε) (channelMutualInfo P_Z W₀) := by
    refine ⟨⟨W₀, hW₀_mem, rfl⟩, ?_⟩
    rintro _ ⟨W, hW, rfl⟩
    dsimp only
    rw [← hΦ_eq W, ← hΦ_W₀]
    exact hw₀_max (matrix_mem_tvFeasibleMatrixSet hW)
  rwa [tvConstrainedCapacity_def, hgreat.csSup_eq]

/-- **Remark 1: Existence of a capacity-achieving feasible channel family for $C(\varepsilon)$**
(`sections/appendix_theory.tex`, lines 525–536). -/
theorem exists_mem_tvFeasibleChannels_channelMutualInfo_eq_tvConstrainedCapacity
    [Fintype Z] [Fintype X] (P_Z : PMF Z) (Q : PMF X) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ W ∈ tvFeasibleChannels Z Q ε, channelMutualInfo P_Z W = tvConstrainedCapacity P_Z Q ε :=
  (isGreatest_image_channelMutualInfo_tvFeasibleChannels P_Z Q hε).1

/-- **Remark 1: Compactness attainment of universal constrained capacity
$\widetilde{C}(\varepsilon)$** (`sections/appendix_theory.tex`, lines 525–536): on finite alphabets
$Z, X$ with $Z$ nonempty and $\varepsilon \ge 0$, `universalTvConstrainedCapacity Z Q ε` is attained
jointly by a feasible channel family $W^\star \in \mathcal{F}(\varepsilon)$ and an input state
distribution $P_Z^\star : \mathrm{PMF}\,Z$. -/
theorem isGreatest_universalTvConstrainedCapacity_set [Fintype Z] [Nonempty Z] [Fintype X]
    (Q : PMF X) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest {r : ℝ | ∃ W ∈ tvFeasibleChannels Z Q ε,
      ∃ P_Z : PMF Z, channelMutualInfo P_Z W = r}
      (universalTvConstrainedCapacity Z Q ε) := by
  let Δ : Set (Z → ℝ) := {u : Z → ℝ | (∀ z, 0 ≤ u z) ∧ ∑ z : Z, u z = 1}
  have hΔ_closed : IsClosed Δ := by
    have heq : Δ = (⋂ z : Z, {u : Z → ℝ | 0 ≤ u z}) ∩ {u : Z → ℝ | ∑ z : Z, u z = 1} := by
      ext u; simp [Δ]
    rw [heq]
    exact (isClosed_iInter fun z ↦ isClosed_le continuous_const (continuous_apply z)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_comp : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed fun u ⟨h0, h1⟩ ↦
    ⟨h0, fun z ↦ (Finset.single_le_sum (fun z' _ ↦ h0 z') (Finset.mem_univ z)).trans_eq h1⟩
  have hΔ_ne : Δ.Nonempty := ⟨fun z ↦ (PMF.uniformFintype Z z).toReal,
    fun _ ↦ ENNReal.toReal_nonneg, (PMF.uniformFintype Z).sum_toReal_eq_one⟩
  let Ψ : (Z → X → ℝ) × (Z → ℝ) → ℝ := fun p ↦
    ((∑ x : X, Real.negMulLog (∑ z : Z, p.2 z * p.1 z x)) -
      ∑ z : Z, p.2 z * ∑ x : X, Real.negMulLog (p.1 z x)) / Real.log 2
  have hΨ_cont : Continuous Ψ := by dsimp [Ψ]; fun_prop
  obtain ⟨⟨w₀, u₀⟩, ⟨hw₀_mem, hu₀_nn, hu₀_sum⟩, hmax⟩ :=
    ((isCompact_tvFeasibleMatrixSet Z Q ε).prod hΔ_comp).exists_isMaxOn
      ((nonempty_tvFeasibleMatrixSet Z Q hε).prod hΔ_ne) hΨ_cont.continuousOn
  obtain ⟨W₀, hW₀_mem, hW₀_eq⟩ := exists_mem_tvFeasibleChannels_of_mem_matrixSet hw₀_mem
  let P_Z₀ : PMF Z := PMF.ofFintype (fun z ↦ ENNReal.ofReal (u₀ z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hu₀_nn z, hu₀_sum, ENNReal.ofReal_one])
  have hΨ_eq : ∀ (W : DiscreteChannel Z X) (P_Z : PMF Z),
      Ψ (fun z x ↦ (W z x).toReal, fun z ↦ (P_Z z).toReal) = channelMutualInfo P_Z W :=
    fun W P_Z ↦ mutualInfoMatrix_eq_channelMutualInfo P_Z W
  have hΨ_opt : Ψ (w₀, u₀) = channelMutualInfo P_Z₀ W₀ := by
    have hfunW : (fun z x ↦ (W₀ z x).toReal) = w₀ := funext fun z ↦ funext (hW₀_eq z)
    have hfunP : (fun z ↦ (P_Z₀ z).toReal) = u₀ := funext fun z ↦ by
      simp only [P_Z₀, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hu₀_nn z)]
    rw [← hfunW, ← hfunP, hΨ_eq]
  have hgreat : IsGreatest {r : ℝ | ∃ W ∈ tvFeasibleChannels Z Q ε,
      ∃ P_Z : PMF Z, channelMutualInfo P_Z W = r} (channelMutualInfo P_Z₀ W₀) := by
    refine ⟨⟨W₀, hW₀_mem, P_Z₀, rfl⟩, ?_⟩
    rintro _ ⟨W, hW, P_Z, rfl⟩
    rw [← hΨ_eq W P_Z, ← hΨ_opt]
    exact hmax ⟨matrix_mem_tvFeasibleMatrixSet hW,
      fun _ ↦ ENNReal.toReal_nonneg, P_Z.sum_toReal_eq_one⟩
  rwa [universalTvConstrainedCapacity_def, hgreat.csSup_eq]

/-- **Remark 1: Existence of a jointly optimal pair $(W^\star, P_Z^\star)$ achieving
$\widetilde{C}(\varepsilon)$** (`sections/appendix_theory.tex`, lines 525–536). -/
theorem exists_mem_tvFeasibleChannels_channelMutualInfo_eq_universalTvConstrainedCapacity
    [Fintype Z] [Nonempty Z] [Fintype X] (Q : PMF X) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ W ∈ tvFeasibleChannels Z Q ε, ∃ P_Z : PMF Z,
      channelMutualInfo P_Z W = universalTvConstrainedCapacity Z Q ε :=
  (isGreatest_universalTvConstrainedCapacity_set Q hε).1

end FeasibleChannelsAndCapacities

/-! ### 2. Proposition 1: Vanishing Rate as $\varepsilon \to 0$ -/

section VanishingRate

variable {Z X : Type*} [Fintype Z] [Fintype X]

omit [Fintype Z] [Fintype X] in
/-- The output distribution of a state-independent constant channel `fun _ ↦ Q` equals `Q`. -/
theorem channelOutputPMF_const (P_Z : PMF Z) (Q : PMF X) :
    channelOutputPMF P_Z (fun _ : Z ↦ Q) = Q := by
  rw [channelOutputPMF_def, PMF.bind_const]

/-- A state-independent constant channel `fun _ ↦ Q` carries zero mutual information
(`sections/theory.tex`, lines 160–161). -/
theorem channelMutualInfo_const (P_Z : PMF Z) (Q : PMF X) :
    channelMutualInfo P_Z (fun _ : Z ↦ Q) = 0 := by
  rw [channelMutualInfo_def, channelOutputPMF_const, ← Finset.sum_mul, P_Z.sum_toReal_eq_one,
    one_mul, sub_self, zero_div]

/-- Every channel family in `tvFeasibleChannels Z Q 0` has zero mutual information under any state
distribution `P_Z : PMF Z` (`sections/theory.tex`, lines 155–161). -/
theorem channelMutualInfo_eq_zero_of_mem_tvFeasibleChannels_zero (P_Z : PMF Z) {Q : PMF X}
    {W : DiscreteChannel Z X} (hW : W ∈ tvFeasibleChannels Z Q 0) :
    channelMutualInfo P_Z W = 0 := by
  rw [mem_tvFeasibleChannels_zero_iff.mp hW, channelMutualInfo_const]

/-- **Perfect distortion-freeness collapses fixed-input capacity**: $C(0) = 0$
(`sections/theory.tex`, Proposition 1 `\label{prop:rate-vanishes}`, line 162). -/
@[simp, grind =]
theorem tvConstrainedCapacity_zero (P_Z : PMF Z) (Q : PMF X) :
    tvConstrainedCapacity P_Z Q 0 = 0 := by
  refine le_antisymm ?_ (tvConstrainedCapacity_nonneg P_Z Q 0)
  rw [tvConstrainedCapacity_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨W, hW, rfl⟩
  exact (channelMutualInfo_eq_zero_of_mem_tvFeasibleChannels_zero P_Z hW).le

/-- **Perfect distortion-freeness collapses universal capacity**: $\widetilde{C}(0) = 0$
(`sections/appendix_theory.tex`, line 703). -/
@[simp, grind =]
theorem universalTvConstrainedCapacity_zero (Q : PMF X) :
    universalTvConstrainedCapacity Z Q 0 = 0 := by
  refine le_antisymm ?_ (universalTvConstrainedCapacity_nonneg Z Q 0)
  rw [universalTvConstrainedCapacity_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨W, hW, P_Z, rfl⟩
  exact (channelMutualInfo_eq_zero_of_mem_tvFeasibleChannels_zero P_Z hW).le

omit [Fintype Z] in
private lemma abs_toReal_sub_le_pmfL1Dist (P Q : PMF X) (x : X) :
    |(P x).toReal - (Q x).toReal| ≤ pmfL1Dist P Q := by
  rw [pmfL1Dist_def]
  exact Finset.single_le_sum (f := fun x' : X ↦ |(P x').toReal - (Q x').toReal|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)

omit [Fintype Z] in
private lemma abs_toReal_channelOutputPMF_sub_le_of_mem_tvFeasibleChannels [Finite Z]
    (P_Z : PMF Z) {Q : PMF X} {ε : ℝ} {W : DiscreteChannel Z X}
    (hW : W ∈ tvFeasibleChannels Z Q ε) (x : X) :
    |(channelOutputPMF P_Z W x).toReal - (Q x).toReal| ≤ 2 * ε := by
  let _ : Fintype Z := Fintype.ofFinite Z
  have hdiff : (channelOutputPMF P_Z W x).toReal - (Q x).toReal =
      ∑ z : Z, (P_Z z).toReal * ((W z x).toReal - (Q x).toReal) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← toReal_channelOutputPMF_apply, ← Finset.sum_mul, P_Z.sum_toReal_eq_one, one_mul]
  rw [hdiff]
  calc |∑ z : Z, (P_Z z).toReal * ((W z x).toReal - (Q x).toReal)|
      ≤ ∑ z : Z, |(P_Z z).toReal * ((W z x).toReal - (Q x).toReal)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : Z, (P_Z z).toReal * |(W z x).toReal - (Q x).toReal| := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ z : Z, (P_Z z).toReal * (2 * ε) := by
        refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h1 := abs_toReal_sub_le_pmfL1Dist (W z) Q x
        have h2 := hW z
        rw [pmfTVDist_eq_half_pmfL1Dist] at h2
        linarith
    _ = (∑ z : Z, (P_Z z).toReal) * (2 * ε) := (Finset.sum_mul _ _ _).symm
    _ = 2 * ε := by rw [P_Z.sum_toReal_eq_one, one_mul]

private lemma universalTvConstrainedCapacity_eventually_lt_nhds_zero (Q : PMF X) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ ε : ℝ in nhds 0, universalTvConstrainedCapacity Z Q ε < η := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let N : ℝ := Fintype.card X
  set γ : ℝ := η * Real.log 2 / (2 * (N + 1))
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hγ_pos : 0 < γ := div_pos (mul_pos hη hlog2) (by linarith)
  have hunif : UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif γ hγ_pos
  have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ2_pos] with ε hε_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε_ball
  rcases lt_or_ge ε 0 with hε_neg | hε_nn
  · have hzero : universalTvConstrainedCapacity Z Q ε = 0 := by
      refine le_antisymm ?_ (universalTvConstrainedCapacity_nonneg Z Q ε)
      rw [universalTvConstrainedCapacity_def]
      refine Real.sSup_le ?_ le_rfl
      rintro _ ⟨W, hW, P_Z, rfl⟩
      obtain ⟨z₀, _⟩ := P_Z.support_nonempty
      exfalso
      linarith [hW z₀, pmfTVDist_nonneg (W z₀) Q]
    linarith
  · have h2ε_lt : 2 * ε < δ := by
      rw [abs_of_nonneg hε_nn] at hε_ball
      linarith
    have hpmf_ent_close : ∀ P : PMF X, (∀ x : X, |(P x).toReal - (Q x).toReal| ≤ 2 * ε) →
        |pmfShannonEntropyReal P - pmfShannonEntropyReal Q| ≤ N * γ := fun P hP ↦ by
      rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
      calc |∑ x : X, (Real.negMulLog (P x).toReal - Real.negMulLog (Q x).toReal)|
          ≤ ∑ x : X, |Real.negMulLog (P x).toReal - Real.negMulLog (Q x).toReal| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : X, γ := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hP_Icc : (P x).toReal ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨ENNReal.toReal_nonneg,
                ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one x) |>.trans_eq
                  ENNReal.toReal_one⟩
            have hQ_Icc : (Q x).toReal ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨ENNReal.toReal_nonneg,
                ENNReal.toReal_mono ENNReal.one_ne_top (Q.coe_le_one x) |>.trans_eq
                  ENNReal.toReal_one⟩
            exact (hδ (P x).toReal hP_Icc (Q x).toReal hQ_Icc
              ((Real.dist_eq _ _).trans_le (hP x) |>.trans_lt h2ε_lt)).le
        _ = N * γ := by simp [N]
    have hmi_le : ∀ W ∈ tvFeasibleChannels Z Q ε, ∀ P_Z : PMF Z,
        channelMutualInfo P_Z W ≤ (2 * N * γ) / Real.log 2 := fun W hW P_Z ↦ by
      have hout_close :
          |pmfShannonEntropyReal (channelOutputPMF P_Z W) - pmfShannonEntropyReal Q| ≤ N * γ :=
        hpmf_ent_close (channelOutputPMF P_Z W) fun x ↦
          abs_toReal_channelOutputPMF_sub_le_of_mem_tvFeasibleChannels P_Z hW x
      have hrow_close : ∀ z : Z,
          |pmfShannonEntropyReal (W z) - pmfShannonEntropyReal Q| ≤ N * γ := fun z ↦
        hpmf_ent_close (W z) fun x ↦ by
          have hz := hW z
          rw [pmfTVDist_eq_half_pmfL1Dist] at hz
          exact (abs_toReal_sub_le_pmfL1Dist (W z) Q x).trans (by linarith)
      have hout_le : pmfShannonEntropyReal (channelOutputPMF P_Z W) ≤
          pmfShannonEntropyReal Q + N * γ := by
        linarith [(abs_le.mp hout_close).2]
      have hcond_ge : pmfShannonEntropyReal Q - N * γ ≤
          ∑ z : Z, (P_Z z).toReal * pmfShannonEntropyReal (W z) := by
        have h1 : (∑ z : Z, (P_Z z).toReal * (pmfShannonEntropyReal Q - N * γ)) ≤
            ∑ z : Z, (P_Z z).toReal * pmfShannonEntropyReal (W z) :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            (by linarith [(abs_le.mp (hrow_close z)).1]) ENNReal.toReal_nonneg
        rwa [← Finset.sum_mul, P_Z.sum_toReal_eq_one, one_mul] at h1
      rw [channelMutualInfo_def]
      exact div_le_div_of_nonneg_right (by linarith) hlog2.le
    have hsup_le : universalTvConstrainedCapacity Z Q ε ≤ (2 * N * γ) / Real.log 2 := by
      rw [universalTvConstrainedCapacity_def]
      refine Real.sSup_le ?_ (div_nonneg (by positivity) hlog2.le)
      rintro _ ⟨W, hW, P_Z, rfl⟩
      exact hmi_le W hW P_Z
    have hbound_lt : (2 * N * γ) / Real.log 2 < η := by
      have h1 : (2 * N * γ) / Real.log 2 = η * (N / (N + 1)) := by
        dsimp [γ]
        field_simp [hlog2.ne', (by linarith : (N + 1 : ℝ) ≠ 0)]
      rw [h1]
      have hfrac : N / (N + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    exact hsup_le.trans_lt hbound_lt

/-- **Vanishing universal constrained capacity as $\varepsilon \to 0$**:
$\lim_{\varepsilon \to 0} \widetilde{C}(\varepsilon) = 0$. -/
theorem tendsto_universalTvConstrainedCapacity_nhds_zero (Q : PMF X) :
    Filter.Tendsto (universalTvConstrainedCapacity Z Q) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [universalTvConstrainedCapacity_eventually_lt_nhds_zero (Z := Z) Q hη] with ε hε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (universalTvConstrainedCapacity_nonneg Z Q ε)]
  exact hε

/-- **Right-hand vanishing limit of universal constrained capacity**:
$\lim_{\varepsilon \to 0^+} \widetilde{C}(\varepsilon) = 0$. -/
theorem tendsto_universalTvConstrainedCapacity_zero (Q : PMF X) :
    Filter.Tendsto (universalTvConstrainedCapacity Z Q) (nhdsWithin 0 (Set.Ici 0)) (nhds 0) :=
  (tendsto_universalTvConstrainedCapacity_nhds_zero Q).mono_left nhdsWithin_le_nhds

/-- **Proposition 1: Vanishing constrained capacity as
$\varepsilon \to 0$** (`sections/theory.tex`, lines 129–151):
$\lim_{\varepsilon \to 0} C(\varepsilon) = 0$ in `nhds 0`. -/
theorem tendsto_tvConstrainedCapacity_nhds_zero (P_Z : PMF Z) (Q : PMF X) :
    Filter.Tendsto (tvConstrainedCapacity P_Z Q) (nhds 0) (nhds 0) :=
  squeeze_zero (fun ε ↦ tvConstrainedCapacity_nonneg P_Z Q ε)
    (fun ε ↦ tvConstrainedCapacity_le_universalTvConstrainedCapacity P_Z Q ε)
    (tendsto_universalTvConstrainedCapacity_nhds_zero Q)

/-- **Proposition 1: Right-hand vanishing limit
$\lim_{\varepsilon \to 0^+} C(\varepsilon) = 0$** (`sections/theory.tex`, line 149). -/
theorem tendsto_tvConstrainedCapacity_zero (P_Z : PMF Z) (Q : PMF X) :
    Filter.Tendsto (tvConstrainedCapacity P_Z Q) (nhdsWithin 0 (Set.Ici 0)) (nhds 0) :=
  (tendsto_tvConstrainedCapacity_nhds_zero P_Z Q).mono_left nhdsWithin_le_nhds

/-- **Proposition 1: Any nonnegative rate family bounded by
$C(\varepsilon)$ vanishes as $\varepsilon \to 0^+$** (`sections/theory.tex`, lines 149–151). -/
theorem tendsto_of_nonneg_of_le_tvConstrainedCapacity (P_Z : PMF Z) (Q : PMF X) {R : ℝ → ℝ}
    (hR0 : ∀ ε, 0 ≤ ε → 0 ≤ R ε) (hRC : ∀ ε, 0 ≤ ε → R ε ≤ tvConstrainedCapacity P_Z Q ε) :
    Filter.Tendsto R (nhdsWithin 0 (Set.Ici 0)) (nhds 0) :=
  squeeze_zero' (eventually_nhdsWithin_of_forall hR0) (eventually_nhdsWithin_of_forall hRC)
    (tendsto_tvConstrainedCapacity_zero P_Z Q)

/-- **Proposition 1: Any nonnegative rate family bounded by
$\widetilde{C}(\varepsilon)$ vanishes as $\varepsilon \to 0^+$**
(`sections/theory.tex`, lines 149–151). -/
theorem tendsto_of_nonneg_of_le_universalTvConstrainedCapacity (Q : PMF X) {R : ℝ → ℝ}
    (hR0 : ∀ ε, 0 ≤ ε → 0 ≤ R ε)
    (hRC : ∀ ε, 0 ≤ ε → R ε ≤ universalTvConstrainedCapacity Z Q ε) :
    Filter.Tendsto R (nhdsWithin 0 (Set.Ici 0)) (nhds 0) :=
  squeeze_zero' (eventually_nhdsWithin_of_forall hR0) (eventually_nhdsWithin_of_forall hRC)
    (tendsto_universalTvConstrainedCapacity_zero Q)

end VanishingRate

/-! ### 3. Proposition 2: Uniform Per-Key TV Bound -/

section UniformPerKeyTV

variable {T M V Z X : Type*}

/-- Per-step state-driven conditional token distribution
$P_{X_t \mid M=m, V_t=v} = W_t(z_t(m, v))$ given state map $z : M \to V \to Z$ and
state-conditioned channel $W : \mathrm{DiscreteChannel}\,Z\,X$
(`sections/appendix_theory.tex`, Definition 3, lines 192–206). -/
def perKeyEmbeddingLaw (z : M → V → Z) (W : DiscreteChannel Z X) (m : M) (v : V) : PMF X :=
  W (z m v)

/-- Definitional unfolding of `perKeyEmbeddingLaw`. -/
@[simp, grind =]
theorem perKeyEmbeddingLaw_def (z : M → V → Z) (W : DiscreteChannel Z X) (m : M) (v : V) :
    perKeyEmbeddingLaw z W m v = W (z m v) := by rfl

/-- **Proposition 2: Uniform per-key TV distortion-freeness**
(`sections/appendix_theory.tex`, lines 208–271): if at every time $t \in T$ the encoder uses a
channel family $W_t \in \mathcal{F}_t(\varepsilon)$, then the induced per-key token law satisfies
$d_{\mathrm{TV}}(P_{X_t \mid M=m, V_t=v}, Q_t) \le \varepsilon$ uniformly for all $t$, $m$, and
$v$. -/
theorem pmfTVDist_perKeyEmbeddingLaw_le [Fintype X]
    {Q : T → PMF X} {ε : ℝ} {z : T → M → V → Z} {W : T → DiscreteChannel Z X}
    (hW : ∀ t : T, W t ∈ tvFeasibleChannels Z (Q t) ε) (t : T) (m : M) (v : V) :
    pmfTVDist (perKeyEmbeddingLaw (z t) (W t) m v) (Q t) ≤ ε :=
  hW t (z t m v)

/-- Bridge from Proposition 2 to the standing definition
`IsUniformPerKeyTVDistortionFree` (Definition 1, `sections/appendix_theory.tex`, lines 156–271). -/
theorem isUniformPerKeyTVDistortionFree_perKeyEmbeddingLaw [Fintype X]
    {Q : T → PMF X} {ε : ℝ} {z : T → M → V → Z} {W : T → DiscreteChannel Z X}
    (hW : ∀ t : T, W t ∈ tvFeasibleChannels Z (Q t) ε) :
    IsUniformPerKeyTVDistortionFree (fun t m v ↦ perKeyEmbeddingLaw (z t) (W t) m v) Q ε := by
  rw [isUniformPerKeyTVDistortionFree_def]
  exact fun t m v ↦ pmfTVDist_perKeyEmbeddingLaw_le hW t m v

/-- Specialization of Proposition 2 to the SimpleMark modular
target-vertex shift $z_t(m, v) = (C_m(t) + v) \bmod q$ (`sections/appendix_theory.tex`,
line 200). -/
theorem pmfTVDist_simpleMark_perKeyEmbeddingLaw_le [Fintype X] {n q : ℕ}
    {Q : Fin n → PMF X} {ε : ℝ} (C : M → Fin n → ZMod q)
    {W : Fin n → DiscreteChannel (ZMod q) X}
    (hW : ∀ t : Fin n, W t ∈ tvFeasibleChannels (ZMod q) (Q t) ε)
    (t : Fin n) (m : M) (v : ZMod q) :
    pmfTVDist
      (perKeyEmbeddingLaw (fun m' v' ↦ simpleMarkTargetVertex (C m' t) v') (W t) m v)
      (Q t) ≤ ε :=
  hW t (simpleMarkTargetVertex (C m t) v)

end UniformPerKeyTV

/-! ### 4. Theorems 1 & 2 -/

section ConverseTheorem

variable {M V Z X : Type*}

/-- Conditional-memoryless token sequence distribution
$P_{X_{1:n} \mid M=m, V_{1:n}=v}(x_{1:n}) = \prod_{t=1}^n W_t(x_t \mid z_t(m, v_t))$ given message
$m \in M$ and side-information sequence $v \in V^n$
(`sections/appendix_theory.tex`, lines 146–151). -/
def watermarkSeqCondPMF {n : ℕ} (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (m : M) (v : Fin n → V) : PMF (Fin n → X) :=
  PMF.pi fun t : Fin n ↦ W t (z t m (v t))

/-- Definitional unfolding of `watermarkSeqCondPMF`. -/
theorem watermarkSeqCondPMF_def {n : ℕ} (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (m : M) (v : Fin n → V) :
    watermarkSeqCondPMF z W m v = PMF.pi fun t : Fin n ↦ W t (z t m (v t)) := by rfl

/-- Pointwise evaluation of `watermarkSeqCondPMF z W m v` at a token sequence `x : Fin n → X`. -/
@[simp, grind =]
theorem watermarkSeqCondPMF_apply {n : ℕ} (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (m : M) (v : Fin n → V) (x : Fin n → X) :
    watermarkSeqCondPMF z W m v x = ∏ t : Fin n, W t (z t m (v t)) (x t) :=
  PMF.pi_apply _ _

/-- Joint observation channel from message $m \in M$ to the decoder's observation pair
$(X_{1:n}, V_{1:n}) \in X^n \times V^n$ under side-information sequence prior
$P_V : \mathrm{PMF}(V^n)$ independent of $M$ (`sections/appendix_theory.tex`, lines 143–153). -/
def watermarkObservationChannel {n : ℕ} (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z)
    (W : Fin n → DiscreteChannel Z X) : DiscreteChannel M ((Fin n → X) × (Fin n → V)) :=
  fun m ↦ P_V.bind fun v ↦ (watermarkSeqCondPMF z W m v).map (fun x ↦ (x, v))

/-- Definitional unfolding of `watermarkObservationChannel`. -/
theorem watermarkObservationChannel_def {n : ℕ} (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z)
    (W : Fin n → DiscreteChannel Z X) :
    watermarkObservationChannel P_V z W =
      fun m ↦ P_V.bind fun v ↦ (watermarkSeqCondPMF z W m v).map (fun x ↦ (x, v)) := by rfl

private lemma bind_map_swap_apply {α β : Type*} (P_V : PMF α) (q : α → PMF β) (xv : β × α) :
    (P_V.bind fun v ↦ (q v).map (fun x ↦ (x, v))) xv = P_V xv.2 * q xv.2 xv.1 := by
  classical
  rcases xv with ⟨x, v⟩
  rw [PMF.bind_apply, tsum_eq_single v]
  · rw [PMF.map_apply, tsum_eq_single x]
    · simp
    · intro x' hx'
      simp [hx'.symm]
  · intro v' hv'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x' ↦ by simp [hv'.symm], mul_zero]

/-- Pointwise evaluation of `watermarkObservationChannel P_V z W m` at `(x, v)` equals
`P_V v * watermarkSeqCondPMF z W m v x`. -/
@[simp, grind =]
theorem watermarkObservationChannel_apply {n : ℕ} (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z)
    (W : Fin n → DiscreteChannel Z X) (m : M) (xv : (Fin n → X) × (Fin n → V)) :
    watermarkObservationChannel P_V z W m xv =
      P_V xv.2 * watermarkSeqCondPMF z W m xv.2 xv.1 :=
  bind_map_swap_apply P_V (fun v ↦ watermarkSeqCondPMF z W m v) xv

/-- Conditional decoding error probability $\Pr[\widehat{M} \ne m \mid M = m]$ when message
$m \in M$ is transmitted across `watermarkObservationChannel P_V z W` and decoded by
`dec : (Fin n → X) × (Fin n → V) → M`. -/
def watermarkCodewordError {n : ℕ} [Fintype V] [Fintype X] [DecidableEq M]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (dec : (Fin n → X) × (Fin n → V) → M) (m : M) : ℝ :=
  ∑ xv : (Fin n → X) × (Fin n → V),
    if dec xv ≠ m then (watermarkObservationChannel P_V z W m xv).toReal else 0

/-- Definitional unfolding of `watermarkCodewordError`. -/
theorem watermarkCodewordError_def {n : ℕ} [Fintype V] [Fintype X] [DecidableEq M]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (dec : (Fin n → X) × (Fin n → V) → M) (m : M) :
    watermarkCodewordError P_V z W dec m =
      ∑ xv : (Fin n → X) × (Fin n → V),
        if dec xv ≠ m then (watermarkObservationChannel P_V z W m xv).toReal else 0 := by rfl

/-- Nonnegativity of `watermarkCodewordError`. -/
theorem watermarkCodewordError_nonneg {n : ℕ} [Fintype V] [Fintype X] [DecidableEq M]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (dec : (Fin n → X) × (Fin n → V) → M) (m : M) :
    0 ≤ watermarkCodewordError P_V z W dec m :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Upper bound `watermarkCodewordError P_V z W dec m ≤ 1`. -/
theorem watermarkCodewordError_le_one {n : ℕ} [Fintype V] [Fintype X] [DecidableEq M]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (dec : (Fin n → X) × (Fin n → V) → M) (m : M) :
    watermarkCodewordError P_V z W dec m ≤ 1 := by
  refine (Finset.sum_le_sum fun xv _ ↦ ?_).trans_eq
    (watermarkObservationChannel P_V z W m).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Uniform-message average block decoding error probability
$P_e^{(n)} = \Pr[\widehat{M} \ne M] =
\frac{1}{|M|} \sum_{m \in M} \Pr[\widehat{M} \ne m \mid M = m]$
(`sections/theory.tex`, line 220; `sections/appendix_theory.tex`, line 306). -/
def watermarkBlockError {n : ℕ} [Fintype M] [Fintype V] [Fintype X] [DecidableEq M]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (dec : (Fin n → X) × (Fin n → V) → M) : ℝ :=
  (∑ m : M, watermarkCodewordError P_V z W dec m) / (Fintype.card M : ℝ)

/-- Definitional unfolding of `watermarkBlockError`. -/
theorem watermarkBlockError_def {n : ℕ} [Fintype M] [Fintype V] [Fintype X] [DecidableEq M]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (dec : (Fin n → X) × (Fin n → V) → M) :
    watermarkBlockError P_V z W dec =
      (∑ m : M, watermarkCodewordError P_V z W dec m) / (Fintype.card M : ℝ) := by rfl

/-- Nonnegativity of `watermarkBlockError`. -/
theorem watermarkBlockError_nonneg {n : ℕ} [Fintype M] [Fintype V] [Fintype X] [DecidableEq M]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (dec : (Fin n → X) × (Fin n → V) → M) :
    0 ≤ watermarkBlockError P_V z W dec :=
  div_nonneg (Finset.sum_nonneg fun m _ ↦ watermarkCodewordError_nonneg P_V z W dec m)
    (Nat.cast_nonneg _)

/-- Upper bound `watermarkBlockError P_V z W dec ≤ 1`. -/
theorem watermarkBlockError_le_one {n : ℕ} [Fintype M] [Fintype V] [Fintype X] [DecidableEq M]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (dec : (Fin n → X) × (Fin n → V) → M) :
    watermarkBlockError P_V z W dec ≤ 1 := by
  rw [watermarkBlockError_def]
  rcases Nat.eq_zero_or_pos (Fintype.card M) with h0 | hpos
  · simp [h0]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hpos), one_mul]
    exact (Finset.sum_le_sum fun m _ ↦ watermarkCodewordError_le_one P_V z W dec m).trans_eq
      (by simp)

private lemma pmfShannonEntropyReal_bind_map_swap {α β : Type*} [Fintype α] [Fintype β]
    (P_V : PMF α) (q : α → PMF β) :
    pmfShannonEntropyReal (P_V.bind fun v ↦ (q v).map (fun x ↦ (x, v))) =
      pmfShannonEntropyReal P_V + ∑ v : α, (P_V v).toReal * pmfShannonEntropyReal (q v) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type_right]
  have hrow : ∀ v : α,
      (∑ x : β,
        Real.negMulLog ((P_V.bind fun v' ↦ (q v').map (fun x' ↦ (x', v'))) (x, v)).toReal) =
        Real.negMulLog (P_V v).toReal + (P_V v).toReal * pmfShannonEntropyReal (q v) := fun v ↦ by
    have hterm : ∀ x : β,
        Real.negMulLog ((P_V.bind fun v' ↦ (q v').map (fun x' ↦ (x', v'))) (x, v)).toReal =
          (q v x).toReal * Real.negMulLog (P_V v).toReal +
            (P_V v).toReal * Real.negMulLog (q v x).toReal := fun x ↦ by
      rw [bind_map_swap_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (q v).sum_toReal_eq_one, one_mul,
      ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  simp_rw [hrow, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def]

private lemma channelOutputPMF_watermarkObservationChannel_eq {n : ℕ} [Finite M]
    (p_M : PMF M) (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z)
    (W : Fin n → DiscreteChannel Z X) :
    channelOutputPMF p_M (watermarkObservationChannel P_V z W) =
      P_V.bind fun v ↦
        (channelOutputPMF p_M (fun m ↦ watermarkSeqCondPMF z W m v)).map (fun x ↦ (x, v)) := by
  let _ : Fintype M := Fintype.ofFinite M
  ext ⟨x, v⟩
  rw [channelOutputPMF_apply_fintype, bind_map_swap_apply, channelOutputPMF_apply_fintype,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [watermarkObservationChannel_apply]
  ring

/-- **Independence conditioning identity for `watermarkObservationChannel`**
(`sections/appendix_theory.tex`, lines 355–360): because the side-information sequence $V_{1:n}$ is
independent of the message $M$, $I(M; X_{1:n}, V_{1:n}) = I(M; X_{1:n} \mid V_{1:n}) =
\sum_{v \in V^n} P_V(v)\, I(M; X_{1:n} \mid V_{1:n} = v)$. -/
theorem channelMutualInfo_watermarkObservationChannel_eq {n : ℕ}
    [Fintype M] [Fintype V] [Fintype X]
    (p_M : PMF M) (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z)
    (W : Fin n → DiscreteChannel Z X) :
    channelMutualInfo p_M (watermarkObservationChannel P_V z W) =
      ∑ v : Fin n → V, (P_V v).toReal *
        channelMutualInfo p_M (fun m ↦ watermarkSeqCondPMF z W m v) := by
  have hout : pmfShannonEntropyReal (channelOutputPMF p_M (watermarkObservationChannel P_V z W)) =
      pmfShannonEntropyReal P_V +
        ∑ v : Fin n → V, (P_V v).toReal *
          pmfShannonEntropyReal (channelOutputPMF p_M (fun m ↦ watermarkSeqCondPMF z W m v)) := by
    rw [channelOutputPMF_watermarkObservationChannel_eq, pmfShannonEntropyReal_bind_map_swap]
  have hcond :
      (∑ m : M, (p_M m).toReal * pmfShannonEntropyReal (watermarkObservationChannel P_V z W m)) =
        pmfShannonEntropyReal P_V +
          ∑ v : Fin n → V, (P_V v).toReal *
            ∑ m : M, (p_M m).toReal * pmfShannonEntropyReal (watermarkSeqCondPMF z W m v) := by
    have hrow : ∀ m : M,
        pmfShannonEntropyReal (watermarkObservationChannel P_V z W m) =
          pmfShannonEntropyReal P_V +
            ∑ v : Fin n → V, (P_V v).toReal *
              pmfShannonEntropyReal (watermarkSeqCondPMF z W m v) := fun m ↦
      pmfShannonEntropyReal_bind_map_swap P_V (fun v ↦ watermarkSeqCondPMF z W m v)
    simp_rw [hrow, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p_M.sum_toReal_eq_one,
      one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [channelMutualInfo_def, hout, hcond]
  simp_rw [channelMutualInfo_def, ← mul_div_assoc, ← Finset.sum_div, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  ring

private lemma sum_toReal_mul_comp {α β : Type*} [Fintype α] [Fintype β] (q : PMF α) (f : α → β)
    (φ : β → ℝ) :
    (∑ a : α, (q a).toReal * φ (f a)) = ∑ b : β, (q.map f b).toReal * φ b := by
  classical
  have hmap : ∀ b : β, (q.map f b).toReal = ∑ a with f a = b, (q a).toReal := fun b ↦ by
    have heq : q.map f b = ∑ a with f a = b, q a := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
    rw [heq, ENNReal.toReal_sum fun a _ ↦ q.apply_ne_top a]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ ↦ Finset.mem_univ (f a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmap b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

private lemma map_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ j, PMF (α j)) (i : ι) :
    (PMF.pi p).map (fun y ↦ y i) = p i := by
  classical
  ext a
  rw [PMF.map_apply]
  let eqv : (α i × ∀ j : {j // j ≠ i}, α j.1) ≃ ∀ j : ι, α j := (Equiv.piSplitAt i α).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : α i) (g : ∀ j : {j // j ≠ i}, α j.1),
      PMF.pi p (eqv (b, g)) = p i b * PMF.pi (fun j : {j // j ≠ i} ↦ p j.1) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, g) i = b := by simp [eqv]
    rw [hi]; congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : eqv (b, g) j.1 = g j := by simp [eqv, j.2]
    simpa [esub] using congrArg (p j.1) hj
  have hrow : ∀ b : α i,
      (∑' g : ∀ j : {j // j ≠ i}, α j.1,
        if a = eqv (b, g) i then PMF.pi p (eqv (b, g)) else 0) =
        if a = b then p i b else 0 := fun b ↦ by
    have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · simp [hab]
  simp_rw [hrow]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb.symm]

/-- Conditional output Shannon entropy of `watermarkSeqCondPMF z W m v` is the sum of the
single-letter conditional output entropies across time steps $t \in \mathrm{Fin}\,n$. -/
theorem pmfShannonEntropyReal_watermarkSeqCondPMF {n : ℕ} [Fintype X]
    (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X) (m : M) (v : Fin n → V) :
    pmfShannonEntropyReal (watermarkSeqCondPMF z W m v) =
      ∑ t : Fin n, pmfShannonEntropyReal (W t (z t m (v t))) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [watermarkSeqCondPMF_def, pmfShannonEntropyReal_def,
    show (∑ x : Fin n → X, Real.negMulLog (PMF.pi (fun t ↦ W t (z t m (v t))) x).toReal) =
      Real.log 2 * pmfEntropyBase 2 (PMF.pi fun t ↦ W t (z t m (v t))) by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2],
    pmfEntropyBase_pi 2 (fun t : Fin n ↦ W t (z t m (v t))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2, ← pmfShannonEntropyReal_def]

/-- Coordinate-$t$ output marginal of
`channelOutputPMF p_M (fun m ↦ watermarkSeqCondPMF z W m v)` equals the single-letter output
distribution `channelOutputPMF (p_M.map (fun m ↦ z t m (v t))) (W t)`. -/
theorem channelOutputPMF_watermarkSeqCondPMF_marginal {n : ℕ}
    (p_M : PMF M) (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (v : Fin n → V) (t : Fin n) :
    (channelOutputPMF p_M (fun m ↦ watermarkSeqCondPMF z W m v)).map (fun x ↦ x t) =
      channelOutputPMF (p_M.map (fun m ↦ z t m (v t))) (W t) := by
  rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind, PMF.bind_map]
  congr 1; funext m
  rw [watermarkSeqCondPMF_def, map_eval_pi]; rfl

private lemma pmfShannonEntropyReal_le_sum_map_eval {n : ℕ} [Fintype X] (r : PMF (Fin n → X)) :
    pmfShannonEntropyReal r ≤ ∑ t : Fin n, pmfShannonEntropyReal (r.map (fun x ↦ x t)) := by
  let rProd : PMF (Fin n → X) := PMF.pi fun t ↦ r.map (fun x ↦ x t)
  have hsub : r.support ⊆ rProd.support := fun x hx ↦ by
    rw [PMF.support_pi]
    exact fun t _ ↦ (PMF.mem_support_map_iff _ r (x t)).mpr ⟨x, hx, rfl⟩
  have hle := pmfShannonEntropy_le_pmfCrossEntropy r rProd
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, pmfCrossEntropy_fintype hsub] at hle
  have hrhs_eq : (∑ x : Fin n → X, -(r x).toReal * Real.log (rProd x).toReal) =
      ∑ t : Fin n, pmfShannonEntropyReal (r.map (fun x ↦ x t)) := by
    have hterm : ∀ x : Fin n → X, -(r x).toReal * Real.log (rProd x).toReal =
        ∑ t : Fin n, (r x).toReal * (-Real.log (r.map (fun w ↦ w t) (x t)).toReal) := fun x ↦ by
      by_cases hrx : r x = 0
      · simp [hrx]
      · have ht_pos : ∀ t : Fin n, (r.map (fun w ↦ w t) (x t)).toReal ≠ 0 := fun t ↦ by
          have hmem : x t ∈ (r.map (fun w ↦ w t)).support :=
            (PMF.mem_support_map_iff _ r (x t)).mpr ⟨x, (r.mem_support_iff x).mpr hrx, rfl⟩
          exact (ENNReal.toReal_pos (((r.map _).mem_support_iff _).mp hmem)
            ((r.map _).apply_ne_top _)).ne'
        have hprod_x : (rProd x).toReal = ∏ t : Fin n, (r.map (fun w ↦ w t) (x t)).toReal := by
          change (PMF.pi (fun t ↦ r.map (fun w ↦ w t)) x).toReal = _
          rw [PMF.pi_apply, ENNReal.toReal_prod]
        rw [hprod_x, Real.log_prod fun t _ ↦ ht_pos t, neg_mul, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sum_toReal_mul_comp r (fun w ↦ w t) (fun b ↦ -Real.log (r.map (fun w ↦ w t) b).toReal),
      pmfShannonEntropyReal_def]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Real.negMulLog_def]; ring
  rw [hrhs_eq] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun t _ ↦ pmfShannonEntropyReal_nonneg _)).mp hle

/-- **Chain-rule and conditional Markov subadditivity given $V_{1:n} = v$**
(`sections/appendix_theory.tex`, lines 367–398): for each realized side-information sequence
$v \in V^n$, the conditional mutual information $I(M; X_{1:n} \mid V_{1:n} = v)$ is bounded above by
the sum of single-letter mutual informations $\sum_{t=1}^n I(Z_t; X_t \mid V_{1:n} = v)$. -/
theorem channelMutualInfo_watermarkSeqCondPMF_le_sum {n : ℕ}
    [Fintype M] [Fintype Z] [Fintype X]
    (p_M : PMF M) (z : Fin n → M → V → Z) (W : Fin n → DiscreteChannel Z X)
    (v : Fin n → V) :
    channelMutualInfo p_M (fun m ↦ watermarkSeqCondPMF z W m v) ≤
      ∑ t : Fin n, channelMutualInfo (p_M.map (fun m ↦ z t m (v t))) (W t) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hout := (pmfShannonEntropyReal_le_sum_map_eval
    (channelOutputPMF p_M (fun m ↦ watermarkSeqCondPMF z W m v))).trans_eq <|
      Finset.sum_congr rfl fun t _ ↦ by rw [channelOutputPMF_watermarkSeqCondPMF_marginal]
  have hcond :
      (∑ m : M, (p_M m).toReal * pmfShannonEntropyReal (watermarkSeqCondPMF z W m v)) =
        ∑ t : Fin n, ∑ z_t : Z, ((p_M.map (fun m ↦ z t m (v t))) z_t).toReal *
          pmfShannonEntropyReal (W t z_t) := by
    simp_rw [pmfShannonEntropyReal_watermarkSeqCondPMF, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦
      sum_toReal_mul_comp p_M (fun m ↦ z t m (v t)) (fun z_t ↦ pmfShannonEntropyReal (W t z_t))
  simp_rw [channelMutualInfo_def]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hcond]
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

/-- **Universal single-letter capacity upper bound on `watermarkObservationChannel`**
(`sections/appendix_theory.tex`, lines 400–427): if at every time $t \in \mathrm{Fin}\,n$ the
channel family $W_t$ belongs to $\mathcal{F}_t(\varepsilon)$, then for any message prior
$p_M : \mathrm{PMF}\,M$,
$I(M; X_{1:n}, V_{1:n}) \le \sum_{t=1}^n \widetilde{C}_t(\varepsilon)$. -/
theorem channelMutualInfo_watermarkObservationChannel_le_sum {n : ℕ}
    [Fintype M] [Fintype V] [Fintype Z] [Fintype X]
    (p_M : PMF M) (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z)
    {Q : Fin n → PMF X} {ε : ℝ} {W : Fin n → DiscreteChannel Z X}
    (hW : ∀ t : Fin n, W t ∈ tvFeasibleChannels Z (Q t) ε) :
    channelMutualInfo p_M (watermarkObservationChannel P_V z W) ≤
      ∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε := by
  rw [channelMutualInfo_watermarkObservationChannel_eq]
  have hstep : ∀ v : Fin n → V,
      channelMutualInfo p_M (fun m ↦ watermarkSeqCondPMF z W m v) ≤
        ∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε := fun v ↦
    (channelMutualInfo_watermarkSeqCondPMF_le_sum p_M z W v).trans
      (Finset.sum_le_sum fun t _ ↦
        channelMutualInfo_le_universalTvConstrainedCapacity
          (p_M.map (fun m ↦ z t m (v t))) (hW t))
  calc ∑ v : Fin n → V, (P_V v).toReal *
        channelMutualInfo p_M (fun m ↦ watermarkSeqCondPMF z W m v)
      ≤ ∑ v : Fin n → V, (P_V v).toReal *
          (∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε) :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hstep v) ENNReal.toReal_nonneg
    _ = (∑ v : Fin n → V, (P_V v).toReal) *
          (∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε) :=
        (Finset.sum_mul _ _ _).symm
    _ = ∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε := by
        rw [P_V.sum_toReal_eq_one, one_mul]

/-- **Non-asymptotic Fano converse bound for uniform per-key TV-constrained watermarking**
(Theorem 1 `\label{thm:main-correct-converse}`, Theorem 2 `\label{thm:correct-converse}`,
`sections/appendix_theory.tex`, lines 329–434): if $W_t \in \mathcal{F}_t(\varepsilon)$ for all
$t \in \mathrm{Fin}\,n$, then on any nonempty finite message alphabet $M$,
$(1 - P_e^{(n)}) \log_2 |M| \le \sum_{t=1}^n \widetilde{C}_t(\varepsilon) + 1$. -/
theorem one_sub_watermarkBlockError_mul_logb_card_le {n : ℕ}
    [Fintype M] [Nonempty M] [DecidableEq M] [Fintype V] [Fintype Z] [Fintype X]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z)
    {Q : Fin n → PMF X} {ε : ℝ} {W : Fin n → DiscreteChannel Z X}
    (hW : ∀ t : Fin n, W t ∈ tvFeasibleChannels Z (Q t) ε)
    (dec : (Fin n → X) × (Fin n → V) → M) :
    (1 - watermarkBlockError P_V z W dec) * Real.logb 2 (Fintype.card M) ≤
      (∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε) + 1 := by
  have hsum_nn : 0 ≤ ∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε :=
    Finset.sum_nonneg fun t _ ↦ universalTvConstrainedCapacity_nonneg Z (Q t) ε
  obtain ⟨v₀, _⟩ := P_V.support_nonempty
  obtain ⟨m₀⟩ := ‹Nonempty M›
  obtain ⟨x₀, _⟩ := (watermarkSeqCondPMF z W m₀ v₀).support_nonempty
  have hcard_pos : 0 < Fintype.card M := Fintype.card_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcard_pos) with hM1 | hM2
  · rw [← hM1, Nat.cast_one, Real.logb_one, mul_zero]
    linarith
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let Y_obs := (Fin n → X) × (Fin n → V)
    have _ : Nonempty Y_obs := ⟨(x₀, v₀)⟩
    let _ : MeasurableSpace M := ⊤
    let _ : MeasurableSpace Y_obs := ⊤
    have _ : DiscreteMeasurableSpace M := ⟨fun _ ↦ trivial⟩
    have _ : DiscreteMeasurableSpace Y_obs := ⟨fun _ ↦ trivial⟩
    let u : PMF M := PMF.uniformFintype M
    let V_obs : DiscreteChannel M Y_obs := watermarkObservationChannel P_V z W
    let q : PMF (M × Y_obs) := channelJointPMF u V_obs
    let P : Measure (M × Y_obs) := q.toMeasure
    have hU_meas : Measurable (Prod.fst : M × Y_obs → M) := measurable_fst
    have hY_meas : Measurable (Prod.snd : M × Y_obs → Y_obs) := measurable_snd
    have hg_meas : Measurable dec := Measurable.of_discrete
    have hmap_fst : P.map Prod.fst = u.toMeasure := by
      dsimp [P, q]
      rw [PMF.toMeasure_map Prod.fst _ measurable_fst, map_fst_channelJointPMF]
    have hent_U : shannonEntropyRVReal Prod.fst P = Real.log (Fintype.card M) := by
      rw [shannonEntropyRVReal_def, hmap_fst, shannonEntropyReal_toMeasure,
        (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl]
    have hmi_eq : (mutualInfoRV Prod.fst Prod.snd P).toReal =
        Real.log 2 * channelMutualInfo u V_obs := by
      have hid : P.map (fun ω : M × Y_obs ↦ (ω.1, ω.2)) = P := Measure.map_id
      rw [mutualInfoRV_def, hid]
      have hbr := toReal_mutualInfo_channelJointPMF u V_obs
      dsimp [P, q]
      linarith [(div_eq_iff hlog2.ne').mp hbr]
    have hmi_le : (mutualInfoRV Prod.fst Prod.snd P).toReal ≤
        Real.log 2 * (∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε) := by
      rw [hmi_eq]
      exact mul_le_mul_of_nonneg_left
        (channelMutualInfo_watermarkObservationChannel_le_sum u P_V z hW) hlog2.le
    have herr_eq : P.real {ω : M × Y_obs | dec ω.2 ≠ ω.1} =
        watermarkBlockError P_V z W dec := by
      classical
      let S : Finset (M × Y_obs) := Finset.univ.filter fun ω ↦ dec ω.2 ≠ ω.1
      have hS : ({ω : M × Y_obs | dec ω.2 ≠ ω.1} : Set (M × Y_obs)) =
          (S : Set (M × Y_obs)) := by ext ω; simp [S]
      rw [hS, Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
      have hsing : ∀ ω : M × Y_obs,
          (P {ω}).toReal =
            (Fintype.card M : ℝ)⁻¹ * (watermarkObservationChannel P_V z W ω.1 ω.2).toReal :=
        fun ⟨m, xv⟩ ↦ by
          dsimp [P, q, u, V_obs]
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            channelJointPMF_apply, PMF.uniformFintype_apply, ENNReal.toReal_mul,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [hsing, Fintype.sum_prod_type]
      rw [watermarkBlockError_def, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [watermarkCodewordError_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun xv _ ↦ by split_ifs <;> simp
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P) hM2
      hU_meas.aemeasurable hY_meas.aemeasurable hg_meas
    rw [herr_eq] at hfano
    have hcond_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (P := P) hU_meas.aemeasurable hY_meas.aemeasurable
    rw [hent_U] at hcond_eq
    have hM_ge2 : (2 : ℝ) ≤ Fintype.card M := by exact_mod_cast hM2
    have hlog_mono : Real.log ((Fintype.card M : ℝ) - 1) ≤ Real.log (Fintype.card M) :=
      Real.log_le_log (by linarith) (by linarith)
    have hpe_nn : 0 ≤ watermarkBlockError P_V z W dec := watermarkBlockError_nonneg P_V z W dec
    have hmul_log : watermarkBlockError P_V z W dec * Real.log ((Fintype.card M : ℝ) - 1) ≤
        watermarkBlockError P_V z W dec * Real.log (Fintype.card M) :=
      mul_le_mul_of_nonneg_left hlog_mono hpe_nn
    have hmain : (1 - watermarkBlockError P_V z W dec) * Real.log (Fintype.card M) ≤
        Real.log 2 * ((∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε) + 1) := by
      linarith
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2]
    linarith

/-- Additive form of the non-asymptotic Fano converse bound
(`sections/appendix_theory.tex`, line 433):
$\log_2 |M| \le \sum_{t=1}^n \widetilde{C}_t(\varepsilon) + 1 + \log_2 |M|\, P_e^{(n)}$. -/
theorem logb_card_le_sum_universalTvConstrainedCapacity_add {n : ℕ}
    [Fintype M] [Nonempty M] [DecidableEq M] [Fintype V] [Fintype Z] [Fintype X]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z)
    {Q : Fin n → PMF X} {ε : ℝ} {W : Fin n → DiscreteChannel Z X}
    (hW : ∀ t : Fin n, W t ∈ tvFeasibleChannels Z (Q t) ε)
    (dec : (Fin n → X) × (Fin n → V) → M) :
    Real.logb 2 (Fintype.card M) ≤
      (∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε) + 1 +
        Real.logb 2 (Fintype.card M) * watermarkBlockError P_V z W dec := by
  linarith [one_sub_watermarkBlockError_mul_logb_card_le P_V z hW dec]

/-- **Theorem 1 & Theorem 2,
finite-$n$ rate converse under uniform per-key TV constraint**
(`sections/theory.tex`, lines 228–233; `sections/appendix_theory.tex`, lines 314–319 and 436–442):
for blocklength $n > 0$, message alphabet $|M| = 2^k$, embedded rate $R_n = k / n$, and feasible
channel families $W_t \in \mathcal{F}_t(\varepsilon)$,
$R_n \le \frac{1}{n} \sum_{t=1}^n \widetilde{C}_t(\varepsilon) + \frac{1 + n R_n P_e^{(n)}}{n}$. -/
theorem rate_le_avg_universalTvConstrainedCapacity_add {n k : ℕ} (hn : 0 < n)
    [Fintype M] [DecidableEq M] [Fintype V] [Fintype Z] [Fintype X]
    (hcard : Fintype.card M = 2 ^ k)
    (P_V : PMF (Fin n → V)) (z : Fin n → M → V → Z)
    {Q : Fin n → PMF X} {ε : ℝ} {W : Fin n → DiscreteChannel Z X}
    (hW : ∀ t : Fin n, W t ∈ tvFeasibleChannels Z (Q t) ε)
    (dec : (Fin n → X) × (Fin n → V) → M) :
    (k : ℝ) / (n : ℝ) ≤
      (1 / (n : ℝ)) * (∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε) +
        (1 + (n : ℝ) * ((k : ℝ) / (n : ℝ)) * watermarkBlockError P_V z W dec) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have _ : Nonempty M := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  have hlogb : Real.logb 2 (Fintype.card M) = (k : ℝ) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb, Real.log_pow,
      mul_div_cancel_right₀ _ hlog2.ne']
  have hfano := logb_card_le_sum_universalTvConstrainedCapacity_add P_V z hW dec
  rw [hlogb] at hfano
  have hdiv := div_le_div_of_nonneg_right hfano hn_pos.le
  have hrhs :
      ((∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε) + 1 +
          (k : ℝ) * watermarkBlockError P_V z W dec) / (n : ℝ) =
        (1 / (n : ℝ)) * (∑ t : Fin n, universalTvConstrainedCapacity Z (Q t) ε) +
          (1 + (n : ℝ) * ((k : ℝ) / (n : ℝ)) * watermarkBlockError P_V z W dec) / (n : ℝ) := by
    rw [mul_div_cancel₀ _ hn_pos.ne']
    ring
  rwa [hrhs] at hdiv

/-- **Analytical $\limsup$ converse bound**
(Theorem 1 `\label{thm:main-correct-converse}`, Theorem 2 `\label{thm:correct-converse}`,
`sections/theory.tex`, lines 234–239; `sections/appendix_theory.tex`, lines 320–325 and 445–450):
if $(R_n)$ is a bounded nonnegative rate sequence ($0 \le R_n \le B$), $(C_n)$ is bounded above,
$P_e^{(n)} \to 0$, and $R_n \le C_n + (1 + n R_n P_e^{(n)}) / n$ for all $n \ge 1$, then
$\limsup_{n \to \infty} R_n \le \limsup_{n \to \infty} C_n$. -/
theorem limsup_rate_le_limsup_avg_universalTvConstrainedCapacity
    {R C_avg P_e : ℕ → ℝ} {B : ℝ}
    (hR_nn : ∀ n, 0 ≤ R n) (hR_bdd : ∀ n, R n ≤ B)
    (hC_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop C_avg)
    (hPe_nn : ∀ n, 0 ≤ P_e n)
    (hPe : Filter.Tendsto P_e Filter.atTop (nhds 0))
    (hle : ∀ n, 0 < n → R n ≤ C_avg n + (1 + (n : ℝ) * R n * P_e n) / (n : ℝ)) :
    Filter.limsup R Filter.atTop ≤ Filter.limsup C_avg Filter.atTop := by
  have hR_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop R :=
    (Filter.isBoundedUnder_of ⟨0, fun n ↦ hR_nn n⟩).isCoboundedUnder_le
  have herr_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) + max B 0 * P_e n) Filter.atTop (nhds 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add
      ((tendsto_const_nhds (x := max B 0)).mul hPe)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hC_ev := Filter.eventually_lt_of_limsup_lt
    (b := Filter.limsup C_avg Filter.atTop + η / 2) (by linarith) hC_bdd
  have herr_ev := herr_tendsto.eventually (gt_mem_nhds (half_pos hη))
  refine Filter.limsup_le_of_le hR_cobdd ?_
  filter_upwards [eventually_ge_atTop 1, hC_ev, herr_ev] with n hn1 hCn herrn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hstep := hle n hn1
  have hmul : R n * P_e n ≤ max B 0 * P_e n :=
    mul_le_mul_of_nonneg_right ((hR_bdd n).trans (le_max_left B 0)) (hPe_nn n)
  have hfrac : (1 + (n : ℝ) * R n * P_e n) / (n : ℝ) ≤ 1 / (n : ℝ) + max B 0 * P_e n := by
    rw [add_div, mul_assoc, mul_div_cancel_left₀ _ hn_pos.ne']
    linarith
  linarith

/-- **Theorem 1 & Theorem 2,
asymptotic $\limsup$ converse for a sequence of uniform per-key TV-constrained watermarking
schemes** (`sections/theory.tex`, lines 234–240; `sections/appendix_theory.tex`, lines 320–326):
for any sequence of length-$n$ conditional-memoryless watermarking schemes with message alphabet
$|M_n| = 2^{k_n}$, embedded rate $R_n = k_n / n$ bounded above by $B$, feasible per-key channels
$W_{n, t} \in \mathcal{F}_{n, t}(\varepsilon)$, and vanishing block decoding error
$P_e^{(n)} \to 0$,
$\limsup_{n \to \infty} R_n \le \limsup_{n \to \infty} \frac{1}{n} \sum_{t=1}^n
\widetilde{C}_{n, t}(\varepsilon)$. -/
theorem limsup_watermarkRate_le_limsup_avg_universalTvConstrainedCapacity
    [Fintype V] [Fintype Z] [Fintype X]
    {M : ℕ → Type*} [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    {k : ℕ → ℕ} (hcard : ∀ n, Fintype.card (M n) = 2 ^ k n)
    (P_V : ∀ n, PMF (Fin n → V)) (z : ∀ n, Fin n → M n → V → Z)
    {Q : ∀ n, Fin n → PMF X} {ε : ℝ}
    {W : ∀ n, Fin n → DiscreteChannel Z X}
    (hW : ∀ n (t : Fin n), W n t ∈ tvFeasibleChannels Z (Q n t) ε)
    (dec : ∀ n, (Fin n → X) × (Fin n → V) → M n)
    {B : ℝ} (hR_bdd : ∀ n, (k n : ℝ) / (n : ℝ) ≤ B)
    (hPe : Filter.Tendsto (fun n ↦ watermarkBlockError (P_V n) (z n) (W n) (dec n))
      Filter.atTop (nhds 0)) :
    Filter.limsup (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop ≤
      Filter.limsup
        (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ t : Fin n, universalTvConstrainedCapacity Z (Q n t) ε)
        Filter.atTop := by
  have hC_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ t : Fin n, universalTvConstrainedCapacity Z (Q n t) ε) := by
    refine Filter.isBoundedUnder_of ⟨max 0 (Real.logb 2 (Fintype.card Z)), fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [one_div, inv_mul_le_iff₀ hn_pos]
      exact (Finset.sum_le_sum fun t _ ↦
        universalTvConstrainedCapacity_le_max_logb_card_left Z (Q n t) ε).trans_eq (by simp)
  exact limsup_rate_le_limsup_avg_universalTvConstrainedCapacity
    (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hR_bdd hC_bdd
    (fun n ↦ watermarkBlockError_nonneg (P_V n) (z n) (W n) (dec n)) hPe
    (fun n hn ↦ rate_le_avg_universalTvConstrainedCapacity_add hn (hcard n)
      (P_V n) (z n) (hW n) (dec n))

end ConverseTheorem

/-! ### 5. Theorem 3 & Remark 1: Idealized DMC Achievability -/

section AchievabilityTheorem

variable {Z X : Type*} [Fintype Z] [Nonempty Z] [Fintype X]

/-- **Theorem 3, direct part for an induced DMC (maximum block
error)** (`sections/appendix_theory.tex`, lines 459–513): in the stationary induced DMC model where
the state process has marginal $P_Z$, every rate $0 \le R < I(P_Z, W)$ is achievable on $W$ with
vanishing maximum block error probability. -/
theorem isAchievableMaxRate_of_lt_channelMutualInfo
    (P_Z : PMF Z) {W : DiscreteChannel Z X} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < channelMutualInfo P_Z W) :
    IsAchievableMaxRate W R :=
  isAchievableMaxRate_of_lt_infoCapacity hR0 (hR.trans_le (channelMutualInfo_le_infoCapacity P_Z W))

/-- **Theorem 3, direct part for an induced DMC (average block
error)** (`sections/appendix_theory.tex`, lines 459–513): in the stationary induced DMC model where
the state process has marginal $P_Z$, every rate $0 \le R < I(P_Z, W)$ is achievable on $W$ with
vanishing average block error probability. -/
theorem isAchievableAvgRate_of_lt_channelMutualInfo
    (P_Z : PMF Z) {W : DiscreteChannel Z X} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < channelMutualInfo P_Z W) :
    IsAchievableAvgRate W R :=
  (isAchievableMaxRate_of_lt_channelMutualInfo P_Z hR0 hR).isAchievableAvgRate

/-- **Theorem 3, direct part under per-key TV feasibility
(maximum block error)** (`sections/appendix_theory.tex`, lines 459–514): when the encoder uses a
fixed feasible channel family $W \in \mathcal{F}(\varepsilon)$ and the state process has marginal
$P_Z$, the channel satisfies the uniform per-key TV constraint
$\forall z, d_{\mathrm{TV}}(W(z), Q) \le \varepsilon$ and every rate $0 \le R < I(P_Z, W)$ is
achievable with vanishing maximum block error probability. -/
theorem isAchievableMaxRate_of_lt_channelMutualInfo_of_mem_tvFeasibleChannels
    (P_Z : PMF Z) {Q : PMF X} {ε : ℝ} {W : DiscreteChannel Z X}
    (hW : W ∈ tvFeasibleChannels Z Q ε) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < channelMutualInfo P_Z W) :
    (∀ z : Z, pmfTVDist (W z) Q ≤ ε) ∧ IsAchievableMaxRate W R :=
  ⟨mem_tvFeasibleChannels_iff.mp hW, isAchievableMaxRate_of_lt_channelMutualInfo P_Z hR0 hR⟩

/-- **Theorem 3, direct part under per-key TV feasibility
(average block error)** (`sections/appendix_theory.tex`, lines 459–514): when the encoder uses a
fixed feasible channel family $W \in \mathcal{F}(\varepsilon)$ and the state process has marginal
$P_Z$, the channel satisfies the uniform per-key TV constraint
$\forall z, d_{\mathrm{TV}}(W(z), Q) \le \varepsilon$ and every rate $0 \le R < I(P_Z, W)$ is
achievable with vanishing average block error probability. -/
theorem isAchievableAvgRate_of_lt_channelMutualInfo_of_mem_tvFeasibleChannels
    (P_Z : PMF Z) {Q : PMF X} {ε : ℝ} {W : DiscreteChannel Z X}
    (hW : W ∈ tvFeasibleChannels Z Q ε) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < channelMutualInfo P_Z W) :
    (∀ z : Z, pmfTVDist (W z) Q ≤ ε) ∧ IsAchievableAvgRate W R :=
  ⟨mem_tvFeasibleChannels_iff.mp hW, isAchievableAvgRate_of_lt_channelMutualInfo P_Z hR0 hR⟩

/-- **Theorem 3 & Remark 1: Achievability of any rate
$0 \le R < C(\varepsilon)$** (`sections/appendix_theory.tex`, lines 481–488 and 514–536): for any
state marginal $P_Z : \mathrm{PMF}\,Z$, base distribution $Q : \mathrm{PMF}\,X$, distortion budget
$\varepsilon \ge 0$, and rate $0 \le R < C(\varepsilon)$, there exists a feasible per-key TV channel
family $W \in \mathcal{F}(\varepsilon)$ with $R < I(P_Z, W)$ on which $R$ is achievable under both
maximum and average block error. -/
theorem exists_mem_tvFeasibleChannels_isAchievableMaxRate_of_lt_tvConstrainedCapacity
    (P_Z : PMF Z) (Q : PMF X) {ε R : ℝ} (hε : 0 ≤ ε) (hR0 : 0 ≤ R)
    (hR : R < tvConstrainedCapacity P_Z Q ε) :
    ∃ W ∈ tvFeasibleChannels Z Q ε,
      R < channelMutualInfo P_Z W ∧ IsAchievableMaxRate W R ∧ IsAchievableAvgRate W R := by
  obtain ⟨W, hW, hW_eq⟩ :=
    exists_mem_tvFeasibleChannels_channelMutualInfo_eq_tvConstrainedCapacity P_Z Q hε
  have hRW : R < channelMutualInfo P_Z W := hR.trans_eq hW_eq.symm
  exact ⟨W, hW, hRW,
    isAchievableMaxRate_of_lt_channelMutualInfo P_Z hR0 hRW,
    isAchievableAvgRate_of_lt_channelMutualInfo P_Z hR0 hRW⟩

/-- **Universal constrained capacity achievability (`\label{thm:tv-achievability}`, Remark 1)**:
for any base distribution $Q : \mathrm{PMF}\,X$, distortion
budget $\varepsilon \ge 0$, and rate $0 \le R < \widetilde{C}(\varepsilon)$, there exist a feasible
per-key TV channel family $W \in \mathcal{F}(\varepsilon)$ and an input state distribution
$P_Z : \mathrm{PMF}\,Z$ such that $R < I(P_Z, W)$ and $R$ is achievable on $W$ under both maximum
and average block error. -/
theorem exists_mem_tvFeasibleChannels_isAchievableMaxRate_of_lt_universalTvConstrainedCapacity
    (Q : PMF X) {ε R : ℝ} (hε : 0 ≤ ε) (hR0 : 0 ≤ R)
    (hR : R < universalTvConstrainedCapacity Z Q ε) :
    ∃ W ∈ tvFeasibleChannels Z Q ε, ∃ P_Z : PMF Z,
      R < channelMutualInfo P_Z W ∧ IsAchievableMaxRate W R ∧ IsAchievableAvgRate W R := by
  obtain ⟨W, hW, P_Z, hW_eq⟩ :=
    exists_mem_tvFeasibleChannels_channelMutualInfo_eq_universalTvConstrainedCapacity (Z := Z) Q hε
  have hRW : R < channelMutualInfo P_Z W := hR.trans_eq hW_eq.symm
  exact ⟨W, hW, P_Z, hRW,
    isAchievableMaxRate_of_lt_channelMutualInfo P_Z hR0 hRW,
    isAchievableAvgRate_of_lt_channelMutualInfo P_Z hR0 hRW⟩

end AchievabilityTheorem

end Papers.arxiv_2610_05712

end
