module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doudou Zhou, Yiran Zhang, Dian Jin, Yingye
   Zheng, Lu Tian, Tianxi Cai, "Cost-optimal Sequential Testing via Doubly Robust Q-learning",
   arXiv:2604.11165 (v1), https://arxiv.org/abs/2604.11165. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11165.Identification
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Continuation Value Approximation and Stage-Wise Conditional Bias Bounds

Formalizes convergence in probability $o_{\mathbb{P}}(\cdot)$, $L_2(P)$ contraction of
conditional expectation, the generic pseudo-outcome (`eq:po-generic`), the feasible second-stage
continuation value $\widetilde{Q}_j$ (`eq:Qtilde`), Proposition 3 (`prop:upq-error`), the feasible
first-stage doubly robust pseudo-outcome (`eq:phi_upq_j0`), and the $L_2(P)$ conditional bias
bounds for stages 1 and 2 from Sections 2.3 and 3.1 of Doudou Zhou, Yiran Zhang, Dian Jin, Yingye
Zheng, Lu Tian, and Tianxi Cai, *Cost-optimal Sequential Testing via Doubly Robust Q-learning*,
`arXiv:2604.11165v1`.

## Main declarations

- `Papers.«arxiv-2604.11165».IsLittleOProb`: convergence in probability $X_n = o_{\mathbb{P}}(a_n)$.
- `Papers.«arxiv-2604.11165».genericPseudoOutcome`: generic doubly robust pseudo-outcome
  $\Phi(\Delta, w) = \Delta + w [T - \Delta]$ (`eq:po-generic`).
- `Papers.«arxiv-2604.11165».SequentialTestingModel.estimatedContinuation`: feasible second-stage
  continuation value $\widetilde{Q}_j$ (`eq:Qtilde`).
- `Papers.«arxiv-2604.11165».SequentialTestingModel.approx_error_continuation_value`: Proposition 3
  (`prop:upq-error`), $\|\widetilde{Q}_j - \widetilde{Q}_j^*\|_{L_2(P)} \le
  \|\widehat{\Delta}_{\mathrm{DR}, j^c \mid j} - \Delta^*_{j^c \mid j}\|_{L_2(P)}$.
- `Papers.«arxiv-2604.11165».SequentialTestingModel.feasiblePseudoOutcomeStage1`: feasible
  first-stage doubly robust pseudo-outcome (`eq:phi_upq_j0`).
- `Papers.«arxiv-2604.11165».SequentialTestingModel.l2Norm_condBias_stage2_le` and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.l2Norm_condBias_stage1_le`: $L_2(P)$
  conditional bias bounds for stage 2 and stage 1.

## Source correspondence

- Equation (`eq:po-generic`): `genericPseudoOutcome`.
- Equation (`eq:Qtilde`, lines 452–461): `SequentialTestingModel.estimatedContinuation`,
  `SequentialTestingModel.estimatedContinuation_eq_errStage_add_ind`,
  `SequentialTestingModel.estimatedContinuation_eq_errStage_add_min`.
- Equation (`eq:phi_upq_j0`, lines 467–473):
  `SequentialTestingModel.feasiblePseudoOutcomeStage1`.
- Proposition 3 (`prop:upq-error`, lines 623–629):
  `SequentialTestingModel.approx_error_continuation_value`.
-/

namespace Papers.arxiv_2604_11165

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

/-! ### 1. Convergence in Probability $o_{\mathbb{P}}(\cdot)$ and $L_2(P)$ Contraction -/

/-- Convergence in probability $X_n = o_{\mathbb{P}}(a_n)$: for every $\delta > 0$ and
$\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that
$\mathbb{P}(|X_n| > \delta a_n) \le \varepsilon$ for all $n \ge N$. -/
def IsLittleOProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X a : ℕ → Ω → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    μ {ω | δ * a n ω < |X n ω|} ≤ ENNReal.ofReal ε

namespace IsLittleOProb

theorem zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a : ℕ → Ω → ℝ} (ha : ∀ n ω, 0 ≤ a n ω) :
    IsLittleOProb μ (fun _ _ ↦ 0) a := by
  intro δ hδ ε _
  refine ⟨0, fun n _ ↦ ?_⟩
  have hemp : {ω | δ * a n ω < (0 : ℝ)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact mul_nonneg hδ.le (ha n ω)
  simp only [abs_zero, hemp, measure_empty, zero_le]

theorem add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y a : ℕ → Ω → ℝ} (ha : ∀ n ω, 0 ≤ a n ω)
    (hX : IsLittleOProb μ X a) (hY : IsLittleOProb μ Y a) :
    IsLittleOProb μ (fun n ω ↦ X n ω + Y n ω) a := by
  intro δ hδ ε hε
  rcases hX (δ / 2) (half_pos hδ) (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases hY (δ / 2) (half_pos hδ) (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hsub : {ω | δ * a n ω < |X n ω + Y n ω|} ⊆
      {ω | (δ / 2) * a n ω < |X n ω|} ∪ {ω | (δ / 2) * a n ω < |Y n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have habs : |X n ω + Y n ω| ≤ |X n ω| + |Y n ω| := abs_add_le _ _
    have _ := ha n ω
    linarith [hnot.1, hnot.2]
  calc μ {ω | δ * a n ω < |X n ω + Y n ω|}
      ≤ μ ({ω | (δ / 2) * a n ω < |X n ω|} ∪ {ω | (δ / 2) * a n ω < |Y n ω|}) :=
        measure_mono hsub
    _ ≤ μ {ω | (δ / 2) * a n ω < |X n ω|} + μ {ω | (δ / 2) * a n ω < |Y n ω|} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add (hN₁ n (le_of_max_le_left hn)) (hN₂ n (le_of_max_le_right hn))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y a : ℕ → Ω → ℝ} (hX_nonneg : ∀ n ω, 0 ≤ X n ω) (hle : ∀ n ω, X n ω ≤ Y n ω)
    (hY : IsLittleOProb μ Y a) :
    IsLittleOProb μ X a := by
  intro δ hδ ε hε
  rcases hY δ hδ ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ (measure_mono fun ω hω ↦ ?_).trans (hN n hn)⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (hX_nonneg n ω)] at hω
  exact hω.trans_le ((hle n ω).trans (le_abs_self _))

end IsLittleOProb

private theorem eLpNorm_two_toReal_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ)
    (hle : ∀ᵐ ω ∂μ, |f ω| ≤ |g ω|) :
    (eLpNorm f 2 μ).toReal ≤ (eLpNorm g 2 μ).toReal := by
  refine ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf ?_)
  filter_upwards [hle] with ω hω
  simpa only [Real.norm_eq_abs] using hω

private theorem eLpNorm_two_toReal_add_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (fun ω ↦ f ω + g ω) 2 μ).toReal ≤
      (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have htri : eLpNorm (f + g) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ :=
    eLpNorm_add_le (by norm_num)
  have htop : eLpNorm f 2 μ + eLpNorm g 2 μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩
  exact (ENNReal.toReal_mono htop htri).trans_eq
    (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private theorem eLpNorm_two_toReal_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (c : ℝ) (f : Ω → ℝ) :
    (eLpNorm (fun ω ↦ c * f ω) 2 μ).toReal = |c| * (eLpNorm f 2 μ).toReal := by
  have h1 : (fun ω ↦ c * f ω) = c • f := rfl
  rw [h1, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]

/-- $L_2(P)$ contraction of conditional expectation: $\|\mathbb{E}[g \mid \mathcal{G}]\|_{L_2(P)}
\le \|g\|_{L_2(P)}$ for every $g \in L_2(P)$. -/
private theorem eLpNorm_two_condExp_le {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (g : Ω → ℝ) (hg : MemLp g 2 μ) :
    (eLpNorm (μ[g | mG]) 2 μ).toReal ≤ (eLpNorm g 2 μ).toReal :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_condExp_le_eLpNorm g (by norm_num))

/-! ### 2. Generic Pseudo-Outcome, Feasible Continuation Value, and Proposition 3 -/

/-- Generic doubly robust pseudo-outcome $\Phi(\Delta, w) = \Delta + w [T - \Delta]$
(Eq. `eq:po-generic`, line 348). -/
def genericPseudoOutcome {Ω : Type*} (Δ w T : Ω → ℝ) (ω : Ω) : ℝ :=
  Δ ω + w ω * (T ω - Δ ω)

@[simp] theorem genericPseudoOutcome_apply {Ω : Type*} (Δ w T : Ω → ℝ) (ω : Ω) :
    genericPseudoOutcome Δ w T ω = Δ ω + w ω * (T ω - Δ ω) := rfl

namespace SequentialTestingModel

variable {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
  [MeasurableSpace E₁] [MeasurableSpace E₂] (M : SequentialTestingModel Ω E₀ E₁ E₂)

/-- Second-stage $L_2(P)$ contrast estimation error
$r_{n, j^c \mid j} := \|\widehat{\Delta}_{j^c \mid j} - \Delta^*_{j^c \mid j}\|_{L_2(P)}$
(Section 3.2, line 659). -/
noncomputable def stage2L2Err (j : TestId) (Δhat : Ω → ℝ) : ℝ :=
  (eLpNorm (fun ω ↦ Δhat ω - M.contrastStarStage2 j ω) 2 M.prob).toReal

theorem stage2L2Err_def (j : TestId) (Δhat : Ω → ℝ) :
    M.stage2L2Err j Δhat =
      (eLpNorm (fun ω ↦ Δhat ω - M.contrastStarStage2 j ω) 2 M.prob).toReal := rfl

/-- First-stage $L_2(P)$ contrast estimation error
$r_{n, j \mid 0} := \|\widehat{\Delta}_{j \mid 0} - \Delta^*_{j \mid 0}\|_{L_2(P)}$
(Section 3.2, line 659). -/
noncomputable def stage1L2Err (j : TestId) (Δhat : Ω → ℝ) : ℝ :=
  (eLpNorm (fun ω ↦ Δhat ω - M.contrastStarStage1 j ω) 2 M.prob).toReal

theorem stage1L2Err_def (j : TestId) (Δhat : Ω → ℝ) :
    M.stage1L2Err j Δhat =
      (eLpNorm (fun ω ↦ Δhat ω - M.contrastStarStage1 j ω) 2 M.prob).toReal := rfl

/-- Feasible estimated continuation value
$\widetilde{Q}_j = \mathcal{E}_j \cdot \mathbb{I}(\widehat{d}_j(\mathbf{X}_j) = 0) +
[\mathcal{E}_j + \widehat{\Delta}_{\mathrm{DR}, j^c \mid j}(\mathbf{X}_j)] \cdot
\mathbb{I}(\widehat{d}_j(\mathbf{X}_j) = j^c)$ (`eq:Qtilde`, lines 452–461). -/
noncomputable def estimatedContinuation (j : TestId) (Δhat : Ω → ℝ) (ω : Ω) : ℝ := by
  classical
  exact M.errStage j ω * indReal (thresholdRuleStage2 j Δhat ω = .stop) +
    (M.errStage j ω + Δhat ω) * indReal (thresholdRuleStage2 j Δhat ω = .acquire j.other)

theorem estimatedContinuation_def (j : TestId) (Δhat : Ω → ℝ) :
    M.estimatedContinuation j Δhat = fun ω ↦ by
      classical
      exact M.errStage j ω * indReal (thresholdRuleStage2 j Δhat ω = .stop) +
        (M.errStage j ω + Δhat ω) * indReal (thresholdRuleStage2 j Δhat ω = .acquire j.other) := rfl

/-- Second algebraic form of $\widetilde{Q}_j$ (`eq:Qtilde`, line 457):
$\widetilde{Q}_j = \mathcal{E}_j + \widehat{\Delta}_{\mathrm{DR}, j^c \mid j}(\mathbf{X}_j) \cdot
\mathbb{I}(\widehat{d}_j(\mathbf{X}_j) = j^c)$. -/
theorem estimatedContinuation_eq_errStage_add_ind (j : TestId) (Δhat : Ω → ℝ) (ω : Ω) :
    M.estimatedContinuation j Δhat ω =
      M.errStage j ω + Δhat ω * indReal (thresholdRuleStage2 j Δhat ω = .acquire j.other) := by
  classical
  dsimp only [estimatedContinuation]
  rcases thresholdRuleStage2_admissible j Δhat ω with h | h <;> simp [h]

/-- Minimum representation $\widetilde{Q}_j = \mathcal{E}_j +
(0 \wedge \widehat{\Delta}_{\mathrm{DR}, j^c \mid j}(\mathbf{X}_j))$. -/
theorem estimatedContinuation_eq_errStage_add_min (j : TestId) (Δhat : Ω → ℝ) (ω : Ω) :
    M.estimatedContinuation j Δhat ω = M.errStage j ω + min 0 (Δhat ω) := by
  rw [M.estimatedContinuation_eq_errStage_add_ind]
  congr 1
  by_cases hneg : Δhat ω < 0
  · have ha : thresholdRuleStage2 j Δhat ω = .acquire j.other :=
      (thresholdRuleStage2_eq_acquire_iff j Δhat ω).mpr hneg
    simp [ha, min_eq_right hneg.le]
  · have hnonneg : 0 ≤ Δhat ω := not_lt.mp hneg
    have hs : thresholdRuleStage2 j Δhat ω = .stop :=
      (thresholdRuleStage2_eq_stop_iff j Δhat ω).mpr hnonneg
    simp [hs, min_eq_left hnonneg]

/-- Pointwise contraction $|\widetilde{Q}_j(\omega) - \widetilde{Q}_j^*(\omega)| \le
|\widehat{\Delta}_{j^c \mid j}(\omega) - \Delta^*_{j^c \mid j}(\omega)|$. -/
theorem abs_estimatedContinuation_sub_oracleContinuation_le (j : TestId) (Δhat : Ω → ℝ) (ω : Ω) :
    |M.estimatedContinuation j Δhat ω - M.oracleContinuation j ω| ≤
      |Δhat ω - M.contrastStarStage2 j ω| := by
  rw [M.estimatedContinuation_eq_errStage_add_min, oracleContinuation_apply]
  have hsub : (M.errStage j ω + min 0 (Δhat ω)) -
      (M.errStage j ω + min 0 (M.contrastStarStage2 j ω)) =
      min 0 (Δhat ω) - min 0 (M.contrastStarStage2 j ω) := by ring
  rw [hsub, abs_sub_le_iff]
  constructor
  · have h1 : min 0 (Δhat ω) ≤ min 0 (M.contrastStarStage2 j ω) +
        |Δhat ω - M.contrastStarStage2 j ω| := by
      have hle : Δhat ω ≤ M.contrastStarStage2 j ω + |Δhat ω - M.contrastStarStage2 j ω| :=
        sub_le_iff_le_add'.mp (le_abs_self _)
      exact (min_le_min le_rfl hle).trans (by
        by_cases h0 : 0 ≤ M.contrastStarStage2 j ω
        · simp [min_eq_left h0, abs_nonneg]
        · push Not at h0
          rw [min_eq_right h0.le]
          by_cases h1' : 0 ≤ M.contrastStarStage2 j ω + |Δhat ω - M.contrastStarStage2 j ω|
          · rw [min_eq_left h1']; linarith [abs_nonneg (Δhat ω - M.contrastStarStage2 j ω)]
          · push Not at h1'; rw [min_eq_right h1'.le])
    exact sub_le_iff_le_add.mpr (h1.trans_eq (add_comm _ _))
  · have h2 : min 0 (M.contrastStarStage2 j ω) ≤ min 0 (Δhat ω) +
        |Δhat ω - M.contrastStarStage2 j ω| := by
      have hcomm : M.contrastStarStage2 j ω - Δhat ω ≤ |Δhat ω - M.contrastStarStage2 j ω| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have hle : M.contrastStarStage2 j ω ≤ Δhat ω + |Δhat ω - M.contrastStarStage2 j ω| :=
        sub_le_iff_le_add'.mp hcomm
      exact (min_le_min le_rfl hle).trans (by
        by_cases h0 : 0 ≤ Δhat ω
        · simp [min_eq_left h0, abs_nonneg]
        · push Not at h0
          rw [min_eq_right h0.le]
          by_cases h1' : 0 ≤ Δhat ω + |Δhat ω - M.contrastStarStage2 j ω|
          · rw [min_eq_left h1']; linarith [abs_nonneg (Δhat ω - M.contrastStarStage2 j ω)]
          · push Not at h1'; rw [min_eq_right h1'.le])
    exact sub_le_iff_le_add.mpr (h2.trans_eq (add_comm _ _))

theorem measurable_estimatedContinuation (j : TestId) (Δhat : Ω → ℝ)
    (hΔhat : Measurable[M.sigmaStage j] Δhat) :
    Measurable (M.estimatedContinuation j Δhat) := by
  have heq : M.estimatedContinuation j Δhat = fun ω ↦ M.errStage j ω + min 0 (Δhat ω) := by
    ext ω; exact M.estimatedContinuation_eq_errStage_add_min j Δhat ω
  rw [heq]
  exact (M.measurable_errStage j).add
    (measurable_const.min (hΔhat.mono (M.sigmaStage_le j) le_rfl))

theorem memLp_estimatedContinuation_sub_oracleContinuation (j : TestId) (Δhat : Ω → ℝ)
    (hΔhat : Measurable[M.sigmaStage j] Δhat)
    (hmem : MemLp (fun ω ↦ Δhat ω - M.contrastStarStage2 j ω) 2 M.prob) :
    MemLp (fun ω ↦ M.estimatedContinuation j Δhat ω - M.oracleContinuation j ω) 2 M.prob := by
  have hmeas : Measurable (fun ω ↦ M.estimatedContinuation j Δhat ω - M.oracleContinuation j ω) :=
    (M.measurable_estimatedContinuation j Δhat hΔhat).sub (M.measurable_oracleContinuation j)
  refine hmem.norm.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_eq_abs]
  exact M.abs_estimatedContinuation_sub_oracleContinuation_le j Δhat ω

/-- **Proposition 3 (Bounding the approximation error, `prop:upq-error`, lines 623–629)**:
$\|\widetilde{Q}_j - \widetilde{Q}_j^*\|_{L_2(P)} \le
\|\widehat{\Delta}_{\mathrm{DR}, j^c \mid j} - \Delta^*_{j^c \mid j}\|_{L_2(P)}$. -/
theorem approx_error_continuation_value (j : TestId) (Δhat : Ω → ℝ)
    (hΔhat : Measurable[M.sigmaStage j] Δhat)
    (hmem : MemLp (fun ω ↦ Δhat ω - M.contrastStarStage2 j ω) 2 M.prob) :
    (eLpNorm (fun ω ↦ M.estimatedContinuation j Δhat ω - M.oracleContinuation j ω)
      2 M.prob).toReal ≤ M.stage2L2Err j Δhat := by
  rw [stage2L2Err_def]
  exact eLpNorm_two_toReal_le_of_abs_le M.prob
    (M.memLp_estimatedContinuation_sub_oracleContinuation j Δhat hΔhat hmem).aestronglyMeasurable
    hmem (Eventually.of_forall (M.abs_estimatedContinuation_sub_oracleContinuation_le j Δhat))

/-- Feasible first-stage doubly robust pseudo-outcome
$\widehat{\Phi}_{j \mid 0}(\Delta, \pi, \widetilde{Q}_j) = \Delta(\mathbf{X}_0) +
w_{j \mid 0}(\mathbf{X}_0; \pi)[(\widetilde{Q}_j - \mathcal{E}_0) - \Delta(\mathbf{X}_0)]$
(`eq:phi_upq_j0`, lines 467–473). -/
noncomputable def feasiblePseudoOutcomeStage1 (j : TestId) (Δ π Qtilde : Ω → ℝ) (ω : Ω) : ℝ :=
  genericPseudoOutcome Δ (M.weightStage1 j π) (fun ω' ↦ Qtilde ω' - M.err0 ω') ω

theorem feasiblePseudoOutcomeStage1_def (j : TestId) (Δ π Qtilde : Ω → ℝ) :
    M.feasiblePseudoOutcomeStage1 j Δ π Qtilde =
      fun ω ↦ Δ ω + M.weightStage1 j π ω * ((Qtilde ω - M.err0 ω) - Δ ω) := rfl

@[simp] theorem feasiblePseudoOutcomeStage1_apply (j : TestId) (Δ π Qtilde : Ω → ℝ) (ω : Ω) :
    M.feasiblePseudoOutcomeStage1 j Δ π Qtilde ω =
      Δ ω + M.weightStage1 j π ω * ((Qtilde ω - M.err0 ω) - Δ ω) := rfl

theorem feasiblePseudoOutcomeStage1_oracleContinuation (j : TestId) (Δ π : Ω → ℝ) :
    M.feasiblePseudoOutcomeStage1 j Δ π (M.oracleContinuation j) =
      M.pseudoOutcomeStage1 j Δ π := rfl

theorem feasiblePseudoOutcomeStage1_sub_pseudoOutcomeStage1 (j : TestId)
    (Δ π Qtilde : Ω → ℝ) (ω : Ω) :
    M.feasiblePseudoOutcomeStage1 j Δ π Qtilde ω - M.pseudoOutcomeStage1 j Δ π ω =
      M.weightStage1 j π ω * (Qtilde ω - M.oracleContinuation j ω) := by
  simp only [feasiblePseudoOutcomeStage1_apply, pseudoOutcomeStage1_apply]
  ring

/-! ### 3. Conditional Bias $L_2(P)$ Bounds for Stage 2 and Stage 1 -/

/-- Second-stage conditional bias $L_2(P)$ bound from the product bias identity
(`condExp_pseudoOutcomeStage2_sub_ae_eq`) and positivity lower bound $\pi \ge c' > 0$. -/
theorem l2Norm_condBias_stage2_le [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M) (hPos : Positivity M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₁ : Measurable M.m₁)
    (hm₂ : Measurable M.m₂) (hm₁₂ : Measurable M.m₁₂)
    (j : TestId) {Δ π : Ω → ℝ} {c' r_π r_Δ : ℝ}
    (hΔ : StronglyMeasurable[M.sigmaStage j] Δ) (hΔ_int : Integrable Δ M.prob)
    (hπ : StronglyMeasurable[M.sigmaStage j] π) (hc' : 0 < c')
    (hπ_lb : ∀ᵐ ω ∂M.prob, c' ≤ π ω)
    (hmem_prod : MemLp (fun ω ↦ |π ω - M.propensityStage2 j ω| *
      |Δ ω - M.contrastStarStage2 j ω|) 2 M.prob)
    (hprod_l2 : (eLpNorm (fun ω ↦ |π ω - M.propensityStage2 j ω| *
      |Δ ω - M.contrastStarStage2 j ω|) 2 M.prob).toReal ≤ r_π * r_Δ) :
    (eLpNorm (fun ω ↦ (M.condMeasureStage1 j)[M.pseudoOutcomeStage2 j Δ π | M.sigmaStage j] ω -
      M.contrastStarStage2 j ω) 2 M.prob).toReal ≤ (1 / c') * (r_π * r_Δ) := by
  have hbias := M.condExp_pseudoOutcomeStage2_sub_ae_eq hMAR hPos hloss hm₁ hm₂ hm₁₂ j
    hΔ hΔ_int hπ hc' hπ_lb
  have hpi_bd : ∀ᵐ ω ∂M.prob, 0 ≤ M.propensityStage2 j ω ∧ M.propensityStage2 j ω ≤ 1 := by
    let ind₂ : Ω → ℝ := {ω' | M.S₂ ω' = .acquire j.other}.indicator (fun _ ↦ (1 : ℝ))
    have hind_nn : (0 : Ω → ℝ) ≤ ind₂ := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hind_bd : ∀ᵐ ω ∂M.condMeasureStage1 j, ‖ind₂ ω‖ ≤ 1 :=
      Eventually.of_forall fun ω ↦ by
        dsimp only [ind₂]
        by_cases hω : M.S₂ ω = .acquire j.other <;> simp [hω]
    have h0 : (0 : Ω → ℝ) ≤ᵐ[M.condMeasureStage1 j] M.propensityStage2 j := by
      rw [propensityStage2_def]
      exact condExp_nonneg (Eventually.of_forall hind_nn)
    have h1 : ∀ᵐ ω ∂M.condMeasureStage1 j, ‖M.propensityStage2 j ω‖ ≤ 1 := by
      rw [propensityStage2_def]
      exact ae_bdd_norm_condExp_of_ae_bdd_norm hind_bd
    have hclip_ae : (fun ω ↦ max 0 (min 1 (M.propensityStage2 j ω)))
        =ᵐ[M.condMeasureStage1 j] M.propensityStage2 j := by
      filter_upwards [h0, h1] with ω hnn hnorm
      dsimp only [Pi.zero_apply] at hnn
      have hle1 : M.propensityStage2 j ω ≤ 1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hnorm)).2
      rw [min_eq_right hle1, max_eq_right hnn]
    have hclip_sm : StronglyMeasurable[M.sigmaStage j]
        (fun ω ↦ max 0 (min 1 (M.propensityStage2 j ω))) :=
      (measurable_const.max (measurable_const.min
        (M.stronglyMeasurable_propensityStage2 j).measurable)).stronglyMeasurable
    have hstage_le : M.sigmaStage j ≤ M.sigma0 ⊔ M.futureSigma1 := by
      have hX₀ : Measurable[M.sigma0 ⊔ M.futureSigma1] M.X₀ :=
        (comap_measurable M.feat0).mono le_sup_left le_rfl
      cases j
      · have hX₁ : Measurable[M.sigma0 ⊔ M.futureSigma1] M.X₁ :=
          (measurable_fst.comp (comap_measurable (fun ω ↦ (M.X₁ ω, M.X₂ ω, M.Y ω)))).mono
            le_sup_right le_rfl
        exact (hX₀.prodMk hX₁).comap_le
      · have hX₂ : Measurable[M.sigma0 ⊔ M.futureSigma1] M.X₂ :=
          (measurable_fst.comp (measurable_snd.comp
            (comap_measurable (fun ω ↦ (M.X₁ ω, M.X₂ ω, M.Y ω))))).mono le_sup_right le_rfl
        exact (hX₀.prodMk hX₂).comap_le
    have hclip_prob := M.ae_eq_of_ae_eq_condMeasureStage1_of_stronglyMeasurable hMAR hPos
      (M.sigma0_le_sigmaStage j) hstage_le j
      hclip_sm (M.stronglyMeasurable_propensityStage2 j) hclip_ae
    filter_upwards [hclip_prob] with ω hω
    rw [← hω]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hae_le : ∀ᵐ ω ∂M.prob,
      |(M.condMeasureStage1 j)[M.pseudoOutcomeStage2 j Δ π | M.sigmaStage j] ω -
        M.contrastStarStage2 j ω| ≤
      |(1 / c') * (|π ω - M.propensityStage2 j ω| * |Δ ω - M.contrastStarStage2 j ω|)| := by
    filter_upwards [hbias, hπ_lb, hpi_bd] with ω hb hlb hpi
    rw [hb, abs_mul, abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hc'.le)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
    have hπ_pos : 0 < π ω := hc'.trans_le hlb
    have hratio : |M.propensityStage2 j ω / π ω - 1| ≤
        (1 / c') * |π ω - M.propensityStage2 j ω| := by
      have heq : M.propensityStage2 j ω / π ω - 1 =
          -(π ω - M.propensityStage2 j ω) / π ω := by
        field_simp [hπ_pos.ne']
        ring
      rw [heq, abs_div, abs_neg, abs_of_pos hπ_pos, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hc' hlb
    calc |M.propensityStage2 j ω / π ω - 1| * |M.contrastStarStage2 j ω - Δ ω|
        ≤ ((1 / c') * |π ω - M.propensityStage2 j ω|) * |Δ ω - M.contrastStarStage2 j ω| := by
          rw [abs_sub_comm (M.contrastStarStage2 j ω)]
          exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
      _ = (1 / c') * (|π ω - M.propensityStage2 j ω| * |Δ ω - M.contrastStarStage2 j ω|) := by
          ring
  have hmem_rhs : MemLp (fun ω ↦ (1 / c') *
      (|π ω - M.propensityStage2 j ω| * |Δ ω - M.contrastStarStage2 j ω|)) 2 M.prob :=
    hmem_prod.const_mul (1 / c')
  have hlhs_aesm : AEStronglyMeasurable
      (fun ω ↦ (M.condMeasureStage1 j)[M.pseudoOutcomeStage2 j Δ π | M.sigmaStage j] ω -
        M.contrastStarStage2 j ω) M.prob :=
    (((stronglyMeasurable_condExp (m := M.sigmaStage j) (m₀ := ‹MeasurableSpace Ω›)).sub
      (M.stronglyMeasurable_contrastStarStage2 j)).mono (M.sigmaStage_le j)).aestronglyMeasurable
  calc (eLpNorm (fun ω ↦ (M.condMeasureStage1 j)[M.pseudoOutcomeStage2 j Δ π | M.sigmaStage j] ω -
        M.contrastStarStage2 j ω) 2 M.prob).toReal
      ≤ (eLpNorm (fun ω ↦ (1 / c') *
          (|π ω - M.propensityStage2 j ω| * |Δ ω - M.contrastStarStage2 j ω|)) 2 M.prob).toReal :=
        eLpNorm_two_toReal_le_of_abs_le M.prob hlhs_aesm hmem_rhs hae_le
    _ = (1 / c') * (eLpNorm (fun ω ↦ |π ω - M.propensityStage2 j ω| *
          |Δ ω - M.contrastStarStage2 j ω|) 2 M.prob).toReal := by
        rw [eLpNorm_two_toReal_const_mul, abs_of_pos (one_div_pos.mpr hc')]
    _ ≤ (1 / c') * (r_π * r_Δ) :=
        mul_le_mul_of_nonneg_left hprod_l2 (one_div_nonneg.mpr hc'.le)

/-- First-stage conditional bias $L_2(P)$ bound combining the product nuisance bias
(`condExp_pseudoOutcomeStage1_sub_ae_eq`) and the continuation-value approximation error
(`approx_error_continuation_value`, Proposition 3). -/
theorem l2Norm_condBias_stage1_le [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₀ : Measurable M.m₀)
    (hm₁ : Measurable M.m₁) (hm₂ : Measurable M.m₂)
    (j : TestId) {Δ π Δhat2 : Ω → ℝ} {c' r_π r_Δ : ℝ}
    (hΔ : StronglyMeasurable[M.sigma0] Δ) (hΔ_int : Integrable Δ M.prob)
    (hπ : StronglyMeasurable[M.sigma0] π) (hc' : 0 < c')
    (hπ_lb : ∀ᵐ ω ∂M.prob, c' ≤ π ω)
    (hΔhat2 : Measurable[M.sigmaStage j] Δhat2)
    (hmem2 : MemLp (fun ω ↦ Δhat2 ω - M.contrastStarStage2 j ω) 2 M.prob)
    (hmem_prod : MemLp (fun ω ↦ |π ω - M.propensityStage0 (.acquire j) ω| *
      |Δ ω - M.contrastStarStage1 j ω|) 2 M.prob)
    (hprod_l2 : (eLpNorm (fun ω ↦ |π ω - M.propensityStage0 (.acquire j) ω| *
      |Δ ω - M.contrastStarStage1 j ω|) 2 M.prob).toReal ≤ r_π * r_Δ) :
    (eLpNorm (fun ω ↦ M.prob[M.feasiblePseudoOutcomeStage1 j Δ π
        (M.estimatedContinuation j Δhat2) | M.sigma0] ω - M.contrastStarStage1 j ω)
      2 M.prob).toReal ≤
      (1 / c') * (r_π * r_Δ + M.stage2L2Err j Δhat2) := by
  classical
  let Qtilde : Ω → ℝ := M.estimatedContinuation j Δhat2
  let dQ : Ω → ℝ := fun ω ↦ Qtilde ω - M.oracleContinuation j ω
  have hdQ_mem : MemLp dQ 2 M.prob :=
    M.memLp_estimatedContinuation_sub_oracleContinuation j Δhat2 hΔhat2 hmem2
  let S₁Event : Set Ω := M.stage1Event (.acquire j)
  have hE₁ : MeasurableSet S₁Event := M.measurableSet_stage1Event (.acquire j)
  let ind₁ : Ω → ℝ := S₁Event.indicator (fun _ ↦ (1 : ℝ))
  have hind₁_meas : Measurable ind₁ := measurable_const.indicator hE₁
  have hind₁_bd : ∀ᵐ ω ∂M.prob, ‖ind₁ ω‖ ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      simpa only [ind₁, norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hinv_bd : ∀ᵐ ω ∂M.prob, ‖(π ω)⁻¹‖ ≤ c'⁻¹ := by
    filter_upwards [hπ_lb] with ω hlb
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos (hc'.trans_le hlb)]
    exact inv_anti₀ hc' hlb
  have hw_meas : Measurable (M.weightStage1 j π) := by
    have heq : M.weightStage1 j π = fun ω ↦ ind₁ ω * (π ω)⁻¹ := by
      ext ω
      have hind : ind₁ ω = indReal (M.S₁ ω = .acquire j) := by
        change (M.stage1Event (.acquire j)).indicator (fun _ ↦ (1 : ℝ)) ω =
          indReal (M.S₁ ω = .acquire j)
        exact (indReal_eq_setIndicator {ω' | M.S₁ ω' = .acquire j} ω).symm
      simp only [weightStage1_apply, hind, div_eq_mul_inv]
    rw [heq]
    exact hind₁_meas.mul (measurable_inv.comp (hπ.measurable.mono M.sigma0_le le_rfl))
  have hw_bd : ∀ᵐ ω ∂M.prob, ‖M.weightStage1 j π ω‖ ≤ c'⁻¹ := by
    filter_upwards [hπ_lb] with ω hlb
    have hπ_pos : 0 < π ω := hc'.trans_le hlb
    rw [weightStage1_apply, Real.norm_eq_abs, abs_div, abs_of_nonneg (indReal_nonneg _),
      abs_of_pos hπ_pos, ← one_div]
    exact (div_le_div_of_nonneg_right (indReal_le_one _) hπ_pos.le).trans
      (one_div_le_one_div_of_le hc' hlb)
  have hrem_mem : MemLp (fun ω ↦ M.weightStage1 j π ω * dQ ω) 2 M.prob := by
    refine (hdQ_mem.norm.const_mul c'⁻¹).mono'
      (hw_meas.aestronglyMeasurable.mul hdQ_mem.aestronglyMeasurable) ?_
    filter_upwards [hw_bd] with ω hwb
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs _ ▸ hwb) (abs_nonneg _)
  have hrem_int : Integrable (fun ω ↦ M.weightStage1 j π ω * dQ ω) M.prob :=
    hrem_mem.integrable (by norm_num)
  have hphi_int : Integrable (M.pseudoOutcomeStage1 j Δ π) M.prob := by
    have hrew : M.pseudoOutcomeStage1 j Δ π =
        Δ + ((fun ω ↦ (π ω)⁻¹ * ind₁ ω * (M.oracleContinuation j ω - M.err0 ω)) -
          fun ω ↦ (π ω)⁻¹ * ind₁ ω * Δ ω) := by
      ext ω
      have hind : ind₁ ω = indReal (M.S₁ ω = .acquire j) := by
        change (M.stage1Event (.acquire j)).indicator (fun _ ↦ (1 : ℝ)) ω =
          indReal (M.S₁ ω = .acquire j)
        exact (indReal_eq_setIndicator {ω' | M.S₁ ω' = .acquire j} ω).symm
      simp only [Pi.add_apply, Pi.sub_apply, pseudoOutcomeStage1_apply, weightStage1_apply, hind]
      ring
    rw [hrew]
    have hT₁_int : Integrable (fun ω ↦ M.oracleContinuation j ω - M.err0 ω) M.prob :=
      (M.integrable_oracleContinuation j).sub M.integrable_err0
    have h1 : Integrable
        (fun ω ↦ (π ω)⁻¹ * ind₁ ω * (M.oracleContinuation j ω - M.err0 ω)) M.prob := by
      have heq : (fun ω ↦ (π ω)⁻¹ * ind₁ ω * (M.oracleContinuation j ω - M.err0 ω)) =
          (fun ω ↦ (π ω)⁻¹ * ind₁ ω) * fun ω ↦ M.oracleContinuation j ω - M.err0 ω := rfl
      rw [heq]
      refine hT₁_int.bdd_mul (c := c'⁻¹)
        (((measurable_inv.comp (hπ.measurable.mono M.sigma0_le le_rfl)).mul
          hind₁_meas).aestronglyMeasurable) ?_
      filter_upwards [hinv_bd, hind₁_bd] with ω hi hb
      simpa only [Pi.mul_apply, norm_mul, mul_one] using
        mul_le_mul hi hb (norm_nonneg _) (inv_nonneg.mpr hc'.le)
    have h2 : Integrable (fun ω ↦ (π ω)⁻¹ * ind₁ ω * Δ ω) M.prob := by
      have heq : (fun ω ↦ (π ω)⁻¹ * ind₁ ω * Δ ω) = (fun ω ↦ (π ω)⁻¹ * ind₁ ω) * Δ := rfl
      rw [heq]
      refine hΔ_int.bdd_mul (c := c'⁻¹)
        (((measurable_inv.comp (hπ.measurable.mono M.sigma0_le le_rfl)).mul
          hind₁_meas).aestronglyMeasurable) ?_
      filter_upwards [hinv_bd, hind₁_bd] with ω hi hb
      simpa only [Pi.mul_apply, norm_mul, mul_one] using
        mul_le_mul hi hb (norm_nonneg _) (inv_nonneg.mpr hc'.le)
    exact hΔ_int.add (h1.sub h2)
  have hdecomp : (fun ω ↦ M.prob[M.feasiblePseudoOutcomeStage1 j Δ π Qtilde | M.sigma0] ω -
      M.contrastStarStage1 j ω) =ᵐ[M.prob]
      fun ω ↦ (M.prob[M.pseudoOutcomeStage1 j Δ π | M.sigma0] ω - M.contrastStarStage1 j ω) +
        M.prob[fun ω' ↦ M.weightStage1 j π ω' * dQ ω' | M.sigma0] ω := by
    have hsplit : M.feasiblePseudoOutcomeStage1 j Δ π Qtilde =
        M.pseudoOutcomeStage1 j Δ π + fun ω ↦ M.weightStage1 j π ω * dQ ω := by
      ext ω
      simp only [Pi.add_apply, dQ]
      linarith [M.feasiblePseudoOutcomeStage1_sub_pseudoOutcomeStage1 j Δ π Qtilde ω]
    rw [hsplit]
    filter_upwards [condExp_add hphi_int hrem_int M.sigma0] with ω hω
    dsimp only [Pi.add_apply] at hω
    rw [hω]; ring
  let b₁ : Ω → ℝ := fun ω ↦
    M.prob[M.pseudoOutcomeStage1 j Δ π | M.sigma0] ω - M.contrastStarStage1 j ω
  let b₂ : Ω → ℝ := M.prob[fun ω' ↦ M.weightStage1 j π ω' * dQ ω' | M.sigma0]
  have hb₁_bias := M.condExp_pseudoOutcomeStage1_sub_ae_eq hMAR hloss hm₀ hm₁ hm₂ j
    hΔ hΔ_int hπ hc' hπ_lb
  have hpi_bd : ∀ᵐ ω ∂M.prob,
      0 ≤ M.propensityStage0 (.acquire j) ω ∧ M.propensityStage0 (.acquire j) ω ≤ 1 := by
    have h0 : (0 : Ω → ℝ) ≤ᵐ[M.prob] M.propensityStage0 (.acquire j) := by
      rw [propensityStage0_def]
      exact condExp_nonneg (Eventually.of_forall fun ω ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have h1 : ∀ᵐ ω ∂M.prob, ‖M.propensityStage0 (.acquire j) ω‖ ≤ 1 := by
      rw [propensityStage0_def]
      exact ae_bdd_norm_condExp_of_ae_bdd_norm hind₁_bd
    filter_upwards [h0, h1] with ω hnn hnorm
    exact ⟨hnn, (abs_le.mp (Real.norm_eq_abs _ ▸ hnorm)).2⟩
  have hb₁_ae : ∀ᵐ ω ∂M.prob, |b₁ ω| ≤
      |(1 / c') * (|π ω - M.propensityStage0 (.acquire j) ω| *
        |Δ ω - M.contrastStarStage1 j ω|)| := by
    filter_upwards [hb₁_bias, hπ_lb, hpi_bd] with ω hb hlb hpi
    dsimp only [b₁]
    rw [hb, abs_mul, abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hc'.le)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
    have hπ_pos : 0 < π ω := hc'.trans_le hlb
    have hratio : |M.propensityStage0 (.acquire j) ω / π ω - 1| ≤
        (1 / c') * |π ω - M.propensityStage0 (.acquire j) ω| := by
      have heq : M.propensityStage0 (.acquire j) ω / π ω - 1 =
          -(π ω - M.propensityStage0 (.acquire j) ω) / π ω := by
        field_simp [hπ_pos.ne']; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hπ_pos, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hc' hlb
    calc |M.propensityStage0 (.acquire j) ω / π ω - 1| * |M.contrastStarStage1 j ω - Δ ω|
        ≤ ((1 / c') * |π ω - M.propensityStage0 (.acquire j) ω|) *
            |Δ ω - M.contrastStarStage1 j ω| := by
          rw [abs_sub_comm (M.contrastStarStage1 j ω)]
          exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
      _ = (1 / c') * (|π ω - M.propensityStage0 (.acquire j) ω| *
            |Δ ω - M.contrastStarStage1 j ω|) := by ring
  have hmem_prod_scaled : MemLp (fun ω ↦ (1 / c') *
      (|π ω - M.propensityStage0 (.acquire j) ω| * |Δ ω - M.contrastStarStage1 j ω|))
      2 M.prob :=
    hmem_prod.const_mul (1 / c')
  have hb₁_mem : MemLp b₁ 2 M.prob :=
    hmem_prod_scaled.norm.mono'
      (((stronglyMeasurable_condExp (m := M.sigma0) (m₀ := ‹MeasurableSpace Ω›)).sub
        (M.stronglyMeasurable_contrastStarStage1 j)).mono M.sigma0_le).aestronglyMeasurable (by
          filter_upwards [hb₁_ae] with ω hω
          simp only [Real.norm_eq_abs]; exact hω)
  have hb₂_mem : MemLp b₂ 2 M.prob := hrem_mem.condExp (by norm_num)
  have hb₁_le : (eLpNorm b₁ 2 M.prob).toReal ≤ (1 / c') * (r_π * r_Δ) := by
    calc (eLpNorm b₁ 2 M.prob).toReal
        ≤ (eLpNorm (fun ω ↦ (1 / c') *
            (|π ω - M.propensityStage0 (.acquire j) ω| * |Δ ω - M.contrastStarStage1 j ω|))
            2 M.prob).toReal :=
          eLpNorm_two_toReal_le_of_abs_le M.prob hb₁_mem.aestronglyMeasurable
            hmem_prod_scaled hb₁_ae
      _ = (1 / c') * (eLpNorm (fun ω ↦ |π ω - M.propensityStage0 (.acquire j) ω| *
            |Δ ω - M.contrastStarStage1 j ω|) 2 M.prob).toReal := by
          rw [eLpNorm_two_toReal_const_mul, abs_of_pos (one_div_pos.mpr hc')]
      _ ≤ (1 / c') * (r_π * r_Δ) :=
          mul_le_mul_of_nonneg_left hprod_l2 (one_div_nonneg.mpr hc'.le)
  have hb₂_le : (eLpNorm b₂ 2 M.prob).toReal ≤ (1 / c') * M.stage2L2Err j Δhat2 := by
    calc (eLpNorm b₂ 2 M.prob).toReal
        ≤ (eLpNorm (fun ω ↦ M.weightStage1 j π ω * dQ ω) 2 M.prob).toReal :=
          eLpNorm_two_condExp_le _ hrem_mem
      _ ≤ (eLpNorm (fun ω ↦ (1 / c') * dQ ω) 2 M.prob).toReal := by
          refine eLpNorm_two_toReal_le_of_abs_le M.prob hrem_mem.aestronglyMeasurable
            (hdQ_mem.const_mul (1 / c')) ?_
          filter_upwards [hw_bd] with ω hwb
          rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hc'), one_div]
          exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs _ ▸ hwb) (abs_nonneg _)
      _ = (1 / c') * (eLpNorm dQ 2 M.prob).toReal := by
          rw [eLpNorm_two_toReal_const_mul, abs_of_pos (one_div_pos.mpr hc')]
      _ ≤ (1 / c') * M.stage2L2Err j Δhat2 :=
          mul_le_mul_of_nonneg_left
            (M.approx_error_continuation_value j Δhat2 hΔhat2 hmem2) (one_div_nonneg.mpr hc'.le)
  have hcongr : eLpNorm (fun ω ↦ M.prob[M.feasiblePseudoOutcomeStage1 j Δ π Qtilde | M.sigma0] ω -
      M.contrastStarStage1 j ω) 2 M.prob =
      eLpNorm (fun ω ↦ b₁ ω + b₂ ω) 2 M.prob :=
    eLpNorm_congr_ae hdecomp
  rw [hcongr]
  have hsum := eLpNorm_two_toReal_add_le M.prob hb₁_mem hb₂_mem
  linarith

end SequentialTestingModel

end

end Papers.arxiv_2604_11165
