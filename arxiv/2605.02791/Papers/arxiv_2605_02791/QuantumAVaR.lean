module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Thomas M. Surowiec,
   "Risk-Averse Ensemble Control for Control-Affine Systems", arXiv:2605.02791,
   https://arxiv.org/abs/2605.02791v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Probability.Distributions.Uniform
public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Probability.Distributions.Uniform.Finite
public import Papers.arxiv_2605_02791.OptimalityConditions

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Average Value-at-Risk and Quantum Two-Level Ensemble Control (Section 7)

This module formalizes:
* **Average Value-at-Risk** $\mathrm{AVaR}_\beta$ (`eq:def_AVaR`, `rem:cvar-effect`,
  `main.tex:1315-1352`) via `ProbabilityTheory.l1ExpectedShortfall`, including the Rockafellar–
  Uryasev variational formula on $L^1_\mu(\Theta, \mathbb{R})$ and empirical uniform spaces, global
  Lipschitz continuity, verification of `RiskMeasureAssumptions` (`ass:sigma_1`) for
  $\mathrm{AVaR}_\beta$, $\mathbb{E}_\mu$, and finite-ensemble $\max$, dual risk-identifier bounds
  ($0 \le \vartheta \le (1 - \beta)^{-1}$, $\mathbb{E}_\mu[\vartheta] = 1$), and exact evaluation
  on uniform two-point ensembles;
* **Section 7 Two-Level Quantum Qubit Ensemble** (`eq:qubit_sys`, `eq:def_qubit_worst`–
  `eq:def_qubit_AVaR`, `rmk:control-affine`, `main.tex:1354-1438`): real $\mathbb{R}^4$ lifted
  Schrödinger system with explicit $\mathbb{C}^2$ bridge, unit-norm conservation law along
  trajectories, verification of all standing assumptions (`FieldAssumptionsWith`,
  `SmoothFieldAssumptionsWith`, `InitialDataAssumption`, `AdmissibleIntegrandAssumptions`,
  `RiskMeasureAssumptions`, `ControlCostAssumptions`, convexity and weak closedness of the
  drift-augmented control set), and joint non-vacuity instantiation of Theorems 4.1, 5.6, 6.1, and
  6.2 on the paper's exact parameters ($N = 100$, $E = 1$, $T = 20$, $q = 2$, $p_0 = 5$,
  $p_1 = 5/2$, $\alpha = 2^{-4}$, $\beta = 0.95$).

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_02791

open Filter Function MeasureTheory Metric Set ProbabilityTheory Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-! ### Part 1: Average Value-at-Risk, Expectation, and Worst-Case Risk (`rem:cvar-effect`) -/

section AVaRRiskMeasure

/-- Average Value-at-Risk $\mathrm{AVaR}_\beta : L^1_\mu(\Theta, \mathbb{R}) \to
\overline{\mathbb{R}}$ (`eq:def_AVaR`, `main.tex:1333`), realized via
`ProbabilityTheory.l1ExpectedShortfall`. -/
def avarRiskMeasure {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (β : ℝ) (W : Lp ℝ 1 μ) :
    EReal :=
  (ProbabilityTheory.l1ExpectedShortfall μ β W : EReal)

theorem avarRiskMeasure_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (β : ℝ)
    (W : Lp ℝ 1 μ) :
    avarRiskMeasure μ β W = (ProbabilityTheory.l1ExpectedShortfall μ β W : EReal) := by
  rfl

@[simp, grind =]
theorem avarRiskMeasure_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (β : ℝ)
    (W : Lp ℝ 1 μ) :
    avarRiskMeasure μ β W = (ProbabilityTheory.l1ExpectedShortfall μ β W : EReal) := by
  rfl

/-- Risk-neutral expectation risk measure $\mathbb{E}_\mu : L^1_\mu(\Theta, \mathbb{R}) \to
\overline{\mathbb{R}}$ (`rem:cvar-effect`, `eq:def_qubit_avg`). -/
def expectationRiskMeasure {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (W : Lp ℝ 1 μ) :
    EReal :=
  ((∫ θ, W θ ∂μ : ℝ) : EReal)

theorem expectationRiskMeasure_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (W : Lp ℝ 1 μ) :
    expectationRiskMeasure μ W = ((∫ θ, W θ ∂μ : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem expectationRiskMeasure_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (W : Lp ℝ 1 μ) :
    expectationRiskMeasure μ W = ((∫ θ, W θ ∂μ : ℝ) : EReal) := by
  rfl

/-- Worst-case risk measure $\max_{\theta \in \Theta_N} W(\theta)$ on a finite nonempty uniform
ensemble `Fin (N + 1)` (`eq:def_qubit_worst`, `main.tex:1404`). -/
def maxFinRiskMeasure (N : ℕ) (W : Lp ℝ 1 (uniformOn (Set.univ : Set (Fin (N + 1))))) : EReal :=
  ((Finset.univ.sup' Finset.univ_nonempty (fun n : Fin (N + 1) ↦ W n) : ℝ) : EReal)

theorem maxFinRiskMeasure_def (N : ℕ)
    (W : Lp ℝ 1 (uniformOn (Set.univ : Set (Fin (N + 1))))) :
    maxFinRiskMeasure N W =
      ((Finset.univ.sup' Finset.univ_nonempty (fun n : Fin (N + 1) ↦ W n) : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem maxFinRiskMeasure_apply (N : ℕ)
    (W : Lp ℝ 1 (uniformOn (Set.univ : Set (Fin (N + 1))))) :
    maxFinRiskMeasure N W =
      ((Finset.univ.sup' Finset.univ_nonempty (fun n : Fin (N + 1) ↦ W n) : ℝ) : EReal) := by
  rfl

/-- On `Fin (N + 1)` with `uniformOn Set.univ`, almost-everywhere assertions hold at every
point. -/
theorem forall_of_ae_uniformOn_fin {N : ℕ} {P : Fin (N + 1) → Prop}
    (h : ∀ᵐ n ∂uniformOn (Set.univ : Set (Fin (N + 1))), P n) (n : Fin (N + 1)) : P n := by
  by_contra hn
  have hmem : {n} ⊆ {m : Fin (N + 1) | ¬ P m} := singleton_subset_iff.mpr hn
  have hzero : uniformOn (Set.univ : Set (Fin (N + 1))) {n} = 0 :=
    measure_mono_null hmem (ae_iff.mp h)
  have hpos : uniformOn (Set.univ : Set (Fin (N + 1))) {n} = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [hpos] at hzero
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (N + 1)) hzero

/-- Risk-measure regularity (`ass:sigma_1`) for finite-ensemble worst-case risk
`maxFinRiskMeasure N`. -/
theorem riskMeasureAssumptions_maxFinRiskMeasure (N : ℕ) :
    RiskMeasureAssumptions (uniformOn (Set.univ : Set (Fin (N + 1)))) (maxFinRiskMeasure N) := by
  set μ := uniformOn (Set.univ : Set (Fin (N + 1)))
  have h_sup_le (W₁ W₂ : Lp ℝ 1 μ) :
      Finset.univ.sup' Finset.univ_nonempty (fun n ↦ W₁ n) -
        Finset.univ.sup' Finset.univ_nonempty (fun n ↦ W₂ n) ≤
        ((N : ℝ) + 1) * ‖W₁ - W₂‖ := by
    obtain ⟨n₀, _, hn₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun n ↦ W₁ n)
    have h2 : W₂ n₀ ≤ Finset.univ.sup' Finset.univ_nonempty (fun n ↦ W₂ n) :=
      Finset.le_sup' (fun n ↦ W₂ n) (Finset.mem_univ n₀)
    have hsub := forall_of_ae_uniformOn_fin (Lp.coeFn_sub W₁ W₂) n₀
    have hint : |(W₁ - W₂ : Lp ℝ 1 μ) n₀| ≤ ∑ n : Fin (N + 1), |(W₁ - W₂ : Lp ℝ 1 μ) n| :=
      Finset.single_le_sum (f := fun n : Fin (N + 1) ↦ |(W₁ - W₂ : Lp ℝ 1 μ) n|)
        (fun n _ ↦ abs_nonneg _) (Finset.mem_univ n₀)
    have hnorm :
        ‖W₁ - W₂‖ = ((N : ℝ) + 1)⁻¹ * ∑ n : Fin (N + 1), |(W₁ - W₂ : Lp ℝ 1 μ) n| := by
      rw [L1.norm_eq_integral_norm, TauCeti.Probability.integral_uniformOn_univ]
      simp [Fintype.card_fin, Real.norm_eq_abs, smul_eq_mul]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [hn₀, hnorm, mul_inv_cancel_left₀ hpos.ne']
    rw [Pi.sub_apply] at hsub
    have hle_abs : W₁ n₀ - W₂ n₀ ≤ |(W₁ - W₂ : Lp ℝ 1 μ) n₀| := by
      rw [hsub]; exact le_abs_self _
    linarith [h2, hint, hle_abs]
  have hcont : Continuous fun W : Lp ℝ 1 μ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun n ↦ W n) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal ((N : ℝ) + 1))
      fun W₁ W₂ ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact abs_sub_le_iff.mpr ⟨h_sup_le W₁ W₂, by simpa only [norm_sub_rev] using h_sup_le W₂ W₁⟩
  rw [riskMeasureAssumptions_iff]
  refine ⟨fun W ↦ ?_, ⟨0, ?_⟩, fun W₁ W₂ lam hlam ↦ ?_, fun W₁ W₂ hle ↦ ?_, fun c ↦ ?_, ?_, ?_⟩
  · simp only [maxFinRiskMeasure_apply]; exact EReal.coe_ne_bot _
  · simp only [maxFinRiskMeasure_apply]; exact EReal.coe_lt_top _
  · simp only [maxFinRiskMeasure_apply]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_
    have h1 := forall_of_ae_uniformOn_fin (Lp.coeFn_add (lam • W₁) ((1 - lam) • W₂)) n
    have h2 := forall_of_ae_uniformOn_fin (Lp.coeFn_smul lam W₁) n
    have h3 := forall_of_ae_uniformOn_fin (Lp.coeFn_smul (1 - lam) W₂) n
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hs1 : W₁ n ≤ Finset.univ.sup' Finset.univ_nonempty (fun m ↦ W₁ m) :=
      Finset.le_sup' (fun m ↦ W₁ m) (Finset.mem_univ n)
    have hs2 : W₂ n ≤ Finset.univ.sup' Finset.univ_nonempty (fun m ↦ W₂ m) :=
      Finset.le_sup' (fun m ↦ W₂ m) (Finset.mem_univ n)
    nlinarith [hlam.1, sub_nonneg.mpr hlam.2]
  · simp only [maxFinRiskMeasure_apply, EReal.coe_le_coe_iff]
    exact Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦
      (forall_of_ae_uniformOn_fin hle n).trans (Finset.le_sup' (fun m ↦ W₁ m) (Finset.mem_univ n))
  · simp only [maxFinRiskMeasure_apply]; exact EReal.coe_lt_top _
  · rw [show maxFinRiskMeasure N = fun W : Lp ℝ 1 μ ↦
        ((Finset.univ.sup' Finset.univ_nonempty (fun n : Fin (N + 1) ↦ W n) : ℝ) : EReal) from
        funext (maxFinRiskMeasure_def N)]
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  · have huniv : {W : Lp ℝ 1 μ | maxFinRiskMeasure N W < ⊤} = univ := by
      ext W; simp only [mem_ofPred_eq, mem_univ, iff_true, maxFinRiskMeasure_apply]
      exact EReal.coe_lt_top _
    rw [huniv, interior_univ]
    exact univ_nonempty

/-- Rockafellar–Uryasev variational formula on $L^1_\mu(\Theta, \mathbb{R})$ (`eq:def_AVaR`,
`main.tex:1333`): $\mathrm{AVaR}_\beta(W)$ is the minimum over $t \in \mathbb{R}$ of
$t + (1 - \beta)^{-1} \mathbb{E}_\mu[\max(0, W - t)]$. -/
theorem isLeast_rockafellarUryasev_l1ExpectedShortfall {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (W : Lp ℝ 1 μ) :
    IsLeast
      (Set.range fun t : ℝ ↦ t + (1 - β)⁻¹ * ∫ θ, max (W θ - t) 0 ∂μ)
      (ProbabilityTheory.l1ExpectedShortfall μ β W) := by
  have hW : Integrable (W : Θ → ℝ) μ := L1.integrable_coeFn W
  have hmapP : IsProbabilityMeasure (μ.map (W : Θ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr ‹_›
  have hmapInt : Integrable id (μ.map (W : Θ → ℝ)) :=
    (integrable_map_measure aestronglyMeasurable_id hW.aemeasurable).mpr hW
  have hru := ProbabilityTheory.isLeast_range_rockafellarUryasevObj hmapInt hβ
  have heq : ProbabilityTheory.rockafellarUryasevObj (μ.map (W : Θ → ℝ)) β =
      fun t : ℝ ↦ t + (1 - β)⁻¹ * ∫ θ, max (W θ - t) 0 ∂μ := by
    ext t
    rw [ProbabilityTheory.rockafellarUryasevObj_apply,
      integral_map hW.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [heq] at hru
  simpa only [ProbabilityTheory.l1ExpectedShortfall_apply,
    ProbabilityTheory.rvExpectedShortfall_apply] using hru

/-- Excess-loss Rockafellar–Uryasev upper bound for any threshold $t \in \mathbb{R}$. -/
theorem l1ExpectedShortfall_le_rockafellarUryasev {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (W : Lp ℝ 1 μ) (t : ℝ) :
    ProbabilityTheory.l1ExpectedShortfall μ β W ≤
      t + (1 - β)⁻¹ * ∫ θ, max (W θ - t) 0 ∂μ :=
  (isLeast_rockafellarUryasev_l1ExpectedShortfall hβ W).2 ⟨t, rfl⟩

/-- Empirical finite-sample Rockafellar–Uryasev variational formula (`main.tex:1349`) for a
uniform sample of size $S + 1$ over `Fin (S + 1)`. -/
theorem isLeast_rockafellarUryasev_uniformOn {S : ℕ} {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (W : Lp ℝ 1 (uniformOn (Set.univ : Set (Fin (S + 1))))) :
    IsLeast
      (Set.range fun t : ℝ ↦
        t + ((1 - β) * ((S + 1 : ℕ) : ℝ))⁻¹ * ∑ s : Fin (S + 1), max (W s - t) 0)
      (ProbabilityTheory.l1ExpectedShortfall (uniformOn (Set.univ : Set (Fin (S + 1)))) β W) := by
  have heq :
      (fun t : ℝ ↦ t + (1 - β)⁻¹ * ∫ s, max (W s - t) 0 ∂uniformOn (Set.univ : Set (Fin (S + 1)))) =
        fun t : ℝ ↦
          t + ((1 - β) * ((S + 1 : ℕ) : ℝ))⁻¹ * ∑ s : Fin (S + 1), max (W s - t) 0 := by
    ext t
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin,
      smul_eq_mul, ← mul_assoc, ← mul_inv_rev, mul_comm ((S + 1 : ℕ) : ℝ) (1 - β)]
  rw [← heq]
  exact isLeast_rockafellarUryasev_l1ExpectedShortfall hβ W

/-- Exact evaluation of $\mathrm{AVaR}_{1/2}$ on a two-point uniform space: $\mathrm{AVaR}_{1/2}(W)
= \max(W_0, W_1)$ (`rem:cvar-effect`). -/
theorem l1ExpectedShortfall_uniformOn_fin2
    (W : Lp ℝ 1 (uniformOn (Set.univ : Set (Fin 2)))) :
    ProbabilityTheory.l1ExpectedShortfall (uniformOn (Set.univ : Set (Fin 2))) (1 / 2) W =
      max (W 0) (W 1) := by
  have hβ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hleast := isLeast_rockafellarUryasev_uniformOn hβ W
  have heq (t : ℝ) :
      t + ((1 - (1 / 2 : ℝ)) * ((1 + 1 : ℕ) : ℝ))⁻¹ * ∑ s : Fin 2, max (W s - t) 0 =
        t + max (W 0 - t) 0 + max (W 1 - t) 0 := by
    norm_num [Fin.sum_univ_two]; ring
  have hleast' : IsLeast (Set.range fun t : ℝ ↦ t + max (W 0 - t) 0 + max (W 1 - t) 0)
      (ProbabilityTheory.l1ExpectedShortfall (uniformOn (Set.univ : Set (Fin 2))) (1 / 2) W) := by
    rwa [show (fun t : ℝ ↦ t + ((1 - (1 / 2 : ℝ)) * ((1 + 1 : ℕ) : ℝ))⁻¹ *
        ∑ s : Fin 2, max (W s - t) 0) =
        (fun t : ℝ ↦ t + max (W 0 - t) 0 + max (W 1 - t) 0) from funext heq] at hleast
  have hmem : max (W 0) (W 1) ∈
      Set.range fun t : ℝ ↦ t + max (W 0 - t) 0 + max (W 1 - t) 0 := by
    refine ⟨max (W 0) (W 1), ?_⟩
    have h0 : W 0 - max (W 0) (W 1) ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
    have h1 : W 1 - max (W 0) (W 1) ≤ 0 := sub_nonpos.mpr (le_max_right _ _)
    dsimp only
    rw [max_eq_right h0, max_eq_right h1, add_zero, add_zero]
  have hlb : ∀ y ∈ Set.range fun t : ℝ ↦ t + max (W 0 - t) 0 + max (W 1 - t) 0,
      max (W 0) (W 1) ≤ y := by
    rintro _ ⟨t, rfl⟩
    refine max_le ?_ ?_
    · linarith [le_max_left (W 0 - t) 0, le_max_right (W 1 - t) 0]
    · linarith [le_max_right (W 0 - t) 0, le_max_left (W 1 - t) 0]
  exact hleast'.unique ⟨hmem, hlb⟩

/-- Global $(1 - \beta)^{-1}$-Lipschitz continuity of $\mathrm{AVaR}_\beta$ on
$L^1_\mu(\Theta, \mathbb{R})$. -/
theorem lipschitzWith_l1ExpectedShortfall {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    LipschitzWith (Real.toNNReal (1 - β)⁻¹) (ProbabilityTheory.l1ExpectedShortfall μ β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hstep (W₁ W₂ : Lp ℝ 1 μ) :
      ProbabilityTheory.l1ExpectedShortfall μ β W₁ -
        ProbabilityTheory.l1ExpectedShortfall μ β W₂ ≤ (1 - β)⁻¹ * ‖W₁ - W₂‖ := by
    obtain ⟨⟨t₂, ht₂⟩, _⟩ := isLeast_rockafellarUryasev_l1ExpectedShortfall hβ W₂
    have hle1 := l1ExpectedShortfall_le_rockafellarUryasev hβ W₁ t₂
    have hW₁ : Integrable (W₁ : Θ → ℝ) μ := L1.integrable_coeFn W₁
    have hW₂ : Integrable (W₂ : Θ → ℝ) μ := L1.integrable_coeFn W₂
    have hm_int (W : Lp ℝ 1 μ) (hW : Integrable (W : Θ → ℝ) μ) :
        Integrable (fun θ ↦ max (W θ - t₂) 0) μ := by
      refine (hW.norm.add (integrable_const |t₂|)).mono'
        ((Continuous.aestronglyMeasurable
          (continuous_id.sub continuous_const |>.max continuous_const)).comp_aemeasurable
          hW.aemeasurable)
        (Eventually.of_forall fun θ ↦ ?_)
      change |max (W θ - t₂) 0| ≤ ‖W θ‖ + |t₂|
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      rcases le_total (W θ - t₂) 0 with hle | hle
      · rw [max_eq_right hle]; positivity
      · rw [max_eq_left hle]
        exact (sub_le_sub (le_abs_self _) (neg_abs_le _)).trans_eq (by ring)
    have hdiff : ∫ θ, max (W₁ θ - t₂) 0 ∂μ - ∫ θ, max (W₂ θ - t₂) 0 ∂μ ≤ ‖W₁ - W₂‖ := by
      rw [← integral_sub (hm_int W₁ hW₁) (hm_int W₂ hW₂), L1.norm_eq_integral_norm]
      refine integral_mono_ae ((hm_int W₁ hW₁).sub (hm_int W₂ hW₂))
        (L1.integrable_coeFn (W₁ - W₂)).norm ?_
      filter_upwards [Lp.coeFn_sub W₁ W₂] with θ hsub
      rw [hsub, Pi.sub_apply, Real.norm_eq_abs]
      rcases le_total (W₁ θ - t₂) 0 with h1 | h1 <;>
        rcases le_total (W₂ θ - t₂) 0 with h2 | h2
      · simp [max_eq_right h1, max_eq_right h2]
      · rw [max_eq_right h1, max_eq_left h2]; linarith [abs_nonneg (W₁ θ - W₂ θ)]
      · rw [max_eq_left h1, max_eq_right h2]; linarith [le_abs_self (W₁ θ - W₂ θ)]
      · rw [max_eq_left h1, max_eq_left h2]; linarith [le_abs_self (W₁ θ - W₂ θ)]
    have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr h1β.le)
    linarith
  refine LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr h1β.le)]
  exact abs_sub_le_iff.mpr ⟨hstep W₁ W₂, by simpa only [norm_sub_rev] using hstep W₂ W₁⟩

/-- Continuity of `ProbabilityTheory.l1ExpectedShortfall` on $L^1_\mu(\Theta, \mathbb{R})$. -/
theorem continuous_l1ExpectedShortfall {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    Continuous (ProbabilityTheory.l1ExpectedShortfall μ β) :=
  (lipschitzWith_l1ExpectedShortfall hβ).continuous

/-- Risk-measure regularity (`ass:sigma_1`) for Average Value-at-Risk $\mathrm{AVaR}_\beta$
(`eq:def_AVaR`, `rem:cvar-effect`). -/
theorem riskMeasureAssumptions_avarRiskMeasure {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    RiskMeasureAssumptions μ (avarRiskMeasure μ β) := by
  have hcoh := ProbabilityTheory.isCoherentRiskMeasure_l1ExpectedShortfall (P := μ) hβ
  have hconv := hcoh.isConvexRiskMeasure.convexOn
  rw [riskMeasureAssumptions_iff]
  refine ⟨fun W ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_lt_top _⟩,
    fun W₁ W₂ lam hlam ↦ ?_, fun W₁ W₂ hle ↦ ?_, fun c ↦ EReal.coe_lt_top _,
    (continuous_coe_real_ereal.comp (continuous_l1ExpectedShortfall hβ)).lowerSemicontinuous, ?_⟩
  · simp only [avarRiskMeasure_apply]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa only [smul_eq_mul] using
      hconv.2 (mem_univ W₁) (mem_univ W₂) hlam.1 (sub_nonneg.mpr hlam.2) (add_sub_cancel lam 1)
  · simp only [avarRiskMeasure_apply, EReal.coe_le_coe_iff]
    exact hcoh.monotone ((Lp.coeFn_le W₂ W₁).mp hle)
  · have huniv : {W : Lp ℝ 1 μ | avarRiskMeasure μ β W < ⊤} = univ := by
      ext W; simp only [mem_ofPred_eq, mem_univ, iff_true, avarRiskMeasure_apply]
      exact EReal.coe_lt_top _
    rw [huniv, interior_univ]
    exact univ_nonempty

/-- Risk-measure regularity (`ass:sigma_1`) for the risk-neutral expectation $\mathbb{E}_\mu$. -/
theorem riskMeasureAssumptions_expectation {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] :
    RiskMeasureAssumptions μ (expectationRiskMeasure μ) := by
  let L : Lp ℝ 1 μ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun W ↦ ∫ θ, W θ ∂μ
        map_add' := fun W₁ W₂ ↦ (integral_congr_ae (Lp.coeFn_add W₁ W₂)).trans
          (integral_add (L1.integrable_coeFn W₁) (L1.integrable_coeFn W₂))
        map_smul' := fun c W ↦ (integral_congr_ae (Lp.coeFn_smul c W)).trans
          (integral_smul c (W : Θ → ℝ)) } 1 fun W ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact norm_integral_le_integral_norm _
  rw [riskMeasureAssumptions_iff]
  refine ⟨fun W ↦ ?_, ⟨0, ?_⟩, fun W₁ W₂ lam _ ↦ ?_, fun W₁ W₂ hle ↦ ?_, fun c ↦ ?_, ?_, ?_⟩
  · simp only [expectationRiskMeasure_apply]; exact EReal.coe_ne_bot _
  · simp only [expectationRiskMeasure_apply]; exact EReal.coe_lt_top _
  · simp only [expectationRiskMeasure_apply]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hae : ((lam • W₁ + (1 - lam) • W₂ : Lp ℝ 1 μ) : Θ → ℝ) =ᵐ[μ]
        fun θ ↦ lam * W₁ θ + (1 - lam) * W₂ θ := by
      filter_upwards [Lp.coeFn_add (lam • W₁) ((1 - lam) • W₂),
        Lp.coeFn_smul lam W₁, Lp.coeFn_smul (1 - lam) W₂] with θ h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [integral_congr_ae hae, integral_add ((L1.integrable_coeFn W₁).const_mul lam)
        ((L1.integrable_coeFn W₂).const_mul (1 - lam)), integral_const_mul, integral_const_mul]
  · simp only [expectationRiskMeasure_apply, EReal.coe_le_coe_iff]
    exact integral_mono_ae (L1.integrable_coeFn W₂) (L1.integrable_coeFn W₁) hle
  · simp only [expectationRiskMeasure_apply]; exact EReal.coe_lt_top _
  · rw [show expectationRiskMeasure μ = fun W : Lp ℝ 1 μ ↦ ((∫ θ, W θ ∂μ : ℝ) : EReal) from
        funext (expectationRiskMeasure_def μ)]
    exact (continuous_coe_real_ereal.comp L.continuous).lowerSemicontinuous
  · have huniv : {W : Lp ℝ 1 μ | expectationRiskMeasure μ W < ⊤} = univ := by
      ext W; simp only [mem_ofPred_eq, mem_univ, iff_true, expectationRiskMeasure_apply]
      exact EReal.coe_lt_top _
    rw [huniv, interior_univ]
    exact univ_nonempty

/-- **Risk-identifier subdifferential bounds (`rem:cvar-effect`, `main.tex:1341`)**: any
subgradient $\vartheta \in \partial \mathrm{AVaR}_\beta(W)$ satisfies $0 \le \vartheta(\theta) \le
(1 - \beta)^{-1}$ $\mu$-a.e. and $\mathbb{E}_\mu[\vartheta] = 1$. -/
theorem mem_riskSubdifferential_avarRiskMeasure_bounds {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    {W : Lp ℝ 1 μ} {ϑ : Lp ℝ ⊤ μ} (hϑ : ϑ ∈ riskSubdifferential μ (avarRiskMeasure μ β) W) :
    (∀ᵐ θ ∂μ, 0 ≤ ϑ θ ∧ ϑ θ ≤ (1 - β)⁻¹) ∧ ∫ θ, ϑ θ ∂μ = 1 := by
  have hsub := (mem_riskSubdifferential_iff.mp hϑ).2.2
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hϑ_int : Integrable (ϑ : Θ → ℝ) μ := (Lp.memLp ϑ).integrable le_top
  let ϑmk : Θ → ℝ := (Lp.aestronglyMeasurable ϑ).mk ϑ
  have hϑmk_m : Measurable ϑmk := (Lp.aestronglyMeasurable ϑ).stronglyMeasurable_mk.measurable
  have hϑmk_ae : (ϑ : Θ → ℝ) =ᵐ[μ] ϑmk := (Lp.aestronglyMeasurable ϑ).ae_eq_mk
  have h_pair_const (c : ℝ) : ∫ θ, ϑ θ * (constL1 μ c : Θ → ℝ) θ ∂μ = c * ∫ θ, ϑ θ ∂μ := by
    have hae : (fun θ ↦ ϑ θ * (constL1 μ c : Θ → ℝ) θ) =ᵐ[μ] fun θ ↦ ϑ θ * c :=
      (coeFn_constL1 μ c).mono fun θ hθ ↦ by dsimp only; rw [hθ, Function.const_apply]
    rw [integral_congr_ae hae, integral_mul_const, mul_comm]
  have h_shift (c : ℝ) :
      ProbabilityTheory.l1ExpectedShortfall μ β (W + constL1 μ c) =
        ProbabilityTheory.l1ExpectedShortfall μ β W + c := by
    have hae : ((W + constL1 μ c : Lp ℝ 1 μ) : Θ → ℝ) =ᵐ[μ] fun θ ↦ W θ + c := by
      filter_upwards [Lp.coeFn_add W (constL1 μ c), coeFn_constL1 μ c] with θ h1 h2
      rw [h1, Pi.add_apply, h2, Function.const_apply]
    rw [l1ExpectedShortfall_apply, l1ExpectedShortfall_apply,
      rvExpectedShortfall_congr_ae hae, rvExpectedShortfall_add_const hβ (L1.integrable_coeFn W) c]
  have h_int_one : ∫ θ, ϑ θ ∂μ = 1 := by
    have h1 := hsub (W + constL1 μ 1)
    have h2 := hsub (W + constL1 μ (-1))
    simp only [avarRiskMeasure_apply, add_sub_cancel_left] at h1 h2
    rw [h_shift 1, h_pair_const 1, one_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [h_shift (-1), h_pair_const (-1), ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    linarith
  have h_ind_mem {s : Set Θ} (hs : MeasurableSet s) :
      MemLp (s.indicator fun _ ↦ (1 : ℝ)) 1 μ :=
    MemLp.of_bound ((measurable_const.indicator hs).aestronglyMeasurable) 1
      (Eventually.of_forall fun θ ↦ by by_cases hθ : θ ∈ s <;> simp [hθ])
  have h_mono_zero {s : Set Θ} (hs : MeasurableSet s) : 0 ≤ ∫ θ in s, ϑmk θ ∂μ := by
    let H : Lp ℝ 1 μ := (h_ind_mem hs).toLp _
    have hWle : ((W - H : Lp ℝ 1 μ) : Θ → ℝ) ≤ᵐ[μ] (W : Θ → ℝ) := by
      filter_upwards [Lp.coeFn_sub W H, (h_ind_mem hs).coeFn_toLp] with θ hsub hH
      rw [hsub, Pi.sub_apply, hH]
      have h0 : 0 ≤ s.indicator (fun _ ↦ (1 : ℝ)) θ :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      linarith
    have hfin := (hsub (W - H)).trans
      ((riskMeasureAssumptions_iff.mp (riskMeasureAssumptions_avarRiskMeasure hβ)).2.2.2.1
        W (W - H) hWle)
    simp only [avarRiskMeasure_apply] at hfin
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_le_iff_nonpos_right] at hfin
    have hneg : ∫ θ, ϑ θ * ((W - H - W : Lp ℝ 1 μ) : Θ → ℝ) θ ∂μ = -∫ θ in s, ϑmk θ ∂μ := by
      rw [← integral_neg, ← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W - H) W, Lp.coeFn_sub W H, (h_ind_mem hs).coeFn_toLp,
        hϑmk_ae] with θ h1 h2 hH hmk
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, hH, hmk]
      by_cases hθ : θ ∈ s <;> simp [hθ]
    linarith
  have h_nn : ∀ᵐ θ ∂μ, 0 ≤ ϑ θ := by
    let s : Set Θ := {θ | ϑmk θ < 0}
    have hs : MeasurableSet s := measurableSet_lt hϑmk_m measurable_const
    have hnn_neg : ∀ᵐ θ ∂μ.restrict s, 0 ≤ -ϑmk θ :=
      (ae_restrict_mem hs).mono fun θ hθ ↦ neg_nonneg.mpr (le_of_lt hθ)
    have hle0 : ∫ θ in s, (-ϑmk θ) ∂μ ≤ 0 := by
      rw [integral_neg]; linarith [h_mono_zero hs]
    have hge0 : 0 ≤ ∫ θ in s, (-ϑmk θ) ∂μ :=
      setIntegral_nonneg hs fun θ hθ ↦ neg_nonneg.mpr (le_of_lt hθ)
    have h_ae0 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn_neg
      ((hϑ_int.congr hϑmk_ae).neg.integrableOn)).mp (le_antisymm hle0 hge0)
    have hsub_null : μ s = 0 := by
      have hae : ∀ᵐ θ ∂μ.restrict s, False := by
        filter_upwards [ae_restrict_mem hs, h_ae0] with θ hmem heq
        exact (show ϑmk θ < 0 from hmem).ne (neg_eq_zero.mp heq)
      rw [ae_iff] at hae; simpa using hae
    have hnonneg_mk : ∀ᵐ θ ∂μ, 0 ≤ ϑmk θ := by
      rw [ae_iff]
      have : {θ | ¬ 0 ≤ ϑmk θ} = s := by ext θ; simp [s]
      rw [this]; exact hsub_null
    filter_upwards [hnonneg_mk, hϑmk_ae] with θ h0 hmk
    rwa [hmk]
  have h_le_inv : ∀ᵐ θ ∂μ, ϑ θ ≤ (1 - β)⁻¹ := by
    let s : Set Θ := {θ | (1 - β)⁻¹ < ϑmk θ}
    have hs : MeasurableSet s := measurableSet_lt measurable_const hϑmk_m
    let H : Lp ℝ 1 μ := (h_ind_mem hs).toLp _
    have hsub_le := hsub (W + H)
    simp only [avarRiskMeasure_apply, add_sub_cancel_left] at hsub_le
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_le
    have hlip := (lipschitzWith_l1ExpectedShortfall (μ := μ) hβ).dist_le_mul (W + H) W
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
      Real.coe_toNNReal _ (inv_nonneg.mpr h1β.le)] at hlip
    have hnormH : ‖H‖ = μ.real s := by
      rw [L1.norm_eq_integral_norm]
      have haeH : (fun θ ↦ ‖H θ‖) =ᵐ[μ] s.indicator fun _ ↦ (1 : ℝ) :=
        (h_ind_mem hs).coeFn_toLp.mono fun θ hθ ↦ by
          change ‖H θ‖ = _; rw [hθ]; by_cases h : θ ∈ s <;> simp [h]
      rw [integral_congr_ae haeH, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    have hpairH : ∫ θ, ϑ θ * H θ ∂μ = ∫ θ in s, ϑmk θ ∂μ := by
      rw [← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [(h_ind_mem hs).coeFn_toLp, hϑmk_ae] with θ hH hmk
      change ϑ θ * H θ = s.indicator ϑmk θ
      rw [hH, hmk]; by_cases h : θ ∈ s <;> simp [h]
    have hdiff_le : ∫ θ in s, (ϑmk θ - (1 - β)⁻¹) ∂μ ≤ 0 := by
      rw [integral_sub (hϑ_int.congr hϑmk_ae).integrableOn integrableOn_const,
        setIntegral_const, smul_eq_mul]
      have h1 : ProbabilityTheory.l1ExpectedShortfall μ β (W + H) -
          ProbabilityTheory.l1ExpectedShortfall μ β W ≤ (1 - β)⁻¹ * μ.real s :=
        (le_abs_self _).trans (hlip.trans_eq (by rw [hnormH]))
      linarith
    have hnn_sub : ∀ᵐ θ ∂μ.restrict s, 0 ≤ ϑmk θ - (1 - β)⁻¹ :=
      (ae_restrict_mem hs).mono fun θ hθ ↦ sub_nonneg.mpr (le_of_lt hθ)
    have hint_pos : 0 ≤ ∫ θ in s, (ϑmk θ - (1 - β)⁻¹) ∂μ :=
      setIntegral_nonneg hs fun θ hθ ↦ sub_nonneg.mpr (le_of_lt hθ)
    have h_ae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae hnn_sub
      ((hϑ_int.congr hϑmk_ae).integrableOn.sub integrableOn_const)).mp
      (le_antisymm hdiff_le hint_pos)
    have hnull : μ s = 0 := by
      have hae : ∀ᵐ θ ∂μ.restrict s, False := by
        filter_upwards [ae_restrict_mem hs, h_ae_zero] with θ hmem heq
        exact (sub_pos.mpr hmem).ne' heq
      rw [ae_iff] at hae; simpa using hae
    have hle_mk : ∀ᵐ θ ∂μ, ϑmk θ ≤ (1 - β)⁻¹ := by
      rw [ae_iff]
      have : {θ | ¬ ϑmk θ ≤ (1 - β)⁻¹} = s := by ext θ; simp [s]
      rw [this]; exact hnull
    filter_upwards [hle_mk, hϑmk_ae] with θ hle hmk
    rwa [hmk]
  exact ⟨h_nn.and h_le_inv, h_int_one⟩

end AVaRRiskMeasure

/-! ### Part 2: Section 7 Two-Level Quantum Qubit Ensemble (`eq:qubit_sys`, `eq:def_qubit_AVaR`) -/

section QuantumQubitEnsemble

/-- Uniform empirical sample grid $\Theta_N = \{-1/2 + n/N : n = 0, \dots, N\}$
(`main.tex:1401`). -/
def qubitParam (N : ℕ) (n : Fin (N + 1)) : ℝ :=
  -(1 / 2 : ℝ) + (n : ℝ) / (N : ℝ)

theorem qubitParam_mem_Icc {N : ℕ} (hN : 0 < N) (n : Fin (N + 1)) :
    qubitParam N n ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hnN : (n : ℝ) ≤ N := Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.isLt)
  dsimp only [qubitParam]
  exact ⟨by have : 0 ≤ (n : ℝ) / N := div_nonneg hn0 hN0.le; linarith,
    by have : (n : ℝ) / N ≤ 1 := (div_le_one hN0).mpr hnN; linarith⟩

theorem abs_qubitParam_le {N : ℕ} (hN : 0 < N) (n : Fin (N + 1)) : |qubitParam N n| ≤ 1 / 2 :=
  abs_le.mpr (qubitParam_mem_Icc hN n)

/-- Uniform empirical probability measure $\mu_N$ over `Fin (N + 1)` (`main.tex:1401`). -/
abbrev qubitEmpiricalMeasure (N : ℕ) : Measure (Fin (N + 1)) :=
  uniformOn (Set.univ : Set (Fin (N + 1)))

/-- Real-to-complex isomorphism $\mathbb{R}^4 \simeq \mathbb{C}^2$ identifying
$(x_0, x_1, x_2, x_3)$ with $(x_0 + i x_1, x_2 + i x_3) \in \mathbb{C}^2$. -/
def qubitToComplex (x : StateVec 4) : Fin 2 → ℂ :=
  ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩]

/-- Inverse complex-to-real isomorphism $\mathbb{C}^2 \to \mathbb{R}^4$. -/
def qubitFromComplex (ψ : Fin 2 → ℂ) : StateVec 4 :=
  WithLp.toLp 2 ![(ψ 0).re, (ψ 0).im, (ψ 1).re, (ψ 1).im]

/-- Target state $\psi^{\mathrm{tar}} = (1, 0)^\top \in \mathbb{C}^2$ (`main.tex:1386`). -/
def qubitTarget : Fin 2 → ℂ := ![1, 0]

/-- Initial quantum state $\psi_0 = (0, 1)^\top \in \mathbb{C}^2$ (`eq:qubit_sys`). -/
def qubitInitComplex : Fin 2 → ℂ := ![0, 1]

/-- Free Hamiltonian $H_0^\theta = \mathrm{diag}(E + \theta, -E - \theta)$ (`main.tex:1372`). -/
def qubitH0 (E θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((E + θ : ℝ) : ℂ), 0], ![0, (-(E + θ : ℝ) : ℂ)]]

/-- Control Hamiltonian $H_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
(`main.tex:1379`). -/
def qubitH1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

@[simp]
theorem qubitToComplex_qubitFromComplex (ψ : Fin 2 → ℂ) :
    qubitToComplex (qubitFromComplex ψ) = ψ := by
  ext j; fin_cases j <;> simp [qubitToComplex, qubitFromComplex]

@[simp]
theorem qubitFromComplex_qubitToComplex (x : StateVec 4) :
    qubitFromComplex (qubitToComplex x) = x := by
  ext j; fin_cases j <;> simp [qubitToComplex, qubitFromComplex]

theorem norm_sq_qubitToComplex (x : StateVec 4) :
    ‖qubitToComplex x 0‖ ^ 2 + ‖qubitToComplex x 1‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [qubitToComplex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs, Fin.isValue]
  ring

theorem qubitTarget_inner_sq (x : StateVec 4) :
    ‖∑ j : Fin 2, starRingEnd ℂ (qubitTarget j) * qubitToComplex x j‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [Fin.sum_univ_two]
  simp [qubitTarget, qubitToComplex, Complex.sq_norm, Complex.normSq_apply]; ring

/-- Unit-frequency real skew-symmetric drift generator $x \mapsto (x_1, -x_0, -x_3, x_2)$. -/
def qubitDriftUnitCLM : StateVec 4 →L[ℝ] StateVec 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, -x 0, -x 3, x 2]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp [add_comm]
      map_smul' := fun r x ↦ by ext j; fin_cases j <;> simp }

/-- Real linear drift operator $F_0^{\theta_n}(x) = -i H_0^{\theta_n} x$ in $\mathbb{R}^4$. -/
def qubitDriftCLM (E : ℝ) (N : ℕ) (n : Fin (N + 1)) : StateVec 4 →L[ℝ] StateVec 4 :=
  (E + qubitParam N n) • qubitDriftUnitCLM

/-- Real linear control operator $F_1(x) = -i H_1 x$ in $\mathbb{R}^4$. -/
def qubitControlCLM : StateVec 4 →L[ℝ] StateVec 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 3, -x 2, x 1, -x 0]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp [add_comm]
      map_smul' := fun r x ↦ by ext j; fin_cases j <;> simp }

theorem qubitToComplex_qubitDriftCLM (E : ℝ) (N : ℕ) (n : Fin (N + 1)) (x : StateVec 4) :
    Complex.I • qubitToComplex (qubitDriftCLM E N n x) =
      (qubitH0 E (qubitParam N n)).mulVec (qubitToComplex x) := by
  ext j
  fin_cases j
  · simp [qubitToComplex, qubitDriftCLM, qubitDriftUnitCLM, qubitH0, Matrix.mulVec,
      Complex.ext_iff]
  · simp [qubitToComplex, qubitDriftCLM, qubitDriftUnitCLM, qubitH0, Matrix.mulVec,
      Complex.ext_iff]
    constructor <;> ring

theorem qubitToComplex_qubitControlCLM (x : StateVec 4) :
    Complex.I • qubitToComplex (qubitControlCLM x) = qubitH1.mulVec (qubitToComplex x) := by
  ext j
  fin_cases j <;>
    simp [qubitToComplex, qubitControlCLM, qubitH1, Matrix.mulVec, Complex.ext_iff]

theorem inner_qubitDriftCLM_self (E : ℝ) (N : ℕ) (n : Fin (N + 1)) (x : StateVec 4) :
    ⟪x, qubitDriftCLM E N n x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [qubitDriftCLM, qubitDriftUnitCLM, smul_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem inner_qubitControlCLM_self (x : StateVec 4) : ⟪x, qubitControlCLM x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [qubitControlCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, RCLike.inner_apply, conj_trivial, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem norm_qubitDriftCLM_apply (E : ℝ) (N : ℕ) (n : Fin (N + 1)) (x : StateVec 4) :
    ‖qubitDriftCLM E N n x‖ = |E + qubitParam N n| * ‖x‖ := by
  have hsq : ‖qubitDriftCLM E N n x‖ ^ 2 = (|E + qubitParam N n| * ‖x‖) ^ 2 := by
    rw [mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [qubitDriftCLM, qubitDriftUnitCLM, smul_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change ((E + qubitParam N n) * x 1) ^ 2 + ((E + qubitParam N n) * -x 0) ^ 2 +
        ((E + qubitParam N n) * -x 3) ^ 2 + ((E + qubitParam N n) * x 2) ^ 2 =
        (E + qubitParam N n) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hsq

theorem norm_qubitControlCLM_apply (x : StateVec 4) : ‖qubitControlCLM x‖ = ‖x‖ := by
  have hsq : ‖qubitControlCLM x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [qubitControlCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    change x 3 ^ 2 + (-x 2) ^ 2 + x 1 ^ 2 + (-x 0) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Drift-augmented ensemble vector field $\bar{F} = (F_0, F_1)$ for the two-level quantum qubit
system (`eq:qubit_sys`, `rmk:control-affine`). -/
def qubitFields (E : ℝ) (N : ℕ) : Fin 2 → StateVec 4 → Fin (N + 1) → StateVec 4 :=
  driftAugmentedField (fun x n ↦ qubitDriftCLM E N n x) (fun _ x _ ↦ qubitControlCLM x)

/-- Real $\mathbb{R}^4$ initial state $x_0 = (0, 0, 1, 0)$ corresponding to $\psi_0 = (0, 1)^\top$
(`eq:qubit_sys`). -/
def qubitInit : StateVec 4 :=
  qubitFromComplex qubitInitComplex

theorem qubitInit_norm_sq : ‖qubitInit‖ ^ 2 = 1 := by
  rw [← norm_sq_qubitToComplex, qubitInit, qubitToComplex_qubitFromComplex]
  simp [qubitInitComplex]

/-- Projection $x \mapsto (x_2, x_3)$ onto the non-target complex component $\psi_1$. -/
def qubitTailProj : StateVec 4 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 2, x 3]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun r x ↦ by ext j; fin_cases j <;> simp }

theorem norm_qubitTailProj_apply_le (x : StateVec 4) : ‖qubitTailProj x‖ ≤ ‖x‖ := by
  have hsq : ‖qubitTailProj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [qubitTailProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

theorem norm_qubitTailProj_le_one : ‖qubitTailProj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    (norm_qubitTailProj_apply_le x).trans_eq (one_mul _).symm

/-- Quadratic tracking integrand $a(t, x, \theta) = x_2^2 + x_3^2$
(`= 1 - |⟨\psi^{\mathrm{tar}} \mid \psi⟩|^2` along unit-norm trajectories). -/
def qubitCostIntegrand {N : ℕ} (_ : ℝ) (x : StateVec 4) (_ : Fin (N + 1)) : ℝ :=
  x 2 ^ 2 + x 3 ^ 2

theorem qubitCostIntegrand_eq_norm_sq {N : ℕ} (t : ℝ) (x : StateVec 4) (n : Fin (N + 1)) :
    qubitCostIntegrand t x n = ‖qubitTailProj x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [qubitCostIntegrand, qubitTailProj]

/-- Augmented quadratic control cost $f(t, \bar{v}) = \|\bar{v}\|^2$ on $\mathbb{R}^2$. -/
def qubitControlCost (_ : ℝ) (v : ControlVec 2) : ℝ := ‖v‖ ^ 2

/-- Drift-augmented admissible control set
$\bar{\mathcal{U}} = \{(1, u) : u \in L^q([0, T], \mathbb{R})\}$ (`rmk:control-affine`,
`main.tex:241`). -/
def qubitControlSet (T q : ℝ) : Set (ControlLp T 2 q) :=
  {u | ∀ᵐ t ∂timeMeasure T, u t 0 = 1}

private theorem qubitFields_zero (E : ℝ) (N : ℕ) (x : StateVec 4) (n : Fin (N + 1)) :
    qubitFields E N 0 x n = qubitDriftCLM E N n x := by
  rw [qubitFields, driftAugmentedField_zero]

private theorem qubitFields_one (E : ℝ) (N : ℕ) (x : StateVec 4) (n : Fin (N + 1)) :
    qubitFields E N 1 x n = qubitControlCLM x := by
  have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
  rw [qubitFields, h1, driftAugmentedField_succ]

private theorem qubitFields_zero_fun (E : ℝ) (N : ℕ) (n : Fin (N + 1)) :
    (fun x ↦ qubitFields E N 0 x n) = qubitDriftCLM E N n := by
  ext x j; rw [qubitFields_zero]

private theorem qubitFields_one_fun (E : ℝ) (N : ℕ) (n : Fin (N + 1)) :
    (fun x ↦ qubitFields E N 1 x n) = qubitControlCLM := by
  ext x j; rw [qubitFields_one]

private theorem goodFieldParam_qubitFields {E : ℝ} (hE : 0 < E) {N : ℕ} (hN : 0 < N)
    (n : Fin (N + 1)) : GoodFieldParam (qubitFields E N) (E + 1) 1 n := by
  rw [goodFieldParam_iff]
  refine ⟨fun i x₁ x₂ ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · change ‖qubitFields E N 0 x₁ n - qubitFields E N 0 x₂ n‖ ≤ (E + 1) * ‖x₁ - x₂‖
      rw [qubitFields_zero, qubitFields_zero, ← map_sub, norm_qubitDriftCLM_apply]
      have hbnd : |E + qubitParam N n| ≤ E + 1 :=
        (abs_add_le E _).trans (by rw [abs_of_pos hE]; linarith [abs_qubitParam_le hN n])
      exact mul_le_mul_of_nonneg_right hbnd (norm_nonneg _)
    · change ‖qubitFields E N 1 x₁ n - qubitFields E N 1 x₂ n‖ ≤ (E + 1) * ‖x₁ - x₂‖
      rw [qubitFields_one, qubitFields_one, ← map_sub, norm_qubitControlCLM_apply]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  · fin_cases i
    · change ‖qubitFields E N 0 0 n‖ ≤ 1
      rw [qubitFields_zero, map_zero, norm_zero]
      exact zero_le_one
    · change ‖qubitFields E N 1 0 n‖ ≤ 1
      rw [qubitFields_one, map_zero, norm_zero]
      exact zero_le_one

/-- Every trajectory of `qubitFields E N` from `qubitInit` preserves unit Euclidean norm
$\|x_u^{\theta_n}(t)\|^2 = 1$ for all $t \in [0, T]$. -/
theorem qubit_norm_sq_traj_eq_one {E T q : ℝ} (hE : 0 < E) (hT : 0 ≤ T) (hq : 1 < q)
    {N : ℕ} (hN : 0 < N) (u : ControlLp T 2 q) (n : Fin (N + 1)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n t‖ ^ 2 = 1 := by
  have hθ := goodFieldParam_qubitFields hE hN n
  have hac : AbsolutelyContinuousOnInterval
      (pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n) 0 t :=
    (absolutelyContinuousOnInterval_pointwiseTraj hT _ hθ hq u).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hae : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n)
        (pointwiseRHS (qubitFields E N) u n s
          (pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n s)) s := by
    have hder := ae_hasDerivAt_pointwiseTraj hT (fun _ ↦ qubitInit) hθ hq u
    rw [ae_restrict_iff' measurableSet_Icc] at hder
    filter_upwards [hder] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
  have hftc := hac.integral_fderiv_apply_eq_sub hae
    (contDiff_id.norm_sq (𝕜 := ℝ) (E := StateVec 4))
  simp only [id_eq] at hftc
  have hint0 : ∫ s in (0 : ℝ)..t,
      fderiv ℝ (fun x : StateVec 4 ↦ ‖x‖ ^ 2)
        (pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n s)
        (pointwiseRHS (qubitFields E N) u n s
          (pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n s)) = 0 := by
    rw [intervalIntegral.integral_congr fun s _ ↦ ?_]
    · exact intervalIntegral.integral_zero
    · rw [fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply, pointwiseRHS_apply,
        Fin.sum_univ_two, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        qubitFields_zero, qubitFields_one, inner_qubitDriftCLM_self,
        inner_qubitControlCLM_self, mul_zero, mul_zero, add_zero, smul_zero]
  rw [hint0, pointwiseTraj_zero, qubitInit_norm_sq] at hftc
  linarith

/-- Along any trajectory of `qubitFields E N` from `qubitInit`, the cost integrand agrees with
$1 - |\langle \psi^{\mathrm{tar}} \mid \psi_u^\theta(t) \rangle|^2$ (`eq:def_qubit_avg`–
`eq:def_qubit_AVaR`). -/
theorem qubitCostIntegrand_eq_one_sub_target_inner_sq {E T q : ℝ} (hE : 0 < E) (hT : 0 ≤ T)
    (hq : 1 < q) {N : ℕ} (hN : 0 < N) (u : ControlLp T 2 q) (n : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    qubitCostIntegrand t (pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n t) n =
      1 - ‖∑ j : Fin 2, starRingEnd ℂ (qubitTarget j) *
        qubitToComplex (pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n t) j‖ ^ 2 := by
  set x := pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n t
  have hnorm : ‖x‖ ^ 2 = 1 := qubit_norm_sq_traj_eq_one hE hT hq hN u n ht
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  rw [qubitTarget_inner_sq, qubitCostIntegrand]
  linarith

/-- Equivalence of the real $\mathbb{R}^4$ trajectory ODE with the complex Schrödinger equation
$i \dot\psi_u^\theta(t) = (H_0^\theta + u_1(t) H_1) \psi_u^\theta(t)$ for any
$u \in \bar{\mathcal{U}}$ (`eq:qubit_sys`). -/
theorem ae_hasDerivAt_qubitToComplex_pointwiseTraj {E T q : ℝ} (hE : 0 < E) (hT : 0 ≤ T)
    (hq : 1 < q) {N : ℕ} (hN : 0 < N) {u : ControlLp T 2 q} (hu : u ∈ qubitControlSet T q)
    (n : Fin (N + 1)) :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt
        (fun s ↦ qubitToComplex (pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n s))
        ((-Complex.I) •
          ((qubitH0 E (qubitParam N n) + (u t 1 : ℂ) • qubitH1).mulVec
            (qubitToComplex (pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n t)))) t := by
  have hθ := goodFieldParam_qubitFields hE hN n
  let Lc : StateVec 4 →L[ℝ] (Fin 2 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := qubitToComplex
        map_add' := fun x y ↦ by
          ext j; fin_cases j <;> simp [qubitToComplex, Complex.ext_iff]
        map_smul' := fun r x ↦ by
          ext j; fin_cases j <;> simp [qubitToComplex, Complex.ext_iff] }
  filter_upwards [ae_hasDerivAt_pointwiseTraj hT (fun _ ↦ qubitInit) hθ hq u, hu] with t ht hu0
  refine (Lc.hasFDerivAt.comp_hasDerivAt t ht).congr_deriv ?_
  simp only [Lc, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    pointwiseRHS_apply, Fin.sum_univ_two, Fin.isValue, qubitFields_zero, qubitFields_one, hu0,
    one_smul]
  set x := pointwiseTraj T (qubitFields E N) (fun _ ↦ qubitInit) u n t
  ext j
  fin_cases j
  · simp [qubitToComplex, qubitDriftCLM, qubitDriftUnitCLM, qubitControlCLM, qubitH0, qubitH1,
      Complex.ext_iff]
    constructor <;> ring
  · simp [qubitToComplex, qubitDriftCLM, qubitDriftUnitCLM, qubitControlCLM, qubitH0, qubitH1,
      Complex.ext_iff]
    constructor <;> ring

/-- Equivalence between the augmented running cost $\int_0^T \|\bar{u}(t)\|^2\,dt$ and $T +
\int_0^T u_1(t)^2\,dt$ (`eq:def_qubit_avg`–`eq:def_qubit_AVaR`, `rmk:control-affine`). -/
theorem runningCost_qubitControlCost_eq {T : ℝ} (hT : 0 ≤ T) {u : ControlLp T 2 2}
    (hu : u ∈ qubitControlSet T 2) :
    runningCost T 2 qubitControlCost u = T + ∫ t, (u t 1) ^ 2 ∂timeMeasure T := by
  have _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp⟩
  have hu2 : MemLp (fun t ↦ u t 1) (ENNReal.ofReal 2) (timeMeasure T) :=
    (Lp.memLp u).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) 1)
  have hu2' : MemLp (fun t ↦ u t 1) 2 (timeMeasure T) := by
    simpa [show ENNReal.ofReal 2 = 2 by norm_num] using hu2
  have hint : Integrable (fun t ↦ (u t 1) ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq hu2'.aestronglyMeasurable).mp hu2'
  have hae : (fun t ↦ qubitControlCost t (u t)) =ᵐ[timeMeasure T] fun t ↦ 1 + (u t 1) ^ 2 := by
    filter_upwards [hu] with t ht
    rw [qubitControlCost, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [ht]
  rw [runningCost_apply, integral_congr_ae hae, integral_add (integrable_const (1 : ℝ)) hint,
    integral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply .univ,
    univ_inter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT]

/-- **Standing vector-field assumptions (`ass:fields`, `ass:fields_C1`) for `qubitFields`**. -/
theorem fieldAssumptions_and_smooth_qubitFields {E : ℝ} (hE : 0 < E) {N : ℕ} (hN : 0 < N) :
    FieldAssumptionsWith (qubitFields E N) (qubitEmpiricalMeasure N) (E + 1) 1 ∧
    SmoothFieldAssumptionsWith (qubitFields E N) (qubitEmpiricalMeasure N) 1 := by
  have hm_coeff : Measurable (fun n : Fin (N + 1) ↦ E + qubitParam N n) :=
    continuous_of_discreteTopology.measurable
  refine ⟨?_, ?_⟩
  · rw [fieldAssumptionsWith_iff]
    refine ⟨by linarith, zero_lt_one, fun i ↦ ?_,
      Eventually.of_forall fun n i x₁ x₂ ↦
        (goodFieldParam_iff.mp (goodFieldParam_qubitFields hE hN n)).1 i x₁ x₂,
      Eventually.of_forall fun n i ↦
        (goodFieldParam_iff.mp (goodFieldParam_qubitFields hE hN n)).2 i⟩
    fin_cases i
    · have heq : Function.uncurry (qubitFields E N 0) =
          fun p : StateVec 4 × Fin (N + 1) ↦ (E + qubitParam N p.2) • qubitDriftUnitCLM p.1 := by
        ext ⟨x, n⟩ j; rw [Function.uncurry_apply_pair, qubitFields_zero]; rfl
      change Measurable (Function.uncurry (qubitFields E N 0))
      rw [heq]
      exact (hm_coeff.comp measurable_snd).smul
        (qubitDriftUnitCLM.continuous.measurable.comp measurable_fst)
    · have heq : Function.uncurry (qubitFields E N 1) =
          fun p : StateVec 4 × Fin (N + 1) ↦ qubitControlCLM p.1 := by
        ext ⟨x, n⟩ j; rw [Function.uncurry_apply_pair, qubitFields_one]
      change Measurable (Function.uncurry (qubitFields E N 1))
      rw [heq]
      exact qubitControlCLM.continuous.measurable.comp measurable_fst
  · rw [smoothFieldAssumptionsWith_iff]
    refine ⟨zero_lt_one, fun i n ↦ ?_, fun i ↦ ?_, Eventually.of_forall fun n i x₁ x₂ ↦ ?_⟩
    · fin_cases i
      · change ContDiff ℝ 1 (fun x ↦ qubitFields E N 0 x n)
        rw [qubitFields_zero_fun]
        exact (qubitDriftCLM E N n).contDiff
      · change ContDiff ℝ 1 (fun x ↦ qubitFields E N 1 x n)
        rw [qubitFields_one_fun]
        exact qubitControlCLM.contDiff
    · fin_cases i
      · change Measurable (fun p : StateVec 4 × Fin (N + 1) ↦
          fderiv ℝ (fun x ↦ qubitFields E N 0 x p.2) p.1)
        have heq : (fun p : StateVec 4 × Fin (N + 1) ↦
            fderiv ℝ (fun x ↦ qubitFields E N 0 x p.2) p.1) =
            fun p : StateVec 4 × Fin (N + 1) ↦ (E + qubitParam N p.2) • qubitDriftUnitCLM := by
          ext ⟨x, n⟩ y j
          rw [qubitFields_zero_fun, ContinuousLinearMap.fderiv]
          rfl
        rw [heq]
        exact (hm_coeff.comp measurable_snd).smul measurable_const
      · change Measurable (fun p : StateVec 4 × Fin (N + 1) ↦
          fderiv ℝ (fun x ↦ qubitFields E N 1 x p.2) p.1)
        have heq : (fun p : StateVec 4 × Fin (N + 1) ↦
            fderiv ℝ (fun x ↦ qubitFields E N 1 x p.2) p.1) = fun _ ↦ qubitControlCLM := by
          ext ⟨x, n⟩ y j
          rw [qubitFields_one_fun, ContinuousLinearMap.fderiv]
        rw [heq]
        exact measurable_const
    · fin_cases i
      · change ‖fderiv ℝ (fun x ↦ qubitFields E N 0 x n) x₁ -
            fderiv ℝ (fun x ↦ qubitFields E N 0 x n) x₂‖ ≤ 1 * ‖x₁ - x₂‖
        rw [qubitFields_zero_fun, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, sub_self,
          norm_zero]
        exact mul_nonneg zero_le_one (norm_nonneg _)
      · change ‖fderiv ℝ (fun x ↦ qubitFields E N 1 x n) x₁ -
            fderiv ℝ (fun x ↦ qubitFields E N 1 x n) x₂‖ ≤ 1 * ‖x₁ - x₂‖
        rw [qubitFields_one_fun, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, sub_self,
          norm_zero]
        exact mul_nonneg zero_le_one (norm_nonneg _)

/-- **Standing initial-data assumption (`ass:cauchy`) for `qubitInit`**. -/
theorem initialDataAssumption_qubitInit {p₀ : ℝ} (hp₀ : 1 < p₀) (N : ℕ) :
    InitialDataAssumption (fun _ : Fin (N + 1) ↦ qubitInit) (qubitEmpiricalMeasure N) p₀ := by
  let _ : IsProbabilityMeasure (qubitEmpiricalMeasure N) :=
    ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  rw [initialDataAssumption_iff]
  exact ⟨hp₀, memLp_const qubitInit⟩

/-- **Standing admissible-integrand assumption (`ass:risk_ingred`) for `qubitCostIntegrand`**. -/
theorem admissibleIntegrandAssumptions_qubitCostIntegrand {T p₀ p₁ : ℝ} (hp₀ : 4 < p₀)
    (hp₁ : 2 < p₁) (hp₁₂ : p₁ ≤ p₀ / 2) (N : ℕ) :
    AdmissibleIntegrandAssumptions T (qubitEmpiricalMeasure N) p₀ p₁
      (qubitCostIntegrand (N := N)) := by
  let _ : IsProbabilityMeasure (qubitEmpiricalMeasure N) :=
    ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  have hf_has (x : StateVec 4) :
      HasFDerivAt (fun z : StateVec 4 ↦ qubitCostIntegrand (N := N) 0 z 0)
        ((2 : ℝ) • (innerSL ℝ (qubitTailProj x)).comp qubitTailProj) x := by
    have hnorm := ((contDiff_id.norm_sq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).differentiable
      one_ne_zero (qubitTailProj x)).hasFDerivAt
    simp only [id_eq] at hnorm
    rw [fderiv_norm_sq_apply] at hnorm
    have hcomp := hnorm.comp x qubitTailProj.hasFDerivAt
    have hder : ((2 : ℕ) • innerSL ℝ (qubitTailProj x)).comp qubitTailProj =
        (2 : ℝ) • (innerSL ℝ (qubitTailProj x)).comp qubitTailProj := by
      ext z; simp [two_smul]
    rw [hder] at hcomp
    exact hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ qubitCostIntegrand_eq_norm_sq (N := N) 0 z 0)
  have hf_eq (t : ℝ) (n : Fin (N + 1)) (x : StateVec 4) :
      fderiv ℝ (fun z ↦ qubitCostIntegrand (N := N) t z n) x =
        (2 : ℝ) • (innerSL ℝ (qubitTailProj x)).comp qubitTailProj := by
    have hfun : (fun z ↦ qubitCostIntegrand (N := N) t z n) =
        fun z ↦ qubitCostIntegrand (N := N) 0 z 0 := rfl
    rw [hfun, (hf_has x).fderiv]
  have hcont_x : Continuous (fun x : StateVec 4 ↦ qubitCostIntegrand (N := N) 0 x 0) := by
    simp_rw [qubitCostIntegrand_eq_norm_sq]
    exact continuous_norm.comp qubitTailProj.continuous |>.pow 2
  have hcont_der : Continuous fun x : StateVec 4 ↦
      (2 : ℝ) • (innerSL ℝ (qubitTailProj x)).comp qubitTailProj := by
    have h1 : Continuous fun x : StateVec 4 ↦ innerSL ℝ (qubitTailProj x) :=
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).continuous.comp qubitTailProj.continuous
    have h2 : Continuous fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L.comp qubitTailProj :=
      (ContinuousLinearMap.compL ℝ (StateVec 4) (EuclideanSpace ℝ (Fin 2)) ℝ).continuous₂.comp
        (continuous_id.prodMk continuous_const)
    exact (h2.comp h1).const_smul (2 : ℝ)
  have hsup0 : (fun θ : Fin (N + 1) ↦
      sSup ((fun t ↦ |qubitCostIntegrand (N := N) t 0 θ|) '' Icc 0 T)) = 0 := by
    ext θ
    have himg : (fun t ↦ |qubitCostIntegrand (N := N) t 0 θ|) '' Icc 0 T ⊆ {0} := by
      rintro _ ⟨t, _, rfl⟩; simp [qubitCostIntegrand]
    by_cases hne : (Icc (0 : ℝ) T).Nonempty
    · have heq : (fun t ↦ |qubitCostIntegrand (N := N) t 0 θ|) '' Icc 0 T = {0} :=
        Subset.antisymm himg (singleton_subset_iff.mpr ⟨hne.some, hne.some_mem,
          by simp [qubitCostIntegrand]⟩)
      simp [heq]
    · rw [not_nonempty_iff_eq_empty] at hne; simp [hne]
  have hsup_der0 : (fun θ : Fin (N + 1) ↦
      sSup ((fun t ↦ ‖fderiv ℝ (fun z ↦ qubitCostIntegrand (N := N) t z θ) 0‖) '' Icc 0 T)) =
      0 := by
    ext θ
    have h0 (t : ℝ) : ‖fderiv ℝ (fun z ↦ qubitCostIntegrand (N := N) t z θ) 0‖ = 0 := by
      rw [hf_eq]; simp
    simp_rw [h0]
    by_cases hne : (Icc (0 : ℝ) T).Nonempty
    · have heq : (fun _ : ℝ ↦ (0 : ℝ)) '' Icc 0 T = {0} :=
        Subset.antisymm (image_subset_iff.mpr fun _ _ ↦ rfl)
          (singleton_subset_iff.mpr ⟨hne.some, hne.some_mem, rfl⟩)
      simp [heq]
    · rw [not_nonempty_iff_eq_empty] at hne; simp [hne]
  rw [admissibleIntegrandAssumptions_iff]
  refine ⟨hp₀, hp₁, hp₁₂, ⟨0, Eventually.of_forall fun _ _ _ x ↦ by
      dsimp only [qubitCostIntegrand]; positivity⟩,
    Eventually.of_forall fun _ ↦ hcont_x.comp continuous_snd, fun _ _ _ ↦ measurable_const,
    Eventually.of_forall fun n ↦ ⟨fun _ _ x ↦ (hf_has x).differentiableAt, ?_⟩,
    fun t _ x ↦ by simp_rw [hf_eq]; exact measurable_const,
    ⟨1, fun _ ↦ 1, zero_lt_one, Eventually.of_forall fun _ ↦ zero_le_one, memLp_const 1,
      Eventually.of_forall fun _ _ _ x y ↦ ?_⟩,
    by rw [hsup0]; exact integrable_zero _ _ _,
    ⟨1, fun _ ↦ 1, zero_lt_one, Eventually.of_forall fun _ ↦ zero_le_one, memLp_const 1,
      Eventually.of_forall fun _ t _ x y ↦ ?_⟩,
    by rw [hsup_der0]; exact MemLp.zero⟩
  · have heq : (fun p : Icc (0 : ℝ) T × StateVec 4 ↦
        fderiv ℝ (fun y ↦ qubitCostIntegrand (N := N) p.1.1 y n) p.2) =
        fun p : Icc (0 : ℝ) T × StateVec 4 ↦
          (2 : ℝ) • (innerSL ℝ (qubitTailProj p.2)).comp qubitTailProj := by
      ext ⟨t, x⟩ v; simp_rw [hf_eq]
    rw [heq]
    exact hcont_der.comp continuous_snd
  · rw [qubitCostIntegrand_eq_norm_sq, qubitCostIntegrand_eq_norm_sq]
    have hdiff : |‖qubitTailProj x‖ ^ 2 - ‖qubitTailProj y‖ ^ 2| =
        |‖qubitTailProj x‖ - ‖qubitTailProj y‖| * (‖qubitTailProj x‖ + ‖qubitTailProj y‖) := by
      have hpos : ‖qubitTailProj x‖ + ‖qubitTailProj y‖ =
          |‖qubitTailProj x‖ + ‖qubitTailProj y‖| :=
        (abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).symm
      rw [hpos, ← abs_mul]
      congr 1; ring
    have hlip_p : |‖qubitTailProj x‖ - ‖qubitTailProj y‖| ≤ ‖x - y‖ :=
      (abs_norm_sub_norm_le _ _).trans
        (by rw [← map_sub]; exact norm_qubitTailProj_apply_le (x - y))
    have hsum_xy : ‖qubitTailProj x‖ + ‖qubitTailProj y‖ ≤ ‖x‖ + ‖y‖ :=
      add_le_add (norm_qubitTailProj_apply_le x) (norm_qubitTailProj_apply_le y)
    have hrpow (z : StateVec 4) : ‖z‖ ≤ 1 * ‖z‖ ^ (p₁ - 1) + 1 := by
      rw [one_mul]
      by_cases hz : ‖z‖ ≤ 1
      · linarith [Real.rpow_nonneg (norm_nonneg z) (p₁ - 1)]
      · push Not at hz
        have hr := Real.rpow_le_rpow_of_exponent_le hz.le (by linarith : (1 : ℝ) ≤ p₁ - 1)
        rw [Real.rpow_one] at hr
        linarith
    calc |‖qubitTailProj x‖ ^ 2 - ‖qubitTailProj y‖ ^ 2|
      _ = |‖qubitTailProj x‖ - ‖qubitTailProj y‖| * (‖qubitTailProj x‖ + ‖qubitTailProj y‖) := hdiff
      _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := mul_le_mul hlip_p hsum_xy (by positivity) (norm_nonneg _)
      _ ≤ ‖x - y‖ * ((1 * ‖x‖ ^ (p₁ - 1) + 1) + (1 * ‖y‖ ^ (p₁ - 1) + 1)) := by
          gcongr <;> exact hrpow _
      _ = ((1 * ‖x‖ ^ (p₁ - 1) + 1) + (1 * ‖y‖ ^ (p₁ - 1) + 1)) * ‖x - y‖ := by ring
  · rw [hf_eq, hf_eq]
    have hsub : (2 : ℝ) • (innerSL ℝ (qubitTailProj x)).comp qubitTailProj -
        (2 : ℝ) • (innerSL ℝ (qubitTailProj y)).comp qubitTailProj =
        (2 : ℝ) • (innerSL ℝ (qubitTailProj (x - y))).comp qubitTailProj := by
      ext z; simp; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg zero_le_two]
    have hcomp : ‖(innerSL ℝ (qubitTailProj (x - y))).comp qubitTailProj‖ ≤ ‖x - y‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 : ‖innerSL ℝ (qubitTailProj (x - y))‖ ≤ ‖x - y‖ := by
        rw [innerSL_apply_norm]; exact norm_qubitTailProj_apply_le _
      calc ‖innerSL ℝ (qubitTailProj (x - y))‖ * ‖qubitTailProj‖
        _ ≤ ‖x - y‖ * 1 := mul_le_mul h1 norm_qubitTailProj_le_one (norm_nonneg _) (norm_nonneg _)
        _ = ‖x - y‖ := mul_one _
    have hnnx : 0 ≤ ‖x‖ ^ (p₁ - 2) := Real.rpow_nonneg (norm_nonneg _) _
    have hnny : 0 ≤ ‖y‖ ^ (p₁ - 2) := Real.rpow_nonneg (norm_nonneg _) _
    calc 2 * ‖(innerSL ℝ (qubitTailProj (x - y))).comp qubitTailProj‖
      _ ≤ 2 * ‖x - y‖ := by gcongr
      _ ≤ ((1 * ‖x‖ ^ (p₁ - 2) + 1) + (1 * ‖y‖ ^ (p₁ - 2) + 1)) * ‖x - y‖ := by
          nlinarith [norm_nonneg (x - y)]

/-- **Standing running-cost assumption (`ass:running_cost`) for `qubitControlCost` when $q = 2$**.
-/
theorem controlCostAssumptions_qubitControlCost (T : ℝ) :
    ControlCostAssumptions T 2 qubitControlCost := by
  have _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp⟩
  have hconv : ConvexOn ℝ univ (fun v : ControlVec 2 ↦ ‖v‖ ^ 2) := by
    refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
    rw [smul_eq_mul, smul_eq_mul]
    have hnorm := norm_add_sq_real (a • v) (b • w)
    have hid : a * ‖v‖ ^ 2 + b * ‖w‖ ^ 2 - ‖a • v + b • w‖ ^ 2 = a * b * ‖v - w‖ ^ 2 := by
      rw [hnorm, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        norm_sub_sq_real]
      have h1 : a = a * (a + b) := by rw [hab, mul_one]
      have h2 : b = b * (a + b) := by rw [hab, mul_one]
      nlinarith
    have hnn : 0 ≤ a * b * ‖v - w‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  rw [controlCostAssumptions_iff]
  refine ⟨by norm_num, fun _ ↦ aestronglyMeasurable_const,
    Eventually.of_forall fun _ ↦ ⟨continuous_norm.pow 2, hconv⟩,
    ⟨0, 1, zero_lt_one, Eventually.of_forall fun _ ↦ le_rfl, integrable_zero _ _ _,
      Eventually.of_forall fun _ v ↦ by simp [qubitControlCost]⟩,
    ⟨0, 0, Eventually.of_forall fun _ ↦ le_rfl, integrable_zero _ _ _,
      Eventually.of_forall fun _ ↦ by simp [qubitControlCost]⟩,
    ⟨1, 0, zero_lt_one, Eventually.of_forall fun _ ↦ le_rfl, integrable_zero _ _ _,
      Eventually.of_forall fun _ v ↦ by simp [qubitControlCost]⟩⟩

/-- **Properties of the drift-augmented admissible set `qubitControlSet T q`**: nonempty, convex,
and weakly closed (`rmk:control-affine`, `thm:Existence`, `thm:dfoop`). -/
theorem qubitControlSet_props (T : ℝ) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] :
    (qubitControlSet T q).Nonempty ∧ Convex ℝ (qubitControlSet T q) ∧
      IsWeaklyClosed (qubitControlSet T q) := by
  have _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp⟩
  let u₀Fun : ℝ → ControlVec 2 := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let u₀Mem : MemLp u₀Fun (ENNReal.ofReal q) (timeMeasure T) := memLp_const _
  let u₀ : ControlLp T 2 q := u₀Mem.toLp u₀Fun
  have hu₀ : u₀ ∈ qubitControlSet T q := by
    filter_upwards [u₀Mem.coeFn_toLp] with t ht
    rw [ht]
    rfl
  let c1 : Lp ℝ (ENNReal.ofReal q) (timeMeasure T) := Lp.const (ENNReal.ofReal q) (timeMeasure T) 1
  have heq : qubitControlSet T q = (controlToCoordCLM T q 0) ⁻¹' {c1} := by
    ext u
    rw [mem_preimage, mem_singleton_iff, Lp.ext_iff]
    constructor
    · intro hu
      filter_upwards [coeFn_controlToCoordCLM T q 0 u,
        Lp.coeFn_const (ENNReal.ofReal q) (timeMeasure T) (1 : ℝ), hu] with t h1 h2 h3
      rw [h1, h2, Function.const_apply, h3]
    · intro heq'
      filter_upwards [coeFn_controlToCoordCLM T q 0 u,
        Lp.coeFn_const (ENNReal.ofReal q) (timeMeasure T) (1 : ℝ), heq'] with t h1 h2 h3
      rw [← h1, h3, h2, Function.const_apply]
  have hconv : Convex ℝ (qubitControlSet T q) := by
    rw [heq]; exact (convex_singleton c1).linear_preimage (controlToCoordCLM T q 0).toLinearMap
  have hclosed : IsClosed (qubitControlSet T q) := by
    rw [heq]; exact isClosed_singleton.preimage (controlToCoordCLM T q 0).continuous
  have hwclosed : IsWeaklyClosed (qubitControlSet T q) := by
    rw [isWeaklyClosed_iff]
    have hcl := hconv.toWeakSpace_closure ℝ
    rw [hclosed.closure_eq] at hcl
    rw [hcl]
    exact isClosed_closure
  exact ⟨⟨u₀, hu₀⟩, hconv, hwclosed⟩

/-- **Joint non-vacuity instantiation of optimal control existence, Fréchet differentiability,
and primal/dual optimality conditions on the two-level quantum qubit ensemble** (`thm:Existence`,
`thm:frechet_diff`, `thm:pfoop`, `thm:dfoop`, `eq:def_qubit_AVaR`, `eq:def_qubit_avg`,
`eq:def_qubit_worst`; `N = 100`, `E = 1`, `T = 20`, `q = 2`, `p₀ = 5`, `p₁ = 5/2`, `α = 2⁻⁴`,
`β = 0.95`):
1. Optimal controls exist for $\mathrm{AVaR}_{0.95}$, $\mathbb{E}_{\mu_{100}}$, and $\max$;
2. For $\mathcal{I}_{\mathrm{AVaR}}$, $u^\star \in \bar{\mathcal{U}}$ satisfies primal and dual
   first-order optimality conditions (`thm:pfoop`, `thm:dfoop`), with unit-norm trajectories
   $\|x_{u^\star}^{\theta_n}(t)\|^2 = 1$ solving (`eq:qubit_sys`) and risk-identifier bounds
   $0 \le \vartheta^\star \le 20$, $\mathbb{E}_{\mu_{100}}[\vartheta^\star] = 1$. -/
theorem quantum_avar_joint_nonvacuity :
    let N : ℕ := 100
    let E : ℝ := 1
    let T : ℝ := 20
    let q : ℝ := 2
    let p₀ : ℝ := 5
    let p₁ : ℝ := 5 / 2
    let α : ℝ := 1 / 16
    let β : ℝ := 19 / 20
    let μ := qubitEmpiricalMeasure N
    let ν : Measure ℝ := Measure.dirac T
    let F := qubitFields E N
    let x₀ : Fin (N + 1) → StateVec 4 := fun _ ↦ qubitInit
    let a := qubitCostIntegrand (N := N)
    let R := avarRiskMeasure μ β
    let f := qubitControlCost
    let U := qubitControlSet T q
    let _ : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < q)
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < p₀)
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < p₁)
    let _ := fact_one_le_ofReal_conjugateExp (by norm_num : (1 : ℝ) < q)
    let _ := fact_one_le_ofReal_conjugateExp (by norm_num : (1 : ℝ) < p₁)
    ∃ uStar ∈ U,
      (∀ u ∈ U,
        ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ (by norm_num) F x₀ a) f α uStar ≤
          ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ (by norm_num) F x₀ a) f α u) ∧
      (∀ n : Fin (N + 1), ∀ t ∈ Icc 0 T,
        ‖pointwiseTraj T F x₀ uStar n t‖ ^ 2 = 1) ∧
      (∃ (ϑStar : Lp ℝ ⊤ μ) (ηStar : ControlDualLp T 2 q),
        ϑStar ∈ riskSubdifferential μ R
          (trackingTerm T μ ν p₀ p₁ (by norm_num) F x₀ a uStar) ∧
        (∀ n : Fin (N + 1), 0 ≤ ϑStar n ∧ ϑStar n ≤ 20) ∧
        (∫ n, ϑStar n ∂μ = 1) ∧
        ηStar ∈ runningCostSubdifferential T (by norm_num : (1 : ℝ) < q) f uStar ∧
        (-(dualLambda T q μ ν F x₀ a uStar ϑStar + α • ηStar) ∈ controlNormalCone T 2 q U uStar)) ∧
      (∃ uAvg ∈ U, ∀ u ∈ U,
        ensembleObjective T q μ (expectationRiskMeasure μ)
          (trackingTerm T μ ν p₀ p₁ (by norm_num) F x₀ a) f α uAvg ≤
        ensembleObjective T q μ (expectationRiskMeasure μ)
          (trackingTerm T μ ν p₀ p₁ (by norm_num) F x₀ a) f α u) ∧
      (∃ uWorst ∈ U, ∀ u ∈ U,
        ensembleObjective T q μ (maxFinRiskMeasure N)
          (trackingTerm T μ ν p₀ p₁ (by norm_num) F x₀ a) f α uWorst ≤
        ensembleObjective T q μ (maxFinRiskMeasure N)
          (trackingTerm T μ ν p₀ p₁ (by norm_num) F x₀ a) f α u) := by
  intro N E T q p₀ p₁ α β μ ν F x₀ a R f U hμ _ _ _ _ _
  have hT : 0 < T := by norm_num
  have hq : 1 < q := by norm_num
  have hα : 0 < α := by norm_num
  have hβ : β ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ⟨hFLC, hFsL'⟩ := fieldAssumptions_and_smooth_qubitFields (E := E) (by norm_num)
    (N := N) (by decide)
  have hF := hFLC.fieldAssumptions
  have hFs := hFsL'.smoothFieldAssumptions
  have hx₀ : InitialDataAssumption x₀ μ p₀ := initialDataAssumption_qubitInit (by norm_num) N
  have ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a :=
    admissibleIntegrandAssumptions_qubitCostIntegrand (by norm_num) (by norm_num) (by norm_num) N
  have hR : RiskMeasureAssumptions μ R := riskMeasureAssumptions_avarRiskMeasure hβ
  have hR_avg : RiskMeasureAssumptions μ (expectationRiskMeasure μ) :=
    riskMeasureAssumptions_expectation
  have hR_max : RiskMeasureAssumptions μ (maxFinRiskMeasure N) :=
    riskMeasureAssumptions_maxFinRiskMeasure N
  have hf : ControlCostAssumptions T q f := controlCostAssumptions_qubitControlCost T
  obtain ⟨hUne, hUconv, hUwclosed⟩ := qubitControlSet_props T (q := q)
  obtain ⟨uStar, huStar, hmin⟩ := exists_minimizer_ensembleObjective (ν := ν) hT hq ha.p₁_le_p₀
    hF hx₀ ha hR hf hα hUne hUwclosed
  obtain ⟨ϑStar, ηStar, hϑ, hη, _, _, hnorm, _⟩ :=
    dual_first_order_optimality (ν := ν) hT hq hα hF hFs hx₀ ha hR hf hUconv huStar hmin
  obtain ⟨hϑ_bnd, hϑ_int⟩ := mem_riskSubdifferential_avarRiskMeasure_bounds hβ hϑ
  obtain ⟨uAvg, huAvg, hmin_avg⟩ := exists_minimizer_ensembleObjective (ν := ν) hT hq ha.p₁_le_p₀
    hF hx₀ ha hR_avg hf hα hUne hUwclosed
  obtain ⟨uWorst, huWorst, hmin_worst⟩ := exists_minimizer_ensembleObjective (ν := ν) hT hq
    ha.p₁_le_p₀ hF hx₀ ha hR_max hf hα hUne hUwclosed
  refine ⟨uStar, huStar, hmin, fun n t ht ↦
      qubit_norm_sq_traj_eq_one (by norm_num) hT.le hq (by decide) uStar n ht,
    ⟨ϑStar, ηStar, hϑ, fun n ↦ ?_, hϑ_int, hη, hnorm⟩,
    ⟨uAvg, huAvg, hmin_avg⟩, ⟨uWorst, huWorst, hmin_worst⟩⟩
  have hn := forall_of_ae_uniformOn_fin hϑ_bnd n
  norm_num [β] at hn
  exact hn

end QuantumQubitEnsemble

end Papers.arxiv_2605_02791
