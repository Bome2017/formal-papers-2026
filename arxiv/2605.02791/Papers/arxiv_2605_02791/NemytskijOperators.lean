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

public import Papers.arxiv_2605_02791.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nemytskij Operators for Admissible Tracking Integrands

Continuity, local Lipschitz regularity, continuous-path invariance, and continuous Fréchet
differentiability of the fixed-time, Bochner $L^\infty$, and $C^0$ Nemytskij operators associated
with admissible tracking integrands (`arXiv:2605.02791`, Section 3, Remark 6, and
Appendix A), proved under standard Lean axioms.

## Main declarations

* `NemytskijDom`, `NemytskijCod`, `NemytskijLinSpace`, `NemytskijDerCod`
* `ae_bound_admissibleIntegrand`, `ae_bound_fderiv_admissibleIntegrand`
* `nemytskijSlice`, `nemytskijGradSlice`, `nemytskijDerSlice`, `hasFDerivAt_nemytskijSlice`
* `nemytskijA`, `nemytskijDerA`, `lipschitzOn_ball_nemytskijA`, `lipschitzOn_ball_nemytskijDerA`
* `continuousToLinfCLM`, `nemytskijACont`, `nemytskijDerACont`, `continuousToLinfCLM_nemytskijACont`
* `nemytskijFDeriv`, `hasFDerivAt_nemytskijA`, `contDiff_one_nemytskijA`
* `nemytskijFDerivCont`, `hasFDerivAt_nemytskijACont`, `contDiff_one_nemytskijACont`

## Source correspondence

* `\label{rmk:bound_a}`, `\label{eq:bound_a}`: `ae_bound_admissibleIntegrand`,
  `integrable_admissibleIntegrand_comp`, `continuous_nemytskijSlice_right`
* `\label{eq:def_nemytskij_A}`, `\label{eq:def_nemytskij_der_A}`: `nemytskijA`, `nemytskijDerA`
* `\label{rmk:cont_diff_a}`, `\label{eq:bound_der_a}`: `ae_bound_fderiv_admissibleIntegrand`,
  `memLp_stateGrad_admissibleIntegrand`, `hasFDerivAt_nemytskijSlice`
* `\label{prop:diff_nemytskij_A}`: `nemytskijFDeriv`, `hasFDerivAt_nemytskijA`,
  `contDiff_one_nemytskijA`, `hasFDerivAt_nemytskijACont`, `contDiff_one_nemytskijACont`
* `\label{rmk:restriction_Nem}`, `\label{lem:cont2cont_nemytskij_A}`: `continuousToLinfCLM`,
  `nemytskijACont`, `continuousToLinfCLM_nemytskijACont`
* `\label{lem:lipschitz_nemytskij_A}`, `\label{lem:lipschitz_nemytskij_der_A}`:
  `lipschitzOn_ball_nemytskijA`, `lipschitzOn_ball_nemytskijDerA`
-/

public section
noncomputable section
namespace Papers.arxiv_2605_02791

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-! ### Canonical Function-Space Abbreviations -/

/-- Bochner domain $L^\infty([0, T], L^{p_1}_\mu(\Theta, \mathbb{R}^n))$ of $A$
(`\label{eq:def_nemytskij_A}`). -/
abbrev NemytskijDom (T : ℝ) (Θ : Type*) [MeasurableSpace Θ] (μ : Measure Θ) (n : ℕ) (p₁ : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p₁)] : Type _ :=
  Lp (EnsembleLp Θ μ n p₁) ⊤ (timeMeasure T)

/-- Bochner codomain $L^\infty([0, T], L^1_\mu(\Theta, \mathbb{R}))$ of $A$
(`\label{eq:def_nemytskij_A}`). -/
abbrev NemytskijCod (T : ℝ) (Θ : Type*) [MeasurableSpace Θ] (μ : Measure Θ) : Type _ :=
  Lp (Lp ℝ 1 μ) ⊤ (timeMeasure T)

/-- Banach space $\mathcal{Y} = \mathcal{L}(L^{p_1}_\mu(\Theta, \mathbb{R}^n);
L^1_\mu(\Theta, \mathbb{R}))$ (`main.tex:440`). -/
abbrev NemytskijLinSpace (Θ : Type*) [MeasurableSpace Θ] (μ : Measure Θ) (n : ℕ) (p₁ : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p₁)] : Type _ :=
  EnsembleLp Θ μ n p₁ →L[ℝ] Lp ℝ 1 μ

/-- Bochner codomain $L^\infty([0, T], \mathcal{Y})$ of $D_x A$
(`\label{eq:def_nemytskij_der_A}`). -/
abbrev NemytskijDerCod (T : ℝ) (Θ : Type*) [MeasurableSpace Θ] (μ : Measure Θ) (n : ℕ) (p₁ : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p₁)] : Type _ :=
  Lp (NemytskijLinSpace Θ μ n p₁) ⊤ (timeMeasure T)

/-! ### Exponent, Hölder, Measurability, and Regularity Helpers -/

/-- Hölder triple $(p', p, 1)$ for $1 < p < \infty$. -/
theorem holderTriple_conj_self {q : ℝ} (hq : 1 < q) :
    ENNReal.HolderTriple (ENNReal.ofReal (conjugateExp q)) (ENNReal.ofReal q) 1 :=
  (holderConjugate_ofReal_conjugateExp hq).symm

/-- Hölder triple $(p_1 / (p_1 - 2), p_1, p_1')$ for $p_1 > 2$. -/
theorem holderTriple_der_self {p₁ : ℝ} (hp₁ : 2 < p₁) :
    ENNReal.HolderTriple (ENNReal.ofReal (p₁ / (p₁ - 2))) (ENNReal.ofReal p₁)
      (ENNReal.ofReal (conjugateExp p₁)) := by
  refine Real.HolderTriple.ennrealOfReal ⟨?_, div_pos (by linarith) (by linarith), by linarith⟩
  rw [conjugateExp_apply]
  field_simp [show p₁ ≠ 0 by linarith, show p₁ - 1 ≠ 0 by linarith, show p₁ - 2 ≠ 0 by linarith]
  ring

private theorem memLp_norm_rpow_ofReal {Θ E : Type*} [MeasurableSpace Θ] [NormedAddCommGroup E]
    {μ : Measure Θ} {f : Θ → E} {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fun θ ↦ ‖f θ‖ ^ r) (ENNReal.ofReal (p / r)) μ ∧
      (eLpNorm (fun θ ↦ ‖f θ‖ ^ r) (ENNReal.ofReal (p / r)) μ).toReal =
        (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ r := by
  have hmul : ENNReal.ofReal (p / r) * ENNReal.ofReal r = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_nonneg hp.le hr.le), div_mul_cancel₀ p hr.ne']
  have heq : eLpNorm (fun θ ↦ ‖f θ‖ ^ r) (ENNReal.ofReal (p / r)) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ r := by
    rw [MeasureTheory.eLpNorm_norm_rpow f hf.aestronglyMeasurable hr, hmul]
  exact ⟨by rw [memLp_iff, heq]; exact ENNReal.rpow_lt_top_of_nonneg hr.le hf.eLpNorm_lt_top.ne,
    by rw [heq, ← ENNReal.toReal_rpow]⟩

private theorem memLp_and_toReal_le_of_le_mul {Θ E F : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure Θ} {p q : ℝ≥0∞} (r : ℝ≥0∞)
    [ENNReal.HolderTriple p q r] {w : Θ → E} {φ : Θ → ℝ} {v : Θ → F}
    (hw : AEStronglyMeasurable w μ) (hφ : MemLp φ p μ) (hv : MemLp v q μ)
    (hφ_nn : ∀ᵐ θ ∂μ, 0 ≤ φ θ) (hle : ∀ᵐ θ ∂μ, ‖w θ‖ ≤ φ θ * ‖v θ‖) :
    MemLp w r μ ∧
      (eLpNorm w r μ).toReal ≤ (eLpNorm φ p μ).toReal * (eLpNorm v q μ).toReal := by
  have hw_mem : MemLp w r μ := (hφ.smul hv.norm : MemLp _ r μ).mono' hw hle
  have heLp : eLpNorm w r μ ≤ eLpNorm φ p μ * eLpNorm v q μ := by
    calc eLpNorm w r μ
      _ ≤ eLpNorm (fun θ ↦ φ θ • ‖v θ‖) r μ := eLpNorm_mono_ae hw <| by
          filter_upwards [hle, hφ_nn] with θ hθ hθ_nn
          simpa [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hθ_nn (norm_nonneg _))] using hθ
      _ ≤ eLpNorm φ p μ * eLpNorm (fun θ ↦ ‖v θ‖) q μ :=
          eLpNorm_smul_le_mul_eLpNorm hφ.aestronglyMeasurable hv.norm.aestronglyMeasurable
      _ = eLpNorm φ p μ * eLpNorm v q μ := by rw [eLpNorm_norm v hv.aestronglyMeasurable]
  have hfin : eLpNorm φ p μ * eLpNorm v q μ ≠ ⊤ :=
    ENNReal.mul_ne_top hφ.eLpNorm_lt_top.ne hv.eLpNorm_lt_top.ne
  exact ⟨hw_mem, (ENNReal.toReal_mono hfin heLp).trans_eq ENNReal.toReal_mul⟩

private theorem toReal_eLpNorm_linComb_le {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {g h₁ h₂ : Θ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : MemLp g q μ) (hh₁ : MemLp h₁ q μ) (hh₂ : MemLp h₂ q μ) :
    (eLpNorm (fun θ ↦ 2 * g θ + c * (h₁ θ + h₂ θ)) q μ).toReal ≤
      2 * (eLpNorm g q μ).toReal + c * ((eLpNorm h₁ q μ).toReal + (eLpNorm h₂ q μ).toReal) := by
  have heq : (fun θ ↦ 2 * g θ + c * (h₁ θ + h₂ θ)) = (2 : ℝ) • g + c • (h₁ + h₂) := by
    ext θ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have heLp : eLpNorm (fun θ ↦ 2 * g θ + c * (h₁ θ + h₂ θ)) q μ ≤
      ‖(2 : ℝ)‖ₑ * eLpNorm g q μ + ‖c‖ₑ * (eLpNorm h₁ q μ + eLpNorm h₂ q μ) := by
    rw [heq]
    refine (eLpNorm_add_le hq).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul]
    gcongr
    exact eLpNorm_add_le hq
  have hfin1 : ‖(2 : ℝ)‖ₑ * eLpNorm g q μ ≠ ⊤ :=
    ENNReal.mul_ne_top eNorm_ne_top hg.eLpNorm_lt_top.ne
  have hfin2 : ‖c‖ₑ * (eLpNorm h₁ q μ + eLpNorm h₂ q μ) ≠ ⊤ :=
    ENNReal.mul_ne_top eNorm_ne_top
      (ENNReal.add_ne_top.mpr ⟨hh₁.eLpNorm_lt_top.ne, hh₂.eLpNorm_lt_top.ne⟩)
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) heLp).trans_eq ?_
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add hh₁.eLpNorm_lt_top.ne hh₂.eLpNorm_lt_top.ne,
    toReal_eNorm, toReal_eNorm, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hc]

private theorem lp_diff_bound_of_rpow_lip {Θ E : Type*} [MeasurableSpace Θ] [NormedAddCommGroup E]
    {μ : Measure Θ} {n : ℕ} {p₁ s : ℝ} (r : ℝ≥0∞) [Fact (1 ≤ ENNReal.ofReal p₁)]
    [ENNReal.HolderTriple (ENNReal.ofReal (p₁ / s)) (ENNReal.ofReal p₁) r]
    (hp₁ : 0 < p₁) (hs : 0 < s) (hq1 : 1 ≤ ENNReal.ofReal (p₁ / s))
    {C : ℝ} (hC : 0 ≤ C) {g : Θ → ℝ} (hg_nn : ∀ᵐ θ ∂μ, 0 ≤ g θ)
    (hg_mem : MemLp g (ENNReal.ofReal (p₁ / s)) μ)
    {ξ ξ' : EnsembleLp Θ μ n p₁} {w : Lp E r μ}
    (hpt : ∀ᵐ θ ∂μ, ‖(w : Θ → E) θ‖ ≤
      (2 * g θ + C * (‖ξ θ‖ ^ s + ‖ξ' θ‖ ^ s)) *
        ‖((ξ - ξ' : EnsembleLp Θ μ n p₁) : Θ → StateVec n) θ‖) :
    ‖w‖ ≤ (2 * (eLpNorm g (ENNReal.ofReal (p₁ / s)) μ).toReal +
      C * (‖ξ‖ ^ s + ‖ξ'‖ ^ s)) * ‖ξ - ξ'‖ := by
  have hξ_pow := memLp_norm_rpow_ofReal hp₁ hs (Lp.memLp ξ)
  have hξ'_pow := memLp_norm_rpow_ofReal hp₁ hs (Lp.memLp ξ')
  set Lfn : Θ → ℝ := fun θ ↦ 2 * g θ + C * (‖ξ θ‖ ^ s + ‖ξ' θ‖ ^ s)
  have hLfn_mem : MemLp Lfn (ENNReal.ofReal (p₁ / s)) μ :=
    (hg_mem.const_mul 2).add ((hξ_pow.1.add hξ'_pow.1).const_mul C)
  have hLfn_nn : ∀ᵐ θ ∂μ, 0 ≤ Lfn θ := by
    filter_upwards [hg_nn] with θ hθ; dsimp [Lfn]; positivity
  have hbound := (memLp_and_toReal_le_of_le_mul r (Lp.aestronglyMeasurable w) hLfn_mem
    (Lp.memLp (ξ - ξ')) hLfn_nn hpt).2
  rw [← Lp.norm_def, ← Lp.norm_def] at hbound
  have hLfn_norm := toReal_eLpNorm_linComb_le hq1 hC hg_mem hξ_pow.1 hξ'_pow.1
  rw [hξ_pow.2, hξ'_pow.2, ← Lp.norm_def, ← Lp.norm_def] at hLfn_norm
  exact hbound.trans (mul_le_mul_of_nonneg_right hLfn_norm (norm_nonneg _))

private theorem aestronglyMeasurable_caratheodory {Θ X E : Type*} [MeasurableSpace Θ]
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Θ} (G : X → Θ → E)
    (hcont : ∀ᵐ θ ∂μ, Continuous (fun x ↦ G x θ))
    (hmeas : ∀ x : X, Measurable (fun θ ↦ G x θ))
    {ξ : Θ → X} (hξ : AEStronglyMeasurable ξ μ) :
    AEStronglyMeasurable (fun θ ↦ G (ξ θ) θ) μ := by
  set ξ₀ := hξ.mk ξ
  have hξ₀_sm : StronglyMeasurable ξ₀ := hξ.stronglyMeasurable_mk
  have happrox_meas : ∀ m : ℕ, AEStronglyMeasurable (fun θ ↦ G (hξ₀_sm.approx m θ) θ) μ :=
    fun m ↦ ((hξ₀_sm.approx m).measurable_bind G hmeas).aestronglyMeasurable
  have happrox_lim :
      ∀ᵐ θ ∂μ, Tendsto (fun m ↦ G (hξ₀_sm.approx m θ) θ) atTop (𝓝 (G (ξ₀ θ) θ)) := by
    filter_upwards [hcont] with θ hθ
    exact (hθ.tendsto (ξ₀ θ)).comp (hξ₀_sm.tendsto_approx θ)
  exact (aestronglyMeasurable_of_tendsto_ae atTop happrox_meas happrox_lim).congr
    (by filter_upwards [hξ.ae_eq_mk] with θ hθ; rw [hθ])

private theorem continuousOn_toLpOrZero_of_bound {Θ E : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] {T : ℝ} {μ : Measure Θ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {F : ℝ → Θ → E} {B : Θ → ℝ} (hmem : ∀ t ∈ Icc 0 T, MemLp (F t) q μ)
    (hB_mem : MemLp B q μ) (hB_nn : ∀ᵐ θ ∂μ, 0 ≤ B θ)
    (hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ‖F t θ‖ ≤ B θ)
    (htendsto : ∀ t₀ : Icc (0 : ℝ) T, ∀ᵐ θ ∂μ,
      Tendsto (fun s : Icc (0 : ℝ) T ↦ F s.1 θ) (𝓝 t₀) (𝓝 (F t₀.1 θ))) :
    ContinuousOn (fun t ↦ toLpOrZero q μ (F t)) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have heq : ∀ s : Icc (0 : ℝ) T, toLpOrZero q μ (F s.1) = (hmem s.1 s.2).toLp (F s.1) :=
    fun s ↦ toLpOrZero_of_memLp (hmem s.1 s.2)
  change Tendsto (fun s : Icc (0 : ℝ) T ↦ toLpOrZero q μ (F s.1)) (𝓝 t₀)
    (𝓝 (toLpOrZero q μ (F t₀.1)))
  simp_rw [heq]
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) hq
    (Eventually.of_forall fun s ↦ (hmem s.1 s.2).aestronglyMeasurable) hB_mem ?_ (htendsto t₀)
  refine Eventually.of_forall fun s ↦ ?_
  filter_upwards [hbound, hB_nn] with θ hθ hBθ
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rw [Real.norm_of_nonneg hBθ]
  exact (norm_sub_le _ _).trans (by linarith [hθ s.1 s.2, hθ t₀.1 t₀.2])

private theorem continuous_uncurry_of_left_and_lipschitz {T : ℝ} {E₁ F : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup F] {S : ℝ → E₁ → F}
    (hleft : ∀ ξ : E₁, Continuous (fun t : Icc (0 : ℝ) T ↦ S t.1 ξ))
    (hright : ∀ R > 0, ∃ L > 0, ∀ t ∈ Icc 0 T, ∀ ξ ξ' : E₁,
      ‖ξ‖ ≤ R → ‖ξ'‖ ≤ R → ‖S t ξ - S t ξ'‖ ≤ L * ‖ξ - ξ'‖) :
    Continuous (fun p : Icc (0 : ℝ) T × E₁ ↦ S p.1.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, ξ₀⟩ ε hε
  obtain ⟨L, hL, hLip⟩ := hright (‖ξ₀‖ + 1) (by positivity)
  obtain ⟨δ₁, hδ₁, ht_cont⟩ :=
    Metric.continuousAt_iff.mp ((hleft ξ₀).continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (min 1 ((ε / 2) / L)),
    lt_min hδ₁ (lt_min zero_lt_one (div_pos (half_pos hε) hL)), fun ⟨t, ξ⟩ hp ↦ ?_⟩
  have ht_dist : dist t t₀ < δ₁ := (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
  have hξ_dist : ‖ξ - ξ₀‖ < min 1 ((ε / 2) / L) := by
    simpa [dist_eq_norm] using (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
  have hξ_one : ‖ξ - ξ₀‖ < 1 := hξ_dist.trans_le (min_le_left _ _)
  have hξ_eps : ‖ξ - ξ₀‖ < (ε / 2) / L := hξ_dist.trans_le (min_le_right _ _)
  have hξ_norm : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
    calc ‖ξ‖ = ‖ξ₀ + (ξ - ξ₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ξ₀‖ + ‖ξ - ξ₀‖ := norm_add_le _ _
      _ ≤ ‖ξ₀‖ + 1 := by linarith
  have h1 : ‖S t.1 ξ - S t.1 ξ₀‖ < ε / 2 :=
    (hLip t.1 t.2 ξ ξ₀ hξ_norm (by linarith)).trans_lt ((lt_div_iff₀' hL).mp hξ_eps)
  have h2 : ‖S t.1 ξ₀ - S t₀.1 ξ₀‖ < ε / 2 := by simpa [dist_eq_norm] using ht_cont ht_dist
  rw [dist_eq_norm]
  calc ‖S t.1 ξ - S t₀.1 ξ₀‖
    _ = ‖(S t.1 ξ - S t.1 ξ₀) + (S t.1 ξ₀ - S t₀.1 ξ₀)‖ := by abel_nf
    _ ≤ ‖S t.1 ξ - S t.1 ξ₀‖ + ‖S t.1 ξ₀ - S t₀.1 ξ₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private theorem memLp_top_timeMeasure_of_continuous_uncurry {T : ℝ} {E₁ F : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup F] {S : ℝ → E₁ → F}
    (hcont : Continuous (fun p : Icc (0 : ℝ) T × E₁ ↦ S p.1.1 p.2))
    (hright : ∀ R > 0, ∃ L > 0, ∀ t ∈ Icc 0 T, ∀ ξ ξ' : E₁,
      ‖ξ‖ ≤ R → ‖ξ'‖ ≤ R → ‖S t ξ - S t ξ'‖ ≤ L * ‖ξ - ξ'‖)
    (Z : Lp E₁ ⊤ (timeMeasure T)) :
    MemLp (fun t ↦ S t (Z t)) ⊤ (timeMeasure T) := by
  by_cases hT : 0 ≤ T
  · have hproj : Continuous (Set.projIcc (0 : ℝ) T hT) := continuous_projIcc
    have hp_meas : AEStronglyMeasurable
        (fun t ↦ (Set.projIcc (0 : ℝ) T hT t, (Z : ℝ → E₁) t)) (timeMeasure T) :=
      hproj.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable Z)
    have hmeas : AEStronglyMeasurable (fun t ↦ S t (Z t)) (timeMeasure T) :=
      (hcont.comp_aestronglyMeasurable hp_meas).congr <| by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Set.projIcc_of_mem hT ht]
    let S₀ : C(Icc (0 : ℝ) T, F) :=
      ⟨fun s ↦ S s.1 0, hcont.comp (continuous_id.prodMk continuous_const)⟩
    obtain ⟨L, _, hLip⟩ := hright (‖Z‖ + 1) (by positivity)
    refine memLp_top_of_bound hmeas (‖S₀‖ + L * (‖Z‖ + 1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, Lp.ae_norm_le_norm_top Z] with t ht hZt
    have h0_le : ‖(0 : E₁)‖ ≤ ‖Z‖ + 1 := by rw [norm_zero]; positivity
    have hdiff : ‖S t (Z t) - S t 0‖ ≤ L * (‖Z‖ + 1) :=
      (hLip t ht (Z t) 0 (by linarith) h0_le).trans (by rw [sub_zero]; gcongr; linarith)
    calc ‖S t (Z t)‖ = ‖S t 0 + (S t (Z t) - S t 0)‖ := by abel_nf
      _ ≤ ‖S t 0‖ + ‖S t (Z t) - S t 0‖ := norm_add_le _ _
      _ ≤ ‖S₀‖ + L * (‖Z‖ + 1) := add_le_add (S₀.norm_coe_le_norm ⟨t, ht⟩) hdiff
  · set g : ℝ → F := fun t ↦ S t (Z t)
    have hμ0 : timeMeasure T = 0 := by
      change volume.restrict (Icc 0 T) = 0; rw [Icc_eq_empty hT, Measure.restrict_empty]
    change MemLp g ⊤ (timeMeasure T)
    rw [hμ0]
    exact memLp_top_of_bound (aestronglyMeasurable_zero_measure _) 0 (by simp)

private theorem hasFDerivAt_of_quadratic_remainder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {x : E} (A B r : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (hrem : ∀ h : E, ‖f (x + h) - f x - L h‖ ≤
      (A + B * ((‖x‖ + ‖h‖) ^ r + ‖x‖ ^ r)) * ‖h‖ ^ 2) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := A + B * ((‖x‖ + 1) ^ r + ‖x‖ ^ r) + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hc hK_pos))] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have hhc : ‖h‖ ≤ c / K := (hh.trans_le (min_le_right _ _)).le
  have hrpow : (‖x‖ + ‖h‖) ^ r ≤ (‖x‖ + 1) ^ r :=
    Real.rpow_le_rpow (by positivity) (by linarith) hr.le
  have hcoeff : A + B * ((‖x‖ + ‖h‖) ^ r + ‖x‖ ^ r) ≤ K := by dsimp [K]; nlinarith
  calc ‖f (x + h) - f x - L h‖
    _ ≤ (A + B * ((‖x‖ + ‖h‖) ^ r + ‖x‖ ^ r)) * ‖h‖ ^ 2 := hrem h
    _ ≤ K * (‖h‖ * ‖h‖) := by rw [sq]; exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right ((le_div_iff₀' hK_pos).mp hhc) (norm_nonneg h)

private theorem continuous_of_lipschitzOn_balls {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F}
    (hLip : ∀ R > 0, ∃ L > 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f x - f y‖ ≤ L * ‖x - y‖) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨L, hL, hL_bound⟩ := hLip (‖x₀‖ + 1) (by positivity)
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hx1 : ‖x - x₀‖ < 1 := hx.trans_le (min_le_left _ _)
  have hxε : ‖x - x₀‖ < ε / L := hx.trans_le (min_le_right _ _)
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
    calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + 1 := by linarith
  exact (hL_bound x x₀ hx_norm (by linarith)).trans_lt ((lt_div_iff₀' hL).mp hxε)

private theorem contDiff_one_of_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E → E →L[ℝ] F}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (hcont : Continuous f') : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hf x).differentiableAt, ?_⟩
  have heq : fderiv ℝ f = f' := by ext x v; rw [(hf x).fderiv]
  exact heq ▸ hcont

private theorem dite_continuous_mk_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Zero C(X, Y)] {f : X → Y} (hf : Continuous f) (x : X) :
    (let _ := Classical.propDecidable
     if h : Continuous f then (⟨f, h⟩ : C(X, Y)) else 0) x = f x := by
  classical
  simp [hf]

private theorem le_sSup_image_Icc_of_continuous {T : ℝ} (φ : ℝ → ℝ)
    (hcont : Continuous (fun s : Icc (0 : ℝ) T ↦ φ s.1)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    φ t ≤ sSup (φ '' Icc 0 T) := by
  have himg : φ '' Icc 0 T = range (fun s : Icc (0 : ℝ) T ↦ φ s.1) := by ext y; simp
  exact le_csSup (himg ▸ (isCompact_range hcont).bddAbove) ⟨t, ht, rfl⟩

/-! ### Growth Estimates and Fixed-Time Slice Operators (Remarks 4 & 5) -/

section SliceAndGrowth

variable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} {T : ℝ} {μ : Measure Θ} {p₀ p₁ : ℝ}
  {a : ℝ → StateVec n → Θ → ℝ}

/-- Pointwise polynomial growth estimate for an admissible integrand (`\label{rmk:bound_a}`,
`\label{eq:bound_a}`, `main.tex:424-429`). -/
theorem ae_bound_admissibleIntegrand (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    ∃ (C_lip : ℝ) (g_lip g_bar_a : Θ → ℝ),
      0 < C_lip ∧ (∀ᵐ θ ∂μ, 0 ≤ g_lip θ) ∧
      MemLp g_lip (ENNReal.ofReal (conjugateExp p₁)) μ ∧
      (∀ᵐ θ ∂μ, 0 ≤ g_bar_a θ) ∧ Integrable g_bar_a μ ∧
      ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x : StateVec n,
        |a t x θ| ≤ C_lip * ‖x‖ ^ p₁ + 2 * g_lip θ * ‖x‖ + g_bar_a θ := by
  rw [admissibleIntegrandAssumptions_iff] at ha
  rcases ha with ⟨_, hp₁, _, _, ha_cont, _, _, _,
    ⟨C_lip, g_lip, hC_lip, hg_lip_nn, hg_lip_mem, ha_lip⟩, hg_bar_a, _, _⟩
  refine ⟨C_lip, g_lip, fun θ ↦ sSup ((fun t ↦ |a t 0 θ|) '' Icc 0 T), hC_lip, hg_lip_nn,
    hg_lip_mem, Eventually.of_forall fun θ ↦
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _), hg_bar_a, ?_⟩
  filter_upwards [ha_cont, ha_lip] with θ hcont hlip t ht x
  have ha0 := le_sSup_image_Icc_of_continuous (fun s ↦ |a s 0 θ|)
    (continuous_abs.comp (hcont.comp (continuous_id.prodMk (continuous_const (y := 0))))) ht
  have hdiff := hlip t ht x 0
  have hzero_rpow : (0 : ℝ) ^ (p₁ - 1) = 0 := Real.zero_rpow (by linarith)
  have hrpow_mul : ‖x‖ ^ (p₁ - 1) * ‖x‖ = ‖x‖ ^ p₁ := by
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · rw [← hx0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
  simp only [norm_zero, sub_zero, hzero_rpow, mul_zero, zero_add] at hdiff
  calc |a t x θ| = |(a t x θ - a t 0 θ) + a t 0 θ| := by ring_nf
    _ ≤ |a t x θ - a t 0 θ| + |a t 0 θ| := abs_add_le _ _
    _ ≤ (C_lip * ‖x‖ ^ p₁ + 2 * g_lip θ * ‖x‖) + sSup ((fun s ↦ |a s 0 θ|) '' Icc 0 T) :=
        add_le_add (hdiff.trans_eq (by rw [← hrpow_mul]; ring)) ha0

/-- Pointwise polynomial growth estimate for the state Fréchet derivative $D_x a(t, x, \theta)$
(`\label{rmk:cont_diff_a}`, `\label{eq:bound_der_a}`, `main.tex:451-455`). -/
theorem ae_bound_fderiv_admissibleIntegrand (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    ∃ (C_der : ℝ) (g_der g_bar_da : Θ → ℝ),
      0 < C_der ∧ (∀ᵐ θ ∂μ, 0 ≤ g_der θ) ∧
      MemLp g_der (ENNReal.ofReal (p₁ / (p₁ - 2))) μ ∧
      (∀ᵐ θ ∂μ, 0 ≤ g_bar_da θ) ∧ MemLp g_bar_da (ENNReal.ofReal (conjugateExp p₁)) μ ∧
      ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x : StateVec n,
        ‖fderiv ℝ (fun z ↦ a t z θ) x‖ ≤
          C_der * ‖x‖ ^ (p₁ - 1) + 2 * g_der θ * ‖x‖ + g_bar_da θ := by
  rw [admissibleIntegrandAssumptions_iff] at ha
  rcases ha with ⟨_, hp₁, _, _, _, _, hda_cont, _, _, _,
    ⟨C_der, g_der, hC_der, hg_der_nn, hg_der_mem, hda_lip⟩, hg_bar_da⟩
  refine ⟨C_der, g_der, fun θ ↦ sSup ((fun t ↦ ‖fderiv ℝ (fun z ↦ a t z θ) 0‖) '' Icc 0 T),
    hC_der, hg_der_nn, hg_der_mem, Eventually.of_forall fun θ ↦
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _), hg_bar_da, ?_⟩
  filter_upwards [hda_cont, hda_lip] with θ ⟨_, hcont⟩ hlip t ht x
  have hda0 := le_sSup_image_Icc_of_continuous (fun s ↦ ‖fderiv ℝ (fun z ↦ a s z θ) 0‖)
    (continuous_norm.comp (hcont.comp (continuous_id.prodMk (continuous_const (y := 0))))) ht
  have hdiff := hlip t ht x 0
  have hzero_rpow : (0 : ℝ) ^ (p₁ - 2) = 0 := Real.zero_rpow (by linarith)
  have hrpow_mul : ‖x‖ ^ (p₁ - 2) * ‖x‖ = ‖x‖ ^ (p₁ - 1) := by
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · rw [← hx0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one hx_pos.ne']; ring_nf
  simp only [norm_zero, sub_zero, hzero_rpow, mul_zero, zero_add] at hdiff
  calc ‖fderiv ℝ (fun z ↦ a t z θ) x‖
    _ = ‖(fderiv ℝ (fun z ↦ a t z θ) x - fderiv ℝ (fun z ↦ a t z θ) 0) +
          fderiv ℝ (fun z ↦ a t z θ) 0‖ := by abel_nf
    _ ≤ ‖fderiv ℝ (fun z ↦ a t z θ) x - fderiv ℝ (fun z ↦ a t z θ) 0‖ +
          ‖fderiv ℝ (fun z ↦ a t z θ) 0‖ := norm_add_le _ _
    _ ≤ C_der * ‖x‖ ^ (p₁ - 1) + 2 * g_der θ * ‖x‖ +
          sSup ((fun s ↦ ‖fderiv ℝ (fun z ↦ a s z θ) 0‖) '' Icc 0 T) :=
        add_le_add (hdiff.trans_eq (by rw [← hrpow_mul]; ring)) hda0

/-- Gradient-norm version of `ae_bound_fderiv_admissibleIntegrand` (`\label{eq:bound_der_a}`). -/
theorem ae_bound_stateGrad_admissibleIntegrand (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    ∃ (C_der : ℝ) (g_der g_bar_da : Θ → ℝ),
      0 < C_der ∧ (∀ᵐ θ ∂μ, 0 ≤ g_der θ) ∧
      MemLp g_der (ENNReal.ofReal (p₁ / (p₁ - 2))) μ ∧
      (∀ᵐ θ ∂μ, 0 ≤ g_bar_da θ) ∧ MemLp g_bar_da (ENNReal.ofReal (conjugateExp p₁)) μ ∧
      ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x : StateVec n,
        ‖stateGrad (fun z ↦ a t z θ) x‖ ≤
          C_der * ‖x‖ ^ (p₁ - 1) + 2 * g_der θ * ‖x‖ + g_bar_da θ := by
  simpa only [norm_stateGrad] using ae_bound_fderiv_admissibleIntegrand ha

/-- Fixed-time Nemytskij slice operator $\xi \mapsto a(t, \xi(\cdot), \cdot) \in L^1_\mu(\Theta)$
(`\label{rmk:bound_a}`, `main.tex:429, 435`). -/
def nemytskijSlice (μ : Measure Θ) (p₁ : ℝ) (a : ℝ → StateVec n → Θ → ℝ)
    (t : ℝ) (ξ : EnsembleLp Θ μ n p₁) : Lp ℝ 1 μ :=
  toLpOrZero 1 μ (fun θ ↦ a t (ξ θ) θ)

theorem nemytskijSlice_def (μ : Measure Θ) (p₁ : ℝ) (a : ℝ → StateVec n → Θ → ℝ)
    (t : ℝ) (ξ : EnsembleLp Θ μ n p₁) :
    nemytskijSlice μ p₁ a t ξ = toLpOrZero 1 μ (fun θ ↦ a t (ξ θ) θ) := by rfl

/-- Integrability of $\theta \mapsto a(t, \xi(\theta), \theta)$ for $\xi \in L^{p_1}_\mu(\Theta)$
and $t \in [0, T]$ (`\label{rmk:bound_a}`). -/
theorem integrable_admissibleIntegrand_comp (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : EnsembleLp Θ μ n p₁) :
    Integrable (fun θ ↦ a t (ξ θ) θ) μ := by
  obtain ⟨C_lip, g_lip, g_bar_a, _, hg_lip_nn, hg_lip_mem, _, hg_bar_a, hbound⟩ :=
    ae_bound_admissibleIntegrand ha
  rw [admissibleIntegrandAssumptions_iff] at ha
  rcases ha with ⟨_, hp₁, _, _, ha_cont, ha_meas, _, _, _, _, _, _⟩
  have hmeas : AEStronglyMeasurable (fun θ ↦ a t (ξ θ) θ) μ := by
    refine aestronglyMeasurable_caratheodory (fun x θ ↦ a t x θ) ?_ (ha_meas t ht)
      (Lp.aestronglyMeasurable ξ)
    filter_upwards [ha_cont] with θ hθ
    exact hθ.comp (Continuous.prodMk_right (⟨t, ht⟩ : Icc (0 : ℝ) T))
  have hξ_p : MemLp (fun θ ↦ ‖ξ θ‖ ^ p₁) 1 μ := by
    have h1 := (memLp_norm_rpow_ofReal (by linarith) (by linarith) (Lp.memLp ξ)).1
    rwa [div_self (by linarith), ENNReal.ofReal_one] at h1
  have _ := holderTriple_conj_self (by linarith : 1 < p₁)
  have hmul_mem : MemLp (fun θ ↦ g_lip θ * ‖ξ θ‖) 1 μ :=
    (hg_lip_mem.smul (Lp.memLp ξ).norm : MemLp _ 1 μ)
  refine (((memLp_one_iff_integrable.mp hξ_p).const_mul C_lip |>.add
    ((memLp_one_iff_integrable.mp hmul_mem).const_mul 2)).add hg_bar_a).mono' hmeas ?_
  filter_upwards [hbound, hg_lip_nn] with θ hθ _
  simpa [Real.norm_eq_abs, mul_assoc] using hθ t ht (ξ θ)

theorem coeFn_nemytskijSlice (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : EnsembleLp Θ μ n p₁) :
    (nemytskijSlice μ p₁ a t ξ : Θ → ℝ) =ᵐ[μ] fun θ ↦ a t (ξ θ) θ := by
  rw [nemytskijSlice_def]
  exact coeFn_toLpOrZero
    (memLp_one_iff_integrable.mpr (integrable_admissibleIntegrand_comp ha ht ξ))

/-- Uniform-in-time local Lipschitz estimate for `nemytskijSlice`
(`\label{lem:lipschitz_nemytskij_A}`, `main.tex:1602-1632`). -/
theorem exists_lipschitz_bound_nemytskijSlice [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    ∃ (C_lip K_lip : ℝ), 0 < C_lip ∧ 0 ≤ K_lip ∧
      ∀ t ∈ Icc 0 T, ∀ ξ ξ' : EnsembleLp Θ μ n p₁,
        ‖nemytskijSlice μ p₁ a t ξ - nemytskijSlice μ p₁ a t ξ'‖ ≤
          (2 * K_lip + C_lip * (‖ξ‖ ^ (p₁ - 1) + ‖ξ'‖ ^ (p₁ - 1))) * ‖ξ - ξ'‖ := by
  have ha' := ha; rw [admissibleIntegrandAssumptions_iff] at ha'
  rcases ha' with ⟨_, hp₁, _, _, _, _, _, _,
    ⟨C_lip, g_lip, hC_lip, hg_lip_nn, hg_lip_mem, ha_lip⟩, _, _, _⟩
  refine ⟨C_lip, (eLpNorm g_lip (ENNReal.ofReal (conjugateExp p₁)) μ).toReal,
    hC_lip, ENNReal.toReal_nonneg, fun t ht ξ ξ' ↦ ?_⟩
  have hp1_one : 1 < p₁ := by linarith
  have _ : ENNReal.HolderTriple (ENNReal.ofReal (p₁ / (p₁ - 1))) (ENNReal.ofReal p₁) 1 := by
    simpa only [← conjugateExp_apply] using holderTriple_conj_self hp1_one
  have hq1 : 1 ≤ ENNReal.ofReal (p₁ / (p₁ - 1)) := by
    simpa only [← conjugateExp_apply] using (fact_one_le_ofReal_conjugateExp hp1_one).out
  rw [conjugateExp_apply] at hg_lip_mem ⊢
  refine lp_diff_bound_of_rpow_lip 1 (by linarith) (by linarith) hq1 hC_lip.le hg_lip_nn
    hg_lip_mem ?_
  filter_upwards [Lp.coeFn_sub (nemytskijSlice μ p₁ a t ξ) (nemytskijSlice μ p₁ a t ξ'),
    coeFn_nemytskijSlice ha ht ξ, coeFn_nemytskijSlice ha ht ξ', ha_lip, Lp.coeFn_sub ξ ξ']
    with θ hsub h1 h2 hlip hξsub
  rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs, hξsub, Pi.sub_apply]
  exact (hlip t ht (ξ θ) (ξ' θ)).trans_eq (by ring)

/-- Local Lipschitz bound on norm balls of radius $R > 0$ for `nemytskijSlice`, uniformly in
$t \in [0, T]$. -/
theorem lipschitzOn_ball_nemytskijSlice [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) {R : ℝ} (hR : 0 < R) :
    ∃ L > 0, ∀ t ∈ Icc 0 T, ∀ ξ ξ' : EnsembleLp Θ μ n p₁,
      ‖ξ‖ ≤ R → ‖ξ'‖ ≤ R →
        ‖nemytskijSlice μ p₁ a t ξ - nemytskijSlice μ p₁ a t ξ'‖ ≤ L * ‖ξ - ξ'‖ := by
  obtain ⟨C_lip, K_lip, hC_lip, hK_lip, hbound⟩ := exists_lipschitz_bound_nemytskijSlice ha
  have hp₁ : 2 < p₁ := by rw [admissibleIntegrandAssumptions_iff] at ha; exact ha.2.1
  refine ⟨2 * K_lip + 2 * C_lip * R ^ (p₁ - 1),
    by have := Real.rpow_pos_of_pos hR (p₁ - 1); positivity, fun t ht ξ ξ' hξ hξ' ↦ ?_⟩
  refine (hbound t ht ξ ξ').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  nlinarith [Real.rpow_le_rpow (norm_nonneg ξ) hξ (by linarith : 0 ≤ p₁ - 1),
    Real.rpow_le_rpow (norm_nonneg ξ') hξ' (by linarith : 0 ≤ p₁ - 1)]

/-- Continuity of $\xi \mapsto a(t, \xi(\cdot), \cdot)$ from $L^{p_1}_\mu(\Theta, \mathbb{R}^n)$ to
$L^1_\mu(\Theta, \mathbb{R})$ (`\label{rmk:bound_a}`, `main.tex:429`). -/
theorem continuous_nemytskijSlice_right [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (nemytskijSlice μ p₁ a t) :=
  continuous_of_lipschitzOn_balls fun _ hR ↦
    let ⟨L, hL, hLip⟩ := lipschitzOn_ball_nemytskijSlice ha hR; ⟨L, hL, hLip t ht⟩

/-- Continuity of $t \in [0, T] \mapsto a(t, \xi(\cdot), \cdot) \in L^1_\mu(\Theta, \mathbb{R})$ at
fixed $\xi \in L^{p_1}_\mu(\Theta, \mathbb{R}^n)$ via dominated convergence. -/
theorem continuousOn_nemytskijSlice_left (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (ξ : EnsembleLp Θ μ n p₁) :
    ContinuousOn (fun t ↦ nemytskijSlice μ p₁ a t ξ) (Icc 0 T) := by
  obtain ⟨C_lip, g_lip, g_bar_a, _, hg_lip_nn, hg_lip_mem, hg_bar_nn, hg_bar_a, hbound⟩ :=
    ae_bound_admissibleIntegrand ha
  have ha' := ha; rw [admissibleIntegrandAssumptions_iff] at ha'
  rcases ha' with ⟨_, hp₁, _, _, ha_cont, _, _, _, _, _, _, _⟩
  have hξ_p : MemLp (fun θ ↦ ‖ξ θ‖ ^ p₁) 1 μ := by
    have h1 := (memLp_norm_rpow_ofReal (by linarith) (by linarith) (Lp.memLp ξ)).1
    rwa [div_self (by linarith), ENNReal.ofReal_one] at h1
  have _ := holderTriple_conj_self (by linarith : 1 < p₁)
  have hB_mem : MemLp (fun θ ↦ C_lip * ‖ξ θ‖ ^ p₁ + 2 * (g_lip θ * ‖ξ θ‖) + g_bar_a θ) 1 μ :=
    ((hξ_p.const_mul C_lip).add
      ((hg_lip_mem.smul (Lp.memLp ξ).norm : MemLp _ 1 μ).const_mul 2)).add
      (memLp_one_iff_integrable.mpr hg_bar_a)
  refine continuousOn_toLpOrZero_of_bound ENNReal.one_ne_top
    (fun t ht ↦ memLp_one_iff_integrable.mpr (integrable_admissibleIntegrand_comp ha ht ξ))
    hB_mem (by filter_upwards [hg_lip_nn, hg_bar_nn] with θ h1 h2; positivity) ?_ ?_
  · filter_upwards [hbound] with θ hθ t ht
    simpa [Real.norm_eq_abs, mul_assoc] using hθ t ht (ξ θ)
  · intro t₀; filter_upwards [ha_cont] with θ hθ
    exact (hθ.comp (continuous_id.prodMk continuous_const)).tendsto t₀

/-- Joint continuity of $(t, \xi) \mapsto a(t, \xi(\cdot), \cdot)$ on
$[0, T] \times L^{p_1}_\mu(\Theta, \mathbb{R}^n)$. -/
theorem continuous_nemytskijSlice_uncurry [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    Continuous (fun p : Icc (0 : ℝ) T × EnsembleLp Θ μ n p₁ ↦ nemytskijSlice μ p₁ a p.1.1 p.2) :=
  continuous_uncurry_of_left_and_lipschitz
    (fun ξ ↦ continuousOn_iff_continuous_domRestrict.mp (continuousOn_nemytskijSlice_left ha ξ))
    (fun _ hR ↦ lipschitzOn_ball_nemytskijSlice ha hR)

/-- Fixed-time gradient Nemytskij slice operator
$\xi \mapsto \nabla_x a(t, \xi(\cdot), \cdot) \in L^{p_1'}_\mu(\Theta, \mathbb{R}^n)$
(`\label{rmk:cont_diff_a}`, `main.tex:446, 451`). -/
def nemytskijGradSlice (μ : Measure Θ) (p₁ : ℝ) (a : ℝ → StateVec n → Θ → ℝ)
    (t : ℝ) (ξ : EnsembleLp Θ μ n p₁) :
    Lp (StateVec n) (ENNReal.ofReal (conjugateExp p₁)) μ :=
  toLpOrZero (ENNReal.ofReal (conjugateExp p₁)) μ (fun θ ↦ stateGrad (fun z ↦ a t z θ) (ξ θ))

theorem nemytskijGradSlice_def (μ : Measure Θ) (p₁ : ℝ) (a : ℝ → StateVec n → Θ → ℝ)
    (t : ℝ) (ξ : EnsembleLp Θ μ n p₁) :
    nemytskijGradSlice μ p₁ a t ξ =
      toLpOrZero (ENNReal.ofReal (conjugateExp p₁)) μ
        (fun θ ↦ stateGrad (fun z ↦ a t z θ) (ξ θ)) := by rfl

/-- Membership of $\theta \mapsto \nabla_x a(t, \xi(\theta), \theta)$ in
$L^{p_1'}_\mu(\Theta, \mathbb{R}^n)$ (`\label{rmk:cont_diff_a}`, `main.tex:451-459`). -/
theorem memLp_stateGrad_admissibleIntegrand (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : EnsembleLp Θ μ n p₁) :
    MemLp (fun θ ↦ stateGrad (fun z ↦ a t z θ) (ξ θ)) (ENNReal.ofReal (conjugateExp p₁)) μ := by
  obtain ⟨C_der, g_der, g_bar_da, _, hg_der_nn, hg_der_mem, _, hg_bar_da, hbound⟩ :=
    ae_bound_stateGrad_admissibleIntegrand ha
  rw [admissibleIntegrandAssumptions_iff] at ha
  rcases ha with ⟨_, hp₁, _, _, _, _, hda_cont, hda_meas, _, _, _, _⟩
  have hfderiv_meas : AEStronglyMeasurable (fun θ ↦ fderiv ℝ (fun z ↦ a t z θ) (ξ θ)) μ := by
    refine aestronglyMeasurable_caratheodory (fun x θ ↦ fderiv ℝ (fun z ↦ a t z θ) x) ?_
      (hda_meas t ht) (Lp.aestronglyMeasurable ξ)
    filter_upwards [hda_cont] with θ ⟨_, hθ⟩
    exact hθ.comp (Continuous.prodMk_right (⟨t, ht⟩ : Icc (0 : ℝ) T))
  have hmeas : AEStronglyMeasurable (fun θ ↦ stateGrad (fun z ↦ a t z θ) (ξ θ)) μ := by
    simp_rw [stateGrad_def]
    exact (InnerProductSpace.toDual ℝ (StateVec n)).symm.continuous.comp_aestronglyMeasurable
      hfderiv_meas
  have hξ_pow : MemLp (fun θ ↦ ‖ξ θ‖ ^ (p₁ - 1)) (ENNReal.ofReal (conjugateExp p₁)) μ := by
    have h1 := (memLp_norm_rpow_ofReal (p := p₁) (r := p₁ - 1) (by linarith) (by linarith)
      (Lp.memLp ξ)).1
    rwa [← conjugateExp_apply] at h1
  have _ := holderTriple_der_self hp₁
  have hmul_mem : MemLp (fun θ ↦ g_der θ * ‖ξ θ‖) (ENNReal.ofReal (conjugateExp p₁)) μ :=
    (hg_der_mem.smul (Lp.memLp ξ).norm : MemLp _ (ENNReal.ofReal (conjugateExp p₁)) μ)
  refine (((hξ_pow.const_mul C_der).add (hmul_mem.const_mul 2)).add hg_bar_da).mono' hmeas ?_
  filter_upwards [hbound, hg_der_nn] with θ hθ _
  simpa [mul_assoc] using hθ t ht (ξ θ)

theorem coeFn_nemytskijGradSlice (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : EnsembleLp Θ μ n p₁) :
    (nemytskijGradSlice μ p₁ a t ξ : Θ → StateVec n) =ᵐ[μ]
      fun θ ↦ stateGrad (fun z ↦ a t z θ) (ξ θ) := by
  rw [nemytskijGradSlice_def]
  exact coeFn_toLpOrZero (memLp_stateGrad_admissibleIntegrand ha ht ξ)

/-- Uniform-in-time local Lipschitz estimate for `nemytskijGradSlice`
(`\label{lem:lipschitz_nemytskij_der_A}`, `main.tex:1665-1721`). -/
theorem exists_lipschitz_bound_nemytskijGradSlice [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    ∃ (C_der K_der : ℝ), 0 < C_der ∧ 0 ≤ K_der ∧
      ∀ t ∈ Icc 0 T, ∀ ξ ξ' : EnsembleLp Θ μ n p₁,
        ‖nemytskijGradSlice μ p₁ a t ξ - nemytskijGradSlice μ p₁ a t ξ'‖ ≤
          (2 * K_der + C_der * (‖ξ‖ ^ (p₁ - 2) + ‖ξ'‖ ^ (p₁ - 2))) * ‖ξ - ξ'‖ := by
  have ha' := ha; rw [admissibleIntegrandAssumptions_iff] at ha'
  rcases ha' with ⟨_, hp₁, _, _, _, _, _, _, _, _,
    ⟨C_der, g_der, hC_der, hg_der_nn, hg_der_mem, hda_lip⟩, _⟩
  refine ⟨C_der, (eLpNorm g_der (ENNReal.ofReal (p₁ / (p₁ - 2))) μ).toReal,
    hC_der, ENNReal.toReal_nonneg, fun t ht ξ ξ' ↦ ?_⟩
  have _ := holderTriple_der_self hp₁
  have hder_gt1 : 1 < p₁ / (p₁ - 2) := by rw [one_lt_div (by linarith)]; linarith
  refine lp_diff_bound_of_rpow_lip (ENNReal.ofReal (conjugateExp p₁)) (by linarith) (by linarith)
    (ENNReal.one_le_ofReal.mpr hder_gt1.le) hC_der.le hg_der_nn hg_der_mem ?_
  filter_upwards [Lp.coeFn_sub (nemytskijGradSlice μ p₁ a t ξ) (nemytskijGradSlice μ p₁ a t ξ'),
    coeFn_nemytskijGradSlice ha ht ξ, coeFn_nemytskijGradSlice ha ht ξ',
    hda_lip, Lp.coeFn_sub ξ ξ'] with θ hsub h1 h2 hlip hξsub
  rw [hsub, Pi.sub_apply, h1, h2, norm_stateGrad_sub, hξsub, Pi.sub_apply]
  exact (hlip t ht (ξ θ) (ξ' θ)).trans_eq (by ring)

/-- Local Lipschitz bound on norm balls of radius $R > 0$ for `nemytskijGradSlice`, uniformly in
$t \in [0, T]$. -/
theorem lipschitzOn_ball_nemytskijGradSlice [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) {R : ℝ} (hR : 0 < R) :
    ∃ L > 0, ∀ t ∈ Icc 0 T, ∀ ξ ξ' : EnsembleLp Θ μ n p₁,
      ‖ξ‖ ≤ R → ‖ξ'‖ ≤ R →
        ‖nemytskijGradSlice μ p₁ a t ξ - nemytskijGradSlice μ p₁ a t ξ'‖ ≤ L * ‖ξ - ξ'‖ := by
  obtain ⟨C_der, K_der, hC_der, hK_der, hbound⟩ := exists_lipschitz_bound_nemytskijGradSlice ha
  have hp₁ : 2 < p₁ := by rw [admissibleIntegrandAssumptions_iff] at ha; exact ha.2.1
  refine ⟨2 * K_der + 2 * C_der * R ^ (p₁ - 2),
    by have := Real.rpow_pos_of_pos hR (p₁ - 2); positivity, fun t ht ξ ξ' hξ hξ' ↦ ?_⟩
  refine (hbound t ht ξ ξ').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  nlinarith [Real.rpow_le_rpow (norm_nonneg ξ) hξ (by linarith : 0 ≤ p₁ - 2),
    Real.rpow_le_rpow (norm_nonneg ξ') hξ' (by linarith : 0 ≤ p₁ - 2)]

/-- Continuity of $\xi \mapsto \nabla_x a(t, \xi(\cdot), \cdot)$ from
$L^{p_1}_\mu(\Theta, \mathbb{R}^n)$ to $L^{p_1'}_\mu(\Theta, \mathbb{R}^n)$
(`\label{rmk:cont_diff_a}`, `main.tex:460`). -/
theorem continuous_nemytskijGradSlice_right
    [Fact (1 ≤ ENNReal.ofReal p₁)] [Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁))]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (nemytskijGradSlice μ p₁ a t) :=
  continuous_of_lipschitzOn_balls fun _ hR ↦
    let ⟨L, hL, hLip⟩ := lipschitzOn_ball_nemytskijGradSlice ha hR; ⟨L, hL, hLip t ht⟩

/-- Continuity of $t \in [0, T] \mapsto \nabla_x a(t, \xi(\cdot), \cdot) \in
L^{p_1'}_\mu(\Theta, \mathbb{R}^n)$ at fixed $\xi$ via dominated convergence
(`main.tex:490-495`). -/
theorem continuousOn_nemytskijGradSlice_left [Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁))]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) (ξ : EnsembleLp Θ μ n p₁) :
    ContinuousOn (fun t ↦ nemytskijGradSlice μ p₁ a t ξ) (Icc 0 T) := by
  obtain ⟨C_der, g_der, g_bar_da, _, hg_der_nn, hg_der_mem, hg_bar_nn, hg_bar_da, hbound⟩ :=
    ae_bound_stateGrad_admissibleIntegrand ha
  have ha' := ha; rw [admissibleIntegrandAssumptions_iff] at ha'
  rcases ha' with ⟨_, hp₁, _, _, _, _, hda_cont, _, _, _, _, _⟩
  set q' := ENNReal.ofReal (conjugateExp p₁)
  have hξ_pow : MemLp (fun θ ↦ ‖ξ θ‖ ^ (p₁ - 1)) q' μ := by
    have h1 := (memLp_norm_rpow_ofReal (p := p₁) (r := p₁ - 1) (by linarith) (by linarith)
      (Lp.memLp ξ)).1
    rwa [← conjugateExp_apply] at h1
  have _ : ENNReal.HolderTriple (ENNReal.ofReal (p₁ / (p₁ - 2))) (ENNReal.ofReal p₁) q' :=
    holderTriple_der_self hp₁
  have hB_mem : MemLp
      (fun θ ↦ C_der * ‖ξ θ‖ ^ (p₁ - 1) + 2 * (g_der θ * ‖ξ θ‖) + g_bar_da θ) q' μ :=
    ((hξ_pow.const_mul C_der).add
      ((hg_der_mem.smul (Lp.memLp ξ).norm : MemLp _ q' μ).const_mul 2)).add hg_bar_da
  refine continuousOn_toLpOrZero_of_bound ENNReal.ofReal_ne_top
    (fun t ht ↦ memLp_stateGrad_admissibleIntegrand ha ht ξ)
    hB_mem (by filter_upwards [hg_der_nn, hg_bar_nn] with θ h1 h2; positivity) ?_ ?_
  · filter_upwards [hbound] with θ hθ t ht
    simpa [mul_assoc] using hθ t ht (ξ θ)
  · intro t₀; filter_upwards [hda_cont] with θ ⟨_, hθ⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [norm_stateGrad_sub]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      ((hθ.comp (continuous_id.prodMk continuous_const)).tendsto t₀)

/-- Joint continuity of $(t, \xi) \mapsto \nabla_x a(t, \xi(\cdot), \cdot)$ on
$[0, T] \times L^{p_1}_\mu(\Theta, \mathbb{R}^n)$. -/
theorem continuous_nemytskijGradSlice_uncurry
    [Fact (1 ≤ ENNReal.ofReal p₁)] [Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁))]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    Continuous
      (fun p : Icc (0 : ℝ) T × EnsembleLp Θ μ n p₁ ↦ nemytskijGradSlice μ p₁ a p.1.1 p.2) :=
  continuous_uncurry_of_left_and_lipschitz
    (fun ξ ↦ continuousOn_iff_continuous_domRestrict.mp (continuousOn_nemytskijGradSlice_left ha ξ))
    (fun _ hR ↦ lipschitzOn_ball_nemytskijGradSlice ha hR)

/-- Fixed-time operator-valued derivative slice
$\xi \mapsto D_x a(t, \xi(\cdot), \cdot) \in \mathcal{Y}$ (`\label{eq:def_nemytskij_der_A}`). -/
def nemytskijDerSlice (μ : Measure Θ) (p₁ : ℝ) [Fact (1 ≤ ENNReal.ofReal p₁)]
    (a : ℝ → StateVec n → Θ → ℝ) (t : ℝ) (ξ : EnsembleLp Θ μ n p₁) :
    NemytskijLinSpace Θ μ n p₁ :=
  let _ := Classical.propDecidable
  if hp₁ : 1 < p₁ then
    have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁)) := fact_one_le_ofReal_conjugateExp hp₁
    have _ := holderTriple_conj_self hp₁
    (innerSL ℝ).holderL μ (ENNReal.ofReal (conjugateExp p₁)) (ENNReal.ofReal p₁) 1
      (nemytskijGradSlice μ p₁ a t ξ)
  else 0

theorem nemytskijDerSlice_def (μ : Measure Θ) (p₁ : ℝ) [Fact (1 ≤ ENNReal.ofReal p₁)]
    (a : ℝ → StateVec n → Θ → ℝ) (t : ℝ) (ξ : EnsembleLp Θ μ n p₁) :
    nemytskijDerSlice μ p₁ a t ξ =
      (let _ := Classical.propDecidable
      if hp₁ : 1 < p₁ then
        have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁)) :=
          fact_one_le_ofReal_conjugateExp hp₁
        have _ := holderTriple_conj_self hp₁
        (innerSL ℝ).holderL μ (ENNReal.ofReal (conjugateExp p₁)) (ENNReal.ofReal p₁) 1
          (nemytskijGradSlice μ p₁ a t ξ)
      else 0) := by rfl

theorem nemytskijDerSlice_of_one_lt (μ : Measure Θ) {p₁ : ℝ} (hp₁ : 1 < p₁)
    [Fact (1 ≤ ENNReal.ofReal p₁)] [Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁))]
    (a : ℝ → StateVec n → Θ → ℝ) (t : ℝ) (ξ : EnsembleLp Θ μ n p₁) :
    nemytskijDerSlice μ p₁ a t ξ =
      (have _ := holderTriple_conj_self hp₁
      (innerSL ℝ).holderL μ (ENNReal.ofReal (conjugateExp p₁)) (ENNReal.ofReal p₁) 1
        (nemytskijGradSlice μ p₁ a t ξ)) := by
  classical
  simp [nemytskijDerSlice_def, hp₁]

theorem coeFn_nemytskijDerSlice_apply_stateGrad [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ξ ζ : EnsembleLp Θ μ n p₁) :
    (nemytskijDerSlice μ p₁ a t ξ ζ : Θ → ℝ) =ᵐ[μ]
      fun θ ↦ ⟪stateGrad (fun z ↦ a t z θ) (ξ θ), ζ θ⟫_ℝ := by
  have hp₁ : 1 < p₁ := by rw [admissibleIntegrandAssumptions_iff] at ha; linarith [ha.2.1]
  have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁)) := fact_one_le_ofReal_conjugateExp hp₁
  have _ := holderTriple_conj_self hp₁
  rw [nemytskijDerSlice_of_one_lt μ hp₁ a t ξ]
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := 1) (innerSL ℝ)
    (nemytskijGradSlice μ p₁ a t ξ) ζ, coeFn_nemytskijGradSlice ha ht ξ] with θ h1 h2
  change (ContinuousLinearMap.holder 1 (innerSL ℝ)
    (nemytskijGradSlice μ p₁ a t ξ) ζ : Θ → ℝ) θ = _
  rw [h1, h2]
  rfl

theorem coeFn_nemytskijDerSlice_apply [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ξ ζ : EnsembleLp Θ μ n p₁) :
    (nemytskijDerSlice μ p₁ a t ξ ζ : Θ → ℝ) =ᵐ[μ]
      fun θ ↦ fderiv ℝ (fun z ↦ a t z θ) (ξ θ) (ζ θ) := by
  filter_upwards [coeFn_nemytskijDerSlice_apply_stateGrad ha ht ξ ζ] with θ hθ
  rw [hθ, inner_stateGrad_left]

/-- Operator-norm comparison between `nemytskijDerSlice` in $\mathcal{Y}$ and `nemytskijGradSlice`
in $L^{p_1'}_\mu(\Theta, \mathbb{R}^n)$ (`main.tex:492-494`). -/
theorem norm_nemytskijDerSlice_sub_le_gradSlice (μ : Measure Θ) (p₁ : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p₁)] [Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁))]
    (a : ℝ → StateVec n → Θ → ℝ) (t t' : ℝ) (ξ ξ' : EnsembleLp Θ μ n p₁) :
    ‖nemytskijDerSlice μ p₁ a t ξ - nemytskijDerSlice μ p₁ a t' ξ'‖ ≤
      ‖nemytskijGradSlice μ p₁ a t ξ - nemytskijGradSlice μ p₁ a t' ξ'‖ := by
  by_cases hp₁ : 1 < p₁
  · have _ := holderTriple_conj_self hp₁
    rw [nemytskijDerSlice_of_one_lt μ hp₁, nemytskijDerSlice_of_one_lt μ hp₁, ← map_sub]
    calc ‖(innerSL ℝ).holderL μ (ENNReal.ofReal (conjugateExp p₁)) (ENNReal.ofReal p₁) 1
            (nemytskijGradSlice μ p₁ a t ξ - nemytskijGradSlice μ p₁ a t' ξ')‖
      _ ≤ ‖(innerSL ℝ (E := StateVec n)).holderL μ (ENNReal.ofReal (conjugateExp p₁))
            (ENNReal.ofReal p₁) 1‖ *
            ‖nemytskijGradSlice μ p₁ a t ξ - nemytskijGradSlice μ p₁ a t' ξ'‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖nemytskijGradSlice μ p₁ a t ξ - nemytskijGradSlice μ p₁ a t' ξ'‖ := by
          gcongr
          exact (ContinuousLinearMap.norm_holderL_le (innerSL ℝ)).trans (norm_innerSL_le ℝ)
      _ = ‖nemytskijGradSlice μ p₁ a t ξ - nemytskijGradSlice μ p₁ a t' ξ'‖ := one_mul _
  · classical
    simp [nemytskijDerSlice_def, hp₁]

theorem lipschitzOn_ball_nemytskijDerSlice [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) {R : ℝ} (hR : 0 < R) :
    ∃ L > 0, ∀ t ∈ Icc 0 T, ∀ ξ ξ' : EnsembleLp Θ μ n p₁,
      ‖ξ‖ ≤ R → ‖ξ'‖ ≤ R →
        ‖nemytskijDerSlice μ p₁ a t ξ - nemytskijDerSlice μ p₁ a t ξ'‖ ≤ L * ‖ξ - ξ'‖ := by
  have hp₁ : 1 < p₁ := by rw [admissibleIntegrandAssumptions_iff] at ha; linarith [ha.2.1]
  have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁)) := fact_one_le_ofReal_conjugateExp hp₁
  obtain ⟨L, hL, hLip⟩ := lipschitzOn_ball_nemytskijGradSlice ha hR
  exact ⟨L, hL, fun t ht ξ ξ' hξ hξ' ↦
    (norm_nemytskijDerSlice_sub_le_gradSlice μ p₁ a t t ξ ξ').trans (hLip t ht ξ ξ' hξ hξ')⟩

theorem continuousOn_nemytskijDerSlice_left [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) (ξ : EnsembleLp Θ μ n p₁) :
    ContinuousOn (fun t ↦ nemytskijDerSlice μ p₁ a t ξ) (Icc 0 T) := by
  have hp₁ : 1 < p₁ := by rw [admissibleIntegrandAssumptions_iff] at ha; linarith [ha.2.1]
  have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁)) := fact_one_le_ofReal_conjugateExp hp₁
  have hgrad := continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_nemytskijGradSlice_left ha ξ)
  rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hgrad.continuousAt (x := t₀)) ε hε
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [dist_eq_norm]
  exact (norm_nemytskijDerSlice_sub_le_gradSlice μ p₁ a t.1 t₀.1 ξ ξ).trans_lt
    (by simpa [dist_eq_norm] using hcont ht)

/-- Joint continuity of $(t, \xi) \mapsto D_x a(t, \xi(\cdot), \cdot) \in \mathcal{Y}$ on
$[0, T] \times L^{p_1}_\mu(\Theta, \mathbb{R}^n)$ (`main.tex:486-504`). -/
theorem continuous_nemytskijDerSlice_uncurry [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    Continuous
      (fun p : Icc (0 : ℝ) T × EnsembleLp Θ μ n p₁ ↦ nemytskijDerSlice μ p₁ a p.1.1 p.2) :=
  continuous_uncurry_of_left_and_lipschitz
    (fun ξ ↦ continuousOn_iff_continuous_domRestrict.mp (continuousOn_nemytskijDerSlice_left ha ξ))
    (fun _ hR ↦ lipschitzOn_ball_nemytskijDerSlice ha hR)

theorem continuous_nemytskijDerSlice_right [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (nemytskijDerSlice μ p₁ a t) :=
  continuous_of_lipschitzOn_balls fun _ hR ↦
    let ⟨L, hL, hLip⟩ := lipschitzOn_ball_nemytskijDerSlice ha hR; ⟨L, hL, hLip t ht⟩

/-- Uniform-in-time quadratic first-order Taylor remainder bound for `nemytskijSlice`. -/
private theorem exists_quadratic_remainder_nemytskijSlice [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    ∃ (C_der K_der : ℝ), 0 < C_der ∧ 0 ≤ K_der ∧
      ∀ t ∈ Icc 0 T, ∀ ξ ζ : EnsembleLp Θ μ n p₁,
        ‖nemytskijSlice μ p₁ a t (ξ + ζ) - nemytskijSlice μ p₁ a t ξ -
            nemytskijDerSlice μ p₁ a t ξ ζ‖ ≤
          (2 * K_der + C_der * ((‖ξ‖ + ‖ζ‖) ^ (p₁ - 2) + ‖ξ‖ ^ (p₁ - 2))) * ‖ζ‖ ^ 2 := by
  have ha' := ha; rw [admissibleIntegrandAssumptions_iff] at ha'
  rcases ha' with ⟨_, hp₁, _, _, _, _, hda_cont, _, _, _,
    ⟨C_der, g_der, hC_der, hg_der_nn, hg_der_mem, hda_lip⟩, _⟩
  refine ⟨C_der, (eLpNorm g_der (ENNReal.ofReal (p₁ / (p₁ - 2))) μ).toReal,
    hC_der, ENNReal.toReal_nonneg, fun t ht ξ ζ ↦ ?_⟩
  have hp1_one : 1 < p₁ := by linarith
  have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁)) := fact_one_le_ofReal_conjugateExp hp1_one
  have _ := holderTriple_der_self hp₁
  have _ := holderTriple_conj_self hp1_one
  set sumNorm : Θ → ℝ := fun θ ↦ ‖ξ θ‖ + ‖ζ θ‖
  have hsum_mem : MemLp sumNorm (ENNReal.ofReal p₁) μ := (Lp.memLp ξ).norm.add (Lp.memLp ζ).norm
  have hsum_pow := memLp_norm_rpow_ofReal (p := p₁) (r := p₁ - 2) (by linarith) (by linarith)
    hsum_mem
  have hξ_pow := memLp_norm_rpow_ofReal (p := p₁) (r := p₁ - 2) (by linarith) (by linarith)
    (Lp.memLp ξ)
  set Mfn : Θ → ℝ := fun θ ↦ 2 * g_der θ + C_der * (‖sumNorm θ‖ ^ (p₁ - 2) + ‖ξ θ‖ ^ (p₁ - 2))
  have hMfn_mem : MemLp Mfn (ENNReal.ofReal (p₁ / (p₁ - 2))) μ :=
    (hg_der_mem.const_mul 2).add ((hsum_pow.1.add hξ_pow.1).const_mul C_der)
  have hMfn_nn : ∀ᵐ θ ∂μ, 0 ≤ Mfn θ := by
    filter_upwards [hg_der_nn] with θ hθ; dsimp [Mfn]; positivity
  set Mζ : Θ → ℝ := fun θ ↦ Mfn θ * ‖ζ θ‖
  have hMζ_meas : AEStronglyMeasurable Mζ μ :=
    hMfn_mem.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ζ).norm
  have hMζ := memLp_and_toReal_le_of_le_mul (ENNReal.ofReal (conjugateExp p₁))
    hMζ_meas hMfn_mem (Lp.memLp ζ) hMfn_nn (by
      filter_upwards [hMfn_nn] with θ hθ
      rw [Real.norm_of_nonneg (mul_nonneg hθ (norm_nonneg _))])
  have hMζ_nn : ∀ᵐ θ ∂μ, 0 ≤ Mζ θ := by
    filter_upwards [hMfn_nn] with θ hθ; exact mul_nonneg hθ (norm_nonneg _)
  set rem := nemytskijSlice μ p₁ a t (ξ + ζ) - nemytskijSlice μ p₁ a t ξ -
    nemytskijDerSlice μ p₁ a t ξ ζ
  have hrem_ae : (rem : Θ → ℝ) =ᵐ[μ]
      fun θ ↦ a t (ξ θ + ζ θ) θ - a t (ξ θ) θ - fderiv ℝ (fun z ↦ a t z θ) (ξ θ) (ζ θ) := by
    filter_upwards [Lp.coeFn_sub (nemytskijSlice μ p₁ a t (ξ + ζ) - nemytskijSlice μ p₁ a t ξ)
        (nemytskijDerSlice μ p₁ a t ξ ζ),
      Lp.coeFn_sub (nemytskijSlice μ p₁ a t (ξ + ζ)) (nemytskijSlice μ p₁ a t ξ),
      coeFn_nemytskijSlice ha ht (ξ + ζ), coeFn_nemytskijSlice ha ht ξ,
      coeFn_nemytskijDerSlice_apply ha ht ξ ζ, Lp.coeFn_add ξ ζ]
      with θ h1 h2 h3 h4 h5 hadd
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, hadd, Pi.add_apply]
  have hpt : ∀ᵐ θ ∂μ, ‖(rem : Θ → ℝ) θ‖ ≤ Mζ θ * ‖(ζ : Θ → StateVec n) θ‖ := by
    filter_upwards [hrem_ae, hda_cont, hda_lip, hMfn_nn] with θ hrem ⟨hdiff, _⟩ hlip hMnn
    rw [hrem]
    set x := ξ θ; set v := ζ θ
    have hseg_bound : ∀ z ∈ segment ℝ x (x + v),
        ‖fderiv ℝ (fun y ↦ a t y θ) z - fderiv ℝ (fun y ↦ a t y θ) x‖ ≤ Mfn θ * ‖v‖ := by
      rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩
      have hz_sub : α • x + β • (x + v) - x = β • v := by
        rw [smul_add, ← add_assoc, ← add_smul, hαβ, one_smul, add_sub_cancel_left]
      have hzv : ‖α • x + β • (x + v) - x‖ ≤ ‖v‖ := by
        rw [hz_sub, norm_smul, Real.norm_of_nonneg hβ]
        exact mul_le_of_le_one_left (norm_nonneg v) (by linarith)
      have hz_norm : ‖α • x + β • (x + v)‖ ≤ ‖sumNorm θ‖ := by
        rw [Real.norm_of_nonneg (by dsimp [sumNorm]; positivity)]
        calc ‖α • x + β • (x + v)‖ = ‖x + (α • x + β • (x + v) - x)‖ := by abel_nf
          _ ≤ ‖x‖ + ‖α • x + β • (x + v) - x‖ := norm_add_le _ _
          _ ≤ ‖x‖ + ‖v‖ := by gcongr
      have hC_mul := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hz_norm (by linarith : 0 ≤ p₁ - 2)) hC_der.le
      refine (hlip t ht _ x).trans (mul_le_mul ?_ hzv (norm_nonneg _) hMnn)
      change _ ≤ 2 * g_der θ + C_der * (‖sumNorm θ‖ ^ (p₁ - 2) + ‖x‖ ^ (p₁ - 2))
      linarith
    simpa [add_sub_cancel_left, Mζ, v] using Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (f := fun y ↦ a t y θ) (C := Mfn θ * ‖v‖) (s := segment ℝ x (x + v))
      (x := x) (y := x + v) (φ := fderiv ℝ (fun y ↦ a t y θ) x)
      (fun z _ ↦ (hdiff t ht).differentiableAt) hseg_bound (convex_segment x (x + v))
      (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
  have hrem_bound := (memLp_and_toReal_le_of_le_mul 1
    (Lp.aestronglyMeasurable rem) hMζ.1 (Lp.memLp ζ) hMζ_nn hpt).2
  rw [← Lp.norm_def, ← Lp.norm_def] at hrem_bound
  have hsum_norm_le : (eLpNorm sumNorm (ENNReal.ofReal p₁) μ).toReal ≤ ‖ξ‖ + ‖ζ‖ := by
    have heLp : eLpNorm sumNorm (ENNReal.ofReal p₁) μ ≤
        eLpNorm ξ (ENNReal.ofReal p₁) μ + eLpNorm ζ (ENNReal.ofReal p₁) μ := by
      have h1 : sumNorm = (fun θ ↦ ‖ξ θ‖) + (fun θ ↦ ‖ζ θ‖) := rfl
      rw [h1]
      refine (eLpNorm_add_le (Fact.out : 1 ≤ ENNReal.ofReal p₁)).trans_eq ?_
      rw [eLpNorm_norm _ (Lp.aestronglyMeasurable ξ), eLpNorm_norm _ (Lp.aestronglyMeasurable ζ)]
    have hfin := ENNReal.add_ne_top.mpr
      ⟨(Lp.memLp ξ).eLpNorm_lt_top.ne, (Lp.memLp ζ).eLpNorm_lt_top.ne⟩
    refine (ENNReal.toReal_mono hfin heLp).trans_eq ?_
    rw [ENNReal.toReal_add (Lp.memLp ξ).eLpNorm_lt_top.ne (Lp.memLp ζ).eLpNorm_lt_top.ne,
      ← Lp.norm_def, ← Lp.norm_def]
  have hder_gt1 : 1 < p₁ / (p₁ - 2) := by rw [one_lt_div (by linarith)]; linarith
  have hMfn_norm : (eLpNorm Mfn (ENNReal.ofReal (p₁ / (p₁ - 2))) μ).toReal ≤
      2 * (eLpNorm g_der (ENNReal.ofReal (p₁ / (p₁ - 2))) μ).toReal +
        C_der * ((‖ξ‖ + ‖ζ‖) ^ (p₁ - 2) + ‖ξ‖ ^ (p₁ - 2)) := by
    refine (toReal_eLpNorm_linComb_le (ENNReal.one_le_ofReal.mpr hder_gt1.le)
      hC_der.le hg_der_mem hsum_pow.1 hξ_pow.1).trans ?_
    rw [hsum_pow.2, hξ_pow.2, ← Lp.norm_def]
    nlinarith [Real.rpow_le_rpow ENNReal.toReal_nonneg hsum_norm_le (by linarith : 0 ≤ p₁ - 2)]
  calc ‖rem‖
    _ ≤ (eLpNorm Mζ (ENNReal.ofReal (conjugateExp p₁)) μ).toReal * ‖ζ‖ := hrem_bound
    _ ≤ ((eLpNorm Mfn (ENNReal.ofReal (p₁ / (p₁ - 2))) μ).toReal * ‖ζ‖) * ‖ζ‖ := by
        gcongr; simpa [← Lp.norm_def] using hMζ.2
    _ = (eLpNorm Mfn (ENNReal.ofReal (p₁ / (p₁ - 2))) μ).toReal * ‖ζ‖ ^ 2 := by ring
    _ ≤ (2 * (eLpNorm g_der (ENNReal.ofReal (p₁ / (p₁ - 2))) μ).toReal +
          C_der * ((‖ξ‖ + ‖ζ‖) ^ (p₁ - 2) + ‖ξ‖ ^ (p₁ - 2))) * ‖ζ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hMfn_norm (sq_nonneg _)

/-- Fréchet differentiability of the fixed-time Nemytskij slice operator
$\xi \mapsto a(t, \xi(\cdot), \cdot)$ (`\label{rmk:cont_diff_a}`, `main.tex:460`). -/
theorem hasFDerivAt_nemytskijSlice [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ξ : EnsembleLp Θ μ n p₁) :
    HasFDerivAt (nemytskijSlice μ p₁ a t) (nemytskijDerSlice μ p₁ a t ξ) ξ := by
  have hp₁ : 2 < p₁ := by rw [admissibleIntegrandAssumptions_iff] at ha; exact ha.2.1
  obtain ⟨C_der, K_der, hC_der, hK_der, hrem⟩ := exists_quadratic_remainder_nemytskijSlice ha
  exact hasFDerivAt_of_quadratic_remainder (2 * K_der) C_der (p₁ - 2)
    (by positivity) hC_der.le (by linarith) (hrem t ht ξ)

theorem contDiff_one_nemytskijSlice [Fact (1 ≤ ENNReal.ofReal p₁)]
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 1 (nemytskijSlice μ p₁ a t) :=
  contDiff_one_of_hasFDerivAt (hasFDerivAt_nemytskijSlice ha ht)
    (continuous_nemytskijDerSlice_right ha ht)

end SliceAndGrowth

/-! ### Bochner $L^\infty$ Nemytskij Operators $A$ and $D_x A$ (Lemmas A.3 & A.5) -/

section BochnerDefs
variable (T : ℝ) {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) {n : ℕ} (p₁ : ℝ)
  [Fact (1 ≤ ENNReal.ofReal p₁)] (a : ℝ → StateVec n → Θ → ℝ)

/-- Bochner $L^\infty$ Nemytskij operator $A$ (`\label{eq:def_nemytskij_A}`, `main.tex:432`). -/
def nemytskijA (Z : NemytskijDom T Θ μ n p₁) : NemytskijCod T Θ μ :=
  toLpOrZero ⊤ (timeMeasure T) (fun t ↦ nemytskijSlice μ p₁ a t (Z t))

theorem nemytskijA_def (Z : NemytskijDom T Θ μ n p₁) :
    nemytskijA T μ p₁ a Z =
      toLpOrZero ⊤ (timeMeasure T) (fun t ↦ nemytskijSlice μ p₁ a t (Z t)) := by rfl

/-- Bochner $L^\infty$ derivative Nemytskij operator $D_x A$
(`\label{eq:def_nemytskij_der_A}`, `main.tex:441`). -/
def nemytskijDerA (Z : NemytskijDom T Θ μ n p₁) : NemytskijDerCod T Θ μ n p₁ :=
  toLpOrZero ⊤ (timeMeasure T) (fun t ↦ nemytskijDerSlice μ p₁ a t (Z t))

theorem nemytskijDerA_def (Z : NemytskijDom T Θ μ n p₁) :
    nemytskijDerA T μ p₁ a Z =
      toLpOrZero ⊤ (timeMeasure T) (fun t ↦ nemytskijDerSlice μ p₁ a t (Z t)) := by rfl
end BochnerDefs

section BochnerLinf
variable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} {T : ℝ} {μ : Measure Θ} {p₀ p₁ : ℝ}
  [Fact (1 ≤ ENNReal.ofReal p₁)] {a : ℝ → StateVec n → Θ → ℝ}

private theorem lipschitzOn_ball_lpTop_of_slice {E₁ F : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup F] {S : ℝ → E₁ → F} {Op : Lp E₁ ⊤ (timeMeasure T) → Lp F ⊤ (timeMeasure T)}
    (hcoe : ∀ Z, (Op Z : ℝ → F) =ᵐ[timeMeasure T] fun t ↦ S t (Z t)) {R : ℝ}
    (hSlice : ∃ L > 0, ∀ t ∈ Icc 0 T, ∀ ξ ξ' : E₁, ‖ξ‖ ≤ R → ‖ξ'‖ ≤ R →
      ‖S t ξ - S t ξ'‖ ≤ L * ‖ξ - ξ'‖) :
    ∃ L > 0, ∀ Z Z' : Lp E₁ ⊤ (timeMeasure T), ‖Z‖ ≤ R → ‖Z'‖ ≤ R →
      ‖Op Z - Op Z'‖ ≤ L * ‖Z - Z'‖ := by
  obtain ⟨L, hL, hLip⟩ := hSlice
  refine ⟨L, hL, fun Z Z' hZ hZ' ↦ Lp.norm_top_le_of_ae_bound (by positivity) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, Lp.coeFn_sub (Op Z) (Op Z'), hcoe Z, hcoe Z',
    Lp.ae_norm_le_norm_top Z, Lp.ae_norm_le_norm_top Z', Lp.coeFn_sub Z Z',
    Lp.ae_norm_le_norm_top (Z - Z')] with t ht hsub h1 h2 hZt hZ't hZsub hZdiff
  rw [hsub, Pi.sub_apply, h1, h2]
  calc ‖S t (Z t) - S t (Z' t)‖
    _ ≤ L * ‖Z t - Z' t‖ := hLip t ht (Z t) (Z' t) (hZt.trans hZ) (hZ't.trans hZ')
    _ = L * ‖(Z - Z') t‖ := by rw [hZsub, Pi.sub_apply]
    _ ≤ L * ‖Z - Z'‖ := mul_le_mul_of_nonneg_left hZdiff hL.le

theorem memLp_top_nemytskijSlice (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : NemytskijDom T Θ μ n p₁) :
    MemLp (fun t ↦ nemytskijSlice μ p₁ a t (Z t)) ⊤ (timeMeasure T) :=
  memLp_top_timeMeasure_of_continuous_uncurry (continuous_nemytskijSlice_uncurry ha)
    (fun _ hR ↦ lipschitzOn_ball_nemytskijSlice ha hR) Z

theorem coeFn_nemytskijA (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : NemytskijDom T Θ μ n p₁) :
    (nemytskijA T μ p₁ a Z : ℝ → Lp ℝ 1 μ) =ᵐ[timeMeasure T]
      fun t ↦ nemytskijSlice μ p₁ a t (Z t) := by
  rw [nemytskijA_def]; exact coeFn_toLpOrZero (memLp_top_nemytskijSlice ha Z)

/-- Local Lipschitz continuity of the $L^\infty$ Nemytskij operator $A$ on bounded balls
(`\label{lem:lipschitz_nemytskij_A}`, `main.tex:1591-1634`). -/
theorem lipschitzOn_ball_nemytskijA (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {R : ℝ} (hR : 0 < R) :
    ∃ L_A > 0, ∀ Z Z' : NemytskijDom T Θ μ n p₁, ‖Z‖ ≤ R → ‖Z'‖ ≤ R →
      ‖nemytskijA T μ p₁ a Z - nemytskijA T μ p₁ a Z'‖ ≤ L_A * ‖Z - Z'‖ :=
  lipschitzOn_ball_lpTop_of_slice (coeFn_nemytskijA ha) (lipschitzOn_ball_nemytskijSlice ha hR)

theorem continuous_nemytskijA (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    Continuous (nemytskijA T μ p₁ a) :=
  continuous_of_lipschitzOn_balls fun _ hR ↦ lipschitzOn_ball_nemytskijA ha hR

theorem memLp_top_nemytskijDerSlice (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : NemytskijDom T Θ μ n p₁) :
    MemLp (fun t ↦ nemytskijDerSlice μ p₁ a t (Z t)) ⊤ (timeMeasure T) :=
  memLp_top_timeMeasure_of_continuous_uncurry (continuous_nemytskijDerSlice_uncurry ha)
    (fun _ hR ↦ lipschitzOn_ball_nemytskijDerSlice ha hR) Z

theorem coeFn_nemytskijDerA (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : NemytskijDom T Θ μ n p₁) :
    (nemytskijDerA T μ p₁ a Z : ℝ → NemytskijLinSpace Θ μ n p₁) =ᵐ[timeMeasure T]
      fun t ↦ nemytskijDerSlice μ p₁ a t (Z t) := by
  rw [nemytskijDerA_def]; exact coeFn_toLpOrZero (memLp_top_nemytskijDerSlice ha Z)

/-- Local Lipschitz continuity of the $L^\infty$ derivative Nemytskij operator $D_x A$ on
bounded balls (`\label{lem:lipschitz_nemytskij_der_A}`, `main.tex:1655-1722`). -/
theorem lipschitzOn_ball_nemytskijDerA (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {R : ℝ} (hR : 0 < R) :
    ∃ L_derA > 0, ∀ Z Z' : NemytskijDom T Θ μ n p₁, ‖Z‖ ≤ R → ‖Z'‖ ≤ R →
      ‖nemytskijDerA T μ p₁ a Z - nemytskijDerA T μ p₁ a Z'‖ ≤ L_derA * ‖Z - Z'‖ :=
  lipschitzOn_ball_lpTop_of_slice (coeFn_nemytskijDerA ha)
    (lipschitzOn_ball_nemytskijDerSlice ha hR)

theorem continuous_nemytskijDerA (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    Continuous (nemytskijDerA T μ p₁ a) :=
  continuous_of_lipschitzOn_balls fun _ hR ↦ lipschitzOn_ball_nemytskijDerA ha hR
end BochnerLinf

/-! ### Continuous-Path Embedding and $C^0$ Restriction (Lemma A.4 & Remark 6) -/

section ContinuousEmbedding
theorem memLp_top_extendZeroIcc {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (W : C(Icc (0 : ℝ) T, E)) : MemLp (extendZeroIcc T W) ⊤ (timeMeasure T) := by
  by_cases hT : 0 ≤ T
  · have hmeas : AEStronglyMeasurable (extendZeroIcc T W) (timeMeasure T) := by
      refine (W.continuous.Icc_extend' (h := hT)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [IccExtend_of_mem hT W ht, extendZeroIcc_of_mem W ht]
    exact memLp_top_of_bound hmeas ‖W‖ (Eventually.of_forall (norm_extendZeroIcc_le T W))
  · have hμ0 : timeMeasure T = 0 := by
      change volume.restrict (Icc 0 T) = 0; rw [Icc_eq_empty hT, Measure.restrict_empty]
    rw [hμ0]; exact memLp_top_of_bound (aestronglyMeasurable_zero_measure _) 0 (by simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical continuous linear embedding $C^0([0, T], E) \hookrightarrow L^\infty([0, T], E)$
via `extendZeroIcc` (`\label{rmk:restriction_Nem}`). -/
def continuousToLinfCLM (T : ℝ) : C(Icc (0 : ℝ) T, E) →L[ℝ] Lp E ⊤ (timeMeasure T) :=
  LinearMap.mkContinuous
    { toFun := fun W ↦ (memLp_top_extendZeroIcc T W).toLp (extendZeroIcc T W)
      map_add' := fun W₁ W₂ ↦ by
        rw [← MemLp.toLp_add]
        exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Eventually.of_forall (extendZeroIcc_add T W₁ W₂))
      map_smul' := fun c W ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Eventually.of_forall (extendZeroIcc_smul T c W)) }
    1 (fun W ↦ by
      rw [one_mul]; refine Lp.norm_top_le_of_ae_bound (norm_nonneg W) ?_
      filter_upwards [(memLp_top_extendZeroIcc T W).coeFn_toLp] with t ht
      exact ht ▸ norm_extendZeroIcc_le T W t)

theorem continuousToLinfCLM_def (T : ℝ) (W : C(Icc (0 : ℝ) T, E)) :
    continuousToLinfCLM T W = (memLp_top_extendZeroIcc T W).toLp (extendZeroIcc T W) := by rfl

theorem coeFn_continuousToLinfCLM (T : ℝ) (W : C(Icc (0 : ℝ) T, E)) :
    (continuousToLinfCLM T W : ℝ → E) =ᵐ[timeMeasure T] extendZeroIcc T W :=
  (memLp_top_extendZeroIcc T W).coeFn_toLp

theorem norm_continuousToLinfCLM_le (T : ℝ) : ‖continuousToLinfCLM (E := E) T‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_continuousToLinfCLM_apply_le (T : ℝ) (W : C(Icc (0 : ℝ) T, E)) :
    ‖continuousToLinfCLM T W‖ ≤ ‖W‖ :=
  (ContinuousLinearMap.le_opNorm _ W).trans
    ((mul_le_mul_of_nonneg_right (norm_continuousToLinfCLM_le T) (norm_nonneg W)).trans_eq
      (one_mul _))

/-- Isometric norm preservation $\|W\|_{L^\infty([0, T], E)} = \|W\|_{C^0([0, T], E)}$ for
$0 < T$. -/
theorem norm_continuousToLinfCLM_apply_eq {T : ℝ} (hT : 0 < T) (W : C(Icc (0 : ℝ) T, E)) :
    ‖continuousToLinfCLM T W‖ = ‖W‖ := by
  refine le_antisymm (norm_continuousToLinfCLM_apply_le T W) ?_
  rw [ContinuousMap.norm_le W (norm_nonneg _)]; intro x; by_contra! hlt
  set c := ‖continuousToLinfCLM T W‖
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((W.continuous.Icc_extend' (h := hT.le)).norm.continuousAt (x := x.1))
    (‖W x‖ - c) (sub_pos.mpr hlt)
  set a := max 0 (x.1 - δ / 2); set b := min T (x.1 + δ / 2)
  have hx0 : 0 ≤ x.1 := x.2.1; have hxT : x.1 ≤ T := x.2.2
  have hab : a < b := max_lt (lt_min hT (by linarith)) (lt_min (by linarith) (by linarith))
  have hsub_Icc : Ioo a b ⊆ Icc 0 T := fun t ht ↦
    ⟨(le_max_left 0 _).trans ht.1.le, ht.2.le.trans (min_le_left T _)⟩
  have hgt_on : ∀ t ∈ Ioo a b, c < ‖extendZeroIcc T W t‖ := fun t ht ↦ by
    have hdist : dist t x.1 < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 _).trans_lt ht.1],
        by linarith [ht.2.trans_le (min_le_right T _)]⟩
    have hclose := hball hdist
    rw [Real.dist_eq, IccExtend_of_mem hT.le W (hsub_Icc ht),
      IccExtend_of_mem hT.le W x.2] at hclose
    rw [extendZeroIcc_of_mem W (hsub_Icc ht)]
    have hlow := (abs_lt.mp hclose).1
    rw [show (⟨x.1, x.2⟩ : Icc (0 : ℝ) T) = x from Subtype.ext rfl] at hlow; linarith
  have hae_le : ∀ᵐ t ∂timeMeasure T, ‖extendZeroIcc T W t‖ ≤ c := by
    filter_upwards [coeFn_continuousToLinfCLM T W, Lp.ae_norm_le_norm_top (continuousToLinfCLM T W)]
      with t h1 h2; rwa [← h1]
  have hfalse_ae : ∀ᵐ t ∂volume.restrict (Ioo a b), False := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub_Icc hae_le] with t ht hle
    exact (hgt_on t ht).not_ge hle
  have hvol_zero : volume (Ioo a b) = 0 := by
    simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using
      ae_iff.mp hfalse_ae
  have hvol_pos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hvol_pos.ne' hvol_zero
end ContinuousEmbedding

section ContDefs
variable (T : ℝ) {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) {n : ℕ} (p₁ : ℝ)
  [Fact (1 ≤ ENNReal.ofReal p₁)] (a : ℝ → StateVec n → Θ → ℝ)

/-- Continuous-path restriction $A_{C^0}$ (`\label{lem:cont2cont_nemytskij_A}`,
`\label{rmk:restriction_Nem}`). -/
def nemytskijACont (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) : C(Icc (0 : ℝ) T, Lp ℝ 1 μ) :=
  let _ := Classical.propDecidable
  if hcont : Continuous (fun t : Icc (0 : ℝ) T ↦ nemytskijSlice μ p₁ a t.1 (Z t)) then
    ⟨fun t ↦ nemytskijSlice μ p₁ a t.1 (Z t), hcont⟩ else 0

theorem nemytskijACont_def (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) :
    nemytskijACont T μ p₁ a Z =
      (let _ := Classical.propDecidable
      if hcont : Continuous (fun t : Icc (0 : ℝ) T ↦ nemytskijSlice μ p₁ a t.1 (Z t)) then
        ⟨fun t ↦ nemytskijSlice μ p₁ a t.1 (Z t), hcont⟩ else 0) := by rfl

/-- Continuous-path derivative Nemytskij operator $D_x A_{C^0}$. -/
def nemytskijDerACont (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) :
    C(Icc (0 : ℝ) T, NemytskijLinSpace Θ μ n p₁) :=
  let _ := Classical.propDecidable
  if hcont : Continuous (fun t : Icc (0 : ℝ) T ↦ nemytskijDerSlice μ p₁ a t.1 (Z t)) then
    ⟨fun t ↦ nemytskijDerSlice μ p₁ a t.1 (Z t), hcont⟩ else 0

theorem nemytskijDerACont_def (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) :
    nemytskijDerACont T μ p₁ a Z =
      (let _ := Classical.propDecidable
      if hcont : Continuous (fun t : Icc (0 : ℝ) T ↦ nemytskijDerSlice μ p₁ a t.1 (Z t)) then
        ⟨fun t ↦ nemytskijDerSlice μ p₁ a t.1 (Z t), hcont⟩ else 0) := by rfl
end ContDefs

section ContRestriction
variable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} {T : ℝ} {μ : Measure Θ} {p₀ p₁ : ℝ}
  [Fact (1 ≤ ENNReal.ofReal p₁)] {a : ℝ → StateVec n → Θ → ℝ}

private theorem lipschitzOn_ball_cont_of_slice {E₁ F : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup F] {S : ℝ → E₁ → F} {Op : C(Icc (0 : ℝ) T, E₁) → C(Icc (0 : ℝ) T, F)}
    (happ : ∀ Z t, Op Z t = S t.1 (Z t)) {R : ℝ}
    (hSlice : ∃ L > 0, ∀ t ∈ Icc 0 T, ∀ ξ ξ' : E₁, ‖ξ‖ ≤ R → ‖ξ'‖ ≤ R →
      ‖S t ξ - S t ξ'‖ ≤ L * ‖ξ - ξ'‖) :
    ∃ L > 0, ∀ Z Z' : C(Icc (0 : ℝ) T, E₁), ‖Z‖ ≤ R → ‖Z'‖ ≤ R →
      ‖Op Z - Op Z'‖ ≤ L * ‖Z - Z'‖ := by
  obtain ⟨L, hL, hLip⟩ := hSlice
  refine ⟨L, hL, fun Z Z' hZ hZ' ↦ ?_⟩
  rw [ContinuousMap.norm_le _ (by positivity)]; intro t; rw [ContinuousMap.sub_apply, happ, happ]
  exact (hLip t.1 t.2 (Z t) (Z' t) ((Z.norm_coe_le_norm t).trans hZ)
    ((Z'.norm_coe_le_norm t).trans hZ')).trans
    (mul_le_mul_of_nonneg_left ((Z - Z').norm_coe_le_norm t) hL.le)

theorem nemytskijACont_apply (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) (t : Icc (0 : ℝ) T) :
    nemytskijACont T μ p₁ a Z t = nemytskijSlice μ p₁ a t.1 (Z t) := by
  rw [nemytskijACont_def]
  exact dite_continuous_mk_apply
    ((continuous_nemytskijSlice_uncurry ha).comp (continuous_id.prodMk Z.continuous)) t

/-- Restriction compatibility between continuous-path and $L^\infty$ Nemytskij evaluations
(`\label{lem:cont2cont_nemytskij_A}`, `\label{rmk:restriction_Nem}`). -/
theorem continuousToLinfCLM_nemytskijACont (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) :
    continuousToLinfCLM T (nemytskijACont T μ p₁ a Z) =
      nemytskijA T μ p₁ a (continuousToLinfCLM T Z) := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    coeFn_continuousToLinfCLM T (nemytskijACont T μ p₁ a Z),
    coeFn_nemytskijA ha (continuousToLinfCLM T Z), coeFn_continuousToLinfCLM T Z] with t ht h1 h2 h3
  rw [h1, extendZeroIcc_of_mem _ ht, nemytskijACont_apply ha Z ⟨t, ht⟩, h2, h3,
    extendZeroIcc_of_mem _ ht]

theorem lipschitzOn_ball_nemytskijACont (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {R : ℝ} (hR : 0 < R) :
    ∃ L_A > 0, ∀ Z Z' : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁), ‖Z‖ ≤ R → ‖Z'‖ ≤ R →
      ‖nemytskijACont T μ p₁ a Z - nemytskijACont T μ p₁ a Z'‖ ≤ L_A * ‖Z - Z'‖ :=
  lipschitzOn_ball_cont_of_slice (nemytskijACont_apply ha) (lipschitzOn_ball_nemytskijSlice ha hR)

theorem continuous_nemytskijACont (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    Continuous (nemytskijACont T μ p₁ a) :=
  continuous_of_lipschitzOn_balls fun _ hR ↦ lipschitzOn_ball_nemytskijACont ha hR

theorem nemytskijDerACont_apply (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) (t : Icc (0 : ℝ) T) :
    nemytskijDerACont T μ p₁ a Z t = nemytskijDerSlice μ p₁ a t.1 (Z t) := by
  rw [nemytskijDerACont_def]
  exact dite_continuous_mk_apply
    ((continuous_nemytskijDerSlice_uncurry ha).comp (continuous_id.prodMk Z.continuous)) t

theorem continuousToLinfCLM_nemytskijDerACont (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) :
    continuousToLinfCLM T (nemytskijDerACont T μ p₁ a Z) =
      nemytskijDerA T μ p₁ a (continuousToLinfCLM T Z) := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    coeFn_continuousToLinfCLM T (nemytskijDerACont T μ p₁ a Z),
    coeFn_nemytskijDerA ha (continuousToLinfCLM T Z),
    coeFn_continuousToLinfCLM T Z] with t ht h1 h2 h3
  rw [h1, extendZeroIcc_of_mem _ ht, nemytskijDerACont_apply ha Z ⟨t, ht⟩, h2, h3,
    extendZeroIcc_of_mem _ ht]

theorem lipschitzOn_ball_nemytskijDerACont (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {R : ℝ} (hR : 0 < R) :
    ∃ L_derA > 0, ∀ Z Z' : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁), ‖Z‖ ≤ R → ‖Z'‖ ≤ R →
      ‖nemytskijDerACont T μ p₁ a Z - nemytskijDerACont T μ p₁ a Z'‖ ≤ L_derA * ‖Z - Z'‖ :=
  lipschitzOn_ball_cont_of_slice (nemytskijDerACont_apply ha)
    (lipschitzOn_ball_nemytskijDerSlice ha hR)

theorem continuous_nemytskijDerACont (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    Continuous (nemytskijDerACont T μ p₁ a) :=
  continuous_of_lipschitzOn_balls fun _ hR ↦ lipschitzOn_ball_nemytskijDerACont ha hR
end ContRestriction

/-! ### Continuous Fréchet Differentiability of $A$ and $A_{C^0}$ (Proposition 3.1) -/

section LpTopEval
variable {α E F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure α}

theorem memLp_top_apply_lpTop (D : Lp (E →L[ℝ] F) ⊤ ν) (ζ : Lp E ⊤ ν) :
    MemLp (fun t ↦ D t (ζ t)) ⊤ ν := by
  have hmeas : AEStronglyMeasurable (fun t ↦ D t (ζ t)) ν :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable D).prodMk (Lp.aestronglyMeasurable ζ))
  refine memLp_top_of_bound hmeas (‖D‖ * ‖ζ‖) ?_
  filter_upwards [Lp.ae_norm_le_norm_top D, Lp.ae_norm_le_norm_top ζ] with t hDt hζt
  exact (ContinuousLinearMap.le_opNorm (D t) (ζ t)).trans
    (mul_le_mul hDt hζt (norm_nonneg _) (norm_nonneg D))

/-- Pointwise-in-time action of an $L^\infty$ operator field as a continuous linear operator. -/
def lpTopEvalCLM (D : Lp (E →L[ℝ] F) ⊤ ν) : Lp E ⊤ ν →L[ℝ] Lp F ⊤ ν :=
  LinearMap.mkContinuous
    { toFun := fun ζ ↦ (memLp_top_apply_lpTop D ζ).toLp (fun t ↦ D t (ζ t))
      map_add' := fun ζ₁ ζ₂ ↦ by
        rw [← MemLp.toLp_add]; refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
        filter_upwards [Lp.coeFn_add ζ₁ ζ₂] with t ht
        change D t ((ζ₁ + ζ₂ : Lp E ⊤ ν) t) = D t (ζ₁ t) + D t (ζ₂ t)
        rw [ht, Pi.add_apply, map_add]
      map_smul' := fun c ζ ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
        filter_upwards [Lp.coeFn_smul c ζ] with t ht
        change D t ((c • ζ : Lp E ⊤ ν) t) = c • D t (ζ t)
        rw [ht, Pi.smul_apply, map_smul] }
    ‖D‖ (fun ζ ↦ by
      refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
      filter_upwards [(memLp_top_apply_lpTop D ζ).coeFn_toLp,
        Lp.ae_norm_le_norm_top D, Lp.ae_norm_le_norm_top ζ] with t ht hDt hζt
      exact ht ▸ (ContinuousLinearMap.le_opNorm (D t) (ζ t)).trans
        (mul_le_mul hDt hζt (norm_nonneg _) (norm_nonneg D)))

theorem lpTopEvalCLM_def (D : Lp (E →L[ℝ] F) ⊤ ν) (ζ : Lp E ⊤ ν) :
    lpTopEvalCLM D ζ = (memLp_top_apply_lpTop D ζ).toLp (fun t ↦ D t (ζ t)) := by rfl

theorem coeFn_lpTopEvalCLM_apply (D : Lp (E →L[ℝ] F) ⊤ ν) (ζ : Lp E ⊤ ν) :
    (lpTopEvalCLM D ζ : α → F) =ᵐ[ν] fun t ↦ D t (ζ t) :=
  (memLp_top_apply_lpTop D ζ).coeFn_toLp

theorem norm_lpTopEvalCLM_sub_le (D₁ D₂ : Lp (E →L[ℝ] F) ⊤ ν) :
    ‖lpTopEvalCLM D₁ - lpTopEvalCLM D₂‖ ≤ ‖D₁ - D₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ζ ↦ ?_
  change ‖lpTopEvalCLM D₁ ζ - lpTopEvalCLM D₂ ζ‖ ≤ ‖D₁ - D₂‖ * ‖ζ‖
  refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (lpTopEvalCLM D₁ ζ) (lpTopEvalCLM D₂ ζ),
    coeFn_lpTopEvalCLM_apply D₁ ζ, coeFn_lpTopEvalCLM_apply D₂ ζ,
    Lp.coeFn_sub D₁ D₂, Lp.ae_norm_le_norm_top (D₁ - D₂), Lp.ae_norm_le_norm_top ζ]
    with t hsub h1 h2 hDsub hDnorm hζnorm
  have hDapp : D₁ t (ζ t) - D₂ t (ζ t) = ((D₁ - D₂) t) (ζ t) := by rw [hDsub]; rfl
  rw [hsub, Pi.sub_apply, h1, h2, hDapp]
  exact (ContinuousLinearMap.le_opNorm ((D₁ - D₂) t) (ζ t)).trans
    (mul_le_mul hDnorm hζnorm (norm_nonneg _) (norm_nonneg _))
end LpTopEval

section ContEval
variable {T : ℝ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise-in-time action of a continuous operator path as a continuous linear operator. -/
def contEvalCLM (D : C(Icc (0 : ℝ) T, E →L[ℝ] F)) :
    C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, F) :=
  LinearMap.mkContinuous
    { toFun := fun ζ ↦ ⟨fun t ↦ D t (ζ t), D.continuous.clm_apply ζ.continuous⟩
      map_add' := fun ζ₁ ζ₂ ↦ by ext t; simp
      map_smul' := fun c ζ ↦ by ext t; simp }
    ‖D‖ (fun ζ ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]
      exact fun t ↦ (ContinuousLinearMap.le_opNorm (D t) (ζ t)).trans
        (mul_le_mul (D.norm_coe_le_norm t) (ζ.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg D)))

theorem contEvalCLM_def (D : C(Icc (0 : ℝ) T, E →L[ℝ] F)) (ζ : C(Icc (0 : ℝ) T, E)) :
    contEvalCLM D ζ = ⟨fun t ↦ D t (ζ t), D.continuous.clm_apply ζ.continuous⟩ := by rfl

@[simp, grind =] theorem contEvalCLM_apply (D : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (ζ : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) : contEvalCLM D ζ t = D t (ζ t) := by rfl

theorem norm_contEvalCLM_sub_le (D₁ D₂ : C(Icc (0 : ℝ) T, E →L[ℝ] F)) :
    ‖contEvalCLM D₁ - contEvalCLM D₂‖ ≤ ‖D₁ - D₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ζ ↦ ?_
  rw [ContinuousMap.norm_le _ (by positivity)]; intro t
  change ‖((D₁ - D₂) t) (ζ t)‖ ≤ ‖D₁ - D₂‖ * ‖ζ‖
  exact (ContinuousLinearMap.le_opNorm ((D₁ - D₂) t) (ζ t)).trans
    (mul_le_mul ((D₁ - D₂).norm_coe_le_norm t) (ζ.norm_coe_le_norm t)
      (norm_nonneg _) (norm_nonneg _))
end ContEval

section FDerivDefs
variable (T : ℝ) {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) {n : ℕ} (p₁ : ℝ)
  [Fact (1 ≤ ENNReal.ofReal p₁)] (a : ℝ → StateVec n → Θ → ℝ)

/-- Lifted Fréchet derivative operator $A'(Z)$ (`\label{prop:diff_nemytskij_A}`). -/
def nemytskijFDeriv (Z : NemytskijDom T Θ μ n p₁) :
    NemytskijDom T Θ μ n p₁ →L[ℝ] NemytskijCod T Θ μ :=
  lpTopEvalCLM (nemytskijDerA T μ p₁ a Z)

theorem nemytskijFDeriv_def (Z : NemytskijDom T Θ μ n p₁) :
    nemytskijFDeriv T μ p₁ a Z = lpTopEvalCLM (nemytskijDerA T μ p₁ a Z) := by rfl

/-- Continuous-path lifted Fréchet derivative operator $A_{C^0}'(Z)$. -/
def nemytskijFDerivCont (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) :
    C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁) →L[ℝ] C(Icc (0 : ℝ) T, Lp ℝ 1 μ) :=
  contEvalCLM (nemytskijDerACont T μ p₁ a Z)

theorem nemytskijFDerivCont_def (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) :
    nemytskijFDerivCont T μ p₁ a Z = contEvalCLM (nemytskijDerACont T μ p₁ a Z) := by rfl

@[simp, grind =] theorem nemytskijFDerivCont_apply_derACont
    (Z ζ : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) (t : Icc (0 : ℝ) T) :
    nemytskijFDerivCont T μ p₁ a Z ζ t = nemytskijDerACont T μ p₁ a Z t (ζ t) := by rfl
end FDerivDefs

section FrechetDiff
variable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} {T : ℝ} {μ : Measure Θ} {p₀ p₁ : ℝ}
  [Fact (1 ≤ ENNReal.ofReal p₁)] {a : ℝ → StateVec n → Θ → ℝ}

theorem coeFn_nemytskijFDeriv_apply (Z ζ : NemytskijDom T Θ μ n p₁) :
    (nemytskijFDeriv T μ p₁ a Z ζ : ℝ → Lp ℝ 1 μ) =ᵐ[timeMeasure T]
      fun t ↦ (nemytskijDerA T μ p₁ a Z t) (ζ t) :=
  coeFn_lpTopEvalCLM_apply (nemytskijDerA T μ p₁ a Z) ζ

theorem coeFn_nemytskijFDeriv_apply_slice (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z ζ : NemytskijDom T Θ μ n p₁) :
    (nemytskijFDeriv T μ p₁ a Z ζ : ℝ → Lp ℝ 1 μ) =ᵐ[timeMeasure T]
      fun t ↦ nemytskijDerSlice μ p₁ a t (Z t) (ζ t) := by
  filter_upwards [coeFn_nemytskijFDeriv_apply Z ζ, coeFn_nemytskijDerA ha Z] with t h1 h2
  rw [h1, h2]

/-- Fréchet differentiability of the $L^\infty$ Nemytskij operator $A$
(`\label{prop:diff_nemytskij_A}`, `main.tex:464-506`). -/
theorem hasFDerivAt_nemytskijA (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : NemytskijDom T Θ μ n p₁) :
    HasFDerivAt (nemytskijA T μ p₁ a) (nemytskijFDeriv T μ p₁ a Z) Z := by
  have hp₁ : 2 < p₁ := by rw [admissibleIntegrandAssumptions_iff] at ha; exact ha.2.1
  obtain ⟨C_der, K_der, hC_der, hK_der, hrem⟩ := exists_quadratic_remainder_nemytskijSlice ha
  refine hasFDerivAt_of_quadratic_remainder (2 * K_der) C_der (p₁ - 2)
    (by positivity) hC_der.le (by linarith) fun ζ ↦ Lp.norm_top_le_of_ae_bound (by positivity) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    Lp.coeFn_sub (nemytskijA T μ p₁ a (Z + ζ) - nemytskijA T μ p₁ a Z)
      (nemytskijFDeriv T μ p₁ a Z ζ),
    Lp.coeFn_sub (nemytskijA T μ p₁ a (Z + ζ)) (nemytskijA T μ p₁ a Z),
    coeFn_nemytskijA ha (Z + ζ), coeFn_nemytskijA ha Z,
    coeFn_nemytskijFDeriv_apply_slice ha Z ζ, Lp.coeFn_add Z ζ,
    Lp.ae_norm_le_norm_top Z, Lp.ae_norm_le_norm_top ζ] with t ht h1 h2 h3 h4 h5 hadd hZt hζt
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, hadd, Pi.add_apply]
  refine (hrem t ht (Z t) (ζ t)).trans (mul_le_mul ?_
    (sq_le_sq' (by linarith [norm_nonneg (ζ t)]) hζt) (sq_nonneg _) (by positivity))
  nlinarith [Real.rpow_le_rpow (by positivity) (add_le_add hZt hζt) (by linarith : 0 ≤ p₁ - 2),
    Real.rpow_le_rpow (norm_nonneg _) hZt (by linarith : 0 ≤ p₁ - 2)]

theorem fderiv_nemytskijA (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : NemytskijDom T Θ μ n p₁) :
    fderiv ℝ (nemytskijA T μ p₁ a) Z = nemytskijFDeriv T μ p₁ a Z :=
  (hasFDerivAt_nemytskijA ha Z).fderiv

/-- Continuous Fréchet differentiability ($C^1$) of $A$ (`\label{prop:diff_nemytskij_A}`,
`main.tex:465`). -/
theorem contDiff_one_nemytskijA (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    ContDiff ℝ 1 (nemytskijA T μ p₁ a) := by
  refine contDiff_one_of_hasFDerivAt (hasFDerivAt_nemytskijA ha)
    (continuous_of_lipschitzOn_balls fun R hR ↦ ?_)
  obtain ⟨L, hL, hLip⟩ := lipschitzOn_ball_nemytskijDerA ha hR
  exact ⟨L, hL, fun Z Z' hZ hZ' ↦ (norm_lpTopEvalCLM_sub_le _ _).trans (hLip Z Z' hZ hZ')⟩

theorem nemytskijFDerivCont_apply (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z ζ : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) (t : Icc (0 : ℝ) T) :
    nemytskijFDerivCont T μ p₁ a Z ζ t = nemytskijDerSlice μ p₁ a t.1 (Z t) (ζ t) := by
  rw [nemytskijFDerivCont_apply_derACont, nemytskijDerACont_apply ha]

theorem continuousToLinfCLM_nemytskijFDerivCont_apply
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z ζ : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) :
    continuousToLinfCLM T (nemytskijFDerivCont T μ p₁ a Z ζ) =
      nemytskijFDeriv T μ p₁ a (continuousToLinfCLM T Z) (continuousToLinfCLM T ζ) := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    coeFn_continuousToLinfCLM T (nemytskijFDerivCont T μ p₁ a Z ζ),
    coeFn_nemytskijFDeriv_apply_slice ha (continuousToLinfCLM T Z) (continuousToLinfCLM T ζ),
    coeFn_continuousToLinfCLM T Z, coeFn_continuousToLinfCLM T ζ] with t ht h1 h2 hZ hζ
  rw [h1, extendZeroIcc_of_mem _ ht, nemytskijFDerivCont_apply ha Z ζ ⟨t, ht⟩,
    h2, hZ, hζ, extendZeroIcc_of_mem _ ht, extendZeroIcc_of_mem _ ht]

/-- Continuous-path Fréchet differentiability of $A_{C^0}$ (`\label{prop:diff_nemytskij_A}`,
`\label{rmk:restriction_Nem}`). -/
theorem hasFDerivAt_nemytskijACont (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) :
    HasFDerivAt (nemytskijACont T μ p₁ a) (nemytskijFDerivCont T μ p₁ a Z) Z := by
  have hp₁ : 2 < p₁ := by rw [admissibleIntegrandAssumptions_iff] at ha; exact ha.2.1
  obtain ⟨C_der, K_der, hC_der, hK_der, hrem⟩ := exists_quadratic_remainder_nemytskijSlice ha
  refine hasFDerivAt_of_quadratic_remainder (2 * K_der) C_der (p₁ - 2)
    (by positivity) hC_der.le (by linarith) fun ζ ↦ ?_
  rw [ContinuousMap.norm_le _ (by positivity)]; intro t
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply,
    nemytskijACont_apply ha, nemytskijFDerivCont_apply ha]
  have hZt : ‖Z t‖ ≤ ‖Z‖ := Z.norm_coe_le_norm t
  have hζt : ‖ζ t‖ ≤ ‖ζ‖ := ζ.norm_coe_le_norm t
  refine (hrem t.1 t.2 (Z t) (ζ t)).trans (mul_le_mul ?_
    (sq_le_sq' (by linarith [norm_nonneg (ζ t)]) hζt) (sq_nonneg _) (by positivity))
  nlinarith [Real.rpow_le_rpow (by positivity) (add_le_add hZt hζt) (by linarith : 0 ≤ p₁ - 2),
    Real.rpow_le_rpow (norm_nonneg _) hZt (by linarith : 0 ≤ p₁ - 2)]

theorem fderiv_nemytskijACont (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (Z : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁)) :
    fderiv ℝ (nemytskijACont T μ p₁ a) Z = nemytskijFDerivCont T μ p₁ a Z :=
  (hasFDerivAt_nemytskijACont ha Z).fderiv

/-- Continuous Fréchet differentiability ($C^1$) of $A_{C^0}$. -/
theorem contDiff_one_nemytskijACont (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) :
    ContDiff ℝ 1 (nemytskijACont T μ p₁ a) := by
  refine contDiff_one_of_hasFDerivAt (hasFDerivAt_nemytskijACont ha)
    (continuous_of_lipschitzOn_balls fun R hR ↦ ?_)
  obtain ⟨L, hL, hLip⟩ := lipschitzOn_ball_nemytskijDerACont ha hR
  exact ⟨L, hL, fun Z Z' hZ hZ' ↦ (norm_contEvalCLM_sub_le _ _).trans (hLip Z Z' hZ hZ')⟩
end FrechetDiff

end Papers.arxiv_2605_02791
