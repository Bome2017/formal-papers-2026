module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.AQuTeBounds
public import Papers.arxiv_2608_18391.EstimatorConsistency
public import Papers.arxiv_2608_18391.LowerBound
public import Papers.arxiv_2608_18391.ThresholdStability
public import Papers.arxiv_2608_18391.GaussianWitness

import all Papers.arxiv_2608_18391.Method
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Asymptotic Optimality of AQuTe-CUSUM (`thm:wadd`)

This module formalizes Step 2 (`eq:expansion` and `eq:expansion2`), the elementary Chebyshev
block-renewal expectation bound, Theorem `thm:wadd` (`eq:th1`), the combined first-order
asymptotic optimality theorem (`thm:lower` + `lem:arl` + `thm:wadd`), and the concrete
joint Gaussian witness instantiation from Liyan Xie and Martina Cardone,
*Quickest Change Detection in Parametric Models With 1-Bit Measurements* (`arXiv:2608.18391v1`).

## Main declarations

- `Papers.arxiv_2608_18391.condExp_aquteLLR_eq_oneBitKL_sub_klDistance`: one-step
  `ℱ_s`-conditional expectation identity `P[ℓ_{s+1} | ℱ_s] = KL(θ₁, τ_s) - D(θ₁, θ̂_s; τ_s)`
  (`eq:expansion`).
- `Papers.arxiv_2608_18391.condExp_aquteLLR_lag_bounds`: `w`-lagged conditional expectation
  bounds `KL_M - C' / w ≤ P[ℓ_{s+1} | ℱ_{s-w}] ≤ KL_M` (`eq:expansion2`).
- `Papers.arxiv_2608_18391.aqute_wadd_upper_bound_of_llr_lag_bounds`: general asymptotic
  `WADD` upper bound from uniform LLR bounds and lagged conditional-drift lower bounds.
- `Papers.arxiv_2608_18391.aqute_wadd_upper_bound_asymptotic`: Theorem `thm:wadd` (`eq:th1`),
  asymptotic upper bound `WADD(π, T) ≤ ((1 + ε) * log γ) / KL_M`.
- `Papers.arxiv_2608_18391.aqute_first_order_asymptotic_optimality`: combined first-order
  asymptotic optimality uniting `lem:arl`, `thm:lower`, and `thm:wadd`.
- `Papers.arxiv_2608_18391.gaussian_joint_aqute_optimality`: joint instantiation on the
  unit-variance Gaussian location family `N(θ, 1)` on `[3/2, 17/10]`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult`, Proof of Theorem `thm:wadd`, Step 2 (`eq:expansion`, `eq:expansion2`,
  `eq:th1`, `ITW_Final_Final.tex:603-708`).
- Section `sec:Gaussian`: concrete Gaussian witness optimality.

## Formalization notes

See `Papers/arxiv_2608_18391/README.md` (`## Formalization Notes`) regarding `lem:worst-case`;
all results in this module are proved under standard Lean axioms.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. Step 2a-to-LLR Bridge (`eq:expansion`, `eq:expansion2`) -/

private lemma aquteLLR_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteLLR P_X Θ₁ θ₀ w hle init n ω =
      Real.log (bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)
          (aquteEst P_X Θ₁ θ₀ w hle init n ω)
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) /
        bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) θ₀
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)) := rfl

private lemma aquteEst_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteEst P_X Θ₁ θ₀ w hle init n ω =
      aquteMLE P_X Θ₁ w
        (fun i ↦ threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω)
        (fun i ↦ bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω) := rfl

private lemma aquteEst_mem_A1_A3 (P_X : ℝ → Measure ℝ) {Θ₁ : Set ℝ} (θ₀ θ₁ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (n : ℕ) (ω : ℕ → ℝ) :
    aquteEst P_X Θ₁ θ₀ w hle init n ω ∈ Θ₁ := by
  obtain ⟨hΘ₁, hθ₁⟩ := hA1; obtain ⟨U, _, hU, hcd⟩ := hA2; obtain ⟨δ, hδ, hbd⟩ := hA3
  exact aquteEst_mem P_X θ₀ w hle init hΘ₁ ⟨θ₁, interior_subset hθ₁⟩
    (fun τ hτ ↦ hcd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun θ hθ ↦ hU ⟨hθ, hτ⟩)
    (fun θ hθ τ hτ ↦ ⟨lt_of_lt_of_le hδ.1 (hbd θ hθ τ hτ).1,
      lt_of_le_of_lt (hbd θ hθ τ hτ).2 (by linarith [hδ.1])⟩) n ω

private noncomputable def aquteEstPrefixFun' (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (hn : w ≤ n) (hist : Fin n → ℤ) : ℝ :=
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  aquteMLE P_X Θ₁ w (fun i ↦ π.step (n - w + i.1) (fun j ↦ hist ⟨j.1, by omega⟩))
    (fun i ↦ hist ⟨n - w + i.1, by omega⟩)

private lemma aquteEst_eq_comp_bitPrefix' (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (hn : w ≤ n) :
    aquteEst P_X Θ₁ θ₀ w hle init n = fun ω ↦ aquteEstPrefixFun' P_X Θ₁ θ₀ w hle init hn
      (bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init) ω n) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  ext ω; rw [aquteEst_eq, aquteEstPrefixFun']
  refine congrArg₂ (aquteMLE P_X Θ₁ w) (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [threshSeq_def]
    exact congrArg (π.step (n - w + i.1)) <| funext fun j ↦
      (bitPrefix_apply π ω (n - w + i.1) j).trans (bitPrefix_apply π ω n ⟨j.1, by omega⟩).symm
  · exact (bitPrefix_apply π ω n ⟨n - w + i.1, by omega⟩).symm

private lemma abs_log_bitProb_div_le (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ)
    (θ₀ θ₁ τ_min τ_max : ℝ)
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (h0_cont : ContinuousOn (cdf (P_X θ₀)) (Set.Icc τ_min τ_max))
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max)
    (w : ℕ) (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max) (s : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ b : ℤ, b = 1 ∨ b = -1 → ∀ ω : ℕ → ℝ,
      |Real.log (bitProb P_X b (aquteEst P_X Θ₁ θ₀ w hle init s ω)
        (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) s ω) /
        bitProb P_X b θ₀ (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) s ω))| ≤ M := by
  obtain ⟨τ_lo, hτ_lo, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨τ_min, le_rfl, hle⟩ h0_cont
  obtain ⟨τ_hi, hτ_hi, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨τ_min, le_rfl, hle⟩ h0_cont
  let δ₀ : ℝ := min (cdf (P_X θ₀) τ_lo) (1 - cdf (P_X θ₀) τ_hi)
  have hδ₀ : 0 < δ₀ := lt_min (h0 τ_lo hτ_lo).1 (sub_pos.mpr (h0 τ_hi hτ_hi).2)
  obtain ⟨δ, hδ, hbounds⟩ := hA3
  refine ⟨max |Real.log δ| |Real.log δ₀| + 1, by positivity, fun b hb ω ↦ ?_⟩
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let θh := aquteEst P_X Θ₁ θ₀ w hle init s ω; let τ := threshSeq π s ω
  have hθh := aquteEst_mem_A1_A3 P_X θ₀ θ₁ w hle init hA1 hA2 ⟨δ, hδ, hbounds⟩ s ω
  have hτ := threshSeq_mem_Icc π s ω
  have hp_lo : δ ≤ bitProb P_X b θh τ := by
    rcases hbounds θh hθh τ hτ with ⟨h1, h2⟩
    rcases hb with rfl | rfl <;> [simpa using h1; simpa using le_sub_comm.mpr h2]
  have hq_lo : δ₀ ≤ bitProb P_X b θ₀ τ := by
    rcases hb with rfl | rfl
    · rw [bitProb_one]; exact (min_le_left _ _).trans (hmin hτ)
    · rw [bitProb_neg_one]; exact (min_le_right _ _).trans (sub_le_sub_left (hmax hτ) 1)
  have hq_pos : 0 < bitProb P_X b θ₀ τ := lt_of_lt_of_le hδ₀ hq_lo
  have hdiv_lo : δ ≤ bitProb P_X b θh τ / bitProb P_X b θ₀ τ := (le_div_iff₀ hq_pos).mpr <|
    (mul_le_mul_of_nonneg_left (bitProb_le_one P_X b θ₀ τ) hδ.1.le).trans (by simpa using hp_lo)
  have hlog_hi : Real.log (bitProb P_X b θh τ / bitProb P_X b θ₀ τ) ≤ -Real.log δ₀ := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (div_pos (lt_of_lt_of_le hδ.1 hp_lo) hq_pos)
      (div_le_div₀ zero_le_one (bitProb_le_one P_X b θh τ) hδ₀ hq_lo)
  exact abs_le.mpr
    ⟨by linarith [Real.log_le_log hδ.1 hdiv_lo, le_max_left |Real.log δ| |Real.log δ₀|,
        neg_abs_le (Real.log δ)],
     by linarith [le_max_right |Real.log δ| |Real.log δ₀|, neg_le_abs (Real.log δ₀)]⟩

/-- Step 2a conditional expectation identity (`eq:expansion`, `ITW_Final_Final.tex:663-670`):
under `changeMeasure P_X θ₀ θ₁ 0`, the `ℱ_s`-conditional expectation of `aquteLLR ... s` equals
`oneBitKL P_X θ₀ θ₁ (threshSeq π s) - klDistance P_X θ₁ (aquteEst ... s) (threshSeq π s)` a.e. -/
theorem condExp_aquteLLR_eq_oneBitKL_sub_klDistance
    (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (h0_cont : ContinuousOn (cdf (P_X θ₀)) (Set.Icc τ_min τ_max))
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max)
    {w : ℕ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max) {s : ℕ} (hs : w ≤ s) :
    let π := aqutePolicy P_X Θ₁ θ₀ w hle init
    let P := changeMeasure P_X θ₀ θ₁ 0
    P[aquteLLR P_X Θ₁ θ₀ w hle init s | bitFiltration π s] =ᵐ[P] fun ω ↦
      oneBitKL P_X θ₀ θ₁ (threshSeq π s ω) -
        klDistance P_X θ₁ (aquteEst P_X Θ₁ θ₀ w hle init s ω) (threshSeq π s ω) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
  let logRatio : ℤ → (ℕ → ℝ) → ℝ := fun b ω ↦ Real.log
    (bitProb P_X b (aquteEst P_X Θ₁ θ₀ w hle init s ω) (threshSeq π s ω) /
      bitProb P_X b θ₀ (threshSeq π s ω))
  let indBit : ℤ → (ℕ → ℝ) → ℝ := fun b ω ↦ if bitSeq π s ω = b then 1 else 0
  have heq : aquteLLR P_X Θ₁ θ₀ w hle init s =
      fun ω ↦ logRatio 1 ω * indBit 1 ω + logRatio (-1) ω * indBit (-1) ω := funext fun ω ↦ by
    rcases bitSeq_eq_one_or_neg_one π s ω with hb | hb <;>
      simp [aquteLLR_eq, π, logRatio, indBit, hb]
  obtain ⟨M, _, hM_bd⟩ := abs_log_bitProb_div_le P_X Θ₁ θ₀ θ₁ τ_min τ_max h0 h0_cont
    hA1 hA2 hA3 w hle init s
  have hlog_sm : ∀ b : ℤ, StronglyMeasurable[bitFiltration π s] (logRatio b) := fun b ↦ by
    let g : (Fin s → ℤ) → ℝ := fun hist ↦ Real.log
      (bitProb P_X b (aquteEstPrefixFun' P_X Θ₁ θ₀ w hle init hs hist) (π.step s hist) /
        bitProb P_X b θ₀ (π.step s hist))
    have hcomp : logRatio b = g ∘ (bitPrefix π · s) := funext fun ω ↦ by
      have hest := congrFun (aquteEst_eq_comp_bitPrefix' P_X Θ₁ θ₀ w hle init hs) ω
      dsimp only [logRatio, Function.comp_apply, g]; rw [threshSeq_def, hest]
    rw [hcomp]
    exact ((measurable_of_countable g).comp
      (measurable_bitPrefix_filtration π s)).stronglyMeasurable
  have hind_meas : ∀ b : ℤ, Measurable (indBit b) := fun b ↦
    Measurable.ite ((measurable_bitSeq π s) (measurableSet_singleton b))
      measurable_const measurable_const
  have hind_int : ∀ b : ℤ, Integrable (indBit b) P := fun b ↦ Integrable.of_bound
    (hind_meas b).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by dsimp [indBit]; split_ifs <;> norm_num)
  have hterm_int : ∀ {b : ℤ}, b = 1 ∨ b = -1 →
      Integrable (fun ω ↦ logRatio b ω * indBit b ω) P := fun {b} hb ↦ by
    have hl_int : Integrable (logRatio b) P := Integrable.of_bound
      ((hlog_sm b).mono ((bitFiltration π).le s)).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hM_bd b hb ω)
    simpa only [mul_comm] using hl_int.bdd_mul (hind_meas b).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun ω ↦ by dsimp [indBit]; split_ifs <;> norm_num)
  have hcond_ind : ∀ {b : ℤ}, b = 1 ∨ b = -1 → P[indBit b | bitFiltration π s] =ᵐ[P] fun ω ↦
      if b = 1 then cdf (P_X θ₁) (threshSeq π s ω) else 1 - cdf (P_X θ₁) (threshSeq π s ω) :=
    fun {b} hb ↦ by
      have hmcdf : Measurable (fun ω ↦ cdf (P_X θ₁) (threshSeq π s ω)) :=
        (monotone_cdf (P_X θ₁)).measurable.comp (measurable_threshSeq π s)
      have hce := condExp_bitSeq_fn_infinitePi (fun _ : ℕ ↦ P_X θ₁) π s
        (fun _ x ↦ if x = b then (1 : ℝ) else 0) measurable_const measurable_const
        (changeMeasure_zero P_X θ₀ θ₁ ▸ hind_int b)
        (Integrable.of_bound (((hmcdf.mul measurable_const).add
          ((measurable_const.sub hmcdf).mul measurable_const))).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            have := cdf_nonneg (P_X θ₁) (threshSeq π s ω)
            have := cdf_le_one (P_X θ₁) (threshSeq π s ω)
            rw [Real.norm_eq_abs, abs_le]; split_ifs <;> constructor <;> linarith))
      dsimp only [P]; rw [changeMeasure_zero]
      refine hce.trans (Eventually.of_forall fun ω ↦ ?_)
      rcases hb with rfl | rfl <;>
        simp [show (-1 : ℤ) ≠ 1 by norm_num, show (1 : ℤ) ≠ -1 by norm_num]
  have hl1 := hterm_int (Or.inl rfl); have hl2 := hterm_int (Or.inr rfl)
  rw [heq]
  refine (condExp_add hl1 hl2 (bitFiltration π s)).trans ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hlog_sm 1) hl1 (hind_int 1),
    condExp_mul_of_stronglyMeasurable_left (hlog_sm (-1)) hl2 (hind_int (-1)),
    hcond_ind (Or.inl rfl), hcond_ind (Or.inr rfl)] with ω h1ω h2ω hi1ω hi2ω
  change P[logRatio 1 * indBit 1 | bitFiltration π s] ω +
      P[logRatio (-1) * indBit (-1) | bitFiltration π s] ω = _
  rw [h1ω, h2ω, Pi.mul_apply, Pi.mul_apply, hi1ω, hi2ω]
  simp only [ite_true, show (-1 : ℤ) ≠ 1 by norm_num, ite_false]
  set τ := threshSeq π s ω; set θh := aquteEst P_X Θ₁ θ₀ w hle init s ω
  have hτ : τ ∈ Set.Icc τ_min τ_max := threshSeq_mem_Icc π s ω
  have hθh : θh ∈ Θ₁ := aquteEst_mem_A1_A3 P_X θ₀ θ₁ w hle init hA1 hA2 hA3 s ω
  obtain ⟨δ, hδ, hbounds⟩ := hA3
  have hp₁ : cdf (P_X θ₁) τ ∈ Set.Ioo 0 1 :=
    ⟨lt_of_lt_of_le hδ.1 (hbounds θ₁ (interior_subset hA1.2) τ hτ).1,
      lt_of_le_of_lt (hbounds θ₁ (interior_subset hA1.2) τ hτ).2 (by linarith [hδ.1])⟩
  have hph : cdf (P_X θh) τ ∈ Set.Ioo 0 1 :=
    ⟨lt_of_lt_of_le hδ.1 (hbounds θh hθh τ hτ).1,
      lt_of_le_of_lt (hbounds θh hθh τ hτ).2 (by linarith [hδ.1])⟩
  have hq : cdf (P_X θ₀) τ ∈ Set.Ioo 0 1 := h0 τ hτ
  dsimp only [logRatio]; simp only [bitProb_one, bitProb_neg_one]
  rw [oneBitKL_def, klDistance_def, klDistance_def, binaryKLDiv_def, binaryKLDiv_def,
    Real.log_div hph.1.ne' hq.1.ne', Real.log_div hp₁.1.ne' hq.1.ne',
    Real.log_div hp₁.1.ne' hph.1.ne',
    Real.log_div (sub_pos.mpr hph.2).ne' (sub_pos.mpr hq.2).ne',
    Real.log_div (sub_pos.mpr hp₁.2).ne' (sub_pos.mpr hq.2).ne',
    Real.log_div (sub_pos.mpr hp₁.2).ne' (sub_pos.mpr hph.2).ne']
  ring

private lemma bddAbove_oneBitKL_of_A6 {P_X : ℝ → Measure ℝ} {θ₀ θ₁ τ_min τ_max : ℝ}
    (hA6 : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max) :
    BddAbove (oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max) := by
  obtain ⟨r, hr, τ_star, hmax, _⟩ := hA6
  obtain ⟨_, hstrict⟩ := hmax θ₁ (Metric.mem_ball_self hr)
  refine ⟨oneBitKL P_X θ₀ θ₁ (τ_star θ₁), ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  by_cases hne : τ = τ_star θ₁
  · subst hne; exact le_rfl
  · exact (hstrict τ hτ hne).le

/-- Step 2a lagged conditional expectation bounds (`eq:expansion2`,
`ITW_Final_Final.tex:694-706`): there exists `C' > 0` such that for all `w > 0`, `init`, and
`s ≥ w`, `maxOneBitKL - C' / w ≤ᵐ P[aquteLLR ... s | ℱ_{s-w}] ≤ᵐ maxOneBitKL`. -/
theorem condExp_aquteLLR_lag_bounds
    (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (h0_cd : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Set.Icc τ_min τ_max ⊆ U₀ ∧
      ContDiffOn ℝ 2 (cdf (P_X θ₀)) U₀)
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hA4 : AssumptionA4 P_X Θ₁ τ_min τ_max)
    (hA5 : AssumptionA5 P_X θ₁ τ_min τ_max) (hA6 : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (s : ℕ), w ≤ s →
        let hle := (assumptionA6_tau_min_lt_tau_max hA6).le
        let π := aqutePolicy P_X Θ₁ θ₀ w hle init
        let P := changeMeasure P_X θ₀ θ₁ 0
        (∀ᵐ ω ∂P, maxOneBitKL P_X θ₀ θ₁ τ_min τ_max - C' / (w : ℝ) ≤
          P[aquteLLR P_X Θ₁ θ₀ w hle init s | bitFiltration π (s - w)] ω) ∧
        (∀ᵐ ω ∂P, P[aquteLLR P_X Θ₁ θ₀ w hle init s | bitFiltration π (s - w)] ω ≤
          maxOneBitKL P_X θ₀ θ₁ τ_min τ_max) := by
  have hle : τ_min ≤ τ_max := (assumptionA6_tau_min_lt_tau_max hA6).le
  obtain ⟨U₀, _, hU₀_sub, hcd₀⟩ := h0_cd
  have h0_cont := hcd₀.continuousOn.mono hU₀_sub
  obtain ⟨C₁, _, hkl_bd⟩ := klDistance_le_const_mul_sq P_X Θ₁ θ₁ τ_min τ_max hA1 hA2 hA3 hle
  obtain ⟨C₄, _, hreg_bd⟩ := maxOneBitKL_sub_aquteOptThresh_le_const_mul_sq P_X Θ₁ θ₀ θ₁
    τ_min τ_max h0 ⟨U₀, ‹_›, hU₀_sub, hcd₀⟩ hA1 hA2 hA3 hA6
  obtain ⟨C, _, hmse⟩ := condExp_aquteEst_sq_sub_le P_X Θ₁ θ₀ θ₁ τ_min τ_max
    hA1 hA2 hA3 hA4 hA5 hle
  have hbdd := bddAbove_oneBitKL_of_A6 hA6
  refine ⟨(C₁ + C₄) * C, by positivity, fun w hw init s hs ↦ ?_⟩
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
  let f : (ℕ → ℝ) → ℝ := fun ω ↦ oneBitKL P_X θ₀ θ₁ (threshSeq π s ω) -
    klDistance P_X θ₁ (aquteEst P_X Θ₁ θ₀ w hle init s ω) (threshSeq π s ω)
  let sq_sub : (ℕ → ℝ) → ℝ := fun ω ↦ (aquteEst P_X Θ₁ θ₀ w hle init s ω - θ₁) ^ 2
  have hce_step := condExp_aquteLLR_eq_oneBitKL_sub_klDistance P_X Θ₁ θ₀ θ₁ τ_min τ_max
    h0 h0_cont hA1 hA2 hA3 hle init hs
  have htower : P[aquteLLR P_X Θ₁ θ₀ w hle init s | bitFiltration π (s - w)] =ᵐ[P]
      P[f | bitFiltration π (s - w)] :=
    (condExp_condExp_of_le ((bitFiltration π).mono (Nat.sub_le s w))
      ((bitFiltration π).le s)).symm.trans (condExp_congr_ae hce_step)
  have hf_int : Integrable f P := integrable_condExp.congr hce_step
  have hsq_int : Integrable sq_sub P := by
    obtain ⟨R, hD⟩ := hA1.1.isBounded.subset_closedBall θ₁
    refine Integrable.of_bound ((((measurable_aquteEst_filtration P_X Θ₁ θ₀ w hle init hs).mono
      ((bitFiltration π).le s) le_rfl).sub measurable_const).pow_const 2).aestronglyMeasurable
      (R ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    nlinarith [abs_le.mp (Real.dist_eq _ θ₁ ▸ Metric.mem_closedBall.mp
      (hD (aquteEst_mem_A1_A3 P_X θ₀ θ₁ w hle init hA1 hA2 hA3 s ω)))]
  have hf_le : ∀ ω, f ω ≤ maxOneBitKL P_X θ₀ θ₁ τ_min τ_max := fun ω ↦ by
    have hθ := aquteEst_mem_A1_A3 P_X θ₀ θ₁ w hle init hA1 hA2 hA3 s ω
    have hτ := threshSeq_mem_Icc π s ω; obtain ⟨δ, hδ, hbounds⟩ := hA3
    have hkl_nn := klDistance_nonneg (P_X := P_X) (θ := θ₁)
      (u := aquteEst P_X Θ₁ θ₀ w hle init s ω) (τ := threshSeq π s ω)
      ⟨lt_of_lt_of_le hδ.1 (hbounds _ hθ _ hτ).1,
        lt_of_le_of_lt (hbounds _ hθ _ hτ).2 (by linarith [hδ.1])⟩
    linarith [oneBitKL_le_maxOneBitKL hbdd hτ]
  have hle_f : ∀ ω, maxOneBitKL P_X θ₀ θ₁ τ_min τ_max - (C₁ + C₄) * sq_sub ω ≤ f ω := fun ω ↦ by
    have hθ := aquteEst_mem_A1_A3 P_X θ₀ θ₁ w hle init hA1 hA2 hA3 s ω
    have h1 := hkl_bd _ hθ _ (threshSeq_mem_Icc π s ω); have h2 := hreg_bd _ hθ
    rw [← aqutePolicy_threshSeq_of_ge P_X Θ₁ θ₀ hw hle init hs ω] at h2
    dsimp only [f, sq_sub]; linarith
  have hce_hi : P[f | bitFiltration π (s - w)] ≤ᵐ[P]
      fun _ ↦ maxOneBitKL P_X θ₀ θ₁ τ_min τ_max := by
    have hm := condExp_mono (m := bitFiltration π (s - w)) hf_int (integrable_const _)
      (Eventually.of_forall hf_le)
    rwa [condExp_const ((bitFiltration π).le (s - w))] at hm
  have hce_lo : (fun _ ↦ maxOneBitKL P_X θ₀ θ₁ τ_min τ_max - (C₁ + C₄) * C / (w : ℝ)) ≤ᵐ[P]
      P[f | bitFiltration π (s - w)] := by
    have hm := condExp_mono (m := bitFiltration π (s - w))
      ((integrable_const _).sub (hsq_int.const_mul _)) hf_int (Eventually.of_forall hle_f)
    have hsub := condExp_sub (integrable_const (maxOneBitKL P_X θ₀ θ₁ τ_min τ_max))
      (hsq_int.const_mul (C₁ + C₄)) (bitFiltration π (s - w))
    have hsmul := condExp_smul (μ := P) (C₁ + C₄) sq_sub (bitFiltration π (s - w))
    have hconst := condExp_const (μ := P) ((bitFiltration π).le (s - w))
      (maxOneBitKL P_X θ₀ θ₁ τ_min τ_max)
    filter_upwards [hm, hsub, hsmul, hmse w hw init s hs] with ω h1ω h2ω h3ω h4ω
    rw [h2ω, Pi.sub_apply, hconst] at h1ω
    have h3ω' : P[fun ω' ↦ (C₁ + C₄) * sq_sub ω' | bitFiltration π (s - w)] ω =
        (C₁ + C₄) * P[sq_sub | bitFiltration π (s - w)] ω := h3ω
    rw [h3ω'] at h1ω
    linarith [mul_le_mul_of_nonneg_left h4ω (by positivity : 0 ≤ C₁ + C₄),
      show (C₁ + C₄) * C / (w : ℝ) = (C₁ + C₄) * (C / (w : ℝ)) by ring]
  exact ⟨(hce_lo.trans htower.symm.le).mono fun _ h ↦ h,
    (htower.le.trans hce_hi).mono fun _ h ↦ h⟩

/-! ### 2. Step 2b: Elementary Chebyshev Block-Renewal Bound -/

private lemma sum_aquteLLR_le_aquteStat (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {t₀ k : ℕ} (ht₀ : w ≤ t₀) (hk : 1 ≤ k) (ω : ℕ → ℝ) :
    ∑ s ∈ Finset.Ico t₀ (t₀ + k), aquteLLR P_X Θ₁ θ₀ w hle init s ω ≤
      aquteStat P_X Θ₁ θ₀ w hle init (t₀ + k) ω := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  induction j with
  | zero =>
    rw [Nat.add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton,
      aquteStat_succ_of_ge P_X Θ₁ θ₀ w hle init ht₀ ω]
    exact le_add_of_nonneg_left (le_max_right _ _)
  | succ j ih =>
    have hle_j : t₀ ≤ t₀ + (j + 1) := by omega
    rw [show t₀ + (j + 1 + 1) = t₀ + (j + 1) + 1 by omega, Finset.sum_Ico_succ_top hle_j,
      aquteStat_succ_of_ge P_X Θ₁ θ₀ w hle init (ht₀.trans hle_j) ω]
    exact add_le_add ((ih (by omega)).trans (le_max_left _ _)) le_rfl

private lemma tail_event_sum_aquteLLR_lt (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {M₀ ν : ℝ} (hM₀ : ∀ (n : ℕ) (ω : ℕ → ℝ), |aquteLLR P_X Θ₁ θ₀ w hle init n ω| ≤ M₀)
    {t₀ m₁ : ℕ} (ht₀ : w ≤ t₀) (hm₁ : 1 ≤ m₁) {ω : ℕ → ℝ}
    (hT : ((t₀ + (w + m₁) : ℕ) : WithTop ℕ) < aquteStop P_X Θ₁ θ₀ w hle init ν ω) :
    ∑ s ∈ Finset.Ico (t₀ + w) (t₀ + (w + m₁)), aquteLLR P_X Θ₁ θ₀ w hle init s ω <
      ν + (w : ℝ) * M₀ := by
  have hstat_lt : aquteStat P_X Θ₁ θ₀ w hle init (t₀ + (w + m₁)) ω < ν := by
    by_contra hge; push Not at hge
    exact absurd (sInf_le (Set.mem_image_of_mem Nat.cast ⟨by omega, hge⟩) :
      aquteStop P_X Θ₁ θ₀ w hle init ν ω ≤ ((t₀ + (w + m₁) : ℕ) : WithTop ℕ)) (not_le_of_gt hT)
  have hsum_stat := sum_aquteLLR_le_aquteStat P_X Θ₁ θ₀ w hle init ht₀ (by omega : 1 ≤ w + m₁) ω
  have hsplit := (Finset.sum_Ico_consecutive (fun s ↦ aquteLLR P_X Θ₁ θ₀ w hle init s ω)
    (by omega : t₀ ≤ t₀ + w) (by omega : t₀ + w ≤ t₀ + (w + m₁))).symm
  have hcard : (Finset.Ico t₀ (t₀ + w)).card = w := by rw [Nat.card_Ico]; omega
  have hpre : -(w : ℝ) * M₀ ≤
      ∑ s ∈ Finset.Ico t₀ (t₀ + w), aquteLLR P_X Θ₁ θ₀ w hle init s ω :=
    calc -(w : ℝ) * M₀ = ∑ _ ∈ Finset.Ico t₀ (t₀ + w), (-M₀) := by simp [hcard]
      _ ≤ ∑ s ∈ Finset.Ico t₀ (t₀ + w), aquteLLR P_X Θ₁ θ₀ w hle init s ω :=
        Finset.sum_le_sum fun s _ ↦ (abs_le.mp (hM₀ s ω)).1
  linarith

private lemma chebyshev_step_measureReal_le (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    [IsProbabilityMeasure (P_X θ₁)] {M₀ μ_w ν : ℝ} (hM₀ : 0 < M₀)
    (hM₀_bd : ∀ (n : ℕ) (ω : ℕ → ℝ), |aquteLLR P_X Θ₁ θ₀ w hle init n ω| ≤ M₀)
    (hμ_lo : ∀ s : ℕ, w ≤ s → ∀ᵐ ω ∂(changeMeasure P_X θ₀ θ₁ 0),
      μ_w ≤ (changeMeasure P_X θ₀ θ₁ 0)[aquteLLR P_X Θ₁ θ₀ w hle init s |
        bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init) (s - w)] ω)
    {t₀ m₁ : ℕ} (ht₀ : w ≤ t₀) (hm₁ : 1 ≤ m₁)
    (hΔ_pos : 0 < (m₁ : ℝ) * μ_w - (ν + (w : ℝ) * M₀)) :
    let P := changeMeasure P_X θ₀ θ₁ 0
    let T := aquteStop P_X Θ₁ θ₀ w hle init ν
    let Δ := (m₁ : ℝ) * μ_w - (ν + (w : ℝ) * M₀)
    let p_m := 4 * M₀ ^ 2 * ((2 * (w : ℝ) + 1) * (m₁ : ℝ)) / Δ ^ 2
    P.real {ω | ((t₀ + (w + m₁) : ℕ) : WithTop ℕ) < T ω} ≤
      p_m * P.real {ω | (t₀ : WithTop ℕ) < T ω} := by
  intro P T Δ p_m
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let ℱ := bitFiltration π
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; rw [changeMeasure_zero]; infer_instance
  let A : Set (ℕ → ℝ) := {ω | (t₀ : WithTop ℕ) < T ω}
  let B : Set (ℕ → ℝ) := {ω | ((t₀ + (w + m₁) : ℕ) : WithTop ℕ) < T ω}
  let S : Finset ℕ := Finset.Ico (t₀ + w) (t₀ + (w + m₁))
  let X : ℕ → (ℕ → ℝ) → ℝ := fun s ω ↦
    aquteLLR P_X Θ₁ θ₀ w hle init s ω - P[aquteLLR P_X Θ₁ θ₀ w hle init s | ℱ (s - w)] ω
  have hA_meas : MeasurableSet[ℱ t₀] A := by
    let _ : MeasurableSpace (ℕ → ℝ) := ℱ t₀
    rw [show A = {ω | T ω ≤ (t₀ : WithTop ℕ)}ᶜ by ext ω; simp [A]]
    exact (isStoppingTime_aquteStop P_X Θ₁ θ₀ w hle init ν t₀).compl
  have hB_sub : B ⊆ A := fun ω hω ↦
    show (t₀ : WithTop ℕ) < T ω from
      lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right t₀ (w + m₁))) hω
  have hB_meas : MeasurableSet B := by
    rw [show B = {ω | T ω ≤ ((t₀ + (w + m₁) : ℕ) : WithTop ℕ)}ᶜ by ext ω; simp [B]]
    exact (ℱ.le _ _ (isStoppingTime_aquteStop P_X Θ₁ θ₀ w hle init ν _)).compl
  have hllr_int : ∀ {s : ℕ}, w ≤ s → Integrable (aquteLLR P_X Θ₁ θ₀ w hle init s) P :=
    fun {s} hs ↦ Integrable.of_bound
      ((measurable_aquteLLR_filtration P_X Θ₁ θ₀ w hle init hs).mono
        (ℱ.le (s + 1)) le_rfl).aestronglyMeasurable M₀
      (Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hM₀_bd s ω)
  have hX_sm : ∀ {s : ℕ}, w ≤ s → StronglyMeasurable[ℱ (s + 1)] (X s) := fun {s} hs ↦
    (measurable_aquteLLR_filtration P_X Θ₁ θ₀ w hle init hs).stronglyMeasurable.sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (by omega : s - w ≤ s + 1)))
  have hX_ae_bd : ∀ {s : ℕ}, w ≤ s → ∀ᵐ ω ∂P, |X s ω| ≤ 2 * M₀ := fun {s} hs ↦ by
    have hhi := condExp_mono (m := ℱ (s - w)) (hllr_int hs) (integrable_const M₀)
      (Eventually.of_forall fun ω ↦ (abs_le.mp (hM₀_bd s ω)).2)
    have hlo := condExp_mono (m := ℱ (s - w)) (integrable_const (-M₀)) (hllr_int hs)
      (Eventually.of_forall fun ω ↦ (abs_le.mp (hM₀_bd s ω)).1)
    rw [condExp_const (ℱ.le (s - w))] at hhi hlo
    filter_upwards [hhi, hlo] with ω h1 h2
    have := abs_le.mp (hM₀_bd s ω); exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hX_int : ∀ {s : ℕ}, w ≤ s → Integrable (X s) P := fun {s} hs ↦
    Integrable.of_bound ((hX_sm hs).mono (ℱ.le (s + 1))).aestronglyMeasurable (2 * M₀)
      (by filter_upwards [hX_ae_bd hs] with ω hω; rwa [Real.norm_eq_abs])
  have hX_ce_zero : ∀ {s : ℕ}, w ≤ s → P[X s | ℱ (s - w)] =ᵐ[P] 0 := fun {s} hs ↦ by
    have hce_int := integrable_condExp (μ := P) (m := ℱ (s - w))
      (f := aquteLLR P_X Θ₁ θ₀ w hle init s)
    have hsub := condExp_sub (hllr_int hs) hce_int (ℱ (s - w))
    have hce2 := condExp_of_stronglyMeasurable (ℱ.le (s - w))
      stronglyMeasurable_condExp hce_int
    filter_upwards [hsub] with ω hω
    have hω' : P[X s | ℱ (s - w)] ω = P[aquteLLR P_X Θ₁ θ₀ w hle init s | ℱ (s - w)] ω -
        P[P[aquteLLR P_X Θ₁ θ₀ w hle init s | ℱ (s - w)] | ℱ (s - w)] ω := hω
    change P[X s | ℱ (s - w)] ω = 0; rw [hω', hce2, sub_self]
  have hprod_int : ∀ s ∈ S, ∀ r ∈ S, Integrable (fun ω ↦ X s ω * X r ω) P := fun s hs r hr ↦ by
    have hsw : w ≤ s := by have := (Finset.mem_Ico.mp hs).1; omega
    have hrw : w ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
    refine Integrable.of_bound
      ((((hX_sm hsw).mono (ℱ.le _)).mul ((hX_sm hrw).mono (ℱ.le _))).aestronglyMeasurable)
      (4 * M₀ ^ 2) ?_
    filter_upwards [hX_ae_bd hsw, hX_ae_bd hrw] with ω h1 h2
    rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (X s ω), abs_nonneg (X r ω)]
  have hsum_int : Integrable (fun ω ↦ (∑ s ∈ S, X s ω) ^ 2) P := by
    rw [show (fun ω ↦ (∑ s ∈ S, X s ω) ^ 2) = fun ω ↦ ∑ s ∈ S, ∑ r ∈ S, X s ω * X r ω from
      funext fun ω ↦ by simp_rw [sq, Finset.sum_mul_sum]]
    exact integrable_finsetSum _ fun s hs ↦ integrable_finsetSum _ fun r hr ↦ hprod_int s hs r hr
  have hcross_lt : ∀ s ∈ S, ∀ r ∈ S, s + w < r → ∫ ω in A, X s ω * X r ω ∂P = 0 :=
    fun s hs r hr hlt ↦ by
      have hsw : w ≤ s := by have := (Finset.mem_Ico.mp hs).1; omega
      have hrw : w ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
      have hr_mem := Finset.mem_Ico.mp hr
      have hA_rw : MeasurableSet[ℱ (r - w)] A := ℱ.mono (by omega : t₀ ≤ r - w) A hA_meas
      have hpull := condExp_mul_of_stronglyMeasurable_left
        ((hX_sm hsw).mono (ℱ.mono (by omega : s + 1 ≤ r - w))) (hprod_int s hs r hr) (hX_int hrw)
      have hce0 : P[fun ω ↦ X s ω * X r ω | ℱ (r - w)] =ᵐ[P] 0 := by
        filter_upwards [hpull, hX_ce_zero hrw] with ω h1ω h2ω
        have h1' : P[fun ω' ↦ X s ω' * X r ω' | ℱ (r - w)] ω =
            X s ω * P[X r | ℱ (r - w)] ω := h1ω
        have h2' : P[X r | ℱ (r - w)] ω = 0 := by simpa only [Pi.zero_apply] using h2ω
        rw [h1', h2', mul_zero]; rfl
      rw [← setIntegral_condExp (ℱ.le (r - w)) (hprod_int s hs r hr) hA_rw,
        setIntegral_congr_ae (ℱ.le (r - w) A hA_rw) (hce0.mono fun ω hω _ ↦ hω)]
      simp
  have hterm_le : ∀ s ∈ S, ∀ r ∈ S, ∫ ω in A, X s ω * X r ω ∂P ≤ 4 * M₀ ^ 2 * P.real A :=
    fun s hs r hr ↦ by
      have hsw : w ≤ s := by have := (Finset.mem_Ico.mp hs).1; omega
      have hrw : w ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
      have hle_ae : ∀ᵐ ω ∂(P.restrict A), X s ω * X r ω ≤ 4 * M₀ ^ 2 := ae_restrict_of_ae <| by
        filter_upwards [hX_ae_bd hsw, hX_ae_bd hrw] with ω h1 h2
        have := abs_le.mp h1; have := abs_le.mp h2; nlinarith
      calc ∫ ω in A, X s ω * X r ω ∂P ≤ ∫ _ in A, (4 * M₀ ^ 2 : ℝ) ∂P :=
            setIntegral_mono_ae_restrict (hprod_int s hs r hr).integrableOn
              (integrableOn_const (C := 4 * M₀ ^ 2)) hle_ae
        _ = 4 * M₀ ^ 2 * P.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hS_card : S.card = m₁ := by rw [Nat.card_Ico]; omega
  have hblock_le : ∫ ω in A, (∑ s ∈ S, X s ω) ^ 2 ∂P ≤
      4 * M₀ ^ 2 * ((2 * (w : ℝ) + 1) * (m₁ : ℝ)) * P.real A := by
    have hsum_eq : ∫ ω in A, (∑ s ∈ S, X s ω) ^ 2 ∂P =
        ∑ s ∈ S, ∑ r ∈ S, ∫ ω in A, X s ω * X r ω ∂P := by
      have hsq : (fun ω ↦ (∑ s ∈ S, X s ω) ^ 2) = fun ω ↦ ∑ s ∈ S, ∑ r ∈ S, X s ω * X r ω :=
        funext fun ω ↦ by simp_rw [sq, Finset.sum_mul_sum]
      rw [hsq, integral_finsetSum _ fun s hs ↦ integrable_finsetSum _ fun r hr ↦
        (hprod_int s hs r hr).integrableOn]
      exact Finset.sum_congr rfl fun s hs ↦
        integral_finsetSum _ fun r hr ↦ (hprod_int s hs r hr).integrableOn
    rw [hsum_eq]
    have hrow : ∀ s ∈ S, ∑ r ∈ S, ∫ ω in A, X s ω * X r ω ∂P ≤
        (2 * (w : ℝ) + 1) * (4 * M₀ ^ 2 * P.real A) := fun s hs ↦ by
      let W := S.filter (fun r ↦ r ∈ Finset.Icc (s - w) (s + w))
      have hsplit := (Finset.sum_filter_add_sum_filter_not S
        (fun r ↦ r ∈ Finset.Icc (s - w) (s + w)) (fun r ↦ ∫ ω in A, X s ω * X r ω ∂P)).symm
      have hzero : ∑ r ∈ S.filter (fun r ↦ r ∉ Finset.Icc (s - w) (s + w)),
          ∫ ω in A, X s ω * X r ω ∂P = 0 := Finset.sum_eq_zero fun r hr ↦ by
        obtain ⟨hrS, hr_not⟩ := Finset.mem_filter.mp hr
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr_not
        rcases hr_not with hlt | hgt
        · simpa only [mul_comm] using hcross_lt r hrS s hs (by omega)
        · exact hcross_lt s hs r hrS hgt
      have hcard_le : (W.card : ℝ) ≤ 2 * (w : ℝ) + 1 := by
        have h1 : W.card ≤ (Finset.Icc (s - w) (s + w)).card :=
          Finset.card_le_card fun _ hr ↦ (Finset.mem_filter.mp hr).2
        have h2 : (Finset.Icc (s - w) (s + w)).card ≤ 2 * w + 1 := by rw [Nat.card_Icc]; omega
        exact_mod_cast h1.trans h2
      rw [hsplit, hzero, add_zero]
      calc ∑ r ∈ W, ∫ ω in A, X s ω * X r ω ∂P ≤ ∑ _ ∈ W, (4 * M₀ ^ 2 * P.real A) :=
            Finset.sum_le_sum fun r hr ↦ hterm_le s hs r (Finset.mem_filter.mp hr).1
        _ = (W.card : ℝ) * (4 * M₀ ^ 2 * P.real A) := by simp
        _ ≤ (2 * (w : ℝ) + 1) * (4 * M₀ ^ 2 * P.real A) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
    calc ∑ s ∈ S, ∑ r ∈ S, ∫ ω in A, X s ω * X r ω ∂P
        ≤ ∑ _ ∈ S, ((2 * (w : ℝ) + 1) * (4 * M₀ ^ 2 * P.real A)) := Finset.sum_le_sum hrow
      _ = 4 * M₀ ^ 2 * ((2 * (w : ℝ) + 1) * (m₁ : ℝ)) * P.real A := by simp [hS_card]; ring
  have hae_ce : ∀ᵐ ω ∂P, ∀ s ∈ S, μ_w ≤ P[aquteLLR P_X Θ₁ θ₀ w hle init s | ℱ (s - w)] ω :=
    (Filter.eventually_all_finset S).mpr fun s hs ↦
      hμ_lo s (by have := (Finset.mem_Ico.mp hs).1; omega)
  have hB_ae : ∀ᵐ ω ∂(P.restrict B), Δ ^ 2 ≤ (∑ s ∈ S, X s ω) ^ 2 := by
    rw [ae_restrict_iff' hB_meas]
    filter_upwards [hae_ce] with ω hce hωB
    have hlt := tail_event_sum_aquteLLR_lt P_X Θ₁ θ₀ w hle init hM₀_bd ht₀ hm₁ hωB
    have hge_sum : (m₁ : ℝ) * μ_w ≤ ∑ s ∈ S, P[aquteLLR P_X Θ₁ θ₀ w hle init s | ℱ (s - w)] ω :=
      (by simp [hS_card] : (m₁ : ℝ) * μ_w = ∑ _ ∈ S, μ_w).trans_le
        (Finset.sum_le_sum fun s hs ↦ hce s hs)
    have hneg : Δ ≤ -∑ s ∈ S, X s ω := by
      dsimp only [X, Δ]; simp only [Finset.sum_sub_distrib]; linarith
    rw [← sq_abs (∑ s ∈ S, X s ω)]
    exact pow_le_pow_left₀ hΔ_pos.le (hneg.trans (neg_le_abs _)) 2
  have hsq_le : Δ ^ 2 * P.real B ≤ 4 * M₀ ^ 2 * ((2 * (w : ℝ) + 1) * (m₁ : ℝ)) * P.real A :=
    calc Δ ^ 2 * P.real B = ∫ _ in B, Δ ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in B, (∑ s ∈ S, X s ω) ^ 2 ∂P := setIntegral_mono_ae_restrict
          (integrableOn_const (C := Δ ^ 2)) hsum_int.integrableOn hB_ae
      _ ≤ ∫ ω in A, (∑ s ∈ S, X s ω) ^ 2 ∂P := setIntegral_mono_set hsum_int.integrableOn
          (Eventually.of_forall fun ω ↦ sq_nonneg _) hB_sub.eventuallySubset
      _ ≤ 4 * M₀ ^ 2 * ((2 * (w : ℝ) + 1) * (m₁ : ℝ)) * P.real A := hblock_le
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hΔ_pos)]; linarith

private lemma lintegral_aquteStop_le_of_lag_bounds (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ)
    (θ₀ θ₁ : ℝ) {w : ℕ} (hw : 0 < w) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    [IsProbabilityMeasure (P_X θ₁)] {M₀ μ_w ν : ℝ} (hM₀ : 0 < M₀)
    (hM₀_bd : ∀ (init : QuantizationPolicy τ_min τ_max) (n : ℕ) (ω : ℕ → ℝ),
      |aquteLLR P_X Θ₁ θ₀ w hle init n ω| ≤ M₀)
    (hμ_lo : ∀ (init : QuantizationPolicy τ_min τ_max) (s : ℕ), w ≤ s →
      ∀ᵐ ω ∂(changeMeasure P_X θ₀ θ₁ 0),
        μ_w ≤ (changeMeasure P_X θ₀ θ₁ 0)[aquteLLR P_X Θ₁ θ₀ w hle init s |
          bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init) (s - w)] ω)
    {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (hΔ_pos : 0 < (m₁ : ℝ) * μ_w - (ν + (w : ℝ) * M₀))
    (hp_lt : 4 * M₀ ^ 2 * ((2 * (w : ℝ) + 1) * (m₁ : ℝ)) /
      ((m₁ : ℝ) * μ_w - (ν + (w : ℝ) * M₀)) ^ 2 < 1) :
    let m : ℕ := w + m₁
    let Δ : ℝ := (m₁ : ℝ) * μ_w - (ν + (w : ℝ) * M₀)
    let p_m : ℝ := 4 * M₀ ^ 2 * ((2 * (w : ℝ) + 1) * (m₁ : ℝ)) / Δ ^ 2
    ∀ init : QuantizationPolicy τ_min τ_max,
      ∫⁻ ω, ENat.toENNReal (aquteStop P_X Θ₁ θ₀ w hle init ν ω)
          ∂(changeMeasure P_X θ₀ θ₁ 0) ≤
        ENNReal.ofReal ((w : ℝ) + (m : ℝ) / (1 - p_m)) := by
  intro m Δ p_m init
  let P := changeMeasure P_X θ₀ θ₁ 0; let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let T := aquteStop P_X Θ₁ θ₀ w hle init ν
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; rw [changeMeasure_zero]; infer_instance
  have hT_meas : ∀ t : ℕ, MeasurableSet {ω | (t : WithTop ℕ) < T ω} := fun t ↦ by
    rw [show {ω | (t : WithTop ℕ) < T ω} = {ω | T ω ≤ (t : WithTop ℕ)}ᶜ by ext ω; simp]
    exact ((bitFiltration π).le t _ (isStoppingTime_aquteStop P_X Θ₁ θ₀ w hle init ν t)).compl
  have hlint_eq : ∫⁻ ω, ENat.toENNReal (T ω) ∂P = ∑' t : ℕ, P {ω | (t : WithTop ℕ) < T ω} := by
    have hpt : ∀ ω, ENat.toENNReal (T ω) =
        ∑' t : ℕ, {ω' | (t : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
      cases hTw : T ω with
      | top =>
        change ENat.toENNReal (⊤ : ℕ∞) = _
        have hmem : ∀ t : ℕ, ω ∈ {ω' | (t : WithTop ℕ) < T ω'} := fun t ↦ by
          change (t : WithTop ℕ) < T ω; rw [hTw]; exact WithTop.coe_lt_top t
        rw [ENat.toENNReal_top, tsum_congr fun t ↦ Set.indicator_of_mem (hmem t) _]
        exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      | coe n =>
        rw [tsum_eq_sum (s := Finset.range n) fun t ht ↦ by
          simp only [Set.indicator_apply_eq_zero, Set.mem_ofPred_eq, hTw]
          intro hlt; exact absurd (Nat.cast_lt.mp hlt) (Finset.mem_range.not.mp ht)]
        change ENat.toENNReal (n : ℕ∞) = _; rw [ENat.toENNReal_coe]
        calc (n : ℝ≥0∞) = ∑ _ ∈ Finset.range n, (1 : ℝ≥0∞) := by simp
          _ = ∑ t ∈ Finset.range n, {ω' | (t : WithTop ℕ) < T ω'}.indicator (fun _ ↦ 1) ω :=
              Finset.sum_congr rfl fun t ht ↦ by
                rw [Set.indicator_of_mem]
                change (t : WithTop ℕ) < T ω
                rw [hTw]; exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp ht)
    simp_rw [hpt]
    rw [lintegral_tsum fun t ↦ (measurable_const.indicator (hT_meas t)).aemeasurable]
    exact tsum_congr fun t ↦ by rw [lintegral_indicator (hT_meas t), setLIntegral_const, one_mul]
  have hp_nonneg : 0 ≤ p_m := by dsimp [p_m]; positivity
  have h1p_pos : 0 < 1 - p_m := sub_pos.mpr hp_lt
  let a : ℕ → ℝ := fun k ↦ P.real {ω | ((w + k * m : ℕ) : WithTop ℕ) < T ω}
  have ha_geom : ∀ k : ℕ, a k ≤ p_m ^ k := fun k ↦ by
    induction k with
    | zero => simp only [zero_mul, add_zero, pow_zero, a]; exact measureReal_le_one
    | succ k ih =>
      have hstep := chebyshev_step_measureReal_le P_X Θ₁ θ₀ θ₁ w hle init hM₀ (hM₀_bd init)
        (hμ_lo init) (Nat.le_add_right w (k * m)) hm₁ hΔ_pos (ν := ν)
      rw [show w + k * m + (w + m₁) = w + (k + 1) * m by dsimp [m]; ring] at hstep
      exact hstep.trans <|
        (mul_le_mul_of_nonneg_left ih hp_nonneg).trans_eq (pow_succ' p_m k).symm
  have hprefix_le : ∀ N : ℕ, ∑ t ∈ Finset.range (w + N * m), P {ω | (t : WithTop ℕ) < T ω} ≤
      ENNReal.ofReal ((w : ℝ) + (m : ℝ) / (1 - p_m)) := fun N ↦ by
    have hsplit := (Finset.sum_range_add_sum_Ico (fun t ↦ P {ω | (t : WithTop ℕ) < T ω})
      (Nat.le_add_right w (N * m))).symm
    have h1_le : ∑ t ∈ Finset.range w, P {ω | (t : WithTop ℕ) < T ω} ≤ ENNReal.ofReal (w : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦ prob_le_one).trans_eq (by simp)
    have hm_pos : 0 < m := by dsimp [m]; omega
    let e : ℕ × ℕ → ℕ := fun p ↦ w + p.1 * m + p.2
    have hbij : ∑ t ∈ Finset.Ico w (w + N * m), P {ω | (t : WithTop ℕ) < T ω} =
        ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range m,
          P {ω | ((w + k * m + j : ℕ) : WithTop ℕ) < T ω} := by
      rw [← Finset.sum_product']
      refine (Finset.sum_bij (fun p _ ↦ e p) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
      · intro p hp
        obtain ⟨hk, hj⟩ := Finset.mem_product.mp hp; rw [Finset.mem_range] at hk hj
        rw [Finset.mem_Ico]; refine ⟨by dsimp [e]; omega, ?_⟩
        calc e p = w + p.1 * m + p.2 := rfl
          _ < w + p.1 * m + m := by omega
          _ = w + (p.1 + 1) * m := by ring
          _ ≤ w + N * m := Nat.add_le_add_left (Nat.mul_le_mul_right m hk) w
      · intro ⟨k₁, j₁⟩ h1 ⟨k₂, j₂⟩ h2 heq
        have hj₁ := Finset.mem_range.mp (Finset.mem_product.mp h1).2
        have hj₂ := Finset.mem_range.mp (Finset.mem_product.mp h2).2
        dsimp [e] at heq
        have hk : k₁ = k₂ := by
          rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
          · have : (k₁ + 1) * m ≤ k₂ * m := Nat.mul_le_mul_right m hlt; nlinarith
          · rfl
          · have : (k₂ + 1) * m ≤ k₁ * m := Nat.mul_le_mul_right m hgt; nlinarith
        subst hk; congr 1; omega
      · intro t ht
        obtain ⟨hwt, htm⟩ := Finset.mem_Ico.mp ht
        have hlt_mul : t - w < m * N := by rw [mul_comm]; omega
        refine ⟨((t - w) / m, (t - w) % m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
          (Nat.div_lt_of_lt_mul hlt_mul), Finset.mem_range.mpr (Nat.mod_lt _ hm_pos)⟩, ?_⟩
        have hdm := Nat.div_add_mod (t - w) m
        calc e ((t - w) / m, (t - w) % m) = w + (m * ((t - w) / m) + (t - w) % m) := by
              dsimp [e]; ring
          _ = w + (t - w) := by rw [hdm]
          _ = t := by omega
    have h2_le : ∑ t ∈ Finset.Ico w (w + N * m), P {ω | (t : WithTop ℕ) < T ω} ≤
        ENNReal.ofReal ((m : ℝ) / (1 - p_m)) := by
      rw [hbij]
      have hterm : ∀ k ∈ Finset.range N,
          ∑ j ∈ Finset.range m, P {ω | ((w + k * m + j : ℕ) : WithTop ℕ) < T ω} ≤
            ENNReal.ofReal ((m : ℝ) * p_m ^ k) := fun k _ ↦ by
        calc ∑ j ∈ Finset.range m, P {ω | ((w + k * m + j : ℕ) : WithTop ℕ) < T ω}
            ≤ ∑ _ ∈ Finset.range m, P {ω | ((w + k * m : ℕ) : WithTop ℕ) < T ω} :=
              Finset.sum_le_sum fun j _ ↦ measure_mono fun ω hω ↦
                show ((w + k * m : ℕ) : WithTop ℕ) < T ω from
                  lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right _ j)) hω
          _ = (m : ℝ≥0∞) * P {ω | ((w + k * m : ℕ) : WithTop ℕ) < T ω} := by simp
          _ = ENNReal.ofReal (m : ℝ) * ENNReal.ofReal (a k) := by
              rw [ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal (measure_ne_top P _),
                ← measureReal_def]
          _ ≤ ENNReal.ofReal (m : ℝ) * ENNReal.ofReal (p_m ^ k) :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (ha_geom k)) bot_le
          _ = ENNReal.ofReal ((m : ℝ) * p_m ^ k) :=
              (ENNReal.ofReal_mul (Nat.cast_nonneg m)).symm
      calc ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range m,
            P {ω | ((w + k * m + j : ℕ) : WithTop ℕ) < T ω}
          ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((m : ℝ) * p_m ^ k) := Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (∑ k ∈ Finset.range N, (m : ℝ) * p_m ^ k) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity).symm
        _ ≤ ENNReal.ofReal ((m : ℝ) / (1 - p_m)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum, geom_sum_eq hp_lt.ne, div_eq_mul_inv (m : ℝ) (1 - p_m)]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
            have hnum : 1 - p_m ^ N ≤ 1 := sub_le_self 1 (pow_nonneg hp_nonneg N)
            calc (p_m ^ N - 1) / (p_m - 1) = (1 - p_m ^ N) / (1 - p_m) := by
                  rw [div_eq_div_iff (sub_ne_zero.mpr hp_lt.ne) h1p_pos.ne']; ring
              _ ≤ 1 / (1 - p_m) := div_le_div_of_nonneg_right hnum h1p_pos.le
              _ = (1 - p_m)⁻¹ := one_div _
    calc ∑ t ∈ Finset.range (w + N * m), P {ω | (t : WithTop ℕ) < T ω}
        = ∑ t ∈ Finset.range w, P {ω | (t : WithTop ℕ) < T ω} +
            ∑ t ∈ Finset.Ico w (w + N * m), P {ω | (t : WithTop ℕ) < T ω} := hsplit
      _ ≤ ENNReal.ofReal (w : ℝ) + ENNReal.ofReal ((m : ℝ) / (1 - p_m)) := add_le_add h1_le h2_le
      _ = ENNReal.ofReal ((w : ℝ) + (m : ℝ) / (1 - p_m)) :=
          (ENNReal.ofReal_add (Nat.cast_nonneg w) (by positivity)).symm
  rw [hlint_eq, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let N : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range (w + N * m) := fun t ht ↦ by
    rw [Finset.mem_range]
    have h1 : t < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)
    have h2 : N ≤ N * m := Nat.le_mul_of_pos_right N (by dsimp [m]; omega)
    omega
  exact (Finset.sum_le_sum_of_subset hsub).trans (hprefix_le N)

/-! ### 3. Theorem `thm:wadd`, Combined Optimality, and Gaussian Witness -/

/-- General asymptotic `WADD` upper bound for `AQuTe-CUSUM` from a uniform LLR bound `M₀` and
a `w`-lagged conditional-drift lower bound `KL_M - C' / w ≤ᵐ P[ℓ_s | ℱ_{s-w}]`. -/
theorem aqute_wadd_upper_bound_of_llr_lag_bounds
    (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (hle : τ_min ≤ τ_max) (hI_pos : 0 < maxOneBitKL P_X θ₀ θ₁ τ_min τ_max)
    {M₀ : ℝ} (hM₀_pos : 0 < M₀)
    (hM₀_bd : ∀ w (hle' : τ_min ≤ τ_max) init n path,
      |aquteLLR P_X Θ₁ θ₀ w hle' init n path| ≤ M₀)
    {C' : ℝ} (hC' : 0 < C')
    (hlag : ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (s : ℕ), w ≤ s →
      let π := aqutePolicy P_X Θ₁ θ₀ w hle init
      let P := changeMeasure P_X θ₀ θ₁ 0
      ∀ᵐ ω ∂P, maxOneBitKL P_X θ₀ θ₁ τ_min τ_max - C' / (w : ℝ) ≤
        P[aquteLLR P_X Θ₁ θ₀ w hle init s | bitFiltration π (s - w)] ω)
    {w : ℝ → ℕ} (hw_top : Tendsto w atTop atTop)
    (hw_littleo : Tendsto (fun γ ↦ (w γ : ℝ) / Real.log γ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : ℝ, 1 < Γ ∧ ∀ γ : ℝ, Γ ≤ γ →
      ∀ init : QuantizationPolicy τ_min τ_max,
        wadd P_X θ₀ θ₁
            (aqutePolicy P_X Θ₁ θ₀ (w γ) hle init)
            (aquteStop P_X Θ₁ θ₀ (w γ) hle init (Real.log γ)) ≤
          ENNReal.ofReal ((1 + ε) * Real.log γ / maxOneBitKL P_X θ₀ θ₁ τ_min τ_max) := by
  let I : ℝ := maxOneBitKL P_X θ₀ θ₁ τ_min τ_max
  change 0 < I at hI_pos
  let α : ℝ := ε / (4 + 2 * ε)
  have hα_pos : 0 < α := by positivity
  have h1α_pos : 0 < 1 - α :=
    sub_pos.mpr (by dsimp [α]; rw [div_lt_one (by positivity)]; linarith)
  have hratio_lt : (1 + α) / (1 - α) < 1 + ε := by
    have h1 : 1 + α = (4 + 3 * ε) / (4 + 2 * ε) := by
      dsimp [α]; rw [one_add_div (by positivity)]; ring
    have h2 : 1 - α = (4 + ε) / (4 + 2 * ε) := by
      dsimp [α]; rw [one_sub_div (by positivity)]; ring
    have hsub : (1 + α) / (1 - α) = 1 + 2 * ε / (4 + ε) := by
      rw [h1, h2, div_div_div_cancel_right₀ (by positivity : (4 : ℝ) + 2 * ε ≠ 0),
        one_add_div (by positivity)]
      ring
    have hlt : 2 * ε / (4 + ε) < ε :=
      (div_lt_iff₀ (by positivity : 0 < (4 : ℝ) + ε)).mpr (by nlinarith)
    linarith
  let m₁ : ℝ → ℕ := fun γ ↦ Nat.ceil ((1 + α) * (Real.log γ + (w γ : ℝ) * M₀) / ((1 - α) * I))
  let μ_w : ℝ → ℝ := fun γ ↦ I - C' / (w γ : ℝ)
  let Δ : ℝ → ℝ := fun γ ↦ (m₁ γ : ℝ) * μ_w γ - (Real.log γ + (w γ : ℝ) * M₀)
  let p_m : ℝ → ℝ := fun γ ↦ 4 * M₀ ^ 2 * ((2 * (w γ : ℝ) + 1) * (m₁ γ : ℝ)) / (Δ γ) ^ 2
  have hinv_log : Tendsto (fun γ : ℝ ↦ 1 / Real.log γ) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop
  have h2w_div : Tendsto (fun γ : ℝ ↦ (2 * (w γ : ℝ) + 1) / Real.log γ) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, add_div, mul_div_assoc] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hw_littleo).add hinv_log
  have hm₁_lo_lim : Tendsto (fun γ : ℝ ↦
      (1 + α) * (1 + M₀ * ((w γ : ℝ) / Real.log γ)) / ((1 - α) * I))
      atTop (𝓝 ((1 + α) / ((1 - α) * I))) := by
    simpa only [mul_zero, add_zero, mul_one] using ((tendsto_const_nhds (x := 1 + α)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := M₀)).mul hw_littleo))).div_const ((1 - α) * I)
  have hm₁_lim : Tendsto (fun γ : ℝ ↦ (m₁ γ : ℝ) / Real.log γ)
      atTop (𝓝 ((1 + α) / ((1 - α) * I))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm₁_lo_lim
      (by simpa only [add_zero] using hm₁_lo_lim.add hinv_log) ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with γ hγ
      have hlog_pos := Real.log_pos hγ
      refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right (Nat.le_ceil _) hlog_pos.le)
      field_simp [hlog_pos.ne', hI_pos.ne', h1α_pos.ne']
    · filter_upwards [eventually_gt_atTop 1] with γ hγ
      have hlog_pos := Real.log_pos hγ
      have h1 := Nat.ceil_lt_add_one
        (by positivity : 0 ≤ (1 + α) * (Real.log γ + (w γ : ℝ) * M₀) / ((1 - α) * I))
      refine (div_le_div_of_nonneg_right h1.le hlog_pos.le).trans_eq ?_
      field_simp [hlog_pos.ne', hI_pos.ne', h1α_pos.ne']
  have hμ_ev : ∀ᶠ γ : ℝ in atTop, (1 - α) * I ≤ μ_w γ := by
    let N : ℕ := Nat.ceil (C' / (α * I)) + 1
    filter_upwards [hw_top.eventually (eventually_ge_atTop N)] with γ hγ
    have hN : (N : ℝ) ≤ (w γ : ℝ) := by exact_mod_cast hγ
    have hceil : C' / (α * I) < (N : ℝ) := by
      push_cast [N]; linarith [Nat.le_ceil (C' / (α * I))]
    have hw_pos : 0 < (w γ : ℝ) :=
      lt_trans (div_pos hC' (mul_pos hα_pos hI_pos)) (hceil.trans_le hN)
    have hdiv : C' / (w γ : ℝ) < α * I := (div_lt_iff₀ hw_pos).mpr <| by
      calc C' = (C' / (α * I)) * (α * I) :=
            (div_mul_cancel₀ _ (mul_pos hα_pos hI_pos).ne').symm
        _ < (w γ : ℝ) * (α * I) :=
            mul_lt_mul_of_pos_right (hceil.trans_le hN) (mul_pos hα_pos hI_pos)
        _ = α * I * (w γ : ℝ) := mul_comm _ _
    dsimp [μ_w]; linarith
  have hΔ_ev : ∀ᶠ γ : ℝ in atTop, α * Real.log γ ≤ Δ γ := by
    filter_upwards [eventually_gt_atTop 1, hμ_ev] with γ hγ hμ
    have hceil : (1 + α) * (Real.log γ + (w γ : ℝ) * M₀) / ((1 - α) * I) ≤ (m₁ γ : ℝ) :=
      Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ (1 - α) * I)
    rw [div_mul_cancel₀ _ (mul_pos h1α_pos hI_pos).ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (m₁ γ))
    have hwM : 0 ≤ (w γ : ℝ) * M₀ := by positivity
    dsimp [Δ]; nlinarith [Real.log_pos hγ]
  have hp_lim : Tendsto p_m atTop (𝓝 0) := by
    have hup_lim : Tendsto (fun γ : ℝ ↦
        4 * M₀ ^ 2 * ((2 * (w γ : ℝ) + 1) / Real.log γ) * ((m₁ γ : ℝ) / Real.log γ) / α ^ 2)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, zero_div] using
        (((tendsto_const_nhds (x := 4 * M₀ ^ 2)).mul h2w_div).mul hm₁_lim).div_const (α ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim
      (Eventually.of_forall fun γ ↦ by dsimp [p_m]; positivity) ?_
    filter_upwards [eventually_gt_atTop 1, hΔ_ev] with γ hγ hΔ_ge
    have hlog_pos := Real.log_pos hγ
    have hdiv := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 4 * M₀ ^ 2 * ((2 * (w γ : ℝ) + 1) * (m₁ γ : ℝ)))
      (by positivity : 0 < (α * Real.log γ) ^ 2) (pow_le_pow_left₀ (by positivity) hΔ_ge 2)
    exact hdiv.trans_eq (by field_simp [hlog_pos.ne', hα_pos.ne'])
  let ratio : ℝ → ℝ := fun γ ↦
    ((w γ : ℝ) + ((w γ + m₁ γ : ℕ) : ℝ) / (1 - p_m γ)) / (Real.log γ / I)
  have hratio_lim : Tendsto ratio atTop (𝓝 ((1 + α) / (1 - α))) := by
    have hw_lim : Tendsto (fun γ : ℝ ↦ I * ((w γ : ℝ) / Real.log γ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := I)).mul hw_littleo
    have hm_lim' : Tendsto (fun γ : ℝ ↦ I * ((m₁ γ : ℝ) / Real.log γ)) atTop
        (𝓝 ((1 + α) / (1 - α))) := by
      have heq : I * ((1 + α) / ((1 - α) * I)) = (1 + α) / (1 - α) := by
        field_simp [hI_pos.ne', h1α_pos.ne']
      simpa only [heq] using (tendsto_const_nhds (x := I)).mul hm₁_lim
    have hden_lim : Tendsto (fun γ : ℝ ↦ 1 - p_m γ) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim
    have hnum_lim : Tendsto (fun γ : ℝ ↦
        I * ((w γ : ℝ) / Real.log γ) +
          (I * ((w γ : ℝ) / Real.log γ) + I * ((m₁ γ : ℝ) / Real.log γ)) / (1 - p_m γ))
        atTop (𝓝 ((1 + α) / (1 - α))) := by
      simpa only [Pi.add_apply, Pi.div_apply, zero_add, div_one] using
        hw_lim.add ((hw_lim.add hm_lim').div hden_lim one_ne_zero)
    refine hnum_lim.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with γ hγ
    dsimp [ratio]; push_cast; field_simp [(Real.log_pos hγ).ne', hI_pos.ne']
  obtain ⟨Γ₀, hΓ₀⟩ := Filter.eventually_atTop.mp <| (eventually_gt_atTop 1).and
    ((hw_top.eventually (eventually_ge_atTop 1)).and
      (hΔ_ev.and ((hp_lim.eventually (gt_mem_nhds one_half_pos)).and
        (hratio_lim.eventually (gt_mem_nhds hratio_lt)))))
  refine ⟨max Γ₀ 2, by norm_num, fun γ hγ init ↦ ?_⟩
  rcases hΓ₀ γ ((le_max_left _ _).trans hγ) with ⟨hγ1, hw1, hΔγ, hp_half, hrat_le⟩
  have hlog_pos := Real.log_pos hγ1
  have hbound_real : (w γ : ℝ) + ((w γ + m₁ γ : ℕ) : ℝ) / (1 - p_m γ) ≤
      (1 + ε) * Real.log γ / I :=
    ((div_le_iff₀ (div_pos hlog_pos hI_pos)).mp hrat_le.le).trans_eq (by ring)
  have hsup : ⨆ (init' : QuantizationPolicy τ_min τ_max),
      ∫⁻ ω, ENat.toENNReal (aquteStop P_X Θ₁ θ₀ (w γ) hle init' (Real.log γ) ω)
        ∂(changeMeasure P_X θ₀ θ₁ 0) ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / I) := by
    refine iSup_le fun init' ↦ ?_
    exact (lintegral_aquteStop_le_of_lag_bounds P_X Θ₁ θ₀ θ₁ hw1 hle hM₀_pos
      (fun i' n ω ↦ hM₀_bd (w γ) hle i' n ω) (fun i' s hs ↦ hlag (w γ) hw1 i' s hs)
      (Nat.one_le_ceil_iff.mpr (by positivity))
      (lt_of_lt_of_le (mul_pos hα_pos hlog_pos) hΔγ) (hp_half.trans (by norm_num)) init').trans
      (ENNReal.ofReal_le_ofReal hbound_real)
  exact (aqute_wadd_le_sup_init P_X Θ₁ θ₀ θ₁ (w γ) hle init (Real.log γ)).trans hsup

/-- **Theorem `thm:wadd` (`eq:th1`), asymptotic WADD upper bound for `AQuTe-CUSUM`.**
Under Assumptions `(A1)`–`(A6)` and pre-change regularity `h0`, `h0_cd`, if `w(γ) → ∞` and
`w(γ) / log γ → 0` as `γ → ∞`, then for every `ε > 0` and all sufficiently large `γ`,
`WADD(π, T) ≤ ((1 + ε) * log γ) / KL_M` uniformly over all initial policies `init`. -/
theorem aqute_wadd_upper_bound_asymptotic
    (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (h0_cd : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Set.Icc τ_min τ_max ⊆ U₀ ∧
      ContDiffOn ℝ 2 (cdf (P_X θ₀)) U₀)
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hA4 : AssumptionA4 P_X Θ₁ τ_min τ_max)
    (hA5 : AssumptionA5 P_X θ₁ τ_min τ_max) (hA6 : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max)
    {w : ℝ → ℕ} (hw_top : Tendsto w atTop atTop)
    (hw_littleo : Tendsto (fun γ ↦ (w γ : ℝ) / Real.log γ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : ℝ, 1 < Γ ∧ ∀ γ : ℝ, Γ ≤ γ →
      ∀ init : QuantizationPolicy τ_min τ_max,
        wadd P_X θ₀ θ₁
            (aqutePolicy P_X Θ₁ θ₀ (w γ) (assumptionA6_tau_min_lt_tau_max hA6).le init)
            (aquteStop P_X Θ₁ θ₀ (w γ) (assumptionA6_tau_min_lt_tau_max hA6).le init
              (Real.log γ)) ≤
          ENNReal.ofReal ((1 + ε) * Real.log γ / maxOneBitKL P_X θ₀ θ₁ τ_min τ_max) := by
  obtain ⟨U₀, hU₀_open, hU₀_sub, hcd₀⟩ := h0_cd
  obtain ⟨M₀, hM₀_pos, hM₀_bd⟩ := abs_aquteLLR_le_of_A1_A3 P_X Θ₁ θ₀ θ₁ τ_min τ_max h0
    (hcd₀.continuousOn.mono hU₀_sub) hA1 hA2 hA3
  obtain ⟨C', hC', hlag⟩ := condExp_aquteLLR_lag_bounds P_X Θ₁ θ₀ θ₁ τ_min τ_max h0
    ⟨U₀, hU₀_open, hU₀_sub, hcd₀⟩ hA1 hA2 hA3 hA4 hA5 hA6
  exact aqute_wadd_upper_bound_of_llr_lag_bounds P_X Θ₁ θ₀ θ₁ τ_min τ_max
    (assumptionA6_tau_min_lt_tau_max hA6).le (assumptionA6_maxOneBitKL_pos h0 hA6)
    hM₀_pos hM₀_bd hC' (fun w hw init s hs ↦ (hlag w hw init s hs).1) hw_top hw_littleo hε

/-- Combined first-order asymptotic optimality of `AQuTe-CUSUM` uniting `lem:arl`,
`thm:lower`, and `thm:wadd`. -/
theorem aqute_first_order_asymptotic_optimality
    (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (h0_cd : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Set.Icc τ_min τ_max ⊆ U₀ ∧
      ContDiffOn ℝ 2 (cdf (P_X θ₀)) U₀)
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hA4 : AssumptionA4 P_X Θ₁ τ_min τ_max)
    (hA5 : AssumptionA5 P_X θ₁ τ_min τ_max) (hA6 : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max)
    {w : ℝ → ℕ} (hw_top : Tendsto w atTop atTop)
    (hw_littleo : Tendsto (fun γ ↦ (w γ : ℝ) / Real.log γ) atTop (𝓝 0))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Γ : ℝ, 1 < Γ ∧ ∀ γ : ℝ, Γ ≤ γ →
      ∀ init : QuantizationPolicy τ_min τ_max,
        let hle := (assumptionA6_tau_min_lt_tau_max hA6).le
        let π := aqutePolicy P_X Θ₁ θ₀ (w γ) hle init
        let T := aquteStop P_X Θ₁ θ₀ (w γ) hle init (Real.log γ)
        let KL_M := maxOneBitKL P_X θ₀ θ₁ τ_min τ_max
        ENNReal.ofReal γ < arl P_X θ₀ T ∧
          wadd P_X θ₀ θ₁ π T ≠ ⊤ ∧
          ENNReal.ofReal ((1 - ε) * Real.log γ / KL_M) ≤ wadd P_X θ₀ θ₁ π T ∧
          wadd P_X θ₀ θ₁ π T ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / KL_M) := by
  obtain ⟨Γ_up, _, h_up⟩ := aqute_wadd_upper_bound_asymptotic P_X Θ₁ θ₀ θ₁ τ_min τ_max
    h0 h0_cd hA1 hA2 hA3 hA4 hA5 hA6 hw_top hw_littleo hε0
  obtain ⟨Γ_lo, _, h_lo⟩ := wadd_lower_bound_asymptotic P_X θ₀ θ₁ τ_min τ_max h0
    (bddAbove_oneBitKL_of_A6 hA6) (assumptionA6_maxOneBitKL_pos h0 hA6) hε0 hε1
  obtain ⟨Γ_w, hΓ_w⟩ := Filter.eventually_atTop.mp (hw_top.eventually (eventually_ge_atTop 1))
  refine ⟨max (max Γ_up Γ_lo) (max Γ_w 2), by norm_num, fun γ hγ init ↦ ?_⟩
  have hγ1 : 1 < γ := lt_of_lt_of_le (by norm_num)
    ((le_max_right Γ_w 2).trans ((le_max_right _ _).trans hγ))
  have hw_pos : 0 < w γ := hΓ_w γ (((le_max_left _ _).trans (le_max_right _ _)).trans hγ)
  let hle := (assumptionA6_tau_min_lt_tau_max hA6).le
  let π := aqutePolicy P_X Θ₁ θ₀ (w γ) hle init
  let T := aquteStop P_X Θ₁ θ₀ (w γ) hle init (Real.log γ)
  have harl := aquteStop_arl_gt_of_A1_A2_A3 P_X (θ₀ := θ₀) (θ₁ := θ₁) hw_pos hle init hγ1
    hA1 hA2 hA3
  have hupp := h_up γ (((le_max_left _ _).trans (le_max_left _ _)).trans hγ) init
  exact ⟨harl, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupp,
    h_lo γ (((le_max_right _ _).trans (le_max_left _ _)).trans hγ) π T
      (isStoppingTime_aquteStop P_X Θ₁ θ₀ (w γ) hle init (Real.log γ)) harl.le, hupp⟩

/-- Joint instantiation of first-order asymptotic optimality on the concrete Gaussian location
model `N(θ, 1)` with `θ₀ = 0`, `θ₁ = 2`, `Θ₁ = [1, 3]`, `[τ_min, τ_max] = [3/2, 17/10]`, and
window schedule `w(γ) = ⌈√(log γ)⌉`. -/
theorem gaussian_joint_aqute_optimality {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P_X : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ 1
    let θ₀ : ℝ := 0; let θ₁ : ℝ := 2; let Θ₁ : Set ℝ := Set.Icc 1 3
    let τ_min : ℝ := 3 / 2; let τ_max : ℝ := 17 / 10
    let w : ℝ → ℕ := fun γ ↦ Nat.ceil (Real.sqrt (Real.log γ))
    let hle : τ_min ≤ τ_max := by norm_num
    ∃ Γ : ℝ, 1 < Γ ∧ ∀ γ : ℝ, Γ ≤ γ →
      ∀ init : QuantizationPolicy τ_min τ_max,
        let π := aqutePolicy P_X Θ₁ θ₀ (w γ) hle init
        let T := aquteStop P_X Θ₁ θ₀ (w γ) hle init (Real.log γ)
        let KL_M := maxOneBitKL P_X θ₀ θ₁ τ_min τ_max
        ENNReal.ofReal γ < arl P_X θ₀ T ∧
          wadd P_X θ₀ θ₁ π T ≠ ⊤ ∧
          ENNReal.ofReal ((1 - ε) * Real.log γ / KL_M) ≤ wadd P_X θ₀ θ₁ π T ∧
          wadd P_X θ₀ θ₁ π T ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / KL_M) := by
  let w : ℝ → ℕ := fun γ ↦ Nat.ceil (Real.sqrt (Real.log γ))
  have hsqrt_top : Tendsto (fun γ : ℝ ↦ Real.sqrt (Real.log γ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨Real.exp ((max b 0) ^ 2), fun γ hγ ↦ ?_⟩
    have hlog : (max b 0) ^ 2 ≤ Real.log γ := by
      rw [← Real.log_exp ((max b 0) ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hγ
    exact (le_max_left b 0).trans <| by
      simpa only [Real.sqrt_sq (le_max_right b 0)] using Real.sqrt_le_sqrt hlog
  have hw_top : Tendsto w atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro N
    obtain ⟨Γ, hΓ⟩ :=
      Filter.eventually_atTop.mp (hsqrt_top.eventually (eventually_ge_atTop (N : ℝ)))
    exact ⟨Γ, fun γ hγ ↦ by exact_mod_cast (hΓ γ hγ).trans (Nat.le_ceil _)⟩
  have hw_littleo : Tendsto (fun γ ↦ (w γ : ℝ) / Real.log γ) atTop (𝓝 0) := by
    have hup : Tendsto (fun γ : ℝ ↦ (Real.sqrt (Real.log γ))⁻¹ + (Real.log γ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, add_zero] using
        (tendsto_inv_atTop_zero.comp hsqrt_top).add
          (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with γ hγ
      exact div_nonneg (Nat.cast_nonneg _) (Real.log_pos hγ).le
    · filter_upwards [eventually_gt_atTop 1] with γ hγ
      have hlog_pos := Real.log_pos hγ; have hsq_pos := Real.sqrt_pos.mpr hlog_pos
      have hdiv : (w γ : ℝ) / Real.log γ ≤ (Real.sqrt (Real.log γ) + 1) / Real.log γ :=
        div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le hlog_pos.le
      refine hdiv.trans_eq ?_
      rw [add_div, one_div]; congr 1
      field_simp [hsq_pos.ne', hlog_pos.ne']; rw [Real.sq_sqrt hlog_pos.le]
  obtain ⟨h0, h0_cd⟩ := gaussian_joint_prechange_regularity
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6⟩ := gaussian_joint_A1_to_A6
  exact aqute_first_order_asymptotic_optimality (fun θ ↦ gaussianReal θ 1) (Set.Icc 1 3)
    0 2 (3 / 2) (17 / 10) h0 h0_cd hA1 hA2 hA3 hA4 hA5 hA6 hw_top hw_littleo hε0 hε1

end Papers.arxiv_2608_18391
