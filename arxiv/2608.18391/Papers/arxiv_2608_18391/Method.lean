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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_18391.Model

/-!
# The AQuTe-CUSUM Procedure and Regularity Assumptions `(A1)`–`(A6)`

This module formalizes the Adaptive-Quantization-Threshold CUSUM (`AQuTe-CUSUM`) algorithm,
the auxiliary Shiryaev–Roberts process, and the regularity assumptions `(A1)`–`(A6)` from
Section `sec:MainResult` of Liyan Xie and Martina Cardone,
*Quickest Change Detection in Parametric Models With 1-Bit Measurements* (`arXiv:2608.18391v1`).

## Main declarations

- `Papers.arxiv_2608_18391.windowLogLik`, `Papers.arxiv_2608_18391.windowLogLikSum`,
  `Papers.arxiv_2608_18391.aquteMLE`, `Papers.arxiv_2608_18391.aquteOptThresh`:
  sliding-window 1-bit MLE (`eq:mle_window`) and KL-optimal threshold selection
  (`eq:threshold_selection`).
- `Papers.arxiv_2608_18391.constPrefixPolicy`, `Papers.arxiv_2608_18391.aqutePolicy`,
  `Papers.arxiv_2608_18391.aquteEst`, `Papers.arxiv_2608_18391.aquteLLR`,
  `Papers.arxiv_2608_18391.aquteStat`, `Papers.arxiv_2608_18391.aquteSR`,
  `Papers.arxiv_2608_18391.aquteStop`: adaptive threshold policy, online estimator, one-step
  log-likelihood ratio (`eq:ell`), CUSUM statistic (`eq:statAWLCUSUM`), Shiryaev–Roberts
  auxiliary statistic (`eq:SRStati`), and alarm stopping time (`eq:stAWLCUSUM`).
- `Papers.arxiv_2608_18391.AssumptionA1` – `Papers.arxiv_2608_18391.AssumptionA6`:
  standing regularity assumptions `(A1)`–`(A6)`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult` (`alg:ab_cusum`, `eq:mle_window`, `eq:threshold_selection`,
  `eq:statAWLCUSUM`, `eq:stAWLCUSUM`, `eq:ell`, `eq:SRStati`, `(A1)`–`(A6)`):
  `aquteMLE`, `aquteOptThresh`, `aqutePolicy`, `aquteEst`, `aquteLLR`, `aquteStat`, `aquteSR`,
  `aquteStop`, `AssumptionA1` – `AssumptionA6`.

## Formalization notes

None in this method-definition module; see `Papers/arxiv_2608_18391/README.md`
(`## Formalization Notes`) for `lem:worst-case`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. Sliding-window MLE and KL-optimal threshold selection -/

/-- Window-averaged log-likelihood `L_{t-1,w}(θ) = (1/w) ∑_{s=t-w}^{t-1} log p_B(B_s; θ, τ_s)`. -/
noncomputable def windowLogLik (P_X : ℝ → Measure ℝ) (w : ℕ) (τ_hist : Fin w → ℝ)
    (b_hist : Fin w → ℤ) (θ : ℝ) : ℝ :=
  (w : ℝ)⁻¹ * ∑ i : Fin w, Real.log (bitProb P_X (b_hist i) θ (τ_hist i))

/-- Unnormalized window log-likelihood sum `∑_{s=t-w}^{t-1} log p_B(B_s; θ, τ_s)`. -/
noncomputable def windowLogLikSum (P_X : ℝ → Measure ℝ) (w : ℕ) (τ_hist : Fin w → ℝ)
    (b_hist : Fin w → ℤ) (θ : ℝ) : ℝ :=
  ∑ i : Fin w, Real.log (bitProb P_X (b_hist i) θ (τ_hist i))

theorem windowLogLik_def (P_X : ℝ → Measure ℝ) (w : ℕ) (τ_hist : Fin w → ℝ)
    (b_hist : Fin w → ℤ) (θ : ℝ) :
    windowLogLik P_X w τ_hist b_hist θ =
      (w : ℝ)⁻¹ * ∑ i : Fin w, Real.log (bitProb P_X (b_hist i) θ (τ_hist i)) := (rfl)

theorem windowLogLikSum_def (P_X : ℝ → Measure ℝ) (w : ℕ) (τ_hist : Fin w → ℝ)
    (b_hist : Fin w → ℤ) (θ : ℝ) :
    windowLogLikSum P_X w τ_hist b_hist θ =
      ∑ i : Fin w, Real.log (bitProb P_X (b_hist i) θ (τ_hist i)) := (rfl)

theorem windowLogLik_eq_inv_mul_sum (P_X : ℝ → Measure ℝ) (w : ℕ) (τ_hist : Fin w → ℝ)
    (b_hist : Fin w → ℤ) (θ : ℝ) :
    windowLogLik P_X w τ_hist b_hist θ =
      (w : ℝ)⁻¹ * windowLogLikSum P_X w τ_hist b_hist θ := (rfl)

/-- Sliding-window 1-bit MLE `θ̂ ∈ argmax_{θ ∈ Θ₁} ∑ log p_B(B_s; θ, τ_s)` (`eq:mle_window`). -/
noncomputable def aquteMLE (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (w : ℕ)
    (τ_hist : Fin w → ℝ) (b_hist : Fin w → ℤ) : ℝ :=
  @dite _ (∃ θ ∈ Θ₁, ∀ θ' ∈ Θ₁,
      windowLogLikSum P_X w τ_hist b_hist θ' ≤ windowLogLikSum P_X w τ_hist b_hist θ)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- KL-optimal 1-bit quantization threshold `τ⋆(θ) ∈ argmax_{τ ∈ [τ_min, τ_max]} KL(θ, τ)`
(`eq:threshold_selection`). -/
noncomputable def aquteOptThresh (P_X : ℝ → Measure ℝ) (θ₀ τ_min τ_max θ : ℝ) : ℝ :=
  @dite _ (∃ τ ∈ Set.Icc τ_min τ_max, ∀ τ' ∈ Set.Icc τ_min τ_max,
      oneBitKL P_X θ₀ θ τ' ≤ oneBitKL P_X θ₀ θ τ)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ τ_min)

theorem aquteMLE_mem {P_X : ℝ → Measure ℝ} {Θ₁ : Set ℝ} {w : ℕ}
    {τ_hist : Fin w → ℝ} {b_hist : Fin w → ℤ}
    (hex : ∃ θ ∈ Θ₁, ∀ θ' ∈ Θ₁,
      windowLogLikSum P_X w τ_hist b_hist θ' ≤ windowLogLikSum P_X w τ_hist b_hist θ) :
    aquteMLE P_X Θ₁ w τ_hist b_hist ∈ Θ₁ := by
  rw [aquteMLE, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1

theorem aquteMLE_max {P_X : ℝ → Measure ℝ} {Θ₁ : Set ℝ} {w : ℕ}
    {τ_hist : Fin w → ℝ} {b_hist : Fin w → ℤ}
    (hex : ∃ θ ∈ Θ₁, ∀ θ' ∈ Θ₁,
      windowLogLikSum P_X w τ_hist b_hist θ' ≤ windowLogLikSum P_X w τ_hist b_hist θ)
    {θ' : ℝ} (hθ' : θ' ∈ Θ₁) :
    windowLogLikSum P_X w τ_hist b_hist θ' ≤
      windowLogLikSum P_X w τ_hist b_hist (aquteMLE P_X Θ₁ w τ_hist b_hist) := by
  rw [aquteMLE, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2 θ' hθ'

theorem aquteMLE_eq_of_strictMax {P_X : ℝ → Measure ℝ} {Θ₁ : Set ℝ} {w : ℕ}
    {τ_hist : Fin w → ℝ} {b_hist : Fin w → ℤ} {θ₀ : ℝ} (hmem : θ₀ ∈ Θ₁)
    (hstrict : ∀ θ' ∈ Θ₁, θ' ≠ θ₀ →
      windowLogLikSum P_X w τ_hist b_hist θ' < windowLogLikSum P_X w τ_hist b_hist θ₀) :
    aquteMLE P_X Θ₁ w τ_hist b_hist = θ₀ := by
  have hex : ∃ θ ∈ Θ₁, ∀ θ' ∈ Θ₁,
      windowLogLikSum P_X w τ_hist b_hist θ' ≤ windowLogLikSum P_X w τ_hist b_hist θ :=
    ⟨θ₀, hmem, fun θ' hθ' ↦ by
      by_cases he : θ' = θ₀
      · subst he; exact le_rfl
      · exact (hstrict θ' hθ' he).le⟩
  by_contra hne
  have h1 := aquteMLE_max hex hmem
  have h2 := hstrict (aquteMLE P_X Θ₁ w τ_hist b_hist) (aquteMLE_mem hex) hne
  exact (h2.trans_le h1).false

theorem aquteOptThresh_mem {P_X : ℝ → Measure ℝ} {θ₀ τ_min τ_max θ : ℝ}
    (hle : τ_min ≤ τ_max) :
    aquteOptThresh P_X θ₀ τ_min τ_max θ ∈ Set.Icc τ_min τ_max := by
  rw [aquteOptThresh]
  split_ifs with h
  · exact h.choose_spec.1
  · exact ⟨le_rfl, hle⟩

theorem aquteOptThresh_max {P_X : ℝ → Measure ℝ} {θ₀ τ_min τ_max θ : ℝ}
    (hex : ∃ τ ∈ Set.Icc τ_min τ_max, ∀ τ' ∈ Set.Icc τ_min τ_max,
      oneBitKL P_X θ₀ θ τ' ≤ oneBitKL P_X θ₀ θ τ)
    {τ' : ℝ} (hτ' : τ' ∈ Set.Icc τ_min τ_max) :
    oneBitKL P_X θ₀ θ τ' ≤ oneBitKL P_X θ₀ θ (aquteOptThresh P_X θ₀ τ_min τ_max θ) := by
  rw [aquteOptThresh, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2 τ' hτ'

theorem aquteOptThresh_eq_of_strictMax {P_X : ℝ → Measure ℝ} {θ₀ τ_min τ_max θ τ_star : ℝ}
    (hmem : τ_star ∈ Set.Icc τ_min τ_max)
    (hstrict : ∀ τ' ∈ Set.Icc τ_min τ_max, τ' ≠ τ_star →
      oneBitKL P_X θ₀ θ τ' < oneBitKL P_X θ₀ θ τ_star) :
    aquteOptThresh P_X θ₀ τ_min τ_max θ = τ_star := by
  have hex : ∃ τ ∈ Set.Icc τ_min τ_max, ∀ τ' ∈ Set.Icc τ_min τ_max,
      oneBitKL P_X θ₀ θ τ' ≤ oneBitKL P_X θ₀ θ τ :=
    ⟨τ_star, hmem, fun τ' hτ' ↦ by
      by_cases he : τ' = τ_star
      · subst he; exact le_rfl
      · exact (hstrict τ' hτ' he).le⟩
  by_contra hne
  have h1 : oneBitKL P_X θ₀ θ τ_star ≤
      oneBitKL P_X θ₀ θ (aquteOptThresh P_X θ₀ τ_min τ_max θ) := aquteOptThresh_max hex hmem
  have hmem_opt : aquteOptThresh P_X θ₀ τ_min τ_max θ ∈ Set.Icc τ_min τ_max := by
    rw [aquteOptThresh, dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec.1
  have h2 := hstrict (aquteOptThresh P_X θ₀ τ_min τ_max θ) hmem_opt hne
  exact (h2.trans_le h1).false

/-! ### 2. The AQuTe-CUSUM policy, detection statistic, and stopping time -/

/-- Deterministic `w`-step initial quantization policy `(c₀, …, c_{w-1})` padded with `τ_min`. -/
noncomputable def constPrefixPolicy (w : ℕ) {τ_min τ_max : ℝ} (c : Fin w → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc τ_min τ_max) (hle : τ_min ≤ τ_max) :
    QuantizationPolicy τ_min τ_max where
  step n _ := if h : n < w then c ⟨n, h⟩ else τ_min
  mem_Icc n _ := by
    split_ifs with h
    · exact hc ⟨n, h⟩
    · exact ⟨le_rfl, hle⟩

/-- Definitional formula for `constPrefixPolicy`. -/
theorem constPrefixPolicy_def (w : ℕ) {τ_min τ_max : ℝ} (c : Fin w → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc τ_min τ_max) (hle : τ_min ≤ τ_max) :
    constPrefixPolicy w c hc hle =
      ⟨fun n _ ↦ if h : n < w then c ⟨n, h⟩ else τ_min,
        fun n _ ↦ by
          split_ifs with h
          · exact hc ⟨n, h⟩
          · exact ⟨le_rfl, hle⟩⟩ := (rfl)

@[simp]
theorem constPrefixPolicy_step (w : ℕ) {τ_min τ_max : ℝ} (c : Fin w → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc τ_min τ_max) (hle : τ_min ≤ τ_max)
    (n : ℕ) (hist : Fin n → ℤ) :
    (constPrefixPolicy w c hc hle).step n hist =
      if h : n < w then c ⟨n, h⟩ else τ_min := (rfl)

private noncomputable def aqutePolicyStep (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) (τ_min τ_max : ℝ) (init : QuantizationPolicy τ_min τ_max) :
    (n : ℕ) → (Fin n → ℤ) → ℝ
  | n, hist =>
    if h : 0 < w ∧ w ≤ n then
      let τ_win : Fin w → ℝ := fun i ↦
        have hlt : n - w + i.1 < n := by omega
        aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init (n - w + i.1)
          (fun j ↦ hist ⟨j.1, lt_trans j.2 hlt⟩)
      let b_win : Fin w → ℤ := fun i ↦
        have hlt : n - w + i.1 < n := by omega
        hist ⟨n - w + i.1, hlt⟩
      aquteOptThresh P_X θ₀ τ_min τ_max (aquteMLE P_X Θ₁ w τ_win b_win)
    else init.step n hist
termination_by n => n

private lemma aqutePolicyStep_mem_Icc (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) (n : ℕ) (hist : Fin n → ℤ) :
    aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init n hist ∈ Set.Icc τ_min τ_max := by
  rw [aqutePolicyStep]
  split_ifs
  · exact aquteOptThresh_mem hle
  · exact init.mem_Icc n hist

/-- The AQuTe-CUSUM quantization policy `π` (`eq:threshold_selection`) using initial policy `init`
for `n < w` and `aquteOptThresh (aquteMLE ...)` for `n ≥ w`. -/
noncomputable def aqutePolicy (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) : QuantizationPolicy τ_min τ_max where
  step := aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init
  mem_Icc := aqutePolicyStep_mem_Icc P_X Θ₁ θ₀ w hle init

/-- Online sliding-window MLE `θ̂_n` at step `n` under the AQuTe-CUSUM policy (`eq:mle_window`). -/
noncomputable def aquteEst (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  aquteMLE P_X Θ₁ w
    (fun i ↦ threshSeq π (n - w + i.1) ω)
    (fun i ↦ bitSeq π (n - w + i.1) ω)

theorem aqutePolicy_threshSeq_of_lt (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) {n : ℕ} (hn : n < w) (ω : ℕ → ℝ) :
    threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω =
      init.step n (bitPrefix (aqutePolicy P_X Θ₁ θ₀ w hle init) ω n) := by
  rw [threshSeq_def]
  change aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init n _ = _
  rw [aqutePolicyStep]
  split_ifs with h
  · omega
  · rfl

theorem aqutePolicy_threshSeq_of_ge (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    {w : ℕ} (hw : 0 < w) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) {n : ℕ} (hn : w ≤ n) (ω : ℕ → ℝ) :
    threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω =
      aquteOptThresh P_X θ₀ τ_min τ_max (aquteEst P_X Θ₁ θ₀ w hle init n ω) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  rw [threshSeq_def]
  change aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init n (bitPrefix π ω n) = _
  rw [aqutePolicyStep]
  split_ifs with h
  · have hτ : (fun i : Fin w ↦
        aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init (n - w + i.1)
          (fun j ↦ bitPrefix π ω n ⟨j.1, lt_trans j.2 (by omega)⟩)) =
        fun i : Fin w ↦ threshSeq π (n - w + i.1) ω := by
      ext i
      rw [threshSeq_def]
      change aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init (n - w + i.1) _ =
        aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init (n - w + i.1) (bitPrefix π ω (n - w + i.1))
      refine congrArg (aqutePolicyStep P_X Θ₁ θ₀ w τ_min τ_max init (n - w + i.1)) ?_
      ext j
      exact (bitPrefix_apply π ω n ⟨j.1, by omega⟩).trans
        (bitPrefix_apply π ω (n - w + i.1) j).symm
    have hb : (fun i : Fin w ↦ bitPrefix π ω n ⟨n - w + i.1, by omega⟩) =
        fun i : Fin w ↦ bitSeq π (n - w + i.1) ω := by
      ext i; exact bitPrefix_apply π ω n ⟨n - w + i.1, by omega⟩
    rw [aquteEst]
    exact congrArg (aquteOptThresh P_X θ₀ τ_min τ_max)
      (congrArg₂ (aquteMLE P_X Θ₁ w) hτ hb)
  · exact absurd ⟨hw, hn⟩ h

theorem measurable_aquteEst_filtration (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) {n : ℕ} (hn : w ≤ n) :
    Measurable[bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init) n]
      (aquteEst P_X Θ₁ θ₀ w hle init n) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let f : (Fin n → ℤ) → ℝ := fun hist ↦
    aquteMLE P_X Θ₁ w
      (fun i ↦ π.step (n - w + i.1) (fun j ↦ hist ⟨j.1, by omega⟩))
      (fun i ↦ hist ⟨n - w + i.1, by omega⟩)
  have heq : aquteEst P_X Θ₁ θ₀ w hle init n = fun ω ↦ f (bitPrefix π ω n) := by
    ext ω
    rw [aquteEst]
    dsimp [f]
    have hτ : (fun i : Fin w ↦ threshSeq π (n - w + i.1) ω) =
        fun i : Fin w ↦ π.step (n - w + i.1) (fun j ↦ bitPrefix π ω n ⟨j.1, by omega⟩) := by
      ext i
      rw [threshSeq_def]
      refine congrArg (π.step (n - w + i.1)) ?_
      ext j
      exact (bitPrefix_apply π ω (n - w + i.1) j).trans
        (bitPrefix_apply π ω n ⟨j.1, by omega⟩).symm
    have hb : (fun i : Fin w ↦ bitSeq π (n - w + i.1) ω) =
        fun i : Fin w ↦ bitPrefix π ω n ⟨n - w + i.1, by omega⟩ := by
      ext i; exact (bitPrefix_apply π ω n ⟨n - w + i.1, by omega⟩).symm
    exact congrArg₂ (aquteMLE P_X Θ₁ w) hτ hb
  rw [heq]
  exact (measurable_of_countable f).comp (measurable_bitPrefix_filtration π n)

/-- One-step adaptive log-likelihood ratio `ℓ_{n+1}` (`eq:ell`) at step `n`. -/
noncomputable def aquteLLR (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  Real.log (bitProb P_X (bitSeq π n ω) (aquteEst P_X Θ₁ θ₀ w hle init n ω) (threshSeq π n ω) /
    bitProb P_X (bitSeq π n ω) θ₀ (threshSeq π n ω))

/-- AQuTe-CUSUM detection statistic `S_t` (`eq:statAWLCUSUM`): `S_t = 0` for `t ≤ w` and
`S_{m+1} = max(S_m, 0) + ℓ_{m+1}` for `m ≥ w`. -/
noncomputable def aquteStat (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, ω =>
    if m < w then 0
    else max (aquteStat P_X Θ₁ θ₀ w hle init m ω) 0 +
      aquteLLR P_X Θ₁ θ₀ w hle init m ω

/-- Shiryaev–Roberts auxiliary statistic `L_t` (`eq:SRStati`): `L_t = 0` for `t ≤ w` and
`L_{m+1} = (L_m + 1) * exp(ℓ_{m+1})` for `m ≥ w`. -/
noncomputable def aquteSR (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, ω =>
    if m < w then 0
    else (aquteSR P_X Θ₁ θ₀ w hle init m ω + 1) *
      Real.exp (aquteLLR P_X Θ₁ θ₀ w hle init m ω)

/-- AQuTe-CUSUM stopping time `T = inf { t > w : S_t ≥ ν }` (`eq:stAWLCUSUM`) in `WithTop ℕ`. -/
noncomputable def aquteStop (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) (ν : ℝ) (ω : ℕ → ℝ) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {t : ℕ | w < t ∧ ν ≤ aquteStat P_X Θ₁ θ₀ w hle init t ω})

theorem aquteStat_of_le (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) {t : ℕ} (ht : t ≤ w) (ω : ℕ → ℝ) :
    aquteStat P_X Θ₁ θ₀ w hle init t ω = 0 := by
  cases t with
  | zero => rfl
  | succ m =>
    rw [aquteStat]
    split_ifs with h
    · rfl
    · omega

theorem aquteStat_succ_of_ge (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) {m : ℕ} (hm : w ≤ m) (ω : ℕ → ℝ) :
    aquteStat P_X Θ₁ θ₀ w hle init (m + 1) ω =
      max (aquteStat P_X Θ₁ θ₀ w hle init m ω) 0 +
        aquteLLR P_X Θ₁ θ₀ w hle init m ω := by
  rw [aquteStat]
  split_ifs with h
  · omega
  · rfl

theorem aquteSR_of_le (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) {t : ℕ} (ht : t ≤ w) (ω : ℕ → ℝ) :
    aquteSR P_X Θ₁ θ₀ w hle init t ω = 0 := by
  cases t with
  | zero => rfl
  | succ m =>
    rw [aquteSR]
    split_ifs with h
    · rfl
    · omega

theorem aquteSR_succ_of_ge (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) {m : ℕ} (hm : w ≤ m) (ω : ℕ → ℝ) :
    aquteSR P_X Θ₁ θ₀ w hle init (m + 1) ω =
      (aquteSR P_X Θ₁ θ₀ w hle init m ω + 1) *
        Real.exp (aquteLLR P_X Θ₁ θ₀ w hle init m ω) := by
  rw [aquteSR]
  split_ifs with h
  · omega
  · rfl

/-! ### 3. Regularity Assumptions `(A1)`–`(A6)` -/

/-- Assumption `(A1)`: `Θ₁ ⊂ ℝ` is compact and the true post-change parameter `θ₁` lies in the
interior of `Θ₁`. -/
def AssumptionA1 (Θ₁ : Set ℝ) (θ₁ : ℝ) : Prop :=
  IsCompact Θ₁ ∧ θ₁ ∈ interior Θ₁

/-- Assumption `(A2)`: `q(θ, τ) = cdf (P_X θ) τ` is jointly `C^3` on an open neighborhood of
`Θ₁ × [τ_min, τ_max]` (ensuring continuous, uniformly bounded partials up to order `3`). -/
def AssumptionA2 (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (τ_min τ_max : ℝ) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Θ₁ ×ˢ Set.Icc τ_min τ_max ⊆ U ∧
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ cdf (P_X p.1) p.2) U

/-- Assumption `(A3)`: there exists `δ ∈ (0, 1/2)` such that `δ ≤ q(θ, τ) ≤ 1 - δ` for all
`(θ, τ) ∈ Θ₁ × [τ_min, τ_max]`. -/
def AssumptionA3 (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (τ_min τ_max : ℝ) : Prop :=
  ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max,
    δ ≤ cdf (P_X θ) τ ∧ cdf (P_X θ) τ ≤ 1 - δ

/-- Assumption `(A4)` (uniform identifiability): for every `ε > 0` there exists `c_ε > 0` such
that `D(θ, u; τ) ≥ c_ε` whenever `θ, u ∈ Θ₁`, `|u - θ| ≥ ε`, and `τ ∈ [τ_min, τ_max]`. -/
def AssumptionA4 (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (τ_min τ_max : ℝ) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∀ θ ∈ Θ₁, ∀ u ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max,
    ε ≤ |u - θ| → c ≤ klDistance P_X θ u τ

/-- Assumption `(A5)` (uniform 1-bit Fisher information lower bound at `θ₁`): there exists
`I₀ > 0` such that `(∂_θ q(θ₁, τ))^2 / (q(θ₁, τ) (1 - q(θ₁, τ))) ≥ I₀` for all
`τ ∈ [τ_min, τ_max]`. -/
def AssumptionA5 (P_X : ℝ → Measure ℝ) (θ₁ τ_min τ_max : ℝ) : Prop :=
  ∃ I₀ > 0, ∀ τ ∈ Set.Icc τ_min τ_max,
    I₀ ≤ (deriv (fun θ ↦ cdf (P_X θ) τ) θ₁) ^ 2 /
      (cdf (P_X θ₁) τ * (1 - cdf (P_X θ₁) τ))

/-- Assumption `(A6)`: in a neighborhood of `θ₁`, the KL-optimal threshold `τ⋆(θ)` on
`[τ_min, τ_max]` is unique and interior, and `∂_{ττ}^2 KL(θ₁, τ⋆(θ₁)) < 0`. -/
def AssumptionA6 (P_X : ℝ → Measure ℝ) (θ₀ θ₁ τ_min τ_max : ℝ) : Prop :=
  ∃ r > 0, ∃ τ_star : ℝ → ℝ,
    (∀ θ ∈ Metric.ball θ₁ r,
      τ_star θ ∈ interior (Set.Icc τ_min τ_max) ∧
        ∀ τ ∈ Set.Icc τ_min τ_max, τ ≠ τ_star θ →
          oneBitKL P_X θ₀ θ τ < oneBitKL P_X θ₀ θ (τ_star θ)) ∧
    iteratedDeriv 2 (oneBitKL P_X θ₀ θ₁) (τ_star θ₁) < 0

end Papers.arxiv_2608_18391
