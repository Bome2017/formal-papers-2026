module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Caldas, Ruben Belo, Cláudia
   Soares, "AdamX: Cosine similarity meets gradient descent", arXiv:2609.11867 (v1),
   https://arxiv.org/abs/2609.11867. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11867.Defs

/-!
# One-Step Adaptive Projected-Gradient Bound and Envelope Monotonicity

Formalization of Lemma 1 (, `samplepaper.tex:347-366`) and the monotonicity
properties of the second-moment and step-size envelopes for AdamX-OCO (`Algorithm 2`,
):

1. **Weighted polarization and Young inequalities**:
   `diagWeightedInner_polarization` (`samplepaper.tex:363`) and
   `inner_le_half_diagWeightedNormSq_add` (`samplepaper.tex:365`).
2. **One-step adaptive projected-gradient bound**:
   `oneStep_adaptive_proj_bound_general`, `oneStep_adaptive_proj_bound` (`samplepaper.tex:350`),
   and `oneStep_adaptive_proj_bound_H` (`samplepaper.tex:353`).
3. **Feasibility and envelope monotonicity along Algorithm 2**:
   `ocoIterate_mem`, `ocoSecondMomentMax_mono`, `ocoStepEnvelope_antitone`,
   `ocoMetricDiagH_mono`, and `ocoMetricDiagA_mono` (`samplepaper.tex:326,531`).

## Main declarations

- `Papers.arxiv_2609_11867.diagWeightedInner_polarization`,
  `Papers.arxiv_2609_11867.inner_le_half_diagWeightedNormSq_add`.
- `Papers.arxiv_2609_11867.oneStep_adaptive_proj_bound_general`,
  `Papers.arxiv_2609_11867.oneStep_adaptive_proj_bound`,
  `Papers.arxiv_2609_11867.oneStep_adaptive_proj_bound_H`.
- `Papers.arxiv_2609_11867.ocoIterate_mem`,
  `Papers.arxiv_2609_11867.ocoSecondMomentMax_mono`,
  `Papers.arxiv_2609_11867.ocoStepEnvelope_antitone`,
  `Papers.arxiv_2609_11867.ocoMetricDiagH_mono`,
  `Papers.arxiv_2609_11867.ocoMetricDiagA_mono`.

## Source correspondence

- `samplepaper.tex:347-366`: `diagWeightedInner_polarization`,
  `inner_le_half_diagWeightedNormSq_add`, `oneStep_adaptive_proj_bound_general`,
  `oneStep_adaptive_proj_bound`, `oneStep_adaptive_proj_bound_H`.
- `samplepaper.tex:326,531`: `ocoSecondMomentMax_mono`, `ocoStepEnvelope_antitone`,
  `ocoMetricDiagH_mono`, `ocoMetricDiagA_mono`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2609_11867

/-! ### 1. Weighted Polarization, Weighted Young Inequality, and Lemma 1 -/

section OneStepBound

variable {d : ℕ}

/-- Three-point polarization identity in the `diag(w)`-weighted inner product
(`samplepaper.tex:363`):
`2 * ⟪θ - θPlus, diag(w)(θ - u)⟫ = ‖θ - θPlus‖_w^2 + ‖θ - u‖_w^2 - ‖θPlus - u‖_w^2`. -/
theorem diagWeightedInner_polarization (w : Fin d → ℝ)
    (θ θPlus u : EuclideanSpace ℝ (Fin d)) :
    2 * diagWeightedInner w (θ - θPlus) (θ - u) =
      diagWeightedNormSq w (θ - θPlus) + diagWeightedNormSq w (θ - u) -
        diagWeightedNormSq w (θPlus - u) := by
  simp only [diagWeightedInner_def, diagWeightedNormSq_def, PiLp.sub_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Weighted Young's inequality (`samplepaper.tex:365`): for strictly positive diagonal weights
`w : Fin d → ℝ`,
`⟪g, θ - θPlus⟫_ℝ ≤ (1 / 2) * ‖g‖_{diag(w)⁻¹}^2 + (1 / 2) * ‖θ - θPlus‖_{diag(w)}^2`. -/
theorem inner_le_half_diagWeightedNormSq_add {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    (g θ θPlus : EuclideanSpace ℝ (Fin d)) :
    ⟪g, θ - θPlus⟫_ℝ ≤
      (1 / 2) * diagWeightedNormSq (fun i ↦ (w i)⁻¹) g +
        (1 / 2) * diagWeightedNormSq w (θ - θPlus) := by
  rw [PiLp.inner_apply, diagWeightedNormSq_def, diagWeightedNormSq_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  rw [mul_comm (θ i - θPlus i) (g i)]
  have hwi : 0 < w i := hw i
  have hwi_ne : w i ≠ 0 := hwi.ne'
  have hsq : 0 ≤ (g i - w i * (θ i - θPlus i)) ^ 2 / w i :=
    div_nonneg (sq_nonneg _) hwi.le
  have hid :
      (g i - w i * (θ i - θPlus i)) ^ 2 / w i =
        (w i)⁻¹ * g i ^ 2 + w i * (θ i - θPlus i) ^ 2 - 2 * (g i * (θ i - θPlus i)) := by
    field_simp [hwi_ne]
    ring
  linarith

/-- General one-step adaptive projected-gradient inequality (,
`samplepaper.tex:347-366`) for any strictly positive diagonal metric `w : Fin d → ℝ` on a nonempty
compact convex set `K`: for `p = diagWeightedProj w hw K (θ - diagInvVec w g)` and every `u ∈ K`,
`⟪g, θ - u⟫_ℝ ≤ (1 / 2) * (‖θ - u‖_w^2 - ‖p - u‖_w^2) + (1 / 2) * ‖g‖_{w⁻¹}^2`. -/
theorem oneStep_adaptive_proj_bound_general {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKcp : IsCompact K)
    (hKcv : Convex ℝ K) (θ g : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ K) :
    ⟪g, θ - u⟫_ℝ ≤
      (1 / 2) *
          (diagWeightedNormSq w (θ - u) -
            diagWeightedNormSq w (diagWeightedProj w hw K (θ - diagInvVec w g) - u)) +
        (1 / 2) * diagWeightedNormSq (fun i ↦ (w i)⁻¹) g := by
  set p := diagWeightedProj w hw K (θ - diagInvVec w g)
  have hopt : 0 ≤ ⟪g, u - p⟫_ℝ + diagWeightedInner w (p - θ) (u - p) :=
    diagWeightedProj_subgrad_optimality hw hKne hKcp hKcv θ g hu
  have hpol := diagWeightedInner_polarization w θ p u
  have hyoung := inner_le_half_diagWeightedNormSq_add hw g θ p
  have hinner_split : ⟪g, θ - u⟫_ℝ = ⟪g, θ - p⟫_ℝ + ⟪g, p - u⟫_ℝ := by
    rw [← inner_add_right, show (θ - p) + (p - u) = θ - u by abel]
  have hinner_neg : ⟪g, p - u⟫_ℝ = -⟪g, u - p⟫_ℝ := by
    rw [show p - u = -(u - p) by abel, inner_neg_right]
  have hdiag_neg :
      diagWeightedInner w (p - θ) (u - p) = -diagWeightedInner w (θ - p) (u - p) := by
    rw [show p - θ = -(θ - p) by abel]
    simp only [diagWeightedInner_def, PiLp.neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiag_split :
      diagWeightedInner w (θ - p) (u - p) =
        diagWeightedNormSq w (θ - p) - diagWeightedInner w (θ - p) (θ - u) := by
    rw [← diagWeightedInner_self, ← diagWeightedInner_sub_right,
      show (θ - p) - (θ - u) = u - p by abel]
  linarith

/-- **Lemma 1 (, first form, `samplepaper.tex:350`)**: along Algorithm 2, for every round `t ≥
1` and every `u ∈ K`,
`⟪g_t, θ_t - u⟫ ≤ (1 / 2) * (‖θ_t - u‖_{A_t}^2 - ‖θ_{t+1} - u‖_{A_t}^2) +`
`(1 / 2) * ‖g_t‖_{A_t⁻¹}^2`. -/
theorem oneStep_adaptive_proj_bound (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKcp : IsCompact K)
    (hKcv : Convex ℝ K) (θ₁ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    ⟪g t, ocoIterate cfg g hcfg K θ₁ t - u⟫_ℝ ≤
      (1 / 2) *
          (diagWeightedNormSq (ocoMetricDiagA cfg g t) (ocoIterate cfg g hcfg K θ₁ t - u) -
            diagWeightedNormSq (ocoMetricDiagA cfg g t)
              (ocoIterate cfg g hcfg K θ₁ (t + 1) - u)) +
        (1 / 2) * diagWeightedNormSq (fun i ↦ (ocoMetricDiagA cfg g t i)⁻¹) (g t) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [ocoIterate_succ_succ]
  exact oneStep_adaptive_proj_bound_general (ocoMetricDiagA_pos cfg g hcfg (by omega))
    hKne hKcp hKcv (ocoIterate cfg g hcfg K θ₁ (m + 1)) (g (m + 1)) hu

/-- **Lemma 1 (, second form, `samplepaper.tex:353`)**: equivalent bound in
terms of the diagonal preconditioner `H_t` and step-size envelope `q_t` (`A_t = H_t / q_t`):
`⟪g_t, θ_t - u⟫ ≤ (1 / (2 q_t)) * (‖θ_t - u‖_{H_t}^2 - ‖θ_{t+1} - u‖_{H_t}^2) +`
`(q_t / 2) * ‖g_t‖_{H_t⁻¹}^2`. -/
theorem oneStep_adaptive_proj_bound_H (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKcp : IsCompact K)
    (hKcv : Convex ℝ K) (θ₁ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    ⟪g t, ocoIterate cfg g hcfg K θ₁ t - u⟫_ℝ ≤
      (1 / (2 * ocoStepEnvelope cfg g t)) *
          (diagWeightedNormSq (ocoMetricDiagH cfg g t) (ocoIterate cfg g hcfg K θ₁ t - u) -
            diagWeightedNormSq (ocoMetricDiagH cfg g t)
              (ocoIterate cfg g hcfg K θ₁ (t + 1) - u)) +
        (ocoStepEnvelope cfg g t / 2) *
          diagWeightedNormSq (fun i ↦ (ocoMetricDiagH cfg g t i)⁻¹) (g t) := by
  have h1 := oneStep_adaptive_proj_bound cfg g hcfg hKne hKcp hKcv θ₁ ht hu
  have hA_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      diagWeightedNormSq (ocoMetricDiagA cfg g t) x =
        (1 / ocoStepEnvelope cfg g t) * diagWeightedNormSq (ocoMetricDiagH cfg g t) x := by
    intro x
    simp only [diagWeightedNormSq_def, ocoMetricDiagA_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hA_inv :
      diagWeightedNormSq (fun i ↦ (ocoMetricDiagA cfg g t i)⁻¹) (g t) =
        ocoStepEnvelope cfg g t *
          diagWeightedNormSq (fun i ↦ (ocoMetricDiagH cfg g t i)⁻¹) (g t) := by
    simp only [diagWeightedNormSq_def, ocoMetricDiagA_def, inv_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hA_norm, hA_norm, hA_inv] at h1
  linarith [show (1 / 2) *
      ((1 / ocoStepEnvelope cfg g t) *
          diagWeightedNormSq (ocoMetricDiagH cfg g t) (ocoIterate cfg g hcfg K θ₁ t - u) -
        (1 / ocoStepEnvelope cfg g t) *
          diagWeightedNormSq (ocoMetricDiagH cfg g t)
            (ocoIterate cfg g hcfg K θ₁ (t + 1) - u)) +
      (1 / 2) * (ocoStepEnvelope cfg g t *
        diagWeightedNormSq (fun i ↦ (ocoMetricDiagH cfg g t i)⁻¹) (g t)) =
    (1 / (2 * ocoStepEnvelope cfg g t)) *
        (diagWeightedNormSq (ocoMetricDiagH cfg g t) (ocoIterate cfg g hcfg K θ₁ t - u) -
          diagWeightedNormSq (ocoMetricDiagH cfg g t)
            (ocoIterate cfg g hcfg K θ₁ (t + 1) - u)) +
      (ocoStepEnvelope cfg g t / 2) *
        diagWeightedNormSq (fun i ↦ (ocoMetricDiagH cfg g t i)⁻¹) (g t) by ring]

end OneStepBound

/-! ### 2. Feasibility and Monotonicity of Envelopes along Algorithm 2 -/

section EnvelopeMonotonicity

variable {d : ℕ}

/-- Every iterate `ocoIterate cfg g hcfg K θ₁ t` lies in `K` when `θ₁ ∈ K` and `K` is compact and
convex (`samplepaper.tex:314`). -/
theorem ocoIterate_mem (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKcp : IsCompact K) (hKcv : Convex ℝ K)
    {θ₁ : EuclideanSpace ℝ (Fin d)} (hθ₁ : θ₁ ∈ K) :
    ∀ t : ℕ, ocoIterate cfg g hcfg K θ₁ t ∈ K
  | 0 => hθ₁
  | 1 => hθ₁
  | n + 2 => by
    rw [ocoIterate_succ_succ]
    exact diagWeightedProj_mem (ocoMetricDiagA_pos cfg g hcfg (by omega))
      ⟨θ₁, hθ₁⟩ hKcp hKcv _

/-- One-step monotonicity `ṽ_{t,i} ≤ ṽ_{t+1,i}` (`samplepaper.tex:307,531`). -/
theorem ocoSecondMomentMax_mono_succ (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    ocoSecondMomentMax cfg g t i ≤ ocoSecondMomentMax cfg g (t + 1) i := by
  rw [ocoSecondMomentMax_succ]
  exact le_max_left _ _

/-- Monotonicity `s ≤ t → ṽ_{s,i} ≤ ṽ_{t,i}` of the second-moment envelope
(`samplepaper.tex:307,531`). -/
theorem ocoSecondMomentMax_mono (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {s t : ℕ} (hst : s ≤ t) (i : Fin d) :
    ocoSecondMomentMax cfg g s i ≤ ocoSecondMomentMax cfg g t i := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (ocoSecondMomentMax_mono_succ cfg g k i)

/-- One-step antitone property `q_{t+1} ≤ q_t` for `t ≥ 1` (`samplepaper.tex:312,531`). -/
theorem ocoStepEnvelope_antitone_succ (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    ocoStepEnvelope cfg g (t + 1) ≤ ocoStepEnvelope cfg g t := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [ocoStepEnvelope_succ_succ]
  exact min_le_left _ _

/-- Antitone property `1 ≤ s → s ≤ t → q_t ≤ q_s` of the step-size envelope
(`samplepaper.tex:312,531`). -/
theorem ocoStepEnvelope_antitone (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    ocoStepEnvelope cfg g t ≤ ocoStepEnvelope cfg g s := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ k hsk ih => exact (ocoStepEnvelope_antitone_succ cfg g (hs.trans hsk)).trans ih

/-- Coordinate-wise monotonicity `s ≤ t → H_{s,i} ≤ H_{t,i}` of the diagonal preconditioner
(`samplepaper.tex:313,531`). -/
theorem ocoMetricDiagH_mono (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {s t : ℕ} (hst : s ≤ t) (i : Fin d) :
    ocoMetricDiagH cfg g s i ≤ ocoMetricDiagH cfg g t i := by
  simp only [ocoMetricDiagH_def]
  exact add_le_add_left (Real.sqrt_le_sqrt (ocoSecondMomentMax_mono cfg g hst i)) cfg.eps

/-- Coordinate-wise monotonicity `1 ≤ s → s ≤ t → A_{s,i} ≤ A_{t,i}` of the effective diagonal
metric `A_t = H_t / q_t` (`samplepaper.tex:326,531`). -/
theorem ocoMetricDiagA_mono (cfg : AdamXOCOParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hcfg : cfg.IsAdmissible) {s t : ℕ}
    (hs : 1 ≤ s) (hst : s ≤ t) (i : Fin d) :
    ocoMetricDiagA cfg g s i ≤ ocoMetricDiagA cfg g t i := by
  simp only [ocoMetricDiagA_def]
  have hHt : 0 ≤ ocoMetricDiagH cfg g t i :=
    (ocoMetricDiagH_pos cfg g hcfg.2.2.2.1 t i).le
  have hqt : 0 < ocoStepEnvelope cfg g t :=
    ocoStepEnvelope_pos_of_admissible cfg g hcfg t (hs.trans hst)
  exact div_le_div₀ hHt (ocoMetricDiagH_mono cfg g hst i) hqt
    (ocoStepEnvelope_antitone cfg g hs hst)

end EnvelopeMonotonicity

end Papers.arxiv_2609_11867
