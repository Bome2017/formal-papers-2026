module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.CauchyReduction
public import Papers.arxiv_2603_10230.Defs

import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm

/-!
# TR-IP-SSQP Subproblems, Normal-Tangential Decomposition, and Subspace Cauchy Steps

Unscaled and rescaled quadratic subproblem equivalence, normal-tangential step decomposition,
orthonormal null-space basis invariance, and constructive existence of the subspace Cauchy
tangential step for the TR-IP-SSQP method (`arXiv:2603.10230v1`, Sections 2.1 and 2.2):

1. **Unscaled and rescaled SQP subproblems**: `unscaledSubproblemObj`,
   `IsUnscaledSubproblemFeasible`, `rescaledSubproblemObj`, `IsRescaledSubproblemFeasible`, and
   exact equivalence `rescaledSubproblem_equiv`.
2. **Normal step and trust-region / fraction-to-boundary decomposition**: `normalRadius`,
   `tangentialRadius`, `unscaledNormalDir`, division-by-zero-guarded scaling `normalStepScale`,
   and `rescaledNormalStep`.
3. **Tangential subproblem, basis invariance, and subspace Cauchy step**: `tangentialQuadObj`,
   curvature-guarded `cauchyRadius`, `IsTangentialStep`, `norm_nullSpaceBasis_eq`,
   `subspaceCauchyStep`, and `isTangentialStep_subspaceCauchyStep`.

## Main declarations

- `Papers.arxiv_2603_10230.unscaledSubproblemObj`, `IsUnscaledSubproblemFeasible`,
  `rescaledSubproblemObj`, `IsRescaledSubproblemFeasible`, `rescaledSubproblem_equiv`
- `Papers.arxiv_2603_10230.normalRadius`, `tangentialRadius`, `unscaledNormalDir`,
  `normalStepScale`, `rescaledNormalStep`
- `Papers.arxiv_2603_10230.tangentialQuadObj`, `cauchyRadius`, `IsTangentialStep`,
  `norm_nullSpaceBasis_eq`, `subspaceCauchyStep`, `isTangentialStep_subspaceCauchyStep`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec2.tex`):

- `sec2.tex:46-86`:
  `unscaledSubproblemObj`, `IsUnscaledSubproblemFeasible`, `rescaledSubproblemObj`,
  `IsRescaledSubproblemFeasible`, `rescaledSubproblem_equiv`.
- `sec2.tex:100-127`: `normalRadius`, `tangentialRadius`,
  `unscaledNormalDir`, `normalStepScale`, `rescaledNormalStep`.
- `sec2.tex:131-161`: `tangentialQuadObj`, `cauchyRadius`,
  `IsTangentialStep`, `norm_nullSpaceBasis_eq`, `subspaceCauchyStep`,
  `isTangentialStep_subspaceCauchyStep`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Unscaled and Rescaled TR-IP-SSQP Subproblems -/

/-- Unscaled quadratic objective of the TR-IP-SSQP subproblem. -/
noncomputable def unscaledSubproblemObj {d n : ℕ}
    (barG : EuclideanSpace ℝ (Fin d)) (barH : Matrix (Fin d) (Fin d) ℝ)
    (θ : ℝ) (s : EuclideanSpace ℝ (Fin n))
    (dx : EuclideanSpace ℝ (Fin d)) (ds : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪barG, dx⟫_ℝ - θ * ⟪onesVec n, (slackDiagInv s).toEuclideanLin ds⟫_ℝ +
    (1 / 2 : ℝ) * ⟪dx, barH.toEuclideanLin dx⟫_ℝ +
    (1 / 2 : ℝ) * θ * ‖(slackDiagInv s).toEuclideanLin ds‖ ^ 2

/-- Unscaled feasibility conditions of the TR-IP-SSQP subproblem. -/
def IsUnscaledSubproblemFeasible {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (εs Δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (dx : EuclideanSpace ℝ (Fin d)) (ds : EuclideanSpace ℝ (Fin n)) : Prop :=
  c x + (jacobianMatrix c x).toEuclideanLin dx = 0 ∧
    h x + s + (jacobianMatrix h x).toEuclideanLin dx + ds = 0 ∧
    ‖vcat dx ((slackDiagInv s).toEuclideanLin ds)‖ ≤ Δ ∧
    ∀ i : Fin n, (1 - εs) * s i ≤ s i + ds i

/-- Rescaled quadratic objective `ψ̄_kᵀ d̃_k + (1/2) d̃_kᵀ W̄_k d̃_k` of the TR-IP-SSQP
subproblem. -/
noncomputable def rescaledSubproblemObj {d n : ℕ}
    (barG : EuclideanSpace ℝ (Fin d)) (barH : Matrix (Fin d) (Fin d) ℝ)
    (θ : ℝ) (dTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  ⟪estPsi barG θ, dTilde⟫_ℝ +
    (1 / 2 : ℝ) * ⟪dTilde, (augmentedHessian barH θ).toEuclideanLin dTilde⟫_ℝ

/-- Rescaled feasibility conditions `ϑ_k + A_k d̃_k = 0`, `‖d̃_k‖ ≤ Δ_k`, `Δ̃s_k ≥ -ε_s e`. -/
def IsRescaledSubproblemFeasible {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (εs Δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (dTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : Prop :=
  constraintResidual c h x s + (augmentedJacobian c h x s).toEuclideanLin dTilde = 0 ∧
    ‖dTilde‖ ≤ Δ ∧
    ∀ i : Fin n, -εs ≤ vsnd dTilde i

/-- Exact equivalence between the unscaled and rescaled TR-IP-SSQP subproblems under `s > 0`
via `d̃_k = (Δx_k ; S_k⁻¹ Δs_k)`. -/
theorem rescaledSubproblem_equiv {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (barG : EuclideanSpace ℝ (Fin d)) (barH : Matrix (Fin d) (Fin d) ℝ)
    (θ εs Δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) {s : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s)
    (dx : EuclideanSpace ℝ (Fin d)) (ds : EuclideanSpace ℝ (Fin n)) :
    let dTilde := vcat dx ((slackDiagInv s).toEuclideanLin ds)
    rescaledSubproblemObj barG barH θ dTilde = unscaledSubproblemObj barG barH θ s dx ds ∧
      (IsRescaledSubproblemFeasible c h εs Δ x s dTilde ↔
        IsUnscaledSubproblemFeasible c h εs Δ x s dx ds) := by
  intro dTilde
  have hS : (slackDiag s).toEuclideanLin ((slackDiagInv s).toEuclideanLin ds) = ds := by
    ext i
    rw [toEuclideanLin_slackDiag_apply, toEuclideanLin_slackDiagInv_apply,
      mul_inv_cancel_left₀ (hs.pos i).ne']
  constructor
  · simp only [dTilde, rescaledSubproblemObj, unscaledSubproblemObj, estPsi_def,
      toEuclideanLin_augmentedHessian_vcat, inner_vcat, inner_neg_left, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
    ring
  · simp only [dTilde, IsRescaledSubproblemFeasible, IsUnscaledSubproblemFeasible,
      constraintResidual_def, toEuclideanLin_augmentedJacobian_vcat, hS, ← vcat_add, vsnd_vcat]
    have hvcat_zero :
        vcat (c x + (jacobianMatrix c x).toEuclideanLin dx)
          (h x + s + ((jacobianMatrix h x).toEuclideanLin dx + ds)) = 0 ↔
          c x + (jacobianMatrix c x).toEuclideanLin dx = 0 ∧
            h x + s + (jacobianMatrix h x).toEuclideanLin dx + ds = 0 := by
      constructor
      · intro h0
        refine ⟨?_, ?_⟩
        · ext i; simpa [vcat_inl] using congrArg (fun u ↦ u (Sum.inl i)) h0
        · ext j; simpa [vcat_inr, add_assoc] using congrArg (fun u ↦ u (Sum.inr j)) h0
      · rintro ⟨h1, h2⟩
        rw [← add_assoc, h1, h2, vcat_zero]
    rw [hvcat_zero, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun i ↦ ?_
    rw [toEuclideanLin_slackDiagInv_apply]
    have hsi := hs.pos i
    constructor
    · intro hi
      have hm := mul_le_mul_of_nonneg_left hi hsi.le
      rw [mul_inv_cancel_left₀ hsi.ne'] at hm
      linarith
    · intro hi
      have hds : -(εs * s i) ≤ ds i := by linarith
      have hm := mul_le_mul_of_nonneg_left hds (inv_nonneg.mpr hsi.le)
      have hl : (s i)⁻¹ * -(εs * s i) = -εs := by field_simp [hsi.ne']
      linarith

theorem rescaledSubproblemObj_def {d n : ℕ}
    (barG : EuclideanSpace ℝ (Fin d)) (barH : Matrix (Fin d) (Fin d) ℝ)
    (θ : ℝ) (dTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    rescaledSubproblemObj barG barH θ dTilde =
      ⟪estPsi barG θ, dTilde⟫_ℝ +
        (1 / 2 : ℝ) * ⟪dTilde, (augmentedHessian barH θ).toEuclideanLin dTilde⟫_ℝ := by rfl

theorem unscaledSubproblemObj_def {d n : ℕ}
    (barG : EuclideanSpace ℝ (Fin d)) (barH : Matrix (Fin d) (Fin d) ℝ)
    (θ : ℝ) (s : EuclideanSpace ℝ (Fin n))
    (dx : EuclideanSpace ℝ (Fin d)) (ds : EuclideanSpace ℝ (Fin n)) :
    unscaledSubproblemObj barG barH θ s dx ds =
      ⟪barG, dx⟫_ℝ - θ * ⟪onesVec n, (slackDiagInv s).toEuclideanLin ds⟫_ℝ +
        (1 / 2 : ℝ) * ⟪dx, barH.toEuclideanLin dx⟫_ℝ +
        (1 / 2 : ℝ) * θ * ‖(slackDiagInv s).toEuclideanLin ds‖ ^ 2 := by rfl

/-! ### 2. Normal-Tangential Step Decomposition and Subspace Cauchy Point -/

/-- Normal trust-region radius `Δ̆_k = ζ Δ_k`. -/
def normalRadius (ζ Δ : ℝ) : ℝ := ζ * Δ

theorem normalRadius_def (ζ Δ : ℝ) : normalRadius ζ Δ = ζ * Δ := by rfl

/-- Tangential trust-region radius `Δ̂_k = √(Δ_k² - ‖w̃_k‖²)`. -/
noncomputable def tangentialRadius {d n : ℕ}
    (Δ : ℝ) (wTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  Real.sqrt (Δ ^ 2 - ‖wTilde‖ ^ 2)

theorem tangentialRadius_def {d n : ℕ}
    (Δ : ℝ) (wTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    tangentialRadius Δ wTilde = Real.sqrt (Δ ^ 2 - ‖wTilde‖ ^ 2) := by rfl

theorem tangentialRadius_sq {d n : ℕ}
    {Δ : ℝ} {wTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)}
    (hΔ : 0 ≤ Δ) (hw : ‖wTilde‖ ≤ Δ) :
    0 ≤ Δ ^ 2 - ‖wTilde‖ ^ 2 ∧ (tangentialRadius Δ wTilde) ^ 2 = Δ ^ 2 - ‖wTilde‖ ^ 2 := by
  have hsub : 0 ≤ Δ ^ 2 - ‖wTilde‖ ^ 2 :=
    sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hΔ).mpr hw)
  exact ⟨hsub, Real.sq_sqrt hsub⟩

/-- Unscaled minimum-norm normal direction `v_k = -A_kᵀ (A_k A_kᵀ)⁻¹ ϑ_k`. -/
noncomputable def unscaledNormalDir {d m n : ℕ}
    (A : Matrix (Fin m ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (ϑ : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  -((Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin ϑ)

theorem unscaledNormalDir_def {d m n : ℕ}
    (A : Matrix (Fin m ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (ϑ : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    unscaledNormalDir A ϑ = -((Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin ϑ) := by rfl

/-- Division-by-zero-guarded normal-step scaling factor
`γ̄_k = min { ζ ε_s / ‖ṽ_k^s‖, ζ Δ_k / ‖v_k‖, 1 } ∈ (0, 1]`, treating `1 / 0 = +∞` when
`ṽ_k^s = 0` or `v_k = 0` so feasibility and `γ̄_k ∈ (0, 1]` hold unconditionally. -/
noncomputable def normalStepScale {d n : ℕ}
    (ζ εs Δ : ℝ) (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  if ‖vsnd v‖ = 0 then
    if ‖v‖ = 0 then 1 else min (ζ * Δ / ‖v‖) 1
  else
    min (min (ζ * εs / ‖vsnd v‖) (ζ * Δ / ‖v‖)) 1

theorem normalStepScale_def {d n : ℕ}
    (ζ εs Δ : ℝ) (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    normalStepScale ζ εs Δ v =
      if ‖vsnd v‖ = 0 then
        if ‖v‖ = 0 then 1 else min (ζ * Δ / ‖v‖) 1
      else
        min (min (ζ * εs / ‖vsnd v‖) (ζ * Δ / ‖v‖)) 1 := by rfl

theorem normalStepScale_of_vsnd_ne_zero {d n : ℕ}
    (ζ εs Δ : ℝ) {v : EuclideanSpace ℝ (Fin d ⊕ Fin n)} (hvs : ‖vsnd v‖ ≠ 0) :
    normalStepScale ζ εs Δ v = min (min (ζ * εs / ‖vsnd v‖) (ζ * Δ / ‖v‖)) 1 := by
  simp [normalStepScale, hvs]

theorem normalStepScale_pos_and_le_one {d n : ℕ}
    {ζ εs Δ : ℝ} (hζ : 0 < ζ) (hεs : 0 < εs) (hΔ : 0 < Δ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    0 < normalStepScale ζ εs Δ v ∧ normalStepScale ζ εs Δ v ≤ 1 := by
  unfold normalStepScale
  split_ifs with hvs hv
  · exact ⟨zero_lt_one, le_rfl⟩
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    exact ⟨lt_min (div_pos (mul_pos hζ hΔ) hv_pos) zero_lt_one, min_le_right _ _⟩
  · have hvs_pos : 0 < ‖vsnd v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvs)
    have hv_pos : 0 < ‖v‖ := hvs_pos.trans_le (norm_vsnd_le v)
    exact ⟨lt_min (lt_min (div_pos (mul_pos hζ hεs) hvs_pos) (div_pos (mul_pos hζ hΔ) hv_pos))
      zero_lt_one, min_le_right _ _⟩

theorem normalStepScale_mul_norm_le {d n : ℕ}
    {ζ εs Δ : ℝ} (hζ : 0 ≤ ζ) (hεs : 0 ≤ εs) (hΔ : 0 ≤ Δ)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    normalStepScale ζ εs Δ v * ‖v‖ ≤ ζ * Δ ∧
      normalStepScale ζ εs Δ v * ‖vsnd v‖ ≤ ζ * εs := by
  unfold normalStepScale
  split_ifs with hvs hv
  · rw [hv, hvs, mul_zero]; exact ⟨mul_nonneg hζ hΔ, mul_nonneg hζ hεs⟩
  · rw [hvs, mul_zero]
    refine ⟨?_, mul_nonneg hζ hεs⟩
    calc min (ζ * Δ / ‖v‖) 1 * ‖v‖
        ≤ (ζ * Δ / ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      _ = ζ * Δ := div_mul_cancel₀ _ hv
  · have hv_ne : ‖v‖ ≠ 0 := by
      intro hv0
      exact hvs (le_antisymm ((norm_vsnd_le v).trans_eq hv0) (norm_nonneg _))
    constructor
    · calc min (min (ζ * εs / ‖vsnd v‖) (ζ * Δ / ‖v‖)) 1 * ‖v‖
          ≤ (ζ * Δ / ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (norm_nonneg _)
        _ = ζ * Δ := div_mul_cancel₀ _ hv_ne
    · calc min (min (ζ * εs / ‖vsnd v‖) (ζ * Δ / ‖v‖)) 1 * ‖vsnd v‖
          ≤ (ζ * εs / ‖vsnd v‖) * ‖vsnd v‖ :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (norm_nonneg _)
        _ = ζ * εs := div_mul_cancel₀ _ hvs

theorem normalStepScale_eq_one_or_ge {d n : ℕ}
    {ζ εs Δ : ℝ} (hζ : 0 ≤ ζ) (hεs : 0 ≤ εs)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    normalStepScale ζ εs Δ v = 1 ∨
      (0 < ‖v‖ ∧ ζ * min εs Δ / ‖v‖ ≤ normalStepScale ζ εs Δ v) := by
  unfold normalStepScale
  split_ifs with hvs hv
  · exact Or.inl rfl
  · by_cases h1 : 1 ≤ ζ * Δ / ‖v‖
    · exact Or.inl (min_eq_right h1)
    · push Not at h1
      right
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      refine ⟨hv_pos, ?_⟩
      rw [min_eq_left h1.le]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hζ) hv_pos.le
  · by_cases h1 : 1 ≤ min (ζ * εs / ‖vsnd v‖) (ζ * Δ / ‖v‖)
    · exact Or.inl (min_eq_right h1)
    · push Not at h1
      right
      have hvs_pos : 0 < ‖vsnd v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvs)
      have hv_pos : 0 < ‖v‖ := hvs_pos.trans_le (norm_vsnd_le v)
      refine ⟨hv_pos, ?_⟩
      rw [min_eq_left h1.le]
      refine le_min ?_ ?_
      · calc ζ * min εs Δ / ‖v‖
            ≤ ζ * εs / ‖v‖ :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (min_le_left _ _) hζ) hv_pos.le
          _ ≤ ζ * εs / ‖vsnd v‖ :=
              div_le_div_of_nonneg_left (mul_nonneg hζ hεs) hvs_pos (norm_vsnd_le v)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hζ) hv_pos.le

/-- Rescaled normal step `w̃_k = γ̄_k v_k`. -/
noncomputable def rescaledNormalStep {d m n : ℕ}
    (ζ εs Δ : ℝ) (A : Matrix (Fin m ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (ϑ : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  let v := unscaledNormalDir A ϑ
  normalStepScale ζ εs Δ v • v

theorem rescaledNormalStep_def {d m n : ℕ}
    (ζ εs Δ : ℝ) (A : Matrix (Fin m ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (ϑ : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    rescaledNormalStep ζ εs Δ A ϑ =
      normalStepScale ζ εs Δ (unscaledNormalDir A ϑ) • unscaledNormalDir A ϑ := by rfl

/-- Quadratic objective `m(t̃) = (1/2) t̃ᵀ W̄ t̃ + (ψ̄ + W̄ w̃)ᵀ t̃` of the tangential
subproblem. -/
noncomputable def tangentialQuadObj {d n : ℕ}
    (barPsi : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (wTilde tTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪tTilde, barW.toEuclideanLin tTilde⟫_ℝ +
    ⟪barPsi + barW.toEuclideanLin wTilde, tTilde⟫_ℝ

theorem tangentialQuadObj_def {d n : ℕ}
    (barPsi : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (wTilde tTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    tangentialQuadObj barPsi barW wTilde tTilde =
      (1 / 2 : ℝ) * ⟪tTilde, barW.toEuclideanLin tTilde⟫_ℝ +
        ⟪barPsi + barW.toEuclideanLin wTilde, tTilde⟫_ℝ := by rfl

@[simp]
theorem tangentialQuadObj_zero {d n : ℕ}
    (barPsi : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (wTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    tangentialQuadObj barPsi barW wTilde 0 = 0 := by
  simp [tangentialQuadObj]

/-- Curvature-guarded trust-region Cauchy step length `min { r, gNorm / wNorm }`, returning `r`
when `wNorm = 0` so zero curvature corresponds to the boundary step rather than `0 / 0 = 0`. -/
noncomputable def cauchyRadius (r gNorm wNorm : ℝ) : ℝ :=
  if wNorm = 0 then r else min r (gNorm / wNorm)

theorem cauchyRadius_def (r gNorm wNorm : ℝ) :
    cauchyRadius r gNorm wNorm = if wNorm = 0 then r else min r (gNorm / wNorm) := by rfl

@[simp]
theorem cauchyRadius_of_ne_zero (r gNorm : ℝ) {wNorm : ℝ} (hw : wNorm ≠ 0) :
    cauchyRadius r gNorm wNorm = min r (gNorm / wNorm) := by
  simp [cauchyRadius, hw]

@[simp]
theorem cauchyRadius_zero (r gNorm : ℝ) :
    cauchyRadius r gNorm 0 = r := by
  simp [cauchyRadius]

theorem cauchyRadius_anti_denom {r gNorm w₁ w₂ : ℝ}
    (hg : 0 ≤ gNorm) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    cauchyRadius r gNorm w₂ ≤ cauchyRadius r gNorm w₁ := by
  by_cases h1 : w₁ = 0
  · subst h1
    rw [cauchyRadius_zero]
    by_cases h2 : w₂ = 0
    · rw [h2, cauchyRadius_zero]
    · rw [cauchyRadius_of_ne_zero _ _ h2]
      exact min_le_left _ _
  · have hw₁_pos : 0 < w₁ := lt_of_le_of_ne hw₁ (Ne.symm h1)
    have hw₂_pos : 0 < w₂ := hw₁_pos.trans_le hw
    rw [cauchyRadius_of_ne_zero _ _ h1, cauchyRadius_of_ne_zero _ _ hw₂_pos.ne']
    exact min_le_min_left r (div_le_div_of_nonneg_left hg hw₁_pos hw)

theorem cauchyRadius_mono_num {r g₁ g₂ w : ℝ}
    (hw : 0 ≤ w) (hg : g₁ ≤ g₂) :
    cauchyRadius r g₁ w ≤ cauchyRadius r g₂ w := by
  by_cases h0 : w = 0
  · simp [h0]
  · rw [cauchyRadius_of_ne_zero _ _ h0, cauchyRadius_of_ne_zero _ _ h0]
    exact min_le_min_left r (div_le_div_of_nonneg_right hg hw)

/-- Tangential step condition of Section 2.2: `t̃_k ∈ ker(A_k)` satisfies the tangential
trust-region and fraction-to-boundary constraints and achieves at least fraction `κ_fcd` of the
projected Cauchy reduction. -/
def IsTangentialStep {d m n : ℕ}
    (κfcd εs Δ : ℝ)
    (A : Matrix (Fin m ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (barPsi : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (wTilde tTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : Prop :=
  let P := Optimization.kerProjector A
  let gProj := P.toEuclideanLin (barPsi + barW.toEuclideanLin wTilde)
  A.toEuclideanLin tTilde = 0 ∧
    ‖tTilde‖ ≤ tangentialRadius Δ wTilde ∧
    (∀ i : Fin n, -εs - vsnd wTilde i ≤ vsnd tTilde i) ∧
    tangentialQuadObj barPsi barW wTilde tTilde ≤
      -(κfcd / 2) * ‖gProj‖ *
        cauchyRadius (min (tangentialRadius Δ wTilde) (εs - ‖vsnd wTilde‖))
          ‖gProj‖ ‖P * barW * P‖

theorem isTangentialStep_def {d m n : ℕ}
    (κfcd εs Δ : ℝ)
    (A : Matrix (Fin m ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (barPsi : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (wTilde tTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    IsTangentialStep κfcd εs Δ A barPsi barW wTilde tTilde =
      (let P := Optimization.kerProjector A
       let gProj := P.toEuclideanLin (barPsi + barW.toEuclideanLin wTilde)
       A.toEuclideanLin tTilde = 0 ∧
         ‖tTilde‖ ≤ tangentialRadius Δ wTilde ∧
         (∀ i : Fin n, -εs - vsnd wTilde i ≤ vsnd tTilde i) ∧
         tangentialQuadObj barPsi barW wTilde tTilde ≤
           -(κfcd / 2) * ‖gProj‖ *
             cauchyRadius (min (tangentialRadius Δ wTilde) (εs - ‖vsnd wTilde‖))
               ‖gProj‖ ‖P * barW * P‖) := by rfl

/-- Basis-invariance of the projected gradient norm and projected Hessian norm: for any matrix
`Z` with `Zᵀ * Z = 1` and `Z * Zᵀ = P` (`P = kerProjector A`), `‖Zᵀ u‖ = ‖P u‖` and
`‖Zᵀ W Z‖ = ‖P W P‖`. -/
theorem norm_nullSpaceBasis_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (P W : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ)
    (hZZt : Z * Zᵀ = P) (hZtZ : Zᵀ * Z = 1) :
    (∀ u : EuclideanSpace ℝ ι, ‖Zᵀ.toEuclideanLin u‖ = ‖P.toEuclideanLin u‖) ∧
      ‖Zᵀ * W * Z‖ = ‖P * W * P‖ := by
  have hP_sym : Pᵀ = P := by
    rw [← hZZt, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_idem : P * P = P := by
    calc P * P = (Z * Zᵀ) * (Z * Zᵀ) := by rw [← hZZt]
      _ = Z * (Zᵀ * Z) * Zᵀ := by simp [Matrix.mul_assoc]
      _ = Z * (1 : Matrix κ κ ℝ) * Zᵀ := by rw [hZtZ]
      _ = P := by simp [hZZt]
  have hisomZ : ∀ v : EuclideanSpace ℝ κ, ‖Z.toEuclideanLin v‖ = ‖v‖ := by
    intro v
    have hsq : ‖Z.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial]
      change (Z *ᵥ v.ofLp) ⬝ᵥ (Z *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
      calc (Z *ᵥ v.ofLp) ⬝ᵥ (Z *ᵥ v.ofLp)
          = v.ofLp ⬝ᵥ ((Zᵀ * Z) *ᵥ v.ofLp) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
                dotProduct_comm]
        _ = v.ofLp ⬝ᵥ v.ofLp := by rw [hZtZ, Matrix.one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hZt_norm : ∀ u : EuclideanSpace ℝ ι, ‖Zᵀ.toEuclideanLin u‖ = ‖P.toEuclideanLin u‖ := by
    intro u
    rw [← hisomZ (Zᵀ.toEuclideanLin u)]
    congr 1; apply WithLp.ofLp_injective 2
    change Z *ᵥ (Zᵀ *ᵥ u.ofLp) = P *ᵥ u.ofLp
    rw [Matrix.mulVec_mulVec, hZZt]
  refine ⟨hZt_norm, le_antisymm ?_ ?_⟩
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    change ‖(Zᵀ * W * Z).toEuclideanLin v‖ ≤ ‖P * W * P‖ * ‖v‖
    have hrew : (Zᵀ * W * Z).toEuclideanLin v =
        Zᵀ.toEuclideanLin ((P * W * P).toEuclideanLin (Z.toEuclideanLin v)) := by
      apply WithLp.ofLp_injective 2
      change (Zᵀ * W * Z) *ᵥ v.ofLp = Zᵀ *ᵥ ((P * W * P) *ᵥ (Z *ᵥ v.ofLp))
      have hm : (Zᵀ * (P * W * P)) * Z = Zᵀ * W * Z := by
        calc (Zᵀ * (P * W * P)) * Z
            = (Zᵀ * Z) * Zᵀ * W * Z * (Zᵀ * Z) := by simp [← hZZt, Matrix.mul_assoc]
          _ = Zᵀ * W * Z := by simp [hZtZ]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]
    rw [hrew, hZt_norm]
    have hidem : P.toEuclideanLin ((P * W * P).toEuclideanLin (Z.toEuclideanLin v)) =
        (P * W * P).toEuclideanLin (Z.toEuclideanLin v) := by
      apply WithLp.ofLp_injective 2
      change P *ᵥ ((P * W * P) *ᵥ (Z *ᵥ v.ofLp)) = (P * W * P) *ᵥ (Z *ᵥ v.ofLp)
      have hm : P * (P * W * P) = P * W * P := by
        calc P * (P * W * P) = (P * P) * W * P := by simp [Matrix.mul_assoc]
          _ = P * W * P := by rw [hP_idem]
      rw [Matrix.mulVec_mulVec, hm]
    rw [hidem]
    calc ‖(P * W * P).toEuclideanLin (Z.toEuclideanLin v)‖
        ≤ ‖P * W * P‖ * ‖Z.toEuclideanLin v‖ := norm_toEuclideanLin_le _ _
      _ = ‖P * W * P‖ * ‖v‖ := by rw [hisomZ]
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    change ‖(P * W * P).toEuclideanLin u‖ ≤ ‖Zᵀ * W * Z‖ * ‖u‖
    have hrew : (P * W * P).toEuclideanLin u =
        Z.toEuclideanLin ((Zᵀ * W * Z).toEuclideanLin (Zᵀ.toEuclideanLin u)) := by
      apply WithLp.ofLp_injective 2
      change (P * W * P) *ᵥ u.ofLp = Z *ᵥ ((Zᵀ * W * Z) *ᵥ (Zᵀ *ᵥ u.ofLp))
      have hm : (Z * (Zᵀ * W * Z)) * Zᵀ = P * W * P := by
        simp [← hZZt, Matrix.mul_assoc]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]
    rw [hrew, hisomZ]
    calc ‖(Zᵀ * W * Z).toEuclideanLin (Zᵀ.toEuclideanLin u)‖
        ≤ ‖Zᵀ * W * Z‖ * ‖Zᵀ.toEuclideanLin u‖ := norm_toEuclideanLin_le _ _
      _ = ‖Zᵀ * W * Z‖ * ‖P.toEuclideanLin u‖ := by rw [hZt_norm]
      _ ≤ ‖Zᵀ * W * Z‖ * ‖u‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hp : ‖P.toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
            have horth : ⟪P.toEuclideanLin u, u - P.toEuclideanLin u⟫_ℝ = 0 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
              change (u.ofLp - P *ᵥ u.ofLp) ⬝ᵥ (P *ᵥ u.ofLp) = 0
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_sym,
                Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP_idem, sub_self,
                zero_dotProduct]
            have hsum : ‖u‖ ^ 2 = ‖P.toEuclideanLin u‖ ^ 2 + ‖u - P.toEuclideanLin u‖ ^ 2 := by
              have hu : u = P.toEuclideanLin u + (u - P.toEuclideanLin u) := by abel
              conv_lhs => rw [hu]
              rw [norm_add_sq_real, horth]
              ring
            nlinarith [sq_nonneg ‖u - P.toEuclideanLin u‖]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hp

/-- Explicit null-space Cauchy tangential step constructed via `Optimization.cauchyPoint` on
the projected quadratic model with strengthened radius `min(Δ̂_k, ε_s - ‖w̃_k^s‖)`. -/
noncomputable def subspaceCauchyStep {d m n : ℕ}
    (εs Δ : ℝ)
    (A : Matrix (Fin m ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (barPsi : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (wTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  let P := (Optimization.kerProjector A).toEuclideanLin.toContinuousLinearMap
  let B := P.comp (barW.toEuclideanLin.toContinuousLinearMap.comp P)
  let gProj := P (barPsi + barW.toEuclideanLin wTilde)
  let r := min (tangentialRadius Δ wTilde) (εs - ‖vsnd wTilde‖)
  P (Optimization.cauchyPoint B gProj r)

/-- Constructive existence and validity of the subspace Cauchy tangential step: whenever
`‖w̃_k^s‖ ≤ ε_s` and `κ_fcd ≤ 1`, `subspaceCauchyStep` satisfies `IsTangentialStep`. -/
theorem isTangentialStep_subspaceCauchyStep {d m n : ℕ}
    {κfcd εs : ℝ} (Δ : ℝ) (hκ1 : κfcd ≤ 1)
    (A : Matrix (Fin m ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    (barPsi : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ)
    {wTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)}
    (hws : ‖vsnd wTilde‖ ≤ εs) :
    IsTangentialStep κfcd εs Δ A barPsi barW wTilde
      (subspaceCauchyStep εs Δ A barPsi barW wTilde) := by
  let PM := Optimization.kerProjector A
  let P := PM.toEuclideanLin.toContinuousLinearMap
  let W := barW.toEuclideanLin.toContinuousLinearMap
  let B := P.comp (W.comp P)
  let g := barPsi + barW.toEuclideanLin wTilde
  let gProj := P g
  let r := min (tangentialRadius Δ wTilde) (εs - ‖vsnd wTilde‖)
  let uC := Optimization.cauchyPoint B gProj r
  have hr_nonneg : 0 ≤ r := le_min (Real.sqrt_nonneg _) (sub_nonneg.mpr hws)
  have hP_idem : ∀ x, P (P x) = P x := by
    intro x
    change PM.toEuclideanLin (PM.toEuclideanLin x) = PM.toEuclideanLin x
    apply WithLp.ofLp_injective 2
    change PM *ᵥ (PM *ᵥ x.ofLp) = PM *ᵥ x.ofLp
    rw [Matrix.mulVec_mulVec, Optimization.kerProjector_mul_self]
  have hP_sym : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change y.ofLp ⬝ᵥ (PM *ᵥ x.ofLp) = (PM *ᵥ y.ofLp) ⬝ᵥ x.ofLp
    have hpT : PMᵀ = PM := (Optimization.isHermitian_kerProjector A).eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hpT]
  have huC_eq : P uC = uC := by
    obtain ⟨t, _, _, ht_eq⟩ := Optimization.exists_nonneg_cauchyPoint_eq B gProj hr_nonneg
    change P (Optimization.cauchyPoint B gProj r) = Optimization.cauchyPoint B gProj r
    rw [ht_eq, map_smul]
    congr 1
    exact hP_idem g
  have hsub_eq : subspaceCauchyStep εs Δ A barPsi barW wTilde = P uC := rfl
  have hnorm_t : ‖P uC‖ ≤ r := by
    rw [huC_eq]; exact Optimization.norm_cauchyPoint_le B gProj hr_nonneg
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective 2
    change A *ᵥ (PM *ᵥ uC.ofLp) = 0
    rw [Matrix.mulVec_mulVec, Optimization.mul_kerProjector, Matrix.zero_mulVec]
  · rw [hsub_eq]
    exact hnorm_t.trans (min_le_left _ _)
  · intro i
    rw [hsub_eq]
    have hi : |vsnd (P uC) i| ≤ εs - ‖vsnd wTilde‖ := by
      calc |vsnd (P uC) i| ≤ ‖vsnd (P uC)‖ := abs_apply_le_norm (vsnd (P uC)) i
        _ ≤ ‖P uC‖ := norm_vsnd_le _
        _ ≤ r := hnorm_t
        _ ≤ εs - ‖vsnd wTilde‖ := min_le_right _ _
    have hws_i : |vsnd wTilde i| ≤ ‖vsnd wTilde‖ := abs_apply_le_norm (vsnd wTilde) i
    have hi1 : -(εs - ‖vsnd wTilde‖) ≤ vsnd (P uC) i := (abs_le.mp hi).1
    have hws1 : -‖vsnd wTilde‖ ≤ vsnd wTilde i := (abs_le.mp hws_i).1
    linarith
  · have hB_norm : ‖B‖ = ‖PM * barW * PM‖ := by
      rw [Matrix.l2_opNorm_def]
      congr 1
      ext v : 1
      apply WithLp.ofLp_injective 2
      change PM *ᵥ (barW *ᵥ (PM *ᵥ v.ofLp)) = (PM * barW * PM) *ᵥ v.ofLp
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hquad_eq :
        tangentialQuadObj barPsi barW wTilde (P uC) =
          Optimization.quadraticModel 0 gProj B 0 uC := by
      rw [huC_eq, Optimization.quadraticModel_def]
      simp only [sub_zero, zero_add, tangentialQuadObj]
      have h1 : ⟪g, uC⟫_ℝ = ⟪gProj, uC⟫_ℝ := by
        calc ⟪g, uC⟫_ℝ = ⟪g, P uC⟫_ℝ := by rw [huC_eq]
          _ = ⟪gProj, uC⟫_ℝ := (hP_sym g uC).symm
      have h2 : ⟪uC, B uC⟫_ℝ = ⟪uC, W uC⟫_ℝ := by
        change ⟪uC, P (W (P uC))⟫_ℝ = ⟪uC, W uC⟫_ℝ
        rw [← hP_sym, huC_eq]
      change (1 / 2 : ℝ) * ⟪uC, W uC⟫_ℝ + ⟪g, uC⟫_ℝ =
        ⟪gProj, uC⟫_ℝ + (1 / 2 : ℝ) * ⟪uC, B uC⟫_ℝ
      linarith
    have hNocedal :
        Optimization.quadraticModel 0 gProj B 0 uC ≤
          -(1 / 2 : ℝ) * ‖gProj‖ * cauchyRadius r ‖gProj‖ ‖B‖ := by
      have hcd := Optimization.isCauchyDecrease_cauchyPoint B gProj hr_nonneg
      by_cases hg0 : gProj = 0
      · have h0 : Optimization.quadraticModel 0 gProj B 0 uC ≤ 0 := hcd.nonpos
        have hrhs : -(1 / 2 : ℝ) * ‖gProj‖ * cauchyRadius r ‖gProj‖ ‖B‖ = 0 := by
          rw [hg0, norm_zero, mul_zero, zero_mul]
        rw [hrhs]
        exact h0
      · have hg_pos : 0 < ‖gProj‖ := norm_pos_iff.mpr hg0
        let rad := cauchyRadius r ‖gProj‖ ‖B‖
        have hrad_nonneg : 0 ≤ rad := by
          unfold rad cauchyRadius
          split_ifs with hB0
          · exact hr_nonneg
          · exact le_min hr_nonneg (div_nonneg hg_pos.le (norm_nonneg B))
        have hrad_le_r : rad ≤ r := by
          unfold rad cauchyRadius
          split_ifs
          · exact le_rfl
          · exact min_le_left _ _
        let t : ℝ := rad / ‖gProj‖
        have ht0 : 0 ≤ t := div_nonneg hrad_nonneg hg_pos.le
        have ht_norm : ‖(-t) • gProj‖ ≤ r := by
          rw [norm_smul, norm_neg, Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hg_pos.ne']
          exact hrad_le_r
        have hray : Optimization.quadraticModel 0 gProj B 0 uC ≤
            Optimization.quadraticModel 0 gProj B 0 ((-t) • gProj) := hcd.le_ray ht0 ht_norm
        have hray_rhs :
            Optimization.quadraticModel 0 gProj B 0 ((-t) • gProj) =
              -t * ‖gProj‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * ⟪gProj, B gProj⟫_ℝ := by
          rw [Optimization.quadraticModel_def, sub_zero, zero_add, map_smul, inner_smul_right,
            inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
          ring
        have hcurv : ⟪gProj, B gProj⟫_ℝ ≤ ‖B‖ * ‖gProj‖ ^ 2 := by
          calc ⟪gProj, B gProj⟫_ℝ ≤ |⟪gProj, B gProj⟫_ℝ| := le_abs_self _
            _ ≤ ‖gProj‖ * ‖B gProj‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖gProj‖ * (‖B‖ * ‖gProj‖) :=
                mul_le_mul_of_nonneg_left (B.le_opNorm gProj) hg_pos.le
            _ = ‖B‖ * ‖gProj‖ ^ 2 := by ring
        have hprod : t * ‖B‖ ≤ 1 := by
          by_cases hB0 : ‖B‖ = 0
          · simp [hB0]
          · have hB_pos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB0)
            have hrad_le : rad ≤ ‖gProj‖ / ‖B‖ := by
              simp [rad, hB0]
            calc t * ‖B‖ = (rad / ‖gProj‖) * ‖B‖ := rfl
              _ ≤ ((‖gProj‖ / ‖B‖) / ‖gProj‖) * ‖B‖ :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right hrad_le hg_pos.le) hB_pos.le
              _ = 1 := by field_simp [hg_pos.ne', hB0]
        have hlin : -t * ‖gProj‖ ^ 2 = -‖gProj‖ * rad := by
          dsimp [t]; field_simp [hg_pos.ne']
        have hquad_le :
            (1 / 2 : ℝ) * t ^ 2 * ⟪gProj, B gProj⟫_ℝ ≤ (1 / 2 : ℝ) * ‖gProj‖ * rad := by
          calc (1 / 2 : ℝ) * t ^ 2 * ⟪gProj, B gProj⟫_ℝ
              ≤ (1 / 2 : ℝ) * t ^ 2 * (‖B‖ * ‖gProj‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcurv (by positivity)
            _ = (1 / 2 : ℝ) * (t * ‖B‖) * (t * ‖gProj‖ ^ 2) := by ring
            _ ≤ (1 / 2 : ℝ) * 1 * (t * ‖gProj‖ ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hprod (by norm_num)) (by positivity)
            _ = (1 / 2 : ℝ) * ‖gProj‖ * rad := by
                dsimp [t]; field_simp [hg_pos.ne']
        linarith
    have hnonneg_rhs : 0 ≤ ‖gProj‖ * cauchyRadius r ‖gProj‖ ‖B‖ := by
      refine mul_nonneg (norm_nonneg _) ?_
      unfold cauchyRadius
      split_ifs
      · exact hr_nonneg
      · exact le_min hr_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
    change tangentialQuadObj barPsi barW wTilde (P uC) ≤
      -(κfcd / 2) * ‖gProj‖ * cauchyRadius r ‖gProj‖ ‖PM * barW * PM‖
    rw [hquad_eq, ← hB_norm]
    calc Optimization.quadraticModel 0 gProj B 0 uC
        ≤ -(1 / 2 : ℝ) * (‖gProj‖ * cauchyRadius r ‖gProj‖ ‖B‖) := by linarith
      _ ≤ -(κfcd / 2) * (‖gProj‖ * cauchyRadius r ‖gProj‖ ‖B‖) := by nlinarith
      _ = -(κfcd / 2) * ‖gProj‖ * cauchyRadius r ‖gProj‖ ‖B‖ := by ring

end Papers.arxiv_2603_10230
