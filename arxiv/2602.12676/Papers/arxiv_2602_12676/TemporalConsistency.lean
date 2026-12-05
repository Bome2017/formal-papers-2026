module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676 (v1),
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2602_12676.ContinuumLLG
public import Papers.arxiv_2602_12676.ProposedScheme
public import Papers.arxiv_2602_12676.SpatialConsistency

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Temporal-Spatial Local Truncation Error Consistency ($O(k + h^2)$)

In Lean with standard Lean axioms, this module establishes first-order-in-time and
second-order-in-space ($O(k + h^2)$) local truncation error bounds for both steps of the proposed
two-step structure-preserving scheme on smooth unit-sphere
solutions of the simplified exchange LLG equation from Sections 3--5 of
Changjian Xie, *"Semi-implicit Structure Preserving Method for The Landau-Lifshitz Equation"*
(`arXiv:2602.12676v1`, `draft1_simulation_v1.tex`).

## Main declarations

* `Papers.arxiv_2602_12676.proposedStepOneResidual`,
  `Papers.arxiv_2602_12676.proposedStepTwoResidual`: local truncation error residuals of Steps 1
  and 2 of `\label{eq-proposed-scheme}`.
* `Papers.arxiv_2602_12676.norm_proposedStepOneResidual_le`,
  `Papers.arxiv_2602_12676.norm_proposedStepTwoResidual_le`: pointwise $O(k + h^2)$ local
  truncation error estimates given a spatial consistency bound $C_x h^2$.
* `Papers.arxiv_2602_12676.norm_proposedStepOneResidual_le_of_evenReflection`,
  `Papers.arxiv_2602_12676.norm_proposedStepTwoResidual_le_of_evenReflection`: global uniform
  $O(k + h^2)$ truncation error bounds across all grid cells (including boundary cells) when
  $N h = 1$ and $m(t + k)$ satisfies `SatisfiesHypercubeEvenReflection`.

## Source correspondence

* First-order temporal and second-order spatial accuracy (`draft1_simulation_v1.tex`, Section 3
  `\label{eq-proposed-scheme}`, Section 4 `\label{sec:experiments}`, Section 5
  `\label{sec:conclusions}`): `proposedStepOneResidual`, `proposedStepTwoResidual`,
  `norm_proposedStepOneResidual_le`, `norm_proposedStepTwoResidual_le`,
  `norm_proposedStepOneResidual_le_of_evenReflection`,
  `norm_proposedStepTwoResidual_le_of_evenReflection`.
-/

public section

open Set
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2602_12676

section LocalTruncationError

private lemma abs_sub_le_of_hasDerivAt_le_linear {H H' : ℝ → ℝ} {C : ℝ}
    (hH0 : H 0 = 0) (hd : ∀ r, HasDerivAt H (H' r) r)
    (hbd : ∀ r, 0 ≤ r → |H' r| ≤ C) {s : ℝ} (hs : 0 ≤ s) :
    |H s| ≤ C * s := by
  let P : ℝ → ℝ := fun r ↦ C * r
  have hPd : ∀ r, HasDerivAt P C r := fun r ↦ by
    simpa using (hasDerivAt_id' r).const_mul C
  have hP0 : P 0 = 0 := by simp [P]
  have hmono_sub : MonotoneOn (fun r ↦ P r - H r) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun r _ ↦ ((hPd r).sub (hd r)).continuousAt.continuousWithinAt)
      (fun r _ ↦ ((hPd r).sub (hd r)).hasDerivWithinAt) fun r hr ↦ ?_
    rw [interior_Ici] at hr
    have hle := (abs_le.mp (hbd r hr.le)).2
    linarith
  have hmono_add : MonotoneOn (fun r ↦ P r + H r) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun r _ ↦ ((hPd r).add (hd r)).continuousAt.continuousWithinAt)
      (fun r _ ↦ ((hPd r).add (hd r)).hasDerivWithinAt) fun r hr ↦ ?_
    rw [interior_Ici] at hr
    have hle := (abs_le.mp (hbd r hr.le)).1
    linarith
  have h1 := hmono_sub (le_rfl : (0 : ℝ) ≤ 0) hs hs
  have h2 := hmono_add (le_rfl : (0 : ℝ) ≤ 0) hs hs
  simp only [hP0, hH0, sub_zero, add_zero] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_sub_le_of_hasDerivAt_le_quad {H H' : ℝ → ℝ} {C : ℝ}
    (hH0 : H 0 = 0) (hd : ∀ r, HasDerivAt H (H' r) r)
    (hbd : ∀ r, 0 ≤ r → |H' r| ≤ C * r) {s : ℝ} (hs : 0 ≤ s) :
    |H s| ≤ (C / 2) * s ^ 2 := by
  let P : ℝ → ℝ := fun r ↦ (C / 2) * r ^ 2
  have hPd : ∀ r, HasDerivAt P (C * r) r := fun r ↦ by
    refine ((hasDerivAt_pow 2 r).const_mul (C / 2)).congr_deriv ?_
    push_cast
    ring
  have hP0 : P 0 = 0 := by simp [P]
  have hmono_sub : MonotoneOn (fun r ↦ P r - H r) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun r _ ↦ ((hPd r).sub (hd r)).continuousAt.continuousWithinAt)
      (fun r _ ↦ ((hPd r).sub (hd r)).hasDerivWithinAt) fun r hr ↦ ?_
    rw [interior_Ici] at hr
    have hle := (abs_le.mp (hbd r hr.le)).2
    linarith
  have hmono_add : MonotoneOn (fun r ↦ P r + H r) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun r _ ↦ ((hPd r).add (hd r)).continuousAt.continuousWithinAt)
      (fun r _ ↦ ((hPd r).add (hd r)).hasDerivWithinAt) fun r hr ↦ ?_
    rw [interior_Ici] at hr
    have hle := (abs_le.mp (hbd r hr.le)).1
    linarith
  have h1 := hmono_sub (le_rfl : (0 : ℝ) ≤ 0) hs hs
  have h2 := hmono_add (le_rfl : (0 : ℝ) ≤ 0) hs hs
  simp only [hP0, hH0, sub_zero, add_zero] at h1 h2
  dsimp [P] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hasDerivAt_shift_add_scalar {f f' : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (t r : ℝ) : HasDerivAt (fun s ↦ f (t + s)) (f' (t + r)) r := by
  refine ((hd (t + r)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).const_add t)).congr_deriv ?_
  simp

private lemma hasDerivAt_shift_sub_scalar {f f' : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (t r : ℝ) : HasDerivAt (fun s ↦ f (t - s)) (-f' (t - r)) r := by
  refine ((hd (t - r)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).const_sub t)).congr_deriv ?_
  simp

private lemma norm_sub_le_of_deriv_le {g : ℝ → EuclideanSpace ℝ (Fin 3)} {M₁ : ℝ}
    (hg : Differentiable ℝ g) (hM : 0 ≤ M₁) (hbd : ∀ s, ‖deriv g s‖ ≤ M₁)
    (t : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ‖g (t + k) - g t‖ ≤ M₁ * k := by
  let err := g (t + k) - g t
  change ‖err‖ ≤ M₁ * k
  by_cases herr : err = 0
  · rw [herr, norm_zero]
    exact mul_nonneg hM hk
  · have herr_pos : 0 < ‖err‖ := norm_pos_iff.mpr herr
    let w : EuclideanSpace ℝ (Fin 3) := ‖err‖⁻¹ • err
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr herr_pos),
        inv_mul_cancel₀ herr_pos.ne']
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ w
    have hLg : ∀ s, HasDerivAt (fun r ↦ L (g r)) (L (deriv g s)) s := fun s ↦
      L.hasFDerivAt.comp_hasDerivAt s (hg s).hasDerivAt
    let H : ℝ → ℝ := fun r ↦ L (g (t + r)) - L (g t)
    have hHd : ∀ r, HasDerivAt H (L (deriv g (t + r))) r := fun r ↦
      (hasDerivAt_shift_add_scalar hLg t r).sub_const (L (g t))
    have hHbd : ∀ r, 0 ≤ r → |L (deriv g (t + r))| ≤ M₁ := fun r _ ↦ by
      calc |⟪w, deriv g (t + r)⟫|
          ≤ ‖w‖ * ‖deriv g (t + r)‖ := abs_real_inner_le_norm w _
        _ = ‖deriv g (t + r)‖ := by rw [hw_norm, one_mul]
        _ ≤ M₁ := hbd (t + r)
    have hscal := abs_sub_le_of_hasDerivAt_le_linear (by simp [H]) hHd hHbd hk
    have hw_err : ⟪w, err⟫ = ‖err‖ := by
      dsimp [w]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [herr_pos.ne']
    have hpair : H k = ‖err‖ := by
      dsimp [H, L, err]
      rw [← inner_sub_right, hw_err]
    rw [hpair] at hscal
    exact (le_abs_self ‖err‖).trans hscal

private lemma norm_backward_euler_truncation_le {g : ℝ → EuclideanSpace ℝ (Fin 3)} {Mₜ : ℝ}
    (hg : ContDiff ℝ 2 g) (hM : 0 ≤ Mₜ) (hbd : ∀ s, ‖iteratedDeriv 2 g s‖ ≤ Mₜ)
    (t : ℝ) {k : ℝ} (hk : 0 < k) :
    ‖k⁻¹ • (g (t + k) - g t) - deriv g (t + k)‖ ≤ (Mₜ / 2) * k := by
  let err := k⁻¹ • (g (t + k) - g t) - deriv g (t + k)
  change ‖err‖ ≤ (Mₜ / 2) * k
  by_cases herr : err = 0
  · rw [herr, norm_zero]
    positivity
  · have herr_pos : 0 < ‖err‖ := norm_pos_iff.mpr herr
    let w : EuclideanSpace ℝ (Fin 3) := ‖err‖⁻¹ • err
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr herr_pos),
        inv_mul_cancel₀ herr_pos.ne']
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ w
    let g₁ : ℝ → EuclideanSpace ℝ (Fin 3) := deriv g
    let g₂ : ℝ → EuclideanSpace ℝ (Fin 3) := iteratedDeriv 2 g
    have hLg0 : ∀ s, HasDerivAt (fun r ↦ L (g r)) (L (g₁ s)) s := fun s ↦
      L.hasFDerivAt.comp_hasDerivAt s (hg.differentiable two_ne_zero s).hasDerivAt
    have hLg1 : ∀ s, HasDerivAt (fun r ↦ L (g₁ r)) (L (g₂ s)) s := fun s ↦ by
      have h1 := ((hg.differentiable_iteratedDeriv 1 (by norm_num)) s).hasDerivAt
      rw [iteratedDeriv_one] at h1
      have h2 : g₂ s = deriv (deriv g) s := by
        change iteratedDeriv 2 g s = _
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2]
      exact L.hasFDerivAt.comp_hasDerivAt s h1
    let H₁ : ℝ → ℝ := fun r ↦ L (g₁ (t + k)) - L (g₁ (t + k - r))
    let H₀ : ℝ → ℝ := fun r ↦ L (g (t + k - r)) - L (g (t + k)) + r * L (g₁ (t + k))
    have hH₁d : ∀ r, HasDerivAt H₁ (L (g₂ (t + k - r))) r := fun r ↦
      ((hasDerivAt_shift_sub_scalar hLg1 (t + k) r).const_sub (L (g₁ (t + k)))).congr_deriv
        (by simp)
    have hH₁b : ∀ r, 0 ≤ r → |H₁ r| ≤ Mₜ * r := fun r hr ↦
      abs_sub_le_of_hasDerivAt_le_linear (by simp [H₁]) hH₁d (fun s _ ↦ by
        calc |⟪w, g₂ (t + k - s)⟫|
            ≤ ‖w‖ * ‖g₂ (t + k - s)‖ := abs_real_inner_le_norm w _
          _ = ‖g₂ (t + k - s)‖ := by rw [hw_norm, one_mul]
          _ ≤ Mₜ := hbd (t + k - s)) hr
    have hH₀d : ∀ r, HasDerivAt H₀ (H₁ r) r := fun r ↦ by
      have hlin : HasDerivAt (fun s ↦ s * L (g₁ (t + k))) (L (g₁ (t + k))) r := by
        simpa using (hasDerivAt_id' r).mul_const (L (g₁ (t + k)))
      exact (((hasDerivAt_shift_sub_scalar hLg0 (t + k) r).sub_const (L (g (t + k)))).add
        hlin).congr_deriv (by dsimp [H₁]; ring)
    have hH₀b : |H₀ k| ≤ (Mₜ / 2) * k ^ 2 :=
      abs_sub_le_of_hasDerivAt_le_quad (by simp [H₀]) hH₀d hH₁b hk.le
    have hw_err : ⟪w, err⟫ = ‖err‖ := by
      dsimp [w]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [herr_pos.ne']
    have hpair : -k⁻¹ * H₀ k = ‖err‖ := by
      have hH₀k : H₀ k = L (g t) - L (g (t + k)) + k * L (g₁ (t + k)) := by
        simp [H₀]
      rw [hH₀k, ← hw_err]
      dsimp [err, L]
      rw [inner_sub_right, real_inner_smul_right, inner_sub_right]
      field_simp [hk.ne']
      ring
    have habs_eq : ‖err‖ = k⁻¹ * |H₀ k| := by
      have hnn : 0 ≤ ‖err‖ := norm_nonneg err
      rw [← abs_of_nonneg hnn, ← hpair, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hk)]
    rw [habs_eq]
    calc k⁻¹ * |H₀ k|
        ≤ k⁻¹ * ((Mₜ / 2) * k ^ 2) :=
          mul_le_mul_of_nonneg_left hH₀b (inv_nonneg.mpr hk.le)
      _ = (Mₜ / 2) * k := by field_simp [hk.ne']

/-- Local truncation error residual of Step 1 of the proposed scheme
evaluated on a continuum magnetization field `m` at time step `(t, t + k)` and cell `idx`. -/
noncomputable def proposedStepOneResidual (d N : ℕ) (k h α : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (idx : Fin d → Fin N) : EuclideanSpace ℝ (Fin 3) :=
  let mPrev := sampleGrid d N h (m t)
  let mNext := sampleGrid d N h (m (t + k))
  k⁻¹ • (mNext idx - mPrev idx) +
    euclidCross (mPrev idx) (neumannFDLaplacian d N h mNext idx) +
    α • euclidCross (mPrev idx) (euclidCross (mPrev idx) (neumannFDLaplacian d N h mNext idx))

/-- Local truncation error residual of Step 2 of the proposed scheme
evaluated on a continuum magnetization field `m` at time step `(t, t + k)` and cell `idx`. -/
noncomputable def proposedStepTwoResidual (d N : ℕ) (k h α : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (idx : Fin d → Fin N) : EuclideanSpace ℝ (Fin 3) :=
  let mPrev := sampleGrid d N h (m t)
  let mNext := sampleGrid d N h (m (t + k))
  let mAvg := (2 : ℝ)⁻¹ • (mNext idx + mPrev idx)
  k⁻¹ • (mNext idx - mPrev idx) +
    euclidCross mAvg (neumannFDLaplacian d N h mNext idx) +
    α • euclidCross mAvg (euclidCross (mPrev idx) (neumannFDLaplacian d N h mNext idx))

/-- **First-order-in-time, second-order-in-space ($O(k + h^2)$) local truncation error for Step 1**
of `\label{eq-proposed-scheme}` along any smooth unit-sphere solution of the simplified exchange
LLG equation. -/
theorem norm_proposedStepOneResidual_le {d N : ℕ} {k h α M₁ Mₜ MΔ Cx : ℝ}
    (hk : 0 < k) (hM₁ : 0 ≤ M₁)
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsSimplifiedLLGSolution m α)
    (hm_norm : ∀ s x, ‖m s x‖ = 1)
    (hm_t2 : ∀ x, ContDiff ℝ 2 (fun s ↦ m s x))
    (hbd1 : ∀ s x, ‖deriv (fun r ↦ m r x) s‖ ≤ M₁)
    (hbd2 : ∀ s x, ‖iteratedDeriv 2 (fun r ↦ m r x) s‖ ≤ Mₜ)
    (idx : Fin d → Fin N) (t : ℝ)
    (hbdΔ : ‖Laplacian.laplacian (m (t + k)) (cellCenterPoint d N h idx)‖ ≤ MΔ)
    (hspat : ‖neumannFDLaplacian d N h (sampleGrid d N h (m (t + k))) idx -
      Laplacian.laplacian (m (t + k)) (cellCenterPoint d N h idx)‖ ≤ Cx * h ^ 2) :
    ‖proposedStepOneResidual d N k h α m t idx‖ ≤
      (Mₜ / 2 + (1 + 2 * |α|) * M₁ * MΔ) * k + (1 + |α|) * Cx * h ^ 2 := by
  let x := cellCenterPoint d N h idx
  let u₀ := m t x
  let u₁ := m (t + k) x
  let L₁ := Laplacian.laplacian (m (t + k)) x
  let Lh := neumannFDLaplacian d N h (sampleGrid d N h (m (t + k))) idx
  have hu₀ : ‖u₀‖ = 1 := hm_norm t x
  have hu₁ : ‖u₁‖ = 1 := hm_norm (t + k) x
  have hdu : ‖u₁ - u₀‖ ≤ M₁ * k :=
    norm_sub_le_of_deriv_le (fun s ↦ (hm_t2 x).differentiable two_ne_zero s) hM₁
      (fun s ↦ hbd1 s x) t hk.le
  have hdt : ‖k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)‖ ≤ (Mₜ / 2) * k :=
    norm_backward_euler_truncation_le (hm_t2 x) (le_trans (norm_nonneg _) (hbd2 0 x))
      (fun s ↦ hbd2 s x) t hk
  have hpde' : deriv (fun s ↦ m s x) (t + k) =
      -euclidCross u₁ L₁ - α • euclidCross u₁ (euclidCross u₁ L₁) :=
    ((isSimplifiedLLGSolution_iff m α).mp hsol (t + k) x).2
  have hdecomp : proposedStepOneResidual d N k h α m t idx =
      (k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)) +
      euclidCross (u₀ - u₁) L₁ +
      euclidCross u₀ (Lh - L₁) +
      α • (euclidCross (u₀ - u₁) (euclidCross u₀ L₁) +
        euclidCross u₁ (euclidCross (u₀ - u₁) L₁) +
        euclidCross u₀ (euclidCross u₀ (Lh - L₁))) := by
    simp only [proposedStepOneResidual, sampleGrid_apply]
    change k⁻¹ • (u₁ - u₀) + euclidCross u₀ Lh +
        α • euclidCross u₀ (euclidCross u₀ Lh) =
      (k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)) +
      euclidCross (u₀ - u₁) L₁ +
      euclidCross u₀ (Lh - L₁) +
      α • (euclidCross (u₀ - u₁) (euclidCross u₀ L₁) +
        euclidCross u₁ (euclidCross (u₀ - u₁) L₁) +
        euclidCross u₀ (euclidCross u₀ (Lh - L₁)))
    simp only [hpde', euclidCross_sub_left, euclidCross_sub_right]
    module
  have hb1 : ‖euclidCross (u₀ - u₁) L₁‖ ≤ M₁ * MΔ * k := by
    calc ‖euclidCross (u₀ - u₁) L₁‖
        ≤ ‖u₀ - u₁‖ * ‖L₁‖ := norm_euclidCross_le _ _
      _ = ‖u₁ - u₀‖ * ‖L₁‖ := by rw [norm_sub_rev]
      _ ≤ (M₁ * k) * MΔ := mul_le_mul hdu hbdΔ (norm_nonneg _) (mul_nonneg hM₁ hk.le)
      _ = M₁ * MΔ * k := by ring
  have hb2 : ‖euclidCross u₀ (Lh - L₁)‖ ≤ Cx * h ^ 2 := by
    calc ‖euclidCross u₀ (Lh - L₁)‖
        ≤ ‖u₀‖ * ‖Lh - L₁‖ := norm_euclidCross_le _ _
      _ = ‖Lh - L₁‖ := by rw [hu₀, one_mul]
      _ ≤ Cx * h ^ 2 := hspat
  have hb3 : ‖euclidCross (u₀ - u₁) (euclidCross u₀ L₁)‖ ≤ M₁ * MΔ * k := by
    calc ‖euclidCross (u₀ - u₁) (euclidCross u₀ L₁)‖
        ≤ ‖u₀ - u₁‖ * ‖euclidCross u₀ L₁‖ := norm_euclidCross_le _ _
      _ ≤ ‖u₁ - u₀‖ * (‖u₀‖ * ‖L₁‖) := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (norm_euclidCross_le _ _) (norm_nonneg _)
      _ ≤ (M₁ * k) * (1 * MΔ) := by
          rw [hu₀]
          exact mul_le_mul hdu (mul_le_mul_of_nonneg_left hbdΔ zero_le_one)
            (mul_nonneg zero_le_one (norm_nonneg L₁)) (mul_nonneg hM₁ hk.le)
      _ = M₁ * MΔ * k := by ring
  have hb4 : ‖euclidCross u₁ (euclidCross (u₀ - u₁) L₁)‖ ≤ M₁ * MΔ * k := by
    calc ‖euclidCross u₁ (euclidCross (u₀ - u₁) L₁)‖
        ≤ ‖u₁‖ * ‖euclidCross (u₀ - u₁) L₁‖ := norm_euclidCross_le _ _
      _ = ‖euclidCross (u₀ - u₁) L₁‖ := by rw [hu₁, one_mul]
      _ ≤ M₁ * MΔ * k := hb1
  have hb5 : ‖euclidCross u₀ (euclidCross u₀ (Lh - L₁))‖ ≤ Cx * h ^ 2 := by
    calc ‖euclidCross u₀ (euclidCross u₀ (Lh - L₁))‖
        ≤ ‖u₀‖ * ‖euclidCross u₀ (Lh - L₁)‖ := norm_euclidCross_le _ _
      _ = ‖euclidCross u₀ (Lh - L₁)‖ := by rw [hu₀, one_mul]
      _ ≤ Cx * h ^ 2 := hb2
  have hb_damp : ‖α • (euclidCross (u₀ - u₁) (euclidCross u₀ L₁) +
      euclidCross u₁ (euclidCross (u₀ - u₁) L₁) +
      euclidCross u₀ (euclidCross u₀ (Lh - L₁)))‖ ≤
      |α| * (2 * M₁ * MΔ * k + Cx * h ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
    have htri1 := norm_add_le
      (euclidCross (u₀ - u₁) (euclidCross u₀ L₁) + euclidCross u₁ (euclidCross (u₀ - u₁) L₁))
      (euclidCross u₀ (euclidCross u₀ (Lh - L₁)))
    have htri2 := norm_add_le
      (euclidCross (u₀ - u₁) (euclidCross u₀ L₁)) (euclidCross u₁ (euclidCross (u₀ - u₁) L₁))
    linarith [htri1, htri2, hb3, hb4, hb5]
  rw [hdecomp]
  have htriA := norm_add_le
    ((k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)) +
      euclidCross (u₀ - u₁) L₁ + euclidCross u₀ (Lh - L₁))
    (α • (euclidCross (u₀ - u₁) (euclidCross u₀ L₁) +
      euclidCross u₁ (euclidCross (u₀ - u₁) L₁) +
      euclidCross u₀ (euclidCross u₀ (Lh - L₁))))
  have htriB := norm_add_le
    ((k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)) + euclidCross (u₀ - u₁) L₁)
    (euclidCross u₀ (Lh - L₁))
  have htriC := norm_add_le
    (k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)) (euclidCross (u₀ - u₁) L₁)
  linarith [htriA, htriB, htriC, hdt, hb1, hb2, hb_damp]

/-- **First-order-in-time, second-order-in-space ($O(k + h^2)$) local truncation error for Step 2**
of `\label{eq-proposed-scheme}` along any smooth unit-sphere solution of the simplified exchange
LLG equation. -/
theorem norm_proposedStepTwoResidual_le {d N : ℕ} {k h α M₁ Mₜ MΔ Cx : ℝ}
    (hk : 0 < k) (hM₁ : 0 ≤ M₁)
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsSimplifiedLLGSolution m α)
    (hm_norm : ∀ s x, ‖m s x‖ = 1)
    (hm_t2 : ∀ x, ContDiff ℝ 2 (fun s ↦ m s x))
    (hbd1 : ∀ s x, ‖deriv (fun r ↦ m r x) s‖ ≤ M₁)
    (hbd2 : ∀ s x, ‖iteratedDeriv 2 (fun r ↦ m r x) s‖ ≤ Mₜ)
    (idx : Fin d → Fin N) (t : ℝ)
    (hbdΔ : ‖Laplacian.laplacian (m (t + k)) (cellCenterPoint d N h idx)‖ ≤ MΔ)
    (hspat : ‖neumannFDLaplacian d N h (sampleGrid d N h (m (t + k))) idx -
      Laplacian.laplacian (m (t + k)) (cellCenterPoint d N h idx)‖ ≤ Cx * h ^ 2) :
    ‖proposedStepTwoResidual d N k h α m t idx‖ ≤
      (Mₜ / 2 + (1 / 2 + (3 / 2) * |α|) * M₁ * MΔ) * k + (1 + |α|) * Cx * h ^ 2 := by
  let x := cellCenterPoint d N h idx
  let u₀ := m t x
  let u₁ := m (t + k) x
  let uAvg := (2 : ℝ)⁻¹ • (u₁ + u₀)
  let L₁ := Laplacian.laplacian (m (t + k)) x
  let Lh := neumannFDLaplacian d N h (sampleGrid d N h (m (t + k))) idx
  have hu₀ : ‖u₀‖ = 1 := hm_norm t x
  have hu₁ : ‖u₁‖ = 1 := hm_norm (t + k) x
  have huAvg_le : ‖uAvg‖ ≤ 1 := by
    calc ‖uAvg‖
        = |(2 : ℝ)⁻¹| * ‖u₁ + u₀‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖u₁‖ + ‖u₀‖) := by
          rw [abs_of_pos (inv_pos.mpr zero_lt_two)]
          exact mul_le_mul_of_nonneg_left (norm_add_le u₁ u₀) (inv_nonneg.mpr zero_le_two)
      _ = 1 := by rw [hu₁, hu₀]; norm_num
  have hdu : ‖u₁ - u₀‖ ≤ M₁ * k :=
    norm_sub_le_of_deriv_le (fun s ↦ (hm_t2 x).differentiable two_ne_zero s) hM₁
      (fun s ↦ hbd1 s x) t hk.le
  have hdt : ‖k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)‖ ≤ (Mₜ / 2) * k :=
    norm_backward_euler_truncation_le (hm_t2 x) (le_trans (norm_nonneg _) (hbd2 (0 : ℝ) x))
      (fun s ↦ hbd2 s x) t hk
  have hpde' : deriv (fun s ↦ m s x) (t + k) =
      -euclidCross u₁ L₁ - α • euclidCross u₁ (euclidCross u₁ L₁) :=
    ((isSimplifiedLLGSolution_iff m α).mp hsol (t + k) x).2
  have hdecomp : proposedStepTwoResidual d N k h α m t idx =
      (k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)) +
      (2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) L₁ +
      euclidCross uAvg (Lh - L₁) +
      α • ((2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) (euclidCross u₀ L₁) +
        euclidCross u₁ (euclidCross (u₀ - u₁) L₁) +
        euclidCross uAvg (euclidCross u₀ (Lh - L₁))) := by
    simp only [proposedStepTwoResidual, sampleGrid_apply]
    change k⁻¹ • (u₁ - u₀) + euclidCross uAvg Lh +
        α • euclidCross uAvg (euclidCross u₀ Lh) =
      (k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)) +
      (2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) L₁ +
      euclidCross uAvg (Lh - L₁) +
      α • ((2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) (euclidCross u₀ L₁) +
        euclidCross u₁ (euclidCross (u₀ - u₁) L₁) +
        euclidCross uAvg (euclidCross u₀ (Lh - L₁)))
    have hsplit : uAvg = u₁ + (2 : ℝ)⁻¹ • (u₀ - u₁) := by
      dsimp only [uAvg]
      module
    rw [hpde', hsplit]
    simp only [euclidCross_add_left, euclidCross_sub_left,
      euclidCross_sub_right, euclidCross_smul_left]
    module
  have hb1 : ‖(2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) L₁‖ ≤ (1 / 2) * M₁ * MΔ * k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr zero_lt_two)]
    calc (2 : ℝ)⁻¹ * ‖euclidCross (u₀ - u₁) L₁‖
        ≤ (2 : ℝ)⁻¹ * (‖u₀ - u₁‖ * ‖L₁‖) :=
          mul_le_mul_of_nonneg_left (norm_euclidCross_le _ _) (inv_nonneg.mpr zero_le_two)
      _ = (2 : ℝ)⁻¹ * (‖u₁ - u₀‖ * ‖L₁‖) := by rw [norm_sub_rev]
      _ ≤ (2 : ℝ)⁻¹ * ((M₁ * k) * MΔ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hdu hbdΔ (norm_nonneg L₁) (mul_nonneg hM₁ hk.le))
            (inv_nonneg.mpr zero_le_two)
      _ = (1 / 2) * M₁ * MΔ * k := by ring
  have hb2 : ‖euclidCross uAvg (Lh - L₁)‖ ≤ Cx * h ^ 2 := by
    calc ‖euclidCross uAvg (Lh - L₁)‖
        ≤ ‖uAvg‖ * ‖Lh - L₁‖ := norm_euclidCross_le _ _
      _ ≤ 1 * (Cx * h ^ 2) :=
          mul_le_mul huAvg_le hspat (norm_nonneg _) zero_le_one
      _ = Cx * h ^ 2 := one_mul _
  have hb3 : ‖(2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) (euclidCross u₀ L₁)‖ ≤
      (1 / 2) * M₁ * MΔ * k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr zero_lt_two)]
    calc (2 : ℝ)⁻¹ * ‖euclidCross (u₀ - u₁) (euclidCross u₀ L₁)‖
        ≤ (2 : ℝ)⁻¹ * (‖u₀ - u₁‖ * ‖euclidCross u₀ L₁‖) :=
          mul_le_mul_of_nonneg_left (norm_euclidCross_le _ _) (inv_nonneg.mpr zero_le_two)
      _ ≤ (2 : ℝ)⁻¹ * (‖u₁ - u₀‖ * (‖u₀‖ * ‖L₁‖)) := by
          rw [norm_sub_rev]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr zero_le_two)
          exact mul_le_mul_of_nonneg_left (norm_euclidCross_le _ _) (norm_nonneg _)
      _ ≤ (2 : ℝ)⁻¹ * ((M₁ * k) * (1 * MΔ)) := by
          rw [hu₀]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr zero_le_two)
          exact mul_le_mul hdu (mul_le_mul_of_nonneg_left hbdΔ zero_le_one)
            (mul_nonneg zero_le_one (norm_nonneg L₁)) (mul_nonneg hM₁ hk.le)
      _ = (1 / 2) * M₁ * MΔ * k := by ring
  have hb4 : ‖euclidCross u₁ (euclidCross (u₀ - u₁) L₁)‖ ≤ M₁ * MΔ * k := by
    calc ‖euclidCross u₁ (euclidCross (u₀ - u₁) L₁)‖
        ≤ ‖u₁‖ * ‖euclidCross (u₀ - u₁) L₁‖ := norm_euclidCross_le _ _
      _ ≤ 1 * (‖u₁ - u₀‖ * ‖L₁‖) := by
          rw [hu₁, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (norm_euclidCross_le _ _) zero_le_one
      _ ≤ 1 * ((M₁ * k) * MΔ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hdu hbdΔ (norm_nonneg L₁) (mul_nonneg hM₁ hk.le)) zero_le_one
      _ = M₁ * MΔ * k := by ring
  have hb5 : ‖euclidCross uAvg (euclidCross u₀ (Lh - L₁))‖ ≤ Cx * h ^ 2 := by
    calc ‖euclidCross uAvg (euclidCross u₀ (Lh - L₁))‖
        ≤ ‖uAvg‖ * ‖euclidCross u₀ (Lh - L₁)‖ := norm_euclidCross_le _ _
      _ ≤ 1 * (‖u₀‖ * ‖Lh - L₁‖) :=
          mul_le_mul huAvg_le (norm_euclidCross_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * (Cx * h ^ 2)) := by
          rw [hu₀]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hspat zero_le_one) zero_le_one
      _ = Cx * h ^ 2 := by ring
  have hb_damp : ‖α • ((2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) (euclidCross u₀ L₁) +
      euclidCross u₁ (euclidCross (u₀ - u₁) L₁) +
      euclidCross uAvg (euclidCross u₀ (Lh - L₁)))‖ ≤
      |α| * ((3 / 2) * M₁ * MΔ * k + Cx * h ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
    have htri1 := norm_add_le
      ((2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) (euclidCross u₀ L₁) +
        euclidCross u₁ (euclidCross (u₀ - u₁) L₁))
      (euclidCross uAvg (euclidCross u₀ (Lh - L₁)))
    have htri2 := norm_add_le
      ((2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) (euclidCross u₀ L₁))
      (euclidCross u₁ (euclidCross (u₀ - u₁) L₁))
    linarith [htri1, htri2, hb3, hb4, hb5]
  rw [hdecomp]
  have htriA := norm_add_le
    ((k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)) +
      (2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) L₁ + euclidCross uAvg (Lh - L₁))
    (α • ((2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) (euclidCross u₀ L₁) +
      euclidCross u₁ (euclidCross (u₀ - u₁) L₁) +
      euclidCross uAvg (euclidCross u₀ (Lh - L₁))))
  have htriB := norm_add_le
    ((k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k)) +
      (2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) L₁)
    (euclidCross uAvg (Lh - L₁))
  have htriC := norm_add_le
    (k⁻¹ • (u₁ - u₀) - deriv (fun s ↦ m s x) (t + k))
    ((2 : ℝ)⁻¹ • euclidCross (u₀ - u₁) L₁)
  linarith [htriA, htriB, htriC, hdt, hb1, hb2, hb_damp]

/-- Global $O(k + h^2)$ local truncation error bound for Step 1 across all cells (including
boundary cells) when $N h = 1$ and $m(t + k)$ satisfies `SatisfiesHypercubeEvenReflection`. -/
theorem norm_proposedStepOneResidual_le_of_evenReflection {d N : ℕ} {k h α M₁ Mₜ MΔ M₄ : ℝ}
    (hk : 0 < k) (hh : 0 < h) (hNh : (N : ℝ) * h = 1)
    (hM₁ : 0 ≤ M₁) (hM₄ : 0 ≤ M₄)
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsSimplifiedLLGSolution m α)
    (hm_norm : ∀ s x, ‖m s x‖ = 1)
    (hm_t2 : ∀ x, ContDiff ℝ 2 (fun s ↦ m s x))
    (t : ℝ) (hm_x4 : ContDiff ℝ 4 (m (t + k)))
    (hRefl : SatisfiesHypercubeEvenReflection (m (t + k)))
    (hbd1 : ∀ s x, ‖deriv (fun r ↦ m r x) s‖ ≤ M₁)
    (hbd2 : ∀ s x, ‖iteratedDeriv 2 (fun r ↦ m r x) s‖ ≤ Mₜ)
    (hbd4 : ∀ x, ‖iteratedFDeriv ℝ 4 (m (t + k)) x‖ ≤ M₄)
    (idx : Fin d → Fin N)
    (hbdΔ : ‖Laplacian.laplacian (m (t + k)) (cellCenterPoint d N h idx)‖ ≤ MΔ) :
    ‖proposedStepOneResidual d N k h α m t idx‖ ≤
      (Mₜ / 2 + (1 + 2 * |α|) * M₁ * MΔ) * k +
        (1 + |α|) * ((d : ℝ) * (M₄ / 12)) * h ^ 2 :=
  norm_proposedStepOneResidual_le hk hM₁ hsol hm_norm hm_t2 hbd1 hbd2 idx t hbdΔ
    (norm_neumannFDLaplacian_sub_laplacian_le_of_evenReflection hh hNh hm_x4 hM₄ hbd4 hRefl idx)

/-- Global $O(k + h^2)$ local truncation error bound for Step 2 across all cells (including
boundary cells) when $N h = 1$ and $m(t + k)$ satisfies `SatisfiesHypercubeEvenReflection`. -/
theorem norm_proposedStepTwoResidual_le_of_evenReflection {d N : ℕ} {k h α M₁ Mₜ MΔ M₄ : ℝ}
    (hk : 0 < k) (hh : 0 < h) (hNh : (N : ℝ) * h = 1)
    (hM₁ : 0 ≤ M₁) (hM₄ : 0 ≤ M₄)
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsSimplifiedLLGSolution m α)
    (hm_norm : ∀ s x, ‖m s x‖ = 1)
    (hm_t2 : ∀ x, ContDiff ℝ 2 (fun s ↦ m s x))
    (t : ℝ) (hm_x4 : ContDiff ℝ 4 (m (t + k)))
    (hRefl : SatisfiesHypercubeEvenReflection (m (t + k)))
    (hbd1 : ∀ s x, ‖deriv (fun r ↦ m r x) s‖ ≤ M₁)
    (hbd2 : ∀ s x, ‖iteratedDeriv 2 (fun r ↦ m r x) s‖ ≤ Mₜ)
    (hbd4 : ∀ x, ‖iteratedFDeriv ℝ 4 (m (t + k)) x‖ ≤ M₄)
    (idx : Fin d → Fin N)
    (hbdΔ : ‖Laplacian.laplacian (m (t + k)) (cellCenterPoint d N h idx)‖ ≤ MΔ) :
    ‖proposedStepTwoResidual d N k h α m t idx‖ ≤
      (Mₜ / 2 + (1 / 2 + (3 / 2) * |α|) * M₁ * MΔ) * k +
        (1 + |α|) * ((d : ℝ) * (M₄ / 12)) * h ^ 2 :=
  norm_proposedStepTwoResidual_le hk hM₁ hsol hm_norm hm_t2 hbd1 hbd2 idx t hbdΔ
    (norm_neumannFDLaplacian_sub_laplacian_le_of_evenReflection hh hNh hm_x4 hM₄ hbd4 hRefl idx)

end LocalTruncationError

end Papers.arxiv_2602_12676
