module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_26603.BaseHolderCover

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unstable-Direction Basewise Hölder Estimate for the Pushforward Operator

This module proves the unstable-direction basewise Hölder step estimate
`pushforwardUnstable_baseHolder_step` on a shrunk local chart-norm cover (`Remark 1`), factored out
from `BaseHolderOperator.lean` (inside `namespace Papers.arxiv_2607_26603`).

## Main declarations

- `pushforwardUnstable_baseHolder_step`: unstable-component basewise Hölder step estimate across
  shrunk neighborhoods `W k` and `W m_fwd` when `dist x x' < 1` and `f x, f x' ∈ W m_fwd`.

## Source correspondence

- Section 3, Lemma 3.2 (`lm-Holder-along.base`, `arXiv:2607.26603`, lines 827–853):
  `pushforwardUnstable_baseHolder_step`.

## Formalization Notes

- As documented in `README.md#formalization-notes` and `ErrataBase.lean`, the basewise Hölder
  estimates require `f` to be bi-Lipschitz and `φ_x(0) = 0`, `ψ_x(0) = 0`, while avoiding smallness
  on `B_φ`, `B_ψ` via `min_bound_holder_interp`.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2607_26603

section ContractionInvariance

private lemma invStep_at_f_chart_diff
    {X F : Type*} {E : X → Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
    {Lf C_all C_inv C_Q M_inv M_P γ : ℝ}
    (hLf : 0 ≤ Lf) (hfLip : ∀ x y : X, dist (f x) (f y) ≤ Lf * dist x y)
    (hCall : 0 ≤ C_all) (hCinv : 0 ≤ C_inv) (hCQ : 0 ≤ C_Q)
    {ι κ : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {idx : κ → ι} {W : κ → Set X}
    (hSymm : ∀ i, ∀ y ∈ (e i).baseSet, ∀ w : F, ‖(e i).symmL ℝ y w‖ ≤ C_all * ‖w‖)
    (hCLM : ∀ i, ∀ y ∈ (e i).baseSet, ∀ w : E y,
      ‖(e i).continuousLinearMapAt ℝ y w‖ ≤ C_all * ‖w‖)
    (hInvBd : ∀ (y : X) (w : E y), ‖bundleInvStep f A y w‖ ≤ C_inv * ‖w‖)
    (hQBd : ∀ (y : X) (w : E y), ‖(ContinuousLinearMap.id ℝ (E y) - P y) w‖ ≤ C_Q * ‖w‖)
    (hInv_hold : IsBaseHolderAuto f.symm (fun z ↦ (bundleInvStep f A z).toContinuousLinearMap)
      e M_inv γ)
    (hQ_hold : IsBaseHolderAuto id (fun z ↦ ContinuousLinearMap.id ℝ (E z) - P z) e M_P γ)
    (hW_sub : ∀ k : κ, W k ⊆ (e (idx k)).baseSet)
    {k m_fwd : κ} {x x' : X}
    (hx : x ∈ W k) (hx' : x' ∈ W k) (hfx : f x ∈ W m_fwd) (hfx' : f x' ∈ W m_fwd) :
    let Au_inv_hat : X → (F →L[ℝ] F) := fun y ↦
      ((e (idx k)).continuousLinearMapAt ℝ y).comp
        ((((A y).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.id ℝ (E (f y)) - P (f y))).comp
            ((e (idx m_fwd)).symmL ℝ (f y)))
    ‖Au_inv_hat x - Au_inv_hat x'‖ ≤
      (M_inv * Lf ^ γ * (C_all ^ 2 * C_Q) + (C_all ^ 2 * C_inv) * (M_P * Lf ^ γ)) *
        dist x x' ^ γ := by
  rcases isBaseHolderAuto_iff.mp hInv_hold with ⟨hMinv, hγ0, _, hInv_bd⟩
  rcases isBaseHolderAuto_iff.mp hQ_hold with ⟨hMP, _, _, hQ_bd⟩
  intro Au_inv_hat
  let Binv : X → (F →L[ℝ] F) := fun z ↦
    ((e (idx k)).continuousLinearMapAt ℝ (f.symm z)).comp
      ((bundleInvStep f A z).toContinuousLinearMap.comp ((e (idx m_fwd)).symmL ℝ z))
  let Qhat : X → (F →L[ℝ] F) := fun z ↦
    ((e (idx m_fwd)).continuousLinearMapAt ℝ z).comp
      ((ContinuousLinearMap.id ℝ (E z) - P z).comp ((e (idx m_fwd)).symmL ℝ z))
  have hfac : ∀ y : X, y ∈ W k → f y ∈ W m_fwd →
      Au_inv_hat y = (Binv (f y)).comp (Qhat (f y)) := fun y _ hfy ↦ by
    ext w
    simp only [Au_inv_hat, Binv, Qhat, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [(e (idx m_fwd)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub m_fwd hfy)]
    let q := (ContinuousLinearMap.id ℝ (E (f y)) - P (f y))
      ((e (idx m_fwd)).symmL ℝ (f y) w)
    have hinv : bundleInvStep f A (f y) q =
        bundleFiberTransport E (f.symm_apply_apply y).symm ((A y).symm q) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        bundleInvStep_apply_A f A y ((A y).symm q)
    rw [hinv, clm_bundleFiberTransport]
  have hBinv_diff : ‖Binv (f x) - Binv (f x')‖ ≤ M_inv * Lf ^ γ * dist x x' ^ γ := by
    have hfx_k : f.symm (f x) ∈ (e (idx k)).baseSet := by
      rw [f.symm_apply_apply]; exact hW_sub k hx
    have hfx'_k : f.symm (f x') ∈ (e (idx k)).baseSet := by
      rw [f.symm_apply_apply]; exact hW_sub k hx'
    have h1 := hInv_bd (idx m_fwd) (idx k) (f x) (f x') (hW_sub m_fwd hfx)
      (hW_sub m_fwd hfx') hfx_k hfx'_k
    calc ‖Binv (f x) - Binv (f x')‖ ≤ M_inv * dist (f x) (f x') ^ γ := h1
      _ ≤ M_inv * (Lf * dist x x') ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hfLip x x') hγ0.le) hMinv.le
      _ = M_inv * Lf ^ γ * dist x x' ^ γ := by rw [Real.mul_rpow hLf dist_nonneg]; ring
  have hQhat_diff : ‖Qhat (f x) - Qhat (f x')‖ ≤ M_P * Lf ^ γ * dist x x' ^ γ := by
    have h1 := hQ_bd (idx m_fwd) (idx m_fwd) (f x) (f x') (hW_sub m_fwd hfx)
      (hW_sub m_fwd hfx') (hW_sub m_fwd hfx) (hW_sub m_fwd hfx')
    dsimp only [id_eq] at h1
    calc ‖Qhat (f x) - Qhat (f x')‖ ≤ M_P * dist (f x) (f x') ^ γ := h1
      _ ≤ M_P * (Lf * dist x x') ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hfLip x x') hγ0.le) hMP.le
      _ = M_P * Lf ^ γ * dist x x' ^ γ := by rw [Real.mul_rpow hLf dist_nonneg]; ring
  have hQx_bd : ‖Qhat (f x)‖ ≤ C_all ^ 2 * C_Q := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [Qhat, ContinuousLinearMap.comp_apply]
    calc ‖(e (idx m_fwd)).continuousLinearMapAt ℝ (f x)
            ((ContinuousLinearMap.id ℝ (E (f x)) - P (f x))
              ((e (idx m_fwd)).symmL ℝ (f x) w))‖
        ≤ C_all * ‖(ContinuousLinearMap.id ℝ (E (f x)) - P (f x))
            ((e (idx m_fwd)).symmL ℝ (f x) w)‖ := hCLM (idx m_fwd) (f x) (hW_sub m_fwd hfx) _
      _ ≤ C_all * (C_Q * ‖(e (idx m_fwd)).symmL ℝ (f x) w‖) :=
          mul_le_mul_of_nonneg_left (hQBd (f x) _) hCall
      _ ≤ C_all * (C_Q * (C_all * ‖w‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hSymm (idx m_fwd) (f x) (hW_sub m_fwd hfx) w) hCQ) hCall
      _ = C_all ^ 2 * C_Q * ‖w‖ := by ring
  have hBx'_bd : ‖Binv (f x')‖ ≤ C_all ^ 2 * C_inv := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [Binv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hfx'_k : f.symm (f x') ∈ (e (idx k)).baseSet := by
      rw [f.symm_apply_apply]; exact hW_sub k hx'
    calc ‖(e (idx k)).continuousLinearMapAt ℝ (f.symm (f x'))
            (bundleInvStep f A (f x') ((e (idx m_fwd)).symmL ℝ (f x') w))‖
        ≤ C_all * ‖bundleInvStep f A (f x') ((e (idx m_fwd)).symmL ℝ (f x') w)‖ :=
          hCLM (idx k) (f.symm (f x')) hfx'_k _
      _ ≤ C_all * (C_inv * ‖(e (idx m_fwd)).symmL ℝ (f x') w‖) :=
          mul_le_mul_of_nonneg_left (hInvBd (f x') _) hCall
      _ ≤ C_all * (C_inv * (C_all * ‖w‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hSymm (idx m_fwd) (f x') (hW_sub m_fwd hfx') w) hCinv)
            hCall
      _ = C_all ^ 2 * C_inv * ‖w‖ := by ring
  rw [hfac x hx hfx, hfac x' hx' hfx']
  have hsplit : (Binv (f x)).comp (Qhat (f x)) - (Binv (f x')).comp (Qhat (f x')) =
      (Binv (f x) - Binv (f x')).comp (Qhat (f x)) +
        (Binv (f x')).comp (Qhat (f x) - Qhat (f x')) := by
    ext w; simp
  rw [hsplit]
  calc ‖(Binv (f x) - Binv (f x')).comp (Qhat (f x)) +
          (Binv (f x')).comp (Qhat (f x) - Qhat (f x'))‖
      ≤ ‖Binv (f x) - Binv (f x')‖ * ‖Qhat (f x)‖ +
          ‖Binv (f x')‖ * ‖Qhat (f x) - Qhat (f x')‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ (M_inv * Lf ^ γ * dist x x' ^ γ) * (C_all ^ 2 * C_Q) +
          (C_all ^ 2 * C_inv) * (M_P * Lf ^ γ * dist x x' ^ γ) :=
        add_le_add (mul_le_mul hBinv_diff hQx_bd (norm_nonneg _) (by positivity))
          (mul_le_mul hBx'_bd hQhat_diff (norm_nonneg _) (by positivity))
    _ = (M_inv * Lf ^ γ * (C_all ^ 2 * C_Q) + (C_all ^ 2 * C_inv) * (M_P * Lf ^ γ)) *
          dist x x' ^ γ := by ring

/-- Unstable-direction basewise Hölder step estimate for `pushforwardUnstableVal` across shrunk
neighborhoods `W k` and `W m_fwd` when `dist x x' < 1` and `f x, f x' ∈ W m_fwd`. -/
theorem pushforwardUnstable_baseHolder_step
    {X F : Type*} {E : X → Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ ℓf Lf M_A β γ ε alphatilde α M R_norm : ℝ}
    {r₁ C_all C_inv C_Q c₁ c₂ M_inv M_P M_φ M_ψ : ℝ}
    {φ ψ : ∀ x : X, E x → E (f x)} {ι κ : Type*}
    {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {idx : κ → ι} {W : κ → Set X} {nrmW : κ → F → ℝ}
    (hnrm : IsBundleNorm nrm) (hnrmW : IsBundleNorm (E := fun _ : κ ↦ F) nrmW)
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (hψ0 : ∀ x : X, ψ x 0 = 0)
    (hHolderψ : IsBaseHolderFiberMap f ψ e M_ψ β)
    (hr₁ : 0 < r₁)
    (heqv_bd : ∀ (y : X) (w : E y), r₁ * ‖w‖ ≤ nrm y w)
    (hCall : 0 < C_all)
    (hSymm : ∀ i, ∀ y ∈ (e i).baseSet, ∀ w : F, ‖(e i).symmL ℝ y w‖ ≤ C_all * ‖w‖)
    (hCLM : ∀ i, ∀ y ∈ (e i).baseSet, ∀ w : E y,
      ‖(e i).continuousLinearMapAt ℝ y w‖ ≤ C_all * ‖w‖)
    (hCinv : 0 ≤ C_inv)
    (hInvBd : ∀ (y : X) (w : E y), ‖bundleInvStep f A y w‖ ≤ C_inv * ‖w‖)
    (hCQ : 0 ≤ C_Q)
    (hQBd : ∀ (y : X) (w : E y), ‖(ContinuousLinearMap.id ℝ (E y) - P y) w‖ ≤ C_Q * ‖w‖)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hW_eqv : ∀ (k : κ) (w : F), c₁ * ‖w‖ ≤ nrmW k w ∧ nrmW k w ≤ c₂ * ‖w‖)
    (hInv_hold : IsBaseHolderAuto f.symm (fun z ↦ (bundleInvStep f A z).toContinuousLinearMap)
      e M_inv γ)
    (hQ_hold : IsBaseHolderAuto id (fun z ↦ ContinuousLinearMap.id ℝ (E z) - P z) e M_P γ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (_hγ0 : 0 < γ) (hγβ : γ ≤ β) (halphatilde0 : 0 < alphatilde) (halphatilde : alphatilde ≤ α * γ)
    (hM : 0 ≤ M) (hR : 0 ≤ R_norm)
    (hW_sub : ∀ k : κ, W k ⊆ (e (idx k)).baseSet)
    (hratio : ∀ (k : κ) (y : X), y ∈ W k → ∀ w : F,
      (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ nrmW k w ∧
        nrmW k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w)) :
    ∃ C_U : ℝ, 0 ≤ C_U ∧
      ∀ (Mtilde : ℝ), 0 ≤ Mtilde →
      ∀ (σ : BoundedBundleSection F E nrm),
        σ ∈ BaseHolderSectionSet nrm e idx W nrmW M α alphatilde Mtilde R_norm →
        ∀ (k : κ) (x x' : X) (v : F),
          x ∈ W k → x' ∈ W k → dist x x' < 1 →
          (∃ m_fwd : κ, f x ∈ W m_fwd ∧ f x' ∈ W m_fwd) →
          nrmW k ((e (idx k)).continuousLinearMapAt ℝ x
              (pushforwardUnstableVal A P φ ψ σ.val x ((e (idx k)).symmL ℝ x v)) -
            (e (idx k)).continuousLinearMapAt ℝ x'
              (pushforwardUnstableVal A P φ ψ σ.val x' ((e (idx k)).symmL ℝ x' v))) ≤
            (((1 + ε) / (1 - ε)) * τ *
                (((1 + ε) / (1 - ε)) ^ α * (L + δ) ^ α * max 1 (Lf ^ alphatilde) + δ) *
                Mtilde + C_U) *
              dist x x' ^ alphatilde * nrmW k v ^ α := by
  rcases isAdaptedBundleNorm_iff.mp hadapt with ⟨hτ0, _, _, _⟩
  rcases hasTwoSidedBundleBounds_iff.mp hbounds with ⟨_, hℓL, hbd⟩
  rcases isBiLipschitzHomeomorph_iff.mp hf with ⟨_, hLf, hfLip, _⟩
  rcases isBaseHolderAuto_iff.mp hHolderA with ⟨hMA, hβ0, _, hA_hold⟩
  rcases isBaseHolderFiberMap_iff.mp hHolderφ with ⟨hMφ, _, _, hφ_hold⟩
  rcases isBaseHolderFiberMap_iff.mp hHolderψ with ⟨hMψ, _, _, hψ_hold⟩
  rcases isBaseHolderAuto_iff.mp hInv_hold with ⟨hMinv, _, _, _⟩
  rcases isBaseHolderAuto_iff.mp hQ_hold with ⟨hMP, _, _, _⟩
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨hα0, hα1, _, _⟩
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have hδ0 : 0 ≤ δ := hφ.nonneg
  have hLδ_pos : 0 < L + δ := by linarith [(hasTwoSidedBundleBounds_iff.mp hbounds).1.trans_le hℓL]
  let C : ℝ := (1 + ε) / (1 - ε)
  have hC : 0 < C := div_pos h1p h1m
  let B_φ : ℝ := bundlePerturbationBound F E f nrm φ
  let B_ψ : ℝ := bundlePerturbationBound F E f nrm ψ
  have hBφ0 : 0 ≤ B_φ := bundlePerturbationBound_nonneg hnrm hφ.bounded
  have hBψ0 : 0 ≤ B_ψ := bundlePerturbationBound_nonneg hnrm hψ.bounded
  let C_Au_diff : ℝ := M_inv * Lf ^ γ * (C_all ^ 2 * C_Q) + (C_all ^ 2 * C_inv) * (M_P * Lf ^ γ)
  let C_σ_k : ℝ := (C_all / r₁) * M * (1 - ε)⁻¹ ^ α
  let C_W_k1 : ℝ := (C_all / r₁) * (2 * δ * (1 - ε)⁻¹)
  let C_W_k2 : ℝ := (C_all / r₁) * (M * ((L + δ) ^ α + δ) * (1 - ε)⁻¹ ^ α)
  let B_E0 : ℝ := (1 + ε) * τ * (B_φ + R_norm + B_ψ) + C * τ * (1 + ε) * (B_φ + R_norm + B_ψ)
  let C_lin_E0 : ℝ := c₂ * C_Au_diff
  let C_E0 : ℝ := max (C_lin_E0 * (C_W_k1 + C_W_k2))
    (B_E0 ^ (1 - α) * (C_lin_E0 * (C_W_k1 + C_W_k2)) ^ α)
  let C_lin_φ : ℝ := c₂ * M_φ * c₁⁻¹
  let C_E1 : ℝ := C * τ * max (C_lin_φ * 1) ((2 * (1 + ε) * B_φ) ^ (1 - α) * (C_lin_φ * 1) ^ α)
  let C_E2b : ℝ := C * τ * ((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * (M_A + M_φ) * c₁⁻¹) ^ α)
  let C_lin_ψ : ℝ := c₂ * M_ψ
  let C_E3a : ℝ := C * τ * max (C_lin_ψ * (c₁⁻¹ + C_σ_k))
    ((2 * (1 + ε) * B_ψ) ^ (1 - α) * (C_lin_ψ * (c₁⁻¹ + C_σ_k)) ^ α)
  let C_U : ℝ := C_E0 + C_E1 + C_E2b + C_E3a
  refine ⟨C_U, by positivity, fun Mtilde hMtilde σ hσ k x x' v hx hx' hd1 ⟨m_fwd, hfx, hfx'⟩ ↦ ?_⟩
  rcases mem_baseHolderSectionSet_iff.mp hσ with ⟨hσ0, hσ_bd, hσ_hold, hσ_base⟩
  have hnv0 : 0 ≤ nrmW k v := (mul_nonneg hc₁.le (norm_nonneg v)).trans (hW_eqv k v).1
  have hv_le : ‖v‖ ≤ c₁⁻¹ * nrmW k v := (le_inv_mul_iff₀ hc₁).mpr (hW_eqv k v).1
  have hdist_rpow : ∀ {η₁ η₂ : ℝ}, 0 < η₁ → η₁ ≤ η₂ → dist x x' ^ η₂ ≤ dist x x' ^ η₁ :=
    fun h1 h12 ↦ dist_rpow_le_of_le_of_lt_one hd1 h1 h12
  have hdist_fwd_at : dist (f x) (f x') ^ alphatilde ≤
      max 1 (Lf ^ alphatilde) * dist x x' ^ alphatilde := by
    calc dist (f x) (f x') ^ alphatilde ≤ (Lf * dist x x') ^ alphatilde :=
          Real.rpow_le_rpow dist_nonneg (hfLip x x') halphatilde0.le
      _ = Lf ^ alphatilde * dist x x' ^ alphatilde := Real.mul_rpow hLf.le dist_nonneg
      _ ≤ max 1 (Lf ^ alphatilde) * dist x x' ^ alphatilde :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  let vx : E x := (e (idx k)).symmL ℝ x v
  let vx' : E x' := (e (idx k)).symmL ℝ x' v
  let Au_inv_hat : X → (F →L[ℝ] F) := fun y ↦
    ((e (idx k)).continuousLinearMapAt ℝ y).comp
      ((((A y).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.id ℝ (E (f y)) - P (f y))).comp
          ((e (idx m_fwd)).symmL ℝ (f y)))
  have hAu_bd : ∀ (y : X) (hy : y ∈ W k) (hfy : f y ∈ W m_fwd) (w : F),
      nrmW k (Au_inv_hat y w) ≤ C * τ * nrmW m_fwd w := fun y hy hfy w ↦ by
    let q := (e (idx m_fwd)).symmL ℝ (f y) w
    have hPP : P (f y) (P (f y) q) = P (f y) q := DFunLike.congr_fun (hP_idem (f y)).eq q
    have hker : q - P (f y) q ∈ LinearMap.ker (P (f y) : E (f y) →ₗ[ℝ] E (f y)) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
    have h1 : nrmW k (Au_inv_hat y w) ≤ (1 + ε) * nrm y ((A y).symm (q - P (f y) q)) := by
      simpa only [Au_inv_hat, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply] using
        nrmW_clm_le (hW_sub k hy) (hratio k y hy) ((A y).symm (q - P (f y) q))
    have h2 : nrm y ((A y).symm (q - P (f y) q)) ≤ τ * nrm (f y) q :=
      (adaptedNorm_symm_le hadapt hker).trans
        (mul_le_mul_of_nonneg_left (hmax.sub_proj_le (f y) q) hτ0.le)
    have h3 : nrm (f y) q ≤ (1 - ε)⁻¹ * nrmW m_fwd w :=
      (le_inv_mul_iff₀ h1m).mpr (hratio m_fwd (f y) hfy w).1
    calc nrmW k (Au_inv_hat y w) ≤ (1 + ε) * (τ * ((1 - ε)⁻¹ * nrmW m_fwd w)) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left h3 hτ0.le)) h1p.le)
      _ = C * τ * nrmW m_fwd w := by dsimp only [C]; ring
  let φhat_x : F := (e (idx m_fwd)).continuousLinearMapAt ℝ (f x) (φ x vx)
  let φhat_x' : F := (e (idx m_fwd)).continuousLinearMapAt ℝ (f x') (φ x' vx')
  let Aφ_x : F := (e (idx m_fwd)).continuousLinearMapAt ℝ (f x) (A x vx + φ x vx)
  let Aφ_x' : F := (e (idx m_fwd)).continuousLinearMapAt ℝ (f x') (A x' vx' + φ x' vx')
  let σhat_f_x : F :=
    (e (idx m_fwd)).continuousLinearMapAt ℝ (f x)
      (σ.val (f x) ((e (idx m_fwd)).symmL ℝ (f x) Aφ_x))
  let σhat'_f : F :=
    (e (idx m_fwd)).continuousLinearMapAt ℝ (f x')
      (σ.val (f x') ((e (idx m_fwd)).symmL ℝ (f x') Aφ_x))
  let σhat_f_x' : F :=
    (e (idx m_fwd)).continuousLinearMapAt ℝ (f x')
      (σ.val (f x') ((e (idx m_fwd)).symmL ℝ (f x') Aφ_x'))
  let σhat_x : F := (e (idx k)).continuousLinearMapAt ℝ x (σ.val x vx)
  let σhat_x' : F := (e (idx k)).continuousLinearMapAt ℝ x' (σ.val x' vx')
  let ψhat_x : F :=
    (e (idx m_fwd)).continuousLinearMapAt ℝ (f x) (ψ x ((e (idx k)).symmL ℝ x (v + σhat_x)))
  let ψhat_mid : F :=
    (e (idx m_fwd)).continuousLinearMapAt ℝ (f x') (ψ x' ((e (idx k)).symmL ℝ x' (v + σhat_x)))
  let ψhat_x' : F :=
    (e (idx m_fwd)).continuousLinearMapAt ℝ (f x') (ψ x' ((e (idx k)).symmL ℝ x' (v + σhat_x')))
  let W_x : F := φhat_x + σhat_f_x - ψhat_x
  let W_x' : F := φhat_x' + σhat_f_x' - ψhat_x'
  have hunstab_eq : ∀ (y : X) (hy : y ∈ W k) (hfy : f y ∈ W m_fwd),
      (e (idx k)).continuousLinearMapAt ℝ y
        (pushforwardUnstableVal A P φ ψ σ.val y ((e (idx k)).symmL ℝ y v)) =
      Au_inv_hat y ((e (idx m_fwd)).continuousLinearMapAt ℝ (f y)
        (φ y ((e (idx k)).symmL ℝ y v) +
          σ.val (f y) (A y ((e (idx k)).symmL ℝ y v) + φ y ((e (idx k)).symmL ℝ y v)) -
          ψ y ((e (idx k)).symmL ℝ y v + σ.val y ((e (idx k)).symmL ℝ y v)))) :=
    fun y _ hfy ↦ by
      rw [pushforwardUnstableVal_apply]
      simp only [Au_inv_hat, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply]
      rw [(e (idx m_fwd)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub m_fwd hfy)]
  have hWx_eq : (e (idx m_fwd)).continuousLinearMapAt ℝ (f x)
      (φ x vx + σ.val (f x) (A x vx + φ x vx) - ψ x (vx + σ.val x vx)) = W_x := by
    rw [map_sub, map_add]
    have h1 : (e (idx m_fwd)).symmL ℝ (f x) Aφ_x = A x vx + φ x vx :=
      (e (idx m_fwd)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub m_fwd hfx) _
    have h2 : (e (idx k)).symmL ℝ x (v + σhat_x) = vx + σ.val x vx := by
      rw [map_add, (e (idx k)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub k hx)]
    simp only [W_x, φhat_x, σhat_f_x, ψhat_x, h1, h2]
  have hWx'_eq : (e (idx m_fwd)).continuousLinearMapAt ℝ (f x')
      (φ x' vx' + σ.val (f x') (A x' vx' + φ x' vx') - ψ x' (vx' + σ.val x' vx')) = W_x' := by
    rw [map_sub, map_add]
    have h1 : (e (idx m_fwd)).symmL ℝ (f x') Aφ_x' = A x' vx' + φ x' vx' :=
      (e (idx m_fwd)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub m_fwd hfx') _
    have h2 : (e (idx k)).symmL ℝ x' (v + σhat_x') = vx' + σ.val x' vx' := by
      rw [map_add, (e (idx k)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub k hx')]
    simp only [W_x', φhat_x', σhat_f_x', ψhat_x', h1, h2]
  rw [hunstab_eq x hx hfx, hunstab_eq x' hx' hfx']
  change nrmW k (Au_inv_hat x ((e (idx m_fwd)).continuousLinearMapAt ℝ (f x)
      (φ x vx + σ.val (f x) (A x vx + φ x vx) - ψ x (vx + σ.val x vx))) -
    Au_inv_hat x' ((e (idx m_fwd)).continuousLinearMapAt ℝ (f x')
      (φ x' vx' + σ.val (f x') (A x' vx' + φ x' vx') - ψ x' (vx' + σ.val x' vx')))) ≤ _
  rw [hWx_eq, hWx'_eq, show Au_inv_hat x W_x - Au_inv_hat x' W_x' =
      (Au_inv_hat x - Au_inv_hat x') W_x + Au_inv_hat x' (W_x - W_x') by
    simp only [sub_apply, map_sub]; abel]
  let w_raw_x : E (f x) := φ x vx + σ.val (f x) (A x vx + φ x vx) - ψ x (vx + σ.val x vx)
  have hsymm_Wx : (e (idx m_fwd)).symmL ℝ (f x) W_x = w_raw_x := by
    rw [← hWx_eq, (e (idx m_fwd)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub m_fwd hfx)]
  have hE0 : nrmW k ((Au_inv_hat x - Au_inv_hat x') W_x) ≤
      C_E0 * dist x x' ^ alphatilde * nrmW k v ^ α := by
    have hw_raw_bd : nrm (f x) w_raw_x ≤ B_φ + R_norm + B_ψ :=
      (hnrm.sub_le (f x) _ _).trans (add_le_add ((hnrm.add_le (f x) _ _).trans
        (add_le_add (hφ.apply_le_bound x vx) (hσ_bd (f x) _))) (hψ.apply_le_bound x _))
    have haB : nrmW k ((Au_inv_hat x - Au_inv_hat x') W_x) ≤ B_E0 := by
      have h1 : nrmW k (Au_inv_hat x W_x) ≤ (1 + ε) * τ * (B_φ + R_norm + B_ψ) := by
        let q := w_raw_x - P (f x) w_raw_x
        have hPP : P (f x) (P (f x) w_raw_x) = P (f x) w_raw_x :=
          DFunLike.congr_fun (hP_idem (f x)).eq w_raw_x
        have hker : q ∈ LinearMap.ker (P (f x) : E (f x) →ₗ[ℝ] E (f x)) := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
        have heq : Au_inv_hat x W_x =
            (e (idx k)).continuousLinearMapAt ℝ x ((A x).symm q) := by
          simp only [Au_inv_hat, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, hsymm_Wx]; rfl
        rw [heq]
        calc nrmW k ((e (idx k)).continuousLinearMapAt ℝ x ((A x).symm q))
            ≤ (1 + ε) * nrm x ((A x).symm q) := nrmW_clm_le (hW_sub k hx) (hratio k x hx) _
          _ ≤ (1 + ε) * (τ * nrm (f x) q) :=
              mul_le_mul_of_nonneg_left (adaptedNorm_symm_le hadapt hker) h1p.le
          _ ≤ (1 + ε) * (τ * nrm (f x) w_raw_x) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hmax.sub_proj_le (f x) w_raw_x) hτ0.le) h1p.le
          _ ≤ (1 + ε) * (τ * (B_φ + R_norm + B_ψ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_raw_bd hτ0.le) h1p.le
          _ = (1 + ε) * τ * (B_φ + R_norm + B_ψ) := by ring
      have h2 : nrmW k (Au_inv_hat x' W_x) ≤ C * τ * (1 + ε) * (B_φ + R_norm + B_ψ) := by
        have hm1 : nrmW m_fwd W_x ≤ (1 + ε) * nrm (f x) w_raw_x := by
          rw [← hWx_eq]; exact nrmW_clm_le (hW_sub m_fwd hfx) (hratio m_fwd (f x) hfx) _
        calc nrmW k (Au_inv_hat x' W_x) ≤ C * τ * nrmW m_fwd W_x := hAu_bd x' hx' hfx' W_x
          _ ≤ C * τ * ((1 + ε) * (B_φ + R_norm + B_ψ)) :=
              mul_le_mul_of_nonneg_left
                (hm1.trans (mul_le_mul_of_nonneg_left hw_raw_bd h1p.le)) (by positivity)
          _ = C * τ * (1 + ε) * (B_φ + R_norm + B_ψ) := by ring
      rw [sub_apply]
      exact (hnrmW.sub_le k _ _).trans ((add_le_add h1 h2).trans_eq rfl)
    have halin : nrmW k ((Au_inv_hat x - Au_inv_hat x') W_x) ≤
        C_lin_E0 * dist x x' ^ γ * (C_W_k1 * nrmW k v + C_W_k2 * nrmW k v ^ α) := by
      have hAu_diff := invStep_at_f_chart_diff hLf.le hfLip hCall.le hCinv hCQ hSymm hCLM
        hInvBd hQBd hInv_hold hQ_hold hW_sub hx hx' hfx hfx'
      have hnv_x : nrm x vx ≤ (1 - ε)⁻¹ * nrmW k v := (le_inv_mul_iff₀ h1m).mpr (hratio k x hx v).1
      have hφ_vx : nrm (f x) (φ x vx) ≤ δ * (1 - ε)⁻¹ * nrmW k v := by
        have h1 := hφ.lipschitz x vx 0
        rw [hφ0 x, sub_zero, sub_zero] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left hnv_x hδ0).trans_eq (by ring))
      have hAφ_vx : nrm (f x) (A x vx + φ x vx) ≤ (L + δ) * (1 - ε)⁻¹ * nrmW k v := by
        have h1 : nrm (f x) (A x vx + φ x vx) ≤ L * nrm x vx + δ * nrm x vx :=
          (hnrm.add_le (f x) _ _).trans (add_le_add (hbd x vx).2 (by
            have hl := hφ.lipschitz x vx 0; rwa [hφ0 x, sub_zero, sub_zero] at hl))
        exact h1.trans (by
          rw [show L * nrm x vx + δ * nrm x vx = (L + δ) * nrm x vx by ring]
          exact (mul_le_mul_of_nonneg_left hnv_x hLδ_pos.le).trans_eq (by ring))
      have hσ_fx : nrm (f x) (σ.val (f x) (A x vx + φ x vx)) ≤
          M * (L + δ) ^ α * (1 - ε)⁻¹ ^ α * nrmW k v ^ α := by
        have h1 := (isFiberHolder_iff.mp hσ_hold).2.2 (f x) (A x vx + φ x vx) 0
        rw [hσ0 (f x), sub_zero, sub_zero] at h1
        have h2 : nrm (f x) (A x vx + φ x vx) ^ α ≤ ((L + δ) * (1 - ε)⁻¹ * nrmW k v) ^ α :=
          Real.rpow_le_rpow (hnrm.nonneg _ _) hAφ_vx hα0.le
        rw [Real.mul_rpow (by positivity) hnv0, Real.mul_rpow hLδ_pos.le (inv_nonneg.mpr h1m.le)]
          at h2
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hM).trans_eq (by ring))
      have hσ_x_nrm : nrm x (σ.val x vx) ≤ M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α :=
        nrm_sigma_symmL_le hnrm h1m hσ0 hσ_hold (hratio k x hx) v
      have hψ_vx : nrm (f x) (ψ x (vx + σ.val x vx)) ≤
          δ * ((1 - ε)⁻¹ * nrmW k v + M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α) := by
        have h1 := hψ.lipschitz x (vx + σ.val x vx) 0
        rw [hψ0 x, sub_zero, sub_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          ((hnrm.add_le x _ _).trans (add_le_add hnv_x hσ_x_nrm)) hδ0)
      have hWx_norm : ‖W_x‖ ≤ C_W_k1 * nrmW k v + C_W_k2 * nrmW k v ^ α := by
        have hclm_w : ‖W_x‖ ≤ (C_all / r₁) * nrm (f x) w_raw_x := by
          rw [← hWx_eq]
          calc ‖(e (idx m_fwd)).continuousLinearMapAt ℝ (f x) w_raw_x‖
              ≤ C_all * ‖w_raw_x‖ := hCLM (idx m_fwd) (f x) (hW_sub m_fwd hfx) w_raw_x
            _ ≤ C_all * (r₁⁻¹ * nrm (f x) w_raw_x) :=
                mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hr₁).mpr (heqv_bd (f x) w_raw_x))
                  hCall.le
            _ = (C_all / r₁) * nrm (f x) w_raw_x := by ring
        have hraw_le : nrm (f x) w_raw_x ≤
            (2 * δ * (1 - ε)⁻¹) * nrmW k v +
              (M * ((L + δ) ^ α + δ) * (1 - ε)⁻¹ ^ α) * nrmW k v ^ α := by
          have htri := (hnrm.sub_le (f x) _ _).trans
            (add_le_add ((hnrm.add_le (f x) _ _).trans (add_le_add hφ_vx hσ_fx)) hψ_vx)
          linarith
        calc ‖W_x‖ ≤ (C_all / r₁) * nrm (f x) w_raw_x := hclm_w
          _ ≤ (C_all / r₁) * ((2 * δ * (1 - ε)⁻¹) * nrmW k v +
                (M * ((L + δ) ^ α + δ) * (1 - ε)⁻¹ ^ α) * nrmW k v ^ α) :=
              mul_le_mul_of_nonneg_left hraw_le (div_nonneg hCall.le hr₁.le)
          _ = C_W_k1 * nrmW k v + C_W_k2 * nrmW k v ^ α := by dsimp only [C_W_k1, C_W_k2]; ring
      calc nrmW k ((Au_inv_hat x - Au_inv_hat x') W_x)
          ≤ c₂ * ‖(Au_inv_hat x - Au_inv_hat x') W_x‖ := (hW_eqv k _).2
        _ ≤ c₂ * (‖Au_inv_hat x - Au_inv_hat x'‖ * ‖W_x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hc₂.le
        _ ≤ c₂ * ((C_Au_diff * dist x x' ^ γ) * (C_W_k1 * nrmW k v + C_W_k2 * nrmW k v ^ α)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hAu_diff hWx_norm (norm_nonneg _) (by positivity)) hc₂.le
        _ = C_lin_E0 * dist x x' ^ γ * (C_W_k1 * nrmW k v + C_W_k2 * nrmW k v ^ α) := by
            dsimp only [C_lin_E0]; ring
    exact interp_baseHolder_of_bound_and_lin_holder (hnrmW.nonneg k _) (by positivity)
      (by positivity) dist_nonneg hd1 (by positivity) (by positivity) hnv0 hα0 hα1
      halphatilde0 halphatilde haB halin
  have hE1 : nrmW k (Au_inv_hat x' (φhat_x - φhat_x')) ≤
      C_E1 * dist x x' ^ alphatilde * nrmW k v ^ α := by
    have hφ_bd : ∀ (y : X) (hy : y ∈ W k) (hfy : f y ∈ W m_fwd),
        nrmW m_fwd ((e (idx m_fwd)).continuousLinearMapAt ℝ (f y)
          (φ y ((e (idx k)).symmL ℝ y v))) ≤ (1 + ε) * B_φ := fun y _ hfy ↦
      (nrmW_clm_le (hW_sub m_fwd hfy) (hratio m_fwd (f y) hfy) _).trans
        (mul_le_mul_of_nonneg_left (hφ.apply_le_bound y _) h1p.le)
    have haB : nrmW m_fwd (φhat_x - φhat_x') ≤ 2 * (1 + ε) * B_φ := by
      linarith [hnrmW.sub_le m_fwd φhat_x φhat_x', hφ_bd x hx hfx, hφ_bd x' hx' hfx']
    have halin : nrmW m_fwd (φhat_x - φhat_x') ≤
        C_lin_φ * dist x x' ^ β * (1 * nrmW k v + 0 * nrmW k v ^ α) := by
      have hh := hφ_hold (idx k) (idx m_fwd) x x' v
        (hW_sub k hx) (hW_sub k hx') (hW_sub m_fwd hfx) (hW_sub m_fwd hfx')
      calc nrmW m_fwd (φhat_x - φhat_x') ≤ c₂ * ‖φhat_x - φhat_x'‖ := (hW_eqv m_fwd _).2
        _ ≤ c₂ * (M_φ * dist x x' ^ β * ‖v‖) := mul_le_mul_of_nonneg_left hh hc₂.le
        _ ≤ c₂ * (M_φ * dist x x' ^ β * (c₁⁻¹ * nrmW k v)) := by gcongr
        _ = C_lin_φ * dist x x' ^ β * (1 * nrmW k v + 0 * nrmW k v ^ α) := by
            dsimp only [C_lin_φ]; ring
    have hinterp := interp_baseHolder_of_bound_and_lin_holder (hnrmW.nonneg m_fwd _)
      (by positivity) (by positivity) dist_nonneg hd1 one_pos.le le_rfl hnv0 hα0 hα1
      halphatilde0 (halphatilde.trans (mul_le_mul_of_nonneg_left hγβ hα0.le)) haB halin
    simp only [add_zero] at hinterp
    calc nrmW k (Au_inv_hat x' (φhat_x - φhat_x'))
        ≤ C * τ * nrmW m_fwd (φhat_x - φhat_x') := hAu_bd x' hx' hfx' _
      _ ≤ C * τ * (max (C_lin_φ * 1) ((2 * (1 + ε) * B_φ) ^ (1 - α) * (C_lin_φ * 1) ^ α) *
            dist x x' ^ alphatilde * nrmW k v ^ α) :=
          mul_le_mul_of_nonneg_left hinterp (by positivity)
      _ = C_E1 * dist x x' ^ alphatilde * nrmW k v ^ α := by dsimp only [C_E1]; ring
  have hE2a : nrmW k (Au_inv_hat x' (σhat_f_x - σhat'_f)) ≤
      (C * τ * (C ^ α * (L + δ) ^ α * max 1 (Lf ^ alphatilde))) *
        Mtilde * dist x x' ^ alphatilde * nrmW k v ^ α := by
    have hAx_nrmW : nrmW m_fwd Aφ_x ≤ C * (L + δ) * nrmW k v := by
      have h1 : nrmW m_fwd Aφ_x ≤ (1 + ε) * nrm (f x) (A x vx + φ x vx) :=
        nrmW_clm_le (hW_sub m_fwd hfx) (hratio m_fwd (f x) hfx) _
      have h2 : nrm (f x) (A x vx + φ x vx) ≤ (L + δ) * nrm x vx := by
        have hl := hφ.lipschitz x vx 0; rw [hφ0 x, sub_zero, sub_zero] at hl
        have ha := (hnrm.add_le (f x) (A x vx) (φ x vx)).trans (add_le_add (hbd x vx).2 hl)
        linarith
      have h3 : nrm x vx ≤ (1 - ε)⁻¹ * nrmW k v := (le_inv_mul_iff₀ h1m).mpr (hratio k x hx v).1
      calc nrmW m_fwd Aφ_x ≤ (1 + ε) * ((L + δ) * ((1 - ε)⁻¹ * nrmW k v)) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left h3 hLδ_pos.le)) h1p.le)
        _ = C * (L + δ) * nrmW k v := by dsimp only [C]; ring
    have hAx_nn : 0 ≤ nrmW m_fwd Aφ_x :=
      (mul_nonneg h1m.le (hnrm.nonneg (f x) _)).trans (hratio m_fwd (f x) hfx _).1
    have hAx_rpow : nrmW m_fwd Aφ_x ^ α ≤ C ^ α * (L + δ) ^ α * nrmW k v ^ α := by
      calc nrmW m_fwd Aφ_x ^ α ≤ (C * (L + δ) * nrmW k v) ^ α :=
            Real.rpow_le_rpow hAx_nn hAx_nrmW hα0.le
        _ = (C * (L + δ)) ^ α * nrmW k v ^ α := Real.mul_rpow (by positivity) hnv0
        _ = C ^ α * (L + δ) ^ α * nrmW k v ^ α := by rw [Real.mul_rpow hC.le hLδ_pos.le]
    have hbase := hσ_base m_fwd (f x) (f x') Aφ_x hfx hfx'
    calc nrmW k (Au_inv_hat x' (σhat_f_x - σhat'_f))
        ≤ C * τ * nrmW m_fwd (σhat_f_x - σhat'_f) := hAu_bd x' hx' hfx' _
      _ ≤ C * τ * (Mtilde * dist (f x) (f x') ^ alphatilde * nrmW m_fwd Aφ_x ^ α) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ ≤ C * τ * (Mtilde * (max 1 (Lf ^ alphatilde) * dist x x' ^ alphatilde) *
            (C ^ α * (L + δ) ^ α * nrmW k v ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hdist_fwd_at hMtilde) hAx_rpow
            (Real.rpow_nonneg hAx_nn α) (by positivity)) (by positivity)
      _ = (C * τ * (C ^ α * (L + δ) ^ α * max 1 (Lf ^ alphatilde))) *
            Mtilde * dist x x' ^ alphatilde * nrmW k v ^ α := by ring
  have hE2b : nrmW k (Au_inv_hat x' (σhat'_f - σhat_f_x')) ≤
      C_E2b * dist x x' ^ alphatilde * nrmW k v ^ α := by
    have hsub_eq : σhat'_f - σhat_f_x' = (e (idx m_fwd)).continuousLinearMapAt ℝ (f x')
        (σ.val (f x') ((e (idx m_fwd)).symmL ℝ (f x') Aφ_x) -
          σ.val (f x') ((e (idx m_fwd)).symmL ℝ (f x') Aφ_x')) := (map_sub _ _ _).symm
    have hfib := (isFiberHolder_iff.mp hσ_hold).2.2 (f x')
      ((e (idx m_fwd)).symmL ℝ (f x') Aφ_x) ((e (idx m_fwd)).symmL ℝ (f x') Aφ_x')
    rw [← map_sub] at hfib
    have hnrm_a : nrm (f x') ((e (idx m_fwd)).symmL ℝ (f x') (Aφ_x - Aφ_x')) ≤
        (1 - ε)⁻¹ * nrmW m_fwd (Aφ_x - Aφ_x') :=
      (le_inv_mul_iff₀ h1m).mpr (hratio m_fwd (f x') hfx' _).1
    have hnw_diff : 0 ≤ nrmW m_fwd (Aφ_x - Aφ_x') :=
      (mul_nonneg h1m.le (hnrm.nonneg (f x') _)).trans (hratio m_fwd (f x') hfx' _).1
    have hAφ_diff : nrmW m_fwd (Aφ_x - Aφ_x') ≤ c₂ * (M_A + M_φ) * c₁⁻¹ * dist x x' ^ β *
        nrmW k v := by
      have hsplit_Aφ : Aφ_x - Aφ_x' =
          ((e (idx m_fwd)).continuousLinearMapAt ℝ (f x) (A x vx) -
            (e (idx m_fwd)).continuousLinearMapAt ℝ (f x') (A x' vx')) +
          ((e (idx m_fwd)).continuousLinearMapAt ℝ (f x) (φ x vx) -
            (e (idx m_fwd)).continuousLinearMapAt ℝ (f x') (φ x' vx')) := by
        simp only [Aφ_x, Aφ_x', map_add]; abel
      have hA_d : ‖(e (idx m_fwd)).continuousLinearMapAt ℝ (f x) (A x vx) -
          (e (idx m_fwd)).continuousLinearMapAt ℝ (f x') (A x' vx')‖ ≤
          M_A * dist x x' ^ β * ‖v‖ := by
        have h1 := hA_hold (idx k) (idx m_fwd) x x'
          (hW_sub k hx) (hW_sub k hx') (hW_sub m_fwd hfx) (hW_sub m_fwd hfx')
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          FunLike.coe_sub, Pi.sub_apply] using
          (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
      have hφ_d : ‖(e (idx m_fwd)).continuousLinearMapAt ℝ (f x) (φ x vx) -
          (e (idx m_fwd)).continuousLinearMapAt ℝ (f x') (φ x' vx')‖ ≤ M_φ * dist x x' ^ β * ‖v‖ :=
        hφ_hold (idx k) (idx m_fwd) x x' v
          (hW_sub k hx) (hW_sub k hx') (hW_sub m_fwd hfx) (hW_sub m_fwd hfx')
      calc nrmW m_fwd (Aφ_x - Aφ_x') ≤ c₂ * ‖Aφ_x - Aφ_x'‖ := (hW_eqv m_fwd _).2
        _ ≤ c₂ * (M_A * dist x x' ^ β * ‖v‖ + M_φ * dist x x' ^ β * ‖v‖) := by
            rw [hsplit_Aφ]
            exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA_d hφ_d)) hc₂.le
        _ ≤ c₂ * ((M_A + M_φ) * dist x x' ^ β * (c₁⁻¹ * nrmW k v)) := by
            have hle : M_A * dist x x' ^ β * ‖v‖ + M_φ * dist x x' ^ β * ‖v‖ =
                (M_A + M_φ) * dist x x' ^ β * ‖v‖ := by ring
            rw [hle]; gcongr
        _ = c₂ * (M_A + M_φ) * c₁⁻¹ * dist x x' ^ β * nrmW k v := by ring
    have hrpow_a : nrmW m_fwd (Aφ_x - Aφ_x') ^ α ≤
        (c₂ * (M_A + M_φ) * c₁⁻¹) ^ α * dist x x' ^ (α * β) * nrmW k v ^ α := by
      calc nrmW m_fwd (Aφ_x - Aφ_x') ^ α
          ≤ (c₂ * (M_A + M_φ) * c₁⁻¹ * dist x x' ^ β * nrmW k v) ^ α :=
            Real.rpow_le_rpow hnw_diff hAφ_diff hα0.le
        _ = (c₂ * (M_A + M_φ) * c₁⁻¹ * dist x x' ^ β) ^ α * nrmW k v ^ α :=
            Real.mul_rpow (by positivity) hnv0
        _ = (c₂ * (M_A + M_φ) * c₁⁻¹) ^ α * (dist x x' ^ β) ^ α * nrmW k v ^ α := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg dist_nonneg _)]
        _ = (c₂ * (M_A + M_φ) * c₁⁻¹) ^ α * dist x x' ^ (α * β) * nrmW k v ^ α := by
            rw [← Real.rpow_mul dist_nonneg, mul_comm β α]
    have hdab := hdist_rpow halphatilde0 (halphatilde.trans (mul_le_mul_of_nonneg_left hγβ hα0.le))
    have hdiff_le : nrmW m_fwd (σhat'_f - σhat_f_x') ≤
        (1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * (M_A + M_φ) * c₁⁻¹) ^ α *
          dist x x' ^ (α * β) * nrmW k v ^ α := by
      calc nrmW m_fwd (σhat'_f - σhat_f_x')
          ≤ (1 + ε) * nrm (f x') (σ.val (f x') ((e (idx m_fwd)).symmL ℝ (f x') Aφ_x) -
              σ.val (f x') ((e (idx m_fwd)).symmL ℝ (f x') Aφ_x')) := by
            rw [hsub_eq]; exact nrmW_clm_le (hW_sub m_fwd hfx') (hratio m_fwd (f x') hfx') _
        _ ≤ (1 + ε) * (M * nrm (f x') ((e (idx m_fwd)).symmL ℝ (f x') (Aφ_x - Aφ_x')) ^ α) :=
            mul_le_mul_of_nonneg_left hfib h1p.le
        _ ≤ (1 + ε) * (M * ((1 - ε)⁻¹ * nrmW m_fwd (Aφ_x - Aφ_x')) ^ α) := by
            gcongr; exact hnrm.nonneg _ _
        _ = (1 + ε) * M * (1 - ε)⁻¹ ^ α * nrmW m_fwd (Aφ_x - Aφ_x') ^ α := by
            rw [Real.mul_rpow (inv_nonneg.mpr h1m.le) hnw_diff]; ring
        _ ≤ (1 + ε) * M * (1 - ε)⁻¹ ^ α *
              ((c₂ * (M_A + M_φ) * c₁⁻¹) ^ α * dist x x' ^ (α * β) * nrmW k v ^ α) := by gcongr
        _ = (1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * (M_A + M_φ) * c₁⁻¹) ^ α *
              dist x x' ^ (α * β) * nrmW k v ^ α := by ring
    calc nrmW k (Au_inv_hat x' (σhat'_f - σhat_f_x'))
        ≤ C * τ * nrmW m_fwd (σhat'_f - σhat_f_x') := hAu_bd x' hx' hfx' _
      _ ≤ C * τ * ((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * (M_A + M_φ) * c₁⁻¹) ^ α *
            dist x x' ^ (α * β) * nrmW k v ^ α) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ ≤ C * τ * ((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * (M_A + M_φ) * c₁⁻¹) ^ α *
            dist x x' ^ alphatilde * nrmW k v ^ α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdab (by positivity)) (Real.rpow_nonneg hnv0 α))
            (by positivity)
      _ = C_E2b * dist x x' ^ alphatilde * nrmW k v ^ α := by dsimp only [C_E2b]; ring
  have hE3a : nrmW k (Au_inv_hat x' (ψhat_x - ψhat_mid)) ≤
      C_E3a * dist x x' ^ alphatilde * nrmW k v ^ α := by
    have hψ_bd : ∀ (y : X) (hy : y ∈ W k) (hfy : f y ∈ W m_fwd) (w : F),
        nrmW m_fwd ((e (idx m_fwd)).continuousLinearMapAt ℝ (f y)
          (ψ y ((e (idx k)).symmL ℝ y w))) ≤ (1 + ε) * B_ψ := fun y _ hfy w ↦
      (nrmW_clm_le (hW_sub m_fwd hfy) (hratio m_fwd (f y) hfy) _).trans
        (mul_le_mul_of_nonneg_left (hψ.apply_le_bound y _) h1p.le)
    have haB : nrmW m_fwd (ψhat_x - ψhat_mid) ≤ 2 * (1 + ε) * B_ψ := by
      linarith [hnrmW.sub_le m_fwd ψhat_x ψhat_mid,
        hψ_bd x hx hfx (v + σhat_x), hψ_bd x' hx' hfx' (v + σhat_x)]
    have hσ_norm : ‖σhat_x‖ ≤ C_σ_k * nrmW k v ^ α := by
      calc ‖σhat_x‖ ≤ C_all * ‖σ.val x vx‖ := hCLM (idx k) x (hW_sub k hx) _
        _ ≤ C_all * (r₁⁻¹ * nrm x (σ.val x vx)) :=
            mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hr₁).mpr (heqv_bd x _)) hCall.le
        _ ≤ C_all * (r₁⁻¹ * (M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (nrm_sigma_symmL_le hnrm h1m hσ0 hσ_hold (hratio k x hx) v)
              (inv_nonneg.mpr hr₁.le)) hCall.le
        _ = C_σ_k * nrmW k v ^ α := by dsimp only [C_σ_k]; ring
    have halin : nrmW m_fwd (ψhat_x - ψhat_mid) ≤
        C_lin_ψ * dist x x' ^ β * (c₁⁻¹ * nrmW k v + C_σ_k * nrmW k v ^ α) := by
      have hh := hψ_hold (idx k) (idx m_fwd) x x' (v + σhat_x)
        (hW_sub k hx) (hW_sub k hx') (hW_sub m_fwd hfx) (hW_sub m_fwd hfx')
      calc nrmW m_fwd (ψhat_x - ψhat_mid) ≤ c₂ * ‖ψhat_x - ψhat_mid‖ := (hW_eqv m_fwd _).2
        _ ≤ c₂ * (M_ψ * dist x x' ^ β * ‖v + σhat_x‖) := mul_le_mul_of_nonneg_left hh hc₂.le
        _ ≤ c₂ * (M_ψ * dist x x' ^ β * (‖v‖ + ‖σhat_x‖)) := by gcongr; exact norm_add_le _ _
        _ ≤ c₂ * (M_ψ * dist x x' ^ β * (c₁⁻¹ * nrmW k v + C_σ_k * nrmW k v ^ α)) := by gcongr
        _ = C_lin_ψ * dist x x' ^ β * (c₁⁻¹ * nrmW k v + C_σ_k * nrmW k v ^ α) := by
            dsimp only [C_lin_ψ]; ring
    have hinterp := interp_baseHolder_of_bound_and_lin_holder (hnrmW.nonneg m_fwd _)
      (by positivity) (by positivity) dist_nonneg hd1 (by positivity) (by positivity) hnv0
      hα0 hα1 halphatilde0 (halphatilde.trans (mul_le_mul_of_nonneg_left hγβ hα0.le)) haB halin
    calc nrmW k (Au_inv_hat x' (ψhat_x - ψhat_mid))
        ≤ C * τ * nrmW m_fwd (ψhat_x - ψhat_mid) := hAu_bd x' hx' hfx' _
      _ ≤ C * τ * (max (C_lin_ψ * (c₁⁻¹ + C_σ_k))
            ((2 * (1 + ε) * B_ψ) ^ (1 - α) * (C_lin_ψ * (c₁⁻¹ + C_σ_k)) ^ α) *
            dist x x' ^ alphatilde * nrmW k v ^ α) :=
          mul_le_mul_of_nonneg_left hinterp (by positivity)
      _ = C_E3a * dist x x' ^ alphatilde * nrmW k v ^ α := by dsimp only [C_E3a]; ring
  have hE3b : nrmW k (Au_inv_hat x' (ψhat_mid - ψhat_x')) ≤
      C * τ * δ * Mtilde * dist x x' ^ alphatilde * nrmW k v ^ α := by
    let q : E (f x') := (e (idx m_fwd)).symmL ℝ (f x') (ψhat_mid - ψhat_x')
    have hq_eq : q = ψ x' ((e (idx k)).symmL ℝ x' (v + σhat_x)) -
        ψ x' ((e (idx k)).symmL ℝ x' (v + σhat_x')) := by
      dsimp only [q, ψhat_mid, ψhat_x']
      rw [map_sub, (e (idx m_fwd)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub m_fwd hfx'),
        (e (idx m_fwd)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub m_fwd hfx')]
    have hPP : P (f x') (P (f x') q) = P (f x') q := DFunLike.congr_fun (hP_idem (f x')).eq q
    have hker : q - P (f x') q ∈ LinearMap.ker (P (f x') : E (f x') →ₗ[ℝ] E (f x')) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
    have h1 : nrmW k (Au_inv_hat x' (ψhat_mid - ψhat_x')) ≤
        (1 + ε) * nrm x' ((A x').symm (q - P (f x') q)) := by
      simpa only [Au_inv_hat, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply] using
        nrmW_clm_le (hW_sub k hx') (hratio k x' hx') ((A x').symm (q - P (f x') q))
    have h2 : nrm x' ((A x').symm (q - P (f x') q)) ≤ τ * nrm (f x') q :=
      (adaptedNorm_symm_le hadapt hker).trans
        (mul_le_mul_of_nonneg_left (hmax.sub_proj_le (f x') q) hτ0.le)
    have h3 : nrm (f x') q ≤ δ * ((1 - ε)⁻¹ * nrmW k (σhat_x - σhat_x')) := by
      rw [hq_eq]
      refine (hψ.lipschitz x' _ _).trans (mul_le_mul_of_nonneg_left ?_ hδ0)
      rw [← map_sub, show (v + σhat_x) - (v + σhat_x') = σhat_x - σhat_x' by abel]
      exact (le_inv_mul_iff₀ h1m).mpr (hratio k x' hx' _).1
    have h4 : nrmW k (σhat_x - σhat_x') ≤ Mtilde * dist x x' ^ alphatilde * nrmW k v ^ α :=
      hσ_base k x x' v hx hx'
    calc nrmW k (Au_inv_hat x' (ψhat_mid - ψhat_x'))
        ≤ (1 + ε) * (τ * (δ * ((1 - ε)⁻¹ * (Mtilde * dist x x' ^ alphatilde * nrmW k v ^ α)))) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
            (h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4
              (inv_nonneg.mpr h1m.le)) hδ0)) hτ0.le)) h1p.le)
      _ = C * τ * δ * Mtilde * dist x x' ^ alphatilde * nrmW k v ^ α := by dsimp only [C]; ring
  have hW_split : Au_inv_hat x' (W_x - W_x') =
      Au_inv_hat x' (φhat_x - φhat_x') + Au_inv_hat x' (σhat_f_x - σhat'_f) +
      Au_inv_hat x' (σhat'_f - σhat_f_x') -
      (Au_inv_hat x' (ψhat_x - ψhat_mid) + Au_inv_hat x' (ψhat_mid - ψhat_x')) := by
    rw [show W_x - W_x' = (φhat_x - φhat_x') + (σhat_f_x - σhat'_f) + (σhat'_f - σhat_f_x') -
        ((ψhat_x - ψhat_mid) + (ψhat_mid - ψhat_x')) by dsimp only [W_x, W_x']; abel]
    simp only [map_sub, map_add]
  have h_inner : nrmW k (Au_inv_hat x' (W_x - W_x')) ≤
      (C * τ * (C ^ α * (L + δ) ^ α * max 1 (Lf ^ alphatilde) + δ) * Mtilde +
        C_E1 + C_E2b + C_E3a) * dist x x' ^ alphatilde * nrmW k v ^ α := by
    rw [hW_split]
    exact (hnrmW.sub_le k _ _).trans ((add_le_add
      ((hnrmW.add_le k _ _).trans (add_le_add
        ((hnrmW.add_le k _ _).trans (add_le_add hE1 hE2a)) hE2b))
      ((hnrmW.add_le k _ _).trans (add_le_add hE3a hE3b))).trans_eq (by ring))
  exact (hnrmW.add_le k _ _).trans ((add_le_add hE0 h_inner).trans_eq (by dsimp only [C_U]; ring))

end ContractionInvariance

end Papers.arxiv_2607_26603
