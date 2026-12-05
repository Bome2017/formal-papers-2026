module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_26603.BaseHolderCover

import Papers.arxiv_2607_26603.BaseHolderUnstable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Basewise Hölder Contraction Invariance of the Pushforward Operator

This module proves that the closed basewise-Hölder section subset `BaseHolderSectionSet` (from
`BaseHolderCover.lean`) is invariant under `pushforwardOp` for both `(φ, ψ)` and `(ψ, φ)` on a
common shrunk local chart-norm cover (`Remark 1`), and deduces that both Banach fixed points `h` and
`htilde` satisfy the Remark 1 basewise Hölder estimate from Section 3 of `arXiv:2607.26603`
(inside `namespace Papers.arxiv_2607_26603`):

- `mapsTo_pushforwardOp_baseHolder`: constructs a shrunk Remark 1 cover `(κ, idx, c, W, nrmW)` with
  Lebesgue radius `r₀`, ratio tolerance `ε ∈ (0, 1/2)`, splitting exponent `γ`, base Hölder
  exponent `0 < alphatilde ≤ α * γ`, and threshold `Mtilde₀` such that `pushforwardOp` preserves
  `BaseHolderSectionSet` for every `Mtilde ≥ Mtilde₀` simultaneously for `(φ, ψ)` and `(ψ, φ)`.
- `exists_baseHolder_pushforwardFixedPoint_remark1`: proves that both fixed points
  `pushforwardFixedPoint ... hφ hψ` (`h`) and `pushforwardFixedPoint ... hψ hφ` (`htilde`) belong
  to `BaseHolderSectionSet` and satisfy the local `(Mtilde, alphatilde, α)` chart-norm Hölder
  bound on every shrunk neighborhood `W k`.

## Source correspondence

- Section 3, Lemma 3.2 (`lm-Holder-along.base`, `arXiv:2607.26603`, lines 640–886):
  `mapsTo_pushforwardOp_baseHolder` and `exists_baseHolder_pushforwardFixedPoint_remark1`.

## Formalization Notes

- As documented in `README.md#formalization-notes` and `ErrataBase.lean`, the basewise Hölder
  estimates require `f` to be bi-Lipschitz and `φ_x(0) = 0`, `ψ_x(0) = 0`; moreover, we use a
  radius-shrunk Remark 1 cover so that the stable/unstable projections at `x ∈ W k` and `c k` are
  close enough to retain a strict `< 1` contraction constant in `nrmW k`, while avoiding smallness
  on `B_φ`, `B_ψ` via `min_bound_holder_interp`.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2607_26603

section ContractionInvariance

private lemma combine_stable_unstable_chart_diff
    {X F : Type*} {E : X → Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm : ∀ x : X, E x → ℝ} {τ ℓ δ ε γ alphatilde α M c₁ c₂ M_P η θ_s θ_u C_S C_U : ℝ}
    {φ ψ : ∀ x : X, E x → E (f x)} {ι κ : Type*}
    {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {idx : κ → ι} {c : κ → X} {W : κ → Set X} {nrmW : κ → F → ℝ}
    (hnrm : IsBundleNorm nrm) (hnrmW : IsBundleNorm (E := fun _ : κ ↦ F) nrmW)
    (hP_idem : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hmax : IsMaxSplittingNorm P nrm)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hW_eqv : ∀ (k : κ) (w : F), c₁ * ‖w‖ ≤ nrmW k w ∧ nrmW k w ≤ c₂ * ‖w‖)
    (hP_hold : IsBaseHolderAuto id P e M_P γ)
    (hQ_hold : IsBaseHolderAuto id (fun x ↦ ContinuousLinearMap.id ℝ (E x) - P x) e M_P γ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (_hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (halphatilde0 : 0 < alphatilde) (halphatilde : alphatilde ≤ α * γ)
    (hM : 0 ≤ M) (_hη : 0 < η)
    (hW_c : ∀ k : κ, c k ∈ W k) (hW_sub : ∀ k : κ, W k ⊆ (e (idx k)).baseSet)
    (hW_ball : ∀ k : κ, W k ⊆ Metric.ball (c k) η)
    (hratio : ∀ (k : κ) (y : X), y ∈ W k → ∀ w : F,
      (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ nrmW k w ∧
        nrmW k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w))
    (hratio_c : ∀ (k : κ) (w : F), nrmW k w = nrm (c k) ((e (idx k)).symmL ℝ (c k) w))
    (_hθs0 : 0 ≤ θ_s) (_hθu0 : 0 ≤ θ_u) (hθs1 : θ_s < 1) (hθu1 : θ_u < 1)
    (_hCS : 0 ≤ C_S) (_hCU : 0 ≤ C_U)
    (hη_small : (c₂ / c₁) * M_P * η ^ γ ≤ (1 - max θ_s θ_u) / 2)
    {Mtilde : ℝ} (hMtilde : 0 ≤ Mtilde) {σ : BoundedBundleSection F E nrm}
    (hTσ_zero : ∀ y : X, pushforwardVal P ψ hφ σ.val y 0 = 0)
    (hTσ_hold : IsFiberHolder E nrm M α (pushforwardVal P ψ hφ σ.val))
    {k : κ} {x x' : X} {v : F} (hx : x ∈ W k) (hx' : x' ∈ W k) (hd1 : dist x x' < 1)
    (hS_est : nrmW k ((e (idx k)).continuousLinearMapAt ℝ x
        (pushforwardStableVal P ψ hφ σ.val x ((e (idx k)).symmL ℝ x v)) -
      (e (idx k)).continuousLinearMapAt ℝ x'
        (pushforwardStableVal P ψ hφ σ.val x' ((e (idx k)).symmL ℝ x' v))) ≤
      (θ_s * Mtilde + C_S) * dist x x' ^ alphatilde * nrmW k v ^ α)
    (hU_est : nrmW k ((e (idx k)).continuousLinearMapAt ℝ x
        (pushforwardUnstableVal A P φ ψ σ.val x ((e (idx k)).symmL ℝ x v)) -
      (e (idx k)).continuousLinearMapAt ℝ x'
        (pushforwardUnstableVal A P φ ψ σ.val x' ((e (idx k)).symmL ℝ x' v))) ≤
      (θ_u * Mtilde + C_U) * dist x x' ^ alphatilde * nrmW k v ^ α) :
    let θ_max := max θ_s θ_u
    let C_cross := c₂ * M_P * c₁⁻¹ * (1 + ε) * M * (1 - ε)⁻¹ ^ α
    let C_small := max (C_S + ((1 - θ_max) / 2) * C_U + C_cross)
      (C_U + ((1 - θ_max) / 2) * C_S + C_cross)
    nrmW k ((e (idx k)).continuousLinearMapAt ℝ x
        (pushforwardVal P ψ hφ σ.val x ((e (idx k)).symmL ℝ x v)) -
      (e (idx k)).continuousLinearMapAt ℝ x'
        (pushforwardVal P ψ hφ σ.val x' ((e (idx k)).symmL ℝ x' v))) ≤
      (((1 + θ_max) / 2) * Mtilde + C_small) * dist x x' ^ alphatilde * nrmW k v ^ α := by
  rcases isBaseHolderAuto_iff.mp hP_hold with ⟨hMP, _, _, hP_bd⟩
  rcases isBaseHolderAuto_iff.mp hQ_hold with ⟨_, _, _, hQ_bd⟩
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have hθmax1 : max θ_s θ_u < 1 := max_lt hθs1 hθu1
  have h1mθ : 0 ≤ (1 - max θ_s θ_u) / 2 := by linarith
  intro θ_max C_cross C_small
  let vx : E x := (e (idx k)).symmL ℝ x v
  let vx' : E x' := (e (idx k)).symmL ℝ x' v
  let Shat_x := (e (idx k)).continuousLinearMapAt ℝ x (pushforwardStableVal P ψ hφ σ.val x vx)
  let Shat_x' := (e (idx k)).continuousLinearMapAt ℝ x' (pushforwardStableVal P ψ hφ σ.val x' vx')
  let Uhat_x :=
    (e (idx k)).continuousLinearMapAt ℝ x (pushforwardUnstableVal A P φ ψ σ.val x vx)
  let Uhat_x' :=
    (e (idx k)).continuousLinearMapAt ℝ x' (pushforwardUnstableVal A P φ ψ σ.val x' vx')
  let Tσ_hat_x := (e (idx k)).continuousLinearMapAt ℝ x (pushforwardVal P ψ hφ σ.val x vx)
  let Tσ_hat_x' := (e (idx k)).continuousLinearMapAt ℝ x' (pushforwardVal P ψ hφ σ.val x' vx')
  have hT_split : Tσ_hat_x - Tσ_hat_x' = (Shat_x - Shat_x') + (Uhat_x - Uhat_x') := by
    simp only [Tσ_hat_x, Tσ_hat_x', Shat_x, Shat_x', Uhat_x, Uhat_x', pushforwardVal_apply,
      map_add]
    abel
  let Phat : X → (F →L[ℝ] F) := fun y ↦
    ((e (idx k)).continuousLinearMapAt ℝ y).comp ((P y).comp ((e (idx k)).symmL ℝ y))
  let Qhat : X → (F →L[ℝ] F) := fun y ↦
    ((e (idx k)).continuousLinearMapAt ℝ y).comp
      ((ContinuousLinearMap.id ℝ (E y) - P y).comp ((e (idx k)).symmL ℝ y))
  have hck_base : c k ∈ (e (idx k)).baseSet := hW_sub k (hW_c k)
  have hnrmW_split : ∀ w : F,
      nrmW k w = max (nrmW k (Phat (c k) w)) (nrmW k (Qhat (c k) w)) := fun w ↦ by
    rw [hratio_c k w, hratio_c k (Phat (c k) w), hratio_c k (Qhat (c k) w)]
    have h1 : (e (idx k)).symmL ℝ (c k) (Phat (c k) w) = P (c k) ((e (idx k)).symmL ℝ (c k) w) := by
      simp only [Phat, ContinuousLinearMap.comp_apply]
      rw [(e (idx k)).symmL_continuousLinearMapAt (R := ℝ) hck_base]
    have h2 : (e (idx k)).symmL ℝ (c k) (Qhat (c k) w) =
        (e (idx k)).symmL ℝ (c k) w - P (c k) ((e (idx k)).symmL ℝ (c k) w) := by
      simp only [Qhat, ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
        ContinuousLinearMap.id_apply]
      rw [(e (idx k)).symmL_continuousLinearMapAt (R := ℝ) hck_base]
    rw [h1, h2]
    exact isMaxSplittingNorm_iff.mp hmax (c k) _
  have hPhat_le : ∀ w : F, nrmW k (Phat (c k) w) ≤ nrmW k w := fun w ↦ by
    rw [hnrmW_split w]; exact le_max_left _ _
  have hQhat_le : ∀ w : F, nrmW k (Qhat (c k) w) ≤ nrmW k w := fun w ↦ by
    rw [hnrmW_split w]; exact le_max_right _ _
  have hPhat_U : ∀ (y : X) (hy : y ∈ W k) (w : E y),
      Phat y ((e (idx k)).continuousLinearMapAt ℝ y
        (pushforwardUnstableVal A P φ ψ σ.val y w)) = 0 := fun y hy w ↦ by
    simp only [Phat, ContinuousLinearMap.comp_apply,
      (e (idx k)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub k hy)]
    have h_eq : pushforwardUnstableVal A P φ ψ σ.val y w =
        pushforwardVal P ψ hφ σ.val y w - P y (pushforwardVal P ψ hφ σ.val y w) :=
      (sub_proj_pushforwardVal hP_idem hcomm ψ hφ σ.val y w).symm
    have hPP : P y (P y (pushforwardVal P ψ hφ σ.val y w)) =
        P y (pushforwardVal P ψ hφ σ.val y w) :=
      DFunLike.congr_fun (hP_idem y).eq _
    rw [h_eq, map_sub, hPP, sub_self, map_zero]
  have hQhat_S : ∀ (y : X) (hy : y ∈ W k) (w : E y),
      Qhat y ((e (idx k)).continuousLinearMapAt ℝ y
        (pushforwardStableVal P ψ hφ σ.val y w)) = 0 := fun y hy w ↦ by
    simp only [Qhat, ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply,
      (e (idx k)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub k hy)]
    rw [← proj_pushforwardVal hP_idem hcomm ψ hφ σ.val y w]
    have hPP : P y (P y (pushforwardVal P ψ hφ σ.val y w)) =
        P y (pushforwardVal P ψ hφ σ.val y w) :=
      DFunLike.congr_fun (hP_idem y).eq _
    rw [hPP, sub_self, map_zero]
  have hTσ_x'_le : nrm x' (pushforwardVal P ψ hφ σ.val x' vx') ≤
      M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α :=
    nrm_sigma_symmL_le hnrm h1m hTσ_zero hTσ_hold (hratio k x' hx') v
  have hShat_x'_norm : ‖Shat_x'‖ ≤ c₁⁻¹ * (1 + ε) * M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α := by
    have h1 : nrmW k Shat_x' ≤ (1 + ε) * nrm x' (pushforwardVal P ψ hφ σ.val x' vx') := by
      refine (nrmW_clm_le (hW_sub k hx') (hratio k x' hx') _).trans ?_
      rw [← proj_pushforwardVal hP_idem hcomm ψ hφ σ.val x' vx']
      exact mul_le_mul_of_nonneg_left (hmax.proj_le x' _) h1p.le
    calc ‖Shat_x'‖ ≤ c₁⁻¹ * nrmW k Shat_x' := (le_inv_mul_iff₀ hc₁).mpr (hW_eqv k _).1
      _ ≤ c₁⁻¹ * ((1 + ε) * (M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hTσ_x'_le h1p.le))
            (inv_nonneg.mpr hc₁.le)
      _ = c₁⁻¹ * (1 + ε) * M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α := by ring
  have hUhat_x'_norm : ‖Uhat_x'‖ ≤ c₁⁻¹ * (1 + ε) * M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α := by
    have h1 : nrmW k Uhat_x' ≤ (1 + ε) * nrm x' (pushforwardVal P ψ hφ σ.val x' vx') := by
      refine (nrmW_clm_le (hW_sub k hx') (hratio k x' hx') _).trans ?_
      rw [← sub_proj_pushforwardVal hP_idem hcomm ψ hφ σ.val x' vx']
      exact mul_le_mul_of_nonneg_left (hmax.sub_proj_le x' _) h1p.le
    calc ‖Uhat_x'‖ ≤ c₁⁻¹ * nrmW k Uhat_x' := (le_inv_mul_iff₀ hc₁).mpr (hW_eqv k _).1
      _ ≤ c₁⁻¹ * ((1 + ε) * (M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hTσ_x'_le h1p.le))
            (inv_nonneg.mpr hc₁.le)
      _ = c₁⁻¹ * (1 + ε) * M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α := by ring
  have hdist_cx_gam : dist (c k) x ^ γ ≤ η ^ γ := by
    have hcx : dist (c k) x < η := by
      rw [dist_comm]; exact Metric.mem_ball.mp (hW_ball k hx)
    exact Real.rpow_le_rpow dist_nonneg hcx.le hγ0.le
  have hdist_gam_at : dist x x' ^ γ ≤ dist x x' ^ alphatilde :=
    dist_rpow_le_of_le_of_lt_one hd1 halphatilde0
      (halphatilde.trans (mul_le_of_le_one_left hγ0.le hα1.le))
  have hP_eta : nrmW k ((Phat (c k) - Phat x) (Uhat_x - Uhat_x')) ≤
      ((1 - θ_max) / 2) * nrmW k (Uhat_x - Uhat_x') := by
    have hPd := hP_bd (idx k) (idx k) (c k) x hck_base (hW_sub k hx) hck_base (hW_sub k hx)
    dsimp only [id_eq] at hPd
    calc nrmW k ((Phat (c k) - Phat x) (Uhat_x - Uhat_x'))
        ≤ c₂ * ‖(Phat (c k) - Phat x) (Uhat_x - Uhat_x')‖ := (hW_eqv k _).2
      _ ≤ c₂ * (‖Phat (c k) - Phat x‖ * ‖Uhat_x - Uhat_x'‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hc₂.le
      _ ≤ c₂ * ((M_P * dist (c k) x ^ γ) * (c₁⁻¹ * nrmW k (Uhat_x - Uhat_x'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hPd ((le_inv_mul_iff₀ hc₁).mpr (hW_eqv k _).1)
            (norm_nonneg _) (by positivity)) hc₂.le
      _ ≤ c₂ * ((M_P * η ^ γ) * (c₁⁻¹ * nrmW k (Uhat_x - Uhat_x'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdist_cx_gam hMP.le)
            (mul_nonneg (inv_nonneg.mpr hc₁.le) (hnrmW.nonneg k _))) hc₂.le
      _ = ((c₂ / c₁) * M_P * η ^ γ) * nrmW k (Uhat_x - Uhat_x') := by ring
      _ ≤ ((1 - θ_max) / 2) * nrmW k (Uhat_x - Uhat_x') :=
          mul_le_mul_of_nonneg_right hη_small (hnrmW.nonneg k _)
  have hQ_eta : nrmW k ((Qhat (c k) - Qhat x) (Shat_x - Shat_x')) ≤
      ((1 - θ_max) / 2) * nrmW k (Shat_x - Shat_x') := by
    have hQd := hQ_bd (idx k) (idx k) (c k) x hck_base (hW_sub k hx) hck_base (hW_sub k hx)
    dsimp only [id_eq] at hQd
    calc nrmW k ((Qhat (c k) - Qhat x) (Shat_x - Shat_x'))
        ≤ c₂ * ‖(Qhat (c k) - Qhat x) (Shat_x - Shat_x')‖ := (hW_eqv k _).2
      _ ≤ c₂ * (‖Qhat (c k) - Qhat x‖ * ‖Shat_x - Shat_x'‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hc₂.le
      _ ≤ c₂ * ((M_P * dist (c k) x ^ γ) * (c₁⁻¹ * nrmW k (Shat_x - Shat_x'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hQd ((le_inv_mul_iff₀ hc₁).mpr (hW_eqv k _).1)
            (norm_nonneg _) (by positivity)) hc₂.le
      _ ≤ c₂ * ((M_P * η ^ γ) * (c₁⁻¹ * nrmW k (Shat_x - Shat_x'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdist_cx_gam hMP.le)
            (mul_nonneg (inv_nonneg.mpr hc₁.le) (hnrmW.nonneg k _))) hc₂.le
      _ = ((c₂ / c₁) * M_P * η ^ γ) * nrmW k (Shat_x - Shat_x') := by ring
      _ ≤ ((1 - θ_max) / 2) * nrmW k (Shat_x - Shat_x') :=
          mul_le_mul_of_nonneg_right hη_small (hnrmW.nonneg k _)
  have hP_cross : nrmW k ((Phat x' - Phat x) Uhat_x') ≤
      C_cross * dist x x' ^ alphatilde * nrmW k v ^ α := by
    have hPd := hP_bd (idx k) (idx k) x' x (hW_sub k hx') (hW_sub k hx) (hW_sub k hx') (hW_sub k hx)
    dsimp only [id_eq] at hPd
    rw [dist_comm x' x] at hPd
    calc nrmW k ((Phat x' - Phat x) Uhat_x') ≤ c₂ * ‖(Phat x' - Phat x) Uhat_x'‖ := (hW_eqv k _).2
      _ ≤ c₂ * (‖Phat x' - Phat x‖ * ‖Uhat_x'‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hc₂.le
      _ ≤ c₂ * ((M_P * dist x x' ^ γ) * (c₁⁻¹ * (1 + ε) * M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hPd hUhat_x'_norm (norm_nonneg _) (by positivity))
            hc₂.le
      _ ≤ c₂ * ((M_P * dist x x' ^ alphatilde) *
            (c₁⁻¹ * (1 + ε) * M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdist_gam_at hMP.le)
            (mul_nonneg (by positivity) (Real.rpow_nonneg (hnrmW.nonneg k v) α))) hc₂.le
      _ = C_cross * dist x x' ^ alphatilde * nrmW k v ^ α := by dsimp only [C_cross]; ring
  have hQ_cross : nrmW k ((Qhat x' - Qhat x) Shat_x') ≤
      C_cross * dist x x' ^ alphatilde * nrmW k v ^ α := by
    have hQd := hQ_bd (idx k) (idx k) x' x (hW_sub k hx') (hW_sub k hx) (hW_sub k hx') (hW_sub k hx)
    dsimp only [id_eq] at hQd
    rw [dist_comm x' x] at hQd
    calc nrmW k ((Qhat x' - Qhat x) Shat_x') ≤ c₂ * ‖(Qhat x' - Qhat x) Shat_x'‖ := (hW_eqv k _).2
      _ ≤ c₂ * (‖Qhat x' - Qhat x‖ * ‖Shat_x'‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hc₂.le
      _ ≤ c₂ * ((M_P * dist x x' ^ γ) * (c₁⁻¹ * (1 + ε) * M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hQd hShat_x'_norm (norm_nonneg _) (by positivity))
            hc₂.le
      _ ≤ c₂ * ((M_P * dist x x' ^ alphatilde) *
            (c₁⁻¹ * (1 + ε) * M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdist_gam_at hMP.le)
            (mul_nonneg (by positivity) (Real.rpow_nonneg (hnrmW.nonneg k v) α))) hc₂.le
      _ = C_cross * dist x x' ^ alphatilde * nrmW k v ^ α := by dsimp only [C_cross]; ring
  have hP_id_U : Phat (c k) (Uhat_x - Uhat_x') =
      (Phat (c k) - Phat x) (Uhat_x - Uhat_x') + (Phat x' - Phat x) Uhat_x' := by
    simp only [sub_apply, map_sub]
    rw [hPhat_U x hx vx, hPhat_U x' hx' vx']
    abel
  have hQ_id_S : Qhat (c k) (Shat_x - Shat_x') =
      (Qhat (c k) - Qhat x) (Shat_x - Shat_x') + (Qhat x' - Qhat x) Shat_x' := by
    simp only [sub_apply, map_sub]
    rw [hQhat_S x hx vx, hQhat_S x' hx' vx']
    abel
  have hda : 0 ≤ dist x x' ^ alphatilde * nrmW k v ^ α :=
    mul_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg (hnrmW.nonneg k v) _)
  have hθ_sum1 : θ_s + ((1 - θ_max) / 2) * θ_u ≤ (1 + θ_max) / 2 := by
    have hu1 : ((1 - θ_max) / 2) * θ_u ≤ ((1 - θ_max) / 2) * 1 :=
      mul_le_mul_of_nonneg_left hθu1.le h1mθ
    linarith [le_max_left θ_s θ_u]
  have hθ_sum2 : θ_u + ((1 - θ_max) / 2) * θ_s ≤ (1 + θ_max) / 2 := by
    have hs1 : ((1 - θ_max) / 2) * θ_s ≤ ((1 - θ_max) / 2) * 1 :=
      mul_le_mul_of_nonneg_left hθs1.le h1mθ
    linarith [le_max_right θ_s θ_u]
  rw [hnrmW_split (Tσ_hat_x - Tσ_hat_x'), hT_split]
  refine max_le ?_ ?_
  · rw [map_add, hP_id_U]
    have hb1 : nrmW k (Phat (c k) (Shat_x - Shat_x')) ≤
        (θ_s * Mtilde + C_S) * dist x x' ^ alphatilde * nrmW k v ^ α :=
      (hPhat_le _).trans hS_est
    have hb2 : nrmW k ((Phat (c k) - Phat x) (Uhat_x - Uhat_x')) ≤
        ((1 - θ_max) / 2) * ((θ_u * Mtilde + C_U) * dist x x' ^ alphatilde * nrmW k v ^ α) :=
      hP_eta.trans (mul_le_mul_of_nonneg_left hU_est h1mθ)
    have hb := (hnrmW.add_le k _ _).trans
      (add_le_add hb1 ((hnrmW.add_le k _ _).trans (add_le_add hb2 hP_cross)))
    have hcoef : (θ_s + ((1 - θ_max) / 2) * θ_u) * Mtilde +
        (C_S + ((1 - θ_max) / 2) * C_U + C_cross) ≤ ((1 + θ_max) / 2) * Mtilde + C_small :=
      add_le_add (mul_le_mul_of_nonneg_right hθ_sum1 hMtilde) (le_max_left _ _)
    calc nrmW k (Phat (c k) (Shat_x - Shat_x') +
            ((Phat (c k) - Phat x) (Uhat_x - Uhat_x') + (Phat x' - Phat x) Uhat_x'))
        ≤ ((θ_s + ((1 - θ_max) / 2) * θ_u) * Mtilde +
              (C_S + ((1 - θ_max) / 2) * C_U + C_cross)) *
            (dist x x' ^ alphatilde * nrmW k v ^ α) := by
          linarith [hb]
      _ ≤ (((1 + θ_max) / 2) * Mtilde + C_small) * (dist x x' ^ alphatilde * nrmW k v ^ α) :=
          mul_le_mul_of_nonneg_right hcoef hda
      _ = (((1 + θ_max) / 2) * Mtilde + C_small) * dist x x' ^ alphatilde * nrmW k v ^ α := by ring
  · rw [map_add, hQ_id_S]
    have hb1 : nrmW k (Qhat (c k) (Uhat_x - Uhat_x')) ≤
        (θ_u * Mtilde + C_U) * dist x x' ^ alphatilde * nrmW k v ^ α :=
      (hQhat_le _).trans hU_est
    have hb2 : nrmW k ((Qhat (c k) - Qhat x) (Shat_x - Shat_x')) ≤
        ((1 - θ_max) / 2) * ((θ_s * Mtilde + C_S) * dist x x' ^ alphatilde * nrmW k v ^ α) :=
      hQ_eta.trans (mul_le_mul_of_nonneg_left hS_est h1mθ)
    have hb := (hnrmW.add_le k _ _).trans
      (add_le_add ((hnrmW.add_le k _ _).trans (add_le_add hb2 hQ_cross)) hb1)
    have hcoef : (θ_u + ((1 - θ_max) / 2) * θ_s) * Mtilde +
        (C_U + ((1 - θ_max) / 2) * C_S + C_cross) ≤ ((1 + θ_max) / 2) * Mtilde + C_small :=
      add_le_add (mul_le_mul_of_nonneg_right hθ_sum2 hMtilde) (le_max_right _ _)
    calc nrmW k (((Qhat (c k) - Qhat x) (Shat_x - Shat_x') + (Qhat x' - Qhat x) Shat_x') +
            Qhat (c k) (Uhat_x - Uhat_x'))
        ≤ ((θ_u + ((1 - θ_max) / 2) * θ_s) * Mtilde +
              (C_U + ((1 - θ_max) / 2) * C_S + C_cross)) *
            (dist x x' ^ alphatilde * nrmW k v ^ α) := by
          linarith [hb]
      _ ≤ (((1 + θ_max) / 2) * Mtilde + C_small) * (dist x x' ^ alphatilde * nrmW k v ^ α) :=
          mul_le_mul_of_nonneg_right hcoef hda
      _ = (((1 + θ_max) / 2) * Mtilde + C_small) * dist x x' ^ alphatilde * nrmW k v ^ α := by ring

section FixedPointSetup

variable {X F : Type*} {E : X → Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
  {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ : ℝ} {φ ψ : ∀ x : X, E x → E (f x)}
  (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v)) (hP_idem : ∀ x : X, IsIdempotentElem (P x))
  (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
    (P (f x)).comp (A x).toContinuousLinearMap)
  (hP_cont : IsContinuousBundleMap F E id (fun x v ↦ P x v))
  (hnrm : IsContinuousBundleNorm F E nrm)
  (hequiv : IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm)
  (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
  (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)

include hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds

private lemma pushforwardOp_zero_norm_le
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) :
    let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
    ‖pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ 0‖ ≤
      (1 + τ) * (bundlePerturbationBound F E f nrm φ + bundlePerturbationBound F E f nrm ψ) := by
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  have hτ0 : 0 < τ := (isAdaptedBundleNorm_iff.mp hadapt).1
  let B_φ := bundlePerturbationBound F E f nrm φ
  let B_ψ := bundlePerturbationBound F E f nrm ψ
  have hBφ0 : 0 ≤ B_φ := bundlePerturbationBound_nonneg hnrm_ax hφ.bounded
  have hBψ0 : 0 ≤ B_ψ := bundlePerturbationBound_nonneg hnrm_ax hψ.bounded
  refine (BoundedBundleSection.norm_le_iff (by positivity)).mpr fun x v ↦ ?_
  rw [pushforwardOp_val, pushforwardVal_apply]
  have hstab : nrm x (pushforwardStableVal P ψ hφ
      (0 : BoundedBundleSection F E nrm).val x v) ≤ B_ψ + B_φ := by
    rw [pushforwardStableVal_apply, BoundedBundleSection.zero_val,
      map_zero, zero_add, add_zero, ← bundleFiberTransport_commute_clm P (f.apply_symm_apply x),
      bundleNorm_bundleFiberTransport nrm, map_sub]
    exact (hnrm_ax.sub_le (f (f.symm x)) _ _).trans (add_le_add
      ((hmax.proj_le (f (f.symm x)) _).trans (hψ.apply_le_bound _ _))
      ((hmax.proj_le (f (f.symm x)) _).trans (hφ.apply_le_bound _ _)))
  have hunstab : nrm x (pushforwardUnstableVal A P φ ψ
      (0 : BoundedBundleSection F E nrm).val x v) ≤ τ * (B_φ + B_ψ) := by
    simp only [pushforwardUnstableVal_apply, BoundedBundleSection.zero_val, add_zero]
    let w_raw := φ x v - ψ x v
    have hPP : P (f x) (P (f x) w_raw) = P (f x) w_raw := DFunLike.congr_fun (hP_idem (f x)).eq _
    have hker : w_raw - P (f x) w_raw ∈ LinearMap.ker (P (f x) : E (f x) →ₗ[ℝ] E (f x)) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
    refine (adaptedNorm_symm_le hadapt hker).trans (mul_le_mul_of_nonneg_left ?_ hτ0.le)
    exact (hmax.sub_proj_le (f x) w_raw).trans ((hnrm_ax.sub_le (f x) _ _).trans
      (add_le_add (hφ.apply_le_bound x v) (hψ.apply_le_bound x v)))
  linarith [hnrm_ax.add_le x
    (pushforwardStableVal P ψ hφ (0 : BoundedBundleSection F E nrm).val x v)
    (pushforwardUnstableVal A P φ ψ (0 : BoundedBundleSection F E nrm).val x v)]

private lemma mapsTo_pushforwardOp_baseHolder_of_setup
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (hψ0 : ∀ x : X, ψ x 0 = 0)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι κ : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {idx : κ → ι} {c : κ → X} {W : κ → Set X}
    {M_A M_φ M_ψ β γ ε alphatilde M R_norm r₀ η r₁ r₂ C_all c₁ c₂ C_inv C_Q : ℝ}
    {M_P M_inv M_As M_φs M_ψs : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hHolderψ : IsBaseHolderFiberMap f ψ e M_ψ β)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (heqv_bd : ∀ (y : X) (w : E y), r₁ * ‖w‖ ≤ nrm y w ∧ nrm y w ≤ r₂ * ‖w‖)
    (hCall : 0 < C_all)
    (hSymm : ∀ i, ∀ y ∈ (e i).baseSet, ∀ w : F, ‖(e i).symmL ℝ y w‖ ≤ C_all * ‖w‖)
    (hCLM : ∀ i, ∀ y ∈ (e i).baseSet, ∀ w : E y,
      ‖(e i).continuousLinearMapAt ℝ y w‖ ≤ C_all * ‖w‖)
    (hCinv : 0 ≤ C_inv)
    (hInvBd : ∀ (y : X) (w : E y), ‖bundleInvStep f A y w‖ ≤ C_inv * ‖w‖)
    (hCQ : 0 ≤ C_Q)
    (hQBd : ∀ (y : X) (w : E y), ‖(ContinuousLinearMap.id ℝ (E y) - P y) w‖ ≤ C_Q * ‖w‖)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hP_hold : IsBaseHolderAuto id P e M_P γ)
    (hQ_hold : IsBaseHolderAuto id (fun x ↦ ContinuousLinearMap.id ℝ (E x) - P x) e M_P γ)
    (hInv_hold : IsBaseHolderAuto f.symm (fun z ↦ (bundleInvStep f A z).toContinuousLinearMap)
      e M_inv γ)
    (hAs : IsBaseHolderAuto f (fun x ↦ (P (f x)).comp (A x).toContinuousLinearMap) e M_As γ)
    (hφs : IsBaseHolderFiberMap f (fun x v ↦ P (f x) (φ x v)) e M_φs γ)
    (hψs : IsBaseHolderFiberMap f (fun x v ↦ P (f x) (ψ x v)) e M_ψs γ)
    {α : ℝ} (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγβ : γ ≤ β)
    (halphatilde0 : 0 < alphatilde) (halphatilde : alphatilde ≤ α * γ)
    (hr₀ : 0 < r₀) (hη : 0 < η)
    (hW_props : ∀ k : κ, c k ∈ W k ∧ W k ⊆ (e (idx k)).baseSet ∧ W k ⊆ Metric.ball (c k) η)
    (hleb : ∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ W k)
    (hratio : ∀ (k : κ) (y : X), y ∈ W k → ∀ w : F,
      (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ chartNorm nrm e idx c k w ∧
        chartNorm nrm e idx c k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w))
    (hnrmW : IsBundleNorm (E := fun _ : κ ↦ F) (chartNorm nrm e idx c))
    (hW_eqv : ∀ (k : κ) (w : F),
      c₁ * ‖w‖ ≤ chartNorm nrm e idx c k w ∧ chartNorm nrm e idx c k w ≤ c₂ * ‖w‖)
    (hθs1 : ((1 + ε) / (1 - ε)) ^ (1 + α) * (τ + δ) * max 1 (ℓf ^ alphatilde) /
        (ℓ - δ) ^ α < 1)
    (hθu1 : ((1 + ε) / (1 - ε)) * τ *
        (((1 + ε) / (1 - ε)) ^ α * (L + δ) ^ α * max 1 (Lf ^ alphatilde) + δ) < 1)
    (hη_small : (c₂ / c₁) * M_P * η ^ γ ≤
      (1 - max (((1 + ε) / (1 - ε)) ^ (1 + α) * (τ + δ) * max 1 (ℓf ^ alphatilde) / (ℓ - δ) ^ α)
        (((1 + ε) / (1 - ε)) * τ *
          (((1 + ε) / (1 - ε)) ^ α * (L + δ) ^ α * max 1 (Lf ^ alphatilde) + δ))) / 2)
    (hM_pos : 0 < M) (hM_thresh : fiberHolderThreshold F E f nrm τ ℓ L δ α φ ψ ≤ M)
    (hR0 : 0 ≤ R_norm)
    (hR_le : (1 + τ) * (bundlePerturbationBound F E f nrm φ +
        bundlePerturbationBound F E f nrm ψ) / (1 - (τ + δ)) ≤ R_norm) :
    ∃ Mtilde₀ : ℝ, 0 < Mtilde₀ ∧
      ∀ Mtilde : ℝ, Mtilde₀ ≤ Mtilde →
        MapsTo (pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ)
          (BaseHolderSectionSet nrm e idx W (chartNorm nrm e idx c) M α alphatilde Mtilde R_norm)
          (BaseHolderSectionSet nrm e idx W (chartNorm nrm e idx c) M α alphatilde Mtilde
            R_norm) := by
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  have hτ0 : 0 < τ := (isAdaptedBundleNorm_iff.mp hadapt).1
  have hδ0 : 0 ≤ δ := hφ.nonneg
  have hℓδ_pos : 0 < ℓ - δ := sub_pos.mpr hφ.lt_lower
  have hLδ_pos : 0 < L + δ := by
    linarith [(hasTwoSidedBundleBounds_iff.mp hbounds).1.trans_le
      (hasTwoSidedBundleBounds_iff.mp hbounds).2.1]
  rcases isBiLipschitzHomeomorph_iff.mp hf with ⟨hℓf, hLf, hfLip, hfSymm⟩
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨hα0, hα1, _, _⟩
  let nrmW := chartNorm nrm e idx c
  have hW_sub : ∀ k : κ, W k ⊆ (e (idx k)).baseSet := fun k ↦ (hW_props k).2.1
  obtain ⟨C_S, hCS, hS_step⟩ := pushforwardStable_baseHolder_step (R_norm := R_norm)
    hnrm_ax hnrmW hcomm hadapt hmax
    hbounds hf hHolderA hφ hφ0 hHolderφ hψ hr₁ hr₂ heqv_bd hCall hSymm hCLM hc₁ hc₂ hW_eqv
    hAs hφs hψs hε0 hε1 hα hγ0 hγβ halphatilde0 halphatilde hM_pos.le hW_sub hratio
  obtain ⟨C_U, hCU, hU_step⟩ := pushforwardUnstable_baseHolder_step
    hnrm_ax hnrmW hP_idem hadapt hmax
    hbounds hf hHolderA hφ hφ0 hHolderφ hψ hψ0 hHolderψ hr₁ (fun y w ↦ (heqv_bd y w).1)
    hCall hSymm hCLM hCinv hInvBd hCQ hQBd hc₁ hc₂ hW_eqv hInv_hold hQ_hold
    hε0 hε1 hα hγ0 hγβ halphatilde0 halphatilde hM_pos.le hR0 hW_sub hratio
  let θ_s : ℝ :=
    ((1 + ε) / (1 - ε)) ^ (1 + α) * (τ + δ) * max 1 (ℓf ^ alphatilde) / (ℓ - δ) ^ α
  let θ_u : ℝ :=
    ((1 + ε) / (1 - ε)) * τ *
      (((1 + ε) / (1 - ε)) ^ α * (L + δ) ^ α * max 1 (Lf ^ alphatilde) + δ)
  let θ_max : ℝ := max θ_s θ_u
  have hθs0 : 0 ≤ θ_s := by positivity
  have hθu0 : 0 ≤ θ_u := by positivity
  have hθmax1 : θ_max < 1 := max_lt hθs1 hθu1
  let r_pair : ℝ := min 1 (min (r₀ / max 1 ℓf) (r₀ / max 1 Lf))
  have hrp : 0 < r_pair := lt_min one_pos (lt_min (div_pos hr₀ (by positivity))
    (div_pos hr₀ (by positivity)))
  have hrp_1 : r_pair ≤ 1 := min_le_left _ _
  have hrp_symm : max 1 ℓf * r_pair ≤ r₀ := by
    have h1 : r_pair ≤ r₀ / max 1 ℓf := (min_le_right _ _).trans (min_le_left _ _)
    calc max 1 ℓf * r_pair ≤ max 1 ℓf * (r₀ / max 1 ℓf) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r₀ := mul_div_cancel₀ r₀ (by positivity : (0 : ℝ) < max 1 ℓf).ne'
  have hrp_fwd : max 1 Lf * r_pair ≤ r₀ := by
    have h1 : r_pair ≤ r₀ / max 1 Lf := (min_le_right _ _).trans (min_le_right _ _)
    calc max 1 Lf * r_pair ≤ max 1 Lf * (r₀ / max 1 Lf) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r₀ := mul_div_cancel₀ r₀ (by positivity : (0 : ℝ) < max 1 Lf).ne'
  let C_large : ℝ := 2 * (1 + ε) * (1 - ε)⁻¹ ^ α * M / r_pair ^ alphatilde
  let C_cross : ℝ := c₂ * M_P * c₁⁻¹ * (1 + ε) * M * (1 - ε)⁻¹ ^ α
  let C_small : ℝ := max (C_S + ((1 - θ_max) / 2) * C_U + C_cross)
    (C_U + ((1 - θ_max) / 2) * C_S + C_cross)
  have h1mθ_half : 0 < 1 - (1 + θ_max) / 2 := by linarith
  let Mtilde₀ : ℝ := max 1 (max C_large (C_small / (1 - (1 + θ_max) / 2)))
  refine ⟨Mtilde₀, zero_lt_one.trans_le (le_max_left _ _), fun Mtilde hMtilde σ hσ ↦ ?_⟩
  have hMtilde_pos : 0 ≤ Mtilde := (zero_lt_one.trans_le ((le_max_left _ _).trans hMtilde)).le
  let T := pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ
  have hT_zero : ∀ y : X, (T σ).val y 0 = 0 := fun y ↦
    (mapsTo_pushforwardOp_zeroSection hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hφ hψ hφ0 hψ0 (mem_baseHolderSectionSet_iff.mp hσ).1) y
  have hT_bd : ∀ (y : X) (w : E y), nrm y ((T σ).val y w) ≤ R_norm := fun y w ↦ by
    refine (BoundedBundleSection.apply_le_norm (T σ) y w).trans ?_
    have hσ_norm : ‖σ‖ ≤ R_norm :=
      (BoundedBundleSection.norm_le_iff hR0).mpr (mem_baseHolderSectionSet_iff.mp hσ).2.1
    have hT0_norm := pushforwardOp_zero_norm_le hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hφ hψ
    have hT_dist := dist_pushforwardOp_le hA hP_idem hcomm hP_cont hequiv hadapt hmax hbounds
      hφ hψ σ 0
    have h_op_tri : ‖T σ‖ ≤ (τ + δ) * ‖σ‖ + ‖T 0‖ := by
      simpa only [dist_zero_right] using
        (dist_triangle (T σ) (T 0) 0).trans (add_le_add hT_dist le_rfl)
    have h1mτδ : 0 < 1 - (τ + δ) := sub_pos.mpr (by linarith [hφ.lt_one_sub])
    rw [div_le_iff₀ h1mτδ] at hR_le
    have hB_le : (1 + τ) * (bundlePerturbationBound F E f nrm φ +
        bundlePerturbationBound F E f nrm ψ) ≤ (1 - (τ + δ)) * R_norm := by linarith
    calc ‖T σ‖ ≤ (τ + δ) * R_norm + (1 + τ) * (bundlePerturbationBound F E f nrm φ +
          bundlePerturbationBound F E f nrm ψ) :=
          h_op_tri.trans (add_le_add (mul_le_mul_of_nonneg_left hσ_norm (by positivity)) hT0_norm)
      _ ≤ (τ + δ) * R_norm + (1 - (τ + δ)) * R_norm := add_le_add le_rfl hB_le
      _ = R_norm := by ring
  have hT_hold : IsFiberHolder E nrm M α (T σ).val :=
    mapsTo_pushforwardOp_fiberHolder hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax
      hbounds hφ hψ hα hM_thresh (mem_baseHolderSectionSet_iff.mp hσ).2.2.1
  have hT_val_eq : pushforwardVal P ψ hφ σ.val = (T σ).val :=
    (pushforwardOp_val hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ σ).symm
  have hT_zero_val : ∀ y : X, pushforwardVal P ψ hφ σ.val y 0 = 0 := fun y ↦ by
    rw [hT_val_eq]; exact hT_zero y
  have hT_hold_val : IsFiberHolder E nrm M α (pushforwardVal P ψ hφ σ.val) :=
    hT_val_eq.symm ▸ hT_hold
  refine mem_baseHolderSectionSet_iff.mpr ⟨hT_zero, hT_bd, hT_hold, fun k x x' v hx hx' ↦ ?_⟩
  rw [pushforwardOp_val]
  by_cases hd_lt : dist x x' < r_pair
  · have hd1 : dist x x' < 1 := hd_lt.trans_le hrp_1
    have hm_bwd : ∃ m : κ, f.symm x ∈ W m ∧ f.symm x' ∈ W m := by
      obtain ⟨m, hm⟩ := hleb (f.symm x)
      refine ⟨m, hm (Metric.mem_closedBall_self hr₀.le), hm ?_⟩
      rw [Metric.mem_closedBall, dist_comm]
      exact (hfSymm x x').trans ((mul_le_mul_of_nonneg_right (le_max_right 1 ℓf) dist_nonneg).trans
        ((mul_le_mul_of_nonneg_left hd_lt.le (by positivity)).trans hrp_symm))
    have hm_fwd : ∃ m_fwd : κ, f x ∈ W m_fwd ∧ f x' ∈ W m_fwd := by
      obtain ⟨m_fwd, hm⟩ := hleb (f x)
      refine ⟨m_fwd, hm (Metric.mem_closedBall_self hr₀.le), hm ?_⟩
      rw [Metric.mem_closedBall, dist_comm]
      exact (hfLip x x').trans ((mul_le_mul_of_nonneg_right (le_max_right 1 Lf) dist_nonneg).trans
        ((mul_le_mul_of_nonneg_left hd_lt.le (by positivity)).trans hrp_fwd))
    have hcomb := combine_stable_unstable_chart_diff hnrm_ax hnrmW hP_idem hcomm hmax hφ
      hc₁ hc₂ hW_eqv hP_hold hQ_hold hε0 hε1 hα0 hα1 hγ0 halphatilde0 halphatilde hM_pos.le hη
      (fun j ↦ (hW_props j).1) hW_sub (fun j ↦ (hW_props j).2.2) hratio
      (fun j w ↦ chartNorm_apply nrm e idx c j w) hθs0 hθu0 hθs1 hθu1 hCS hCU hη_small hMtilde_pos
      hT_zero_val hT_hold_val hx hx' hd1
      (hS_step Mtilde hMtilde_pos σ hσ k x x' v hx hx' hd1 hm_bwd)
      (hU_step Mtilde hMtilde_pos σ hσ k x x' v hx hx' hd1 hm_fwd)
    have hcoef_le : ((1 + θ_max) / 2) * Mtilde + C_small ≤ Mtilde := by
      have hCsm : C_small ≤ (1 - (1 + θ_max) / 2) * Mtilde := by
        have h1 : C_small / (1 - (1 + θ_max) / 2) ≤ Mtilde :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hMtilde
        exact ((div_le_iff₀ h1mθ_half).mp h1).trans_eq (mul_comm _ _)
      linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le
      (Real.rpow_nonneg dist_nonneg _)) (Real.rpow_nonneg (hnrmW.nonneg k v) _))
  · push Not at hd_lt
    have hlarge := baseHolder_of_large_dist hnrm_ax hnrmW hε0 hε1 hα0 halphatilde0 hrp hW_sub
      hratio hT_zero_val hT_hold_val hx hx' hd_lt v
    have hClarge_le : C_large ≤ Mtilde :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hMtilde
    exact hlarge.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClarge_le
      (Real.rpow_nonneg dist_nonneg _)) (Real.rpow_nonneg (hnrmW.nonneg k v) _))

omit [CompactSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] hmax hbounds in
private lemma isHyperbolicBundleAutoWith_of_adapted :
    ∃ C_hyp > 0, IsHyperbolicBundleAutoWith F E f A P C_hyp τ := by
  rcases isAdaptedBundleNorm_iff.mp hadapt with ⟨hτ0, hτ1, hadapt_s, hadapt_u⟩
  rcases isUniformlyEquivBundleNorms_iff.mp hequiv with ⟨r₁, r₂, hr₁, hr₂, heqv⟩
  simp only [riemannianBundleNorm_apply] at heqv
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  refine ⟨r₂ / r₁, div_pos hr₂ hr₁, isHyperbolicBundleAutoWith_iff.mpr
    ⟨div_pos hr₂ hr₁, hτ0, hτ1, hA, hP_idem, hcomm, hP_cont, ?_, ?_⟩⟩
  · intro x n v hv
    have hn : ∀ (m : ℕ) (y : X) (w : E y),
        w ∈ LinearMap.range (P y : E y →ₗ[ℝ] E y) →
        nrm ((f^[m]) y) (bundleFwdIter f A m y w) ≤ τ ^ m * nrm y w := by
      intro m
      induction m with
      | zero =>
        intro y w _
        rw [bundleFwdIter_zero, pow_zero, one_mul]
        dsimp only [Function.iterate_zero, id_eq]
        exact le_rfl
      | succ m ih =>
        intro y w hw
        rw [bundleFwdIter_succ, pow_succ, mul_assoc]
        dsimp only [Function.iterate_succ_apply]
        refine (ih (f y) (A y w) ?_).trans
          (mul_le_mul_of_nonneg_left (hadapt_s y w hw) (pow_nonneg hτ0.le m))
        rcases hw with ⟨u, rfl⟩
        refine ⟨A y u, ?_⟩
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearEquiv.coe_coe] using
          (DFunLike.congr_fun (hcomm y) u).symm
    calc ‖bundleFwdIter f A n x v‖
        ≤ r₁⁻¹ * nrm ((f^[n]) x) (bundleFwdIter f A n x v) :=
          (le_inv_mul_iff₀ hr₁).mpr (heqv _ _).1
      _ ≤ r₁⁻¹ * (τ ^ n * nrm x v) :=
          mul_le_mul_of_nonneg_left (hn n x v hv) (inv_nonneg.mpr hr₁.le)
      _ ≤ r₁⁻¹ * (τ ^ n * (r₂ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (heqv x v).2 (pow_nonneg hτ0.le n)) (inv_nonneg.mpr hr₁.le)
      _ = (r₂ / r₁) * τ ^ n * ‖v‖ := by ring
  · intro x n v hv
    have hn : ∀ (m : ℕ) (y : X) (w : E y),
        w ∈ LinearMap.ker (P y : E y →ₗ[ℝ] E y) →
        nrm ((f.symm^[m]) y) (bundleBwdIter f A m y w) ≤ τ ^ m * nrm y w := by
      intro m
      induction m with
      | zero =>
        intro y w _
        rw [bundleBwdIter_zero, pow_zero, one_mul]
        dsimp only [Function.iterate_zero, id_eq]
        exact le_rfl
      | succ m ih =>
        intro y w hw
        rw [bundleBwdIter_succ, pow_succ, mul_assoc]
        dsimp only [Function.iterate_succ_apply]
        refine (ih (f.symm y) (bundleInvStep f A y w) ?_).trans
          (mul_le_mul_of_nonneg_left (hadapt_u y w hw) (pow_nonneg hτ0.le m))
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw ⊢
        rw [← bundleInvStep_commute f A hcomm y w, hw, map_zero]
    calc ‖bundleBwdIter f A n x v‖
        ≤ r₁⁻¹ * nrm ((f.symm^[n]) x) (bundleBwdIter f A n x v) :=
          (le_inv_mul_iff₀ hr₁).mpr (heqv _ _).1
      _ ≤ r₁⁻¹ * (τ ^ n * nrm x v) :=
          mul_le_mul_of_nonneg_left (hn n x v hv) (inv_nonneg.mpr hr₁.le)
      _ ≤ r₁⁻¹ * (τ ^ n * (r₂ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (heqv x v).2 (pow_nonneg hτ0.le n)) (inv_nonneg.mpr hr₁.le)
      _ = (r₂ / r₁) * τ ^ n * ‖v‖ := by ring

/-- Constructs a common shrunk local chart-norm cover, parameter selection, and threshold
`Mtilde₀ > 0` such that `pushforwardOp` maps `BaseHolderSectionSet` into itself for every
`Mtilde ≥ Mtilde₀` simultaneously for both `(φ, ψ)` and `(ψ, φ)`. -/
theorem mapsTo_pushforwardOp_baseHolder
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (hψ0 : ∀ x : X, ψ x 0 = 0)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A M_φ M_ψ β : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hHolderψ : IsBaseHolderFiberMap f ψ e M_ψ β)
    {α : ℝ} (hα : IsAdmissibleFiberExponent τ ℓ L δ α) :
    ∃ (κ : Type) (_ : Fintype κ) (idx : κ → ι) (c : κ → X) (W : κ → Set X)
      (r₀ ε γ alphatilde M Mtilde₀ R_norm c₁ c₂ : ℝ),
      0 < r₀ ∧ 0 < ε ∧ ε < 1 / 2 ∧ 0 < γ ∧ γ ≤ β ∧ γ < 1 ∧
      0 < alphatilde ∧ alphatilde ≤ α * γ ∧ 0 < M ∧ 0 < Mtilde₀ ∧ 0 ≤ R_norm ∧
      0 < c₁ ∧ 0 < c₂ ∧ (Nonempty X → Nonempty κ) ∧
      (∀ k : κ, c k ∈ W k ∧ IsOpen (W k) ∧ W k ⊆ (e (idx k)).baseSet) ∧
      (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ W k) ∧
      (⋃ k : κ, W k) = Set.univ ∧
      (∀ (k : κ) (y : X), y ∈ W k → ∀ w : F,
        (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ chartNorm nrm e idx c k w ∧
          chartNorm nrm e idx c k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w)) ∧
      IsBundleNorm (E := fun _ : κ ↦ F) (chartNorm nrm e idx c) ∧
      (∀ (k : κ) (w : F),
        c₁ * ‖w‖ ≤ chartNorm nrm e idx c k w ∧ chartNorm nrm e idx c k w ≤ c₂ * ‖w‖) ∧
      ∀ Mtilde : ℝ, Mtilde₀ ≤ Mtilde →
        MapsTo (pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ)
          (BaseHolderSectionSet nrm e idx W (chartNorm nrm e idx c) M α alphatilde Mtilde R_norm)
          (BaseHolderSectionSet nrm e idx W (chartNorm nrm e idx c) M α alphatilde Mtilde
            R_norm) ∧
        MapsTo (pushforwardOp hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hψ hφ)
          (BaseHolderSectionSet nrm e idx W (chartNorm nrm e idx c) M α alphatilde Mtilde R_norm)
          (BaseHolderSectionSet nrm e idx W (chartNorm nrm e idx c) M α alphatilde Mtilde
            R_norm) := by
  rcases isAdaptedBundleNorm_iff.mp hadapt with ⟨hτ0, hτ1, _, _⟩
  rcases hasTwoSidedBundleBounds_iff.mp hbounds with ⟨hℓ0, hℓL, _⟩
  rcases isBiLipschitzHomeomorph_iff.mp hf with ⟨hℓf, hLf, _, _⟩
  rcases isUniformlyEquivBundleNorms_iff.mp hequiv with ⟨r₁, r₂, hr₁, hr₂, heqv_bd⟩
  simp only [riemannianBundleNorm_apply] at heqv_bd
  obtain ⟨C_all, hCall, hSymm, hCLM⟩ := exists_chart_norm_bounds_on_baseSet hA hcover hHolderA
  have hCall_pos : 0 < C_all := zero_lt_one.trans_le hCall
  let C_pert : ℝ := r₁⁻¹ * δ * r₂
  have hCpert : 0 ≤ C_pert := mul_nonneg (mul_nonneg (inv_nonneg.mpr hr₁.le) hφ.nonneg) hr₂.le
  have hφBd : ∀ (x : X) (w : E x), ‖φ x w‖ ≤ C_pert * ‖w‖ := fun x w ↦ by
    have hl := hφ.lipschitz x w 0; rw [hφ0 x, sub_zero, sub_zero] at hl
    have h1 := ((le_inv_mul_iff₀ hr₁).mpr (heqv_bd (f x) (φ x w)).1).trans
      (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left (heqv_bd x w).2 hφ.nonneg))
        (inv_nonneg.mpr hr₁.le))
    exact h1.trans_eq (by dsimp only [C_pert]; ring)
  have hψBd : ∀ (x : X) (w : E x), ‖ψ x w‖ ≤ C_pert * ‖w‖ := fun x w ↦ by
    have hl := hψ.lipschitz x w 0; rw [hψ0 x, sub_zero, sub_zero] at hl
    have h1 := ((le_inv_mul_iff₀ hr₁).mpr (heqv_bd (f x) (ψ x w)).1).trans
      (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left (heqv_bd x w).2 hψ.nonneg))
        (inv_nonneg.mpr hr₁.le))
    exact h1.trans_eq (by dsimp only [C_pert]; ring)
  obtain ⟨C_hyp, _, hwith⟩ :=
    isHyperbolicBundleAutoWith_of_adapted hA hP_idem hcomm hP_cont hnrm hequiv hadapt
  obtain ⟨γ, M_P, M_As, _, M_φs, _, hγ0, hγβ, hγ1, hP_hold, hQ_hold, hAs, _, hφs, _⟩ :=
    exists_baseHolder_restrictedOps hwith hf hcover hHolderA hHolderφ hCpert hφBd
  obtain ⟨M_ψs, _, hψs, _⟩ := exists_baseHolder_proj_fiberMap hA hP_cont hf hcover hHolderA
    hγ0 hγβ hP_hold hQ_hold hHolderψ hCpert hψBd
  obtain ⟨M_inv₀, hInv₀⟩ := exists_baseHolder_bundleInvStep hA hf hcover hHolderA
  obtain ⟨M_inv, hInv_hold⟩ := hInv₀.mono_exp hγ0 hγβ
  obtain ⟨C_inv, hCinv, hInvBd⟩ := exists_uniform_opBound_on_bundle f.symm
    (fun x ↦ (bundleInvStep f A x).toContinuousLinearMap) (continuous_bundleInvStep f A hA)
  obtain ⟨C_P, hCP, hPBd⟩ := exists_uniform_opBound_on_bundle id P hP_cont
  let C_Q : ℝ := 1 + C_P
  have hQBd : ∀ (y : X) (w : E y), ‖(ContinuousLinearMap.id ℝ (E y) - P y) w‖ ≤ C_Q * ‖w‖ :=
    fun y w ↦ by
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply]
      calc ‖w - P y w‖ ≤ ‖w‖ + ‖P y w‖ := norm_sub_le _ _
        _ ≤ ‖w‖ + C_P * ‖w‖ := add_le_add le_rfl (hPBd y w)
        _ = C_Q * ‖w‖ := by dsimp only [C_Q]; ring
  obtain ⟨ε, alphatilde, hε0, hε_half, halphatilde0, halphatilde, hθs1, hθu1⟩ :=
    exists_baseHolder_params hτ0 hτ1 hℓ0 hℓL hφ.nonneg hφ.lt_min hα hγ0 hℓf hLf
  have hε1 : ε < 1 := hε_half.trans (by norm_num)
  let c₁ : ℝ := r₁ / C_all
  let c₂ : ℝ := r₂ * C_all
  have hc₁ : 0 < c₁ := div_pos hr₁ hCall_pos
  have hc₂ : 0 < c₂ := mul_pos hr₂ hCall_pos
  have hMP_pos : 0 < M_P := (isBaseHolderAuto_iff.mp hP_hold).1
  let θ_s : ℝ :=
    ((1 + ε) / (1 - ε)) ^ (1 + α) * (τ + δ) * max 1 (ℓf ^ alphatilde) / (ℓ - δ) ^ α
  let θ_u : ℝ :=
    ((1 + ε) / (1 - ε)) * τ *
      (((1 + ε) / (1 - ε)) ^ α * (L + δ) ^ α * max 1 (Lf ^ alphatilde) + δ)
  let θ_max : ℝ := max θ_s θ_u
  have hθmax1 : θ_max < 1 := max_lt hθs1 hθu1
  have hnum_pos : 0 < (1 - θ_max) / 2 := by linarith
  have hden_pos : 0 < (c₂ / c₁) * M_P := mul_pos (div_pos hc₂ hc₁) hMP_pos
  let η : ℝ := (((1 - θ_max) / 2) / ((c₂ / c₁) * M_P)) ^ (1 / γ)
  have hη : 0 < η := Real.rpow_pos_of_pos (div_pos hnum_pos hden_pos) _
  have hη_small : (c₂ / c₁) * M_P * η ^ γ ≤ (1 - θ_max) / 2 := by
    have hpow : η ^ γ = ((1 - θ_max) / 2) / ((c₂ / c₁) * M_P) := by
      dsimp only [η]
      rw [← Real.rpow_mul (div_pos hnum_pos hden_pos).le, one_div_mul_cancel hγ0.ne',
        Real.rpow_one]
    rw [hpow, mul_div_cancel₀ _ hden_pos.ne']
  obtain ⟨κ, hfin, idx, c, W, r₀, _, _, hr₀, _, _, hne, hW, hleb, hcov, hratio, hnrmW, _⟩ :=
    exists_remark1_cover_within_radius hnrm hcover hε0 hε1 hη
  have hW_eqv : ∀ (k : κ) (w : F),
      c₁ * ‖w‖ ≤ chartNorm nrm e idx c k w ∧ chartNorm nrm e idx c k w ≤ c₂ * ‖w‖ := fun k w ↦ by
    have hck : c k ∈ (e (idx k)).baseSet := (hW k).2.2.1 (hW k).1
    rw [chartNorm_apply]
    constructor
    · have hw : ‖w‖ ≤ C_all * ‖(e (idx k)).symmL ℝ (c k) w‖ := by
        simpa only [(e (idx k)).continuousLinearMapAt_symmL (R := ℝ) hck] using
          hCLM (idx k) (c k) hck ((e (idx k)).symmL ℝ (c k) w)
      have h1 : (r₁ / C_all) * ‖w‖ ≤ r₁ * ‖(e (idx k)).symmL ℝ (c k) w‖ := by
        calc (r₁ / C_all) * ‖w‖
            ≤ (r₁ / C_all) * (C_all * ‖(e (idx k)).symmL ℝ (c k) w‖) :=
              mul_le_mul_of_nonneg_left hw (by positivity)
          _ = r₁ * ‖(e (idx k)).symmL ℝ (c k) w‖ := by field_simp
      exact h1.trans (heqv_bd (c k) _).1
    · calc nrm (c k) ((e (idx k)).symmL ℝ (c k) w)
          ≤ r₂ * ‖(e (idx k)).symmL ℝ (c k) w‖ := (heqv_bd (c k) _).2
        _ ≤ r₂ * (C_all * ‖w‖) := mul_le_mul_of_nonneg_left (hSymm (idx k) (c k) hck w) hr₂.le
        _ = c₂ * ‖w‖ := by dsimp only [c₂]; ring
  let M : ℝ := max 1 (fiberHolderThreshold F E f nrm τ ℓ L δ α φ ψ)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hM_thresh1 : fiberHolderThreshold F E f nrm τ ℓ L δ α φ ψ ≤ M := le_max_right _ _
  have hM_thresh2 : fiberHolderThreshold F E f nrm τ ℓ L δ α ψ φ ≤ M :=
    (fiberHolderThreshold_symm F E f nrm τ ℓ L δ α φ ψ).le.trans (le_max_right _ _)
  have hnrm_ax : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm).1
  let B_φ : ℝ := bundlePerturbationBound F E f nrm φ
  let B_ψ : ℝ := bundlePerturbationBound F E f nrm ψ
  have hBφ0 : 0 ≤ B_φ := bundlePerturbationBound_nonneg hnrm_ax hφ.bounded
  have hBψ0 : 0 ≤ B_ψ := bundlePerturbationBound_nonneg hnrm_ax hψ.bounded
  have h1mτδ : 0 < 1 - (τ + δ) := sub_pos.mpr (by linarith [hφ.lt_one_sub])
  let R_norm : ℝ := (1 + τ) * (B_φ + B_ψ) / (1 - (τ + δ))
  have hR0 : 0 ≤ R_norm := by positivity
  have hW_props : ∀ k : κ, c k ∈ W k ∧ W k ⊆ (e (idx k)).baseSet ∧ W k ⊆ Metric.ball (c k) η :=
    fun k ↦ ⟨(hW k).1, (hW k).2.2.1, (hW k).2.2.2⟩
  obtain ⟨Mtilde₁, hMt1, hmaps1⟩ := mapsTo_pushforwardOp_baseHolder_of_setup
    hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hφ0 hψ hψ0 hf
    hHolderA hHolderφ hHolderψ hr₁ hr₂ heqv_bd hCall_pos hSymm hCLM hCinv.le hInvBd
    (by positivity) hQBd hc₁ hc₂ hP_hold hQ_hold hInv_hold hAs hφs hψs hα
    hε0 hε1 hγ0 hγβ halphatilde0 halphatilde hr₀ hη hW_props hleb hratio hnrmW hW_eqv
    hθs1 hθu1 hη_small hM_pos hM_thresh1 hR0 le_rfl
  obtain ⟨Mtilde₂, _, hmaps2⟩ := mapsTo_pushforwardOp_baseHolder_of_setup
    hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hψ hψ0 hφ hφ0 hf
    hHolderA hHolderψ hHolderφ hr₁ hr₂ heqv_bd hCall_pos hSymm hCLM hCinv.le hInvBd
    (by positivity) hQBd hc₁ hc₂ hP_hold hQ_hold hInv_hold hAs hψs hφs hα
    hε0 hε1 hγ0 hγβ halphatilde0 halphatilde hr₀ hη hW_props hleb hratio hnrmW hW_eqv
    hθs1 hθu1 hη_small hM_pos hM_thresh2 hR0
    (by dsimp only [R_norm, B_φ, B_ψ]; rw [add_comm B_ψ B_φ])
  let Mtilde₀ : ℝ := max Mtilde₁ Mtilde₂
  refine ⟨κ, hfin, idx, c, W, r₀, ε, γ, alphatilde, M, Mtilde₀, R_norm, c₁, c₂,
    hr₀, hε0, hε_half, hγ0, hγβ, hγ1, halphatilde0, halphatilde, hM_pos,
    hMt1.trans_le (le_max_left _ _), hR0, hc₁, hc₂, hne,
    fun k ↦ ⟨(hW k).1, (hW k).2.1, (hW k).2.2.1⟩, hleb, hcov, hratio, hnrmW, hW_eqv,
    fun Mtilde hMt ↦ ⟨hmaps1 Mtilde ((le_max_left _ _).trans hMt),
      hmaps2 Mtilde ((le_max_right _ _).trans hMt)⟩⟩

/-- Both Banach fixed points `pushforwardFixedPoint ... hφ hψ` and
`pushforwardFixedPoint ... hψ hφ` belong to `BaseHolderSectionSet` on a common shrunk local
chart-norm cover with Lebesgue radius `r₀ > 0` and basewise Hölder exponent
`0 < alphatilde ≤ α * γ ≤ α * β`. -/
theorem exists_baseHolder_pushforwardFixedPoint_remark1
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ) (hψ0 : ∀ x : X, ψ x 0 = 0)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A M_φ M_ψ β : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hHolderψ : IsBaseHolderFiberMap f ψ e M_ψ β)
    {α : ℝ} (hα : IsAdmissibleFiberExponent τ ℓ L δ α) :
    ∃ (κ : Type) (_ : Fintype κ) (idx : κ → ι) (c : κ → X) (W : κ → Set X)
      (r₀ ε γ alphatilde M Mtilde R_norm c₁ c₂ : ℝ),
      0 < r₀ ∧ 0 < ε ∧ ε < 1 / 2 ∧ 0 < γ ∧ γ ≤ β ∧ γ < 1 ∧
      0 < alphatilde ∧ alphatilde ≤ α * γ ∧ alphatilde ≤ α * β ∧
      0 < M ∧ 0 < Mtilde ∧ 0 ≤ R_norm ∧ 0 < c₁ ∧ 0 < c₂ ∧ (Nonempty X → Nonempty κ) ∧
      (∀ k : κ, c k ∈ W k ∧ IsOpen (W k) ∧ W k ⊆ (e (idx k)).baseSet) ∧
      (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ W k) ∧
      (⋃ k : κ, W k) = Set.univ ∧
      (∀ (k : κ) (y : X), y ∈ W k → ∀ w : F,
        (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ chartNorm nrm e idx c k w ∧
          chartNorm nrm e idx c k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w)) ∧
      IsBundleNorm (E := fun _ : κ ↦ F) (chartNorm nrm e idx c) ∧
      (∀ (k : κ) (w : F),
        c₁ * ‖w‖ ≤ chartNorm nrm e idx c k w ∧ chartNorm nrm e idx c k w ≤ c₂ * ‖w‖) ∧
      pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hφ hψ ∈
        BaseHolderSectionSet nrm e idx W (chartNorm nrm e idx c) M α alphatilde Mtilde R_norm ∧
      pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds hψ hφ ∈
        BaseHolderSectionSet nrm e idx W (chartNorm nrm e idx c) M α alphatilde Mtilde R_norm := by
  let _ : Fact (IsContinuousBundleNorm F E nrm) := ⟨hnrm⟩
  have hα0 : 0 < α := (isAdmissibleFiberExponent_iff.mp hα).1
  obtain ⟨κ, hfin, idx, c, W, r₀, ε, γ, alphatilde, M, Mtilde, R_norm, c₁, c₂,
    hr₀, hε0, hε_half, hγ0, hγβ, hγ1, halphatilde0, halphatilde, hM_pos, hMt_pos, hR0,
    hc₁, hc₂, hne, hW, hleb, hcov, hratio, hnrmW, hW_eqv, hmaps⟩ :=
    mapsTo_pushforwardOp_baseHolder hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hφ hφ0 hψ hψ0 hf hcover hHolderA hHolderφ hHolderψ hα
  have hmaps_both := hmaps Mtilde le_rfl
  let S := BaseHolderSectionSet nrm e idx W (chartNorm nrm e idx c) M α alphatilde Mtilde R_norm
  have hS_closed : IsClosed S :=
    isClosed_baseHolderSectionSet e idx W (chartNorm nrm e idx c) hnrmW
      (fun k ↦ (hW k).2.2) M α alphatilde Mtilde R_norm
  have h0S : (0 : BoundedBundleSection F E nrm) ∈ S :=
    zero_mem_baseHolderSectionSet hnrmW hM_pos.le hα0 hMt_pos.le hR0
  have hfix1 : pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hφ hψ ∈ S := by
    let T₁ := pushforwardOp hA hP_idem hcomm hP_cont Fact.out hequiv hadapt hmax hbounds hφ hψ
    have hiter : ∀ n : ℕ, (T₁^[n]) 0 ∈ S := fun n ↦ by
      induction n with
      | zero => exact h0S
      | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps_both.1 ih
    rw [pushforwardFixedPoint_def]
    exact hS_closed.mem_of_tendsto
      ((contractingWith_pushforwardOp hA hP_idem hcomm hP_cont hequiv hadapt hmax hbounds
        hφ hψ).tendsto_iterate_fixedPoint 0)
      (Filter.Eventually.of_forall hiter)
  have hfix2 : pushforwardFixedPoint hA hP_idem hcomm hP_cont hnrm hequiv hadapt hmax hbounds
      hψ hφ ∈ S := by
    let T₂ := pushforwardOp hA hP_idem hcomm hP_cont Fact.out hequiv hadapt hmax hbounds hψ hφ
    have hiter : ∀ n : ℕ, (T₂^[n]) 0 ∈ S := fun n ↦ by
      induction n with
      | zero => exact h0S
      | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps_both.2 ih
    rw [pushforwardFixedPoint_def]
    exact hS_closed.mem_of_tendsto
      ((contractingWith_pushforwardOp hA hP_idem hcomm hP_cont hequiv hadapt hmax hbounds
        hψ hφ).tendsto_iterate_fixedPoint 0)
      (Filter.Eventually.of_forall hiter)
  exact ⟨κ, hfin, idx, c, W, r₀, ε, γ, alphatilde, M, Mtilde, R_norm, c₁, c₂,
    hr₀, hε0, hε_half, hγ0, hγβ, hγ1, halphatilde0, halphatilde,
    halphatilde.trans (mul_le_mul_of_nonneg_left hγβ hα0.le),
    hM_pos, hMt_pos, hR0, hc₁, hc₂, hne, hW, hleb, hcov, hratio, hnrmW, hW_eqv, hfix1, hfix2⟩

end FixedPointSetup

end ContractionInvariance

end Papers.arxiv_2607_26603
