/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Papers.arxiv_2609_05958.EquatorialBelt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2609_05958.FiniteTransport
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Flow-Box Straightening Chart Around a Nonvanishing Point

Formalization of the local flow-box chart construction used at the beginning of Section 6
(`\section{Completion of the proof by two caps}\label{sec:completion}`, lines 817–819) of
Zeyu Zeng, *Single Lie Brackets on Closed Manifolds* (`arXiv:2609.05958`,
`main.tex`).

Given a closed smooth manifold `M` of dimension `m + 1` (`1 ≤ m`), a smooth vector field `X`, and
a point `x₀ : M` where `X x₀ ≠ 0`, integrating `X` along a transverse hyperplane slice through
`x₀` produces a local diffeomorphism whose inverse chart `ψ` contains the closed Euclidean ball
`Manifold.euclidClosedBall m (2 * R)` in its target and satisfies `dψ(X) = (1, 0)` on `ψ.source`.

## Main declarations

- `exists_flowBox_chart`: existence of a local flow-box chart straightening `X` to `(1, 0)` and
  containing `Manifold.euclidClosedBall m (2 * R)` in its target.

## Source correspondence

- Section 6 (`\label{sec:completion}`, lines 817–819): `exists_flowBox_chart`.
-/

public section

noncomputable section

open Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_05958

open _root_.Manifold _root_.VectorField

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

section FlowBox

private lemma exists_cle_prod_euc_apply_one_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ∃ L : (ℝ × Euc m) ≃L[ℝ] E, L (1, 0) = v₀ := by
  let S₁ : Submodule ℝ E := Submodule.span ℝ {v₀}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S₁
  have hfin₁ : Module.finrank ℝ S₁ = 1 := finrank_span_singleton hv₀
  have hfin_sum : Module.finrank ℝ S₁ + Module.finrank ℝ W = Module.finrank ℝ E :=
    Submodule.finrank_add_eq_of_isCompl hW
  have hfinW : Module.finrank ℝ W = m := by linarith
  have hfinR : Module.finrank ℝ ℝ = Module.finrank ℝ S₁ := by rw [Module.finrank_self, hfin₁]
  have hfinEuc : Module.finrank ℝ (Euc m) = Module.finrank ℝ W := by
    rw [finrank_euclideanSpace_fin, hfinW]
  let e₁_raw : ℝ ≃ₗ[ℝ] S₁ := LinearEquiv.ofFinrankEq ℝ S₁ hfinR
  have he₁_ne : e₁_raw 1 ≠ 0 := fun h0 ↦
    one_ne_zero (e₁_raw.injective (h0.trans (map_zero e₁_raw).symm))
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1 (e₁_raw 1).2
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ he₁_ne (Subtype.ext (by rw [← hc₁, h0, zero_smul]; rfl))
  let e₁ : ℝ ≃ₗ[ℝ] S₁ := (LinearEquiv.smulOfNeZero ℝ ℝ c₁⁻¹ (inv_ne_zero hc₁_ne)).trans e₁_raw
  have he₁_one : (e₁ 1 : E) = v₀ := by
    change (e₁_raw (c₁⁻¹ • (1 : ℝ)) : E) = v₀
    rw [map_smul, SetLike.val_smul, ← hc₁, inv_smul_smul₀ hc₁_ne]
  let eW : Euc m ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq (Euc m) W hfinEuc
  let eProd : (ℝ × Euc m) ≃ₗ[ℝ] E :=
    (LinearEquiv.prodCongr e₁ eW).trans (Submodule.prodEquivOfIsCompl S₁ W hW)
  refine ⟨eProd.toContinuousLinearEquiv, ?_⟩
  change (e₁ 1 : E) + ((eW 0 : W) : E) = v₀
  rw [map_zero eW, ZeroMemClass.coe_zero, add_zero, he₁_one]

/-- **Flow-box straightening chart:** Given a closed smooth manifold `M` of dimension `m + 1`
(`1 ≤ m`), a smooth vector field `X`, and a point `x₀ : M` with `X x₀ ≠ 0`, there exist `R > 0`
and a smooth chart `ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m))` whose target
contains `Manifold.euclidClosedBall m (2 * R)` and along which `X` pushes forward to `(1, 0)`. -/
theorem exists_flowBox_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {m : ℕ} (_hm : 1 ≤ m) (hdim : Module.finrank ℝ E = m + 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    {x₀ : M} (hx₀ : X x₀ ≠ 0) :
    ∃ (R : ℝ) (ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m))),
      0 < R ∧
      ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) I ∞ ψ.symm ψ.target ∧
      Manifold.euclidClosedBall m (2 * R) ⊆ ψ.target ∧
      ∀ y ∈ ψ.source,
        mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ψ y (X y) = (1, 0) := by
  have : Nonempty M := ⟨x₀⟩
  have : FiniteDimensional ℝ E := Manifold.finiteDimensional_of_compact_boundaryless I M
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hX1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    X.contMDiff.of_le (by simp)
  have hc : TauCeti.IsCompleteVectorField (I := I) X :=
    TauCeti.isCompleteVectorField_of_compactSpace hX1
  let φ := TauCeti.globalFlow (I := I) X hX1 hc
  have hφ_sm : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) :=
    TauCeti.contMDiff_globalFlow_uncurry (n := (⊤ : ℕ∞)) hc le_top X.contMDiff
  let c := extChartAt I x₀
  have hx₀_tgt : c x₀ ∈ c.target := mem_extChartAt_target x₀
  obtain ⟨L, hL10⟩ := exists_cle_prod_euc_apply_one_zero hdim hx₀
  have hL0 : L (0, 0) = 0 := map_zero L
  let embU : Euc m → E := fun u ↦ c x₀ + L (0, u)
  have hembU_cd : ContDiff ℝ ∞ embU :=
    contDiff_const.add (L.contDiff.comp (contDiff_const.prodMk contDiff_id))
  let U_u : Set (Euc m) := embU ⁻¹' c.target
  have hUu_open : IsOpen U_u := (isOpen_extChartAt_target (I := I) x₀).preimage hembU_cd.continuous
  have h0_Uu : (0 : Euc m) ∈ U_u := by
    change c x₀ + L (0, 0) ∈ c.target
    rw [hL0, add_zero]
    exact hx₀_tgt
  let S₀ : Set (ℝ × Euc m) := univ ×ˢ U_u
  have hS₀_open : IsOpen S₀ := isOpen_univ.prod hUu_open
  have h00_S₀ : ((0 : ℝ), (0 : Euc m)) ∈ S₀ := ⟨mem_univ _, h0_Uu⟩
  let Φ_map : ℝ × Euc m → M := fun p ↦ φ p.1 (c.symm (embU p.2))
  have hslice_sm : ContMDiffOn 𝓘(ℝ, Euc m) I ∞ (fun u ↦ c.symm (embU u)) U_u :=
    (contMDiffOn_extChartAt_symm x₀).comp hembU_cd.contMDiff.contMDiffOn (mapsTo_preimage _ _)
  have hΦ_sm : ContMDiffOn 𝓘(ℝ, ℝ × Euc m) I ∞ Φ_map S₀ := by
    have hpair : ContMDiffOn 𝓘(ℝ, ℝ × Euc m) (𝓘(ℝ).prod I) ∞
        (fun p : ℝ × Euc m ↦ (p.1, c.symm (embU p.2))) S₀ :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hslice_sm.comp contDiff_snd.contMDiff.contMDiffOn fun _ hp ↦ (hp : _ ∈ S₀).2)
    exact hφ_sm.comp_contMDiffOn hpair
  have hΦ_md : MDifferentiableAt 𝓘(ℝ, ℝ × Euc m) I Φ_map (0, 0) :=
    (hΦ_sm.contMDiffAt (hS₀_open.mem_nhds h00_S₀)).mdifferentiableAt (by simp)
  have hdir1 : mfderiv 𝓘(ℝ, ℝ × Euc m) I Φ_map (0, 0) (1, 0) = X x₀ := by
    have h0_inv : c.symm (embU 0) = x₀ := by
      change c.symm (c x₀ + L (0, 0)) = x₀
      rw [hL0, add_zero]
      exact extChartAt_to_inv x₀
    have hcurve : (fun t : ℝ ↦ Φ_map (t, 0)) = fun t : ℝ ↦ φ t x₀ := by
      funext t
      change φ t (c.symm (embU 0)) = φ t x₀
      rw [h0_inv]
    have hic : HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ φ t x₀) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ 0 x₀))) :=
      TauCeti.isMIntegralCurve_globalFlow hX1 hc x₀ 0
    have hline : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × Euc m) (fun t : ℝ ↦ (t, (0 : Euc m))) 0
        (ContinuousLinearMap.inl ℝ ℝ (Euc m)) :=
      ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (0 : Euc m) (0 : ℝ))).hasMFDerivAt
    have hcomp : HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ Φ_map (t, 0)) 0
        ((mfderiv 𝓘(ℝ, ℝ × Euc m) I Φ_map (0, 0)).comp (ContinuousLinearMap.inl ℝ ℝ (Euc m))) :=
      hΦ_md.hasMFDerivAt.comp (0 : ℝ) hline
    have hcomp_eq : HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ φ t x₀) 0
        ((mfderiv 𝓘(ℝ, ℝ × Euc m) I Φ_map (0, 0)).comp (ContinuousLinearMap.inl ℝ ℝ (Euc m))) :=
      hcurve ▸ hcomp
    have huniq := hcomp_eq.mfderiv.symm.trans hic.mfderiv
    have h1 := DFunLike.congr_fun huniq (1 : ℝ)
    have hφ0 : φ 0 x₀ = x₀ := Flow.map_zero_apply _ _
    rw [hφ0] at h1
    exact h1.trans (one_smul ℝ (X x₀))
  have hdir2 : ∀ u : Euc m, mfderiv 𝓘(ℝ, ℝ × Euc m) I Φ_map (0, 0) (0, u) = L (0, u) := by
    intro u
    have hcurve : (fun w : Euc m ↦ Φ_map (0, w)) = fun w : Euc m ↦ c.symm (embU w) := by
      funext w
      change φ 0 (c.symm (embU w)) = c.symm (embU w)
      exact Flow.map_zero_apply _ _
    have hcsymm_md : MDifferentiableAt 𝓘(ℝ, E) I c.symm (c x₀) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target (I := I) x₀).mem_nhds hx₀_tgt)).mdifferentiableAt (by simp)
    have hemb_md : MDifferentiableAt 𝓘(ℝ, Euc m) 𝓘(ℝ, E) embU 0 :=
      (hembU_cd.differentiable (by simp) 0).mdifferentiableAt
    have hinr : HasMFDerivAt 𝓘(ℝ, Euc m) 𝓘(ℝ, ℝ × Euc m) (fun w : Euc m ↦ ((0 : ℝ), w)) 0
        (ContinuousLinearMap.inr ℝ ℝ (Euc m)) :=
      ((hasFDerivAt_const (0 : ℝ) (0 : Euc m)).prodMk
        (hasFDerivAt_id (x := (0 : Euc m)))).hasMFDerivAt
    have h1 := DFunLike.congr_fun (mfderiv_comp (0 : Euc m) hΦ_md hinr.mdifferentiableAt) u
    have h2 : (fun w : Euc m ↦ Φ_map (0, w)) = Φ_map ∘ fun w : Euc m ↦ ((0 : ℝ), w) := rfl
    rw [← h2, hcurve] at h1
    have hemb0 : embU 0 = c x₀ := by
      change c x₀ + L (0, 0) = c x₀
      rw [hL0, add_zero]
    have h3 := DFunLike.congr_fun
      (mfderiv_comp (0 : Euc m) (by simpa [hemb0] using hcsymm_md) hemb_md) u
    have h4 : mfderiv 𝓘(ℝ, Euc m) 𝓘(ℝ, E) embU 0 u = L (0, u) := by
      rw [mfderiv_eq_fderiv]
      have hd : HasFDerivAt embU (L.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ ℝ (Euc m))) 0 := by
        have h0 : HasFDerivAt (fun w : Euc m ↦ c x₀ + L (0, w))
            ((0 : Euc m →L[ℝ] E) + L.toContinuousLinearMap.comp
              ((0 : Euc m →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Euc m)))) 0 :=
          (hasFDerivAt_const (c x₀) (0 : Euc m)).add
            (L.hasFDerivAt.comp (0 : Euc m)
              ((hasFDerivAt_const (0 : ℝ) (0 : Euc m)).prodMk
                (hasFDerivAt_id (0 : Euc m))))
        convert h0 using 2
        ext w; simp
      rw [hd.fderiv]
      rfl
    have h5 : mfderiv 𝓘(ℝ, E) I c.symm (embU 0) (L (0, u)) = L (0, u) := by
      rw [hemb0]
      have hcomp_id : mfderiv 𝓘(ℝ, E) I c.symm (c x₀) (mfderiv I 𝓘(ℝ, E) c x₀ (L (0, u))) =
          mfderiv I I (c.symm ∘ c) x₀ (L (0, u)) := by
        have hcomp := mfderiv_comp x₀ hcsymm_md
          (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x₀))
        exact (DFunLike.congr_fun hcomp (L (0, u))).symm
      have hev_id : (c.symm ∘ c) =ᶠ[𝓝 x₀] id :=
        eventually_of_mem (extChartAt_source_mem_nhds (I := I) x₀) fun z hz ↦ c.left_inv hz
      have hmf_id : mfderiv I I (c.symm ∘ c) x₀ = mfderiv I I id x₀ := hev_id.mfderiv_eq
      have hc_id : mfderiv I 𝓘(ℝ, E) c x₀ (L (0, u)) = L (0, u) := by
        have h := TauCeti.mfderiv_extChartAt_eq_id (I := I) x₀
        exact DFunLike.congr_fun h (L (0, u))
      rw [hc_id] at hcomp_id
      exact hcomp_id.trans (by rw [hmf_id, mfderiv_id]; rfl)
    rw [hinr.mfderiv] at h1
    have h3' : mfderiv 𝓘(ℝ, Euc m) I (c.symm ∘ embU) 0 u =
        mfderiv 𝓘(ℝ, E) I c.symm (embU 0) (mfderiv 𝓘(ℝ, Euc m) 𝓘(ℝ, E) embU 0 u) := h3
    exact h1.symm.trans (h3'.trans (by rw [h4, h5]))
  have hmf_eq : (L.toContinuousLinearMap :
      TangentSpace 𝓘(ℝ, ℝ × Euc m) ((0 : ℝ), (0 : Euc m)) →L[ℝ]
        TangentSpace I (Φ_map (0, 0))) = mfderiv 𝓘(ℝ, ℝ × Euc m) I Φ_map (0, 0) := by
    let DΦ : (ℝ × Euc m) →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × Euc m) I Φ_map (0, 0)
    change (L.toContinuousLinearMap : (ℝ × Euc m) →L[ℝ] E) = DΦ
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨t, u⟩
    have hsplit : ((t, u) : ℝ × Euc m) = t • (1, 0) + (0, u) := by ext <;> simp
    have hd1 : DΦ (1, 0) = (X x₀ : E) := hdir1
    have hd2 : DΦ (0, u) = L (0, u) := hdir2 u
    calc L.toContinuousLinearMap (t, u)
        = L (t, u) := rfl
      _ = L (t • (1, 0) + (0, u)) := congrArg L hsplit
      _ = t • L (1, 0) + L (0, u) := by rw [map_add, map_smul]
      _ = t • DΦ (1, 0) + DΦ (0, u) := by rw [hL10, hd1, hd2]
      _ = DΦ (t • (1, 0) + (0, u)) := by rw [map_add, map_smul]
      _ = DΦ (t, u) := congrArg DΦ hsplit.symm
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × Euc m) I ∞ Φ_map (0, 0) :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hΦ_sm hS₀_open h00_S₀
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × Euc m)) (x := ((0 : ℝ), (0 : Euc m))))
      (by simp) hmf_eq
  let Θ := hloc.localInverse
  let ψ : OpenPartialHomeomorph M (ℝ × Euc m) := Θ.toOpenPartialHomeomorph
  have h00_Θ : ((0 : ℝ), (0 : Euc m)) ∈ Θ.target := hloc.localInverse_mem_target
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 Θ.open_target (0, 0) h00_Θ
  let R : ℝ := r / 4
  have hR_pos : 0 < R := by positivity
  refine ⟨R, ψ, hR_pos, Θ.contMDiffOn_toFun, Θ.contMDiffOn_invFun, ?_, ?_⟩
  · intro p hp
    rw [Manifold.mem_euclidClosedBall_iff] at hp
    change p ∈ Θ.target
    refine hr_sub ?_
    rw [Metric.mem_ball, dist_eq_norm, Prod.mk_zero_zero, sub_zero, Prod.norm_def,
      Real.norm_eq_abs, max_lt_iff]
    have h1 : |p.1| ≤ 2 * R := by
      have := sq_le_sq.1 ((le_add_of_nonneg_right (sq_nonneg _)).trans hp)
      rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * R)] at this
    have h2 : ‖p.2‖ ≤ 2 * R := by
      have := sq_le_sq.1 ((le_add_of_nonneg_left (sq_nonneg _)).trans hp)
      rwa [abs_of_nonneg (norm_nonneg p.2), abs_of_nonneg (by positivity : 0 ≤ 2 * R)] at this
    exact ⟨by dsimp [R] at h1; linarith, by dsimp [R] at h2; linarith⟩
  · intro y hy
    let p : ℝ × Euc m := ψ y
    have hy_Θ : y ∈ Θ.source := hy
    have hp_tgt : p ∈ Θ.target := ψ.map_source hy
    have hy_eq : y = Φ_map p := (hloc.localInverse_right_inv hy_Θ).symm
    let γ : ℝ → ℝ × Euc m := fun s ↦ (p.1 + s, p.2)
    have hγ_nhds : ∀ᶠ s : ℝ in 𝓝 0, γ s ∈ Θ.target :=
      ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt.preimage_mem_nhds
        (Θ.open_target.mem_nhds (by simpa [γ] using hp_tgt))
    have hψ_curve : (fun s : ℝ ↦ ψ (φ s y)) =ᶠ[𝓝 0] γ := by
      filter_upwards [hγ_nhds] with s hs
      have hz_src : ψ.symm (γ s) ∈ Θ.source := ψ.map_target hs
      have hflow_eq : φ s y = Φ_map (γ s) := by
        rw [hy_eq]
        change φ s (φ p.1 (c.symm (embU p.2))) = φ (p.1 + s) (c.symm (embU p.2))
        rw [add_comm, Flow.map_add]
      have hΦ_z : Φ_map (γ s) = ψ.symm (γ s) := by
        calc Φ_map (γ s) = Φ_map (ψ (ψ.symm (γ s))) := congrArg Φ_map (ψ.right_inv hs).symm
          _ = ψ.symm (γ s) := hloc.localInverse_right_inv hz_src
      rw [hflow_eq, hΦ_z]
      exact ψ.right_inv hs
    have hψ_md : MDifferentiableAt I 𝓘(ℝ, ℝ × Euc m) ψ y :=
      (Θ.contMDiffOn_toFun.contMDiffAt (ψ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hic : HasMFDerivAt 𝓘(ℝ) I (fun s : ℝ ↦ φ s y) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ 0 y))) :=
      TauCeti.isMIntegralCurve_globalFlow hX1 hc y 0
    have hφ0 : φ 0 y = y := Flow.map_zero_apply _ _
    have hψ_md0 : MDifferentiableAt I 𝓘(ℝ, ℝ × Euc m) ψ (φ 0 y) := by
      rw [hφ0]
      exact hψ_md
    have hcomp : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × Euc m) (ψ ∘ fun s : ℝ ↦ φ s y) 0
        ((mfderiv I 𝓘(ℝ, ℝ × Euc m) ψ (φ 0 y)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ 0 y)))) :=
      hψ_md0.hasMFDerivAt.comp (0 : ℝ) hic
    have hγ_deriv : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × Euc m) γ 0
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Euc m)) :=
      (((hasFDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasFDerivAt_const p.2 (0 : ℝ))).hasMFDerivAt
    have hψ_deriv := hγ_deriv.congr_of_eventuallyEq hψ_curve
    have huniq := hcomp.mfderiv.symm.trans hψ_deriv.mfderiv
    have h1 := DFunLike.congr_fun huniq (1 : ℝ)
    rw [hφ0] at h1
    have h1_lhs : ((mfderiv I 𝓘(ℝ, ℝ × Euc m) ψ y).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X y))) (1 : ℝ) =
        mfderiv I 𝓘(ℝ, ℝ × Euc m) ψ y (X y) := by
      change mfderiv I 𝓘(ℝ, ℝ × Euc m) ψ y ((1 : ℝ) • X y) = _
      rw [one_smul]
    have h1_rhs : ((tangentSpaceCast 𝓘(ℝ, ℝ × Euc m) (γ 0) (ψ y)).toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Euc m))) (1 : ℝ) = (1, 0) := rfl
    exact h1_lhs.symm.trans (h1.trans h1_rhs)

end FlowBox

end Papers.arxiv_2609_05958
