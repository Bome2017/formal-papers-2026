module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ge, "Unbounded mean convex domains in
   Euclidean space", arXiv:2605.16802, https://arxiv.org/abs/2605.16802. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16802.BoundaryGeometry
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Separation.Regular

/-!
# Boundary Components, Variations, and Global Segment Separation

This module develops under standard Lean axioms the connected components of `frontier X` for a
Euclidean `C^2` boundary domain `X`, local inverse-function-theorem graph charts and `C^2` curves
with prescribed tangential velocity and normal acceleration, first and second variation tests at
boundary-pair minimizers, global open-segment separation via Urysohn-Poincaré integration, the
inward-pointing endpoint inequality, and the dimension lower bound `2 ≤ n` for connected unbounded
domains with disconnected boundary.

## Main declarations

* `Papers.arxiv_2605_16802.IsBoundaryComponent`:
  connected components of `frontier X` and their topological openness/closedness properties.
* `Papers.arxiv_2605_16802.exists_c2_boundary_curve`,
  `Papers.arxiv_2605_16802.deriv_deriv_comp_c2_curves_eq_prodSubmanifoldHessian`,
  `Papers.arxiv_2605_16802.prodSubmanifoldHessian_congr_on`:
  local `C^2` boundary curves and extension-independence of the product submanifold Hessian.
* `Papers.arxiv_2605_16802.firstVariation_left_eq_zero_of_isMinOn`,
  `Papers.arxiv_2605_16802.firstVariation_right_eq_zero_of_isMinOn`,
  `Papers.arxiv_2605_16802.prodSubmanifoldHessian_nonneg_of_isMinOn`:
  first and second variation tests on `S × (frontier X \ S)`.
* `Papers.arxiv_2605_16802.openSegment_subset_of_disjoint_frontier`,
  `Papers.arxiv_2605_16802.segment_subset_closure_of_openSegment_subset`,
  `Papers.arxiv_2605_16802.inner_sub_outwardUnitNormal_nonpos`,
  `Papers.arxiv_2605_16802.two_le_dim_of_unbounded_disconnected_frontier`:
  global segment containment in `X`, inward-pointing endpoint condition, and `2 ≤ n` lower bound.

## Source correspondence

* `MC.tex` (`arXiv:2605.16802`):
  Section 0 (`2 ≤ n` dimension remark on disconnected boundaries of unbounded domains) and
  Section 1 (connected boundary components `Σ` and `B = ∂X \ Σ`,
  first variation, and `\label{lem:Hessofr}` second-variation test).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16802

open Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff Gradient InnerProductSpace Manifold Pointwise

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### Local `C^2` Graph Charts and Boundary Components -/

private lemma exists_local_c2_ift_homeomorph {n : ℕ} {X U : Set Euc[n]} {φ : Euc[n] → ℝ}
    {x : Euc[n]} (hx : x ∈ frontier X) (hdef : IsLocalC2Defining X U φ x) :
    ∃ ph : OpenPartialHomeomorph (WithLp 2 (ℝ × tangentSpace X x))
        (WithLp 2 (ℝ × tangentSpace X x)),
      (0 : WithLp 2 (ℝ × tangentSpace X x)) ∈ ph.source ∧
      (0 : WithLp 2 (ℝ × tangentSpace X x)) ∈ ph.target ∧
      ph.symm 0 = 0 ∧
      (∀ p, ph p = WithLp.toLp 2
        (φ (x + ((WithLp.ofLp p).2 : Euc[n]) + (WithLp.ofLp p).1 • outwardUnitNormal X x),
          (WithLp.ofLp p).2)) ∧
      let g : tangentSpace X x → ℝ :=
        fun u ↦ (WithLp.ofLp (ph.symm (WithLp.toLp 2 ((0 : ℝ), u)))).1
      ContDiffAt ℝ 2 g 0 ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 := by
  rcases isLocalC2Defining_iff.mp hdef with ⟨hU, hxU, hφcd, -, hφfr, hgx⟩
  let K := tangentSpace X x
  let ν₀ := outwardUnitNormal X x
  have hνeq : ν₀ = ‖gradient φ x‖⁻¹ • gradient φ x := outwardUnitNormal_eq_unitGrad hx hdef
  have hc_pos : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hgx
  let c : ℝ := ‖gradient φ x‖
  have hν₀_norm : ‖ν₀‖ = 1 := by
    rw [hνeq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
      inv_mul_cancel₀ hc_pos.ne']
  let emb : WithLp 2 (ℝ × K) → Euc[n] :=
    fun p ↦ x + ((WithLp.ofLp p).2 : Euc[n]) + (WithLp.ofLp p).1 • ν₀
  have hemb0 : emb 0 = x := by simp [emb]
  have hemb_cd : ContDiff ℝ ∞ emb :=
    (contDiff_const.add (K.subtypeL.contDiff.comp (WithLp.sndL 2 ℝ ℝ K).contDiff)).add
      ((WithLp.fstL 2 ℝ ℝ K).contDiff.smul contDiff_const)
  have hemb_deriv : ∀ z : WithLp 2 (ℝ × K), HasFDerivAt emb
      (K.subtypeL.comp (WithLp.sndL 2 ℝ ℝ K) + (WithLp.fstL 2 ℝ ℝ K).smulRight ν₀) z := fun z ↦
    ((K.subtypeL.hasFDerivAt.comp z (WithLp.sndL 2 ℝ ℝ K).hasFDerivAt).const_add x).add
      ((WithLp.fstL 2 ℝ ℝ K).hasFDerivAt.smul_const ν₀)
  let ψ : WithLp 2 (ℝ × K) → ℝ := fun p ↦ φ (emb p)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hemb0, (hφfr x hxU).mp hx]
  have hψ_cd0 : ContDiffAt ℝ 2 ψ 0 :=
    (hemb0 ▸ hφcd.contDiffAt (hU.mem_nhds hxU)).comp 0 (hemb_cd.contDiffAt.of_le (by norm_num))
  have hψ_deriv0 : HasFDerivAt ψ (c • WithLp.fstL 2 ℝ ℝ K) 0 := by
    have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (emb 0) :=
      hemb0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp
        (((hφcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasGradientAt)
    refine (hφ_at.comp 0 (hemb_deriv 0)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, WithLp.fstL_apply, WithLp.sndL_apply, Submodule.subtypeL_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]
    have hgrad_eq : gradient φ x = c • ν₀ := by
      rw [hνeq, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    have hu_orth : ⟪gradient φ x, (v.snd : Euc[n])⟫_ℝ = 0 := by
      rw [hgrad_eq, real_inner_smul_left, mem_tangentSpace_iff.mp v.snd.2, mul_zero]
    have hν_norm : ⟪gradient φ x, ν₀⟫_ℝ = c := by
      rw [hgrad_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm, one_pow, mul_one]
    rw [hu_orth, hν_norm, zero_add, mul_comm]
  let F : WithLp 2 (ℝ × K) → WithLp 2 (ℝ × K) := fun p ↦ WithLp.toLp 2 (ψ p, (WithLp.ofLp p).2)
  have hF0 : F 0 = 0 := WithLp.ofLp_injective 2 (Prod.ext hψ0 rfl)
  have hF_cd0 : ContDiffAt ℝ 2 F 0 :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ K).symm.contDiff.contDiffAt.of_le le_top).comp
      0 (hψ_cd0.prodMk ((WithLp.sndL 2 ℝ ℝ K).contDiff.contDiffAt.of_le le_top))
  let L : WithLp 2 (ℝ × K) ≃L[ℝ] WithLp 2 (ℝ × K) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ K).trans <|
      (ContinuousLinearEquiv.prodCongr
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc_pos.ne'))
        (ContinuousLinearEquiv.refl ℝ K)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ K).symm
  have hF_deriv0 : HasFDerivAt F (L : WithLp 2 (ℝ × K) →L[ℝ] WithLp 2 (ℝ × K)) 0 := by
    have hpair := hψ_deriv0.prodMk (WithLp.sndL 2 ℝ ℝ K).hasFDerivAt
    refine ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ K).symm.hasFDerivAt.comp 0 hpair).congr_fderiv
      ?_
    ext v; exact WithLp.ofLp_injective 2 (Prod.ext (by simp [L]) (by simp [L]))
  have h2_ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let ph := hF_cd0.toOpenPartialHomeomorph F hF_deriv0 h2_ne
  have h0src : (0 : WithLp 2 (ℝ × K)) ∈ ph.source :=
    hF_cd0.mem_toOpenPartialHomeomorph_source hF_deriv0 h2_ne
  have h0tgt : (0 : WithLp 2 (ℝ × K)) ∈ ph.target := by
    simpa [hF0] using hF_cd0.image_mem_toOpenPartialHomeomorph_target hF_deriv0 h2_ne
  have hsymm0 : ph.symm 0 = 0 := by
    simpa [hF0, ContDiffAt.localInverse, HasStrictFDerivAt.localInverse_def, ph,
      ContDiffAt.toOpenPartialHomeomorph] using hF_cd0.localInverse_apply_image hF_deriv0 h2_ne
  have hsymm_cd0 : ContDiffAt ℝ 2 ph.symm 0 := by
    simpa [hF0, ContDiffAt.localInverse, HasStrictFDerivAt.localInverse_def, ph,
      ContDiffAt.toOpenPartialHomeomorph] using hF_cd0.to_localInverse hF_deriv0 h2_ne
  let inc : K → WithLp 2 (ℝ × K) := fun u ↦ WithLp.toLp 2 ((0 : ℝ), u)
  have hinc0 : inc 0 = 0 := rfl
  have hinc_cd : ContDiff ℝ ∞ inc :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ K).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id)
  let g : K → ℝ := fun u ↦ (WithLp.ofLp (ph.symm (inc u))).1
  have hg_cd0 : ContDiffAt ℝ 2 g 0 :=
    ((WithLp.fstL 2 ℝ ℝ K).contDiff.contDiffAt.of_le le_top).comp 0
      ((hinc0 ▸ hsymm_cd0).comp 0 (hinc_cd.contDiffAt.of_le (by simp)))
  have hg0 : g 0 = 0 := by change (WithLp.ofLp (ph.symm 0)).1 = 0; rw [hsymm0]; rfl
  have hg_fderiv0 : fderiv ℝ g 0 = 0 := by
    have hF_strict := hF_cd0.hasStrictFDerivAt hF_deriv0 h2_ne
    have hsymm_deriv :
        HasFDerivAt ph.symm (L.symm : WithLp 2 (ℝ × K) →L[ℝ] WithLp 2 (ℝ × K)) 0 := by
      simpa [hF0, HasStrictFDerivAt.localInverse_def, ph, ContDiffAt.toOpenPartialHomeomorph]
        using hF_strict.to_localInverse.hasFDerivAt
    have hinc_deriv : HasFDerivAt inc
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ K).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ ℝ K)) 0 :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ K).symm.hasFDerivAt.comp 0
        (ContinuousLinearMap.inr ℝ ℝ K).hasFDerivAt
    have htot := (WithLp.fstL 2 ℝ ℝ K).hasFDerivAt.comp 0
      ((hinc0 ▸ hsymm_deriv).comp 0 hinc_deriv)
    change fderiv ℝ ((WithLp.fstL 2 ℝ ℝ K) ∘ ph.symm ∘ inc) 0 = 0
    rw [htot.fderiv]; ext v; simp [L]
  exact ⟨ph, h0src, h0tgt, hsymm0, fun p ↦ rfl, hg_cd0, hg0, hg_fderiv0⟩

private lemma exists_local_c2_graph_chart {n : ℕ} {X U : Set Euc[n]} {φ : Euc[n] → ℝ} {x : Euc[n]}
    (hx : x ∈ frontier X) (hdef : IsLocalC2Defining X U φ x) :
    ∃ (g : tangentSpace X x → ℝ) (W : Set Euc[n]),
      ContDiffAt ℝ 2 g 0 ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      IsOpen W ∧ x ∈ W ∧ IsConnected (W ∩ frontier X) ∧
      (∀ᶠ u : tangentSpace X x in 𝓝 0,
        x + (u : Euc[n]) + g u • outwardUnitNormal X x ∈ W ∩ frontier X) := by
  rcases isLocalC2Defining_iff.mp hdef with ⟨hU, hxU, -, -, hφfr, hgx⟩
  rcases exists_local_c2_ift_homeomorph hx hdef with
    ⟨ph, h0src, h0tgt, hsymm0, hph_eq, hg_cd0, hg0, hg_fderiv0⟩
  let K := tangentSpace X x
  let ν₀ := outwardUnitNormal X x
  have hc_pos : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hgx
  have hν₀_norm : ‖ν₀‖ = 1 := by
    change ‖outwardUnitNormal X x‖ = 1
    rw [outwardUnitNormal_eq_unitGrad hx hdef, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc_pos), inv_mul_cancel₀ hc_pos.ne']
  let emb : WithLp 2 (ℝ × K) → Euc[n] :=
    fun p ↦ x + ((WithLp.ofLp p).2 : Euc[n]) + (WithLp.ofLp p).1 • ν₀
  have hemb0 : emb 0 = x := by simp [emb]
  have hemb_cont : Continuous emb :=
    (continuous_const.add (K.subtypeL.continuous.comp (WithLp.sndL 2 ℝ ℝ K).continuous)).add
      ((WithLp.fstL 2 ℝ ℝ K).continuous.smul continuous_const)
  have h0_preU : (0 : WithLp 2 (ℝ × K)) ∈ emb ⁻¹' U := by simpa [hemb0] using hxU
  have hph0 : ph 0 = 0 := by
    rw [hph_eq 0]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp [(hφfr x hxU).mp hx]) rfl)
  let inc : K → WithLp 2 (ℝ × K) := fun u ↦ WithLp.toLp 2 ((0 : ℝ), u)
  have hinc0 : inc 0 = 0 := rfl
  have hinc_cont : Continuous inc :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ K).symm.continuous.comp
      (continuous_const.prodMk continuous_id)
  let g : K → ℝ := fun u ↦ (WithLp.ofLp (ph.symm (inc u))).1
  have hproj_orth : ∀ w : Euc[n], tangentialProj X x w ∈ K := fun w ↦ by
    rw [mem_tangentSpace_iff, tangentialProj_apply, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show outwardUnitNormal X x = ν₀ from rfl, hν₀_norm,
      one_pow, mul_one, sub_self]
  let proj' : Euc[n] → WithLp 2 (ℝ × K) :=
    fun y ↦ WithLp.toLp 2 (⟪ν₀, y - x⟫_ℝ, ⟨tangentialProj X x (y - x), hproj_orth (y - x)⟩)
  have hproj'_cont : Continuous proj' :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ K).symm.continuous.comp
      ((continuous_const.inner (continuous_id.sub continuous_const)).prodMk
        (Continuous.subtype_mk
          ((tangentialProj X x).continuous.comp (continuous_id.sub continuous_const)) _))
  have hproj'_emb : ∀ p : WithLp 2 (ℝ × K), proj' (emb p) = p := fun p ↦ by
    have hsub : emb p - x = ((WithLp.ofLp p).2 : Euc[n]) + (WithLp.ofLp p).1 • ν₀ := by
      dsimp [emb]; abel
    have h1 : ⟪ν₀, emb p - x⟫_ℝ = (WithLp.ofLp p).1 := by
      rw [hsub, inner_add_right, mem_tangentSpace_iff.mp (WithLp.ofLp p).2.2, zero_add,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hν₀_norm, one_pow, mul_one]
    have h2 : tangentialProj X x (emb p - x) = ((WithLp.ofLp p).2 : Euc[n]) := by
      rw [hsub, map_add, tangentialProj_eq_self_of_mem_tangentSpace (WithLp.ofLp p).2.2,
        map_smul, tangentialProj_apply, real_inner_self_eq_norm_sq,
        show outwardUnitNormal X x = ν₀ from rfl, hν₀_norm, one_pow, one_smul, sub_self,
        smul_zero, add_zero]
    exact WithLp.ofLp_injective 2 (Prod.ext h1 (Subtype.ext h2))
  have hemb_proj' : ∀ y : Euc[n], emb (proj' y) = y := fun y ↦ by
    dsimp [emb, proj']; rw [tangentialProj_apply]; abel
  have hop_src : IsOpen (ph.source ∩ (emb ⁻¹' U)) :=
    ph.open_source.inter (hU.preimage hemb_cont)
  have h0_srcU : (0 : WithLp 2 (ℝ × K)) ∈ ph.source ∩ (emb ⁻¹' U) := ⟨h0src, h0_preU⟩
  have hop_K : IsOpen (inc ⁻¹' (ph.target ∩ (ph.symm ⁻¹' (ph.source ∩ (emb ⁻¹' U))))) :=
    (ph.symm.isOpen_inter_preimage hop_src).preimage hinc_cont
  rcases Metric.isOpen_iff.mp hop_K 0 ⟨h0tgt, by simpa [hinc0, hsymm0] using h0_srcU⟩ with
    ⟨b, hb_pos, hb_sub⟩
  let V_tgt : Set (WithLp 2 (ℝ × K)) :=
    ph.target ∩ (ph.symm ⁻¹' (ph.source ∩ (emb ⁻¹' U))) ∩ {w | (WithLp.ofLp w).2 ∈ ball (0 : K) b}
  have hS_src_open : IsOpen (ph.source ∩ (ph ⁻¹' V_tgt)) :=
    ph.isOpen_inter_preimage ((ph.symm.isOpen_inter_preimage hop_src).inter
      (isOpen_ball.preimage (WithLp.sndL 2 ℝ ℝ K).continuous))
  let W : Set Euc[n] := U ∩ (proj' ⁻¹' (ph.source ∩ (ph ⁻¹' V_tgt)))
  have hW_open : IsOpen W := hU.inter (hS_src_open.preimage hproj'_cont)
  have hxW : x ∈ W := ⟨hxU, by
    have hproj'_x : proj' x = 0 := by simpa [hemb0] using hproj'_emb 0
    rw [mem_preimage, hproj'_x]
    refine ⟨h0src, ?_⟩
    change ph 0 ∈ V_tgt
    rw [hph0]
    exact ⟨⟨h0tgt, by simpa [hsymm0] using h0_srcU⟩, by simp [hb_pos]⟩⟩
  let Φ : K → Euc[n] := fun u ↦ x + (u : Euc[n]) + g u • ν₀
  have hΦ_contOn : ContinuousOn Φ (ball (0 : K) b) := by
    have hg_contOn : ContinuousOn g (ball (0 : K) b) := fun u hu ↦
      ((WithLp.fstL 2 ℝ ℝ K).continuous.continuousAt.comp
        ((ph.symm.continuousAt (hb_sub hu).1).comp
          hinc_cont.continuousAt)).continuousWithinAt
    exact (continuousOn_const.add K.subtypeL.continuous.continuousOn).add
      (hg_contOn.smul continuousOn_const)
  have hΦ_eq_emb : ∀ u ∈ ball (0 : K) b, Φ u = emb (ph.symm (inc u)) := fun u hu ↦ by
    have hrt : ph (ph.symm (inc u)) = inc u := ph.right_inv (hb_sub hu).1
    rw [hph_eq] at hrt
    have hsnd : (WithLp.ofLp (ph.symm (inc u))).2 = u :=
      congrArg (fun w : WithLp 2 (ℝ × K) ↦ (WithLp.ofLp w).2) hrt
    have hpt : ph.symm (inc u) = WithLp.toLp 2 (g u, u) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl hsnd)
    simp [Φ, emb, hpt]
  have hW_fr_eq : W ∩ frontier X = Φ '' ball (0 : K) b := by
    ext y; constructor
    · rintro ⟨⟨hyU, hyS⟩, hyfr⟩
      let p := proj' y
      have hp_eq : emb p = y := hemb_proj' y
      have hφp : φ (emb p) = 0 := by rw [hp_eq]; exact (hφfr y hyU).mp hyfr
      let u : K := (WithLp.ofLp p).2
      have hu_ball : u ∈ ball (0 : K) b := by
        have hmem : (WithLp.ofLp (ph p)).2 ∈ ball (0 : K) b := hyS.2.2
        rwa [hph_eq p] at hmem
      have hFp : ph p = inc u := by rw [hph_eq]; exact WithLp.ofLp_injective 2 (Prod.ext hφp rfl)
      have hsymm_u : ph.symm (inc u) = p := by rw [← hFp]; exact ph.left_inv hyS.1
      exact ⟨u, hu_ball, by rw [hΦ_eq_emb u hu_ball, hsymm_u, hp_eq]⟩
    · rintro ⟨u, hu_ball, rfl⟩
      have hu_tgt : inc u ∈ ph.target := (hb_sub hu_ball).1
      have hu_srcU : ph.symm (inc u) ∈ ph.source ∩ (emb ⁻¹' U) := (hb_sub hu_ball).2
      have hrt : ph (ph.symm (inc u)) = inc u := ph.right_inv hu_tgt
      have hrt' := hrt; rw [hph_eq] at hrt'
      rw [hΦ_eq_emb u hu_ball]
      have hφ0 : φ (emb (ph.symm (inc u))) = 0 :=
        congrArg (fun w : WithLp 2 (ℝ × K) ↦ (WithLp.ofLp w).1) hrt'
      refine ⟨⟨hu_srcU.2, ?_⟩, (hφfr _ hu_srcU.2).mpr hφ0⟩
      rw [mem_preimage, hproj'_emb]
      refine ⟨hu_srcU.1, ?_⟩
      change ph (ph.symm (inc u)) ∈ V_tgt
      rw [hrt]
      exact ⟨⟨hu_tgt, hu_srcU⟩, hu_ball⟩
  have hconn : IsConnected (W ∩ frontier X) := by
    rw [hW_fr_eq]
    exact (convex_ball (0 : K) b).isConnected ⟨0, mem_ball_self hb_pos⟩ |>.image Φ hΦ_contOn
  refine ⟨g, W, hg_cd0, hg0, hg_fderiv0, hW_open, hxW, hconn, ?_⟩
  filter_upwards [ball_mem_nhds (0 : K) hb_pos] with u hu
  rw [hW_fr_eq]; exact ⟨u, hu, rfl⟩

/-- `S` is a connected component of the boundary `frontier X` of `X ⊆ ℝⁿ`. -/
def IsBoundaryComponent {n : ℕ} (X S : Set Euc[n]) : Prop :=
  ∃ p ∈ frontier X, S = connectedComponentIn (frontier X) p

/-- Unfolding lemma for `IsBoundaryComponent`. -/
lemma isBoundaryComponent_def {n : ℕ} (X S : Set Euc[n]) :
    IsBoundaryComponent X S = (∃ p ∈ frontier X, S = connectedComponentIn (frontier X) p) := by rfl

/-- Characterization of `IsBoundaryComponent`. -/
@[simp, grind =]
lemma isBoundaryComponent_iff {n : ℕ} {X S : Set Euc[n]} :
    IsBoundaryComponent X S ↔ ∃ p ∈ frontier X, S = connectedComponentIn (frontier X) p := by rfl

/-- Every boundary component `S` of `X` is contained in `frontier X`. -/
theorem IsBoundaryComponent.subset_frontier {n : ℕ} {X S : Set Euc[n]}
    (hS : IsBoundaryComponent X S) : S ⊆ frontier X := by
  rcases hS with ⟨p, -, rfl⟩; exact connectedComponentIn_subset (frontier X) p

/-- Every boundary component `S` of `X` is nonempty. -/
theorem IsBoundaryComponent.nonempty {n : ℕ} {X S : Set Euc[n]}
    (hS : IsBoundaryComponent X S) : S.Nonempty := by
  rcases hS with ⟨p, hp, rfl⟩; exact ⟨p, mem_connectedComponentIn hp⟩

/-- Every boundary component `S` of `X` is connected. -/
theorem IsBoundaryComponent.isConnected {n : ℕ} {X S : Set Euc[n]}
    (hS : IsBoundaryComponent X S) : IsConnected S := by
  rcases hS with ⟨p, hp, rfl⟩; exact isConnected_connectedComponentIn_iff.mpr hp

/-- Every boundary component `S` of `X` is closed in `ℝⁿ`. -/
theorem IsBoundaryComponent.isClosed {n : ℕ} {X S : Set Euc[n]}
    (hS : IsBoundaryComponent X S) : IsClosed S := by
  rcases hS with ⟨p, hp, rfl⟩
  refine closure_subset_iff_isClosed.mp ?_
  have hcl_sub : closure (connectedComponentIn (frontier X) p) ⊆ frontier X :=
    closure_minimal (connectedComponentIn_subset (frontier X) p) isClosed_frontier
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hp)) hcl_sub

/-- At every point `x ∈ S` of a boundary component of a `C^2` boundary domain `X`, there is an
ambient open neighborhood `W` of `x` with `W ∩ frontier X ⊆ S`. -/
theorem IsBoundaryComponent.isOpen_inter_of_mem {n : ℕ} {X S : Set Euc[n]}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S) {x : Euc[n]} (hx : x ∈ S) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ∩ frontier X ⊆ S := by
  have hxfr : x ∈ frontier X := hS.subset_frontier hx
  rcases (hasC2Boundary_iff.mp hX).2 x hxfr with ⟨U, φ, hdef⟩
  rcases exists_local_c2_graph_chart hxfr hdef with ⟨_, W, -, -, -, hW_open, hxW, hW_conn, -⟩
  rcases hS with ⟨p, -, rfl⟩
  rw [connectedComponentIn_eq hx]
  exact ⟨W, hW_open, hxW,
    hW_conn.isPreconnected.subset_connectedComponentIn ⟨hxW, hxfr⟩ inter_subset_right⟩

/-- For any boundary component `S` of a `C^2` boundary domain `X`, the complementary boundary
union `frontier X \ S` is closed in `ℝⁿ`. -/
theorem IsBoundaryComponent.isClosed_diff {n : ℕ} {X S : Set Euc[n]}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S) :
    IsClosed (frontier X \ S) := by
  classical
  choose W hW_open hxW hW_sub using fun x (hx : x ∈ S) ↦ hS.isOpen_inter_of_mem hX hx
  let O : Set Euc[n] := ⋃ (p : S), W p.1 p.2
  have hO_open : IsOpen O := isOpen_iUnion fun p ↦ hW_open p.1 p.2
  have heq : frontier X \ S = frontier X ∩ Oᶜ := by
    ext y; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, O, mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨hyfr, hynot⟩ ↦ ⟨hyfr, fun ⟨x, hx, hyW⟩ ↦ hynot (hW_sub x hx ⟨hyW, hyfr⟩)⟩,
      fun ⟨hyfr, hynot⟩ ↦ ⟨hyfr, fun hyS ↦ hynot ⟨y, hyS, hxW y hyS⟩⟩⟩
  rw [heq]; exact isClosed_frontier.inter hO_open.isClosed_compl

/-- If `frontier X` is not preconnected, then for any boundary component `S` of `X`, the remaining
boundary `frontier X \ S` is nonempty. -/
theorem IsBoundaryComponent.nonempty_diff_of_not_isPreconnected {n : ℕ} {X S : Set Euc[n]}
    (hS : IsBoundaryComponent X S) (hnot : ¬ IsPreconnected (frontier X)) :
    (frontier X \ S).Nonempty := by
  by_contra hnone
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hnone
  exact hnot ((Subset.antisymm hnone hS.subset_frontier) ▸ hS.isConnected.isPreconnected)

/-! ### Local `C^2` Curves and First/Second Variation Tests -/

private lemma hasDerivAt_deriv_comp_c2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {α : ℝ → E} {x v a : E}
    (hf : ContDiffAt ℝ 2 f x) (hα_cd : ContDiffAt ℝ 2 α 0)
    (hα0 : α 0 = x) (hα' : HasDerivAt α v 0) (hα'' : HasDerivAt (deriv α) a 0) :
    HasDerivAt (deriv (f ∘ α))
      (fderiv ℝ (fderiv ℝ f) x v v + fderiv ℝ f x a) 0 := by
  have hf_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
    (hf.eventually (by norm_num)).mp
      (Filter.Eventually.of_forall fun z hz ↦ hz.differentiableAt (by norm_num))
  have hα_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ α s :=
    (hα_cd.eventually (by norm_num)).mp
      (Filter.Eventually.of_forall fun s hs ↦ hs.differentiableAt (by norm_num))
  have hd_ev : deriv (f ∘ α) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ (fderiv ℝ f (α s)) (deriv α s) := by
    filter_upwards [hα'.continuousAt.eventually (hα0 ▸ hf_ev), hα_ev] with s hfs hαs
    exact (hfs.hasFDerivAt.comp_hasDerivAt s hαs.hasDerivAt).deriv
  have hdf_d : HasDerivAt (fun s ↦ fderiv ℝ f (α s)) (fderiv ℝ (fderiv ℝ f) x v) 0 := by
    have hfd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (α 0) :=
      hα0.symm ▸ ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    exact hfd2.comp_hasDerivAt 0 hα'
  have hclm : HasDerivAt (fun s ↦ (fderiv ℝ f (α s)) (deriv α s))
      (fderiv ℝ (fderiv ℝ f) x v (deriv α 0) + fderiv ℝ f (α 0) a) 0 :=
    hdf_d.clm_apply hα''
  rw [hα'.deriv, hα0] at hclm
  exact hclm.congr_of_eventuallyEq hd_ev

/-- Existence of a local `C^2` curve in `S ⊆ frontier X` (where `S` agrees locally with
`frontier X` near `x`) with prescribed initial point `x`, tangent velocity `v ∈ tangentSpace X x`,
and initial acceleration `-secondFundForm X x v v • outwardUnitNormal X x`. -/
theorem exists_c2_boundary_curve {n : ℕ} {X S : Set Euc[n]} {x v : Euc[n]}
    (hX : HasC2Boundary X) (hS_sub : S ⊆ frontier X)
    (hS_loc : ∃ W, IsOpen W ∧ x ∈ W ∧ W ∩ frontier X ⊆ S)
    (hx : x ∈ S) (hv : v ∈ tangentSpace X x) :
    ∃ α : ℝ → Euc[n], ContDiffAt ℝ 2 α 0 ∧ α 0 = x ∧ (∀ᶠ s in 𝓝 0, α s ∈ S) ∧
      HasDerivAt α v 0 ∧
      HasDerivAt (deriv α) (-secondFundForm X x v v • outwardUnitNormal X x) 0 := by
  have hxfr : x ∈ frontier X := hS_sub hx
  rcases (hasC2Boundary_iff.mp hX).2 x hxfr with ⟨U, φ, hdef⟩
  rcases isLocalC2Defining_iff.mp hdef with ⟨hU, hxU, hφcd, -, hφfr, hgx⟩
  rcases exists_local_c2_graph_chart hxfr hdef with
    ⟨g, _, hg_cd0, hg0, hg_fderiv0, -, -, -, hg_mem⟩
  rcases hS_loc with ⟨W₂, hW₂_open, hxW₂, hW₂_sub⟩
  let K := tangentSpace X x
  let ν₀ := outwardUnitNormal X x
  let vK : K := ⟨v, hv⟩
  let lin : ℝ → K := fun s ↦ s • vK
  have hlin0 : lin 0 = 0 := by simp [lin]
  have hlin_cd : ContDiff ℝ ∞ lin := contDiff_id.smul contDiff_const
  have hlin_d : ∀ s : ℝ, HasDerivAt lin vK s := fun s ↦
    ((hasDerivAt_id s).smul_const vK).congr_deriv (one_smul ℝ vK)
  let h : ℝ → ℝ := g ∘ lin
  have hh_cd0 : ContDiffAt ℝ 2 h 0 :=
    (hlin0 ▸ hg_cd0).comp 0 (hlin_cd.contDiffAt.of_le (by norm_num))
  let α : ℝ → Euc[n] := fun s ↦ x + s • v + h s • ν₀
  have hα0 : α 0 = x := by simp [α, h, hlin0, hg0]
  have hα_cd0 : ContDiffAt ℝ 2 α 0 :=
    ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt).add
      (hh_cd0.smul contDiffAt_const)
  have hα_ev_fr : ∀ᶠ s in 𝓝 (0 : ℝ), α s ∈ frontier X := by
    filter_upwards [(hlin_d 0).continuousAt.eventually (hlin0 ▸ hg_mem)] with s hs
    exact hs.2
  have hα_ev_S : ∀ᶠ s in 𝓝 (0 : ℝ), α s ∈ S := by
    filter_upwards [hα_ev_fr,
      hα_cd0.continuousAt.preimage_mem_nhds (hα0.symm ▸ hW₂_open.mem_nhds hxW₂)] with s hsfr hsW₂
    exact hW₂_sub ⟨hsW₂, hsfr⟩
  have hh_d0 : HasDerivAt h 0 0 := by
    have hgd : HasFDerivAt g (fderiv ℝ g 0) (lin 0) :=
      hlin0.symm ▸ (hg_cd0.differentiableAt (by norm_num)).hasFDerivAt
    exact (hgd.comp_hasDerivAt 0 (hlin_d 0)).congr_deriv (by simp [hg_fderiv0])
  have hα_d0 : HasDerivAt α v 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).congr_deriv (by simp)
    exact (h1.add (hh_d0.smul_const ν₀)).congr_deriv (by simp)
  have hh_cd_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 h s :=
    ((hlin_d 0).continuousAt.eventually (hlin0 ▸ hg_cd0.eventually (by norm_num))).mp
      (Filter.Eventually.of_forall fun s hs ↦ hs.comp s (hlin_cd.contDiffAt.of_le (by norm_num)))
  have hderiv_α_ev : deriv α =ᶠ[𝓝 (0 : ℝ)] fun s ↦ v + deriv h s • ν₀ := by
    filter_upwards [hh_cd_ev] with s hs
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v s :=
      (((hasDerivAt_id s).smul_const v).const_add x).congr_deriv (by simp)
    exact (h1.add ((hs.differentiableAt (by norm_num)).hasDerivAt.smul_const ν₀)).deriv
  have hd_dh : HasDerivAt (deriv h) (deriv (deriv h) 0) 0 :=
    ((hh_cd0.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  let c₂ : ℝ := deriv (deriv h) 0
  have hα_dd0 : HasDerivAt (deriv α) (c₂ • ν₀) 0 :=
    ((hd_dh.smul_const ν₀).const_add v).congr_of_eventuallyEq hderiv_α_ev
  have hφ_cd0 : ContDiffAt ℝ 2 φ x := hφcd.contDiffAt (hU.mem_nhds hxU)
  have hφα_zero : φ ∘ α =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hα_ev_fr,
      hα_cd0.continuousAt.preimage_mem_nhds (hα0.symm ▸ hU.mem_nhds hxU)]
      with s hsfr hsU
    exact (hφfr (α s) hsU).mp hsfr
  have hd2_φα := hasDerivAt_deriv_comp_c2 hφ_cd0 hα_cd0 hα0 hα_d0 hα_dd0
  have hd_φα_zero : deriv (φ ∘ α) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hφα_zero.eventually_nhds] with s hs
    change (φ ∘ α) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) at hs
    rw [hs.deriv_eq]; exact deriv_const s (0 : ℝ)
  have hd2_zero : HasDerivAt (deriv (φ ∘ α)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hd_φα_zero
  have heq_zero : fderiv ℝ (fderiv ℝ φ) x v v + fderiv ℝ φ x (c₂ • ν₀) = 0 :=
    hd2_φα.unique hd2_zero
  have hνeq := outwardUnitNormal_eq_unitGrad hxfr hdef
  have hg_pos : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hgx
  have hdf_ν₀ : fderiv ℝ φ x (c₂ • ν₀) = c₂ * ‖gradient φ x‖ := by
    have hfdφ : fderiv ℝ φ x = InnerProductSpace.toDual ℝ Euc[n] (gradient φ x) :=
      (hasGradientAt_iff_hasFDerivAt.mp
        ((hφ_cd0.differentiableAt (by norm_num)).hasGradientAt)).fderiv
    rw [map_smul, smul_eq_mul, hfdφ, InnerProductSpace.toDual_apply_apply,
      show ν₀ = outwardUnitNormal X x from rfl, hνeq, real_inner_smul_right,
      real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hg_pos.ne']
  have hc₂_eq : c₂ = -secondFundForm X x v v := by
    rw [secondFundForm_eq_hessian_defining hxfr hdef hv hv]; rw [hdf_ν₀] at heq_zero
    have h1 : fderiv ℝ (fderiv ℝ φ) x v v = -(c₂ * ‖gradient φ x‖) := by linarith
    rw [h1]; field_simp [hg_pos.ne']
  rw [hc₂_eq] at hα_dd0
  exact ⟨α, hα_cd0, hα0, hα_ev_S, hα_d0, hα_dd0⟩

/-- Evaluating the second derivative of `s ↦ G (α s, β s)` at `0` along `C^2` curves `α` and `β`
with velocity `(v, w) ∈ T_x(∂X) × T_y(∂X)` and boundary accelerations `-h(v, v) ν_x`, `-h(w, w) ν_y`
recovers `prodSubmanifoldHessian X G x y (v, w) (v, w)`. -/
theorem deriv_deriv_comp_c2_curves_eq_prodSubmanifoldHessian {n : ℕ} {X : Set Euc[n]}
    {G : Euc[n] × Euc[n] → ℝ} {x y v w : Euc[n]} {α β : ℝ → Euc[n]}
    (hG : ContDiffAt ℝ 2 G (x, y))
    (hv : v ∈ tangentSpace X x) (hw : w ∈ tangentSpace X y)
    (hα_cd : ContDiffAt ℝ 2 α 0) (hα0 : α 0 = x) (hα' : HasDerivAt α v 0)
    (hα'' : HasDerivAt (deriv α) (-secondFundForm X x v v • outwardUnitNormal X x) 0)
    (hβ_cd : ContDiffAt ℝ 2 β 0) (hβ0 : β 0 = y) (hβ' : HasDerivAt β w 0)
    (hβ'' : HasDerivAt (deriv β) (-secondFundForm X y w w • outwardUnitNormal X y) 0) :
    deriv (deriv (fun s ↦ G (α s, β s))) 0 =
      prodSubmanifoldHessian X G x y (v, w) (v, w) := by
  let γ : ℝ → Euc[n] × Euc[n] := fun s ↦ (α s, β s)
  have hγ_cd : ContDiffAt ℝ 2 γ 0 := hα_cd.prodMk hβ_cd
  have hγ0 : γ 0 = (x, y) := Prod.ext hα0 hβ0
  have hγ' : HasDerivAt γ (v, w) 0 := hα'.prodMk hβ'
  have hα_diff_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ α s :=
    (hα_cd.eventually (by norm_num)).mp
      (Filter.Eventually.of_forall fun s hs ↦ hs.differentiableAt (by norm_num))
  have hβ_diff_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ β s :=
    (hβ_cd.eventually (by norm_num)).mp
      (Filter.Eventually.of_forall fun s hs ↦ hs.differentiableAt (by norm_num))
  have hdγ_ev : deriv γ =ᶠ[𝓝 (0 : ℝ)] fun s ↦ (deriv α s, deriv β s) := by
    filter_upwards [hα_diff_ev, hβ_diff_ev] with s hαs hβs
    exact (hαs.hasDerivAt.prodMk hβs.hasDerivAt).deriv
  have hγ'' : HasDerivAt (deriv γ)
      (-secondFundForm X x v v • outwardUnitNormal X x,
       -secondFundForm X y w w • outwardUnitNormal X y) 0 :=
    (hα''.prodMk hβ'').congr_of_eventuallyEq hdγ_ev
  have hd2 := hasDerivAt_deriv_comp_c2 hG hγ_cd hγ0 hγ' hγ''
  change deriv (deriv (G ∘ γ)) 0 = _
  rw [hd2.deriv, prodSubmanifoldHessian_def,
    tangentialProj_eq_self_of_mem_tangentSpace hv, tangentialProj_eq_self_of_mem_tangentSpace hw]
  have hG_diff : DifferentiableAt ℝ G (x, y) := hG.differentiableAt (by norm_num)
  have hleft : fderiv ℝ (fun p ↦ G (p, y)) x =
      (fderiv ℝ G (x, y)).comp (ContinuousLinearMap.inl ℝ Euc[n] Euc[n]) :=
    (hG_diff.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv
  have hright : fderiv ℝ (fun q ↦ G (x, q)) y =
      (fderiv ℝ G (x, y)).comp (ContinuousLinearMap.inr ℝ Euc[n] Euc[n]) :=
    (hG_diff.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv
  have hsplit : (-(secondFundForm X x v v • outwardUnitNormal X x),
      -(secondFundForm X y w w • outwardUnitNormal X y)) =
      -(secondFundForm X x v v • ContinuousLinearMap.inl ℝ Euc[n] Euc[n] (outwardUnitNormal X x)) -
        secondFundForm X y w w • ContinuousLinearMap.inr ℝ Euc[n] Euc[n] (outwardUnitNormal X y) :=
    by ext <;> simp
  rw [hleft, hright, neg_smul, neg_smul, hsplit, map_sub, map_neg, map_smul, map_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Intrinsic extension-independence of `prodSubmanifoldHessian` on `S × (frontier X \ S)`: two
ambient `C^2` functions agreeing on `S × (frontier X \ S)` have identical diagonal product
submanifold Hessians at `(x, y) ∈ S × (frontier X \ S)`. -/
theorem prodSubmanifoldHessian_congr_on {n : ℕ} {X S : Set Euc[n]}
    {G₁ G₂ : Euc[n] × Euc[n] → ℝ} {x y v w : Euc[n]}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S)
    (hG₁ : ContDiffAt ℝ 2 G₁ (x, y)) (hG₂ : ContDiffAt ℝ 2 G₂ (x, y))
    (heq : ∀ p ∈ S, ∀ q ∈ frontier X \ S, G₁ (p, q) = G₂ (p, q))
    (hv : v ∈ tangentSpace X x) (hw : w ∈ tangentSpace X y) :
    prodSubmanifoldHessian X G₁ x y (v, w) (v, w) =
      prodSubmanifoldHessian X G₂ x y (v, w) (v, w) := by
  have hdiff_loc : ∃ W, IsOpen W ∧ y ∈ W ∧ W ∩ frontier X ⊆ frontier X \ S :=
    ⟨Sᶜ, hS.isClosed.isOpen_compl, hy.2, fun z ⟨hznot, hzfr⟩ ↦ ⟨hzfr, hznot⟩⟩
  rcases exists_c2_boundary_curve hX hS.subset_frontier (hS.isOpen_inter_of_mem hX hx) hx hv with
    ⟨α, hα_cd, hα0, hαS, hα', hα''⟩
  rcases exists_c2_boundary_curve hX sdiff_subset hdiff_loc hy hw with
    ⟨β, hβ_cd, hβ0, hβS, hβ', hβ''⟩
  rw [← deriv_deriv_comp_c2_curves_eq_prodSubmanifoldHessian hG₁ hv hw
        hα_cd hα0 hα' hα'' hβ_cd hβ0 hβ' hβ'',
      ← deriv_deriv_comp_c2_curves_eq_prodSubmanifoldHessian hG₂ hv hw
        hα_cd hα0 hα' hα'' hβ_cd hβ0 hβ' hβ'']
  have hev : (fun s ↦ G₁ (α s, β s)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ G₂ (α s, β s) := by
    filter_upwards [hαS, hβS] with s hsα hsβ; exact heq (α s) hsα (β s) hsβ
  have hev' : deriv (fun s ↦ G₁ (α s, β s)) =ᶠ[𝓝 (0 : ℝ)] deriv (fun s ↦ G₂ (α s, β s)) := by
    filter_upwards [hev.eventually_nhds] with s hs
    change (fun t ↦ G₁ (α t, β t)) =ᶠ[𝓝 s] fun t ↦ G₂ (α t, β t) at hs
    exact hs.deriv_eq
  exact hev'.deriv_eq

/-- First variation in the first variable at a boundary-pair minimizer `(x, y) ∈ S × (∂X \ S)`. -/
theorem firstVariation_left_eq_zero_of_isMinOn {n : ℕ} {X S : Set Euc[n]}
    {G : Euc[n] × Euc[n] → ℝ} {x y : Euc[n]}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S)
    (hG : ContDiffAt ℝ 2 G (x, y))
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, G (x, y) ≤ G (p, q))
    {v : Euc[n]} (hv : v ∈ tangentSpace X x) :
    fderiv ℝ (fun p ↦ G (p, y)) x v = 0 := by
  rcases exists_c2_boundary_curve hX hS.subset_frontier (hS.isOpen_inter_of_mem hX hx) hx hv with
    ⟨α, _, hα0, hαS, hα', -⟩
  have hf_diff : DifferentiableAt ℝ (fun p ↦ G (p, y)) (α 0) :=
    hα0.symm ▸ (hG.differentiableAt (by norm_num)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const y))
  have hd : HasDerivAt ((fun p ↦ G (p, y)) ∘ α) (fderiv ℝ (fun p ↦ G (p, y)) x v) 0 := by
    simpa [hα0] using hf_diff.hasFDerivAt.comp_hasDerivAt 0 hα'
  have hloc_min : IsLocalMin ((fun p ↦ G (p, y)) ∘ α) 0 := by
    filter_upwards [hαS] with s hs; simpa [Function.comp_apply, hα0] using hmin (α s) hs y hy
  exact hloc_min.hasDerivAt_eq_zero hd

/-- First variation in the second variable at a boundary-pair minimizer `(x, y) ∈ S × (∂X \ S)`. -/
theorem firstVariation_right_eq_zero_of_isMinOn {n : ℕ} {X S : Set Euc[n]}
    {G : Euc[n] × Euc[n] → ℝ} {x y : Euc[n]}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S)
    (hG : ContDiffAt ℝ 2 G (x, y))
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, G (x, y) ≤ G (p, q))
    {w : Euc[n]} (hw : w ∈ tangentSpace X y) :
    fderiv ℝ (fun q ↦ G (x, q)) y w = 0 := by
  have hdiff_loc : ∃ W, IsOpen W ∧ y ∈ W ∧ W ∩ frontier X ⊆ frontier X \ S :=
    ⟨Sᶜ, hS.isClosed.isOpen_compl, hy.2, fun z ⟨hznot, hzfr⟩ ↦ ⟨hzfr, hznot⟩⟩
  rcases exists_c2_boundary_curve hX sdiff_subset hdiff_loc hy hw with ⟨β, _, hβ0, hβS, hβ', -⟩
  have hf_diff : DifferentiableAt ℝ (fun q ↦ G (x, q)) (β 0) :=
    hβ0.symm ▸ (hG.differentiableAt (by norm_num)).comp y
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hd : HasDerivAt ((fun q ↦ G (x, q)) ∘ β) (fderiv ℝ (fun q ↦ G (x, q)) y w) 0 := by
    simpa [hβ0] using hf_diff.hasFDerivAt.comp_hasDerivAt 0 hβ'
  have hloc_min : IsLocalMin ((fun q ↦ G (x, q)) ∘ β) 0 := by
    filter_upwards [hβS] with s hs; simpa [Function.comp_apply, hβ0] using hmin x hx (β s) hs
  exact hloc_min.hasDerivAt_eq_zero hd

private lemma second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} (hf0 : IsLocalMin f 0)
    (hf_d : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s)
    (hf'' : DifferentiableAt ℝ (deriv f) 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra hneg
  push Not at hneg
  have hd0 : deriv f 0 = 0 := hf0.deriv_eq_zero
  have htend :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hf''.hasDerivAt.hasDerivWithinAt
  have hev_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), deriv f s < 0 := by
    filter_upwards [htend.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with s hsl hspos
    rw [slope_def_field, hd0, sub_zero, sub_zero, div_lt_iff₀ hspos, zero_mul] at hsl
    exact hsl
  rcases Metric.mem_nhdsWithin_iff.mp hev_neg with ⟨δ₁, hδ₁, hδ₁_sub⟩
  rcases Metric.mem_nhds_iff.mp (hf0.and hf_d) with ⟨δ₂, hδ₂, hδ₂_sub⟩
  let t₁ : ℝ := min δ₁ δ₂ / 2
  have ht₁_pos : 0 < t₁ := half_pos (lt_min hδ₁ hδ₂)
  have ht₁_min : ∀ s ∈ Icc (0 : ℝ) t₁, f 0 ≤ f s ∧ DifferentiableAt ℝ f s := fun s hs ↦
    hδ₂_sub (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (by dsimp [t₁]; linarith [min_le_right δ₁ δ₂]))
  have ht₁_dneg : ∀ s ∈ Ioo (0 : ℝ) t₁, deriv f s < 0 := fun s hs ↦
    hδ₁_sub ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact (show s < t₁ from hs.2).trans (by dsimp [t₁]; linarith [min_le_left δ₁ δ₂]), hs.1⟩
  rcases exists_deriv_eq_slope f ht₁_pos
      (fun s hs ↦ (ht₁_min s hs).2.continuousAt.continuousWithinAt)
      (fun s hs ↦ (ht₁_min s ⟨hs.1.le, hs.2.le⟩).2.differentiableWithinAt) with
    ⟨ξ, hξ, hslope⟩
  have hξ_neg : deriv f ξ < 0 := ht₁_dneg ξ hξ
  have hge : f 0 ≤ f t₁ := (ht₁_min t₁ ⟨ht₁_pos.le, le_rfl⟩).1
  rw [sub_zero, eq_div_iff ht₁_pos.ne'] at hslope
  nlinarith

/-- Second variation test at a boundary-pair minimizer `(x, y) ∈ S × (∂X \ S)`: for every pair of
tangent vectors `v ∈ tangentSpace X x` and `w ∈ tangentSpace X y`,
`0 ≤ prodSubmanifoldHessian X G x y (v, w) (v, w)`. -/
theorem prodSubmanifoldHessian_nonneg_of_isMinOn {n : ℕ} {X S : Set Euc[n]}
    {G : Euc[n] × Euc[n] → ℝ} {x y : Euc[n]}
    (hX : HasC2Boundary X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S)
    (hG : ContDiffAt ℝ 2 G (x, y))
    (hmin : ∀ p ∈ S, ∀ q ∈ frontier X \ S, G (x, y) ≤ G (p, q))
    {v w : Euc[n]} (hv : v ∈ tangentSpace X x) (hw : w ∈ tangentSpace X y) :
    0 ≤ prodSubmanifoldHessian X G x y (v, w) (v, w) := by
  have hdiff_loc : ∃ W, IsOpen W ∧ y ∈ W ∧ W ∩ frontier X ⊆ frontier X \ S :=
    ⟨Sᶜ, hS.isClosed.isOpen_compl, hy.2, fun z ⟨hznot, hzfr⟩ ↦ ⟨hzfr, hznot⟩⟩
  rcases exists_c2_boundary_curve hX hS.subset_frontier (hS.isOpen_inter_of_mem hX hx) hx hv with
    ⟨α, hα_cd, hα0, hαS, hα', hα''⟩
  rcases exists_c2_boundary_curve hX sdiff_subset hdiff_loc hy hw with
    ⟨β, hβ_cd, hβ0, hβS, hβ', hβ''⟩
  rw [← deriv_deriv_comp_c2_curves_eq_prodSubmanifoldHessian hG hv hw
        hα_cd hα0 hα' hα'' hβ_cd hβ0 hβ' hβ'']
  let f : ℝ → ℝ := fun s ↦ G (α s, β s)
  have hf_cd0 : ContDiffAt ℝ 2 f 0 := by
    have hpair : ContDiffAt ℝ 2 (fun s ↦ (α s, β s)) 0 := hα_cd.prodMk hβ_cd
    have h0eq : (α 0, β 0) = (x, y) := Prod.ext hα0 hβ0
    exact (h0eq ▸ hG).comp 0 hpair
  have hf_min : IsLocalMin f 0 := by
    filter_upwards [hαS, hβS] with s hsα hsβ
    simpa [f, hα0, hβ0] using hmin (α s) hsα (β s) hsβ
  have hf_d : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s :=
    (hf_cd0.eventually (by norm_num)).mp
      (Filter.Eventually.of_forall fun s hs ↦ hs.differentiableAt (by norm_num))
  have hf'' : DifferentiableAt ℝ (deriv f) 0 :=
    (hf_cd0.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact second_deriv_nonneg_of_isLocalMin hf_min hf_d hf''

/-! ### Global Segment Separation and Dimension Lower Bound -/

private theorem hasFDerivAt_radialPoincare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : E → E →L[ℝ] ℝ} (hα : ContDiff ℝ ∞ α)
    (hsym : ∀ x u v, (fderiv ℝ α x u) v = (fderiv ℝ α x v) u) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, α (t • x) x) (α x₀) x₀ := by
  let f : E → ℝ → ℝ := fun x t ↦ α (t • x) x
  have hf_cd : ContDiff ℝ ∞ f.uncurry := by
    change ContDiff ℝ ∞ (fun p : E × ℝ ↦ (α (p.2 • p.1)) p.1)
    exact (hα.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst
  have hparam : HasFDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, f x t)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x t) x₀) x₀ :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem
      (hf_cd.of_le (by simp)).contDiffOn
  let L : ℝ → E →L[ℝ] ℝ := fun t ↦ fderiv ℝ (fun x ↦ f x t) x₀
  have hL_eq : ∀ t : ℝ, L t = α (t • x₀) +
      t • ((ContinuousLinearMap.apply ℝ ℝ x₀).comp (fderiv ℝ α (t • x₀))) := fun t ↦ by
    have hc : HasFDerivAt (fun x ↦ α (t • x))
        ((fderiv ℝ α (t • x₀)).comp (t • ContinuousLinearMap.id ℝ E)) x₀ :=
      ((hα.differentiable (by simp) (t • x₀)).hasFDerivAt).comp x₀
        ((hasFDerivAt_id x₀).const_smul t)
    have hclm : fderiv ℝ (fun x ↦ (α (t • x)) x) x₀ =
        (α (t • x₀)).comp (ContinuousLinearMap.id ℝ E) +
          ((fderiv ℝ α (t • x₀)).comp (t • ContinuousLinearMap.id ℝ E)).flip x₀ :=
      (hc.clm_apply (hasFDerivAt_id x₀)).fderiv
    change fderiv ℝ (fun x ↦ (α (t • x)) x) x₀ = _
    rw [hclm]; ext v; simp
  have hL_apply : ∀ (t : ℝ) (v : E),
      L t v = α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v := fun t v ↦ by
    rw [hL_eq t]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, hsym (t • x₀) v x₀]
  have hL_cont : Continuous L := by
    rw [show L = fun t : ℝ ↦ α (t • x₀) +
      t • ((ContinuousLinearMap.apply ℝ ℝ x₀).comp (fderiv ℝ α (t • x₀))) from funext hL_eq]
    have h1 : Continuous (fun t : ℝ ↦ α (t • x₀)) :=
      hα.continuous.comp (continuous_id.smul continuous_const)
    have h2 : Continuous (fun t : ℝ ↦ fderiv ℝ α (t • x₀)) :=
      (hα.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
    have hcomp : Continuous (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦
        (ContinuousLinearMap.apply ℝ ℝ x₀).comp B) :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ x₀)).continuous
    exact h1.add (continuous_id.smul (hcomp.comp h2))
  have hInt_eq : ∫ t in (0 : ℝ)..1, L t = α x₀ := by
    ext v
    have hcomm :=
      ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm
        (hL_cont.intervalIntegrable (μ := volume) 0 1)).symm
    change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t in (0 : ℝ)..1, L t) = α x₀ v
    rw [hcomm]
    have heq_fun : (fun t : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ v) (L t)) =
        fun t : ℝ ↦ 1 * α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v := by
      ext t; simpa [one_mul] using hL_apply t v
    rw [heq_fun]
    have hderiv_g : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s * α (s • x₀) v)
        (1 * α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v) t := fun t _ ↦ by
      have hd_α : HasDerivAt (fun s : ℝ ↦ α (s • x₀)) (fderiv ℝ α (t • x₀) x₀) t := by
        have h := ((hα.differentiable (by simp) (t • x₀)).hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).smul_const x₀)
        rwa [one_smul] at h
      have hd_αv : HasDerivAt (fun s : ℝ ↦ α (s • x₀) v) ((fderiv ℝ α (t • x₀) x₀) v) t := by
        have h := hd_α.clm_apply (hasDerivAt_const t v)
        rwa [map_zero, add_zero] at h
      exact (hasDerivAt_id t).mul hd_αv
    have hint_g : IntervalIntegrable
        (fun t : ℝ ↦ 1 * α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v) volume 0 1 := by
      rw [← heq_fun]
      exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hL_cont).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_g]; simp
  simpa [L, hInt_eq] using hparam

/-- Global segment separation for a connected `C^2` domain `X`: if `x ∈ S` lies in a boundary
component `S`, `y ∈ frontier X \ S` lies in the remaining boundary, and `openSegment ℝ x y` is
disjoint from `frontier X`, then `openSegment ℝ x y ⊆ X`. -/
theorem openSegment_subset_of_disjoint_frontier {n : ℕ} {X S : Set Euc[n]} {x y : Euc[n]}
    (hX : HasC2Boundary X) (hconn : IsConnected X) (hS : IsBoundaryComponent X S)
    (hx : x ∈ S) (hy : y ∈ frontier X \ S) (hdisj : Disjoint (openSegment ℝ x y) (frontier X)) :
    openSegment ℝ x y ⊆ X := by
  have hxfr : x ∈ frontier X := hS.subset_frontier hx
  have hyfr : y ∈ frontier X := hy.1
  have hS_cl : IsClosed S := hS.isClosed
  have hB_cl : IsClosed (frontier X \ S) := hS.isClosed_diff hX
  rcases normal_separation hS_cl hB_cl disjoint_sdiff_right with
    ⟨U₁, U₂, hU₁_open, hU₂_open, hS_U₁, hB_U₂, hU₁₂⟩
  rcases normal_exists_closure_subset hS_cl hU₁_open hS_U₁ with ⟨W₁, hW₁_open, hS_W₁, hW₁_cl⟩
  rcases normal_exists_closure_subset hB_cl hU₂_open hB_U₂ with ⟨W₂, hW₂_open, hB_W₂, hW₂_cl⟩
  have hcl_disj : Disjoint (closure W₁) (closure W₂) := hU₁₂.mono hW₁_cl hW₂_cl
  rcases exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
      isClosed_closure isClosed_closure hcl_disj.symm with
    ⟨χ, hχ_cd', -, hχ_zero_iff, hχ_one_iff⟩
  have hχ_cd : ContDiff ℝ ∞ χ := hχ_cd'.of_le (by simp)
  have hχ_one_W₁ : ∀ z ∈ W₁, χ z = 1 := fun z hz ↦ (hχ_one_iff z).mp (subset_closure hz)
  have hχ_zero_W₂ : ∀ z ∈ W₂, χ z = 0 := fun z hz ↦ (hχ_zero_iff z).mp (subset_closure hz)
  have hdf_W₁ : ∀ z ∈ W₁, fderiv ℝ χ z = 0 := fun z hz ↦ by
    have hev : χ =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds hz) hχ_one_W₁
    rw [hev.fderiv_eq]; exact (hasFDerivAt_const (1 : ℝ) z).fderiv
  have hdf_W₂ : ∀ z ∈ W₂, fderiv ℝ χ z = 0 := fun z hz ↦ by
    have hev : χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hW₂_open.mem_nhds hz) hχ_zero_W₂
    rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) z).fderiv
  classical
  let α : Euc[n] → Euc[n] →L[ℝ] ℝ := fun z ↦ if z ∈ X then fderiv ℝ χ z else 0
  have hα_local : ∀ z : Euc[n], (α =ᶠ[𝓝 z] fderiv ℝ χ) ∨ (α =ᶠ[𝓝 z] 0) := fun z ↦ by
    by_cases hzX : z ∈ X
    · left; exact Filter.eventuallyEq_of_mem (hX.isOpen.mem_nhds hzX) fun w hw ↦ by simp [α, hw]
    · by_cases hzcl : z ∈ closure X
      · have hzfr : z ∈ frontier X := ⟨hzcl, by rwa [hX.isOpen.interior_eq]⟩
        by_cases hzS : z ∈ S
        · right; refine Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds (hS_W₁ hzS)) fun w hw ↦ ?_
          by_cases hwX : w ∈ X <;> simp [α, hwX, hdf_W₁ w hw]
        · right
          refine Filter.eventuallyEq_of_mem (hW₂_open.mem_nhds (hB_W₂ ⟨hzfr, hzS⟩)) fun w hw ↦ ?_
          by_cases hwX : w ∈ X <;> simp [α, hwX, hdf_W₂ w hw]
      · right
        refine Filter.eventuallyEq_of_mem
          (isClosed_closure.isOpen_compl.mem_nhds hzcl) fun w hw ↦ ?_
        have hwX : w ∉ X := fun h ↦ hw (subset_closure h)
        simp [α, hwX]
  have hα_cd : ContDiff ℝ ∞ α := contDiff_iff_contDiffAt.mpr fun z ↦ by
    rcases hα_local z with hev | hev
    · exact ((hχ_cd.fderiv_right (by simp)).contDiffAt).congr_of_eventuallyEq hev
    · exact contDiffAt_const.congr_of_eventuallyEq hev
  have hα_sym : ∀ z u v, (fderiv ℝ α z u) v = (fderiv ℝ α z v) u := fun z u v ↦ by
    rcases hα_local z with hev | hev
    · rw [hev.fderiv_eq]; exact (hχ_cd.contDiffAt.isSymmSndFDerivAt (by simp)) u v
    · have h0 : fderiv ℝ α z = 0 := by
        rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : Euc[n] →L[ℝ] ℝ) z).fderiv
      simp [h0]
  let ψ : Euc[n] → ℝ := fun z ↦ ∫ t in (0 : ℝ)..1, α (t • z) z
  have hψ_fderiv : ∀ z, HasFDerivAt ψ (α z) z := hasFDerivAt_radialPoincare hα_cd hα_sym
  have hψ_diff : Differentiable ℝ ψ := fun z ↦ (hψ_fderiv z).differentiableAt
  let φ : Euc[n] → ℝ := fun z ↦ ψ z - χ z
  have hφ_diff : Differentiable ℝ φ := hψ_diff.sub (hχ_cd.differentiable (by simp))
  obtain ⟨c_in, hc_in⟩ : ∃ c_in : ℝ, ∀ z ∈ X, φ z = c_in := by
    refine hX.isOpen.exists_is_const_of_fderiv_eq_zero hconn.isPreconnected hφ_diff.differentiableOn
      fun z hz ↦ ?_
    have hfd_φ : HasFDerivAt φ (α z - fderiv ℝ χ z) z :=
      (hψ_fderiv z).sub ((hχ_cd.differentiable (by simp) z).hasFDerivAt)
    rw [hfd_φ.fderiv]; simp [α, hz]
  have hφ_cl : ∀ z ∈ closure X, φ z = c_in := fun z hz ↦
    closure_minimal (fun w hw ↦ by simpa [mem_ofPred_eq] using hc_in w hw)
      (isClosed_eq hφ_diff.continuous continuous_const) hz
  have hψx : ψ x = c_in + 1 := by
    have h1 := hφ_cl x (frontier_subset_closure hxfr)
    have h2 : χ x = 1 := hχ_one_W₁ x (hS_W₁ hx)
    dsimp [φ] at h1; linarith
  have hψy : ψ y = c_in := by
    have h1 := hφ_cl y (frontier_subset_closure hyfr)
    have h2 : χ y = 0 := hχ_zero_W₂ y (hB_W₂ hy)
    dsimp [φ] at h1; linarith
  have hseg_conn : IsPreconnected (openSegment ℝ x y) := (convex_openSegment x y).isPreconnected
  have hfr_eq : frontier X = closure X \ X := by rw [frontier, hX.isOpen.interior_eq]
  have hsub_compl_or_X : openSegment ℝ x y ⊆ X ∨ openSegment ℝ x y ⊆ (closure X)ᶜ := by
    refine hseg_conn.subset_or_subset hX.isOpen isClosed_closure.isOpen_compl ?_ fun z hz ↦ ?_
    · exact disjoint_compl_right.mono_left subset_closure
    · by_cases hzcl : z ∈ closure X
      · by_cases hzX : z ∈ X
        · exact Or.inl hzX
        · exact absurd (hfr_eq ▸ ⟨hzcl, hzX⟩) (Set.disjoint_left.mp hdisj hz)
      · exact Or.inr hzcl
  rcases hsub_compl_or_X with hsub | hcompl
  · exact hsub
  · exfalso
    let γ : ℝ → Euc[n] := fun t ↦ (1 - t) • x + t • y
    have hγ_d : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t :=
        ((hasDerivAt_id t).const_sub 1).smul_const x
      have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
        (hasDerivAt_id t).smul_const y
      exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    have hψγ_cont : ContinuousOn (ψ ∘ γ) (Icc 0 1) :=
      (hψ_diff.continuous.comp (by fun_prop : Continuous γ)).continuousOn
    have hψγ_deriv0 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (ψ ∘ γ) 0 t := fun t ht ↦ by
      have hmem : γ t ∈ openSegment ℝ x y :=
        ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
      have hnot_cl : γ t ∉ closure X := hcompl hmem
      have hnot_X : γ t ∉ X := fun h ↦ hnot_cl (subset_closure h)
      have hα0 : α (γ t) = 0 := by simp [α, hnot_X]
      exact ((hψ_fderiv (γ t)).comp_hasDerivAt t (hγ_d t)).congr_deriv (by simp [hα0])
    rcases exists_hasDerivAt_eq_slope (ψ ∘ γ) (fun _ ↦ 0) (by norm_num : (0 : ℝ) < 1)
        hψγ_cont hψγ_deriv0 with ⟨ξ, _, hslope⟩
    have hxy_eq : ψ y = ψ x := by
      have h1 : γ 0 = x := by simp [γ]
      have h2 : γ 1 = y := by simp [γ]
      simp only [Function.comp_apply, h1, h2, sub_zero, div_one] at hslope; linarith
    linarith [hψx, hψy, hxy_eq]

/-- If `x, y ∈ frontier X` and `openSegment ℝ x y ⊆ X`, then the closed segment `segment ℝ x y`
lies in `closure X`. -/
theorem segment_subset_closure_of_openSegment_subset {n : ℕ} {X : Set Euc[n]} {x y : Euc[n]}
    (hx : x ∈ frontier X) (hy : y ∈ frontier X) (hseg : openSegment ℝ x y ⊆ X) :
    segment ℝ x y ⊆ closure X := by
  intro z hz
  rcases eq_or_ne z x with rfl | hzx
  · exact frontier_subset_closure hx
  · rcases eq_or_ne z y with rfl | hzy
    · exact frontier_subset_closure hy
    · exact subset_closure (hseg (mem_openSegment_of_ne_left_right hzx.symm hzy.symm hz))

/-- If `X` has `C^2` boundary, `x ∈ frontier X`, and `openSegment ℝ x y ⊆ X`, then `y - x` points
inward (or tangentially) at `x`: `⟪y - x, outwardUnitNormal X x⟫_ℝ ≤ 0`. -/
theorem inner_sub_outwardUnitNormal_nonpos {n : ℕ} {X : Set Euc[n]} {x y : Euc[n]}
    (hX : HasC2Boundary X) (hx : x ∈ frontier X) (hseg : openSegment ℝ x y ⊆ X) :
    ⟪y - x, outwardUnitNormal X x⟫_ℝ ≤ 0 := by
  rcases (hasC2Boundary_iff.mp hX).2 x hx with ⟨U, φ, hdef⟩
  rcases isLocalC2Defining_iff.mp hdef with ⟨hU, hxU, hφcd, hφX, hφfr, hgx⟩
  rw [outwardUnitNormal_eq_unitGrad hx hdef]
  have hg_pos : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hgx
  rw [real_inner_smul_right]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hg_pos.le) ?_
  let γ : ℝ → Euc[n] := fun t ↦ (1 - t) • x + t • y
  have hγ0 : γ 0 = x := by simp [γ]
  have hγd : HasDerivAt γ (y - x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • x) ((-1 : ℝ) • x) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const x
    have h2 : HasDerivAt (fun t : ℝ ↦ t • y) ((1 : ℝ) • y) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const y
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ Euc[n] (gradient φ x)) (γ 0) :=
    hγ0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp
      (((hφcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasGradientAt)
  have hd_comp : HasDerivAt (φ ∘ γ) ⟪gradient φ x, y - x⟫_ℝ 0 :=
    (hfd.comp_hasDerivAt 0 hγd).congr_deriv InnerProductSpace.toDual_apply_apply
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd_comp.hasDerivWithinAt
  have hφ0 : φ (γ 0) = 0 := hγ0.symm ▸ (hφfr x hxU).mp hx
  have hev_nonpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (φ ∘ γ) 0 t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      nhdsWithin_le_nhds (hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU.mem_nhds hxU))]
      with t htpos htlt1 htU
    have hmem_seg : γ t ∈ openSegment ℝ x y :=
      ⟨1 - t, t, by linarith [show t < 1 from htlt1], htpos, by ring, rfl⟩
    have hφneg : φ (γ t) < 0 := (hφX (γ t) htU).mp (hseg hmem_seg)
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hφ0, sub_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hφneg.le htpos.le
  rw [real_inner_comm]; exact le_of_tendsto htend hev_nonpos

/-- Every connected, unbounded open subset `X ⊆ ℝⁿ` whose boundary `frontier X` is disconnected
satisfies `2 ≤ n`. -/
theorem two_le_dim_of_unbounded_disconnected_frontier {n : ℕ} {X : Set Euc[n]}
    (hX : IsOpen X) (hconn : IsConnected X) (hunb : ¬ Bornology.IsBounded X)
    (hdisc : ¬ IsPreconnected (frontier X)) :
    2 ≤ n := by
  by_contra hn
  have hn_cases : n = 0 ∨ n = 1 := by omega
  rcases hn_cases with rfl | rfl
  · exact hunb isBounded_of_compactSpace
  · let e : Euc[1] ≃ₗᵢ[ℝ] ℝ :=
      { toLinearEquiv := (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.trans
          (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
        norm_map' := fun v ↦ by
          have hv : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
          have h0 : 0 ≤ ‖v‖ := norm_nonneg v
          have h1 : 0 ≤ ‖v 0‖ := norm_nonneg _
          have heq : ‖v‖ = ‖v 0‖ := by nlinarith
          simpa using heq.symm }
    let I : Set ℝ := e '' X
    have hI_open : IsOpen I := e.toHomeomorph.isOpenMap X hX
    have hI_conn : IsConnected I := hconn.image e e.continuous.continuousOn
    have hI_ord : OrdConnected I := isPreconnected_iff_ordConnected.mp hI_conn.isPreconnected
    have hI_unb : ¬ Bornology.IsBounded I := fun hb ↦
      hunb (by
        have hpre : X = e.symm '' I := by ext z; simp [I]
        rw [hpre]; exact e.symm.isometry.lipschitzWith.isBounded_image hb)
    have hfr_eq : frontier I = e '' frontier X := (e.toHomeomorph.image_frontier X).symm
    have hI_fr_disc : ¬ IsPreconnected (frontier I) := fun hp ↦ by
      rw [hfr_eq] at hp
      have himg : frontier X = e.symm '' (e '' frontier X) := by ext z; simp
      exact hdisc (himg ▸ hp.image e.symm e.symm.continuous.continuousOn)
    have hno_ub_pt : ¬ BddAbove I → ∀ x : ℝ, ∃ w ∈ I, x < w := fun h x ↦ by
      by_contra hnone; push Not at hnone
      exact h ((bddAbove_def).mpr ⟨x, fun w hw ↦ hnone w hw⟩)
    have hno_lb_pt : ¬ BddBelow I → ∀ x : ℝ, ∃ z ∈ I, z < x := fun h x ↦ by
      by_contra hnone; push Not at hnone
      exact h ((bddBelow_def).mpr ⟨x, fun z hz ↦ hnone z hz⟩)
    by_cases hbelow : BddBelow I
    · by_cases habove : BddAbove I
      · exact hI_unb (Metric.isBounded_of_bddAbove_of_bddBelow habove hbelow)
      · let a : ℝ := sInf I
        have ha_le : ∀ x ∈ I, a ≤ x := fun _ hx ↦ csInf_le hbelow hx
        have hnot_a : a ∉ I := fun haI ↦ by
          rcases Metric.isOpen_iff.mp hI_open a haI with ⟨r, hr, hball⟩
          have hmem : a - r / 2 ∈ I := hball (by
            rw [mem_ball, Real.dist_eq, show a - r / 2 - a = -(r / 2) by ring, abs_neg,
              abs_of_pos (half_pos hr)]; linarith)
          linarith [ha_le _ hmem]
        have hI_gt : ∀ x ∈ I, a < x :=
          fun x hx ↦ lt_of_le_of_ne (ha_le x hx) (fun h ↦ hnot_a (h ▸ hx))
        have hI_eq : I = Ioi a := by
          ext x; refine ⟨fun hx ↦ hI_gt x hx, fun hax ↦ ?_⟩
          have ha_lt_x : ∃ z ∈ I, z < x := by
            by_contra hnone; push Not at hnone
            have : x ≤ a := le_csInf hI_conn.nonempty hnone
            linarith [show a < x from hax]
          rcases ha_lt_x with ⟨z, hzI, hzx⟩
          rcases hno_ub_pt habove x with ⟨w, hwI, hxw⟩
          exact hI_ord.out hzI hwI ⟨hzx.le, hxw.le⟩
        rw [hI_eq, frontier_Ioi] at hI_fr_disc
        exact hI_fr_disc isPreconnected_singleton
    · by_cases habove : BddAbove I
      · let b : ℝ := sSup I
        have hle_b : ∀ x ∈ I, x ≤ b := fun _ hx ↦ le_csSup habove hx
        have hnot_b : b ∉ I := fun hbI ↦ by
          rcases Metric.isOpen_iff.mp hI_open b hbI with ⟨r, hr, hball⟩
          have hmem : b + r / 2 ∈ I := hball (by
            rw [mem_ball, Real.dist_eq, show b + r / 2 - b = r / 2 by ring,
              abs_of_pos (half_pos hr)]; linarith)
          linarith [hle_b _ hmem]
        have hI_lt : ∀ x ∈ I, x < b :=
          fun x hx ↦ lt_of_le_of_ne (hle_b x hx) (fun h ↦ hnot_b (h ▸ hx))
        have hI_eq : I = Iio b := by
          ext x; refine ⟨fun hx ↦ hI_lt x hx, fun hxb ↦ ?_⟩
          have hno_ub : ∃ w ∈ I, x < w := by
            by_contra hnone; push Not at hnone
            have : b ≤ x := csSup_le hI_conn.nonempty hnone
            linarith [show x < b from hxb]
          rcases hno_lb_pt hbelow x with ⟨z, hzI, hzx⟩
          rcases hno_ub with ⟨w, hwI, hxw⟩
          exact hI_ord.out hzI hwI ⟨hzx.le, hxw.le⟩
        rw [hI_eq, frontier_Iio] at hI_fr_disc
        exact hI_fr_disc isPreconnected_singleton
      · have hI_univ : I = univ := by
          ext x; refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
          rcases hno_lb_pt hbelow x with ⟨z, hzI, hzx⟩
          rcases hno_ub_pt habove x with ⟨w, hwI, hxw⟩
          exact hI_ord.out hzI hwI ⟨hzx.le, hxw.le⟩
        rw [hI_univ, frontier_univ] at hI_fr_disc
        exact hI_fr_disc isPreconnected_empty

end Papers.arxiv_2605_16802
