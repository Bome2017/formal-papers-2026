

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Piersanti, "On the feasible set of a
   membrane shell under confinement. Smooth inactive admissible displacements are dense",
   arXiv:2609.09570v1, https://arxiv.org/abs/2609.09570v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09570.FlatStripPoincare

import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Curved-Strip Poincaré Inequalities and Bottom-Graph Trace

This module formalizes the canonical bottom-graph trace on Lipschitz curved strips, Sobolev
extension across the bottom graph for zero-trace functions, the global curved-strip Poincaré
inequality (Part `(ii)`), and the local bounded-interval curved-strip Poincaré inequality
used in the boundary layer analysis for confined linearly elastic elliptic membrane shells.

## Main declarations

- **Bottom-graph trace and curved-strip Poincaré inequalities (Part `(ii)`, local chart)**:
  - `Papers.arxiv_2609_09570.curvedStripTrace`: canonical $L^2(\mathbb{R})$ bottom-graph trace on
    $S_\tau$.
  - `Papers.arxiv_2609_09570.curvedStripTrace_ae_eq_of_continuousOn`: agreement with boundary
    values for functions continuous up to the bottom graph.
  - `Papers.arxiv_2609_09570.exists_w1p_extension_across_graph_of_curvedStripTrace_eq_zero`: zero
    extension across the bottom graph to `{p | p 1 < f (p 0) + τ}` when `curvedStripTrace`
    vanishes.
  - `Papers.arxiv_2609_09570.curvedStrip_poincare`: global curved-strip Poincaré inequality on
    $S_\tau$.
  - `Papers.arxiv_2609_09570.localCurvedStrip_poincare`: local chart curved-strip Poincaré
    inequality for $u \in H^1_0(\Omega)$ over an open subset $I \subseteq \mathbb{R}$.

## Source correspondence

- Part (ii), curved-strip Poincaré inequality (lines 83–135):
  `Papers.arxiv_2609_09570.curvedStripTrace`,
  `Papers.arxiv_2609_09570.curvedStripTrace_ae_eq_of_continuousOn`,
  `Papers.arxiv_2609_09570.exists_w1p_extension_across_graph_of_curvedStripTrace_eq_zero`,
  `Papers.arxiv_2609_09570.curvedStrip_poincare`.
- Part (iv), local chart estimate (lines 202–207):
  `Papers.arxiv_2609_09570.localCurvedStrip_poincare`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09570

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

section CurvedStripPoincare

private def flatCurvedStripOpens (f : ℝ → ℝ) (hf : Continuous f) (τ : ℝ) :
    Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨{z | f z.snd < z.fst ∧ z.fst < f z.snd + τ},
    (isOpen_lt (hf.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd)
        (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst).inter
      (isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst
        ((hf.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd).add continuous_const))⟩

private theorem mem_flatCurvedStripOpens (f : ℝ → ℝ) (hf : Continuous f) (τ : ℝ)
    (z : WithLp 2 (ℝ × ℝ)) :
    z ∈ flatCurvedStripOpens f hf τ ↔ f z.snd < z.fst ∧ z.fst < f z.snd + τ :=
  Iff.rfl

private def normalSubgraphOpens (τ : ℝ) : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨{z | z.fst < τ}, isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst continuous_const⟩

private theorem mem_normalSubgraphOpens (τ : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    z ∈ normalSubgraphOpens τ ↔ z.fst < τ :=
  Iff.rfl

private def flatCurvedSubgraphOpens (f : ℝ → ℝ) (hf : Continuous f) (τ : ℝ) :
    Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨{z | z.fst < f z.snd + τ},
    isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst
      ((hf.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd).add continuous_const)⟩

private theorem mem_flatCurvedSubgraphOpens (f : ℝ → ℝ) (hf : Continuous f) (τ : ℝ)
    (z : WithLp 2 (ℝ × ℝ)) :
    z ∈ flatCurvedSubgraphOpens f hf τ ↔ z.fst < f z.snd + τ :=
  Iff.rfl

private theorem preimage_euclid2EquivProd_symm_curvedStrip (f : ℝ → ℝ) (hf : Continuous f)
    (τ : ℝ) :
    (flatCurvedStripOpens f hf τ : Set (WithLp 2 (ℝ × ℝ))) =
      euclid2EquivProd.symm ⁻¹' (curvedStripOpens f hf τ : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext z
  simp [mem_flatCurvedStripOpens]

private theorem preimage_graphFlattening_symm_flatCurvedStrip (f : ℝ → ℝ) (hf : Continuous f)
    (τ : ℝ) :
    (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ))) =
      (graphFlattening f hf).symm ⁻¹' (flatCurvedStripOpens f hf τ : Set (WithLp 2 (ℝ × ℝ))) := by
  ext z
  simp only [mem_preimage, SetLike.mem_coe, mem_normalStrip, WithLp.ofLp_fst,
    mem_flatCurvedStripOpens, graphFlattening_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

private theorem preimage_euclid2EquivProd_curvedSubgraph (f : ℝ → ℝ) (hf : Continuous f)
    (τ : ℝ) :
    (curvedSubgraphOpens f hf τ : Set (EuclideanSpace ℝ (Fin 2))) =
      euclid2EquivProd ⁻¹' (flatCurvedSubgraphOpens f hf τ : Set (WithLp 2 (ℝ × ℝ))) := by
  ext p
  simp [mem_flatCurvedSubgraphOpens]

private theorem preimage_graphFlattening_normalSubgraph (f : ℝ → ℝ) (hf : Continuous f)
    (τ : ℝ) :
    (flatCurvedSubgraphOpens f hf τ : Set (WithLp 2 (ℝ × ℝ))) =
      graphFlattening f hf ⁻¹' (normalSubgraphOpens τ : Set (WithLp 2 (ℝ × ℝ))) := by
  ext z
  simp [mem_flatCurvedSubgraphOpens, mem_normalSubgraphOpens, sub_lt_iff_lt_add, add_comm]

private theorem norm_fderiv_graphFlattening_symm_le {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (z : WithLp 2 (ℝ × ℝ)) :
    ‖fderiv ℝ (graphFlattening f hf.continuous).symm z‖ ≤ 1 + (L : ℝ) := by
  simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_graphFlattening_symm hf)

private theorem norm_fderiv_graphFlattening_le' {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (z : WithLp 2 (ℝ × ℝ)) :
    ‖fderiv ℝ (graphFlattening f hf.continuous) z‖ ≤ 1 + (L : ℝ) := by
  simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_graphFlattening hf)

/-- Precomposition with `euclid2EquivProd.symm` followed by `(graphFlattening f hf).symm`, mapping
`W^{1,2}(S_τ)` onto `W^{1,2}((0, τ) × ℝ)`. -/
private def flattenCurvedStripL {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (τ : ℝ) :
    W1p volume (curvedStripOpens f hf.continuous τ) 2 →L[ℝ]
      W1p volume (normalStrip (E := ℝ) 0 τ) 2 :=
  (W1p.compMeasurePreservingL (M := 1 + (L : ℝ))
      (measurePreserving_graphFlattening_symm f hf.continuous)
      (preimage_graphFlattening_symm_flatCurvedStrip f hf.continuous τ)
      (lipschitzWith_graphFlattening_symm hf).locallyLipschitz.locallyLipschitzOn
      (fun z _ ↦ norm_fderiv_graphFlattening_symm_le hf z)).comp
    (W1p.compAffineIsometryEquivL euclid2EquivProd.symm.toAffineIsometryEquiv
      (preimage_euclid2EquivProd_symm_curvedStrip f hf.continuous τ))

/-- Unflattening from `normalSubgraphOpens τ` back to `curvedSubgraphOpens f hf τ`. -/
private def unflattenSubgraphL {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (τ : ℝ) :
    W1p volume (normalSubgraphOpens τ) 2 →L[ℝ]
      W1p volume (curvedSubgraphOpens f hf.continuous τ) 2 :=
  (W1p.compAffineIsometryEquivL euclid2EquivProd.toAffineIsometryEquiv
      (preimage_euclid2EquivProd_curvedSubgraph f hf.continuous τ)).comp
    (W1p.compMeasurePreservingL (M := 1 + (L : ℝ))
      (measurePreserving_graphFlattening f hf.continuous)
      (preimage_graphFlattening_normalSubgraph f hf.continuous τ)
      (lipschitzWith_graphFlattening hf).locallyLipschitz.locallyLipschitzOn
      (fun z _ ↦ norm_fderiv_graphFlattening_le' hf z))

/-- Smooth vertical cutoff equal to `1` for `z.fst ≤ τ / 3` and `0` for `z.fst ≥ 2 * τ / 3`. -/
private def stripVerticalCutoff (τ : ℝ) (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  1 - Real.smoothTransition ((z.fst - τ / 3) / (τ / 3))

private theorem contDiff_stripVerticalCutoff (τ : ℝ) :
    ContDiff ℝ ∞ (stripVerticalCutoff τ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.sub contDiff_const).div_const _))

private theorem stripVerticalCutoff_of_le {τ : ℝ} (hτ : 0 < τ) {z : WithLp 2 (ℝ × ℝ)}
    (hz : z.fst ≤ τ / 3) : stripVerticalCutoff τ z = 1 := by
  have hle : (z.fst - τ / 3) / (τ / 3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [stripVerticalCutoff, Real.smoothTransition.zero_of_nonpos hle]

private theorem stripVerticalCutoff_of_ge {τ : ℝ} (hτ : 0 < τ) {z : WithLp 2 (ℝ × ℝ)}
    (hz : 2 * τ / 3 ≤ z.fst) : stripVerticalCutoff τ z = 0 := by
  have hge : 1 ≤ (z.fst - τ / 3) / (τ / 3) :=
    (one_le_div (by positivity : 0 < τ / 3)).2 (by linarith)
  simp [stripVerticalCutoff, Real.smoothTransition.one_of_one_le hge]

private theorem exists_stripVerticalCutoff_bounds {τ : ℝ} (hτ : 0 < τ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ z, |stripVerticalCutoff τ z| ≤ M) ∧
      (∀ z, ‖∇ (stripVerticalCutoff τ) z‖ ≤ M) := by
  obtain ⟨C, hC⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  let c := (τ / 3)⁻¹
  have hc : 0 < c := inv_pos.2 (by positivity)
  let M := max (c * |C|) 1
  refine ⟨M, le_trans zero_le_one (le_max_right _ _), fun z ↦ ?_, fun z ↦ ?_⟩
  · have hle : |stripVerticalCutoff τ z| ≤ 1 := by
      rw [stripVerticalCutoff, abs_le]
      refine ⟨?_, ?_⟩ <;> linarith [Real.smoothTransition.nonneg ((z.fst - τ / 3) / (τ / 3)),
        Real.smoothTransition.le_one ((z.fst - τ / 3) / (τ / 3))]
    exact hle.trans (le_max_right _ _)
  · let g : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition ((t - τ / 3) / (τ / 3))
    have hg : ∀ t, HasDerivAt g
        (- (c * deriv Real.smoothTransition ((t - τ / 3) / (τ / 3)))) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s - τ / 3) / (τ / 3)) c t := by
        simpa only [c, one_div, id_eq] using
          ((hasDerivAt_id t).sub_const (τ / 3)).div_const (τ / 3)
      simpa only [g, mul_comm] using hlin.smoothTransition.const_sub 1
    have hfd : HasFDerivAt (stripVerticalCutoff τ)
        ((- (c * deriv Real.smoothTransition ((z.fst - τ / 3) / (τ / 3)))) •
          (WithLp.fstL 2 ℝ ℝ ℝ)) z :=
      (hg z.fst).comp_hasFDerivAt z (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
    rw [norm_gradient_eq_norm_fderiv, hfd.fderiv, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_mul, abs_of_pos hc]
    have h1 : c * |deriv Real.smoothTransition ((z.fst - τ / 3) / (τ / 3))| ≤ c * |C| :=
      mul_le_mul_of_nonneg_left ((hC _).trans (le_abs_self _)) hc.le
    have h2 : ‖WithLp.fstL 2 ℝ ℝ ℝ‖ ≤ 1 := WithLp.norm_fstL_le_one 2 ℝ ℝ ℝ
    exact ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)).trans
      (le_max_left _ _)

private def stripCutoffBound {τ : ℝ} (hτ : 0 < τ) : ℝ :=
  (exists_stripVerticalCutoff_bounds hτ).choose

private theorem stripCutoffBound_nonneg {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ stripCutoffBound hτ :=
  (exists_stripVerticalCutoff_bounds hτ).choose_spec.1

private theorem abs_stripVerticalCutoff_le {τ : ℝ} (hτ : 0 < τ) (z : WithLp 2 (ℝ × ℝ)) :
    |stripVerticalCutoff τ z| ≤ stripCutoffBound hτ :=
  (exists_stripVerticalCutoff_bounds hτ).choose_spec.2.1 z

private theorem norm_gradient_stripVerticalCutoff_le {τ : ℝ} (hτ : 0 < τ)
    (z : WithLp 2 (ℝ × ℝ)) :
    ‖∇ (stripVerticalCutoff τ) z‖ ≤ stripCutoffBound hτ :=
  (exists_stripVerticalCutoff_bounds hτ).choose_spec.2.2 z

private theorem normalStrip_le_normalHalfSpace (τ : ℝ) :
    normalStrip (E := ℝ) 0 τ ≤ normalHalfSpace (E := ℝ) 0 := fun z hz ↦
  (mem_normalHalfSpace 0 z).2 ((mem_normalStrip 0 τ z).1 hz).1

private theorem normalHalfSpace_inter_tsupport_stripVerticalCutoff_subset {τ : ℝ} (hτ : 0 < τ) :
    (normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))) ∩
        tsupport (stripVerticalCutoff τ) ⊆
      (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ))) := by
  have hts : tsupport (stripVerticalCutoff τ) ⊆ {z : WithLp 2 (ℝ × ℝ) | z.fst ≤ 2 * τ / 3} := by
    refine closure_minimal (fun z hz ↦ ?_)
      (isClosed_le (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst continuous_const)
    by_contra hnot
    rw [mem_ofPred_eq, not_le] at hnot
    exact hz (stripVerticalCutoff_of_ge hτ hnot.le)
  intro z hz
  exact (mem_normalStrip 0 τ z).2 ⟨(mem_normalHalfSpace 0 z).1 hz.1,
    (hts hz.2).trans_lt (by linarith)⟩

private def localizeCutoffToHalfSpace {τ : ℝ} (hτ : 0 < τ) :
    W1p volume (normalStrip (E := ℝ) 0 τ) 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := ℝ) 0) 2 :=
  W1p.localizeL (normalStrip_le_normalHalfSpace τ) (stripVerticalCutoff τ)
    (contDiff_stripVerticalCutoff τ) (stripCutoffBound_nonneg hτ)
    (fun z _ ↦ abs_stripVerticalCutoff_le hτ z)
    (fun z _ ↦ norm_gradient_stripVerticalCutoff_le hτ z)
    (normalHalfSpace_inter_tsupport_stripVerticalCutoff_subset hτ)

/-- **Canonical bottom-graph trace on a curved strip.** For a `LipschitzWith L` function `f` and
`τ > 0`, this is the continuous linear operator `W^{1,2}(S_τ) →L[ℝ] L²(ℝ)` obtained by
flattening `S_τ` onto `(0, τ) × ℝ`, multiplying by a smooth vertical cutoff equal to `1` near
`0` and `0` above `2τ / 3`, extending by `0` to the upper half-plane, and applying
`TauCeti.W1p.halfSpaceTrace`. -/
def curvedStripTrace {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {τ : ℝ} (hτ : 0 < τ) :
    W1p volume (curvedStripOpens f hf.continuous τ) 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  (W1p.halfSpaceTrace (E := ℝ) (p := 2) ENNReal.ofNat_ne_top 0).comp
    ((localizeCutoffToHalfSpace hτ).comp (flattenCurvedStripL hf τ))

private theorem curvedStripTrace_eq {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {τ : ℝ} (hτ : 0 < τ) (v : W1p volume (curvedStripOpens f hf.continuous τ) 2) :
    curvedStripTrace hf hτ v =
      W1p.halfSpaceTrace (E := ℝ) (p := 2) ENNReal.ofNat_ne_top 0
        (localizeCutoffToHalfSpace hτ (flattenCurvedStripL hf τ v)) :=
  rfl

private theorem continuousOn_of_open_cover_two {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X → Y} {S A₁ A₂ : Set X} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    (hcov : S ⊆ A₁ ∪ A₂) (hc₁ : ContinuousOn h (S ∩ A₁)) (hc₂ : ContinuousOn h (S ∩ A₂)) :
    ContinuousOn h S := by
  intro x hx
  rcases hcov hx with h1 | h2
  · have hnhd : 𝓝[S] x = 𝓝[S ∩ A₁] x := by
      rw [Set.inter_comm S A₁]
      exact (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hA₁.mem_nhds h1))).symm
    rw [ContinuousWithinAt, hnhd]
    exact hc₁ x ⟨hx, h1⟩
  · have hnhd : 𝓝[S] x = 𝓝[S ∩ A₂] x := by
      rw [Set.inter_comm S A₂]
      exact (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hA₂.mem_nhds h2))).symm
    rw [ContinuousWithinAt, hnhd]
    exact hc₂ x ⟨hx, h2⟩

private theorem fderiv_graphFlattening_symm_e1 {f : ℝ → ℝ} (hf : Continuous f)
    {z : WithLp 2 (ℝ × ℝ)}
    (hz : DifferentiableAt ℝ (graphFlattening f hf).symm z) :
    fderiv ℝ (graphFlattening f hf).symm z (WithLp.toLp 2 (1, 0)) =
      WithLp.toLp 2 (1, 0) := by
  have hz0 : WithLp.toLp 2 (z.fst, z.snd) = z := by
    apply (WithLp.ext_iff 2).2
    ext <;> simp
  have h1 := ((hasDerivAt_id z.fst).hasFDerivAt.prodMk
    (hasDerivAt_const z.fst z.snd).hasFDerivAt).hasDerivAt
  have hpath :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt).comp_hasDerivAt z.fst h1
  have hfd : HasFDerivAt (graphFlattening f hf).symm
      (fderiv ℝ (graphFlattening f hf).symm z) (WithLp.toLp 2 (z.fst, z.snd)) := by
    simpa only [hz0] using hz.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt z.fst hpath
  have hline : (fun t : ℝ ↦ (graphFlattening f hf).symm
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (id t, z.snd))) =
      fun t : ℝ ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (id t + f z.snd, z.snd) := by
    funext t
    apply (WithLp.ext_iff 2).2
    ext <;> simp
  have h1' := (((hasDerivAt_id z.fst).add_const (f z.snd)).hasFDerivAt.prodMk
    (hasDerivAt_const z.fst z.snd).hasFDerivAt).hasDerivAt
  have hline_deriv :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt).comp_hasDerivAt z.fst h1'
  dsimp only [Function.comp_def] at hcomp hline_deriv
  rw [hline] at hcomp
  simpa using hcomp.unique hline_deriv

/-- Shared pullback estimate for `R ∘ euclid2EquivProd.symm ∘ (graphFlattening f _).symm`:
pulling back `v` keeps the value `v (R (euclid2EquivProd.symm ((graphFlattening f _).symm z)))`
and bounds `(⟪∇ w z, (1, 0)⟫)^2 ≤ ‖∇ v (...)‖^2` almost everywhere. -/
private theorem pullback_value_and_partial_sq_le {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (R : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {V₁ V₂ : Opens (WithLp 2 (ℝ × ℝ))} {V₃ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hV₁₂ : (V₁ : Set (WithLp 2 (ℝ × ℝ))) = (graphFlattening f hf.continuous).symm ⁻¹' V₂)
    (hV₂₃ : (V₂ : Set (WithLp 2 (ℝ × ℝ))) =
      (euclid2EquivProd.symm.toAffineIsometryEquiv.trans R) ⁻¹' V₃)
    (v : W1p volume V₃ 2) :
    let Φ_R : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      euclid2EquivProd.symm.toAffineIsometryEquiv.trans R
    let u₁ := W1p.compAffineIsometryEquivL Φ_R hV₂₃ v
    let w := W1p.compMeasurePreservingL (M := 1 + (L : ℝ))
      (measurePreserving_graphFlattening_symm f hf.continuous) hV₁₂
      (lipschitzWith_graphFlattening_symm hf).locallyLipschitz.locallyLipschitzOn
      (fun z _ ↦ norm_fderiv_graphFlattening_symm_le hf z) u₁
    (W1p.value w =ᵐ[volume.restrict V₁]
      fun z ↦ W1p.value v (Φ_R ((graphFlattening f hf.continuous).symm z))) ∧
    (∀ᵐ z ∂volume.restrict V₁,
      (⟪W1p.gradient w z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 ≤
        ‖W1p.gradient v (Φ_R ((graphFlattening f hf.continuous).symm z))‖ ^ 2) := by
  intro Φ_R u₁ w
  let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hval_u₁ := (ae_restrict_iff' V₂.isOpen.measurableSet).1
    (W1p.value_compAffineIsometryEquivL_ae Φ_R hV₂₃ v)
  have hval_u₁' := (measurePreserving_graphFlattening_symm f
    hf.continuous).quasiMeasurePreserving.ae hval_u₁
  have hgrad_u₁ := (ae_restrict_iff' V₂.isOpen.measurableSet).1
    (W1p.gradient_compAffineIsometryEquivL_ae Φ_R hV₂₃ v)
  have hgrad_u₁' := (measurePreserving_graphFlattening_symm f
    hf.continuous).quasiMeasurePreserving.ae hgrad_u₁
  have hrad := ae_restrict_of_ae (μ := volume) (s := (V₁ : Set (WithLp 2 (ℝ × ℝ))))
    (lipschitzWith_graphFlattening_symm hf).ae_differentiableAt
  refine ⟨?_, ?_⟩
  · filter_upwards [W1p.value_compMeasurePreservingL_ae (M := 1 + (L : ℝ))
        (measurePreserving_graphFlattening_symm f hf.continuous) hV₁₂
        (lipschitzWith_graphFlattening_symm hf).locallyLipschitz.locallyLipschitzOn
        (fun z _ ↦ norm_fderiv_graphFlattening_symm_le hf z) u₁,
      ae_restrict_of_ae hval_u₁', ae_restrict_mem V₁.isOpen.measurableSet] with z hz1 hz2 hzV
    exact hz1.trans (hz2 (by rw [hV₁₂] at hzV; exact hzV))
  · filter_upwards [W1p.gradient_compMeasurePreservingL_ae (M := 1 + (L : ℝ))
        (measurePreserving_graphFlattening_symm f hf.continuous) hV₁₂
        (lipschitzWith_graphFlattening_symm hf).locallyLipschitz.locallyLipschitzOn
        (fun z _ ↦ norm_fderiv_graphFlattening_symm_le hf z) u₁,
      ae_restrict_of_ae hgrad_u₁', hrad, ae_restrict_mem V₁.isOpen.measurableSet] with
      z hz1 hz2 hdiff hzV
    have hzV₂ : (graphFlattening f hf.continuous).symm z ∈ (V₂ : Set (WithLp 2 (ℝ × ℝ))) := by
      rw [hV₁₂] at hzV
      exact hzV
    rw [hz1, ContinuousLinearMap.adjoint_inner_left,
      fderiv_graphFlattening_symm_e1 hf.continuous hdiff, hz2 hzV₂]
    have hcs := abs_real_inner_le_norm
      (Φ_R.linearIsometryEquiv.symm
        (W1p.gradient v (Φ_R ((graphFlattening f hf.continuous).symm z))))
      e₁
    have he1 : ‖e₁‖ = 1 := by simp [e₁]
    rw [he1, mul_one, LinearIsometryEquiv.norm_map] at hcs
    calc (⟪Φ_R.linearIsometryEquiv.symm
          (W1p.gradient v (Φ_R ((graphFlattening f hf.continuous).symm z))), e₁⟫_ℝ) ^ 2
        = |⟪Φ_R.linearIsometryEquiv.symm
            (W1p.gradient v (Φ_R ((graphFlattening f hf.continuous).symm z))), e₁⟫_ℝ| ^ 2 :=
          (sq_abs _).symm
      _ ≤ ‖W1p.gradient v (Φ_R ((graphFlattening f hf.continuous).symm z))‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2

private theorem flattenCurvedStripL_value_ae {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (τ : ℝ) (v : W1p volume (curvedStripOpens f hf.continuous τ) 2) :
    W1p.value (flattenCurvedStripL hf τ v) =ᵐ[volume.restrict (normalStrip (E := ℝ) 0 τ)]
      fun z ↦ W1p.value v (euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z)) := by
  have hpb := pullback_value_and_partial_sq_le hf
    (AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
    (preimage_graphFlattening_symm_flatCurvedStrip f hf.continuous τ)
    (by
      ext z
      simpa using Set.ext_iff.mp
        (preimage_euclid2EquivProd_symm_curvedStrip f hf.continuous τ) z)
    v
  exact hpb.1

/-- For a Sobolev function on the curved strip `S_τ` agreeing almost everywhere with a function `g`
continuous up to the bottom graph `{p | f (p 0) ≤ p 1 ∧ p 1 < f (p 0) + τ}`, the canonical
trace `curvedStripTrace` equals `x' ↦ g (x', f x')` almost everywhere on `ℝ`. -/
theorem curvedStripTrace_ae_eq_of_continuousOn {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {τ : ℝ} (hτ : 0 < τ)
    {v : W1p volume (curvedStripOpens f hf.continuous τ) 2}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g {p | f (p 0) ≤ p 1 ∧ p 1 < f (p 0) + τ})
    (hv : W1p.value v =ᵐ[volume.restrict (curvedStrip f τ)] g) :
    ∀ᵐ x' : ℝ ∂volume, curvedStripTrace hf hτ v x' = g (WithLp.toLp 2 ![x', f x']) := by
  let w := flattenCurvedStripL hf τ v
  let wLoc := localizeCutoffToHalfSpace hτ w
  let φ : WithLp 2 (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z)
  have hφ_cont : Continuous φ :=
    euclid2EquivProd.symm.continuous.comp (graphFlattening f hf.continuous).symm.continuous
  have hφ_mp : MeasurePreserving φ volume volume :=
    measurePreserving_euclid2EquivProd_symm.comp
      (measurePreserving_graphFlattening_symm f hf.continuous)
  have hw_ae : W1p.value w =ᵐ[volume.restrict (normalStrip (E := ℝ) 0 τ)] fun z ↦ g (φ z) := by
    have hv' := (ae_restrict_iff' (curvedStripOpens f hf.continuous τ).isOpen.measurableSet).1 hv
    have hv'' := hφ_mp.quasiMeasurePreserving.ae hv'
    filter_upwards [flattenCurvedStripL_value_ae hf τ v, ae_restrict_of_ae hv'',
      ae_restrict_mem (normalStrip (E := ℝ) 0 τ).isOpen.measurableSet] with z hz1 hz2 hzS
    have hmem : φ z ∈ curvedStrip f τ := by
      have hzS' : 0 < z.fst ∧ z.fst < τ := by
        simpa only [mem_normalStrip, WithLp.ofLp_fst] using (mem_normalStrip 0 τ z).1 hzS
      simp only [mem_curvedStrip, φ, euclid2EquivProd_symm_apply, graphFlattening_symm_apply,
        WithLp.toLp_fst, WithLp.toLp_snd, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero]
      exact ⟨by linarith [hzS'.1], by linarith [hzS'.2]⟩
    exact hz1.trans (hz2 hmem)
  let h : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦
    if z.fst < τ then stripVerticalCutoff τ z * g (φ z) else 0
  have hcont : ContinuousOn h {z | 0 ≤ z.fst} := by
    let S : Set (WithLp 2 (ℝ × ℝ)) := {z | 0 ≤ z.fst}
    let A₁ : Set (WithLp 2 (ℝ × ℝ)) := {z | z.fst < τ}
    let A₂ : Set (WithLp 2 (ℝ × ℝ)) := {z | 2 * τ / 3 < z.fst}
    have hA₁ : IsOpen A₁ := isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst continuous_const
    have hA₂ : IsOpen A₂ := isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst
    have hcov : S ⊆ A₁ ∪ A₂ := fun z _ ↦ by
      rcases lt_or_ge z.fst τ with hz | hz
      · exact Or.inl hz
      · exact Or.inr (show 2 * τ / 3 < z.fst from by linarith)
    have hc₁ : ContinuousOn h (S ∩ A₁) := by
      have hg' : ContinuousOn (fun z ↦ stripVerticalCutoff τ z * g (φ z)) (S ∩ A₁) := by
        refine (contDiff_stripVerticalCutoff τ).continuous.continuousOn.mul
          (hg.comp hφ_cont.continuousOn fun z hz ↦ ?_)
        simp only [mem_inter_iff, mem_ofPred_eq, S, A₁] at hz
        simp only [mem_ofPred_eq, φ, euclid2EquivProd_symm_apply, graphFlattening_symm_apply,
          WithLp.toLp_fst, WithLp.toLp_snd, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val_zero]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact hg'.congr fun z hz ↦ by
        have hlt : z.fst < τ := hz.2
        simp [h, hlt]
    have hc₂ : ContinuousOn h (S ∩ A₂) := by
      refine continuousOn_const (c := (0 : ℝ)).congr fun z hz ↦ ?_
      have hge : 2 * τ / 3 ≤ z.fst := le_of_lt hz.2
      by_cases hlt : z.fst < τ
      · simp [h, hlt, stripVerticalCutoff_of_ge hτ hge]
      · simp [h, hlt]
    exact continuousOn_of_open_cover_two hA₁ hA₂ hcov hc₁ hc₂
  have hloc_ae : W1p.value wLoc =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)] h := by
    have hval_loc := W1p.value_localizeL_ae (normalStrip_le_normalHalfSpace τ)
      (contDiff_stripVerticalCutoff τ) (stripCutoffBound_nonneg hτ)
      (fun z _ ↦ abs_stripVerticalCutoff_le hτ z)
      (fun z _ ↦ norm_gradient_stripVerticalCutoff_le hτ z)
      (normalHalfSpace_inter_tsupport_stripVerticalCutoff_subset hτ) w
    have hw_ae' := (ae_restrict_iff' (normalStrip (E := ℝ) 0 τ).isOpen.measurableSet).1 hw_ae
    filter_upwards [hval_loc, ae_restrict_of_ae hw_ae',
      ae_restrict_mem (normalHalfSpace (E := ℝ) 0).isOpen.measurableSet] with z hz1 hz2 hzH
    dsimp only [wLoc, localizeCutoffToHalfSpace]
    rw [hz1]
    by_cases hzS : z ∈ (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ)))
    · have hlt : z.fst < τ := (mem_normalStrip 0 τ z).1 hzS |>.2
      rw [indicator_of_mem hzS, smul_eq_mul, hz2 hzS]
      simp [h, hlt]
    · have hnotlt : ¬ z.fst < τ := fun hlt ↦
        hzS ((mem_normalStrip 0 τ z).2 ⟨(mem_normalHalfSpace 0 z).1 hzH, hlt⟩)
      rw [indicator_of_notMem hzS]
      simp [h, hnotlt]
  filter_upwards [W1p.halfSpaceTrace_apply_ae_of_continuousOn (E := ℝ) ENNReal.ofNat_ne_top 0
      hcont hloc_ae] with x' hx'
  rw [curvedStripTrace_eq hf hτ v, hx']
  have hzero_le : (WithLp.toLp 2 ((0 : ℝ), x')).fst ≤ τ / 3 := by
    simp only [WithLp.toLp_fst]
    positivity
  have hφ0 : φ (WithLp.toLp 2 (0, x')) = WithLp.toLp 2 ![x', f x'] := by
    ext i
    fin_cases i <;> simp [φ]
  simp [h, hτ, stripVerticalCutoff_of_le hτ hzero_le, hφ0]

/-- **Extension across the graph for zero-trace curved-strip functions.** If
`v ∈ W^{1,2}(S_τ)` has `curvedStripTrace hf hτ v = 0`, then `v` admits a Sobolev extension
`vExt ∈ W^{1,2}({p | p 1 < f (p 0) + τ})` across the graph `p 1 = f (p 0)` which agrees with `v`
almost everywhere on `S_τ` and vanishes almost everywhere on `{p | p 1 ≤ f (p 0)}`. -/
theorem exists_w1p_extension_across_graph_of_curvedStripTrace_eq_zero
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {τ : ℝ} (hτ : 0 < τ)
    {v : W1p volume (curvedStripOpens f hf.continuous τ) 2}
    (hv : curvedStripTrace hf hτ v = 0) :
    ∃ vExt : W1p volume (curvedSubgraphOpens f hf.continuous τ) 2,
      W1p.value vExt =ᵐ[volume.restrict (curvedStrip f τ)] W1p.value v ∧
      ∀ᵐ p ∂volume.restrict (curvedSubgraph f τ), p 1 ≤ f (p 0) → W1p.value vExt p = 0 := by
  let w := flattenCurvedStripL hf τ v
  let wLoc := localizeCutoffToHalfSpace hτ w
  have hwLoc_trace : W1p.halfSpaceTrace (E := ℝ) (p := 2) ENNReal.ofNat_ne_top 0 wLoc = 0 := by
    rwa [← curvedStripTrace_eq hf hτ v]
  have hwLoc_mem : wLoc ∈ w1p0Submodule volume (normalHalfSpace (E := ℝ) 0) 2 :=
    (W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero ENNReal.ofNat_ne_top 0 wLoc).2 hwLoc_trace
  let W₁ : W1p volume (⊤ : Opens (WithLp 2 (ℝ × ℝ))) 2 :=
    (W1p0.extendByZeroL (le_top : normalHalfSpace (E := ℝ) 0 ≤ ⊤) ⟨wLoc, hwLoc_mem⟩ :
      W1p volume (⊤ : Opens (WithLp 2 (ℝ × ℝ))) 2)
  let Ωflat := normalSubgraphOpens τ
  let W₁_res : W1p volume Ωflat 2 := W1p.restrictL le_top W₁
  let ψc : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ 1 - stripVerticalCutoff τ z
  have hψc : ContDiff ℝ ∞ ψc := contDiff_const.sub (contDiff_stripVerticalCutoff τ)
  have hM : 0 ≤ 1 + stripCutoffBound hτ := add_nonneg zero_le_one (stripCutoffBound_nonneg hτ)
  have hψcM : ∀ z ∈ Ωflat, |ψc z| ≤ 1 + stripCutoffBound hτ := fun z _ ↦ by
    have h1 := abs_le.1 (abs_stripVerticalCutoff_le hτ z)
    rw [abs_le]
    constructor <;> linarith
  have hψc_grad : ∀ z ∈ Ωflat, ‖∇ ψc z‖ ≤ 1 + stripCutoffBound hτ := fun z _ ↦ by
    have hgrad : ∇ ψc z = -∇ (stripVerticalCutoff τ) z := by
      apply (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × ℝ))).injective
      have hfd : HasFDerivAt ψc (-fderiv ℝ (stripVerticalCutoff τ) z) z :=
        ((contDiff_stripVerticalCutoff τ).differentiable (by simp) z).hasFDerivAt.const_sub 1
      rw [toDual_gradient, map_neg, toDual_gradient, hfd.fderiv]
    rw [hgrad, norm_neg]
    exact (norm_gradient_stripVerticalCutoff_le hτ z).trans (le_add_of_nonneg_left zero_le_one)
  have hsupp : (Ωflat : Set (WithLp 2 (ℝ × ℝ))) ∩ tsupport ψc ⊆
      (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ))) := by
    have hts : tsupport ψc ⊆ {z : WithLp 2 (ℝ × ℝ) | τ / 3 ≤ z.fst} := by
      refine closure_minimal (fun z hz ↦ ?_)
        (isClosed_le continuous_const (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst)
      by_contra hnot
      rw [mem_ofPred_eq, not_le] at hnot
      exact hz (by simp [ψc, stripVerticalCutoff_of_le hτ hnot.le])
    intro z hz
    have hts_z : τ / 3 ≤ z.fst := hts hz.2
    have hz0 : 0 < z.fst := by linarith
    have hz1 : z.fst < τ := (mem_normalSubgraphOpens τ z).1 hz.1
    exact (mem_normalStrip 0 τ z).2
      ⟨by simpa only [WithLp.ofLp_fst] using hz0, by simpa only [WithLp.ofLp_fst] using hz1⟩
  have hSΩ : normalStrip (E := ℝ) 0 τ ≤ Ωflat := fun z hz ↦
    (mem_normalSubgraphOpens τ z).2
      (by simpa only [WithLp.ofLp_fst] using ((mem_normalStrip 0 τ z).1 hz).2)
  let W₂ : W1p volume Ωflat 2 := W1p.localizeL hSΩ ψc hψc hM
    (fun z hz ↦ hψcM z (hSΩ hz)) (fun z hz ↦ hψc_grad z (hSΩ hz)) hsupp w
  let Wflat : W1p volume Ωflat 2 := W₁_res + W₂
  let vExt := unflattenSubgraphL hf τ Wflat
  have hvExt_val : W1p.value vExt =ᵐ[volume.restrict (curvedSubgraph f τ)]
      fun p ↦ W1p.value Wflat (graphFlattening f hf.continuous (euclid2EquivProd p)) := by
    have h1 := W1p.value_compAffineIsometryEquivL_ae euclid2EquivProd.toAffineIsometryEquiv
      (preimage_euclid2EquivProd_curvedSubgraph f hf.continuous τ)
      (W1p.compMeasurePreservingL (M := 1 + (L : ℝ))
        (measurePreserving_graphFlattening f hf.continuous)
        (preimage_graphFlattening_normalSubgraph f hf.continuous τ)
        (lipschitzWith_graphFlattening hf).locallyLipschitz.locallyLipschitzOn
        (fun z _ ↦ norm_fderiv_graphFlattening_le' hf z) Wflat)
    have h2 := W1p.value_compMeasurePreservingL_ae (M := 1 + (L : ℝ))
      (measurePreserving_graphFlattening f hf.continuous)
      (preimage_graphFlattening_normalSubgraph f hf.continuous τ)
      (lipschitzWith_graphFlattening hf).locallyLipschitz.locallyLipschitzOn
      (fun z _ ↦ norm_fderiv_graphFlattening_le' hf z) Wflat
    have h2' := (ae_restrict_iff'
      (flatCurvedSubgraphOpens f hf.continuous τ).isOpen.measurableSet).1 h2
    have h2'' := measurePreserving_euclid2EquivProd.quasiMeasurePreserving.ae h2'
    filter_upwards [h1, ae_restrict_of_ae h2'',
      ae_restrict_mem (curvedSubgraphOpens f hf.continuous τ).isOpen.measurableSet] with
      p hp1 hp2 hpS
    exact hp1.trans (hp2 (by simpa [mem_flatCurvedSubgraphOpens] using hpS))
  have hWflat_ae : W1p.value Wflat =ᵐ[volume.restrict (Ωflat : Set (WithLp 2 (ℝ × ℝ)))]
      fun z ↦ (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ))).indicator (W1p.value w) z := by
    have hW₁_val : W1p.value W₁_res =ᵐ[volume.restrict (Ωflat : Set (WithLp 2 (ℝ × ℝ)))]
        fun z ↦ (normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))).indicator
          (W1p.value wLoc) z := by
      have hW₁_top := coeFn_extendByZeroLpₗᵢ ℝ
        (normalHalfSpace (E := ℝ) 0).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : normalHalfSpace (E := ℝ) 0 ≤ ⊤))
        (W1p.value wLoc)
      have hW₁_top' : ⇑(W1p.value W₁) =ᵐ[volume.restrict (⊤ : Opens (WithLp 2 (ℝ × ℝ)))]
          (normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))).indicator (W1p.value wLoc) := by
        dsimp only [W₁]
        rw [W1p0.value_extendByZeroL]
        exact hW₁_top
      exact (W1p.value_restrictL_ae le_top W₁).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr le_top) hW₁_top')
    have hwLoc_val := W1p.value_localizeL_ae (normalStrip_le_normalHalfSpace τ)
      (contDiff_stripVerticalCutoff τ) (stripCutoffBound_nonneg hτ)
      (fun z _ ↦ abs_stripVerticalCutoff_le hτ z)
      (fun z _ ↦ norm_gradient_stripVerticalCutoff_le hτ z)
      (normalHalfSpace_inter_tsupport_stripVerticalCutoff_subset hτ) w
    have hwLoc_ind : (normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))).indicator
          (W1p.value wLoc) =ᵐ[volume]
        (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ))).indicator
          (fun z ↦ stripVerticalCutoff τ z * W1p.value w z) := by
      have h1 := (ae_eq_restrict_iff_indicator_ae_eq
        (normalHalfSpace (E := ℝ) 0).isOpen.measurableSet).1 hwLoc_val
      refine h1.trans (Eventually.of_forall fun z ↦ ?_)
      by_cases hzH : z ∈ (normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ)))
      · by_cases hzS : z ∈ (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ)))
        · simp [indicator_of_mem hzH, indicator_of_mem hzS]
        · simp [indicator_of_mem hzH, indicator_of_notMem hzS]
      · have hzS : z ∉ (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ))) :=
          fun h ↦ hzH (normalStrip_le_normalHalfSpace τ h)
        simp [indicator_of_notMem hzH, indicator_of_notMem hzS]
    have hW₂_val := W1p.value_localizeL_ae hSΩ hψc hM
      (fun z hz ↦ hψcM z (hSΩ hz)) (fun z hz ↦ hψc_grad z (hSΩ hz)) hsupp w
    filter_upwards [W1p.value_add_ae W₁_res W₂, hW₁_val, ae_restrict_of_ae hwLoc_ind,
      hW₂_val] with z hadd h1 h2 h3
    rw [hadd, Pi.add_apply, h1, h2, h3]
    by_cases hzS : z ∈ (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ)))
    · simp only [indicator_of_mem hzS, smul_eq_mul, ψc]
      ring
    · simp [indicator_of_notMem hzS]
  have hΦ_mp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦
      graphFlattening f hf.continuous (euclid2EquivProd p)) volume volume :=
    (measurePreserving_graphFlattening f hf.continuous).comp measurePreserving_euclid2EquivProd
  have hWflat_comp := hΦ_mp.quasiMeasurePreserving.ae
    ((ae_restrict_iff' Ωflat.isOpen.measurableSet).1 hWflat_ae)
  have hv_back_comp := hΦ_mp.quasiMeasurePreserving.ae
    ((ae_restrict_iff' (normalStrip (E := ℝ) 0 τ).isOpen.measurableSet).1
      (flattenCurvedStripL_value_ae hf τ v))
  refine ⟨vExt, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hp ↦ hp.2) hvExt_val,
      ae_restrict_of_ae hWflat_comp, ae_restrict_of_ae hv_back_comp,
      ae_restrict_mem (curvedStripOpens f hf.continuous τ).isOpen.measurableSet] with
      p hp1 hp2 hp3 hpS
    have hzΩ : graphFlattening f hf.continuous (euclid2EquivProd p) ∈
        (Ωflat : Set (WithLp 2 (ℝ × ℝ))) := by
      simp only [SetLike.mem_coe, Ωflat, mem_normalSubgraphOpens, graphFlattening_apply,
        euclid2EquivProd_apply, WithLp.toLp_fst, WithLp.toLp_snd]
      linarith [hpS.2]
    have hzS : graphFlattening f hf.continuous (euclid2EquivProd p) ∈
        (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ))) := by
      simp only [SetLike.mem_coe, mem_normalStrip, graphFlattening_apply,
        euclid2EquivProd_apply, WithLp.toLp_fst, WithLp.toLp_snd]
      exact ⟨by linarith [hpS.1], by linarith [hpS.2]⟩
    rw [hp1, hp2 hzΩ, indicator_of_mem hzS, hp3 hzS]
    simp only [Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  · filter_upwards [hvExt_val, ae_restrict_of_ae hWflat_comp,
      ae_restrict_mem (curvedSubgraphOpens f hf.continuous τ).isOpen.measurableSet] with
      p hp1 hp2 hpG hple
    have hzΩ : graphFlattening f hf.continuous (euclid2EquivProd p) ∈
        (Ωflat : Set (WithLp 2 (ℝ × ℝ))) := by
      simp only [SetLike.mem_coe, Ωflat, mem_normalSubgraphOpens, graphFlattening_apply,
        euclid2EquivProd_apply, WithLp.toLp_fst, WithLp.toLp_snd]
      linarith [hpG]
    have hz_notS : graphFlattening f hf.continuous (euclid2EquivProd p) ∉
        (normalStrip (E := ℝ) 0 τ : Set (WithLp 2 (ℝ × ℝ))) := by
      simp only [SetLike.mem_coe, mem_normalStrip, graphFlattening_apply,
        euclid2EquivProd_apply, WithLp.toLp_fst, WithLp.toLp_snd, not_and]
      intro hlt
      linarith
    rw [hp1, hp2 hzΩ, indicator_of_notMem hz_notS]

/-- Shared transfer of the flat strip Poincaré inequality to a local chart image `S_out` via an
affine isometry `R`. -/
private theorem chart_poincare_of_flat_vanishing {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (R : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (I : Opens ℝ) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    {Ω_out : Opens (EuclideanSpace ℝ (Fin 2))}
    (u_out : W1p volume Ω_out 2)
    {S_out : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_open : IsOpen S_out) (hS_sub : S_out ⊆ Ω_out)
    {w : W1p volume (rectStripOpens (-ε) τ I) 2}
    (hw_van : ∀ᵐ z ∂volume.restrict (rectStrip (-ε) 0 (I : Set ℝ)), W1p.value w z = 0)
    (hT_pre : (fun z ↦ R (euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z))) ⁻¹'
        S_out = rectStrip 0 τ (I : Set ℝ))
    (hval_pb : W1p.value w =ᵐ[volume.restrict (rectStrip 0 τ (I : Set ℝ))]
      fun z ↦ W1p.value u_out
        (R (euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z))))
    (hgrad_pb : ∀ᵐ z ∂volume.restrict (rectStrip 0 τ (I : Set ℝ)),
      (⟪W1p.gradient w z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 ≤
        ‖W1p.gradient u_out
          (R (euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z)))‖ ^ 2) :
    ∫ y in S_out, (W1p.value u_out y) ^ 2 ≤
      τ ^ 2 * ∫ y in S_out, ‖W1p.gradient u_out y‖ ^ 2 := by
  let Φ_R : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    euclid2EquivProd.symm.toAffineIsometryEquiv.trans R
  let T : WithLp 2 (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ Φ_R ((graphFlattening f hf.continuous).symm z)
  have hT_mp : MeasurePreserving T volume volume :=
    Φ_R.measurePreserving.comp (measurePreserving_graphFlattening_symm f hf.continuous)
  have hT_emb : MeasurableEmbedding T :=
    Φ_R.toHomeomorph.measurableEmbedding.comp
      (graphFlattening f hf.continuous).symm.measurableEmbedding
  have hflat := integral_sq_le_tau_sq_mul_integral_partial_sq_flatStrip I hε hτ w hw_van
  have hS_le_rect : rectStripOpens 0 τ I ≤ rectStripOpens (-ε) τ I :=
    rectStrip_mono_left (by linarith)
  have hval_int : ∫ z in rectStrip 0 τ (I : Set ℝ), (W1p.value w z) ^ 2 =
      ∫ y in S_out, (W1p.value u_out y) ^ 2 := by
    have h1 : ∫ z in rectStrip 0 τ (I : Set ℝ), (W1p.value w z) ^ 2 =
        ∫ z in rectStrip 0 τ (I : Set ℝ), (W1p.value u_out (T z)) ^ 2 :=
      integral_congr_ae (hval_pb.mono fun z hz ↦ by simp [T, Φ_R, hz])
    rw [h1, ← hT_pre]
    exact hT_mp.setIntegral_preimage_emb hT_emb (fun y ↦ (W1p.value u_out y) ^ 2) S_out
  have hgrad_int : ∫ z in rectStrip 0 τ (I : Set ℝ),
        (⟪W1p.gradient w z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 ≤
      ∫ y in S_out, ‖W1p.gradient u_out y‖ ^ 2 := by
    have hcomp : MeasurePreserving T (volume.restrict (rectStrip 0 τ (I : Set ℝ)))
        (volume.restrict S_out) := by
      rw [← hT_pre]
      exact hT_mp.restrict_preimage hS_open.measurableSet
    have hL : Integrable (fun z ↦ (⟪W1p.gradient w z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2)
        (volume.restrict (rectStrip 0 τ (I : Set ℝ))) := by
      have hsub : rectStrip 0 τ (I : Set ℝ) ⊆ (rectStripOpens (-ε) τ I : Set _) :=
        SetLike.coe_subset_coe.2 hS_le_rect
      have hu_int : Integrable (fun z ↦ ‖W1p.gradient w z‖ ^ 2)
          (volume.restrict (rectStrip 0 τ (I : Set ℝ))) :=
        (Lp.memLp (W1p.gradient w)).norm.integrable_sq.mono_measure
          (Measure.restrict_mono hsub le_rfl)
      refine hu_int.mono'
        ((((Lp.memLp (W1p.gradient w)).aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hsub le_rfl)).inner
          aestronglyMeasurable_const).pow 2) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_pow, sq_abs]
      have hcs := abs_real_inner_le_norm (W1p.gradient w z) (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
      have he1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
      rw [he1, mul_one] at hcs
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hR : Integrable (fun z ↦ ‖W1p.gradient u_out (T z)‖ ^ 2)
        (volume.restrict (rectStrip 0 τ (I : Set ℝ))) :=
      (hcomp.integrable_comp_emb hT_emb).2
        ((Lp.memLp (W1p.gradient u_out)).norm.integrable_sq.mono_measure
          (Measure.restrict_mono hS_sub le_rfl))
    have hle : ∫ z in rectStrip 0 τ (I : Set ℝ),
          (⟪W1p.gradient w z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 ≤
        ∫ z in rectStrip 0 τ (I : Set ℝ), ‖W1p.gradient u_out (T z)‖ ^ 2 :=
      integral_mono_ae hL hR hgrad_pb
    refine hle.trans_eq ?_
    rw [← hT_pre]
    exact hT_mp.setIntegral_preimage_emb hT_emb (fun y ↦ ‖W1p.gradient u_out y‖ ^ 2) S_out
  calc ∫ y in S_out, (W1p.value u_out y) ^ 2
      = ∫ z in rectStrip 0 τ (I : Set ℝ), (W1p.value w z) ^ 2 := hval_int.symm
    _ ≤ τ ^ 2 * ∫ z in rectStrip 0 τ (I : Set ℝ),
          (⟪W1p.gradient w z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 := hflat
    _ ≤ τ ^ 2 * ∫ y in S_out, ‖W1p.gradient u_out y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hgrad_int (sq_nonneg _)

/-- **Part (ii): Global curved-strip Poincaré inequality.**
For a Lipschitz function `f : ℝ → ℝ` and `τ > 0`, every `v ∈ W^{1,2}(S_τ)` with zero canonical
bottom-graph trace `curvedStripTrace hf hτ v = 0` satisfies
`∫ y in curvedStrip f τ, (W1p.value v y) ^ 2 ≤`
`τ ^ 2 * ∫ y in curvedStrip f τ, ‖W1p.gradient v y‖ ^ 2`. -/
theorem curvedStrip_poincare {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {τ : ℝ} (hτ : 0 < τ) (v : W1p volume (curvedStripOpens f hf.continuous τ) 2)
    (hv : curvedStripTrace hf hτ v = 0) :
    ∫ y in curvedStrip f τ, (W1p.value v y) ^ 2 ≤
      τ ^ 2 * ∫ y in curvedStrip f τ, ‖W1p.gradient v y‖ ^ 2 := by
  obtain ⟨vExt, hvExt_strip, hvExt_below⟩ :=
    exists_w1p_extension_across_graph_of_curvedStripTrace_eq_zero hf hτ hv
  let R := AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  let Φ_R : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    euclid2EquivProd.symm.toAffineIsometryEquiv.trans R
  have hpre_sub : (normalSubgraphOpens τ : Set (WithLp 2 (ℝ × ℝ))) =
      (graphFlattening f hf.continuous).symm ⁻¹'
        (flatCurvedSubgraphOpens f hf.continuous τ : Set (WithLp 2 (ℝ × ℝ))) := by
    ext z
    simp only [mem_preimage, SetLike.mem_coe, mem_normalSubgraphOpens,
      mem_flatCurvedSubgraphOpens, graphFlattening_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hpre_sub2 : (flatCurvedSubgraphOpens f hf.continuous τ : Set (WithLp 2 (ℝ × ℝ))) =
      Φ_R ⁻¹' (curvedSubgraphOpens f hf.continuous τ : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z
    simp [mem_flatCurvedSubgraphOpens, Φ_R, R]
  have hpbExt := pullback_value_and_partial_sq_le hf R hpre_sub hpre_sub2 vExt
  dsimp only at hpbExt
  let wSub : W1p volume (normalSubgraphOpens τ) 2 :=
    W1p.compMeasurePreservingL (M := 1 + (L : ℝ))
      (measurePreserving_graphFlattening_symm f hf.continuous) hpre_sub
      (lipschitzWith_graphFlattening_symm hf).locallyLipschitz.locallyLipschitzOn
      (fun z _ ↦ norm_fderiv_graphFlattening_symm_le hf z)
      (W1p.compAffineIsometryEquivL Φ_R hpre_sub2 vExt)
  have hrect_sub : rectStripOpens (-1) τ ⊤ ≤ normalSubgraphOpens τ := fun z hz ↦
    (mem_normalSubgraphOpens τ z).2 ((mem_rectStripOpens (-1) τ ⊤ z).1 hz).2.1
  let w := W1p.restrictL hrect_sub wSub
  have hT_mp : MeasurePreserving (fun z ↦ Φ_R ((graphFlattening f hf.continuous).symm z))
      volume volume :=
    Φ_R.measurePreserving.comp (measurePreserving_graphFlattening_symm f hf.continuous)
  have hval1' := (ae_restrict_iff' (normalSubgraphOpens τ).isOpen.measurableSet).1 hpbExt.1
  have hw_van : ∀ᵐ z ∂volume.restrict (rectStrip (-1) 0 (⊤ : Opens ℝ)), W1p.value w z = 0 := by
    have hw_sub := ae_restrict_of_ae_restrict_of_subset
      (rectStrip_mono_right (a := -1) (b₁ := 0) (b₂ := τ) (I := (⊤ : Set ℝ)) hτ.le)
      (W1p.value_restrictL_ae hrect_sub wSub)
    have hbelow' := (ae_restrict_iff'
      (curvedSubgraphOpens f hf.continuous τ).isOpen.measurableSet).1 hvExt_below
    have hbelow'' := hT_mp.quasiMeasurePreserving.ae hbelow'
    filter_upwards [hw_sub, ae_restrict_of_ae hval1', ae_restrict_of_ae hbelow'',
      ae_restrict_mem (rectStripOpens (-1) 0 ⊤).isOpen.measurableSet] with z hz1 hz2 hz3 hzR
    have hzN : z ∈ (normalSubgraphOpens τ : Set (WithLp 2 (ℝ × ℝ))) :=
      hrect_sub ⟨hzR.1, hzR.2.1.trans hτ, hzR.2.2⟩
    have hTz : Φ_R ((graphFlattening f hf.continuous).symm z) ∈ curvedSubgraph f τ := by
      have hzN' : z.fst < τ := (mem_normalSubgraphOpens τ z).1 hzN
      simp only [mem_curvedSubgraph, Φ_R, R, AffineIsometryEquiv.coe_trans, Function.comp_apply,
        AffineIsometryEquiv.coe_refl, id_eq, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        euclid2EquivProd_symm_apply, graphFlattening_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
      linarith [hzN']
    have hle : (Φ_R ((graphFlattening f hf.continuous).symm z)) 1 ≤
        f ((Φ_R ((graphFlattening f hf.continuous).symm z)) 0) := by
      simp only [Φ_R, R, AffineIsometryEquiv.coe_trans, Function.comp_apply,
        AffineIsometryEquiv.coe_refl, id_eq, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        euclid2EquivProd_symm_apply, graphFlattening_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
      linarith [hzR.2.1]
    rw [hz1, hz2 hzN, hz3 hTz hle]
  have hT_pre : (fun z ↦ R (euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z))) ⁻¹'
      curvedStrip f τ = rectStrip 0 τ (⊤ : Opens ℝ) := by
    ext z
    simp only [mem_preimage, mem_curvedStrip, mem_rectStrip, Opens.coe_top, mem_univ, and_true,
      R, AffineIsometryEquiv.coe_refl, id_eq, euclid2EquivProd_symm_apply,
      graphFlattening_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hS_le_rect : rectStripOpens 0 τ ⊤ ≤ rectStripOpens (-1) τ ⊤ :=
    rectStrip_mono_left (by linarith)
  have hsub_strip : curvedStripOpens f hf.continuous τ ≤ curvedSubgraphOpens f hf.continuous τ :=
    fun _ hp ↦ hp.2
  have hv_ext_eq : W1p.restrictL hsub_strip vExt = v :=
    W1p.restrictL_eq_of_value_ae_eq hsub_strip hvExt_strip
  have hvExt_grad : W1p.gradient vExt =ᵐ[volume.restrict (curvedStrip f τ)] W1p.gradient v := by
    have h1 := W1p.gradient_restrictL_ae hsub_strip vExt
    rw [hv_ext_eq] at h1
    exact h1.symm
  have hval_pb : W1p.value w =ᵐ[volume.restrict (rectStrip 0 τ (⊤ : Opens ℝ))]
      fun z ↦ W1p.value v
        (R (euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z))) := by
    have hvExt' := hT_mp.quasiMeasurePreserving.ae
      ((ae_restrict_iff' (curvedStripOpens f hf.continuous τ).isOpen.measurableSet).1 hvExt_strip)
    have hw_res := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hS_le_rect) (W1p.value_restrictL_ae hrect_sub wSub)
    filter_upwards [hw_res, ae_restrict_of_ae hval1', ae_restrict_of_ae hvExt',
      ae_restrict_mem (rectStripOpens 0 τ ⊤).isOpen.measurableSet] with z hz1 hz2 hz3 hzS
    have hzN : z ∈ (normalSubgraphOpens τ : Set (WithLp 2 (ℝ × ℝ))) :=
      hrect_sub (hS_le_rect hzS)
    have hTz : Φ_R ((graphFlattening f hf.continuous).symm z) ∈ curvedStrip f τ := by
      rwa [← hT_pre] at hzS
    rw [hz1, hz2 hzN, hz3 hTz]
    rfl
  have hgrad_pb : ∀ᵐ z ∂volume.restrict (rectStrip 0 τ (⊤ : Opens ℝ)),
      (⟪W1p.gradient w z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 ≤
        ‖W1p.gradient v
          (R (euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z)))‖ ^ 2 := by
    have hgrad_sub := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hS_le_rect) (W1p.gradient_restrictL_ae hrect_sub wSub)
    have hgrad_pb' := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 (show rectStripOpens 0 τ ⊤ ≤ normalSubgraphOpens τ from
        hS_le_rect.trans hrect_sub)) hpbExt.2
    have hvExt_grad' := hT_mp.quasiMeasurePreserving.ae
      ((ae_restrict_iff' (curvedStripOpens f hf.continuous τ).isOpen.measurableSet).1 hvExt_grad)
    filter_upwards [hgrad_sub, hgrad_pb', ae_restrict_of_ae hvExt_grad',
      ae_restrict_mem (rectStripOpens 0 τ ⊤).isOpen.measurableSet] with z hz1 hz2 hz3 hzS
    have hTz : Φ_R ((graphFlattening f hf.continuous).symm z) ∈ curvedStrip f τ := by
      rwa [← hT_pre] at hzS
    rw [hz1]
    exact hz2.trans_eq (by rw [hz3 hTz]; rfl)
  exact chart_poincare_of_flat_vanishing hf R ⊤ zero_lt_one hτ v
    (curvedStripOpens f hf.continuous τ).isOpen Subset.rfl hw_van hT_pre hval_pb hgrad_pb

/-- **Local bounded-interval curved-strip Poincaré inequality (Part (iv)).** Let
`Ω : Opens (EuclideanSpace ℝ (Fin 2))`, `u : W1p0 volume Ω 2`, let `R` be an affine isometry of
`EuclideanSpace ℝ (Fin 2)`, `I : Opens ℝ`, `f : ℝ → ℝ` `LipschitzWith L`, `ε > 0`, `a > 0`, and
`0 < τ ≤ a`. Assume that in the chart `U := R '' {p | p 0 ∈ I ∧ f (p 0) - ε < p 1 < f (p 0) + a}`
we have `Ω ∩ U = R '' {p | p 0 ∈ I ∧ f (p 0) < p 1 < f (p 0) + a}`. Then on the thin local strip
`S := R '' {p | p 0 ∈ I ∧ f (p 0) < p 1 < f (p 0) + τ}`,
`∫ y in S, (W1p.value (u : W1p volume Ω 2) y) ^ 2 ≤`
`τ ^ 2 * ∫ y in S, ‖W1p.gradient (u : W1p volume Ω 2) y‖ ^ 2`. -/
theorem localCurvedStrip_poincare {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : W1p0 volume Ω 2)
    (R : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (I : Opens ℝ) {L : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith L f)
    {ε a τ : ℝ} (hε : 0 < ε) (ha : 0 < a) (hτ : 0 < τ) (hτa : τ ≤ a)
    (hΩU : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (R '' {p | p 0 ∈ (I : Set ℝ) ∧ f (p 0) - ε < p 1 ∧ p 1 < f (p 0) + a}) =
      R '' {p | p 0 ∈ (I : Set ℝ) ∧ f (p 0) < p 1 ∧ p 1 < f (p 0) + a}) :
    ∫ y in R '' {p | p 0 ∈ (I : Set ℝ) ∧ f (p 0) < p 1 ∧ p 1 < f (p 0) + τ},
        (W1p.value (u : W1p volume Ω 2) y) ^ 2 ≤
      τ ^ 2 * ∫ y in R '' {p | p 0 ∈ (I : Set ℝ) ∧ f (p 0) < p 1 ∧ p 1 < f (p 0) + τ},
        ‖W1p.gradient (u : W1p volume Ω 2) y‖ ^ 2 := by
  let uTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2 :=
    (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u :
      W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2)
  let Φ_R : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    euclid2EquivProd.symm.toAffineIsometryEquiv.trans R
  have hpb := pullback_value_and_partial_sq_le hf R (V₁ := ⊤) (V₂ := ⊤) (V₃ := ⊤)
    (by simp) (by simp) uTop
  dsimp only at hpb
  let wTop : W1p volume (⊤ : Opens (WithLp 2 (ℝ × ℝ))) 2 :=
    W1p.compMeasurePreservingL (V := (⊤ : Opens (WithLp 2 (ℝ × ℝ)))) (M := 1 + (L : ℝ))
      (measurePreserving_graphFlattening_symm f hf.continuous) (by simp)
      (lipschitzWith_graphFlattening_symm hf).locallyLipschitz.locallyLipschitzOn
      (fun z _ ↦ norm_fderiv_graphFlattening_symm_le hf z)
      (W1p.compAffineIsometryEquivL (U := (⊤ : Opens (WithLp 2 (ℝ × ℝ)))) Φ_R (by simp) uTop)
  let w : W1p volume (rectStripOpens (-ε) τ I) 2 := W1p.restrictL le_top wTop
  let T : WithLp 2 (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ Φ_R ((graphFlattening f hf.continuous).symm z)
  have hT_mp : MeasurePreserving T volume volume :=
    Φ_R.measurePreserving.comp (measurePreserving_graphFlattening_symm f hf.continuous)
  have hT_coords : ∀ z : WithLp 2 (ℝ × ℝ),
      (euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z)) 0 = z.snd ∧
      (euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z)) 1 = z.fst + f z.snd := by
    intro z
    simp
  have hpb1_ae : W1p.value wTop =ᵐ[volume]
      fun z ↦ W1p.value uTop (Φ_R ((graphFlattening f hf.continuous).symm z)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hpb.1
  have hpb2_ae : ∀ᵐ z ∂volume,
      (⟪W1p.gradient wTop z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 ≤
        ‖W1p.gradient uTop (Φ_R ((graphFlattening f hf.continuous).symm z))‖ ^ 2 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hpb.2
  have hw_van : ∀ᵐ z ∂volume.restrict (rectStrip (-ε) 0 (I : Set ℝ)), W1p.value w z = 0 := by
    have hu_compl := hT_mp.quasiMeasurePreserving.ae (W1p0.value_extendByZeroL_ae_eq_zero_compl u)
    have hpb1 := ae_restrict_of_ae (μ := volume) (s := rectStrip (-ε) 0 (I : Set ℝ)) hpb1_ae
    have hres := ae_restrict_of_ae_restrict_of_subset
      (rectStrip_mono_right (a := -ε) (b₁ := 0) (b₂ := τ) (I := (I : Set ℝ)) hτ.le)
      (W1p.value_restrictL_ae (le_top : rectStripOpens (-ε) τ I ≤ ⊤) wTop)
    filter_upwards [hres, hpb1, ae_restrict_of_ae hu_compl,
      ae_restrict_mem (rectStripOpens (-ε) 0 I).isOpen.measurableSet] with z hz1 hz2 hz3 hzR
    have hz_not_omega : T z ∉ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hmem
      let q := euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z)
      have hq0 : q 0 = z.snd := (hT_coords z).1
      have hq1 : q 1 = z.fst + f z.snd := (hT_coords z).2
      have hmemU : T z ∈ R '' {p | p 0 ∈ (I : Set ℝ) ∧ f (p 0) - ε < p 1 ∧ p 1 < f (p 0) + a} := by
        refine ⟨q, ⟨?_, ?_, ?_⟩, rfl⟩
        · simpa only [hq0] using hzR.2.2
        · rw [hq0, hq1]; linarith [hzR.1]
        · rw [hq0, hq1]; linarith [hzR.2.1, ha]
      obtain ⟨p, hp, hp_eq⟩ := (hΩU ▸ ⟨hmem, hmemU⟩ :
        T z ∈ R '' {p | p 0 ∈ (I : Set ℝ) ∧ f (p 0) < p 1 ∧ p 1 < f (p 0) + a})
      have hqp : q = p := R.injective hp_eq.symm
      simp only [mem_ofPred_eq, ← hqp, hq0, hq1] at hp
      linarith [hzR.2.1, hp.2.1]
    rw [hz1, hz2, hz3 hz_not_omega]
  let S := R '' {p | p 0 ∈ (I : Set ℝ) ∧ f (p 0) < p 1 ∧ p 1 < f (p 0) + τ}
  have hS_sub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro y ⟨p, hp, rfl⟩
    have hmem : R p ∈ R '' {p | p 0 ∈ (I : Set ℝ) ∧ f (p 0) < p 1 ∧ p 1 < f (p 0) + a} :=
      ⟨p, ⟨hp.1, hp.2.1, hp.2.2.trans_le (by linarith)⟩, rfl⟩
    rw [← hΩU] at hmem
    exact hmem.1
  have hS_open : IsOpen S := by
    have hpre_open : IsOpen {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ (I : Set ℝ) ∧ f (p 0) < p 1 ∧ p 1 < f (p 0) + τ} :=
      (I.isOpen.preimage (PiLp.continuous_apply 2 _ 0)).inter
        ((isOpen_lt (hf.continuous.comp (PiLp.continuous_apply 2 _ 0))
            (PiLp.continuous_apply 2 _ 1)).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ 1)
            ((hf.continuous.comp (PiLp.continuous_apply 2 _ 0)).add continuous_const)))
    have himg : S = R.symm ⁻¹' {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ (I : Set ℝ) ∧ f (p 0) < p 1 ∧ p 1 < f (p 0) + τ} := by
      ext y
      exact ⟨fun ⟨p, hp, hp_eq⟩ ↦ by simpa [← hp_eq] using hp,
        fun hy ↦ ⟨R.symm y, hy, R.apply_symm_apply y⟩⟩
    rw [himg]
    exact hpre_open.preimage R.symm.continuous
  have hT_pre : T ⁻¹' S = rectStrip 0 τ (I : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨p, hp, hp_eq⟩
      have hqp : euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z) = p :=
        R.injective hp_eq.symm
      simp only [mem_ofPred_eq, ← hqp, (hT_coords z).1, (hT_coords z).2] at hp
      exact ⟨by linarith [hp.2.1], by linarith [hp.2.2], hp.1⟩
    · intro hz
      refine ⟨euclid2EquivProd.symm ((graphFlattening f hf.continuous).symm z), ⟨?_, ?_, ?_⟩, rfl⟩
      · simpa only [(hT_coords z).1] using hz.2.2
      · rw [(hT_coords z).1, (hT_coords z).2]; linarith [hz.1]
      · rw [(hT_coords z).1, (hT_coords z).2]; linarith [hz.2.1]
  have huTop_val : W1p.value uTop =ᵐ[volume.restrict S] W1p.value (u : W1p volume Ω 2) := by
    have h1 := W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) uTop
    rw [W1p0.restrictL_extendByZeroL] at h1
    exact ae_restrict_of_ae_restrict_of_subset hS_sub h1.symm
  have huTop_grad : W1p.gradient uTop =ᵐ[volume.restrict S] W1p.gradient (u : W1p volume Ω 2) := by
    have h1 := W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) uTop
    rw [W1p0.restrictL_extendByZeroL] at h1
    exact ae_restrict_of_ae_restrict_of_subset hS_sub h1.symm
  have hS_le_rect : rectStripOpens 0 τ I ≤ rectStripOpens (-ε) τ I :=
    rectStrip_mono_left (by linarith)
  have hval_pb : W1p.value w =ᵐ[volume.restrict (rectStrip 0 τ (I : Set ℝ))]
      fun z ↦ W1p.value (u : W1p volume Ω 2) (T z) := by
    have hres := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hS_le_rect)
      (W1p.value_restrictL_ae (le_top : rectStripOpens (-ε) τ I ≤ ⊤) wTop)
    have hpb1 := ae_restrict_of_ae (μ := volume) (s := rectStrip 0 τ (I : Set ℝ)) hpb1_ae
    have huTop_val' := hT_mp.quasiMeasurePreserving.ae
      ((ae_restrict_iff' hS_open.measurableSet).1 huTop_val)
    filter_upwards [hres, hpb1, ae_restrict_of_ae huTop_val',
      ae_restrict_mem (rectStripOpens 0 τ I).isOpen.measurableSet] with z hz1 hz2 hz3 hzS
    have hTz : T z ∈ S := by rwa [← hT_pre] at hzS
    rw [hz1, hz2, hz3 hTz]
  have hgrad_pb : ∀ᵐ z ∂volume.restrict (rectStrip 0 τ (I : Set ℝ)),
      (⟪W1p.gradient w z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 ≤
        ‖W1p.gradient (u : W1p volume Ω 2) (T z)‖ ^ 2 := by
    have hres := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hS_le_rect)
      (W1p.gradient_restrictL_ae (le_top : rectStripOpens (-ε) τ I ≤ ⊤) wTop)
    have hpb2 := ae_restrict_of_ae (μ := volume) (s := rectStrip 0 τ (I : Set ℝ)) hpb2_ae
    have huTop_grad' := hT_mp.quasiMeasurePreserving.ae
      ((ae_restrict_iff' hS_open.measurableSet).1 huTop_grad)
    filter_upwards [hres, hpb2, ae_restrict_of_ae huTop_grad',
      ae_restrict_mem (rectStripOpens 0 τ I).isOpen.measurableSet] with z hz1 hz2 hz3 hzS
    have hTz : T z ∈ S := by rwa [← hT_pre] at hzS
    rw [hz1]
    exact hz2.trans_eq (by rw [hz3 hTz])
  exact chart_poincare_of_flat_vanishing hf R I hε hτ (u : W1p volume Ω 2)
    hS_open hS_sub hw_van hT_pre hval_pb hgrad_pb

end CurvedStripPoincare

end Papers.arxiv_2609_09570
