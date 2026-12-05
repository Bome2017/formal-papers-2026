module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xin, Yan Xie, Shihua Gong, "A
   Geometry-Robust Ne\v{c}as-Type Inequality for Stokes Preconditioning", arXiv:2611.11442 (v2),
   https://arxiv.org/abs/2611.11442v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Papers.arxiv_2611_11442.Defs

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.EllipticBoundarySystems.GraphHardy
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary Hardy Inequality on Bounded Lipschitz Domains

Formalizes Lemma `lem:boundary_hardy` (`\label{eq:hardy}`, Section 3.4) of Xin--Xie--Gong
(`arXiv:2611.11442v2`) under standard Lean axioms:

* `lem_boundary_hardy`: every bounded Lipschitz domain `Ω ⊆ ℝ^d` satisfies
  `AdmitsBoundaryHardy Ω CH` for some constant `CH > 0`.

The proof combines:
1. Local chart comparability between `boundaryDist Ω x` and the vertical graph distance
   `y_n - ψ(y')` on a shrunk ball `ball z r₁ ∩ Ω` around each boundary point `z ∈ ∂Ω`.
2. A finite open cover of compact `∂Ω` by balls `ball z_j (r₁ / 2)` with smooth cutoffs
   `χ_j ∈ C_c^∞(ball z_j r₁)` equal to `1` on `ball z_j (r₁ / 2)`, plus a uniform positive
   lower bound on `boundaryDist Ω` on the compact interior remainder.
3. The 1D `L²` Hardy inequality (`TauCeti.PDE.integral_hardy_Ioi_sq_le`) applied in rigid chart
   coordinates (`TauCeti.PDE.euclideanSplitEquiv`) via Fubini and Poincaré
   (`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball`) for tests `φ ∈ 𝓓(Ω, ℝ)`.
4. Extension from `𝓓(Ω, ℝ)` to `W¹'²₀(Ω)` by density, passing to an a.e. convergent
   subsequence (`TendstoInMeasure.exists_seq_tendsto_ae`) and applying Fatou's lemma
   (`lintegral_liminf_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11442

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

section ChartComparison

variable {d : ℕ}

private lemma abs_verticalCoord_sub_le (hd : 0 < d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |verticalCoord x - verticalCoord y| ≤ ‖x - y‖ := by
  rw [verticalCoord_apply_of_pos hd, verticalCoord_apply_of_pos hd]
  simpa [Real.norm_eq_abs, PiLp.sub_apply] using
    PiLp.norm_apply_le (x - y) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

private lemma abs_verticalCoord_le (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    |verticalCoord x| ≤ ‖x‖ := by
  simpa [verticalCoord_apply_of_pos hd] using abs_verticalCoord_sub_le hd x 0

private lemma chart_vertical_pos_of_mem_ball {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {r₀ M r₁ : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (hr₁ : r₁ ≤ r₀)
    {C : BoundaryGraphChart d} (hCmatch : C.MatchesCylinder r₀ M (Ω : Set _))
    {x : EuclideanSpace ℝ (Fin d)} (hxball : x ∈ ball C.center r₁)
    (hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    C.profile (tangentialCoord (C.toCoord x)) < verticalCoord (C.toCoord x) := by
  have hxb0 : x ∈ ball C.center r₀ := ball_subset_ball hr₁ hxball
  have hcyl : C.toCoord x ∈ boundaryCylinder d r₀ M :=
    C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hxb0
  have himg : C.toCoord x ∈ C.toCoord '' (Ω : Set _) ∩ boundaryCylinder d r₀ M :=
    ⟨⟨x, hxΩ, rfl⟩, hcyl⟩
  rw [(BoundaryGraphChart.matchesCylinder_iff.mp hCmatch).1] at himg
  exact himg.2

private lemma chart_boundaryDist_ge (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) {C : BoundaryGraphChart d}
    (hcent_fr : C.center ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hC0 : C.profile 0 = 0)
    (hClip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
      |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hCmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)}
    (hxball : x ∈ ball C.center (min (r₀ / 2) (r₀ / (4 * (M + 1)))))
    (_hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (1 / (M + 1)) * (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x))) ≤
      boundaryDist Ω x := by
  set r₁ : ℝ := min (r₀ / 2) (r₀ / (4 * (M + 1)))
  have hr₁_le1 : r₁ ≤ r₀ / 2 := min_le_left _ _
  have hr₁_le2 : r₁ ≤ r₀ / (4 * (M + 1)) := min_le_right _ _
  rw [boundaryDist_def]
  refine (Metric.le_infDist ⟨C.center, hcent_fr⟩).2 fun w hw ↦ ?_
  by_cases hwball : w ∈ ball C.center r₀
  · have hw_eq : verticalCoord (C.toCoord w) = C.profile (tangentialCoord (C.toCoord w)) := by
      have hmem : w ∈ ball C.center r₀ ∩ frontier (Ω : Set _) := ⟨hwball, hw⟩
      rw [C.inter_ball_frontier_eq hCmatch hr₀ hM.le] at hmem
      exact hmem.2
    have hrot : C.toCoord x - C.toCoord w = C.rotation (x - w) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
        sub_sub_sub_cancel_right]
    have hnorm_eq : ‖C.toCoord x - C.toCoord w‖ = dist x w := by
      rw [hrot, C.rotation.norm_map, dist_eq_norm]
    have hv_diff : verticalCoord (C.toCoord x) - verticalCoord (C.toCoord w) ≤ dist x w := by
      calc verticalCoord (C.toCoord x) - verticalCoord (C.toCoord w)
          ≤ |verticalCoord (C.toCoord x) - verticalCoord (C.toCoord w)| := le_abs_self _
        _ ≤ ‖C.toCoord x - C.toCoord w‖ := abs_verticalCoord_sub_le hd _ _
        _ = dist x w := hnorm_eq
    have hp_diff :
        C.profile (tangentialCoord (C.toCoord w)) - C.profile (tangentialCoord (C.toCoord x)) ≤
          M * dist x w := by
      have htan :
          tangentialCoord (C.toCoord w) - tangentialCoord (C.toCoord x) =
            tangentialCoord (-(C.toCoord x - C.toCoord w)) := by
        ext i; simp
      calc C.profile (tangentialCoord (C.toCoord w)) -
              C.profile (tangentialCoord (C.toCoord x))
          ≤ |C.profile (tangentialCoord (C.toCoord w)) -
              C.profile (tangentialCoord (C.toCoord x))| := le_abs_self _
        _ ≤ M * ‖tangentialCoord (C.toCoord w) - tangentialCoord (C.toCoord x)‖ := hClip _ _
        _ = M * ‖tangentialCoord (-(C.toCoord x - C.toCoord w))‖ := by rw [htan]
        _ ≤ M * ‖-(C.toCoord x - C.toCoord w)‖ :=
            mul_le_mul_of_nonneg_left (norm_tangentialCoord_le _) hM.le
        _ = M * dist x w := by rw [norm_neg, hnorm_eq]
    have hcomb :
        verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) ≤
          (M + 1) * dist x w := by
      linarith
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hcomb
  · have hdist_w : r₀ ≤ dist C.center w := by
      simpa [mem_ball, not_lt, dist_comm] using hwball
    have hdist_x : dist C.center x < r₁ := by simpa [mem_ball, dist_comm] using hxball
    have hdxw : r₀ / 2 < dist x w := by
      have htri : dist C.center w ≤ dist C.center x + dist x w := dist_triangle _ _ _
      linarith
    have hy_norm : ‖C.toCoord x‖ < r₁ := by
      rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map, ← dist_eq_norm, dist_comm]
      exact hdist_x
    have htop :
        verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) < r₀ / 4 := by
      have hv_bd : verticalCoord (C.toCoord x) ≤ ‖C.toCoord x‖ :=
        (le_abs_self _).trans (abs_verticalCoord_le hd _)
      have hp_bd : -C.profile (tangentialCoord (C.toCoord x)) ≤ M * ‖C.toCoord x‖ := by
        calc -C.profile (tangentialCoord (C.toCoord x))
            ≤ |C.profile (tangentialCoord (C.toCoord x)) - C.profile 0| := by
              rw [hC0, sub_zero]; exact neg_le_abs _
          _ ≤ M * ‖tangentialCoord (C.toCoord x) - 0‖ := hClip _ _
          _ ≤ M * ‖C.toCoord x‖ := by
              rw [sub_zero]
              exact mul_le_mul_of_nonneg_left (norm_tangentialCoord_le _) hM.le
      have hsum : (M + 1) * ‖C.toCoord x‖ < r₀ / 4 := by
        calc (M + 1) * ‖C.toCoord x‖
            < (M + 1) * r₁ := mul_lt_mul_of_pos_left hy_norm (by positivity)
          _ ≤ (M + 1) * (r₀ / (4 * (M + 1))) :=
              mul_le_mul_of_nonneg_left hr₁_le2 (by positivity)
          _ = r₀ / 4 := by
              have hne : M + 1 ≠ 0 := by positivity
              field_simp [hne]
      linarith
    have hc1 : (1 / (M + 1)) *
        (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x))) ≤
        max 0 (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x))) := by
      rcases le_total 0
          (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x))) with h0 | h0
      · rw [max_eq_right h0]
        exact mul_le_of_le_one_left h0 (div_le_one (by positivity) |>.mpr (by linarith))
      · rw [max_eq_left h0]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
    have hmax_lt :
        max 0 (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x))) <
          r₀ / 2 :=
      max_lt (by positivity) (htop.trans (by linarith))
    linarith

end ChartComparison

section LocalHardyEstimate

variable {d : ℕ}

private lemma norm_ofTestFunctionₗ_value_sq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) :
    ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 =
      ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 := by
  rw [← W1p.integral_value_sq_eq_norm_value_sq]
  have hae : (fun x ↦ W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 := by
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ]
      with x hx
    rw [hx]
  rw [integral_congr_ae hae]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have h0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
    simp [h0]

private lemma norm_ofTestFunctionₗ_gradient_sq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 =
      ∫ x, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, W1p.gradient_ofTestFunctionₗ]
  have hae : (fun x ↦ ‖gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ x‖ ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
    rw [hx, norm_gradient_eq_norm_fderiv]
  rw [integral_congr_ae hae]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      fun hm ↦ hx (φ.tsupport_subset hm)
    rw [fderiv_of_notMem_tsupport ℝ hnot, norm_zero, zero_pow (by norm_num)]

private lemma integral_sq_div_graph_le (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) {C : BoundaryGraphChart d}
    (hClip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
      |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hCmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁ : r₁ ≤ r₀)
    (v : 𝓓(Ω, ℝ))
    (hv_supp : tsupport (v : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ ball C.center r₁) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((v : EuclideanSpace ℝ (Fin d) → ℝ) x /
          (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))) ^ 2 ≤
      4 * ∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
  let E' := EuclideanSpace ℝ (Fin (d - 1))
  let W := WithLp 2 (ℝ × E')
  let T : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] W :=
    (AffineIsometryEquiv.constVAdd ℝ _ (-C.center)).trans
      (C.rotation.toAffineIsometryEquiv.trans (euclideanSplitEquiv hd).toAffineIsometryEquiv)
  have hT_apply : ∀ x, T x = euclideanSplitEquiv hd (C.toCoord x) := fun x ↦ by
    simp [T, BoundaryGraphChart.toCoord_apply, vadd_eq_add, sub_eq_add_neg, add_comm]
  have hT_fst : ∀ x, (T x).fst = verticalCoord (C.toCoord x) := fun x ↦ by
    rw [hT_apply, fst_euclideanSplitEquiv]
  have hT_snd : ∀ x, (T x).snd = tangentialCoord (C.toCoord x) := fun x ↦ by
    rw [hT_apply, snd_euclideanSplitEquiv]
  have hT_center : T C.center = 0 := by
    rw [hT_apply, BoundaryGraphChart.toCoord_apply, sub_self, map_zero, map_zero]
  have hT_symm_norm : ∀ w : W, ‖T.symm w - C.center‖ = ‖w‖ := fun w ↦ by
    rw [← dist_eq_norm, ← T.dist_map (T.symm w) C.center, T.apply_symm_apply, hT_center,
      dist_zero_right]
  have hψ_lip : LipschitzWith M.toNNReal C.profile :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]
      exact hClip a b
  have hψ_cont : Continuous C.profile := hψ_lip.continuous
  let u : W → ℝ := fun w ↦ (v : EuclideanSpace ℝ (Fin d) → ℝ) (T.symm w)
  have hu_cont : Continuous u := v.continuous.comp T.symm.continuous
  have hu_tsupp_sub : tsupport u ⊆ T '' tsupport (v : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have hpre : T.symm ⁻¹' tsupport (v : EuclideanSpace ℝ (Fin d) → ℝ) =
        T '' tsupport (v : EuclideanSpace ℝ (Fin d) → ℝ) := by
      ext w
      refine ⟨fun hw ↦ ⟨T.symm w, hw, T.apply_symm_apply w⟩, fun ⟨x, hx, hxw⟩ ↦ ?_⟩
      simpa [← hxw] using hx
    rw [← hpre]
    refine closure_minimal (fun w hw ↦ subset_tsupport _ (by simpa [u] using hw)) ?_
    exact (isClosed_tsupport _).preimage T.symm.continuous
  have hu_tsupp : tsupport u ⊆ T '' (ball C.center r₁ ∩ (Ω : Set _)) :=
    hu_tsupp_sub.trans (image_mono (subset_inter hv_supp v.tsupport_subset))
  have hu_pos : ∀ w ∈ tsupport u, C.profile w.snd < w.fst := fun w hw ↦ by
    obtain ⟨x, ⟨hxb, hxΩ⟩, rfl⟩ := hu_tsupp hw
    rw [hT_fst, hT_snd]
    exact chart_vertical_pos_of_mem_ball hr₀ hM hr₁ hCmatch hxb hxΩ
  have hu_zero_le : ∀ w : W, w.fst ≤ C.profile w.snd → w ∉ tsupport u := fun w hw hmem ↦
    (not_lt_of_ge hw) (hu_pos w hmem)
  let F : W → ℝ := fun w ↦ (u w / (w.fst - C.profile w.snd)) ^ 2
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w ∈ tsupport u
    · have hne : w.fst - C.profile w.snd ≠ 0 := sub_ne_zero.mpr (hu_pos w hw).ne'
      have hf1 : Continuous (fun z : W ↦ z.fst) :=
        (WithLp.fstL 2 ℝ ℝ E').continuous
      have hf2 : Continuous (fun z : W ↦ C.profile z.snd) :=
        hψ_cont.comp (WithLp.sndL 2 ℝ ℝ E').continuous
      exact ((hu_cont.continuousAt.div (hf1.continuousAt.sub hf2.continuousAt) hne).pow 2)
    · have h0 : F =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hw] with y hy
        simp [F, image_eq_zero_of_notMem_tsupport hy]
      exact continuousAt_const.congr h0.symm
  have hF_supp_sub : Function.support F ⊆ tsupport u := fun w hw ↦ by
    by_contra hnot
    have hu0 : u w = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hw (by simp [F, hu0])
  have hu_cpt : HasCompactSupport u := by
    refine HasCompactSupport.of_support_subset_isCompact
      (v.hasCompactSupport.image T.continuous) ?_
    intro w hw
    exact hu_tsupp_sub (subset_tsupport u hw)
  have hF_cpt : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hu_cpt hF_supp_sub
  have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport hF_cpt
  have hF_prod_int : Integrable (fun z : ℝ × E' ↦ F (WithLp.toLp 2 z)) (volume.prod volume) :=
    (WithLp.volume_preserving_toLp ℝ E').integrable_comp hF_int.aestronglyMeasurable |>.mpr hF_int
  let G : W → ℝ :=
    fun w ↦ ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) (T.symm w)‖ ^ 2
  have hv_fderiv_cont : Continuous (fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    v.contDiff.continuous_fderiv (by simp)
  have hG_cont : Continuous G := ((hv_fderiv_cont.comp T.symm.continuous).norm).pow 2
  have hG_cpt : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((v.hasCompactSupport.fderiv ℝ).image T.continuous) ?_
    intro w hw
    have hne : fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) (T.symm w) ≠ 0 := fun h0 ↦
      hw (by simp [G, h0])
    have hm : T.symm w ∈ tsupport (fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      subset_tsupport _ hne
    exact ⟨T.symm w, hm, T.apply_symm_apply w⟩
  have hG_int : Integrable G volume := hG_cont.integrable_of_hasCompactSupport hG_cpt
  have hG_prod_int : Integrable (fun z : ℝ × E' ↦ G (WithLp.toLp 2 z)) (volume.prod volume) :=
    (WithLp.volume_preserving_toLp ℝ E').integrable_comp hG_int.aestronglyMeasurable |>.mpr hG_int
  have hLHS_eq :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((v : EuclideanSpace ℝ (Fin d) → ℝ) x /
            (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))) ^ 2) =
        ∫ y' : E', ∫ t : ℝ, F (WithLp.toLp 2 (t, y')) := by
    have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((v : EuclideanSpace ℝ (Fin d) → ℝ) x /
            (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))) ^ 2) =
        ∫ x, F (T x) := by
      have heq : (fun x ↦ ((v : EuclideanSpace ℝ (Fin d) → ℝ) x /
            (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))) ^ 2) =
          fun x ↦ F (T x) := by
        funext x
        simp [F, u, hT_fst, hT_snd]
      rw [heq]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have h0 : (v : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (v.tsupport_subset hm)
      simp [F, u, h0]
    rw [h1, T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding F,
      ← (WithLp.volume_preserving_toLp ℝ E').integral_comp
        (MeasurableEquiv.toLp 2 (ℝ × E')).measurableEmbedding F,
      Measure.volume_eq_prod, integral_prod_symm _ hF_prod_int]
  have hRHS_eq :
      (∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) =
        ∫ y' : E', ∫ t : ℝ, G (WithLp.toLp 2 (t, y')) := by
    have h1 :
        (∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) =
          ∫ x, G (T x) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [G]
    rw [h1, T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding G,
      ← (WithLp.volume_preserving_toLp ℝ E').integral_comp
        (MeasurableEquiv.toLp 2 (ℝ × E')).measurableEmbedding G,
      Measure.volume_eq_prod, integral_prod_symm _ hG_prod_int]
  rw [hLHS_eq, hRHS_eq, ← integral_const_mul]
  refine integral_mono hF_prod_int.integral_prod_right
    (hG_prod_int.integral_prod_right.const_mul 4) fun y' ↦ ?_
  -- Fixed `y' : E'`: apply 1D Hardy inequality.
  let a : ℝ := C.profile y'
  let e_v : EuclideanSpace ℝ (Fin d) :=
    T.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : E')))
  have he_v_norm : ‖e_v‖ = 1 := by
    rw [T.symm.linearIsometryEquiv.norm_map, WithLp.norm_toLp_fst, norm_one]
  let g : ℝ → ℝ := fun s ↦ ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (T.symm (WithLp.toLp 2 (a + s, y')))‖
  have hline_cont : Continuous (fun s : ℝ ↦ T.symm (WithLp.toLp 2 (a + s, y'))) :=
    T.symm.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E').symm.continuous.comp
      ((continuous_const.add continuous_id).prodMk continuous_const))
  have hg_cont : Continuous g := (hv_fderiv_cont.comp hline_cont).norm
  have hg_nonneg : ∀ s : ℝ, 0 ≤ g s := fun _ ↦ norm_nonneg _
  have hg_supp : ∃ M_g : ℝ, 0 < M_g ∧ ∀ s : ℝ, M_g ≤ s → g s = 0 := by
    refine ⟨|a| + r₁ + 1, by positivity, fun s hs ↦ ?_⟩
    have has : r₁ < a + s := by linarith [neg_le_abs a]
    have hnorm_w : r₁ < ‖WithLp.toLp 2 (a + s, y')‖ := by
      calc r₁ < a + s := has
        _ ≤ |a + s| := le_abs_self _
        _ = ‖((WithLp.toLp 2 (a + s, y')) : W).fst‖ := by simp
        _ ≤ ‖WithLp.toLp 2 (a + s, y')‖ := WithLp.norm_fst_le ℝ _
    have hnot_ball : T.symm (WithLp.toLp 2 (a + s, y')) ∉ ball C.center r₁ := by
      rw [mem_ball, dist_eq_norm, hT_symm_norm]
      exact not_lt_of_ge hnorm_w.le
    have hnot_ts : T.symm (WithLp.toLp 2 (a + s, y')) ∉
        tsupport (v : EuclideanSpace ℝ (Fin d) → ℝ) := fun hm ↦ hnot_ball (hv_supp hm)
    simp [g, fderiv_of_notMem_tsupport ℝ hnot_ts]
  have hF_slice_eq :
      (∫ t : ℝ, F (WithLp.toLp 2 (t, y'))) =
        ∫ r in Ioi (0 : ℝ), F (WithLp.toLp 2 (a + r, y')) := by
    have hIoi : (∫ t : ℝ, F (WithLp.toLp 2 (t, y'))) =
        ∫ t in Ioi a, F (WithLp.toLp 2 (t, y')) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      have hle : t ≤ a := by simpa [mem_Ioi, not_lt] using ht
      have hnot : WithLp.toLp 2 (t, y') ∉ tsupport u := hu_zero_le _ (by simpa [a] using hle)
      have hu0 : u (WithLp.toLp 2 (t, y')) = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [F, hu0]
    rw [hIoi]
    have hmp := measurePreserving_add_left (volume : Measure ℝ) a
    have hemb : MeasurableEmbedding (a + · : ℝ → ℝ) :=
      (MeasurableEquiv.addLeft a).measurableEmbedding
    have hpre : (a + ·) ⁻¹' Ioi a = Ioi (0 : ℝ) := by
      ext r; simp [mem_Ioi]
    simpa [hpre, Function.comp_def] using
      (hmp.setIntegral_preimage_emb hemb (fun t ↦ F (WithLp.toLp 2 (t, y'))) (Ioi a)).symm
  have hpt_hardy : ∀ r ∈ Ioi (0 : ℝ),
      F (WithLp.toLp 2 (a + r, y')) ≤ ((∫ s in (0 : ℝ)..r, g s) / r) ^ 2 := by
    intro r hr
    rw [mem_Ioi] at hr
    have hden :
        (WithLp.toLp 2 (a + r, y')).fst - C.profile (WithLp.toLp 2 (a + r, y')).snd = r := by
      simp [a]
    dsimp only [F]
    rw [hden]
    let h : ℝ → ℝ := fun s ↦ u (WithLp.toLp 2 (a + s, y'))
    have hh0 : h 0 = 0 := by
      have hnot : WithLp.toLp 2 (a + 0, y') ∉ tsupport u :=
        hu_zero_le _ (by simp [a])
      change u (WithLp.toLp 2 (a + 0, y')) = 0
      exact image_eq_zero_of_notMem_tsupport hnot
    have hline_eq : ∀ s : ℝ,
        T.symm (WithLp.toLp 2 (a + s, y')) =
          T.symm (WithLp.toLp 2 (a, y')) + s • e_v := fun s ↦ by
      have hsum : WithLp.toLp 2 (a + s, y') =
          (s • WithLp.toLp 2 ((1 : ℝ), (0 : E'))) +ᵥ WithLp.toLp 2 (a, y') := by
        apply (WithLp.ext_iff 2).2
        ext1 <;> simp [vadd_eq_add, add_comm]
      rw [hsum, T.symm.map_vadd]
      simp [e_v, vadd_eq_add, add_comm]
    have hderiv_h : ∀ s : ℝ,
        HasDerivAt h (fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ)
          (T.symm (WithLp.toLp 2 (a + s, y'))) e_v) s := fun s ↦ by
      have hl : HasDerivAt (fun t : ℝ ↦ T.symm (WithLp.toLp 2 (a + t, y'))) e_v s := by
        have heq : (fun t : ℝ ↦ T.symm (WithLp.toLp 2 (a + t, y'))) =
            fun t : ℝ ↦ T.symm (WithLp.toLp 2 (a, y')) + t • e_v := funext hline_eq
        rw [heq]
        simpa using ((hasDerivAt_id s).smul_const e_v).const_add (T.symm (WithLp.toLp 2 (a, y')))
      exact ((v.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hl)
    have hderiv_cont : Continuous (fun s : ℝ ↦
        fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ)
          (T.symm (WithLp.toLp 2 (a + s, y'))) e_v) :=
      (hv_fderiv_cont.comp hline_cont).clm_apply continuous_const
    have hftc : h r = ∫ s in (0 : ℝ)..r,
        fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ)
          (T.symm (WithLp.toLp 2 (a + s, y'))) e_v := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hderiv_h s) (hderiv_cont.intervalIntegrable 0 r)
      linarith [hh0]
    have habs : |h r| ≤ ∫ s in (0 : ℝ)..r, g s := by
      rw [hftc]
      calc |∫ s in (0 : ℝ)..r,
              fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ)
                (T.symm (WithLp.toLp 2 (a + s, y'))) e_v|
          ≤ ∫ s in (0 : ℝ)..r,
              |fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ)
                (T.symm (WithLp.toLp 2 (a + s, y'))) e_v| :=
            intervalIntegral.abs_integral_le_integral_abs hr.le
        _ ≤ ∫ s in (0 : ℝ)..r, g s := by
            refine intervalIntegral.integral_mono_on hr.le
              (hderiv_cont.abs.intervalIntegrable 0 r)
              (hg_cont.intervalIntegrable 0 r) fun s _ ↦ ?_
            simpa [g, he_v_norm] using
              (fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ)
                (T.symm (WithLp.toLp 2 (a + s, y')))).le_opNorm e_v
    have hdiv : |h r / r| ≤ (∫ s in (0 : ℝ)..r, g s) / r := by
      rw [abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right habs hr.le
    have hint_g_nn : 0 ≤ (∫ s in (0 : ℝ)..r, g s) / r :=
      div_nonneg (intervalIntegral.integral_nonneg hr.le fun s _ ↦ hg_nonneg s) hr.le
    rw [← sq_abs (h r / r)]
    exact sq_le_sq' (by linarith [abs_nonneg (h r / r)]) hdiv
  have hF_slice_int :
      IntegrableOn (fun r : ℝ ↦ F (WithLp.toLp 2 (a + r, y'))) (Ioi 0) volume := by
    have hF_y' : Integrable (fun t : ℝ ↦ F (WithLp.toLp 2 (t, y'))) volume :=
      (hF_cont.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E').symm.continuous.comp
        (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (hF_cpt.comp_isClosedEmbedding
          ((WithLp.homeomorphProd 2 ℝ E').symm.isClosedEmbedding.comp
            (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y')
              (isClosedMap_prodMk_right y'))))
    have hshift : Integrable (fun r : ℝ ↦ F (WithLp.toLp 2 (a + r, y'))) volume :=
      (measurePreserving_add_left (volume : Measure ℝ) a).integrable_comp_of_integrable hF_y'
    exact hshift.integrableOn
  have hmono_hardy :
      (∫ r in Ioi (0 : ℝ), F (WithLp.toLp 2 (a + r, y'))) ≤
        ∫ r in Ioi (0 : ℝ), ((∫ s in (0 : ℝ)..r, g s) / r) ^ 2 :=
    setIntegral_mono_on hF_slice_int
      (integrableOn_hardy_Ioi_sq hg_cont hg_nonneg hg_supp)
      measurableSet_Ioi hpt_hardy
  have hhardy := integral_hardy_Ioi_sq_le hg_cont hg_nonneg hg_supp
  have hg2_int : Integrable (fun s : ℝ ↦ g s ^ 2) volume := by
    have hgsq_cont : Continuous (fun s : ℝ ↦ g s ^ 2) := hg_cont.pow 2
    have hemb : Topology.IsClosedEmbedding (fun s : ℝ ↦ WithLp.toLp 2 (a + s, y')) := by
      have h1 : Topology.IsClosedEmbedding (fun s : ℝ ↦ a + s) :=
        (Homeomorph.addLeft a).isClosedEmbedding
      have h2 : Topology.IsClosedEmbedding (fun t : ℝ ↦ (t, y')) :=
        .of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y') (isClosedMap_prodMk_right y')
      exact (WithLp.homeomorphProd 2 ℝ E').symm.isClosedEmbedding.comp (h2.comp h1)
    have hgsq_cpt : HasCompactSupport (fun s : ℝ ↦ g s ^ 2) := by
      have heq : (fun s : ℝ ↦ g s ^ 2) = fun s ↦ G (WithLp.toLp 2 (a + s, y')) := rfl
      rw [heq]
      exact hG_cpt.comp_isClosedEmbedding hemb
    exact hgsq_cont.integrable_of_hasCompactSupport hgsq_cpt
  have htail_le :
      (∫ s in Ioi (0 : ℝ), g s ^ 2) ≤ ∫ t : ℝ, G (WithLp.toLp 2 (t, y')) := by
    calc (∫ s in Ioi (0 : ℝ), g s ^ 2)
        ≤ ∫ s : ℝ, g s ^ 2 :=
          setIntegral_le_integral hg2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = ∫ t : ℝ, G (WithLp.toLp 2 (t, y')) := by
          have heq : (fun s : ℝ ↦ g s ^ 2) = fun s ↦ G (WithLp.toLp 2 (a + s, y')) := rfl
          rw [heq, integral_add_left_eq_self (fun t ↦ G (WithLp.toLp 2 (t, y'))) a]
  rw [hF_slice_eq]
  exact hmono_hardy.trans (hhardy.trans (mul_le_mul_of_nonneg_left htail_le (by norm_num)))

private lemma norm_value_le_mul_norm_gradient_testFunction {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball 0 R)
    (hd : 0 < d) (φ : 𝓓(Ω, ℝ)) :
    ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ≤
      2 * R * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ_sub
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)

private lemma chart_cutoff_hardy_bound (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {R r₀ M : ℝ}
    (hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball 0 R)
    (hr₀ : 0 < r₀) (hM : 0 < M) {C : BoundaryGraphChart d}
    (hcent_fr : C.center ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hC0 : C.profile 0 = 0)
    (hClip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
      |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hCmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {Mχ : ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ) (hχ_range : range χ ⊆ Icc 0 1)
    (hχ_tsupp : tsupport χ ⊆ ball C.center (min (r₀ / 2) (r₀ / (4 * (M + 1)))))
    (hχ_grad : ∀ x, ‖∇ χ x‖ ≤ Mχ)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (χ x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2 ≤
      4 * (M + 1) ^ 2 * (2 + 2 * Mχ ^ 2 * (2 * R) ^ 2) *
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
  set r₁ : ℝ := min (r₀ / 2) (r₀ / (4 * (M + 1)))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hr₁_le : r₁ ≤ r₀ := (min_le_left _ _).trans (by linarith)
  let v : 𝓓(Ω, ℝ) :=
    ⟨fun x ↦ χ x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x,
      hχ_smooth.mul φ.contDiff,
      φ.hasCompactSupport.mul_left,
      (tsupport_mul_subset_right).trans φ.tsupport_subset⟩
  have hv_tsupp : tsupport (v : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ ball C.center r₁ :=
    (tsupport_mul_subset_left).trans hχ_tsupp
  have hv_pt : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((v : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2 ≤
        (M + 1) ^ 2 * ((v : EuclideanSpace ℝ (Fin d) → ℝ) x /
          (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))) ^ 2 := by
    intro x hxΩ
    by_cases hxb : x ∈ ball C.center r₁
    · have hgraph_pos :
          0 < verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) :=
        sub_pos.mpr (chart_vertical_pos_of_mem_ball hr₀ hM hr₁_le hCmatch hxb hxΩ)
      have hdist_ge := chart_boundaryDist_ge hd hr₀ hM hcent_fr hC0 hClip hCmatch hxb hxΩ
      have hdist_pos : 0 < boundaryDist Ω x :=
        lt_of_lt_of_le (mul_pos (by positivity) hgraph_pos) hdist_ge
      have hinv : 1 / boundaryDist Ω x ≤
          (M + 1) / (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x))) := by
        rw [div_le_div_iff₀ hdist_pos hgraph_pos, one_mul]
        rw [one_div, inv_mul_le_iff₀ (by positivity)] at hdist_ge
        exact hdist_ge
      have hquot :
          |(v : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x| ≤
            (M + 1) * |(v : EuclideanSpace ℝ (Fin d) → ℝ) x /
              (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))| := by
        rw [abs_div, abs_div, abs_of_pos hdist_pos, abs_of_pos hgraph_pos, div_eq_mul_inv,
          div_eq_mul_inv, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [one_div, div_eq_mul_inv] using hinv
      have hsq :
          |(v : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x| ^ 2 ≤
            ((M + 1) * |(v : EuclideanSpace ℝ (Fin d) → ℝ) x /
              (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))|) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) hquot
      simpa [sq_abs, mul_pow] using hsq
    · have hv0 : (v : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hv_tsupp hm)
      simp [hv0]
  have hv_int_lhs :
      IntegrableOn (fun x ↦ ((v : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ((v : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport (v : EuclideanSpace ℝ (Fin d) → ℝ)
      · have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := v.tsupport_subset hx
        have hfr : (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))).Nonempty :=
          ⟨C.center, hcent_fr⟩
        have hproper : (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ Set.univ := by
          intro hu
          have hfr_empty : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
            rw [hu, frontier_univ]
          rw [hfr_empty] at hfr
          exact hfr.ne_empty rfl
        have hpos : boundaryDist Ω x ≠ 0 :=
          (boundaryDist_pos hproper hxΩ).ne'
        exact ((v.continuous.continuousAt.div
          ((continuous_boundaryDist Ω).continuousAt) hpos).pow 2)
      · have h0 : f =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
          simp [f, image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr h0.symm
    have hf_cpt : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact v.hasCompactSupport ?_
      intro x hx
      by_contra hnot
      have hv0 : (v : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport hnot
      exact hx (by simp [f, hv0])
    exact (hf_cont.integrable_of_hasCompactSupport hf_cpt).integrableOn
  have hv_int_rhs :
      IntegrableOn (fun x ↦ (M + 1) ^ 2 * ((v : EuclideanSpace ℝ (Fin d) → ℝ) x /
          (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))) ^ 2)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (M + 1) ^ 2 *
      ((v : EuclideanSpace ℝ (Fin d) → ℝ) x /
        (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))) ^ 2
    have hψ_cont : Continuous C.profile :=
      (LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]; exact hClip a b).continuous
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport (v : EuclideanSpace ℝ (Fin d) → ℝ)
      · have hne :
            verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) ≠ 0 :=
          sub_ne_zero.mpr (chart_vertical_pos_of_mem_ball hr₀ hM hr₁_le hCmatch
            (hv_tsupp hx) (v.tsupport_subset hx)).ne'
        have htoCoord_cont : Continuous C.toCoord := by
          have heq : C.toCoord = fun y ↦ C.rotation (y - C.center) :=
            funext (BoundaryGraphChart.toCoord_apply C)
          rw [heq]
          exact C.rotation.continuous.comp (continuous_id.sub continuous_const)
        have hc1 : Continuous (fun y ↦ verticalCoord (C.toCoord y)) :=
          (continuous_verticalCoord d).comp htoCoord_cont
        have htan_cont : Continuous (tangentialCoord (n := d)) :=
          (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ by
            rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
            have hsub :
                tangentialCoord y₁ - tangentialCoord y₂ = tangentialCoord (y₁ - y₂) := by
              ext i; simp
            rw [hsub]
            exact norm_tangentialCoord_le _).continuous
        have hc2 : Continuous (fun y ↦ C.profile (tangentialCoord (C.toCoord y))) :=
          hψ_cont.comp (htan_cont.comp htoCoord_cont)
        exact continuousAt_const.mul ((v.continuous.continuousAt.div
          (hc1.continuousAt.sub hc2.continuousAt) hne).pow 2)
      · have h0 : g =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
          simp [g, image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr h0.symm
    have hg_cpt : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact v.hasCompactSupport ?_
      intro x hx
      by_contra hnot
      have hv0 : (v : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport hnot
      exact hx (by simp [g, hv0])
    exact (hg_cont.integrable_of_hasCompactSupport hg_cpt).integrableOn
  have hstep1 :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((v : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2) ≤
        (M + 1) ^ 2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((v : EuclideanSpace ℝ (Fin d) → ℝ) x /
            (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hv_int_lhs hv_int_rhs Ω.isOpen.measurableSet hv_pt
  have hstep2 := integral_sq_div_graph_le hd hr₀ hM hClip hCmatch hr₁_pos hr₁_le v hv_tsupp
  have hgrad_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤
        2 * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 +
          2 * Mχ ^ 2 * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 := by
    intro x
    have hfd : fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x =
        χ x • fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x +
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • fderiv ℝ χ x := by
      change fderiv ℝ (fun y ↦ χ y * (φ : EuclideanSpace ℝ (Fin d) → ℝ) y) x = _
      exact fderiv_mul (hχ_smooth.differentiable (by simp) x)
        (φ.contDiff.differentiable (by simp) x)
    have hχ_bd : |χ x| ≤ 1 := by
      have hm := hχ_range (mem_range_self x)
      rw [abs_of_nonneg hm.1]
      exact hm.2
    have hfχ_bd : ‖fderiv ℝ χ x‖ ≤ Mχ := by
      simpa [norm_gradient_eq_norm_fderiv] using hχ_grad x
    have hnorm : ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ +
          Mχ * |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x| := by
      rw [hfd]
      calc ‖χ x • fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x +
              (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • fderiv ℝ χ x‖
          ≤ ‖χ x • fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ +
              ‖(φ : EuclideanSpace ℝ (Fin d) → ℝ) x • fderiv ℝ χ x‖ :=
            norm_add_le _ _
        _ = |χ x| * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ +
              |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x| * ‖fderiv ℝ χ x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ +
              |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x| * Mχ := by
            gcongr
        _ = ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ +
              Mχ * |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x| := by ring
    have hsq :
        ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤
          (‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ +
            Mχ * |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x|) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hnorm
    have h2 : (‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ +
        Mχ * |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x|) ^ 2 ≤
        2 * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 +
          2 * Mχ ^ 2 * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 := by
      nlinarith [sq_nonneg (‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ -
        Mχ * |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x|), sq_abs (φ x)]
    exact hsq.trans h2
  have hv_grad_int :
      Integrable (fun x ↦ ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) :=
    ((v.contDiff.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using ((v.hasCompactSupport.fderiv ℝ).norm).mul_left)
  have hφ_grad_int :
      Integrable (fun x ↦ ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) :=
    ((φ.contDiff.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using ((φ.hasCompactSupport.fderiv ℝ).norm).mul_left)
  have hφ_val_int : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2) :=
    (φ.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using φ.hasCompactSupport.mul_left)
  have hstep3 :
      ∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤
        2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 +
          2 * Mχ ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
    calc ∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2
        ≤ ∫ x, (2 * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 +
            2 * Mχ ^ 2 * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2) :=
          integral_mono hv_grad_int
            ((hφ_grad_int.const_mul 2).add (hφ_val_int.const_mul (2 * Mχ ^ 2))) hgrad_pt
      _ = (2 * ∫ x, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) +
            (2 * Mχ ^ 2 * ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2) := by
          rw [integral_add (hφ_grad_int.const_mul 2) (hφ_val_int.const_mul (2 * Mχ ^ 2)),
            integral_const_mul, integral_const_mul]
      _ = 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 +
            2 * Mχ ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
          rw [norm_ofTestFunctionₗ_gradient_sq, norm_ofTestFunctionₗ_value_sq]
  have hpoinc :
      ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 ≤
        (2 * R) ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
    have hp := norm_value_le_mul_norm_gradient_testFunction hΩ_sub hd φ
    have hsq :
        ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 ≤
          (2 * R * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hp
    simpa [mul_pow] using hsq
  have hstep3' :
      ∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤
        (2 + 2 * Mχ ^ 2 * (2 * R) ^ 2) *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
    have h1 : 2 * Mχ ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 ≤
        2 * Mχ ^ 2 *
          ((2 * R) ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hpoinc (by positivity)
    calc ∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2
        ≤ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 +
            2 * Mχ ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := hstep3
      _ ≤ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 +
            2 * Mχ ^ 2 *
              ((2 * R) ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2) :=
          add_le_add_right h1 _
      _ = (2 + 2 * Mχ ^ 2 * (2 * R) ^ 2) *
            ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by ring
  have h23 :
      4 * ∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤
        4 * (2 + 2 * Mχ ^ 2 * (2 * R) ^ 2) *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
    calc 4 * ∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2
        ≤ 4 * ((2 + 2 * Mχ ^ 2 * (2 * R) ^ 2) *
            ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep3' (by norm_num)
      _ = 4 * (2 + 2 * Mχ ^ 2 * (2 * R) ^ 2) *
            ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by ring
  calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (χ x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2
      ≤ (M + 1) ^ 2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((v : EuclideanSpace ℝ (Fin d) → ℝ) x /
            (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)))) ^ 2 :=
        hstep1
    _ ≤ (M + 1) ^ 2 *
          (4 * ∫ x, ‖fderiv ℝ (v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ ≤ (M + 1) ^ 2 * (4 * (2 + 2 * Mχ ^ 2 * (2 * R) ^ 2) *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h23 (by positivity)
    _ = 4 * (M + 1) ^ 2 * (2 + 2 * Mχ ^ 2 * (2 * R) ^ 2) *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by ring

end LocalHardyEstimate

section MainTheorem

private lemma integrable_mul_div_boundaryDist_sq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (φ : 𝓓(Ω, ℝ)) :
    Integrable
      (fun x ↦ (g x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (g x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    · have hpos : boundaryDist Ω x ≠ 0 :=
        (boundaryDist_pos_of_isBounded hd hbdd (φ.tsupport_subset hx)).ne'
      exact (((hg.continuousAt.mul φ.continuous.continuousAt).div
        ((continuous_boundaryDist Ω).continuousAt) hpos).pow 2)
    · have h0 : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
        simp [f, image_eq_zero_of_notMem_tsupport hy]
      exact continuousAt_const.congr h0.symm
  have hf_cpt : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport ?_
    intro x hx
    by_contra hnot
    have h0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp [f, h0])
  exact (hf_cont.integrable_of_hasCompactSupport hf_cpt).integrableOn

private lemma testFunction_hardy_of_cover {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {R r₀ M r₁ δ₀ CH : ℝ}
    (hd : 0 < d) (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball 0 R)
    (hr₀ : 0 < r₀) (hM : 0 < M) (hδ₀_pos : 0 < δ₀)
    (hr₁_eq : r₁ = min (r₀ / 2) (r₀ / (4 * (M + 1))))
    (t : Finset (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (C : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) → BoundaryGraphChart d)
    (hC_cent : ∀ j, (C j).center = j.1)
    (hC0 : ∀ j, (C j).profile 0 = 0)
    (hClip : ∀ j, ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
      |(C j).profile a - (C j).profile b| ≤ M * ‖a - b‖)
    (hCmatch : ∀ j, (C j).MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (χ : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Mχ : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) → ℝ)
    (hχ_smooth : ∀ j, ContDiff ℝ ∞ (χ j))
    (hχ_range : ∀ j, range (χ j) ⊆ Icc 0 1)
    (hχ_one : ∀ j, closedBall (C j).center (r₁ / 2) ⊆ interior (χ j ⁻¹' {1}))
    (hχ_tsupp : ∀ j, tsupport (χ j) ⊆ ball (C j).center r₁)
    (hχ_grad : ∀ j x, ‖∇ (χ j) x‖ ≤ Mχ j)
    (hδ₀ : ∀ x ∈ closure (Ω : Set _) \ ⋃ j ∈ t, ball (C j).center (r₁ / 2),
      δ₀ ≤ boundaryDist Ω x)
    (hCH_sq : CH ^ 2 = (2 * R / δ₀) ^ 2 +
      ∑ j ∈ t, 4 * (M + 1) ^ 2 * (2 + 2 * (Mχ j) ^ 2 * (2 * R) ^ 2))
    (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2) ≤
      CH ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
  have hint_φ :
      Integrable (fun x ↦ ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa only [one_mul] using
      integrable_mul_div_boundaryDist_sq hd hbdd (continuous_const (y := (1 : ℝ))) φ
  refine ⟨hint_φ, ?_⟩
  have hint_int :
      Integrable (fun x ↦ ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / δ₀) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have h1 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2) :=
      (φ.continuous.pow 2).integrable_of_hasCompactSupport
        (by simpa [sq] using φ.hasCompactSupport.mul_left)
    exact ((h1.const_mul ((1 / δ₀) ^ 2)).congr (Eventually.of_forall fun x ↦ by
      simp [div_eq_mul_inv, mul_pow, mul_comm])).integrableOn
  have hint_chart : ∀ j ∈ t,
      Integrable
        (fun x ↦ (χ j x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun j _ ↦
    integrable_mul_div_boundaryDist_sq hd hbdd (hχ_smooth j).continuous φ
  have hpt_sum : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2 ≤
        ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / δ₀) ^ 2 +
          ∑ j ∈ t,
            (χ j x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2 := by
    intro x hxΩ
    have hsum_nn :
        0 ≤ ∑ j ∈ t,
          (χ j x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    by_cases hcov : x ∈ ⋃ j ∈ t, ball (C j).center (r₁ / 2)
    · obtain ⟨j, hjt, hxb⟩ := mem_iUnion₂.mp hcov
      have hχ1 : χ j x = 1 := interior_subset (hχ_one j (ball_subset_closedBall hxb))
      have hle_sum :
          ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2 ≤
            ∑ j' ∈ t, (χ j' x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x /
              boundaryDist Ω x) ^ 2 := by
        calc ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2
            = (χ j x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2 := by
              rw [hχ1, one_mul]
          _ ≤ ∑ j' ∈ t,
                (χ j' x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x /
                  boundaryDist Ω x) ^ 2 :=
              Finset.single_le_sum
                (f := fun j' ↦
                  (χ j' x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
                (fun j' _ ↦ sq_nonneg _) hjt
      exact le_add_of_nonneg_of_le (sq_nonneg _) hle_sum
    · have hbd : δ₀ ≤ boundaryDist Ω x := hδ₀ x ⟨subset_closure hxΩ, hcov⟩
      have hdiv : |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x| ≤
          |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x / δ₀| := by
        rw [abs_div, abs_div, abs_of_pos (lt_of_lt_of_le hδ₀_pos hbd), abs_of_pos hδ₀_pos]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hδ₀_pos hbd
      have hsq :
          ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2 ≤
            ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / δ₀) ^ 2 := by
        have h1 :
            |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x| ^ 2 ≤
              |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x / δ₀| ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) hdiv
        rwa [sq_abs, sq_abs] at h1
      exact le_add_of_le_of_nonneg hsq hsum_nn
  have hint_rhs :
      Integrable (fun x ↦ ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / δ₀) ^ 2 +
          ∑ j ∈ t,
            (χ j x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hint_int.add (integrable_finsetSum t hint_chart)
  have hint_bd :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / δ₀) ^ 2) ≤
        (2 * R / δ₀) ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
    have heq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / δ₀) ^ 2) =
        (1 / δ₀) ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
      rw [norm_ofTestFunctionₗ_value_sq, ← integral_const_mul]
      have hset : (∫ x, (1 / δ₀) ^ 2 * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (1 / δ₀) ^ 2 * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        have h0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
        simp [h0]
      rw [hset]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      ring
    have hpoinc := norm_value_le_mul_norm_gradient_testFunction hΩ_sub hd φ
    have hsq :
        ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 ≤
          (2 * R * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hpoinc
    rw [heq]
    calc (1 / δ₀) ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2
        ≤ (1 / δ₀) ^ 2 *
            (2 * R * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 * R / δ₀) ^ 2 *
            ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by ring
  have hsum_bd :
      (∑ j ∈ t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (χ j x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2) ≤
        (∑ j ∈ t, 4 * (M + 1) ^ 2 * (2 + 2 * (Mχ j) ^ 2 * (2 * R) ^ 2)) *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcent_fr : (C j).center ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hC_cent j]; exact j.2
    have hts : tsupport (χ j) ⊆ ball (C j).center (min (r₀ / 2) (r₀ / (4 * (M + 1)))) := by
      rw [← hr₁_eq]; exact hχ_tsupp j
    exact chart_cutoff_hardy_bound hd hΩ_sub hr₀ hM hcent_fr (hC0 j) (hClip j)
      (hCmatch j) (hχ_smooth j) (hχ_range j) hts (hχ_grad j) φ
  calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
      ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / δ₀) ^ 2 +
            ∑ j ∈ t,
              (χ j x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2) :=
        setIntegral_mono_on hint_φ hint_rhs Ω.isOpen.measurableSet hpt_sum
    _ = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / δ₀) ^ 2) +
          ∑ j ∈ t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (χ j x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2 := by
        rw [integral_add hint_int (integrable_finsetSum t hint_chart),
          integral_finsetSum t hint_chart]
    _ ≤ (2 * R / δ₀) ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 +
          (∑ j ∈ t, 4 * (M + 1) ^ 2 * (2 + 2 * (Mχ j) ^ 2 * (2 * R) ^ 2)) *
            ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 :=
        add_le_add hint_bd hsum_bd
    _ = CH ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
        rw [hCH_sq]; ring

private lemma exists_frontier_charts {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {r₀ M : ℝ}
    (hcharts : ∀ z ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ C : BoundaryGraphChart d, C.center = z ∧ C.profile 0 = 0 ∧
        (∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖) ∧
        C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) → BoundaryGraphChart d,
      (∀ j, (C j).center = j.1) ∧
      (∀ j, (C j).profile 0 = 0) ∧
      (∀ j a b, |(C j).profile a - (C j).profile b| ≤ M * ‖a - b‖) ∧
      (∀ j, (C j).MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  choose C h1 h2 h3 h4 using fun z : frontier (Ω : Set _) ↦ hcharts z.1 z.2
  exact ⟨C, h1, h2, h3, h4⟩

private lemma exists_cutoff_family {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {r₁ : ℝ} (hr₁_pos : 0 < r₁)
    (C : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) → BoundaryGraphChart d) :
    ∃ (χ : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) →
          EuclideanSpace ℝ (Fin d) → ℝ)
      (Mχ : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) → ℝ),
      (∀ j, ContDiff ℝ ∞ (χ j)) ∧
      (∀ j, range (χ j) ⊆ Icc 0 1) ∧
      (∀ j, closedBall (C j).center (r₁ / 2) ⊆ interior (χ j ⁻¹' {1})) ∧
      (∀ j, tsupport (χ j) ⊆ ball (C j).center r₁) ∧
      (∀ j x, ‖∇ (χ j) x‖ ≤ Mχ j) := by
  have hcutoff_ex : ∀ j : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ, ∃ Mχ : ℝ,
        ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧
        closedBall (C j).center (r₁ / 2) ⊆ interior (χ ⁻¹' {1}) ∧
        HasCompactSupport χ ∧ tsupport χ ⊆ ball (C j).center r₁ ∧
        0 ≤ Mχ ∧ (∀ x, |χ x| ≤ Mχ) ∧ ∀ x, ‖∇ χ x‖ ≤ Mχ := by
    intro j
    have hK : IsCompact (closedBall (C j).center (r₁ / 2)) := isCompact_closedBall _ _
    have hU : IsOpen (ball (C j).center r₁) := isOpen_ball
    have hKU : closedBall (C j).center (r₁ / 2) ⊆ ball (C j).center r₁ :=
      closedBall_subset_ball (half_lt_self hr₁_pos)
    exact IsCompact.exists_contDiff_cutoff_with_bounds hK hU hKU
  choose χ Mχ h1 h2 h3 _ h5 _ _ h8 using hcutoff_ex
  exact ⟨χ, Mχ, h1, h2, h3, h5, h8⟩

private lemma exists_boundary_cover_cutoffs {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {r₀ M r₁ : ℝ} (hd : 0 < d) (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hr₀ : 0 < r₀) (hM : 0 < M)
    (hr₁_eq : r₁ = min (r₀ / 2) (r₀ / (4 * (M + 1))))
    (hcharts : ∀ z ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ C : BoundaryGraphChart d, C.center = z ∧ C.profile 0 = 0 ∧
        (∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖) ∧
        C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (R₀ : ℝ) (hR₀ : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall 0 R₀) :
    ∃ (t : Finset (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (C : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) → BoundaryGraphChart d)
      (χ : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d) → ℝ)
      (Mχ : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) → ℝ)
      (δ₀ : ℝ),
      (∀ j, (C j).center = j.1) ∧
      (∀ j, (C j).profile 0 = 0) ∧
      (∀ j a b, |(C j).profile a - (C j).profile b| ≤ M * ‖a - b‖) ∧
      (∀ j, (C j).MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ j, ContDiff ℝ ∞ (χ j)) ∧
      (∀ j, range (χ j) ⊆ Icc 0 1) ∧
      (∀ j, closedBall (C j).center (r₁ / 2) ⊆ interior (χ j ⁻¹' {1})) ∧
      (∀ j, tsupport (χ j) ⊆ ball (C j).center r₁) ∧
      (∀ j x, ‖∇ (χ j) x‖ ≤ Mχ j) ∧
      0 < δ₀ ∧
      (∀ x ∈ closure (Ω : Set _) \ ⋃ j ∈ t, ball (C j).center (r₁ / 2),
        δ₀ ≤ boundaryDist Ω x) := by
  have hr₁_pos : 0 < r₁ := by rw [hr₁_eq]; exact lt_min (by positivity) (by positivity)
  have hK_fr : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).of_isClosed_subset
      isClosed_frontier (frontier_subset_closure.trans (closure_minimal hR₀ isClosed_closedBall))
  obtain ⟨C, hC_cent, hC0, hClip, hCmatch⟩ := exists_frontier_charts hcharts
  obtain ⟨t, ht⟩ := hK_fr.elim_finite_subcover
    (fun z : frontier (Ω : Set _) ↦ ball z.1 (r₁ / 2)) (fun _ ↦ isOpen_ball)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (half_pos hr₁_pos)⟩)
  have hcov_fr : frontier (Ω : Set _) ⊆ ⋃ j ∈ t, ball (C j).center (r₁ / 2) :=
    fun z hz ↦ by
      rcases mem_iUnion₂.mp (ht hz) with ⟨j, hjt, hzb⟩
      rw [← hC_cent j] at hzb
      exact mem_iUnion₂.mpr ⟨j, hjt, hzb⟩
  obtain ⟨χ, Mχ, hχ_smooth, hχ_range, hχ_one, hχ_tsupp, hχ_grad⟩ :=
    exists_cutoff_family hr₁_pos C
  have hK₀_cpt :
      IsCompact (closure (Ω : Set _) \ ⋃ j ∈ t, ball (C j).center (r₁ / 2)) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).of_isClosed_subset
      isClosed_closure (closure_minimal hR₀ isClosed_closedBall)).diff
      (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hK₀_sub :
      closure (Ω : Set _) \ ⋃ j ∈ t, ball (C j).center (r₁ / 2) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    have hcl : x ∈ closure (Ω : Set _) := hx.1
    have hnot_fr : x ∉ frontier (Ω : Set _) := fun hfr ↦ hx.2 (hcov_fr hfr)
    have hint : x ∈ interior (Ω : Set _) := by
      rw [← closure_sdiff_frontier]
      exact ⟨hcl, hnot_fr⟩
    rwa [Ω.isOpen.interior_eq] at hint
  have hδ₀_ex :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ x ∈ closure (Ω : Set _) \ ⋃ j ∈ t, ball (C j).center (r₁ / 2),
          δ₀ ≤ boundaryDist Ω x := by
    by_cases hKne :
        (closure (Ω : Set _) \ ⋃ j ∈ t, ball (C j).center (r₁ / 2)).Nonempty
    · obtain ⟨x₀, hx₀, hx₀_min⟩ :=
        hK₀_cpt.exists_isMinOn hKne (continuous_boundaryDist Ω).continuousOn
      exact ⟨boundaryDist Ω x₀, boundaryDist_pos_of_isBounded hd hbdd (hK₀_sub hx₀),
        fun x hx ↦ hx₀_min hx⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hKne⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hδ₀_ex
  exact ⟨t, C, χ, Mχ, δ₀, hC_cent, hC0, hClip, hCmatch, hχ_smooth, hχ_range,
    hχ_one, hχ_tsupp, hχ_grad, hδ₀_pos, hδ₀⟩

private lemma testFunction_hardy_bound {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ CH : ℝ, 0 < CH ∧ ∀ φ : 𝓓(Ω, ℝ),
      Integrable (fun x ↦ ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2) ≤
        CH ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hbdd, r₀, M, hLip⟩
  rcases hasLipschitzBoundary_iff.mp hLip with ⟨hd, hr₀, hM, _, hcharts⟩
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨R, _, hΩ_sub⟩ :
      ∃ R : ℝ, 0 < R ∧ (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball 0 R :=
    ⟨max R₀ 0 + 1, by positivity, fun x hx ↦ by
      have hx0 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ := hR₀ hx
      rw [mem_closedBall] at hx0
      rw [mem_ball]
      exact hx0.trans_lt (by linarith [le_max_left R₀ 0])⟩
  obtain ⟨r₁, hr₁_eq⟩ :
      ∃ r₁ : ℝ, r₁ = min (r₀ / 2) (r₀ / (4 * (M + 1))) :=
    ⟨min (r₀ / 2) (r₀ / (4 * (M + 1))), rfl⟩
  obtain ⟨t, C, χ, Mχ, δ₀, hC_cent, hC0, hClip, hCmatch, hχ_smooth, hχ_range,
      hχ_one, hχ_tsupp, hχ_grad, hδ₀_pos, hδ₀⟩ :=
    exists_boundary_cover_cutoffs hd hbdd hr₀ hM hr₁_eq hcharts R₀ hR₀
  have hC_sq_pos :
      0 < (2 * R / δ₀) ^ 2 +
        ∑ j ∈ t, 4 * (M + 1) ^ 2 * (2 + 2 * (Mχ j) ^ 2 * (2 * R) ^ 2) :=
    add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by positivity)
  obtain ⟨CH, hCH_pos, hCH_sq⟩ :
      ∃ CH : ℝ, 0 < CH ∧ CH ^ 2 = (2 * R / δ₀) ^ 2 +
        ∑ j ∈ t, 4 * (M + 1) ^ 2 * (2 + 2 * (Mχ j) ^ 2 * (2 * R) ^ 2) :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr hC_sq_pos, Real.sq_sqrt hC_sq_pos.le⟩
  exact ⟨CH, hCH_pos, fun φ ↦
    testFunction_hardy_of_cover hd hbdd hΩ_sub hr₀ hM hδ₀_pos hr₁_eq t C hC_cent hC0
      hClip hCmatch χ Mχ hχ_smooth hχ_range hχ_one hχ_tsupp hχ_grad hδ₀ hCH_sq φ⟩

private lemma admitsBoundaryHardy_of_testFunction_bound {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {CH : ℝ} (hCH_pos : 0 < CH)
    (htest : ∀ φ : 𝓓(Ω, ℝ),
      Integrable (fun x ↦ ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2) ≤
        CH ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2) :
    AdmitsBoundaryHardy Ω CH := by
  refine (admitsBoundaryHardy_iff Ω CH).mpr ⟨hCH_pos, fun u ↦ ?_⟩
  have hu_mem : (u : W1p volume Ω 2) ∈
      closure (Set.range (W1p.ofTestFunctionₗ (mu := (volume : Measure _)) Ω 2)) := by
    rw [← coe_w1p0Submodule]
    exact u.2
  obtain ⟨φ_seq, hφ_range, hφ_lim⟩ := mem_closure_iff_seq_limit.mp hu_mem
  choose φ hφ_eq using hφ_range
  have hval_lim : Tendsto (fun k ↦ W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (φ k))) atTop
      (𝓝 (W1p.value (u : W1p volume Ω 2))) := by
    have hlim' :=
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto
        (u : W1p volume Ω 2)).comp hφ_lim
    simpa only [Function.comp_def, W1p.valueL_apply, hφ_eq] using hlim'
  have hgrad_lim : Tendsto (fun k ↦ W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (φ k))) atTop
      (𝓝 (W1p.gradient (u : W1p volume Ω 2))) := by
    have hlim' :=
      ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto
        (u : W1p volume Ω 2)).comp hφ_lim
    simpa only [Function.comp_def, W1p.gradientL_apply, hφ_eq] using hlim'
  have hmeas_lim :
      TendstoInMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (fun k x ↦ W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (φ k)) x) atTop
        (fun x ↦ W1p.value (u : W1p volume Ω 2) x) :=
    tendstoInMeasure_of_tendsto_Lp hval_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_lim.exists_seq_tendsto_ae
  have hcoe_ae : ∀ k : ℕ,
      (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (φ (ns k))) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (φ (ns k) : EuclideanSpace ℝ (Fin d) → ℝ) := fun k ↦
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) (φ (ns k))
  let fseq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal (((φ (ns k) : EuclideanSpace ℝ (Fin d) → ℝ) x / boundaryDist Ω x) ^ 2)
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((W1p.value (u : W1p volume Ω 2) x / boundaryDist Ω x) ^ 2)
  have hfseq_meas : ∀ k, Measurable (fseq k) := fun k ↦
    ENNReal.continuous_ofReal.measurable.comp
      (((φ (ns k)).continuous.measurable.div (continuous_boundaryDist Ω).measurable).pow_const 2)
  have hfae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Tendsto (fun k ↦ fseq k x) atTop (𝓝 (f x)) := by
    filter_upwards [hns_ae, ae_all_iff.2 hcoe_ae] with x hlim hcoe
    have hpt : Tendsto (fun k ↦ (φ (ns k) : EuclideanSpace ℝ (Fin d) → ℝ) x) atTop
        (𝓝 (W1p.value (u : W1p volume Ω 2) x)) := by
      refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
      exact hcoe k
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hpt.div_const (boundaryDist Ω x)).pow 2)
  have hf_liminf : f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ liminf (fun k ↦ fseq k x) atTop :=
    hfae.mono fun x hx ↦ hx.liminf_eq.symm
  have hbound_seq : ∀ k : ℕ,
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fseq k x) ≤
        ENNReal.ofReal (CH ^ 2 *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (φ (ns k)))‖ ^ 2) := fun k ↦ by
    have hk := htest (φ (ns k))
    rw [← ofReal_integral_eq_lintegral_ofReal hk.1 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hk.2
  have hrhs_tend :
      Tendsto (fun k ↦ ENNReal.ofReal (CH ^ 2 *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (φ (ns k)))‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (CH ^ 2 * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul
        (((hgrad_lim.comp hns_mono.tendsto_atTop).norm).pow 2))
  have hlint_le :
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x) ≤
        ENNReal.ofReal (CH ^ 2 * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2) := by
    calc (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x)
        = ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), liminf (fun k ↦ fseq k x) atTop :=
          lintegral_congr_ae hf_liminf
      _ ≤ liminf (fun k ↦ ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), fseq k x)
            atTop :=
          lintegral_liminf_le hfseq_meas
      _ ≤ liminf (fun k ↦ ENNReal.ofReal (CH ^ 2 *
            ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (φ (ns k)))‖ ^ 2)) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound_seq)
      _ = ENNReal.ofReal (CH ^ 2 * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2) :=
          hrhs_tend.liminf_eq
  have hint_u : Integrable (fun x ↦ (W1p.value (u : W1p volume Ω 2) x / boundaryDist Ω x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine ⟨?_, ?_⟩
    · exact (((Lp.aestronglyMeasurable (W1p.value (u : W1p volume Ω 2))).aemeasurable.div
        (continuous_boundaryDist Ω).measurable.aemeasurable).pow_const 2).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_eNorm]
      have heq :
          (fun x ↦ ‖(W1p.value (u : W1p volume Ω 2) x / boundaryDist Ω x) ^ 2‖ₑ) = f := by
        funext x
        rw [eNorm_pow, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [heq]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_u, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hlint_le

/-- **Boundary Hardy inequality on bounded Lipschitz domains** (`lem:boundary_hardy`): for every
bounded Lipschitz domain `Ω ⊆ ℝ^d`, there exists `CH > 0` such
that `‖u / δ‖_{L²(Ω)} ≤ CH ‖∇u‖_{L²(Ω)}` for all `u ∈ H¹₀(Ω)`. -/
theorem lem_boundary_hardy {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ CH : ℝ, 0 < CH ∧ AdmitsBoundaryHardy Ω CH := by
  obtain ⟨CH, hCH_pos, htest⟩ := testFunction_hardy_bound hΩ
  exact ⟨CH, hCH_pos, admitsBoundaryHardy_of_testFunction_bound hCH_pos htest⟩

end MainTheorem

end Papers.arxiv_2611_11442
