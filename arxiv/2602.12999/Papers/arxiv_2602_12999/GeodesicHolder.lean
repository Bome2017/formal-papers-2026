module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Borrelli, Jean-Baptiste Follet,
   Boris Thibert, "Submanifolds of class $C^{1,α}$ and sets with positive $μ$-reach",
   arXiv:2602.12999 (v1), https://arxiv.org/abs/2602.12999v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12999.GeodesicAndBall

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interior Geodesic Distance and Sharp $C^{1,\alpha}$ Taylor Bound (Lemma 4.4)

This module formalizes:
- `geodesicDist_interior_eq`: equality of intrinsic geodesic distances on `interior M` and `M`
  for a compact $n$-dimensional $C^1$ submanifold with boundary $M \subseteq \mathbb{E}^n$;
- `lem_carac_c1alpha_2` and `lem_carac_c1alpha_2_exists`: the sharp repair of Lemma 4.4 of
  Borrelli–Follet–Thibert (*Submanifolds of class $C^{1,\alpha}$ and sets with positive
  $\mu$-reach*, arXiv:2602.12999v1), incorporating both the factor $\lambda_M^{1+\alpha}$ and
  the domain regularity hypothesis $U = \mathrm{interior}(\overline{U})$.
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped ENNReal NNReal RealInnerProductSpace Manifold

/-! ### Section 1: Geodesic Distance on the Interior of a Manifold with Boundary -/

section InteriorGeodesicDist

variable {n : ℕ}

private lemma geodesicDist_mono_set {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B)
    (x y : EuclideanSpace ℝ (Fin n)) :
    geodesicDist B x y ≤ geodesicDist A x y := by
  rw [geodesicDist_def, geodesicDist_def]
  refine sInf_le_sInf ?_
  rintro L ⟨γ, hγ, hmem, h0, h1, rfl⟩
  exact ⟨γ, hγ, fun t ht ↦ hAB (hmem t ht), h0, h1, rfl⟩

private lemma integral_norm_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) :
    ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ = ∫ t in (0 : ℝ)..1, ‖derivWithin γ (Icc 0 1) t‖ := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 := by rw [MeasureTheory.ae_iff]; simp
  filter_upwards [hne1] with t ht hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 ht))]

private lemma local_inward_dir {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1SubmanifoldWithBoundary n M) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ M) :
    ∃ r > 0, ∃ v : EuclideanSpace ℝ (Fin n), ∃ δ > 0,
      (ball p r ⊆ interior M ∧ v = 0) ∨
      (∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)))) (i : Fin n),
        ContDiffOn ℝ 1 e e.source ∧
        ball p (2 * r) ⊆ e.source ∧
        {z ∈ e.source | 0 < (e z).1 i} ⊆ interior M ∧
        (∀ z ∈ e.source, z ∈ M ↔ 0 ≤ (e z).1 i) ∧
        (∀ w ∈ ball p (2 * r), (1 / 2 : ℝ) ≤ (fderiv ℝ e w v).1 i) ∧
        (∀ z ∈ M ∩ ball p r, ∀ t ∈ Ioo (0 : ℝ) δ, z + t • v ∈ interior M)) := by
  obtain ⟨_, hcharts⟩ := (isC1SubmanifoldWithBoundary_def n M).mp hM
  obtain ⟨e, hpe, he, hesymm, hkind⟩ := hcharts p hp
  have hzero : ∀ w : EuclideanSpace ℝ (Fin (n - n)), w = 0 := fun w ↦ by
    ext j; exact Fin.elim0 (Fin.cast (Nat.sub_self n) j)
  rcases hkind with hint | ⟨i, _, hbdry⟩
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_source p hpe
    exact ⟨r, hr_pos, 0, 1, one_pos, Or.inl ⟨hr_sub.trans
      (interior_maximal (fun z hz ↦ (hint z hz).mpr (hzero _)) e.open_source), rfl⟩⟩
  · have hmem_iff : ∀ z ∈ e.source, z ∈ M ↔ 0 ≤ (e z).1 i := fun z hz ↦ by
      rw [hbdry z hz]; simp [hzero (e z).2]
    let projL : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n))) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    have hpos_int : {z ∈ e.source | 0 < (e z).1 i} ⊆ interior M :=
      interior_maximal (fun z hz ↦ (hmem_iff z hz.1).mpr hz.2.le)
        (e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_Ioi.preimage projL.continuous))
    let u₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)) :=
      (EuclideanSpace.single i (1 : ℝ), 0)
    set v : EuclideanSpace ℝ (Fin n) := fderiv ℝ e.symm (e p) u₀
    have he_diff : HasFDerivAt e (fderiv ℝ e p) (e.symm (e p)) := by
      simpa only [e.left_inv hpe] using
        ((he.differentiableOn one_ne_zero p hpe).differentiableAt
          (e.open_source.mem_nhds hpe)).hasFDerivAt
    have hesymm_diff : HasFDerivAt e.symm (fderiv ℝ e.symm (e p)) (e p) :=
      ((hesymm.differentiableOn one_ne_zero (e p) (e.map_source hpe)).differentiableAt
        (e.open_target.mem_nhds (e.map_source hpe))).hasFDerivAt
    have hid : HasFDerivAt (e ∘ e.symm) (ContinuousLinearMap.id ℝ _) (e p) :=
      (hasFDerivAt_id (e p)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (e.open_target.mem_nhds (e.map_source hpe))
          fun _ hw ↦ e.right_inv hw)
    have hv_eq : fderiv ℝ e p v = u₀ :=
      DFunLike.congr_fun ((he_diff.comp (e p) hesymm_diff).unique hid) u₀
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (fderiv ℝ e w v).1 i
    have hψ_cont : ContinuousAt ψ p := projL.continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ _ v).continuous.continuousAt.comp
        ((he.continuousOn_fderiv_of_isOpen e.open_source le_rfl).continuousAt
          (e.open_source.mem_nhds hpe)))
    have hψ_p : ψ p = 1 := by simp [ψ, hv_eq, u₀]
    obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.continuousAt_iff.mp hψ_cont (1 / 2) (by norm_num)
    obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.isOpen_iff.mp e.open_source p hpe
    set r : ℝ := min ε₀ ε₁ / 2
    have hr_pos : 0 < r := half_pos (lt_min hε₀_pos hε₁_pos)
    have h2r_src : ball p (2 * r) ⊆ e.source :=
      (Metric.ball_subset_ball (by simp only [r]; linarith [min_le_right ε₀ ε₁])).trans hε₁_sub
    have h2r_ψ : ∀ w ∈ ball p (2 * r), (1 / 2 : ℝ) ≤ ψ w := fun w hw ↦ by
      have hdist : dist (ψ w) 1 < 1 / 2 := hψ_p ▸ hε₀_sub
        (lt_of_lt_of_le (Metric.mem_ball.mp hw) (by simp only [r]; linarith [min_le_left ε₀ ε₁]))
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith
    set δ : ℝ := r / (‖v‖ + 1)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨r, hr_pos, v, δ, hδ_pos,
      Or.inr ⟨e, i, he, h2r_src, hpos_int, hmem_iff, h2r_ψ, fun z hz t ht ↦ ?_⟩⟩
    have hs_ball : ∀ s ∈ Icc (0 : ℝ) t, z + s • v ∈ ball p (2 * r) := fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hzp : ‖z - p‖ < r := by simpa [dist_eq_norm] using hz.2
      have hsv : ‖s • v‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        calc s * ‖v‖ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hs.2.trans_lt ht.2).le (norm_nonneg _)
          _ < r := by
            dsimp only [δ]
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            linarith
      calc ‖z + s • v - p‖ = ‖(z - p) + s • v‖ := by rw [add_sub_right_comm]
        _ ≤ ‖z - p‖ + ‖s • v‖ := norm_add_le _ _
        _ < r + r := add_lt_add hzp hsv
        _ = 2 * r := by ring
    let g : ℝ → ℝ := fun s ↦ (e (z + s • v)).1 i
    have hd_g : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (ψ (z + s • v)) s := fun s hs ↦ by
      have hs_src : z + s • v ∈ e.source := h2r_src (hs_ball s hs)
      have hd_e := ((he.differentiableOn one_ne_zero _ hs_src).differentiableAt
        (e.open_source.mem_nhds hs_src)).hasFDerivAt
      have hd_line : HasDerivAt (fun u : ℝ ↦ z + u • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add z
      exact projL.hasFDerivAt.comp_hasDerivAt s (hd_e.comp_hasDerivAt s hd_line)
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) t)
      (fun s hs ↦ (hd_g s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd_g s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hd_g s (interior_subset hs)).deriv]; exact h2r_ψ _ (hs_ball s (interior_subset hs)))
      0 (left_mem_Icc.mpr ht.1.le) t (right_mem_Icc.mpr ht.1.le) ht.1.le
    have hz_ball : z ∈ ball p (2 * r) := by simpa using hs_ball 0 (left_mem_Icc.mpr ht.1.le)
    have hg0 : 0 ≤ g 0 := by simpa [g] using (hmem_iff z (h2r_src hz_ball)).mp hz.1
    exact hpos_int ⟨h2r_src (hs_ball t (right_mem_Icc.mpr ht.1.le)), by linarith [ht.1]⟩

private lemma boundary_inward_nbhd {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hV_cd : ContDiff ℝ 1 V)
    (e₀ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n))))
    (i₀ : Fin n) (he₀ : ContDiffOn ℝ 1 e₀ e₀.source)
    (hpos_int : {z ∈ e₀.source | 0 < (e₀ z).1 i₀} ⊆ interior M)
    (hmem_iff : ∀ z ∈ e₀.source, z ∈ M ↔ 0 ≤ (e₀ z).1 i₀)
    {q : EuclideanSpace ℝ (Fin n)} (hq_src : q ∈ e₀.source)
    (hV_deriv : (1 / 4 : ℝ) < (fderiv ℝ e₀ q (V q)).1 i₀) :
    ∃ ρ > 0, ∃ σ > 0, ∀ w ∈ M ∩ ball q ρ, ∀ u ∈ Ioo (0 : ℝ) σ, w + u • V w ∈ interior M := by
  let projL : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n))) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i₀).comp (ContinuousLinearMap.fst ℝ _ _)
  set ε : ℝ := (fderiv ℝ e₀ q (V q)).1 i₀ - 1 / 4
  have hε_pos : 0 < ε := sub_pos.mpr hV_deriv
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp e₀.open_source q hq_src
  have hfd_cont : ContinuousAt (fderiv ℝ e₀) q :=
    (he₀.continuousOn_fderiv_of_isOpen e₀.open_source le_rfl).continuousAt
      (e₀.open_source.mem_nhds hq_src)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.continuousAt_iff.mp hfd_cont
    ((ε / 2) / (‖V q‖ + 1)) (by positivity)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.continuousAt_iff.mp hV_cd.continuous.continuousAt
    (min 1 ((ε / 2) / (‖fderiv ℝ e₀ q‖ + 1))) (lt_min one_pos (by positivity))
  set r : ℝ := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀_pos hr₁_pos
  set ρ : ℝ := min (r / 2) r₂
  set σ : ℝ := (r / 2) / (‖V q‖ + 1)
  refine ⟨ρ, lt_min (half_pos hr_pos) hr₂_pos, σ, by positivity, fun w hw u hu ↦ ?_⟩
  have hwq : ‖w - q‖ < r / 2 := by
    simpa [dist_eq_norm] using lt_of_lt_of_le (Metric.mem_ball.mp hw.2) (min_le_left _ _)
  have hVw_diff : ‖V w - V q‖ < min 1 ((ε / 2) / (‖fderiv ℝ e₀ q‖ + 1)) := by
    simpa [dist_eq_norm] using hr₂_sub
      (lt_of_lt_of_le (Metric.mem_ball.mp hw.2) (min_le_right _ _))
  have hVw_le : ‖V w‖ ≤ ‖V q‖ + 1 := by
    calc ‖V w‖ = ‖(V w - V q) + V q‖ := by rw [sub_add_cancel]
      _ ≤ ‖V w - V q‖ + ‖V q‖ := norm_add_le _ _
      _ ≤ 1 + ‖V q‖ := add_le_add (hVw_diff.le.trans (min_le_left _ _)) le_rfl
      _ = ‖V q‖ + 1 := add_comm 1 _
  have hs_ball : ∀ s ∈ Icc (0 : ℝ) u, w + s • V w ∈ ball q r := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsv : ‖s • V w‖ < r / 2 := by
      calc ‖s • V w‖ = s * ‖V w‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ s * (‖V q‖ + 1) := mul_le_mul_of_nonneg_left hVw_le hs.1
        _ < σ * (‖V q‖ + 1) := mul_lt_mul_of_pos_right (hs.2.trans_lt hu.2) (by positivity)
        _ = r / 2 := by dsimp only [σ]; rw [div_mul_cancel₀ _ (by positivity)]
    calc ‖w + s • V w - q‖ = ‖(w - q) + s • V w‖ := by rw [add_sub_right_comm]
      _ ≤ ‖w - q‖ + ‖s • V w‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := add_lt_add hwq hsv
      _ = r := add_halves r
  have hw_src : ∀ s ∈ Icc (0 : ℝ) u, w + s • V w ∈ e₀.source := fun s hs ↦
    hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hs_ball s hs))
  have hw_ge : ∀ s ∈ Icc (0 : ℝ) u, (1 / 4 : ℝ) ≤ (fderiv ℝ e₀ (w + s • V w) (V w)).1 i₀ := by
    intro s hs
    have hfd_s : ‖fderiv ℝ e₀ (w + s • V w) - fderiv ℝ e₀ q‖ < (ε / 2) / (‖V q‖ + 1) := by
      simpa [dist_eq_norm] using hr₁_sub
        (Metric.ball_subset_ball (min_le_right _ _) (hs_ball s hs))
    have hterm1 : ‖(fderiv ℝ e₀ (w + s • V w) - fderiv ℝ e₀ q) (V w)‖ ≤ ε / 2 := by
      calc ‖(fderiv ℝ e₀ (w + s • V w) - fderiv ℝ e₀ q) (V w)‖
          ≤ ‖fderiv ℝ e₀ (w + s • V w) - fderiv ℝ e₀ q‖ * ‖V w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((ε / 2) / (‖V q‖ + 1)) * (‖V q‖ + 1) :=
            mul_le_mul hfd_s.le hVw_le (norm_nonneg _) (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    have hterm2 : ‖fderiv ℝ e₀ q (V w - V q)‖ ≤ ε / 2 := by
      calc ‖fderiv ℝ e₀ q (V w - V q)‖
          ≤ ‖fderiv ℝ e₀ q‖ * ‖V w - V q‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ e₀ q‖ + 1) * ((ε / 2) / (‖fderiv ℝ e₀ q‖ + 1)) :=
            mul_le_mul (by linarith) (hVw_diff.le.trans (min_le_right _ _))
              (norm_nonneg _) (by positivity)
        _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
    have hcoord : |(fderiv ℝ e₀ (w + s • V w) (V w)).1 i₀ - (fderiv ℝ e₀ q (V q)).1 i₀| ≤ ε := by
      have h1 : |(fderiv ℝ e₀ (w + s • V w) (V w) - fderiv ℝ e₀ q (V q)).1 i₀| ≤
          ‖(fderiv ℝ e₀ (w + s • V w) (V w) - fderiv ℝ e₀ q (V q)).1‖ :=
        PiLp.norm_apply_le ((fderiv ℝ e₀ (w + s • V w) (V w) - fderiv ℝ e₀ q (V q)).1) i₀
      have h2 : ‖(fderiv ℝ e₀ (w + s • V w) (V w) - fderiv ℝ e₀ q (V q)).1‖ ≤
          ‖fderiv ℝ e₀ (w + s • V w) (V w) - fderiv ℝ e₀ q (V q)‖ :=
        norm_fst_le _
      have h3 : fderiv ℝ e₀ (w + s • V w) (V w) - fderiv ℝ e₀ q (V q) =
          (fderiv ℝ e₀ (w + s • V w) - fderiv ℝ e₀ q) (V w) + fderiv ℝ e₀ q (V w - V q) := by
        simp only [sub_apply, map_sub]; abel
      have h4 : ‖fderiv ℝ e₀ (w + s • V w) (V w) - fderiv ℝ e₀ q (V q)‖ ≤ ε := by
        rw [h3]; exact (norm_add_le _ _).trans (by linarith)
      exact h1.trans (h2.trans h4)
    rw [abs_le] at hcoord; dsimp only [ε] at hcoord; linarith
  let g : ℝ → ℝ := fun s ↦ (e₀ (w + s • V w)).1 i₀
  have hd_g : ∀ s ∈ Icc (0 : ℝ) u, HasDerivAt g ((fderiv ℝ e₀ (w + s • V w) (V w)).1 i₀) s :=
    fun s hs ↦ projL.hasFDerivAt.comp_hasDerivAt s
      ((DifferentiableAt.hasFDerivAt
        ((he₀.differentiableOn one_ne_zero _ (hw_src s hs)).differentiableAt
          (e₀.open_source.mem_nhds (hw_src s hs)))).comp_hasDerivAt s
        (by simpa using ((hasDerivAt_id s).smul_const (V w)).const_add w))
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) u)
    (fun s hs ↦ (hd_g s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd_g s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hd_g s (interior_subset hs)).deriv]; exact hw_ge s (interior_subset hs))
    0 (left_mem_Icc.mpr hu.1.le) u (right_mem_Icc.mpr hu.1.le) hu.1.le
  have hw_ball : w ∈ e₀.source := by simpa using hw_src 0 (left_mem_Icc.mpr hu.1.le)
  have hg0 : 0 ≤ g 0 := by simpa [g] using (hmem_iff w hw_ball).mp hw.1
  exact hpos_int ⟨hw_src u (right_mem_Icc.mpr hu.1.le), by linarith [hu.1]⟩

private lemma global_inward_field {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1SubmanifoldWithBoundary n M) (hM_comp : IsCompact M) :
    ∃ (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (s₀ : ℝ),
      ContDiff ℝ 1 V ∧ 0 < s₀ ∧
      ∀ w ∈ M, ∀ u ∈ Ioo (0 : ℝ) s₀, w + u • V w ∈ interior M := by
  classical
  have hloc : ∀ p : M, ∃ r > 0, ∃ v : EuclideanSpace ℝ (Fin n), ∃ δ > 0,
      (ball p.1 r ⊆ interior M ∧ v = 0) ∨
      (∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)))) (i : Fin n),
        ContDiffOn ℝ 1 e e.source ∧
        ball p.1 (2 * r) ⊆ e.source ∧
        {z ∈ e.source | 0 < (e z).1 i} ⊆ interior M ∧
        (∀ z ∈ e.source, z ∈ M ↔ 0 ≤ (e z).1 i) ∧
        (∀ w ∈ ball p.1 (2 * r), (1 / 2 : ℝ) ≤ (fderiv ℝ e w v).1 i) ∧
        (∀ z ∈ M ∩ ball p.1 r, ∀ t ∈ Ioo (0 : ℝ) δ, z + t • v ∈ interior M)) :=
    fun p ↦ local_inward_dir hM p.2
  choose r hr_pos v δ hδ_pos hspec using hloc
  obtain ⟨s, hs_cov⟩ := hM_comp.elim_finite_subcover (fun p : M ↦ ball p.1 (r p / 2))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩)
  let ψ : ∀ p : M, ContDiffBump p.1 := fun p ↦
    ⟨r p / 2, r p, half_pos (hr_pos p), half_lt_self (hr_pos p)⟩
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ∑ p ∈ s, (ψ p : EuclideanSpace ℝ (Fin n) → ℝ) x • v p
  have hV_cd : ContDiff ℝ 1 V :=
    ContDiff.sum fun p _ ↦ ((ψ p).contDiff (n := (1 : ℕ∞))).smul contDiff_const
  have hV_loc : ∀ q : M, ∃ ρ > 0, ∃ σ > 0,
      ∀ w ∈ M ∩ ball q.1 ρ, ∀ u ∈ Ioo (0 : ℝ) σ, w + u • V w ∈ interior M := by
    rintro ⟨q, hq⟩
    by_cases hq_int : q ∈ interior M
    · obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_interior q hq_int
      obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ :=
        Metric.continuousAt_iff.mp hV_cd.continuous.continuousAt 1 one_pos
      set ρ : ℝ := min (ε / 2) ρ₀
      set σ : ℝ := (ε / 2) / (‖V q‖ + 1)
      refine ⟨ρ, lt_min (half_pos hε_pos) hρ₀_pos, σ, by positivity, fun w hw u hu ↦ hε_sub ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hwq : ‖w - q‖ < ε / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hw.2) (min_le_left _ _)
      have hVw : ‖V w‖ ≤ ‖V q‖ + 1 := by
        have h1 : dist (V w) (V q) < 1 :=
          hρ₀_sub (lt_of_lt_of_le (Metric.mem_ball.mp hw.2) (min_le_right _ _))
        rw [dist_eq_norm] at h1
        calc ‖V w‖ = ‖(V w - V q) + V q‖ := by rw [sub_add_cancel]
          _ ≤ ‖V w - V q‖ + ‖V q‖ := norm_add_le _ _
          _ ≤ 1 + ‖V q‖ := add_le_add h1.le le_rfl
          _ = ‖V q‖ + 1 := add_comm 1 _
      have huV : ‖u • V w‖ < ε / 2 := by
        calc ‖u • V w‖ = u * ‖V w‖ := by rw [norm_smul, Real.norm_of_nonneg hu.1.le]
          _ ≤ u * (‖V q‖ + 1) := mul_le_mul_of_nonneg_left hVw hu.1.le
          _ < σ * (‖V q‖ + 1) := mul_lt_mul_of_pos_right hu.2 (by positivity)
          _ = ε / 2 := by dsimp only [σ]; rw [div_mul_cancel₀ _ (by positivity)]
      calc ‖w + u • V w - q‖ = ‖(w - q) + u • V w‖ := by rw [add_sub_right_comm]
        _ ≤ ‖w - q‖ + ‖u • V w‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hwq huV
        _ = ε := add_halves ε
    · obtain ⟨p₀, hp₀, hqp₀⟩ := mem_iUnion₂.mp (hs_cov hq)
      rcases hspec p₀ with ⟨hball_int, _⟩ |
        ⟨e₀, i₀, he₀, h2r_src, hpos_int, hmem_iff, h2r_ψ, _⟩
      · exact absurd (hball_int (Metric.ball_subset_ball (half_le_self (hr_pos p₀).le) hqp₀))
          hq_int
      · have hq_2r : q ∈ ball p₀.1 (2 * r p₀) :=
          Metric.ball_subset_ball (by linarith [hr_pos p₀]) hqp₀
        have hq_src : q ∈ e₀.source := h2r_src hq_2r
        have he0q : (e₀ q).1 i₀ = 0 := by
          have hle : 0 ≤ (e₀ q).1 i₀ := (hmem_iff q hq_src).mp hq
          have hngt : ¬(0 < (e₀ q).1 i₀) := fun hgt ↦ hq_int (hpos_int ⟨hq_src, hgt⟩)
          linarith
        let projL : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n))) →L[ℝ] ℝ :=
          (EuclideanSpace.proj i₀).comp (ContinuousLinearMap.fst ℝ _ _)
        have hterm_nn : ∀ p ∈ s, 0 ≤ (ψ p q) * (fderiv ℝ e₀ q (v p)).1 i₀ := by
          intro p _
          by_cases hψ0 : ψ p q = 0
          · simp [hψ0]
          · refine mul_nonneg (ψ p).nonneg ?_
            have hqp : q ∈ ball p.1 (r p) := by
              rw [← (ψ p).support_eq]; exact Function.mem_support.mpr hψ0
            have hin_p : ∀ t ∈ Ioo (0 : ℝ) (δ p), q + t • v p ∈ interior M := by
              rcases hspec p with ⟨hb, hv0⟩ | ⟨_, _, _, _, _, _, _, hin⟩
              · intro t _; rw [hv0, smul_zero, add_zero]; exact hb hqp
              · exact hin q ⟨hq, hqp⟩
            have hd_e : HasFDerivAt e₀ (fderiv ℝ e₀ q) (q + (0 : ℝ) • v p) := by
              simpa using DifferentiableAt.hasFDerivAt
                ((he₀.differentiableOn one_ne_zero q hq_src).differentiableAt
                  (e₀.open_source.mem_nhds hq_src))
            have hd_line : HasDerivAt (fun t : ℝ ↦ q + t • v p) (v p) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v p)).const_add q
            have hd_g := projL.hasFDerivAt.comp_hasDerivAt 0 (hd_e.comp_hasDerivAt 0 hd_line)
            obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.isOpen_iff.mp e₀.open_source q hq_src
            have hε₁_lt : (0 : ℝ) < min (δ p) (ε₁ / (‖v p‖ + 1)) :=
              lt_min (hδ_pos p) (div_pos hε₁_pos (by positivity))
            have hmem_nhds : Ioo (0 : ℝ) (min (δ p) (ε₁ / (‖v p‖ + 1))) ∈ 𝓝[>] (0 : ℝ) :=
              Ioo_mem_nhdsGT hε₁_lt
            refine ge_of_tendsto hd_g.tendsto_slope_zero_right
              (Filter.eventually_of_mem hmem_nhds fun t ht ↦ ?_)
            have ht_src : q + t • v p ∈ e₀.source := by
              refine hε₁_sub ?_
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg ht.1.le]
              calc t * ‖v p‖ ≤ (ε₁ / (‖v p‖ + 1)) * ‖v p‖ :=
                  mul_le_mul_of_nonneg_right (ht.2.le.trans (min_le_right _ _)) (norm_nonneg _)
                _ < ε₁ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
            have hge0 := (hmem_iff _ ht_src).mp
              (interior_subset (hin_p t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩))
            have ht_val : (⇑projL ∘ ⇑e₀ ∘ fun s : ℝ ↦ q + s • v p) (0 + t) =
                (e₀ (q + t • v p)).1 i₀ := by simp [projL]
            have h0_val : (⇑projL ∘ ⇑e₀ ∘ fun s : ℝ ↦ q + s • v p) 0 = 0 := by
              simp [projL, he0q]
            rw [ht_val, h0_val, sub_zero, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.mpr ht.1.le) hge0
        have hV_deriv : (1 / 2 : ℝ) ≤ (fderiv ℝ e₀ q (V q)).1 i₀ := by
          have hlin : projL (fderiv ℝ e₀ q (V q)) =
              ∑ p ∈ s, (ψ p q) * projL (fderiv ℝ e₀ q (v p)) := by
            simp only [V, map_sum, map_smul, smul_eq_mul]
          change (1 / 2 : ℝ) ≤ projL (fderiv ℝ e₀ q (V q))
          rw [hlin]
          have hp₀_val : (1 / 2 : ℝ) ≤ (ψ p₀ q) * projL (fderiv ℝ e₀ q (v p₀)) := by
            rw [(ψ p₀).one_of_mem_closedBall (ball_subset_closedBall hqp₀), one_mul]
            exact h2r_ψ q hq_2r
          exact hp₀_val.trans (Finset.single_le_sum hterm_nn hp₀)
        exact boundary_inward_nbhd hV_cd e₀ i₀ he₀ hpos_int hmem_iff hq_src (by linarith)
  choose ρ hρ_pos σ hσ_pos hV_ball using hV_loc
  obtain ⟨t, ht_cov⟩ := hM_comp.elim_finite_subcover (fun q : M ↦ ball q.1 (ρ q))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos ⟨x, hx⟩)⟩)
  by_cases ht_ne : t.Nonempty
  · refine ⟨V, t.inf' ht_ne σ, hV_cd, (Finset.lt_inf'_iff ht_ne).mpr fun q _ ↦ hσ_pos q,
      fun w hw u hu ↦ ?_⟩
    obtain ⟨q, hqt, hwq⟩ := mem_iUnion₂.mp (ht_cov hw)
    exact hV_ball q w ⟨hw, hwq⟩ u ⟨hu.1, hu.2.trans_le (Finset.inf'_le σ hqt)⟩
  · refine ⟨V, 1, hV_cd, one_pos, fun w hw _ _ ↦ ?_⟩
    obtain ⟨q, hqt, _⟩ := mem_iUnion₂.mp (ht_cov hw)
    exact absurd ⟨q, hqt⟩ ht_ne

/-- For a compact $n$-dimensional $C^1$ submanifold with boundary $M \subseteq \mathbb{E}^n$,
the intrinsic geodesic distance on `interior M` agrees with that on `M`. -/
theorem geodesicDist_interior_eq {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsC1SubmanifoldWithBoundary n M) (hM_comp : IsCompact M)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior M) (hy : y ∈ interior M) :
    geodesicDist (interior M) x y = geodesicDist M x y := by
  refine le_antisymm ?_ (geodesicDist_mono_set interior_subset x y)
  obtain ⟨V, s₀, hV1, hs₀_pos, hV_in⟩ := global_inward_field hM hM_comp
  rw [geodesicDist_def, geodesicDist_def]
  refine le_sInf fun L hL ↦ ?_
  rcases hL with ⟨γ, hγ, hmem, h0, h1, rfl⟩
  let E_err : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    (1 - 2 * t) • V (γ t) + (t * (1 - t)) • fderiv ℝ V (γ t) (derivWithin γ (Icc 0 1) t)
  have hE_cont : ContinuousOn E_err (Icc 0 1) :=
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).smul
      (hV1.continuous.continuousOn.comp hγ.continuousOn (mapsTo_univ _ _))).add
      ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).smul
        (((hV1.continuous_fderiv one_ne_zero).continuousOn.comp hγ.continuousOn
          (mapsTo_univ _ _)).clm_apply
          (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)))
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hE_cont.norm
  set M₁ : ℝ := ‖E_err t₀‖
  have hM₁_nn : 0 ≤ M₁ := norm_nonneg _
  have hL_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set ε : ℝ := min (s₀ / 2) ((δ : ℝ) / (M₁ + 1))
  have hε_pos : 0 < ε := lt_min (half_pos hs₀_pos) (by positivity)
  have hε_lt : ε < s₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs₀_pos)
  let γε : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ γ t + (ε * (t * (1 - t))) • V (γ t)
  have hγε_cd : ContDiffOn ℝ 1 γε (Icc 0 1) :=
    hγ.add ((by fun_prop : ContDiff ℝ 1 (fun t : ℝ ↦ ε * (t * (1 - t)))).contDiffOn.smul
      (hV1.contDiffOn.comp hγ (mapsTo_univ _ _)))
  have hγε_mem : ∀ t ∈ Icc (0 : ℝ) 1, γε t ∈ interior M := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [γε, h0] using hx
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa [γε, h1] using hy
    have h11 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    exact hV_in (γ t) (hmem t ht) (ε * (t * (1 - t)))
      ⟨mul_pos hε_pos (mul_pos ht0 (sub_pos.mpr ht1)),
        lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left h11 hε_pos.le) hε_lt⟩
  have hle_γε : geodesicDist (interior M) x y ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γε t‖) := by
    rw [geodesicDist_def]
    exact csInf_le (OrderBot.bddBelow _) ⟨γε, hγε_cd, hγε_mem, by simp [γε, h0], by simp [γε, h1],
      rfl⟩
  have hlen_le : ∫ t in (0 : ℝ)..1, ‖deriv γε t‖ ≤ (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) + (δ : ℝ) := by
    rw [integral_norm_deriv_eq γε, integral_norm_deriv_eq γ]
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
        ‖derivWithin γε (Icc 0 1) t‖ ≤ ‖derivWithin γ (Icc 0 1) t‖ + ε * M₁ := fun t ht ↦ by
      have ht_cc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hdγ_der := ((hγ.differentiableOn one_ne_zero t ht_cc).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
      have hdw : derivWithin γ (Icc 0 1) t = deriv γ t :=
        hdγ_der.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht_cc)
      have hdγ : HasDerivAt γ (derivWithin γ (Icc 0 1) t) t := hdw ▸ hdγ_der
      have hdV := ((hV1.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t hdγ
      have hdp : HasDerivAt (fun u : ℝ ↦ ε * (u * (1 - u))) (ε * (1 - 2 * t)) t := by
        have h := ((hasDerivAt_id t).mul
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).const_mul ε
        have hval : ε * (1 - 2 * t) = ε * (1 * (1 - t) + t * (0 - 1)) := by ring
        rw [hval]; exact h
      have hdγε : HasDerivAt γε (derivWithin γ (Icc 0 1) t + ε • E_err t) t := by
        have hsm : HasDerivAt (fun u : ℝ ↦ (ε * (u * (1 - u))) • V (γ u))
            ((ε * (t * (1 - t))) • (fderiv ℝ V (γ t)) (derivWithin γ (Icc 0 1) t) +
              (ε * (1 - 2 * t)) • V (γ t)) t :=
          hdp.smul hdV
        have hval : derivWithin γ (Icc 0 1) t + ε • E_err t =
            derivWithin γ (Icc 0 1) t +
              ((ε * (t * (1 - t))) • (fderiv ℝ V (γ t)) (derivWithin γ (Icc 0 1) t) +
                (ε * (1 - 2 * t)) • V (γ t)) := by
          dsimp only [E_err]; module
        rw [hval]; exact hdγ.add hsm
      rw [hdγε.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht_cc)]
      calc ‖derivWithin γ (Icc 0 1) t + ε • E_err t‖
          ≤ ‖derivWithin γ (Icc 0 1) t‖ + ‖ε • E_err t‖ := norm_add_le _ _
        _ = ‖derivWithin γ (Icc 0 1) t‖ + ε * ‖E_err t‖ := by
          rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
        _ ≤ ‖derivWithin γ (Icc 0 1) t‖ + ε * M₁ := by
          gcongr; exact isMaxOn_iff.mp ht₀_max t ht_cc
    have hint1 : IntervalIntegrable (fun t ↦ ‖derivWithin γε (Icc 0 1) t‖)
        MeasureTheory.volume 0 1 :=
      (hγε_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
        le_rfl).norm.intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun t ↦ ‖derivWithin γ (Icc 0 1) t‖ + ε * M₁)
        MeasureTheory.volume 0 1 :=
      ((hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
        le_rfl).norm.intervalIntegrable_of_Icc zero_le_one).add intervalIntegrable_const
    have hae : (fun t ↦ ‖derivWithin γε (Icc 0 1) t‖) ≤ᵐ[MeasureTheory.volume]
        fun t ↦ ‖derivWithin γ (Icc 0 1) t‖ + ε * M₁ := by
      have hne01 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 ∧ t ≠ 1 := by
        refine MeasureTheory.ae_iff.mpr ?_
        have hsub : {t : ℝ | ¬(t ≠ 0 ∧ t ≠ 1)} ⊆ ({0} : Set ℝ) ∪ {1} := by
          intro t ht; change ¬(t ≠ 0 ∧ t ≠ 1) at ht; push Not at ht
          by_cases h0 : t = 0
          · exact Or.inl h0
          · exact Or.inr (ht h0)
        exact MeasureTheory.measure_mono_null hsub
          (MeasureTheory.measure_union_null (MeasureTheory.measure_singleton 0)
            (MeasureTheory.measure_singleton 1))
      filter_upwards [hne01] with t hne
      by_cases ht_cc : t ∈ Icc (0 : ℝ) 1
      · exact hpt t ⟨lt_of_le_of_ne ht_cc.1 hne.1.symm, lt_of_le_of_ne ht_cc.2 hne.2⟩
      · have hnot : t ∉ closure (Icc (0 : ℝ) 1) := by simpa [closure_Icc] using ht_cc
        rw [derivWithin_zero_of_notMem_closure hnot, derivWithin_zero_of_notMem_closure hnot,
          norm_zero, zero_add]
        exact mul_nonneg hε_pos.le hM₁_nn
    have hmono := intervalIntegral.integral_mono_ae zero_le_one hint1 hint2 hae
    rw [intervalIntegral.integral_add
      ((hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
        le_rfl).norm.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    have hεM : ε * M₁ ≤ (δ : ℝ) := by
      calc ε * M₁ ≤ ((δ : ℝ) / (M₁ + 1)) * M₁ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hM₁_nn
        _ ≤ (δ : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [NNReal.coe_nonneg δ]
    linarith
  rw [← geodesicDist_def]
  calc geodesicDist (interior M) x y
      ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γε t‖) := hle_γε
    _ ≤ ENNReal.ofReal ((∫ t in (0 : ℝ)..1, ‖deriv γ t‖) + (δ : ℝ)) :=
        ENNReal.ofReal_le_ofReal hlen_le
    _ = ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) + (δ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add hL_nn (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]

end InteriorGeodesicDist

/-! ### Section 2: Sharp $C^{1,\alpha}$ Taylor Estimate on Non-Convex Domains (Lemma 4.4) -/

section Lemma44

private lemma path_taylor_bound_real {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {C : ℝ} (hC : 0 < C)
    (hHold : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U)
    (h0 : γ 0 = x) (h1 : γ 1 = y) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤
      (C / (1 + α)) * (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) ^ (1 + α) := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := derivWithin γ (Icc 0 1)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hnorm_sub : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x‖ ≤ ∫ u in (0 : ℝ)..t, ‖g u‖ := by
    intro t ht
    have hsub : γ t - x = ∫ u in (0 : ℝ)..t, g u := by
      rw [← h0]; symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hγ.continuousOn.mono (Icc_subset_Icc_right ht.2)) (fun u hu ↦ ?_)
        ((hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_le ht.2⟩
      have hd := (hγ.differentiableOn one_ne_zero u (Ioo_subset_Icc_self hu_oo)).differentiableAt
        (Icc_mem_nhds hu_oo.1 hu_oo.2)
      have hder := hd.hasDerivAt
      have hdw : g u = deriv γ u :=
        hder.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) u
          (Ioo_subset_Icc_self hu_oo))
      rwa [hdw]
    rw [hsub]
    exact intervalIntegral.norm_integral_le_integral_norm ht.1
  let φ : ℝ → ℝ := fun t ↦ f (γ t) - fderiv ℝ f x (γ t - x)
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ f (γ t) - fderiv ℝ f x) (g t)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (hf.continuousOn.comp hγ.continuousOn hmem).sub
      ((fderiv ℝ f x).continuous.continuousOn.comp (hγ.continuousOn.sub continuousOn_const)
        (mapsTo_univ _ _))
  have hφ'_cont : ContinuousOn φ' (Icc 0 1) :=
    (((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγ.continuousOn hmem).sub
      continuousOn_const).clm_apply hg_cont
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have ht_cc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hd := (hγ.differentiableOn one_ne_zero t ht_cc).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
    have hder := hd.hasDerivAt
    have hdw : g t = deriv γ t :=
      hder.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht_cc)
    have hdγ : HasDerivAt γ (g t) t := hdw ▸ hder
    have hdf := ((hf.differentiableOn one_ne_zero (γ t) (hmem t ht_cc)).differentiableAt
      (hU.mem_nhds (hmem t ht_cc))).hasFDerivAt
    have h1 : HasDerivAt (fun u ↦ f (γ u) - fderiv ℝ f x (γ u - x))
        (fderiv ℝ f (γ t) (g t) - fderiv ℝ f x (g t)) t :=
      (hdf.comp_hasDerivAt t hdγ).sub
        ((fderiv ℝ f x).hasFDerivAt.comp_hasDerivAt t (hdγ.sub_const x))
    rwa [← sub_apply (fderiv ℝ f (γ t)) (fderiv ℝ f x) (g t)] at h1
  have hnorm_int : ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ∫ t in (0 : ℝ)..1, ‖φ' t‖ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont hφ_deriv
      (hφ'_cont.intervalIntegrable_of_Icc zero_le_one)
    simp only [φ, h0, h1, sub_self, map_zero, sub_zero] at hftc
    rw [sub_right_comm (f y) (f x) _, ← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hxU : x ∈ U := h0 ▸ hmem 0 (left_mem_Icc.mpr zero_le_one)
  set L : ℝ := ∫ u in (0 : ℝ)..1, ‖deriv γ u‖
  have hL_eq : L = ∫ u in (0 : ℝ)..1, ‖g u‖ := integral_norm_deriv_eq γ
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (C / (1 + α)) * (ε + L) ^ (1 + α) := by
    intro ε hε
    let s : ℝ → ℝ := fun t ↦ ε + ∫ u in (0 : ℝ)..t, ‖g u‖
    have hs_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < s t := fun t ht ↦ by
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, ‖g u‖ :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
      linarith
    have hs_cont : ContinuousOn s (Icc 0 1) := by
      have hint : MeasureTheory.IntegrableOn (fun u ↦ ‖g u‖) (uIcc 0 1) MeasureTheory.volume := by
        rw [Set.uIcc_of_le zero_le_one]; exact hg_cont.norm.integrableOn_Icc
      exact continuousOn_const.add
        ((intervalIntegral.continuousOn_primitive_interval hint).mono
          (by rw [Set.uIcc_of_le zero_le_one]))
    have hs_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt s ‖g t‖ t := fun t ht ↦
      (intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.norm.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
        ((hg_cont.norm.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hg_cont.norm.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add ε
    have h1α : 1 + α ≠ 0 := by linarith [hα.1]
    have hG_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun u ↦ s u ^ (1 + α) / (1 + α)) (s t ^ α * ‖g t‖) t := fun t ht ↦ by
      convert ((hs_deriv t ht).rpow_const
        (Or.inl (ne_of_gt (hs_pos t (Ioo_subset_Icc_self ht))))).div_const (1 + α) using 1
      rw [show (1 + α) - 1 = α by ring]; field_simp
    have hrhs_int : IntervalIntegrable (fun t ↦ s t ^ α * ‖g t‖) MeasureTheory.volume 0 1 :=
      ((hs_cont.rpow_const fun t ht ↦ Or.inl (ne_of_gt (hs_pos t ht))).mul
        hg_cont.norm).intervalIntegrable_of_Icc zero_le_one
    have hG_ftc : ∫ t in (0 : ℝ)..1, s t ^ α * ‖g t‖ =
        s 1 ^ (1 + α) / (1 + α) - s 0 ^ (1 + α) / (1 + α) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        ((hs_cont.rpow_const fun t ht ↦ Or.inl (ne_of_gt (hs_pos t ht))).div_const (1 + α))
        hG_deriv hrhs_int
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ' t‖ ≤ C * (s t ^ α * ‖g t‖) := fun t ht ↦ by
      have hsub_le : ‖γ t - x‖ ≤ s t := by have := hnorm_sub t ht; dsimp only [s]; linarith
      calc ‖φ' t‖ ≤ ‖fderiv ℝ f (γ t) - fderiv ℝ f x‖ * ‖g t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C * ‖γ t - x‖ ^ α) * ‖g t‖ :=
            mul_le_mul_of_nonneg_right (hHold (γ t) (hmem t ht) x hxU) (norm_nonneg _)
        _ ≤ (C * s t ^ α) * ‖g t‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hsub_le hα.1) hC.le) (norm_nonneg _)
        _ = C * (s t ^ α * ‖g t‖) := by ring
    have hint_mono := intervalIntegral.integral_mono_on zero_le_one
      (hφ'_cont.norm.intervalIntegrable_of_Icc zero_le_one) (hrhs_int.const_mul C) hpt
    rw [intervalIntegral.integral_const_mul, hG_ftc] at hint_mono
    have hs0_nn : 0 ≤ s 0 ^ (1 + α) / (1 + α) :=
      div_nonneg (Real.rpow_nonneg (hs_pos 0 (left_mem_Icc.mpr zero_le_one)).le _)
        (by linarith [hα.1])
    calc ‖f y - f x - fderiv ℝ f x (y - x)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖φ' t‖ := hnorm_int
      _ ≤ C * (s 1 ^ (1 + α) / (1 + α) - s 0 ^ (1 + α) / (1 + α)) := hint_mono
      _ ≤ C * (s 1 ^ (1 + α) / (1 + α)) := mul_le_mul_of_nonneg_left (sub_le_self _ hs0_nn) hC.le
      _ = (C / (1 + α)) * (ε + L) ^ (1 + α) := by simp [s, hL_eq]; ring
  have hcont_eps : Continuous (fun ε : ℝ ↦ (C / (1 + α)) * (ε + L) ^ (1 + α)) :=
    continuous_const.mul
      ((Real.continuous_rpow_const (by linarith [hα.1])).comp (continuous_id.add continuous_const))
  have htend : Tendsto (fun ε : ℝ ↦ (C / (1 + α)) * (ε + L) ^ (1 + α)) (𝓝[>] (0 : ℝ))
      (𝓝 ((C / (1 + α)) * (0 + L) ^ (1 + α))) :=
    hcont_eps.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [L] using ge_of_tendsto htend (eventually_nhdsWithin_of_forall hbound_eps)

private lemma path_taylor_bound {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContDiffOn ℝ 1 f U)
    {C : ℝ} (hC : 0 < C)
    (hHold : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U)
    (h0 : γ 0 = x) (h1 : γ 1 = y) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤
      (C / (1 + α)) * (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) ^ (1 + α) := by
  set w : F := f y - f x - fderiv ℝ f x (y - x)
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    exact mul_nonneg (div_nonneg hC.le (by linarith [hα.1]))
      (Real.rpow_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _) _)
  · obtain ⟨ℓ, hℓ_norm, hℓ_val⟩ := exists_dual_vector ℝ w hw
    have hd_comp : ∀ z ∈ U, fderiv ℝ (fun p ↦ ℓ (f p)) z = ℓ.comp (fderiv ℝ f z) := fun z hz ↦
      (ℓ.hasFDerivAt.comp z (DifferentiableAt.hasFDerivAt
        ((hf.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)))).fderiv
    have hHold_comp : ∀ z₁ ∈ U, ∀ z₂ ∈ U,
        ‖fderiv ℝ (fun p ↦ ℓ (f p)) z₁ - fderiv ℝ (fun p ↦ ℓ (f p)) z₂‖ ≤
          C * ‖z₁ - z₂‖ ^ α := fun z₁ hz₁ z₂ hz₂ ↦ by
      rw [hd_comp z₁ hz₁, hd_comp z₂ hz₂, ← ContinuousLinearMap.comp_sub]
      calc ‖ℓ.comp (fderiv ℝ f z₁ - fderiv ℝ f z₂)‖
          ≤ ‖ℓ‖ * ‖fderiv ℝ f z₁ - fderiv ℝ f z₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (C * ‖z₁ - z₂‖ ^ α) :=
            mul_le_mul hℓ_norm.le (hHold z₁ hz₁ z₂ hz₂) (norm_nonneg _) zero_le_one
        _ = C * ‖z₁ - z₂‖ ^ α := one_mul _
    have hxU : x ∈ U := h0 ▸ hmem 0 (left_mem_Icc.mpr zero_le_one)
    have hℓ_val' : ℓ w = ‖w‖ := by simpa using hℓ_val
    have hval : ‖w‖ = ℓ (f y) - ℓ (f x) - fderiv ℝ (fun p ↦ ℓ (f p)) x (y - x) := by
      rw [← hℓ_val', hd_comp x hxU]
      simp only [w, map_sub, ContinuousLinearMap.comp_apply]
    rw [hval]
    exact (le_abs_self _).trans
      (path_taylor_bound_real hU hα (ℓ.contDiff.comp_contDiffOn hf) hC hHold_comp hγ hmem h0 h1)

/-- Sharp $C^{1,\alpha}$ Taylor remainder estimate on a non-convex open domain
$U \subseteq \mathbb{E}^n$ satisfying the domain regularity hypothesis
$U = \mathrm{interior}(\overline{U})$ whose closure $\overline{U}$ is a compact connected
$n$-dimensional $C^1$ submanifold with boundary having geodesic distortion constant
$\lambda_M > 0$: if $f \in C^1(U, F)$ satisfies $\|\mathrm{d}f_x - \mathrm{d}f_y\| \le
C \|x - y\|^\alpha$ on $U$, then
$\|f(y) - f(x) - \mathrm{d}f_x(y - x)\| \le \frac{C \lambda_M^{1+\alpha}}{1+\alpha}
\|y - x\|^{1+\alpha}$ for all $x, y \in U$. -/
theorem lem_carac_c1alpha_2 {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hU_eq : U = interior (closure U))
    (hM_sub : IsC1SubmanifoldWithBoundary n (closure U))
    (hM_comp : IsCompact (closure U)) (_hM_conn : IsConnected (closure U))
    {lamM : ℝ} (hlam_pos : 0 < lamM)
    (hlam : ∀ x ∈ closure U, ∀ y ∈ closure U,
      geodesicDist (closure U) x y ≤ ENNReal.ofReal (lamM * ‖x - y‖))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContDiffOn ℝ 1 f U)
    {C : ℝ} (hC : 0 < C)
    (hHold : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∀ x ∈ U, ∀ y ∈ U,
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤
        (C * lamM ^ (1 + α) / (1 + α)) * ‖y - x‖ ^ (1 + α) := by
  intro x hx y hy
  have hx' : x ∈ interior (closure U) := hU_eq ▸ hx
  have hy' : y ∈ interior (closure U) := hU_eq ▸ hy
  have hdist_eq : geodesicDist U x y = geodesicDist (closure U) x y := by
    nth_rw 1 [hU_eq]
    exact geodesicDist_interior_eq hM_sub hM_comp hx' hy'
  have hdist_le : geodesicDist U x y ≤ ENNReal.ofReal (lamM * ‖x - y‖) :=
    hdist_eq ▸ hlam x (subset_closure hx) y (subset_closure hy)
  have hdist_ne_top : geodesicDist U x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist_le
  set d : ℝ := (geodesicDist U x y).toReal
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
  have hd_le : d ≤ lamM * ‖y - x‖ := by
    rw [norm_sub_rev]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hlam_pos.le (norm_nonneg _)) hdist_le
  have hbound_delta : ∀ δ : ℝ, 0 < δ →
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (C / (1 + α)) * (d + δ) ^ (1 + α) := fun δ hδ ↦ by
    have hlt : geodesicDist U x y < geodesicDist U x y + ENNReal.ofReal δ :=
      ENNReal.lt_add_right hdist_ne_top (ENNReal.ofReal_pos.mpr hδ).ne'
    rw [geodesicDist_def, sInf_lt_iff] at hlt
    rcases hlt with ⟨L', ⟨γ, hγ, hmem, h0, h1, rfl⟩, hL⟩
    have hL_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
    rw [← geodesicDist_def, ← ENNReal.ofReal_toReal hdist_ne_top, ← ENNReal.ofReal_add hd_nn hδ.le,
      ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hL
    exact (path_taylor_bound hU hα hf hC hHold hγ hmem h0 h1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL_nn hL.le (by linarith [hα.1]))
        (div_nonneg hC.le (by linarith [hα.1])))
  have hcont_delta : Continuous (fun δ : ℝ ↦ (C / (1 + α)) * (d + δ) ^ (1 + α)) :=
    continuous_const.mul
      ((Real.continuous_rpow_const (by linarith [hα.1])).comp (continuous_const.add continuous_id))
  have hd_bound : ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (C / (1 + α)) * d ^ (1 + α) := by
    have htend : Tendsto (fun δ : ℝ ↦ (C / (1 + α)) * (d + δ) ^ (1 + α)) (𝓝[>] (0 : ℝ))
        (𝓝 ((C / (1 + α)) * (d + 0) ^ (1 + α))) :=
      hcont_delta.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ge_of_tendsto htend (eventually_nhdsWithin_of_forall hbound_delta)
  have hrpow_final : d ^ (1 + α) ≤ lamM ^ (1 + α) * ‖y - x‖ ^ (1 + α) := by
    calc d ^ (1 + α) ≤ (lamM * ‖y - x‖) ^ (1 + α) :=
        Real.rpow_le_rpow hd_nn hd_le (by linarith [hα.1])
      _ = lamM ^ (1 + α) * ‖y - x‖ ^ (1 + α) := Real.mul_rpow hlam_pos.le (norm_nonneg _)
  calc ‖f y - f x - fderiv ℝ f x (y - x)‖
      ≤ (C / (1 + α)) * d ^ (1 + α) := hd_bound
    _ ≤ (C / (1 + α)) * (lamM ^ (1 + α) * ‖y - x‖ ^ (1 + α)) :=
        mul_le_mul_of_nonneg_left hrpow_final (div_nonneg hC.le (by linarith [hα.1]))
    _ = (C * lamM ^ (1 + α) / (1 + α)) * ‖y - x‖ ^ (1 + α) := by ring

/-- Existential form of the sharp $C^{1,\alpha}$ Taylor remainder estimate on an open domain
$U \subseteq \mathbb{E}^n$ satisfying the domain regularity hypothesis
$U = \mathrm{interior}(\overline{U})$ whose closure is a compact connected $n$-dimensional
$C^1$ submanifold with boundary, obtaining the geodesic distortion constant $\lambda_M > 0$
directly from `lem_distance_geodesique_norme_rn`. -/
theorem lem_carac_c1alpha_2_exists {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hU_eq : U = interior (closure U))
    (hM_sub : IsC1SubmanifoldWithBoundary n (closure U))
    (hM_comp : IsCompact (closure U)) (hM_conn : IsConnected (closure U))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContDiffOn ℝ 1 f U)
    {C : ℝ} (hC : 0 < C)
    (hHold : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ lamM > 0, ∀ x ∈ U, ∀ y ∈ U,
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤
        (C * lamM ^ (1 + α) / (1 + α)) * ‖y - x‖ ^ (1 + α) := by
  obtain ⟨lamM, hlam_pos, hlam⟩ := lem_distance_geodesique_norme_rn hM_sub hM_comp hM_conn
  exact ⟨lamM, hlam_pos, lem_carac_c1alpha_2 hU hU_eq hM_sub hM_comp hM_conn hlam_pos hlam
    hα hf hC hHold⟩

end Lemma44


end Papers.arxiv_2602_12999
