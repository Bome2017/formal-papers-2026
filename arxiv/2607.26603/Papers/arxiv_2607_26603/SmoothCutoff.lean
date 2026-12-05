module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_26603.SmoothCutoffMaps

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth Bundle Cutoff Extension and Basewise Hölder Bounds (`arXiv:2607.26603`, Section 4)

This module proves uniform local coordinate estimates and the master Section 4 smooth cutoff
extension theorem `exists_smooth_cutoff_global_extension`, verifying that on a compact `C^1`
boundaryless Riemannian manifold `X` and `C^2` vector bundle `E → X`, the cutoff perturbation
`φtilde = ξ • φ` yields an admissible global perturbation with arbitrarily small supremum norm
and uniform basewise `β`-Hölder regularity (`arXiv:2607.26603`, Section 4, inside
`namespace Papers.arxiv_2607_26603`).

## Main declarations

- `exists_isBaseHolderAuto_bundleZeroSectionDeriv`
- `exists_smooth_cutoff_global_extension`

## Source correspondence

- Section 4 (`arXiv:2607.26603`, lines 890–961): uniform local chart bounds, fiberwise `O(r)`
  Lipschitz and `O(r^2)` supremum bounds, and basewise `β`-Hölder bounds for `A` and `ξ • φ`.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Papers.arxiv_2607_26603

/-! ### 4. Uniform Local Coordinate Bounds on Compact Trivialization Pairs -/

section LocalPairCoordEstimates

variable {EB H X F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H} [I.Boundaryless]
  [MetricSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle EB (fun x : X ↦ TangentSpace I x)] [IsRiemannianManifold I X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle 2 F E I]

private lemma rpow_ge_self_of_lt_one {d β : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hβ1 : β ≤ 1) : d ≤ d ^ β := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · exact Real.rpow_nonneg le_rfl β
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hβ1

private lemma exists_compact_pair_coord_bounds
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    (e₁ e₂ : Trivialization F (π F E)) [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂]
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ e₁.baseSet)
    (hK₂ : IsCompact K₂) (hK₂_sub : K₂ ⊆ e₂.baseSet) :
    let A := bundleZeroSectionDeriv Φ f hf_cov hf_zero
    let φ := bundleNonlinearRemainder Φ f hf_cov hf_zero
    ∃ R > 0, ∃ δ > 0, ∃ M > 0,
      (∀ x ∈ K₁ ∩ f ⁻¹' K₂,
        ‖(e₂.continuousLinearMapAt ℝ (f x)).comp
          ((A x).toContinuousLinearMap.comp (e₁.symmL ℝ x))‖ ≤ M) ∧
      (∀ x ∈ K₁ ∩ f ⁻¹' K₂, ∀ x' ∈ K₁ ∩ f ⁻¹' K₂, dist x x' < δ →
        ‖(e₂.continuousLinearMapAt ℝ (f x)).comp
            ((A x).toContinuousLinearMap.comp (e₁.symmL ℝ x)) -
          (e₂.continuousLinearMapAt ℝ (f x')).comp
            ((A x').toContinuousLinearMap.comp (e₁.symmL ℝ x'))‖ ≤ M * dist x x') ∧
      (∀ x ∈ K₁ ∩ f ⁻¹' K₂, ∀ w : F, ‖w‖ < R →
        ‖fderiv ℝ (fun z : F ↦ e₂.continuousLinearMapAt ℝ (f x) (φ x (e₁.symmL ℝ x z))) w‖ ≤
          M * ‖w‖ ∧
        ‖e₂.continuousLinearMapAt ℝ (f x) (φ x (e₁.symmL ℝ x w))‖ ≤ M * ‖w‖ ^ 2) ∧
      (∀ x ∈ K₁ ∩ f ⁻¹' K₂, ∀ x' ∈ K₁ ∩ f ⁻¹' K₂, ∀ w : F,
        dist x x' < δ → ‖w‖ < R →
        ‖e₂.continuousLinearMapAt ℝ (f x) (φ x (e₁.symmL ℝ x w)) -
          e₂.continuousLinearMapAt ℝ (f x') (φ x' (e₁.symmL ℝ x' w))‖ ≤
            M * dist x x' * ‖w‖) := by
  classical
  intro A φ
  let S : Set X := K₁ ∩ f ⁻¹' K₂
  have hS_comp : IsCompact S := hK₁.inter_right (hK₂.isClosed.preimage f.continuous)
  let Ahat : X → F →L[ℝ] F := fun x ↦
    (e₂.continuousLinearMapAt ℝ (f x)).comp ((A x).toContinuousLinearMap.comp (e₁.symmL ℝ x))
  let φhat : X → F → F := fun x z ↦ e₂.continuousLinearMapAt ℝ (f x) (φ x (e₁.symmL ℝ x z))
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, one_pos, 1, one_pos, 1, one_pos, ?_, ?_, ?_, ?_⟩
    all_goals intro x hx; have hx' : x ∈ S := hx; rw [hS_empty] at hx'; exact False.elim hx'
  · have hloc : ∀ z : S, ∃ r > 0, ∃ R₀ > 0, ∃ M₀ > 0,
        (∀ x ∈ Metric.ball (z : X) r, ‖Ahat x‖ ≤ M₀) ∧
        (∀ x ∈ Metric.ball (z : X) r, ∀ x' ∈ Metric.ball (z : X) r,
          ‖Ahat x - Ahat x'‖ ≤ M₀ * dist x x') ∧
        (∀ x ∈ Metric.ball (z : X) r, ∀ w : F, ‖w‖ < R₀ →
          ‖fderiv ℝ (φhat x) w‖ ≤ M₀ * ‖w‖ ∧ ‖φhat x w‖ ≤ M₀ * ‖w‖ ^ 2) ∧
        (∀ x ∈ Metric.ball (z : X) r, ∀ x' ∈ Metric.ball (z : X) r, ∀ w : F,
          ‖w‖ < R₀ → ‖φhat x w - φhat x' w‖ ≤ M₀ * dist x x' * ‖w‖) := by
      rintro ⟨x₀, hx₀₁_K, hx₀₂_K⟩
      obtain ⟨ρ₀, hρ₀, R₀, hR₀, C₂, hC₂, _, hρ_base, hG_cd2, _, hbase_lip, hfib_lip, hmixed⟩ :=
        exists_localBundleCoord_fderiv_contDiffOn_and_mixed_bound Φ.contMDiff f.continuous x₀
          (hf_zero x₀) e₁ e₂ (hK₁_sub hx₀₁_K) (hK₂_sub hx₀₂_K)
      let u₀ : EB := extChartAt I x₀ x₀
      let Ghat : EB → F → F := localBundleCoord I x₀ e₁ e₂ Φ
      obtain ⟨r₀, hr₀, _, _, L_c, hLc_pos, hr_sub, -, -, -, -, -, hr_lip⟩ :=
        exists_ball_extChartAt_lipschitz (I := I) x₀ (Filter.inter_mem
          (chart_source_mem_nhds H x₀) ((continuousAt_extChartAt x₀).preimage_mem_nhds
            (Metric.ball_mem_nhds u₀ hρ₀)))
      have hmem_triv : ∀ x ∈ Metric.ball x₀ r₀, x ∈ (chartAt H x₀).source ∧
          extChartAt I x₀ x ∈ Metric.ball u₀ ρ₀ ∧ x ∈ e₁.baseSet ∧ f x ∈ e₂.baseSet :=
        fun x hx ↦ by
        have hxW := (hr_sub hx).1
        have hbase := hρ_base ⟨extChartAt I x₀ x, hxW.2,
          (extChartAt I x₀).left_inv (by simpa using hxW.1)⟩
        exact ⟨hxW.1, hxW.2, hbase.1, hbase.2⟩
      have hA_eq : ∀ x ∈ Metric.ball x₀ r₀, fderiv ℝ (Ghat (extChartAt I x₀ x)) 0 = Ahat x :=
        fun x hx ↦ by
        rcases hmem_triv x hx with ⟨hx_src, _, hx₁, hx₂⟩
        exact fderiv_localBundleCoord_extChartAt_zero x₀ e₁ e₂ Φ f hf_cov hf_zero hx_src hx₁ hx₂
      have hG_zero : ∀ x ∈ Metric.ball x₀ r₀, Ghat (extChartAt I x₀ x) 0 = 0 := fun x hx ↦ by
        rcases hmem_triv x hx with ⟨hx_src, _, hx₁, hx₂⟩
        have hx_ext : (extChartAt I x₀).symm (extChartAt I x₀ x) = x :=
          (extChartAt I x₀).left_inv (by simpa using hx_src)
        exact localBundleCoord_zero x₀ e₁ e₂ hf_zero (hx_ext.symm ▸ hx₁) (hx_ext.symm ▸ hx₂)
      have hφ_eq : ∀ x ∈ Metric.ball x₀ r₀,
          φhat x = fun z : F ↦ Ghat (extChartAt I x₀ x) z - Ahat x z := fun x hx ↦ by
        rcases hmem_triv x hx with ⟨hx_src, _, hx₁, hx₂⟩
        ext z; dsimp only [φhat, φ, Ahat, Ghat, A]
        rw [bundleNonlinearRemainder_apply, map_sub,
          localBundleCoord_extChartAt_eq (I := I) x₀ e₁ e₂ Φ f hf_cov hx_src hx₁ hx₂,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe]
      let M₀ : ℝ := max (max C₂ (C₂ * L_c)) (‖Ahat x₀‖ + C₂ * L_c * r₀ + 1)
      have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hC₂ ((le_max_left _ _).trans (le_max_left _ _))
      have hCLc_le : C₂ * L_c ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _)
      refine ⟨r₀, hr₀, R₀, hR₀, M₀, hM₀_pos, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hdiff : ‖Ahat x - Ahat x₀‖ ≤ C₂ * L_c * r₀ := by
          rw [← hA_eq x hx, ← hA_eq x₀ (Metric.mem_ball_self hr₀)]
          calc ‖fderiv ℝ (Ghat (extChartAt I x₀ x)) 0 - fderiv ℝ (Ghat u₀) 0‖
              ≤ C₂ * ‖extChartAt I x₀ x - u₀‖ := hbase_lip _ (hmem_triv x hx).2.1 _
                (hmem_triv x₀ (Metric.mem_ball_self hr₀)).2.1 0 (Metric.mem_ball_self hR₀)
            _ ≤ C₂ * (L_c * dist x x₀) := mul_le_mul_of_nonneg_left
                (hr_lip x hx x₀ (Metric.mem_ball_self hr₀)) hC₂.le
            _ ≤ C₂ * L_c * r₀ := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hx).le (by positivity)
        have htri : ‖Ahat x‖ ≤ ‖Ahat x₀‖ + ‖Ahat x - Ahat x₀‖ := by
          simpa only [add_sub_cancel] using norm_add_le (Ahat x₀) (Ahat x - Ahat x₀)
        exact (htri.trans (by linarith)).trans ((by linarith :
          ‖Ahat x₀‖ + C₂ * L_c * r₀ ≤ ‖Ahat x₀‖ + C₂ * L_c * r₀ + 1).trans (le_max_right _ _))
      · intro x hx x' hx'
        rw [← hA_eq x hx, ← hA_eq x' hx']
        calc ‖fderiv ℝ (Ghat (extChartAt I x₀ x)) 0 - fderiv ℝ (Ghat (extChartAt I x₀ x')) 0‖
            ≤ C₂ * ‖extChartAt I x₀ x - extChartAt I x₀ x'‖ := hbase_lip _ (hmem_triv x hx).2.1
              _ (hmem_triv x' hx').2.1 0 (Metric.mem_ball_self hR₀)
          _ ≤ M₀ * dist x x' := ((mul_le_mul_of_nonneg_left (hr_lip x hx x' hx') hC₂.le).trans_eq
              (mul_assoc C₂ L_c _).symm).trans (mul_le_mul_of_nonneg_right hCLc_le dist_nonneg)
      · intro x hx w hw
        have hu := (hmem_triv x hx).2.1
        have hfderiv_φ : ∀ z : F, ‖z‖ < R₀ →
            HasFDerivAt (φhat x) (fderiv ℝ (Ghat (extChartAt I x₀ x)) z - Ahat x) z := fun z hz ↦ by
          have hz_ball : z ∈ Metric.ball (0 : F) R₀ := by rwa [Metric.mem_ball, dist_zero_right]
          rw [hφ_eq x hx]
          exact (((((hG_cd2 _ ⟨hu, hz_ball⟩).contDiffAt ((Metric.isOpen_ball.prod
            Metric.isOpen_ball).mem_nhds ⟨hu, hz_ball⟩)).comp z
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
            (by simp)).hasFDerivAt).sub (Ahat x).hasFDerivAt
        have hC₂_le : C₂ ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
        refine ⟨?_, ?_⟩
        · rw [(hfderiv_φ w hw).fderiv, ← hA_eq x hx]
          exact (hfib_lip _ hu w (by rwa [Metric.mem_ball, dist_zero_right])).trans
            (mul_le_mul_of_nonneg_right hC₂_le (norm_nonneg w))
        · have hmvt := (convex_closedBall (0 : F) ‖w‖).norm_image_sub_le_of_norm_fderiv_le
            (fun z hz ↦ by
              have hz' : ‖z‖ ≤ ‖w‖ := by
                simpa only [Metric.mem_closedBall, dist_zero_right] using hz
              exact (hfderiv_φ z (hz'.trans_lt hw)).differentiableAt)
            (fun z hz ↦ by
              rw [Metric.mem_closedBall, dist_zero_right] at hz
              rw [(hfderiv_φ z (hz.trans_lt hw)).fderiv, ← hA_eq x hx]
              have hz_ball : z ∈ Metric.ball (0 : F) R₀ := by
                rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_lt hw
              exact (hfib_lip _ hu z hz_ball).trans
                ((mul_le_mul_of_nonneg_right hC₂_le (norm_nonneg z)).trans
                  (mul_le_mul_of_nonneg_left hz hM₀_pos.le)))
            (Metric.mem_closedBall_self (norm_nonneg w))
            (by rw [Metric.mem_closedBall, dist_zero_right])
          have hφ0 : φhat x 0 = 0 := by
            dsimp only [φhat, φ]; rw [map_zero, bundleNonlinearRemainder_zero, map_zero]
          rw [hφ0, sub_zero, sub_zero] at hmvt; simpa only [sq, mul_assoc] using hmvt
      · intro x hx x' hx' w hw
        have hm := hmixed _ (hmem_triv x hx).2.1 _ (hmem_triv x' hx').2.1 w
          (by rwa [Metric.mem_ball, dist_zero_right])
        change ‖(Ghat (extChartAt I x₀ x) w - Ghat (extChartAt I x₀ x) 0 -
            fderiv ℝ (Ghat (extChartAt I x₀ x)) 0 w) -
          (Ghat (extChartAt I x₀ x') w - Ghat (extChartAt I x₀ x') 0 -
            fderiv ℝ (Ghat (extChartAt I x₀ x')) 0 w)‖ ≤ _ at hm
        rw [hG_zero x hx, hG_zero x' hx', sub_zero, sub_zero, hA_eq x hx, hA_eq x' hx',
          ← congrFun (hφ_eq x hx) w, ← congrFun (hφ_eq x' hx') w] at hm
        calc ‖φhat x w - φhat x' w‖ ≤ C₂ * ‖extChartAt I x₀ x - extChartAt I x₀ x'‖ * ‖w‖ := hm
          _ ≤ M₀ * dist x x' * ‖w‖ := mul_le_mul_of_nonneg_right
              (((mul_le_mul_of_nonneg_left (hr_lip x hx x' hx') hC₂.le).trans_eq
                (mul_assoc C₂ L_c _).symm).trans
                (mul_le_mul_of_nonneg_right hCLc_le dist_nonneg)) (norm_nonneg w)
    choose r hr R₀ hR₀ M₀ hM₀ hA_bd hA_lip hφ_fib hφ_mix using hloc
    obtain ⟨t, ht_cover⟩ := hS_comp.elim_finite_subcover
      (fun z : S ↦ Metric.ball (z : X) (r z)) (fun _ ↦ Metric.isOpen_ball)
      (fun x hxS ↦ Set.mem_iUnion.mpr ⟨⟨x, hxS⟩, Metric.mem_ball_self (hr ⟨x, hxS⟩)⟩)
    have ht_ne : t.Nonempty := by
      rcases t.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨x₀, hx₀S⟩ := hS_ne; exact False.elim (by simpa using ht_cover hx₀S)
      · exact hne
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hS_comp
      (c := fun z : t ↦ Metric.ball (z.1 : X) (r z.1)) (fun _ ↦ Metric.isOpen_ball)
      fun x hxS ↦ by
        obtain ⟨z, hzt, hxz⟩ := by simpa only [Set.mem_iUnion, exists_prop] using ht_cover hxS
        exact Set.mem_iUnion.mpr ⟨⟨z, hzt⟩, hxz⟩
    let R : ℝ := t.inf' ht_ne R₀; let M : ℝ := t.sup' ht_ne M₀
    refine ⟨R, (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ hR₀ z, δ, hδ, M,
      by obtain ⟨z₀, hz₀⟩ := ht_ne; exact (hM₀ z₀).trans_le (Finset.le_sup' M₀ hz₀),
      ?_, ?_, ?_, ?_⟩
    · intro x hxS
      obtain ⟨z, hzt, hxz⟩ := by simpa only [Set.mem_iUnion, exists_prop] using ht_cover hxS
      exact (hA_bd z x hxz).trans (Finset.le_sup' M₀ hzt)
    · intro x hxS x' _ hxx'
      obtain ⟨⟨z, hzt⟩, hsub⟩ := hleb x hxS
      exact (hA_lip z x (hsub (Metric.mem_ball_self hδ)) x'
        (hsub (by rwa [Metric.mem_ball, dist_comm]))).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' M₀ hzt) dist_nonneg)
    · intro x hxS w hw
      obtain ⟨z, hzt, hxz⟩ := by simpa only [Set.mem_iUnion, exists_prop] using ht_cover hxS
      have hpair := hφ_fib z x hxz w (hw.trans_le (Finset.inf'_le R₀ hzt))
      exact ⟨hpair.1.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' M₀ hzt) (norm_nonneg w)),
        hpair.2.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' M₀ hzt) (sq_nonneg ‖w‖))⟩
    · intro x hxS x' _ w hxx' hw
      obtain ⟨⟨z, hzt⟩, hsub⟩ := hleb x hxS
      exact (hφ_mix z x (hsub (Metric.mem_ball_self hδ)) x'
        (hsub (by rwa [Metric.mem_ball, dist_comm])) w (hw.trans_le (Finset.inf'_le R₀ hzt))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Finset.le_sup' M₀ hzt) dist_nonneg) (norm_nonneg w))

private lemma exists_uniform_cover_coord_bounds {κ : Type*} [Finite κ] [Nonempty κ]
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    (e_atlas : κ → Trivialization F (π F E)) [∀ k, MemTrivializationAtlas (e_atlas k)]
    {K : κ → Set X} (hK_comp : ∀ k, IsCompact (K k)) (hK_sub : ∀ k, K k ⊆ (e_atlas k).baseSet) :
    let A := bundleZeroSectionDeriv Φ f hf_cov hf_zero
    let φ := bundleNonlinearRemainder Φ f hf_cov hf_zero
    ∃ R_unif > 0, ∃ δ_leb > 0, ∃ M_loc > 0,
      (∀ i j : κ, ∀ x ∈ K i ∩ f ⁻¹' K j,
        ‖((e_atlas j).continuousLinearMapAt ℝ (f x)).comp
          ((A x).toContinuousLinearMap.comp ((e_atlas i).symmL ℝ x))‖ ≤ M_loc) ∧
      (∀ i j : κ, ∀ x ∈ K i ∩ f ⁻¹' K j, ∀ x' ∈ K i ∩ f ⁻¹' K j, dist x x' < δ_leb →
        ‖((e_atlas j).continuousLinearMapAt ℝ (f x)).comp
            ((A x).toContinuousLinearMap.comp ((e_atlas i).symmL ℝ x)) -
          ((e_atlas j).continuousLinearMapAt ℝ (f x')).comp
            ((A x').toContinuousLinearMap.comp ((e_atlas i).symmL ℝ x'))‖ ≤ M_loc * dist x x') ∧
      (∀ i j : κ, ∀ x ∈ K i ∩ f ⁻¹' K j, ∀ w : F, ‖w‖ < R_unif →
        ‖fderiv ℝ (fun z : F ↦ (e_atlas j).continuousLinearMapAt ℝ (f x)
          (φ x ((e_atlas i).symmL ℝ x z))) w‖ ≤ M_loc * ‖w‖ ∧
        ‖(e_atlas j).continuousLinearMapAt ℝ (f x) (φ x ((e_atlas i).symmL ℝ x w))‖ ≤
          M_loc * ‖w‖ ^ 2) ∧
      (∀ i j : κ, ∀ x ∈ K i ∩ f ⁻¹' K j, ∀ x' ∈ K i ∩ f ⁻¹' K j, ∀ w : F,
        dist x x' < δ_leb → ‖w‖ < R_unif →
        ‖(e_atlas j).continuousLinearMapAt ℝ (f x) (φ x ((e_atlas i).symmL ℝ x w)) -
          (e_atlas j).continuousLinearMapAt ℝ (f x') (φ x' ((e_atlas i).symmL ℝ x' w))‖ ≤
            M_loc * dist x x' * ‖w‖) := by
  intro A φ; let _ := Fintype.ofFinite κ
  choose R_p hR_p δ_p hδ_p M_p hM_p hA_bd hA_lip hφ_fib hφ_mix using fun p : κ × κ ↦
    exists_compact_pair_coord_bounds Φ f hf_cov hf_zero (e_atlas p.1) (e_atlas p.2)
      (hK_comp p.1) (hK_sub p.1) (hK_comp p.2) (hK_sub p.2)
  obtain ⟨p₀, hp₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (κ × κ)).Nonempty)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty R_p,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hR_p p,
    Finset.univ.inf' Finset.univ_nonempty δ_p,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hδ_p p,
    Finset.univ.sup' Finset.univ_nonempty M_p, (hM_p p₀).trans_le (Finset.le_sup' M_p hp₀),
    fun i j x hx ↦ (hA_bd (i, j) x hx).trans (Finset.le_sup' M_p (Finset.mem_univ (i, j))),
    fun i j x hx x' hx' hd ↦ (hA_lip (i, j) x hx x' hx'
      (hd.trans_le (Finset.inf'_le δ_p (Finset.mem_univ (i, j))))).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' M_p (Finset.mem_univ (i, j))) dist_nonneg),
    fun i j x hx w hw ↦ ?_, fun i j x hx x' hx' w hd hw ↦ ?_⟩
  · rcases hφ_fib (i, j) x hx w (hw.trans_le (Finset.inf'_le R_p (Finset.mem_univ (i, j)))) with
      ⟨h1, h2⟩
    have hM := Finset.le_sup' M_p (Finset.mem_univ (i, j))
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg w)),
      h2.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg ‖w‖))⟩
  · exact (hφ_mix (i, j) x hx x' hx' w
      (hd.trans_le (Finset.inf'_le δ_p (Finset.mem_univ (i, j))))
      (hw.trans_le (Finset.inf'_le R_p (Finset.mem_univ (i, j))))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Finset.le_sup' M_p (Finset.mem_univ (i, j))) dist_nonneg) (norm_nonneg w))

end LocalPairCoordEstimates

/-! ### 5. Section 4 Global Smooth Cutoff Extension and Basewise Hölder Verification -/

section SmoothCutoffExtension

section HolderAuto

variable {EB H X F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H} [I.Boundaryless]
  [MetricSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle EB (fun x : X ↦ TangentSpace I x)] [IsRiemannianManifold I X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle 2 F E I]

/-- On any finite cover of restricted linear atlas trivializations with precompact base closures,
the zero-section vertical derivative `bundleZeroSectionDeriv` satisfies `IsBaseHolderAuto` for any
exponent `0 < β < 1`. -/
theorem exists_isBaseHolderAuto_bundleZeroSectionDeriv
    {κ : Type*} [Finite κ]
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    (e_atlas : κ → Trivialization F (π F E)) [∀ k, MemTrivializationAtlas (e_atlas k)]
    {W K : κ → Set X} (hW_open : ∀ k, IsOpen (W k)) (hWK : ∀ k, W k ⊆ K k)
    (hK_comp : ∀ k, IsCompact (K k)) (hK_sub : ∀ k, K k ⊆ (e_atlas k).baseSet)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let e : κ → Trivialization F (π F E) := fun k ↦ (e_atlas k).restrOpen (W k) (hW_open k)
    let _ : ∀ k, (e k).IsLinear ℝ :=
      fun k ↦ Trivialization.isLinear_restrOpen (e_atlas k) (hW_open k)
    ∃ M_A : ℝ, IsBaseHolderAuto f.toHomeomorph
      (fun x ↦ (bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap) e M_A β := by
  classical
  intro e he_lin; let _ := Fintype.ofFinite κ
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, isBaseHolderAuto_iff.mpr ⟨one_pos, hβ0, hβ1, fun i ↦ IsEmpty.elim hκ i⟩⟩
  · let A := bundleZeroSectionDeriv Φ f hf_cov hf_zero
    obtain ⟨_, _, δ_leb, hδ_leb, M_loc, hM_loc, hA_bd, hA_lip, _, _⟩ :=
      exists_uniform_cover_coord_bounds Φ f hf_cov hf_zero e_atlas hK_comp hK_sub
    let d₀ : ℝ := min δ_leb 1
    have hd₀_pos : 0 < d₀ := lt_min hδ_leb one_pos
    have hd₀_pow : 0 < d₀ ^ β := Real.rpow_pos_of_pos hd₀_pos β
    let M_A : ℝ := max M_loc (2 * M_loc / d₀ ^ β + 1)
    refine ⟨M_A, isBaseHolderAuto_iff.mpr ⟨lt_of_lt_of_le hM_loc (le_max_left _ _),
      hβ0, hβ1, fun i j x x' hx hx' hfx hfx' ↦ ?_⟩⟩
    have memW : ∀ k y, y ∈ (e k).baseSet → y ∈ W k := fun k y hy ↦ by
      rwa [restrOpen_baseSet_of_subset (e_atlas k) (hW_open k) ((hWK k).trans (hK_sub k))] at hy
    have hxW := memW i x hx; have hx'W := memW i x' hx'
    have hfxW := memW j (f x) hfx; have hfx'W := memW j (f x') hfx'
    have hxS : x ∈ K i ∩ f ⁻¹' K j := ⟨hWK i hxW, hWK j hfxW⟩
    have hx'S : x' ∈ K i ∩ f ⁻¹' K j := ⟨hWK i hx'W, hWK j hfx'W⟩
    change ‖((e j).continuousLinearMapAt ℝ (f x)).comp
        ((A x).toContinuousLinearMap.comp ((e i).symmL ℝ x)) -
      ((e j).continuousLinearMapAt ℝ (f x')).comp
        ((A x').toContinuousLinearMap.comp ((e i).symmL ℝ x'))‖ ≤ M_A * dist x x' ^ β
    rw [continuousLinearMapAt_restrOpen_eq (e_atlas j) (hW_open j) hfxW (hK_sub j hxS.2),
      continuousLinearMapAt_restrOpen_eq (e_atlas j) (hW_open j) hfx'W (hK_sub j hx'S.2),
      symmL_restrOpen_eq (e_atlas i) (hW_open i) hxW (hK_sub i hxS.1),
      symmL_restrOpen_eq (e_atlas i) (hW_open i) hx'W (hK_sub i hx'S.1)]
    by_cases hxx' : dist x x' < d₀
    · exact ((hA_lip i j x hxS x' hx'S (hxx'.trans_le (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_left (rpow_ge_self_of_lt_one dist_nonneg
          (hxx'.trans_le (min_le_right _ _)).le hβ1.le) hM_loc.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg β))
    · push Not at hxx'
      have hsum_bd : ‖((e_atlas j).continuousLinearMapAt ℝ (f x)).comp
            ((A x).toContinuousLinearMap.comp ((e_atlas i).symmL ℝ x)) -
          ((e_atlas j).continuousLinearMapAt ℝ (f x')).comp
            ((A x').toContinuousLinearMap.comp ((e_atlas i).symmL ℝ x'))‖ ≤ 2 * M_loc := by
        simpa only [two_mul] using (norm_sub_le _ _).trans
          (add_le_add (hA_bd i j x hxS) (hA_bd i j x' hx'S))
      calc _ ≤ 2 * M_loc := hsum_bd
        _ = (2 * M_loc / d₀ ^ β) * d₀ ^ β := (div_mul_cancel₀ _ hd₀_pow.ne').symm
        _ ≤ (2 * M_loc / d₀ ^ β + 1) * d₀ ^ β := by nlinarith
        _ ≤ (2 * M_loc / d₀ ^ β + 1) * dist x x' ^ β :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd₀_pos.le hxx' hβ0.le) (by positivity)
        _ ≤ M_A * dist x x' ^ β :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg β)

end HolderAuto

section PerturbationHelpers

variable {EB H X F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H}
  [MetricSpace X] [ChartedSpace H X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [HasContDiffBump F]
  {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle 2 F E I]

private lemma cutoffPerturbation_fiber_lip_and_sup {κ : Type*} [Fintype κ]
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    (e_atlas : κ → Trivialization F (π F E)) [∀ k, (e_atlas k).IsLinear ℝ]
    {W K : κ → Set X} (hW_open : ∀ k, IsOpen (W k)) (hWK : ∀ k, W k ⊆ K k)
    (hK_sub : ∀ k, K k ⊆ (e_atlas k).baseSet) (hW_cover : ⋃ k, W k = Set.univ)
    {η : κ → X → ℝ} (hη_nonneg : ∀ k x, 0 ≤ η k x) (hη_supp : ∀ k, tsupport (η k) ⊆ W k)
    (hη_sum : ∀ x, ∑ k, η k x = 1) {c₁ c₂ C_b R_unif M_loc : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCb_pos : 0 < C_b) (hM_loc : 0 < M_loc)
    (htriv_bd : ∀ k, ∀ x ∈ K k, ∀ w : F,
      c₁ * ‖w‖ ≤ ‖(e_atlas k).symmL ℝ x w‖ ∧ ‖(e_atlas k).symmL ℝ x w‖ ≤ c₂ * ‖w‖)
    (hCb_fd : ∀ {r : ℝ}, 0 < r → ∀ w : F,
      ‖fderiv ℝ (fun z : F ↦ unitFiberBump F (r⁻¹ • z)) w‖ ≤ C_b / r)
    (hφ_fib : ∀ i j : κ, ∀ x ∈ K i ∩ f ⁻¹' K j, ∀ w : F, ‖w‖ < R_unif →
      ‖fderiv ℝ (fun z : F ↦ (e_atlas j).continuousLinearMapAt ℝ (f x)
        (bundleNonlinearRemainder Φ f hf_cov hf_zero x ((e_atlas i).symmL ℝ x z))) w‖ ≤
          M_loc * ‖w‖ ∧
      ‖(e_atlas j).continuousLinearMapAt ℝ (f x)
        (bundleNonlinearRemainder Φ f hf_cov hf_zero x ((e_atlas i).symmL ℝ x w))‖ ≤
          M_loc * ‖w‖ ^ 2)
    {r : ℝ} (hr : 0 < r) (hr_rad : 2 * c₂ * r < c₁ * R_unif) :
    let e : κ → Trivialization F (π F E) := fun k ↦ (e_atlas k).restrOpen (W k) (hW_open k)
    let _ : ∀ k, (e k).IsLinear ℝ :=
      fun k ↦ Trivialization.isLinear_restrOpen (e_atlas k) (hW_open k)
    let C_φ : ℝ := c₂ * M_loc / c₁ ^ 2
    let K_lip : ℝ := (2 * c₂ + 4 * C_b * c₂ ^ 2 / c₁) * C_φ
    let K_sup : ℝ := 4 * c₂ ^ 2 * C_φ
    (∀ (x : X) (v₁ v₂ : E x),
      ‖cutoffPerturbation e η Φ f hf_cov hf_zero r x v₁ -
        cutoffPerturbation e η Φ f hf_cov hf_zero r x v₂‖ ≤ (K_lip * r) * ‖v₁ - v₂‖) ∧
    (∀ (x : X) (v : E x),
      ‖cutoffPerturbation e η Φ f hf_cov hf_zero r x v‖ ≤ K_sup * r ^ 2) := by
  intro e he_lin C_φ K_lip K_sup
  have hCφ_pos : 0 < C_φ := by positivity
  have hclm_bd : ∀ k, ∀ y ∈ K k, ∀ u : E y, c₁ * ‖(e_atlas k).continuousLinearMapAt ℝ y u‖ ≤ ‖u‖ ∧
      ‖u‖ ≤ c₂ * ‖(e_atlas k).continuousLinearMapAt ℝ y u‖ := fun k y hy u ↦ by
    have hbd := htriv_bd k y hy ((e_atlas k).continuousLinearMapAt ℝ y u)
    rwa [(e_atlas k).symmL_continuousLinearMapAt (R := ℝ) (hK_sub k hy)] at hbd
  have hclm_op : ∀ k, ∀ y ∈ K k, ‖(e_atlas k).continuousLinearMapAt ℝ y‖ ≤ c₁⁻¹ :=
    fun k y hy ↦ ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc₁.le) fun u ↦
      (le_inv_mul_iff₀ hc₁).mpr (hclm_bd k y hy u).1
  have hsymm_op : ∀ k, ∀ y ∈ K k, ‖(e_atlas k).symmL ℝ y‖ ≤ c₂ :=
    fun k y hy ↦ ContinuousLinearMap.opNorm_le_bound _ hc₂.le fun w ↦ (htriv_bd k y hy w).2
  let φ := bundleNonlinearRemainder Φ f hf_cov hf_zero
  let ψ := cutoffPerturbation e η Φ f hf_cov hf_zero r
  have hpoint : ∀ x : X, (∀ v₁ v₂ : E x, ‖ψ x v₁ - ψ x v₂‖ ≤ (K_lip * r) * ‖v₁ - v₂‖) ∧
      (∀ v : E x, ‖ψ x v‖ ≤ K_sup * r ^ 2) := fun x ↦ by
    obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp (hW_cover ▸ Set.mem_univ x)
    obtain ⟨j₀, hfxj₀⟩ := Set.mem_iUnion.mp (hW_cover ▸ Set.mem_univ (f x))
    have hxiK := hWK i₀ hxi₀; have hfxjK := hWK j₀ hfxj₀
    let φhat₀ : F → F := fun z ↦
      (e_atlas j₀).continuousLinearMapAt ℝ (f x) (φ x ((e_atlas i₀).symmL ℝ x z))
    have hφ_decomp : φ x =
        ((e_atlas j₀).symmL ℝ (f x)) ∘ φhat₀ ∘ ((e_atlas i₀).continuousLinearMapAt ℝ x) := by
      ext v; dsimp only [Function.comp_apply, φhat₀]
      rw [(e_atlas i₀).symmL_continuousLinearMapAt (R := ℝ) (hK_sub i₀ hxiK),
        (e_atlas j₀).symmL_continuousLinearMapAt (R := ℝ) (hK_sub j₀ hfxjK)]
    have hφ_eq_fn : φ x = fun z ↦ bundleFiberMap Φ f hf_cov x z -
        bundleZeroSectionDeriv Φ f hf_cov hf_zero x z :=
      funext fun z ↦ bundleNonlinearRemainder_apply Φ f hf_cov hf_zero x z
    have hφ_diff : Differentiable ℝ (φ x) := hφ_eq_fn ▸
      ((contDiff_two_bundleFiberMap Φ.contMDiff hf_cov x).sub
        (bundleZeroSectionDeriv Φ f hf_cov hf_zero x).contDiff).differentiable (by simp)
    have hφ_ball : ∀ v : E x, ‖v‖ ≤ 2 * c₂ * r →
        ‖fderiv ℝ (φ x) v‖ ≤ C_φ * ‖v‖ ∧ ‖φ x v‖ ≤ C_φ * ‖v‖ ^ 2 := fun v hv ↦ by
      let w : F := (e_atlas i₀).continuousLinearMapAt ℝ x v
      have hw_le : ‖w‖ ≤ c₁⁻¹ * ‖v‖ := (le_inv_mul_iff₀ hc₁).mpr (hclm_bd i₀ x hxiK v).1
      have hpair := hφ_fib i₀ j₀ x ⟨hxiK, hfxjK⟩ w
        (lt_of_mul_lt_mul_left ((hclm_bd i₀ x hxiK v).1.trans_lt (hv.trans_lt hr_rad)) hc₁.le)
      have hval : ‖φ x v‖ ≤ C_φ * ‖v‖ ^ 2 := by
        rw [congrFun hφ_decomp v]
        calc ‖(e_atlas j₀).symmL ℝ (f x) (φhat₀ w)‖ ≤ c₂ * ‖φhat₀ w‖ :=
              (htriv_bd j₀ (f x) hfxjK (φhat₀ w)).2
          _ ≤ c₂ * (M_loc * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hpair.2 hc₂.le
          _ ≤ c₂ * (M_loc * (c₁⁻¹ * ‖v‖) ^ 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le 2) hM_loc.le)
              hc₂.le
          _ = C_φ * ‖v‖ ^ 2 := by dsimp only [C_φ]; field_simp
      have hfderiv_comp : fderiv ℝ (φ x) v = ((e_atlas j₀).symmL ℝ (f x)).comp
          ((fderiv ℝ φhat₀ w).comp ((e_atlas i₀).continuousLinearMapAt ℝ x)) :=
        ((((e_atlas j₀).symmL ℝ (f x)).hasFDerivAt.comp v
          ((((((e_atlas j₀).continuousLinearMapAt ℝ (f x)).differentiableAt.comp w
            ((hφ_diff _).comp w ((e_atlas i₀).symmL ℝ x).differentiableAt))).hasFDerivAt).comp v
            ((e_atlas i₀).continuousLinearMapAt ℝ x).hasFDerivAt)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ congrFun hφ_decomp z)).fderiv
      refine ⟨?_, hval⟩
      rw [hfderiv_comp]
      calc ‖((e_atlas j₀).symmL ℝ (f x)).comp
            ((fderiv ℝ φhat₀ w).comp ((e_atlas i₀).continuousLinearMapAt ℝ x))‖
          ≤ ‖(e_atlas j₀).symmL ℝ (f x)‖ *
              (‖fderiv ℝ φhat₀ w‖ * ‖(e_atlas i₀).continuousLinearMapAt ℝ x‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ c₂ * ((M_loc * ‖w‖) * c₁⁻¹) := mul_le_mul (hsymm_op j₀ (f x) hfxjK)
            (mul_le_mul hpair.1 (hclm_op i₀ x hxiK) (norm_nonneg _) (by positivity))
            (by positivity) hc₂.le
        _ ≤ c₂ * ((M_loc * (c₁⁻¹ * ‖v‖)) * c₁⁻¹) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le hM_loc.le)
              (inv_nonneg.mpr hc₁.le)) hc₂.le
        _ = C_φ * ‖v‖ := by dsimp only [C_φ]; field_simp
    let ξ_x : E x → ℝ := bundleSmoothCutoff e η r x
    have hξ_term_diff : ∀ k : κ, ∀ v : E x, ∃ Dk : E x →L[ℝ] ℝ,
        HasFDerivAt (fun z ↦ η k x * localFiberCutoff (e k) r x z) Dk v ∧
        ‖Dk‖ ≤ η k x * (C_b / (c₁ * r)) := fun k v ↦ by
      by_cases hxk : x ∈ tsupport (η k)
      · have hxWk := hη_supp k hxk; have hxKk := hWK k hxWk
        let Lk : E x →L[ℝ] F := (e k).continuousLinearMapAt ℝ x
        have hLk_eq : Lk = (e_atlas k).continuousLinearMapAt ℝ x :=
          continuousLinearMapAt_restrOpen_eq (e_atlas k) (hW_open k) hxWk (hK_sub k hxKk)
        let gk : F → ℝ := fun w ↦ unitFiberBump F (r⁻¹ • w)
        have hgk_diff : HasFDerivAt gk (fderiv ℝ gk (Lk v)) (Lk v) :=
          ((((unitFiberBump F).contDiff (n := 1)).comp (contDiff_const.smul
            contDiff_id)).differentiable one_ne_zero).differentiableAt.hasFDerivAt
        have hterm_eq : (fun z ↦ η k x * localFiberCutoff (e k) r x z) =
            fun z ↦ η k x • gk (Lk z) :=
          funext fun z ↦ by simp only [localFiberCutoff_apply, Lk, gk, smul_eq_mul]
        refine ⟨η k x • ((fderiv ℝ gk (Lk v)).comp Lk),
          hterm_eq ▸ ((hgk_diff.comp v Lk.hasFDerivAt).const_smul (η k x)), ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη_nonneg k x)]
        refine mul_le_mul_of_nonneg_left ?_ (hη_nonneg k x)
        calc ‖(fderiv ℝ gk (Lk v)).comp Lk‖ ≤ ‖fderiv ℝ gk (Lk v)‖ * ‖Lk‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (C_b / r) * c₁⁻¹ := mul_le_mul (hCb_fd hr (Lk v))
              (hLk_eq ▸ hclm_op k x hxKk) (norm_nonneg _) (by positivity)
          _ = C_b / (c₁ * r) := by field_simp
      · refine ⟨0, (hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z ↦ by
              dsimp only; rw [image_eq_zero_of_notMem_tsupport hxk, zero_mul]),
          by rw [image_eq_zero_of_notMem_tsupport hxk, zero_mul, norm_zero]⟩
    have hξ_fderiv : ∀ v : E x,
        DifferentiableAt ℝ ξ_x v ∧ ‖fderiv ℝ ξ_x v‖ ≤ C_b / (c₁ * r) := fun v ↦ by
      choose Dk hDk_fd hDk_bd using fun k : κ ↦ hξ_term_diff k v
      have hsum_fd : HasFDerivAt ξ_x (∑ k : κ, Dk k) v :=
        (HasFDerivAt.sum fun k _ ↦ hDk_fd k).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by
            dsimp only [ξ_x]; rw [bundleSmoothCutoff_apply, Finset.sum_apply])
      refine ⟨hsum_fd.differentiableAt, ?_⟩; rw [hsum_fd.fderiv]
      calc ‖∑ k : κ, Dk k‖ ≤ ∑ k : κ, ‖Dk k‖ := norm_sum_le _ _
        _ ≤ ∑ k : κ, η k x * (C_b / (c₁ * r)) := Finset.sum_le_sum fun k _ ↦ hDk_bd k
        _ = C_b / (c₁ * r) := by rw [← Finset.sum_mul, hη_sum x, one_mul]
    have hψ_diff_and_bd : ∀ v : E x, DifferentiableAt ℝ (ψ x) v ∧
        ‖fderiv ℝ (ψ x) v‖ ≤ K_lip * r ∧ ‖ψ x v‖ ≤ K_sup * r ^ 2 := fun v ↦ by
      have hψ_pt : ∀ z : E x, ψ x z = ξ_x z • φ x z :=
        cutoffPerturbation_apply e η Φ f hf_cov hf_zero r x
      have hψ_eq : ψ x = ξ_x • φ x := funext hψ_pt
      have hψ_at : DifferentiableAt ℝ (ψ x) v := hψ_eq ▸ (hξ_fderiv v).1.smul (hφ_diff v)
      by_cases hv : ‖v‖ ≤ 2 * c₂ * r
      · rcases hφ_ball v hv with ⟨hφ_fd_le, hφ_val_le⟩
        rcases bundleSmoothCutoff_bounds e hη_nonneg hη_sum r x v with ⟨hξ0, hξ1⟩
        have hsmul_fd := (hξ_fderiv v).1.hasFDerivAt.smul (hφ_diff v).hasFDerivAt
        have hsmulRight_le : ‖(fderiv ℝ ξ_x v).smulRight (φ x v)‖ ≤
            ‖fderiv ℝ ξ_x v‖ * ‖φ x v‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
            rw [ContinuousLinearMap.smulRight_apply, norm_smul]
            exact (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u)
              (norm_nonneg _)).trans_eq (by ring)
        have hφ_r2 : ‖φ x v‖ ≤ C_φ * (2 * c₂ * r) ^ 2 := hφ_val_le.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) hCφ_pos.le)
        refine ⟨hψ_at, ?_, ?_⟩
        · rw [hψ_eq, hsmul_fd.fderiv]
          have h1 : ‖ξ_x v • fderiv ℝ (φ x) v‖ ≤ 2 * c₂ * C_φ * r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hξ0]
            exact (mul_le_mul hξ1 (hφ_fd_le.trans (mul_le_mul_of_nonneg_left hv hCφ_pos.le))
              (norm_nonneg _) zero_le_one).trans_eq (by ring)
          have h2 : ‖(fderiv ℝ ξ_x v).smulRight (φ x v)‖ ≤ (4 * C_b * c₂ ^ 2 / c₁) * C_φ * r :=
            (hsmulRight_le.trans (mul_le_mul (hξ_fderiv v).2 hφ_r2 (norm_nonneg _)
              (by positivity))).trans_eq (by field_simp; ring)
          exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [K_lip]; ring)
        · rw [hψ_pt v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hξ0]
          exact (mul_le_mul hξ1 hφ_r2 (norm_nonneg _) zero_le_one).trans_eq
            (by dsimp only [K_sup]; ring)
      · push Not at hv
        have hvanish : ∀ z : E x, 2 * c₂ * r < ‖z‖ → ψ x z = 0 := fun z hz ↦ by
          have hξ_z : ξ_x z = 0 := bundleSmoothCutoff_eq_zero e hr fun k hxk ↦ by
            have hxWk := hη_supp k hxk; have hxKk := hWK k hxWk
            rw [continuousLinearMapAt_restrOpen_eq (e_atlas k) (hW_open k) hxWk (hK_sub k hxKk)]
            have hlow := (hclm_bd k x hxKk z).2
            exact le_of_mul_le_mul_left (by linarith : c₂ * (2 * r) ≤ c₂ * _) hc₂
          rw [hψ_pt z, hξ_z, zero_smul]
        have hd0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : E (f x)) v).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with z hz
          exact hvanish z hz)
        exact ⟨hψ_at, by rw [hd0.fderiv, norm_zero]; positivity,
          by rw [hvanish v hv, norm_zero]; positivity⟩
    exact ⟨fun v₁ v₂ ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hψ_diff_and_bd z).1) (fun z _ ↦ (hψ_diff_and_bd z).2.1)
        (Set.mem_univ v₂) (Set.mem_univ v₁),
      fun v ↦ (hψ_diff_and_bd v).2.2⟩
  exact ⟨fun x v₁ v₂ ↦ (hpoint x).1 v₁ v₂, fun x v ↦ (hpoint x).2 v⟩

private lemma cutoffPerturbation_isBaseHolderFiberMap {κ : Type*} [Fintype κ]
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    (e_atlas : κ → Trivialization F (π F E)) [∀ k, (e_atlas k).IsLinear ℝ]
    {W K : κ → Set X} (hW_open : ∀ k, IsOpen (W k)) (hWK : ∀ k, W k ⊆ K k)
    (hK_sub : ∀ k, K k ⊆ (e_atlas k).baseSet)
    {η : κ → X → ℝ} (hη_nonneg : ∀ k x, 0 ≤ η k x) (hη_supp : ∀ k, tsupport (η k) ⊆ W k)
    (hη_sum : ∀ x, ∑ k, η k x = 1)
    {c₁ c₂ C_b R_unif δ_leb d_sep M_loc L_η L_trans β : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCb_pos : 0 < C_b)
    (hR_unif : 0 < R_unif) (hδ_leb : 0 < δ_leb) (hd_sep : 0 < d_sep)
    (hM_loc : 0 < M_loc) (hL_η : 0 < L_η) (hL_trans : 0 < L_trans) (hβ0 : 0 < β) (hβ1 : β < 1)
    (htriv_bd : ∀ k, ∀ x ∈ K k, ∀ w : F,
      c₁ * ‖w‖ ≤ ‖(e_atlas k).symmL ℝ x w‖ ∧ ‖(e_atlas k).symmL ℝ x w‖ ≤ c₂ * ‖w‖)
    (hCb_lip : ∀ u w : F, |unitFiberBump F u - unitFiberBump F w| ≤ C_b * ‖u - w‖)
    (hsep : ∀ k, ∀ x ∈ tsupport (η k), ∀ x' : X, dist x x' < d_sep → x' ∈ W k)
    (hη_lip : ∀ k (x x' : X), |η k x - η k x'| ≤ L_η * dist x x')
    (htrans_lip : ∀ i k : κ, ∀ x ∈ K i ∩ K k, ∀ x' ∈ K i ∩ K k,
      ‖(Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) x : F →L[ℝ] F) -
        (Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) x' : F →L[ℝ] F)‖ ≤
          L_trans * dist x x')
    (hφ_quad : ∀ i j : κ, ∀ x ∈ K i ∩ f ⁻¹' K j, ∀ w : F, ‖w‖ < R_unif →
      ‖(e_atlas j).continuousLinearMapAt ℝ (f x)
        (bundleNonlinearRemainder Φ f hf_cov hf_zero x ((e_atlas i).symmL ℝ x w))‖ ≤
          M_loc * ‖w‖ ^ 2)
    (hφ_mix : ∀ i j : κ, ∀ x ∈ K i ∩ f ⁻¹' K j, ∀ x' ∈ K i ∩ f ⁻¹' K j, ∀ w : F,
      dist x x' < δ_leb → ‖w‖ < R_unif →
      ‖(e_atlas j).continuousLinearMapAt ℝ (f x)
          (bundleNonlinearRemainder Φ f hf_cov hf_zero x ((e_atlas i).symmL ℝ x w)) -
        (e_atlas j).continuousLinearMapAt ℝ (f x')
          (bundleNonlinearRemainder Φ f hf_cov hf_zero x' ((e_atlas i).symmL ℝ x' w))‖ ≤
            M_loc * dist x x' * ‖w‖) :
    let e : κ → Trivialization F (π F E) := fun k ↦ (e_atlas k).restrOpen (W k) (hW_open k)
    let _ : ∀ k, (e k).IsLinear ℝ :=
      fun k ↦ Trivialization.isLinear_restrOpen (e_atlas k) (hW_open k)
    let C_cut : ℝ := 2 * c₂ / c₁
    let d₀ : ℝ := min (min δ_leb d_sep) 1
    let M_small : ℝ :=
      ((Fintype.card κ : ℝ) * (L_η + C_b * L_trans * C_cut) * (M_loc * R_unif)) + M_loc + 1
    let M_large : ℝ := 2 * M_loc * R_unif / d₀ ^ β + 1
    let M_φtilde : ℝ := max M_small M_large
    0 < M_φtilde ∧ ∀ {r : ℝ}, 0 < r → C_cut * r ≤ R_unif →
      IsBaseHolderFiberMap f.toHomeomorph (cutoffPerturbation e η Φ f hf_cov hf_zero r)
        e M_φtilde β := by
  intro e he_lin C_cut d₀ M_small M_large M_φtilde
  have hd₀_pos : 0 < d₀ := lt_min (lt_min hδ_leb hd_sep) one_pos
  have hd₀_pow : 0 < d₀ ^ β := Real.rpow_pos_of_pos hd₀_pos β
  have hMsmall_pos : 0 < M_small := by positivity
  have hMφ_pos : 0 < M_φtilde := lt_of_lt_of_le hMsmall_pos (le_max_left _ _)
  refine ⟨hMφ_pos, fun {r} hr hr_cut ↦ isBaseHolderFiberMap_iff.mpr
    ⟨hMφ_pos, hβ0, hβ1, fun i j x x' w hx hx' hfx hfx' ↦ ?_⟩⟩
  have memW : ∀ k y, y ∈ (e k).baseSet → y ∈ W k := fun k y hy ↦ by
    rwa [restrOpen_baseSet_of_subset (e_atlas k) (hW_open k) ((hWK k).trans (hK_sub k))] at hy
  have hxW := memW i x hx; have hx'W := memW i x' hx'
  have hfxW := memW j (f x) hfx; have hfx'W := memW j (f x') hfx'
  have hxS : x ∈ K i ∩ f ⁻¹' K j := ⟨hWK i hxW, hWK j hfxW⟩
  have hx'S : x' ∈ K i ∩ f ⁻¹' K j := ⟨hWK i hx'W, hWK j hfx'W⟩
  let φ := bundleNonlinearRemainder Φ f hf_cov hf_zero
  let φhat : X → F := fun y ↦
    (e_atlas j).continuousLinearMapAt ℝ (f y) (φ y ((e_atlas i).symmL ℝ y w))
  let ξ_val : X → ℝ := fun y ↦ bundleSmoothCutoff e η r y ((e_atlas i).symmL ℝ y w)
  have heval_eq : ∀ y, y ∈ W i → f y ∈ W j →
      (e j).continuousLinearMapAt ℝ (f y)
        (cutoffPerturbation e η Φ f hf_cov hf_zero r y ((e i).symmL ℝ y w)) =
      ξ_val y • φhat y := fun y hyW hfyW ↦ by
    rw [continuousLinearMapAt_restrOpen_eq (e_atlas j) (hW_open j) hfyW (hK_sub j (hWK j hfyW)),
      symmL_restrOpen_eq (e_atlas i) (hW_open i) hyW (hK_sub i (hWK i hyW)),
      cutoffPerturbation_apply, map_smul]
  change ‖(e j).continuousLinearMapAt ℝ (f x)
      (cutoffPerturbation e η Φ f hf_cov hf_zero r x ((e i).symmL ℝ x w)) -
    (e j).continuousLinearMapAt ℝ (f x')
      (cutoffPerturbation e η Φ f hf_cov hf_zero r x' ((e i).symmL ℝ x' w))‖ ≤
        M_φtilde * dist x x' ^ β * ‖w‖
  rw [heval_eq x hxW hfxW, heval_eq x' hx'W hfx'W]
  by_cases hw_cut : C_cut * r ≤ ‖w‖
  · have hξ_zero : ∀ y ∈ K i, ξ_val y = 0 := fun y hyKi ↦
      bundleSmoothCutoff_eq_zero e hr fun k hyk ↦ by
        have hyWk := hη_supp k hyk; have hyKk := hWK k hyWk
        rw [continuousLinearMapAt_restrOpen_eq (e_atlas k) (hW_open k) hyWk (hK_sub k hyKk)]
        have hu_low := (htriv_bd i y hyKi w).1
        have hclm_u := (htriv_bd k y hyKk ((e_atlas k).continuousLinearMapAt ℝ y
          ((e_atlas i).symmL ℝ y w))).2
        rw [(e_atlas k).symmL_continuousLinearMapAt (R := ℝ) (hK_sub k hyKk)] at hclm_u
        have hcr : 2 * c₂ * r ≤ c₁ * ‖w‖ := by
          have : c₁ * (C_cut * r) = 2 * c₂ * r := by dsimp only [C_cut]; field_simp
          nlinarith
        exact le_of_mul_le_mul_left (by linarith : c₂ * (2 * r) ≤ c₂ * _) hc₂
    rw [hξ_zero x hxS.1, hξ_zero x' hx'S.1, zero_smul, zero_smul, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hMφ_pos.le (Real.rpow_nonneg dist_nonneg β)) (norm_nonneg w)
  · push Not at hw_cut
    have hw_R : ‖w‖ < R_unif := hw_cut.trans_le hr_cut
    have hφ_lin : ∀ y ∈ K i ∩ f ⁻¹' K j, ‖φhat y‖ ≤ (M_loc * R_unif) * ‖w‖ := fun y hyS ↦
      (hφ_quad i j y hyS w hw_R).trans (by
        rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hw_R.le (norm_nonneg w)) hM_loc.le)
    rcases bundleSmoothCutoff_bounds e hη_nonneg hη_sum r x ((e_atlas i).symmL ℝ x w) with ⟨_, hξx1⟩
    rcases bundleSmoothCutoff_bounds e hη_nonneg hη_sum r x' ((e_atlas i).symmL ℝ x' w) with
      ⟨hξx'0, hξx'1⟩
    by_cases hxx' : dist x x' < d₀
    · have hlt_δ : dist x x' < δ_leb :=
        (hxx'.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
      have hlt_sep : dist x x' < d_sep :=
        (hxx'.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
      have hξ_diff : |ξ_val x - ξ_val x'| ≤
          (Fintype.card κ : ℝ) * (L_η + C_b * L_trans * C_cut) * dist x x' := by
        dsimp only [ξ_val]
        rw [bundleSmoothCutoff_apply, bundleSmoothCutoff_apply, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k : κ, |η k x * localFiberCutoff (e k) r x ((e_atlas i).symmL ℝ x w) -
              η k x' * localFiberCutoff (e k) r x' ((e_atlas i).symmL ℝ x' w)|
            ≤ ∑ _k : κ, (L_η + C_b * L_trans * C_cut) * dist x x' := Finset.sum_le_sum fun k _ ↦ by
              by_cases hsupp : x ∈ tsupport (η k) ∨ x' ∈ tsupport (η k)
              · have hboth_W : x ∈ W k ∧ x' ∈ W k := by
                  rcases hsupp with hxk | hx'k
                  · exact ⟨hη_supp k hxk, hsep k x hxk x' hlt_sep⟩
                  · exact ⟨hsep k x' hx'k x (by rwa [dist_comm]), hη_supp k hx'k⟩
                have hcoord_eq : ∀ y ∈ W k, y ∈ K i →
                    (e k).continuousLinearMapAt ℝ y ((e_atlas i).symmL ℝ y w) =
                      Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) y w :=
                  fun y hyW hyK ↦ by
                  have hy₁ := hK_sub i hyK; have hy₂ := hK_sub k (hWK k hyW)
                  rw [continuousLinearMapAt_restrOpen_eq (e_atlas k) (hW_open k) hyW hy₂,
                    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e_atlas k) hy₂,
                    (e_atlas i).symmL_apply (R := ℝ) hy₁,
                    Trivialization.coordChangeL_apply (e_atlas i) (e_atlas k) ⟨hy₁, hy₂⟩]
                let bx := unitFiberBump F
                  (r⁻¹ • Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) x w)
                let bx' := unitFiberBump F
                  (r⁻¹ • Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) x' w)
                rw [localFiberCutoff_apply, localFiberCutoff_apply,
                  hcoord_eq x hboth_W.1 hxS.1, hcoord_eq x' hboth_W.2 hx'S.1]
                change |η k x * bx - η k x' * bx'| ≤ _
                rw [show η k x * bx - η k x' * bx' =
                  (η k x - η k x') * bx + η k x' * (bx - bx') by ring]
                have hbx_diff : |bx - bx'| ≤ (C_b * L_trans * C_cut) * dist x x' := by
                  have h1 := hCb_lip
                    (r⁻¹ • Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) x w)
                    (r⁻¹ • Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) x' w)
                  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr] at h1
                  let Δ : F →L[ℝ] F :=
                    (Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) x : F →L[ℝ] F) -
                      (Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) x' : F →L[ℝ] F)
                  have hΔ : ‖Δ w‖ ≤ (L_trans * dist x x') * (C_cut * r) :=
                    (ContinuousLinearMap.le_opNorm Δ w).trans (mul_le_mul
                      (htrans_lip i k x ⟨hxS.1, hWK k hboth_W.1⟩ x' ⟨hx'S.1, hWK k hboth_W.2⟩)
                      hw_cut.le (norm_nonneg w) (by positivity))
                  exact (h1.trans (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hΔ (inv_nonneg.mpr hr.le))
                    hCb_pos.le)).trans_eq (by field_simp)
                calc |(η k x - η k x') * bx + η k x' * (bx - bx')|
                    ≤ |η k x - η k x'| * |bx| + |η k x'| * |bx - bx'| := by
                      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
                  _ ≤ (L_η * dist x x') * 1 + 1 * ((C_b * L_trans * C_cut) * dist x x') := by
                      rw [abs_of_nonneg (hη_nonneg k x'), abs_of_nonneg (unitFiberBump_nonneg _)]
                      exact add_le_add
                        (mul_le_mul (hη_lip k x x') (unitFiberBump_le_one _)
                          (unitFiberBump_nonneg _) (by positivity))
                        (mul_le_mul ((Finset.single_le_sum (fun m _ ↦ hη_nonneg m x')
                          (Finset.mem_univ k)).trans_eq (hη_sum x'))
                          hbx_diff (abs_nonneg _) zero_le_one)
                  _ = (L_η + C_b * L_trans * C_cut) * dist x x' := by ring
              · push Not at hsupp
                rw [image_eq_zero_of_notMem_tsupport hsupp.1,
                  image_eq_zero_of_notMem_tsupport hsupp.2, zero_mul, zero_mul, sub_self, abs_zero]
                positivity
          _ = (Fintype.card κ : ℝ) * (L_η + C_b * L_trans * C_cut) * dist x x' := by
              simp [mul_assoc]
      rw [show ξ_val x • φhat x - ξ_val x' • φhat x' =
          (ξ_val x - ξ_val x') • φhat x + ξ_val x' • (φhat x - φhat x') by
        rw [sub_smul, smul_sub]; abel]
      have hp1 : ‖(ξ_val x - ξ_val x') • φhat x‖ ≤
          ((Fintype.card κ : ℝ) * (L_η + C_b * L_trans * C_cut) * (M_loc * R_unif)) *
            dist x x' * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hξ_diff (hφ_lin x hxS) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hp2 : ‖ξ_val x' • (φhat x - φhat x')‖ ≤ M_loc * dist x x' * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hξx'0]
        exact (mul_le_mul hξx'1 (hφ_mix i j x hxS x' hx'S w hlt_δ hw_R)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hsum : ‖(ξ_val x - ξ_val x') • φhat x + ξ_val x' • (φhat x - φhat x')‖ ≤
          M_small * dist x x' * ‖w‖ := by
        have hnn : 0 ≤ dist x x' * ‖w‖ := by positivity
        have hle := (norm_add_le _ _).trans (add_le_add hp1 hp2); dsimp only [M_small]; nlinarith
      exact hsum.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_ge_self_of_lt_one dist_nonneg (hxx'.trans_le (min_le_right _ _)).le hβ1.le)
        hMsmall_pos.le) (norm_nonneg w)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg dist_nonneg β)) (norm_nonneg w)))
    · push Not at hxx'
      have h1 : ‖ξ_val x • φhat x‖ ≤ (M_loc * R_unif) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
          (bundleSmoothCutoff_bounds e hη_nonneg hη_sum r x ((e_atlas i).symmL ℝ x w)).1]
        exact (mul_le_mul hξx1 (hφ_lin x hxS) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : ‖ξ_val x' • φhat x'‖ ≤ (M_loc * R_unif) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hξx'0]
        exact (mul_le_mul hξx'1 (hφ_lin x' hx'S) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc ‖ξ_val x • φhat x - ξ_val x' • φhat x'‖
          ≤ ‖ξ_val x • φhat x‖ + ‖ξ_val x' • φhat x'‖ := norm_sub_le _ _
        _ ≤ 2 * M_loc * R_unif * ‖w‖ := by linarith
        _ = (2 * M_loc * R_unif / d₀ ^ β) * d₀ ^ β * ‖w‖ := by rw [div_mul_cancel₀ _ hd₀_pow.ne']
        _ ≤ M_large * d₀ ^ β * ‖w‖ := by
            have hnn : 0 ≤ d₀ ^ β * ‖w‖ := by positivity
            calc _ = (2 * M_loc * R_unif / d₀ ^ β) * (d₀ ^ β * ‖w‖) := by ring
              _ ≤ (2 * M_loc * R_unif / d₀ ^ β + 1) * (d₀ ^ β * ‖w‖) :=
                  mul_le_mul_of_nonneg_right (by linarith) hnn
              _ = M_large * d₀ ^ β * ‖w‖ := by dsimp only [M_large]; ring
        _ ≤ M_φtilde * dist x x' ^ β * ‖w‖ :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hd₀_pos.le hxx' hβ0.le) (by positivity)) (norm_nonneg w)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (Real.rpow_nonneg dist_nonneg β)) (norm_nonneg w))

end PerturbationHelpers

section MasterExtension

variable {EB H X F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H} [I.Boundaryless]
  [MetricSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle EB (fun x : X ↦ TangentSpace I x)] [IsRiemannianManifold I X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle 2 F E I] [IsContinuousRiemannianBundle F E]

/-- Master Section 4 cutoff extension theorem: constructs a finite cover of restricted linear atlas
trivializations `e`, subordinate `C^1` partition of unity `η`, bi-Lipschitz constants `ℓf, Lf`,
and basewise `β`-Hölder constants `M_A, M_φtilde` (all independent of `τ, δ, ε_B`) such that for
any prescribed `0 < δ < min (1 - τ) ℓ` and `0 < ε_B`, at a sufficiently small cutoff scale `r > 0`
the global extension `Ftilde = A + ξ • φ` agrees with `Φ` near the zero section while `ξ • φ`
satisfies `IsAdmissiblePerturbation`, `bundlePerturbationBound < ε_B`, and `IsBaseHolderFiberMap`.
-/
theorem exists_smooth_cutoff_global_extension [CompactSpace X]
    (f : X ≃ₘ^1⟮I, I⟯ X)
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    {ℓ L β : ℝ}
    (hbounds : HasTwoSidedBundleBounds f.toHomeomorph
      (bundleZeroSectionDeriv Φ f hf_cov hf_zero) nrm ℓ L)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ → Trivialization F (π F E))
      (_ : ∀ k, (e k).IsLinear ℝ) (η : κ → X → ℝ) (ℓf Lf M_A M_φtilde : ℝ),
      IsLinearTrivCover F E e ∧
      (∀ k, ∃ (c : X) (W : Set X) (hW : IsOpen W),
        W ⊆ (trivializationAt F E c).baseSet ∧
        e k = (trivializationAt F E c).restrOpen W hW) ∧
      (∀ k, ContMDiff I 𝓘(ℝ, ℝ) 1 (η k)) ∧
      (∀ k x, 0 ≤ η k x) ∧
      (∀ k, tsupport (η k) ⊆ (e k).baseSet) ∧
      (∀ x, ∑ k, η k x = 1) ∧
      IsBiLipschitzHomeomorph f.toHomeomorph ℓf Lf ∧
      IsBaseHolderAuto f.toHomeomorph
        (fun x ↦ (bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap) e M_A β ∧
      0 < M_φtilde ∧
      ∀ {τ δ : ℝ}, 0 < δ → δ < min (1 - τ) ℓ → ∀ {ε_B : ℝ}, 0 < ε_B →
        ∃ (r r_eq : ℝ),
          0 < r ∧ 0 < r_eq ∧
          (∀ x : X, cutoffPerturbation e η Φ f hf_cov hf_zero r x 0 = 0) ∧
          (∀ (x : X) (v : E x), ‖v‖ < r_eq →
            bundleSmoothCutoff e η r x v = 1 ∧
            cutoffGlobalExtension e η Φ f hf_cov hf_zero r x v =
              bundleFiberMap Φ f hf_cov x v) ∧
          IsAdmissiblePerturbation F E f.toHomeomorph
            (bundleZeroSectionDeriv Φ f hf_cov hf_zero) nrm τ ℓ δ
            (cutoffPerturbation e η Φ f hf_cov hf_zero r) ∧
          bundlePerturbationBound F E f.toHomeomorph nrm
            (cutoffPerturbation e η Φ f hf_cov hf_zero r) < ε_B ∧
          IsBaseHolderFiberMap f.toHomeomorph
            (cutoffPerturbation e η Φ f hf_cov hf_zero r) e M_φtilde β := by
  classical
  obtain ⟨ℓf, Lf, hbiLip⟩ := Diffeomorph.exists_isBiLipschitzHomeomorph (I := I) f
  rcases isEmpty_or_nonempty X with hX | hX
  · let e0 : Fin 0 → Trivialization F (π F E) := Fin.elim0
    let he0 : ∀ k : Fin 0, (e0 k).IsLinear ℝ := fun k ↦ Fin.elim0 k
    refine ⟨Fin 0, inferInstance, e0, he0, Fin.elim0, ℓf, Lf, 1, 1,
      isLinearTrivCover_iff.mpr ⟨he0, by ext x; exact False.elim (hX.false x)⟩,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
      fun x ↦ hX.elim x, hbiLip,
      isBaseHolderAuto_iff.mpr ⟨one_pos, hβ0, hβ1, fun i ↦ Fin.elim0 i⟩, one_pos,
      fun {τ δ} hδ0 hδ {ε_B} hε ↦ ⟨1, 1, one_pos, one_pos, fun x ↦ hX.elim x, fun x ↦ hX.elim x,
        isAdmissiblePerturbation_iff.mpr ⟨hδ0.le, hδ, isContinuousBundleMap_iff.mpr
          (continuous_iff_continuousAt.mpr fun p ↦ hX.elim p.proj),
          fun x ↦ hX.elim x, fun x ↦ hX.elim x, ⟨0, fun x ↦ hX.elim x⟩⟩,
        by
          have _ : IsEmpty (TotalSpace F E) := ⟨fun p ↦ hX.elim p.proj⟩
          change bundlePerturbationBound F E (⇑f) nrm
            (cutoffPerturbation e0 Fin.elim0 Φ f hf_cov hf_zero 1) < ε_B
          rw [bundlePerturbationBound_def, Set.range_eq_empty, Real.sSup_empty]; exact hε,
        isBaseHolderFiberMap_iff.mpr ⟨one_pos, hβ0, hβ1, fun i ↦ Fin.elim0 i⟩⟩⟩
  · have hrad : ∀ a : X, ∃ r > 0,
        Metric.closedBall a r ⊆ (trivializationAt F E a).baseSet := fun a ↦ by
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (trivializationAt F E a).open_baseSet a
        (mem_baseSet_trivializationAt F E a)
      exact ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hb⟩
    choose r_base hr_base hcb_sub using hrad
    obtain ⟨s, hs_cover⟩ := isCompact_univ.elim_finite_subcover
      (fun a : X ↦ Metric.ball a (r_base a)) (fun _ ↦ Metric.isOpen_ball)
      (fun a _ ↦ Set.mem_iUnion.mpr ⟨a, Metric.mem_ball_self (hr_base a)⟩)
    have hs_ne : s.Nonempty := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨x₀⟩ := hX; exact False.elim (by simpa using hs_cover (Set.mem_univ x₀))
      · exact hne
    let κ : Type := Fin s.card
    let _ : Nonempty κ := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hs_ne)
    let c : κ → X := fun k ↦ (s.equivFin.symm k : X)
    let e_atlas : κ → Trivialization F (π F E) := fun k ↦ trivializationAt F E (c k)
    let W : κ → Set X := fun k ↦ Metric.ball (c k) (r_base (c k))
    let K : κ → Set X := fun k ↦ Metric.closedBall (c k) (r_base (c k))
    have hW_open : ∀ k, IsOpen (W k) := fun _ ↦ Metric.isOpen_ball
    have hWK : ∀ k, W k ⊆ K k := fun _ ↦ Metric.ball_subset_closedBall
    have hK_comp : ∀ k, IsCompact (K k) := fun _ ↦ Metric.isClosed_closedBall.isCompact
    have hK_sub : ∀ k, K k ⊆ (e_atlas k).baseSet := fun k ↦ hcb_sub (c k)
    have hW_cover : (⋃ k : κ, W k) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx := hs_cover (Set.mem_univ x); simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨a, has, hxa⟩ := hx
      exact ⟨s.equivFin ⟨a, has⟩, by simpa only [W, c, Equiv.symm_apply_apply] using hxa⟩
    let e : κ → Trivialization F (π F E) := fun k ↦ (e_atlas k).restrOpen (W k) (hW_open k)
    let he_lin : ∀ k, (e k).IsLinear ℝ :=
      fun k ↦ Trivialization.isLinear_restrOpen (e_atlas k) (hW_open k)
    have he_base : ∀ k, (e k).baseSet = W k :=
      fun k ↦ restrOpen_baseSet_of_subset (e_atlas k) (hW_open k) ((hWK k).trans (hK_sub k))
    obtain ⟨η, hη_c1, hη_nonneg, hη_supp_W, hη_sum⟩ :=
      exists_contMDiff_one_partitionOfUnity (I := I) hW_open hW_cover
    have hη_supp : ∀ k, tsupport (η k) ⊆ (e k).baseSet := fun k ↦ (he_base k).symm ▸ hη_supp_W k
    obtain ⟨M_A, hHolderA⟩ := exists_isBaseHolderAuto_bundleZeroSectionDeriv
      Φ f hf_cov hf_zero e_atlas hW_open hWK hK_comp hK_sub hβ0 hβ1
    obtain ⟨R_unif, hR_unif, δ_leb, hδ_leb, M_loc, hM_loc, _, _, hφ_fib, hφ_mix⟩ :=
      exists_uniform_cover_coord_bounds Φ f hf_cov hf_zero e_atlas hK_comp hK_sub
    obtain ⟨c₁, c₂, hc₁, hc₂, htriv_bd⟩ := exists_bundleTrivCover_norm_bounds
      isContinuousBundleNorm_riemannian e_atlas K (fun k ↦ ⟨hK_comp k, hK_sub k⟩)
    obtain ⟨C_b, hCb_pos, hCb_fd, hCb_lip⟩ := exists_unitFiberBump_fderiv_bound (F := F)
    obtain ⟨d_sep, hd_sep, hsep⟩ := exists_tsupport_separation hW_open hη_supp_W
    choose L_η_k hL_η_k hη_lip_k using fun k : κ ↦
      exists_lipschitzOn_compact_of_contMDiffOn_one (I := I) isOpen_univ isCompact_univ
        Subset.rfl ((hη_c1 k).contMDiffOn)
    let L_η : ℝ := Finset.univ.sup' Finset.univ_nonempty L_η_k
    have hL_η : 0 < L_η := by
      obtain ⟨k₀⟩ := ‹Nonempty κ›
      exact (hL_η_k k₀).trans_le (Finset.le_sup' L_η_k (Finset.mem_univ k₀))
    have hη_lip : ∀ k (x x' : X), |η k x - η k x'| ≤ L_η * dist x x' := fun k x x' ↦ by
      simpa only [Real.norm_eq_abs] using
        (hη_lip_k k x (Set.mem_univ x) x' (Set.mem_univ x')).trans
          (mul_le_mul_of_nonneg_right (Finset.le_sup' L_η_k (Finset.mem_univ k)) dist_nonneg)
    choose L_tr_p hL_tr_p htr_lip_p using fun p : κ × κ ↦
      exists_lipschitzOn_compact_of_contMDiffOn_one (I := I)
        ((e_atlas p.1).open_baseSet.inter (e_atlas p.2).open_baseSet)
        ((hK_comp p.1).inter_right (hK_comp p.2).isClosed)
        (Set.inter_subset_inter (hK_sub p.1) (hK_sub p.2))
        ((contMDiffOn_coordChangeL (e_atlas p.1) (e_atlas p.2)).of_le one_le_two)
    let L_trans : ℝ := Finset.univ.sup' Finset.univ_nonempty L_tr_p
    have hL_trans : 0 < L_trans := by
      obtain ⟨p₀, hp₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (κ × κ)).Nonempty)
      exact (hL_tr_p p₀).trans_le (Finset.le_sup' L_tr_p hp₀)
    have htrans_lip : ∀ i k : κ, ∀ x ∈ K i ∩ K k, ∀ x' ∈ K i ∩ K k,
        ‖(Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) x : F →L[ℝ] F) -
          (Trivialization.coordChangeL ℝ (e_atlas i) (e_atlas k) x' : F →L[ℝ] F)‖ ≤
            L_trans * dist x x' := fun i k x hx x' hx' ↦
      (htr_lip_p (i, k) x hx x' hx').trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' L_tr_p (Finset.mem_univ (i, k))) dist_nonneg)
    rcases cutoffPerturbation_isBaseHolderFiberMap Φ f hf_cov hf_zero e_atlas hW_open hWK hK_sub
        hη_nonneg hη_supp_W hη_sum hc₁ hc₂ hCb_pos hR_unif hδ_leb hd_sep hM_loc hL_η hL_trans
        hβ0 hβ1 htriv_bd hCb_lip hsep hη_lip htrans_lip
        (fun i j x hxS w hw ↦ (hφ_fib i j x hxS w hw).2) hφ_mix with
      ⟨hMφ_pos, hBaseHolder_of_r⟩
    let C_cut : ℝ := 2 * c₂ / c₁; let d₀ : ℝ := min (min δ_leb d_sep) 1
    let M_φtilde : ℝ := max
      (((Fintype.card κ : ℝ) * (L_η + C_b * L_trans * C_cut) * (M_loc * R_unif)) + M_loc + 1)
      (2 * M_loc * R_unif / d₀ ^ β + 1)
    refine ⟨κ, inferInstance, e, he_lin, η, ℓf, Lf, M_A, M_φtilde,
      isLinearTrivCover_iff.mpr ⟨he_lin, by simp_rw [he_base]; exact hW_cover⟩,
      fun k ↦ ⟨c k, W k, hW_open k, (hWK k).trans (hK_sub k), rfl⟩,
      hη_c1, hη_nonneg, hη_supp, hη_sum, hbiLip, hHolderA, hMφ_pos,
      fun {τ δ} hδ0 hδ {ε_B} hε ↦ ?_⟩
    rcases isUniformlyEquivBundleNorms_iff.mp
      (isContinuousBundleNorm_riemannian.isUniformlyEquivBundleNorms hnrm) with
        ⟨r₁, r₂, hr₁, hr₂, hequiv⟩
    rcases hasTwoSidedBundleBounds_iff.mp hbounds with ⟨hℓ, _, _⟩
    let C_φ : ℝ := c₂ * M_loc / c₁ ^ 2
    let K_lip : ℝ := (2 * c₂ + 4 * C_b * c₂ ^ 2 / c₁) * C_φ
    let K_sup : ℝ := 4 * c₂ ^ 2 * C_φ
    have hKlip_pos : 0 < K_lip := by positivity
    have hKsup_pos : 0 < K_sup := by positivity
    let r : ℝ := min (min (min 1 (R_unif / (C_cut + 1)))
        (min (c₁ * R_unif / (2 * c₂ + 1)) (r₁ * δ / (r₂ * K_lip))))
      (min (r₁ * ℓ / (2 * r₂ * K_lip)) (ε_B / (2 * r₂ * K_sup)))
    have hr_pos : 0 < r := lt_min
      (lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) (by positivity))
    have hr_le1 : r ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hr_le_cut : C_cut * r ≤ R_unif := by
      have hpos : 0 < C_cut + 1 := by positivity
      exact (show C_cut * r ≤ (C_cut + 1) * r by nlinarith).trans
        ((mul_le_mul_of_nonneg_left (((min_le_left _ _).trans (min_le_left _ _)).trans
          (min_le_right _ _)) hpos.le).trans_eq (mul_div_cancel₀ R_unif hpos.ne'))
    have hr_rad : 2 * c₂ * r < c₁ * R_unif := by
      have hpos : 0 < 2 * c₂ + 1 := by positivity
      exact (show 2 * c₂ * r < (2 * c₂ + 1) * r by nlinarith).trans_le
        ((mul_le_mul_of_nonneg_left (((min_le_left _ _).trans (min_le_right _ _)).trans
          (min_le_left _ _)) hpos.le).trans_eq (mul_div_cancel₀ _ hpos.ne'))
    have hr_δ : (r₂ * K_lip / r₁) * r ≤ δ :=
      (mul_le_mul_of_nonneg_left (((min_le_left _ _).trans (min_le_right _ _)).trans
        (min_le_right _ _)) (by positivity)).trans_eq (by field_simp)
    have hr_homeo : (r₂ / (r₁ * ℓ)) * (K_lip * r) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (min_le_left _ _)) hKlip_pos.le) (by positivity)).trans_eq
        (by field_simp)
    have hr_sup : r₂ * (K_sup * r ^ 2) ≤ ε_B / 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith [hr_pos, hr_le1] :
        r ^ 2 ≤ r) hKsup_pos.le) hr₂.le).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hKsup_pos.le)
        hr₂.le).trans_eq (by field_simp))
    rcases cutoffPerturbation_fiber_lip_and_sup Φ f hf_cov hf_zero e_atlas hW_open hWK hK_sub
      hW_cover hη_nonneg hη_supp_W hη_sum hc₁ hc₂ hCb_pos hM_loc htriv_bd
      (fun {r'} hr' w ↦ norm_fderiv_scaled_unitFiberBump_le hCb_fd hr' w) hφ_fib
      hr_pos hr_rad with ⟨hψ_lip, hψ_sup⟩
    let φtilde := cutoffPerturbation e η Φ f hf_cov hf_zero r
    refine ⟨r, c₁ * r, hr_pos, mul_pos hc₁ hr_pos,
      cutoffPerturbation_zero e η Φ f hf_cov hf_zero r, fun x v hv ↦ ?_,
      isAdmissiblePerturbation_iff.mpr ⟨hδ0.le, hδ, isContinuousBundleMap_cutoffPerturbation e
          (fun k ↦ (hη_c1 k).continuous) hη_supp Φ f hf_cov hf_zero r,
        fun x v₁ v₂ ↦ ?_, fun x ↦ exists_fiberHomeomorph_of_lipschitz (F := F) hr₁ hr₂
          (fun y u ↦ by simpa only [riemannianBundleNorm_apply] using hequiv y u)
          hbounds (by positivity) hr_homeo x (hψ_lip x),
        ⟨ε_B / 2, fun x v ↦ ?_⟩⟩, ?_, hBaseHolder_of_r hr_pos hr_le_cut⟩
    · have hξ1 : bundleSmoothCutoff e η r x v = 1 := bundleSmoothCutoff_eq_one e hη_sum hr_pos
        fun k hxk ↦ by
          have hxWk := hη_supp_W k hxk; have hxKk := hWK k hxWk
          rw [continuousLinearMapAt_restrOpen_eq (e_atlas k) (hW_open k) hxWk (hK_sub k hxKk)]
          have h1 := (htriv_bd k x hxKk ((e_atlas k).continuousLinearMapAt ℝ x v)).1
          rw [(e_atlas k).symmL_continuousLinearMapAt (R := ℝ) (hK_sub k hxKk),
            riemannianBundleNorm_apply] at h1
          exact le_of_mul_le_mul_left (h1.trans hv.le) hc₁
      exact ⟨hξ1, cutoffGlobalExtension_eq_bundleFiberMap e Φ f hf_cov hf_zero hξ1⟩
    · have h1 := (hequiv (f x) (φtilde x v₁ - φtilde x v₂)).2
      have h2 := (hequiv x (v₁ - v₂)).1
      rw [riemannianBundleNorm_apply] at h1 h2
      calc nrm (f x) (φtilde x v₁ - φtilde x v₂)
          ≤ r₂ * ((K_lip * r) * ‖v₁ - v₂‖) :=
            h1.trans (mul_le_mul_of_nonneg_left (hψ_lip x v₁ v₂) hr₂.le)
        _ = ((r₂ * K_lip / r₁) * r) * (r₁ * ‖v₁ - v₂‖) := by field_simp
        _ ≤ δ * nrm x (v₁ - v₂) := mul_le_mul hr_δ h2 (by positivity) hδ0.le
    · have h1 := (hequiv (f x) (φtilde x v)).2; rw [riemannianBundleNorm_apply] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left (hψ_sup x v) hr₂.le)).trans hr_sup
    · obtain ⟨x₀⟩ := hX
      have hsup_le : bundlePerturbationBound F E f.toHomeomorph nrm φtilde ≤ ε_B / 2 := by
        change bundlePerturbationBound F E (⇑f) nrm φtilde ≤ ε_B / 2
        rw [bundlePerturbationBound_def]
        refine csSup_le ⟨_, ⟨⟨x₀, 0⟩, rfl⟩⟩ ?_; rintro _ ⟨p, rfl⟩
        have h1 := (hequiv (f p.proj) (φtilde p.proj p.2)).2; rw [riemannianBundleNorm_apply] at h1
        exact (h1.trans (mul_le_mul_of_nonneg_left (hψ_sup p.proj p.2) hr₂.le)).trans hr_sup
      exact hsup_le.trans_lt (half_lt_self hε)

end MasterExtension

end SmoothCutoffExtension

end Papers.arxiv_2607_26603
