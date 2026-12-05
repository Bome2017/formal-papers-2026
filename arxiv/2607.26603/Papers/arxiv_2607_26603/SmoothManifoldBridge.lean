module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
public import Papers.arxiv_2607_26603.AdaptedNorm

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Smooth Manifold and Vector Bundle Differential/Cutoff Bridge (`arXiv:2607.26603`, Section 4)

This module provides the manifold, Riemannian-metric, and vector-bundle calculus ingredients
required for Section 4 (Proof of Theorem 3) of `arXiv:2607.26603` under the minimal regularity
hypotheses of Theorem 3 (`X` a compact `C^1` boundaryless Riemannian manifold, `f : X → X` a `C^1`
diffeomorphism, `E → X` a `C^2` finite-rank Riemannian vector bundle, and `Φ : E → E` a `C^2`
diffeomorphism covering `f` and preserving the zero section):

1. **Finite `C^1` partition of unity on compact `[IsManifold I 1 X]`**
   (`contMDiff_one_smoothBumpFunction`, `exists_contMDiff_one_partitionOfUnity`): constructs a
   finite `C^1` partition of unity subordinate to any finite open cover of `X` from normalized
   sums of `SmoothBumpFunction`s without requiring `[IsManifold I ∞ X]`.
2. **Riemannian bi-Lipschitz base diffeomorphisms and local chart Lipschitz bounds**
   (`exists_ball_extChartAt_lipschitz`, `exists_lipschitz_of_contMDiff_one`,
   `Diffeomorph.exists_isBiLipschitzHomeomorph`): establishes local chart Lipschitz estimates with
   convex chart-ball images and global bi-Lipschitz bounds for any `C^1` diffeomorphism of `X`.
3. **Zero-section vertical derivative `bundleZeroSectionDeriv`**
   (`bundleFiberMap`, `bundleZeroSectionDeriv`, `hasFDerivAt_bundleFiberMap_zero`,
   `fderiv_triv_comp_symm_zero`, `zeroSectionTangentEquiv_mfderiv_zeroSection_inr`,
   `isContinuousBundleMap_bundleZeroSectionDeriv`): extracts the continuous linear bundle
   automorphism `A_x = D(Φ_x)(0_x) : E_x ≃L[ℝ] E_{f(x)}` along the zero section, identifies it
   both with fiberwise Fréchet derivatives and with the intrinsic vertical tangent map via
   `TauCeti.Bundle.zeroSectionTangentEquiv`, and proves continuity on `TotalSpace F E`.
4. **Joint `C^1` regularity of the fiberwise partial derivative in local charts**
   (`localBundleCoord`, `contDiffAt_two_localBundleCoord`,
   `exists_localBundleCoord_fderiv_contDiffOn_and_mixed_bound`): proves joint `C^1` regularity of
   `(u, w) ↦ fderiv ℝ (localBundleCoord I x₀ e₁ e₂ Φ u) w` on a product of open balls around
   `(extChartAt I x₀ x₀, 0)` (requiring only `[IsManifold I 1 X]` and
   `[ContMDiffVectorBundle 2 F E I]`) and deduces the base, fiber, and mixed mean-value bounds
   used in the unnumbered Section 4 derivative estimates (lines 930–960) of `arXiv:2607.26603`.

All declarations live in `namespace Papers.arxiv_2607_26603`.

## Main declarations

- `contMDiff_one_smoothBumpFunction`, `exists_contMDiff_one_partitionOfUnity`
- `exists_ball_extChartAt_lipschitz`, `exists_lipschitz_of_contMDiff_one`,
  `Diffeomorph.exists_isBiLipschitzHomeomorph`
- `bundleFiberMap`, `contDiff_two_bundleFiberMap`, `bundleZeroSectionDeriv`,
  `hasFDerivAt_bundleFiberMap_zero`, `fderiv_bundleFiberMap_zero`,
  `hasFDerivAt_triv_comp_symm_zero`, `fderiv_triv_comp_symm_zero`,
  `zeroSectionTangentEquiv_mfderiv_zeroSection_inr`,
  `isContinuousBundleMap_bundleZeroSectionDeriv`
- `localBundleCoord`, `localBundleCoord_extChartAt_eq`,
  `fderiv_localBundleCoord_extChartAt_zero`, `contDiffAt_two_localBundleCoord`,
  `exists_localBundleCoord_fderiv_contDiffOn_and_mixed_bound`

## Source correspondence

- Theorem 3 (`arXiv:2607.26603`, lines 284–286) and Section 4 (lines 890–960): finite `C^1`
  partition of unity `(η_i)` in Eq. `(4.24)`, bi-Lipschitz base diffeomorphism `f`, chart Lipschitz
  constant `L_φ`, vertical derivative `A_x = DF_x(O_x)` at the zero section, and local mixed
  derivative bounds for `A` and `φ = F - A`.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Papers.arxiv_2607_26603

/-! ### 1. Finite `C^1` Partition of Unity on Compact `C^1` Manifolds -/

section PartitionOfUnity

variable {EB H X ι : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H}
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I 1 X]

/-- Every `SmoothBumpFunction I c` on a `C^1` manifold `[IsManifold I 1 X]` is `C^1` on `X`. -/
theorem contMDiff_one_smoothBumpFunction {c : X} (b : SmoothBumpFunction I c) :
    ContMDiff I 𝓘(ℝ, ℝ) 1 b := by
  refine contMDiff_of_tsupport fun x hx ↦ ?_
  have hx_src : x ∈ (chartAt H c).source := b.tsupport_subset_chartAt_source hx
  refine ContMDiffAt.congr_of_eventuallyEq ?_ <|
    b.eqOn_source.eventuallyEq_of_mem ((chartAt H c).open_source.mem_nhds hx_src)
  exact (b.contDiffAt (n := 1)).contMDiffAt.comp x (contMDiffAt_extChartAt' hx_src)

omit [FiniteDimensional ℝ EB] [T2Space X] [IsManifold I 1 X] in
private lemma contMDiff_finset_sum {α : Type*} (s : Finset α) {g : α → X → ℝ}
    (hg : ∀ a ∈ s, ContMDiff I 𝓘(ℝ, ℝ) 1 (g a)) :
    ContMDiff I 𝓘(ℝ, ℝ) 1 (fun x ↦ ∑ a ∈ s, g a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun _ : X ↦ (0 : ℝ)))
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ b ∈ insert a s, g b x) =
        fun x ↦ g a x + ∑ b ∈ s, g b x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

omit [FiniteDimensional ℝ EB] [T2Space X] [IsManifold I 1 X] in
private lemma contMDiff_div_of_ne_zero {g₁ g₂ : X → ℝ}
    (hg₁ : ContMDiff I 𝓘(ℝ, ℝ) 1 g₁) (hg₂ : ContMDiff I 𝓘(ℝ, ℝ) 1 g₂)
    (hne : ∀ x, g₂ x ≠ 0) :
    ContMDiff I 𝓘(ℝ, ℝ) 1 (fun x ↦ g₁ x / g₂ x) := by
  intro x
  have hdiv : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.1 / p.2) (g₁ x, g₂ x) :=
    contDiffAt_fst.div contDiffAt_snd (hne x)
  exact hdiv.contMDiffAt.comp x ((hg₁ x).prodMk_space (hg₂ x))

/-- Finite `C^1` partition of unity subordinate to a finite open cover `U : ι → Set X` of a
compact Hausdorff `C^1` manifold `X`. -/
theorem exists_contMDiff_one_partitionOfUnity [CompactSpace X] [Fintype ι]
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cover : ⋃ i, U i = Set.univ) :
    ∃ η : ι → X → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) 1 (η i)) ∧
      (∀ i x, 0 ≤ η i x) ∧
      (∀ i, tsupport (η i) ⊆ U i) ∧
      (∀ x, ∑ i, η i x = 1) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ _ ↦ 0, fun _ x ↦ IsEmpty.elim hX x, fun _ x ↦ IsEmpty.elim hX x,
      fun _ x _ ↦ IsEmpty.elim hX x, fun x ↦ IsEmpty.elim hX x⟩
  · have hmem : ∀ c : X, ∃ i : ι, c ∈ U i := fun c ↦ by
      have hc : c ∈ ⋃ i, U i := hU_cover.symm ▸ Set.mem_univ c
      exact Set.mem_iUnion.mp hc
    choose idx hidx using hmem
    have hbump : ∀ c : X, ∃ b : SmoothBumpFunction I c, tsupport b ⊆ U (idx c) := fun c ↦ by
      have hnhds : U (idx c) ∈ 𝓝 c := (hU_open (idx c)).mem_nhds (hidx c)
      obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.mp hnhds
      exact ⟨b, hb⟩
    choose b hb_supp using hbump
    obtain ⟨s, hs_cover⟩ := isCompact_univ.elim_finite_subcover
      (fun c : X ↦ Function.support (b c))
      (fun c ↦ (b c).isOpen_support)
      (fun c _ ↦ Set.mem_iUnion.mpr ⟨c, (b c).c_mem_support⟩)
    let S : X → ℝ := fun x ↦ ∑ c ∈ s, b c x
    have hS_pos : ∀ x : X, 0 < S x := fun x ↦ by
      have hx := hs_cover (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨c₀, hc₀s, hc₀_supp⟩ := hx
      have hpos : 0 < b c₀ x :=
        lt_of_le_of_ne (b c₀).nonneg (Ne.symm (Function.mem_support.mp hc₀_supp))
      exact hpos.trans_le (Finset.single_le_sum (fun c _ ↦ (b c).nonneg) hc₀s)
    have hS_smooth : ContMDiff I 𝓘(ℝ, ℝ) 1 S :=
      contMDiff_finset_sum s fun c _ ↦ contMDiff_one_smoothBumpFunction (b c)
    let η : ι → X → ℝ := fun i x ↦ (∑ c ∈ s with idx c = i, b c x) / S x
    refine ⟨η, ?_, ?_, ?_, ?_⟩
    · intro i
      refine contMDiff_div_of_ne_zero ?_ hS_smooth fun x ↦ (hS_pos x).ne'
      exact contMDiff_finset_sum _ fun c _ ↦ contMDiff_one_smoothBumpFunction (b c)
    · intro i x
      exact div_nonneg (Finset.sum_nonneg fun c _ ↦ (b c).nonneg) (hS_pos x).le
    · intro i
      let K : Set X := ⋃ c ∈ s.filter (fun c ↦ idx c = i), tsupport (b c)
      have hK_closed : IsClosed K :=
        (s.filter fun c ↦ idx c = i).finite_toSet.isClosed_biUnion fun c _ ↦
          isClosed_tsupport (b c)
      have hsupp_sub : Function.support (η i) ⊆ K := by
        intro x hx
        rw [Function.mem_support] at hx
        have hnum_ne : (∑ c ∈ s with idx c = i, b c x) ≠ 0 := by
          intro h0
          exact hx (by simp [η, h0])
        obtain ⟨c, hc_mem, hbc_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnum_ne
        exact Set.mem_biUnion hc_mem (subset_tsupport (b c) (Function.mem_support.mpr hbc_ne))
      have hK_sub : K ⊆ U i := by
        intro x hx
        simp only [K, Set.mem_iUnion, Finset.mem_filter] at hx
        obtain ⟨c, ⟨_, rfl⟩, hxc⟩ := hx
        exact hb_supp c hxc
      exact (closure_minimal hsupp_sub hK_closed).trans hK_sub
    · intro x
      dsimp only [η]
      rw [← Finset.sum_div,
        Finset.sum_fiberwise_of_maps_to (fun c _ ↦ Finset.mem_univ (idx c))]
      exact div_self (hS_pos x).ne'

end PartitionOfUnity

/-! ### 2. Riemannian Bi-Lipschitz Diffeomorphisms and Local Chart Lipschitz Bounds -/

section RiemannianLipschitz

variable {EB H X : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H} [I.Boundaryless]
  [MetricSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle EB (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- Local chart Lipschitz and convex chart-ball neighborhood bound around any `x₀ : X`:
given `W ∈ 𝓝 x₀`, there exist `r > 0`, `ρ > 0`, and `L_c > 0` such that `Metric.ball x₀ r` lies in
`U_chart := (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ` inside
`W ∩ (chartAt H x₀).source`, `extChartAt I x₀ '' U_chart = Metric.ball (extChartAt I x₀ x₀) ρ` is
convex, and `extChartAt I x₀` is `L_c`-Lipschitz with respect to the Riemannian distance on
`U_chart` (and hence on `Metric.ball x₀ r`). -/
theorem exists_ball_extChartAt_lipschitz (x₀ : X) {W : Set X} (hW : W ∈ 𝓝 x₀) :
    ∃ r > 0, ∃ ρ > 0, ∃ L_c > 0,
      Metric.ball x₀ r ⊆ W ∩ (chartAt H x₀).source ∧
      Metric.ball x₀ r ⊆ (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ ∧
      (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ ⊆
        W ∩ (chartAt H x₀).source ∧
      Metric.ball (extChartAt I x₀ x₀) ρ ⊆ (extChartAt I x₀).target ∧
      Convex ℝ (extChartAt I x₀ ''
        ((extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ)) ∧
      (∀ x ∈ (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ,
        ∀ x' ∈ (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ,
          ‖extChartAt I x₀ x - extChartAt I x₀ x'‖ ≤ L_c * dist x x') ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ x' ∈ Metric.ball x₀ r,
        ‖extChartAt I x₀ x - extChartAt I x₀ x'‖ ≤ L_c * dist x x') := by
  let T := trivializationAt EB (fun x : X ↦ TangentSpace I x) x₀
  have hdistort : {y : X | y ∈ (chartAt H x₀).source ∧
      ‖T.symmL ℝ x₀ ∘L T.continuousLinearMapAt ℝ y‖ < 2} ∈ 𝓝 x₀ :=
    Filter.inter_mem (chart_source_mem_nhds H x₀)
      (eventually_norm_symmL_trivializationAt_self_comp_lt EB
        (fun x : X ↦ TangentSpace I x) x₀ one_lt_two)
  obtain ⟨R₀, hR₀, hball_R₀⟩ := Metric.mem_nhds_iff.mp hdistort
  have hR₀4 : 0 < R₀ / 4 := by linarith
  have hsub_nhds : W ∩ Metric.ball x₀ (R₀ / 4) ∩ (chartAt H x₀).source ∈ 𝓝 x₀ :=
    Filter.inter_mem (Filter.inter_mem hW (Metric.ball_mem_nhds x₀ hR₀4))
      (chart_source_mem_nhds H x₀)
  have hu₀_nhds :
      (extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (W ∩ Metric.ball x₀ (R₀ / 4) ∩ (chartAt H x₀).source) ∈
        𝓝 (extChartAt I x₀ x₀) := by
    refine Filter.inter_mem (extChartAt_target_mem_nhds x₀) ?_
    refine (continuousAt_extChartAt_symm x₀).preimage_mem_nhds ?_
    simpa only [extChartAt_to_inv] using hsub_nhds
  obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.mem_nhds_iff.mp hu₀_nhds
  have hρ_tgt : Metric.ball (extChartAt I x₀ x₀) ρ ⊆ (extChartAt I x₀).target :=
    fun u hu ↦ (hball_ρ hu).1
  have hU_sub_all : (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ ⊆
      W ∩ Metric.ball x₀ (R₀ / 4) ∩ (chartAt H x₀).source := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hball_ρ hu).2
  have hU_sub : (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ ⊆
      W ∩ (chartAt H x₀).source :=
    fun y hy ↦ ⟨(hU_sub_all hy).1.1, (hU_sub_all hy).2⟩
  have hU_nhds : (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ ∈ 𝓝 x₀ := by
    have hpre : (chartAt H x₀).source ∩
        extChartAt I x₀ ⁻¹' Metric.ball (extChartAt I x₀ x₀) ρ ∈ 𝓝 x₀ :=
      Filter.inter_mem (chart_source_mem_nhds H x₀)
        ((continuousAt_extChartAt x₀).preimage_mem_nhds
          (Metric.ball_mem_nhds (extChartAt I x₀ x₀) hρ))
    refine Filter.mem_of_superset hpre ?_
    rintro y ⟨hy_src, hy_ball⟩
    exact ⟨extChartAt I x₀ y, hy_ball, (extChartAt I x₀).left_inv (by simpa using hy_src)⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have himg_eq : extChartAt I x₀ ''
      ((extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ) =
      Metric.ball (extChartAt I x₀ x₀) ρ := by
    ext u
    constructor
    · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
      rwa [(extChartAt I x₀).right_inv (hρ_tgt hv)]
    · intro hu
      exact ⟨(extChartAt I x₀).symm u, ⟨u, hu, rfl⟩, (extChartAt I x₀).right_inv (hρ_tgt hu)⟩
  let ℓ : TangentSpace I x₀ →L[ℝ] EB := T.continuousLinearMapAt ℝ x₀
  let L_c : ℝ := 2 * ‖ℓ‖ + 1
  have hLc_pos : 0 < L_c := by positivity
  have hlip : ∀ x ∈ (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ,
      ∀ x' ∈ (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ,
        ‖extChartAt I x₀ x - extChartAt I x₀ x'‖ ≤ L_c * dist x x' := by
    intro x hx x' hx'
    have hx_ball : dist x x₀ < R₀ / 4 := (hU_sub_all hx).1.2
    have hx'_ball : dist x' x₀ < R₀ / 4 := (hU_sub_all hx').1.2
    have hxx' : dist x x' < R₀ / 2 := by
      calc dist x x' ≤ dist x x₀ + dist x₀ x' := dist_triangle x x₀ x'
        _ = dist x x₀ + dist x' x₀ := by rw [dist_comm x₀ x']
        _ < R₀ / 4 + R₀ / 4 := add_lt_add hx_ball hx'_ball
        _ = R₀ / 2 := by ring
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ := min (ε / L_c) (R₀ / 4)
    have hη_pos : 0 < η := lt_min (div_pos hε hLc_pos) hR₀4
    have hη_le1 : η ≤ ε / L_c := min_le_left _ _
    have hη_le2 : η ≤ R₀ / 4 := min_le_right _ _
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
      TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := I)
        (show dist x x' < dist x x' + η by linarith)
    have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        γ s ∈ (chartAt H x₀).source ∧
          ‖T.symmL ℝ x₀ ∘L T.continuousLinearMapAt ℝ (γ s)‖ ≤ 2 := by
      intro s hs
      have hlen_s : Manifold.pathELength I γ 0 s ≤ Manifold.pathELength I γ 0 1 :=
        Manifold.pathELength_mono le_rfl hs.2
      have hlen_top : Manifold.pathELength I γ 0 s ≠ ⊤ :=
        (hlen_s.trans_lt (hlen.trans_le le_top)).ne
      have hd_xs : dist x (γ s) ≤ (Manifold.pathELength I γ 0 s).toReal :=
        TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength I
          (hγ.mono (Set.Icc_subset_Icc_right hs.2)) hγ0 rfl hs.1 hlen_top
      have htoReal : (Manifold.pathELength I γ 0 s).toReal ≤ dist x x' + η :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hlen_s.trans_lt hlen).le
      have hd_x₀s : dist (γ s) x₀ < R₀ := by
        calc dist (γ s) x₀ ≤ dist (γ s) x + dist x x₀ := dist_triangle _ _ _
          _ = dist x (γ s) + dist x x₀ := by rw [dist_comm (γ s) x]
          _ ≤ (dist x x' + η) + dist x x₀ := by linarith
          _ < (R₀ / 2 + R₀ / 4) + R₀ / 4 := by linarith
          _ = R₀ := by ring
      have hmem := hball_R₀ hd_x₀s
      exact ⟨hmem.1, hmem.2.le⟩
    have key := ℓ.enorm_apply_extChartAt_sub_le_mul_pathELength zero_le_one hγ hγ_mem
    rw [hγ0, hγ1] at key
    have hℓ_apply : ℓ (extChartAt I x₀ x' - extChartAt I x₀ x) =
        extChartAt I x₀ x' - extChartAt I x₀ x :=
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x₀ _
    rw [hℓ_apply, ← ofReal_norm, norm_sub_rev] at key
    have key' : ENNReal.ofReal ‖extChartAt I x₀ x - extChartAt I x₀ x'‖ ≤
        ENNReal.ofReal (L_c * (dist x x' + η)) := by
      calc ENNReal.ofReal ‖extChartAt I x₀ x - extChartAt I x₀ x'‖
          ≤ ENNReal.ofReal 2 * ‖ℓ‖ₑ * Manifold.pathELength I γ 0 1 := key
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ‖ℓ‖ * ENNReal.ofReal (dist x x' + η) := by
          rw [(ofReal_norm ℓ).symm]
          gcongr
        _ = ENNReal.ofReal (2 * ‖ℓ‖ * (dist x x' + η)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (L_c * (dist x x' + η)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hd_pos : 0 ≤ dist x x' + η := by positivity
          nlinarith
    have hreal : ‖extChartAt I x₀ x - extChartAt I x₀ x'‖ ≤ L_c * (dist x x' + η) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key'
    have hLc_η : L_c * η ≤ ε := by
      calc L_c * η ≤ L_c * (ε / L_c) := mul_le_mul_of_nonneg_left hη_le1 hLc_pos.le
        _ = ε := mul_div_cancel₀ ε hLc_pos.ne'
    linarith
  refine ⟨r, hr, ρ, hρ, L_c, hLc_pos, hr_sub.trans hU_sub, hr_sub, hU_sub, hρ_tgt, ?_,
    hlip, fun x hx x' hx' ↦ hlip x (hr_sub hx) x' (hr_sub hx')⟩
  rw [himg_eq]
  exact convex_ball (extChartAt I x₀ x₀) ρ

/-- Any `C^1` map `g : X → X` on a compact boundaryless `C^1` Riemannian manifold is globally
Lipschitz with a positive Lipschitz constant. -/
theorem exists_lipschitz_of_contMDiff_one [CompactSpace X] {g : X → X}
    (hg : ContMDiff I I 1 g) :
    ∃ L > 0, ∀ x y : X, dist (g x) (g y) ≤ L * dist x y := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_pos, fun x ↦ IsEmpty.elim hX x⟩
  · have hloc : ∀ x₀ : X, ∃ r > 0, ∃ K > 0,
        ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
          dist (g x) (g y) ≤ K * dist x y := by
      intro x₀
      let u₀ := extChartAt I x₀ x₀
      have hsymm_at : ContMDiffAt 𝓘(ℝ, EB) I 1 (extChartAt I x₀).symm u₀ :=
        (contMDiffWithinAt_extChartAt_symm_target_self x₀).contMDiffAt
          (extChartAt_target_mem_nhds x₀)
      have hcomp_at : ContMDiffAt 𝓘(ℝ, EB) I 1 (g ∘ (extChartAt I x₀).symm) u₀ := by
        have hu₀ : (extChartAt I x₀).symm u₀ = x₀ := extChartAt_to_inv x₀
        have hg_u₀ : ContMDiffAt I I 1 g ((extChartAt I x₀).symm u₀) := hu₀.symm ▸ hg x₀
        exact hg_u₀.comp u₀ hsymm_at
      obtain ⟨ρ₀, hρ₀, C₀, hC₀_lip⟩ :=
        TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hcomp_at
      have hW : (chartAt H x₀).source ∩ extChartAt I x₀ ⁻¹' Metric.ball u₀ ρ₀ ∈ 𝓝 x₀ :=
        Filter.inter_mem (chart_source_mem_nhds H x₀)
          ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds u₀ hρ₀))
      obtain ⟨r, hr, _, _, L_c, hLc_pos, hr_sub, -, -, -, -, -, hr_lip⟩ :=
        exists_ball_extChartAt_lipschitz (I := I) x₀ hW
      refine ⟨r, hr, ((C₀ : ℝ) + 1) * L_c, by positivity, fun x hx y hy ↦ ?_⟩
      have hx_W := (hr_sub hx).1
      have hy_W := (hr_sub hy).1
      have hx_src : x ∈ (extChartAt I x₀).source := by simpa using hx_W.1
      have hy_src : y ∈ (extChartAt I x₀).source := by simpa using hy_W.1
      have hgx : g x = (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x) := by
        rw [Function.comp_apply, (extChartAt I x₀).left_inv hx_src]
      have hgy : g y = (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) := by
        rw [Function.comp_apply, (extChartAt I x₀).left_inv hy_src]
      rw [hgx, hgy]
      have hx_ball : extChartAt I x₀ x ∈ Metric.ball u₀ ρ₀ := hx_W.2
      have hy_ball : extChartAt I x₀ y ∈ Metric.ball u₀ ρ₀ := hy_W.2
      have hd₁ : dist ((g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x))
          ((g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)) ≤
          (C₀ : ℝ) * dist (extChartAt I x₀ x) (extChartAt I x₀ y) :=
        hC₀_lip.dist_le_mul _ hx_ball _ hy_ball
      rw [dist_eq_norm] at hd₁
      have hd₂ := hr_lip x hx y hy
      calc dist ((g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x))
            ((g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))
          ≤ (C₀ : ℝ) * ‖extChartAt I x₀ x - extChartAt I x₀ y‖ := hd₁
        _ ≤ ((C₀ : ℝ) + 1) * ‖extChartAt I x₀ x - extChartAt I x₀ y‖ := by
          have := norm_nonneg (extChartAt I x₀ x - extChartAt I x₀ y)
          nlinarith
        _ ≤ ((C₀ : ℝ) + 1) * (L_c * dist x y) :=
          mul_le_mul_of_nonneg_left hd₂ (by positivity)
        _ = ((C₀ : ℝ) + 1) * L_c * dist x y := by ring
    choose r hr K hK_pos hK_lip using hloc
    obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover
      (fun z : X ↦ Metric.ball z (r z)) (fun _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩)
    have ht_ne : t.Nonempty := by
      rcases t.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨x₀⟩ := hX
        have hx₀ : x₀ ∈ (∅ : Set X) := by simpa using ht_cover (Set.mem_univ x₀)
        exact False.elim hx₀
      · exact hne
    have hcover_sub : (Set.univ : Set X) ⊆ ⋃ z : t, Metric.ball (z : X) (r z) := by
      intro x hx
      have hxm := ht_cover hx
      simp only [Set.mem_iUnion, exists_prop] at hxm
      obtain ⟨z, hzt, hxz⟩ := hxm
      exact Set.mem_iUnion.mpr ⟨⟨z, hzt⟩, hxz⟩
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (fun _ : t ↦ Metric.isOpen_ball) hcover_sub
    let K_max : ℝ := t.sup' ht_ne K
    have hK_max_pos : 0 < K_max := by
      obtain ⟨z₀, hz₀⟩ := ht_ne
      exact (hK_pos z₀).trans_le (Finset.le_sup' K hz₀)
    let D : ℝ := Metric.diam (Set.univ : Set X)
    let L : ℝ := max K_max (D / δ + 1)
    refine ⟨L, lt_of_lt_of_le hK_max_pos (le_max_left _ _), fun x y ↦ ?_⟩
    by_cases hxy : dist x y < δ
    · obtain ⟨⟨z, hzt⟩, hsub⟩ := hleb x (Set.mem_univ x)
      have hx_in : x ∈ Metric.ball z (r z) := hsub (Metric.mem_ball_self hδ)
      have hy_in : y ∈ Metric.ball z (r z) := by
        refine hsub ?_
        rwa [Metric.mem_ball, dist_comm]
      calc dist (g x) (g y) ≤ K z * dist x y := hK_lip z x hx_in y hy_in
        _ ≤ K_max * dist x y :=
          mul_le_mul_of_nonneg_right (Finset.le_sup' K hzt) dist_nonneg
        _ ≤ L * dist x y :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · push Not at hxy
      have hbd : dist (g x) (g y) ≤ D :=
        Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
      have hD_nonneg : 0 ≤ D := dist_nonneg.trans hbd
      have hDδ_nonneg : 0 ≤ D / δ + 1 := by positivity
      calc dist (g x) (g y) ≤ D := hbd
        _ = (D / δ) * δ := (div_mul_cancel₀ D hδ.ne').symm
        _ ≤ (D / δ + 1) * δ := by linarith
        _ ≤ (D / δ + 1) * dist x y := mul_le_mul_of_nonneg_left hxy hDδ_nonneg
        _ ≤ L * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- Any `C^1` diffeomorphism `f : X ≃ₘ^1⟮I, I⟯ X` of a compact boundaryless `C^1` Riemannian
manifold `X` is a bi-Lipschitz homeomorphism (`IsBiLipschitzHomeomorph f.toHomeomorph ℓf Lf`). -/
theorem Diffeomorph.exists_isBiLipschitzHomeomorph [CompactSpace X]
    (f : X ≃ₘ^1⟮I, I⟯ X) :
    ∃ ℓf Lf : ℝ, IsBiLipschitzHomeomorph f.toHomeomorph ℓf Lf := by
  obtain ⟨Lf, hLf, hLf_lip⟩ := exists_lipschitz_of_contMDiff_one (I := I) f.contMDiff
  obtain ⟨ℓf, hℓf, hℓf_lip⟩ := exists_lipschitz_of_contMDiff_one (I := I) f.symm.contMDiff
  exact ⟨ℓf, Lf, isBiLipschitzHomeomorph_iff.mpr ⟨hℓf, hLf, hLf_lip, hℓf_lip⟩⟩

end RiemannianLipschitz

/-! ### Trivialization and Local `C^2` Coordinate Helpers -/

section TrivializationHelpers

private lemma triv_snd_symm_eq {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {x : X} (hx : x ∈ e.baseSet) (w : F) :
    (e ⟨x, e.symm x w⟩).2 = w := by
  have h1 : (e ⟨x, e.symm x w⟩).2 = e.continuousLinearMapAt ℝ x (e.symm x w) := by
    rw [e.continuousLinearMapAt_apply ℝ, e.coe_linearMapAt_of_mem hx]
  rw [h1, ← e.symmL_apply (R := ℝ) hx, e.continuousLinearMapAt_symmL hx]

private lemma mk_symm_snd_eq {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {p : TotalSpace F E} {y : X} (hp : p.proj = y) (hy : y ∈ e.baseSet) :
    (⟨y, e.symm y (e p).2⟩ : TotalSpace F E) = p := by
  rcases p with ⟨x, v⟩
  dsimp only at hp
  subst hp
  congr 1
  rw [← e.symmL_apply (R := ℝ) hy]
  have h1 : (e ⟨x, v⟩).2 = e.continuousLinearMapAt ℝ x v := by
    rw [e.continuousLinearMapAt_apply ℝ, e.coe_linearMapAt_of_mem hy]
  rw [h1, e.symmL_continuousLinearMapAt hy]

private lemma contDiffAt_two_coord
    {EB H X F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace H] {I : ModelWithCorners ℝ EB H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle 2 F E I]
    {Φ : TotalSpace F E → TotalSpace F E}
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) 2 Φ)
    {x₀ y₀ : X} (hΦ_zero : Φ (zeroSection F E x₀) = zeroSection F E y₀)
    (e₁ e₂ : Trivialization F (π F E))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂] [e₁.IsLinear ℝ]
    (hx₀ : x₀ ∈ e₁.baseSet) (hy₀ : y₀ ∈ e₂.baseSet) :
    ContDiffAt ℝ 2
      (fun p : EB × F ↦ (e₂ (Φ ⟨(extChartAt I x₀).symm p.1,
        e₁.symm ((extChartAt I x₀).symm p.1) p.2⟩)).2)
      (extChartAt I x₀ x₀, 0) := by
  let u₀ : EB := extChartAt I x₀ x₀
  let p₀ : EB × F := (u₀, 0)
  have hsymm_at : ContMDiffAt 𝓘(ℝ, EB) I 2 (extChartAt I x₀).symm u₀ :=
    (contMDiffWithinAt_extChartAt_symm_target_self x₀).contMDiffAt
      (extChartAt_target_mem_nhds x₀)
  let Ψ : EB × F → TotalSpace F E :=
    fun p ↦ ⟨(extChartAt I x₀).symm p.1, e₁.symm ((extChartAt I x₀).symm p.1) p.2⟩
  have hΨ_p₀ : Ψ p₀ = zeroSection F E x₀ := by
    have hu : (extChartAt I x₀).symm u₀ = x₀ := extChartAt_to_inv x₀
    dsimp only [Ψ, p₀]
    rw [hu, ← e₁.symmL_apply (R := ℝ) hx₀, map_zero]
    rfl
  have hΨ_mem : Ψ p₀ ∈ e₁.source := by
    rw [hΨ_p₀, e₁.mem_source]
    exact hx₀
  have hbase_nhds :
      (fun p : EB × F ↦ (extChartAt I x₀).symm p.1) ⁻¹' e₁.baseSet ∈ 𝓝 p₀ := by
    have hc : ContinuousAt (fun p : EB × F ↦ (extChartAt I x₀).symm p.1) p₀ :=
      ContinuousAt.comp (g := (extChartAt I x₀).symm) hsymm_at.continuousAt
        continuous_fst.continuousAt
    refine hc.preimage_mem_nhds ?_
    simpa only [p₀, u₀, extChartAt_to_inv] using e₁.open_baseSet.mem_nhds hx₀
  have hΨ_at : ContMDiffAt 𝓘(ℝ, EB × F) (I.prod 𝓘(ℝ, F)) 2 Ψ p₀ := by
    refine (e₁.contMDiffAt_iff (f := Ψ) hΨ_mem).mpr ⟨?_, ?_⟩
    · have hfst : ContMDiffAt 𝓘(ℝ, EB × F) 𝓘(ℝ, EB) 2 Prod.fst p₀ :=
        (contDiffAt_fst : ContDiffAt ℝ 2 Prod.fst p₀).contMDiffAt
      exact ContMDiffAt.comp (f := Prod.fst) p₀ hsymm_at hfst
    · have hsnd : ContMDiffAt 𝓘(ℝ, EB × F) 𝓘(ℝ, F) 2 Prod.snd p₀ :=
        (contDiffAt_snd : ContDiffAt ℝ 2 Prod.snd p₀).contMDiffAt
      refine hsnd.congr_of_eventuallyEq ?_
      filter_upwards [hbase_nhds] with p hp
      exact triv_snd_symm_eq e₁ hp p.2
  have hΦΨ_mem : (Φ ∘ Ψ) p₀ ∈ e₂.source := by
    dsimp only [Function.comp_apply]
    rw [hΨ_p₀, hΦ_zero, e₂.mem_source]
    exact hy₀
  have hΦΨ_at : ContMDiffAt 𝓘(ℝ, EB × F) (I.prod 𝓘(ℝ, F)) 2 (Φ ∘ Ψ) p₀ :=
    hΦ.contMDiffAt.comp p₀ hΨ_at
  have hsnd_at : ContMDiffAt 𝓘(ℝ, EB × F) 𝓘(ℝ, F) 2 (fun p : EB × F ↦ (e₂ ((Φ ∘ Ψ) p)).2) p₀ :=
    ((e₂.contMDiffAt_iff (f := Φ ∘ Ψ) hΦΨ_mem).mp hΦΨ_at).2
  exact contMDiffAt_iff_contDiffAt.mp hsnd_at

end TrivializationHelpers

/-! ### 3. Zero-Section Vertical Derivative `bundleZeroSectionDeriv` -/

section ZeroSectionDeriv

/-- Fiberwise map `E x → E (g x)` induced by a total-space map
`Φ : TotalSpace F E → TotalSpace F E` covering `g : X → X` (`∀ p, (Φ p).proj = g p.proj`). -/
def bundleFiberMap {X F : Type*} {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (Φ : TotalSpace F E → TotalSpace F E) (g : X → X)
    (hg_cov : ∀ p : TotalSpace F E, (Φ p).proj = g p.proj)
    (x : X) (v : E x) : E (g x) :=
  bundleFiberTransport E (hg_cov ⟨x, v⟩) (Φ ⟨x, v⟩).2

lemma bundleFiberMap_def {X F : Type*} {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (Φ : TotalSpace F E → TotalSpace F E) (g : X → X)
    (hg_cov : ∀ p : TotalSpace F E, (Φ p).proj = g p.proj) (x : X) (v : E x) :
    bundleFiberMap Φ g hg_cov x v = bundleFiberTransport E (hg_cov ⟨x, v⟩) (Φ ⟨x, v⟩).2 := by
  rfl

@[simp]
lemma totalSpace_mk_bundleFiberMap {X F : Type*} {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (Φ : TotalSpace F E → TotalSpace F E) (g : X → X)
    (hg_cov : ∀ p : TotalSpace F E, (Φ p).proj = g p.proj) (x : X) (v : E x) :
    TotalSpace.mk' F (g x) (bundleFiberMap Φ g hg_cov x v) = Φ ⟨x, v⟩ :=
  totalSpace_mk_bundleFiberTransport E (hg_cov ⟨x, v⟩) (Φ ⟨x, v⟩).2

lemma bundleFiberMap_zero {X F : Type*} {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (Φ : TotalSpace F E → TotalSpace F E) (g : X → X)
    (hg_cov : ∀ p : TotalSpace F E, (Φ p).proj = g p.proj)
    (hg_zero : ∀ x : X, Φ (zeroSection F E x) = zeroSection F E (g x)) (x : X) :
    bundleFiberMap Φ g hg_cov x 0 = 0 := by
  have hmk : (⟨g x, bundleFiberMap Φ g hg_cov x 0⟩ : TotalSpace F E) = ⟨g x, 0⟩ :=
    (totalSpace_mk_bundleFiberMap Φ g hg_cov x 0).trans (hg_zero x)
  exact TotalSpace.mk_inj.mp hmk

lemma isContinuousBundleMap_bundleFiberMap {X F : Type*} {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)]
    {Φ : TotalSpace F E → TotalSpace F E} (hΦ : Continuous Φ) (g : X → X)
    (hg_cov : ∀ p : TotalSpace F E, (Φ p).proj = g p.proj) :
    IsContinuousBundleMap F E g (bundleFiberMap Φ g hg_cov) := by
  rw [isContinuousBundleMap_iff]
  refine hΦ.congr fun p ↦ ?_
  exact (totalSpace_mk_bundleFiberMap Φ g hg_cov p.proj p.2).symm

@[simp]
lemma continuousLinearMapAt_bundleFiberMap {X F : Type*} {E : X → Type*}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (Φ : TotalSpace F E → TotalSpace F E) (g : X → X)
    (hg_cov : ∀ p : TotalSpace F E, (Φ p).proj = g p.proj)
    (e₂ : Trivialization F (π F E)) [e₂.IsLinear ℝ]
    {x : X} (hgx : g x ∈ e₂.baseSet) (v : E x) :
    e₂.continuousLinearMapAt ℝ (g x) (bundleFiberMap Φ g hg_cov x v) = (e₂ (Φ ⟨x, v⟩)).2 := by
  rw [e₂.continuousLinearMapAt_apply ℝ, e₂.coe_linearMapAt_of_mem hgx]
  dsimp only
  rw [show (⟨g x, bundleFiberMap Φ g hg_cov x v⟩ : TotalSpace F E) = Φ ⟨x, v⟩ from
    totalSpace_mk_bundleFiberMap Φ g hg_cov x v]

section DerivConstruction

variable {EB H X F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H}
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle 2 F E I]

private lemma contDiff_two_fiberCoord
    {Φ : TotalSpace F E → TotalSpace F E}
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) 2 Φ)
    {g : X → X} (hg_cov : ∀ p : TotalSpace F E, (Φ p).proj = g p.proj)
    (x : X) (e₁ e₂ : Trivialization F (π F E))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂] [e₁.IsLinear ℝ]
    (hx₁ : x ∈ e₁.baseSet) (hx₂ : g x ∈ e₂.baseSet) :
    ContDiff ℝ 2 (fun w : F ↦ (e₂ (Φ ⟨x, e₁.symm x w⟩)).2) := by
  have hsymm_smooth :
      ContMDiff 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) 2 (fun w : F ↦ (⟨x, e₁.symm x w⟩ : TotalSpace F E)) := by
    rw [e₁.contMDiff_iff fun _ ↦ e₁.mem_source.mpr hx₁]
    exact ⟨contMDiff_const, contMDiff_id.congr fun w ↦ triv_snd_symm_eq e₁ hx₁ w⟩
  have hcomp : ContMDiff 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) 2 (fun w : F ↦ Φ ⟨x, e₁.symm x w⟩) :=
    hΦ.comp hsymm_smooth
  have hmem₂ : ∀ w : F, Φ ⟨x, e₁.symm x w⟩ ∈ e₂.source := fun w ↦ by
    rw [e₂.mem_source, hg_cov ⟨x, e₁.symm x w⟩]
    exact hx₂
  exact ((e₂.contMDiff_iff hmem₂).mp hcomp).2.contDiff

omit [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ F E] [ContMDiffVectorBundle 2 F E I] in
private lemma symm_proj_eq
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (q : TotalSpace F E) :
    (Φ.symm q).proj = f.symm q.proj := by
  apply EquivLike.injective f
  rw [← hf_cov (Φ.symm q), Φ.apply_symm_apply, f.apply_symm_apply]

omit [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ F E] [ContMDiffVectorBundle 2 F E I] in
private lemma symm_zeroSection_eq
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    (y : X) :
    Φ.symm (zeroSection F E y) = zeroSection F E (f.symm y) := by
  apply EquivLike.injective Φ
  rw [Φ.apply_symm_apply, hf_zero (f.symm y), f.apply_symm_apply]

private noncomputable def fiberZeroDerivCLE
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (x : X) :
    F ≃L[ℝ] F := by
  let e₁ := trivializationAt F E x
  let e₂ := trivializationAt F E (f x)
  have hx₁ : x ∈ e₁.baseSet := mem_baseSet_trivializationAt F E x
  have hx₂ : f x ∈ e₂.baseSet := mem_baseSet_trivializationAt F E (f x)
  let ψ₁ : F → F := fun w ↦ (e₂ (Φ ⟨x, e₁.symm x w⟩)).2
  let ψ₂ : F → F := fun u ↦ (e₁ (Φ.symm ⟨f x, e₂.symm (f x) u⟩)).2
  have hψ₁_smooth : ContDiff ℝ 2 ψ₁ :=
    contDiff_two_fiberCoord Φ.contMDiff hf_cov x e₁ e₂ hx₁ hx₂
  have hψ₂_smooth : ContDiff ℝ 2 ψ₂ := by
    have hcov_inv := symm_proj_eq Φ f hf_cov
    have hx₁' : f.symm (f x) ∈ e₁.baseSet := by simpa only [f.symm_apply_apply] using hx₁
    exact contDiff_two_fiberCoord Φ.symm.contMDiff hcov_inv (f x) e₂ e₁ hx₂ hx₁'
  have hψ₁_0 : ψ₁ 0 = 0 := by
    dsimp only [ψ₁]
    rw [← e₁.symmL_apply (R := ℝ) hx₁, map_zero,
      show (⟨x, (0 : E x)⟩ : TotalSpace F E) = zeroSection F E x from rfl,
      hf_zero x, e₂.zeroSection ℝ hx₂]
  have hψ₂_0 : ψ₂ 0 = 0 := by
    dsimp only [ψ₂]
    rw [← e₂.symmL_apply (R := ℝ) hx₂, map_zero,
      show (⟨f x, (0 : E (f x))⟩ : TotalSpace F E) = zeroSection F E (f x) from rfl,
      symm_zeroSection_eq Φ f hf_zero (f x), f.symm_apply_apply, e₁.zeroSection ℝ hx₁]
  have hleft : ∀ w : F, ψ₂ (ψ₁ w) = w := fun w ↦ by
    dsimp only [ψ₁, ψ₂]
    have hsymm₂ : (⟨f x, e₂.symm (f x) (e₂ (Φ ⟨x, e₁.symm x w⟩)).2⟩ : TotalSpace F E) =
        Φ ⟨x, e₁.symm x w⟩ :=
      mk_symm_snd_eq e₂ (hf_cov ⟨x, e₁.symm x w⟩) hx₂
    rw [hsymm₂, Φ.symm_apply_apply, triv_snd_symm_eq e₁ hx₁]
  have hright : ∀ u : F, ψ₁ (ψ₂ u) = u := fun u ↦ by
    dsimp only [ψ₁, ψ₂]
    have hq_proj : (Φ.symm ⟨f x, e₂.symm (f x) u⟩).proj = x := by
      rw [symm_proj_eq Φ f hf_cov]
      exact f.symm_apply_apply x
    have hsymm₁ : (⟨x, e₁.symm x (e₁ (Φ.symm ⟨f x, e₂.symm (f x) u⟩)).2⟩ : TotalSpace F E) =
        Φ.symm ⟨f x, e₂.symm (f x) u⟩ :=
      mk_symm_snd_eq e₁ hq_proj hx₁
    rw [hsymm₁, Φ.apply_symm_apply, triv_snd_symm_eq e₂ hx₂]
  have hd₁ : HasFDerivAt ψ₁ (fderiv ℝ ψ₁ 0) 0 :=
    (hψ₁_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hd₂ : HasFDerivAt ψ₂ (fderiv ℝ ψ₂ 0) 0 :=
    (hψ₂_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp₁₂ : (fderiv ℝ ψ₂ 0).comp (fderiv ℝ ψ₁ 0) = ContinuousLinearMap.id ℝ F := by
    have hd₂' : HasFDerivAt ψ₂ (fderiv ℝ ψ₂ 0) (ψ₁ 0) := by rwa [hψ₁_0]
    have hc : HasFDerivAt (ψ₂ ∘ ψ₁) ((fderiv ℝ ψ₂ 0).comp (fderiv ℝ ψ₁ 0)) 0 :=
      hd₂'.comp 0 hd₁
    have hid : HasFDerivAt (ψ₂ ∘ ψ₁) (ContinuousLinearMap.id ℝ F) 0 :=
      (hasFDerivAt_id (0 : F)).congr_of_eventuallyEq (Filter.Eventually.of_forall hleft)
    exact hc.unique hid
  have hcomp₂₁ : (fderiv ℝ ψ₁ 0).comp (fderiv ℝ ψ₂ 0) = ContinuousLinearMap.id ℝ F := by
    have hd₁' : HasFDerivAt ψ₁ (fderiv ℝ ψ₁ 0) (ψ₂ 0) := by rwa [hψ₂_0]
    have hc : HasFDerivAt (ψ₁ ∘ ψ₂) ((fderiv ℝ ψ₁ 0).comp (fderiv ℝ ψ₂ 0)) 0 :=
      hd₁'.comp 0 hd₂
    have hid : HasFDerivAt (ψ₁ ∘ ψ₂) (ContinuousLinearMap.id ℝ F) 0 :=
      (hasFDerivAt_id (0 : F)).congr_of_eventuallyEq (Filter.Eventually.of_forall hright)
    exact hc.unique hid
  exact ContinuousLinearEquiv.equivOfInverse (fderiv ℝ ψ₁ 0) (fderiv ℝ ψ₂ 0)
    (fun w ↦ DFunLike.congr_fun hcomp₁₂ w) (fun u ↦ DFunLike.congr_fun hcomp₂₁ u)

/-- Zero-section vertical derivative `A_x = D(Φ_x)(0_x) : E x ≃L[ℝ] E (f x)` of a `C^2`
diffeomorphism `Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E` covering
`f : X ≃ₘ^1⟮I, I⟯ X` and preserving the zero section. -/
noncomputable def bundleZeroSectionDeriv
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (x : X) :
    E x ≃L[ℝ] E (f x) :=
  ((trivializationAt F E x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt F E x)).trans
    ((fiberZeroDerivCLE Φ f hf_cov hf_zero x).trans
      ((trivializationAt F E (f x)).continuousLinearEquivAt ℝ (f x)
        (mem_baseSet_trivializationAt F E (f x))).symm)

lemma bundleZeroSectionDeriv_def
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (x : X) (v : E x) :
    bundleZeroSectionDeriv Φ f hf_cov hf_zero x v =
      (trivializationAt F E (f x)).symmL ℝ (f x)
        (fderiv ℝ (fun w : F ↦
          (trivializationAt F E (f x) (Φ ⟨x, (trivializationAt F E x).symm x w⟩)).2) 0
          ((trivializationAt F E x).continuousLinearMapAt ℝ x v)) := by
  change ((trivializationAt F E (f x)).continuousLinearEquivAt ℝ (f x)
      (mem_baseSet_trivializationAt F E (f x))).symm
    (fiberZeroDerivCLE Φ f hf_cov hf_zero x
      (((trivializationAt F E x).continuousLinearEquivAt ℝ x
        (mem_baseSet_trivializationAt F E x)) v)) = _
  rw [Trivialization.symm_continuousLinearEquivAt_eq,
    Trivialization.coe_continuousLinearEquivAt_eq]
  rfl

/-- For any `C^2` total-space map `Φ` covering `g : X → X`, each fiberwise map
`bundleFiberMap Φ g hg_cov x : E x → E (g x)` is `C^2`. -/
theorem contDiff_two_bundleFiberMap
    {Φ : TotalSpace F E → TotalSpace F E}
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) 2 Φ)
    {g : X → X} (hg_cov : ∀ p : TotalSpace F E, (Φ p).proj = g p.proj) (x : X) :
    ContDiff ℝ 2 (bundleFiberMap Φ g hg_cov x) := by
  let e₁ := trivializationAt F E x
  let e₂ := trivializationAt F E (g x)
  have hx₁ : x ∈ e₁.baseSet := mem_baseSet_trivializationAt F E x
  have hx₂ : g x ∈ e₂.baseSet := mem_baseSet_trivializationAt F E (g x)
  let L₁ : E x ≃L[ℝ] F := e₁.continuousLinearEquivAt ℝ x hx₁
  let L₂ : F ≃L[ℝ] E (g x) := (e₂.continuousLinearEquivAt ℝ (g x) hx₂).symm
  let ψ₁ : F → F := fun w ↦ (e₂ (Φ ⟨x, e₁.symm x w⟩)).2
  have hψ₁ : ContDiff ℝ 2 ψ₁ := contDiff_two_fiberCoord hΦ hg_cov x e₁ e₂ hx₁ hx₂
  have hfun : bundleFiberMap Φ g hg_cov x = L₂ ∘ (ψ₁ ∘ L₁) := by
    ext v
    dsimp only [Function.comp_apply, ψ₁, L₁, L₂]
    rw [Trivialization.symm_continuousLinearEquivAt_eq,
      Trivialization.coe_continuousLinearEquivAt_eq]
    have hv : e₁.symm x (e₁.continuousLinearMapAt ℝ x v) = v := by
      rw [← e₁.symmL_apply (R := ℝ) hx₁, e₁.symmL_continuousLinearMapAt hx₁]
    rw [hv, ← continuousLinearMapAt_bundleFiberMap Φ g hg_cov e₂ hx₂ v,
      e₂.symmL_continuousLinearMapAt hx₂]
  rw [hfun]
  exact L₂.contDiff.comp (hψ₁.comp L₁.contDiff)

/-- Along each fiber `E x`, the induced fiberwise map
`bundleFiberMap Φ f hf_cov x : E x → E (f x)` has Fréchet derivative
`(bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap` at `0 : E x`. -/
theorem hasFDerivAt_bundleFiberMap_zero
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (x : X) :
    HasFDerivAt (bundleFiberMap Φ f hf_cov x)
      (bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap 0 := by
  let e₁ := trivializationAt F E x
  let e₂ := trivializationAt F E (f x)
  have hx₁ : x ∈ e₁.baseSet := mem_baseSet_trivializationAt F E x
  have hx₂ : f x ∈ e₂.baseSet := mem_baseSet_trivializationAt F E (f x)
  let L₁ : E x ≃L[ℝ] F := e₁.continuousLinearEquivAt ℝ x hx₁
  let L₂ : F ≃L[ℝ] E (f x) := (e₂.continuousLinearEquivAt ℝ (f x) hx₂).symm
  let ψ₁ : F → F := fun w ↦ (e₂ (Φ ⟨x, e₁.symm x w⟩)).2
  have hψ₁_smooth : ContDiff ℝ 2 ψ₁ :=
    contDiff_two_fiberCoord Φ.contMDiff hf_cov x e₁ e₂ hx₁ hx₂
  have hd_ψ₁ : HasFDerivAt ψ₁ (fderiv ℝ ψ₁ 0) (L₁ 0) := by
    rw [map_zero]
    exact (hψ₁_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hd₁ : HasFDerivAt (ψ₁ ∘ L₁) ((fderiv ℝ ψ₁ 0).comp L₁.toContinuousLinearMap) 0 :=
    hd_ψ₁.comp 0 L₁.hasFDerivAt
  have hcomp : HasFDerivAt (L₂ ∘ (ψ₁ ∘ L₁))
      (L₂.toContinuousLinearMap.comp ((fderiv ℝ ψ₁ 0).comp L₁.toContinuousLinearMap)) 0 :=
    L₂.hasFDerivAt.comp 0 hd₁
  have hfun_eq : bundleFiberMap Φ f hf_cov x = L₂ ∘ (ψ₁ ∘ L₁) := by
    ext v
    dsimp only [Function.comp_apply, ψ₁, L₁, L₂]
    rw [Trivialization.symm_continuousLinearEquivAt_eq,
      Trivialization.coe_continuousLinearEquivAt_eq]
    have hv : e₁.symm x (e₁.continuousLinearMapAt ℝ x v) = v := by
      rw [← e₁.symmL_apply (R := ℝ) hx₁, e₁.symmL_continuousLinearMapAt hx₁]
    rw [hv, ← continuousLinearMapAt_bundleFiberMap Φ f hf_cov e₂ hx₂ v,
      e₂.symmL_continuousLinearMapAt hx₂]
  have hclm_eq : (bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap =
      L₂.toContinuousLinearMap.comp ((fderiv ℝ ψ₁ 0).comp L₁.toContinuousLinearMap) := by
    ext v
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
      bundleZeroSectionDeriv_def, L₁, L₂, ψ₁,
      Trivialization.symm_continuousLinearEquivAt_eq,
      Trivialization.coe_continuousLinearEquivAt_eq]
    rfl
  rw [hfun_eq, hclm_eq]
  exact hcomp

@[simp]
lemma fderiv_bundleFiberMap_zero
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (x : X) :
    fderiv ℝ (bundleFiberMap Φ f hf_cov x) 0 =
      (bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap :=
  (hasFDerivAt_bundleFiberMap_zero Φ f hf_cov hf_zero x).fderiv

/-- In any pair of linear trivializations `e₁` around `x` and `e₂` around `f x`, the fiber
coordinate map `w ↦ (e₂ (Φ (e₁.symm x w))).2` has Fréchet derivative at `0` equal to
`(e₂.continuousLinearMapAt ℝ (f x)) ∘L (bundleZeroSectionDeriv ...) ∘L (e₁.symmL ℝ x)`. -/
theorem hasFDerivAt_triv_comp_symm_zero
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    {x : X} (e₁ e₂ : Trivialization F (π F E))
    [Trivialization.IsLinear ℝ e₁] [Trivialization.IsLinear ℝ e₂]
    (hx₁ : x ∈ e₁.baseSet) (hx₂ : f x ∈ e₂.baseSet) :
    HasFDerivAt (fun w : F ↦ (e₂ (Φ ⟨x, e₁.symm x w⟩)).2)
      ((e₂.continuousLinearMapAt ℝ (f x)).comp
        ((bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap.comp
          (e₁.symmL ℝ x))) 0 := by
  let S₁ : F →L[ℝ] E x := e₁.symmL ℝ x
  let S₂ : E (f x) →L[ℝ] F := e₂.continuousLinearMapAt ℝ (f x)
  have hd_mid : HasFDerivAt (bundleFiberMap Φ f hf_cov x)
      (bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap (S₁ 0) := by
    rw [map_zero]
    exact hasFDerivAt_bundleFiberMap_zero Φ f hf_cov hf_zero x
  have hd_comp : HasFDerivAt (S₂ ∘ (bundleFiberMap Φ f hf_cov x ∘ S₁))
      (S₂.comp ((bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap.comp S₁)) 0 :=
    S₂.hasFDerivAt.comp 0 (hd_mid.comp 0 S₁.hasFDerivAt)
  refine hd_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_apply, S₁, S₂]
  rw [continuousLinearMapAt_bundleFiberMap Φ f hf_cov e₂ hx₂, e₁.symmL_apply hx₁]

theorem fderiv_triv_comp_symm_zero
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    {x : X} (e₁ e₂ : Trivialization F (π F E))
    [Trivialization.IsLinear ℝ e₁] [Trivialization.IsLinear ℝ e₂]
    (hx₁ : x ∈ e₁.baseSet) (hx₂ : f x ∈ e₂.baseSet) :
    fderiv ℝ (fun w : F ↦ (e₂ (Φ ⟨x, e₁.symm x w⟩)).2) 0 =
      (e₂.continuousLinearMapAt ℝ (f x)).comp
        ((bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap.comp
          (e₁.symmL ℝ x)) :=
  (hasFDerivAt_triv_comp_symm_zero Φ f hf_cov hf_zero e₁ e₂ hx₁ hx₂).fderiv

omit [ContMDiffVectorBundle 2 F E I] in
private lemma zeroSectionTangentEquiv_eqRec
    {p₁ p₂ : TotalSpace F E} (hp : p₁ = p₂) (y : X) (hp₂ : p₂ = zeroSection F E y)
    (u : TangentSpace (I.prod 𝓘(ℝ, F)) p₁) :
    TauCeti.Bundle.zeroSectionTangentEquiv (I := I) y ((hp.trans hp₂) ▸ u) =
      (u.1, (trivializationAt F E y).symmL ℝ y u.2) := by
  subst hp
  subst hp₂
  exact TauCeti.Bundle.zeroSectionTangentEquiv_apply y u

/-- Intrinsic vertical tangent characterization via `TauCeti.Bundle.zeroSectionTangentEquiv`:
`mfderiv Φ` at `zeroSection F E x` sends the vertical tangent vector `(0, v)` to
`(0, bundleZeroSectionDeriv Φ f hf_cov hf_zero x v)`. -/
theorem zeroSectionTangentEquiv_mfderiv_zeroSection_inr
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (x : X) (v : E x) :
    TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (f x)
        (hf_zero x ▸ mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) Φ (zeroSection F E x)
          ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x).symm (0, v))) =
      (0, bundleZeroSectionDeriv Φ f hf_cov hf_zero x v) := by
  let e₁ := trivializationAt F E x
  let e₂ := trivializationAt F E (f x)
  have hx₁ : x ∈ e₁.baseSet := mem_baseSet_trivializationAt F E x
  have hx₂ : f x ∈ e₂.baseSet := mem_baseSet_trivializationAt F E (f x)
  let γ : ℝ → TotalSpace F E := fun t ↦ ⟨x, t • v⟩
  have hγ0 : γ 0 = zeroSection F E x := by
    simp [γ, zeroSection]
  have hd_γ : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F)) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : EB), (e₁ ⟨x, v⟩).2)) := by
    simpa only [γ, one_smul] using
      TotalSpace.hasMFDerivAt_smul_curve (⟨x, v⟩ : TotalSpace F E) (hasDerivAt_id' (0 : ℝ))
  have hd_Φ : HasMFDerivAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) Φ (γ 0)
      (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) Φ (zeroSection F E x)) := by
    rw [hγ0]
    exact (Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hd_comp₁ := hd_Φ.comp 0 hd_γ
  let w : F := e₁.continuousLinearMapAt ℝ x v
  let ψ₁ : F → F := fun u ↦ (e₂ (Φ ⟨x, e₁.symm x u⟩)).2
  have hψ₁_smooth : ContDiff ℝ 2 ψ₁ :=
    contDiff_two_fiberCoord Φ.contMDiff hf_cov x e₁ e₂ hx₁ hx₂
  have hd_ψ₁ : HasFDerivAt ψ₁ (fderiv ℝ ψ₁ 0) 0 :=
    (hψ₁_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hΦγ_zero : (Φ (γ 0)).proj = f x := by
    rw [hγ0, hf_zero x]
    rfl
  have hd_comp₂ : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F)) (Φ ∘ γ) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : EB), fderiv ℝ ψ₁ 0 w)) := by
    rw [TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff]
    refine ⟨hd_comp₁.continuousAt, ?_, ?_⟩
    · dsimp only [Function.comp_apply]
      have hconst : (fun r : ℝ ↦ extChartAt I (Φ (γ 0)).proj (Φ (γ r)).proj) =
          fun _ ↦ extChartAt I (f x) (f x) := by
        ext r
        rw [hΦγ_zero, hf_cov (γ r)]
      rw [hconst]
      exact hasDerivAt_const (0 : ℝ) _
    · dsimp only [Function.comp_apply]
      have hfib : (fun r : ℝ ↦ (trivializationAt F E (Φ (γ 0)).proj (Φ (γ r))).2) =
          fun r : ℝ ↦ ψ₁ (r • w) := by
        ext r
        rw [hΦγ_zero]
        dsimp only [γ, ψ₁, w, e₂]
        have hrv : e₁.symm x (r • e₁.continuousLinearMapAt ℝ x v) = r • v := by
          rw [← e₁.symmL_apply (R := ℝ) hx₁, map_smul, e₁.symmL_continuousLinearMapAt hx₁]
        rw [hrv]
      rw [hfib]
      have hlin : HasDerivAt (fun r : ℝ ↦ r • w) w 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const w
      have hd_ψ₁' : HasFDerivAt ψ₁ (fderiv ℝ ψ₁ 0) ((0 : ℝ) • w) := by
        simpa only [zero_smul] using hd_ψ₁
      exact hd_ψ₁'.comp_hasDerivAt 0 hlin
  have heq_clm := hd_comp₁.mfderiv.symm.trans hd_comp₂.mfderiv
  have heq_app : mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) Φ (zeroSection F E x)
      ((1 : ℝ) • ((0 : EB), (e₁ ⟨x, v⟩).2)) = (1 : ℝ) • ((0 : EB), fderiv ℝ ψ₁ 0 w) :=
    DFunLike.congr_fun heq_clm (1 : ℝ)
  have heq_one : mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) Φ (zeroSection F E x)
      ((0 : EB), (e₁ ⟨x, v⟩).2) = ((0 : EB), fderiv ℝ ψ₁ 0 w) := by
    simpa only [one_smul] using heq_app
  have hinr : (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x).symm (0, v) =
      ((0 : EB), (e₁ ⟨x, v⟩).2) := by
    rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_apply,
      e₁.continuousLinearMapAt_apply ℝ, e₁.coe_linearMapAt_of_mem hx₁]
    rfl
  rw [zeroSectionTangentEquiv_eqRec (rfl : Φ (zeroSection F E x) = Φ (zeroSection F E x))
    (f x) (hf_zero x), hinr, heq_one, bundleZeroSectionDeriv_def]
  rfl

/-- The zero-section vertical derivative `bundleZeroSectionDeriv Φ f hf_cov hf_zero` is jointly
continuous on `TotalSpace F E` (`IsContinuousBundleMap`). -/
theorem isContinuousBundleMap_bundleZeroSectionDeriv [I.Boundaryless]
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) :
    IsContinuousBundleMap F E f (fun x v ↦ bundleZeroSectionDeriv Φ f hf_cov hf_zero x v) := by
  rw [isContinuousBundleMap_iff, continuous_iff_continuousAt]
  intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(f.continuous.comp (FiberBundle.continuous_proj F E)).continuousAt, ?_⟩
  let x₀ := p₀.proj
  let e₁ := trivializationAt F E x₀
  let e₂ := trivializationAt F E (f x₀)
  have hx₀ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt F E x₀
  have hfx₀ : f x₀ ∈ e₂.baseSet := mem_baseSet_trivializationAt F E (f x₀)
  let G : EB → F → F :=
    fun u w ↦ (e₂ (Φ ⟨(extChartAt I x₀).symm u, e₁.symm ((extChartAt I x₀).symm u) w⟩)).2
  have hG_at : ContDiffAt ℝ 2 (Function.uncurry G) (extChartAt I x₀ x₀, 0) :=
    contDiffAt_two_coord Φ.contMDiff (hf_zero x₀) e₁ e₂ hx₀ hfx₀
  obtain ⟨U₀, hU₀_open, hp₀_U₀, hG_U₀⟩ := hG_at.contDiffOn' le_rfl (by simp)
  have hU₀_eq : insert (extChartAt I x₀ x₀, (0 : F)) Set.univ ∩ U₀ = U₀ := by
    rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter]
  rw [hU₀_eq] at hG_U₀
  obtain ⟨r₀, hr₀, hball_r₀⟩ := Metric.isOpen_iff.mp hU₀_open _ hp₀_U₀
  have hprod_sub : Metric.ball (extChartAt I x₀ x₀) r₀ ×ˢ Metric.ball (0 : F) r₀ ⊆ U₀ :=
    fun q hq ↦ hball_r₀ (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hq.1 hq.2)
  have hDG_contOn : ContinuousOn (fun q : EB × F ↦ fderiv ℝ (G q.1) q.2)
      (Metric.ball (extChartAt I x₀ x₀) r₀ ×ˢ Metric.ball (0 : F) r₀) :=
    (ContDiffOn.fderiv_right (n := 1) Metric.isOpen_ball (hG_U₀.mono hprod_sub)).continuousOn
  have hDG_at : ContinuousAt (fun u : EB ↦ fderiv ℝ (G u) 0) (extChartAt I x₀ x₀) := by
    have hq_mem : (extChartAt I x₀ x₀, (0 : F)) ∈
        Metric.ball (extChartAt I x₀ x₀) r₀ ×ˢ Metric.ball (0 : F) r₀ :=
      ⟨Metric.mem_ball_self hr₀, Metric.mem_ball_self hr₀⟩
    have hcont_q := hDG_contOn.continuousAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hq_mem)
    exact hcont_q.comp₂_of_eq continuousAt_id continuousAt_const rfl
  have hext_at : ContinuousAt (fun p : TotalSpace F E ↦ extChartAt I x₀ p.proj) p₀ :=
    (continuousAt_extChartAt x₀).comp_of_eq (FiberBundle.continuous_proj F E).continuousAt rfl
  have he₁_at : ContinuousAt (fun p : TotalSpace F E ↦ (e₁ p).2) p₀ :=
    (e₁.continuousAt (e₁.mem_source.mpr hx₀)).snd
  have hclm_at : ContinuousAt
      (fun p : TotalSpace F E ↦ fderiv ℝ (G (extChartAt I x₀ p.proj)) 0 (e₁ p).2) p₀ :=
    (hDG_at.comp_of_eq hext_at rfl).clm_apply he₁_at
  refine hclm_at.congr_of_eventuallyEq ?_
  have hV_open : IsOpen ((chartAt H x₀).source ∩ (e₁.baseSet ∩ f ⁻¹' e₂.baseSet)) :=
    (chartAt H x₀).open_source.inter
      (e₁.open_baseSet.inter (e₂.open_baseSet.preimage f.continuous))
  have hx₀_V : x₀ ∈ (chartAt H x₀).source ∩ (e₁.baseSet ∩ f ⁻¹' e₂.baseSet) :=
    ⟨mem_chart_source H x₀, hx₀, hfx₀⟩
  filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
    (hV_open.mem_nhds hx₀_V)] with p hp
  rcases hp with ⟨hp_src, hp_e₁, hp_e₂⟩
  have hu : (extChartAt I x₀).symm (extChartAt I x₀ p.proj) = p.proj :=
    (extChartAt I x₀).left_inv (by simpa using hp_src)
  have hG_eq :
      G (extChartAt I x₀ p.proj) = fun w : F ↦ (e₂ (Φ ⟨p.proj, e₁.symm p.proj w⟩)).2 := by
    ext w
    dsimp only [G]
    rw [hu]
  rw [hG_eq, fderiv_triv_comp_symm_zero Φ f hf_cov hf_zero e₁ e₂ hp_e₁ hp_e₂]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hp2 : e₁.symmL ℝ p.proj (e₁ p).2 = p.2 := by
    rcases p with ⟨x, v⟩
    dsimp only at hp_e₁ ⊢
    have h1 : (e₁ ⟨x, v⟩).2 = e₁.continuousLinearMapAt ℝ x v := by
      rw [e₁.continuousLinearMapAt_apply ℝ, e₁.coe_linearMapAt_of_mem hp_e₁]
    rw [h1, e₁.symmL_continuousLinearMapAt hp_e₁]
  rw [hp2, e₂.continuousLinearMapAt_apply ℝ, e₂.coe_linearMapAt_of_mem hp_e₂]

end DerivConstruction

end ZeroSectionDeriv

/-! ### 4. Joint `C^1` Regularity of the Fiberwise Partial Derivative in Local Charts -/

section LocalCoordinateRegularity

section DefAndBasic

variable {EB H X F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H}
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace F]
  {E : X → Type*} [∀ x, Zero (E x)] [TopologicalSpace (TotalSpace F E)]

variable (I) in
/-- Local chart-and-trivialization coordinate representation
`Ghat u w = (e₂ (Φ (e₁.symm ((extChartAt I x₀).symm u) w))).2` of a total-space map `Φ` near
`x₀ : X`. -/
noncomputable def localBundleCoord (x₀ : X) (e₁ e₂ : Trivialization F (π F E))
    (Φ : TotalSpace F E → TotalSpace F E) (u : EB) (w : F) : F :=
  (e₂ (Φ ⟨(extChartAt I x₀).symm u, e₁.symm ((extChartAt I x₀).symm u) w⟩)).2

lemma localBundleCoord_def (x₀ : X) (e₁ e₂ : Trivialization F (π F E))
    (Φ : TotalSpace F E → TotalSpace F E) (u : EB) (w : F) :
    localBundleCoord I x₀ e₁ e₂ Φ u w =
      (e₂ (Φ ⟨(extChartAt I x₀).symm u, e₁.symm ((extChartAt I x₀).symm u) w⟩)).2 := by
  rfl

@[simp, grind =]
lemma localBundleCoord_apply (x₀ : X) (e₁ e₂ : Trivialization F (π F E))
    (Φ : TotalSpace F E → TotalSpace F E) (u : EB) (w : F) :
    localBundleCoord I x₀ e₁ e₂ Φ u w =
      (e₂ (Φ ⟨(extChartAt I x₀).symm u, e₁.symm ((extChartAt I x₀).symm u) w⟩)).2 := by
  rfl

end DefAndBasic

variable {EB H X F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H}
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

omit [VectorBundle ℝ F E] in
lemma localBundleCoord_zero (x₀ : X) (e₁ e₂ : Trivialization F (π F E))
    [Trivialization.IsLinear ℝ e₁] [Trivialization.IsLinear ℝ e₂]
    {Φ : TotalSpace F E → TotalSpace F E} {g : X → X}
    (hg_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (g x))
    {u : EB} (hu₁ : (extChartAt I x₀).symm u ∈ e₁.baseSet)
    (hu₂ : g ((extChartAt I x₀).symm u) ∈ e₂.baseSet) :
    localBundleCoord I x₀ e₁ e₂ Φ u 0 = 0 := by
  rw [localBundleCoord_apply, ← e₁.symmL_apply (R := ℝ) hu₁, map_zero,
    show (⟨(extChartAt I x₀).symm u, (0 : E ((extChartAt I x₀).symm u))⟩ : TotalSpace F E) =
      zeroSection F E ((extChartAt I x₀).symm u) from rfl,
    hg_zero, e₂.zeroSection ℝ hu₂]

/-- Joint `C^2` regularity at `(extChartAt I x₀ x₀, 0)` of the local coordinate map
`localBundleCoord I x₀ e₁ e₂ Φ`. -/
theorem contDiffAt_two_localBundleCoord [I.Boundaryless] [ContMDiffVectorBundle 2 F E I]
    {Φ : TotalSpace F E → TotalSpace F E}
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) 2 Φ)
    {x₀ y₀ : X} (hΦ_zero : Φ (zeroSection F E x₀) = zeroSection F E y₀)
    (e₁ e₂ : Trivialization F (π F E))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂] [e₁.IsLinear ℝ]
    (hx₀ : x₀ ∈ e₁.baseSet) (hy₀ : y₀ ∈ e₂.baseSet) :
    ContDiffAt ℝ 2 (Function.uncurry (localBundleCoord I x₀ e₁ e₂ Φ))
      (extChartAt I x₀ x₀, 0) := by
  exact contDiffAt_two_coord hΦ hΦ_zero e₁ e₂ hx₀ hy₀

/-- Joint `C^1` regularity of the fiberwise partial derivative
`(u, w) ↦ fderiv ℝ (localBundleCoord I x₀ e₁ e₂ Φ u) w` on a product of open balls
`Metric.ball (extChartAt I x₀ x₀) ρ ×ˢ Metric.ball (0 : F) R` (`ρ > 0`, `R > 0`), together with
uniform Lipschitz bounds in `u`, in `w`, and the mixed mean-value bound for
`Ghat u w - Ghat u 0 - fderiv ℝ (Ghat u) 0 w`. -/
theorem exists_localBundleCoord_fderiv_contDiffOn_and_mixed_bound
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ F]
    [I.Boundaryless] [ContMDiffVectorBundle 2 F E I]
    {Φ : TotalSpace F E → TotalSpace F E}
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) 2 Φ)
    {g : X → X} (hg_cont : Continuous g) (x₀ : X)
    (hΦ_zero : Φ (zeroSection F E x₀) = zeroSection F E (g x₀))
    (e₁ e₂ : Trivialization F (π F E))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂] [e₁.IsLinear ℝ]
    (hx₀ : x₀ ∈ e₁.baseSet) (hgx₀ : g x₀ ∈ e₂.baseSet) :
    ∃ ρ > 0, ∃ R > 0, ∃ C₂ > 0,
      Metric.ball (extChartAt I x₀ x₀) ρ ⊆ (extChartAt I x₀).target ∧
      (extChartAt I x₀).symm '' Metric.ball (extChartAt I x₀ x₀) ρ ⊆
        e₁.baseSet ∩ g ⁻¹' e₂.baseSet ∧
      ContDiffOn ℝ 2 (Function.uncurry (localBundleCoord I x₀ e₁ e₂ Φ))
        (Metric.ball (extChartAt I x₀ x₀) ρ ×ˢ Metric.ball (0 : F) R) ∧
      ContDiffOn ℝ 1
        (fun p : EB × F ↦ fderiv ℝ (fun w' ↦ localBundleCoord I x₀ e₁ e₂ Φ p.1 w') p.2)
        (Metric.ball (extChartAt I x₀ x₀) ρ ×ˢ Metric.ball (0 : F) R) ∧
      (∀ u ∈ Metric.ball (extChartAt I x₀ x₀) ρ, ∀ u' ∈ Metric.ball (extChartAt I x₀ x₀) ρ,
        ∀ w ∈ Metric.ball (0 : F) R,
          ‖fderiv ℝ (localBundleCoord I x₀ e₁ e₂ Φ u) w -
            fderiv ℝ (localBundleCoord I x₀ e₁ e₂ Φ u') w‖ ≤ C₂ * ‖u - u'‖) ∧
      (∀ u ∈ Metric.ball (extChartAt I x₀ x₀) ρ, ∀ w ∈ Metric.ball (0 : F) R,
        ‖fderiv ℝ (localBundleCoord I x₀ e₁ e₂ Φ u) w -
          fderiv ℝ (localBundleCoord I x₀ e₁ e₂ Φ u) 0‖ ≤ C₂ * ‖w‖) ∧
      (∀ u ∈ Metric.ball (extChartAt I x₀ x₀) ρ, ∀ u' ∈ Metric.ball (extChartAt I x₀ x₀) ρ,
        ∀ w ∈ Metric.ball (0 : F) R,
          ‖(localBundleCoord I x₀ e₁ e₂ Φ u w - localBundleCoord I x₀ e₁ e₂ Φ u 0 -
              fderiv ℝ (localBundleCoord I x₀ e₁ e₂ Φ u) 0 w) -
            (localBundleCoord I x₀ e₁ e₂ Φ u' w - localBundleCoord I x₀ e₁ e₂ Φ u' 0 -
              fderiv ℝ (localBundleCoord I x₀ e₁ e₂ Φ u') 0 w)‖ ≤
            C₂ * ‖u - u'‖ * ‖w‖) := by
  let u₀ : EB := extChartAt I x₀ x₀
  let Ghat : EB → F → F := localBundleCoord I x₀ e₁ e₂ Φ
  have hG_at : ContDiffAt ℝ 2 (Function.uncurry Ghat) (u₀, 0) :=
    contDiffAt_two_localBundleCoord hΦ hΦ_zero e₁ e₂ hx₀ hgx₀
  obtain ⟨U₀, hU₀_open, hp₀_U₀, hG_U₀⟩ := hG_at.contDiffOn' le_rfl (by simp)
  have hU₀_eq : insert (u₀, (0 : F)) Set.univ ∩ U₀ = U₀ := by
    rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter]
  rw [hU₀_eq] at hG_U₀
  have hW_nhds :
      (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (e₁.baseSet ∩ g ⁻¹' e₂.baseSet) ∈
        𝓝 u₀ := by
    refine Filter.inter_mem (extChartAt_target_mem_nhds x₀) ?_
    refine (continuousAt_extChartAt_symm x₀).preimage_mem_nhds ?_
    have hopen : IsOpen (e₁.baseSet ∩ g ⁻¹' e₂.baseSet) :=
      e₁.open_baseSet.inter (e₂.open_baseSet.preimage hg_cont)
    simpa only [u₀, extChartAt_to_inv] using hopen.mem_nhds ⟨hx₀, hgx₀⟩
  have hprod_nhds :
      U₀ ∩ (((extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (e₁.baseSet ∩ g ⁻¹' e₂.baseSet)) ×ˢ Set.univ) ∈
        𝓝 (u₀, (0 : F)) :=
    Filter.inter_mem (hU₀_open.mem_nhds hp₀_U₀) (prod_mem_nhds hW_nhds Filter.univ_mem)
  obtain ⟨r₀, hr₀, hball_r₀⟩ := Metric.mem_nhds_iff.mp hprod_nhds
  let ρ : ℝ := r₀ / 2
  let R : ℝ := r₀ / 2
  have hρ : 0 < ρ := half_pos hr₀
  have hR : 0 < R := half_pos hr₀
  let V₀ : Set (EB × F) := Metric.ball u₀ r₀ ×ˢ Metric.ball (0 : F) r₀
  have hV₀_ball : V₀ ⊆ Metric.ball (u₀, (0 : F)) r₀ :=
    fun p hp ↦ by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1 hp.2
  let V : Set (EB × F) := Metric.ball u₀ ρ ×ˢ Metric.ball (0 : F) R
  let K : Set (EB × F) := Metric.closedBall u₀ ρ ×ˢ Metric.closedBall (0 : F) R
  have hV₀_open : IsOpen V₀ := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hV_sub_K : V ⊆ K :=
    Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  have hK_sub_V₀ : K ⊆ V₀ := Set.prod_mono
    (Metric.closedBall_subset_ball (half_lt_self hr₀))
    (Metric.closedBall_subset_ball (half_lt_self hr₀))
  have hV_sub_V₀ : V ⊆ V₀ := hV_sub_K.trans hK_sub_V₀
  have hG_V₀ : ContDiffOn ℝ 2 (Function.uncurry Ghat) V₀ :=
    hG_U₀.mono fun p hp ↦ (hball_r₀ (hV₀_ball hp)).1
  let DG : EB × F → F →L[ℝ] F := fun p ↦ fderiv ℝ (Ghat p.1) p.2
  have hDG_V₀ : ContDiffOn ℝ 1 DG V₀ :=
    ContDiffOn.fderiv_right (n := 1) Metric.isOpen_ball hG_V₀
  have hDG_fderiv_contOn : ContinuousOn (fun p : EB × F ↦ ‖fderiv ℝ DG p‖) K := by
    have hc₀ : ContDiffOn ℝ 0 (fderiv ℝ DG) V₀ :=
      hDG_V₀.fderiv_of_isOpen hV₀_open (by simp)
    exact continuous_norm.comp_continuousOn (hc₀.continuousOn.mono hK_sub_V₀)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall u₀ ρ).prod (isCompact_closedBall (0 : F) R)
  have hK_ne : K.Nonempty :=
    ⟨(u₀, 0), Metric.mem_closedBall_self hρ.le, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨p_max, -, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hDG_fderiv_contOn
  let M₁ : ℝ := max ‖fderiv ℝ DG p_max‖ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  let C₂ : ℝ := 2 * M₁
  have hC₂_pos : 0 < C₂ := by positivity
  have hDG_diff : ∀ p ∈ V, DifferentiableAt ℝ DG p := fun p hp ↦
    ((hDG_V₀ p (hV_sub_V₀ hp)).contDiffAt
      (hV₀_open.mem_nhds (hV_sub_V₀ hp))).differentiableAt one_ne_zero
  have hDG_bound : ∀ p ∈ V, ‖fderiv ℝ DG p‖ ≤ M₁ := fun p hp ↦
    (hp_max (hV_sub_K hp)).trans (le_max_left _ _)
  have hV_conv : Convex ℝ V := (convex_ball u₀ ρ).prod (convex_ball (0 : F) R)
  have hDG_lip : ∀ p ∈ V, ∀ q ∈ V, ‖DG p - DG q‖ ≤ M₁ * ‖p - q‖ := fun p hp q hq ↦ by
    simpa only [norm_sub_rev] using
      hV_conv.norm_image_sub_le_of_norm_fderiv_le hDG_diff hDG_bound hq hp
  have hbase_lip : ∀ u ∈ Metric.ball u₀ ρ, ∀ u' ∈ Metric.ball u₀ ρ,
      ∀ w ∈ Metric.ball (0 : F) R, ‖DG (u, w) - DG (u', w)‖ ≤ M₁ * ‖u - u'‖ := by
    intro u hu u' hu' w hw
    have h := hDG_lip (u, w) ⟨hu, hw⟩ (u', w) ⟨hu', hw⟩
    have hnorm : ‖(u, w) - (u', w)‖ = ‖u - u'‖ := by
      simp [Prod.norm_def]
    rwa [hnorm] at h
  have hfib_lip : ∀ u ∈ Metric.ball u₀ ρ, ∀ w ∈ Metric.ball (0 : F) R,
      ‖DG (u, w) - DG (u, 0)‖ ≤ M₁ * ‖w‖ := by
    intro u hu w hw
    have h0R : (0 : F) ∈ Metric.ball (0 : F) R := Metric.mem_ball_self hR
    have h := hDG_lip (u, w) ⟨hu, hw⟩ (u, 0) ⟨hu, h0R⟩
    have hnorm : ‖(u, w) - (u, (0 : F))‖ = ‖w‖ := by
      simp [Prod.norm_def]
    rwa [hnorm] at h
  refine ⟨ρ, hρ, R, hR, C₂, hC₂_pos, ?_, ?_, hG_V₀.mono hV_sub_V₀, hDG_V₀.mono hV_sub_V₀,
    ?_, ?_, ?_⟩
  · intro u hu
    have hmem : (u, (0 : F)) ∈ V₀ :=
      hV_sub_V₀ ⟨hu, Metric.mem_ball_self hR⟩
    exact (hball_r₀ (hV₀_ball hmem)).2.1.1
  · rintro _ ⟨u, hu, rfl⟩
    have hmem : (u, (0 : F)) ∈ V₀ :=
      hV_sub_V₀ ⟨hu, Metric.mem_ball_self hR⟩
    exact (hball_r₀ (hV₀_ball hmem)).2.1.2
  · intro u hu u' hu' w hw
    have h := hbase_lip u hu u' hu' w hw
    have hnorm := norm_nonneg (u - u')
    nlinarith
  · intro u hu w hw
    have h := hfib_lip u hu w hw
    have hnorm := norm_nonneg w
    nlinarith
  · intro u hu u' hu' w hw
    let ψ : F → F := fun z ↦ (Ghat u z - DG (u, 0) z) - (Ghat u' z - DG (u', 0) z)
    have hGu_diff : ∀ y ∈ Metric.ball u₀ ρ, ∀ z ∈ Metric.ball (0 : F) R,
        HasFDerivAt (Ghat y) (DG (y, z)) z := by
      intro y hy z hz
      have hyz_V₀ : (y, z) ∈ V₀ := hV_sub_V₀ ⟨hy, hz⟩
      have hcat : ContDiffAt ℝ 2 (Function.uncurry Ghat) (y, z) :=
        (hG_V₀ (y, z) hyz_V₀).contDiffAt (hV₀_open.mem_nhds hyz_V₀)
      have hcomp_at : ContDiffAt ℝ 2 (Ghat y) z :=
        hcat.comp z (contDiffAt_const.prodMk contDiffAt_id)
      exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
    have hψ_hasFDeriv : ∀ z ∈ Metric.ball (0 : F) R,
        HasFDerivAt ψ ((DG (u, z) - DG (u, 0)) - (DG (u', z) - DG (u', 0))) z := by
      intro z hz
      exact ((hGu_diff u hu z hz).sub (DG (u, 0)).hasFDerivAt).sub
        ((hGu_diff u' hu' z hz).sub (DG (u', 0)).hasFDerivAt)
    have hψ_diff : ∀ z ∈ Metric.ball (0 : F) R, DifferentiableAt ℝ ψ z :=
      fun z hz ↦ (hψ_hasFDeriv z hz).differentiableAt
    have hψ_bound : ∀ z ∈ Metric.ball (0 : F) R, ‖fderiv ℝ ψ z‖ ≤ C₂ * ‖u - u'‖ := by
      intro z hz
      rw [(hψ_hasFDeriv z hz).fderiv]
      have hrew : (DG (u, z) - DG (u, 0)) - (DG (u', z) - DG (u', 0)) =
          (DG (u, z) - DG (u', z)) - (DG (u, 0) - DG (u', 0)) := by abel
      rw [hrew]
      have h1 := hbase_lip u hu u' hu' z hz
      have h2 := hbase_lip u hu u' hu' 0 (Metric.mem_ball_self hR)
      calc ‖(DG (u, z) - DG (u', z)) - (DG (u, 0) - DG (u', 0))‖
          ≤ ‖DG (u, z) - DG (u', z)‖ + ‖DG (u, 0) - DG (u', 0)‖ := norm_sub_le _ _
        _ ≤ M₁ * ‖u - u'‖ + M₁ * ‖u - u'‖ := add_le_add h1 h2
        _ = C₂ * ‖u - u'‖ := by ring
    have hmvt := (convex_ball (0 : F) R).norm_image_sub_le_of_norm_fderiv_le
      hψ_diff hψ_bound (Metric.mem_ball_self hR) hw
    have hψ_diff_eq : ψ w - ψ 0 =
        (Ghat u w - Ghat u 0 - DG (u, 0) w) - (Ghat u' w - Ghat u' 0 - DG (u', 0) w) := by
      dsimp only [ψ]
      simp only [map_zero, sub_zero]
      abel
    rw [hψ_diff_eq, sub_zero] at hmvt
    exact hmvt

end LocalCoordinateRegularity

section LocalCoordinateBridge

/-- Evaluation of `localBundleCoord` at `extChartAt I x₀ x` in terms of `bundleFiberMap` and the
linear trivializations `e₁`, `e₂`. -/
lemma localBundleCoord_extChartAt_eq {EB H X F : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace H]
    {I : ModelWithCorners ℝ EB H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (x₀ : X) (e₁ e₂ : Trivialization F (π F E))
    [Trivialization.IsLinear ℝ e₁] [Trivialization.IsLinear ℝ e₂]
    (Φ : TotalSpace F E → TotalSpace F E) (g : X → X)
    (hg_cov : ∀ p : TotalSpace F E, (Φ p).proj = g p.proj)
    {x : X} (hx_src : x ∈ (chartAt H x₀).source)
    (hx₁ : x ∈ e₁.baseSet) (hx₂ : g x ∈ e₂.baseSet) (w : F) :
    localBundleCoord I x₀ e₁ e₂ Φ (extChartAt I x₀ x) w =
      e₂.continuousLinearMapAt ℝ (g x) (bundleFiberMap Φ g hg_cov x (e₁.symmL ℝ x w)) := by
  have hx_ext : (extChartAt I x₀).symm (extChartAt I x₀ x) = x :=
    (extChartAt I x₀).left_inv (by simpa using hx_src)
  rw [localBundleCoord_apply, hx_ext, continuousLinearMapAt_bundleFiberMap Φ g hg_cov e₂ hx₂,
    e₁.symmL_apply hx₁]

/-- Evaluation of `fderiv ℝ (localBundleCoord I x₀ e₁ e₂ Φ (extChartAt I x₀ x)) 0` in terms of
`bundleZeroSectionDeriv` and the linear trivializations `e₁`, `e₂`. -/
lemma fderiv_localBundleCoord_extChartAt_zero {EB H X F : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace H]
    {I : ModelWithCorners ℝ EB H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle 2 F E I]
    (x₀ : X) (e₁ e₂ : Trivialization F (π F E))
    [Trivialization.IsLinear ℝ e₁] [Trivialization.IsLinear ℝ e₂]
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    {x : X} (hx_src : x ∈ (chartAt H x₀).source)
    (hx₁ : x ∈ e₁.baseSet) (hx₂ : f x ∈ e₂.baseSet) :
    fderiv ℝ (localBundleCoord I x₀ e₁ e₂ Φ (extChartAt I x₀ x)) 0 =
      (e₂.continuousLinearMapAt ℝ (f x)).comp
        ((bundleZeroSectionDeriv Φ f hf_cov hf_zero x).toContinuousLinearMap.comp
          (e₁.symmL ℝ x)) := by
  have hx_ext : (extChartAt I x₀).symm (extChartAt I x₀ x) = x :=
    (extChartAt I x₀).left_inv (by simpa using hx_src)
  have hfun : localBundleCoord I x₀ e₁ e₂ Φ (extChartAt I x₀ x) =
      fun w : F ↦ (e₂ (Φ ⟨x, e₁.symm x w⟩)).2 := by
    ext w
    rw [localBundleCoord_apply, hx_ext]
  rw [hfun, fderiv_triv_comp_symm_zero Φ f hf_cov hf_zero e₁ e₂ hx₁ hx₂]

end LocalCoordinateBridge

end Papers.arxiv_2607_26603
