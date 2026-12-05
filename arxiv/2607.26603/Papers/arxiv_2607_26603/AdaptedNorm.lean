module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_26603.Defs

/-!
# Adapted Splitting Norms and Uniform Equivalence on Vector Bundles

This module establishes the bundle norm constructions and uniform equivalence results of
Section 2 (and Remark 1 / Section 1 two-sided bounds) of `arXiv:2607.26603` (inside
`namespace Papers.arxiv_2607_26603`):

- Local and finite-cover uniform equivalence between any continuous bundle norm and the model
  fiber norm (`exists_norm_bounds_of_isCompact_subset`,
  `exists_uniform_local_equiv_of_isContinuousBundleNorm`, `exists_bundleTrivCover_norm_bounds`),
  plus local ratio stability (`exists_nhds_bundleNorm_ratio_lt`) and global uniform equivalence of
  any two continuous bundle norms over a compact Hausdorff base
  (`IsContinuousBundleNorm.isUniformlyEquivBundleNorms`).
- Intermediate splitting norm `splitMaxNorm`, preserving continuity, norm axioms, max-splitting, and
  uniform equivalence.
- Adapted bundle norm `adaptedNorm` and the existence of a continuous adapted splitting norm
  uniformly equivalent to the Riemannian fiber norm on any hyperbolic vector bundle automorphism
  over a compact Hausdorff base (`IsHyperbolicBundleAuto.exists_adaptedBundleNorm`).
- Existence of uniform two-sided fiberwise bounds `exists_hasTwoSidedBundleBounds` (repaired form
  of the unnumbered display at line 208).

## Main declarations

- `exists_norm_bounds_of_isCompact_subset`, `exists_uniform_local_equiv_symmL`,
  `exists_uniform_local_equiv_of_isContinuousBundleNorm`, `exists_bundleTrivCover_norm_bounds`,
  `exists_nhds_bundleNorm_ratio_lt`, `IsContinuousBundleNorm.isUniformlyEquivBundleNorms`
- `splitMaxNorm`, `isBundleNorm_splitMaxNorm`, `isContinuousBundleNorm_splitMaxNorm`,
  `isMaxSplittingNorm_splitMaxNorm`, `isUniformlyEquivBundleNorms_splitMaxNorm`
- `adaptedNorm`, `isBundleNorm_adaptedNorm`, `isContinuousBundleNorm_adaptedNorm`,
  `isMaxSplittingNorm_adaptedNorm`, `isUniformlyEquivBundleNorms_adaptedNorm`,
  `isAdaptedBundleNorm_adaptedNorm`, `IsHyperbolicBundleAutoWith.isAdaptedBundleNorm_adaptedNorm`,
  `IsHyperbolicBundleAutoWith.exists_adaptedBundleNorm`,
  `IsHyperbolicBundleAuto.exists_adaptedBundleNorm`
- `exists_hasTwoSidedBundleBounds`

## Source correspondence

- Remark 1 (`arXiv:2607.26603`, lines 262–274): `exists_nhds_bundleNorm_ratio_lt`.
- Section 2, Lemma 2.1 (`lm-unif.-equia.-norm`, lines 326–332 & 411–421):
  `exists_norm_bounds_of_isCompact_subset`, `exists_uniform_local_equiv_of_isContinuousBundleNorm`,
  `exists_bundleTrivCover_norm_bounds`.
- Section 2, Proposition 2.1 (lines 300–409): `splitMaxNorm`, `adaptedNorm`, and
  `IsHyperbolicBundleAuto.exists_adaptedBundleNorm`.
- Section 1, repaired two-sided bounds (lines 207–212): `exists_hasTwoSidedBundleBounds`.

## Formalization Notes

- Section 1, line 208 in `arXiv:2607.26603` writes `0 < ℓ ≤ sup_x ‖A_x‖ ≤ L < ∞`;
  `exists_hasTwoSidedBundleBounds` proves the repaired two-sided fiberwise norm bound
  `HasTwoSidedBundleBounds` required in the subsequent contraction and Hölder arguments.
-/

@[expose] public section

open Bundle Function Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2607_26603

section LocalNormEquivalence

variable {X F : Type*} {E : X → Type*}

private lemma continuousOn_bundleNorm_symmL
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    ContinuousOn (fun p : X × F ↦ nrm p.1 (e.symmL ℝ p.1 p.2)) (e.baseSet ×ˢ Set.univ) := by
  have hc : ContinuousOn (fun p : X × F ↦ nrm p.1 (e.symm p.1 p.2)) (e.baseSet ×ˢ Set.univ) :=
    (isContinuousBundleNorm_iff.mp hnrm).2.comp_continuousOn e.continuousOn_symm
  refine hc.congr fun p hp ↦ ?_
  rw [e.symmL_apply hp.1 p.2]

private lemma bundleNorm_bounds_of_sphere
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    {nrm : ∀ x, E x → ℝ} (hnrm : IsBundleNorm nrm) {x : X} (T : F →ₗ[ℝ] E x)
    {c₁ c₂ : ℝ}
    (hsphere : ∀ u ∈ Metric.sphere (0 : F) 1, c₁ ≤ nrm x (T u) ∧ nrm x (T u) ≤ c₂)
    (v : F) :
    c₁ * ‖v‖ ≤ nrm x (T v) ∧ nrm x (T v) ≤ c₂ * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp [hnrm.zero x]
  · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : F := ‖v‖⁻¹ • v
    have hu : u ∈ Metric.sphere (0 : F) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hv0.ne']
    have hvu : v = ‖v‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hv0.ne']
    have hT : nrm x (T v) = ‖v‖ * nrm x (T u) := by
      conv_lhs => rw [hvu]
      rw [map_smul, hnrm.smul, abs_of_nonneg hv0.le]
    have hsu := hsphere u hu
    rw [hT]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma bundleNorm_scale_ineq
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    {nrm₁ nrm₂ : ∀ x, E x → ℝ} (hnrm₁ : IsBundleNorm nrm₁) (hnrm₂ : IsBundleNorm nrm₂)
    {x₁ x₂ : X} (T₁ : F →ₗ[ℝ] E x₁) (T₂ : F →ₗ[ℝ] E x₂) {c : ℝ}
    (hsphere : ∀ u ∈ Metric.sphere (0 : F) 1, nrm₁ x₁ (T₁ u) ≤ c * nrm₂ x₂ (T₂ u))
    (v : F) :
    nrm₁ x₁ (T₁ v) ≤ c * nrm₂ x₂ (T₂ v) := by
  by_cases hv : v = 0
  · subst hv
    simp [hnrm₁.zero x₁, hnrm₂.zero x₂]
  · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : F := ‖v‖⁻¹ • v
    have hu : u ∈ Metric.sphere (0 : F) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hv0.ne']
    have hvu : v = ‖v‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hv0.ne']
    have hT₁ : nrm₁ x₁ (T₁ v) = ‖v‖ * nrm₁ x₁ (T₁ u) := by
      conv_lhs => rw [hvu]
      rw [map_smul, hnrm₁.smul, abs_of_nonneg hv0.le]
    have hT₂ : nrm₂ x₂ (T₂ v) = ‖v‖ * nrm₂ x₂ (T₂ u) := by
      conv_lhs => rw [hvu]
      rw [map_smul, hnrm₂.smul, abs_of_nonneg hv0.le]
    rw [hT₁, hT₂]
    have hsu := hsphere u hu
    nlinarith

/-- Local uniform equivalence of a continuous bundle norm with the model fiber norm over a
compact subset of a linear trivialization's base set. -/
theorem exists_norm_bounds_of_isCompact_subset
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {K : Set X} (hK : IsCompact K) (hKe : K ⊆ e.baseSet) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ y ∈ K, ∀ v : F, C₁ * ‖v‖ ≤ nrm y (e.symmL ℝ y v) ∧ nrm y (e.symmL ℝ y v) ≤ C₂ * ‖v‖ := by
  by_cases hK_ne : K.Nonempty
  · rcases subsingleton_or_nontrivial F with hF | hF
    · refine ⟨1, 1, one_pos, one_pos, fun y _ v ↦ ?_⟩
      have hv : v = 0 := Subsingleton.elim v 0
      subst hv
      simp [(isContinuousBundleNorm_iff.mp hnrm).1.zero y]
    · have hS_ne : (Metric.sphere (0 : F) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      have hprod_ne : (K ×ˢ Metric.sphere (0 : F) 1).Nonempty := hK_ne.prod hS_ne
      have hprod_c : IsCompact (K ×ˢ Metric.sphere (0 : F) 1) :=
        hK.prod (isCompact_sphere (0 : F) 1)
      have hcont : ContinuousOn (fun p : X × F ↦ nrm p.1 (e.symmL ℝ p.1 p.2))
          (K ×ˢ Metric.sphere (0 : F) 1) :=
        (continuousOn_bundleNorm_symmL hnrm e).mono (Set.prod_mono hKe (Set.subset_univ _))
      obtain ⟨p₁, hp₁, hmin⟩ := hprod_c.exists_isMinOn hprod_ne hcont
      obtain ⟨p₂, hp₂, hmax⟩ := hprod_c.exists_isMaxOn hprod_ne hcont
      have hp₁_u_ne : p₁.2 ≠ 0 := by
        intro h0
        have := hp₁.2
        simp [h0] at this
      have hp₁_symm_ne : e.symmL ℝ p₁.1 p₁.2 ≠ 0 := by
        intro h0
        have h := e.continuousLinearMapAt_symmL (R := ℝ) (hKe hp₁.1) p₁.2
        rw [h0, map_zero] at h
        exact hp₁_u_ne h.symm
      have hC₁ : 0 < nrm p₁.1 (e.symmL ℝ p₁.1 p₁.2) :=
        (isContinuousBundleNorm_iff.mp hnrm).1.pos_of_ne_zero hp₁_symm_ne
      have hC₁₂ : nrm p₁.1 (e.symmL ℝ p₁.1 p₁.2) ≤ nrm p₂.1 (e.symmL ℝ p₂.1 p₂.2) :=
        hmin hp₂
      refine ⟨nrm p₁.1 (e.symmL ℝ p₁.1 p₁.2), nrm p₂.1 (e.symmL ℝ p₂.1 p₂.2),
        hC₁, hC₁.trans_le hC₁₂, fun y hy v ↦ ?_⟩
      exact bundleNorm_bounds_of_sphere (isContinuousBundleNorm_iff.mp hnrm).1
        (e.symmL ℝ y : F →L[ℝ] E y).toLinearMap
        (fun u hu ↦ ⟨hmin (Set.mk_mem_prod hy hu), hmax (Set.mk_mem_prod hy hu)⟩) v
  · refine ⟨1, 1, one_pos, one_pos, fun y hy _ ↦ absurd ⟨y, hy⟩ hK_ne⟩

/-- Uniform local equivalence of a continuous bundle norm over a compact metric base with the
model fiber norm, formulated with preferred atlas trivializations and `symmL`. -/
theorem exists_uniform_local_equiv_symmL
    [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {nrm : ∀ x, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ x : X, ∃ a : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        V ⊆ (trivializationAt F E a).baseSet ∧
        ∀ y ∈ V, ∀ v : F,
          C₁ * ‖v‖ ≤ nrm y ((trivializationAt F E a).symmL ℝ y v) ∧
            nrm y ((trivializationAt F E a).symmL ℝ y v) ≤ C₂ * ‖v‖ := by
  have hloc : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ (trivializationAt F E x).baseSet ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ y ∈ V, ∀ v : F,
          c₁ * ‖v‖ ≤ nrm y ((trivializationAt F E x).symmL ℝ y v) ∧
            nrm y ((trivializationAt F E x).symmL ℝ y v) ≤ c₂ * ‖v‖ := by
    intro x
    let e := trivializationAt F E x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_baseSet x hx
    have hKsub : Metric.closedBall x (r / 2) ⊆ e.baseSet :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := exists_norm_bounds_of_isCompact_subset hnrm e
      Metric.isClosed_closedBall.isCompact hKsub
    refine ⟨Metric.ball x (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr),
      Metric.ball_subset_closedBall.trans hKsub, c₁, c₂, hc₁, hc₂, ?_⟩
    exact fun y hy v ↦ hbd y (Metric.ball_subset_closedBall hy) v
  choose V hV_open hxV hV_sub c₁ c₂ hc₁ hc₂ hV_bd using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hxV x⟩
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · refine ⟨1, 1, one_pos, one_pos, fun x ↦ ?_⟩
    have hx : x ∈ (∅ : Set X) := by simpa using ht (Set.mem_univ x)
    exact False.elim hx
  · refine ⟨t.inf' ht_ne c₁, t.sup' ht_ne c₂, (Finset.lt_inf'_iff ht_ne).mpr fun a _ ↦ hc₁ a, ?_,
      fun x ↦ ?_⟩
    · obtain ⟨a, ha⟩ := ht_ne
      exact (hc₂ a).trans_le (Finset.le_sup' c₂ ha)
    · have hx_mem := ht (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hx_mem
      obtain ⟨a, ha, hxa⟩ := hx_mem
      refine ⟨a, V a, hV_open a, hxa, hV_sub a, fun y hy v ↦ ?_⟩
      have hbd := hV_bd a y hy v
      constructor
      · calc
          t.inf' ht_ne c₁ * ‖v‖ ≤ c₁ a * ‖v‖ :=
            mul_le_mul_of_nonneg_right (Finset.inf'_le c₁ ha) (norm_nonneg v)
          _ ≤ nrm y ((trivializationAt F E a).symmL ℝ y v) := hbd.1
      · calc
          nrm y ((trivializationAt F E a).symmL ℝ y v) ≤ c₂ a * ‖v‖ := hbd.2
          _ ≤ t.sup' ht_ne c₂ * ‖v‖ :=
            mul_le_mul_of_nonneg_right (Finset.le_sup' c₂ ha) (norm_nonneg v)

/-- Uniform local equivalence of a continuous bundle norm over a compact metric base with the
model fiber norm. -/
theorem exists_uniform_local_equiv_of_isContinuousBundleNorm
    [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {nrm : ∀ x, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ x : X, ∃ e : Trivialization F (π F E), MemTrivializationAtlas e ∧ e.IsLinear ℝ ∧
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ e.baseSet ∧
          ∀ y ∈ V, ∀ v : F,
            C₁ * ‖v‖ ≤ nrm y (e.symm y v) ∧ nrm y (e.symm y v) ≤ C₂ * ‖v‖ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hloc⟩ := exists_uniform_local_equiv_symmL hnrm
  refine ⟨C₁, C₂, hC₁, hC₂, fun x ↦ ?_⟩
  obtain ⟨a, V, hV_open, hxV, hV_sub, hbd⟩ := hloc x
  refine ⟨trivializationAt F E a, inferInstance, inferInstance, V, hV_open, hxV, hV_sub,
    fun y hy v ↦ ?_⟩
  have hy_bd := hbd y hy v
  rwa [(trivializationAt F E a).symmL_apply (hV_sub hy) v] at hy_bd

/-- Uniform equivalence of a continuous bundle norm with the model fiber norm across a finite
family of linear trivializations and compact subsets of their base sets. -/
theorem exists_bundleTrivCover_norm_bounds
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    {ι : Type*} [Finite ι] (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (K : ι → Set X) (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).baseSet) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ i (x : X), x ∈ K i → ∀ v : F,
        C₁ * ‖v‖ ≤ nrm x ((e i).symmL ℝ x v) ∧ nrm x ((e i).symmL ℝ x v) ≤ C₂ * ‖v‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, 1, one_pos, one_pos, fun i ↦ (IsEmpty.elim hι i)⟩
  · let _ := Fintype.ofFinite ι
    choose c₁ c₂ hc₁ hc₂ hbd using fun i : ι ↦
      exists_norm_bounds_of_isCompact_subset hnrm (e i) (hK i).1 (hK i).2
    refine ⟨Finset.univ.inf' Finset.univ_nonempty c₁, Finset.univ.sup' Finset.univ_nonempty c₂,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hc₁ i, ?_, fun i x hx v ↦ ?_⟩
    · obtain ⟨i₀⟩ := hι
      exact (hc₂ i₀).trans_le (Finset.le_sup' c₂ (Finset.mem_univ i₀))
    · have hi := hbd i x hx v
      constructor
      · calc
          Finset.univ.inf' Finset.univ_nonempty c₁ * ‖v‖ ≤ c₁ i * ‖v‖ :=
            mul_le_mul_of_nonneg_right (Finset.inf'_le c₁ (Finset.mem_univ i)) (norm_nonneg v)
          _ ≤ nrm x ((e i).symmL ℝ x v) := hi.1
      · calc
          nrm x ((e i).symmL ℝ x v) ≤ c₂ i * ‖v‖ := hi.2
          _ ≤ Finset.univ.sup' Finset.univ_nonempty c₂ * ‖v‖ :=
            mul_le_mul_of_nonneg_right (Finset.le_sup' c₂ (Finset.mem_univ i)) (norm_nonneg v)

/-- Local ratio stability of a continuous bundle norm in a linear trivialization around a base
point `x₀`: on a sufficiently small open neighborhood `U ⊆ e.baseSet` of `x₀`, the fiber norms at
`x ∈ U` and `x₀` remain within multiplicative factors `1 ± ε`. -/
theorem exists_nhds_bundleNorm_ratio_lt
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x₀ : X} (hx₀ : x₀ ∈ e.baseSet) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.baseSet ∧
      ∀ x ∈ U, ∀ v : F,
        (1 - ε) * nrm x (e.symmL ℝ x v) ≤ nrm x₀ (e.symmL ℝ x₀ v) ∧
          nrm x₀ (e.symmL ℝ x₀ v) ≤ (1 + ε) * nrm x (e.symmL ℝ x v) := by
  let S₀ : Set (X × F) := e.baseSet ×ˢ Set.univ
  have hS₀_open : IsOpen S₀ := e.open_baseSet.prod isOpen_univ
  let φ : X × F → ℝ := fun p ↦ nrm p.1 (e.symmL ℝ p.1 p.2)
  have hφ : ContinuousOn φ S₀ := continuousOn_bundleNorm_symmL hnrm e
  have hφ₀ : Continuous (fun p : X × F ↦ φ (x₀, p.2)) := by
    have hm : MapsTo (fun p : X × F ↦ (x₀, p.2)) Set.univ S₀ := fun p _ ↦ ⟨hx₀, Set.mem_univ _⟩
    exact continuousOn_univ.mp (hφ.comp (continuous_const.prodMk continuous_snd).continuousOn hm)
  let W₁ : Set (X × F) :=
    S₀ ∩ (fun p : X × F ↦ (φ p, φ (x₀, p.2) / (1 - ε))) ⁻¹' {q : ℝ × ℝ | q.1 < q.2}
  let W₂ : Set (X × F) :=
    S₀ ∩ (fun p : X × F ↦ (φ (x₀, p.2), (1 + ε) * φ p)) ⁻¹' {q : ℝ × ℝ | q.1 < q.2}
  have hW₁_open : IsOpen W₁ :=
    (hφ.prodMk (hφ₀.continuousOn.div_const (1 - ε))).isOpen_inter_preimage hS₀_open
      (isOpen_lt continuous_fst continuous_snd)
  have hW₂_open : IsOpen W₂ :=
    (hφ₀.continuousOn.prodMk (continuousOn_const.mul hφ)).isOpen_inter_preimage hS₀_open
      (isOpen_lt continuous_fst continuous_snd)
  have hW_sub : ({x₀} : Set X) ×ˢ Metric.sphere (0 : F) 1 ⊆ W₁ ∩ W₂ := by
    rintro ⟨x, u⟩ ⟨rfl, hu⟩
    have hu_ne : u ≠ 0 := by
      intro h0
      simp [h0] at hu
    have hsymm_ne : e.symmL ℝ x u ≠ 0 := by
      intro h0
      have h := e.continuousLinearMapAt_symmL (R := ℝ) hx₀ u
      rw [h0, map_zero] at h
      exact hu_ne h.symm
    have hpos : 0 < φ (x, u) := (isContinuousBundleNorm_iff.mp hnrm).1.pos_of_ne_zero hsymm_ne
    have h1m : 0 < 1 - ε := sub_pos.mpr hε1
    refine ⟨⟨⟨hx₀, Set.mem_univ _⟩, ?_⟩, ⟨⟨hx₀, Set.mem_univ _⟩, ?_⟩⟩
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      dsimp only [φ]
      rw [lt_div_iff₀ h1m]
      nlinarith
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      dsimp only [φ]
      nlinarith
  obtain ⟨U₁, V₁, hU₁_open, _, hx₀U₁, hSV₁, hUV₁⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : F) 1)
      (hW₁_open.inter hW₂_open) hW_sub
  refine ⟨U₁ ∩ e.baseSet, hU₁_open.inter e.open_baseSet, ⟨hx₀U₁ rfl, hx₀⟩,
    Set.inter_subset_right, fun x ⟨hxU₁, _⟩ v ↦ ?_⟩
  have hnrm_ax := (isContinuousBundleNorm_iff.mp hnrm).1
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  constructor
  · have hscaled := bundleNorm_scale_ineq hnrm_ax hnrm_ax
      (e.symmL ℝ x : F →L[ℝ] E x).toLinearMap (e.symmL ℝ x₀ : F →L[ℝ] E x₀).toLinearMap
      (c := (1 - ε)⁻¹) (fun u hu ↦ ?_) v
    · rw [inv_mul_eq_div, le_div_iff₀' h1m] at hscaled
      exact hscaled
    · have hw := (hUV₁ (Set.mk_mem_prod hxU₁ (hSV₁ hu))).1.2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hw
      rw [← div_eq_inv_mul]
      exact hw.le
  · refine bundleNorm_scale_ineq hnrm_ax hnrm_ax (e.symmL ℝ x₀ : F →L[ℝ] E x₀).toLinearMap
      (e.symmL ℝ x : F →L[ℝ] E x).toLinearMap (c := 1 + ε) ?_ v
    intro u hu
    have hw := (hUV₁ (Set.mk_mem_prod hxU₁ (hSV₁ hu))).2.2
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hw
    exact hw.le

/-- Any two continuous bundle norms on a finite-rank vector bundle over a compact Hausdorff base
are uniformly equivalent. -/
theorem IsContinuousBundleNorm.isUniformlyEquivBundleNorms
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {nrm₁ nrm₂ : ∀ x, E x → ℝ}
    (hnrm₁ : IsContinuousBundleNorm F E nrm₁) (hnrm₂ : IsContinuousBundleNorm F E nrm₂) :
    IsUniformlyEquivBundleNorms E nrm₁ nrm₂ := by
  have hloc : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      ∀ y ∈ V, ∀ w : E y, r₁ * nrm₁ y w ≤ nrm₂ y w ∧ nrm₂ y w ≤ r₂ * nrm₁ y w := by
    intro x
    let e := trivializationAt F E x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
    obtain ⟨K, hK_nhds, hK_closed, hK_sub⟩ :=
      exists_mem_nhds_isClosed_subset (e.open_baseSet.mem_nhds hx)
    have hK_comp : IsCompact K := hK_closed.isCompact
    obtain ⟨a₁, a₂, ha₁, ha₂, hbd₁⟩ := exists_norm_bounds_of_isCompact_subset hnrm₁ e hK_comp hK_sub
    obtain ⟨b₁, b₂, hb₁, hb₂, hbd₂⟩ := exists_norm_bounds_of_isCompact_subset hnrm₂ e hK_comp hK_sub
    refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hK_nhds,
      b₁ / a₂, b₂ / a₁, div_pos hb₁ ha₂, div_pos hb₂ ha₁, fun y hy w ↦ ?_⟩
    have hyK : y ∈ K := interior_subset hy
    have hy_base : y ∈ e.baseSet := hK_sub hyK
    let u : F := e.continuousLinearMapAt ℝ y w
    have hu : e.symmL ℝ y u = w := e.symmL_continuousLinearMapAt (R := ℝ) hy_base w
    have h₁ := hbd₁ y hyK u
    have h₂ := hbd₂ y hyK u
    rw [hu] at h₁ h₂
    constructor
    · calc
        (b₁ / a₂) * nrm₁ y w ≤ (b₁ / a₂) * (a₂ * ‖u‖) :=
          mul_le_mul_of_nonneg_left h₁.2 (div_pos hb₁ ha₂).le
        _ = b₁ * ‖u‖ := by field_simp
        _ ≤ nrm₂ y w := h₂.1
    · calc
        nrm₂ y w ≤ b₂ * ‖u‖ := h₂.2
        _ = (b₂ / a₁) * (a₁ * ‖u‖) := by field_simp
        _ ≤ (b₂ / a₁) * nrm₁ y w := mul_le_mul_of_nonneg_left h₁.1 (div_pos hb₂ ha₁).le
  choose V hV_open hxV r₁ r₂ hr₁ hr₂ hV_bd using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hxV x⟩
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · refine ⟨1, 1, one_pos, one_pos, fun x ↦ ?_⟩
    have hx : x ∈ (∅ : Set X) := by simpa using ht (Set.mem_univ x)
    exact False.elim hx
  · refine ⟨t.inf' ht_ne r₁, t.sup' ht_ne r₂, (Finset.lt_inf'_iff ht_ne).mpr fun a _ ↦ hr₁ a, ?_,
      fun x w ↦ ?_⟩
    · obtain ⟨a, ha⟩ := ht_ne
      exact (hr₂ a).trans_le (Finset.le_sup' r₂ ha)
    · have hx_mem := ht (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hx_mem
      obtain ⟨a, ha, hxa⟩ := hx_mem
      have hbd := hV_bd a x hxa w
      have hn1 : 0 ≤ nrm₁ x w := (isContinuousBundleNorm_iff.mp hnrm₁).1.nonneg x w
      constructor
      · exact (mul_le_mul_of_nonneg_right (Finset.inf'_le r₁ ha) hn1).trans hbd.1
      · exact hbd.2.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' r₂ ha) hn1)

end LocalNormEquivalence

section BundleContinuityHelpers

variable {X F : Type*} {E : X → Type*}

private lemma isContinuousBundleMap_sub
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {Φ Ψ : ∀ x : X, E x → E x}
    (hΦ : IsContinuousBundleMap F E id (fun x v ↦ Φ x v))
    (hΨ : IsContinuousBundleMap F E id (fun x v ↦ Ψ x v)) :
    IsContinuousBundleMap F E id (fun x v ↦ Φ x v - Ψ x v) := by
  rw [isContinuousBundleMap_iff] at hΦ hΨ ⊢
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj F E).continuousAt, ?_⟩
  let e := trivializationAt F E p₀.proj
  have hp₀ : p₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E p₀.proj
  have hΦ_at : ContinuousAt (fun p : TotalSpace F E ↦ (e ⟨p.proj, Φ p.proj p.2⟩).2) p₀ :=
    ((e.continuousAt (e.mem_source.mpr (by simpa using hp₀))).comp hΦ.continuousAt).snd
  have hΨ_at : ContinuousAt (fun p : TotalSpace F E ↦ (e ⟨p.proj, Ψ p.proj p.2⟩).2) p₀ :=
    ((e.continuousAt (e.mem_source.mpr (by simpa using hp₀))).comp hΨ.continuousAt).snd
  refine (hΦ_at.sub hΨ_at).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds hp₀)] with p hp
  change (e ⟨p.proj, Φ p.proj p.2 - Ψ p.proj p.2⟩).2 =
    (e ⟨p.proj, Φ p.proj p.2⟩).2 - (e ⟨p.proj, Ψ p.proj p.2⟩).2
  exact (e.linearEquivAt ℝ p.proj hp).map_sub (Φ p.proj p.2) (Ψ p.proj p.2)

private lemma isContinuousBundleMap_id :
    ∀ [TopologicalSpace (TotalSpace F E)],
      IsContinuousBundleMap F E id (fun _ v ↦ v) := by
  intro _
  rw [isContinuousBundleMap_iff]
  exact continuous_id

private lemma isContinuousBundleMap_bundleFwdIter
    [TopologicalSpace X] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v)) (n : ℕ) :
    IsContinuousBundleMap F E (f^[n]) (fun x v ↦ bundleFwdIter f A n x v) := by
  rw [isContinuousBundleMap_iff] at hA ⊢
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.comp hA

private lemma isContinuousBundleMap_bundleBwdIter
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v)) (n : ℕ) :
    IsContinuousBundleMap F E (f.symm^[n]) (fun x v ↦ bundleBwdIter f A n x v) := by
  have hinv : Continuous (fun p : TotalSpace F E ↦
      TotalSpace.mk' F (f.symm p.proj) (bundleInvStep f A p.proj p.2)) :=
    (isContinuousBundleMap_iff).mp (continuous_bundleInvStep f A hA)
  rw [isContinuousBundleMap_iff]
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.comp hinv

end BundleContinuityHelpers

section SplitMaxNorm

variable {X F : Type*} {E : X → Type*}

/-- Intermediate splitting norm `max (nrm₀ x (P x v)) (nrm₀ x (v - P x v))` induced by a
projection family `P` and baseline bundle norm `nrm₀`. -/
def splitMaxNorm [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (P : ∀ x : X, E x →L[ℝ] E x) (nrm₀ : ∀ x : X, E x → ℝ) (x : X) (v : E x) : ℝ :=
  max (nrm₀ x (P x v)) (nrm₀ x (v - P x v))

lemma splitMaxNorm_def [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (P : ∀ x : X, E x →L[ℝ] E x) (nrm₀ : ∀ x : X, E x → ℝ) :
    splitMaxNorm P nrm₀ = fun x v ↦ max (nrm₀ x (P x v)) (nrm₀ x (v - P x v)) :=
  rfl

@[simp, grind =]
lemma splitMaxNorm_apply [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (P : ∀ x : X, E x →L[ℝ] E x) (nrm₀ : ∀ x : X, E x → ℝ)
    (x : X) (v : E x) :
    splitMaxNorm P nrm₀ x v = max (nrm₀ x (P x v)) (nrm₀ x (v - P x v)) :=
  rfl

lemma splitMaxNorm_eq_max [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (P : ∀ x : X, E x →L[ℝ] E x) (nrm₀ : ∀ x : X, E x → ℝ)
    (x : X) (v : E x) :
    splitMaxNorm P nrm₀ x v = max (nrm₀ x (P x v)) (nrm₀ x (v - P x v)) :=
  rfl

lemma half_mul_le_splitMaxNorm [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (P : ∀ x : X, E x →L[ℝ] E x)
    {nrm₀ : ∀ x : X, E x → ℝ} (hnrm₀ : IsBundleNorm nrm₀) (x : X) (v : E x) :
    (1 / 2 : ℝ) * nrm₀ x v ≤ splitMaxNorm P nrm₀ x v := by
  have hadd : nrm₀ x v ≤ nrm₀ x (P x v) + nrm₀ x (v - P x v) := by
    have h := hnrm₀.add_le x (P x v) (v - P x v)
    rwa [add_sub_cancel] at h
  have h1 : nrm₀ x (P x v) ≤ splitMaxNorm P nrm₀ x v := le_max_left _ _
  have h2 : nrm₀ x (v - P x v) ≤ splitMaxNorm P nrm₀ x v := le_max_right _ _
  linarith

/-- The intermediate splitting norm `splitMaxNorm P nrm₀` is a fiberwise bundle norm whenever
`nrm₀` is. -/
theorem isBundleNorm_splitMaxNorm [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (P : ∀ x : X, E x →L[ℝ] E x)
    {nrm₀ : ∀ x : X, E x → ℝ} (hnrm₀ : IsBundleNorm nrm₀) :
    IsBundleNorm (splitMaxNorm P nrm₀) := by
  rw [isBundleNorm_iff]
  refine ⟨fun x v ↦ le_max_of_le_left (hnrm₀.nonneg x (P x v)), fun x v hv ↦ ?_,
    fun x c v ↦ ?_, fun x u v ↦ ?_⟩
  · have hP0 : nrm₀ x (P x v) = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq hv) (hnrm₀.nonneg x _)
    have hQ0 : nrm₀ x (v - P x v) = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq hv) (hnrm₀.nonneg x _)
    have h1 : P x v = 0 := hnrm₀.eq_zero_of_map_eq_zero hP0
    have h2 : v - P x v = 0 := hnrm₀.eq_zero_of_map_eq_zero hQ0
    rw [h1, sub_zero] at h2
    exact h2
  · simp only [splitMaxNorm_apply, map_smul, ← smul_sub, hnrm₀.smul]
    exact (mul_max_of_nonneg _ _ (abs_nonneg c)).symm
  · simp only [splitMaxNorm_apply, map_add]
    have hsub : u + v - (P x u + P x v) = (u - P x u) + (v - P x v) := by abel
    rw [hsub]
    exact max_le
      ((hnrm₀.add_le x _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hnrm₀.add_le x _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- The intermediate splitting norm `splitMaxNorm P nrm₀` is a continuous bundle norm whenever
`nrm₀` is continuous and `P` is continuous on the total space. -/
theorem isContinuousBundleNorm_splitMaxNorm [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {P : ∀ x : X, E x →L[ℝ] E x} {nrm₀ : ∀ x : X, E x → ℝ}
    (hnrm₀ : IsContinuousBundleNorm F E nrm₀)
    (hP : IsContinuousBundleMap F E id (fun x v ↦ P x v)) :
    IsContinuousBundleNorm F E (splitMaxNorm P nrm₀) := by
  rw [isContinuousBundleNorm_iff]
  refine ⟨isBundleNorm_splitMaxNorm P (isContinuousBundleNorm_iff.mp hnrm₀).1, ?_⟩
  have hnrm_cont : Continuous (fun p : TotalSpace F E ↦ nrm₀ p.proj p.2) :=
    (isContinuousBundleNorm_iff.mp hnrm₀).2
  have hP_cont : Continuous (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (P p.proj p.2)) :=
    (isContinuousBundleMap_iff).mp hP
  have hQ_cont : Continuous (fun p : TotalSpace F E ↦
      TotalSpace.mk' F p.proj (p.2 - P p.proj p.2)) :=
    (isContinuousBundleMap_iff).mp (isContinuousBundleMap_sub isContinuousBundleMap_id hP)
  exact (hnrm_cont.comp hP_cont).max (hnrm_cont.comp hQ_cont)

/-- When `P` is fiberwise idempotent and `nrm₀` is a bundle norm, `splitMaxNorm P nrm₀` satisfies
the max-splitting identity. -/
theorem isMaxSplittingNorm_splitMaxNorm [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm₀ : ∀ x : X, E x → ℝ} (hnrm₀ : IsBundleNorm nrm₀)
    (hP : ∀ x : X, IsIdempotentElem (P x)) :
    IsMaxSplittingNorm P (splitMaxNorm P nrm₀) := by
  rw [isMaxSplittingNorm_iff]
  intro x v
  have hPP : P x (P x v) = P x v := DFunLike.congr_fun (hP x).eq v
  have hPQ : P x (v - P x v) = 0 := by rw [map_sub, hPP, sub_self]
  have h1 : splitMaxNorm P nrm₀ x (P x v) = nrm₀ x (P x v) := by
    rw [splitMaxNorm_apply, hPP, sub_self, hnrm₀.zero x]
    exact max_eq_left (hnrm₀.nonneg x _)
  have h2 : splitMaxNorm P nrm₀ x (v - P x v) = nrm₀ x (v - P x v) := by
    rw [splitMaxNorm_apply, hPQ, sub_zero, hnrm₀.zero x]
    exact max_eq_right (hnrm₀.nonneg x _)
  rw [h1, h2, splitMaxNorm_apply]

/-- Over a compact Hausdorff base, `splitMaxNorm P nrm₀` is uniformly equivalent to `nrm₀` for
any continuous bundle norm `nrm₀` and continuous bundle projection `P`. -/
theorem isUniformlyEquivBundleNorms_splitMaxNorm
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {P : ∀ x : X, E x →L[ℝ] E x} {nrm₀ : ∀ x : X, E x → ℝ}
    (hnrm₀ : IsContinuousBundleNorm F E nrm₀)
    (hP : IsContinuousBundleMap F E id (fun x v ↦ P x v)) :
    IsUniformlyEquivBundleNorms E nrm₀ (splitMaxNorm P nrm₀) :=
  hnrm₀.isUniformlyEquivBundleNorms (isContinuousBundleNorm_splitMaxNorm hnrm₀ hP)

end SplitMaxNorm

section AdaptedNorm

variable {X F : Type*} {E : X → Type*}

/-- Adapted bundle norm built from `N` forward and backward iterates of `A` along the invariant
splitting projection `P`. -/
noncomputable def adaptedNorm [TopologicalSpace X] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (P : ∀ x : X, E x →L[ℝ] E x)
    (nrm₀ : ∀ x : X, E x → ℝ) (N : ℕ) (x : X) (v : E x) : ℝ :=
  max (∑ n ∈ Finset.range N, nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x v)))
    (∑ n ∈ Finset.range N, nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (v - P x v)))

lemma adaptedNorm_def [TopologicalSpace X] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (P : ∀ x : X, E x →L[ℝ] E x)
    (nrm₀ : ∀ x : X, E x → ℝ) (N : ℕ) :
    adaptedNorm f A P nrm₀ N = fun x v ↦
      max (∑ n ∈ Finset.range N, nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x v)))
        (∑ n ∈ Finset.range N, nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (v - P x v))) :=
  rfl

@[simp, grind =]
lemma adaptedNorm_apply [TopologicalSpace X] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (P : ∀ x : X, E x →L[ℝ] E x)
    (nrm₀ : ∀ x : X, E x → ℝ) (N : ℕ) (x : X) (v : E x) :
    adaptedNorm f A P nrm₀ N x v =
      max (∑ n ∈ Finset.range N, nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x v)))
        (∑ n ∈ Finset.range N, nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (v - P x v))) :=
  rfl

/-- On `LinearMap.range (P x)`, `adaptedNorm` reduces to the forward iterate sum. -/
lemma adaptedNorm_of_mem_range [TopologicalSpace X] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm₀ : ∀ x : X, E x → ℝ} (hnrm₀ : IsBundleNorm nrm₀) (N : ℕ)
    {x : X} (hPx : IsIdempotentElem (P x)) {v : E x}
    (hv : v ∈ LinearMap.range (P x : E x →ₗ[ℝ] E x)) :
    adaptedNorm f A P nrm₀ N x v =
      ∑ n ∈ Finset.range N, nrm₀ ((f^[n]) x) (bundleFwdIter f A n x v) := by
  rcases hv with ⟨w, rfl⟩
  have hPP : P x (P x w) = P x w := DFunLike.congr_fun hPx.eq w
  simp only [ContinuousLinearMap.coe_coe, adaptedNorm_apply, hPP, sub_self]
  have hzero : ∑ n ∈ Finset.range N, nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x 0) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [map_zero, hnrm₀.zero]
  rw [hzero]
  exact max_eq_left (Finset.sum_nonneg fun n _ ↦ hnrm₀.nonneg _ _)

/-- On `LinearMap.ker (P x)`, `adaptedNorm` reduces to the backward iterate sum. -/
lemma adaptedNorm_of_mem_ker [TopologicalSpace X] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm₀ : ∀ x : X, E x → ℝ} (hnrm₀ : IsBundleNorm nrm₀) (N : ℕ)
    {x : X} {v : E x} (hv : v ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x)) :
    adaptedNorm f A P nrm₀ N x v =
      ∑ n ∈ Finset.range N, nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x v) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  rw [adaptedNorm_apply, hv, sub_zero]
  have hzero : ∑ n ∈ Finset.range N, nrm₀ ((f^[n]) x) (bundleFwdIter f A n x 0) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [map_zero, hnrm₀.zero]
  rw [hzero]
  exact max_eq_right (Finset.sum_nonneg fun n _ ↦ hnrm₀.nonneg _ _)

/-- For `N ≥ 1`, the intermediate splitting norm is bounded above by `adaptedNorm`. -/
lemma splitMaxNorm_le_adaptedNorm [TopologicalSpace X] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (P : ∀ x : X, E x →L[ℝ] E x)
    {nrm₀ : ∀ x : X, E x → ℝ} (hnrm₀ : IsBundleNorm nrm₀) {N : ℕ} (hN : 1 ≤ N)
    (x : X) (v : E x) :
    splitMaxNorm P nrm₀ x v ≤ adaptedNorm f A P nrm₀ N x v := by
  have h0mem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr hN
  have h1 : nrm₀ x (P x v) ≤
      ∑ n ∈ Finset.range N, nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x v)) :=
    Finset.single_le_sum (f := fun n ↦ nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x v)))
      (fun n _ ↦ hnrm₀.nonneg _ _) h0mem
  have h2 : nrm₀ x (v - P x v) ≤
      ∑ n ∈ Finset.range N, nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (v - P x v)) :=
    Finset.single_le_sum (f := fun n ↦ nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (v - P x v)))
      (fun n _ ↦ hnrm₀.nonneg _ _) h0mem
  exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))

/-- For `N ≥ 1`, `adaptedNorm f A P nrm₀ N` is a fiberwise bundle norm whenever `nrm₀` is. -/
theorem isBundleNorm_adaptedNorm [TopologicalSpace X] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (P : ∀ x : X, E x →L[ℝ] E x)
    {nrm₀ : ∀ x : X, E x → ℝ} (hnrm₀ : IsBundleNorm nrm₀) {N : ℕ} (hN : 1 ≤ N) :
    IsBundleNorm (adaptedNorm f A P nrm₀ N) := by
  rw [isBundleNorm_iff]
  refine ⟨fun x v ↦ le_max_of_le_left (Finset.sum_nonneg fun n _ ↦ hnrm₀.nonneg _ _),
    fun x v hv ↦ ?_, fun x c v ↦ ?_, fun x u v ↦ ?_⟩
  · have hf0 : ∑ n ∈ Finset.range N, nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x v)) = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq hv)
        (Finset.sum_nonneg fun n _ ↦ hnrm₀.nonneg _ _)
    have hb0 :
        ∑ n ∈ Finset.range N, nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (v - P x v)) = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq hv)
        (Finset.sum_nonneg fun n _ ↦ hnrm₀.nonneg _ _)
    have h0mem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr hN
    have hf00 : nrm₀ x (P x v) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        fun n _ ↦ hnrm₀.nonneg ((f^[n]) x) (bundleFwdIter f A n x (P x v))).mp hf0 0 h0mem
    have hb00 : nrm₀ x (v - P x v) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        fun n _ ↦ hnrm₀.nonneg ((f.symm^[n]) x) (bundleBwdIter f A n x (v - P x v))).mp hb0
        0 h0mem
    have hP0 : P x v = 0 := hnrm₀.eq_zero_of_map_eq_zero hf00
    have hQ0 : v - P x v = 0 := hnrm₀.eq_zero_of_map_eq_zero hb00
    rw [hP0, sub_zero] at hQ0
    exact hQ0
  · simp only [adaptedNorm_apply, map_smul, ← smul_sub, hnrm₀.smul, ← Finset.mul_sum]
    exact (mul_max_of_nonneg _ _ (abs_nonneg c)).symm
  · simp only [adaptedNorm_apply, map_add]
    have hsub : u + v - (P x u + P x v) = (u - P x u) + (v - P x v) := by abel
    rw [hsub]
    simp only [map_add]
    refine max_le ?_ ?_
    · calc
        ∑ n ∈ Finset.range N,
            nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x u) + bundleFwdIter f A n x (P x v))
          ≤ ∑ n ∈ Finset.range N,
              (nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x u)) +
                nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x v))) :=
            Finset.sum_le_sum fun n _ ↦ hnrm₀.add_le _ _ _
        _ = (∑ n ∈ Finset.range N, nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x u))) +
              ∑ n ∈ Finset.range N, nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x v)) :=
            Finset.sum_add_distrib
        _ ≤ adaptedNorm f A P nrm₀ N x u + adaptedNorm f A P nrm₀ N x v :=
            add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc
        ∑ n ∈ Finset.range N,
            nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (u - P x u) +
              bundleBwdIter f A n x (v - P x v))
          ≤ ∑ n ∈ Finset.range N,
              (nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (u - P x u)) +
                nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (v - P x v))) :=
            Finset.sum_le_sum fun n _ ↦ hnrm₀.add_le _ _ _
        _ = (∑ n ∈ Finset.range N, nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (u - P x u))) +
              ∑ n ∈ Finset.range N, nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (v - P x v)) :=
            Finset.sum_add_distrib
        _ ≤ adaptedNorm f A P nrm₀ N x u + adaptedNorm f A P nrm₀ N x v :=
            add_le_add (le_max_right _ _) (le_max_right _ _)

/-- For `N ≥ 1`, `adaptedNorm f A P nrm₀ N` is a continuous bundle norm whenever `nrm₀`, `A`, and
`P` are continuous on the total space. -/
theorem isContinuousBundleNorm_adaptedNorm [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (P : ∀ x : X, E x →L[ℝ] E x)
    {nrm₀ : ∀ x : X, E x → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hnrm₀ : IsContinuousBundleNorm F E nrm₀)
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP : IsContinuousBundleMap F E id (fun x v ↦ P x v)) :
    IsContinuousBundleNorm F E (adaptedNorm f A P nrm₀ N) := by
  rw [isContinuousBundleNorm_iff]
  refine ⟨isBundleNorm_adaptedNorm f A P (isContinuousBundleNorm_iff.mp hnrm₀).1 hN, ?_⟩
  have hnrm_cont : Continuous (fun p : TotalSpace F E ↦ nrm₀ p.proj p.2) :=
    (isContinuousBundleNorm_iff.mp hnrm₀).2
  have hP_cont : Continuous (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (P p.proj p.2)) :=
    (isContinuousBundleMap_iff).mp hP
  have hQ_cont : Continuous (fun p : TotalSpace F E ↦
      TotalSpace.mk' F p.proj (p.2 - P p.proj p.2)) :=
    (isContinuousBundleMap_iff).mp (isContinuousBundleMap_sub isContinuousBundleMap_id hP)
  have hfwd_cont : Continuous (fun p : TotalSpace F E ↦
      ∑ n ∈ Finset.range N, nrm₀ ((f^[n]) p.proj) (bundleFwdIter f A n p.proj (P p.proj p.2))) := by
    refine continuous_finsetSum _ fun n _ ↦ ?_
    have hAn : Continuous (fun q : TotalSpace F E ↦
        TotalSpace.mk' F ((f^[n]) q.proj) (bundleFwdIter f A n q.proj q.2)) :=
      (isContinuousBundleMap_iff).mp (isContinuousBundleMap_bundleFwdIter f A hA n)
    exact hnrm_cont.comp (hAn.comp hP_cont)
  have hbwd_cont : Continuous (fun p : TotalSpace F E ↦
      ∑ n ∈ Finset.range N,
        nrm₀ ((f.symm^[n]) p.proj) (bundleBwdIter f A n p.proj (p.2 - P p.proj p.2))) := by
    refine continuous_finsetSum _ fun n _ ↦ ?_
    have hBn : Continuous (fun q : TotalSpace F E ↦
        TotalSpace.mk' F ((f.symm^[n]) q.proj) (bundleBwdIter f A n q.proj q.2)) :=
      (isContinuousBundleMap_iff).mp (isContinuousBundleMap_bundleBwdIter f A hA n)
    exact hnrm_cont.comp (hBn.comp hQ_cont)
  exact hfwd_cont.max hbwd_cont

/-- When `P` is fiberwise idempotent and `nrm₀` is a bundle norm, `adaptedNorm f A P nrm₀ N`
satisfies the max-splitting identity. -/
theorem isMaxSplittingNorm_adaptedNorm [TopologicalSpace X] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (P : ∀ x : X, E x →L[ℝ] E x)
    {nrm₀ : ∀ x : X, E x → ℝ} (hnrm₀ : IsBundleNorm nrm₀)
    (hP : ∀ x : X, IsIdempotentElem (P x)) (N : ℕ) :
    IsMaxSplittingNorm P (adaptedNorm f A P nrm₀ N) := by
  rw [isMaxSplittingNorm_iff]
  intro x v
  have h1 : adaptedNorm f A P nrm₀ N x (P x v) =
      ∑ n ∈ Finset.range N, nrm₀ ((f^[n]) x) (bundleFwdIter f A n x (P x v)) :=
    adaptedNorm_of_mem_range hnrm₀ N (hP x) ⟨v, rfl⟩
  have hQ_ker : v - P x v ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x) := by
    have hPP : P x (P x v) = P x v := DFunLike.congr_fun (hP x).eq v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
  have h2 : adaptedNorm f A P nrm₀ N x (v - P x v) =
      ∑ n ∈ Finset.range N, nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x (v - P x v)) :=
    adaptedNorm_of_mem_ker hnrm₀ N hQ_ker
  rw [h1, h2, adaptedNorm_apply]

/-- Over a compact Hausdorff base, `adaptedNorm f A P nrm₀ N` (`N ≥ 1`) is uniformly equivalent to
`nrm₀` for any continuous bundle norm `nrm₀`, continuous bundle automorphism `A`, and continuous
projection `P`. -/
theorem isUniformlyEquivBundleNorms_adaptedNorm
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (P : ∀ x : X, E x →L[ℝ] E x)
    {nrm₀ : ∀ x : X, E x → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hnrm₀ : IsContinuousBundleNorm F E nrm₀)
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    (hP : IsContinuousBundleMap F E id (fun x v ↦ P x v)) :
    IsUniformlyEquivBundleNorms E nrm₀ (adaptedNorm f A P nrm₀ N) :=
  hnrm₀.isUniformlyEquivBundleNorms (isContinuousBundleNorm_adaptedNorm f A P hN hnrm₀ hA hP)

private lemma adaptedSum_contraction {a : ℕ → ℝ} {C lam : ℝ} {N : ℕ}
    (hC : 0 < C) (hlam0 : 0 < lam) (hN : 1 ≤ N) (hCN : C * lam ^ N < 1)
    (hbd : ∀ n : ℕ, a n ≤ C * lam ^ n * a 0) :
    ∑ n ∈ Finset.range N, a (n + 1) ≤
      (1 - (1 - C * lam ^ N) / (1 + ∑ n ∈ Finset.Ico 1 N, C * lam ^ n)) *
        ∑ n ∈ Finset.range N, a n := by
  let B : ℝ := 1 + ∑ n ∈ Finset.Ico 1 N, C * lam ^ n
  have hB1 : 1 ≤ B :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ mul_nonneg hC.le (pow_nonneg hlam0.le n))
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB1
  have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hupper : ∑ n ∈ Finset.range N, a n ≤ B * a 0 := by
    have hIco : ∑ n ∈ Finset.Ico 1 N, a n ≤ (∑ n ∈ Finset.Ico 1 N, C * lam ^ n) * a 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun n _ ↦ hbd n
    rw [hsplit, Finset.sum_insert (by simp)]
    nlinarith
  have hshift : ∑ n ∈ Finset.range N, a (n + 1) + a 0 = ∑ n ∈ Finset.range N, a n + a N := by
    rw [← Finset.sum_range_succ' a N, Finset.sum_range_succ]
  have hNbd : a N ≤ C * lam ^ N * a 0 := hbd N
  have hBinv : (∑ n ∈ Finset.range N, a n) / B ≤ a 0 :=
    (div_le_iff₀ hB_pos).mpr (by simpa [mul_comm] using hupper)
  have h1CN : 0 < 1 - C * lam ^ N := sub_pos.mpr hCN
  calc
    ∑ n ∈ Finset.range N, a (n + 1)
      = ∑ n ∈ Finset.range N, a n - a 0 + a N := by linarith
    _ ≤ ∑ n ∈ Finset.range N, a n - (1 - C * lam ^ N) * a 0 := by linarith
    _ ≤ ∑ n ∈ Finset.range N, a n -
          (1 - C * lam ^ N) * ((∑ n ∈ Finset.range N, a n) / B) := by nlinarith
    _ = (1 - (1 - C * lam ^ N) / B) * ∑ n ∈ Finset.range N, a n := by ring

/-- Explicit one-step contraction property (1.2)–(1.3) for `adaptedNorm f A P nrm₀ N` when `N ≥ 1`
and `C * lam ^ N < 1`. -/
theorem isAdaptedBundleNorm_adaptedNorm
    [TopologicalSpace X] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) (P : ∀ x : X, E x →L[ℝ] E x)
    {nrm₀ : ∀ x : X, E x → ℝ} (hnrm₀ : IsBundleNorm nrm₀)
    (hP : ∀ x : X, IsIdempotentElem (P x))
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    {C lam : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    {N : ℕ} (hN : 1 ≤ N) (hCN : C * lam ^ N < 1)
    (hfwd : ∀ (x : X) (n : ℕ) (v : E x),
      v ∈ LinearMap.range (P x : E x →ₗ[ℝ] E x) →
        nrm₀ ((f^[n]) x) (bundleFwdIter f A n x v) ≤ C * lam ^ n * nrm₀ x v)
    (hbwd : ∀ (x : X) (n : ℕ) (v : E x),
      v ∈ LinearMap.ker (P x : E x →ₗ[ℝ] E x) →
        nrm₀ ((f.symm^[n]) x) (bundleBwdIter f A n x v) ≤ C * lam ^ n * nrm₀ x v) :
    IsAdaptedBundleNorm f A P (adaptedNorm f A P nrm₀ N)
      (1 - (1 - C * lam ^ N) / (1 + ∑ n ∈ Finset.Ico 1 N, C * lam ^ n)) := by
  let B : ℝ := 1 + ∑ n ∈ Finset.Ico 1 N, C * lam ^ n
  have hB1 : 1 ≤ B :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ mul_nonneg hC.le (pow_nonneg hlam0.le n))
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB1
  have hCN_pos : 0 < C * lam ^ N := mul_pos hC (pow_pos hlam0 N)
  have h1CN_pos : 0 < 1 - C * lam ^ N := sub_pos.mpr hCN
  have hratio_pos : 0 < (1 - C * lam ^ N) / B := div_pos h1CN_pos hB_pos
  have hratio_lt1 : (1 - C * lam ^ N) / B < 1 :=
    (div_lt_one hB_pos).mpr ((sub_lt_self 1 hCN_pos).trans_le hB1)
  rw [isAdaptedBundleNorm_iff]
  refine ⟨sub_pos.mpr hratio_lt1, sub_lt_self 1 hratio_pos, fun x v hv ↦ ?_, fun x v hv ↦ ?_⟩
  · have hAv : A x v ∈ LinearMap.range (P (f x) : E (f x) →ₗ[ℝ] E (f x)) := by
      rcases hv with ⟨w, rfl⟩
      refine ⟨A x w, ?_⟩
      change P (f x) (A x w) = A x (P x w)
      have hc := DFunLike.congr_fun (hcomm x) w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hc
      exact hc.symm
    rw [adaptedNorm_of_mem_range hnrm₀ N (hP (f x)) hAv,
      adaptedNorm_of_mem_range hnrm₀ N (hP x) hv]
    exact adaptedSum_contraction hC hlam0 hN hCN fun n ↦ hfwd x n v hv
  · have hBv : bundleInvStep f A x v ∈
        LinearMap.ker (P (f.symm x) : E (f.symm x) →ₗ[ℝ] E (f.symm x)) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
      rw [← bundleInvStep_commute f A hcomm x v, hv, map_zero]
    rw [adaptedNorm_of_mem_ker hnrm₀ N hBv, adaptedNorm_of_mem_ker hnrm₀ N hv]
    exact adaptedSum_contraction hC hlam0 hN hCN fun n ↦ hbwd x n v hv

/-- Specialization of `isAdaptedBundleNorm_adaptedNorm` to a hyperbolic bundle automorphism with
explicit constants `C, λ` and the Riemannian fiber norm. -/
theorem IsHyperbolicBundleAutoWith.isAdaptedBundleNorm_adaptedNorm
    [TopologicalSpace X]
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℝ (E x)]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x} {C lam : ℝ}
    (hwith : IsHyperbolicBundleAutoWith F E f A P C lam)
    {N : ℕ} (hN : 1 ≤ N) (hCN : C * lam ^ N < 1) :
    IsAdaptedBundleNorm f A P (adaptedNorm f A P (riemannianBundleNorm E) N)
      (1 - (1 - C * lam ^ N) / (1 + ∑ n ∈ Finset.Ico 1 N, C * lam ^ n)) := by
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with
    ⟨hC, hlam0, _, _, hP_idem, hcomm, _, hfwd, hbwd⟩
  have hnrm₀ : IsBundleNorm (riemannianBundleNorm E) := by
    rw [isBundleNorm_iff]
    refine ⟨fun _ v ↦ norm_nonneg v, fun _ _ hv ↦ norm_eq_zero.mp hv, ?_, fun _ u v ↦
      norm_add_le u v⟩
    intro _ c v
    simpa only [riemannianBundleNorm_apply, Real.norm_eq_abs] using norm_smul c v
  exact Papers.arxiv_2607_26603.isAdaptedBundleNorm_adaptedNorm
    f A P hnrm₀ hP_idem hcomm hC hlam0 hN hCN hfwd hbwd

/-- Fixed-splitting version of adapted norm construction: any hyperbolic bundle automorphism
with continuous splitting projection `P` admits a continuous adapted max-splitting norm uniformly
equivalent to the Riemannian fiber norm. -/
theorem IsHyperbolicBundleAutoWith.exists_adaptedBundleNorm
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x} {C lam : ℝ}
    (hwith : IsHyperbolicBundleAutoWith F E f A P C lam) :
    ∃ (nrm : ∀ x : X, E x → ℝ) (τ : ℝ),
      IsContinuousBundleNorm F E nrm ∧
        IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm ∧
        IsAdaptedBundleNorm f A P nrm τ ∧
        IsMaxSplittingNorm P nrm := by
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with
    ⟨hC, hlam0, hlam1, hA, hP_idem, _, hP_cont, _, _⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * lam ^ n) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n ∧ C * lam ^ n < 1 :=
    (Filter.eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨N, hN, hCN⟩ := hev.exists
  have hnrm₀ : IsContinuousBundleNorm F E (riemannianBundleNorm E) :=
    isContinuousBundleNorm_riemannian
  refine ⟨adaptedNorm f A P (riemannianBundleNorm E) N,
    1 - (1 - C * lam ^ N) / (1 + ∑ n ∈ Finset.Ico 1 N, C * lam ^ n), ?_, ?_, ?_, ?_⟩
  · exact isContinuousBundleNorm_adaptedNorm f A P hN hnrm₀ hA hP_cont
  · exact isUniformlyEquivBundleNorms_adaptedNorm f A P hN hnrm₀ hA hP_cont
  · exact hwith.isAdaptedBundleNorm_adaptedNorm hN hCN
  · exact isMaxSplittingNorm_adaptedNorm f A P (isContinuousBundleNorm_iff.mp hnrm₀).1
      hP_idem N

/-- Existence of a continuous adapted splitting norm uniformly equivalent to the Riemannian fiber
norm for any hyperbolic vector bundle automorphism over a compact Hausdorff base. -/
theorem IsHyperbolicBundleAuto.exists_adaptedBundleNorm
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    (hA : IsHyperbolicBundleAuto F E f A) :
    ∃ (P : ∀ x : X, E x →L[ℝ] E x) (nrm : ∀ x : X, E x → ℝ) (τ : ℝ),
      IsContinuousBundleNorm F E nrm ∧
        IsUniformlyEquivBundleNorms E (riemannianBundleNorm E) nrm ∧
        (∀ x : X, IsIdempotentElem (P x)) ∧
        (∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
          (P (f x)).comp (A x).toContinuousLinearMap) ∧
        IsContinuousBundleMap F E id (fun x v ↦ P x v) ∧
        IsAdaptedBundleNorm f A P nrm τ ∧
        IsMaxSplittingNorm P nrm := by
  rcases isHyperbolicBundleAuto_iff.mp hA with ⟨P, C, lam, hwith⟩
  obtain ⟨nrm, τ, hcont, hequiv, hadapt, hmax⟩ := hwith.exists_adaptedBundleNorm
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with
    ⟨_, _, _, _, hP_idem, hcomm, hP_cont, _, _⟩
  exact ⟨P, nrm, τ, hcont, hequiv, hP_idem, hcomm, hP_cont, hadapt, hmax⟩

end AdaptedNorm

section TwoSidedBounds

variable {X F : Type*} {E : X → Type*}

/-- Any continuous linear bundle automorphism over a compact metric base satisfies uniform
two-sided fiberwise norm bounds with respect to any continuous bundle norm. -/
theorem exists_hasTwoSidedBundleBounds
    [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (hA : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm) :
    ∃ ℓ L : ℝ, HasTwoSidedBundleBounds f A nrm ℓ L := by
  let nrmA : ∀ x : X, E x → ℝ := fun x v ↦ nrm (f x) (A x v)
  have hnrmA_norm : IsBundleNorm nrmA := by
    have h0 := (isContinuousBundleNorm_iff.mp hnrm).1
    rw [isBundleNorm_iff]
    refine ⟨fun x v ↦ h0.nonneg (f x) (A x v), fun x v hv ↦ ?_, fun x c v ↦ ?_, fun x u v ↦ ?_⟩
    · exact (A x).injective (by simpa [map_zero] using h0.eq_zero_of_map_eq_zero hv)
    · simpa only [nrmA, map_smul] using h0.smul (f x) c (A x v)
    · simpa only [nrmA, map_add] using h0.add_le (f x) (A x u) (A x v)
  have hnrmA_cont : IsContinuousBundleNorm F E nrmA := by
    rw [isContinuousBundleNorm_iff]
    exact ⟨hnrmA_norm, (isContinuousBundleNorm_iff.mp hnrm).2.comp
      ((isContinuousBundleMap_iff).mp hA)⟩
  obtain ⟨ℓ, L₀, hℓ, _, hbd⟩ := hnrm.isUniformlyEquivBundleNorms hnrmA_cont
  refine ⟨ℓ, max ℓ L₀, hasTwoSidedBundleBounds_iff.mpr ⟨hℓ, le_max_left _ _, fun x v ↦ ?_⟩⟩
  have hxv := hbd x v
  refine ⟨hxv.1, hxv.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    ((isContinuousBundleNorm_iff.mp hnrm).1.nonneg x v)

end TwoSidedBounds

end Papers.arxiv_2607_26603
