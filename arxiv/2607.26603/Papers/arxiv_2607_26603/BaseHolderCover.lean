module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_26603.FiberHolder
public import Papers.arxiv_2607_26603.SplittingOpsHolder

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shrunk Chart-Norm Cover, Inverse Coordinate Estimate, and Base-Hölder Section Set

This module sets up the shrunk local chart-norm cover (`Remark 1`), parameter selection, coordinate
inverse estimate, bounded-plus-Hölder interpolation, and the closed basewise-Hölder subset
`BaseHolderSectionSet` of `BoundedBundleSection F E nrm` from Section 3 of `arXiv:2607.26603`
(inside `namespace Papers.arxiv_2607_26603`):

- `chartNorm`, `isBundleNorm_chartNorm`, `exists_chartNorm_equiv`,
  `exists_remark1_cover_within_radius`, and `exists_remark1_cover`: finite open refinement of a
  linear trivializing cover with Lebesgue radius `r₀ > 0`, chart-center norms `nrmW k`, and
  `(1 ± ε)` ratio stability across each shrunk neighborhood `W k`.
- `exists_baseHolder_params`, `min_bound_holder_interp`, and
  `interp_baseHolder_of_bound_and_lin_holder`: continuous selection of small `ε ∈ (0, 1/2)` and
  `0 < alphatilde ≤ α * γ` making both contraction factors `< 1`, together with bounded-plus-Hölder
  interpolation estimates.
- `perturbedFiberInv_chart_norm_and_holder`: uniform linear growth and basewise `β`-Hölder
  coordinate estimate for `perturbedFiberInv hφ`.
- `BaseHolderSectionSet`, `zero_mem_baseHolderSectionSet`, `isClosed_baseHolderSectionSet`,
  `baseHolder_of_large_dist`, and `pushforwardStable_baseHolder_step`: closed ball-bounded,
  zero-section-preserving, fiberwise-and-basewise Hölder subset of `BoundedBundleSection F E nrm`
  and its stable-direction basewise Hölder step estimate.

## Source correspondence

- Remark 1 (`arXiv:2607.26603`, lines 262–280): `chartNorm`, `exists_remark1_cover`,
  `exists_baseHolder_params`.
- Section 3, Lemma 3.2 (`lm-Holder-along.base`, lines 640–886):
  `perturbedFiberInv_chart_norm_and_holder`, `BaseHolderSectionSet`,
  `isClosed_baseHolderSectionSet`, and `pushforwardStable_baseHolder_step`.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2607_26603

section Remark1Cover

/-- Weighted local fiber norm in chart `k` evaluated at the center point `c k`. -/
noncomputable def chartNorm {X F : Type*} {E : X → Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (nrm : ∀ x : X, E x → ℝ) {ι κ : Type*} (e : ι → Trivialization F (π F E))
    [∀ i, (e i).IsLinear ℝ] (idx : κ → ι) (c : κ → X) (k : κ) (w : F) : ℝ :=
  nrm (c k) ((e (idx k)).symmL ℝ (c k) w)

lemma chartNorm_def {X F : Type*} {E : X → Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (nrm : ∀ x : X, E x → ℝ) {ι κ : Type*} (e : ι → Trivialization F (π F E))
    [∀ i, (e i).IsLinear ℝ] (idx : κ → ι) (c : κ → X) :
    chartNorm nrm e idx c = fun k w ↦ nrm (c k) ((e (idx k)).symmL ℝ (c k) w) := by rfl

@[simp, grind =]
lemma chartNorm_apply {X F : Type*} {E : X → Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (nrm : ∀ x : X, E x → ℝ) {ι κ : Type*} (e : ι → Trivialization F (π F E))
    [∀ i, (e i).IsLinear ℝ] (idx : κ → ι) (c : κ → X) (k : κ) (w : F) :
    chartNorm nrm e idx c k w = nrm (c k) ((e (idx k)).symmL ℝ (c k) w) := by rfl

/-- Each chart-center norm `chartNorm nrm e idx c k` satisfies the fiberwise norm axioms on `F`
whenever `c k ∈ (e (idx k)).baseSet`. -/
theorem isBundleNorm_chartNorm {X F : Type*} {E : X → Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsBundleNorm nrm)
    {ι κ : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (idx : κ → ι) (c : κ → X) (hc : ∀ k : κ, c k ∈ (e (idx k)).baseSet) :
    IsBundleNorm (E := fun _ : κ ↦ F) (chartNorm nrm e idx c) := by
  refine isBundleNorm_iff.mpr ⟨fun k w ↦ hnrm.nonneg _ _, fun k w hw ↦ ?_,
    fun k a w ↦ ?_, fun k w₁ w₂ ↦ ?_⟩
  · have h0 : (e (idx k)).symmL ℝ (c k) w = 0 := hnrm.eq_zero_of_map_eq_zero hw
    have h1 := congrArg ((e (idx k)).continuousLinearMapAt ℝ (c k)) h0
    rwa [(e (idx k)).continuousLinearMapAt_symmL (R := ℝ) (hc k), map_zero] at h1
  · simp only [chartNorm_apply, map_smul, hnrm.smul]
  · simp only [chartNorm_apply, map_add]; exact hnrm.add_le _ _ _

/-- Uniform equivalence of the chart-center norms `chartNorm nrm e idx c k` with the model fiber
norm `‖·‖` across a finite index set `κ`. -/
theorem exists_chartNorm_equiv {X F : Type*} {E : X → Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    {ι κ : Type*} [Finite κ] (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (idx : κ → ι) (c : κ → X) (hc : ∀ k : κ, c k ∈ (e (idx k)).baseSet) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (k : κ) (w : F),
        c₁ * ‖w‖ ≤ chartNorm nrm e idx c k w ∧ chartNorm nrm e idx c k w ≤ c₂ * ‖w‖ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := exists_bundleTrivCover_norm_bounds hnrm
    (fun k : κ ↦ e (idx k)) (fun k : κ ↦ {c k})
    (fun k ↦ ⟨isCompact_singleton, Set.singleton_subset_iff.mpr (hc k)⟩)
  exact ⟨c₁, c₂, hc₁, hc₂, fun k w ↦ hbd k (c k) (Set.mem_singleton _) w⟩

/-- Radius-bounded finite refinement of a linear trivializing cover with `(1 ± ε)` bundle norm
ratio stability and Lebesgue radius `r₀ > 0`. -/
theorem exists_remark1_cover_within_radius {X F : Type*} {E : X → Type*}
    [MetricSpace X] [CompactSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    {ι : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e) {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) :
    ∃ (κ : Type) (_ : Fintype κ) (idx : κ → ι) (c : κ → X) (W : κ → Set X) (r₀ c₁ c₂ : ℝ),
      0 < r₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ (Nonempty X → Nonempty κ) ∧
      (∀ k : κ, c k ∈ W k ∧ IsOpen (W k) ∧ W k ⊆ (e (idx k)).baseSet ∧
        W k ⊆ Metric.ball (c k) η) ∧
      (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ W k) ∧
      (⋃ k : κ, W k) = Set.univ ∧
      (∀ (k : κ) (y : X), y ∈ W k → ∀ w : F,
        (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ chartNorm nrm e idx c k w ∧
          chartNorm nrm e idx c k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w)) ∧
      IsBundleNorm (E := fun _ : κ ↦ F) (chartNorm nrm e idx c) ∧
      (∀ (k : κ) (w : F),
        c₁ * ‖w‖ ≤ chartNorm nrm e idx c k w ∧ chartNorm nrm e idx c k w ≤ c₂ * ‖w‖) := by
  classical
  have hcov_univ : (⋃ i : ι, (e i).baseSet) = Set.univ := (isLinearTrivCover_iff.mp hcover).2
  have hloc : ∀ x : X, ∃ i : ι, x ∈ (e i).baseSet ∧
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (e i).baseSet ∧
        ∀ y ∈ U, ∀ w : F,
          (1 - ε) * nrm y ((e i).symmL ℝ y w) ≤ nrm x ((e i).symmL ℝ x w) ∧
            nrm x ((e i).symmL ℝ x w) ≤ (1 + ε) * nrm y ((e i).symmL ℝ y w) := by
    intro x
    have hx : x ∈ ⋃ i : ι, (e i).baseSet := hcov_univ ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨U, hU_open, hxU, hU_sub, hratio⟩ :=
      exists_nhds_bundleNorm_ratio_lt hnrm (e i) hi hε0 hε1
    exact ⟨i, hi, U, hU_open, hxU, hU_sub, hratio⟩
  choose i₀ hi₀ U₀ hU₀_open hxU₀ hU₀_sub hratio₀ using hloc
  let Uball : X → Set X := fun x ↦ U₀ x ∩ Metric.ball x η
  have hUball_open : ∀ x : X, IsOpen (Uball x) := fun x ↦
    (hU₀_open x).inter Metric.isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Uball hUball_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, ⟨hxU₀ x, Metric.mem_ball_self hη⟩⟩
  let eqv := t.equivFin
  let κ := Fin t.card
  let c : κ → X := fun k ↦ (eqv.symm k).1
  let idx : κ → ι := fun k ↦ i₀ (c k)
  let W : κ → Set X := fun k ↦ Uball (c k)
  have hW_mem : ∀ k : κ, c k ∈ W k := fun k ↦ ⟨hxU₀ (c k), Metric.mem_ball_self hη⟩
  have hW_open : ∀ k : κ, IsOpen (W k) := fun k ↦ hUball_open (c k)
  have hW_sub : ∀ k : κ, W k ⊆ (e (idx k)).baseSet := fun k ↦
    Set.inter_subset_left.trans (hU₀_sub (c k))
  have hW_ball : ∀ k : κ, W k ⊆ Metric.ball (c k) η := fun k ↦ Set.inter_subset_right
  have hW_cov : (⋃ k : κ, W k) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨y, hy_t, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    refine Set.mem_iUnion.mpr ⟨eqv ⟨y, hy_t⟩, ?_⟩
    simpa only [W, c, Equiv.symm_apply_apply] using hxy
  have hcov_sub : Set.univ ⊆ ⋃ k : κ, W k := by rw [hW_cov]
  obtain ⟨r₁, hr₁, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hW_open hcov_sub
  let r₀ : ℝ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  have hc_base : ∀ k : κ, c k ∈ (e (idx k)).baseSet := fun k ↦ hi₀ (c k)
  have hnrmW : IsBundleNorm (E := fun _ : κ ↦ F) (chartNorm nrm e idx c) :=
    isBundleNorm_chartNorm (isContinuousBundleNorm_iff.mp hnrm).1 e idx c hc_base
  obtain ⟨c₁, c₂, hc₁, hc₂, heqv⟩ := exists_chartNorm_equiv hnrm e idx c hc_base
  refine ⟨κ, inferInstance, idx, c, W, r₀, c₁, c₂, hr₀, hc₁, hc₂, ?_, ?_, ?_, hW_cov, ?_,
    hnrmW, heqv⟩
  · rintro ⟨x⟩
    have hx : x ∈ ⋃ k : κ, W k := hW_cov ▸ Set.mem_univ x
    exact ⟨(Set.mem_iUnion.mp hx).choose⟩
  · exact fun k ↦ ⟨hW_mem k, hW_open k, hW_sub k, hW_ball k⟩
  · intro x
    obtain ⟨k, hk⟩ := hleb x (Set.mem_univ x)
    exact ⟨k, (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hk⟩
  · intro k y hy w
    exact hratio₀ (c k) y hy.1 w

/-- Finite shrunk linear trivializing cover with Lebesgue radius `r₀ > 0` and `(1 ± ε)` local
chart-norm ratio stability. -/
theorem exists_remark1_cover {X F : Type*} {E : X → Type*}
    [MetricSpace X] [CompactSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsContinuousBundleNorm F E nrm)
    {ι : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (κ : Type) (_ : Fintype κ) (idx : κ → ι) (c : κ → X) (W : κ → Set X) (r₀ c₁ c₂ : ℝ),
      0 < r₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ (Nonempty X → Nonempty κ) ∧
      (∀ k : κ, c k ∈ W k ∧ IsOpen (W k) ∧ W k ⊆ (e (idx k)).baseSet) ∧
      (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ W k) ∧
      (⋃ k : κ, W k) = Set.univ ∧
      (∀ (k : κ) (y : X), y ∈ W k → ∀ w : F,
        (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ chartNorm nrm e idx c k w ∧
          chartNorm nrm e idx c k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w)) ∧
      IsBundleNorm (E := fun _ : κ ↦ F) (chartNorm nrm e idx c) ∧
      (∀ (k : κ) (w : F),
        c₁ * ‖w‖ ≤ chartNorm nrm e idx c k w ∧ chartNorm nrm e idx c k w ≤ c₂ * ‖w‖) := by
  obtain ⟨κ, hfin, idx, c, W, r₀, c₁, c₂, hr₀, hc₁, hc₂, hne, hW, hleb, hcov, hratio,
    hnrmW, heqv⟩ := exists_remark1_cover_within_radius hnrm hcover hε0 hε1 one_pos
  exact ⟨κ, hfin, idx, c, W, r₀, c₁, c₂, hr₀, hc₁, hc₂, hne,
    fun k ↦ ⟨(hW k).1, (hW k).2.1, (hW k).2.2.1⟩, hleb, hcov, hratio, hnrmW, heqv⟩

end Remark1Cover

section ParameterSelectionAndInterpolation

/-- Choice of small ratio tolerance `ε ∈ (0, 1/2)` and basewise Hölder exponent
`0 < alphatilde ≤ α * γ` ensuring strict contraction factors `< 1` for both the stable and
unstable directions of the pushforward operator. -/
theorem exists_baseHolder_params {τ ℓ L δ α γ ℓf Lf : ℝ}
    (_hτ0 : 0 < τ) (hτ1 : τ < 1) (_hℓ0 : 0 < ℓ) (_hℓL : ℓ ≤ L) (hδ0 : 0 ≤ δ)
    (hδ : δ < min (1 - τ) ℓ) (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (hγ0 : 0 < γ) (hℓf : 0 < ℓf) (hLf : 0 < Lf) :
    ∃ ε alphatilde : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < alphatilde ∧ alphatilde ≤ α * γ ∧
      let C := (1 + ε) / (1 - ε)
      C ^ (1 + α) * (τ + δ) * max 1 (ℓf ^ alphatilde) / (ℓ - δ) ^ α < 1 ∧
        C * τ * (C ^ α * (L + δ) ^ α * max 1 (Lf ^ alphatilde) + δ) < 1 := by
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨hα0, _, hα_s, hα_u⟩
  have hδ1 : δ < 1 - τ := (lt_min_iff.mp hδ).1
  have hδℓ : δ < ℓ := (lt_min_iff.mp hδ).2
  have hℓδ_pos : 0 < ℓ - δ := sub_pos.mpr hδℓ
  have hLδ_pos : 0 < L + δ := by linarith
  have hℓδ_rpow : 0 < (ℓ - δ) ^ α := Real.rpow_pos_of_pos hℓδ_pos α
  let f₁ : ℝ → ℝ := fun t ↦
    ((1 + t) / (1 - t)) ^ (1 + α) * (τ + δ) * max 1 (ℓf ^ t) / (ℓ - δ) ^ α
  let f₂ : ℝ → ℝ := fun t ↦
    ((1 + t) / (1 - t)) * τ *
      (((1 + t) / (1 - t)) ^ α * (L + δ) ^ α * max 1 (Lf ^ t) + δ)
  have hC_cont : ContinuousAt (fun t : ℝ ↦ (1 + t) / (1 - t)) 0 :=
    (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
      (by norm_num)
  have hf₁_cont : ContinuousAt f₁ 0 := by
    have hpow : ContinuousAt (fun t : ℝ ↦ ((1 + t) / (1 - t)) ^ (1 + α)) 0 :=
      hC_cont.rpow continuousAt_const (Or.inl (by norm_num))
    have hmax : ContinuousAt (fun t : ℝ ↦ max 1 (ℓf ^ t)) 0 :=
      continuousAt_const.max (Real.continuousAt_const_rpow hℓf.ne')
    exact (((hpow.mul continuousAt_const).mul hmax).div continuousAt_const
      hℓδ_rpow.ne')
  have hf₂_cont : ContinuousAt f₂ 0 := by
    have hpow : ContinuousAt (fun t : ℝ ↦ ((1 + t) / (1 - t)) ^ α) 0 :=
      hC_cont.rpow continuousAt_const (Or.inl (by norm_num))
    have hmax : ContinuousAt (fun t : ℝ ↦ max 1 (Lf ^ t)) 0 :=
      continuousAt_const.max (Real.continuousAt_const_rpow hLf.ne')
    exact (hC_cont.mul continuousAt_const).mul
      (((hpow.mul continuousAt_const).mul hmax).add continuousAt_const)
  have hf₁_at0 : f₁ 0 < 1 := by
    dsimp only [f₁]
    rw [add_zero, sub_zero, div_one, Real.one_rpow, Real.rpow_zero, max_self, one_mul, mul_one]
    exact (div_lt_one hℓδ_rpow).mpr hα_s
  have hf₂_at0 : f₂ 0 < 1 := by
    dsimp only [f₂]
    rw [add_zero, sub_zero, div_one, Real.one_rpow, Real.rpow_zero, max_self, one_mul, one_mul,
      mul_one]
    have hτδ : τ * δ ≤ δ := mul_le_of_le_one_left hδ0 hτ1.le
    linarith
  have hev1 : ∀ᶠ t : ℝ in 𝓝 0, f₁ t < 1 := hf₁_cont.eventually (gt_mem_nhds hf₁_at0)
  have hev2 : ∀ᶠ t : ℝ in 𝓝 0, f₂ t < 1 := hf₂_cont.eventually (gt_mem_nhds hf₂_at0)
  have hlim_pos : 0 < min (1 / 2) (α * γ) := lt_min (by norm_num) (mul_pos hα0 hγ0)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min (1 / 2) (α * γ) ∧ f₁ t < 1 ∧ f₂ t < 1 :=
    nhdsWithin_le_nhds ((eventually_lt_nhds hlim_pos).and (hev1.and hev2))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ht0, ht_lim, h1, h2⟩ := (hpos.and hev).exists
  exact ⟨t, t, ht0, ht_lim.trans_le (min_le_left _ _), ht0,
    ht_lim.le.trans (min_le_right _ _), h1, h2⟩

/-- Interpolation inequality combining a uniform bound `a ≤ b` and a scaled estimate
`a ≤ r * d` into `a ≤ b ^ (1 - α) * (r ^ α * d ^ α)` for `0 < α < 1`. -/
lemma min_bound_holder_interp {a b r d α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hab : a ≤ b) (hard : a ≤ r * d) :
    a ≤ b ^ (1 - α) * (r ^ α * d ^ α) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · exact mul_nonneg (Real.rpow_nonneg hb _)
      (mul_nonneg (Real.rpow_nonneg hr _) (Real.rpow_nonneg hd _))
  · calc a = a ^ ((1 - α) + α) := by rw [sub_add_cancel, Real.rpow_one]
      _ = a ^ (1 - α) * a ^ α := Real.rpow_add ha_pos _ _
      _ ≤ b ^ (1 - α) * (r * d) ^ α :=
          mul_le_mul (Real.rpow_le_rpow ha hab (by linarith))
            (Real.rpow_le_rpow ha hard hα0.le)
            (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
      _ = b ^ (1 - α) * (r ^ α * d ^ α) := by rw [Real.mul_rpow hr hd]

/-- Monotonicity of `dist x x' ^ η` in the exponent `η > 0` when `dist x x' < 1`. -/
lemma dist_rpow_le_of_le_of_lt_one {X : Type*} [PseudoMetricSpace X] {x x' : X}
    (hd1 : dist x x' < 1) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) :
    dist x x' ^ η₂ ≤ dist x x' ^ η₁ := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := x')) with hd0 | hd_pos
  · rw [← hd0, Real.zero_rpow (hη₁.trans_le hη₁₂).ne', Real.zero_rpow hη₁.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd1.le hη₁₂

/-- Combines a uniform bound `a ≤ B_unif` with a small-scale estimate
`a ≤ C_lin * d ^ η_exp * (C₁ * nv + C₂ * nv ^ α)` into `a ≤ C * d ^ alphatilde * nv ^ α`
when `d < 1` and `0 < alphatilde ≤ α * η_exp`. -/
lemma interp_baseHolder_of_bound_and_lin_holder
    {a B_unif C_lin d η_exp C₁ C₂ nv α alphatilde : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B_unif) (hClin : 0 ≤ C_lin) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hnv : 0 ≤ nv)
    (hα0 : 0 < α) (hα1 : α < 1) (halphatilde0 : 0 < alphatilde) (h_exp : alphatilde ≤ α * η_exp)
    (haB : a ≤ B_unif) (ha_lin : a ≤ C_lin * d ^ η_exp * (C₁ * nv + C₂ * nv ^ α)) :
    a ≤ max (C_lin * (C₁ + C₂)) (B_unif ^ (1 - α) * (C_lin * (C₁ + C₂)) ^ α) *
      d ^ alphatilde * nv ^ α := by
  have hη_pos : 0 < η_exp := by nlinarith
  have hd_rpow : ∀ {p q : ℝ}, 0 < p → p ≤ q → d ^ q ≤ d ^ p := fun {p q} hp hpq ↦ by
    rcases eq_or_lt_of_le hd0 with rfl | hd_pos
    · rw [Real.zero_rpow (hp.trans_le hpq).ne', Real.zero_rpow hp.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd1.le hpq
  have halphatilde_η : alphatilde ≤ η_exp :=
    h_exp.trans (mul_le_of_le_one_left hη_pos.le hα1.le)
  have hd_le1 : d ^ η_exp ≤ d ^ alphatilde := hd_rpow halphatilde0 halphatilde_η
  have hd_le2 : d ^ (α * η_exp) ≤ d ^ alphatilde := hd_rpow halphatilde0 h_exp
  by_cases hnv1 : nv < 1
  · have hnv_le : nv ≤ nv ^ α := by
      rcases eq_or_lt_of_le hnv with rfl | hnv_pos
      · rw [Real.zero_rpow hα0.ne']
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hnv_pos hnv1.le hα1.le
    have hsum : C₁ * nv + C₂ * nv ^ α ≤ (C₁ + C₂) * nv ^ α := by
      nlinarith [mul_le_mul_of_nonneg_left hnv_le hC₁]
    have hlin2 : a ≤ C_lin * d ^ alphatilde * ((C₁ + C₂) * nv ^ α) :=
      ha_lin.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd_le1 hClin) hsum
        (add_nonneg (mul_nonneg hC₁ hnv) (mul_nonneg hC₂ (Real.rpow_nonneg hnv α)))
        (mul_nonneg hClin (Real.rpow_nonneg hd0 alphatilde)))
    calc a ≤ (C_lin * (C₁ + C₂)) * d ^ alphatilde * nv ^ α := by linarith
      _ ≤ max (C_lin * (C₁ + C₂)) (B_unif ^ (1 - α) * (C_lin * (C₁ + C₂)) ^ α) *
            d ^ alphatilde * nv ^ α :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd0 alphatilde))
            (Real.rpow_nonneg hnv α)
  · push Not at hnv1
    have hnv_le : nv ^ α ≤ nv := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnv1 hα1.le
    have hsum : C₁ * nv + C₂ * nv ^ α ≤ (C₁ + C₂) * nv := by
      nlinarith [mul_le_mul_of_nonneg_left hnv_le hC₂]
    have hscaled : a ≤ (C_lin * (C₁ + C₂) * nv) * d ^ η_exp := by
      calc a ≤ C_lin * d ^ η_exp * ((C₁ + C₂) * nv) :=
            ha_lin.trans (mul_le_mul_of_nonneg_left hsum
              (mul_nonneg hClin (Real.rpow_nonneg hd0 η_exp)))
        _ = (C_lin * (C₁ + C₂) * nv) * d ^ η_exp := by ring
    have hint := min_bound_holder_interp ha hB hα0 hα1 (by positivity)
      (Real.rpow_nonneg hd0 η_exp) haB hscaled
    rw [Real.mul_rpow (by positivity) hnv, ← Real.rpow_mul hd0, mul_comm η_exp α] at hint
    have hint2 : a ≤ B_unif ^ (1 - α) * (C_lin * (C₁ + C₂)) ^ α * d ^ alphatilde * nv ^ α := by
      calc a ≤ B_unif ^ (1 - α) * ((C_lin * (C₁ + C₂)) ^ α * nv ^ α * d ^ (α * η_exp)) := hint
        _ = B_unif ^ (1 - α) * (C_lin * (C₁ + C₂)) ^ α * d ^ (α * η_exp) * nv ^ α := by ring
        _ ≤ B_unif ^ (1 - α) * (C_lin * (C₁ + C₂)) ^ α * d ^ alphatilde * nv ^ α :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd_le2 (by positivity))
              (Real.rpow_nonneg hnv α)
    exact hint2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd0 alphatilde))
      (Real.rpow_nonneg hnv α))

/-- Upper bound `nrmW k (clm y u) ≤ (1 + ε) * nrm y u` under `(1 ± ε)` ratio stability. -/
lemma nrmW_clm_le {X F : Type*} {E : X → Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x : X, E x → ℝ} {ι κ : Type*} {e : ι → Trivialization F (π F E)}
    [∀ i, (e i).IsLinear ℝ] {idx : κ → ι} {nrmW : κ → F → ℝ} {ε : ℝ}
    {k : κ} {y : X} (hy_base : y ∈ (e (idx k)).baseSet)
    (hratio : ∀ w : F,
      (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ nrmW k w ∧
        nrmW k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w))
    (u : E y) :
    nrmW k ((e (idx k)).continuousLinearMapAt ℝ y u) ≤ (1 + ε) * nrm y u := by
  have h := (hratio ((e (idx k)).continuousLinearMapAt ℝ y u)).2
  rwa [(e (idx k)).symmL_continuousLinearMapAt (R := ℝ) hy_base] at h

/-- Growth estimate for `σ y (symmL y w)` when `σ` vanishes along the zero section and is
fiberwise `(M, α)`-Hölder, expressed in the local chart-center norm `nrmW k`. -/
lemma nrm_sigma_symmL_le {X F : Type*} {E : X → Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsBundleNorm nrm)
    {ι κ : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {idx : κ → ι} {nrmW : κ → F → ℝ} {ε M α : ℝ} (h1m : 0 < 1 - ε)
    {σ : ∀ x : X, E x → E x} (hσ0 : ∀ x : X, σ x 0 = 0)
    (hσ_hold : IsFiberHolder E nrm M α σ)
    {k : κ} {y : X}
    (hratio : ∀ w : F,
      (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ nrmW k w ∧
        nrmW k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w))
    (w : F) :
    nrm y (σ y ((e (idx k)).symmL ℝ y w)) ≤ M * (1 - ε)⁻¹ ^ α * nrmW k w ^ α := by
  rcases isFiberHolder_iff.mp hσ_hold with ⟨hM, hα0, hh⟩
  have h0 := hh y ((e (idx k)).symmL ℝ y w) 0
  rw [hσ0 y, sub_zero, sub_zero] at h0
  have hn : nrm y ((e (idx k)).symmL ℝ y w) ≤ (1 - ε)⁻¹ * nrmW k w :=
    (le_inv_mul_iff₀ h1m).mpr (hratio w).1
  have hnw0 : 0 ≤ nrmW k w :=
    (mul_nonneg h1m.le (hnrm.nonneg y _)).trans (hratio w).1
  calc nrm y (σ y ((e (idx k)).symmL ℝ y w))
      ≤ M * nrm y ((e (idx k)).symmL ℝ y w) ^ α := h0
    _ ≤ M * ((1 - ε)⁻¹ * nrmW k w) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hnrm.nonneg y _) hn hα0.le) hM
    _ = M * (1 - ε)⁻¹ ^ α * nrmW k w ^ α := by
        rw [Real.mul_rpow (inv_nonneg.mpr h1m.le) hnw0]; ring

end ParameterSelectionAndInterpolation

section InverseChartEstimate

/-- Trivialization linear fiber maps commute with fiber transport along base equalities. -/
lemma clm_bundleFiberTransport {X F : Type*} {E : X → Type*}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {a b : X} (hab : a = b) (w : E a) :
    e.continuousLinearMapAt ℝ b (bundleFiberTransport E hab w) =
      e.continuousLinearMapAt ℝ a w := by
  subst hab; rfl

/-- Coordinate norm bound and basewise `β`-Hölder difference estimate for `perturbedFiberInv hφ`
across shrunk neighborhoods `W k` and `W m`. -/
theorem perturbedFiberInv_chart_norm_and_holder
    {X F : Type*} {E : X → Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {nrm : ∀ x : X, E x → ℝ}
    {τ ℓ L δ ℓf Lf M_A M_φ β ε r₁ r₂ C_all : ℝ} {φ : ∀ x : X, E x → E (f x)}
    (hnrm : IsBundleNorm nrm)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (heqv_bd : ∀ (y : X) (w : E y), r₁ * ‖w‖ ≤ nrm y w ∧ nrm y w ≤ r₂ * ‖w‖)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι κ : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hCall : 0 < C_all)
    (hSymm : ∀ i, ∀ y ∈ (e i).baseSet, ∀ w : F, ‖(e i).symmL ℝ y w‖ ≤ C_all * ‖w‖)
    (hCLM : ∀ i, ∀ y ∈ (e i).baseSet, ∀ w : E y,
      ‖(e i).continuousLinearMapAt ℝ y w‖ ≤ C_all * ‖w‖)
    (idx : κ → ι) (W : κ → Set X) (nrmW : κ → F → ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hW_sub : ∀ k : κ, W k ⊆ (e (idx k)).baseSet)
    (hratio : ∀ (k : κ) (y : X), y ∈ W k → ∀ w : F,
      (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ nrmW k w ∧
        nrmW k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w))
    {k m : κ} {x x' : X} (hx : x ∈ W k) (hx' : x' ∈ W k)
    (hfx : f.symm x ∈ W m) (hfx' : f.symm x' ∈ W m) (v : F) :
    let u : X → F := fun y ↦
      (e (idx m)).continuousLinearMapAt ℝ (f.symm y)
        (perturbedFiberInv hφ y ((e (idx k)).symmL ℝ y v))
    let C_inv_diff : ℝ :=
      (C_all / r₁) ^ 2 * (r₂ * C_all) ^ 2 * (M_A + M_φ) * ℓf ^ β / (ℓ - δ) ^ 2
    nrmW m (u x) ≤ ((1 + ε) / (1 - ε)) / (ℓ - δ) * nrmW k v ∧
      ‖u x - u x'‖ ≤ C_inv_diff * dist x x' ^ β * ‖v‖ := by
  rcases isBiLipschitzHomeomorph_iff.mp hf with ⟨hℓf, _, _, hfSymm⟩
  rcases isBaseHolderAuto_iff.mp hHolderA with ⟨hMA, hβ0, _, hA_hold⟩
  rcases isBaseHolderFiberMap_iff.mp hHolderφ with ⟨hMφ, _, _, hφ_hold⟩
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hℓδ_pos : 0 < ℓ - δ := sub_pos.mpr hφ.lt_lower
  intro u C_inv_diff
  have hxk_base : x ∈ (e (idx k)).baseSet := hW_sub k hx
  have hx'k_base : x' ∈ (e (idx k)).baseSet := hW_sub k hx'
  have hzm_base : f.symm x ∈ (e (idx m)).baseSet := hW_sub m hfx
  have hz'm_base : f.symm x' ∈ (e (idx m)).baseSet := hW_sub m hfx'
  constructor
  · have hr1 := (hratio m (f.symm x) hfx (u x)).2
    rw [(e (idx m)).symmL_continuousLinearMapAt (R := ℝ) hzm_base] at hr1
    have hinv_le : nrm (f.symm x) (perturbedFiberInv hφ x ((e (idx k)).symmL ℝ x v)) ≤
        nrm x ((e (idx k)).symmL ℝ x v) / (ℓ - δ) := by
      rw [perturbedFiberInv_apply]
      have hsub := hφ.norm_fiberHomeo_symm_sub_le hnrm hbounds (f.symm x)
        (bundleFiberTransport E (f.apply_symm_apply x).symm ((e (idx k)).symmL ℝ x v)) 0
      rw [hφ.fiberHomeo_symm_zero (hφ0 (f.symm x)), sub_zero, sub_zero,
        bundleNorm_bundleFiberTransport nrm] at hsub
      exact hsub
    have hr2 : nrm x ((e (idx k)).symmL ℝ x v) ≤ (1 - ε)⁻¹ * nrmW k v :=
      (le_inv_mul_iff₀ h1m).mpr (hratio k x hx v).1
    calc nrmW m (u x)
        ≤ (1 + ε) * nrm (f.symm x) (perturbedFiberInv hφ x ((e (idx k)).symmL ℝ x v)) := hr1
      _ ≤ (1 + ε) * (nrm x ((e (idx k)).symmL ℝ x v) / (ℓ - δ)) :=
          mul_le_mul_of_nonneg_left hinv_le (by linarith)
      _ ≤ (1 + ε) * (((1 - ε)⁻¹ * nrmW k v) / (ℓ - δ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr2 hℓδ_pos.le) (by linarith)
      _ = ((1 + ε) / (1 - ε)) / (ℓ - δ) * nrmW k v := by ring
  · let z := f.symm x
    let z' := f.symm x'
    let w_x : E z := perturbedFiberInv hφ x ((e (idx k)).symmL ℝ x v)
    let w'_x : E z := (e (idx m)).symmL ℝ z (u x')
    let w'_x' : E z' := perturbedFiberInv hφ x' ((e (idx k)).symmL ℝ x' v)
    have hwx_eq : (e (idx m)).symmL ℝ z (u x) = w_x :=
      (e (idx m)).symmL_continuousLinearMapAt (R := ℝ) hzm_base _
    have hwx'_eq : (e (idx m)).symmL ℝ z' (u x') = w'_x' :=
      (e (idx m)).symmL_continuousLinearMapAt (R := ℝ) hz'm_base _
    have h1 : ‖u x - u x'‖ ≤ (C_all / r₁) * nrm z (w_x - w'_x) := by
      have heq : u x - u x' = (e (idx m)).continuousLinearMapAt ℝ z (w_x - w'_x) := by
        rw [map_sub, ← hwx_eq,
          (e (idx m)).continuousLinearMapAt_symmL (R := ℝ) hzm_base,
          (e (idx m)).continuousLinearMapAt_symmL (R := ℝ) hzm_base]
      rw [heq]
      have hc := hCLM (idx m) z hzm_base (w_x - w'_x)
      have hr := (le_inv_mul_iff₀ hr₁).mpr (heqv_bd z (w_x - w'_x)).1
      calc ‖(e (idx m)).continuousLinearMapAt ℝ z (w_x - w'_x)‖
          ≤ C_all * ‖w_x - w'_x‖ := hc
        _ ≤ C_all * (r₁⁻¹ * nrm z (w_x - w'_x)) :=
            mul_le_mul_of_nonneg_left hr hCall.le
        _ = (C_all / r₁) * nrm z (w_x - w'_x) := by ring
    have h2 : nrm z (w_x - w'_x) ≤
        nrm (f z) ((A z w_x + φ z w_x) - (A z w'_x + φ z w'_x)) / (ℓ - δ) :=
      (le_div_iff₀' hℓδ_pos).mpr (hφ.sub_lower_bound hnrm hbounds z w_x w'_x)
    let D : E (f z) := (A z w_x + φ z w_x) - (A z w'_x + φ z w'_x)
    have hfz_k : f z ∈ (e (idx k)).baseSet := by
      change f (f.symm x) ∈ (e (idx k)).baseSet; rwa [f.apply_symm_apply]
    have hfz'_k : f z' ∈ (e (idx k)).baseSet := by
      change f (f.symm x') ∈ (e (idx k)).baseSet; rwa [f.apply_symm_apply]
    have h3 : nrm (f z) D ≤ (r₂ * C_all) * ‖(e (idx k)).continuousLinearMapAt ℝ (f z) D‖ := by
      have hD_eq : D =
          (e (idx k)).symmL ℝ (f z) ((e (idx k)).continuousLinearMapAt ℝ (f z) D) :=
        ((e (idx k)).symmL_continuousLinearMapAt (R := ℝ) hfz_k D).symm
      calc nrm (f z) D ≤ r₂ * ‖D‖ := (heqv_bd (f z) D).2
        _ ≤ r₂ * (C_all * ‖(e (idx k)).continuousLinearMapAt ℝ (f z) D‖) := by
            conv_lhs => rw [hD_eq]
            exact mul_le_mul_of_nonneg_left (hSymm (idx k) (f z) hfz_k _) hr₂.le
        _ = (r₂ * C_all) * ‖(e (idx k)).continuousLinearMapAt ℝ (f z) D‖ := by ring
    have hv_z : (e (idx k)).continuousLinearMapAt ℝ (f z) (A z w_x + φ z w_x) = v := by
      dsimp only [w_x]
      rw [perturbedFiberInv_apply, hφ.apply_fiberHomeo_symm,
        clm_bundleFiberTransport (e (idx k)) (f.apply_symm_apply x).symm,
        (e (idx k)).continuousLinearMapAt_symmL (R := ℝ) hxk_base]
    have hv_z' : (e (idx k)).continuousLinearMapAt ℝ (f z') (A z' w'_x' + φ z' w'_x') = v := by
      dsimp only [w'_x']
      rw [perturbedFiberInv_apply, hφ.apply_fiberHomeo_symm,
        clm_bundleFiberTransport (e (idx k)) (f.apply_symm_apply x').symm,
        (e (idx k)).continuousLinearMapAt_symmL (R := ℝ) hx'k_base]
    have hD_clm : (e (idx k)).continuousLinearMapAt ℝ (f z) D =
        ((e (idx k)).continuousLinearMapAt ℝ (f z') (A z' ((e (idx m)).symmL ℝ z' (u x'))) -
          (e (idx k)).continuousLinearMapAt ℝ (f z) (A z ((e (idx m)).symmL ℝ z (u x')))) +
        ((e (idx k)).continuousLinearMapAt ℝ (f z') (φ z' ((e (idx m)).symmL ℝ z' (u x'))) -
          (e (idx k)).continuousLinearMapAt ℝ (f z) (φ z ((e (idx m)).symmL ℝ z (u x')))) := by
      dsimp only [D]
      rw [map_sub, hv_z, ← hv_z', hwx'_eq, map_add, map_add]
      abel
    have h4 : ‖(e (idx k)).continuousLinearMapAt ℝ (f z) D‖ ≤
        (M_A + M_φ) * ℓf ^ β * dist x x' ^ β * ‖u x'‖ := by
      have hAdiff : ‖(e (idx k)).continuousLinearMapAt ℝ (f z')
              (A z' ((e (idx m)).symmL ℝ z' (u x'))) -
            (e (idx k)).continuousLinearMapAt ℝ (f z)
              (A z ((e (idx m)).symmL ℝ z (u x')))‖ ≤ M_A * dist z' z ^ β * ‖u x'‖ := by
        have hA := hA_hold (idx m) (idx k) z' z hz'm_base hzm_base hfz'_k hfz_k
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          FunLike.coe_sub, Pi.sub_apply] using
          (ContinuousLinearMap.le_opNorm _ (u x')).trans
            (mul_le_mul_of_nonneg_right hA (norm_nonneg (u x')))
      have hφdiff : ‖(e (idx k)).continuousLinearMapAt ℝ (f z')
              (φ z' ((e (idx m)).symmL ℝ z' (u x'))) -
            (e (idx k)).continuousLinearMapAt ℝ (f z)
              (φ z ((e (idx m)).symmL ℝ z (u x')))‖ ≤ M_φ * dist z' z ^ β * ‖u x'‖ :=
        hφ_hold (idx m) (idx k) z' z (u x') hz'm_base hzm_base hfz'_k hfz_k
      have hdist_rpow : dist z' z ^ β ≤ ℓf ^ β * dist x x' ^ β := by
        have hd : dist z' z ≤ ℓf * dist x x' := by
          rw [dist_comm x x']; exact hfSymm x' x
        exact (Real.rpow_le_rpow dist_nonneg hd hβ0.le).trans_eq
          (Real.mul_rpow hℓf.le dist_nonneg)
      rw [hD_clm]
      calc ‖((e (idx k)).continuousLinearMapAt ℝ (f z')
                (A z' ((e (idx m)).symmL ℝ z' (u x'))) -
              (e (idx k)).continuousLinearMapAt ℝ (f z)
                (A z ((e (idx m)).symmL ℝ z (u x')))) +
            ((e (idx k)).continuousLinearMapAt ℝ (f z')
                (φ z' ((e (idx m)).symmL ℝ z' (u x'))) -
              (e (idx k)).continuousLinearMapAt ℝ (f z)
                (φ z ((e (idx m)).symmL ℝ z (u x'))))‖
          ≤ M_A * dist z' z ^ β * ‖u x'‖ + M_φ * dist z' z ^ β * ‖u x'‖ :=
            (norm_add_le _ _).trans (add_le_add hAdiff hφdiff)
        _ = (M_A + M_φ) * dist z' z ^ β * ‖u x'‖ := by ring
        _ ≤ (M_A + M_φ) * (ℓf ^ β * dist x x' ^ β) * ‖u x'‖ := by gcongr
        _ = (M_A + M_φ) * ℓf ^ β * dist x x' ^ β * ‖u x'‖ := by ring
    have hux' : ‖u x'‖ ≤ (C_all / r₁) * (r₂ * C_all) / (ℓ - δ) * ‖v‖ := by
      have hw'_le : nrm z' w'_x' ≤ nrm x' ((e (idx k)).symmL ℝ x' v) / (ℓ - δ) := by
        dsimp only [w'_x']
        rw [perturbedFiberInv_apply]
        have hsub := hφ.norm_fiberHomeo_symm_sub_le hnrm hbounds z'
          (bundleFiberTransport E (f.apply_symm_apply x').symm ((e (idx k)).symmL ℝ x' v)) 0
        rw [hφ.fiberHomeo_symm_zero (hφ0 z'), sub_zero, sub_zero,
          bundleNorm_bundleFiberTransport nrm] at hsub
        exact hsub
      have hnorm_v : nrm x' ((e (idx k)).symmL ℝ x' v) ≤ (r₂ * C_all) * ‖v‖ := by
        calc nrm x' ((e (idx k)).symmL ℝ x' v) ≤ r₂ * ‖(e (idx k)).symmL ℝ x' v‖ :=
              (heqv_bd x' _).2
          _ ≤ r₂ * (C_all * ‖v‖) := mul_le_mul_of_nonneg_left (hSymm (idx k) x' hx'k_base v) hr₂.le
          _ = (r₂ * C_all) * ‖v‖ := by ring
      calc ‖u x'‖ ≤ C_all * ‖w'_x'‖ := hCLM (idx m) z' hz'm_base w'_x'
        _ ≤ C_all * (r₁⁻¹ * nrm z' w'_x') :=
            mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hr₁).mpr (heqv_bd z' w'_x').1) hCall.le
        _ ≤ C_all * (r₁⁻¹ * ((r₂ * C_all) * ‖v‖ / (ℓ - δ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hw'_le.trans (div_le_div_of_nonneg_right hnorm_v hℓδ_pos.le))
              (inv_nonneg.mpr hr₁.le)) hCall.le
        _ = (C_all / r₁) * (r₂ * C_all) / (ℓ - δ) * ‖v‖ := by ring
    calc ‖u x - u x'‖ ≤ (C_all / r₁) * nrm z (w_x - w'_x) := h1
      _ ≤ (C_all / r₁) * (nrm (f z) D / (ℓ - δ)) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hCall.le hr₁.le)
      _ ≤ (C_all / r₁) * (((r₂ * C_all) * ‖(e (idx k)).continuousLinearMapAt ℝ (f z) D‖) /
            (ℓ - δ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hℓδ_pos.le)
            (div_nonneg hCall.le hr₁.le)
      _ ≤ (C_all / r₁) * (((r₂ * C_all) * ((M_A + M_φ) * ℓf ^ β * dist x x' ^ β * ‖u x'‖)) /
            (ℓ - δ)) := by gcongr
      _ ≤ (C_all / r₁) * (((r₂ * C_all) * ((M_A + M_φ) * ℓf ^ β * dist x x' ^ β *
            ((C_all / r₁) * (r₂ * C_all) / (ℓ - δ) * ‖v‖))) / (ℓ - δ)) := by gcongr
      _ = C_inv_diff * dist x x' ^ β * ‖v‖ := by
          dsimp only [C_inv_diff]; field_simp

end InverseChartEstimate

section BaseHolderSectionSet

/-- Closed invariant subset of `BoundedBundleSection F E nrm` consisting of zero-section-preserving,
norm-ball-bounded sections that are simultaneously `(M, α)`-Hölder along fibers and
`(Mtilde, alphatilde, α)`-Hölder along the base in chart-center norms `nrmW k` on `W k`. -/
def BaseHolderSectionSet {X F : Type*} {E : X → Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (nrm : ∀ x : X, E x → ℝ) {ι κ : Type*}
    (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ] (idx : κ → ι)
    (W : κ → Set X) (nrmW : κ → F → ℝ) (M α alphatilde Mtilde R_norm : ℝ) :
    Set (BoundedBundleSection F E nrm) :=
  {σ : BoundedBundleSection F E nrm |
    (∀ x : X, σ.val x 0 = 0) ∧
    (∀ (x : X) (v : E x), nrm x (σ.val x v) ≤ R_norm) ∧
    IsFiberHolder E nrm M α σ.val ∧
    ∀ (k : κ) (x x' : X) (v : F), x ∈ W k → x' ∈ W k →
      nrmW k ((e (idx k)).continuousLinearMapAt ℝ x (σ.val x ((e (idx k)).symmL ℝ x v)) -
        (e (idx k)).continuousLinearMapAt ℝ x' (σ.val x' ((e (idx k)).symmL ℝ x' v))) ≤
          Mtilde * dist x x' ^ alphatilde * nrmW k v ^ α}

lemma baseHolderSectionSet_def {X F : Type*} {E : X → Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (nrm : ∀ x : X, E x → ℝ) {ι κ : Type*}
    (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ] (idx : κ → ι)
    (W : κ → Set X) (nrmW : κ → F → ℝ) (M α alphatilde Mtilde R_norm : ℝ) :
    BaseHolderSectionSet nrm e idx W nrmW M α alphatilde Mtilde R_norm =
      {σ : BoundedBundleSection F E nrm |
        (∀ x : X, σ.val x 0 = 0) ∧
        (∀ (x : X) (v : E x), nrm x (σ.val x v) ≤ R_norm) ∧
        IsFiberHolder E nrm M α σ.val ∧
        ∀ (k : κ) (x x' : X) (v : F), x ∈ W k → x' ∈ W k →
          nrmW k ((e (idx k)).continuousLinearMapAt ℝ x (σ.val x ((e (idx k)).symmL ℝ x v)) -
            (e (idx k)).continuousLinearMapAt ℝ x' (σ.val x' ((e (idx k)).symmL ℝ x' v))) ≤
              Mtilde * dist x x' ^ alphatilde * nrmW k v ^ α} := by rfl

@[simp, grind =]
lemma mem_baseHolderSectionSet_iff {X F : Type*} {E : X → Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x : X, E x → ℝ} {ι κ : Type*}
    {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ] {idx : κ → ι}
    {W : κ → Set X} {nrmW : κ → F → ℝ} {M α alphatilde Mtilde R_norm : ℝ}
    {σ : BoundedBundleSection F E nrm} :
    σ ∈ BaseHolderSectionSet nrm e idx W nrmW M α alphatilde Mtilde R_norm ↔
      (∀ x : X, σ.val x 0 = 0) ∧
      (∀ (x : X) (v : E x), nrm x (σ.val x v) ≤ R_norm) ∧
      IsFiberHolder E nrm M α σ.val ∧
      ∀ (k : κ) (x x' : X) (v : F), x ∈ W k → x' ∈ W k →
        nrmW k ((e (idx k)).continuousLinearMapAt ℝ x (σ.val x ((e (idx k)).symmL ℝ x v)) -
          (e (idx k)).continuousLinearMapAt ℝ x' (σ.val x' ((e (idx k)).symmL ℝ x' v))) ≤
            Mtilde * dist x x' ^ alphatilde * nrmW k v ^ α := Iff.rfl

/-- The zero section belongs to `BaseHolderSectionSet` for nonnegative constants. -/
theorem zero_mem_baseHolderSectionSet {X F : Type*} {E : X → Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {nrm : ∀ x : X, E x → ℝ} [Fact (IsContinuousBundleNorm F E nrm)]
    {ι κ : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ] {idx : κ → ι}
    {W : κ → Set X} {nrmW : κ → F → ℝ}
    (hnrmW : IsBundleNorm (E := fun _ : κ ↦ F) nrmW)
    {M α alphatilde Mtilde R_norm : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α) (hMtilde : 0 ≤ Mtilde) (hR : 0 ≤ R_norm) :
    (0 : BoundedBundleSection F E nrm) ∈
      BaseHolderSectionSet nrm e idx W nrmW M α alphatilde Mtilde R_norm := by
  have hnrm : IsBundleNorm nrm :=
    (isContinuousBundleNorm_iff.mp (Fact.out : IsContinuousBundleNorm F E nrm)).1
  refine mem_baseHolderSectionSet_iff.mpr ⟨fun x ↦ BoundedBundleSection.zero_val x 0,
    fun x v ↦ by rw [BoundedBundleSection.zero_val, hnrm.zero]; exact hR,
    isFiberHolder_iff.mpr ⟨hM, hα, fun x v₁ v₂ ↦ by
      rw [BoundedBundleSection.zero_val, BoundedBundleSection.zero_val, sub_self, hnrm.zero]
      exact mul_nonneg hM (Real.rpow_nonneg (hnrm.nonneg x _) α)⟩,
    fun k x x' v _ _ ↦ ?_⟩
  rw [BoundedBundleSection.zero_val, BoundedBundleSection.zero_val, map_zero, map_zero,
    sub_self, hnrmW.zero]
  exact mul_nonneg (mul_nonneg hMtilde (Real.rpow_nonneg dist_nonneg alphatilde))
    (Real.rpow_nonneg (hnrmW.nonneg k v) α)

private lemma exists_norm_le_of_isBundleNorm_finDim {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type*} (nrmF : ι → F → ℝ)
    (hnrmF : IsBundleNorm (E := fun _ : ι ↦ F) nrmF) (k : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : F, nrmF k u ≤ C * ‖u‖ := by
  let b := Module.finBasis ℝ F
  let L : Fin (Module.finrank ℝ F) → (F →L[ℝ] ℝ) := fun i ↦
    ((LinearMap.proj i).comp b.equivFun.toLinearMap).toContinuousLinearMap
  refine ⟨∑ i, ‖L i‖ * nrmF k (b i),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hnrmF.nonneg k _), fun u ↦ ?_⟩
  have hu : u = ∑ i, (L i u) • b i := (b.sum_equivFun u).symm
  calc nrmF k u
      = nrmF k (∑ i, (L i u) • b i) := by conv_lhs => rw [hu]
    _ ≤ ∑ i, nrmF k ((L i u) • b i) := hnrmF.sum_le _ k _
    _ = ∑ i, |L i u| * nrmF k (b i) := Finset.sum_congr rfl fun i _ ↦ hnrmF.smul k _ _
    _ ≤ ∑ i, (‖L i‖ * ‖u‖) * nrmF k (b i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (L i) u) (hnrmF.nonneg k _)
    _ = (∑ i, ‖L i‖ * nrmF k (b i)) * ‖u‖ := by
        simp_rw [mul_right_comm _ ‖u‖ _, ← Finset.sum_mul]

/-- The subset `BaseHolderSectionSet` is closed in `BoundedBundleSection F E nrm`. -/
theorem isClosed_baseHolderSectionSet {X F : Type*} {E : X → Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {nrm : ∀ x : X, E x → ℝ} [Fact (IsContinuousBundleNorm F E nrm)]
    {ι κ : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (idx : κ → ι) (W : κ → Set X) (nrmW : κ → F → ℝ)
    (hnrmW : IsBundleNorm (E := fun _ : κ ↦ F) nrmW)
    (hW_sub : ∀ k : κ, W k ⊆ (e (idx k)).baseSet) (M α alphatilde Mtilde R_norm : ℝ) :
    IsClosed (BaseHolderSectionSet nrm e idx W nrmW M α alphatilde Mtilde R_norm) := by
  have hnrm_cont : IsContinuousBundleNorm F E nrm := Fact.out
  have hnrm : IsBundleNorm nrm := (isContinuousBundleNorm_iff.mp hnrm_cont).1
  let S₁ := ⋂ x : X, {σ : BoundedBundleSection F E nrm | nrm x (σ.val x 0) ≤ 0}
  let S₂ := ⋂ (x : X) (v : E x), {σ : BoundedBundleSection F E nrm | nrm x (σ.val x v) ≤ R_norm}
  let S₃ := {σ : BoundedBundleSection F E nrm | IsFiberHolder E nrm M α σ.val}
  let S₄ := ⋂ (k : κ) (x : X) (x' : X) (v : F) (_ : x ∈ W k) (_ : x' ∈ W k),
    {σ : BoundedBundleSection F E nrm |
      nrmW k ((e (idx k)).continuousLinearMapAt ℝ x (σ.val x ((e (idx k)).symmL ℝ x v)) -
        (e (idx k)).continuousLinearMapAt ℝ x' (σ.val x' ((e (idx k)).symmL ℝ x' v))) ≤
          Mtilde * dist x x' ^ alphatilde * nrmW k v ^ α}
  have hEq : BaseHolderSectionSet nrm e idx W nrmW M α alphatilde Mtilde R_norm =
      S₁ ∩ S₂ ∩ S₃ ∩ S₄ := by
    ext σ
    simp only [mem_baseHolderSectionSet_iff, Set.mem_inter_iff, S₁, S₂, S₃, S₄,
      Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨fun x ↦ by rw [h1 x, hnrm.zero], h2⟩, h3⟩,
        fun k x x' v hx hx' ↦ h4 k x x' v hx hx'⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨fun x ↦ hnrm.eq_zero_of_map_eq_zero (le_antisymm (h1 x) (hnrm.nonneg x _)),
        h2, h3, fun k x x' v hx hx' ↦ h4 k x x' v hx hx'⟩
  rw [hEq]
  refine (((IsClosed.inter ?_ ?_).inter (isClosed_setOf_isFiberHolder M α)).inter ?_)
  · refine isClosed_iInter fun x ↦ ?_
    have hlip : LipschitzWith 1 (fun σ : BoundedBundleSection F E nrm ↦ nrm x (σ.val x 0)) :=
      LipschitzWith.of_dist_le_mul fun σ₁ σ₂ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        exact (hnrm.abs_sub_le x _ _).trans (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ x 0)
    exact isClosed_le hlip.continuous continuous_const
  · refine isClosed_iInter fun x ↦ isClosed_iInter fun v ↦ ?_
    have hlip : LipschitzWith 1 (fun σ : BoundedBundleSection F E nrm ↦ nrm x (σ.val x v)) :=
      LipschitzWith.of_dist_le_mul fun σ₁ σ₂ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        exact (hnrm.abs_sub_le x _ _).trans (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ x v)
    exact isClosed_le hlip.continuous continuous_const
  · refine isClosed_iInter fun k ↦ isClosed_iInter fun x ↦ isClosed_iInter fun x' ↦
      isClosed_iInter fun v ↦ isClosed_iInter fun hx ↦ isClosed_iInter fun hx' ↦ ?_
    obtain ⟨C_W, hCW, hW_le⟩ := exists_norm_le_of_isBundleNorm_finDim nrmW hnrmW k
    obtain ⟨a₁, _, ha₁, _, hbd₁⟩ := exists_norm_bounds_of_isCompact_subset hnrm_cont (e (idx k))
      isCompact_singleton (Set.singleton_subset_iff.mpr (hW_sub k hx))
    obtain ⟨b₁, _, hb₁, _, hbd₂⟩ := exists_norm_bounds_of_isCompact_subset hnrm_cont (e (idx k))
      isCompact_singleton (Set.singleton_subset_iff.mpr (hW_sub k hx'))
    let K_lip : NNReal :=
      ⟨C_W * (a₁⁻¹ + b₁⁻¹), mul_nonneg hCW (add_nonneg (inv_nonneg.mpr ha₁.le)
        (inv_nonneg.mpr hb₁.le))⟩
    have hlip : LipschitzWith K_lip (fun σ : BoundedBundleSection F E nrm ↦
        nrmW k ((e (idx k)).continuousLinearMapAt ℝ x (σ.val x ((e (idx k)).symmL ℝ x v)) -
          (e (idx k)).continuousLinearMapAt ℝ x' (σ.val x' ((e (idx k)).symmL ℝ x' v)))) :=
      LipschitzWith.of_dist_le_mul fun σ₁ σ₂ ↦ by
        rw [Real.dist_eq]
        let vx := (e (idx k)).symmL ℝ x v
        let vx' := (e (idx k)).symmL ℝ x' v
        let ax₁ := (e (idx k)).continuousLinearMapAt ℝ x (σ₁.val x vx)
        let ax₂ := (e (idx k)).continuousLinearMapAt ℝ x (σ₂.val x vx)
        let bx₁ := (e (idx k)).continuousLinearMapAt ℝ x' (σ₁.val x' vx')
        let bx₂ := (e (idx k)).continuousLinearMapAt ℝ x' (σ₂.val x' vx')
        have ha : ‖ax₁ - ax₂‖ ≤ a₁⁻¹ * dist σ₁ σ₂ := by
          have hsymm_eq : (e (idx k)).symmL ℝ x (ax₁ - ax₂) = σ₁.val x vx - σ₂.val x vx := by
            rw [show ax₁ - ax₂ = (e (idx k)).continuousLinearMapAt ℝ x
                (σ₁.val x vx - σ₂.val x vx) from (map_sub _ _ _).symm,
              (e (idx k)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub k hx)]
          have hnorm := (hbd₁ x (Set.mem_singleton x) (ax₁ - ax₂)).1
          rw [hsymm_eq] at hnorm
          exact ((le_inv_mul_iff₀ ha₁).mpr hnorm).trans (mul_le_mul_of_nonneg_left
            (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ x vx) (inv_nonneg.mpr ha₁.le))
        have hb : ‖bx₁ - bx₂‖ ≤ b₁⁻¹ * dist σ₁ σ₂ := by
          have hsymm_eq : (e (idx k)).symmL ℝ x' (bx₁ - bx₂) = σ₁.val x' vx' - σ₂.val x' vx' := by
            rw [show bx₁ - bx₂ = (e (idx k)).continuousLinearMapAt ℝ x'
                (σ₁.val x' vx' - σ₂.val x' vx') from (map_sub _ _ _).symm,
              (e (idx k)).symmL_continuousLinearMapAt (R := ℝ) (hW_sub k hx')]
          have hnorm := (hbd₂ x' (Set.mem_singleton x') (bx₁ - bx₂)).1
          rw [hsymm_eq] at hnorm
          exact ((le_inv_mul_iff₀ hb₁).mpr hnorm).trans (mul_le_mul_of_nonneg_left
            (BoundedBundleSection.apply_sub_le_dist σ₁ σ₂ x' vx') (inv_nonneg.mpr hb₁.le))
        calc |nrmW k (ax₁ - bx₁) - nrmW k (ax₂ - bx₂)|
            ≤ nrmW k ((ax₁ - bx₁) - (ax₂ - bx₂)) := hnrmW.abs_sub_le k _ _
          _ = nrmW k ((ax₁ - ax₂) - (bx₁ - bx₂)) := by congr 1; abel
          _ ≤ nrmW k (ax₁ - ax₂) + nrmW k (bx₁ - bx₂) := hnrmW.sub_le k _ _
          _ ≤ C_W * ‖ax₁ - ax₂‖ + C_W * ‖bx₁ - bx₂‖ :=
              add_le_add (hW_le _) (hW_le _)
          _ ≤ C_W * (a₁⁻¹ * dist σ₁ σ₂) + C_W * (b₁⁻¹ * dist σ₁ σ₂) :=
              add_le_add (mul_le_mul_of_nonneg_left ha hCW)
                (mul_le_mul_of_nonneg_left hb hCW)
          _ = (K_lip : ℝ) * dist σ₁ σ₂ := by change _ = (C_W * (a₁⁻¹ + b₁⁻¹)) * _; ring
    exact isClosed_le hlip.continuous continuous_const

/-- Large-distance basewise Hölder estimate (`r_pair ≤ dist x x'`) derived directly from
fiberwise `(M, α)`-Hölder regularity and zero-section vanishing. -/
lemma baseHolder_of_large_dist {X F : Type*} {E : X → Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {nrm : ∀ x : X, E x → ℝ} (hnrm : IsBundleNorm nrm)
    {ι κ : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {idx : κ → ι} {W : κ → Set X} {nrmW : κ → F → ℝ}
    (hnrmW : IsBundleNorm (E := fun _ : κ ↦ F) nrmW)
    {ε M α alphatilde r_pair : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (_hα0 : 0 < α)
    (halphatilde0 : 0 < alphatilde) (hrp : 0 < r_pair)
    (hW_sub : ∀ k : κ, W k ⊆ (e (idx k)).baseSet)
    (hratio : ∀ (k : κ) (y : X), y ∈ W k → ∀ w : F,
      (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ nrmW k w ∧
        nrmW k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w))
    {σ : ∀ x : X, E x → E x} (hσ0 : ∀ x : X, σ x 0 = 0)
    (hσ_hold : IsFiberHolder E nrm M α σ)
    {k : κ} {x x' : X} (hx : x ∈ W k) (hx' : x' ∈ W k) (hdist : r_pair ≤ dist x x') (v : F) :
    nrmW k ((e (idx k)).continuousLinearMapAt ℝ x (σ x ((e (idx k)).symmL ℝ x v)) -
      (e (idx k)).continuousLinearMapAt ℝ x' (σ x' ((e (idx k)).symmL ℝ x' v))) ≤
      (2 * (1 + ε) * (1 - ε)⁻¹ ^ α * M / r_pair ^ alphatilde) *
        dist x x' ^ alphatilde * nrmW k v ^ α := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 ≤ 1 + ε := by linarith
  have hM : 0 ≤ M := (isFiberHolder_iff.mp hσ_hold).1
  have hb_at : ∀ y : X, y ∈ W k →
      nrmW k ((e (idx k)).continuousLinearMapAt ℝ y (σ y ((e (idx k)).symmL ℝ y v))) ≤
        (1 + ε) * (M * (1 - ε)⁻¹ ^ α * nrmW k v ^ α) := fun y hy ↦
    (nrmW_clm_le (hW_sub k hy) (hratio k y hy) _).trans
      (mul_le_mul_of_nonneg_left
        (nrm_sigma_symmL_le hnrm h1m hσ0 hσ_hold (hratio k y hy) v) h1p)
  have hdiv1 : 1 ≤ (dist x x' / r_pair) ^ alphatilde :=
    Real.one_le_rpow ((one_le_div hrp).mpr hdist) halphatilde0.le
  rw [Real.div_rpow dist_nonneg hrp.le] at hdiv1
  have hrp_pos : 0 < r_pair ^ alphatilde := Real.rpow_pos_of_pos hrp alphatilde
  have hsub : nrmW k ((e (idx k)).continuousLinearMapAt ℝ x (σ x ((e (idx k)).symmL ℝ x v)) -
      (e (idx k)).continuousLinearMapAt ℝ x' (σ x' ((e (idx k)).symmL ℝ x' v))) ≤
      2 * (1 + ε) * (1 - ε)⁻¹ ^ α * M * nrmW k v ^ α := by
    have h1 := (hnrmW.sub_le k _ _).trans (add_le_add (hb_at x hx) (hb_at x' hx'))
    linarith
  have hsub_nn : 0 ≤ 2 * (1 + ε) * (1 - ε)⁻¹ ^ α * M * nrmW k v ^ α :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (hnrmW.nonneg k v) α)
  calc nrmW k ((e (idx k)).continuousLinearMapAt ℝ x (σ x ((e (idx k)).symmL ℝ x v)) -
        (e (idx k)).continuousLinearMapAt ℝ x' (σ x' ((e (idx k)).symmL ℝ x' v)))
      ≤ 2 * (1 + ε) * (1 - ε)⁻¹ ^ α * M * nrmW k v ^ α := hsub
    _ ≤ (2 * (1 + ε) * (1 - ε)⁻¹ ^ α * M * nrmW k v ^ α) *
          (dist x x' ^ alphatilde / r_pair ^ alphatilde) :=
          le_mul_of_one_le_right hsub_nn hdiv1
    _ = (2 * (1 + ε) * (1 - ε)⁻¹ ^ α * M / r_pair ^ alphatilde) *
          dist x x' ^ alphatilde * nrmW k v ^ α := by ring

end BaseHolderSectionSet

section StableStepAndInverseDiff

/-- Basewise Hölder step estimate for `pushforwardStableVal` across shrunk neighborhoods `W k` and
`W m` when `dist x x' < 1` and `f.symm x, f.symm x' ∈ W m`. -/
theorem pushforwardStable_baseHolder_step
    {X F : Type*} {E : X → Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x}
    {nrm : ∀ x : X, E x → ℝ} {τ ℓ L δ ℓf Lf M_A β γ ε alphatilde α M R_norm : ℝ}
    {r₁ r₂ C_all c₁ c₂ M_As M_φ M_φs M_ψs : ℝ}
    {φ ψ : ∀ x : X, E x → E (f x)} {ι κ : Type*}
    {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {idx : κ → ι} {W : κ → Set X} {nrmW : κ → F → ℝ}
    (hnrm : IsBundleNorm nrm) (hnrmW : IsBundleNorm (E := fun _ : κ ↦ F) nrmW)
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap)
    (hadapt : IsAdaptedBundleNorm f A P nrm τ) (hmax : IsMaxSplittingNorm P nrm)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L)
    (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hφ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ φ) (hφ0 : ∀ x : X, φ x 0 = 0)
    (hHolderφ : IsBaseHolderFiberMap f φ e M_φ β)
    (hψ : IsAdmissiblePerturbation F E f A nrm τ ℓ δ ψ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (heqv_bd : ∀ (y : X) (w : E y), r₁ * ‖w‖ ≤ nrm y w ∧ nrm y w ≤ r₂ * ‖w‖)
    (hCall : 0 < C_all)
    (hSymm : ∀ i, ∀ y ∈ (e i).baseSet, ∀ w : F, ‖(e i).symmL ℝ y w‖ ≤ C_all * ‖w‖)
    (hCLM : ∀ i, ∀ y ∈ (e i).baseSet, ∀ w : E y,
      ‖(e i).continuousLinearMapAt ℝ y w‖ ≤ C_all * ‖w‖)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hW_eqv : ∀ (k : κ) (w : F), c₁ * ‖w‖ ≤ nrmW k w ∧ nrmW k w ≤ c₂ * ‖w‖)
    (hAs : IsBaseHolderAuto f (fun x ↦ (P (f x)).comp (A x).toContinuousLinearMap) e M_As γ)
    (hφs : IsBaseHolderFiberMap f (fun x v ↦ P (f x) (φ x v)) e M_φs γ)
    (hψs : IsBaseHolderFiberMap f (fun x v ↦ P (f x) (ψ x v)) e M_ψs γ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hα : IsAdmissibleFiberExponent τ ℓ L δ α)
    (hγ0 : 0 < γ) (hγβ : γ ≤ β) (halphatilde0 : 0 < alphatilde) (halphatilde : alphatilde ≤ α * γ)
    (hM : 0 ≤ M)
    (hW_sub : ∀ k : κ, W k ⊆ (e (idx k)).baseSet)
    (hratio : ∀ (k : κ) (y : X), y ∈ W k → ∀ w : F,
      (1 - ε) * nrm y ((e (idx k)).symmL ℝ y w) ≤ nrmW k w ∧
        nrmW k w ≤ (1 + ε) * nrm y ((e (idx k)).symmL ℝ y w)) :
    ∃ C_S : ℝ, 0 ≤ C_S ∧
      ∀ (Mtilde : ℝ), 0 ≤ Mtilde →
      ∀ (σ : BoundedBundleSection F E nrm),
        σ ∈ BaseHolderSectionSet nrm e idx W nrmW M α alphatilde Mtilde R_norm →
        ∀ (k : κ) (x x' : X) (v : F),
          x ∈ W k → x' ∈ W k → dist x x' < 1 →
          (∃ m : κ, f.symm x ∈ W m ∧ f.symm x' ∈ W m) →
          nrmW k ((e (idx k)).continuousLinearMapAt ℝ x
              (pushforwardStableVal P ψ hφ σ.val x ((e (idx k)).symmL ℝ x v)) -
            (e (idx k)).continuousLinearMapAt ℝ x'
              (pushforwardStableVal P ψ hφ σ.val x' ((e (idx k)).symmL ℝ x' v))) ≤
            (((1 + ε) / (1 - ε)) ^ (1 + α) * (τ + δ) * max 1 (ℓf ^ alphatilde) /
                (ℓ - δ) ^ α * Mtilde + C_S) *
              dist x x' ^ alphatilde * nrmW k v ^ α := by
  rcases isAdaptedBundleNorm_iff.mp hadapt with ⟨hτ0, _, hadapt_s, _⟩
  rcases isBiLipschitzHomeomorph_iff.mp hf with ⟨hℓf, _, _, hfSymm⟩
  rcases isBaseHolderAuto_iff.mp hHolderA with ⟨hMA, hβ0, _, _⟩
  rcases isBaseHolderFiberMap_iff.mp hHolderφ with ⟨hMφ, _, _, _⟩
  rcases isBaseHolderAuto_iff.mp hAs with ⟨hMAs, _, _, hAs_hold⟩
  rcases isBaseHolderFiberMap_iff.mp hφs with ⟨hMφs, _, _, hφs_hold⟩
  rcases isBaseHolderFiberMap_iff.mp hψs with ⟨hMψs, _, _, hψs_hold⟩
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨hα0, hα1, _, _⟩
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have hδ0 : 0 ≤ δ := hφ.nonneg
  have hℓδ_pos : 0 < ℓ - δ := sub_pos.mpr hφ.lt_lower
  let C : ℝ := (1 + ε) / (1 - ε)
  have hC : 0 < C := div_pos h1p h1m
  let B_φ : ℝ := bundlePerturbationBound F E f nrm φ
  let B_ψ : ℝ := bundlePerturbationBound F E f nrm ψ
  have hBφ0 : 0 ≤ B_φ := bundlePerturbationBound_nonneg hnrm hφ.bounded
  have hBψ0 : 0 ≤ B_ψ := bundlePerturbationBound_nonneg hnrm hψ.bounded
  let C_inv_diff : ℝ :=
    (C_all / r₁) ^ 2 * (r₂ * C_all) ^ 2 * (M_A + M_φ) * ℓf ^ β / (ℓ - δ) ^ 2
  have hCinv : 0 ≤ C_inv_diff := by positivity
  let C_u : ℝ := c₁⁻¹ * (C / (ℓ - δ))
  let C_σ : ℝ := (C_all / r₁) * M * (1 - ε)⁻¹ ^ α * (C / (ℓ - δ)) ^ α
  let C_D1a : ℝ := c₂ * M_As * ℓf ^ γ * C_σ
  let C_D1c : ℝ := C * τ * ((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * C_inv_diff * c₁⁻¹) ^ α)
  let C_lin_ψ : ℝ := c₂ * M_ψs * ℓf ^ γ
  let C_D2a : ℝ := max (C_lin_ψ * (C_u + C_σ))
    ((2 * (1 + ε) * B_ψ) ^ (1 - α) * (C_lin_ψ * (C_u + C_σ)) ^ α)
  let C_lin_u_ψ : ℝ := C * δ * (c₂ * C_inv_diff * c₁⁻¹)
  let C_D2b2 : ℝ := max (C_lin_u_ψ * 1)
    ((2 * (1 + ε) * B_ψ) ^ (1 - α) * (C_lin_u_ψ * 1) ^ α)
  let C_D2b3 : ℝ := C * δ * ((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * C_inv_diff * c₁⁻¹) ^ α)
  let C_lin_φ : ℝ := c₂ * M_φs * ℓf ^ γ
  let C_D3a : ℝ := max (C_lin_φ * C_u)
    ((2 * (1 + ε) * B_φ) ^ (1 - α) * (C_lin_φ * C_u) ^ α)
  let C_D3b : ℝ := max (C_lin_u_ψ * 1)
    ((2 * (1 + ε) * B_φ) ^ (1 - α) * (C_lin_u_ψ * 1) ^ α)
  let C_S : ℝ := C_D1a + C_D1c + C_D2a + C_D2b2 + C_D2b3 + C_D3a + C_D3b
  refine ⟨C_S, by positivity, fun Mtilde hMtilde σ hσ k x x' v hx hx' hd1 ⟨m, hfx, hfx'⟩ ↦ ?_⟩
  rcases mem_baseHolderSectionSet_iff.mp hσ with ⟨hσ0, _, hσ_hold, hσ_base⟩
  have hnv0 : 0 ≤ nrmW k v := (mul_nonneg hc₁.le (norm_nonneg v)).trans (hW_eqv k v).1
  have hv_le : ‖v‖ ≤ c₁⁻¹ * nrmW k v := (le_inv_mul_iff₀ hc₁).mpr (hW_eqv k v).1
  have hdist_rpow : ∀ {η₁ η₂ : ℝ}, 0 < η₁ → η₁ ≤ η₂ → dist x x' ^ η₂ ≤ dist x x' ^ η₁ :=
    fun h1 h12 ↦ dist_rpow_le_of_le_of_lt_one hd1 h1 h12
  have hdist_symm_gam : dist (f.symm x) (f.symm x') ^ γ ≤ ℓf ^ γ * dist x x' ^ γ :=
    (Real.rpow_le_rpow dist_nonneg (hfSymm x x') hγ0.le).trans_eq
      (Real.mul_rpow hℓf.le dist_nonneg)
  have hdist_symm_at : dist (f.symm x) (f.symm x') ^ alphatilde ≤
      max 1 (ℓf ^ alphatilde) * dist x x' ^ alphatilde := by
    calc dist (f.symm x) (f.symm x') ^ alphatilde
        ≤ (ℓf * dist x x') ^ alphatilde :=
          Real.rpow_le_rpow dist_nonneg (hfSymm x x') halphatilde0.le
      _ = ℓf ^ alphatilde * dist x x' ^ alphatilde := Real.mul_rpow hℓf.le dist_nonneg
      _ ≤ max 1 (ℓf ^ alphatilde) * dist x x' ^ alphatilde :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  let z := f.symm x
  let z' := f.symm x'
  let u : X → F := fun y ↦
    (e (idx m)).continuousLinearMapAt ℝ (f.symm y)
      (perturbedFiberInv hφ y ((e (idx k)).symmL ℝ y v))
  have hux_nrmW : nrmW m (u x) ≤ C / (ℓ - δ) * nrmW k v :=
    (perturbedFiberInv_chart_norm_and_holder hnrm hr₁ hr₂ heqv_bd hbounds hf hHolderA hφ hφ0
      hHolderφ hCall hSymm hCLM idx W nrmW hε0 hε1 hW_sub hratio hx hx' hfx hfx' v).1
  have hu_diff : ‖u x - u x'‖ ≤ C_inv_diff * dist x x' ^ β * ‖v‖ :=
    (perturbedFiberInv_chart_norm_and_holder hnrm hr₁ hr₂ heqv_bd hbounds hf hHolderA hφ hφ0
      hHolderφ hCall hSymm hCLM idx W nrmW hε0 hε1 hW_sub hratio hx hx' hfx hfx' v).2
  have hu_diff_nrmW : nrmW m (u x - u x') ≤ c₂ * C_inv_diff * c₁⁻¹ * dist x x' ^ β * nrmW k v :=
    calc nrmW m (u x - u x') ≤ c₂ * ‖u x - u x'‖ := (hW_eqv m _).2
      _ ≤ c₂ * (C_inv_diff * dist x x' ^ β * ‖v‖) := mul_le_mul_of_nonneg_left hu_diff hc₂.le
      _ ≤ c₂ * (C_inv_diff * dist x x' ^ β * (c₁⁻¹ * nrmW k v)) := by gcongr
      _ = c₂ * C_inv_diff * c₁⁻¹ * dist x x' ^ β * nrmW k v := by ring
  have hux_norm : ‖u x‖ ≤ C_u * nrmW k v :=
    ((le_inv_mul_iff₀ hc₁).mpr (hW_eqv m (u x)).1).trans
      ((mul_le_mul_of_nonneg_left hux_nrmW (inv_nonneg.mpr hc₁.le)).trans_eq (by ring))
  let σhat_x : F :=
    (e (idx m)).continuousLinearMapAt ℝ z (σ.val z ((e (idx m)).symmL ℝ z (u x)))
  let σhat'_x : F :=
    (e (idx m)).continuousLinearMapAt ℝ z' (σ.val z' ((e (idx m)).symmL ℝ z' (u x)))
  let σhat_x' : F :=
    (e (idx m)).continuousLinearMapAt ℝ z' (σ.val z' ((e (idx m)).symmL ℝ z' (u x')))
  have hσhat_norm : ‖σhat_x‖ ≤ C_σ * nrmW k v ^ α := by
    have h1 : ‖σhat_x‖ ≤ (C_all / r₁) * nrm z (σ.val z ((e (idx m)).symmL ℝ z (u x))) := by
      calc ‖σhat_x‖ ≤ C_all * ‖σ.val z ((e (idx m)).symmL ℝ z (u x))‖ :=
            hCLM (idx m) z (hW_sub m hfx) _
        _ ≤ C_all * (r₁⁻¹ * nrm z (σ.val z ((e (idx m)).symmL ℝ z (u x)))) :=
            mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hr₁).mpr (heqv_bd z _).1) hCall.le
        _ = (C_all / r₁) * nrm z (σ.val z ((e (idx m)).symmL ℝ z (u x))) := by ring
    have h2 : nrm z (σ.val z ((e (idx m)).symmL ℝ z (u x))) ≤
        M * (1 - ε)⁻¹ ^ α * nrmW m (u x) ^ α :=
      nrm_sigma_symmL_le hnrm h1m hσ0 hσ_hold (hratio m z hfx) (u x)
    have h3 : nrmW m (u x) ^ α ≤ (C / (ℓ - δ)) ^ α * nrmW k v ^ α :=
      (Real.rpow_le_rpow ((mul_nonneg h1m.le (hnrm.nonneg z _)).trans (hratio m z hfx _).1)
        hux_nrmW hα0.le).trans_eq (Real.mul_rpow (div_nonneg hC.le hℓδ_pos.le) hnv0)
    calc ‖σhat_x‖ ≤ (C_all / r₁) * (M * (1 - ε)⁻¹ ^ α * nrmW m (u x) ^ α) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ (C_all / r₁) * (M * (1 - ε)⁻¹ ^ α * ((C / (ℓ - δ)) ^ α * nrmW k v ^ α)) := by gcongr
      _ = C_σ * nrmW k v ^ α := by dsimp only [C_σ]; ring
  have hσ_diff1 : nrmW m (σhat_x - σhat'_x) ≤
      max 1 (ℓf ^ alphatilde) * C ^ α / (ℓ - δ) ^ α * Mtilde *
        dist x x' ^ alphatilde * nrmW k v ^ α := by
    have hbase := hσ_base m z z' (u x) hfx hfx'
    have hur : nrmW m (u x) ^ α ≤ C ^ α / (ℓ - δ) ^ α * nrmW k v ^ α :=
      (Real.rpow_le_rpow ((mul_nonneg h1m.le (hnrm.nonneg z _)).trans (hratio m z hfx _).1)
        hux_nrmW hα0.le).trans_eq
        (by rw [Real.mul_rpow (div_nonneg hC.le hℓδ_pos.le) hnv0, Real.div_rpow hC.le hℓδ_pos.le])
    calc nrmW m (σhat_x - σhat'_x) ≤ Mtilde * dist z z' ^ alphatilde * nrmW m (u x) ^ α := hbase
      _ ≤ Mtilde * (max 1 (ℓf ^ alphatilde) * dist x x' ^ alphatilde) *
            (C ^ α / (ℓ - δ) ^ α * nrmW k v ^ α) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdist_symm_at hMtilde) hur
            (Real.rpow_nonneg ((mul_nonneg h1m.le (hnrm.nonneg z _)).trans
              (hratio m z hfx _).1) α) (by positivity)
      _ = max 1 (ℓf ^ alphatilde) * C ^ α / (ℓ - δ) ^ α * Mtilde *
            dist x x' ^ alphatilde * nrmW k v ^ α := by ring
  have hσ_diff2 : nrmW m (σhat'_x - σhat_x') ≤
      ((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * C_inv_diff * c₁⁻¹) ^ α) *
        dist x x' ^ (α * β) * nrmW k v ^ α := by
    have hsub_eq : σhat'_x - σhat_x' = (e (idx m)).continuousLinearMapAt ℝ z'
        (σ.val z' ((e (idx m)).symmL ℝ z' (u x)) - σ.val z' ((e (idx m)).symmL ℝ z' (u x'))) :=
      (map_sub _ _ _).symm
    have hfib := (isFiberHolder_iff.mp hσ_hold).2.2 z'
      ((e (idx m)).symmL ℝ z' (u x)) ((e (idx m)).symmL ℝ z' (u x'))
    rw [← map_sub] at hfib
    have hnrm_u : nrm z' ((e (idx m)).symmL ℝ z' (u x - u x')) ≤
        (1 - ε)⁻¹ * nrmW m (u x - u x') :=
      (le_inv_mul_iff₀ h1m).mpr (hratio m z' hfx' _).1
    have hnw_diff : 0 ≤ nrmW m (u x - u x') :=
      (mul_nonneg h1m.le (hnrm.nonneg z' _)).trans (hratio m z' hfx' _).1
    have hrpow_u : nrmW m (u x - u x') ^ α ≤
        (c₂ * C_inv_diff * c₁⁻¹) ^ α * dist x x' ^ (α * β) * nrmW k v ^ α := by
      calc nrmW m (u x - u x') ^ α
          ≤ (c₂ * C_inv_diff * c₁⁻¹ * dist x x' ^ β * nrmW k v) ^ α :=
            Real.rpow_le_rpow hnw_diff hu_diff_nrmW hα0.le
        _ = (c₂ * C_inv_diff * c₁⁻¹ * dist x x' ^ β) ^ α * nrmW k v ^ α :=
            Real.mul_rpow (by positivity) hnv0
        _ = (c₂ * C_inv_diff * c₁⁻¹) ^ α * (dist x x' ^ β) ^ α * nrmW k v ^ α := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg dist_nonneg _)]
        _ = (c₂ * C_inv_diff * c₁⁻¹) ^ α * dist x x' ^ (α * β) * nrmW k v ^ α := by
            rw [← Real.rpow_mul dist_nonneg, mul_comm β α]
    calc nrmW m (σhat'_x - σhat_x')
        ≤ (1 + ε) * nrm z' (σ.val z' ((e (idx m)).symmL ℝ z' (u x)) -
            σ.val z' ((e (idx m)).symmL ℝ z' (u x'))) := by
          rw [hsub_eq]; exact nrmW_clm_le (hW_sub m hfx') (hratio m z' hfx') _
      _ ≤ (1 + ε) * (M * nrm z' ((e (idx m)).symmL ℝ z' (u x - u x')) ^ α) :=
          mul_le_mul_of_nonneg_left hfib h1p.le
      _ ≤ (1 + ε) * (M * ((1 - ε)⁻¹ * nrmW m (u x - u x')) ^ α) := by gcongr; exact hnrm.nonneg z' _
      _ = (1 + ε) * M * (1 - ε)⁻¹ ^ α * nrmW m (u x - u x') ^ α := by
          rw [Real.mul_rpow (inv_nonneg.mpr h1m.le) hnw_diff]; ring
      _ ≤ (1 + ε) * M * (1 - ε)⁻¹ ^ α *
            ((c₂ * C_inv_diff * c₁⁻¹) ^ α * dist x x' ^ (α * β) * nrmW k v ^ α) := by gcongr
      _ = ((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * C_inv_diff * c₁⁻¹) ^ α) *
            dist x x' ^ (α * β) * nrmW k v ^ α := by ring
  let As_hat : X → (F →L[ℝ] F) := fun y ↦
    ((e (idx k)).continuousLinearMapAt ℝ (f y)).comp
      (((P (f y)).comp (A y).toContinuousLinearMap).comp ((e (idx m)).symmL ℝ y))
  let ψs_hat : X → F → F := fun y w ↦
    (e (idx k)).continuousLinearMapAt ℝ (f y) (P (f y) (ψ y ((e (idx m)).symmL ℝ y w)))
  let φs_hat : X → F → F := fun y w ↦
    (e (idx k)).continuousLinearMapAt ℝ (f y) (P (f y) (φ y ((e (idx m)).symmL ℝ y w)))
  have hfz_k : f z = x := f.apply_symm_apply x
  have hfz'_k : f z' = x' := f.apply_symm_apply x'
  have hfz_mem : f z ∈ W k := hfz_k.symm ▸ hx
  have hfz'_mem : f z' ∈ W k := hfz'_k.symm ▸ hx'
  have hstab_split : ∀ (y : X) (hy : y ∈ W k) (hy_m : f.symm y ∈ W m),
      (e (idx k)).continuousLinearMapAt ℝ y
        (pushforwardStableVal P ψ hφ σ.val y ((e (idx k)).symmL ℝ y v)) =
      As_hat (f.symm y) ((e (idx m)).continuousLinearMapAt ℝ (f.symm y)
          (σ.val (f.symm y) ((e (idx m)).symmL ℝ (f.symm y) (u y)))) +
        ψs_hat (f.symm y) (u y + (e (idx m)).continuousLinearMapAt ℝ (f.symm y)
          (σ.val (f.symm y) ((e (idx m)).symmL ℝ (f.symm y) (u y)))) -
        φs_hat (f.symm y) (u y) := fun y _ hy_m ↦ by
    have hm_base := hW_sub m hy_m
    have hu_symm : (e (idx m)).symmL ℝ (f.symm y) (u y) =
        perturbedFiberInv hφ y ((e (idx k)).symmL ℝ y v) :=
      (e (idx m)).symmL_continuousLinearMapAt (R := ℝ) hm_base _
    have hadd_symm : (e (idx m)).symmL ℝ (f.symm y)
        (u y + (e (idx m)).continuousLinearMapAt ℝ (f.symm y)
          (σ.val (f.symm y) ((e (idx m)).symmL ℝ (f.symm y) (u y)))) =
        perturbedFiberInv hφ y ((e (idx k)).symmL ℝ y v) +
          σ.val (f.symm y) (perturbedFiberInv hφ y ((e (idx k)).symmL ℝ y v)) := by
      rw [map_add, hu_symm, (e (idx m)).symmL_continuousLinearMapAt (R := ℝ) hm_base]
    rw [pushforwardStableVal_apply, ← bundleFiberTransport_commute_clm P (f.apply_symm_apply y),
      clm_bundleFiberTransport, map_sub, map_add, map_sub, map_add]
    simp only [As_hat, ψs_hat, φs_hat, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [hadd_symm, (e (idx m)).symmL_continuousLinearMapAt (R := ℝ) hm_base, hu_symm]
  rw [hstab_split x hx hfx, hstab_split x' hx' hfx']
  change nrmW k ((As_hat z σhat_x + ψs_hat z (u x + σhat_x) - φs_hat z (u x)) -
    (As_hat z' σhat_x' + ψs_hat z' (u x' + σhat_x') - φs_hat z' (u x'))) ≤ _
  rw [show (As_hat z σhat_x + ψs_hat z (u x + σhat_x) - φs_hat z (u x)) -
      (As_hat z' σhat_x' + ψs_hat z' (u x' + σhat_x') - φs_hat z' (u x')) =
      (As_hat z σhat_x - As_hat z' σhat_x') +
        (ψs_hat z (u x + σhat_x) - ψs_hat z' (u x' + σhat_x')) -
        (φs_hat z (u x) - φs_hat z' (u x')) by abel]
  have hAs_bd : ∀ w : F, nrmW k (As_hat z' w) ≤ C * τ * nrmW m w := fun w ↦ by
    have h1 : nrmW k (As_hat z' w) ≤
        (1 + ε) * nrm (f z') (P (f z') (A z' ((e (idx m)).symmL ℝ z' w))) :=
      nrmW_clm_le (hW_sub k hfz'_mem) (hratio k (f z') hfz'_mem) _
    have hPA : P (f z') (A z' ((e (idx m)).symmL ℝ z' w)) =
        A z' (P z' ((e (idx m)).symmL ℝ z' w)) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
        (DFunLike.congr_fun (hcomm z') ((e (idx m)).symmL ℝ z' w)).symm
    have h2 : nrm (f z') (A z' (P z' ((e (idx m)).symmL ℝ z' w))) ≤
        τ * nrm z' ((e (idx m)).symmL ℝ z' w) :=
      (hadapt_s z' _ ⟨_, rfl⟩).trans (mul_le_mul_of_nonneg_left (hmax.proj_le z' _) hτ0.le)
    have h3 : nrm z' ((e (idx m)).symmL ℝ z' w) ≤ (1 - ε)⁻¹ * nrmW m w :=
      (le_inv_mul_iff₀ h1m).mpr (hratio m z' hfx' w).1
    calc nrmW k (As_hat z' w)
        ≤ (1 + ε) * (τ * ((1 - ε)⁻¹ * nrmW m w)) := by
          rw [hPA] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left h3 hτ0.le)) h1p.le)
      _ = C * τ * nrmW m w := by dsimp only [C]; ring
  have hD1 : nrmW k (As_hat z σhat_x - As_hat z' σhat_x') ≤
      (C ^ (1 + α) * τ * max 1 (ℓf ^ alphatilde) / (ℓ - δ) ^ α * Mtilde + C_D1a + C_D1c) *
        dist x x' ^ alphatilde * nrmW k v ^ α := by
    rw [show As_hat z σhat_x - As_hat z' σhat_x' =
        (As_hat z - As_hat z') σhat_x + As_hat z' (σhat_x - σhat'_x) +
          As_hat z' (σhat'_x - σhat_x') by
      simp only [sub_apply, map_sub]; abel]
    have hD1a : nrmW k ((As_hat z - As_hat z') σhat_x) ≤
        C_D1a * dist x x' ^ alphatilde * nrmW k v ^ α := by
      have hAs_diff := hAs_hold (idx m) (idx k) z z' (hW_sub m hfx) (hW_sub m hfx')
        (hW_sub k hfz_mem) (hW_sub k hfz'_mem)
      have hdg := hdist_rpow halphatilde0 (halphatilde.trans (mul_le_of_le_one_left hγ0.le hα1.le))
      calc nrmW k ((As_hat z - As_hat z') σhat_x) ≤ c₂ * ‖(As_hat z - As_hat z') σhat_x‖ :=
            (hW_eqv k _).2
        _ ≤ c₂ * (‖As_hat z - As_hat z'‖ * ‖σhat_x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hc₂.le
        _ ≤ c₂ * ((M_As * dist z z' ^ γ) * (C_σ * nrmW k v ^ α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hAs_diff hσhat_norm (norm_nonneg _)
              (by positivity)) hc₂.le
        _ ≤ c₂ * ((M_As * (ℓf ^ γ * dist x x' ^ γ)) * (C_σ * nrmW k v ^ α)) := by gcongr
        _ ≤ c₂ * ((M_As * (ℓf ^ γ * dist x x' ^ alphatilde)) * (C_σ * nrmW k v ^ α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdg (by positivity)) hMAs.le) (by positivity)) hc₂.le
        _ = C_D1a * dist x x' ^ alphatilde * nrmW k v ^ α := by dsimp only [C_D1a]; ring
    have hD1b : nrmW k (As_hat z' (σhat_x - σhat'_x)) ≤
        (C ^ (1 + α) * τ * max 1 (ℓf ^ alphatilde) / (ℓ - δ) ^ α * Mtilde) *
          dist x x' ^ alphatilde * nrmW k v ^ α := by
      calc nrmW k (As_hat z' (σhat_x - σhat'_x))
          ≤ C * τ * nrmW m (σhat_x - σhat'_x) := hAs_bd _
        _ ≤ C * τ * (max 1 (ℓf ^ alphatilde) * C ^ α / (ℓ - δ) ^ α * Mtilde *
              dist x x' ^ alphatilde * nrmW k v ^ α) :=
            mul_le_mul_of_nonneg_left hσ_diff1 (by positivity)
        _ = (C ^ (1 + α) * τ * max 1 (ℓf ^ alphatilde) / (ℓ - δ) ^ α * Mtilde) *
              dist x x' ^ alphatilde * nrmW k v ^ α := by
            rw [Real.rpow_add hC 1 α, Real.rpow_one]; ring
    have hD1c : nrmW k (As_hat z' (σhat'_x - σhat_x')) ≤
        C_D1c * dist x x' ^ alphatilde * nrmW k v ^ α := by
      have hdab :=
        hdist_rpow halphatilde0 (halphatilde.trans (mul_le_mul_of_nonneg_left hγβ hα0.le))
      calc nrmW k (As_hat z' (σhat'_x - σhat_x'))
          ≤ C * τ * nrmW m (σhat'_x - σhat_x') := hAs_bd _
        _ ≤ C * τ * (((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * C_inv_diff * c₁⁻¹) ^ α) *
              dist x x' ^ (α * β) * nrmW k v ^ α) :=
            mul_le_mul_of_nonneg_left hσ_diff2 (by positivity)
        _ ≤ C * τ * (((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * C_inv_diff * c₁⁻¹) ^ α) *
              dist x x' ^ alphatilde * nrmW k v ^ α) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdab (by positivity))
              (Real.rpow_nonneg hnv0 α)) (by positivity)
        _ = C_D1c * dist x x' ^ alphatilde * nrmW k v ^ α := by dsimp only [C_D1c]; ring
    exact (hnrmW.add_le k _ _).trans ((add_le_add ((hnrmW.add_le k _ _).trans
      (add_le_add hD1a hD1b)) hD1c).trans_eq (by ring))
  have hψs_bd : ∀ (y : X) (hy : f y ∈ W k) (w : F), nrmW k (ψs_hat y w) ≤ (1 + ε) * B_ψ :=
    fun y hy w ↦
      (nrmW_clm_le (hW_sub k hy) (hratio k (f y) hy) _).trans
        (mul_le_mul_of_nonneg_left
          ((hmax.proj_le (f y) _).trans (hψ.apply_le_bound y _)) h1p.le)
  have hψs_lip : ∀ w₁ w₂ : F, nrmW k (ψs_hat z' w₁ - ψs_hat z' w₂) ≤ C * δ * nrmW m (w₁ - w₂) :=
    fun w₁ w₂ ↦ by
      rw [show ψs_hat z' w₁ - ψs_hat z' w₂ = (e (idx k)).continuousLinearMapAt ℝ (f z')
          (P (f z') (ψ z' ((e (idx m)).symmL ℝ z' w₁) - ψ z' ((e (idx m)).symmL ℝ z' w₂))) by
        simp only [ψs_hat, ← map_sub]]
      calc nrmW k ((e (idx k)).continuousLinearMapAt ℝ (f z') _)
          ≤ (1 + ε) * nrm (f z') (P (f z') _) :=
            nrmW_clm_le (hW_sub k hfz'_mem) (hratio k (f z') hfz'_mem) _
        _ ≤ (1 + ε) * nrm (f z') (ψ z' ((e (idx m)).symmL ℝ z' w₁) -
              ψ z' ((e (idx m)).symmL ℝ z' w₂)) :=
            mul_le_mul_of_nonneg_left (hmax.proj_le (f z') _) h1p.le
        _ ≤ (1 + ε) * (δ * nrm z' ((e (idx m)).symmL ℝ z' w₁ - (e (idx m)).symmL ℝ z' w₂)) :=
            mul_le_mul_of_nonneg_left (hψ.lipschitz z' _ _) h1p.le
        _ ≤ (1 + ε) * (δ * ((1 - ε)⁻¹ * nrmW m (w₁ - w₂))) := by
            rw [← map_sub]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((le_inv_mul_iff₀ h1m).mpr (hratio m z' hfx' _).1) hδ0) h1p.le
        _ = C * δ * nrmW m (w₁ - w₂) := by dsimp only [C]; ring
  have hD2 : nrmW k (ψs_hat z (u x + σhat_x) - ψs_hat z' (u x' + σhat_x')) ≤
      (C ^ (1 + α) * δ * max 1 (ℓf ^ alphatilde) / (ℓ - δ) ^ α * Mtilde +
        C_D2a + C_D2b2 + C_D2b3) * dist x x' ^ alphatilde * nrmW k v ^ α := by
    rw [show ψs_hat z (u x + σhat_x) - ψs_hat z' (u x' + σhat_x') =
        (ψs_hat z (u x + σhat_x) - ψs_hat z' (u x + σhat_x)) +
        (ψs_hat z' (u x + σhat_x) - ψs_hat z' (u x + σhat'_x)) +
        (ψs_hat z' (u x + σhat'_x) - ψs_hat z' (u x' + σhat'_x)) +
        (ψs_hat z' (u x' + σhat'_x) - ψs_hat z' (u x' + σhat_x')) by abel]
    have hD2a : nrmW k (ψs_hat z (u x + σhat_x) - ψs_hat z' (u x + σhat_x)) ≤
        C_D2a * dist x x' ^ alphatilde * nrmW k v ^ α := by
      have haB : nrmW k (ψs_hat z (u x + σhat_x) - ψs_hat z' (u x + σhat_x)) ≤
          2 * (1 + ε) * B_ψ := by
        linarith [hnrmW.sub_le k (ψs_hat z (u x + σhat_x)) (ψs_hat z' (u x + σhat_x)),
          hψs_bd z hfz_mem (u x + σhat_x), hψs_bd z' hfz'_mem (u x + σhat_x)]
      have halin : nrmW k (ψs_hat z (u x + σhat_x) - ψs_hat z' (u x + σhat_x)) ≤
          C_lin_ψ * dist x x' ^ γ * (C_u * nrmW k v + C_σ * nrmW k v ^ α) := by
        have hh := hψs_hold (idx m) (idx k) z z' (u x + σhat_x)
          (hW_sub m hfx) (hW_sub m hfx') (hW_sub k hfz_mem) (hW_sub k hfz'_mem)
        calc nrmW k (ψs_hat z (u x + σhat_x) - ψs_hat z' (u x + σhat_x))
            ≤ c₂ * ‖ψs_hat z (u x + σhat_x) - ψs_hat z' (u x + σhat_x)‖ := (hW_eqv k _).2
          _ ≤ c₂ * (M_ψs * dist z z' ^ γ * ‖u x + σhat_x‖) :=
              mul_le_mul_of_nonneg_left hh hc₂.le
          _ ≤ c₂ * (M_ψs * (ℓf ^ γ * dist x x' ^ γ) * (‖u x‖ + ‖σhat_x‖)) := by
              gcongr; exact norm_add_le _ _
          _ ≤ c₂ * (M_ψs * (ℓf ^ γ * dist x x' ^ γ) * (C_u * nrmW k v + C_σ * nrmW k v ^ α)) := by
              gcongr
          _ = C_lin_ψ * dist x x' ^ γ * (C_u * nrmW k v + C_σ * nrmW k v ^ α) := by
              dsimp only [C_lin_ψ]; ring
      exact interp_baseHolder_of_bound_and_lin_holder (hnrmW.nonneg k _) (by positivity)
        (by positivity) dist_nonneg hd1 (by positivity) (by positivity) hnv0 hα0 hα1
        halphatilde0 halphatilde haB halin
    have hD2b1 : nrmW k (ψs_hat z' (u x + σhat_x) - ψs_hat z' (u x + σhat'_x)) ≤
        (C ^ (1 + α) * δ * max 1 (ℓf ^ alphatilde) / (ℓ - δ) ^ α * Mtilde) *
          dist x x' ^ alphatilde * nrmW k v ^ α := by
      have hsub : (u x + σhat_x) - (u x + σhat'_x) = σhat_x - σhat'_x := by abel
      calc nrmW k (ψs_hat z' (u x + σhat_x) - ψs_hat z' (u x + σhat'_x))
          ≤ C * δ * nrmW m (σhat_x - σhat'_x) := by
            simpa only [hsub] using hψs_lip (u x + σhat_x) (u x + σhat'_x)
        _ ≤ C * δ * (max 1 (ℓf ^ alphatilde) * C ^ α / (ℓ - δ) ^ α * Mtilde *
              dist x x' ^ alphatilde * nrmW k v ^ α) :=
            mul_le_mul_of_nonneg_left hσ_diff1 (by positivity)
        _ = (C ^ (1 + α) * δ * max 1 (ℓf ^ alphatilde) / (ℓ - δ) ^ α * Mtilde) *
              dist x x' ^ alphatilde * nrmW k v ^ α := by
            rw [Real.rpow_add hC 1 α, Real.rpow_one]; ring
    have hD2b2 : nrmW k (ψs_hat z' (u x + σhat'_x) - ψs_hat z' (u x' + σhat'_x)) ≤
        C_D2b2 * dist x x' ^ alphatilde * nrmW k v ^ α := by
      have haB : nrmW k (ψs_hat z' (u x + σhat'_x) - ψs_hat z' (u x' + σhat'_x)) ≤
          2 * (1 + ε) * B_ψ := by
        linarith [hnrmW.sub_le k (ψs_hat z' (u x + σhat'_x)) (ψs_hat z' (u x' + σhat'_x)),
          hψs_bd z' hfz'_mem (u x + σhat'_x), hψs_bd z' hfz'_mem (u x' + σhat'_x)]
      have halin : nrmW k (ψs_hat z' (u x + σhat'_x) - ψs_hat z' (u x' + σhat'_x)) ≤
          C_lin_u_ψ * dist x x' ^ β * (1 * nrmW k v + 0 * nrmW k v ^ α) := by
        have hsub : (u x + σhat'_x) - (u x' + σhat'_x) = u x - u x' := by abel
        calc nrmW k (ψs_hat z' (u x + σhat'_x) - ψs_hat z' (u x' + σhat'_x))
            ≤ C * δ * nrmW m (u x - u x') := by
              simpa only [hsub] using hψs_lip (u x + σhat'_x) (u x' + σhat'_x)
          _ ≤ C * δ * (c₂ * C_inv_diff * c₁⁻¹ * dist x x' ^ β * nrmW k v) :=
              mul_le_mul_of_nonneg_left hu_diff_nrmW (by positivity)
          _ = C_lin_u_ψ * dist x x' ^ β * (1 * nrmW k v + 0 * nrmW k v ^ α) := by
              dsimp only [C_lin_u_ψ]; ring
      simpa only [add_zero] using interp_baseHolder_of_bound_and_lin_holder
        (hnrmW.nonneg k _) (by positivity) (by positivity) dist_nonneg hd1 one_pos.le le_rfl hnv0
        hα0 hα1 halphatilde0 (halphatilde.trans (mul_le_mul_of_nonneg_left hγβ hα0.le)) haB halin
    have hD2b3 : nrmW k (ψs_hat z' (u x' + σhat'_x) - ψs_hat z' (u x' + σhat_x')) ≤
        C_D2b3 * dist x x' ^ alphatilde * nrmW k v ^ α := by
      have hsub : (u x' + σhat'_x) - (u x' + σhat_x') = σhat'_x - σhat_x' := by abel
      have hdab :=
        hdist_rpow halphatilde0 (halphatilde.trans (mul_le_mul_of_nonneg_left hγβ hα0.le))
      calc nrmW k (ψs_hat z' (u x' + σhat'_x) - ψs_hat z' (u x' + σhat_x'))
          ≤ C * δ * nrmW m (σhat'_x - σhat_x') := by
            simpa only [hsub] using hψs_lip (u x' + σhat'_x) (u x' + σhat_x')
        _ ≤ C * δ * (((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * C_inv_diff * c₁⁻¹) ^ α) *
              dist x x' ^ (α * β) * nrmW k v ^ α) :=
            mul_le_mul_of_nonneg_left hσ_diff2 (by positivity)
        _ ≤ C * δ * (((1 + ε) * M * (1 - ε)⁻¹ ^ α * (c₂ * C_inv_diff * c₁⁻¹) ^ α) *
              dist x x' ^ alphatilde * nrmW k v ^ α) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdab (by positivity))
              (Real.rpow_nonneg hnv0 α)) (by positivity)
        _ = C_D2b3 * dist x x' ^ alphatilde * nrmW k v ^ α := by dsimp only [C_D2b3]; ring
    exact (hnrmW.add_le k _ _).trans ((add_le_add ((hnrmW.add_le k _ _).trans
      (add_le_add ((hnrmW.add_le k _ _).trans (add_le_add hD2a hD2b1)) hD2b2)) hD2b3).trans_eq
      (by ring))
  have hφs_bd : ∀ (y : X) (hy : f y ∈ W k) (w : F), nrmW k (φs_hat y w) ≤ (1 + ε) * B_φ :=
    fun y hy w ↦
      (nrmW_clm_le (hW_sub k hy) (hratio k (f y) hy) _).trans
        (mul_le_mul_of_nonneg_left
          ((hmax.proj_le (f y) _).trans (hφ.apply_le_bound y _)) h1p.le)
  have hD3 : nrmW k (φs_hat z (u x) - φs_hat z' (u x')) ≤
      (C_D3a + C_D3b) * dist x x' ^ alphatilde * nrmW k v ^ α := by
    rw [show φs_hat z (u x) - φs_hat z' (u x') =
        (φs_hat z (u x) - φs_hat z' (u x)) + (φs_hat z' (u x) - φs_hat z' (u x')) by abel]
    have hD3a : nrmW k (φs_hat z (u x) - φs_hat z' (u x)) ≤
        C_D3a * dist x x' ^ alphatilde * nrmW k v ^ α := by
      have haB : nrmW k (φs_hat z (u x) - φs_hat z' (u x)) ≤ 2 * (1 + ε) * B_φ := by
        linarith [hnrmW.sub_le k (φs_hat z (u x)) (φs_hat z' (u x)),
          hφs_bd z hfz_mem (u x), hφs_bd z' hfz'_mem (u x)]
      have halin : nrmW k (φs_hat z (u x) - φs_hat z' (u x)) ≤
          C_lin_φ * dist x x' ^ γ * (C_u * nrmW k v + 0 * nrmW k v ^ α) := by
        have hh := hφs_hold (idx m) (idx k) z z' (u x)
          (hW_sub m hfx) (hW_sub m hfx') (hW_sub k hfz_mem) (hW_sub k hfz'_mem)
        calc nrmW k (φs_hat z (u x) - φs_hat z' (u x)) ≤ c₂ * ‖φs_hat z (u x) - φs_hat z' (u x)‖ :=
              (hW_eqv k _).2
          _ ≤ c₂ * (M_φs * dist z z' ^ γ * ‖u x‖) := mul_le_mul_of_nonneg_left hh hc₂.le
          _ ≤ c₂ * (M_φs * (ℓf ^ γ * dist x x' ^ γ) * (C_u * nrmW k v)) := by gcongr
          _ = C_lin_φ * dist x x' ^ γ * (C_u * nrmW k v + 0 * nrmW k v ^ α) := by
              dsimp only [C_lin_φ]; ring
      simpa only [add_zero] using interp_baseHolder_of_bound_and_lin_holder
        (hnrmW.nonneg k _) (by positivity) (by positivity) dist_nonneg hd1 (by positivity) le_rfl
        hnv0 hα0 hα1 halphatilde0 halphatilde haB halin
    have hD3b : nrmW k (φs_hat z' (u x) - φs_hat z' (u x')) ≤
        C_D3b * dist x x' ^ alphatilde * nrmW k v ^ α := by
      have haB : nrmW k (φs_hat z' (u x) - φs_hat z' (u x')) ≤ 2 * (1 + ε) * B_φ := by
        linarith [hnrmW.sub_le k (φs_hat z' (u x)) (φs_hat z' (u x')),
          hφs_bd z' hfz'_mem (u x), hφs_bd z' hfz'_mem (u x')]
      have hlip : nrmW k (φs_hat z' (u x) - φs_hat z' (u x')) ≤ C * δ * nrmW m (u x - u x') := by
        rw [show φs_hat z' (u x) - φs_hat z' (u x') = (e (idx k)).continuousLinearMapAt ℝ (f z')
            (P (f z') (φ z' ((e (idx m)).symmL ℝ z' (u x)) -
              φ z' ((e (idx m)).symmL ℝ z' (u x')))) by simp only [φs_hat, ← map_sub]]
        calc nrmW k ((e (idx k)).continuousLinearMapAt ℝ (f z') _)
            ≤ (1 + ε) * nrm (f z') (P (f z') _) :=
              nrmW_clm_le (hW_sub k hfz'_mem) (hratio k (f z') hfz'_mem) _
          _ ≤ (1 + ε) * nrm (f z') (φ z' ((e (idx m)).symmL ℝ z' (u x)) -
                φ z' ((e (idx m)).symmL ℝ z' (u x'))) :=
              mul_le_mul_of_nonneg_left (hmax.proj_le (f z') _) h1p.le
          _ ≤ (1 + ε) * (δ * nrm z' ((e (idx m)).symmL ℝ z' (u x) -
                (e (idx m)).symmL ℝ z' (u x'))) :=
              mul_le_mul_of_nonneg_left (hφ.lipschitz z' _ _) h1p.le
          _ ≤ (1 + ε) * (δ * ((1 - ε)⁻¹ * nrmW m (u x - u x'))) := by
              rw [← map_sub]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                ((le_inv_mul_iff₀ h1m).mpr (hratio m z' hfx' _).1) hδ0) h1p.le
          _ = C * δ * nrmW m (u x - u x') := by dsimp only [C]; ring
      have halin : nrmW k (φs_hat z' (u x) - φs_hat z' (u x')) ≤
          C_lin_u_ψ * dist x x' ^ β * (1 * nrmW k v + 0 * nrmW k v ^ α) :=
        hlip.trans ((mul_le_mul_of_nonneg_left hu_diff_nrmW (by positivity)).trans_eq
          (by dsimp only [C_lin_u_ψ]; ring))
      simpa only [add_zero] using interp_baseHolder_of_bound_and_lin_holder
        (hnrmW.nonneg k _) (by positivity) (by positivity) dist_nonneg hd1 one_pos.le le_rfl hnv0
        hα0 hα1 halphatilde0 (halphatilde.trans (mul_le_mul_of_nonneg_left hγβ hα0.le)) haB halin
    exact (hnrmW.add_le k _ _).trans ((add_le_add hD3a hD3b).trans_eq (by ring))
  exact (hnrmW.sub_le k _ _).trans ((add_le_add ((hnrmW.add_le k _ _).trans
    (add_le_add hD1 hD2)) hD3).trans_eq (by dsimp only [C_S]; ring))

end StableStepAndInverseDiff

end Papers.arxiv_2607_26603
