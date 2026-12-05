module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.SchattenFlattenings

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Compact Operator Separability, Finite-Rank Exhaustions, and Flattening Operations

Provides Banach-space separability and completeness of compact operators between separable real
Hilbert spaces, countable finite-rank orthonormal exhaustions, algebraic and compression
operations on `FourLinearForm` and `FourFlatteningSystem`, left-leg symmetrization, and canonical
finite-rank compression operators valued in `↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)`.

## Main declarations

* `Papers.arxiv_2606_26065.countable_of_orthonormal_separableSpace`,
  `Papers.arxiv_2606_26065.completeSpace_compactOperator`,
  `Papers.arxiv_2606_26065.rankOneCompact`,
  `Papers.arxiv_2606_26065.separableSpace_compactOperator`: countability of orthonormal families,
  completeness and separability of `↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)`.
* `Papers.arxiv_2606_26065.starProjection_span_orthonormal_apply`,
  `Papers.arxiv_2606_26065.exists_finiteRankProjection_exhaustion`: orthonormal projection formula
  and monotone finite-rank exhaustion converging strongly to the identity.
* `Papers.arxiv_2606_26065.addFourFlattening`, `Papers.arxiv_2606_26065.negFourFlattening`,
  `Papers.arxiv_2606_26065.subFourFlattening`, `Papers.arxiv_2606_26065.smulFourFlattening`,
  `Papers.arxiv_2606_26065.compressionFourFlattening`,
  `Papers.arxiv_2606_26065.gauge_compressionFourFlattening_sub_le`,
  `Papers.arxiv_2606_26065.symmetrizeLeft`, `Papers.arxiv_2606_26065.symmetrizeLeftFlattening`,
  `Papers.arxiv_2606_26065.schatten_symmetrizeLeftFlattening_sum_le`,
  `Papers.arxiv_2606_26065.maxFlatteningSchattenNorm_symmetrizeLeftFlattening_le`.
* `Papers.arxiv_2606_26065.finiteCompressionOp`,
  `Papers.arxiv_2606_26065.finiteCompressionDecoupledChaos`,
  `Papers.arxiv_2606_26065.finiteCompressionWickChaos`,
  `Papers.arxiv_2606_26065.finiteCompressionDecoupledChaos_eq_super`,
  `Papers.arxiv_2606_26065.finiteCompressionWickChaos_eq_super`.

## Source correspondence

Supports the separable compact-operator extension and finite-rank compression arguments in
Section 2.1 of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory TauCeti TauCeti.OperatorIdealFamily

namespace Papers.arxiv_2606_26065

/-! ### 1. Separability and Completeness of Compact Operators -/

section CompactSeparability

/-- Every orthonormal family in a separable real inner product space is countable. -/
theorem countable_of_orthonormal_separableSpace {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [TopologicalSpace.SeparableSpace U]
    {ι : Type*} {v : ι → U} (hv : Orthonormal ℝ v) : Countable ι := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense U
  have hpick : ∀ i : ι, ∃ d ∈ D, dist (v i) d < 1 / 2 := fun i ↦ by
    obtain ⟨d, hdball, hdD⟩ :=
      hD_dense.inter_open_nonempty (Metric.ball (v i) (1 / 2)) Metric.isOpen_ball
        ⟨v i, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨d, hdD, by simpa [Metric.mem_ball, dist_comm] using hdball⟩
  choose d hdD hd_dist using hpick
  have hf_inj : Function.Injective (fun i : ι ↦ (⟨d i, hdD i⟩ : D)) := by
    intro i j hij
    by_contra hne
    have hlt : ‖v i - v j‖ < 1 := by
      calc ‖v i - v j‖ = dist (v i) (v j) := (dist_eq_norm _ _).symm
        _ ≤ dist (v i) (d i) + dist (d j) (v j) := by
          have hdeq : d i = d j := congrArg Subtype.val hij
          rw [hdeq]; exact dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := by rw [dist_comm (d j) (v j)]; exact add_lt_add (hd_dist i) (hd_dist j)
        _ = 1 := by norm_num
    have hsq_lt : ‖v i - v j‖ ^ 2 < 1 := by
      simpa using sq_lt_sq' (by linarith [norm_nonneg (v i - v j)]) hlt
    have hsq_eq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hne]; norm_num
    linarith
  have : Countable D := hD_cnt.to_subtype
  exact Function.Injective.countable hf_inj

/-- Completeness of the subspace of compact operators `↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)`. -/
theorem completeSpace_compactOperator {𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒞] [NormedSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [NormedSpace ℝ ℰ] [CompleteSpace ℰ] :
    CompleteSpace ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
  isClosed_setOfPred_isCompactOperator.completeSpace_coe

/-- Rank-one operator `(innerSL ℝ u).smulRight v` bundled as a compact operator. -/
def rankOneCompact {𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    (u : 𝒞) (v : ℰ) : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
  ⟨(innerSL ℝ u).smulRight v, by
    change IsCompactOperator ((innerSL ℝ u).smulRight v)
    have hfin : Module.Finite ℝ (LinearMap.range (((innerSL ℝ u).smulRight v : 𝒞 →L[ℝ] ℰ) :
        𝒞 →ₗ[ℝ] ℰ)) := by
      have : FiniteDimensional ℝ (Submodule.span ℝ ({v} : Set ℰ)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v)
      exact Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ {v}) fun _ ⟨x, hx⟩ ↦ by
        rw [← hx]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)⟩

/-- Coercion of `rankOneCompact` to `𝒞 →L[ℝ] ℰ`. -/
@[simp, grind =]
lemma coe_rankOneCompact {𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    (u : 𝒞) (v : ℰ) :
    ((rankOneCompact u v : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ) =
      (innerSL ℝ u).smulRight v := by
  unfold rankOneCompact; rfl

private lemma eq_sum_rankOne_finiteRank {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (R : U →L[ℝ] V) (hR : Module.Finite ℝ (LinearMap.range (R : U →ₗ[ℝ] V))) :
    let W := LinearMap.range (R : U →ₗ[ℝ] V)
    let b := stdOrthonormalBasis ℝ W
    R = ∑ i : Fin (Module.finrank ℝ W),
      (innerSL ℝ (ContinuousLinearMap.adjoint R (b i : V))).smulRight (b i : V) := by
  intro W b; ext x
  have hRx : R x ∈ W := LinearMap.mem_range_self (R : U →ₗ[ℝ] V) x
  have hsum : (⟨R x, hRx⟩ : W) = ∑ i : Fin (Module.finrank ℝ W), b.repr ⟨R x, hRx⟩ i • b i :=
    (b.sum_repr ⟨R x, hRx⟩).symm
  have hval : R x = ∑ i : Fin (Module.finrank ℝ W), ⟪(b i : V), R x⟫ • (b i : V) := by
    simpa [b.repr_apply_apply] using congrArg Subtype.val hsum
  rw [hval]
  simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.adjoint_inner_left]

private lemma norm_smulRight_innerSL_sub_le {𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    (u u' : 𝒞) (v v' : ℰ) :
    ‖(innerSL ℝ u).smulRight v - (innerSL ℝ u').smulRight v'‖ ≤
      ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖ := by
  have hdecomp : (innerSL ℝ u).smulRight v - (innerSL ℝ u').smulRight v' =
      (innerSL ℝ (u - u')).smulRight v + (innerSL ℝ u').smulRight (v - v') := by
    ext x
    simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  simp only [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  exact le_rfl

private lemma exists_rat_sum_approx_hilbertBasis {U ι : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (b : HilbertBasis ι ℝ U) (u : U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset ι) (q : ι → ℚ), ‖u - ∑ i ∈ s, (q i : ℝ) • b i‖ < δ := by
  classical
  have hsum : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, b.repr u i • b i) atTop (𝓝 u) := by
    have h := b.hasSum_repr u
    rwa [HasSum, SummationFilter.unconditional_filter] at h
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.1 hsum (δ / 2) (by positivity)
  have h1 : ‖u - ∑ i ∈ s₀, b.repr u i • b i‖ < δ / 2 := by
    rw [← dist_eq_norm, dist_comm]; exact hs₀ s₀ le_rfl
  let η : ℝ := δ / (2 * ((s₀.card : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hq : ∀ i : ι, ∃ q : ℚ, |b.repr u i - (q : ℝ)| < η := fun i ↦ by
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (b.repr u i) η hη
    exact ⟨q, by simpa [Real.dist_eq] using hq⟩
  choose q hq_dist using hq
  refine ⟨s₀, q, ?_⟩
  have h2 : ‖∑ i ∈ s₀, b.repr u i • b i - ∑ i ∈ s₀, (q i : ℝ) • b i‖ < δ / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i ∈ s₀, (b.repr u i • b i - (q i : ℝ) • b i)‖
        ≤ ∑ i ∈ s₀, ‖b.repr u i • b i - (q i : ℝ) • b i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s₀, |b.repr u i - (q i : ℝ)| := Finset.sum_congr rfl fun i _ ↦ by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
      _ ≤ ∑ _ ∈ s₀, η := Finset.sum_le_sum fun i _ ↦ (hq_dist i).le
      _ = (s₀.card : ℝ) * η := by simp
      _ < δ / 2 := by
          dsimp only [η]
          calc (s₀.card : ℝ) * (δ / (2 * ((s₀.card : ℝ) + 1)))
              = ((s₀.card : ℝ) / ((s₀.card : ℝ) + 1)) * (δ / 2) := by field_simp
            _ < 1 * (δ / 2) := by gcongr; rw [div_lt_one (by positivity)]; linarith
            _ = δ / 2 := one_mul _
  calc ‖u - ∑ i ∈ s₀, (q i : ℝ) • b i‖
      = ‖(u - ∑ i ∈ s₀, b.repr u i • b i) +
          (∑ i ∈ s₀, b.repr u i • b i - ∑ i ∈ s₀, (q i : ℝ) • b i)‖ := by congr 1; abel
    _ ≤ ‖u - ∑ i ∈ s₀, b.repr u i • b i‖ +
          ‖∑ i ∈ s₀, b.repr u i • b i - ∑ i ∈ s₀, (q i : ℝ) • b i‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

/-- Separability of `↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)` for separable Hilbert spaces. -/
theorem separableSpace_compactOperator {𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
    [TopologicalSpace.SeparableSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
    [TopologicalSpace.SeparableSpace ℰ] :
    TopologicalSpace.SeparableSpace ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) := by
  classical
  obtain ⟨wC, bC, _⟩ := exists_hilbertBasis ℝ 𝒞
  obtain ⟨wE, bE, _⟩ := exists_hilbertBasis ℝ ℰ
  have _ : Countable wC := countable_of_orthonormal_separableSpace bC.orthonormal
  have _ : Countable wE := countable_of_orthonormal_separableSpace bE.orthonormal
  let φ : List (wC × wE × ℚ) → ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
    fun l ↦ (l.map fun p ↦ (p.2.2 : ℝ) • rankOneCompact (bC p.1) (bE p.2.1)).sum
  refine ⟨⟨Set.range φ, Set.countable_range φ, Metric.dense_iff.mpr fun T ε hε ↦ ?_⟩⟩
  have hT_sv := IsCompactOperator.tendsto_singularValue (T := (T : 𝒞 →L[ℝ] ℰ)) T.2
  obtain ⟨Rseq, hRseq_rank, hRseq_tendsto⟩ :=
    ContinuousLinearMap.tendsto_singularValue_nhds_zero_iff.mp hT_sv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hRseq_tendsto (ε / 2) (by positivity)
  set R : 𝒞 →L[ℝ] ℰ := Rseq N
  have hTR : ‖(T : 𝒞 →L[ℝ] ℰ) - R‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]; exact hN N le_rfl
  have hR_fin : Module.Finite ℝ (LinearMap.range (R : 𝒞 →ₗ[ℝ] ℰ)) :=
    Module.rank_lt_aleph0_iff.mp ((hRseq_rank N).trans_lt (Cardinal.natCast_lt_aleph0))
  set W := LinearMap.range (R : 𝒞 →ₗ[ℝ] ℰ)
  set n : ℕ := Module.finrank ℝ W
  let bW := stdOrthonormalBasis ℝ W
  let u : Fin n → 𝒞 := fun k ↦ ContinuousLinearMap.adjoint R (bW k : ℰ)
  let v : Fin n → ℰ := fun k ↦ (bW k : ℰ)
  have hR_eq : R = ∑ k : Fin n, (innerSL ℝ (u k)).smulRight (v k) :=
    eq_sum_rankOne_finiteRank R hR_fin
  have hv_norm : ∀ k : Fin n, ‖v k‖ = 1 :=
    fun k ↦ (Submodule.norm_coe (bW k)).trans (bW.orthonormal.1 k)
  set δ₁ : ℝ := min 1 (ε / (4 * ((n : ℝ) + 1)))
  set M : ℝ := ∑ k : Fin n, ‖u k‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  set δ₂ : ℝ := ε / (4 * ((n : ℝ) + 1) * (M + 1))
  choose sC qC hsC using fun k ↦
    exists_rat_sum_approx_hilbertBasis bC (u k) (by positivity : 0 < δ₁)
  choose sE qE hsE using fun k ↦
    exists_rat_sum_approx_hilbertBasis bE (v k) (by positivity : 0 < δ₂)
  let idx := (Finset.univ : Finset (Fin n)).sigma fun k ↦ sC k ×ˢ sE k
  let l : List (wC × wE × ℚ) := idx.toList.map fun ⟨k, i, j⟩ ↦ (i, j, qC k i * qE k j)
  refine ⟨φ l, ?_, ⟨l, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖(φ l : 𝒞 →L[ℝ] ℰ) - (T : 𝒞 →L[ℝ] ℰ)‖ < ε
  have hφl_coe : ((φ l : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ) =
      ∑ k : Fin n, (innerSL ℝ (∑ i ∈ sC k, (qC k i : ℝ) • bC i)).smulRight
        (∑ j ∈ sE k, (qE k j : ℝ) • bE j) := by
    have hcoe_sum : ∀ ls : List (wC × wE × ℚ),
        ((φ ls : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ) =
          (ls.map fun p ↦ (p.2.2 : ℝ) • ((innerSL ℝ (bC p.1)).smulRight (bE p.2.1))).sum := by
      intro ls; induction ls with
      | nil => simp [φ]
      | cons a ls ih =>
        simp only [φ, List.map_cons, List.sum_cons, Submodule.coe_add, Submodule.coe_smul,
          coe_rankOneCompact] at ih ⊢
        congr 1
    rw [hcoe_sum l]; dsimp only [l]
    rw [List.map_map, Finset.sum_map_toList, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_product]
    ext x
    simp only [Function.comp_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, sum_inner,
      real_inner_smul_left, Finset.sum_mul, Finset.sum_smul, Finset.smul_sum, smul_smul,
      Rat.cast_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ring
  have hR_app : ‖(φ l : 𝒞 →L[ℝ] ℰ) - R‖ < ε / 2 := by
    rw [hφl_coe, hR_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin n,
            ((innerSL ℝ (∑ i ∈ sC k, (qC k i : ℝ) • bC i)).smulRight
                (∑ j ∈ sE k, (qE k j : ℝ) • bE j) -
              (innerSL ℝ (u k)).smulRight (v k))‖
        ≤ ∑ k : Fin n,
            ‖(innerSL ℝ (u k)).smulRight (v k) -
              (innerSL ℝ (∑ i ∈ sC k, (qC k i : ℝ) • bC i)).smulRight
                (∑ j ∈ sE k, (qE k j : ℝ) • bE j)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ norm_sub_rev _ _)
      _ ≤ ∑ k : Fin n,
            (‖u k - ∑ i ∈ sC k, (qC k i : ℝ) • bC i‖ * ‖v k‖ +
              ‖∑ i ∈ sC k, (qC k i : ℝ) • bC i‖ *
                ‖v k - ∑ j ∈ sE k, (qE k j : ℝ) • bE j‖) :=
          Finset.sum_le_sum fun k _ ↦ norm_smulRight_innerSL_sub_le _ _ _ _
      _ ≤ ∑ k : Fin n, (δ₁ * 1 + (‖u k‖ + 1) * δ₂) := by
          refine Finset.sum_le_sum fun k _ ↦ add_le_add ?_ ?_
          · rw [hv_norm k]; exact mul_le_mul_of_nonneg_right (hsC k).le zero_le_one
          · have hu'_le : ‖∑ i ∈ sC k, (qC k i : ℝ) • bC i‖ ≤ ‖u k‖ + 1 := by
              have h1 := norm_sub_le (u k) (u k - ∑ i ∈ sC k, (qC k i : ℝ) • bC i)
              have h2 : u k - (u k - ∑ i ∈ sC k, (qC k i : ℝ) • bC i) =
                  ∑ i ∈ sC k, (qC k i : ℝ) • bC i := by abel
              rw [h2] at h1; linarith [h1, (hsC k).trans_le (min_le_left _ _)]
            exact mul_le_mul hu'_le (hsE k).le (norm_nonneg _) (by positivity)
      _ = (n : ℝ) * δ₁ + (M + (n : ℝ)) * δ₂ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, ← Finset.sum_mul, M]
      _ ≤ (n : ℝ) * (ε / (4 * ((n : ℝ) + 1))) + (M + (n : ℝ)) * δ₂ := by
          gcongr; exact min_le_right _ _
      _ < ε / 4 + ε / 4 := by
          have hn1 : (n : ℝ) < (n : ℝ) + 1 := lt_add_one _
          have h1 : (n : ℝ) * (ε / (4 * ((n : ℝ) + 1))) < ε / 4 := by
            calc (n : ℝ) * (ε / (4 * ((n : ℝ) + 1)))
                = ((n : ℝ) / ((n : ℝ) + 1)) * (ε / 4) := by field_simp
              _ < 1 * (ε / 4) := by gcongr; rw [div_lt_one (by positivity)]; exact hn1
              _ = ε / 4 := one_mul _
          have h2 : (M + (n : ℝ)) * δ₂ ≤ (M + ((n : ℝ) + 1)) * δ₂ := by gcongr
          have h3 : (M + ((n : ℝ) + 1)) * δ₂ ≤ ε / 4 := by
            dsimp only [δ₂]
            have hM1 : M + ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * (M + 1) := by nlinarith
            calc (M + ((n : ℝ) + 1)) * (ε / (4 * ((n : ℝ) + 1) * (M + 1)))
                ≤ ((n : ℝ) + 1) * (M + 1) * (ε / (4 * ((n : ℝ) + 1) * (M + 1))) := by gcongr
              _ = ε / 4 := by field_simp
          linarith
      _ = ε / 2 := by ring
  calc ‖(φ l : 𝒞 →L[ℝ] ℰ) - (T : 𝒞 →L[ℝ] ℰ)‖
      = ‖((φ l : 𝒞 →L[ℝ] ℰ) - R) + (R - (T : 𝒞 →L[ℝ] ℰ))‖ := by congr 1; abel
    _ ≤ ‖(φ l : 𝒞 →L[ℝ] ℰ) - R‖ + ‖(T : 𝒞 →L[ℝ] ℰ) - R‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_sub_rev R])
    _ < ε / 2 + ε / 2 := add_lt_add hR_app hTR
    _ = ε := add_halves ε

end CompactSeparability

/-! ### 2. Countable Finite-Rank Orthonormal Exhaustions -/

section FiniteRankExhaustion

/-- Explicit formula for the orthogonal projection onto the span of a finite orthonormal family. -/
theorem starProjection_span_orthonormal_apply {U ι : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι]
    {v : ι → U} (hv : Orthonormal ℝ v)
    [(Submodule.span ℝ (Set.range v)).HasOrthogonalProjection] (x : U) :
    (Submodule.span ℝ (Set.range v)).starProjection x = ∑ i : ι, ⟪x, v i⟫ • v i := by
  classical
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := Submodule.span ℝ (Set.range v)) ?_ ?_
  · exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro y hy
    refine Submodule.span_induction (p := fun z _ ↦ ⟪x - ∑ i : ι, ⟪x, v i⟫ • v i, z⟫ = 0)
      ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hy
    rintro _ ⟨j, rfl⟩
    rw [inner_sub_left, sum_inner]
    simp [real_inner_smul_left, orthonormal_iff_ite.mp hv]

/-- Coercion of `stdOrthonormalBasis ℝ J` to the ambient Hilbert space is orthonormal. -/
lemma orthonormal_stdOrthonormalBasis_coe {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (J : Submodule ℝ U) [FiniteDimensional ℝ J] :
    Orthonormal ℝ (fun i : Fin (Module.finrank ℝ J) ↦ (stdOrthonormalBasis ℝ J i : U)) := by
  let b := stdOrthonormalBasis ℝ J; rw [orthonormal_iff_ite]; intro i j
  exact (J.coe_inner (b i) (b j)).trans (orthonormal_iff_ite.mp b.orthonormal i j)

/-- Range of the coerced `stdOrthonormalBasis ℝ J` spans `J`. -/
lemma span_stdOrthonormalBasis_coe {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (J : Submodule ℝ U) [FiniteDimensional ℝ J] :
    Submodule.span ℝ
        (Set.range fun i : Fin (Module.finrank ℝ J) ↦ (stdOrthonormalBasis ℝ J i : U)) = J := by
  let b := stdOrthonormalBasis ℝ J
  refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).2)) fun x hx ↦ ?_
  have hval := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hval; rw [hval]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Orthogonal projection onto a subspace `K ≤ J` expanded in an orthonormal basis of `J`. -/
lemma starProjection_le_eq_sum_orthonormal {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {K J : Submodule ℝ U} [K.HasOrthogonalProjection]
    [J.HasOrthogonalProjection] (hKJ : K ≤ J) {n : ℕ} {u : Fin n → U} (hu : Orthonormal ℝ u)
    (hu_sp : Submodule.span ℝ (Set.range u) = J) (x : U) :
    K.starProjection x = ∑ i : Fin n, ⟪x, u i⟫ • K.starProjection (u i) := by
  have h1 : K.starProjection x = K.starProjection (J.starProjection x) :=
    (Subtype.ext_iff.mp (Submodule.orthogonalProjectionOnto_starProjection_of_le hKJ x)).symm
  have hJu : J.starProjection x = ∑ i : Fin n, ⟪x, u i⟫ • u i := by
    subst hu_sp; exact starProjection_span_orthonormal_apply hu x
  rw [h1, hJu, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

/-- Every separable real Hilbert space admits a monotone exhaustion by finite-dimensional
subspaces spanned by orthonormal tuples whose orthogonal projections converge strongly to `id`. -/
theorem exists_finiteRankProjection_exhaustion (U : Type*)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U] :
    ∃ (mDim : ℕ → ℕ) (basis : ∀ m, Fin (mDim m) → U),
      (∀ m, Orthonormal ℝ (basis m)) ∧
      Monotone (fun m ↦ Submodule.span ℝ (Set.range (basis m))) ∧
      ∀ (K : ℕ → Submodule ℝ U) [∀ m, (K m).HasOrthogonalProjection],
        (∀ m, K m = Submodule.span ℝ (Set.range (basis m))) →
        ∀ u : U, Tendsto (fun m ↦ (K m).starProjection u) atTop (𝓝 u) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ U
  have _ : Countable w := countable_of_orthonormal_separableSpace b.orthonormal
  let enc : Encodable w := Encodable.ofCountable w
  let S : ℕ → Finset w := fun m ↦ (Finset.range m).biUnion fun k ↦ (enc.decode k).toFinset
  have hS_mono : Monotone S := fun m n hmn ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hmn)
  let mDim : ℕ → ℕ := fun m ↦ Fintype.card (S m)
  let e : ∀ m, Fin (mDim m) ≃ S m := fun m ↦ (Fintype.equivFin (S m)).symm
  let basis : ∀ m, Fin (mDim m) → U := fun m i ↦ b ((e m i).1)
  have hRange (m : ℕ) : Set.range (basis m) = b '' (S m : Set w) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨(e m i).1, (e m i).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨(e m).symm ⟨i, hi⟩, by simp [basis]⟩
  have hOrtho : ∀ m, Orthonormal ℝ (basis m) := fun m ↦
    b.orthonormal.comp _ (Subtype.val_injective.comp (e m).injective)
  have hMono : Monotone (fun m ↦ Submodule.span ℝ (Set.range (basis m))) := fun m n hmn ↦ by
    dsimp only; rw [hRange m, hRange n]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (hS_mono hmn)))
  have hDense : ⊤ ≤ (⨆ m, Submodule.span ℝ (Set.range (basis m))).topologicalClosure := by
    rw [← b.dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have hi_mem : i ∈ S (enc.encode i + 1) :=
      Finset.mem_biUnion.mpr ⟨enc.encode i, Finset.mem_range.mpr (Nat.lt_succ_self _), by
        simp [enc.encodek i]⟩
    have hbi : b i ∈ Submodule.span ℝ (Set.range (basis (enc.encode i + 1))) := by
      rw [hRange]; exact Submodule.subset_span ⟨i, hi_mem, rfl⟩
    exact SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem (enc.encode i + 1) hbi)
  refine ⟨mDim, basis, hOrtho, hMono, fun K _ hK u ↦ ?_⟩
  have hK_mono : Monotone K := fun m n hmn ↦ by rw [hK m, hK n]; exact hMono hmn
  have hK_dense : ⊤ ≤ (⨆ m, K m).topologicalClosure := by simpa [hK] using hDense
  exact Submodule.starProjection_tendsto_self K hK_mono u hK_dense

end FiniteRankExhaustion

/-! ### 3. Algebra, Compression, and Symmetrization of Flattenings -/

section FlatteningAlgebra

private lemma adjoint_starProjection_eq {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (K : Submodule ℝ U) [K.HasOrthogonalProjection] :
    ContinuousLinearMap.adjoint K.starProjection = K.starProjection :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr K.starProjection_isSymmetric

variable {𝒜 ℬ 𝒞 ℰ : Type*}
  [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]

/-- Sum of two four-flattening systems. -/
def addFourFlattening {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    FourFlatteningSystem (H₁ + H₂) where
  f1 := F₁.f1 + F₂.f1; f2 := F₁.f2 + F₂.f2; f3 := F₁.f3 + F₂.f3; f4 := F₁.f4 + F₂.f4
  inner_f1 a b c e := by simp [inner_add_left, F₁.inner_f1, F₂.inner_f1]
  inner_f2 a b c e := by simp [inner_add_left, F₁.inner_f2, F₂.inner_f2]
  inner_f3 a b c e := by simp [inner_add_left, F₁.inner_f3, F₂.inner_f3]
  inner_f4 a b c e := by simp [inner_add_left, F₁.inner_f4, F₂.inner_f4]

@[simp] lemma addFourFlattening_f1 {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    (addFourFlattening F₁ F₂).f1 = F₁.f1 + F₂.f1 := by unfold addFourFlattening; rfl
@[simp] lemma addFourFlattening_f2 {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    (addFourFlattening F₁ F₂).f2 = F₁.f2 + F₂.f2 := by unfold addFourFlattening; rfl
@[simp] lemma addFourFlattening_f3 {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    (addFourFlattening F₁ F₂).f3 = F₁.f3 + F₂.f3 := by unfold addFourFlattening; rfl
@[simp] lemma addFourFlattening_f4 {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    (addFourFlattening F₁ F₂).f4 = F₁.f4 + F₂.f4 := by unfold addFourFlattening; rfl

/-- Negation of a four-flattening system. -/
def negFourFlattening {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) :
    FourFlatteningSystem (-H) where
  f1 := -F.f1; f2 := -F.f2; f3 := -F.f3; f4 := -F.f4
  inner_f1 a b c e := by simp [F.inner_f1]
  inner_f2 a b c e := by simp [F.inner_f2]
  inner_f3 a b c e := by simp [F.inner_f3]
  inner_f4 a b c e := by simp [F.inner_f4]

@[simp] lemma negFourFlattening_f1 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) :
    (negFourFlattening F).f1 = -F.f1 := by unfold negFourFlattening; rfl
@[simp] lemma negFourFlattening_f2 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) :
    (negFourFlattening F).f2 = -F.f2 := by unfold negFourFlattening; rfl
@[simp] lemma negFourFlattening_f3 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) :
    (negFourFlattening F).f3 = -F.f3 := by unfold negFourFlattening; rfl
@[simp] lemma negFourFlattening_f4 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) :
    (negFourFlattening F).f4 = -F.f4 := by unfold negFourFlattening; rfl

/-- Difference of two four-flattening systems. -/
def subFourFlattening {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    FourFlatteningSystem (H₁ - H₂) where
  f1 := F₁.f1 - F₂.f1; f2 := F₁.f2 - F₂.f2; f3 := F₁.f3 - F₂.f3; f4 := F₁.f4 - F₂.f4
  inner_f1 a b c e := by simp [inner_sub_left, F₁.inner_f1, F₂.inner_f1]
  inner_f2 a b c e := by simp [inner_sub_left, F₁.inner_f2, F₂.inner_f2]
  inner_f3 a b c e := by simp [inner_sub_left, F₁.inner_f3, F₂.inner_f3]
  inner_f4 a b c e := by simp [inner_sub_left, F₁.inner_f4, F₂.inner_f4]

@[simp] lemma subFourFlattening_f1 {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    (subFourFlattening F₁ F₂).f1 = F₁.f1 - F₂.f1 := by unfold subFourFlattening; rfl
@[simp] lemma subFourFlattening_f2 {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    (subFourFlattening F₁ F₂).f2 = F₁.f2 - F₂.f2 := by unfold subFourFlattening; rfl
@[simp] lemma subFourFlattening_f3 {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    (subFourFlattening F₁ F₂).f3 = F₁.f3 - F₂.f3 := by unfold subFourFlattening; rfl
@[simp] lemma subFourFlattening_f4 {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    (subFourFlattening F₁ F₂).f4 = F₁.f4 - F₂.f4 := by unfold subFourFlattening; rfl

/-- Scalar multiple of a four-flattening system. -/
def smulFourFlattening (c : ℝ) {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H) :
    FourFlatteningSystem (c • H) where
  f1 := c • F.f1; f2 := c • F.f2; f3 := c • F.f3; f4 := c • F.f4
  inner_f1 a b d e := by simp [real_inner_smul_left, F.inner_f1]
  inner_f2 a b d e := by simp [real_inner_smul_left, F.inner_f2]
  inner_f3 a b d e := by simp [real_inner_smul_left, F.inner_f3]
  inner_f4 a b d e := by simp [real_inner_smul_left, F.inner_f4]

@[simp] lemma smulFourFlattening_f1 (c : ℝ) {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) :
    (smulFourFlattening c F).f1 = c • F.f1 := by unfold smulFourFlattening; rfl
@[simp] lemma smulFourFlattening_f2 (c : ℝ) {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) :
    (smulFourFlattening c F).f2 = c • F.f2 := by unfold smulFourFlattening; rfl
@[simp] lemma smulFourFlattening_f3 (c : ℝ) {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) :
    (smulFourFlattening c F).f3 = c • F.f3 := by unfold smulFourFlattening; rfl
@[simp] lemma smulFourFlattening_f4 (c : ℝ) {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) :
    (smulFourFlattening c F).f4 = c • F.f4 := by unfold smulFourFlattening; rfl

/-- Compression of a four-flattening system onto four orthogonal-projection subspaces. -/
def compressionFourFlattening {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection] :
    FourFlatteningSystem
      (fourLinearFormCompression H KA.starProjection KB.starProjection
        KC.starProjection KE.starProjection) where
  f1 := KE.starProjection ∘L F.f1 ∘L
    hilbertTensorMap (hilbertTensorMap KA.starProjection KB.starProjection) KC.starProjection
  f2 := KC.starProjection ∘L F.f2 ∘L
    hilbertTensorMap (hilbertTensorMap KA.starProjection KB.starProjection) KE.starProjection
  f3 := hilbertTensorMap KB.starProjection KE.starProjection ∘L F.f3 ∘L
    hilbertTensorMap KA.starProjection KC.starProjection
  f4 := hilbertTensorMap KA.starProjection KE.starProjection ∘L F.f4 ∘L
    hilbertTensorMap KB.starProjection KC.starProjection
  inner_f1 a b c e := by
    simp [← ContinuousLinearMap.adjoint_inner_right, adjoint_starProjection_eq, F.inner_f1]
  inner_f2 a b c e := by
    simp [← ContinuousLinearMap.adjoint_inner_right, adjoint_starProjection_eq, F.inner_f2]
  inner_f3 a b c e := by
    simp [← ContinuousLinearMap.adjoint_inner_right, adjoint_starProjection_eq, F.inner_f3]
  inner_f4 a b c e := by
    simp [← ContinuousLinearMap.adjoint_inner_right, adjoint_starProjection_eq, F.inner_f4]

@[simp] lemma compressionFourFlattening_f1 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection] :
    (compressionFourFlattening F KA KB KC KE).f1 =
      KE.starProjection ∘L F.f1 ∘L
        hilbertTensorMap (hilbertTensorMap KA.starProjection KB.starProjection)
          KC.starProjection := by unfold compressionFourFlattening; rfl

@[simp] lemma compressionFourFlattening_f2 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection] :
    (compressionFourFlattening F KA KB KC KE).f2 =
      KC.starProjection ∘L F.f2 ∘L
        hilbertTensorMap (hilbertTensorMap KA.starProjection KB.starProjection)
          KE.starProjection := by unfold compressionFourFlattening; rfl

@[simp] lemma compressionFourFlattening_f3 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection] :
    (compressionFourFlattening F KA KB KC KE).f3 =
      hilbertTensorMap KB.starProjection KE.starProjection ∘L F.f3 ∘L
        hilbertTensorMap KA.starProjection KC.starProjection := by
  unfold compressionFourFlattening; rfl

@[simp] lemma compressionFourFlattening_f4 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection] :
    (compressionFourFlattening F KA KB KC KE).f4 =
      hilbertTensorMap KA.starProjection KE.starProjection ∘L F.f4 ∘L
        hilbertTensorMap KB.starProjection KC.starProjection := by
  unfold compressionFourFlattening; rfl

lemma isSchatten_addFourFlattening {r : ℝ} {hr1 : 1 ≤ r} {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    {F₁ : FourFlatteningSystem H₁} {F₂ : FourFlatteningSystem H₂}
    (h₁ : IsSchatten r hr1 F₁.f1 ∧ IsSchatten r hr1 F₁.f2 ∧
      IsSchatten r hr1 F₁.f3 ∧ IsSchatten r hr1 F₁.f4)
    (h₂ : IsSchatten r hr1 F₂.f1 ∧ IsSchatten r hr1 F₂.f2 ∧
      IsSchatten r hr1 F₂.f3 ∧ IsSchatten r hr1 F₂.f4) :
    IsSchatten r hr1 (addFourFlattening F₁ F₂).f1 ∧
      IsSchatten r hr1 (addFourFlattening F₁ F₂).f2 ∧
      IsSchatten r hr1 (addFourFlattening F₁ F₂).f3 ∧
      IsSchatten r hr1 (addFourFlattening F₁ F₂).f4 :=
  ⟨Submodule.add_mem _ h₁.1 h₂.1, Submodule.add_mem _ h₁.2.1 h₂.2.1,
    Submodule.add_mem _ h₁.2.2.1 h₂.2.2.1, Submodule.add_mem _ h₁.2.2.2 h₂.2.2.2⟩

lemma isSchatten_negFourFlattening {r : ℝ} {hr1 : 1 ≤ r} {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    {F : FourFlatteningSystem H}
    (h : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    IsSchatten r hr1 (negFourFlattening F).f1 ∧ IsSchatten r hr1 (negFourFlattening F).f2 ∧
      IsSchatten r hr1 (negFourFlattening F).f3 ∧ IsSchatten r hr1 (negFourFlattening F).f4 :=
  ⟨Submodule.neg_mem _ h.1, Submodule.neg_mem _ h.2.1,
    Submodule.neg_mem _ h.2.2.1, Submodule.neg_mem _ h.2.2.2⟩

lemma isSchatten_subFourFlattening {r : ℝ} {hr1 : 1 ≤ r} {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    {F₁ : FourFlatteningSystem H₁} {F₂ : FourFlatteningSystem H₂}
    (h₁ : IsSchatten r hr1 F₁.f1 ∧ IsSchatten r hr1 F₁.f2 ∧
      IsSchatten r hr1 F₁.f3 ∧ IsSchatten r hr1 F₁.f4)
    (h₂ : IsSchatten r hr1 F₂.f1 ∧ IsSchatten r hr1 F₂.f2 ∧
      IsSchatten r hr1 F₂.f3 ∧ IsSchatten r hr1 F₂.f4) :
    IsSchatten r hr1 (subFourFlattening F₁ F₂).f1 ∧
      IsSchatten r hr1 (subFourFlattening F₁ F₂).f2 ∧
      IsSchatten r hr1 (subFourFlattening F₁ F₂).f3 ∧
      IsSchatten r hr1 (subFourFlattening F₁ F₂).f4 :=
  ⟨Submodule.sub_mem _ h₁.1 h₂.1, Submodule.sub_mem _ h₁.2.1 h₂.2.1,
    Submodule.sub_mem _ h₁.2.2.1 h₂.2.2.1, Submodule.sub_mem _ h₁.2.2.2 h₂.2.2.2⟩

lemma isSchatten_smulFourFlattening {r : ℝ} {hr1 : 1 ≤ r} (c : ℝ) {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    {F : FourFlatteningSystem H}
    (h : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    IsSchatten r hr1 (smulFourFlattening c F).f1 ∧
      IsSchatten r hr1 (smulFourFlattening c F).f2 ∧
      IsSchatten r hr1 (smulFourFlattening c F).f3 ∧
      IsSchatten r hr1 (smulFourFlattening c F).f4 :=
  ⟨Submodule.smul_mem _ c h.1, Submodule.smul_mem _ c h.2.1,
    Submodule.smul_mem _ c h.2.2.1, Submodule.smul_mem _ c h.2.2.2⟩

lemma isSchatten_compressionFourFlattening {r : ℝ} {hr1 : 1 ≤ r} {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    {F : FourFlatteningSystem H}
    (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection]
    (h : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    IsSchatten r hr1 (compressionFourFlattening F KA KB KC KE).f1 ∧
      IsSchatten r hr1 (compressionFourFlattening F KA KB KC KE).f2 ∧
      IsSchatten r hr1 (compressionFourFlattening F KA KB KC KE).f3 ∧
      IsSchatten r hr1 (compressionFourFlattening F KA KB KC KE).f4 :=
  ⟨comp_left_mem_finiteSubmodule _ (comp_right_mem_finiteSubmodule h.1 _),
    comp_left_mem_finiteSubmodule _ (comp_right_mem_finiteSubmodule h.2.1 _),
    comp_left_mem_finiteSubmodule _ (comp_right_mem_finiteSubmodule h.2.2.1 _),
    comp_left_mem_finiteSubmodule _ (comp_right_mem_finiteSubmodule h.2.2.2 _)⟩

private lemma norm_hilbertTensorMap_contractive' {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A : X →L[ℝ] X} {B : Y →L[ℝ] Y} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖hilbertTensorMap A B‖ ≤ 1 :=
  (norm_hilbertTensorMap_le A B).trans (by nlinarith [norm_nonneg A, norm_nonneg B])

private lemma schatten_gauge_ne_top_of_isSchatten {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {r : ℝ} (hr1 : 1 ≤ r) {T : U →L[ℝ] V} (hT : IsSchatten r hr1 T) :
    (schatten ℝ r hr1).gauge T ≠ ∞ := by
  rw [← lt_top_iff_ne_top, ← operatorGauge_apply]
  exact OperatorGauge.mem_finiteSubmodule.1 hT

private lemma gauge_comp_le_of_contractive {U V U' V' : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [CompleteSpace U']
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
    {r : ℝ} (hr1 : 1 ≤ r) (A : V →L[ℝ] V') (T : U →L[ℝ] V) (B : U' →L[ℝ] U)
    (hT : IsSchatten r hr1 T) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ((schatten ℝ r hr1).gauge (A ∘L T ∘L B)).toReal ≤ ((schatten ℝ r hr1).gauge T).toReal := by
  calc ((schatten ℝ r hr1).gauge (A ∘L T ∘L B)).toReal
      ≤ ‖A‖ * ((schatten ℝ r hr1).gauge T).toReal * ‖B‖ :=
        schatten_gauge_comp_comp_le hr1 A (schatten_gauge_ne_top_of_isSchatten hr1 hT) B
    _ ≤ 1 * ((schatten ℝ r hr1).gauge T).toReal * 1 := by gcongr
    _ = ((schatten ℝ r hr1).gauge T).toReal := by ring

lemma gauge_compressionFourFlattening_sub_le {r : ℝ} (hr1 : 1 ≤ r)
    {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
    (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection]
    (h₁ : IsSchatten r hr1 F₁.f1 ∧ IsSchatten r hr1 F₁.f2 ∧
      IsSchatten r hr1 F₁.f3 ∧ IsSchatten r hr1 F₁.f4)
    (h₂ : IsSchatten r hr1 F₂.f1 ∧ IsSchatten r hr1 F₂.f2 ∧
      IsSchatten r hr1 F₂.f3 ∧ IsSchatten r hr1 F₂.f4) :
    ((schatten ℝ r hr1).gauge
        ((compressionFourFlattening F₁ KA KB KC KE).f1 -
          (compressionFourFlattening F₂ KA KB KC KE).f1)).toReal ≤
        ((schatten ℝ r hr1).gauge (F₁.f1 - F₂.f1)).toReal ∧
      ((schatten ℝ r hr1).gauge
        ((compressionFourFlattening F₁ KA KB KC KE).f2 -
          (compressionFourFlattening F₂ KA KB KC KE).f2)).toReal ≤
        ((schatten ℝ r hr1).gauge (F₁.f2 - F₂.f2)).toReal ∧
      ((schatten ℝ r hr1).gauge
        ((compressionFourFlattening F₁ KA KB KC KE).f3 -
          (compressionFourFlattening F₂ KA KB KC KE).f3)).toReal ≤
        ((schatten ℝ r hr1).gauge (F₁.f3 - F₂.f3)).toReal ∧
      ((schatten ℝ r hr1).gauge
        ((compressionFourFlattening F₁ KA KB KC KE).f4 -
          (compressionFourFlattening F₂ KA KB KC KE).f4)).toReal ≤
        ((schatten ℝ r hr1).gauge (F₁.f4 - F₂.f4)).toReal := by
  have hsub := isSchatten_subFourFlattening h₁ h₂
  have hPAB : ‖hilbertTensorMap KA.starProjection KB.starProjection‖ ≤ 1 :=
    norm_hilbertTensorMap_contractive' KA.starProjection_norm_le KB.starProjection_norm_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [compressionFourFlattening_f1, compressionFourFlattening_f1,
      ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    exact gauge_comp_le_of_contractive hr1 _ _ _ hsub.1 KE.starProjection_norm_le
      (norm_hilbertTensorMap_contractive' hPAB KC.starProjection_norm_le)
  · rw [compressionFourFlattening_f2, compressionFourFlattening_f2,
      ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    exact gauge_comp_le_of_contractive hr1 _ _ _ hsub.2.1 KC.starProjection_norm_le
      (norm_hilbertTensorMap_contractive' hPAB KE.starProjection_norm_le)
  · rw [compressionFourFlattening_f3, compressionFourFlattening_f3,
      ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    exact gauge_comp_le_of_contractive hr1 _ _ _ hsub.2.2.1
      (norm_hilbertTensorMap_contractive' KB.starProjection_norm_le KE.starProjection_norm_le)
      (norm_hilbertTensorMap_contractive' KA.starProjection_norm_le KC.starProjection_norm_le)
  · rw [compressionFourFlattening_f4, compressionFourFlattening_f4,
      ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    exact gauge_comp_le_of_contractive hr1 _ _ _ hsub.2.2.2
      (norm_hilbertTensorMap_contractive' KA.starProjection_norm_le KE.starProjection_norm_le)
      (norm_hilbertTensorMap_contractive' KB.starProjection_norm_le KC.starProjection_norm_le)

/-- Sum of Schatten `r`-norms of a compressed four-flattening is bounded by the original sum. -/
lemma gauge_compressionFourFlattening_sum_le {r : ℝ} (hr1 : 1 ≤ r)
    {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (KA : Submodule ℝ 𝒜) [KA.HasOrthogonalProjection]
    (KB : Submodule ℝ ℬ) [KB.HasOrthogonalProjection]
    (KC : Submodule ℝ 𝒞) [KC.HasOrthogonalProjection]
    (KE : Submodule ℝ ℰ) [KE.HasOrthogonalProjection]
    (hF : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    ((schatten ℝ r hr1).gauge (compressionFourFlattening F KA KB KC KE).f1).toReal +
        ((schatten ℝ r hr1).gauge (compressionFourFlattening F KA KB KC KE).f2).toReal +
        ((schatten ℝ r hr1).gauge (compressionFourFlattening F KA KB KC KE).f3).toReal +
        ((schatten ℝ r hr1).gauge (compressionFourFlattening F KA KB KC KE).f4).toReal ≤
      ((schatten ℝ r hr1).gauge F.f1).toReal + ((schatten ℝ r hr1).gauge F.f2).toReal +
        ((schatten ℝ r hr1).gauge F.f3).toReal + ((schatten ℝ r hr1).gauge F.f4).toReal := by
  have hle := gauge_compressionFourFlattening_sub_le hr1 F (smulFourFlattening (0 : ℝ) F)
    KA KB KC KE hF (isSchatten_smulFourFlattening 0 hF)
  simp only [compressionFourFlattening_f1, compressionFourFlattening_f2,
    compressionFourFlattening_f3, compressionFourFlattening_f4, smulFourFlattening_f1,
    smulFourFlattening_f2, smulFourFlattening_f3, smulFourFlattening_f4, zero_smul,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, sub_zero] at hle ⊢
  linarith [hle.1, hle.2.1, hle.2.2.1, hle.2.2.2]

section SymmetrizeLeft

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]

omit [CompleteSpace ℋ] [CompleteSpace 𝒞] [CompleteSpace ℰ] in
/-- Left-leg symmetrization `(H^{sym})(a, b, c, e) = (1/2) (H(a, b, c, e) + H(b, a, c, e))`. -/
def symmetrizeLeft (H : FourLinearForm ℋ ℋ 𝒞 ℰ) : FourLinearForm ℋ ℋ 𝒞 ℰ :=
  (1 / 2 : ℝ) • (H + H.flip)

omit [CompleteSpace ℋ] [CompleteSpace 𝒞] [CompleteSpace ℰ] in
/-- Pointwise evaluation of `symmetrizeLeft`. -/
@[simp, grind =]
lemma symmetrizeLeft_apply (H : FourLinearForm ℋ ℋ 𝒞 ℰ) (a b : ℋ) (c : 𝒞) (e : ℰ) :
    symmetrizeLeft H a b c e = (1 / 2 : ℝ) * (H a b c e + H b a c e) := by
  simp [symmetrizeLeft, mul_add]

omit [CompleteSpace ℋ] [CompleteSpace 𝒞] [CompleteSpace ℰ] in
/-- Left-leg symmetrization commutes with symmetric projection compression on the left legs. -/
lemma symmetrizeLeft_fourLinearFormCompression (H : FourLinearForm ℋ ℋ 𝒞 ℰ)
    (P : ℋ →L[ℝ] ℋ) (PC : 𝒞 →L[ℝ] 𝒞) (PE : ℰ →L[ℝ] ℰ) :
    symmetrizeLeft (fourLinearFormCompression H P P PC PE) =
      fourLinearFormCompression (symmetrizeLeft H) P P PC PE := by
  ext a b c e; simp

/-- Four-flattening system of `symmetrizeLeft H` induced by a four-flattening system of `H`. -/
def symmetrizeLeftFlattening {H : FourLinearForm ℋ ℋ 𝒞 ℰ} (F : FourFlatteningSystem H) :
    FourFlatteningSystem (symmetrizeLeft H) where
  f1 := (1 / 2 : ℝ) • (F.f1 + F.f1 ∘L
    hilbertTensorMap (hilbertTensorComm (U := ℋ) (V := ℋ)).toLinearIsometry.toContinuousLinearMap
      (ContinuousLinearMap.id ℝ 𝒞))
  f2 := (1 / 2 : ℝ) • (F.f2 + F.f2 ∘L
    hilbertTensorMap (hilbertTensorComm (U := ℋ) (V := ℋ)).toLinearIsometry.toContinuousLinearMap
      (ContinuousLinearMap.id ℝ ℰ))
  f3 := (1 / 2 : ℝ) • (F.f3 + F.f4)
  f4 := (1 / 2 : ℝ) • (F.f4 + F.f3)
  inner_f1 a b c e := by simp [real_inner_smul_left, inner_add_left, F.inner_f1, mul_add]
  inner_f2 a b c e := by simp [real_inner_smul_left, inner_add_left, F.inner_f2, mul_add]
  inner_f3 a b c e := by
    simp [real_inner_smul_left, inner_add_left, F.inner_f3, F.inner_f4, mul_add]
  inner_f4 a b c e := by
    simp [real_inner_smul_left, inner_add_left, F.inner_f3, F.inner_f4, mul_add]

@[simp] lemma symmetrizeLeftFlattening_f1 {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) :
    (symmetrizeLeftFlattening F).f1 =
      (1 / 2 : ℝ) • (F.f1 + F.f1 ∘L hilbertTensorMap
        (hilbertTensorComm (U := ℋ) (V := ℋ)).toLinearIsometry.toContinuousLinearMap
        (ContinuousLinearMap.id ℝ 𝒞)) := by unfold symmetrizeLeftFlattening; rfl

@[simp] lemma symmetrizeLeftFlattening_f2 {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) :
    (symmetrizeLeftFlattening F).f2 =
      (1 / 2 : ℝ) • (F.f2 + F.f2 ∘L hilbertTensorMap
        (hilbertTensorComm (U := ℋ) (V := ℋ)).toLinearIsometry.toContinuousLinearMap
        (ContinuousLinearMap.id ℝ ℰ)) := by unfold symmetrizeLeftFlattening; rfl

@[simp] lemma symmetrizeLeftFlattening_f3 {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) :
    (symmetrizeLeftFlattening F).f3 = (1 / 2 : ℝ) • (F.f3 + F.f4) := by
  unfold symmetrizeLeftFlattening; rfl

@[simp] lemma symmetrizeLeftFlattening_f4 {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) :
    (symmetrizeLeftFlattening F).f4 = (1 / 2 : ℝ) • (F.f4 + F.f3) := by
  unfold symmetrizeLeftFlattening; rfl

lemma isSchatten_symmetrizeLeftFlattening {r : ℝ} {hr1 : 1 ≤ r}
    {H : FourLinearForm ℋ ℋ 𝒞 ℰ} {F : FourFlatteningSystem H}
    (h : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    IsSchatten r hr1 (symmetrizeLeftFlattening F).f1 ∧
      IsSchatten r hr1 (symmetrizeLeftFlattening F).f2 ∧
      IsSchatten r hr1 (symmetrizeLeftFlattening F).f3 ∧
      IsSchatten r hr1 (symmetrizeLeftFlattening F).f4 :=
  ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ h.1 (comp_right_mem_finiteSubmodule h.1 _)),
    Submodule.smul_mem _ _ (Submodule.add_mem _ h.2.1 (comp_right_mem_finiteSubmodule h.2.1 _)),
    Submodule.smul_mem _ _ (Submodule.add_mem _ h.2.2.1 h.2.2.2),
    Submodule.smul_mem _ _ (Submodule.add_mem _ h.2.2.2 h.2.2.1)⟩

private lemma toReal_gauge_half_add_le {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {r : ℝ} (hr1 : 1 ≤ r) {S T : U →L[ℝ] V}
    (hS : IsSchatten r hr1 S) (hT : IsSchatten r hr1 T) :
    ((schatten ℝ r hr1).gauge ((1 / 2 : ℝ) • (S + T))).toReal ≤
      (1 / 2 : ℝ) * (((schatten ℝ r hr1).gauge S).toReal +
        ((schatten ℝ r hr1).gauge T).toReal) := by
  have hS_ne := schatten_gauge_ne_top_of_isSchatten hr1 hS
  have hT_ne := schatten_gauge_ne_top_of_isSchatten hr1 hT
  have hsmul : (schatten ℝ r hr1).gauge ((1 / 2 : ℝ) • (S + T)) =
      ENNReal.ofReal (1 / 2 : ℝ) * (schatten ℝ r hr1).gauge (S + T) := by
    rw [(schatten ℝ r hr1).gauge_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
  rw [hsmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  gcongr
  rw [← ENNReal.toReal_add hS_ne hT_ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hS_ne, hT_ne⟩)
    ((schatten ℝ r hr1).gauge_add_le S T)

private lemma gauge_half_add_comp_le {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {r : ℝ} (hr1 : 1 ≤ r) (T : U →L[ℝ] V) (hT : IsSchatten r hr1 T)
    (A : U →L[ℝ] U) (hA : ‖A‖ ≤ 1) :
    ((schatten ℝ r hr1).gauge ((1 / 2 : ℝ) • (T + T ∘L A))).toReal ≤
      ((schatten ℝ r hr1).gauge T).toReal := by
  have htri := toReal_gauge_half_add_le hr1 hT (comp_right_mem_finiteSubmodule hT A)
  have hcomp :
      ((schatten ℝ r hr1).gauge (T ∘L A)).toReal ≤ ((schatten ℝ r hr1).gauge T).toReal := by
    simpa using gauge_comp_le_of_contractive hr1 (ContinuousLinearMap.id ℝ V) T A hT
      ContinuousLinearMap.norm_id_le hA
  linarith

lemma schatten_symmetrizeLeftFlattening_pieces_le {r : ℝ} (hr1 : 1 ≤ r)
    {H : FourLinearForm ℋ ℋ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (h : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f1).toReal ≤
        ((schatten ℝ r hr1).gauge F.f1).toReal ∧
      ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f2).toReal ≤
        ((schatten ℝ r hr1).gauge F.f2).toReal ∧
      ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f3).toReal ≤
        (1 / 2 : ℝ) * (((schatten ℝ r hr1).gauge F.f3).toReal +
          ((schatten ℝ r hr1).gauge F.f4).toReal) ∧
      ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f4).toReal ≤
        (1 / 2 : ℝ) * (((schatten ℝ r hr1).gauge F.f3).toReal +
          ((schatten ℝ r hr1).gauge F.f4).toReal) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [symmetrizeLeftFlattening_f1]
    exact gauge_half_add_comp_le hr1 F.f1 h.1 _ (norm_hilbertTensorMap_contractive'
      (by simp [ContinuousLinearMap.opNorm_le_bound]) ContinuousLinearMap.norm_id_le)
  · rw [symmetrizeLeftFlattening_f2]
    exact gauge_half_add_comp_le hr1 F.f2 h.2.1 _ (norm_hilbertTensorMap_contractive'
      (by simp [ContinuousLinearMap.opNorm_le_bound]) ContinuousLinearMap.norm_id_le)
  · rw [symmetrizeLeftFlattening_f3]; exact toReal_gauge_half_add_le hr1 h.2.2.1 h.2.2.2
  · rw [symmetrizeLeftFlattening_f4]
    have htri := toReal_gauge_half_add_le hr1 h.2.2.2 h.2.2.1
    linarith

lemma schatten_symmetrizeLeftFlattening_sum_le {r : ℝ} (hr1 : 1 ≤ r)
    {H : FourLinearForm ℋ ℋ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (h : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f1).toReal +
        ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f2).toReal +
        ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f3).toReal +
        ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f4).toReal ≤
      ((schatten ℝ r hr1).gauge F.f1).toReal + ((schatten ℝ r hr1).gauge F.f2).toReal +
        ((schatten ℝ r hr1).gauge F.f3).toReal + ((schatten ℝ r hr1).gauge F.f4).toReal := by
  obtain ⟨h1, h2, h3, h4⟩ := schatten_symmetrizeLeftFlattening_pieces_le hr1 F h
  linarith

lemma maxFlatteningSchattenNorm_symmetrizeLeftFlattening_le {r : ℝ} (hr1 : 1 ≤ r)
    {H : FourLinearForm ℋ ℋ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (h : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    maxFlatteningSchattenNorm r hr1 (symmetrizeLeftFlattening F) ≤
      maxFlatteningSchattenNorm r hr1 F := by
  obtain ⟨h1, h2, h3, h4⟩ := schatten_symmetrizeLeftFlattening_pieces_le hr1 F h
  rw [maxFlatteningSchattenNorm_def, maxFlatteningSchattenNorm_def]
  have havg : (1 / 2 : ℝ) * (((schatten ℝ r hr1).gauge F.f3).toReal +
      ((schatten ℝ r hr1).gauge F.f4).toReal) ≤
      max (((schatten ℝ r hr1).gauge F.f3).toReal) (((schatten ℝ r hr1).gauge F.f4).toReal) := by
    linarith [le_max_left (((schatten ℝ r hr1).gauge F.f3).toReal)
        (((schatten ℝ r hr1).gauge F.f4).toReal),
      le_max_right (((schatten ℝ r hr1).gauge F.f3).toReal)
        (((schatten ℝ r hr1).gauge F.f4).toReal)]
  exact max_le
    (max_le (h1.trans ((le_max_left _ _).trans (le_max_left _ _)))
      (h2.trans ((le_max_right _ _).trans (le_max_left _ _))))
    (max_le (h3.trans (havg.trans (le_max_right _ _)))
      (h4.trans (havg.trans (le_max_right _ _))))

end SymmetrizeLeft

end FlatteningAlgebra

/-! ### 4. Canonical Finite-Rank Compression Operators -/

section FiniteCompressionOps

variable {ℋ ℋ₁ ℋ₂ 𝒞 ℰ Ω : Type*}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
  [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
  [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]

/-- Expansion of `finiteRankDecoupledChaos` as a continuous linear map sum. -/
lemma finiteRankDecoupledChaos_eq_sum (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ))
    {m₁ m₂ : ℕ} (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂)
    (H : Fin m₁ → Fin m₂ → (𝒞 →L[ℝ] ℰ)) (ω : Ω) :
    finiteRankDecoupledChaos W1 W2 a b H ω =
      ∑ i : Fin m₁, ∑ j : Fin m₂, (W1 (a i) ω * W2 (b j) ω) • H i j := by
  ext z; simp [finiteRankDecoupledChaos_apply]

/-- Expansion of `finiteRankWickChaos` as a continuous linear map sum. -/
lemma finiteRankWickChaos_eq_sum (W : ℋ →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (e : Fin m → ℋ)
    (H : Fin m → Fin m → (𝒞 →L[ℝ] ℰ)) (ω : Ω) :
    finiteRankWickChaos W e H ω =
      ∑ i : Fin m, ∑ j : Fin m,
        (W (e i) ω * W (e j) ω - ⟪e i, e j⟫) • ((1 / 2 : ℝ) • (H i j + H j i)) := by
  ext z; simp [finiteRankWickChaos_apply]

/-- Canonical finite-rank operator slice `(u, v) ↦ ∑_{k, l} H(u, v, c_k, d_l) ⟨·, c_k⟩ d_l`. -/
def finiteCompressionOp (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₃ m₄ : ℕ} (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (u : ℋ₁) (v : ℋ₂) : 𝒞 →L[ℝ] ℰ :=
  ∑ k : Fin m₃, ∑ l : Fin m₄, (H u v (c k) (d l)) • ((innerSL ℝ (c k)).smulRight (d l))

/-- Pointwise evaluation of `finiteCompressionOp`. -/
@[simp, grind =]
lemma finiteCompressionOp_apply (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₃ m₄ : ℕ} (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (u : ℋ₁) (v : ℋ₂) (z : 𝒞) :
    finiteCompressionOp H c d u v z =
      ∑ k : Fin m₃, ∑ l : Fin m₄, (H u v (c k) (d l) * ⟪z, c k⟫) • d l := by
  unfold finiteCompressionOp
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_comm]

lemma hasFiniteRange_finiteCompressionOp (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₃ m₄ : ℕ} (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (u : ℋ₁) (v : ℋ₂) :
    ((finiteCompressionOp H c d u v : 𝒞 →L[ℝ] ℰ) : 𝒞 →ₗ[ℝ] ℰ).HasFiniteRange := by
  refine Module.Finite.iff_fg.mp ?_
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range d)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range d)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ (Set.range d)) ?_
  rintro _ ⟨z, rfl⟩
  change finiteCompressionOp H c d u v z ∈ Submodule.span ℝ (Set.range d)
  rw [finiteCompressionOp_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

lemma isCompactOperator_finiteCompressionOp (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₃ m₄ : ℕ} (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (u : ℋ₁) (v : ℋ₂) :
    IsCompactOperator (finiteCompressionOp H c d u v) :=
  LinearMap.HasFiniteRange.isCompactOperator (hasFiniteRange_finiteCompressionOp H c d u v)

lemma finiteCompressionOp_add (H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₃ m₄ : ℕ} (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (u : ℋ₁) (v : ℋ₂) :
    finiteCompressionOp (H₁ + H₂) c d u v =
      finiteCompressionOp H₁ c d u v + finiteCompressionOp H₂ c d u v := by
  ext z; simp [add_mul, add_smul, Finset.sum_add_distrib]

lemma finiteCompressionOp_sub (H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₃ m₄ : ℕ} (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (u : ℋ₁) (v : ℋ₂) :
    finiteCompressionOp (H₁ - H₂) c d u v =
      finiteCompressionOp H₁ c d u v - finiteCompressionOp H₂ c d u v := by
  ext z; simp [sub_mul, sub_smul, Finset.sum_sub_distrib]

lemma finiteCompressionOp_smul (a : ℝ) (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₃ m₄ : ℕ} (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (u : ℋ₁) (v : ℋ₂) :
    finiteCompressionOp (a • H) c d u v = a • finiteCompressionOp H c d u v := by
  ext z
  simp only [finiteCompressionOp_apply, smul_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [smul_eq_mul, mul_assoc]

lemma finiteCompressionOp_symmetrizeLeft (H : FourLinearForm ℋ ℋ 𝒞 ℰ)
    {m₃ m₄ : ℕ} (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (u v : ℋ) :
    (1 / 2 : ℝ) • (finiteCompressionOp H c d u v + finiteCompressionOp H c d v u) =
      finiteCompressionOp (symmetrizeLeft H) c d u v := by
  ext z
  simp only [smul_apply, add_apply, finiteCompressionOp_apply, symmetrizeLeft_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← add_smul, smul_smul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by congr 1; ring

/-- Finite-rank compressed decoupled second-chaos operator valued in compact operators. -/
def finiteCompressionDecoupledChaos
    (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)) (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₁ m₂ m₃ m₄ : ℕ} (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ)
    (ω : Ω) : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
  ⟨finiteRankDecoupledChaos W1 W2 a b (fun i j ↦ finiteCompressionOp H c d (a i) (b j)) ω, by
    change finiteRankDecoupledChaos W1 W2 a b
      (fun i j ↦ finiteCompressionOp H c d (a i) (b j)) ω ∈
      compactOperator (RingHom.id ℝ) 𝒞 ℰ
    rw [finiteRankDecoupledChaos_eq_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (isCompactOperator_finiteCompressionOp H c d (a i) (b j))⟩

/-- Coercion of `finiteCompressionDecoupledChaos` to `𝒞 →L[ℝ] ℰ`. -/
@[simp, grind =]
lemma coe_finiteCompressionDecoupledChaos
    (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)) (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₁ m₂ m₃ m₄ : ℕ} (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ)
    (ω : Ω) :
    ((finiteCompressionDecoupledChaos W1 W2 H a b c d ω :
        ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ) =
      finiteRankDecoupledChaos W1 W2 a b (fun i j ↦ finiteCompressionOp H c d (a i) (b j)) ω := by
  unfold finiteCompressionDecoupledChaos; rfl

/-- Finite-rank compressed Wick-centered second-chaos operator valued in compact operators. -/
def finiteCompressionWickChaos
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) (H : FourLinearForm ℋ ℋ 𝒞 ℰ)
    {m₁ m₃ m₄ : ℕ} (e : Fin m₁ → ℋ) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ)
    (ω : Ω) : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
  ⟨finiteRankWickChaos W e (fun i j ↦ finiteCompressionOp H c d (e i) (e j)) ω, by
    change finiteRankWickChaos W e (fun i j ↦ finiteCompressionOp H c d (e i) (e j)) ω ∈
      compactOperator (RingHom.id ℝ) 𝒞 ℰ
    rw [finiteRankWickChaos_eq_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.add_mem _ (isCompactOperator_finiteCompressionOp H c d (e i) (e j))
          (isCompactOperator_finiteCompressionOp H c d (e j) (e i))))⟩

/-- Coercion of `finiteCompressionWickChaos` to `𝒞 →L[ℝ] ℰ`. -/
@[simp, grind =]
lemma coe_finiteCompressionWickChaos
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) (H : FourLinearForm ℋ ℋ 𝒞 ℰ)
    {m₁ m₃ m₄ : ℕ} (e : Fin m₁ → ℋ) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (ω : Ω) :
    ((finiteCompressionWickChaos W H e c d ω :
        ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ) =
      finiteRankWickChaos W e (fun i j ↦ finiteCompressionOp H c d (e i) (e j)) ω := by
  unfold finiteCompressionWickChaos; rfl

lemma finiteCompressionDecoupledChaos_sub
    (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)) (H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₁ m₂ m₃ m₄ : ℕ} (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ)
    (ω : Ω) :
    finiteCompressionDecoupledChaos W1 W2 (H₁ - H₂) a b c d ω =
      finiteCompressionDecoupledChaos W1 W2 H₁ a b c d ω -
        finiteCompressionDecoupledChaos W1 W2 H₂ a b c d ω := by
  apply Subtype.ext
  rw [Submodule.coe_sub, coe_finiteCompressionDecoupledChaos,
    coe_finiteCompressionDecoupledChaos, coe_finiteCompressionDecoupledChaos]
  simp_rw [finiteRankDecoupledChaos_eq_sum, finiteCompressionOp_sub, smul_sub,
    Finset.sum_sub_distrib]

lemma finiteCompressionDecoupledChaos_add
    (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)) (H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₁ m₂ m₃ m₄ : ℕ} (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ)
    (ω : Ω) :
    finiteCompressionDecoupledChaos W1 W2 (H₁ + H₂) a b c d ω =
      finiteCompressionDecoupledChaos W1 W2 H₁ a b c d ω +
        finiteCompressionDecoupledChaos W1 W2 H₂ a b c d ω := by
  apply Subtype.ext
  rw [Submodule.coe_add, coe_finiteCompressionDecoupledChaos,
    coe_finiteCompressionDecoupledChaos, coe_finiteCompressionDecoupledChaos]
  simp_rw [finiteRankDecoupledChaos_eq_sum, finiteCompressionOp_add, smul_add,
    Finset.sum_add_distrib]

lemma finiteCompressionDecoupledChaos_smul
    (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ))
    (r : ℝ) (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₁ m₂ m₃ m₄ : ℕ} (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ)
    (ω : Ω) :
    finiteCompressionDecoupledChaos W1 W2 (r • H) a b c d ω =
      r • finiteCompressionDecoupledChaos W1 W2 H a b c d ω := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_finiteCompressionDecoupledChaos,
    coe_finiteCompressionDecoupledChaos]
  simp_rw [finiteRankDecoupledChaos_eq_sum, finiteCompressionOp_smul, Finset.smul_sum, smul_comm r]

lemma finiteCompressionWickChaos_sub
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) (H₁ H₂ : FourLinearForm ℋ ℋ 𝒞 ℰ)
    {m₁ m₃ m₄ : ℕ} (e : Fin m₁ → ℋ) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (ω : Ω) :
    finiteCompressionWickChaos W (H₁ - H₂) e c d ω =
      finiteCompressionWickChaos W H₁ e c d ω -
        finiteCompressionWickChaos W H₂ e c d ω := by
  apply Subtype.ext
  rw [Submodule.coe_sub, coe_finiteCompressionWickChaos,
    coe_finiteCompressionWickChaos, coe_finiteCompressionWickChaos]
  simp_rw [finiteRankWickChaos_eq_sum, finiteCompressionOp_sub, ← add_sub_add_comm, smul_sub,
    Finset.sum_sub_distrib]

lemma finiteCompressionWickChaos_add
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) (H₁ H₂ : FourLinearForm ℋ ℋ 𝒞 ℰ)
    {m₁ m₃ m₄ : ℕ} (e : Fin m₁ → ℋ) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (ω : Ω) :
    finiteCompressionWickChaos W (H₁ + H₂) e c d ω =
      finiteCompressionWickChaos W H₁ e c d ω +
        finiteCompressionWickChaos W H₂ e c d ω := by
  apply Subtype.ext
  rw [Submodule.coe_add, coe_finiteCompressionWickChaos,
    coe_finiteCompressionWickChaos, coe_finiteCompressionWickChaos]
  simp_rw [finiteRankWickChaos_eq_sum, finiteCompressionOp_add, ← add_add_add_comm, smul_add,
    Finset.sum_add_distrib]

lemma finiteCompressionWickChaos_smul
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) (r : ℝ) (H : FourLinearForm ℋ ℋ 𝒞 ℰ)
    {m₁ m₃ m₄ : ℕ} (e : Fin m₁ → ℋ) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (ω : Ω) :
    finiteCompressionWickChaos W (r • H) e c d ω =
      r • finiteCompressionWickChaos W H e c d ω := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_finiteCompressionWickChaos, coe_finiteCompressionWickChaos]
  simp_rw [finiteRankWickChaos_eq_sum, finiteCompressionOp_smul, ← smul_add,
    Finset.smul_sum, smul_comm r]

private lemma inner_finiteCompressionOp (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₃ m₄ : ℕ} (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (u : ℋ₁) (v : ℋ₂) (z : 𝒞) (w : ℰ) :
    ⟪finiteCompressionOp H c d u v z, w⟫ =
      H u v (∑ k : Fin m₃, ⟪z, c k⟫ • c k) (∑ l : Fin m₄, ⟪w, d l⟫ • d l) := by
  rw [finiteCompressionOp_apply, sum_inner]
  have hL : (∑ k : Fin m₃, ⟪∑ l : Fin m₄, (H u v (c k) (d l) * ⟪z, c k⟫) • d l, w⟫) =
      ∑ k : Fin m₃, ∑ l : Fin m₄, (H u v (c k) (d l) * ⟪z, c k⟫) * ⟪d l, w⟫ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_inner]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_smul_left]
  rw [hL]; symm
  rw [map_sum (H u v), sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, real_inner_comm w (d l)]; ring

private lemma sum_mul_fourLinearForm {𝒜 ℬ : Type*}
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ]
    (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ) {m₁ m₂ : ℕ}
    (α : Fin m₁ → ℝ) (β : Fin m₂ → ℝ) (u : Fin m₁ → 𝒜) (v : Fin m₂ → ℬ) (z : 𝒞) (w : ℰ) :
    H (∑ i, α i • u i) (∑ j, β j • v j) z w =
      ∑ i, ∑ j, (α i * β j) * H (u i) (v j) z w := by
  rw [map_sum H, sum_apply, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, smul_apply, smul_apply, smul_eq_mul, map_sum, sum_apply, sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_apply, smul_apply, smul_eq_mul, mul_assoc]

private lemma sum_lin_eq_sum_proj_super {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {m m' : ℕ} {u : Fin m → U} {u' : Fin m' → U}
    (hu : Orthonormal ℝ u) (hu' : Orthonormal ℝ u')
    (hle : Submodule.span ℝ (Set.range u) ≤ Submodule.span ℝ (Set.range u'))
    [(Submodule.span ℝ (Set.range u)).HasOrthogonalProjection]
    [(Submodule.span ℝ (Set.range u')).HasOrthogonalProjection]
    (W : U →ₗ[ℝ] (Ω → ℝ)) (ω : Ω) :
    ∑ i : Fin m, W (u i) ω • u i =
      ∑ i' : Fin m', W (u' i') ω • (Submodule.span ℝ (Set.range u)).starProjection (u' i') := by
  have hrep (i : Fin m) : u i = ∑ i' : Fin m', ⟪u i, u' i'⟫ • u' i' := by
    have hmem : u i ∈ Submodule.span ℝ (Set.range u') := hle (Submodule.subset_span ⟨i, rfl⟩)
    conv_lhs => rw [← (Submodule.span ℝ (Set.range u')).starProjection_eq_self_iff.mpr hmem,
      starProjection_span_orthonormal_apply hu']
  have hW (i : Fin m) : W (u i) ω = ∑ i' : Fin m', ⟪u i, u' i'⟫ * W (u' i') ω := by
    conv_lhs => rw [hrep i]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i' _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hW, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [starProjection_span_orthonormal_apply hu, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (u' i') (u i), smul_smul, mul_comm]

private lemma starProjection_sum_super_eq {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {m m' : ℕ} {u : Fin m → U} {u' : Fin m' → U}
    (hu' : Orthonormal ℝ u')
    (hle : Submodule.span ℝ (Set.range u) ≤ Submodule.span ℝ (Set.range u'))
    [(Submodule.span ℝ (Set.range u)).HasOrthogonalProjection]
    [(Submodule.span ℝ (Set.range u')).HasOrthogonalProjection]
    (x : U) :
    (Submodule.span ℝ (Set.range u)).starProjection (∑ i' : Fin m', ⟪x, u' i'⟫ • u' i') =
      (Submodule.span ℝ (Set.range u)).starProjection x := by
  rw [← starProjection_span_orthonormal_apply hu']
  exact Subtype.ext_iff.mp (Submodule.orthogonalProjectionOnto_starProjection_of_le hle x)

private lemma sum_inner_orthonormal_super {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {m' : ℕ} {u' : Fin m' → U} (hu' : Orthonormal ℝ u')
    [(Submodule.span ℝ (Set.range u')).HasOrthogonalProjection]
    {x y : U} (hx : x ∈ Submodule.span ℝ (Set.range u')) :
    ∑ i' : Fin m', ⟪u' i', x⟫ * ⟪u' i', y⟫ = ⟪x, y⟫ := by
  have hx_eq : x = ∑ i' : Fin m', ⟪x, u' i'⟫ • u' i' := by
    conv_lhs => rw [← (Submodule.span ℝ (Set.range u')).starProjection_eq_self_iff.mpr hx,
      starProjection_span_orthonormal_apply hu']
  conv_rhs => rw [hx_eq, sum_inner]
  exact Finset.sum_congr rfl fun i' _ ↦ by rw [real_inner_smul_left, real_inner_comm x (u' i')]

/-- Basis-refinement identity for `finiteCompressionDecoupledChaos`: passing to larger
finite-dimensional spans compresses the four-linear form onto the smaller subspaces. -/
theorem finiteCompressionDecoupledChaos_eq_super
    (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)) (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ)
    {m₁ m₂ m₃ m₄ m₁' m₂' m₃' m₄' : ℕ}
    {a : Fin m₁ → ℋ₁} {b : Fin m₂ → ℋ₂} {c : Fin m₃ → 𝒞} {d : Fin m₄ → ℰ}
    {a' : Fin m₁' → ℋ₁} {b' : Fin m₂' → ℋ₂} {c' : Fin m₃' → 𝒞} {d' : Fin m₄' → ℰ}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b)
    (hc : Orthonormal ℝ c) (hd : Orthonormal ℝ d)
    (ha' : Orthonormal ℝ a') (hb' : Orthonormal ℝ b')
    (hc' : Orthonormal ℝ c') (hd' : Orthonormal ℝ d')
    (hA : Submodule.span ℝ (Set.range a) ≤ Submodule.span ℝ (Set.range a'))
    (hB : Submodule.span ℝ (Set.range b) ≤ Submodule.span ℝ (Set.range b'))
    (hC : Submodule.span ℝ (Set.range c) ≤ Submodule.span ℝ (Set.range c'))
    (hE : Submodule.span ℝ (Set.range d) ≤ Submodule.span ℝ (Set.range d')) (ω : Ω) :
    let KA := Submodule.span ℝ (Set.range a)
    let KB := Submodule.span ℝ (Set.range b)
    let KC := Submodule.span ℝ (Set.range c)
    let KE := Submodule.span ℝ (Set.range d)
    have : FiniteDimensional ℝ KA := FiniteDimensional.span_of_finite ℝ (Set.finite_range a)
    have : FiniteDimensional ℝ KB := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    have : FiniteDimensional ℝ KC := FiniteDimensional.span_of_finite ℝ (Set.finite_range c)
    have : FiniteDimensional ℝ KE := FiniteDimensional.span_of_finite ℝ (Set.finite_range d)
    finiteCompressionDecoupledChaos W1 W2 H a b c d ω =
      finiteCompressionDecoupledChaos W1 W2
        (fourLinearFormCompression H KA.starProjection KB.starProjection
          KC.starProjection KE.starProjection) a' b' c' d' ω := by
  intro KA KB KC KE _ _ _ _
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range a')) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range a')
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b')) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range b')
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range c')) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range c')
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range d')) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range d')
  apply Subtype.ext; refine ContinuousLinearMap.ext fun z ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [coe_finiteCompressionDecoupledChaos, finiteRankDecoupledChaos_eq_sum,
    coe_finiteCompressionDecoupledChaos, finiteRankDecoupledChaos_eq_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, sum_inner,
    real_inner_smul_left, inner_finiteCompressionOp]
  simp_rw [← starProjection_span_orthonormal_apply hc, ← starProjection_span_orthonormal_apply hd,
    fourLinearFormCompression_apply]
  dsimp only [KC, KE]
  simp_rw [starProjection_sum_super_eq hc' hC z, starProjection_sum_super_eq hd' hE w,
    ← sum_mul_fourLinearForm H (fun i ↦ W1 (a i) ω) (fun j ↦ W2 (b j) ω) a b,
    ← sum_mul_fourLinearForm H (fun i' ↦ W1 (a' i') ω) (fun j' ↦ W2 (b' j') ω)
      (fun i' ↦ KA.starProjection (a' i')) (fun j' ↦ KB.starProjection (b' j'))]
  rw [sum_lin_eq_sum_proj_super ha ha' hA W1 ω, sum_lin_eq_sum_proj_super hb hb' hB W2 ω]

/-- Basis-refinement identity for `finiteCompressionWickChaos`: passing to larger
finite-dimensional spans compresses the four-linear form onto the smaller subspaces. -/
theorem finiteCompressionWickChaos_eq_super
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) (H : FourLinearForm ℋ ℋ 𝒞 ℰ)
    {m₁ m₃ m₄ m₁' m₃' m₄' : ℕ}
    {e : Fin m₁ → ℋ} {c : Fin m₃ → 𝒞} {d : Fin m₄ → ℰ}
    {e' : Fin m₁' → ℋ} {c' : Fin m₃' → 𝒞} {d' : Fin m₄' → ℰ}
    (he : Orthonormal ℝ e) (hc : Orthonormal ℝ c) (hd : Orthonormal ℝ d)
    (he' : Orthonormal ℝ e') (hc' : Orthonormal ℝ c') (hd' : Orthonormal ℝ d')
    (hH : Submodule.span ℝ (Set.range e) ≤ Submodule.span ℝ (Set.range e'))
    (hC : Submodule.span ℝ (Set.range c) ≤ Submodule.span ℝ (Set.range c'))
    (hE : Submodule.span ℝ (Set.range d) ≤ Submodule.span ℝ (Set.range d')) (ω : Ω) :
    let KH := Submodule.span ℝ (Set.range e)
    let KC := Submodule.span ℝ (Set.range c)
    let KE := Submodule.span ℝ (Set.range d)
    have : FiniteDimensional ℝ KH := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    have : FiniteDimensional ℝ KC := FiniteDimensional.span_of_finite ℝ (Set.finite_range c)
    have : FiniteDimensional ℝ KE := FiniteDimensional.span_of_finite ℝ (Set.finite_range d)
    finiteCompressionWickChaos W H e c d ω =
      finiteCompressionWickChaos W
        (fourLinearFormCompression H KH.starProjection KH.starProjection
          KC.starProjection KE.starProjection) e' c' d' ω := by
  intro KH KC KE _ _ _
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range e')) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range e')
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range c')) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range c')
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range d')) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range d')
  apply Subtype.ext; refine ContinuousLinearMap.ext fun z ↦ ext_inner_right ℝ fun w ↦ ?_
  set Hsym := symmetrizeLeft H
  set zC := KC.starProjection z
  set wE := KE.starProjection w
  have hLHS :
      ⟪(finiteCompressionWickChaos W H e c d ω : 𝒞 →L[ℝ] ℰ) z, w⟫ =
        Hsym (∑ i : Fin m₁, W (e i) ω • e i) (∑ j : Fin m₁, W (e j) ω • e j) zC wE -
          ∑ i : Fin m₁, ∑ j : Fin m₁, ⟪e i, e j⟫ * Hsym (e i) (e j) zC wE := by
    rw [coe_finiteCompressionWickChaos, finiteRankWickChaos_eq_sum]
    simp only [finiteCompressionOp_symmetrizeLeft, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, sum_inner, real_inner_smul_left, inner_finiteCompressionOp,
      ← starProjection_span_orthonormal_apply hc, ← starProjection_span_orthonormal_apply hd,
      zC, wE, Hsym]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [sum_mul_fourLinearForm Hsym (fun i ↦ W (e i) ω) (fun j ↦ W (e j) ω) e e zC wE]
  have hRHS :
      ⟪(finiteCompressionWickChaos W
          (fourLinearFormCompression H KH.starProjection KH.starProjection
            KC.starProjection KE.starProjection) e' c' d' ω : 𝒞 →L[ℝ] ℰ) z, w⟫ =
        Hsym (∑ i' : Fin m₁', W (e' i') ω • KH.starProjection (e' i'))
            (∑ j' : Fin m₁', W (e' j') ω • KH.starProjection (e' j')) zC wE -
          ∑ i' : Fin m₁', ∑ j' : Fin m₁',
            ⟪e' i', e' j'⟫ *
              Hsym (KH.starProjection (e' i')) (KH.starProjection (e' j')) zC wE := by
    rw [coe_finiteCompressionWickChaos, finiteRankWickChaos_eq_sum]
    simp only [finiteCompressionOp_symmetrizeLeft, symmetrizeLeft_fourLinearFormCompression,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, sum_inner,
      real_inner_smul_left, inner_finiteCompressionOp, fourLinearFormCompression_apply,
      Hsym]
    have hcz : KC.starProjection (∑ k' : Fin m₃', ⟪z, c' k'⟫ • c' k') = zC :=
      starProjection_sum_super_eq hc' hC z
    have hew : KE.starProjection (∑ l' : Fin m₄', ⟪w, d' l'⟫ • d' l') = wE :=
      starProjection_sum_super_eq hd' hE w
    simp_rw [hcz, hew, sub_mul, Finset.sum_sub_distrib]
    rw [sum_mul_fourLinearForm Hsym (fun i' ↦ W (e' i') ω) (fun j' ↦ W (e' j') ω)
      (fun i' ↦ KH.starProjection (e' i')) (fun j' ↦ KH.starProjection (e' j')) zC wE]
  have htr_eq :
      ∑ i : Fin m₁, ∑ j : Fin m₁, ⟪e i, e j⟫ * Hsym (e i) (e j) zC wE =
        ∑ i' : Fin m₁', ∑ j' : Fin m₁',
          ⟪e' i', e' j'⟫ * Hsym (KH.starProjection (e' i')) (KH.starProjection (e' j')) zC wE := by
    have hdiag :
        ∑ i' : Fin m₁', ∑ j' : Fin m₁',
          ⟪e' i', e' j'⟫ * Hsym (KH.starProjection (e' i')) (KH.starProjection (e' j')) zC wE =
          ∑ i' : Fin m₁', Hsym (KH.starProjection (e' i')) (KH.starProjection (e' i')) zC wE := by
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_eq_single i'
        (fun j' _ hne ↦ by rw [orthonormal_iff_ite.mp he' i' j', ite_eq_right hne.symm, zero_mul])
        (fun hi' ↦ (hi' (Finset.mem_univ i')).elim) |>.trans ?_
      rw [orthonormal_iff_ite.mp he' i' i', ite_eq_left rfl, one_mul]
    rw [hdiag]
    have hexp (i' : Fin m₁') :
        Hsym (KH.starProjection (e' i')) (KH.starProjection (e' i')) zC wE =
          ∑ i : Fin m₁, ∑ j : Fin m₁,
            (⟪e' i', e i⟫ * ⟪e' i', e j⟫) * Hsym (e i) (e j) zC wE := by
      rw [starProjection_span_orthonormal_apply he]
      exact sum_mul_fourLinearForm Hsym (fun i ↦ ⟪e' i', e i⟫) (fun j ↦ ⟪e' i', e j⟫) e e zC wE
    simp_rw [hexp]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_inner_orthonormal_super he' (hH (Submodule.subset_span ⟨i, rfl⟩))]
  rw [hLHS, hRHS, sum_lin_eq_sum_proj_super he he' hH W ω, htr_eq]

/-- Orthonormal-basis coordinate expansion of a compressed four-linear form on superspaces. -/
lemma fourLinearFormCompression_eq_sum_super {𝒜 ℬ : Type*}
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ]
    (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    {KA JA : Submodule ℝ 𝒜} [KA.HasOrthogonalProjection] [JA.HasOrthogonalProjection]
    {KB JB : Submodule ℝ ℬ} [KB.HasOrthogonalProjection] [JB.HasOrthogonalProjection]
    {KC JC : Submodule ℝ 𝒞} [KC.HasOrthogonalProjection] [JC.HasOrthogonalProjection]
    {KE JE : Submodule ℝ ℰ} [KE.HasOrthogonalProjection] [JE.HasOrthogonalProjection]
    (hA : KA ≤ JA) (hB : KB ≤ JB) (hC : KC ≤ JC) (hE : KE ≤ JE)
    {n₁ n₂ n₃ n₄ : ℕ} {u : Fin n₁ → 𝒜} {v : Fin n₂ → ℬ} {w : Fin n₃ → 𝒞} {z : Fin n₄ → ℰ}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w) (hz : Orthonormal ℝ z)
    (hu_sp : Submodule.span ℝ (Set.range u) = JA) (hv_sp : Submodule.span ℝ (Set.range v) = JB)
    (hw_sp : Submodule.span ℝ (Set.range w) = JC) (hz_sp : Submodule.span ℝ (Set.range z) = JE)
    (x : 𝒜) (y : ℬ) (c : 𝒞) (e : ℰ) :
    fourLinearFormCompression H KA.starProjection KB.starProjection
        KC.starProjection KE.starProjection x y c e =
      ∑ i, ∑ j, ∑ k, ∑ l,
        fourLinearFormCompression H KA.starProjection KB.starProjection
            KC.starProjection KE.starProjection (u i) (v j) (w k) (z l) *
          ⟪x, u i⟫ * ⟪y, v j⟫ * ⟪c, w k⟫ * ⟪e, z l⟫ := by
  simp only [fourLinearFormCompression_apply]
  rw [starProjection_le_eq_sum_orthonormal hA hu hu_sp x]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [starProjection_le_eq_sum_orthonormal hB hv hv_sp y]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starProjection_le_eq_sum_orthonormal hC hw hw_sp c]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [starProjection_le_eq_sum_orthonormal hE hz hz_sp e]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Orthonormal-basis coordinate expansion for the difference of two compressed four-linear
forms on common superspaces. -/
lemma fourLinearFormCompression_sub_eq_sum_super {𝒜 ℬ : Type*}
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ]
    (H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ)
    {KA KA' JA : Submodule ℝ 𝒜} [KA.HasOrthogonalProjection] [KA'.HasOrthogonalProjection]
    [JA.HasOrthogonalProjection]
    {KB KB' JB : Submodule ℝ ℬ} [KB.HasOrthogonalProjection] [KB'.HasOrthogonalProjection]
    [JB.HasOrthogonalProjection]
    {KC KC' JC : Submodule ℝ 𝒞} [KC.HasOrthogonalProjection] [KC'.HasOrthogonalProjection]
    [JC.HasOrthogonalProjection]
    {KE KE' JE : Submodule ℝ ℰ} [KE.HasOrthogonalProjection] [KE'.HasOrthogonalProjection]
    [JE.HasOrthogonalProjection]
    (hA : KA ≤ JA) (hA' : KA' ≤ JA) (hB : KB ≤ JB) (hB' : KB' ≤ JB)
    (hC : KC ≤ JC) (hC' : KC' ≤ JC) (hE : KE ≤ JE) (hE' : KE' ≤ JE)
    {n₁ n₂ n₃ n₄ : ℕ} {u : Fin n₁ → 𝒜} {v : Fin n₂ → ℬ} {w : Fin n₃ → 𝒞} {z : Fin n₄ → ℰ}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w) (hz : Orthonormal ℝ z)
    (hu_sp : Submodule.span ℝ (Set.range u) = JA) (hv_sp : Submodule.span ℝ (Set.range v) = JB)
    (hw_sp : Submodule.span ℝ (Set.range w) = JC) (hz_sp : Submodule.span ℝ (Set.range z) = JE)
    (x : 𝒜) (y : ℬ) (c₀ : 𝒞) (e₀ : ℰ) :
    (fourLinearFormCompression H₁ KA.starProjection KB.starProjection
          KC.starProjection KE.starProjection -
        fourLinearFormCompression H₂ KA'.starProjection KB'.starProjection
          KC'.starProjection KE'.starProjection) x y c₀ e₀ =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (fourLinearFormCompression H₁ KA.starProjection KB.starProjection
            KC.starProjection KE.starProjection -
          fourLinearFormCompression H₂ KA'.starProjection KB'.starProjection
            KC'.starProjection KE'.starProjection) (u i) (v j) (w k) (z l) *
          ⟪x, u i⟫ * ⟪y, v j⟫ * ⟪c₀, w k⟫ * ⟪e₀, z l⟫ := by
  have h1 := fourLinearFormCompression_eq_sum_super H₁ hA hB hC hE hu hv hw hz
    hu_sp hv_sp hw_sp hz_sp x y c₀ e₀
  have h2 := fourLinearFormCompression_eq_sum_super H₂ hA' hB' hC' hE' hu hv hw hz
    hu_sp hv_sp hw_sp hz_sp x y c₀ e₀
  change fourLinearFormCompression H₁ KA.starProjection KB.starProjection
      KC.starProjection KE.starProjection x y c₀ e₀ -
    fourLinearFormCompression H₂ KA'.starProjection KB'.starProjection
      KC'.starProjection KE'.starProjection x y c₀ e₀ = _
  rw [h1, h2]; simp_rw [sub_apply, sub_mul, Finset.sum_sub_distrib]

end FiniteCompressionOps

end Papers.arxiv_2606_26065
