module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Bertrand Michel, Franck
   Picard, Vincent Rivoirard, "Non-asymptotic two-sample kernel testing with the spectrally
   truncated normalized MMD", arXiv:2604.07153, https://arxiv.org/abs/2604.07153. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07153.MainTheorems
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Alternative-Hypothesis Consistency and Divergence of `stNormalizedMMD`

Formalizes under standard Lean axioms the Remark under `H₁` in Section 3.3 (lines 384–390) of
`arXiv:2604.07153v1`.

## Main declarations

* `single_direction_le_stNormalizedMMD_unbalanced` and `single_direction_le_stNormalizedMMD`:
  direction-wise lower bounds `((n/2) ⟪f̂_s, μ̂_X - μ̂_Y⟫^2 / λ̂_s) ≤ D̂_T^2`.
* `exists_eigenbasis_inner_meanEmbedding_ne_zero`, `ne_of_inner_withinGroupCovOp_pos`, and
  `exists_opEigenvec_inner_meanEmbedding_ne_zero`: existence of a basis/spectral direction
  non-orthogonal to `μ_X - μ_Y` (for characteristic bounded kernels under `H₁`, and for any
  bounded kernel when `μ_X - μ_Y ∉ ker Σ`, i.e., `0 < ⟪μ_X - μ_Y, Σ (μ_X - μ_Y)⟫_ℝ` with
  `Σ = withinGroupCovOp H (1 / 2) P_X P_Y`, which itself entails `μ_X ≠ μ_Y` and `P_X ≠ P_Y`).
* `single_direction_ratio_tendsto_one_in_prob`, `stNormalizedMMD_tendsto_atTop_in_prob`,
  `h1_alternative_rejection_justified`,
  `h1_alternative_rejection_justified_of_hasSimpleEigenvalues`, and
  `h1_alternative_rejection_justified_of_ker_eq_bot`: asymptotic equivalence of the `s`-th term to
  `(n / 2) ⟪f_s, μ_X - μ_Y⟫^2 / λ_s` and divergence `D̂_T^2 → +∞` in probability for `T > s`.

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Section 3.3
  (Remark at lines 384–390).
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open TauCeti.OperatorGauge (Carrier)
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

section AlternativeDivergence

/-- Each individual spectral direction `t < T` gives a nonnegative lower bound on the unbalanced
`stNormalizedMMD` statistic `D̂_T^2` (Remark, line 387). -/
theorem single_direction_le_stNormalizedMMD_unbalanced {Z : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    {n_X n_Y T t : ℕ} (ht : t < T) (X : Fin n_X → Z) (Y : Fin n_Y → Z) :
    (((n_X : ℝ) * (n_Y : ℝ)) / ((n_X : ℝ) + (n_Y : ℝ))) *
        ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
          empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
        opEigenvalue (empiricalWithinGroupCovOp H X Y) t ≤
      stNormalizedMMD H T X Y := by
  rw [stNormalizedMMD_eq_sum_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.single_le_sum
    (fun s _ ↦ div_nonneg
      (sq_nonneg ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) s,
        empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ)
      (opEigenvalue_nonneg (empiricalWithinGroupCovOp H X Y) s))
    (Finset.mem_range.mpr ht)

/-- Balanced-sample single-direction lower bound on `stNormalizedMMD` (Remark, line 387):
`(n / 2) * ⟪f̂_t, μ̂_X - μ̂_Y⟫_ℝ^2 / λ̂_t ≤ D̂_T^2` whenever `0 < n` and `t < T`. -/
theorem single_direction_le_stNormalizedMMD {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n T t : ℕ} (hn : 0 < n)
    (ht : t < T) (X Y : Fin n → Z) :
    ((n : ℝ) / 2) *
        ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
          empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
        opEigenvalue (empiricalWithinGroupCovOp H X Y) t ≤
      stNormalizedMMD H T X Y := by
  rw [stNormalizedMMD_balanced H hn T X Y, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.single_le_sum
    (fun s _ ↦ div_nonneg
      (sq_nonneg ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) s,
        empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ)
      (opEigenvalue_nonneg (empiricalWithinGroupCovOp H X Y) s))
    (Finset.mem_range.mpr ht)

private lemma integrable_scalarKernel_diag {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) :
    Integrable (fun z ↦ scalarKernel H z z) P := by
  have heq : (fun z ↦ scalarKernel H z z) = fun z ↦ ‖featureMap H z‖ ^ 2 :=
    funext fun z ↦ (norm_featureMap_sq H z).symm
  rw [heq]
  refine Integrable.of_bound (hφ.norm.pow 2).aestronglyMeasurable Mk
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_featureMap_sq]
  exact ((isBoundedKernel_iff H).mp hMk).2 z

/-- Under `H₁` (`P_X ≠ P_Y`) and a characteristic bounded kernel, any orthonormal Hilbert basis of
`H` contains a basis element non-orthogonal to `μ_X - μ_Y`. -/
theorem exists_eigenbasis_inner_meanEmbedding_ne_zero {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    (hchar : IsCharacteristicKernel H) (hne : P_X ≠ P_Y)
    {s : Type*} (b : HilbertBasis s ℝ H) :
    ∃ x : s, ⟪b x, meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ ≠ 0 := by
  have hX := integrable_scalarKernel_diag H P_X hMk hφ
  have hY := integrable_scalarKernel_diag H P_Y hMk hφ
  have hdiff : meanEmbedding H P_X - meanEmbedding H P_Y ≠ 0 := fun h0 ↦
    hne ((eq_iff_meanEmbedding_eq H hchar hX hY).mpr (sub_eq_zero.mp h0))
  by_contra hall
  push Not at hall
  have hrepr : b.repr (meanEmbedding H P_X - meanEmbedding H P_Y) = 0 := by
    ext x
    rw [b.repr_apply_apply, hall x]
    rfl
  exact hdiff (b.repr.injective (hrepr.trans (map_zero b.repr).symm))

/-- Positivity `0 < ⟪μ_X - μ_Y, Σ (μ_X - μ_Y)⟫_ℝ` (`μ_X - μ_Y ∉ ker Σ` for nonnegative
self-adjoint `Σ`) directly implies `μ_X ≠ μ_Y` and `P_X ≠ P_Y` (`H₁`), without assuming a
characteristic kernel or `ker Σ = ⊥`. -/
theorem ne_of_inner_withinGroupCovOp_pos {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    {P_X P_Y : Measure Z} {p : ℝ}
    (hcov : 0 < ⟪meanEmbedding H P_X - meanEmbedding H P_Y,
      (withinGroupCovOp H p P_X P_Y).toContinuousLinearMap
        (meanEmbedding H P_X - meanEmbedding H P_Y)⟫_ℝ) :
    meanEmbedding H P_X ≠ meanEmbedding H P_Y ∧ P_X ≠ P_Y := by
  have hμ : meanEmbedding H P_X ≠ meanEmbedding H P_Y := fun h ↦ by
    rw [h, sub_self, map_zero, inner_zero_right] at hcov
    exact lt_irrefl 0 hcov
  exact ⟨hμ, fun h ↦ hμ (congrArg (meanEmbedding H) h)⟩

/-- For a bounded kernel with strongly measurable feature map, whenever
`0 < ⟪μ_X - μ_Y, Σ (μ_X - μ_Y)⟫_ℝ` (so `μ_X - μ_Y ∉ ker Σ`, entailing `μ_X ≠ μ_Y` and
`P_X ≠ P_Y` under `H₁` by `ne_of_inner_withinGroupCovOp_pos`) for
`Σ = withinGroupCovOp H (1 / 2) P_X P_Y`, there exists `s : ℕ` with `0 < λ_s` and
`⟪f_s, μ_X - μ_Y⟫_ℝ ≠ 0` (Remark, line 385). -/
theorem exists_opEigenvec_inner_meanEmbedding_ne_zero {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    (hcov : 0 < ⟪meanEmbedding H P_X - meanEmbedding H P_Y,
      (withinGroupCovOp H (1 / 2) P_X P_Y).toContinuousLinearMap
        (meanEmbedding H P_X - meanEmbedding H P_Y)⟫_ℝ) :
    ∃ s : ℕ, 0 < opEigenvalue (withinGroupCovOp H (1 / 2) P_X P_Y) s ∧
      ⟪opEigenvec (withinGroupCovOp H (1 / 2) P_X P_Y) s,
        meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ ≠ 0 := by
  let SigmaOp := withinGroupCovOp H (1 / 2) P_X P_Y
  let v := meanEmbedding H P_X - meanEmbedding H P_Y
  have hex_s : ∃ s : ℕ, ⟪opEigenvec SigmaOp s, v⟫_ℝ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have htr0 : ∀ N : ℕ, (truncatedSpectralOp SigmaOp N).toContinuousLinearMap v = 0 := fun N ↦ by
      rw [truncatedSpectralOp_def, toContinuousLinearMap_sum, sum_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [Carrier.toContinuousLinearMap_smul, smul_apply, toContinuousLinearMap_outerSq_apply,
        hzero t, zero_smul, smul_zero]
    have hlim : Tendsto (fun N : ℕ ↦ (truncatedSpectralOp SigmaOp N).toContinuousLinearMap v)
        atTop (𝓝 (SigmaOp.toContinuousLinearMap v)) := by
      have hhs := tendsto_truncatedSpectralOp
        (isSymmNonnegHS_withinGroupCovOp H (p := 1 / 2) (by norm_num) (by norm_num)
          P_X P_Y hMk hφ)
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h0 : Tendsto (fun N : ℕ ↦ ‖truncatedSpectralOp SigmaOp N - SigmaOp‖ * ‖v‖)
          atTop (𝓝 (0 * ‖v‖)) := (tendsto_iff_norm_sub_tendsto_zero.mp hhs).mul_const ‖v‖
      rw [zero_mul] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ norm_nonneg _) fun N ↦ ?_
      have hsub : (truncatedSpectralOp SigmaOp N).toContinuousLinearMap v -
          SigmaOp.toContinuousLinearMap v =
          (truncatedSpectralOp SigmaOp N - SigmaOp).toContinuousLinearMap v := by
        rw [Carrier.toContinuousLinearMap_sub, sub_apply]
      rw [hsub]
      exact norm_toContinuousLinearMap_apply_le _ v
    have hlim0 : Tendsto (fun N : ℕ ↦ (truncatedSpectralOp SigmaOp N).toContinuousLinearMap v)
        atTop (𝓝 (0 : H)) := tendsto_const_nhds.congr fun N ↦ (htr0 N).symm
    have hSv0 : SigmaOp.toContinuousLinearMap v = 0 := tendsto_nhds_unique hlim hlim0
    have hcov' : 0 < ⟪v, SigmaOp.toContinuousLinearMap v⟫_ℝ := hcov
    rw [hSv0, inner_zero_right] at hcov'
    exact lt_irrefl 0 hcov'
  obtain ⟨s, hs⟩ := hex_s
  refine ⟨s, ?_, hs⟩
  rcases eq_or_lt_of_le (opEigenvalue_nonneg SigmaOp s) with h0 | hpos
  · exfalso
    rw [opEigenvec_eq_zero_of_opEigenvalue_eq_zero h0.symm, inner_zero_left] at hs
    exact hs rfl
  · exact hpos

private lemma stronglyMeasurable_empMean {Z H : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (hφ : StronglyMeasurable (featureMap H)) (n : ℕ) :
    StronglyMeasurable (empiricalMeanEmbedding H (Z := Z) (n := n)) := by
  rw [show (empiricalMeanEmbedding H (Z := Z) (n := n)) =
      fun X ↦ (n : ℝ)⁻¹ • ∑ i, featureMap H (X i) from funext (empiricalMeanEmbedding_def H)]
  exact (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    hφ.comp_measurable (measurable_pi_apply i)).fun_const_smul _

private lemma stronglyMeasurable_empWithin {Z H : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (hφ : StronglyMeasurable (featureMap H)) (n : ℕ) :
    StronglyMeasurable fun p : (Fin n → Z) × (Fin n → Z) ↦
      empiricalWithinGroupCovOp H p.1 p.2 := by
  have hm := stronglyMeasurable_empMean (H := H) hφ n
  have hc : StronglyMeasurable (empiricalCovOp H (Z := Z) (n := n)) := by
    rw [show (empiricalCovOp H (Z := Z) (n := n)) =
        fun X ↦ (n : ℝ)⁻¹ • ∑ i, outerSq (featureMap H (X i) - empiricalMeanEmbedding H X) from
      funext (empiricalCovOp_def H)]
    exact (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ continuous_outerSq.comp_stronglyMeasurable
      ((hφ.comp_measurable (measurable_pi_apply i)).fun_sub hm)).fun_const_smul _
  rw [show (fun p : (Fin n → Z) × (Fin n → Z) ↦ empiricalWithinGroupCovOp H p.1 p.2) =
      fun p ↦ ((n : ℝ) / ((n : ℝ) + (n : ℝ))) • empiricalCovOp H p.1 +
        ((n : ℝ) / ((n : ℝ) + (n : ℝ))) • empiricalCovOp H p.2 from
    funext fun p ↦ empiricalWithinGroupCovOp_def H p.1 p.2]
  exact ((hc.comp_measurable measurable_fst).const_smul ((n : ℝ) / ((n : ℝ) + (n : ℝ)))).add
    ((hc.comp_measurable measurable_snd).const_smul ((n : ℝ) / ((n : ℝ) + (n : ℝ))))

private lemma norm_empMean_le {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) {n : ℕ} (X : Fin n → Z) :
    ‖empiricalMeanEmbedding H X‖ ≤ √Mk := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalMeanEmbedding_def, Real.sqrt_nonneg]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [empiricalMeanEmbedding_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, featureMap H (X i)‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖featureMap H (X i)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, √Mk :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ norm_featureMap_le_sqrt H hMk (X i))
              (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = √Mk := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_ne]

private lemma tendsto_log_add_two_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    hlog.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ 1 + 2 * (n : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
    refine Tendsto.congr' heq.symm ?_
    have hinvN : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinvN)
  have heq : (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / (n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) * (((n : ℝ) + 2) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne, hne2]
  refine Tendsto.congr' heq.symm ?_
  simpa using h1.mul h2

private noncomputable def h1GoodSet {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) (Mk a : ℝ) (n : ℕ) : Set ((Fin n → Z) × (Fin n → Z)) :=
  let b := 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) / √(n : ℝ)
  {p | ‖empiricalMeanEmbedding H p.1 - meanEmbedding H P_X‖ ≤ a ∧
    ‖empiricalMeanEmbedding H p.2 - meanEmbedding H P_Y‖ ≤ a ∧
    ‖empiricalWithinGroupCovOp H p.1 p.2 - withinGroupCovOp H (1 / 2) P_X P_Y‖ ≤ b}

private lemma h1GoodSet_measurable {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) (hφ : StronglyMeasurable (featureMap H)) (Mk a : ℝ) (n : ℕ) :
    MeasurableSet (h1GoodSet H P_X P_Y Mk a n) := by
  have hm1 : Measurable fun p : (Fin n → Z) × (Fin n → Z) ↦
      ‖empiricalMeanEmbedding H p.1 - meanEmbedding H P_X‖ :=
    (((stronglyMeasurable_empMean (H := H) hφ n).comp_measurable measurable_fst).fun_sub
      stronglyMeasurable_const).norm.measurable
  have hm2 : Measurable fun p : (Fin n → Z) × (Fin n → Z) ↦
      ‖empiricalMeanEmbedding H p.2 - meanEmbedding H P_Y‖ :=
    (((stronglyMeasurable_empMean (H := H) hφ n).comp_measurable measurable_snd).fun_sub
      stronglyMeasurable_const).norm.measurable
  have hm3 : Measurable fun p : (Fin n → Z) × (Fin n → Z) ↦
      ‖empiricalWithinGroupCovOp H p.1 p.2 - withinGroupCovOp H (1 / 2) P_X P_Y‖ :=
    ((stronglyMeasurable_empWithin (H := H) hφ n).fun_sub
      stronglyMeasurable_const).norm.measurable
  exact (measurableSet_le hm1 measurable_const).inter
    ((measurableSet_le hm2 measurable_const).inter (measurableSet_le hm3 measurable_const))

private lemma h1GoodSet_compl_tendsto_zero {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real (h1GoodSet H P_X P_Y Mk a n)ᶜ)
      atTop (𝓝 0) := by
  have hm_tail : ∀ (Q : Measure Z) [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n),
      (sampleMeasure Q n).real {X | a < ‖empiricalMeanEmbedding H X - meanEmbedding H Q‖} ≤
        Mk / ((n : ℝ) * a ^ 2) := fun Q _ n hn ↦ by
    let g : (Fin n → Z) → ℝ := fun X ↦ ‖empiricalMeanEmbedding H X - meanEmbedding H Q‖ ^ 2
    have hg_meas : StronglyMeasurable g :=
      ((stronglyMeasurable_empMean (H := H) hφ n).fun_sub stronglyMeasurable_const).norm.pow 2
    have hg_int : Integrable g (sampleMeasure Q n) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable ((2 * √Mk) ^ 2)
        (Eventually.of_forall fun X ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
          linarith [norm_empMean_le hMk X, norm_meanEmbedding_le_sqrt H Q hMk])
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun X ↦ sq_nonneg (‖empiricalMeanEmbedding H X - meanEmbedding H Q‖))
      hg_int (a ^ 2)
    have hsub : {X : Fin n → Z | a < ‖empiricalMeanEmbedding H X - meanEmbedding H Q‖} ⊆
        {X | a ^ 2 ≤ g X} := fun X hX ↦ by
      dsimp only [Set.mem_ofPred_eq, g] at hX ⊢
      exact pow_le_pow_left₀ ha.le hX.le 2
    have hint := integral_norm_empiricalMeanEmbedding_sub_sq_le H Q hMk hφ hn
    have hle1 : a ^ 2 * (sampleMeasure Q n).real
          {X | a < ‖empiricalMeanEmbedding H X - meanEmbedding H Q‖} ≤ Mk / (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg a)).trans (hmarkov.trans hint)
    have hle2 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (sq_nonneg a))
    rw [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos ha).ne', one_mul] at hle2
    exact hle2.trans_eq (by ring)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (twoSampleMeasure P_X P_Y n n).real (h1GoodSet H P_X P_Y Mk a n)ᶜ ≤
        2 * (Mk / ((n : ℝ) * a ^ 2)) + 2 / ((n : ℝ) + 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < n := Nat.lt_of_succ_le hn
    let EX : Set (Fin n → Z) := {X | a < ‖empiricalMeanEmbedding H X - meanEmbedding H P_X‖}
    let EY : Set (Fin n → Z) := {Y | a < ‖empiricalMeanEmbedding H Y - meanEmbedding H P_Y‖}
    let b := 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) / √(n : ℝ)
    let ES : Set ((Fin n → Z) × (Fin n → Z)) :=
      {p | b < ‖empiricalWithinGroupCovOp H p.1 p.2 - withinGroupCovOp H (1 / 2) P_X P_Y‖}
    have hEX_meas : MeasurableSet EX := measurableSet_lt measurable_const
      ((stronglyMeasurable_empMean (H := H) hφ n).fun_sub stronglyMeasurable_const).norm.measurable
    have hEY_meas : MeasurableSet EY := measurableSet_lt measurable_const
      ((stronglyMeasurable_empMean (H := H) hφ n).fun_sub stronglyMeasurable_const).norm.measurable
    have hsub : (h1GoodSet H P_X P_Y Mk a n)ᶜ ⊆ (Prod.fst ⁻¹' EX) ∪ (Prod.snd ⁻¹' EY) ∪ ES := by
      intro p hp
      simp only [h1GoodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le] at hp
      by_cases h1 : a < ‖empiricalMeanEmbedding H p.1 - meanEmbedding H P_X‖
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : a < ‖empiricalMeanEmbedding H p.2 - meanEmbedding H P_Y‖
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (hp (not_lt.mp h1) (not_lt.mp h2))
    have hfst : (twoSampleMeasure P_X P_Y n n).real (Prod.fst ⁻¹' EX) =
        (sampleMeasure P_X n).real EX := by
      rw [twoSampleMeasure_def]
      exact (measurePreserving_fst (μ := sampleMeasure P_X n)
        (ν := sampleMeasure P_Y n)).measureReal_preimage hEX_meas.nullMeasurableSet
    have hsnd : (twoSampleMeasure P_X P_Y n n).real (Prod.snd ⁻¹' EY) =
        (sampleMeasure P_Y n).real EY := by
      rw [twoSampleMeasure_def]
      exact (measurePreserving_snd (μ := sampleMeasure P_X n)
        (ν := sampleMeasure P_Y n)).measureReal_preimage hEY_meas.nullMeasurableSet
    have hcov_tail : (twoSampleMeasure P_X P_Y n n).real ES ≤ 2 / ((n : ℝ) + 2) := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hδ : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
      have htail := blanchard_withinGroupCovOp_tail H P_X P_Y hMk hφ hn_pos hn_pos hδ
      have hdiv_half : (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 / 2 := by
        rw [← two_mul]; field_simp [hnR.ne']
      have hcoeff : 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) *
            ((√(n : ℝ) + √(n : ℝ)) / ((n : ℝ) + (n : ℝ))) = b := by
        have hsq : √(n : ℝ) / (n : ℝ) = (√(n : ℝ))⁻¹ := by
          rw [div_eq_iff hnR.ne']
          symm
          calc (√(n : ℝ))⁻¹ * (n : ℝ)
              = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ)) := by rw [Real.mul_self_sqrt hnR.le]
            _ = ((√(n : ℝ))⁻¹ * √(n : ℝ)) * √(n : ℝ) := by ring
            _ = 1 * √(n : ℝ) := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hnR).ne']
            _ = √(n : ℝ) := one_mul _
        calc 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) *
              ((√(n : ℝ) + √(n : ℝ)) / ((n : ℝ) + (n : ℝ)))
            = 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) * (√(n : ℝ) / (n : ℝ)) := by ring
          _ = 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) * (√(n : ℝ))⁻¹ := by rw [hsq]
          _ = b := by dsimp [b]; ring
      rw [hdiv_half, hcoeff, Real.exp_neg, Real.exp_log (by linarith : 0 < (n : ℝ) + 2)] at htail
      exact htail.trans_eq (by ring)
    calc (twoSampleMeasure P_X P_Y n n).real (h1GoodSet H P_X P_Y Mk a n)ᶜ
        ≤ (twoSampleMeasure P_X P_Y n n).real ((Prod.fst ⁻¹' EX) ∪ (Prod.snd ⁻¹' EY) ∪ ES) :=
            measureReal_mono hsub
      _ ≤ ((twoSampleMeasure P_X P_Y n n).real (Prod.fst ⁻¹' EX) +
            (twoSampleMeasure P_X P_Y n n).real (Prod.snd ⁻¹' EY)) +
            (twoSampleMeasure P_X P_Y n n).real ES :=
            (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
      _ ≤ (Mk / ((n : ℝ) * a ^ 2) + Mk / ((n : ℝ) * a ^ 2)) + 2 / ((n : ℝ) + 2) := by
            rw [hfst, hsnd]
            exact add_le_add (add_le_add (hm_tail P_X hn_pos) (hm_tail P_Y hn_pos)) hcov_tail
      _ = 2 * (Mk / ((n : ℝ) * a ^ 2)) + 2 / ((n : ℝ) + 2) := by ring
  have hlim_ub : Tendsto (fun n : ℕ ↦ 2 * (Mk / ((n : ℝ) * a ^ 2)) + 2 / ((n : ℝ) + 2))
      atTop (𝓝 0) := by
    have hinvN : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht1 : Tendsto (fun n : ℕ ↦ 2 * (Mk / ((n : ℝ) * a ^ 2))) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ 2 * (Mk / ((n : ℝ) * a ^ 2))) =
          fun n : ℕ ↦ (2 * Mk / a ^ 2) * (n : ℝ)⁻¹ := funext fun n ↦ by ring
      rw [heq]; simpa using tendsto_const_nhds.mul hinvN
    have ht2 : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hadd)
    simpa using ht1.add ht2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

private lemma tendsto_blanchard_rate (Mk : ℝ) :
    Tendsto (fun n : ℕ ↦ 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) / √(n : ℝ))
      atTop (𝓝 0) := by
  have hinv_sqrt : Tendsto (fun n : ℕ ↦ (1 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).congr fun n ↦ (one_div (√(n : ℝ))).symm
  have hsqrt_div : Tendsto (fun n : ℕ ↦ √(Real.log ((n : ℝ) + 2) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp tendsto_log_add_two_div_nat
  have heq : (fun n : ℕ ↦ 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) / √(n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ (6 * Mk) * (1 / √(n : ℝ)) +
        (6 * Mk / √2) * √(Real.log ((n : ℝ) + 2) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    rw [Real.sqrt_div hlog_nn 2, Real.sqrt_div hlog_nn (n : ℝ)]
    ring
  refine Tendsto.congr' heq.symm ?_
  simpa using (tendsto_const_nhds.mul hinv_sqrt).add (tendsto_const_nhds.mul hsqrt_div)

private lemma h1_pointwise_ratio_err {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) {s n : ℕ}
    (hn : 0 < n) {X Y : Fin n → Z} {a b ε : ℝ} (hε : 0 < ε)
    (hΔ : 0 < spectralHalfGap (withinGroupCovOp H (1 / 2) P_X P_Y) s)
    (hc_ne : ⟪opEigenvec (withinGroupCovOp H (1 / 2) P_X P_Y) s,
      meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ ≠ 0)
    (ha_bd : 2 * a ≤ min 1 (ε * ⟪opEigenvec (withinGroupCovOp H (1 / 2) P_X P_Y) s,
      meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ ^ 2 /
      (8 * (2 * |⟪opEigenvec (withinGroupCovOp H (1 / 2) P_X P_Y) s,
        meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ| + 1))) / 2)
    (hb_gap : b < spectralHalfGap (withinGroupCovOp H (1 / 2) P_X P_Y) s / 2)
    (hb_lam : b ≤ opEigenvalue (withinGroupCovOp H (1 / 2) P_X P_Y) s / 2)
    (hb_eps : b ≤ ε * opEigenvalue (withinGroupCovOp H (1 / 2) P_X P_Y) s / 8)
    (hb_e : (8 * √Mk / spectralHalfGap (withinGroupCovOp H (1 / 2) P_X P_Y) s) * b ≤
      min 1 (ε * ⟪opEigenvec (withinGroupCovOp H (1 / 2) P_X P_Y) s,
        meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ ^ 2 /
        (8 * (2 * |⟪opEigenvec (withinGroupCovOp H (1 / 2) P_X P_Y) s,
          meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ| + 1))))
    (hX_bd : ‖empiricalMeanEmbedding H X - meanEmbedding H P_X‖ ≤ a)
    (hY_bd : ‖empiricalMeanEmbedding H Y - meanEmbedding H P_Y‖ ≤ a)
    (hC_bd : ‖empiricalWithinGroupCovOp H X Y - withinGroupCovOp H (1 / 2) P_X P_Y‖ ≤ b) :
    let SigmaOp := withinGroupCovOp H (1 / 2) P_X P_Y
    let SigmaHat := empiricalWithinGroupCovOp H X Y
    let c := ⟪opEigenvec SigmaOp s, meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ
    0 < opEigenvalue SigmaHat s ∧
      |((((n : ℝ) / 2) * ⟪opEigenvec SigmaHat s,
          empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
          opEigenvalue SigmaHat s) /
        (((n : ℝ) / 2) * c ^ 2 / opEigenvalue SigmaOp s)) - 1| ≤ ε / 2 := by
  let SigmaOp := withinGroupCovOp H (1 / 2) P_X P_Y
  let SigmaHat := empiricalWithinGroupCovOp H X Y
  let f := opEigenvec SigmaOp s
  let fHat := opEigenvec SigmaHat s
  let lam := opEigenvalue SigmaOp s
  let lamHat := opEigenvalue SigmaHat s
  let Δ := spectralHalfGap SigmaOp s
  let μ := meanEmbedding H P_X - meanEmbedding H P_Y
  let μHat := empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y
  let c := ⟪f, μ⟫_ℝ
  have hlam_pos : 0 < lam := opEigenvalue_pos_of_spectralHalfGap_pos hΔ
  have hΔ_pos : 0 < Δ := hΔ
  have hc_ne' : c ≠ 0 := hc_ne
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne'
  have hb_nn : 0 ≤ b := (norm_nonneg _).trans hC_bd
  have hgap_lt : ‖SigmaHat - SigmaOp‖ < Δ / 2 := hC_bd.trans_lt hb_gap
  have hlamHat_pos : 0 < lamHat := (opEigenvalue_pos_of_norm_sub_lt hgap_lt).2
  have hsymm_op : IsSymmNonnegHS SigmaOp :=
    isSymmNonnegHS_withinGroupCovOp H (p := 1 / 2) (by norm_num) (by norm_num) P_X P_Y hMk hφ
  have hsymm_hat : IsSymmNonnegHS SigmaHat := isSymmNonnegHS_empiricalWithinGroupCovOp H X Y
  let sg := unitSign ⟪f, fHat⟫_ℝ
  have hpert : ‖sg • f - fHat‖ ≤ 2 * b / Δ :=
    (eigenvec_perturbation_of_isSymmNonnegHS hsymm_op hsymm_hat hgap_lt).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC_bd zero_le_two) hΔ_pos.le)
  have hμHat_norm : ‖μHat‖ ≤ 2 * √Mk := (norm_sub_le _ _).trans (by
    linarith [norm_empMean_le hMk X, norm_empMean_le hMk Y])
  have hμdiff_norm : ‖μHat - μ‖ ≤ 2 * a := by
    rw [show μHat - μ = (empiricalMeanEmbedding H X - meanEmbedding H P_X) -
        (empiricalMeanEmbedding H Y - meanEmbedding H P_Y) by dsimp [μHat, μ]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add hX_bd hY_bd).trans_eq (two_mul a).symm)
  have hsg_norm : ‖sg • f‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_unitSign, (opEigenvec_spec hsymm_op hlam_pos).1, mul_one]
  let e := min 1 (ε * c ^ 2 / (8 * (2 * |c| + 1)))
  have he_pos : 0 < e := lt_min zero_lt_one (by positivity)
  have hdiff_c : |⟪fHat, μHat⟫_ℝ - sg * c| ≤ e := by
    have h1 : ⟪fHat - sg • f, μHat⟫_ℝ = ⟪fHat, μHat⟫_ℝ - sg * ⟪f, μHat⟫_ℝ := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    have h2 : ⟪sg • f, μHat - μ⟫_ℝ = sg * ⟪f, μHat⟫_ℝ - sg * ⟪f, μ⟫_ℝ := by
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right]; ring
    have hsplit : ⟪fHat, μHat⟫_ℝ - sg * c = ⟪fHat - sg • f, μHat⟫_ℝ + ⟪sg • f, μHat - μ⟫_ℝ := by
      dsimp only [c]; linarith
    calc |⟪fHat, μHat⟫_ℝ - sg * c|
        ≤ |⟪fHat - sg • f, μHat⟫_ℝ| + |⟪sg • f, μHat - μ⟫_ℝ| := by
            rw [hsplit]; exact abs_add_le _ _
      _ ≤ ‖fHat - sg • f‖ * ‖μHat‖ + ‖sg • f‖ * ‖μHat - μ‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (2 * b / Δ) * (2 * √Mk) + 1 * (2 * a) := by
            rw [norm_sub_rev fHat (sg • f), hsg_norm]
            exact add_le_add
              (mul_le_mul hpert hμHat_norm (norm_nonneg _)
                (div_nonneg (mul_nonneg zero_le_two hb_nn) hΔ_pos.le))
              (mul_le_mul_of_nonneg_left hμdiff_norm zero_le_one)
      _ = (8 * √Mk / Δ) * b / 2 + 2 * a := by ring
      _ ≤ e / 2 + e / 2 := add_le_add (div_le_div_of_nonneg_right hb_e zero_le_two) ha_bd
      _ = e := add_halves e
  have hsum_c : |⟪fHat, μHat⟫_ℝ + sg * c| ≤ 2 * |c| + 1 := by
    have htri : |⟪fHat, μHat⟫_ℝ + sg * c| ≤ |⟪fHat, μHat⟫_ℝ - sg * c| + 2 * |sg * c| := by
      have : ⟪fHat, μHat⟫_ℝ + sg * c = (⟪fHat, μHat⟫_ℝ - sg * c) + 2 * (sg * c) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num])
    have hsgc : |sg * c| = |c| := by rw [abs_mul, abs_unitSign, one_mul]
    have he1 : e ≤ 1 := min_le_left _ _
    linarith [hdiff_c]
  have hsq_diff : |⟪fHat, μHat⟫_ℝ ^ 2 - c ^ 2| ≤ ε * c ^ 2 / 8 := by
    have hsg_sq : (sg * c) ^ 2 = c ^ 2 := by rw [mul_pow, unitSign_sq, one_mul]
    have hfac : ⟪fHat, μHat⟫_ℝ ^ 2 - c ^ 2 =
        (⟪fHat, μHat⟫_ℝ - sg * c) * (⟪fHat, μHat⟫_ℝ + sg * c) := by rw [← hsg_sq]; ring
    have he2 : e ≤ ε * c ^ 2 / (8 * (2 * |c| + 1)) := min_le_right _ _
    have hpos_den : 0 < 2 * |c| + 1 := by positivity
    calc |⟪fHat, μHat⟫_ℝ ^ 2 - c ^ 2|
        = |⟪fHat, μHat⟫_ℝ - sg * c| * |⟪fHat, μHat⟫_ℝ + sg * c| := by rw [hfac, abs_mul]
      _ ≤ e * (2 * |c| + 1) := mul_le_mul hdiff_c hsum_c (abs_nonneg _) he_pos.le
      _ ≤ (ε * c ^ 2 / (8 * (2 * |c| + 1))) * (2 * |c| + 1) := by gcongr
      _ = ε * c ^ 2 / 8 := by field_simp [hpos_den.ne']
  have hhoff : |lam - lamHat| ≤ b := by
    have hhw : |opEigenvalue SigmaHat s - opEigenvalue SigmaOp s| ≤ ‖SigmaHat - SigmaOp‖ :=
      hoffman_wielandt_hs_sub SigmaHat SigmaOp s
    rw [abs_sub_comm] at hhw
    exact hhw.trans hC_bd
  have hlamHat_lb : lam / 2 ≤ lamHat := by linarith [(abs_sub_le_iff.mp hhoff).1, hb_lam]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio_eq :
      (((n : ℝ) / 2) * ⟪fHat, μHat⟫_ℝ ^ 2 / lamHat) / (((n : ℝ) / 2) * c ^ 2 / lam) - 1 =
        ((⟪fHat, μHat⟫_ℝ ^ 2 - c ^ 2) * lam + c ^ 2 * (lam - lamHat)) / (c ^ 2 * lamHat) := by
    field_simp [hnR.ne', hlamHat_pos.ne', hlam_pos.ne', hc_ne']
    ring
  refine ⟨hlamHat_pos, ?_⟩
  rw [hratio_eq, abs_div, abs_of_pos (mul_pos hc2_pos hlamHat_pos)]
  have hnum : |(⟪fHat, μHat⟫_ℝ ^ 2 - c ^ 2) * lam + c ^ 2 * (lam - lamHat)| ≤
      (ε * c ^ 2 / 8) * lam + c ^ 2 * (ε * lam / 8) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hlam_pos, abs_of_pos hc2_pos]
    exact add_le_add (mul_le_mul_of_nonneg_right hsq_diff hlam_pos.le)
      (mul_le_mul_of_nonneg_left (hhoff.trans hb_eps) hc2_pos.le)
  have hden : c ^ 2 * (lam / 2) ≤ c ^ 2 * lamHat := mul_le_mul_of_nonneg_left hlamHat_lb hc2_pos.le
  calc |(⟪fHat, μHat⟫_ℝ ^ 2 - c ^ 2) * lam + c ^ 2 * (lam - lamHat)| / (c ^ 2 * lamHat)
      ≤ ((ε * c ^ 2 / 8) * lam + c ^ 2 * (ε * lam / 8)) / (c ^ 2 * (lam / 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = ε / 2 := by field_simp [hc_ne', hlam_pos.ne']; ring

/-- Consistency of the single-direction normalized statistic `((n/2) ⟪f̂_s, μ̂_X - μ̂_Y⟫^2 / λ̂_s)`
relative to `((n/2) ⟪f_s, μ_X - μ_Y⟫^2 / λ_s)` in probability as `n → ∞` (Remark, line 387). -/
theorem single_direction_ratio_tendsto_one_in_prob {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) {s : ℕ}
    (hΔ : 0 < spectralHalfGap (withinGroupCovOp H (1 / 2) P_X P_Y) s)
    (hc_ne : ⟪opEigenvec (withinGroupCovOp H (1 / 2) P_X P_Y) s,
      meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    let SigmaOp := withinGroupCovOp H (1 / 2) P_X P_Y
    let c := ⟪opEigenvec SigmaOp s, meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ
    Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
        {p | ε ≤ |((((n : ℝ) / 2) *
            ⟪opEigenvec (empiricalWithinGroupCovOp H p.1 p.2) s,
              empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2⟫_ℝ ^ 2 /
            opEigenvalue (empiricalWithinGroupCovOp H p.1 p.2) s) /
          (((n : ℝ) / 2) * c ^ 2 / opEigenvalue SigmaOp s)) - 1|})
      atTop (𝓝 0) := by
  let SigmaOp := withinGroupCovOp H (1 / 2) P_X P_Y
  let lam := opEigenvalue SigmaOp s
  let Δ := spectralHalfGap SigmaOp s
  let c := ⟪opEigenvec SigmaOp s, meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ
  let e := min 1 (ε * c ^ 2 / (8 * (2 * |c| + 1)))
  have hMk_nn : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hΔ_pos : 0 < Δ := hΔ
  have hlam_pos : 0 < lam := opEigenvalue_pos_of_spectralHalfGap_pos hΔ
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  have he_pos : 0 < e := lt_min zero_lt_one (by positivity)
  let a : ℝ := e / 4
  have ha_pos : 0 < a := by positivity
  have ha_bd : 2 * a ≤ e / 2 := by dsimp [a]; linarith
  let thresh : ℝ := min (Δ / 2) (min (lam / 2) (min (ε * lam / 8)
    (e * Δ / (8 * (√Mk + 1)))))
  have hthresh_pos : 0 < thresh := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hb_ev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) / √(n : ℝ) < thresh :=
    (eventually_ge_atTop 1).and ((tendsto_blanchard_rate Mk).eventually (Iio_mem_nhds hthresh_pos))
  have hsub_ev : ∀ᶠ n : ℕ in atTop,
      (twoSampleMeasure P_X P_Y n n).real
        {p | ε ≤ |((((n : ℝ) / 2) *
            ⟪opEigenvec (empiricalWithinGroupCovOp H p.1 p.2) s,
              empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2⟫_ℝ ^ 2 /
            opEigenvalue (empiricalWithinGroupCovOp H p.1 p.2) s) /
          (((n : ℝ) / 2) * c ^ 2 / lam)) - 1|} ≤
        (twoSampleMeasure P_X P_Y n n).real (h1GoodSet H P_X P_Y Mk a n)ᶜ := by
    refine hb_ev.mono fun n ⟨hn1, hb_lt⟩ ↦ measureReal_mono fun ⟨X, Y⟩ hp ↦ ?_
    intro hgood
    rcases hgood with ⟨hX_bd, hY_bd, hC_bd⟩
    let b := 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) / √(n : ℝ)
    have hb_nn : 0 ≤ b :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMk_nn) (by positivity))
        (Real.sqrt_nonneg _)
    have hb_gap : b < Δ / 2 := hb_lt.trans_le (min_le_left _ _)
    have hb_lam : b ≤ lam / 2 := hb_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hb_eps : b ≤ ε * lam / 8 :=
      hb_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hb_e : (8 * √Mk / Δ) * b ≤ e := by
      have hb_e0 : b ≤ e * Δ / (8 * (√Mk + 1)) := hb_lt.le.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hden_pos : 0 < √Mk + 1 := by positivity
      calc (8 * √Mk / Δ) * b ≤ (8 * (√Mk + 1) / Δ) * (e * Δ / (8 * (√Mk + 1))) :=
            mul_le_mul (by gcongr; linarith) hb_e0 hb_nn (by positivity)
        _ = e := by field_simp [hΔ_pos.ne', hden_pos.ne']
    have hpt := h1_pointwise_ratio_err H P_X P_Y hMk hφ hn1 hε hΔ hc_ne ha_bd
      hb_gap hb_lam hb_eps hb_e hX_bd hY_bd hC_bd
    dsimp only [Set.mem_ofPred_eq] at hp
    linarith [hpt.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h1GoodSet_compl_tendsto_zero H P_X P_Y hMk hφ ha_pos)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hsub_ev

/-- Divergence of `stNormalizedMMD H T X Y` to `+∞` in probability whenever some component
`s < T` has `0 < Δ_s` and `⟪f_s, μ_X - μ_Y⟫_ℝ ≠ 0` (Remark, line 387). -/
theorem stNormalizedMMD_tendsto_atTop_in_prob {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H)) {s T : ℕ} (hs : s < T)
    (hΔ : 0 < spectralHalfGap (withinGroupCovOp H (1 / 2) P_X P_Y) s)
    (hc_ne : ⟪opEigenvec (withinGroupCovOp H (1 / 2) P_X P_Y) s,
      meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ ≠ 0) (M : ℝ) :
    Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
        {p | stNormalizedMMD H T p.1 p.2 ≤ M}) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
        {p | M < stNormalizedMMD H T p.1 p.2}) atTop (𝓝 1) := by
  let SigmaOp := withinGroupCovOp H (1 / 2) P_X P_Y
  let lam := opEigenvalue SigmaOp s
  let Δ := spectralHalfGap SigmaOp s
  let c := ⟪opEigenvec SigmaOp s, meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ
  have hMk_nn : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hΔ_pos : 0 < Δ := hΔ
  have hlam_pos : 0 < lam := opEigenvalue_pos_of_spectralHalfGap_pos hΔ
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  let e := min 1 ((1 / 2 : ℝ) * c ^ 2 / (8 * (2 * |c| + 1)))
  have he_pos : 0 < e := lt_min zero_lt_one (by positivity)
  let a : ℝ := e / 4
  have ha_pos : 0 < a := by positivity
  have ha_bd : 2 * a ≤ e / 2 := by dsimp [a]; linarith
  let thresh : ℝ := min (Δ / 2) (min (lam / 2) (min ((1 / 2 : ℝ) * lam / 8)
    (e * Δ / (8 * (√Mk + 1)))))
  have hthresh_pos : 0 < thresh := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hn_large : ∀ᶠ n : ℕ in atTop,
      (1 ≤ n ∧ M < ((n : ℝ) / 4) * (c ^ 2 / lam)) ∧
        6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) / √(n : ℝ) < thresh := by
    have hnat : ∀ᶠ n : ℕ in atTop, M < ((n : ℝ) / 4) * (c ^ 2 / lam) := by
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) / 4) * (c ^ 2 / lam)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4)).atTop_mul_const
          (div_pos hc2_pos hlam_pos)
      exact ht.eventually (Ioi_mem_atTop M)
    exact ((eventually_ge_atTop 1).and hnat).and
      ((tendsto_blanchard_rate Mk).eventually (Iio_mem_nhds hthresh_pos))
  have hgood_sub : ∀ᶠ n : ℕ in atTop,
      h1GoodSet H P_X P_Y Mk a n ⊆ {p | M < stNormalizedMMD H T p.1 p.2} := by
    refine hn_large.mono fun n ⟨⟨hn1, hM_lt⟩, hb_lt⟩ ⟨X, Y⟩ hgood ↦ ?_
    rcases hgood with ⟨hX_bd, hY_bd, hC_bd⟩
    let b := 6 * Mk * (1 + √(Real.log ((n : ℝ) + 2) / 2)) / √(n : ℝ)
    have hb_nn : 0 ≤ b :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMk_nn) (by positivity))
        (Real.sqrt_nonneg _)
    have hb_gap : b < Δ / 2 := hb_lt.trans_le (min_le_left _ _)
    have hb_lam : b ≤ lam / 2 := hb_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hb_eps : b ≤ (1 / 2 : ℝ) * lam / 8 :=
      hb_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hb_e : (8 * √Mk / Δ) * b ≤ e := by
      have hb_e0 : b ≤ e * Δ / (8 * (√Mk + 1)) := hb_lt.le.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hden_pos : 0 < √Mk + 1 := by positivity
      calc (8 * √Mk / Δ) * b ≤ (8 * (√Mk + 1) / Δ) * (e * Δ / (8 * (√Mk + 1))) :=
            mul_le_mul (by gcongr; linarith) hb_e0 hb_nn (by positivity)
        _ = e := by field_simp [hΔ_pos.ne', hden_pos.ne']
    have hpt := h1_pointwise_ratio_err H P_X P_Y hMk hφ hn1 (by norm_num : (0 : ℝ) < 1 / 2)
      hΔ hc_ne ha_bd hb_gap hb_lam hb_eps hb_e hX_bd hY_bd hC_bd
    let target := ((n : ℝ) / 2) * c ^ 2 / lam
    have htarget_pos : 0 < target := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      dsimp [target]; positivity
    have hratio_lb : (3 / 4 : ℝ) ≤
        (((n : ℝ) / 2) * ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) s,
          empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
          opEigenvalue (empiricalWithinGroupCovOp H X Y) s) / target := by
      have hpt2 : |(((n : ℝ) / 2) * ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) s,
          empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
          opEigenvalue (empiricalWithinGroupCovOp H X Y) s) / target - 1| ≤
          (1 / 2 : ℝ) / 2 := hpt.2
      linarith [(abs_sub_le_iff.mp hpt2).2]
    have hdir_lb : ((n : ℝ) / 4) * (c ^ 2 / lam) ≤
        ((n : ℝ) / 2) * ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) s,
          empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 /
          opEigenvalue (empiricalWithinGroupCovOp H X Y) s := by
      have hmul := mul_le_mul_of_nonneg_right hratio_lb htarget_pos.le
      rw [div_mul_cancel₀ _ htarget_pos.ne'] at hmul
      calc ((n : ℝ) / 4) * (c ^ 2 / lam) = (1 / 2 : ℝ) * target := by dsimp [target]; ring
        _ ≤ (3 / 4 : ℝ) * target := mul_le_mul_of_nonneg_right (by norm_num) htarget_pos.le
        _ ≤ _ := hmul
    exact hM_lt.trans_le (hdir_lb.trans (single_direction_le_stNormalizedMMD H hn1 hs X Y))
  have hle_tend : Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
      {p | stNormalizedMMD H T p.1 p.2 ≤ M}) atTop (𝓝 0) := by
    have hsub_ev : ∀ᶠ n : ℕ in atTop,
        (twoSampleMeasure P_X P_Y n n).real {p | stNormalizedMMD H T p.1 p.2 ≤ M} ≤
          (twoSampleMeasure P_X P_Y n n).real (h1GoodSet H P_X P_Y Mk a n)ᶜ :=
      hgood_sub.mono fun n hsub ↦ measureReal_mono fun p hp hgood ↦ by
        have hgt := hsub hgood
        dsimp only [Set.mem_ofPred_eq] at hp hgt
        exact absurd hgt (not_lt.mpr hp)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h1GoodSet_compl_tendsto_zero H P_X P_Y hMk hφ ha_pos)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hsub_ev
  have hgt_tend : Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
      {p | M < stNormalizedMMD H T p.1 p.2}) atTop (𝓝 1) := by
    have hlow_ev : ∀ᶠ n : ℕ in atTop,
        1 - (twoSampleMeasure P_X P_Y n n).real (h1GoodSet H P_X P_Y Mk a n)ᶜ ≤
          (twoSampleMeasure P_X P_Y n n).real {p | M < stNormalizedMMD H T p.1 p.2} :=
      hgood_sub.mono fun n hsub ↦ by
        have hcomp := probReal_compl_eq_one_sub (μ := twoSampleMeasure P_X P_Y n n)
          (h1GoodSet_measurable H P_X P_Y hφ Mk a n)
        linarith [measureReal_mono (μ := twoSampleMeasure P_X P_Y n n) hsub]
    have hlim_low : Tendsto (fun n : ℕ ↦
        1 - (twoSampleMeasure P_X P_Y n n).real (h1GoodSet H P_X P_Y Mk a n)ᶜ) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (h1GoodSet_compl_tendsto_zero H P_X P_Y hMk hφ ha_pos)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow_ev
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
  exact ⟨hle_tend, hgt_tend⟩

/-- Full alternative-hypothesis consistency theorem (Remark, lines 384–390): for a bounded kernel
with strongly measurable feature map, whenever `0 < ⟪μ_X - μ_Y, Σ (μ_X - μ_Y)⟫_ℝ`
(`μ_X - μ_Y ∉ ker Σ`, entailing `H₁ : P_X ≠ P_Y`) for `Σ = withinGroupCovOp H (1 / 2) P_X P_Y`
and every positive eigenvalue with `⟪f_s, μ_X - μ_Y⟫_ℝ ≠ 0` has positive spectral half-gap
`0 < Δ_s`, there exists a threshold `T₀` such that for all `T ≥ T₀`, `D̂_T^2 → +∞` in probability
as `n → ∞`. -/
theorem h1_alternative_rejection_justified {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    (hcov : 0 < ⟪meanEmbedding H P_X - meanEmbedding H P_Y,
      (withinGroupCovOp H (1 / 2) P_X P_Y).toContinuousLinearMap
        (meanEmbedding H P_X - meanEmbedding H P_Y)⟫_ℝ)
    (hgap : ∀ s : ℕ, 0 < opEigenvalue (withinGroupCovOp H (1 / 2) P_X P_Y) s →
      ⟪opEigenvec (withinGroupCovOp H (1 / 2) P_X P_Y) s,
        meanEmbedding H P_X - meanEmbedding H P_Y⟫_ℝ ≠ 0 →
      0 < spectralHalfGap (withinGroupCovOp H (1 / 2) P_X P_Y) s) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ M : ℝ,
      Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
          {p | stNormalizedMMD H T p.1 p.2 ≤ M}) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
          {p | M < stNormalizedMMD H T p.1 p.2}) atTop (𝓝 1) := by
  obtain ⟨s, hs_lam, hs_ne⟩ :=
    exists_opEigenvec_inner_meanEmbedding_ne_zero H P_X P_Y hMk hφ hcov
  have hΔ := hgap s hs_lam hs_ne
  exact ⟨s + 1, Nat.succ_pos s, fun T hT M ↦
    stNormalizedMMD_tendsto_atTop_in_prob H P_X P_Y hMk hφ (Nat.lt_of_succ_le hT) hΔ hs_ne M⟩

/-- Corollary of `h1_alternative_rejection_justified` when `Σ = withinGroupCovOp H (1 / 2) P_X P_Y`
satisfies global eigenvalue simplicity (`HasSimpleEigenvalues Σ`). -/
theorem h1_alternative_rejection_justified_of_hasSimpleEigenvalues {Z : Type*} (H : Type*)
    [MeasurableSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H Z ℝ] (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    (hcov : 0 < ⟪meanEmbedding H P_X - meanEmbedding H P_Y,
      (withinGroupCovOp H (1 / 2) P_X P_Y).toContinuousLinearMap
        (meanEmbedding H P_X - meanEmbedding H P_Y)⟫_ℝ)
    (hsimple : HasSimpleEigenvalues (withinGroupCovOp H (1 / 2) P_X P_Y)) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ M : ℝ,
      Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
          {p | stNormalizedMMD H T p.1 p.2 ≤ M}) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
          {p | M < stNormalizedMMD H T p.1 p.2}) atTop (𝓝 1) :=
  h1_alternative_rejection_justified H P_X P_Y hMk hφ hcov
    fun _ hs_lam _ ↦ spectralHalfGap_pos_of_hasSimpleEigenvalues hsimple hs_lam

/-- Direct bridge to the Section 3.3 Remark (lines 384–390): when `k` is characteristic,
`P_X ≠ P_Y` (`H₁`), `Σ = withinGroupCovOp H (1 / 2) P_X P_Y` has trivial kernel `ker Σ = ⊥`, and
`Σ` has simple positive eigenvalues (`A₃`), there exists `T₀ > 0` such that `D̂_T^2 → +∞` in
probability for every `T ≥ T₀`. -/
theorem h1_alternative_rejection_justified_of_ker_eq_bot {Z : Type*} (H : Type*)
    [MeasurableSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H Z ℝ] (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    (hchar : IsCharacteristicKernel H) (hne : P_X ≠ P_Y)
    (hker :
      LinearMap.ker (withinGroupCovOp H (1 / 2) P_X P_Y).toContinuousLinearMap.toLinearMap = ⊥)
    (hsimple : HasSimpleEigenvalues (withinGroupCovOp H (1 / 2) P_X P_Y)) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ M : ℝ,
      Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
          {p | stNormalizedMMD H T p.1 p.2 ≤ M}) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (twoSampleMeasure P_X P_Y n n).real
          {p | M < stNormalizedMMD H T p.1 p.2}) atTop (𝓝 1) := by
  let SigmaOp := withinGroupCovOp H (1 / 2) P_X P_Y
  let v := meanEmbedding H P_X - meanEmbedding H P_Y
  have hX := integrable_scalarKernel_diag H P_X hMk hφ
  have hY := integrable_scalarKernel_diag H P_Y hMk hφ
  have hv_ne : v ≠ 0 := fun h0 ↦
    hne ((eq_iff_meanEmbedding_eq H hchar hX hY).mpr (sub_eq_zero.mp h0))
  have hSv_ne : SigmaOp.toContinuousLinearMap v ≠ 0 := by
    intro h0
    have hmem : v ∈ LinearMap.ker SigmaOp.toContinuousLinearMap.toLinearMap :=
      LinearMap.mem_ker.mpr h0
    rw [hker] at hmem
    exact hv_ne (by simpa using hmem)
  rcases isSymmNonnegHS_iff.mp
      (isSymmNonnegHS_withinGroupCovOp H (p := 1 / 2) (by norm_num) (by norm_num)
        P_X P_Y hMk hφ) with ⟨hsymm_sym, hsymm_nn⟩
  have hcov : 0 < ⟪v, SigmaOp.toContinuousLinearMap v⟫_ℝ := by
    rcases eq_or_lt_of_le (hsymm_nn v) with h0 | hpos
    · exfalso
      set w := SigmaOp.toContinuousLinearMap v
      have hpos_form : ∀ t : ℝ, 0 ≤ ⟪v + t • w,
          SigmaOp.toContinuousLinearMap (v + t • w)⟫_ℝ := fun t ↦ hsymm_nn _
      have hexp : ∀ t : ℝ,
          ⟪v + t • w, SigmaOp.toContinuousLinearMap (v + t • w)⟫_ℝ =
          ⟪v, w⟫_ℝ + 2 * t * ‖w‖ ^ 2 + t ^ 2 * ⟪w, SigmaOp.toContinuousLinearMap w⟫_ℝ := by
        intro t
        have hvw : ⟪v, SigmaOp.toContinuousLinearMap w⟫_ℝ = ⟪w, w⟫_ℝ :=
          (hsymm_sym v w).symm
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hvw, real_inner_self_eq_norm_sq]
        ring
      by_cases hq : ⟪w, SigmaOp.toContinuousLinearMap w⟫_ℝ = 0
      · have hlin := hpos_form (-1)
        rw [hexp (-1), ← h0, hq] at hlin
        have hnorm0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
        exact hSv_ne (norm_eq_zero.mp hnorm0)
      · have hq_pos : 0 < ⟪w, SigmaOp.toContinuousLinearMap w⟫_ℝ :=
          lt_of_le_of_ne (hsymm_nn w) (Ne.symm hq)
        have hquad := hpos_form (-(‖w‖ ^ 2) / ⟪w, SigmaOp.toContinuousLinearMap w⟫_ℝ)
        rw [hexp _, ← h0] at hquad
        have hident : 0 + 2 * (-(‖w‖ ^ 2) / ⟪w, SigmaOp.toContinuousLinearMap w⟫_ℝ) * ‖w‖ ^ 2 +
            (-(‖w‖ ^ 2) / ⟪w, SigmaOp.toContinuousLinearMap w⟫_ℝ) ^ 2 *
              ⟪w, SigmaOp.toContinuousLinearMap w⟫_ℝ =
            -(‖w‖ ^ 4 / ⟪w, SigmaOp.toContinuousLinearMap w⟫_ℝ) := by
          field_simp [hq_pos.ne']
          ring
        rw [hident] at hquad
        have hdiv : ‖w‖ ^ 4 / ⟪w, SigmaOp.toContinuousLinearMap w⟫_ℝ ≤ 0 := by linarith
        have h4_nonpos : ‖w‖ ^ 4 ≤ 0 := by
          rwa [div_le_iff₀ hq_pos, zero_mul] at hdiv
        have h2_nonpos : ‖w‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg (‖w‖ ^ 2)]
        have hnorm0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
        exact hSv_ne (norm_eq_zero.mp hnorm0)
    · exact hpos
  exact h1_alternative_rejection_justified_of_hasSimpleEigenvalues H P_X P_Y hMk hφ hcov hsimple

end AlternativeDivergence

end Papers.arxiv_2604_07153
