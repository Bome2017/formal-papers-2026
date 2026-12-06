module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano Tamborrino, "Random Indexing for
   Image Change Detection: A Distance-Threshold Vocabulary Approach", arXiv:2607.23609 (v1),
   https://arxiv.org/abs/2607.23609v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.SubGaussian

/-! # Probabilistic-Sparsity Random Index Vectors and Degenerate-Vector Analysis

Formalizes the probabilistic-sparsity random index vector distribution, concentration of pairwise
inner products via Hoeffding's inequality, exact probability of all-zero (degenerate) vectors in
a vocabulary of size `M`, the rejection-sampled non-degenerate probabilistic-sparsity law, and
fixed-`nnz` sparse random index vectors.

## Main declarations

- `riCoordPMF`, `riCoordMeasure`: single-coordinate ternary probability distribution taking value
  `0` with probability `1 - p` and `+1` or `-1` each with probability `p / 2`.
- `riProductMeasure`, `riPairMeasure`, `riVocabularyMeasure`: product probability laws for a
  `d`-dimensional random index vector, an independent pair of random index vectors, and an
  independent vocabulary of `M` prototype vectors.
- `inner_integral_eq_zero`, `prob_abs_inner_ge_le`: general Hoeffding concentration bound
  `Pr(|⟪r, r'⟫| ≥ t) ≤ 2 * exp(-t^2 / (2d))` and zero expected inner product `𝔼[⟪r, r'⟫] = 0`.
- `riPair_concentration`: instantiation of pairwise inner-product concentration and zero
  expected inner product on the canonical product probability space `riPairMeasure`.
- `riProductMeasure_real_singleton_zero`: single-vector degeneracy probability
  `Pr(r = 0) = (1 - p)^d`.
- `prob_exists_degenerate_riVector`: exact vocabulary degeneracy probability
  `Pr(∃ m, r_m = 0) = 1 - (1 - (1 - p)^d)^M`.
- `riNonDegenerateMeasure`, `riNonDegenerate_isProbabilityMeasure`,
  `riNonDegenerate_real_singleton_zero`: rejection-sampled non-degenerate probabilistic-sparsity
  measure conditioned on `r ≠ 0`, giving zero probability to the all-zero vector.
- `IsFixedNnzRIVector`, `IsFixedNnzRIVector.norm_sq_eq`, `IsFixedNnzRIVector.ne_zero`: fixed-`nnz`
  ternary random index vectors with deterministic norm `‖r‖^2 = nnz`.

## Source correspondence

- `arXiv:2607.23609v1`, Section 3.2: `IsFixedNnzRIVector`,
  `IsFixedNnzRIVector.norm_sq_eq`, `IsFixedNnzRIVector.ne_zero`.
- `arXiv:2607.23609v1`, Section 3.4, Proposition 1:
  `inner_integral_eq_zero`, `prob_abs_inner_ge_le`, `riPair_concentration`.
- `arXiv:2607.23609v1`, Section 3.4, Proposition 2:
  `riProductMeasure_real_singleton_zero`, `prob_exists_degenerate_riVector`.
- `arXiv:2607.23609v1`, Section 5.7: `riNonDegenerateMeasure`,
  `riNonDegenerate_isProbabilityMeasure`, `riNonDegenerate_real_singleton_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23609

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section CoordinateDistribution

/-- Probability weights `(1 - p, p / 2, p / 2)` on `Fin 3` encoding outcomes `(0, 1, -1)`. -/
noncomputable def riCoordWeights (p : ℝ) : Fin 3 → ℝ≥0∞ :=
  ![ENNReal.ofReal (1 - p), ENNReal.ofReal (p / 2), ENNReal.ofReal (p / 2)]

/-- The three weights `(1 - p, p / 2, p / 2)` sum to `1` for any `p ∈ [0, 1]`. -/
theorem riCoordWeights_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : Fin 3, riCoordWeights p i = 1 := by
  suffices ENNReal.ofReal (1 - p) + (ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2)) = 1 by
    simpa [riCoordWeights, Fin.sum_univ_three, add_assoc]
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h2 : 0 ≤ p / 2 := div_nonneg hp0 (by norm_num)
  rw [← ENNReal.ofReal_add h2 h2, ← ENNReal.ofReal_add h1 (add_nonneg h2 h2)]
  have hsum : 1 - p + (p / 2 + p / 2) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- Single-coordinate ternary `PMF` on `ℝ` for probabilistic sparsity `p ∈ [0, 1]`: takes `0`
with mass `1 - p` and `+1`, `-1` each with mass `p / 2`. -/
noncomputable def riCoordPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF ℝ :=
  (PMF.ofFintype (riCoordWeights p) (riCoordWeights_sum hp0 hp1)).map ![0, 1, -1]

/-- Borel probability measure on `ℝ` induced by `riCoordPMF`. -/
noncomputable def riCoordMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure ℝ :=
  (riCoordPMF p hp0 hp1).toMeasure

lemma riCoordMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    riCoordMeasure p hp0 hp1 = (riCoordPMF p hp0 hp1).toMeasure := by
  rfl

noncomputable instance instIsProbabilityMeasureRiCoordMeasure
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (riCoordMeasure p hp0 hp1) := by
  rw [riCoordMeasure_def]
  infer_instance

private lemma riCoordPMF_apply_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    riCoordPMF p hp0 hp1 0 = ENNReal.ofReal (1 - p) := by
  rw [riCoordPMF, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  simp [PMF.ofFintype_apply, riCoordWeights]

private lemma riCoordPMF_apply_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    riCoordPMF p hp0 hp1 1 = ENNReal.ofReal (p / 2) := by
  rw [riCoordPMF, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  simp [PMF.ofFintype_apply, riCoordWeights]
  norm_num

private lemma riCoordPMF_apply_neg_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    riCoordPMF p hp0 hp1 (-1) = ENNReal.ofReal (p / 2) := by
  rw [riCoordPMF, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  simp [PMF.ofFintype_apply, riCoordWeights]
  norm_num

private lemma riCoordPMF_apply_of_not_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    riCoordPMF p hp0 hp1 x = 0 := by
  rw [riCoordPMF, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  simp [hx0, hx1, hxm1]

/-- Probability of a coordinate equaling `0` under `riCoordMeasure` is `1 - p`. -/
theorem riCoordMeasure_singleton_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    riCoordMeasure p hp0 hp1 {0} = ENNReal.ofReal (1 - p) := by
  rw [riCoordMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
    riCoordPMF_apply_zero]

/-- Real probability of a coordinate equaling `0` under `riCoordMeasure` is `1 - p`. -/
theorem riCoordMeasure_real_singleton_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (riCoordMeasure p hp0 hp1).real {0} = 1 - p := by
  rw [Measure.real, riCoordMeasure_singleton_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Every draw from `riCoordMeasure` lies in `{-1, 0, 1}` almost surely. -/
theorem riCoordMeasure_ae_mem_ternary {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂riCoordMeasure p hp0 hp1, x ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [ae_iff, riCoordMeasure_def, PMF.toMeasure_apply_eq_zero_iff]
  · rw [Set.disjoint_left]
    intro x hx hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    rw [PMF.mem_support_iff] at hx
    exact hx (riCoordPMF_apply_of_not_mem hp0 hp1 hnot.2.1 hnot.2.2 hnot.1)
  · exact (measurableSet_singleton _ |>.insert _ |>.insert _).compl

/-- Every draw from `riCoordMeasure` lies in `[-1, 1]` almost surely. -/
theorem riCoordMeasure_ae_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂riCoordMeasure p hp0 hp1, x ∈ Set.Icc (-1 : ℝ) 1 := by
  filter_upwards [riCoordMeasure_ae_mem_ternary hp0 hp1] with x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> simp

/-- A single coordinate drawn from `riCoordMeasure` has expectation `0`. -/
theorem riCoordMeasure_integral_eq_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x, x ∂riCoordMeasure p hp0 hp1 = 0 := by
  let f₁ : ℝ → ℝ := ({1} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
  let f₂ : ℝ → ℝ := ({-1} : Set ℝ).indicator (fun _ ↦ (-1 : ℝ))
  have h_ae : (fun x : ℝ ↦ x) =ᵐ[riCoordMeasure p hp0 hp1] fun x ↦ f₁ x + f₂ x := by
    filter_upwards [riCoordMeasure_ae_mem_ternary hp0 hp1] with x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [f₁, f₂] <;> norm_num
  have hint₁ : Integrable f₁ (riCoordMeasure p hp0 hp1) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
      (measurableSet_singleton 1)
  have hint₂ : Integrable f₂ (riCoordMeasure p hp0 hp1) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
      (measurableSet_singleton (-1))
  rw [integral_congr_ae h_ae, integral_add hint₁ hint₂,
    integral_indicator_const (1 : ℝ) (measurableSet_singleton 1),
    integral_indicator_const (-1 : ℝ) (measurableSet_singleton (-1)),
    smul_eq_mul, smul_eq_mul, Measure.real, Measure.real, riCoordMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (-1)),
    riCoordPMF_apply_one, riCoordPMF_apply_neg_one,
    ENNReal.toReal_ofReal (div_nonneg hp0 (by norm_num))]
  ring

end CoordinateDistribution

section ProductMeasures

/-- Product probability measure on `Fin d → ℝ` for a single probabilistic-sparsity random index
vector of dimension `d` and non-zero probability `p ∈ [0, 1]`. -/
noncomputable def riProductMeasure (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ riCoordMeasure p hp0 hp1)

lemma riProductMeasure_def (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    riProductMeasure d p hp0 hp1 = Measure.pi (fun _ : Fin d ↦ riCoordMeasure p hp0 hp1) := by
  rfl

noncomputable instance instIsProbabilityMeasureRiProductMeasure
    (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (riProductMeasure d p hp0 hp1) := by
  rw [riProductMeasure_def]
  infer_instance

/-- Joint product probability measure on `(Fin d → ℝ) × (Fin d → ℝ)` for two independently
generated probabilistic-sparsity random index vectors. -/
noncomputable def riPairMeasure (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (riProductMeasure d p hp0 hp1).prod (riProductMeasure d p hp0 hp1)

lemma riPairMeasure_def (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    riPairMeasure d p hp0 hp1 =
      (riProductMeasure d p hp0 hp1).prod (riProductMeasure d p hp0 hp1) := by
  rfl

noncomputable instance instIsProbabilityMeasureRiPairMeasure
    (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (riPairMeasure d p hp0 hp1) := by
  rw [riPairMeasure_def]
  infer_instance

/-- Product probability measure on `Fin M → Fin d → ℝ` for `M` independently generated
probabilistic-sparsity prototype vectors of dimension `d`. -/
noncomputable def riVocabularyMeasure (M d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (Fin M → Fin d → ℝ) :=
  Measure.pi (fun _ : Fin M ↦ riProductMeasure d p hp0 hp1)

lemma riVocabularyMeasure_def (M d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    riVocabularyMeasure M d p hp0 hp1 =
      Measure.pi (fun _ : Fin M ↦ riProductMeasure d p hp0 hp1) := by
  rfl

noncomputable instance instIsProbabilityMeasureRiVocabularyMeasure
    (M d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (riVocabularyMeasure M d p hp0 hp1) := by
  rw [riVocabularyMeasure_def]
  infer_instance

end ProductMeasures

section ConcentrationOfSimilarity

private lemma integral_fin_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (f : Fin d → Ω → ℝ) (hint : ∀ k : Fin d, Integrable (f k) μ) :
    (∫ ω, ∑ k : Fin d, f k ω ∂μ) = ∑ k : Fin d, ∫ ω, f k ω ∂μ := by
  induction d with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc]
    have hsum_int : Integrable (fun ω ↦ ∑ i : Fin n, f i.castSucc ω) μ := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        simp only [Fin.sum_univ_castSucc]
        exact (ihm (fun j ↦ f j.castSucc) (fun j ↦ hint j.castSucc)).add
          (hint (Fin.last m).castSucc)
    rw [integral_add hsum_int (hint (Fin.last n)),
      ih (fun i ↦ f i.castSucc) (fun i ↦ hint i.castSucc)]

/-- **Zero expected inner product**: if `r, r' : Ω → EuclideanSpace ℝ (Fin d)` have integrable,
mean-zero coordinate products `X k ω = r ω k * r' ω k`, then `𝔼[⟪r, r'⟫] = 0`. -/
theorem inner_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (r r' : Ω → EuclideanSpace ℝ (Fin d))
    (hint : ∀ k : Fin d, Integrable (fun ω ↦ r ω k * r' ω k) μ)
    (hmean : ∀ k : Fin d, μ[fun ω ↦ r ω k * r' ω k] = 0) :
    μ[fun ω ↦ inner ℝ (r ω) (r' ω)] = 0 := by
  have h_eq : (fun ω ↦ inner ℝ (r ω) (r' ω)) = fun ω ↦ ∑ k : Fin d, r ω k * r' ω k := by
    ext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [h_eq, integral_fin_sum μ (fun k ω ↦ r ω k * r' ω k) hint]
  simp [hmean]

/-- **Concentration of pairwise similarity (Hoeffding bound)**: if
`r, r' : Ω → EuclideanSpace ℝ (Fin d)` have mutually independent coordinate products
`X k ω = r ω k * r' ω k` that are centered (`𝔼[X k] = 0`) and bounded in `[-1, 1]` almost
surely, then for every `t ≥ 0`, `Pr(|⟪r, r'⟫| ≥ t) ≤ 2 * exp(-t^2 / (2d))`. -/
theorem prob_abs_inner_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (r r' : Ω → EuclideanSpace ℝ (Fin d))
    (hindep : iIndepFun (fun (k : Fin d) (ω : Ω) ↦ r ω k * r' ω k) μ)
    (hmeas : ∀ k : Fin d, AEMeasurable (fun ω ↦ r ω k * r' ω k) μ)
    (hbound : ∀ k : Fin d, ∀ᵐ ω ∂μ, r ω k * r' ω k ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ k : Fin d, μ[fun ω ↦ r ω k * r' ω k] = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |inner ℝ (r ω) (r' ω)|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (d : ℝ))) := by
  let X : Fin d → Ω → ℝ := fun k ω ↦ r ω k * r' ω k
  let c : ℝ≥0 := (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2
  have hc : c = 1 := by
    have hnorm : ‖(1 : ℝ) - (-1 : ℝ)‖₊ = 2 := by
      rw [← NNReal.coe_inj]
      norm_num
    dsimp only [c]
    rw [hnorm]
    norm_num
  have hsubG : ∀ k ∈ (Finset.univ : Finset (Fin d)), HasSubgaussianMGF (X k) 1 μ := by
    intro k _
    rw [← hc]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas k) (hbound k) (hmean k)
  have hpos : μ.real {ω | t ≤ ∑ k : Fin d, X k ω} ≤ Real.exp (-t ^ 2 / (2 * (d : ℝ))) := by
    simpa [X] using HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG ht
  have hindep_neg : iIndepFun (fun (k : Fin d) (ω : Ω) ↦ -X k ω) μ := by
    exact hindep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hsubG_neg : ∀ k ∈ (Finset.univ : Finset (Fin d)), HasSubgaussianMGF (fun ω ↦ -X k ω) 1 μ :=
    fun k hk ↦ (hsubG k hk).neg
  have hneg : μ.real {ω | t ≤ ∑ k : Fin d, -X k ω} ≤ Real.exp (-t ^ 2 / (2 * (d : ℝ))) := by
    simpa using HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_neg hsubG_neg ht
  have hset_sub : {ω | t ≤ |inner ℝ (r ω) (r' ω)|} ⊆
      {ω | t ≤ ∑ k : Fin d, X k ω} ∪ {ω | t ≤ ∑ k : Fin d, -X k ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      star_trivial] at hω
    have hsum : ∑ k : Fin d, r' ω k * r ω k = ∑ k : Fin d, X k ω := by
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum] at hω
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using h2)
  calc
    μ.real {ω | t ≤ |inner ℝ (r ω) (r' ω)|}
      ≤ μ.real ({ω | t ≤ ∑ k : Fin d, X k ω} ∪ {ω | t ≤ ∑ k : Fin d, -X k ω}) :=
        measureReal_mono hset_sub
    _ ≤ μ.real {ω | t ≤ ∑ k : Fin d, X k ω} + μ.real {ω | t ≤ ∑ k : Fin d, -X k ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (d : ℝ))) + Real.exp (-t ^ 2 / (2 * (d : ℝ))) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-t ^ 2 / (2 * (d : ℝ))) := by ring

/-- Concrete instantiation of pairwise inner-product concentration on the canonical product
probability space `riPairMeasure d p hp0 hp1`: for two independent probabilistic-sparsity random
index vectors `r, r' ∈ EuclideanSpace ℝ (Fin d)`, `𝔼[⟪r, r'⟫] = 0` and
`Pr(|⟪r, r'⟫| ≥ t) ≤ 2 * exp(-t^2 / (2d))` for all `t ≥ 0`. -/
theorem riPair_concentration {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let μ := riPairMeasure d p hp0 hp1
    let r : (Fin d → ℝ) × (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun ω ↦ WithLp.toLp 2 ω.1
    let r' : (Fin d → ℝ) × (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun ω ↦ WithLp.toLp 2 ω.2
    μ[fun ω ↦ inner ℝ (r ω) (r' ω)] = 0 ∧
      ∀ {t : ℝ}, 0 ≤ t →
        μ.real {ω | t ≤ |inner ℝ (r ω) (r' ω)|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (d : ℝ))) := by
  intro μ r r'
  have hmeas_fst : ∀ k : Fin d, Measurable (fun ω : (Fin d → ℝ) × (Fin d → ℝ) ↦ ω.1 k) :=
    fun k ↦ (measurable_pi_apply k).comp measurable_fst
  have hmeas_snd : ∀ k : Fin d, Measurable (fun ω : (Fin d → ℝ) × (Fin d → ℝ) ↦ ω.2 k) :=
    fun k ↦ (measurable_pi_apply k).comp measurable_snd
  have hmeas_prod : ∀ k : Fin d, AEMeasurable (fun ω ↦ r ω k * r' ω k) μ :=
    fun k ↦ ((hmeas_fst k).mul (hmeas_snd k)).aemeasurable
  have hmap_fst : ∀ k : Fin d, μ.map (fun ω ↦ ω.1 k) = riCoordMeasure p hp0 hp1 := by
    intro k
    have h1 : μ.map Prod.fst = riProductMeasure d p hp0 hp1 := by
      dsimp only [μ]
      rw [riPairMeasure_def, Measure.map_fst_prod]
      simp
    have h2 : (riProductMeasure d p hp0 hp1).map (Function.eval k) = riCoordMeasure p hp0 hp1 :=
      (measurePreserving_eval (fun _ : Fin d ↦ riCoordMeasure p hp0 hp1) k).map_eq
    change Measure.map (Function.eval k ∘ Prod.fst) μ = riCoordMeasure p hp0 hp1
    rw [← Measure.map_map (measurable_pi_apply k) measurable_fst, h1]
    exact h2
  have hmap_snd : ∀ k : Fin d, μ.map (fun ω ↦ ω.2 k) = riCoordMeasure p hp0 hp1 := by
    intro k
    have h1 : μ.map Prod.snd = riProductMeasure d p hp0 hp1 := by
      dsimp only [μ]
      rw [riPairMeasure_def, Measure.map_snd_prod]
      simp
    have h2 : (riProductMeasure d p hp0 hp1).map (Function.eval k) = riCoordMeasure p hp0 hp1 :=
      (measurePreserving_eval (fun _ : Fin d ↦ riCoordMeasure p hp0 hp1) k).map_eq
    change Measure.map (Function.eval k ∘ Prod.snd) μ = riCoordMeasure p hp0 hp1
    rw [← Measure.map_map (measurable_pi_apply k) measurable_snd, h1]
    exact h2
  have hbound : ∀ k : Fin d, ∀ᵐ ω ∂μ, r ω k * r' ω k ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k
    have hb1 : ∀ᵐ ω ∂μ, ω.1 k ∈ Set.Icc (-1 : ℝ) 1 := by
      have hae := riCoordMeasure_ae_mem_Icc hp0 hp1
      rw [← hmap_fst k] at hae
      exact ae_of_ae_map (hmeas_fst k).aemeasurable hae
    have hb2 : ∀ᵐ ω ∂μ, ω.2 k ∈ Set.Icc (-1 : ℝ) 1 := by
      have hae := riCoordMeasure_ae_mem_Icc hp0 hp1
      rw [← hmap_snd k] at hae
      exact ae_of_ae_map (hmeas_snd k).aemeasurable hae
    filter_upwards [hb1, hb2] with ω h1 h2
    simp only [r, r', Set.mem_Icc] at h1 h2 ⊢
    constructor
    · nlinarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hmean : ∀ k : Fin d, μ[fun ω ↦ r ω k * r' ω k] = 0 := by
    intro k
    have h_eq : (fun ω : (Fin d → ℝ) × (Fin d → ℝ) ↦ r ω k * r' ω k) =
        fun ω ↦ ω.1 k * ω.2 k := rfl
    rw [h_eq]
    have hprod_int : ∫ ω : (Fin d → ℝ) × (Fin d → ℝ), ω.1 k * ω.2 k ∂μ =
        (∫ x : Fin d → ℝ, x k ∂riProductMeasure d p hp0 hp1) *
          (∫ y : Fin d → ℝ, y k ∂riProductMeasure d p hp0 hp1) :=
      integral_prod_mul (fun x : Fin d → ℝ ↦ x k) (fun y : Fin d → ℝ ↦ y k)
    have hcoord_int : ∫ x : Fin d → ℝ, x k ∂riProductMeasure d p hp0 hp1 = 0 := by
      have hmap : (riProductMeasure d p hp0 hp1).map (Function.eval k) = riCoordMeasure p hp0 hp1 :=
        (measurePreserving_eval (fun _ : Fin d ↦ riCoordMeasure p hp0 hp1) k).map_eq
      have h0 := riCoordMeasure_integral_eq_zero hp0 hp1
      rw [← hmap, integral_map (measurable_pi_apply k).aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun z : ℝ ↦ z) _)] at h0
      exact h0
    rw [hprod_int, hcoord_int, zero_mul]
  have hint : ∀ k : Fin d, Integrable (fun ω ↦ r ω k * r' ω k) μ := by
    intro k
    exact Integrable.of_mem_Icc (-1) 1 (hmeas_prod k) (hbound k)
  have hindep : iIndepFun (fun (k : Fin d) (ω : (Fin d → ℝ) × (Fin d → ℝ)) ↦ r ω k * r' ω k) μ := by
    let ψ : (Fin d → ℝ) × (Fin d → ℝ) → Fin d → ℝ × ℝ := fun ω k ↦ (ω.1 k, ω.2 k)
    have hψ_meas : Measurable ψ :=
      Measurable.of_eval fun k ↦ (hmeas_fst k).prodMk (hmeas_snd k)
    let μC := riCoordMeasure p hp0 hp1
    let rectSet : Set (Set (ℝ × ℝ)) :=
      Set.image2 (fun A B : Set ℝ ↦ A ×ˢ B) {A | MeasurableSet A} {B | MeasurableSet B}
    have hψ_map : μ.map ψ = Measure.pi (fun _ : Fin d ↦ μC.prod μC) := by
      refine (Measure.pi_eq_generateFrom
        (C := fun _ : Fin d ↦ rectSet)
        (fun _ ↦ generateFrom_prod)
        (fun _ ↦ isPiSystem_prod)
        (fun _ ↦ ⟨fun _ : ℕ ↦ Set.univ ×ˢ Set.univ,
          fun _ ↦ ⟨Set.univ, Set.mem_ofPred_eq.mpr MeasurableSet.univ,
            Set.univ, Set.mem_ofPred_eq.mpr MeasurableSet.univ, rfl⟩,
          fun _ ↦ measure_lt_top (μC.prod μC) _,
          (Set.iUnion_const (Set.univ ×ˢ Set.univ)).trans Set.univ_prod_univ⟩)
        (fun s hs ↦ ?_)).symm
      choose A hA B hB hAB using hs
      have hpre : ψ ⁻¹' Set.univ.pi s = (Set.univ.pi A) ×ˢ (Set.univ.pi B) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, ψ]
        constructor
        · intro h
          refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
          · have hk := h k
            rw [← hAB k] at hk
            exact hk.1
          · have hk := h k
            rw [← hAB k] at hk
            exact hk.2
        · intro ⟨h1, h2⟩ k
          rw [← hAB k]
          exact ⟨h1 k, h2 k⟩
      dsimp only [μ]
      rw [Measure.map_apply hψ_meas (MeasurableSet.univ_pi fun k ↦ by
          rw [← hAB k]; exact (hA k).prod (hB k)),
        hpre, riPairMeasure_def, Measure.prod_prod, riProductMeasure_def,
        Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← hAB k, Measure.prod_prod]
    have hindep_pi : iIndepFun (fun (k : Fin d) (z : Fin d → ℝ × ℝ) ↦ (z k).1 * (z k).2)
        (Measure.pi (fun _ : Fin d ↦ μC.prod μC)) :=
      iIndepFun_pi fun _ ↦ (measurable_fst.mul measurable_snd).aemeasurable
    rw [← hψ_map] at hindep_pi
    rw [iIndepFun_iff] at hindep_pi ⊢
    intro s f' hf'
    have hf'' : ∀ k : Fin d, ∃ U : Set ℝ, MeasurableSet U ∧
        (k ∈ s → (fun ω : (Fin d → ℝ) × (Fin d → ℝ) ↦ r ω k * r' ω k) ⁻¹' U = f' k) := by
      intro k
      by_cases hk : k ∈ s
      · obtain ⟨U, hU, hpreU⟩ := hf' k hk
        exact ⟨U, hU, fun _ ↦ hpreU⟩
      · exact ⟨Set.univ, MeasurableSet.univ, fun h ↦ absurd h hk⟩
    choose U hU hpreU using hf''
    have hpre_eq : ∀ k ∈ s,
        f' k = ψ ⁻¹' ((fun z : Fin d → ℝ × ℝ ↦ (z k).1 * (z k).2) ⁻¹' U k) := by
      intro k hk
      ext ω
      simp [ψ, ← hpreU k hk, r, r']
    have hinter_eq : (⋂ k ∈ s, f' k) =
        ψ ⁻¹' (⋂ k ∈ s, (fun z : Fin d → ℝ × ℝ ↦ (z k).1 * (z k).2) ⁻¹' U k) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h k hk
        have hk' := h k hk
        rw [hpre_eq k hk] at hk'
        exact hk'
      · intro h k hk
        rw [hpre_eq k hk]
        exact h k hk
    have hmeas_inter : MeasurableSet
        (⋂ k ∈ s, (fun z : Fin d → ℝ × ℝ ↦ (z k).1 * (z k).2) ⁻¹' U k) := by
      refine MeasurableSet.biInter s.countable_toSet fun k _ ↦ ?_
      exact (((measurable_fst.comp (measurable_pi_apply k)).mul
        (measurable_snd.comp (measurable_pi_apply k))) (hU k))
    rw [hinter_eq, ← Measure.map_apply hψ_meas hmeas_inter]
    rw [hindep_pi s (f' := fun k ↦ (fun z : Fin d → ℝ × ℝ ↦ (z k).1 * (z k).2) ⁻¹' U k)]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hm1 : MeasurableSet
          ((fun z : Fin d → ℝ × ℝ ↦ (z k).1 * (z k).2) ⁻¹' U k) :=
        (((measurable_fst.comp (measurable_pi_apply k)).mul
          (measurable_snd.comp (measurable_pi_apply k))) (hU k))
      rw [Measure.map_apply hψ_meas hm1, ← hpre_eq k hk]
    · intro k _
      exact ⟨U k, hU k, rfl⟩
  exact ⟨inner_integral_eq_zero r r' hint hmean, fun ht ↦
    prob_abs_inner_ge_le r r' hindep hmeas_prod hbound hmean ht⟩

end ConcentrationOfSimilarity

section DegenerateVectors

/-- **Single-vector degeneracy probability**: under the probabilistic-sparsity distribution with
non-zero probability `p ∈ [0, 1]` and dimension `d`, the probability that a random index vector is
entirely zero is `(1 - p) ^ d`. -/
theorem riProductMeasure_real_singleton_zero (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (riProductMeasure d p hp0 hp1).real ({0} : Set (Fin d → ℝ)) = (1 - p) ^ d := by
  rw [Measure.real, riProductMeasure_def, Measure.pi_singleton]
  simp only [Pi.zero_apply, riCoordMeasure_singleton_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- **Vocabulary degeneracy probability**: for `M` independently generated probabilistic-sparsity
prototype vectors of dimension `d`, the probability that at least one prototype vector is all-zero
is `1 - (1 - (1 - p) ^ d) ^ M`. -/
theorem prob_exists_degenerate_riVector (M d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (riVocabularyMeasure M d p hp0 hp1).real {v : Fin M → Fin d → ℝ | ∃ m : Fin M, v m = 0} =
      1 - (1 - (1 - p) ^ d) ^ M := by
  let μV := riVocabularyMeasure M d p hp0 hp1
  let μR := riProductMeasure d p hp0 hp1
  let E : Set (Fin M → Fin d → ℝ) := {v | ∃ m : Fin M, v m = 0}
  have hcompl : Eᶜ = Set.univ.pi (fun _ : Fin M ↦ ({0} : Set (Fin d → ℝ))ᶜ) := by
    ext v
    simp [E, Set.mem_pi]
  have hE_meas : MeasurableSet E := by
    have : E = ⋃ m : Fin M, Function.eval m ⁻¹' ({0} : Set (Fin d → ℝ)) := by
      ext v
      simp [E]
    rw [this]
    exact MeasurableSet.iUnion fun m ↦ (measurable_pi_apply m) (measurableSet_singleton 0)
  have hEc_meas : MeasurableSet (Eᶜ) := hE_meas.compl
  have hμR_zero : μR {0} = ENNReal.ofReal ((1 - p) ^ d) := by
    dsimp only [μR]
    rw [riProductMeasure_def, Measure.pi_singleton]
    simp only [Pi.zero_apply, riCoordMeasure_singleton_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
  have hμR_compl : μR ({0}ᶜ) = ENNReal.ofReal (1 - (1 - p) ^ d) := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0), hμR_zero]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr hp1) d)]
  have hEc_val : μV (Eᶜ) = ENNReal.ofReal ((1 - (1 - p) ^ d) ^ M) := by
    dsimp only [μV, μR] at hμR_compl ⊢
    rw [hcompl, riVocabularyMeasure_def, Measure.pi_pi]
    simp only [hμR_compl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnonneg : 0 ≤ 1 - (1 - p) ^ d :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0))
    rw [ENNReal.ofReal_pow hnonneg]
  have hE_val : μV E = 1 - ENNReal.ofReal ((1 - (1 - p) ^ d) ^ M) := by
    rw [← compl_compl E, prob_compl_eq_one_sub hEc_meas, hEc_val]
  rw [Measure.real, hE_val, ← ENNReal.ofReal_one]
  have hpow_nonneg : 0 ≤ (1 - (1 - p) ^ d) ^ M :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0))) M
  rw [← ENNReal.ofReal_sub 1 hpow_nonneg, ENNReal.toReal_ofReal (sub_nonneg.mpr ?_)]
  exact pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)))
    (sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp1) d))

/-- **Rejection-sampled non-degenerate probabilistic-sparsity law**: conditioning
`riProductMeasure d p hp0 hp1` on `{r | r ≠ 0}` eliminates the all-zero failure mode while
preserving the probabilistic-sparsity distribution on all nonzero vectors. -/
noncomputable def riNonDegenerateMeasure (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (Fin d → ℝ) :=
  (riProductMeasure d p hp0 hp1)[|{r : Fin d → ℝ | r ≠ 0}]

lemma riNonDegenerateMeasure_def (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    riNonDegenerateMeasure d p hp0 hp1 =
      (riProductMeasure d p hp0 hp1)[|{r : Fin d → ℝ | r ≠ 0}] := by
  rfl

/-- For `0 < p` and `1 ≤ d`, the event `{r | r ≠ 0}` has positive probability `1 - (1 - p)^d > 0`,
so `riNonDegenerateMeasure d p hp0 hp1` is a well-defined probability measure. -/
theorem riNonDegenerate_isProbabilityMeasure {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (riNonDegenerateMeasure d p hp0.le hp1) := by
  rw [riNonDegenerateMeasure_def]
  refine cond_isProbabilityMeasure ?_
  have hcompl : ({r : Fin d → ℝ | r ≠ 0} : Set (Fin d → ℝ)) = ({0} : Set (Fin d → ℝ))ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton 0)]
  have hzero : riProductMeasure d p hp0.le hp1 {0} = ENNReal.ofReal ((1 - p) ^ d) := by
    rw [riProductMeasure_def, Measure.pi_singleton]
    simp only [Pi.zero_apply, riCoordMeasure_singleton_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
  rw [hzero]
  intro h1
  have hlt : (1 - p) ^ d < 1 := pow_lt_one₀ (sub_nonneg.mpr hp1) (by linarith) (by omega)
  have h1' : ENNReal.ofReal 1 - ENNReal.ofReal ((1 - p) ^ d) = 0 := by simpa using h1
  rw [tsub_eq_zero_iff_le, ENNReal.ofReal_le_ofReal_iff (pow_nonneg (sub_nonneg.mpr hp1) d)] at h1'
  linarith

/-- Under the rejection-sampled probabilistic-sparsity law, the all-zero vector has probability
`0`. -/
theorem riNonDegenerate_real_singleton_zero (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (riNonDegenerateMeasure d p hp0 hp1).real ({0} : Set (Fin d → ℝ)) = 0 := by
  rw [Measure.real, riNonDegenerateMeasure_def, cond_apply' (measurableSet_singleton 0)]
  have hinter : ({r : Fin d → ℝ | r ≠ 0} ∩ {0}) = ∅ := by
    ext r
    simp
  simp [hinter]

/-- Predicate characterizing a fixed-`nnz` ternary random index vector: every coordinate lies in
`{-1, 0, 1}` and the support has cardinality `nnz`. -/
def IsFixedNnzRIVector (d nnz : ℕ) (r : Fin d → ℝ) : Prop :=
  (∀ k : Fin d, r k ∈ ({-1, 0, 1} : Set ℝ)) ∧
    (Finset.univ.filter (fun k : Fin d ↦ r k ≠ 0)).card = nnz

lemma isFixedNnzRIVector_iff (d nnz : ℕ) (r : Fin d → ℝ) :
    IsFixedNnzRIVector d nnz r ↔
      (∀ k : Fin d, r k ∈ ({-1, 0, 1} : Set ℝ)) ∧
        (Finset.univ.filter (fun k : Fin d ↦ r k ≠ 0)).card = nnz :=
  Iff.rfl

/-- Every fixed-`nnz` ternary random index vector has squared Euclidean norm equal to `nnz`. -/
theorem IsFixedNnzRIVector.norm_sq_eq {d nnz : ℕ} {r : Fin d → ℝ}
    (hr : IsFixedNnzRIVector d nnz r) :
    ‖WithLp.toLp 2 r‖ ^ 2 = (nnz : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ k : Fin d, ‖r k‖ ^ 2 = if r k ≠ 0 then (1 : ℝ) else 0 := by
    intro k
    rcases hr.1 k with h | h | h
    · simp [h]
    · simp [h]
    · rw [Set.mem_singleton_iff] at h
      simp [h]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  simp [hr.2]

/-- Any fixed-`nnz` random index vector with `1 ≤ nnz` is deterministically non-zero. -/
theorem IsFixedNnzRIVector.ne_zero {d nnz : ℕ} {r : Fin d → ℝ}
    (hr : IsFixedNnzRIVector d nnz r) (hnnz : 1 ≤ nnz) :
    r ≠ 0 := by
  intro h0
  have hsq := hr.norm_sq_eq
  rw [h0] at hsq
  simp at hsq
  have hnnz0 : nnz = 0 := Nat.cast_eq_zero.mp hsq.symm
  omega

end DegenerateVectors

end Papers.arxiv_2607_23609
