module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus M. Noack, Maher B. Alghalayini, Mark
   D. Risser, "A General Kernel Framework for Non-CND Distance Measures Using |D|-Dimensional
   Sparse Landmark Embeddings", arXiv:2609.19083 (v2), https://arxiv.org/abs/2609.19083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19083.Defs
import all Papers.arxiv_2609_19083.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Matrix.Mul

/-!
# Sparsity and Scaling Properties of Sparse Landmark Embeddings

Formalization of the sparsity, non-stationary sparsity, asymptotic scaling, and sparse matrix
computation results for Sparse Landmark Embeddings (`arXiv:2609.19083v2`):

1. **Pointwise and expected sparsity (Appendix A.3, Theorem 2)**: coordinate-support inclusion and
   exact active-count formulas for general compactly supported bump embeddings (`bumpEmbedding`)
   and SLE embeddings (`sleEmbedding`), together with probability-measure expectations.
2. **Non-stationary sparsity (Appendix B.1, Remark 3)**: active support and expected `ℓ₀` sparsity
   for `sleNsEmbedding` with spatially varying radii `r(x_i)`.
3. **Sparsity scaling with landmark count (Appendix A.6, Theorem 5)**: normalized expected active
   proportion `𝔼[‖φ(x)‖₀ / m]` and asymptotic vanishing under shrinking uniform ball bounds.
4. **Pairwise and matrix scaling (Appendix A.10, Theorem 9)**: restriction of `‖u - v‖²` to
   `jointSupport u v` and `overlapSupport u v`, total nonzero entry count `nnz` of
   `embeddingMatrix φ Z`, active-support restriction of `embeddingMatrix φ Z *ᵥ w`, and the
   `2 * N^2 * avgSparsity` pairwise joint-support bound.

## Main declarations

* `Papers.arxiv_2609_19083.activeSupport_bumpEmbedding_subset`,
  `Papers.arxiv_2609_19083.l0Norm_bumpEmbedding_le`: pointwise sparsity upper bounds for general
  bump embeddings supported on `[0, r_i)`.
* `Papers.arxiv_2609_19083.activeSupport_sleEmbedding_eq`,
  `Papers.arxiv_2609_19083.l0Norm_sleEmbedding_eq`: exact active support and `ℓ₀` count for SLE
  embeddings.
* `Papers.arxiv_2609_19083.integral_l0Norm_bumpEmbedding_le`,
  `Papers.arxiv_2609_19083.integral_l0Norm_sleEmbedding_eq`,
  `Papers.arxiv_2609_19083.integral_l0Norm_sleEmbedding_const_radius`: expected sparsity over a
  probability measure `μ`.
* `Papers.arxiv_2609_19083.l0Norm_sleNsEmbedding_eq`,
  `Papers.arxiv_2609_19083.integral_l0Norm_sleNsEmbedding_eq`: non-stationary sparsity.
* `Papers.arxiv_2609_19083.integral_l0Norm_div_eq`,
  `Papers.arxiv_2609_19083.integral_l0Norm_div_le_of_prob_le`,
  `Papers.arxiv_2609_19083.tendsto_integral_l0Norm_div_zero`: sparsity scaling and vanishing
  active proportion as `m → ∞`.
* `Papers.arxiv_2609_19083.norm_sub_sq_eq_sum_jointSupport`,
  `Papers.arxiv_2609_19083.jointL0Norm_add_overlapL0Norm`,
  `Papers.arxiv_2609_19083.jointL0Norm_le_add`,
  `Papers.arxiv_2609_19083.norm_sub_sq_eq_sum_overlapSupport`,
  `Papers.arxiv_2609_19083.nnz_embeddingMatrix_eq`,
  `Papers.arxiv_2609_19083.mulVec_embeddingMatrix_eq_sum_activeSupport`,
  `Papers.arxiv_2609_19083.sum_jointL0Norm_le_two_mul_sq_mul_avgSparsity`: sparse pairwise
  squared-norm, matrix-vector product, and dataset complexity bounds.

## Source correspondence

`sle_paper_revised.tex` (`arXiv:2609.19083v2`):
* Appendix A.3, Theorem 2 (`thm:sparsity`, lines 715–735).
* Appendix B.1, Remark 3 (lines 1052–1062).
* Appendix A.6, Theorem 5 (`thm:sparsity_scaling`, lines 815–849).
* Appendix A.10, Theorem 9 (`thm:scaling`, lines 936–963).
-/

public section

namespace Papers.arxiv_2609_19083

open MeasureTheory Filter
open scoped Matrix

private theorem jointSupport_def {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    jointSupport u v = activeSupport u ∪ activeSupport v :=
  rfl

private theorem overlapSupport_def {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    overlapSupport u v = activeSupport u ∩ activeSupport v :=
  rfl

/-! ### Helper Lemmas for Finite-Filter Cardinalities and Expectations -/

private theorem card_filter_cast_eq_sum_indicator {X : Type*} {m : ℕ}
    (P : X → Fin m → Prop) (x : X) :
    (((@Finset.filter (Fin m) (fun i ↦ P x i) (fun i ↦ Classical.propDecidable (P x i))
        Finset.univ).card : ℕ) : ℝ) =
      ∑ i : Fin m, ({x | P x i}.indicator (fun _ ↦ (1 : ℝ)) x) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.indicator_apply]
  split_ifs <;> simp_all

private theorem integrable_sum_indicator {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (P : X → Fin m → Prop)
    (hP : ∀ i, MeasurableSet {x | P x i}) :
    Integrable (fun x ↦ ∑ i : Fin m, ({x | P x i}.indicator (fun _ ↦ (1 : ℝ)) x)) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (hP i)

private theorem integral_card_filter_eq_sum_real {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (P : X → Fin m → Prop)
    (hP : ∀ i, MeasurableSet {x | P x i}) :
    ∫ x, (((@Finset.filter (Fin m) (fun i ↦ P x i) (fun i ↦ Classical.propDecidable (P x i))
        Finset.univ).card : ℕ) : ℝ) ∂μ =
      ∑ i : Fin m, μ.real {x | P x i} := by
  simp_rw [card_filter_cast_eq_sum_indicator]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hP i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const (1 : ℝ) (hP i), smul_eq_mul, mul_one]

/-! ### Pointwise and Expected Sparsity -/

/-- Upper bound `l0Norm v ≤ m` by the ambient embedding dimension `m`. -/
theorem l0Norm_le_dim {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    l0Norm v ≤ m := by
  rw [l0Norm_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- For any bump functions `b i` vanishing on `[r i, ∞)` and nonnegative distances `d x (x_i)`,
the active support of `bumpEmbedding d landmarks b x` is contained in
`{i | d x (landmarks i) < r i}`. -/
theorem activeSupport_bumpEmbedding_subset {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (b : Fin m → ℝ → ℝ) (r : Fin m → ℝ) (x : X)
    (hb : ∀ i t, 0 ≤ t → r i ≤ t → b i t = 0) (hd : ∀ i, 0 ≤ d x (landmarks i)) :
    activeSupport (bumpEmbedding d landmarks b x) ⊆
      @Finset.filter (Fin m) (fun i ↦ d x (landmarks i) < r i)
        (fun i ↦ Classical.propDecidable (d x (landmarks i) < r i)) Finset.univ := by
  intro i hi
  rw [mem_activeSupport, bumpEmbedding_apply] at hi
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ i, ?_⟩
  by_contra hnot
  exact hi (hb i (d x (landmarks i)) (hd i) (not_lt.mp hnot))

/-- Pointwise `ℓ₀` sparsity upper bound for general compactly supported bump embeddings. -/
theorem l0Norm_bumpEmbedding_le {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (b : Fin m → ℝ → ℝ) (r : Fin m → ℝ) (x : X)
    (hb : ∀ i t, 0 ≤ t → r i ≤ t → b i t = 0) (hd : ∀ i, 0 ≤ d x (landmarks i)) :
    l0Norm (bumpEmbedding d landmarks b x) ≤
      (@Finset.filter (Fin m) (fun i ↦ d x (landmarks i) < r i)
        (fun i ↦ Classical.propDecidable (d x (landmarks i) < r i)) Finset.univ).card := by
  rw [l0Norm_def]
  exact Finset.card_le_card (activeSupport_bumpEmbedding_subset d landmarks b r x hb hd)

/-- Exact characterization of the active support of `sleEmbedding` under nonzero amplitudes and
nonnegative distances. -/
theorem activeSupport_sleEmbedding_eq {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (x : X)
    (ha : ∀ i, a i ≠ 0) (hd : ∀ i, 0 ≤ d x (landmarks i)) :
    activeSupport (sleEmbedding d landmarks a r β x) =
      @Finset.filter (Fin m) (fun i ↦ d x (landmarks i) < r i)
        (fun i ↦ Classical.propDecidable (d x (landmarks i) < r i)) Finset.univ := by
  ext i
  rw [mem_activeSupport, sleEmbedding_apply, sleBump_ne_zero_iff_of_nonneg _ (ha i) (hd i),
    Finset.mem_filter, and_iff_right (Finset.mem_univ i)]

/-- Exact pointwise `ℓ₀` sparsity count of `sleEmbedding`. -/
theorem l0Norm_sleEmbedding_eq {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (x : X)
    (ha : ∀ i, a i ≠ 0) (hd : ∀ i, 0 ≤ d x (landmarks i)) :
    l0Norm (sleEmbedding d landmarks a r β x) =
      (@Finset.filter (Fin m) (fun i ↦ d x (landmarks i) < r i)
        (fun i ↦ Classical.propDecidable (d x (landmarks i) < r i)) Finset.univ).card := by
  rw [l0Norm_def, activeSupport_sleEmbedding_eq d landmarks a r β x ha hd]

/-- Integrability of `x ↦ (l0Norm (bumpEmbedding d landmarks b x) : ℝ)` whenever each active set
`{x | b i (d x (landmarks i)) ≠ 0}` is measurable. -/
theorem integrable_l0Norm_bumpEmbedding {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (d : X → X → ℝ) (landmarks : Fin m → X)
    (b : Fin m → ℝ → ℝ) (hm : ∀ i, MeasurableSet {x | b i (d x (landmarks i)) ≠ 0}) :
    Integrable (fun x ↦ (l0Norm (bumpEmbedding d landmarks b x) : ℝ)) μ := by
  have heq : (fun x ↦ (l0Norm (bumpEmbedding d landmarks b x) : ℝ)) =
      fun x ↦ ∑ i : Fin m, ({x | b i (d x (landmarks i)) ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) x) := by
    ext x
    have hs : activeSupport (bumpEmbedding d landmarks b x) =
        @Finset.filter (Fin m) (fun i ↦ b i (d x (landmarks i)) ≠ 0)
          (fun i ↦ Classical.propDecidable (b i (d x (landmarks i)) ≠ 0)) Finset.univ := by
      ext i
      rw [mem_activeSupport, bumpEmbedding_apply, @Finset.mem_filter,
        and_iff_right (Finset.mem_univ i)]
    rw [l0Norm_def, hs, card_filter_cast_eq_sum_indicator (fun x i ↦ b i (d x (landmarks i)) ≠ 0) x]
  rw [heq]
  exact integrable_sum_indicator μ (fun x i ↦ b i (d x (landmarks i)) ≠ 0) hm

/-- Integrability of `x ↦ (l0Norm (sleEmbedding d landmarks a r β x) : ℝ)` when each open ball
event `{x | d x (landmarks i) < r i}` is measurable. -/
theorem integrable_l0Norm_sleEmbedding {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : Fin m → ℝ) (ha : ∀ i, a i ≠ 0) (hd : ∀ x i, 0 ≤ d x (landmarks i))
    (hm : ∀ i, MeasurableSet {x | d x (landmarks i) < r i}) :
    Integrable (fun x ↦ (l0Norm (sleEmbedding d landmarks a r β x) : ℝ)) μ := by
  have heq : (fun x ↦ (l0Norm (sleEmbedding d landmarks a r β x) : ℝ)) =
      fun x ↦ ∑ i : Fin m, ({x | d x (landmarks i) < r i}.indicator (fun _ ↦ (1 : ℝ)) x) := by
    ext x
    rw [l0Norm_sleEmbedding_eq d landmarks a r β x ha (hd x),
      card_filter_cast_eq_sum_indicator (fun x i ↦ d x (landmarks i) < r i) x]
  rw [heq]
  exact integrable_sum_indicator μ (fun x i ↦ d x (landmarks i) < r i) hm

/-- Expected sparsity upper bound for general compactly supported bump embeddings over a
probability measure `μ`. -/
theorem integral_l0Norm_bumpEmbedding_le {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → X → ℝ) (landmarks : Fin m → X)
    (b : Fin m → ℝ → ℝ) (r : Fin m → ℝ)
    (hb : ∀ i t, 0 ≤ t → r i ≤ t → b i t = 0) (hd : ∀ x i, 0 ≤ d x (landmarks i))
    (hm : ∀ i, MeasurableSet {x | d x (landmarks i) < r i})
    (hint : Integrable (fun x ↦ (l0Norm (bumpEmbedding d landmarks b x) : ℝ)) μ) :
    ∫ x, (l0Norm (bumpEmbedding d landmarks b x) : ℝ) ∂μ ≤
      ∑ i : Fin m, μ.real {x | d x (landmarks i) < r i} := by
  have hle : (fun x ↦ (l0Norm (bumpEmbedding d landmarks b x) : ℝ)) ≤
      fun x ↦ (((@Finset.filter (Fin m) (fun i ↦ d x (landmarks i) < r i)
        (fun i ↦ Classical.propDecidable (d x (landmarks i) < r i)) Finset.univ).card : ℕ) :
        ℝ) := by
    intro x
    exact Nat.cast_le.mpr (l0Norm_bumpEmbedding_le d landmarks b r x hb (hd x))
  have hint_rhs : Integrable
      (fun x ↦ (((@Finset.filter (Fin m) (fun i ↦ d x (landmarks i) < r i)
        (fun i ↦ Classical.propDecidable (d x (landmarks i) < r i)) Finset.univ).card : ℕ) :
        ℝ)) μ := by
    simp_rw [card_filter_cast_eq_sum_indicator (fun x i ↦ d x (landmarks i) < r i)]
    exact integrable_sum_indicator μ (fun x i ↦ d x (landmarks i) < r i) hm
  calc ∫ x, (l0Norm (bumpEmbedding d landmarks b x) : ℝ) ∂μ
      ≤ ∫ x, (((@Finset.filter (Fin m) (fun i ↦ d x (landmarks i) < r i)
          (fun i ↦ Classical.propDecidable (d x (landmarks i) < r i)) Finset.univ).card : ℕ) :
          ℝ) ∂μ :=
        integral_mono hint hint_rhs hle
    _ = ∑ i : Fin m, μ.real {x | d x (landmarks i) < r i} :=
        integral_card_filter_eq_sum_real μ (fun x i ↦ d x (landmarks i) < r i) hm

/-- Expected sparsity upper bound for measurable bump functions `b i` and measurable landmark
distances `x ↦ d x (landmarks i)`. -/
theorem integral_l0Norm_bumpEmbedding_le_of_measurable {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → X → ℝ) (landmarks : Fin m → X)
    (b : Fin m → ℝ → ℝ) (r : Fin m → ℝ)
    (hb : ∀ i t, 0 ≤ t → r i ≤ t → b i t = 0) (hd : ∀ x i, 0 ≤ d x (landmarks i))
    (hb_meas : ∀ i, Measurable (b i))
    (hd_meas : ∀ i, Measurable (fun x ↦ d x (landmarks i))) :
    ∫ x, (l0Norm (bumpEmbedding d landmarks b x) : ℝ) ∂μ ≤
      ∑ i : Fin m, μ.real {x | d x (landmarks i) < r i} := by
  have hm : ∀ i, MeasurableSet {x | d x (landmarks i) < r i} := fun i ↦
    measurableSet_lt (hd_meas i) measurable_const
  have hmb : ∀ i, MeasurableSet {x | b i (d x (landmarks i)) ≠ 0} := fun i ↦
    ((hb_meas i).comp (hd_meas i)) (measurableSet_singleton 0).compl
  exact integral_l0Norm_bumpEmbedding_le μ d landmarks b r hb hd hm
    (integrable_l0Norm_bumpEmbedding μ d landmarks b hmb)

/-- Expected `ℓ₀` sparsity of `sleEmbedding` under a probability measure `μ`:
`𝔼_{x ~ μ}[‖φ(x)‖₀] = ∑ i, μ.real {x | d x (landmarks i) < r i}`. -/
theorem integral_l0Norm_sleEmbedding_eq {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : Fin m → ℝ) (ha : ∀ i, a i ≠ 0) (hd : ∀ x i, 0 ≤ d x (landmarks i))
    (hm : ∀ i, MeasurableSet {x | d x (landmarks i) < r i}) :
    ∫ x, (l0Norm (sleEmbedding d landmarks a r β x) : ℝ) ∂μ =
      ∑ i : Fin m, μ.real {x | d x (landmarks i) < r i} := by
  have heq : (fun x ↦ (l0Norm (sleEmbedding d landmarks a r β x) : ℝ)) =
      fun x ↦ (((@Finset.filter (Fin m) (fun i ↦ d x (landmarks i) < r i)
        (fun i ↦ Classical.propDecidable (d x (landmarks i) < r i)) Finset.univ).card : ℕ) :
        ℝ) := by
    ext x
    rw [l0Norm_sleEmbedding_eq d landmarks a r β x ha (hd x)]
  rw [heq]
  exact integral_card_filter_eq_sum_real μ (fun x i ↦ d x (landmarks i) < r i) hm

/-- Constant-radius specialization of expected sparsity: when all radii equal `r₀` and each
landmark ball has `μ`-probability `p_r`, `𝔼_{x ~ μ}[‖φ(x)‖₀] = m * p_r`. -/
theorem integral_l0Norm_sleEmbedding_const_radius {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → X → ℝ) (landmarks : Fin m → X)
    (a β : Fin m → ℝ) (r₀ p_r : ℝ) (ha : ∀ i, a i ≠ 0) (hd : ∀ x i, 0 ≤ d x (landmarks i))
    (hm : ∀ i, MeasurableSet {x | d x (landmarks i) < r₀})
    (hp : ∀ i, μ.real {x | d x (landmarks i) < r₀} = p_r) :
    ∫ x, (l0Norm (sleEmbedding d landmarks a (fun _ ↦ r₀) β x) : ℝ) ∂μ =
      (m : ℝ) * p_r := by
  rw [integral_l0Norm_sleEmbedding_eq μ d landmarks a (fun _ ↦ r₀) β ha hd hm]
  simp_rw [hp]
  simp

/-! ### Sparsity Under Non-Stationarity -/

/-- Exact active coordinate support of the non-stationary embedding `sleNsEmbedding`. -/
theorem activeSupport_sleNsEmbedding_eq {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : X → ℝ) (x : X)
    (ha : ∀ i, a (landmarks i) ≠ 0) (hd : ∀ i, 0 ≤ d x (landmarks i)) :
    activeSupport (sleNsEmbedding d landmarks a r β x) =
      @Finset.filter (Fin m) (fun i ↦ d x (landmarks i) < r (landmarks i))
        (fun i ↦ Classical.propDecidable (d x (landmarks i) < r (landmarks i))) Finset.univ := by
  rw [sleNsEmbedding_def]
  exact activeSupport_sleEmbedding_eq d landmarks
    (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i)) (fun i ↦ β (landmarks i)) x ha hd

/-- Exact pointwise `ℓ₀` sparsity count of `sleNsEmbedding`. -/
theorem l0Norm_sleNsEmbedding_eq {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : X → ℝ) (x : X)
    (ha : ∀ i, a (landmarks i) ≠ 0) (hd : ∀ i, 0 ≤ d x (landmarks i)) :
    l0Norm (sleNsEmbedding d landmarks a r β x) =
      (@Finset.filter (Fin m) (fun i ↦ d x (landmarks i) < r (landmarks i))
        (fun i ↦ Classical.propDecidable (d x (landmarks i) < r (landmarks i)))
        Finset.univ).card := by
  rw [l0Norm_def, activeSupport_sleNsEmbedding_eq d landmarks a r β x ha hd]

/-- Expected `ℓ₀` sparsity of `sleNsEmbedding` under a probability measure `μ`. -/
theorem integral_l0Norm_sleNsEmbedding_eq {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : X → ℝ) (ha : ∀ i, a (landmarks i) ≠ 0) (hd : ∀ x i, 0 ≤ d x (landmarks i))
    (hm : ∀ i, MeasurableSet {x | d x (landmarks i) < r (landmarks i)}) :
    ∫ x, (l0Norm (sleNsEmbedding d landmarks a r β x) : ℝ) ∂μ =
      ∑ i : Fin m, μ.real {x | d x (landmarks i) < r (landmarks i)} := by
  simp_rw [sleNsEmbedding_def]
  exact integral_l0Norm_sleEmbedding_eq μ d landmarks
    (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i)) (fun i ↦ β (landmarks i)) ha hd hm

/-! ### Sparsity Scaling with Number of Landmarks -/

/-- Expected proportion of active coordinates `𝔼[‖φ(x)‖₀ / m] = p_m` under uniform landmark ball
probability `p_m` and `m ≠ 0`. -/
theorem integral_l0Norm_div_eq {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → X → ℝ) (landmarks : Fin m → X)
    (a β : Fin m → ℝ) (r₀ p_m : ℝ) (hm_ne : m ≠ 0)
    (ha : ∀ i, a i ≠ 0) (hd : ∀ x i, 0 ≤ d x (landmarks i))
    (hm : ∀ i, MeasurableSet {x | d x (landmarks i) < r₀})
    (hp : ∀ i, μ.real {x | d x (landmarks i) < r₀} = p_m) :
    ∫ x, (l0Norm (sleEmbedding d landmarks a (fun _ ↦ r₀) β x) : ℝ) / (m : ℝ) ∂μ = p_m := by
  rw [integral_div,
    integral_l0Norm_sleEmbedding_const_radius μ d landmarks a β r₀ p_m ha hd hm hp]
  exact mul_div_cancel_left₀ p_m (Nat.cast_ne_zero.mpr hm_ne)

/-- Upper bound `𝔼[‖φ(x)‖₀ / m] ≤ p_m` under uniform ball-probability upper bound `p_m` and
`0 < m`. -/
theorem integral_l0Norm_div_le_of_prob_le {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → X → ℝ) (landmarks : Fin m → X)
    (a β : Fin m → ℝ) (r₀ p_m : ℝ) (hm_pos : 0 < m)
    (ha : ∀ i, a i ≠ 0) (hd : ∀ x i, 0 ≤ d x (landmarks i))
    (hm : ∀ i, MeasurableSet {x | d x (landmarks i) < r₀})
    (hp : ∀ i, μ.real {x | d x (landmarks i) < r₀} ≤ p_m) :
    ∫ x, (l0Norm (sleEmbedding d landmarks a (fun _ ↦ r₀) β x) : ℝ) / (m : ℝ) ∂μ ≤ p_m := by
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  rw [integral_div, integral_l0Norm_sleEmbedding_eq μ d landmarks a (fun _ ↦ r₀) β ha hd hm,
    div_le_iff₀ hm_cast_pos]
  calc ∑ i : Fin m, μ.real {x | d x (landmarks i) < r₀}
      ≤ ∑ _ : Fin m, p_m := Finset.sum_le_sum fun i _ ↦ hp i
    _ = (m : ℝ) * p_m := by simp
    _ = p_m * (m : ℝ) := mul_comm _ _

/-- Asymptotic sparsity scaling: if uniform ball-probability bounds `p m` tend to `0` as the
number of landmarks `m + 1 → ∞`, the expected active coordinate proportion tends to `0`. -/
theorem tendsto_integral_l0Norm_div_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → X → ℝ)
    (landmarks : (m : ℕ) → Fin (m + 1) → X) (a : (m : ℕ) → Fin (m + 1) → ℝ)
    (r₀ : ℝ) (β : (m : ℕ) → Fin (m + 1) → ℝ) (p : ℕ → ℝ)
    (ha : ∀ m i, a m i ≠ 0) (hd : ∀ x m i, 0 ≤ d x (landmarks m i))
    (hm : ∀ m i, MeasurableSet {x | d x (landmarks m i) < r₀})
    (hp_le : ∀ m i, μ.real {x | d x (landmarks m i) < r₀} ≤ p m)
    (hp_lim : Tendsto p atTop (nhds 0)) :
    Tendsto
      (fun m : ℕ ↦
        ∫ x, (l0Norm (sleEmbedding d (landmarks m) (a m) (fun _ ↦ r₀) (β m) x) : ℝ) /
          ((m + 1 : ℕ) : ℝ) ∂μ)
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp_lim ?_ ?_
  · intro m
    exact integral_nonneg fun x ↦ by positivity
  · intro m
    exact integral_l0Norm_div_le_of_prob_le μ d (landmarks m) (a m) (β m) r₀ (p m)
      (Nat.succ_pos m) (ha m) (fun x ↦ hd x m) (hm m) (hp_le m)

/-! ### Pairwise Norm Restriction and Sparse Matrix Scaling -/

/-- Squared Euclidean norm `‖u‖²` restricted to the active coordinate support `activeSupport u`. -/
theorem norm_sq_eq_sum_activeSupport {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    ‖u‖ ^ 2 = ∑ i ∈ activeSupport u, u i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_subset (Finset.subset_univ (activeSupport u)) fun i _ hi ↦ ?_).symm
  rw [mem_activeSupport, not_not] at hi
  simp [hi]

/-- Pairwise squared Euclidean distance `‖u - v‖²` reduces to a sum over `jointSupport u v`. -/
theorem norm_sub_sq_eq_sum_jointSupport {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    ‖u - v‖ ^ 2 = ∑ i ∈ jointSupport u v, (u i - v i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcongr : ∑ i : Fin m, (u - v) i ^ 2 = ∑ i : Fin m, (u i - v i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hcongr]
  refine (Finset.sum_subset (Finset.subset_univ (jointSupport u v)) fun i _ hi ↦ ?_).symm
  rw [jointSupport_def, Finset.mem_union, not_or, mem_activeSupport, mem_activeSupport,
    not_not, not_not] at hi
  simp [hi.1, hi.2]

/-- Direct evaluation of `sleRbfKernel` using only `jointSupport` coordinates. -/
theorem sleRbfKernel_eq_exp_sum_jointSupport {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (σ ℓ : ℝ) (x x' : X) :
    sleRbfKernel d landmarks a r β σ ℓ x x' =
      σ ^ 2 * Real.exp
        (-(∑ i ∈ jointSupport (sleEmbedding d landmarks a r β x)
            (sleEmbedding d landmarks a r β x'),
            (sleEmbedding d landmarks a r β x i -
              sleEmbedding d landmarks a r β x' i) ^ 2) / (2 * ℓ ^ 2)) := by
  rw [sleRbfKernel_def, rbfKernel_def, norm_sub_sq_eq_sum_jointSupport, neg_div]

/-- Inclusion-exclusion identity `jointL0Norm u v + overlapL0Norm u v = l0Norm u + l0Norm v`. -/
theorem jointL0Norm_add_overlapL0Norm {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    jointL0Norm u v + overlapL0Norm u v = l0Norm u + l0Norm v := by
  rw [jointL0Norm_def, overlapL0Norm_def, l0Norm_def, l0Norm_def, jointSupport_def,
    overlapSupport_def]
  exact Finset.card_union_add_card_inter (activeSupport u) (activeSupport v)

/-- Upper bound `jointL0Norm u v ≤ l0Norm u + l0Norm v`. -/
theorem jointL0Norm_le_add {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    jointL0Norm u v ≤ l0Norm u + l0Norm v := by
  have h := jointL0Norm_add_overlapL0Norm u v
  omega

/-- Overlap decomposition of `‖u - v‖²`: once self-norms are known, pairwise squared distance
requires summing only over `overlapSupport u v`. -/
theorem norm_sub_sq_eq_sum_overlapSupport {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    ‖u - v‖ ^ 2 =
      (∑ i ∈ activeSupport u, u i ^ 2) + (∑ i ∈ activeSupport v, v i ^ 2) -
        2 * ∑ i ∈ overlapSupport u v, u i * v i := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hexpand : ∑ i : Fin m, (u - v) i ^ 2 =
      ∑ i : Fin m, (u i ^ 2 + v i ^ 2 - 2 * (u i * v i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (u i - v i) ^ 2 = _
    ring
  rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hu : ∑ i : Fin m, u i ^ 2 = ∑ i ∈ activeSupport u, u i ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ (activeSupport u)) fun i _ hi ↦ ?_).symm
    rw [mem_activeSupport, not_not] at hi
    simp [hi]
  have hv : ∑ i : Fin m, v i ^ 2 = ∑ i ∈ activeSupport v, v i ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ (activeSupport v)) fun i _ hi ↦ ?_).symm
    rw [mem_activeSupport, not_not] at hi
    simp [hi]
  have huv : ∑ i : Fin m, u i * v i = ∑ i ∈ overlapSupport u v, u i * v i := by
    refine (Finset.sum_subset (Finset.subset_univ (overlapSupport u v)) fun i _ hi ↦ ?_).symm
    rw [overlapSupport_def, Finset.mem_inter, not_and_or, mem_activeSupport, mem_activeSupport,
      not_not, not_not] at hi
    rcases hi with hu0 | hv0
    · simp [hu0]
    · simp [hv0]
  rw [hu, hv, huv]

/-- Total number of nonzero entries in the `N × m` embedding matrix `embeddingMatrix φ Z` equals
the sum of row `ℓ₀` sparsity counts. -/
theorem nnz_embeddingMatrix_eq {X : Type*} {N m : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin m)) (Z : Fin N → X) :
    (@Finset.filter (Fin N × Fin m) (fun p ↦ embeddingMatrix φ Z p.1 p.2 ≠ 0)
        (fun p ↦ Classical.propDecidable (embeddingMatrix φ Z p.1 p.2 ≠ 0))
        Finset.univ).card =
      ∑ a : Fin N, l0Norm (φ (Z a)) := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have heq : Finset.univ.filter (fun i : Fin m ↦ φ (Z a) i ≠ 0) = activeSupport (φ (Z a)) := by
    ext i
    rw [Finset.mem_filter, mem_activeSupport, and_iff_right (Finset.mem_univ i)]
  rw [l0Norm_def, ← heq, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [embeddingMatrix_apply]
  by_cases h : φ (Z a) i = 0 <;> simp [h]

/-- Real-valued total nonzero entry count of `embeddingMatrix φ Z` equals `N * avgSparsity φ Z`.
-/
theorem nnz_embeddingMatrix_real_eq {X : Type*} {N m : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin m)) (Z : Fin N → X) :
    (((@Finset.filter (Fin N × Fin m) (fun p ↦ embeddingMatrix φ Z p.1 p.2 ≠ 0)
        (fun p ↦ Classical.propDecidable (embeddingMatrix φ Z p.1 p.2 ≠ 0))
        Finset.univ).card : ℕ) : ℝ) = (N : ℝ) * avgSparsity φ Z := by
  rw [nnz_embeddingMatrix_eq, Nat.cast_sum, avgSparsity_def]
  by_cases hN : N = 0
  · subst hN
    simp
  · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)).symm

/-- Matrix-vector product `(embeddingMatrix φ Z *ᵥ w) a` evaluates solely over the active support
of row `a`. -/
theorem mulVec_embeddingMatrix_eq_sum_activeSupport {X : Type*} {N m : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin m)) (Z : Fin N → X) (w : Fin m → ℝ) (a : Fin N) :
    (embeddingMatrix φ Z *ᵥ w) a =
      ∑ i ∈ activeSupport (φ (Z a)), embeddingMatrix φ Z a i * w i := by
  rw [Matrix.mulVec_apply_eq_sum]
  refine (Finset.sum_subset (Finset.subset_univ (activeSupport (φ (Z a)))) fun i _ hi ↦ ?_).symm
  rw [mem_activeSupport, not_not] at hi
  rw [embeddingMatrix_apply, hi, zero_mul]

/-- Total pairwise joint-support work across all `N × N` dataset pairs is bounded by
`2 * N ^ 2 * avgSparsity φ Z`. -/
theorem sum_jointL0Norm_le_two_mul_sq_mul_avgSparsity {X : Type*} {N m : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin m)) (Z : Fin N → X) :
    ∑ a : Fin N, ∑ b : Fin N, (jointL0Norm (φ (Z a)) (φ (Z b)) : ℝ) ≤
      2 * (N : ℝ) ^ 2 * avgSparsity φ Z := by
  have hle : ∑ a : Fin N, ∑ b : Fin N, (jointL0Norm (φ (Z a)) (φ (Z b)) : ℝ) ≤
      ∑ a : Fin N, ∑ b : Fin N, ((l0Norm (φ (Z a)) : ℝ) + (l0Norm (φ (Z b)) : ℝ)) := by
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    exact_mod_cast jointL0Norm_le_add (φ (Z a)) (φ (Z b))
  have hsum : ∑ a : Fin N, ∑ b : Fin N, ((l0Norm (φ (Z a)) : ℝ) + (l0Norm (φ (Z b)) : ℝ)) =
      2 * (N : ℝ) * ∑ a : Fin N, (l0Norm (φ (Z a)) : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  refine hle.trans_eq ?_
  rw [hsum, avgSparsity_def]
  by_cases hN : N = 0
  · subst hN
    simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp

/-- Uniform sparsity bound on all `N × N` pairwise joint supports when `∀ a, l0Norm (φ (Z a)) ≤ s`.
-/
theorem sum_jointL0Norm_le_of_l0Norm_le {X : Type*} {N m : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin m)) (Z : Fin N → X) (s : ℕ)
    (hs : ∀ a, l0Norm (φ (Z a)) ≤ s) :
    ∑ a : Fin N, ∑ b : Fin N, jointL0Norm (φ (Z a)) (φ (Z b)) ≤ 2 * N ^ 2 * s := by
  calc ∑ a : Fin N, ∑ b : Fin N, jointL0Norm (φ (Z a)) (φ (Z b))
      ≤ ∑ a : Fin N, ∑ b : Fin N, (l0Norm (φ (Z a)) + l0Norm (φ (Z b))) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ jointL0Norm_le_add _ _
    _ ≤ ∑ _a : Fin N, ∑ _b : Fin N, (s + s) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Nat.add_le_add (hs a) (hs b)
    _ = 2 * N ^ 2 * s := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

end Papers.arxiv_2609_19083
