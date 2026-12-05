module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Optimal Feedback Communication
   with Information Maximization and Distortion Minimization", arXiv:2606.09698 (v1),
   https://arxiv.org/abs/2606.09698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurConcave
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Schur-Convex Channel Quadratic Forms, Quantile Majorization, and Discrete Inverse CDFs

This module formalizes the channel information matrix, compound-symmetric Schur convexity,
quantile-partition majorization, and discrete generalized inverse CDF representation for
`arXiv:2606.09698v1` under standard Lean axioms:

1. **Channel information matrix and compound symmetry**: `channelInfoMatrix`,
   `compoundSymmMatrix`, `HasEqualDiagAndOffDiag`, positive semidefiniteness, `0 ≤ α` for
   `2 ≤ k`, and `0 < α` for injective Markov channels under full-support inputs.
2. **Schur convexity and monotone equality**: Schur convexity of compound-symmetric and channel
   quadratic forms, plus strict monotone equality `u = v` when `0 < α`.
3. **Quantile-partition majorization**: `IsUnitIntervalPartition`, `partitionIntegralVec`, and
   `contiguousPartition`, prefix-sum bounds, sum conservation, majorization by contiguous
   intervals, and almost-everywhere uniqueness under strict quantile monotonicity on `(0, 1)`.
4. **Discrete generalized inverse CDF**: `discreteInvCDF`, measurability, uniform interval
   evaluation, permutation invariance of `uniformOn`, almost-everywhere level-set agreement with
   `contiguousPartition`, and equality with the pushforward quantile on `(0, 1]`.

## Main declarations

* `Papers.«arxiv-2606.09698».channelInfoMatrix`, `Papers.«arxiv-2606.09698».compoundSymmMatrix`,
  `Papers.«arxiv-2606.09698».HasEqualDiagAndOffDiag`,
  `Papers.«arxiv-2606.09698».hasEqualDiagAndOffDiag_iff_exists_compoundSymmMatrix`
* `Papers.«arxiv-2606.09698».isSchurConvex_quadForm_channelInfoMatrix`,
  `Papers.«arxiv-2606.09698».quadForm_channelInfoMatrix_le_of_majorizedBy`,
  `Papers.«arxiv-2606.09698».eq_of_monotone_of_majorizedBy_of_quadForm_eq`
* `Papers.«arxiv-2606.09698».IsUnitIntervalPartition`,
  `Papers.«arxiv-2606.09698».partitionIntegralVec`, `Papers.«arxiv-2606.09698».contiguousPartition`,
  `Papers.«arxiv-2606.09698».majorizedBy_partitionIntegralVec_contiguousPartition`,
  `Papers.«arxiv-2606.09698».ae_eq_contiguousPartition_of_partitionIntegralVec_eq`
* `Papers.«arxiv-2606.09698».discreteInvCDF`,
  `Papers.«arxiv-2606.09698».setOf_perm_discreteInvCDF_uniformOn_ae_eq_contiguousPartition`,
  `Papers.«arxiv-2606.09698».coe_discreteInvCDF_eq_quantile_map`

## Source correspondence

Read against `arxiv_feedback.tex` (`arXiv:2606.09698v1`):

* `\eqref{eq:K_def}`, `\eqref{eq:lm:bKb_1}`: `channelInfoMatrix`,
  `dotProduct_channelInfoMatrix_mulVec_eq_sum`, `dotProduct_channelInfoMatrix_mulVec_nonneg`.
* Lemma 5 (`\label{lm:schur_cvx}`): `compoundSymmMatrix`, `HasEqualDiagAndOffDiag`,
  `hasEqualDiagAndOffDiag_iff_exists_compoundSymmMatrix`,
  `nonneg_alpha_of_channelInfoMatrix_eq_compoundSymmMatrix`,
  `pos_alpha_of_injective_of_channelInfoMatrix_eq_compoundSymmMatrix`,
  `isSchurConvex_quadForm_compoundSymmMatrix`, `isSchurConvex_quadForm_channelInfoMatrix`,
  `quadForm_channelInfoMatrix_le_of_majorizedBy`, `eq_of_monotone_of_majorizedBy_of_quadForm_eq`.
* `\eqref{eq:def_S*_unif_PX}` and Lemma 6 (`\label{lm:major_b}`, `\eqref{eq:mj_b_1}`,
  `\eqref{eq:mj_b_2}`): `IsUnitIntervalPartition`, `partitionIntegralVec`, `contiguousPartition`,
  `monotone_partitionIntegralVec_contiguousPartition`,
  `sum_Iic_partitionIntegralVec_contiguousPartition_le`, `sum_partitionIntegralVec_eq_integral`,
  `sum_partitionIntegralVec_contiguousPartition_eq`,
  `majorizedBy_partitionIntegralVec_contiguousPartition`,
  `ae_eq_contiguousPartition_of_partitionIntegralVec_eq`.
* `\eqref{eq:enc_info_max_d_min}`, `\eqref{eq:phi_info_max_d_min}`: `discreteInvCDF`,
  `measurable_discreteInvCDF`, `discreteInvCDF_uniformOn_of_mem_Ioc`, `map_perm_uniformOn_univ`,
  `setOf_perm_discreteInvCDF_uniformOn_ae_eq_contiguousPartition`,
  `coe_discreteInvCDF_eq_quantile_map`.
-/

public section

namespace Papers.arxiv_2606_09698

open Finset Function MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

/-! ### 1. Channel Information Matrix and Compound Symmetry -/

/-- The `k × k` channel information matrix of `κ : Kernel (Fin k) (Fin l)` and
`μX : Measure (Fin k)`, with `(i, j)`-entry
`∑ y : Fin l, (κ i).real {y} * (κ j).real {y} / (κ ∘ₘ μX).real {y}`. -/
noncomputable def channelInfoMatrix {k l : ℕ} (κ : Kernel (Fin k) (Fin l))
    (μX : Measure (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ ∑ y : Fin l, (κ i).real {y} * (κ j).real {y} / (κ ∘ₘ μX).real {y}

theorem channelInfoMatrix_def {k l : ℕ} (κ : Kernel (Fin k) (Fin l)) (μX : Measure (Fin k)) :
    channelInfoMatrix κ μX =
      Matrix.of fun i j ↦ ∑ y : Fin l, (κ i).real {y} * (κ j).real {y} / (κ ∘ₘ μX).real {y} := by
  rw [channelInfoMatrix]

@[simp, grind =]
theorem channelInfoMatrix_apply {k l : ℕ} (κ : Kernel (Fin k) (Fin l))
    (μX : Measure (Fin k)) (i j : Fin k) :
    channelInfoMatrix κ μX i j =
      ∑ y : Fin l, (κ i).real {y} * (κ j).real {y} / (κ ∘ₘ μX).real {y} := by
  rw [channelInfoMatrix_def, Matrix.of_apply]

/-- The `k × k` compound-symmetric matrix `α • 1 + β • 11ᵀ` with diagonal entries `α + β` and
off-diagonal entries `β`. -/
def compoundSymmMatrix (k : ℕ) (α β : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  α • (1 : Matrix (Fin k) (Fin k) ℝ) + β • Matrix.of (fun _ _ ↦ (1 : ℝ))

theorem compoundSymmMatrix_def (k : ℕ) (α β : ℝ) :
    compoundSymmMatrix k α β =
      α • (1 : Matrix (Fin k) (Fin k) ℝ) + β • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [compoundSymmMatrix]

@[simp, grind =]
theorem compoundSymmMatrix_apply (k : ℕ) (α β : ℝ) (i j : Fin k) :
    compoundSymmMatrix k α β i j = (if i = j then α else 0) + β := by
  rw [compoundSymmMatrix_def]; by_cases hij : i = j <;> simp [hij]

/-- Predicate asserting that a `k × k` real matrix has constant diagonal entries and constant
off-diagonal entries. -/
def HasEqualDiagAndOffDiag {k : ℕ} (K : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ i j : Fin k, K i i = K j j) ∧
    ∀ i₁ j₁ i₂ j₂ : Fin k, i₁ ≠ j₁ → i₂ ≠ j₂ → K i₁ j₁ = K i₂ j₂

theorem hasEqualDiagAndOffDiag_def {k : ℕ} (K : Matrix (Fin k) (Fin k) ℝ) :
    HasEqualDiagAndOffDiag K ↔ (∀ i j : Fin k, K i i = K j j) ∧
      ∀ i₁ j₁ i₂ j₂ : Fin k, i₁ ≠ j₁ → i₂ ≠ j₂ → K i₁ j₁ = K i₂ j₂ := by
  rw [HasEqualDiagAndOffDiag]

@[simp, grind =]
theorem hasEqualDiagAndOffDiag_iff {k : ℕ} {K : Matrix (Fin k) (Fin k) ℝ} :
    HasEqualDiagAndOffDiag K ↔ (∀ i j : Fin k, K i i = K j j) ∧
      ∀ i₁ j₁ i₂ j₂ : Fin k, i₁ ≠ j₁ → i₂ ≠ j₂ → K i₁ j₁ = K i₂ j₂ :=
  hasEqualDiagAndOffDiag_def K

/-- A `k × k` real matrix has equal diagonal entries and equal off-diagonal entries if and only
if it has the compound-symmetric form `compoundSymmMatrix k α β` for some `α, β : ℝ`. -/
theorem hasEqualDiagAndOffDiag_iff_exists_compoundSymmMatrix {k : ℕ}
    {K : Matrix (Fin k) (Fin k) ℝ} :
    HasEqualDiagAndOffDiag K ↔ ∃ α β : ℝ, K = compoundSymmMatrix k α β := by
  refine ⟨fun h ↦ ?_, fun ⟨α, β, hK⟩ ↦ hK ▸ hasEqualDiagAndOffDiag_iff.mpr
    ⟨fun i j ↦ by simp, fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]⟩⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨0, 0, Matrix.ext fun i ↦ Fin.elim0 i⟩
  rcases eq_or_ne k 1 with rfl | hk1
  · refine ⟨0, K 0 0, Matrix.ext fun i j ↦ ?_⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, compoundSymmMatrix_apply]; simp
  · let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
    refine ⟨K i₀ i₀ - K i₀ i₁, K i₀ i₁, Matrix.ext fun i j ↦ ?_⟩
    rw [compoundSymmMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [h.1 i i₀]
    · simp [hij, h.2 i j i₀ i₁ hij hi₀₁]

/-- The quadratic form of `compoundSymmMatrix k α β` evaluated on `b : Fin k → ℝ` decomposes as
`α * ∑ i, (b i) ^ 2 + β * (∑ i, b i) ^ 2`. -/
theorem dotProduct_compoundSymmMatrix_mulVec {k : ℕ} (α β : ℝ) (b : Fin k → ℝ) :
    dotProduct b (compoundSymmMatrix k α β *ᵥ b) =
      α * (∑ i : Fin k, (b i) ^ 2) + β * (∑ i : Fin k, b i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, compoundSymmMatrix_apply]
  have hrow : ∀ i : Fin k, (∑ j : Fin k, ((if i = j then α else 0) + β) * b j) =
      α * b i + β * ∑ j : Fin k, b j := fun i ↦ by
    simp [add_mul, sum_add_distrib, ← mul_sum, ite_mul]
  simp only [hrow]
  calc ∑ i : Fin k, b i * (α * b i + β * ∑ j : Fin k, b j)
      = ∑ i : Fin k, (α * (b i) ^ 2 + β * (b i * ∑ j : Fin k, b j)) :=
        sum_congr rfl fun _ _ ↦ by ring
    _ = α * (∑ i : Fin k, (b i) ^ 2) + β * (∑ i : Fin k, b i) ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]; ring

/-- The quadratic form of `channelInfoMatrix κ μX` equals the output-indexed sum of squared
linear combinations `∑ y, (∑ i, v i * (κ i).real {y}) ^ 2 / (κ ∘ₘ μX).real {y}`. -/
theorem dotProduct_channelInfoMatrix_mulVec_eq_sum {k l : ℕ} (κ : Kernel (Fin k) (Fin l))
    (μX : Measure (Fin k)) (v : Fin k → ℝ) :
    dotProduct v (channelInfoMatrix κ μX *ᵥ v) =
      ∑ y : Fin l, (∑ i : Fin k, v i * (κ i).real {y}) ^ 2 / (κ ∘ₘ μX).real {y} := by
  simp only [dotProduct, Matrix.mulVec, channelInfoMatrix_apply]
  have hexp : (∑ i : Fin k, v i * ∑ j : Fin k,
      (∑ y : Fin l, (κ i).real {y} * (κ j).real {y} / (κ ∘ₘ μX).real {y}) * v j) =
      ∑ i : Fin k, ∑ j : Fin k, ∑ y : Fin l,
        v i * (κ i).real {y} * (v j * (κ j).real {y}) / (κ ∘ₘ μX).real {y} :=
    sum_congr rfl fun i _ ↦ by
      rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hswap : ∀ i : Fin k, (∑ j : Fin k, ∑ y : Fin l,
      v i * (κ i).real {y} * (v j * (κ j).real {y}) / (κ ∘ₘ μX).real {y}) =
      ∑ y : Fin l, ∑ j : Fin k,
        v i * (κ i).real {y} * (v j * (κ j).real {y}) / (κ ∘ₘ μX).real {y} := fun _ ↦ sum_comm
  rw [hexp]; simp_rw [hswap]; rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [div_eq_mul_inv]; simp_rw [← sum_mul, ← mul_sum]; rw [← sum_mul, ← sq]

/-- Positive semidefiniteness of `channelInfoMatrix κ μX` on `Fin k → ℝ`. -/
theorem dotProduct_channelInfoMatrix_mulVec_nonneg {k l : ℕ} (κ : Kernel (Fin k) (Fin l))
    (μX : Measure (Fin k)) (v : Fin k → ℝ) :
    0 ≤ dotProduct v (channelInfoMatrix κ μX *ᵥ v) := by
  rw [dotProduct_channelInfoMatrix_mulVec_eq_sum]
  exact sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg

private lemma diff_basis_vec_sum_and_sq {k : ℕ} {i₀ i₁ : Fin k} (hi₀₁ : i₀ ≠ i₁) :
    let v : Fin k → ℝ := fun i ↦ (if i = i₀ then 1 else 0) - (if i = i₁ then 1 else 0)
    (∑ i : Fin k, v i = 0) ∧ (∑ i : Fin k, (v i) ^ 2 = 2) := by
  intro v
  have hcongr : ∀ i : Fin k,
      (v i) ^ 2 = (if i = i₀ then (1 : ℝ) else 0) + (if i = i₁ then 1 else 0) := fun i ↦ by
    by_cases h0 : i = i₀
    · subst h0; simp [v, hi₀₁]
    · by_cases h1 : i = i₁
      · simp [v, h1, hi₀₁.symm]
      · simp [v, h0, h1]
  refine ⟨by simp [v, sum_sub_distrib], ?_⟩
  simp_rw [hcongr]; rw [sum_add_distrib]; simp; norm_num

/-- Whenever `2 ≤ k` and `channelInfoMatrix κ μX = compoundSymmMatrix k α β`, `0 ≤ α`. -/
theorem nonneg_alpha_of_channelInfoMatrix_eq_compoundSymmMatrix {k l : ℕ} (hk : 2 ≤ k)
    {κ : Kernel (Fin k) (Fin l)} {μX : Measure (Fin k)} {α β : ℝ}
    (hK : channelInfoMatrix κ μX = compoundSymmMatrix k α β) : 0 ≤ α := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  obtain ⟨hsum, hsq⟩ := diff_basis_vec_sum_and_sq (i₀ := i₀) (i₁ := i₁) (by simp [i₀, i₁])
  have hnn := dotProduct_channelInfoMatrix_mulVec_nonneg κ μX
    (fun i ↦ (if i = i₀ then 1 else 0) - (if i = i₁ then 1 else 0))
  rw [hK, dotProduct_compoundSymmMatrix_mulVec, hsum, hsq] at hnn; linarith

/-- Whenever `2 ≤ k`, the Markov kernel `κ` is injective, the finite input measure `μX` charges
every input symbol, and `channelInfoMatrix κ μX = compoundSymmMatrix k α β`, we have `0 < α`. -/
theorem pos_alpha_of_injective_of_channelInfoMatrix_eq_compoundSymmMatrix {k l : ℕ} (hk : 2 ≤ k)
    {κ : Kernel (Fin k) (Fin l)} [IsMarkovKernel κ] {μX : Measure (Fin k)} [IsFiniteMeasure μX]
    (hInj : Function.Injective κ) (hsupp : ∀ i : Fin k, μX {i} ≠ 0) {α β : ℝ}
    (hK : channelInfoMatrix κ μX = compoundSymmMatrix k α β) : 0 < α := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hex : ∃ y : Fin l, (κ i₀).real {y} ≠ (κ i₁).real {y} := by
    by_contra! hall
    refine hi₀₁ (hInj (Measure.ext_of_singleton fun y ↦ ?_))
    rw [← ENNReal.ofReal_toReal (measure_ne_top (κ i₀) {y}),
      ← ENNReal.ofReal_toReal (measure_ne_top (κ i₁) {y}),
      ← measureReal_def, ← measureReal_def, hall y]
  obtain ⟨y₀, hy₀⟩ := hex
  obtain ⟨m, hm_pos⟩ : ∃ m : Fin k, 0 < (κ m).real {y₀} := by
    rcases (measureReal_nonneg (μ := κ i₀) (s := {y₀})).eq_or_lt with h0 | h0
    · exact ⟨i₁, (measureReal_nonneg (μ := κ i₁) (s := {y₀})).lt_of_ne'
        fun h1 ↦ hy₀ (h0.symm.trans h1.symm)⟩
    · exact ⟨i₀, h0⟩
  have hm_ne : (κ m) {y₀} ≠ 0 := fun hm0 ↦ by simp [measureReal_def, hm0] at hm_pos
  have hcomp_ne : (κ ∘ₘ μX) {y₀} ≠ 0 := by
    rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (MeasurableSet.singleton y₀),
      tsum_fintype]
    intro hsum0
    simp only [smul_apply, smul_eq_mul, sum_eq_zero_iff, mem_univ, forall_const] at hsum0
    exact mul_ne_zero (hsupp m) hm_ne (hsum0 m)
  have hcomp_pos : 0 < (κ ∘ₘ μX).real {y₀} :=
    ENNReal.toReal_pos hcomp_ne (measure_ne_top (κ ∘ₘ μX) {y₀})
  let v : Fin k → ℝ := fun i ↦ (if i = i₀ then 1 else 0) - (if i = i₁ then 1 else 0)
  obtain ⟨hsum, hsq⟩ := diff_basis_vec_sum_and_sq hi₀₁
  have hquad : dotProduct v (channelInfoMatrix κ μX *ᵥ v) = 2 * α := by
    rw [hK, dotProduct_compoundSymmMatrix_mulVec, hsum, hsq]; ring
  rw [dotProduct_channelInfoMatrix_mulVec_eq_sum] at hquad
  have hv_eval : ∑ i : Fin k, v i * (κ i).real {y₀} = (κ i₀).real {y₀} - (κ i₁).real {y₀} := by
    simp [v, sub_mul, sum_sub_distrib, ite_mul]
  have hy₀_pos : 0 < (∑ i : Fin k, v i * (κ i).real {y₀}) ^ 2 / (κ ∘ₘ μX).real {y₀} := by
    rw [hv_eval]; exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy₀)) hcomp_pos
  have hsum_pos := sum_pos' (s := (univ : Finset (Fin l)))
    (fun y _ ↦ div_nonneg (sq_nonneg (∑ i : Fin k, v i * (κ i).real {y})) measureReal_nonneg)
    ⟨y₀, mem_univ y₀, hy₀_pos⟩
  linarith

/-! ### 2. Schur Convexity and Monotone Equality Characterization -/

private lemma convexOn_univ_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- For `0 ≤ α`, the quadratic form `b ↦ bᵀ (compoundSymmMatrix k α β) b` is Schur-convex. -/
theorem isSchurConvex_quadForm_compoundSymmMatrix {k : ℕ} {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    TauCeti.IsSchurConvex (fun b : Fin k → ℝ ↦ dotProduct b (compoundSymmMatrix k α β *ᵥ b)) := by
  rw [TauCeti.isSchurConvex_iff]; intro x y hxy
  rw [dotProduct_compoundSymmMatrix_mulVec, dotProduct_compoundSymmMatrix_mulVec, hxy.sum_eq]
  linarith [mul_le_mul_of_nonneg_left
    (hxy.sum_comp_le_of_convexOn convexOn_univ_sq fun _ ↦ Set.mem_univ _) hα]

/-- Whenever `channelInfoMatrix κ μX = compoundSymmMatrix k α β`, the channel quadratic form
`b ↦ bᵀ (channelInfoMatrix κ μX) b` is Schur-convex on `Fin k → ℝ`. -/
theorem isSchurConvex_quadForm_channelInfoMatrix {k l : ℕ} (κ : Kernel (Fin k) (Fin l))
    (μX : Measure (Fin k)) {α β : ℝ}
    (hK : channelInfoMatrix κ μX = compoundSymmMatrix k α β) :
    TauCeti.IsSchurConvex (fun b : Fin k → ℝ ↦ dotProduct b (channelInfoMatrix κ μX *ᵥ b)) := by
  by_cases hk : 2 ≤ k
  · simpa only [hK] using isSchurConvex_quadForm_compoundSymmMatrix
      (nonneg_alpha_of_channelInfoMatrix_eq_compoundSymmMatrix hk hK) β
  · rw [TauCeti.isSchurConvex_iff]; intro x y hxy
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Subsingleton.elim x y]
    · obtain rfl : k = 1 := by omega
      have hsum := hxy.sum_eq; simp only [Fin.sum_univ_one] at hsum
      rw [show x = y from funext fun i ↦ by rw [Subsingleton.elim i 0, hsum]]

/-- When `channelInfoMatrix κ μX` is compound-symmetric and `b` majorizes `b'` (`b' ≺ b`), the
channel quadratic form satisfies `b'ᵀ K b' ≤ bᵀ K b`. -/
theorem quadForm_channelInfoMatrix_le_of_majorizedBy {k l : ℕ} {κ : Kernel (Fin k) (Fin l)}
    {μX : Measure (Fin k)} {α β : ℝ}
    (hK : channelInfoMatrix κ μX = compoundSymmMatrix k α β) {b b' : Fin k → ℝ}
    (hmaj : TauCeti.MajorizedBy b' b) :
    dotProduct b' (channelInfoMatrix κ μX *ᵥ b') ≤
      dotProduct b (channelInfoMatrix κ μX *ᵥ b) :=
  TauCeti.isSchurConvex_iff.mp (isSchurConvex_quadForm_channelInfoMatrix κ μX hK) hmaj

private lemma sum_sq_le_and_eq_of_isMonotoneRobinHoodStep {k : ℕ} {x y : Fin k → ℝ}
    (h : TauCeti.IsMonotoneRobinHoodStep x y) :
    (∑ p : Fin k, (y p) ^ 2 ≤ ∑ p : Fin k, (x p) ^ 2) ∧
      (∑ p : Fin k, (y p) ^ 2 = ∑ p : Fin k, (x p) ^ 2 → y = x) := by
  obtain ⟨_, hy_mono, i, j, δ, hij, hδ0, _, rfl⟩ := TauCeti.isMonotoneRobinHoodStep_iff.mp h
  have hji : j ≠ i := hij.ne'
  have hij_le := hy_mono hij.le
  rw [TauCeti.robinHood_apply_right x hji δ, TauCeti.robinHood_apply_left x hji δ] at hij_le
  have hdiff : ∑ p : Fin k, (x p) ^ 2 - ∑ p : Fin k, (TauCeti.robinHood x j i δ p) ^ 2 =
      2 * δ * (x j - x i - δ) := by
    rw [← sum_sub_distrib, ← sum_subset (subset_univ ({i, j} : Finset (Fin k))) fun p _ hp ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hp
      rw [TauCeti.robinHood_apply_of_ne x hp.2 hp.1, sub_self],
      sum_pair hij.ne, TauCeti.robinHood_apply_right x hji δ,
      TauCeti.robinHood_apply_left x hji δ]; ring
  have hsq_le : 2 * δ ^ 2 ≤ ∑ p : Fin k, (x p) ^ 2 -
      ∑ p : Fin k, (TauCeti.robinHood x j i δ p) ^ 2 := by rw [hdiff]; nlinarith
  refine ⟨by nlinarith, fun heq ↦ ?_⟩
  obtain rfl : δ = 0 := by nlinarith
  ext p; by_cases hpj : p = j
  · subst hpj; simp [TauCeti.robinHood_apply_left x hji]
  · by_cases hpi : p = i
    · subst hpi; simp [TauCeti.robinHood_apply_right x hji]
    · exact TauCeti.robinHood_apply_of_ne x hpj hpi 0

/-- Strict Schur convexity on monotone tuples: if `0 < α`, `u` and `v` are monotone, `u ≺ v`, and
`uᵀ (compoundSymmMatrix k α β) u = vᵀ (compoundSymmMatrix k α β) v`, then `u = v`. -/
theorem eq_of_monotone_of_majorizedBy_of_quadForm_eq {k : ℕ} {α β : ℝ} (hα : 0 < α)
    {u v : Fin k → ℝ} (hu : Monotone u) (hv : Monotone v) (hmaj : TauCeti.MajorizedBy u v)
    (heq : dotProduct u (compoundSymmMatrix k α β *ᵥ u) =
      dotProduct v (compoundSymmMatrix k α β *ᵥ v)) : u = v := by
  rw [dotProduct_compoundSymmMatrix_mulVec, dotProduct_compoundSymmMatrix_mulVec,
    hmaj.sum_eq] at heq
  have hsq_eq : ∑ i : Fin k, (u i) ^ 2 = ∑ i : Fin k, (v i) ^ 2 :=
    mul_left_cancel₀ hα.ne' (add_right_cancel heq)
  obtain ⟨m, w, _, _, hw0, hwlast, _, hwstep⟩ :=
    TauCeti.exists_monotone_robinHood_chain_of_majorizedBy hu hv hmaj
  let S : Fin (m + 1) → ℝ := fun r ↦ ∑ p : Fin k, (w r p) ^ 2
  have hanti : Antitone S := Fin.antitone_iff_succ_le.mpr fun r ↦
    (sum_sq_le_and_eq_of_isMonotoneRobinHoodStep (hwstep r)).1
  have hS_end : S (Fin.last m) = S 0 := by simp [S, hw0, hwlast, hsq_eq]
  have hw_step : ∀ r : Fin m, w r.succ = w r.castSucc := fun r ↦
    (sum_sq_le_and_eq_of_isMonotoneRobinHoodStep (hwstep r)).2
      (by linarith [hanti (Fin.zero_le r.castSucc), hanti r.castSucc_le_succ,
        hanti (Fin.le_last r.succ)])
  have hw_const : ∀ r : Fin (m + 1), w r = w 0 := fun r ↦ by
    induction r using Fin.induction with
    | zero => rfl
    | succ r ih => rw [hw_step r, ih]
  rw [← hwlast, hw_const (Fin.last m), hw0]

/-! ### 3. Quantile Partitions and Equal-Measure Majorization -/

/-- A `Fin k`-indexed measurable partition of `[0, 1]` up to Lebesgue null sets. -/
def IsUnitIntervalPartition {k : ℕ} (S : Fin k → Set ℝ) : Prop :=
  (∀ i, MeasurableSet (S i)) ∧ (∀ i, S i ⊆ Set.Icc 0 1) ∧ Pairwise (Disjoint on S) ∧
    volume (Set.Icc (0 : ℝ) 1 \ ⋃ i, S i) = 0

theorem isUnitIntervalPartition_def {k : ℕ} (S : Fin k → Set ℝ) :
    IsUnitIntervalPartition S ↔ (∀ i, MeasurableSet (S i)) ∧ (∀ i, S i ⊆ Set.Icc 0 1) ∧
      Pairwise (Disjoint on S) ∧ volume (Set.Icc (0 : ℝ) 1 \ ⋃ i, S i) = 0 := by
  rw [IsUnitIntervalPartition]

@[simp, grind =]
theorem isUnitIntervalPartition_iff {k : ℕ} {S : Fin k → Set ℝ} :
    IsUnitIntervalPartition S ↔ (∀ i, MeasurableSet (S i)) ∧ (∀ i, S i ⊆ Set.Icc 0 1) ∧
      Pairwise (Disjoint on S) ∧ volume (Set.Icc (0 : ℝ) 1 \ ⋃ i, S i) = 0 :=
  isUnitIntervalPartition_def S

/-- The vector `i ↦ ∫ u in S i, ν.quantile u` of quantile set integrals. -/
noncomputable def partitionIntegralVec {k : ℕ} (ν : Measure ℝ) (S : Fin k → Set ℝ) :
    Fin k → ℝ := fun i ↦ ∫ u in S i, ν.quantile u

theorem partitionIntegralVec_def {k : ℕ} (ν : Measure ℝ) (S : Fin k → Set ℝ) :
    partitionIntegralVec ν S = fun i ↦ ∫ u in S i, ν.quantile u := by
  ext i; rw [partitionIntegralVec]

@[simp, grind =]
theorem partitionIntegralVec_apply {k : ℕ} (ν : Measure ℝ) (S : Fin k → Set ℝ) (i : Fin k) :
    partitionIntegralVec ν S i = ∫ u in S i, ν.quantile u := by rw [partitionIntegralVec_def]

/-- The equal-length contiguous half-open partition of `[0, 1)` labeled by `σ : Equiv.Perm (Fin k)`,
assigning `[i / k, (i + 1) / k)` to label `σ i`. -/
noncomputable def contiguousPartition (k : ℕ) (σ : Equiv.Perm (Fin k)) : Fin k → Set ℝ :=
  fun j ↦ Set.Ico (((σ.symm j : Fin k) : ℝ) / k) ((((σ.symm j : Fin k) : ℝ) + 1) / k)

theorem contiguousPartition_def (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    contiguousPartition k σ =
      fun j ↦ Set.Ico (((σ.symm j : Fin k) : ℝ) / k) ((((σ.symm j : Fin k) : ℝ) + 1) / k) := by
  ext j; rw [contiguousPartition]

theorem contiguousPartition_apply (k : ℕ) (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    contiguousPartition k σ j =
      Set.Ico (((σ.symm j : Fin k) : ℝ) / k) ((((σ.symm j : Fin k) : ℝ) + 1) / k) := by
  rw [contiguousPartition_def]

@[simp]
theorem contiguousPartition_apply_perm (k : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    contiguousPartition k σ (σ i) = Set.Ico ((i : ℝ) / k) (((i : ℝ) + 1) / k) := by
  rw [contiguousPartition_apply, Equiv.symm_apply_apply]

private lemma biUnion_Iic_contiguousPartition_perm (k : ℕ) [NeZero k]
    (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    (⋃ i ∈ Iic j, contiguousPartition k σ (σ i)) = Set.Ico 0 (((j : ℝ) + 1) / k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  ext u; simp only [Set.mem_iUnion, mem_Iic, contiguousPartition_apply_perm, Set.mem_Ico]
  refine ⟨fun ⟨i, hij, hlo, hhi⟩ ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hk_pos.le).trans hlo,
    hhi.trans_le (div_le_div_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr hij])
      hk_pos.le)⟩, fun ⟨hu0, huj⟩ ↦ ?_⟩
  have huk_lt : u * k < ((j : ℕ) + 1 : ℕ) := by
    have h1 := (lt_div_iff₀ hk_pos).mp huj; push_cast; linarith
  have hm_le : (⌊u * k⌋₊ : ℝ) ≤ u * k := Nat.floor_le (mul_nonneg hu0 hk_pos.le)
  have hm_lt_j1 : ⌊u * k⌋₊ < (j : ℕ) + 1 := by exact_mod_cast hm_le.trans_lt huk_lt
  exact ⟨⟨⌊u * k⌋₊, by omega⟩, Fin.le_def.mpr (by dsimp; omega),
    (div_le_iff₀ hk_pos).mpr hm_le, (lt_div_iff₀ hk_pos).mpr (Nat.lt_floor_add_one (u * k))⟩

/-- For `k ≠ 0` and any permutation `σ`, `contiguousPartition k σ` is a measurable unit-interval
partition up to Lebesgue null sets. -/
theorem isUnitIntervalPartition_contiguousPartition (k : ℕ) [NeZero k]
    (σ : Equiv.Perm (Fin k)) : IsUnitIntervalPartition (contiguousPartition k σ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [isUnitIntervalPartition_iff]
  refine ⟨fun j ↦ by rw [contiguousPartition_apply]; exact measurableSet_Ico, ?_, ?_, ?_⟩
  · intro j u hu; rw [contiguousPartition_apply, Set.mem_Ico] at hu
    exact ⟨(div_nonneg (Nat.cast_nonneg _) hk_pos.le).trans hu.1, hu.2.le.trans
      ((div_le_one hk_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (σ.symm j).isLt))⟩
  · intro j₁ j₂ hj; rw [Function.onFun, Set.disjoint_left]; intro u hu₁ hu₂
    rw [contiguousPartition_apply, Set.mem_Ico] at hu₁ hu₂
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hj) with hlt | hgt
    · linarith [hu₁.2, hu₂.1, div_le_div_of_nonneg_right
        (show ((σ.symm j₁ : Fin k) : ℝ) + 1 ≤ (σ.symm j₂ : Fin k) by
          exact_mod_cast Nat.succ_le_of_lt hlt) hk_pos.le]
    · linarith [hu₂.2, hu₁.1, div_le_div_of_nonneg_right
        (show ((σ.symm j₂ : Fin k) : ℝ) + 1 ≤ (σ.symm j₁ : Fin k) by
          exact_mod_cast Nat.succ_le_of_lt hgt) hk_pos.le]
  · let j_last : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
    have hunion : (⋃ j : Fin k, contiguousPartition k σ j) = Set.Ico 0 1 := by
      have hbij : (⋃ j : Fin k, contiguousPartition k σ j) =
          ⋃ i ∈ Iic j_last, contiguousPartition k σ (σ i) := by
        ext u; simp only [Set.mem_iUnion, mem_Iic, exists_prop]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ.symm j, Fin.le_def.mpr (Nat.le_sub_one_of_lt (σ.symm j).isLt),
          by simpa using hj⟩, fun ⟨i, _, hi⟩ ↦ ⟨σ i, hi⟩⟩
      rw [hbij, biUnion_Iic_contiguousPartition_perm]
      have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
        exact_mod_cast Nat.sub_add_cancel (NeZero.pos k)
      simp [j_last, hk1, hk_pos.ne']
    have hdiff : Set.Icc (0 : ℝ) 1 \ Set.Ico 0 1 = {1} := by
      ext u; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨h0, h1⟩, hnot⟩ ↦ le_antisymm h1 (not_lt.mp (hnot ∘ And.intro h0)),
        fun h ↦ by subst h; norm_num⟩
    rw [hunion, hdiff, Real.volume_singleton]

/-- Every cell of `contiguousPartition k σ` has Lebesgue real measure `k⁻¹`. -/
theorem volume_real_contiguousPartition (k : ℕ) [NeZero k] (σ : Equiv.Perm (Fin k))
    (i : Fin k) : volume.real (contiguousPartition k σ i) = (k : ℝ)⁻¹ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [contiguousPartition_apply, Real.volume_real_Ico]
  have hsub : (((σ.symm i : Fin k) : ℝ) + 1) / k - ((σ.symm i : Fin k) : ℝ) / k = (k : ℝ)⁻¹ := by
    field_simp; ring
  rw [hsub, max_eq_left (inv_nonneg.mpr hk_pos.le)]

private lemma integrableOn_quantile_of_subset_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) {E : Set ℝ} (hE : E ⊆ Set.Icc 0 1) :
    IntegrableOn ν.quantile E volume :=
  (((Measure.integrableOn_quantile_iff ν).mpr hint).congr_set_ae Ioo_ae_eq_Icc.symm).mono_set hE

private lemma inter_Ioo_ae_eq_of_subset_Icc {D : Set ℝ} (hD : D ⊆ Set.Icc 0 1) :
    D ∩ Set.Ioo 0 1 =ᵐ[volume] D := by
  have hemp : (D ∩ Set.Ioo 0 1) \ D = ∅ := Set.sdiff_eq_empty.mpr Set.inter_subset_left
  have hsub : D \ (D ∩ Set.Ioo 0 1) ⊆ Set.Icc (0 : ℝ) 1 \ Set.Ioo 0 1 :=
    fun _ hu ↦ ⟨hD hu.1, fun h ↦ hu.2 ⟨hu.1, h⟩⟩
  exact ae_eq_set.mpr ⟨by simp [hemp], measure_mono_null hsub (ae_eq_set.mp Ioo_ae_eq_Icc.symm).1⟩

private lemma setIntegral_quantile_ub_and_null {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) {D : Set ℝ} (hD_meas : MeasurableSet D) (hD_sub : D ⊆ Set.Icc 0 1)
    {c : ℝ} (hc : c ∈ Set.Ioo 0 1) (hub : ∀ u ∈ D ∩ Set.Ioo 0 1, u < c) :
    ∫ u in D, ν.quantile u ≤ volume.real D * ν.quantile c ∧
      (StrictMonoOn ν.quantile (Set.Ioo 0 1) →
        ∫ u in D, ν.quantile u = volume.real D * ν.quantile c → volume D = 0) := by
  let E := D ∩ Set.Ioo 0 1
  have hE_ae : E =ᵐ[volume] D := inter_Ioo_ae_eq_of_subset_Icc hD_sub
  have hE_meas : MeasurableSet E := hD_meas.inter measurableSet_Ioo
  have hE_fin : volume E < ⊤ :=
    (measure_mono (Set.inter_subset_right.trans Set.Ioo_subset_Icc_self)).trans_lt (by simp)
  have hint_E : IntegrableOn ν.quantile E volume :=
    integrableOn_quantile_of_subset_Icc hint
      (Set.inter_subset_right.trans Set.Ioo_subset_Icc_self)
  have hle : ∫ u in E, ν.quantile u ≤ volume.real E * ν.quantile c := by
    calc ∫ u in E, ν.quantile u ≤ ∫ _ in E, ν.quantile c :=
          setIntegral_mono_on hint_E (integrableOn_const hE_fin.ne) hE_meas
            fun u hu ↦ Measure.monotoneOn_quantile ν hu.2 hc (hub u hu).le
      _ = volume.real E * ν.quantile c := by simp [smul_eq_mul]
  rw [← setIntegral_congr_set hE_ae, ← measureReal_congr hE_ae]
  refine ⟨hle, fun hstrict heq ↦ ?_⟩
  have hgap : ∫ u in E, (ν.quantile c - ν.quantile u) = 0 := by
    rw [integral_sub (integrableOn_const hE_fin.ne) hint_E]; simp [smul_eq_mul, heq]
  have hnn : 0 ≤ᵐ[volume.restrict E] fun u ↦ ν.quantile c - ν.quantile u := by
    filter_upwards [ae_restrict_mem hE_meas] with u hu
    exact sub_nonneg.mpr (Measure.monotoneOn_quantile ν hu.2 hc (hub u hu).le)
  have hae := (ae_restrict_iff' hE_meas).mp
    ((integral_eq_zero_iff_of_nonneg_ae hnn ((integrableOn_const hE_fin.ne).sub hint_E)).mp hgap)
  have hfalse : ∀ᵐ u ∂volume, u ∉ E := by
    filter_upwards [hae] with u hu hu_mem
    have h0 : ν.quantile c - ν.quantile u = 0 := hu hu_mem
    linarith [hstrict hu_mem.2 hc (hub u hu_mem)]
  have hsub : E ⊆ {u : ℝ | ¬ u ∉ E} := fun _ hu hnot ↦ hnot hu
  rw [← measure_congr hE_ae]; exact measure_mono_null hsub (ae_iff.mp hfalse)

private lemma mul_le_setIntegral_quantile_of_lb {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) {D : Set ℝ} (hD_meas : MeasurableSet D) (hD_sub : D ⊆ Set.Icc 0 1)
    {c : ℝ} (hc : c ∈ Set.Ioo 0 1) (hlb : ∀ u ∈ D ∩ Set.Ioo 0 1, c ≤ u) :
    volume.real D * ν.quantile c ≤ ∫ u in D, ν.quantile u := by
  let E := D ∩ Set.Ioo 0 1
  have hE_ae : E =ᵐ[volume] D := inter_Ioo_ae_eq_of_subset_Icc hD_sub
  have hE_fin : volume E < ⊤ :=
    (measure_mono (Set.inter_subset_right.trans Set.Ioo_subset_Icc_self)).trans_lt (by simp)
  rw [← setIntegral_congr_set hE_ae, ← measureReal_congr hE_ae]
  calc volume.real E * ν.quantile c = ∫ _ in E, ν.quantile c := by simp [smul_eq_mul]
    _ ≤ ∫ u in E, ν.quantile u :=
        setIntegral_mono_on (integrableOn_const hE_fin.ne)
          (integrableOn_quantile_of_subset_Icc hint
            (Set.inter_subset_right.trans Set.Ioo_subset_Icc_self))
          (hD_meas.inter measurableSet_Ioo)
          fun u hu ↦ Measure.monotoneOn_quantile ν hc hu.2 (hlb u hu)

/-- For an integrable probability measure `ν`, the quantile-integral vector of
`contiguousPartition k σ` is monotone along the labeling permutation `σ`. -/
theorem monotone_partitionIntegralVec_contiguousPartition (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hint : Integrable id ν) {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) :
    Monotone (fun i : Fin k ↦ partitionIntegralVec ν (contiguousPartition k σ) (σ i)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  obtain ⟨hC_meas, hC_sub, _, _⟩ :=
    isUnitIntervalPartition_iff.mp (isUnitIntervalPartition_contiguousPartition k σ)
  intro i₁ i₂ hi
  rcases hi.eq_or_lt with rfl | hlt
  · exact le_rfl
  let c : ℝ := ((i₁ : ℝ) + 1) / k
  have hc : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos (by positivity) hk_pos, (div_lt_one hk_pos).mpr
    (by exact_mod_cast Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) i₂.isLt)⟩
  have hc_le : c ≤ (i₂ : ℝ) / k :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hk_pos.le
  have h₁ := (setIntegral_quantile_ub_and_null hint (hC_meas (σ i₁)) (hC_sub (σ i₁)) hc
    fun u hu ↦ by have h := hu.1; rw [contiguousPartition_apply_perm] at h; exact h.2).1
  have h₂ := mul_le_setIntegral_quantile_of_lb hint (hC_meas (σ i₂)) (hC_sub (σ i₂)) hc
    fun u hu ↦ by have h := hu.1; rw [contiguousPartition_apply_perm] at h; exact hc_le.trans h.1
  rw [volume_real_contiguousPartition] at h₁ h₂
  exact h₁.trans h₂

private lemma volume_eq_zero_of_real_eq_zero_of_subset_Icc {E : Set ℝ} (hE : E ⊆ Set.Icc 0 1)
    (h0 : volume.real E = 0) : volume E = 0 := by
  have hfin : volume E ≠ ⊤ := ((measure_mono hE).trans_lt (by simp)).ne
  rw [measureReal_def] at h0
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin

private lemma measureReal_and_setIntegral_inter_sdiff {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) {X Y : Set ℝ} (hX_meas : MeasurableSet X) (hY_meas : MeasurableSet Y)
    (hX_sub : X ⊆ Set.Icc 0 1) :
    volume.real X = volume.real (X ∩ Y) + volume.real (X \ Y) ∧
      ∫ u in X, ν.quantile u = (∫ u in X ∩ Y, ν.quantile u) + ∫ u in X \ Y, ν.quantile u := by
  have hfin : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
  have hdisj : Disjoint (X ∩ Y) (X \ Y) :=
    Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right
  have hv := measureReal_union (μ := volume) hdisj (hX_meas.diff hY_meas)
    ((measure_mono (Set.inter_subset_left.trans hX_sub)).trans_lt hfin).ne
    ((measure_mono (Set.sdiff_subset.trans hX_sub)).trans_lt hfin).ne
  have hi := setIntegral_union (f := ν.quantile) (μ := volume) hdisj (hX_meas.diff hY_meas)
    (integrableOn_quantile_of_subset_Icc hint (Set.inter_subset_left.trans hX_sub))
    (integrableOn_quantile_of_subset_Icc hint (Set.sdiff_subset.trans hX_sub))
  rw [Set.inter_union_sdiff] at hv hi
  exact ⟨hv, hi⟩

private lemma bathtub_diff_nonneg_and_null_of_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable id ν) {k : ℕ} [NeZero k] (σ : Equiv.Perm (Fin k))
    {S : Fin k → Set ℝ} (hS : IsUnitIntervalPartition S)
    (hvol : ∀ i : Fin k, volume.real (S i) = (k : ℝ)⁻¹) (j : Fin k) :
    let A := ⋃ i ∈ Iic j, contiguousPartition k σ (σ i)
    let B := ⋃ i ∈ Iic j, S (σ i)
    ((∑ i ≤ j, partitionIntegralVec ν (contiguousPartition k σ) (σ i)) ≤
      ∑ i ≤ j, partitionIntegralVec ν S (σ i)) ∧
      (StrictMonoOn ν.quantile (Set.Ioo 0 1) →
        (∑ i ≤ j, partitionIntegralVec ν (contiguousPartition k σ) (σ i)) =
          (∑ i ≤ j, partitionIntegralVec ν S (σ i)) →
        volume (A \ B) = 0 ∧ volume (B \ A) = 0) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  obtain ⟨hS_meas, hS_sub, hS_disj, _⟩ := isUnitIntervalPartition_iff.mp hS
  obtain ⟨hC_meas, hC_sub, hC_disj, _⟩ :=
    isUnitIntervalPartition_iff.mp (isUnitIntervalPartition_contiguousPartition k σ)
  intro A B
  have hA_eq : A = Set.Ico 0 (((j : ℝ) + 1) / k) := biUnion_Iic_contiguousPartition_perm k σ j
  have hA_meas : MeasurableSet A := by rw [hA_eq]; exact measurableSet_Ico
  have hB_meas : MeasurableSet B := (Iic j).measurableSet_biUnion fun i _ ↦ hS_meas (σ i)
  have hA_sub : A ⊆ Set.Icc 0 1 := Set.iUnion₂_subset fun i _ ↦ hC_sub (σ i)
  have hB_sub : B ⊆ Set.Icc 0 1 := Set.iUnion₂_subset fun i _ ↦ hS_sub (σ i)
  have hC_disj_p : Set.PairwiseDisjoint (↑(Iic j) : Set (Fin k))
      (fun i ↦ contiguousPartition k σ (σ i)) := fun _ _ _ _ hij ↦ hC_disj (σ.injective.ne hij)
  have hS_disj_p : Set.PairwiseDisjoint (↑(Iic j) : Set (Fin k)) (fun i ↦ S (σ i)) :=
    fun _ _ _ _ hij ↦ hS_disj (σ.injective.ne hij)
  have hfin_Icc : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
  have hsum_A : (∑ i ≤ j, partitionIntegralVec ν (contiguousPartition k σ) (σ i)) =
      ∫ u in A, ν.quantile u :=
    (integral_biUnion_finset (Iic j) (fun i _ ↦ hC_meas (σ i)) hC_disj_p
      (fun i _ ↦ integrableOn_quantile_of_subset_Icc hint (hC_sub (σ i)))).symm
  have hsum_B : (∑ i ≤ j, partitionIntegralVec ν S (σ i)) = ∫ u in B, ν.quantile u :=
    (integral_biUnion_finset (Iic j) (fun i _ ↦ hS_meas (σ i)) hS_disj_p
      (fun i _ ↦ integrableOn_quantile_of_subset_Icc hint (hS_sub (σ i)))).symm
  have hvol_A : volume.real A = ∑ i ≤ j, (k : ℝ)⁻¹ := by
    rw [measureReal_biUnion_finset hC_disj_p (fun i _ ↦ hC_meas (σ i))
      (fun i _ ↦ ((measure_mono (hC_sub (σ i))).trans_lt hfin_Icc).ne)]
    exact sum_congr rfl fun i _ ↦ volume_real_contiguousPartition k σ (σ i)
  have hvol_B : volume.real B = ∑ i ≤ j, (k : ℝ)⁻¹ := by
    rw [measureReal_biUnion_finset hS_disj_p (fun i _ ↦ hS_meas (σ i))
      (fun i _ ↦ ((measure_mono (hS_sub (σ i))).trans_lt hfin_Icc).ne)]
    exact sum_congr rfl fun i _ ↦ hvol (σ i)
  obtain ⟨hvA, hiA⟩ := measureReal_and_setIntegral_inter_sdiff hint hA_meas hB_meas hA_sub
  obtain ⟨hvB, hiB⟩ := measureReal_and_setIntegral_inter_sdiff hint hB_meas hA_meas hB_sub
  rw [Set.inter_comm B A] at hvB hiB
  have hAB_vol : volume.real (A \ B) = volume.real (B \ A) := by linarith [hvol_A, hvol_B]
  rw [hsum_A, hsum_B]
  rcases Nat.lt_or_ge ((j : ℕ) + 1) k with hj_lt | hj_ge
  · let c : ℝ := ((j : ℝ) + 1) / k
    have hc : c ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by positivity) hk_pos, (div_lt_one hk_pos).mpr (by exact_mod_cast hj_lt)⟩
    obtain ⟨hub, hnull⟩ := setIntegral_quantile_ub_and_null hint (hA_meas.diff hB_meas)
      (Set.sdiff_subset.trans hA_sub) hc fun u hu ↦ by
        have huA : u ∈ A := hu.1.1; rw [hA_eq, Set.mem_Ico] at huA; exact huA.2
    have hlb := mul_le_setIntegral_quantile_of_lb hint (hB_meas.diff hA_meas)
      (Set.sdiff_subset.trans hB_sub) hc fun u hu ↦ by
        have huA : u ∉ A := hu.1.2; rw [hA_eq, Set.mem_Ico] at huA
        exact not_lt.mp fun hlt ↦ huA ⟨hu.2.1.le, hlt⟩
    have hAB_le_BA : ∫ u in A \ B, ν.quantile u ≤ ∫ u in B \ A, ν.quantile u :=
      hub.trans (hAB_vol ▸ hlb)
    refine ⟨by linarith [hiA, hiB, hAB_le_BA], fun hstrict heq_int ↦ ?_⟩
    have htight : ∫ u in A \ B, ν.quantile u = volume.real (A \ B) * ν.quantile c :=
      le_antisymm hub (hAB_vol.symm ▸ hlb.trans (by linarith [hiA, hiB, heq_int]))
    have hAB_null : volume (A \ B) = 0 := hnull hstrict htight
    exact ⟨hAB_null, volume_eq_zero_of_real_eq_zero_of_subset_Icc (Set.sdiff_subset.trans hB_sub)
      (by rw [← hAB_vol, measureReal_def, hAB_null, ENNReal.toReal_zero])⟩
  · have hc1 : ((j : ℝ) + 1) / k = 1 := by
      have hj_eq : (j : ℕ) + 1 = k := Nat.le_antisymm (Nat.succ_le_of_lt j.isLt) hj_ge
      rw [show ((j : ℝ) + 1) = k by exact_mod_cast hj_eq, div_self hk_pos.ne']
    have hBA_null : volume (B \ A) = 0 := measure_mono_null (t := {1}) (fun u hu ↦ by
      have huB := hB_sub hu.1; have huA := hu.2; rw [hA_eq, hc1, Set.mem_Ico] at huA
      exact Set.mem_singleton_iff.mpr (le_antisymm huB.2 (not_lt.mp fun h ↦ huA ⟨huB.1, h⟩)))
      Real.volume_singleton
    have hAB_null : volume (A \ B) = 0 :=
      volume_eq_zero_of_real_eq_zero_of_subset_Icc (Set.sdiff_subset.trans hA_sub)
        (by rw [hAB_vol, measureReal_def, hBA_null, ENNReal.toReal_zero])
    refine ⟨?_, fun _ _ ↦ ⟨hAB_null, hBA_null⟩⟩
    rw [hiA, hiB, setIntegral_measure_zero _ hAB_null, setIntegral_measure_zero _ hBA_null]

/-- Prefix-sum minimization by contiguous intervals along `σ` for any equal-measure
unit-interval partition `S`. -/
theorem sum_Iic_partitionIntegralVec_contiguousPartition_le (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hint : Integrable id ν) {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) {S : Fin k → Set ℝ} (hS : IsUnitIntervalPartition S)
    (hvol : ∀ i : Fin k, volume.real (S i) = (k : ℝ)⁻¹) (j : Fin k) :
    (∑ i ≤ j, partitionIntegralVec ν (contiguousPartition k σ) (σ i)) ≤
      ∑ i ≤ j, partitionIntegralVec ν S (σ i) :=
  (bathtub_diff_nonneg_and_null_of_eq ν hint σ hS hvol j).1

/-- Total-sum conservation: for any integrable probability measure `ν` and unit-interval
partition `S`, `∑ i, partitionIntegralVec ν S i = ∫ x, x ∂ν`. -/
theorem sum_partitionIntegralVec_eq_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable id ν) {k : ℕ} {S : Fin k → Set ℝ} (hS : IsUnitIntervalPartition S) :
    ∑ i : Fin k, partitionIntegralVec ν S i = ∫ x, x ∂ν := by
  obtain ⟨hS_meas, hS_sub, hS_disj, hS_null⟩ := isUnitIntervalPartition_iff.mp hS
  simp only [partitionIntegralVec_apply]
  have hsum : ∑ i : Fin k, ∫ u in S i, ν.quantile u = ∫ u in ⋃ i : Fin k, S i, ν.quantile u := by
    simpa using (integral_biUnion_finset (univ : Finset (Fin k)) (fun i _ ↦ hS_meas i)
      (fun _ _ _ _ hij ↦ hS_disj hij)
      (fun i _ ↦ integrableOn_quantile_of_subset_Icc hint (hS_sub i))).symm
  have hempty : (⋃ i : Fin k, S i) \ Set.Icc (0 : ℝ) 1 = ∅ :=
    Set.sdiff_eq_empty.mpr (Set.iUnion_subset hS_sub)
  have hae_Icc : (⋃ i : Fin k, S i) =ᵐ[volume] Set.Icc (0 : ℝ) 1 :=
    ae_eq_set.mpr ⟨by simp [hempty], hS_null⟩
  rw [hsum, setIntegral_congr_set hae_Icc, ← setIntegral_congr_set Ioo_ae_eq_Icc,
    Measure.setIntegral_quantile_eq_integral ν]

/-- For any integrable probability measure `ν`, permutation `σ`, and unit-interval partition `S`
with `k ≠ 0`, the total quantile integral over `contiguousPartition k σ` equals that over `S`. -/
theorem sum_partitionIntegralVec_contiguousPartition_eq (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hint : Integrable id ν) {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) {S : Fin k → Set ℝ} (hS : IsUnitIntervalPartition S) :
    ∑ i : Fin k, partitionIntegralVec ν (contiguousPartition k σ) (σ i) =
      ∑ i : Fin k, partitionIntegralVec ν S (σ i) := by
  rw [Equiv.sum_comp σ, Equiv.sum_comp σ,
    sum_partitionIntegralVec_eq_integral ν hint (isUnitIntervalPartition_contiguousPartition k σ),
    sum_partitionIntegralVec_eq_integral ν hint hS]

/-- Majorization of quantile-partition integrals: for any integrable probability measure `ν`,
permutation `σ`, and equal-measure unit-interval partition `S`, `partitionIntegralVec ν S` is
majorized by `partitionIntegralVec ν (contiguousPartition k σ)`. -/
theorem majorizedBy_partitionIntegralVec_contiguousPartition (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hint : Integrable id ν) {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) {S : Fin k → Set ℝ} (hS : IsUnitIntervalPartition S)
    (hvol : ∀ i : Fin k, volume.real (S i) = (k : ℝ)⁻¹) :
    TauCeti.MajorizedBy (partitionIntegralVec ν S)
      (partitionIntegralVec ν (contiguousPartition k σ)) := by
  rw [TauCeti.majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySupermajorizedBy_iff_forall_fin.mpr fun j ↦ ?_,
    by rw [sum_partitionIntegralVec_eq_integral ν hint hS,
      sum_partitionIntegralVec_eq_integral ν hint
        (isUnitIntervalPartition_contiguousPartition k σ)]⟩
  have hinc_y : TauCeti.incSort (partitionIntegralVec ν (contiguousPartition k σ)) =
      fun i ↦ partitionIntegralVec ν (contiguousPartition k σ) (σ i) := by
    rw [← TauCeti.incSort_comp_perm (partitionIntegralVec ν (contiguousPartition k σ)) σ]
    exact TauCeti.incSort_eq_self_of_monotone
      (monotone_partitionIntegralVec_contiguousPartition ν hint σ)
  let τ : Equiv.Perm (Fin k) := Tuple.sort (partitionIntegralVec ν S)
  have hτ_eq : ∀ i : Fin k, partitionIntegralVec ν (contiguousPartition k σ) (σ i) =
      partitionIntegralVec ν (contiguousPartition k τ) (τ i) := fun _ ↦ by
    simp only [partitionIntegralVec_apply, contiguousPartition_apply_perm]
  rw [hinc_y, TauCeti.incSort_def]; simp_rw [hτ_eq]
  exact sum_Iic_partitionIntegralVec_contiguousPartition_le ν hint τ hS hvol j

/-- Strict equality characterization: if `ν.quantile` is strictly increasing on `(0, 1)` and an
equal-measure unit-interval partition `S` has the same quantile-integral vector as
`contiguousPartition k σ`, then `S i =ᵐ[volume] contiguousPartition k σ i` for all `i : Fin k`. -/
theorem ae_eq_contiguousPartition_of_partitionIntegralVec_eq (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hint : Integrable id ν) {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) (hstrict : StrictMonoOn ν.quantile (Set.Ioo 0 1))
    {S : Fin k → Set ℝ} (hS : IsUnitIntervalPartition S)
    (hvol : ∀ i : Fin k, volume.real (S i) = (k : ℝ)⁻¹)
    (heq : partitionIntegralVec ν S = partitionIntegralVec ν (contiguousPartition k σ))
    (i : Fin k) : S i =ᵐ[volume] contiguousPartition k σ i := by
  obtain ⟨_, _, hS_disj, _⟩ := isUnitIntervalPartition_iff.mp hS
  obtain ⟨_, _, hC_disj, _⟩ :=
    isUnitIntervalPartition_iff.mp (isUnitIntervalPartition_contiguousPartition k σ)
  have hpref_ae : ∀ j : Fin k,
      (⋃ m ∈ Iic j, S (σ m)) =ᵐ[volume] ⋃ m ∈ Iic j, contiguousPartition k σ (σ m) := fun j ↦ by
    obtain ⟨hAB, hBA⟩ := (bathtub_diff_nonneg_and_null_of_eq ν hint σ hS hvol j).2 hstrict
      (by rw [heq])
    exact ae_eq_set.mpr ⟨hBA, hAB⟩
  suffices hperm : ∀ j : Fin k, S (σ j) =ᵐ[volume] contiguousPartition k σ (σ j) by
    simpa using hperm (σ.symm i)
  intro j
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
  · obtain rfl : j = 0 := Fin.ext hj0
    have hB0 : (⋃ m ∈ Iic (0 : Fin k), S (σ m)) = S (σ 0) := by ext; simp
    have hA0 : (⋃ m ∈ Iic (0 : Fin k), contiguousPartition k σ (σ m)) =
        contiguousPartition k σ (σ 0) := by ext; simp
    have h0 := hpref_ae 0; rwa [hB0, hA0] at h0
  · let j' : Fin k := ⟨(j : ℕ) - 1, by omega⟩
    have hdiff_eq : ∀ (T : Fin k → Set ℝ), Pairwise (Disjoint on T) →
        T (σ j) = (⋃ m ∈ Iic j, T (σ m)) \ (⋃ m ∈ Iic j', T (σ m)) := fun T hT_disj ↦ by
      ext u; simp only [Set.mem_sdiff, Set.mem_iUnion, mem_Iic, exists_prop]
      refine ⟨fun hu ↦ ⟨⟨j, le_rfl, hu⟩, fun ⟨m, hm, hum⟩ ↦ ?_⟩, fun ⟨⟨m, hm, hum⟩, hnot⟩ ↦ ?_⟩
      · have hmj : m ≠ j := fun h ↦ by
          subst m; have hm' : (j : ℕ) ≤ (j : ℕ) - 1 := Fin.le_def.mp hm; omega
        exact Set.disjoint_left.mp (hT_disj (σ.injective.ne hmj)) hum hu
      · exact (eq_or_lt_of_le hm).elim (fun h ↦ h ▸ hum) fun hlt ↦ False.elim
          (hnot ⟨m, Fin.le_def.mpr (by have : (m : ℕ) < (j : ℕ) := hlt; dsimp [j']; omega), hum⟩)
    rw [hdiff_eq S hS_disj, hdiff_eq (contiguousPartition k σ) hC_disj]
    exact (hpref_ae j).diff (hpref_ae j')

/-! ### 4. Discrete Generalized Inverse CDF -/

/-- Discrete generalized inverse CDF of `μ : Measure (Fin k)` (`k ≠ 0`), returning the least
`i : Fin k` with `u ≤ ∑ j ≤ i, μ.real {j}`, and `⟨k - 1, _⟩` when none exists. -/
noncomputable def discreteInvCDF {k : ℕ} [NeZero k] (μ : Measure (Fin k)) (u : ℝ) : Fin k :=
  if h : ∃ i : Fin k, u ≤ ∑ j ≤ i, μ.real {j} then
    Fin.find (fun i : Fin k ↦ u ≤ ∑ j ≤ i, μ.real {j}) h
  else ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩

theorem discreteInvCDF_def {k : ℕ} [NeZero k] (μ : Measure (Fin k)) :
    discreteInvCDF μ = fun u ↦ if h : ∃ i : Fin k, u ≤ ∑ j ≤ i, μ.real {j} then
      Fin.find (fun i : Fin k ↦ u ≤ ∑ j ≤ i, μ.real {j}) h
    else ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := by ext u; rw [discreteInvCDF]

theorem discreteInvCDF_apply {k : ℕ} [NeZero k] (μ : Measure (Fin k)) (u : ℝ) :
    discreteInvCDF μ u = if h : ∃ i : Fin k, u ≤ ∑ j ≤ i, μ.real {j} then
      Fin.find (fun i : Fin k ↦ u ≤ ∑ j ≤ i, μ.real {j}) h
    else ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := by rw [discreteInvCDF_def]

private lemma monotone_sum_Iic_measureReal {k : ℕ} (μ : Measure (Fin k)) :
    Monotone (fun i : Fin k ↦ ∑ j ≤ i, μ.real {j}) := fun _ _ hi ↦
  sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hi) fun _ _ _ ↦ measureReal_nonneg

private lemma measureReal_Iic_eq_sum {k : ℕ} (μ : Measure (Fin k)) [IsFiniteMeasure μ]
    (r : Fin k) : μ.real (↑(Iic r) : Set (Fin k)) = ∑ j ≤ r, μ.real {j} := by
  have hbi := measureReal_biUnion_finset (μ := μ) (s := Iic r)
    (f := fun j : Fin k ↦ ({j} : Set (Fin k)))
    (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun j _ ↦ MeasurableSet.singleton j)
  have hunion : (⋃ j ∈ Iic r, ({j} : Set (Fin k))) = (↑(Iic r) : Set (Fin k)) := by ext; simp
  rwa [hunion] at hbi

/-- Sublevel characterization of `discreteInvCDF μ u` at indices strictly below `k - 1`. -/
theorem discreteInvCDF_le_iff_of_lt_last {k : ℕ} [NeZero k] (μ : Measure (Fin k))
    {i : Fin k} (hi : (i : ℕ) + 1 < k) (u : ℝ) :
    discreteInvCDF μ u ≤ i ↔ u ≤ ∑ j ≤ i, μ.real {j} := by
  rw [discreteInvCDF_apply]; split_ifs with h
  · rw [Fin.find_le_iff]
    exact ⟨fun ⟨m, hmi, hm⟩ ↦ hm.trans (monotone_sum_Iic_measureReal μ hmi),
      fun hu ↦ ⟨i, le_rfl, hu⟩⟩
  · exact ⟨fun hle ↦ absurd (Fin.le_def.mp hle) (not_le_of_gt (by omega : (i : ℕ) < k - 1)),
      fun hu ↦ absurd ⟨i, hu⟩ h⟩

/-- Sublevel characterization of `discreteInvCDF μ u` for a probability measure `μ` and `u ≤ 1`. -/
theorem discreteInvCDF_le_iff {k : ℕ} [NeZero k] (μ : Measure (Fin k))
    [IsProbabilityMeasure μ] {u : ℝ} (hu : u ≤ 1) (i : Fin k) :
    discreteInvCDF μ u ≤ i ↔ u ≤ ∑ j ≤ i, μ.real {j} := by
  let i_last : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
  have hsum_last : ∑ j ≤ i_last, μ.real {j} = 1 := by
    rw [← measureReal_Iic_eq_sum μ i_last]
    have huniv : (↑(Iic i_last) : Set (Fin k)) = Set.univ := by
      ext j; simp [i_last, Fin.le_def, Nat.le_sub_one_of_lt j.isLt]
    rw [huniv, probReal_univ]
  have hex : ∃ m : Fin k, u ≤ ∑ j ≤ m, μ.real {j} := ⟨i_last, hsum_last ▸ hu⟩
  rw [discreteInvCDF_apply]; split_ifs; rw [Fin.find_le_iff]
  exact ⟨fun ⟨m, hmi, hm⟩ ↦ hm.trans (monotone_sum_Iic_measureReal μ hmi),
    fun hle ↦ ⟨i, le_rfl, hle⟩⟩

/-- For every `μ : Measure (Fin k)` (`k ≠ 0`), `discreteInvCDF μ : ℝ → Fin k` is measurable. -/
theorem measurable_discreteInvCDF {k : ℕ} [NeZero k] (μ : Measure (Fin k)) :
    Measurable (discreteInvCDF μ) := by
  have hsub : ∀ i : Fin k, MeasurableSet {u : ℝ | discreteInvCDF μ u ≤ i} := fun i ↦ by
    rcases Nat.lt_or_ge ((i : ℕ) + 1) k with hi_lt | hi_ge
    · rw [show {u : ℝ | discreteInvCDF μ u ≤ i} = {u : ℝ | u ≤ ∑ j ≤ i, μ.real {j}} from
        Set.ext fun u ↦ by
          simp only [Set.mem_ofPred_eq]; exact discreteInvCDF_le_iff_of_lt_last μ hi_lt u]
      exact measurableSet_Iic
    · rw [show {u : ℝ | discreteInvCDF μ u ≤ i} = Set.univ from Set.ext fun u ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact Fin.le_def.mpr (by have := (discreteInvCDF μ u).isLt; omega)]
      exact MeasurableSet.univ
  have hlev : ∀ i : Fin k, MeasurableSet {u : ℝ | discreteInvCDF μ u = i} := fun i ↦ by
    have hset : {u : ℝ | discreteInvCDF μ u = i} =
        {u : ℝ | discreteInvCDF μ u ≤ i} \ ⋃ j < i, {u : ℝ | discreteInvCDF μ u ≤ j} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, exists_prop,
        not_exists, not_and]
      exact ⟨fun h ↦ ⟨h.le, fun _ hj hle ↦ not_lt_of_ge hle (h ▸ hj)⟩,
        fun ⟨hle, hnot⟩ ↦ eq_of_le_of_not_lt hle fun hlt ↦ hnot _ hlt le_rfl⟩
    rw [hset]; exact (hsub i).diff ((Set.toFinite _).measurableSet_biUnion fun j _ ↦ hsub j)
  intro s _
  rw [show discreteInvCDF μ ⁻¹' s = ⋃ i ∈ s, {u : ℝ | discreteInvCDF μ u = i} by ext; simp]
  exact s.toFinite.measurableSet_biUnion fun i _ ↦ hlev i

private lemma sum_Iic_uniformOn_univ_real_singleton {k : ℕ} (i : Fin k) :
    ∑ j ≤ i, (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))).real {j} =
      ((i : ℝ) + 1) / k := by
  have h1 : ∀ m : Fin k,
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))).real {m} = (k : ℝ)⁻¹ := fun m ↦ by
    rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
      Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  simp_rw [h1]; rw [sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    div_eq_mul_inv]

/-- Under the uniform distribution on `Fin k`, `discreteInvCDF` maps every `u` in
`(i / k, (i + 1) / k]` to `i`. -/
theorem discreteInvCDF_uniformOn_of_mem_Ioc {k : ℕ} [NeZero k] (i : Fin k) {u : ℝ}
    (hu : u ∈ Set.Ioc ((i : ℝ) / k) (((i : ℝ) + 1) / k)) :
    discreteInvCDF (ProbabilityTheory.uniformOn Set.univ) u = i := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let unif : Measure (Fin k) := ProbabilityTheory.uniformOn Set.univ
  have hu1 : u ≤ 1 :=
    hu.2.trans ((div_le_one hk_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt))
  have hle : discreteInvCDF unif u ≤ i := by
    rw [discreteInvCDF_le_iff unif hu1 i, sum_Iic_uniformOn_univ_real_singleton]; exact hu.2
  refine eq_of_le_of_not_lt hle fun hlt ↦ ?_
  have hm_le := (discreteInvCDF_le_iff unif hu1 (discreteInvCDF unif u)).mp le_rfl
  rw [sum_Iic_uniformOn_univ_real_singleton] at hm_le
  linarith [hu.1, hm_le.trans (div_le_div_of_nonneg_right
    (show ((discreteInvCDF unif u : Fin k) : ℝ) + 1 ≤ i by exact_mod_cast Nat.succ_le_of_lt hlt)
    hk_pos.le)]

/-- The uniform probability measure on `Fin k` is invariant under every permutation `σ`. -/
theorem map_perm_uniformOn_univ {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))).map σ =
      ProbabilityTheory.uniformOn Set.univ := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton j),
    show σ ⁻¹' ({j} : Set (Fin k)) = {σ.symm j} by ext; simp [σ.eq_symm_apply],
    ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton, Measure.count_singleton]

/-- On `[0, 1]`, the level set where `u ↦ σ (discreteInvCDF ((uniformOn Set.univ).map σ.symm) u)`
equals `j` agrees almost everywhere under Lebesgue measure with `contiguousPartition k σ j`. -/
theorem setOf_perm_discreteInvCDF_uniformOn_ae_eq_contiguousPartition (k : ℕ) [NeZero k]
    (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    {u ∈ Set.Icc (0 : ℝ) 1 |
        σ (discreteInvCDF ((ProbabilityTheory.uniformOn Set.univ).map σ.symm) u) = j}
      =ᵐ[volume] contiguousPartition k σ j := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [map_perm_uniformOn_univ σ.symm]
  set i : Fin k := σ.symm j
  rw [show {u ∈ Set.Icc (0 : ℝ) 1 |
      σ (discreteInvCDF (ProbabilityTheory.uniformOn Set.univ) u) = j} =
      {u ∈ Set.Icc (0 : ℝ) 1 | discreteInvCDF (ProbabilityTheory.uniformOn Set.univ) u = i} by
    ext; simp [i, ← σ.eq_symm_apply], contiguousPartition_apply]
  let L := {u ∈ Set.Icc (0 : ℝ) 1 | discreteInvCDF (ProbabilityTheory.uniformOn Set.univ) u = i}
  let I := Set.Ioo ((i : ℝ) / k) (((i : ℝ) + 1) / k)
  refine (ae_eq_set.mpr ⟨?_, ?_⟩).trans Ioo_ae_eq_Ico
  · have hsub : L \ I ⊆ ({0, (i : ℝ) / k, ((i : ℝ) + 1) / k} : Set ℝ) := by
      intro u ⟨⟨⟨hu0, hu1⟩, hui⟩, hu_notI⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases le_or_gt u ((i : ℝ) / k) with hle | hgt
      · rcases hle.eq_or_lt with rfl | hlt
        · exact Or.inr (Or.inl rfl)
        · rcases hu0.eq_or_lt with rfl | hu_pos
          · exact Or.inl rfl
          · exfalso
            have hi_pos : 0 < (i : ℕ) := by
              have hmul := (lt_div_iff₀ hk_pos).mp (hu_pos.trans hlt)
              rw [zero_mul] at hmul; exact Nat.cast_pos.mp hmul
            let m : Fin k := ⟨(i : ℕ) - 1, by omega⟩
            have hm_le : discreteInvCDF (ProbabilityTheory.uniformOn Set.univ) u ≤ m := by
              rw [discreteInvCDF_le_iff (ProbabilityTheory.uniformOn Set.univ) hu1 m,
                sum_Iic_uniformOn_univ_real_singleton,
                show ((m : ℝ) + 1) / k = (i : ℝ) / k by
                  congr 1; exact_mod_cast Nat.sub_add_cancel hi_pos]
              exact hlt.le
            exact absurd hui (hm_le.trans_lt (Fin.lt_def.mpr (by dsimp [m]; omega))).ne
      · rcases (not_lt.mp fun hlt ↦ hu_notI ⟨hgt, hlt⟩).eq_or_lt with rfl | hgt'
        · exact Or.inr (Or.inr rfl)
        · have hle_i := (discreteInvCDF_le_iff (ProbabilityTheory.uniformOn Set.univ) hu1 i).mp
            hui.le
          rw [sum_Iic_uniformOn_univ_real_singleton] at hle_i; linarith
    exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume)
  · have hempty : I \ L = ∅ := Set.sdiff_eq_empty.mpr fun u hu ↦
      ⟨⟨(div_nonneg (Nat.cast_nonneg _) hk_pos.le).trans hu.1.le,
        hu.2.le.trans ((div_le_one hk_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt))⟩,
        discreteInvCDF_uniformOn_of_mem_Ioc i ⟨hu.1, hu.2.le⟩⟩
    change volume (I \ L) = 0
    rw [hempty, measure_empty]

/-- On `volume.restrict (Set.Icc 0 1)`, the preimage `{u | σ (discreteInvCDF ((uniformOn
Set.univ).map σ.symm) u) = j}` agrees almost everywhere with `contiguousPartition k σ j`. -/
theorem preimage_perm_discreteInvCDF_uniformOn_ae_eq_contiguousPartition (k : ℕ) [NeZero k]
    (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    ({u : ℝ | σ (discreteInvCDF ((ProbabilityTheory.uniformOn Set.univ).map σ.symm) u) = j} :
        Set ℝ) =ᵐ[volume.restrict (Set.Icc 0 1)] contiguousPartition k σ j := by
  let P := {u : ℝ | σ (discreteInvCDF ((ProbabilityTheory.uniformOn Set.univ).map σ.symm) u) = j}
  let L := {u ∈ Set.Icc (0 : ℝ) 1 |
    σ (discreteInvCDF ((ProbabilityTheory.uniformOn Set.univ).map σ.symm) u) = j}
  obtain ⟨h₁, h₂⟩ := ae_eq_set.mp
    (setOf_perm_discreteInvCDF_uniformOn_ae_eq_contiguousPartition k σ j)
  refine ae_eq_set.mpr ⟨?_, ?_⟩ <;> rw [Measure.restrict_apply' measurableSet_Icc]
  · have hs₁ : (P \ contiguousPartition k σ j) ∩ Set.Icc 0 1 ⊆ L \ contiguousPartition k σ j :=
      fun _ ⟨⟨huP, huC⟩, huI⟩ ↦ ⟨⟨huI, huP⟩, huC⟩
    exact measure_mono_null hs₁ h₁
  · have hs₂ : (contiguousPartition k σ j \ P) ∩ Set.Icc 0 1 ⊆ contiguousPartition k σ j \ L :=
      fun _ ⟨⟨huC, huP⟩, _⟩ ↦ ⟨huC, fun h ↦ huP h.2⟩
    exact measure_mono_null hs₂ h₂

/-- Quantile bridge for discrete probability measures: for any probability measure `μ` on `Fin k`
(`k ≠ 0`) and `u ∈ (0, 1]`, `discreteInvCDF μ u` cast to `ℝ` equals the quantile of
`μ.map (fun i : Fin k ↦ (i : ℝ))` at level `u`. -/
theorem coe_discreteInvCDF_eq_quantile_map {k : ℕ} [NeZero k] (μ : Measure (Fin k))
    [IsProbabilityMeasure μ] {u : ℝ} (hu : u ∈ Set.Ioc 0 1) :
    ((discreteInvCDF μ u : Fin k) : ℝ) = (μ.map (fun i : Fin k ↦ (i : ℝ))).quantile u := by
  set m : Fin k := discreteInvCDF μ u
  have hset : {x : ℝ | u ≤ cdf (μ.map (fun i : Fin k ↦ (i : ℝ))) x} = Set.Ici (m : ℝ) := by
    ext x
    rw [Set.mem_ofPred_eq, Measure.cdf_map μ (fun i : Fin k ↦ (i : ℝ))
      Measurable.of_discrete.aemeasurable x, Set.mem_Ici]
    refine ⟨fun hux ↦ ?_, fun hmx ↦ ?_⟩
    · by_contra! hlt
      rcases Nat.eq_zero_or_pos (m : ℕ) with hm0 | hm_pos
      · have hempty : ((fun i : Fin k ↦ (i : ℝ)) ⁻¹' Set.Iic x) = ∅ := by
          ext i; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
            not_le]
          exact hlt.trans_le ((show (m : ℝ) = 0 by exact_mod_cast hm0) ▸ Nat.cast_nonneg (i : ℕ))
        rw [hempty, measureReal_empty] at hux; linarith [hu.1]
      · let m' : Fin k := ⟨(m : ℕ) - 1, by omega⟩
        have hsub : ((fun i : Fin k ↦ (i : ℝ)) ⁻¹' Set.Iic x) ⊆ (↑(Iic m') : Set (Fin k)) := by
          intro i hi
          have hi_lt : (i : ℕ) < (m : ℕ) := Nat.cast_lt.mp ((show (i : ℝ) ≤ x from hi).trans_lt hlt)
          exact mem_coe.mpr (mem_Iic.mpr (Fin.le_def.mpr (by dsimp [m']; omega)))
        have hm_le_m' : m ≤ m' := (discreteInvCDF_le_iff μ hu.2 m').mpr
          (hux.trans ((measureReal_mono hsub).trans_eq (measureReal_Iic_eq_sum μ m')))
        exact not_lt_of_ge hm_le_m' (Fin.lt_def.mpr (by dsimp [m']; omega))
    · have hsub : (↑(Iic m) : Set (Fin k)) ⊆ (fun i : Fin k ↦ (i : ℝ)) ⁻¹' Set.Iic x :=
        fun i hi ↦ (Nat.cast_le.mpr (Fin.le_def.mp (mem_Iic.mp (mem_coe.mp hi)))).trans hmx
      exact ((discreteInvCDF_le_iff μ hu.2 m).mp le_rfl).trans
        ((measureReal_Iic_eq_sum μ m).symm.trans_le (measureReal_mono hsub))
  rw [Measure.quantile_def, hset, csInf_Ici]

end Papers.arxiv_2606_09698
