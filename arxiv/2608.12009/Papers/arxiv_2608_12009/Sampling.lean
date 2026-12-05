/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhan Jin, Shengze Xu, Binghui Xie,
   Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng, "Adaptive Bregman Proximal Stochastic
   Gradient with a Stabilized Barzilai--Borwein Step Size", arXiv:2608.12009,
   https://arxiv.org/abs/2608.12009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BarzilaiBorwein
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.PopulationSampling.Finite
public import Papers.arxiv_2608_12009.Basic

import Mathlib.Data.Nat.Choose.Basic

/-!
# Mediant Stabilization, Safeguarded Step Sizes, and Without-Replacement Sampling Filtration

Formalizes the mediant and stabilized Barzilai--Borwein step-size machinery together with the
finite-horizon uniform without-replacement mini-batch probability space, filtration, and
conditional expectation API for *Adaptive Bregman Proximal Stochastic Gradient with a Stabilized
Barzilai--Borwein Step Size* (`arXiv:2608.12009`).

## Main declarations

- Mediant & Barzilai--Borwein rules: `mediant_eq_weighted_avg`, `mediant_le_max`,
  `bbCandidate`, `bbCandidate_pos`, `bbCandidate_le_inv_mul_inv`, `clipInterval`,
  `clipInterval_mem_Icc`, `safeguardStep`, `safeguardStep_mem_Icc`, `le_safeguardStep`,
  `stepSchedule`, `stepSchedule_mem_Icc`, `stepSchedule_mono`.
- Without-replacement mini-batch sampling: `BatchIdx`, `fintype_card_batchIdx`, `nonempty_batchIdx`,
  `card_filter_mem_batchIdx`, `card_filter_pair_mem_batchIdx`, `batchMeasure`,
  `batchMeasure_eq_map_sampleWithoutReplacement`, `uniform_batch_sum_avg`.
- Finite-horizon product space, filtration, and conditional expectation: `BatchSeq`,
  `batchSeqMeasure`, `isProbabilityMeasure_batchSeqMeasure`, `integral_batchSeqMeasure_eq_avg`,
  `batchFiltration`, `stronglyMeasurable_of_prefix`, `condExp_batchSeqMeasure_of_le`.

## Source correspondence

- `sections/02_algorithm.tex` (`\eqref{BBmethods}`, lines 5–15): deterministic BB1/BB2 rules
  via `Optimization.bbStepLong` and `Optimization.bbStepShort`.
- `sections/02_algorithm.tex` (`\eqref{stableBB}`, `\eqref{clippedBB}`, lines 50–93): mediant
  weighted-average identity, boundedness by `1 / (α * θ)`, clipping, and monotone safeguard.
- `sections/03_theory.tex` (, line 11; lines 46–54; Assumption `assump` Item 3):
  filtration `\mathcal{F}_k`, safeguarded step-size invariants, and uniform without-replacement
  sampling.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2608_12009

/-! ### Mediant identities and stabilized Barzilai--Borwein safeguard -/

section MediantAndBB

/-- **Mediant weighted-average identity** (`sections/02_algorithm.tex:50-55`):
for nonzero denominators `b_i` with nonzero sum, `(∑ i ∈ s, a i) / (∑ i ∈ s, b i)` equals the
denominator-weighted average `∑ i ∈ s, (b i / ∑ j ∈ s, b j) * (a i / b i)`. -/
theorem mediant_eq_weighted_avg {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hb : ∀ i ∈ s, b i ≠ 0) (hsum : ∑ j ∈ s, b j ≠ 0) :
    (∑ i ∈ s, a i) / (∑ i ∈ s, b i) =
      ∑ i ∈ s, (b i / ∑ j ∈ s, b j) * (a i / b i) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hbi : b i ≠ 0 := hb i hi
  field_simp [hbi, hsum]

/-- If every component ratio `a i / b i ≤ M` with positive denominators `b i > 0` on a nonempty
finset `s`, then the mediant `(∑ i ∈ s, a i) / (∑ i ∈ s, b i) ≤ M`. -/
theorem mediant_le_max {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ}
    (hb : ∀ i ∈ s, 0 < b i) {M : ℝ} (hM : ∀ i ∈ s, a i / b i ≤ M) :
    (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ≤ M := by
  have hsum_pos : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  rw [div_le_iff₀ hsum_pos, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ (div_le_iff₀ (hb i hi)).mp (hM i hi)

/-- In any real inner product space, the deterministic BB1 step `Optimization.bbStepLong`
minimizes `‖α⁻¹ • s - y‖ ^ 2` and BB2 `Optimization.bbStepShort` minimizes `‖α • y - s‖ ^ 2`
(`\eqref{BBmethods}`). -/
theorem bb_residual_optimality {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s y : H) (α : ℝ) :
    ‖(1 / Optimization.bbStepLong s y) • s - y‖ ^ 2 ≤ ‖(1 / α) • s - y‖ ^ 2 ∧
      ‖Optimization.bbStepShort s y • y - s‖ ^ 2 ≤ ‖α • y - s‖ ^ 2 :=
  ⟨Optimization.bbStepLong_minimizes_secant s y α,
    Optimization.bbStepShort_minimizes_invSecant s y α⟩

/-- Raw stabilized Barzilai--Borwein candidate (`\eqref{stableBB}`, `sections/02_algorithm.tex`):
`if 0 < ξ then (1 / α) * (ξ / (δ + θ * ξ)) else ηPrev`. -/
def bbCandidate (α θ ηPrev ξ δ : ℝ) : ℝ :=
  if 0 < ξ then (1 / α) * (ξ / (δ + θ * ξ)) else ηPrev

/-- Definitional unfolding of `bbCandidate`. -/
theorem bbCandidate_def (α θ ηPrev ξ δ : ℝ) :
    bbCandidate α θ ηPrev ξ δ =
      if 0 < ξ then (1 / α) * (ξ / (δ + θ * ξ)) else ηPrev :=
  (rfl)

/-- When `0 < ξ` and `0 < α, 0 < θ, 0 ≤ δ`, the raw candidate `bbCandidate` is strictly positive. -/
theorem bbCandidate_pos {α θ ηPrev ξ δ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hδ : 0 ≤ δ)
    (hξ : 0 < ξ) :
    0 < bbCandidate α θ ηPrev ξ δ := by
  simp only [bbCandidate_def, hξ, ↓reduceIte]
  positivity

/-- When `0 < ξ`, `0 < α`, `0 < θ`, and `0 ≤ δ`, the buffer `θ` bounds the raw candidate above by
`(α * θ)⁻¹` (`sections/02_algorithm.tex:79`). -/
theorem bbCandidate_le_inv_mul_inv_of_pos {α θ ηPrev ξ δ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (hδ : 0 ≤ δ) (hξ : 0 < ξ) :
    bbCandidate α θ ηPrev ξ δ ≤ (α * θ)⁻¹ := by
  simp only [bbCandidate_def, hξ, ↓reduceIte, one_div]
  have hden : θ * ξ ≤ δ + θ * ξ := le_add_of_nonneg_left hδ
  have hdiv : ξ / (δ + θ * ξ) ≤ ξ / (θ * ξ) :=
    div_le_div_of_nonneg_left hξ.le (mul_pos hθ hξ) hden
  have hmul : α⁻¹ * (ξ / (δ + θ * ξ)) ≤ α⁻¹ * (ξ / (θ * ξ)) :=
    mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hα.le)
  refine hmul.trans_eq ?_
  field_simp [hα.ne', hθ.ne', hξ.ne']

/-- Boundedness `bbCandidate α θ ηPrev ξ δ ≤ (α * θ)⁻¹` holds whenever `ηPrev ≤ (α * θ)⁻¹`. -/
theorem bbCandidate_le_inv_mul_inv {α θ ηPrev ξ δ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hδ : 0 ≤ δ)
    (hprev : ηPrev ≤ (α * θ)⁻¹) :
    bbCandidate α θ ηPrev ξ δ ≤ (α * θ)⁻¹ := by
  by_cases hξ : 0 < ξ
  · exact bbCandidate_le_inv_mul_inv_of_pos hα hθ hδ hξ
  · simp only [bbCandidate_def, hξ, ↓reduceIte]
    exact hprev

/-- Interval clipping map `clip_{[lo, hi]}(x) := min hi (max lo x)` (`\eqref{clippedBB}`). -/
def clipInterval (lo hi x : ℝ) : ℝ :=
  min hi (max lo x)

/-- Definitional unfolding of `clipInterval`. -/
theorem clipInterval_def (lo hi x : ℝ) :
    clipInterval lo hi x = min hi (max lo x) :=
  (rfl)

/-- Clipping always lands in `Set.Icc lo hi` whenever `lo ≤ hi`. -/
theorem clipInterval_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    clipInterval lo hi x ∈ Set.Icc lo hi :=
  ⟨le_min h (le_max_left lo x), min_le_left hi _⟩

/-- Monotone safeguarded step-size update (`sections/02_algorithm.tex:90`):
`max ηPrev (clipInterval ηMin ηMax (bbCandidate α θ ηPrev ξ δ))`. -/
def safeguardStep (ηMin ηMax α θ ηPrev ξ δ : ℝ) : ℝ :=
  max ηPrev (clipInterval ηMin ηMax (bbCandidate α θ ηPrev ξ δ))

/-- Definitional unfolding of `safeguardStep`. -/
theorem safeguardStep_def (ηMin ηMax α θ ηPrev ξ δ : ℝ) :
    safeguardStep ηMin ηMax α θ ηPrev ξ δ =
      max ηPrev (clipInterval ηMin ηMax (bbCandidate α θ ηPrev ξ δ)) :=
  (rfl)

/-- `safeguardStep` preserves membership in `Set.Icc ηMin ηMax`. -/
theorem safeguardStep_mem_Icc {ηMin ηMax α θ ηPrev ξ δ : ℝ} (hMinMax : ηMin ≤ ηMax)
    (hprev : ηPrev ∈ Set.Icc ηMin ηMax) :
    safeguardStep ηMin ηMax α θ ηPrev ξ δ ∈ Set.Icc ηMin ηMax := by
  have hclip := clipInterval_mem_Icc hMinMax (bbCandidate α θ ηPrev ξ δ)
  rw [safeguardStep_def]
  exact ⟨le_max_of_le_left hprev.1, max_le hprev.2 hclip.2⟩

/-- `safeguardStep` is nondecreasing relative to `ηPrev`. -/
theorem le_safeguardStep (ηMin ηMax α θ ηPrev ξ δ : ℝ) :
    ηPrev ≤ safeguardStep ηMin ηMax α θ ηPrev ξ δ :=
  le_max_left _ _

/-- Generic safeguarded step-size schedule driven by refresh period `m` and accumulator sequences
`ξ, δ : ℕ → ℝ` (`sections/02_algorithm.tex:114-127`). -/
def stepSchedule (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ξ δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => η₀
  | k + 1 =>
    let ηPrev := stepSchedule η₀ ηMin ηMax α θ m ξ δ k
    if (k + 1) % m = 0 then safeguardStep ηMin ηMax α θ ηPrev (ξ (k + 1)) (δ (k + 1)) else ηPrev

/-- At step `0`, `stepSchedule` equals `η₀`. -/
@[simp]
theorem stepSchedule_zero (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ξ δ : ℕ → ℝ) :
    stepSchedule η₀ ηMin ηMax α θ m ξ δ 0 = η₀ :=
  (rfl)

/-- Step recurrence for `stepSchedule` at `k + 1`. -/
theorem stepSchedule_succ (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ξ δ : ℕ → ℝ) (k : ℕ) :
    stepSchedule η₀ ηMin ηMax α θ m ξ δ (k + 1) =
      if (k + 1) % m = 0 then
        safeguardStep ηMin ηMax α θ (stepSchedule η₀ ηMin ηMax α θ m ξ δ k)
          (ξ (k + 1)) (δ (k + 1))
      else
        stepSchedule η₀ ηMin ηMax α θ m ξ δ k :=
  (rfl)

/-- Every iterate of `stepSchedule` remains inside `Set.Icc ηMin ηMax` when `η₀ ∈ Set.Icc ηMin ηMax`
(`sections/03_theory.tex:49`). -/
theorem stepSchedule_mem_Icc {η₀ ηMin ηMax α θ : ℝ} (m : ℕ) (ξ δ : ℕ → ℝ)
    (h0 : η₀ ∈ Set.Icc ηMin ηMax) (k : ℕ) :
    stepSchedule η₀ ηMin ηMax α θ m ξ δ k ∈ Set.Icc ηMin ηMax := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [stepSchedule_succ]
    split_ifs
    · exact safeguardStep_mem_Icc (h0.1.trans h0.2) ih
    · exact ih

/-- `stepSchedule` is monotone nondecreasing (`sections/03_theory.tex:51`). -/
theorem stepSchedule_mono (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ξ δ : ℕ → ℝ) :
    Monotone (stepSchedule η₀ ηMin ηMax α θ m ξ δ) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [stepSchedule_succ]
  split_ifs
  · exact le_safeguardStep _ _ _ _ _ _ _
  · exact le_rfl

end MediantAndBB

/-! ### Uniform without-replacement mini-batches -/

section BatchSampling

/-- A mini-batch of size `b` chosen without replacement from `Fin n`. -/
@[ext]
structure BatchIdx (n b : ℕ) : Type where
  /-- The underlying `Finset` of component indices. -/
  val : Finset (Fin n)
  /-- Exact batch cardinality constraint. -/
  card_eq : val.card = b

instance (n b : ℕ) : DecidableEq (BatchIdx n b) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) (BatchIdx.ext_iff.symm)

private def batchIdxEquivPowersetCard' (n b : ℕ) :
    BatchIdx n b ≃ (Finset.univ : Finset (Fin n)).powersetCard b where
  toFun B := ⟨B.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.card_eq⟩⟩
  invFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
  left_inv _ := BatchIdx.ext rfl
  right_inv _ := Subtype.ext rfl

instance (n b : ℕ) : Fintype (BatchIdx n b) :=
  Fintype.ofEquiv ((Finset.univ : Finset (Fin n)).powersetCard b)
    { toFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      invFun := fun B ↦ ⟨B.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.card_eq⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ BatchIdx.ext rfl }

instance (n b : ℕ) : MeasurableSpace (BatchIdx n b) := ⊤

instance (n b : ℕ) : MeasurableSingletonClass (BatchIdx n b) := ⟨fun _ ↦ trivial⟩

/-- Exact cardinality `Fintype.card (BatchIdx n b) = n.choose b`. -/
@[simp]
theorem fintype_card_batchIdx (n b : ℕ) : Fintype.card (BatchIdx n b) = n.choose b := by
  rw [Fintype.card_congr (batchIdxEquivPowersetCard' n b), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Whenever `b ≤ n`, `BatchIdx n b` is nonempty. -/
theorem nonempty_batchIdx {n b : ℕ} (hbn : b ≤ n) : Nonempty (BatchIdx n b) :=
  ⟨⟨Finset.univ.image (Fin.castLE hbn), by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hbn), Finset.card_univ,
      Fintype.card_fin]⟩⟩

private def permBatchEquiv {n b : ℕ} (σ : Equiv.Perm (Fin n)) : BatchIdx n b ≃ BatchIdx n b where
  toFun B := ⟨B.val.map σ.toEmbedding, by simp [B.card_eq]⟩
  invFun B := ⟨B.val.map σ.symm.toEmbedding, by simp [B.card_eq]⟩
  left_inv B := BatchIdx.ext (by ext i; simp)
  right_inv B := BatchIdx.ext (by ext i; simp)

@[simp]
private lemma mem_permBatchEquiv_val {n b : ℕ} (σ : Equiv.Perm (Fin n)) (B : BatchIdx n b)
    (i : Fin n) :
    i ∈ (permBatchEquiv σ B).val ↔ σ.symm i ∈ B.val := by
  change i ∈ B.val.map σ.toEmbedding ↔ σ.symm i ∈ B.val
  simp

private lemma card_filter_mem_eq {n b : ℕ} (i j : Fin n) :
    (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val)).card =
      (Finset.univ.filter (fun B : BatchIdx n b ↦ j ∈ B.val)).card := by
  refine Finset.card_bij (fun B _ ↦ permBatchEquiv (Equiv.swap i j) B) ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    simpa [Equiv.swap_apply_right] using hB
  · intro B₁ _ B₂ _ h
    exact (permBatchEquiv (Equiv.swap i j)).injective h
  · intro B hB
    refine ⟨permBatchEquiv (Equiv.swap i j) B, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      simpa [Equiv.swap_apply_left] using hB
    · ext k
      simp

/-- **Single-index inclusion count**: `n * #{B : BatchIdx n b | i ∈ B.val} = b * card`. -/
theorem card_filter_mem_batchIdx {n b : ℕ} (i : Fin n) :
    n * (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val)).card =
      b * Fintype.card (BatchIdx n b) := by
  classical
  have hconst : n * (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val)).card =
      ∑ k : Fin n, (Finset.univ.filter (fun B : BatchIdx n b ↦ k ∈ B.val)).card := by
    rw [Finset.sum_congr rfl fun k _ ↦ (card_filter_mem_eq i k).symm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hconst]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hrow : ∀ B : BatchIdx n b, (∑ k : Fin n, if k ∈ B.val then 1 else 0) = b := by
    intro B
    rw [← Finset.card_filter]
    convert B.card_eq
    ext k
    simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma card_filter_pair_swap_right {n b : ℕ} {i j₁ j₂ : Fin n} (h₁ : j₁ ≠ i)
    (h₂ : j₂ ≠ i) :
    (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j₁ ∈ B.val)).card =
      (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j₂ ∈ B.val)).card := by
  refine Finset.card_bij (fun B _ ↦ permBatchEquiv (Equiv.swap j₁ j₂) B) ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    rw [mem_permBatchEquiv_val, mem_permBatchEquiv_val, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne h₁.symm h₂.symm, Equiv.swap_apply_right]
    exact hB
  · intro B₁ _ B₂ _ h
    exact (permBatchEquiv (Equiv.swap j₁ j₂)).injective h
  · intro B hB
    refine ⟨permBatchEquiv (Equiv.swap j₁ j₂) B, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      rw [mem_permBatchEquiv_val, mem_permBatchEquiv_val, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne h₁.symm h₂.symm, Equiv.swap_apply_left]
      exact hB
    · ext k
      simp

private lemma card_filter_pair_comm {n b : ℕ} (i j : Fin n) :
    (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j ∈ B.val)).card =
      (Finset.univ.filter (fun B : BatchIdx n b ↦ j ∈ B.val ∧ i ∈ B.val)).card := by
  congr 1; ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

private lemma card_filter_pair_eq {n b : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≠ j₁)
    (h₂ : i₂ ≠ j₂) :
    (Finset.univ.filter (fun B : BatchIdx n b ↦ i₁ ∈ B.val ∧ j₁ ∈ B.val)).card =
      (Finset.univ.filter (fun B : BatchIdx n b ↦ i₂ ∈ B.val ∧ j₂ ∈ B.val)).card := by
  by_cases hi₂j₁ : i₂ = j₁
  · subst hi₂j₁
    calc (Finset.univ.filter (fun B : BatchIdx n b ↦ i₁ ∈ B.val ∧ i₂ ∈ B.val)).card
        = (Finset.univ.filter (fun B : BatchIdx n b ↦ i₂ ∈ B.val ∧ i₁ ∈ B.val)).card :=
          card_filter_pair_comm i₁ i₂
      _ = (Finset.univ.filter (fun B : BatchIdx n b ↦ i₂ ∈ B.val ∧ j₂ ∈ B.val)).card :=
        card_filter_pair_swap_right h₁ h₂.symm
  · calc (Finset.univ.filter (fun B : BatchIdx n b ↦ i₁ ∈ B.val ∧ j₁ ∈ B.val)).card
        = (Finset.univ.filter (fun B : BatchIdx n b ↦ j₁ ∈ B.val ∧ i₁ ∈ B.val)).card :=
          card_filter_pair_comm i₁ j₁
      _ = (Finset.univ.filter (fun B : BatchIdx n b ↦ j₁ ∈ B.val ∧ i₂ ∈ B.val)).card :=
        card_filter_pair_swap_right h₁ hi₂j₁
      _ = (Finset.univ.filter (fun B : BatchIdx n b ↦ i₂ ∈ B.val ∧ j₁ ∈ B.val)).card :=
        card_filter_pair_comm j₁ i₂
      _ = (Finset.univ.filter (fun B : BatchIdx n b ↦ i₂ ∈ B.val ∧ j₂ ∈ B.val)).card :=
        card_filter_pair_swap_right (Ne.symm hi₂j₁) h₂.symm

/-- **Pair-inclusion count**: for distinct `i ≠ j`,
`n * (n - 1) * #{B | i ∈ B.val ∧ j ∈ B.val} = b * (b - 1) * Fintype.card (BatchIdx n b)`. -/
theorem card_filter_pair_mem_batchIdx {n b : ℕ} {i j : Fin n} (hij : i ≠ j) :
    n * (n - 1) * (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j ∈ B.val)).card =
      b * (b - 1) * Fintype.card (BatchIdx n b) := by
  classical
  have hsum_eq :
      n * (n - 1) * (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j ∈ B.val)).card =
        ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          (Finset.univ.filter (fun B : BatchIdx n b ↦ p ∈ B.val ∧ q ∈ B.val)).card := by
    have hinner : ∀ p : Fin n,
        ∑ q ∈ Finset.univ.erase p,
          (Finset.univ.filter (fun B : BatchIdx n b ↦ p ∈ B.val ∧ q ∈ B.val)).card =
            (n - 1) * (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j ∈ B.val)).card := by
      intro p
      have hcongr : ∑ q ∈ Finset.univ.erase p,
            (Finset.univ.filter (fun B : BatchIdx n b ↦ p ∈ B.val ∧ q ∈ B.val)).card =
          ∑ _q ∈ Finset.univ.erase p,
            (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j ∈ B.val)).card := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
        exact card_filter_pair_eq hpq hij
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [hsum_eq]
  have hrewrite :
      ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          (Finset.univ.filter (fun B : BatchIdx n b ↦ p ∈ B.val ∧ q ∈ B.val)).card =
        ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          ∑ B : BatchIdx n b, if p ∈ B.val ∧ q ∈ B.val then 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.card_filter]
  rw [hrewrite]
  have hswap :
      (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          ∑ B : BatchIdx n b, if p ∈ B.val ∧ q ∈ B.val then 1 else 0) =
        ∑ B : BatchIdx n b, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          if p ∈ B.val ∧ q ∈ B.val then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact Finset.sum_comm
  rw [hswap]
  have hrow : ∀ B : BatchIdx n b,
      (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, if p ∈ B.val ∧ q ∈ B.val then 1 else 0) =
        b * (b - 1) := by
    intro B
    have hsplit : ∀ p : Fin n,
        (∑ q ∈ Finset.univ.erase p, if p ∈ B.val ∧ q ∈ B.val then 1 else 0) =
          if p ∈ B.val then b - 1 else 0 := by
      intro p
      by_cases hp : p ∈ B.val
      · simp only [hp, ↓reduceIte, true_and, ← Finset.card_filter]
        have hflt : (Finset.univ.erase p).filter (fun q ↦ q ∈ B.val) = B.val.erase p := by
          ext q; simp [and_comm]
        rw [hflt, Finset.card_erase_of_mem hp, B.card_eq]
      · simp only [hp, ↓reduceIte]
        simp
    simp_rw [hsplit, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hflt : Finset.univ.filter (fun p : Fin n ↦ p ∈ B.val) = B.val := by ext p; simp
    rw [hflt, B.card_eq]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Uniform probability measure on `BatchIdx n b`. -/
def batchMeasure (n b : ℕ) : Measure (BatchIdx n b) :=
  ((Fintype.card (BatchIdx n b) : ℝ≥0∞))⁻¹ • Measure.count

/-- Definitional unfolding of `batchMeasure`. -/
theorem batchMeasure_def (n b : ℕ) :
    batchMeasure n b = ((Fintype.card (BatchIdx n b) : ℝ≥0∞))⁻¹ • Measure.count :=
  (rfl)

/-- `batchMeasure n b` is a probability measure whenever `b ≤ n`. -/
theorem isProbabilityMeasure_batchMeasure {n b : ℕ} (hbn : b ≤ n) :
    IsProbabilityMeasure (batchMeasure n b) := by
  have hpos : 0 < Fintype.card (BatchIdx n b) := by
    rw [fintype_card_batchIdx]
    exact Nat.choose_pos hbn
  refine ⟨?_⟩
  rw [batchMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Converts an injective tuple `Fin b → Fin n` into a `BatchIdx n b`, defaulting to the
canonical prefix batch otherwise. -/
def batchOfTuple (n b : ℕ) (hbn : b ≤ n) (k : Fin b → Fin n) : BatchIdx n b :=
  if hk : Function.Injective k then
    ⟨Finset.univ.image k, by
      rw [Finset.card_image_of_injective _ hk, Finset.card_univ, Fintype.card_fin]⟩
  else
    ⟨Finset.univ.image (Fin.castLE hbn), by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hbn), Finset.card_univ,
        Fintype.card_fin]⟩

/-- Exact measure-theoretic bridge from `TauCeti.Probability.sampleWithoutReplacement`:
pushing forward uniform without-replacement ordered `b`-tuples of `[n]` to unordered `b`-subsets
recovers `batchMeasure n b`. -/
theorem batchMeasure_eq_map_sampleWithoutReplacement {n b : ℕ} (hbn : b ≤ n) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin b) (κ := Fin n)
      (Measure.dirac id)).map (batchOfTuple n b hbn) = batchMeasure n b := by
  classical
  let E : Set (Fin b → Fin n) := {k | Function.Injective k}
  have hmap_eq : (TauCeti.Probability.sampleWithoutReplacement (ι := Fin b) (κ := Fin n)
      (Measure.dirac id)).map (batchOfTuple n b hbn) =
      (ProbabilityTheory.uniformOn E).map (batchOfTuple n b hbn) := by
    rw [TauCeti.Probability.sampleWithoutReplacement_dirac,
      Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
    rfl
  rw [hmap_eq]
  refine Measure.ext_iff_singleton.mpr fun B ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton B),
    ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply .of_discrete, mul_comm]
  have hpre : E ∩ batchOfTuple n b hbn ⁻¹' {B} =
      {k : Fin b → Fin n | Function.Injective k ∧ Finset.univ.image k = B.val} := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, E]
    constructor
    · rintro ⟨hk, hB⟩
      refine ⟨hk, ?_⟩
      have h1 : (batchOfTuple n b hbn k).val = B.val := congrArg BatchIdx.val hB
      simpa [batchOfTuple, hk] using h1
    · rintro ⟨hk, himg⟩
      exact ⟨hk, BatchIdx.ext (by simpa [batchOfTuple, hk] using himg)⟩
  rw [hpre]
  let fiberEquiv : ∀ S : BatchIdx n b,
      {k : Fin b → Fin n // Function.Injective k ∧ Finset.univ.image k = S.val} ≃
        Equiv.Perm (Fin b) := fun S ↦ by
    have hcard : Fintype.card S.val = b := by simpa using S.card_eq
    let eS : Fin b ≃ S.val := (Fintype.equivFinOfCardEq hcard).symm
    refine
      { toFun := fun k ↦
          (Equiv.ofBijective (fun i : Fin b ↦ (⟨k.1 i,
            Eq.mp (congrArg (k.1 i ∈ ·) k.2.2)
              (Finset.mem_image_of_mem k.1 (Finset.mem_univ i))⟩ : S.val)) ?_).trans eS.symm
        invFun := fun σ ↦ ⟨fun i ↦ (eS (σ i)).1, ?_, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · refine ⟨fun x y hxy ↦ k.2.1 (congrArg Subtype.val hxy), fun y ↦ ?_⟩
      have hy : y.1 ∈ Finset.univ.image k.1 := by rw [k.2.2]; exact y.2
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hy
      exact ⟨x, Subtype.ext hx⟩
    · intro x y hxy
      exact σ.injective (eS.injective (Subtype.ext hxy))
    · ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (eS (σ i)).2
      · intro hz
        obtain ⟨j, hj⟩ := eS.surjective ⟨z, hz⟩
        exact ⟨σ.symm j, by simp [hj]⟩
    · intro k
      ext i
      dsimp only [Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      rfl
    · intro σ
      ext i
      simp [Equiv.trans_apply]
  have hfiber_card : ∀ S : BatchIdx n b,
      (Measure.count {k : Fin b → Fin n | Function.Injective k ∧ Finset.univ.image k = S.val}) =
        (Nat.factorial b : ℝ≥0∞) := by
    intro S
    let Fset : Finset (Fin b → Fin n) :=
      Finset.univ.filter (fun k ↦ Function.Injective k ∧ Finset.univ.image k = S.val)
    have hFset : {k : Fin b → Fin n | Function.Injective k ∧ Finset.univ.image k = S.val} =
        (Fset : Set (Fin b → Fin n)) := by
      ext k; simp [Fset]
    rw [hFset, Measure.count_apply_finset]
    have hcard : Fset.card = Nat.factorial b := by
      rw [← Fintype.card_coe]
      have e : {x // x ∈ Fset} ≃ Equiv.Perm (Fin b) :=
        (Equiv.subtypeEquivRight fun k ↦ by simp [Fset]).trans (fiberEquiv S)
      rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hcard
  have hE_card : Measure.count E =
      (Fintype.card (BatchIdx n b) : ℝ≥0∞) * (Nat.factorial b : ℝ≥0∞) := by
    have hpart : E = ⋃ S : BatchIdx n b,
        {k : Fin b → Fin n | Function.Injective k ∧ Finset.univ.image k = S.val} := by
      ext k
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hk
        exact ⟨⟨Finset.univ.image k, by
          rw [Finset.card_image_of_injective _ hk, Finset.card_univ, Fintype.card_fin]⟩,
          hk, rfl⟩
      · rintro ⟨S, hk, _⟩; exact hk
    rw [hpart, measure_iUnion]
    · simp_rw [hfiber_card, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro S₁ S₂ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro k ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (BatchIdx.ext (h1.symm.trans h2))
    · intro S; exact .of_discrete
  rw [hfiber_card B, hE_card, batchMeasure_def, smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one]
  have hfac_ne : (Nat.factorial b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hfac_top : (Nat.factorial b : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcard_pos : 0 < Fintype.card (BatchIdx n b) := by
    rw [fintype_card_batchIdx]; exact Nat.choose_pos hbn
  have hcard_ne : (Fintype.card (BatchIdx n b) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hcard_top : (Fintype.card (BatchIdx n b) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl hcard_ne) (Or.inl hcard_top), ← mul_assoc,
    mul_comm (Nat.factorial b : ℝ≥0∞) _, mul_assoc, ENNReal.mul_inv_cancel hfac_ne hfac_top,
    mul_one]

/-- Uniform average over all `b`-batches equals `(b / n) • ∑ i, u i` in any real vector space. -/
theorem uniform_batch_sum_avg {V : Type*} [AddCommGroup V] [Module ℝ V] {n b : ℕ}
    (hn : 0 < n) (hbn : b ≤ n) (u : Fin n → V) :
    ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ • ∑ B : BatchIdx n b, ∑ i ∈ B.val, u i =
      ((b : ℝ) / n) • ∑ i : Fin n, u i := by
  classical
  have hswap : (∑ B : BatchIdx n b, ∑ i ∈ B.val, u i) =
      ∑ i : Fin n, ((Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val)).card : ℝ) • u i := by
    have h1 : (∑ B : BatchIdx n b, ∑ i ∈ B.val, u i) =
        ∑ B : BatchIdx n b, ∑ i : Fin n, if i ∈ B.val then u i else 0 := by
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext i; simp
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hswap, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  have hcard_pos : (0 : ℝ) < Fintype.card (BatchIdx n b) := by
    rw [fintype_card_batchIdx]
    exact Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have hnat : ((n : ℝ) * (Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val)).card) =
      (b : ℝ) * Fintype.card (BatchIdx n b) := by
    exact_mod_cast card_filter_mem_batchIdx (n := n) (b := b) i
  field_simp [Nat.cast_ne_zero.mpr hn.ne', hcard_pos.ne']
  linarith

end BatchSampling

/-! ### Finite-horizon product probability space, filtration, and conditional expectation -/

section FiltrationAndCondExp

/-- Finite-horizon tape of `K` independent mini-batches of size `b` from `[n]`. -/
abbrev BatchSeq (K n b : ℕ) : Type := Fin K → BatchIdx n b

/-- Uniform probability measure on `BatchSeq K n b`. -/
def batchSeqMeasure (K n b : ℕ) : Measure (BatchSeq K n b) :=
  ((Fintype.card (BatchSeq K n b) : ℝ≥0∞))⁻¹ • Measure.count

/-- Definitional unfolding of `batchSeqMeasure`. -/
theorem batchSeqMeasure_def (K n b : ℕ) :
    batchSeqMeasure K n b =
      ((Fintype.card (BatchSeq K n b) : ℝ≥0∞))⁻¹ • Measure.count :=
  (rfl)

/-- Point mass of `batchSeqMeasure K n b` at every trajectory `ω`. -/
@[simp]
theorem batchSeqMeasure_singleton (K n b : ℕ) (ω : BatchSeq K n b) :
    batchSeqMeasure K n b {ω} = ((Fintype.card (BatchSeq K n b) : ℝ≥0∞))⁻¹ := by
  rw [batchSeqMeasure_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- Whenever `b ≤ n`, `batchSeqMeasure K n b` is a probability measure. -/
theorem isProbabilityMeasure_batchSeqMeasure (K : ℕ) {n b : ℕ} (hbn : b ≤ n) :
    IsProbabilityMeasure (batchSeqMeasure K n b) := by
  have hcard_pos : 0 < Fintype.card (BatchSeq K n b) := by
    rw [Fintype.card_fun, Fintype.card_fin, fintype_card_batchIdx]
    exact pow_pos (Nat.choose_pos hbn) K
  refine ⟨?_⟩
  rw [batchSeqMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral against `batchSeqMeasure K n b` equals the uniform finite average. -/
theorem integral_batchSeqMeasure_eq_avg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (K n b : ℕ) (φ : BatchSeq K n b → V) :
    ∫ ω, φ ω ∂batchSeqMeasure K n b =
      ((Fintype.card (BatchSeq K n b) : ℝ))⁻¹ • ∑ ω : BatchSeq K n b, φ ω := by
  rw [batchSeqMeasure_def, integral_smul_measure, integral_fintype Integrable.of_finite,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp [Measure.real_def]

/-- On `BatchSeq K n b`, `=ᵐ[batchSeqMeasure K n b]` coincides with pointwise equality since
every singleton has nonzero mass. -/
theorem ae_eq_iff_forall_batchSeqMeasure {α : Type*} {K n b : ℕ}
    {f g : BatchSeq K n b → α} :
    f =ᵐ[batchSeqMeasure K n b] g ↔ ∀ ω, f ω = g ω := by
  refine ⟨fun h ω ↦ ?_, fun h ↦ Filter.Eventually.of_forall h⟩
  by_contra hne
  have hnull : batchSeqMeasure K n b {ω} = 0 := by
    refine measure_mono_null (Set.singleton_subset_iff.mpr hne) h
  rw [batchSeqMeasure_singleton] at hnull
  exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hnull

private def batchPrefix (K n b : ℕ) (k : ℕ) (ω : BatchSeq K n b) (j : Fin K) :
    Option (BatchIdx n b) :=
  if j.val < k then some (ω j) else none

private lemma batchPrefix_eq_iff (K n b k : ℕ) (ω₁ ω₂ : BatchSeq K n b) :
    batchPrefix K n b k ω₁ = batchPrefix K n b k ω₂ ↔
      ∀ j : Fin K, j.val < k → ω₁ j = ω₂ j := by
  constructor
  · intro h j hj
    have h1 := congrFun h j
    simpa [batchPrefix, hj] using h1
  · intro h
    ext j
    by_cases hj : j.val < k
    · simp [batchPrefix, hj, h j hj]
    · simp [batchPrefix, hj]

private lemma batchPrefix_mono_factor {K n b k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    batchPrefix K n b k₁ =
      (fun g (j : Fin K) ↦ if j.val < k₁ then g j else none) ∘ batchPrefix K n b k₂ := by
  ext ω j
  by_cases hj₁ : j.val < k₁
  · have hj₂ : j.val < k₂ := lt_of_lt_of_le hj₁ hk
    simp [batchPrefix, hj₁, hj₂]
  · simp [batchPrefix, hj₁]

/-- Natural filtration `\mathcal{F}_k = σ(B_0, …, B_{k-1})` (`sections/03_theory.tex:11`). -/
def batchFiltration (K n b : ℕ) :
    MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (BatchSeq K n b)) where
  seq k := MeasurableSpace.comap (batchPrefix K n b k) ⊤
  mono' k₁ k₂ hk := by
    dsimp only
    rw [batchPrefix_mono_factor hk, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ _ _ := MeasurableSet.of_discrete

/-- A function `f : BatchSeq K n b → V` that depends only on coordinates `j.val < k` is
`StronglyMeasurable[batchFiltration K n b k]`. -/
theorem stronglyMeasurable_of_prefix {V : Type*} [TopologicalSpace V] {K n b k : ℕ}
    {f : BatchSeq K n b → V}
    (hf : ∀ ω₁ ω₂ : BatchSeq K n b, (∀ j : Fin K, j.val < k → ω₁ j = ω₂ j) → f ω₁ = f ω₂) :
    StronglyMeasurable[batchFiltration K n b k] f := by
  classical
  let m0 := batchFiltration K n b k
  let _ : MeasurableSpace (BatchSeq K n b) := m0
  have hm : ∀ s : Set (BatchSeq K n b),
      (∀ ω₁ ω₂, (∀ j : Fin K, j.val < k → ω₁ j = ω₂ j) → (ω₁ ∈ s ↔ ω₂ ∈ s)) →
      MeasurableSet[m0] s := by
    intro s hs
    refine ⟨batchPrefix K n b k '' s, trivial, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨ω', hω', heq⟩
      rw [batchPrefix_eq_iff] at heq
      exact (hs ω' ω heq).mp hω'
    · intro hω
      exact ⟨ω, hω, rfl⟩
  let sf : @MeasureTheory.SimpleFunc (BatchSeq K n b) m0 V :=
    { toFun := f
      measurableSet_fiber' := fun v ↦ hm (f ⁻¹' {v}) fun ω₁ ω₂ h ↦ by simp [hf ω₁ ω₂ h]
      finite_range' := Set.finite_range f }
  exact sf.stronglyMeasurable

/-- **Explicit conditional expectation formula on `BatchSeq K n b`**:
if `f : BatchSeq K n b → V` depends only on coordinates `0, …, k`, then `μ[f | ℱ k] ω` equals the
uniform average `((Fintype.card (BatchIdx n b) : ℝ))⁻¹ • ∑ B, f (Function.update ω k B)`. -/
theorem condExp_batchSeqMeasure_of_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {K n b : ℕ} (hbn : b ≤ n) (k : Fin K) {f : BatchSeq K n b → V}
    (hf : ∀ ω₁ ω₂ : BatchSeq K n b,
      (∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) → f ω₁ = f ω₂) :
    (batchSeqMeasure K n b)[f | batchFiltration K n b k.val] =ᵐ[batchSeqMeasure K n b]
      fun ω ↦ ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ • ∑ B : BatchIdx n b,
        f (Function.update ω k B) := by
  classical
  let μ := batchSeqMeasure K n b
  let ℱ := batchFiltration K n b
  let g : BatchSeq K n b → V := fun ω ↦
    ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ • ∑ B : BatchIdx n b, f (Function.update ω k B)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_batchSeqMeasure K hbn
  have hg_pref : ∀ ω₁ ω₂ : BatchSeq K n b,
      (∀ j : Fin K, j.val < k.val → ω₁ j = ω₂ j) → g ω₁ = g ω₂ := by
    intro ω₁ ω₂ h
    simp only [g]
    congr 1
    refine Finset.sum_congr rfl fun B _ ↦ hf _ _ fun j hj ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · have hjlt : j.val < k.val := lt_of_le_of_ne hj (Fin.val_ne_of_ne hjk)
      simp [Function.update_of_ne hjk, h j hjlt]
  have hg_meas : StronglyMeasurable[ℱ k.val] g := stronglyMeasurable_of_prefix hg_pref
  have hcond := MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k.val)
    (g := g) (Integrable.of_finite : Integrable f μ)
    (fun _ _ _ ↦ Integrable.integrableOn (Integrable.of_finite : Integrable g μ))
    (fun s hs _ ↦ ?_) (hg_meas.aestronglyMeasurable : AEStronglyMeasurable[ℱ k.val] g μ)
  · exact hcond.symm
  · rcases hs with ⟨t, _, rfl⟩
    let S0 : Finset (BatchSeq K n b) :=
      Finset.univ.filter (fun ω ↦ batchPrefix K n b k.val ω ∈ t)
    have hset_eq : (batchPrefix K n b k.val ⁻¹' t) = (S0 : Set (BatchSeq K n b)) := by
      ext ω; simp [S0]
    have hS0_meas : MeasurableSet (S0 : Set (BatchSeq K n b)) := S0.measurableSet
    rw [hset_eq, ← MeasureTheory.integral_indicator hS0_meas,
      ← MeasureTheory.integral_indicator hS0_meas,
      integral_batchSeqMeasure_eq_avg, integral_batchSeqMeasure_eq_avg]
    congr 1
    simp only [Set.indicator_apply, Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]
    have hinv_sum : ∑ ω ∈ S0, g ω =
        ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ •
          ∑ ω ∈ S0, ∑ B : BatchIdx n b, f (Function.update ω k B) := by
      simp only [g, ← Finset.smul_sum]
    rw [hinv_sum, ← Finset.sum_product']
    let Φ : BatchSeq K n b × BatchIdx n b → BatchSeq K n b × BatchIdx n b :=
      fun p ↦ (Function.update p.1 k p.2, p.1 k)
    have hΦ_pref : ∀ ω B, batchPrefix K n b k.val (Function.update ω k B) =
        batchPrefix K n b k.val ω := by
      intro ω B
      ext j
      by_cases hj : j.val < k.val
      · have hjk : j ≠ k := Fin.ne_of_lt hj
        simp [batchPrefix, hj, Function.update_of_ne hjk]
      · simp [batchPrefix, hj]
    have hΦ_inv : ∀ p, Φ (Φ p) = p := by
      rintro ⟨ω, B⟩
      refine Prod.ext ?_ (Function.update_self k B ω)
      simp only [Φ, Function.update_idem, Function.update_eq_self]
    have hsum_eq : (∑ p ∈ S0 ×ˢ (Finset.univ : Finset (BatchIdx n b)),
          f (Function.update p.1 k p.2)) =
        ∑ p ∈ S0 ×ˢ (Finset.univ : Finset (BatchIdx n b)), f p.1 := by
      refine Finset.sum_bij (fun p _ ↦ Φ p) ?_ ?_ ?_ ?_
      · rintro ⟨ω, B⟩ hp
        simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_filter,
          true_and, S0] at hp ⊢
        simpa [Φ, hΦ_pref ω B] using hp
      · intro p₁ _ p₂ _ h
        calc p₁ = Φ (Φ p₁) := (hΦ_inv p₁).symm
          _ = Φ (Φ p₂) := congrArg Φ h
          _ = p₂ := hΦ_inv p₂
      · rintro ⟨ω, B⟩ hp
        refine ⟨Φ (ω, B), ?_, hΦ_inv (ω, B)⟩
        simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_filter,
          true_and, S0] at hp ⊢
        simpa [Φ, hΦ_pref ω B] using hp
      · intro _ _; rfl
    rw [hsum_eq, Finset.sum_product]
    dsimp only
    simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ]
    have hcard_ne : (Fintype.card (BatchIdx n b) : ℝ) ≠ 0 := by
      rw [fintype_card_batchIdx]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos hbn).ne'
    rw [inv_smul_smul₀ hcard_ne]

/-- Pointwise evaluation of `condExp_batchSeqMeasure_of_le` at every trajectory `ω`. -/
theorem condExp_batchSeqMeasure_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {K n b : ℕ} (hbn : b ≤ n) (k : Fin K) {f : BatchSeq K n b → V}
    (hf : ∀ ω₁ ω₂ : BatchSeq K n b,
      (∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) → f ω₁ = f ω₂)
    (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[f | batchFiltration K n b k.val] ω =
      ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ •
        ∑ B : BatchIdx n b, f (Function.update ω k B) :=
  ae_eq_iff_forall_batchSeqMeasure.mp (condExp_batchSeqMeasure_of_le hbn k hf) ω

/-- Conditional expectation under `batchFiltration K n b k` leaves any prefix-measurable map
unchanged (for all `k : ℕ`). -/
theorem condExp_batchSeqMeasure_of_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K n b : ℕ} (hbn : b ≤ n) (k : ℕ) {f : BatchSeq K n b → V}
    (hf : ∀ ω₁ ω₂ : BatchSeq K n b,
      (∀ j : Fin K, j.val < k → ω₁ j = ω₂ j) → f ω₁ = f ω₂) :
    (batchSeqMeasure K n b)[f | batchFiltration K n b k] =ᵐ[batchSeqMeasure K n b] f := by
  have _ : IsProbabilityMeasure (batchSeqMeasure K n b) :=
    isProbabilityMeasure_batchSeqMeasure K hbn
  exact (MeasureTheory.condExp_of_stronglyMeasurable ((batchFiltration K n b).le k)
    (stronglyMeasurable_of_prefix hf)
    (Integrable.of_finite : Integrable f (batchSeqMeasure K n b))).eventuallyEq

/-- Pointwise identity for prefix-measurable conditional expectation on `BatchSeq K n b`. -/
theorem condExp_batchSeqMeasure_of_lt_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K n b : ℕ} (hbn : b ≤ n) (k : ℕ) {f : BatchSeq K n b → V}
    (hf : ∀ ω₁ ω₂ : BatchSeq K n b,
      (∀ j : Fin K, j.val < k → ω₁ j = ω₂ j) → f ω₁ = f ω₂)
    (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[f | batchFiltration K n b k] ω = f ω :=
  ae_eq_iff_forall_batchSeqMeasure.mp (condExp_batchSeqMeasure_of_lt hbn k hf) ω

end FiltrationAndCondExp

end Papers.arxiv_2608_12009
