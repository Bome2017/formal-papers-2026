module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.LinearAlgebra.Matrix.Elliptope.ExtremePoints
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Random Graph Max-Cut Ensembles, Low-Rank Maxima, and Gaussian Norm Ratio

This module establishes the probabilistic and matrix-analytic definitions for the dense random
graph Max-Cut rank lower bound on the symmetric Erdős–Rényi ensemble `G(n, 1/2)`:

1. **Erdős–Rényi sample space and measure**: unordered pair indices `MaxCut.PairIdx n` of
   cardinality `n * (n - 1) / 2`, the sample space `MaxCut.GnpSample n` equipped with the uniform
   product Bernoulli measure `MaxCut.gnpMeasure n`, symmetric Rademacher signs `MaxCut.boolSign`
   together with their first four moments, and the induced graph `MaxCut.gnpGraph n ω`.
2. **Centered Wigner sign matrix and normalized Max-Cut objective**: the centered real symmetric
   Wigner matrix `MaxCut.wignerSignMatrix n ω` with zero diagonal and off-diagonal entries
   `± 1 / √n`, its complex embedding `MaxCut.wignerSignMatrixC n ω`, and the normalized Max-Cut
   objective `MaxCut.normalizedCutObj n ω X` with its exact algebraic relation to the adjacency
   inner product and trace upper bound on positive semidefinite matrices.
3. **Low-rank elliptope maxima**: `MaxCut.lowRankMax W r`, compactness and nonemptiness of
   `Matrix.unitRowMatrices n r`, factorization characterization of rank-bounded elliptope matrices,
   attainment on `Matrix.unitRowMatrices n r`, diagonal shift linearity, entrywise `ℓ¹` Lipschitz
   continuity, measurability, and single-edge flip sensitivity.
4. **Gaussian norm ratio**: `MaxCut.gaussianNormRatio r = 𝔼‖g‖₂ / √r` for standard Gaussian
   `g ~ N(0, I_r)`, its exact Gamma formula, positivity, unit upper bound, and second-order
   asymptotic expansion `2 * c_r = 2 - 1 / (2 * r) + O(r⁻²)`.

## Main declarations

* `MaxCut.PairIdx`, `MaxCut.card_pairIdx`, `MaxCut.ordPair`: unordered pairs of distinct vertices.
* `MaxCut.GnpSample`, `MaxCut.bernoulliHalf`, `MaxCut.gnpMeasure`, `MaxCut.boolSign`,
  `MaxCut.gnpGraph`: the `G(n, 1/2)` probability space and induced random simple graph.
* `MaxCut.wignerSignMatrix`, `MaxCut.wignerSignMatrixC`, `MaxCut.normalizedCutObj`,
  `MaxCut.sum_adj_mul_eq_normalizedCutObj`, `MaxCut.sum_apply_nonneg_of_posSemidef`,
  `MaxCut.normalizedCutObj_le_trace`: centered Wigner matrix and Max-Cut objective relations.
* `MaxCut.lowRankMax`, `MaxCut.isCompact_unitRowMatrices`,
  `MaxCut.unitRowMatrices_nonempty_of_pos`,
  `MaxCut.mem_elliptope_and_rank_le_iff_exists_unitRowMatrices`,
  `MaxCut.lowRankMax_eq_sSup_unitRowMatrices`, `MaxCut.exists_unitRowMatrices_eq_lowRankMax`,
  `MaxCut.trace_mul_le_lowRankMax`, `MaxCut.lowRankMax_add_diagonal`,
  `MaxCut.abs_lowRankMax_sub_le`, `MaxCut.continuous_lowRankMax`, `MaxCut.measurable_lowRankMax`,
  `MaxCut.lowRankMax_wignerSignMatrix_sub_le`: low-rank elliptope maximum and regularity.
* `MaxCut.gaussianNormRatio`, `MaxCut.gaussianNormRatio_eq_gamma`, `MaxCut.gaussianNormRatio_pos`,
  `MaxCut.gaussianNormRatio_le_one`, `MaxCut.two_mul_gaussianNormRatio_sub_asymp`:
  Gaussian norm ratio and its asymptotic expansion.

## Source correspondence

Corresponds to `kneser.tex`, Section `\label{sec:open}`
(Theorem `\label{thm:random}` and equations `\label{eq:rankbound}`,
and `\label{eq:gaussian}`):
* `MaxCut.GnpSample`, `MaxCut.gnpMeasure`, `MaxCut.gnpGraph`: `G ~ G(n, 1/2)`.
* `MaxCut.wignerSignMatrix`, `MaxCut.normalizedCutObj`,
  `MaxCut.sum_adj_mul_eq_normalizedCutObj`: centered matrix `W` and objective `F_n(X)`.
* `MaxCut.lowRankMax`, `MaxCut.lowRankMax_add_diagonal`,
  `MaxCut.lowRankMax_wignerSignMatrix_sub_le`: rank-bounded maximum `M_r(W)`.
* `MaxCut.gaussianNormRatio`, `MaxCut.gaussianNormRatio_eq_gamma`,
  `MaxCut.two_mul_gaussianNormRatio_sub_asymp`: Gaussian norm ratio `c_r`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### 1. Erdős–Rényi Sample Space & Measure -/

section SampleSpace

/-- Unordered pairs `(i, j)` of vertex indices in `Fin n` with `i < j`. -/
abbrev PairIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

private def pairIdxSuccEquiv (n : ℕ) : PairIdx (n + 1) ≃ Fin n ⊕ PairIdx n where
  toFun p :=
    if h : p.1.1 = 0 then
      Sum.inl ⟨p.1.2.val - 1, by
        have hlt : 0 < p.1.2.val := by
          have := p.2
          rw [Fin.lt_def, h] at this
          exact this
        omega⟩
    else
      Sum.inr ⟨(⟨p.1.1.val - 1, by omega⟩, ⟨p.1.2.val - 1, by omega⟩), by
        have h1 : 0 < p.1.1.val := Nat.pos_of_ne_zero fun hz ↦ h (Fin.ext hz)
        have h2 := p.2
        rw [Fin.lt_def] at h2 ⊢
        dsimp
        omega⟩
  invFun
    | Sum.inl j => ⟨(0, j.succ), Fin.succ_pos j⟩
    | Sum.inr p => ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.mpr p.2⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    by_cases h : i = 0
    · subst h
      simp only [↓reduceDIte]
      ext <;> simp
      have hj : 0 < j.val := hij
      omega
    · simp only [h, ↓reduceDIte]
      ext <;> simp
      · have hi : 0 < i.val := Nat.pos_of_ne_zero fun hz ↦ h (Fin.ext hz)
        omega
      · have hi : 0 < i.val := Nat.pos_of_ne_zero fun hz ↦ h (Fin.ext hz)
        have hj : i.val < j.val := hij
        omega
  right_inv
    | Sum.inl j => by simp
    | Sum.inr p => by
      rcases p with ⟨⟨i, j⟩, hij⟩
      simp

/-- There are `n * (n - 1) / 2` unordered pairs of distinct vertices in `Fin n`. -/
theorem card_pairIdx (n : ℕ) : Fintype.card (PairIdx n) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fintype.card_congr (pairIdxSuccEquiv k), Fintype.card_sum, Fintype.card_fin, ih]
    cases k with
    | zero => simp
    | succ m =>
      have hmul : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      simp only [Nat.add_sub_cancel]
      rw [hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      omega

/-- Map an ordered pair `(i, j)` of distinct vertices in `Fin n` to its canonical ordered pair
index in `PairIdx n`. -/
def ordPair {n : ℕ} {i j : Fin n} (hij : i ≠ j) : PairIdx n :=
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

/-- Definitional equation for `MaxCut.ordPair`. -/
theorem ordPair_def {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ordPair hij =
      if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩ :=
  rfl

theorem ordPair_symm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ordPair hij.symm = ordPair hij := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simp [ordPair, hlt, not_lt.mpr hlt.le]
  · exact absurd heq hij
  · simp [ordPair, hgt, not_lt.mpr hgt.le]

@[simp, grind =]
theorem ordPair_lt {n : ℕ} {i j : Fin n} {hij : i ≠ j} (h : i < j) :
    ordPair hij = ⟨(i, j), h⟩ := by
  simp [ordPair, h]

@[simp, grind =]
theorem ordPair_gt {n : ℕ} {i j : Fin n} {hij : i ≠ j} (h : j < i) :
    ordPair hij = ⟨(j, i), h⟩ := by
  simp [ordPair, not_lt.mpr h.le]

@[simp, grind =]
theorem ordPair_pairIdx {n : ℕ} (p : PairIdx n) :
    ordPair (ne_of_lt p.2) = p :=
  ordPair_lt p.2

theorem ordPair_eq_iff {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    ordPair h₁ = ordPair h₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  rcases lt_or_gt_of_ne h₁ with h1lt | h1gt <;> rcases lt_or_gt_of_ne h₂ with h2lt | h2gt
  · simp only [ordPair_lt h1lt, ordPair_lt h2lt, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨rfl, rfl⟩)
      · exact h
      · exact absurd (lt_trans h1lt h2lt) (lt_irrefl _)
  · simp only [ordPair_lt h1lt, ordPair_gt h2gt, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨rfl, rfl⟩ | h)
      · exact absurd (lt_trans h1lt h2gt) (lt_irrefl _)
      · exact h
  · simp only [ordPair_gt h1gt, ordPair_lt h2lt, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · intro h; exact Or.inr ⟨h.2, h.1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd (lt_trans h1gt h2lt) (lt_irrefl _)
      · exact ⟨rfl, rfl⟩
  · simp only [ordPair_gt h1gt, ordPair_gt h2gt, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · intro h; exact Or.inl ⟨h.2, h.1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact absurd (lt_trans h1gt h2gt) (lt_irrefl _)

/-- Sample space of edge indicators for an undirected random graph on `Fin n`. -/
abbrev GnpSample (n : ℕ) : Type :=
  PairIdx n → Bool

/-- Fair Bernoulli distribution on `Bool`, assigning mass `1 / 2` to `true` and `1 / 2` to
`false`. -/
def bernoulliHalf : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional equation for `MaxCut.bernoulliHalf`. -/
theorem bernoulliHalf_def :
    bernoulliHalf = bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ :=
  rfl

instance isProbabilityMeasure_bernoulliHalf : IsProbabilityMeasure bernoulliHalf := by
  rw [bernoulliHalf_def]
  infer_instance

/-- The Erdős–Rényi probability measure `G(n, 1/2)` on `GnpSample n`, given by the product of
fair Bernoulli measures over all unordered vertex pairs. -/
def gnpMeasure (n : ℕ) : Measure (GnpSample n) :=
  Measure.pi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional equation for `MaxCut.gnpMeasure`. -/
theorem gnpMeasure_def (n : ℕ) :
    gnpMeasure n =
      Measure.pi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ :=
  rfl

theorem gnpMeasure_eq_pi_bernoulliHalf (n : ℕ) :
    gnpMeasure n = Measure.pi fun _ : PairIdx n ↦ bernoulliHalf :=
  rfl

instance isProbabilityMeasure_gnpMeasure (n : ℕ) : IsProbabilityMeasure (gnpMeasure n) := by
  rw [gnpMeasure_def]
  infer_instance

/-- Map a Boolean edge indicator to its centered Rademacher sign: `true ↦ -1` and
`false ↦ 1`. -/
def boolSign (b : Bool) : ℝ :=
  if b then (-1 : ℝ) else 1

/-- Definitional equation for `MaxCut.boolSign`. -/
theorem boolSign_def (b : Bool) : boolSign b = if b then (-1 : ℝ) else 1 :=
  rfl

@[simp, grind =]
theorem boolSign_true : boolSign true = -1 :=
  rfl

@[simp, grind =]
theorem boolSign_false : boolSign false = 1 :=
  rfl

@[simp, grind =]
theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num

@[simp, grind =]
theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num

theorem boolSign_eq_one_sub_two_ite (b : Bool) :
    boolSign b = 1 - 2 * (if b then (1 : ℝ) else 0) := by
  cases b <;> norm_num

theorem measurable_boolSign : Measurable boolSign :=
  Measurable.of_discrete

theorem integrable_boolSign_pow_bernoulliHalf (k : ℕ) :
    Integrable (fun b : Bool ↦ boolSign b ^ k) bernoulliHalf :=
  integrable_bernoulliMeasure _ _ _ _

theorem integral_boolSign_pow_bernoulliHalf (k : ℕ) :
    ∫ b : Bool, boolSign b ^ k ∂bernoulliHalf = if Even k then 1 else 0 := by
  rw [bernoulliHalf_def, integral_bernoulliMeasure]
  simp only [boolSign_true, boolSign_false, one_pow, smul_eq_mul]
  rcases Nat.even_or_odd k with hk | hk
  · simp only [hk, ↓reduceIte, hk.neg_one_pow]
    norm_num
  · simp only [Nat.not_even_iff_odd.mpr hk, ↓reduceIte, hk.neg_one_pow]
    norm_num

/-- First moment of `boolSign` under `bernoulliHalf`. -/
theorem integral_boolSign_bernoulliHalf :
    ∫ b : Bool, boolSign b ∂bernoulliHalf = 0 := by
  have h := integral_boolSign_pow_bernoulliHalf 1
  simp only [pow_one, Nat.not_even_one, ↓reduceIte] at h
  exact h

/-- Second moment of `boolSign` under `bernoulliHalf`. -/
theorem integral_boolSign_sq_bernoulliHalf :
    ∫ b : Bool, boolSign b ^ 2 ∂bernoulliHalf = 1 := by
  have h := integral_boolSign_pow_bernoulliHalf 2
  simp only [show Even 2 by decide, ↓reduceIte] at h
  exact h

/-- Third moment of `boolSign` under `bernoulliHalf`. -/
theorem integral_boolSign_pow_three_bernoulliHalf :
    ∫ b : Bool, boolSign b ^ 3 ∂bernoulliHalf = 0 := by
  have h := integral_boolSign_pow_bernoulliHalf 3
  simp only [show ¬Even 3 by decide, ↓reduceIte] at h
  exact h

/-- Fourth moment of `boolSign` under `bernoulliHalf`. -/
theorem integral_boolSign_pow_four_bernoulliHalf :
    ∫ b : Bool, boolSign b ^ 4 ∂bernoulliHalf = 1 := by
  have h := integral_boolSign_pow_bernoulliHalf 4
  simp only [show Even 4 by decide, ↓reduceIte] at h
  exact h

/-- The simple graph on `Fin n` determined by a sample `ω : GnpSample n`. -/
def gnpGraph (n : ℕ) (ω : GnpSample n) : SimpleGraph (Fin n) where
  Adj i j := if h : i = j then False else ω (ordPair h) = true
  symm := ⟨fun i j hij ↦ by
    split_ifs at hij ⊢ with h1 h2
    · exact absurd h1.symm h2
    · rwa [ordPair_symm]⟩
  loopless := ⟨fun i hi ↦ by simp at hi⟩

/-- Definitional equation for `MaxCut.gnpGraph`. -/
theorem gnpGraph_def (n : ℕ) (ω : GnpSample n) :
    gnpGraph n ω =
      { Adj := fun i j ↦ if h : i = j then False else ω (ordPair h) = true
        symm := ⟨fun i j hij ↦ by
          split_ifs at hij ⊢ with h1 h2
          · exact absurd h1.symm h2
          · rwa [ordPair_symm]⟩
        loopless := ⟨fun i hi ↦ by simp at hi⟩ } :=
  rfl

@[simp, grind =]
theorem gnpGraph_adj_iff {n : ℕ} {ω : GnpSample n} {i j : Fin n} :
    (gnpGraph n ω).Adj i j ↔ ∃ h : i ≠ j, ω (ordPair h) = true := by
  change (if h : i = j then False else ω (ordPair h) = true) ↔ _
  by_cases h : i = j
  · simp [h]
  · simp [h]

theorem gnpGraph_adj_of_ne {n : ℕ} {ω : GnpSample n} {i j : Fin n} (hij : i ≠ j) :
    (gnpGraph n ω).Adj i j ↔ ω (ordPair hij) = true := by
  simp [hij]

instance instDecidableRelGnpGraphAdj (n : ℕ) (ω : GnpSample n) :
    DecidableRel (gnpGraph n ω).Adj :=
  fun i j ↦
    if h : i = j then
      isFalse (fun hadj ↦ (gnpGraph n ω).ne_of_adj hadj h)
    else
      decidable_of_iff (ω (ordPair h) = true) (gnpGraph_adj_of_ne h).symm

end SampleSpace

/-! ### 2. Centered Wigner Sign Matrix & Normalized Objective -/

section WignerAndCutObj

/-- The centered, `1 / √n`-scaled Wigner sign matrix associated to `ω : GnpSample n`:
zero on the diagonal and `boolSign (ω (ordPair h)) / √n` off the diagonal. -/
def wignerSignMatrix (n : ℕ) (ω : GnpSample n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i = j then 0 else boolSign (ω (ordPair h)) / Real.sqrt n

/-- Definitional equation for `MaxCut.wignerSignMatrix`. -/
theorem wignerSignMatrix_def (n : ℕ) (ω : GnpSample n) :
    wignerSignMatrix n ω =
      Matrix.of fun i j ↦ if h : i = j then 0 else boolSign (ω (ordPair h)) / Real.sqrt n :=
  rfl

@[simp, grind =]
theorem wignerSignMatrix_apply_self (n : ℕ) (ω : GnpSample n) (i : Fin n) :
    wignerSignMatrix n ω i i = 0 := by
  simp [wignerSignMatrix]

@[simp, grind =]
theorem wignerSignMatrix_apply_ne {n : ℕ} (ω : GnpSample n) {i j : Fin n} (hij : i ≠ j) :
    wignerSignMatrix n ω i j = boolSign (ω (ordPair hij)) / Real.sqrt n := by
  simp [wignerSignMatrix, hij]

/-- Every centered Wigner sign matrix is real symmetric. -/
theorem wignerSignMatrix_isSymm (n : ℕ) (ω : GnpSample n) :
    (wignerSignMatrix n ω).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [wignerSignMatrix_apply_ne ω hij, wignerSignMatrix_apply_ne ω (Ne.symm hij), ordPair_symm]

/-- Expression of `wignerSignMatrix n ω i j` in terms of the adjacency indicator of
`gnpGraph n ω`. -/
theorem wignerSignMatrix_eq_adj (n : ℕ) (ω : GnpSample n) (i j : Fin n) :
    wignerSignMatrix n ω i j =
      (if i = j then 0 else 1 - 2 * (if (gnpGraph n ω).Adj i j then (1 : ℝ) else 0)) /
        Real.sqrt n := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [wignerSignMatrix_apply_ne ω hij, hij, ↓reduceIte, gnpGraph_adj_of_ne hij]
    cases ω (ordPair hij)
    · simp
    · simp; norm_num

@[fun_prop]
theorem measurable_wignerSignMatrix (n : ℕ) :
    Measurable fun ω : GnpSample n ↦ wignerSignMatrix n ω := by
  rw [Matrix.measurable_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [wignerSignMatrix_apply_self]
    exact measurable_const
  · simp_rw [wignerSignMatrix_apply_ne _ hij]
    exact (measurable_boolSign.comp (measurable_pi_apply (ordPair hij))).div_const _

/-- Complexification of `wignerSignMatrix n ω`. -/
def wignerSignMatrixC (n : ℕ) (ω : GnpSample n) : Matrix (Fin n) (Fin n) ℂ :=
  (wignerSignMatrix n ω).map Complex.ofReal

/-- Definitional equation for `MaxCut.wignerSignMatrixC`. -/
theorem wignerSignMatrixC_def (n : ℕ) (ω : GnpSample n) :
    wignerSignMatrixC n ω = (wignerSignMatrix n ω).map Complex.ofReal :=
  rfl

@[simp, grind =]
theorem wignerSignMatrixC_apply (n : ℕ) (ω : GnpSample n) (i j : Fin n) :
    wignerSignMatrixC n ω i j = (wignerSignMatrix n ω i j : ℂ) :=
  rfl

/-- Every complexified Wigner sign matrix is Hermitian. -/
theorem wignerSignMatrixC_isHermitian (n : ℕ) (ω : GnpSample n) :
    (wignerSignMatrixC n ω).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, (wignerSignMatrix_isSymm n ω).apply i j]

/-- The centered, normalized Max-Cut objective `F_n(X) = ⟨W, X⟩ - (1ᵀ X 1) / √n` on
`n × n` real matrices. -/
def normalizedCutObj (n : ℕ) (ω : GnpSample n) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, wignerSignMatrix n ω i j * X i j) -
    (∑ i : Fin n, ∑ j : Fin n, X i j) / Real.sqrt n

/-- Definitional equation for `MaxCut.normalizedCutObj`. -/
theorem normalizedCutObj_def (n : ℕ) (ω : GnpSample n) (X : Matrix (Fin n) (Fin n) ℝ) :
    normalizedCutObj n ω X =
      (∑ i : Fin n, ∑ j : Fin n, wignerSignMatrix n ω i j * X i j) -
        (∑ i : Fin n, ∑ j : Fin n, X i j) / Real.sqrt n :=
  rfl

/-- Exact identity relating the adjacency matrix inner product `⟨A, X⟩` to the Wigner inner
product `⟨W, X⟩` for any standardized `n × n` matrix `X` with `1 ≤ n`. -/
theorem sum_adj_mul_eq_normalizedCutObj {n : ℕ} (hn : 1 ≤ n) (ω : GnpSample n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsStandardized) :
    ∑ i : Fin n, ∑ j : Fin n, (if (gnpGraph n ω).Adj i j then (1 : ℝ) else 0) * X i j =
      (1 / 2 : ℝ) *
        ((∑ i : Fin n, ∑ j : Fin n, X i j) - n -
          Real.sqrt n * ∑ i : Fin n, ∑ j : Fin n, wignerSignMatrix n ω i j * X i j) := by
  have hsq : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  have hterm : ∀ i j : Fin n,
      Real.sqrt n * (wignerSignMatrix n ω i j * X i j) =
        X i j - (if i = j then X i i else 0) -
          2 * ((if (gnpGraph n ω).Adj i j then (1 : ℝ) else 0) * X i j) := by
    intro i j
    rw [wignerSignMatrix_eq_adj]
    by_cases hij : i = j
    · subst hij
      simp
    · have hmul : Real.sqrt n *
          ((1 - 2 * (if (gnpGraph n ω).Adj i j then (1 : ℝ) else 0)) / Real.sqrt n * X i j) =
          (1 - 2 * (if (gnpGraph n ω).Adj i j then (1 : ℝ) else 0)) * X i j := by
        field_simp
      simp only [hij, ↓reduceIte, hmul]
      ring
  have hsum :
      Real.sqrt n * ∑ i : Fin n, ∑ j : Fin n, wignerSignMatrix n ω i j * X i j =
        (∑ i : Fin n, ∑ j : Fin n, X i j) - n -
          2 * ∑ i : Fin n, ∑ j : Fin n,
            (if (gnpGraph n ω).Adj i j then (1 : ℝ) else 0) * X i j := by
    simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib]
    simp [hX.diag_apply]
  linarith

/-- Expresses `⟨A, X⟩` directly in terms of `normalizedCutObj n ω X` when `1 ≤ n` and
`X.IsStandardized`. -/
theorem sum_adj_mul_eq_neg_sqrt_mul_normalizedCutObj {n : ℕ} (hn : 1 ≤ n) (ω : GnpSample n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsStandardized) :
    ∑ i : Fin n, ∑ j : Fin n, (if (gnpGraph n ω).Adj i j then (1 : ℝ) else 0) * X i j =
      -(1 / 2 : ℝ) * (n + Real.sqrt n * normalizedCutObj n ω X) := by
  have hsq : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  rw [sum_adj_mul_eq_normalizedCutObj hn ω hX, normalizedCutObj_def]
  field_simp
  ring

/-- The sum of all entries of a real positive semidefinite matrix is nonnegative. -/
theorem sum_apply_nonneg_of_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, X i j := by
  have h := hX.dotProduct_mulVec_nonneg (fun _ : Fin n ↦ (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec] using h

/-- For every positive semidefinite matrix `X`, the normalized Max-Cut objective
`normalizedCutObj n ω X` is bounded above by the Wigner inner product `⟨W, X⟩`. -/
theorem normalizedCutObj_le_trace {n : ℕ} (ω : GnpSample n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) :
    normalizedCutObj n ω X ≤ ∑ i : Fin n, ∑ j : Fin n, wignerSignMatrix n ω i j * X i j := by
  rw [normalizedCutObj_def]
  have hnonneg : 0 ≤ (∑ i : Fin n, ∑ j : Fin n, X i j) / Real.sqrt n :=
    div_nonneg (sum_apply_nonneg_of_posSemidef hX) (Real.sqrt_nonneg n)
  linarith

end WignerAndCutObj

/-! ### 3. Low-Rank Maximum `M_r(W)` & Factorization API -/

section LowRankMax

/-- Maximum of `∑ i, ∑ j, W i j * X i j` over correlation matrices `X ∈ Matrix.elliptope n`
of rank at most `r`. -/
def lowRankMax {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ X ∈ Matrix.elliptope n, X.rank ≤ r ∧ v = ∑ i, ∑ j, W i j * X i j}

/-- Definitional equation for `MaxCut.lowRankMax`. -/
theorem lowRankMax_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    lowRankMax W r =
      sSup {v : ℝ | ∃ X ∈ Matrix.elliptope n, X.rank ≤ r ∧ v = ∑ i, ∑ j, W i j * X i j} :=
  rfl

private theorem sum_mul_le_sum_abs_of_mem_elliptope {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    |∑ i : Fin n, ∑ j : Fin n, W i j * X i j| ≤ ∑ i : Fin n, ∑ j : Fin n, |W i j| := by
  calc |∑ i : Fin n, ∑ j : Fin n, W i j * X i j|
      ≤ ∑ i : Fin n, |∑ j : Fin n, W i j * X i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |W i j * X i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |W i j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (Matrix.abs_apply_le_one_of_mem_elliptope hX i j)

private theorem bddAbove_lowRankMax_set {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    BddAbove {v : ℝ | ∃ X ∈ Matrix.elliptope n, X.rank ≤ r ∧ v = ∑ i, ∑ j, W i j * X i j} := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n, |W i j|, ?_⟩
  rintro v ⟨X, hX, _, rfl⟩
  exact (le_abs_self _).trans (sum_mul_le_sum_abs_of_mem_elliptope W hX)

/-- At rank bound `r = 0`, `lowRankMax W 0 = 0` for every dimension `n`. -/
theorem lowRankMax_zero {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    lowRankMax W 0 = 0 := by
  rw [lowRankMax_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hset :
        {v : ℝ | ∃ X ∈ Matrix.elliptope 0, X.rank ≤ 0 ∧ v = ∑ i, ∑ j, W i j * X i j} =
          {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.univ_eq_empty, Finset.sum_empty]
      constructor
      · rintro ⟨_, _, _, rfl⟩; rfl
      · rintro rfl
        exact ⟨1, Matrix.one_mem_elliptope 0, by simp, rfl⟩
    rw [hset, csSup_singleton]
  · have hempty :
        {v : ℝ | ∃ X ∈ Matrix.elliptope n, X.rank ≤ 0 ∧ v = ∑ i, ∑ j, W i j * X i j} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨X, hX, hrk, _⟩
      have hpos := Matrix.rank_pos_of_mem_elliptope hn hX
      omega
    rw [hempty, Real.sSup_empty]

/-- The set `Matrix.unitRowMatrices n r` of real `n × r` matrices with Euclidean unit rows is
compact. -/
theorem isCompact_unitRowMatrices (n r : ℕ) :
    IsCompact (Matrix.unitRowMatrices n r) := by
  have hsub : Matrix.unitRowMatrices n r ⊆
      Set.univ.pi fun _ : Fin n ↦ Set.univ.pi fun _ : Fin r ↦ Set.Icc (-1 : ℝ) 1 := by
    intro U hU i _ s _
    have hsum : ∑ t : Fin r, (U i t) ^ 2 = 1 :=
      (Matrix.mem_unitRowMatrices_iff.mp hU) i
    have hsq : (U i s) ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun t _ ↦ sq_nonneg (U i t)) (Finset.mem_univ s)
    exact abs_le.mp ((sq_le_one_iff_abs_le_one (U i s)).mp hsq)
  have hclosed : IsClosed (Matrix.unitRowMatrices n r) := by
    have heq : Matrix.unitRowMatrices n r =
        ⋂ i : Fin n, {U : Matrix (Fin n) (Fin r) ℝ | ∑ s : Fin r, (U i s) ^ 2 = 1} := by
      ext U
      simp [Matrix.mem_unitRowMatrices_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_singleton.preimage ?_
    exact continuous_finsetSum _ fun s _ ↦ (continuous_id.matrix_elem i s).pow 2
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin n ↦ Set.univ.pi fun _ : Fin r ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset hclosed hsub

/-- When `1 ≤ r`, `Matrix.unitRowMatrices n r` is nonempty. -/
theorem unitRowMatrices_nonempty_of_pos {n r : ℕ} (hr : 1 ≤ r) :
    (Matrix.unitRowMatrices n r).Nonempty := by
  refine ⟨Matrix.of fun (_ : Fin n) (s : Fin r) ↦ if s = ⟨0, hr⟩ then (1 : ℝ) else 0, ?_⟩
  rw [Matrix.mem_unitRowMatrices_iff]
  intro i
  simp

/-- A real `n × n` matrix belongs to `Matrix.elliptope n` and has rank at most `r` if and only
if it factors as `U * Uᵀ` for some `U ∈ Matrix.unitRowMatrices n r`. -/
theorem mem_elliptope_and_rank_le_iff_exists_unitRowMatrices {n r : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ Matrix.elliptope n ∧ X.rank ≤ r ↔
      ∃ U ∈ Matrix.unitRowMatrices n r, X = U * Uᵀ := by
  constructor
  · rintro ⟨hX, hrk⟩
    obtain ⟨A, hA, hdec⟩ := Matrix.exists_isRankDecomposition_of_mem_elliptope hX rfl
    refine ⟨Matrix.padCols r A, Matrix.padCols_mem_unitRowMatrices hA hrk, ?_⟩
    rw [Matrix.padCols_mul_transpose_self A hrk, ← hdec.eq_mul_transpose]
  · rintro ⟨U, hU, rfl⟩
    refine ⟨Matrix.mul_transpose_self_mem_elliptope hU, ?_⟩
    exact (Matrix.rank_mul_le_left U Uᵀ).trans (by simpa using U.rank_le_card_width)

/-- Characterization of `lowRankMax W r` as the supremum of `∑ i, ∑ j, W i j * (U * Uᵀ) i j`
over `U ∈ Matrix.unitRowMatrices n r`. -/
theorem lowRankMax_eq_sSup_unitRowMatrices {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    lowRankMax W r =
      sSup ((fun U : Matrix (Fin n) (Fin r) ℝ ↦ ∑ i, ∑ j, W i j * (U * Uᵀ) i j) ''
        Matrix.unitRowMatrices n r) := by
  rw [lowRankMax_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨X, hX, hrk, rfl⟩
    obtain ⟨U, hU, rfl⟩ := mem_elliptope_and_rank_le_iff_exists_unitRowMatrices.mp ⟨hX, hrk⟩
    exact ⟨U, hU, rfl⟩
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨hX, hrk⟩ := mem_elliptope_and_rank_le_iff_exists_unitRowMatrices.mpr ⟨U, hU, rfl⟩
    exact ⟨U * Uᵀ, hX, hrk, rfl⟩

/-- When `1 ≤ r`, the supremum `lowRankMax W r` is attained at some unit-row factor
`U ∈ Matrix.unitRowMatrices n r`. -/
theorem exists_unitRowMatrices_eq_lowRankMax {n r : ℕ} (hr : 1 ≤ r)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    ∃ U ∈ Matrix.unitRowMatrices n r, (∑ i, ∑ j, W i j * (U * Uᵀ) i j) = lowRankMax W r := by
  let f : Matrix (Fin n) (Fin r) ℝ → ℝ := fun U ↦ ∑ i, ∑ j, W i j * (U * Uᵀ) i j
  have hf_cont : Continuous f := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    refine continuous_const.mul ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_finsetSum _ fun k _ ↦
      (continuous_id.matrix_elem i k).mul (continuous_id.matrix_elem j k)
  obtain ⟨U₀, hU₀, hmax⟩ :=
    (isCompact_unitRowMatrices n r).exists_isMaxOn (unitRowMatrices_nonempty_of_pos hr)
      hf_cont.continuousOn
  refine ⟨U₀, hU₀, ?_⟩
  rw [lowRankMax_eq_sSup_unitRowMatrices]
  refine le_antisymm ?_ ?_
  · exact le_csSup ⟨f U₀, by rintro _ ⟨U, hU, rfl⟩; exact hmax hU⟩ ⟨U₀, hU₀, rfl⟩
  · refine csSup_le ⟨f U₀, U₀, hU₀, rfl⟩ ?_
    rintro _ ⟨U, hU, rfl⟩
    exact hmax hU

/-- Every correlation matrix `X ∈ Matrix.elliptope n` of rank at most `r` has inner product
`∑ i, ∑ j, W i j * X i j` bounded above by `lowRankMax W r`. -/
theorem trace_mul_le_lowRankMax {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) (hrk : X.rank ≤ r) :
    ∑ i, ∑ j, W i j * X i j ≤ lowRankMax W r :=
  le_csSup (bddAbove_lowRankMax_set W r) ⟨X, hX, hrk, rfl⟩

/-- Adding a diagonal matrix `Matrix.diagonal D` shifts `lowRankMax W r` by `∑ i, D i` whenever
`1 ≤ r`. -/
theorem lowRankMax_add_diagonal {n r : ℕ} (hr : 1 ≤ r)
    (W : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) :
    lowRankMax (W + Matrix.diagonal D) r = lowRankMax W r + ∑ i, D i := by
  have hshift : ∀ {X : Matrix (Fin n) (Fin n) ℝ}, X ∈ Matrix.elliptope n →
      ∑ i : Fin n, ∑ j : Fin n, (W + Matrix.diagonal D) i j * X i j =
        (∑ i : Fin n, ∑ j : Fin n, W i j * X i j) + ∑ i : Fin n, D i := by
    intro X hX
    have hdiag : ∀ i : Fin n, ∑ j : Fin n, Matrix.diagonal D i j * X i j = D i := by
      intro i
      simp [Matrix.diagonal_apply, Matrix.diag_eq_one_of_mem_elliptope hX i]
    simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib, hdiag]
  obtain ⟨U₁, hU₁, hmax₁⟩ := exists_unitRowMatrices_eq_lowRankMax hr W
  obtain ⟨U₂, hU₂, hmax₂⟩ := exists_unitRowMatrices_eq_lowRankMax hr (W + Matrix.diagonal D)
  obtain ⟨hX₁, hrk₁⟩ := mem_elliptope_and_rank_le_iff_exists_unitRowMatrices.mpr ⟨U₁, hU₁, rfl⟩
  obtain ⟨hX₂, hrk₂⟩ := mem_elliptope_and_rank_le_iff_exists_unitRowMatrices.mpr ⟨U₂, hU₂, rfl⟩
  refine le_antisymm ?_ ?_
  · calc lowRankMax (W + Matrix.diagonal D) r
        = ∑ i, ∑ j, (W + Matrix.diagonal D) i j * (U₂ * U₂ᵀ) i j := hmax₂.symm
      _ = (∑ i, ∑ j, W i j * (U₂ * U₂ᵀ) i j) + ∑ i, D i := hshift hX₂
      _ ≤ lowRankMax W r + ∑ i, D i := by
          gcongr
          exact trace_mul_le_lowRankMax W hX₂ hrk₂
  · calc lowRankMax W r + ∑ i, D i
        = (∑ i, ∑ j, W i j * (U₁ * U₁ᵀ) i j) + ∑ i, D i := by rw [hmax₁]
      _ = ∑ i, ∑ j, (W + Matrix.diagonal D) i j * (U₁ * U₁ᵀ) i j := (hshift hX₁).symm
      _ ≤ lowRankMax (W + Matrix.diagonal D) r :=
          trace_mul_le_lowRankMax (W + Matrix.diagonal D) hX₁ hrk₁

/-- Entrywise `ℓ¹` Lipschitz bound for `lowRankMax · r`. -/
theorem abs_lowRankMax_sub_le {n r : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ) :
    |lowRankMax W₁ r - lowRankMax W₂ r| ≤ ∑ i : Fin n, ∑ j : Fin n, |W₁ i j - W₂ i j| := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [lowRankMax_zero, sub_self, abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · obtain ⟨U₁, hU₁, hmax₁⟩ := exists_unitRowMatrices_eq_lowRankMax hr W₁
    obtain ⟨U₂, hU₂, hmax₂⟩ := exists_unitRowMatrices_eq_lowRankMax hr W₂
    obtain ⟨hX₁, hrk₁⟩ := mem_elliptope_and_rank_le_iff_exists_unitRowMatrices.mpr ⟨U₁, hU₁, rfl⟩
    obtain ⟨hX₂, hrk₂⟩ := mem_elliptope_and_rank_le_iff_exists_unitRowMatrices.mpr ⟨U₂, hU₂, rfl⟩
    have hdiff_le : ∀ {X : Matrix (Fin n) (Fin n) ℝ}, X ∈ Matrix.elliptope n →
        |(∑ i, ∑ j, W₁ i j * X i j) - ∑ i, ∑ j, W₂ i j * X i j| ≤
          ∑ i : Fin n, ∑ j : Fin n, |W₁ i j - W₂ i j| := by
      intro X hX
      have hsub : (∑ i, ∑ j, W₁ i j * X i j) - ∑ i, ∑ j, W₂ i j * X i j =
          ∑ i, ∑ j, (W₁ - W₂) i j * X i j := by
        simp_rw [← Finset.sum_sub_distrib, Matrix.sub_apply, sub_mul]
      rw [hsub]
      simpa [Matrix.sub_apply] using sum_mul_le_sum_abs_of_mem_elliptope (W₁ - W₂) hX
    have h12 : lowRankMax W₁ r - lowRankMax W₂ r ≤ ∑ i, ∑ j, |W₁ i j - W₂ i j| := by
      have hle := trace_mul_le_lowRankMax W₂ hX₁ hrk₁
      have hbound := (le_abs_self _).trans (hdiff_le hX₁)
      linarith
    have h21 : lowRankMax W₂ r - lowRankMax W₁ r ≤ ∑ i, ∑ j, |W₁ i j - W₂ i j| := by
      have hle := trace_mul_le_lowRankMax W₁ hX₂ hrk₂
      have hbound := (neg_le_abs _).trans (hdiff_le hX₂)
      linarith
    exact abs_le.mpr ⟨by linarith, h12⟩

/-- Continuity of `W ↦ lowRankMax W r` on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem continuous_lowRankMax (n r : ℕ) :
    Continuous fun W : Matrix (Fin n) (Fin n) ℝ ↦ lowRankMax W r := by
  rw [continuous_iff_continuousAt]
  intro W₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let m : ℝ := (n : ℝ) ^ 2 + 1
  have hm : 0 < m := by positivity
  have hev : ∀ i j : Fin n,
      ∀ᶠ W in nhds W₀, |W i j - W₀ i j| < ε / m := by
    intro i j
    have hcont : ContinuousAt (fun W : Matrix (Fin n) (Fin n) ℝ ↦ W i j) W₀ :=
      (continuous_id.matrix_elem i j).continuousAt
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hcont (ε / m) (div_pos hε hm)
  have hall : ∀ᶠ W in nhds W₀, ∀ i j : Fin n, |W i j - W₀ i j| < ε / m := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    exact fun j ↦ hev i j
  filter_upwards [hall] with W hW
  rw [Real.dist_eq]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, |W i j - W₀ i j| ≤ (n : ℝ) ^ 2 * (ε / m) := by
    calc ∑ i : Fin n, ∑ j : Fin n, |W i j - W₀ i j|
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (ε / m) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hW i j).le
      _ = (n : ℝ) ^ 2 * (ε / m) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hlt : (n : ℝ) ^ 2 * (ε / m) < ε := by
    have hn2 : (n : ℝ) ^ 2 < m := by simp [m]
    calc (n : ℝ) ^ 2 * (ε / m) < m * (ε / m) := mul_lt_mul_of_pos_right hn2 (div_pos hε hm)
      _ = ε := mul_div_cancel₀ _ hm.ne'
  exact (abs_lowRankMax_sub_le W W₀).trans_lt (hsum.trans_lt hlt)

/-- Measurability of `W ↦ lowRankMax W r` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem measurable_lowRankMax (n r : ℕ) :
    Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦ lowRankMax W r :=
  (continuous_lowRankMax n r).measurable

/-- Measurability of `ω ↦ lowRankMax (wignerSignMatrix n ω) r` on `GnpSample n`. -/
@[fun_prop]
theorem measurable_lowRankMax_wignerSignMatrix (n r : ℕ) :
    Measurable fun ω : GnpSample n ↦ lowRankMax (wignerSignMatrix n ω) r :=
  (measurable_lowRankMax n r).comp (measurable_wignerSignMatrix n)

/-- Bounded-differences bound for `ω ↦ lowRankMax (wignerSignMatrix n ω) r`: changing a single
coordinate `p : PairIdx n` of `ω` changes `lowRankMax (wignerSignMatrix n ω) r` by at most
`4 / √n`. -/
theorem lowRankMax_wignerSignMatrix_sub_le {n r : ℕ} {ω₁ ω₂ : GnpSample n} {p : PairIdx n}
    (hagree : ∀ q, q ≠ p → ω₁ q = ω₂ q) :
    |lowRankMax (wignerSignMatrix n ω₁) r - lowRankMax (wignerSignMatrix n ω₂) r| ≤
      4 / Real.sqrt n := by
  let a : Fin n := p.1.1
  let b : Fin n := p.1.2
  have hab : a < b := p.2
  have hdiff : ∀ i j : Fin n,
      |wignerSignMatrix n ω₁ i j - wignerSignMatrix n ω₂ i j| ≤
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 2 / Real.sqrt n else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [wignerSignMatrix_apply_self, sub_self, abs_zero]
      split_ifs <;> positivity
    · have hpair : (i = a ∧ j = b) ∨ (i = b ∧ j = a) ↔ ordPair hij = p := by
        have hp : p = ordPair (ne_of_lt hab) := (ordPair_pairIdx p).symm
        conv_rhs => rw [hp]
        exact (ordPair_eq_iff hij (ne_of_lt hab)).symm
      by_cases hor : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
      · simp only [hor, ↓reduceIte, wignerSignMatrix_apply_ne ω₁ hij,
          wignerSignMatrix_apply_ne ω₂ hij, ← sub_div, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg n)]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg n)
        calc |boolSign (ω₁ (ordPair hij)) - boolSign (ω₂ (ordPair hij))|
            ≤ |boolSign (ω₁ (ordPair hij))| + |boolSign (ω₂ (ordPair hij))| := abs_sub _ _
          _ = 2 := by simp [abs_boolSign]; norm_num
      · simp only [hor, ↓reduceIte, wignerSignMatrix_apply_ne ω₁ hij,
          wignerSignMatrix_apply_ne ω₂ hij]
        have hne : ordPair hij ≠ p := fun heq ↦ hor (hpair.mpr heq)
        rw [hagree _ hne, sub_self, abs_zero]
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n, |wignerSignMatrix n ω₁ i j - wignerSignMatrix n ω₂ i j| ≤
        4 / Real.sqrt n := by
    calc ∑ i : Fin n, ∑ j : Fin n, |wignerSignMatrix n ω₁ i j - wignerSignMatrix n ω₂ i j|
        ≤ ∑ i : Fin n, ∑ j : Fin n,
            (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 2 / Real.sqrt n else 0) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hdiff i j
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            ((if i = a ∧ j = b then 2 / Real.sqrt n else 0) +
             (if i = b ∧ j = a then 2 / Real.sqrt n else 0)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          by_cases h1 : i = a ∧ j = b
          · by_cases h2 : i = b ∧ j = a
            · exact absurd (h1.1.symm.trans h2.1) hab.ne
            · simp [h1, hab.ne]
          · by_cases h2 : i = b ∧ j = a
            · simp [h2, hab.ne]
            · simp [h1, h2]
      _ = 4 / Real.sqrt n := by
          simp_rw [Finset.sum_add_distrib]
          have hsum1 : ∑ i : Fin n, ∑ j : Fin n,
              (if i = a ∧ j = b then 2 / Real.sqrt n else 0) = 2 / Real.sqrt n := by
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hjb
                simp [hjb]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            · intro i _ hia
              simp [hia]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          have hsum2 : ∑ i : Fin n, ∑ j : Fin n,
              (if i = b ∧ j = a then 2 / Real.sqrt n else 0) = 2 / Real.sqrt n := by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro j _ hja
                simp [hja]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            · intro i _ hib
              simp [hib]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          rw [hsum1, hsum2]
          ring
  exact (abs_lowRankMax_sub_le _ _).trans hsum

end LowRankMax

/-! ### 4. Gaussian Norm Ratio `c_r` -/

section GaussianNormRatio

/-- The normalized expected Euclidean norm of a standard `r`-dimensional Gaussian vector:
`c_r = 𝔼[‖g‖₂] / √r` for `g ~ N(0, I_r)`. -/
def gaussianNormRatio (r : ℕ) : ℝ :=
  (∫ g : Fin r → ℝ, Real.sqrt (∑ i : Fin r, g i ^ 2)
      ∂Measure.pi fun _ ↦ gaussianReal 0 1) / Real.sqrt r

/-- Definitional equation for `MaxCut.gaussianNormRatio`. -/
theorem gaussianNormRatio_def (r : ℕ) :
    gaussianNormRatio r =
      (∫ g : Fin r → ℝ, Real.sqrt (∑ i : Fin r, g i ^ 2)
          ∂Measure.pi fun _ ↦ gaussianReal 0 1) / Real.sqrt r :=
  rfl

private theorem gaussianNormRatio_eq_integral_chiMeasure (r : ℕ) :
    gaussianNormRatio r =
      (∫ x : ℝ, x ∂TauCeti.Probability.chiMeasure r 1) / Real.sqrt r := by
  rw [gaussianNormRatio_def]
  congr 1
  have hmap_sq :
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).map (fun g : Fin r → ℝ ↦ ∑ i, g i ^ 2) =
        TauCeti.Probability.chiSquaredMeasure r := by
    simpa [Fintype.card_fin] using
      TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin r) (1 : NNReal)
  have hmap_chi :
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).map
          (fun g : Fin r → ℝ ↦ Real.sqrt (∑ i, g i ^ 2)) =
        TauCeti.Probability.chiMeasure r 1 := by
    have hcomp :
        (fun g : Fin r → ℝ ↦ Real.sqrt (∑ i, g i ^ 2)) =
          Real.sqrt ∘ (fun g : Fin r → ℝ ↦ ∑ i, g i ^ 2) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_sq,
      TauCeti.Probability.chiMeasure_of_scale_pos zero_lt_one]
    simp
  have hint :
      Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.chiMeasure r 1) := by
    simpa using TauCeti.Probability.integrable_pow_chiMeasure r 1 1
  have hae : AEMeasurable (fun g : Fin r → ℝ ↦ Real.sqrt (∑ i, g i ^ 2))
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) :=
    (by fun_prop : Measurable (fun g : Fin r → ℝ ↦ Real.sqrt (∑ i, g i ^ 2))).aemeasurable
  have hident := integral_map hae (f := fun x : ℝ ↦ x)
    (by rw [hmap_chi]; exact hint.aestronglyMeasurable)
  simpa [hmap_chi] using hident.symm

/-- Closed-form Gamma representation of `gaussianNormRatio r` for `1 ≤ r`:
`c_r = √(2 / r) * Γ((r + 1) / 2) / Γ(r / 2)`. -/
theorem gaussianNormRatio_eq_gamma {r : ℕ} (hr : 1 ≤ r) :
    gaussianNormRatio r =
      Real.sqrt (2 / r) * Real.Gamma (((r : ℝ) + 1) / 2) / Real.Gamma ((r : ℝ) / 2) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [gaussianNormRatio_eq_integral_chiMeasure]
  have hint := TauCeti.Probability.integral_pow_chiMeasure hr_pos zero_lt_one 1
  simp only [pow_one, one_mul, Nat.cast_one, ← Real.sqrt_eq_rpow] at hint
  rw [hint, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- For `1 ≤ r`, `0 < gaussianNormRatio r`. -/
theorem gaussianNormRatio_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < gaussianNormRatio r := by
  rw [gaussianNormRatio_eq_gamma hr]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h1 : 0 < Real.Gamma (((r : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((r : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- For every `r : ℕ`, `gaussianNormRatio r ≤ 1`. -/
theorem gaussianNormRatio_le_one (r : ℕ) :
    gaussianNormRatio r ≤ 1 := by
  rw [gaussianNormRatio_eq_integral_chiMeasure]
  have hle : ∫ x : ℝ, x ∂TauCeti.Probability.chiMeasure r 1 ≤ Real.sqrt r := by
    simpa using TauCeti.Probability.integral_id_chiMeasure_le (k := (r : ℝ)) zero_le_one
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
    exact (div_le_one hpos).mpr hle

private theorem chiMeasure_even_moment {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂TauCeti.Probability.chiMeasure r 1 =
      ∏ j ∈ Finset.range k, ((r : ℝ) + 2 * j) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hm := TauCeti.Probability.integral_pow_chiMeasure hr_pos zero_lt_one (2 * k)
  rw [one_pow, one_mul] at hm
  have hexp : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
  have h2 : (2 : ℝ) ^ (((2 * k : ℕ) : ℝ) / 2) = 2 ^ k := by
    rw [hexp, Real.rpow_natCast]
  rw [hm, h2]
  clear hm hexp h2
  induction k with
  | zero =>
    simp only [mul_zero, Nat.cast_zero, add_zero, pow_zero, one_mul]
    exact div_self (Real.Gamma_pos_of_pos (by positivity)).ne'
  | succ m ih =>
    have hshift : ((r : ℝ) + (2 * (m + 1) : ℕ)) / 2 = ((r : ℝ) + (2 * m : ℕ)) / 2 + 1 := by
      push_cast; ring
    have harg : 0 < ((r : ℝ) + (2 * m : ℕ)) / 2 := by positivity
    rw [hshift, Real.Gamma_add_one harg.ne']
    have hstep :
        (2 : ℝ) ^ (m + 1) * ((((r : ℝ) + (2 * m : ℕ)) / 2) *
            Real.Gamma (((r : ℝ) + (2 * m : ℕ)) / 2)) / Real.Gamma ((r : ℝ) / 2) =
          ((r : ℝ) + 2 * m) *
            ((2 : ℝ) ^ m * Real.Gamma (((r : ℝ) + (2 * m : ℕ)) / 2) /
              Real.Gamma ((r : ℝ) / 2)) := by
      push_cast
      ring
    rw [hstep, ih, Finset.prod_range_succ, mul_comm]

private theorem poly_approx_bounds {u : ℝ} (hu : 0 ≤ u) :
    let t := u ^ 2 - 1
    0 ≤ 1 + t / 2 - t ^ 2 / 8 + t ^ 3 / 16 - u ∧
      1 + t / 2 - t ^ 2 / 8 + t ^ 3 / 16 - u ≤ (5 / 16 : ℝ) * t ^ 4 := by
  intro t
  have hid :
      1 + t / 2 - t ^ 2 / 8 + t ^ 3 / 16 - u =
        (u - 1) ^ 4 * ((u + 2) ^ 2 + 1) / 16 := by
    dsimp only [t]
    ring
  rw [hid]
  constructor
  · positivity
  · have hquad : (u + 2) ^ 2 + 1 ≤ 5 * (u + 1) ^ 2 := by nlinarith
    have hsq1 : 1 ≤ (u + 1) ^ 2 := by nlinarith
    have hquad4 : (u + 2) ^ 2 + 1 ≤ 5 * (u + 1) ^ 4 := by nlinarith
    have hmul : (u - 1) ^ 4 * ((u + 2) ^ 2 + 1) ≤ (u - 1) ^ 4 * (5 * (u + 1) ^ 4) :=
      mul_le_mul_of_nonneg_left hquad4 (by positivity)
    have ht4 : (u - 1) ^ 4 * (5 * (u + 1) ^ 4) = 5 * t ^ 4 := by
      dsimp only [t]
      ring
    linarith

/-- Second-order asymptotic expansion of `2 * gaussianNormRatio r`:
there exists `C > 0` such that `|2 * gaussianNormRatio r - (2 - 1 / (2 * r))| ≤ C / r ^ 2`
for all `1 ≤ r`. -/
theorem two_mul_gaussianNormRatio_sub_asymp :
    ∃ C > 0, ∀ r : ℕ, 1 ≤ r →
      |2 * gaussianNormRatio r - (2 - 1 / (2 * (r : ℝ)))| ≤ C / (r : ℝ) ^ 2 := by
  refine ⟨37, by norm_num, fun r hr ↦ ?_⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hsq_r : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
  let μ := TauCeti.Probability.chiMeasure r 1
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by positivity) zero_lt_one
  have hm2 : ∫ x : ℝ, x ^ 2 ∂μ = r := by
    simp [μ]
  have hm4 : ∫ x : ℝ, x ^ 4 ∂μ = (r : ℝ) * (r + 2) := by
    have h := chiMeasure_even_moment hr 2
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, mul_zero,
      add_zero, Nat.cast_one, mul_one] at h
    exact h
  have hm6 : ∫ x : ℝ, x ^ 6 ∂μ = (r : ℝ) * (r + 2) * (r + 4) := by
    have h := chiMeasure_even_moment hr 3
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, mul_zero,
      add_zero, Nat.cast_one, mul_one, Nat.cast_ofNat] at h
    simpa [show (2 * 3 : ℕ) = 6 by rfl, show (2 * 2 : ℝ) = 4 by norm_num] using h
  have hm8 : ∫ x : ℝ, x ^ 8 ∂μ = (r : ℝ) * (r + 2) * (r + 4) * (r + 6) := by
    have h := chiMeasure_even_moment hr 4
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, mul_zero,
      add_zero, Nat.cast_one, mul_one, Nat.cast_ofNat] at h
    simpa [show (2 * 4 : ℕ) = 8 by rfl, show (2 * 3 : ℝ) = 6 by norm_num,
      show (2 * 2 : ℝ) = 4 by norm_num] using h
  have hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ :=
    fun k ↦ TauCeti.Probability.integrable_pow_chiMeasure r 1 k
  have h0 : ∫ _ : ℝ, (1 : ℝ) ∂μ = 1 := by simp
  have hu_int : ∫ x : ℝ, x / Real.sqrt r ∂μ = gaussianNormRatio r := by
    rw [gaussianNormRatio_eq_integral_chiMeasure, integral_div]
  let p : ℝ → ℝ := fun x ↦
    1 + (x ^ 2 / r - 1) / 2 - (x ^ 2 / r - 1) ^ 2 / 8 + (x ^ 2 / r - 1) ^ 3 / 16 -
      x / Real.sqrt r
  let q : ℝ → ℝ := fun x ↦ (5 / 16 : ℝ) * (x ^ 2 / r - 1) ^ 4
  let c0 : ℝ := 1 - 1 / 2 - 1 / 8 - 1 / 16
  let c2 : ℝ := 1 / (2 * (r : ℝ)) + 1 / (4 * (r : ℝ)) + 3 / (16 * (r : ℝ))
  let c4 : ℝ := -1 / (8 * (r : ℝ) ^ 2) - 3 / (16 * (r : ℝ) ^ 2)
  let c6 : ℝ := 1 / (16 * (r : ℝ) ^ 3)
  let d0 : ℝ := 1
  let d2 : ℝ := -4 / (r : ℝ)
  let d4 : ℝ := 6 / (r : ℝ) ^ 2
  let d6 : ℝ := -4 / (r : ℝ) ^ 3
  let d8 : ℝ := 1 / (r : ℝ) ^ 4
  have hp_fun : p = fun x : ℝ ↦
      ((c0 * 1 + c2 * x ^ 2) + (c4 * x ^ 4 + c6 * x ^ 6)) - x / Real.sqrt r := by
    funext x
    dsimp only [p, c0, c2, c4, c6]
    ring
  have hq_fun : q = fun x : ℝ ↦
      (5 / 16 : ℝ) * ((d0 * 1 + d2 * x ^ 2) + (d4 * x ^ 4 + (d6 * x ^ 6 + d8 * x ^ 8))) := by
    funext x
    dsimp only [q, d0, d2, d4, d6, d8]
    ring
  have hi0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := by simp
  have hi1 : Integrable (fun x : ℝ ↦ x / Real.sqrt r) μ := by
    simpa using (hint 1).div_const (Real.sqrt r)
  have hp1 : Integrable (fun x : ℝ ↦ c0 * 1 + c2 * x ^ 2) μ :=
    (hi0.const_mul c0).add ((hint 2).const_mul c2)
  have hp2 : Integrable (fun x : ℝ ↦ c4 * x ^ 4 + c6 * x ^ 6) μ :=
    ((hint 4).const_mul c4).add ((hint 6).const_mul c6)
  have hp12 :
      Integrable (fun x : ℝ ↦ (c0 * 1 + c2 * x ^ 2) + (c4 * x ^ 4 + c6 * x ^ 6)) μ :=
    hp1.add hp2
  have hq1 : Integrable (fun x : ℝ ↦ d0 * 1 + d2 * x ^ 2) μ :=
    (hi0.const_mul d0).add ((hint 2).const_mul d2)
  have hq3 : Integrable (fun x : ℝ ↦ d6 * x ^ 6 + d8 * x ^ 8) μ :=
    ((hint 6).const_mul d6).add ((hint 8).const_mul d8)
  have hq2 : Integrable (fun x : ℝ ↦ d4 * x ^ 4 + (d6 * x ^ 6 + d8 * x ^ 8)) μ :=
    ((hint 4).const_mul d4).add hq3
  have hq12 :
      Integrable
        (fun x : ℝ ↦ (d0 * 1 + d2 * x ^ 2) + (d4 * x ^ 4 + (d6 * x ^ 6 + d8 * x ^ 8))) μ :=
    hq1.add hq2
  have hp_int : Integrable p μ := by
    rw [hp_fun]
    exact hp12.sub hi1
  have hq_int : Integrable q μ := by
    rw [hq_fun]
    exact hq12.const_mul (5 / 16 : ℝ)
  have hp_int_eq :
      ∫ x : ℝ, p x ∂μ =
        1 - 1 / (4 * (r : ℝ)) + 1 / (2 * (r : ℝ) ^ 2) - gaussianNormRatio r := by
    rw [hp_fun]
    dsimp only
    rw [integral_sub hp12 hi1, integral_add hp1 hp2,
      integral_add (hi0.const_mul c0) ((hint 2).const_mul c2),
      integral_add ((hint 4).const_mul c4) ((hint 6).const_mul c6),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      h0, hm2, hm4, hm6, hu_int]
    dsimp only [c0, c2, c4, c6]
    field_simp
    ring
  have hq_int_eq :
      ∫ x : ℝ, q x ∂μ = (5 / 16 : ℝ) * ((12 * (r : ℝ) + 48) / (r : ℝ) ^ 3) := by
    rw [hq_fun]
    dsimp only
    rw [integral_const_mul, integral_add hq1 hq2,
      integral_add (hi0.const_mul d0) ((hint 2).const_mul d2),
      integral_add ((hint 4).const_mul d4) hq3,
      integral_add ((hint 6).const_mul d6) ((hint 8).const_mul d8),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, h0, hm2, hm4, hm6, hm8]
    dsimp only [d0, d2, d4, d6, d8]
    field_simp
    ring
  have hae_pos : ∀ᵐ x ∂μ, 0 < x := TauCeti.Probability.ae_pos_chiMeasure hr_pos
  have hae_bounds : ∀ᵐ x ∂μ, 0 ≤ p x ∧ p x ≤ q x := by
    filter_upwards [hae_pos] with x hx
    have hu : 0 ≤ x / Real.sqrt r := div_nonneg hx.le (Real.sqrt_nonneg r)
    have htu : (x / Real.sqrt r) ^ 2 - 1 = x ^ 2 / r - 1 := by
      rw [div_pow, Real.sq_sqrt hr_pos.le]
    simpa [p, q, htu] using poly_approx_bounds hu
  have hp_nonneg : 0 ≤ ∫ x : ℝ, p x ∂μ :=
    integral_nonneg_of_ae (hae_bounds.mono fun _ h ↦ h.1)
  have hp_le_q : ∫ x : ℝ, p x ∂μ ≤ ∫ x : ℝ, q x ∂μ :=
    integral_mono_ae hp_int hq_int (hae_bounds.mono fun _ h ↦ h.2)
  rw [hp_int_eq] at hp_nonneg hp_le_q
  rw [hq_int_eq] at hp_le_q
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq_bound :
      (5 / 16 : ℝ) * ((12 * (r : ℝ) + 48) / (r : ℝ) ^ 3) ≤ 75 / 4 * (1 / (r : ℝ) ^ 2) := by
    have hnum : 12 * (r : ℝ) + 48 ≤ 60 * (r : ℝ) := by linarith
    have hdiv : (12 * (r : ℝ) + 48) / (r : ℝ) ^ 3 ≤ (60 * (r : ℝ)) / (r : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hmul :
        (5 / 16 : ℝ) * ((12 * (r : ℝ) + 48) / (r : ℝ) ^ 3) ≤
          (5 / 16 : ℝ) * ((60 * (r : ℝ)) / (r : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hdiv (by norm_num)
    have hsimp : (5 / 16 : ℝ) * ((60 * (r : ℝ)) / (r : ℝ) ^ 3) = 75 / 4 * (1 / (r : ℝ) ^ 2) := by
      field_simp
      ring
    linarith
  have hinv_nonneg : 0 ≤ 1 / (r : ℝ) ^ 2 := by positivity
  have hdiff_id :
      1 - 1 / (4 * (r : ℝ)) + 1 / (2 * (r : ℝ) ^ 2) - gaussianNormRatio r =
        (1 / 2) * (1 / (r : ℝ) ^ 2 - (2 * gaussianNormRatio r - (2 - 1 / (2 * (r : ℝ))))) := by
    ring
  rw [hdiff_id] at hp_nonneg hp_le_q
  have hupper : 2 * gaussianNormRatio r - (2 - 1 / (2 * (r : ℝ))) ≤ 37 / (r : ℝ) ^ 2 := by
    have hle : 2 * gaussianNormRatio r - (2 - 1 / (2 * (r : ℝ))) ≤ 1 / (r : ℝ) ^ 2 := by linarith
    have h37 : 1 / (r : ℝ) ^ 2 ≤ 37 / (r : ℝ) ^ 2 := by
      have heq : 37 / (r : ℝ) ^ 2 = 37 * (1 / (r : ℝ) ^ 2) := by ring
      linarith
    linarith
  have hlower : -(37 / (r : ℝ) ^ 2) ≤ 2 * gaussianNormRatio r - (2 - 1 / (2 * (r : ℝ))) := by
    have heq : 37 / (r : ℝ) ^ 2 = 37 * (1 / (r : ℝ) ^ 2) := by ring
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

end GaussianNormRatio

end

end MaxCut
