module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Hamid Reza Moradi, "More
   inner product bounds with applications", arXiv:2601.01555, https://arxiv.org/abs/2601.01555.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Papers.arxiv_2601_01555.InnerProductBounds
public import TauCeti.Analysis.InnerProductSpace.Modulus

import Mathlib.Topology.Algebra.Monoid

/-!
# Numerical Radius Bounds for Operator Matrices

Formalization of the general `n × n` operator-matrix numerical radius bounds in Section 3 of
*More inner product bounds with applications* (`arXiv:2601.01555v1`) by Mohammad Sababheh and
Hamid Reza Moradi.

## Main declarations

* `Papers.arxiv_2601_01555.opMatrix`: bounded linear operator on `PiLp 2 H` induced by a
  matrix of bounded operators `T i j : H j →L[ℂ] H i`.
* `Papers.arxiv_2601_01555.alphaMatrix` and
  `Papers.arxiv_2601_01555.numericalRadius_opMatrix_le_alpha`: upper bound on
  `(opMatrix T).numericalRadius` via the upper-triangular matrix `alphaMatrix T`.
* `Papers.arxiv_2601_01555.numericalRadius_alphaMatrix_le_abuOmar` and
  `Papers.arxiv_2601_01555.numericalRadius_abuOmarMatrix_le_opNormMatrix`: refinement chain
  comparing `(alphaMatrix T).numericalRadius` against the Abu-Omar–Kittaneh and Hou–Du bounds.
* `Papers.arxiv_2601_01555.betaMatrix` and
  `Papers.arxiv_2601_01555.numericalRadius_opMatrix_le_beta`: second upper bound on
  `(opMatrix T).numericalRadius` via `betaMatrix T`.

## Source correspondence

Cites `Inner_w_Mixed.tex` (`arXiv:2601.01555v1`, Section 3):
* `\label{5}`: `Papers.arxiv_2601_01555.numericalRadius_opMatrix_le_alpha`.
* Remark after Theorem 3.1: `Papers.arxiv_2601_01555.alphaEntry_le_abuOmarUpperEntry`,
  `Papers.arxiv_2601_01555.numericalRadius_abuOmarUpperMatrix_eq_abuOmarMatrix`,
  `Papers.arxiv_2601_01555.numericalRadius_alphaMatrix_le_abuOmar`,
  `Papers.arxiv_2601_01555.numericalRadius_abuOmarMatrix_le_opNormMatrix`.
* `\label{6}`: `Papers.arxiv_2601_01555.numericalRadius_opMatrix_le_beta`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2601_01555

section OpMatrixDef

/-- Bounded linear operator on the Hilbert direct sum `PiLp 2 H` associated with an `n × n`
operator matrix `T i j : H j →L[ℂ] H i`. -/
def opMatrix {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    PiLp 2 H →L[ℂ] PiLp 2 H where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin n, T i j (x j)
  map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    simp only [PiLp.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
  cont := (PiLp.continuous_toLp 2 H).comp <| continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      (T i j).continuous.comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 H))

/-- Definitional unfolding of `opMatrix`. -/
theorem opMatrix_def {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    opMatrix T =
      { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin n, T i j (x j)
        map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
          simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
          simp only [PiLp.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
        cont := (PiLp.continuous_toLp 2 H).comp <| continuous_pi fun i ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            (T i j).continuous.comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 H)) } :=
  rfl

/-- Coordinate evaluation of `opMatrix T x`. -/
@[simp]
theorem opMatrix_apply {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (x : PiLp 2 H) (i : Fin n) :
    opMatrix T x i = ∑ j : Fin n, T i j (x j) :=
  rfl

/-- Inner product expansion `⟪y, opMatrix T x⟫_ℂ = ∑ i, ∑ j, ⟪y i, T i j (x j)⟫_ℂ`. -/
theorem inner_opMatrix_apply {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (y x : PiLp 2 H) :
    ⟪y, opMatrix T x⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, ⟪y i, T i j (x j)⟫_ℂ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [opMatrix_apply, inner_sum]

/-- Composition of two operator matrices follows block-matrix multiplication. -/
theorem opMatrix_comp_opMatrix {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (S T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    opMatrix S ∘L opMatrix T = opMatrix fun i j ↦ ∑ k : Fin n, S i k ∘L T k j := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, opMatrix_apply, sum_apply, map_sum]
  rw [Finset.sum_comm]

end OpMatrixDef

section MatrixEntries

/-- Real entry `α i j` in the first operator-matrix numerical radius bound. -/
def alphaEntry {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) : ℝ :=
  if i = j then (T i i).numericalRadius
  else if i < j then
    √(((T i j).modulus + Complex.I • ((T j i)†).modulus).numericalRadius *
      (((T i j)†).modulus + Complex.I • (T j i).modulus).numericalRadius +
      ‖T i j‖ * ‖T j i‖ + (T j i ∘L T i j).numericalRadius)
  else 0

/-- Definitional unfolding of `alphaEntry`. -/
theorem alphaEntry_def {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    alphaEntry T i j =
      if i = j then (T i i).numericalRadius
      else if i < j then
        √(((T i j).modulus + Complex.I • ((T j i)†).modulus).numericalRadius *
          (((T i j)†).modulus + Complex.I • (T j i).modulus).numericalRadius +
          ‖T i j‖ * ‖T j i‖ + (T j i ∘L T i j).numericalRadius)
      else 0 :=
  rfl

/-- Complex `n × n` upper-triangular comparison matrix `[α i j]` for `T`. -/
def alphaMatrix {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ((alphaEntry T i j : ℝ) : ℂ)

/-- Definitional unfolding of `alphaMatrix`. -/
theorem alphaMatrix_def {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    alphaMatrix T = Matrix.of fun i j ↦ ((alphaEntry T i j : ℝ) : ℂ) :=
  rfl

/-- Entry evaluation of `alphaMatrix`. -/
@[simp]
theorem alphaMatrix_apply {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    alphaMatrix T i j = ((alphaEntry T i j : ℝ) : ℂ) :=
  rfl

/-- Real entry `β i j` in the second operator-matrix numerical radius bound. -/
def betaEntry {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) : ℝ :=
  if i = j then (T i i).numericalRadius
  else if i < j then
    √(((T i j).modulus + Complex.I • ((T j i)†).modulus).numericalRadius *
      (((T i j)†).modulus + Complex.I • (T j i).modulus).numericalRadius +
      (1 / 2 : ℝ) * ‖(T i j).modulus ^ 2 + ((T j i)†).modulus ^ 2‖ +
      (T j i ∘L T i j).numericalRadius)
  else 0

/-- Definitional unfolding of `betaEntry`. -/
theorem betaEntry_def {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    betaEntry T i j =
      if i = j then (T i i).numericalRadius
      else if i < j then
        √(((T i j).modulus + Complex.I • ((T j i)†).modulus).numericalRadius *
          (((T i j)†).modulus + Complex.I • (T j i).modulus).numericalRadius +
          (1 / 2 : ℝ) * ‖(T i j).modulus ^ 2 + ((T j i)†).modulus ^ 2‖ +
          (T j i ∘L T i j).numericalRadius)
      else 0 :=
  rfl

/-- Complex `n × n` upper-triangular comparison matrix `[β i j]` for `T`. -/
def betaMatrix {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ((betaEntry T i j : ℝ) : ℂ)

/-- Definitional unfolding of `betaMatrix`. -/
theorem betaMatrix_def {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    betaMatrix T = Matrix.of fun i j ↦ ((betaEntry T i j : ℝ) : ℂ) :=
  rfl

/-- Entry evaluation of `betaMatrix`. -/
@[simp]
theorem betaMatrix_apply {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    betaMatrix T i j = ((betaEntry T i j : ℝ) : ℂ) :=
  rfl

/-- Real entry `γ i j` in the upper-triangular Abu-Omar–Kittaneh intermediate matrix. -/
def abuOmarUpperEntry {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) : ℝ :=
  if i = j then (T i i).numericalRadius
  else if i < j then ‖T i j‖ + ‖T j i‖
  else 0

/-- Definitional unfolding of `abuOmarUpperEntry`. -/
theorem abuOmarUpperEntry_def {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    abuOmarUpperEntry T i j =
      if i = j then (T i i).numericalRadius
      else if i < j then ‖T i j‖ + ‖T j i‖
      else 0 :=
  rfl

/-- Complex `n × n` upper-triangular Abu-Omar–Kittaneh intermediate matrix `[γ i j]`. -/
def abuOmarUpperMatrix {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ((abuOmarUpperEntry T i j : ℝ) : ℂ)

/-- Definitional unfolding of `abuOmarUpperMatrix`. -/
theorem abuOmarUpperMatrix_def {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    abuOmarUpperMatrix T = Matrix.of fun i j ↦ ((abuOmarUpperEntry T i j : ℝ) : ℂ) :=
  rfl

/-- Entry evaluation of `abuOmarUpperMatrix`. -/
@[simp]
theorem abuOmarUpperMatrix_apply {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    abuOmarUpperMatrix T i j = ((abuOmarUpperEntry T i j : ℝ) : ℂ) :=
  rfl

/-- Real entry `t i j` (`ω(T i i)` on the diagonal, `‖T i j‖` off the diagonal) in the
Abu-Omar–Kittaneh operator-matrix numerical radius bound. -/
def abuOmarEntry {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) : ℝ :=
  if i = j then (T i i).numericalRadius else ‖T i j‖

/-- Definitional unfolding of `abuOmarEntry`. -/
theorem abuOmarEntry_def {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    abuOmarEntry T i j = if i = j then (T i i).numericalRadius else ‖T i j‖ :=
  rfl

/-- Complex `n × n` Abu-Omar–Kittaneh comparison matrix `[t i j]`. -/
def abuOmarMatrix {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ((abuOmarEntry T i j : ℝ) : ℂ)

/-- Definitional unfolding of `abuOmarMatrix`. -/
theorem abuOmarMatrix_def {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    abuOmarMatrix T = Matrix.of fun i j ↦ ((abuOmarEntry T i j : ℝ) : ℂ) :=
  rfl

/-- Entry evaluation of `abuOmarMatrix`. -/
@[simp]
theorem abuOmarMatrix_apply {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    abuOmarMatrix T i j = ((abuOmarEntry T i j : ℝ) : ℂ) :=
  rfl

end MatrixEntries

section Helpers

private lemma norm_eq_one_of_sq_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa using h)

private lemma real_mul_add_mul_sq_le' {a₁ a₂ b₁ b₂ : ℝ} :
    (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
  have h : 0 ≤ (a₁ * b₂ - a₂ * b₁) ^ 2 := sq_nonneg _
  linarith

private lemma alphaEntry_nonneg {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    0 ≤ alphaEntry T i j := by
  rw [alphaEntry_def]
  split_ifs
  · exact (T i i).numericalRadius_nonneg
  · exact Real.sqrt_nonneg _
  · exact le_rfl

private lemma betaEntry_nonneg {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    0 ≤ betaEntry T i j := by
  rw [betaEntry_def]
  split_ifs
  · exact (T i i).numericalRadius_nonneg
  · exact Real.sqrt_nonneg _
  · exact le_rfl

private lemma abuOmarUpperEntry_nonneg {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    0 ≤ abuOmarUpperEntry T i j := by
  rw [abuOmarUpperEntry_def]
  split_ifs
  · exact (T i i).numericalRadius_nonneg
  · exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  · exact le_rfl

private lemma abuOmarEntry_nonneg {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    0 ≤ abuOmarEntry T i j := by
  rw [abuOmarEntry_def]
  split_ifs
  · exact (T i i).numericalRadius_nonneg
  · exact norm_nonneg _

private lemma sum_sum_eq_diag_add_lt {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, f i j =
      (∑ j : Fin n, f j j) + ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j + f j i else 0 := by
  have hsplit : ∀ i j : Fin n, f i j =
      (if i = j then f i j else 0) +
        ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.asymm]
    · simp
    · simp [h, h.ne', h.asymm]
  have hsum1 : ∑ i : Fin n, ∑ j : Fin n, f i j =
      (∑ i : Fin n, ∑ j : Fin n, if i = j then f i j else 0) +
        ((∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0)) := by
    calc ∑ i : Fin n, ∑ j : Fin n, f i j
        = ∑ i : Fin n, ∑ j : Fin n,
            ((if i = j then f i j else 0) +
              ((if i < j then f i j else 0) + (if j < i then f i j else 0))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
      _ = (∑ i : Fin n, ∑ j : Fin n, if i = j then f i j else 0) +
            ((∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
              (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0)) := by
          simp only [Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then f i j else 0) = ∑ j : Fin n, f j j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hlower : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f j i else 0 :=
    Finset.sum_comm
  have hlt_comb :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then f j i else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j + f j i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  linarith

private lemma inner_ofReal_matrix_absVec {n : ℕ} (A : Fin n → Fin n → ℝ) (r : Fin n → ℝ) :
    ⟪WithLp.toLp 2 (fun i : Fin n ↦ ((r i : ℝ) : ℂ)),
        (Matrix.of fun i j : Fin n ↦ ((A i j : ℝ) : ℂ)).toEuclideanLin
          (WithLp.toLp 2 (fun i : Fin n ↦ ((r i : ℝ) : ℂ)))⟫_ℂ =
      ((∑ i : Fin n, ∑ j : Fin n, A i j * r i * r j : ℝ) : ℂ) := by
  rw [PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, RCLike.inner_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.conj_ofReal]
  ring

private lemma numericalRadius_opMatrix_le_of_entry_bound {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (M : Fin n → Fin n → ℝ)
    (hM_nn : ∀ i j, 0 ≤ M i j)
    (hM_diag : ∀ j, (T j j).numericalRadius ≤ M j j)
    (hM_lt : ∀ i j, i < j → ∀ (x : H j) (y : H i),
      ‖⟪T i j x, y⟫_ℂ‖ + ‖⟪T j i y, x⟫_ℂ‖ ≤ M i j * ‖x‖ * ‖y‖) :
    (opMatrix T).numericalRadius ≤
      (Matrix.of fun i j ↦ ((M i j : ℝ) : ℂ)).numericalRadius := by
  set Mat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ((M i j : ℝ) : ℂ)
  refine ContinuousLinearMap.numericalRadius_le_iff (Matrix.numericalRadius_nonneg Mat) |>.mpr ?_
  intro x hx
  set u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ ((‖x i‖ : ℝ) : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    refine norm_eq_one_of_sq_one ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hx_sq : ∑ i : Fin n, ‖x i‖ ^ 2 = 1 := by
      rw [← PiLp.norm_sq_eq_of_L2, hx, one_pow]
    simpa [u] using hx_sq
  have hstep1 : ‖⟪x, opMatrix T x⟫_ℂ‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖⟪T i j (x j), x i⟫_ℂ‖ := by
    rw [inner_opMatrix_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_inner_symm]
  have hstep2 :
      ∑ i : Fin n, ∑ j : Fin n, ‖⟪T i j (x j), x i⟫_ℂ‖ ≤
        ∑ i : Fin n, ∑ j : Fin n, M i j * ‖x i‖ * ‖x j‖ := by
    rw [sum_sum_eq_diag_add_lt (fun i j ↦ ‖⟪T i j (x j), x i⟫_ℂ‖),
      sum_sum_eq_diag_add_lt (fun i j ↦ M i j * ‖x i‖ * ‖x j‖)]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    · rw [norm_inner_symm]
      calc ‖⟪x j, T j j (x j)⟫_ℂ‖
          ≤ (T j j).numericalRadius * ‖x j‖ ^ 2 :=
            (T j j).norm_inner_apply_self_le_numericalRadius (x j)
        _ ≤ M j j * ‖x j‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hM_diag j) (sq_nonneg _)
        _ = M j j * ‖x j‖ * ‖x j‖ := by ring
    · split_ifs with hij
      · calc ‖⟪T i j (x j), x i⟫_ℂ‖ + ‖⟪T j i (x i), x j⟫_ℂ‖
            ≤ M i j * ‖x j‖ * ‖x i‖ := hM_lt i j hij (x j) (x i)
          _ ≤ M i j * ‖x i‖ * ‖x j‖ + M j i * ‖x j‖ * ‖x i‖ := by
              have hji : 0 ≤ M j i * ‖x j‖ * ‖x i‖ :=
                mul_nonneg (mul_nonneg (hM_nn j i) (norm_nonneg _)) (norm_nonneg _)
              linarith
      · exact le_rfl
  have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * ‖x i‖ * ‖x j‖ :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hM_nn i j) (norm_nonneg _)) (norm_nonneg _)
  have hmat_eq : ‖⟪u, Mat.toEuclideanLin u⟫_ℂ‖ =
      ∑ i : Fin n, ∑ j : Fin n, M i j * ‖x i‖ * ‖x j‖ := by
    rw [inner_ofReal_matrix_absVec M (fun i ↦ ‖x i‖), Complex.norm_real,
      Real.norm_of_nonneg hsum_nn]
  exact (hstep1.trans hstep2).trans <|
    hmat_eq.symm.trans_le (Matrix.norm_le_numericalRadius_of_mem
      (Matrix.mem_numericalRange_iff.mpr ⟨u, hu_norm, rfl⟩))

private lemma norm_inner_ofReal_matrix_le {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (x : EuclideanSpace ℂ (Fin n)) :
    ‖⟪x, (Matrix.of fun i j : Fin n ↦ ((A i j : ℝ) : ℂ)).toEuclideanLin x⟫_ℂ‖ ≤
      ∑ i : Fin n, ∑ j : Fin n, A i j * ‖x i‖ * ‖x j‖ := by
  have hinner :
      ⟪x, (Matrix.of fun i j : Fin n ↦ ((A i j : ℝ) : ℂ)).toEuclideanLin x⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n, ((A i j : ℝ) : ℂ) * star (x i) * x j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, RCLike.inner_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((A i j : ℝ) : ℂ) * x.ofLp j * star (x.ofLp i) =
      ((A i j : ℝ) : ℂ) * star (x.ofLp i) * x.ofLp j
    ring
  rw [hinner]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA_nn i j), norm_star]

private lemma numericalRadius_ofReal_matrix_le_of_quad_le {n : ℕ}
    (A B : Fin n → Fin n → ℝ) (hA_nn : ∀ i j, 0 ≤ A i j) (hB_nn : ∀ i j, 0 ≤ B i j)
    (hquad : ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i) →
      ∑ i : Fin n, ∑ j : Fin n, A i j * r i * r j ≤
        ∑ i : Fin n, ∑ j : Fin n, B i j * r i * r j) :
    (Matrix.of fun i j : Fin n ↦ ((A i j : ℝ) : ℂ)).numericalRadius ≤
      (Matrix.of fun i j : Fin n ↦ ((B i j : ℝ) : ℂ)).numericalRadius := by
  set MatA : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ((A i j : ℝ) : ℂ)
  set MatB : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ((B i j : ℝ) : ℂ)
  refine (Matrix.numericalRadius_le_iff (Matrix.numericalRadius_nonneg MatB)).mpr ?_
  simp only [Matrix.mem_numericalRange_iff]
  rintro _ ⟨x, hx, rfl⟩
  set u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ ((‖x i‖ : ℝ) : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    refine norm_eq_one_of_sq_one ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hx_sq : ∑ i : Fin n, ‖x i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq x, hx, one_pow]
    simpa [u] using hx_sq
  have hB_sum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, B i j * ‖x i‖ * ‖x j‖ :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hB_nn i j) (norm_nonneg _)) (norm_nonneg _)
  have hB_eq : ‖⟪u, MatB.toEuclideanLin u⟫_ℂ‖ =
      ∑ i : Fin n, ∑ j : Fin n, B i j * ‖x i‖ * ‖x j‖ := by
    rw [inner_ofReal_matrix_absVec B (fun i ↦ ‖x i‖), Complex.norm_real,
      Real.norm_of_nonneg hB_sum_nn]
  calc ‖⟪x, MatA.toEuclideanLin x⟫_ℂ‖
      ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * ‖x i‖ * ‖x j‖ :=
        norm_inner_ofReal_matrix_le A hA_nn x
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, B i j * ‖x i‖ * ‖x j‖ :=
        hquad (fun i ↦ ‖x i‖) (fun i ↦ norm_nonneg (x i))
    _ = ‖⟪u, MatB.toEuclideanLin u⟫_ℂ‖ := hB_eq.symm
    _ ≤ MatB.numericalRadius :=
        Matrix.norm_le_numericalRadius_of_mem (Matrix.mem_numericalRange_iff.mpr ⟨u, hu_norm, rfl⟩)

end Helpers

section MainTheorems

/-- First numerical radius bound for an `n × n` operator matrix:
`(opMatrix T).numericalRadius ≤ (alphaMatrix T).numericalRadius`. -/
theorem numericalRadius_opMatrix_le_alpha {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    (opMatrix T).numericalRadius ≤ (alphaMatrix T).numericalRadius := by
  rw [alphaMatrix_def]
  refine numericalRadius_opMatrix_le_of_entry_bound T (alphaEntry T)
    (alphaEntry_nonneg T) (fun j ↦ by simp [alphaEntry_def])
    (fun i j hij x y ↦ ?_)
  have hne : i ≠ j := hij.ne
  have hex := norm_inner_add_norm_inner_le_sqrt_numericalRadius (T i j) (T j i) x y
  simpa [alphaEntry_def, hne, hij] using hex

/-- Entrywise comparison between `alphaEntry T` and `abuOmarUpperEntry T`. -/
theorem alphaEntry_le_abuOmarUpperEntry {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) (i j : Fin n) :
    alphaEntry T i j ≤ abuOmarUpperEntry T i j := by
  rw [alphaEntry_def, abuOmarUpperEntry_def]
  split_ifs
  · exact le_rfl
  · exact (lemma21_bound_le_bhunia_bound (T i j) (T j i)).trans
      (bhunia_bound_le_add_norm (T i j) (T j i))
  · exact le_rfl

/-- The upper-triangular Abu-Omar–Kittaneh matrix `abuOmarUpperMatrix T` has the same numerical
radius as the symmetric-support Abu-Omar–Kittaneh matrix `abuOmarMatrix T`. -/
theorem numericalRadius_abuOmarUpperMatrix_eq_abuOmarMatrix {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    (abuOmarUpperMatrix T).numericalRadius = (abuOmarMatrix T).numericalRadius := by
  have hquad : ∀ r : Fin n → ℝ,
      ∑ i : Fin n, ∑ j : Fin n, abuOmarUpperEntry T i j * r i * r j =
        ∑ i : Fin n, ∑ j : Fin n, abuOmarEntry T i j * r i * r j := by
    intro r
    rw [sum_sum_eq_diag_add_lt (fun i j ↦ abuOmarUpperEntry T i j * r i * r j),
      sum_sum_eq_diag_add_lt (fun i j ↦ abuOmarEntry T i j * r i * r j)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [abuOmarUpperEntry_def, abuOmarEntry_def]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · have hne1 : i ≠ j := hij.ne
        have hne2 : j ≠ i := hij.ne'
        have hnlt : ¬ j < i := hij.asymm
        simp only [abuOmarUpperEntry_def, abuOmarEntry_def, hne1, hne2, hij, hnlt, ↓reduceIte,
          zero_mul]
        ring
      · rfl
  rw [abuOmarUpperMatrix_def, abuOmarMatrix_def]
  exact le_antisymm
    (numericalRadius_ofReal_matrix_le_of_quad_le (abuOmarUpperEntry T) (abuOmarEntry T)
      (abuOmarUpperEntry_nonneg T) (abuOmarEntry_nonneg T) fun r _ ↦ (hquad r).le)
    (numericalRadius_ofReal_matrix_le_of_quad_le (abuOmarEntry T) (abuOmarUpperEntry T)
      (abuOmarEntry_nonneg T) (abuOmarUpperEntry_nonneg T) fun r _ ↦ (hquad r).ge)

/-- Refinement of the Abu-Omar–Kittaneh inequality:
`(alphaMatrix T).numericalRadius ≤ (abuOmarMatrix T).numericalRadius`. -/
theorem numericalRadius_alphaMatrix_le_abuOmar {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    (alphaMatrix T).numericalRadius ≤ (abuOmarMatrix T).numericalRadius := by
  have hle : (alphaMatrix T).numericalRadius ≤ (abuOmarUpperMatrix T).numericalRadius := by
    rw [alphaMatrix_def, abuOmarUpperMatrix_def]
    refine numericalRadius_ofReal_matrix_le_of_quad_le (alphaEntry T) (abuOmarUpperEntry T)
      (alphaEntry_nonneg T) (abuOmarUpperEntry_nonneg T) fun r hr ↦ ?_
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (alphaEntry_le_abuOmarUpperEntry T i j) (hr i)) (hr j)
  exact hle.trans_eq (numericalRadius_abuOmarUpperMatrix_eq_abuOmarMatrix T)

/-- Refinement of Hou and Du's inequality:
`(abuOmarMatrix T).numericalRadius ≤ (Matrix.of fun i j ↦ (‖T i j‖ : ℂ)).numericalRadius`. -/
theorem numericalRadius_abuOmarMatrix_le_opNormMatrix {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    (abuOmarMatrix T).numericalRadius ≤
      (Matrix.of fun i j : Fin n ↦ (‖T i j‖ : ℂ)).numericalRadius := by
  rw [abuOmarMatrix_def]
  refine numericalRadius_ofReal_matrix_le_of_quad_le (abuOmarEntry T) (fun i j ↦ ‖T i j‖)
    (abuOmarEntry_nonneg T) (fun i j ↦ norm_nonneg (T i j)) fun r hr ↦ ?_
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hr i)) (hr j)
  rw [abuOmarEntry_def]
  split_ifs with hij
  · subst hij
    exact (T i i).numericalRadius_le_opNorm
  · exact le_rfl

/-- Second numerical radius bound for an `n × n` operator matrix:
`(opMatrix T).numericalRadius ≤ (betaMatrix T).numericalRadius`. -/
theorem numericalRadius_opMatrix_le_beta {n : ℕ} {H : Fin n → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (T : ∀ i j : Fin n, H j →L[ℂ] H i) :
    (opMatrix T).numericalRadius ≤ (betaMatrix T).numericalRadius := by
  rw [betaMatrix_def]
  refine numericalRadius_opMatrix_le_of_entry_bound T (betaEntry T)
    (betaEntry_nonneg T) (fun j ↦ by simp [betaEntry_def])
    (fun i j hij x y ↦ ?_)
  have hne : i ≠ j := hij.ne
  have hex := norm_inner_add_norm_inner_le_sqrt_half_norm_sq (T i j) (T j i) x y
  simpa [betaEntry_def, hne, hij] using hex

end MainTheorems

end Papers.arxiv_2601_01555
