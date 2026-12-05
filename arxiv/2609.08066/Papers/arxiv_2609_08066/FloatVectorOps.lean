module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.FloatModel
public import Papers.arxiv_2609_08066.MatrixNorms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Floating-Point Vector and Matrix Operations and Higham Norm Bounds

This module defines the concrete permutation-ordered and left-to-right floating-point vector and
matrix operations used throughout `arXiv:2609.08066`, together with their dyadic scaling
equivariance and Higham forward error bounds in both componentwise absolute value and Euclidean /
spectral norms:

1. **Inner products and matrix-vector products**: `flDotPermOp`, `flDotOp`, `FlDotPermWithin`,
   `flMulVecPermOp`, `flMulVecOp`, `FlMulVecPermWithin`, componentwise `γ_n` bounds, and Euclidean
   norm bounds `abs_flDotPermOp_sub_dotProduct_le_norm`, `norm_flMulVecPermOp_sub_mulVec_le`.
2. **Vector updates**: `flAxpyOp`, `flSubAxpyOp`, `flScaleVecOp`, `flDivVecOp`, `flSubVecOp`,
   `FlAxpyWithin`, `FlSubAxpyWithin`, dyadic scaling equivariance, and `flSubAxpyOp` rounding-error
   bounds.
3. **Block matrix operations**: `flMatMulPermOp`, `flMatMulOp`, `FlMatMulPermWithin`,
   `flMatSymAvgOp`, `FlMatSymAvgWithin`, `flMatSubTwoOp`, `FlMatSubTwoWithin`, symmetry of
   `flMatSymAvgOp`, and componentwise / spectral-norm error bounds (`gamma_s`, `u / 2`, `gamma_2`).

## Main declarations

- `Papers.«arxiv-2609.08066».flDotPermOp`, `Papers.«arxiv-2609.08066».flDotOp`,
  `Papers.«arxiv-2609.08066».abs_flDotPermOp_sub_dotProduct_le_gamma`,
  `Papers.«arxiv-2609.08066».abs_flDotPermOp_sub_dotProduct_le_norm`.
- `Papers.«arxiv-2609.08066».flMulVecPermOp`, `Papers.«arxiv-2609.08066».flMulVecOp`,
  `Papers.«arxiv-2609.08066».abs_flMulVecPermOp_sub_mulVec_le_gamma`,
  `Papers.«arxiv-2609.08066».norm_flMulVecPermOp_sub_mulVec_le`.
- `Papers.«arxiv-2609.08066».flAxpyOp`, `Papers.«arxiv-2609.08066».flSubAxpyOp`,
  `Papers.«arxiv-2609.08066».flScaleVecOp`, `Papers.«arxiv-2609.08066».flDivVecOp`,
  `Papers.«arxiv-2609.08066».flSubVecOp`,
  `Papers.«arxiv-2609.08066».abs_flSubAxpyOp_sub_le`,
  `Papers.«arxiv-2609.08066».norm_flSubAxpyOp_sub_le`.
- `Papers.«arxiv-2609.08066».flMatMulPermOp`, `Papers.«arxiv-2609.08066».flMatMulOp`,
  `Papers.«arxiv-2609.08066».flMatSymAvgOp`, `Papers.«arxiv-2609.08066».flMatSubTwoOp`,
  `Papers.«arxiv-2609.08066».isSymm_flMatSymAvgOp`,
  `Papers.«arxiv-2609.08066».abs_flMatMulPermOp_sub_mul_le_gamma`,
  `Papers.«arxiv-2609.08066».abs_flMatSymAvgOp_sub_symPart_le`,
  `Papers.«arxiv-2609.08066».abs_flMatSubTwoOp_sub_le_gamma`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`):
  - Section `\label{sec:arithmetic-model}` (`\label{eq:dot-error-model}`),
    Section `\label{sec:sd-positive}` (`\label{lem:sd-one-step}`),
    and Section 6.1 (`\label{ass:block-arithmetic}`, `\label{eq:raw-block-residual}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Floating-point inner products and matrix-vector products -/

section DotAndMulVec

/-- Permutation-ordered floating-point inner product: rounds each product `x i * y i` and sums
in order `σ`. -/
def flDotPermOp (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) : ℝ :=
  flSumPermOp fl σ (fun i ↦ fl (x i * y i))

/-- Definitional expansion of `flDotPermOp`. -/
theorem flDotPermOp_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) :
    flDotPermOp fl σ x y = flSumPermOp fl σ (fun i ↦ fl (x i * y i)) := by rfl

/-- Left-to-right floating-point inner product using rounding map `fl`. -/
def flDotOp (fl : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  flSumOp fl (fun i ↦ fl (x i * y i))

/-- Definitional expansion of `flDotOp`. -/
theorem flDotOp_def (fl : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) :
    flDotOp fl x y = flSumOp fl (fun i ↦ fl (x i * y i)) := by rfl

@[simp, grind =] theorem flDotPermOp_refl (fl : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) :
    flDotPermOp fl (Equiv.refl (Fin n)) x y = flDotOp fl x y := by
  rw [flDotPermOp_def, flSumPermOp_refl, flDotOp_def]

/-- Evaluation of `flDotOp` on `Fin 2`. -/
theorem flDotOp_fin_two (fl : ℝ → ℝ) (x y : Fin 2 → ℝ) :
    flDotOp fl x y = fl (fl (x 0 * y 0) + fl (x 1 * y 1)) := by
  rw [flDotOp_def, flSumOp_fin_two]

/-- Predicate that every intermediate multiplication and addition in `flDotPermOp fl σ x y`
satisfies `P`. -/
def FlDotPermWithin (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x y : Fin n → ℝ) : Prop :=
  (∀ i, P (x i * y i)) ∧ FlSumOpWithin fl P ((fun i ↦ fl (x i * y i)) ∘ σ)

/-- Definitional expansion of `FlDotPermWithin`. -/
theorem flDotPermWithin_def (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x y : Fin n → ℝ) :
    FlDotPermWithin fl P σ x y =
      ((∀ i, P (x i * y i)) ∧ FlSumOpWithin fl P ((fun i ↦ fl (x i * y i)) ∘ σ)) := by rfl

@[simp, grind =] theorem flDotPermWithin_iff (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) :
    FlDotPermWithin fl P σ x y ↔
      (∀ i, P (x i * y i)) ∧ FlSumOpWithin fl P ((fun i ↦ fl (x i * y i)) ∘ σ) := by rfl

/-- If `P` holds everywhere, `FlDotPermWithin fl σ x y` holds automatically. -/
theorem flDotPermWithin_of_forall {fl : ℝ → ℝ} {P : ℝ → Prop} (hP : ∀ z, P z) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) : FlDotPermWithin fl P σ x y :=
  ⟨fun _ ↦ hP _, flSumOpWithin_of_forall hP _⟩

/-- Dyadic scaling equivariance of `flDotPermOp` when `x` scales by `2 ^ t₁` and `y` scales by
`2 ^ t₂`. -/
theorem flDotPermOp_two_zpow_smul {fl : ℝ → ℝ} {P : ℝ → Prop} {t₁ t₂ : ℤ}
    (hscale : ∀ z, P z → P ((2 : ℝ) ^ (t₁ + t₂) * z) →
      fl ((2 : ℝ) ^ (t₁ + t₂) * z) = (2 : ℝ) ^ (t₁ + t₂) * fl z)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y : Fin n → ℝ}
    (hxy : FlDotPermWithin fl P σ x y)
    (hxyt : FlDotPermWithin fl P σ ((2 : ℝ) ^ t₁ • x) ((2 : ℝ) ^ t₂ • y)) :
    flDotPermOp fl σ ((2 : ℝ) ^ t₁ • x) ((2 : ℝ) ^ t₂ • y) =
      (2 : ℝ) ^ (t₁ + t₂) * flDotPermOp fl σ x y := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hprod : (fun i ↦ fl (((2 : ℝ) ^ t₁ • x) i * ((2 : ℝ) ^ t₂ • y) i)) ∘ σ =
      (2 : ℝ) ^ (t₁ + t₂) • ((fun i ↦ fl (x i * y i)) ∘ σ) := by
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : (2 : ℝ) ^ t₁ * x (σ i) * ((2 : ℝ) ^ t₂ * y (σ i)) =
        (2 : ℝ) ^ (t₁ + t₂) * (x (σ i) * y (σ i)) := by
      rw [zpow_add₀ h2ne]; ring
    rw [hmul]
    exact hscale _ (hxy.1 (σ i)) (hmul ▸ hxyt.1 (σ i))
  rw [flDotPermOp_def, flDotPermOp_def, flSumPermOp_def, flSumPermOp_def, hprod]
  exact flSumOp_two_zpow_smul hscale hxy.2 (hprod ▸ hxyt.2)

/-- Higham's `γ_n` inner-product error bound for `flDotPermOp` in any fixed accumulation order `σ`:
`|flDotPermOp fl σ x y - dotProduct x y| ≤ gamma n u * dotProduct (|x|) (|y|)`. -/
theorem abs_flDotPermOp_sub_dotProduct_le_gamma {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {n : ℕ} (hnu : (n : ℝ) * u < 1) (σ : Equiv.Perm (Fin n)) {x y : Fin n → ℝ}
    (hxy : FlDotPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) σ x y) :
    |flDotPermOp fl σ x y - dotProduct x y| ≤
      gamma n u * dotProduct (fun i ↦ |x i|) (fun i ↦ |y i|) := by
  have hδ : ∀ i, ∃ δ : ℝ, |δ| ≤ u ∧ fl (x (σ i) * y (σ i)) = x (σ i) * y (σ i) * (1 + δ) :=
    fun i ↦ (isFloatRound_iff _ _ _).mp (hxy.1 (σ i))
  choose δ hδ_le hδ_eq using hδ
  obtain ⟨η, hη_le, hsum_eq⟩ := exists_flSum_eq_flSumOp hu hxy.2
  have hfl_eq : flDotPermOp fl σ x y = flDot (x ∘ σ) (y ∘ σ) δ η := by
    rw [flDotPermOp_def, flSumPermOp_def, hsum_eq, flDot_def]
    congr 1; ext i; exact hδ_eq i
  have hdot_eq : dotProduct x y = ∑ i : Fin n, (x ∘ σ) i * (y ∘ σ) i := by
    rw [dotProduct]
    exact (Equiv.sum_comp σ (fun i ↦ x i * y i)).symm
  have habs_eq : dotProduct (fun i ↦ |x i|) (fun i ↦ |y i|) =
      ∑ i : Fin n, |(x ∘ σ) i| * |(y ∘ σ) i| := by
    rw [dotProduct]
    exact (Equiv.sum_comp σ (fun i ↦ |x i| * |y i|)).symm
  rw [hfl_eq, hdot_eq, habs_eq]
  exact abs_flDot_sub_sum_le_gamma (x ∘ σ) (y ∘ σ) δ η hu hnu hδ_le hη_le

/-- Higham's `γ_n` inner-product error bound for left-to-right `flDotOp` when `fl` satisfies
`IsFloatRound u` on every intermediate operation. -/
theorem abs_flDotOp_sub_dotProduct_le_gamma {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {n : ℕ} (hnu : (n : ℝ) * u < 1) {x y : Fin n → ℝ}
    (hxy : FlDotPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) (Equiv.refl (Fin n)) x y) :
    |flDotOp fl x y - dotProduct x y| ≤
      gamma n u * dotProduct (fun i ↦ |x i|) (fun i ↦ |y i|) := by
  simpa using abs_flDotPermOp_sub_dotProduct_le_gamma hu hnu (Equiv.refl (Fin n)) hxy

/-- Euclidean-norm inner-product error bound for `flDotPermOp`:
`|flDotPermOp fl σ x y - dotProduct x y| ≤ gamma n u * ‖toLp 2 x‖ * ‖toLp 2 y‖`. -/
theorem abs_flDotPermOp_sub_dotProduct_le_norm {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {n : ℕ} (hnu : (n : ℝ) * u < 1) (σ : Equiv.Perm (Fin n)) {x y : Fin n → ℝ}
    (hxy : FlDotPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) σ x y) :
    |flDotPermOp fl σ x y - dotProduct x y| ≤
      gamma n u * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ *
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := by
  have h1 := abs_flDotPermOp_sub_dotProduct_le_gamma hu hnu σ hxy
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |x i|)
  let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |y i|)
  have hx_norm : ‖xE‖ = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xE]
  have hy_norm : ‖yE‖ = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [yE]
  have hdot : dotProduct (fun i ↦ |x i|) (fun i ↦ |y i|) = ⟪xE, yE⟫_ℝ := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xE, yE, mul_comm]
  have hcs : dotProduct (fun i ↦ |x i|) (fun i ↦ |y i|) ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ *
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := by
    rw [hdot, ← hx_norm, ← hy_norm]
    exact real_inner_le_norm xE yE
  exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (gamma_nonneg hu hnu))

/-- Permutation-ordered floating-point matrix-vector product: row `i` is
`flDotPermOp fl σ (A i) x`. -/
def flMulVecPermOp (fl : ℝ → ℝ) {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ flDotPermOp fl σ (A i) x

/-- Definitional expansion of `flMulVecPermOp`. -/
theorem flMulVecPermOp_def (fl : ℝ → ℝ) {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    flMulVecPermOp fl σ A x = fun i ↦ flDotPermOp fl σ (A i) x := by rfl

@[simp, grind =] theorem flMulVecPermOp_apply (fl : ℝ → ℝ) {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) :
    flMulVecPermOp fl σ A x i = flDotPermOp fl σ (A i) x := by rfl

/-- Left-to-right floating-point matrix-vector product. -/
def flMulVecOp (fl : ℝ → ℝ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin m → ℝ :=
  fun i ↦ flDotOp fl (A i) x

/-- Definitional expansion of `flMulVecOp`. -/
theorem flMulVecOp_def (fl : ℝ → ℝ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    flMulVecOp fl A x = fun i ↦ flDotOp fl (A i) x := by rfl

@[simp, grind =] theorem flMulVecOp_apply (fl : ℝ → ℝ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin m) : flMulVecOp fl A x i = flDotOp fl (A i) x := by rfl

@[simp, grind =] theorem flMulVecPermOp_refl (fl : ℝ → ℝ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    flMulVecPermOp fl (Equiv.refl (Fin n)) A x = flMulVecOp fl A x := by
  ext i; simp

/-- Predicate that every intermediate operation of `flMulVecPermOp fl σ A x` satisfies `P`. -/
def FlMulVecPermWithin (fl : ℝ → ℝ) (P : ℝ → Prop) {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, FlDotPermWithin fl P σ (A i) x

theorem flMulVecPermWithin_def (fl : ℝ → ℝ) (P : ℝ → Prop) {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    FlMulVecPermWithin fl P σ A x = ∀ i, FlDotPermWithin fl P σ (A i) x := by rfl

@[simp, grind =] theorem flMulVecPermWithin_iff (fl : ℝ → ℝ) (P : ℝ → Prop) {m n : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    FlMulVecPermWithin fl P σ A x ↔ ∀ i, FlDotPermWithin fl P σ (A i) x := by rfl

/-- Dyadic scaling equivariance of `flMulVecPermOp` in its vector argument. -/
theorem flMulVecPermOp_two_zpow_smul {fl : ℝ → ℝ} {P : ℝ → Prop} {t : ℤ}
    (hscale : ∀ z, P z → P ((2 : ℝ) ^ t * z) → fl ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * fl z)
    {m n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ}
    (hAx : FlMulVecPermWithin fl P σ A x)
    (hAxt : FlMulVecPermWithin fl P σ A ((2 : ℝ) ^ t • x)) :
    flMulVecPermOp fl σ A ((2 : ℝ) ^ t • x) = (2 : ℝ) ^ t • flMulVecPermOp fl σ A x := by
  ext i
  have h0 : ((2 : ℝ) ^ (0 : ℤ) • A i) = A i := by ext j; simp
  have hsc : ∀ z, P z → P ((2 : ℝ) ^ (0 + t) * z) →
      fl ((2 : ℝ) ^ (0 + t) * z) = (2 : ℝ) ^ (0 + t) * fl z := by simpa using hscale
  have hi := flDotPermOp_two_zpow_smul (t₁ := 0) (t₂ := t) hsc σ (hAx i)
    (by simpa [h0] using hAxt i)
  simpa [h0] using hi

/-- Componentwise Higham `γ_n` error bound for `flMulVecPermOp`:
`|flMulVecPermOp fl σ A x i - (A *ᵥ x) i| ≤ gamma n u * (Matrix.entryAbs A *ᵥ |x|) i`. -/
theorem abs_flMulVecPermOp_sub_mulVec_le_gamma {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {m n : ℕ} (hnu : (n : ℝ) * u < 1) (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ}
    (hAx : FlMulVecPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) σ A x) (i : Fin m) :
    |flMulVecPermOp fl σ A x i - (A *ᵥ x) i| ≤
      gamma n u * (Matrix.entryAbs A *ᵥ fun j ↦ |x j|) i := by
  simpa [Matrix.mulVec, Matrix.entryAbs_apply] using
    abs_flDotPermOp_sub_dotProduct_le_gamma hu hnu σ (hAx i)

/-- Componentwise Higham `γ_n` error bound for left-to-right `flMulVecOp`. -/
theorem abs_flMulVecOp_sub_mulVec_le_gamma {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {m n : ℕ} (hnu : (n : ℝ) * u < 1) (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ}
    (hAx : FlMulVecPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) (Equiv.refl (Fin n)) A x)
    (i : Fin m) :
    |flMulVecOp fl A x i - (A *ᵥ x) i| ≤
      gamma n u * (Matrix.entryAbs A *ᵥ fun j ↦ |x j|) i := by
  simpa using abs_flMulVecPermOp_sub_mulVec_le_gamma hu hnu (Equiv.refl (Fin n)) A hAx i

/-- Euclidean-norm Higham `γ_n` error bound for `flMulVecPermOp`:
`‖toLp 2 (flMulVecPermOp fl σ A x - A *ᵥ x)‖ ≤ gamma n u * ‖A.entryAbs‖ * ‖toLp 2 x‖`,
and for square `A` this equals `gamma n u * entryAbsCondFactor A * ‖A‖ * ‖toLp 2 x‖`. -/
theorem norm_flMulVecPermOp_sub_mulVec_le {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {m n : ℕ} (hnu : (n : ℝ) * u < 1) (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ}
    (hAx : FlMulVecPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) σ A x) :
    ‖(WithLp.toLp 2 (flMulVecPermOp fl σ A x - A *ᵥ x) : EuclideanSpace ℝ (Fin m))‖ ≤
      gamma n u * ‖A.entryAbs‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  let err : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (flMulVecPermOp fl σ A x - A *ᵥ x)
  let xabs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ |x j|)
  let rhs : EuclideanSpace ℝ (Fin m) :=
    gamma n u • A.entryAbs.toEuclideanLin xabs
  have hxabs_norm : ‖xabs‖ = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [xabs]
  have hsq : ‖err‖ ^ 2 ≤ ‖rhs‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := abs_flMulVecPermOp_sub_mulVec_le_gamma hu hnu σ A hAx i
    have hrhs_nn : 0 ≤ rhs.ofLp i := by
      change 0 ≤ gamma n u * (A.entryAbs *ᵥ fun j ↦ |x j|) i
      refine mul_nonneg (gamma_nonneg hu hnu) ?_
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      simp only [Matrix.entryAbs_apply]
      positivity
    have hcoord : ‖err.ofLp i‖ ≤ ‖rhs.ofLp i‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
      exact hi
    exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2
  have hle : ‖err‖ ≤ ‖rhs‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hrhs_le : ‖rhs‖ ≤ gamma n u * ‖A.entryAbs‖ * ‖xabs‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gamma_nonneg hu hnu), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (gamma_nonneg hu hnu)
    have hm := A.entryAbs.l2_opNorm_mulVec xabs
    have heq : (EuclideanSpace.equiv (Fin m) ℝ).symm (A.entryAbs *ᵥ xabs.ofLp) =
        A.entryAbs.toEuclideanLin xabs := rfl
    rwa [heq] at hm
  exact hle.trans (hrhs_le.trans_eq (by rw [hxabs_norm]))

end DotAndMulVec

/-! ### Floating-point vector AXPY, scaling, division, and subtraction -/

section VectorOps

/-- Floating-point AXPY `fl(x + a * y)` with each product rounded before addition. -/
def flAxpyOp (fl : ℝ → ℝ) {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fl (x i + fl (a * y i))

theorem flAxpyOp_def (fl : ℝ → ℝ) {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    flAxpyOp fl a x y = fun i ↦ fl (x i + fl (a * y i)) := by rfl

@[simp, grind =] theorem flAxpyOp_apply (fl : ℝ → ℝ) {n : ℕ} (a : ℝ) (x y : Fin n → ℝ)
    (i : Fin n) : flAxpyOp fl a x y i = fl (x i + fl (a * y i)) := by rfl

/-- Floating-point subtracted AXPY `fl(x - a * y)` with each product rounded before subtraction. -/
def flSubAxpyOp (fl : ℝ → ℝ) {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fl (x i - fl (a * y i))

theorem flSubAxpyOp_def (fl : ℝ → ℝ) {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    flSubAxpyOp fl a x y = fun i ↦ fl (x i - fl (a * y i)) := by rfl

@[simp, grind =] theorem flSubAxpyOp_apply (fl : ℝ → ℝ) {n : ℕ} (a : ℝ) (x y : Fin n → ℝ)
    (i : Fin n) : flSubAxpyOp fl a x y i = fl (x i - fl (a * y i)) := by rfl

/-- Componentwise floating-point scalar-vector product `fl(a * x)`. -/
def flScaleVecOp (fl : ℝ → ℝ) {n : ℕ} (a : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fl (a * x i)

theorem flScaleVecOp_def (fl : ℝ → ℝ) {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    flScaleVecOp fl a x = fun i ↦ fl (a * x i) := by rfl

@[simp, grind =] theorem flScaleVecOp_apply (fl : ℝ → ℝ) {n : ℕ} (a : ℝ) (x : Fin n → ℝ)
    (i : Fin n) : flScaleVecOp fl a x i = fl (a * x i) := by rfl

/-- Componentwise floating-point vector-by-scalar division `fl(x / b)`. -/
noncomputable def flDivVecOp (fl : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (b : ℝ) : Fin n → ℝ :=
  fun i ↦ fl (x i / b)

theorem flDivVecOp_def (fl : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (b : ℝ) :
    flDivVecOp fl x b = fun i ↦ fl (x i / b) := by rfl

@[simp, grind =] theorem flDivVecOp_apply (fl : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (b : ℝ)
    (i : Fin n) : flDivVecOp fl x b i = fl (x i / b) := by rfl

/-- Componentwise floating-point vector subtraction `fl(x - y)`. -/
def flSubVecOp (fl : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fl (x i - y i)

theorem flSubVecOp_def (fl : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) :
    flSubVecOp fl x y = fun i ↦ fl (x i - y i) := by rfl

@[simp, grind =] theorem flSubVecOp_apply (fl : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ)
    (i : Fin n) : flSubVecOp fl x y i = fl (x i - y i) := by rfl

/-- Predicate that every product and addition in `flAxpyOp fl a x y` satisfies `P`. -/
def FlAxpyWithin (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) : Prop :=
  ∀ i, P (a * y i) ∧ P (x i + fl (a * y i))

theorem flAxpyWithin_def (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    FlAxpyWithin fl P a x y = ∀ i, P (a * y i) ∧ P (x i + fl (a * y i)) := by rfl

@[simp, grind =] theorem flAxpyWithin_iff (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (a : ℝ)
    (x y : Fin n → ℝ) :
    FlAxpyWithin fl P a x y ↔ ∀ i, P (a * y i) ∧ P (x i + fl (a * y i)) := by rfl

/-- Predicate that every product and subtraction in `flSubAxpyOp fl a x y` satisfies `P`. -/
def FlSubAxpyWithin (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) : Prop :=
  ∀ i, P (a * y i) ∧ P (x i - fl (a * y i))

theorem flSubAxpyWithin_def (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    FlSubAxpyWithin fl P a x y = ∀ i, P (a * y i) ∧ P (x i - fl (a * y i)) := by rfl

@[simp, grind =] theorem flSubAxpyWithin_iff (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ} (a : ℝ)
    (x y : Fin n → ℝ) :
    FlSubAxpyWithin fl P a x y ↔ ∀ i, P (a * y i) ∧ P (x i - fl (a * y i)) := by rfl

/-- Dyadic scaling equivariance of `flAxpyOp` when `x` and `y` both scale by `2 ^ t`. -/
theorem flAxpyOp_two_zpow_smul {fl : ℝ → ℝ} {P : ℝ → Prop} {t : ℤ}
    (hscale : ∀ z, P z → P ((2 : ℝ) ^ t * z) → fl ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * fl z)
    {n : ℕ} (a : ℝ) {x y : Fin n → ℝ}
    (hxy : FlAxpyWithin fl P a x y)
    (hxyt : FlAxpyWithin fl P a ((2 : ℝ) ^ t • x) ((2 : ℝ) ^ t • y)) :
    flAxpyOp fl a ((2 : ℝ) ^ t • x) ((2 : ℝ) ^ t • y) = (2 : ℝ) ^ t • flAxpyOp fl a x y := by
  ext i
  simp only [flAxpyOp_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : a * ((2 : ℝ) ^ t * y i) = (2 : ℝ) ^ t * (a * y i) := by ring
  have hfl1 : fl (a * ((2 : ℝ) ^ t * y i)) = (2 : ℝ) ^ t * fl (a * y i) := by
    rw [h1]
    exact hscale _ (hxy i).1 (by simpa [h1] using (hxyt i).1)
  rw [hfl1, ← mul_add]
  exact hscale _ (hxy i).2 (by simpa [hfl1, mul_add] using (hxyt i).2)

/-- Dyadic scaling equivariance of `flSubAxpyOp` when `x` and `y` both scale by `2 ^ t`. -/
theorem flSubAxpyOp_two_zpow_smul {fl : ℝ → ℝ} {P : ℝ → Prop} {t : ℤ}
    (hscale : ∀ z, P z → P ((2 : ℝ) ^ t * z) → fl ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * fl z)
    {n : ℕ} (a : ℝ) {x y : Fin n → ℝ}
    (hxy : FlSubAxpyWithin fl P a x y)
    (hxyt : FlSubAxpyWithin fl P a ((2 : ℝ) ^ t • x) ((2 : ℝ) ^ t • y)) :
    flSubAxpyOp fl a ((2 : ℝ) ^ t • x) ((2 : ℝ) ^ t • y) =
      (2 : ℝ) ^ t • flSubAxpyOp fl a x y := by
  ext i
  simp only [flSubAxpyOp_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : a * ((2 : ℝ) ^ t * y i) = (2 : ℝ) ^ t * (a * y i) := by ring
  have hfl1 : fl (a * ((2 : ℝ) ^ t * y i)) = (2 : ℝ) ^ t * fl (a * y i) := by
    rw [h1]
    exact hscale _ (hxy i).1 (by simpa [h1] using (hxyt i).1)
  rw [hfl1, ← mul_sub]
  exact hscale _ (hxy i).2 (by simpa [hfl1, mul_sub] using (hxyt i).2)

/-- Componentwise rounding error in `flSubAxpyOp` when `0 ≤ u ≤ 1`:
`|flSubAxpyOp fl a x y i - (x i - a * y i)| ≤ u * |x i| + 3 * u * |a| * |y i|`. -/
theorem abs_flSubAxpyOp_sub_le {fl : ℝ → ℝ} {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {n : ℕ} (a : ℝ) {x y : Fin n → ℝ}
    (hxy : FlSubAxpyWithin fl (fun z ↦ IsFloatRound u z (fl z)) a x y) (i : Fin n) :
    |flSubAxpyOp fl a x y i - (x i - a * y i)| ≤ u * |x i| + 3 * u * |a| * |y i| := by
  obtain ⟨δ1, hδ1, hfl1⟩ := (isFloatRound_iff _ _ _).mp (hxy i).1
  obtain ⟨δ2, hδ2, hfl2⟩ := (isFloatRound_iff _ _ _).mp (hxy i).2
  rw [flSubAxpyOp_apply, hfl2, hfl1]
  have hid : (x i - a * y i * (1 + δ1)) * (1 + δ2) - (x i - a * y i) =
      δ2 * x i - (δ1 + δ2 + δ1 * δ2) * (a * y i) := by ring
  rw [hid]
  have h1 := abs_sub (δ2 * x i) ((δ1 + δ2 + δ1 * δ2) * (a * y i))
  have h2 : |δ2 * x i| ≤ u * |x i| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hδ2 (abs_nonneg _)
  have h3 : |δ1 + δ2 + δ1 * δ2| ≤ 3 * u := by
    have ha1 := abs_add_le (δ1 + δ2) (δ1 * δ2)
    have ha2 := abs_add_le δ1 δ2
    rw [abs_mul] at ha1
    have hprod : |δ1| * |δ2| ≤ u * 1 := mul_le_mul hδ1 (hδ2.trans hu1) (abs_nonneg _) _hu0
    linarith
  have h4 : |(δ1 + δ2 + δ1 * δ2) * (a * y i)| ≤ 3 * u * |a| * |y i| := by
    rw [abs_mul, abs_mul, mul_assoc (3 * u)]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

/-- Euclidean-norm rounding error in `flSubAxpyOp` when `0 ≤ u ≤ 1`:
`‖toLp 2 (flSubAxpyOp fl a x y - (x - a • y))‖ ≤ u * ‖toLp 2 x‖ + 3 * u * |a| * ‖toLp 2 y‖`. -/
theorem norm_flSubAxpyOp_sub_le {fl : ℝ → ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {n : ℕ} (a : ℝ) {x y : Fin n → ℝ}
    (hxy : FlSubAxpyWithin fl (fun z ↦ IsFloatRound u z (fl z)) a x y) :
    ‖(WithLp.toLp 2 (flSubAxpyOp fl a x y - (x - a • y)) : EuclideanSpace ℝ (Fin n))‖ ≤
      u * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ +
        3 * u * |a| * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := by
  let err : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (flSubAxpyOp fl a x y - (x - a • y))
  let xabs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |x i|)
  let yabs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |y i|)
  let maj : EuclideanSpace ℝ (Fin n) := u • xabs + (3 * u * |a|) • yabs
  have hx_norm : ‖xabs‖ = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp [xabs]
  have hy_norm : ‖yabs‖ = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp [yabs]
  have hsq : ‖err‖ ^ 2 ≤ ‖maj‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := abs_flSubAxpyOp_sub_le hu0 hu1 a hxy i
    have hmaj_nn : 0 ≤ maj.ofLp i := by
      change 0 ≤ u * |x i| + 3 * u * |a| * |y i|
      positivity
    have hcoord : ‖err.ofLp i‖ ≤ ‖maj.ofLp i‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hmaj_nn]
      exact hi
    exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2
  have hle : ‖err‖ ≤ ‖maj‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hmaj_le : ‖maj‖ ≤ u * ‖xabs‖ + 3 * u * |a| * ‖yabs‖ := by
    calc ‖maj‖ ≤ ‖u • xabs‖ + ‖(3 * u * |a|) • yabs‖ := norm_add_le _ _
      _ = u * ‖xabs‖ + 3 * u * |a| * ‖yabs‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hu0, abs_of_nonneg (by positivity)]
  exact hle.trans (hmaj_le.trans_eq (by rw [hx_norm, hy_norm]))

end VectorOps

/-! ### Block floating-point matrix multiplication, symmetrization, and two-step subtraction -/

section BlockMatrixOps

/-- Permutation-ordered floating-point matrix product `fl(X Y)` where entry `(i, j)` accumulates
the inner product of row `i` of `X` and column `j` of `Y` in order `σ`. -/
def flMatMulPermOp (fl : ℝ → ℝ) {l m n : ℕ} (σ : Equiv.Perm (Fin m))
    (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin l) (Fin n) ℝ :=
  Matrix.of fun i j ↦ flDotPermOp fl σ (X i) (fun k ↦ Y k j)

theorem flMatMulPermOp_def (fl : ℝ → ℝ) {l m n : ℕ} (σ : Equiv.Perm (Fin m))
    (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) :
    flMatMulPermOp fl σ X Y = Matrix.of fun i j ↦ flDotPermOp fl σ (X i) (fun k ↦ Y k j) := by rfl

@[simp, grind =] theorem flMatMulPermOp_apply (fl : ℝ → ℝ) {l m n : ℕ} (σ : Equiv.Perm (Fin m))
    (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) (i : Fin l) (j : Fin n) :
    flMatMulPermOp fl σ X Y i j = flDotPermOp fl σ (X i) (fun k ↦ Y k j) := by rfl

/-- Left-to-right floating-point matrix product `fl(X Y)`. -/
def flMatMulOp (fl : ℝ → ℝ) {l m n : ℕ}
    (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin l) (Fin n) ℝ :=
  flMatMulPermOp fl (Equiv.refl (Fin m)) X Y

theorem flMatMulOp_def (fl : ℝ → ℝ) {l m n : ℕ}
    (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) :
    flMatMulOp fl X Y = flMatMulPermOp fl (Equiv.refl (Fin m)) X Y := by rfl

@[simp, grind =] theorem flMatMulOp_apply (fl : ℝ → ℝ) {l m n : ℕ}
    (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) (i : Fin l) (j : Fin n) :
    flMatMulOp fl X Y i j = flDotOp fl (X i) (fun k ↦ Y k j) := by
  rw [flMatMulOp_def, flMatMulPermOp_apply, flDotPermOp_refl]

/-- Predicate that every inner-product operation of `flMatMulPermOp fl σ X Y` satisfies `P`. -/
def FlMatMulPermWithin (fl : ℝ → ℝ) (P : ℝ → Prop) {l m n : ℕ} (σ : Equiv.Perm (Fin m))
    (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, FlDotPermWithin fl P σ (X i) (fun k ↦ Y k j)

@[simp, grind =] theorem flMatMulPermWithin_iff (fl : ℝ → ℝ) (P : ℝ → Prop) {l m n : ℕ}
    (σ : Equiv.Perm (Fin m)) (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) :
    FlMatMulPermWithin fl P σ X Y ↔ ∀ i j, FlDotPermWithin fl P σ (X i) (fun k ↦ Y k j) := by rfl

/-- Componentwise Higham `γ_m` bound for `flMatMulPermOp`:
`|flMatMulPermOp fl σ X Y i j - (X * Y) i j| ≤ gamma m u * (X.entryAbs * Y.entryAbs) i j`. -/
theorem abs_flMatMulPermOp_sub_mul_le_gamma {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {l m n : ℕ} (hmu : (m : ℝ) * u < 1) (σ : Equiv.Perm (Fin m))
    (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ)
    (hXY : FlMatMulPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) σ X Y)
    (i : Fin l) (j : Fin n) :
    |flMatMulPermOp fl σ X Y i j - (X * Y) i j| ≤
      gamma m u * (X.entryAbs * Y.entryAbs) i j := by
  simpa [Matrix.mul_apply, dotProduct, Matrix.entryAbs_apply] using
    abs_flDotPermOp_sub_dotProduct_le_gamma hu hmu σ (hXY i j)

/-- Stored symmetric averaging rule `(A_i)_{ab} = (A_i)_{ba} = fl((X_{ab} + X_{ba}) / 2)` for
`a ≤ b`, mirrored across the diagonal so symmetry holds identically. -/
noncomputable def flMatSymAvgOp (fl : ℝ → ℝ) {r : ℕ}
    (X : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun a b ↦
    if a ≤ b then fl (fl (X a b + X b a) / 2)
    else fl (fl (X b a + X a b) / 2)

theorem flMatSymAvgOp_def (fl : ℝ → ℝ) {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) :
    flMatSymAvgOp fl X =
      Matrix.of fun a b ↦
        if a ≤ b then fl (fl (X a b + X b a) / 2)
        else fl (fl (X b a + X a b) / 2) := by rfl

@[simp, grind =] theorem flMatSymAvgOp_apply (fl : ℝ → ℝ) {r : ℕ}
    (X : Matrix (Fin r) (Fin r) ℝ) (a b : Fin r) :
    flMatSymAvgOp fl X a b =
      if a ≤ b then fl (fl (X a b + X b a) / 2)
      else fl (fl (X b a + X a b) / 2) := by rfl

/-- `flMatSymAvgOp fl X` is identically symmetric for every rounding map `fl` and matrix `X`. -/
theorem isSymm_flMatSymAvgOp (fl : ℝ → ℝ) {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) :
    (flMatSymAvgOp fl X).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, flMatSymAvgOp_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hab h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hab.le)]
  · simp
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hba.le),
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hba h)]

/-- Predicate that for `a ≤ b`, the addition `X a b + X b a` satisfies `IsFloatRound u` and
division by `2` is exact (`fl (z / 2) = z / 2`), as holds in binary round-to-nearest arithmetic
without underflow. -/
def FlMatSymAvgWithin (fl : ℝ → ℝ) (u : ℝ) {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ a b : Fin r, a ≤ b →
    IsFloatRound u (X a b + X b a) (fl (X a b + X b a)) ∧
    fl (fl (X a b + X b a) / 2) = fl (X a b + X b a) / 2

/-- Under `FlMatSymAvgWithin fl u X`, each entry of `flMatSymAvgOp fl X` differs from `symPart X`
by at most `(u / 2) * (|X a b| + |X b a|)`. -/
theorem abs_flMatSymAvgOp_sub_symPart_le {fl : ℝ → ℝ} {u : ℝ} (_hu : 0 ≤ u) {r : ℕ}
    {X : Matrix (Fin r) (Fin r) ℝ} (hX : FlMatSymAvgWithin fl u X) (a b : Fin r) :
    |flMatSymAvgOp fl X a b - symPart X a b| ≤ (u / 2) * (|X a b| + |X b a|) := by
  by_cases hab : a ≤ b
  · obtain ⟨hround, hdiv⟩ := hX a b hab
    obtain ⟨δ, hδ, hfl⟩ := (isFloatRound_iff _ _ _).mp hround
    rw [flMatSymAvgOp_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hab), hdiv, hfl, symPart_def]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    have hid : (X a b + X b a) * (1 + δ) / 2 - 1 / 2 * (X a b + X b a) =
        (δ / 2) * (X a b + X b a) := by ring
    rw [hid, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul (by linarith) (abs_add_le _ _) (abs_nonneg _) (by positivity)
  · have hlt : b < a := not_le.mp hab
    obtain ⟨hround, hdiv⟩ := hX b a hlt.le
    obtain ⟨δ, hδ, hfl⟩ := (isFloatRound_iff _ _ _).mp hround
    rw [flMatSymAvgOp_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hab h), hdiv, hfl,
      symPart_def]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    have hid : (X b a + X a b) * (1 + δ) / 2 - 1 / 2 * (X a b + X b a) =
        (δ / 2) * (X b a + X a b) := by ring
    rw [hid, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcomm : |X b a + X a b| ≤ |X a b| + |X b a| := by
      rw [add_comm (X b a)]; exact abs_add_le _ _
    exact mul_le_mul (by linarith) hcomm (abs_nonneg _) (by positivity)

/-- Two successive floating-point matrix subtractions `fl(fl(Y - P) - Q)`. -/
def flMatSubTwoOp (fl : ℝ → ℝ) {m n : ℕ}
    (Y P Q : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fl (fl (Y i j - P i j) - Q i j)

theorem flMatSubTwoOp_def (fl : ℝ → ℝ) {m n : ℕ}
    (Y P Q : Matrix (Fin m) (Fin n) ℝ) :
    flMatSubTwoOp fl Y P Q = Matrix.of fun i j ↦ fl (fl (Y i j - P i j) - Q i j) := by rfl

@[simp, grind =] theorem flMatSubTwoOp_apply (fl : ℝ → ℝ) {m n : ℕ}
    (Y P Q : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    flMatSubTwoOp fl Y P Q i j = fl (fl (Y i j - P i j) - Q i j) := by rfl

/-- Predicate that both subtractions in `flMatSubTwoOp fl Y P Q` satisfy `P`. -/
def FlMatSubTwoWithin (fl : ℝ → ℝ) (P_pred : ℝ → Prop) {m n : ℕ}
    (Y P Q : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, P_pred (Y i j - P i j) ∧ P_pred (fl (Y i j - P i j) - Q i j)

/-- Componentwise `γ_2` bound for two successive matrix subtractions `fl(fl(Y - P) - Q)`:
`|flMatSubTwoOp fl Y P Q i j - (Y i j - P i j - Q i j)|` is at most
`gamma 2 u * (|Y i j| + |P i j| + |Q i j|)`. -/
theorem abs_flMatSubTwoOp_sub_le_gamma {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h2u : (2 : ℝ) * u < 1) {m n : ℕ} {Y P Q : Matrix (Fin m) (Fin n) ℝ}
    (hW : FlMatSubTwoWithin fl (fun z ↦ IsFloatRound u z (fl z)) Y P Q)
    (i : Fin m) (j : Fin n) :
    |flMatSubTwoOp fl Y P Q i j - (Y i j - P i j - Q i j)| ≤
      gamma 2 u * (|Y i j| + |P i j| + |Q i j|) := by
  obtain ⟨δ1, hδ1, hfl1⟩ := (isFloatRound_iff _ _ _).mp (hW i j).1
  obtain ⟨δ2, hδ2, hfl2⟩ := (isFloatRound_iff _ _ _).mp (hW i j).2
  rw [flMatSubTwoOp_apply, hfl2, hfl1]
  have hid : ((Y i j - P i j) * (1 + δ1) - Q i j) * (1 + δ2) - (Y i j - P i j - Q i j) =
      (δ1 + δ2 + δ1 * δ2) * (Y i j - P i j) - δ2 * Q i j := by ring
  rw [hid]
  have h1 := abs_sub ((δ1 + δ2 + δ1 * δ2) * (Y i j - P i j)) (δ2 * Q i j)
  have hfac1 : |δ1 + δ2 + δ1 * δ2| ≤ (1 + u) ^ 2 - 1 := by
    have ha1 := abs_add_le (δ1 + δ2) (δ1 * δ2)
    have ha2 := abs_add_le δ1 δ2
    rw [abs_mul] at ha1
    have hprod : |δ1| * |δ2| ≤ u * u := mul_le_mul hδ1 hδ2 (abs_nonneg _) hu
    nlinarith
  have hgam : (1 + u) ^ 2 - 1 ≤ gamma 2 u := by
    simpa using one_add_pow_sub_one_le_gamma (s := 2) hu h2u
  have hfac_gam : |δ1 + δ2 + δ1 * δ2| ≤ gamma 2 u := hfac1.trans hgam
  have hδ2_gam : |δ2| ≤ gamma 2 u := hδ2.trans (le_gamma_of_one_le (by omega) hu h2u)
  have hYP : |(δ1 + δ2 + δ1 * δ2) * (Y i j - P i j)| ≤ gamma 2 u * (|Y i j| + |P i j|) := by
    rw [abs_mul]
    exact mul_le_mul hfac_gam (abs_sub _ _) (abs_nonneg _) (gamma_nonneg hu h2u)
  have hQ : |δ2 * Q i j| ≤ gamma 2 u * |Q i j| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hδ2_gam (abs_nonneg _)
  linarith

end BlockMatrixOps

end Papers.arxiv_2609_08066
