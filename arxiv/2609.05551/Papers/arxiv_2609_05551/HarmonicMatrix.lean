module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Jolissaint, Kenichi Takemura, "A Mean
   Value Property in Powers of the Natural Square", arXiv:2609.05551 (v1),
   https://arxiv.org/abs/2609.05551v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Natural Square Matrices and Harmonic Matrices

This module defines the $n \times n$ natural square matrix $\mathbf{A}_n$ with entries
$(\mathbf{A}_n)_{i,j} = n i + j + 1$ ($0 \le i, j \le n - 1$) and the class of harmonic
$n \times n$ matrices $M_{i,j} = \alpha i j + \beta i + \gamma j + \delta$ over a commutative
semiring or ring. It establishes closure of harmonic matrices under addition, scalar
multiplication, transposition, matrix multiplication, and positive integer powers, as well as
properties of the bilinear continuous extension $\widetilde{M}(x, y)$.

## Main declarations

- `Papers.arxiv_2609_05551.naturalSquare`: the $n \times n$ natural square matrix $\mathbf{A}_n$.
- `Papers.arxiv_2609_05551.bilinPoly`: the bilinear polynomial
  $\alpha x y + \beta x + \gamma y + \delta$.
- `Papers.arxiv_2609_05551.IsHarmonic`: predicate asserting that a matrix has entries of the
  form $\alpha i j + \beta i + \gamma j + \delta$.
- `Papers.arxiv_2609_05551.isHarmonic_naturalSquare`: $\mathbf{A}_n$ is harmonic.
- `Papers.arxiv_2609_05551.isHarmonic_mul`: product of two harmonic matrices is harmonic.
- `Papers.arxiv_2609_05551.isHarmonic_pow`: every positive integer power of a harmonic matrix
  is harmonic.
- `Papers.arxiv_2609_05551.continuousExtension`: the continuous extension
  $\widetilde{M} : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ of a real harmonic matrix.

## Source correspondence

- `MeanPropertySquaresPJ_v3.tex` (`arXiv:2609.05551v1`), Section 2 (entry formula
  $(\mathbf{A}_n)_{i,j} = n i + j + 1$), Section 3 (`\label{def:harmonic}` and harmonicity of
  $\mathbf{A}_n$), and Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_05551

/-- The $n \times n$ natural square matrix $\mathbf{A}_n$ over a semiring $R$, indexed by
`Fin n`, with $(i, j)$-entry $n i + j + 1$. -/
@[expose] def naturalSquare (n : ℕ) (R : Type*) [Semiring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (n : R) * (i.1 : R) + (j.1 : R) + 1

/-- Unfolding definition of `naturalSquare`. -/
theorem naturalSquare_def (n : ℕ) (R : Type*) [Semiring R] :
    naturalSquare n R = Matrix.of fun i j ↦ (n : R) * (i.1 : R) + (j.1 : R) + 1 :=
  rfl

/-- Evaluation of the $(i, j)$-entry of `naturalSquare n R`. -/
@[simp]
theorem naturalSquare_apply (n : ℕ) (R : Type*) [Semiring R] (i j : Fin n) :
    naturalSquare n R i j = (n : R) * (i.1 : R) + (j.1 : R) + 1 :=
  rfl

/-- The bilinear-affine polynomial $\alpha x y + \beta x + \gamma y + \delta$ over a
commutative semiring $R$. -/
@[expose] def bilinPoly {R : Type*} [CommSemiring R] (α β γ δ x y : R) : R :=
  α * x * y + β * x + γ * y + δ

/-- Unfolding definition of `bilinPoly`. -/
theorem bilinPoly_def {R : Type*} [CommSemiring R] (α β γ δ x y : R) :
    bilinPoly α β γ δ x y = α * x * y + β * x + γ * y + δ :=
  rfl

/-- Evaluation of `bilinPoly`. -/
@[simp]
theorem bilinPoly_apply {R : Type*} [CommSemiring R] (α β γ δ x y : R) :
    bilinPoly α β γ δ x y = α * x * y + β * x + γ * y + δ :=
  rfl

/-- An $n \times n$ matrix $M$ over a commutative semiring $R$ is *harmonic* if there exist
constants $\alpha, \beta, \gamma, \delta \in R$ such that
$M_{i,j} = \alpha i j + \beta i + \gamma j + \delta$ for all $i, j \in \{0, \dots, n - 1\}$. -/
def IsHarmonic {n : ℕ} {R : Type*} [CommSemiring R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ α β γ δ : R, ∀ i j : Fin n, M i j = bilinPoly α β γ δ (i.1 : R) (j.1 : R)

/-- Characterization of `IsHarmonic`. -/
theorem isHarmonic_iff {n : ℕ} {R : Type*} [CommSemiring R] (M : Matrix (Fin n) (Fin n) R) :
    IsHarmonic M ↔ ∃ α β γ δ : R, ∀ i j : Fin n, M i j = bilinPoly α β γ δ (i.1 : R) (j.1 : R) :=
  Iff.rfl

/-- A matrix whose entries are given by `bilinPoly α β γ δ` is harmonic. -/
theorem isHarmonic_of_eq {n : ℕ} {R : Type*} [CommSemiring R] {M : Matrix (Fin n) (Fin n) R}
    (α β γ δ : R) (h : ∀ i j : Fin n, M i j = bilinPoly α β γ δ (i.1 : R) (j.1 : R)) :
    IsHarmonic M :=
  ⟨α, β, γ, δ, h⟩

/-- The natural square matrix $\mathbf{A}_n$ is harmonic with coefficients
$(\alpha, \beta, \gamma, \delta) = (0, n, 1, 1)$. -/
theorem isHarmonic_naturalSquare (n : ℕ) (R : Type*) [CommSemiring R] :
    IsHarmonic (naturalSquare n R) := by
  refine ⟨0, (n : R), 1, 1, fun i j ↦ ?_⟩
  simp only [naturalSquare_apply, bilinPoly_apply, zero_mul, zero_add, one_mul]

/-- The zero matrix is harmonic. -/
theorem isHarmonic_zero (n : ℕ) (R : Type*) [CommSemiring R] :
    IsHarmonic (0 : Matrix (Fin n) (Fin n) R) := by
  refine ⟨0, 0, 0, 0, fun i j ↦ ?_⟩
  simp

/-- The sum of two harmonic matrices is harmonic. -/
theorem isHarmonic_add {n : ℕ} {R : Type*} [CommSemiring R] {M N : Matrix (Fin n) (Fin n) R}
    (hM : IsHarmonic M) (hN : IsHarmonic N) : IsHarmonic (M + N) := by
  rcases hM with ⟨α₁, β₁, γ₁, δ₁, hM⟩
  rcases hN with ⟨α₂, β₂, γ₂, δ₂, hN⟩
  refine ⟨α₁ + α₂, β₁ + β₂, γ₁ + γ₂, δ₁ + δ₂, fun i j ↦ ?_⟩
  simp only [Matrix.add_apply, hM i j, hN i j, bilinPoly_apply]
  ring

/-- A scalar multiple of a harmonic matrix is harmonic. -/
theorem isHarmonic_smul {n : ℕ} {R : Type*} [CommSemiring R] (c : R)
    {M : Matrix (Fin n) (Fin n) R} (hM : IsHarmonic M) : IsHarmonic (c • M) := by
  rcases hM with ⟨α, β, γ, δ, hM⟩
  refine ⟨c * α, c * β, c * γ, c * δ, fun i j ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, hM i j, bilinPoly_apply]
  ring

/-- The transpose of a harmonic matrix is harmonic. -/
theorem isHarmonic_transpose {n : ℕ} {R : Type*} [CommSemiring R] {M : Matrix (Fin n) (Fin n) R}
    (hM : IsHarmonic M) : IsHarmonic M.transpose := by
  rcases hM with ⟨α, β, γ, δ, hM⟩
  refine ⟨α, γ, β, δ, fun i j ↦ ?_⟩
  simp only [Matrix.transpose_apply, hM j i, bilinPoly_apply]
  ring

private lemma two_mul_sum_range_id (n : ℕ) :
    2 * ∑ l ∈ Finset.range n, l = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma six_mul_sum_range_sq (n : ℕ) :
    6 * ∑ l ∈ Finset.range n, l ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      have h3 : m + 1 - 1 = m := by omega
      have h4 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1, h2, h3, h4]
      ring

private lemma sum_fin_one (n : ℕ) (R : Type*) [Semiring R] :
    ∑ _l : Fin n, (1 : R) = (n : R) := by
  simp

private lemma sum_fin_val (n : ℕ) (R : Type*) [Semiring R] :
    ∑ l : Fin n, (l.1 : R) = ((n * (n - 1) / 2 : ℕ) : R) := by
  have hnat : ∑ l : Fin n, l.1 = n * (n - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ x) n]
    have h2 := two_mul_sum_range_id n
    omega
  have hcast : ((∑ l : Fin n, l.1 : ℕ) : R) = ((n * (n - 1) / 2 : ℕ) : R) :=
    congrArg Nat.cast hnat
  simpa only [Nat.cast_sum] using hcast

private lemma sum_fin_val_sq (n : ℕ) (R : Type*) [Semiring R] :
    ∑ l : Fin n, (l.1 : R) ^ 2 = ((n * (n - 1) * (2 * n - 1) / 6 : ℕ) : R) := by
  have hnat : ∑ l : Fin n, l.1 ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ x ^ 2) n]
    have h6 := six_mul_sum_range_sq n
    omega
  have hcast : ((∑ l : Fin n, l.1 ^ 2 : ℕ) : R) = ((n * (n - 1) * (2 * n - 1) / 6 : ℕ) : R) :=
    congrArg Nat.cast hnat
  simpa only [Nat.cast_sum, Nat.cast_pow] using hcast

/-- Closure under multiplication: if $M$ and $N$ are harmonic $n \times n$ matrices over a
commutative semiring $R$, then their matrix product $M N$ is also harmonic. -/
theorem isHarmonic_mul {n : ℕ} {R : Type*} [CommSemiring R] {M N : Matrix (Fin n) (Fin n) R}
    (hM : IsHarmonic M) (hN : IsHarmonic N) : IsHarmonic (M * N) := by
  rcases hM with ⟨α₁, β₁, γ₁, δ₁, hM⟩
  rcases hN with ⟨α₂, β₂, γ₂, δ₂, hN⟩
  let S₀ : R := (n : R)
  let S₁ : R := ((n * (n - 1) / 2 : ℕ) : R)
  let S₂ : R := ((n * (n - 1) * (2 * n - 1) / 6 : ℕ) : R)
  refine ⟨α₁ * α₂ * S₂ + (α₁ * γ₂ + β₁ * α₂) * S₁ + β₁ * γ₂ * S₀,
    α₁ * β₂ * S₂ + (α₁ * δ₂ + β₁ * β₂) * S₁ + β₁ * δ₂ * S₀,
    γ₁ * α₂ * S₂ + (γ₁ * γ₂ + δ₁ * α₂) * S₁ + δ₁ * γ₂ * S₀,
    γ₁ * β₂ * S₂ + (γ₁ * δ₂ + δ₁ * β₂) * S₁ + δ₁ * δ₂ * S₀, fun i j ↦ ?_⟩
  rw [Matrix.mul_apply]
  have hterm : ∀ l : Fin n,
      M i l * N l j =
        (α₁ * α₂ * (i.1 : R) * (j.1 : R) + α₁ * β₂ * (i.1 : R) +
          γ₁ * α₂ * (j.1 : R) + γ₁ * β₂) * (l.1 : R) ^ 2 +
        ((α₁ * γ₂ + β₁ * α₂) * (i.1 : R) * (j.1 : R) +
          (α₁ * δ₂ + β₁ * β₂) * (i.1 : R) +
          (γ₁ * γ₂ + δ₁ * α₂) * (j.1 : R) +
          (γ₁ * δ₂ + δ₁ * β₂)) * (l.1 : R) +
        (β₁ * γ₂ * (i.1 : R) * (j.1 : R) + β₁ * δ₂ * (i.1 : R) +
          δ₁ * γ₂ * (j.1 : R) + δ₁ * δ₂) * (1 : R) := by
    intro l
    rw [hM i l, hN l j, bilinPoly_apply, bilinPoly_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_fin_val_sq, sum_fin_val, sum_fin_one, bilinPoly_apply]
  dsimp only [S₀, S₁, S₂]
  ring

/-- Every positive integer power $M^k$ ($k \ge 1$) of a harmonic $n \times n$ matrix $M$ is
harmonic. -/
theorem isHarmonic_pow {n : ℕ} {R : Type*} [CommSemiring R] {M : Matrix (Fin n) (Fin n) R}
    (hM : IsHarmonic M) {k : ℕ} (hk : 0 < k) : IsHarmonic (M ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero =>
    simpa only [Nat.zero_add, pow_one] using hM
  | succ m ih =>
    rw [pow_succ]
    exact isHarmonic_mul (ih (Nat.succ_pos m)) hM

/-- Every positive integer power $\mathbf{A}_n^k$ ($k \ge 1$) of the natural square matrix is
harmonic. -/
theorem isHarmonic_naturalSquare_pow (n : ℕ) (R : Type*) [CommSemiring R] {k : ℕ} (hk : 0 < k) :
    IsHarmonic (naturalSquare n R ^ k) :=
  isHarmonic_pow (isHarmonic_naturalSquare n R) hk

/-- Uniqueness of the bilinear coefficients $(\alpha, \beta, \gamma, \delta)$ over a commutative
ring $R$ from evaluations at $(0, 0), (1, 0), (0, 1), (1, 1)$. -/
theorem bilinPoly_coeff_unique {R : Type*} [CommRing R] {α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : R}
    (h00 : bilinPoly α₁ β₁ γ₁ δ₁ 0 0 = bilinPoly α₂ β₂ γ₂ δ₂ 0 0)
    (h10 : bilinPoly α₁ β₁ γ₁ δ₁ 1 0 = bilinPoly α₂ β₂ γ₂ δ₂ 1 0)
    (h01 : bilinPoly α₁ β₁ γ₁ δ₁ 0 1 = bilinPoly α₂ β₂ γ₂ δ₂ 0 1)
    (h11 : bilinPoly α₁ β₁ γ₁ δ₁ 1 1 = bilinPoly α₂ β₂ γ₂ δ₂ 1 1) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ ∧ δ₁ = δ₂ := by
  simp only [bilinPoly_apply, mul_zero, add_zero, zero_add, mul_one] at h00 h10 h01 h11
  refine ⟨?_, ?_, ?_, h00⟩
  · linear_combination h11 - h10 - h01 + h00
  · linear_combination h10 - h00
  · linear_combination h01 - h00

/-- Canonical bilinear extension of a harmonic matrix $M$ over a commutative ring $R$. When
$2 \le n$, its values are independent of the choice of coefficients
$(\alpha, \beta, \gamma, \delta)$. -/
noncomputable def harmonicExtension {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (hM : IsHarmonic M) (x y : R) : R :=
  bilinPoly
    (Classical.choose hM)
    (Classical.choose (Classical.choose_spec hM))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec hM)))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))))
    x y

/-- For $2 \le n$, `harmonicExtension M hM` agrees with `bilinPoly α β γ δ` for any valid
coefficient quadruple $(\alpha, \beta, \gamma, \delta)$ representing $M$. -/
theorem harmonicExtension_eq_bilinPoly {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) R} (hM : IsHarmonic M) {α β γ δ : R}
    (hcoeff : ∀ i j : Fin n, M i j = bilinPoly α β γ δ (i.1 : R) (j.1 : R)) (x y : R) :
    harmonicExtension M hM x y = bilinPoly α β γ δ x y := by
  let a := Classical.choose hM
  let b := Classical.choose (Classical.choose_spec hM)
  let c := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
  let d :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM)))
  have hspec : ∀ i j : Fin n, M i j = bilinPoly a b c d (i.1 : R) (j.1 : R) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM)))
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h00 : bilinPoly a b c d 0 0 = bilinPoly α β γ δ 0 0 := by
    have e1 := hspec i₀ i₀
    have e2 := hcoeff i₀ i₀
    simp only [i₀, Nat.cast_zero] at e1 e2
    rw [← e1, ← e2]
  have h10 : bilinPoly a b c d 1 0 = bilinPoly α β γ δ 1 0 := by
    have e1 := hspec i₁ i₀
    have e2 := hcoeff i₁ i₀
    simp only [i₀, i₁, Nat.cast_zero, Nat.cast_one] at e1 e2
    rw [← e1, ← e2]
  have h01 : bilinPoly a b c d 0 1 = bilinPoly α β γ δ 0 1 := by
    have e1 := hspec i₀ i₁
    have e2 := hcoeff i₀ i₁
    simp only [i₀, i₁, Nat.cast_zero, Nat.cast_one] at e1 e2
    rw [← e1, ← e2]
  have h11 : bilinPoly a b c d 1 1 = bilinPoly α β γ δ 1 1 := by
    have e1 := hspec i₁ i₁
    have e2 := hcoeff i₁ i₁
    simp only [i₁, Nat.cast_one] at e1 e2
    rw [← e1, ← e2]
  obtain ⟨rfl, rfl, rfl, rfl⟩ := bilinPoly_coeff_unique h00 h10 h01 h11
  rfl

/-- Evaluating `harmonicExtension M hM` at lattice coordinates `(i, j)` recovers `M i j`. -/
theorem harmonicExtension_apply_fin {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (hM : IsHarmonic M) (i j : Fin n) :
    harmonicExtension M hM (i.1 : R) (j.1 : R) = M i j := by
  have hspec :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM)))
  exact (hspec i j).symm

/-- The continuous extension $\widetilde{M}(x, y) = \alpha x y + \beta x + \gamma y + \delta$ on
$\mathbb{R}^2$ of a real harmonic matrix $M$. -/
noncomputable def continuousExtension {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsHarmonic M) (x y : ℝ) : ℝ :=
  harmonicExtension M hM x y

/-- For $2 \le n$, `continuousExtension M hM` agrees with `bilinPoly α β γ δ` for any valid
coefficient quadruple $(\alpha, \beta, \gamma, \delta)$ representing $M$. -/
theorem continuousExtension_eq_bilinPoly {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsHarmonic M) {α β γ δ : ℝ}
    (hcoeff : ∀ i j : Fin n, M i j = bilinPoly α β γ δ (i.1 : ℝ) (j.1 : ℝ)) (x y : ℝ) :
    continuousExtension M hM x y = bilinPoly α β γ δ x y :=
  harmonicExtension_eq_bilinPoly hn hM hcoeff x y

/-- For every real harmonic matrix $M$, there exist $\alpha, \beta, \gamma, \delta \in \mathbb{R}$
such that $\widetilde{M}(x, y) = \alpha x y + \beta x + \gamma y + \delta$ for all
$(x, y) \in \mathbb{R}^2$. -/
theorem continuousExtension_exists_bilinPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsHarmonic M) :
    ∃ α β γ δ : ℝ, ∀ x y : ℝ, continuousExtension M hM x y = bilinPoly α β γ δ x y :=
  ⟨_, _, _, _, fun _ _ ↦ rfl⟩

/-- Evaluating `continuousExtension M hM` at integer grid points `(i, j)` recovers `M i j`. -/
@[simp]
theorem continuousExtension_apply_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsHarmonic M) (i j : Fin n) :
    continuousExtension M hM (i.1 : ℝ) (j.1 : ℝ) = M i j :=
  harmonicExtension_apply_fin M hM i j

end Papers.arxiv_2609_05551
