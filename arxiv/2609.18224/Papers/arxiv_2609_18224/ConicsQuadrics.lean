module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florin Nichita, "Remembering Solomon
   Marcus", arXiv:2609.18224 (v1), https://arxiv.org/abs/2609.18224v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18224.Defs
public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Classical Euler Formula, Conics, and Quadrics in Hypercomplex Algebras (`arXiv:2609.18224v1`)

This module formalizes Remarks 4.9, 4.10, and 4.11 from Appendix 4.3 of Florin Nichita,
*Remembering Solomon Marcus* (`arXiv:2609.18224v1`), covering:

1. The classical Euler formula $e^{ix} = \cos x + i \sin x$, its Cartesian pair-composition
   representation $\exp_e \circ j = [\cos \times \sin] \circ \Delta$ for $j(x) = (0, x)$, and
   Euler's identity $e^{i\pi} + 1 = 0$ (Remark 4.9).
2. The three 2-dimensional hypercomplex Euler formulas generating conics: the circle/ellipse in
   $\mathbb{C}$ ($i^2 = -1$), the hyperbola in split-complex numbers ($j^2 = 1$), and the
   parabola in dual numbers ($h^2 = 0$) (Remark 4.10).
3. The five 3-dimensional hypercomplex Euler formulas generating quadrics over unital real
   algebras with orthogonal generators $e_1, e_2$ satisfying $e_1^2 = \sigma_1$, $e_2^2 = \sigma_2$,
   $e_1 e_2 = e_2 e_1 = 0$, derived from the convergent exponential power series
   $\sum_{n=0}^\infty \frac{1}{n!} u^n$ and instantiated on the nontrivial 3-dimensional real
   algebra `QuadricAlg σ₁ σ₂` (Remark 4.11).

## Main declarations

- `Papers.arxiv_2609_18224.imagEmbed`, `Papers.arxiv_2609_18224.classical_euler_formula`,
  `Papers.arxiv_2609_18224.classical_euler_pair_form`,
  `Papers.arxiv_2609_18224.classical_euler_diagram`,
  `Papers.arxiv_2609_18224.classical_euler_identity`.
- `Papers.arxiv_2609_18224.exp_smul_sq_neg_one`,
  `Papers.arxiv_2609_18224.conic_circle_euler`,
  `Papers.arxiv_2609_18224.conic_hyperbola_euler`,
  `Papers.arxiv_2609_18224.splitComplexJ`, `Papers.arxiv_2609_18224.splitComplexJ_sq`,
  `Papers.arxiv_2609_18224.conic_hyperbola_euler_prod`,
  `Papers.arxiv_2609_18224.exp_smul_sq_zero`,
  `Papers.arxiv_2609_18224.exp_dual_eps`, `Papers.arxiv_2609_18224.conic_parabola_euler`.
- `Papers.arxiv_2609_18224.algPow`, `Papers.arxiv_2609_18224.algExp`,
  `Papers.arxiv_2609_18224.IsUnitalRealAlgebra`,
  `Papers.arxiv_2609_18224.algExp_eq_normedSpace_exp`,
  `Papers.arxiv_2609_18224.quadric_f11`, `Papers.arxiv_2609_18224.quadric_f11b`,
  `Papers.arxiv_2609_18224.quadric_f111`, `Papers.arxiv_2609_18224.quadric_f111b`,
  `Papers.arxiv_2609_18224.quadric_f1111_trig`,
  `Papers.arxiv_2609_18224.quadric_f1111_hyp`.
- `Papers.arxiv_2609_18224.QuadricAlg`, `Papers.arxiv_2609_18224.QuadricAlg.e₁`,
  `Papers.arxiv_2609_18224.QuadricAlg.e₂`, `Papers.arxiv_2609_18224.QuadricAlg.exp`,
  `Papers.arxiv_2609_18224.QuadricAlg.associative_iff_zero`,
  `Papers.arxiv_2609_18224.QuadricAlg.hasSum_exp`, and concrete quadric instantiations.

## Source correspondence

- `SM5final5bis11.tex` Appendix, Remark 4.9 (lines 816--830): `imagEmbed`,
  `classical_euler_formula`, `classical_euler_pair_form`, `classical_euler_diagram`,
  `classical_euler_identity`.
- `SM5final5bis11.tex` Appendix, Remark 4.10 (lines 832--842): `conic_circle_euler`,
  `conic_hyperbola_euler`, `splitComplexJ`, `conic_hyperbola_euler_prod`,
  `conic_parabola_euler`.
- `SM5final5bis11.tex` Appendix, Remark 4.11 (lines 846--868): `quadric_f11`, `quadric_f11b`,
  `quadric_f111`, `quadric_f111b`, `quadric_f1111_trig`, `quadric_f1111_hyp`, `QuadricAlg`.
-/

public section

namespace Papers.arxiv_2609_18224

open scoped Nat

/-! ### Classical Euler Formula and Identity (Remark 4.9) -/

/-- Purely imaginary embedding $j : \mathbb{R} \to \mathbb{R} \times \mathbb{R}$,
$x \mapsto (0, x)$. -/
def imagEmbed (x : ℝ) : ℝ × ℝ := (0, x)

/-- Evaluation lemma for `imagEmbed`. -/
@[simp]
theorem imagEmbed_apply (x : ℝ) : imagEmbed x = (0, x) := by
  unfold imagEmbed; rfl

/-- Classical Euler's formula $e^{ix} = \cos x + i \sin x$ for all $x \in \mathbb{R}$. -/
theorem classical_euler_formula (x : ℝ) :
    Complex.exp (Complex.I * x) = Complex.cos x + Complex.I * Complex.sin x := by
  rw [mul_comm, Complex.exp_mul_I]
  ring

/-- Pair-component form of the classical Euler formula: the real and imaginary parts of
$x \mapsto e^{ix}$ equal $\cos$ and $\sin$. -/
theorem classical_euler_pair_form :
    (fun x : ℝ ↦ (Complex.exp (Complex.I * x)).re) = Real.cos ∧
      (fun x : ℝ ↦ (Complex.exp (Complex.I * x)).im) = Real.sin := by
  constructor <;> ext x <;> rw [mul_comm] <;> simp

/-- Diagrammatic form $\exp_e \circ j = [\cos \times \sin] \circ \Delta$ of the classical Euler
formula on $\mathbb{R} \times \mathbb{R}$ for $j(x) = (0, x)$ and $\Delta(x) = (x, x)$. -/
theorem classical_euler_diagram :
    ((fun p : ℝ × ℝ ↦
        ((Complex.exp (p.1 + Complex.I * p.2)).re,
         (Complex.exp (p.1 + Complex.I * p.2)).im)) ∘ imagEmbed) =
      (Prod.map Real.cos Real.sin) ∘ diagMap := by
  ext x <;> simp [mul_comm Complex.I]

/-- Classical Euler's identity $e^{i\pi} + 1 = 0$. -/
theorem classical_euler_identity :
    Complex.exp (Complex.I * Real.pi) + 1 = 0 := by
  rw [mul_comm, Complex.exp_pi_mul_I]
  ring

/-! ### Series Helpers for Trigonometric and Hyperbolic Functions -/

private lemma pow_even_of_sq {A : Type*} [Ring A] {e : A} (he : e ^ 2 = 1) (n : ℕ) :
    e ^ (2 * n) = 1 := by
  rw [pow_mul, he, one_pow]

private lemma pow_odd_of_sq {A : Type*} [Ring A] {e : A} (he : e ^ 2 = 1) (n : ℕ) :
    e ^ (2 * n + 1) = e := by
  rw [pow_succ, pow_even_of_sq he, one_mul]

private lemma pow_even_of_sq_neg_one {A : Type*} [Ring A] [Algebra ℝ A] {i : A} (hi : i ^ 2 = -1)
    (n : ℕ) : i ^ (2 * n) = ((-1 : ℝ) ^ n) • (1 : A) := by
  rw [pow_mul, hi, ← neg_one_smul ℝ (1 : A), smul_pow, one_pow]

private lemma pow_odd_of_sq_neg_one {A : Type*} [Ring A] [Algebra ℝ A] {i : A} (hi : i ^ 2 = -1)
    (n : ℕ) : i ^ (2 * n + 1) = ((-1 : ℝ) ^ n) • i := by
  rw [pow_succ, pow_even_of_sq_neg_one hi, smul_mul_assoc, one_mul]

private lemma pow_succ_succ_of_sq_zero {A : Type*} [Ring A] {h : A} (hh : h ^ 2 = 0) (n : ℕ) :
    h ^ (n + 2) = 0 := by
  rw [add_comm, pow_add, hh, zero_mul]

private lemma hasSum_cos_series (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((2 * n)!⁻¹ : ℝ) * (-1 : ℝ) ^ n * x ^ (2 * n)) (Real.cos x) := by
  have hexp := Complex.reCLM.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
    ((x : ℂ) * Complex.I))
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I] at hexp
  have hcos_eq : Complex.reCLM (Complex.cos x + Complex.sin x * Complex.I) = Real.cos x := by
    simp [Complex.cos_ofReal_re]
  rw [hcos_eq] at hexp
  have hodd_zero : HasSum (fun n : ℕ ↦
      Complex.reCLM (((2 * n + 1)!⁻¹ : ℝ) • ((x : ℂ) * Complex.I) ^ (2 * n + 1))) 0 := by
    convert hasSum_zero with n
    rw [← Complex.real_smul, smul_pow, pow_odd_of_sq_neg_one Complex.I_sq, smul_smul,
      smul_smul, map_smul, Complex.reCLM_apply, Complex.I_re, smul_zero]
  have hs : Summable fun n : ℕ ↦
      Complex.reCLM (((2 * n)!⁻¹ : ℝ) • ((x : ℂ) * Complex.I) ^ (2 * n)) :=
    hexp.summable.comp_injective fun a b h ↦ by omega
  have heq : (∑' n : ℕ,
      Complex.reCLM (((2 * n)!⁻¹ : ℝ) • ((x : ℂ) * Complex.I) ^ (2 * n))) + 0 = Real.cos x :=
    (hs.hasSum.even_add_odd hodd_zero).unique hexp
  rw [add_zero] at heq
  have heven : HasSum (fun n : ℕ ↦
      Complex.reCLM (((2 * n)!⁻¹ : ℝ) • ((x : ℂ) * Complex.I) ^ (2 * n))) (Real.cos x) :=
    heq ▸ hs.hasSum
  refine heven.congr_fun fun n ↦ ?_
  rw [← Complex.real_smul, smul_pow, pow_even_of_sq_neg_one Complex.I_sq, smul_smul,
    smul_smul, map_smul, Complex.reCLM_apply, Complex.one_re, smul_eq_mul, mul_one]
  ring

private lemma hasSum_sin_series (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((2 * n + 1)!⁻¹ : ℝ) * (-1 : ℝ) ^ n * x ^ (2 * n + 1)) (Real.sin x) := by
  have hexp := Complex.imCLM.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
    ((x : ℂ) * Complex.I))
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I] at hexp
  have hsin_eq : Complex.imCLM (Complex.cos x + Complex.sin x * Complex.I) = Real.sin x := by
    simp [Complex.sin_ofReal_re]
  rw [hsin_eq] at hexp
  have heven_zero : HasSum (fun n : ℕ ↦
      Complex.imCLM (((2 * n)!⁻¹ : ℝ) • ((x : ℂ) * Complex.I) ^ (2 * n))) 0 := by
    convert hasSum_zero with n
    rw [← Complex.real_smul, smul_pow, pow_even_of_sq_neg_one Complex.I_sq, smul_smul,
      smul_smul, map_smul, Complex.imCLM_apply, Complex.one_im, smul_zero]
  have hs : Summable fun n : ℕ ↦
      Complex.imCLM (((2 * n + 1)!⁻¹ : ℝ) • ((x : ℂ) * Complex.I) ^ (2 * n + 1)) :=
    hexp.summable.comp_injective fun a b h ↦ by omega
  have heq : (0 : ℝ) + (∑' n : ℕ,
      Complex.imCLM (((2 * n + 1)!⁻¹ : ℝ) • ((x : ℂ) * Complex.I) ^ (2 * n + 1))) = Real.sin x :=
    (heven_zero.even_add_odd hs.hasSum).unique hexp
  rw [zero_add] at heq
  have hodd : HasSum (fun n : ℕ ↦
      Complex.imCLM (((2 * n + 1)!⁻¹ : ℝ) • ((x : ℂ) * Complex.I) ^ (2 * n + 1))) (Real.sin x) :=
    heq ▸ hs.hasSum
  refine hodd.congr_fun fun n ↦ ?_
  rw [← Complex.real_smul, smul_pow, pow_odd_of_sq_neg_one Complex.I_sq, smul_smul,
    smul_smul, map_smul, Complex.imCLM_apply, Complex.I_im, smul_eq_mul, mul_one]
  ring

private lemma hasSum_cosh_series (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((2 * n)!⁻¹ : ℝ) * x ^ (2 * n)) (Real.cosh x) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-x)
  have hsum : HasSum (fun n : ℕ ↦ (((n !⁻¹ : ℝ) * x ^ n + (n !⁻¹ : ℝ) * (-x) ^ n) / 2))
      ((NormedSpace.exp x + NormedSpace.exp (-x)) / 2) :=
    (h1.add h2).div_const 2
  rw [← Real.exp_eq_exp_ℝ, ← Real.cosh_eq] at hsum
  have hodd_zero : HasSum (fun n : ℕ ↦
      (((2 * n + 1)!⁻¹ : ℝ) * x ^ (2 * n + 1) + ((2 * n + 1)!⁻¹ : ℝ) * (-x) ^ (2 * n + 1)) / 2)
      0 := by
    convert hasSum_zero with n
    rw [Odd.neg_pow ⟨n, rfl⟩]
    ring
  have hs : Summable fun n : ℕ ↦
      (((2 * n)!⁻¹ : ℝ) * x ^ (2 * n) + ((2 * n)!⁻¹ : ℝ) * (-x) ^ (2 * n)) / 2 :=
    hsum.summable.comp_injective fun a b h ↦ by omega
  have heq : (∑' n : ℕ,
      (((2 * n)!⁻¹ : ℝ) * x ^ (2 * n) + ((2 * n)!⁻¹ : ℝ) * (-x) ^ (2 * n)) / 2) + 0 =
      Real.cosh x :=
    (hs.hasSum.even_add_odd hodd_zero).unique hsum
  rw [add_zero] at heq
  have heven : HasSum (fun n : ℕ ↦
      (((2 * n)!⁻¹ : ℝ) * x ^ (2 * n) + ((2 * n)!⁻¹ : ℝ) * (-x) ^ (2 * n)) / 2) (Real.cosh x) :=
    heq ▸ hs.hasSum
  refine heven.congr_fun fun n ↦ ?_
  rw [Even.neg_pow ⟨n, two_mul n⟩]
  ring

private lemma hasSum_sinh_series (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((2 * n + 1)!⁻¹ : ℝ) * x ^ (2 * n + 1)) (Real.sinh x) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-x)
  have hsum : HasSum (fun n : ℕ ↦ (((n !⁻¹ : ℝ) * x ^ n - (n !⁻¹ : ℝ) * (-x) ^ n) / 2))
      ((NormedSpace.exp x - NormedSpace.exp (-x)) / 2) :=
    (h1.sub h2).div_const 2
  rw [← Real.exp_eq_exp_ℝ, ← Real.sinh_eq] at hsum
  have heven_zero : HasSum (fun n : ℕ ↦
      (((2 * n)!⁻¹ : ℝ) * x ^ (2 * n) - ((2 * n)!⁻¹ : ℝ) * (-x) ^ (2 * n)) / 2) 0 := by
    convert hasSum_zero with n
    rw [Even.neg_pow ⟨n, two_mul n⟩]
    ring
  have hs : Summable fun n : ℕ ↦
      (((2 * n + 1)!⁻¹ : ℝ) * x ^ (2 * n + 1) - ((2 * n + 1)!⁻¹ : ℝ) * (-x) ^ (2 * n + 1)) / 2 :=
    hsum.summable.comp_injective fun a b h ↦ by omega
  have heq : (0 : ℝ) + (∑' n : ℕ,
      (((2 * n + 1)!⁻¹ : ℝ) * x ^ (2 * n + 1) - ((2 * n + 1)!⁻¹ : ℝ) * (-x) ^ (2 * n + 1)) / 2) =
      Real.sinh x :=
    (heven_zero.even_add_odd hs.hasSum).unique hsum
  rw [zero_add] at heq
  have hodd : HasSum (fun n : ℕ ↦
      (((2 * n + 1)!⁻¹ : ℝ) * x ^ (2 * n + 1) - ((2 * n + 1)!⁻¹ : ℝ) * (-x) ^ (2 * n + 1)) / 2)
      (Real.sinh x) :=
    heq ▸ hs.hasSum
  refine hodd.congr_fun fun n ↦ ?_
  rw [Odd.neg_pow ⟨n, rfl⟩]
  ring

/-! ### Two-Dimensional Hypercomplex Euler Formulas and Conics (Remark 4.10) -/

/-- General Euler formula $\exp(xi) = \cos x \cdot 1 + \sin x \cdot i$ in any real normed algebra
for an element $i$ satisfying $i^2 = -1$. -/
theorem exp_smul_sq_neg_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {i : A}
    (hi : i ^ 2 = -1) (x : ℝ) :
    NormedSpace.exp (x • i) = Real.cos x • (1 : A) + Real.sin x • i := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hcos : HasSum (fun n : ℕ ↦ (((2 * n)!⁻¹ : ℝ) * (-1 : ℝ) ^ n * x ^ (2 * n)) • (1 : A))
      (Real.cos x • (1 : A)) :=
    (hasSum_cos_series x).smul_const (1 : A)
  have hsin : HasSum
      (fun n : ℕ ↦ (((2 * n + 1)!⁻¹ : ℝ) * (-1 : ℝ) ^ n * x ^ (2 * n + 1)) • i)
      (Real.sin x • i) :=
    (hasSum_sin_series x).smul_const i
  have heven : HasSum (fun n : ℕ ↦ ((2 * n)!⁻¹ : ℝ) • (x • i) ^ (2 * n))
      (Real.cos x • (1 : A)) := by
    refine hcos.congr_fun fun n ↦ ?_
    rw [smul_pow, pow_even_of_sq_neg_one hi, smul_comm (x ^ (2 * n)) ((-1 : ℝ) ^ n),
      ← smul_smul, ← smul_smul]
  have hodd : HasSum (fun n : ℕ ↦ ((2 * n + 1)!⁻¹ : ℝ) • (x • i) ^ (2 * n + 1))
      (Real.sin x • i) := by
    refine hsin.congr_fun fun n ↦ ?_
    rw [smul_pow, pow_odd_of_sq_neg_one hi, smul_comm (x ^ (2 * n + 1)) ((-1 : ℝ) ^ n),
      ← smul_smul, ← smul_smul]
  exact (heven.even_add_odd hodd).tsum_eq

/-- Circle/ellipse Euler formula $e^{ix} = \cos x + i \sin x$ in $\mathbb{C}$ (equation (f1)). -/
theorem conic_circle_euler (x : ℝ) :
    Complex.exp (Complex.I * x) = Complex.cos x + Complex.I * Complex.sin x :=
  classical_euler_formula x

/-- Hyperbolic Euler formula $\exp(xj) = \cosh x \cdot 1 + \sinh x \cdot j$ in any real normed
algebra for an element $j$ satisfying $j^2 = 1$ (equation (f2)). -/
theorem conic_hyperbola_euler {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {j : A}
    (hj : j ^ 2 = 1) (x : ℝ) :
    NormedSpace.exp (x • j) = Real.cosh x • (1 : A) + Real.sinh x • j := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hcosh : HasSum (fun n : ℕ ↦ (((2 * n)!⁻¹ : ℝ) * x ^ (2 * n)) • (1 : A))
      (Real.cosh x • (1 : A)) :=
    (hasSum_cosh_series x).smul_const (1 : A)
  have hsinh : HasSum (fun n : ℕ ↦ (((2 * n + 1)!⁻¹ : ℝ) * x ^ (2 * n + 1)) • j)
      (Real.sinh x • j) :=
    (hasSum_sinh_series x).smul_const j
  have heven : HasSum (fun n : ℕ ↦ ((2 * n)!⁻¹ : ℝ) • (x • j) ^ (2 * n))
      (Real.cosh x • (1 : A)) := by
    refine hcosh.congr_fun fun n ↦ ?_
    rw [smul_pow, pow_even_of_sq hj, smul_smul, mul_comm]
  have hodd : HasSum (fun n : ℕ ↦ ((2 * n + 1)!⁻¹ : ℝ) • (x • j) ^ (2 * n + 1))
      (Real.sinh x • j) := by
    refine hsinh.congr_fun fun n ↦ ?_
    rw [smul_pow, pow_odd_of_sq hj, smul_smul, mul_comm]
  exact (heven.even_add_odd hodd).tsum_eq

/-- The split-complex imaginary unit $j = (1, -1) \in \mathbb{R} \times \mathbb{R}$. -/
def splitComplexJ : ℝ × ℝ := (1, -1)

/-- Evaluation lemma for `splitComplexJ`. -/
@[simp]
theorem splitComplexJ_apply : splitComplexJ = (1, -1) := by
  unfold splitComplexJ; rfl

/-- The split-complex unit satisfies $j^2 = 1$. -/
theorem splitComplexJ_sq : splitComplexJ ^ 2 = 1 := by
  ext <;> simp [pow_two]

/-- Hyperbolic Euler formula instantiated on the split-complex algebra
$\mathbb{R} \times \mathbb{R}$ with $j = (1, -1)$. -/
theorem conic_hyperbola_euler_prod (x : ℝ) :
    NormedSpace.exp (x • splitComplexJ) =
      Real.cosh x • (1 : ℝ × ℝ) + Real.sinh x • splitComplexJ :=
  conic_hyperbola_euler splitComplexJ_sq x

/-- Dual-number exponential $\exp(xh) = 1 + xh$ in any real normed algebra for a nilpotent
element $h$ satisfying $h^2 = 0$. -/
theorem exp_smul_sq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {h : A}
    (hh : h ^ 2 = 0) (x : ℝ) :
    NormedSpace.exp (x • h) = 1 + x • h := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hzero : ∀ n ∉ ({0, 1} : Finset ℕ), ((n !⁻¹ : ℝ) • (x • h) ^ n) = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [smul_pow, pow_succ_succ_of_sq_zero hh, smul_zero, smul_zero]
  rw [tsum_eq_sum hzero]
  simp

/-- Scoped normed group structure on `DualNumber ℝ` via $\|(a, b)\| = |a| + |b|$. -/
noncomputable scoped instance instNormedAddCommGroupDualReal :
    NormedAddCommGroup (DualNumber ℝ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun z ↦ |z.fst| + |z.snd|
      map_zero' := by simp
      add_le' := fun z w ↦ by
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
        linarith [abs_add_le z.fst w.fst, abs_add_le z.snd w.snd]
      neg' := fun z ↦ by simp
      eq_zero_of_map_eq_zero' := fun z hz ↦ by
        have h1 : 0 ≤ |z.fst| := abs_nonneg _
        have h2 : 0 ≤ |z.snd| := abs_nonneg _
        ext
        · exact abs_eq_zero.mp (by linarith)
        · exact abs_eq_zero.mp (by linarith) }

/-- Scoped normed ring structure on `DualNumber ℝ`. -/
noncomputable scoped instance instNormedRingDualReal :
    NormedRing (DualNumber ℝ) :=
  { instNormedAddCommGroupDualReal, (inferInstance : Ring (DualNumber ℝ)) with
    dist_eq := fun _ _ ↦ rfl
    norm_mul_le := fun z w ↦ by
      change |z.fst * w.fst| + |z.fst * w.snd + z.snd * w.fst| ≤
        (|z.fst| + |z.snd|) * (|w.fst| + |w.snd|)
      rw [abs_mul]
      have htri : |z.fst * w.snd + z.snd * w.fst| ≤
          |z.fst| * |w.snd| + |z.snd| * |w.fst| := by
        simpa [abs_mul] using abs_add_le (z.fst * w.snd) (z.snd * w.fst)
      nlinarith [abs_nonneg z.fst, abs_nonneg z.snd, abs_nonneg w.fst, abs_nonneg w.snd] }

/-- Scoped normed $\mathbb{R}$-algebra structure on `DualNumber ℝ`. -/
noncomputable scoped instance instNormedAlgebraDualReal :
    NormedAlgebra ℝ (DualNumber ℝ) where
  norm_smul_le c z := by
    change |c * z.fst| + |c * z.snd| ≤ ‖c‖ * (|z.fst| + |z.snd|)
    rw [abs_mul, abs_mul, Real.norm_eq_abs]
    ring_nf
    exact le_rfl

/-- Exponential of $x \varepsilon$ in the dual numbers $\mathbb{R}[\varepsilon]$. -/
theorem exp_dual_eps (x : ℝ) :
    NormedSpace.exp (x • (DualNumber.eps : DualNumber ℝ)) =
      1 + x • (DualNumber.eps : DualNumber ℝ) :=
  exp_smul_sq_zero DualNumber.eps_pow_two x

/-- Parabolic Euler formula $x e^{hx} = x(1 + hx)$ in the dual numbers $\mathbb{R}[\varepsilon]$
with $h = \varepsilon$, $h^2 = 0$ (equation (f3)). -/
theorem conic_parabola_euler (x : ℝ) :
    x • NormedSpace.exp (x • (DualNumber.eps : DualNumber ℝ)) =
      x • (1 + x • (DualNumber.eps : DualNumber ℝ)) := by
  rw [exp_dual_eps]

/-! ### Non-Associative Series Exponential and Quadrics (Remark 4.11) -/

/-- Recursive left-associated natural-number powers $u^{[0]} = 1$, $u^{[n+1]} = u^{[n]} \cdot u$
in an arbitrary unital magma. -/
def algPow {A : Type*} [Mul A] [One A] (u : A) : ℕ → A
  | 0 => 1
  | n + 1 => algPow u n * u

/-- Evaluation of `algPow` at `0`. -/
@[simp]
theorem algPow_zero {A : Type*} [Mul A] [One A] (u : A) : algPow u 0 = 1 := by
  unfold algPow; rfl

/-- Evaluation of `algPow` at `n + 1`. -/
@[simp]
theorem algPow_succ {A : Type*} [Mul A] [One A] (u : A) (n : ℕ) :
    algPow u (n + 1) = algPow u n * u := by
  rw [algPow]

/-- Exponential power series $\sum_{n=0}^\infty \frac{1}{n!} u^{[n]}$ in a normed real vector
space with multiplication and unit. -/
noncomputable def algExp {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Mul A] [One A] (u : A) : A :=
  ∑' n : ℕ, (n !⁻¹ : ℝ) • algPow u n

/-- Unfolding lemma for `algExp`. -/
theorem algExp_def {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Mul A] [One A] (u : A) :
    algExp u = ∑' n : ℕ, (n !⁻¹ : ℝ) • algPow u n := by
  unfold algExp; rfl

/-- Unital (not necessarily associative) real algebra axioms on a real normed space equipped with
multiplication and unit. -/
class IsUnitalRealAlgebra (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Mul A] [One A] : Prop where
  /-- Left unit law $1 \cdot x = x$. -/
  one_mul : ∀ x : A, 1 * x = x
  /-- Right unit law $x \cdot 1 = x$. -/
  mul_one : ∀ x : A, x * 1 = x
  /-- Left distributivity $x \cdot (y + z) = x \cdot y + x \cdot z$. -/
  left_distrib : ∀ x y z : A, x * (y + z) = x * y + x * z
  /-- Right distributivity $(x + y) \cdot z = x \cdot z + y \cdot z$. -/
  right_distrib : ∀ x y z : A, (x + y) * z = x * z + y * z
  /-- Left scalar compatibility $(c \cdot x) \cdot y = c \cdot (x \cdot y)$. -/
  smul_mul_assoc : ∀ (c : ℝ) (x y : A), (c • x) * y = c • (x * y)
  /-- Right scalar compatibility $x \cdot (c \cdot y) = c \cdot (x \cdot y)$. -/
  mul_smul_comm : ∀ (c : ℝ) (x y : A), x * (c • y) = c • (x * y)

/-- Every associative real normed algebra is canonically a unital real algebra. -/
scoped instance isUnitalRealAlgebra_of_normedAlgebra
    (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] : IsUnitalRealAlgebra A where
  one_mul := _root_.one_mul
  mul_one := _root_.mul_one
  left_distrib := _root_.left_distrib
  right_distrib := _root_.right_distrib
  smul_mul_assoc := _root_.smul_mul_assoc
  mul_smul_comm := _root_.mul_smul_comm

/-- On any associative real normed algebra, `algExp` agrees identically with `NormedSpace.exp`. -/
theorem algExp_eq_normedSpace_exp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (u : B) :
    algExp u = NormedSpace.exp u := by
  rw [algExp_def, NormedSpace.exp_eq_tsum ℝ]
  congr 1
  ext n
  have hpow : algPow u n = u ^ n := by
    induction n with
    | zero => rw [algPow_zero, pow_zero]
    | succ n ih => rw [algPow_succ, ih, pow_succ]
  rw [hpow]

section NonAssocAlgebra

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [Mul A] [One A]
  [hAlg : IsUnitalRealAlgebra A]

private lemma algPow_smul (c : ℝ) (u : A) (n : ℕ) : algPow (c • u) n = (c ^ n) • algPow u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [algPow_succ, ih, hAlg.smul_mul_assoc, hAlg.mul_smul_comm, smul_smul, pow_succ,
      mul_comm, algPow_succ]

private lemma algPow_even_sq_neg_one {i : A} (hi : i * i = -1) (n : ℕ) :
    algPow i (2 * n) = ((-1 : ℝ) ^ n) • (1 : A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, algPow_succ, algPow_succ, ih,
      hAlg.smul_mul_assoc, hAlg.one_mul, hAlg.smul_mul_assoc, hi,
      ← neg_one_smul ℝ (1 : A), smul_smul, pow_succ, mul_comm ((-1 : ℝ) ^ n) (-1)]

private lemma algPow_odd_sq_neg_one {i : A} (hi : i * i = -1) (n : ℕ) :
    algPow i (2 * n + 1) = ((-1 : ℝ) ^ n) • i := by
  rw [algPow_succ, algPow_even_sq_neg_one hi, hAlg.smul_mul_assoc, hAlg.one_mul]

private lemma algPow_even_sq_one {j : A} (hj : j * j = 1) (n : ℕ) :
    algPow j (2 * n) = (1 : A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, algPow_succ, algPow_succ, ih,
      hAlg.one_mul, hj]

private lemma algPow_odd_sq_one {j : A} (hj : j * j = 1) (n : ℕ) :
    algPow j (2 * n + 1) = j := by
  rw [algPow_succ, algPow_even_sq_one hj, hAlg.one_mul]

private lemma quadric_lin_comb_mul_self {e₁ e₂ : A} {σ₁ σ₂ : ℝ}
    (he₁ : e₁ * e₁ = σ₁ • (1 : A)) (he₂ : e₂ * e₂ = σ₂ • (1 : A))
    (h₁₂ : e₁ * e₂ = 0) (h₂₁ : e₂ * e₁ = 0) (a b : ℝ) :
    (a • e₁ + b • e₂) * (a • e₁ + b • e₂) = (a ^ 2 * σ₁ + b ^ 2 * σ₂) • (1 : A) := by
  calc
    (a • e₁ + b • e₂) * (a • e₁ + b • e₂)
        = ((a • e₁) * (a • e₁) + (b • e₂) * (a • e₁)) +
            ((a • e₁) * (b • e₂) + (b • e₂) * (b • e₂)) := by
          rw [hAlg.left_distrib, hAlg.right_distrib, hAlg.right_distrib]
    _ = ((a * a) • (e₁ * e₁) + (b * a) • (e₂ * e₁)) +
          ((a * b) • (e₁ * e₂) + (b * b) • (e₂ * e₂)) := by
        simp only [hAlg.smul_mul_assoc, hAlg.mul_smul_comm, smul_smul, mul_comm]
    _ = (a ^ 2 * σ₁ + b ^ 2 * σ₂) • (1 : A) := by
        rw [he₁, he₂, h₁₂, h₂₁, smul_zero, smul_zero, add_zero, zero_add, smul_smul, smul_smul,
          ← add_smul, sq, sq]

private lemma hasSum_algExp_sq_neg_one {i : A} (hi : i * i = -1) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • algPow (x • i) n)
      (Real.cos x • (1 : A) + Real.sin x • i) := by
  have hcos : HasSum (fun n : ℕ ↦ (((2 * n)!⁻¹ : ℝ) * (-1 : ℝ) ^ n * x ^ (2 * n)) • (1 : A))
      (Real.cos x • (1 : A)) :=
    (hasSum_cos_series x).smul_const (1 : A)
  have hsin : HasSum
      (fun n : ℕ ↦ (((2 * n + 1)!⁻¹ : ℝ) * (-1 : ℝ) ^ n * x ^ (2 * n + 1)) • i)
      (Real.sin x • i) :=
    (hasSum_sin_series x).smul_const i
  have heven : HasSum (fun n : ℕ ↦ ((2 * n)!⁻¹ : ℝ) • algPow (x • i) (2 * n))
      (Real.cos x • (1 : A)) := by
    refine hcos.congr_fun fun n ↦ ?_
    rw [algPow_smul, algPow_even_sq_neg_one hi, smul_comm (x ^ (2 * n)) ((-1 : ℝ) ^ n),
      ← smul_smul, ← smul_smul]
  have hodd : HasSum (fun n : ℕ ↦ ((2 * n + 1)!⁻¹ : ℝ) • algPow (x • i) (2 * n + 1))
      (Real.sin x • i) := by
    refine hsin.congr_fun fun n ↦ ?_
    rw [algPow_smul, algPow_odd_sq_neg_one hi, smul_comm (x ^ (2 * n + 1)) ((-1 : ℝ) ^ n),
      ← smul_smul, ← smul_smul]
  exact heven.even_add_odd hodd

private lemma algExp_smul_sq_neg_one {i : A} (hi : i * i = -1) (x : ℝ) :
    algExp (x • i) = Real.cos x • (1 : A) + Real.sin x • i :=
  (hasSum_algExp_sq_neg_one hi x).tsum_eq

private lemma hasSum_algExp_sq_one {j : A} (hj : j * j = 1) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • algPow (x • j) n)
      (Real.cosh x • (1 : A) + Real.sinh x • j) := by
  have hcosh : HasSum (fun n : ℕ ↦ (((2 * n)!⁻¹ : ℝ) * x ^ (2 * n)) • (1 : A))
      (Real.cosh x • (1 : A)) :=
    (hasSum_cosh_series x).smul_const (1 : A)
  have hsinh : HasSum (fun n : ℕ ↦ (((2 * n + 1)!⁻¹ : ℝ) * x ^ (2 * n + 1)) • j)
      (Real.sinh x • j) :=
    (hasSum_sinh_series x).smul_const j
  have heven : HasSum (fun n : ℕ ↦ ((2 * n)!⁻¹ : ℝ) • algPow (x • j) (2 * n))
      (Real.cosh x • (1 : A)) := by
    refine hcosh.congr_fun fun n ↦ ?_
    rw [algPow_smul, algPow_even_sq_one hj, smul_smul, mul_comm]
  have hodd : HasSum (fun n : ℕ ↦ ((2 * n + 1)!⁻¹ : ℝ) • algPow (x • j) (2 * n + 1))
      (Real.sinh x • j) := by
    refine hsinh.congr_fun fun n ↦ ?_
    rw [algPow_smul, algPow_odd_sq_one hj, smul_smul, mul_comm]
  exact heven.even_add_odd hodd

private lemma algExp_smul_sq_one {j : A} (hj : j * j = 1) (x : ℝ) :
    algExp (x • j) = Real.cosh x • (1 : A) + Real.sinh x • j :=
  (hasSum_algExp_sq_one hj x).tsum_eq

/-- Quadric Euler formula (f11): in any unital real normed algebra with $i^2 = -1$, $I^2 = -1$,
and $iI = Ii = 0$, the exponential power series satisfies
$\exp(x(i \cos y + I \sin y)) = \cos x + i \sin x \cos y + I \sin x \sin y$. -/
theorem quadric_f11 {i I : A}
    (hi : i * i = -1) (hI : I * I = -1) (hiI : i * I = 0) (hIi : I * i = 0) (x y : ℝ) :
    algExp (x • (Real.cos y • i + Real.sin y • I)) =
      Real.cos x • (1 : A) + (Real.sin x * Real.cos y) • i +
        (Real.sin x * Real.sin y) • I := by
  have hi' : i * i = (-1 : ℝ) • (1 : A) := by rw [hi, neg_one_smul]
  have hI' : I * I = (-1 : ℝ) • (1 : A) := by rw [hI, neg_one_smul]
  have hw : (Real.cos y • i + Real.sin y • I) * (Real.cos y • i + Real.sin y • I) = -1 := by
    rw [quadric_lin_comb_mul_self hi' hI' hiI hIi]
    have htrig : Real.cos y ^ 2 * (-1) + Real.sin y ^ 2 * (-1) = -1 := by
      nlinarith [Real.cos_sq_add_sin_sq y]
    rw [htrig, neg_one_smul]
  rw [algExp_smul_sq_neg_one hw, smul_add, smul_smul, smul_smul, add_assoc]

/-- Quadric Euler formula (f11b): in any unital real normed algebra with $i^2 = -1$, $I^2 = 1$,
and $iI = Ii = 0$, the exponential power series satisfies
$\exp(x(i \cosh y + I \sinh y)) = \cos x + i \sin x \cosh y + I \sin x \sinh y$. -/
theorem quadric_f11b {i I : A}
    (hi : i * i = -1) (hI : I * I = 1) (hiI : i * I = 0) (hIi : I * i = 0) (x y : ℝ) :
    algExp (x • (Real.cosh y • i + Real.sinh y • I)) =
      Real.cos x • (1 : A) + (Real.sin x * Real.cosh y) • i +
        (Real.sin x * Real.sinh y) • I := by
  have hi' : i * i = (-1 : ℝ) • (1 : A) := by rw [hi, neg_one_smul]
  have hI' : I * I = (1 : ℝ) • (1 : A) := by rw [hI, one_smul]
  have hw : (Real.cosh y • i + Real.sinh y • I) * (Real.cosh y • i + Real.sinh y • I) = -1 := by
    rw [quadric_lin_comb_mul_self hi' hI' hiI hIi]
    have hhyp : Real.cosh y ^ 2 * (-1) + Real.sinh y ^ 2 * 1 = -1 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq y]
    rw [hhyp, neg_one_smul]
  rw [algExp_smul_sq_neg_one hw, smul_add, smul_smul, smul_smul, add_assoc]

/-- Quadric Euler formula (f111): in any unital real normed algebra with $j^2 = 1$, $J^2 = 1$,
and $jJ = Jj = 0$, the exponential power series satisfies
$\exp(x(j \cos y + J \sin y)) = \cosh x + j \sinh x \cos y + J \sinh x \sin y$. -/
theorem quadric_f111 {j J : A}
    (hj : j * j = 1) (hJ : J * J = 1) (hjJ : j * J = 0) (hJj : J * j = 0) (x y : ℝ) :
    algExp (x • (Real.cos y • j + Real.sin y • J)) =
      Real.cosh x • (1 : A) + (Real.sinh x * Real.cos y) • j +
        (Real.sinh x * Real.sin y) • J := by
  have hj' : j * j = (1 : ℝ) • (1 : A) := by rw [hj, one_smul]
  have hJ' : J * J = (1 : ℝ) • (1 : A) := by rw [hJ, one_smul]
  have hw : (Real.cos y • j + Real.sin y • J) * (Real.cos y • j + Real.sin y • J) = 1 := by
    rw [quadric_lin_comb_mul_self hj' hJ' hjJ hJj]
    have htrig : Real.cos y ^ 2 * 1 + Real.sin y ^ 2 * 1 = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq y]
    rw [htrig, one_smul]
  rw [algExp_smul_sq_one hw, smul_add, smul_smul, smul_smul, add_assoc]

end NonAssocAlgebra

private lemma quadric_lin_comb_sq {A : Type*} [Ring A] [Algebra ℝ A] {e₁ e₂ : A} {σ₁ σ₂ : ℝ}
    (he₁ : e₁ ^ 2 = σ₁ • (1 : A)) (he₂ : e₂ ^ 2 = σ₂ • (1 : A)) (h₁₂ : e₁ * e₂ = 0)
    (h₂₁ : e₂ * e₁ = 0) (a b : ℝ) :
    (a • e₁ + b • e₂) ^ 2 = (a ^ 2 * σ₁ + b ^ 2 * σ₂) • (1 : A) := by
  calc
    (a • e₁ + b • e₂) ^ 2
        = (a • e₁) * (a • e₁) + (a • e₁) * (b • e₂) +
            (b • e₂) * (a • e₁) + (b • e₂) * (b • e₂) := by
          rw [pow_two, add_mul, mul_add, mul_add, ← add_assoc]
    _ = (a * a) • (e₁ ^ 2) + (a * b) • (e₁ * e₂) +
          (b * a) • (e₂ * e₁) + (b * b) • (e₂ ^ 2) := by
        simp only [smul_mul_smul_comm, pow_two]
    _ = (a ^ 2 * σ₁ + b ^ 2 * σ₂) • (1 : A) := by
        rw [he₁, he₂, h₁₂, h₂₁, smul_zero, smul_zero, add_zero, add_zero, smul_smul, smul_smul,
          ← add_smul, sq, sq]

/-- Quadric Euler formula (f111b): for $h^2 = 0$, $H^2 = 0$, and $hH = Hh = 0$,
$x \exp(h \cos y + H \sin y) = x(1 + h \cos y + H \sin y)$. -/
theorem quadric_f111b {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {h H : A}
    (hh : h ^ 2 = 0) (hH : H ^ 2 = 0) (hhH : h * H = 0) (hHh : H * h = 0) (x y : ℝ) :
    x • NormedSpace.exp (Real.cos y • h + Real.sin y • H) =
      x • ((1 : A) + Real.cos y • h + Real.sin y • H) := by
  have hh' : h ^ 2 = (0 : ℝ) • (1 : A) := by rw [hh, zero_smul]
  have hH' : H ^ 2 = (0 : ℝ) • (1 : A) := by rw [hH, zero_smul]
  have hw : (Real.cos y • h + Real.sin y • H) ^ 2 = 0 := by
    rw [quadric_lin_comb_sq hh' hH' hhH hHh]
    simp
  have hexp := exp_smul_sq_zero hw 1
  rw [one_smul] at hexp
  rw [hexp, add_assoc]

/-- Trigonometric quadric Euler formula (f1111, first branch): for $h^2 = 0$, $H^2 = 0$,
$hH = Hh = 0$, and $x \ne 0$,
$x^2 \exp(h \frac{\cos y}{x} + H \frac{\sin y}{x}) = x^2 + x \cos y \cdot h + x \sin y \cdot H$. -/
theorem quadric_f1111_trig {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {h H : A}
    (hh : h ^ 2 = 0) (hH : H ^ 2 = 0) (hhH : h * H = 0) (hHh : H * h = 0)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (x ^ 2) • NormedSpace.exp ((Real.cos y / x) • h + (Real.sin y / x) • H) =
      (x ^ 2) • (1 : A) + (x * Real.cos y) • h + (x * Real.sin y) • H := by
  have hh' : h ^ 2 = (0 : ℝ) • (1 : A) := by rw [hh, zero_smul]
  have hH' : H ^ 2 = (0 : ℝ) • (1 : A) := by rw [hH, zero_smul]
  have hw : ((Real.cos y / x) • h + (Real.sin y / x) • H) ^ 2 = 0 := by
    rw [quadric_lin_comb_sq hh' hH' hhH hHh]
    simp
  have hexp := exp_smul_sq_zero hw 1
  rw [one_smul] at hexp
  rw [hexp, smul_add, smul_add, smul_smul, smul_smul, add_assoc]
  have hc : x ^ 2 * (Real.cos y / x) = x * Real.cos y := by field_simp [hx]
  have hs : x ^ 2 * (Real.sin y / x) = x * Real.sin y := by field_simp [hx]
  rw [hc, hs]

/-- Hyperbolic quadric Euler formula (f1111, second branch): for $h^2 = 0$, $H^2 = 0$,
$hH = Hh = 0$, and $x \ne 0$,
$x^2 \exp(h \frac{\cosh y}{x} + H \frac{\sinh y}{x}) = x^2 + x \cosh y \cdot h + x \sinh y \cdot H$.
-/
theorem quadric_f1111_hyp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {h H : A}
    (hh : h ^ 2 = 0) (hH : H ^ 2 = 0) (hhH : h * H = 0) (hHh : H * h = 0)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (x ^ 2) • NormedSpace.exp ((Real.cosh y / x) • h + (Real.sinh y / x) • H) =
      (x ^ 2) • (1 : A) + (x * Real.cosh y) • h + (x * Real.sinh y) • H := by
  have hh' : h ^ 2 = (0 : ℝ) • (1 : A) := by rw [hh, zero_smul]
  have hH' : H ^ 2 = (0 : ℝ) • (1 : A) := by rw [hH, zero_smul]
  have hw : ((Real.cosh y / x) • h + (Real.sinh y / x) • H) ^ 2 = 0 := by
    rw [quadric_lin_comb_sq hh' hH' hhH hHh]
    simp
  have hexp := exp_smul_sq_zero hw 1
  rw [one_smul] at hexp
  rw [hexp, smul_add, smul_add, smul_smul, smul_smul, add_assoc]
  have hc : x ^ 2 * (Real.cosh y / x) = x * Real.cosh y := by field_simp [hx]
  have hs : x ^ 2 * (Real.sinh y / x) = x * Real.sinh y := by field_simp [hx]
  rw [hc, hs]

/-! ### Canonical Three-Dimensional Quadric Algebra `QuadricAlg σ₁ σ₂` -/

/-- Canonical 3-dimensional commutative real algebra $\mathbb{R} \oplus \mathbb{R} e_1 \oplus
\mathbb{R} e_2$ with $e_1^2 = \sigma_1$, $e_2^2 = \sigma_2$, and $e_1 e_2 = e_2 e_1 = 0$.
It is associative if and only if $\sigma_1 = \sigma_2 = 0$, and power-associative on every
2-dimensional subalgebra $\mathbb{R} \oplus \mathbb{R}(a e_1 + b e_2)$. -/
@[ext]
structure QuadricAlg (σ₁ σ₂ : ℝ) where
  /-- Scalar component along $1$. -/
  re : ℝ
  /-- First imaginary component along $e_1$. -/
  im₁ : ℝ
  /-- Second imaginary component along $e_2$. -/
  im₂ : ℝ

namespace QuadricAlg

variable {σ₁ σ₂ : ℝ}

/-- Additive zero element $(0, 0, 0)$ of `QuadricAlg σ₁ σ₂`. -/
instance : Zero (QuadricAlg σ₁ σ₂) := ⟨⟨0, 0, 0⟩⟩

/-- Multiplicative unit $(1, 0, 0)$ of `QuadricAlg σ₁ σ₂`. -/
instance : One (QuadricAlg σ₁ σ₂) := ⟨⟨1, 0, 0⟩⟩

/-- Componentwise addition on `QuadricAlg σ₁ σ₂`. -/
instance : Add (QuadricAlg σ₁ σ₂) :=
  ⟨fun u v ↦ ⟨u.re + v.re, u.im₁ + v.im₁, u.im₂ + v.im₂⟩⟩

/-- Componentwise negation on `QuadricAlg σ₁ σ₂`. -/
instance : Neg (QuadricAlg σ₁ σ₂) :=
  ⟨fun u ↦ ⟨-u.re, -u.im₁, -u.im₂⟩⟩

/-- Componentwise subtraction on `QuadricAlg σ₁ σ₂`. -/
instance : Sub (QuadricAlg σ₁ σ₂) :=
  ⟨fun u v ↦ ⟨u.re - v.re, u.im₁ - v.im₁, u.im₂ - v.im₂⟩⟩

/-- Bilinear multiplication on `QuadricAlg σ₁ σ₂` determined by $e_1^2 = \sigma_1$,
$e_2^2 = \sigma_2$, and $e_1 e_2 = e_2 e_1 = 0$. -/
instance : Mul (QuadricAlg σ₁ σ₂) :=
  ⟨fun u v ↦
    ⟨u.re * v.re + σ₁ * u.im₁ * v.im₁ + σ₂ * u.im₂ * v.im₂,
     u.re * v.im₁ + u.im₁ * v.re,
     u.re * v.im₂ + u.im₂ * v.re⟩⟩

/-- Real scalar multiplication on `QuadricAlg σ₁ σ₂`. -/
instance : SMul ℝ (QuadricAlg σ₁ σ₂) :=
  ⟨fun c u ↦ ⟨c * u.re, c * u.im₁, c * u.im₂⟩⟩

@[simp] theorem zero_re : (0 : QuadricAlg σ₁ σ₂).re = 0 := rfl
@[simp] theorem zero_im₁ : (0 : QuadricAlg σ₁ σ₂).im₁ = 0 := rfl
@[simp] theorem zero_im₂ : (0 : QuadricAlg σ₁ σ₂).im₂ = 0 := rfl

@[simp] theorem one_re : (1 : QuadricAlg σ₁ σ₂).re = 1 := rfl
@[simp] theorem one_im₁ : (1 : QuadricAlg σ₁ σ₂).im₁ = 0 := rfl
@[simp] theorem one_im₂ : (1 : QuadricAlg σ₁ σ₂).im₂ = 0 := rfl

@[simp] theorem add_re (u v : QuadricAlg σ₁ σ₂) : (u + v).re = u.re + v.re := rfl
@[simp] theorem add_im₁ (u v : QuadricAlg σ₁ σ₂) : (u + v).im₁ = u.im₁ + v.im₁ := rfl
@[simp] theorem add_im₂ (u v : QuadricAlg σ₁ σ₂) : (u + v).im₂ = u.im₂ + v.im₂ := rfl

@[simp] theorem neg_re (u : QuadricAlg σ₁ σ₂) : (-u).re = -u.re := rfl
@[simp] theorem neg_im₁ (u : QuadricAlg σ₁ σ₂) : (-u).im₁ = -u.im₁ := rfl
@[simp] theorem neg_im₂ (u : QuadricAlg σ₁ σ₂) : (-u).im₂ = -u.im₂ := rfl

@[simp] theorem sub_re (u v : QuadricAlg σ₁ σ₂) : (u - v).re = u.re - v.re := rfl
@[simp] theorem sub_im₁ (u v : QuadricAlg σ₁ σ₂) : (u - v).im₁ = u.im₁ - v.im₁ := rfl
@[simp] theorem sub_im₂ (u v : QuadricAlg σ₁ σ₂) : (u - v).im₂ = u.im₂ - v.im₂ := rfl

@[simp] theorem mul_re (u v : QuadricAlg σ₁ σ₂) :
    (u * v).re = u.re * v.re + σ₁ * u.im₁ * v.im₁ + σ₂ * u.im₂ * v.im₂ := rfl
@[simp] theorem mul_im₁ (u v : QuadricAlg σ₁ σ₂) :
    (u * v).im₁ = u.re * v.im₁ + u.im₁ * v.re := rfl
@[simp] theorem mul_im₂ (u v : QuadricAlg σ₁ σ₂) :
    (u * v).im₂ = u.re * v.im₂ + u.im₂ * v.re := rfl

@[simp] theorem smul_re (c : ℝ) (u : QuadricAlg σ₁ σ₂) : (c • u).re = c * u.re := rfl
@[simp] theorem smul_im₁ (c : ℝ) (u : QuadricAlg σ₁ σ₂) : (c • u).im₁ = c * u.im₁ := rfl
@[simp] theorem smul_im₂ (c : ℝ) (u : QuadricAlg σ₁ σ₂) : (c • u).im₂ = c * u.im₂ := rfl

/-- Additive commutative group structure on `QuadricAlg σ₁ σ₂`. -/
instance : AddCommGroup (QuadricAlg σ₁ σ₂) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- Real vector space structure on `QuadricAlg σ₁ σ₂`. -/
instance : Module ℝ (QuadricAlg σ₁ σ₂) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

/-- Non-associative commutative ring structure on `QuadricAlg σ₁ σ₂`. -/
instance : NonUnitalNonAssocCommRing (QuadricAlg σ₁ σ₂) where
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Weighted $\ell^1$ normed group structure on `QuadricAlg σ₁ σ₂` making multiplication
submultiplicative. -/
noncomputable instance : NormedAddCommGroup (QuadricAlg σ₁ σ₂) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ |u.re| + (1 + |σ₁|) * |u.im₁| + (1 + |σ₂|) * |u.im₂|
      map_zero' := by simp
      add_le' := fun u v ↦ by
        simp only [add_re, add_im₁, add_im₂]
        have h1 : 0 ≤ 1 + |σ₁| := by linarith [abs_nonneg σ₁]
        have h2 : 0 ≤ 1 + |σ₂| := by linarith [abs_nonneg σ₂]
        nlinarith [abs_add_le u.re v.re, abs_add_le u.im₁ v.im₁, abs_add_le u.im₂ v.im₂]
      neg' := fun u ↦ by simp
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        have hre : 0 ≤ |u.re| := abs_nonneg _
        have him1 : 0 ≤ (1 + |σ₁|) * |u.im₁| :=
          mul_nonneg (by linarith [abs_nonneg σ₁]) (abs_nonneg _)
        have him2 : 0 ≤ (1 + |σ₂|) * |u.im₂| :=
          mul_nonneg (by linarith [abs_nonneg σ₂]) (abs_nonneg _)
        have hpos1 : (0 : ℝ) < 1 + |σ₁| := by linarith [abs_nonneg σ₁]
        have hpos2 : (0 : ℝ) < 1 + |σ₂| := by linarith [abs_nonneg σ₂]
        ext
        · exact abs_eq_zero.mp (by linarith)
        · have hmul : (1 + |σ₁|) * |u.im₁| = 0 := by linarith
          exact abs_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos1))
        · have hmul : (1 + |σ₂|) * |u.im₂| = 0 := by linarith
          exact abs_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos2)) }

/-- Normed $\mathbb{R}$-vector space structure on `QuadricAlg σ₁ σ₂`. -/
instance : NormedSpace ℝ (QuadricAlg σ₁ σ₂) where
  norm_smul_le c u := by
    change |(c • u).re| + (1 + |σ₁|) * |(c • u).im₁| + (1 + |σ₂|) * |(c • u).im₂| ≤
      ‖c‖ * (|u.re| + (1 + |σ₁|) * |u.im₁| + (1 + |σ₂|) * |u.im₂|)
    simp only [smul_re, smul_im₁, smul_im₂, abs_mul, Real.norm_eq_abs]
    ring_nf
    exact le_rfl

/-- Unital real algebra structure on `QuadricAlg σ₁ σ₂` for all parameters
$\sigma_1, \sigma_2 \in \mathbb{R}$. -/
instance : IsUnitalRealAlgebra (QuadricAlg σ₁ σ₂) where
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  smul_mul_assoc c x y := by ext <;> simp <;> ring
  mul_smul_comm c x y := by ext <;> simp <;> ring

/-- Non-triviality of `QuadricAlg σ₁ σ₂` ($0 \ne 1$) for all parameters $\sigma_1, \sigma_2$. -/
instance : Nontrivial (QuadricAlg σ₁ σ₂) where
  exists_pair_ne := ⟨0, 1, by intro h; have := congr_arg QuadricAlg.re h; norm_num at this⟩

/-- Completeness of `QuadricAlg σ₁ σ₂` via linear homeomorphism with $\mathbb{R}^3$. -/
noncomputable instance : CompleteSpace (QuadricAlg σ₁ σ₂) := by
  let e : QuadricAlg σ₁ σ₂ ≃L[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun u ↦ (u.re, u.im₁, u.im₂)
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by
        rw [Metric.continuous_iff]
        intro u ε hε
        refine ⟨ε, hε, fun v hv ↦ ?_⟩
        rw [dist_eq_norm] at hv ⊢
        have hnorm : ‖v - u‖ = |v.re - u.re| + (1 + |σ₁|) * |v.im₁ - u.im₁| +
            (1 + |σ₂|) * |v.im₂ - u.im₂| := rfl
        have hprod : ‖(v.re, v.im₁, v.im₂) - (u.re, u.im₁, u.im₂)‖ =
            max |v.re - u.re| (max |v.im₁ - u.im₁| |v.im₂ - u.im₂|) := by
          simp [Prod.norm_def, Real.norm_eq_abs]
        rw [hprod]
        have ha : |v.re - u.re| ≤ ‖v - u‖ := by
          rw [hnorm]
          nlinarith [abs_nonneg σ₁, abs_nonneg σ₂,
            abs_nonneg (v.im₁ - u.im₁), abs_nonneg (v.im₂ - u.im₂)]
        have hb : |v.im₁ - u.im₁| ≤ ‖v - u‖ := by
          rw [hnorm]
          nlinarith [abs_nonneg σ₁, abs_nonneg σ₂, abs_nonneg (v.re - u.re),
            abs_nonneg (v.im₁ - u.im₁), abs_nonneg (v.im₂ - u.im₂)]
        have hc : |v.im₂ - u.im₂| ≤ ‖v - u‖ := by
          rw [hnorm]
          nlinarith [abs_nonneg σ₁, abs_nonneg σ₂, abs_nonneg (v.re - u.re),
            abs_nonneg (v.im₁ - u.im₁), abs_nonneg (v.im₂ - u.im₂)]
        exact max_lt (lt_of_le_of_lt ha hv) (max_lt (lt_of_le_of_lt hb hv) (lt_of_le_of_lt hc hv))
      continuous_invFun := by
        rw [Metric.continuous_iff]
        intro p ε hε
        refine ⟨ε / (3 + |σ₁| + |σ₂|), div_pos hε (by linarith [abs_nonneg σ₁, abs_nonneg σ₂]),
          fun q hq ↦ ?_⟩
        rw [dist_eq_norm] at hq ⊢
        have h1 : 0 < 3 + |σ₁| + |σ₂| := by linarith [abs_nonneg σ₁, abs_nonneg σ₂]
        have hq' : max |q.1 - p.1| (max |q.2.1 - p.2.1| |q.2.2 - p.2.2|) <
            ε / (3 + |σ₁| + |σ₂|) := by
          simpa [Prod.norm_def, Real.norm_eq_abs] using hq
        have ha : |q.1 - p.1| < ε / (3 + |σ₁| + |σ₂|) := lt_of_le_of_lt (le_max_left _ _) hq'
        have hb : |q.2.1 - p.2.1| < ε / (3 + |σ₁| + |σ₂|) :=
          lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq'
        have hc : |q.2.2 - p.2.2| < ε / (3 + |σ₁| + |σ₂|) :=
          lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hq'
        change |q.1 - p.1| + (1 + |σ₁|) * |q.2.1 - p.2.1| + (1 + |σ₂|) * |q.2.2 - p.2.2| < ε
        have hmul : (3 + |σ₁| + |σ₂|) * (ε / (3 + |σ₁| + |σ₂|)) = ε :=
          mul_div_cancel₀ ε (ne_of_gt h1)
        nlinarith [abs_nonneg σ₁, abs_nonneg σ₂] }
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨p, hp⟩ :=
    cauchySeq_tendsto_of_complete (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  refine ⟨e.symm p, ?_⟩
  exact ((e.symm.continuous.tendsto p).comp hp).congr fun n ↦ e.symm_apply_apply (u n)

/-- Submultiplicativity $\|u \cdot v\| \le \|u\| \|v\|$ in `QuadricAlg σ₁ σ₂` for all
parameters $\sigma_1, \sigma_2 \in \mathbb{R}$. -/
theorem norm_mul_le (u v : QuadricAlg σ₁ σ₂) : ‖u * v‖ ≤ ‖u‖ * ‖v‖ := by
  change |(u * v).re| + (1 + |σ₁|) * |(u * v).im₁| + (1 + |σ₂|) * |(u * v).im₂| ≤
    (|u.re| + (1 + |σ₁|) * |u.im₁| + (1 + |σ₂|) * |u.im₂|) *
      (|v.re| + (1 + |σ₁|) * |v.im₁| + (1 + |σ₂|) * |v.im₂|)
  simp only [mul_re, mul_im₁, mul_im₂]
  have hre1 : |u.re * v.re + σ₁ * u.im₁ * v.im₁ + σ₂ * u.im₂ * v.im₂| ≤
      |u.re| * |v.re| + |σ₁| * |u.im₁| * |v.im₁| + |σ₂| * |u.im₂| * |v.im₂| := by
    have h1 := abs_add_le (u.re * v.re + σ₁ * u.im₁ * v.im₁) (σ₂ * u.im₂ * v.im₂)
    have h2 := abs_add_le (u.re * v.re) (σ₁ * u.im₁ * v.im₁)
    simp only [abs_mul] at h1 h2
    linarith
  have him1 : |u.re * v.im₁ + u.im₁ * v.re| ≤ |u.re| * |v.im₁| + |u.im₁| * |v.re| := by
    simpa [abs_mul] using abs_add_le (u.re * v.im₁) (u.im₁ * v.re)
  have him2 : |u.re * v.im₂ + u.im₂ * v.re| ≤ |u.re| * |v.im₂| + |u.im₂| * |v.re| := by
    simpa [abs_mul] using abs_add_le (u.re * v.im₂) (u.im₂ * v.re)
  have h1 : 0 ≤ 1 + |σ₁| := by linarith [abs_nonneg σ₁]
  have h2 : 0 ≤ 1 + |σ₂| := by linarith [abs_nonneg σ₂]
  have hb : |σ₁| * |u.im₁| * |v.im₁| ≤ ((1 + |σ₁|) * |u.im₁|) * ((1 + |σ₁|) * |v.im₁|) := by
    have hs : |σ₁| ≤ (1 + |σ₁|) ^ 2 := by nlinarith [abs_nonneg σ₁]
    have hm : 0 ≤ |u.im₁| * |v.im₁| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have hc : |σ₂| * |u.im₂| * |v.im₂| ≤ ((1 + |σ₂|) * |u.im₂|) * ((1 + |σ₂|) * |v.im₂|) := by
    have hs : |σ₂| ≤ (1 + |σ₂|) ^ 2 := by nlinarith [abs_nonneg σ₂]
    have hm : 0 ≤ |u.im₂| * |v.im₂| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have hm1 : (1 + |σ₁|) * |u.re * v.im₁ + u.im₁ * v.re| ≤
      |u.re| * ((1 + |σ₁|) * |v.im₁|) + ((1 + |σ₁|) * |u.im₁|) * |v.re| := by nlinarith
  have hm2 : (1 + |σ₂|) * |u.re * v.im₂ + u.im₂ * v.re| ≤
      |u.re| * ((1 + |σ₂|) * |v.im₂|) + ((1 + |σ₂|) * |u.im₂|) * |v.re| := by nlinarith
  have hcross1 : 0 ≤ ((1 + |σ₁|) * |u.im₁|) * ((1 + |σ₂|) * |v.im₂|) := by positivity
  have hcross2 : 0 ≤ ((1 + |σ₂|) * |u.im₂|) * ((1 + |σ₁|) * |v.im₁|) := by positivity
  linarith

/-- `QuadricAlg σ₁ σ₂` is associative if and only if $\sigma_1 = 0$ and $\sigma_2 = 0$. -/
theorem associative_iff_zero :
    (∀ a b c : QuadricAlg σ₁ σ₂, (a * b) * c = a * (b * c)) ↔ σ₁ = 0 ∧ σ₂ = 0 := by
  constructor
  · intro h
    have h1 := h ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩
    have h2 := h ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 1, 0⟩
    have h1' : σ₁ = 0 := by
      simpa using congr_arg QuadricAlg.im₂ h1
    have h2' : σ₂ = 0 := by
      simpa using congr_arg QuadricAlg.im₁ h2
    exact ⟨h1', h2'⟩
  · rintro ⟨rfl, rfl⟩ a b c
    ext <;> simp <;> ring

/-- Associative commutative ring structure on the dual-plane algebra `QuadricAlg 0 0`. -/
instance : CommRing (QuadricAlg 0 0) where
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Associative real algebra structure on `QuadricAlg 0 0`. -/
instance : Algebra ℝ (QuadricAlg 0 0) where
  algebraMap :=
    { toFun := fun r ↦ ⟨r, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b ↦ by ext <;> simp
      map_zero' := rfl
      map_add' := fun a b ↦ by ext <;> simp }
  commutes' r a := mul_comm _ _
  smul_def' r a := by ext <;> simp

/-- Normed ring structure on the associative dual-plane algebra `QuadricAlg 0 0`. -/
noncomputable instance : NormedRing (QuadricAlg 0 0) :=
  { (inferInstance : NormedAddCommGroup (QuadricAlg 0 0)),
    (inferInstance : Ring (QuadricAlg 0 0)) with
    dist_eq := fun _ _ ↦ rfl
    norm_mul_le := norm_mul_le }

/-- Normed $\mathbb{R}$-algebra structure on `QuadricAlg 0 0`. -/
instance : NormedAlgebra ℝ (QuadricAlg 0 0) where
  norm_smul_le := norm_smul_le

/-- First canonical imaginary generator $e_1 = (0, 1, 0)$ of `QuadricAlg σ₁ σ₂`. -/
def e₁ (σ₁ σ₂ : ℝ) : QuadricAlg σ₁ σ₂ := ⟨0, 1, 0⟩

/-- Second canonical imaginary generator $e_2 = (0, 0, 1)$ of `QuadricAlg σ₁ σ₂`. -/
def e₂ (σ₁ σ₂ : ℝ) : QuadricAlg σ₁ σ₂ := ⟨0, 0, 1⟩

@[simp] theorem e₁_re : (e₁ σ₁ σ₂).re = 0 := by unfold e₁; rfl
@[simp] theorem e₁_im₁ : (e₁ σ₁ σ₂).im₁ = 1 := by unfold e₁; rfl
@[simp] theorem e₁_im₂ : (e₁ σ₁ σ₂).im₂ = 0 := by unfold e₁; rfl

@[simp] theorem e₂_re : (e₂ σ₁ σ₂).re = 0 := by unfold e₂; rfl
@[simp] theorem e₂_im₁ : (e₂ σ₁ σ₂).im₁ = 0 := by unfold e₂; rfl
@[simp] theorem e₂_im₂ : (e₂ σ₁ σ₂).im₂ = 1 := by unfold e₂; rfl

/-- Generator relation $e_1 * e_1 = \sigma_1 \cdot 1$ in `QuadricAlg σ₁ σ₂`. -/
@[simp]
theorem e₁_mul_e₁ (σ₁ σ₂ : ℝ) : e₁ σ₁ σ₂ * e₁ σ₁ σ₂ = σ₁ • (1 : QuadricAlg σ₁ σ₂) := by
  ext <;> simp

/-- Generator relation $e_2 * e_2 = \sigma_2 \cdot 1$ in `QuadricAlg σ₁ σ₂`. -/
@[simp]
theorem e₂_mul_e₂ (σ₁ σ₂ : ℝ) : e₂ σ₁ σ₂ * e₂ σ₁ σ₂ = σ₂ • (1 : QuadricAlg σ₁ σ₂) := by
  ext <;> simp

/-- Orthogonality relation $e_1 e_2 = 0$ in `QuadricAlg σ₁ σ₂`. -/
@[simp]
theorem e₁_mul_e₂ (σ₁ σ₂ : ℝ) : e₁ σ₁ σ₂ * e₂ σ₁ σ₂ = 0 := by
  ext <;> simp

/-- Orthogonality relation $e_2 e_1 = 0$ in `QuadricAlg σ₁ σ₂`. -/
@[simp]
theorem e₂_mul_e₁ (σ₁ σ₂ : ℝ) : e₂ σ₁ σ₂ * e₁ σ₁ σ₂ = 0 := by
  ext <;> simp

/-- In `QuadricAlg 0 0`, $e_1^2 = 0$. -/
@[simp]
theorem e₁_sq_zero : (e₁ 0 0) ^ 2 = 0 := by
  ext <;> simp [pow_two]

/-- In `QuadricAlg 0 0`, $e_2^2 = 0$. -/
@[simp]
theorem e₂_sq_zero : (e₂ 0 0) ^ 2 = 0 := by
  ext <;> simp [pow_two]

/-- Exponential series $\exp(u) = \sum_{n=0}^\infty \frac{1}{n!} u^{[n]}$ on `QuadricAlg σ₁ σ₂`. -/
noncomputable def exp (u : QuadricAlg σ₁ σ₂) : QuadricAlg σ₁ σ₂ :=
  algExp u

/-- Unfolding lemma for `QuadricAlg.exp`. -/
theorem exp_def (u : QuadricAlg σ₁ σ₂) :
    exp u = ∑' n : ℕ, (n !⁻¹ : ℝ) • algPow u n :=
  algExp_def u

private lemma norm_algPow_le (u : QuadricAlg σ₁ σ₂) (n : ℕ) :
    ‖algPow u n‖ ≤ ‖(1 : QuadricAlg σ₁ σ₂)‖ * ‖u‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ‖algPow u (n + 1)‖ = ‖algPow u n * u‖ := by rw [algPow_succ]
      _ ≤ ‖algPow u n‖ * ‖u‖ := norm_mul_le _ _
      _ ≤ (‖(1 : QuadricAlg σ₁ σ₂)‖ * ‖u‖ ^ n) * ‖u‖ :=
        mul_le_mul_of_nonneg_right ih (norm_nonneg u)
      _ = ‖(1 : QuadricAlg σ₁ σ₂)‖ * ‖u‖ ^ (n + 1) := by rw [pow_succ]; ring

/-- Norm-summability of the exponential power series on `QuadricAlg σ₁ σ₂` for all parameters
$\sigma_1, \sigma_2 \in \mathbb{R}$. -/
theorem summable_exp_series (u : QuadricAlg σ₁ σ₂) :
    Summable fun n : ℕ ↦ (n !⁻¹ : ℝ) • algPow u n := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial ‖u‖).mul_left ‖(1 : QuadricAlg σ₁ σ₂)‖) ?_
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (n !⁻¹ : ℝ) * ‖algPow u n‖ ≤ (n !⁻¹ : ℝ) * (‖(1 : QuadricAlg σ₁ σ₂)‖ * ‖u‖ ^ n) :=
      mul_le_mul_of_nonneg_left (norm_algPow_le u n) (by positivity)
    _ = ‖(1 : QuadricAlg σ₁ σ₂)‖ * (‖u‖ ^ n / n !) := by rw [div_eq_inv_mul]; ring

/-- Convergence of the exponential series $\sum_{n=0}^\infty \frac{1}{n!} u^{[n]}$ to
`QuadricAlg.exp u` for every $u \in \mathrm{QuadricAlg}(\sigma_1, \sigma_2)$. -/
theorem hasSum_exp (u : QuadricAlg σ₁ σ₂) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • algPow u n) (exp u) :=
  (summable_exp_series u).hasSum

end QuadricAlg

/-- Instantiation of quadric formula (f11) on the nontrivial 3-dimensional real algebra
`QuadricAlg (-1) (-1)`. -/
theorem quadricAlg_f11 (x y : ℝ) :
    QuadricAlg.exp (x • (Real.cos y • QuadricAlg.e₁ (-1) (-1) +
        Real.sin y • QuadricAlg.e₂ (-1) (-1))) =
      Real.cos x • (1 : QuadricAlg (-1) (-1)) +
        (Real.sin x * Real.cos y) • QuadricAlg.e₁ (-1) (-1) +
        (Real.sin x * Real.sin y) • QuadricAlg.e₂ (-1) (-1) :=
  quadric_f11 (by simp) (by simp)
    (QuadricAlg.e₁_mul_e₂ (-1) (-1)) (QuadricAlg.e₂_mul_e₁ (-1) (-1)) x y

/-- Instantiation of quadric formula (f11b) on the nontrivial 3-dimensional real algebra
`QuadricAlg (-1) 1` (resolving the $j$/$I$ symbol collision in `SM5final5bis11.tex` eq. (f11b),
where $I^2 = 1$). -/
theorem quadricAlg_f11b (x y : ℝ) :
    QuadricAlg.exp (x • (Real.cosh y • QuadricAlg.e₁ (-1) 1 +
        Real.sinh y • QuadricAlg.e₂ (-1) 1)) =
      Real.cos x • (1 : QuadricAlg (-1) 1) +
        (Real.sin x * Real.cosh y) • QuadricAlg.e₁ (-1) 1 +
        (Real.sin x * Real.sinh y) • QuadricAlg.e₂ (-1) 1 :=
  quadric_f11b (by simp) (by simp)
    (QuadricAlg.e₁_mul_e₂ (-1) 1) (QuadricAlg.e₂_mul_e₁ (-1) 1) x y

/-- Instantiation of quadric formula (f111) on the nontrivial 3-dimensional real algebra
`QuadricAlg 1 1`. -/
theorem quadricAlg_f111 (x y : ℝ) :
    QuadricAlg.exp (x • (Real.cos y • QuadricAlg.e₁ 1 1 +
        Real.sin y • QuadricAlg.e₂ 1 1)) =
      Real.cosh x • (1 : QuadricAlg 1 1) +
        (Real.sinh x * Real.cos y) • QuadricAlg.e₁ 1 1 +
        (Real.sinh x * Real.sin y) • QuadricAlg.e₂ 1 1 :=
  quadric_f111 (by simp) (by simp)
    (QuadricAlg.e₁_mul_e₂ 1 1) (QuadricAlg.e₂_mul_e₁ 1 1) x y

/-- Instantiation of quadric formula (f111b) on `QuadricAlg 0 0`. -/
theorem quadricAlg_f111b (x y : ℝ) :
    x • NormedSpace.exp (Real.cos y • QuadricAlg.e₁ 0 0 +
        Real.sin y • QuadricAlg.e₂ 0 0) =
      x • ((1 : QuadricAlg 0 0) +
        Real.cos y • QuadricAlg.e₁ 0 0 +
        Real.sin y • QuadricAlg.e₂ 0 0) :=
  quadric_f111b QuadricAlg.e₁_sq_zero QuadricAlg.e₂_sq_zero (by simp) (by simp) x y

/-- Instantiation of trigonometric quadric formula (f1111) on `QuadricAlg 0 0`. -/
theorem quadricAlg_f1111_trig {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (x ^ 2) • NormedSpace.exp ((Real.cos y / x) • QuadricAlg.e₁ 0 0 +
        (Real.sin y / x) • QuadricAlg.e₂ 0 0) =
      (x ^ 2) • (1 : QuadricAlg 0 0) +
        (x * Real.cos y) • QuadricAlg.e₁ 0 0 +
        (x * Real.sin y) • QuadricAlg.e₂ 0 0 :=
  quadric_f1111_trig QuadricAlg.e₁_sq_zero QuadricAlg.e₂_sq_zero (by simp) (by simp) hx y

/-- Instantiation of hyperbolic quadric formula (f1111) on `QuadricAlg 0 0`. -/
theorem quadricAlg_f1111_hyp {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (x ^ 2) • NormedSpace.exp ((Real.cosh y / x) • QuadricAlg.e₁ 0 0 +
        (Real.sinh y / x) • QuadricAlg.e₂ 0 0) =
      (x ^ 2) • (1 : QuadricAlg 0 0) +
        (x * Real.cosh y) • QuadricAlg.e₁ 0 0 +
        (x * Real.sinh y) • QuadricAlg.e₂ 0 0 :=
  quadric_f1111_hyp QuadricAlg.e₁_sq_zero QuadricAlg.e₂_sq_zero (by simp) (by simp) hx y

/-- On the associative dual-plane algebra `QuadricAlg 0 0`, `QuadricAlg.exp` agrees
unconditionally with `NormedSpace.exp`. -/
theorem quadricAlg_exp_zero_eq_normedExp (u : QuadricAlg 0 0) :
    QuadricAlg.exp u = NormedSpace.exp u :=
  algExp_eq_normedSpace_exp u

end Papers.arxiv_2609_18224
