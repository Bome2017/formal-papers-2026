module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendry M. Lim, "Normal-ordered equivalent
   of the Weyl ordering of $\hat{q}^j \hat{p}^k$", arXiv:2602.21538 (v1),
   https://arxiv.org/abs/2602.21538v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BesselNumber.Basic
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions, Ladder Operators, Weyl Ordering, and Combinatorial Coefficients

This module introduces the foundational definitions and basic algebraic identities for the
formalization of Hendry M. Lim, *Normal-ordered equivalent of the Weyl ordering of
$\hat{q}^j \hat{p}^k$* (`arXiv:2602.21538v1`):

- **Ladder operators and canonical commutation relations (§1, §2.2)**: `annihilationOfQP`,
  `creationOfQP`, `qOfLadder`, `pOfLadder`, proving `[\hat{a}, \hat{a}^\dagger] = 1` from
  `[\hat{q}, \hat{p}] = i \hbar` (`0 < \hbar`) and its inverse.
- **Weyl ordering and forced orderings (§2.1, §2.3)**: `weylOrderDistinct` (average over all
  `N_{jk} = \binom{j+k}{j}` distinct word orderings), `weylQuantize` (linear Weyl quantization of
  bivariate polynomials), and `weylOrderForced` (average over all `(j+k)!` forced orderings).
- **Combinatorial definitions (§2.3, §B)**: `etaPoly`, `lambdaCoeff`, `xiCoeff` (linked directly to
  `Nat.besselNumber`), `stepIndicator`, `truncChoose`, `zetaSum`, `hCoeffUnit`, and `hCoeff`.

## Main declarations

- `Papers.arxiv_2602_21538.annihilationOfQP`, `Papers.arxiv_2602_21538.creationOfQP`,
  `Papers.arxiv_2602_21538.ccr_ladder_of_qp`: ladder operators and CCR.
- `Papers.arxiv_2602_21538.weylOrderDistinct`, `Papers.arxiv_2602_21538.weylOrderForced`,
  `Papers.arxiv_2602_21538.weylQuantize`, `Papers.arxiv_2602_21538.ladderSignProduct`,
  `Papers.arxiv_2602_21538.generalSignProduct`: Weyl ordering and polynomial quantization.
- `Papers.arxiv_2602_21538.etaPoly`, `Papers.arxiv_2602_21538.lambdaCoeff`,
  `Papers.arxiv_2602_21538.xiCoeff`, `Papers.arxiv_2602_21538.zetaSum`,
  `Papers.arxiv_2602_21538.hCoeffUnit`, `Papers.arxiv_2602_21538.hCoeff`: normal-ordering
  combinatorial coefficients.

## Source correspondence

- `preprint_1.tex:91,135-137` — `annihilationOfQP`, `creationOfQP`, `ccr_ladder_of_qp`.
- `preprint_1.tex:113,124-127` — `weylOrderDistinct`, `weylQuantize`, `weylOrderDistinct_one_one`.
- `preprint_1.tex:148-152` — `weylForcedSum`, `weylOrderForced`, `ladderSignProduct`.
- `preprint_1.tex:157-200,324,452` — `etaPoly`, `lambdaCoeff`, `xiCoeff`, `stepIndicator`,
  `truncChoose`, `zetaSum`, `hCoeffUnit`, `hCoeff`.
-/

public section

namespace Papers.arxiv_2602_21538

open scoped Nat

/-! ### 1. Ladder Operators and Canonical Commutation Relations -/

section LadderOperators

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The annihilation operator `\hat{a} = (\hat{q} + i\hat{p}) / \sqrt{2\hbar}` associated with
canonical position `q`, momentum `p`, and reduced Planck constant `ℏ`. -/
noncomputable def annihilationOfQP (ℏ : ℝ) (q p : A) : A :=
  ((Real.sqrt (2 * ℏ) : ℂ)⁻¹) • (q + Complex.I • p)

/-- Definitional unfolding lemma for `annihilationOfQP`. -/
theorem annihilationOfQP_def (ℏ : ℝ) (q p : A) :
    annihilationOfQP ℏ q p = ((Real.sqrt (2 * ℏ) : ℂ)⁻¹) • (q + Complex.I • p) := by
  rfl

/-- The creation operator `\hat{a}^\dagger = (\hat{q} - i\hat{p}) / \sqrt{2\hbar}` associated with
canonical position `q`, momentum `p`, and reduced Planck constant `ℏ`. -/
noncomputable def creationOfQP (ℏ : ℝ) (q p : A) : A :=
  ((Real.sqrt (2 * ℏ) : ℂ)⁻¹) • (q - Complex.I • p)

/-- Definitional unfolding lemma for `creationOfQP`. -/
theorem creationOfQP_def (ℏ : ℝ) (q p : A) :
    creationOfQP ℏ q p = ((Real.sqrt (2 * ℏ) : ℂ)⁻¹) • (q - Complex.I • p) := by
  rfl

/-- Reconstructed position operator `\hat{q} = \sqrt{\hbar / 2} (\hat{a}^\dagger + \hat{a})`. -/
noncomputable def qOfLadder (ℏ : ℝ) (a aDag : A) : A :=
  (Real.sqrt (ℏ / 2) : ℂ) • (aDag + a)

/-- Definitional unfolding lemma for `qOfLadder`. -/
theorem qOfLadder_def (ℏ : ℝ) (a aDag : A) :
    qOfLadder ℏ a aDag = (Real.sqrt (ℏ / 2) : ℂ) • (aDag + a) := by
  rfl

/-- Reconstructed momentum operator `\hat{p} = i \sqrt{\hbar / 2} (\hat{a}^\dagger - \hat{a})`. -/
noncomputable def pOfLadder (ℏ : ℝ) (a aDag : A) : A :=
  (Complex.I * (Real.sqrt (ℏ / 2) : ℂ)) • (aDag - a)

/-- Definitional unfolding lemma for `pOfLadder`. -/
theorem pOfLadder_def (ℏ : ℝ) (a aDag : A) :
    pOfLadder ℏ a aDag = (Complex.I * (Real.sqrt (ℏ / 2) : ℂ)) • (aDag - a) := by
  rfl

/-- When `q` and `p` are self-adjoint in a complex `*`-algebra, the adjoint of
`annihilationOfQP ℏ q p` is `creationOfQP ℏ q p`. -/
theorem star_annihilationOfQP [StarRing A] [StarModule ℂ A] (ℏ : ℝ) {q p : A}
    (hq : IsSelfAdjoint q) (hp : IsSelfAdjoint p) :
    star (annihilationOfQP ℏ q p) = creationOfQP ℏ q p := by
  rw [annihilationOfQP_def, creationOfQP_def, star_smul, star_add, star_smul]
  rw [hq.star_eq, hp.star_eq]
  simp [Complex.star_def, sub_eq_add_neg]

private lemma sqrt_two_mul_pos {ℏ : ℝ} (hℏ : 0 < ℏ) : 0 < Real.sqrt (2 * ℏ) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma two_mul_sqrt_half_eq_sqrt_two_mul (ℏ : ℝ) :
    2 * Real.sqrt (ℏ / 2) = Real.sqrt (2 * ℏ) := by
  have h1 : 0 ≤ (2 : ℝ) := by norm_num
  calc
    2 * Real.sqrt (ℏ / 2) = Real.sqrt (2 * 2) * Real.sqrt (ℏ / 2) := by
      rw [Real.sqrt_mul_self h1]
    _ = Real.sqrt (2 * 2 * (ℏ / 2)) := (Real.sqrt_mul (by norm_num) (ℏ / 2)).symm
    _ = Real.sqrt (2 * ℏ) := by ring_nf

/-- Recovering `q` from the annihilation and creation operators whenever `0 < ℏ`. -/
theorem q_eq_of_annihilation_creation {ℏ : ℝ} (hℏ : 0 < ℏ) (q p : A) :
    q = qOfLadder ℏ (annihilationOfQP ℏ q p) (creationOfQP ℏ q p) := by
  rw [qOfLadder_def, creationOfQP_def, annihilationOfQP_def]
  have hsne : (Real.sqrt (2 * ℏ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_two_mul_pos hℏ).ne'
  have h2 : (2 : ℂ) * (Real.sqrt (ℏ / 2) : ℂ) = (Real.sqrt (2 * ℏ) : ℂ) := by
    exact_mod_cast two_mul_sqrt_half_eq_sqrt_two_mul ℏ
  have hsum : (q - Complex.I • p) + (q + Complex.I • p) = (2 : ℂ) • q := by
    rw [two_smul]
    abel
  rw [← smul_add, hsum, smul_smul, smul_smul]
  have hcoef : (Real.sqrt (ℏ / 2) : ℂ) * (Real.sqrt (2 * ℏ) : ℂ)⁻¹ * 2 = 1 := by
    calc
      (Real.sqrt (ℏ / 2) : ℂ) * (Real.sqrt (2 * ℏ) : ℂ)⁻¹ * 2
          = ((2 : ℂ) * (Real.sqrt (ℏ / 2) : ℂ)) * (Real.sqrt (2 * ℏ) : ℂ)⁻¹ := by ring
      _ = (Real.sqrt (2 * ℏ) : ℂ) * (Real.sqrt (2 * ℏ) : ℂ)⁻¹ := by rw [h2]
      _ = 1 := mul_inv_cancel₀ hsne
  rw [hcoef, one_smul]

/-- Recovering `p` from the annihilation and creation operators whenever `0 < ℏ`. -/
theorem p_eq_of_annihilation_creation {ℏ : ℝ} (hℏ : 0 < ℏ) (q p : A) :
    p = pOfLadder ℏ (annihilationOfQP ℏ q p) (creationOfQP ℏ q p) := by
  rw [pOfLadder_def, creationOfQP_def, annihilationOfQP_def]
  have hsne : (Real.sqrt (2 * ℏ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_two_mul_pos hℏ).ne'
  have h2 : (2 : ℂ) * (Real.sqrt (ℏ / 2) : ℂ) = (Real.sqrt (2 * ℏ) : ℂ) := by
    exact_mod_cast two_mul_sqrt_half_eq_sqrt_two_mul ℏ
  have hsub : (q - Complex.I • p) - (q + Complex.I • p) = (-2 * Complex.I) • p := by
    calc
      (q - Complex.I • p) - (q + Complex.I • p) = -(Complex.I • p) - Complex.I • p := by abel
      _ = (-2 * Complex.I) • p := by
        rw [neg_mul, neg_smul, two_mul, add_smul]
        abel
  rw [← smul_sub, hsub, smul_smul, smul_smul]
  have hcoef :
      Complex.I * (Real.sqrt (ℏ / 2) : ℂ) * (Real.sqrt (2 * ℏ) : ℂ)⁻¹ * (-2 * Complex.I) =
        1 := by
    calc
      Complex.I * (Real.sqrt (ℏ / 2) : ℂ) * (Real.sqrt (2 * ℏ) : ℂ)⁻¹ * (-2 * Complex.I)
          = ((2 : ℂ) * (Real.sqrt (ℏ / 2) : ℂ)) * (Real.sqrt (2 * ℏ) : ℂ)⁻¹ *
              (-(Complex.I * Complex.I)) := by ring
      _ = (Real.sqrt (2 * ℏ) : ℂ) * (Real.sqrt (2 * ℏ) : ℂ)⁻¹ * 1 := by
        rw [h2, Complex.I_mul_I, neg_neg]
      _ = 1 := by rw [mul_inv_cancel₀ hsne, mul_one]
  rw [hcoef, one_smul]

/-- Canonical commutation relation `[\hat{a}, \hat{a}^\dagger] = 1` derived from
`[\hat{q}, \hat{p}] = i\hbar` (`0 < ℏ`). -/
theorem ccr_ladder_of_qp {ℏ : ℝ} (hℏ : 0 < ℏ) {q p : A}
    (hqp : q * p - p * q = (Complex.I * (ℏ : ℂ)) • 1) :
    annihilationOfQP ℏ q p * creationOfQP ℏ q p -
      creationOfQP ℏ q p * annihilationOfQP ℏ q p = 1 := by
  rw [annihilationOfQP_def, creationOfQP_def]
  have h2ℏ : (Real.sqrt (2 * ℏ) : ℂ) ^ 2 = (2 * ℏ : ℂ) := by
    have hsq : Real.sqrt (2 * ℏ) * Real.sqrt (2 * ℏ) = 2 * ℏ := Real.mul_self_sqrt (by positivity)
    rw [sq]
    exact_mod_cast hsq
  have h2ℏ_ne : (2 * (ℏ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hℏ.ne')
  calc
    ((Real.sqrt (2 * ℏ) : ℂ)⁻¹ • (q + Complex.I • p)) *
          ((Real.sqrt (2 * ℏ) : ℂ)⁻¹ • (q - Complex.I • p)) -
        ((Real.sqrt (2 * ℏ) : ℂ)⁻¹ • (q - Complex.I • p)) *
          ((Real.sqrt (2 * ℏ) : ℂ)⁻¹ • (q + Complex.I • p))
        = ((Real.sqrt (2 * ℏ) : ℂ)⁻¹ * (Real.sqrt (2 * ℏ) : ℂ)⁻¹) •
            ((q + Complex.I • p) * (q - Complex.I • p) -
              (q - Complex.I • p) * (q + Complex.I • p)) := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← smul_sub]
    _ = ((2 * (ℏ : ℂ))⁻¹) • ((-2 * Complex.I) • (q * p - p * q)) := by
          rw [← mul_inv, ← sq, h2ℏ]
          congr 1
          simp only [mul_sub, sub_mul, add_mul, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul, Complex.I_mul_I,
            neg_mul, neg_smul, two_mul, add_smul]
          abel
    _ = ((2 * (ℏ : ℂ))⁻¹ * (-2 * Complex.I) * (Complex.I * (ℏ : ℂ))) • (1 : A) := by
          rw [hqp, smul_smul, smul_smul]
    _ = 1 := by
          have hc : (2 * (ℏ : ℂ))⁻¹ * (-2 * Complex.I) * (Complex.I * (ℏ : ℂ)) = 1 := by
            calc
              (2 * (ℏ : ℂ))⁻¹ * (-2 * Complex.I) * (Complex.I * (ℏ : ℂ))
                  = (2 * (ℏ : ℂ))⁻¹ * (2 * (ℏ : ℂ)) * (-(Complex.I * Complex.I)) := by ring
              _ = 1 := by rw [inv_mul_cancel₀ h2ℏ_ne, Complex.I_mul_I, neg_neg, mul_one]
          rw [hc, one_smul]

/-- Weyl-pair formulation of `ccr_ladder_of_qp` on `Unit`. -/
theorem isWeylPair_ladder_of_qp {ℏ : ℝ} (hℏ : 0 < ℏ) {q p : A}
    (hqp : q * p - p * q = (Complex.I * (ℏ : ℂ)) • 1) :
    IsWeylPair (fun _ : Unit ↦ creationOfQP ℏ q p) (fun _ : Unit ↦ annihilationOfQP ℏ q p) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    fun _ ↦ ?_⟩
  have h := ccr_ladder_of_qp hℏ hqp
  exact sub_eq_iff_eq_add'.mp h

/-- Converse CCR: starting from `[a, a†] = 1` and `0 < ℏ`, `qOfLadder` and `pOfLadder` satisfy
`[q, p] = i\hbar`. -/
theorem ccr_qp_of_ladder {ℏ : ℝ} (hℏ : 0 < ℏ) {a aDag : A} (hccr : a * aDag - aDag * a = 1) :
    qOfLadder ℏ a aDag * pOfLadder ℏ a aDag - pOfLadder ℏ a aDag * qOfLadder ℏ a aDag =
      (Complex.I * (ℏ : ℂ)) • 1 := by
  rw [qOfLadder_def, pOfLadder_def]
  have hhalf : (Real.sqrt (ℏ / 2) : ℂ) * (Real.sqrt (ℏ / 2) : ℂ) = (ℏ : ℂ) / 2 := by
    have hsq : Real.sqrt (ℏ / 2) * Real.sqrt (ℏ / 2) = ℏ / 2 := Real.mul_self_sqrt (by positivity)
    exact_mod_cast hsq
  have hc : (Real.sqrt (ℏ / 2) : ℂ) * (Complex.I * (Real.sqrt (ℏ / 2) : ℂ)) =
      Complex.I * ((ℏ : ℂ) / 2) := by
    rw [mul_left_comm, hhalf]
  calc
    ((Real.sqrt (ℏ / 2) : ℂ) • (aDag + a)) *
          ((Complex.I * (Real.sqrt (ℏ / 2) : ℂ)) • (aDag - a)) -
        ((Complex.I * (Real.sqrt (ℏ / 2) : ℂ)) • (aDag - a)) *
          ((Real.sqrt (ℏ / 2) : ℂ) • (aDag + a))
        = ((Real.sqrt (ℏ / 2) : ℂ) * (Complex.I * (Real.sqrt (ℏ / 2) : ℂ))) •
            ((aDag + a) * (aDag - a)) -
          ((Real.sqrt (ℏ / 2) : ℂ) * (Complex.I * (Real.sqrt (ℏ / 2) : ℂ))) •
            ((aDag - a) * (aDag + a)) := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          rw [mul_comm (Complex.I * (Real.sqrt (ℏ / 2) : ℂ))]
    _ = (Complex.I * ((ℏ : ℂ) / 2)) • ((2 : ℂ) • (a * aDag - aDag * a)) := by
          rw [← smul_sub, hc]
          congr 1
          simp only [mul_sub, sub_mul, add_mul, mul_add]
          rw [two_smul]
          abel
    _ = (Complex.I * (ℏ : ℂ)) • 1 := by
          rw [hccr, smul_smul]
          congr 1
          ring

/-- Recovering `a` from `qOfLadder` and `pOfLadder` when `0 < ℏ`. -/
@[simp]
theorem annihilationOfQP_qOfLadder_pOfLadder {ℏ : ℝ} (hℏ : 0 < ℏ) (a aDag : A) :
    annihilationOfQP ℏ (qOfLadder ℏ a aDag) (pOfLadder ℏ a aDag) = a := by
  rw [annihilationOfQP_def, qOfLadder_def, pOfLadder_def]
  have hsne : (Real.sqrt (2 * ℏ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_two_mul_pos hℏ).ne'
  have h2 : (2 : ℂ) * (Real.sqrt (ℏ / 2) : ℂ) = (Real.sqrt (2 * ℏ) : ℂ) := by
    exact_mod_cast two_mul_sqrt_half_eq_sqrt_two_mul ℏ
  have hsum :
      (Real.sqrt (ℏ / 2) : ℂ) • (aDag + a) +
        Complex.I • ((Complex.I * (Real.sqrt (ℏ / 2) : ℂ)) • (aDag - a)) =
      ((2 : ℂ) * (Real.sqrt (ℏ / 2) : ℂ)) • a := by
    rw [smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, smul_add, smul_sub,
      two_mul, add_smul]
    abel
  rw [hsum, h2, smul_smul, inv_mul_cancel₀ hsne, one_smul]

/-- Recovering `a†` from `qOfLadder` and `pOfLadder` when `0 < ℏ`. -/
@[simp]
theorem creationOfQP_qOfLadder_pOfLadder {ℏ : ℝ} (hℏ : 0 < ℏ) (a aDag : A) :
    creationOfQP ℏ (qOfLadder ℏ a aDag) (pOfLadder ℏ a aDag) = aDag := by
  rw [creationOfQP_def, qOfLadder_def, pOfLadder_def]
  have hsne : (Real.sqrt (2 * ℏ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_two_mul_pos hℏ).ne'
  have h2 : (2 : ℂ) * (Real.sqrt (ℏ / 2) : ℂ) = (Real.sqrt (2 * ℏ) : ℂ) := by
    exact_mod_cast two_mul_sqrt_half_eq_sqrt_two_mul ℏ
  have hdiff :
      (Real.sqrt (ℏ / 2) : ℂ) • (aDag + a) -
        Complex.I • ((Complex.I * (Real.sqrt (ℏ / 2) : ℂ)) • (aDag - a)) =
      ((2 : ℂ) * (Real.sqrt (ℏ / 2) : ℂ)) • aDag := by
    rw [smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, smul_add, smul_sub,
      two_mul, add_smul]
    abel
  rw [hdiff, h2, smul_smul, inv_mul_cancel₀ hsne, one_smul]

end LadderOperators

/-! ### 2. Weyl Ordering, Forced Orderings, and Bivariate Quantization -/

section WeylOrderingBase

variable {A : Type*}

/-- Standard operator assignment on `Fin (j + k)`: `q` on the first `j` slots and `p` on the
remaining `k` slots. -/
def stdOp (q p : A) (j k : ℕ) (r : Fin (j + k)) : A :=
  if (r : ℕ) < j then q else p

/-- Definitional unfolding lemma for `stdOp`. -/
theorem stdOp_def (q p : A) (j k : ℕ) (r : Fin (j + k)) :
    stdOp q p j k r = if (r : ℕ) < j then q else p := by
  rfl

end WeylOrderingBase

section WeylOrderingRing

variable {A : Type*} [Ring A]

/-- Product of `j` factors of `q` and `k` factors of `p` placed at positions `S` and `Sᶜ` in
`Fin (j + k)`. -/
def weylDistinctWord (q p : A) (j k : ℕ) (S : Finset (Fin (j + k))) : A :=
  ((List.finRange (j + k)).map fun r ↦ if r ∈ S then q else p).prod

/-- Definitional unfolding lemma for `weylDistinctWord`. -/
theorem weylDistinctWord_def (q p : A) (j k : ℕ) (S : Finset (Fin (j + k))) :
    weylDistinctWord q p j k S =
      ((List.finRange (j + k)).map fun r ↦ if r ∈ S then q else p).prod := by
  rfl

/-- A single forced ordering `(q^j p^k)_σ` indexed by `σ : Equiv.Perm (Fin (j + k))`. -/
def forcedWord (q p : A) (j k : ℕ) (σ : Equiv.Perm (Fin (j + k))) : A :=
  ((List.finRange (j + k)).map fun r ↦ stdOp q p j k (σ r)).prod

/-- Definitional unfolding lemma for `forcedWord`. -/
theorem forcedWord_def (q p : A) (j k : ℕ) (σ : Equiv.Perm (Fin (j + k))) :
    forcedWord q p j k σ = ((List.finRange (j + k)).map fun r ↦ stdOp q p j k (σ r)).prod := by
  rfl

/-- Sum over all `(j + k)!` forced orderings of `q^j p^k`. -/
def weylForcedSum (q p : A) (j k : ℕ) : A :=
  ∑ σ : Equiv.Perm (Fin (j + k)), forcedWord q p j k σ

/-- Definitional unfolding lemma for `weylForcedSum`. -/
theorem weylForcedSum_def (q p : A) (j k : ℕ) :
    weylForcedSum q p j k = ∑ σ : Equiv.Perm (Fin (j + k)), forcedWord q p j k σ := by
  rfl

end WeylOrderingRing

section WeylOrdering

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The Weyl ordering of `q^j p^k` defined as the average over all `N_{jk} = \binom{j+k}{j}`
distinct word orderings. -/
noncomputable def weylOrderDistinct (q p : A) (j k : ℕ) : A :=
  (((j + k).choose j : ℂ)⁻¹) •
    ∑ S ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard j, weylDistinctWord q p j k S

/-- Definitional unfolding lemma for `weylOrderDistinct`. -/
theorem weylOrderDistinct_def (q p : A) (j k : ℕ) :
    weylOrderDistinct q p j k =
      (((j + k).choose j : ℂ)⁻¹) •
        ∑ S ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard j,
          weylDistinctWord q p j k S := by
  rfl

/-- For `(j, k) = (1, 1)`, `weylOrderDistinct q p 1 1 = (q * p + p * q) / 2`. -/
theorem weylOrderDistinct_one_one (q p : A) :
    weylOrderDistinct q p 1 1 = (1 / 2 : ℂ) • (q * p + p * q) := by
  rw [weylOrderDistinct_def]
  have hc : ((1 + 1).choose 1 : ℂ) = 2 := by norm_num
  rw [hc, one_div]
  congr 1
  have hpc :
      (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
    decide
  rw [hpc, Finset.sum_pair (by decide)]
  simp [weylDistinctWord_def, List.finRange_succ]

/-- Linear Weyl quantization map sending a bivariate polynomial `P(q, p) : MvPolynomial (Fin 2) ℂ`
to `∑ e, P.coeff e • weylOrderDistinct q p (e 0) (e 1)`. -/
noncomputable def weylQuantize (q p : A) : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] A where
  toFun P := ∑ e ∈ P.support, P.coeff e • weylOrderDistinct q p (e 0) (e 1)
  map_add' P Q := by
    classical
    have hP : ∑ e ∈ P.support, P.coeff e • weylOrderDistinct q p (e 0) (e 1) =
        ∑ e ∈ P.support ∪ Q.support, P.coeff e • weylOrderDistinct q p (e 0) (e 1) := by
      refine Finset.sum_subset Finset.subset_union_left fun e _ heP ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp heP, zero_smul]
    have hQ : ∑ e ∈ Q.support, Q.coeff e • weylOrderDistinct q p (e 0) (e 1) =
        ∑ e ∈ P.support ∪ Q.support, Q.coeff e • weylOrderDistinct q p (e 0) (e 1) := by
      refine Finset.sum_subset Finset.subset_union_right fun e _ heQ ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp heQ, zero_smul]
    have hPQ : ∑ e ∈ (P + Q).support, (P + Q).coeff e • weylOrderDistinct q p (e 0) (e 1) =
        ∑ e ∈ P.support ∪ Q.support, (P + Q).coeff e • weylOrderDistinct q p (e 0) (e 1) := by
      refine Finset.sum_subset MvPolynomial.support_add fun e _ hePQ ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp hePQ, zero_smul]
    rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hce : (P + Q).coeff e = P.coeff e + Q.coeff e := by
      have hc := AddMonoidAlgebra.coeff_add P Q
      exact congrArg (· e) hc
    rw [hce, add_smul]
  map_smul' c P := by
    classical
    simp only [RingHom.id_apply]
    have hsub : (c • P).support ⊆ P.support := MvPolynomial.support_smul
    have hcP : ∑ e ∈ (c • P).support, (c • P).coeff e • weylOrderDistinct q p (e 0) (e 1) =
        ∑ e ∈ P.support, (c • P).coeff e • weylOrderDistinct q p (e 0) (e 1) := by
      refine Finset.sum_subset hsub fun e _ he ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]
    rw [hcP, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_smul]

/-- Evaluating `weylQuantize q p` on a polynomial `P`. -/
theorem weylQuantize_apply (q p : A) (P : MvPolynomial (Fin 2) ℂ) :
    weylQuantize q p P = ∑ e ∈ P.support, P.coeff e • weylOrderDistinct q p (e 0) (e 1) := by
  rfl

/-- Applying a `ℂ`-linear expectation functional `expval` to `weylQuantize q p P` yields the sum
of `(P.coeff e / N_{j,k}) * expval (∑ ω (q^j p^k)_ω)`. -/
theorem map_weylQuantize (q p : A) (expval : A →ₗ[ℂ] ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    expval (weylQuantize q p P) =
      ∑ e ∈ P.support,
        (P.coeff e / ((e 0 + e 1).choose (e 0) : ℂ)) *
          expval (∑ S ∈ (Finset.univ : Finset (Fin (e 0 + e 1))).powersetCard (e 0),
            weylDistinctWord q p (e 0) (e 1) S) := by
  rw [weylQuantize_apply, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, smul_eq_mul, weylOrderDistinct_def, map_smul, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Standard sign assignment `s_r^{(jk)}`: `+1` for the first `j` indices and `-1` for the
remaining `k` indices. -/
def stdSign (j k : ℕ) (r : Fin (j + k)) : ℂ :=
  if (r : ℕ) < j then 1 else -1

/-- Definitional unfolding lemma for `stdSign`. -/
theorem stdSign_def (j k : ℕ) (r : Fin (j + k)) :
    stdSign j k r = if (r : ℕ) < j then 1 else -1 := by
  rfl

/-- Integer-valued sign assignment `s_r^{(jk)} ∈ {1, -1}` on `Fin (j + k)`. -/
def stdSignInt (j k : ℕ) (r : Fin (j + k)) : ℤ :=
  if (r : ℕ) < j then 1 else -1

/-- Definitional unfolding lemma for `stdSignInt`. -/
theorem stdSignInt_def (j k : ℕ) (r : Fin (j + k)) :
    stdSignInt j k r = if (r : ℕ) < j then 1 else -1 := by
  rfl

/-- The Weyl ordering `\hat{S}_{jk}` expressed via forced orderings. -/
noncomputable def weylOrderForced (q p : A) (j k : ℕ) : A :=
  (((j + k).factorial : ℂ)⁻¹) • weylForcedSum q p j k

/-- Definitional unfolding lemma for `weylOrderForced`. -/
theorem weylOrderForced_def (q p : A) (j k : ℕ) :
    weylOrderForced q p j k = (((j + k).factorial : ℂ)⁻¹) • weylForcedSum q p j k := by
  rfl

/-- Product of `a† + s_{σ(r)} a` for a forced ordering `σ`. -/
def ladderSignProduct (a aDag : A) (j k : ℕ) (σ : Equiv.Perm (Fin (j + k))) : A :=
  ((List.finRange (j + k)).map fun r ↦ aDag + stdSign j k (σ r) • a).prod

/-- Definitional unfolding lemma for `ladderSignProduct`. -/
theorem ladderSignProduct_def (a aDag : A) (j k : ℕ) (σ : Equiv.Perm (Fin (j + k))) :
    ladderSignProduct a aDag j k σ =
      ((List.finRange (j + k)).map fun r ↦ aDag + stdSign j k (σ r) • a).prod := by
  rfl

/-- Product `∏_{r=0}^{n-1} (a† + t_r a)` for arbitrary weights `t : Fin n → R`. -/
def generalSignProduct {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    (a aDag : B) {n : ℕ} (t : Fin n → R) : B :=
  ((List.finRange n).map fun r ↦ aDag + t r • a).prod

/-- Definitional unfolding lemma for `generalSignProduct`. -/
theorem generalSignProduct_def {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    (a aDag : B) {n : ℕ} (t : Fin n → R) :
    generalSignProduct a aDag t = ((List.finRange n).map fun r ↦ aDag + t r • a).prod := by
  rfl

end WeylOrdering

/-! ### 3. Combinatorial Functions for Normal Ordering -/

section CombinatoricsDefs

/-- The coefficient polynomial `\eta_{n,u,v}(t_0,\dots,t_{n-1}) \in \mathbb{Z}[t_0,\dots,t_{n-1}]`
arising from normal-ordering `\prod_{r=0}^{n-1} (\hat{a}^\dagger + t_r \hat{a})`. -/
noncomputable def etaPoly : (n : ℕ) → ℕ → ℕ → MvPolynomial (Fin n) ℤ
  | 0, u, v => if u = 0 ∧ v = 0 then 1 else 0
  | n + 1, u, v =>
      MvPolynomial.rename Fin.castSucc (etaPoly n u v) +
        (if 1 ≤ u then
          ((v + 1 : ℕ) : MvPolynomial (Fin (n + 1)) ℤ) *
            MvPolynomial.rename Fin.castSucc (etaPoly n (u - 1) (v + 1))
        else 0) +
        (if 1 ≤ v then
          MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc (etaPoly n u (v - 1))
        else 0)

/-- Base value of `etaPoly` at `n = 0`. -/
@[simp]
theorem etaPoly_zero (u v : ℕ) :
    etaPoly 0 u v = if u = 0 ∧ v = 0 then 1 else 0 := by
  rfl

/-- Recurrence equation for `etaPoly` at `n + 1`. -/
theorem etaPoly_succ (n u v : ℕ) :
    etaPoly (n + 1) u v =
      MvPolynomial.rename Fin.castSucc (etaPoly n u v) +
        (if 1 ≤ u then
          ((v + 1 : ℕ) : MvPolynomial (Fin (n + 1)) ℤ) *
            MvPolynomial.rename Fin.castSucc (etaPoly n (u - 1) (v + 1))
        else 0) +
        (if 1 ≤ v then
          MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc (etaPoly n u (v - 1))
        else 0) := by
  rfl

/-- Permutation multiplicity `\lambda_{jkuv} = (j + k - u - v)! (u + v)!`. -/
def lambdaCoeff (j k u v : ℕ) : ℕ :=
  (j + k - u - v).factorial * (u + v).factorial

/-- Definitional unfolding lemma for `lambdaCoeff`. -/
theorem lambdaCoeff_def (j k u v : ℕ) :
    lambdaCoeff j k u v = (j + k - u - v).factorial * (u + v).factorial := by
  rfl

/-- Sum of coefficients `\xi_{jkuv} = \binom{j+k}{v} \, a(j+k-v-u, u)` (concatenated Bessel-scaled
Pascal triangles, OEIS A344911), built from `Nat.besselNumber`. -/
def xiCoeff (j k u v : ℕ) : ℕ :=
  (j + k).choose v * PaperLib.Nat.besselNumber (j + k - v - u) u

/-- Definitional unfolding lemma for `xiCoeff`. -/
theorem xiCoeff_def (j k u v : ℕ) :
    xiCoeff j k u v = (j + k).choose v * PaperLib.Nat.besselNumber (j + k - v - u) u := by
  rfl

/-- Division-free factorial identity for `xiCoeff`: whenever `2 * u + v ≤ j + k`,
`2^u * u! * v! * (j + k - 2u - v)! * \xi_{jkuv} = (j + k)!`. -/
theorem xiCoeff_factorial {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    2 ^ u * u.factorial * v.factorial * (j + k - 2 * u - v).factorial * xiCoeff j k u v =
      (j + k).factorial := by
  have hle : u ≤ j + k - v - u := by omega
  have hbes := PaperLib.Nat.two_pow_mul_factorial_mul_factorial_mul_besselNumber hle
  have hsub : j + k - v - u - u = j + k - 2 * u - v := by omega
  have hadd : j + k - v - u + u = j + k - v := by omega
  rw [hsub, hadd] at hbes
  have hvle : v ≤ j + k := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial hvle
  calc
    2 ^ u * u.factorial * v.factorial * (j + k - 2 * u - v).factorial * xiCoeff j k u v
        = (j + k).choose v * v.factorial *
            (2 ^ u * u.factorial * (j + k - 2 * u - v).factorial *
              PaperLib.Nat.besselNumber (j + k - v - u) u) := by
          rw [xiCoeff_def]; ring
    _ = (j + k).choose v * v.factorial * (j + k - v).factorial := by rw [hbes]
    _ = (j + k).factorial := hch

/-- Quotient formula `\xi_{jkuv} = (j + k)! / (2^u u! v! (j + k - 2u - v)!)`. -/
theorem xiCoeff_eq_div {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    xiCoeff j k u v =
      (j + k).factorial / (2 ^ u * u.factorial * v.factorial * (j + k - 2 * u - v).factorial) :=
  Nat.eq_div_of_mul_eq_right (by positivity) (xiCoeff_factorial huv)

/-- Step indicator `g(a, b) = 1` if `b ≤ a` and `0` otherwise (`preprint_1.tex:324`). -/
def stepIndicator (a b : ℕ) : ℤ :=
  if b ≤ a then 1 else 0

/-- Definitional unfolding lemma for `stepIndicator`. -/
theorem stepIndicator_def (a b : ℕ) :
    stepIndicator a b = if b ≤ a then 1 else 0 := by
  rfl

/-- Truncated binomial coefficient `\gamma(a, b) = g(a, b) C(a, b)` (`preprint_1.tex:452`). -/
def truncChoose (a b : ℕ) : ℤ :=
  stepIndicator a b * (a.choose b : ℤ)

/-- Definitional unfolding lemma for `truncChoose`. -/
theorem truncChoose_def (a b : ℕ) :
    truncChoose a b = stepIndicator a b * (a.choose b : ℤ) := by
  rfl

@[simp]
theorem truncChoose_eq_choose (a b : ℕ) : truncChoose a b = (a.choose b : ℤ) := by
  rw [truncChoose_def, stepIndicator_def]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero]

/-- Elementary symmetric sign sum `\zeta_{jkuv} = e_{u+v}(s_1, \dots, s_{j+k})` (`Eq. (178)`). -/
def zetaSum (j k u v : ℕ) : ℤ :=
  (Finset.univ.val.map (stdSignInt j k)).esymm (u + v)

/-- Definitional unfolding lemma for `zetaSum`. -/
theorem zetaSum_def (j k u v : ℕ) :
    zetaSum j k u v = (Finset.univ.val.map (stdSignInt j k)).esymm (u + v) := by
  rfl

/-- Subset-sum form of `\zeta_{jkuv}` matching Eq. (178): sum over all `(u+v)`-element subsets of
`Fin (j + k)`. -/
theorem zetaSum_eq_sum_powersetCard (j k u v : ℕ) :
    zetaSum j k u v =
      ∑ t ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard (u + v),
        ∏ r ∈ t, stdSignInt j k r := by
  rw [zetaSum_def, Finset.esymm_map_val]

/-- Base value `\zeta_{jk00} = 1` (`Eq. (180)`). -/
@[simp]
theorem zetaSum_zero_zero (j k : ℕ) : zetaSum j k 0 0 = 1 := by
  simp [zetaSum_def]

/-- Normal-ordered Weyl coefficient `h_{jkuv}` in natural units (`ℏ = 1`, Eq. (199)). -/
noncomputable def hCoeffUnit (j k u v : ℕ) : ℂ :=
  (Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
    ((u.factorial : ℂ) / (2 : ℂ) ^ u) *
    (((j + k - (u + v)).choose u : ℕ) : ℂ) *
    (((u + v).choose u : ℕ) : ℂ) *
    (((((1 + Polynomial.X : Polynomial ℤ) ^ j *
      (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff (u + v) : ℤ) : ℂ))

/-- Definitional unfolding lemma for `hCoeffUnit`. -/
theorem hCoeffUnit_def (j k u v : ℕ) :
    hCoeffUnit j k u v =
      (Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
        ((u.factorial : ℂ) / (2 : ℂ) ^ u) *
        (((j + k - (u + v)).choose u : ℕ) : ℂ) *
        (((u + v).choose u : ℕ) : ℂ) *
        (((((1 + Polynomial.X : Polynomial ℤ) ^ j *
          (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff (u + v) : ℤ) : ℂ)) := by
  rfl

/-- General-`ℏ` normal-ordered Weyl coefficient `h_{jkuv}(\hbar) = \hbar^{(j+k)/2} h_{jkuv}(1)`. -/
noncomputable def hCoeff (ℏ : ℝ) (j k u v : ℕ) : ℂ :=
  (Real.sqrt ℏ : ℂ) ^ (j + k) * hCoeffUnit j k u v

/-- Definitional unfolding lemma for `hCoeff`. -/
theorem hCoeff_def (ℏ : ℝ) (j k u v : ℕ) :
    hCoeff ℏ j k u v = (Real.sqrt ℏ : ℂ) ^ (j + k) * hCoeffUnit j k u v := by
  rfl

@[simp]
theorem hCoeff_one (j k u v : ℕ) : hCoeff 1 j k u v = hCoeffUnit j k u v := by
  simp [hCoeff_def]

end CombinatoricsDefs

end Papers.arxiv_2602_21538

end
