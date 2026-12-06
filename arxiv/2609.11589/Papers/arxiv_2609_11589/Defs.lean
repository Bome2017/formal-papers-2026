module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxin Liu, Jianxi Mao, "Preservation of
   log-concavity under Hadamard products", arXiv:2609.11589, https://arxiv.org/abs/2609.11589.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for Hadamard-Product Log-Concavity Preservation

This module defines the paper-level abbreviations and matrices shared across the formalization of
Liu and Mao's paper *Preservation of log-concavity under Hadamard products* (`arXiv:2609.11589`):
the LC-NIZ predicate `IsLCNIZFin` on finite sequences (wrapping `HasNoInternalZerosFin` and
`IsLogConcaveFin`), the reverse-regularity sign pattern `rr2Sign`, the binomial kernel matrix
`HMatrix`, and finite Toeplitz matrices `toeplitzMat`.

## Main declarations

* `Papers.«arxiv-2609.11589».IsLCNIZFin`: nonnegative, internal-zero-free, log-concave sequence.
* `Papers.«arxiv-2609.11589».rr2Sign`: sign pattern `1, -1, 1, -1, ...` for $\mathrm{RR}_2$.
* `Papers.«arxiv-2609.11589».HMatrix`: binomial kernel $H^{d_1, d_2}$.
* `Papers.«arxiv-2609.11589».toeplitzMat`: finite Toeplitz matrix $[w_{i - j}]_{i, j}$.

## Source correspondence

* `PLC_Hadamard.tex`:
  - Definition 1.1 -> `IsLCNIZFin`, `hasLogConcaveCoeffsAt_iff_isLCNIZFin`
  - Eq. (2.3) -> `HMatrix`, `HMatrix_transpose`, `HMatrix_pos`
  - Lemma 2.2 -> `toeplitzMat`
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2609_11589

/-! ### 1. LC-NIZ finite sequences and polynomial bridge -/

/-- A finite sequence $w : \mathrm{Fin}\, n \to R$ is **LC-NIZ** (log-concave with no internal
zeros) if all entries are nonnegative, its positive support has no internal zeros, and it satisfies
$w_k w_{k+2} \le w_{k+1}^2$. -/
@[expose, nolint defsWithUnderscore]
def IsLCNIZFin {R : Type*} [Monoid R] [Zero R] [Preorder R] {n : ℕ}
    (w : Fin n → R) : Prop :=
  (∀ i, 0 ≤ w i) ∧ HasNoInternalZerosFin w ∧ IsLogConcaveFin w

theorem isLCNIZFin_def {R : Type*} [Monoid R] [Zero R] [Preorder R] {n : ℕ} (w : Fin n → R) :
    IsLCNIZFin w = ((∀ i, 0 ≤ w i) ∧ HasNoInternalZerosFin w ∧ IsLogConcaveFin w) := rfl

@[simp, grind =]
theorem isLCNIZFin_iff {R : Type*} [Monoid R] [Zero R] [Preorder R] {n : ℕ} {w : Fin n → R} :
    IsLCNIZFin w ↔ (∀ i, 0 ≤ w i) ∧ HasNoInternalZerosFin w ∧ IsLogConcaveFin w := Iff.rfl

theorem isLCNIZFin_comp_rev_iff {R : Type*} [CommMonoid R] [Zero R] [Preorder R] {n : ℕ}
    {w : Fin n → R} : IsLCNIZFin (w ∘ Fin.rev) ↔ IsLCNIZFin w := by
  refine ⟨fun ⟨h0, hnoz, hlc⟩ ↦ ⟨fun i ↦ ?_, ?_, ?_⟩, fun ⟨h0, hnoz, hlc⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa using h0 i.rev
  · exact hasNoInternalZerosFin_comp_rev_iff.mp hnoz
  · exact isLogConcaveFin_comp_rev_iff.mp hlc
  · exact fun i ↦ h0 i.rev
  · exact hasNoInternalZerosFin_comp_rev_iff.mpr hnoz
  · exact isLogConcaveFin_comp_rev_iff.mpr hlc

theorem hasLogConcaveCoeffsAt_iff_isLCNIZFin {R : Type*} [CommSemiring R] [Preorder R]
    {d : ℕ} {p : R[X]} :
    p.HasLogConcaveCoeffsAt d ↔ p.degree ≤ d ∧ IsLCNIZFin (fun i : Fin (d + 1) ↦ p.coeff i) := by
  simp only [Polynomial.hasLogConcaveCoeffsAt_iff, isLCNIZFin_iff]

/-! ### 2. Sign pattern for reverse regularity of order two -/

/-- Sign pattern $\varepsilon(k) = (-1)^{k - 1}$ for $\mathrm{RR}_2$ (`rr2Sign 1 = 1`,
`rr2Sign 2 = -1`). -/
@[expose, nolint defsWithUnderscore] def rr2Sign (k : ℕ) : ℤˣ :=
  if k % 2 = 0 then -1 else 1

theorem rr2Sign_def (k : ℕ) : rr2Sign k = if k % 2 = 0 then -1 else 1 := rfl

@[simp] theorem rr2Sign_one : rr2Sign 1 = 1 := rfl
@[simp] theorem rr2Sign_two : rr2Sign 2 = -1 := rfl

/-! ### 3. Binomial kernel matrix and Toeplitz matrix -/

/-- The $(d_2 + 1) \times (d_1 + 1)$ binomial kernel matrix $H^{d_1, d_2}$ with entries
$H^{d_1, d_2}_{i, j} = \binom{d_1 + i - j}{i} \binom{d_2 + j - i}{j}$. -/
@[expose, nolint defsWithUnderscore]
def HMatrix (d₁ d₂ : ℕ) : Matrix (Fin (d₂ + 1)) (Fin (d₁ + 1)) ℝ :=
  Matrix.of fun i j ↦
    ((d₁ + i.1 - j.1).choose i.1 : ℝ) * ((d₂ + j.1 - i.1).choose j.1 : ℝ)

theorem HMatrix_def (d₁ d₂ : ℕ) :
    HMatrix d₁ d₂ = Matrix.of fun i j ↦
      ((d₁ + i.1 - j.1).choose i.1 : ℝ) * ((d₂ + j.1 - i.1).choose j.1 : ℝ) := rfl

@[simp, grind =]
theorem HMatrix_apply (d₁ d₂ : ℕ) (i : Fin (d₂ + 1)) (j : Fin (d₁ + 1)) :
    HMatrix d₁ d₂ i j =
      ((d₁ + i.1 - j.1).choose i.1 : ℝ) * ((d₂ + j.1 - i.1).choose j.1 : ℝ) := rfl

theorem HMatrix_transpose (d₁ d₂ : ℕ) : (HMatrix d₁ d₂)ᵀ = HMatrix d₂ d₁ := by
  ext j i
  simp only [Matrix.transpose_apply, HMatrix_apply, mul_comm]

theorem HMatrix_pos (d₁ d₂ : ℕ) (i : Fin (d₂ + 1)) (j : Fin (d₁ + 1)) :
    0 < HMatrix d₁ d₂ i j := by
  have h1 : i.1 ≤ d₁ + i.1 - j.1 := by have := j.isLt; omega
  have h2 : j.1 ≤ d₂ + j.1 - i.1 := by have := i.isLt; omega
  rw [HMatrix_apply]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos h1)) (Nat.cast_pos.mpr (Nat.choose_pos h2))

/-- The $m \times n$ Toeplitz matrix $[w_{i - j}]_{i, j}$ associated to the zero-extended
sequence $w : \mathrm{Fin}\, d \to R$. -/
@[expose, nolint defsWithUnderscore]
def toeplitzMat {R : Type*} [Zero R] (m n : ℕ) {d : ℕ} (w : Fin d → R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ zeroExtendFin w ((i.1 : ℤ) - (j.1 : ℤ))

theorem toeplitzMat_def {R : Type*} [Zero R] (m n : ℕ) {d : ℕ} (w : Fin d → R) :
    toeplitzMat m n w = Matrix.of fun i j ↦ zeroExtendFin w ((i.1 : ℤ) - (j.1 : ℤ)) := rfl

@[simp, grind =]
theorem toeplitzMat_apply {R : Type*} [Zero R] (m n : ℕ) {d : ℕ} (w : Fin d → R)
    (i : Fin m) (j : Fin n) :
    toeplitzMat m n w i j = zeroExtendFin w ((i.1 : ℤ) - (j.1 : ℤ)) := rfl

end Papers.arxiv_2609_11589
