module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_22084.SmoothEigenpairBranch

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Asymptotic Expansions and Non-Asymptotic Eigenvector Bounds in the Isospectral Tangent Space

This module formalizes the non-asymptotic eigenvector residual bounds, asymptotic eigenpair
expansions, and trace conservation identities from Sections 3.1 and 3.2 of Francesco Hrobat and
Yuji Nakatsukasa, *Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices*
(`arXiv:2602.22084`), building on `Papers.arxiv-2602.22084.SmoothEigenpairBranch`:

1. **Non-asymptotic eigenvector residual bounds**: exact residual identities for the zeroth-,
   first-, and second-order approximations `r_i^{(0)}(t), r_i^{(1)}(t), r_i^{(2)}(t)` and
   non-asymptotic norm bounds (both refined bounds using `‖B(:, i)‖` and `‖Δ(t)‖`, and
   spectral-gap ratio bounds in terms of `ρ_i = ‖E‖ / eigGap d i`), plus left-eigenvector bounds.
2. **Asymptotic expansions and trace conservation**: explicit non-asymptotic `O((|t| * ‖E‖)^3)`
   eigenvector remainder bounds and `Asymptotics.IsBigO` expansions at `𝓝 0` for both right and
   left eigenvectors, the `O((|t| * ‖E‖)^4)` eigenvalue expansion, and trace conservation of the
   second- and third-order eigenvalue coefficients.

## Main declarations

- `eigResidual0`, `eigResidual1`, `eigResidual2`, `leftEigResidual0`, `leftEigResidual1`,
  `leftEigResidual2`, `EigenvectorResidualBounds`: zeroth-, first-, and second-order right and
  left eigenvector residuals and residual bound predicate.
- `eigenvalue_sub_eq_mul_mulVec_eigResidual0`, `diagonal_sub_mulVec_eigResidual0`,
  `diagonal_sub_mulVec_eigResidual1`, `diagonal_sub_mulVec_eigResidual2`: exact residual equations.
- `norm_eigResidual0_le_sharp`, `norm_eigResidual1_le_sharp`, `norm_eigResidual0_le`,
  `norm_eigResidual1_le`, `norm_eigResidual2_le`, `thm_boundeigenvec`,
  `eigBranchRightVec_residual_bounds`, `leftEigenvector_residual_bounds`: non-asymptotic
  eigenvector residual bounds.
- `norm_eigResidual2_eigBranchRightVec_le`, `isBigO_eigResidual2_eigBranchRightVec`,
  `norm_leftEigResidual2_eigBranchLeftVec_le`, `isBigO_leftEigResidual2_eigBranchLeftVec`,
  `norm_eigBranchVal_quartic_remainder_le`, `isBigO_eigBranchVal_quartic_remainder`,
  `sum_inner_rowVec_canonicalCommutatorPartner_colVec`,
  `sum_inner_rowVec_canonicalCommutatorPartner_mulVec`: asymptotic expansions and trace
  conservation.

## Source correspondence

- Subsection `\label{sub:preli}` (`main.tex`, lines 340–406):
  - `\label{lem:asympvec}`: `norm_eigResidual2_eigBranchRightVec_le`,
    `isBigO_eigResidual2_eigBranchRightVec`, `norm_leftEigResidual2_eigBranchLeftVec_le`,
    `isBigO_leftEigResidual2_eigBranchLeftVec`.
  - Eigenvalue expansion and trace conservation (lines 376–393):
    `norm_eigBranchVal_quartic_remainder_le`, `isBigO_eigBranchVal_quartic_remainder`,
    `sum_inner_rowVec_canonicalCommutatorPartner_colVec`,
    `sum_inner_rowVec_canonicalCommutatorPartner_mulVec`.
- Subsection `\label{sec:eigen}` / non-asymptotic eigenvector bounds (lines 408–469):
  - `\label{eq:x_ir_i}`: `eigResidual0`, `eigResidual1`, `eigResidual2`, `leftEigResidual0`,
    `leftEigResidual1`, `leftEigResidual2`.
  - `\label{eq:eigeneq}`: `diagonal_sub_mulVec_eigResidual0`, `diagonal_sub_mulVec_eigResidual1`,
    `diagonal_sub_mulVec_eigResidual2`.
  - `\label{thm:boundeigenvec}` and `\label{eq:boundeigvec1}`–`\label{eq:boundeigvec3}`:
    `norm_eigResidual0_le`, `norm_eigResidual1_le`, `norm_eigResidual2_le`, `thm_boundeigenvec`,
    `eigBranchRightVec_residual_bounds`, `leftEigenvector_residual_bounds`.

## Formalization Notes

- In the second display inequality of `thm:boundeigenvec` (line 435 of `main.tex`), the denominator
  writes `1 - (\Delta(t) + t \|E\|) / \eta_i` without absolute value bars around `\Delta(t)`,
  whereas the proof equation `eq:boundeigvec2` (line 460) writes
  `1 - (|\Delta(t)| + t \|E\|) / \eta_i` (and prints `=` in place of `\le`). Over `ℂ`,
  `\Delta(t)` need not be real, and when `\Delta(t) < 0` over `ℝ`, `|\Delta(t)|` is required in
  the denominator; we formalize the corrected `‖Δ(t)‖` denominator matching `eq:boundeigvec2`.
-/

public section

namespace Papers.arxiv_2602_22084

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology ComplexOrder NNReal

/-! ### Non-Asymptotic Eigenvector Residual Identities and Bounds -/

section NonAsymptoticBounds

/-- Zeroth-order right eigenvector residual `r_i^{(0)}(t) = x(t) - e_i`. -/
@[expose]
def eigResidual0 {n 𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [DecidableEq n]
    (i : n) (x : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  x - WithLp.toLp 2 (Pi.single i (1 : 𝕜) : n → 𝕜)

/-- Definitional unfolding of `eigResidual0`. -/
theorem eigResidual0_def {n 𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [DecidableEq n]
    (i : n) (x : EuclideanSpace 𝕜 n) :
    eigResidual0 i x = x - WithLp.toLp 2 (Pi.single i (1 : 𝕜) : n → 𝕜) := rfl

/-- Entrywise evaluation of `eigResidual0`. -/
@[simp, grind =]
theorem eigResidual0_apply {n 𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [DecidableEq n]
    (i : n) (x : EuclideanSpace 𝕜 n) (j : n) :
    eigResidual0 i x j = x j - (Pi.single i (1 : 𝕜) : n → 𝕜) j := rfl

/-- First-order right eigenvector residual `r_i^{(1)}(t) = x(t) - e_i + t • B(:, i)`. -/
@[expose]
def eigResidual1 {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (x : EuclideanSpace 𝕜 n) :
    EuclideanSpace 𝕜 n :=
  x - WithLp.toLp 2 (Pi.single i 1) + (t : 𝕜) • colVec (canonicalCommutatorPartner d E) i

/-- Definitional unfolding of `eigResidual1`. -/
theorem eigResidual1_def {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (x : EuclideanSpace 𝕜 n) :
    eigResidual1 d E i t x =
      x - WithLp.toLp 2 (Pi.single i 1) + (t : 𝕜) • colVec (canonicalCommutatorPartner d E) i := rfl

/-- Entrywise evaluation of `eigResidual1`. -/
@[simp, grind =]
theorem eigResidual1_apply {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (x : EuclideanSpace 𝕜 n) (j : n) :
    eigResidual1 d E i t x j =
      x j - (Pi.single i (1 : 𝕜) : n → 𝕜) j +
        (t : 𝕜) * (if j = i then 0 else E j i / (d j - d i)) := rfl

/-- Second-order right eigenvector residual
`r_i^{(2)}(t) = x(t) - e_i + t • B(:, i) - t^2 • (D - d i • 1).pinv *ᵥ (E *ᵥ B(:, i))`. -/
@[expose]
noncomputable def eigResidual2 {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (x : EuclideanSpace 𝕜 n) :
    EuclideanSpace 𝕜 n :=
  eigResidual1 d E i t x -
    ((t : 𝕜) ^ 2) • WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ
      (E *ᵥ (colVec (canonicalCommutatorPartner d E) i).ofLp))

/-- Definitional unfolding of `eigResidual2`. -/
theorem eigResidual2_def {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (x : EuclideanSpace 𝕜 n) :
    eigResidual2 d E i t x =
      eigResidual1 d E i t x -
        ((t : 𝕜) ^ 2) • WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ
          (E *ᵥ (colVec (canonicalCommutatorPartner d E) i).ofLp)) := rfl

/-- Entrywise evaluation of `eigResidual2`. -/
@[simp, grind =]
theorem eigResidual2_apply {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (x : EuclideanSpace 𝕜 n) (j : n) :
    eigResidual2 d E i t x j =
      eigResidual1 d E i t x j -
        (t : 𝕜) ^ 2 * ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ
          (E *ᵥ (colVec (canonicalCommutatorPartner d E) i).ofLp)) j := rfl

/-- Zeroth-order left eigenvector residual `ℓ_i^{(0)}(t) = y(t) - e_i`. -/
@[expose]
def leftEigResidual0 {n 𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [DecidableEq n]
    (i : n) (y : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  eigResidual0 i y

/-- Definitional unfolding of `leftEigResidual0`. -/
theorem leftEigResidual0_def {n 𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [DecidableEq n]
    (i : n) (y : EuclideanSpace 𝕜 n) :
    leftEigResidual0 i y = y - WithLp.toLp 2 (Pi.single i (1 : 𝕜) : n → 𝕜) := rfl

/-- Entrywise evaluation of `leftEigResidual0`. -/
@[simp, grind =]
theorem leftEigResidual0_apply {n 𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [DecidableEq n]
    (i : n) (y : EuclideanSpace 𝕜 n) (j : n) :
    leftEigResidual0 i y j = y j - (Pi.single i (1 : 𝕜) : n → 𝕜) j := rfl

/-- First-order left eigenvector residual `ℓ_i^{(1)}(t) = y(t) - e_i - t • rowVec B i`. -/
@[expose]
def leftEigResidual1 {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (y : EuclideanSpace 𝕜 n) :
    EuclideanSpace 𝕜 n :=
  y - WithLp.toLp 2 (Pi.single i 1) - (t : 𝕜) • rowVec (canonicalCommutatorPartner d E) i

/-- Definitional unfolding of `leftEigResidual1`. -/
theorem leftEigResidual1_def {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (y : EuclideanSpace 𝕜 n) :
    leftEigResidual1 d E i t y =
      y - WithLp.toLp 2 (Pi.single i 1) - (t : 𝕜) • rowVec (canonicalCommutatorPartner d E) i := rfl

/-- Entrywise evaluation of `leftEigResidual1`. -/
@[simp, grind =]
theorem leftEigResidual1_apply {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (y : EuclideanSpace 𝕜 n) (j : n) :
    leftEigResidual1 d E i t y j =
      y j - (Pi.single i (1 : 𝕜) : n → 𝕜) j -
        (t : 𝕜) * star (if i = j then 0 else E i j / (d i - d j)) := rfl

/-- Second-order left eigenvector residual
`ℓ_i^{(2)}(t) = y(t) - e_i - t • rowVec B i + t^2 • (D - d i • 1).pinvᴴ *ᵥ (Eᴴ *ᵥ rowVec B i)`. -/
@[expose]
noncomputable def leftEigResidual2 {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (y : EuclideanSpace 𝕜 n) :
    EuclideanSpace 𝕜 n :=
  leftEigResidual1 d E i t y +
    ((t : 𝕜) ^ 2) • WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinvᴴ *ᵥ
      (Eᴴ *ᵥ (rowVec (canonicalCommutatorPartner d E) i).ofLp))

/-- Definitional unfolding of `leftEigResidual2`. -/
theorem leftEigResidual2_def {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (y : EuclideanSpace 𝕜 n) :
    leftEigResidual2 d E i t y =
      leftEigResidual1 d E i t y +
        ((t : 𝕜) ^ 2) • WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinvᴴ *ᵥ
          (Eᴴ *ᵥ (rowVec (canonicalCommutatorPartner d E) i).ofLp)) := rfl

/-- Entrywise evaluation of `leftEigResidual2`. -/
@[simp, grind =]
theorem leftEigResidual2_apply {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (y : EuclideanSpace 𝕜 n) (j : n) :
    leftEigResidual2 d E i t y j =
      leftEigResidual1 d E i t y j +
        (t : 𝕜) ^ 2 * ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinvᴴ *ᵥ
          (Eᴴ *ᵥ (rowVec (canonicalCommutatorPartner d E) i).ofLp)) j := rfl

/-- Non-asymptotic eigenvector residual bound predicate at orders 0, 1, and 2. -/
abbrev EigenvectorResidualBounds (r0 r1 r2 bNorm eta normE absT delta : ℝ) : Prop :=
  let rho := normE / eta
  (r0 ≤ (absT * bNorm) / (1 - (delta + absT * normE) / eta) ∧
    (absT * bNorm) / (1 - (delta + absT * normE) / eta) ≤ (absT * rho) / (1 - 2 * absT * rho)) ∧
  (r1 ≤ (absT * (delta + absT * normE) * bNorm) / (eta * (1 - (delta + absT * normE) / eta)) ∧
    (absT * (delta + absT * normE) * bNorm) / (eta * (1 - (delta + absT * normE) / eta)) ≤
      (2 * (absT * rho) ^ 2) / (1 - 2 * absT * rho)) ∧
  (r2 ≤ (delta * (absT * bNorm / eta) +
      (absT ^ 2 * (delta * normE + absT * normE ^ 2) * bNorm) / eta ^ 2) *
      (1 / (1 - 2 * absT * normE / eta)) ∧
    (delta * (absT * bNorm / eta) +
      (absT ^ 2 * (delta * normE + absT * normE ^ 2) * bNorm) / eta ^ 2) *
      (1 / (1 - 2 * absT * normE / eta)) ≤
      (absT * (delta / eta) * rho + 2 * (absT * rho) ^ 3) * (1 / (1 - 2 * absT * rho)))

private lemma colVec_canonicalCommutatorPartner_conj {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    colVec (canonicalCommutatorPartner (star ∘ d) Eᴴ) i =
      - rowVec (canonicalCommutatorPartner d E) i := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp only [colVec_apply, canonicalCommutatorPartner_apply, hj, Ne.symm hj, ↓reduceIte,
      Matrix.conjTranspose_apply, Function.comp_apply, PiLp.neg_apply, rowVec_apply]
    rw [star_div₀, star_sub, ← neg_sub (star (d i)) (star (d j)), div_neg]

private lemma leftEigResidual1_eq_eigResidual1 {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (y : EuclideanSpace 𝕜 n) :
    leftEigResidual1 d E i t y = eigResidual1 (star ∘ d) Eᴴ i t y := by
  rw [leftEigResidual1_def, eigResidual1_def, colVec_canonicalCommutatorPartner_conj, smul_neg,
    sub_eq_add_neg]

private lemma leftEigResidual2_eq_eigResidual2 {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) (y : EuclideanSpace 𝕜 n) :
    leftEigResidual2 d E i t y = eigResidual2 (star ∘ d) Eᴴ i t y := by
  rw [leftEigResidual2_def, eigResidual2_def, ← leftEigResidual1_eq_eigResidual1,
    colVec_canonicalCommutatorPartner_conj]
  have hdiag : Matrix.diagonal (star ∘ d) - (star ∘ d) i • (1 : Matrix n n 𝕜) =
      (Matrix.diagonal d - d i • (1 : Matrix n n 𝕜))ᴴ := by
    ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Matrix.diagonal_apply_ne d (Ne.symm hab), Matrix.one_apply_ne (Ne.symm hab)]
  rw [hdiag, Matrix.pinv_conjTranspose]; ext j; simp [Matrix.mulVec_neg]

private lemma eigResidual0_apply_self {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    {i : n} {x : EuclideanSpace 𝕜 n} (hx : x i = 1) : eigResidual0 i x i = 0 := by
  simp [eigResidual0, hx]

private lemma eigResidual1_apply_self {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) {i : n} (t : ℝ) {x : EuclideanSpace 𝕜 n} (hx : x i = 1) :
    eigResidual1 d E i t x i = 0 := by
  simp [eigResidual1, hx]

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma eigResidual2_apply_self (d : n → 𝕜) (E : Matrix n n 𝕜) {i : n} (t : ℝ)
    {x : EuclideanSpace 𝕜 n} (hx : x i = 1) : eigResidual2 d E i t x i = 0 := by
  have hdiag : Matrix.diagonal d - d i • (1 : Matrix n n 𝕜) =
      Matrix.diagonal (fun j ↦ d j - d i) := by ext a b; by_cases hab : a = b <;> simp [hab]
  simp only [eigResidual2, eigResidual1, hdiag, pinv_diagonal, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, Pi.single_eq_same, hx, sub_self, zero_add, smul_eq_mul, colVec_apply,
    canonicalCommutatorPartner_diag, mul_zero, Matrix.mulVec_diagonal, inv_zero, zero_mul]

private lemma pinv_diagonal_sub_mulVec_diagonal_sub {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {i : n} {v : EuclideanSpace 𝕜 n} (hv : v i = 0) :
    WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ
        ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ v.ofLp)) = v := by
  have hdiag : Matrix.diagonal d - d i • (1 : Matrix n n 𝕜) =
      Matrix.diagonal (fun j ↦ d j - d i) := by ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hdiag, pinv_diagonal]; ext j; simp only [Matrix.mulVec_diagonal]
  by_cases hj : j = i
  · subst hj; simp [hv]
  · rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (hd hj)), one_mul]

/-- Exact eigenvalue shift formula `lam - d i = t * (E *ᵥ r_i^{(0)}(t)) i` for a normalized
eigenvector `x` of `D + t • E` when `E i i = 0`. -/
theorem eigenvalue_sub_eq_mul_mulVec_eigResidual0 {d : n → 𝕜} {E : Matrix n n 𝕜}
    (hE : ∀ j : n, E j j = 0) {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n}
    (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp) :
    lam - d i = (t : 𝕜) * (E *ᵥ (eigResidual0 i x).ofLp) i := by
  have hi := congrFun hx_eq i
  have h0i : (eigResidual0 i x).ofLp i = 0 := eigResidual0_apply_self hx_norm
  have hx_split : x.ofLp = Pi.single i 1 + (eigResidual0 i x).ofLp := by ext j; simp [eigResidual0]
  rw [hx_split] at hi
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
    Pi.single_eq_same, hE i, h0i] at hi
  linear_combination -hi

/-- First residual identity:
`(D - d i • 1) *ᵥ r_i^{(0)} = (lam - d i) • r_i^{(0)} - t • Π_i[E r_i^{(0)}] - t • E e_i`. -/
theorem diagonal_sub_mulVec_eigResidual0 {d : n → 𝕜} {E : Matrix n n 𝕜}
    (hE : ∀ j : n, E j j = 0) {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n}
    (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp) :
    WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ (eigResidual0 i x).ofLp) =
      (lam - d i) • eigResidual0 i x -
        (t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (E *ᵥ (eigResidual0 i x).ofLp)) -
        (t : 𝕜) • colVec E i := by
  have hdelta := eigenvalue_sub_eq_mul_mulVec_eigResidual0 hE hx_norm hx_eq
  ext j; have hj := congrFun hx_eq j
  have hx_split : x.ofLp = Pi.single i 1 + (eigResidual0 i x).ofLp := by ext a; simp [eigResidual0]
  rw [hx_split] at hj
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Matrix.add_apply, Matrix.smul_apply] at hj
  simp only [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply,
    orthProjComplement_apply, colVec_apply]
  by_cases hji : j = i
  · subst hji; simp [hx_norm, hE j]
  · have hpi : (Pi.single i (1 : 𝕜) : n → 𝕜) j = 0 := Pi.single_eq_of_ne hji 1
    rw [Matrix.diagonal_apply_ne d hji] at hj
    simp only [hji, ↓reduceIte, hpi, zero_add] at hj ⊢; linear_combination hj

/-- Second residual identity:
`(D - d i • 1) *ᵥ r_i^{(1)} = (lam - d i) • r_i^{(0)} - t • Π_i[E r_i^{(0)}]`. -/
theorem diagonal_sub_mulVec_eigResidual1 {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp) :
    WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ
        (eigResidual1 d E i t x).ofLp) =
      (lam - d i) • eigResidual0 i x -
        (t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (E *ᵥ (eigResidual0 i x).ofLp)) := by
  have hr0 := diagonal_sub_mulVec_eigResidual0 hE hx_norm hx_eq
  have hB : WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ
      (colVec (canonicalCommutatorPartner d E) i).ofLp) = colVec E i := by
    ext j; simp only [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, colVec_apply,
      canonicalCommutatorPartner_apply]
    by_cases hj : j = i
    · subst hj; simp [hE j]
    · simp only [hj, ↓reduceIte]; rw [← sub_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr (hd hj))]
  have hr1_split : (eigResidual1 d E i t x).ofLp =
      (eigResidual0 i x).ofLp + (t : 𝕜) • (colVec (canonicalCommutatorPartner d E) i).ofLp := by
    ext j; simp only [eigResidual1, eigResidual0, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hr1_split, Matrix.mulVec_add, Matrix.mulVec_smul]; ext j
  have h0j := congrArg (fun z : EuclideanSpace 𝕜 n ↦ z j) hr0
  have hBj := congrArg (fun z : EuclideanSpace 𝕜 n ↦ z j) hB
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply] at h0j hBj ⊢
  linear_combination h0j + (t : 𝕜) * hBj

/-- Third residual identity:
`(D - d i • 1) *ᵥ r_i^{(2)} = (lam - d i) • r_i^{(0)} - t • Π_i[E r_i^{(1)}]`. -/
theorem diagonal_sub_mulVec_eigResidual2 {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp) :
    WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ
        (eigResidual2 d E i t x).ofLp) =
      (lam - d i) • eigResidual0 i x -
        (t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (E *ᵥ (eigResidual1 d E i t x).ofLp)) := by
  have hr1 := diagonal_sub_mulVec_eigResidual1 hd hE hx_norm hx_eq
  set B := canonicalCommutatorPartner d E
  set u : EuclideanSpace 𝕜 n := WithLp.toLp 2
    ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ
      (E *ᵥ (colVec B i).ofLp))
  have hdiag : Matrix.diagonal d - d i • (1 : Matrix n n 𝕜) =
      Matrix.diagonal (fun j ↦ d j - d i) := by ext a b; by_cases hab : a = b <;> simp [hab]
  have hu_eq : WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ u.ofLp) =
      orthProjComplement i (WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)) := by
    ext j; simp only [u, hdiag, pinv_diagonal, Matrix.mulVec_diagonal, orthProjComplement_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp only [hj, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (hd hj)), one_mul]
  have hr2_split : (eigResidual2 d E i t x).ofLp =
      (eigResidual1 d E i t x).ofLp - ((t : 𝕜) ^ 2) • u.ofLp := rfl
  have hr1_E : E *ᵥ (eigResidual1 d E i t x).ofLp =
      E *ᵥ (eigResidual0 i x).ofLp + (t : 𝕜) • (E *ᵥ (colVec B i).ofLp) := by
    have hsplit : (eigResidual1 d E i t x).ofLp =
        (eigResidual0 i x).ofLp + (t : 𝕜) • (colVec B i).ofLp := by
      ext j; simp only [eigResidual1, eigResidual0, B, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hr2_split, Matrix.mulVec_sub, Matrix.mulVec_smul]; ext j
  have h1j := congrArg (fun z : EuclideanSpace 𝕜 n ↦ z j) hr1
  have huj := congrArg (fun z : EuclideanSpace 𝕜 n ↦ z j) hu_eq
  have hEj := congrFun hr1_E j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply,
    PiLp.smul_apply, orthProjComplement_apply] at h1j huj hEj ⊢
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte] at h1j huj ⊢; linear_combination h1j - (t : 𝕜) ^ 2 * huj
  · simp only [hj, ↓reduceIte] at h1j huj ⊢; rw [hEj]; linear_combination h1j - (t : 𝕜) ^ 2 * huj

private lemma norm_smul_sub_smul_orthProj_le (E : Matrix n n 𝕜) (i : n) (t : ℝ) (delta : 𝕜)
    (u w : EuclideanSpace 𝕜 n) :
    ‖delta • u - (t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (E *ᵥ w.ofLp))‖ ≤
      ‖delta‖ * ‖u‖ + |t| * ‖E‖ * ‖w‖ := by
  have h2 : ‖(t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (E *ᵥ w.ofLp))‖ ≤
      |t| * ‖E‖ * ‖w‖ := by
    rw [norm_smul, RCLike.norm_ofReal]
    exact (mul_le_mul_of_nonneg_left
      ((norm_orthProjComplement_le i _).trans (E.l2_opNorm_mulVec w)) (abs_nonneg t)).trans_eq
      (mul_assoc _ _ _).symm
  exact (norm_sub_le _ _).trans (add_le_add (norm_smul _ _).le h2)

variable [Nontrivial n]

/-- Refined linear bound on `‖r_i^{(0)}(t)‖` using `‖B(:, i)‖` and `‖lam - d i‖`. -/
theorem norm_eigResidual0_le_sharp {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) {i : n} {t : ℝ} {lam : 𝕜}
    {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hdom : ‖lam - d i‖ + |t| * ‖E‖ < eigGap d i) :
    ‖eigResidual0 i x‖ ≤
      (|t| * ‖colVec (canonicalCommutatorPartner d E) i‖) /
        (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  set r0 := eigResidual0 i x; set B := canonicalCommutatorPartner d E
  set P := (Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv
  set z : EuclideanSpace 𝕜 n :=
    (lam - d i) • r0 - (t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (E *ᵥ r0.ofLp))
  have hr0_pinv : r0 = WithLp.toLp 2 (P *ᵥ z.ofLp) - (t : 𝕜) • colVec B i := by
    have h1 := pinv_diagonal_sub_mulVec_diagonal_sub hd (eigResidual0_apply_self hx_norm)
    have h2 : P *ᵥ (z - (t : 𝕜) • colVec E i).ofLp =
        P *ᵥ z.ofLp - (t : 𝕜) • (P *ᵥ (E *ᵥ Pi.single i 1)) := by
      have hsplit : (z - (t : 𝕜) • colVec E i).ofLp =
          z.ofLp - (t : 𝕜) • (E *ᵥ Pi.single i 1) := by ext j; simp
      rw [hsplit, Matrix.mulVec_sub, Matrix.mulVec_smul]
    have h3 : WithLp.toLp 2 (P *ᵥ (E *ᵥ Pi.single i 1)) = colVec B i :=
      (canonicalCommutatorPartner_col_eq_pinv d E i).symm.trans (colVec_def B i).symm
    calc r0 = WithLp.toLp 2 (P *ᵥ ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ r0.ofLp)) :=
          h1.symm
      _ = WithLp.toLp 2 (P *ᵥ (z - (t : 𝕜) • colVec E i).ofLp) := by
          rw [← WithLp.ofLp_toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ r0.ofLp),
            diagonal_sub_mulVec_eigResidual0 hE hx_norm hx_eq]
      _ = WithLp.toLp 2 (P *ᵥ z.ofLp) - (t : 𝕜) • colVec B i := by rw [h2, ← h3]; rfl
  have hz_le := norm_smul_sub_smul_orthProj_le E i t (lam - d i) r0 r0
  have hPz :
      ‖WithLp.toLp 2 (P *ᵥ z.ofLp)‖ ≤ ((‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) * ‖r0‖ :=
    (norm_pinv_diagonal_sub_mulVec_le hgap z).trans
      ((div_le_div_of_nonneg_right hz_le hgap.le).trans_eq (by ring))
  have htb : ‖(t : 𝕜) • colVec B i‖ = |t| * ‖colVec B i‖ := by rw [norm_smul, RCLike.norm_ofReal]
  have hr0_le : ‖r0‖ ≤
      ((‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) * ‖r0‖ + |t| * ‖colVec B i‖ := by
    nth_rw 1 [hr0_pinv]; exact (norm_sub_le _ _).trans (add_le_add hPz htb.le)
  set u := 1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i
  have hu_pos : 0 < u := by rw [sub_pos, div_lt_one hgap]; exact hdom
  have hu_eq : u * ‖r0‖ = ‖r0‖ - ((‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) * ‖r0‖ := by
    dsimp only [u]; ring
  exact (le_div_iff₀' hu_pos).mpr (by linarith)

/-- Refined quadratic bound on `‖r_i^{(1)}(t)‖` using `‖B(:, i)‖` and `‖lam - d i‖`. -/
theorem norm_eigResidual1_le_sharp {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) {i : n} {t : ℝ} {lam : 𝕜}
    {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hdom : ‖lam - d i‖ + |t| * ‖E‖ < eigGap d i) :
    ‖eigResidual1 d E i t x‖ ≤
      (|t| * (‖lam - d i‖ + |t| * ‖E‖) * ‖colVec (canonicalCommutatorPartner d E) i‖) /
        (eigGap d i * (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i)) := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  set r0 := eigResidual0 i x; set r1 := eigResidual1 d E i t x
  have h1 : eigGap d i * ‖r1‖ ≤ (‖lam - d i‖ + |t| * ‖E‖) * ‖r0‖ := by
    have hlow := eigGap_mul_norm_le_norm_diagonal_sub d (eigResidual1_apply_self d E t hx_norm)
    rw [diagonal_sub_mulVec_eigResidual1 hd hE hx_norm hx_eq] at hlow
    have hup := norm_smul_sub_smul_orthProj_le E i t (lam - d i) r0 r0; linarith
  have hr0_le := norm_eigResidual0_le_sharp hd hE hx_norm hx_eq hdom
  rw [div_mul_eq_div_div, div_right_comm]
  exact (le_div_iff₀' hgap).mpr
    ((h1.trans (mul_le_mul_of_nonneg_left hr0_le (by positivity))).trans_eq (by ring))

private lemma norm_sub_le_of_normalized_eigenpair {d : n → 𝕜} (E : Matrix n n 𝕜) {i : n} {t : ℝ}
    {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    ‖lam - d i‖ ≤ |t| * ‖E‖ :=
  norm_sub_le_of_eigenpair E (fun h0 ↦ by rw [h0] at hx_norm; simp at hx_norm) hx_eq hlam

private lemma one_sub_two_mul_div_pos {eta a : ℝ} (heta : 0 < eta) (hlt : 2 * a < eta) :
    0 < 1 - 2 * a / eta := by rw [sub_pos, div_lt_one heta]; exact hlt

private lemma one_sub_two_mul_le_one_sub_add {eta delta a : ℝ} (heta : 0 ≤ eta) (hle : delta ≤ a) :
    1 - 2 * a / eta ≤ 1 - (delta + a) / eta := by
  linarith [div_le_div_of_nonneg_right (by linarith : delta + a ≤ 2 * a) heta]

/-- Non-asymptotic bounds on `‖r_i^{(0)}(t)‖` (both refined and `ρ_i` bounds). -/
theorem norm_eigResidual0_le {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) {i : n} {t : ℝ} {lam : 𝕜}
    {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hgap_lt : 2 * |t| * ‖E‖ < eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    ‖eigResidual0 i x‖ ≤
        (|t| * ‖colVec (canonicalCommutatorPartner d E) i‖) /
          (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) ∧
      (|t| * ‖colVec (canonicalCommutatorPartner d E) i‖) /
          (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) ≤
        (|t| * (‖E‖ / eigGap d i)) / (1 - 2 * |t| * (‖E‖ / eigGap d i)) := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have hdelta := norm_sub_le_of_normalized_eigenpair E hx_norm hx_eq hlam
  refine ⟨norm_eigResidual0_le_sharp hd hE hx_norm hx_eq (by linarith), ?_⟩
  have hden_pos : 0 < 1 - 2 * |t| * (‖E‖ / eigGap d i) := by
    have h := one_sub_two_mul_div_pos hgap (by linarith : 2 * (|t| * ‖E‖) < eigGap d i)
    rwa [show 2 * (|t| * ‖E‖) / eigGap d i = 2 * |t| * (‖E‖ / eigGap d i) from by ring] at h
  have hden_le : 1 - 2 * |t| * (‖E‖ / eigGap d i) ≤
      1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i := by
    have h := one_sub_two_mul_le_one_sub_add hgap.le hdelta
    rwa [show 2 * (|t| * ‖E‖) / eigGap d i = 2 * |t| * (‖E‖ / eigGap d i) from by ring] at h
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (norm_colVec_canonicalCommutatorPartner_le hd E i) (abs_nonneg t))
    hden_pos hden_le

/-- Non-asymptotic bounds on `‖r_i^{(1)}(t)‖` (both refined and `ρ_i` bounds). -/
theorem norm_eigResidual1_le {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) {i : n} {t : ℝ} {lam : 𝕜}
    {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hgap_lt : 2 * |t| * ‖E‖ < eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    ‖eigResidual1 d E i t x‖ ≤
        (|t| * (‖lam - d i‖ + |t| * ‖E‖) * ‖colVec (canonicalCommutatorPartner d E) i‖) /
          (eigGap d i * (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i)) ∧
      (|t| * (‖lam - d i‖ + |t| * ‖E‖) * ‖colVec (canonicalCommutatorPartner d E) i‖) /
          (eigGap d i * (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i)) ≤
        (2 * (|t| * (‖E‖ / eigGap d i)) ^ 2) / (1 - 2 * |t| * (‖E‖ / eigGap d i)) := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have hdelta := norm_sub_le_of_normalized_eigenpair E hx_norm hx_eq hlam
  refine ⟨norm_eigResidual1_le_sharp hd hE hx_norm hx_eq (by linarith), ?_⟩
  have hden_pos : 0 < 1 - 2 * |t| * (‖E‖ / eigGap d i) := by
    have h := one_sub_two_mul_div_pos hgap (by linarith : 2 * (|t| * ‖E‖) < eigGap d i)
    rwa [show 2 * (|t| * ‖E‖) / eigGap d i = 2 * |t| * (‖E‖ / eigGap d i) from by ring] at h
  have hden_le : 1 - 2 * |t| * (‖E‖ / eigGap d i) ≤
      1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i := by
    have h := one_sub_two_mul_le_one_sub_add hgap.le hdelta
    rwa [show 2 * (|t| * ‖E‖) / eigGap d i = 2 * |t| * (‖E‖ / eigGap d i) from by ring] at h
  have hnum_le : (|t| * (‖lam - d i‖ + |t| * ‖E‖) * ‖colVec (canonicalCommutatorPartner d E) i‖) /
      eigGap d i ≤ 2 * (|t| * (‖E‖ / eigGap d i)) ^ 2 := by
    have h1 : |t| * (‖lam - d i‖ + |t| * ‖E‖) * ‖colVec (canonicalCommutatorPartner d E) i‖ ≤
        |t| * (2 * |t| * ‖E‖) * (‖E‖ / eigGap d i) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t))
        (norm_colVec_canonicalCommutatorPartner_le hd E i) (norm_nonneg _) (by positivity)
    exact (div_le_div_of_nonneg_right h1 hgap.le).trans_eq (by ring)
  rw [← div_div]; exact div_le_div₀ (by positivity) hnum_le hden_pos hden_le

/-- Non-asymptotic bounds on `‖r_i^{(2)}(t)‖` (both refined and `ρ_i` bounds). -/
theorem norm_eigResidual2_le {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) {i : n} {t : ℝ} {lam : 𝕜}
    {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hgap_lt : 2 * |t| * ‖E‖ < eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    ‖eigResidual2 d E i t x‖ ≤
        (‖lam - d i‖ * (|t| * ‖colVec (canonicalCommutatorPartner d E) i‖ / eigGap d i) +
          (|t| ^ 2 * (‖lam - d i‖ * ‖E‖ + |t| * ‖E‖ ^ 2) *
            ‖colVec (canonicalCommutatorPartner d E) i‖) / eigGap d i ^ 2) *
          (1 / (1 - 2 * |t| * ‖E‖ / eigGap d i)) ∧
      (‖lam - d i‖ * (|t| * ‖colVec (canonicalCommutatorPartner d E) i‖ / eigGap d i) +
          (|t| ^ 2 * (‖lam - d i‖ * ‖E‖ + |t| * ‖E‖ ^ 2) *
            ‖colVec (canonicalCommutatorPartner d E) i‖) / eigGap d i ^ 2) *
          (1 / (1 - 2 * |t| * ‖E‖ / eigGap d i)) ≤
        (|t| * (‖lam - d i‖ / eigGap d i) * (‖E‖ / eigGap d i) +
          2 * (|t| * (‖E‖ / eigGap d i)) ^ 3) *
          (1 / (1 - 2 * |t| * (‖E‖ / eigGap d i))) := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have hdelta := norm_sub_le_of_normalized_eigenpair E hx_norm hx_eq hlam
  have hdom : ‖lam - d i‖ + |t| * ‖E‖ < eigGap d i := by linarith
  set r0 := eigResidual0 i x; set r1 := eigResidual1 d E i t x; set r2 := eigResidual2 d E i t x
  set B := canonicalCommutatorPartner d E
  have hr2_step :
      ‖r2‖ ≤ (‖lam - d i‖ / eigGap d i) * ‖r0‖ + (|t| * ‖E‖ / eigGap d i) * ‖r1‖ := by
    have hlow := eigGap_mul_norm_le_norm_diagonal_sub d (eigResidual2_apply_self d E t hx_norm)
    rw [diagonal_sub_mulVec_eigResidual2 hd hE hx_norm hx_eq] at hlow
    have hdiv := (le_div_iff₀' hgap).mpr
      (hlow.trans (norm_smul_sub_smul_orthProj_le E i t (lam - d i) r0 r1))
    linarith [show (‖lam - d i‖ * ‖r0‖ + |t| * ‖E‖ * ‖r1‖) / eigGap d i =
      (‖lam - d i‖ / eigGap d i) * ‖r0‖ + (|t| * ‖E‖ / eigGap d i) * ‖r1‖ from by ring]
  have hr0_le := norm_eigResidual0_le_sharp hd hE hx_norm hx_eq hdom
  have hr1_le := norm_eigResidual1_le_sharp hd hE hx_norm hx_eq hdom
  set u := 1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i
  set v := 1 - 2 * |t| * ‖E‖ / eigGap d i
  have hv_pos : 0 < v := by
    have h := one_sub_two_mul_div_pos hgap (by linarith : 2 * (|t| * ‖E‖) < eigGap d i)
    rwa [show 2 * (|t| * ‖E‖) / eigGap d i = 2 * |t| * ‖E‖ / eigGap d i from by ring] at h
  have hinv_u_v : 1 / u ≤ 1 / v := by
    have h := one_sub_two_mul_le_one_sub_add hgap.le hdelta
    rw [show 2 * (|t| * ‖E‖) / eigGap d i = 2 * |t| * ‖E‖ / eigGap d i from by ring] at h
    exact one_div_le_one_div_of_le hv_pos h
  have hmid : ‖r2‖ ≤
      (‖lam - d i‖ * (|t| * ‖colVec B i‖ / eigGap d i) +
        (|t| ^ 2 * (‖lam - d i‖ * ‖E‖ + |t| * ‖E‖ ^ 2) * ‖colVec B i‖) / eigGap d i ^ 2) *
        (1 / v) := by
    have ha := mul_le_mul_of_nonneg_left hr0_le (by positivity : 0 ≤ ‖lam - d i‖ / eigGap d i)
    have hb := mul_le_mul_of_nonneg_left hr1_le (by positivity : 0 ≤ |t| * ‖E‖ / eigGap d i)
    have heq : (‖lam - d i‖ / eigGap d i) * ((|t| * ‖colVec B i‖) / u) +
        (|t| * ‖E‖ / eigGap d i) *
          ((|t| * (‖lam - d i‖ + |t| * ‖E‖) * ‖colVec B i‖) / (eigGap d i * u)) =
        (‖lam - d i‖ * (|t| * ‖colVec B i‖ / eigGap d i) +
          (|t| ^ 2 * (‖lam - d i‖ * ‖E‖ + |t| * ‖E‖ ^ 2) * ‖colVec B i‖) / eigGap d i ^ 2) *
          (1 / u) := by field_simp [hgap.ne']
    have hstep2 := mul_le_mul_of_nonneg_left hinv_u_v
      (by positivity : 0 ≤ ‖lam - d i‖ * (|t| * ‖colVec B i‖ / eigGap d i) +
        (|t| ^ 2 * (‖lam - d i‖ * ‖E‖ + |t| * ‖E‖ ^ 2) * ‖colVec B i‖) / eigGap d i ^ 2)
    linarith
  refine ⟨hmid, ?_⟩
  have hB := norm_colVec_canonicalCommutatorPartner_le hd E i
  have ht1 : ‖lam - d i‖ * (|t| * ‖colVec B i‖ / eigGap d i) ≤
      |t| * (‖lam - d i‖ / eigGap d i) * (‖E‖ / eigGap d i) :=
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (abs_nonneg t)) hgap.le)
      (norm_nonneg (lam - d i))).trans_eq (by ring)
  have ht2 : (|t| ^ 2 * (‖lam - d i‖ * ‖E‖ + |t| * ‖E‖ ^ 2) * ‖colVec B i‖) / eigGap d i ^ 2 ≤
      2 * (|t| * (‖E‖ / eigGap d i)) ^ 3 := by
    have hnum1 : ‖lam - d i‖ * ‖E‖ + |t| * ‖E‖ ^ 2 ≤ 2 * |t| * ‖E‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hdelta (norm_nonneg E)
      linarith [show (|t| * ‖E‖) * ‖E‖ = |t| * ‖E‖ ^ 2 from by ring]
    have hnum2 : |t| ^ 2 * (‖lam - d i‖ * ‖E‖ + |t| * ‖E‖ ^ 2) * ‖colVec B i‖ ≤
        |t| ^ 2 * (2 * |t| * ‖E‖ ^ 2) * (‖E‖ / eigGap d i) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnum1 (sq_nonneg |t|))
        hB (norm_nonneg _) (by positivity)
    exact (div_le_div_of_nonneg_right hnum2 (sq_nonneg (eigGap d i))).trans_eq (by ring)
  have hv_eq : v = 1 - 2 * |t| * (‖E‖ / eigGap d i) := by dsimp only [v]; ring
  rw [← hv_eq]; exact mul_le_mul_of_nonneg_right (add_le_add ht1 ht2) (by positivity)

/-- Combined non-asymptotic eigenvector bounds for `r_i^{(0)}, r_i^{(1)}, r_i^{(2)}`. -/
theorem thm_boundeigenvec {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) {i : n} {t : ℝ} {lam : 𝕜}
    {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hgap_lt : 2 * |t| * ‖E‖ < eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    EigenvectorResidualBounds ‖eigResidual0 i x‖ ‖eigResidual1 d E i t x‖
      ‖eigResidual2 d E i t x‖ ‖colVec (canonicalCommutatorPartner d E) i‖
      (eigGap d i) ‖E‖ |t| ‖lam - d i‖ :=
  ⟨norm_eigResidual0_le hd hE hx_norm hx_eq hgap_lt hlam,
    norm_eigResidual1_le hd hE hx_norm hx_eq hgap_lt hlam,
    norm_eigResidual2_le hd hE hx_norm hx_eq hgap_lt hlam⟩

/-- Specialization of the non-asymptotic eigenvector bounds to the smooth branch
`eigBranchRightVec d E i t` on `3 * |t| * ‖E‖ < eigGap d i`. -/
theorem eigBranchRightVec_residual_bounds {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) {t : ℝ}
    (ht : 3 * |t| * ‖E‖ < eigGap d i) :
    EigenvectorResidualBounds
      ‖eigResidual0 i (eigBranchRightVec d E i t)‖
      ‖eigResidual1 d E i t (eigBranchRightVec d E i t)‖
      ‖eigResidual2 d E i t (eigBranchRightVec d E i t)‖
      ‖colVec (canonicalCommutatorPartner d E) i‖
      (eigGap d i) ‖E‖ |t| ‖eigBranchVal d E i t - d i‖ := by
  have hnn : 0 ≤ |t| * ‖E‖ := by positivity
  have hlam_le := norm_eigBranchVal_sub_le hd hE i ht
  exact thm_boundeigenvec hd hE (eigBranchRightVec_apply_self d E i t)
    (eigBranchRightVec_mulVec hd hE i ht) (by linarith) (by linarith)

/-- Non-asymptotic bounds on the left eigenvector residuals `ℓ_i^{(0)}, ℓ_i^{(1)}, ℓ_i^{(2)}`
for any normalized left eigenvector `y` of `D + t • E`. -/
theorem leftEigenvector_residual_bounds {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) {i : n} {t : ℝ} {lam : 𝕜}
    {y : EuclideanSpace 𝕜 n} (hy_norm : y i = 1)
    (hy_eq : (Matrix.diagonal d + (t : 𝕜) • E)ᴴ *ᵥ y.ofLp = star lam • y.ofLp)
    (hgap_lt : 2 * |t| * ‖E‖ < eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    EigenvectorResidualBounds ‖leftEigResidual0 i y‖ ‖leftEigResidual1 d E i t y‖
      ‖leftEigResidual2 d E i t y‖ ‖rowVec (canonicalCommutatorPartner d E) i‖
      (eigGap d i) ‖E‖ |t| ‖lam - d i‖ := by
  have hd' : Pairwise (fun a b ↦ (star ∘ d) a ≠ (star ∘ d) b) :=
    fun a b hab h ↦ hd hab (star_injective h)
  have hE' : ∀ j : n, Eᴴ j j = 0 := fun j ↦ by simp [hE j]
  have hy_eq' : (Matrix.diagonal (star ∘ d) + (t : 𝕜) • Eᴴ) *ᵥ y.ofLp = star lam • y.ofLp := by
    rwa [← conjTranspose_diagonal_add_smul d E t]
  have hgap_lt' : 2 * |t| * ‖Eᴴ‖ < eigGap (star ∘ d) i := by
    rw [Matrix.l2_opNorm_conjTranspose, eigGap_conj]; exact hgap_lt
  have hlam' : ‖star lam - (star ∘ d) i‖ ≤ eigGap (star ∘ d) i / 2 := by
    rw [eigGap_conj, Function.comp_apply, ← star_sub, norm_star]; exact hlam
  have hres := thm_boundeigenvec hd' hE' hy_norm hy_eq' hgap_lt' hlam'
  have hBnorm : ‖colVec (canonicalCommutatorPartner (star ∘ d) Eᴴ) i‖ =
      ‖rowVec (canonicalCommutatorPartner d E) i‖ := by
    rw [colVec_canonicalCommutatorPartner_conj, norm_neg]
  have hdelta : ‖star lam - (star ∘ d) i‖ = ‖lam - d i‖ := by
    rw [Function.comp_apply, ← star_sub, norm_star]
  simpa only [leftEigResidual0, leftEigResidual1_eq_eigResidual1,
    leftEigResidual2_eq_eigResidual2, hBnorm, hdelta, eigGap_conj,
    Matrix.l2_opNorm_conjTranspose] using hres

end NonAsymptoticBounds

/-! ### Asymptotic Expansions and Trace Conservation -/

section AsymptoticsAndTrace

private lemma inner_rowVec_canonicalCommutatorPartner_orthProj_aux {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (z : EuclideanSpace 𝕜 n) :
    ⟪rowVec (canonicalCommutatorPartner d E) i, orthProjComplement i z⟫_𝕜 =
      ⟪rowVec (canonicalCommutatorPartner d E) i, z⟫_𝕜 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, rowVec_apply, orthProjComplement_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : j = i <;> simp [hj]

private lemma inner_rowVec_canonicalCommutatorPartner_diagonal_sub {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) (w : EuclideanSpace 𝕜 n) :
    ⟪rowVec (canonicalCommutatorPartner d E) i,
        WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ w.ofLp)⟫_𝕜 =
      - (E *ᵥ w.ofLp) i := by
  set B := canonicalCommutatorPartner d E
  have hcomm : E = Matrix.diagonal d * B - B * Matrix.diagonal d :=
    diagonal_mul_canonicalCommutatorPartner_sub hd hE
  simp only [PiLp.inner_apply, RCLike.inner_apply, rowVec_apply, ← RCLike.star_def, star_star,
    Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hEj := congrFun (congrFun hcomm i) j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hEj
  rw [hEj]; ring

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]

private lemma half_le_one_sub_two_mul {eta a : ℝ} (heta : 0 < eta) (h4 : 4 * a ≤ eta) :
    (1 : ℝ) / 2 ≤ 1 - 2 * (a / eta) := by
  have h1 : (2 * a) / eta ≤ 1 / 2 := by rw [div_le_div_iff₀ heta zero_lt_two]; linarith
  linarith [show 2 * (a / eta) = (2 * a) / eta from by ring]

private lemma four_mul_abs_le_of_mem_Icc {eta a : ℝ} (h4 : 4 * a ≤ eta) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) : 4 * |t| * a ≤ eta := by
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_abs zero_le_four) ha]

private lemma eigBranchRightVec_small_bounds {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) {t : ℝ}
    (ht : 4 * |t| * ‖E‖ ≤ eigGap d i) :
    let x := eigBranchRightVec d E i t; let lam := eigBranchVal d E i t
    ‖eigResidual0 i x‖ ≤ 2 * |t| * ‖E‖ / eigGap d i ∧
      ‖eigResidual1 d E i t x‖ ≤ 4 * |t| ^ 2 * ‖E‖ ^ 2 / eigGap d i ^ 2 ∧
      ‖lam - d i‖ ≤ 2 * |t| ^ 2 * ‖E‖ ^ 2 / eigGap d i := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have hnn : 0 ≤ |t| * ‖E‖ := by positivity
  have ht3 : 3 * |t| * ‖E‖ < eigGap d i := by linarith
  have hbounds := eigBranchRightVec_residual_bounds hd hE i ht3
  have hden : (1 : ℝ) / 2 ≤ 1 - 2 * |t| * (‖E‖ / eigGap d i) := by
    have h := half_le_one_sub_two_mul hgap (by linarith : 4 * (|t| * ‖E‖) ≤ eigGap d i)
    rwa [show 2 * (|t| * ‖E‖ / eigGap d i) = 2 * |t| * (‖E‖ / eigGap d i) from by ring] at h
  have hr0 : ‖eigResidual0 i (eigBranchRightVec d E i t)‖ ≤ 2 * |t| * ‖E‖ / eigGap d i := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ |t| * (‖E‖ / eigGap d i))
      (by norm_num : (0 : ℝ) < 1 / 2) hden
    linarith [hbounds.1.1, hbounds.1.2,
      show (|t| * (‖E‖ / eigGap d i)) / (1 / 2) = 2 * |t| * ‖E‖ / eigGap d i from by ring]
  have hr1 : ‖eigResidual1 d E i t (eigBranchRightVec d E i t)‖ ≤
      4 * |t| ^ 2 * ‖E‖ ^ 2 / eigGap d i ^ 2 := by
    have hdiv := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 2 * (|t| * (‖E‖ / eigGap d i)) ^ 2)
      (by norm_num : (0 : ℝ) < 1 / 2) hden
    linarith [hbounds.2.1.1, hbounds.2.1.2,
      show (2 * (|t| * (‖E‖ / eigGap d i)) ^ 2) / (1 / 2) =
        4 * |t| ^ 2 * ‖E‖ ^ 2 / eigGap d i ^ 2 from by ring]
  refine ⟨hr0, hr1, ?_⟩
  have hshift := eigenvalue_sub_eq_mul_mulVec_eigResidual0 hE
    (eigBranchRightVec_apply_self d E i t) (eigBranchRightVec_mulVec hd hE i ht3)
  have hcoord : ‖(E *ᵥ (eigResidual0 i (eigBranchRightVec d E i t)).ofLp) i‖
      ≤ ‖E‖ * ‖eigResidual0 i (eigBranchRightVec d E i t)‖ :=
    (PiLp.norm_apply_le
      (WithLp.toLp 2 (E *ᵥ (eigResidual0 i (eigBranchRightVec d E i t)).ofLp)) i).trans
      (E.l2_opNorm_mulVec _)
  have h1 : ‖eigBranchVal d E i t - d i‖ ≤
      |t| * ‖E‖ * ‖eigResidual0 i (eigBranchRightVec d E i t)‖ := by
    rw [hshift, norm_mul, RCLike.norm_ofReal]
    exact (mul_le_mul_of_nonneg_left hcoord (abs_nonneg t)).trans_eq (mul_assoc _ _ _).symm
  exact h1.trans ((mul_le_mul_of_nonneg_left hr0 hnn).trans_eq (by ring))

private lemma norm_eigResidual2_eigBranchRightVec_le_of_four_mul_le {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) {t : ℝ} (ht : 4 * |t| * ‖E‖ ≤ eigGap d i) :
    ‖eigResidual2 d E i t (eigBranchRightVec d E i t)‖ ≤
      (8 / eigGap d i ^ 3) * (|t| * ‖E‖) ^ 3 := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have hnn : 0 ≤ |t| * ‖E‖ := by positivity
  have ht3 : 3 * |t| * ‖E‖ < eigGap d i := by linarith
  have hbounds := eigBranchRightVec_residual_bounds hd hE i ht3
  have hdelta_le := (eigBranchRightVec_small_bounds hd hE i ht).2.2
  set rho := ‖E‖ / eigGap d i; set delta := ‖eigBranchVal d E i t - d i‖
  have hden : (1 : ℝ) / 2 ≤ 1 - 2 * |t| * rho := by
    have h := half_le_one_sub_two_mul hgap (by linarith : 4 * (|t| * ‖E‖) ≤ eigGap d i)
    rwa [show 2 * (|t| * ‖E‖ / eigGap d i) = 2 * |t| * rho from by simp only [rho]; ring] at h
  have hnum : |t| * (delta / eigGap d i) * rho + 2 * (|t| * rho) ^ 3 ≤ 4 * (|t| * rho) ^ 3 := by
    have h1 : delta / eigGap d i ≤ 2 * (|t| * rho) ^ 2 :=
      (div_le_iff₀ hgap).mpr (hdelta_le.trans_eq (by simp only [rho]; field_simp [hgap.ne']))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg t))
      (by positivity : 0 ≤ rho)
    linarith [show |t| * (2 * (|t| * rho) ^ 2) * rho = 2 * (|t| * rho) ^ 3 from by ring]
  have hinv : 1 / (1 - 2 * |t| * rho) ≤ 2 := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hden
  have hprod : (|t| * (delta / eigGap d i) * rho + 2 * (|t| * rho) ^ 3) *
      (1 / (1 - 2 * |t| * rho)) ≤ 8 * (|t| * rho) ^ 3 :=
    (mul_le_mul hnum hinv (by positivity) (by positivity)).trans_eq (by ring)
  linarith [hbounds.2.2.1, hbounds.2.2.2,
    show 8 * (|t| * rho) ^ 3 = (8 / eigGap d i ^ 3) * (|t| * ‖E‖) ^ 3 from by simp only [rho]; ring]

/-- Non-asymptotic cubic remainder bound for `eigBranchRightVec d E i t` on `t ∈ Icc 0 1`
when `4 * ‖E‖ ≤ eigGap d i`. -/
theorem norm_eigResidual2_eigBranchRightVec_le {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n)
    (hgap : 4 * ‖E‖ ≤ eigGap d i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖eigResidual2 d E i t (eigBranchRightVec d E i t)‖ ≤
      (8 / eigGap d i ^ 3) * (|t| * ‖E‖) ^ 3 :=
  norm_eigResidual2_eigBranchRightVec_le_of_four_mul_le hd hE i
    (four_mul_abs_le_of_mem_Icc hgap ht (norm_nonneg E))

/-- Asymptotic expansion `x_i(t) = e_i - t • B(:, i) + t^2 • (D - d i • 1).pinv *ᵥ (E *ᵥ B(:, i))
+ O((t * ‖E‖)^3)` as `t → 0`. -/
theorem isBigO_eigResidual2_eigBranchRightVec {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) :
    (fun t : ℝ ↦ eigResidual2 d E i t (eigBranchRightVec d E i t)) =O[𝓝 0]
      fun t : ℝ ↦ (t * ‖E‖) ^ 3 := by
  refine Asymptotics.isBigO_iff.mpr ⟨8 / eigGap d i ^ 3, ?_⟩
  have h_open : IsOpen {t : ℝ | 4 * |t| * ‖E‖ < eigGap d i} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [IsOpen.mem_nhds h_open (by simpa using eigGap_pos hd i)] with t ht
  have hle := norm_eigResidual2_eigBranchRightVec_le_of_four_mul_le hd hE i ht.le
  rwa [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg (norm_nonneg E)]

/-- Non-asymptotic cubic remainder bound for `eigBranchLeftVec d E i t` on `t ∈ Icc 0 1`
when `4 * ‖E‖ ≤ eigGap d i`. -/
theorem norm_leftEigResidual2_eigBranchLeftVec_le {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n)
    (hgap : 4 * ‖E‖ ≤ eigGap d i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖leftEigResidual2 d E i t (eigBranchLeftVec d E i t)‖ ≤
      (8 / eigGap d i ^ 3) * (|t| * ‖E‖) ^ 3 := by
  have hd' : Pairwise (fun a b ↦ (star ∘ d) a ≠ (star ∘ d) b) :=
    fun a b hab h ↦ hd hab (star_injective h)
  have hgap' : 4 * ‖Eᴴ‖ ≤ eigGap (star ∘ d) i := by
    rw [Matrix.l2_opNorm_conjTranspose, eigGap_conj]; exact hgap
  rw [leftEigResidual2_eq_eigResidual2]
  have hres := norm_eigResidual2_eigBranchRightVec_le hd' (fun j ↦ by simp [hE j]) i hgap' ht
  rwa [Matrix.l2_opNorm_conjTranspose, eigGap_conj] at hres

/-- Asymptotic expansion of the left eigenvector branch `eigBranchLeftVec d E i t` as `t → 0`. -/
theorem isBigO_leftEigResidual2_eigBranchLeftVec {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) :
    (fun t : ℝ ↦ leftEigResidual2 d E i t (eigBranchLeftVec d E i t)) =O[𝓝 0]
      fun t : ℝ ↦ (t * ‖E‖) ^ 3 := by
  have hd' : Pairwise (fun a b ↦ (star ∘ d) a ≠ (star ∘ d) b) :=
    fun a b hab h ↦ hd hab (star_injective h)
  have h1 : (fun t : ℝ ↦ leftEigResidual2 d E i t (eigBranchLeftVec d E i t)) =
      fun t : ℝ ↦ eigResidual2 (star ∘ d) Eᴴ i t (eigBranchRightVec (star ∘ d) Eᴴ i t) := by
    funext t; rw [leftEigResidual2_eq_eigResidual2, eigBranchLeftVec_def]
  have h2 : (fun t : ℝ ↦ (t * ‖Eᴴ‖) ^ 3) = fun t : ℝ ↦ (t * ‖E‖) ^ 3 := by
    rw [Matrix.l2_opNorm_conjTranspose]
  rw [h1, ← h2]
  exact isBigO_eigResidual2_eigBranchRightVec hd' (fun j ↦ by simp [hE j]) i

private lemma eigBranchVal_quartic_remainder_eq {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) {t : ℝ}
    (ht : 3 * |t| * ‖E‖ < eigGap d i) :
    let B := canonicalCommutatorPartner d E
    let x := eigBranchRightVec d E i t; let lam := eigBranchVal d E i t
    lam - (d i + (t : 𝕜) ^ 2 * ⟪rowVec B i, colVec E i⟫_𝕜 -
        (t : 𝕜) ^ 3 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜) =
      (t : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (eigResidual1 d E i t x).ofLp)⟫_𝕜 -
        (t : 𝕜) * (lam - d i) * ⟪rowVec B i, eigResidual0 i x⟫_𝕜 := by
  set B := canonicalCommutatorPartner d E
  set x := eigBranchRightVec d E i t; set lam := eigBranchVal d E i t
  set r0 := eigResidual0 i x; set r1 := eigResidual1 d E i t x
  have hx_norm : x i = 1 := eigBranchRightVec_apply_self d E i t
  have hx_eq := eigBranchRightVec_mulVec hd hE i ht
  have hdelta := eigenvalue_sub_eq_mul_mulVec_eigResidual0 hE hx_norm hx_eq
  have hEr0 : (E *ᵥ r0.ofLp) i = - ⟪rowVec B i,
      WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ r0.ofLp)⟫_𝕜 := by
    rw [inner_rowVec_canonicalCommutatorPartner_diagonal_sub hd hE i r0, neg_neg]
  have hr0_diag := diagonal_sub_mulVec_eigResidual0 hE hx_norm hx_eq
  have hinner_diag :
      ⟪rowVec B i, WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ r0.ofLp)⟫_𝕜 =
      (lam - d i) * ⟪rowVec B i, r0⟫_𝕜 -
        (t : 𝕜) * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜 -
        (t : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜 := by
    rw [hr0_diag, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_rowVec_canonicalCommutatorPartner_orthProj_aux]
  have hEr0_inner : ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜 =
      ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 -
        (t : 𝕜) * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 := by
    have hs : WithLp.toLp 2 (E *ᵥ r0.ofLp) =
        WithLp.toLp 2 (E *ᵥ r1.ofLp) - (t : 𝕜) • WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp) := by
      have hr01 : r0.ofLp = r1.ofLp - (t : 𝕜) • (colVec B i).ofLp := by
        ext j; simp only [r0, r1, B, eigResidual0, eigResidual1, WithLp.ofLp_sub, WithLp.ofLp_add,
          WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hr01, Matrix.mulVec_sub, Matrix.mulVec_smul]; rfl
    rw [hs, inner_sub_right, inner_smul_right]
  rw [hEr0, hinner_diag, hEr0_inner] at hdelta; linear_combination hdelta

private lemma norm_eigBranchVal_quartic_remainder_le_of_four_mul_le {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) {t : ℝ} (ht : 4 * |t| * ‖E‖ ≤ eigGap d i) :
    let B := canonicalCommutatorPartner d E
    ‖eigBranchVal d E i t - (d i + (t : 𝕜) ^ 2 * ⟪rowVec B i, colVec E i⟫_𝕜 -
        (t : 𝕜) ^ 3 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜)‖ ≤
      (8 / eigGap d i ^ 3) * (|t| * ‖E‖) ^ 4 := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have ht3 : 3 * |t| * ‖E‖ < eigGap d i := by linarith [show 0 ≤ |t| * ‖E‖ from by positivity]
  set B := canonicalCommutatorPartner d E
  set x := eigBranchRightVec d E i t; set lam := eigBranchVal d E i t
  set r0 := eigResidual0 i x; set r1 := eigResidual1 d E i t x
  change ‖lam - (d i + (t : 𝕜) ^ 2 * ⟪rowVec B i, colVec E i⟫_𝕜 -
      (t : 𝕜) ^ 3 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜)‖ ≤ _
  rw [eigBranchVal_quartic_remainder_eq hd hE i ht3]
  obtain ⟨hr0_le, hr1_le, hdelta_le⟩ := eigBranchRightVec_small_bounds hd hE i ht
  have hB_le := norm_rowVec_canonicalCommutatorPartner_le hd E i
  have hterm1 : ‖(t : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜‖ ≤
      (4 / eigGap d i ^ 3) * (|t| * ‖E‖) ^ 4 := by
    rw [norm_mul, norm_pow, RCLike.norm_ofReal]
    have hcs :
        ‖⟪rowVec B i, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜‖ ≤ ‖rowVec B i‖ * (‖E‖ * ‖r1‖) :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (E.l2_opNorm_mulVec r1) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul hB_le (mul_le_mul_of_nonneg_left hr1_le (norm_nonneg E))
        (by positivity) (by positivity))) (sq_nonneg |t|)).trans_eq (by ring)
  have hterm2 : ‖(t : 𝕜) * (lam - d i) * ⟪rowVec B i, r0⟫_𝕜‖ ≤
      (4 / eigGap d i ^ 3) * (|t| * ‖E‖) ^ 4 := by
    rw [norm_mul, norm_mul, RCLike.norm_ofReal]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hdelta_le (abs_nonneg t))
      ((norm_inner_le_norm _ _).trans (mul_le_mul hB_le hr0_le (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Non-asymptotic quartic remainder bound for the eigenvalue branch `eigBranchVal d E i t` on
`t ∈ Icc 0 1` when `4 * ‖E‖ ≤ eigGap d i`. -/
theorem norm_eigBranchVal_quartic_remainder_le {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n)
    (hgap : 4 * ‖E‖ ≤ eigGap d i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let B := canonicalCommutatorPartner d E
    ‖eigBranchVal d E i t - (d i + (t : 𝕜) ^ 2 * ⟪rowVec B i, colVec E i⟫_𝕜 -
        (t : 𝕜) ^ 3 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜)‖ ≤
      (8 / eigGap d i ^ 3) * (|t| * ‖E‖) ^ 4 :=
  norm_eigBranchVal_quartic_remainder_le_of_four_mul_le hd hE i
    (four_mul_abs_le_of_mem_Icc hgap ht (norm_nonneg E))

/-- Quartic asymptotic expansion of the eigenvalue branch `eigBranchVal d E i t` as `t → 0`. -/
theorem isBigO_eigBranchVal_quartic_remainder {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) :
    let B := canonicalCommutatorPartner d E
    (fun t : ℝ ↦ eigBranchVal d E i t - (d i + (t : 𝕜) ^ 2 * ⟪rowVec B i, colVec E i⟫_𝕜 -
        (t : 𝕜) ^ 3 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜)) =O[𝓝 0]
      fun t : ℝ ↦ (t * ‖E‖) ^ 4 := by
  refine Asymptotics.isBigO_iff.mpr ⟨8 / eigGap d i ^ 3, ?_⟩
  have h_open : IsOpen {t : ℝ | 4 * |t| * ‖E‖ < eigGap d i} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [IsOpen.mem_nhds h_open (by simpa using eigGap_pos hd i)] with t ht
  have hle := norm_eigBranchVal_quartic_remainder_le_of_four_mul_le hd hE i ht.le
  rwa [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg (norm_nonneg E)]

end AsymptoticsAndTrace

section TraceConservation

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Trace conservation of the second-order eigenvalue perturbation coefficient:
`∑ i, ⟪rowVec B i, colVec E i⟫_𝕜 = 0`. -/
theorem sum_inner_rowVec_canonicalCommutatorPartner_colVec {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) :
    ∑ i : n, ⟪rowVec (canonicalCommutatorPartner d E) i, colVec E i⟫_𝕜 = 0 := by
  set B := canonicalCommutatorPartner d E
  have hcomm : E = Matrix.diagonal d * B - B * Matrix.diagonal d :=
    diagonal_mul_canonicalCommutatorPartner_sub hd hE
  have hterm : ∀ i : n, ⟪rowVec B i, colVec E i⟫_𝕜 = (B * E) i i := fun i ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, rowVec_apply, ← RCLike.star_def, star_star,
      colVec_apply, Matrix.mul_apply]; simp_rw [mul_comm (E _ i) (B i _)]
  simp_rw [hterm]; change (B * E).trace = 0
  rw [hcomm, Matrix.mul_sub, Matrix.trace_sub,
    ← Matrix.mul_assoc B (Matrix.diagonal d) B, Matrix.trace_mul_comm (B * Matrix.diagonal d) B,
    sub_self]

/-- Trace conservation of the third-order eigenvalue perturbation coefficient:
`∑ i, ⟪rowVec B i, E *ᵥ B(:, i)⟫_𝕜 = 0`. -/
theorem sum_inner_rowVec_canonicalCommutatorPartner_mulVec {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) :
    ∑ i : n, ⟪rowVec (canonicalCommutatorPartner d E) i,
      WithLp.toLp 2 (E *ᵥ (colVec (canonicalCommutatorPartner d E) i).ofLp)⟫_𝕜 = 0 := by
  set B := canonicalCommutatorPartner d E
  have hcomm : E = Matrix.diagonal d * B - B * Matrix.diagonal d :=
    diagonal_mul_canonicalCommutatorPartner_sub hd hE
  have hterm : ∀ i : n, ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 =
      (B * E * B) i i := fun i ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, rowVec_apply, ← RCLike.star_def, star_star,
      Matrix.mulVec, dotProduct, colVec_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  simp_rw [hterm]; change (B * E * B).trace = 0
  rw [hcomm, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  have htr : (B * (Matrix.diagonal d * B) * B).trace =
      (B * (B * Matrix.diagonal d) * B).trace := by
    calc (B * (Matrix.diagonal d * B) * B).trace
        = ((B * Matrix.diagonal d * B) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (B * Matrix.diagonal d * B)).trace :=
          Matrix.trace_mul_comm (B * Matrix.diagonal d * B) B
      _ = (B * (B * Matrix.diagonal d) * B).trace := by simp only [Matrix.mul_assoc]
  rw [htr, sub_self]

end TraceConservation

end Papers.arxiv_2602_22084
