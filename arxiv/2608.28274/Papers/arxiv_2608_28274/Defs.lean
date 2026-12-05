module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Li, Li Tie, Peng Wang, Zihan Liu, "An
   algebraic proof of Colombo's difference-power determinant conjecture", arXiv:2608.28274 (v1),
   https://arxiv.org/abs/2608.28274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Core Definitions for Colombo's Difference-Power Determinant Conjecture

Foundational objects and same-file API for the formalization of `arXiv:2608.28274v1`:
difference-power matrices `\mathbf{A}_d(\boldsymbol{\lambda})`, binomially normalized coordinates
on binary forms `\mathcal{P}_d = \mathbb{R}[X, Y]_d`, the normalized top-transvectant (apolar)
pairing `\langle P, Q \rangle_d`, affine linear forms `L_t(X, Y) = X + t Y`, dehomogenization
of binary forms (paired with Mathlib's `Polynomial.homogenize`), and the projective real linear
factor multiplicity count `\tau(F)`.

## Main declarations

- `Papers.«arxiv-2608.28274».diffPowerMatrix`: the `n × n` difference-power matrix
  `[(λ_r - λ_s)^d]_{r,s}` with `0^0 = 1`.
- `Papers.«arxiv-2608.28274».binaryMonom`: the bivariate exponent `(d - a, a) : Fin 2 →₀ ℕ`.
- `Papers.«arxiv-2608.28274».binNormCoeff`: the binomially normalized coordinate `f_a` of `F` in
  the basis `\binom{d}{a} X^{d-a} Y^a`.
- `Papers.«arxiv-2608.28274».apolarPairing`: the normalized apolar pairing
  `\langle P, Q \rangle_d = \sum_{a=0}^d (-1)^a \binom{d}{a} p_a q_{d-a}`.
- `Papers.«arxiv-2608.28274».affineLinearForm`: the real linear form `L_t(X, Y) = X + t Y`.
- `Papers.«arxiv-2608.28274».dehomogenizeY`: evaluation `p(x) = F(x, 1)` in `\mathbb{R}[x]`.
- `Papers.«arxiv-2608.28274».realFactorCount`: real projective linear factor count `\tau(F)`
  counted with multiplicity.
- `Papers.«arxiv-2608.28274».realWaringLength`: real Waring length `L_{\mathbb{R}}(F)` via
  `MvPolynomial.waringRank`.

## Source correspondence

`main.tex` (`arXiv:2608.28274v1`, Sections 1 and 2):
- `\eqref{eq:Ad-definition}`: `diffPowerMatrix` and symmetry/skew-symmetry properties.
- `\eqref{eq:binary-form-space}`, `\eqref{eq:normalized-basis}`: `binaryMonom`, `binNormCoeff`,
  and `eq_sum_binNormCoeff`.
- `\eqref{eq:tau-definition}`: `realFactorCount`, `realFactorCount_mul`,
  `realFactorCount_linearForm`, and `realFactorCount_eq_of_isHomogeneous`.
- `\eqref{eq:homogenization}`: `dehomogenizeY` and Mathlib's `Polynomial.homogenize`.
- `\eqref{eq:apolar-pairing}`: `apolarPairing`, `affineLinearForm`, and
  `binNormCoeff_affineLinearForm_pow`.
-/

public section

namespace Papers.arxiv_2608_28274

open MvPolynomial

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

/-! ### 1. Difference-Power Matrices -/

/-- The `n × n` difference-power matrix `\mathbf{A}_d(\boldsymbol{\lambda})` with `(r, s)` entry
`(\lambda_r - \lambda_s)^d`, following the convention `0^0 = 1` (`pow_zero`). -/
def diffPowerMatrix (n d : ℕ) (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ (lam r - lam s) ^ d

/-- Definitional unfolding of `diffPowerMatrix`. -/
theorem diffPowerMatrix_def (n d : ℕ) (lam : Fin n → ℝ) :
    diffPowerMatrix n d lam = Matrix.of fun r s ↦ (lam r - lam s) ^ d := (rfl)

/-- Entrywise evaluation of `diffPowerMatrix`. -/
@[simp]
theorem diffPowerMatrix_apply (n d : ℕ) (lam : Fin n → ℝ) (r s : Fin n) :
    diffPowerMatrix n d lam r s = (lam r - lam s) ^ d := (rfl)

/-- Transpose identity `\mathbf{A}_d(\boldsymbol{\lambda})^{\mathsf{T}} = (-1)^d \mathbf{A}_d`. -/
theorem diffPowerMatrix_transpose (n d : ℕ) (lam : Fin n → ℝ) :
    Matrix.transpose (diffPowerMatrix n d lam) = (-1 : ℝ) ^ d • diffPowerMatrix n d lam := by
  ext r s
  simp only [Matrix.transpose_apply, diffPowerMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hsub : lam s - lam r = (-1 : ℝ) * (lam r - lam s) := by ring
  rw [hsub, mul_pow]

/-- Diagonal entries of `diffPowerMatrix` vanish for positive exponent `d`. -/
theorem diffPowerMatrix_diag_of_pos {n d : ℕ} (hd : 0 < d) (lam : Fin n → ℝ) (r : Fin n) :
    diffPowerMatrix n d lam r r = 0 := by
  simp [zero_pow hd.ne']

/-- For odd `d`, `diffPowerMatrix n d lam` is skew-symmetric (`Mᵀ = -M`). -/
theorem diffPowerMatrix_transpose_of_odd {n d : ℕ} (hd : Odd d) (lam : Fin n → ℝ) :
    Matrix.transpose (diffPowerMatrix n d lam) = -diffPowerMatrix n d lam := by
  rw [diffPowerMatrix_transpose, hd.neg_one_pow, neg_one_smul]

/-- Simultaneously permuting rows and columns of `diffPowerMatrix n d lam` by `σ` equals
`diffPowerMatrix n d (lam ∘ σ)`. -/
theorem diffPowerMatrix_comp_perm (n d : ℕ) (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    diffPowerMatrix n d (lam ∘ σ) = (diffPowerMatrix n d lam).submatrix σ σ := by
  ext r s
  simp

/-- Permuting nodes leaves `det \mathbf{A}_d(\boldsymbol{\lambda})` invariant. -/
theorem det_diffPowerMatrix_comp_perm (n d : ℕ) (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (diffPowerMatrix n d (lam ∘ σ)).det = (diffPowerMatrix n d lam).det := by
  rw [diffPowerMatrix_comp_perm, Matrix.det_submatrix_equiv_self]

/-! ### 2. Binary Forms, Normalized Coordinates, and Apolar Pairing -/

/-- The bivariate monomial exponent `(d - a, a) : Fin 2 →₀ ℕ` corresponding to `X^{d-a} Y^a`. -/
noncomputable def binaryMonom (d a : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d - a) + Finsupp.single 1 a

/-- Definitional unfolding of `binaryMonom`. -/
theorem binaryMonom_def (d a : ℕ) :
    binaryMonom d a = Finsupp.single 0 (d - a) + Finsupp.single 1 a := (rfl)

/-- Exponent of `X` in `binaryMonom d a`. -/
@[simp]
theorem binaryMonom_apply_zero (d a : ℕ) : binaryMonom d a 0 = d - a := by
  simp [binaryMonom]

/-- Exponent of `Y` in `binaryMonom d a`. -/
@[simp]
theorem binaryMonom_apply_one (d a : ℕ) : binaryMonom d a 1 = a := by
  simp [binaryMonom]

/-- Total degree of `binaryMonom d a` for `a ≤ d`. -/
theorem degree_binaryMonom {d a : ℕ} (had : a ≤ d) : (binaryMonom d a).degree = d := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp
  omega

/-- Every bivariate monomial of total degree `d` equals `binaryMonom d (β 1)` with `β 1 ≤ d`. -/
theorem eq_binaryMonom_of_degree_eq {β : Fin 2 →₀ ℕ} {d : ℕ} (hβ : β.degree = d) :
    β = binaryMonom d (β 1) ∧ β 1 ≤ d := by
  have hsum : β 0 + β 1 = d := by
    have hw : β.sum (fun _ e ↦ e) = d := by
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using hβ
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hw
  refine ⟨?_, by omega⟩
  ext i
  fin_cases i <;> simp [binaryMonom]; omega

/-- The `a`-th binomially normalized coordinate `f_a` of a binary form `F`, defined so that
`F(X, Y) = \sum_{a=0}^d \binom{d}{a} f_a X^{d-a} Y^a`. -/
noncomputable def binNormCoeff (d a : ℕ) (F : MvPolynomial (Fin 2) ℝ) : ℝ :=
  F.coeff (binaryMonom d a) / (Nat.choose d a : ℝ)

/-- Definitional unfolding of `binNormCoeff`. -/
theorem binNormCoeff_def (d a : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    binNormCoeff d a F = F.coeff (binaryMonom d a) / (Nat.choose d a : ℝ) := (rfl)

@[simp]
theorem binNormCoeff_zero (d a : ℕ) : binNormCoeff d a 0 = 0 := by
  simp [binNormCoeff]

@[simp]
theorem binNormCoeff_add (d a : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    binNormCoeff d a (P + Q) = binNormCoeff d a P + binNormCoeff d a Q := by
  simp [binNormCoeff, add_div]

@[simp]
theorem binNormCoeff_smul (d a : ℕ) (c : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    binNormCoeff d a (c • P) = c * binNormCoeff d a P := by
  simp [binNormCoeff, mul_div_assoc]

/-- Expansion of a homogeneous binary form `F` of degree `d` in the binomially normalized
monomial basis `\binom{d}{a} X^{d-a} Y^a`. -/
theorem eq_sum_binNormCoeff {d : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) :
    F = ∑ a ∈ Finset.range (d + 1),
      C ((Nat.choose d a : ℝ) * binNormCoeff d a F) * X 0 ^ (d - a) * X 1 ^ a := by
  ext β
  by_cases hβ : β.degree = d
  · obtain ⟨hβeq, ha⟩ := eq_binaryMonom_of_degree_eq hβ
    have hchoose : (Nat.choose d (β 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos ha).ne'
    simp only [coeff_sum, mul_assoc, coeff_C_mul]
    rw [Finset.sum_eq_single (β 1)]
    · have hmon :
          ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ (d - β 1) * X 1 ^ β 1).coeff β = 1 := by
        rw [hβeq, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, ← binaryMonom_def,
          coeff_monomial]
        simp
      rw [hmon, mul_one, binNormCoeff_def, ← hβeq, mul_div_cancel₀ _ hchoose]
    · intro b _ hne
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, ← binaryMonom_def,
        coeff_monomial]
      have hne' : binaryMonom d b ≠ β := by
        intro heq
        apply hne
        have h1 := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) heq
        simpa using h1
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) hnot
  · rw [hF.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hβ)]
    symm
    simp only [coeff_sum, mul_assoc, coeff_C_mul]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, ← binaryMonom_def,
      coeff_monomial]
    have hne : binaryMonom d a ≠ β := by
      intro heq
      apply hβ
      rw [← heq]
      exact degree_binaryMonom (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    simp [hne]

/-- The normalized top-transvectant (apolar) pairing
`\langle P, Q \rangle_d = \sum_{a=0}^d (-1)^a \binom{d}{a} p_a q_{d-a}` on degree-`d` binary
forms. -/
noncomputable def apolarPairing (d : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) : ℝ :=
  ∑ a ∈ Finset.range (d + 1),
    (-1 : ℝ) ^ a * (Nat.choose d a : ℝ) * binNormCoeff d a P * binNormCoeff d (d - a) Q

/-- Definitional unfolding of `apolarPairing`. -/
theorem apolarPairing_def (d : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    apolarPairing d P Q = ∑ a ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ a * (Nat.choose d a : ℝ) * binNormCoeff d a P * binNormCoeff d (d - a) Q := (rfl)

theorem apolarPairing_add_left (d : ℕ) (P₁ P₂ Q : MvPolynomial (Fin 2) ℝ) :
    apolarPairing d (P₁ + P₂) Q = apolarPairing d P₁ Q + apolarPairing d P₂ Q := by
  simp only [apolarPairing_def, binNormCoeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

theorem apolarPairing_smul_left (d : ℕ) (c : ℝ) (P Q : MvPolynomial (Fin 2) ℝ) :
    apolarPairing d (c • P) Q = c * apolarPairing d P Q := by
  simp only [apolarPairing_def, binNormCoeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

theorem apolarPairing_sum_left {ι : Type*} (s : Finset ι) (d : ℕ)
    (P : ι → MvPolynomial (Fin 2) ℝ) (Q : MvPolynomial (Fin 2) ℝ) :
    apolarPairing d (∑ i ∈ s, P i) Q = ∑ i ∈ s, apolarPairing d (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apolarPairing_def]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, apolarPairing_add_left, ih, Finset.sum_insert hi]

/-- Symmetry / antisymmetry of the apolar pairing:
`\langle Q, P \rangle_d = (-1)^d \langle P, Q \rangle_d`. -/
theorem apolarPairing_swap (d : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    apolarPairing d Q P = (-1 : ℝ) ^ d * apolarPairing d P Q := by
  simp only [apolarPairing_def, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self had, Nat.choose_symm had]
  have hpow : (-1 : ℝ) ^ (d - a) = (-1 : ℝ) ^ d * (-1 : ℝ) ^ a := by
    have h1 : (-1 : ℝ) ^ (d - a) * (-1 : ℝ) ^ a = (-1 : ℝ) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel had]
    have h2 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = (1 : ℝ) := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ (d - a) = (-1 : ℝ) ^ (d - a) * ((-1 : ℝ) ^ a * (-1 : ℝ) ^ a) := by rw [h2, mul_one]
      _ = ((-1 : ℝ) ^ (d - a) * (-1 : ℝ) ^ a) * (-1 : ℝ) ^ a := by ring
      _ = (-1 : ℝ) ^ d * (-1 : ℝ) ^ a := by rw [h1]
  rw [hpow]
  ring

/-! ### 3. Affine Linear Forms and Dehomogenization -/

/-- The affine real linear form `L_t(X, Y) = X + t Y`. -/
noncomputable def affineLinearForm (t : ℝ) : MvPolynomial (Fin 2) ℝ :=
  linearForm ![1, t]

/-- Definitional unfolding of `affineLinearForm`. -/
theorem affineLinearForm_def (t : ℝ) :
    affineLinearForm t = linearForm ![1, t] := (rfl)

/-- Explicit expansion `L_t(X, Y) = X + C t * Y`. -/
theorem affineLinearForm_eq (t : ℝ) :
    affineLinearForm t = X 0 + C t * X 1 := by
  simp [affineLinearForm, linearForm_def, Fin.sum_univ_two]

/-- `L_t` is homogeneous of degree `1`. -/
theorem isHomogeneous_affineLinearForm (t : ℝ) : (affineLinearForm t).IsHomogeneous 1 :=
  isHomogeneous_linearForm ![1, t]

/-- `L_t^d` is homogeneous of degree `d`. -/
theorem isHomogeneous_affineLinearForm_pow (t : ℝ) (d : ℕ) :
    (affineLinearForm t ^ d).IsHomogeneous d := by
  simpa using (isHomogeneous_affineLinearForm t).pow d

/-- In the binomially normalized monomial basis, the `a`-th coordinate of `L_t^d` is `t^a` for
`a ≤ d`. -/
theorem binNormCoeff_affineLinearForm_pow (t : ℝ) {d a : ℕ} (had : a ≤ d) :
    binNormCoeff d a (affineLinearForm t ^ d) = t ^ a := by
  rw [binNormCoeff_def, affineLinearForm_eq, add_comm, add_pow]
  simp only [coeff_sum, mul_pow, ← C_pow]
  have hchoose : (Nat.choose d a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos had).ne'
  rw [Finset.sum_eq_single a]
  · have hre : C (t ^ a) * X (1 : Fin 2) ^ a * X 0 ^ (d - a) *
        (Nat.choose d a : MvPolynomial (Fin 2) ℝ) =
        C (t ^ a * (Nat.choose d a : ℝ)) * (X 0 ^ (d - a) * X 1 ^ a) := by
      rw [map_mul, map_natCast]
      ring
    rw [hre, coeff_C_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      ← binaryMonom_def, coeff_monomial]
    simp [mul_div_cancel_right₀ _ hchoose]
  · intro b _ hne
    have hre : C (t ^ b) * X (1 : Fin 2) ^ b * X 0 ^ (d - b) *
        (Nat.choose d b : MvPolynomial (Fin 2) ℝ) =
        C (t ^ b * (Nat.choose d b : ℝ)) * (X 0 ^ (d - b) * X 1 ^ b) := by
      rw [map_mul, map_natCast]
      ring
    rw [hre, coeff_C_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      ← binaryMonom_def, coeff_monomial]
    have hne' : binaryMonom d b ≠ binaryMonom d a := by
      intro heq
      exact hne (by simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) heq)
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le had)) hnot

/-- Dehomogenization `p(x) = F(x, 1) \in \mathbb{R}[x]` obtained by setting `X ↦ x` and `Y ↦ 1`. -/
noncomputable def dehomogenizeY (F : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  aeval ![Polynomial.X, 1] F

/-- Definitional unfolding of `dehomogenizeY`. -/
theorem dehomogenizeY_def (F : MvPolynomial (Fin 2) ℝ) :
    dehomogenizeY F = aeval ![Polynomial.X, 1] F := (rfl)

@[simp]
theorem dehomogenizeY_zero : dehomogenizeY 0 = 0 := by
  simp [dehomogenizeY]

@[simp]
theorem dehomogenizeY_one : dehomogenizeY 1 = 1 := by
  simp [dehomogenizeY]

@[simp]
theorem dehomogenizeY_add (P Q : MvPolynomial (Fin 2) ℝ) :
    dehomogenizeY (P + Q) = dehomogenizeY P + dehomogenizeY Q := by
  simp [dehomogenizeY]

@[simp]
theorem dehomogenizeY_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ) :
    dehomogenizeY (∑ i ∈ s, f i) = ∑ i ∈ s, dehomogenizeY (f i) := by
  simp [dehomogenizeY_def]

@[simp]
theorem dehomogenizeY_mul (P Q : MvPolynomial (Fin 2) ℝ) :
    dehomogenizeY (P * Q) = dehomogenizeY P * dehomogenizeY Q := by
  simp [dehomogenizeY]

@[simp]
theorem dehomogenizeY_pow (P : MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    dehomogenizeY (P ^ n) = dehomogenizeY P ^ n := by
  simp [dehomogenizeY]

@[simp]
theorem dehomogenizeY_C (c : ℝ) : dehomogenizeY (C c) = Polynomial.C c := by
  simp [dehomogenizeY]

@[simp]
theorem dehomogenizeY_X_zero : dehomogenizeY (X 0) = Polynomial.X := by
  simp [dehomogenizeY]

@[simp]
theorem dehomogenizeY_X_one : dehomogenizeY (X 1) = 1 := by
  simp [dehomogenizeY]

/-- Evaluating the dehomogenization `F(x, 1)` at `t : ℝ` equals `F(t, 1)`. -/
theorem eval_dehomogenizeY (F : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (dehomogenizeY F).eval t = eval (fun i : Fin 2 ↦ if i = 0 then t else 1) F := by
  rw [dehomogenizeY_def]
  have hcomp : (Polynomial.evalRingHom t).comp
      (aeval ![Polynomial.X, (1 : Polynomial ℝ)] :
        MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ).toRingHom =
      eval (fun i : Fin 2 ↦ if i = 0 then t else 1) := by
    apply MvPolynomial.ringHom_ext'
    · ext r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun hcomp F

/-- For a degree-`d` homogeneous binary form `F`, the `(d - a)`-th coefficient of `F(x, 1)`
equals the coefficient of `X^{d-a} Y^a` in `F`. -/
theorem coeff_dehomogenizeY_of_isHomogeneous {d a : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (had : a ≤ d) :
    (dehomogenizeY F).coeff (d - a) = F.coeff (binaryMonom d a) := by
  conv_lhs => rw [eq_sum_binNormCoeff hF]
  have hchoose : (Nat.choose d a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos had).ne'
  simp only [dehomogenizeY_sum, dehomogenizeY_mul, dehomogenizeY_pow, dehomogenizeY_C,
    dehomogenizeY_X_zero, dehomogenizeY_X_one, one_pow, mul_one, poly_sum_coeff,
    Polynomial.coeff_C_mul]
  rw [Finset.sum_eq_single a]
  · simp [binNormCoeff_def, mul_div_cancel₀ _ hchoose]
  · intro b hb hne
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hsub : d - b ≠ d - a := by omega
    rw [Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hsub), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le had)) hnot

/-- A nonzero degree-`d` homogeneous binary form has nonzero dehomogenization `F(x, 1) ≠ 0`. -/
theorem dehomogenizeY_ne_zero_of_isHomogeneous {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) : dehomogenizeY F ≠ 0 := by
  intro h0
  apply hne
  ext β
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hβ : β.degree = d
  · obtain ⟨hβeq, ha⟩ := eq_binaryMonom_of_degree_eq hβ
    rw [hβeq, ← coeff_dehomogenizeY_of_isHomogeneous hF ha, h0, Polynomial.coeff_zero]
  · exact hF.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hβ)

/-- The degree of `F(x, 1)` is at most `d` for any homogeneous `F` of degree `d`. -/
theorem natDegree_dehomogenizeY_le {d : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) :
    (dehomogenizeY F).natDegree ≤ d :=
  hF.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp

/-! ### 4. Real Projective Linear Factor Count `\tau(F)` -/

/-- The real projective linear factor count `\tau(F)` counted with multiplicity for a binary form
`F`, equal to `(d - \deg F(x, 1)) + \#\mathrm{roots}_{\mathbb{R}}(F(x, 1))` when `F \ne 0` is
homogeneous of degree `d` (counting the projective root at infinity `Y` with multiplicity
`d - \deg F(x, 1)` and affine real roots with multiplicity), and `0` when `F = 0`. -/
noncomputable def realFactorCount (F : MvPolynomial (Fin 2) ℝ) : ℕ :=
  if F = 0 then 0
  else (F.totalDegree - (dehomogenizeY F).natDegree) + (dehomogenizeY F).roots.card

/-- Definitional unfolding of `realFactorCount`. -/
theorem realFactorCount_def (F : MvPolynomial (Fin 2) ℝ) :
    realFactorCount F =
      if F = 0 then 0
      else (F.totalDegree - (dehomogenizeY F).natDegree) + (dehomogenizeY F).roots.card := (rfl)

@[simp]
theorem realFactorCount_zero : realFactorCount 0 = 0 := by
  simp [realFactorCount]

/-- Total degree of a nonzero degree-`d` homogeneous polynomial equals `d`. -/
theorem totalDegree_of_isHomogeneous {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) : F.totalDegree = d := by
  apply le_antisymm
  · rw [totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    have hdeg : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (mem_support_iff.mp hm)
    have hsum : m.sum (fun _ e ↦ e) = d := by
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using hdeg
    exact hsum.le
  · obtain ⟨m, hm⟩ := support_nonempty.mpr hne
    have hdeg : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (mem_support_iff.mp hm)
    have hsum : m.sum (fun _ e ↦ e) = d := by
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using hdeg
    have hle : m.sum (fun _ e ↦ e) ≤ F.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
    omega

/-- Explicit formula `\tau(F) = (d - \deg F(x, 1)) + \#\mathrm{roots}_{\mathbb{R}}(F(x, 1))`
for any nonzero homogeneous binary form `F` of degree `d`. -/
theorem realFactorCount_eq_of_isHomogeneous {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) :
    realFactorCount F = (d - (dehomogenizeY F).natDegree) + (dehomogenizeY F).roots.card := by
  rw [realFactorCount_def]
  split_ifs with h0
  · exact absurd h0 hne
  · rw [totalDegree_of_isHomogeneous hF hne]

/-- Additivity of `\tau` under multiplication of nonzero homogeneous binary forms. -/
theorem realFactorCount_mul {d₁ d₂ : ℕ} {F₁ F₂ : MvPolynomial (Fin 2) ℝ}
    (hF₁ : F₁.IsHomogeneous d₁) (hF₂ : F₂.IsHomogeneous d₂) (hne₁ : F₁ ≠ 0) (hne₂ : F₂ ≠ 0) :
    realFactorCount (F₁ * F₂) = realFactorCount F₁ + realFactorCount F₂ := by
  have hmul_hom : (F₁ * F₂).IsHomogeneous (d₁ + d₂) := hF₁.mul hF₂
  have hmul_ne : F₁ * F₂ ≠ 0 := mul_ne_zero hne₁ hne₂
  have hp₁ : dehomogenizeY F₁ ≠ 0 := dehomogenizeY_ne_zero_of_isHomogeneous hF₁ hne₁
  have hp₂ : dehomogenizeY F₂ ≠ 0 := dehomogenizeY_ne_zero_of_isHomogeneous hF₂ hne₂
  have hdeg₁ : (dehomogenizeY F₁).natDegree ≤ d₁ := natDegree_dehomogenizeY_le hF₁
  have hdeg₂ : (dehomogenizeY F₂).natDegree ≤ d₂ := natDegree_dehomogenizeY_le hF₂
  rw [realFactorCount_eq_of_isHomogeneous hmul_hom hmul_ne,
    realFactorCount_eq_of_isHomogeneous hF₁ hne₁,
    realFactorCount_eq_of_isHomogeneous hF₂ hne₂,
    dehomogenizeY_mul, Polynomial.natDegree_mul hp₁ hp₂,
    Polynomial.roots_mul (mul_ne_zero hp₁ hp₂), Multiset.card_add]
  omega

/-- Every nonzero real linear form `L = \alpha X + \beta Y` has `\tau(L) = 1`. -/
theorem realFactorCount_linearForm {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    realFactorCount (linearForm v) = 1 := by
  have hhom : (linearForm v).IsHomogeneous 1 := isHomogeneous_linearForm v
  have hne : linearForm v ≠ 0 := by rwa [ne_eq, linearForm_eq_zero_iff]
  rw [realFactorCount_eq_of_isHomogeneous hhom hne]
  have hp : dehomogenizeY (linearForm v) =
      Polynomial.C (v 0) * Polynomial.X + Polynomial.C (v 1) := by
    simp [dehomogenizeY_def, linearForm_def, Fin.sum_univ_two]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i
      fin_cases i <;> simp [hv0, h1]
    rw [hp, hv0, map_zero, zero_mul, zero_add, Polynomial.natDegree_C, Polynomial.roots_C]
    simp
  · have hdeg : (dehomogenizeY (linearForm v)).natDegree = 1 := by
      rw [hp, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hv0]
    have hroots : (dehomogenizeY (linearForm v)).roots = {-(v 1 / v 0)} := by
      rw [hp, Polynomial.roots_C_mul_X_add_C (v 1) hv0]
      simp [div_eq_inv_mul]
    rw [hdeg, hroots]
    simp

/-- In particular, `\tau(X + t Y) = 1` for every `t : ℝ`. -/
theorem realFactorCount_affineLinearForm (t : ℝ) :
    realFactorCount (affineLinearForm t) = 1 :=
  realFactorCount_linearForm (by intro h; simpa using congrFun h 0)

/-! ### 5. Real Waring Length `L_{\mathbb{R}}(F)` -/

/-- The real Waring length `L_{\mathbb{R}}(F)` of a degree-`d` binary form `F`, defined as the
minimum number of real `d`-th powers of nonzero real linear forms summing to `F`. -/
noncomputable def realWaringLength (F : MvPolynomial (Fin 2) ℝ) (d : ℕ) : ℕ :=
  waringRank F d

/-- Definitional unfolding of `realWaringLength`. -/
theorem realWaringLength_def (F : MvPolynomial (Fin 2) ℝ) (d : ℕ) :
    realWaringLength F d = waringRank F d := (rfl)

/-- Any representation `F = \sum_{j=1}^r c_j (\alpha_j X + \beta_j Y)^d` with
`(\alpha_j, \beta_j) ≠ 0` upper-bounds `realWaringLength F d ≤ r`. -/
theorem realWaringLength_le_of_sum {F : MvPolynomial (Fin 2) ℝ} {d r : ℕ}
    (c : Fin r → ℝ) (v : Fin r → (Fin 2 → ℝ)) (hv : ∀ j, v j ≠ 0)
    (hF : F = ∑ j : Fin r, C (c j) * linearForm (v j) ^ d) :
    realWaringLength F d ≤ r :=
  waringRank_le_of_hasWaringDecomp ⟨c, v, hv, hF⟩

/-- Every degree-`d` homogeneous binary form admits a minimal real Waring decomposition of length
`realWaringLength F d`. -/
theorem hasWaringDecomp_realWaringLength {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    HasWaringDecomp F d (realWaringLength F d) :=
  hasWaringDecomp_waringRank hF

end Papers.arxiv_2608_28274
