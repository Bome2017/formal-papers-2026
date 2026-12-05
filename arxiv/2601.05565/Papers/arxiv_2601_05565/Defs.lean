module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Tactic.Ring

/-!
# Shared Lattice Shift, Matrix Minor, and Rational Lift Primitives

Shared lattice shift operators on 2D (`ℤ × ℤ`) and 3D (`ℤ × ℤ × ℤ`) grids, `2 × 2` and `3 × 3`
matrix trace/adjugate/minor identities, and a generic localization transfer environment lifting
rational-function identities proved over `FractionRing (MvPolynomial (Fin n) ℤ)` to any field `K`.

## Main declarations

* `shift2N`, `shift2M`, `unShift2N`, `unShift2M`: forward and backward shifts on `ℤ × ℤ → α`.
* `shiftN`, `shiftM`, `shiftL`, `unShiftN`, `unShiftM`, `unShiftL`: shifts on `ℤ × ℤ × ℤ → α`.
* `IsDiagConst`, `isDiagConst_iff_exists`: diagonal characteristic functions `κ (n + m + l)`.
* `minor3`, `trace_adjugate_fin_three`, `two_mul_trace_adjugate_fin_three`,
  `trace_adjugate_eq_det_mul_trace_inv`: unsigned `2 × 2` minors of `3 × 3` matrices and trace
  identities connecting `tr (adjugate G)`, `((tr G)^2 - tr (G^2)) / 2`, and `det G * tr (G⁻¹)`.
* `RatPoly`, `FracPoly`, `ratEvalHom`, `ratDenomSubmonoid`, `ratLiftι`, `ratLiftπ`, `ratDiv`,
  `ratLiftπ_eq_of_ratLiftι_eq`: localization transfer from `FractionRing (MvPolynomial (Fin n) ℤ)`
  to any field `K`.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Eq. `\eqref{eq:th}` (Section 1) and `\eqref{eq:thb}` (Section 2.1): `shift2N`, `shift2M`,
    `shiftN`, `shiftM`, `shiftL`
  - Eq. `\eqref{eq:bsqn}`/`\eqref{eq:3csystev}` (Section 3.1): `IsDiagConst`,
    `isDiagConst_iff_exists`
  - Eq. `\eqref{eq:bsquvz}`–`\eqref{eq:bsquv}` (Section 4.1): `minor3`,
    `two_mul_trace_adjugate_fin_three`, `trace_adjugate_eq_det_mul_trace_inv`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 2D and 3D lattice shifts -/

section LatticeShifts

variable {α : Type*}

/-- Forward shift in the first (`n`) coordinate on a 2D integer lattice. -/
def shift2N (f : ℤ × ℤ → α) : ℤ × ℤ → α :=
  fun p ↦ f (p.1 + 1, p.2)

/-- Forward shift in the second (`m`) coordinate on a 2D integer lattice. -/
def shift2M (f : ℤ × ℤ → α) : ℤ × ℤ → α :=
  fun p ↦ f (p.1, p.2 + 1)

/-- Backward shift in the first (`n`) coordinate on a 2D integer lattice. -/
def unShift2N (f : ℤ × ℤ → α) : ℤ × ℤ → α :=
  fun p ↦ f (p.1 - 1, p.2)

/-- Backward shift in the second (`m`) coordinate on a 2D integer lattice. -/
def unShift2M (f : ℤ × ℤ → α) : ℤ × ℤ → α :=
  fun p ↦ f (p.1, p.2 - 1)

theorem shift2N_def (f : ℤ × ℤ → α) : shift2N f = fun p ↦ f (p.1 + 1, p.2) := by
  rfl

theorem shift2M_def (f : ℤ × ℤ → α) : shift2M f = fun p ↦ f (p.1, p.2 + 1) := by
  rfl

theorem unShift2N_def (f : ℤ × ℤ → α) : unShift2N f = fun p ↦ f (p.1 - 1, p.2) := by
  rfl

theorem unShift2M_def (f : ℤ × ℤ → α) : unShift2M f = fun p ↦ f (p.1, p.2 - 1) := by
  rfl

@[simp]
theorem shift2N_apply (f : ℤ × ℤ → α) (n m : ℤ) : shift2N f (n, m) = f (n + 1, m) := by
  rfl

@[simp]
theorem shift2M_apply (f : ℤ × ℤ → α) (n m : ℤ) : shift2M f (n, m) = f (n, m + 1) := by
  rfl

@[simp]
theorem unShift2N_apply (f : ℤ × ℤ → α) (n m : ℤ) : unShift2N f (n, m) = f (n - 1, m) := by
  rfl

@[simp]
theorem unShift2M_apply (f : ℤ × ℤ → α) (n m : ℤ) : unShift2M f (n, m) = f (n, m - 1) := by
  rfl

theorem shift2N_shift2M (f : ℤ × ℤ → α) : shift2N (shift2M f) = shift2M (shift2N f) := by
  rfl

@[simp]
theorem shift2N_unShift2N (f : ℤ × ℤ → α) : shift2N (unShift2N f) = f := by
  funext ⟨n, m⟩
  simp

@[simp]
theorem unShift2N_shift2N (f : ℤ × ℤ → α) : unShift2N (shift2N f) = f := by
  funext ⟨n, m⟩
  simp

@[simp]
theorem shift2M_unShift2M (f : ℤ × ℤ → α) : shift2M (unShift2M f) = f := by
  funext ⟨n, m⟩
  simp

@[simp]
theorem unShift2M_shift2M (f : ℤ × ℤ → α) : unShift2M (shift2M f) = f := by
  funext ⟨n, m⟩
  simp

/-- Forward shift in the first (`n`) coordinate on a 3D integer lattice. -/
def shiftN (f : ℤ × ℤ × ℤ → α) : ℤ × ℤ × ℤ → α :=
  fun p ↦ f (p.1 + 1, p.2.1, p.2.2)

/-- Forward shift in the second (`m`) coordinate on a 3D integer lattice. -/
def shiftM (f : ℤ × ℤ × ℤ → α) : ℤ × ℤ × ℤ → α :=
  fun p ↦ f (p.1, p.2.1 + 1, p.2.2)

/-- Forward shift in the third (`ℓ`) coordinate on a 3D integer lattice. -/
def shiftL (f : ℤ × ℤ × ℤ → α) : ℤ × ℤ × ℤ → α :=
  fun p ↦ f (p.1, p.2.1, p.2.2 + 1)

/-- Backward shift in the first (`n`) coordinate on a 3D integer lattice. -/
def unShiftN (f : ℤ × ℤ × ℤ → α) : ℤ × ℤ × ℤ → α :=
  fun p ↦ f (p.1 - 1, p.2.1, p.2.2)

/-- Backward shift in the second (`m`) coordinate on a 3D integer lattice. -/
def unShiftM (f : ℤ × ℤ × ℤ → α) : ℤ × ℤ × ℤ → α :=
  fun p ↦ f (p.1, p.2.1 - 1, p.2.2)

/-- Backward shift in the third (`ℓ`) coordinate on a 3D integer lattice. -/
def unShiftL (f : ℤ × ℤ × ℤ → α) : ℤ × ℤ × ℤ → α :=
  fun p ↦ f (p.1, p.2.1, p.2.2 - 1)

theorem shiftN_def (f : ℤ × ℤ × ℤ → α) : shiftN f = fun p ↦ f (p.1 + 1, p.2.1, p.2.2) := by
  rfl

theorem shiftM_def (f : ℤ × ℤ × ℤ → α) : shiftM f = fun p ↦ f (p.1, p.2.1 + 1, p.2.2) := by
  rfl

theorem shiftL_def (f : ℤ × ℤ × ℤ → α) : shiftL f = fun p ↦ f (p.1, p.2.1, p.2.2 + 1) := by
  rfl

theorem unShiftN_def (f : ℤ × ℤ × ℤ → α) :
    unShiftN f = fun p ↦ f (p.1 - 1, p.2.1, p.2.2) := by
  rfl

theorem unShiftM_def (f : ℤ × ℤ × ℤ → α) :
    unShiftM f = fun p ↦ f (p.1, p.2.1 - 1, p.2.2) := by
  rfl

theorem unShiftL_def (f : ℤ × ℤ × ℤ → α) :
    unShiftL f = fun p ↦ f (p.1, p.2.1, p.2.2 - 1) := by
  rfl

@[simp]
theorem shiftN_apply (f : ℤ × ℤ × ℤ → α) (n m l : ℤ) :
    shiftN f (n, m, l) = f (n + 1, m, l) := by
  rfl

@[simp]
theorem shiftM_apply (f : ℤ × ℤ × ℤ → α) (n m l : ℤ) :
    shiftM f (n, m, l) = f (n, m + 1, l) := by
  rfl

@[simp]
theorem shiftL_apply (f : ℤ × ℤ × ℤ → α) (n m l : ℤ) :
    shiftL f (n, m, l) = f (n, m, l + 1) := by
  rfl

@[simp]
theorem unShiftN_apply (f : ℤ × ℤ × ℤ → α) (n m l : ℤ) :
    unShiftN f (n, m, l) = f (n - 1, m, l) := by
  rfl

@[simp]
theorem unShiftM_apply (f : ℤ × ℤ × ℤ → α) (n m l : ℤ) :
    unShiftM f (n, m, l) = f (n, m - 1, l) := by
  rfl

@[simp]
theorem unShiftL_apply (f : ℤ × ℤ × ℤ → α) (n m l : ℤ) :
    unShiftL f (n, m, l) = f (n, m, l - 1) := by
  rfl

theorem shiftN_shiftM (f : ℤ × ℤ × ℤ → α) : shiftN (shiftM f) = shiftM (shiftN f) := by
  rfl

theorem shiftN_shiftL (f : ℤ × ℤ × ℤ → α) : shiftN (shiftL f) = shiftL (shiftN f) := by
  rfl

theorem shiftM_shiftL (f : ℤ × ℤ × ℤ → α) : shiftM (shiftL f) = shiftL (shiftM f) := by
  rfl

@[simp]
theorem shiftN_unShiftN (f : ℤ × ℤ × ℤ → α) : shiftN (unShiftN f) = f := by
  funext ⟨n, m, l⟩
  simp

@[simp]
theorem unShiftN_shiftN (f : ℤ × ℤ × ℤ → α) : unShiftN (shiftN f) = f := by
  funext ⟨n, m, l⟩
  simp

@[simp]
theorem shiftM_unShiftM (f : ℤ × ℤ × ℤ → α) : shiftM (unShiftM f) = f := by
  funext ⟨n, m, l⟩
  simp

@[simp]
theorem unShiftM_shiftM (f : ℤ × ℤ × ℤ → α) : unShiftM (shiftM f) = f := by
  funext ⟨n, m, l⟩
  simp

@[simp]
theorem shiftL_unShiftL (f : ℤ × ℤ × ℤ → α) : shiftL (unShiftL f) = f := by
  funext ⟨n, m, l⟩
  simp

@[simp]
theorem unShiftL_shiftL (f : ℤ × ℤ × ℤ → α) : unShiftL (shiftL f) = f := by
  funext ⟨n, m, l⟩
  simp

/-- Restriction of a 3D lattice field to the 2D `(n, m)` slice at fixed third coordinate `l`. -/
def sliceNM (f : ℤ × ℤ × ℤ → α) (l : ℤ) : ℤ × ℤ → α :=
  fun p ↦ f (p.1, p.2, l)

theorem sliceNM_def (f : ℤ × ℤ × ℤ → α) (l : ℤ) :
    sliceNM f l = fun p ↦ f (p.1, p.2, l) := by
  rfl

@[simp]
theorem sliceNM_apply (f : ℤ × ℤ × ℤ → α) (l n m : ℤ) :
    sliceNM f l (n, m) = f (n, m, l) := by
  rfl

@[simp]
theorem shift2N_sliceNM (f : ℤ × ℤ × ℤ → α) (l : ℤ) :
    shift2N (sliceNM f l) = sliceNM (shiftN f) l := by
  rfl

@[simp]
theorem shift2M_sliceNM (f : ℤ × ℤ × ℤ → α) (l : ℤ) :
    shift2M (sliceNM f l) = sliceNM (shiftM f) l := by
  rfl

/-- Characteristic-diagonal invariance on a 2D lattice: `shift2N κ = shift2M κ`. -/
def IsDiagConst2 (κ : ℤ × ℤ → α) : Prop :=
  shift2N κ = shift2M κ

theorem isDiagConst2_def (κ : ℤ × ℤ → α) :
    IsDiagConst2 κ = (shift2N κ = shift2M κ) := by
  rfl

@[simp]
theorem isDiagConst2_iff {κ : ℤ × ℤ → α} :
    IsDiagConst2 κ ↔ shift2N κ = shift2M κ := by
  rfl

/-- Characteristic-diagonal invariance on a 3D lattice: `shiftN κ = shiftM κ` and
`shiftN κ = shiftL κ`, i.e., `κ` depends only on `n + m + ℓ`. -/
def IsDiagConst (κ : ℤ × ℤ × ℤ → α) : Prop :=
  shiftN κ = shiftM κ ∧ shiftN κ = shiftL κ

theorem isDiagConst_def (κ : ℤ × ℤ × ℤ → α) :
    IsDiagConst κ = (shiftN κ = shiftM κ ∧ shiftN κ = shiftL κ) := by
  rfl

@[simp]
theorem isDiagConst_iff {κ : ℤ × ℤ × ℤ → α} :
    IsDiagConst κ ↔ shiftN κ = shiftM κ ∧ shiftN κ = shiftL κ := by
  rfl

private lemma isDiagConst2_eq_add_step {κ : ℤ × ℤ → α} (h : IsDiagConst2 κ) :
    ∀ n m : ℤ, κ (n, m) = κ (n + m, 0) := by
  have h1 : ∀ n m : ℤ, κ (n + 1, m) = κ (n, m + 1) :=
    fun n m ↦ congrArg (fun g ↦ g (n, m)) h
  have hsub : ∀ n m : ℤ, κ (n, m + 1) = κ (n + 1, m) := fun n m ↦ (h1 n m).symm
  have hdec : ∀ n m : ℤ, κ (n, m - 1) = κ (n - 1, m) := by
    intro n m
    simpa [sub_add_cancel] using h1 (n - 1) (m - 1)
  intro n m
  induction m using Int.induction_on generalizing n with
  | zero => simp
  | succ k ih =>
    calc
      κ (n, (k : ℤ) + 1) = κ (n + 1, (k : ℤ)) := hsub n (k : ℤ)
      _ = κ (n + 1 + (k : ℤ), 0) := ih (n + 1)
      _ = κ (n + ((k : ℤ) + 1), 0) := by ring_nf
  | pred k ih =>
    calc
      κ (n, -(k : ℤ) - 1) = κ (n - 1, -(k : ℤ)) := hdec n (-(k : ℤ))
      _ = κ (n - 1 + -(k : ℤ), 0) := ih (n - 1)
      _ = κ (n + (-(k : ℤ) - 1), 0) := by ring_nf

/-- A 2D lattice function satisfies `shift2N κ = shift2M κ` iff it factors through `n + m`. -/
theorem isDiagConst2_iff_exists {κ : ℤ × ℤ → α} :
    IsDiagConst2 κ ↔ ∃ φ : ℤ → α, ∀ n m : ℤ, κ (n, m) = φ (n + m) := by
  constructor
  · intro h
    refine ⟨fun k ↦ κ (k, 0), isDiagConst2_eq_add_step h⟩
  · rintro ⟨φ, hφ⟩
    rw [isDiagConst2_iff]
    funext ⟨n, m⟩
    simp only [shift2N_apply, shift2M_apply, hφ]
    ring_nf

/-- A 3D lattice function satisfies `IsDiagConst κ` iff it factors through `n + m + ℓ`. -/
theorem isDiagConst_iff_exists {κ : ℤ × ℤ × ℤ → α} :
    IsDiagConst κ ↔ ∃ φ : ℤ → α, ∀ n m l : ℤ, κ (n, m, l) = φ (n + m + l) := by
  constructor
  · intro h
    refine ⟨fun k ↦ κ (k, 0, 0), fun n m l ↦ ?_⟩
    have hnm : ∀ a b c : ℤ, κ (a, b, c) = κ (a + b, 0, c) := by
      intro a b c
      have hc : IsDiagConst2 (fun p ↦ κ (p.1, p.2, c)) := by
        rw [isDiagConst2_iff]
        funext ⟨u, v⟩
        exact congrArg (fun g ↦ g (u, v, c)) h.1
      exact isDiagConst2_eq_add_step hc a b
    have hnl : ∀ a c : ℤ, κ (a, 0, c) = κ (a + c, 0, 0) := by
      intro a c
      have h0 : IsDiagConst2 (fun p ↦ κ (p.1, 0, p.2)) := by
        rw [isDiagConst2_iff]
        funext ⟨u, v⟩
        exact congrArg (fun g ↦ g (u, 0, v)) h.2
      exact isDiagConst2_eq_add_step h0 a c
    calc
      κ (n, m, l) = κ (n + m, 0, l) := hnm n m l
      _ = κ (n + m + l, 0, 0) := hnl (n + m) l
  · rintro ⟨φ, hφ⟩
    rw [isDiagConst_iff]
    constructor <;> funext ⟨n, m, l⟩ <;> simp [hφ] <;> ring_nf

end LatticeShifts

/-! ### Unsigned `2 × 2` minors and trace identities for `3 × 3` matrices -/

section MatrixMinors

variable {R : Type*} [CommRing R]

/-- The unsigned `(i, j)`-minor determinant `G^{ij}` of a `3 × 3` matrix `G`, i.e., the determinant
of the `2 × 2` submatrix obtained by deleting row `i` and column `j`. -/
def minor3 (G : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) : R :=
  (G.submatrix i.succAbove j.succAbove).det

theorem minor3_def (G : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    minor3 G i j = (G.submatrix i.succAbove j.succAbove).det := by
  rfl

theorem minor3_eq_sign_mul_cofactor (G : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    minor3 G i j = (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * Matrix.cofactor G i j := by
  rw [minor3_def, Matrix.cofactor_eq_sign_mul_minor_det, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

theorem minor3_eq_sign_mul_adjugate (G : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    minor3 G i j = (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * G.adjugate j i := by
  rw [minor3_eq_sign_mul_cofactor, Matrix.cofactor_apply]

@[simp]
theorem minor3_zero_zero (G : Matrix (Fin 3) (Fin 3) R) :
    minor3 G 0 0 = G 1 1 * G 2 2 - G 1 2 * G 2 1 := by
  rw [minor3_eq_sign_mul_adjugate]
  simp [Matrix.adjugate_fin_three]

@[simp]
theorem minor3_zero_one (G : Matrix (Fin 3) (Fin 3) R) :
    minor3 G 0 1 = G 1 0 * G 2 2 - G 1 2 * G 2 0 := by
  rw [minor3_eq_sign_mul_adjugate]
  simp [Matrix.adjugate_fin_three]
  ring

@[simp]
theorem minor3_zero_two (G : Matrix (Fin 3) (Fin 3) R) :
    minor3 G 0 2 = G 1 0 * G 2 1 - G 1 1 * G 2 0 := by
  rw [minor3_eq_sign_mul_adjugate]
  simp [Matrix.adjugate_fin_three]

@[simp]
theorem minor3_one_zero (G : Matrix (Fin 3) (Fin 3) R) :
    minor3 G 1 0 = G 0 1 * G 2 2 - G 0 2 * G 2 1 := by
  rw [minor3_eq_sign_mul_adjugate]
  simp [Matrix.adjugate_fin_three]
  ring

@[simp]
theorem minor3_one_one (G : Matrix (Fin 3) (Fin 3) R) :
    minor3 G 1 1 = G 0 0 * G 2 2 - G 0 2 * G 2 0 := by
  rw [minor3_eq_sign_mul_adjugate]
  simp [Matrix.adjugate_fin_three]

@[simp]
theorem minor3_one_two (G : Matrix (Fin 3) (Fin 3) R) :
    minor3 G 1 2 = G 0 0 * G 2 1 - G 0 1 * G 2 0 := by
  rw [minor3_eq_sign_mul_adjugate]
  simp [Matrix.adjugate_fin_three]
  ring

@[simp]
theorem minor3_two_zero (G : Matrix (Fin 3) (Fin 3) R) :
    minor3 G 2 0 = G 0 1 * G 1 2 - G 0 2 * G 1 1 := by
  rw [minor3_eq_sign_mul_adjugate]
  simp [Matrix.adjugate_fin_three]

@[simp]
theorem minor3_two_one (G : Matrix (Fin 3) (Fin 3) R) :
    minor3 G 2 1 = G 0 0 * G 1 2 - G 0 2 * G 1 0 := by
  rw [minor3_eq_sign_mul_adjugate]
  simp [Matrix.adjugate_fin_three]
  ring

@[simp]
theorem minor3_two_two (G : Matrix (Fin 3) (Fin 3) R) :
    minor3 G 2 2 = G 0 0 * G 1 1 - G 0 1 * G 1 0 := by
  rw [minor3_eq_sign_mul_adjugate]
  simp [Matrix.adjugate_fin_three]
  ring

/-- Trace of the adjugate of a `3 × 3` matrix as the sum of its three `2 × 2` principal minors. -/
theorem trace_adjugate_fin_three (G : Matrix (Fin 3) (Fin 3) R) :
    G.adjugate.trace = minor3 G 0 0 + minor3 G 1 1 + minor3 G 2 2 := by
  rw [Matrix.trace, Fin.sum_univ_three, Matrix.adjugate_fin_three]
  simp [minor3_zero_zero, minor3_one_one, minor3_two_two]

/-- Characteristic identity `2 * tr (adjugate G) = (tr G)^2 - tr (G^2)` for `3 × 3` matrices
over any commutative ring. -/
theorem two_mul_trace_adjugate_fin_three (G : Matrix (Fin 3) (Fin 3) R) :
    2 * G.adjugate.trace = G.trace ^ 2 - (G * G).trace := by
  rw [trace_adjugate_fin_three]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
    minor3_zero_zero, minor3_one_one, minor3_two_two]
  ring

/-- For an invertible `3 × 3` matrix `G` over a field, `tr (adjugate G) = det G * tr (G⁻¹)`. -/
theorem trace_adjugate_eq_det_mul_trace_inv {K : Type*} [Field K]
    (G : Matrix (Fin 3) (Fin 3) K) (hdet : G.det ≠ 0) :
    G.adjugate.trace = G.det * G⁻¹.trace := by
  have hadj : G.adjugate = G.det • G⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hdet, one_smul]
  rw [hadj, Matrix.trace_smul, smul_eq_mul]

/-- Over a field with `2 ≠ 0`, `tr (adjugate G) = ((tr G)^2 - tr (G^2)) / 2`. -/
theorem trace_adjugate_eq_div_two {K : Type*} [Field K] [NeZero (2 : K)]
    (G : Matrix (Fin 3) (Fin 3) K) :
    G.adjugate.trace = (G.trace ^ 2 - (G * G).trace) / 2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [eq_div_iff h2, mul_comm]
  exact two_mul_trace_adjugate_fin_three G

end MatrixMinors

/-! ### Generic polynomial-fraction transfer environment -/

section RatLift

/-- Multivariate integer polynomial ring in `n` variables. -/
abbrev RatPoly (n : ℕ) : Type := MvPolynomial (Fin n) ℤ

/-- Universal field of rational functions in `n` variables over `ℤ`. -/
abbrev FracPoly (n : ℕ) : Type := FractionRing (RatPoly n)

/-- Ring homomorphism evaluating `MvPolynomial (Fin n) ℤ` at `vals : Fin n → K` in any ring `K`. -/
noncomputable def ratEvalHom {K : Type*} [CommRing K] {n : ℕ} (vals : Fin n → K) :
    RatPoly n →+* K :=
  MvPolynomial.eval₂Hom (Int.castRingHom K) vals

theorem ratEvalHom_def {K : Type*} [CommRing K] {n : ℕ} (vals : Fin n → K) :
    ratEvalHom vals = MvPolynomial.eval₂Hom (Int.castRingHom K) vals := by
  rfl

@[simp]
theorem ratEvalHom_X {K : Type*} [CommRing K] {n : ℕ} (vals : Fin n → K) (i : Fin n) :
    ratEvalHom vals (MvPolynomial.X i) = vals i := by
  simp [ratEvalHom_def]

theorem ratEvalHom_C {K : Type*} [CommRing K] {n : ℕ} (vals : Fin n → K) (c : ℤ) :
    ratEvalHom vals (MvPolynomial.C c) = (c : K) := by
  simp [ratEvalHom_def]

/-- Submonoid of `RatPoly n` consisting of integer polynomials whose evaluation at `vals` is a
unit in `K` (equivalently nonzero when `K` is a field). -/
noncomputable def ratDenomSubmonoid {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) :
    Submonoid (RatPoly n) :=
  Submonoid.comap (ratEvalHom vals) (IsUnit.submonoid K)

theorem ratDenomSubmonoid_def {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) :
    ratDenomSubmonoid vals = Submonoid.comap (ratEvalHom vals) (IsUnit.submonoid K) := by
  rfl

@[simp]
theorem mem_ratDenomSubmonoid_iff {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K)
    {p : RatPoly n} : p ∈ ratDenomSubmonoid vals ↔ ratEvalHom vals p ≠ 0 := by
  rw [ratDenomSubmonoid_def, Submonoid.mem_comap, IsUnit.mem_submonoid_iff, isUnit_iff_ne_zero]

theorem ratDenomSubmonoid_le_nonZeroDivisors {K : Type*} [Field K] {n : ℕ}
    (vals : Fin n → K) : ratDenomSubmonoid vals ≤ nonZeroDivisors (RatPoly n) := by
  intro p hp
  rw [mem_ratDenomSubmonoid_iff] at hp
  have hp0 : p ≠ 0 := by
    intro h0
    subst h0
    simp at hp
  exact mem_nonZeroDivisors_of_ne_zero hp0

/-- Localization of `RatPoly n` at all polynomials not vanishing at `vals : Fin n → K`. -/
abbrev RatLoc {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) : Type :=
  Localization (ratDenomSubmonoid vals)

/-- Injective inclusion `RatLoc vals →+* FracPoly n`. -/
noncomputable def ratLiftι {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) :
    RatLoc vals →+* FracPoly n :=
  IsLocalization.map (T := nonZeroDivisors (RatPoly n)) (FracPoly n) (RingHom.id (RatPoly n))
    (fun _ hy ↦ ratDenomSubmonoid_le_nonZeroDivisors vals hy)

/-- Evaluation specialization `RatLoc vals →+* K`. -/
noncomputable def ratLiftπ {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) :
    RatLoc vals →+* K :=
  IsLocalization.lift (M := ratDenomSubmonoid vals) (g := ratEvalHom vals)
    (fun y ↦ isUnit_iff_ne_zero.mpr ((mem_ratDenomSubmonoid_iff vals).mp y.2))

theorem ratLiftι_def {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) :
    ratLiftι vals = IsLocalization.map (T := nonZeroDivisors (RatPoly n)) (FracPoly n)
      (RingHom.id (RatPoly n)) (fun _ hy ↦ ratDenomSubmonoid_le_nonZeroDivisors vals hy) := by
  rfl

theorem ratLiftπ_def {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) :
    ratLiftπ vals = IsLocalization.lift (M := ratDenomSubmonoid vals) (g := ratEvalHom vals)
      (fun y ↦ isUnit_iff_ne_zero.mpr ((mem_ratDenomSubmonoid_iff vals).mp y.2)) := by
  rfl

@[simp]
theorem ratLiftι_algebraMap {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) (p : RatPoly n) :
    ratLiftι vals (algebraMap (RatPoly n) (RatLoc vals) p) =
      algebraMap (RatPoly n) (FracPoly n) p := by
  rw [ratLiftι_def]
  exact IsLocalization.map_eq _ p

@[simp]
theorem ratLiftπ_algebraMap {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) (p : RatPoly n) :
    ratLiftπ vals (algebraMap (RatPoly n) (RatLoc vals) p) = ratEvalHom vals p := by
  rw [ratLiftπ_def]
  exact IsLocalization.lift_eq _ p

theorem ratLiftι_injective {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) :
    Function.Injective (ratLiftι vals) := by
  intro a b hab
  obtain ⟨⟨r₁, s₁⟩, h₁⟩ := IsLocalization.surj (ratDenomSubmonoid vals) a
  obtain ⟨⟨r₂, s₂⟩, h₂⟩ := IsLocalization.surj (ratDenomSubmonoid vals) b
  dsimp only at h₁ h₂
  have hmul_ι : ratLiftι vals (algebraMap (RatPoly n) (RatLoc vals) (r₁ * s₂.1)) =
      ratLiftι vals (algebraMap (RatPoly n) (RatLoc vals) (r₂ * s₁.1)) := by
    calc
      ratLiftι vals (algebraMap (RatPoly n) (RatLoc vals) (r₁ * s₂.1))
          = ratLiftι vals (a * algebraMap (RatPoly n) (RatLoc vals) s₁.1 *
              algebraMap (RatPoly n) (RatLoc vals) s₂.1) := by rw [map_mul, ← h₁]
      _ = ratLiftι vals a * ratLiftι vals (algebraMap (RatPoly n) (RatLoc vals) s₁.1) *
            ratLiftι vals (algebraMap (RatPoly n) (RatLoc vals) s₂.1) := by simp only [map_mul]
      _ = ratLiftι vals b * ratLiftι vals (algebraMap (RatPoly n) (RatLoc vals) s₂.1) *
            ratLiftι vals (algebraMap (RatPoly n) (RatLoc vals) s₁.1) := by rw [hab]; ring
      _ = ratLiftι vals (b * algebraMap (RatPoly n) (RatLoc vals) s₂.1 *
              algebraMap (RatPoly n) (RatLoc vals) s₁.1) := by simp only [map_mul]
      _ = ratLiftι vals (algebraMap (RatPoly n) (RatLoc vals) (r₂ * s₁.1)) := by
            rw [h₂, ← map_mul]
  have hpoly : r₁ * s₂.1 = r₂ * s₁.1 := by
    apply IsFractionRing.injective (RatPoly n) (FracPoly n)
    simpa [ratLiftι_algebraMap] using hmul_ι
  have hloc : a * (algebraMap (RatPoly n) (RatLoc vals) s₁.1 *
        algebraMap (RatPoly n) (RatLoc vals) s₂.1) =
      b * (algebraMap (RatPoly n) (RatLoc vals) s₁.1 *
        algebraMap (RatPoly n) (RatLoc vals) s₂.1) := by
    calc
      a * (algebraMap (RatPoly n) (RatLoc vals) s₁.1 *
          algebraMap (RatPoly n) (RatLoc vals) s₂.1)
          = (a * algebraMap (RatPoly n) (RatLoc vals) s₁.1) *
              algebraMap (RatPoly n) (RatLoc vals) s₂.1 := by ring
      _ = algebraMap (RatPoly n) (RatLoc vals) (r₁ * s₂.1) := by rw [h₁, ← map_mul]
      _ = algebraMap (RatPoly n) (RatLoc vals) (r₂ * s₁.1) := by rw [hpoly]
      _ = (b * algebraMap (RatPoly n) (RatLoc vals) s₂.1) *
            algebraMap (RatPoly n) (RatLoc vals) s₁.1 := by rw [map_mul, ← h₂]
      _ = b * (algebraMap (RatPoly n) (RatLoc vals) s₁.1 *
            algebraMap (RatPoly n) (RatLoc vals) s₂.1) := by ring
  have hs : IsUnit (algebraMap (RatPoly n) (RatLoc vals) (s₁ * s₂).1) :=
    IsLocalization.map_units (RatLoc vals) (s₁ * s₂)
  rw [Submonoid.coe_mul, map_mul] at hs
  exact hs.mul_right_cancel hloc

/-- Every element of `RatLoc vals` whose image in `K` is nonzero is a unit in `RatLoc vals`. -/
theorem isUnit_of_ratLiftπ_ne_zero {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K)
    {b : RatLoc vals} (hb : ratLiftπ vals b ≠ 0) : IsUnit b := by
  obtain ⟨z, hz⟩ := IsLocalization.surj (ratDenomSubmonoid vals) b
  rcases z with ⟨r, s⟩
  dsimp only at hz
  have hb_eq : b = algebraMap (RatPoly n) (RatLoc vals) r *
      (IsLocalization.mk' (RatLoc vals) 1 s) := by
    have hs := IsLocalization.mk'_spec' (RatLoc vals) (1 : RatPoly n) s
    calc
      b = b * 1 := (mul_one b).symm
      _ = b * algebraMap (RatPoly n) (RatLoc vals) 1 := by rw [map_one]
      _ = b * (algebraMap (RatPoly n) (RatLoc vals) s.1 *
            IsLocalization.mk' (RatLoc vals) 1 s) := by rw [← hs]
      _ = (b * algebraMap (RatPoly n) (RatLoc vals) s.1) *
            IsLocalization.mk' (RatLoc vals) 1 s := by ring
      _ = algebraMap (RatPoly n) (RatLoc vals) r *
            IsLocalization.mk' (RatLoc vals) 1 s := by rw [hz]
  have hr_ne : ratEvalHom vals r ≠ 0 := by
    intro hr0
    apply hb
    rw [hb_eq, map_mul, ratLiftπ_algebraMap, hr0, zero_mul]
  have hr_mem : r ∈ ratDenomSubmonoid vals := (mem_ratDenomSubmonoid_iff vals).mpr hr_ne
  refine isUnit_iff_exists_inv.mpr
    ⟨algebraMap (RatPoly n) (RatLoc vals) s.1 * IsLocalization.mk' (RatLoc vals) 1 ⟨r, hr_mem⟩, ?_⟩
  calc
    b * (algebraMap (RatPoly n) (RatLoc vals) s.1 *
        IsLocalization.mk' (RatLoc vals) 1 ⟨r, hr_mem⟩)
        = (b * algebraMap (RatPoly n) (RatLoc vals) s.1) *
            IsLocalization.mk' (RatLoc vals) 1 ⟨r, hr_mem⟩ := by rw [mul_assoc]
    _ = algebraMap (RatPoly n) (RatLoc vals) r *
          IsLocalization.mk' (RatLoc vals) 1 ⟨r, hr_mem⟩ := by rw [hz]
    _ = IsLocalization.mk' (RatLoc vals) 1 ⟨r, hr_mem⟩ *
          algebraMap (RatPoly n) (RatLoc vals) r := by rw [mul_comm]
    _ = 1 := by
      simp

/-- Safe division on `RatLoc vals` inverting units and defaulting to `0` otherwise. -/
noncomputable def ratDiv {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K)
    (a b : RatLoc vals) : RatLoc vals := by
  classical
  exact if h : IsUnit b then a * (h.unit⁻¹ : (RatLoc vals)ˣ) else 0

theorem ratDiv_def {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) (a b : RatLoc vals) :
    ratDiv vals a b =
      @dite (RatLoc vals) (IsUnit b) (Classical.propDecidable _)
        (fun h ↦ a * (h.unit⁻¹ : (RatLoc vals)ˣ)) (fun _ ↦ 0) := by
  rfl

theorem ratLiftι_ratDiv {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K)
    (a b : RatLoc vals) (hb : ratLiftπ vals b ≠ 0) :
    ratLiftι vals (ratDiv vals a b) = ratLiftι vals a / ratLiftι vals b := by
  classical
  have hu : IsUnit b := isUnit_of_ratLiftπ_ne_zero vals hb
  rw [ratDiv_def]
  simp only [hu, ↓reduceDIte, map_mul]
  have hinv : ratLiftι vals ((hu.unit⁻¹ : (RatLoc vals)ˣ) : RatLoc vals) =
      (ratLiftι vals b)⁻¹ := by
    have hmul : ratLiftι vals b *
        ratLiftι vals ((hu.unit⁻¹ : (RatLoc vals)ˣ) : RatLoc vals) = 1 := by
      rw [← map_mul]
      change ratLiftι vals ((hu.unit : RatLoc vals) * (hu.unit⁻¹ : (RatLoc vals)ˣ)) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    exact eq_inv_of_mul_eq_one_right hmul
  rw [hinv, div_eq_mul_inv]

theorem ratLiftπ_ratDiv {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K)
    (a b : RatLoc vals) (hb : ratLiftπ vals b ≠ 0) :
    ratLiftπ vals (ratDiv vals a b) = ratLiftπ vals a / ratLiftπ vals b := by
  classical
  have hu : IsUnit b := isUnit_of_ratLiftπ_ne_zero vals hb
  rw [ratDiv_def]
  simp only [hu, ↓reduceDIte, map_mul]
  have hmul : ratLiftπ vals b *
      ratLiftπ vals ((hu.unit⁻¹ : (RatLoc vals)ˣ) : RatLoc vals) = 1 := by
    rw [← map_mul]
    change ratLiftπ vals ((hu.unit : RatLoc vals) * (hu.unit⁻¹ : (RatLoc vals)ˣ)) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [eq_inv_of_mul_eq_one_right hmul, div_eq_mul_inv]

/-- Transfer an equality between elements of `RatLoc vals` from `FracPoly n` down to `K`. -/
theorem ratLiftπ_eq_of_ratLiftι_eq {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K)
    {a b : RatLoc vals} (h : ratLiftι vals a = ratLiftι vals b) :
    ratLiftπ vals a = ratLiftπ vals b :=
  congrArg (ratLiftπ vals) (ratLiftι_injective vals h)

end RatLift

end Papers.arxiv_2601_05565
