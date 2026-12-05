module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alison Gray, Pransu Patel, and Isaiah Young,
"The cycle C_9 does not admit uniform mixing", arXiv:2607.28345 (v1),
https://arxiv.org/abs/2607.28345. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.UniformMixing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Sabeti's Two-Dimensional Cyclic 9-Root Ideals and Symmetry Reduction

This module formalizes under standard Lean axioms the algebraic-geometric parameterization of
Sabeti's six two-dimensional cyclic $9$-root ideals $C_2^{9,1}, \dots, C_2^{9,6}$, their
conversion into order-$9$ Type-II first rows via prefix products, and the $C_9$ symmetry
reduction to two conjugate one-parameter families.

Specifically:
1. We define the primitive third root of unity $\omega = \exp(2\pi i / 3) \in \mathbb{C}$
   (`Complex.cubeRootUnity`) and establish its algebraic form $(-1 + \sqrt{3}\,i) / 2$, unit
   modulus, order-$3$ relations, and cyclotomic identity $1 + \omega + \omega^2 = 0$.
2. We define Sabeti's six two-dimensional ideals $C_2^{9,1}, \dots, C_2^{9,6}$ in
   $\mathbb{C}[x_1, \dots, x_9]$ (`MvPolynomial.sabetiIdeal`) on `Fin 9` and their affine zero
   loci (`MvPolynomial.InSabetiZeroLocus`).
3. We parameterize each zero locus by $(u, v) = (z_0, z_1) \in (\mathbb{C}^\times)^2$ via
   `Matrix.sabetiRootVec`, prove the exact zero-locus characterization
   `Matrix.inSabetiZeroLocus_iff_eq_sabetiRootVec` (showing nonvanishing $z_0 \neq 0$ and
   $z_1 \neq 0$ automatically from $z_0 z_1 z_2 = \rho \neq 0$), and verify that every solution
   satisfies Björck's cyclic $9$-root equations (`Matrix.isCyclicRoot_nine_sabetiRootVec`,
   `Matrix.isCyclicRoot_nine_of_inSabetiZeroLocus`).
4. Passing to Type-II first rows via `Matrix.cyclicRootFirstRow`, we establish the unified
   $(\rho, \sigma)$-parameterization `Matrix.sabetiGenFirstRow` with
   $\rho \in \{1, \omega, \omega^2\}$ and $\sigma \in \{\omega, \omega^2\}$, prove that
   row-circulant symmetry forces $\rho = 1$, $v = \sigma^2$, and one of two conjugate first-row
   shapes corresponding to $\sigma = \omega$ ($C_2^{9,6}$) and $\sigma = \omega^2$ ($C_2^{9,3}$),
   and prove the converse consecutive-ratio memberships
   (`Matrix.inSabetiZeroLocus_five_of_firstRow`, `Matrix.inSabetiZeroLocus_two_of_firstRow`).
5. We record concrete witnesses illustrating three minor statement discrepancies in the source
   manuscript (literal root-of-unity formulas, transposed Schur-inverse Hadamard product on
   non-symmetric cyclic-$9$-root Hadamard matrices, and the $\sigma = \omega^2$ symmetric branch
   from $C_2^{9,3}$).

## Main declarations

- **Primitive third root of unity**: `Complex.cubeRootUnity`, `Complex.cubeRootUnity_def`,
  `Complex.norm_cubeRootUnity`, `Complex.cubeRootUnity_ne_zero`, `Complex.cubeRootUnity_eq_alg`,
  `Complex.one_add_cubeRootUnity_add_sq`, `Complex.cubeRootUnity_pow_three`,
  `Complex.cubeRootUnity_ne_one`, `Complex.cubeRootUnity_sq_ne_one`,
  `Complex.cubeRootUnity_sq_ne_self`.
- **Sabeti's six two-dimensional cyclic 9-root ideals**: `MvPolynomial.sabetiGenerators`,
  `MvPolynomial.sabetiIdeal`, `MvPolynomial.sabetiIdeal_def`, `MvPolynomial.InSabetiZeroLocus`,
  `MvPolynomial.inSabetiZeroLocus_def`, `MvPolynomial.inSabetiZeroLocus_iff_generators`.
- **Explicit $(u, v)$-parameterization & cyclic 9-root verification**: `Matrix.sabetiRootVec`,
  `Matrix.sabetiRootVec_def`, `Matrix.inSabetiZeroLocus_iff_eq_sabetiRootVec`,
  `Matrix.isCyclicRoot_nine_sabetiRootVec`, `Matrix.isCyclicRoot_nine_of_inSabetiZeroLocus`.
- **Type-II first-row generalization & $C_9$ symmetry reduction**: `Matrix.sabetiGenFirstRow`,
  `Matrix.sabetiGenFirstRow_def`, `Matrix.exists_sabetiGenFirstRow_of_inSabetiZeroLocus`,
  `Matrix.rowCirculant_fin_nine_isSymm_iff`, `Matrix.sabetiGenFirstRow_eq_of_isSymm`,
  `Matrix.cyclicRootFirstRow_eq_of_inSabetiZeroLocus_of_isSymm`,
  `Matrix.inSabetiZeroLocus_five_of_firstRow`, `Matrix.inSabetiZeroLocus_two_of_firstRow`.
- **Concrete witnesses for statement discrepancies**: `Complex.literal_omega_pow_three_ne_one`,
  `Complex.literal_zeta_pow_six_ne_one`, `Complex.neg_cubeRootUnity_pow_nine_ne_one`,
  `Matrix.sabeti_c291_witness_isHadamard_and_not_hadamard_schurInv_transpose`,
  `Matrix.sabeti_c293_symmetric_witness`.

## Source correspondence

Corresponds to the cyclic $9$-root ideal parameterization, Type-II first-row table, and $C_9$
symmetry reduction in Section 2 (lines 157–255) of
`The_cycle_C9_does_not_admit_uniform_mixing.tex`
(`arXiv:2607.28345v1`).

-/

public section

namespace Papers.arxiv_2607_28345

open scoped Matrix BigOperators

/-! ### 1. Primitive Third Root of Unity `ω = exp(2πi / 3)` -/

namespace Complex

/-- The primitive third root of unity $\omega = \exp(2\pi i / 3) \in \mathbb{C}$. -/
noncomputable def cubeRootUnity : ℂ :=
  _root_.Complex.exp (2 * Real.pi * _root_.Complex.I / 3)

/-- Unfolding equation for `Complex.cubeRootUnity`. -/
theorem cubeRootUnity_def :
    cubeRootUnity = _root_.Complex.exp (2 * Real.pi * _root_.Complex.I / 3) := by rfl

/-- The primitive third root of unity `Complex.cubeRootUnity` has unit modulus. -/
@[simp, grind =]
theorem norm_cubeRootUnity : ‖cubeRootUnity‖ = 1 := by
  rw [cubeRootUnity_def,
    show 2 * (Real.pi : ℂ) * _root_.Complex.I / 3 =
        ((2 * Real.pi / 3 : ℝ) : ℂ) * _root_.Complex.I by
      push_cast; ring]
  exact _root_.Complex.norm_exp_ofReal_mul_I _

/-- The primitive third root of unity `Complex.cubeRootUnity` is nonzero. -/
theorem cubeRootUnity_ne_zero : cubeRootUnity ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_cubeRootUnity]; exact one_ne_zero)

/-- Algebraic radical formula $\omega = (-1 + \sqrt{3}\,i) / 2$ for `Complex.cubeRootUnity`. -/
theorem cubeRootUnity_eq_alg : cubeRootUnity = (-1 + ↑(Real.sqrt 3) * _root_.Complex.I) / 2 := by
  have harg : 2 * (Real.pi : ℂ) * _root_.Complex.I / 3 =
      ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * _root_.Complex.I := by push_cast; ring
  rw [cubeRootUnity_def, harg, _root_.Complex.exp_mul_I, ← _root_.Complex.ofReal_cos,
    ← _root_.Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast
  ring

private lemma sq_ofReal_sqrt_three : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

/-- Cyclotomic relation $1 + \omega + \omega^2 = 0$ for $\omega = \exp(2\pi i / 3)$. -/
theorem one_add_cubeRootUnity_add_sq : 1 + cubeRootUnity + cubeRootUnity ^ 2 = 0 := by
  rw [cubeRootUnity_eq_alg]
  have hcalc : 1 + (-1 + (Real.sqrt 3 : ℂ) * _root_.Complex.I) / 2 +
      ((-1 + (Real.sqrt 3 : ℂ) * _root_.Complex.I) / 2) ^ 2 =
      (3 + ((Real.sqrt 3 : ℂ)) ^ 2 * _root_.Complex.I ^ 2) / 4 := by ring
  rw [hcalc, sq_ofReal_sqrt_three, _root_.Complex.I_sq]
  norm_num

/-- Order-$3$ identity $\omega^3 = 1$ for `Complex.cubeRootUnity`. -/
theorem cubeRootUnity_pow_three : cubeRootUnity ^ 3 = 1 := by
  have hfac : cubeRootUnity ^ 3 - 1 =
      (cubeRootUnity - 1) * (1 + cubeRootUnity + cubeRootUnity ^ 2) := by ring
  rw [one_add_cubeRootUnity_add_sq, mul_zero] at hfac
  exact sub_eq_zero.mp hfac

/-- The primitive third root of unity $\omega$ is distinct from $1$. -/
theorem cubeRootUnity_ne_one : cubeRootUnity ≠ 1 := by
  intro h
  have him : cubeRootUnity.im = (1 : ℂ).im := congrArg _root_.Complex.im h
  rw [cubeRootUnity_eq_alg] at him
  simp only [_root_.Complex.add_im, _root_.Complex.neg_im, _root_.Complex.one_im, neg_zero,
    _root_.Complex.mul_im, _root_.Complex.ofReal_re, _root_.Complex.I_im, mul_one,
    _root_.Complex.ofReal_im, _root_.Complex.I_re, mul_zero, add_zero, zero_add,
    _root_.Complex.div_ofNat_im] at him
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The square $\omega^2$ of `Complex.cubeRootUnity` is distinct from $1$. -/
theorem cubeRootUnity_sq_ne_one : cubeRootUnity ^ 2 ≠ 1 := by
  intro h
  have h3 : cubeRootUnity ^ 3 = cubeRootUnity ^ 2 * cubeRootUnity := by ring
  rw [cubeRootUnity_pow_three, h, one_mul] at h3
  exact cubeRootUnity_ne_one h3.symm

/-- The distinctness $\omega^2 \neq \omega$ between the two primitive third roots of unity. -/
theorem cubeRootUnity_sq_ne_self : cubeRootUnity ^ 2 ≠ cubeRootUnity := by
  intro h
  have hsub : cubeRootUnity * (cubeRootUnity - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hsub with h0 | h1
  · exact cubeRootUnity_ne_zero h0
  · exact cubeRootUnity_ne_one (sub_eq_zero.mp h1)

/-- The literal expression $(-1 + 3i) / 2$ (without the radical $\sqrt{3}$) is not a third root of
unity. -/
theorem literal_omega_pow_three_ne_one : ((-1 + 3 * _root_.Complex.I) / 2 : ℂ) ^ 3 ≠ 1 := by
  intro h
  have him : (((-1 + 3 * _root_.Complex.I) / 2 : ℂ) ^ 3).im = (1 : ℂ).im :=
    congrArg _root_.Complex.im h
  simp [pow_three] at him
  norm_num at him

/-- The literal expression $(1 - 3i) / 2$ (without the radical $\sqrt{3}$) is not a sixth root of
unity. -/
theorem literal_zeta_pow_six_ne_one : ((1 - 3 * _root_.Complex.I) / 2 : ℂ) ^ 6 ≠ 1 := by
  intro h
  have him : (((1 - 3 * _root_.Complex.I) / 2 : ℂ) ^ 6).im = (1 : ℂ).im :=
    congrArg _root_.Complex.im h
  have h6 : (((1 - 3 * _root_.Complex.I) / 2 : ℂ) ^ 6) =
      ((((1 - 3 * _root_.Complex.I) / 2 : ℂ) ^ 3) ^ 2) := by ring
  rw [h6] at him
  simp [pow_three, sq] at him
  norm_num at him

/-- The primitive sixth root of unity $-\omega$ satisfies $(-\omega)^9 = -1 \neq 1$, so it is not a
ninth root of unity. -/
theorem neg_cubeRootUnity_pow_nine_ne_one : (-cubeRootUnity) ^ 9 ≠ 1 := by
  have h9 : (-cubeRootUnity) ^ 9 = -((cubeRootUnity ^ 3) ^ 3) := by ring
  rw [h9, cubeRootUnity_pow_three]
  norm_num

end Complex

/-! ### 2. Sabeti's Six Two-Dimensional Cyclic 9-Root Ideals -/

namespace MvPolynomial

open _root_.MvPolynomial (X C)

/-- The seven generating polynomials in $\mathbb{C}[x_0, \dots, x_8]$ (`Fin 9 → ℂ`, where `X 0`
corresponds to $x_1$ and `X 8` to $x_9$) for Sabeti's two-dimensional cyclic $9$-root ideals
$C_2^{9,1}, \dots, C_2^{9,6}$ indexed by `idx : Fin 6`. -/
noncomputable def sabetiGenerators (idx : Fin 6) : Set (_root_.MvPolynomial (Fin 9) ℂ) :=
  match idx with
  | 0 => {X 0 - C (Complex.cubeRootUnity ^ 2) * X 6, X 0 - C Complex.cubeRootUnity * X 3,
      X 1 - C (Complex.cubeRootUnity ^ 2) * X 7, X 1 - C Complex.cubeRootUnity * X 4,
      X 2 - C (Complex.cubeRootUnity ^ 2) * X 8, X 2 - C Complex.cubeRootUnity * X 5,
      X 0 * X 1 * X 2 - C Complex.cubeRootUnity}
  | 1 => {X 0 - C (Complex.cubeRootUnity ^ 2) * X 6, X 0 - C Complex.cubeRootUnity * X 3,
      X 1 - C (Complex.cubeRootUnity ^ 2) * X 7, X 1 - C Complex.cubeRootUnity * X 4,
      X 2 - C (Complex.cubeRootUnity ^ 2) * X 8, X 2 - C Complex.cubeRootUnity * X 5,
      X 0 * X 1 * X 2 - C (Complex.cubeRootUnity ^ 2)}
  | 2 => {X 0 - C (Complex.cubeRootUnity ^ 2) * X 6, X 0 - C Complex.cubeRootUnity * X 3,
      X 1 - C (Complex.cubeRootUnity ^ 2) * X 7, X 1 - C Complex.cubeRootUnity * X 4,
      X 2 - C (Complex.cubeRootUnity ^ 2) * X 8, X 2 - C Complex.cubeRootUnity * X 5,
      X 0 * X 1 * X 2 - C 1}
  | 3 => {X 0 - C Complex.cubeRootUnity * X 6, X 0 - C (Complex.cubeRootUnity ^ 2) * X 3,
      X 1 - C Complex.cubeRootUnity * X 7, X 1 - C (Complex.cubeRootUnity ^ 2) * X 4,
      X 2 - C Complex.cubeRootUnity * X 8, X 2 - C (Complex.cubeRootUnity ^ 2) * X 5,
      X 0 * X 1 * X 2 - C Complex.cubeRootUnity}
  | 4 => {X 0 - C Complex.cubeRootUnity * X 6, X 0 - C (Complex.cubeRootUnity ^ 2) * X 3,
      X 1 - C Complex.cubeRootUnity * X 7, X 1 - C (Complex.cubeRootUnity ^ 2) * X 4,
      X 2 - C Complex.cubeRootUnity * X 8, X 2 - C (Complex.cubeRootUnity ^ 2) * X 5,
      X 0 * X 1 * X 2 - C (Complex.cubeRootUnity ^ 2)}
  | 5 => {X 0 - C Complex.cubeRootUnity * X 6, X 0 - C (Complex.cubeRootUnity ^ 2) * X 3,
      X 1 - C Complex.cubeRootUnity * X 7, X 1 - C (Complex.cubeRootUnity ^ 2) * X 4,
      X 2 - C Complex.cubeRootUnity * X 8, X 2 - C (Complex.cubeRootUnity ^ 2) * X 5,
      X 0 * X 1 * X 2 - C 1}

@[simp, grind =] theorem sabetiGenerators_zero : sabetiGenerators 0 =
    {X 0 - C (Complex.cubeRootUnity ^ 2) * X 6, X 0 - C Complex.cubeRootUnity * X 3,
      X 1 - C (Complex.cubeRootUnity ^ 2) * X 7, X 1 - C Complex.cubeRootUnity * X 4,
      X 2 - C (Complex.cubeRootUnity ^ 2) * X 8, X 2 - C Complex.cubeRootUnity * X 5,
      X 0 * X 1 * X 2 - C Complex.cubeRootUnity} := by rfl
@[simp, grind =] theorem sabetiGenerators_one : sabetiGenerators 1 =
    {X 0 - C (Complex.cubeRootUnity ^ 2) * X 6, X 0 - C Complex.cubeRootUnity * X 3,
      X 1 - C (Complex.cubeRootUnity ^ 2) * X 7, X 1 - C Complex.cubeRootUnity * X 4,
      X 2 - C (Complex.cubeRootUnity ^ 2) * X 8, X 2 - C Complex.cubeRootUnity * X 5,
      X 0 * X 1 * X 2 - C (Complex.cubeRootUnity ^ 2)} := by rfl
@[simp, grind =] theorem sabetiGenerators_two : sabetiGenerators 2 =
    {X 0 - C (Complex.cubeRootUnity ^ 2) * X 6, X 0 - C Complex.cubeRootUnity * X 3,
      X 1 - C (Complex.cubeRootUnity ^ 2) * X 7, X 1 - C Complex.cubeRootUnity * X 4,
      X 2 - C (Complex.cubeRootUnity ^ 2) * X 8, X 2 - C Complex.cubeRootUnity * X 5,
      X 0 * X 1 * X 2 - C 1} := by rfl
@[simp, grind =] theorem sabetiGenerators_three : sabetiGenerators 3 =
    {X 0 - C Complex.cubeRootUnity * X 6, X 0 - C (Complex.cubeRootUnity ^ 2) * X 3,
      X 1 - C Complex.cubeRootUnity * X 7, X 1 - C (Complex.cubeRootUnity ^ 2) * X 4,
      X 2 - C Complex.cubeRootUnity * X 8, X 2 - C (Complex.cubeRootUnity ^ 2) * X 5,
      X 0 * X 1 * X 2 - C Complex.cubeRootUnity} := by rfl
@[simp, grind =] theorem sabetiGenerators_four : sabetiGenerators 4 =
    {X 0 - C Complex.cubeRootUnity * X 6, X 0 - C (Complex.cubeRootUnity ^ 2) * X 3,
      X 1 - C Complex.cubeRootUnity * X 7, X 1 - C (Complex.cubeRootUnity ^ 2) * X 4,
      X 2 - C Complex.cubeRootUnity * X 8, X 2 - C (Complex.cubeRootUnity ^ 2) * X 5,
      X 0 * X 1 * X 2 - C (Complex.cubeRootUnity ^ 2)} := by rfl
@[simp, grind =] theorem sabetiGenerators_five : sabetiGenerators 5 =
    {X 0 - C Complex.cubeRootUnity * X 6, X 0 - C (Complex.cubeRootUnity ^ 2) * X 3,
      X 1 - C Complex.cubeRootUnity * X 7, X 1 - C (Complex.cubeRootUnity ^ 2) * X 4,
      X 2 - C Complex.cubeRootUnity * X 8, X 2 - C (Complex.cubeRootUnity ^ 2) * X 5,
      X 0 * X 1 * X 2 - C 1} := by rfl

/-- Sabeti's six two-dimensional cyclic $9$-root ideals $C_2^{9,1}, \dots, C_2^{9,6}$ in
`MvPolynomial (Fin 9) ℂ`, indexed by `idx : Fin 6` (`idx = 0` corresponds to $C_2^{9,1}$, ...,
`idx = 5` corresponds to $C_2^{9,6}$). -/
noncomputable def sabetiIdeal (idx : Fin 6) : Ideal (_root_.MvPolynomial (Fin 9) ℂ) :=
  Ideal.span (sabetiGenerators idx)

/-- Unfolding equation for `MvPolynomial.sabetiIdeal`. -/
theorem sabetiIdeal_def (idx : Fin 6) : sabetiIdeal idx = Ideal.span (sabetiGenerators idx) := by
  rfl

/-- Affine zero-locus membership predicate $z \in V(C_2^{9,\mathrm{idx}+1}) \subseteq \mathbb{C}^9$:
every polynomial in `MvPolynomial.sabetiIdeal idx` vanishes at `z`. -/
def InSabetiZeroLocus (idx : Fin 6) (z : Fin 9 → ℂ) : Prop :=
  ∀ p ∈ sabetiIdeal idx, _root_.MvPolynomial.eval z p = 0

/-- Unfolding equation for `MvPolynomial.InSabetiZeroLocus`. -/
theorem inSabetiZeroLocus_def (idx : Fin 6) (z : Fin 9 → ℂ) :
    InSabetiZeroLocus idx z = ∀ p ∈ sabetiIdeal idx, _root_.MvPolynomial.eval z p = 0 := by rfl

/-- A tuple `z : Fin 9 → ℂ` lies in `InSabetiZeroLocus idx` if and only if `MvPolynomial.eval z`
vanishes on the seven generators in `sabetiGenerators idx`. -/
@[simp, grind =]
theorem inSabetiZeroLocus_iff_generators (idx : Fin 6) (z : Fin 9 → ℂ) :
    InSabetiZeroLocus idx z ↔ ∀ g ∈ sabetiGenerators idx, _root_.MvPolynomial.eval z g = 0 := by
  rw [inSabetiZeroLocus_def, sabetiIdeal_def]
  refine ⟨fun h g hg ↦ h g (Ideal.subset_span hg), fun h p hp ↦ ?_⟩
  induction hp using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

end MvPolynomial

/-! ### 3. Explicit `(u, v)` Parameterization and Björck Cyclic 9-Root Verification -/

namespace Matrix

private lemma vec9_zero {α : Type*} (a b c d e f g h i : α) :
    ![a, b, c, d, e, f, g, h, i] 0 = a := rfl
private lemma vec9_one {α : Type*} (a b c d e f g h i : α) :
    ![a, b, c, d, e, f, g, h, i] 1 = b := rfl
private lemma vec9_two {α : Type*} (a b c d e f g h i : α) :
    ![a, b, c, d, e, f, g, h, i] 2 = c := rfl
private lemma vec9_three {α : Type*} (a b c d e f g h i : α) :
    ![a, b, c, d, e, f, g, h, i] 3 = d := rfl
private lemma vec9_four {α : Type*} (a b c d e f g h i : α) :
    ![a, b, c, d, e, f, g, h, i] 4 = e := rfl
private lemma vec9_five {α : Type*} (a b c d e f g h i : α) :
    ![a, b, c, d, e, f, g, h, i] 5 = f := rfl
private lemma vec9_six {α : Type*} (a b c d e f g h i : α) :
    ![a, b, c, d, e, f, g, h, i] 6 = g := rfl
private lemma vec9_seven {α : Type*} (a b c d e f g h i : α) :
    ![a, b, c, d, e, f, g, h, i] 7 = h := rfl
private lemma vec9_eight {α : Type*} (a b c d e f g h i : α) :
    ![a, b, c, d, e, f, g, h, i] 8 = i := rfl

private lemma vec9_eq {α : Type*}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8) :
    ![a0, a1, a2, a3, a4, a5, a6, a7, a8] = ![b0, b1, b2, b3, b4, b5, b6, b7, b8] := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8; rfl

private lemma forall_fin_nine {P : Fin 9 → Prop} :
    (∀ i : Fin 9, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ i
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma fin_nine_ext {α : Type*} {f g : Fin 9 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5)
    (h6 : f 6 = g 6) (h7 : f 7 = g 7) (h8 : f 8 = g 8) : f = g :=
  funext (forall_fin_nine.mpr ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩)

private lemma forall_fin_six {P : Fin 6 → Prop} :
    (∀ idx : Fin 6, P idx) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3, h4, h5⟩ idx
  fin_cases idx
  exacts [h0, h1, h2, h3, h4, h5]

private lemma sum_fin_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ i : Fin 9, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 :=
  (Fin.sum_univ_castSucc f).trans (congrArg (· + f 8) (Fin.sum_univ_eight _))

private lemma prod_fin_nine {M : Type*} [CommMonoid M] (f : Fin 9 → M) :
    (∏ i : Fin 9, f i) = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 :=
  (Fin.prod_univ_castSucc f).trans (congrArg (· * f 8) (Fin.prod_univ_eight _))

/-- Explicit $(u, v)$-parameterization of the $9$-tuples solving Sabeti's ideal
$C_2^{9,\mathrm{idx}+1}$ (`idx : Fin 6`). -/
noncomputable def sabetiRootVec (idx : Fin 6) (u v : ℂ) : Fin 9 → ℂ :=
  match idx with
  | 0 => ![u, v, Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity ^ 2 * u,
      Complex.cubeRootUnity ^ 2 * v, 1 / (u * v), Complex.cubeRootUnity * u,
      Complex.cubeRootUnity * v, Complex.cubeRootUnity ^ 2 / (u * v)]
  | 1 => ![u, v, Complex.cubeRootUnity ^ 2 / (u * v), Complex.cubeRootUnity ^ 2 * u,
      Complex.cubeRootUnity ^ 2 * v, Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity * u,
      Complex.cubeRootUnity * v, 1 / (u * v)]
  | 2 => ![u, v, 1 / (u * v), Complex.cubeRootUnity ^ 2 * u, Complex.cubeRootUnity ^ 2 * v,
      Complex.cubeRootUnity ^ 2 / (u * v), Complex.cubeRootUnity * u, Complex.cubeRootUnity * v,
      Complex.cubeRootUnity / (u * v)]
  | 3 => ![u, v, Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity * u,
      Complex.cubeRootUnity * v, Complex.cubeRootUnity ^ 2 / (u * v),
      Complex.cubeRootUnity ^ 2 * u, Complex.cubeRootUnity ^ 2 * v, 1 / (u * v)]
  | 4 => ![u, v, Complex.cubeRootUnity ^ 2 / (u * v), Complex.cubeRootUnity * u,
      Complex.cubeRootUnity * v, 1 / (u * v), Complex.cubeRootUnity ^ 2 * u,
      Complex.cubeRootUnity ^ 2 * v, Complex.cubeRootUnity / (u * v)]
  | 5 => ![u, v, 1 / (u * v), Complex.cubeRootUnity * u, Complex.cubeRootUnity * v,
      Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity ^ 2 * u,
      Complex.cubeRootUnity ^ 2 * v, Complex.cubeRootUnity ^ 2 / (u * v)]

/-- Unfolding equation for `Matrix.sabetiRootVec`. -/
theorem sabetiRootVec_def (idx : Fin 6) (u v : ℂ) :
    sabetiRootVec idx u v =
      match idx with
      | 0 => ![u, v, Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity ^ 2 * u,
          Complex.cubeRootUnity ^ 2 * v, 1 / (u * v), Complex.cubeRootUnity * u,
          Complex.cubeRootUnity * v, Complex.cubeRootUnity ^ 2 / (u * v)]
      | 1 => ![u, v, Complex.cubeRootUnity ^ 2 / (u * v), Complex.cubeRootUnity ^ 2 * u,
          Complex.cubeRootUnity ^ 2 * v, Complex.cubeRootUnity / (u * v),
          Complex.cubeRootUnity * u, Complex.cubeRootUnity * v, 1 / (u * v)]
      | 2 => ![u, v, 1 / (u * v), Complex.cubeRootUnity ^ 2 * u, Complex.cubeRootUnity ^ 2 * v,
          Complex.cubeRootUnity ^ 2 / (u * v), Complex.cubeRootUnity * u,
          Complex.cubeRootUnity * v, Complex.cubeRootUnity / (u * v)]
      | 3 => ![u, v, Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity * u,
          Complex.cubeRootUnity * v, Complex.cubeRootUnity ^ 2 / (u * v),
          Complex.cubeRootUnity ^ 2 * u, Complex.cubeRootUnity ^ 2 * v, 1 / (u * v)]
      | 4 => ![u, v, Complex.cubeRootUnity ^ 2 / (u * v), Complex.cubeRootUnity * u,
          Complex.cubeRootUnity * v, 1 / (u * v), Complex.cubeRootUnity ^ 2 * u,
          Complex.cubeRootUnity ^ 2 * v, Complex.cubeRootUnity / (u * v)]
      | 5 => ![u, v, 1 / (u * v), Complex.cubeRootUnity * u, Complex.cubeRootUnity * v,
          Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity ^ 2 * u,
          Complex.cubeRootUnity ^ 2 * v, Complex.cubeRootUnity ^ 2 / (u * v)] := by rfl

@[simp, grind =] theorem sabetiRootVec_zero (u v : ℂ) : sabetiRootVec 0 u v =
    ![u, v, Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity ^ 2 * u,
      Complex.cubeRootUnity ^ 2 * v, 1 / (u * v), Complex.cubeRootUnity * u,
      Complex.cubeRootUnity * v, Complex.cubeRootUnity ^ 2 / (u * v)] := by rfl
@[simp, grind =] theorem sabetiRootVec_one (u v : ℂ) : sabetiRootVec 1 u v =
    ![u, v, Complex.cubeRootUnity ^ 2 / (u * v), Complex.cubeRootUnity ^ 2 * u,
      Complex.cubeRootUnity ^ 2 * v, Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity * u,
      Complex.cubeRootUnity * v, 1 / (u * v)] := by rfl
@[simp, grind =] theorem sabetiRootVec_two (u v : ℂ) : sabetiRootVec 2 u v =
    ![u, v, 1 / (u * v), Complex.cubeRootUnity ^ 2 * u, Complex.cubeRootUnity ^ 2 * v,
      Complex.cubeRootUnity ^ 2 / (u * v), Complex.cubeRootUnity * u, Complex.cubeRootUnity * v,
      Complex.cubeRootUnity / (u * v)] := by rfl
@[simp, grind =] theorem sabetiRootVec_three (u v : ℂ) : sabetiRootVec 3 u v =
    ![u, v, Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity * u,
      Complex.cubeRootUnity * v, Complex.cubeRootUnity ^ 2 / (u * v),
      Complex.cubeRootUnity ^ 2 * u, Complex.cubeRootUnity ^ 2 * v, 1 / (u * v)] := by rfl
@[simp, grind =] theorem sabetiRootVec_four (u v : ℂ) : sabetiRootVec 4 u v =
    ![u, v, Complex.cubeRootUnity ^ 2 / (u * v), Complex.cubeRootUnity * u,
      Complex.cubeRootUnity * v, 1 / (u * v), Complex.cubeRootUnity ^ 2 * u,
      Complex.cubeRootUnity ^ 2 * v, Complex.cubeRootUnity / (u * v)] := by rfl
@[simp, grind =] theorem sabetiRootVec_five (u v : ℂ) : sabetiRootVec 5 u v =
    ![u, v, 1 / (u * v), Complex.cubeRootUnity * u, Complex.cubeRootUnity * v,
      Complex.cubeRootUnity / (u * v), Complex.cubeRootUnity ^ 2 * u,
      Complex.cubeRootUnity ^ 2 * v, Complex.cubeRootUnity ^ 2 / (u * v)] := by rfl

private noncomputable def sabetiRho (idx : Fin 6) : ℂ :=
  match idx with | 0 | 3 => Complex.cubeRootUnity | 1 | 4 => Complex.cubeRootUnity ^ 2 | 2 | 5 => 1

private noncomputable def sabetiSigma (idx : Fin 6) : ℂ :=
  match idx with | 0 | 1 | 2 => Complex.cubeRootUnity ^ 2 | 3 | 4 | 5 => Complex.cubeRootUnity

private noncomputable def paramRootVec (ρ σ u v : ℂ) : Fin 9 → ℂ :=
  ![u, v, ρ / (u * v), σ * u, σ * v, σ * ρ / (u * v), σ ^ 2 * u, σ ^ 2 * v, σ ^ 2 * ρ / (u * v)]

private lemma cubeRootUnity_pow_four :
    Complex.cubeRootUnity ^ 4 = Complex.cubeRootUnity := by
  rw [show Complex.cubeRootUnity ^ 4 = Complex.cubeRootUnity ^ 3 * Complex.cubeRootUnity by ring,
    Complex.cubeRootUnity_pow_three, one_mul]

private lemma cubeRootUnity_sq_sq :
    (Complex.cubeRootUnity ^ 2) ^ 2 = Complex.cubeRootUnity := by
  rw [show (Complex.cubeRootUnity ^ 2) ^ 2 = Complex.cubeRootUnity ^ 4 by ring,
    cubeRootUnity_pow_four]

private lemma cubeRootUnity_sq_mul_self :
    Complex.cubeRootUnity ^ 2 * Complex.cubeRootUnity = 1 := by
  rw [show Complex.cubeRootUnity ^ 2 * Complex.cubeRootUnity = Complex.cubeRootUnity ^ 3 by ring,
    Complex.cubeRootUnity_pow_three]

private lemma cubeRootUnity_mul_sq :
    Complex.cubeRootUnity * Complex.cubeRootUnity ^ 2 = 1 := by
  rw [mul_comm, cubeRootUnity_sq_mul_self]

private lemma cubeRootUnity_sq_mul_sq :
    Complex.cubeRootUnity ^ 2 * Complex.cubeRootUnity ^ 2 = Complex.cubeRootUnity := by
  rw [← pow_add, cubeRootUnity_pow_four]

private lemma sabetiRho_mem :
    ∀ idx : Fin 6,
      sabetiRho idx ∈ ({1, Complex.cubeRootUnity, Complex.cubeRootUnity ^ 2} : Set ℂ) :=
  forall_fin_six.mpr ⟨by simp [sabetiRho], by simp [sabetiRho], by simp [sabetiRho],
    by simp [sabetiRho], by simp [sabetiRho], by simp [sabetiRho]⟩

private lemma sabetiRho_pow_three : ∀ idx : Fin 6, sabetiRho idx ^ 3 = 1 := by
  have hω3 := Complex.cubeRootUnity_pow_three
  have hω2_3 : (Complex.cubeRootUnity ^ 2) ^ 3 = 1 := by
    rw [show (Complex.cubeRootUnity ^ 2) ^ 3 = (Complex.cubeRootUnity ^ 3) ^ 2 by ring,
      hω3, one_pow]
  exact forall_fin_six.mpr ⟨hω3, hω2_3, one_pow 3, hω3, hω2_3, one_pow 3⟩

private lemma sabetiRho_ne_zero (idx : Fin 6) : sabetiRho idx ≠ 0 := fun h ↦ by
  have h3 := sabetiRho_pow_three idx; rw [h, zero_pow (by omega)] at h3; exact zero_ne_one h3

private lemma sabetiSigma_mem :
    ∀ idx : Fin 6, sabetiSigma idx ∈ ({Complex.cubeRootUnity, Complex.cubeRootUnity ^ 2} : Set ℂ) :=
  forall_fin_six.mpr ⟨by simp [sabetiSigma], by simp [sabetiSigma], by simp [sabetiSigma],
    by simp [sabetiSigma], by simp [sabetiSigma], by simp [sabetiSigma]⟩

private lemma sabetiSigma_pow_three : ∀ idx : Fin 6, sabetiSigma idx ^ 3 = 1 := by
  have hω3 := Complex.cubeRootUnity_pow_three
  have hω2_3 : (Complex.cubeRootUnity ^ 2) ^ 3 = 1 := by
    rw [show (Complex.cubeRootUnity ^ 2) ^ 3 = (Complex.cubeRootUnity ^ 3) ^ 2 by ring,
      hω3, one_pow]
  exact forall_fin_six.mpr ⟨hω2_3, hω2_3, hω2_3, hω3, hω3, hω3⟩

private lemma one_add_sabetiSigma_add_sq :
    ∀ idx : Fin 6, 1 + sabetiSigma idx + sabetiSigma idx ^ 2 = 0 := by
  have hω := Complex.one_add_cubeRootUnity_add_sq
  have hω2 : 1 + Complex.cubeRootUnity ^ 2 + (Complex.cubeRootUnity ^ 2) ^ 2 = 0 := by
    rw [cubeRootUnity_sq_sq]; linear_combination hω
  exact forall_fin_six.mpr ⟨hω2, hω2, hω2, hω, hω, hω⟩

private lemma sabetiRootVec_eq_paramRootVec (idx : Fin 6) (u v : ℂ) :
    sabetiRootVec idx u v = paramRootVec (sabetiRho idx) (sabetiSigma idx) u v := by
  revert idx
  refine forall_fin_six.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [sabetiRootVec, paramRootVec, sabetiRho, sabetiSigma]
  · exact vec9_eq rfl rfl rfl rfl rfl (by rw [cubeRootUnity_sq_mul_self])
      (by rw [cubeRootUnity_sq_sq]) (by rw [cubeRootUnity_sq_sq])
      (by rw [cubeRootUnity_sq_sq, sq])
  · exact vec9_eq rfl rfl rfl rfl rfl (by rw [cubeRootUnity_sq_mul_sq])
      (by rw [cubeRootUnity_sq_sq]) (by rw [cubeRootUnity_sq_sq])
      (by rw [cubeRootUnity_sq_sq, cubeRootUnity_mul_sq])
  · exact vec9_eq rfl rfl rfl rfl rfl (by rw [mul_one]) (by rw [cubeRootUnity_sq_sq])
      (by rw [cubeRootUnity_sq_sq]) (by rw [cubeRootUnity_sq_sq, mul_one])
  · exact vec9_eq rfl rfl rfl rfl rfl (by rw [sq]) rfl rfl (by rw [cubeRootUnity_sq_mul_self])
  · exact vec9_eq rfl rfl rfl rfl rfl (by rw [cubeRootUnity_mul_sq]) rfl rfl
      (by rw [cubeRootUnity_sq_mul_sq])
  · exact vec9_eq rfl rfl rfl rfl rfl (by rw [mul_one]) rfl rfl (by rw [mul_one])

private lemma inSabetiZeroLocus_iff_param_eqs (idx : Fin 6) (z : Fin 9 → ℂ) :
    MvPolynomial.InSabetiZeroLocus idx z ↔
      z 0 - sabetiSigma idx * z 6 = 0 ∧ z 0 - sabetiSigma idx ^ 2 * z 3 = 0 ∧
      z 1 - sabetiSigma idx * z 7 = 0 ∧ z 1 - sabetiSigma idx ^ 2 * z 4 = 0 ∧
      z 2 - sabetiSigma idx * z 8 = 0 ∧ z 2 - sabetiSigma idx ^ 2 * z 5 = 0 ∧
      z 0 * z 1 * z 2 - sabetiRho idx = 0 := by
  revert idx
  refine forall_fin_six.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sabetiRho, sabetiSigma, cubeRootUnity_sq_sq, Set.mem_insert_iff, forall_eq_or_imp]

private lemma param_eqs_iff_eq_paramRootVec {ρ σ : ℂ} (hρ : ρ ≠ 0) (hσ3 : σ ^ 3 = 1)
    (z : Fin 9 → ℂ) :
    (z 0 - σ * z 6 = 0 ∧ z 0 - σ ^ 2 * z 3 = 0 ∧
      z 1 - σ * z 7 = 0 ∧ z 1 - σ ^ 2 * z 4 = 0 ∧
      z 2 - σ * z 8 = 0 ∧ z 2 - σ ^ 2 * z 5 = 0 ∧
      z 0 * z 1 * z 2 - ρ = 0) ↔
      z 0 ≠ 0 ∧ z 1 ≠ 0 ∧ z = paramRootVec ρ σ (z 0) (z 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h06, h03, h17, h14, h28, h25, hprod⟩
    have hp : z 0 * z 1 * z 2 = ρ := sub_eq_zero.mp hprod
    have h012_ne : z 0 * z 1 * z 2 ≠ 0 := by rw [hp]; exact hρ
    have h01_ne : z 0 * z 1 ≠ 0 := left_ne_zero_of_mul h012_ne
    have hz2 : z 2 = ρ / (z 0 * z 1) := (eq_div_iff h01_ne).mpr (by linear_combination hp)
    have hz3 : z 3 = σ * z 0 := by linear_combination -z 3 * hσ3 - σ * h03
    have hz4 : z 4 = σ * z 1 := by linear_combination -z 4 * hσ3 - σ * h14
    have hz5 : z 5 = σ * ρ / (z 0 * z 1) := by
      rw [show z 5 = σ * z 2 by linear_combination -z 5 * hσ3 - σ * h25, hz2, mul_div_assoc]
    have hz6 : z 6 = σ ^ 2 * z 0 := by linear_combination -z 6 * hσ3 - σ ^ 2 * h06
    have hz7 : z 7 = σ ^ 2 * z 1 := by linear_combination -z 7 * hσ3 - σ ^ 2 * h17
    have hz8 : z 8 = σ ^ 2 * ρ / (z 0 * z 1) := by
      rw [show z 8 = σ ^ 2 * z 2 by linear_combination -z 8 * hσ3 - σ ^ 2 * h28, hz2, mul_div_assoc]
    exact ⟨left_ne_zero_of_mul h01_ne, right_ne_zero_of_mul h01_ne,
      fin_nine_ext rfl rfl hz2 hz3 hz4 hz5 hz6 hz7 hz8⟩
  · rintro ⟨hz0, hz1, hzeq⟩
    have h01_ne : z 0 * z 1 ≠ 0 := mul_ne_zero hz0 hz1
    have hz2 : z 2 = ρ / (z 0 * z 1) := (congrFun hzeq 2).trans (vec9_two _ _ _ _ _ _ _ _ _)
    have hz3 : z 3 = σ * z 0 := (congrFun hzeq 3).trans (vec9_three _ _ _ _ _ _ _ _ _)
    have hz4 : z 4 = σ * z 1 := (congrFun hzeq 4).trans (vec9_four _ _ _ _ _ _ _ _ _)
    have hz5 : z 5 = σ * ρ / (z 0 * z 1) := (congrFun hzeq 5).trans (vec9_five _ _ _ _ _ _ _ _ _)
    have hz6 : z 6 = σ ^ 2 * z 0 := (congrFun hzeq 6).trans (vec9_six _ _ _ _ _ _ _ _ _)
    have hz7 : z 7 = σ ^ 2 * z 1 := (congrFun hzeq 7).trans (vec9_seven _ _ _ _ _ _ _ _ _)
    have hz8 : z 8 = σ ^ 2 * ρ / (z 0 * z 1) :=
      (congrFun hzeq 8).trans (vec9_eight _ _ _ _ _ _ _ _ _)
    exact ⟨by rw [hz6]; linear_combination -z 0 * hσ3,
      by rw [hz3]; linear_combination -z 0 * hσ3,
      by rw [hz7]; linear_combination -z 1 * hσ3,
      by rw [hz4]; linear_combination -z 1 * hσ3,
      by rw [hz2, hz8, div_eq_mul_inv, div_eq_mul_inv]; linear_combination -ρ * (z 0 * z 1)⁻¹ * hσ3,
      by rw [hz2, hz5, div_eq_mul_inv, div_eq_mul_inv]; linear_combination -ρ * (z 0 * z 1)⁻¹ * hσ3,
      by rw [hz2, mul_div_cancel₀ _ h01_ne, sub_self]⟩

/-- Characterization of Sabeti's zero locus $V(C_2^{9,\mathrm{idx}+1})$: a tuple `z : Fin 9 → ℂ`
belongs to `MvPolynomial.InSabetiZeroLocus idx` if and only if $z_0 \neq 0$, $z_1 \neq 0$, and
$z = \mathrm{sabetiRootVec}\;\mathrm{idx}\;z_0\;z_1$. -/
theorem inSabetiZeroLocus_iff_eq_sabetiRootVec (idx : Fin 6) (z : Fin 9 → ℂ) :
    MvPolynomial.InSabetiZeroLocus idx z ↔
      z 0 ≠ 0 ∧ z 1 ≠ 0 ∧ z = sabetiRootVec idx (z 0) (z 1) := by
  rw [inSabetiZeroLocus_iff_param_eqs, sabetiRootVec_eq_paramRootVec]
  exact param_eqs_iff_eq_paramRootVec (sabetiRho_ne_zero idx) (sabetiSigma_pow_three idx) z

private lemma paramRootVec_add_three {ρ σ u v : ℂ} (hσ3 : σ ^ 3 = 1) :
    ∀ i : Fin 9, paramRootVec ρ σ u v (i + 3) = σ * paramRootVec ρ σ u v i := by
  refine forall_fin_nine.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [paramRootVec, Fin.reduceAdd, vec9_zero, vec9_one, vec9_two, vec9_three, vec9_four,
      vec9_five, vec9_six, vec9_seven, vec9_eight]
  exacts [mul_div_assoc σ ρ (u * v), by ring, by ring, by ring, by linear_combination -u * hσ3,
    by linear_combination -v * hσ3, by
      rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination -ρ * (u * v)⁻¹ * hσ3]

private def fin9OfNat (r : ℕ) : Fin 9 := ⟨r % 9, Nat.mod_lt _ (by omega)⟩

private lemma paramRootVec_range_prod_add_three {ρ σ u v : ℂ} (hσ3 : σ ^ 3 = 1) (k : ℕ)
    (i : Fin 9) :
    (∏ r ∈ Finset.range k, paramRootVec ρ σ u v (i + 3 + fin9OfNat r)) =
      σ ^ k * ∏ r ∈ Finset.range k, paramRootVec ρ σ u v (i + fin9OfNat r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
      show i + 3 + fin9OfNat k = (i + fin9OfNat k) + 3 by abel, paramRootVec_add_three hσ3]; ring

private lemma fin_nine_sum_split (f : Fin 9 → ℂ) :
    (∑ i : Fin 9, f i) =
      (f 0 + f 3 + f 6) + (f 1 + f 4 + f 7) + (f 2 + f 5 + f 8) := by
  rw [sum_fin_nine]; ring

private lemma isCyclicRoot_nine_paramRootVec {ρ σ u v : ℂ} (hρ3 : ρ ^ 3 = 1) (hσ3 : σ ^ 3 = 1)
    (hσsum : 1 + σ + σ ^ 2 = 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    _root_.Matrix.IsCyclicRoot 9 (paramRootVec ρ σ u v) := by
  rw [_root_.Matrix.isCyclicRoot_iff]
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  let z := paramRootVec ρ σ u v
  have hz_add : ∀ i : Fin 9, z (i + 3) = σ * z i := paramRootVec_add_three hσ3
  have hshift3 : ∀ i : Fin 9,
      z (i + 3) * z (i + 1 + 3) * z (i + 2 + 3) = z i * z (i + 1) * z (i + 2) := fun i ↦ by
    rw [hz_add i, hz_add (i + 1), hz_add (i + 2)]
    linear_combination z i * z (i + 1) * z (i + 2) * hσ3
  have hp0 : z 0 * z 1 * z 2 = ρ := by
    simp only [z, paramRootVec, vec9_zero, vec9_one, vec9_two]; exact mul_div_cancel₀ ρ huv
  have hp1 : z 1 * z 2 * z 3 = σ * ρ := by
    simp only [z, paramRootVec, vec9_one, vec9_two, vec9_three]
    rw [show v * (ρ / (u * v)) * (σ * u) = σ * ((u * v) * (ρ / (u * v))) by ring,
      mul_div_cancel₀ ρ huv]
  have hp2 : z 2 * z 3 * z 4 = σ ^ 2 * ρ := by
    simp only [z, paramRootVec, vec9_two, vec9_three, vec9_four]
    rw [show (ρ / (u * v)) * (σ * u) * (σ * v) = σ ^ 2 * ((u * v) * (ρ / (u * v))) by ring,
      mul_div_cancel₀ ρ huv]
  have h30 : z 3 * z 4 * z 5 = ρ := (hshift3 0).trans hp0
  refine ⟨by omega, fun k hk1 hk9 ↦ ?_, ?_⟩
  · have hmod_eq : ∀ (i : Fin 9) (r : ℕ),
        (⟨(i.val + r) % 9, Nat.mod_lt _ (Fin.pos i)⟩ : Fin 9) = i + fin9OfNat r := fun i r ↦ by
      ext; simp [fin9OfNat, Fin.val_add, Nat.add_mod_mod]
    simp_rw [hmod_eq]
    let P (m : ℕ) (i : Fin 9) : ℂ := ∏ r ∈ Finset.range m, z (i + fin9OfNat r)
    change ∑ i : Fin 9, P k i = 0
    have hP3 : ∀ i : Fin 9, P k (i + 3) = σ ^ k * P k i :=
      paramRootVec_range_prod_add_three hσ3 k
    have hfactor : (∑ i : Fin 9, P k i) =
        (1 + σ ^ k + (σ ^ k) ^ 2) * (P k 0 + P k 1 + P k 2) := by
      rw [fin_nine_sum_split (P k),
        show (3 : Fin 9) = 0 + 3 from rfl, show (6 : Fin 9) = 0 + 3 + 3 from rfl,
        show (4 : Fin 9) = 1 + 3 from rfl, show (7 : Fin 9) = 1 + 3 + 3 from rfl,
        show (5 : Fin 9) = 2 + 3 from rfl, show (8 : Fin 9) = 2 + 3 + 3 from rfl,
        hP3 (0 + 3), hP3 0, hP3 (1 + 3), hP3 1, hP3 (2 + 3), hP3 2]
      ring
    rw [hfactor]
    interval_cases k
    · rw [show 1 + σ ^ 1 + (σ ^ 1) ^ 2 = 0 by linear_combination hσsum, zero_mul]
    · rw [show 1 + σ ^ 2 + (σ ^ 2) ^ 2 = 0 by linear_combination hσsum + σ * hσ3, zero_mul]
    · have hsum3 : P 3 0 + P 3 1 + P 3 2 = 0 := by
        dsimp [P]; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        change z 0 * z 1 * z 2 + z 1 * z 2 * z 3 + z 2 * z 3 * z 4 = 0
        rw [hp0, hp1, hp2]; linear_combination ρ * hσsum
      rw [hsum3, mul_zero]
    · rw [show 1 + σ ^ 4 + (σ ^ 4) ^ 2 = 0 by
        linear_combination hσsum + (σ + σ ^ 2 + σ ^ 5) * hσ3, zero_mul]
    · rw [show 1 + σ ^ 5 + (σ ^ 5) ^ 2 = 0 by
        linear_combination hσsum + (σ ^ 2 + σ + σ ^ 4 + σ ^ 7) * hσ3, zero_mul]
    · have hsum6 : P 6 0 + P 6 1 + P 6 2 = 0 := by
        dsimp [P]; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        change z 0 * z 1 * z 2 * z 3 * z 4 * z 5 + z 1 * z 2 * z 3 * z 4 * z 5 * z 6 +
          z 2 * z 3 * z 4 * z 5 * z 6 * z 7 = 0
        have h31 : z 4 * z 5 * z 6 = σ * ρ := (hshift3 1).trans hp1
        have h32 : z 5 * z 6 * z 7 = σ ^ 2 * ρ := (hshift3 2).trans hp2
        linear_combination z 3 * z 4 * z 5 * hp0 + ρ * h30 +
          z 4 * z 5 * z 6 * hp1 + σ * ρ * h31 +
          z 5 * z 6 * z 7 * hp2 + σ ^ 2 * ρ * h32 +
          ρ ^ 2 * hσsum + ρ ^ 2 * σ * hσ3
      rw [hsum6, mul_zero]
    · rw [show 1 + σ ^ 7 + (σ ^ 7) ^ 2 = 0 by
        linear_combination hσsum + (σ + σ ^ 4 + σ ^ 2 + σ ^ 5 + σ ^ 8 + σ ^ 11) * hσ3, zero_mul]
    · rw [show 1 + σ ^ 8 + (σ ^ 8) ^ 2 = 0 by
        linear_combination hσsum + (σ ^ 2 + σ ^ 5 + σ + σ ^ 4 + σ ^ 7 + σ ^ 10 + σ ^ 13) * hσ3,
        zero_mul]
  · rw [prod_fin_nine]
    have h60 : z 6 * z 7 * z 8 = ρ := (hshift3 3).trans h30
    linear_combination z 3 * z 4 * z 5 * z 6 * z 7 * z 8 * hp0 + ρ * z 6 * z 7 * z 8 * h30 +
      ρ ^ 2 * h60 + hρ3

/-- Every parameterized tuple `sabetiRootVec idx u v` with $u \neq 0$ and $v \neq 0$ is a cyclic
$9$-root (`Matrix.IsCyclicRoot 9`). -/
theorem isCyclicRoot_nine_sabetiRootVec (idx : Fin 6) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    _root_.Matrix.IsCyclicRoot 9 (sabetiRootVec idx u v) := by
  rw [sabetiRootVec_eq_paramRootVec]
  exact isCyclicRoot_nine_paramRootVec (sabetiRho_pow_three idx) (sabetiSigma_pow_three idx)
    (one_add_sabetiSigma_add_sq idx) hu hv

/-- Every point `z` in Sabeti's zero locus `MvPolynomial.InSabetiZeroLocus idx` is a cyclic
$9$-root (`Matrix.IsCyclicRoot 9`). -/
theorem isCyclicRoot_nine_of_inSabetiZeroLocus {idx : Fin 6} {z : Fin 9 → ℂ}
    (hz : MvPolynomial.InSabetiZeroLocus idx z) : _root_.Matrix.IsCyclicRoot 9 z := by
  obtain ⟨hz0, hz1, hzeq⟩ := (inSabetiZeroLocus_iff_eq_sabetiRootVec idx z).mp hz
  rw [hzeq]
  exact isCyclicRoot_nine_sabetiRootVec idx hz0 hz1

/-! ### 4. Type-II First-Row Generalization and `C₉` Symmetry Reduction -/

/-- Unified $(\rho, \sigma)$-parameterization of the normalized Type-II first row
$[1, u, uv, \rho, \rho\sigma u, \rho\sigma^2 uv, \rho^2, \rho^2\sigma^2 u, \rho^2\sigma uv]$
associated to Sabeti's six two-dimensional cyclic $9$-root families. -/
def sabetiGenFirstRow (ρ σ u v : ℂ) : Fin 9 → ℂ :=
  ![1, u, u * v, ρ, ρ * σ * u, ρ * σ ^ 2 * u * v, ρ ^ 2, ρ ^ 2 * σ ^ 2 * u, ρ ^ 2 * σ * u * v]

/-- Unfolding equation for `Matrix.sabetiGenFirstRow`. -/
theorem sabetiGenFirstRow_def (ρ σ u v : ℂ) :
    sabetiGenFirstRow ρ σ u v =
      ![1, u, u * v, ρ, ρ * σ * u, ρ * σ ^ 2 * u * v, ρ ^ 2, ρ ^ 2 * σ ^ 2 * u,
        ρ ^ 2 * σ * u * v] := by rfl

@[simp, grind =] theorem sabetiGenFirstRow_zero (ρ σ u v : ℂ) :
    sabetiGenFirstRow ρ σ u v 0 = 1 := by rfl
@[simp, grind =] theorem sabetiGenFirstRow_one (ρ σ u v : ℂ) :
    sabetiGenFirstRow ρ σ u v 1 = u := by rfl
@[simp, grind =] theorem sabetiGenFirstRow_two (ρ σ u v : ℂ) :
    sabetiGenFirstRow ρ σ u v 2 = u * v := by rfl
@[simp, grind =] theorem sabetiGenFirstRow_three (ρ σ u v : ℂ) :
    sabetiGenFirstRow ρ σ u v 3 = ρ := by rfl
@[simp, grind =] theorem sabetiGenFirstRow_four (ρ σ u v : ℂ) :
    sabetiGenFirstRow ρ σ u v 4 = ρ * σ * u := by rfl
@[simp, grind =] theorem sabetiGenFirstRow_five (ρ σ u v : ℂ) :
    sabetiGenFirstRow ρ σ u v 5 = ρ * σ ^ 2 * u * v := by rfl
@[simp, grind =] theorem sabetiGenFirstRow_six (ρ σ u v : ℂ) :
    sabetiGenFirstRow ρ σ u v 6 = ρ ^ 2 := by rfl
@[simp, grind =] theorem sabetiGenFirstRow_seven (ρ σ u v : ℂ) :
    sabetiGenFirstRow ρ σ u v 7 = ρ ^ 2 * σ ^ 2 * u := by rfl
@[simp, grind =] theorem sabetiGenFirstRow_eight (ρ σ u v : ℂ) :
    sabetiGenFirstRow ρ σ u v 8 = ρ ^ 2 * σ * u * v := by rfl

private lemma cyclicRootFirstRow_paramRootVec {ρ σ u v : ℂ} (hσ3 : σ ^ 3 = 1) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    _root_.Matrix.cyclicRootFirstRow (paramRootVec ρ σ u v) = sabetiGenFirstRow ρ σ u v := by
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  let z := paramRootVec ρ σ u v
  have step {j : ℕ} (hj : j + 1 < 9) {c d : ℂ}
      (hprev : _root_.Matrix.cyclicRootFirstRow z ⟨j, Nat.lt_of_succ_lt hj⟩ = c)
      (hmul : c * z ⟨j, Nat.lt_of_succ_lt hj⟩ = d) :
      _root_.Matrix.cyclicRootFirstRow z ⟨j + 1, hj⟩ = d :=
    (_root_.Matrix.cyclicRootFirstRow_succ z hj).trans (by rw [hprev]; exact hmul)
  have hc0 : _root_.Matrix.cyclicRootFirstRow z 0 = 1 := _root_.Matrix.cyclicRootFirstRow_zero z
  have hc1 : Matrix.cyclicRootFirstRow z 1 = u :=
    step (by omega : 0 + 1 < 9) hc0 (by rw [one_mul]; exact vec9_zero _ _ _ _ _ _ _ _ _)
  have hc2 : Matrix.cyclicRootFirstRow z 2 = u * v :=
    step (by omega : 1 + 1 < 9) hc1 (congrArg (u * ·) (vec9_one _ _ _ _ _ _ _ _ _))
  have hc3 : Matrix.cyclicRootFirstRow z 3 = ρ :=
    step (by omega : 2 + 1 < 9) hc2
      ((congrArg ((u * v) * ·) (vec9_two _ _ _ _ _ _ _ _ _)).trans (mul_div_cancel₀ ρ huv))
  have hc4 : Matrix.cyclicRootFirstRow z 4 = ρ * σ * u :=
    step (by omega : 3 + 1 < 9) hc3
      ((congrArg (ρ * ·) (vec9_three _ _ _ _ _ _ _ _ _)).trans (by ring))
  have hc5 : Matrix.cyclicRootFirstRow z 5 = ρ * σ ^ 2 * u * v :=
    step (by omega : 4 + 1 < 9) hc4
      ((congrArg ((ρ * σ * u) * ·) (vec9_four _ _ _ _ _ _ _ _ _)).trans (by ring))
  have hc6 : Matrix.cyclicRootFirstRow z 6 = ρ ^ 2 :=
    step (by omega : 5 + 1 < 9) hc5
      ((congrArg ((ρ * σ ^ 2 * u * v) * ·) (vec9_five _ _ _ _ _ _ _ _ _)).trans (by
        rw [show ρ * σ ^ 2 * u * v * (σ * ρ / (u * v)) =
            ρ ^ 2 * σ ^ 3 * ((u * v) * (1 / (u * v))) by ring,
          hσ3, mul_one, mul_one_div_cancel huv, mul_one]))
  have hc7 : Matrix.cyclicRootFirstRow z 7 = ρ ^ 2 * σ ^ 2 * u :=
    step (by omega : 6 + 1 < 9) hc6
      ((congrArg (ρ ^ 2 * ·) (vec9_six _ _ _ _ _ _ _ _ _)).trans (by ring))
  have hc8 : Matrix.cyclicRootFirstRow z 8 = ρ ^ 2 * σ * u * v :=
    step (by omega : 7 + 1 < 9) hc7
      ((congrArg ((ρ ^ 2 * σ ^ 2 * u) * ·) (vec9_seven _ _ _ _ _ _ _ _ _)).trans
        (by linear_combination ρ ^ 2 * σ * u * v * hσ3))
  exact fin_nine_ext hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8

/-- For any `z` in Sabeti's zero locus `MvPolynomial.InSabetiZeroLocus idx`, its prefix-product
Type-II first row `Matrix.cyclicRootFirstRow z` has the form
`sabetiGenFirstRow ρ σ (z 0) (z 1)` for some $\rho \in \{1, \omega, \omega^2\}$ and
$\sigma \in \{\omega, \omega^2\}$, with $z_0 \neq 0$ and $z_1 \neq 0$. -/
theorem exists_sabetiGenFirstRow_of_inSabetiZeroLocus {idx : Fin 6} {z : Fin 9 → ℂ}
    (hz : MvPolynomial.InSabetiZeroLocus idx z) :
    ∃ ρ ∈ ({1, Complex.cubeRootUnity, Complex.cubeRootUnity ^ 2} : Set ℂ),
      ∃ σ ∈ ({Complex.cubeRootUnity, Complex.cubeRootUnity ^ 2} : Set ℂ),
        z 0 ≠ 0 ∧ z 1 ≠ 0 ∧
          _root_.Matrix.cyclicRootFirstRow z = sabetiGenFirstRow ρ σ (z 0) (z 1) := by
  obtain ⟨hz0, hz1, hzeq⟩ := (inSabetiZeroLocus_iff_eq_sabetiRootVec idx z).mp hz
  refine ⟨sabetiRho idx, sabetiRho_mem idx, sabetiSigma idx, sabetiSigma_mem idx, hz0, hz1, ?_⟩
  conv_lhs => rw [hzeq, sabetiRootVec_eq_paramRootVec]
  exact cyclicRootFirstRow_paramRootVec (sabetiSigma_pow_three idx) hz0 hz1

/-- On `Fin 9`, a row-circulant matrix `Matrix.rowCirculant a` is symmetric if and only if
$a_8 = a_1$, $a_7 = a_2$, $a_6 = a_3$, and $a_5 = a_4$. -/
theorem rowCirculant_fin_nine_isSymm_iff {R : Type*} {a : Fin 9 → R} :
    (_root_.Matrix.rowCirculant a).IsSymm ↔ a 8 = a 1 ∧ a 7 = a 2 ∧ a 6 = a 3 ∧ a 5 = a 4 := by
  rw [_root_.Matrix.rowCirculant_isSymm_iff, forall_fin_nine]
  change (a 0 = a 0 ∧ a 8 = a 1 ∧ a 7 = a 2 ∧ a 6 = a 3 ∧ a 5 = a 4 ∧
      a 4 = a 5 ∧ a 3 = a 6 ∧ a 2 = a 7 ∧ a 1 = a 8) ↔
    a 8 = a 1 ∧ a 7 = a 2 ∧ a 6 = a 3 ∧ a 5 = a 4
  exact ⟨fun ⟨_, h81, h72, h63, h54, _, _, _, _⟩ ↦ ⟨h81, h72, h63, h54⟩,
    fun ⟨h81, h72, h63, h54⟩ ↦ ⟨rfl, h81, h72, h63, h54, h54.symm, h63.symm, h72.symm, h81.symm⟩⟩

/-- **$C_9$ symmetry reduction for Sabeti's Type-II first rows**: if
$\rho \in \{1, \omega, \omega^2\}$, $\sigma \in \{\omega, \omega^2\}$, $u \neq 0$, and the
row-circulant matrix generated by `a := sabetiGenFirstRow ρ σ u v` is symmetric, then $\rho = 1$,
$v = \sigma^2$, and `a` equals either
$[1, u, \omega^2 u, 1, \omega u, \omega u, 1, \omega^2 u, u]$ (for $\sigma = \omega$) or
$[1, u, \omega u, 1, \omega^2 u, \omega^2 u, 1, \omega u, u]$ (for $\sigma = \omega^2$). -/
theorem sabetiGenFirstRow_eq_of_isSymm {ρ σ u v : ℂ}
    (hρ : ρ ∈ ({1, Complex.cubeRootUnity, Complex.cubeRootUnity ^ 2} : Set ℂ))
    (hσ : σ ∈ ({Complex.cubeRootUnity, Complex.cubeRootUnity ^ 2} : Set ℂ))
    (hu : u ≠ 0)
    (hsym : (_root_.Matrix.rowCirculant (sabetiGenFirstRow ρ σ u v)).IsSymm) :
    ρ = 1 ∧ v = σ ^ 2 ∧
      (sabetiGenFirstRow ρ σ u v =
          ![1, u, Complex.cubeRootUnity ^ 2 * u, 1, Complex.cubeRootUnity * u,
            Complex.cubeRootUnity * u, 1, Complex.cubeRootUnity ^ 2 * u, u] ∨
        sabetiGenFirstRow ρ σ u v =
          ![1, u, Complex.cubeRootUnity * u, 1, Complex.cubeRootUnity ^ 2 * u,
            Complex.cubeRootUnity ^ 2 * u, 1, Complex.cubeRootUnity * u, u]) := by
  obtain ⟨_, h72, h63, _⟩ := rowCirculant_fin_nine_isSymm_iff.mp hsym
  simp only [sabetiGenFirstRow_six, sabetiGenFirstRow_three] at h63
  simp only [sabetiGenFirstRow_seven, sabetiGenFirstRow_two] at h72
  have hρ1 : ρ = 1 := by
    rcases hρ with rfl | rfl | hρ_sq
    · rfl
    · exact absurd h63 Complex.cubeRootUnity_sq_ne_self
    · simp only [Set.mem_singleton_iff] at hρ_sq
      subst hρ_sq
      rw [cubeRootUnity_sq_sq] at h63
      exact absurd h63.symm Complex.cubeRootUnity_sq_ne_self
  subst hρ1
  have hv : v = σ ^ 2 := by
    have hmul : (v - σ ^ 2) * u = 0 := by linear_combination -h72
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hu)
  subst hv
  refine ⟨rfl, rfl, ?_⟩
  have h3 := Complex.cubeRootUnity_pow_three
  have h4 := cubeRootUnity_pow_four
  rcases hσ with rfl | hσ_sq
  · left
    rw [sabetiGenFirstRow_def]
    exact vec9_eq rfl rfl (by ring) rfl (by ring) (by linear_combination u * h4) (by ring)
      (by ring) (by linear_combination u * h3)
  · simp only [Set.mem_singleton_iff] at hσ_sq
    subst hσ_sq
    right
    rw [sabetiGenFirstRow_def]
    exact vec9_eq rfl rfl (by linear_combination u * h4) rfl (by ring)
      (by linear_combination u * Complex.cubeRootUnity ^ 2 * (Complex.cubeRootUnity ^ 3 + 1) * h3)
      (by ring) (by linear_combination u * h4)
      (by linear_combination u * Complex.cubeRootUnity ^ 3 * h3 + u * h3)

/-- Direct symmetry-reduction corollary for points `z` in Sabeti's zero locus whose prefix-product
row-circulant matrix is symmetric. -/
theorem cyclicRootFirstRow_eq_of_inSabetiZeroLocus_of_isSymm {idx : Fin 6} {z : Fin 9 → ℂ}
    (hz : MvPolynomial.InSabetiZeroLocus idx z)
    (hsym : (_root_.Matrix.rowCirculant (_root_.Matrix.cyclicRootFirstRow z)).IsSymm) :
    z 0 ≠ 0 ∧
      (_root_.Matrix.cyclicRootFirstRow z =
          ![1, z 0, Complex.cubeRootUnity ^ 2 * z 0, 1, Complex.cubeRootUnity * z 0,
            Complex.cubeRootUnity * z 0, 1, Complex.cubeRootUnity ^ 2 * z 0, z 0] ∨
        _root_.Matrix.cyclicRootFirstRow z =
          ![1, z 0, Complex.cubeRootUnity * z 0, 1, Complex.cubeRootUnity ^ 2 * z 0,
            Complex.cubeRootUnity ^ 2 * z 0, 1, Complex.cubeRootUnity * z 0, z 0]) := by
  obtain ⟨ρ, hρ, σ, hσ, hz0, _, hrow⟩ := exists_sabetiGenFirstRow_of_inSabetiZeroLocus hz
  rw [hrow] at hsym ⊢
  exact ⟨hz0, (sabetiGenFirstRow_eq_of_isSymm hρ hσ hz0 hsym).2.2⟩

/-- Converse ideal membership for the $\sigma = \omega$ symmetric branch: for any $u \neq 0$, the
consecutive ratios of $[1, u, \omega^2 u, 1, \omega u, \omega u, 1, \omega^2 u, u]$ lie in
Sabeti's sixth ideal $C_2^{9,6}$ (`idx = 5`). -/
theorem inSabetiZeroLocus_five_of_firstRow {u : ℂ} (hu : u ≠ 0) :
    MvPolynomial.InSabetiZeroLocus 5
      (_root_.Matrix.consecutiveRatio
        ![1, u, Complex.cubeRootUnity ^ 2 * u, 1, Complex.cubeRootUnity * u,
          Complex.cubeRootUnity * u, 1, Complex.cubeRootUnity ^ 2 * u, u]) := by
  have hω_ne : Complex.cubeRootUnity ≠ 0 := Complex.cubeRootUnity_ne_zero
  have hω2_ne : Complex.cubeRootUnity ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne
  have h3 := Complex.cubeRootUnity_pow_three
  have hratio :
      _root_.Matrix.consecutiveRatio
          ![1, u, Complex.cubeRootUnity ^ 2 * u, 1, Complex.cubeRootUnity * u,
            Complex.cubeRootUnity * u, 1, Complex.cubeRootUnity ^ 2 * u, u] =
        sabetiRootVec 5 u (Complex.cubeRootUnity ^ 2) := by
    refine fin_nine_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [_root_.Matrix.consecutiveRatio_apply, sabetiRootVec_five, Fin.reduceAdd, vec9_zero,
        vec9_one, vec9_two, vec9_three, vec9_four, vec9_five, vec9_six, vec9_seven, vec9_eight]
    exacts [div_one u, mul_div_cancel_right₀ _ hu, by rw [mul_comm], div_one _,
      by rw [div_self (mul_ne_zero hω_ne hu)]; linear_combination -h3,
      by rw [div_eq_div_iff (mul_ne_zero hω_ne hu) (mul_ne_zero hu hω2_ne)]; ring, div_one _,
      by rw [div_eq_iff (mul_ne_zero hω2_ne hu)]
         linear_combination -u * (Complex.cubeRootUnity ^ 3 + 1) * h3,
      by rw [div_eq_div_iff hu (mul_ne_zero hu hω2_ne)]; ring]
  rw [hratio, inSabetiZeroLocus_iff_eq_sabetiRootVec]
  exact ⟨hu, hω2_ne, rfl⟩

/-- Converse ideal membership for the $\sigma = \omega^2$ symmetric branch: for any $u \neq 0$, the
consecutive ratios of $[1, u, \omega u, 1, \omega^2 u, \omega^2 u, 1, \omega u, u]$ lie in
Sabeti's third ideal $C_2^{9,3}$ (`idx = 2`). -/
theorem inSabetiZeroLocus_two_of_firstRow {u : ℂ} (hu : u ≠ 0) :
    MvPolynomial.InSabetiZeroLocus 2
      (_root_.Matrix.consecutiveRatio
        ![1, u, Complex.cubeRootUnity * u, 1, Complex.cubeRootUnity ^ 2 * u,
          Complex.cubeRootUnity ^ 2 * u, 1, Complex.cubeRootUnity * u, u]) := by
  have hω_ne : Complex.cubeRootUnity ≠ 0 := Complex.cubeRootUnity_ne_zero
  have hω2_ne : Complex.cubeRootUnity ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne
  have h3 := Complex.cubeRootUnity_pow_three
  have hratio :
      _root_.Matrix.consecutiveRatio
          ![1, u, Complex.cubeRootUnity * u, 1, Complex.cubeRootUnity ^ 2 * u,
            Complex.cubeRootUnity ^ 2 * u, 1, Complex.cubeRootUnity * u, u] =
        sabetiRootVec 2 u Complex.cubeRootUnity := by
    refine fin_nine_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [_root_.Matrix.consecutiveRatio_apply, sabetiRootVec_two, Fin.reduceAdd, vec9_zero,
        vec9_one, vec9_two, vec9_three, vec9_four, vec9_five, vec9_six, vec9_seven, vec9_eight]
    exacts [div_one u, mul_div_cancel_right₀ _ hu, by rw [mul_comm], div_one _,
      by rw [div_self (mul_ne_zero hω2_ne hu)]; linear_combination -h3,
      by rw [div_eq_div_iff (mul_ne_zero hω2_ne hu) (mul_ne_zero hu hω_ne)]
         linear_combination -u * Complex.cubeRootUnity * h3,
      div_one _, by rw [div_eq_iff (mul_ne_zero hω_ne hu)]; linear_combination -u * h3,
      by rw [div_eq_div_iff hu (mul_ne_zero hu hω_ne)]; ring]
  rw [hratio, inSabetiZeroLocus_iff_eq_sabetiRootVec]
  exact ⟨hu, hω_ne, rfl⟩

/-! ### 5. Concrete Witnesses for Source Statement Discrepancies -/

/-- Concrete order-$9$ complex Hadamard and Type-II matrix from Sabeti's first ideal $C_2^{9,1}$
(`idx = 0`, $u = 1$, $v = \omega^2$) satisfying $W \odot W^{(-)} = J$ while refuting the transposed
Schur-inverse identity $W \odot W^{(-)T} = J$. -/
theorem sabeti_c291_witness_isHadamard_and_not_hadamard_schurInv_transpose :
    (_root_.Matrix.rowCirculant
      (_root_.Matrix.cyclicRootFirstRow
        (sabetiRootVec 0 1 (Complex.cubeRootUnity ^ 2)))).IsHadamard ∧
    (_root_.Matrix.rowCirculant
      (_root_.Matrix.cyclicRootFirstRow (sabetiRootVec 0 1 (Complex.cubeRootUnity ^ 2)))).IsTypeII ∧
    _root_.Matrix.rowCirculant
        (_root_.Matrix.cyclicRootFirstRow (sabetiRootVec 0 1 (Complex.cubeRootUnity ^ 2))) ⊙
      (_root_.Matrix.rowCirculant
        (_root_.Matrix.cyclicRootFirstRow
          (sabetiRootVec 0 1 (Complex.cubeRootUnity ^ 2)))).schurInv = _root_.Matrix.of 1 ∧
    _root_.Matrix.rowCirculant
        (_root_.Matrix.cyclicRootFirstRow (sabetiRootVec 0 1 (Complex.cubeRootUnity ^ 2))) ⊙
      (_root_.Matrix.rowCirculant
        (_root_.Matrix.cyclicRootFirstRow
          (sabetiRootVec 0 1 (Complex.cubeRootUnity ^ 2)))).schurInvᵀ ≠ _root_.Matrix.of 1 := by
  let W := _root_.Matrix.rowCirculant
    (_root_.Matrix.cyclicRootFirstRow (sabetiRootVec 0 1 (Complex.cubeRootUnity ^ 2)))
  change W.IsHadamard ∧ W.IsTypeII ∧
    W ⊙ W.schurInv = _root_.Matrix.of 1 ∧ W ⊙ W.schurInvᵀ ≠ _root_.Matrix.of 1
  have hω2_ne : Complex.cubeRootUnity ^ 2 ≠ 0 := pow_ne_zero 2 Complex.cubeRootUnity_ne_zero
  have hcyc : _root_.Matrix.IsCyclicRoot 9 (sabetiRootVec 0 1 (Complex.cubeRootUnity ^ 2)) :=
    isCyclicRoot_nine_sabetiRootVec 0 one_ne_zero hω2_ne
  have hnorm : ∀ i : Fin 9, ‖sabetiRootVec 0 1 (Complex.cubeRootUnity ^ 2) i‖ = 1 := by
    refine forall_fin_nine.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [vec9_two, vec9_three, vec9_four, vec9_five, vec9_six, vec9_seven, vec9_eight]
  have hHad : W.IsHadamard := hcyc.isHadamard_rowCirculant hnorm
  refine ⟨hHad, hHad.isTypeII, hHad.isTypeII.hadamard_schurInv, fun hEq ↦ ?_⟩
  have hrow : _root_.Matrix.cyclicRootFirstRow (sabetiRootVec 0 1 (Complex.cubeRootUnity ^ 2)) =
      sabetiGenFirstRow Complex.cubeRootUnity (Complex.cubeRootUnity ^ 2) 1
        (Complex.cubeRootUnity ^ 2) := by
    rw [sabetiRootVec_eq_paramRootVec]
    exact cyclicRootFirstRow_paramRootVec (sabetiSigma_pow_three 0) one_ne_zero hω2_ne
  have hentry := congrArg (fun M : _root_.Matrix (Fin 9) (Fin 9) ℂ ↦ M 0 2) hEq
  simp only [W, _root_.Matrix.hadamard_apply, _root_.Matrix.transpose_apply,
    _root_.Matrix.schurInv_apply, _root_.Matrix.rowCirculant_apply,
    hrow, Fin.reduceSub, sabetiGenFirstRow_two, sabetiGenFirstRow_seven, _root_.Matrix.of_apply,
    Pi.one_apply, one_mul] at hentry
  rw [show Complex.cubeRootUnity ^ 2 * (Complex.cubeRootUnity ^ 2) ^ 2 * 1 =
      (Complex.cubeRootUnity ^ 3) ^ 2 by ring,
    Complex.cubeRootUnity_pow_three, one_pow, inv_one, mul_one] at hentry
  exact Complex.cubeRootUnity_sq_ne_one hentry

/-- Concrete symmetric order-$9$ complex Hadamard matrix from Sabeti's third ideal $C_2^{9,3}$
(`idx = 2`, $u = 1$, $v = \omega$) witnessing the $\sigma = \omega^2 \neq \omega$ symmetric branch
of `sabetiGenFirstRow`. -/
theorem sabeti_c293_symmetric_witness :
    (_root_.Matrix.rowCirculant
      (_root_.Matrix.cyclicRootFirstRow (sabetiRootVec 2 1 Complex.cubeRootUnity))).IsHadamard ∧
    (_root_.Matrix.rowCirculant
      (_root_.Matrix.cyclicRootFirstRow (sabetiRootVec 2 1 Complex.cubeRootUnity))).IsSymm ∧
    _root_.Matrix.cyclicRootFirstRow (sabetiRootVec 2 1 Complex.cubeRootUnity) =
      sabetiGenFirstRow 1 (Complex.cubeRootUnity ^ 2) 1 Complex.cubeRootUnity ∧
    Complex.cubeRootUnity ^ 2 ≠ Complex.cubeRootUnity := by
  let a := _root_.Matrix.cyclicRootFirstRow (sabetiRootVec 2 1 Complex.cubeRootUnity)
  change (_root_.Matrix.rowCirculant a).IsHadamard ∧ (_root_.Matrix.rowCirculant a).IsSymm ∧
    a = sabetiGenFirstRow 1 (Complex.cubeRootUnity ^ 2) 1 Complex.cubeRootUnity ∧
    Complex.cubeRootUnity ^ 2 ≠ Complex.cubeRootUnity
  have hcyc : _root_.Matrix.IsCyclicRoot 9 (sabetiRootVec 2 1 Complex.cubeRootUnity) :=
    isCyclicRoot_nine_sabetiRootVec 2 one_ne_zero Complex.cubeRootUnity_ne_zero
  have hnorm : ∀ i : Fin 9, ‖sabetiRootVec 2 1 Complex.cubeRootUnity i‖ = 1 := by
    refine forall_fin_nine.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [vec9_two, vec9_three, vec9_four, vec9_five, vec9_six, vec9_seven, vec9_eight]
  have ha_eq : a = sabetiGenFirstRow 1 (Complex.cubeRootUnity ^ 2) 1 Complex.cubeRootUnity := by
    dsimp [a]; rw [sabetiRootVec_eq_paramRootVec]
    exact cyclicRootFirstRow_paramRootVec (sabetiSigma_pow_three 2) one_ne_zero
      Complex.cubeRootUnity_ne_zero
  have hsym : (_root_.Matrix.rowCirculant a).IsSymm := by
    rw [ha_eq, rowCirculant_fin_nine_isSymm_iff]
    simp only [sabetiGenFirstRow_eight, sabetiGenFirstRow_one, sabetiGenFirstRow_seven,
      sabetiGenFirstRow_two, sabetiGenFirstRow_six, sabetiGenFirstRow_three,
      sabetiGenFirstRow_five, sabetiGenFirstRow_four]
    exact ⟨by linear_combination Complex.cubeRootUnity_pow_three,
      by linear_combination cubeRootUnity_pow_four, by norm_num,
      by linear_combination Complex.cubeRootUnity * cubeRootUnity_pow_four⟩
  exact ⟨hcyc.isHadamard_rowCirculant hnorm, hsym, ha_eq, Complex.cubeRootUnity_sq_ne_self⟩

end Matrix

end Papers.arxiv_2607_28345
