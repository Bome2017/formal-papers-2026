module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wang, "Geometry of BPS Attractor,
   Hessian, and Spectral Flows", arXiv:2606.29190 (v3), https://arxiv.org/abs/2606.29190.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29190.Defs

import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace Papers.arxiv_2606_29190

/-!
# Completed Positive-Cone Quantum Torus and `m = 1` Pentagon (`arXiv:2606.29190v3`)

This module constructs the non-nilpotent completed positive-cone quantum torus algebra
`CompletedConeQT` over `ℂ` together with its four-dimensional bigraded quotient
`HeisenbergParamTrunc4C`, central-unit power and product lemmas, and the truncated `m = 1`
quantum pentagon identities from Sections 6.1, 6.2, and 7.1 of Qiang Wang, *Geometry of BPS
Attractor, Hessian, and Spectral Flows* (`arXiv:2606.29190v3`,
`main.tex`).

## Main declarations

* `HeisenbergParamTrunc4C`, `quantum_pentagon_m_eq_one_truncated`,
  `quantum_pentagon_inv_m_eq_one_truncated`: four-dimensional bigraded quotient algebra over `ℂ`
  and the truncated `m = 1` quantum pentagon identities.
* `heisenbergParam_unit_inv_of_c0_one`, `heisenbergParam_unit_zpow_of_c0_one`,
  `heisenbergParam_list_prod_of_c0_one`: inverses, integer powers, and finite ordered products of
  central units `1 + c₁₂ • e₁₂` in `HeisenbergParamTrunc4C t`.
* `CompletedConeQT`, `coneMonomial`, `coneMonomial_mul`, `coneMonomial_pow`,
  `coneMonomial_pow_ne_zero`, `coneTruncHom`, `sum_antidiagonal_zero_nat`,
  `sum_antidiagonal_one_nat`: formal bidegree series `ℕ × ℕ → ℂ` under twisted Cauchy
  convolution, non-nilpotent basis monomials `U_γ`, antidiagonal coefficient helpers, and the
  `ℂ`-algebra quotient onto bidegrees `{(0, 0), (1, 0), (0, 1), (1, 1)}`.

## Source correspondence

* Section 6.1 (`main.tex:231–236`), Section 6.2 (`main.tex:238–243`), & Section 7.1
  (`main.tex:306–315`): `CompletedConeQT`, `coneMonomial_mul`,
  `quantum_pentagon_m_eq_one_truncated`, `quantum_pentagon_inv_m_eq_one_truncated`.

## Formalization notes

Refutations of the literal `lem:local` claims (`|m| = 1` sign-free and `|m| > 1` finite mutation
sequence) and `lem:indstep` using `CompletedConeQT` are proved in `QuantumTorusRefutations`, while
the quadratic-refined all-orders `|m| = 1` repair is proved in `QuantumPentagon`.
-/

@[expose] public section

noncomputable section

open scoped Topology

section ParametricTruncatedAlgebra

/-- Four-dimensional bigraded quotient algebra `ℂ⟨1, e₁, e₂, e₁₂⟩` parameterized by `t : ℂ`, with
relations `e₁ * e₂ = t • e₁₂`, `e₂ * e₁ = t⁻¹ • e₁₂`, and vanishing products in higher total
bidegrees. -/
@[ext]
structure HeisenbergParamTrunc4C (t : ℂ) where
  /-- Component at bidegree `(0, 0)`. -/
  c0 : ℂ
  /-- Component at bidegree `(1, 0)`. -/
  c1 : ℂ
  /-- Component at bidegree `(0, 1)`. -/
  c2 : ℂ
  /-- Component at bidegree `(1, 1)`. -/
  c12 : ℂ

/-- First generator `e₁` at bidegree `(1, 0)` in `HeisenbergParamTrunc4C t`. -/
def heisenbergParamE1 (t : ℂ) : HeisenbergParamTrunc4C t := ⟨0, 1, 0, 0⟩

/-- Second generator `e₂` at bidegree `(0, 1)` in `HeisenbergParamTrunc4C t`. -/
def heisenbergParamE2 (t : ℂ) : HeisenbergParamTrunc4C t := ⟨0, 0, 1, 0⟩

/-- Central commutator generator `e₁₂` at bidegree `(1, 1)` in `HeisenbergParamTrunc4C t`. -/
def heisenbergParamE12 (t : ℂ) : HeisenbergParamTrunc4C t := ⟨0, 0, 0, 1⟩

@[simp] theorem heisenbergParamE1_c0 (t : ℂ) : (heisenbergParamE1 t).c0 = 0 := rfl
@[simp] theorem heisenbergParamE1_c1 (t : ℂ) : (heisenbergParamE1 t).c1 = 1 := rfl
@[simp] theorem heisenbergParamE1_c2 (t : ℂ) : (heisenbergParamE1 t).c2 = 0 := rfl
@[simp] theorem heisenbergParamE1_c12 (t : ℂ) : (heisenbergParamE1 t).c12 = 0 := rfl

@[simp] theorem heisenbergParamE2_c0 (t : ℂ) : (heisenbergParamE2 t).c0 = 0 := rfl
@[simp] theorem heisenbergParamE2_c1 (t : ℂ) : (heisenbergParamE2 t).c1 = 0 := rfl
@[simp] theorem heisenbergParamE2_c2 (t : ℂ) : (heisenbergParamE2 t).c2 = 1 := rfl
@[simp] theorem heisenbergParamE2_c12 (t : ℂ) : (heisenbergParamE2 t).c12 = 0 := rfl

@[simp] theorem heisenbergParamE12_c0 (t : ℂ) : (heisenbergParamE12 t).c0 = 0 := rfl
@[simp] theorem heisenbergParamE12_c1 (t : ℂ) : (heisenbergParamE12 t).c1 = 0 := rfl
@[simp] theorem heisenbergParamE12_c2 (t : ℂ) : (heisenbergParamE12 t).c2 = 0 := rfl
@[simp] theorem heisenbergParamE12_c12 (t : ℂ) : (heisenbergParamE12 t).c12 = 1 := rfl

instance (t : ℂ) : Zero (HeisenbergParamTrunc4C t) := ⟨⟨0, 0, 0, 0⟩⟩
instance (t : ℂ) : One (HeisenbergParamTrunc4C t) := ⟨⟨1, 0, 0, 0⟩⟩

instance (t : ℂ) : Add (HeisenbergParamTrunc4C t) :=
  ⟨fun x y ↦ ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c12 + y.c12⟩⟩

instance (t : ℂ) : Neg (HeisenbergParamTrunc4C t) :=
  ⟨fun x ↦ ⟨-x.c0, -x.c1, -x.c2, -x.c12⟩⟩

instance (t : ℂ) : Sub (HeisenbergParamTrunc4C t) :=
  ⟨fun x y ↦ ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c12 - y.c12⟩⟩

instance (t : ℂ) : Mul (HeisenbergParamTrunc4C t) :=
  ⟨fun x y ↦
    ⟨x.c0 * y.c0,
     x.c0 * y.c1 + x.c1 * y.c0,
     x.c0 * y.c2 + x.c2 * y.c0,
     x.c0 * y.c12 + x.c12 * y.c0 + x.c1 * y.c2 * t + x.c2 * y.c1 * t⁻¹⟩⟩

instance (t : ℂ) : SMul ℕ (HeisenbergParamTrunc4C t) :=
  ⟨fun n x ↦ ⟨(n : ℂ) * x.c0, (n : ℂ) * x.c1, (n : ℂ) * x.c2, (n : ℂ) * x.c12⟩⟩

instance (t : ℂ) : SMul ℤ (HeisenbergParamTrunc4C t) :=
  ⟨fun z x ↦ ⟨(z : ℂ) * x.c0, (z : ℂ) * x.c1, (z : ℂ) * x.c2, (z : ℂ) * x.c12⟩⟩

instance (t : ℂ) : SMul ℂ (HeisenbergParamTrunc4C t) :=
  ⟨fun r x ↦ ⟨r * x.c0, r * x.c1, r * x.c2, r * x.c12⟩⟩

instance (t : ℂ) : NatCast (HeisenbergParamTrunc4C t) := ⟨fun n ↦ ⟨n, 0, 0, 0⟩⟩
instance (t : ℂ) : IntCast (HeisenbergParamTrunc4C t) := ⟨fun z ↦ ⟨z, 0, 0, 0⟩⟩

@[simp] theorem zero_param_c0 (t : ℂ) : (0 : HeisenbergParamTrunc4C t).c0 = 0 := rfl
@[simp] theorem zero_param_c1 (t : ℂ) : (0 : HeisenbergParamTrunc4C t).c1 = 0 := rfl
@[simp] theorem zero_param_c2 (t : ℂ) : (0 : HeisenbergParamTrunc4C t).c2 = 0 := rfl
@[simp] theorem zero_param_c12 (t : ℂ) : (0 : HeisenbergParamTrunc4C t).c12 = 0 := rfl

@[simp] theorem one_param_c0 (t : ℂ) : (1 : HeisenbergParamTrunc4C t).c0 = 1 := rfl
@[simp] theorem one_param_c1 (t : ℂ) : (1 : HeisenbergParamTrunc4C t).c1 = 0 := rfl
@[simp] theorem one_param_c2 (t : ℂ) : (1 : HeisenbergParamTrunc4C t).c2 = 0 := rfl
@[simp] theorem one_param_c12 (t : ℂ) : (1 : HeisenbergParamTrunc4C t).c12 = 0 := rfl

@[simp] theorem add_param_c0 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_param_c1 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_param_c2 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem add_param_c12 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x + y).c12 = x.c12 + y.c12 := rfl

@[simp] theorem neg_param_c0 {t : ℂ} (x : HeisenbergParamTrunc4C t) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_param_c1 {t : ℂ} (x : HeisenbergParamTrunc4C t) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_param_c2 {t : ℂ} (x : HeisenbergParamTrunc4C t) : (-x).c2 = -x.c2 := rfl
@[simp] theorem neg_param_c12 {t : ℂ} (x : HeisenbergParamTrunc4C t) : (-x).c12 = -x.c12 := rfl

@[simp] theorem sub_param_c0 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] theorem sub_param_c1 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem sub_param_c2 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem sub_param_c12 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x - y).c12 = x.c12 - y.c12 := rfl

@[simp] theorem mul_param_c0 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] theorem mul_param_c1 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] theorem mul_param_c2 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x * y).c2 = x.c0 * y.c2 + x.c2 * y.c0 := rfl
@[simp] theorem mul_param_c12 {t : ℂ} (x y : HeisenbergParamTrunc4C t) :
    (x * y).c12 = x.c0 * y.c12 + x.c12 * y.c0 + x.c1 * y.c2 * t + x.c2 * y.c1 * t⁻¹ := rfl

@[simp] theorem smul_param_c0 {t : ℂ} (r : ℂ) (x : HeisenbergParamTrunc4C t) :
    (r • x).c0 = r * x.c0 := rfl
@[simp] theorem smul_param_c1 {t : ℂ} (r : ℂ) (x : HeisenbergParamTrunc4C t) :
    (r • x).c1 = r * x.c1 := rfl
@[simp] theorem smul_param_c2 {t : ℂ} (r : ℂ) (x : HeisenbergParamTrunc4C t) :
    (r • x).c2 = r * x.c2 := rfl
@[simp] theorem smul_param_c12 {t : ℂ} (r : ℂ) (x : HeisenbergParamTrunc4C t) :
    (r • x).c12 = r * x.c12 := rfl

@[simp] theorem nsmul_param_c0 {t : ℂ} (n : ℕ) (x : HeisenbergParamTrunc4C t) :
    (n • x).c0 = (n : ℂ) * x.c0 := rfl
@[simp] theorem nsmul_param_c1 {t : ℂ} (n : ℕ) (x : HeisenbergParamTrunc4C t) :
    (n • x).c1 = (n : ℂ) * x.c1 := rfl
@[simp] theorem nsmul_param_c2 {t : ℂ} (n : ℕ) (x : HeisenbergParamTrunc4C t) :
    (n • x).c2 = (n : ℂ) * x.c2 := rfl
@[simp] theorem nsmul_param_c12 {t : ℂ} (n : ℕ) (x : HeisenbergParamTrunc4C t) :
    (n • x).c12 = (n : ℂ) * x.c12 := rfl

@[simp] theorem zsmul_param_c0 {t : ℂ} (z : ℤ) (x : HeisenbergParamTrunc4C t) :
    (z • x).c0 = (z : ℂ) * x.c0 := rfl
@[simp] theorem zsmul_param_c1 {t : ℂ} (z : ℤ) (x : HeisenbergParamTrunc4C t) :
    (z • x).c1 = (z : ℂ) * x.c1 := rfl
@[simp] theorem zsmul_param_c2 {t : ℂ} (z : ℤ) (x : HeisenbergParamTrunc4C t) :
    (z • x).c2 = (z : ℂ) * x.c2 := rfl
@[simp] theorem zsmul_param_c12 {t : ℂ} (z : ℤ) (x : HeisenbergParamTrunc4C t) :
    (z • x).c12 = (z : ℂ) * x.c12 := rfl

@[simp] theorem natCast_param_c0 (t : ℂ) (n : ℕ) :
    (NatCast.natCast n : HeisenbergParamTrunc4C t).c0 = (n : ℂ) := rfl
@[simp] theorem natCast_param_c1 (t : ℂ) (n : ℕ) :
    (NatCast.natCast n : HeisenbergParamTrunc4C t).c1 = 0 := rfl
@[simp] theorem natCast_param_c2 (t : ℂ) (n : ℕ) :
    (NatCast.natCast n : HeisenbergParamTrunc4C t).c2 = 0 := rfl
@[simp] theorem natCast_param_c12 (t : ℂ) (n : ℕ) :
    (NatCast.natCast n : HeisenbergParamTrunc4C t).c12 = 0 := rfl

@[simp] theorem intCast_param_c0 (t : ℂ) (z : ℤ) :
    (IntCast.intCast z : HeisenbergParamTrunc4C t).c0 = (z : ℂ) := rfl
@[simp] theorem intCast_param_c1 (t : ℂ) (z : ℤ) :
    (IntCast.intCast z : HeisenbergParamTrunc4C t).c1 = 0 := rfl
@[simp] theorem intCast_param_c2 (t : ℂ) (z : ℤ) :
    (IntCast.intCast z : HeisenbergParamTrunc4C t).c2 = 0 := rfl
@[simp] theorem intCast_param_c12 (t : ℂ) (z : ℤ) :
    (IntCast.intCast z : HeisenbergParamTrunc4C t).c12 = 0 := rfl

instance (t : ℂ) : Ring (HeisenbergParamTrunc4C t) where
  add_assoc a b c := HeisenbergParamTrunc4C.ext
    (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc])
  zero_add a := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  add_zero a := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  nsmul n x := n • x
  nsmul_zero x := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  nsmul_succ n x := HeisenbergParamTrunc4C.ext
    (by
      simp only [nsmul_param_c0, add_param_c0]
      push_cast
      ring)
    (by
      simp only [nsmul_param_c1, add_param_c1]
      push_cast
      ring)
    (by
      simp only [nsmul_param_c2, add_param_c2]
      push_cast
      ring)
    (by
      simp only [nsmul_param_c12, add_param_c12]
      push_cast
      ring)
  sub_eq_add_neg a b := HeisenbergParamTrunc4C.ext
    (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])
    (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])
  zsmul z x := z • x
  zsmul_zero' x := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  zsmul_succ' n x := HeisenbergParamTrunc4C.ext
    (by
      simp only [zsmul_param_c0, add_param_c0]
      push_cast
      ring)
    (by
      simp only [zsmul_param_c1, add_param_c1]
      push_cast
      ring)
    (by
      simp only [zsmul_param_c2, add_param_c2]
      push_cast
      ring)
    (by
      simp only [zsmul_param_c12, add_param_c12]
      push_cast
      ring)
  zsmul_neg' n x := HeisenbergParamTrunc4C.ext
    (by
      simp only [zsmul_param_c0, neg_param_c0, Int.negSucc_eq]
      push_cast
      ring)
    (by
      simp only [zsmul_param_c1, neg_param_c1, Int.negSucc_eq]
      push_cast
      ring)
    (by
      simp only [zsmul_param_c2, neg_param_c2, Int.negSucc_eq]
      push_cast
      ring)
    (by
      simp only [zsmul_param_c12, neg_param_c12, Int.negSucc_eq]
      push_cast
      ring)
  neg_add_cancel a := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  add_comm a b := HeisenbergParamTrunc4C.ext
    (by simp [add_comm]) (by simp [add_comm]) (by simp [add_comm]) (by simp [add_comm])
  left_distrib a b c := HeisenbergParamTrunc4C.ext
    (by
      simp only [mul_param_c0, add_param_c0]
      ring)
    (by
      simp only [mul_param_c1, add_param_c0, add_param_c1]
      ring)
    (by
      simp only [mul_param_c2, add_param_c0, add_param_c2]
      ring)
    (by
      simp only [mul_param_c12, add_param_c0, add_param_c1, add_param_c2, add_param_c12]
      ring)
  right_distrib a b c := HeisenbergParamTrunc4C.ext
    (by
      simp only [mul_param_c0, add_param_c0]
      ring)
    (by
      simp only [mul_param_c1, add_param_c0, add_param_c1]
      ring)
    (by
      simp only [mul_param_c2, add_param_c0, add_param_c2]
      ring)
    (by
      simp only [mul_param_c12, add_param_c0, add_param_c1, add_param_c2, add_param_c12]
      ring)
  zero_mul a := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  mul_zero a := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  mul_assoc a b c := HeisenbergParamTrunc4C.ext
    (by
      simp only [mul_param_c0]
      ring)
    (by
      simp only [mul_param_c0, mul_param_c1]
      ring)
    (by
      simp only [mul_param_c0, mul_param_c2]
      ring)
    (by
      simp only [mul_param_c0, mul_param_c1, mul_param_c2, mul_param_c12]
      ring)
  one_mul a := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  mul_one a := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  natCast_zero := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  natCast_succ n := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  intCast_ofNat n := HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)
  intCast_negSucc n := HeisenbergParamTrunc4C.ext
    (by simp [Int.negSucc_eq]) (by simp) (by simp) (by simp)

/-- Scalar embedding `ℂ →+* HeisenbergParamTrunc4C t` sending `r ↦ r • 1`. -/
def heisenbergAlgebraMap (t : ℂ) : ℂ →+* HeisenbergParamTrunc4C t where
  toFun r := ⟨r, 0, 0, 0⟩
  map_one' := rfl
  map_mul' r s := HeisenbergParamTrunc4C.ext
    (by
      change r * s = r * s
      rfl)
    (by
      change (0 : ℂ) = r * 0 + 0 * s
      ring)
    (by
      change (0 : ℂ) = r * 0 + 0 * s
      ring)
    (by
      change (0 : ℂ) = r * 0 + 0 * s + 0 * 0 * t + 0 * 0 * t⁻¹
      ring)
  map_zero' := rfl
  map_add' r s := HeisenbergParamTrunc4C.ext
    rfl
    (by
      change (0 : ℂ) = 0 + 0
      ring)
    (by
      change (0 : ℂ) = 0 + 0
      ring)
    (by
      change (0 : ℂ) = 0 + 0
      ring)

@[simp] theorem heisenbergAlgebraMap_c0 (t r : ℂ) : (heisenbergAlgebraMap t r).c0 = r := rfl
@[simp] theorem heisenbergAlgebraMap_c1 (t r : ℂ) : (heisenbergAlgebraMap t r).c1 = 0 := rfl
@[simp] theorem heisenbergAlgebraMap_c2 (t r : ℂ) : (heisenbergAlgebraMap t r).c2 = 0 := rfl
@[simp] theorem heisenbergAlgebraMap_c12 (t r : ℂ) : (heisenbergAlgebraMap t r).c12 = 0 := rfl

instance (t : ℂ) : Algebra ℂ (HeisenbergParamTrunc4C t) where
  algebraMap := heisenbergAlgebraMap t
  commutes' r x := HeisenbergParamTrunc4C.ext
    (by
      simp only [mul_param_c0, heisenbergAlgebraMap_c0]
      ring)
    (by
      simp only [mul_param_c1, heisenbergAlgebraMap_c0, heisenbergAlgebraMap_c1]
      ring)
    (by
      simp only [mul_param_c2, heisenbergAlgebraMap_c0, heisenbergAlgebraMap_c2]
      ring)
    (by
      simp only [mul_param_c12, heisenbergAlgebraMap_c0, heisenbergAlgebraMap_c1,
        heisenbergAlgebraMap_c2, heisenbergAlgebraMap_c12]
      ring)
  smul_def' r x := HeisenbergParamTrunc4C.ext
    (by simp)
    (by
      simp only [smul_param_c1, mul_param_c1, heisenbergAlgebraMap_c0, heisenbergAlgebraMap_c1]
      ring)
    (by
      simp only [smul_param_c2, mul_param_c2, heisenbergAlgebraMap_c0, heisenbergAlgebraMap_c2]
      ring)
    (by
      simp only [smul_param_c12, mul_param_c12, heisenbergAlgebraMap_c0, heisenbergAlgebraMap_c1,
        heisenbergAlgebraMap_c2, heisenbergAlgebraMap_c12]
      ring)

/-- Truncated `m = 1` quantum pentagon identity in `HeisenbergParamTrunc4C qHalf` with
`e₁ * e₂ = qHalf • e₁₂`, `e₂ * e₁ = qHalf⁻¹ • e₁₂`, and `c₁ = qHalf / (1 - q)`:
`(1 + c₁ • e₂) * (1 + c₁ • e₁) = (1 + c₁ • e₁) * (1 + c₁ • e₁₂) * (1 + c₁ • e₂)`. -/
theorem quantum_pentagon_m_eq_one_truncated
    (q qHalf : ℂ) (hq_sq : qHalf ^ 2 = q) (hq_ne_zero : q ≠ 0) (hq_ne_one : q ≠ 1) :
    let c₁ : ℂ := qHalf / (1 - q)
    let e₁ : HeisenbergParamTrunc4C qHalf := heisenbergParamE1 qHalf
    let e₂ : HeisenbergParamTrunc4C qHalf := heisenbergParamE2 qHalf
    let e₁₂ : HeisenbergParamTrunc4C qHalf := heisenbergParamE12 qHalf
    (1 + c₁ • e₂) * (1 + c₁ • e₁) =
      (1 + c₁ • e₁) * (1 + c₁ • e₁₂) * (1 + c₁ • e₂) := by
  have hqHalf_ne : qHalf ≠ 0 := by
    intro h
    apply hq_ne_zero
    rw [← hq_sq, h]
    norm_num
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq_ne_one.symm
  refine HeisenbergParamTrunc4C.ext ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp only [mul_param_c0, mul_param_c1, mul_param_c2, mul_param_c12, add_param_c0,
      add_param_c1, add_param_c2, add_param_c12, smul_param_c0, smul_param_c1, smul_param_c2,
      smul_param_c12, one_param_c0, one_param_c1, one_param_c2, one_param_c12,
      heisenbergParamE1_c0, heisenbergParamE1_c1, heisenbergParamE1_c2, heisenbergParamE1_c12,
      heisenbergParamE2_c0, heisenbergParamE2_c1, heisenbergParamE2_c2, heisenbergParamE2_c12,
      heisenbergParamE12_c0, heisenbergParamE12_c1, heisenbergParamE12_c2, heisenbergParamE12_c12]
    field_simp [hqHalf_ne, h1q_ne]
    subst hq_sq
    ring

/-- Dual inverse form of the `m = 1` truncated quantum pentagon identity:
`(1 - c₁ • e₁) * (1 - c₁ • e₂) = (1 - c₁ • e₂) * (1 - c₁ • e₁₂) * (1 - c₁ • e₁)`. -/
theorem quantum_pentagon_inv_m_eq_one_truncated
    (q qHalf : ℂ) (hq_sq : qHalf ^ 2 = q) (hq_ne_zero : q ≠ 0) (hq_ne_one : q ≠ 1) :
    let c₁ : ℂ := qHalf / (1 - q)
    let e₁ : HeisenbergParamTrunc4C qHalf := heisenbergParamE1 qHalf
    let e₂ : HeisenbergParamTrunc4C qHalf := heisenbergParamE2 qHalf
    let e₁₂ : HeisenbergParamTrunc4C qHalf := heisenbergParamE12 qHalf
    (1 - c₁ • e₁) * (1 - c₁ • e₂) =
      (1 - c₁ • e₂) * (1 - c₁ • e₁₂) * (1 - c₁ • e₁) := by
  have hqHalf_ne : qHalf ≠ 0 := by
    intro h
    apply hq_ne_zero
    rw [← hq_sq, h]
    norm_num
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq_ne_one.symm
  refine HeisenbergParamTrunc4C.ext ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp only [mul_param_c0, mul_param_c1, mul_param_c2, mul_param_c12, sub_param_c0,
      sub_param_c1, sub_param_c2, sub_param_c12, smul_param_c0, smul_param_c1, smul_param_c2,
      smul_param_c12, one_param_c0, one_param_c1, one_param_c2, one_param_c12,
      heisenbergParamE1_c0, heisenbergParamE1_c1, heisenbergParamE1_c2, heisenbergParamE1_c12,
      heisenbergParamE2_c0, heisenbergParamE2_c1, heisenbergParamE2_c2, heisenbergParamE2_c12,
      heisenbergParamE12_c0, heisenbergParamE12_c1, heisenbergParamE12_c2, heisenbergParamE12_c12]
    field_simp [hqHalf_ne, h1q_ne]
    subst hq_sq
    ring

end ParametricTruncatedAlgebra

section CentralUnits

private theorem heisenbergParam_pow_of_c0_one {t : ℂ} (x : HeisenbergParamTrunc4C t)
    (h0 : x.c0 = 1) (h1 : x.c1 = 0) (h2 : x.c2 = 0) (n : ℕ) :
    (x ^ n).c0 = 1 ∧ (x ^ n).c1 = 0 ∧ (x ^ n).c2 = 0 ∧
      (x ^ n).c12 = (n : ℂ) * x.c12 := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rcases ih with ⟨hk0, hk1, hk2, hk12⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [pow_succ, hk0, h0]
    · simp [pow_succ, hk0, hk1, h0, h1]
    · simp [pow_succ, hk0, hk2, h0, h2]
    · simp only [pow_succ, mul_param_c12, hk0, hk1, hk2, hk12, h0, h1, h2]
      push_cast
      ring

/-- The inverse of a central unit `1 + c₁₂ • e₁₂` in `HeisenbergParamTrunc4C t` has components
`(1, 0, 0, -c₁₂)`. -/
theorem heisenbergParam_unit_inv_of_c0_one {t : ℂ} (u : (HeisenbergParamTrunc4C t)ˣ)
    (h0 : (u : HeisenbergParamTrunc4C t).c0 = 1)
    (h1 : (u : HeisenbergParamTrunc4C t).c1 = 0)
    (h2 : (u : HeisenbergParamTrunc4C t).c2 = 0) :
    (((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c0 = 1) ∧
    (((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c1 = 0) ∧
    (((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c2 = 0) ∧
    (((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c12 =
      -(u : HeisenbergParamTrunc4C t).c12) := by
  have hmul : (u : HeisenbergParamTrunc4C t) * ((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : _) = 1 :=
    u.mul_inv
  have hc0 : (((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c0) = 1 := by
    have h := congrArg HeisenbergParamTrunc4C.c0 hmul
    simp only [mul_param_c0, one_param_c0, h0, one_mul] at h
    exact h
  have hc1 : (((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c1) = 0 := by
    have h := congrArg HeisenbergParamTrunc4C.c1 hmul
    simp only [mul_param_c1, one_param_c1, h0, h1, one_mul, zero_mul, add_zero] at h
    exact h
  have hc2 : (((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c2) = 0 := by
    have h := congrArg HeisenbergParamTrunc4C.c2 hmul
    simp only [mul_param_c2, one_param_c2, h0, h2, one_mul, zero_mul, add_zero] at h
    exact h
  have hc12 :
      (((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c12) =
        -(u : HeisenbergParamTrunc4C t).c12 := by
    have h := congrArg HeisenbergParamTrunc4C.c12 hmul
    simp only [mul_param_c12, one_param_c12, h0, h1, h2, hc0, one_mul, mul_one, zero_mul,
      add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  exact ⟨hc0, hc1, hc2, hc12⟩

/-- Any integer power `u ^ z` of a central unit `u = 1 + c₁₂ • e₁₂` in `HeisenbergParamTrunc4C t`
has components `(1, 0, 0, z * c₁₂)`. -/
theorem heisenbergParam_unit_zpow_of_c0_one {t : ℂ} (u : (HeisenbergParamTrunc4C t)ˣ)
    (h0 : (u : HeisenbergParamTrunc4C t).c0 = 1)
    (h1 : (u : HeisenbergParamTrunc4C t).c1 = 0)
    (h2 : (u : HeisenbergParamTrunc4C t).c2 = 0) (z : ℤ) :
    (((u ^ z : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c0 = 1) ∧
    (((u ^ z : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c1 = 0) ∧
    (((u ^ z : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c2 = 0) ∧
    (((u ^ z : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t).c12 =
      (z : ℂ) * (u : HeisenbergParamTrunc4C t).c12) := by
  cases z with
  | ofNat n =>
    simpa only [zpow_natCast, Units.val_pow_eq_pow_val, Int.ofNat_eq_natCast, Int.cast_natCast]
      using heisenbergParam_pow_of_c0_one (u : HeisenbergParamTrunc4C t) h0 h1 h2 n
  | negSucc n =>
    rcases heisenbergParam_unit_inv_of_c0_one u h0 h1 h2 with ⟨hi0, hi1, hi2, hi12⟩
    have hpow := heisenbergParam_pow_of_c0_one
      ((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t) hi0 hi1 hi2 (n + 1)
    have hval :
        ((u ^ Int.negSucc n : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t) =
          (((u⁻¹ : (HeisenbergParamTrunc4C t)ˣ) : HeisenbergParamTrunc4C t)) ^ (n + 1) := by
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hval]
    refine ⟨hpow.1, hpow.2.1, hpow.2.2.1, ?_⟩
    rw [hpow.2.2.2, hi12, Int.negSucc_eq]
    push_cast
    ring

/-- The ordered product of a finite list of central elements `1 + c₁₂ • e₁₂` in
`HeisenbergParamTrunc4C t` has components `(1, 0, 0, ∑ c₁₂)`. -/
theorem heisenbergParam_list_prod_of_c0_one {t : ℂ} (l : List (HeisenbergParamTrunc4C t))
    (hl : ∀ x ∈ l, x.c0 = 1 ∧ x.c1 = 0 ∧ x.c2 = 0) :
    l.prod.c0 = 1 ∧ l.prod.c1 = 0 ∧ l.prod.c2 = 0 ∧
      l.prod.c12 = (l.map HeisenbergParamTrunc4C.c12).sum := by
  induction l with
  | nil =>
    simp
  | cons a tl ih =>
    rcases hl a List.mem_cons_self with ⟨ha0, ha1, ha2⟩
    rcases ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) with ⟨ht0, ht1, ht2, ht12⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [List.prod_cons, ha0, ht0]
    · simp [List.prod_cons, ha0, ha1, ht0, ht1]
    · simp [List.prod_cons, ha0, ha2, ht0, ht2]
    · simp only [List.prod_cons, List.map_cons, List.sum_cons, mul_param_c12,
        ha0, ha1, ha2, ht0, ht1, ht2, ht12]
      ring

end CentralUnits

section CompletedConeQuantumTorus

/-- Componentwise natural-number scaling `(k * γ.1, k * γ.2)` on bidegrees `ℕ × ℕ`. -/
def scaleBideg (k : ℕ) (γ : ℕ × ℕ) : ℕ × ℕ :=
  (k * γ.1, k * γ.2)

@[simp] theorem scaleBideg_apply (k : ℕ) (γ : ℕ × ℕ) :
    scaleBideg k γ = (k * γ.1, k * γ.2) := rfl

theorem scaleBideg_fst (k : ℕ) (γ : ℕ × ℕ) : (scaleBideg k γ).1 = k * γ.1 := rfl
theorem scaleBideg_snd (k : ℕ) (γ : ℕ × ℕ) : (scaleBideg k γ).2 = k * γ.2 := rfl

theorem scaleBideg_zero (γ : ℕ × ℕ) : scaleBideg 0 γ = (0, 0) :=
  Prod.ext (Nat.zero_mul _) (Nat.zero_mul _)

theorem sum_antidiagonal_zero_nat {α : Type*} [AddCommMonoid α] (g : ℕ × ℕ → α) :
    ∑ x ∈ Finset.antidiagonal 0, g x = g (0, 0) := by
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

theorem sum_antidiagonal_one_nat {α : Type*} [AddCommMonoid α] (g : ℕ × ℕ → α) :
    ∑ x ∈ Finset.antidiagonal 1, g x = g (0, 1) + g (1, 0) := by
  rw [Finset.Nat.sum_antidiagonal_succ, sum_antidiagonal_zero_nat]

private lemma sum_antidiagonal_assoc_1d {α : Type*} [AddCommMonoid α] (n : ℕ)
    (F : ℕ → ℕ → ℕ → α) :
    (∑ a ∈ Finset.antidiagonal n, ∑ c ∈ Finset.antidiagonal a.1, F c.1 c.2 a.2) =
      ∑ a ∈ Finset.antidiagonal n, ∑ c ∈ Finset.antidiagonal a.2, F a.1 c.1 c.2 := by
  induction n generalizing F with
  | zero =>
    simp
  | succ m ih =>
    simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, Finset.sum_add_distrib]
    rw [ih (fun i j k ↦ F (i + 1) j k), ← add_assoc]

/-- Skew-symmetric twisted phase factor `(qHalf)^{m (p₁.1 * p₂.2 - p₂.1 * p₁.2)}` on `ℕ × ℕ`. -/
def coneTwist (m : ℤ) (qHalf : ℂˣ) (p₁ p₂ : ℕ × ℕ) : ℂ :=
  ((qHalf ^ (m * ((p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ))) : ℂˣ) : ℂ)

theorem coneTwist_def (m : ℤ) (qHalf : ℂˣ) (p₁ p₂ : ℕ × ℕ) :
    coneTwist m qHalf p₁ p₂ =
      ((qHalf ^ (m * ((p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ))) : ℂˣ) : ℂ) := rfl

theorem coneTwist_zero_left (m : ℤ) (qHalf : ℂˣ) (p : ℕ × ℕ) :
    coneTwist m qHalf (0, 0) p = 1 := by
  simp [coneTwist_def]

theorem coneTwist_zero_right (m : ℤ) (qHalf : ℂˣ) (p : ℕ × ℕ) :
    coneTwist m qHalf p (0, 0) = 1 := by
  simp [coneTwist_def]

theorem coneTwist_scaleBideg (m : ℤ) (qHalf : ℂˣ) (γ : ℕ × ℕ) (k₁ k₂ : ℕ) :
    coneTwist m qHalf (scaleBideg k₁ γ) (scaleBideg k₂ γ) = 1 := by
  have hexp : m * (((k₁ : ℤ) * (γ.1 : ℤ)) * ((k₂ : ℤ) * (γ.2 : ℤ)) -
      ((k₂ : ℤ) * (γ.1 : ℤ)) * ((k₁ : ℤ) * (γ.2 : ℤ))) = 0 := by ring
  simp [coneTwist_def, hexp]

private lemma coneTwist_cocycle (m : ℤ) (qHalf : ℂˣ) (p₁ p₂ p₃ : ℕ × ℕ) :
    coneTwist m qHalf p₁ p₂ * coneTwist m qHalf (p₁.1 + p₂.1, p₁.2 + p₂.2) p₃ =
      coneTwist m qHalf p₁ (p₂.1 + p₃.1, p₂.2 + p₃.2) * coneTwist m qHalf p₂ p₃ := by
  simp only [coneTwist_def, ← Units.val_mul, ← zpow_add]
  congr 2
  push_cast
  ring

/-- Completed positive-cone quantum torus algebra over `ℂ` with pairing multiplier `m : ℤ` and
half-coupling `qHalf : ℂˣ`, consisting of all formal bidegree series `ℕ × ℕ → ℂ` under twisted
Cauchy convolution. -/
@[ext]
structure CompletedConeQT (m : ℤ) (qHalf : ℂˣ) where
  /-- Formal series coefficient at bidegree `p ∈ ℕ × ℕ`. -/
  coeff : ℕ × ℕ → ℂ

instance (m : ℤ) (qHalf : ℂˣ) : TopologicalSpace (CompletedConeQT m qHalf) :=
  TopologicalSpace.induced CompletedConeQT.coeff inferInstance

instance (m : ℤ) (qHalf : ℂˣ) : T2Space (CompletedConeQT m qHalf) :=
  Topology.IsEmbedding.t2Space
    (Topology.IsEmbedding.mk ⟨rfl⟩ fun _ _ h ↦ CompletedConeQT.ext h)

instance (m : ℤ) (qHalf : ℂˣ) : Zero (CompletedConeQT m qHalf) := ⟨⟨fun _ ↦ 0⟩⟩

instance (m : ℤ) (qHalf : ℂˣ) : One (CompletedConeQT m qHalf) :=
  ⟨⟨fun p ↦ if p = (0, 0) then 1 else 0⟩⟩

instance (m : ℤ) (qHalf : ℂˣ) : Add (CompletedConeQT m qHalf) :=
  ⟨fun f g ↦ ⟨fun p ↦ f.coeff p + g.coeff p⟩⟩

instance (m : ℤ) (qHalf : ℂˣ) : Neg (CompletedConeQT m qHalf) :=
  ⟨fun f ↦ ⟨fun p ↦ -f.coeff p⟩⟩

instance (m : ℤ) (qHalf : ℂˣ) : Sub (CompletedConeQT m qHalf) :=
  ⟨fun f g ↦ ⟨fun p ↦ f.coeff p - g.coeff p⟩⟩

instance (m : ℤ) (qHalf : ℂˣ) : SMul ℕ (CompletedConeQT m qHalf) :=
  ⟨fun n f ↦ ⟨fun p ↦ (n : ℂ) * f.coeff p⟩⟩

instance (m : ℤ) (qHalf : ℂˣ) : SMul ℤ (CompletedConeQT m qHalf) :=
  ⟨fun z f ↦ ⟨fun p ↦ (z : ℂ) * f.coeff p⟩⟩

instance (m : ℤ) (qHalf : ℂˣ) : SMul ℂ (CompletedConeQT m qHalf) :=
  ⟨fun c f ↦ ⟨fun p ↦ c * f.coeff p⟩⟩

instance (m : ℤ) (qHalf : ℂˣ) : NatCast (CompletedConeQT m qHalf) :=
  ⟨fun n ↦ ⟨fun p ↦ if p = (0, 0) then (n : ℂ) else 0⟩⟩

instance (m : ℤ) (qHalf : ℂˣ) : IntCast (CompletedConeQT m qHalf) :=
  ⟨fun z ↦ ⟨fun p ↦ if p = (0, 0) then (z : ℂ) else 0⟩⟩

instance (m : ℤ) (qHalf : ℂˣ) : Mul (CompletedConeQT m qHalf) :=
  ⟨fun f g ↦ ⟨fun p ↦
    ∑ a ∈ Finset.antidiagonal p.1, ∑ b ∈ Finset.antidiagonal p.2,
      coneTwist m qHalf (a.1, b.1) (a.2, b.2) * f.coeff (a.1, b.1) * g.coeff (a.2, b.2)⟩⟩

@[simp] theorem cone_zero_coeff (m : ℤ) (qHalf : ℂˣ) (p : ℕ × ℕ) :
    (0 : CompletedConeQT m qHalf).coeff p = 0 := rfl

@[simp] theorem cone_one_coeff (m : ℤ) (qHalf : ℂˣ) (p : ℕ × ℕ) :
    (1 : CompletedConeQT m qHalf).coeff p = if p = (0, 0) then 1 else 0 := rfl

@[simp] theorem cone_add_coeff {m : ℤ} {qHalf : ℂˣ} (f g : CompletedConeQT m qHalf) (p : ℕ × ℕ) :
    (f + g).coeff p = f.coeff p + g.coeff p := rfl

@[simp] theorem cone_neg_coeff {m : ℤ} {qHalf : ℂˣ} (f : CompletedConeQT m qHalf) (p : ℕ × ℕ) :
    (-f).coeff p = -f.coeff p := rfl

@[simp] theorem cone_sub_coeff {m : ℤ} {qHalf : ℂˣ} (f g : CompletedConeQT m qHalf) (p : ℕ × ℕ) :
    (f - g).coeff p = f.coeff p - g.coeff p := rfl

@[simp] theorem cone_smul_coeff {m : ℤ} {qHalf : ℂˣ} (c : ℂ) (f : CompletedConeQT m qHalf)
    (p : ℕ × ℕ) : (c • f).coeff p = c * f.coeff p := rfl

@[simp] theorem cone_nsmul_coeff {m : ℤ} {qHalf : ℂˣ} (n : ℕ) (f : CompletedConeQT m qHalf)
    (p : ℕ × ℕ) : (n • f).coeff p = (n : ℂ) * f.coeff p := rfl

@[simp] theorem cone_zsmul_coeff {m : ℤ} {qHalf : ℂˣ} (z : ℤ) (f : CompletedConeQT m qHalf)
    (p : ℕ × ℕ) : (z • f).coeff p = (z : ℂ) * f.coeff p := rfl

@[simp] theorem cone_natCast_coeff (m : ℤ) (qHalf : ℂˣ) (n : ℕ) (p : ℕ × ℕ) :
    (NatCast.natCast n : CompletedConeQT m qHalf).coeff p = if p = (0, 0) then (n : ℂ) else 0 := rfl

@[simp] theorem cone_intCast_coeff (m : ℤ) (qHalf : ℂˣ) (z : ℤ) (p : ℕ × ℕ) :
    (IntCast.intCast z : CompletedConeQT m qHalf).coeff p = if p = (0, 0) then (z : ℂ) else 0 := rfl

@[simp] theorem cone_mul_coeff {m : ℤ} {qHalf : ℂˣ} (f g : CompletedConeQT m qHalf) (p : ℕ × ℕ) :
    (f * g).coeff p =
      ∑ a ∈ Finset.antidiagonal p.1, ∑ b ∈ Finset.antidiagonal p.2,
        coneTwist m qHalf (a.1, b.1) (a.2, b.2) * f.coeff (a.1, b.1) * g.coeff (a.2, b.2) := rfl

instance (m : ℤ) (qHalf : ℂˣ) : Ring (CompletedConeQT m qHalf) where
  add_assoc f g h := CompletedConeQT.ext (funext fun _ ↦ by simp [add_assoc])
  zero_add f := CompletedConeQT.ext (funext fun _ ↦ by simp)
  add_zero f := CompletedConeQT.ext (funext fun _ ↦ by simp)
  nsmul n f := n • f
  nsmul_zero f := CompletedConeQT.ext (funext fun _ ↦ by simp)
  nsmul_succ n f := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_nsmul_coeff, cone_add_coeff]
    push_cast
    ring)
  sub_eq_add_neg f g := CompletedConeQT.ext (funext fun _ ↦ by simp [sub_eq_add_neg])
  zsmul z f := z • f
  zsmul_zero' f := CompletedConeQT.ext (funext fun _ ↦ by simp)
  zsmul_succ' n f := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_zsmul_coeff, cone_add_coeff]
    push_cast
    ring)
  zsmul_neg' n f := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_zsmul_coeff, cone_neg_coeff, Int.negSucc_eq]
    push_cast
    ring)
  neg_add_cancel f := CompletedConeQT.ext (funext fun _ ↦ by simp)
  add_comm f g := CompletedConeQT.ext (funext fun _ ↦ by simp [add_comm])
  left_distrib f g h := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_mul_coeff, cone_add_coeff]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring)
  right_distrib f g h := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_mul_coeff, cone_add_coeff]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring)
  zero_mul _ := CompletedConeQT.ext (funext fun _ ↦ by simp)
  mul_zero _ := CompletedConeQT.ext (funext fun _ ↦ by simp)
  mul_assoc f g h := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_mul_coeff]
    have lhs_eq :
        (∑ a ∈ Finset.antidiagonal p.1, ∑ b ∈ Finset.antidiagonal p.2,
          coneTwist m qHalf (a.1, b.1) (a.2, b.2) *
            (∑ c ∈ Finset.antidiagonal a.1, ∑ d ∈ Finset.antidiagonal b.1,
              coneTwist m qHalf (c.1, d.1) (c.2, d.2) * f.coeff (c.1, d.1) * g.coeff (c.2, d.2)) *
            h.coeff (a.2, b.2)) =
        ∑ a ∈ Finset.antidiagonal p.1, ∑ c ∈ Finset.antidiagonal a.1,
          ∑ b ∈ Finset.antidiagonal p.2, ∑ d ∈ Finset.antidiagonal b.1,
            (coneTwist m qHalf (c.1, d.1) (c.2, d.2) *
              coneTwist m qHalf (a.1, b.1) (a.2, b.2)) *
              (f.coeff (c.1, d.1) * g.coeff (c.2, d.2) * h.coeff (a.2, b.2)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hinner :
          (∑ b ∈ Finset.antidiagonal p.2,
            coneTwist m qHalf (a.1, b.1) (a.2, b.2) *
              (∑ c ∈ Finset.antidiagonal a.1, ∑ d ∈ Finset.antidiagonal b.1,
                coneTwist m qHalf (c.1, d.1) (c.2, d.2) * f.coeff (c.1, d.1) *
                  g.coeff (c.2, d.2)) *
              h.coeff (a.2, b.2)) =
          ∑ b ∈ Finset.antidiagonal p.2, ∑ c ∈ Finset.antidiagonal a.1,
            ∑ d ∈ Finset.antidiagonal b.1,
              (coneTwist m qHalf (c.1, d.1) (c.2, d.2) *
                coneTwist m qHalf (a.1, b.1) (a.2, b.2)) *
                (f.coeff (c.1, d.1) * g.coeff (c.2, d.2) * h.coeff (a.2, b.2)) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
      rw [hinner, Finset.sum_comm]
    have rhs_eq :
        (∑ a ∈ Finset.antidiagonal p.1, ∑ b ∈ Finset.antidiagonal p.2,
          coneTwist m qHalf (a.1, b.1) (a.2, b.2) * f.coeff (a.1, b.1) *
            (∑ c ∈ Finset.antidiagonal a.2, ∑ d ∈ Finset.antidiagonal b.2,
              coneTwist m qHalf (c.1, d.1) (c.2, d.2) * g.coeff (c.1, d.1) *
                h.coeff (c.2, d.2))) =
        ∑ a ∈ Finset.antidiagonal p.1, ∑ c ∈ Finset.antidiagonal a.2,
          ∑ b ∈ Finset.antidiagonal p.2, ∑ d ∈ Finset.antidiagonal b.2,
            (coneTwist m qHalf (a.1, b.1) (a.2, b.2) *
              coneTwist m qHalf (c.1, d.1) (c.2, d.2)) *
              (f.coeff (a.1, b.1) * g.coeff (c.1, d.1) * h.coeff (c.2, d.2)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hinner :
          (∑ b ∈ Finset.antidiagonal p.2,
            coneTwist m qHalf (a.1, b.1) (a.2, b.2) * f.coeff (a.1, b.1) *
              (∑ c ∈ Finset.antidiagonal a.2, ∑ d ∈ Finset.antidiagonal b.2,
                coneTwist m qHalf (c.1, d.1) (c.2, d.2) * g.coeff (c.1, d.1) *
                  h.coeff (c.2, d.2))) =
          ∑ b ∈ Finset.antidiagonal p.2, ∑ c ∈ Finset.antidiagonal a.2,
            ∑ d ∈ Finset.antidiagonal b.2,
              (coneTwist m qHalf (a.1, b.1) (a.2, b.2) *
                coneTwist m qHalf (c.1, d.1) (c.2, d.2)) *
                (f.coeff (a.1, b.1) * g.coeff (c.1, d.1) * h.coeff (c.2, d.2)) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
      rw [hinner, Finset.sum_comm]
    rw [lhs_eq, rhs_eq]
    have step1 :
        (∑ a ∈ Finset.antidiagonal p.1, ∑ c ∈ Finset.antidiagonal a.1,
          ∑ b ∈ Finset.antidiagonal p.2, ∑ d ∈ Finset.antidiagonal b.1,
            (coneTwist m qHalf (c.1, d.1) (c.2, d.2) *
              coneTwist m qHalf (a.1, b.1) (a.2, b.2)) *
              (f.coeff (c.1, d.1) * g.coeff (c.2, d.2) * h.coeff (a.2, b.2))) =
        ∑ a ∈ Finset.antidiagonal p.1, ∑ c ∈ Finset.antidiagonal a.1,
          ∑ b ∈ Finset.antidiagonal p.2, ∑ d ∈ Finset.antidiagonal b.1,
            (coneTwist m qHalf (c.1, d.1) (c.2, d.2) *
              coneTwist m qHalf (c.1 + c.2, d.1 + d.2) (a.2, b.2)) *
              (f.coeff (c.1, d.1) * g.coeff (c.2, d.2) * h.coeff (a.2, b.2)) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c hc ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hc, ← Finset.mem_antidiagonal.mp hd]
    rw [step1, sum_antidiagonal_assoc_1d p.1 (fun i₁ i₂ i₃ ↦
      ∑ b ∈ Finset.antidiagonal p.2, ∑ d ∈ Finset.antidiagonal b.1,
        (coneTwist m qHalf (i₁, d.1) (i₂, d.2) *
          coneTwist m qHalf (i₁ + i₂, d.1 + d.2) (i₃, b.2)) *
          (f.coeff (i₁, d.1) * g.coeff (i₂, d.2) * h.coeff (i₃, b.2)))]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    rw [sum_antidiagonal_assoc_1d p.2 (fun j₁ j₂ j₃ ↦
      (coneTwist m qHalf (a.1, j₁) (c.1, j₂) *
        coneTwist m qHalf (a.1 + c.1, j₁ + j₂) (c.2, j₃)) *
        (f.coeff (a.1, j₁) * g.coeff (c.1, j₂) * h.coeff (c.2, j₃)))]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    rw [coneTwist_cocycle, Finset.mem_antidiagonal.mp hc, Finset.mem_antidiagonal.mp hd])
  one_mul f := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_mul_coeff, cone_one_coeff]
    rw [Finset.sum_eq_single (0, p.1) ?_ ?_]
    · rw [Finset.sum_eq_single (0, p.2) ?_ ?_]
      · simp [coneTwist_zero_left]
      · intro b hb hne
        have hb0 : b.1 ≠ 0 := by
          intro h0
          apply hne
          have hsum := Finset.mem_antidiagonal.mp hb
          exact Prod.ext h0 (by omega)
        simp [hb0]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add p.2)) hnot
    · intro a ha hne
      have ha0 : a.1 ≠ 0 := by
        intro h0
        apply hne
        have hsum := Finset.mem_antidiagonal.mp ha
        exact Prod.ext h0 (by omega)
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha0]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add p.1)) hnot)
  mul_one f := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_mul_coeff, cone_one_coeff]
    rw [Finset.sum_eq_single (p.1, 0) ?_ ?_]
    · rw [Finset.sum_eq_single (p.2, 0) ?_ ?_]
      · simp [coneTwist_zero_right]
      · intro b hb hne
        have hb0 : b.2 ≠ 0 := by
          intro h0
          apply hne
          have hsum := Finset.mem_antidiagonal.mp hb
          exact Prod.ext (by omega) h0
        simp [hb0]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero p.2)) hnot
    · intro a ha hne
      have ha0 : a.2 ≠ 0 := by
        intro h0
        apply hne
        have hsum := Finset.mem_antidiagonal.mp ha
        exact Prod.ext (by omega) h0
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha0]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero p.1)) hnot)
  natCast_zero := CompletedConeQT.ext (funext fun _ ↦ by simp)
  natCast_succ n := CompletedConeQT.ext (funext fun p ↦ by
    by_cases hp : p = (0, 0)
    · subst hp
      simp
    · simp [hp])
  intCast_ofNat _ := CompletedConeQT.ext (funext fun _ ↦ by simp)
  intCast_negSucc n := CompletedConeQT.ext (funext fun p ↦ by
    by_cases hp : p = (0, 0)
    · subst hp
      simp [Int.negSucc_eq]
    · simp [hp])

private lemma continuous_cone_coeff {m : ℤ} {qHalf : ℂˣ} (p : ℕ × ℕ) :
    Continuous (fun f : CompletedConeQT m qHalf ↦ f.coeff p) :=
  (continuous_apply p).comp continuous_induced_dom

private lemma continuous_finset_sum_complex {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

instance (m : ℤ) (qHalf : ℂˣ) : IsTopologicalRing (CompletedConeQT m qHalf) where
  continuous_add := by
    rw [(⟨rfl⟩ : Topology.IsInducing
      (CompletedConeQT.coeff (m := m) (qHalf := qHalf))).continuous_iff]
    refine continuous_pi fun p ↦ ?_
    exact ((continuous_cone_coeff p).comp continuous_fst).add
      ((continuous_cone_coeff p).comp continuous_snd)
  continuous_neg := by
    rw [(⟨rfl⟩ : Topology.IsInducing
      (CompletedConeQT.coeff (m := m) (qHalf := qHalf))).continuous_iff]
    refine continuous_pi fun p ↦ (continuous_cone_coeff p).neg
  continuous_mul := by
    rw [(⟨rfl⟩ : Topology.IsInducing
      (CompletedConeQT.coeff (m := m) (qHalf := qHalf))).continuous_iff]
    refine continuous_pi fun p ↦ ?_
    simp only [Function.comp_apply, cone_mul_coeff]
    refine continuous_finset_sum_complex _ fun a _ ↦
      continuous_finset_sum_complex _ fun b _ ↦ ?_
    exact (continuous_const.mul
      ((continuous_cone_coeff (a.1, b.1)).comp continuous_fst)).mul
      ((continuous_cone_coeff (a.2, b.2)).comp continuous_snd)

/-- Scalar embedding `ℂ →+* CompletedConeQT m qHalf` sending `r ↦ r • 1`. -/
def coneAlgebraMap (m : ℤ) (qHalf : ℂˣ) : ℂ →+* CompletedConeQT m qHalf where
  toFun r := r • (1 : CompletedConeQT m qHalf)
  map_one' := CompletedConeQT.ext (funext fun _ ↦ by simp)
  map_mul' r s := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_mul_coeff, cone_smul_coeff, cone_one_coeff]
    by_cases hp : p = (0, 0)
    · subst hp
      rw [sum_antidiagonal_zero_nat, sum_antidiagonal_zero_nat]
      simp [coneTwist_zero_left]
    · simp only [hp, ↓reduceIte, mul_zero]
      refine (Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_).symm
      by_cases h1 : (a.1, b.1) = (0, 0)
      · have h2 : (a.2, b.2) ≠ (0, 0) := by
          intro h20
          apply hp
          have ha' := Finset.mem_antidiagonal.mp ha
          have hb' := Finset.mem_antidiagonal.mp hb
          have ha1 := congrArg Prod.fst h1
          have hb1 := congrArg Prod.snd h1
          have ha2 := congrArg Prod.fst h20
          have hb2 := congrArg Prod.snd h20
          dsimp only at ha1 hb1 ha2 hb2
          exact Prod.ext (by omega) (by omega)
        simp [h2]
      · simp [h1])
  map_zero' := CompletedConeQT.ext (funext fun _ ↦ by simp)
  map_add' r s := CompletedConeQT.ext (funext fun p ↦ by
    simp only [cone_smul_coeff, cone_add_coeff, cone_one_coeff]
    ring)

@[simp]
theorem coneAlgebraMap_coeff (m : ℤ) (qHalf : ℂˣ) (r : ℂ) (p : ℕ × ℕ) :
    (coneAlgebraMap m qHalf r).coeff p = r * (if p = (0, 0) then 1 else 0) := rfl

instance (m : ℤ) (qHalf : ℂˣ) : Algebra ℂ (CompletedConeQT m qHalf) where
  algebraMap := coneAlgebraMap m qHalf
  commutes' r f := CompletedConeQT.ext (funext fun p ↦ by
    have hl : (coneAlgebraMap m qHalf r) * f = r • ((1 : CompletedConeQT m qHalf) * f) :=
      CompletedConeQT.ext (funext fun q ↦ by
        simp only [cone_mul_coeff, cone_smul_coeff, coneAlgebraMap_coeff, cone_one_coeff,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring)
    have hr : f * (coneAlgebraMap m qHalf r) = r • (f * (1 : CompletedConeQT m qHalf)) :=
      CompletedConeQT.ext (funext fun q ↦ by
        simp only [cone_mul_coeff, cone_smul_coeff, coneAlgebraMap_coeff, cone_one_coeff,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring)
    rw [hl, hr, one_mul, mul_one])
  smul_def' r f := CompletedConeQT.ext (funext fun p ↦ by
    have hl : (coneAlgebraMap m qHalf r) * f = r • ((1 : CompletedConeQT m qHalf) * f) :=
      CompletedConeQT.ext (funext fun q ↦ by
        simp only [cone_mul_coeff, cone_smul_coeff, coneAlgebraMap_coeff, cone_one_coeff,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring)
    rw [hl, one_mul])

/-- Basis charge monomial `U_γ` at bidegree `γ ∈ ℕ × ℕ` inside `CompletedConeQT m qHalf`. -/
def coneMonomial {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) : CompletedConeQT m qHalf :=
  ⟨fun p ↦ if p = γ then 1 else 0⟩

@[simp]
theorem coneMonomial_coeff {m : ℤ} {qHalf : ℂˣ} (γ p : ℕ × ℕ) :
    (coneMonomial (m := m) (qHalf := qHalf) γ).coeff p = if p = γ then 1 else 0 := rfl

@[simp]
theorem coneMonomial_zero (m : ℤ) (qHalf : ℂˣ) :
    coneMonomial (m := m) (qHalf := qHalf) (0, 0) = 1 :=
  CompletedConeQT.ext (funext fun _ ↦ rfl)

/-- Exact twisted multiplication rule `U_{γ₁} * U_{γ₂} = coneTwist(γ₁, γ₂) • U_{γ₁ + γ₂}` across
all bidegrees `γ₁, γ₂ ∈ ℕ × ℕ`. -/
theorem coneMonomial_mul {m : ℤ} {qHalf : ℂˣ} (γ₁ γ₂ : ℕ × ℕ) :
    coneMonomial (m := m) (qHalf := qHalf) γ₁ * coneMonomial γ₂ =
      coneTwist m qHalf γ₁ γ₂ • coneMonomial (γ₁.1 + γ₂.1, γ₁.2 + γ₂.2) := by
  refine CompletedConeQT.ext (funext fun p ↦ ?_)
  simp only [cone_mul_coeff, cone_smul_coeff, coneMonomial_coeff]
  by_cases hp : p = (γ₁.1 + γ₂.1, γ₁.2 + γ₂.2)
  · subst hp
    dsimp only
    rw [Finset.sum_eq_single (γ₁.1, γ₂.1) ?_ ?_]
    · rw [Finset.sum_eq_single (γ₁.2, γ₂.2) ?_ ?_]
      · simp
      · intro b hb hne
        have hb1 : b.1 ≠ γ₁.2 := by
          intro h1
          apply hne
          have hsum := Finset.mem_antidiagonal.mp hb
          exact Prod.ext h1 (by omega)
        have hne_pair : (γ₁.1, b.1) ≠ γ₁ := fun h ↦ hb1 (by simpa using congrArg Prod.snd h)
        simp [hne_pair]
      · intro hnot
        exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
    · intro a ha hne
      have ha1 : a.1 ≠ γ₁.1 := by
        intro h1
        apply hne
        have hsum := Finset.mem_antidiagonal.mp ha
        exact Prod.ext h1 (by omega)
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne_pair : (a.1, b.1) ≠ γ₁ := fun h ↦ ha1 (by simpa using congrArg Prod.fst h)
      simp [hne_pair]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  · simp only [hp, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    by_cases h1 : (a.1, b.1) = γ₁
    · have h2 : (a.2, b.2) ≠ γ₂ := by
        intro h2eq
        apply hp
        have ha' := Finset.mem_antidiagonal.mp ha
        have hb' := Finset.mem_antidiagonal.mp hb
        have ha1 := congrArg Prod.fst h1
        have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2eq
        have hb2 := congrArg Prod.snd h2eq
        dsimp only at ha1 hb1 ha2 hb2
        exact Prod.ext (by omega) (by omega)
      simp [h2]
    · simp [h1]

/-- Powers of any cone monomial satisfy `(U_γ)^k = U_{scaleBideg k γ}` with zero nilpotency. -/
theorem coneMonomial_pow {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (k : ℕ) :
    coneMonomial (m := m) (qHalf := qHalf) γ ^ k = coneMonomial (scaleBideg k γ) := by
  induction k with
  | zero =>
    rw [pow_zero, scaleBideg_zero, coneMonomial_zero]
  | succ k ih =>
    rw [pow_succ', ih, coneMonomial_mul]
    have hexp : m * ((γ.1 : ℤ) * ((k : ℤ) * (γ.2 : ℤ)) -
        (k : ℤ) * (γ.1 : ℤ) * (γ.2 : ℤ)) = 0 := by ring
    have htw : coneTwist m qHalf γ (scaleBideg k γ) = 1 := by
      simp [coneTwist_def, hexp]
    rw [htw, one_smul]
    congr 1
    ext
    · simp [Nat.succ_mul, add_comm]
    · simp [Nat.succ_mul, add_comm]

/-- Every cone monomial in `CompletedConeQT m qHalf` has nonzero powers `(U_γ)^k ≠ 0` for all
`k : ℕ`. -/
theorem coneMonomial_pow_ne_zero {m : ℤ} {qHalf : ℂˣ} (γ : ℕ × ℕ) (k : ℕ) :
    coneMonomial (m := m) (qHalf := qHalf) γ ^ k ≠ 0 := by
  rw [coneMonomial_pow]
  intro h0
  have hc := congrFun (congrArg CompletedConeQT.coeff h0) (scaleBideg k γ)
  simp at hc

/-- Underlying truncation map projecting `CompletedConeQT m qHalf` onto bidegrees
`{(0, 0), (1, 0), (0, 1), (1, 1)}`. -/
def coneTruncFun (m : ℤ) (qHalf : ℂˣ) (f : CompletedConeQT m qHalf) :
    HeisenbergParamTrunc4C (((qHalf ^ m : ℂˣ) : ℂ)) :=
  ⟨f.coeff (0, 0), f.coeff (1, 0), f.coeff (0, 1), f.coeff (1, 1)⟩

@[simp] theorem coneTruncFun_c0 {m : ℤ} {qHalf : ℂˣ} (f : CompletedConeQT m qHalf) :
    (coneTruncFun m qHalf f).c0 = f.coeff (0, 0) := rfl
@[simp] theorem coneTruncFun_c1 {m : ℤ} {qHalf : ℂˣ} (f : CompletedConeQT m qHalf) :
    (coneTruncFun m qHalf f).c1 = f.coeff (1, 0) := rfl
@[simp] theorem coneTruncFun_c2 {m : ℤ} {qHalf : ℂˣ} (f : CompletedConeQT m qHalf) :
    (coneTruncFun m qHalf f).c2 = f.coeff (0, 1) := rfl
@[simp] theorem coneTruncFun_c12 {m : ℤ} {qHalf : ℂˣ} (f : CompletedConeQT m qHalf) :
    (coneTruncFun m qHalf f).c12 = f.coeff (1, 1) := rfl

theorem coneTruncFun_one (m : ℤ) (qHalf : ℂˣ) :
    coneTruncFun m qHalf 1 = 1 :=
  HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)

theorem coneTruncFun_zero (m : ℤ) (qHalf : ℂˣ) :
    coneTruncFun m qHalf 0 = 0 :=
  HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)

theorem coneTruncFun_add (m : ℤ) (qHalf : ℂˣ) (f g : CompletedConeQT m qHalf) :
    coneTruncFun m qHalf (f + g) = coneTruncFun m qHalf f + coneTruncFun m qHalf g :=
  HeisenbergParamTrunc4C.ext (by simp) (by simp) (by simp) (by simp)

theorem coneTruncFun_commutes (m : ℤ) (qHalf : ℂˣ) (r : ℂ) :
    coneTruncFun m qHalf (algebraMap ℂ (CompletedConeQT m qHalf) r) =
      algebraMap ℂ (HeisenbergParamTrunc4C (((qHalf ^ m : ℂˣ) : ℂ))) r :=
  HeisenbergParamTrunc4C.ext
    (by
      change (coneAlgebraMap m qHalf r).coeff (0, 0) = (heisenbergAlgebraMap _ r).c0
      simp)
    (by
      change (coneAlgebraMap m qHalf r).coeff (1, 0) = (heisenbergAlgebraMap _ r).c1
      simp)
    (by
      change (coneAlgebraMap m qHalf r).coeff (0, 1) = (heisenbergAlgebraMap _ r).c2
      simp)
    (by
      change (coneAlgebraMap m qHalf r).coeff (1, 1) = (heisenbergAlgebraMap _ r).c12
      simp)

theorem coneTruncFun_mul (m : ℤ) (qHalf : ℂˣ) (f g : CompletedConeQT m qHalf) :
    coneTruncFun m qHalf (f * g) = coneTruncFun m qHalf f * coneTruncFun m qHalf g := by
  refine HeisenbergParamTrunc4C.ext ?_ ?_ ?_ ?_
  · simp only [coneTruncFun_c0, cone_mul_coeff, sum_antidiagonal_zero_nat,
      coneTwist_zero_left, mul_param_c0]
    ring
  · simp only [coneTruncFun_c0, coneTruncFun_c1, cone_mul_coeff, sum_antidiagonal_one_nat,
      sum_antidiagonal_zero_nat, coneTwist_zero_left, coneTwist_zero_right, mul_param_c1]
    ring
  · simp only [coneTruncFun_c0, coneTruncFun_c2, cone_mul_coeff, sum_antidiagonal_zero_nat,
      sum_antidiagonal_one_nat, coneTwist_zero_left, coneTwist_zero_right, mul_param_c2]
    ring
  · simp only [coneTruncFun_c0, coneTruncFun_c1, coneTruncFun_c2, coneTruncFun_c12,
      cone_mul_coeff, sum_antidiagonal_one_nat, coneTwist_zero_left, coneTwist_zero_right,
      mul_param_c12]
    have h10 : coneTwist m qHalf (1, 0) (0, 1) = (((qHalf ^ m : ℂˣ) : ℂ)) := by
      simp [coneTwist_def]
    have h01 : coneTwist m qHalf (0, 1) (1, 0) = (((qHalf ^ m : ℂˣ) : ℂ))⁻¹ := by
      have hneg : m * ((0 : ℤ) * 0 - 1 * 1) = -m := by ring
      simp only [coneTwist_def, Nat.cast_zero, Nat.cast_one, hneg, zpow_neg,
        Units.val_inv_eq_inv_val]
    rw [h10, h01]
    ring

/-- Canonical algebra homomorphism projecting `CompletedConeQT m qHalf` onto the four-dimensional
quotient `HeisenbergParamTrunc4C ((qHalf ^ m : ℂˣ) : ℂ)` at bidegrees
`{(0, 0), (1, 0), (0, 1), (1, 1)}`. -/
def coneTruncHom (m : ℤ) (qHalf : ℂˣ) :
    CompletedConeQT m qHalf →ₐ[ℂ] HeisenbergParamTrunc4C (((qHalf ^ m : ℂˣ) : ℂ)) where
  toFun := coneTruncFun m qHalf
  map_one' := coneTruncFun_one m qHalf
  map_mul' := coneTruncFun_mul m qHalf
  map_zero' := coneTruncFun_zero m qHalf
  map_add' := coneTruncFun_add m qHalf
  commutes' := coneTruncFun_commutes m qHalf

end CompletedConeQuantumTorus

end

end

end Papers.arxiv_2606_29190
