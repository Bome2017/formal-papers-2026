module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Farnsworth, Felix Finster, Claudio F.
   Paganini, Tejinder P. Singh, "Causal Fermion Systems, Non-Commutative Geometry and
   Generalized Trace Dynamics", arXiv:2603.05018, https://arxiv.org/abs/2603.05018, DOI:
   https://doi.org/10.22323/1.509.0253. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import PaperLib.Algebra.Quaternion.Basic
public import PaperLib.Algebra.Quaternion.Biquaternion
public import PaperLib.Algebra.Superalgebra.Defs
public import PaperLib.Algebra.Superalgebra.Exterior
public import PaperLib.Algebra.Superalgebra.Supercommutative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Generalized Trace Dynamics: Split Bi-Quaternions and Adler–Millard Charge

Formalizes Section 2.3.3 and Section 3.5.3 of Farnsworth–Finster–Paganini–Singh
(`arXiv:2603.05018`, `tracedynamics.tex:612-714, 1146-1150`) under standard Lean axioms:

1. Split bi-quaternions (`SplitComplex ℝ ⊗[ℝ] (ℍ[ℝ] ⊗[ℝ] ℍ[ℝ])`), commuting left/right
   quaternion generators, conjugation, the 6D `(3, 3)` spacetime norm, and the 6D/4D Dirac
   symbol quadratic forms (`tracedynamics.tex:686-714`).
2. Grassmann-valued matrix trace cyclicity and sign rules over `ZMod 2`-graded supercommutative
   algebras, the Adler–Millard conserved charge, its
   conservation under global unitary invariance and trace-dynamics equations of motion, and a
   concrete non-trivial Grassmann-matrix realization on `ExteriorAlgebra ℂ (ℂ × ℂ)`.

## Source correspondence

* `tracedynamics.tex:634-642, 1146-1150`:
  `matrixTrace_mul_comm_even_left`, `matrixTrace_mul_comm_even_right`,
  `matrixTrace_mul_comm_odd`, `adlerMillardCharge`, `adlerMillardCharge_conservation`,
  `grassmannCoords`, `freeTraceLagrangian`, `concreteGrassmann_adlerMillard_nonzero_and_conserved`
* `tracedynamics.tex:686-714`: `SplitBiquaternion`, `splitBiquatOmega`, `eI`, `eJ`, `eK`, `eL`,
  `eM`, `eN`, `x6`, `splitBiquatConj`, `x6_mul_splitBiquatConj`, `diracSymbol6`, `diracSymbol4`,
  `diracSymbol4Prime`

## Formalization Notes

None in this module (the Section 2.3.5 self-quadratic potential Case-1 erratum is formalized in
`MatrixBatemanOscillator.lean`).
-/

public section

open scoped Matrix Quaternion TensorProduct

namespace Papers.arxiv_2603_05018

/-! ### 1. Split bi-quaternions and 6D/4D Dirac signatures (`tracedynamics.tex:686-714`) -/

section SplitBiquaternions

/-- The split bi-quaternion algebra `SplitComplex ℝ ⊗[ℝ] (ℍ[ℝ] ⊗[ℝ] ℍ[ℝ])` modeling the
two commuting imaginary quaternion triples `(î, ĵ, k̂)` and `(l̂, m̂, n̂)` together with the
split imaginary unit `ω` (`ω² = 1`). -/
abbrev SplitBiquaternion : Type :=
  SplitComplex ℝ ⊗[ℝ] (ℍ[ℝ] ⊗[ℝ] ℍ[ℝ])

/-- The split imaginary generator `ω` in `SplitBiquaternion`. -/
noncomputable def splitBiquatOmega : SplitBiquaternion :=
  (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] (1 : ℍ[ℝ]))

/-- Definitional formula for `splitBiquatOmega`. -/
theorem splitBiquatOmega_def :
    splitBiquatOmega =
      (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] (1 : ℍ[ℝ])) := by
  rfl

/-- Left quaternion imaginary unit `î` in `SplitBiquaternion`. -/
noncomputable def eI : SplitBiquaternion :=
  (1 : SplitComplex ℝ) ⊗ₜ[ℝ] (Quaternion.basisI ℝ ⊗ₜ[ℝ] (1 : ℍ[ℝ]))

/-- Left quaternion imaginary unit `ĵ` in `SplitBiquaternion`. -/
noncomputable def eJ : SplitBiquaternion :=
  (1 : SplitComplex ℝ) ⊗ₜ[ℝ] (Quaternion.basisJ ℝ ⊗ₜ[ℝ] (1 : ℍ[ℝ]))

/-- Left quaternion imaginary unit `k̂` in `SplitBiquaternion`. -/
noncomputable def eK : SplitBiquaternion :=
  (1 : SplitComplex ℝ) ⊗ₜ[ℝ] (Quaternion.basisK ℝ ⊗ₜ[ℝ] (1 : ℍ[ℝ]))

/-- Right quaternion imaginary unit `l̂` in `SplitBiquaternion`. -/
noncomputable def eL : SplitBiquaternion :=
  (1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] Quaternion.basisI ℝ)

/-- Right quaternion imaginary unit `m̂` in `SplitBiquaternion`. -/
noncomputable def eM : SplitBiquaternion :=
  (1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] Quaternion.basisJ ℝ)

/-- Right quaternion imaginary unit `n̂` in `SplitBiquaternion`. -/
noncomputable def eN : SplitBiquaternion :=
  (1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] Quaternion.basisK ℝ)

private theorem star_smul_splitComplex (r : ℝ) (x : SplitComplex ℝ) :
    star (r • x) = r • star x := by
  ext <;> simp

private theorem star_smul_quat (r : ℝ) (x : ℍ[ℝ]) :
    star (r • x) = r • star x := by
  ext <;> simp

/-- Canonical conjugation `x ↦ x̃` on `SplitBiquaternion`, acting by `star` on `SplitComplex ℝ`
(`ω̃ = -ω`) and quaternion conjugation `star` on both `ℍ[ℝ]` factors. -/
noncomputable def splitBiquatConj : SplitBiquaternion →ₗ[ℝ] SplitBiquaternion :=
  TensorProduct.map
    { toFun := star, map_add' := star_add, map_smul' := star_smul_splitComplex }
    (TensorProduct.map
      { toFun := star, map_add' := star_add, map_smul' := star_smul_quat }
      { toFun := star, map_add' := star_add, map_smul' := star_smul_quat })

/-- Definitional formula for `splitBiquatConj` on a pure tensor. -/
@[simp, grind =]
theorem splitBiquatConj_tmul (z : SplitComplex ℝ) (p q : ℍ[ℝ]) :
    splitBiquatConj (z ⊗ₜ[ℝ] (p ⊗ₜ[ℝ] q)) = star z ⊗ₜ[ℝ] (star p ⊗ₜ[ℝ] star q) := by
  rfl

/-- `splitBiquatConj` is an anti-involution with respect to multiplication. -/
theorem splitBiquatConj_mul (x y : SplitBiquaternion) :
    splitBiquatConj (x * y) = splitBiquatConj y * splitBiquatConj x := by
  induction x using TensorProduct.inductionOn with
  | tmul z₁ bc₁ =>
    induction bc₁ using TensorProduct.inductionOn with
    | tmul p₁ q₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul z₂ bc₂ =>
        induction bc₂ using TensorProduct.inductionOn with
        | tmul p₂ q₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, splitBiquatConj_tmul, star_mul]
        | add a b ha hb =>
          simp only [TensorProduct.tmul_add, mul_add, map_add, add_mul] at ha hb ⊢
          rw [ha, hb]
      | add a b ha hb =>
        simp only [mul_add, map_add, add_mul, ha, hb]
    | add a b ha hb =>
      simp only [TensorProduct.tmul_add, add_mul, map_add, mul_add] at ha hb ⊢
      rw [ha, hb]
  | add a b ha hb =>
    simp only [add_mul, map_add, mul_add, ha, hb]

/-- `splitBiquatConj` squares to the identity. -/
@[simp, grind =]
theorem splitBiquatConj_splitBiquatConj (x : SplitBiquaternion) :
    splitBiquatConj (splitBiquatConj x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z bc =>
    induction bc using TensorProduct.inductionOn with
    | tmul p q => simp
    | add a b ha hb => simp [TensorProduct.tmul_add, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- `splitBiquatOmega ^ 2 = 1` (`tracedynamics.tex:687`). -/
theorem splitBiquatOmega_sq : splitBiquatOmega ^ 2 = 1 := by
  rw [sq, splitBiquatOmega_def, Algebra.TensorProduct.tmul_mul_tmul, SplitComplex.omega_mul_omega,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rfl

/-- `splitBiquatConj splitBiquatOmega = -splitBiquatOmega` (`tracedynamics.tex:687`). -/
@[simp]
theorem splitBiquatConj_splitBiquatOmega :
    splitBiquatConj splitBiquatOmega = -splitBiquatOmega := by
  rw [splitBiquatOmega_def, splitBiquatConj_tmul]
  have hω : star (QuadraticAlgebra.omega : SplitComplex ℝ) = -QuadraticAlgebra.omega := by
    ext <;> simp
  rw [hω, star_one, TensorProduct.neg_tmul]

/-- `splitBiquatOmega` commutes with every element of `SplitBiquaternion`. -/
theorem commute_splitBiquatOmega (x : SplitBiquaternion) : Commute splitBiquatOmega x := by
  induction x using TensorProduct.inductionOn with
  | tmul z bc =>
    rw [Commute, SemiconjBy, splitBiquatOmega_def, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_comm QuadraticAlgebra.omega z,
      ← Algebra.TensorProduct.one_def, one_mul, mul_one]
  | add a b ha hb => exact ha.add_right hb

private theorem commute_left_right (p q : ℍ[ℝ]) :
    Commute ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] (p ⊗ₜ[ℝ] (1 : ℍ[ℝ])))
      ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] q)) := by
  rw [Commute, SemiconjBy]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Every left generator in `{eI, eJ, eK}` commutes with every right generator in `{eL, eM, eN}`
(`tracedynamics.tex:688-689`). -/
theorem commute_eI_eL : Commute eI eL := commute_left_right _ _
theorem commute_eI_eM : Commute eI eM := commute_left_right _ _
theorem commute_eI_eN : Commute eI eN := commute_left_right _ _
theorem commute_eJ_eL : Commute eJ eL := commute_left_right _ _
theorem commute_eJ_eM : Commute eJ eM := commute_left_right _ _
theorem commute_eJ_eN : Commute eJ eN := commute_left_right _ _
theorem commute_eK_eL : Commute eK eL := commute_left_right _ _
theorem commute_eK_eM : Commute eK eM := commute_left_right _ _
theorem commute_eK_eN : Commute eK eN := commute_left_right _ _

private theorem left_sq_neg_one {q : ℍ[ℝ]} (hq : q * q = -1) :
    ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] (q ⊗ₜ[ℝ] (1 : ℍ[ℝ]))) ^ 2 = -(1 : SplitBiquaternion) := by
  rw [sq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, hq, ← neg_one_smul ℝ (1 : ℍ[ℝ]), TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    ← Algebra.TensorProduct.one_def, neg_one_smul, TensorProduct.tmul_neg,
    ← Algebra.TensorProduct.one_def]

private theorem right_sq_neg_one {q : ℍ[ℝ]} (hq : q * q = -1) :
    ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] q)) ^ 2 = -(1 : SplitBiquaternion) := by
  rw [sq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    one_mul, hq, ← neg_one_smul ℝ (1 : ℍ[ℝ]), TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    ← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def, neg_one_smul]

/-- Squares and anticommutation relations inside `{eI, eJ, eK}` and `{eL, eM, eN}`
(`tracedynamics.tex:688-689`). -/
theorem eI_sq : eI ^ 2 = -1 := left_sq_neg_one Quaternion.basisI_mul_basisI
theorem eJ_sq : eJ ^ 2 = -1 := left_sq_neg_one Quaternion.basisJ_mul_basisJ
theorem eK_sq : eK ^ 2 = -1 := left_sq_neg_one Quaternion.basisK_mul_basisK
theorem eL_sq : eL ^ 2 = -1 := right_sq_neg_one Quaternion.basisI_mul_basisI
theorem eM_sq : eM ^ 2 = -1 := right_sq_neg_one Quaternion.basisJ_mul_basisJ
theorem eN_sq : eN ^ 2 = -1 := right_sq_neg_one Quaternion.basisK_mul_basisK

theorem eI_mul_eJ_add : eI * eJ + eJ * eI = 0 := by
  simp only [eI, eJ, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.tmul_add,
    ← TensorProduct.add_tmul]
  rw [Quaternion.basisI_mul_basisJ, Quaternion.basisJ_mul_basisI, add_neg_cancel,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero]

theorem eJ_mul_eK_add : eJ * eK + eK * eJ = 0 := by
  simp only [eJ, eK, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.tmul_add,
    ← TensorProduct.add_tmul]
  rw [Quaternion.basisJ_mul_basisK, Quaternion.basisK_mul_basisJ, add_neg_cancel,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero]

theorem eK_mul_eI_add : eK * eI + eI * eK = 0 := by
  simp only [eK, eI, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.tmul_add,
    ← TensorProduct.add_tmul]
  rw [Quaternion.basisK_mul_basisI, Quaternion.basisI_mul_basisK, add_neg_cancel,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero]

theorem eL_mul_eM_add : eL * eM + eM * eL = 0 := by
  simp only [eL, eM, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.tmul_add]
  rw [Quaternion.basisI_mul_basisJ, Quaternion.basisJ_mul_basisI, add_neg_cancel,
    TensorProduct.tmul_zero, TensorProduct.tmul_zero]

theorem eM_mul_eN_add : eM * eN + eN * eM = 0 := by
  simp only [eM, eN, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.tmul_add]
  rw [Quaternion.basisJ_mul_basisK, Quaternion.basisK_mul_basisJ, add_neg_cancel,
    TensorProduct.tmul_zero, TensorProduct.tmul_zero]

theorem eN_mul_eL_add : eN * eL + eL * eN = 0 := by
  simp only [eN, eL, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.tmul_add]
  rw [Quaternion.basisK_mul_basisI, Quaternion.basisI_mul_basisK, add_neg_cancel,
    TensorProduct.tmul_zero, TensorProduct.tmul_zero]

/-- The 6D split bi-quaternion spacetime element
`x₆ = t₁ î + t₂ ĵ + t₃ k̂ + ω (x₁ l̂ + x₂ m̂ + x₃ n̂)` (`tracedynamics.tex:689`). -/
noncomputable def x6 (t1 t2 t3 x1 x2 x3 : ℝ) : SplitBiquaternion :=
  t1 • eI + t2 • eJ + t3 • eK + splitBiquatOmega * (x1 • eL + x2 • eM + x3 • eN)

/-- Definitional formula for `x6`. -/
theorem x6_def (t1 t2 t3 x1 x2 x3 : ℝ) :
    x6 t1 t2 t3 x1 x2 x3 =
      t1 • eI + t2 • eJ + t3 • eK + splitBiquatOmega * (x1 • eL + x2 • eM + x3 • eN) := by
  rfl

private theorem pure_quat_eq (a b c : ℝ) :
    (⟨0, a, b, c⟩ : ℍ[ℝ]) =
      a • Quaternion.basisI ℝ + b • Quaternion.basisJ ℝ + c • Quaternion.basisK ℝ := by
  ext <;> simp

private theorem x6_eq_tmul (t1 t2 t3 x1 x2 x3 : ℝ) :
    x6 t1 t2 t3 x1 x2 x3 =
      (1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((⟨0, t1, t2, t3⟩ : ℍ[ℝ]) ⊗ₜ[ℝ] (1 : ℍ[ℝ])) +
        (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ]
          ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] (⟨0, x1, x2, x3⟩ : ℍ[ℝ])) := by
  rw [x6_def, eI, eJ, eK, eL, eM, eN, splitBiquatOmega_def, pure_quat_eq t1 t2 t3,
    pure_quat_eq x1 x2 x3]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, mul_add, Algebra.mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul]
  simp only [← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul]

/-- The 6D `(3, 3)` spacetime quadratic form `x₆ x̃₆ = (t₁² + t₂² + t₃² - x₁² - x₂² - x₃²) • 1`
(`tracedynamics.tex:691-693`). -/
theorem x6_mul_splitBiquatConj (t1 t2 t3 x1 x2 x3 : ℝ) :
    x6 t1 t2 t3 x1 x2 x3 * splitBiquatConj (x6 t1 t2 t3 x1 x2 x3) =
      (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 - x1 ^ 2 - x2 ^ 2 - x3 ^ 2) • (1 : SplitBiquaternion) := by
  let qL : ℍ[ℝ] := ⟨0, t1, t2, t3⟩
  let qR : ℍ[ℝ] := ⟨0, x1, x2, x3⟩
  have hL_pure : star qL = -qL := Quaternion.star_eq_neg.mpr rfl
  have hR_pure : star qR = -qR := Quaternion.star_eq_neg.mpr rfl
  have hω : star (QuadraticAlgebra.omega : SplitComplex ℝ) = -QuadraticAlgebra.omega := by
    ext <;> simp
  have hx : x6 t1 t2 t3 x1 x2 x3 =
      (1 : SplitComplex ℝ) ⊗ₜ[ℝ] (qL ⊗ₜ[ℝ] (1 : ℍ[ℝ])) +
        (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] qR) :=
    x6_eq_tmul t1 t2 t3 x1 x2 x3
  have hcx : splitBiquatConj (x6 t1 t2 t3 x1 x2 x3) =
      (1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((-qL) ⊗ₜ[ℝ] (1 : ℍ[ℝ])) +
        (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] qR) := by
    rw [hx, map_add, splitBiquatConj_tmul, splitBiquatConj_tmul]
    simp only [star_one, hL_pure, hω, hR_pure, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      neg_neg]
  have hL_norm : qL * (-qL) = (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) • (1 : ℍ[ℝ]) := by
    rw [← hL_pure, Quaternion.self_mul_star]
    ext <;> simp [Quaternion.normSq_def, qL]; ring
  have hR_norm : qR * qR = -(x1 ^ 2 + x2 ^ 2 + x3 ^ 2) • (1 : ℍ[ℝ]) := by
    have hs : qR * (-qR) = (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) • (1 : ℍ[ℝ]) := by
      rw [← hR_pure, Quaternion.self_mul_star]
      ext <;> simp [Quaternion.normSq_def, qR]; ring
    rw [mul_neg, neg_eq_iff_eq_neg, ← neg_smul] at hs
    exact hs
  rw [hcx, hx, add_mul, mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    SplitComplex.omega_mul_omega, hL_norm, hR_norm]
  have hcross :
      (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] (qL ⊗ₜ[ℝ] qR) +
        (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] ((-qL) ⊗ₜ[ℝ] qR) = 0 := by
    rw [← TensorProduct.tmul_add, ← TensorProduct.add_tmul, add_neg_cancel,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  have h1 : (1 : SplitComplex ℝ) ⊗ₜ[ℝ]
        (((t1 ^ 2 + t2 ^ 2 + t3 ^ 2) • (1 : ℍ[ℝ])) ⊗ₜ[ℝ] (1 : ℍ[ℝ])) +
      (1 : SplitComplex ℝ) ⊗ₜ[ℝ]
        ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] (-(x1 ^ 2 + x2 ^ 2 + x3 ^ 2) • (1 : ℍ[ℝ]))) =
      (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 - x1 ^ 2 - x2 ^ 2 - x3 ^ 2) • (1 : SplitBiquaternion) := by
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
      ← add_smul]
    congr 1
    ring
  calc
    (1 : SplitComplex ℝ) ⊗ₜ[ℝ] (((t1 ^ 2 + t2 ^ 2 + t3 ^ 2) • (1 : ℍ[ℝ])) ⊗ₜ[ℝ] 1) +
        (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] (qL ⊗ₜ[ℝ] qR) +
        ((QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] ((-qL) ⊗ₜ[ℝ] qR) +
          (1 : SplitComplex ℝ) ⊗ₜ[ℝ] (1 ⊗ₜ[ℝ] (-(x1 ^ 2 + x2 ^ 2 + x3 ^ 2) • (1 : ℍ[ℝ]))))
      = ((1 : SplitComplex ℝ) ⊗ₜ[ℝ] (((t1 ^ 2 + t2 ^ 2 + t3 ^ 2) • (1 : ℍ[ℝ])) ⊗ₜ[ℝ] 1) +
          (1 : SplitComplex ℝ) ⊗ₜ[ℝ] (1 ⊗ₜ[ℝ] (-(x1 ^ 2 + x2 ^ 2 + x3 ^ 2) • (1 : ℍ[ℝ])))) +
          ((QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] (qL ⊗ₜ[ℝ] qR) +
            (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] ((-qL) ⊗ₜ[ℝ] qR)) := by abel
    _ = (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 - x1 ^ 2 - x2 ^ 2 - x3 ^ 2) • (1 : SplitBiquaternion) := by
      rw [hcross, add_zero, h1]

/-- Left 3D Dirac symbol `D_L = pt1 î + pt2 ĵ + pt3 k̂` (`tracedynamics.tex:696`). -/
noncomputable def diracSymbolL (pt1 pt2 pt3 : ℝ) : SplitBiquaternion :=
  pt1 • eI + pt2 • eJ + pt3 • eK

/-- Right 3D Dirac symbol `D_R = px1 l̂ + px2 m̂ + px3 n̂` (`tracedynamics.tex:696`). -/
noncomputable def diracSymbolR (px1 px2 px3 : ℝ) : SplitBiquaternion :=
  px1 • eL + px2 • eM + px3 • eN

/-- 6D Dirac symbol `D₆ = D_L + ω D_R` (`tracedynamics.tex:696`). -/
noncomputable def diracSymbol6 (pt1 pt2 pt3 px1 px2 px3 : ℝ) : SplitBiquaternion :=
  diracSymbolL pt1 pt2 pt3 + splitBiquatOmega * diracSymbolR px1 px2 px3

/-- First 4D Dirac symbol `D₄ = pt1 î + ω D_R` of signature `(1, 3)` (`tracedynamics.tex:705`). -/
noncomputable def diracSymbol4 (pt1 px1 px2 px3 : ℝ) : SplitBiquaternion :=
  pt1 • eI + splitBiquatOmega * diracSymbolR px1 px2 px3

/-- Second 4D Dirac symbol `D₄' = ω px1 l̂ + D_L` of signature `(3, 1)`
(`tracedynamics.tex:711`). -/
noncomputable def diracSymbol4Prime (pt1 pt2 pt3 px1 : ℝ) : SplitBiquaternion :=
  splitBiquatOmega * (px1 • eL) + diracSymbolL pt1 pt2 pt3

theorem diracSymbol6_eq_x6 (pt1 pt2 pt3 px1 px2 px3 : ℝ) :
    diracSymbol6 pt1 pt2 pt3 px1 px2 px3 = x6 pt1 pt2 pt3 px1 px2 px3 := by
  rfl

theorem diracSymbol4_eq_x6 (pt1 px1 px2 px3 : ℝ) :
    diracSymbol4 pt1 px1 px2 px3 = x6 pt1 0 0 px1 px2 px3 := by
  simp [diracSymbol4, diracSymbolR, x6]

theorem diracSymbol4Prime_eq_x6 (pt1 pt2 pt3 px1 : ℝ) :
    diracSymbol4Prime pt1 pt2 pt3 px1 = x6 pt1 pt2 pt3 px1 0 0 := by
  simp [diracSymbol4Prime, diracSymbolL, x6, add_comm]

/-- The 6D Dirac symbol quadratic form `D₆ D̃₆` with signature `(3, 3)` (`tracedynamics.tex:699`).
-/
theorem diracSymbol6_mul_splitBiquatConj (pt1 pt2 pt3 px1 px2 px3 : ℝ) :
    diracSymbol6 pt1 pt2 pt3 px1 px2 px3 *
        splitBiquatConj (diracSymbol6 pt1 pt2 pt3 px1 px2 px3) =
      (pt1 ^ 2 + pt2 ^ 2 + pt3 ^ 2 - px1 ^ 2 - px2 ^ 2 - px3 ^ 2) • (1 : SplitBiquaternion) := by
  rw [diracSymbol6_eq_x6, x6_mul_splitBiquatConj]

/-- The 4D Dirac symbol quadratic form `D₄ D̃₄` with signature `(1, 3)` (`tracedynamics.tex:708`).
-/
theorem diracSymbol4_mul_splitBiquatConj (pt1 px1 px2 px3 : ℝ) :
    diracSymbol4 pt1 px1 px2 px3 * splitBiquatConj (diracSymbol4 pt1 px1 px2 px3) =
      (pt1 ^ 2 - px1 ^ 2 - px2 ^ 2 - px3 ^ 2) • (1 : SplitBiquaternion) := by
  rw [diracSymbol4_eq_x6, x6_mul_splitBiquatConj]
  ring_nf

/-- The flipped 4D Dirac symbol quadratic form `D₄' D̃₄'` with signature `(3, 1)`
(`tracedynamics.tex:711`). -/
theorem diracSymbol4Prime_mul_splitBiquatConj (pt1 pt2 pt3 px1 : ℝ) :
    diracSymbol4Prime pt1 pt2 pt3 px1 * splitBiquatConj (diracSymbol4Prime pt1 pt2 pt3 px1) =
      (pt1 ^ 2 + pt2 ^ 2 + pt3 ^ 2 - px1 ^ 2) • (1 : SplitBiquaternion) := by
  rw [diracSymbol4Prime_eq_x6, x6_mul_splitBiquatConj]
  ring_nf

end SplitBiquaternions

/-! ### 2. Grassmann-valued matrices and the Adler–Millard charge (`tracedynamics.tex:634-642`) -/

section AdlerMillard

section SuperTrace

variable {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
variable (𝒜 : ZMod 2 → Submodule 𝕜 A) [Superalgebra.IsSuperCommutative 𝒜]

/-- Trace cyclicity when the left matrix factor has even (grade-`0`) entries
(`tracedynamics.tex:634-639`). -/
theorem matrixTrace_mul_comm_even_left [GradedAlgebra 𝒜] {d : ℕ}
    {M N : Matrix (Fin d) (Fin d) A} (hM : ∀ i j, M i j ∈ 𝒜 0) :
    (M * N).trace = (N * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (Superalgebra.commute_of_mem_zero (hM j i) (N i j)).eq

/-- Trace cyclicity when the right matrix factor has even (grade-`0`) entries
(`tracedynamics.tex:634-639`). -/
theorem matrixTrace_mul_comm_even_right [GradedAlgebra 𝒜] {d : ℕ}
    {M N : Matrix (Fin d) (Fin d) A} (hN : ∀ i j, N i j ∈ 𝒜 0) :
    (M * N).trace = (N * M).trace :=
  (matrixTrace_mul_comm_even_left 𝒜 hN).symm

/-- Trace sign-reversal when both matrix factors have odd (grade-`1`) entries
(`tracedynamics.tex:634-639`). -/
theorem matrixTrace_mul_comm_odd {d : ℕ} {M N : Matrix (Fin d) (Fin d) A}
    (hM : ∀ i j, M i j ∈ 𝒜 1) (hN : ∀ i j, N i j ∈ 𝒜 1) :
    (M * N).trace = -(N * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Superalgebra.odd_mul_odd_comm (hM j i) (hN i j)

end SuperTrace

/-- The Adler–Millard conserved charge
`C̃ = ∑ r, [q_{Br}, p_{Br}] - ∑ r, {q_{Fr}, p_{Fr}}` (`tracedynamics.tex:638`). -/
def adlerMillardCharge {A : Type*} [Ring A] {nb nf d : ℕ}
    (qB pB : Fin nb → Matrix (Fin d) (Fin d) A)
    (qF pF : Fin nf → Matrix (Fin d) (Fin d) A) : Matrix (Fin d) (Fin d) A :=
  ∑ r, (qB r * pB r - pB r * qB r) + ∑ r, -(qF r * pF r + pF r * qF r)

/-- Definitional formula for `adlerMillardCharge`. -/
theorem adlerMillardCharge_def {A : Type*} [Ring A] {nb nf d : ℕ}
    (qB pB : Fin nb → Matrix (Fin d) (Fin d) A)
    (qF pF : Fin nf → Matrix (Fin d) (Fin d) A) :
    adlerMillardCharge qB pB qF pF =
      ∑ r, (qB r * pB r - pB r * qB r) + ∑ r, -(qF r * pF r + pF r * qF r) := by
  rfl

private theorem matrix_mul_mem_odd {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    (𝒜 : ZMod 2 → Submodule 𝕜 A) [GradedAlgebra 𝒜] {d : ℕ} {M N : Matrix (Fin d) (Fin d) A}
    (hM : ∀ i j, M i j ∈ 𝒜 0) (hN : ∀ i j, N i j ∈ 𝒜 1) (i j : Fin d) :
    (M * N) i j ∈ 𝒜 1 := by
  rw [Matrix.mul_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have h01 : (0 : ZMod 2) + 1 = 1 := rfl
  rw [← h01]
  exact SetLike.mul_mem_graded (hM i k) (hN k j)

private theorem trace_single_mul_gen {A : Type*} [Ring A] {d : ℕ} (i j : Fin d) (a : A)
    (M : Matrix (Fin d) (Fin d) A) :
    (Matrix.single i j a * M).trace = a * M j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro l _ hli
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hli.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem trace_single_mul {A : Type*} [Ring A] {d : ℕ} (i j : Fin d)
    (M : Matrix (Fin d) (Fin d) A) :
    (Matrix.single j i (1 : A) * M).trace = M i j := by
  rw [trace_single_mul_gen, one_mul]

/-- Conservation of the Adler–Millard charge (`\label{eq:adler-miller-charge}`,
`tracedynamics.tex:636-642`): if bosonic curves `(q_B, p_B)` (grade `0`) and fermionic curves
`(q_F, p_F)` (grade `1`) satisfy global unitary invariance and the trace-dynamics equations of
motion at time `τ`, then every matrix entry of `adlerMillardCharge` has zero derivative at `τ`. -/
theorem adlerMillardCharge_conservation {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
    [Superalgebra.IsSuperCommutative 𝒜] {nb nf d : ℕ} {τ : ℝ}
    {qB pB : Fin nb → ℝ → Matrix (Fin d) (Fin d) A}
    {qF pF : Fin nf → ℝ → Matrix (Fin d) (Fin d) A}
    {dqB dpB : Fin nb → Matrix (Fin d) (Fin d) A}
    {dqF dpF : Fin nf → Matrix (Fin d) (Fin d) A}
    (hqB_deriv : ∀ r i j, HasDerivAt (fun s ↦ qB r s i j) (dqB r i j) τ)
    (hpB_deriv : ∀ r i j, HasDerivAt (fun s ↦ pB r s i j) (dpB r i j) τ)
    (hqF_deriv : ∀ r i j, HasDerivAt (fun s ↦ qF r s i j) (dqF r i j) τ)
    (hpF_deriv : ∀ r i j, HasDerivAt (fun s ↦ pF r s i j) (dpF r i j) τ)
    (hpB_even : ∀ r i j, pB r τ i j ∈ 𝒜 0)
    (hdpB_even : ∀ r i j, dpB r i j ∈ 𝒜 0)
    (hqF_odd : ∀ r i j, qF r τ i j ∈ 𝒜 1) (hpF_odd : ∀ r i j, pF r τ i j ∈ 𝒜 1)
    (hdqF_odd : ∀ r i j, dqF r i j ∈ 𝒜 1) (hdpF_odd : ∀ r i j, dpF r i j ∈ 𝒜 1)
    (hEOM : ∀ Λ : Matrix (Fin d) (Fin d) ℂ,
      (∑ r, (dpB r * (Λ.map (algebraMap ℂ A) * qB r τ - qB r τ * Λ.map (algebraMap ℂ A)) +
          pB r τ * (Λ.map (algebraMap ℂ A) * dqB r - dqB r * Λ.map (algebraMap ℂ A))).trace) +
        (∑ r, (dpF r * (Λ.map (algebraMap ℂ A) * qF r τ - qF r τ * Λ.map (algebraMap ℂ A)) +
          pF r τ * (Λ.map (algebraMap ℂ A) * dqF r - dqF r * Λ.map (algebraMap ℂ A))).trace) =
        0) :
    ∀ i j : Fin d,
      deriv (fun s ↦ adlerMillardCharge (fun r ↦ qB r s) (fun r ↦ pB r s)
        (fun r ↦ qF r s) (fun r ↦ pF r s) i j) τ = 0 := by
  let Cdot : Matrix (Fin d) (Fin d) A :=
    ∑ r, (dqB r * pB r τ + qB r τ * dpB r - (dpB r * qB r τ + pB r τ * dqB r)) +
      ∑ r, -(dqF r * pF r τ + qF r τ * dpF r + (dpF r * qF r τ + pF r τ * dqF r))
  have hC_deriv : ∀ i j,
      HasDerivAt (fun s ↦ adlerMillardCharge (fun r ↦ qB r s) (fun r ↦ pB r s)
        (fun r ↦ qF r s) (fun r ↦ pF r s) i j) (Cdot i j) τ := by
    intro i j
    simp only [adlerMillardCharge, Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.mul_apply, Cdot]
    refine HasDerivAt.add (HasDerivAt.fun_sum fun r _ ↦ ?_)
      (HasDerivAt.fun_sum fun r _ ↦ ?_)
    · convert ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
          (hqB_deriv r i k).mul (hpB_deriv r k j)).sub
        (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
          (hpB_deriv r i k).mul (hqB_deriv r k j))) using 1
      simp only [Finset.sum_add_distrib]
    · convert ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
          (hqF_deriv r i k).mul (hpF_deriv r k j)).add
        (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
          (hpF_deriv r i k).mul (hqF_deriv r k j))).neg using 1
      simp only [Finset.sum_add_distrib]
  have hTrace : ∀ Λ : Matrix (Fin d) (Fin d) ℂ,
      (Λ.map (algebraMap ℂ A) * Cdot).trace = 0 := by
    intro Λ
    let ΛA : Matrix (Fin d) (Fin d) A := Λ.map (algebraMap ℂ A)
    have hΛ : ∀ i j, ΛA i j ∈ 𝒜 0 := fun i j ↦ SetLike.algebraMap_mem_graded 𝒜 (Λ i j)
    have hB : ∀ r : Fin nb,
        (ΛA * (dqB r * pB r τ + qB r τ * dpB r - (dpB r * qB r τ + pB r τ * dqB r))).trace =
          (dpB r * (ΛA * qB r τ - qB r τ * ΛA) +
            pB r τ * (ΛA * dqB r - dqB r * ΛA)).trace := by
      intro r
      have h1 : (ΛA * (dqB r * pB r τ)).trace = (pB r τ * (ΛA * dqB r)).trace := by
        rw [← Matrix.mul_assoc]
        exact matrixTrace_mul_comm_even_right 𝒜 (hpB_even r)
      have h2 : (ΛA * (qB r τ * dpB r)).trace = (dpB r * (ΛA * qB r τ)).trace := by
        rw [← Matrix.mul_assoc]
        exact matrixTrace_mul_comm_even_right 𝒜 (hdpB_even r)
      have h3 : (ΛA * (dpB r * qB r τ)).trace = (dpB r * (qB r τ * ΛA)).trace := by
        rw [matrixTrace_mul_comm_even_left 𝒜 hΛ, Matrix.mul_assoc]
      have h4 : (ΛA * (pB r τ * dqB r)).trace = (pB r τ * (dqB r * ΛA)).trace := by
        rw [matrixTrace_mul_comm_even_left 𝒜 hΛ, Matrix.mul_assoc]
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, h1, h2, h3,
        h4]
      abel
    have hF : ∀ r : Fin nf,
        (ΛA * -(dqF r * pF r τ + qF r τ * dpF r + (dpF r * qF r τ + pF r τ * dqF r))).trace =
          (dpF r * (ΛA * qF r τ - qF r τ * ΛA) +
            pF r τ * (ΛA * dqF r - dqF r * ΛA)).trace := by
      intro r
      have hΛdq : ∀ i j, (ΛA * dqF r) i j ∈ 𝒜 1 := matrix_mul_mem_odd 𝒜 hΛ (hdqF_odd r)
      have hΛq : ∀ i j, (ΛA * qF r τ) i j ∈ 𝒜 1 := matrix_mul_mem_odd 𝒜 hΛ (hqF_odd r)
      have h1 : (ΛA * (dqF r * pF r τ)).trace = -(pF r τ * (ΛA * dqF r)).trace := by
        rw [← Matrix.mul_assoc]
        exact matrixTrace_mul_comm_odd 𝒜 hΛdq (hpF_odd r)
      have h2 : (ΛA * (qF r τ * dpF r)).trace = -(dpF r * (ΛA * qF r τ)).trace := by
        rw [← Matrix.mul_assoc]
        exact matrixTrace_mul_comm_odd 𝒜 hΛq (hdpF_odd r)
      have h3 : (ΛA * (dpF r * qF r τ)).trace = (dpF r * (qF r τ * ΛA)).trace := by
        rw [matrixTrace_mul_comm_even_left 𝒜 hΛ, Matrix.mul_assoc]
      have h4 : (ΛA * (pF r τ * dqF r)).trace = (pF r τ * (dqF r * ΛA)).trace := by
        rw [matrixTrace_mul_comm_even_left 𝒜 hΛ, Matrix.mul_assoc]
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_neg,
        Matrix.trace_add, Matrix.trace_sub, h1, h2, h3, h4]
      abel
    calc
      (ΛA * Cdot).trace
        = (∑ r, ΛA * (dqB r * pB r τ + qB r τ * dpB r - (dpB r * qB r τ + pB r τ * dqB r))).trace +
            (∑ r, ΛA * -(dqF r * pF r τ + qF r τ * dpF r +
              (dpF r * qF r τ + pF r τ * dqF r))).trace := by
          simp only [Cdot, Matrix.mul_add, Matrix.mul_sum, Matrix.trace_add]
      _ = (∑ r, (dpB r * (ΛA * qB r τ - qB r τ * ΛA) +
              pB r τ * (ΛA * dqB r - dqB r * ΛA)).trace) +
            (∑ r, (dpF r * (ΛA * qF r τ - qF r τ * ΛA) +
              pF r τ * (ΛA * dqF r - dqF r * ΛA)).trace) := by
          simp only [Matrix.trace_sum, hB, hF]
      _ = 0 := hEOM Λ
  intro i j
  have hsingle := hTrace (Matrix.single j i (1 : ℂ))
  have hmap : (Matrix.single j i (1 : ℂ)).map (algebraMap ℂ A) = Matrix.single j i (1 : A) := by
    ext a b
    simp [Matrix.single_apply]
  rw [hmap, trace_single_mul] at hsingle
  rw [(hC_deriv i j).deriv, hsingle]

section GrassmannConcrete

private abbrev Grassmann2 : Type := ExteriorAlgebra ℂ (ℂ × ℂ)

private noncomputable def grassmannAug : Grassmann2 →ₐ[ℂ] ℂ :=
  Superalgebra.exteriorAugmentation ℂ (ℂ × ℂ)

private noncomputable def grassmannD0 : Grassmann2 →ₗ[ℂ] Grassmann2 :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ℂ × ℂ))) (LinearMap.fst ℂ ℂ ℂ)

private noncomputable def grassmannD1 : Grassmann2 →ₗ[ℂ] Grassmann2 :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (ℂ × ℂ))) (LinearMap.snd ℂ ℂ ℂ)

private lemma grassmannD0_one : grassmannD0 (1 : Grassmann2) = 0 := by
  simp [grassmannD0]

private lemma grassmannD1_one : grassmannD1 (1 : Grassmann2) = 0 := by
  simp [grassmannD1]

private lemma grassmannD0_theta0 : grassmannD0 (Superalgebra.grassmannTheta0 ℂ) = 1 := by
  rw [grassmannD0, Superalgebra.grassmannTheta0_def,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℂ (ℂ × ℂ))]
  simp

private lemma grassmannD0_theta1 : grassmannD0 (Superalgebra.grassmannTheta1 ℂ) = 0 := by
  rw [grassmannD0, Superalgebra.grassmannTheta1_def,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℂ (ℂ × ℂ))]
  simp

private lemma grassmannD1_theta0 : grassmannD1 (Superalgebra.grassmannTheta0 ℂ) = 0 := by
  rw [grassmannD1, Superalgebra.grassmannTheta0_def,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℂ (ℂ × ℂ))]
  simp

private lemma grassmannD1_theta1 : grassmannD1 (Superalgebra.grassmannTheta1 ℂ) = 1 :=
  Superalgebra.contractLeft_snd_grassmannTheta1 ℂ

private lemma grassmannD0_theta01 :
    grassmannD0 (Superalgebra.grassmannTheta01 ℂ) = Superalgebra.grassmannTheta1 ℂ :=
  Superalgebra.contractLeft_fst_grassmannTheta01 ℂ

private lemma grassmannD1_theta01 :
    grassmannD1 (Superalgebra.grassmannTheta01 ℂ) = -Superalgebra.grassmannTheta0 ℂ := by
  rw [grassmannD1, Superalgebra.grassmannTheta01_def, Superalgebra.grassmannTheta0_def,
    Superalgebra.grassmannTheta1_def, CliffordAlgebra.contractLeft_ι_mul]
  simp

private lemma mem_span_grassmann (x : Grassmann2) :
    x ∈ Submodule.span ℂ
      ({(1 : Grassmann2), Superalgebra.grassmannTheta0 ℂ,
        Superalgebra.grassmannTheta1 ℂ, Superalgebra.grassmannTheta01 ℂ} : Set Grassmann2) := by
  let S : Submodule ℂ Grassmann2 := Submodule.span ℂ
    ({(1 : Grassmann2), Superalgebra.grassmannTheta0 ℂ,
      Superalgebra.grassmannTheta1 ℂ, Superalgebra.grassmannTheta01 ℂ} : Set Grassmann2)
  have h1 : (1 : Grassmann2) ∈ S := Submodule.subset_span (by simp)
  have hθ0 : Superalgebra.grassmannTheta0 ℂ ∈ S := Submodule.subset_span (by simp)
  have hθ1 : Superalgebra.grassmannTheta1 ℂ ∈ S := Submodule.subset_span (by simp)
  have hθ01 : Superalgebra.grassmannTheta01 ℂ ∈ S := Submodule.subset_span (by simp)
  have hθ0sq : Superalgebra.grassmannTheta0 ℂ * Superalgebra.grassmannTheta0 ℂ = 0 := by
    rw [← sq, Superalgebra.grassmannTheta0_sq]
  have hθ1sq : Superalgebra.grassmannTheta1 ℂ * Superalgebra.grassmannTheta1 ℂ = 0 := by
    rw [← sq, Superalgebra.grassmannTheta1_sq]
  have hθ10 : Superalgebra.grassmannTheta1 ℂ * Superalgebra.grassmannTheta0 ℂ =
      -Superalgebra.grassmannTheta01 ℂ := by
    rw [Superalgebra.grassmannTheta01_def, Superalgebra.grassmannTheta0_mul_grassmannTheta1_eq_neg,
      neg_neg]
  have hmul_gen : ∀ g ∈ ({(1 : Grassmann2), Superalgebra.grassmannTheta0 ℂ,
      Superalgebra.grassmannTheta1 ℂ, Superalgebra.grassmannTheta01 ℂ} : Set Grassmann2),
      ∀ h ∈ ({(1 : Grassmann2), Superalgebra.grassmannTheta0 ℂ,
        Superalgebra.grassmannTheta1 ℂ, Superalgebra.grassmannTheta01 ℂ} : Set Grassmann2),
      g * h ∈ S := by
    rintro g (rfl | rfl | rfl | rfl) h (rfl | rfl | rfl | rfl)
    · simpa using h1
    · simpa using hθ0
    · simpa using hθ1
    · simpa using hθ01
    · simpa using hθ0
    · simp [hθ0sq]
    · rw [← Superalgebra.grassmannTheta01_def]; exact hθ01
    · rw [Superalgebra.grassmannTheta01_def, ← mul_assoc, hθ0sq, zero_mul]; exact S.zero_mem
    · simpa using hθ1
    · rw [hθ10]; exact S.neg_mem hθ01
    · simp [hθ1sq]
    · rw [Superalgebra.grassmannTheta01_def, ← mul_assoc, hθ10, neg_mul,
        Superalgebra.grassmannTheta01_def, mul_assoc, hθ1sq, mul_zero, neg_zero]; exact S.zero_mem
    · simpa using hθ01
    · rw [Superalgebra.grassmannTheta01_def, mul_assoc, hθ10, mul_neg,
        Superalgebra.grassmannTheta01_def, ← mul_assoc, hθ0sq, zero_mul, neg_zero]
      exact S.zero_mem
    · rw [Superalgebra.grassmannTheta01_def, mul_assoc, hθ1sq, mul_zero]; exact S.zero_mem
    · rw [← sq, Superalgebra.grassmannTheta01_sq]; exact S.zero_mem
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    intro a ha b hb
    refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact S.add_mem hu hv)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact S.smul_mem c hu) ha
    refine Submodule.span_induction (fun h hh ↦ hmul_gen g hg h hh) (by simp)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S.add_mem hu hv)
      (fun c u _ hu ↦ by rw [mul_smul_comm]; exact S.smul_mem c hu) hb
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem r h1
  | ι v =>
    have hv : ExteriorAlgebra.ι ℂ v =
        v.1 • Superalgebra.grassmannTheta0 ℂ + v.2 • Superalgebra.grassmannTheta1 ℂ := by
      rw [Superalgebra.grassmannTheta0_def, Superalgebra.grassmannTheta1_def,
        ← LinearMap.map_smul, ← LinearMap.map_smul, ← LinearMap.map_add]
      congr 1
      ext <;> simp
    rw [hv]
    exact S.add_mem (S.smul_mem v.1 hθ0) (S.smul_mem v.2 hθ1)
  | mul a b ha hb => exact hmul a ha b hb
  | add a b ha hb => exact S.add_mem ha hb

private noncomputable def grassmannToFun : Grassmann2 →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![grassmannAug x, grassmannAug (grassmannD0 x),
    grassmannAug (grassmannD1 x), grassmannAug (grassmannD1 (grassmannD0 x))]
  map_add' x y := by ext k; fin_cases k <;> simp
  map_smul' r x := by ext k; fin_cases k <;> simp

private noncomputable def grassmannInvFun : (Fin 4 → ℂ) →ₗ[ℂ] Grassmann2 where
  toFun c := c 0 • 1 + c 1 • Superalgebra.grassmannTheta0 ℂ +
    c 2 • Superalgebra.grassmannTheta1 ℂ + c 3 • Superalgebra.grassmannTheta01 ℂ
  map_add' c d := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r c := by simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]; rfl

/-- Coordinate isomorphism `ExteriorAlgebra ℂ (ℂ × ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)` in the basis
`(1, θ₀, θ₁, θ₀ θ₁)`. -/
noncomputable def grassmannCoords : ExteriorAlgebra ℂ (ℂ × ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearEquiv.ofLinearMap grassmannToFun grassmannInvFun
    (by
      ext c k
      have ha0 : grassmannAug (Superalgebra.grassmannTheta0 ℂ) = 0 := by
        rw [grassmannAug, Superalgebra.grassmannTheta0_def, Superalgebra.exteriorAugmentation_ι]
      have ha1 : grassmannAug (Superalgebra.grassmannTheta1 ℂ) = 0 := by
        rw [grassmannAug, Superalgebra.grassmannTheta1_def, Superalgebra.exteriorAugmentation_ι]
      have ha01 : grassmannAug (Superalgebra.grassmannTheta01 ℂ) = 0 := by
        rw [Superalgebra.grassmannTheta01_def, map_mul, ha0, zero_mul]
      fin_cases k <;>
        simp [grassmannToFun, grassmannInvFun, grassmannD0_one, grassmannD1_one,
          grassmannD0_theta0, grassmannD0_theta1, grassmannD1_theta0, grassmannD1_theta1,
          grassmannD0_theta01, grassmannD1_theta01, ha0, ha1, ha01])
    (by
      ext x
      have hx := mem_span_grassmann x
      change grassmannInvFun (grassmannToFun x) = x
      refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
        (fun u v _ _ hu hv ↦ by simp only [map_add, hu, hv])
        (fun r u _ hu ↦ by simp only [map_smul, hu]) hx
      have ha0 : grassmannAug (Superalgebra.grassmannTheta0 ℂ) = 0 := by
        rw [grassmannAug, Superalgebra.grassmannTheta0_def, Superalgebra.exteriorAugmentation_ι]
      have ha1 : grassmannAug (Superalgebra.grassmannTheta1 ℂ) = 0 := by
        rw [grassmannAug, Superalgebra.grassmannTheta1_def, Superalgebra.exteriorAugmentation_ι]
      have ha01 : grassmannAug (Superalgebra.grassmannTheta01 ℂ) = 0 := by
        rw [Superalgebra.grassmannTheta01_def, map_mul, ha0, zero_mul]
      rcases hg with rfl | rfl | rfl | rfl <;>
        simp [grassmannToFun, grassmannInvFun, grassmannD0_one, grassmannD1_one,
          grassmannD0_theta0, grassmannD0_theta1, grassmannD1_theta0, grassmannD1_theta1,
          grassmannD0_theta01, grassmannD1_theta01, ha0, ha1, ha01])

private lemma grassmannCoords_symm_apply (c : Fin 4 → ℂ) :
    grassmannCoords.symm c =
      c 0 • 1 + c 1 • Superalgebra.grassmannTheta0 ℂ +
        c 2 • Superalgebra.grassmannTheta1 ℂ + c 3 • Superalgebra.grassmannTheta01 ℂ := by
  rfl

private lemma grassmannCoords_mul (x y : ExteriorAlgebra ℂ (ℂ × ℂ)) :
    grassmannCoords (x * y) 0 = grassmannCoords x 0 * grassmannCoords y 0 ∧
      grassmannCoords (x * y) 1 =
        grassmannCoords x 0 * grassmannCoords y 1 + grassmannCoords x 1 * grassmannCoords y 0 ∧
      grassmannCoords (x * y) 2 =
        grassmannCoords x 0 * grassmannCoords y 2 + grassmannCoords x 2 * grassmannCoords y 0 ∧
      grassmannCoords (x * y) 3 =
        grassmannCoords x 0 * grassmannCoords y 3 + grassmannCoords x 3 * grassmannCoords y 0 +
          grassmannCoords x 1 * grassmannCoords y 2 -
            grassmannCoords x 2 * grassmannCoords y 1 := by
  have hx : x = grassmannCoords x 0 • 1 + grassmannCoords x 1 • Superalgebra.grassmannTheta0 ℂ +
      grassmannCoords x 2 • Superalgebra.grassmannTheta1 ℂ +
      grassmannCoords x 3 • Superalgebra.grassmannTheta01 ℂ := by
    simpa only [grassmannCoords_symm_apply] using (grassmannCoords.symm_apply_apply x).symm
  have hy : y = grassmannCoords y 0 • 1 + grassmannCoords y 1 • Superalgebra.grassmannTheta0 ℂ +
      grassmannCoords y 2 • Superalgebra.grassmannTheta1 ℂ +
      grassmannCoords y 3 • Superalgebra.grassmannTheta01 ℂ := by
    simpa only [grassmannCoords_symm_apply] using (grassmannCoords.symm_apply_apply y).symm
  have hθ0sq : Superalgebra.grassmannTheta0 ℂ * Superalgebra.grassmannTheta0 ℂ = 0 := by
    rw [← sq, Superalgebra.grassmannTheta0_sq]
  have hθ1sq : Superalgebra.grassmannTheta1 ℂ * Superalgebra.grassmannTheta1 ℂ = 0 := by
    rw [← sq, Superalgebra.grassmannTheta1_sq]
  have hθ10 : Superalgebra.grassmannTheta1 ℂ * Superalgebra.grassmannTheta0 ℂ =
      -Superalgebra.grassmannTheta01 ℂ := by
    rw [Superalgebra.grassmannTheta01_def, Superalgebra.grassmannTheta0_mul_grassmannTheta1_eq_neg,
      neg_neg]
  have h0_01 : Superalgebra.grassmannTheta0 ℂ * Superalgebra.grassmannTheta01 ℂ = 0 := by
    rw [Superalgebra.grassmannTheta01_def, ← mul_assoc, hθ0sq, zero_mul]
  have h01_0 : Superalgebra.grassmannTheta01 ℂ * Superalgebra.grassmannTheta0 ℂ = 0 := by
    rw [Superalgebra.grassmannTheta01_def, mul_assoc, hθ10, mul_neg,
      Superalgebra.grassmannTheta01_def, ← mul_assoc, hθ0sq, zero_mul, neg_zero]
  have h1_01 : Superalgebra.grassmannTheta1 ℂ * Superalgebra.grassmannTheta01 ℂ = 0 := by
    rw [Superalgebra.grassmannTheta01_def, ← mul_assoc, hθ10, neg_mul,
      Superalgebra.grassmannTheta01_def, mul_assoc, hθ1sq, mul_zero, neg_zero]
  have h01_1 : Superalgebra.grassmannTheta01 ℂ * Superalgebra.grassmannTheta1 ℂ = 0 := by
    rw [Superalgebra.grassmannTheta01_def, mul_assoc, hθ1sq, mul_zero]
  have h01sq : Superalgebra.grassmannTheta01 ℂ * Superalgebra.grassmannTheta01 ℂ = 0 := by
    rw [← sq, Superalgebra.grassmannTheta01_sq]
  have hprod : x * y = grassmannCoords.symm
      ![grassmannCoords x 0 * grassmannCoords y 0,
        grassmannCoords x 0 * grassmannCoords y 1 + grassmannCoords x 1 * grassmannCoords y 0,
        grassmannCoords x 0 * grassmannCoords y 2 + grassmannCoords x 2 * grassmannCoords y 0,
        grassmannCoords x 0 * grassmannCoords y 3 + grassmannCoords x 3 * grassmannCoords y 0 +
          grassmannCoords x 1 * grassmannCoords y 2 -
            grassmannCoords x 2 * grassmannCoords y 1] := by
    conv_lhs => rw [hx, hy]
    rw [grassmannCoords_symm_apply]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
      hθ0sq, hθ1sq, hθ10, h0_01, h01_0, h1_01, h01_1, h01sq, smul_zero, add_zero,
      ← Superalgebra.grassmannTheta01_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_add, add_smul, sub_smul, smul_neg]
    simp only [mul_comm (grassmannCoords y 0), mul_comm (grassmannCoords y 1),
      mul_comm (grassmannCoords y 2), mul_comm (grassmannCoords y 3)]
    abel
  rw [hprod, grassmannCoords.apply_symm_apply]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Scoped `ℓ¹` Grassmann norm on `ExteriorAlgebra ℂ (ℂ × ℂ)` (`∑ k, ‖grassmannCoords x k‖`). -/
noncomputable scoped instance instNormGrassmann : Norm (ExteriorAlgebra ℂ (ℂ × ℂ)) where
  norm x := ∑ k : Fin 4, ‖grassmannCoords x k‖

/-- Scoped `NormedRing` instance on `ExteriorAlgebra ℂ (ℂ × ℂ)` for the `ℓ¹` Grassmann norm. -/
noncomputable scoped instance instNormedRingGrassmann : NormedRing (ExteriorAlgebra ℂ (ℂ × ℂ)) :=
  have core : NormedSpace.Core ℂ (ExteriorAlgebra ℂ (ℂ × ℂ)) :=
    { norm_nonneg := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      norm_eq_zero_iff := fun x ↦ by
        change ∑ k : Fin 4, ‖grassmannCoords x k‖ = 0 ↔ x = 0
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ norm_nonneg _)]
        simp only [Finset.mem_univ, true_implies, norm_eq_zero]
        exact ⟨fun hk ↦ grassmannCoords.injective (by ext k; simp [hk k]),
          fun hx k ↦ by simp [hx]⟩
      norm_triangle := fun x y ↦ by
        change ∑ k : Fin 4, ‖grassmannCoords (x + y) k‖ ≤
          ∑ k : Fin 4, ‖grassmannCoords x k‖ + ∑ k : Fin 4, ‖grassmannCoords y k‖
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simpa only [map_add, Pi.add_apply] using norm_add_le _ _
      norm_smul := fun c x ↦ by
        change ∑ k : Fin 4, ‖grassmannCoords (c • x) k‖ =
          ‖c‖ * ∑ k : Fin 4, ‖grassmannCoords x k‖
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simpa only [map_smul, Pi.smul_apply] using norm_smul c (grassmannCoords x k) }
  { NormedAddCommGroup.ofCore core,
      (inferInstance : Ring (ExteriorAlgebra ℂ (ℂ × ℂ))) with
    norm_mul_le := fun x y ↦ by
      change ∑ k : Fin 4, ‖grassmannCoords (x * y) k‖ ≤
        (∑ k : Fin 4, ‖grassmannCoords x k‖) * (∑ k : Fin 4, ‖grassmannCoords y k‖)
      obtain ⟨h0, h1, h2, h3⟩ := grassmannCoords_mul x y
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3]
      have ha0 : ‖grassmannCoords x 0 * grassmannCoords y 0‖ ≤
          ‖grassmannCoords x 0‖ * ‖grassmannCoords y 0‖ := norm_mul_le _ _
      have ha1 : ‖grassmannCoords x 0 * grassmannCoords y 1 +
            grassmannCoords x 1 * grassmannCoords y 0‖ ≤
          ‖grassmannCoords x 0‖ * ‖grassmannCoords y 1‖ +
            ‖grassmannCoords x 1‖ * ‖grassmannCoords y 0‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      have ha2 : ‖grassmannCoords x 0 * grassmannCoords y 2 +
            grassmannCoords x 2 * grassmannCoords y 0‖ ≤
          ‖grassmannCoords x 0‖ * ‖grassmannCoords y 2‖ +
            ‖grassmannCoords x 2‖ * ‖grassmannCoords y 0‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      have ha3 : ‖grassmannCoords x 0 * grassmannCoords y 3 +
            grassmannCoords x 3 * grassmannCoords y 0 +
            grassmannCoords x 1 * grassmannCoords y 2 -
            grassmannCoords x 2 * grassmannCoords y 1‖ ≤
          ‖grassmannCoords x 0‖ * ‖grassmannCoords y 3‖ +
            ‖grassmannCoords x 3‖ * ‖grassmannCoords y 0‖ +
            ‖grassmannCoords x 1‖ * ‖grassmannCoords y 2‖ +
            ‖grassmannCoords x 2‖ * ‖grassmannCoords y 1‖ := by
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans ?_) (norm_mul_le _ _)
        exact add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _)
      have hpos : ∀ i j : Fin 4, 0 ≤ ‖grassmannCoords x i‖ * ‖grassmannCoords y j‖ :=
        fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [hpos 1 1, hpos 1 3, hpos 2 2, hpos 2 3, hpos 3 1, hpos 3 2, hpos 3 3] }

/-- Scoped `NormedSpace ℂ` instance on `ExteriorAlgebra ℂ (ℂ × ℂ)` for the `ℓ¹` Grassmann norm. -/
noncomputable scoped instance instNormedSpaceComplexGrassmann :
    NormedSpace ℂ (ExteriorAlgebra ℂ (ℂ × ℂ)) where
  norm_smul_le c x := by
    change ∑ k : Fin 4, ‖grassmannCoords (c • x) k‖ ≤
      ‖c‖ * ∑ k : Fin 4, ‖grassmannCoords x k‖
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul]

/-- Scoped `NormedAlgebra ℝ` instance on `ExteriorAlgebra ℂ (ℂ × ℂ)`. -/
noncomputable scoped instance instNormedAlgebraRealGrassmann :
    NormedAlgebra ℝ (ExteriorAlgebra ℂ (ℂ × ℂ)) :=
  NormedAlgebra.mk fun r x ↦ by
    change ∑ k : Fin 4, ‖grassmannCoords (r • x) k‖ ≤
      ‖r‖ * ∑ k : Fin 4, ‖grassmannCoords x k‖
    have hr : (r • x : ExteriorAlgebra ℂ (ℂ × ℂ)) = (r : ℂ) • x := by
      rw [← smul_one_smul ℂ r x]
      simp
    rw [hr, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Concrete free bosonic+fermionic STM trace Lagrangian on `2 × 2` Grassmann-valued matrices:
`L_free = (1/2) Tr(q̇_B²) + Tr(q̇_F₀ q̇_F₁)`. -/
noncomputable def freeTraceLagrangian {d : ℕ}
    (vB : Matrix (Fin d) (Fin d) (ExteriorAlgebra ℂ (ℂ × ℂ)))
    (vF : Fin 2 → Matrix (Fin d) (Fin d) (ExteriorAlgebra ℂ (ℂ × ℂ))) :
    ExteriorAlgebra ℂ (ℂ × ℂ) :=
  ((1 / 2 : ℂ) • (vB * vB)).trace + (vF 0 * vF 1).trace

/-- Definitional formula for `freeTraceLagrangian`. -/
theorem freeTraceLagrangian_def {d : ℕ}
    (vB : Matrix (Fin d) (Fin d) (ExteriorAlgebra ℂ (ℂ × ℂ)))
    (vF : Fin 2 → Matrix (Fin d) (Fin d) (ExteriorAlgebra ℂ (ℂ × ℂ))) :
    freeTraceLagrangian vB vF = ((1 / 2 : ℂ) • (vB * vB)).trace + (vF 0 * vF 1).trace := by rfl

/-- Concrete bosonic position curve on `2 × 2` matrices over `ExteriorAlgebra ℂ (ℂ × ℂ)`. -/
noncomputable def freeQ_B (τ : ℝ) : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (ℂ × ℂ)) :=
  Matrix.single 0 1 (1 : ExteriorAlgebra ℂ (ℂ × ℂ)) +
    (τ : ℂ) • Matrix.single 1 0 (1 : ExteriorAlgebra ℂ (ℂ × ℂ))

/-- Concrete bosonic momentum curve on `2 × 2` matrices over `ExteriorAlgebra ℂ (ℂ × ℂ)`. -/
noncomputable def freeP_B (_τ : ℝ) : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (ℂ × ℂ)) :=
  Matrix.single 1 0 (1 : ExteriorAlgebra ℂ (ℂ × ℂ))

/-- Concrete fermionic position curves on `2 × 2` matrices over `ExteriorAlgebra ℂ (ℂ × ℂ)`. -/
noncomputable def freeQ_F (r : Fin 2) (τ : ℝ) :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (ℂ × ℂ)) :=
  match r with
  | 0 => Matrix.single 0 1 (Superalgebra.grassmannTheta0 ℂ) +
      (τ : ℂ) • Matrix.single 0 0 (Superalgebra.grassmannTheta0 ℂ)
  | 1 => Matrix.single 1 0 (Superalgebra.grassmannTheta1 ℂ) +
      (τ : ℂ) • Matrix.single 1 1 (Superalgebra.grassmannTheta1 ℂ)

/-- Concrete fermionic momentum curves on `2 × 2` matrices over `ExteriorAlgebra ℂ (ℂ × ℂ)`. -/
noncomputable def freeP_F (r : Fin 2) (_τ : ℝ) :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (ℂ × ℂ)) :=
  match r with
  | 0 => Matrix.single 1 1 (Superalgebra.grassmannTheta1 ℂ)
  | 1 => Matrix.single 0 0 (-Superalgebra.grassmannTheta0 ℂ)

/-- Concrete non-trivial Grassmann-matrix realization of `adlerMillardCharge_conservation` on
`ExteriorAlgebra ℂ (ℂ × ℂ)` with `d = 2, nb = 1, nf = 2`: the charge has nonzero fermionic soul
`-(θ₀ θ₁)` at `(0, 1)` and every entry has zero derivative along the free STM Euler–Lagrange
trajectory. -/
theorem concreteGrassmann_adlerMillard_nonzero_and_conserved (τ : ℝ) :
    adlerMillardCharge (fun _ : Fin 1 ↦ freeQ_B τ) (fun _ : Fin 1 ↦ freeP_B τ)
        (fun r ↦ freeQ_F r τ) (fun r ↦ freeP_F r τ) 0 1 =
      -(Superalgebra.grassmannTheta0 ℂ * Superalgebra.grassmannTheta1 ℂ) ∧
    adlerMillardCharge (fun _ : Fin 1 ↦ freeQ_B τ) (fun _ : Fin 1 ↦ freeP_B τ)
        (fun r ↦ freeQ_F r τ) (fun r ↦ freeP_F r τ) ≠ 0 ∧
    ∀ i j : Fin 2,
      deriv (fun s ↦ adlerMillardCharge (fun _ : Fin 1 ↦ freeQ_B s)
        (fun _ : Fin 1 ↦ freeP_B s) (fun r ↦ freeQ_F r s) (fun r ↦ freeP_F r s) i j) τ = 0 := by
  let 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ × ℂ))
  have hθ0 : Superalgebra.grassmannTheta0 ℂ ∈ 𝒜 1 := Superalgebra.grassmannTheta0_mem_one ℂ
  have hθ1 : Superalgebra.grassmannTheta1 ℂ ∈ 𝒜 1 := Superalgebra.grassmannTheta1_mem_one ℂ
  have h1 : (1 : ExteriorAlgebra ℂ (ℂ × ℂ)) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
  have h01 : adlerMillardCharge (fun _ : Fin 1 ↦ freeQ_B τ) (fun _ : Fin 1 ↦ freeP_B τ)
      (fun r ↦ freeQ_F r τ) (fun r ↦ freeP_F r τ) 0 1 =
      -(Superalgebra.grassmannTheta0 ℂ * Superalgebra.grassmannTheta1 ℂ) := by
    simp only [adlerMillardCharge, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, freeQ_B, freeP_B, freeQ_F, freeP_F,
      Matrix.single_apply, Matrix.smul_apply]
    simp only [Fin.reduceEq, and_false, and_self, and_true, ↓reduceIte, smul_zero, add_zero,
      zero_add, mul_zero, zero_mul, sub_zero, neg_zero]
  refine ⟨h01, ?_, ?_⟩
  · intro hzero
    have h01z : -(Superalgebra.grassmannTheta0 ℂ * Superalgebra.grassmannTheta1 ℂ) = 0 := by
      rw [← h01, hzero, Matrix.zero_apply]
    rw [neg_eq_zero, ← Superalgebra.grassmannTheta01_def] at h01z
    exact Superalgebra.grassmannTheta01_ne_zero ℂ h01z
  · refine adlerMillardCharge_conservation (A := ExteriorAlgebra ℂ (ℂ × ℂ)) 𝒜 (τ := τ)
      (dqB := fun _ ↦ freeP_B 0) (dpB := fun _ ↦ 0)
      (dqF := fun r ↦ match r with
        | 0 => Matrix.single 0 0 (Superalgebra.grassmannTheta0 ℂ)
        | 1 => Matrix.single 1 1 (Superalgebra.grassmannTheta1 ℂ))
      (dpF := fun _ ↦ 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _ i j
      have hderiv := (((hasDerivAt_id' τ).ofReal_comp).smul_const
        (Matrix.single 1 0 (1 : ExteriorAlgebra ℂ (ℂ × ℂ)) i j)).const_add
        (Matrix.single 0 1 (1 : ExteriorAlgebra ℂ (ℂ × ℂ)) i j)
      rw [Complex.ofReal_one, one_smul] at hderiv
      exact hderiv
    · intro _ i j
      exact hasDerivAt_const τ (freeP_B 0 i j)
    · intro r i j
      fin_cases r
      · have hderiv := (((hasDerivAt_id' τ).ofReal_comp).smul_const
          (Matrix.single 0 0 (Superalgebra.grassmannTheta0 ℂ) i j)).const_add
          (Matrix.single 0 1 (Superalgebra.grassmannTheta0 ℂ) i j)
        rw [Complex.ofReal_one, one_smul] at hderiv
        exact hderiv
      · have hderiv := (((hasDerivAt_id' τ).ofReal_comp).smul_const
          (Matrix.single 1 1 (Superalgebra.grassmannTheta1 ℂ) i j)).const_add
          (Matrix.single 1 0 (Superalgebra.grassmannTheta1 ℂ) i j)
        rw [Complex.ofReal_one, one_smul] at hderiv
        exact hderiv
    · intro r i j; exact hasDerivAt_const τ (freeP_F r τ i j)
    · intro _ i j
      simp only [freeP_B, Matrix.single_apply]
      split_ifs <;> simp [h1]
    · intro _ i j; exact Submodule.zero_mem _
    · intro r i j
      fin_cases r <;> simp only [freeQ_F, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
      · refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_) <;> split_ifs <;>
          simp [hθ0]
      · refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_) <;> split_ifs <;>
          simp [hθ1]
    · intro r i j
      fin_cases r <;> simp only [freeP_F, Matrix.single_apply] <;> split_ifs <;>
        simp [hθ0, hθ1]
    · intro r i j
      fin_cases r <;> simp only [Matrix.single_apply] <;> split_ifs <;>
        simp [hθ0, hθ1]
    · intro r i j; exact Submodule.zero_mem _
    · intro Λ
      let ΛA : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (ℂ × ℂ)) := Λ.map (algebraMap ℂ _)
      have hB : (freeP_B τ * (ΛA * freeP_B 0 - freeP_B 0 * ΛA)).trace = 0 := by
        rw [freeP_B, freeP_B, Matrix.mul_sub, Matrix.trace_sub,
          trace_single_mul, trace_single_mul]
        simp [Matrix.mul_apply]
      have hF : (freeP_F 0 τ * (ΛA * Matrix.single 0 0 (Superalgebra.grassmannTheta0 ℂ) -
              Matrix.single 0 0 (Superalgebra.grassmannTheta0 ℂ) * ΛA)).trace +
            (freeP_F 1 τ * (ΛA * Matrix.single 1 1 (Superalgebra.grassmannTheta1 ℂ) -
              Matrix.single 1 1 (Superalgebra.grassmannTheta1 ℂ) * ΛA)).trace = 0 := by
        rw [freeP_F, freeP_F, trace_single_mul_gen, trace_single_mul_gen]
        simp [Matrix.sub_apply, Matrix.mul_apply]
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.zero_mul, zero_add]
      rw [hB, zero_add]
      exact hF

end GrassmannConcrete

end AdlerMillard

end Papers.arxiv_2603_05018

