module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Usman Ali, Torsten Meier, Sina
   Ober-Blöbaum, "Cayley Commutator-free Methods for Krotov-Type Algorithms in Quantum Optimal
   Control", arXiv:2603.11697, https://arxiv.org/abs/2603.11697. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2603_11697.CayleyLieGroup
public import Papers.arxiv_2603_11697.KrotovOptimalControl

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Concrete Counterexample Witnesses for Compiled-Source Discrepancies

This module formalizes four concrete `2 × 2` (`Fin 2`) mathematical counterexample witnesses for
the compiled-source sign and basis discrepancies in Boris Wembe, Usman Ali, Torsten Meier, and Sina
Ober-Blöbaum, *Cayley Commutator-free Methods for Krotov-Type Algorithms in Quantum Optimal
Control* (`arXiv:2603.11697`, `main_arxiv.tex`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cayley transform sign convention (`eqs. (7), (16)` vs `Lemma 1`, `eq. (17)`)**
   (`errata_witness_cayley_sign_ne`): for the `2 × 2` skew-Hermitian generator
   `A = diag(i, 0)` and trajectory `Ω(t) = -t A`, `Y(t) = cayleyNeg (Ω(t))` satisfies
   `Y'(0) = A * Y(0)` with `Ω(0) = 0`, yet `Ω'(0) = -A ≠ A` (whereas `cayleyPos` satisfies
   Lemma 1 with `Ω₊'(0) = A`).
2. **3-stage CFC node-basis vs Legendre-moment basis (`eqs. (10), (13)–(14), (22)–(23)` vs
   `eqs. (19)–(20)`)** (`errata_witness_cfc_node_basis_first_order_mismatch`): for the linear
   skew-Hermitian generator `A(s) = s diag(i, 0)`, summing the raw node-basis stage operators
   `cfcStageOp1 A 0 dt + cfcStageOp2 A 0 dt + cfcStageOp3 A 0 dt` yields `(dt² c₁) diag(i, 0)`
   instead of `∫₀^{dt} A(s) ds = (dt² / 2) diag(i, 0)` (which equals the Legendre-moment sum
   `Ω₁ + Ω₂ + Ω₃ = A₁`).
3. **Cayley–Magnus recursion sign for `m = 3` (`eq. (18)`)**
   (`errata_witness_cayley_magnus_m3_sign_ne`): for `A(t) = J₀ + t K₀` with non-commuting
   `2 × 2` skew-Hermitian matrices `J₀ = diag(i, 0)` and `K₀ = [[0, 1], [-1, 0]]`, the `-(1/2)`
   commutator integral `-(1/2) ∫₀¹ [Ω₂(ξ), A(ξ)] dξ` required by Lemma 1 differs from the `+(1/2)`
   sign printed in `eq. (18)` for `m ≥ 3`.
4. **Krotov running penalty reference (`eqs. (2), (4c)` vs `Algorithm 1`, `eq. (5)`)**
   (`errata_witness_krotov_incremental_vs_absolute`): on a 1-control `2 × 2` qubit system with
   `H₀ = 0`, `H₁ = diag(1, -1)`, `T = 1`, `α₁ = 1`, `ψ₀ = ψ_T = e₀`, and `u_old(t) = 1`,
   `krotovControlUpdate` yields `u_new(0) = 1 ≠ 0` (making `u_old = 1` an exact fixed point of
   Algorithm 1 despite violating Pontryagin stationarity `u* = 0` and carrying positive running
   cost `1 / 2 > 0`).
-/

public section

open Complex Matrix Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_11697

section MatrixHelpers

open scoped Matrix.Norms.Elementwise

/-- Local `ENormedAddMonoid` instance on `2 × 2` complex matrices from elementwise norm. -/
noncomputable local instance instENormedAddMonoidMatrixFin2 :
    ENormedAddMonoid (Matrix (Fin 2) (Fin 2) ℂ) :=
  NormedAddGroup.toENormedAddMonoid

private noncomputable def skewMatJ0 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 0; 0, 0]

private noncomputable def skewMatK0 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

private noncomputable def hermMatZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

private lemma isSkewHermitian_skewMatJ0 : IsSkewHermitian skewMatJ0 := by
  rw [isSkewHermitian_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewMatJ0]

private lemma isSkewHermitian_skewMatK0 : IsSkewHermitian skewMatK0 := by
  rw [isSkewHermitian_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewMatK0]

private lemma isHermitian_hermMatZ : hermMatZ.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermMatZ]

private lemma comm_skewMatJ0_K0 :
    skewMatJ0 * skewMatK0 - skewMatK0 * skewMatJ0 = !![0, Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewMatJ0, skewMatK0]

private lemma comm_comm_J0_K0_J0 :
    (skewMatJ0 * skewMatK0 - skewMatK0 * skewMatJ0) * skewMatJ0 -
      skewMatJ0 * (skewMatJ0 * skewMatK0 - skewMatK0 * skewMatJ0) = skewMatK0 := by
  rw [comm_skewMatJ0_K0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewMatJ0, skewMatK0]

private lemma comm_comm_J0_K0_K0 :
    (skewMatJ0 * skewMatK0 - skewMatK0 * skewMatJ0) * skewMatK0 -
      skewMatK0 * (skewMatJ0 * skewMatK0 - skewMatK0 * skewMatJ0) =
      !![-2 * Complex.I, 0; 0, 2 * Complex.I] := by
  rw [comm_skewMatJ0_K0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewMatK0, two_mul, sub_eq_add_neg]

private lemma integral_pow_smul_const_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (t : ℝ) :
    ∫ ξ in (0 : ℝ)..t, ((ξ ^ k : ℝ) : ℂ) • M =
      ((t ^ (k + 1) / ((k : ℝ) + 1) : ℝ) : ℂ) • M := by
  have h1 : (fun ξ : ℝ ↦ ((ξ ^ k : ℝ) : ℂ) • M) = fun ξ : ℝ ↦ (ξ ^ k : ℝ) • M := rfl
  rw [h1, intervalIntegral.integral_smul_const, integral_pow]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    sub_zero]
  rfl

private lemma intervalIntegrable_pow_smul_const_fin2
    (M : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (t : ℝ) :
    IntervalIntegrable (fun ξ : ℝ ↦ ((ξ ^ k : ℝ) : ℂ) • M) MeasureTheory.volume 0 t :=
  ((Complex.continuous_ofReal.comp (continuous_pow k)).smul continuous_const).intervalIntegrable 0 t

end MatrixHelpers

/-! ### Witness 1: Cayley Transform Sign Convention (`eqs. (7), (16)` vs `Lemma 1`, `eq. (17)`) -/

section Witness1CayleySign

private lemma one_sub_half_I_mul_ne_zero (t : ℝ) :
    (1 : ℂ) - (t : ℂ) * (Complex.I / 2) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma cayleyNeg_neg_smul_skewMatJ0 (t : ℝ) :
    cayleyNeg (((-t : ℝ) : ℂ) • skewMatJ0) =
      !![(1 + (t : ℂ) * (Complex.I / 2)) / (1 - (t : ℂ) * (Complex.I / 2)), 0; 0, 1] := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := 1 + (1 / 2 : ℂ) • (((-t : ℝ) : ℂ) • skewMatJ0)
  let Minv : Matrix (Fin 2) (Fin 2) ℂ := !![(1 - (t : ℂ) * (Complex.I / 2))⁻¹, 0; 0, 1]
  have hne := one_sub_half_I_mul_ne_zero t
  have hMinv : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · suffices (1 + -(2⁻¹ * ((t : ℂ) * Complex.I))) * (1 - (t : ℂ) * (Complex.I / 2))⁻¹ = 1 by
        simpa [M, Minv, skewMatJ0, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : (1 : ℂ) + -(2⁻¹ * ((t : ℂ) * Complex.I)) =
          1 - (t : ℂ) * (Complex.I / 2) := by ring
      rw [h1, mul_inv_cancel₀ hne]
    · simp [M, Minv, skewMatJ0, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [M, Minv, skewMatJ0, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [M, Minv, skewMatJ0, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv_eq : M⁻¹ = Minv := Matrix.inv_eq_right_inv hMinv
  rw [cayleyNeg_def]
  change M⁻¹ * (1 - (1 / 2 : ℂ) • (((-t : ℝ) : ℂ) • skewMatJ0)) = _
  rw [hinv_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Minv, skewMatJ0, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, of_apply,
      cons_val_zero, cons_val_one, ofReal_neg, smul_eq_mul, mul_zero,
      mul_one, div_eq_inv_mul, ↓reduceIte]
    ring
  · simp [Minv, skewMatJ0, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Minv, skewMatJ0, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Minv, skewMatJ0, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hasDerivAt_cayleyEntry_zero :
    HasDerivAt
      (fun t : ℝ ↦ ((1 : ℂ) + (t : ℂ) * (Complex.I / 2)) / (1 - (t : ℂ) * (Complex.I / 2)))
      Complex.I 0 := by
  have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hnum : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * (Complex.I / 2))
      (Complex.I / 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℂ)).add (ht.mul_const (Complex.I / 2)) using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ) * (Complex.I / 2))
      (-(Complex.I / 2)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub (ht.mul_const (Complex.I / 2)) using 1
    ring
  have hdiv := hnum.div hden (by norm_num : (1 : ℂ) - (0 : ℝ) * (Complex.I / 2) ≠ 0)
  convert hdiv using 1
  simp only [ofReal_zero, zero_mul, sub_zero, add_zero, one_pow, div_one]
  ring

/-- **Witness 1 (`eqs. (7), (16)` vs `Lemma 1`, `eq. (17)`)**:
With `Cay(B) = (I + B/2)⁻¹ (I - B/2)` (`cayleyNeg`, eqs. (7) and (16)), the skew-Hermitian curve
`Ω(t) = -t A` for `A = diag(i, 0)` satisfies `Ω(0) = 0` and `Y'(0) = A * Y(0)` where
`Y(t) = Cay(Ω(t))`, yet `Ω'(0) = -A ≠ A = A - (1/2)[Ω(0), A] - (1/4) Ω(0) A Ω(0)`.
In contrast, `eq_cayleyNeg_deriv_of_hasDerivAt` gives `Ω'(0) = -A`, while `cayleyPos` satisfies
Lemma 1 (`Ω₊'(0) = A`). -/
theorem errata_witness_cayley_sign_ne :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 0]
    let Ω : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ ((-t : ℝ) : ℂ) • A
    let Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ cayleyNeg (Ω t)
    IsSkewHermitian A ∧
      (∀ t, IsSkewHermitian (Ω t)) ∧
      Ω 0 = 0 ∧
      HasDerivAt Ω (-A) 0 ∧
      HasDerivAt Y (A * Y 0) 0 ∧
      -A ≠ A - (1 / 2 : ℂ) • (Ω 0 * A - A * Ω 0) - (1 / 4 : ℂ) • (Ω 0 * A * Ω 0) := by
  dsimp only
  change IsSkewHermitian skewMatJ0 ∧
    (∀ t, IsSkewHermitian (((-t : ℝ) : ℂ) • skewMatJ0)) ∧
    (((-0 : ℝ) : ℂ) • skewMatJ0) = 0 ∧
    HasDerivAt (fun t : ℝ ↦ ((-t : ℝ) : ℂ) • skewMatJ0) (-skewMatJ0) 0 ∧
    HasDerivAt (fun t : ℝ ↦ cayleyNeg (((-t : ℝ) : ℂ) • skewMatJ0))
      (skewMatJ0 * cayleyNeg (((-0 : ℝ) : ℂ) • skewMatJ0)) 0 ∧
    -skewMatJ0 ≠
      skewMatJ0 -
        (1 / 2 : ℂ) • ((((-0 : ℝ) : ℂ) • skewMatJ0) * skewMatJ0 -
          skewMatJ0 * (((-0 : ℝ) : ℂ) • skewMatJ0)) -
        (1 / 4 : ℂ) • ((((-0 : ℝ) : ℂ) • skewMatJ0) * skewMatJ0 * (((-0 : ℝ) : ℂ) • skewMatJ0))
  refine ⟨isSkewHermitian_skewMatJ0,
    fun t ↦ isSkewHermitian_skewMatJ0.smul_real (-t),
    by simp, ?_, ?_, ?_⟩
  · refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have ht : HasDerivAt (fun t : ℝ ↦ ((-t : ℝ) : ℂ)) (-1) 0 := by
      have ht0 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).neg
      convert ht0 using 1
      · ext t
        simp
      · simp
    simpa using ht.smul_const (skewMatJ0 i j)
  · have hY_eq : (fun t : ℝ ↦ cayleyNeg (((-t : ℝ) : ℂ) • skewMatJ0)) =
        fun t : ℝ ↦
          !![(1 + (t : ℂ) * (Complex.I / 2)) / (1 - (t : ℂ) * (Complex.I / 2)), 0; 0, 1] :=
      funext cayleyNeg_neg_smul_skewMatJ0
    have hY0 : skewMatJ0 * cayleyNeg (((-0 : ℝ) : ℂ) • skewMatJ0) = skewMatJ0 := by
      simp [cayleyNeg_zero]
    rw [hY_eq, hY0]
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [skewMatJ0] using hasDerivAt_cayleyEntry_zero
    · simpa [skewMatJ0] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · simpa [skewMatJ0] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · simpa [skewMatJ0] using hasDerivAt_const (0 : ℝ) (1 : ℂ)
  · simp only [neg_zero, ofReal_zero, zero_smul, zero_mul, mul_zero, sub_self, smul_zero, sub_zero]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.neg_apply, skewMatJ0, of_apply, cons_val_zero] at h00
    have him := congrArg Complex.im h00
    norm_num at him

/-- Companion check for Witness 1: `eq_cayleyNeg_deriv_of_hasDerivAt` derives `Ω'(0) = -A`, while
`eq_cayleyPos_deriv_of_hasDerivAt` applied to `Ω₊(t) = t A` (`cayleyPos (Ω₊ t) = Y t`) recovers
Lemma 1 (`Ω₊'(0) = A`). -/
theorem errata_witness_cayley_pos_vs_neg_ode :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 0]
    let Ω : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ ((-t : ℝ) : ℂ) • A
    let Ωpos : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ (t : ℂ) • A
    let Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ cayleyNeg (Ω t)
    (∀ t, Y t = cayleyPos (Ωpos t)) ∧
      IsUnit (1 + (1 / 2 : ℂ) • Ω 0).det ∧
      IsUnit (1 - (1 / 2 : ℂ) • Ωpos 0).det := by
  dsimp only
  refine ⟨fun t ↦ ?_, by simp, by simp⟩
  have hneg : -((t : ℂ) • !![Complex.I, 0; 0, 0]) = ((-t : ℝ) : ℂ) • !![Complex.I, 0; 0, 0] := by
    simp [neg_smul]
  rw [← cayleyNeg_neg, hneg]

end Witness1CayleySign

/-! ### Witness 2: 3-Stage CFC Node-Basis vs Legendre-Moment Basis
(`eqs. (10), (13)–(14), (22)–(23)` vs `eqs. (19)–(20)`) -/

section Witness2CfcNodeBasis

open scoped Matrix.Norms.Elementwise

/-- Local `ENormedAddMonoid` instance on `2 × 2` complex matrices for Witness 2 integrals. -/
noncomputable local instance instENormedAddMonoidMatrixFin2W2 :
    ENormedAddMonoid (Matrix (Fin 2) (Fin 2) ℂ) :=
  NormedAddGroup.toENormedAddMonoid

/-- For a linear generator `A(s) = s M`, summing the three raw node-evaluation stage operators
`cfcStageOp1 A 0 dt + cfcStageOp2 A 0 dt + cfcStageOp3 A 0 dt` produces `(dt² c₁) M` rather than
the midpoint/Gauss–Legendre integral `(dt² / 2) M`. -/
theorem cfcStageOp_sum_linear_gen {n : Type*} (M : Matrix n n ℂ) (dt : ℝ) :
    cfcStageOp1 (fun s : ℝ ↦ (s : ℂ) • M) 0 dt +
      cfcStageOp2 (fun s : ℝ ↦ (s : ℂ) • M) 0 dt +
      cfcStageOp3 (fun s : ℝ ↦ (s : ℂ) • M) 0 dt =
    ((dt ^ 2 * cfcNode1 : ℝ) : ℂ) • M := by
  have hcol1 := cfcAlpha_col1_sum
  have hcol2 := cfcAlpha_col2_sum
  change
    (((dt * cfcAlpha11 : ℝ) : ℂ) • ((0 + cfcNode1 * dt : ℝ) : ℂ) • M +
        ((dt * cfcAlpha12 : ℝ) : ℂ) • ((0 + cfcNode2 * dt : ℝ) : ℂ) • M) +
      (((dt * cfcAlpha21 : ℝ) : ℂ) • ((0 + cfcNode1 * dt : ℝ) : ℂ) • M +
        ((dt * cfcAlpha22 : ℝ) : ℂ) • ((0 + cfcNode2 * dt : ℝ) : ℂ) • M) +
      (((dt * cfcAlpha31 : ℝ) : ℂ) • ((0 + cfcNode1 * dt : ℝ) : ℂ) • M +
        ((dt * cfcAlpha32 : ℝ) : ℂ) • ((0 + cfcNode2 * dt : ℝ) : ℂ) • M) =
    ((dt ^ 2 * cfcNode1 : ℝ) : ℂ) • M
  simp only [zero_add, smul_smul]
  rw [← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
  congr 1
  have h1 : (cfcAlpha11 : ℂ) + (cfcAlpha21 : ℂ) + (cfcAlpha31 : ℂ) = 1 := by
    exact_mod_cast hcol1
  have h2 : (cfcAlpha12 : ℂ) + (cfcAlpha22 : ℂ) + (cfcAlpha32 : ℂ) = 0 := by
    exact_mod_cast hcol2
  simp only [ofReal_mul, ofReal_pow]
  linear_combination ((dt : ℂ) ^ 2 * (cfcNode1 : ℂ)) * h1 +
    ((dt : ℂ) ^ 2 * (cfcNode2 : ℂ)) * h2

/-- **Witness 2 (`eqs. (10), (13)–(14), (22)–(23)` vs `eqs. (19)–(20)`)**:
For the linear time-dependent skew-Hermitian generator `A(s) = s diag(i, 0)`, applying the 3-stage
weights `(α_{ij})` directly to raw node evaluations `(A(t + c₁ dt), A(t + c₂ dt))` yields
`cfcStageOp1 A 0 1 + cfcStageOp2 A 0 1 + cfcStageOp3 A 0 1 = c₁ diag(i, 0)` at `dt = 1`, whereas
the exact Magnus integral `∫₀¹ A(s) ds` (and the Legendre-moment sum `Ω₁ + Ω₂ + Ω₃ = A₁`) equals
`(1 / 2) diag(i, 0)`. Since `c₁ = 1/2 - √3/6 ≠ 1/2`, the raw node-basis stage formula fails
even 2nd-order quadrature consistency. -/
theorem errata_witness_cfc_node_basis_first_order_mismatch :
    let J₀ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 0]
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ (s : ℂ) • J₀
    (∀ s, IsSkewHermitian (A s)) ∧
      (∀ dt : ℝ, cfcStageOp1 A 0 dt + cfcStageOp2 A 0 dt + cfcStageOp3 A 0 dt =
        ((dt ^ 2 * cfcNode1 : ℝ) : ℂ) • J₀) ∧
      (∀ dt : ℝ, ∫ s in (0 : ℝ)..dt, A s = ((dt ^ 2 / 2 : ℝ) : ℂ) • J₀) ∧
      cfcStageOp1 A 0 1 + cfcStageOp2 A 0 1 + cfcStageOp3 A 0 1 ≠ ((1 / 2 : ℝ) : ℂ) • J₀ ∧
      cfcStageOp1 A 0 1 + cfcStageOp2 A 0 1 + cfcStageOp3 A 0 1 ≠ ∫ s in (0 : ℝ)..(1 : ℝ), A s := by
  dsimp only
  change (∀ s : ℝ, IsSkewHermitian ((s : ℂ) • skewMatJ0)) ∧
    (∀ dt : ℝ, cfcStageOp1 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 dt +
      cfcStageOp2 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 dt +
      cfcStageOp3 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 dt =
      ((dt ^ 2 * cfcNode1 : ℝ) : ℂ) • skewMatJ0) ∧
    (∀ dt : ℝ, ∫ s in (0 : ℝ)..dt, (s : ℂ) • skewMatJ0 = ((dt ^ 2 / 2 : ℝ) : ℂ) • skewMatJ0) ∧
    cfcStageOp1 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 1 +
      cfcStageOp2 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 1 +
      cfcStageOp3 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 1 ≠ ((1 / 2 : ℝ) : ℂ) • skewMatJ0 ∧
    cfcStageOp1 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 1 +
      cfcStageOp2 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 1 +
      cfcStageOp3 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 1 ≠
      ∫ s in (0 : ℝ)..(1 : ℝ), (s : ℂ) • skewMatJ0
  have hint : ∀ dt : ℝ,
      ∫ s in (0 : ℝ)..dt, (s : ℂ) • skewMatJ0 = ((dt ^ 2 / 2 : ℝ) : ℂ) • skewMatJ0 := by
    intro dt
    have h1 : (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) =
        fun s : ℝ ↦ ((s ^ 1 : ℝ) : ℂ) • skewMatJ0 := by
      ext s; simp
    rw [h1, integral_pow_smul_const_fin2]
    norm_num
  have hne : cfcStageOp1 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 1 +
      cfcStageOp2 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 1 +
      cfcStageOp3 (fun s : ℝ ↦ (s : ℂ) • skewMatJ0) 0 1 ≠ ((1 / 2 : ℝ) : ℂ) • skewMatJ0 := by
    rw [cfcStageOp_sum_linear_gen]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [one_pow, one_mul, Matrix.smul_apply, skewMatJ0, of_apply, cons_val_zero,
      smul_eq_mul] at h00
    have him := congrArg Complex.im h00
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero] at him
    have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    change 1 / 2 - Real.sqrt 3 / 6 = 1 / 2 at him
    linarith
  refine ⟨fun s ↦ isSkewHermitian_skewMatJ0.smul_real s,
    cfcStageOp_sum_linear_gen skewMatJ0,
    hint,
    hne,
    ?_⟩
  rw [hint 1]
  simpa using hne

end Witness2CfcNodeBasis

/-! ### Witness 3: Cayley–Magnus Recursion Sign for `m = 3` (`eq. (18)`) -/

section Witness3CayleyMagnusSign

open scoped Matrix.Norms.Elementwise

/-- Local `ENormedAddMonoid` instance on `2 × 2` complex matrices for Witness 3 integrals. -/
noncomputable local instance instENormedAddMonoidMatrixFin2W3 :
    ENormedAddMonoid (Matrix (Fin 2) (Fin 2) ℂ) :=
  NormedAddGroup.toENormedAddMonoid

private lemma witness3_omega1 (t : ℝ) :
    ∫ ξ in (0 : ℝ)..t, (skewMatJ0 + (ξ : ℂ) • skewMatK0) =
      (t : ℂ) • skewMatJ0 + ((t ^ 2 / 2 : ℝ) : ℂ) • skewMatK0 := by
  have hi0 := intervalIntegrable_pow_smul_const_fin2 skewMatJ0 0 t
  have hi1 := intervalIntegrable_pow_smul_const_fin2 skewMatK0 1 t
  have heq : (fun ξ : ℝ ↦ skewMatJ0 + (ξ : ℂ) • skewMatK0) =
      fun ξ : ℝ ↦ ((ξ ^ 0 : ℝ) : ℂ) • skewMatJ0 + ((ξ ^ 1 : ℝ) : ℂ) • skewMatK0 := by
    ext ξ; simp
  rw [heq, intervalIntegral.integral_add hi0 hi1,
    integral_pow_smul_const_fin2, integral_pow_smul_const_fin2]
  norm_num

private lemma witness3_omega2 (t : ℝ) :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ skewMatJ0 + (s : ℂ) • skewMatK0
    let Ω₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ ∫ ξ in (0 : ℝ)..s, A ξ
    ((-(1 / 2 : ℂ)) • ∫ ξ in (0 : ℝ)..t, (Ω₁ ξ * A ξ - A ξ * Ω₁ ξ)) =
      -((t ^ 3 / 12 : ℝ) : ℂ) • (skewMatJ0 * skewMatK0 - skewMatK0 * skewMatJ0) := by
  intro A Ω₁
  let C₀₁ := skewMatJ0 * skewMatK0 - skewMatK0 * skewMatJ0
  have hintegrand : ∀ ξ : ℝ,
      Ω₁ ξ * A ξ - A ξ * Ω₁ ξ = ((ξ ^ 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • C₀₁) := by
    intro ξ
    have h1 : Ω₁ ξ = (ξ : ℂ) • skewMatJ0 + ((ξ ^ 2 / 2 : ℝ) : ℂ) • skewMatK0 :=
      witness3_omega1 ξ
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, C₀₁, skewMatJ0, skewMatK0] <;> ring
  have hi2 := intervalIntegrable_pow_smul_const_fin2 ((1 / 2 : ℂ) • C₀₁) 2 t
  rw [intervalIntegral.integral_congr fun ξ _ ↦ hintegrand ξ, integral_pow_smul_const_fin2]
  simp only [smul_smul]
  congr 1
  push_cast
  ring

private lemma witness3_comm_integral :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ skewMatJ0 + (s : ℂ) • skewMatK0
    let Ω₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ ∫ ξ in (0 : ℝ)..s, A ξ
    let Ω₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ -(1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..s, (Ω₁ ξ * A ξ - A ξ * Ω₁ ξ)
    ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ) =
      -((1 / 48 : ℝ) : ℂ) • skewMatK0 -
        ((1 / 60 : ℝ) : ℂ) • !![-2 * Complex.I, 0; 0, 2 * Complex.I] := by
  intro A Ω₁ Ω₂
  let C₀₁ := skewMatJ0 * skewMatK0 - skewMatK0 * skewMatJ0
  let M₃ := -(1 / 12 : ℂ) • (C₀₁ * skewMatJ0 - skewMatJ0 * C₀₁)
  let M₄ := -(1 / 12 : ℂ) • (C₀₁ * skewMatK0 - skewMatK0 * C₀₁)
  have hintegrand : ∀ ξ : ℝ,
      Ω₂ ξ * A ξ - A ξ * Ω₂ ξ = ((ξ ^ 3 : ℝ) : ℂ) • M₃ + ((ξ ^ 4 : ℝ) : ℂ) • M₄ := by
    intro ξ
    have h2 : Ω₂ ξ = -((ξ ^ 3 / 12 : ℝ) : ℂ) • C₀₁ := witness3_omega2 ξ
    rw [h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, M₃, M₄, C₀₁, skewMatJ0, skewMatK0]
    · ring
    · linear_combination ((ξ : ℂ) ^ 3 * (1 / 12 : ℂ)) * Complex.I_sq
    · linear_combination (-(ξ : ℂ) ^ 3 * (1 / 12 : ℂ)) * Complex.I_sq
    · ring
  have hi3 := intervalIntegrable_pow_smul_const_fin2 M₃ 3 1
  have hi4 := intervalIntegrable_pow_smul_const_fin2 M₄ 4 1
  rw [intervalIntegral.integral_congr fun ξ _ ↦ hintegrand ξ,
    intervalIntegral.integral_add hi3 hi4,
    integral_pow_smul_const_fin2, integral_pow_smul_const_fin2]
  simp only [M₃, M₄, C₀₁, comm_comm_J0_K0_J0, comm_comm_J0_K0_K0, neg_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewMatK0] <;> ring

/-- **Witness 3 (`eq. (18)`, line 649)**:
For `A(t) = J₀ + t K₀` with non-commuting `2 × 2` skew-Hermitian matrices `J₀ = diag(i, 0)` and
`K₀ = [[0, 1], [-1, 0]]`, `Ω₁(t) = ∫₀ᵗ A(ξ) dξ`, and `Ω₂(t) = -(1/2) ∫₀ᵗ [Ω₁(ξ), A(ξ)] dξ`,
the `-(1/2)` commutator integral `-(1/2) ∫₀¹ [Ω₂(ξ), A(ξ)] dξ` required by Lemma 1 (`eq. (17)`)
evaluates to `!![-i/60, 1/96; -1/96, i/60]`, whereas the `+(1/2)` sign printed in `eq. (18)` for
`m ≥ 3` evaluates to its negation `!![i/60, -1/96; 1/96, -i/60]`. -/
theorem errata_witness_cayley_magnus_m3_sign_ne :
    let J₀ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 0]
    let K₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ J₀ + (t : ℂ) • K₀
    let Ω₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ ∫ ξ in (0 : ℝ)..t, A ξ
    let Ω₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ -(1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..t, (Ω₁ ξ * A ξ - A ξ * Ω₁ ξ)
    IsSkewHermitian J₀ ∧
      IsSkewHermitian K₀ ∧
      (∀ t, IsSkewHermitian (A t)) ∧
      (-(1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) =
        !![-Complex.I / 60, 1 / 96; -1 / 96, Complex.I / 60] ∧
      ((1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) =
        !![Complex.I / 60, -1 / 96; 1 / 96, -Complex.I / 60] ∧
      (-(1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) ≠
        ((1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) := by
  dsimp only
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ skewMatJ0 + (t : ℂ) • skewMatK0
  let Ω₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ ∫ ξ in (0 : ℝ)..t, A ξ
  let Ω₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t ↦ -(1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..t, (Ω₁ ξ * A ξ - A ξ * Ω₁ ξ)
  change IsSkewHermitian skewMatJ0 ∧
    IsSkewHermitian skewMatK0 ∧
    (∀ t : ℝ, IsSkewHermitian (A t)) ∧
    (-(1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) =
      !![-Complex.I / 60, 1 / 96; -1 / 96, Complex.I / 60] ∧
    ((1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) =
      !![Complex.I / 60, -1 / 96; 1 / 96, -Complex.I / 60] ∧
    (-(1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) ≠
      ((1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ))
  have hneg_val :
      (-(1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) =
        !![-Complex.I / 60, 1 / 96; -1 / 96, Complex.I / 60] := by
    rw [witness3_comm_integral]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewMatK0] <;> ring
  have hpos_val :
      ((1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) =
        !![Complex.I / 60, -1 / 96; 1 / 96, -Complex.I / 60] := by
    have hflip : ((1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) =
        -(-(1 / 2 : ℂ) • ∫ ξ in (0 : ℝ)..(1 : ℝ), (Ω₂ ξ * A ξ - A ξ * Ω₂ ξ)) := by
      simp [neg_smul]
    rw [hflip, hneg_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨isSkewHermitian_skewMatJ0,
    isSkewHermitian_skewMatK0,
    fun t ↦ isSkewHermitian_skewMatJ0.add (isSkewHermitian_skewMatK0.smul_real t),
    hneg_val,
    hpos_val,
    ?_⟩
  rw [hneg_val, hpos_val]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01
  norm_num at h01

end Witness3CayleyMagnusSign

/-! ### Witness 4: Krotov Running Penalty Reference
(`eqs. (2), (4c)` vs `Algorithm 1`, `eq. (5)`) -/

section Witness4KrotovPenalty

private noncomputable def witness4Basis0 : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℂ)

private lemma toEuclideanLin_hermMatZ_basis0 :
    Matrix.toEuclideanLin hermMatZ witness4Basis0 = witness4Basis0 := by
  ext i
  fin_cases i <;>
    simp [witness4Basis0, hermMatZ, Matrix.toEuclideanLin, Matrix.mulVec]

private lemma inner_witness4Basis0_self :
    inner ℂ witness4Basis0 witness4Basis0 = (1 : ℂ) := by
  simp [witness4Basis0]

private lemma hasDerivAt_exp_neg_I_smul_basis0 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) • witness4Basis0)
      ((-Complex.I) • (Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
      (Complex.exp (-Complex.I * (t : ℂ)) * (-Complex.I)) t :=
    ht.cexp
  convert hexp.smul_const witness4Basis0 using 1
  rw [smul_smul, mul_comm]

/-- **Witness 4 (`eqs. (2), (4c)` vs `Algorithm 1`, `eq. (5)`)**:
On the 1-control `2 × 2` qubit QOCP with `H₀ = 0`, `H₁ = diag(1, -1)`, `T = 1`, `α₁ = 1`,
`ψ₀ = ψ_T = e₀`, and constant control `u_old(t) = 1`, the exact forward and adjoint trajectories
`ψ_old(t) = λ_old(t) = e^{-i t} e₀` satisfy `Im ⟪λ_old(t), H₁ ψ_old(t)⟫ = 0`. Consequently,
Algorithm 1 (`eq. (5)`) yields `krotovControlUpdate α H u_old lam_old ψ_old 0 0 = 1 ≠ 0` and fixes
`u_old = 1`, even though Pontryagin stationarity (`eq. (4c)`) requires `u* = 0` and the
zero-reference objective (`eq. (2)`) evaluates to `1 / 2 > 0`. -/
theorem errata_witness_krotov_incremental_vs_absolute :
    let H₀ : Matrix (Fin 2) (Fin 2) ℂ := 0
    let H : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ !![(1 : ℂ), 0; 0, -1]
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let ψ_T : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let u_old : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let ψ_old : ℝ → EuclideanSpace ℂ (Fin 2) :=
      fun t ↦ Complex.exp (-Complex.I * (t : ℂ)) • ψ₀
    let lam_old : ℝ → EuclideanSpace ℂ (Fin 2) :=
      fun t ↦ Complex.exp (-Complex.I * (t : ℂ)) • ψ_T
    H₀.IsHermitian ∧
      (∀ j, (H j).IsHermitian) ∧
      IsSchrodingerTrajectory H₀ H 0 u_old ψ₀ 1 ψ_old ∧
      IsAdjointSchrodingerTrajectory H₀ H (fun _ _ ↦ 0) u_old ψ_T 1 ψ_old lam_old ∧
      krotovControlUpdate α H u_old lam_old ψ_old 0 0 = 1 ∧
      krotovControlUpdate α H u_old lam_old ψ_old 0 0 ≠ 0 ∧
      krotovControlUpdate α H u_old lam_old ψ_old = u_old ∧
      qocpStationaryControl α H (lam_old 0) (ψ_old 0) 0 = 0 ∧
      qocpCost ψ_T α 1 ψ_old u_old = 1 / 2 ∧
      qocpCost ψ_T α 1 (fun _ ↦ ψ₀) (fun _ _ ↦ 0) = 0 := by
  dsimp only
  change (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ∧
    (∀ j : Fin 1, hermMatZ.IsHermitian) ∧
    IsSchrodingerTrajectory 0 (fun _ : Fin 1 ↦ hermMatZ) 0 (fun _ _ ↦ 1) witness4Basis0 1
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0) ∧
    IsAdjointSchrodingerTrajectory 0 (fun _ : Fin 1 ↦ hermMatZ) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
      witness4Basis0 1
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0) ∧
    krotovControlUpdate (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ hermMatZ) (fun _ _ ↦ 1)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0) 0 0 = 1 ∧
    krotovControlUpdate (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ hermMatZ) (fun _ _ ↦ 1)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0) 0 0 ≠ 0 ∧
    krotovControlUpdate (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ hermMatZ) (fun _ _ ↦ 1)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0) =
      (fun _ (_ : Fin 1) ↦ (1 : ℝ)) ∧
    qocpStationaryControl (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ hermMatZ)
      (Complex.exp (-Complex.I * (0 : ℝ)) • witness4Basis0)
      (Complex.exp (-Complex.I * (0 : ℝ)) • witness4Basis0) 0 = 0 ∧
    qocpCost witness4Basis0 (fun _ : Fin 1 ↦ 1) 1
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)
      (fun _ (_ : Fin 1) ↦ (1 : ℝ)) = 1 / 2 ∧
    qocpCost witness4Basis0 (fun _ : Fin 1 ↦ 1) 1
      (fun _ : ℝ ↦ witness4Basis0) (fun _ (_ : Fin 1) ↦ (0 : ℝ)) = 0
  have hLin : ∀ t : ℝ,
      Matrix.toEuclideanLin (qocpTotalHamiltonian (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (fun _ : Fin 1 ↦ hermMatZ) (fun _ ↦ 1))
        (Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0) =
      Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0 := by
    intro t
    have hHtot : qocpTotalHamiltonian (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (fun _ : Fin 1 ↦ hermMatZ) (fun _ ↦ 1) = hermMatZ := by
      simp [qocpTotalHamiltonian_apply]
    rw [hHtot, map_smul, toEuclideanLin_hermMatZ_basis0]
  have him : ∀ t : ℝ,
      (inner ℂ (Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)
        (Matrix.toEuclideanLin hermMatZ
          (Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0))).im = 0 := by
    intro t
    rw [map_smul, toEuclideanLin_hermMatZ_basis0,
      inner_smul_left, inner_smul_right, inner_witness4Basis0_self, mul_one]
    have hconj : (starRingEnd ℂ) (Complex.exp (-Complex.I * (t : ℂ))) *
        Complex.exp (-Complex.I * (t : ℂ)) = 1 := by
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      have harg : - -Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
      rw [harg, Complex.exp_zero]
    rw [hconj, Complex.one_im]
  have hschrod : IsSchrodingerTrajectory 0 (fun _ : Fin 1 ↦ hermMatZ) 0 (fun _ _ ↦ 1)
      witness4Basis0 1 (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0) := by
    refine ⟨by simp, fun t _ ↦ ?_⟩
    rw [schrodingerRhs_apply]
    simp only [Pi.zero_apply, add_zero, hLin t]
    exact hasDerivAt_exp_neg_I_smul_basis0 t
  have hadj : IsAdjointSchrodingerTrajectory 0 (fun _ : Fin 1 ↦ hermMatZ) (fun _ _ ↦ 0)
      (fun _ _ ↦ 1) witness4Basis0 1
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0) := by
    refine ⟨?_, fun t _ ↦ ?_⟩
    · rw [inner_smul_right, inner_witness4Basis0_self, mul_one]
    · simp only [add_zero, hLin t]
      exact hasDerivAt_exp_neg_I_smul_basis0 t
  have hupd_eq : krotovControlUpdate (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ hermMatZ)
      (fun _ _ ↦ 1)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0) =
      (fun _ (_ : Fin 1) ↦ (1 : ℝ)) := by
    ext t j
    rw [krotovControlUpdate_apply, him t]
    ring
  have hupd00 : krotovControlUpdate (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ hermMatZ)
      (fun _ _ ↦ 1)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0) 0 0 = 1 := by
    rw [hupd_eq]
  have hstat0 : qocpStationaryControl (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ hermMatZ)
      (Complex.exp (-Complex.I * (0 : ℝ)) • witness4Basis0)
      (Complex.exp (-Complex.I * (0 : ℝ)) • witness4Basis0) 0 = 0 := by
    rw [qocpStationaryControl_apply, him 0]
    ring
  have hcost_old : qocpCost witness4Basis0 (fun _ : Fin 1 ↦ 1) 1
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) • witness4Basis0)
      (fun _ (_ : Fin 1) ↦ (1 : ℝ)) = 1 / 2 := by
    rw [qocpCost_apply, qocpTerminalInfidelity_apply, inner_smul_right,
      inner_witness4Basis0_self, mul_one]
    have hnormsq : Complex.normSq (Complex.exp (-Complex.I * ((1 : ℝ) : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
      simp
    rw [hnormsq]
    simp
  have hcost_zero : qocpCost witness4Basis0 (fun _ : Fin 1 ↦ 1) 1
      (fun _ : ℝ ↦ witness4Basis0) (fun _ (_ : Fin 1) ↦ (0 : ℝ)) = 0 := by
    simp [qocpCost_apply, qocpTerminalInfidelity_apply, witness4Basis0]
  refine ⟨by simp,
    fun _ ↦ isHermitian_hermMatZ,
    hschrod,
    hadj,
    hupd00,
    by rw [hupd00]; norm_num,
    hupd_eq,
    hstat0,
    hcost_old,
    hcost_zero⟩

end Witness4KrotovPenalty

end Papers.arxiv_2603_11697
