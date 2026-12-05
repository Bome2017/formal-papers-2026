module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Scheuerle, "Direct Generation of a
   Somos-4 Sequence from an Algebraic Generating Function", arXiv:2609.15754,
   https://arxiv.org/abs/2609.15754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2609_15754.SomosOrbit
public import Papers.arxiv_2609_15754.TailClosure
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.FieldSimp

/-!
# The Algebraic Generating Function, Residual Genus-One Curve, and QRT Dynamics

This module formalizes the end of Subsection 3.2 together with Section 4 and Subsection 4.1 of
Thomas Scheuerle's preprint *"Direct Generation of a Somos-4 Sequence from an Algebraic Generating
Function"* (`arXiv:2609.15754`), proved under standard Lean axioms.

## Main declarations & source correspondence

* `direct_somos4_algebraic_gf.tex`:
  * Subsection 3.2 (`\eqref{eq:recover-full-fraction}`):
    `isTailRecurrence_somosStieltjesCoeff_shift_four`, `recover_full_fraction_levels`,
    `mobiusDen`, `mobiusNum`, `selectedStieltjesGF_mobius_tail`,
    `selectedStieltjesGF_quadratic_covariance`.
  * Section 4 (`\label{sec:algebraic-gf}`, `\eqref{eq:A}`--`\eqref{eq:quadratic}`):
    `somosPolyA`, `somosPolyB`, `somosPolyC`, `somosQuadEval`, `selectedStieltjesGF_quadratic`.
  * Subsection 4.1 (`\eqref{eq:J-invariant}`--`\eqref{eq:genus-one-nonsingularity}` and QRT
    paragraph): `somosInvariantJ`, `somosPolyDiscr`, `somosPoly_discriminant_factorization`,
    `residualQuartic`, `recipPoly_four_eq_residualQuartic`, `discr_residualQuartic`,
    `squarefree_residualQuartic`, `ResidualCurvePoly`, `irreducible_residualCurvePoly`,
    `ResidualCurveField`, `adjoinRootEquivResidualCurveField`, `genus_residualCurveField`,
    `somosBeta`, `somosBeta_recurrence`, `qrtStep`, `qrtInvariant`, `qrtInvariant_qrtStep`,
    `qrtInvariant_initial_eq_somosInvariantJ`, `qrtStep_somosBeta`, `qrtInvariant_somosBeta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_15754

open scoped Polynomial PowerSeries IntermediateField

section QuadraticPolynomials

variable {R : Type*} [CommRing R]

private lemma coeff_cubic (a₃ a₂ a₁ a₀ : R) :
    let p := Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
    p.coeff 0 = a₀ ∧ p.coeff 1 = a₁ ∧ p.coeff 2 = a₂ ∧ p.coeff 3 = a₃ :=
  ⟨by simp, by simp, by simp, by simp⟩

private lemma coeff_quad (a₂ a₁ a₀ : R) :
    let p := Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
    p.coeff 0 = a₀ ∧ p.coeff 1 = a₁ ∧ p.coeff 2 = a₂ :=
  ⟨by simp, by simp, by simp⟩

/-- Leading quadratic coefficient polynomial `A(X)` for the Somos-4 generating function. -/
noncomputable def somosPolyA (l m r η τ : R) : R[X] :=
  Polynomial.C (l * η * m * r ^ 2 * (τ - η)) * Polynomial.X ^ 3 +
    Polynomial.C (r * (-(l ^ 2 * η * m + m ^ 2 * (m + r ^ 2)) * τ + (2 * m - 1) * l ^ 2 * η ^ 2 +
      η * m ^ 2 * (m + r ^ 2) - l * r * (m + r ^ 2))) * Polynomial.X ^ 2 +
    Polynomial.C (l * (m ^ 2 * r ^ 2 * τ - (m - 1) * l ^ 2 * η ^ 2 -
      m * (m ^ 2 + 2 * m * r ^ 2 - m - r ^ 2) * η + l * r ^ 3)) * Polynomial.X +
    Polynomial.C (l ^ 2 * η * m * (m - 1) * r)

theorem somosPolyA_def (l m r η τ : R) :
    somosPolyA l m r η τ = Polynomial.C (l * η * m * r ^ 2 * (τ - η)) * Polynomial.X ^ 3 +
      Polynomial.C (r * (-(l ^ 2 * η * m + m ^ 2 * (m + r ^ 2)) * τ +
        (2 * m - 1) * l ^ 2 * η ^ 2 + η * m ^ 2 * (m + r ^ 2) - l * r * (m + r ^ 2))) *
        Polynomial.X ^ 2 +
      Polynomial.C (l * (m ^ 2 * r ^ 2 * τ - (m - 1) * l ^ 2 * η ^ 2 -
        m * (m ^ 2 + 2 * m * r ^ 2 - m - r ^ 2) * η + l * r ^ 3)) * Polynomial.X +
      Polynomial.C (l ^ 2 * η * m * (m - 1) * r) := by rfl

/-- Linear coefficient polynomial `B(X)` for the Somos-4 generating function. -/
noncomputable def somosPolyB (l m r η τ : R) : R[X] :=
  Polynomial.C (-l ^ 2 * η * m * r ^ 2 * τ) * Polynomial.X ^ 3 +
    Polynomial.C (r * ((2 * l ^ 3 * η * m + l * m ^ 2 * (2 * m + r ^ 2)) * τ -
      (2 * m - 1) * l ^ 3 * η ^ 2 - l * η * m ^ 3 + l ^ 2 * r * (2 * m + r ^ 2))) *
      Polynomial.X ^ 2 +
    Polynomial.C (l ^ 2 * (-2 * m ^ 2 * r ^ 2 * τ + 2 * (m - 1) * l ^ 2 * η ^ 2 +
      m * (2 * m ^ 2 + 2 * m * r ^ 2 - 2 * m - r ^ 2) * η - 2 * l * r ^ 3)) * Polynomial.X -
    Polynomial.C (2 * l ^ 3 * η * m * (m - 1) * r)

theorem somosPolyB_def (l m r η τ : R) :
    somosPolyB l m r η τ = Polynomial.C (-l ^ 2 * η * m * r ^ 2 * τ) * Polynomial.X ^ 3 +
      Polynomial.C (r * ((2 * l ^ 3 * η * m + l * m ^ 2 * (2 * m + r ^ 2)) * τ -
        (2 * m - 1) * l ^ 3 * η ^ 2 - l * η * m ^ 3 + l ^ 2 * r * (2 * m + r ^ 2))) *
        Polynomial.X ^ 2 +
      Polynomial.C (l ^ 2 * (-2 * m ^ 2 * r ^ 2 * τ + 2 * (m - 1) * l ^ 2 * η ^ 2 +
        m * (2 * m ^ 2 + 2 * m * r ^ 2 - 2 * m - r ^ 2) * η - 2 * l * r ^ 3)) * Polynomial.X -
      Polynomial.C (2 * l ^ 3 * η * m * (m - 1) * r) := by rfl

/-- Constant-term polynomial `C(X)` for the Somos-4 generating function. -/
noncomputable def somosPolyC (l m r η τ : R) : R[X] :=
  Polynomial.C (-l ^ 2 * m * r * (τ * (l ^ 2 * η + m ^ 2) + l * r)) * Polynomial.X ^ 2 +
    Polynomial.C (l ^ 3 * m ^ 2 * r ^ 2 * τ + l ^ 4 * r ^ 3 -
      l ^ 3 * η * (m - 1) * (l ^ 2 * η + m ^ 2)) * Polynomial.X +
    Polynomial.C (l ^ 4 * η * m * (m - 1) * r)

theorem somosPolyC_def (l m r η τ : R) :
    somosPolyC l m r η τ =
      Polynomial.C (-l ^ 2 * m * r * (τ * (l ^ 2 * η + m ^ 2) + l * r)) * Polynomial.X ^ 2 +
        Polynomial.C (l ^ 3 * m ^ 2 * r ^ 2 * τ + l ^ 4 * r ^ 3 -
          l ^ 3 * η * (m - 1) * (l ^ 2 * η + m ^ 2)) * Polynomial.X +
        Polynomial.C (l ^ 4 * η * m * (m - 1) * r) := by rfl

/-- Quadratic formal-power-series evaluation `A(X) Y^2 + B(X) Y + C(X)` in `R⟦X⟧`. -/
noncomputable def somosQuadEval (l m r η τ : R) (Y : R⟦X⟧) : R⟦X⟧ :=
  (somosPolyA l m r η τ : R⟦X⟧) * Y ^ 2 + (somosPolyB l m r η τ : R⟦X⟧) * Y +
    (somosPolyC l m r η τ : R⟦X⟧)

theorem somosQuadEval_def (l m r η τ : R) (Y : R⟦X⟧) :
    somosQuadEval l m r η τ Y = (somosPolyA l m r η τ : R⟦X⟧) * Y ^ 2 +
      (somosPolyB l m r η τ : R⟦X⟧) * Y + (somosPolyC l m r η τ : R⟦X⟧) := by rfl

@[simp, grind =] theorem coeff_zero_somosPolyA (l m r η τ : R) :
    (somosPolyA l m r η τ).coeff 0 = l ^ 2 * η * m * (m - 1) * r := by
  rw [somosPolyA_def]; exact (coeff_cubic _ _ _ _).1
@[simp, grind =] theorem coeff_one_somosPolyA (l m r η τ : R) :
    (somosPolyA l m r η τ).coeff 1 = l * (m ^ 2 * r ^ 2 * τ - (m - 1) * l ^ 2 * η ^ 2 -
      m * (m ^ 2 + 2 * m * r ^ 2 - m - r ^ 2) * η + l * r ^ 3) := by
  rw [somosPolyA_def]; exact (coeff_cubic _ _ _ _).2.1
@[simp, grind =] theorem coeff_two_somosPolyA (l m r η τ : R) :
    (somosPolyA l m r η τ).coeff 2 = r * (-(l ^ 2 * η * m + m ^ 2 * (m + r ^ 2)) * τ +
      (2 * m - 1) * l ^ 2 * η ^ 2 + η * m ^ 2 * (m + r ^ 2) - l * r * (m + r ^ 2)) := by
  rw [somosPolyA_def]; exact (coeff_cubic _ _ _ _).2.2.1
@[simp, grind =] theorem coeff_three_somosPolyA (l m r η τ : R) :
    (somosPolyA l m r η τ).coeff 3 = l * η * m * r ^ 2 * (τ - η) := by
  rw [somosPolyA_def]; exact (coeff_cubic _ _ _ _).2.2.2
theorem natDegree_somosPolyA_le (l m r η τ : R) : (somosPolyA l m r η τ).natDegree ≤ 3 := by
  rw [somosPolyA_def]; compute_degree!
theorem coeff_of_three_lt_somosPolyA (l m r η τ : R) {j : ℕ} (hj : 3 < j) :
    (somosPolyA l m r η τ).coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_somosPolyA_le l m r η τ).trans_lt hj)

@[simp, grind =] theorem coeff_zero_somosPolyB (l m r η τ : R) :
    (somosPolyB l m r η τ).coeff 0 = -(2 * l ^ 3 * η * m * (m - 1) * r) := by
  rw [somosPolyB_def, sub_eq_add_neg, ← map_neg]; exact (coeff_cubic _ _ _ _).1
@[simp, grind =] theorem coeff_one_somosPolyB (l m r η τ : R) :
    (somosPolyB l m r η τ).coeff 1 = l ^ 2 * (-2 * m ^ 2 * r ^ 2 * τ +
      2 * (m - 1) * l ^ 2 * η ^ 2 + m * (2 * m ^ 2 + 2 * m * r ^ 2 - 2 * m - r ^ 2) * η -
      2 * l * r ^ 3) := by
  rw [somosPolyB_def, sub_eq_add_neg, ← map_neg]; exact (coeff_cubic _ _ _ _).2.1
@[simp, grind =] theorem coeff_two_somosPolyB (l m r η τ : R) :
    (somosPolyB l m r η τ).coeff 2 = r * ((2 * l ^ 3 * η * m + l * m ^ 2 * (2 * m + r ^ 2)) * τ -
      (2 * m - 1) * l ^ 3 * η ^ 2 - l * η * m ^ 3 + l ^ 2 * r * (2 * m + r ^ 2)) := by
  rw [somosPolyB_def, sub_eq_add_neg, ← map_neg]; exact (coeff_cubic _ _ _ _).2.2.1
@[simp, grind =] theorem coeff_three_somosPolyB (l m r η τ : R) :
    (somosPolyB l m r η τ).coeff 3 = -l ^ 2 * η * m * r ^ 2 * τ := by
  rw [somosPolyB_def, sub_eq_add_neg, ← map_neg]; exact (coeff_cubic _ _ _ _).2.2.2
theorem natDegree_somosPolyB_le (l m r η τ : R) : (somosPolyB l m r η τ).natDegree ≤ 3 := by
  rw [somosPolyB_def]; compute_degree!
theorem coeff_of_three_lt_somosPolyB (l m r η τ : R) {j : ℕ} (hj : 3 < j) :
    (somosPolyB l m r η τ).coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_somosPolyB_le l m r η τ).trans_lt hj)

@[simp, grind =] theorem coeff_zero_somosPolyC (l m r η τ : R) :
    (somosPolyC l m r η τ).coeff 0 = l ^ 4 * η * m * (m - 1) * r := by
  rw [somosPolyC_def]; exact (coeff_quad _ _ _).1
@[simp, grind =] theorem coeff_one_somosPolyC (l m r η τ : R) :
    (somosPolyC l m r η τ).coeff 1 =
      l ^ 3 * m ^ 2 * r ^ 2 * τ + l ^ 4 * r ^ 3 - l ^ 3 * η * (m - 1) * (l ^ 2 * η + m ^ 2) := by
  rw [somosPolyC_def]; exact (coeff_quad _ _ _).2.1
@[simp, grind =] theorem coeff_two_somosPolyC (l m r η τ : R) :
    (somosPolyC l m r η τ).coeff 2 = -l ^ 2 * m * r * (τ * (l ^ 2 * η + m ^ 2) + l * r) := by
  rw [somosPolyC_def]; exact (coeff_quad _ _ _).2.2
theorem natDegree_somosPolyC_le (l m r η τ : R) : (somosPolyC l m r η τ).natDegree ≤ 2 := by
  rw [somosPolyC_def]; compute_degree!
theorem coeff_of_two_lt_somosPolyC (l m r η τ : R) {j : ℕ} (hj : 2 < j) :
    (somosPolyC l m r η τ).coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_somosPolyC_le l m r η τ).trans_lt hj)
@[simp, grind =] theorem coeff_three_somosPolyC (l m r η τ : R) :
    (somosPolyC l m r η τ).coeff 3 = 0 := coeff_of_two_lt_somosPolyC l m r η τ (by omega)
theorem coeff_of_three_lt_somosPolyC (l m r η τ : R) {j : ℕ} (hj : 3 < j) :
    (somosPolyC l m r η τ).coeff j = 0 := coeff_of_two_lt_somosPolyC l m r η τ (by omega)

end QuadraticPolynomials

section MobiusRecoveryAndQuadraticEquation

variable {F : Type*} [Field F]

/-- Shifting `somosStieltjesCoeff l m r η τ` by four indices yields an `IsTailRecurrence`
sequence starting from `(c_4, c_5)` whenever all Stieltjes coefficients are nonzero. -/
theorem isTailRecurrence_somosStieltjesCoeff_shift_four {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    IsTailRecurrence (somosStieltjesCoeff l m r η τ 4) (somosStieltjesCoeff l m r η τ 5) τ
      (fun n ↦ somosStieltjesCoeff l m r η τ (n + 4)) := by
  let c := somosStieltjesCoeff l m r η τ
  rw [isTailRecurrence_iff]; refine ⟨rfl, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hev' : c (2 * k + 2 + 4) = 1 / (c (2 * k + 4) * c (2 * k + 1 + 4)) := by
      simpa only [c, show 2 * (k + 3) = 2 * k + 2 + 4 by omega,
        show 2 * k + 2 + 4 - 2 = 2 * k + 4 by omega,
        show 2 * k + 2 + 4 - 1 = 2 * k + 1 + 4 by omega] using
        somosStieltjesCoeff_even (k := k + 3) (by omega) l m r η τ
    have h0 : c (2 * k + 4) ≠ 0 := hc (2 * k + 4)
    have h1 : c (2 * k + 1 + 4) ≠ 0 := hc (2 * k + 1 + 4)
    change c (2 * k + 2 + 4) * c (2 * k + 1 + 4) * c (2 * k + 4) = 1; rw [hev']; field_simp
  · have hodd' : c (2 * k + 3 + 4) = c (2 * k + 4) + τ / c (2 * k + 1 + 4) := by
      simpa only [c, show 2 * (k + 3) + 1 = 2 * k + 3 + 4 by omega,
        show 2 * (k + 3) - 2 = 2 * k + 4 by omega, show 2 * (k + 3) - 1 = 2 * k + 1 + 4 by omega]
        using somosStieltjesCoeff_odd (k := k + 3) (by omega) l m r η τ
    change c (2 * k + 3 + 4) = τ / c (2 * k + 1 + 4) + c (2 * k + 4); rw [hodd', add_comm]

/-- Three-level Stieltjes Möbius recovery connecting the recurrent tail
`T = tailFraction (fun n ↦ c (n + 4)) 1` back to `selectedStieltjesGF l m r η τ`. -/
theorem recover_full_fraction_levels (l m r η τ : F) :
    let c := somosStieltjesCoeff l m r η τ
    let T := tailFraction (fun n ↦ c (n + 4)) 1
    let T₁ := PowerSeries.stieltjesUnit (fun k ↦ c (k + 1))
    let T₂ := PowerSeries.stieltjesUnit (fun k ↦ c (k + 2))
    let T₃ := PowerSeries.stieltjesUnit (fun k ↦ c (k + 3))
    T₃ * (1 - PowerSeries.C (c 3) * PowerSeries.X * T) = 1 ∧
      T₂ * (1 - PowerSeries.C (c 2) * PowerSeries.X * T₃) = 1 ∧
      T₁ * (1 - PowerSeries.C (c 1) * PowerSeries.X * T₂) = 1 ∧
      selectedStieltjesGF l m r η τ = PowerSeries.C (c 0) * T₁ := by
  intro c T T₁ T₂ T₃
  refine ⟨?_, ?_, ?_, by rw [selectedStieltjesGF_def, PowerSeries.stieltjesFraction_def]⟩
  · have hT : T = PowerSeries.stieltjesUnit (fun k ↦ c (k + 4)) := by
      dsimp [T]; rw [tailFraction_def]; congr 1; ext k; congr 1; omega
    dsimp [T₃]; rw [hT]
    simpa [Nat.add_assoc] using PowerSeries.stieltjesUnit_mul_one_sub (fun k ↦ c (k + 3))
  · simpa [T₂, T₃, Nat.add_assoc] using PowerSeries.stieltjesUnit_mul_one_sub (fun k ↦ c (k + 2))
  · simpa [T₁, T₂, Nat.add_assoc] using PowerSeries.stieltjesUnit_mul_one_sub (fun k ↦ c (k + 1))

/-- Denominator polynomial-linear combination `M(X, G)` in `M * T = N`. -/
noncomputable def mobiusDen (l r η : F) (G : F⟦X⟧) : F⟦X⟧ :=
  PowerSeries.C (η * l) * PowerSeries.X *
    (-G * PowerSeries.C l + G * PowerSeries.C r * PowerSeries.X + PowerSeries.C (l ^ 2))

theorem mobiusDen_def (l r η : F) (G : F⟦X⟧) :
    mobiusDen l r η G = PowerSeries.C (η * l) * PowerSeries.X *
      (-G * PowerSeries.C l + G * PowerSeries.C r * PowerSeries.X + PowerSeries.C (l ^ 2)) := by
  rfl

/-- Numerator polynomial-linear combination `N(X, G)` in `M * T = N`. -/
noncomputable def mobiusNum (l m r : F) (G : F⟦X⟧) : F⟦X⟧ :=
  PowerSeries.C m * (-G * PowerSeries.C (l * r) + G * PowerSeries.C m * PowerSeries.X +
    G * PowerSeries.C (r ^ 2) * PowerSeries.X + PowerSeries.C (l ^ 2 * r) -
    PowerSeries.C (l * m) * PowerSeries.X)

theorem mobiusNum_def (l m r : F) (G : F⟦X⟧) :
    mobiusNum l m r G = PowerSeries.C m *
      (-G * PowerSeries.C (l * r) + G * PowerSeries.C m * PowerSeries.X +
        G * PowerSeries.C (r ^ 2) * PowerSeries.X + PowerSeries.C (l ^ 2 * r) -
        PowerSeries.C (l * m) * PowerSeries.X) := by rfl

/-- Cleared fractional-linear relation `mobiusDen l r η G * T = mobiusNum l m r G` linking
`G = selectedStieltjesGF l m r η τ` to the tail `T` (`l, m, r ≠ 0`). -/
theorem selectedStieltjesGF_mobius_tail {l m r η τ : F}
    (hl : l ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) :
    let c := somosStieltjesCoeff l m r η τ
    let G := selectedStieltjesGF l m r η τ
    let T := tailFraction (fun n ↦ c (n + 4)) 1
    mobiusDen l r η G * T = mobiusNum l m r G := by
  intro c G T
  obtain ⟨h3, h2, h1, hG⟩ := recover_full_fraction_levels l m r η τ
  set T₂ := PowerSeries.stieltjesUnit (fun k ↦ c (k + 2))
  set T₃ := PowerSeries.stieltjesUnit (fun k ↦ c (k + 3))
  have hG1 : PowerSeries.C (c 1) * PowerSeries.X * G * T₂ = G - PowerSeries.C (c 0) := by
    have hmul : G * (1 - PowerSeries.C (c 1) * PowerSeries.X * T₂) = PowerSeries.C (c 0) := by
      change selectedStieltjesGF l m r η τ * _ = _; rw [hG, mul_assoc, h1, mul_one]
    linear_combination -hmul
  have hG2 : PowerSeries.C (c 2) * PowerSeries.X * (G - PowerSeries.C (c 0)) * T₃ =
      G * (1 - PowerSeries.C (c 1) * PowerSeries.X) - PowerSeries.C (c 0) := by
    have hmul : (G - PowerSeries.C (c 0)) * (1 - PowerSeries.C (c 2) * PowerSeries.X * T₃) =
        PowerSeries.C (c 1) * PowerSeries.X * G := by
      rw [← hG1, mul_assoc (_ * _ * _), h2, mul_one]
    linear_combination -hmul
  have hG3 : PowerSeries.C (c 3) * PowerSeries.X *
      (G * (1 - PowerSeries.C (c 1) * PowerSeries.X) - PowerSeries.C (c 0)) * T =
      G * (1 - PowerSeries.C (c 1) * PowerSeries.X) - PowerSeries.C (c 0) -
        PowerSeries.C (c 2) * PowerSeries.X * (G - PowerSeries.C (c 0)) := by
    have hmul : (G * (1 - PowerSeries.C (c 1) * PowerSeries.X) - PowerSeries.C (c 0)) *
        (1 - PowerSeries.C (c 3) * PowerSeries.X * T) =
        PowerSeries.C (c 2) * PowerSeries.X * (G - PowerSeries.C (c 0)) := by
      rw [← hG2, mul_assoc (_ * _ * _), h3, mul_one]
    linear_combination -hmul
  have hscale := congrArg (PowerSeries.C (-(m * r * l)) * ·) hG3
  have hCl1 : PowerSeries.C l * PowerSeries.C (c 1) = PowerSeries.C r := by
    rw [← map_mul]; congr 1; dsimp [c]; rw [somosStieltjesCoeff_one]; field_simp
  have hClr2 : PowerSeries.C (l * r) * PowerSeries.C (c 2) = PowerSeries.C m := by
    rw [← map_mul]; congr 1; dsimp [c]; rw [somosStieltjesCoeff_two]; field_simp
  have hCmr3 : PowerSeries.C (m * r) * PowerSeries.C (c 3) = PowerSeries.C (l * η) := by
    rw [← map_mul]; congr 1; dsimp [c]; rw [somosStieltjesCoeff_three]; field_simp
  rw [show c 0 = l from somosStieltjesCoeff_zero l m r η τ] at hscale
  simp only [mobiusDen_def, mobiusNum_def, map_neg, map_mul, map_pow] at hscale hClr2 hCmr3 ⊢
  linear_combination hscale +
    (PowerSeries.X * T * (G * PowerSeries.C l - G * PowerSeries.C (c 1) * PowerSeries.C l *
      PowerSeries.X - PowerSeries.C l ^ 2)) * hCmr3 -
    (PowerSeries.C l * PowerSeries.C η * PowerSeries.X ^ 2 * G * T -
      PowerSeries.C m * PowerSeries.C r * PowerSeries.X * G) * hCl1 +
    (PowerSeries.C m * PowerSeries.X * (G - PowerSeries.C l)) * hClr2

/-- Exact cleared-denominator identity transforming the fourth-level tail quadratic polynomial
into `somosQuadEval` under the Möbius substitution `T = mobiusNum / mobiusDen`. -/
theorem selectedStieltjesGF_quadratic_covariance {l m r η τ : F}
    (hl : l ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hη : η ≠ 0) (Y : F⟦X⟧) :
    let c := somosStieltjesCoeff l m r η τ
    let M := mobiusDen l r η Y
    let N := mobiusNum l m r Y
    PowerSeries.C (l * η ^ 2) *
        ((tailPolyA (c 4) (c 5) τ : F⟦X⟧) * N ^ 2 + (tailPolyB (c 4) (c 5) τ : F⟦X⟧) * N * M +
          (tailPolyC (c 4) (c 5) : F⟦X⟧) * M ^ 2) =
      PowerSeries.C (m * (m * η + τ * r ^ 2)) * PowerSeries.X ^ 2 *
        somosQuadEval l m r η τ Y := by
  intro c M N
  let D₀ : F := l * m ^ 2 * r ^ 2 * η
  have hD₀ : D₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hl (pow_ne_zero 2 hm)) (pow_ne_zero 2 hr)) hη
  apply mul_left_cancel₀ (a := PowerSeries.C D₀)
    (fun h ↦ hD₀ (PowerSeries.C_injective (by simpa using h)))
  let b := c 4; let d := c 5; let W : F := l ^ 2 * m ^ 2 * r ^ 2 * η ^ 3
  have hb : b = r ^ 2 / (m * η) := somosStieltjesCoeff_four l m r η τ
  have hd : d = (τ * m * r) / (l * η) + m ^ 2 / (l * r) := somosStieltjesCoeff_five l m r η τ
  have hDW : D₀ * (l * η ^ 2) = W := by dsimp [D₀, W]; ring
  have eA1 : W * (b * τ + 1) = l ^ 2 * m * r ^ 2 * η ^ 2 * (r ^ 2 * τ + m * η) := by
    dsimp [W]; rw [hb]; field_simp
  have eA2 : W * (b * ((b + d) * τ + 1)) = l * r ^ 3 * η *
      (l * r ^ 3 * τ + m ^ 2 * r ^ 2 * τ ^ 2 + m ^ 3 * η * τ + l * m * r * η) := by
    dsimp [W]; rw [hb, hd]; field_simp; ring
  have eB2 : W * (b * d * τ) = l * m ^ 2 * r ^ 3 * η * τ * (τ * r ^ 2 + m * η) := by
    dsimp [W]; rw [hb, hd]; field_simp
  have eB1 : W * (-b * τ + b ^ 2 * d + d ^ 2 * b - 1) =
      -l ^ 2 * m * r ^ 4 * η ^ 2 * τ + l * m * r ^ 5 * (τ * r ^ 2 + m * η) +
        m ^ 3 * r ^ 2 * (τ * r ^ 2 + m * η) ^ 2 - l ^ 2 * m ^ 2 * r ^ 2 * η ^ 3 := by
    dsimp [W]; rw [hb, hd]; field_simp
  have eC0 : W * (b * d) = l * m ^ 2 * r ^ 3 * η * (τ * r ^ 2 + m * η) := by
    dsimp [W]; rw [hb, hd]; field_simp
  have eC1 : W * (b * d ^ 2) = m ^ 3 * r ^ 2 * (τ * r ^ 2 + m * η) ^ 2 := by
    dsimp [W]; rw [hb, hd]; field_simp
  have hA : Polynomial.C W * tailPolyA b d τ = Polynomial.C (W * (b * τ + 1)) * Polynomial.X -
      Polynomial.C (W * (b * ((b + d) * τ + 1))) * Polynomial.X ^ 2 := by
    rw [tailPolyA_def, mul_sub, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  have hB : Polynomial.C W * tailPolyB b d τ = Polynomial.C (W * (b * d * τ)) * Polynomial.X ^ 2 +
      Polynomial.C (W * (-b * τ + b ^ 2 * d + d ^ 2 * b - 1)) * Polynomial.X -
      Polynomial.C (W * (b * d)) := by
    rw [tailPolyB_def, mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul,
      ← Polynomial.C_mul, ← Polynomial.C_mul]
  have hC : Polynomial.C W * tailPolyC b d =
      Polynomial.C (W * (b * d)) - Polynomial.C (W * (b * d ^ 2)) * Polynomial.X := by
    rw [tailPolyC_def, mul_sub, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  change PowerSeries.C D₀ * (PowerSeries.C (l * η ^ 2) *
    ((tailPolyA b d τ : F⟦X⟧) * N ^ 2 + (tailPolyB b d τ : F⟦X⟧) * N * M +
      (tailPolyC b d : F⟦X⟧) * M ^ 2)) = _
  have hlhs : PowerSeries.C D₀ * (PowerSeries.C (l * η ^ 2) *
      ((tailPolyA b d τ : F⟦X⟧) * N ^ 2 + (tailPolyB b d τ : F⟦X⟧) * N * M +
        (tailPolyC b d : F⟦X⟧) * M ^ 2)) =
      ((Polynomial.C W * tailPolyA b d τ : F[X]) : F⟦X⟧) * N ^ 2 +
        ((Polynomial.C W * tailPolyB b d τ : F[X]) : F⟦X⟧) * N * M +
        ((Polynomial.C W * tailPolyC b d : F[X]) : F⟦X⟧) * M ^ 2 := by
    simp only [Polynomial.coe_mul, Polynomial.coe_C, ← mul_assoc, ← map_mul, hDW]; ring
  rw [hlhs, hA, hB, hC, eA1, eA2, eB2, eB1, eC0, eC1]; dsimp [M, N, D₀]
  rw [mobiusDen_def, mobiusNum_def, somosQuadEval_def, somosPolyA_def, somosPolyB_def,
    somosPolyC_def]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]; ring

/-- **Main quadratic generating-function theorem**: whenever all Stieltjes continued-fraction
coefficients `somosStieltjesCoeff l m r η τ k` are nonzero in `F`, the formal generating series
`selectedStieltjesGF l m r η τ` satisfies `somosQuadEval l m r η τ G = 0` in `F⟦X⟧`. -/
theorem selectedStieltjesGF_quadratic {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    somosQuadEval l m r η τ (selectedStieltjesGF l m r η τ) = 0 := by
  obtain ⟨hl, hm, hr, hη, h5⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  let c := somosStieltjesCoeff l m r η τ
  let G := selectedStieltjesGF l m r η τ
  let T := tailFraction (fun n ↦ c (n + 4)) 1
  have hT_quad : tailPolyEval (c 4) (c 5) τ T = 0 :=
    (tailFraction_quadratic (isTailRecurrence_somosStieltjesCoeff_shift_four hc)).2
  have hMT : mobiusDen l r η G * T = mobiusNum l m r G := selectedStieltjesGF_mobius_tail hl hm hr
  have hcov := selectedStieltjesGF_quadratic_covariance (τ := τ) hl hm hr hη G
  have hlhs_zero : (tailPolyA (c 4) (c 5) τ : F⟦X⟧) * mobiusNum l m r G ^ 2 +
      (tailPolyB (c 4) (c 5) τ : F⟦X⟧) * mobiusNum l m r G * mobiusDen l r η G +
      (tailPolyC (c 4) (c 5) : F⟦X⟧) * mobiusDen l r η G ^ 2 = 0 := by
    rw [← hMT]; trans mobiusDen l r η G ^ 2 * tailPolyEval (c 4) (c 5) τ T
    · rw [tailPolyEval_def]; ring
    · rw [hT_quad, mul_zero]
  have hrhs_zero : PowerSeries.C (m * (m * η + τ * r ^ 2)) * PowerSeries.X ^ 2 *
      somosQuadEval l m r η τ G = 0 := by
    dsimp [c] at hlhs_zero; rw [← hcov, hlhs_zero, mul_zero]
  have hC_ne : PowerSeries.C (m * (m * η + τ * r ^ 2)) ≠ (0 : F⟦X⟧) := fun h ↦
    mul_ne_zero hm h5 (PowerSeries.C_injective (by simpa using h))
  exact (mul_eq_zero.mp hrhs_zero).resolve_left
    (mul_ne_zero hC_ne (pow_ne_zero 2 PowerSeries.X_ne_zero))

end MobiusRecoveryAndQuadraticEquation

section DiscriminantAndResidualCurve

/-- Invariant `J = (l η)/(m r) + m^2/(l r) + r^2/(m η) + (τ m r)/(l η)`. -/
noncomputable def somosInvariantJ {F : Type*} [Field F] (l m r η τ : F) : F :=
  (l * η) / (m * r) + m ^ 2 / (l * r) + r ^ 2 / (m * η) + (τ * m * r) / (l * η)

theorem somosInvariantJ_def {F : Type*} [Field F] (l m r η τ : F) :
    somosInvariantJ l m r η τ =
      (l * η) / (m * r) + m ^ 2 / (l * r) + r ^ 2 / (m * η) + (τ * m * r) / (l * η) := by rfl

/-- `somosInvariantJ` equals `c_3 + c_4 + c_5`. -/
theorem somosInvariantJ_eq_sum_somosStieltjesCoeff {F : Type*} [Field F] (l m r η τ : F) :
    somosInvariantJ l m r η τ = somosStieltjesCoeff l m r η τ 3 +
      somosStieltjesCoeff l m r η τ 4 + somosStieltjesCoeff l m r η τ 5 := by
  rw [somosInvariantJ_def, somosStieltjesCoeff_three, somosStieltjesCoeff_four,
    somosStieltjesCoeff_five]; ring

/-- Quadratic discriminant polynomial `D(X) = B(X)^2 - 4 A(X) C(X)` in `R[X]`. -/
noncomputable def somosPolyDiscr {R : Type*} [CommRing R] (l m r η τ : R) : R[X] :=
  somosPolyB l m r η τ ^ 2 - 4 * somosPolyA l m r η τ * somosPolyC l m r η τ

theorem somosPolyDiscr_def {R : Type*} [CommRing R] (l m r η τ : R) :
    somosPolyDiscr l m r η τ =
      somosPolyB l m r η τ ^ 2 - 4 * somosPolyA l m r η τ * somosPolyC l m r η τ := by rfl

/-- **Discriminant factorization**: for `l, m, r, η ≠ 0`, `somosPolyDiscr l m r η τ` factors into
`(l^2 η m r^2 X)^2` times `(1 - J X + τ X^2)^2 - 4 X^3`. -/
theorem somosPoly_discriminant_factorization {F : Type*} [Field F] {l m r η τ : F}
    (hl : l ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hη : η ≠ 0) :
    somosPolyDiscr l m r η τ =
      (Polynomial.C (l ^ 2 * η * m * r ^ 2) * Polynomial.X) ^ 2 *
        ((1 - Polynomial.C (somosInvariantJ l m r η τ) * Polynomial.X +
          Polynomial.C τ * Polynomial.X ^ 2) ^ 2 - 4 * Polynomial.X ^ 3) := by
  let S : F := l ^ 2 * η * m * r ^ 2
  have hCSJ : Polynomial.C S * Polynomial.C (somosInvariantJ l m r η τ) =
      Polynomial.C (l ^ 3 * η ^ 2 * r + l * η * m ^ 3 * r + l ^ 2 * r ^ 4 +
        τ * l * m ^ 2 * r ^ 3) := by
    rw [← map_mul]; congr 1; dsimp [S]; rw [somosInvariantJ_def]; field_simp
  have hrhs : (Polynomial.C S * Polynomial.X) ^ 2 *
      ((1 - Polynomial.C (somosInvariantJ l m r η τ) * Polynomial.X +
        Polynomial.C τ * Polynomial.X ^ 2) ^ 2 - 4 * Polynomial.X ^ 3) =
      Polynomial.X ^ 2 * ((Polynomial.C S -
        (Polynomial.C S * Polynomial.C (somosInvariantJ l m r η τ)) * Polynomial.X +
        Polynomial.C S * Polynomial.C τ * Polynomial.X ^ 2) ^ 2 -
        4 * Polynomial.C S ^ 2 * Polynomial.X ^ 3) := by ring
  change somosPolyDiscr l m r η τ = (Polynomial.C S * Polynomial.X) ^ 2 * _
  rw [hrhs, hCSJ, somosPolyDiscr_def, somosPolyA_def, somosPolyB_def, somosPolyC_def]; dsimp [S]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]; ring

/-- Residual monic quartic `(X^2 - J X + τ)^2 - 4 X` under the reciprocal coordinate `X = z⁻¹`. -/
noncomputable def residualQuartic {R : Type*} [CommRing R] (J τ : R) : R[X] :=
  (Polynomial.X ^ 2 - Polynomial.C J * Polynomial.X + Polynomial.C τ) ^ 2 - 4 * Polynomial.X

theorem residualQuartic_def {R : Type*} [CommRing R] (J τ : R) :
    residualQuartic J τ = (Polynomial.X ^ 2 - Polynomial.C J * Polynomial.X +
      Polynomial.C τ) ^ 2 - 4 * Polynomial.X := by rfl

private lemma residualQuartic_expanded {R : Type*} [CommRing R] (J τ : R) :
    residualQuartic J τ = Polynomial.X ^ 4 + (Polynomial.C (-(2 * J)) * Polynomial.X ^ 3 +
      Polynomial.C (J ^ 2 + 2 * τ) * Polynomial.X ^ 2 +
      Polynomial.C (-(2 * J * τ + 4)) * Polynomial.X + Polynomial.C (τ ^ 2)) := by
  rw [residualQuartic_def]; simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]; ring

/-- Degree-`4` reciprocal reversal of `(1 - J X + τ X^2)^2 - 4 X^3` is `residualQuartic J τ`. -/
theorem recipPoly_four_eq_residualQuartic {R : Type*} [CommRing R] (J τ : R) :
    Polynomial.recipPoly 4 ((1 - Polynomial.C J * Polynomial.X +
      Polynomial.C τ * Polynomial.X ^ 2) ^ 2 - 4 * Polynomial.X ^ 3) = residualQuartic J τ := by
  let Q : R[X] := Polynomial.C (-(2 * J * τ + 4)) * Polynomial.X ^ 3 +
    Polynomial.C (J ^ 2 + 2 * τ) * Polynomial.X ^ 2 + Polynomial.C (-(2 * J)) * Polynomial.X +
    Polynomial.C 1
  have hP : (1 - Polynomial.C J * Polynomial.X + Polynomial.C τ * Polynomial.X ^ 2) ^ 2 -
      4 * Polynomial.X ^ 3 = Polynomial.C (τ ^ 2) * Polynomial.X ^ 4 + Q := by
    dsimp [Q]; simp only [map_add, map_mul, map_neg, map_pow, map_ofNat, map_one]; ring
  have hQ := coeff_cubic (-(2 * J * τ + 4)) (J ^ 2 + 2 * τ) (-(2 * J)) (1 : R)
  have hQ4 : Q.coeff 4 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [Q]; compute_degree!)
  rw [hP, Polynomial.recipPoly_def, show Finset.range 5 = ({0, 1, 2, 3, 4} : Finset ℕ) by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton, Nat.sub_zero, Nat.reduceSub, pow_zero,
    mul_one, pow_one, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    ite_true, ite_false, mul_zero, zero_add, add_zero, hQ4]
  dsimp only [Q]
  rw [hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2, map_one, one_mul, residualQuartic_expanded]; ring

@[simp] theorem natDegree_residualQuartic {R : Type*} [CommRing R] [Nontrivial R] (J τ : R) :
    (residualQuartic J τ).natDegree = 4 := by rw [residualQuartic_def]; compute_degree!

theorem monic_residualQuartic {R : Type*} [CommRing R] (J τ : R) :
    (residualQuartic J τ).Monic := by rw [residualQuartic_def]; monicity!

/-- **Discriminant of the residual quartic**: `(residualQuartic J τ).discr` equals `256` times
`J^4 τ + J^3 - 8 J^2 τ^2 - 36 J τ + 16 τ^3 - 27`. -/
theorem discr_residualQuartic {R : Type*} [CommRing R] (J τ : R) :
    (residualQuartic J τ).discr =
      256 * (J ^ 4 * τ + J ^ 3 - 8 * J ^ 2 * τ ^ 2 - 36 * J * τ + 16 * τ ^ 3 - 27) := by
  nontriviality R
  rw [(monic_residualQuartic J τ).discr_of_natDegree_eq_four (natDegree_residualQuartic J τ)]
  have hq := coeff_cubic (-(2 * J)) (J ^ 2 + 2 * τ) (-(2 * J * τ + 4)) (τ ^ 2)
  rw [residualQuartic_expanded]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Nat.reduceEqDiff, ite_false, zero_add,
    hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]; ring

theorem squarefree_residualQuartic_of_discr_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {J τ : R} (hd : (residualQuartic J τ).discr ≠ 0) : Squarefree (residualQuartic J τ) :=
  (monic_residualQuartic J τ).squarefree_of_discr_ne_zero hd

/-- Away from characteristic `2`, `residualQuartic J τ` is squarefree whenever
`J^4 τ + J^3 - 8 J^2 τ^2 - 36 J τ + 16 τ^3 - 27 ≠ 0`. -/
theorem squarefree_residualQuartic {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {J τ : k}
    (hns : J ^ 4 * τ + J ^ 3 - 8 * J ^ 2 * τ ^ 2 - 36 * J * τ + 16 * τ ^ 3 - 27 ≠ 0) :
    Squarefree (residualQuartic J τ) := by
  apply squarefree_residualQuartic_of_discr_ne_zero
  rw [discr_residualQuartic, show (256 : k) = (2 : k) ^ 8 by norm_num]
  exact mul_ne_zero (pow_ne_zero 8 h2) hns

/-- Over any field `k` with `(2 : k) ≠ 0`, `residualQuartic J τ` is never a square in `k[X]`. -/
theorem not_isSquare_residualQuartic {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (J τ : k) :
    ¬ IsSquare (residualQuartic J τ) := by
  rintro ⟨Q, hQ⟩
  let P : k[X] := Polynomial.X ^ 2 - Polynomial.C J * Polynomial.X + Polynomial.C τ
  let U : k[X] := P - Q; let V : k[X] := P + Q
  have hUV : U * V = Polynomial.C 4 * Polynomial.X := by
    dsimp [U, V]; rw [show (P - Q) * (P + Q) = P ^ 2 - Q * Q by ring, ← hQ]
    dsimp [P]; rw [residualQuartic_def]; simp only [map_ofNat]; ring
  have h4 : (4 : k) ≠ 0 := by rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h4X_ne : (Polynomial.C 4 * Polynomial.X : k[X]) ≠ 0 := fun h0 ↦ by
    have hc1 := congrArg (fun p : k[X] ↦ p.coeff 1) h0; simp [h4] at hc1
  have hdeg_sum : U.natDegree + V.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul (fun h0 ↦ h4X_ne (by rw [← hUV, h0, zero_mul]))
      (fun h0 ↦ h4X_ne (by rw [← hUV, h0, mul_zero])), hUV, Polynomial.natDegree_C_mul_X _ h4]
  have hsum_coeff2 : (U + V).coeff 2 = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
  have hsum_eq : U + V = Polynomial.C 2 * P := by dsimp [U, V]; simp only [map_ofNat]; ring
  have hc2 : (Polynomial.C 2 * P).coeff 2 = 2 := by dsimp [P]; simp
  rw [hsum_eq, hc2] at hsum_coeff2; exact h2 hsum_coeff2

/-- Over any field `k` with `(2 : k) ≠ 0`, `residualQuartic J τ` is never a square in
`RatFunc k`. -/
theorem not_isSquare_ratFunc_residualQuartic {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (J τ : k) :
    ¬ IsSquare (algebraMap k[X] (RatFunc k) (residualQuartic J τ)) := by
  rintro ⟨r, hr⟩
  let a : k[X] := r.num; let b : k[X] := r.denom
  have hb_monic : b.Monic := RatFunc.monic_denom r
  have hb_ne : algebraMap k[X] (RatFunc k) b ≠ 0 := RatFunc.algebraMap_ne_zero hb_monic.ne_zero
  have hr_sq : r * r = (algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b) ^ 2 := by
    dsimp only [a, b]; rw [RatFunc.num_div_denom, sq]
  have hpoly : residualQuartic J τ * b ^ 2 = a ^ 2 := RatFunc.algebraMap_injective k <| by
    rw [map_mul, map_pow, map_pow, hr, hr_sq]; field_simp
  have hdvd : b ^ 2 ∣ a ^ 2 := ⟨residualQuartic J τ, by rw [← hpoly, mul_comm]⟩
  have hunit_b : IsUnit b := by
    simpa using (RatFunc.isCoprime_num_denom r).symm.pow.isUnit_of_dvd' dvd_rfl hdvd
  have hb_deg0 : b.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit_b
  have hb_eq_one : b = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg0,
      show b.coeff 0 = 1 by rw [← hb_deg0]; exact hb_monic.leadingCoeff, map_one]
  rw [hb_eq_one, one_pow, mul_one, sq] at hpoly
  exact not_isSquare_residualQuartic h2 J τ ⟨a, hpoly⟩

/-- Defining quadratic polynomial `Y^2 - ((X^2 - J X + τ)^2 - 4 X)` over `RatFunc k`. -/
noncomputable def ResidualCurvePoly {k : Type*} [Field k] (J τ : k) : (RatFunc k)[X] :=
  Polynomial.X ^ 2 - Polynomial.C (algebraMap k[X] (RatFunc k) (residualQuartic J τ))

theorem residualCurvePoly_def {k : Type*} [Field k] (J τ : k) :
    ResidualCurvePoly J τ =
      Polynomial.X ^ 2 - Polynomial.C (algebraMap k[X] (RatFunc k) (residualQuartic J τ)) := by
  rfl

theorem monic_and_natDegree_residualCurvePoly {k : Type*} [Field k] (J τ : k) :
    (ResidualCurvePoly J τ).Monic ∧ (ResidualCurvePoly J τ).natDegree = 2 := by
  rw [residualCurvePoly_def]
  exact ⟨Polynomial.monic_X_pow_sub_C _ (by omega), Polynomial.natDegree_X_pow_sub_C _⟩

/-- Over any field `k` with `(2 : k) ≠ 0`, `ResidualCurvePoly J τ` is irreducible. -/
theorem irreducible_residualCurvePoly {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (J τ : k) :
    Irreducible (ResidualCurvePoly J τ) := by
  rw [residualCurvePoly_def]
  exact irreducible_X_pow_sub_C_of_prime Nat.prime_two fun r hr ↦
    not_isSquare_ratFunc_residualQuartic h2 J τ ⟨r, by rw [← sq, hr]⟩

private lemma degree_residualCurvePoly_ne_zero {k : Type*} [Field k] (J τ : k) :
    (ResidualCurvePoly J τ).degree ≠ 0 := by
  rw [Polynomial.degree_eq_natDegree (monic_and_natDegree_residualCurvePoly J τ).1.ne_zero,
    (monic_and_natDegree_residualCurvePoly J τ).2]; decide

private noncomputable def residualCurveRoot {k : Type*} [Field k] (J τ : k) :
    AlgebraicClosure (RatFunc k) :=
  Classical.choose (IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (RatFunc k))
    (ResidualCurvePoly J τ) (degree_residualCurvePoly_ne_zero J τ))

private lemma aeval_residualCurveRoot {k : Type*} [Field k] (J τ : k) :
    Polynomial.aeval (residualCurveRoot J τ) (ResidualCurvePoly J τ) = 0 :=
  Classical.choose_spec (IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (RatFunc k))
    (ResidualCurvePoly J τ) (degree_residualCurvePoly_ne_zero J τ))

private lemma integral_and_minpoly_residualCurveRoot {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (J τ : k) :
    IsIntegral (RatFunc k) (residualCurveRoot J τ) ∧
      minpoly (RatFunc k) (residualCurveRoot J τ) = ResidualCurvePoly J τ :=
  ⟨⟨ResidualCurvePoly J τ, (monic_and_natDegree_residualCurvePoly J τ).1,
      aeval_residualCurveRoot J τ⟩,
    (minpoly.eq_of_irreducible_of_monic (irreducible_residualCurvePoly h2 J τ)
      (aeval_residualCurveRoot J τ) (monic_and_natDegree_residualCurvePoly J τ).1).symm⟩

/-- Intermediate field `(RatFunc k)(y)` inside `AlgebraicClosure (RatFunc k)` generated by a root
`y` of `ResidualCurvePoly J τ`. -/
noncomputable def residualCurveSubfield {k : Type*} [Field k] (J τ : k) :
    IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)) :=
  (RatFunc k)⟮residualCurveRoot J τ⟯

/-- Function field of the residual curve `y^2 = (X^2 - J X + τ)^2 - 4 X` over `RatFunc k`. -/
abbrev ResidualCurveField {k : Type*} [Field k] (J τ : k) : Type _ := ↥(residualCurveSubfield J τ)

/-- Canonical `y`-coordinate generator in `ResidualCurveField J τ`. -/
noncomputable def residualCurveGen {k : Type*} [Field k] (J τ : k) : ResidualCurveField J τ :=
  IntermediateField.AdjoinSimple.gen (RatFunc k) (residualCurveRoot J τ)

theorem adjoin_residualCurveGen {k : Type*} [Field k] (J τ : k) :
    (RatFunc k)⟮residualCurveGen J τ⟯ = ⊤ := by
  let E := residualCurveSubfield J τ
  let S : IntermediateField (RatFunc k) (ResidualCurveField J τ) :=
    (RatFunc k)⟮residualCurveGen J τ⟯
  have hle : E ≤ S.map E.val := IntermediateField.adjoin_le_iff.mpr <|
    Set.singleton_subset_iff.mpr ⟨residualCurveGen J τ,
      IntermediateField.mem_adjoin_simple_self (RatFunc k) (residualCurveGen J τ), rfl⟩
  rw [eq_top_iff]; intro z _; rcases hle z.2 with ⟨w, hw, hwz⟩; exact Subtype.ext hwz ▸ hw

theorem residualCurveGen_sq {k : Type*} [Field k] (J τ : k) :
    residualCurveGen J τ ^ 2 = algebraMap (RatFunc k) (ResidualCurveField J τ)
      (algebraMap k[X] (RatFunc k) (residualQuartic J τ)) := by
  apply Subtype.ext; have haev := aeval_residualCurveRoot J τ
  rw [residualCurvePoly_def, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    sub_eq_zero] at haev; exact haev

/-- Isomorphism `AdjoinRoot (ResidualCurvePoly J τ) ≃ₐ[RatFunc k] ResidualCurveField J τ` when
`(2 : k) ≠ 0`. -/
noncomputable def adjoinRootEquivResidualCurveField {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (J τ : k) : AdjoinRoot (ResidualCurvePoly J τ) ≃ₐ[RatFunc k] ResidualCurveField J τ := by
  obtain ⟨hint, hmin⟩ := integral_and_minpoly_residualCurveRoot h2 J τ
  exact hmin ▸ IntermediateField.adjoinRootEquivAdjoin (RatFunc k) hint

theorem finrank_residualCurveField {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (J τ : k) :
    Module.finrank (RatFunc k) (ResidualCurveField J τ) = 2 := by
  obtain ⟨hint, hmin⟩ := integral_and_minpoly_residualCurveRoot h2 J τ
  change Module.finrank (RatFunc k) ↥(RatFunc k)⟮residualCurveRoot J τ⟯ = 2
  rw [IntermediateField.adjoin.finrank hint, hmin, (monic_and_natDegree_residualCurvePoly J τ).2]

theorem isIntegrallyClosedIn_residualCurveField {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {J τ : k}
    (hns : J ^ 4 * τ + J ^ 3 - 8 * J ^ 2 * τ ^ 2 - 36 * J * τ + 16 * τ ^ 3 - 27 ≠ 0) :
    IsIntegrallyClosedIn k (ResidualCurveField J τ) :=
  TauCeti.isIntegrallyClosedIn_of_sq_eq h2 (squarefree_residualQuartic h2 hns)
    (by rw [natDegree_residualQuartic]; omega) (adjoin_residualCurveGen J τ)
    (residualCurveGen_sq J τ)

/-- **Genus-one theorem for the residual curve**: over any field `k` with `(2 : k) ≠ 0`, whenever
`J^4 τ + J^3 - 8 J^2 τ^2 - 36 J τ + 16 τ^3 - 27 ≠ 0`, `ResidualCurveField J τ` has genus `1`. -/
theorem genus_residualCurveField {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {J τ : k}
    (hns : J ^ 4 * τ + J ^ 3 - 8 * J ^ 2 * τ ^ 2 - 36 * J * τ + 16 * τ ^ 3 - 27 ≠ 0) :
    TauCeti.genus k (ResidualCurveField J τ) = 1 := by
  rw [TauCeti.genus_eq_of_sq_eq h2 (squarefree_residualQuartic h2 hns)
    (by rw [natDegree_residualQuartic]; omega) (adjoin_residualCurveGen J τ)
    (residualCurveGen_sq J τ), natDegree_residualQuartic]

end DiscriminantAndResidualCurve

section QRTDynamics

variable {F : Type*} [Field F]

/-- Somos-4 second-difference ratio sequence `β_n = H_{n-1} H_{n+1} / H_n^2`. -/
noncomputable def somosBeta (H : ℕ → F) (n : ℕ) : F := H (n - 1) * H (n + 1) / H n ^ 2

theorem somosBeta_def (H : ℕ → F) (n : ℕ) : somosBeta H n = H (n - 1) * H (n + 1) / H n ^ 2 := by
  rfl

theorem somosBeta_ne_zero {H : ℕ → F} (hne : ∀ k ≥ 1, H k ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    somosBeta H n ≠ 0 := by
  rw [somosBeta_def]
  exact div_ne_zero (mul_ne_zero (hne (n - 1) (by omega)) (hne (n + 1) (by omega)))
    (pow_ne_zero 2 (hne n (by omega)))

/-- **Somos-4 ratio recurrence**: if `IsSomos4 τ H` and `∀ k ≥ 1, H k ≠ 0`, then for all `n ≥ 3`,
`β_{n-1} β_n^2 β_{n+1} = β_n + τ`. -/
theorem somosBeta_recurrence {τ : F} {H : ℕ → F} (hH : IsSomos4 τ H)
    (hne : ∀ k ≥ 1, H k ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    somosBeta H (n - 1) * somosBeta H n ^ 2 * somosBeta H (n + 1) = somosBeta H n + τ := by
  rcases Nat.exists_eq_add_of_le hn with ⟨j, rfl⟩
  have hstep := (isSomos4_iff.mp hH) (j + 1) (by omega)
  rw [show 3 + j - 1 = j + 2 by omega, show 3 + j + 1 = j + 4 by omega,
    show 3 + j = j + 3 by omega, somosBeta_def, somosBeta_def, somosBeta_def,
    show j + 2 - 1 = j + 1 by omega, show j + 2 + 1 = j + 3 by omega,
    show j + 3 - 1 = j + 2 by omega, show j + 3 + 1 = j + 4 by omega,
    show j + 4 - 1 = j + 3 by omega, show j + 4 + 1 = j + 5 by omega]
  rw [show j + 1 + 4 = j + 5 by omega, show j + 1 + 3 = j + 4 by omega,
    show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega] at hstep
  have := hne (j + 2) (by omega); have := hne (j + 3) (by omega); have := hne (j + 4) (by omega)
  field_simp; linear_combination hstep

/-- Planar QRT step `(u, v) ↦ (v, (v + τ) / (u v^2))` associated with `A(1, τ)`. -/
noncomputable def qrtStep (τ : F) (uv : F × F) : F × F := (uv.2, (uv.2 + τ) / (uv.1 * uv.2 ^ 2))

theorem qrtStep_def (τ : F) (uv : F × F) :
    qrtStep τ uv = (uv.2, (uv.2 + τ) / (uv.1 * uv.2 ^ 2)) := by rfl

@[simp, grind =] theorem qrtStep_fst (τ : F) (uv : F × F) : (qrtStep τ uv).1 = uv.2 := by rfl

@[simp, grind =] theorem qrtStep_snd (τ : F) (uv : F × F) :
    (qrtStep τ uv).2 = (uv.2 + τ) / (uv.1 * uv.2 ^ 2) := by rfl

/-- First integral `u v + u⁻¹ + v⁻¹ + τ (u v)⁻¹` of the Somos-4 QRT map. -/
noncomputable def qrtInvariant (τ u v : F) : F := u * v + u⁻¹ + v⁻¹ + τ * (u * v)⁻¹

theorem qrtInvariant_def (τ u v : F) :
    qrtInvariant τ u v = u * v + u⁻¹ + v⁻¹ + τ * (u * v)⁻¹ := by rfl

theorem qrtInvariant_qrtStep {τ u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (hvt : v + τ ≠ 0) :
    qrtInvariant τ (qrtStep τ (u, v)).1 (qrtStep τ (u, v)).2 = qrtInvariant τ u v := by
  simp only [qrtStep_fst, qrtStep_snd, qrtInvariant_def]; field_simp; ring

theorem qrtInvariant_initial_eq_somosInvariantJ {l m r η τ : F}
    (hl : l ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hη : η ≠ 0) :
    qrtInvariant τ (l * r / m ^ 2) (m * η / r ^ 2) = somosInvariantJ l m r η τ := by
  rw [qrtInvariant_def, somosInvariantJ_def]; field_simp

theorem qrtStep_somosBeta {τ : F} {H : ℕ → F} (hH : IsSomos4 τ H)
    (hne : ∀ k ≥ 1, H k ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    (somosBeta H (k + 1), somosBeta H (k + 2)) =
      qrtStep τ (somosBeta H k, somosBeta H (k + 1)) := by
  have hrec := somosBeta_recurrence hH hne (n := k + 1) (by omega)
  simp only [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 by omega] at hrec
  rw [qrtStep_def]; congr 1
  exact eq_div_of_mul_eq
    (mul_ne_zero (somosBeta_ne_zero hne hk) (pow_ne_zero 2 (somosBeta_ne_zero hne (by omega))))
    (by rw [← hrec]; ring)

/-- Along any positive-index nonvanishing Somos-4 orbit starting at `(l, m, r, η)`, every QRT
state `(β_k, β_{k+1})` (`k ≥ 2`) has constant invariant equal to `somosInvariantJ l m r η τ`. -/
theorem qrtInvariant_somosBeta {l m r η τ : F} {H : ℕ → F} (hH : IsSomos4 τ H)
    (h1 : H 1 = l) (h2 : H 2 = m) (h3 : H 3 = r) (h4 : H 4 = η)
    (hne : ∀ k ≥ 1, H k ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    qrtInvariant τ (somosBeta H k) (somosBeta H (k + 1)) = somosInvariantJ l m r η τ := by
  rcases Nat.exists_eq_add_of_le hk with ⟨j, rfl⟩
  induction j with
  | zero =>
    have hb2 : somosBeta H 2 = l * r / m ^ 2 := by
      rw [somosBeta_def, show 2 - 1 = 1 by rfl, show 2 + 1 = 3 by rfl, h1, h2, h3]
    have hb3 : somosBeta H 3 = m * η / r ^ 2 := by
      rw [somosBeta_def, show 3 - 1 = 2 by rfl, show 3 + 1 = 4 by rfl, h2, h3, h4]
    simp only [Nat.add_zero, hb2, hb3]
    exact qrtInvariant_initial_eq_somosInvariantJ (h1 ▸ hne 1 (by omega)) (h2 ▸ hne 2 (by omega))
      (h3 ▸ hne 3 (by omega)) (h4 ▸ hne 4 (by omega))
  | succ j ih =>
    obtain ⟨hfst, hsnd⟩ := Prod.ext_iff.mp (qrtStep_somosBeta hH hne (k := 2 + j) (by omega))
    dsimp only at hfst hsnd
    have hrec := somosBeta_recurrence hH hne (n := 2 + j + 1) (by omega)
    simp only [Nat.add_sub_cancel, show 2 + j + 1 + 1 = 2 + j + 2 by omega] at hrec
    have hvt : somosBeta H (2 + j + 1) + τ ≠ 0 := by
      rw [← hrec]
      exact mul_ne_zero (mul_ne_zero (somosBeta_ne_zero hne (by omega))
        (pow_ne_zero 2 (somosBeta_ne_zero hne (by omega)))) (somosBeta_ne_zero hne (by omega))
    rw [show 2 + (j + 1) = 2 + j + 1 by omega, show 2 + j + 1 + 1 = 2 + j + 2 by omega,
      hfst, hsnd, qrtInvariant_qrtStep (somosBeta_ne_zero hne (by omega))
        (somosBeta_ne_zero hne (by omega)) hvt, ih (by omega)]

end QRTDynamics

end Papers.arxiv_2609_15754
