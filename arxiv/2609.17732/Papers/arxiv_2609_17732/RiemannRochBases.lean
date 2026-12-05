module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artyom Kuninets, Ekaterina Malygina,
   Evgeniy Melnichuk, "A Polynomial-Time Attack on the McEliece Cryptosystem on Elliptic Codes
   with Arbitrary Divisors", arXiv:2609.17732 (v1), https://arxiv.org/abs/2609.17732. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Papers.arxiv_2609_17732.Defs
public import Papers.arxiv_2609_17732.RiemannRochSingle
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Abel–Jacobi, Involution Fibres, and Arbitrary-Divisor Riemann–Roch Bases (`arXiv:2609.17732v1`)

Formalization of the elliptic-curve divisor-sum / Abel–Jacobi theorem (`th:abel-jacobi`),
degree-`2` involution and fibre characterization (`lem:involution`), and the arbitrary-divisor
Riemann–Roch basis theorem (`th:R-R_Arbitrary`).

## Main declarations

* `Papers.«arxiv-2609.17732».divisorSum_surjective`,
  `Papers.«arxiv-2609.17732».divisorSum_sum_zsmul_ellipticPlace`,
  `Papers.«arxiv-2609.17732».divisorSum_eq_zero_iff_mem_principal`,
  `Papers.«arxiv-2609.17732».linearlyEquivalent_zero_iff_degree_eq_zero_and_divisorSum_eq_zero`,
  `Papers.«arxiv-2609.17732».degreeZeroDivisorClassEquivPoint`: Abel–Jacobi characterization of
  principal divisors and isomorphism `Pic⁰(W) ≃+ W.toAffine.Point` (`th:abel-jacobi`).
* `Papers.«arxiv-2609.17732».principal_rrDoublePoleFn`,
  `Papers.«arxiv-2609.17732».evalAtRational_rrDoublePoleFn_linear_eq_iff`,
  `Papers.«arxiv-2609.17732».rrDoublePolePointEval_linear_eq_iff`,
  `Papers.«arxiv-2609.17732».rrDoublePoleEval_linear_eq_iff`,
  `Papers.«arxiv-2609.17732».rrInvolution_eq_tfae`: principal divisor of `f₂^(P)`, degree-`2`
  fibre characterization via `τ_P`, and distinctness equivalences (`lem:involution`).
* `Papers.«arxiv-2609.17732».doublePointBasisFn_mem_riemannRochSpace`,
  `Papers.«arxiv-2609.17732».linearIndependent_arbitraryBasisFn`,
  `Papers.«arxiv-2609.17732».span_arbitraryBasisFn`,
  `Papers.«arxiv-2609.17732».arbitraryBasis`: basis of `L(∑ i, k_i P_i)` (`th:R-R_Arbitrary`).

## Source correspondence

* `Attack.tex`:
  - `th:abel-jacobi` (lines 515–530)
  - `lem:involution` (lines 535–552)
  - `th:R-R_Arbitrary` (lines 1239–1273)

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17732

open Polynomial TauCeti AlgebraicGeometry
open WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

/-! ### 1. Abel–Jacobi theorem (`th:abel-jacobi`) -/

section AbelJacobi

variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- A degree-zero combination `∑ i ∈ s, n i • ellipticPlace W (P i)` lies in `ker degree`. -/
theorem sum_zsmul_ellipticPlace_mem_ker_degree {ι : Type*} (s : Finset ι)
    (P : ι → W.toAffine.Point) {n : ι → ℤ} (hdeg : ∑ i ∈ s, n i = 0) :
    (∑ i ∈ s, n i • WeilDivisor.ofPoint (ellipticPlace W (P i))) ∈
      (TauCeti.Divisor.degree (k := F) (F := W.toAffine.FunctionField)).ker := by
  rw [AddMonoidHom.mem_ker, map_sum]
  simp only [map_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree, Nat.cast_one,
    smul_eq_mul, mul_one, hdeg]

variable [DecidableEq F]

/-- Surjectivity of `σ : Div⁰(W) →+ W(F)` (`th:abel-jacobi`). -/
theorem divisorSum_surjective :
    Function.Surjective
      (W.toAffine.divisorSum :
        (TauCeti.Divisor.degree (k := F) (F := W.toAffine.FunctionField)).ker →+
          W.toAffine.Point) := by
  intro P
  refine ⟨⟨WeilDivisor.ofPoint (ellipticPlace W P) - WeilDivisor.ofPoint (ellipticPlace W 0),
    by simp only [ellipticPlace_def]; exact W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree P 0⟩,
    ?_⟩
  simpa only [ellipticPlace_def, sub_zero] using W.toAffine.divisorSum_ofPoint_sub_ofPoint P 0

/-- Explicit formula `σ(∑ i, n_i P_i) = ∑ i, [n_i] P_i` (`th:abel-jacobi`). -/
theorem divisorSum_sum_zsmul_ellipticPlace {ι : Type*} (s : Finset ι)
    (P : ι → W.toAffine.Point) {n : ι → ℤ} (hdeg : ∑ i ∈ s, n i = 0) :
    W.toAffine.divisorSum
        ⟨∑ i ∈ s, n i • WeilDivisor.ofPoint (ellipticPlace W (P i)),
          sum_zsmul_ellipticPlace_mem_ker_degree W s P hdeg⟩ =
      ∑ i ∈ s, n i • P i := by
  let d : ι → (TauCeti.Divisor.degree (k := F) (F := W.toAffine.FunctionField)).ker :=
    fun i ↦ ⟨WeilDivisor.ofPoint (ellipticPlace W (P i)) - WeilDivisor.ofPoint (ellipticPlace W 0),
      by simp only [ellipticPlace_def]
         exact W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree (P i) 0⟩
  have hsub : (⟨∑ i ∈ s, n i • WeilDivisor.ofPoint (ellipticPlace W (P i)),
      sum_zsmul_ellipticPlace_mem_ker_degree W s P hdeg⟩ :
        (TauCeti.Divisor.degree (k := F) (F := W.toAffine.FunctionField)).ker) =
      ∑ i ∈ s, n i • d i := by
    apply Subtype.ext
    rw [← AddSubgroup.coe_subtype, map_sum]
    simp only [map_zsmul, AddSubgroup.coe_subtype, d, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, hdeg, zero_smul, sub_zero]
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul]
  dsimp only [d]
  simp only [ellipticPlace_def]
  rw [W.toAffine.divisorSum_ofPoint_sub_ofPoint (P i) 0, sub_zero]

/-- Kernel characterization: `σ(D) = O ↔ D` is principal (`th:abel-jacobi`). -/
theorem divisorSum_eq_zero_iff_mem_principal
    (D : (TauCeti.Divisor.degree (k := F) (F := W.toAffine.FunctionField)).ker) :
    W.toAffine.divisorSum D = 0 ↔
      ∃ z : W.toAffine.FunctionFieldˣ,
        TauCeti.Divisor.principal W.toAffine.isFunctionField z =
          (D : TauCeti.Divisor F W.toAffine.FunctionField) :=
  W.toAffine.divisorSum_eq_zero_iff

/-- A divisor `D` is principal iff `deg(D) = 0` and `σ(D) = O` (`th:abel-jacobi`). -/
theorem exists_principal_eq_iff_degree_eq_zero_and_divisorSum_eq_zero
    (D : TauCeti.Divisor F W.toAffine.FunctionField) :
    (∃ z : W.toAffine.FunctionFieldˣ,
        TauCeti.Divisor.principal W.toAffine.isFunctionField z = D) ↔
      ∃ hdeg : TauCeti.Divisor.degree D = 0, W.toAffine.divisorSum ⟨D, hdeg⟩ = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    have hdeg : TauCeti.Divisor.degree
        (TauCeti.Divisor.principal W.toAffine.isFunctionField z) = 0 :=
      TauCeti.Divisor.degree_principal W.toAffine.isFunctionField z
    exact ⟨hdeg, (divisorSum_eq_zero_iff_mem_principal W ⟨_, hdeg⟩).mpr ⟨z, rfl⟩⟩
  · rintro ⟨hdeg, hsum⟩
    exact (divisorSum_eq_zero_iff_mem_principal W ⟨D, hdeg⟩).mp hsum

/-- Linear equivalence `D ∼ 0 ↔ deg(D) = 0 ∧ σ(D) = O` (`th:abel-jacobi`). -/
theorem linearlyEquivalent_zero_iff_degree_eq_zero_and_divisorSum_eq_zero
    (D : TauCeti.Divisor F W.toAffine.FunctionField) :
    (TauCeti.Place.orderSystem W.toAffine.isFunctionField).LinearlyEquivalent D 0 ↔
      ∃ hdeg : TauCeti.Divisor.degree D = 0, W.toAffine.divisorSum ⟨D, hdeg⟩ = 0 := by
  rw [TauCeti.Divisor.linearlyEquivalent_iff, sub_zero]
  exact exists_principal_eq_iff_degree_eq_zero_and_divisorSum_eq_zero W D

/-- Explicit point-sum criterion `∑ n_i P_i` principal iff `∑ n_i = 0` and `∑ [n_i] P_i = O`
(`th:abel-jacobi`). -/
theorem exists_principal_eq_sum_zsmul_ellipticPlace_iff {ι : Type*} (s : Finset ι)
    (P : ι → W.toAffine.Point) (n : ι → ℤ) :
    (∃ z : W.toAffine.FunctionFieldˣ,
        TauCeti.Divisor.principal W.toAffine.isFunctionField z =
          ∑ i ∈ s, n i • WeilDivisor.ofPoint (ellipticPlace W (P i))) ↔
      ∑ i ∈ s, n i = 0 ∧ ∑ i ∈ s, n i • P i = 0 := by
  have hdeg_eq : TauCeti.Divisor.degree
      (∑ i ∈ s, n i • WeilDivisor.ofPoint (ellipticPlace W (P i))) = ∑ i ∈ s, n i := by
    rw [map_sum]
    simp only [map_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree, Nat.cast_one,
      smul_eq_mul, mul_one]
  constructor
  · intro hz
    obtain ⟨hdeg, hsum⟩ :=
      (exists_principal_eq_iff_degree_eq_zero_and_divisorSum_eq_zero W _).mp hz
    have hdeg' : ∑ i ∈ s, n i = 0 := hdeg_eq ▸ hdeg
    refine ⟨hdeg', ?_⟩
    rwa [divisorSum_sum_zsmul_ellipticPlace W s P hdeg'] at hsum
  · rintro ⟨hdeg, hsum⟩
    refine (exists_principal_eq_iff_degree_eq_zero_and_divisorSum_eq_zero W _).mpr
      ⟨hdeg_eq.trans hdeg, ?_⟩
    rw [divisorSum_sum_zsmul_ellipticPlace W s P hdeg]
    exact hsum

/-- The Abel–Jacobi isomorphism `Pic⁰(W) ≃+ W(F)` induced by `σ` (`th:abel-jacobi`). -/
def degreeZeroDivisorClassEquivPoint :
    (TauCeti.Divisor.degreeClass W.toAffine.isFunctionField).ker ≃+ W.toAffine.Point :=
  W.toAffine.pointEquivDegreeZeroDivisorClass.symm

/-- Definitional unfolding of `degreeZeroDivisorClassEquivPoint`. -/
theorem degreeZeroDivisorClassEquivPoint_apply
    (c : (TauCeti.Divisor.degreeClass W.toAffine.isFunctionField).ker) :
    degreeZeroDivisorClassEquivPoint W c = W.toAffine.pointEquivDegreeZeroDivisorClass.symm c := by
  rfl

/-- Inverse evaluation of `degreeZeroDivisorClassEquivPoint` on a rational point `P`. -/
theorem degreeZeroDivisorClassEquivPoint_symm_apply (P : W.toAffine.Point) :
    (degreeZeroDivisorClassEquivPoint W).symm P =
      W.toAffine.pointEquivDegreeZeroDivisorClass P := by
  rfl

/-- Compatibility `σ(D) = degreeZeroDivisorClassEquivPoint [D]` (`th:abel-jacobi`). -/
theorem divisorSum_eq_degreeZeroDivisorClassEquivPoint
    (D : (TauCeti.Divisor.degree (k := F) (F := W.toAffine.FunctionField)).ker) :
    W.toAffine.divisorSum D =
      degreeZeroDivisorClassEquivPoint W
        (TauCeti.Divisor.degreeZeroClassHom W.toAffine.isFunctionField D) :=
  W.toAffine.divisorSum_apply D

end AbelJacobi

/-! ### 2. Degree-2 involution and fibre characterization (`lem:involution`) -/

section InvolutionFibre

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)

/-- `rrDoublePoleFn W α β` is nonzero in `W.toAffine.FunctionField`. -/
theorem rrDoublePoleFn_ne_zero {α β : F} : rrDoublePoleFn W α β ≠ 0 := by
  rw [← singlePointBasisFn_two]
  exact singlePointBasisFn_ne_zero W

/-- Totalized coordinate evaluation of `f₂^(P)` on all points `Q : W.toAffine.Point` (`Q ≠ P`). -/
def rrDoublePolePointEval (α β : F) (Q : W.toAffine.Point) : F :=
  match Q with
  | 0 => 0
  | .some x y _ =>
    if x = α ∧ W.toAffine.negY α β ≠ β then taylorExpandSeq W α (W.toAffine.negY α β) 2
    else rrDoublePoleEval W α β x y

/-- Definitional unfolding of `rrDoublePolePointEval` at `0`. -/
@[simp, grind =]
theorem rrDoublePolePointEval_zero (α β : F) :
    rrDoublePolePointEval W α β 0 = 0 := by rfl

/-- Coordinate formula for `rrDoublePolePointEval` at `.some x y hQ` with `x ≠ α`. -/
theorem rrDoublePolePointEval_some_of_x_ne (α β : F) {x y : F}
    (hQ : W.toAffine.Nonsingular x y) (hx : x ≠ α) :
    rrDoublePolePointEval W α β (.some x y hQ) = rrDoublePoleEval W α β x y := by
  simp [rrDoublePolePointEval, hx]

/-- Coordinate formula for `rrDoublePolePointEval` when `P ∈ E[2]`. -/
theorem rrDoublePolePointEval_some_of_twoTorsion {α β : F}
    (h2 : W.toAffine.negY α β = β) {x y : F} (hQ : W.toAffine.Nonsingular x y) :
    rrDoublePolePointEval W α β (.some x y hQ) = rrDoublePoleEval W α β x y := by
  dsimp only [rrDoublePolePointEval]
  split_ifs with h
  · exact absurd h2 h.2
  · rfl

/-- Coordinate formula for `rrDoublePolePointEval` at `-P` when `P ∉ E[2]`. -/
theorem rrDoublePolePointEval_neg_of_not_twoTorsion {α β : F}
    (hns : W.toAffine.Nonsingular α β) (hnot2 : W.toAffine.negY α β ≠ β) :
    rrDoublePolePointEval W α β (-Point.some α β hns) =
      taylorExpandSeq W α (W.toAffine.negY α β) 2 := by
  have hn : -Point.some α β hns =
      Point.some α (W.toAffine.negY α β) ((nonsingular_neg ..).mpr hns) := rfl
  rw [hn]
  dsimp only [rrDoublePolePointEval]
  split_ifs with h
  · rfl
  · exact absurd ⟨rfl, hnot2⟩ h

/-- If `R ≠ P`, then `τ_P(R) = [2]P - R ≠ P`. -/
theorem rrInvolution_ne_self_of_ne {P R : W.toAffine.Point} (hRP : R ≠ P) :
    rrInvolution W P R ≠ P := by
  intro h
  apply hRP
  rw [← rrInvolution_rrInvolution W P R, h, rrInvolution_apply, two_zsmul, add_sub_cancel_right]

variable [W.IsElliptic]

/-- Exact principal divisor `div(f₂^(P)) = ([2]P) + (P_∞) - 2(P)` (`lem:involution`). -/
theorem principal_rrDoublePoleFn {α β : F} (hns : W.toAffine.Nonsingular α β) :
    TauCeti.Divisor.principal W.toAffine.isFunctionField
        (Units.mk0 (rrDoublePoleFn W α β) (rrDoublePoleFn_ne_zero W)) =
      WeilDivisor.ofPoint (ellipticPlace W ((2 : ℤ) • Point.some α β hns)) +
        WeilDivisor.ofPoint (ellipticPlace W 0) -
        (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some α β hns)) := by
  set P : W.toAffine.Point := .some α β hns
  set f₂ := rrDoublePoleFn W α β
  set z := Units.mk0 f₂ (rrDoublePoleFn_ne_zero W)
  have hfP : (ellipticPlace W P).ord f₂ = -2 := by
    dsimp only [f₂]
    rw [← singlePointBasisFn_two]
    exact ellipticPlace_ord_singlePointBasisFn_self W hns le_rfl
  have hfQ : ∀ Q : TauCeti.Place F W.toAffine.FunctionField,
      Q ≠ ellipticPlace W P → 0 ≤ Q.ord f₂ := fun Q hQ ↦ by
    dsimp only [f₂]
    rw [← singlePointBasisFn_two]
    exact ord_singlePointBasisFn_nonneg_of_ne W hns le_rfl hQ
  have hf0 : 1 ≤ (ellipticPlace W 0).ord f₂ := by
    dsimp only [f₂]
    rw [infinity_ord_rrDoublePoleFn]
    split_ifs <;> omega
  set D₀ : TauCeti.Divisor F W.toAffine.FunctionField :=
    TauCeti.Divisor.principal W.toAffine.isFunctionField z +
      (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W P) -
      WeilDivisor.ofPoint (ellipticPlace W 0)
  have hP0 : ellipticPlace W P ≠ ellipticPlace W 0 :=
    (ellipticPlace_injective W).ne (Point.some_ne_zero hns)
  have hD₀_nonneg : 0 ≤ D₀ := by
    intro Q
    rw [Finsupp.coe_zero, Pi.zero_apply]
    change 0 ≤ D₀.coeff Q
    dsimp only [D₀]
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      TauCeti.Divisor.coeff_principal, Units.val_mk0]
    rcases eq_or_ne Q (ellipticPlace W P) with rfl | hQP
    · rw [hfP, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hP0]
      norm_num
    · rcases eq_or_ne Q (ellipticPlace W 0) with rfl | hQ0
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQP, WeilDivisor.coeff_ofPoint_self]
        omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQP, WeilDivisor.coeff_ofPoint_of_ne hQ0]
        have := hfQ Q hQP
        omega
  have hD₀_deg : TauCeti.Divisor.degree D₀ = 1 := by
    dsimp only [D₀]
    rw [map_sub, map_add, TauCeti.Divisor.degree_principal, map_zsmul,
      TauCeti.Divisor.degree_ofPoint, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree,
      ellipticPlace_degree]
    norm_num
  obtain ⟨R, hRdeg, hR⟩ :=
    TauCeti.Divisor.exists_eq_ofPoint_of_degree_eq_one W.toAffine.isFunctionField hD₀_nonneg hD₀_deg
  let A : W.toAffine.Point := (W.toAffine.pointEquivDegreeOnePlace).symm ⟨R, hRdeg⟩
  have hAR : ellipticPlace W A = R := by
    rw [ellipticPlace_def, Equiv.apply_symm_apply]
  have hprin : TauCeti.Divisor.principal W.toAffine.isFunctionField z =
      WeilDivisor.ofPoint (ellipticPlace W A) + WeilDivisor.ofPoint (ellipticPlace W 0) -
        (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W P) := by
    rw [hAR, ← hR]
    dsimp only [D₀]
    abel
  let D₁ : (TauCeti.Divisor.degree (k := F) (F := W.toAffine.FunctionField)).ker :=
    ⟨TauCeti.Divisor.principal W.toAffine.isFunctionField z,
      by rw [AddMonoidHom.mem_ker, TauCeti.Divisor.degree_principal]⟩
  have hD₁_eq : D₁ =
      ⟨_, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree A 0⟩ -
        (2 : ℤ) • ⟨_, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree P 0⟩ := by
    apply Subtype.ext
    dsimp only [D₁]
    rw [← AddSubgroup.coe_subtype, map_sub, map_zsmul]
    simp only [AddSubgroup.coe_subtype, hprin, ellipticPlace_def, smul_sub, two_zsmul]
    abel
  have hsum0 : W.toAffine.divisorSum D₁ = 0 :=
    (divisorSum_eq_zero_iff_mem_principal W D₁).mpr ⟨z, rfl⟩
  rw [hD₁_eq, map_sub, map_zsmul, W.toAffine.divisorSum_ofPoint_sub_ofPoint,
    W.toAffine.divisorSum_ofPoint_sub_ofPoint, sub_zero, sub_zero] at hsum0
  have hA : A = (2 : ℤ) • P := sub_eq_zero.mp hsum0
  rw [← hA]
  exact hprin

/-- Away from `P`, `rrDoublePoleFn W α β` lies in `𝒪_Q`. -/
theorem rrDoublePoleFn_mem_integers_of_ne {α β : F} (hns : W.toAffine.Nonsingular α β)
    {Q : TauCeti.Place F W.toAffine.FunctionField}
    (hQ : Q ≠ ellipticPlace W (.some α β hns)) :
    rrDoublePoleFn W α β ∈ Q.integers := by
  rw [Q.mem_integers_iff_ord_nonneg, ← singlePointBasisFn_two]
  exact ord_singlePointBasisFn_nonneg_of_ne W hns le_rfl hQ

/-- Rational-place evaluation of `f₂^(P)` at `P_∞ = 0` is `0`. -/
theorem evalAtRational_rrDoublePoleFn_zero {α β : F} (hns : W.toAffine.Nonsingular α β) :
    let Q := ellipticPlace W 0
    have hQ : Q ≠ ellipticPlace W (.some α β hns) :=
      (ellipticPlace_injective W).ne (Point.some_ne_zero hns).symm
    Q.evalAtRational (ellipticPlace_degree W 0)
      ⟨rrDoublePoleFn W α β, rrDoublePoleFn_mem_integers_of_ne W hns hQ⟩ = 0 := by
  intro Q hQ
  rw [Q.evalAtRational_eq_zero_iff_valuation_lt_one,
    Q.valuation_lt_one_iff_ord_pos (rrDoublePoleFn_ne_zero W)]
  dsimp only [Q]
  rw [infinity_ord_rrDoublePoleFn]
  split_ifs <;> norm_num

/-- Rational-place evaluation of `f₂^(P)` at `.some x y hQ` with `x ≠ α` is `rrDoublePoleEval`. -/
theorem evalAtRational_rrDoublePoleFn_some_of_x_ne {α β x y : F}
    (hns : W.toAffine.Nonsingular α β) (hQ : W.toAffine.Nonsingular x y) (hx : x ≠ α) :
    let Q := ellipticPlace W (.some x y hQ)
    have hQP : Q ≠ ellipticPlace W (.some α β hns) :=
      (ellipticPlace_injective W).ne (fun h ↦ hx (Point.some.injEq .. |>.mp h).1)
    Q.evalAtRational (ellipticPlace_degree W (.some x y hQ))
      ⟨rrDoublePoleFn W α β, rrDoublePoleFn_mem_integers_of_ne W hns hQP⟩ =
        rrDoublePoleEval W α β x y := by
  intro Q hQP
  by_cases h2 : W.toAffine.negY α β = β
  · have hq : (C (X - C α) : F[X][Y]).evalEval x y ≠ 0 := by
      rw [evalEval_C, eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr hx
    obtain ⟨hf', hev⟩ := ellipticPlace_evalAtRational_div W hQ hq (p := (1 : F[X][Y]))
    have hfeq : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (1 : F[X][Y])) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (C (X - C α))) = rrDoublePoleFn W α β := by
      rw [rrDoublePoleFn_of_twoTorsion W h2, map_one, map_one,
        ← algebraMap_polynomial_eq_mk_C, map_sub, ← W.toAffine.genericX_eq_algebraMap,
        ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
    rw [rrDoublePoleEval_of_twoTorsion W x y h2]
    have hev' : ((1 : F[X][Y]).evalEval x y) / (C (X - C α)).evalEval x y = 1 / (x - α) := by
      rw [evalEval_one, evalEval_C, eval_sub, eval_X, eval_C]
    rw [← hev', ← hev]
    congr 1
    exact Subtype.ext hfeq.symm
  · set β' := W.toAffine.negY α β
    set γ := tangentSlope W α β'
    let yPoly : F[X][Y] := Y
    let p : F[X][Y] := yPoly - C (C β' + C γ * (X - C α))
    let q : F[X][Y] := C ((X - C α) ^ 2)
    have hq : q.evalEval x y ≠ 0 := by
      dsimp only [q]
      rw [evalEval_C, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero 2 (sub_ne_zero.mpr hx)
    obtain ⟨hf', hev⟩ := ellipticPlace_evalAtRational_div W hQ hq (p := p)
    have hfeq : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine p) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine q) = rrDoublePoleFn W α β := by
      dsimp only [p, q, yPoly]
      rw [rrDoublePoleFn_of_not_twoTorsion W h2, map_sub, map_sub, ← W.toAffine.genericY_def,
        ← algebraMap_polynomial_eq_mk_C, ← algebraMap_polynomial_eq_mk_C]
      simp only [map_add, map_mul, map_sub, map_pow, ← W.toAffine.genericX_eq_algebraMap,
        ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
      ring
    rw [rrDoublePoleEval_of_not_twoTorsion W x y h2]
    have hev' : p.evalEval x y / q.evalEval x y = (y - β' - γ * (x - α)) / (x - α) ^ 2 := by
      dsimp only [p, q, yPoly]
      simp only [evalEval_sub, evalEval_X, evalEval_C, eval_add, eval_mul, eval_pow, eval_sub,
        eval_X, eval_C]
      ring
    rw [← hev', ← hev]
    congr 1
    exact Subtype.ext hfeq.symm

/-- Rational-place evaluation of `f₂^(P)` at `-P` when `P ∉ E[2]` is `c₂`. -/
theorem evalAtRational_rrDoublePoleFn_neg {α β : F} (hns : W.toAffine.Nonsingular α β)
    (hnot2 : W.toAffine.negY α β ≠ β) :
    let Q := ellipticPlace W (-Point.some α β hns)
    have hQP : Q ≠ ellipticPlace W (.some α β hns) :=
      (ellipticPlace_injective W).ne (fun h ↦ hnot2 (by simpa [Point.neg_some] using h))
    Q.evalAtRational (ellipticPlace_degree W (-Point.some α β hns))
      ⟨rrDoublePoleFn W α β, rrDoublePoleFn_mem_integers_of_ne W hns hQP⟩ =
        taylorExpandSeq W α (W.toAffine.negY α β) 2 := by
  intro Q hQP
  rw [Q.evalAtRational_eq_iff_valuation_sub_lt_one]
  set β' := W.toAffine.negY α β
  set c₂ := taylorExpandSeq W α β' 2
  rcases eq_or_ne (rrDoublePoleFn W α β - algebraMap F W.toAffine.FunctionField c₂) 0 with h0 | hne
  · rw [h0, map_zero]
    exact zero_lt_one
  · rw [Q.valuation_lt_one_iff_ord_pos hne]
    have hA3 : singlePointNumeratorPoly W α β' 3 =
        singlePointNumeratorPoly W α β' 2 - C c₂ * (X - C α) ^ 2 := by
      rw [singlePointNumeratorPoly_def, singlePointNumeratorPoly_def]
      have hico2 : Finset.Ico 1 2 = {1} := by decide
      have hico3 : Finset.Ico 1 3 = {1, 2} := by decide
      rw [hico2, hico3, Finset.sum_singleton, Finset.sum_pair (by decide)]
      dsimp only [c₂]
      ring
    have hsub : rrDoublePoleFn W α β - algebraMap F W.toAffine.FunctionField c₂ =
        (W.toAffine.genericY +
          algebraMap F[X] W.toAffine.FunctionField (singlePointNumeratorPoly W α β' 3)) /
          (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) ^ 2 := by
      rw [← singlePointBasisFn_two, singlePointBasisFn_of_not_twoTorsion W hnot2 2, hA3]
      simp only [map_sub, map_mul, map_pow, ← W.toAffine.genericX_eq_algebraMap,
        ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
      have ht0 := genericX_sub_ne_zero W α
      field_simp [ht0]
      ring
    have hnum_ord : (3 : ℤ) ≤ Q.ord (W.toAffine.genericY +
        algebraMap F[X] W.toAffine.FunctionField (singlePointNumeratorPoly W α β' 3)) :=
      ellipticPlace_neg_ord_singlePointNumerator_ge W hns hnot2 3
    have hden_ord : Q.ord ((W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) ^ 2) =
        2 := by
      rw [TauCeti.Place.ord_pow, ellipticPlace_neg_ord_genericX_sub W hns hnot2]
      norm_num
    rw [hsub, Q.ord_div (genericY_add_algebraMap_ne_zero W _)
      (pow_ne_zero 2 (genericX_sub_ne_zero W α)), hden_ord]
    omega

/-- Rational-place evaluation of `rrDoublePoleFn W α β` equals `rrDoublePolePointEval` everywhere
away from `P`. -/
theorem evalAtRational_rrDoublePoleFn_eq_rrDoublePolePointEval {α β : F}
    (hns : W.toAffine.Nonsingular α β) {Q : W.toAffine.Point}
    (hQP : Q ≠ Point.some α β hns) :
    have hQ : ellipticPlace W Q ≠ ellipticPlace W (.some α β hns) :=
      (ellipticPlace_injective W).ne hQP
    (ellipticPlace W Q).evalAtRational (ellipticPlace_degree W Q)
      ⟨rrDoublePoleFn W α β, rrDoublePoleFn_mem_integers_of_ne W hns hQ⟩ =
        rrDoublePolePointEval W α β Q := by
  intro hQ
  rcases Q with _ | ⟨x, y, hQns⟩
  · change (ellipticPlace W 0).evalAtRational (ellipticPlace_degree W 0)
        ⟨rrDoublePoleFn W α β, rrDoublePoleFn_mem_integers_of_ne W hns hQ⟩ = 0
    exact evalAtRational_rrDoublePoleFn_zero W hns
  · by_cases hx : x = α
    · rcases hx.symm with rfl
      have hor := Point.eq_or_eq_neg_of_xCoord_eq (Point.some_ne_zero hQns)
        (Point.some_ne_zero hns) (by simp [Point.xCoord_some])
      have hQnP : Point.some α y hQns = -Point.some α β hns := hor.resolve_left hQP
      have hy : y = W.toAffine.negY α β := by
        simpa [Point.neg_some] using hQnP
      have hnot2 : W.toAffine.negY α β ≠ β := by
        intro h2
        apply hQP
        simp only [Point.some.injEq, true_and]
        exact hy.trans h2
      have hneg_ev := evalAtRational_rrDoublePoleFn_neg W hns hnot2
      have heval_eq : ∀ {Q₁ Q₂ : W.toAffine.Point} (h : Q₁ = Q₂)
          (hQ₁ : ellipticPlace W Q₁ ≠ ellipticPlace W (.some α β hns))
          (hQ₂ : ellipticPlace W Q₂ ≠ ellipticPlace W (.some α β hns)),
          (ellipticPlace W Q₁).evalAtRational (ellipticPlace_degree W Q₁)
            ⟨rrDoublePoleFn W α β, rrDoublePoleFn_mem_integers_of_ne W hns hQ₁⟩ =
          (ellipticPlace W Q₂).evalAtRational (ellipticPlace_degree W Q₂)
            ⟨rrDoublePoleFn W α β, rrDoublePoleFn_mem_integers_of_ne W hns hQ₂⟩ := by
        rintro Q₁ _ rfl _ _
        rfl
      have hQP' : ellipticPlace W (-Point.some α β hns) ≠ ellipticPlace W (.some α β hns) :=
        (ellipticPlace_injective W).ne (fun h ↦ hnot2 (by simpa [Point.neg_some] using h))
      rw [heval_eq hQnP hQ hQP', hneg_ev]
      dsimp only [rrDoublePolePointEval]
      split_ifs with h
      · rfl
      · exact absurd ⟨rfl, hnot2⟩ h
    · rw [rrDoublePolePointEval_some_of_x_ne W α β hQns hx]
      exact evalAtRational_rrDoublePoleFn_some_of_x_ne W hns hQns hx

/-- Away from `P`, `a • f₂^(P) + b` lies in `𝒪_Q`. -/
theorem rrDoublePoleFn_linear_mem_integers {α β : F} (hns : W.toAffine.Nonsingular α β)
    (a b : F) {Q : W.toAffine.Point} (hQP : Q ≠ Point.some α β hns) :
    a • rrDoublePoleFn W α β + algebraMap F W.toAffine.FunctionField b ∈
      (ellipticPlace W Q).integers := by
  rw [Algebra.smul_def]
  exact AddMemClass.add_mem
    (MulMemClass.mul_mem ((ellipticPlace W Q).algebraMap_mem_integers a)
      (rrDoublePoleFn_mem_integers_of_ne W hns ((ellipticPlace_injective W).ne hQP)))
    ((ellipticPlace W Q).algebraMap_mem_integers b)

/-- Rational-place evaluation of `a • f₂^(P) + b` at `Q ≠ P` is `a * f₂^(P)(Q) + b`. -/
theorem evalAtRational_rrDoublePoleFn_linear_apply {α β : F}
    (hns : W.toAffine.Nonsingular α β) (a b : F) {Q : W.toAffine.Point}
    (hQP : Q ≠ Point.some α β hns) :
    (ellipticPlace W Q).evalAtRational (ellipticPlace_degree W Q)
        ⟨a • rrDoublePoleFn W α β + algebraMap F W.toAffine.FunctionField b,
          rrDoublePoleFn_linear_mem_integers W hns a b hQP⟩ =
      a * (ellipticPlace W Q).evalAtRational (ellipticPlace_degree W Q)
        ⟨rrDoublePoleFn W α β,
          rrDoublePoleFn_mem_integers_of_ne W hns ((ellipticPlace_injective W).ne hQP)⟩ + b := by
  let Q' := ellipticPlace W Q
  let f₂' : Q'.integers := ⟨rrDoublePoleFn W α β,
    rrDoublePoleFn_mem_integers_of_ne W hns ((ellipticPlace_injective W).ne hQP)⟩
  have hcoe : (⟨a • rrDoublePoleFn W α β + algebraMap F W.toAffine.FunctionField b,
      rrDoublePoleFn_linear_mem_integers W hns a b hQP⟩ : Q'.integers) =
      algebraMap F Q'.integers a * f₂' + algebraMap F Q'.integers b := by
    apply Subtype.ext
    change a • rrDoublePoleFn W α β + algebraMap F W.toAffine.FunctionField b =
      (algebraMap F Q'.integers a : W.toAffine.FunctionField) * (f₂' : W.toAffine.FunctionField) +
        (algebraMap F Q'.integers b : W.toAffine.FunctionField)
    rw [Q'.coe_algebraMap_constants, Q'.coe_algebraMap_constants, Algebra.smul_def]
  rw [hcoe, map_add, map_mul, TauCeti.Place.evalAtRational_algebraMap,
    TauCeti.Place.evalAtRational_algebraMap]

/-- Universal degree-`2` fibre characterization (`lem:involution`): for `a ≠ 0` and `Q, R ≠ P`,
`(a • f₂^(P) + b)(Q) = (a • f₂^(P) + b)(R) ↔ Q = R ∨ Q = τ_P(R)`. -/
theorem evalAtRational_rrDoublePoleFn_linear_eq_iff {α β : F}
    (hns : W.toAffine.Nonsingular α β) {a : F} (ha : a ≠ 0) (b : F) {Q R : W.toAffine.Point}
    (hQP : Q ≠ Point.some α β hns) (hRP : R ≠ Point.some α β hns) :
    (ellipticPlace W Q).evalAtRational (ellipticPlace_degree W Q)
          ⟨a • rrDoublePoleFn W α β + algebraMap F W.toAffine.FunctionField b,
            rrDoublePoleFn_linear_mem_integers W hns a b hQP⟩ =
        (ellipticPlace W R).evalAtRational (ellipticPlace_degree W R)
          ⟨a • rrDoublePoleFn W α β + algebraMap F W.toAffine.FunctionField b,
            rrDoublePoleFn_linear_mem_integers W hns a b hRP⟩ ↔
      Q = R ∨ Q = rrInvolution W (.some α β hns) R := by
  set P : W.toAffine.Point := .some α β hns
  set f_ab := a • rrDoublePoleFn W α β + algebraMap F W.toAffine.FunctionField b
  set lam := (ellipticPlace W R).evalAtRational (ellipticPlace_degree W R)
    ⟨f_ab, rrDoublePoleFn_linear_mem_integers W hns a b hRP⟩
  set g := f_ab - algebraMap F W.toAffine.FunctionField lam
  have hg_eq : g = a • rrDoublePoleFn W α β + algebraMap F W.toAffine.FunctionField (b - lam) := by
    simp only [g, f_ab, map_sub]
    abel
  have hord_af : (ellipticPlace W P).ord (a • rrDoublePoleFn W α β) = -2 := by
    rw [Algebra.smul_def,
      (ellipticPlace W P).ord_mul ((_root_.map_ne_zero _).mpr ha) (rrDoublePoleFn_ne_zero W),
      TauCeti.Place.ord_algebraMap, zero_add, ← singlePointBasisFn_two,
      ellipticPlace_ord_singlePointBasisFn_self W hns le_rfl]
    norm_num
  have hg0 : g ≠ 0 := by
    intro h0
    have hneg : a • rrDoublePoleFn W α β =
        -algebraMap F W.toAffine.FunctionField (b - lam) := eq_neg_of_add_eq_zero_left (hg_eq ▸ h0)
    have hord := congrArg (ellipticPlace W P).ord hneg
    rw [hord_af, TauCeti.Place.ord_neg, TauCeti.Place.ord_algebraMap] at hord
    omega
  have hPg : (ellipticPlace W P).ord g = -2 := by
    rw [hg_eq]
    rcases eq_or_ne (b - lam) 0 with hbl | hbl
    · rw [hbl, map_zero, add_zero, hord_af]
    · have hne : (ellipticPlace W P).ord (a • rrDoublePoleFn W α β) ≠
          (ellipticPlace W P).ord (algebraMap F W.toAffine.FunctionField (b - lam)) := by
        rw [hord_af, TauCeti.Place.ord_algebraMap]
        norm_num
      have haf0 : a • rrDoublePoleFn W α β ≠ 0 :=
        smul_ne_zero ha (rrDoublePoleFn_ne_zero W)
      rw [(ellipticPlace W P).ord_add_eq_min_of_ord_ne haf0 ((_root_.map_ne_zero _).mpr hbl) hne,
        hord_af, TauCeti.Place.ord_algebraMap]
      norm_num
  have hQg : ∀ S : TauCeti.Place F W.toAffine.FunctionField,
      S ≠ ellipticPlace W P → 0 ≤ S.ord g := fun S hSP ↦ by
    rw [hg_eq]
    refine le_trans ?_ (S.min_ord_le_ord_add (hg_eq ▸ hg0))
    rw [le_min_iff, TauCeti.Place.ord_algebraMap]
    refine ⟨?_, le_rfl⟩
    rw [Algebra.smul_def,
      S.ord_mul ((_root_.map_ne_zero _).mpr ha) (rrDoublePoleFn_ne_zero W),
      TauCeti.Place.ord_algebraMap, zero_add, ← singlePointBasisFn_two]
    exact ord_singlePointBasisFn_nonneg_of_ne W hns le_rfl hSP
  set zg := Units.mk0 g hg0
  have hpoles : TauCeti.Divisor.poles W.toAffine.isFunctionField zg =
      (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W P) :=
    TauCeti.Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg W.toAffine.isFunctionField
      (z := zg) hPg hQg
  have hzeros_eq : TauCeti.Divisor.zeros W.toAffine.isFunctionField zg =
      TauCeti.Divisor.principal W.toAffine.isFunctionField zg +
        (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W P) := by
    rw [← hpoles, ← TauCeti.Divisor.zeros_sub_poles W.toAffine.isFunctionField zg]
    abel
  have hdeg_zeros : TauCeti.Divisor.degree (TauCeti.Divisor.zeros W.toAffine.isFunctionField zg) =
      2 := by
    rw [hzeros_eq, map_add, TauCeti.Divisor.degree_principal, zero_add, map_zsmul,
      TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
    norm_num
  have hg_mem (S : W.toAffine.Point) (hSP : S ≠ P) : g ∈ (ellipticPlace W S).integers :=
    (ellipticPlace W S).integers.sub_mem (rrDoublePoleFn_linear_mem_integers W hns a b hSP)
      ((ellipticPlace W S).algebraMap_mem_integers lam)
  have heval_g (S : W.toAffine.Point) (hSP : S ≠ P) :
      (ellipticPlace W S).evalAtRational (ellipticPlace_degree W S) ⟨g, hg_mem S hSP⟩ =
        (ellipticPlace W S).evalAtRational (ellipticPlace_degree W S)
          ⟨f_ab, rrDoublePoleFn_linear_mem_integers W hns a b hSP⟩ - lam := by
    let S' := ellipticPlace W S
    have hcoe : (⟨g, hg_mem S hSP⟩ : S'.integers) =
        ⟨f_ab, rrDoublePoleFn_linear_mem_integers W hns a b hSP⟩ -
          algebraMap F S'.integers lam := by
      apply Subtype.ext
      change g = f_ab - (algebraMap F S'.integers lam : W.toAffine.FunctionField)
      rw [S'.coe_algebraMap_constants]
    rw [hcoe, map_sub, TauCeti.Place.evalAtRational_algebraMap]
  have hR_pos : 0 < (ellipticPlace W R).ord g := by
    rw [← (ellipticPlace W R).valuation_lt_one_iff_ord_pos hg0,
      ← (ellipticPlace W R).evalAtRational_eq_zero_iff_valuation_lt_one (ellipticPlace_degree W R)
        ⟨g, hg_mem R hRP⟩, heval_g R hRP, sub_self]
  have hR_le : WeilDivisor.ofPoint (ellipticPlace W R) ≤
      TauCeti.Divisor.zeros W.toAffine.isFunctionField zg := by
    intro S
    change (WeilDivisor.ofPoint (ellipticPlace W R)).coeff S ≤
      (TauCeti.Divisor.zeros W.toAffine.isFunctionField zg).coeff S
    rw [TauCeti.Divisor.coeff_zeros]
    rcases eq_or_ne S (ellipticPlace W R) with rfl | hSR
    · rw [WeilDivisor.coeff_ofPoint_self]
      exact le_sup_of_le_left hR_pos
    · rw [WeilDivisor.coeff_ofPoint_of_ne hSR]
      exact le_sup_right
  set D₁ := TauCeti.Divisor.zeros W.toAffine.isFunctionField zg -
    WeilDivisor.ofPoint (ellipticPlace W R)
  have hD₁_nonneg : 0 ≤ D₁ := sub_nonneg.mpr hR_le
  have hD₁_deg : TauCeti.Divisor.degree D₁ = 1 := by
    dsimp only [D₁]
    rw [map_sub, hdeg_zeros, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
    norm_num
  obtain ⟨S₀, hS₀deg, hS₀⟩ :=
    TauCeti.Divisor.exists_eq_ofPoint_of_degree_eq_one W.toAffine.isFunctionField hD₁_nonneg hD₁_deg
  let B : W.toAffine.Point := (W.toAffine.pointEquivDegreeOnePlace).symm ⟨S₀, hS₀deg⟩
  have hBS₀ : ellipticPlace W B = S₀ := by
    rw [ellipticPlace_def, Equiv.apply_symm_apply]
  have hzeros_pts : TauCeti.Divisor.zeros W.toAffine.isFunctionField zg =
      WeilDivisor.ofPoint (ellipticPlace W R) + WeilDivisor.ofPoint (ellipticPlace W B) := by
    rw [hBS₀, ← hS₀]
    dsimp only [D₁]
    abel
  let D₂ : (TauCeti.Divisor.degree (k := F) (F := W.toAffine.FunctionField)).ker :=
    ⟨TauCeti.Divisor.principal W.toAffine.isFunctionField zg,
      by rw [AddMonoidHom.mem_ker, TauCeti.Divisor.degree_principal]⟩
  have hD₂_eq : D₂ =
      ⟨_, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree R 0⟩ +
        ⟨_, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree B 0⟩ -
        (2 : ℤ) • ⟨_, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree P 0⟩ := by
    apply Subtype.ext
    have hprin : TauCeti.Divisor.principal W.toAffine.isFunctionField zg =
        WeilDivisor.ofPoint (ellipticPlace W R) + WeilDivisor.ofPoint (ellipticPlace W B) -
          (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W P) := by
      rw [← hzeros_pts, hzeros_eq, add_sub_cancel_right]
    dsimp only [D₂]
    rw [← AddSubgroup.coe_subtype, map_sub, map_add, map_zsmul]
    simp only [AddSubgroup.coe_subtype, hprin, ellipticPlace_def, smul_sub, two_zsmul]
    abel
  have hsum0 : W.toAffine.divisorSum D₂ = 0 :=
    (divisorSum_eq_zero_iff_mem_principal W D₂).mpr ⟨zg, rfl⟩
  rw [hD₂_eq, map_sub, map_add, map_zsmul, W.toAffine.divisorSum_ofPoint_sub_ofPoint,
    W.toAffine.divisorSum_ofPoint_sub_ofPoint, W.toAffine.divisorSum_ofPoint_sub_ofPoint,
    sub_zero, sub_zero, sub_zero] at hsum0
  have hB : B = rrInvolution W P R := by
    rw [rrInvolution_apply]
    exact eq_sub_iff_add_eq.mpr ((add_comm B R).trans (sub_eq_zero.mp hsum0))
  rw [hB] at hzeros_pts
  calc
    (ellipticPlace W Q).evalAtRational (ellipticPlace_degree W Q)
          ⟨f_ab, rrDoublePoleFn_linear_mem_integers W hns a b hQP⟩ = lam
      ↔ (ellipticPlace W Q).evalAtRational (ellipticPlace_degree W Q) ⟨g, hg_mem Q hQP⟩ = 0 := by
        rw [heval_g Q hQP, sub_eq_zero]
    _ ↔ (ellipticPlace W Q).valuation g < 1 :=
        (ellipticPlace W Q).evalAtRational_eq_zero_iff_valuation_lt_one (ellipticPlace_degree W Q) _
    _ ↔ 0 < (ellipticPlace W Q).ord g := (ellipticPlace W Q).valuation_lt_one_iff_ord_pos hg0
    _ ↔ 0 < (TauCeti.Divisor.zeros W.toAffine.isFunctionField zg).coeff (ellipticPlace W Q) := by
        change 0 < (ellipticPlace W Q).ord (zg : W.toAffine.FunctionField) ↔ _
        rw [TauCeti.Divisor.coeff_zeros, lt_sup_iff]
        simp
    _ ↔ ellipticPlace W Q = ellipticPlace W R ∨
          ellipticPlace W Q = ellipticPlace W (rrInvolution W P R) := by
        rw [hzeros_pts, WeilDivisor.coeff_add]
        constructor
        · intro hpos
          by_contra hnot
          rw [not_or] at hnot
          rw [WeilDivisor.coeff_ofPoint_of_ne hnot.1, WeilDivisor.coeff_ofPoint_of_ne hnot.2]
            at hpos
          omega
        · rintro (hQR | hQB)
          · rw [hQR, WeilDivisor.coeff_ofPoint_self]
            have : 0 ≤ (WeilDivisor.ofPoint (ellipticPlace W (rrInvolution W P R))).coeff
                (ellipticPlace W R) :=
              WeilDivisor.ofPoint_nonneg _ _
            omega
          · rw [hQB, WeilDivisor.coeff_ofPoint_self]
            have : 0 ≤ (WeilDivisor.ofPoint (ellipticPlace W R)).coeff
                (ellipticPlace W (rrInvolution W P R)) :=
              WeilDivisor.ofPoint_nonneg _ _
            omega
    _ ↔ Q = R ∨ Q = rrInvolution W P R := by
        rw [(ellipticPlace_injective W).eq_iff, (ellipticPlace_injective W).eq_iff]

/-- Coordinate fibre characterization using `rrDoublePolePointEval` for ALL `Q, R ≠ P`. -/
theorem rrDoublePolePointEval_linear_eq_iff {α β : F} (hns : W.toAffine.Nonsingular α β)
    {a : F} (ha : a ≠ 0) (b : F) {Q R : W.toAffine.Point}
    (hQP : Q ≠ Point.some α β hns) (hRP : R ≠ Point.some α β hns) :
    a * rrDoublePolePointEval W α β Q + b = a * rrDoublePolePointEval W α β R + b ↔
      Q = R ∨ Q = rrInvolution W (.some α β hns) R := by
  rw [← evalAtRational_rrDoublePoleFn_eq_rrDoublePolePointEval W hns hQP,
    ← evalAtRational_rrDoublePoleFn_eq_rrDoublePolePointEval W hns hRP,
    ← evalAtRational_rrDoublePoleFn_linear_apply W hns a b hQP,
    ← evalAtRational_rrDoublePoleFn_linear_apply W hns a b hRP]
  exact evalAtRational_rrDoublePoleFn_linear_eq_iff W hns ha b hQP hRP

/-- Guarded coordinate fibre characterization using `rrDoublePoleEval` away from `x = α` and `0`. -/
theorem rrDoublePoleEval_linear_eq_iff {α β : F} (hns : W.toAffine.Nonsingular α β)
    {a : F} (ha : a ≠ 0) (b : F) {Q R : W.toAffine.Point}
    (hQP : Q ≠ Point.some α β hns) (hRP : R ≠ Point.some α β hns)
    (hQx : ∀ x y hQ, Q = .some x y hQ → x ≠ α)
    (hRx : ∀ x y hR, R = .some x y hR → x ≠ α) :
    (match Q with | 0 => b | .some x y _ => a * rrDoublePoleEval W α β x y + b) =
        (match R with | 0 => b | .some x y _ => a * rrDoublePoleEval W α β x y + b) ↔
      Q = R ∨ Q = rrInvolution W (.some α β hns) R := by
  rw [← rrDoublePolePointEval_linear_eq_iff W hns ha b hQP hRP]
  rcases Q with _ | ⟨x, y, hQ⟩ <;> rcases R with _ | ⟨x', y', hR⟩
  · simp [show (Point.zero : W.toAffine.Point) = 0 from rfl]
  · simp [show (Point.zero : W.toAffine.Point) = 0 from rfl,
      rrDoublePolePointEval_some_of_x_ne W α β hR (hRx x' y' hR rfl)]
  · simp [show (Point.zero : W.toAffine.Point) = 0 from rfl,
      rrDoublePolePointEval_some_of_x_ne W α β hQ (hQx x y hQ rfl)]
  · simp [rrDoublePolePointEval_some_of_x_ne W α β hQ (hQx x y hQ rfl),
      rrDoublePolePointEval_some_of_x_ne W α β hR (hRx x' y' hR rfl)]

/-- Unguarded coordinate fibre characterization when `P ∈ E[2]`. -/
theorem rrDoublePoleEval_linear_eq_iff_of_twoTorsion {α β : F}
    (hns : W.toAffine.Nonsingular α β) (h2 : W.toAffine.negY α β = β) {a : F} (ha : a ≠ 0)
    (b : F) {Q R : W.toAffine.Point} (hQP : Q ≠ Point.some α β hns)
    (hRP : R ≠ Point.some α β hns) :
    (match Q with | 0 => b | .some x y _ => a * rrDoublePoleEval W α β x y + b) =
        (match R with | 0 => b | .some x y _ => a * rrDoublePoleEval W α β x y + b) ↔
      Q = R ∨ Q = rrInvolution W (.some α β hns) R := by
  rw [← rrDoublePolePointEval_linear_eq_iff W hns ha b hQP hRP]
  rcases Q with _ | ⟨x, y, hQ⟩ <;> rcases R with _ | ⟨x', y', hR⟩
  · simp [show (Point.zero : W.toAffine.Point) = 0 from rfl]
  · simp [show (Point.zero : W.toAffine.Point) = 0 from rfl,
      rrDoublePolePointEval_some_of_twoTorsion W h2 hR]
  · simp [show (Point.zero : W.toAffine.Point) = 0 from rfl,
      rrDoublePolePointEval_some_of_twoTorsion W h2 hQ]
  · simp [rrDoublePolePointEval_some_of_twoTorsion W h2 hQ,
      rrDoublePolePointEval_some_of_twoTorsion W h2 hR]

/-- Explicit fibre set `{Q ≠ P | f̃(Q) = f̃(R)} = {R, τ_P(R)}` (`lem:involution`). -/
theorem fibre_rrDoublePolePointEval_eq {α β : F} (hns : W.toAffine.Nonsingular α β)
    {a : F} (ha : a ≠ 0) (b : F) {R : W.toAffine.Point} (hRP : R ≠ Point.some α β hns) :
    {Q : W.toAffine.Point | Q ≠ Point.some α β hns ∧
        a * rrDoublePolePointEval W α β Q + b = a * rrDoublePolePointEval W α β R + b} =
      {R, rrInvolution W (.some α β hns) R} := by
  ext Q
  simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hQP, h⟩
    exact (rrDoublePolePointEval_linear_eq_iff W hns ha b hQP hRP).mp h
  · rintro (rfl | rfl)
    · exact ⟨hRP, rfl⟩
    · have hτ := rrInvolution_ne_self_of_ne W hRP
      exact ⟨hτ, (rrDoublePolePointEval_linear_eq_iff W hns ha b hτ hRP).mpr (Or.inr rfl)⟩

end InvolutionFibre

section InvolutionEq

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)

/-- Involution coincidence at one point implies coincidence everywhere (`lem:involution`). -/
theorem exists_rrInvolution_eq_iff_forall (P P' : W.toAffine.Point) :
    (∃ R : W.toAffine.Point, rrInvolution W P R = rrInvolution W P' R) ↔
      (∀ R : W.toAffine.Point, rrInvolution W P R = rrInvolution W P' R) := by
  constructor
  · rintro ⟨R, hR⟩ S
    simp only [rrInvolution_apply] at hR ⊢
    have h2 : (2 : ℤ) • P = (2 : ℤ) • P' := sub_left_inj.mp hR
    rw [h2]
  · intro h
    exact ⟨0, h 0⟩

/-- Involution coincidence everywhere iff `[2]P = [2]P'` (`lem:involution`). -/
theorem forall_rrInvolution_eq_iff_two_zsmul (P P' : W.toAffine.Point) :
    (∀ R : W.toAffine.Point, rrInvolution W P R = rrInvolution W P' R) ↔
      (2 : ℤ) • P = (2 : ℤ) • P' := by
  constructor
  · intro h
    simpa [rrInvolution_apply] using h 0
  · intro h R
    simp only [rrInvolution_apply, h]

/-- `[2]P = [2]P'` iff `P - P' ∈ E[2]` (`lem:involution`). -/
theorem two_zsmul_eq_iff_sub_mem_torsionBy (P P' : W.toAffine.Point) :
    (2 : ℤ) • P = (2 : ℤ) • P' ↔ P - P' ∈ AddSubgroup.torsionBy W.toAffine.Point 2 := by
  rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, smul_sub,
    sub_eq_zero]

/-- Combined TFAE equivalence for `τ_P` vs `τ_{P'}` (`lem:involution`). -/
theorem rrInvolution_eq_tfae (P P' : W.toAffine.Point) :
    List.TFAE
      [∃ R : W.toAffine.Point, rrInvolution W P R = rrInvolution W P' R,
       ∀ R : W.toAffine.Point, rrInvolution W P R = rrInvolution W P' R,
       (2 : ℤ) • P = (2 : ℤ) • P',
       P - P' ∈ AddSubgroup.torsionBy W.toAffine.Point 2] := by
  tfae_have 1 ↔ 2 := exists_rrInvolution_eq_iff_forall W P P'
  tfae_have 2 ↔ 3 := forall_rrInvolution_eq_iff_two_zsmul W P P'
  tfae_have 3 ↔ 4 := two_zsmul_eq_iff_sub_mem_torsionBy W P P'
  tfae_finish

end InvolutionEq

/-! ### 3. Arbitrary-divisor Riemann–Roch basis (`th:R-R_Arbitrary`) -/

section ArbitraryBasis

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

/-- At `x = α₁`, `chordLinearPoly W α₁ β₁ α₂ β₂` evaluates to `-negY α₁ β₁`. -/
theorem chordLinearPoly_eval_fst (α₁ β₁ α₂ β₂ : F) :
    (chordLinearPoly W α₁ β₁ α₂ β₂).eval α₁ = -W.toAffine.negY α₁ β₁ := by
  rw [chordLinearPoly_eval, WeierstrassCurve.Affine.negY]
  ring

/-- At `x = α₂` (when `α₁ ≠ α₂`), `chordLinearPoly W α₁ β₁ α₂ β₂` evaluates to `-negY α₂ β₂`. -/
theorem chordLinearPoly_eval_snd {α₁ α₂ : F} (hα : α₁ ≠ α₂) (β₁ β₂ : F) :
    (chordLinearPoly W α₁ β₁ α₂ β₂).eval α₂ = -W.toAffine.negY α₂ β₂ := by
  rw [chordLinearPoly_eval, WeierstrassCurve.Affine.negY]
  have hne : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [hne]
  ring

/-- `chordLinearPoly W α₁ β₁ α₂ β₂` has degree at most `1`. -/
theorem chordLinearPoly_natDegree_le_one (α₁ β₁ α₂ β₂ : F) :
    chordLinearPoly W α₁ β₁ α₂ β₂ = 0 ∨ (chordLinearPoly W α₁ β₁ α₂ β₂).natDegree ≤ 1 := by
  rw [chordLinearPoly_def]
  exact Or.inr ((natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp))
    (by simp only [natDegree_C, zero_le])))

/-- Every `doublePointBasisFn W α₁ β₁ α₂ β₂` is nonzero. -/
theorem doublePointBasisFn_ne_zero [DecidableEq F] (α₁ β₁ α₂ β₂ : F) :
    doublePointBasisFn W α₁ β₁ α₂ β₂ ≠ 0 := by
  by_cases hα : α₁ = α₂
  · rw [doublePointBasisFn_of_eq W hα]
    exact div_ne_zero one_ne_zero (genericX_sub_ne_zero W α₁)
  · rw [doublePointBasisFn_of_ne W hα]
    exact div_ne_zero (genericY_add_algebraMap_ne_zero W _)
      (mul_ne_zero (genericX_sub_ne_zero W α₁) (genericX_sub_ne_zero W α₂))

/-- Index type for the arbitrary-divisor basis `{1} ∪ {f_{i,s}} ∪ {g_{0,j}}` (`th:R-R_Arbitrary`).
-/
abbrev ArbitraryBasisIndex {z : ℕ} (k : Fin z → ℕ) (hz : 0 < z) : Type :=
  Unit ⊕ (Σ i : Fin z, ↥(Finset.Icc 2 (k i))) ⊕ {j : Fin z // j ≠ ⟨0, hz⟩}

/-- Cardinality of `ArbitraryBasisIndex k hz` is `∑ i, k i` when `∀ i, 1 ≤ k i`. -/
theorem card_arbitraryBasisIndex {z : ℕ} (k : Fin z → ℕ) (hk : ∀ i, 1 ≤ k i) (hz : 0 < z) :
    Fintype.card (ArbitraryBasisIndex k hz) = ∑ i : Fin z, k i := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  have h1 : ∀ i : Fin z, Fintype.card ↥(Finset.Icc 2 (k i)) = k i - 1 := fun i ↦ by
    rw [Fintype.card_coe, Nat.card_Icc]
    omega
  have h2 : Fintype.card {j : Fin z // j ≠ ⟨0, hz⟩} = z - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp only [h1, h2]
  have hsum : (∑ i : Fin z, (k i - 1)) + z = ∑ i : Fin z, k i := by
    calc (∑ i : Fin z, (k i - 1)) + z
      _ = (∑ i : Fin z, (k i - 1)) + ∑ _i : Fin z, 1 := by simp
      _ = ∑ i : Fin z, (k i - 1 + 1) := Finset.sum_add_distrib.symm
      _ = ∑ i : Fin z, k i := Finset.sum_congr rfl fun i _ ↦ by have := hk i; omega
  omega

/-- Basis family `{1} ∪ {f_{i,s} | 2 ≤ s ≤ k_i} ∪ {g_{0,j} | j ≠ 0}` for `L(∑ i, k_i P_i)`
(`th:R-R_Arbitrary`). -/
def arbitraryBasisFn [DecidableEq F] {z : ℕ} (α β : Fin z → F) (k : Fin z → ℕ) (hz : 0 < z) :
    ArbitraryBasisIndex k hz → W.toAffine.FunctionField
  | Sum.inl () => 1
  | Sum.inr (Sum.inl ⟨i, s⟩) => singlePointBasisFn W (α i) (β i) s.1
  | Sum.inr (Sum.inr j) => doublePointBasisFn W (α ⟨0, hz⟩) (β ⟨0, hz⟩) (α j.1) (β j.1)

/-- Set-union form of `Set.range (arbitraryBasisFn W α β k hz)` matching `th:R-R_Arbitrary`. -/
theorem range_arbitraryBasisFn_eq [DecidableEq F] {z : ℕ} (α β : Fin z → F) (k : Fin z → ℕ)
    (hz : 0 < z) :
    Set.range (arbitraryBasisFn W α β k hz) =
      insert (1 : W.toAffine.FunctionField)
        ({singlePointBasisFn W (α i) (β i) s | (i : Fin z) (s : ℕ) (_ : 2 ≤ s ∧ s ≤ k i)} ∪
         {doublePointBasisFn W (α ⟨0, hz⟩) (β ⟨0, hz⟩) (α j) (β j) |
           (j : Fin z) (_ : j ≠ ⟨0, hz⟩)}) := by
  ext f
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with ⟨⟩ | ⟨⟨i, s⟩ | j⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, s.1, Finset.mem_Icc.mp s.2, rfl⟩)
    · exact Or.inr (Or.inr ⟨j.1, j.2, rfl⟩)
  · rintro (rfl | ⟨i, s, hs, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨Sum.inl (), rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨i, ⟨s, Finset.mem_Icc.mpr hs⟩⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨j, hj⟩), rfl⟩

variable [W.IsElliptic]

private lemma ellipticPlace_ord_genericY_add_linear_of_eval_eq [DecidableEq F] {α β : F}
    (hns : W.toAffine.Nonsingular α β) {B : F[X]} (hdeg : B = 0 ∨ B.natDegree ≤ 1)
    (hB : B.eval α = -W.toAffine.negY α β) :
    ((ellipticPlace W (.some α β hns)).ord
        (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField B) =
      if W.toAffine.negY α β = β then 1 else 0) ∧
    (W.toAffine.negY α β ≠ β →
      1 ≤ (ellipticPlace W (-Point.some α β hns)).ord
        (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField B)) := by
  classical
  constructor
  · by_cases h2 : W.toAffine.negY α β = β
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have hB_deg : B.natDegree ≤ 1 := by
        rcases hdeg with rfl | hdeg
        · simp
        · exact hdeg
      have hB_lin := eq_X_add_C_of_natDegree_le_one hB_deg
      have hB_c0 : B.coeff 0 = -β - B.coeff 1 * α := by
        have hev : B.eval α = B.coeff 1 * α + B.coeff 0 := by
          conv_lhs => rw [hB_lin]
          simp
        rw [hB, h2] at hev
        linear_combination -hev
      have hB_eq : B = C (-β) + C (B.coeff 1) * (X - C α) := by
        conv_lhs => rw [hB_lin, hB_c0]
        simp only [map_sub, map_mul]
        ring
      have hfn : W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField B =
          (W.toAffine.genericY - algebraMap F W.toAffine.FunctionField β) +
            algebraMap F W.toAffine.FunctionField (B.coeff 1) *
              (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) := by
        conv_lhs => rw [hB_eq]
        simp only [map_add, map_mul, map_sub, map_neg, ← W.toAffine.genericX_eq_algebraMap,
          ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
        ring
      rw [hfn]
      rcases eq_or_ne (B.coeff 1) 0 with hc1 | hc1
      · rw [hc1, map_zero, zero_mul, add_zero]
        exact ellipticPlace_ord_genericY_sub_of_twoTorsion W hns h2
      · have hord1 : (ellipticPlace W (.some α β hns)).ord
            (W.toAffine.genericY - algebraMap F W.toAffine.FunctionField β) = 1 :=
          ellipticPlace_ord_genericY_sub_of_twoTorsion W hns h2
        have hord2 : (ellipticPlace W (.some α β hns)).ord
            (algebraMap F W.toAffine.FunctionField (B.coeff 1) *
              (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α)) = 2 := by
          rw [(ellipticPlace W (.some α β hns)).ord_mul ((_root_.map_ne_zero _).mpr hc1)
              (genericX_sub_ne_zero W α), TauCeti.Place.ord_algebraMap, zero_add,
            ellipticPlace_ord_genericX_sub W hns, ite_eq_left_of_eq_true _ _ (eq_true h2)]
        have hne : (ellipticPlace W (.some α β hns)).ord
              (W.toAffine.genericY - algebraMap F W.toAffine.FunctionField β) ≠
            (ellipticPlace W (.some α β hns)).ord
              (algebraMap F W.toAffine.FunctionField (B.coeff 1) *
                (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α)) := by
          rw [hord1, hord2]
          norm_num
        rw [(ellipticPlace W (.some α β hns)).ord_add_eq_min_of_ord_ne (genericY_sub_ne_zero W β)
            (mul_ne_zero ((_root_.map_ne_zero _).mpr hc1) (genericX_sub_ne_zero W α)) hne,
          hord1, hord2]
        norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have hcoe : W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField B =
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (CoordinateRing.mk W.toAffine (Y + C B)) := by
        rw [map_add, map_add, ← W.toAffine.genericY_def, algebraMap_polynomial_eq_mk_C]
      rw [hcoe]
      refine ord_pointPlace_of_evalEval_ne_zero W hns ?_
      rw [evalEval_add, evalEval_X, evalEval_C, hB, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr (Ne.symm h2)
  · intro _
    have hnP_ns : W.toAffine.Nonsingular α (W.toAffine.negY α β) :=
      (nonsingular_neg α β).mpr hns
    have hnP_eq : -Point.some α β hns = .some α (W.toAffine.negY α β) hnP_ns := rfl
    have hcoe : W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField B =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (Y + C B)) := by
      rw [map_add, map_add, ← W.toAffine.genericY_def, algebraMap_polynomial_eq_mk_C]
    have hmk0 : CoordinateRing.mk W.toAffine (Y + C B) ≠ 0 := by
      intro h0
      apply genericY_add_algebraMap_ne_zero W B
      rw [hcoe, h0, map_zero]
    rw [hnP_eq, hcoe]
    refine one_le_ord_pointPlace_of_evalEval_eq_zero W hnP_ns hmk0 ?_
    rw [evalEval_add, evalEval_X, evalEval_C, hB, add_neg_cancel]

private lemma ellipticPlace_ord_genericX_sub_of_ne {α₁ β₁ α₂ : F}
    (hns₁ : W.toAffine.Nonsingular α₁ β₁) (hα : α₁ ≠ α₂) :
    (ellipticPlace W (.some α₁ β₁ hns₁)).ord
        (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α₂) = 0 := by
  have hcoe : W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α₂ =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine (C (X - C α₂))) := by
    rw [← algebraMap_polynomial_eq_mk_C, map_sub, ← W.toAffine.genericX_eq_algebraMap,
      ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
  rw [hcoe]
  refine ord_pointPlace_of_evalEval_ne_zero W hns₁ ?_
  rw [evalEval_C, eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr hα

/-- Order of `doublePointBasisFn W α₁ β₁ α₂ β₂` at `P₁` is `-1` when `P₁ ≠ P₂`. -/
theorem ellipticPlace_ord_doublePointBasisFn_fst [DecidableEq F] {α₁ β₁ α₂ β₂ : F}
    (hns₁ : W.toAffine.Nonsingular α₁ β₁) (hns₂ : W.toAffine.Nonsingular α₂ β₂)
    (hne : Point.some α₁ β₁ hns₁ ≠ Point.some α₂ β₂ hns₂) :
    (ellipticPlace W (.some α₁ β₁ hns₁)).ord (doublePointBasisFn W α₁ β₁ α₂ β₂) = -1 := by
  classical
  by_cases hα : α₁ = α₂
  · have hor := Point.eq_or_eq_neg_of_xCoord_eq (Point.some_ne_zero hns₂)
      (Point.some_ne_zero hns₁) (by simp [Point.xCoord_some, hα])
    have hP₂ : Point.some α₂ β₂ hns₂ = -Point.some α₁ β₁ hns₁ := hor.resolve_left hne.symm
    have hnot2 : W.toAffine.negY α₁ β₁ ≠ β₁ := by
      intro h2
      apply hne
      rw [hP₂]
      simp only [Point.neg_some, Point.some.injEq, true_and]
      exact h2.symm
    rw [doublePointBasisFn_of_eq W hα,
      (ellipticPlace W (.some α₁ β₁ hns₁)).ord_div one_ne_zero (genericX_sub_ne_zero W α₁),
      TauCeti.Place.ord_one, ellipticPlace_ord_genericX_sub W hns₁,
      ite_eq_right_of_eq_false _ _ (eq_false hnot2)]
    norm_num
  · rw [doublePointBasisFn_of_ne W hα,
      (ellipticPlace W (.some α₁ β₁ hns₁)).ord_div (genericY_add_algebraMap_ne_zero W _)
        (mul_ne_zero (genericX_sub_ne_zero W α₁) (genericX_sub_ne_zero W α₂)),
      (ellipticPlace W (.some α₁ β₁ hns₁)).ord_mul (genericX_sub_ne_zero W α₁)
        (genericX_sub_ne_zero W α₂),
      (ellipticPlace_ord_genericY_add_linear_of_eval_eq W hns₁
        (chordLinearPoly_natDegree_le_one W α₁ β₁ α₂ β₂)
        (chordLinearPoly_eval_fst W α₁ β₁ α₂ β₂)).1,
      ellipticPlace_ord_genericX_sub W hns₁, ellipticPlace_ord_genericX_sub_of_ne W hns₁ hα]
    split_ifs <;> norm_num

/-- Order of `doublePointBasisFn W α₁ β₁ α₂ β₂` at `P₂` is `-1` when `P₁ ≠ P₂`. -/
theorem ellipticPlace_ord_doublePointBasisFn_snd [DecidableEq F] {α₁ β₁ α₂ β₂ : F}
    (hns₁ : W.toAffine.Nonsingular α₁ β₁) (hns₂ : W.toAffine.Nonsingular α₂ β₂)
    (hne : Point.some α₁ β₁ hns₁ ≠ Point.some α₂ β₂ hns₂) :
    (ellipticPlace W (.some α₂ β₂ hns₂)).ord (doublePointBasisFn W α₁ β₁ α₂ β₂) = -1 := by
  classical
  by_cases hα : α₁ = α₂
  · have hor := Point.eq_or_eq_neg_of_xCoord_eq (Point.some_ne_zero hns₂)
      (Point.some_ne_zero hns₁) (by simp [Point.xCoord_some, hα])
    have hP₂ : Point.some α₂ β₂ hns₂ = -Point.some α₁ β₁ hns₁ := hor.resolve_left hne.symm
    have hnot2 : W.toAffine.negY α₁ β₁ ≠ β₁ := by
      intro h2
      apply hne
      rw [hP₂]
      simp only [Point.neg_some, Point.some.injEq, true_and]
      exact h2.symm
    rw [doublePointBasisFn_of_eq W hα,
      (ellipticPlace W (.some α₂ β₂ hns₂)).ord_div one_ne_zero (genericX_sub_ne_zero W α₁),
      TauCeti.Place.ord_one, hP₂, ellipticPlace_neg_ord_genericX_sub W hns₁ hnot2]
    norm_num
  · rw [doublePointBasisFn_of_ne W hα,
      (ellipticPlace W (.some α₂ β₂ hns₂)).ord_div (genericY_add_algebraMap_ne_zero W _)
        (mul_ne_zero (genericX_sub_ne_zero W α₁) (genericX_sub_ne_zero W α₂)),
      (ellipticPlace W (.some α₂ β₂ hns₂)).ord_mul (genericX_sub_ne_zero W α₁)
        (genericX_sub_ne_zero W α₂),
      (ellipticPlace_ord_genericY_add_linear_of_eval_eq W hns₂
        (chordLinearPoly_natDegree_le_one W α₁ β₁ α₂ β₂)
        (chordLinearPoly_eval_snd W hα β₁ β₂)).1,
      ellipticPlace_ord_genericX_sub_of_ne W hns₂ (Ne.symm hα),
      ellipticPlace_ord_genericX_sub W hns₂]
    split_ifs <;> norm_num

/-- Away from `P₁` and `P₂`, `doublePointBasisFn W α₁ β₁ α₂ β₂` has nonnegative order. -/
theorem ord_doublePointBasisFn_nonneg_of_ne [DecidableEq F] {α₁ β₁ α₂ β₂ : F}
    (hns₁ : W.toAffine.Nonsingular α₁ β₁) (hns₂ : W.toAffine.Nonsingular α₂ β₂)
    (hne : Point.some α₁ β₁ hns₁ ≠ Point.some α₂ β₂ hns₂)
    {Q : TauCeti.Place F W.toAffine.FunctionField}
    (hQ₁ : Q ≠ ellipticPlace W (.some α₁ β₁ hns₁))
    (hQ₂ : Q ≠ ellipticPlace W (.some α₂ β₂ hns₂)) :
    0 ≤ Q.ord (doublePointBasisFn W α₁ β₁ α₂ β₂) := by
  have hQ_t {α β : F} (hns : W.toAffine.Nonsingular α β)
      (hQP : Q ≠ ellipticPlace W (.some α β hns))
      (hQnP : Q ≠ ellipticPlace W (-Point.some α β hns)) (hQ0 : Q ≠ ellipticPlace W 0) :
      Q.ord (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) = 0 := by
    have h := congrArg (fun D ↦ WeilDivisor.coeff D Q) (principal_genericX_sub W hns)
    rw [TauCeti.Divisor.coeff_principal, Units.val_mk0] at h
    rw [h, WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne hQP, WeilDivisor.coeff_ofPoint_of_ne hQnP,
      WeilDivisor.coeff_ofPoint_of_ne hQ0]
    ring
  by_cases hα : α₁ = α₂
  · have hor := Point.eq_or_eq_neg_of_xCoord_eq (Point.some_ne_zero hns₂)
      (Point.some_ne_zero hns₁) (by simp [Point.xCoord_some, hα])
    have hP₂ : Point.some α₂ β₂ hns₂ = -Point.some α₁ β₁ hns₁ := hor.resolve_left hne.symm
    rw [doublePointBasisFn_of_eq W hα,
      Q.ord_div one_ne_zero (genericX_sub_ne_zero W α₁), TauCeti.Place.ord_one, zero_sub]
    rcases eq_or_ne Q (ellipticPlace W 0) with rfl | hQ0
    · rw [infinity_ord_genericX_sub]
      norm_num
    · rw [hQ_t hns₁ hQ₁ (hP₂ ▸ hQ₂) hQ0]
      norm_num
  · rw [doublePointBasisFn_of_ne W hα,
      Q.ord_div (genericY_add_algebraMap_ne_zero W _)
        (mul_ne_zero (genericX_sub_ne_zero W α₁) (genericX_sub_ne_zero W α₂)),
      Q.ord_mul (genericX_sub_ne_zero W α₁) (genericX_sub_ne_zero W α₂)]
    rcases eq_or_ne Q (ellipticPlace W 0) with rfl | hQ0
    · rw [infinity_ord_genericY_add_polynomial_of_natDegree_le_one W
          (chordLinearPoly_natDegree_le_one W α₁ β₁ α₂ β₂),
        infinity_ord_genericX_sub, infinity_ord_genericX_sub]
      norm_num
    · have hnum_nonneg : 0 ≤ Q.ord (W.toAffine.genericY +
          algebraMap F[X] W.toAffine.FunctionField (chordLinearPoly W α₁ β₁ α₂ β₂)) := by
        have hcoe : W.toAffine.genericY +
              algebraMap F[X] W.toAffine.FunctionField (chordLinearPoly W α₁ β₁ α₂ β₂) =
            algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
              (CoordinateRing.mk W.toAffine (Y + C (chordLinearPoly W α₁ β₁ α₂ β₂))) := by
          rw [map_add, map_add, ← W.toAffine.genericY_def, algebraMap_polynomial_eq_mk_C]
        rw [hcoe]
        exact ord_algebraMap_coordinateRing_nonneg W hQ0 _
      by_cases hQn₁ : Q = ellipticPlace W (-Point.some α₁ β₁ hns₁)
      · have hnot2₁ : W.toAffine.negY α₁ β₁ ≠ β₁ := by
          intro h2
          apply hQ₁
          rw [hQn₁]
          congr 1
          simp only [Point.neg_some, Point.some.injEq, true_and]
          exact h2
        have hQn₂ : Q ≠ ellipticPlace W (-Point.some α₂ β₂ hns₂) := by
          intro h
          apply hne
          have heq := ellipticPlace_injective W (hQn₁.symm.trans h)
          exact neg_inj.mp heq
        have hnum1 : 1 ≤ Q.ord (W.toAffine.genericY +
            algebraMap F[X] W.toAffine.FunctionField (chordLinearPoly W α₁ β₁ α₂ β₂)) := by
          rw [hQn₁]
          exact (ellipticPlace_ord_genericY_add_linear_of_eval_eq W hns₁
            (chordLinearPoly_natDegree_le_one W α₁ β₁ α₂ β₂)
            (chordLinearPoly_eval_fst W α₁ β₁ α₂ β₂)).2 hnot2₁
        have ht1 : Q.ord (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α₁) = 1 := by
          rw [hQn₁]
          exact ellipticPlace_neg_ord_genericX_sub W hns₁ hnot2₁
        have ht2 : Q.ord (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α₂) = 0 :=
          hQ_t hns₂ hQ₂ hQn₂ hQ0
        omega
      · by_cases hQn₂ : Q = ellipticPlace W (-Point.some α₂ β₂ hns₂)
        · have hnot2₂ : W.toAffine.negY α₂ β₂ ≠ β₂ := by
            intro h2
            apply hQ₂
            rw [hQn₂]
            congr 1
            simp only [Point.neg_some, Point.some.injEq, true_and]
            exact h2
          have hnum2 : 1 ≤ Q.ord (W.toAffine.genericY +
              algebraMap F[X] W.toAffine.FunctionField (chordLinearPoly W α₁ β₁ α₂ β₂)) := by
            rw [hQn₂]
            exact (ellipticPlace_ord_genericY_add_linear_of_eval_eq W hns₂
              (chordLinearPoly_natDegree_le_one W α₁ β₁ α₂ β₂)
              (chordLinearPoly_eval_snd W hα β₁ β₂)).2 hnot2₂
          have ht1 : Q.ord (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α₁) = 0 :=
            hQ_t hns₁ hQ₁ hQn₁ hQ0
          have ht2 :
              Q.ord (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α₂) = 1 := by
            rw [hQn₂]
            exact ellipticPlace_neg_ord_genericX_sub W hns₂ hnot2₂
          omega
        · rw [hQ_t hns₁ hQ₁ hQn₁ hQ0, hQ_t hns₂ hQ₂ hQn₂ hQ0]
          omega

/-- Everywhere, `-1 ≤ Q.ord (doublePointBasisFn W α₁ β₁ α₂ β₂)` when `P₁ ≠ P₂`. -/
theorem neg_one_le_ord_doublePointBasisFn [DecidableEq F] {α₁ β₁ α₂ β₂ : F}
    (hns₁ : W.toAffine.Nonsingular α₁ β₁) (hns₂ : W.toAffine.Nonsingular α₂ β₂)
    (hne : Point.some α₁ β₁ hns₁ ≠ Point.some α₂ β₂ hns₂)
    (Q : TauCeti.Place F W.toAffine.FunctionField) :
    -1 ≤ Q.ord (doublePointBasisFn W α₁ β₁ α₂ β₂) := by
  rcases eq_or_ne Q (ellipticPlace W (.some α₁ β₁ hns₁)) with rfl | hQ₁
  · rw [ellipticPlace_ord_doublePointBasisFn_fst W hns₁ hns₂ hne]
  · rcases eq_or_ne Q (ellipticPlace W (.some α₂ β₂ hns₂)) with rfl | hQ₂
    · rw [ellipticPlace_ord_doublePointBasisFn_snd W hns₁ hns₂ hne]
    · have := ord_doublePointBasisFn_nonneg_of_ne W hns₁ hns₂ hne hQ₁ hQ₂
      omega

/-- `doublePointBasisFn W α₁ β₁ α₂ β₂` lies in `L(P₁ + P₂)` (`th:R-R_Arbitrary`). -/
theorem doublePointBasisFn_mem_riemannRochSpace [DecidableEq F] {α₁ β₁ α₂ β₂ : F}
    (hns₁ : W.toAffine.Nonsingular α₁ β₁) (hns₂ : W.toAffine.Nonsingular α₂ β₂)
    (hne : Point.some α₁ β₁ hns₁ ≠ Point.some α₂ β₂ hns₂) :
    doublePointBasisFn W α₁ β₁ α₂ β₂ ∈
      TauCeti.riemannRochSpace
        (WeilDivisor.ofPoint (ellipticPlace W (.some α₁ β₁ hns₁)) +
          WeilDivisor.ofPoint (ellipticPlace W (.some α₂ β₂ hns₂))) := by
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord (doublePointBasisFn_ne_zero W _ _ _ _)]
  intro Q
  rw [WeilDivisor.coeff_add]
  rcases eq_or_ne Q (ellipticPlace W (.some α₁ β₁ hns₁)) with rfl | hQ₁
  · rw [ellipticPlace_ord_doublePointBasisFn_fst W hns₁ hns₂ hne, WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne ((ellipticPlace_injective W).ne hne)]
    norm_num
  · rcases eq_or_ne Q (ellipticPlace W (.some α₂ β₂ hns₂)) with rfl | hQ₂
    · rw [ellipticPlace_ord_doublePointBasisFn_snd W hns₁ hns₂ hne,
        WeilDivisor.coeff_ofPoint_of_ne hQ₁, WeilDivisor.coeff_ofPoint_self]
      norm_num
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQ₁, WeilDivisor.coeff_ofPoint_of_ne hQ₂]
      simpa using ord_doublePointBasisFn_nonneg_of_ne W hns₁ hns₂ hne hQ₁ hQ₂

/-- Every member of `arbitraryBasisFn` belongs to `L(∑ i, k_i P_i)`. -/
theorem arbitraryBasisFn_mem_riemannRochSpace [DecidableEq F] {z : ℕ} {α β : Fin z → F}
    {hns : ∀ i, W.toAffine.Nonsingular (α i) (β i)}
    (hPinj : Function.Injective fun i ↦ Point.some (α i) (β i) (hns i))
    (k : Fin z → ℕ) (hk : ∀ i, 1 ≤ k i) (hz : 0 < z) (x : ArbitraryBasisIndex k hz) :
    arbitraryBasisFn W α β k hz x ∈
      TauCeti.riemannRochSpace
        (∑ i : Fin z,
          (k i : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some (α i) (β i) (hns i)))) := by
  let G : TauCeti.Divisor F W.toAffine.FunctionField :=
    ∑ i : Fin z, (k i : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some (α i) (β i) (hns i)))
  have hG_nonneg : 0 ≤ G := Finset.sum_nonneg fun i _ ↦
    zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (Int.natCast_nonneg _)
  rcases x with ⟨⟩ | ⟨⟨i, s⟩ | j⟩
  · exact TauCeti.one_mem_riemannRochSpace_iff.mpr hG_nonneg
  · have hs : 2 ≤ s.1 ∧ s.1 ≤ k i := Finset.mem_Icc.mp s.2
    have hle : (k i : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some (α i) (β i) (hns i))) ≤ G :=
      Finset.single_le_sum (fun m _ ↦ zsmul_nonneg (WeilDivisor.ofPoint_nonneg _)
        (Int.natCast_nonneg _)) (Finset.mem_univ i)
    exact TauCeti.riemannRochSpace_mono hle
      (singlePointBasisFn_mem_riemannRochSpace W (hns i) hs.1 hs.2)
  · have hne : Point.some (α ⟨0, hz⟩) (β ⟨0, hz⟩) (hns ⟨0, hz⟩) ≠
        Point.some (α j.1) (β j.1) (hns j.1) := hPinj.ne j.2.symm
    have hpt_le : ∀ m : Fin z,
        WeilDivisor.ofPoint (ellipticPlace W (.some (α m) (β m) (hns m))) ≤
          (k m : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some (α m) (β m) (hns m))) :=
      fun m ↦ by
        conv_lhs => rw [← one_zsmul (WeilDivisor.ofPoint _)]
        exact zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _)
          (by exact_mod_cast hk m : (1 : ℤ) ≤ k m)
    have hpair :
        (k ⟨0, hz⟩ : ℤ) •
            WeilDivisor.ofPoint (ellipticPlace W (.some (α ⟨0, hz⟩) (β ⟨0, hz⟩) (hns ⟨0, hz⟩))) +
          (k j.1 : ℤ) •
            WeilDivisor.ofPoint (ellipticPlace W (.some (α j.1) (β j.1) (hns j.1))) ≤ G := by
      simpa only [Finset.sum_pair j.2.symm] using
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {⟨0, hz⟩, j.1})
          (fun m _ _ ↦ zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (Int.natCast_nonneg _))
    have hsum_le :
        WeilDivisor.ofPoint (ellipticPlace W (.some (α ⟨0, hz⟩) (β ⟨0, hz⟩) (hns ⟨0, hz⟩))) +
          WeilDivisor.ofPoint (ellipticPlace W (.some (α j.1) (β j.1) (hns j.1))) ≤ G :=
      le_trans (add_le_add (hpt_le ⟨0, hz⟩) (hpt_le j.1)) hpair
    exact TauCeti.riemannRochSpace_mono hsum_le
      (doublePointBasisFn_mem_riemannRochSpace W (hns ⟨0, hz⟩) (hns j.1) hne)

/-- The arbitrary-divisor basis family is linearly independent over `F` (`th:R-R_Arbitrary`). -/
theorem linearIndependent_arbitraryBasisFn [DecidableEq F] {z : ℕ} {α β : Fin z → F}
    {hns : ∀ i, W.toAffine.Nonsingular (α i) (β i)}
    (hPinj : Function.Injective fun i ↦ Point.some (α i) (β i) (hns i))
    (k : Fin z → ℕ) (hz : 0 < z) :
    LinearIndependent F (arbitraryBasisFn W α β k hz) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsingle : ∀ i : Fin z, ∀ s : ↥(Finset.Icc 2 (k i)),
      c (Sum.inr (Sum.inl ⟨i, s⟩)) = 0 := by
    intro i s₀
    by_contra hc0
    let T : Finset ↥(Finset.Icc 2 (k i)) :=
      Finset.univ.filter fun s ↦ c (Sum.inr (Sum.inl ⟨i, s⟩)) ≠ 0
    have hTne : T.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
    obtain ⟨sₘ, hsₘT, hsₘ_max⟩ := T.exists_max_image (fun s ↦ (s.1 : ℕ)) hTne
    have hcsₘ : c (Sum.inr (Sum.inl ⟨i, sₘ⟩)) ≠ 0 := (Finset.mem_filter.mp hsₘT).2
    have hsₘ2 : 2 ≤ sₘ.1 := (Finset.mem_Icc.mp sₘ.2).1
    let S' : Finset (ArbitraryBasisIndex k hz) := Finset.univ.filter fun x ↦ c x ≠ 0
    have hsum0 : ∑ x ∈ S', c x • arbitraryBasisFn W α β k hz x = 0 := by
      rw [← hc]
      exact Finset.sum_filter_of_ne fun x _ hx hcx ↦ hx (by simp [hcx])
    let Pi := ellipticPlace W (.some (α i) (β i) (hns i))
    let x₀ : ArbitraryBasisIndex k hz := Sum.inr (Sum.inl ⟨i, sₘ⟩)
    have hx₀S' : x₀ ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcsₘ⟩
    have hfx₀ : c x₀ • arbitraryBasisFn W α β k hz x₀ ≠ 0 :=
      smul_ne_zero hcsₘ (singlePointBasisFn_ne_zero W)
    have hord_x₀ : Pi.ord (c x₀ • arbitraryBasisFn W α β k hz x₀) = -(sₘ.1 : ℤ) := by
      dsimp only [x₀]
      rw [arbitraryBasisFn, Algebra.smul_def,
        Pi.ord_mul ((_root_.map_ne_zero _).mpr hcsₘ) (singlePointBasisFn_ne_zero W),
        TauCeti.Place.ord_algebraMap, zero_add]
      exact ellipticPlace_ord_singlePointBasisFn_self W (hns i) hsₘ2
    have hne0 := Pi.sum_ne_zero_of_forall_ord_lt
      (f := fun x ↦ c x • arbitraryBasisFn W α β k hz x) hx₀S' hfx₀ (fun x hxS' hxx₀ ↦ by
      have hcx : c x ≠ 0 := (Finset.mem_filter.mp hxS').2
      rw [hord_x₀]
      rcases x with ⟨⟩ | ⟨⟨i', s'⟩ | j⟩
      · simp only [arbitraryBasisFn, Algebra.smul_def, mul_one, TauCeti.Place.ord_algebraMap]
        omega
      · have hs'2 : 2 ≤ s'.1 := (Finset.mem_Icc.mp s'.2).1
        rw [arbitraryBasisFn, Algebra.smul_def,
          Pi.ord_mul ((_root_.map_ne_zero _).mpr hcx) (singlePointBasisFn_ne_zero W),
          TauCeti.Place.ord_algebraMap, zero_add]
        by_cases hii' : i' = i
        · subst hii'
          have hss' : s' ≠ sₘ := fun h ↦ hxx₀ (by rw [h])
          have hs'T : s' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩
          have hle := hsₘ_max s' hs'T
          have hlt : s'.1 < sₘ.1 := lt_of_le_of_ne hle (fun h ↦ hss' (Subtype.ext h))
          rw [ellipticPlace_ord_singlePointBasisFn_self W (hns i') hs'2]
          omega
        · have hPi : Pi ≠ ellipticPlace W (.some (α i') (β i') (hns i')) :=
            (ellipticPlace_injective W).ne (hPinj.ne (Ne.symm hii'))
          have hnonneg := ord_singlePointBasisFn_nonneg_of_ne W (hns i') hs'2 hPi
          omega
      · have h0j : Point.some (α ⟨0, hz⟩) (β ⟨0, hz⟩) (hns ⟨0, hz⟩) ≠
            Point.some (α j.1) (β j.1) (hns j.1) := hPinj.ne j.2.symm
        rw [arbitraryBasisFn, Algebra.smul_def,
          Pi.ord_mul ((_root_.map_ne_zero _).mpr hcx) (doublePointBasisFn_ne_zero W _ _ _ _),
          TauCeti.Place.ord_algebraMap, zero_add]
        have hge := neg_one_le_ord_doublePointBasisFn W (hns ⟨0, hz⟩) (hns j.1) h0j Pi
        omega)
    exact hne0 hsum0
  have hdouble : ∀ j : {j : Fin z // j ≠ ⟨0, hz⟩}, c (Sum.inr (Sum.inr j)) = 0 := by
    intro j₀
    by_contra hc0
    let S' : Finset (ArbitraryBasisIndex k hz) := Finset.univ.filter fun x ↦ c x ≠ 0
    have hsum0 : ∑ x ∈ S', c x • arbitraryBasisFn W α β k hz x = 0 := by
      rw [← hc]
      exact Finset.sum_filter_of_ne fun x _ hx hcx ↦ hx (by simp [hcx])
    let Pj := ellipticPlace W (.some (α j₀.1) (β j₀.1) (hns j₀.1))
    let x₀ : ArbitraryBasisIndex k hz := Sum.inr (Sum.inr j₀)
    have hx₀S' : x₀ ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩
    have hfx₀ : c x₀ • arbitraryBasisFn W α β k hz x₀ ≠ 0 :=
      smul_ne_zero hc0 (doublePointBasisFn_ne_zero W _ _ _ _)
    have h0j₀ : Point.some (α ⟨0, hz⟩) (β ⟨0, hz⟩) (hns ⟨0, hz⟩) ≠
        Point.some (α j₀.1) (β j₀.1) (hns j₀.1) := hPinj.ne j₀.2.symm
    have hord_x₀ : Pj.ord (c x₀ • arbitraryBasisFn W α β k hz x₀) = -1 := by
      dsimp only [x₀]
      rw [arbitraryBasisFn, Algebra.smul_def,
        Pj.ord_mul ((_root_.map_ne_zero _).mpr hc0) (doublePointBasisFn_ne_zero W _ _ _ _),
        TauCeti.Place.ord_algebraMap, zero_add]
      exact ellipticPlace_ord_doublePointBasisFn_snd W (hns ⟨0, hz⟩) (hns j₀.1) h0j₀
    have hne0 := Pj.sum_ne_zero_of_forall_ord_lt
      (f := fun x ↦ c x • arbitraryBasisFn W α β k hz x) hx₀S' hfx₀ (fun x hxS' hxx₀ ↦ by
      have hcx : c x ≠ 0 := (Finset.mem_filter.mp hxS').2
      rw [hord_x₀]
      rcases x with ⟨⟩ | ⟨⟨i, s⟩ | j⟩
      · simp only [arbitraryBasisFn, Algebra.smul_def, mul_one, TauCeti.Place.ord_algebraMap]
        norm_num
      · exact absurd (hsingle i s) hcx
      · have hjj₀ : j.1 ≠ j₀.1 := fun h ↦ hxx₀ (by rw [Subtype.ext h])
        have h0j : Point.some (α ⟨0, hz⟩) (β ⟨0, hz⟩) (hns ⟨0, hz⟩) ≠
            Point.some (α j.1) (β j.1) (hns j.1) := hPinj.ne j.2.symm
        have hP0 : Pj ≠ ellipticPlace W (.some (α ⟨0, hz⟩) (β ⟨0, hz⟩) (hns ⟨0, hz⟩)) :=
          (ellipticPlace_injective W).ne (hPinj.ne j₀.2)
        have hPj : Pj ≠ ellipticPlace W (.some (α j.1) (β j.1) (hns j.1)) :=
          (ellipticPlace_injective W).ne (hPinj.ne hjj₀.symm)
        rw [arbitraryBasisFn, Algebra.smul_def,
          Pj.ord_mul ((_root_.map_ne_zero _).mpr hcx) (doublePointBasisFn_ne_zero W _ _ _ _),
          TauCeti.Place.ord_algebraMap, zero_add]
        have hnonneg := ord_doublePointBasisFn_nonneg_of_ne W (hns ⟨0, hz⟩) (hns j.1) h0j hP0 hPj
        omega)
    exact hne0 hsum0
  have hunit : c (Sum.inl ()) = 0 := by
    have hsum1 : ∑ x : ArbitraryBasisIndex k hz, c x • arbitraryBasisFn W α β k hz x =
        c (Sum.inl ()) • (1 : W.toAffine.FunctionField) := by
      refine Finset.sum_eq_single (Sum.inl ()) (fun x _ hx ↦ ?_) (by simp)
      rcases x with ⟨⟩ | ⟨⟨i, s⟩ | j⟩
      · exact absurd rfl hx
      · simp [hsingle i s]
      · simp [hdouble j]
    rw [hc] at hsum1
    have hmap0 : algebraMap F W.toAffine.FunctionField (c (Sum.inl ())) = 0 := by
      simpa [Algebra.smul_def] using hsum1.symm
    exact (map_eq_zero (algebraMap F W.toAffine.FunctionField)).mp hmap0
  intro x
  rcases x with ⟨⟩ | ⟨⟨i, s⟩ | j⟩
  · exact hunit
  · exact hsingle i s
  · exact hdouble j

/-- Spanning property for the arbitrary-divisor basis (`th:R-R_Arbitrary`). -/
theorem span_arbitraryBasisFn [DecidableEq F] {z : ℕ} {α β : Fin z → F}
    {hns : ∀ i, W.toAffine.Nonsingular (α i) (β i)}
    (hPinj : Function.Injective fun i ↦ Point.some (α i) (β i) (hns i))
    (k : Fin z → ℕ) (hk : ∀ i, 1 ≤ k i) (hz : 0 < z) :
    Submodule.span F (Set.range (arbitraryBasisFn W α β k hz)) =
      TauCeti.riemannRochSpace
        (∑ i : Fin z,
          (k i : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some (α i) (β i) (hns i)))) := by
  set D :=
    ∑ i : Fin z, (k i : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some (α i) (β i) (hns i)))
  have hle : Submodule.span F (Set.range (arbitraryBasisFn W α β k hz)) ≤
      TauCeti.riemannRochSpace D :=
    Submodule.span_le.mpr (by
      rintro _ ⟨x, rfl⟩
      exact arbitraryBasisFn_mem_riemannRochSpace W hPinj k hk hz x)
  have : FiniteDimensional F (TauCeti.riemannRochSpace D) :=
    TauCeti.finiteDimensional_riemannRochSpace W.toAffine.isFunctionField D
  have hdeg_eq : TauCeti.Divisor.degree D = ∑ i : Fin z, (k i : ℤ) := by
    dsimp only [D]
    rw [map_sum]
    simp only [map_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree, Nat.cast_one,
      smul_eq_mul, mul_one]
  have hdeg_pos : 0 < TauCeti.Divisor.degree D := by
    rw [hdeg_eq]
    have h0 : (0 : ℤ) < (k ⟨0, hz⟩ : ℤ) := by exact_mod_cast hk ⟨0, hz⟩
    have hle0 : (k ⟨0, hz⟩ : ℤ) ≤ ∑ i : Fin z, (k i : ℤ) :=
      Finset.single_le_sum (fun i _ ↦ Int.natCast_nonneg (k i))
        (Finset.mem_univ (⟨0, hz⟩ : Fin z))
    omega
  have hdim := TauCeti.Divisor.dim_eq_degree_of_genus_eq_one W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField hdeg_pos
  rw [TauCeti.Divisor.dim_def, hdeg_eq] at hdim
  have hfin : Module.finrank F (TauCeti.riemannRochSpace D) = ∑ i : Fin z, k i := by
    exact_mod_cast hdim
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card (linearIndependent_arbitraryBasisFn W hPinj k hz),
    card_arbitraryBasisIndex k hk hz, hfin]

/-- Bundled `Module.Basis` for `L(∑ i, k_i P_i)` (`th:R-R_Arbitrary`). -/
def arbitraryBasis [DecidableEq F] {z : ℕ} {α β : Fin z → F}
    {hns : ∀ i, W.toAffine.Nonsingular (α i) (β i)}
    (hPinj : Function.Injective fun i ↦ Point.some (α i) (β i) (hns i))
    (k : Fin z → ℕ) (hk : ∀ i, 1 ≤ k i) (hz : 0 < z) :
    Module.Basis (ArbitraryBasisIndex k hz) F
      (TauCeti.riemannRochSpace
        (∑ i : Fin z,
          (k i : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some (α i) (β i) (hns i))))) :=
  Module.Basis.mk
    (v := fun x ↦ ⟨arbitraryBasisFn W α β k hz x,
      arbitraryBasisFn_mem_riemannRochSpace W hPinj k hk hz x⟩)
    (LinearIndependent.of_comp (TauCeti.riemannRochSpace _).subtype
      (linearIndependent_arbitraryBasisFn W hPinj k hz))
    (by
      intro y _
      have hy : (y : W.toAffine.FunctionField) ∈
          Submodule.span F (Set.range (arbitraryBasisFn W α β k hz)) := by
        rw [span_arbitraryBasisFn W hPinj k hk hz]
        exact y.2
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
      obtain ⟨c, hc⟩ := hy
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      exact ⟨c, Subtype.ext (by simpa [Finsupp.sum, SetLike.val_smul] using hc)⟩)

/-- Empty-sum base case (`z = 0`): `L(0) = span {1}`. -/
theorem span_singleton_one_eq_riemannRochSpace_zero :
    Submodule.span F ({1} : Set W.toAffine.FunctionField) =
      TauCeti.riemannRochSpace (0 : TauCeti.Divisor F W.toAffine.FunctionField) := by
  rw [TauCeti.riemannRochSpace_zero_of_isIntegrallyClosedIn W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField]
  ext f
  simp only [Submodule.mem_span_singleton, LinearMap.mem_range, Algebra.linearMap_apply,
    Algebra.smul_def, mul_one, eq_comm]

end ArbitraryBasis

end Papers.arxiv_2609_17732

end
