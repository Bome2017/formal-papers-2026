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

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2609_17732.AttackNoHints
public import Papers.arxiv_2609_17732.AttackWithHints
public import Papers.arxiv_2609_17732.Defs
public import Papers.arxiv_2609_17732.FiltrationAndShkuratov
public import Papers.arxiv_2609_17732.RecoveryOfG

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Expected-Survivor Logarithmic Bound and Joint Non-Vacuity Witnesses (`arXiv:2609.17732v1`)

This module formalizes:
* `expected_survivors_le_one_of_log_bound` and `noHints_expected_survivors_le_one_of_le`
  (`rem:expected_complexity`, `Attack.tex:1125`): `q² ρ^(n - 1) ≤ 1` whenever
  `n ≥ 1 + 2 log_{1/ρ} q` (and its specialization on elliptic curves over `F_q` with `q ≥ 64`).
* `attack_joint_nonvacuous` and `degree_reductions_joint_nonvacuous`:
  joint non-vacuity witnesses on the genuine elliptic curve `y² = x³ + 2 / ZMod 13` showing that
  all hypotheses of `pFiltration_recover_U2_V2`, `isErrorCorrectingPair_shortenAt_euclideanDual`,
  `systematicGeneratorMatrix_eq_mul_of_generatedBy`, `recoverD_from_three_hints`,
  `eq_of_ellipticGoppaCode_eq_of_affine_support`, `recoverEquivalentKey_no_hints_complete`,
  `high_degree_dual_reduction`, and `half_degree_puncture_and_shorten_reduction` are jointly
  inhabited on canonical elliptic Goppa codes with two-point rational affine divisor support.

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17732

open TauCeti AlgebraicGeometry
open WeierstrassCurve.Affine

/-! ### 1. Logarithmic expected-survivor bound (`rem:expected_complexity`, L1125) -/

section ExpectedSurvivors

/-- Analytic threshold from `rem:expected_complexity` (`Attack.tex:1125`):
when `0 < ρ < 1` and `n ≥ 1 + 2 log q / log(1/ρ)` (with `n ≥ 1`), `q² ρ^(n - 1) ≤ 1`. -/
theorem expected_survivors_le_one_of_log_bound {q ρ : ℝ} (hq : 0 < q) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {n : ℕ} (hn1 : 1 ≤ n)
    (hbound : 1 + 2 * Real.log q / Real.log ρ⁻¹ ≤ (n : ℝ)) :
    q ^ 2 * ρ ^ (n - 1) ≤ 1 := by
  have hinv_gt : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  have hlog_inv_pos : 0 < Real.log ρ⁻¹ := Real.log_pos hinv_gt
  have hdiv : 2 * Real.log q / Real.log ρ⁻¹ ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
    linarith
  have hmul : 2 * Real.log q ≤ ((n - 1 : ℕ) : ℝ) * Real.log ρ⁻¹ :=
    (div_le_iff₀ hlog_inv_pos).mp hdiv
  have hprod_pos : 0 < q ^ 2 * ρ ^ (n - 1) := mul_pos (pow_pos hq 2) (pow_pos hρ0 (n - 1))
  rw [← Real.log_le_log_iff hprod_pos zero_lt_one, Real.log_one,
    Real.log_mul (pow_ne_zero 2 hq.ne') (pow_ne_zero (n - 1) hρ0.ne'),
    Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  have hlog_ρ : Real.log ρ = -Real.log ρ⁻¹ := by rw [Real.log_inv, neg_neg]
  rw [hlog_ρ]
  linarith

/-- Specialization of `expected_survivors_le_one_of_log_bound` to `ρ = |V| / q` on any elliptic
curve over `F` with `q ≥ 64` (`rem:expected_complexity`, `Attack.tex:1125`). -/
theorem noHints_expected_survivors_le_one_of_le {F : Type*} [Field F] [DecidableEq F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] {α β : F} (hns : W.toAffine.Nonsingular α β)
    (hq64 : 64 ≤ Nat.card F) {n : ℕ} (hn1 : 1 ≤ n)
    (hbound :
      let q : ℝ := Nat.card F
      let ρ : ℝ := ((noHintsValueSet W α β hns).card : ℝ) / q
      1 + 2 * Real.log q / Real.log ρ⁻¹ ≤ (n : ℝ)) :
    let q : ℝ := Nat.card F
    let ρ : ℝ := ((noHintsValueSet W α β hns).card : ℝ) / q
    q ^ 2 * ρ ^ (n - 1) ≤ 1 := by
  classical
  intro q ρ
  have hq_pos_nat : 0 < Nat.card F := Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩
  have hq_pos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast hq_pos_nat
  have hhasse : ((Nat.card W.toAffine.Point : ℤ) - ((Nat.card F : ℤ) + 1)) ^ 2 ≤
      4 * (Nat.card F : ℤ) := WeierstrassCurve.hasse_bound W
  have hN_ge4 : 4 ≤ Nat.card W.toAffine.Point := by
    by_contra hlt
    have hN_le3 : (Nat.card W.toAffine.Point : ℤ) ≤ 3 := by omega
    have hq_int : (64 : ℤ) ≤ Nat.card F := by exact_mod_cast hq64
    nlinarith
  have hV_eq := (card_noHintsValueSet W hns).1
  have : Finite W.toAffine.Point :=
    Finite.of_injective
      (fun P : W.toAffine.Point ↦ match P with | 0 => none | .some x y _ => some (x, y))
      fun a b h ↦ by
        rcases a with _ | ⟨x₁, y₁, h₁⟩ <;> rcases b with _ | ⟨x₂, y₂, h₂⟩ <;> simp_all
  have hN2_pos : 1 ≤ Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) :=
    Nat.card_pos_iff.mpr ⟨⟨0, AddSubgroup.zero_mem _⟩, inferInstance⟩
  have hV_pos_nat : 0 < (noHintsValueSet W α β hns).card := by omega
  have hρ_pos : 0 < ρ := div_pos (Nat.cast_pos.mpr hV_pos_nat) hq_pos
  have hρ_lt : ρ < 1 :=
    (noHintsValueSet_ratio_lt_two_thirds_of_le W hns hq64).1.trans (by norm_num)
  exact expected_survivors_le_one_of_log_bound hq_pos hρ_pos hρ_lt hn1 hbound

end ExpectedSurvivors

/-! ### 2. Joint non-vacuity witnesses on `y² = x³ + 2 / ZMod 13` -/

section JointWitnesses

private def f13WitnessCoords : Fin 18 → ZMod 13 × ZMod 13 :=
  ![(1, 4), (1, 9), (2, 6), (2, 7), (3, 4), (3, 9), (4, 1), (4, 12), (5, 6),
    (5, 7), (6, 6), (6, 7), (9, 4), (9, 9), (10, 1), (10, 12), (12, 1), (12, 12)]

private lemma f13WitnessCoords_spec :
    (∀ i : Fin 18, (f13WitnessCoords i).2 ^ 2 = (f13WitnessCoords i).1 ^ 3 + 2 ∧
      (-(3 * (f13WitnessCoords i).1 ^ 2) ≠ 0 ∨ 2 * (f13WitnessCoords i).2 ≠ 0)) ∧
    (∀ i j : Fin 18, f13WitnessCoords i = f13WitnessCoords j → i = j) :=
  ⟨by decide, by decide⟩

private lemma f13Witness_two_ne_zero : (2 : ZMod 13) ≠ 0 := by decide

private lemma f13Witness_cube_add_two_ne_zero : ∀ t : ZMod 13, (0 : ZMod 13) ≠ t ^ 3 + 2 := by
  decide

private lemma f13Witness_cross_eq :
    ((f13WitnessCoords 2).2 + (f13WitnessCoords 0).2) * (2 * -(f13WitnessCoords 0).2) -
        3 * (f13WitnessCoords 0).1 ^ 2 * ((f13WitnessCoords 2).1 - (f13WitnessCoords 0).1) =
      12 * (2 * -(f13WitnessCoords 0).2 *
        ((f13WitnessCoords 2).1 - (f13WitnessCoords 0).1) ^ 2) ∧
    ((f13WitnessCoords 4).2 + (f13WitnessCoords 0).2) * (2 * -(f13WitnessCoords 0).2) -
        3 * (f13WitnessCoords 0).1 ^ 2 * ((f13WitnessCoords 4).1 - (f13WitnessCoords 0).1) =
      3 * (2 * -(f13WitnessCoords 0).2 *
        ((f13WitnessCoords 4).1 - (f13WitnessCoords 0).1) ^ 2) ∧
    ((f13WitnessCoords 0).2 + (f13WitnessCoords 2).2) * (2 * -(f13WitnessCoords 2).2) -
        3 * (f13WitnessCoords 2).1 ^ 2 * ((f13WitnessCoords 0).1 - (f13WitnessCoords 2).1) =
      9 * (2 * -(f13WitnessCoords 2).2 *
        ((f13WitnessCoords 0).1 - (f13WitnessCoords 2).1) ^ 2) ∧
    ((f13WitnessCoords 4).2 + (f13WitnessCoords 2).2) * (2 * -(f13WitnessCoords 2).2) -
        3 * (f13WitnessCoords 2).1 ^ 2 * ((f13WitnessCoords 4).1 - (f13WitnessCoords 2).1) =
      11 * (2 * -(f13WitnessCoords 2).2 *
        ((f13WitnessCoords 4).1 - (f13WitnessCoords 2).1) ^ 2) := by
  decide

private lemma f13Witness_aux_ne :
    (f13WitnessCoords 2).1 ≠ (f13WitnessCoords 0).1 ∧
    (f13WitnessCoords 4).1 ≠ (f13WitnessCoords 0).1 ∧
    (f13WitnessCoords 0).1 ≠ (f13WitnessCoords 2).1 ∧
    (f13WitnessCoords 4).1 ≠ (f13WitnessCoords 2).1 ∧
    (f13WitnessCoords 0).2 ≠ 0 ∧
    (f13WitnessCoords 2).2 ≠ 0 ∧
    (12 : ZMod 13) ≠ 3 ∧
    (9 : ZMod 13) ≠ 11 := by
  decide

private lemma f13Witness_Δ :
    (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).Δ = 1 := by
  rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  decide

private lemma f13Witness_isElliptic :
    (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, f13Witness_Δ]
  exact isUnit_one

private lemma f13Witness_nonsingular (i : Fin 18) :
    (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.Nonsingular
      (f13WitnessCoords i).1 (f13WitnessCoords i).2 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  refine ⟨by simpa using (f13WitnessCoords_spec.1 i).1, ?_⟩
  rcases (f13WitnessCoords_spec.1 i).2 with hdx | hdy
  · exact Or.inl (by simpa using hdx)
  · exact Or.inr (by simpa using hdy)

private lemma f13Witness_two_zsmul_eq_zero_imp_eq_zero
    (Q : (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.Point)
    (h : let _ : Fact (Nat.Prime 13) := ⟨by decide⟩; (2 : ℤ) • Q = 0) : Q = 0 := by
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  rcases Q with _ | ⟨x, y, hns⟩
  · rfl
  · have hsum : Point.some x y hns + Point.some x y hns = 0 := by simpa [two_zsmul] using h
    have hneg : Point.some x y hns = -Point.some x y hns := add_eq_zero_iff_eq_neg.mp hsum
    rw [Point.neg_some] at hneg
    injection hneg with _ hy
    have hny : (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.negY x y = -y := by
      simp [WeierstrassCurve.Affine.negY]
    rw [hny] at hy
    have hy0 : y = 0 := by
      have h2 : (2 : ZMod 13) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp h2).resolve_left f13Witness_two_ne_zero
    have heq := (WeierstrassCurve.Affine.equation_iff _ _).mp hns.1
    rw [hy0] at heq
    exact absurd (by simpa using heq) (f13Witness_cube_add_two_ne_zero x)

private lemma f13Witness_two_zsmul_ne_of_ne
    {Q₁ Q₂ : (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.Point} (hne : Q₁ ≠ Q₂) :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    (2 : ℤ) • Q₁ ≠ (2 : ℤ) • Q₂ := by
  intro _ h
  have hsub : (2 : ℤ) • (Q₁ - Q₂) = 0 := by rw [smul_sub, h, sub_self]
  exact hne (sub_eq_zero.mp (f13Witness_two_zsmul_eq_zero_imp_eq_zero _ hsub))

private lemma f13Witness_rrDoublePolePointEval_eq {α β x y r : ZMod 13}
    (_hns : (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.Nonsingular α β)
    (hns' : (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)).toAffine.Nonsingular x y)
    (hx : x ≠ α) (hβ : β ≠ 0)
    (hval : (y + β) * (2 * -β) - 3 * α ^ 2 * (x - α) = r * (2 * -β * (x - α) ^ 2)) :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    rrDoublePolePointEval (⟨0, 0, 0, 0, 2⟩ : WeierstrassCurve (ZMod 13)) α β
      (.some x y hns') = r := by
  intro _
  let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
  have : W.IsElliptic := f13Witness_isElliptic
  have hneg : W.toAffine.negY α β = -β := negY_of_shortWeierstrass W rfl rfl α β
  have hnot2 : W.toAffine.negY α β ≠ β := by
    rw [hneg]
    intro heq
    have h2 : (2 : ZMod 13) * β = 0 := by linear_combination -heq
    exact hβ ((mul_eq_zero.mp h2).resolve_left f13Witness_two_ne_zero)
  change rrDoublePolePointEval W α β (.some x y hns') = r
  rw [rrDoublePolePointEval_some_of_x_ne W α β hns' hx,
    rrDoublePoleEval_of_not_twoTorsion W x y hnot2, hneg,
    tangentSlope_of_shortWeierstrass W rfl rfl rfl]
  have h2β : (2 : ZMod 13) * -β ≠ 0 := mul_ne_zero f13Witness_two_ne_zero (neg_ne_zero.mpr hβ)
  have hx_sub : x - α ≠ 0 := sub_ne_zero.mpr hx
  have ha4 : W.a₄ = 0 := rfl
  rw [ha4, add_zero]
  field_simp [f13Witness_two_ne_zero, h2β, hx_sub]
  linear_combination -hval

/-- Joint non-vacuity witness on `y² = x³ + 2 / ZMod 13` (`n = 13`, `G = 3 Q₁ + 2 Q₂` with
rational affine support `{Q₁, Q₂}`): all hypotheses of `pFiltration_recover_U2_V2`,
`isErrorCorrectingPair_shortenAt_euclideanDual`, `systematicGeneratorMatrix_eq_mul_of_generatedBy`,
`recoverD_from_three_hints`, `eq_of_ellipticGoppaCode_eq_of_affine_support`, and
`recoverEquivalentKey_no_hints_complete` hold jointly on a single nontrivial code (`k = 5`). -/
theorem attack_joint_nonvacuous :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
    ∃ (hE : W.IsElliptic) (P : Fin 13 → W.toAffine.Point) (hPinj : Function.Injective P)
      (G : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField) (hG0 : 0 ≤ G)
      (hG : let _ := hE; ∀ i, G.coeff (ellipticPlace W (P i)) = 0),
      let _ := hE
      TauCeti.Divisor.degree G = 5 ∧
      G.support.card = 2 ∧
      (∀ Q : TauCeti.Place (ZMod 13) W.toAffine.FunctionField, 0 < G.coeff Q →
        ∃ (α β : ZMod 13) (hns : W.toAffine.Nonsingular α β),
          Q = ellipticPlace W (.some α β hns)) ∧
      Module.finrank (ZMod 13) (ellipticGoppaCode W P G hG) = 5 ∧
      (∃ (infoSet : Finset (Fin 13))
          (hInfo : TauCeti.IsInformationSet (ellipticGoppaCode W P G hG) (infoSet : Set (Fin 13))),
        let pub : McElieceEllipticPublicKey (ZMod 13) (Fin 13) :=
          ⟨W, infoSet, hInfo.generatorMatrix.submatrix id Subtype.val, 1⟩
        let key : McElieceEllipticKey (ZMod 13) (Fin 13) :=
          ⟨pub, P, hPinj, G, hG0, hG, hInfo, rfl⟩
        ∃ S : Matrix ↥(key.pub.infoSet : Set (Fin 13)) ↥(key.pub.infoSet : Set (Fin 13))
            (ZMod 13),
          IsUnit S ∧ S * hInfo.generatorMatrix = systematicGeneratorMatrix key.pub) ∧
      (let V0 := TauCeti.punctureAt (ellipticGoppaCode W P G hG) (0 : Fin 13)
       let Vm1 := TauCeti.shortenAt (ellipticGoppaCode W P G hG) (0 : Fin 13)
       let Vm2 := Submodule.schurConductor V0 (Submodule.schurSquare Vm1)
       let U2 := Submodule.schurConductor Vm2 V0
       let V2 := Submodule.schurProduct V0 U2
       Vm2 = pFiltrationV W P hPinj G hG 0 (-2) ∧
         U2 = pFiltrationU W P hPinj 0 2 ∧
         V2 = pFiltrationV W P hPinj G hG 0 2) ∧
      (let B := pFiltrationV W P hPinj G hG (0 : Fin 13) (-((1 : ℤ) + 1))
       let C' := TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual (0 : Fin 13)
       let A := (Submodule.schurProduct B C').euclideanDual
       Submodule.IsErrorCorrectingPair C' A B 1) ∧
      (∃ (i₁ i₂ i₃ : Fin 13), i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
        ∃ (α₁ β₁ α₂ β₂ : ZMod 13)
          (hns₁ : W.toAffine.Nonsingular α₁ β₁) (hns₂ : W.toAffine.Nonsingular α₂ β₂),
          P i₁ = .some α₁ β₁ hns₁ ∧ P i₂ = .some α₂ β₂ hns₂ ∧
          P i₂ + P i₃ ≠ (2 : ℤ) • P i₁ ∧
          P i₁ + P i₃ ≠ (2 : ℤ) • P i₂ ∧
          (2 : ℤ) • P i₁ ≠ (2 : ℤ) • P i₂) ∧
      (∀ (G' : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField)
        (hG' : ∀ i, G'.coeff (ellipticPlace W (P i)) = 0),
        0 ≤ G' →
        TauCeti.Divisor.degree G' + 2 < (Fintype.card (Fin 13) : ℤ) →
        2 * TauCeti.Divisor.degree G' + 1 < (Fintype.card (Fin 13) : ℤ) →
        (∀ Q, 0 < G'.coeff Q → ∃ (α β : ZMod 13) (hns : W.toAffine.Nonsingular α β),
          Q = ellipticPlace W (.some α β hns)) →
        2 ≤ G'.support.card →
        ellipticGoppaCode W P G hG = ellipticGoppaCode W P G' hG' →
        G = G') ∧
      (5 ≤ TauCeti.Divisor.degree G ∧
        2 * TauCeti.Divisor.degree G + 2 < (Fintype.card (Fin 13) : ℤ) ∧
        ∃ (α₀ β₀ : ZMod 13) (hns₀ : W.toAffine.Nonsingular α₀ β₀),
          let R₀ : W.toAffine.Point := .some α₀ β₀ hns₀
          let R : W.toAffine.Point := R₀ - P 0
          let σ := translation W (Point.equivBaseChangeSelf W (-R))
          let P' := autPointAct W σ ∘ P
          let G' := autDivisorAct W σ G
          have hG' := autDivisorAct_coeff_autPointAct W σ P G hG
          P' 0 = R₀ ∧ ellipticGoppaCode W P' G' hG' = ellipticGoppaCode W P G hG) := by
  classical
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
  have hE : W.IsElliptic := f13Witness_isElliptic
  let f13 (i : Fin 13) := f13WitnessCoords ⟨i.1, by omega⟩
  have hnsP : ∀ i : Fin 13, W.toAffine.Nonsingular (f13 i).1 (f13 i).2 :=
    fun i ↦ f13Witness_nonsingular ⟨i.1, by omega⟩
  let P : Fin 13 → W.toAffine.Point := fun i ↦ Point.some (f13 i).1 (f13 i).2 (hnsP i)
  have hPinj : Function.Injective P := fun i j hij ↦ by
    injection hij with hx hy
    have heq := f13WitnessCoords_spec.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (Prod.ext hx hy)
    have hval := congrArg (Fin.val : Fin 18 → ℕ) heq
    dsimp only at hval
    exact Fin.ext hval
  have hnsQ1 : W.toAffine.Nonsingular (f13WitnessCoords 13).1 (f13WitnessCoords 13).2 :=
    f13Witness_nonsingular 13
  have hnsQ2 : W.toAffine.Nonsingular (f13WitnessCoords 14).1 (f13WitnessCoords 14).2 :=
    f13Witness_nonsingular 14
  let Q₁ : W.toAffine.Point := .some _ _ hnsQ1
  let Q₂ : W.toAffine.Point := .some _ _ hnsQ2
  let p₁ := ellipticPlace W Q₁
  let p₂ := ellipticPlace W Q₂
  have hp12 : p₁ ≠ p₂ := by
    intro heq
    have hQ := ellipticPlace_injective W heq
    dsimp only [Q₁, Q₂] at hQ
    injection hQ with hx hy
    have heqIdx := f13WitnessCoords_spec.2 13 14 (Prod.ext hx hy)
    exact absurd (congrArg (Fin.val : Fin 18 → ℕ) heqIdx) (by decide)
  have hp1_ne : ∀ i : Fin 13, ellipticPlace W (P i) ≠ p₁ := fun i heq ↦ by
    have hQ := ellipticPlace_injective W heq
    dsimp only [P, Q₁] at hQ
    injection hQ with hx hy
    have heqIdx := f13WitnessCoords_spec.2 ⟨i.1, by omega⟩ 13 (Prod.ext hx hy)
    have hval := congrArg (Fin.val : Fin 18 → ℕ) heqIdx
    dsimp only at hval
    omega
  have hp2_ne : ∀ i : Fin 13, ellipticPlace W (P i) ≠ p₂ := fun i heq ↦ by
    have hQ := ellipticPlace_injective W heq
    dsimp only [P, Q₂] at hQ
    injection hQ with hx hy
    have heqIdx := f13WitnessCoords_spec.2 ⟨i.1, by omega⟩ 14 (Prod.ext hx hy)
    have hval := congrArg (Fin.val : Fin 18 → ℕ) heqIdx
    dsimp only at hval
    omega
  let G : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField :=
    (3 : ℤ) • WeilDivisor.ofPoint p₁ + (2 : ℤ) • WeilDivisor.ofPoint p₂
  have hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0 := fun i ↦ by
    dsimp only [G]
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne (hp1_ne i), WeilDivisor.coeff_ofPoint_of_ne (hp2_ne i)]
    ring
  have hG0 : 0 ≤ G := add_nonneg
    (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num))
    (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num))
  have hGdeg : TauCeti.Divisor.degree G = 5 := by
    dsimp only [G]
    rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
      TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      TauCeti.Divisor.degree_ofPoint]
    dsimp only [p₁, p₂]
    rw [ellipticPlace_degree, ellipticPlace_degree]
    norm_num
  have hG_supp_eq : G.support = {p₁, p₂} := by
    ext Q
    rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    change G.coeff Q ≠ 0 ↔ Q = p₁ ∨ Q = p₂
    dsimp only [G]
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
    rcases eq_or_ne Q p₁ with rfl | hQ1
    · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hp12]
      norm_num
    · rcases eq_or_ne Q p₂ with rfl | hQ2
      · rw [WeilDivisor.coeff_ofPoint_of_ne hp12.symm, WeilDivisor.coeff_ofPoint_self]
        norm_num
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQ1, WeilDivisor.coeff_ofPoint_of_ne hQ2]
        simp [hQ1, hQ2]
  have hG_card : G.support.card = 2 := by rw [hG_supp_eq, Finset.card_pair hp12]
  have hG_aff : ∀ Q : TauCeti.Place (ZMod 13) W.toAffine.FunctionField, 0 < G.coeff Q →
      ∃ (α β : ZMod 13) (hns : W.toAffine.Nonsingular α β),
        Q = ellipticPlace W (.some α β hns) := fun Q hQ ↦ by
    have hmem : Q ∈ G.support := Finsupp.mem_support_iff.mpr (ne_of_gt hQ)
    rw [hG_supp_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨_, _, hnsQ1, rfl⟩
    · exact ⟨_, _, hnsQ2, rfl⟩
  have hG_supp : ∀ Q ∈ G.support, ∃ R : W.toAffine.Point, Q = ellipticPlace W R := fun Q hQ ↦ by
    rw [hG_supp_eq, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact ⟨Q₁, rfl⟩
    · exact ⟨Q₂, rfl⟩
  have hfin : Module.finrank (ZMod 13) (ellipticGoppaCode W P G hG) = 5 := by
    have hZ := intCast_finrank_ellipticGoppaCode_of_degree_lt W hPinj hG
      (by omega : 0 < TauCeti.Divisor.degree G) (by rw [Fintype.card_fin]; omega)
    omega
  obtain ⟨s, hsfin, hs_info⟩ := TauCeti.exists_isInformationSet (ellipticGoppaCode W P G hG)
  let infoSet : Finset (Fin 13) := hsfin.toFinset
  have hInfo : TauCeti.IsInformationSet (ellipticGoppaCode W P G hG) (infoSet : Set (Fin 13)) :=
    hsfin.coe_toFinset ▸ hs_info
  let pub : McElieceEllipticPublicKey (ZMod 13) (Fin 13) :=
    ⟨W, infoSet, hInfo.generatorMatrix.submatrix id Subtype.val, 1⟩
  let key : McElieceEllipticKey (ZMod 13) (Fin 13) :=
    ⟨pub, P, hPinj, G, hG0, hG, hInfo, rfl⟩
  let tEmb : Fin 3 ↪ W.toAffine.Point :=
    ⟨![P 0, P 2, P 4], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first
          | rfl
          | exact absurd (hPinj hab) (by decide)⟩
  have hneAux := f13Witness_aux_ne
  have hcross := f13Witness_cross_eq
  have hA0 : hintsEventA W tEmb 0 := by
    rw [hintsEventA_iff_rrDoublePolePointEval_ne W tEmb (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (hnsP 0) rfl]
    have hv4 : rrDoublePolePointEval W (f13 0).1 (f13 0).2 (P 4) = 3 :=
      f13Witness_rrDoublePolePointEval_eq (hnsP 0) (hnsP 4) hneAux.2.1
        hneAux.2.2.2.2.1 hcross.2.1
    have hv2 : rrDoublePolePointEval W (f13 0).1 (f13 0).2 (P 2) = 12 :=
      f13Witness_rrDoublePolePointEval_eq (hnsP 0) (hnsP 2) hneAux.1
        hneAux.2.2.2.2.1 hcross.1
    change rrDoublePolePointEval W (f13 0).1 (f13 0).2 (P 4) ≠
      rrDoublePolePointEval W (f13 0).1 (f13 0).2 (P 2)
    rw [hv4, hv2]
    exact hneAux.2.2.2.2.2.2.1.symm
  have hA1 : hintsEventA W tEmb 1 := by
    rw [hintsEventA_iff_rrDoublePolePointEval_ne W tEmb (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) (hnsP 2) rfl]
    have hv0 : rrDoublePolePointEval W (f13 2).1 (f13 2).2 (P 0) = 9 :=
      f13Witness_rrDoublePolePointEval_eq (hnsP 2) (hnsP 0) hneAux.2.2.1
        hneAux.2.2.2.2.2.1 hcross.2.2.1
    have hv4 : rrDoublePolePointEval W (f13 2).1 (f13 2).2 (P 4) = 11 :=
      f13Witness_rrDoublePolePointEval_eq (hnsP 2) (hnsP 4) hneAux.2.2.2.1
        hneAux.2.2.2.2.2.1 hcross.2.2.2
    change rrDoublePolePointEval W (f13 2).1 (f13 2).2 (P 0) ≠
      rrDoublePolePointEval W (f13 2).1 (f13 2).2 (P 4)
    rw [hv0, hv4]
    exact hneAux.2.2.2.2.2.2.2
  have hA0' : P 2 + P 4 ≠ (2 : ℤ) • P 0 := by
    have h0 := (hintsEventA_iff_add_ne_two_zsmul W tEmb (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mp hA0
    change P 2 + P 4 ≠ (2 : ℤ) • P 0
    exact h0
  have hA1' : P 0 + P 4 ≠ (2 : ℤ) • P 2 := by
    have h1 := (hintsEventA_iff_add_ne_two_zsmul W tEmb (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)).mp hA1
    change P 0 + P 4 ≠ (2 : ℤ) • P 2
    exact h1
  have hB02 : (2 : ℤ) • P 0 ≠ (2 : ℤ) • P 2 :=
    f13Witness_two_zsmul_ne_of_ne (hPinj.ne (by decide : (0 : Fin 13) ≠ 2))
  have _ := recoverD_from_three_hints W P hPinj hG (by omega) (by rw [Fintype.card_fin]; omega)
    (by decide : (0 : Fin 13) ≠ 2) (by decide : (0 : Fin 13) ≠ 4) (by decide : (2 : Fin 13) ≠ 4)
    (hnsP 0) (hnsP 2) rfl rfl hA0' hA1' hB02
  have hnoH := recoverEquivalentKey_no_hints_complete W P hPinj hG hG0 hG_supp (by omega)
    (by rw [Fintype.card_fin]; omega) 0 (f13Witness_nonsingular 15)
  refine ⟨hE, P, hPinj, G, hG0, hG, hGdeg, hG_card, hG_aff, hfin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨infoSet, hInfo, ?_⟩
    exact (systematicGeneratorMatrix_eq_mul_of_generatedBy key hInfo.generatorMatrix
      hInfo.generatedBy_generatorMatrix 1).1
  · exact pFiltration_recover_U2_V2 W P hPinj hG 0 (by omega) (by rw [Fintype.card_fin]; omega)
  · exact isErrorCorrectingPair_shortenAt_euclideanDual W P hPinj hG 0 1 (by omega) (by omega)
      (by rw [Fintype.card_fin]; omega)
  · exact ⟨0, 2, 4, by decide, by decide, by decide, (f13 0).1, (f13 0).2, (f13 2).1, (f13 2).2,
      hnsP 0, hnsP 2, rfl, rfl, hA0', hA1', hB02⟩
  · intro G' hG' hG'0 hdeg' h2deg' hsupp' htwo' hcode
    exact eq_of_ellipticGoppaCode_eq_of_affine_support W hPinj hG hG' hG0 hG'0
      (by rw [Fintype.card_fin]; omega) hdeg' (by rw [Fintype.card_fin]; omega) h2deg'
      hG_aff hsupp' (by omega) htwo' hcode
  · exact ⟨by omega, by rw [hGdeg, Fintype.card_fin]; omega,
      _, _, f13Witness_nonsingular 15, hnoH.1, hnoH.2.1⟩

/-- Joint non-vacuity witness for the §3.3 degree-extension reductions
`high_degree_dual_reduction` (`n = 13`, `deg G = 8`) and
`half_degree_puncture_and_shorten_reduction` (`n = 12`, `deg G = 6`) on `y² = x³ + 2 / ZMod 13`. -/
theorem degree_reductions_joint_nonvacuous :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
    ∃ (hE : W.IsElliptic)
      (P13 : Fin 13 → W.toAffine.Point) (_ : Function.Injective P13)
      (G_high : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField)
      (hG_high : let _ := hE; ∀ i, G_high.coeff (ellipticPlace W (P13 i)) = 0)
      (P12 : Fin 12 → W.toAffine.Point) (hP12 : Function.Injective P12)
      (G_half : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField)
      (hG_half : let _ := hE; ∀ i, G_half.coeff (ellipticPlace W (P12 i)) = 0),
      let _ := hE
      (0 ≤ G_high ∧
        (Fintype.card (Fin 13) : ℤ) + 2 ≤ 2 * TauCeti.Divisor.degree G_high ∧
        ∃ (K : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField) (u : Fin 13 → (ZMod 13)ˣ)
            (hdual : ∀ i, (K + ellipticPointDivisor W P13 - G_high).coeff
              (ellipticPlace W (P13 i)) = 0),
          (ellipticGoppaCode W P13 G_high hG_high).euclideanDual =
            (ellipticGoppaCode W P13 (K + ellipticPointDivisor W P13 - G_high) hdual).unitDiagScale
              u ∧
          2 * TauCeti.Divisor.degree (K + ellipticPointDivisor W P13 - G_high) + 2 ≤
            (Fintype.card (Fin 13) : ℤ)) ∧
      (0 ≤ G_half ∧
        2 * TauCeti.Divisor.degree G_half = (Fintype.card (Fin 12) : ℤ) ∧
        TauCeti.punctureAt (ellipticGoppaCode W P12 G_half hG_half) (0 : Fin 12) =
          ellipticGoppaCode W (P12 ∘ Subtype.val) G_half (fun j ↦ hG_half j.1) ∧
        TauCeti.shortenAt (ellipticGoppaCode W P12 G_half hG_half) (0 : Fin 12) =
          pFiltrationV W P12 hP12 G_half hG_half (0 : Fin 12) (-1) ∧
        2 * TauCeti.Divisor.degree
            (G_half + (-1 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P12 0))) + 1 =
          (Fintype.card ({(0 : Fin 12)}ᶜ : Set (Fin 12)) : ℤ)) := by
  classical
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let W : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, 0, 2⟩
  have hE : W.IsElliptic := f13Witness_isElliptic
  let f13 (i : Fin 13) := f13WitnessCoords ⟨i.1, by omega⟩
  have hnsP : ∀ i : Fin 13, W.toAffine.Nonsingular (f13 i).1 (f13 i).2 :=
    fun i ↦ f13Witness_nonsingular ⟨i.1, by omega⟩
  let P13 : Fin 13 → W.toAffine.Point := fun i ↦ Point.some (f13 i).1 (f13 i).2 (hnsP i)
  have hP13inj : Function.Injective P13 := fun i j hij ↦ by
    injection hij with hx hy
    have heq := f13WitnessCoords_spec.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (Prod.ext hx hy)
    have hval := congrArg (Fin.val : Fin 18 → ℕ) heq
    dsimp only at hval
    exact Fin.ext hval
  let P12 : Fin 12 → W.toAffine.Point := fun i ↦ P13 ⟨i.1, by omega⟩
  have hP12inj : Function.Injective P12 := fun i j hij ↦ by
    have h13 := hP13inj hij
    have hval := congrArg (Fin.val : Fin 13 → ℕ) h13
    dsimp only at hval
    exact Fin.ext hval
  have hnsQ1 : W.toAffine.Nonsingular (f13WitnessCoords 13).1 (f13WitnessCoords 13).2 :=
    f13Witness_nonsingular 13
  have hnsQ2 : W.toAffine.Nonsingular (f13WitnessCoords 14).1 (f13WitnessCoords 14).2 :=
    f13Witness_nonsingular 14
  let p₁ := ellipticPlace W (.some _ _ hnsQ1)
  let p₂ := ellipticPlace W (.some _ _ hnsQ2)
  have hp1_ne : ∀ i : Fin 13, ellipticPlace W (P13 i) ≠ p₁ := fun i heq ↦ by
    have hQ := ellipticPlace_injective W heq
    injection hQ with hx hy
    have heqIdx := f13WitnessCoords_spec.2 ⟨i.1, by omega⟩ 13 (Prod.ext hx hy)
    have hval := congrArg (Fin.val : Fin 18 → ℕ) heqIdx
    dsimp only at hval
    omega
  have hp2_ne : ∀ i : Fin 13, ellipticPlace W (P13 i) ≠ p₂ := fun i heq ↦ by
    have hQ := ellipticPlace_injective W heq
    injection hQ with hx hy
    have heqIdx := f13WitnessCoords_spec.2 ⟨i.1, by omega⟩ 14 (Prod.ext hx hy)
    have hval := congrArg (Fin.val : Fin 18 → ℕ) heqIdx
    dsimp only at hval
    omega
  let G_high : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField :=
    (5 : ℤ) • WeilDivisor.ofPoint p₁ + (3 : ℤ) • WeilDivisor.ofPoint p₂
  let G_half : TauCeti.Divisor (ZMod 13) W.toAffine.FunctionField :=
    (3 : ℤ) • WeilDivisor.ofPoint p₁ + (3 : ℤ) • WeilDivisor.ofPoint p₂
  have hG_high : ∀ i, G_high.coeff (ellipticPlace W (P13 i)) = 0 := fun i ↦ by
    dsimp only [G_high]
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne (hp1_ne i), WeilDivisor.coeff_ofPoint_of_ne (hp2_ne i)]
    ring
  have hG_half : ∀ i : Fin 12, G_half.coeff (ellipticPlace W (P12 i)) = 0 := fun i ↦ by
    dsimp only [G_half, P12]
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne (hp1_ne _), WeilDivisor.coeff_ofPoint_of_ne (hp2_ne _)]
    ring
  have hdeg_high : TauCeti.Divisor.degree G_high = 8 := by
    dsimp only [G_high]
    rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
      TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      TauCeti.Divisor.degree_ofPoint]
    dsimp only [p₁, p₂]
    rw [ellipticPlace_degree, ellipticPlace_degree]
    norm_num
  have hdeg_half : TauCeti.Divisor.degree G_half = 6 := by
    dsimp only [G_half]
    rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
      TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      TauCeti.Divisor.degree_ofPoint]
    dsimp only [p₁, p₂]
    rw [ellipticPlace_degree, ellipticPlace_degree]
    norm_num
  refine ⟨hE, P13, hP13inj, G_high, hG_high, P12, hP12inj, G_half, hG_half, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩
  · exact add_nonneg (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num))
      (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num))
  · rw [hdeg_high, Fintype.card_fin]; norm_num
  · exact high_degree_dual_reduction W P13 hP13inj hG_high
      (by rw [hdeg_high, Fintype.card_fin]; omega)
  · exact add_nonneg (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num))
      (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by norm_num))
  · rw [hdeg_half, Fintype.card_fin]; norm_num
  · exact half_degree_puncture_and_shorten_reduction W P12 hP12inj hG_half 0
      (by rw [hdeg_half, Fintype.card_fin]; norm_num)

end JointWitnesses

end Papers.arxiv_2609_17732

end
