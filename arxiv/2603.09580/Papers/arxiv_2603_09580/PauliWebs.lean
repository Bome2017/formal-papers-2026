module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.LocalAction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pauli Webs and Stabiliser Propagation (Theorems 2.4 and 2.6)

This module formalizes Definition 2.3 (`def:pauli-web`), Theorem 2.4
(`thm:pauli-web-stabilisers`), and Theorem 2.6 (`thm:pauli-web-conds`) of Aleks Kissinger and
John van de Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic Computation with
ZX-Diagrams"* (`arXiv:2603.09580`):

* `ZXDiagram.IsPauliWeb` (Definition 2.3, `def:pauli-web`) and product closure
  (`ZXDiagram.IsPauliWeb.mul`).
* The four combinatorial criteria `CondH`, `CondAllOrNothing`, `CondParity`, `CondClifford`.
* **Theorem 2.6 (`thm:pauli-web-conds`)**: `ZXDiagram.isPauliWeb_iff_conds`.
* **Theorem 2.4 (`thm:pauli-web-stabilisers`)**: `ZXDiagram.pauliWeb_stabilizes_eval` and
  `ZXDiagram.pauliWeb_stabilizes_eval_sign`.
-/

public section

open Complex Finset Matrix
open InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2603_09580

universe u

namespace ZXDiagram

variable {n m : ℕ}

/-! ### 1. Pauli webs (Definition 2.3) and combinatorial criteria (Theorem 2.6) -/

/-- A *Pauli web* for a ZX-diagram `D` is a Pauli operator `w ∈ 𝒫_{|W|}` such that `|ν⟩` is an
eigenstate of `w_ν` for every node `ν ∈ N_D` (Definition 2.3, `def:pauli-web`). -/
def IsPauliWeb (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : Prop :=
  ∀ ν : D.Node, D.IsNodeEigenstate ν w

/-- Characterization of `IsPauliWeb`. -/
theorem isPauliWeb_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.IsPauliWeb w ↔ ∀ ν : D.Node, D.IsNodeEigenstate ν w :=
  Iff.rfl

/-- **H** criterion of Theorem 2.6 (`thm:pauli-web-conds`): every `H`-gate has a neighbourhood
coloured from `{II, XZ, ZX, YY}`. -/
def CondH (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : Prop :=
  ∀ h w₁ w₂, D.IsHGate h → w₁ ≠ w₂ → D.adjWires h = {w₁, w₂} →
    w.xVec w₁ = w.zVec w₂ ∧ w.zVec w₁ = w.xVec w₂

/-- Explicit 4-element set characterization `{II, XZ, ZX, YY}` of the **H** condition. -/
theorem condH_pair_iff_mem_four {x₁ z₁ x₂ z₂ : ZMod 2} :
    (x₁ = z₂ ∧ z₁ = x₂) ↔
      ((x₁, z₁), (x₂, z₂)) = ((0, 0), (0, 0)) ∨
      ((x₁, z₁), (x₂, z₂)) = ((1, 0), (0, 1)) ∨
      ((x₁, z₁), (x₂, z₂)) = ((0, 1), (1, 0)) ∨
      ((x₁, z₁), (x₂, z₂)) = ((1, 1), (1, 1)) := by
  revert x₁ z₁ x₂ z₂; decide

/-- **All-or-nothing** criterion of Theorem 2.6 (`thm:pauli-web-conds`): every spider has either
empty or full opposite-type support on its adjacent wires. -/
def CondAllOrNothing (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : Prop :=
  ∀ ν, D.IsSpider ν →
    (∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e) ∨
      (∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e)

/-- **Parity** criterion at a single spider `ν` (Theorem 2.6): even same-type support, unless
`phase ν` is an odd multiple of `π / 2`, in which case even same-type support iff no opposite-type
support. -/
def CondParityAt (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire) : Prop :=
  (IsOddHalfPiMultiple (D.phase ν) →
    (Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
      (∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e))) ∧
  (¬ IsOddHalfPiMultiple (D.phase ν) →
    Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card)

/-- **Parity** criterion of Theorem 2.6 (`thm:pauli-web-conds`). -/
def CondParity (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : Prop :=
  ∀ ν, D.IsSpider ν → D.CondParityAt ν w

/-- **Clifford** criterion of Theorem 2.6 (`thm:pauli-web-conds`): if a spider has opposite-type
support on any adjacent wire, it must be Clifford. -/
def CondClifford (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : Prop :=
  ∀ ν, D.IsSpider ν → (∃ e ∈ D.adjWires ν, D.hasOppSupport ν w e) → IsCliffordPhase (D.phase ν)

/-- Characterization of `CondH`. -/
theorem condH_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.CondH w ↔
      ∀ h w₁ w₂, D.IsHGate h → w₁ ≠ w₂ → D.adjWires h = {w₁, w₂} →
        w.xVec w₁ = w.zVec w₂ ∧ w.zVec w₁ = w.xVec w₂ :=
  Iff.rfl

/-- Characterization of `CondAllOrNothing`. -/
theorem condAllOrNothing_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.CondAllOrNothing w ↔
      ∀ ν, D.IsSpider ν →
        (∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e) ∨
          (∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e) :=
  Iff.rfl

/-- Characterization of `CondParityAt`. -/
theorem condParityAt_iff (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire) :
    D.CondParityAt ν w ↔
      (IsOddHalfPiMultiple (D.phase ν) →
        (Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
          (∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e))) ∧
      (¬ IsOddHalfPiMultiple (D.phase ν) →
        Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card) :=
  Iff.rfl

/-- Characterization of `CondParity`. -/
theorem condParity_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.CondParity w ↔ ∀ ν, D.IsSpider ν → D.CondParityAt ν w :=
  Iff.rfl

/-- Characterization of `CondClifford`. -/
theorem condClifford_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.CondClifford w ↔
      ∀ ν, D.IsSpider ν → (∃ e ∈ D.adjWires ν, D.hasOppSupport ν w e) →
        IsCliffordPhase (D.phase ν) :=
  Iff.rfl

/-- **Theorem 2.6 (`thm:pauli-web-conds`)**: a Pauli operator `w ∈ 𝒫_{|W|}` is a Pauli web for
`D` if and only if it satisfies the **H**, **all-or-nothing**, **parity**, and **Clifford**
conditions. -/
theorem isPauliWeb_iff_conds (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.IsPauliWeb w ↔
      D.CondH w ∧ D.CondAllOrNothing w ∧ D.CondParity w ∧ D.CondClifford w := by
  constructor
  · intro hweb
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h w₁ w₂ hh hne hpair
      exact (D.isNodeEigenstate_H_iff hh hne hpair w).mp (hweb h)
    · intro ν hsp
      obtain ⟨σ, _, heq⟩ := (D.isNodeEigenstate_iff ν w).mp (hweb ν)
      have heq0 : (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν =
          σ • D.twistedLocalState ν 0 := by rwa [D.twistedLocalState_zero ν]
      exact D.allOrNothing_of_twisted_eq hsp heq0
    · intro ν hsp
      obtain ⟨σ, hσ, heq⟩ := (D.isNodeEigenstate_iff ν w).mp (hweb ν)
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have heq0 : (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν =
          σ • D.twistedLocalState ν 0 := by rwa [D.twistedLocalState_zero ν]
      by_cases hne : (D.adjWires ν).Nonempty
      · rcases D.allOrNothing_of_twisted_eq hsp heq0 with hnoOpp | hfullOpp
        · have htw : ∃ c : ℂ, c ≠ 0 ∧ D.twistedLocalState ν
              (if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) =
              c • D.twistedLocalState ν 0 := by
            rcases (D.isSpider_iff ν).mp hsp with hZ | hX
            · exact ⟨σ, hσ_ne, (D.mulVec_localState_Z_of_noOpp hZ hnoOpp).symm.trans heq0⟩
            · exact ⟨σ, hσ_ne, (D.mulVec_localState_X_of_noOpp hX hnoOpp).symm.trans heq0⟩
          have hexp := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ 0).mp htw
          have hev : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card := by
            by_contra hodd
            simp only [hodd, ↓reduceIte, sub_zero] at hexp
            rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at hexp
            norm_num at hexp
          exact ⟨fun _ ↦ ⟨fun _ ↦ hnoOpp, fun _ ↦ hev⟩, fun _ ↦ hev⟩
        · have htw : ∃ c : ℂ, c ≠ 0 ∧ D.twistedLocalState ν
              ((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) -
                2 * D.phase ν) = c • D.twistedLocalState ν 0 := by
            rcases (D.isSpider_iff ν).mp hsp with hZ | hX
            · obtain ⟨μ, hμ, hmul⟩ := D.mulVec_localState_Z_of_fullOpp hZ hfullOpp
              exact ⟨μ⁻¹ * σ, mul_ne_zero (inv_ne_zero hμ) hσ_ne, by
                rw [mul_smul, ← heq0, hmul, inv_smul_smul₀ hμ]⟩
            · obtain ⟨μ, hμ, hmul⟩ := D.mulVec_localState_X_of_fullOpp hX hfullOpp
              exact ⟨μ⁻¹ * σ, mul_ne_zero (inv_ne_zero hμ) hσ_ne, by
                rw [mul_smul, ← heq0, hmul, inv_smul_smul₀ hμ]⟩
          have hexp := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ 0).mp htw
          have hnotNoOpp : ¬ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e := by
            obtain ⟨e, he⟩ := hne; intro h; exact h e he (hfullOpp e he)
          by_cases hpar : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card
          · simp only [hpar, ↓reduceIte, zero_sub, sub_zero] at hexp
            have hpi : IsPiMultiple (D.phase ν) := by
              rw [← exp_I_two_mul_eq_one_iff]
              have hinv : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * ((-(2 * D.phase ν) : ℝ) : ℂ)) = 1 := by
                rw [← Complex.exp_add]; simp
              rw [hexp, mul_one] at hinv; exact hinv
            have hnotOdd : ¬ IsOddHalfPiMultiple (D.phase ν) :=
              fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hpi, h⟩
            exact ⟨fun h ↦ (hnotOdd h).elim, fun _ ↦ hpar⟩
          · simp only [hpar, ↓reduceIte, sub_zero] at hexp
            have hoddPi : IsOddHalfPiMultiple (D.phase ν) := by
              rw [← exp_I_two_mul_eq_neg_one_iff]
              have hprod : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * ((Real.pi - 2 * D.phase ν : ℝ) : ℂ)) = -1 := by
                rw [← Complex.exp_add]
                have h : Complex.I * ((2 * D.phase ν : ℝ) : ℂ) +
                    Complex.I * ((Real.pi - 2 * D.phase ν : ℝ) : ℂ) =
                    (Real.pi : ℂ) * Complex.I := by push_cast; ring
                rw [h, Complex.exp_pi_mul_I]
              rw [hexp, mul_one] at hprod; exact hprod
            exact ⟨fun _ ↦ ⟨fun h ↦ (hpar h).elim, fun h ↦ (hnotNoOpp h).elim⟩,
              fun h ↦ (h hoddPi).elim⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨fun _ ↦ by simp [hne], fun _ ↦ by simp [hne]⟩
    · intro ν hsp ⟨e₀, he₀, hopp₀⟩
      obtain ⟨σ, hσ, heq⟩ := (D.isNodeEigenstate_iff ν w).mp (hweb ν)
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have heq0 : (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν =
          σ • D.twistedLocalState ν 0 := by rwa [D.twistedLocalState_zero ν]
      have hne : (D.adjWires ν).Nonempty := ⟨e₀, he₀⟩
      have hfullOpp : ∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e :=
        (D.allOrNothing_of_twisted_eq hsp heq0).resolve_left
          (fun h ↦ h e₀ he₀ hopp₀)
      have htw : ∃ c : ℂ, c ≠ 0 ∧ D.twistedLocalState ν
          ((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) -
            2 * D.phase ν) = c • D.twistedLocalState ν 0 := by
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · obtain ⟨μ, hμ, hmul⟩ := D.mulVec_localState_Z_of_fullOpp hZ hfullOpp
          exact ⟨μ⁻¹ * σ, mul_ne_zero (inv_ne_zero hμ) hσ_ne, by
            rw [mul_smul, ← heq0, hmul, inv_smul_smul₀ hμ]⟩
        · obtain ⟨μ, hμ, hmul⟩ := D.mulVec_localState_X_of_fullOpp hX hfullOpp
          exact ⟨μ⁻¹ * σ, mul_ne_zero (inv_ne_zero hμ) hσ_ne, by
            rw [mul_smul, ← heq0, hmul, inv_smul_smul₀ hμ]⟩
      have hexp := (D.twistedLocalState_prop_iff_exp_eq_one hsp hne _ 0).mp htw
      rw [isCliffordPhase_iff]
      by_cases hpar : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card
      · left
        simp only [hpar, ↓reduceIte, zero_sub, sub_zero] at hexp
        rw [← exp_I_two_mul_eq_one_iff]
        have hinv : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((-(2 * D.phase ν) : ℝ) : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        rw [hexp, mul_one] at hinv; exact hinv
      · right
        simp only [hpar, ↓reduceIte, sub_zero] at hexp
        rw [← exp_I_two_mul_eq_neg_one_iff]
        have hprod : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.pi - 2 * D.phase ν : ℝ) : ℂ)) = -1 := by
          rw [← Complex.exp_add]
          have h : Complex.I * ((2 * D.phase ν : ℝ) : ℂ) +
              Complex.I * ((Real.pi - 2 * D.phase ν : ℝ) : ℂ) =
              (Real.pi : ℂ) * Complex.I := by push_cast; ring
          rw [h, Complex.exp_pi_mul_I]
        rw [hexp, mul_one] at hprod; exact hprod
  · rintro ⟨hH, hAON, hPar, hClif⟩ ν
    rcases D.isSpider_or_isHGate ν with hsp | hh
    · rw [D.isNodeEigenstate_iff_exists_ne_zero]
      by_cases hne : (D.adjWires ν).Nonempty
      · rcases hAON ν hsp with hnoOpp | hfullOpp
        · have hev : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card := by
            by_cases hodd : IsOddHalfPiMultiple (D.phase ν)
            · exact ((hPar ν hsp).1 hodd).mpr hnoOpp
            · exact (hPar ν hsp).2 hodd
          refine ⟨1, one_ne_zero, ?_⟩
          rcases (D.isSpider_iff ν).mp hsp with hZ | hX
          · rw [D.mulVec_localState_Z_of_noOpp hZ hnoOpp, ite_eq_left hev, one_smul]
            exact D.twistedLocalState_zero ν
          · rw [D.mulVec_localState_X_of_noOpp hX hnoOpp, ite_eq_left hev, one_smul]
            exact D.twistedLocalState_zero ν
        · obtain ⟨e₀, he₀⟩ := hne
          have hclif : IsCliffordPhase (D.phase ν) := hClif ν hsp ⟨e₀, he₀, hfullOpp e₀ he₀⟩
          have hnotNoOpp : ¬ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e :=
            fun h ↦ h e₀ he₀ (hfullOpp e₀ he₀)
          have hexp1 : Complex.exp (Complex.I *
              (((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) -
                2 * D.phase ν : ℝ) : ℂ)) = 1 := by
            rcases (isCliffordPhase_iff _).mp hclif with hpi | hoddPi
            · have hnotOdd : ¬ IsOddHalfPiMultiple (D.phase ν) :=
                fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hpi, h⟩
              have hp := (hPar ν hsp).2 hnotOdd
              rw [ite_eq_left hp, zero_sub]
              have h2 : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) = 1 :=
                (exp_I_two_mul_eq_one_iff _).mpr hpi
              have hinv : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * ((-(2 * D.phase ν) : ℝ) : ℂ)) = 1 := by
                rw [← Complex.exp_add]; simp
              rw [h2, one_mul] at hinv; exact hinv
            · have hnotEv : ¬ Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card :=
                fun h ↦ hnotNoOpp (((hPar ν hsp).1 hoddPi).mp h)
              rw [ite_eq_right_iff.mpr (fun h ↦ (hnotEv h).elim)]
              have h2 : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) = -1 :=
                (exp_I_two_mul_eq_neg_one_iff _).mpr hoddPi
              have hprod : Complex.exp (Complex.I * ((2 * D.phase ν : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * ((Real.pi - 2 * D.phase ν : ℝ) : ℂ)) = -1 := by
                rw [← Complex.exp_add]
                have h : Complex.I * ((2 * D.phase ν : ℝ) : ℂ) +
                    Complex.I * ((Real.pi - 2 * D.phase ν : ℝ) : ℂ) =
                    (Real.pi : ℂ) * Complex.I := by push_cast; ring
                rw [h, Complex.exp_pi_mul_I]
              rw [h2] at hprod; linear_combination -hprod
          have hEq : D.twistedLocalState ν
              ((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) -
                2 * D.phase ν) = D.localState ν := by
            have hexp_eq : Complex.exp (Complex.I *
                ((D.phase ν + ((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card
                  then 0 else Real.pi) - 2 * D.phase ν) : ℝ) : ℂ)) =
                Complex.exp (Complex.I * (D.phase ν : ℂ)) := by
              have h : Complex.I *
                  ((D.phase ν + ((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card
                    then 0 else Real.pi) - 2 * D.phase ν) : ℝ) : ℂ) =
                  Complex.I * (D.phase ν : ℂ) +
                    Complex.I * (((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card
                      then 0 else Real.pi) - 2 * D.phase ν : ℝ) : ℂ) := by
                push_cast; ring
              rw [h, Complex.exp_add, hexp1, mul_one]
            ext b
            rcases (D.isSpider_iff ν).mp hsp with hZ | hX
            · rw [D.twistedLocalState_Z hZ, D.localState_Z hZ, hexp_eq]
            · rw [D.twistedLocalState_X hX, D.localState_X hX, hexp_eq]
          rcases (D.isSpider_iff ν).mp hsp with hZ | hX
          · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_Z_of_fullOpp hZ hfullOpp
            exact ⟨c, hc, by rw [hmul, hEq]⟩
          · obtain ⟨c, hc, hmul⟩ := D.mulVec_localState_X_of_fullOpp hX hfullOpp
            exact ⟨c, hc, by rw [hmul, hEq]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hnoOpp : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e := by simp [hne]
        refine ⟨1, one_ne_zero, ?_⟩
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · rw [D.mulVec_localState_Z_of_noOpp hZ hnoOpp]
          simp [hne]
        · rw [D.mulVec_localState_X_of_noOpp hX hnoOpp]
          simp [hne]
    · obtain ⟨w₁, w₂, hne, hpair⟩ := D.exists_pair_adj_H hh
      exact (D.isNodeEigenstate_H_iff hh hne hpair w).mpr (hH ν w₁ w₂ hh hne hpair)

/-- The identity Pauli operator is a Pauli web on every ZX-diagram. -/
theorem isPauliWeb_one (D : ZXDiagram.{u} n m) : D.IsPauliWeb 1 := by
  intro ν
  rw [D.isNodeEigenstate_iff]
  refine ⟨1, .inl rfl, ?_⟩
  have hr : D.restrictToNode ν 1 = 1 := by
    ext e
    · simp
    · simp
    · simp
  rw [hr, PauliOp.toMatrix_one, Matrix.one_mulVec, one_smul]

/-- The product of two Pauli webs is a Pauli web. -/
theorem IsPauliWeb.mul {D : ZXDiagram.{u} n m} {w₁ w₂ : PauliOp D.Wire}
    (h₁ : D.IsPauliWeb w₁) (h₂ : D.IsPauliWeb w₂) :
    D.IsPauliWeb (w₁ * w₂) := by
  intro ν
  obtain ⟨σ₁, hσ₁, heq₁⟩ := (D.isNodeEigenstate_iff ν w₁).mp (h₁ ν)
  obtain ⟨σ₂, hσ₂, heq₂⟩ := (D.isNodeEigenstate_iff ν w₂).mp (h₂ ν)
  rw [D.isNodeEigenstate_iff_exists_ne_zero]
  let α : ZMod 4 := (D.restrictToNode ν (w₁ * w₂)).phase -
    (D.restrictToNode ν w₁ * D.restrictToNode ν w₂).phase
  have hphaseEq : D.restrictToNode ν (w₁ * w₂) =
      PauliOp.mk α 0 0 * (D.restrictToNode ν w₁ * D.restrictToNode ν w₂) := by
    ext e
    · simp [α]
    · simp [restrictToNode_xVec]
    · simp [restrictToNode_zVec]
  have hscalar : (PauliOp.mk α (0 : {e // e ∈ D.adjWires ν} → ZMod 2) 0).toMatrix =
      (Complex.I ^ α.val) • (1 : Matrix _ _ ℂ) := by
    ext u v
    simp only [PauliOp.toMatrix_apply, Pi.zero_apply, add_zero, zero_mul, ZMod.val_zero,
      pow_zero, Finset.prod_const_one, mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hσ₁_ne : σ₁ ≠ 0 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₂_ne : σ₂ ≠ 0 := by rcases hσ₂ with rfl | rfl <;> norm_num
  refine ⟨Complex.I ^ α.val * (σ₁ * σ₂),
    mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (mul_ne_zero hσ₁_ne hσ₂_ne), ?_⟩
  rw [hphaseEq, PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, hscalar,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    heq₂, Matrix.mulVec_smul, heq₁, smul_smul, smul_smul]
  congr 1; ring

/-! ### 2. Firing a Pauli web: Theorem 2.4 (`thm:pauli-web-stabilisers`) -/

/-- **Theorem 2.4 (`thm:pauli-web-stabilisers`)**: if `w` is a Pauli web for `D` colouring the
inputs by `P = D.inputPauli w` and the outputs by `Q = D.outputPauli w`, then
`⟦D⟧ = (-1)^k • (Q * ⟦D⟧ * P)` for some `k : ℕ`. -/
theorem pauliWeb_stabilizes_eval (D : ZXDiagram.{u} n m) {w : PauliOp D.Wire}
    (hweb : D.IsPauliWeb w) :
    ∃ k : ℕ, D.eval =
      ((-1 : ℂ) ^ k) • ((D.outputPauli w).toMatrix * D.eval * (D.inputPauli w).toMatrix) := by
  classical
  have hweb' : ∀ ν : D.Node, ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν = σ • D.localState ν :=
    fun ν ↦ (D.isNodeEigenstate_iff ν w).mp (hweb ν)
  choose σ hσ_pm hσ_eq using hweb'
  let kNeg : ℕ := (Finset.univ.filter fun ν : D.Node ↦ σ ν = -1).card
  let kY : ℕ := (Finset.univ.filter fun e : D.Wire ↦
    w.xVec e = 1 ∧ w.zVec e = 1 ∧ e ∉ D.outputSet).card
  refine ⟨kNeg + kY, ?_⟩
  have hprodσ : (∏ ν : D.Node, σ ν) = (-1 : ℂ) ^ kNeg := by
    have hsplit : (∏ ν : D.Node, σ ν) =
        (∏ ν ∈ Finset.univ.filter (fun ν ↦ σ ν = -1), σ ν) *
          (∏ ν ∈ Finset.univ.filter (fun ν ↦ ¬ σ ν = -1), σ ν) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ν ↦ σ ν = -1) σ).symm
    rw [hsplit]
    have h1 : (∏ ν ∈ Finset.univ.filter (fun ν ↦ σ ν = -1), σ ν) = (-1 : ℂ) ^ kNeg := by
      rw [Finset.prod_congr rfl fun ν hν ↦ (Finset.mem_filter.mp hν).2, Finset.prod_const]
    have h2 : (∏ ν ∈ Finset.univ.filter (fun ν ↦ ¬ σ ν = -1), σ ν) = 1 :=
      Finset.prod_eq_one fun ν hν ↦ (hσ_pm ν).resolve_right (Finset.mem_filter.mp hν).2
    rw [h1, h2, mul_one]
  ext y x
  set P := D.inputPauli w
  set Q := D.outputPauli w
  have hQDP : (Q.toMatrix * D.eval * P.toMatrix) y x =
      (Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val) *
        (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val) *
        D.eval (y + Q.xVec) (x + P.xVec) := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (x + P.xVec)]
    · rw [Matrix.mul_apply, Fintype.sum_eq_single (y + Q.xVec)]
      · have hQx : y = y + Q.xVec + Q.xVec := by
          funext j; simp [add_assoc, zmod2_add_self]
        rw [PauliOp.toMatrix_apply, ite_eq_left hQx, PauliOp.toMatrix_apply,
          ite_eq_left rfl, prod_neg_one_pow_zmod2, prod_neg_one_pow_zmod2]
        have hsumQ : (∑ j : Fin m, Q.zVec j * (y + Q.xVec) j) =
            ∑ j : Fin m, Q.zVec j * (y j + Q.xVec j) := Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hsumQ]; ring
      · intro v hne
        have hQv : y ≠ v + Q.xVec := fun h ↦ hne (by
          funext j
          have hj : y j = v j + Q.xVec j := congrFun h j
          calc
            v j = v j + (Q.xVec j + Q.xVec j) := by rw [zmod2_add_self, add_zero]
            _ = (v j + Q.xVec j) + Q.xVec j := (add_assoc _ _ _).symm
            _ = y j + Q.xVec j := by rw [← hj])
        simp [PauliOp.toMatrix_apply, hQv]
    · intro u hne
      simp [PauliOp.toMatrix_apply, hne]
  rw [Matrix.smul_apply, smul_eq_mul, hQDP, eval_apply, eval_apply]
  have hshift :
      (∑ c : D.Wire → ZMod 2,
          if (∀ i, c (D.inputs i) = (x + P.xVec) i) ∧ (∀ j, c (D.outputs j) = (y + Q.xVec) j) then
            ∏ ν : D.Node, D.localAmp ν c
          else 0) =
      ∑ c : D.Wire → ZMod 2,
        if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
          ∏ ν : D.Node, D.localAmp ν (c + w.xVec)
        else 0 := by
    refine Fintype.sum_equiv (Equiv.addRight w.xVec) _ _ fun c ↦ ?_
    have hcadd : (Equiv.addRight w.xVec) c + w.xVec = c := by
      funext e; change c e + w.xVec e + w.xVec e = c e
      rw [add_assoc, zmod2_add_self, add_zero]
    rw [hcadd]
    have hcond :
        ((∀ i, c (D.inputs i) = (x + P.xVec) i) ∧ (∀ j, c (D.outputs j) = (y + Q.xVec) j)) ↔
        ((∀ i, (Equiv.addRight w.xVec) c (D.inputs i) = x i) ∧
          (∀ j, (Equiv.addRight w.xVec) c (D.outputs j) = y j)) := by
      constructor <;> rintro ⟨hi, ho⟩ <;> refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have h := hi i
        change c (D.inputs i) + w.xVec (D.inputs i) = x i
        simp only [Pi.add_apply, P, inputPauli_xVec] at h
        rw [h, add_assoc, zmod2_add_self, add_zero]
      · have h := ho j
        change c (D.outputs j) + w.xVec (D.outputs j) = y j
        simp only [Pi.add_apply, Q, outputPauli_xVec] at h
        rw [h, add_assoc, zmod2_add_self, add_zero]
      · have h : c (D.inputs i) + w.xVec (D.inputs i) = x i := hi i
        simp only [Pi.add_apply, P, inputPauli_xVec]
        rw [← h, add_assoc, zmod2_add_self, add_zero]
      · have h : c (D.outputs j) + w.xVec (D.outputs j) = y j := ho j
        simp only [Pi.add_apply, Q, outputPauli_xVec]
        rw [← h, add_assoc, zmod2_add_self, add_zero]
    exact ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hshift]
  set Cfac : ℂ := (-1 : ℂ) ^ (kNeg + kY) *
    ((Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val) *
      (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val))
  have hrhs : (-1 : ℂ) ^ (kNeg + kY) *
      ((Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val) *
        (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val) *
        (D.scalar * ∑ c : D.Wire → ZMod 2,
          if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
            ∏ ν : D.Node, D.localAmp ν (c + w.xVec)
          else 0)) =
      D.scalar * ∑ c : D.Wire → ZMod 2, Cfac *
        (if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
          ∏ ν : D.Node, D.localAmp ν (c + w.xVec)
        else 0) := by
    rw [← Finset.mul_sum]; simp only [Cfac]; ring
  rw [hrhs]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with hIO
  · rcases hIO with ⟨hI, hO⟩
    have hnode : ∀ ν : D.Node,
        σ ν * D.localAmp ν c =
          Complex.I ^ (D.restrictToNode ν w).phase.val *
            (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val *
            D.localAmp ν (c + w.xVec) := fun ν ↦ by
      have h := congrFun (hσ_eq ν) (fun e ↦ c e.1)
      rw [pauliOp_toMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at h
      have hsum : (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
          (D.restrictToNode ν w).zVec q * (c q.1 + (D.restrictToNode ν w).xVec q)) =
          ∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e) := by
        simpa [restrictToNode_zVec, restrictToNode_xVec] using
          Finset.sum_attach (D.adjWires ν) (fun e ↦ w.zVec e * (c e + w.xVec e))
      have hamp1 : D.localAmp ν c = D.localState ν (fun e ↦ c e.1) :=
        D.localAmp_eq_localState ν c
      have hamp2 : D.localAmp ν (c + w.xVec) =
          D.localState ν ((fun e ↦ c e.1) + (D.restrictToNode ν w).xVec) := by
        rw [D.localAmp_eq_localState]; congr 1; funext e; simp [restrictToNode_xVec]
      rw [hsum, ← hamp1, ← hamp2] at h
      exact h.symm
    have hprod_all :
        (∏ ν : D.Node, σ ν) * (∏ ν : D.Node, D.localAmp ν c) =
          (∏ ν : D.Node, Complex.I ^ (D.restrictToNode ν w).phase.val) *
          (∏ ν : D.Node, (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val) *
          (∏ ν : D.Node, D.localAmp ν (c + w.xVec)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun ν _ ↦ hnode ν
    have hZ_phase_wire :
        (∏ ν : D.Node, Complex.I ^ (D.restrictToNode ν w).phase.val) *
          (∏ ν : D.Node, (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val) =
        (-1 : ℂ) ^ kY *
          ((Complex.I ^ Q.phase.val *
              (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val) *
            (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val)) := by
      have hnodeI : (∏ ν : D.Node, Complex.I ^ (D.restrictToNode ν w).phase.val) =
          ∏ e : D.Wire, (Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val) ^
            (D.adjNodes e).card := by
        have h1 : ∀ ν : D.Node, Complex.I ^ (D.restrictToNode ν w).phase.val =
            ∏ e ∈ D.adjWires ν, Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val := fun ν ↦ by
          rw [restrictToNode_phase, ← prod_I_pow_zmod4]
          exact Finset.prod_attach (D.adjWires ν)
            (fun e ↦ Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val)
        simp_rw [h1]
        have hswap : (∏ ν : D.Node, ∏ e ∈ D.adjWires ν,
            Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val) =
            ∏ e : D.Wire, ∏ _ν ∈ D.adjNodes e,
              Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val := by
          trans ∏ ν : D.Node, ∏ e : D.Wire,
              if D.adj ν e then Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val else 1
          · refine Finset.prod_congr rfl fun ν _ ↦ ?_
            rw [← Finset.prod_filter]; congr 1; ext e; simp
          · rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun e _ ↦ ?_
            rw [← Finset.prod_filter]; congr 1; ext ν; simp
        rw [hswap]
        exact Finset.prod_congr rfl fun e _ ↦ Finset.prod_const _
      have hnodeZ :
          (∏ ν : D.Node, (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val) =
          ∏ e : D.Wire, ((-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val) ^ (D.adjNodes e).card := by
        have h1 : ∀ ν : D.Node,
            (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val =
            ∏ e ∈ D.adjWires ν, (-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val := fun ν ↦
          (prod_neg_one_pow_zmod2 _ _).symm
        simp_rw [h1]
        have hswap : (∏ ν : D.Node, ∏ e ∈ D.adjWires ν,
            (-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val) =
            ∏ e : D.Wire, ∏ _ν ∈ D.adjNodes e,
              (-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val := by
          trans ∏ ν : D.Node, ∏ e : D.Wire,
              if D.adj ν e then (-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val else 1
          · refine Finset.prod_congr rfl fun ν _ ↦ ?_
            rw [← Finset.prod_filter]; congr 1; ext e; simp
          · rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun e _ ↦ ?_
            rw [← Finset.prod_filter]; congr 1; ext ν; simp
        rw [hswap]
        exact Finset.prod_congr rfl fun e _ ↦ Finset.prod_const _
      have hQI : Complex.I ^ Q.phase.val =
          ∏ e : D.Wire, if e ∈ D.outputSet then
            Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val else 1 := by
        rw [outputPauli_phase, ← prod_I_pow_zmod4, ← Finset.prod_filter]
        have hf : Finset.univ.filter (fun e ↦ e ∈ D.outputSet) = Finset.univ.map D.outputs := by
          ext e; simp [mem_outputSet_iff]
        rw [hf, Finset.prod_map]
      have hPI : Complex.I ^ P.phase.val =
          ∏ e : D.Wire, if e ∈ D.inputSet then
            Complex.I ^ ((w.xVec e * w.zVec e).val : ZMod 4).val else 1 := by
        rw [inputPauli_phase, ← prod_I_pow_zmod4, ← Finset.prod_filter]
        have hf : Finset.univ.filter (fun e ↦ e ∈ D.inputSet) = Finset.univ.map D.inputs := by
          ext e; simp [mem_inputSet_iff]
        rw [hf, Finset.prod_map]
      have hQZ : (-1 : ℂ) ^ (∑ j : Fin m, Q.zVec j * (y j + Q.xVec j)).val =
          ∏ e : D.Wire, if e ∈ D.outputSet then
            (-1 : ℂ) ^ (w.zVec e * (c e + w.xVec e)).val else 1 := by
        rw [← prod_neg_one_pow_zmod2, ← Finset.prod_filter]
        have hf : Finset.univ.filter (fun e ↦ e ∈ D.outputSet) = Finset.univ.map D.outputs := by
          ext e; simp [mem_outputSet_iff]
        rw [hf, Finset.prod_map]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [Q, outputPauli_zVec, outputPauli_xVec, hO j]
      have hPZ : (-1 : ℂ) ^ (∑ i : Fin n, P.zVec i * x i).val =
          ∏ e : D.Wire, if e ∈ D.inputSet then
            (-1 : ℂ) ^ (w.zVec e * c e).val else 1 := by
        rw [← prod_neg_one_pow_zmod2, ← Finset.prod_filter]
        have hf : Finset.univ.filter (fun e ↦ e ∈ D.inputSet) = Finset.univ.map D.inputs := by
          ext e; simp [mem_inputSet_iff]
        rw [hf, Finset.prod_map]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [P, inputPauli_zVec, hI i]
      have hkY_prod : (-1 : ℂ) ^ kY =
          ∏ e : D.Wire,
            if w.xVec e = 1 ∧ w.zVec e = 1 ∧ e ∉ D.outputSet then (-1 : ℂ) else 1 := by
        rw [← Finset.prod_filter, Finset.prod_const]
      rw [hnodeI, hnodeZ, hQI, hPI, hQZ, hPZ, hkY_prod]
      simp only [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have hI_iff : e ∈ Set.range D.inputs ↔ e ∈ D.inputSet := by simp [mem_inputSet_iff]
      have hO_iff : e ∈ Set.range D.outputs ↔ e ∈ D.outputSet := by simp [mem_outputSet_iff]
      have hend : (D.adjNodes e).card + (if e ∈ D.inputSet then 1 else 0) +
          (if e ∈ D.outputSet then 1 else 0) = 2 := by
        have h1 : (D.adjNodes e).card = (Finset.univ.filter fun ν : D.Node ↦ D.adj ν e).card := by
          congr 1; ext ν; simp
        have h2 : (if e ∈ D.inputSet then (1 : ℕ) else 0) =
            if e ∈ Set.range D.inputs then 1 else 0 :=
          ite_congr (propext hI_iff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
        have h3 : (if e ∈ D.outputSet then (1 : ℕ) else 0) =
            if e ∈ Set.range D.outputs then 1 else 0 :=
          ite_congr (propext hO_iff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [h1, h2, h3]; exact D.wire_endpoints e
      have h14 : ((1 : ZMod 4)).val = 1 := rfl
      have h22 : ((2 : ZMod 2)).val = 0 := rfl
      by_cases heI : e ∈ D.inputSet <;> by_cases heO : e ∈ D.outputSet
      · have hdeg : (D.adjNodes e).card = 0 := by
          simp only [heI, heO, ↓reduceIte] at hend; omega
        simp only [heI, heO, hdeg, ↓reduceIte, pow_zero, one_mul, not_true_eq_false, and_false]
        rcases zmod2_cases (w.xVec e) with hx | hx <;>
          rcases zmod2_cases (w.zVec e) with hz | hz <;>
          rcases zmod2_cases (c e) with hc | hc <;>
          rw [hx, hz, hc] <;> norm_num [ZMod.val_zero, ZMod.val_one, h14, h22, Complex.I_sq]
      · have hdeg : (D.adjNodes e).card = 1 := by
          simp only [heI, heO, ↓reduceIte] at hend; omega
        simp only [heI, heO, hdeg, ↓reduceIte, pow_one, one_mul, mul_one, not_false_eq_true,
          and_true]
        rcases zmod2_cases (w.xVec e) with hx | hx <;>
          rcases zmod2_cases (w.zVec e) with hz | hz <;>
          rcases zmod2_cases (c e) with hc | hc <;>
          rw [hx, hz, hc] <;> norm_num [ZMod.val_zero, ZMod.val_one, h14, h22, Complex.I_sq]
      · have hdeg : (D.adjNodes e).card = 1 := by
          simp only [heI, heO, ↓reduceIte] at hend; omega
        simp only [heI, heO, hdeg, ↓reduceIte, pow_one, one_mul, mul_one, not_true_eq_false,
          and_false]
      · have hdeg : (D.adjNodes e).card = 2 := by
          simp only [heI, heO, ↓reduceIte] at hend; omega
        simp only [heI, heO, hdeg, ↓reduceIte, mul_one, not_false_eq_true, and_true]
        rcases zmod2_cases (w.xVec e) with hx | hx <;>
          rcases zmod2_cases (w.zVec e) with hz | hz <;>
          rcases zmod2_cases (c e) with hc | hc <;>
          rw [hx, hz, hc] <;> norm_num [ZMod.val_zero, ZMod.val_one, h14, h22, Complex.I_sq]
    have hpow2 : (-1 : ℂ) ^ kNeg * (-1 : ℂ) ^ kNeg = 1 := by rw [← mul_pow]; simp
    rw [hprodσ] at hprod_all
    calc
      ∏ ν : D.Node, D.localAmp ν c
        = ((-1 : ℂ) ^ kNeg * (-1 : ℂ) ^ kNeg) * ∏ ν : D.Node, D.localAmp ν c := by
            rw [hpow2, one_mul]
      _ = (-1 : ℂ) ^ kNeg * ((-1 : ℂ) ^ kNeg * ∏ ν : D.Node, D.localAmp ν c) := by ring
      _ = (-1 : ℂ) ^ kNeg *
            (((∏ ν : D.Node, Complex.I ^ (D.restrictToNode ν w).phase.val) *
              (∏ ν : D.Node, (-1 : ℂ) ^ (∑ e ∈ D.adjWires ν, w.zVec e * (c e + w.xVec e)).val)) *
              (∏ ν : D.Node, D.localAmp ν (c + w.xVec))) := by
            rw [hprod_all]
      _ = Cfac * ∏ ν : D.Node, D.localAmp ν (c + w.xVec) := by
            rw [hZ_phase_wire]; simp only [Cfac, pow_add]; ring
  · simp

/-- Sign-valued form of Theorem 2.4 (`thm:pauli-web-stabilisers`). -/
theorem pauliWeb_stabilizes_eval_sign (D : ZXDiagram.{u} n m) {w : PauliOp D.Wire}
    (hweb : D.IsPauliWeb w) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      D.eval = s • ((D.outputPauli w).toMatrix * D.eval * (D.inputPauli w).toMatrix) := by
  obtain ⟨k, hk⟩ := D.pauliWeb_stabilizes_eval hweb
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · refine ⟨1, .inl rfl, ?_⟩
    simpa [pow_add, ← mul_pow] using hk
  · refine ⟨-1, .inr rfl, ?_⟩
    simpa [pow_succ, pow_mul] using hk

end ZXDiagram

end Papers.arxiv_2603_09580
