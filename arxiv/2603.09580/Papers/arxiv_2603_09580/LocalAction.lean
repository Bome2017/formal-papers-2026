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

public import Papers.arxiv_2603_09580.Defs
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Pauli Action on ZX-Diagram Nodes

This module develops the local algebraic action of multi-qubit Pauli operators
(`InformationTheory.Coding.PauliOp`) on the local states `|ν⟩` and twisted local states `|ν_α⟩`
of ZX-diagram nodes, supporting both Pauli webs (`PauliWebs.lean`) and Pauli semiwebs
(`Semiwebs.lean`) from `arXiv:2603.09580`:

* Wire support predicates (`hasXSupport`, `hasZSupport`, `hasSameSupport`, `hasOppSupport`),
  local node restriction `restrictToNode`, and boundary colourings `inputPauli`, `outputPauli`.
* Explicit action of `PauliOp.toMatrix` on vectors (`pauliOp_toMatrix_mulVec`).
* Exact action of `w_ν` on `H`-gates (`isNodeEigenstate_H_iff`), `Z`-spiders
  (`mulVec_localState_Z_of_noOpp`, `mulVec_localState_Z_of_fullOpp`), and `X`-spiders
  (`mulVec_localState_X_of_noOpp`, `mulVec_localState_X_of_fullOpp`).
* Uniqueness of twist angles mod `2π` on spiders with `≥ 1` leg
  (`twistedLocalState_prop_iff_exp_eq_one`) and necessity of the **all-or-nothing** condition
  (`allOrNothing_of_twisted_eq`).
-/

public section

open Complex Finset Matrix
open InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2603_09580

universe u

/-! ### 1. Wire support predicates and `PauliOp.ofLocalFactors` projections -/

section Support

variable {ι : Type*}

/-- A Pauli operator has `X`-support at `j` iff its `X`-exponent is nonzero (`X` or `Y`). -/
def hasXSupport (w : PauliOp ι) (j : ι) : Prop :=
  w.xVec j ≠ 0

/-- A Pauli operator has `Z`-support at `j` iff its `Z`-exponent is nonzero (`Y` or `Z`). -/
def hasZSupport (w : PauliOp ι) (j : ι) : Prop :=
  w.zVec j ≠ 0

instance instDecidableHasXSupport (w : PauliOp ι) (j : ι) : Decidable (hasXSupport w j) :=
  inferInstanceAs (Decidable (w.xVec j ≠ 0))

instance instDecidableHasZSupport (w : PauliOp ι) (j : ι) : Decidable (hasZSupport w j) :=
  inferInstanceAs (Decidable (w.zVec j ≠ 0))

/-- `hasXSupport` is equivalent to `w.xVec j ≠ 0`. -/
theorem hasXSupport_iff_ne_zero (w : PauliOp ι) (j : ι) :
    hasXSupport w j ↔ w.xVec j ≠ 0 :=
  Iff.rfl

/-- `hasZSupport` is equivalent to `w.zVec j ≠ 0`. -/
theorem hasZSupport_iff_ne_zero (w : PauliOp ι) (j : ι) :
    hasZSupport w j ↔ w.zVec j ≠ 0 :=
  Iff.rfl

/-- `hasXSupport` is equivalent to `w.xVec j = 1`. -/
theorem hasXSupport_iff_eq_one (w : PauliOp ι) (j : ι) :
    hasXSupport w j ↔ w.xVec j = 1 :=
  (by decide : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1) (w.xVec j)

/-- `hasZSupport` is equivalent to `w.zVec j = 1`. -/
theorem hasZSupport_iff_eq_one (w : PauliOp ι) (j : ι) :
    hasZSupport w j ↔ w.zVec j = 1 :=
  (by decide : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1) (w.zVec j)

/-- Phase projection of `PauliOp.ofLocalFactors`. -/
@[simp]
theorem ofLocalFactors_phase [Fintype ι] (α : ZMod 4) (f : ι → ZMod 2 × ZMod 2) :
    (PauliOp.ofLocalFactors α f).phase =
      α + ∑ q : ι, (((f q).1 * (f q).2).val : ZMod 4) := by
  rw [PauliOp.ofLocalFactors_def]

/-- `X`-vector projection of `PauliOp.ofLocalFactors`. -/
@[simp]
theorem ofLocalFactors_xVec [Fintype ι] (α : ZMod 4) (f : ι → ZMod 2 × ZMod 2) (q : ι) :
    (PauliOp.ofLocalFactors α f).xVec q = (f q).1 := by
  rw [PauliOp.ofLocalFactors_def]

/-- `Z`-vector projection of `PauliOp.ofLocalFactors`. -/
@[simp]
theorem ofLocalFactors_zVec [Fintype ι] (α : ZMod 4) (f : ι → ZMod 2 × ZMod 2) (q : ι) :
    (PauliOp.ofLocalFactors α f).zVec q = (f q).2 := by
  rw [PauliOp.ofLocalFactors_def]

end Support

/-! ### 2. `ZMod 2` / `ZMod 4` algebraic helpers -/

/-- Exhaustive case split on `ZMod 2`. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- Characteristic-2 self-cancellation `a + a = 0`. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

/-- Multiplicativity of `(-1)^a` on `ZMod 2`. -/
theorem neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have h2 : ((1 : ZMod 2) + 1).val = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · norm_num [ZMod.val_zero]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · rw [h2]; norm_num [ZMod.val_one]

/-- Equality of `(-1)^a.val` and `(-1)^b.val` in `ℂ` is equivalent to `a = b` in `ZMod 2`. -/
theorem neg_one_pow_zmod2_eq_iff (a b : ZMod 2) :
    (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val ↔ a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    norm_num [ZMod.val_zero, ZMod.val_one]

/-- Product of `(-1)^(f a)` equals `(-1)^(∑ f a)`. -/
theorem prod_neg_one_pow_zmod2 {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod2_add, ih]

/-- Parity of the number of nonzero entries of `f : α → ZMod 2` equals `∑ f = 0`. -/
theorem card_filter_ne_zero_even_iff {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    Even (s.filter fun a ↦ f a ≠ 0).card ↔ ∑ a ∈ s, f a = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.filter_insert]
    rcases zmod2_cases (f a) with hfa | hfa
    · simp only [hfa, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact ih
    · have hne : f a ≠ 0 := by rw [hfa]; decide
      have hnotmem : a ∉ t.filter (fun x ↦ f x ≠ 0) := fun h ↦ hat (Finset.mem_filter.mp h).1
      rw [ite_eq_left hne, Finset.card_insert_of_notMem hnotmem, Nat.even_add_one, ih, hfa]
      rcases zmod2_cases (∑ x ∈ t, f x) with hs | hs
      · rw [hs]; constructor <;> intro h <;> exact (by revert h; decide)
      · rw [hs]; constructor <;> intro h <;> exact (by revert h; decide)

/-- Additivity of `I ^ a.val` on `ZMod 4`. -/
theorem I_pow_zmod4_add (a b : ZMod 4) :
    (Complex.I : ℂ) ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  have hmod : ∀ k : ℕ, (Complex.I : ℂ) ^ k = Complex.I ^ (k % 4) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [← pow_add, hmod (a + b).val, hmod (a.val + b.val)]
  congr 1; revert a b; decide

/-- Product of `I ^ (f a).val` equals `I ^ (∑ f a).val`. -/
theorem prod_I_pow_zmod4 {α : Type*} (s : Finset α) (f : α → ZMod 4) :
    (∏ a ∈ s, (Complex.I : ℂ) ^ (f a).val) = Complex.I ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, I_pow_zmod4_add, ih]

/-- Action of `P.toMatrix` on a vector `ψ : (ι → ZMod 2) → ℂ`. -/
theorem pauliOp_toMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PauliOp ι) (ψ : (ι → ZMod 2) → ℂ) (u : ι → ZMod 2) :
    (P.toMatrix *ᵥ ψ) u =
      (Complex.I ^ P.phase.val) *
        ((-1 : ℂ) ^ (∑ q : ι, P.zVec q * (u q + P.xVec q)).val) *
        ψ (u + P.xVec) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_single (u + P.xVec)]
  · have hu : u = u + P.xVec + P.xVec := by
      funext q; simp [add_assoc, zmod2_add_self]
    rw [PauliOp.toMatrix_apply, ite_eq_left hu, prod_neg_one_pow_zmod2]
    have hsum : (∑ q : ι, P.zVec q * (u + P.xVec) q) = ∑ q : ι, P.zVec q * (u q + P.xVec q) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum]
  · intro v hne
    have hu : u ≠ v + P.xVec := by
      intro h
      apply hne
      funext q
      have hq : u q = v q + P.xVec q := congrFun h q
      calc
        v q = v q + (P.xVec q + P.xVec q) := by rw [zmod2_add_self, add_zero]
        _ = (v q + P.xVec q) + P.xVec q := (add_assoc _ _ _).symm
        _ = u q + P.xVec q := by rw [← hq]
    simp [PauliOp.toMatrix_apply, hu]

private lemma character_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2) :
    (∑ b : ι → ZMod 2, (-1 : ℂ) ^ (∑ q : ι, a q * b q).val) =
      if a = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (ha h).elim)]
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp ha
    have hq₀1 : a q₀ = 1 := (zmod2_cases (a q₀)).resolve_left hq₀
    let e : ι → ZMod 2 := Function.update 0 q₀ 1
    set S : ℂ := ∑ b : ι → ZMod 2, (-1 : ℂ) ^ (∑ q : ι, a q * b q).val
    have hshift : S = -S := by
      symm
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.addRight e) _ _ fun b ↦ ?_
      have hsum : (∑ q : ι, a q * (b + e) q) = (∑ q : ι, a q * b q) + 1 := by
        simp_rw [Pi.add_apply, mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Fintype.sum_eq_single q₀]
        · simp [e, hq₀1]
        · intro q hne; simp [e, hne]
      change -((-1 : ℂ) ^ (∑ q, a q * b q).val) = (-1 : ℂ) ^ (∑ q, a q * (b + e) q).val
      rw [hsum, neg_one_pow_zmod2_add, ZMod.val_one, pow_one, mul_neg_one]
    linear_combination (1 / 2 : ℂ) * hshift

private lemma character_two_eq_coeff {ι : Type*} [Fintype ι]
    (a₁ a₂ b₁ b₂ : ι → ZMod 2) (c₁ c₂ d₁ d₂ : ℂ)
    (heq : ∀ x : ι → ZMod 2,
      c₁ * (-1 : ℂ) ^ (∑ q, a₁ q * x q).val + c₂ * (-1 : ℂ) ^ (∑ q, a₂ q * x q).val =
        d₁ * (-1 : ℂ) ^ (∑ q, b₁ q * x q).val + d₂ * (-1 : ℂ) ^ (∑ q, b₂ q * x q).val)
    (u : ι → ZMod 2) :
    (if a₁ = u then c₁ else 0) + (if a₂ = u then c₂ else 0) =
      (if b₁ = u then d₁ else 0) + (if b₂ = u then d₂ else 0) := by
  classical
  have h2ne : ((2 ^ Fintype.card ι : ℂ)) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hinner : ∀ v : ι → ZMod 2,
      (∑ x : ι → ZMod 2, (-1 : ℂ) ^ (∑ q, v q * x q).val * (-1 : ℂ) ^ (∑ q, u q * x q).val) =
        if v = u then (2 ^ Fintype.card ι : ℂ) else 0 := fun v ↦ by
    have hcomb : ∀ x : ι → ZMod 2,
        (-1 : ℂ) ^ (∑ q, v q * x q).val * (-1 : ℂ) ^ (∑ q, u q * x q).val =
          (-1 : ℂ) ^ (∑ q, (v + u) q * x q).val := fun x ↦ by
      rw [← neg_one_pow_zmod2_add, ← Finset.sum_add_distrib]
      congr 2; refine Finset.sum_congr rfl fun q _ ↦ by simp [add_mul]
    simp_rw [hcomb]
    rw [character_sum_eq (v + u)]
    have hvu : v + u = 0 ↔ v = u := by
      constructor
      · intro h; funext q
        have hq : v q + u q = 0 := congrFun h q
        calc
          v q = v q + (u q + u q) := by rw [zmod2_add_self, add_zero]
          _ = (v q + u q) + u q := (add_assoc _ _ _).symm
          _ = u q := by rw [hq, zero_add]
      · rintro rfl; funext q; exact zmod2_add_self _
    exact ite_congr (propext hvu) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hsum :
      (∑ x : ι → ZMod 2,
          (c₁ * (-1 : ℂ) ^ (∑ q, a₁ q * x q).val + c₂ * (-1 : ℂ) ^ (∑ q, a₂ q * x q).val) *
            (-1 : ℂ) ^ (∑ q, u q * x q).val) =
        ∑ x : ι → ZMod 2,
          (d₁ * (-1 : ℂ) ^ (∑ q, b₁ q * x q).val + d₂ * (-1 : ℂ) ^ (∑ q, b₂ q * x q).val) *
            (-1 : ℂ) ^ (∑ q, u q * x q).val :=
    Finset.sum_congr rfl fun x _ ↦ by rw [heq x]
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hinner] at hsum
  have hfac :
      ((if a₁ = u then c₁ else 0) + (if a₂ = u then c₂ else 0)) * (2 ^ Fintype.card ι : ℂ) =
        ((if b₁ = u then d₁ else 0) + (if b₂ = u then d₂ else 0)) * (2 ^ Fintype.card ι : ℂ) := by
    convert hsum using 1 <;> split_ifs <;> ring
  exact mul_right_cancel₀ h2ne hfac

/-! ### 3. Node restrictions, boundary colourings, and local spider/H-gate action -/

namespace ZXDiagram

variable {n m : ℕ}

/-- Same-type support at spider `ν`: `Z`-support for `Z`-spiders, `X`-support for `X`-spiders. -/
def hasSameSupport (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire) (e : D.Wire) : Prop :=
  match D.nodeType ν with
  | .Z => hasZSupport w e
  | .X => hasXSupport w e
  | .H => False

/-- Opposite-type support at spider `ν`: `X`-support for `Z`-spiders, `Z`-support for
`X`-spiders. -/
def hasOppSupport (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire) (e : D.Wire) : Prop :=
  match D.nodeType ν with
  | .Z => hasXSupport w e
  | .X => hasZSupport w e
  | .H => False

/-- Same-type support at a `Z`-spider is `Z`-support. -/
@[simp]
theorem hasSameSupport_Z (D : ZXDiagram.{u} n m) {ν : D.Node} (hZ : D.nodeType ν = .Z)
    (w : PauliOp D.Wire) (e : D.Wire) :
    D.hasSameSupport ν w e ↔ hasZSupport w e := by
  simp [hasSameSupport, hZ]

/-- Same-type support at an `X`-spider is `X`-support. -/
@[simp]
theorem hasSameSupport_X (D : ZXDiagram.{u} n m) {ν : D.Node} (hX : D.nodeType ν = .X)
    (w : PauliOp D.Wire) (e : D.Wire) :
    D.hasSameSupport ν w e ↔ hasXSupport w e := by
  simp [hasSameSupport, hX]

/-- Opposite-type support at a `Z`-spider is `X`-support. -/
@[simp]
theorem hasOppSupport_Z (D : ZXDiagram.{u} n m) {ν : D.Node} (hZ : D.nodeType ν = .Z)
    (w : PauliOp D.Wire) (e : D.Wire) :
    D.hasOppSupport ν w e ↔ hasXSupport w e := by
  simp [hasOppSupport, hZ]

/-- Opposite-type support at an `X`-spider is `Z`-support. -/
@[simp]
theorem hasOppSupport_X (D : ZXDiagram.{u} n m) {ν : D.Node} (hX : D.nodeType ν = .X)
    (w : PauliOp D.Wire) (e : D.Wire) :
    D.hasOppSupport ν w e ↔ hasZSupport w e := by
  simp [hasOppSupport, hX]

/-- Same-type support at an `H`-gate is `False`. -/
@[simp]
theorem hasSameSupport_H (D : ZXDiagram.{u} n m) {ν : D.Node} (hH : D.nodeType ν = .H)
    (w : PauliOp D.Wire) (e : D.Wire) :
    D.hasSameSupport ν w e ↔ False := by
  simp [hasSameSupport, hH]

/-- Opposite-type support at an `H`-gate is `False`. -/
@[simp]
theorem hasOppSupport_H (D : ZXDiagram.{u} n m) {ν : D.Node} (hH : D.nodeType ν = .H)
    (w : PauliOp D.Wire) (e : D.Wire) :
    D.hasOppSupport ν w e ↔ False := by
  simp [hasOppSupport, hH]

instance instDecidableHasSameSupport (D : ZXDiagram.{u} n m) (ν : D.Node)
    (w : PauliOp D.Wire) (e : D.Wire) : Decidable (D.hasSameSupport ν w e) := by
  cases h : D.nodeType ν with
  | Z => exact decidable_of_iff (hasZSupport w e) (D.hasSameSupport_Z h w e).symm
  | X => exact decidable_of_iff (hasXSupport w e) (D.hasSameSupport_X h w e).symm
  | H => exact decidable_of_iff False (by simp [hasSameSupport, h])

instance instDecidableHasOppSupport (D : ZXDiagram.{u} n m) (ν : D.Node)
    (w : PauliOp D.Wire) (e : D.Wire) : Decidable (D.hasOppSupport ν w e) := by
  cases h : D.nodeType ν with
  | Z => exact decidable_of_iff (hasXSupport w e) (D.hasOppSupport_Z h w e).symm
  | X => exact decidable_of_iff (hasZSupport w e) (D.hasOppSupport_X h w e).symm
  | H => exact decidable_of_iff False (by simp [hasOppSupport, h])

/-- Hermitian involutive restriction `w_ν` of `w` to the wires adjacent to `ν`. -/
def restrictToNode (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire) :
    PauliOp {e : D.Wire // e ∈ D.adjWires ν} :=
  PauliOp.ofLocalFactors 0 (fun e ↦ w.symplecticVec e.1)

/-- Phase of `D.restrictToNode ν w`. -/
@[simp]
theorem restrictToNode_phase (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire) :
    (D.restrictToNode ν w).phase =
      ∑ e : {e : D.Wire // e ∈ D.adjWires ν}, ((w.xVec e.1 * w.zVec e.1).val : ZMod 4) := by
  simp [restrictToNode]

/-- `X`-vector of `D.restrictToNode ν w`. -/
@[simp]
theorem restrictToNode_xVec (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire)
    (e : {e : D.Wire // e ∈ D.adjWires ν}) :
    (D.restrictToNode ν w).xVec e = w.xVec e.1 := by
  simp [restrictToNode]

/-- `Z`-vector of `D.restrictToNode ν w`. -/
@[simp]
theorem restrictToNode_zVec (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire)
    (e : {e : D.Wire // e ∈ D.adjWires ν}) :
    (D.restrictToNode ν w).zVec e = w.zVec e.1 := by
  simp [restrictToNode]

/-- `D.restrictToNode ν w` is an involution. -/
@[simp]
theorem restrictToNode_mul_self (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire) :
    D.restrictToNode ν w * D.restrictToNode ν w = 1 :=
  PauliOp.ofLocalFactors_zero_mul_self _

/-- Hermitian involutive restriction of `w` to the input wires of `D`. -/
def inputPauli (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : PauliOp (Fin n) :=
  PauliOp.ofLocalFactors 0 (fun i ↦ w.symplecticVec (D.inputs i))

/-- Phase of `D.inputPauli w`. -/
@[simp]
theorem inputPauli_phase (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    (D.inputPauli w).phase =
      ∑ i : Fin n, ((w.xVec (D.inputs i) * w.zVec (D.inputs i)).val : ZMod 4) := by
  simp [inputPauli]

/-- `X`-vector of `D.inputPauli w`. -/
@[simp]
theorem inputPauli_xVec (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) (i : Fin n) :
    (D.inputPauli w).xVec i = w.xVec (D.inputs i) := by
  simp [inputPauli]

/-- `Z`-vector of `D.inputPauli w`. -/
@[simp]
theorem inputPauli_zVec (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) (i : Fin n) :
    (D.inputPauli w).zVec i = w.zVec (D.inputs i) := by
  simp [inputPauli]

/-- Hermitian involutive restriction of `w` to the output wires of `D`. -/
def outputPauli (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : PauliOp (Fin m) :=
  PauliOp.ofLocalFactors 0 (fun j ↦ w.symplecticVec (D.outputs j))

/-- Phase of `D.outputPauli w`. -/
@[simp]
theorem outputPauli_phase (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    (D.outputPauli w).phase =
      ∑ j : Fin m, ((w.xVec (D.outputs j) * w.zVec (D.outputs j)).val : ZMod 4) := by
  simp [outputPauli]

/-- `X`-vector of `D.outputPauli w`. -/
@[simp]
theorem outputPauli_xVec (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) (j : Fin m) :
    (D.outputPauli w).xVec j = w.xVec (D.outputs j) := by
  simp [outputPauli]

/-- `Z`-vector of `D.outputPauli w`. -/
@[simp]
theorem outputPauli_zVec (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) (j : Fin m) :
    (D.outputPauli w).zVec j = w.zVec (D.outputs j) := by
  simp [outputPauli]

/-- Combined boundary symplectic vector on `Fin n ⊕ Fin m`. -/
def boundarySymplectic (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    (Fin n ⊕ Fin m) → ZMod 2 × ZMod 2 :=
  Sum.elim (fun i ↦ w.symplecticVec (D.inputs i)) (fun j ↦ w.symplecticVec (D.outputs j))

/-- Input coordinate of `D.boundarySymplectic w`. -/
@[simp]
theorem boundarySymplectic_inl (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) (i : Fin n) :
    D.boundarySymplectic w (.inl i) = w.symplecticVec (D.inputs i) := by
  rfl

/-- Output coordinate of `D.boundarySymplectic w`. -/
@[simp]
theorem boundarySymplectic_inr (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) (j : Fin m) :
    D.boundarySymplectic w (.inr j) = w.symplecticVec (D.outputs j) := by
  rfl

/-- `D.inputPauli w` equals `PauliOp.ofLocalFactors 0` of the input boundary coordinates. -/
theorem inputPauli_eq_ofLocalFactors_boundary (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.inputPauli w = PauliOp.ofLocalFactors 0 (fun i ↦ D.boundarySymplectic w (.inl i)) := by
  rfl

/-- `D.outputPauli w` equals `PauliOp.ofLocalFactors 0` of the output boundary coordinates. -/
theorem outputPauli_eq_ofLocalFactors_boundary (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.outputPauli w = PauliOp.ofLocalFactors 0 (fun j ↦ D.boundarySymplectic w (.inr j)) := by
  rfl

/-- A Pauli operator has no support on any input wire of `D`. -/
def noInputSupport (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : Prop :=
  ∀ i : Fin n, w.symplecticVec (D.inputs i) = 0

/-- Characterization of `noInputSupport`. -/
theorem noInputSupport_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.noInputSupport w ↔ ∀ i : Fin n, w.symplecticVec (D.inputs i) = 0 :=
  Iff.rfl

/-- A Pauli operator has no support on any output wire of `D`. -/
def noOutputSupport (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) : Prop :=
  ∀ j : Fin m, w.symplecticVec (D.outputs j) = 0

/-- Characterization of `noOutputSupport`. -/
theorem noOutputSupport_iff (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.noOutputSupport w ↔ ∀ j : Fin m, w.symplecticVec (D.outputs j) = 0 :=
  Iff.rfl

/-- A Pauli operator restricts to `Z_i` on the input wires of `D`. -/
def isInputZ (D : ZXDiagram.{u} n m) (i : Fin n) (w : PauliOp D.Wire) : Prop :=
  ∀ i' : Fin n, w.symplecticVec (D.inputs i') = if i' = i then (0, 1) else (0, 0)

/-- Characterization of `isInputZ`. -/
theorem isInputZ_iff (D : ZXDiagram.{u} n m) (i : Fin n) (w : PauliOp D.Wire) :
    D.isInputZ i w ↔
      ∀ i' : Fin n, w.symplecticVec (D.inputs i') = if i' = i then (0, 1) else (0, 0) :=
  Iff.rfl

/-- A Pauli operator restricts to `X_i` on the input wires of `D`. -/
def isInputX (D : ZXDiagram.{u} n m) (i : Fin n) (w : PauliOp D.Wire) : Prop :=
  ∀ i' : Fin n, w.symplecticVec (D.inputs i') = if i' = i then (1, 0) else (0, 0)

/-- Characterization of `isInputX`. -/
theorem isInputX_iff (D : ZXDiagram.{u} n m) (i : Fin n) (w : PauliOp D.Wire) :
    D.isInputX i w ↔
      ∀ i' : Fin n, w.symplecticVec (D.inputs i') = if i' = i then (1, 0) else (0, 0) :=
  Iff.rfl

/-- Product preserves `noInputSupport`. -/
theorem noInputSupport_mul {D : ZXDiagram.{u} n m} {w₁ w₂ : PauliOp D.Wire}
    (h₁ : D.noInputSupport w₁) (h₂ : D.noInputSupport w₂) :
    D.noInputSupport (w₁ * w₂) := fun i ↦ by
  rw [PauliOp.symplecticVec_mul, Pi.add_apply, h₁ i, h₂ i, add_zero]

/-- Multiplying an `isInputZ i` operator by a `noInputSupport` operator preserves `isInputZ i`. -/
theorem isInputZ_mul_of_noInputSupport {D : ZXDiagram.{u} n m} {i : Fin n}
    {w₁ w₂ : PauliOp D.Wire} (h₁ : D.isInputZ i w₁) (h₂ : D.noInputSupport w₂) :
    D.isInputZ i (w₁ * w₂) := fun i' ↦ by
  rw [PauliOp.symplecticVec_mul, Pi.add_apply, h₁ i', h₂ i', add_zero]

/-- Multiplying an `isInputX i` operator by a `noInputSupport` operator preserves `isInputX i`. -/
theorem isInputX_mul_of_noInputSupport {D : ZXDiagram.{u} n m} {i : Fin n}
    {w₁ w₂ : PauliOp D.Wire} (h₁ : D.isInputX i w₁) (h₂ : D.noInputSupport w₂) :
    D.isInputX i (w₁ * w₂) := fun i' ↦ by
  rw [PauliOp.symplecticVec_mul, Pi.add_apply, h₁ i', h₂ i', add_zero]

/-- Node eigenstate condition: `|ν⟩` is an eigenstate of `w_ν` with eigenvalue `±1`. -/
def IsNodeEigenstate (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire) : Prop :=
  ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
    (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν = σ • D.localState ν

/-- Unfolding characterization of `IsNodeEigenstate`. -/
theorem isNodeEigenstate_iff (D : ZXDiagram.{u} n m) (ν : D.Node) (w : PauliOp D.Wire) :
    D.IsNodeEigenstate ν w ↔
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν = σ • D.localState ν :=
  Iff.rfl

/-- `IsNodeEigenstate D ν w` is equivalent to `|ν⟩` being a `c`-eigenstate for some `c ≠ 0`. -/
theorem isNodeEigenstate_iff_exists_ne_zero (D : ZXDiagram.{u} n m) (ν : D.Node)
    (w : PauliOp D.Wire) :
    D.IsNodeEigenstate ν w ↔
      ∃ c : ℂ, c ≠ 0 ∧ (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν = c • D.localState ν := by
  constructor
  · rintro ⟨σ, hσ | hσ, heq⟩
    · exact ⟨1, one_ne_zero, hσ ▸ heq⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, hσ ▸ heq⟩
  · rintro ⟨c, hc, heq⟩
    by_cases h0 : D.localState ν = 0
    · exact ⟨1, .inl rfl, by simp [h0]⟩
    · have hsq : (D.restrictToNode ν w).toMatrix * (D.restrictToNode ν w).toMatrix = 1 := by
        rw [← PauliOp.toMatrix_mul, restrictToNode_mul_self, PauliOp.toMatrix_one]
      have h2 : (c * c) • D.localState ν = D.localState ν := by
        calc
          (c * c) • D.localState ν = c • (c • D.localState ν) := by rw [mul_smul]
          _ = c • ((D.restrictToNode ν w).toMatrix *ᵥ D.localState ν) := by rw [heq]
          _ = (D.restrictToNode ν w).toMatrix *ᵥ (c • D.localState ν) := by rw [Matrix.mulVec_smul]
          _ = (D.restrictToNode ν w).toMatrix *ᵥ
                ((D.restrictToNode ν w).toMatrix *ᵥ D.localState ν) := by rw [heq]
          _ = ((D.restrictToNode ν w).toMatrix * (D.restrictToNode ν w).toMatrix) *ᵥ
                D.localState ν := by rw [Matrix.mulVec_mulVec]
          _ = D.localState ν := by rw [hsq, Matrix.one_mulVec]
      obtain ⟨b, hb⟩ := Function.ne_iff.mp h0
      have hb' := congrFun h2 b
      simp only [Pi.smul_apply, smul_eq_mul] at hb'
      have hc2 : c * c = 1 := mul_right_cancel₀ hb (by simpa [one_mul] using hb')
      have hpm : c = 1 ∨ c = -1 := by
        have hf : (c - 1) * (c + 1) = 0 := by linear_combination hc2
        rcases mul_eq_zero.mp hf with h1 | h2
        · exact .inl (sub_eq_zero.mp h1)
        · exact .inr (eq_neg_of_add_eq_zero_left h2)
      exact ⟨c, hpm, heq⟩

/-- Local eigenstate characterization at an `H`-gate: `|h⟩` is an eigenstate of `w_h` iff
`w` satisfies the **H** condition at `h` (in which case the eigenvalue is `+1`). -/
theorem isNodeEigenstate_H_iff (D : ZXDiagram.{u} n m) {h : D.Node} (hh : D.IsHGate h)
    {w₁ w₂ : D.Wire} (hne : w₁ ≠ w₂) (hpair : D.adjWires h = {w₁, w₂}) (w : PauliOp D.Wire) :
    D.IsNodeEigenstate h w ↔ w.xVec w₁ = w.zVec w₂ ∧ w.zVec w₁ = w.xVec w₂ := by
  have hh' : D.nodeType h = .H := (D.isHGate_iff h).mp hh
  let e₁ : {e : D.Wire // e ∈ D.adjWires h} := ⟨w₁, by rw [hpair]; simp⟩
  let e₂ : {e : D.Wire // e ∈ D.adjWires h} := ⟨w₂, by rw [hpair]; simp⟩
  have hene : e₁ ≠ e₂ := fun h' ↦ hne (congrArg Subtype.val h')
  have huniv : (Finset.univ : Finset {e : D.Wire // e ∈ D.adjWires h}) = {e₁, e₂} := by
    ext ⟨e, he⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, e₁, e₂]
    simpa [hpair] using he
  have hstate : ∀ b : {e : D.Wire // e ∈ D.adjWires h} → ZMod 2,
      D.localState h b = ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (b e₁ * b e₂).val := fun b ↦ by
    rw [D.localState_H_apply hh' b, huniv, Finset.prod_pair hene]
  have hPphase : (D.restrictToNode h w).phase =
      ((w.xVec w₁ * w.zVec w₁).val : ZMod 4) + ((w.xVec w₂ * w.zVec w₂).val : ZMod 4) := by
    rw [restrictToNode_phase, huniv, Finset.sum_pair hene]
  have hmul : ∀ b : {e : D.Wire // e ∈ D.adjWires h} → ZMod 2,
      ((D.restrictToNode h w).toMatrix *ᵥ D.localState h) b =
        (Complex.I ^ ((w.xVec w₁ * w.zVec w₁).val : ZMod 4).val *
          Complex.I ^ ((w.xVec w₂ * w.zVec w₂).val : ZMod 4).val) *
        (-1 : ℂ) ^ (w.zVec w₁ * (b e₁ + w.xVec w₁) + w.zVec w₂ * (b e₂ + w.xVec w₂) +
          (b e₁ + w.xVec w₁) * (b e₂ + w.xVec w₂)).val *
        ((Real.sqrt 2 : ℂ)⁻¹) := fun b ↦ by
    rw [pauliOp_toMatrix_mulVec, hPphase, I_pow_zmod4_add, hstate]
    have hsum : (∑ q : {e : D.Wire // e ∈ D.adjWires h},
        (D.restrictToNode h w).zVec q * (b q + (D.restrictToNode h w).xVec q)) =
        w.zVec w₁ * (b e₁ + w.xVec w₁) + w.zVec w₂ * (b e₂ + w.xVec w₂) := by
      rw [huniv, Finset.sum_pair hene, restrictToNode_zVec, restrictToNode_xVec,
        restrictToNode_zVec, restrictToNode_xVec]
    have hadd : (b + (D.restrictToNode h w).xVec) e₁ * (b + (D.restrictToNode h w).xVec) e₂ =
        (b e₁ + w.xVec w₁) * (b e₂ + w.xVec w₂) := by
      simp only [Pi.add_apply, restrictToNode_xVec]; rfl
    rw [hsum, hadd]
    have hcomb :
        (-1 : ℂ) ^ (w.zVec w₁ * (b e₁ + w.xVec w₁) + w.zVec w₂ * (b e₂ + w.xVec w₂)).val *
          (-1 : ℂ) ^ ((b e₁ + w.xVec w₁) * (b e₂ + w.xVec w₂)).val =
        (-1 : ℂ) ^ (w.zVec w₁ * (b e₁ + w.xVec w₁) + w.zVec w₂ * (b e₂ + w.xVec w₂) +
          (b e₁ + w.xVec w₁) * (b e₂ + w.xVec w₂)).val :=
      (neg_one_pow_zmod2_add _ _).symm
    calc
      Complex.I ^ ((w.xVec w₁ * w.zVec w₁).val : ZMod 4).val *
          Complex.I ^ ((w.xVec w₂ * w.zVec w₂).val : ZMod 4).val *
        (-1 : ℂ) ^ (w.zVec w₁ * (b e₁ + w.xVec w₁) + w.zVec w₂ * (b e₂ + w.xVec w₂)).val *
        ((↑√2)⁻¹ * (-1 : ℂ) ^ ((b e₁ + w.xVec w₁) * (b e₂ + w.xVec w₂)).val)
        = Complex.I ^ ((w.xVec w₁ * w.zVec w₁).val : ZMod 4).val *
            Complex.I ^ ((w.xVec w₂ * w.zVec w₂).val : ZMod 4).val *
            ((-1 : ℂ) ^ (w.zVec w₁ * (b e₁ + w.xVec w₁) + w.zVec w₂ * (b e₂ + w.xVec w₂)).val *
              (-1 : ℂ) ^ ((b e₁ + w.xVec w₁) * (b e₂ + w.xVec w₂)).val) * (↑√2)⁻¹ := by ring
      _ = _ := by rw [hcomb]
  have hsqrt_ne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by simp
  constructor
  · rintro ⟨σ, _, heq⟩
    have hval : ∀ x y : ZMod 2,
        (Complex.I ^ ((w.xVec w₁ * w.zVec w₁).val : ZMod 4).val *
          Complex.I ^ ((w.xVec w₂ * w.zVec w₂).val : ZMod 4).val) *
        (-1 : ℂ) ^ (w.zVec w₁ * (x + w.xVec w₁) + w.zVec w₂ * (y + w.xVec w₂) +
          (x + w.xVec w₁) * (y + w.xVec w₂)).val =
        σ * (-1 : ℂ) ^ (x * y).val := fun x y ↦ by
      let b : {e : D.Wire // e ∈ D.adjWires h} → ZMod 2 := fun e ↦ if e = e₁ then x else y
      have hb := congrFun heq b
      rw [hmul b, Pi.smul_apply, smul_eq_mul, hstate b] at hb
      have hb1 : b e₁ = x := by simp [b]
      have hb2 : b e₂ = y := by simp [b, hene.symm]
      rw [hb1, hb2] at hb
      apply mul_right_cancel₀ hsqrt_ne
      linear_combination hb
    have h00 := hval 0 0
    have h10 := hval 1 0
    have h01 := hval 0 1
    have hI_ne : (Complex.I ^ ((w.xVec w₁ * w.zVec w₁).val : ZMod 4).val *
        Complex.I ^ ((w.xVec w₂ * w.zVec w₂).val : ZMod 4).val) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ Complex.I_ne_zero)
    have hratio1 :
        w.zVec w₁ * (1 + w.xVec w₁) + w.zVec w₂ * (0 + w.xVec w₂) +
          (1 + w.xVec w₁) * (0 + w.xVec w₂) =
        w.zVec w₁ * (0 + w.xVec w₁) + w.zVec w₂ * (0 + w.xVec w₂) +
          (0 + w.xVec w₁) * (0 + w.xVec w₂) := by
      rw [← neg_one_pow_zmod2_eq_iff]
      apply mul_left_cancel₀ hI_ne; rw [h10, h00]; simp
    have hratio2 :
        w.zVec w₁ * (0 + w.xVec w₁) + w.zVec w₂ * (1 + w.xVec w₂) +
          (0 + w.xVec w₁) * (1 + w.xVec w₂) =
        w.zVec w₁ * (0 + w.xVec w₁) + w.zVec w₂ * (0 + w.xVec w₂) +
          (0 + w.xVec w₁) * (0 + w.xVec w₂) := by
      rw [← neg_one_pow_zmod2_eq_iff]
      apply mul_left_cancel₀ hI_ne; rw [h01, h00]; simp
    revert hratio1 hratio2
    generalize w.xVec w₁ = x1; generalize w.zVec w₁ = z1
    generalize w.xVec w₂ = x2; generalize w.zVec w₂ = z2
    revert x1 z1 x2 z2; decide
  · rintro ⟨h1, h2⟩
    refine ⟨1, .inl rfl, funext fun b ↦ ?_⟩
    rw [hmul b, one_smul, hstate b]
    have hfactor :
        (Complex.I ^ ((w.xVec w₁ * w.zVec w₁).val : ZMod 4).val *
          Complex.I ^ ((w.xVec w₂ * w.zVec w₂).val : ZMod 4).val) *
        (-1 : ℂ) ^ (w.zVec w₁ * (b e₁ + w.xVec w₁) + w.zVec w₂ * (b e₂ + w.xVec w₂) +
          (b e₁ + w.xVec w₁) * (b e₂ + w.xVec w₂)).val =
        (-1 : ℂ) ^ (b e₁ * b e₂).val := by
      rw [h1, h2]
      have hphase : ∀ x z : ZMod 2,
          (Complex.I ^ ((z * x).val : ZMod 4).val * Complex.I ^ ((x * z).val : ZMod 4).val) =
            (-1 : ℂ) ^ (x * z).val := fun x z ↦ by
        have h14 : ((1 : ZMod 4)).val = 1 := rfl
        rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
          norm_num [ZMod.val_zero, ZMod.val_one, h14, Complex.I_sq]
      rw [hphase, ← neg_one_pow_zmod2_add]
      congr 2
      generalize w.xVec w₂ = x2; generalize w.zVec w₂ = z2
      generalize b e₁ = b1; generalize b e₂ = b2
      revert x2 z2 b1 b2; decide
    rw [hfactor, mul_comm]

/-- Action of `w_ν` on a `Z`-spider when opposite-type (`X`) support is empty. -/
theorem mulVec_localState_Z_of_noOpp (D : ZXDiagram.{u} n m) {ν : D.Node}
    (hZ : D.nodeType ν = .Z) {w : PauliOp D.Wire}
    (hnoX : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e) :
    (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν =
      D.twistedLocalState ν
        (if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) := by
  have hx0 : ∀ e : {e : D.Wire // e ∈ D.adjWires ν}, w.xVec e.1 = 0 := fun e ↦ by
    have h := hnoX e.1 e.2
    rw [D.hasOppSupport_Z hZ] at h
    simpa [hasXSupport] using h
  have hph : (D.restrictToNode ν w).phase = 0 := by
    rw [restrictToNode_phase]
    exact Finset.sum_eq_zero fun e _ ↦ by simp [hx0 e]
  have heven : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
      ∑ e : {e : D.Wire // e ∈ D.adjWires ν}, w.zVec e.1 = 0 := by
    have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
        (D.adjWires ν).filter (fun e ↦ w.zVec e ≠ 0) := by
      ext e; simp [D.hasSameSupport_Z hZ, hasZSupport]
    rw [hf, card_filter_ne_zero_even_iff, ← Finset.sum_coe_sort (D.adjWires ν) w.zVec]
  ext b
  rw [pauliOp_toMatrix_mulVec, hph, ZMod.val_zero, pow_zero, one_mul]
  have hbx : b + (D.restrictToNode ν w).xVec = b := by
    funext e; simp [restrictToNode_xVec, hx0 e]
  rw [hbx, D.localState_Z hZ, D.twistedLocalState_Z hZ]
  by_cases h0 : ∀ e : {e : D.Wire // e ∈ D.adjWires ν}, b e = 0
  · have hsum0 : (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
        (D.restrictToNode ν w).zVec q * (b q + (D.restrictToNode ν w).xVec q)) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by simp [restrictToNode_xVec, hx0 q, h0 q]
    rw [hsum0, ZMod.val_zero, pow_zero, one_mul]
    by_cases h1 : ∀ e : {e : D.Wire // e ∈ D.adjWires ν}, b e = 1
    · have hEmpty : IsEmpty {e : D.Wire // e ∈ D.adjWires ν} := ⟨fun e ↦ by
        have h0e := h0 e; have h1e := h1 e; rw [h0e] at h1e
        exact (by decide : (0 : ZMod 2) ≠ 1) h1e⟩
      have hpar : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card :=
        heven.mpr (Finset.sum_eq_zero fun q _ ↦ (hEmpty.false q).elim)
      simp only [eq_true h0, eq_true h1, eq_true hpar, ↓reduceIte, add_zero]
    · simp only [eq_true h0, eq_false h1, ↓reduceIte, mul_zero, add_zero]
  · by_cases h1 : ∀ e : {e : D.Wire // e ∈ D.adjWires ν}, b e = 1
    · have hsum1 : (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
          (D.restrictToNode ν w).zVec q * (b q + (D.restrictToNode ν w).xVec q)) =
          ∑ q : {e : D.Wire // e ∈ D.adjWires ν}, w.zVec q.1 :=
        Finset.sum_congr rfl fun q _ ↦ by
          simp [restrictToNode_zVec, restrictToNode_xVec, hx0 q, h1 q]
      by_cases hpar : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card
      · rw [hsum1, heven.mp hpar, ZMod.val_zero, pow_zero, one_mul]
        simp only [eq_false h0, eq_true h1, eq_true hpar, ↓reduceIte, add_zero]
      · have hodd : (∑ q : {e : D.Wire // e ∈ D.adjWires ν}, w.zVec q.1) = 1 :=
          (zmod2_cases _).resolve_left (fun h ↦ hpar (heven.mpr h))
        rw [hsum1, hodd, ZMod.val_one, pow_one]
        simp only [eq_false h0, eq_true h1, eq_false hpar, ↓reduceIte, zero_add, mul_one]
        have hexp : Complex.exp (Complex.I * ((D.phase ν + Real.pi : ℝ) : ℂ)) =
            -Complex.exp (Complex.I * (D.phase ν : ℂ)) := by
          have h : Complex.I * ((D.phase ν + Real.pi : ℝ) : ℂ) =
              Complex.I * (D.phase ν : ℂ) + (Real.pi : ℂ) * Complex.I := by push_cast; ring
          rw [h, Complex.exp_add, Complex.exp_pi_mul_I]; ring
        rw [hexp]; ring
    · simp only [eq_false h0, eq_false h1, ↓reduceIte, mul_zero, add_zero]

/-- Action of `w_ν` on a `Z`-spider when opposite-type (`X`) support is full. -/
theorem mulVec_localState_Z_of_fullOpp (D : ZXDiagram.{u} n m) {ν : D.Node}
    (hZ : D.nodeType ν = .Z) {w : PauliOp D.Wire}
    (hfullX : ∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e) :
    ∃ c : ℂ, c ≠ 0 ∧
      (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν =
        c • D.twistedLocalState ν
          ((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) -
            2 * D.phase ν) := by
  have hx1 : ∀ e : {e : D.Wire // e ∈ D.adjWires ν}, w.xVec e.1 = 1 := fun e ↦ by
    have h := hfullX e.1 e.2
    rw [D.hasOppSupport_Z hZ, hasXSupport_iff_eq_one] at h
    exact h
  have heven : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
      ∑ e : {e : D.Wire // e ∈ D.adjWires ν}, w.zVec e.1 = 0 := by
    have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
        (D.adjWires ν).filter (fun e ↦ w.zVec e ≠ 0) := by
      ext e; simp [D.hasSameSupport_Z hZ, hasZSupport]
    rw [hf, card_filter_ne_zero_even_iff, ← Finset.sum_coe_sort (D.adjWires ν) w.zVec]
  set sZ : ZMod 2 := ∑ e : {e : D.Wire // e ∈ D.adjWires ν}, w.zVec e.1
  let c : ℂ := Complex.I ^ (D.restrictToNode ν w).phase.val * (-1 : ℂ) ^ sZ.val *
    Complex.exp (Complex.I * (D.phase ν : ℂ))
  refine ⟨c, mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (Complex.exp_ne_zero _), ?_⟩
  ext b
  rw [pauliOp_toMatrix_mulVec, Pi.smul_apply, smul_eq_mul, D.localState_Z hZ,
    D.twistedLocalState_Z hZ]
  have hb0_iff :
      (∀ q : {e : D.Wire // e ∈ D.adjWires ν}, (b + (D.restrictToNode ν w).xVec) q = 0) ↔
        (∀ q, b q = 1) := by
    refine forall_congr' fun q ↦ ?_
    simp only [Pi.add_apply, restrictToNode_xVec, hx1 q]
    rcases zmod2_cases (b q) with h | h <;> rw [h] <;> decide
  have hb1_iff :
      (∀ q : {e : D.Wire // e ∈ D.adjWires ν}, (b + (D.restrictToNode ν w).xVec) q = 1) ↔
        (∀ q, b q = 0) := by
    refine forall_congr' fun q ↦ ?_
    simp only [Pi.add_apply, restrictToNode_xVec, hx1 q]
    rcases zmod2_cases (b q) with h | h <;> rw [h] <;> decide
  rw [ite_congr (propext hb0_iff) (fun _ ↦ rfl) (fun _ ↦ rfl),
    ite_congr (propext hb1_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have hcancel : Complex.exp (Complex.I * (D.phase ν : ℂ)) *
      Complex.exp (-(Complex.I * (D.phase ν : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  by_cases h1 : ∀ q : {e : D.Wire // e ∈ D.adjWires ν}, b q = 1
  · have hsum0 : (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
        (D.restrictToNode ν w).zVec q * (b q + (D.restrictToNode ν w).xVec q)) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        rw [restrictToNode_xVec, h1 q, hx1 q, zmod2_add_self, mul_zero]
    rw [hsum0]
    by_cases h0 : ∀ q : {e : D.Wire // e ∈ D.adjWires ν}, b q = 0
    · have hEmpty : IsEmpty {e : D.Wire // e ∈ D.adjWires ν} := ⟨fun e ↦ by
        have h0e := h0 e; have h1e := h1 e; rw [h0e] at h1e
        exact (by decide : (0 : ZMod 2) ≠ 1) h1e⟩
      have hsZ0 : sZ = 0 := Finset.sum_eq_zero fun q _ ↦ (hEmpty.false q).elim
      have hpar : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card := heven.mpr hsZ0
      have hexp : Complex.exp (Complex.I * ((D.phase ν + (0 - 2 * D.phase ν) : ℝ) : ℂ)) =
          Complex.exp (-(Complex.I * (D.phase ν : ℂ))) := by congr 1; push_cast; ring
      simp only [eq_true h0, eq_true h1, eq_true hpar, ↓reduceIte, mul_one, c, hsZ0, ZMod.val_zero,
        pow_zero, hexp]
      linear_combination -(Complex.I ^ (D.restrictToNode ν w).phase.val) * hcancel
    · by_cases hpar : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card
      · have hsZ0 : sZ = 0 := heven.mp hpar
        have hexp : Complex.exp (Complex.I * ((D.phase ν + (0 - 2 * D.phase ν) : ℝ) : ℂ)) =
            Complex.exp (-(Complex.I * (D.phase ν : ℂ))) := by congr 1; push_cast; ring
        simp only [eq_false h0, eq_true h1, eq_true hpar, ↓reduceIte, mul_one, mul_zero, add_zero,
          zero_add, c, hsZ0, ZMod.val_zero, pow_zero, hexp]
        linear_combination -(Complex.I ^ (D.restrictToNode ν w).phase.val) * hcancel
      · have hsZ1 : sZ = 1 := (zmod2_cases sZ).resolve_left (fun h ↦ hpar (heven.mpr h))
        have hexp : Complex.exp (Complex.I * ((D.phase ν + (Real.pi - 2 * D.phase ν) : ℝ) : ℂ)) =
            -Complex.exp (-(Complex.I * (D.phase ν : ℂ))) := by
          have h : Complex.I * ((D.phase ν + (Real.pi - 2 * D.phase ν) : ℝ) : ℂ) =
              -(Complex.I * (D.phase ν : ℂ)) + (Real.pi : ℂ) * Complex.I := by push_cast; ring
          rw [h, Complex.exp_add, Complex.exp_pi_mul_I]; ring
        simp only [eq_false h0, eq_true h1, eq_false hpar, ↓reduceIte, mul_one, mul_zero, add_zero,
          zero_add, c, hsZ1, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, hexp]
        linear_combination -(Complex.I ^ (D.restrictToNode ν w).phase.val) * hcancel
  · by_cases h0 : ∀ q : {e : D.Wire // e ∈ D.adjWires ν}, b q = 0
    · have hsum1 : (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
          (D.restrictToNode ν w).zVec q * (b q + (D.restrictToNode ν w).xVec q)) = sZ :=
        Finset.sum_congr rfl fun q _ ↦ by
          simp [restrictToNode_zVec, restrictToNode_xVec, h0 q, hx1 q]
      rw [hsum1]
      simp only [eq_true h0, eq_false h1, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero, c]
    · simp only [eq_false h0, eq_false h1, ↓reduceIte, mul_zero, add_zero]

/-- Action of `w_ν` on an `X`-spider when opposite-type (`Z`) support is empty. -/
theorem mulVec_localState_X_of_noOpp (D : ZXDiagram.{u} n m) {ν : D.Node}
    (hX : D.nodeType ν = .X) {w : PauliOp D.Wire}
    (hnoZ : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e) :
    (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν =
      D.twistedLocalState ν
        (if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) := by
  have hz0 : ∀ e : {e : D.Wire // e ∈ D.adjWires ν}, w.zVec e.1 = 0 := fun e ↦ by
    have h := hnoZ e.1 e.2
    rw [D.hasOppSupport_X hX] at h
    simpa [hasZSupport] using h
  have hph : (D.restrictToNode ν w).phase = 0 := by
    rw [restrictToNode_phase]
    exact Finset.sum_eq_zero fun e _ ↦ by simp [hz0 e]
  have heven : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
      ∑ e : {e : D.Wire // e ∈ D.adjWires ν}, w.xVec e.1 = 0 := by
    have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
        (D.adjWires ν).filter (fun e ↦ w.xVec e ≠ 0) := by
      ext e; simp [D.hasSameSupport_X hX, hasXSupport]
    rw [hf, card_filter_ne_zero_even_iff, ← Finset.sum_coe_sort (D.adjWires ν) w.xVec]
  ext b
  rw [pauliOp_toMatrix_mulVec, hph, ZMod.val_zero, pow_zero, one_mul]
  have hsum0 : (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
      (D.restrictToNode ν w).zVec q * (b q + (D.restrictToNode ν w).xVec q)) = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by simp [restrictToNode_zVec, hz0 q]
  rw [hsum0, ZMod.val_zero, pow_zero, one_mul, D.localState_X hX, D.twistedLocalState_X hX]
  have hsumAdd : (∑ q : {e : D.Wire // e ∈ D.adjWires ν}, (b + (D.restrictToNode ν w).xVec) q) =
      (∑ q, b q) + (∑ q : {e : D.Wire // e ∈ D.adjWires ν}, w.xVec q.1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [restrictToNode_xVec]
  rw [hsumAdd, neg_one_pow_zmod2_add]
  split_ifs with hpar
  · rw [heven.mp hpar, ZMod.val_zero, pow_zero, mul_one, add_zero]
  · have hodd : (∑ q : {e : D.Wire // e ∈ D.adjWires ν}, w.xVec q.1) = 1 :=
      (zmod2_cases _).resolve_left (fun h ↦ hpar (heven.mpr h))
    rw [hodd, ZMod.val_one, pow_one, mul_neg_one]
    have hexp : Complex.exp (Complex.I * ((D.phase ν + Real.pi : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (D.phase ν : ℂ)) := by
      have h : Complex.I * ((D.phase ν + Real.pi : ℝ) : ℂ) =
          Complex.I * (D.phase ν : ℂ) + (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hexp]; ring

/-- Action of `w_ν` on an `X`-spider when opposite-type (`Z`) support is full. -/
theorem mulVec_localState_X_of_fullOpp (D : ZXDiagram.{u} n m) {ν : D.Node}
    (hX : D.nodeType ν = .X) {w : PauliOp D.Wire}
    (hfullZ : ∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e) :
    ∃ c : ℂ, c ≠ 0 ∧
      (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν =
        c • D.twistedLocalState ν
          ((if Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card then 0 else Real.pi) -
            2 * D.phase ν) := by
  have hz1 : ∀ e : {e : D.Wire // e ∈ D.adjWires ν}, w.zVec e.1 = 1 := fun e ↦ by
    have h := hfullZ e.1 e.2
    rw [D.hasOppSupport_X hX, hasZSupport_iff_eq_one] at h
    exact h
  have heven : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
      ∑ e : {e : D.Wire // e ∈ D.adjWires ν}, w.xVec e.1 = 0 := by
    have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
        (D.adjWires ν).filter (fun e ↦ w.xVec e ≠ 0) := by
      ext e; simp [D.hasSameSupport_X hX, hasXSupport]
    rw [hf, card_filter_ne_zero_even_iff, ← Finset.sum_coe_sort (D.adjWires ν) w.xVec]
  set sX : ZMod 2 := ∑ e : {e : D.Wire // e ∈ D.adjWires ν}, w.xVec e.1
  let c : ℂ := Complex.I ^ (D.restrictToNode ν w).phase.val *
    Complex.exp (Complex.I * (D.phase ν : ℂ))
  refine ⟨c, mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (Complex.exp_ne_zero _), ?_⟩
  ext b
  rw [pauliOp_toMatrix_mulVec, Pi.smul_apply, smul_eq_mul, D.localState_X hX,
    D.twistedLocalState_X hX]
  have hsumZ : (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
      (D.restrictToNode ν w).zVec q * (b q + (D.restrictToNode ν w).xVec q)) =
      (∑ q, b q) + sX := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [restrictToNode_zVec, restrictToNode_xVec, hz1 q]
  have hsumB : (∑ q : {e : D.Wire // e ∈ D.adjWires ν}, (b + (D.restrictToNode ν w).xVec) q) =
      (∑ q, b q) + sX := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [restrictToNode_xVec]
  rw [hsumZ, hsumB]
  have hsq : (-1 : ℂ) ^ ((∑ q, b q) + sX).val * (-1 : ℂ) ^ ((∑ q, b q) + sX).val = 1 := by
    rw [← neg_one_pow_zmod2_add, zmod2_add_self, ZMod.val_zero, pow_zero]
  have hcancel : Complex.exp (Complex.I * (D.phase ν : ℂ)) *
      Complex.exp (-(Complex.I * (D.phase ν : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  split_ifs with hpar
  · have hsX0 : sX = 0 := heven.mp hpar
    have hexp : Complex.exp (Complex.I * ((D.phase ν + (0 - 2 * D.phase ν) : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * (D.phase ν : ℂ))) := by congr 1; push_cast; ring
    rw [hexp]
    simp only [c, hsX0, add_zero]
    have hsq0 : (-1 : ℂ) ^ (∑ q, b q).val * (-1 : ℂ) ^ (∑ q, b q).val = 1 := by
      simpa [hsX0] using hsq
    calc
      Complex.I ^ (D.restrictToNode ν w).phase.val * (-1 : ℂ) ^ (∑ q, b q).val *
          ((↑√2)⁻¹ ^ (D.adjWires ν).card *
            (1 + Complex.exp (Complex.I * (D.phase ν : ℂ)) * (-1 : ℂ) ^ (∑ q, b q).val))
        = Complex.I ^ (D.restrictToNode ν w).phase.val * (↑√2)⁻¹ ^ (D.adjWires ν).card *
            ((-1 : ℂ) ^ (∑ q, b q).val + Complex.exp (Complex.I * (D.phase ν : ℂ)) *
              ((-1 : ℂ) ^ (∑ q, b q).val * (-1 : ℂ) ^ (∑ q, b q).val)) := by ring
      _ = Complex.I ^ (D.restrictToNode ν w).phase.val * (↑√2)⁻¹ ^ (D.adjWires ν).card *
            ((-1 : ℂ) ^ (∑ q, b q).val + Complex.exp (Complex.I * (D.phase ν : ℂ))) := by
          rw [hsq0, mul_one]
      _ = Complex.I ^ (D.restrictToNode ν w).phase.val *
            Complex.exp (Complex.I * (D.phase ν : ℂ)) *
            ((↑√2)⁻¹ ^ (D.adjWires ν).card *
              (1 + Complex.exp (-(Complex.I * (D.phase ν : ℂ))) *
                (-1 : ℂ) ^ (∑ q, b q).val)) := by
          linear_combination -(Complex.I ^ (D.restrictToNode ν w).phase.val *
            (↑√2)⁻¹ ^ (D.adjWires ν).card * (-1 : ℂ) ^ (∑ q, b q).val) * hcancel
  · have hsX1 : sX = 1 := (zmod2_cases sX).resolve_left (fun h ↦ hpar (heven.mpr h))
    have hexp : Complex.exp (Complex.I * ((D.phase ν + (Real.pi - 2 * D.phase ν) : ℝ) : ℂ)) =
        -Complex.exp (-(Complex.I * (D.phase ν : ℂ))) := by
      have h : Complex.I * ((D.phase ν + (Real.pi - 2 * D.phase ν) : ℝ) : ℂ) =
          -(Complex.I * (D.phase ν : ℂ)) + (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hexp]
    simp only [c, hsX1]
    have hneg : (-1 : ℂ) ^ ((∑ q, b q) + 1).val = -((-1 : ℂ) ^ (∑ q, b q).val) := by
      rw [neg_one_pow_zmod2_add, ZMod.val_one, pow_one, mul_neg_one]
    have hsq1 : (-1 : ℂ) ^ ((∑ q, b q) + 1).val * (-1 : ℂ) ^ ((∑ q, b q) + 1).val = 1 := by
      simpa [hsX1] using hsq
    calc
      Complex.I ^ (D.restrictToNode ν w).phase.val * (-1 : ℂ) ^ ((∑ q, b q) + 1).val *
          ((↑√2)⁻¹ ^ (D.adjWires ν).card *
            (1 + Complex.exp (Complex.I * (D.phase ν : ℂ)) * (-1 : ℂ) ^ ((∑ q, b q) + 1).val))
        = Complex.I ^ (D.restrictToNode ν w).phase.val * (↑√2)⁻¹ ^ (D.adjWires ν).card *
            ((-1 : ℂ) ^ ((∑ q, b q) + 1).val + Complex.exp (Complex.I * (D.phase ν : ℂ)) *
              ((-1 : ℂ) ^ ((∑ q, b q) + 1).val * (-1 : ℂ) ^ ((∑ q, b q) + 1).val)) := by ring
      _ = Complex.I ^ (D.restrictToNode ν w).phase.val * (↑√2)⁻¹ ^ (D.adjWires ν).card *
            (-((-1 : ℂ) ^ (∑ q, b q).val) + Complex.exp (Complex.I * (D.phase ν : ℂ))) := by
          rw [hsq1, mul_one, hneg]
      _ = Complex.I ^ (D.restrictToNode ν w).phase.val *
            Complex.exp (Complex.I * (D.phase ν : ℂ)) *
            ((↑√2)⁻¹ ^ (D.adjWires ν).card *
              (1 + -Complex.exp (-(Complex.I * (D.phase ν : ℂ))) *
                (-1 : ℂ) ^ (∑ q, b q).val)) := by
          linear_combination (Complex.I ^ (D.restrictToNode ν w).phase.val *
            (↑√2)⁻¹ ^ (D.adjWires ν).card * (-1 : ℂ) ^ (∑ q, b q).val) * hcancel

/-- On a spider `ν` with at least one leg, `|ν_α⟩` is proportional to `|ν_β⟩` (with nonzero
scalar) iff `exp (I * (α - β)) = 1` (Section 3: twist angle uniqueness mod `2π`). -/
theorem twistedLocalState_prop_iff_exp_eq_one (D : ZXDiagram.{u} n m) {ν : D.Node}
    (hsp : D.IsSpider ν) (hne : (D.adjWires ν).Nonempty) (α β : ℝ) :
    (∃ c : ℂ, c ≠ 0 ∧ D.twistedLocalState ν α = c • D.twistedLocalState ν β) ↔
      Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) = 1 := by
  have hneSub : Nonempty {e : D.Wire // e ∈ D.adjWires ν} :=
    let ⟨e, he⟩ := hne; ⟨⟨e, he⟩⟩
  have h01 : (0 : {e : D.Wire // e ∈ D.adjWires ν} → ZMod 2) ≠ (fun _ ↦ 1) := by
    intro h; obtain ⟨e₀⟩ := hneSub; exact (by decide : (0 : ZMod 2) ≠ 1) (congrFun h e₀)
  have hexp_iff : Complex.exp (Complex.I * ((D.phase ν + α : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((D.phase ν + β : ℝ) : ℂ)) ↔
      Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) = 1 := by
    have hdiff : Complex.I * ((α - β : ℝ) : ℂ) =
        Complex.I * ((D.phase ν + α : ℝ) : ℂ) - Complex.I * ((D.phase ν + β : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
  rcases (D.isSpider_iff ν).mp hsp with hZ | hX
  · constructor
    · rintro ⟨c, _, heq⟩
      have h0 := congrFun heq 0
      have h1 := congrFun heq (fun _ ↦ 1)
      have hnot1 : ¬ ∀ _ : {e : D.Wire // e ∈ D.adjWires ν}, (0 : ZMod 2) = 1 := by
        obtain ⟨e₀⟩ := hneSub; intro h; exact (by decide : (0 : ZMod 2) ≠ 1) (h e₀)
      have hnot0 : ¬ ∀ _ : {e : D.Wire // e ∈ D.adjWires ν}, (1 : ZMod 2) = 0 := by
        obtain ⟨e₀⟩ := hneSub; intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (h e₀)
      simp only [D.twistedLocalState_Z hZ, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        eq_false hnot1, eq_false hnot0, implies_true, ↓reduceIte, mul_zero, add_zero, zero_add,
        mul_one] at h0 h1
      rw [← hexp_iff, h1, ← h0, one_mul]
    · intro h
      refine ⟨1, one_ne_zero, funext fun b ↦ ?_⟩
      simp only [D.twistedLocalState_Z hZ, Pi.smul_apply, smul_eq_mul, one_mul, hexp_iff.mpr h]
  · constructor
    · rintro ⟨c, _, heq⟩
      have hsqrt_ne : ((Real.sqrt 2 : ℂ)⁻¹) ^ (D.adjWires ν).card ≠ 0 :=
        pow_ne_zero _ (inv_ne_zero (by simp))
      have hchar : ∀ x : {e : D.Wire // e ∈ D.adjWires ν} → ZMod 2,
          (1 : ℂ) * (-1 : ℂ) ^ (∑ q, (0 : {e // e ∈ D.adjWires ν} → ZMod 2) q * x q).val +
            Complex.exp (Complex.I * ((D.phase ν + α : ℝ) : ℂ)) *
              (-1 : ℂ) ^ (∑ q, (fun _ ↦ (1 : ZMod 2)) q * x q).val =
          c * (-1 : ℂ) ^ (∑ q, (0 : {e // e ∈ D.adjWires ν} → ZMod 2) q * x q).val +
            (c * Complex.exp (Complex.I * ((D.phase ν + β : ℝ) : ℂ))) *
              (-1 : ℂ) ^ (∑ q, (fun _ ↦ (1 : ZMod 2)) q * x q).val := fun x ↦ by
        have hx := congrFun heq x
        simp only [D.twistedLocalState_X hX, Pi.smul_apply, smul_eq_mul] at hx
        have hx' : 1 + Complex.exp (Complex.I * ((D.phase ν + α : ℝ) : ℂ)) *
              (-1 : ℂ) ^ (∑ q, x q).val =
            c * (1 + Complex.exp (Complex.I * ((D.phase ν + β : ℝ) : ℂ)) *
              (-1 : ℂ) ^ (∑ q, x q).val) :=
          mul_left_cancel₀ hsqrt_ne (by linear_combination hx)
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, pow_zero,
          mul_one, one_mul]
        linear_combination hx'
      have hc0 := character_two_eq_coeff _ _ _ _ _ _ _ _ hchar 0
      have hc1 := character_two_eq_coeff _ _ _ _ _ _ _ _ hchar (fun _ ↦ 1)
      simp only [↓reduceIte, h01, h01.symm, add_zero, zero_add] at hc0 hc1
      rw [← hexp_iff, hc1, ← hc0, one_mul]
    · intro h
      refine ⟨1, one_ne_zero, funext fun b ↦ ?_⟩
      simp only [D.twistedLocalState_X hX, Pi.smul_apply, smul_eq_mul, one_mul, hexp_iff.mpr h]

/-- If `w_ν |ν⟩ = c • |ν_α⟩` at a spider `ν`, then `w` satisfies the **all-or-nothing**
condition at `ν`. -/
theorem allOrNothing_of_twisted_eq (D : ZXDiagram.{u} n m) {ν : D.Node}
    (hsp : D.IsSpider ν) {w : PauliOp D.Wire} {c : ℂ} {α : ℝ}
    (heq : (D.restrictToNode ν w).toMatrix *ᵥ D.localState ν = c • D.twistedLocalState ν α) :
    (∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e) ∨
      (∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨e₁, he₁, h1⟩, ⟨e₂, he₂, h2⟩⟩ := hnot
  rcases (D.isSpider_iff ν).mp hsp with hZ | hX
  · have hx1 : (D.restrictToNode ν w).xVec ⟨e₁, he₁⟩ = 1 := by
      rw [restrictToNode_xVec]; rw [D.hasOppSupport_Z hZ, hasXSupport_iff_eq_one] at h1; exact h1
    have hx2 : (D.restrictToNode ν w).xVec ⟨e₂, he₂⟩ = 0 := by
      rw [restrictToNode_xVec]; rw [D.hasOppSupport_Z hZ] at h2; simpa [hasXSupport] using h2
    have hx_ne0 : ¬ ∀ e, (D.restrictToNode ν w).xVec e = 0 := fun h ↦
      (by decide : (1 : ZMod 2) ≠ 0) (hx1.symm.trans (h ⟨e₁, he₁⟩))
    have hx_ne1 : ¬ ∀ e, (D.restrictToNode ν w).xVec e = 1 := fun h ↦
      (by decide : (0 : ZMod 2) ≠ 1) (hx2.symm.trans (h ⟨e₂, he₂⟩))
    have hb := congrFun heq (D.restrictToNode ν w).xVec
    rw [pauliOp_toMatrix_mulVec, Pi.smul_apply, smul_eq_mul, D.localState_Z hZ,
      D.twistedLocalState_Z hZ] at hb
    have hxx : (D.restrictToNode ν w).xVec + (D.restrictToNode ν w).xVec = 0 := by
      funext e; exact zmod2_add_self _
    have h0ne1 : ¬ ∀ e : {e : D.Wire // e ∈ D.adjWires ν}, (0 : ZMod 2) = 1 := fun h ↦
      (by decide : (0 : ZMod 2) ≠ 1) (h ⟨e₁, he₁⟩)
    simp only [hxx, Pi.zero_apply, hx_ne0, hx_ne1, h0ne1, ↓reduceIte, mul_zero, add_zero] at hb
    simp at hb
  · have hz1 : (D.restrictToNode ν w).zVec ⟨e₁, he₁⟩ = 1 := by
      rw [restrictToNode_zVec]; rw [D.hasOppSupport_X hX, hasZSupport_iff_eq_one] at h1; exact h1
    have hz2 : (D.restrictToNode ν w).zVec ⟨e₂, he₂⟩ = 0 := by
      rw [restrictToNode_zVec]; rw [D.hasOppSupport_X hX] at h2; simpa [hasZSupport] using h2
    let z : {e : D.Wire // e ∈ D.adjWires ν} → ZMod 2 := (D.restrictToNode ν w).zVec
    let one : {e : D.Wire // e ∈ D.adjWires ν} → ZMod 2 := fun _ ↦ 1
    have hz_ne0 : z ≠ 0 := fun h ↦
      (by decide : (1 : ZMod 2) ≠ 0) (hz1.symm.trans (congrFun h ⟨e₁, he₁⟩))
    have hz_ne1 : z ≠ one := fun h ↦
      (by decide : (0 : ZMod 2) ≠ 1) (hz2.symm.trans (congrFun h ⟨e₂, he₂⟩))
    have hsqrt_ne : ((Real.sqrt 2 : ℂ)⁻¹) ^ (D.adjWires ν).card ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero (by simp))
    set γ : ℂ := Complex.I ^ (D.restrictToNode ν w).phase.val *
      (-1 : ℂ) ^ (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
        z q * (D.restrictToNode ν w).xVec q).val
    have hγ_ne : γ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hchar : ∀ b : {e : D.Wire // e ∈ D.adjWires ν} → ZMod 2,
        γ * (-1 : ℂ) ^ (∑ q, z q * b q).val +
          (γ * Complex.exp (Complex.I * (D.phase ν : ℂ)) *
            (-1 : ℂ) ^ (∑ q, (D.restrictToNode ν w).xVec q).val) *
            (-1 : ℂ) ^ (∑ q, (z + one) q * b q).val =
        c * (-1 : ℂ) ^ (∑ q, (0 : {e // e ∈ D.adjWires ν} → ZMod 2) q * b q).val +
          (c * Complex.exp (Complex.I * ((D.phase ν + α : ℝ) : ℂ))) *
            (-1 : ℂ) ^ (∑ q, one q * b q).val := fun b ↦ by
      have hb := congrFun heq b
      rw [pauliOp_toMatrix_mulVec, Pi.smul_apply, smul_eq_mul, D.localState_X hX,
        D.twistedLocalState_X hX] at hb
      have h1' : (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
          z q * (b q + (D.restrictToNode ν w).xVec q)) =
          (∑ q, z q * b q) + (∑ q, z q * (D.restrictToNode ν w).xVec q) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ ↦ mul_add _ _ _
      have h2' : (∑ q : {e : D.Wire // e ∈ D.adjWires ν},
          (b + (D.restrictToNode ν w).xVec) q) =
          (∑ q, b q) + (∑ q, (D.restrictToNode ν w).xVec q) := by
        rw [← Finset.sum_add_distrib]; rfl
      have h3' : (∑ q : {e : D.Wire // e ∈ D.adjWires ν}, (z + one) q * b q) =
          (∑ q, z q * b q) + (∑ q, b q) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by simp [one, add_mul]
      have hb' :
          Complex.I ^ (D.restrictToNode ν w).phase.val *
            (-1 : ℂ) ^ (∑ q, z q * (b q + (D.restrictToNode ν w).xVec q)).val *
            (1 + Complex.exp (Complex.I * (D.phase ν : ℂ)) *
              (-1 : ℂ) ^ (∑ q, (b + (D.restrictToNode ν w).xVec) q).val) =
          c * (1 + Complex.exp (Complex.I * ((D.phase ν + α : ℝ) : ℂ)) *
            (-1 : ℂ) ^ (∑ q, b q).val) :=
        mul_left_cancel₀ hsqrt_ne (by linear_combination hb)
      rw [h1', h2', neg_one_pow_zmod2_add, neg_one_pow_zmod2_add] at hb'
      rw [h3', neg_one_pow_zmod2_add]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, pow_zero,
        mul_one, one_mul, one, γ]
      linear_combination hb'
    have hcoeff := character_two_eq_coeff _ _ _ _ _ _ _ _ hchar z
    have hz_ne_z1 : z + one ≠ z := fun h ↦ by
      have he := congrFun h ⟨e₁, he₁⟩
      simp only [Pi.add_apply, one] at he
      revert he; rcases zmod2_cases (z ⟨e₁, he₁⟩) with hz | hz <;> rw [hz] <;> decide
    simp only [↓reduceIte, hz_ne_z1, hz_ne0.symm, hz_ne1.symm, add_zero] at hcoeff
    exact hγ_ne hcoeff

end ZXDiagram

end Papers.arxiv_2603_09580
