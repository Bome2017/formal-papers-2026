/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haocong Chen, Jiacheng An, Fengling Li,
   "Coloring-allowed Invariants and the 4-phases Functions of Knotoids", arXiv:2606.10362 (v1),
   https://arxiv.org/abs/2606.10362. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10362.ReidemeisterIndex
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Phase Index Functions, Coloring-Allowed Invariants, and Examples 3.1–3.4

This module formalizes Section 2 (index functions) and Section 3 (Definition 3.1, Theorem 3.1,
Proposition 3.3, and Examples 3.1–3.4) of Chen–An–Li (`arXiv:2606.10362v1`):

* `PhaseValue`: universal quotient of `Σ m : ℕ, PhaseRing m` identifying integer constants
  `algebraMap ℤ (PhaseRing m) k` across all moduli `m`, equipped with `ofPhaseRing`, `ofInt`,
  negation `phaseValueNeg`, inversion `phaseValueInv` (`v ↦ v⁻¹`), evaluation `phaseValueEvalOne`
  (`v ↦ 1`), and exponent pushforward `mapExponent`.
* Remaining Section 2 chord index functions `hIndex`, `tildeGIndex`, and `tildeHIndex`, their
  `isLeadLeft` relations with `gIndex` and `tildeGIndex`, and their `v = 1` evaluations.
* **Definition 3.1** (`IsColoringAllowed`), **Theorem 3.1** (`coloringAllowedInvariant` and its
  invariance under `ReidemeisterEquiv`), and **Proposition 3.3**
  (`coloringAllowedInvariant_eq_zero_of_isZeroHeight`).
* **Examples 3.1–3.4** (`polyF`, `polyG`, `funH`/`polyH`, and `monomialM`/`polyM`), together with
  Reidemeister move laws and `degreeBound` vanishing for `nthDegree` and `nthGIndex`.
-/

public section

namespace Papers.arxiv_2606_10362

open scoped BigOperators
open TauCeti TauCeti.BasedOrientedGaussCode KnotTheory.GaussCode

variable {n m : ℕ}

/-! ### Part 1: Universal Phase Quotient `PhaseValue` -/

section PhaseValue

/-- Equivalence relation on `Σ m : ℕ, PhaseRing m` identifying integer constants
`algebraMap ℤ (PhaseRing m) k` across all moduli `m : ℕ`. -/
@[expose] def phaseModRel (a b : Σ m : ℕ, PhaseRing m) : Prop :=
  (∃ k : ℤ, a.2 = algebraMap ℤ (PhaseRing a.1) k ∧ b.2 = algebraMap ℤ (PhaseRing b.1) k) ∨
    a = b

theorem phaseModRel_def (a b : Σ m : ℕ, PhaseRing m) :
    phaseModRel a b ↔
      (∃ k : ℤ, a.2 = algebraMap ℤ (PhaseRing a.1) k ∧ b.2 = algebraMap ℤ (PhaseRing b.1) k) ∨
        a = b := Iff.rfl

private theorem algebraMap_phaseRing_inj (m : ℕ) :
    Function.Injective (algebraMap ℤ (PhaseRing m)) := by
  intro k₁ k₂ h
  simpa [phaseRingEvalOne_algebraMap] using congrArg (phaseRingEvalOne m) h

theorem phaseModRel_equivalence : Equivalence phaseModRel where
  refl _ := Or.inr rfl
  symm
    | Or.inl ⟨k, hk1, hk2⟩ => Or.inl ⟨k, hk2, hk1⟩
    | Or.inr h => Or.inr h.symm
  trans
    | Or.inr rfl, h => h
    | h, Or.inr rfl => h
    | Or.inl ⟨k₁, ha, hb₁⟩, Or.inl ⟨_, hb₂, hc⟩ =>
        Or.inl ⟨k₁, ha, algebraMap_phaseRing_inj _ (hb₁.symm.trans hb₂) ▸ hc⟩

/-- Setoid on `Σ m : ℕ, PhaseRing m` identifying integer constants across moduli. -/
@[expose] def phaseModSetoid : Setoid (Σ m : ℕ, PhaseRing m) where
  r := phaseModRel
  iseqv := phaseModRel_equivalence

/-- Universal target type `PhaseValue` hosting `g_c(v) ∈ ℤ[v, v⁻¹] / (v^{|d(c)|} - 1)` across all
crossings `c`, identifying integer constants across moduli. -/
@[expose] def PhaseValue : Type := Quotient phaseModSetoid

/-- Canonical map from `PhaseRing m` to `PhaseValue`. -/
@[expose] noncomputable def ofPhaseRing {m : ℕ} (p : PhaseRing m) : PhaseValue :=
  Quotient.mk phaseModSetoid ⟨m, p⟩

theorem ofPhaseRing_def {m : ℕ} (p : PhaseRing m) :
    ofPhaseRing p = Quotient.mk phaseModSetoid ⟨m, p⟩ := rfl

/-- Canonical embedding of `ℤ` into `PhaseValue`. -/
@[expose] noncomputable def ofInt (k : ℤ) : PhaseValue :=
  ofPhaseRing (algebraMap ℤ (PhaseRing 0) k)

theorem ofInt_def (k : ℤ) :
    ofInt k = ofPhaseRing (algebraMap ℤ (PhaseRing 0) k) := rfl

theorem ofPhaseRing_algebraMap (m : ℕ) (k : ℤ) :
    ofPhaseRing (algebraMap ℤ (PhaseRing m) k) = ofInt k :=
  Quotient.sound (Or.inl ⟨k, rfl, rfl⟩)

@[simp]
theorem ofPhaseRing_zero (m : ℕ) : ofPhaseRing (0 : PhaseRing m) = ofInt 0 := by
  simpa using ofPhaseRing_algebraMap m 0

@[simp]
theorem ofPhaseRing_one (m : ℕ) : ofPhaseRing (1 : PhaseRing m) = ofInt 1 := by
  simpa using ofPhaseRing_algebraMap m 1

@[simp]
theorem ofPhaseRing_neg_one (m : ℕ) : ofPhaseRing (-1 : PhaseRing m) = ofInt (-1) := by
  simpa using ofPhaseRing_algebraMap m (-1)

@[simp]
theorem ofPhaseRing_phaseRingCast {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : PhaseRing m₁) :
    ofPhaseRing (phaseRingCast h p) = ofPhaseRing p := by
  subst h; simp

theorem ofPhaseRing_injective (m : ℕ) : Function.Injective (ofPhaseRing (m := m)) := by
  intro p₁ p₂ h
  rcases Quotient.exact h with ⟨_, hk1, hk2⟩ | heq
  · exact hk1.trans hk2.symm
  · exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2

theorem ofInt_injective : Function.Injective ofInt :=
  (ofPhaseRing_injective 0).comp (algebraMap_phaseRing_inj 0)

/-- Negation `-x` on `PhaseValue`. -/
@[expose] noncomputable def phaseValueNeg : PhaseValue → PhaseValue :=
  Quotient.lift (fun a : Σ m : ℕ, PhaseRing m => ofPhaseRing (-a.2)) <| by
    rintro ⟨m₁, p₁⟩ ⟨m₂, p₂⟩ (⟨k, hk1, hk2⟩ | h)
    · dsimp only at hk1 hk2 ⊢
      rw [hk1, hk2, ← map_neg, ← map_neg]
      exact Quotient.sound (Or.inl ⟨-k, rfl, rfl⟩)
    · rw [h]

@[simp]
theorem phaseValueNeg_ofPhaseRing {m : ℕ} (p : PhaseRing m) :
    phaseValueNeg (ofPhaseRing p) = ofPhaseRing (-p) := rfl

@[simp]
theorem phaseValueNeg_ofInt (k : ℤ) : phaseValueNeg (ofInt k) = ofInt (-k) := by
  simp [ofInt]

@[simp]
theorem phaseValueNeg_involutive : Function.Involutive phaseValueNeg := by
  intro x
  refine Quotient.inductionOn x fun ⟨m, p⟩ => ?_
  change phaseValueNeg (phaseValueNeg (ofPhaseRing p)) = ofPhaseRing p
  simp

/-- Variable inversion `v ↦ v⁻¹` on `PhaseValue`. -/
@[expose] noncomputable def phaseValueInv : PhaseValue → PhaseValue :=
  Quotient.lift (fun a : Σ m : ℕ, PhaseRing m => ofPhaseRing (phaseRingInvEquiv a.1 a.2)) <| by
    rintro ⟨m₁, p₁⟩ ⟨m₂, p₂⟩ (⟨k, hk1, hk2⟩ | h)
    · dsimp only at hk1 hk2 ⊢
      rw [hk1, hk2, eq_intCast, map_intCast, eq_intCast, map_intCast]
      exact Quotient.sound (Or.inl ⟨k, rfl, rfl⟩)
    · rw [h]

@[simp]
theorem phaseValueInv_ofPhaseRing {m : ℕ} (p : PhaseRing m) :
    phaseValueInv (ofPhaseRing p) = ofPhaseRing (phaseRingInvEquiv m p) := rfl

@[simp]
theorem phaseValueInv_ofInt (k : ℤ) : phaseValueInv (ofInt k) = ofInt k := by
  rw [ofInt_def, phaseValueInv_ofPhaseRing, eq_intCast (algebraMap ℤ (PhaseRing 0)) k,
    map_intCast, ← eq_intCast (algebraMap ℤ (PhaseRing 0)) k]

@[simp]
theorem phaseValueInv_involutive : Function.Involutive phaseValueInv := by
  intro x
  refine Quotient.inductionOn x fun ⟨m, p⟩ => ?_
  change phaseValueInv (phaseValueInv (ofPhaseRing p)) = ofPhaseRing p
  simp

theorem phaseValueNeg_phaseValueInv (x : PhaseValue) :
    phaseValueNeg (phaseValueInv x) = phaseValueInv (phaseValueNeg x) := by
  refine Quotient.inductionOn x fun ⟨m, p⟩ => ?_
  change phaseValueNeg (phaseValueInv (ofPhaseRing p)) =
    phaseValueInv (phaseValueNeg (ofPhaseRing p))
  simp [map_neg]

/-- Evaluation `v ↦ 1` on `PhaseValue`. -/
@[expose] noncomputable def phaseValueEvalOne : PhaseValue → ℤ :=
  Quotient.lift (fun a : Σ m : ℕ, PhaseRing m => phaseRingEvalOne a.1 a.2) <| by
    rintro ⟨m₁, p₁⟩ ⟨m₂, p₂⟩ (⟨k, hk1, hk2⟩ | h)
    · dsimp only at hk1 hk2 ⊢
      rw [hk1, hk2, phaseRingEvalOne_algebraMap, phaseRingEvalOne_algebraMap]
    · rw [h]

@[simp]
theorem phaseValueEvalOne_ofPhaseRing {m : ℕ} (p : PhaseRing m) :
    phaseValueEvalOne (ofPhaseRing p) = phaseRingEvalOne m p := rfl

@[simp]
theorem phaseValueEvalOne_ofInt (k : ℤ) : phaseValueEvalOne (ofInt k) = k := by
  simp [ofInt]

/-- `ℤ`-linear map on `AddMonoidAlgebra ℤ α` induced by a function `f : α → β` on exponents. -/
@[expose] noncomputable def mapExponent {α β : Type*} (f : α → β) :
    AddMonoidAlgebra ℤ α →+ AddMonoidAlgebra ℤ β where
  toFun := AddMonoidAlgebra.mapDomain f
  map_zero' := AddMonoidAlgebra.mapDomain_zero f
  map_add' := AddMonoidAlgebra.mapDomain_add f

theorem mapExponent_def {α β : Type*} (f : α → β) (x : AddMonoidAlgebra ℤ α) :
    mapExponent f x = AddMonoidAlgebra.mapDomain f x := rfl

@[simp]
theorem mapExponent_single {α β : Type*} (f : α → β) (a : α) (r : ℤ) :
    mapExponent f (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single (f a) r :=
  AddMonoidAlgebra.mapDomain_single

theorem mapExponent_zsmul {α β : Type*} (f : α → β) (k : ℤ) (x : AddMonoidAlgebra ℤ α) :
    mapExponent f (k • x) = k • mapExponent f x :=
  map_zsmul (mapExponent f) k x

end PhaseValue

/-! ### Part 2: Remaining Section 2 Chord Index Functions (`hIndex`, `tildeGIndex`,
  `tildeHIndex`) -/

section IndexFunctions

/-- The chord index function `h_c(v) ∈ PhaseRing |d(c)|`, obtained from `g_c(v)` by replacing
`r(c)` and `l(c)` with `ρ(c)` and `λ(c)`. -/
@[expose] noncomputable def hIndex (D : BasedOrientedGaussCode n) (c : Fin n) :
    PhaseRing (D.degree c).natAbs :=
  ∑ e ∈ D.leadOutFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (D.degree e) -
    ∑ e ∈ D.leadInFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (-D.degree e)

theorem hIndex_def (D : BasedOrientedGaussCode n) (c : Fin n) :
    hIndex D c =
      ∑ e ∈ D.leadOutFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (D.degree e) -
        ∑ e ∈ D.leadInFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (-D.degree e) := rfl

/-- The intersection-index chord function `\tilde{g}_c(v) ∈ PhaseRing |d(c)|`, defined using
intersection indices `i(e)` in place of degrees `d(e)`. -/
@[expose] noncomputable def tildeGIndex (D : BasedOrientedGaussCode n) (c : Fin n) :
    PhaseRing (D.degree c).natAbs :=
  ∑ e ∈ D.rightFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (D.intersectionIndex e) -
    ∑ e ∈ D.leftFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (-D.intersectionIndex e)

theorem tildeGIndex_def (D : BasedOrientedGaussCode n) (c : Fin n) :
    tildeGIndex D c =
      ∑ e ∈ D.rightFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (D.intersectionIndex e) -
        ∑ e ∈ D.leftFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (-D.intersectionIndex e) := rfl

/-- The intersection-index chord function `\tilde{h}_c(v) ∈ PhaseRing |d(c)|`. -/
@[expose] noncomputable def tildeHIndex (D : BasedOrientedGaussCode n) (c : Fin n) :
    PhaseRing (D.degree c).natAbs :=
  ∑ e ∈ D.leadOutFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (D.intersectionIndex e) -
    ∑ e ∈ D.leadInFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (-D.intersectionIndex e)

theorem tildeHIndex_def (D : BasedOrientedGaussCode n) (c : Fin n) :
    tildeHIndex D c =
      ∑ e ∈ D.leadOutFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (D.intersectionIndex e) -
        ∑ e ∈ D.leadInFinset c, ((D.sign e : ℤˣ) : ℤ) • phaseVar (-D.intersectionIndex e) := rfl

private theorem sideFinset_eq_lead (D : BasedOrientedGaussCode n) (c : Fin n) :
    (D.isLeadLeft c = true →
      D.rightFinset c = D.leadOutFinset c ∧ D.leftFinset c = D.leadInFinset c) ∧
    (D.isLeadLeft c = false →
      D.rightFinset c = D.leadInFinset c ∧ D.leftFinset c = D.leadOutFinset c) := by
  refine ⟨fun hl => ⟨?_, ?_⟩, fun hl => ⟨?_, ?_⟩⟩ <;> ext e <;>
    simp [pointsRight_def, pointsLeft_def, hl]

/-- Relation between `h_c(v)` and `g_c(v)`: `h_c(v) = g_c(v)` if the left side of `c` is the lead
side, and `h_c(v) = -g_c(v⁻¹)` otherwise. -/
theorem hIndex_eq_if_isLeadLeft (D : BasedOrientedGaussCode n) (c : Fin n) :
    hIndex D c =
      if D.isLeadLeft c then D.gIndex c else -phaseRingInvEquiv _ (D.gIndex c) := by
  rw [hIndex_def, gIndex_def]
  cases hl : D.isLeadLeft c
  · obtain ⟨hr, hlf⟩ := (sideFinset_eq_lead D c).2 hl
    simp only [Bool.false_eq_true, ↓reduceIte, hr, hlf, map_sub, map_sum, map_zsmul,
      phaseRingInvEquiv_phaseVar, neg_neg]
    ring
  · obtain ⟨hr, hlf⟩ := (sideFinset_eq_lead D c).1 hl
    simp only [↓reduceIte, hr, hlf]

/-- Relation between `\tilde{h}_c(v)` and `\tilde{g}_c(v)`: `\tilde{h}_c(v) = \tilde{g}_c(v)` if
the left side of `c` is the lead side, and `\tilde{h}_c(v) = -\tilde{g}_c(v⁻¹)` otherwise. -/
theorem tildeHIndex_eq_if_isLeadLeft (D : BasedOrientedGaussCode n) (c : Fin n) :
    tildeHIndex D c =
      if D.isLeadLeft c then tildeGIndex D c else -phaseRingInvEquiv _ (tildeGIndex D c) := by
  rw [tildeHIndex_def, tildeGIndex_def]
  cases hl : D.isLeadLeft c
  · obtain ⟨hr, hlf⟩ := (sideFinset_eq_lead D c).2 hl
    simp only [Bool.false_eq_true, ↓reduceIte, hr, hlf, map_sub, map_sum, map_zsmul,
      phaseRingInvEquiv_phaseVar, neg_neg]
    ring
  · obtain ⟨hr, hlf⟩ := (sideFinset_eq_lead D c).1 hl
    simp only [↓reduceIte, hr, hlf]

@[simp]
theorem phaseRingEvalOne_hIndex (D : BasedOrientedGaussCode n) (c : Fin n) :
    phaseRingEvalOne (D.degree c).natAbs (hIndex D c) = D.intersectionIndex c := by
  simp only [hIndex_def, Algebra.smul_def, map_sub, map_sum, map_mul,
    phaseRingEvalOne_algebraMap, phaseRingEvalOne_phaseVar, mul_one, intersectionIndex_def]

@[simp]
theorem phaseRingEvalOne_tildeGIndex (D : BasedOrientedGaussCode n) (c : Fin n) :
    phaseRingEvalOne (D.degree c).natAbs (tildeGIndex D c) = D.degree c := by
  simp only [tildeGIndex_def, Algebra.smul_def, map_sub, map_sum, map_mul,
    phaseRingEvalOne_algebraMap, phaseRingEvalOne_phaseVar, mul_one]
  exact (D.degree_eq_sum_sign c).symm

@[simp]
theorem phaseRingEvalOne_tildeHIndex (D : BasedOrientedGaussCode n) (c : Fin n) :
    phaseRingEvalOne (D.degree c).natAbs (tildeHIndex D c) = D.intersectionIndex c := by
  simp only [tildeHIndex_def, Algebra.smul_def, map_sub, map_sum, map_mul,
    phaseRingEvalOne_algebraMap, phaseRingEvalOne_phaseVar, mul_one, intersectionIndex_def]

end IndexFunctions

/-! ### Part 3: Definition 3.1, Theorem 3.1, and Proposition 3.3 -/

section ColoringAllowed

/-- **Definition 3.1 (Coloring-allowed function)**: a crossing-indexed family
`F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → α` that is equivariant under crossing
relabeling and preserves values at untouched and corresponding crossings across `Ω₁`, `Ω₂a`,
and `Ω₃a` moves, while assigning equal values to the two newly created crossings in an `Ω₂a`
move. -/
structure IsColoringAllowed {α : Type*}
    (F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → α) : Prop where
  /-- Equivariance under crossing relabeling `D.relabel e`. -/
  relabel : ∀ {n : ℕ} (D : BasedOrientedGaussCode n) (e : Equiv.Perm (Fin n)) (c : Fin n),
    F (D.relabel e) c = F D (e.symm c)
  /-- Preservation on untouched crossings under `Ω₁a` / `Ω₁b` kink insertion. -/
  omega1 : ∀ {n : ℕ} (D : BasedOrientedGaussCode n) (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ)
    (c : Fin n), F (D.insertKink k o ε) c.castSucc = F D c
  /-- Equality on the two newly created crossings `c₁, c₂` in an `Ω₂a` move. -/
  omega2a_new : ∀ {n : ℕ} {D : BasedOrientedGaussCode n} {D' : BasedOrientedGaussCode (n + 2)}
    (w : Omega2aWitness D D'), F D' w.c₁ = F D' w.c₂
  /-- Preservation on untouched crossings in an `Ω₂a` move. -/
  omega2a_other : ∀ {n : ℕ} {D : BasedOrientedGaussCode n} {D' : BasedOrientedGaussCode (n + 2)}
    (w : Omega2aWitness D D') (c : Fin n), F D' (w.crossEmb c) = F D c
  /-- Preservation on all crossings (both `{c₁, c₂, c₃}` and untouched crossings) in `Ω₃a`. -/
  omega3a_eq : ∀ {n : ℕ} {D D' : BasedOrientedGaussCode n}
    (_w : Omega3aWitness D D') (c : Fin n), F D' c = F D c

/-- Post-composing a coloring-allowed function with any map `g : α → β` yields a coloring-allowed
function. -/
theorem IsColoringAllowed.comp {α β : Type*}
    {F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → α} (hF : IsColoringAllowed F)
    (g : α → β) : IsColoringAllowed (fun D c => g (F D c)) where
  relabel D e c := congrArg g (hF.relabel D e c)
  omega1 D k o ε c := congrArg g (hF.omega1 D k o ε c)
  omega2a_new w := congrArg g (hF.omega2a_new w)
  omega2a_other w c := congrArg g (hF.omega2a_other w c)
  omega3a_eq w c := congrArg g (hF.omega3a_eq w c)

/-- Lifting a coloring-allowed exponent family `F D c : α` to the monomial basis element
`AddMonoidAlgebra.single (F D c) (1 : ℤ)` produces a coloring-allowed function valued in
`AddMonoidAlgebra ℤ α`. -/
theorem IsColoringAllowed.single {α : Type*}
    {F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → α} (hF : IsColoringAllowed F) :
    IsColoringAllowed (fun D c => (AddMonoidAlgebra.single (F D c) (1 : ℤ) :
      AddMonoidAlgebra ℤ α)) :=
  hF.comp (fun a => AddMonoidAlgebra.single a (1 : ℤ))

/-- The **coloring-allowed invariant** attached to a group-valued coloring-allowed function `F`:
`𝒜_D = ∑_{c ∈ C(D)} u(c) • F(D, c)`. -/
@[expose] noncomputable def coloringAllowedInvariant {M : Type*} [AddCommGroup M]
    (F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → M) {n : ℕ}
    (D : BasedOrientedGaussCode n) : M :=
  ∑ c : Fin n, coloringNumber D c • F D c

theorem coloringAllowedInvariant_def {M : Type*} [AddCommGroup M]
    (F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → M) {n : ℕ}
    (D : BasedOrientedGaussCode n) :
    coloringAllowedInvariant F D = ∑ c : Fin n, coloringNumber D c • F D c := rfl

private theorem coloringAllowedInvariant_relabel {M : Type*} [AddCommGroup M]
    {F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → M} (hF : IsColoringAllowed F)
    (D : BasedOrientedGaussCode n) (e : Equiv.Perm (Fin n)) :
    coloringAllowedInvariant F (D.relabel e) = coloringAllowedInvariant F D := by
  simp only [coloringAllowedInvariant_def, coloringNumber_relabel, hF.relabel]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

private theorem coloringAllowedInvariant_insertKink {M : Type*} [AddCommGroup M]
    {F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → M} (hF : IsColoringAllowed F)
    (D : BasedOrientedGaussCode n) (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) :
    coloringAllowedInvariant F (D.insertKink k o ε) = coloringAllowedInvariant F D := by
  rw [coloringAllowedInvariant_def, Fin.sum_univ_castSucc, coloringNumber_insertKink_last,
    zero_smul, add_zero]
  exact Finset.sum_congr rfl fun c _ => by rw [coloringNumber_insertKink_castSucc, hF.omega1]

private theorem coloringAllowedInvariant_omega2a {M : Type*} [AddCommGroup M]
    {F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → M} (hF : IsColoringAllowed F)
    {D : BasedOrientedGaussCode n} {D' : BasedOrientedGaussCode (n + 2)}
    (w : Omega2aWitness D D') :
    coloringAllowedInvariant F D' = coloringAllowedInvariant F D := by
  rw [coloringAllowedInvariant_def, w.sum_eq]
  have h12 : coloringNumber D' w.c₁ • F D' w.c₁ + coloringNumber D' w.c₂ • F D' w.c₂ = 0 := by
    rw [hF.omega2a_new w]
    calc coloringNumber D' w.c₁ • F D' w.c₂ + coloringNumber D' w.c₂ • F D' w.c₂
        = (coloringNumber D' w.c₁ + coloringNumber D' w.c₂) • F D' w.c₂ :=
          (add_zsmul _ _ _).symm
      _ = 0 := by rw [w.coloringNumber_c₁_add_c₂, zero_zsmul]
  have hrest : ∑ c : Fin n, coloringNumber D' (w.crossEmb c) • F D' (w.crossEmb c) =
      coloringAllowedInvariant F D :=
    Finset.sum_congr rfl fun c _ => by rw [w.coloringNumber_emb, hF.omega2a_other]
  rw [h12, zero_add, hrest]

private theorem coloringAllowedInvariant_omega3a {M : Type*} [AddCommGroup M]
    {F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → M} (hF : IsColoringAllowed F)
    {D D' : BasedOrientedGaussCode n} (w : Omega3aWitness D D') :
    coloringAllowedInvariant F D' = coloringAllowedInvariant F D := by
  rw [coloringAllowedInvariant_def, coloringAllowedInvariant_def]
  exact Finset.sum_congr rfl fun c _ => by rw [w.coloringNumber_eq, hF.omega3a_eq w c]

/-- **Theorem 3.1 (Step invariance)**: `coloringAllowedInvariant F` is preserved by every
elementary oriented planar Reidemeister step. -/
theorem coloringAllowedInvariant_eq_of_planarReidemeisterStep {M : Type*} [AddCommGroup M]
    {F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → M}
    (hF : IsColoringAllowed F) {a b : Σ n : ℕ, BasedOrientedGaussCode n}
    (h : PlanarReidemeisterStep a b) :
    coloringAllowedInvariant F a.2 = coloringAllowedInvariant F b.2 := by
  rcases h with ⟨_, _, hrel⟩ | ⟨_, _, h1a⟩ | ⟨_, _, h1b⟩ | ⟨_, _, h2a⟩ | ⟨_, _, h3a⟩
  · obtain ⟨e, rfl⟩ := hrel; exact (coloringAllowedInvariant_relabel hF _ e).symm
  · obtain ⟨k, o, rfl⟩ := h1a; exact (coloringAllowedInvariant_insertKink hF _ k o 1).symm
  · obtain ⟨k, o, rfl⟩ := h1b; exact (coloringAllowedInvariant_insertKink hF _ k o (-1)).symm
  · obtain ⟨w⟩ := h2a; exact (coloringAllowedInvariant_omega2a hF w).symm
  · obtain ⟨w⟩ := h3a; exact (coloringAllowedInvariant_omega3a hF w).symm

/-- **Theorem 3.1**: for any coloring-allowed function `F`, `coloringAllowedInvariant F` is an
invariant of oriented planar knotoids (`ReidemeisterEquiv`). -/
theorem coloringAllowedInvariant_eq_of_reidemeisterEquiv {M : Type*} [AddCommGroup M]
    {F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → M}
    (hF : IsColoringAllowed F) {n m : ℕ} {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode m} (h : ReidemeisterEquiv D D') :
    coloringAllowedInvariant F D = coloringAllowedInvariant F D' :=
  Relation.EqvGen.rec
    (motive := fun a b (_ : Relation.EqvGen PlanarReidemeisterStep a b) =>
      coloringAllowedInvariant F a.2 = coloringAllowedInvariant F b.2)
    (fun _ _ hstep => coloringAllowedInvariant_eq_of_planarReidemeisterStep hF hstep)
    (fun _ => rfl) (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h

/-- **Proposition 3.3**: every coloring-allowed invariant vanishes identically on zero-height
planar knotoid diagrams (`IsZeroHeight D`). -/
theorem coloringAllowedInvariant_eq_zero_of_isZeroHeight {M : Type*} [AddCommGroup M]
    (F : ∀ {n : ℕ}, BasedOrientedGaussCode n → Fin n → M) {n : ℕ}
    (D : BasedOrientedGaussCode n) (hZ : IsZeroHeight D) :
    coloringAllowedInvariant F D = 0 := by
  rw [coloringAllowedInvariant_def]
  exact Finset.sum_eq_zero fun c _ => by
    rw [coloringNumber_eq_zero_of_isZeroHeight D hZ c, zero_smul]

end ColoringAllowed

/-! ### Part 4: Examples 3.1–3.4 and Higher-Order Chord Index Move Laws -/

section Examples

/-- **Example 3.1**: chord degree `d(c)` is a coloring-allowed function. -/
theorem isColoringAllowed_degree :
    IsColoringAllowed (fun D c => D.degree c) where
  relabel D e c := D.chordDegree_relabel e c
  omega1 D k o ε c := degree_insertKink_castSucc D k o ε c
  omega2a_new w := w.degree_c₁_eq_c₂
  omega2a_other w c := w.degree_emb c
  omega3a_eq w c := w.degree_eq c

/-- **Example 3.1**: the degree polynomial invariant `𝒜_D^F(x) = ∑ c, u(c) x^{d(c)}`. -/
@[expose] noncomputable def polyF (D : BasedOrientedGaussCode n) : AddMonoidAlgebra ℤ ℤ :=
  coloringAllowedInvariant (fun G c => AddMonoidAlgebra.single (G.degree c) (1 : ℤ)) D

theorem polyF_def (D : BasedOrientedGaussCode n) :
    polyF D = coloringAllowedInvariant
      (fun G c => AddMonoidAlgebra.single (G.degree c) (1 : ℤ)) D := rfl

/-- **Example 3.1**: `𝒜_D^F(x)` is an oriented planar knotoid invariant. -/
theorem polyF_eq_of_reidemeisterEquiv {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode m} (h : ReidemeisterEquiv D D') :
    polyF D = polyF D' :=
  coloringAllowedInvariant_eq_of_reidemeisterEquiv isColoringAllowed_degree.single h

/-- **Example 3.2**: chord intersection index `i(c)` is a coloring-allowed function. -/
theorem isColoringAllowed_intersectionIndex :
    IsColoringAllowed (fun D c => D.intersectionIndex c) where
  relabel D e c := D.intersectionIndex_relabel e c
  omega1 D k o ε c := intersectionIndex_insertKink_castSucc D k o ε c
  omega2a_new w := w.intersectionIndex_c₁_eq_c₂
  omega2a_other w c := w.intersectionIndex_emb c
  omega3a_eq w c := w.intersectionIndex_eq c

/-- **Example 3.2**: the intersection-index polynomial invariant
`𝒜_D^G(x) = ∑ c, u(c) x^{i(c)}`. -/
@[expose] noncomputable def polyG (D : BasedOrientedGaussCode n) : AddMonoidAlgebra ℤ ℤ :=
  coloringAllowedInvariant (fun G c => AddMonoidAlgebra.single (G.intersectionIndex c) (1 : ℤ)) D

theorem polyG_def (D : BasedOrientedGaussCode n) :
    polyG D = coloringAllowedInvariant
      (fun G c => AddMonoidAlgebra.single (G.intersectionIndex c) (1 : ℤ)) D := rfl

/-- **Example 3.2**: `𝒜_D^G(x)` is an oriented planar knotoid invariant. -/
theorem polyG_eq_of_reidemeisterEquiv {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode m} (h : ReidemeisterEquiv D D') :
    polyG D = polyG D' :=
  coloringAllowedInvariant_eq_of_reidemeisterEquiv isColoringAllowed_intersectionIndex.single h

/-! #### `Ω₁`, `Ω₂a`, `Ω₃a` Laws for `nthDegree` and `nthGIndex` -/

private theorem phaseRingEvalOne_phaseRingCast {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : PhaseRing m₁) :
    phaseRingEvalOne m₂ (phaseRingCast h p) = phaseRingEvalOne m₁ p := by
  subst h; simp

private theorem phaseRingEvalOne_nthGIndex (D : BasedOrientedGaussCode n) (k : ℕ)
    (c : Fin n) :
    phaseRingEvalOne (D.degree c).natAbs (D.nthGIndex k c) = D.nthDegree k c := by
  simp only [nthGIndex_def, nthDegree_def, Algebra.smul_def, map_sub, map_sum, map_mul,
    phaseRingEvalOne_algebraMap, phaseRingEvalOne_phaseVar, mul_one]

theorem nthGIndex_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (m : ℕ) (c : Fin n) :
    (D.insertKink k o ε).nthGIndex m c.castSucc =
      phaseRingCast (congrArg Int.natAbs (degree_insertKink_castSucc D k o ε c).symm)
        (D.nthGIndex m c) := by
  simp only [nthGIndex_def, nthRightFinset_def, nthLeftFinset_def, Finset.sum_filter,
    map_sub, map_sum, phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar,
    Fin.sum_univ_castSucc]
  simp only [not_pointsRight_insertKink_castSucc_last,
    not_pointsLeft_insertKink_castSucc_last, false_and, ↓reduceIte, add_zero,
    pointsRight_insertKink_castSucc, pointsLeft_insertKink_castSucc,
    degree_insertKink_castSucc, sign_insertKink_castSucc]

theorem nthDegree_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (m : ℕ) (c : Fin n) :
    (D.insertKink k o ε).nthDegree m c.castSucc = D.nthDegree m c := by
  have h := congrArg (phaseRingEvalOne ((D.insertKink k o ε).degree c.castSucc).natAbs)
    (nthGIndex_insertKink_castSucc D k o ε m c)
  simpa [phaseRingEvalOne_nthGIndex, phaseRingEvalOne_phaseRingCast] using h

namespace Omega2aWitness

variable {D : BasedOrientedGaussCode n} {D' : BasedOrientedGaussCode (n + 2)}
  (w : Omega2aWitness D D')

theorem nthGIndex_emb (m : ℕ) (c : Fin n) :
    D'.nthGIndex m (w.crossEmb c) =
      phaseRingCast (congrArg Int.natAbs (w.degree_emb c).symm) (D.nthGIndex m c) := by
  rw [D'.nthGIndex_def, D.nthGIndex_def]
  simp only [nthRightFinset_def, nthLeftFinset_def, Finset.sum_filter, map_sub, map_sum,
    phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar]
  rw [w.sum_eq, w.sum_eq]
  simp only [w.degree_c₁_eq_c₂, w.sign_c₂, Units.val_neg, w.pointsRight_emb_c₁_iff_c₂,
    w.pointsLeft_emb_c₁_iff_c₂, w.pointsRight_emb, w.pointsLeft_emb, w.degree_emb, w.sign_emb]
  split_ifs <;> simp

theorem nthDegree_emb (m : ℕ) (c : Fin n) :
    D'.nthDegree m (w.crossEmb c) = D.nthDegree m c := by
  have h := congrArg (phaseRingEvalOne (D'.degree (w.crossEmb c)).natAbs) (w.nthGIndex_emb m c)
  simpa [phaseRingEvalOne_nthGIndex, phaseRingEvalOne_phaseRingCast] using h

theorem nthGIndex_c₁_eq_c₂ (m : ℕ) :
    D'.nthGIndex m w.c₁ =
      phaseRingCast (congrArg Int.natAbs w.degree_c₁_eq_c₂.symm) (D'.nthGIndex m w.c₂) := by
  rw [D'.nthGIndex_def, D'.nthGIndex_def]
  simp only [nthRightFinset_def, nthLeftFinset_def, Finset.sum_filter, map_sub, map_sum,
    phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar]
  rw [w.sum_eq, w.sum_eq, w.sum_eq, w.sum_eq]
  simp only [D'.not_pointsRight_self, D'.not_pointsLeft_self, false_and, ↓reduceIte,
    w.pointsLeft_c₁_c₂, w.not_pointsRight_c₁_c₂, w.pointsRight_c₂_c₁, w.not_pointsLeft_c₂_c₁,
    w.pointsRight_c₁_emb_iff_c₂, w.pointsLeft_c₁_emb_iff_c₂,
    w.degree_c₁_eq_c₂, w.sign_c₂, Units.val_neg, true_and]
  have hpow : (phaseVar (-D'.degree w.c₂) : PhaseRing (D'.degree w.c₁).natAbs) =
      phaseVar (D'.degree w.c₂) := by
    have heq : (-D'.degree w.c₂ : ℤ) = D'.degree w.c₂ + D'.degree w.c₁ * (-2) := by
      rw [w.degree_c₁_eq_c₂]; ring
    exact heq ▸ phaseVar_add_mul_natAbs (D'.degree w.c₂) (-2)
  rw [hpow]
  split_ifs <;> ring

theorem nthDegree_c₁_eq_c₂ (m : ℕ) :
    D'.nthDegree m w.c₁ = D'.nthDegree m w.c₂ := by
  have h := congrArg (phaseRingEvalOne (D'.degree w.c₁).natAbs) (w.nthGIndex_c₁_eq_c₂ m)
  simpa [phaseRingEvalOne_nthGIndex, phaseRingEvalOne_phaseRingCast] using h

end Omega2aWitness

private theorem phaseVar_mod_eq {d a b q : ℤ} (h : a = b + d * q) :
    (phaseVar a : PhaseRing d.natAbs) = phaseVar b :=
  h ▸ phaseVar_add_mul_natAbs b q

namespace Omega3aWitness

variable {D D' : BasedOrientedGaussCode n} (w : Omega3aWitness D D')

private theorem gcd_deg1_deg2 :
    (D.degree w.c₁).gcd (D.degree w.c₂) = (D.degree w.c₁).gcd (D.degree w.c₃) := by
  rw [w.degree_c₂_eq_add]
  exact Int.gcd_self_add_right (D.degree w.c₁) (D.degree w.c₃)

private theorem gcd_deg2_deg1 :
    (D.degree w.c₂).gcd (D.degree w.c₁) = (D.degree w.c₂).gcd (D.degree w.c₃) := by
  rw [w.degree_c₂_eq_add]
  calc (D.degree w.c₁ + D.degree w.c₃).gcd (D.degree w.c₁)
      = (D.degree w.c₁).gcd (D.degree w.c₁ + D.degree w.c₃) := Int.gcd_comm _ _
    _ = (D.degree w.c₁).gcd (D.degree w.c₃) := Int.gcd_self_add_right _ _
    _ = (D.degree w.c₃).gcd (D.degree w.c₁) := Int.gcd_comm _ _
    _ = (D.degree w.c₃).gcd (D.degree w.c₃ + D.degree w.c₁) := (Int.gcd_self_add_right _ _).symm
    _ = (D.degree w.c₁ + D.degree w.c₃).gcd (D.degree w.c₃) := by rw [Int.gcd_comm, add_comm]

private theorem gcd_deg3_deg1 :
    (D.degree w.c₃).gcd (D.degree w.c₁) = (D.degree w.c₃).gcd (D.degree w.c₂) := by
  rw [w.degree_c₂_eq_add, add_comm]
  exact (Int.gcd_self_add_right (D.degree w.c₃) (D.degree w.c₁)).symm

private theorem local_sides_full :
    ((D.pointsRight w.c₁ w.c₂ ∧ ¬ D.pointsLeft w.c₁ w.c₂ ∧
      D.pointsRight w.c₁ w.c₃ ∧ ¬ D.pointsLeft w.c₁ w.c₃ ∧
      D.pointsRight w.c₂ w.c₃ ∧ ¬ D.pointsLeft w.c₂ w.c₃ ∧
      D.pointsLeft w.c₂ w.c₁ ∧ ¬ D.pointsRight w.c₂ w.c₁ ∧
      D.pointsLeft w.c₃ w.c₁ ∧ ¬ D.pointsRight w.c₃ w.c₁ ∧
      D.pointsLeft w.c₃ w.c₂ ∧ ¬ D.pointsRight w.c₃ w.c₂) ∧
     (¬ D'.pointsRight w.c₁ w.c₂ ∧ ¬ D'.pointsLeft w.c₁ w.c₂ ∧
      ¬ D'.pointsRight w.c₁ w.c₃ ∧ ¬ D'.pointsLeft w.c₁ w.c₃ ∧
      ¬ D'.pointsRight w.c₂ w.c₃ ∧ ¬ D'.pointsLeft w.c₂ w.c₃ ∧
      ¬ D'.pointsRight w.c₂ w.c₁ ∧ ¬ D'.pointsLeft w.c₂ w.c₁ ∧
      ¬ D'.pointsRight w.c₃ w.c₁ ∧ ¬ D'.pointsLeft w.c₃ w.c₁ ∧
      ¬ D'.pointsRight w.c₃ w.c₂ ∧ ¬ D'.pointsLeft w.c₃ w.c₂)) ∨
    ((¬ D.pointsRight w.c₁ w.c₂ ∧ ¬ D.pointsLeft w.c₁ w.c₂ ∧
      ¬ D.pointsRight w.c₁ w.c₃ ∧ ¬ D.pointsLeft w.c₁ w.c₃ ∧
      ¬ D.pointsRight w.c₂ w.c₃ ∧ ¬ D.pointsLeft w.c₂ w.c₃ ∧
      ¬ D.pointsRight w.c₂ w.c₁ ∧ ¬ D.pointsLeft w.c₂ w.c₁ ∧
      ¬ D.pointsRight w.c₃ w.c₁ ∧ ¬ D.pointsLeft w.c₃ w.c₁ ∧
      ¬ D.pointsRight w.c₃ w.c₂ ∧ ¬ D.pointsLeft w.c₃ w.c₂) ∧
     (¬ D'.pointsRight w.c₁ w.c₂ ∧ D'.pointsLeft w.c₁ w.c₂ ∧
      ¬ D'.pointsRight w.c₁ w.c₃ ∧ D'.pointsLeft w.c₁ w.c₃ ∧
      ¬ D'.pointsRight w.c₂ w.c₃ ∧ D'.pointsLeft w.c₂ w.c₃ ∧
      D'.pointsRight w.c₂ w.c₁ ∧ ¬ D'.pointsLeft w.c₂ w.c₁ ∧
      D'.pointsRight w.c₃ w.c₁ ∧ ¬ D'.pointsLeft w.c₃ w.c₁ ∧
      D'.pointsRight w.c₃ w.c₂ ∧ ¬ D'.pointsLeft w.c₃ w.c₂)) := by
  have sym : ∀ (G : BasedOrientedGaussCode n) {a b : Fin n},
      (G.pointsRight a b → G.pointsLeft b a ∧ ¬ G.pointsRight b a) ∧
      (G.pointsLeft a b → G.pointsRight b a ∧ ¬ G.pointsLeft b a) ∧
      (¬ G.pointsRight a b ∧ ¬ G.pointsLeft a b →
        ¬ G.pointsRight b a ∧ ¬ G.pointsLeft b a) := by
    intro G a b
    refine ⟨fun h => ?_, fun h => ?_, fun ⟨hr, hl⟩ => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have hl' := (G.pointsLeft_iff_pointsRight b a).mpr h
      exact ⟨hl', fun hr' => G.not_pointsLeft_of_pointsRight hr' hl'⟩
    · have hr' := (G.pointsRight_iff_pointsLeft b a).mpr h
      exact ⟨hr', G.not_pointsLeft_of_pointsRight hr'⟩
    · exact hl ((G.pointsLeft_iff_pointsRight a b).mpr h)
    · exact hr ((G.pointsRight_iff_pointsLeft a b).mpr h)
  rcases w.local_relations_dichotomy with ⟨hD, hD'⟩ | ⟨hD, hD'⟩
  · have a1 := (sym D).1 hD.1; have a2 := (sym D).1 hD.2.2.1
    have a3 := (sym D).1 hD.2.2.2.2.1
    have b1 := (sym D').2.2 ⟨hD'.1, hD'.2.1⟩; have b2 := (sym D').2.2 ⟨hD'.2.2.1, hD'.2.2.2.1⟩
    have b3 := (sym D').2.2 ⟨hD'.2.2.2.2.1, hD'.2.2.2.2.2⟩
    exact Or.inl ⟨⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2,
      a1.1, a1.2, a2.1, a2.2, a3.1, a3.2⟩,
      ⟨hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2.1, hD'.2.2.2.2.1, hD'.2.2.2.2.2,
      b1.1, b1.2, b2.1, b2.2, b3.1, b3.2⟩⟩
  · have a1 := (sym D).2.2 ⟨hD.1, hD.2.1⟩; have a2 := (sym D).2.2 ⟨hD.2.2.1, hD.2.2.2.1⟩
    have a3 := (sym D).2.2 ⟨hD.2.2.2.2.1, hD.2.2.2.2.2⟩
    have b1 := (sym D').2.1 hD'.2.1; have b2 := (sym D').2.1 hD'.2.2.2.1
    have b3 := (sym D').2.1 hD'.2.2.2.2.2
    exact Or.inr ⟨⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2,
      a1.1, a1.2, a2.1, a2.2, a3.1, a3.2⟩,
      ⟨hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2.1, hD'.2.2.2.2.1, hD'.2.2.2.2.2,
      b1.1, b1.2, b2.1, b2.2, b3.1, b3.2⟩⟩

include w in
theorem nthGIndex_eq (m : ℕ) (c : Fin n) :
    D'.nthGIndex m c =
      phaseRingCast (congrArg Int.natAbs (w.degree_eq c).symm) (D.nthGIndex m c) := by
  have hs1 : D'.sign w.c₁ = 1 := w.sign_eq ▸ w.sign_c₁
  have hs2 : D'.sign w.c₂ = -1 := w.sign_eq ▸ w.sign_c₂
  have hs3 : D'.sign w.c₃ = 1 := w.sign_eq ▸ w.sign_c₃
  have hdeg_rel := w.degree_c₂_eq_add
  rw [D'.nthGIndex_def, D.nthGIndex_def]
  simp only [nthRightFinset_def, nthLeftFinset_def, Finset.sum_filter, map_sub, map_sum,
    phaseRingCast_ite_zero, map_zsmul, phaseRingCast_phaseVar]
  have hrest : ∀ x : Fin n,
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        (if D'.pointsRight x e ∧ Int.gcd (D'.degree x) (D'.degree e) = m then
          ((D'.sign e : ℤˣ) : ℤ) • (phaseVar (D'.degree e) :
            PhaseRing (D'.degree c).natAbs) else 0)) =
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        (if D.pointsRight x e ∧ Int.gcd (D.degree x) (D.degree e) = m then
          ((D.sign e : ℤˣ) : ℤ) • (phaseVar (D.degree e) :
            PhaseRing (D'.degree c).natAbs) else 0)) ∧
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        (if D'.pointsLeft x e ∧ Int.gcd (D'.degree x) (D'.degree e) = m then
          ((D'.sign e : ℤˣ) : ℤ) • (phaseVar (-D'.degree e) :
            PhaseRing (D'.degree c).natAbs) else 0)) =
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        (if D.pointsLeft x e ∧ Int.gcd (D.degree x) (D.degree e) = m then
          ((D.sign e : ℤˣ) : ℤ) • (phaseVar (-D.degree e) :
            PhaseRing (D'.degree c).natAbs) else 0)) := by
    intro x
    constructor <;> refine Finset.sum_congr rfl fun e he => ?_ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    · simp only [w.pointsRight_triple_other x e he.1 he.2.1 he.2.2, w.degree_eq, w.sign_eq]
    · simp only [w.pointsLeft_triple_other x e he.1 he.2.1 he.2.2, w.degree_eq, w.sign_eq]
  rcases w.local_sides_full with ⟨hD, hD'⟩ | ⟨hD, hD'⟩
  · by_cases h1 : c = w.c₁
    · subst h1
      rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₁).1, (hrest w.c₁).2]
      have hdeg : (phaseVar (D.degree w.c₂) : PhaseRing (D'.degree w.c₁).natAbs) =
          phaseVar (D.degree w.c₃) :=
        w.degree_eq w.c₁ ▸ phaseVar_mod_eq (q := 1) (by omega)
      simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
        D'.not_pointsLeft_self, false_and, true_and, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1,
        hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2.1, w.degree_eq, w.sign_c₂, w.sign_c₃, ↓reduceIte,
        Units.val_one, Units.val_neg, w.gcd_deg1_deg2, hdeg]
      split_ifs <;> simp
    · by_cases h2 : c = w.c₂
      · subst h2
        rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₂).1, (hrest w.c₂).2]
        have hdeg : (phaseVar (-D.degree w.c₁) : PhaseRing (D'.degree w.c₂).natAbs) =
            phaseVar (D.degree w.c₃) :=
          w.degree_eq w.c₂ ▸ phaseVar_mod_eq (q := -1) (by omega)
        simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
          D'.not_pointsLeft_self, false_and, true_and, hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.1,
          hD.2.2.2.2.1, hD.2.2.2.2.2, hD'.2.2.2.2.2.2.1, hD'.2.2.2.2.2.2.2.1, hD'.2.2.2.2.1,
          hD'.2.2.2.2.2, w.degree_eq, w.sign_c₁, w.sign_c₃, ↓reduceIte, Units.val_one,
          w.gcd_deg2_deg1, hdeg]
        split_ifs <;> simp
      · by_cases h3 : c = w.c₃
        · subst h3
          rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₃).1, (hrest w.c₃).2]
          have hdeg : (phaseVar (-D.degree w.c₂) : PhaseRing (D'.degree w.c₃).natAbs) =
              phaseVar (-D.degree w.c₁) :=
            w.degree_eq w.c₃ ▸ phaseVar_mod_eq (q := -1) (by omega)
          simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
            D'.not_pointsLeft_self, false_and, true_and, hD.2.2.2.2.2.2.2.2.1,
            hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.2,
            hD'.2.2.2.2.2.2.2.2.1, hD'.2.2.2.2.2.2.2.2.2.1, hD'.2.2.2.2.2.2.2.2.2.2.1,
            hD'.2.2.2.2.2.2.2.2.2.2.2, w.degree_eq, w.sign_c₁, w.sign_c₂, ↓reduceIte,
            Units.val_one, Units.val_neg, w.gcd_deg3_deg1, hdeg]
          split_ifs <;> simp
        · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
          · simp only [w.pointsRight_other c e h1 h2 h3, w.degree_eq, w.sign_eq]
          · simp only [w.pointsLeft_other c e h1 h2 h3, w.degree_eq, w.sign_eq]
  · by_cases h1 : c = w.c₁
    · subst h1
      rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₁).1, (hrest w.c₁).2]
      have hdeg : (phaseVar (-D.degree w.c₂) : PhaseRing (D'.degree w.c₁).natAbs) =
          phaseVar (-D.degree w.c₃) :=
        w.degree_eq w.c₁ ▸ phaseVar_mod_eq (q := -1) (by omega)
      simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
        D'.not_pointsLeft_self, false_and, true_and, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1,
        hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2.1, w.degree_eq, hs2, hs3, ↓reduceIte,
        Units.val_one, Units.val_neg, w.gcd_deg1_deg2, hdeg]
      split_ifs <;> simp
    · by_cases h2 : c = w.c₂
      · subst h2
        rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₂).1, (hrest w.c₂).2]
        have hdeg : (phaseVar (D.degree w.c₁) : PhaseRing (D'.degree w.c₂).natAbs) =
            phaseVar (-D.degree w.c₃) :=
          w.degree_eq w.c₂ ▸ phaseVar_mod_eq (q := 1) (by omega)
        simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
          D'.not_pointsLeft_self, false_and, true_and, hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.1,
          hD.2.2.2.2.1, hD.2.2.2.2.2, hD'.2.2.2.2.2.2.1, hD'.2.2.2.2.2.2.2.1, hD'.2.2.2.2.1,
          hD'.2.2.2.2.2, w.degree_eq, hs1, hs3, ↓reduceIte, Units.val_one,
          w.gcd_deg2_deg1, hdeg]
        split_ifs <;> simp
      · by_cases h3 : c = w.c₃
        · subst h3
          rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₃).1, (hrest w.c₃).2]
          have hdeg : (phaseVar (D.degree w.c₂) : PhaseRing (D'.degree w.c₃).natAbs) =
              phaseVar (D.degree w.c₁) :=
            w.degree_eq w.c₃ ▸ phaseVar_mod_eq (q := 1) (by omega)
          simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
            D'.not_pointsLeft_self, false_and, true_and, hD.2.2.2.2.2.2.2.2.1,
            hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.2,
            hD'.2.2.2.2.2.2.2.2.1, hD'.2.2.2.2.2.2.2.2.2.1, hD'.2.2.2.2.2.2.2.2.2.2.1,
            hD'.2.2.2.2.2.2.2.2.2.2.2, w.degree_eq, hs1, hs2, ↓reduceIte,
            Units.val_one, Units.val_neg, w.gcd_deg3_deg1, hdeg]
          split_ifs <;> simp
        · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
          · simp only [w.pointsRight_other c e h1 h2 h3, w.degree_eq, w.sign_eq]
          · simp only [w.pointsLeft_other c e h1 h2 h3, w.degree_eq, w.sign_eq]

include w in
theorem nthDegree_eq (m : ℕ) (c : Fin n) :
    D'.nthDegree m c = D.nthDegree m c := by
  have h := congrArg (phaseRingEvalOne (D'.degree c).natAbs) (w.nthGIndex_eq m c)
  simpa [phaseRingEvalOne_nthGIndex, phaseRingEvalOne_phaseRingCast] using h

end Omega3aWitness

theorem isColoringAllowed_nthDegree (k : ℕ) :
    IsColoringAllowed (fun D c => D.nthDegree k c) where
  relabel D e c := D.nthDegree_relabel e k c
  omega1 D j o ε c := nthDegree_insertKink_castSucc D j o ε k c
  omega2a_new w := w.nthDegree_c₁_eq_c₂ k
  omega2a_other w c := w.nthDegree_emb k c
  omega3a_eq w c := w.nthDegree_eq k c

theorem isColoringAllowed_ofPhaseRing_nthGIndex (k : ℕ) :
    IsColoringAllowed (fun D c => ofPhaseRing (D.nthGIndex k c)) where
  relabel D e c := by simp [D.nthGIndex_relabel e k c]
  omega1 D j o ε c := by simp [nthGIndex_insertKink_castSucc D j o ε k c]
  omega2a_new w := by simp [w.nthGIndex_c₁_eq_c₂ k]
  omega2a_other w c := by simp [w.nthGIndex_emb k c]
  omega3a_eq w c := by simp [w.nthGIndex_eq k c]

/-- Uniform strict upper bound on `gcd(d(c), d(e))` across all crossings `c, e` of `D`. -/
@[expose] noncomputable def degreeBound (D : BasedOrientedGaussCode n) : ℕ :=
  ∑ e : Fin n, (D.degree e).natAbs + 1

theorem degreeBound_def (D : BasedOrientedGaussCode n) :
    degreeBound D = ∑ e : Fin n, (D.degree e).natAbs + 1 := rfl

private theorem gcd_degree_lt_degreeBound (D : BasedOrientedGaussCode n) (c e : Fin n) :
    Int.gcd (D.degree c) (D.degree e) < degreeBound D := by
  have hle : ∀ x : Fin n, (D.degree x).natAbs ≤ ∑ y : Fin n, (D.degree y).natAbs := fun x =>
    Finset.single_le_sum (fun y _ => Nat.zero_le (D.degree y).natAbs) (Finset.mem_univ x)
  rw [degreeBound_def]
  by_cases hc : D.degree c = 0
  · have hgcd : Int.gcd (D.degree c) (D.degree e) = (D.degree e).natAbs := by simp [hc]
    have := hle e; omega
  · have hgcd : Int.gcd (D.degree c) (D.degree e) ≤ (D.degree c).natAbs :=
      Int.gcd_le_natAbs_left (D.degree e) hc
    have := hle c; omega

theorem nthRightFinset_eq_empty_of_le (D : BasedOrientedGaussCode n) {k : ℕ}
    (hk : degreeBound D ≤ k) (c : Fin n) :
    D.nthRightFinset k c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_nthRightFinset] at he
  have hlt := gcd_degree_lt_degreeBound D c e
  omega

theorem nthLeftFinset_eq_empty_of_le (D : BasedOrientedGaussCode n) {k : ℕ}
    (hk : degreeBound D ≤ k) (c : Fin n) :
    D.nthLeftFinset k c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_nthLeftFinset] at he
  have hlt := gcd_degree_lt_degreeBound D c e
  omega

theorem nthDegree_eq_zero_of_le (D : BasedOrientedGaussCode n) {k : ℕ}
    (hk : degreeBound D ≤ k) (c : Fin n) :
    D.nthDegree k c = 0 := by
  rw [nthDegree_def, nthRightFinset_eq_empty_of_le D hk c, nthLeftFinset_eq_empty_of_le D hk c]
  simp

theorem nthGIndex_eq_zero_of_le (D : BasedOrientedGaussCode n) {k : ℕ}
    (hk : degreeBound D ≤ k) (c : Fin n) :
    D.nthGIndex k c = 0 := by
  rw [nthGIndex_def, nthRightFinset_eq_empty_of_le D hk c, nthLeftFinset_eq_empty_of_le D hk c]
  simp

/-- **Example 3.3**: the `k`-th index monomial `x^{g_c^k(v)}` in `AddMonoidAlgebra ℤ PhaseValue`. -/
@[expose] noncomputable def funH (D : BasedOrientedGaussCode n) (c : Fin n) (k : ℕ) :
    AddMonoidAlgebra ℤ PhaseValue :=
  AddMonoidAlgebra.single (ofPhaseRing (D.nthGIndex k c)) 1

theorem funH_def (D : BasedOrientedGaussCode n) (c : Fin n) (k : ℕ) :
    funH D c k = AddMonoidAlgebra.single (ofPhaseRing (D.nthGIndex k c)) 1 := rfl

/-- **Example 3.3**: the family `funH` is coloring-allowed in the sense that for each `k : ℕ`,
`fun D c => funH D c k` is coloring-allowed. -/
theorem isColoringAllowed_funH (k : ℕ) :
    IsColoringAllowed (fun D c => funH D c k) :=
  (isColoringAllowed_ofPhaseRing_nthGIndex k).single

theorem coloringAllowedInvariant_funH_eq_zero_of_le (D : BasedOrientedGaussCode n) {k : ℕ}
    (hk : degreeBound D ≤ k) :
    coloringAllowedInvariant (fun G c => funH G c k) D = 0 := by
  rw [coloringAllowedInvariant_def]
  have hfun : ∀ c : Fin n, funH D c k = AddMonoidAlgebra.single (ofInt 0) 1 := fun c => by
    rw [funH_def, nthGIndex_eq_zero_of_le D hk c, ofPhaseRing_zero]
  simp_rw [hfun, ← Finset.sum_smul, sum_coloringNumber_eq_zero, zero_smul]

/-- **Example 3.3**: the bivariate/phase invariant
`𝒜_D^H(x, y, v) = ∑_{n ∈ ℕ} ∑_{c ∈ C(D)} u(c) x^{g_c^n(v)} y^n`, truncated at `degreeBound D`. -/
@[expose] noncomputable def polyH (D : BasedOrientedGaussCode n) :
    AddMonoidAlgebra ℤ (PhaseValue × ℕ) :=
  ∑ k ∈ Finset.range (degreeBound D),
    coloringAllowedInvariant
      (fun G c => AddMonoidAlgebra.single (ofPhaseRing (G.nthGIndex k c), k) (1 : ℤ)) D

theorem polyH_def (D : BasedOrientedGaussCode n) :
    polyH D = ∑ k ∈ Finset.range (degreeBound D),
      coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (ofPhaseRing (G.nthGIndex k c), k) (1 : ℤ)) D := rfl

theorem polyH_eq_sum_range_of_le (D : BasedOrientedGaussCode n) {N : ℕ}
    (hN : degreeBound D ≤ N) :
    polyH D = ∑ k ∈ Finset.range N,
      coloringAllowedInvariant
        (fun G c => AddMonoidAlgebra.single (ofPhaseRing (G.nthGIndex k c), k) (1 : ℤ)) D := by
  rw [polyH_def]
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk => ?_
  have hle : degreeBound D ≤ k := by rwa [Finset.mem_range, not_lt] at hk
  rw [coloringAllowedInvariant_def]
  have hterm : ∀ c : Fin n,
      (AddMonoidAlgebra.single (ofPhaseRing (D.nthGIndex k c), k) (1 : ℤ)) =
        AddMonoidAlgebra.single (ofInt 0, k) (1 : ℤ) := fun c => by
    rw [nthGIndex_eq_zero_of_le D hle c, ofPhaseRing_zero]
  simp_rw [hterm, ← Finset.sum_smul, sum_coloringNumber_eq_zero, zero_smul]

/-- **Example 3.3**: `𝒜_D^H(x, y, v)` is an oriented planar knotoid invariant. -/
theorem polyH_eq_of_reidemeisterEquiv {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode m} (h : ReidemeisterEquiv D D') :
    polyH D = polyH D' := by
  rw [polyH_eq_sum_range_of_le D (le_max_left (degreeBound D) (degreeBound D')),
    polyH_eq_sum_range_of_le D' (le_max_right (degreeBound D) (degreeBound D'))]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact coloringAllowedInvariant_eq_of_reidemeisterEquiv
    ((isColoringAllowed_ofPhaseRing_nthGIndex k).comp
      (fun a => AddMonoidAlgebra.single (a, k) (1 : ℤ))) h

/-- **Example 3.4**: the multi-index exponent vector `k ↦ d_k(c)` in `ℕ →₀ ℤ`. -/
@[expose] noncomputable def monomialM (D : BasedOrientedGaussCode n) (c : Fin n) : ℕ →₀ ℤ :=
  Finsupp.onFinset (Finset.range (degreeBound D)) (fun k => D.nthDegree k c) <| by
    intro k hk
    rw [Finset.mem_range]
    by_contra! hle
    exact hk (nthDegree_eq_zero_of_le D hle c)

@[simp]
theorem monomialM_apply (D : BasedOrientedGaussCode n) (c : Fin n) (k : ℕ) :
    monomialM D c k = D.nthDegree k c :=
  Finsupp.onFinset_apply

/-- **Example 3.4**: the exponent vector `monomialM` is coloring-allowed. -/
theorem isColoringAllowed_monomialM :
    IsColoringAllowed (fun D c => monomialM D c) where
  relabel D e c := by ext k; simp [D.nthDegree_relabel e k c]
  omega1 D j o ε c := by ext k; simp [nthDegree_insertKink_castSucc D j o ε k c]
  omega2a_new w := by ext k; simp [w.nthDegree_c₁_eq_c₂ k]
  omega2a_other w c := by ext k; simp [w.nthDegree_emb k c]
  omega3a_eq w c := by ext k; simp [w.nthDegree_eq k c]

/-- **Example 3.4**: the infinite-variable Laurent polynomial invariant
`𝒜_D^M(x₀, x₁, …) = ∑_{c ∈ C(D)} u(c) ∏_{k=0}^∞ x_k^{d_k(c)}`. -/
@[expose] noncomputable def polyM (D : BasedOrientedGaussCode n) : AddMonoidAlgebra ℤ (ℕ →₀ ℤ) :=
  coloringAllowedInvariant (fun G c => AddMonoidAlgebra.single (monomialM G c) (1 : ℤ)) D

theorem polyM_def (D : BasedOrientedGaussCode n) :
    polyM D = coloringAllowedInvariant
      (fun G c => AddMonoidAlgebra.single (monomialM G c) (1 : ℤ)) D := rfl

/-- **Example 3.4**: `𝒜_D^M(x₀, x₁, …)` is an oriented planar knotoid invariant. -/
theorem polyM_eq_of_reidemeisterEquiv {D : BasedOrientedGaussCode n}
    {D' : BasedOrientedGaussCode m} (h : ReidemeisterEquiv D D') :
    polyM D = polyM D' :=
  coloringAllowedInvariant_eq_of_reidemeisterEquiv isColoringAllowed_monomialM.single h

end Examples

end Papers.arxiv_2606_10362
