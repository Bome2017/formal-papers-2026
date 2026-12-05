module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fariha Iftikhar, Gábor P. Nagy,
   "Enumeration of Nilpotent Loops by Orbit Counting", arXiv:2602.17788v1,
   https://arxiv.org/abs/2602.17788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17788.Basic
public import Papers.arxiv_2602_17788.CocyclesAndAffineGroup

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel

/-!
# Restricted Cocycle Subspaces and Stabilizer Orbits

Formalization of the first half of Section 6 (`sec:exact-extensions`) of
*Enumeration of Nilpotent Loops by Orbit Counting* (`arXiv:2602.17788v1`), bridging `\boldQ(F, A)`
(`QClass F A`) and cocycle orbits (`CentralExtClass F A`), proving Lemma 6.1 (centrality and
torsion-order equations `(6)`–`(7)`), constructing the restricted cocycle subspaces
`C(F, p^d, z)` and the stabilizer `Aut*(F, p^d, z)`, proving Lemma `lem:restricted-ext` (i)–(iv),
and defining the restricted orbit space `\boldO(F, p^d, z)`.

## Main declarations

- `qClassEquivCentralExtClass`, `natCard_qClass_eq`, `qClassPrimePowEquivOrbits`: isomorphism
  between `QClass F A` and `CentralExtClass F A` and orbit bijection for `\boldQ(F, p^d)`.
- `RestrictedCentralConds`, `RestrictedOrderCond`, `cartesianLoop_mem_center_iff`,
  `cartesianLoop_mem_centerTorsionSet_iff`, `errata_lemma6_1_ii_counterexample`: centrality and
  torsion-order equations `(6)`–`(7)` characterizing `Z(X(F, A, θ))` and `Z_p(X(F, p^d, θ))`.
- `restrictedCocycles`, `restrictedCocycles_eq_of_zpowers_eq`, `restrictedCocycles_powLeft_eq`:
  restricted cocycle submodule `C(F, p^d, z)` and cyclic-subgroup invariance.
- `coboundaryMap_mem_restrictedCocycles`, `actCocycle_mem_restrictedCocycles_iff`,
  `image_actCocycle_restrictedCocycles`, `actCocycle_mem_iUnion_restrictedCocycles_iff`:
  Lemma `lem:restricted-ext` (i)–(iii).
- `mem_qNonexact_symm_mk_iff`, `mem_qExactStretched_of_iff`, `orbitMeetsRestrictedCocycles`,
  `qExactStretchedEquivOrbits`: characterizations of `\boldQnonexact(F, p^d)` and
  `\boldQexact(F, p^d; r-stretched)` via cocycle orbits.
- `AutStarStab`, `mulActionOppositeRestrictedCocycles`, `OOrbits`, `oorbitsToOrbits`:
  stabilizer subgroup `Aut*(F, p^d, z)` (`lem:restricted-ext`(iv)) and restricted orbits
  `\boldO(F, p^d, z)`.

## Source correspondence

Corresponds to Section 6 (`sec:exact-extensions`) up through `\boldO(F, p^d, z)` in
`main.tex` (`arXiv:2602.17788v1`):
- Bridge with Section 2 & 4: `qClassEquivCentralExtClass`, `qClassPrimePowEquivOrbits`.
- Lemma 6.1 (`eq:theta-central`, `eq:theta-order-p`): `cartesianLoop_mem_center_iff`,
  `cartesianLoop_mem_centerTorsionSet_iff`.
- Definition `def:nonexact-cocycle` and Lemma `lem:restricted-ext`: `restrictedCocycles`,
  `AutStarStab`, `coboundaryMap_mem_restrictedCocycles`,
  `image_actCocycle_restrictedCocycles`, `actCocycle_mem_iUnion_restrictedCocycles_iff`, `OOrbits`.
- Lemma 6.1(ii) states `(z, a) ∈ Z_p(L)` iff `z ∈ Z_p(F)` and `(7)`, omitting `(6)`
  (`(z, a) ∈ Z(L)`); `cartesianLoop_mem_centerTorsionSet_iff` includes `(6)`, and
  `errata_lemma6_1_ii_counterexample` exhibits a counterexample on `C_2 × C_2`.
-/

@[expose] public section

namespace Papers.arxiv_2602_17788

/-! ### 1. Bridge Between `QClass`, `CentralExtClass`, and Cocycle Orbits -/

section ClassBridge

/-- Canonical equivalence identifying `QClass F A` (`Basic.lean`) with `CentralExtClass F A`
(`CocyclesAndAffineGroup.lean`). -/
noncomputable def qClassEquivCentralExtClass (F : Type*) [Loop F] [Finite F]
    (A : Type*) [AddCommGroup A] [Finite A] : QClass F A ≃ CentralExtClass F A where
  toFun := Quotient.lift
    (fun P ↦ CentralExtClass.ofLoop P.loop.Carrier P.sub P.isSubloop P.subset_center
      P.sub_iso P.quot_iso)
    fun P₁ P₂ h ↦ by
      rcases h with ⟨φ, hφ⟩
      exact (CentralExtClass.ofLoop_eq_ofLoop_iff P₁.isSubloop P₂.isSubloop P₁.subset_center
        P₂.subset_center P₁.sub_iso P₂.sub_iso P₁.quot_iso P₂.quot_iso).mpr ⟨φ, hφ⟩
  invFun := Quotient.lift
    (fun E ↦ QClass.of E.Carrier E.centerSubloop E.isSubloop E.subset_center E.center_equiv
      E.quotient_equiv)
    fun E₁ E₂ h ↦
      (QClass.of_eq_iff E₁.centerSubloop E₂.centerSubloop E₁.isSubloop E₁.subset_center
        E₁.center_equiv E₁.quotient_equiv E₂.isSubloop E₂.subset_center E₂.center_equiv
        E₂.quotient_equiv).mpr ((CentralExtPair.equiv_iff).mp h)
  left_inv := Quotient.ind fun P ↦ by
    change Quotient.lift _ _
      (CentralExtClass.ofLoop P.loop.Carrier P.sub P.isSubloop P.subset_center P.sub_iso
        P.quot_iso) = Quotient.mk (bundledCentralExtPairSetoid F A) P
    let L := BundledCentralExtPair.of P.loop.Carrier P.sub P.isSubloop P.subset_center P.sub_iso
      P.quot_iso
    let _ : Loop L.loop.Carrier := L.loop.instLoop
    obtain ⟨θ, φ, hφ⟩ := exists_cartesianLoop_iso_of_quotientEquiv P.isSubloop P.subset_center
      P.sub_iso.some P.quot_iso.some
    have hloop : CentralExtClass.ofLoop P.loop.Carrier P.sub P.isSubloop P.subset_center P.sub_iso
        P.quot_iso = CentralExtClass.ofLoop (CartesianLoop θ) (CartesianLoop.centerSubloop θ)
          (CartesianLoop.isSubloop_centerSubloop θ) (CartesianLoop.centerSubloop_subset_center θ)
          ⟨CartesianLoop.centerSubloopEquiv θ⟩ ⟨CartesianLoop.quotientEquiv θ⟩ :=
      (CentralExtClass.ofLoop_eq_ofLoop_iff P.isSubloop
        (CartesianLoop.isSubloop_centerSubloop θ) P.subset_center
        (CartesianLoop.centerSubloop_subset_center θ) P.sub_iso
        ⟨CartesianLoop.centerSubloopEquiv θ⟩ P.quot_iso ⟨CartesianLoop.quotientEquiv θ⟩).mpr
        ⟨φ, hφ⟩
    have hmk : CentralExtClass.ofLoop (CartesianLoop θ) (CartesianLoop.centerSubloop θ)
        (CartesianLoop.isSubloop_centerSubloop θ) (CartesianLoop.centerSubloop_subset_center θ)
        ⟨CartesianLoop.centerSubloopEquiv θ⟩ ⟨CartesianLoop.quotientEquiv θ⟩ =
        CentralExtClass.mk (CentralExtPair.ofCocycle θ) :=
      CentralExtClass.ofLoop_eq_mk (CentralExtPair.ofCocycle θ)
    rw [hloop, hmk]
    change QClass.of (CartesianLoop θ) (CartesianLoop.centerSubloop θ) _ _ _ _ =
      Quotient.mk (bundledCentralExtPairSetoid F A) P
    rw [← QClass.of_self P]
    exact (QClass.of_eq_iff _ _ _ _ _ _ _ _ _ _).mpr
      ⟨φ.symm, BundledCentralExtPair.image_symm_eq φ _ _ hφ⟩
  right_inv := CentralExtClass.ind fun E ↦ by
    change Quotient.lift _ _ (QClass.of E.Carrier E.centerSubloop E.isSubloop E.subset_center
      E.center_equiv E.quotient_equiv) = CentralExtClass.mk E
    obtain ⟨e, he⟩ := QClass.of_pair_equiv E.Carrier E.centerSubloop E.isSubloop E.subset_center
      E.center_equiv E.quotient_equiv
    let P := BundledCentralExtPair.of E.Carrier E.centerSubloop E.isSubloop E.subset_center
      E.center_equiv E.quotient_equiv
    have h1 : Quotient.lift
        (fun Q : BundledCentralExtPair F A ↦ CentralExtClass.ofLoop Q.loop.Carrier Q.sub
          Q.isSubloop Q.subset_center Q.sub_iso Q.quot_iso)
        (fun P₁ P₂ h ↦ by
          rcases h with ⟨φ, hφ⟩
          exact (CentralExtClass.ofLoop_eq_ofLoop_iff P₁.isSubloop P₂.isSubloop P₁.subset_center
            P₂.subset_center P₁.sub_iso P₂.sub_iso P₁.quot_iso P₂.quot_iso).mpr ⟨φ, hφ⟩)
        (QClass.of E.Carrier E.centerSubloop E.isSubloop E.subset_center E.center_equiv
          E.quotient_equiv) =
        CentralExtClass.ofLoop P.loop.Carrier P.sub P.isSubloop P.subset_center P.sub_iso
          P.quot_iso := rfl
    rw [h1, (CentralExtClass.ofLoop_eq_ofLoop_iff P.isSubloop E.isSubloop P.subset_center
      E.subset_center P.sub_iso E.center_equiv P.quot_iso E.quotient_equiv).mpr
      ⟨e.symm, BundledCentralExtPair.image_symm_eq e _ _ he⟩, CentralExtClass.ofLoop_eq_mk E]

theorem qClassEquivCentralExtClass_of {F : Type*} [Loop F] [Finite F]
    {A : Type*} [AddCommGroup A] [Finite A] (L : Type*) [Loop L] (K : Set L)
    (hsub : Loop.IsSubloop K) (hZ : K ⊆ Loop.center L)
    (hK : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative A ≃* K))
    (hQ : Nonempty (Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F)) :
    qClassEquivCentralExtClass F A (QClass.of L K hsub hZ hK hQ) =
      CentralExtClass.ofLoop L K hsub hZ hK hQ := by
  obtain ⟨e, he⟩ := QClass.of_pair_equiv L K hsub hZ hK hQ
  let P := BundledCentralExtPair.of L K hsub hZ hK hQ
  change CentralExtClass.ofLoop P.loop.Carrier P.sub P.isSubloop P.subset_center P.sub_iso
    P.quot_iso = CentralExtClass.ofLoop L K hsub hZ hK hQ
  exact (CentralExtClass.ofLoop_eq_ofLoop_iff P.isSubloop hsub P.subset_center hZ P.sub_iso hK
    P.quot_iso hQ).mpr ⟨e.symm, BundledCentralExtPair.image_symm_eq e _ _ he⟩

theorem qClassEquivCentralExtClass_symm_ofLoop {F : Type*} [Loop F] [Finite F]
    {A : Type*} [AddCommGroup A] [Finite A] (L : Type*) [Loop L] (K : Set L)
    (hsub : Loop.IsSubloop K) (hZ : K ⊆ Loop.center L)
    (hK : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative A ≃* K))
    (hQ : Nonempty (Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F)) :
    (qClassEquivCentralExtClass F A).symm (CentralExtClass.ofLoop L K hsub hZ hK hQ) =
      QClass.of L K hsub hZ hK hQ := by
  rw [← qClassEquivCentralExtClass_of L K hsub hZ hK hQ, Equiv.symm_apply_apply]

/-- Cardinality identity `|\boldQ(F, A)| = |C(F, A) / Aut*(F, A)|`. -/
theorem natCard_qClass_eq (F : Type*) [Loop F] [Finite F]
    (A : Type*) [AddCommGroup A] [Finite A] :
    Nat.card (QClass F A) =
      Nat.card (MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A)) := by
  rw [Nat.card_congr (qClassEquivCentralExtClass F A), natCard_centralExtClass_eq]

/-- Bijection between `\boldQ(F, p^d)` and `Aut*(F, p^d)`-orbits on `C(F, p^d)`. -/
noncomputable def qClassPrimePowEquivOrbits (F : Type*) [Loop F] [Finite F]
    (p d : ℕ) [Fact p.Prime] :
    QClassPrimePow F p d ≃
      MulAction.orbitRel.Quotient (AutStar F (Fin d → ZMod p))ᵐᵒᵖ
        (NormCocycle F (Fin d → ZMod p)) :=
  (qClassEquivCentralExtClass F (Fin d → ZMod p)).trans
    (centralExtClassEquivOrbits F (Fin d → ZMod p))

theorem qClassPrimePowEquivOrbits_symm_mk (F : Type*) [Loop F] [Finite F]
    (p d : ℕ) [Fact p.Prime] (θ : NormCocycle F (Fin d → ZMod p)) :
    (qClassPrimePowEquivOrbits F p d).symm (Quotient.mk'' θ) =
      QClass.of (CartesianLoop θ) (CartesianLoop.centerSubloop θ)
        (CartesianLoop.isSubloop_centerSubloop θ) (CartesianLoop.centerSubloop_subset_center θ)
        ⟨CartesianLoop.centerSubloopEquiv θ⟩ ⟨CartesianLoop.quotientEquiv θ⟩ := by
  rw [qClassPrimePowEquivOrbits, Equiv.symm_trans_apply, centralExtClassEquivOrbits_symm_mk,
    ← CentralExtClass.ofLoop_eq_mk (CentralExtPair.ofCocycle θ)]
  exact qClassEquivCentralExtClass_symm_ofLoop (CartesianLoop θ) (CartesianLoop.centerSubloop θ)
    (CartesianLoop.isSubloop_centerSubloop θ) (CartesianLoop.centerSubloop_subset_center θ)
    ⟨CartesianLoop.centerSubloopEquiv θ⟩ ⟨CartesianLoop.quotientEquiv θ⟩

end ClassBridge

/-! ### 2. Lemma 6.1 and Restricted Cocycle Subspaces `C(F, p^d, z)` -/

section RestrictedCocycles

/-- The four linear centrality equations `(6)` (`eq:theta-central`) at `z : F`. -/
def RestrictedCentralConds {F A : Type*} [MulOneClass F] [AddCommGroup A]
    (θ : NormCocycle F A) (z : F) : Prop :=
  (∀ x : F, θ (z, x) = θ (x, z)) ∧
  (∀ x y : F, θ (x, y) + θ (x * y, z) = θ (y, z) + θ (x, y * z)) ∧
  (∀ x y : F, θ (x, z) + θ (x * z, y) = θ (z, y) + θ (x, z * y)) ∧
  (∀ x y : F, θ (z, x) + θ (z * x, y) = θ (x, y) + θ (z, x * y))

theorem restrictedCentralConds_def {F A : Type*} [MulOneClass F] [AddCommGroup A]
    (θ : NormCocycle F A) (z : F) :
    RestrictedCentralConds θ z =
      ((∀ x : F, θ (z, x) = θ (x, z)) ∧
      (∀ x y : F, θ (x, y) + θ (x * y, z) = θ (y, z) + θ (x, y * z)) ∧
      (∀ x y : F, θ (x, z) + θ (x * z, y) = θ (z, y) + θ (x, z * y)) ∧
      (∀ x y : F, θ (z, x) + θ (z * x, y) = θ (x, y) + θ (z, x * y))) := rfl

theorem restrictedCentralConds_iff {F A : Type*} [MulOneClass F] [AddCommGroup A]
    {θ : NormCocycle F A} {z : F} :
    RestrictedCentralConds θ z ↔
      (∀ x : F, θ (z, x) = θ (x, z)) ∧
      (∀ x y : F, θ (x, y) + θ (x * y, z) = θ (y, z) + θ (x, y * z)) ∧
      (∀ x y : F, θ (x, z) + θ (x * z, y) = θ (z, y) + θ (x, z * y)) ∧
      (∀ x y : F, θ (z, x) + θ (z * x, y) = θ (x, y) + θ (z, x * y)) := Iff.rfl

/-- The linear torsion-order equation `(7)` (`eq:theta-order-p`):
`∑ i ∈ Finset.range p, θ (z^i, z) = 0`. -/
def RestrictedOrderCond {F A : Type*} [Loop F] [AddCommGroup A]
    (p : ℕ) (θ : NormCocycle F A) (z : F) : Prop :=
  ∑ i ∈ Finset.range p, θ (Loop.powLeft F z i, z) = 0

theorem restrictedOrderCond_def {F A : Type*} [Loop F] [AddCommGroup A]
    (p : ℕ) (θ : NormCocycle F A) (z : F) :
    RestrictedOrderCond p θ z = (∑ i ∈ Finset.range p, θ (Loop.powLeft F z i, z) = 0) := rfl

theorem restrictedOrderCond_iff {F A : Type*} [Loop F] [AddCommGroup A]
    {p : ℕ} {θ : NormCocycle F A} {z : F} :
    RestrictedOrderCond p θ z ↔ ∑ i ∈ Finset.range p, θ (Loop.powLeft F z i, z) = 0 := Iff.rfl

theorem restrictedOrderCond_eq_sum_Ico {F A : Type*} [Loop F] [AddCommGroup A]
    {p : ℕ} (hp : 0 < p) (θ : NormCocycle F A) (z : F) :
    RestrictedOrderCond p θ z ↔ ∑ i ∈ Finset.Ico 1 p, θ (Loop.powLeft F z i, z) = 0 := by
  rw [restrictedOrderCond_iff, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp,
    Loop.powLeft_zero, θ.map_one_left, zero_add]

/-- Lemma 6.1(i): `(z, a) ∈ Z(X(F, A, θ))` iff `z ∈ Z(F)` and `(6)` holds. -/
theorem cartesianLoop_mem_center_iff {F A : Type*} [Loop F] [AddCommGroup A]
    (θ : NormCocycle F A) (z : F) (a : A) :
    CartesianLoop.mk (θ := θ) z a ∈ Loop.center (CartesianLoop θ) ↔
      z ∈ Loop.center F ∧ RestrictedCentralConds θ z :=
  CartesianLoop.mem_center_iff θ z a

private theorem zmod_fun_nsmul_zero {p d : ℕ} (a : Fin d → ZMod p) : p • a = 0 := by
  ext i; simp

/-- Lemma 6.1(ii) (repaired with `(6)`): `(z, a) ∈ Z_p(X(F, p^d, θ))` iff `z ∈ Z_p(F)` and both
`(6)` and `(7)` hold. -/
theorem cartesianLoop_mem_centerTorsionSet_iff {F : Type*} [Loop F] (p d : ℕ)
    (θ : NormCocycle F (Fin d → ZMod p)) (z : F) (a : Fin d → ZMod p) :
    CartesianLoop.mk (θ := θ) z a ∈ Loop.centerTorsionSet (CartesianLoop θ) p ↔
      z ∈ Loop.centerTorsionSet F p ∧ RestrictedCentralConds θ z ∧ RestrictedOrderCond p θ z := by
  rw [CartesianLoop.mem_centerTorsionSet_iff θ (zmod_fun_nsmul_zero (p := p) (d := d)) z a]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, ⟨h2, h3, h4, h5⟩, h6⟩,
    fun ⟨h1, ⟨h2, h3, h4, h5⟩, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Counterexample showing that in Lemma 6.1(ii) of `arXiv:2602.17788v1`, `z ∈ Z_p(F)` together
with `(7)` alone is insufficient for `(z, a) ∈ Z_p(X(F, p^d, θ))` when `(6)` fails. -/
theorem errata_lemma6_1_ii_counterexample :
    ∃ (F : Type) (_ : Loop F) (θ : NormCocycle F (Fin 1 → ZMod 2)) (z : F),
      z ∈ Loop.centerTorsionSet F 2 ∧ RestrictedOrderCond 2 θ z ∧
        CartesianLoop.mk (θ := θ) z 0 ∉ Loop.centerTorsionSet (CartesianLoop θ) 2 := by
  let F := Multiplicative (ZMod 2 × ZMod 2)
  let z : F := Multiplicative.ofAdd (1, 0)
  let y : F := Multiplicative.ofAdd (0, 1)
  let θ : NormCocycle F (Fin 1 → ZMod 2) :=
    { toFun := fun p ↦ if p = (y, z) then fun _ ↦ 1 else 0
      map_one_left' := fun x ↦ by
        have h : ((1 : F), x) ≠ (y, z) := fun h1 ↦ absurd (congrArg Prod.fst h1)
          (by change (1 : F) ≠ Multiplicative.ofAdd (0, 1); decide)
        simp [h]
      map_one_right' := fun x ↦ by
        have h : (x, (1 : F)) ≠ (y, z) := fun h1 ↦ absurd (congrArg Prod.snd h1)
          (by change (1 : F) ≠ Multiplicative.ofAdd (1, 0); decide)
        simp [h] }
  refine ⟨F, inferInstance, θ, z, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Loop.center_group_eq]; exact Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _
  · decide
  · rw [restrictedOrderCond_iff, Finset.sum_range_succ, Finset.sum_range_one, Loop.powLeft_zero,
      Loop.powLeft_one, θ.map_one_left, zero_add]
    have hne : (z, z) ≠ (y, z) := fun h ↦ absurd (congrArg Prod.fst h)
      (by change Multiplicative.ofAdd (1, 0) ≠ Multiplicative.ofAdd (0, 1); decide)
    change (if (z, z) = (y, z) then (fun _ : Fin 1 ↦ (1 : ZMod 2)) else 0) = 0
    simp [hne]
  · intro hmem
    rw [cartesianLoop_mem_centerTorsionSet_iff] at hmem
    have hcomm := hmem.2.1.1 y
    have h1 : (z, y) ≠ (y, z) := fun h ↦ absurd (congrArg Prod.fst h)
      (by change Multiplicative.ofAdd (1, 0) ≠ Multiplicative.ofAdd (0, 1); decide)
    change (if (z, y) = (y, z) then (fun _ : Fin 1 ↦ (1 : ZMod 2)) else 0) =
      (if (y, z) = (y, z) then (fun _ : Fin 1 ↦ (1 : ZMod 2)) else 0) at hcomm
    simp only [h1, ↓reduceIte] at hcomm
    exact one_ne_zero (congrFun hcomm 0).symm

/-- Restricted cocycle subspace `C(F, p^d, z) ≤ C(F, p^d)` (`def:nonexact-cocycle`):
equations `(6)` and `(7)` when `p = r`, and equation `(6)` when `p ≠ r`. -/
def restrictedCocycles (F : Type*) [Loop F] (p d r : ℕ) (z : F) :
    Submodule (ZMod p) (NormCocycle F (Fin d → ZMod p)) where
  carrier :=
    if p = r then {θ | RestrictedCentralConds θ z ∧ RestrictedOrderCond p θ z}
    else {θ | RestrictedCentralConds θ z}
  zero_mem' := by
    have h0 : RestrictedCentralConds (0 : NormCocycle F (Fin d → ZMod p)) z :=
      ⟨fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    have ho : RestrictedOrderCond p (0 : NormCocycle F (Fin d → ZMod p)) z := by
      simp [restrictedOrderCond_iff]
    split_ifs <;> [exact ⟨h0, ho⟩; exact h0]
  add_mem' {θ₁ θ₂} h₁ h₂ := by
    have hadd : ∀ {θ₁ θ₂ : NormCocycle F (Fin d → ZMod p)},
        RestrictedCentralConds θ₁ z → RestrictedCentralConds θ₂ z →
        RestrictedCentralConds (θ₁ + θ₂) z := fun a b ↦
      ⟨fun x ↦ by simp [a.1 x, b.1 x],
       fun x y ↦ by
         have ha := a.2.1 x y; have hb := b.2.1 x y
         simp only [NormCocycle.add_apply]; rw [add_add_add_comm, ha, hb, add_add_add_comm],
       fun x y ↦ by
         have ha := a.2.2.1 x y; have hb := b.2.2.1 x y
         simp only [NormCocycle.add_apply]; rw [add_add_add_comm, ha, hb, add_add_add_comm],
       fun x y ↦ by
         have ha := a.2.2.2 x y; have hb := b.2.2.2 x y
         simp only [NormCocycle.add_apply]; rw [add_add_add_comm, ha, hb, add_add_add_comm]⟩
    have hord : RestrictedOrderCond p θ₁ z → RestrictedOrderCond p θ₂ z →
        RestrictedOrderCond p (θ₁ + θ₂) z := fun a b ↦ by
      rw [restrictedOrderCond_iff] at a b ⊢
      simp only [NormCocycle.add_apply, Finset.sum_add_distrib, a, b, add_zero]
    split_ifs at h₁ h₂ ⊢ with hpr
    · exact ⟨hadd h₁.1 h₂.1, hord h₁.2 h₂.2⟩
    · exact hadd h₁ h₂
  smul_mem' c {θ} h := by
    have hsmul : ∀ {θ : NormCocycle F (Fin d → ZMod p)},
        RestrictedCentralConds θ z → RestrictedCentralConds (c • θ) z := fun a ↦
      ⟨fun x ↦ by simp [a.1 x],
       fun x y ↦ by
         have ha := a.2.1 x y
         simp only [NormCocycle.smul_apply, ← smul_add, ha],
       fun x y ↦ by
         have ha := a.2.2.1 x y
         simp only [NormCocycle.smul_apply, ← smul_add, ha],
       fun x y ↦ by
         have ha := a.2.2.2 x y
         simp only [NormCocycle.smul_apply, ← smul_add, ha]⟩
    have hord : RestrictedOrderCond p θ z → RestrictedOrderCond p (c • θ) z := fun a ↦ by
      rw [restrictedOrderCond_iff] at a ⊢
      simp only [NormCocycle.smul_apply, ← Finset.smul_sum, a, smul_zero]
    split_ifs at h ⊢ with hpr
    · exact ⟨hsmul h.1, hord h.2⟩
    · exact hsmul h

theorem restrictedCocycles_def (F : Type*) [Loop F] (p d r : ℕ) (z : F) :
    (restrictedCocycles F p d r z : Set (NormCocycle F (Fin d → ZMod p))) =
      if p = r then {θ | RestrictedCentralConds θ z ∧ RestrictedOrderCond p θ z}
      else {θ | RestrictedCentralConds θ z} := rfl

theorem mem_restrictedCocycles_iff {F : Type*} [Loop F] {p d r : ℕ} {z : F}
    {θ : NormCocycle F (Fin d → ZMod p)} :
    θ ∈ restrictedCocycles F p d r z ↔
      RestrictedCentralConds θ z ∧ (p = r → RestrictedOrderCond p θ z) := by
  change θ ∈ (restrictedCocycles F p d r z : Set _) ↔ _
  rw [restrictedCocycles_def]
  split_ifs with hpr
  · simp [hpr]
  · simp [hpr]

theorem mem_restrictedCocycles_self_iff {F : Type*} [Loop F] {p d : ℕ} {z : F}
    {θ : NormCocycle F (Fin d → ZMod p)} :
    θ ∈ restrictedCocycles F p d p z ↔ RestrictedCentralConds θ z ∧ RestrictedOrderCond p θ z := by
  rw [mem_restrictedCocycles_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2 rfl⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩

theorem mem_restrictedCocycles_ne_iff {F : Type*} [Loop F] {p d r : ℕ} (hpr : p ≠ r) {z : F}
    {θ : NormCocycle F (Fin d → ZMod p)} :
    θ ∈ restrictedCocycles F p d r z ↔ RestrictedCentralConds θ z := by
  rw [mem_restrictedCocycles_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ absurd heq hpr⟩⟩

private def sec_mul_sub_of_center {F : Type*} [Loop F] {p d : ℕ}
    (θ : NormCocycle F (Fin d → ZMod p)) :
    let _ := Loop.centerGroup F
    Subgroup (Loop.center F) :=
  let _ := Loop.centerGroup F
  { carrier := {y : Loop.center F | CartesianLoop.sec θ y.1 ∈ Loop.center (CartesianLoop θ)}
    one_mem' := by
      change CartesianLoop.mk (θ := θ) 1 0 ∈ Loop.center (CartesianLoop θ)
      exact CartesianLoop.inl_mem_center θ 0
    mul_mem' {a b} ha hb := by
      have hm : CartesianLoop.sec θ (a.1 * b.1) =
          (CartesianLoop.sec θ a.1 * CartesianLoop.sec θ b.1) *
            CartesianLoop.mk (θ := θ) 1 (-θ (a.1, b.1)) := by
        apply CartesianLoop.ext <;> simp [CartesianLoop.mul_fst, CartesianLoop.mul_snd]
      change CartesianLoop.sec θ (a.1 * b.1) ∈ Loop.center (CartesianLoop θ)
      rw [hm]
      exact Loop.mul_mem_center (Loop.mul_mem_center ha hb) (CartesianLoop.inl_mem_center θ _)
    inv_mem' {a} ha := by
      let y := (a⁻¹ : Loop.center F)
      have hy : y.1 * a.1 = 1 := congrArg Subtype.val (inv_mul_cancel a)
      have hm : CartesianLoop.sec θ y.1 * CartesianLoop.sec θ a.1 =
          CartesianLoop.mk (θ := θ) 1 (θ (y.1, a.1)) := by
        apply CartesianLoop.ext <;> simp [CartesianLoop.mul_fst, CartesianLoop.mul_snd, hy]
      have hr : CartesianLoop.sec θ y.1 =
          Quasigroup.rdiv (CartesianLoop.mk (θ := θ) 1 (θ (y.1, a.1)))
            (CartesianLoop.sec θ a.1) :=
        (Quasigroup.rdiv_eq_iff.mpr hm).symm
      change CartesianLoop.sec θ y.1 ∈ Loop.center (CartesianLoop θ)
      rw [hr]
      exact Loop.isSubloop_center.rdiv_mem (CartesianLoop.inl_mem_center θ _) ha }

private def sec_centerTorsionSubgroup {F : Type*} [Loop F] {p d : ℕ}
    (θ : NormCocycle F (Fin d → ZMod p)) :
    let _ := Loop.centerGroup F
    Subgroup (Loop.center F) :=
  let _ := Loop.centerGroup F
  have inl_mem : ∀ a : Fin d → ZMod p,
      CartesianLoop.mk (θ := θ) 1 a ∈ Loop.centerTorsionSet (CartesianLoop θ) p := fun a ↦ by
    rw [cartesianLoop_mem_centerTorsionSet_iff]
    exact ⟨(Loop.isSubloop_centerTorsionSet F p).one_mem,
      ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
      by simp [restrictedOrderCond_iff]⟩
  { carrier :=
      {y : Loop.center F | CartesianLoop.sec θ y.1 ∈ Loop.centerTorsionSet (CartesianLoop θ) p}
    one_mem' := inl_mem 0
    mul_mem' {a b} ha hb := by
      have hm : CartesianLoop.sec θ (a.1 * b.1) =
          (CartesianLoop.sec θ a.1 * CartesianLoop.sec θ b.1) *
            CartesianLoop.mk (θ := θ) 1 (-θ (a.1, b.1)) := by
        apply CartesianLoop.ext <;> simp [CartesianLoop.mul_fst, CartesianLoop.mul_snd]
      change CartesianLoop.sec θ (a.1 * b.1) ∈ Loop.centerTorsionSet (CartesianLoop θ) p
      rw [hm]
      exact (Loop.isSubloop_centerTorsionSet (CartesianLoop θ) p).mul_mem
        ((Loop.isSubloop_centerTorsionSet (CartesianLoop θ) p).mul_mem ha hb) (inl_mem _)
    inv_mem' {a} ha := by
      let y := (a⁻¹ : Loop.center F)
      have hy : y.1 * a.1 = 1 := congrArg Subtype.val (inv_mul_cancel a)
      have hm : CartesianLoop.sec θ y.1 * CartesianLoop.sec θ a.1 =
          CartesianLoop.mk (θ := θ) 1 (θ (y.1, a.1)) := by
        apply CartesianLoop.ext <;> simp [CartesianLoop.mul_fst, CartesianLoop.mul_snd, hy]
      have hr : CartesianLoop.sec θ y.1 =
          Quasigroup.rdiv (CartesianLoop.mk (θ := θ) 1 (θ (y.1, a.1)))
            (CartesianLoop.sec θ a.1) :=
        (Quasigroup.rdiv_eq_iff.mpr hm).symm
      change CartesianLoop.sec θ y.1 ∈ Loop.centerTorsionSet (CartesianLoop θ) p
      rw [hr]
      exact (Loop.isSubloop_centerTorsionSet (CartesianLoop θ) p).rdiv_mem (inl_mem _) ha }

/-- When `p ≠ r`, `C(F, p^d, z)` depends only on `⟨z⟩` for any `z ∈ Z(F)`. -/
theorem restrictedCocycles_eq_of_zpowers_eq_of_ne {F : Type*} [Loop F] {p d r : ℕ} (hpr : p ≠ r)
    {z₁ z₂ : F} (hz₁ : z₁ ∈ Loop.center F) (hz₂ : z₂ ∈ Loop.center F)
    (hzp : let _ := Loop.centerGroup F
      Subgroup.zpowers (⟨z₁, hz₁⟩ : Loop.center F) =
        Subgroup.zpowers (⟨z₂, hz₂⟩ : Loop.center F)) :
    restrictedCocycles F p d r z₁ = restrictedCocycles F p d r z₂ := by
  let _ := Loop.centerGroup F
  have hsub : ∀ {a b : F} (ha : a ∈ Loop.center F) (hb : b ∈ Loop.center F),
      Subgroup.zpowers (⟨a, ha⟩ : Loop.center F) = Subgroup.zpowers (⟨b, hb⟩ : Loop.center F) →
      restrictedCocycles F p d r a ≤ restrictedCocycles F p d r b := by
    intro a b ha hb heq θ hθ
    rw [mem_restrictedCocycles_ne_iff hpr] at hθ ⊢
    have hsec : CartesianLoop.sec θ a ∈ Loop.center (CartesianLoop θ) :=
      (cartesianLoop_mem_center_iff θ a 0).mpr ⟨ha, hθ⟩
    have hmem_z : (⟨b, hb⟩ : Loop.center F) ∈ Subgroup.zpowers (⟨a, ha⟩ : Loop.center F) :=
      heq ▸ Subgroup.mem_zpowers _
    have hmem : (⟨b, hb⟩ : Loop.center F) ∈ sec_mul_sub_of_center θ :=
      (Subgroup.zpowers_le.mpr hsec) hmem_z
    exact ((cartesianLoop_mem_center_iff θ b 0).mp hmem).2
  exact le_antisymm (hsub hz₁ hz₂ hzp) (hsub hz₂ hz₁ hzp.symm)

/-- For `z₁, z₂ ∈ Z_r(F)` generating the same cyclic subgroup in `Z(F)`,
`C(F, p^d, z₁) = C(F, p^d, z₂)`. -/
theorem restrictedCocycles_eq_of_zpowers_eq {F : Type*} [Loop F] {p d r : ℕ}
    {z₁ z₂ : F} (hz₁ : z₁ ∈ Loop.centerTorsionSet F r) (hz₂ : z₂ ∈ Loop.centerTorsionSet F r)
    (hzp : let _ := Loop.centerGroup F
      Subgroup.zpowers (⟨z₁, hz₁.1⟩ : Loop.center F) =
        Subgroup.zpowers (⟨z₂, hz₂.1⟩ : Loop.center F)) :
    restrictedCocycles F p d r z₁ = restrictedCocycles F p d r z₂ := by
  by_cases hpr : p = r
  · subst hpr
    let _ := Loop.centerGroup F
    have hsub : ∀ {a b : F} (ha : a ∈ Loop.centerTorsionSet F p)
        (hb : b ∈ Loop.centerTorsionSet F p),
        Subgroup.zpowers (⟨a, ha.1⟩ : Loop.center F) =
          Subgroup.zpowers (⟨b, hb.1⟩ : Loop.center F) →
        restrictedCocycles F p d p a ≤ restrictedCocycles F p d p b := by
      intro a b ha hb heq θ hθ
      rw [mem_restrictedCocycles_self_iff] at hθ ⊢
      have hsec : CartesianLoop.sec θ a ∈ Loop.centerTorsionSet (CartesianLoop θ) p :=
        (cartesianLoop_mem_centerTorsionSet_iff p d θ a 0).mpr ⟨ha, hθ.1, hθ.2⟩
      have hmem_z : (⟨b, hb.1⟩ : Loop.center F) ∈ Subgroup.zpowers (⟨a, ha.1⟩ : Loop.center F) :=
        heq ▸ Subgroup.mem_zpowers _
      have hmem : (⟨b, hb.1⟩ : Loop.center F) ∈ sec_centerTorsionSubgroup θ :=
        (Subgroup.zpowers_le.mpr hsec) hmem_z
      exact ((cartesianLoop_mem_centerTorsionSet_iff p d θ b 0).mp hmem).2
    exact le_antisymm (hsub hz₁ hz₂ hzp) (hsub hz₂ hz₁ hzp.symm)
  · exact restrictedCocycles_eq_of_zpowers_eq_of_ne hpr hz₁.1 hz₂.1 hzp

private theorem powLeft_mem_center {L : Type*} [Loop L] {x : L} (hx : x ∈ Loop.center L)
    (k : ℕ) : Loop.powLeft L x k ∈ Loop.center L := by
  induction k with
  | zero => exact Loop.one_mem_center
  | succ k ih => rw [Loop.powLeft_succ]; exact Loop.mul_mem_center ih hx

private theorem powLeft_mem_centerTorsionSet {L : Type*} [Loop L] {r : ℕ} {x : L}
    (hx : x ∈ Loop.centerTorsionSet L r) (k : ℕ) :
    Loop.powLeft L x k ∈ Loop.centerTorsionSet L r := by
  let _ := Loop.centerGroup L
  have h1 : (⟨x, hx.1⟩ : Loop.center L) ^ k ∈ Loop.centerTorsion L r :=
    (Loop.centerTorsion L r).pow_mem
      ((Loop.mem_centerTorsionSet_iff_mem_centerTorsion L hx.1).mp hx) k
  have h2 : ((⟨x, hx.1⟩ : Loop.center L) ^ k : Loop.center L).1 = Loop.powLeft L x k :=
    Loop.coe_pow_centerGroup L ⟨x, hx.1⟩ k
  exact (Loop.mem_centerTorsionSet_iff_mem_centerTorsion L (powLeft_mem_center hx.1 k)).mpr
    (by convert h1 using 1; exact Subtype.ext h2.symm)

/-- Cyclic generator remark (line 803): if `r` is prime, `z ∈ Z_r(F)`, and `z^i ≠ 1`, then
`C(F, p^d, z^i) = C(F, p^d, z)`. -/
theorem restrictedCocycles_powLeft_eq {F : Type*} [Loop F] {p d r : ℕ} [hr : Fact r.Prime]
    {z : F} (hz : z ∈ Loop.centerTorsionSet F r) (i : ℕ) (hne : Loop.powLeft F z i ≠ 1) :
    restrictedCocycles F p d r (Loop.powLeft F z i) = restrictedCocycles F p d r z := by
  let _ := Loop.centerGroup F
  let x : Loop.center F := ⟨z, hz.1⟩
  have hxr : x ^ r = 1 := Subtype.ext <| by rw [Loop.coe_pow_centerGroup F]; exact hz.2
  have hxi : x ^ i = ⟨Loop.powLeft F z i, powLeft_mem_center hz.1 i⟩ :=
    Subtype.ext (Loop.coe_pow_centerGroup F x i)
  have hndvd : ¬ r ∣ i := by
    rintro ⟨k, rfl⟩; apply hne
    have h1 : x ^ (r * k) = 1 := by rw [pow_mul, hxr, one_pow]
    simpa [hxi] using congrArg Subtype.val h1
  have hzmod : (i : ZMod r) ≠ 0 := by
    intro h; exact hndvd ((ZMod.natCast_eq_zero_iff i r).mp h)
  let j : ℕ := ((i : ZMod r)⁻¹).val
  have hmod : (i * j) % r = 1 := by
    have hm : ((i * j : ℕ) : ZMod r) = 1 := by
      push_cast; simp [j, mul_inv_cancel₀ hzmod]
    have h1 : (i * j) % r = (1 : ℕ) % r := by
      rw [← ZMod.val_natCast (n := r) (i * j), hm, ZMod.val_one, Nat.mod_eq_of_lt hr.out.one_lt]
    rwa [Nat.mod_eq_of_lt hr.out.one_lt] at h1
  have hxij : (x ^ i) ^ j = x := by
    rw [← pow_mul, ← Nat.div_add_mod (i * j) r, hmod, pow_add, pow_mul, hxr, one_pow, one_mul,
      pow_one]
  have hzp : Subgroup.zpowers (⟨Loop.powLeft F z i, powLeft_mem_center hz.1 i⟩ : Loop.center F) =
      Subgroup.zpowers x := by
    rw [← hxi]
    refine le_antisymm (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
    · exact ⟨(i : ℤ), by simp⟩
    · exact ⟨(j : ℤ), by simpa using hxij⟩
  exact restrictedCocycles_eq_of_zpowers_eq (powLeft_mem_centerTorsionSet hz i) hz hzp

/-- Lemma `lem:restricted-ext`(i): for `z ∈ Z_r(F)`, `C(F, p^d, z)` contains every coboundary
`∂τ` (`τ ∈ Map_0(F, p^d)`). -/
theorem coboundaryMap_mem_restrictedCocycles {F : Type*} [Loop F] {p d r : ℕ} {z : F}
    (hz : z ∈ Loop.centerTorsionSet F r) (τ : MapZero F (Fin d → ZMod p)) :
    coboundaryMap F (Fin d → ZMod p) τ ∈ restrictedCocycles F p d r z := by
  rw [mem_restrictedCocycles_iff]
  have hzn := Loop.mem_nucleus_iff.mp hz.1.1
  refine ⟨⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩, fun hpr ↦ ?_⟩
  · simp only [coboundaryMap_apply, hz.1.2 x]; abel
  · simp only [coboundaryMap_apply, hzn.2.2 x y]; abel
  · simp only [coboundaryMap_apply, hzn.2.1 x y]; abel
  · simp only [coboundaryMap_apply, hzn.1 x y]; abel
  · subst hpr
    rw [restrictedOrderCond_iff]
    have hsum : ∀ k : ℕ,
        ∑ i ∈ Finset.range k, coboundaryMap F (Fin d → ZMod p) τ (Loop.powLeft F z i, z) =
          τ (Loop.powLeft F z k) - k • τ z := fun k ↦ by
      induction k with
      | zero => simp [Loop.powLeft_zero, τ.map_one]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, coboundaryMap_apply, ← Loop.powLeft_succ, succ_nsmul]
        abel
    rw [hsum p, hz.2, τ.map_one, zmod_fun_nsmul_zero, sub_self]

/-- Lemma `lem:restricted-ext`(ii) (pointwise form): for `z ∈ Z_r(F)` and `g ∈ Aut*(F, p^d)`,
`θ^g ∈ C(F, p^d, z^α) ↔ θ ∈ C(F, p^d, z)`. -/
theorem actCocycle_mem_restrictedCocycles_iff {F : Type*} [Loop F] {p d r : ℕ} {z : F}
    (hz : z ∈ Loop.centerTorsionSet F r) (g : AutStar F (Fin d → ZMod p))
    (θ : NormCocycle F (Fin d → ZMod p)) :
    AutStar.actCocycle g θ ∈ restrictedCocycles F p d r (g.alpha z) ↔
      θ ∈ restrictedCocycles F p d r z := by
  by_cases hpr : p = r
  · subst hpr
    rw [mem_restrictedCocycles_self_iff, mem_restrictedCocycles_self_iff]
    have hz' : g.alpha z ∈ Loop.centerTorsionSet F p :=
      (Loop.map_mem_centerTorsionSet_iff g.alpha p z).mpr hz
    have h1 : θ ∈ restrictedCocycles F p d p z ↔
        CartesianLoop.sec θ z ∈ Loop.centerTorsionSet (CartesianLoop θ) p := by
      rw [mem_restrictedCocycles_self_iff, CartesianLoop.sec_def,
        cartesianLoop_mem_centerTorsionSet_iff]
      exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
    have h2 : AutStar.actCocycle g θ ∈ restrictedCocycles F p d p (g.alpha z) ↔
        isoOfAutStar g θ (CartesianLoop.sec θ z) ∈
          Loop.centerTorsionSet (CartesianLoop (AutStar.actCocycle g θ)) p := by
      rw [mem_restrictedCocycles_self_iff, isoOfAutStar_apply, CartesianLoop.sec_fst,
        CartesianLoop.sec_snd, cartesianLoop_mem_centerTorsionSet_iff]
      exact ⟨fun h ↦ ⟨hz', h⟩, fun h ↦ h.2⟩
    have h3 : isoOfAutStar g θ (CartesianLoop.sec θ z) ∈
          Loop.centerTorsionSet (CartesianLoop (AutStar.actCocycle g θ)) p ↔
        CartesianLoop.sec θ z ∈ Loop.centerTorsionSet (CartesianLoop θ) p :=
      Loop.map_mem_centerTorsionSet_iff (isoOfAutStar g θ) p _
    have := (h2.trans h3).trans h1.symm
    simpa only [mem_restrictedCocycles_self_iff] using this
  · rw [mem_restrictedCocycles_ne_iff hpr, mem_restrictedCocycles_ne_iff hpr]
    have hz' : g.alpha z ∈ Loop.center F := (Loop.map_mem_center_iff g.alpha z).mpr hz.1
    have h1 : RestrictedCentralConds θ z ↔
        CartesianLoop.sec θ z ∈ Loop.center (CartesianLoop θ) := by
      rw [CartesianLoop.sec_def, cartesianLoop_mem_center_iff]
      exact ⟨fun h ↦ ⟨hz.1, h⟩, fun h ↦ h.2⟩
    have h2 : RestrictedCentralConds (AutStar.actCocycle g θ) (g.alpha z) ↔
        isoOfAutStar g θ (CartesianLoop.sec θ z) ∈
          Loop.center (CartesianLoop (AutStar.actCocycle g θ)) := by
      rw [isoOfAutStar_apply, CartesianLoop.sec_fst, CartesianLoop.sec_snd,
        cartesianLoop_mem_center_iff]
      exact ⟨fun h ↦ ⟨hz', h⟩, fun h ↦ h.2⟩
    exact (h2.trans (Loop.map_mem_center_iff (isoOfAutStar g θ) _)).trans h1.symm

/-- Lemma `lem:restricted-ext`(ii): `(C(F, p^d, z))^g = C(F, p^d, z^α)` for `z ∈ Z_r(F)`. -/
theorem image_actCocycle_restrictedCocycles {F : Type*} [Loop F] {p d r : ℕ} {z : F}
    (hz : z ∈ Loop.centerTorsionSet F r) (g : AutStar F (Fin d → ZMod p)) :
    AutStar.actCocycle g '' (restrictedCocycles F p d r z : Set (NormCocycle F (Fin d → ZMod p))) =
      (restrictedCocycles F p d r (g.alpha z) : Set (NormCocycle F (Fin d → ZMod p))) := by
  ext μ; constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact (actCocycle_mem_restrictedCocycles_iff hz g θ).mpr hθ
  · intro hμ
    refine ⟨AutStar.actCocycle g⁻¹ μ, ?_, by rw [← AutStar.actCocycle_mul, inv_mul_cancel,
      AutStar.actCocycle_one]⟩
    have hz' : g.alpha z ∈ Loop.centerTorsionSet F r :=
      (Loop.map_mem_centerTorsionSet_iff g.alpha r z).mpr hz
    have h := (actCocycle_mem_restrictedCocycles_iff hz' g⁻¹ μ).mpr hμ
    simpa [AutStar.inv_alpha_apply, MulEquiv.symm_apply_apply] using h

/-- Lemma `lem:restricted-ext`(iii): `Aut*(F, p^d)` preserves
`⋃ z ∈ Z_r(F), C(F, p^d, z)` (and the nontrivial-`z` union `⋃ z ∈ Z_r(F) \ {1}, C(F, p^d, z)`). -/
theorem actCocycle_mem_iUnion_restrictedCocycles_iff {F : Type*} [Loop F] (p d r : ℕ)
    (g : AutStar F (Fin d → ZMod p)) (θ : NormCocycle F (Fin d → ZMod p)) :
    AutStar.actCocycle g θ ∈
        (⋃ z ∈ Loop.centerTorsionSet F r,
          (restrictedCocycles F p d r z : Set (NormCocycle F (Fin d → ZMod p)))) ↔
      θ ∈ ⋃ z ∈ Loop.centerTorsionSet F r,
        (restrictedCocycles F p d r z : Set (NormCocycle F (Fin d → ZMod p))) := by
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · rintro ⟨w, hw, hθ⟩
    obtain ⟨z, rfl⟩ := g.alpha.surjective w
    have hz : z ∈ Loop.centerTorsionSet F r :=
      (Loop.map_mem_centerTorsionSet_iff g.alpha r z).mp hw
    exact ⟨z, hz, (actCocycle_mem_restrictedCocycles_iff hz g θ).mp hθ⟩
  · rintro ⟨z, hz, hθ⟩
    exact ⟨g.alpha z, (Loop.map_mem_centerTorsionSet_iff g.alpha r z).mpr hz,
      (actCocycle_mem_restrictedCocycles_iff hz g θ).mpr hθ⟩

/-- Orbit characterization of `\boldQnonexact(F, p^d)`: `[X(F, p^d, θ)] ∈ \boldQnonexact(F, p^d)`
iff there exists `z ∈ Z_p(F) \ {1}` with `θ ∈ C(F, p^d, z)`. -/
theorem mem_qNonexact_symm_mk_iff {F : Type*} [Loop F] [Finite F] {p d : ℕ} [Fact p.Prime]
    (θ : NormCocycle F (Fin d → ZMod p)) :
    (qClassPrimePowEquivOrbits F p d).symm (Quotient.mk'' θ) ∈ QNonexact F p d ↔
      ∃ z ∈ Loop.centerTorsionSet F p, z ≠ 1 ∧ θ ∈ restrictedCocycles F p d p z := by
  rw [qClassPrimePowEquivOrbits_symm_mk]
  have hiff := (nonexact_tfae (CartesianLoop.isSubloop_centerSubloop θ)
    (CartesianLoop.centerSubloop_subset_center θ) ⟨CartesianLoop.centerSubloopEquiv θ⟩
    (CartesianLoop.quotientEquiv θ)).out 1 4
  refine hiff.trans (exists_congr fun z ↦ and_congr_right fun hz ↦ and_congr_right fun _ ↦ ?_)
  constructor
  · intro hcoset
    have hu := hcoset (CartesianLoop.sec θ z) rfl
    rw [CartesianLoop.sec_def, cartesianLoop_mem_centerTorsionSet_iff] at hu
    exact mem_restrictedCocycles_self_iff.mpr hu.2
  · intro hθ u hu
    have hfst : u.fst = z := hu
    rw [← CartesianLoop.eta u, hfst, cartesianLoop_mem_centerTorsionSet_iff]
    exact ⟨hz, mem_restrictedCocycles_self_iff.mp hθ⟩

theorem mem_qExactStretched_of_iff {F : Type*} [Loop F] (p d r : ℕ)
    (L : Type*) [Loop L] [Finite L] (h : Nat.card L = Nat.card F * p ^ d) :
    LoopIsoClass.of L h ∈ QExactStretched F p d r ↔
      LoopIsoClass.of L h ∈ QExact F p d ∧ Loop.centerTorsionSet L r ≠ {1} := by
  change (LoopIsoClass.of L h ∈ QExact F p d ∧
      Loop.centerTorsionSet (BundledLoop.ofLoop h).Carrier r ≠ {1}) ↔ _
  refine and_congr_right fun _ ↦ ?_
  let e := BundledLoop.ofLoopEquiv h
  have himg : e '' Loop.centerTorsionSet L r =
      Loop.centerTorsionSet (BundledLoop.ofLoop h).Carrier r := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact (Loop.map_mem_centerTorsionSet_iff e r x).mpr hx
    · intro hy; obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, (Loop.map_mem_centerTorsionSet_iff e r x).mp hy, rfl⟩
  rw [← himg]
  constructor
  · intro hne heq; apply hne; rw [heq]; ext y; simp [map_one]
  · intro hne heq; apply hne; ext x
    have hx : e x ∈ e '' Loop.centerTorsionSet L r ↔ e x ∈ ({1} : Set _) := by rw [heq]
    simpa [e.injective.mem_set_image, map_one] using hx

/-- Predicate on `Aut*(F, p^d)`-orbits stating that the orbit intersects `C(F, p^d, z)` for some
nontrivial `z ∈ Z_r(F) \ {1}`. -/
def orbitMeetsRestrictedCocycles {F : Type*} [Loop F] (p d r : ℕ)
    (o : MulAction.orbitRel.Quotient (AutStar F (Fin d → ZMod p))ᵐᵒᵖ
      (NormCocycle F (Fin d → ZMod p))) : Prop :=
  Quotient.liftOn o
    (fun θ ↦ ∃ z ∈ Loop.centerTorsionSet F r, z ≠ 1 ∧ θ ∈ restrictedCocycles F p d r z)
    (fun θ₁ θ₂ hrel ↦ propext <| by
      change (MulAction.orbitRel (AutStar F (Fin d → ZMod p))ᵐᵒᵖ
        (NormCocycle F (Fin d → ZMod p))).r θ₁ θ₂ at hrel
      rw [MulAction.orbitRel_apply] at hrel
      rcases hrel with ⟨g, hg⟩
      have hact : ∀ (a b : NormCocycle F (Fin d → ZMod p)) (k : AutStar F (Fin d → ZMod p)),
          AutStar.actCocycle k b = a →
          (∃ z ∈ Loop.centerTorsionSet F r, z ≠ 1 ∧ b ∈ restrictedCocycles F p d r z) →
          (∃ z ∈ Loop.centerTorsionSet F r, z ≠ 1 ∧ a ∈ restrictedCocycles F p d r z) := by
        rintro a b k rfl ⟨z, hz, hz1, hb⟩
        refine ⟨k.alpha z, (Loop.map_mem_centerTorsionSet_iff k.alpha r z).mpr hz,
          fun h ↦ hz1 (k.alpha.injective (h.trans (map_one k.alpha).symm)), ?_⟩
        exact (actCocycle_mem_restrictedCocycles_iff hz k b).mpr hb
      have h1 : AutStar.actCocycle g.unop θ₂ = θ₁ := hg
      have h2 : AutStar.actCocycle g.unop⁻¹ θ₁ = θ₂ := by
        rw [← h1, ← AutStar.actCocycle_mul, mul_inv_cancel, AutStar.actCocycle_one]
      exact ⟨hact θ₂ θ₁ g.unop⁻¹ h2, hact θ₁ θ₂ g.unop h1⟩)

theorem orbitMeetsRestrictedCocycles_mk {F : Type*} [Loop F] {p d r : ℕ}
    (θ : NormCocycle F (Fin d → ZMod p)) :
    orbitMeetsRestrictedCocycles p d r (Quotient.mk'' θ) ↔
      ∃ z ∈ Loop.centerTorsionSet F r, z ≠ 1 ∧ θ ∈ restrictedCocycles F p d r z := Iff.rfl

/-- Orbit characterization of `\boldQexact(F, p^d; r-stretched)` for distinct primes `p ≠ r`:
bijection with the `Aut*(F, p^d)`-orbits that are exact (not in `\boldQnonexact`) and meet
`C(F, p^d, z)` for some `z ∈ Z_r(F) \ {1}`. -/
noncomputable def qExactStretchedEquivOrbits (F : Type*) [Loop F] [Finite F]
    (p d r : ℕ) [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r) :
    QExactStretched F p d r ≃
      {o : MulAction.orbitRel.Quotient (AutStar F (Fin d → ZMod p))ᵐᵒᵖ
          (NormCocycle F (Fin d → ZMod p)) //
        (qClassPrimePowEquivOrbits F p d).symm o ∉ QNonexact F p d ∧
        orbitMeetsRestrictedCocycles p d r o} :=
  let toFun : QExactStretched F p d r →
      {o : MulAction.orbitRel.Quotient (AutStar F (Fin d → ZMod p))ᵐᵒᵖ
          (NormCocycle F (Fin d → ZMod p)) //
        (qClassPrimePowEquivOrbits F p d).symm o ∉ QNonexact F p d ∧
        orbitMeetsRestrictedCocycles p d r o} := fun ⟨c, hc⟩ ↦
    let hc_ex : c ∈ QExact F p d := hc.1
    ⟨qClassPrimePowEquivOrbits F p d (qExactToQClass F p d ⟨c, hc_ex⟩), by
      have hnot : (qClassPrimePowEquivOrbits F p d).symm
          (qClassPrimePowEquivOrbits F p d (qExactToQClass F p d ⟨c, hc_ex⟩)) ∉
          QNonexact F p d := by
        rw [Equiv.symm_apply_apply, ← compl_range_qExactToQClass]
        exact Set.notMem_compl_iff.mpr ⟨⟨c, hc_ex⟩, rfl⟩
      refine ⟨hnot, ?_⟩
      generalize ho_eq : qClassPrimePowEquivOrbits F p d (qExactToQClass F p d ⟨c, hc_ex⟩) = o
      have ho : (qClassPrimePowEquivOrbits F p d).symm o = qExactToQClass F p d ⟨c, hc_ex⟩ := by
        rw [← ho_eq, Equiv.symm_apply_apply]
      induction o using Quotient.ind with | _ θ =>
      rw [orbitMeetsRestrictedCocycles_mk]
      rw [qClassPrimePowEquivOrbits_symm_mk] at ho
      have hc' := hc_ex; rw [← LoopIsoClass.of_rep c, mem_QExact_of_iff] at hc'
      have h1 : (⟨c, hc_ex⟩ : QExact F p d) =
          ⟨LoopIsoClass.of c.rep (LoopIsoClass.card_rep c),
            by rw [LoopIsoClass.of_rep]; exact hc_ex⟩ :=
        Subtype.ext (LoopIsoClass.of_rep c).symm
      rw [h1, qExactToQClass_of (F := F) p d c.rep (LoopIsoClass.card_rep c) _
        ⟨centerTorsionSetEquivFinZMod hc'.1⟩ hc'.2, QClass.of_eq_iff] at ho
      rcases ho with ⟨φ, _⟩
      have hc_st : c ∈ QExactStretched F p d r := hc
      rw [← LoopIsoClass.of_rep c, mem_qExactStretched_of_iff] at hc_st
      have hne_r : Loop.centerTorsionSet (CartesianLoop θ) r ≠ {1} := by
        intro heq; apply hc_st.2; ext x
        have hx : φ.symm x ∈ Loop.centerTorsionSet (CartesianLoop θ) r ↔
            φ.symm x ∈ ({1} : Set _) := by rw [heq]
        rw [Loop.map_mem_centerTorsionSet_iff φ.symm r x, Set.mem_singleton_iff] at hx
        rw [Set.mem_singleton_iff]
        exact hx.trans ⟨fun h ↦ φ.symm.injective (h.trans (map_one φ.symm).symm),
          fun h ↦ h ▸ map_one φ.symm⟩
      have hstr : IsStretchedTowards (CartesianLoop θ) p d r := by
        rw [isStretchedTowards_def]
        refine ⟨hc'.1.of_equiv φ.symm, ?_⟩
        rw [← Loop.natCard_centerTorsionSet_eq, Finite.one_lt_card_iff_nontrivial]
        by_contra hnt; apply hne_r
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨(Loop.isSubloop_centerTorsionSet _ r).one_mem,
          fun y hy ↦ ?_⟩
        by_contra hy1
        exact hnt ⟨⟨⟨y, hy⟩, ⟨1, (Loop.isSubloop_centerTorsionSet _ r).one_mem⟩,
          fun h ↦ hy1 (congrArg Subtype.val h)⟩⟩
      rw [isStretchedTowards_iff_of_isPExact hpr hstr.1 (CartesianLoop.isSubloop_centerSubloop θ)
        (CartesianLoop.centerSubloop_subset_center θ) ⟨CartesianLoop.centerSubloopEquiv θ⟩
        (CartesianLoop.quotientEquiv θ)] at hstr
      rcases hstr with ⟨z, hz, hz1, hcoset⟩
      refine ⟨z, hz, hz1, (mem_restrictedCocycles_ne_iff hpr).mpr ?_⟩
      exact ((cartesianLoop_mem_center_iff θ z 0).mp (hcoset (CartesianLoop.sec θ z) rfl)).2⟩
  Equiv.ofBijective toFun ⟨by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    have heq' : qExactToQClass F p d ⟨c₁, hc₁.1⟩ = qExactToQClass F p d ⟨c₂, hc₂.1⟩ :=
      (qClassPrimePowEquivOrbits F p d).injective (congrArg Subtype.val heq)
    exact Subtype.ext (congrArg (fun x : QExact F p d ↦ x.1)
      (qExactToQClass_injective F p d heq')), by
    rintro ⟨o, hnot, ho⟩
    rw [← compl_range_qExactToQClass, Set.mem_compl_iff, not_not] at hnot
    obtain ⟨⟨c, hc_ex⟩, hc_eq⟩ := hnot
    have hc_st : c ∈ QExactStretched F p d r := by
      rw [← LoopIsoClass.of_rep c, mem_qExactStretched_of_iff]
      refine ⟨by rw [LoopIsoClass.of_rep]; exact hc_ex, ?_⟩
      induction o using Quotient.ind with | _ θ =>
      have ho_eq : (qClassPrimePowEquivOrbits F p d).symm (Quotient.mk'' θ) =
          qExactToQClass F p d ⟨c, hc_ex⟩ := hc_eq.symm
      rw [qClassPrimePowEquivOrbits_symm_mk] at ho_eq
      have hc' := hc_ex; rw [← LoopIsoClass.of_rep c, mem_QExact_of_iff] at hc'
      have h1 : (⟨c, hc_ex⟩ : QExact F p d) =
          ⟨LoopIsoClass.of c.rep (LoopIsoClass.card_rep c),
            by rw [LoopIsoClass.of_rep]; exact hc_ex⟩ :=
        Subtype.ext (LoopIsoClass.of_rep c).symm
      rw [h1, qExactToQClass_of (F := F) p d c.rep (LoopIsoClass.card_rep c) _
        ⟨centerTorsionSetEquivFinZMod hc'.1⟩ hc'.2, QClass.of_eq_iff] at ho_eq
      rcases ho_eq with ⟨φ, _⟩
      rw [orbitMeetsRestrictedCocycles_mk] at ho
      rcases ho with ⟨z, hz, hz1, hθ⟩
      rw [mem_restrictedCocycles_ne_iff hpr] at hθ
      have hstr : IsStretchedTowards (CartesianLoop θ) p d r := by
        rw [isStretchedTowards_iff_of_isPExact hpr (hc'.1.of_equiv φ.symm)
          (CartesianLoop.isSubloop_centerSubloop θ) (CartesianLoop.centerSubloop_subset_center θ)
          ⟨CartesianLoop.centerSubloopEquiv θ⟩ (CartesianLoop.quotientEquiv θ)]
        refine ⟨z, hz, hz1, fun u hu ↦ ?_⟩
        rw [← CartesianLoop.eta u, show u.fst = z from hu, cartesianLoop_mem_center_iff]
        exact ⟨hz.1, hθ⟩
      have h1lt : 1 < Nat.card (Loop.centerTorsion c.rep r) := by
        rw [Nat.card_congr (Loop.centerTorsionEquiv φ.symm r).toEquiv]; exact hstr.2
      rw [← Loop.natCard_centerTorsionSet_eq, Finite.one_lt_card_iff_nontrivial] at h1lt
      rcases h1lt with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩⟩
      intro heq
      have hxm : x ∈ ({1} : Set c.rep) := heq ▸ hx
      have hym : y ∈ ({1} : Set c.rep) := heq ▸ hy
      rw [Set.mem_singleton_iff] at hxm hym
      exact hxy (Subtype.ext (hxm.trans hym.symm))
    refine ⟨⟨c, hc_st⟩, Subtype.ext ?_⟩
    change qClassPrimePowEquivOrbits F p d (qExactToQClass F p d ⟨c, hc_ex⟩) = o
    rw [hc_eq, Equiv.apply_symm_apply]⟩

end RestrictedCocycles

/-! ### 3. Stabilizer Subgroup `Aut*(F, p^d, z)` and Lemma `lem:restricted-ext`(iv) -/

section RestrictedExt

/-- Stabilizer subgroup `Aut*(F, p^d, z) = {g ∈ Aut*(F, p^d) | ⟨z^α⟩ = ⟨z⟩}`
(`lem:restricted-ext(iv)`). -/
def AutStarStab (F : Type*) [Loop F] (p d : ℕ) (z : F) (hz : z ∈ Loop.center F) :
    Subgroup (AutStar F (Fin d → ZMod p)) where
  carrier :=
    {g | let _ := Loop.centerGroup F
         Subgroup.zpowers (⟨g.alpha z, (Loop.map_mem_center_iff g.alpha z).mpr hz⟩ :
           Loop.center F) = Subgroup.zpowers (⟨z, hz⟩ : Loop.center F)}
  one_mem' := rfl
  mul_mem' {g g'} hg hg' := by
    let _ := Loop.centerGroup F
    change Subgroup.zpowers ((Loop.centerGroupEquiv g'.alpha).toMonoidHom
        ⟨g.alpha z, (Loop.map_mem_center_iff g.alpha z).mpr hz⟩) =
      Subgroup.zpowers (⟨z, hz⟩ : Loop.center F)
    rw [← MonoidHom.map_zpowers, hg, MonoidHom.map_zpowers]
    exact hg'
  inv_mem' {g} hg := by
    let _ := Loop.centerGroup F
    change Subgroup.zpowers ((Loop.centerGroupEquiv g.alpha).symm.toMonoidHom ⟨z, hz⟩) =
      Subgroup.zpowers (⟨z, hz⟩ : Loop.center F)
    conv_lhs => rw [← MonoidHom.map_zpowers, ← hg, MonoidHom.map_zpowers]
    congr 1
    apply Subtype.ext
    exact g.alpha.symm_apply_apply z

theorem mem_autStarStab_iff {F : Type*} [Loop F] {p d : ℕ} {z : F} (hz : z ∈ Loop.center F)
    {g : AutStar F (Fin d → ZMod p)} :
    g ∈ AutStarStab F p d z hz ↔
      (let _ := Loop.centerGroup F
       Subgroup.zpowers (⟨g.alpha z, (Loop.map_mem_center_iff g.alpha z).mpr hz⟩ :
         Loop.center F) = Subgroup.zpowers (⟨z, hz⟩ : Loop.center F)) := Iff.rfl

/-- Lemma `lem:restricted-ext`(iv): right group action of `Aut*(F, p^d, z)` on `C(F, p^d, z)`. -/
@[instance_reducible]
def mulActionOppositeRestrictedCocycles (F : Type*) [Loop F]
    (p d r : ℕ) (z : F) (hz : z ∈ Loop.centerTorsionSet F r) :
    MulAction (AutStarStab F p d z hz.1)ᵐᵒᵖ (restrictedCocycles F p d r z) where
  smul g θ := ⟨AutStar.actCocycle g.unop.1 θ.1, by
    have hz' : g.unop.1.alpha z ∈ Loop.centerTorsionSet F r :=
      (Loop.map_mem_centerTorsionSet_iff g.unop.1.alpha r z).mpr hz
    have hact := (actCocycle_mem_restrictedCocycles_iff hz g.unop.1 θ.1).mpr θ.2
    have heq : restrictedCocycles F p d r (g.unop.1.alpha z) = restrictedCocycles F p d r z :=
      restrictedCocycles_eq_of_zpowers_eq hz' hz ((mem_autStarStab_iff hz.1).mp g.unop.2)
    exact (SetLike.ext_iff.mp heq _).mp hact⟩
  one_smul θ := Subtype.ext (AutStar.actCocycle_one θ.1)
  mul_smul g₁ g₂ θ := Subtype.ext (AutStar.actCocycle_mul g₂.unop.1 g₁.unop.1 θ.1)

/-- The set of `Aut*(F, p^d, z)`-orbits `\boldO(F, p^d, z)` in `C(F, p^d, z)`. -/
def OOrbits (F : Type*) [Loop F] (p d r : ℕ) (z : F)
    (hz : z ∈ Loop.centerTorsionSet F r) : Type _ :=
  let _ := mulActionOppositeRestrictedCocycles F p d r z hz
  MulAction.orbitRel.Quotient (AutStarStab F p d z hz.1)ᵐᵒᵖ (restrictedCocycles F p d r z)

namespace OOrbits

/-- Quotient projection `C(F, p^d, z) → \boldO(F, p^d, z)`. -/
def mk {F : Type*} [Loop F] {p d r : ℕ} {z : F} {hz : z ∈ Loop.centerTorsionSet F r}
    (θ : restrictedCocycles F p d r z) : OOrbits F p d r z hz :=
  let _ := mulActionOppositeRestrictedCocycles F p d r z hz
  Quotient.mk'' θ

/-- Induction principle on `\boldO(F, p^d, z)`. -/
theorem ind {F : Type*} [Loop F] {p d r : ℕ} {z : F} {hz : z ∈ Loop.centerTorsionSet F r}
    {motive : OOrbits F p d r z hz → Prop}
    (h : ∀ θ : restrictedCocycles F p d r z, motive (mk θ)) : ∀ q, motive q :=
  let _ := mulActionOppositeRestrictedCocycles F p d r z hz
  Quotient.ind h

/-- Two restricted cocycles define the same orbit in `\boldO(F, p^d, z)` iff they are related by
an element of `Aut*(F, p^d, z)`. -/
theorem eq_iff {F : Type*} [Loop F] {p d r : ℕ} {z : F} {hz : z ∈ Loop.centerTorsionSet F r}
    {θ₁ θ₂ : restrictedCocycles F p d r z} :
    mk (hz := hz) θ₁ = mk (hz := hz) θ₂ ↔
      ∃ g : AutStarStab F p d z hz.1, AutStar.actCocycle g.1 θ₂.1 = θ₁.1 := by
  let _ := mulActionOppositeRestrictedCocycles F p d r z hz
  change Quotient.mk'' θ₁ = Quotient.mk'' θ₂ ↔ _
  rw [Quotient.eq]
  change (MulAction.orbitRel (AutStarStab F p d z hz.1)ᵐᵒᵖ
    (restrictedCocycles F p d r z)).r θ₁ θ₂ ↔ _
  rw [MulAction.orbitRel_apply]
  constructor
  · rintro ⟨g, hg⟩; exact ⟨g.unop, congrArg Subtype.val hg⟩
  · rintro ⟨g, hg⟩; exact ⟨MulOpposite.op g, Subtype.ext hg⟩

/-- Finiteness of `\boldO(F, p^d, z)` whenever `F` is finite and `p ≠ 0`. -/
instance instFinite {F : Type*} [Loop F] [Finite F] {p d r : ℕ} [NeZero p] {z : F}
    {hz : z ∈ Loop.centerTorsionSet F r} : Finite (OOrbits F p d r z hz) := by
  let _ := mulActionOppositeRestrictedCocycles F p d r z hz
  change Finite (MulAction.orbitRel.Quotient (AutStarStab F p d z hz.1)ᵐᵒᵖ
    (restrictedCocycles F p d r z))
  exact Quotient.finite _

end OOrbits

/-- Natural map from `OOrbits F p d r z hz` into `Aut*(F, p^d)`-orbits on `C(F, p^d)`. -/
def oorbitsToOrbits (F : Type*) [Loop F] (p d r : ℕ) (z : F)
    (hz : z ∈ Loop.centerTorsionSet F r) :
    OOrbits F p d r z hz →
      MulAction.orbitRel.Quotient (AutStar F (Fin d → ZMod p))ᵐᵒᵖ
        (NormCocycle F (Fin d → ZMod p)) :=
  let _ := mulActionOppositeRestrictedCocycles F p d r z hz
  Quotient.lift (fun θ : restrictedCocycles F p d r z ↦ (Quotient.mk'' θ.1 :
      MulAction.orbitRel.Quotient (AutStar F (Fin d → ZMod p))ᵐᵒᵖ
        (NormCocycle F (Fin d → ZMod p)))) fun _ _ hrel ↦ by
    change (MulAction.orbitRel (AutStarStab F p d z hz.1)ᵐᵒᵖ
      (restrictedCocycles F p d r z)).r _ _ at hrel
    rw [MulAction.orbitRel_apply] at hrel
    rcases hrel with ⟨g, hg⟩
    apply Quotient.sound
    change (MulAction.orbitRel (AutStar F (Fin d → ZMod p))ᵐᵒᵖ
      (NormCocycle F (Fin d → ZMod p))).r _ _
    rw [MulAction.orbitRel_apply]
    exact ⟨MulOpposite.op g.unop.1, congrArg Subtype.val hg⟩

theorem oorbitsToOrbits_mk (F : Type*) [Loop F] (p d r : ℕ) (z : F)
    (hz : z ∈ Loop.centerTorsionSet F r) (θ : restrictedCocycles F p d r z) :
    oorbitsToOrbits F p d r z hz (OOrbits.mk θ) = Quotient.mk'' θ.1 := rfl

end RestrictedExt

end Papers.arxiv_2602_17788
