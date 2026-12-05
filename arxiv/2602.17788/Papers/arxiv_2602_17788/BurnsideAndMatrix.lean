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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2602_17788.CocyclesAndAffineGroup

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Burnside Orbit Counting and Matrix Representation of `Aut*(F, A)`

Formalization of Section 5 and Appendix A from Fariha Iftikhar and Gábor P. Nagy,
*Enumeration of Nilpotent Loops by Orbit Counting* (`arXiv:2602.17788v1`), proved under standard
Lean axioms.

## Main declarations

- `AutStar.fixedPoints`, `AutStar.fixedAffineSubspace`: fixed-point sets `Fix(g)` of
  `g ∈ \mathrm{Aut}^*(F, A)` acting on `NormCocycle F A`, realized as an `AffineSubspace` over
  `ZMod p` whenever `A` is a `(ZMod p)`-module.
- `burnside_orbits_eq`, `burnside_centralExtClass_eq`, `natCard_centralExtClass_mul_eq_finsum`:
  Burnside's orbit-counting formula relating `|\boldQ(F, A)| = |C(F, A) / \mathrm{Aut}^*(F, A)|`
  to the sum of fixed-point counts over `\mathrm{Aut}^*(F, A)`.
- `fixedByEquivOfConj`, `fixedBy_card_isConj`, `burnside_conjClasses_rep_eq`,
  `burnside_conjClasses_eq`, `burnside_conjClasses_fintype_eq`: invariance of `|Fix(g)|` along
  conjugacy classes and the conjugacy-class reduction of Burnside's formula.
- `actLinearCocycle_coboundaryMap`, `actCocycle_sub_mem_coboundarySubgroup_iff`,
  `quotientCoboundaryEquivOrbits`: action invariance of `coboundarySubgroup F A` (`B(F, A)`) and
  equivalence between `Aut*(F, A)`-orbits on `C(F, A)` and on `C(F, A) / B(F, A)`.
- `exists_finEquiv_zero_eq_one`, `nonOneElem`, `nonOneEquiv`, `coordIndexEquiv`,
  `cocycleCoordEquiv`: enumeration of `F` with `x 0 = 1`, row-major block-consecutive flattening
  `(Fin m × Fin m) × Fin d ≃ Fin (d * m ^ 2)`, and the vectorization isomorphism
  `C(F, \mathbb{F}_p^d) \simeq_{\mathbb{F}_p} \mathbb{F}_p^{d(n-1)^2}`.
- `linMatrix`, `transVec`, `homBlockMatrix`, `homBlockRep`: matrix representation of the linear
  part `(α, β)`, translation row vector `b` arising from the twisted coboundary
  `(\partial \tau)^\alpha`, and the `(d(n-1)^2 + 1) × (d(n-1)^2 + 1)` homogeneous block
  representation `Aut*(F, \mathbb{F}_p^d) →* Mat(N + 1, \mathbb{F}_p)`.
- `mem_fixedBy_iff_vecMul_sub_one_eq`, `fintypeCard_vecMul_eq`, `fintypeCard_fixedBy_eq`,
  `fintypeCard_fixedBy_eq_of_transVec_eq_zero`, `burnside_conjClasses_matrix_eq`: rank-nullity
  formula for `|Fix(g)|` via solving `t(A - I) = -b` over `\mathbb{F}_p`, together with an
  explicit concrete verification on `F = Multiplicative (ZMod 3)`, `p = 2`, `d = 1`.

## Source correspondence

- `\label{sec:burnside}`: `burnside_orbits_eq`, `burnside_centralExtClass_eq`,
  `fixedByEquivOfConj`, `fixedBy_card_isConj`, `burnside_conjClasses_rep_eq`,
  `burnside_conjClasses_eq`, `AutStar.fixedAffineSubspace`, `quotientCoboundaryEquivOrbits`.
- `\label{app:matrix}`: `exists_finEquiv_zero_eq_one`, `nonOneElem`, `coordIndexEquiv`,
  `cocycleCoordEquiv`, `linMatrix`, `transVec`, `cocycleCoordEquiv_actCocycle`,
  `homBlockMatrix`, `vecMul_homBlockMatrix`, `homBlockRep`, `mem_fixedBy_iff_vecMul_sub_one_eq`,
  `fintypeCard_fixedBy_eq`, `burnside_conjClasses_matrix_eq`.
- Note on Appendix A translation vector: in `\label{app:matrix}`, the displayed formula for the
  translation vector omits the `\alpha^{-1}` twist in `b_{ij}` while the surrounding prose states
  that `\mathbf{b}` depends on `\alpha` and `\tau`; `transVec` uses the exact
  `(\partial \tau)^\alpha` term matching `\label{eq:Astar-action}` and the block-matrix
  multiplication law `homBlockMatrix_mul`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_17788

open scoped Matrix

/-! ### Section 1: Burnside Orbit Counting and Conjugacy-Class Reduction (`sec:burnside`) -/

section Burnside

section FixedPointsAPI

variable {F : Type*} {A : Type*} [MulOneClass F] [AddCommGroup A]

/-- Explicit form of the `(AutStar F A)ᵐᵒᵖ` action on `NormCocycle F A`. -/
theorem op_smul_normCocycle_eq (g : AutStar F A) (θ : NormCocycle F A) :
    MulOpposite.op g • θ = AutStar.actCocycle g θ := rfl

namespace AutStar

/-- The fixed-point set `Fix(g) = {θ ∈ C(F, A) | θ^g = θ}` for `g : AutStar F A`. -/
def fixedPoints (g : AutStar F A) : Set (NormCocycle F A) :=
  MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g)

theorem fixedPoints_def (g : AutStar F A) :
    fixedPoints g = {θ : NormCocycle F A | actCocycle g θ = θ} := rfl

@[simp, grind =]
theorem mem_fixedPoints_iff {g : AutStar F A} {θ : NormCocycle F A} :
    θ ∈ fixedPoints g ↔ actCocycle g θ = θ := Iff.rfl

/-- Whenever `A` is a `(ZMod p)`-module (in particular `A = \mathbb{F}_p^d`), the fixed-point set
`Fix(g)` of any `g : AutStar F A` is a `(ZMod p)`-affine subspace of `NormCocycle F A`. -/
def fixedAffineSubspace {p : ℕ} [Module (ZMod p) A] (g : AutStar F A) :
    AffineSubspace (ZMod p) (NormCocycle F A) where
  carrier := fixedPoints g
  smul_vsub_vadd_mem' c {θ₁ θ₂ θ₃} h₁ h₂ h₃ := by
    change actCocycle g (c • (θ₁ - θ₂) + θ₃) = c • (θ₁ - θ₂) + θ₃
    let k : Fin 3 → ZMod p := ![c, -c, 1]
    let θs : Fin 3 → NormCocycle F A := ![θ₁, θ₂, θ₃]
    have hk : ∑ i : Fin 3, k i = 1 := by
      rw [Fin.sum_univ_three]
      change c + (-c) + 1 = 1
      rw [add_neg_cancel, zero_add]
    have hcomb : c • (θ₁ - θ₂) + θ₃ = ∑ i : Fin 3, k i • θs i := by
      rw [Fin.sum_univ_three]
      change c • (θ₁ - θ₂) + θ₃ = c • θ₁ + (-c) • θ₂ + (1 : ZMod p) • θ₃
      rw [smul_sub, neg_smul, one_smul, sub_eq_add_neg]
    rw [hcomb, actCocycle_zmod_affineCombination g k θs hk, Fin.sum_univ_three,
      Fin.sum_univ_three]
    dsimp only [k, θs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mem_fixedPoints_iff.mp h₁, mem_fixedPoints_iff.mp h₂, mem_fixedPoints_iff.mp h₃]

@[simp]
theorem coe_fixedAffineSubspace {p : ℕ} [Module (ZMod p) A] (g : AutStar F A) :
    (fixedAffineSubspace (p := p) g : Set (NormCocycle F A)) = fixedPoints g := rfl

@[simp]
theorem mem_fixedAffineSubspace_iff {p : ℕ} [Module (ZMod p) A] {g : AutStar F A}
    {θ : NormCocycle F A} :
    θ ∈ fixedAffineSubspace (p := p) g ↔ actCocycle g θ = θ := Iff.rfl

end AutStar

/-- `Fintype` instance on `MulAction.fixedBy (NormCocycle F A) g` when `F` and `A` are finite
with decidable equality. -/
instance instFintypeFixedByNormCocycle [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A]
    (g : (AutStar F A)ᵐᵒᵖ) :
    Fintype (MulAction.fixedBy (NormCocycle F A) g) :=
  Subtype.fintype (fun θ : NormCocycle F A ↦ AutStar.actCocycle g.unop θ = θ)

end FixedPointsAPI

section BurnsideCounting

/-- Burnside's orbit-counting lemma for `(AutStar F A)ᵐᵒᵖ` acting on `NormCocycle F A`. -/
theorem burnside_orbits_eq {F A : Type*} [MulOneClass F] [AddCommGroup A]
    [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A]
    [Fintype (MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A))] :
    Fintype.card (MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A)) *
        Fintype.card (AutStar F A) =
      ∑ g : AutStar F A, Fintype.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g)) := by
  let _ : Fintype (AutStar F A)ᵐᵒᵖ := Fintype.ofEquiv (AutStar F A) MulOpposite.opEquiv
  have hburn :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (AutStar F A)ᵐᵒᵖ (NormCocycle F A)
  rw [Fintype.card_congr MulOpposite.opEquiv.symm] at hburn
  rw [← hburn]
  exact (Fintype.sum_equiv MulOpposite.opEquiv _ _ fun _ ↦ rfl).symm

/-- Burnside's orbit-counting formula expressed directly in terms of the central extension class
space `CentralExtClass F A` (`\boldQ(F, A)`). -/
theorem burnside_centralExtClass_eq {F A : Type*} [Loop F] [AddCommGroup A]
    [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A] :
    Nat.card (CentralExtClass F A) * Nat.card (AutStar F A) =
      ∑ g : AutStar F A, Fintype.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g)) := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A)) :=
    Quotient.fintype _
  rw [natCard_centralExtClass_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact burnside_orbits_eq

/-- Burnside's orbit-counting formula using `Nat.card` and `finsum` under
`[Finite F] [Finite A]`. -/
theorem natCard_centralExtClass_mul_eq_finsum {F A : Type*} [Loop F] [AddCommGroup A]
    [Finite F] [Finite A] :
    Nat.card (CentralExtClass F A) * Nat.card (AutStar F A) =
      ∑ᶠ g : AutStar F A,
        Nat.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g)) := by
  classical
  cases nonempty_fintype F
  cases nonempty_fintype A
  rw [finsum_eq_sum_of_fintype, burnside_centralExtClass_eq]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Nat.card_eq_fintype_card]

/-- Conjugation equivalence between fixed-point sets `Fix(g₁) ≃ Fix(g₂)` whenever
`c⁻¹ * g₁ * c = g₂`. -/
def fixedByEquivOfConj {F A : Type*} [MulOneClass F] [AddCommGroup A]
    {g₁ g₂ c : AutStar F A} (hc : c⁻¹ * g₁ * c = g₂) :
    MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g₁) ≃
      MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g₂) where
  toFun θ :=
    ⟨AutStar.actCocycle c θ.1, by
      change AutStar.actCocycle g₂ (AutStar.actCocycle c θ.1) = AutStar.actCocycle c θ.1
      have hmul : c * g₂ = g₁ * c := by
        calc c * g₂ = c * (c⁻¹ * g₁ * c) := by rw [hc]
          _ = (c * c⁻¹) * g₁ * c := by simp only [mul_assoc]
          _ = g₁ * c := by rw [mul_inv_cancel, one_mul]
      rw [← AutStar.actCocycle_mul, hmul, AutStar.actCocycle_mul]
      have hθ : AutStar.actCocycle g₁ θ.1 = θ.1 := θ.2
      rw [hθ]⟩
  invFun η :=
    ⟨AutStar.actCocycle c⁻¹ η.1, by
      change AutStar.actCocycle g₁ (AutStar.actCocycle c⁻¹ η.1) = AutStar.actCocycle c⁻¹ η.1
      have hmul : c⁻¹ * g₁ = g₂ * c⁻¹ := by
        calc c⁻¹ * g₁ = (c⁻¹ * g₁ * c) * c⁻¹ := by simp only [mul_assoc, mul_inv_cancel, mul_one]
          _ = g₂ * c⁻¹ := by rw [hc]
      rw [← AutStar.actCocycle_mul, hmul, AutStar.actCocycle_mul]
      have hη : AutStar.actCocycle g₂ η.1 = η.1 := η.2
      rw [hη]⟩
  left_inv θ := Subtype.ext <| by
    dsimp only
    rw [← AutStar.actCocycle_mul, mul_inv_cancel, AutStar.actCocycle_one]
  right_inv η := Subtype.ext <| by
    dsimp only
    rw [← AutStar.actCocycle_mul, inv_mul_cancel, AutStar.actCocycle_one]

/-- Fixed-point counts are constant on conjugacy classes of `AutStar F A`. -/
theorem fixedBy_card_isConj {F A : Type*} [MulOneClass F] [AddCommGroup A]
    [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A]
    {g₁ g₂ : AutStar F A} (h : IsConj g₁ g₂) :
    Fintype.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g₁)) =
      Fintype.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g₂)) := by
  rcases isConj_iff.mp h with ⟨c, hc⟩
  have hc' : (c⁻¹)⁻¹ * g₁ * c⁻¹ = g₂ := by simpa [inv_inv] using hc
  exact Fintype.card_congr (fixedByEquivOfConj hc')

/-- `Nat.card` version of conjugacy invariance of fixed-point counts. -/
theorem natCard_fixedBy_isConj {F A : Type*} [MulOneClass F] [AddCommGroup A]
    {g₁ g₂ : AutStar F A} (h : IsConj g₁ g₂) :
    Nat.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g₁)) =
      Nat.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g₂)) := by
  rcases isConj_iff.mp h with ⟨c, hc⟩
  have hc' : (c⁻¹)⁻¹ * g₁ * c⁻¹ = g₂ := by simpa [inv_inv] using hc
  exact Nat.card_congr (fixedByEquivOfConj hc')

/-- Canonical representative of a conjugacy class `C : ConjClasses G`. -/
noncomputable def conjClassRep {G : Type*} [Monoid G] (C : ConjClasses G) : G :=
  C.exists_rep.choose

theorem conjClasses_mk_conjClassRep {G : Type*} [Monoid G] (C : ConjClasses G) :
    ConjClasses.mk (conjClassRep C) = C :=
  C.exists_rep.choose_spec

theorem conjClassRep_mem_carrier {G : Type*} [Monoid G] (C : ConjClasses G) :
    conjClassRep C ∈ C.carrier :=
  ConjClasses.mem_carrier_iff_mk_eq.mpr (conjClasses_mk_conjClassRep C)

/-- Conjugacy-class reduction of Burnside's formula for any choice of representatives
`rep C ∈ C.carrier`. -/
theorem burnside_conjClasses_rep_eq {F A : Type*} [Loop F] [AddCommGroup A]
    [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A]
    (rep : ConjClasses (AutStar F A) → AutStar F A) (hrep : ∀ C, rep C ∈ C.carrier) :
    Nat.card (CentralExtClass F A) * Nat.card (AutStar F A) =
      ∑ᶠ C : ConjClasses (AutStar F A),
        Nat.card C.carrier *
          Fintype.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op (rep C))) := by
  classical
  let _ : Fintype (ConjClasses (AutStar F A)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, burnside_centralExtClass_eq]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (AutStar F A)) ConjClasses.mk]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hconst : ∀ g ∈ Finset.univ.filter (fun g ↦ ConjClasses.mk g = C),
      Fintype.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op g)) =
        Fintype.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op (rep C))) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    have hmk : ConjClasses.mk g = ConjClasses.mk (rep C) :=
      hg.2.trans (ConjClasses.mem_carrier_iff_mk_eq.mp (hrep C)).symm
    exact fixedBy_card_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1
  ext g
  simp [ConjClasses.mem_carrier_iff_mk_eq]

/-- Conjugacy-class reduction of Burnside's formula using `conjClassRep C`. -/
theorem burnside_conjClasses_eq {F A : Type*} [Loop F] [AddCommGroup A]
    [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A] :
    Nat.card (CentralExtClass F A) * Nat.card (AutStar F A) =
      ∑ᶠ C : ConjClasses (AutStar F A),
        Nat.card C.carrier *
          Fintype.card
            (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op (conjClassRep C))) :=
  burnside_conjClasses_rep_eq conjClassRep conjClassRep_mem_carrier

/-- `Fintype` finset-sum variant of the conjugacy-class Burnside reduction. -/
theorem burnside_conjClasses_fintype_eq {F A : Type*} [Loop F] [AddCommGroup A]
    [DecidableEq F] [Fintype F] [DecidableEq A] [Fintype A]
    [Fintype (MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A))]
    [Fintype (ConjClasses (AutStar F A))]
    [∀ C : ConjClasses (AutStar F A), Fintype C.carrier]
    (rep : ConjClasses (AutStar F A) → AutStar F A) (hrep : ∀ C, rep C ∈ C.carrier) :
    Fintype.card (MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A)) *
        Fintype.card (AutStar F A) =
      ∑ C : ConjClasses (AutStar F A),
        Fintype.card C.carrier *
          Fintype.card (MulAction.fixedBy (NormCocycle F A) (MulOpposite.op (rep C))) := by
  have h := burnside_conjClasses_rep_eq rep hrep
  rw [natCard_centralExtClass_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    finsum_eq_sum_of_fintype] at h
  rw [h]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Nat.card_eq_fintype_card]

end BurnsideCounting

section CoboundaryQuotient

variable {F : Type*} {A : Type*} [MulOneClass F] [AddCommGroup A]

/-- Conjugate a normalized map `σ : MapZero F A` by `(α, β) ∈ Aut(F) × Aut(A)`:
`x ↦ β (σ (α⁻¹ x))`. -/
def MapZero.conj (α : MulAut F) (β : AddAut A) (σ : MapZero F A) : MapZero F A where
  toFun x := β (σ (α.symm x))
  map_one' := by rw [MulEquiv.map_one, σ.map_one, map_zero]

@[simp]
theorem MapZero.conj_apply (α : MulAut F) (β : AddAut A) (σ : MapZero F A) (x : F) :
    MapZero.conj α β σ x = β (σ (α.symm x)) := rfl

/-- The linear action `(α, β)` carries coboundaries to coboundaries:
`actLinearCocycle α β (∂σ) = ∂(MapZero.conj α β σ)`. -/
theorem actLinearCocycle_coboundaryMap (α : MulAut F) (β : AddAut A) (σ : MapZero F A) :
    AutStar.actLinearCocycle α β (coboundaryMap F A σ) =
      coboundaryMap F A (MapZero.conj α β σ) := by
  refine NormCocycle.ext_curry fun x y ↦ ?_
  simp only [AutStar.actLinearCocycle_apply, coboundaryMap_apply, MapZero.conj_apply,
    ← map_mul α.symm, map_sub]

/-- `actLinearCocycle α β` preserves membership in `coboundarySubgroup F A` (`B(F, A)`). -/
theorem actLinearCocycle_mem_coboundarySubgroup_iff (α : MulAut F) (β : AddAut A)
    (b : NormCocycle F A) :
    AutStar.actLinearCocycle α β b ∈ coboundarySubgroup F A ↔ b ∈ coboundarySubgroup F A := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨MapZero.conj α.symm β.symm σ, NormCocycle.ext_curry fun x y ↦ ?_⟩
    have hxy := DFunLike.congr_fun hσ (α x, α y)
    simp only [coboundaryMap_apply, AutStar.actLinearCocycle_apply,
      MulEquiv.symm_apply_apply] at hxy
    rw [coboundaryMap_apply, MapZero.conj_apply, MapZero.conj_apply, MapZero.conj_apply]
    change β.symm (σ (α (x * y))) - β.symm (σ (α x)) - β.symm (σ (α y)) = b (x, y)
    rw [map_mul α, ← map_sub β.symm, ← map_sub β.symm, hxy, β.symm_apply_apply]
  · rintro ⟨σ, rfl⟩
    rw [actLinearCocycle_coboundaryMap]
    exact ⟨MapZero.conj α β σ, rfl⟩

/-- `actCocycle g` translates cosets `θ + ∂σ` of coboundaries onto `θ^g + ∂σ'`. -/
theorem actCocycle_add_coboundaryMap (g : AutStar F A) (θ : NormCocycle F A) (σ : MapZero F A) :
    AutStar.actCocycle g (θ + coboundaryMap F A σ) =
      AutStar.actCocycle g θ + coboundaryMap F A (MapZero.conj g.alpha g.beta σ) := by
  refine NormCocycle.ext_curry fun x y ↦ ?_
  simp only [AutStar.actCocycle_apply, NormCocycle.add_apply, coboundaryMap_apply,
    MapZero.conj_apply, ← map_mul g.alpha.symm, map_add, map_sub]
  abel

/-- `actCocycle (ofTau τ)` is pure translation by `coboundaryMap F A τ`. -/
theorem actCocycle_ofTau (τ : MapZero F A) (θ : NormCocycle F A) :
    AutStar.actCocycle (AutStar.ofTau τ) θ = θ + coboundaryMap F A τ := by
  refine NormCocycle.ext_curry fun x y ↦ ?_
  simp only [AutStar.actCocycle_apply, AutStar.ofTau_alpha, AutStar.ofTau_beta, AutStar.ofTau_tau,
    NormCocycle.add_apply, coboundaryMap_apply]
  have h1 : ∀ z : F, (1 : MulAut F).symm z = z := fun _ ↦ rfl
  simp only [h1, AddAut.zero_apply]
  abel

/-- `AutStar.actCocycle g` preserves the equivalence relation `θ₁ - θ₂ ∈ B(F, A)` modulo
coboundaries. -/
theorem actCocycle_sub_mem_coboundarySubgroup_iff (g : AutStar F A) (θ₁ θ₂ : NormCocycle F A) :
    AutStar.actCocycle g θ₁ - AutStar.actCocycle g θ₂ ∈ coboundarySubgroup F A ↔
      θ₁ - θ₂ ∈ coboundarySubgroup F A := by
  have hdiff :
      AutStar.actCocycle g θ₁ - AutStar.actCocycle g θ₂ =
        AutStar.actLinearCocycle g.alpha g.beta (θ₁ - θ₂) := by
    refine NormCocycle.ext_curry fun x y ↦ ?_
    simp only [NormCocycle.sub_apply, AutStar.actCocycle_apply, AutStar.actLinearCocycle_apply,
      map_sub]
    abel
  rw [hdiff, actLinearCocycle_mem_coboundarySubgroup_iff]

/-- Induced right action of `(AutStar F A)ᵐᵒᵖ` on the cohomology quotient
`C(F, A) / B(F, A)`. -/
instance instMulActionOppositeQuotientCoboundary :
    MulAction (AutStar F A)ᵐᵒᵖ (NormCocycle F A ⧸ coboundarySubgroup F A) where
  smul g q :=
    Quotient.map' (fun θ ↦ AutStar.actCocycle g.unop θ)
      (fun θ₁ θ₂ h ↦ by
        rw [QuotientAddGroup.leftRel_apply] at h ⊢
        change -AutStar.actCocycle g.unop θ₁ + AutStar.actCocycle g.unop θ₂ ∈
          coboundarySubgroup F A
        rw [← sub_eq_neg_add, actCocycle_sub_mem_coboundarySubgroup_iff, sub_eq_neg_add]
        exact h) q
  one_smul q := Quotient.inductionOn' q fun θ ↦
    congrArg QuotientAddGroup.mk (AutStar.actCocycle_one θ)
  mul_smul g₁ g₂ q := Quotient.inductionOn' q fun θ ↦
    congrArg QuotientAddGroup.mk (AutStar.actCocycle_mul g₂.unop g₁.unop θ)

end CoboundaryQuotient

/-- The orbits of `Aut*(F, A)` on the quotient `C(F, A) / B(F, A)` are in bijection with the
orbits on the full cocycle space `C(F, A)`. -/
noncomputable def quotientCoboundaryOrbitsEquivOrbits (F A : Type*) [MulOneClass F]
    [AddCommGroup A] :
    MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A ⧸ coboundarySubgroup F A) ≃
      MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A) :=
  let toFun :
      MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A ⧸ coboundarySubgroup F A) →
        MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A) :=
    Quotient.lift
      (fun q ↦ Quotient.liftOn' q (fun θ ↦ Quotient.mk'' θ) fun θ₁ θ₂ h ↦ Quotient.sound <| by
        rw [QuotientAddGroup.leftRel_apply] at h
        rcases h with ⟨τ, hτ⟩
        refine ⟨MulOpposite.op (AutStar.ofTau (-τ)), ?_⟩
        change AutStar.actCocycle (AutStar.ofTau (-τ)) θ₂ = θ₁
        rw [actCocycle_ofTau, map_neg, hτ]
        abel)
      fun q₁ q₂ hrel ↦ by
        rcases MulAction.orbitRel_apply.mp hrel with ⟨g, hg⟩
        induction q₁ using Quotient.inductionOn' with | _ θ₁ =>
        induction q₂ using Quotient.inductionOn' with | _ θ₂ =>
        change QuotientAddGroup.mk (AutStar.actCocycle g.unop θ₂) = QuotientAddGroup.mk θ₁ at hg
        rw [QuotientAddGroup.eq] at hg
        rcases hg with ⟨τ, hτ⟩
        refine Quotient.sound ⟨MulOpposite.op (g.unop * AutStar.ofTau τ), ?_⟩
        change AutStar.actCocycle (g.unop * AutStar.ofTau τ) θ₂ = θ₁
        rw [AutStar.actCocycle_mul, actCocycle_ofTau, hτ]
        abel
  let invFun :
      MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A) →
        MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A ⧸ coboundarySubgroup F A) :=
    Quotient.lift (fun θ ↦ Quotient.mk'' (QuotientAddGroup.mk θ)) fun θ₁ θ₂ hrel ↦ by
      rcases MulAction.orbitRel_apply.mp hrel with ⟨g, hg⟩
      refine Quotient.sound ⟨g, ?_⟩
      change QuotientAddGroup.mk (g • θ₂) = QuotientAddGroup.mk θ₁
      have hg' : g • θ₂ = θ₁ := hg
      rw [hg']
  { toFun := toFun
    invFun := invFun
    left_inv := Quotient.ind fun q ↦ by
      rcases Quotient.exists_rep q with ⟨θ, rfl⟩
      rfl
    right_inv := Quotient.ind fun _ ↦ rfl }

/-- For any loop `F` and abelian group `A`, `\boldQ(F, A)` is also in bijection with the
`Aut*(F, A)`-orbits on `C(F, A) / B(F, A)`. -/
noncomputable def centralExtClassEquivQuotientCoboundaryOrbits (F A : Type*) [Loop F]
    [AddCommGroup A] :
    CentralExtClass F A ≃
      MulAction.orbitRel.Quotient (AutStar F A)ᵐᵒᵖ (NormCocycle F A ⧸ coboundarySubgroup F A) :=
  (centralExtClassEquivOrbits F A).trans (quotientCoboundaryOrbitsEquivOrbits F A).symm

end Burnside

/-! ### Section 2: Matrix Interpretation of the Affine Action (`app:matrix`) -/

section MatrixInterpretation

section Indexing

/-- Every finite type with a distinguished `1` admits an enumeration `e : Fin |F| ≃ F` sending `0`
to `1`. -/
theorem exists_finEquiv_zero_eq_one (F : Type*) [One F] [Fintype F] :
    ∃ e : Fin (Fintype.card F) ≃ F, e 0 = 1 := by
  let _ : NeZero (Fintype.card F) := NeZero.of_pos Fintype.card_pos
  let φ := Fintype.equivFin F
  refine ⟨(Equiv.swap (0 : Fin (Fintype.card F)) (φ 1)).trans φ.symm, ?_⟩
  simp [φ]

/-- Index `i : Fin (|F| - 1)` mapped to the `(i + 1)`-th element `e ⟨i + 1, _⟩ : F`. -/
def nonOneElem {F : Type*} [Fintype F] (e : Fin (Fintype.card F) ≃ F)
    (i : Fin (Fintype.card F - 1)) : F :=
  e ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩

theorem nonOneElem_ne_one {F : Type*} [One F] [Fintype F] (e : Fin (Fintype.card F) ≃ F)
    (he0 : e 0 = 1) (i : Fin (Fintype.card F - 1)) : nonOneElem e i ≠ 1 := by
  intro h
  have hinj : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin (Fintype.card F)) = 0 :=
    e.injective (h.trans he0.symm)
  exact Nat.succ_ne_zero i.val (congrArg Fin.val hinj)

theorem nonOneElem_injective {F : Type*} [Fintype F] (e : Fin (Fintype.card F) ≃ F) :
    Function.Injective (nonOneElem e) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val (e.injective hij)
  dsimp only at hval
  omega

/-- Equivalence between `Fin (|F| - 1)` and `{x : F // x ≠ 1}` induced by an enumeration
`e : Fin |F| ≃ F` with `e 0 = 1`. -/
def nonOneEquiv {F : Type*} [One F] [Fintype F] (e : Fin (Fintype.card F) ≃ F)
    (he0 : e 0 = 1) : Fin (Fintype.card F - 1) ≃ {x : F // x ≠ 1} where
  toFun i := ⟨nonOneElem e i, nonOneElem_ne_one e he0 i⟩
  invFun x :=
    ⟨(e.symm x.1).val - 1, by
      have hne : (e.symm x.1).val ≠ 0 := by
        intro h0
        apply x.2
        have : e.symm x.1 = 0 := Fin.ext h0
        simpa [he0] using congrArg e this
      have hlt : (e.symm x.1).val < Fintype.card F := (e.symm x.1).isLt
      omega⟩
  left_inv i := Fin.ext (by simp [nonOneElem])
  right_inv x := Subtype.ext <| by
    have hne : (e.symm x.1).val ≠ 0 := by
      intro h0
      apply x.2
      have : e.symm x.1 = 0 := Fin.ext h0
      simpa [he0] using congrArg e this
    have hadd : (e.symm x.1).val - 1 + 1 = (e.symm x.1).val := Nat.sub_add_cancel (by omega)
    change e ⟨(e.symm x.1).val - 1 + 1, _⟩ = x.1
    simp [hadd]

@[simp]
theorem coe_nonOneEquiv {F : Type*} [One F] [Fintype F] (e : Fin (Fintype.card F) ≃ F)
    (he0 : e 0 = 1) (i : Fin (Fintype.card F - 1)) :
    (nonOneEquiv e he0 i : F) = nonOneElem e i := rfl

@[simp]
theorem nonOneElem_nonOneEquiv_symm {F : Type*} [One F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (x : {x : F // x ≠ 1}) :
    nonOneElem e ((nonOneEquiv e he0).symm x) = x.1 :=
  congrArg Subtype.val ((nonOneEquiv e he0).apply_symm_apply x)

/-- Block-consecutive row-major flattening `(Fin m × Fin m) × Fin d ≃ Fin (d * m ^ 2)`,
sending `((i, j), k)` to `(i * m + j) * d + k`. -/
def coordIndexEquiv (m d : ℕ) : (Fin m × Fin m) × Fin d ≃ Fin (d * m ^ 2) :=
  ((finProdFinEquiv : Fin m × Fin m ≃ Fin (m * m)).prodCongr (Equiv.refl (Fin d))).trans
    ((finProdFinEquiv : Fin (m * m) × Fin d ≃ Fin (m * m * d)).trans
      (finCongr (by rw [mul_comm, sq])))

@[simp]
theorem coordIndexEquiv_val (m d : ℕ) (i j : Fin m) (k : Fin d) :
    (coordIndexEquiv m d ((i, j), k)).val = (i.val * m + j.val) * d + k.val := by
  simp [coordIndexEquiv]
  ring

@[simp]
theorem coordIndexEquiv_symm_snd_val (m d : ℕ) (t : Fin (d * m ^ 2)) :
    ((coordIndexEquiv m d).symm t).2.val = t.val % d := by
  simp [coordIndexEquiv, Fin.modNat]

@[simp]
theorem coordIndexEquiv_symm_fst_snd_val (m d : ℕ) (t : Fin (d * m ^ 2)) :
    ((coordIndexEquiv m d).symm t).1.2.val = (t.val / d) % m := by
  simp [coordIndexEquiv, Fin.divNat, Fin.modNat]

@[simp]
theorem coordIndexEquiv_symm_fst_fst_val (m d : ℕ) (t : Fin (d * m ^ 2)) :
    ((coordIndexEquiv m d).symm t).1.1.val = (t.val / d) / m := by
  simp [coordIndexEquiv, Fin.divNat]

end Indexing

section Vectorization

/-- Vectorization linear isomorphism over `ZMod p` identifying `NormCocycle F (Fin d → ZMod p)`
with `Fin (d * (Fintype.card F - 1) ^ 2) → ZMod p`. -/
def cocycleCoordEquiv {F : Type*} [One F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) :
    NormCocycle F (Fin d → ZMod p) ≃ₗ[ZMod p]
      (Fin (d * (Fintype.card F - 1) ^ 2) → ZMod p) where
  toFun θ t :=
    let q := (coordIndexEquiv (Fintype.card F - 1) d).symm t
    θ (nonOneElem e q.1.1, nonOneElem e q.1.2) q.2
  invFun v :=
    { toFun := fun xy k ↦
        if hx : (e.symm xy.1).val = 0 then 0
        else if hy : (e.symm xy.2).val = 0 then 0
        else
          let i : Fin (Fintype.card F - 1) := ⟨(e.symm xy.1).val - 1, by
            have := (e.symm xy.1).isLt; omega⟩
          let j : Fin (Fintype.card F - 1) := ⟨(e.symm xy.2).val - 1, by
            have := (e.symm xy.2).isLt; omega⟩
          v (coordIndexEquiv (Fintype.card F - 1) d ((i, j), k))
      map_one_left' := fun y ↦ funext fun k ↦ by
        have h0 : (e.symm (1 : F)).val = 0 := by rw [← he0, e.symm_apply_apply]; rfl
        simp [h0]
      map_one_right' := fun x ↦ funext fun k ↦ by
        have h0 : (e.symm (1 : F)).val = 0 := by rw [← he0, e.symm_apply_apply]; rfl
        simp [h0] }
  left_inv θ := NormCocycle.ext_curry fun x y ↦ funext fun k ↦ by
    dsimp only
    rw [NormCocycle.coe_mk]
    dsimp only
    split_ifs with hx hy
    · have hx1 : x = 1 := by
        have : e.symm x = 0 := Fin.ext hx
        simpa [he0] using congrArg e this
      rw [hx1, θ.map_one_left, Pi.zero_apply]
    · have hy1 : y = 1 := by
        have : e.symm y = 0 := Fin.ext hy
        simpa [he0] using congrArg e this
      rw [hy1, θ.map_one_right, Pi.zero_apply]
    · rw [Equiv.symm_apply_apply]
      have hx' : (e.symm x).val - 1 + 1 = (e.symm x).val := Nat.sub_add_cancel (by omega)
      have hy' : (e.symm y).val - 1 + 1 = (e.symm y).val := Nat.sub_add_cancel (by omega)
      have hex : nonOneElem e ⟨(e.symm x).val - 1, by
          have := (e.symm x).isLt; omega⟩ = x := by
        change e ⟨(e.symm x).val - 1 + 1, _⟩ = x; simp [hx']
      have hey : nonOneElem e ⟨(e.symm y).val - 1, by
          have := (e.symm y).isLt; omega⟩ = y := by
        change e ⟨(e.symm y).val - 1 + 1, _⟩ = y; simp [hy']
      rw [hex, hey]
  right_inv v := funext fun t ↦ by
    dsimp only
    rw [NormCocycle.coe_mk]
    dsimp only
    set q := (coordIndexEquiv (Fintype.card F - 1) d).symm t
    have hq1 : (e.symm (nonOneElem e q.1.1)).val = q.1.1.val + 1 := by simp [nonOneElem]
    have hq2 : (e.symm (nonOneElem e q.1.2)).val = q.1.2.val + 1 := by simp [nonOneElem]
    split_ifs with hx hy
    · exfalso; exact Nat.succ_ne_zero _ (hq1.symm.trans hx)
    · exfalso; exact Nat.succ_ne_zero _ (hq2.symm.trans hy)
    · have hi : (⟨(e.symm (nonOneElem e q.1.1)).val - 1, by
          have := (e.symm (nonOneElem e q.1.1)).isLt; omega⟩ : Fin (Fintype.card F - 1)) =
          q.1.1 := by
        apply Fin.ext
        change (e.symm (nonOneElem e q.1.1)).val - 1 = q.1.1.val
        rw [hq1]
        rfl
      have hj : (⟨(e.symm (nonOneElem e q.1.2)).val - 1, by
          have := (e.symm (nonOneElem e q.1.2)).isLt; omega⟩ : Fin (Fintype.card F - 1)) =
          q.1.2 := by
        apply Fin.ext
        change (e.symm (nonOneElem e q.1.2)).val - 1 = q.1.2.val
        rw [hq2]
        rfl
      rw [hi, hj]
      change v (coordIndexEquiv (Fintype.card F - 1) d
        ((coordIndexEquiv (Fintype.card F - 1) d).symm t)) = v t
      rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem cocycleCoordEquiv_apply_coord {F : Type*} [One F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (θ : NormCocycle F (Fin d → ZMod p))
    (i j : Fin (Fintype.card F - 1)) (k : Fin d) :
    cocycleCoordEquiv e he0 p d θ (coordIndexEquiv (Fintype.card F - 1) d ((i, j), k)) =
      θ (nonOneElem e i, nonOneElem e j) k := by
  change θ (nonOneElem e ((coordIndexEquiv _ d).symm _).1.1,
    nonOneElem e ((coordIndexEquiv _ d).symm _).1.2) ((coordIndexEquiv _ d).symm _).2 = _
  rw [Equiv.symm_apply_apply]

theorem cocycleCoordEquiv_apply_idx {F : Type*} [One F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (θ : NormCocycle F (Fin d → ZMod p))
    (i j : Fin (Fintype.card F - 1)) (k : Fin d)
    (hlt : (i.val * (Fintype.card F - 1) + j.val) * d + k.val <
      d * (Fintype.card F - 1) ^ 2) :
    cocycleCoordEquiv e he0 p d θ
        ⟨(i.val * (Fintype.card F - 1) + j.val) * d + k.val, hlt⟩ =
      θ (nonOneElem e i, nonOneElem e j) k := by
  have heq : (⟨(i.val * (Fintype.card F - 1) + j.val) * d + k.val, hlt⟩ :
      Fin (d * (Fintype.card F - 1) ^ 2)) =
        coordIndexEquiv (Fintype.card F - 1) d ((i, j), k) :=
    Fin.ext (coordIndexEquiv_val (Fintype.card F - 1) d i j k).symm
  rw [heq, cocycleCoordEquiv_apply_coord]

@[simp]
theorem cocycleCoordEquiv_symm_apply {F : Type*} [One F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (v : Fin (d * (Fintype.card F - 1) ^ 2) → ZMod p)
    (i j : Fin (Fintype.card F - 1)) (k : Fin d) :
    (cocycleCoordEquiv e he0 p d).symm v (nonOneElem e i, nonOneElem e j) k =
      v (coordIndexEquiv (Fintype.card F - 1) d ((i, j), k)) := by
  rw [← cocycleCoordEquiv_apply_coord e he0 p d ((cocycleCoordEquiv e he0 p d).symm v) i j k,
    LinearEquiv.apply_symm_apply]

/-- Dimension consistency: `\dim_{\mathbb{F}_p} C(F, \mathbb{F}_p^d) = d(|F| - 1)^2`. -/
theorem finrank_normCocycle_zmod {F : Type*} [One F] [Fintype F] (p d : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (NormCocycle F (Fin d → ZMod p)) = d * (Fintype.card F - 1) ^ 2 := by
  obtain ⟨e, he0⟩ := exists_finEquiv_zero_eq_one F
  rw [(cocycleCoordEquiv e he0 p d).finrank_eq, Module.finrank_fin_fun]

/-- Cardinality consistency: `|C(F, \mathbb{F}_p^d)| = p^{d(|F| - 1)^2}`. -/
theorem fintypeCard_normCocycle_zmod {F : Type*} [One F] [Fintype F] [DecidableEq F]
    (p d : ℕ) [NeZero p] :
    Fintype.card (NormCocycle F (Fin d → ZMod p)) = p ^ (d * (Fintype.card F - 1) ^ 2) := by
  rw [NormCocycle.fintypeCard, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

end Vectorization

section Matrices

/-- The linear part `θ ↦ θ^{(α, β)}` on `NormCocycle F (Fin d → ZMod p)` promoted to a
`(ZMod p)`-linear map. -/
def actLinearCocycleLinearMap {F : Type*} [MulOneClass F] (p d : ℕ)
    (α : MulAut F) (β : AddAut (Fin d → ZMod p)) :
    NormCocycle F (Fin d → ZMod p) →ₗ[ZMod p] NormCocycle F (Fin d → ZMod p) :=
  AddMonoidHom.toZModLinearMap p
    { toFun := AutStar.actLinearCocycle α β
      map_zero' := NormCocycle.ext_curry fun _ _ ↦ by simp
      map_add' := fun _ _ ↦ NormCocycle.ext_curry fun _ _ ↦ by simp }

@[simp]
theorem actLinearCocycleLinearMap_apply {F : Type*} [MulOneClass F] (p d : ℕ)
    (α : MulAut F) (β : AddAut (Fin d → ZMod p)) (θ : NormCocycle F (Fin d → ZMod p)) :
    actLinearCocycleLinearMap p d α β θ = AutStar.actLinearCocycle α β θ := rfl

/-- The `d(n-1)^2 × d(n-1)^2` matrix `A` over `ZMod p` representing the linear part `(α, β)` via
row-vector right multiplication `t ↦ t ᵥ* A`. -/
noncomputable def linMatrix {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (α : MulAut F) (β : AddAut (Fin d → ZMod p)) :
    Matrix (Fin (d * (Fintype.card F - 1) ^ 2))
      (Fin (d * (Fintype.card F - 1) ^ 2)) (ZMod p) :=
  ((cocycleCoordEquiv e he0 p d).toLinearMap ∘ₗ
    actLinearCocycleLinearMap p d α β ∘ₗ
    (cocycleCoordEquiv e he0 p d).symm.toLinearMap).toMatrixRight'

theorem vecMul_linMatrix {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (α : MulAut F) (β : AddAut (Fin d → ZMod p))
    (v : Fin (d * (Fintype.card F - 1) ^ 2) → ZMod p) :
    v ᵥ* linMatrix e he0 p d α β =
      cocycleCoordEquiv e he0 p d
        (AutStar.actLinearCocycle α β ((cocycleCoordEquiv e he0 p d).symm v)) := by
  rw [← Matrix.toLinearMapRight'_apply, linMatrix, LinearEquiv.symm_apply_apply]
  rfl

@[simp]
theorem vecMul_cocycleCoordEquiv_linMatrix {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (α : MulAut F) (β : AddAut (Fin d → ZMod p)) (θ : NormCocycle F (Fin d → ZMod p)) :
    cocycleCoordEquiv e he0 p d θ ᵥ* linMatrix e he0 p d α β =
      cocycleCoordEquiv e he0 p d (AutStar.actLinearCocycle α β θ) := by
  rw [vecMul_linMatrix, LinearEquiv.symm_apply_apply]

theorem linMatrix_one {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) :
    linMatrix e he0 p d 1 0 = 1 := by
  apply Matrix.toLinearMapRight'.injective
  refine LinearMap.ext fun v ↦ ?_
  rw [Matrix.toLinearMapRight'_apply, vecMul_linMatrix, Matrix.toLinearMapRight'_one,
    LinearMap.id_apply]
  have hid : AutStar.actLinearCocycle (1 : MulAut F) (0 : AddAut (Fin d → ZMod p))
      ((cocycleCoordEquiv e he0 p d).symm v) = (cocycleCoordEquiv e he0 p d).symm v :=
    NormCocycle.ext_curry fun _ _ ↦ rfl
  rw [hid, LinearEquiv.apply_symm_apply]

theorem linMatrix_trans {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (α₁ α₂ : MulAut F) (β₁ β₂ : AddAut (Fin d → ZMod p)) :
    linMatrix e he0 p d (α₁.trans α₂) (β₁.trans β₂) =
      linMatrix e he0 p d α₁ β₁ * linMatrix e he0 p d α₂ β₂ := by
  apply Matrix.toLinearMapRight'.injective
  refine LinearMap.ext fun v ↦ ?_
  rw [Matrix.toLinearMapRight'_mul_apply, Matrix.toLinearMapRight'_apply,
    Matrix.toLinearMapRight'_apply, Matrix.toLinearMapRight'_apply,
    vecMul_linMatrix, vecMul_linMatrix, vecMul_linMatrix, LinearEquiv.symm_apply_apply]
  have hcomp : AutStar.actLinearCocycle (α₁.trans α₂) (β₁.trans β₂)
      ((cocycleCoordEquiv e he0 p d).symm v) =
      AutStar.actLinearCocycle α₂ β₂
        (AutStar.actLinearCocycle α₁ β₁ ((cocycleCoordEquiv e he0 p d).symm v)) :=
    NormCocycle.ext_curry fun _ _ ↦ rfl
  rw [hcomp]

theorem linMatrix_mul {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g h : AutStar F (Fin d → ZMod p)) :
    linMatrix e he0 p d (g * h).alpha (g * h).beta =
      linMatrix e he0 p d g.alpha g.beta * linMatrix e he0 p d h.alpha h.beta :=
  linMatrix_trans e he0 p d g.alpha h.alpha g.beta h.beta

/-- Explicit entry formula for `linMatrix`: block-permutation determined by `α` with diagonal
blocks given by the matrix of `β`. -/
theorem linMatrix_apply {F : Type*} [MulOneClass F] [Fintype F] [DecidableEq F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (α : MulAut F) (β : AddAut (Fin d → ZMod p))
    (i j i' j' : Fin (Fintype.card F - 1)) (k k' : Fin d) :
    linMatrix e he0 p d α β
        (coordIndexEquiv (Fintype.card F - 1) d ((i, j), k))
        (coordIndexEquiv (Fintype.card F - 1) d ((i', j'), k')) =
      if nonOneElem e i' = α (nonOneElem e i) ∧ nonOneElem e j' = α (nonOneElem e j)
      then β (Pi.single k 1) k' else 0 := by
  set r := coordIndexEquiv (Fintype.card F - 1) d ((i, j), k)
  set c := coordIndexEquiv (Fintype.card F - 1) d ((i', j'), k')
  have hrow :
      linMatrix e he0 p d α β r c = (Pi.single r (1 : ZMod p) ᵥ* linMatrix e he0 p d α β) c := by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [hrow, vecMul_linMatrix, cocycleCoordEquiv_apply_coord, AutStar.actLinearCocycle_apply]
  have hne₁ : α.symm (nonOneElem e i') ≠ 1 := fun h1 ↦
    nonOneElem_ne_one e he0 i' (by simpa using congrArg α h1)
  have hne₂ : α.symm (nonOneElem e j') ≠ 1 := fun h1 ↦
    nonOneElem_ne_one e he0 j' (by simpa using congrArg α h1)
  let i₁ : Fin (Fintype.card F - 1) :=
    (nonOneEquiv e he0).symm ⟨α.symm (nonOneElem e i'), hne₁⟩
  let j₁ : Fin (Fintype.card F - 1) :=
    (nonOneEquiv e he0).symm ⟨α.symm (nonOneElem e j'), hne₂⟩
  have hi₁ : nonOneElem e i₁ = α.symm (nonOneElem e i') :=
    nonOneElem_nonOneEquiv_symm e he0 _
  have hj₁ : nonOneElem e j₁ = α.symm (nonOneElem e j') :=
    nonOneElem_nonOneEquiv_symm e he0 _
  rw [← hi₁, ← hj₁]
  have heq_iff : (i₁ = i ∧ j₁ = j) ↔
      (nonOneElem e i' = α (nonOneElem e i) ∧ nonOneElem e j' = α (nonOneElem e j)) := by
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simpa using (congrArg α hi₁).symm, by simpa using (congrArg α hj₁).symm⟩
    · rintro ⟨h1, h2⟩
      refine ⟨nonOneElem_injective e ?_, nonOneElem_injective e ?_⟩
      · rw [hi₁, h1, α.symm_apply_apply]
      · rw [hj₁, h2, α.symm_apply_apply]
  split_ifs with hcond
  · obtain ⟨rfl, rfl⟩ := heq_iff.mpr hcond
    have hvec : (cocycleCoordEquiv e he0 p d).symm (Pi.single r (1 : ZMod p))
        (nonOneElem e i₁, nonOneElem e j₁) = (Pi.single k (1 : ZMod p) : Fin d → ZMod p) := by
      ext k₁
      rw [cocycleCoordEquiv_symm_apply]
      by_cases hk₁ : k₁ = k
      · subst hk₁; simp [r]
      · have hne : coordIndexEquiv (Fintype.card F - 1) d ((i₁, j₁), k₁) ≠ r := by
          intro he
          have := (coordIndexEquiv (Fintype.card F - 1) d).injective he
          exact hk₁ (congrArg Prod.snd this)
        simp [hne, hk₁]
    rw [hvec]
  · have hnot : ¬(i₁ = i ∧ j₁ = j) := fun h ↦ hcond (heq_iff.mp h)
    have hvec : (cocycleCoordEquiv e he0 p d).symm (Pi.single r (1 : ZMod p))
        (nonOneElem e i₁, nonOneElem e j₁) = 0 := by
      ext k₁
      rw [cocycleCoordEquiv_symm_apply, Pi.zero_apply]
      have hne : coordIndexEquiv (Fintype.card F - 1) d ((i₁, j₁), k₁) ≠ r := by
        intro he
        have hinj := (coordIndexEquiv (Fintype.card F - 1) d).injective he
        exact hnot ⟨congrArg (Prod.fst ∘ Prod.fst) hinj, congrArg (Prod.snd ∘ Prod.fst) hinj⟩
      simp [hne]
    rw [hvec, map_zero, Pi.zero_apply]

/-- The translation row vector `b` of `g = (α, β, τ) ∈ Aut*(F, \mathbb{F}_p^d)`, equal to the
coordinate vector of the twisted coboundary `(\partial τ)^α`. -/
def transVec {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g : AutStar F (Fin d → ZMod p)) :
    Fin (d * (Fintype.card F - 1) ^ 2) → ZMod p :=
  cocycleCoordEquiv e he0 p d
    (AutStar.actLinearCocycle g.alpha 0 (coboundaryMap F (Fin d → ZMod p) g.tau))

theorem transVec_eq_actCocycle_zero {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g : AutStar F (Fin d → ZMod p)) :
    transVec e he0 p d g = cocycleCoordEquiv e he0 p d (AutStar.actCocycle g 0) := by
  refine congrArg (cocycleCoordEquiv e he0 p d) ?_
  rw [AutStar.actCocycle_eq_actLinearCocycle_add]
  refine NormCocycle.ext_curry fun x y ↦ ?_
  simp

@[simp]
theorem transVec_apply_coord {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g : AutStar F (Fin d → ZMod p))
    (i j : Fin (Fintype.card F - 1)) (k : Fin d) :
    transVec e he0 p d g (coordIndexEquiv (Fintype.card F - 1) d ((i, j), k)) =
      coboundaryMap F (Fin d → ZMod p) g.tau
        (g.alpha.symm (nonOneElem e i), g.alpha.symm (nonOneElem e j)) k := by
  rw [transVec, cocycleCoordEquiv_apply_coord, AutStar.actLinearCocycle_apply, AddAut.zero_apply]

@[simp]
theorem transVec_one {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) :
    transVec e he0 p d 1 = 0 := by
  rw [transVec_eq_actCocycle_zero, AutStar.actCocycle_one, map_zero]

/-- Coordinate form of the affine action: `(θ^g)_coord = θ_coord * A + b`. -/
theorem cocycleCoordEquiv_actCocycle {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g : AutStar F (Fin d → ZMod p)) (θ : NormCocycle F (Fin d → ZMod p)) :
    cocycleCoordEquiv e he0 p d (AutStar.actCocycle g θ) =
      cocycleCoordEquiv e he0 p d θ ᵥ* linMatrix e he0 p d g.alpha g.beta +
        transVec e he0 p d g := by
  rw [AutStar.actCocycle_eq_actLinearCocycle_add, map_add, vecMul_cocycleCoordEquiv_linMatrix]
  rfl

theorem transVec_mul {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g h : AutStar F (Fin d → ZMod p)) :
    transVec e he0 p d (g * h) =
      transVec e he0 p d g ᵥ* linMatrix e he0 p d h.alpha h.beta + transVec e he0 p d h := by
  rw [transVec_eq_actCocycle_zero, AutStar.actCocycle_mul, cocycleCoordEquiv_actCocycle,
    ← transVec_eq_actCocycle_zero]

/-- Homogeneous `(d(n-1)^2 + 1) × (d(n-1)^2 + 1)` block matrix `[[A, 0], [b, 1]]` representing the
affine action of `g : AutStar F (Fin d → ZMod p)` by right row-vector multiplication. -/
noncomputable def homBlockMatrix {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g : AutStar F (Fin d → ZMod p)) :
    Matrix (Fin (d * (Fintype.card F - 1) ^ 2) ⊕ PUnit)
      (Fin (d * (Fintype.card F - 1) ^ 2) ⊕ PUnit) (ZMod p) :=
  Matrix.fromBlocks (linMatrix e he0 p d g.alpha g.beta) 0
    (Matrix.replicateRow PUnit (transVec e he0 p d g)) 1

/-- Homogeneous row-vector action `[x, 1] ᵥ* [[A, 0], [b, 1]] = [xA + b, 1]`. -/
theorem vecMul_homBlockMatrix {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g : AutStar F (Fin d → ZMod p))
    (x : Fin (d * (Fintype.card F - 1) ^ 2) → ZMod p) :
    (Sum.elim x (fun _ : PUnit ↦ (1 : ZMod p))) ᵥ* homBlockMatrix e he0 p d g =
      Sum.elim (x ᵥ* linMatrix e he0 p d g.alpha g.beta + transVec e he0 p d g)
        (fun _ : PUnit ↦ (1 : ZMod p)) := by
  rw [homBlockMatrix, Matrix.vecMul_fromBlocks]
  congr 1
  · ext j
    simp [Matrix.vecMul, dotProduct]
  · ext u
    simp

/-- Homogeneous matrix action on a cocycle's coordinate vector. -/
theorem cocycleCoordEquiv_homBlockMatrix {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g : AutStar F (Fin d → ZMod p)) (θ : NormCocycle F (Fin d → ZMod p)) :
    (Sum.elim (cocycleCoordEquiv e he0 p d θ) (fun _ : PUnit ↦ (1 : ZMod p))) ᵥ*
        homBlockMatrix e he0 p d g =
      Sum.elim (cocycleCoordEquiv e he0 p d (AutStar.actCocycle g θ))
        (fun _ : PUnit ↦ (1 : ZMod p)) := by
  rw [vecMul_homBlockMatrix, ← cocycleCoordEquiv_actCocycle]

theorem homBlockMatrix_one {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) :
    homBlockMatrix e he0 p d 1 = 1 := by
  rw [homBlockMatrix, AutStar.one_alpha, AutStar.one_beta, linMatrix_one, transVec_one,
    Matrix.replicateRow_zero]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem homBlockMatrix_mul {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g h : AutStar F (Fin d → ZMod p)) :
    homBlockMatrix e he0 p d (g * h) =
      homBlockMatrix e he0 p d g * homBlockMatrix e he0 p d h := by
  rw [homBlockMatrix, homBlockMatrix, homBlockMatrix, Matrix.fromBlocks_multiply]
  congr 1
  · rw [Matrix.zero_mul, add_zero, linMatrix_mul]
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [← Matrix.replicateRow_vecMul, Matrix.one_mul, ← Matrix.replicateRow_add, transVec_mul]
  · rw [Matrix.mul_zero, Matrix.one_mul, zero_add]

/-- The homogeneous block matrix representation
`\mathrm{Aut}^*(F, \mathbb{F}_p^d) →* \mathrm{Mat}_{d(n-1)^2 + 1}(\mathbb{F}_p)`. -/
noncomputable def homBlockRep {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) :
    AutStar F (Fin d → ZMod p) →*
      Matrix (Fin (d * (Fintype.card F - 1) ^ 2) ⊕ PUnit)
        (Fin (d * (Fintype.card F - 1) ^ 2) ⊕ PUnit) (ZMod p) where
  toFun := homBlockMatrix e he0 p d
  map_one' := homBlockMatrix_one e he0 p d
  map_mul' := homBlockMatrix_mul e he0 p d

@[simp]
theorem homBlockRep_apply {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g : AutStar F (Fin d → ZMod p)) :
    homBlockRep e he0 p d g = homBlockMatrix e he0 p d g := rfl

end Matrices

section FixedPointRank

/-- Characterization of fixed cocycles via the affine linear system `t(A - I) = -b`. -/
theorem mem_fixedBy_iff_vecMul_sub_one_eq {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g : AutStar F (Fin d → ZMod p)) (θ : NormCocycle F (Fin d → ZMod p)) :
    θ ∈ MulAction.fixedBy (NormCocycle F (Fin d → ZMod p)) (MulOpposite.op g) ↔
      cocycleCoordEquiv e he0 p d θ ᵥ* (linMatrix e he0 p d g.alpha g.beta - 1) =
        -transVec e he0 p d g := by
  rw [MulAction.mem_fixedBy, op_smul_normCocycle_eq]
  rw [← (cocycleCoordEquiv e he0 p d).injective.eq_iff, cocycleCoordEquiv_actCocycle]
  rw [Matrix.vecMul_sub, Matrix.vecMul_one]
  constructor
  · intro h
    calc cocycleCoordEquiv e he0 p d θ ᵥ* linMatrix e he0 p d g.alpha g.beta -
            cocycleCoordEquiv e he0 p d θ
        = cocycleCoordEquiv e he0 p d θ ᵥ* linMatrix e he0 p d g.alpha g.beta -
            (cocycleCoordEquiv e he0 p d θ ᵥ* linMatrix e he0 p d g.alpha g.beta +
              transVec e he0 p d g) := by nth_rw 2 [← h]
      _ = -transVec e he0 p d g := by abel
  · intro h
    calc cocycleCoordEquiv e he0 p d θ ᵥ* linMatrix e he0 p d g.alpha g.beta +
            transVec e he0 p d g
        = (cocycleCoordEquiv e he0 p d θ ᵥ* linMatrix e he0 p d g.alpha g.beta -
            cocycleCoordEquiv e he0 p d θ) + cocycleCoordEquiv e he0 p d θ +
            transVec e he0 p d g := by abel
      _ = -transVec e he0 p d g + cocycleCoordEquiv e he0 p d θ + transVec e he0 p d g := by
            rw [h]
      _ = cocycleCoordEquiv e he0 p d θ := by abel

/-- Cardinality of a solvable affine fiber `{v : Fin N → ZMod p // v ᵥ* M = w}` over `ZMod p`. -/
theorem fintypeCard_vecMul_eq_of_mem_range {p N : ℕ} [Fact p.Prime]
    (M : Matrix (Fin N) (Fin N) (ZMod p)) {w : Fin N → ZMod p}
    (hw : w ∈ LinearMap.range M.vecMulLinear) :
    Fintype.card {v : Fin N → ZMod p // v ᵥ* M = w} = p ^ (N - M.rank) := by
  classical
  rcases hw with ⟨v₀, hv₀⟩
  have hv₀' : v₀ ᵥ* M = w := hv₀
  let eKer : {v : Fin N → ZMod p // v ᵥ* M = w} ≃ LinearMap.ker M.vecMulLinear :=
    { toFun := fun v ↦ ⟨v.1 - v₀, by
        rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.sub_vecMul, v.2, hv₀',
          sub_self]⟩
      invFun := fun u ↦ ⟨u.1 + v₀, by
        rw [Matrix.add_vecMul, ← Matrix.vecMulLinear_apply, LinearMap.mem_ker.mp u.2, zero_add,
          hv₀']⟩
      left_inv := fun v ↦ Subtype.ext (sub_add_cancel v.1 v₀)
      right_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.1 v₀) }
  rw [Fintype.card_congr eKer, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  congr 1
  have hrn := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
  rw [Module.finrank_fin_fun] at hrn
  have hrk : Module.finrank (ZMod p) (LinearMap.range M.vecMulLinear) = M.rank := by
    rw [← Matrix.mulVecLin_transpose]
    exact Matrix.rank_transpose M ▸ rfl
  omega

/-- Cardinality of an unsolvable affine fiber `{v : Fin N → ZMod p // v ᵥ* M = w}` is `0`. -/
theorem fintypeCard_vecMul_eq_zero_of_not_mem_range {p N : ℕ} [Fact p.Prime]
    (M : Matrix (Fin N) (Fin N) (ZMod p)) {w : Fin N → ZMod p}
    (hw : w ∉ LinearMap.range M.vecMulLinear) :
    Fintype.card {v : Fin N → ZMod p // v ᵥ* M = w} = 0 := by
  let _ : IsEmpty {v : Fin N → ZMod p // v ᵥ* M = w} := ⟨fun ⟨v, hv⟩ ↦ hw ⟨v, hv⟩⟩
  exact Fintype.card_eq_zero

/-- Cardinality of any affine fiber `{v : Fin N → ZMod p // v ᵥ* M = w}` over a prime field
`ZMod p`. -/
theorem fintypeCard_vecMul_eq {p N : ℕ} [Fact p.Prime]
    (M : Matrix (Fin N) (Fin N) (ZMod p)) (w : Fin N → ZMod p)
    [Decidable (w ∈ LinearMap.range M.vecMulLinear)] :
    Fintype.card {v : Fin N → ZMod p // v ᵥ* M = w} =
      if w ∈ LinearMap.range M.vecMulLinear then p ^ (N - M.rank) else 0 := by
  split_ifs with hw
  · exact fintypeCard_vecMul_eq_of_mem_range M hw
  · exact fintypeCard_vecMul_eq_zero_of_not_mem_range M hw

/-- Homogeneous case (`w = 0`): the solution space `{v : Fin N → ZMod p // v ᵥ* M = 0}` has
cardinality `p ^ (N - M.rank)`. -/
theorem fintypeCard_vecMul_eq_zero {p N : ℕ} [Fact p.Prime]
    (M : Matrix (Fin N) (Fin N) (ZMod p)) :
    Fintype.card {v : Fin N → ZMod p // v ᵥ* M = 0} = p ^ (N - M.rank) :=
  fintypeCard_vecMul_eq_of_mem_range M (Submodule.zero_mem _)

private def fixedByEquivVecMul {F : Type*} [MulOneClass F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ)
    (g : AutStar F (Fin d → ZMod p)) :
    MulAction.fixedBy (NormCocycle F (Fin d → ZMod p)) (MulOpposite.op g) ≃
      {v : Fin (d * (Fintype.card F - 1) ^ 2) → ZMod p //
        v ᵥ* (linMatrix e he0 p d g.alpha g.beta - 1) = -transVec e he0 p d g} where
  toFun θ :=
    ⟨cocycleCoordEquiv e he0 p d θ.1,
      (mem_fixedBy_iff_vecMul_sub_one_eq e he0 p d g θ.1).mp θ.2⟩
  invFun v :=
    ⟨(cocycleCoordEquiv e he0 p d).symm v.1,
      (mem_fixedBy_iff_vecMul_sub_one_eq e he0 p d g _).mpr <| by simpa using v.2⟩
  left_inv θ := Subtype.ext ((cocycleCoordEquiv e he0 p d).symm_apply_apply θ.1)
  right_inv v := Subtype.ext ((cocycleCoordEquiv e he0 p d).apply_symm_apply v.1)

/-- Solvable branch of the fixed-point cardinality formula for
`g : AutStar F (Fin d → ZMod p)`. -/
theorem fintypeCard_fixedBy_eq_of_mem_range {F : Type*} [MulOneClass F] [Fintype F]
    [DecidableEq F] (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) [Fact p.Prime]
    {g : AutStar F (Fin d → ZMod p)}
    (hmem : -transVec e he0 p d g ∈
      LinearMap.range (linMatrix e he0 p d g.alpha g.beta - 1).vecMulLinear) :
    Fintype.card (MulAction.fixedBy (NormCocycle F (Fin d → ZMod p)) (MulOpposite.op g)) =
      p ^ (d * (Fintype.card F - 1) ^ 2 - (linMatrix e he0 p d g.alpha g.beta - 1).rank) := by
  rw [Fintype.card_congr (fixedByEquivVecMul e he0 p d g)]
  exact fintypeCard_vecMul_eq_of_mem_range _ hmem

/-- Unsolvable branch of the fixed-point cardinality formula for
`g : AutStar F (Fin d → ZMod p)`. -/
theorem fintypeCard_fixedBy_eq_zero_of_not_mem_range {F : Type*} [MulOneClass F] [Fintype F]
    [DecidableEq F] (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) [Fact p.Prime]
    {g : AutStar F (Fin d → ZMod p)}
    (hnmem : -transVec e he0 p d g ∉
      LinearMap.range (linMatrix e he0 p d g.alpha g.beta - 1).vecMulLinear) :
    Fintype.card (MulAction.fixedBy (NormCocycle F (Fin d → ZMod p)) (MulOpposite.op g)) = 0 := by
  rw [Fintype.card_congr (fixedByEquivVecMul e he0 p d g)]
  exact fintypeCard_vecMul_eq_zero_of_not_mem_range _ hnmem

/-- Fixed-point cardinality formula for `g : AutStar F (Fin d → ZMod p)` via the rank and
solvability of `t(A - I) = -b`. -/
theorem fintypeCard_fixedBy_eq {F : Type*} [MulOneClass F] [Fintype F] [DecidableEq F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) [Fact p.Prime]
    (g : AutStar F (Fin d → ZMod p))
    [Decidable (-transVec e he0 p d g ∈
      LinearMap.range (linMatrix e he0 p d g.alpha g.beta - 1).vecMulLinear)] :
    let L := linMatrix e he0 p d g.alpha g.beta
    let b := transVec e he0 p d g
    Fintype.card (MulAction.fixedBy (NormCocycle F (Fin d → ZMod p)) (MulOpposite.op g)) =
      if -b ∈ LinearMap.range (L - 1).vecMulLinear then
        p ^ (d * (Fintype.card F - 1) ^ 2 - (L - 1).rank)
      else 0 := by
  rw [Fintype.card_congr (fixedByEquivVecMul e he0 p d g)]
  exact fintypeCard_vecMul_eq _ _

/-- Homogeneous specialization (`transVec = 0`, in particular when `g.tau = 0`): the fixed-point
count equals `p ^ (d * (|F| - 1)^2 - rank (A - I))`. -/
theorem fintypeCard_fixedBy_eq_of_transVec_eq_zero {F : Type*} [MulOneClass F] [Fintype F]
    [DecidableEq F] (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) [Fact p.Prime]
    {g : AutStar F (Fin d → ZMod p)} (hb : transVec e he0 p d g = 0) :
    Fintype.card (MulAction.fixedBy (NormCocycle F (Fin d → ZMod p)) (MulOpposite.op g)) =
      p ^ (d * (Fintype.card F - 1) ^ 2 - (linMatrix e he0 p d g.alpha g.beta - 1).rank) := by
  apply fintypeCard_fixedBy_eq_of_mem_range e he0 p d
  rw [hb, neg_zero]
  exact Submodule.zero_mem _

/-- Constructively decidable existential form of the fixed-point cardinality formula. -/
theorem fintypeCard_fixedBy_eq_ite_exists {F : Type*} [MulOneClass F] [Fintype F] [DecidableEq F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) [Fact p.Prime]
    (g : AutStar F (Fin d → ZMod p)) :
    let L := linMatrix e he0 p d g.alpha g.beta
    let b := transVec e he0 p d g
    Fintype.card (MulAction.fixedBy (NormCocycle F (Fin d → ZMod p)) (MulOpposite.op g)) =
      if ∃ v : Fin (d * (Fintype.card F - 1) ^ 2) → ZMod p, v ᵥ* (L - 1) = -b then
        p ^ (d * (Fintype.card F - 1) ^ 2 - (L - 1).rank)
      else 0 := by
  intro L b
  split_ifs with hex
  · exact fintypeCard_fixedBy_eq_of_mem_range e he0 p d hex
  · exact fintypeCard_fixedBy_eq_zero_of_not_mem_range e he0 p d hex

/-- Combined conjugacy-class Burnside and matrix rank formula for
`|\boldQ(F, \mathbb{F}_p^d)|`. -/
theorem burnside_conjClasses_matrix_eq {F : Type*} [Loop F] [Fintype F]
    (e : Fin (Fintype.card F) ≃ F) (he0 : e 0 = 1) (p d : ℕ) [Fact p.Prime]
    (rep : ConjClasses (AutStar F (Fin d → ZMod p)) → AutStar F (Fin d → ZMod p))
    (hrep : ∀ C, rep C ∈ C.carrier) :
    Nat.card (CentralExtClass F (Fin d → ZMod p)) *
        Nat.card (AutStar F (Fin d → ZMod p)) =
      ∑ᶠ C : ConjClasses (AutStar F (Fin d → ZMod p)),
        Nat.card C.carrier *
          (let L := linMatrix e he0 p d (rep C).alpha (rep C).beta
           let b := transVec e he0 p d (rep C)
           if ∃ v : Fin (d * (Fintype.card F - 1) ^ 2) → ZMod p, v ᵥ* (L - 1) = -b then
             p ^ (d * (Fintype.card F - 1) ^ 2 - (L - 1).rank)
           else 0) := by
  classical
  rw [burnside_conjClasses_rep_eq rep hrep]
  refine finsum_congr fun C ↦ ?_
  rw [fintypeCard_fixedBy_eq_ite_exists e he0 p d (rep C)]

end FixedPointRank

end MatrixInterpretation

/-! ### Section 3: Concrete Non-Trivial Benchmark Check (`F = C_3`, `p = 2`, `d = 1`) -/

section ConcreteBenchmark

private lemma c3_card_eq : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
  simp

private lemma c3_dim_eq : 1 * (Fintype.card (Multiplicative (ZMod 3)) - 1) ^ 2 = 4 := by
  rw [c3_card_eq]; decide

/-- Canonical enumeration `Fin |C_3| ≃ Multiplicative (ZMod 3)` mapping `0` to `1`. -/
def c3Equiv : Fin (Fintype.card (Multiplicative (ZMod 3))) ≃ Multiplicative (ZMod 3) :=
  (finCongr (by simp : Fintype.card (Multiplicative (ZMod 3)) = 3)).trans
    { toFun := fun i ↦ Multiplicative.ofAdd (i.val : ZMod 3)
      invFun := fun x ↦ ⟨(Multiplicative.toAdd x).val, ZMod.val_lt _⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun x ↦ by
        change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℕ) : ZMod 3) = x
        simp }

theorem c3Equiv_zero : c3Equiv 0 = 1 := by
  simp [c3Equiv]

/-- Inversion automorphism `x ↦ x⁻¹` of `Multiplicative (ZMod 3)`. -/
def c3InvAut : MulAut (Multiplicative (ZMod 3)) where
  toFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by rw [toAdd_mul, neg_add, ofAdd_add]

/-- Normalized map `τ : Multiplicative (ZMod 3) → Fin 1 → ZMod 2` supported at `ofAdd 1`. -/
def c3TauNonSolv : MapZero (Multiplicative (ZMod 3)) (Fin 1 → ZMod 2) where
  toFun x _ := if x = Multiplicative.ofAdd (1 : ZMod 3) then 1 else 0
  map_one' := funext fun _ ↦ by
    have h : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd (1 : ZMod 3) := by decide
    simp [h]

/-- Normalized map `τ : Multiplicative (ZMod 3) → Fin 1 → ZMod 2` equal to `1` off identity. -/
def c3TauAffine : MapZero (Multiplicative (ZMod 3)) (Fin 1 → ZMod 2) where
  toFun x _ := if x = 1 then 0 else 1
  map_one' := funext fun _ ↦ by simp

private def c3Fin4Equiv :
    Fin (1 * (Fintype.card (Multiplicative (ZMod 3)) - 1) ^ 2) ≃ Fin 4 :=
  finCongr c3_dim_eq

private lemma nonOneElem_c3Equiv (i : Fin (Fintype.card (Multiplicative (ZMod 3)) - 1)) :
    nonOneElem c3Equiv i = Multiplicative.ofAdd (((i.val + 1 : ℕ) : ZMod 3)) := by
  simp [nonOneElem, c3Equiv]

private lemma c3InvAut_symm_nonOneElem (i : Fin (Fintype.card (Multiplicative (ZMod 3)) - 1)) :
    c3InvAut.symm (nonOneElem c3Equiv i) =
      nonOneElem c3Equiv ⟨1 - i.val,
        lt_of_lt_of_eq (by omega : 1 - i.val < 2) (by rw [c3_card_eq])⟩ := by
  have hi_lt : i.val < 2 := lt_of_lt_of_eq i.isLt (by rw [c3_card_eq])
  have hval : i.val = 0 ∨ i.val = 1 := by omega
  rw [nonOneElem_c3Equiv, nonOneElem_c3Equiv]
  change Multiplicative.ofAdd (-Multiplicative.toAdd
    (Multiplicative.ofAdd (((i.val + 1 : ℕ) : ZMod 3)))) = _
  rw [toAdd_ofAdd]
  rcases hval with h0 | h1
  · simp only [h0, Nat.zero_add, Nat.sub_zero, Nat.cast_one]; decide
  · simp only [h1, Nat.sub_self, Nat.zero_add, Nat.cast_one]; decide

private lemma c3_vecMul_sub_one
    (v : Fin (1 * (Fintype.card (Multiplicative (ZMod 3)) - 1) ^ 2) → ZMod 2)
    (t : Fin (1 * (Fintype.card (Multiplicative (ZMod 3)) - 1) ^ 2)) :
    (v ᵥ* (linMatrix c3Equiv c3Equiv_zero 2 1 c3InvAut 0 - 1)) t =
      v (c3Fin4Equiv.symm ⟨3 - (c3Fin4Equiv t).val, by omega⟩) - v t := by
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, vecMul_linMatrix]
  congr 1
  set q := (coordIndexEquiv (Fintype.card (Multiplicative (ZMod 3)) - 1) 1).symm t
  have hq : t = coordIndexEquiv (Fintype.card (Multiplicative (ZMod 3)) - 1) 1 q :=
    (Equiv.apply_symm_apply _ t).symm
  have hk : q.2.val = 0 := Fin.ext_iff.mp (Subsingleton.elim q.2 0)
  have hcard : Fintype.card (Multiplicative (ZMod 3)) - 1 = 2 := by rw [c3_card_eq]
  have ht_val : t.val = q.1.1.val * 2 + q.1.2.val := by
    have h1 := congrArg Fin.val hq
    rw [coordIndexEquiv_val, hk] at h1
    have h1' : t.val = (q.1.1.val * 2 + q.1.2.val) * 1 + 0 :=
      h1.trans (congrArg (fun m ↦ (q.1.1.val * m + q.1.2.val) * 1 + 0) hcard)
    omega
  have h1 : q.1.1.val < 2 := lt_of_lt_of_eq q.1.1.isLt hcard
  have h2 : q.1.2.val < 2 := lt_of_lt_of_eq q.1.2.isLt hcard
  have hsymm :
      (c3Fin4Equiv.symm ⟨3 - (c3Fin4Equiv t).val, by omega⟩) =
        coordIndexEquiv (Fintype.card (Multiplicative (ZMod 3)) - 1) 1
          ((⟨1 - q.1.1.val, lt_of_lt_of_eq (by omega : 1 - q.1.1.val < 2) hcard.symm⟩,
            ⟨1 - q.1.2.val, lt_of_lt_of_eq (by omega : 1 - q.1.2.val < 2) hcard.symm⟩), q.2) := by
    apply Fin.ext
    have hc : (coordIndexEquiv (Fintype.card (Multiplicative (ZMod 3)) - 1) 1
        ((⟨1 - q.1.1.val, lt_of_lt_of_eq (by omega : 1 - q.1.1.val < 2) hcard.symm⟩,
          ⟨1 - q.1.2.val, lt_of_lt_of_eq (by omega : 1 - q.1.2.val < 2) hcard.symm⟩), q.2)).val =
        ((1 - q.1.1.val) * 2 + (1 - q.1.2.val)) * 1 + 0 := by
      rw [coordIndexEquiv_val, hk]
      exact congrArg (fun m ↦ ((1 - q.1.1.val) * m + (1 - q.1.2.val)) * 1 + 0) hcard
    rw [hc]
    change 3 - t.val = ((1 - q.1.1.val) * 2 + (1 - q.1.2.val)) * 1 + 0
    omega
  rw [hsymm, ← cocycleCoordEquiv_symm_apply c3Equiv c3Equiv_zero 2 1 v]
  nth_rw 1 [hq]
  rw [cocycleCoordEquiv_apply_coord, AutStar.actLinearCocycle_apply, AddAut.zero_apply,
    c3InvAut_symm_nonOneElem, c3InvAut_symm_nonOneElem]

private lemma c3_coord_eq (a b : Fin (Fintype.card (Multiplicative (ZMod 3)) - 1)) :
    coordIndexEquiv (Fintype.card (Multiplicative (ZMod 3)) - 1) 1 ((a, b), 0) =
      c3Fin4Equiv.symm ⟨a.val * 2 + b.val, by
        have hcard : Fintype.card (Multiplicative (ZMod 3)) - 1 = 2 := by rw [c3_card_eq]
        have ha := lt_of_lt_of_eq a.isLt hcard
        have hb := lt_of_lt_of_eq b.isLt hcard
        omega⟩ := by
  apply Fin.ext
  have hcard : Fintype.card (Multiplicative (ZMod 3)) - 1 = 2 := by rw [c3_card_eq]
  rw [coordIndexEquiv_val]
  change (a.val * (Fintype.card (Multiplicative (ZMod 3)) - 1) + b.val) * 1 + 0 = a.val * 2 + b.val
  have h1 := congrArg (fun m ↦ (a.val * m + b.val) * 1 + 0) hcard
  omega

/-- Benchmark verification on `F = Multiplicative (ZMod 3)`, `p = 2`, `d = 1` (`N = 4`):
1. `homBlockMatrix` respects multiplication on non-trivial `g₁, g₂ : AutStar`;
2. for `g₀ = (c3InvAut, 0, 0)`, `rank (L - 1) = 2` and `|Fix(g₀)| = 4`;
3. for `g₁ = (c3InvAut, 0, c3TauNonSolv)`, `-b ∉ range (L - 1)` and `|Fix(g₁)| = 0`;
4. for `g₂ = (c3InvAut, 0, c3TauAffine)`, `b ≠ 0`, `-b ∈ range (L - 1)`, and `|Fix(g₂)| = 4`. -/
theorem benchmark_c3_zmod2 :
    let g₀ : AutStar (Multiplicative (ZMod 3)) (Fin 1 → ZMod 2) := ⟨c3InvAut, 0, 0⟩
    let g₁ : AutStar (Multiplicative (ZMod 3)) (Fin 1 → ZMod 2) := ⟨c3InvAut, 0, c3TauNonSolv⟩
    let g₂ : AutStar (Multiplicative (ZMod 3)) (Fin 1 → ZMod 2) := ⟨c3InvAut, 0, c3TauAffine⟩
    let L := linMatrix c3Equiv c3Equiv_zero 2 1 c3InvAut 0
    (homBlockMatrix c3Equiv c3Equiv_zero 2 1 (g₁ * g₂) =
      homBlockMatrix c3Equiv c3Equiv_zero 2 1 g₁ * homBlockMatrix c3Equiv c3Equiv_zero 2 1 g₂) ∧
    ((L - 1).rank = 2) ∧
    (Fintype.card
      (MulAction.fixedBy (NormCocycle (Multiplicative (ZMod 3)) (Fin 1 → ZMod 2))
        (MulOpposite.op g₀)) = 4) ∧
    (transVec c3Equiv c3Equiv_zero 2 1 g₁ ≠ 0 ∧
      Fintype.card
        (MulAction.fixedBy (NormCocycle (Multiplicative (ZMod 3)) (Fin 1 → ZMod 2))
          (MulOpposite.op g₁)) = 0) ∧
    (transVec c3Equiv c3Equiv_zero 2 1 g₂ ≠ 0 ∧
      Fintype.card
        (MulAction.fixedBy (NormCocycle (Multiplicative (ZMod 3)) (Fin 1 → ZMod 2))
          (MulOpposite.op g₂)) = 4) := by
  intro g₀ g₁ g₂ L
  let M := L - 1
  let t₀ := c3Fin4Equiv.symm 0
  let t₁ := c3Fin4Equiv.symm 1
  let t₂ := c3Fin4Equiv.symm 2
  let t₃ := c3Fin4Equiv.symm 3
  have ht01 : t₀ ≠ t₁ := c3Fin4Equiv.symm.injective.ne (by decide)
  have ht02 : t₀ ≠ t₂ := c3Fin4Equiv.symm.injective.ne (by decide)
  have ht03 : t₀ ≠ t₃ := c3Fin4Equiv.symm.injective.ne (by decide)
  have ht12 : t₁ ≠ t₂ := c3Fin4Equiv.symm.injective.ne (by decide)
  have ht13 : t₁ ≠ t₃ := c3Fin4Equiv.symm.injective.ne (by decide)
  have ht23 : t₂ ≠ t₃ := c3Fin4Equiv.symm.injective.ne (by decide)
  have ht_cases : ∀ t : Fin (1 * (Fintype.card (Multiplicative (ZMod 3)) - 1) ^ 2),
      t = t₀ ∨ t = t₁ ∨ t = t₂ ∨ t = t₃ := by
    intro t
    have hlt : (c3Fin4Equiv t).val < 4 := (c3Fin4Equiv t).isLt
    have hd : (c3Fin4Equiv t).val = 0 ∨ (c3Fin4Equiv t).val = 1 ∨
        (c3Fin4Equiv t).val = 2 ∨ (c3Fin4Equiv t).val = 3 := by omega
    rcases hd with h | h | h | h
    · left; exact c3Fin4Equiv.injective (Fin.ext h)
    · right; left; exact c3Fin4Equiv.injective (Fin.ext h)
    · right; right; left; exact c3Fin4Equiv.injective (Fin.ext h)
    · right; right; right; exact c3Fin4Equiv.injective (Fin.ext h)
  have hrev0 : c3Fin4Equiv.symm ⟨3 - (c3Fin4Equiv t₀).val, by omega⟩ = t₃ :=
    Fin.ext (by simp [t₀, t₃, c3Fin4Equiv])
  have hrev1 : c3Fin4Equiv.symm ⟨3 - (c3Fin4Equiv t₁).val, by omega⟩ = t₂ :=
    Fin.ext (by simp [t₁, t₂, c3Fin4Equiv])
  have hrev2 : c3Fin4Equiv.symm ⟨3 - (c3Fin4Equiv t₂).val, by omega⟩ = t₁ :=
    Fin.ext (by simp [t₁, t₂, c3Fin4Equiv])
  have hrev3 : c3Fin4Equiv.symm ⟨3 - (c3Fin4Equiv t₃).val, by omega⟩ = t₀ :=
    Fin.ext (by simp [t₀, t₃, c3Fin4Equiv])
  have hrange_iff : ∀ w : Fin (1 * (Fintype.card (Multiplicative (ZMod 3)) - 1) ^ 2) → ZMod 2,
      w ∈ LinearMap.range M.vecMulLinear ↔ (w t₀ = w t₃ ∧ w t₁ = w t₂) := by
    intro w
    constructor
    · rintro ⟨v, rfl⟩
      rw [Matrix.vecMulLinear_apply]
      have hv0 := c3_vecMul_sub_one v t₀
      have hv1 := c3_vecMul_sub_one v t₁
      have hv2 := c3_vecMul_sub_one v t₂
      have hv3 := c3_vecMul_sub_one v t₃
      rw [hrev0] at hv0; rw [hrev3] at hv3; rw [hrev1] at hv1; rw [hrev2] at hv2
      have hz2 : ∀ a b : ZMod 2, a - b = b - a := by decide
      exact ⟨hv0.trans ((hz2 (v t₃) (v t₀)).trans hv3.symm),
        hv1.trans ((hz2 (v t₂) (v t₁)).trans hv2.symm)⟩
    · rintro ⟨h03, h12⟩
      let v : Fin (1 * (Fintype.card (Multiplicative (ZMod 3)) - 1) ^ 2) → ZMod 2 :=
        fun t ↦ if t = t₀ then w t₀ else if t = t₁ then w t₁ else 0
      refine ⟨v, funext fun t ↦ ?_⟩
      rw [Matrix.vecMulLinear_apply, c3_vecMul_sub_one]
      have hz2 : ∀ a : ZMod 2, 0 - a = a := by decide
      rcases ht_cases t with rfl | rfl | rfl | rfl
      · rw [hrev0]; simp [v, ht03.symm, ht13.symm, hz2]
      · rw [hrev1]; simp [v, ht02.symm, ht12.symm, ht01.symm, hz2]
      · rw [hrev2]; simp [v, ht02.symm, ht12.symm, ht01.symm, h12]
      · rw [hrev3]; simp [v, ht03.symm, ht13.symm, h03]
  have hrank : M.rank = 2 := by
    have hrk : M.rank = Module.finrank (ZMod 2) (LinearMap.range M.vecMulLinear) := by
      rw [← Matrix.mulVecLin_transpose]
      exact (Matrix.rank_transpose M).symm
    let eR : LinearMap.range M.vecMulLinear ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
      { toFun := fun w ↦ ![w.1 t₀, w.1 t₁]
        invFun := fun y ↦
          ⟨fun t ↦ if t = t₀ ∨ t = t₃ then y 0 else y 1,
            (hrange_iff _).mpr ⟨by simp, by simp [ht01.symm, ht13, ht02.symm, ht23]⟩⟩
        left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (funext fun t ↦ by
          obtain ⟨h03, h12⟩ := (hrange_iff w).mp hw
          rcases ht_cases t with rfl | rfl | rfl | rfl
          · simp
          · simp [ht01.symm, ht13]
          · simp [ht02.symm, ht23, h12]
          · simp [h03])
        right_inv := fun y ↦ funext fun i ↦ by
          fin_cases i
          · simp
          · simp [ht01.symm, ht13]
        map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl }
    rw [hrk, eR.finrank_eq, Module.finrank_fin_fun]
  have hcard : Fintype.card (Multiplicative (ZMod 3)) - 1 = 2 := by rw [c3_card_eq]
  let i0 : Fin (Fintype.card (Multiplicative (ZMod 3)) - 1) :=
    ⟨0, lt_of_lt_of_eq (by omega : 0 < 2) hcard.symm⟩
  let i1 : Fin (Fintype.card (Multiplicative (ZMod 3)) - 1) :=
    ⟨1, lt_of_lt_of_eq (by omega : 1 < 2) hcard.symm⟩
  have ht0_coord : t₀ = coordIndexEquiv (Fintype.card (Multiplicative (ZMod 3)) - 1) 1
      ((i0, i0), 0) := (c3_coord_eq i0 i0).symm
  have ht1_coord : t₁ = coordIndexEquiv (Fintype.card (Multiplicative (ZMod 3)) - 1) 1
      ((i0, i1), 0) := (c3_coord_eq i0 i1).symm
  have ht2_coord : t₂ = coordIndexEquiv (Fintype.card (Multiplicative (ZMod 3)) - 1) 1
      ((i1, i0), 0) := (c3_coord_eq i1 i0).symm
  have ht3_coord : t₃ = coordIndexEquiv (Fintype.card (Multiplicative (ZMod 3)) - 1) 1
      ((i1, i1), 0) := (c3_coord_eq i1 i1).symm
  have hi0_inv : c3InvAut.symm (nonOneElem c3Equiv i0) = Multiplicative.ofAdd (2 : ZMod 3) := by
    rw [c3InvAut_symm_nonOneElem, nonOneElem_c3Equiv]
    change Multiplicative.ofAdd (((1 - 0 + 1 : ℕ) : ZMod 3)) = Multiplicative.ofAdd (2 : ZMod 3)
    decide
  have hi1_inv : c3InvAut.symm (nonOneElem c3Equiv i1) = Multiplicative.ofAdd (1 : ZMod 3) := by
    rw [c3InvAut_symm_nonOneElem, nonOneElem_c3Equiv]
    change Multiplicative.ofAdd (((1 - 1 + 1 : ℕ) : ZMod 3)) = Multiplicative.ofAdd (1 : ZMod 3)
    decide
  have hb1_0 : transVec c3Equiv c3Equiv_zero 2 1 g₁ t₀ = 1 := by
    rw [ht0_coord, transVec_apply_coord, coboundaryMap_apply, Pi.sub_apply, Pi.sub_apply]
    change c3TauNonSolv (c3InvAut.symm (nonOneElem c3Equiv i0) *
        c3InvAut.symm (nonOneElem c3Equiv i0)) 0 -
      c3TauNonSolv (c3InvAut.symm (nonOneElem c3Equiv i0)) 0 -
      c3TauNonSolv (c3InvAut.symm (nonOneElem c3Equiv i0)) 0 = 1
    rw [hi0_inv]; decide
  have hb1_3 : transVec c3Equiv c3Equiv_zero 2 1 g₁ t₃ = 0 := by
    rw [ht3_coord, transVec_apply_coord, coboundaryMap_apply, Pi.sub_apply, Pi.sub_apply]
    change c3TauNonSolv (c3InvAut.symm (nonOneElem c3Equiv i1) *
        c3InvAut.symm (nonOneElem c3Equiv i1)) 0 -
      c3TauNonSolv (c3InvAut.symm (nonOneElem c3Equiv i1)) 0 -
      c3TauNonSolv (c3InvAut.symm (nonOneElem c3Equiv i1)) 0 = 0
    rw [hi1_inv]; decide
  have hb2_0 : transVec c3Equiv c3Equiv_zero 2 1 g₂ t₀ = 1 := by
    rw [ht0_coord, transVec_apply_coord, coboundaryMap_apply, Pi.sub_apply, Pi.sub_apply]
    change c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i0) *
        c3InvAut.symm (nonOneElem c3Equiv i0)) 0 -
      c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i0)) 0 -
      c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i0)) 0 = 1
    rw [hi0_inv]; decide
  have hb2_1 : transVec c3Equiv c3Equiv_zero 2 1 g₂ t₁ = 0 := by
    rw [ht1_coord, transVec_apply_coord, coboundaryMap_apply, Pi.sub_apply, Pi.sub_apply]
    change c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i0) *
        c3InvAut.symm (nonOneElem c3Equiv i1)) 0 -
      c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i0)) 0 -
      c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i1)) 0 = 0
    rw [hi0_inv, hi1_inv]; decide
  have hb2_2 : transVec c3Equiv c3Equiv_zero 2 1 g₂ t₂ = 0 := by
    rw [ht2_coord, transVec_apply_coord, coboundaryMap_apply, Pi.sub_apply, Pi.sub_apply]
    change c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i1) *
        c3InvAut.symm (nonOneElem c3Equiv i0)) 0 -
      c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i1)) 0 -
      c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i0)) 0 = 0
    rw [hi0_inv, hi1_inv]; decide
  have hb2_3 : transVec c3Equiv c3Equiv_zero 2 1 g₂ t₃ = 1 := by
    rw [ht3_coord, transVec_apply_coord, coboundaryMap_apply, Pi.sub_apply, Pi.sub_apply]
    change c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i1) *
        c3InvAut.symm (nonOneElem c3Equiv i1)) 0 -
      c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i1)) 0 -
      c3TauAffine (c3InvAut.symm (nonOneElem c3Equiv i1)) 0 = 1
    rw [hi1_inv]; decide
  refine ⟨homBlockMatrix_mul c3Equiv c3Equiv_zero 2 1 g₁ g₂, hrank, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have htau0 : transVec c3Equiv c3Equiv_zero 2 1 g₀ = 0 := by
      ext t
      rw [transVec_eq_actCocycle_zero]
      have hact : AutStar.actCocycle g₀ 0 = 0 := by
        refine NormCocycle.ext_curry fun x y ↦ funext fun k ↦ ?_
        simp [g₀, AutStar.actCocycle_apply]
      rw [hact, map_zero, Pi.zero_apply]
    rw [fintypeCard_fixedBy_eq_of_transVec_eq_zero c3Equiv c3Equiv_zero 2 1 htau0]
    have hL0 : (linMatrix c3Equiv c3Equiv_zero 2 1 g₀.alpha g₀.beta - 1).rank = 2 := hrank
    rw [hL0, c3_dim_eq]; decide
  · intro h0
    have h0' := congrFun h0 t₀
    rw [hb1_0, Pi.zero_apply] at h0'
    exact one_ne_zero h0'
  · apply fintypeCard_fixedBy_eq_zero_of_not_mem_range c3Equiv c3Equiv_zero 2 1
    rw [hrange_iff]
    intro ⟨h03, _⟩
    simp only [Pi.neg_apply, hb1_0, hb1_3, neg_zero] at h03
    exact absurd h03 (by decide)
  · intro h0
    have h0' := congrFun h0 t₀
    rw [hb2_0, Pi.zero_apply] at h0'
    exact one_ne_zero h0'
  · have hmem : -transVec c3Equiv c3Equiv_zero 2 1 g₂ ∈
        LinearMap.range (linMatrix c3Equiv c3Equiv_zero 2 1 g₂.alpha g₂.beta - 1).vecMulLinear := by
      have hM : linMatrix c3Equiv c3Equiv_zero 2 1 g₂.alpha g₂.beta - 1 = M := rfl
      rw [hM, hrange_iff]
      simp [hb2_0, hb2_1, hb2_2, hb2_3]
    rw [fintypeCard_fixedBy_eq_of_mem_range c3Equiv c3Equiv_zero 2 1 (g := g₂) hmem]
    have hL2 : (linMatrix c3Equiv c3Equiv_zero 2 1 g₂.alpha g₂.beta - 1).rank = 2 := hrank
    rw [hL2, c3_dim_eq]; decide

end ConcreteBenchmark

end Papers.arxiv_2602_17788
