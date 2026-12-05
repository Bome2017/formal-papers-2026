module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Comparing
   Numbers of Diagonal Subsemigroups and Congruences for Semigroups", arXiv:2602.17286,
   https://arxiv.org/abs/2602.17286. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Congruence.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.GroupTheory.Semigroup.Monogenic

import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity

/-!
# Diagonal Subsemigroups, DSC Semigroups, and the DSC Coefficient

Basic definitions and introductory results from Barber and Ruškuc (`arXiv:2602.17286`):
diagonal subsemigroups (reflexive compatible relations on a semigroup), DSC semigroups (those in
which every diagonal subsemigroup is a congruence), the DSC coefficient
$\chi(S) = |\mathrm{Cong}(S)| / |\mathrm{Diag}(S)|$ for finite semigroups, periodic groups and
the integers, and the finite DSC characterization theorem.

## Main declarations

- `Papers.arxiv_2602_17286.DiagSubsemigroup`: reflexive compatible relations on a magma/semigroup,
  together with `DiagSubsemigroup.equivSubsemigroup`, `DiagSubsemigroup.ofCon`, `comap`,
  `restrict`, `ofMulOpposite`, and `mulEquivCongr`.
- `Papers.arxiv_2602_17286.IsDSC`: the property that every diagonal subsemigroup is a congruence.
- `Papers.arxiv_2602_17286.dscCoeff`: the DSC coefficient $\chi(S) \in \mathbb{Q}$.
- `Papers.arxiv_2602_17286.isDSC_of_isPeriodic_group`,
  `Papers.arxiv_2602_17286.isDSC_of_finite_group`,
  `Papers.arxiv_2602_17286.not_isDSC_multiplicative_int`.
- `Papers.arxiv_2602_17286.IsGroupSemigroup`,
  `Papers.arxiv_2602_17286.isDSC_iff_isGroupSemigroup`,
  `Papers.arxiv_2602_17286.dscCoeff_eq_one_iff_isGroupSemigroup`.

## Source correspondence

- `Ratio.tex` (`arXiv:2602.17286`):
  - Section 1 (Introduction): `DiagSubsemigroup`, `IsDSC`, `dscCoeff`,
    `isDSC_of_isPeriodic_group`, `not_isDSC_multiplicative_int`.
  - Theorem `\label{motivation theorem}`: `isDSC_iff_isGroupSemigroup`,
    `dscCoeff_eq_one_iff_isGroupSemigroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17286

/-! ### 1. Diagonal Subsemigroups -/

/-- A diagonal subsemigroup of a multiplicative structure `S`: a reflexive binary relation on `S`
compatible with multiplication (equivalently, a subsemigroup of `S × S` containing the diagonal). -/
structure DiagSubsemigroup (S : Type*) [Mul S] where
  /-- The underlying binary relation on `S`. -/
  r : S → S → Prop
  /-- Reflexivity: the diagonal `{(x, x) | x ∈ S}` is contained in the relation. -/
  refl' : ∀ x : S, r x x
  /-- Multiplicative compatibility: `(w, x) ∈ ρ` and `(y, z) ∈ ρ` imply `(w * y, x * z) ∈ ρ`. -/
  mul' : ∀ ⦃w x y z : S⦄, r w x → r y z → r (w * y) (x * z)

namespace DiagSubsemigroup

section Mul

variable {S T : Type*} [Mul S] [Mul T]

/-- Function-like coercion viewing a diagonal subsemigroup as a binary relation `S → S → Prop`. -/
instance instFunLike : FunLike (DiagSubsemigroup S) S (S → Prop) where
  coe ρ := ρ.r
  coe_injective ρ σ h := by cases ρ; cases σ; congr

/-- Membership of an ordered pair `(x, y) : S × S` in a diagonal subsemigroup. -/
instance instMembershipProd : Membership (S × S) (DiagSubsemigroup S) where
  mem ρ p := ρ p.1 p.2

@[simp]
theorem coe_mk (r : S → S → Prop) (hr : ∀ x, r x x)
    (hm : ∀ ⦃w x y z⦄, r w x → r y z → r (w * y) (x * z)) (x y : S) :
    (DiagSubsemigroup.mk r hr hm) x y = r x y := rfl

@[simp]
theorem mem_iff (ρ : DiagSubsemigroup S) (p : S × S) : p ∈ ρ ↔ ρ p.1 p.2 := Iff.rfl

/-- Extensionality for diagonal subsemigroups. -/
@[ext]
theorem ext {ρ σ : DiagSubsemigroup S} (h : ∀ x y : S, ρ x y ↔ σ x y) : ρ = σ :=
  DFunLike.ext' (funext fun x ↦ funext fun y ↦ propext (h x y))

/-- Every diagonal subsemigroup is reflexive. -/
@[simp]
theorem refl (ρ : DiagSubsemigroup S) (x : S) : ρ x x := ρ.refl' x

/-- Every diagonal subsemigroup is compatible with multiplication. -/
theorem mul (ρ : DiagSubsemigroup S) {w x y z : S} (h₁ : ρ w x) (h₂ : ρ y z) :
    ρ (w * y) (x * z) := ρ.mul' h₁ h₂

end Mul

/-- The smallest diagonal subsemigroup (the equality diagonal `Δ_S`). -/
def bot (S : Type*) [Mul S] : DiagSubsemigroup S where
  r x y := x = y
  refl' _ := rfl
  mul' _ _ _ _ h₁ h₂ := h₁ ▸ h₂ ▸ rfl

@[simp]
theorem bot_apply {S : Type*} [Mul S] (x y : S) : bot S x y ↔ x = y := Iff.rfl

/-- Every multiplicative structure admits at least one diagonal subsemigroup (`bot S`). -/
instance instNonempty {S : Type*} [Mul S] : Nonempty (DiagSubsemigroup S) := ⟨bot S⟩

/-- Finiteness of the set of diagonal subsemigroups on a finite carrier. -/
instance instFinite {S : Type*} [Mul S] [Finite S] : Finite (DiagSubsemigroup S) :=
  Finite.of_injective (fun ρ : DiagSubsemigroup S ↦ (ρ : S → S → Prop)) DFunLike.coe_injective

/-- View a diagonal subsemigroup as a subsemigroup of the direct square `S × S`. -/
def toSubsemigroup {S : Type*} [Mul S] (ρ : DiagSubsemigroup S) : Subsemigroup (S × S) where
  carrier := {p : S × S | ρ p.1 p.2}
  mul_mem' := fun ha hb ↦ ρ.mul ha hb

@[simp]
theorem mem_toSubsemigroup_iff {S : Type*} [Mul S] (ρ : DiagSubsemigroup S) (p : S × S) :
    p ∈ ρ.toSubsemigroup ↔ ρ p.1 p.2 := Iff.rfl

/-- Equivalence between `DiagSubsemigroup S` and subsemigroups of `S × S` containing the
diagonal. -/
def equivSubsemigroup (S : Type*) [Mul S] :
    DiagSubsemigroup S ≃ {U : Subsemigroup (S × S) // ∀ s : S, (s, s) ∈ U} where
  toFun ρ := ⟨ρ.toSubsemigroup, fun s ↦ ρ.refl s⟩
  invFun U :=
    { r := fun x y ↦ (x, y) ∈ U.1
      refl' := U.2
      mul' := fun _ _ _ _ h₁ h₂ ↦ U.1.mul_mem h₁ h₂ }
  left_inv ρ := by ext x y; rfl
  right_inv U := by ext ⟨x, y⟩; rfl

@[simp]
theorem equivSubsemigroup_apply_val {S : Type*} [Mul S] (ρ : DiagSubsemigroup S) :
    (equivSubsemigroup S ρ).1 = ρ.toSubsemigroup := by rfl

@[simp]
theorem equivSubsemigroup_symm_apply {S : Type*} [Mul S]
    (U : {U : Subsemigroup (S × S) // ∀ s : S, (s, s) ∈ U}) (x y : S) :
    (equivSubsemigroup S).symm U x y ↔ (x, y) ∈ U.1 := Iff.rfl

section Mul

variable {S T : Type*} [Mul S] [Mul T]

/-- View a congruence `c : Con S` as a diagonal subsemigroup. -/
def ofCon (c : Con S) : DiagSubsemigroup S where
  r x y := c x y
  refl' := c.refl
  mul' := fun _ _ _ _ h₁ h₂ ↦ c.mul h₁ h₂

@[simp]
theorem ofCon_apply (c : Con S) (x y : S) : ofCon c x y ↔ c x y := Iff.rfl

/-- The inclusion `Con S → DiagSubsemigroup S` is injective. -/
theorem ofCon_injective : Function.Injective (ofCon (S := S)) := fun c d h ↦
  Con.ext fun x y ↦ by simpa [ofCon_apply] using congrFun (congrFun (congrArg DFunLike.coe h) x) y

/-- Pullback of a diagonal subsemigroup along a multiplicative homomorphism. -/
def comap (f : S →ₙ* T) (ρ : DiagSubsemigroup T) : DiagSubsemigroup S where
  r x y := ρ (f x) (f y)
  refl' x := ρ.refl (f x)
  mul' _ _ _ _ h₁ h₂ := by simpa [map_mul] using ρ.mul h₁ h₂

@[simp]
theorem comap_apply (f : S →ₙ* T) (ρ : DiagSubsemigroup T) (x y : S) :
    comap f ρ x y ↔ ρ (f x) (f y) := Iff.rfl

/-- Restriction of a diagonal subsemigroup to a subsemigroup `U`. -/
def restrict (U : Subsemigroup S) (ρ : DiagSubsemigroup S) : DiagSubsemigroup U :=
  comap ⟨Subtype.val, fun _ _ ↦ rfl⟩ ρ

@[simp]
theorem restrict_apply (U : Subsemigroup S) (ρ : DiagSubsemigroup S) (x y : U) :
    restrict U ρ x y ↔ ρ x.1 y.1 := Iff.rfl

/-- Transfer of a diagonal subsemigroup to the opposite multiplicative structure `Sᵐᵒᵖ`. -/
def ofMulOpposite (ρ : DiagSubsemigroup S) : DiagSubsemigroup Sᵐᵒᵖ where
  r x y := ρ x.unop y.unop
  refl' x := ρ.refl x.unop
  mul' _ _ _ _ h₁ h₂ := ρ.mul h₂ h₁

@[simp]
theorem ofMulOpposite_apply (ρ : DiagSubsemigroup S) (x y : Sᵐᵒᵖ) :
    ofMulOpposite ρ x y ↔ ρ x.unop y.unop := Iff.rfl

/-- Transport of diagonal subsemigroups along a multiplicative isomorphism `S ≃* T`. -/
def mulEquivCongr (e : S ≃* T) : DiagSubsemigroup S ≃ DiagSubsemigroup T where
  toFun ρ := comap e.symm.toMulHom ρ
  invFun σ := comap e.toMulHom σ
  left_inv ρ := by ext x y; simp
  right_inv σ := by ext x y; simp

@[simp]
theorem mulEquivCongr_apply (e : S ≃* T) (ρ : DiagSubsemigroup S) (x y : T) :
    mulEquivCongr e ρ x y ↔ ρ (e.symm x) (e.symm y) := Iff.rfl

@[simp]
theorem mulEquivCongr_symm_apply (e : S ≃* T) (σ : DiagSubsemigroup T) (x y : S) :
    (mulEquivCongr e).symm σ x y ↔ σ (e x) (e y) := Iff.rfl

/-- Transport of congruences along a multiplicative isomorphism `S ≃* T`. -/
def conMulEquivCongr (e : S ≃* T) : Con S ≃ Con T where
  toFun c := c.comap e.symm (map_mul e.symm)
  invFun d := d.comap e (map_mul e)
  left_inv c := by ext x y; simp [Con.comap_rel]
  right_inv d := by ext x y; simp [Con.comap_rel]

@[simp]
theorem conMulEquivCongr_apply (e : S ≃* T) (c : Con S) (x y : T) :
    conMulEquivCongr e c x y ↔ c (e.symm x) (e.symm y) := Iff.rfl

/-- Convert a diagonal subsemigroup whose underlying relation is an equivalence relation into a
congruence `Con S`. -/
def toCon (ρ : DiagSubsemigroup S) (h : Equivalence ρ) : Con S where
  r x y := ρ x y
  iseqv := h
  mul' h₁ h₂ := ρ.mul h₁ h₂

@[simp]
theorem toCon_apply (ρ : DiagSubsemigroup S) (h : Equivalence ρ) (x y : S) :
    toCon ρ h x y ↔ ρ x y := Iff.rfl

@[simp]
theorem ofCon_toCon (ρ : DiagSubsemigroup S) (h : Equivalence ρ) : ofCon (toCon ρ h) = ρ := by
  ext x y; rfl

end Mul

end DiagSubsemigroup

/-! ### 2. DSC Semigroups and the DSC Coefficient -/

/-- A multiplicative structure `S` is DSC if every diagonal subsemigroup on `S` is a congruence
(equivalently, an equivalence relation). -/
def IsDSC (S : Type*) [Mul S] : Prop :=
  ∀ ρ : DiagSubsemigroup S, Equivalence ρ

theorem isDSC_def (S : Type*) [Mul S] :
    IsDSC S = ∀ ρ : DiagSubsemigroup S, Equivalence ρ := by rfl

@[simp]
theorem isDSC_iff {S : Type*} [Mul S] :
    IsDSC S ↔ ∀ ρ : DiagSubsemigroup S, Equivalence ρ := Iff.rfl

/-- `S` is DSC iff every diagonal subsemigroup arises from a congruence via `ofCon`. -/
theorem isDSC_iff_surjective_ofCon {S : Type*} [Mul S] :
    IsDSC S ↔ Function.Surjective (DiagSubsemigroup.ofCon (S := S)) := by
  constructor
  · intro h ρ
    exact ⟨ρ.toCon (h ρ), ρ.ofCon_toCon (h ρ)⟩
  · intro h ρ
    obtain ⟨c, rfl⟩ := h ρ
    exact c.iseqv

/-- Being DSC is invariant under multiplicative isomorphism. -/
theorem isDSC_of_mulEquiv {S T : Type*} [Mul S] [Mul T] (e : S ≃* T) (hS : IsDSC S) :
    IsDSC T := by
  intro σ
  have h := hS ((DiagSubsemigroup.mulEquivCongr e).symm σ)
  refine ⟨fun x ↦ σ.refl x, fun {x y} hxy ↦ ?_, fun {x y z} hxy hyz ↦ ?_⟩
  · have h' := h.symm (x := e.symm x) (y := e.symm y) (by simpa using hxy)
    simpa using h'
  · have h' := h.trans (x := e.symm x) (y := e.symm y) (z := e.symm z)
      (by simpa using hxy) (by simpa using hyz)
    simpa using h'

/-- Surjective homomorphic images of DSC structures are DSC. -/
theorem isDSC_of_surjective {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T)
    (hf : Function.Surjective f) (hS : IsDSC S) : IsDSC T := by
  intro σ
  have h := hS (DiagSubsemigroup.comap f σ)
  refine ⟨fun x ↦ σ.refl x, fun {x y} hxy ↦ ?_, fun {x y z} hxy hyz ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    exact h.symm hxy
  · obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    obtain ⟨c, rfl⟩ := hf z
    exact h.trans hxy hyz

/-- A multiplicative structure `S` is DSC iff its opposite `Sᵐᵒᵖ` is DSC. -/
theorem isDSC_mulOpposite_iff {S : Type*} [Mul S] : IsDSC Sᵐᵒᵖ ↔ IsDSC S := by
  constructor
  · intro h ρ
    have h' := h ρ.ofMulOpposite
    exact ⟨fun x ↦ ρ.refl x, fun {x y} hxy ↦ h'.symm (x := MulOpposite.op x)
      (y := MulOpposite.op y) hxy, fun {x y z} hxy hyz ↦ h'.trans (x := MulOpposite.op x)
      (y := MulOpposite.op y) (z := MulOpposite.op z) hxy hyz⟩
  · intro h σ
    let ρ : DiagSubsemigroup S :=
      { r := fun x y ↦ σ (MulOpposite.op x) (MulOpposite.op y)
        refl' := fun x ↦ σ.refl (MulOpposite.op x)
        mul' := fun _ _ _ _ h₁ h₂ ↦ σ.mul h₂ h₁ }
    have h' := h ρ
    exact ⟨fun x ↦ σ.refl x, fun {x y} hxy ↦ h'.symm hxy,
      fun {x y z} hxy hyz ↦ h'.trans hxy hyz⟩

/-- The DSC coefficient $\chi(S) = |\mathrm{Cong}(S)| / |\mathrm{Diag}(S)|$ of a semigroup `S`. -/
noncomputable def dscCoeff (S : Type*) [Mul S] : ℚ :=
  (Nat.card (Con S) : ℚ) / (Nat.card (DiagSubsemigroup S) : ℚ)

theorem dscCoeff_def (S : Type*) [Mul S] :
    dscCoeff S = (Nat.card (Con S) : ℚ) / (Nat.card (DiagSubsemigroup S) : ℚ) := by rfl

private theorem finite_con {S : Type*} [Mul S] [Finite S] : Finite (Con S) :=
  Finite.of_injective (fun c : Con S ↦ (c : S → S → Prop)) DFunLike.coe_injective

private theorem natCard_con_pos {S : Type*} [Mul S] [Finite S] : 0 < Nat.card (Con S) := by
  have : Finite (Con S) := finite_con
  have : Nonempty (Con S) := ⟨⊥⟩
  exact Nat.card_pos

private theorem natCard_diag_pos {S : Type*} [Mul S] [Finite S] :
    0 < Nat.card (DiagSubsemigroup S) := Nat.card_pos

private theorem natCard_con_le_natCard_diag {S : Type*} [Mul S] [Finite S] :
    Nat.card (Con S) ≤ Nat.card (DiagSubsemigroup S) :=
  Nat.card_le_card_of_injective DiagSubsemigroup.ofCon DiagSubsemigroup.ofCon_injective

/-- For any finite multiplicative structure `S`, `0 < χ(S)`. -/
theorem dscCoeff_pos (S : Type*) [Mul S] [Finite S] : 0 < dscCoeff S := by
  rw [dscCoeff_def]
  have h1 : (0 : ℚ) < Nat.card (Con S) := Nat.cast_pos.mpr natCard_con_pos
  have h2 : (0 : ℚ) < Nat.card (DiagSubsemigroup S) := Nat.cast_pos.mpr natCard_diag_pos
  exact div_pos h1 h2

/-- For any finite multiplicative structure `S`, `χ(S) ≤ 1`. -/
theorem dscCoeff_le_one (S : Type*) [Mul S] [Finite S] : dscCoeff S ≤ 1 := by
  rw [dscCoeff_def]
  have h2 : (0 : ℚ) < Nat.card (DiagSubsemigroup S) := Nat.cast_pos.mpr natCard_diag_pos
  rw [div_le_one h2]
  exact_mod_cast natCard_con_le_natCard_diag (S := S)

/-- For a finite multiplicative structure `S`, `χ(S) = 1` iff `S` is DSC. -/
theorem dscCoeff_eq_one_iff_isDSC (S : Type*) [Mul S] [Finite S] :
    dscCoeff S = 1 ↔ IsDSC S := by
  have : Finite (Con S) := finite_con
  have h2 : (Nat.card (DiagSubsemigroup S) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt natCard_diag_pos)
  rw [dscCoeff_def, div_eq_one_iff_eq h2, Nat.cast_inj, isDSC_iff_surjective_ofCon]
  let _ : Fintype (Con S) := Fintype.ofFinite (Con S)
  let _ : Fintype (DiagSubsemigroup S) := Fintype.ofFinite (DiagSubsemigroup S)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  constructor
  · intro hcard
    exact ((Fintype.bijective_iff_injective_and_card DiagSubsemigroup.ofCon).mpr
      ⟨DiagSubsemigroup.ofCon_injective, hcard⟩).2
  · intro hsurj
    exact Fintype.card_of_bijective ⟨DiagSubsemigroup.ofCon_injective, hsurj⟩

/-- Isomorphic multiplicative structures have the same DSC coefficient. -/
theorem dscCoeff_eq_of_mulEquiv {S T : Type*} [Mul S] [Mul T] (e : S ≃* T) :
    dscCoeff S = dscCoeff T := by
  rw [dscCoeff_def, dscCoeff_def,
    Nat.card_congr (DiagSubsemigroup.conMulEquivCongr e),
    Nat.card_congr (DiagSubsemigroup.mulEquivCongr e)]

/-! ### 3. Periodic Groups and the Integers -/

private theorem rel_pow {G : Type*} [Group G] (ρ : DiagSubsemigroup G) {x y : G}
    (h : ρ x y) (n : ℕ) : ρ (x ^ n) (y ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ρ.mul ih h

/-- Every periodic group is DSC. -/
theorem isDSC_of_isPeriodic_group {G : Type*} [Group G] (hP : Semigroup.IsPeriodic G) :
    IsDSC G := by
  intro ρ
  have hinv : ∀ {x y : G}, ρ x y → ρ x⁻¹ y⁻¹ := by
    intro x y hxy
    obtain ⟨n₁, hn₁⟩ := hP.exists_isIdempotentElem_ppow x
    obtain ⟨n₂, hn₂⟩ := hP.exists_isIdempotentElem_ppow y
    rw [Semigroup.ppow_eq_pow] at hn₁ hn₂
    have hr₁ : x ^ (n₁ : ℕ) = 1 := mul_left_cancel (hn₁.trans (mul_one _).symm)
    have hr₂ : y ^ (n₂ : ℕ) = 1 := mul_left_cancel (hn₂.trans (mul_one _).symm)
    have hpos : 0 < (n₁ : ℕ) * (n₂ : ℕ) := Nat.mul_pos n₁.pos n₂.pos
    have hxpow : x ^ ((n₁ : ℕ) * (n₂ : ℕ)) = 1 := by rw [pow_mul, hr₁, one_pow]
    have hypow : y ^ ((n₁ : ℕ) * (n₂ : ℕ)) = 1 := by rw [mul_comm, pow_mul, hr₂, one_pow]
    have hxinv : x⁻¹ = x ^ ((n₁ : ℕ) * (n₂ : ℕ) - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hpos, hxpow]
    have hyinv : y⁻¹ = y ^ ((n₁ : ℕ) * (n₂ : ℕ) - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hpos, hypow]
    rw [hxinv, hyinv]
    exact rel_pow ρ hxy _
  refine ⟨fun x ↦ ρ.refl x, fun {x y} hxy ↦ ?_, fun {x y z} hxy hyz ↦ ?_⟩
  · have h := ρ.mul (ρ.mul (ρ.refl y) (hinv hxy)) (ρ.refl x)
    simpa [mul_assoc] using h
  · have h := ρ.mul (ρ.mul hxy (ρ.refl y⁻¹)) hyz
    simpa [mul_assoc] using h

/-- Every finite group is DSC. -/
theorem isDSC_of_finite_group (G : Type*) [Group G] [Finite G] : IsDSC G :=
  isDSC_of_isPeriodic_group (Semigroup.IsPeriodic.of_finite G)

/-- The infinite cyclic group `Multiplicative ℤ` is not DSC. -/
theorem not_isDSC_multiplicative_int : ¬ IsDSC (Multiplicative ℤ) := by
  intro h
  let ρ : DiagSubsemigroup (Multiplicative ℤ) :=
    { r := fun x y ↦ Multiplicative.toAdd x ≤ Multiplicative.toAdd y
      refl' := fun _ ↦ le_rfl
      mul' := fun _ _ _ _ h₁ h₂ ↦ add_le_add h₁ h₂ }
  have h01 : ρ (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd (1 : ℤ)) := by
    change (0 : ℤ) ≤ 1
    decide
  have hsymm : (1 : ℤ) ≤ 0 := (h ρ).symm h01
  exact (by decide : ¬ ((1 : ℤ) ≤ 0)) hsymm

/-! ### 4. Finite DSC Semigroups Are Precisely Finite Groups -/

/-- A semigroup `S` is a group semigroup if `Set.univ` is a subgroup subset (i.e., `S` admits a
two-sided identity and two-sided inverses for its given multiplication). -/
def IsGroupSemigroup (S : Type*) [Semigroup S] : Prop :=
  Semigroup.IsSubgroupSet (Set.univ : Set S)

theorem isGroupSemigroup_def (S : Type*) [Semigroup S] :
    IsGroupSemigroup S = Semigroup.IsSubgroupSet (Set.univ : Set S) := by rfl

/-- `IsGroupSemigroup S` holds iff `S` admits a `Group` structure extending its `Semigroup`. -/
theorem isGroupSemigroup_iff_exists_group (S : Type*) [Semigroup S] :
    IsGroupSemigroup S ↔ ∃ g : Group S, g.toSemigroup = ‹Semigroup S› := by
  constructor
  · intro h
    rw [isGroupSemigroup_def, Semigroup.isSubgroupSet_iff] at h
    obtain ⟨e, -, -, hid, -, hinv⟩ := h
    classical
    choose inv hinv_mul using fun x : S ↦ hinv x (Set.mem_univ x)
    refine ⟨{
      mul := (· * ·)
      mul_assoc := mul_assoc
      one := e
      one_mul := fun x ↦ (hid x (Set.mem_univ x)).1
      mul_one := fun x ↦ (hid x (Set.mem_univ x)).2
      inv := inv
      inv_mul_cancel := fun x ↦ (hinv_mul x).2.2
    }, rfl⟩
  · rintro ⟨g, hg⟩
    cases hg
    let _ : Group S := g
    rw [isGroupSemigroup_def, Semigroup.isSubgroupSet_iff]
    exact ⟨1, Set.mem_univ _, mul_one 1, fun x _ ↦ ⟨one_mul x, mul_one x⟩,
      fun _ _ _ _ ↦ Set.mem_univ _, fun x _ ↦ ⟨x⁻¹, Set.mem_univ _, mul_inv_cancel x,
      inv_mul_cancel x⟩⟩

private theorem simple_of_isDSC {S : Type*} [Semigroup S] (hS : IsDSC S)
    {I : Set S} (hne : I.Nonempty) (hL : ∀ a b, b ∈ I → a * b ∈ I)
    (hR : ∀ a b, a ∈ I → a * b ∈ I) : I = Set.univ := by
  let ρ : DiagSubsemigroup S :=
    { r := fun x y ↦ x = y ∨ y ∈ I
      refl' := fun _ ↦ Or.inl rfl
      mul' := fun w x y z h₁ h₂ ↦ by
        rcases h₁ with rfl | hx
        · rcases h₂ with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr (hL w z hz)
        · exact Or.inr (hR x z hx) }
  ext x
  refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
  obtain ⟨y, hy⟩ := hne
  have hxy : ρ x y := Or.inr hy
  rcases (hS ρ).symm hxy with rfl | hx
  · exact hy
  · exact hx

private theorem right_mul_surj_of_isDSC {S : Type*} [Semigroup S] [Finite S] [Nonempty S]
    (hS : IsDSC S) (x : S) : Set.range (fun s : S ↦ x * s) = Set.univ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let RIdeals : Finset (Finset S) :=
    Finset.univ.filter fun R ↦ R.Nonempty ∧ ∀ r ∈ R, ∀ s : S, r * s ∈ R
  have huniv_mem : (Finset.univ : Finset S) ∈ RIdeals := by
    simp [RIdeals, Finset.univ_nonempty]
  obtain ⟨R₀, hR₀_mem, hR₀_min⟩ :=
    Finset.exists_min_image RIdeals Finset.card ⟨Finset.univ, huniv_mem⟩
  have hR₀_ne : R₀.Nonempty := (Finset.mem_filter.mp hR₀_mem).2.1
  have hR₀_right : ∀ r ∈ R₀, ∀ s : S, r * s ∈ R₀ := (Finset.mem_filter.mp hR₀_mem).2.2
  have hmin : ∀ (K : Finset S), K.Nonempty → (∀ k ∈ K, ∀ s : S, k * s ∈ K) →
      K ⊆ R₀ → K = R₀ := fun K hKne hKright hKsub ↦
    Finset.eq_of_subset_of_card_le hKsub (hR₀_min K (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hKne, hKright⟩))
  have haR_min : ∀ (a : S) (K : Finset S), K.Nonempty →
      (∀ k ∈ K, ∀ s : S, k * s ∈ K) → K ⊆ R₀.image (a * ·) → K = R₀.image (a * ·) := by
    intro a K hKne hKright hKsub
    let K' := R₀.filter (fun r ↦ a * r ∈ K)
    have hK'ne : K'.Nonempty := by
      obtain ⟨k, hk⟩ := hKne
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hKsub hk)
      exact ⟨r, Finset.mem_filter.mpr ⟨hr, hk⟩⟩
    have hK'right : ∀ r ∈ K', ∀ s : S, r * s ∈ K' := by
      intro r hr s
      obtain ⟨hr₀, har⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_filter.mpr ⟨hR₀_right r hr₀ s, ?_⟩
      rw [← mul_assoc]
      exact hKright (a * r) har s
    have hK'eq : K' = R₀ := hmin K' hK'ne hK'right (Finset.filter_subset _ _)
    apply Finset.Subset.antisymm hKsub
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    have hr' : r ∈ K' := hK'eq.symm ▸ hr
    exact (Finset.mem_filter.mp hr').2
  have hSR₀ : {z : S | ∃ a : S, ∃ r ∈ R₀, a * r = z} = Set.univ := by
    apply simple_of_isDSC hS
    · obtain ⟨r, hr⟩ := hR₀_ne
      obtain ⟨a⟩ := ‹Nonempty S›
      exact ⟨a * r, a, r, hr, rfl⟩
    · rintro c _ ⟨a, r, hr, rfl⟩
      exact ⟨c * a, r, hr, mul_assoc c a r⟩
    · rintro _ c ⟨a, r, hr, rfl⟩
      exact ⟨a, r * c, hR₀_right r hr c, (mul_assoc a r c).symm⟩
  have hprinc : ∀ z : S, z ∈ Finset.univ.image (z * ·) ∧
      ∀ c : S, Finset.univ.image ((z * c) * ·) = Finset.univ.image (z * ·) := by
    intro z
    have hz : z ∈ {w : S | ∃ a : S, ∃ r ∈ R₀, a * r = w} := hSR₀.symm ▸ Set.mem_univ z
    obtain ⟨a, r, hr, rfl⟩ := hz
    have hzmem : a * r ∈ R₀.image (a * ·) := Finset.mem_image_of_mem _ hr
    have himg_eq : Finset.univ.image ((a * r) * ·) = R₀.image (a * ·) := by
      apply haR_min a
      · obtain ⟨s⟩ := ‹Nonempty S›
        exact ⟨a * r * s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
      · intro k hk s
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hk
        rw [mul_assoc]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ (t * s))
      · intro k hk
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hk
        rw [mul_assoc]
        exact Finset.mem_image_of_mem _ (hR₀_right r hr t)
    refine ⟨himg_eq.symm ▸ hzmem, fun c ↦ ?_⟩
    rw [himg_eq]
    apply haR_min a
    · obtain ⟨s⟩ := ‹Nonempty S›
      exact ⟨a * r * c * s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
    · intro k hk s
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hk
      rw [mul_assoc (a * r * c)]
      exact Finset.mem_image_of_mem ((a * r * c) * ·) (Finset.mem_univ (t * s))
    · intro k hk
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hk
      rw [mul_assoc, mul_assoc]
      exact Finset.mem_image_of_mem _ (hR₀_right r hr (c * t))
  let ρ : DiagSubsemigroup S :=
    { r := fun u v ↦ Finset.univ.image (u * ·) = Finset.univ.image (v * ·) ∨ v ∈ R₀
      refl' := fun _ ↦ Or.inl rfl
      mul' := fun w₁ w₂ z₁ z₂ h₁ h₂ ↦ by
        rcases h₁ with heq | hw₂
        · left
          rw [(hprinc w₁).2 z₁, (hprinc w₂).2 z₂, heq]
        · exact Or.inr (hR₀_right w₂ hw₂ z₂) }
  have hR₀_univ : R₀ = Finset.univ := by
    ext u
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨y, hy⟩ := hR₀_ne
    have huy : ρ u y := Or.inr hy
    rcases (hS ρ).symm huy with heq | hu
    · have hu_in : u ∈ Finset.univ.image (y * ·) := heq.symm ▸ (hprinc u).1
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hu_in
      exact hR₀_right y hy t
    · exact hu
  have hximg : Finset.univ.image (x * ·) = R₀ := by
    apply hmin
    · obtain ⟨s⟩ := ‹Nonempty S›
      exact ⟨x * s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
    · intro k hk s
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hk
      rw [mul_assoc]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (t * s))
    · intro k _
      rw [hR₀_univ]
      exact Finset.mem_univ k
  rw [hR₀_univ] at hximg
  ext y
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  have hy : y ∈ Finset.univ.image (x * ·) := hximg.symm ▸ Finset.mem_univ y
  obtain ⟨s, -, hxs⟩ := Finset.mem_image.mp hy
  exact ⟨s, hxs⟩

private theorem isGroupSemigroup_of_surj {S : Type*} [Semigroup S] [Nonempty S]
    (hR : ∀ x : S, Set.range (fun s : S ↦ x * s) = Set.univ)
    (hL : ∀ x : S, Set.range (fun s : S ↦ s * x) = Set.univ) : IsGroupSemigroup S := by
  obtain ⟨a⟩ := ‹Nonempty S›
  have haR : a ∈ Set.range (fun s : S ↦ a * s) := hR a ▸ Set.mem_univ a
  obtain ⟨eR, heR⟩ := haR
  dsimp only at heR
  have hmul_eR : ∀ x : S, x * eR = x := fun x ↦ by
    have hx : x ∈ Set.range (fun s : S ↦ s * a) := hL a ▸ Set.mem_univ x
    obtain ⟨y, rfl⟩ := hx
    dsimp only
    rw [mul_assoc, heR]
  have haL : a ∈ Set.range (fun s : S ↦ s * a) := hL a ▸ Set.mem_univ a
  obtain ⟨eL, heL⟩ := haL
  dsimp only at heL
  have heL_mul : ∀ x : S, eL * x = x := fun x ↦ by
    have hx : x ∈ Set.range (fun s : S ↦ a * s) := hR a ▸ Set.mem_univ x
    obtain ⟨y, rfl⟩ := hx
    dsimp only
    rw [← mul_assoc, heL]
  have heq : eL = eR := (hmul_eR eL).symm.trans (heL_mul eR)
  rw [isGroupSemigroup_def, Semigroup.isSubgroupSet_iff]
  refine ⟨eR, Set.mem_univ _, hmul_eR eR, fun g _ ↦ ⟨heq ▸ heL_mul g, hmul_eR g⟩,
    fun _ _ _ _ ↦ Set.mem_univ _, fun g _ ↦ ?_⟩
  have hgR : eR ∈ Set.range (fun s : S ↦ g * s) := hR g ▸ Set.mem_univ eR
  obtain ⟨y, hy⟩ := hgR
  dsimp only at hy
  have hgL : eR ∈ Set.range (fun s : S ↦ s * g) := hL g ▸ Set.mem_univ eR
  obtain ⟨z, hz⟩ := hgL
  dsimp only at hz
  have hzy : z = y := by
    calc z = z * eR := (hmul_eR z).symm
      _ = z * (g * y) := by rw [hy]
      _ = (z * g) * y := (mul_assoc z g y).symm
      _ = eR * y := by rw [hz]
      _ = y := heq ▸ heL_mul y
  exact ⟨y, Set.mem_univ _, hy, hzy ▸ hz⟩

/-- A finite nonempty semigroup is DSC if and only if it is a group. -/
theorem isDSC_iff_isGroupSemigroup {S : Type*} [Semigroup S] [Finite S] [Nonempty S] :
    IsDSC S ↔ IsGroupSemigroup S := by
  constructor
  · intro hS
    have hR := right_mul_surj_of_isDSC hS
    have hL : ∀ x : S, Set.range (fun s : S ↦ s * x) = Set.univ := fun x ↦ by
      have : Finite Sᵐᵒᵖ := Finite.of_equiv S MulOpposite.opEquiv
      have : Nonempty Sᵐᵒᵖ := Nonempty.map MulOpposite.op ‹Nonempty S›
      have hS' : IsDSC Sᵐᵒᵖ := isDSC_mulOpposite_iff.mpr hS
      have hop := right_mul_surj_of_isDSC hS' (MulOpposite.op x)
      ext y
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      have hy : MulOpposite.op y ∈ Set.range (fun s : Sᵐᵒᵖ ↦ MulOpposite.op x * s) :=
        hop.symm ▸ Set.mem_univ _
      obtain ⟨s, hs⟩ := hy
      refine ⟨s.unop, ?_⟩
      have h' := congrArg MulOpposite.unop hs
      simpa using h'
    exact isGroupSemigroup_of_surj hR hL
  · intro hG
    obtain ⟨g, hg⟩ := (isGroupSemigroup_iff_exists_group S).mp hG
    cases hg
    exact isDSC_of_finite_group S

/-- Rephrasing of the finite DSC characterization in terms of the DSC coefficient: for a finite
nonempty semigroup `S`, `χ(S) = 1` if and only if `S` is a group. -/
theorem dscCoeff_eq_one_iff_isGroupSemigroup {S : Type*} [Semigroup S] [Finite S] [Nonempty S] :
    dscCoeff S = 1 ↔ IsGroupSemigroup S :=
  (dscCoeff_eq_one_iff_isDSC S).trans isDSC_iff_isGroupSemigroup

end Papers.arxiv_2602_17286
