module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manuel Clementino, Andrea Montoli,
   "Algebraic exponentiation and action representability for V-groups", arXiv:2602.09241,
   https://arxiv.org/abs/2602.09241v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09241.RightKanSLACC

/-!
# Counterexamples for Section 5 Right Kan Extension Carrier Candidates

This module formalizes concrete counterexamples on canonical carriers over the cartesian quantale
$V = \mathbf{2}$ (`OfFrame Bool`), with $X = 1$ (`VGroupCat.unitObj (OfFrame Bool)`),
$Y = Z = (\mathbb{Z}, +, \le)$ (`vGroupCatBoolInt`), trivial morphism $h_0 : X \longrightarrow Y$,
and trivial enriched functor $\psi_0 : X \longrightarrow \mathsf{VGrp}$ sending $*$ to $Z$,
satisfying every standing and local hypothesis of Section 5 of `arXiv:2602.09241v1`:

1. **Unguarded bare-map carrier $W$ (`VGp_SLacc_submitted.tex`, Section 5, L339--344)**:
   `UnguardedRightKanCarrier h Ψ` consists of all bare maps $u : Y \to Z$ satisfying
   $\psi_x(u(y)) = u(h(x) \cdot y)$. While `UnguardedRightKanObj h Ψ` is a genuine $V$-group and
   each right-shift $\widetilde{\psi}_{y_0}(u)(y) = u(y \cdot y_0)$ belongs to `VAut V W`, the
   assignment $y_0 \mapsto \widetilde{\psi}_{y_0}$ fails to be a $V$-functor
   $Y \to \mathsf{VAut}(W)$ (so $\widetilde{\psi}$ does not define an object of $\mathsf{VGrp}^Y$):
   the order-reversing map $u(y) = y^{-1}$ belongs to $W$, $0 \le 1$ in $(\mathbb{Z}, \le)$, yet
   $(\widetilde{\psi}_0(u))(0) = 0 \not\le -1 = (\widetilde{\psi}_1(u))(0)$
   (`not_vFunctor_unguardedShift`, `not_exists_vGroupHom_unguardedShift`).
2. **One-sided $V$-functor candidate $W_0$ (`OneSidedRightKanSet h Ψ`)**:
   Restricting $W$ only to one-sided $V$-functors $(y_1 \longrightarrow_V y_2) \le
   (u(y_1) \longrightarrow_V u(y_2))$ is not closed under pointwise group inversion: the identity
   map $u(y) = y$ lies in $W_0$, while $u^{-1}(y) = y^{-1}$ does not
   (`oneSided_not_closed_under_inv`).
3. **Repaired two-sided carrier (`RightKanObj counterexampleHomH counterexamplePsi`)**:
   Requiring both $u$ and $u^{-1}$ to be $V$-functors (`RightKanCarrier`) yields constant maps on
   the same witness, with `RightKanObj counterexampleHomH counterexamplePsi ≅ vGroupCatBoolInt`
   (`rightKanObjCounterexampleIso`).

## Main declarations

- `Papers.arxiv_2602_09241.UnguardedRightKanCarrier`,
  `Papers.arxiv_2602_09241.UnguardedRightKanObj`,
  `Papers.arxiv_2602_09241.not_vFunctor_unguardedShift`,
  `Papers.arxiv_2602_09241.not_exists_vGroupHom_unguardedShift`: formalization and refutation of
  $V$-functoriality of $y_0 \mapsto \widetilde{\psi}_{y_0}$ on the unguarded carrier $W$.
- `Papers.arxiv_2602_09241.OneSidedRightKanSet`,
  `Papers.arxiv_2602_09241.oneSided_not_closed_under_inv`: refutation of inversion closure on
  one-sided $V$-functors.
- `Papers.arxiv_2602_09241.rightKanObj_counterexample_const`,
  `Papers.arxiv_2602_09241.rightKanObjCounterexampleIso`: verification of repaired `RightKanObj`
  on the same witness.

## Source correspondence

- `VGp_SLacc_submitted.tex`, Section 5, L338--344; see `Papers/arxiv_2602_09241/README.md`.
-/

public section

namespace Papers.arxiv_2602_09241

open CategoryTheory MultiplicativeLattice
open scoped Papers.arxiv_2602_09241.QuantaleMonoidal
open scoped Papers.arxiv_2602_09241.VCatCartesianMonoidal

section Section5Counterexamples

/-- Trivial homomorphism `h₀ : 1 ⟶ (ℤ, +, ≤)` in `VGroupCat (OfFrame Bool)`. -/
@[expose]
noncomputable def counterexampleHomH :
    VGroupCat.unitObj.{0, 0} (V := OfFrame Bool) ⟶ vGroupCatBoolInt :=
  0

/-- Trivial `(EnrichedCat (OfFrame Bool))`-functor `ψ₀ : 1 ⟶ VGrp` sending `*` to `(ℤ, +, ≤)`. -/
@[expose]
noncomputable def counterexamplePsi :
    VGrpPow (OfFrame Bool) (VGroupCat.unitObj.{0, 0} (V := OfFrame Bool)) :=
  VGrpPow.ofVAutHom (0 : VGroupCat.unitObj.{0, 0} (V := OfFrame Bool) ⟶ VAutObj vGroupCatBoolInt)

/-- The unguarded bare-map carrier `{u : Y → Z | ∀ x y, ψ_x (u y) = u (h x * y)}` omitting
`V`-functoriality on `u`. -/
structure UnguardedRightKanCarrier {V : Type*} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [IsCartesianQuantale V] {X Y : VGroupCat V} (h : X ⟶ Y)
    (Ψ : VGrpPow V X) where
  /-- Underlying bare map `Y → Ψ(*)`. -/
  toFun : Y → VGrpPow.carrierObj Ψ
  /-- `X`-equivariance `ψ_x (u y) = u (h x * y)` for all `x : X` and `y : Y`. -/
  equivariant' : ∀ (x : X) (y : Y), VGrpPow.actHom Ψ x (toFun y) = toFun (h x * y)

namespace UnguardedRightKanCarrier

variable {V : Type*} [CommMonoid V] [CompleteLattice V] [IsQuantale V] [IsCartesianQuantale V]
variable {X Y : VGroupCat V} {h : X ⟶ Y} {Ψ : VGrpPow V X}

@[ext]
lemma ext {u v : UnguardedRightKanCarrier h Ψ} (huv : ∀ y : Y, u.toFun y = v.toFun y) :
    u = v := by
  cases u
  cases v
  simp only [mk.injEq]
  exact funext huv

instance instGroup : Group (UnguardedRightKanCarrier h Ψ) where
  mul u v := ⟨fun y ↦ u.toFun y * v.toFun y, fun x y ↦ by
    rw [map_mul, u.equivariant', v.equivariant']⟩
  one := ⟨fun _ ↦ 1, fun x _ ↦ map_one (VGrpPow.actHom Ψ x)⟩
  inv u := ⟨fun y ↦ (u.toFun y)⁻¹, fun x y ↦ by
    rw [map_inv, u.equivariant']⟩
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  inv_mul_cancel _ := ext fun _ ↦ inv_mul_cancel _

/-- Pointwise infimum `V`-category structure `ω(u, v) = ⨅ y : Y, (u y ⟶[V] v y)` on
`UnguardedRightKanCarrier h Ψ`. -/
@[expose, instance_reducible]
def instEnrichedCategory : EnrichedCategory V (UnguardedRightKanCarrier h Ψ) :=
  enrichedCategoryOfQuantaleRel
    (fun u v : UnguardedRightKanCarrier h Ψ ↦ ⨅ y : Y, (u.toFun y ⟶[V] v.toFun y))
    (fun u ↦ le_iInf fun y ↦ eHom_refl (u.toFun y))
    (fun u v w ↦ le_iInf fun y ↦
      (mul_le_mul' (iInf_le _ y) (iInf_le _ y)).trans
        (eHom_trans (u.toFun y) (v.toFun y) (w.toFun y)))

attribute [local instance] instEnrichedCategory

lemma isVGroup : IsVGroup V (UnguardedRightKanCarrier h Ψ) :=
  ⟨fun u₁ u₂ v₁ v₂ ↦ le_iInf fun y ↦
    (mul_le_mul' (iInf_le _ y) (iInf_le _ y)).trans
      (IsVGroup.mul_functor (u₁.toFun y) (u₂.toFun y) (v₁.toFun y) (v₂.toFun y))⟩

/-- Right-shift `(shift y₀ u)(y) = u(y * y₀)` on `UnguardedRightKanCarrier h Ψ`. -/
@[expose]
def shift (y₀ : Y) (u : UnguardedRightKanCarrier h Ψ) : UnguardedRightKanCarrier h Ψ where
  toFun y := u.toFun (y * y₀)
  equivariant' x y := by rw [u.equivariant', mul_assoc]

/-- Right-shift `shift y₀` belongs to `VAut V (UnguardedRightKanCarrier h Ψ)`. -/
@[expose]
def shiftVAut (y₀ : Y) : VAut V (UnguardedRightKanCarrier h Ψ) where
  toMulAut :=
    { toFun := shift y₀
      invFun := shift y₀⁻¹
      left_inv u := ext fun y ↦ by simp [shift, mul_assoc]
      right_inv u := ext fun y ↦ by simp [shift, mul_assoc]
      map_mul' _ _ := ext fun _ ↦ rfl }
  map_eHom_eq' u v :=
    Equiv.iInf_comp (g := fun y : Y ↦ (u.toFun y ⟶[V] v.toFun y)) (Equiv.mulRight y₀)

end UnguardedRightKanCarrier

/-- Bundled `V`-group `UnguardedRightKanObj h Ψ` on `UnguardedRightKanCarrier h Ψ`. -/
@[expose]
def UnguardedRightKanObj {V : Type*} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    [IsCartesianQuantale V] {X Y : VGroupCat V} (h : X ⟶ Y) (Ψ : VGrpPow V X) : VGroupCat V :=
  @VGroupCat.mk V _ _ _ (UnguardedRightKanCarrier h Ψ) inferInstance
    UnguardedRightKanCarrier.instEnrichedCategory UnguardedRightKanCarrier.isVGroup

/-- The bare inversion map `u(y) = y⁻¹` belongs to the unguarded carrier `W` for `h₀` and `ψ₀`. -/
@[expose]
noncomputable def unguardedInvMap :
    UnguardedRightKanObj counterexampleHomH counterexamplePsi where
  toFun y := y⁻¹
  equivariant' _ y := by
    have h1 : counterexampleHomH PUnit.unit = 1 := rfl
    change VAutObj.equiv vGroupCatBoolInt 1 y⁻¹ = (counterexampleHomH PUnit.unit * y)⁻¹
    rw [h1, one_mul]
    rfl

/-- On `UnguardedRightKanObj counterexampleHomH counterexamplePsi`, the right-shift assignment
`y₀ ↦ shiftVAut y₀` fails the `V`-functoriality inequality
`(y₁ ⟶[V] y₂) ≤ (shiftVAut y₁ ⟶[V] shiftVAut y₂)` at `y₁ = 1` (`0 ∈ ℤ`) and
`y₂ = ofAdd 1` (`1 ∈ ℤ`). -/
theorem not_vFunctor_unguardedShift :
    ¬ ∀ y₁ y₂ : vGroupCatBoolInt,
      (y₁ ⟶[OfFrame Bool] y₂) ≤
        ((VAutObj.equiv (UnguardedRightKanObj counterexampleHomH counterexamplePsi)).symm
            (UnguardedRightKanCarrier.shiftVAut y₁) ⟶[OfFrame Bool]
          (VAutObj.equiv (UnguardedRightKanObj counterexampleHomH counterexamplePsi)).symm
            (UnguardedRightKanCarrier.shiftVAut y₂)) := by
  have : Nontrivial (OfFrame Bool) := OfFrame.equiv.nontrivial
  intro hfun
  let y₁ : vGroupCatBoolInt := (1 : Multiplicative ℤ)
  let y₂ : vGroupCatBoolInt := Multiplicative.ofAdd (1 : ℤ)
  have hy12 : (y₁ ⟶[OfFrame Bool] y₂) = ⊤ :=
    (vGroupCatBoolInt_eHom_eq_top_iff y₁ y₂).mpr (by decide)
  have hle := hfun y₁ y₂
  rw [hy12, vAutObj_eHom] at hle
  have hle_u := hle.trans (iInf_le _ unguardedInvMap)
  have hle_1 := hle_u.trans (iInf_le
    (fun y : vGroupCatBoolInt ↦
      ((UnguardedRightKanCarrier.shift y₁ unguardedInvMap).toFun y ⟶[OfFrame Bool]
        (UnguardedRightKanCarrier.shift y₂ unguardedInvMap).toFun y))
    (1 : Multiplicative ℤ))
  have hrhs : ((UnguardedRightKanCarrier.shift y₁ unguardedInvMap).toFun (1 : Multiplicative ℤ)
      ⟶[OfFrame Bool]
      (UnguardedRightKanCarrier.shift y₂ unguardedInvMap).toFun (1 : Multiplicative ℤ)) = ⊥ := by
    refine (vGroupCatBoolInt_eHom_eq_bot_iff _ _).mpr ?_
    decide
  rw [hrhs] at hle_1
  exact top_ne_bot (le_bot_iff.mp hle_1)

/-- Consequently, there is no `V`-group morphism `vGroupCatBoolInt ⟶ VAutObj UnguardedRightKanObj`
implementing the right-shift action `u(y) ↦ u(y * y₀)` on unguarded `W` (so `W` with right shift
cannot define an object of `VGrpPow (OfFrame Bool) vGroupCatBoolInt`). -/
theorem not_exists_vGroupHom_unguardedShift :
    ¬ ∃ g : vGroupCatBoolInt ⟶
        VAutObj (UnguardedRightKanObj counterexampleHomH counterexamplePsi),
      ∀ (y₀ : vGroupCatBoolInt)
        (u : UnguardedRightKanObj counterexampleHomH counterexamplePsi)
        (y : vGroupCatBoolInt),
        (VAutObj.equiv (UnguardedRightKanObj counterexampleHomH counterexamplePsi) (g y₀) u).toFun
          y = u.toFun (y * y₀) := by
  rintro ⟨g, hg⟩
  refine not_vFunctor_unguardedShift fun y₁ y₂ ↦ ?_
  have hg_eq (y₀ : vGroupCatBoolInt) :
      g y₀ = (VAutObj.equiv (UnguardedRightKanObj counterexampleHomH counterexamplePsi)).symm
        (UnguardedRightKanCarrier.shiftVAut y₀) := by
    refine VAutObj.ext fun u ↦ UnguardedRightKanCarrier.ext fun y ↦ ?_
    exact hg y₀ u y
  rw [← hg_eq y₁, ← hg_eq y₂]
  exact VGroupCat.map_le g y₁ y₂

/-- Candidate subset `W₀` restricting `W` only to one-sided `V`-functors `Y → Ψ(*)`. -/
def OneSidedRightKanSet {V : Type*} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    [IsCartesianQuantale V] {X Y : VGroupCat V} (h : X ⟶ Y) (Ψ : VGrpPow V X) :
    Set (Y → VGrpPow.carrierObj Ψ) :=
  { u | (∀ (x : X) (y : Y), VGrpPow.actHom Ψ x (u y) = u (h x * y)) ∧
      ∀ y₁ y₂ : Y, (y₁ ⟶[V] y₂) ≤ (u y₁ ⟶[V] u y₂) }

/-- Restricting `W` only to one-sided `V`-functors `OneSidedRightKanSet` fails closure under
pointwise group inversion: `id` belongs to `OneSidedRightKanSet`, while `y ↦ y⁻¹` does not. -/
theorem oneSided_not_closed_under_inv :
    let u : vGroupCatBoolInt → VGrpPow.carrierObj counterexamplePsi := fun y ↦ y
    u ∈ OneSidedRightKanSet counterexampleHomH counterexamplePsi ∧
      (fun y ↦ (u y)⁻¹) ∉ OneSidedRightKanSet counterexampleHomH counterexamplePsi := by
  have : Nontrivial (OfFrame Bool) := OfFrame.equiv.nontrivial
  refine ⟨⟨fun _ y ↦ ?_, fun _ _ ↦ le_rfl⟩, fun hinv ↦ ?_⟩
  · have h1 : counterexampleHomH PUnit.unit = 1 := rfl
    change VAutObj.equiv vGroupCatBoolInt 1 y = counterexampleHomH PUnit.unit * y
    rw [h1, one_mul]
    rfl
  · let y₁ : vGroupCatBoolInt := (1 : Multiplicative ℤ)
    let y₂ : vGroupCatBoolInt := Multiplicative.ofAdd (1 : ℤ)
    have hle : (y₁ ⟶[OfFrame Bool] y₂) ≤ (y₁⁻¹ ⟶[OfFrame Bool] y₂⁻¹) := hinv.2 y₁ y₂
    have hy12 : (y₁ ⟶[OfFrame Bool] y₂) = ⊤ :=
      (vGroupCatBoolInt_eHom_eq_top_iff y₁ y₂).mpr (by decide)
    have hinv12 : (y₁⁻¹ ⟶[OfFrame Bool] y₂⁻¹) = ⊥ :=
      (vGroupCatBoolInt_eHom_eq_bot_iff y₁⁻¹ y₂⁻¹).mpr (by decide)
    rw [hy12, hinv12] at hle
    exact top_ne_bot (le_bot_iff.mp hle)

/-- On the same witness `(V = OfFrame Bool, X = 1, Y = Z = (ℤ, +, ≤))`, every element of the
repaired `RightKanObj counterexampleHomH counterexamplePsi` is a constant map `Y → Z`. -/
theorem rightKanObj_counterexample_const
    (u : RightKanObj counterexampleHomH counterexamplePsi) (y : vGroupCatBoolInt) :
    u.toFun y = u.toFun 1 := by
  let yn : ℤ := Multiplicative.toAdd (α := ℤ) y
  have h_le_or_ge : (0 : ℤ) ≤ yn ∨ yn ≤ 0 := le_total 0 yn
  rcases h_le_or_ge with hnonneg | hnonpos
  · have hy : ((1 : vGroupCatBoolInt) ⟶[OfFrame Bool] y) = ⊤ :=
      (vGroupCatBoolInt_eHom_eq_top_iff 1 y).mpr hnonneg
    have h1 := u.map_le 1 y
    have h2 := u.inv_map_le 1 y
    rw [hy, top_le_iff] at h1 h2
    have ha : (Multiplicative.toAdd (α := ℤ) (u.toFun 1) : ℤ) ≤
        Multiplicative.toAdd (α := ℤ) (u.toFun y) :=
      (vGroupCatBoolInt_eHom_eq_top_iff _ _).mp h1
    have hb : (Multiplicative.toAdd (α := ℤ) (u.toFun y) : ℤ) ≤
        Multiplicative.toAdd (α := ℤ) (u.toFun 1) :=
      (vGroupCatBoolInt_eHom_eq_top_iff _ _).mp h2
    exact (Multiplicative.toAdd (α := ℤ)).injective (le_antisymm hb ha)
  · have hy : (y ⟶[OfFrame Bool] (1 : vGroupCatBoolInt)) = ⊤ :=
      (vGroupCatBoolInt_eHom_eq_top_iff y 1).mpr hnonpos
    have h1 := u.map_le y 1
    have h2 := u.inv_map_le y 1
    rw [hy, top_le_iff] at h1 h2
    have ha : (Multiplicative.toAdd (α := ℤ) (u.toFun y) : ℤ) ≤
        Multiplicative.toAdd (α := ℤ) (u.toFun 1) :=
      (vGroupCatBoolInt_eHom_eq_top_iff _ _).mp h1
    have hb : (Multiplicative.toAdd (α := ℤ) (u.toFun 1) : ℤ) ≤
        Multiplicative.toAdd (α := ℤ) (u.toFun y) :=
      (vGroupCatBoolInt_eHom_eq_top_iff _ _).mp h2
    exact (Multiplicative.toAdd (α := ℤ)).injective (le_antisymm ha hb)

/-- On the counterexample witness, `RightKanObj counterexampleHomH counterexamplePsi` is isomorphic
in `VGroupCat (OfFrame Bool)` to `vGroupCatBoolInt` via evaluation at `1` and constant maps. -/
noncomputable def rightKanObjCounterexampleIso :
    RightKanObj counterexampleHomH counterexamplePsi ≅ vGroupCatBoolInt where
  hom := rightKanCounitCarrier counterexampleHomH counterexamplePsi
  inv :=
    { toMonoidHom :=
        { toFun z :=
            { toFun _ := z
              equivariant' _ _ := rfl
              map_le' _ _ := le_top.trans (by rw [← one_eq_top]; exact eHom_refl z)
              inv_map_le' _ _ := le_top.trans (by rw [← one_eq_top]; exact eHom_refl z) }
          map_one' := RightKanCarrier.ext fun _ ↦ rfl
          map_mul' _ _ := RightKanCarrier.ext fun _ ↦ rfl }
      map_le' z₁ z₂ := le_iInf fun _ ↦ le_rfl }
  hom_inv_id := VGroupCat.hom_ext fun u ↦
    RightKanCarrier.ext fun y ↦ (rightKanObj_counterexample_const u y).symm
  inv_hom_id := VGroupCat.hom_ext fun _ ↦ rfl

end Section5Counterexamples

end Papers.arxiv_2602_09241
