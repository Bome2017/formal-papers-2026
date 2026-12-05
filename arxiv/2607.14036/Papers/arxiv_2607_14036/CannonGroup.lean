module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucía Asencio-Martín and Paloma López-Larios,
"Groups with finitely many shortlex cones", arXiv:2607.14036 (v1),
https://arxiv.org/abs/2607.14036. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2607_14036.ShortlexCones

import Mathlib.Tactic.FinCases

/-!
# Cannon's Group, Semidirect-Product Coordinates, and Exponent Manipulation

This module formalizes the presentation, Cayley-graph layer coordinates, and exponent-manipulation
lemma of Section 4 (`sec_fftp_vs_slfftp.tex`, lines 2–23) of
Lucía Asencio-Martín and Paloma López-Larios, *Groups with finitely many shortlex cones*
(`arXiv:2607.14036v1`):

- **Group presentation and fundamental commutation law**: Cannon's group
  $G = \langle a, t \mid t^2 = 1,\, a t a t = t a t a \rangle$ via `PresentedGroup cannonRels`,
  together with $t^2 = 1$, $t^{-1} = t$, and $a^x (t a^y t) = (t a^y t) a^x$.
- **Semidirect-product isomorphism and layer coordinates**: explicit multiplicative isomorphism
  `CannonGroup.cannonSemiEquiv` onto
  $(\mathbb{Z} \times \mathbb{Z}) \rtimes (\mathbb{Z} / 2\mathbb{Z})$, layer coordinates
  `CannonGroup.cannonCoords` $(x, y, \varepsilon) \in \mathbb{Z}^2 \times
  \{\mathrm{false}, \mathrm{true}\}$, coordinate bijection `CannonGroup.cannonCoordsEquiv`, and the
  left-invariant $\ell^1$ coordinate identity `CannonGroup.natAbs_cannonCoords_inv_mul`.
- **Exponent manipulation lemma (Lemma 4.1)**: `CannonGroup.cannon_exponent_game_four`
  and `CannonGroup.cannon_exponent_game_three`.
- **Symmetric generating alphabet $\{a, a^{-1}, t\}$**: formal letters `genA`, `genAInv`, `genT`,
  exhaustive classification `cannonSymmGen_cases`, and integer-power words `genAPow z`.

## Main declarations

- `Papers.arxiv_2607_14036.CannonGen`, `Papers.arxiv_2607_14036.cannonRels`,
  `Papers.arxiv_2607_14036.CannonGroup`, `CannonGroup.cannonA`, `CannonGroup.cannonT`,
  `CannonGroup.cannonGenSet`, `CannonGroup.cannonGenSet_finite`,
  `CannonGroup.closure_cannonGenSet`, `CannonGroup.cannonA_pow_conj_cannonT`.
- `CannonGroup.cannonSwapMulAut`, `CannonGroup.cannonSwapAut`, `CannonGroup.cannonSemiEquiv`,
  `CannonGroup.cannonX`, `CannonGroup.cannonY`, `CannonGroup.cannonTopLayer`,
  `CannonGroup.cannonCoords`, `CannonGroup.cannonCoords_injective`,
  `CannonGroup.cannonCoordsEquiv`, `CannonGroup.natAbs_cannonCoords_inv_mul`.
- `CannonGroup.cannon_exponent_game_four`, `CannonGroup.cannon_exponent_game_three`.
- `CannonGroup.cannonSymmGenSet_eq`, `CannonGroup.genA`, `CannonGroup.genAInv`,
  `CannonGroup.genT`, `CannonGroup.cannonSymmGen_cases`, `CannonGroup.genAPow`,
  `CannonGroup.wordEval_genAPow`.

## Source correspondence

Corresponds to Section 4 (`sec_fftp_vs_slfftp.tex`, lines 2–23):
- Presentation $G = \langle a, t \mid t^2 = 1,\, a t a t = t a t a \rangle$ and layer
  coordinates (`sec_fftp_vs_slfftp.tex:2-7`): `CannonGen`, `cannonRels`, `CannonGroup`,
  `CannonGroup.cannonGenSet`, `CannonGroup.cannonSemiEquiv`, `CannonGroup.cannonCoords`,
  `CannonGroup.cannonCoordsEquiv`.
- Lemma 4.1 (`sec_fftp_vs_slfftp.tex:13-23`):
  `CannonGroup.cannon_exponent_game_four`, `CannonGroup.cannon_exponent_game_three`.
-/

@[expose] public section

namespace Papers.arxiv_2607_14036

open scoped Computability Pointwise

/-! ### 1. Presentation of Cannon's Group -/

/-- Two-element formal generator alphabet `{a, t}` for Cannon's group
$G = \langle a, t \mid t^2 = 1,\, a t a t = t a t a \rangle$. -/
inductive CannonGen : Type
  /-- Generator $a$ determining horizontal displacement on the bottom layer and vertical
  displacement on the top layer. -/
  | a
  /-- Involution generator $t$ exchanging the bottom and top layers. -/
  | t
  deriving DecidableEq

/-- Defining relators $\{t^2,\, a t a t (t a t a)^{-1}\}$ of Cannon's group in
`FreeGroup CannonGen`. -/
def cannonRels : Set (FreeGroup CannonGen) :=
  {FreeGroup.of .t ^ 2,
    FreeGroup.of .a * FreeGroup.of .t * FreeGroup.of .a * FreeGroup.of .t *
      (FreeGroup.of .t * FreeGroup.of .a * FreeGroup.of .t * FreeGroup.of .a)⁻¹}

lemma cannonRels_def :
    cannonRels =
      {FreeGroup.of .t ^ 2,
        FreeGroup.of .a * FreeGroup.of .t * FreeGroup.of .a * FreeGroup.of .t *
          (FreeGroup.of .t * FreeGroup.of .a * FreeGroup.of .t * FreeGroup.of .a)⁻¹} := rfl

@[simp, grind =] lemma mem_cannonRels_iff {r : FreeGroup CannonGen} :
    r ∈ cannonRels ↔
      r = FreeGroup.of .t ^ 2 ∨
        r = FreeGroup.of .a * FreeGroup.of .t * FreeGroup.of .a * FreeGroup.of .t *
          (FreeGroup.of .t * FreeGroup.of .a * FreeGroup.of .t * FreeGroup.of .a)⁻¹ := by
  simp [cannonRels_def]

/-- Cannon's group $G = \langle a, t \mid t^2 = 1,\, a t a t = t a t a \rangle$, defined as
`PresentedGroup cannonRels`. -/
def CannonGroup : Type := PresentedGroup cannonRels

namespace CannonGroup

/-- Group structure on `CannonGroup` inherited from `PresentedGroup cannonRels`. -/
instance instGroup : Group CannonGroup := inferInstanceAs (Group (PresentedGroup cannonRels))

/-- Default identity element of `CannonGroup`. -/
instance instInhabited : Inhabited CannonGroup := ⟨1⟩

/-- The generator $a \in G$ of Cannon's group. -/
def cannonA : CannonGroup := PresentedGroup.of .a

lemma cannonA_def : cannonA = PresentedGroup.of .a := rfl

/-- The involution generator $t \in G$ of Cannon's group. -/
def cannonT : CannonGroup := PresentedGroup.of .t

lemma cannonT_def : cannonT = PresentedGroup.of .t := rfl

/-- Standard two-element generating set $\Sigma = \{a, t\}$ of Cannon's group. -/
def cannonGenSet : Set CannonGroup := {cannonA, cannonT}

lemma cannonGenSet_def : cannonGenSet = {cannonA, cannonT} := rfl

@[simp, grind =] lemma mem_cannonGenSet_iff {g : CannonGroup} :
    g ∈ cannonGenSet ↔ g = cannonA ∨ g = cannonT := by simp [cannonGenSet_def]

lemma cannonGenSet_eq_range :
    cannonGenSet = Set.range (PresentedGroup.of (rels := cannonRels)) := by
  ext g; simp only [mem_cannonGenSet_iff]
  exact ⟨by rintro (rfl | rfl); exacts [⟨.a, rfl⟩, ⟨.t, rfl⟩],
    by rintro ⟨_ | _, rfl⟩; exacts [Or.inl rfl, Or.inr rfl]⟩

/-- Finiteness of the generating set `cannonGenSet`. -/
theorem cannonGenSet_finite : cannonGenSet.Finite := by
  rw [cannonGenSet_def]; exact (Set.finite_singleton _).insert _

/-- The generating set `cannonGenSet = {cannonA, cannonT}` generates `CannonGroup`. -/
theorem closure_cannonGenSet : Subgroup.closure cannonGenSet = ⊤ := by
  rw [cannonGenSet_eq_range]; exact PresentedGroup.closure_range_of cannonRels

/-- Defining involution relation $t^2 = 1$ in `CannonGroup`. -/
theorem cannonT_sq : cannonT ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := cannonRels) (Or.inl rfl); rwa [map_pow] at h

/-- Self-multiplication identity $t \cdot t = 1$ in `CannonGroup`. -/
@[simp, grind =] theorem cannonT_mul_self : cannonT * cannonT = 1 := by simpa [sq] using cannonT_sq

@[simp] lemma mul_cannonT_mul_cannonT (g : CannonGroup) : g * cannonT * cannonT = g := by
  rw [mul_assoc, cannonT_mul_self, mul_one]

@[simp] lemma cannonT_mul_cannonT_left (g : CannonGroup) : cannonT * (cannonT * g) = g := by
  rw [← mul_assoc, cannonT_mul_self, one_mul]

/-- In `CannonGroup`, $t^{-1} = t$. -/
@[simp, grind =] theorem cannonT_inv : cannonT⁻¹ = cannonT :=
  inv_eq_of_mul_eq_one_right cannonT_mul_self

/-- Defining relation $a t a t = t a t a$ in `CannonGroup`. -/
theorem cannonA_cannonT_comm_conj :
    cannonA * cannonT * cannonA * cannonT = cannonT * cannonA * cannonT * cannonA := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := cannonRels) (Or.inr rfl)
  simp only [map_mul] at h; exact h

lemma commute_cannonA_conj_cannonT : Commute cannonA (cannonT * cannonA * cannonT) := by
  rw [Commute, SemiconjBy]
  calc cannonA * (cannonT * cannonA * cannonT)
      = cannonA * cannonT * cannonA * cannonT := by simp [mul_assoc]
    _ = cannonT * cannonA * cannonT * cannonA := cannonA_cannonT_comm_conj
    _ = (cannonT * cannonA * cannonT) * cannonA := by simp [mul_assoc]

lemma conj_cannonT_zpow (y : ℤ) :
    (cannonT * cannonA * cannonT) ^ y = cannonT * cannonA ^ y * cannonT := by
  simpa [MulAut.conj_apply] using (map_zpow (MulAut.conj cannonT) cannonA y).symm

/-- Conjugation-commutation identity $a^x (t a^y t) = (t a^y t) a^x$ in `CannonGroup` for all
$x, y \in \mathbb{Z}$. -/
theorem cannonA_pow_conj_cannonT (x y : ℤ) :
    cannonA ^ x * (cannonT * cannonA ^ y * cannonT) =
      (cannonT * cannonA ^ y * cannonT) * cannonA ^ x := by
  rw [← conj_cannonT_zpow]; exact (commute_cannonA_conj_cannonT.zpow_left x).zpow_right y

/-! ### 2. Semidirect-Product Isomorphism and Layer Coordinates -/

/-- Coordinate-swapping multiplicative automorphism $(x, y) \mapsto (y, x)$ of
`Multiplicative (ℤ × ℤ)`. -/
def cannonSwapMulAut : MulAut (Multiplicative (ℤ × ℤ)) where
  toFun p := Multiplicative.ofAdd (Multiplicative.toAdd p).swap
  invFun p := Multiplicative.ofAdd (Multiplicative.toAdd p).swap
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p q := by ext <;> simp

@[simp, grind =] lemma toAdd_cannonSwapMulAut (p : Multiplicative (ℤ × ℤ)) :
    Multiplicative.toAdd (cannonSwapMulAut p) = (Multiplicative.toAdd p).swap := rfl

/-- Action of `Multiplicative (ZMod 2)` on `Multiplicative (ℤ × ℤ)` swapping the two integer
coordinates under the nontrivial element $1 \in \mathbb{Z} / 2\mathbb{Z}$. -/
def cannonSwapAut : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ℤ × ℤ)) where
  toFun q := if Multiplicative.toAdd q = 0 then 1 else cannonSwapMulAut
  map_one' := rfl
  map_mul' q₁ q₂ := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective q₁
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective q₂
    apply MulEquiv.ext; intro p
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    fin_cases a <;> fin_cases b <;> rfl

lemma cannonSwapAut_ofAdd_zero :
    cannonSwapAut (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := rfl

@[simp] lemma cannonSwapAut_ofAdd_one :
    cannonSwapAut (Multiplicative.ofAdd (1 : ZMod 2)) = cannonSwapMulAut := rfl

/-- Generator map sending `CannonGen.a` to $((1, 0), 0)$ and `CannonGen.t` to $((0, 0), 1)$ in
$(\mathbb{Z} \times \mathbb{Z}) \rtimes (\mathbb{Z} / 2\mathbb{Z})$. -/
def cannonGenToSemi :
    CannonGen → Multiplicative (ℤ × ℤ) ⋊[cannonSwapAut] Multiplicative (ZMod 2)
  | .a => SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))
  | .t => SemidirectProduct.inr (Multiplicative.ofAdd 1)

lemma cannonGenToSemi_rels (r : FreeGroup CannonGen) (hr : r ∈ cannonRels) :
    FreeGroup.lift cannonGenToSemi r = 1 := by
  rcases mem_cannonRels_iff.mp hr with rfl | rfl
  · rw [map_pow, FreeGroup.lift_apply_of, sq]
    refine SemidirectProduct.ext (by simp [cannonGenToSemi]) ?_
    simp only [cannonGenToSemi, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
      SemidirectProduct.one_right, ← ofAdd_add]; rfl
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, cannonGenToSemi]
    exact mul_inv_eq_one.mpr (SemidirectProduct.ext (by ext <;> simp) rfl)

/-- Forward group homomorphism from `CannonGroup` to
$(\mathbb{Z} \times \mathbb{Z}) \rtimes (\mathbb{Z} / 2\mathbb{Z})$. -/
def cannonToSemiHom :
    CannonGroup →* Multiplicative (ℤ × ℤ) ⋊[cannonSwapAut] Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup cannonGenToSemi_rels

/-- Group homomorphism $\mathbb{Z} \times \mathbb{Z} \to G$ sending $(x, y) \mapsto a^x t a^y t$. -/
def cannonNormalHom : Multiplicative (ℤ × ℤ) →* CannonGroup where
  toFun p :=
    cannonA ^ (Multiplicative.toAdd p).1 *
      (cannonT * cannonA ^ (Multiplicative.toAdd p).2 * cannonT)
  map_one' := by simp
  map_mul' p q := by
    obtain ⟨⟨x₁, y₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    obtain ⟨⟨x₂, y₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective q
    simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, zpow_add]
    calc cannonA ^ x₁ * cannonA ^ x₂ * (cannonT * (cannonA ^ y₁ * cannonA ^ y₂) * cannonT)
        = cannonA ^ x₁ * (cannonA ^ x₂ *
            ((cannonT * cannonA ^ y₁ * cannonT) * (cannonT * cannonA ^ y₂ * cannonT))) := by
          simp [mul_assoc]
      _ = cannonA ^ x₁ * (((cannonT * cannonA ^ y₁ * cannonT) * cannonA ^ x₂) *
            (cannonT * cannonA ^ y₂ * cannonT)) := by
          rw [← mul_assoc (cannonA ^ x₂), cannonA_pow_conj_cannonT x₂ y₁]
      _ = cannonA ^ x₁ * (cannonT * cannonA ^ y₁ * cannonT) *
            (cannonA ^ x₂ * (cannonT * cannonA ^ y₂ * cannonT)) := by simp [mul_assoc]

/-- Group homomorphism $\mathbb{Z} / 2\mathbb{Z} \to G$ sending $1 \mapsto t$. -/
def cannonLayerHom : Multiplicative (ZMod 2) →* CannonGroup where
  toFun q := if Multiplicative.toAdd q = 0 then 1 else cannonT
  map_one' := rfl
  map_mul' q₁ q₂ := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective q₁
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective q₂
    fin_cases a <;> fin_cases b
    · exact (mul_one 1).symm
    · exact (one_mul cannonT).symm
    · exact (mul_one cannonT).symm
    · exact cannonT_mul_self.symm

lemma cannonSemiLift_conj (q : Multiplicative (ZMod 2)) :
    cannonNormalHom.comp (cannonSwapAut q).toMonoidHom =
      (MulAut.conj (cannonLayerHom q)).toMonoidHom.comp cannonNormalHom := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective q
  apply MonoidHom.ext; intro p
  obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
  fin_cases a
  · change cannonNormalHom (Multiplicative.ofAdd (x, y)) =
        1 * cannonNormalHom (Multiplicative.ofAdd (x, y)) * 1⁻¹; simp
  · change cannonA ^ y * (cannonT * cannonA ^ x * cannonT) =
        cannonT * (cannonA ^ x * (cannonT * cannonA ^ y * cannonT)) * cannonT⁻¹
    rw [cannonT_inv, cannonA_pow_conj_cannonT y x]; simp [mul_assoc]

/-- Inverse group homomorphism from
$(\mathbb{Z} \times \mathbb{Z}) \rtimes (\mathbb{Z} / 2\mathbb{Z})$ to `CannonGroup`. -/
def cannonFromSemiHom :
    Multiplicative (ℤ × ℤ) ⋊[cannonSwapAut] Multiplicative (ZMod 2) →* CannonGroup :=
  SemidirectProduct.lift cannonNormalHom cannonLayerHom cannonSemiLift_conj

private lemma cannonToSemi_inl (x y : ℤ) :
    cannonToSemiHom (cannonNormalHom (Multiplicative.ofAdd (x, y))) =
      SemidirectProduct.inl (Multiplicative.ofAdd (x, y)) := by
  have h1 : cannonToSemiHom cannonA = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) :=
    PresentedGroup.toGroup.of cannonGenToSemi_rels
  have ha : ∀ z : ℤ,
      cannonToSemiHom (cannonA ^ z) = SemidirectProduct.inl (Multiplicative.ofAdd (z, 0)) := by
    intro z; rw [map_zpow, h1, ← SemidirectProduct.inl.map_zpow, ← ofAdd_zsmul]; simp
  have ht : cannonToSemiHom cannonT = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
    PresentedGroup.toGroup.of cannonGenToSemi_rels
  simp only [cannonNormalHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_mul, ha, ht]
  exact SemidirectProduct.ext (by ext <;> simp) rfl

/-- Explicit multiplicative group isomorphism between Cannon's group
$G = \langle a, t \mid t^2 = 1,\, a t a t = t a t a \rangle$ and the semidirect product
$(\mathbb{Z} \times \mathbb{Z}) \rtimes (\mathbb{Z} / 2\mathbb{Z})$. -/
def cannonSemiEquiv :
    CannonGroup ≃* Multiplicative (ℤ × ℤ) ⋊[cannonSwapAut] Multiplicative (ZMod 2) :=
  MonoidHom.toMulEquiv cannonToSemiHom cannonFromSemiHom
    (by
      apply PresentedGroup.ext; intro x; cases x
      · change cannonFromSemiHom (cannonToSemiHom cannonA) = cannonA
        have h : cannonToSemiHom cannonA = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) :=
          PresentedGroup.toGroup.of cannonGenToSemi_rels
        rw [h, cannonFromSemiHom, SemidirectProduct.lift_inl]; simp [cannonNormalHom]
      · change cannonFromSemiHom (cannonToSemiHom cannonT) = cannonT
        have h : cannonToSemiHom cannonT = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
          PresentedGroup.toGroup.of cannonGenToSemi_rels
        rw [h, cannonFromSemiHom, SemidirectProduct.lift_inr]; rfl)
    (by
      apply SemidirectProduct.hom_ext
      · apply MonoidHom.ext; intro p
        obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
        simpa [cannonFromSemiHom] using cannonToSemi_inl x y
      · apply MonoidHom.ext; intro q
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective q
        fin_cases a
        · exact map_one (cannonToSemiHom.comp cannonFromSemiHom)
        · change cannonToSemiHom (cannonFromSemiHom
              (SemidirectProduct.inr (Multiplicative.ofAdd 1))) =
            SemidirectProduct.inr (Multiplicative.ofAdd 1)
          rw [cannonFromSemiHom, SemidirectProduct.lift_inr]
          exact PresentedGroup.toGroup.of cannonGenToSemi_rels (x := .t))

@[simp, grind =] lemma cannonSemiEquiv_cannonA :
    cannonSemiEquiv cannonA = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) :=
  PresentedGroup.toGroup.of cannonGenToSemi_rels (x := .a)

@[simp, grind =] lemma cannonSemiEquiv_cannonT :
    cannonSemiEquiv cannonT = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  PresentedGroup.toGroup.of cannonGenToSemi_rels (x := .t)

private lemma cannonSemiEquiv_cannonA_zpow (x : ℤ) :
    cannonSemiEquiv (cannonA ^ x) = SemidirectProduct.inl (Multiplicative.ofAdd (x, 0)) := by
  rw [map_zpow, cannonSemiEquiv_cannonA, ← SemidirectProduct.inl.map_zpow, ← ofAdd_zsmul]; simp

/-- Horizontal integer coordinate $x \in \mathbb{Z}$ of an element of `CannonGroup`. -/
def cannonX (g : CannonGroup) : ℤ := (Multiplicative.toAdd (cannonSemiEquiv g).left).1

lemma cannonX_def (g : CannonGroup) :
    cannonX g = (Multiplicative.toAdd (cannonSemiEquiv g).left).1 := rfl

/-- Vertical integer coordinate $y \in \mathbb{Z}$ of an element of `CannonGroup`. -/
def cannonY (g : CannonGroup) : ℤ := (Multiplicative.toAdd (cannonSemiEquiv g).left).2

lemma cannonY_def (g : CannonGroup) :
    cannonY g = (Multiplicative.toAdd (cannonSemiEquiv g).left).2 := rfl

/-- Layer indicator $\varepsilon \in \{\mathrm{false}, \mathrm{true}\}$ of `CannonGroup`
(`false` for the bottom layer, `true` for the top layer). -/
def cannonTopLayer (g : CannonGroup) : Bool :=
  Multiplicative.toAdd (cannonSemiEquiv g).right == 1

lemma cannonTopLayer_def (g : CannonGroup) :
    cannonTopLayer g = (Multiplicative.toAdd (cannonSemiEquiv g).right == 1) := rfl

/-- Cayley-graph coordinate triple $(x, y, \varepsilon) \in \mathbb{Z} \times \mathbb{Z} \times
\mathrm{Bool}$ of `CannonGroup`, sending $1_G \mapsto (0, 0, \mathrm{false})$. -/
def cannonCoords (g : CannonGroup) : ℤ × ℤ × Bool := (cannonX g, cannonY g, cannonTopLayer g)

lemma cannonCoords_def (g : CannonGroup) :
    cannonCoords g = (cannonX g, cannonY g, cannonTopLayer g) := rfl

@[simp, grind =] lemma cannonX_one : cannonX 1 = 0 := by simp [cannonX_def]
@[simp, grind =] lemma cannonY_one : cannonY 1 = 0 := by simp [cannonY_def]
@[simp, grind =] lemma cannonTopLayer_one : cannonTopLayer 1 = false := by simp [cannonTopLayer_def]
@[simp, grind =] lemma cannonCoords_one : cannonCoords 1 = (0, 0, false) := by
  simp [cannonCoords_def]
@[simp, grind =] lemma cannonX_cannonA : cannonX cannonA = 1 := by simp [cannonX_def]
@[simp, grind =] lemma cannonY_cannonA : cannonY cannonA = 0 := by simp [cannonY_def]
@[simp, grind =] lemma cannonTopLayer_cannonA : cannonTopLayer cannonA = false := by
  simp [cannonTopLayer_def]
@[simp, grind =] lemma cannonX_cannonT : cannonX cannonT = 0 := by simp [cannonX_def]
@[simp, grind =] lemma cannonY_cannonT : cannonY cannonT = 0 := by simp [cannonY_def]
@[simp, grind =] lemma cannonTopLayer_cannonT : cannonTopLayer cannonT = true := by
  simp [cannonTopLayer_def]

/-- Multiplication formula for `cannonX` on `CannonGroup`. -/
@[simp] theorem cannonX_mul (g h : CannonGroup) :
    cannonX (g * h) = cannonX g + if cannonTopLayer g then cannonY h else cannonX h := by
  simp only [cannonX_def, cannonY_def, cannonTopLayer_def, map_mul, SemidirectProduct.mul_left,
    toAdd_mul, Prod.fst_add]
  obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective (cannonSemiEquiv g).right
  simp only [← ha, beq_iff_eq]; fin_cases a <;> rfl

/-- Multiplication formula for `cannonY` on `CannonGroup`. -/
@[simp] theorem cannonY_mul (g h : CannonGroup) :
    cannonY (g * h) = cannonY g + if cannonTopLayer g then cannonX h else cannonY h := by
  simp only [cannonX_def, cannonY_def, cannonTopLayer_def, map_mul, SemidirectProduct.mul_left,
    toAdd_mul, Prod.snd_add]
  obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective (cannonSemiEquiv g).right
  simp only [← ha, beq_iff_eq]; fin_cases a <;> rfl

/-- Multiplication formula for `cannonTopLayer` on `CannonGroup`. -/
@[simp] theorem cannonTopLayer_mul (g h : CannonGroup) :
    cannonTopLayer (g * h) = (cannonTopLayer g != cannonTopLayer h) := by
  simp only [cannonTopLayer_def, map_mul, SemidirectProduct.mul_right, toAdd_mul]
  obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective (cannonSemiEquiv g).right
  obtain ⟨b, hb⟩ := Multiplicative.ofAdd.surjective (cannonSemiEquiv h).right
  simp only [← ha, ← hb, toAdd_ofAdd]; fin_cases a <;> fin_cases b <;> rfl

@[simp] lemma cannonTopLayer_inv (g : CannonGroup) :
    cannonTopLayer g⁻¹ = cannonTopLayer g := by
  have h := cannonTopLayer_mul g g⁻¹
  rw [mul_inv_cancel, cannonTopLayer_one] at h
  exact (bne_eq_false_iff_eq.mp h.symm).symm

@[simp] lemma cannonX_inv (g : CannonGroup) :
    cannonX g⁻¹ = if cannonTopLayer g then -cannonY g else -cannonX g := by
  have hx := cannonX_mul g⁻¹ g; have hy := cannonY_mul g⁻¹ g
  rw [inv_mul_cancel, cannonX_one, cannonTopLayer_inv] at hx
  rw [inv_mul_cancel, cannonY_one, cannonTopLayer_inv] at hy
  cases h : cannonTopLayer g <;> simp [h] at hx hy ⊢ <;> omega

@[simp] lemma cannonY_inv (g : CannonGroup) :
    cannonY g⁻¹ = if cannonTopLayer g then -cannonX g else -cannonY g := by
  have hx := cannonX_mul g⁻¹ g; have hy := cannonY_mul g⁻¹ g
  rw [inv_mul_cancel, cannonX_one, cannonTopLayer_inv] at hx
  rw [inv_mul_cancel, cannonY_one, cannonTopLayer_inv] at hy
  cases h : cannonTopLayer g <;> simp [h] at hx hy ⊢ <;> omega

@[simp] lemma cannonX_cannonA_zpow (x : ℤ) : cannonX (cannonA ^ x) = x := by
  simp [cannonX_def, cannonSemiEquiv_cannonA_zpow]
@[simp] lemma cannonY_cannonA_zpow (x : ℤ) : cannonY (cannonA ^ x) = 0 := by
  simp [cannonY_def, cannonSemiEquiv_cannonA_zpow]
@[simp] lemma cannonTopLayer_cannonA_zpow (x : ℤ) : cannonTopLayer (cannonA ^ x) = false := by
  simp [cannonTopLayer_def, cannonSemiEquiv_cannonA_zpow]

/-- Left-invariant $\ell^1$ coordinate identity: $|x(u^{-1} v)| + |y(u^{-1} v)| =
|x(u) - x(v)| + |y(u) - y(v)|$. -/
theorem natAbs_cannonCoords_inv_mul (u v : CannonGroup) :
    (cannonX (u⁻¹ * v)).natAbs + (cannonY (u⁻¹ * v)).natAbs =
      (cannonX u - cannonX v).natAbs + (cannonY u - cannonY v).natAbs := by
  rw [cannonX_mul, cannonY_mul, cannonX_inv, cannonY_inv, cannonTopLayer_inv]
  cases cannonTopLayer u <;> simp <;> omega

/-- Coordinate injectivity on `CannonGroup`. -/
theorem cannonCoords_injective : Function.Injective cannonCoords := by
  intro g h heq
  simp only [cannonCoords_def, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hl⟩ := heq
  apply cannonSemiEquiv.injective
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective (Prod.ext hx hy)) ?_
  apply Multiplicative.toAdd.injective
  obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective (cannonSemiEquiv g).right
  obtain ⟨b, hb⟩ := Multiplicative.ofAdd.surjective (cannonSemiEquiv h).right
  simp only [cannonTopLayer_def, ← ha, ← hb, toAdd_ofAdd] at hl ⊢
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · rfl

/-- Coordinate extensionality principle for `CannonGroup`. -/
theorem ext_cannonCoords {g h : CannonGroup} (hx : cannonX g = cannonX h)
    (hy : cannonY g = cannonY h) (hl : cannonTopLayer g = cannonTopLayer h) : g = h :=
  cannonCoords_injective (by simp [cannonCoords_def, hx, hy, hl])

/-- Canonical bijection $G \simeq \mathbb{Z} \times \mathbb{Z} \times \mathrm{Bool}$ identifying
`CannonGroup` with the two-layer integer grid $\mathbb{Z}^2 \times \{-, +\}$. -/
def cannonCoordsEquiv : CannonGroup ≃ ℤ × ℤ × Bool where
  toFun := cannonCoords
  invFun c :=
    if c.2.2 then cannonA ^ c.1 * cannonT * cannonA ^ c.2.1
    else cannonA ^ c.1 * cannonT * cannonA ^ c.2.1 * cannonT
  left_inv g := by
    apply ext_cannonCoords <;> cases h : cannonTopLayer g <;> simp [cannonCoords_def, h]
  right_inv := by rintro ⟨x, y, _ | _⟩ <;> simp [cannonCoords_def]

@[simp, grind =] lemma cannonCoordsEquiv_apply (g : CannonGroup) :
    cannonCoordsEquiv g = cannonCoords g := rfl

@[simp, grind =] lemma cannonCoordsEquiv_symm_apply (x y : ℤ) (ε : Bool) :
    cannonCoordsEquiv.symm (x, y, ε) =
      if ε then cannonA ^ x * cannonT * cannonA ^ y
      else cannonA ^ x * cannonT * cannonA ^ y * cannonT := rfl

/-! ### 3. Exponent Manipulation Lemma -/

/-- Four-block exponent manipulation identity in Cannon's group:
$a^{x_1} t a^{y_1} t a^{x_2} t a^{y_2} = a^{x_1'} t a^{y_1'} t a^{x_2'} t a^{y_2'}$ if and only if
$x_1 + x_2 = x_1' + x_2'$ and $y_1 + y_2 = y_1' + y_2'$. -/
theorem cannon_exponent_game_four (x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ℤ) :
    cannonA ^ x₁ * cannonT * cannonA ^ y₁ * cannonT * cannonA ^ x₂ * cannonT * cannonA ^ y₂ =
      cannonA ^ x₁' * cannonT * cannonA ^ y₁' * cannonT * cannonA ^ x₂' * cannonT *
        cannonA ^ y₂' ↔
      x₁ + x₂ = x₁' + x₂' ∧ y₁ + y₂ = y₁' + y₂' := by
  rw [← cannonCoords_injective.eq_iff]; simp [cannonCoords_def]

/-- Three-block exponent manipulation identity in Cannon's group:
$a^{x_1} t a^y t a^{x_2} = a^{x_1'} t a^y t a^{x_2'}$ if and only if $x_1 + x_2 = x_1' + x_2'$. -/
theorem cannon_exponent_game_three (x₁ x₂ x₁' x₂' y : ℤ) :
    cannonA ^ x₁ * cannonT * cannonA ^ y * cannonT * cannonA ^ x₂ =
      cannonA ^ x₁' * cannonT * cannonA ^ y * cannonT * cannonA ^ x₂' ↔
      x₁ + x₂ = x₁' + x₂' := by
  rw [← cannonCoords_injective.eq_iff]; simp [cannonCoords_def]

/-! ### 4. Symmetric Generator Alphabet `{a, a⁻¹, t}` and Integer-Power Words -/

/-- The symmetric generating set $\Sigma \cup \Sigma^{-1}$ of Cannon's group equals
$\{a, a^{-1}, t\}$. -/
theorem cannonSymmGenSet_eq :
    cannonGenSet ∪ cannonGenSet⁻¹ = {cannonA, cannonA⁻¹, cannonT} := by
  ext g
  simp only [Set.mem_union, Set.mem_inv, mem_cannonGenSet_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ((rfl | rfl) | (h | h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (inv_inj.mp (by simpa using h)))
    · exact Or.inr (Or.inr ((inv_eq_iff_eq_inv.mp h).trans cannonT_inv))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl (inv_inv cannonA))
    · exact Or.inl (Or.inr rfl)

lemma cannonA_ne_one : cannonA ≠ 1 := fun h ↦ by have := congrArg cannonX h; simp at this
lemma cannonA_inv_ne_one : cannonA⁻¹ ≠ 1 := fun h ↦ by have := congrArg cannonX h; simp at this
lemma cannonT_ne_one : cannonT ≠ 1 := fun h ↦ by have := congrArg cannonTopLayer h; simp at this
lemma cannonA_ne_cannonA_inv : cannonA ≠ cannonA⁻¹ := fun h ↦ by
  have := congrArg cannonX h; simp at this
lemma cannonA_ne_cannonT : cannonA ≠ cannonT := fun h ↦ by
  have := congrArg cannonTopLayer h; simp at this
lemma cannonA_inv_ne_cannonT : cannonA⁻¹ ≠ cannonT := fun h ↦ by
  have := congrArg cannonTopLayer h; simp at this

/-- Formal letter $a$ in the symmetric alphabet subtype `↥(cannonGenSet ∪ cannonGenSet⁻¹)`. -/
def genA : ↥(cannonGenSet ∪ cannonGenSet⁻¹) := ⟨cannonA, Or.inl (Or.inl rfl)⟩

@[simp, grind =] lemma val_genA : (genA : CannonGroup) = cannonA := rfl

/-- Formal letter $a^{-1}$ in the symmetric alphabet subtype `↥(cannonGenSet ∪ cannonGenSet⁻¹)`. -/
def genAInv : ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  ⟨cannonA⁻¹, Or.inr (Set.inv_mem_inv.mpr (Or.inl rfl))⟩

@[simp, grind =] lemma val_genAInv : (genAInv : CannonGroup) = cannonA⁻¹ := rfl

/-- Formal letter $t$ in the symmetric alphabet subtype `↥(cannonGenSet ∪ cannonGenSet⁻¹)`. -/
def genT : ↥(cannonGenSet ∪ cannonGenSet⁻¹) := ⟨cannonT, Or.inl (Or.inr rfl)⟩

@[simp, grind =] lemma val_genT : (genT : CannonGroup) = cannonT := rfl

lemma genA_ne_genAInv : genA ≠ genAInv := fun h ↦ cannonA_ne_cannonA_inv (congrArg Subtype.val h)
lemma genA_ne_genT : genA ≠ genT := fun h ↦ cannonA_ne_cannonT (congrArg Subtype.val h)
lemma genAInv_ne_genT : genAInv ≠ genT := fun h ↦ cannonA_inv_ne_cannonT (congrArg Subtype.val h)

/-- Exhaustive three-element classification of `↥(cannonGenSet ∪ cannonGenSet⁻¹)`. -/
theorem cannonSymmGen_cases (s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)) :
    s = genA ∨ s = genAInv ∨ s = genT := by
  have hs : (s : CannonGroup) ∈ ({cannonA, cannonA⁻¹, cannonT} : Set CannonGroup) := by
    rw [← cannonSymmGenSet_eq]; exact s.2
  rcases hs with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

/-- Every letter in `↥(cannonGenSet ∪ cannonGenSet⁻¹)` evaluates to a non-identity group element. -/
theorem val_ne_one (s : ↥(cannonGenSet ∪ cannonGenSet⁻¹)) : (s : CannonGroup) ≠ 1 := by
  rcases cannonSymmGen_cases s with rfl | rfl | rfl
  · exact cannonA_ne_one
  · exact cannonA_inv_ne_one
  · exact cannonT_ne_one

@[simp, grind =] lemma symmGenInv_genA : symmGenInv genA = genAInv := by ext; simp
@[simp, grind =] lemma symmGenInv_genAInv : symmGenInv genAInv = genA := by ext; simp
@[simp, grind =] lemma symmGenInv_genT : symmGenInv genT = genT := by ext; simp

/-- Canonical reduced word $a^z \in \{a, a^{-1}, t\}^*$ for $z \in \mathbb{Z}$. -/
def genAPow (z : ℤ) : List ↥(cannonGenSet ∪ cannonGenSet⁻¹) :=
  if 0 ≤ z then List.replicate z.natAbs genA else List.replicate z.natAbs genAInv

lemma genAPow_def (z : ℤ) :
    genAPow z =
      if 0 ≤ z then List.replicate z.natAbs genA else List.replicate z.natAbs genAInv := rfl

@[simp, grind =] lemma genAPow_zero : genAPow 0 = [] := rfl

@[simp] lemma genAPow_natCast (n : ℕ) : genAPow (n : ℤ) = List.replicate n genA := by
  simp [genAPow_def]

@[simp] lemma genAPow_neg_natCast (n : ℕ) : genAPow (-(n : ℤ)) = List.replicate n genAInv := by
  rw [genAPow_def]; split_ifs with h
  · have hn : n = 0 := by omega
    subst hn; rfl
  · simp

@[simp, grind =] lemma length_genAPow (z : ℤ) : (genAPow z).length = z.natAbs := by
  rw [genAPow_def]; split_ifs <;> simp

lemma mul_cannonA_zpow (z : ℤ) : cannonA * cannonA ^ z = cannonA ^ (1 + z) := by
  rw [zpow_add, zpow_one]

lemma mul_cannonA_inv_zpow (z : ℤ) : cannonA⁻¹ * cannonA ^ z = cannonA ^ (-1 + z) := by
  rw [zpow_add, zpow_neg_one]

private lemma wordEval_replicate_genA (n : ℕ) :
    wordEval (List.replicate n genA) = cannonA ^ (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, wordEval_cons, val_genA, ih, mul_cannonA_zpow]
    congr 1; omega

private lemma wordEval_replicate_genAInv (n : ℕ) :
    wordEval (List.replicate n genAInv) = cannonA ^ (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, wordEval_cons, val_genAInv, ih, mul_cannonA_inv_zpow]
    congr 1; omega

/-- Evaluating `genAPow z` in `CannonGroup` yields `cannonA ^ z`. -/
@[simp, grind =] theorem wordEval_genAPow (z : ℤ) : wordEval (genAPow z) = cannonA ^ z := by
  rw [genAPow_def]; split_ifs with hz
  · rw [wordEval_replicate_genA, Int.natAbs_of_nonneg hz]
  · rw [wordEval_replicate_genAInv]; congr 1; omega

end CannonGroup

end Papers.arxiv_2607_14036

end
