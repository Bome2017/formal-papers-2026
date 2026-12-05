module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florin Felix Nichita, "Meeting Solomon
   Marcus", arXiv:2605.18061 (v1), https://arxiv.org/abs/2605.18061. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quandle
public import Mathlib.Order.BooleanAlgebra.Basic
import PaperLib.Algebra.Quandle.Basic

/-!
# Trigonometry in Racks and Weak Racks

This module formalizes the two-operation presentation of racks (`rackOfTwoOps`), the group
conjugation rack identities (`conj_mul_eq` and `conj_diamond_eq`), rack-valued trigonometric
operations (`rackCos` and `rackSin`), the induced trigonometric rack (`trigRack`), weak racks
(`WeakRack`, together with their Boolean-algebra and distributive-lattice realizations), and
weak-rack trigonometry from Florin Felix Nichita's *Meeting Solomon Marcus*. It also proves
explicit counterexamples on the Boolean-algebra weak rack of `Bool` showing that three of
the seven rack-trigonometric identities fail in general weak racks.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_18061

open scoped Quandles

/-! ### Racks and Two-Operation Presentation -/

-- Definition 3.1 (`Solomon4.tex`, lines 509–529):
-- Using Mathlib's canonical `Rack S`, the main operation `a · b` is `a ◃ b` and the second
-- operation `a ◇ b` is `b ◃⁻¹ a`.

/-- Left self-distributivity of the main rack operation: `a ◃ (b ◃ c) = (a ◃ b) ◃ (a ◃ c)`. -/
theorem rack_left_self_distrib {S : Type*} [Rack S] (a b c : S) :
    a ◃ (b ◃ c) = (a ◃ b) ◃ (a ◃ c) :=
  Shelf.self_distrib

/-- Cancellation of the main operation by the second operation: `(a · b) ◇ a = b`,
written as `a ◃⁻¹ (a ◃ b) = b`. -/
theorem rack_mul_diamond_self {S : Type*} [Rack S] (a b : S) :
    a ◃⁻¹ (a ◃ b) = b :=
  Rack.invAct_act_eq a b

/-- Cancellation of the second operation by the main operation: `a · (b ◇ a) = b`,
written as `a ◃ (a ◃⁻¹ b) = b`. -/
theorem rack_self_mul_diamond {S : Type*} [Rack S] (a b : S) :
    a ◃ (a ◃⁻¹ b) = b :=
  Rack.act_invAct_eq a b

/-- Right self-distributivity of the second rack operation:
`(c ◇ b) ◇ a = (c ◇ a) ◇ (b ◇ a)`, written as `a ◃⁻¹ (b ◃⁻¹ c) = (a ◃⁻¹ b) ◃⁻¹ (a ◃⁻¹ c)`. -/
theorem rack_right_self_distrib {S : Type*} [Rack S] (a b c : S) :
    a ◃⁻¹ (b ◃⁻¹ c) = (a ◃⁻¹ b) ◃⁻¹ (a ◃⁻¹ c) :=
  Rack.self_distrib_inv

/-- Construct a `Rack S` from two binary operations `mul` (`·`) and `diamond` (`◇`)
satisfying the four rack axioms, with `act := mul` and `invAct := flip diamond`. -/
@[instance_reducible]
def rackOfTwoOps {S : Type*} (mul diamond : S → S → S)
    (h1 : ∀ a b c, mul a (mul b c) = mul (mul a b) (mul a c))
    (h2 : ∀ a b, diamond (mul a b) a = b)
    (h3 : ∀ a b, mul a (diamond b a) = b)
    (h4 : ∀ a b c, diamond (diamond c b) a = diamond (diamond c a) (diamond b a)) :
    Rack S where
  act := mul
  self_distrib := h1 _ _ _
  invAct := flip diamond
  left_inv a b := by
    have h4_self := h4 b b a
    exact h2 a b
  right_inv a b := h3 a b

@[simp]
theorem rackOfTwoOps_act {S : Type*} (mul diamond : S → S → S)
    (h1 : ∀ a b c, mul a (mul b c) = mul (mul a b) (mul a c))
    (h2 : ∀ a b, diamond (mul a b) a = b)
    (h3 : ∀ a b, mul a (diamond b a) = b)
    (h4 : ∀ a b c, diamond (diamond c b) a = diamond (diamond c a) (diamond b a))
    (a b : S) :
    (rackOfTwoOps mul diamond h1 h2 h3 h4).act a b = mul a b := by
  rfl

@[simp]
theorem rackOfTwoOps_invAct {S : Type*} (mul diamond : S → S → S)
    (h1 : ∀ a b c, mul a (mul b c) = mul (mul a b) (mul a c))
    (h2 : ∀ a b, diamond (mul a b) a = b)
    (h3 : ∀ a b, mul a (diamond b a) = b)
    (h4 : ∀ a b c, diamond (diamond c b) a = diamond (diamond c a) (diamond b a))
    (a b : S) :
    (rackOfTwoOps mul diamond h1 h2 h3 h4).invAct a b = diamond b a := by
  rfl

/-! ### Group Conjugation Rack -/

-- Remark 3.2 (`Solomon4.tex`, lines 533–537)

/-- In the conjugation quandle `Quandle.Conj G` of a group `G`, the main operation `a ◃ b`
is left conjugation `a * b * a⁻¹`. -/
theorem conj_mul_eq {G : Type*} [Group G] (a b : Quandle.Conj G) :
    a ◃ b = ((a : G) * (b : G) * (a : G)⁻¹ : G) := by
  rfl

/-- In the conjugation quandle `Quandle.Conj G` of a group `G`, the second operation
`a ◇ b = b ◃⁻¹ a` is right conjugation `b⁻¹ * a * b`. -/
theorem conj_diamond_eq {G : Type*} [Group G] (a b : Quandle.Conj G) :
    b ◃⁻¹ a = ((b : G)⁻¹ * (a : G) * (b : G) : G) := by
  rfl

/-! ### Trigonometry in a Rack -/

-- Trigonometry in a rack (`Solomon4.tex`, lines 541–570)

/-- The rack constant `Π = e ◃ O` determined by chosen elements `e, O : S`. -/
def rackPi {S : Type*} [Rack S] (e O : S) : S :=
  e ◃ O

theorem rackPi_def {S : Type*} [Rack S] (e O : S) :
    rackPi e O = e ◃ O := by
  rfl

/-- The rack unit `U = e ◃ (e ◃ O)` determined by chosen elements `e, O : S`. -/
def rackUnit {S : Type*} [Rack S] (e O : S) : S :=
  e ◃ (e ◃ O)

theorem rackUnit_def {S : Type*} [Rack S] (e O : S) :
    rackUnit e O = e ◃ (e ◃ O) := by
  rfl

/-- The rack cosine `cos x = e ◃ x` relative to `e : S`. -/
def rackCos {S : Type*} [Rack S] (e x : S) : S :=
  e ◃ x

theorem rackCos_def {S : Type*} [Rack S] (e : S) :
    rackCos e = fun x ↦ e ◃ x := by
  rfl

@[simp]
theorem rackCos_apply {S : Type*} [Rack S] (e x : S) :
    rackCos e x = e ◃ x := by
  rfl

/-- The rack sine `sin x = x ◇ e = e ◃⁻¹ x` relative to `e : S`. -/
def rackSin {S : Type*} [Rack S] (e x : S) : S :=
  e ◃⁻¹ x

theorem rackSin_def {S : Type*} [Rack S] (e : S) :
    rackSin e = fun x ↦ e ◃⁻¹ x := by
  rfl

@[simp]
theorem rackSin_apply {S : Type*} [Rack S] (e x : S) :
    rackSin e x = e ◃⁻¹ x := by
  rfl

/-- `cos Π = U` in any rack. -/
theorem rackCos_rackPi {S : Type*} [Rack S] (e O : S) :
    rackCos e (rackPi e O) = rackUnit e O := by
  rfl

/-- `sin Π = O` in any rack. -/
theorem rackSin_rackPi {S : Type*} [Rack S] (e O : S) :
    rackSin e (rackPi e O) = O :=
  Rack.invAct_act_eq e O

/-- `cos (x ◃ y) = cos x ◃ cos y` in any rack. -/
theorem rackCos_mul {S : Type*} [Rack S] (e x y : S) :
    rackCos e (x ◃ y) = rackCos e x ◃ rackCos e y :=
  Shelf.self_distrib

/-- `cos (x ◇ y) = cos x ◇ cos y`, written with `u ◇ v = v ◃⁻¹ u`. -/
theorem rackCos_diamond {S : Type*} [Rack S] (e x y : S) :
    rackCos e (y ◃⁻¹ x) = rackCos e y ◃⁻¹ rackCos e x := by
  rw [rackCos_apply, rackCos_apply, rackCos_apply]
  rw [← Rack.left_cancel (e ◃ y), Rack.act_invAct_eq, ← Shelf.self_distrib, Rack.act_invAct_eq]

/-- `sin (x ◃ y) = sin x ◃ sin y` in any rack. -/
theorem rackSin_mul {S : Type*} [Rack S] (e x y : S) :
    rackSin e (x ◃ y) = rackSin e x ◃ rackSin e y := by
  rw [rackSin_apply, rackSin_apply, rackSin_apply]
  rw [← Rack.left_cancel e, Rack.act_invAct_eq, Shelf.self_distrib,
    Rack.act_invAct_eq, Rack.act_invAct_eq]

/-- `sin (x ◇ y) = sin x ◇ sin y`, written with `u ◇ v = v ◃⁻¹ u`. -/
theorem rackSin_diamond {S : Type*} [Rack S] (e x y : S) :
    rackSin e (y ◃⁻¹ x) = rackSin e y ◃⁻¹ rackSin e x :=
  Rack.self_distrib_inv

/-- Fundamental trigonometric identity `sin (cos x) = x` in a rack. -/
theorem rackSin_rackCos {S : Type*} [Rack S] (e x : S) :
    rackSin e (rackCos e x) = x :=
  Rack.invAct_act_eq e x

/-- Fundamental trigonometric identity `cos (sin x) = x` in a rack. -/
theorem rackCos_rackSin {S : Type*} [Rack S] (e x : S) :
    rackCos e (rackSin e x) = x :=
  Rack.act_invAct_eq e x

/-! ### Trigonometric Rack -/

-- Remark 3.3 (`Solomon4.tex`, lines 574–577)

/-- The trigonometric rack associated to `e : S`, with `a · b = rackCos e b` and
`a ◇ b = rackSin e a`. -/
@[instance_reducible]
def trigRack {S : Type*} [Rack S] (e : S) : Rack S :=
  rackOfTwoOps
    (fun _ b ↦ rackCos e b)
    (fun a _ ↦ rackSin e a)
    (fun _ _ _ ↦ rfl)
    (fun _ b ↦ rackSin_rackCos e b)
    (fun _ b ↦ rackCos_rackSin e b)
    (fun _ _ _ ↦ rfl)

theorem trigRack_act {S : Type*} [Rack S] (e a b : S) :
    (trigRack e).act a b = rackCos e b := by
  rfl

theorem trigRack_invAct {S : Type*} [Rack S] (e a b : S) :
    (trigRack e).invAct a b = rackSin e b := by
  rfl

/-! ### Weak Racks -/

-- Definition 3.4 (`Solomon4.tex`, lines 583–605)

/-- A weak rack is a type equipped with two binary operations `wmul` (`·`) and
`wdiamond` (`◇`) satisfying left self-distributivity of `wmul`, right self-distributivity
of `wdiamond`, and the compatibility `(a · b) ◇ a = a · (b ◇ a)`. -/
class WeakRack (S : Type*) where
  /-- The main operation `a · b` of a weak rack. -/
  wmul : S → S → S
  /-- The second operation `a ◇ b` of a weak rack. -/
  wdiamond : S → S → S
  /-- Left self-distributivity of `wmul`. -/
  wmul_self_distrib : ∀ a b c : S, wmul a (wmul b c) = wmul (wmul a b) (wmul a c)
  /-- Compatibility identity `(a · b) ◇ a = a · (b ◇ a)`. -/
  wdiamond_wmul_self : ∀ a b : S, wdiamond (wmul a b) a = wmul a (wdiamond b a)
  /-- Right self-distributivity of `wdiamond`. -/
  wdiamond_self_distrib :
    ∀ a b c : S, wdiamond (wdiamond c b) a = wdiamond (wdiamond c a) (wdiamond b a)

/-- Every rack is a weak rack with `wmul := Shelf.act` and `wdiamond := flip Rack.invAct`. -/
@[instance_reducible]
def Rack.toWeakRack {S : Type*} [Rack S] : WeakRack S where
  wmul := Shelf.act
  wdiamond := flip Rack.invAct
  wmul_self_distrib _ _ _ := Shelf.self_distrib
  wdiamond_wmul_self a b := by
    simp [flip]
  wdiamond_self_distrib _ _ _ := Rack.self_distrib_inv

instance instWeakRackOfRack {S : Type*} [Rack S] : WeakRack S :=
  Rack.toWeakRack

@[simp]
theorem Rack.toWeakRack_wmul {S : Type*} [Rack S] (a b : S) :
    (Rack.toWeakRack (S := S)).wmul a b = a ◃ b := by
  rfl

@[simp]
theorem Rack.toWeakRack_wdiamond {S : Type*} [Rack S] (a b : S) :
    (Rack.toWeakRack (S := S)).wdiamond a b = b ◃⁻¹ a := by
  rfl

/-! ### Weak Racks from Boolean Algebras and Distributive Lattices -/

-- Remark 3.5 (`Solomon4.tex`, lines 609–615)

/-- The weak rack on a Boolean algebra given by Heyting implication `a ⇨ b` and
set difference `a \ b`. -/
@[instance_reducible]
def boolImplDiffWeakRack (α : Type*) [BooleanAlgebra α] : WeakRack α where
  wmul a b := a ⇨ b
  wdiamond a b := a \ b
  wmul_self_distrib a b c := by
    simp only [himp_eq, compl_sup, compl_compl, sup_inf_left, sup_assoc,
      compl_sup_eq_top, sup_top_eq, inf_top_eq]
    rw [sup_comm bᶜ aᶜ]
  wdiamond_wmul_self a b := by
    simp only [himp_eq, sdiff_eq]
    rw [inf_of_le_right le_sup_right, sup_of_le_right inf_le_right]
  wdiamond_self_distrib a b c := by
    simp only [sdiff_eq, compl_inf, inf_assoc]
    rw [inf_sup_left, inf_compl_self, sup_bot_eq, inf_comm aᶜ bᶜ]

@[simp]
theorem boolImplDiffWeakRack_wmul (α : Type*) [BooleanAlgebra α] (a b : α) :
    (boolImplDiffWeakRack α).wmul a b = a ⇨ b := by
  rfl

@[simp]
theorem boolImplDiffWeakRack_wdiamond (α : Type*) [BooleanAlgebra α] (a b : α) :
    (boolImplDiffWeakRack α).wdiamond a b = a \ b := by
  rfl

/-- The weak rack on a distributive lattice given by join `a ⊔ b` and meet `a ⊓ b`. -/
@[instance_reducible]
def supInfWeakRack (α : Type*) [DistribLattice α] : WeakRack α where
  wmul a b := a ⊔ b
  wdiamond a b := a ⊓ b
  wmul_self_distrib a b c := by
    ac_rfl
  wdiamond_wmul_self a b := by
    rw [inf_of_le_right le_sup_left, sup_of_le_left inf_le_right]
  wdiamond_self_distrib a b c := by
    ac_rfl

@[simp]
theorem supInfWeakRack_wmul (α : Type*) [DistribLattice α] (a b : α) :
    (supInfWeakRack α).wmul a b = a ⊔ b := by
  rfl

@[simp]
theorem supInfWeakRack_wdiamond (α : Type*) [DistribLattice α] (a b : α) :
    (supInfWeakRack α).wdiamond a b = a ⊓ b := by
  rfl

/-! ### Trigonometry in Weak Racks and Errata Counterexamples -/

-- Weak-rack trigonometry (`Solomon4.tex`, lines 620–638)

/-- The weak-rack constant `Π = wmul e O` determined by `e, O : S`. -/
def weakRackPi {S : Type*} [WeakRack S] (e O : S) : S :=
  WeakRack.wmul e O

theorem weakRackPi_def {S : Type*} [WeakRack S] (e O : S) :
    weakRackPi e O = WeakRack.wmul e O := by
  rfl

/-- The weak-rack unit `U = wmul e (wmul e O)` determined by `e, O : S`. -/
def weakRackUnit {S : Type*} [WeakRack S] (e O : S) : S :=
  WeakRack.wmul e (WeakRack.wmul e O)

theorem weakRackUnit_def {S : Type*} [WeakRack S] (e O : S) :
    weakRackUnit e O = WeakRack.wmul e (WeakRack.wmul e O) := by
  rfl

/-- The weak-rack cosine `cos x = wmul e x` relative to `e : S`. -/
def weakRackCos {S : Type*} [WeakRack S] (e x : S) : S :=
  WeakRack.wmul e x

theorem weakRackCos_def {S : Type*} [WeakRack S] (e : S) :
    weakRackCos e = fun x ↦ WeakRack.wmul e x := by
  rfl

@[simp]
theorem weakRackCos_apply {S : Type*} [WeakRack S] (e x : S) :
    weakRackCos e x = WeakRack.wmul e x := by
  rfl

/-- The weak-rack sine `sin x = wdiamond x e` relative to `e : S`. -/
def weakRackSin {S : Type*} [WeakRack S] (e x : S) : S :=
  WeakRack.wdiamond x e

theorem weakRackSin_def {S : Type*} [WeakRack S] (e : S) :
    weakRackSin e = fun x ↦ WeakRack.wdiamond x e := by
  rfl

@[simp]
theorem weakRackSin_apply {S : Type*} [WeakRack S] (e x : S) :
    weakRackSin e x = WeakRack.wdiamond x e := by
  rfl

/-- `cos Π = U` holds in every weak rack. -/
theorem weakRackCos_weakRackPi {S : Type*} [WeakRack S] (e O : S) :
    weakRackCos e (weakRackPi e O) = weakRackUnit e O := by
  rfl

/-- `cos (x · y) = cos x · cos y` holds in every weak rack. -/
theorem weakRackCos_wmul {S : Type*} [WeakRack S] (e x y : S) :
    weakRackCos e (WeakRack.wmul x y) =
      WeakRack.wmul (weakRackCos e x) (weakRackCos e y) :=
  WeakRack.wmul_self_distrib e x y

/-- `sin (x ◇ y) = sin x ◇ sin y` holds in every weak rack. -/
theorem weakRackSin_wdiamond {S : Type*} [WeakRack S] (e x y : S) :
    weakRackSin e (WeakRack.wdiamond x y) =
      WeakRack.wdiamond (weakRackSin e x) (weakRackSin e y) :=
  WeakRack.wdiamond_self_distrib e y x

/-- The commutation identity `sin (cos x) = cos (sin x)` holds in every weak rack. -/
theorem weakRackSin_weakRackCos {S : Type*} [WeakRack S] (e x : S) :
    weakRackSin e (weakRackCos e x) = weakRackCos e (weakRackSin e x) :=
  WeakRack.wdiamond_wmul_self e x

-- Counterexamples on `boolImplDiffWeakRack Bool` disproving the three false claims
-- in `Solomon4.tex`, lines 625–633 (`sin Π = O`, `cos (x ◇ y) = cos x ◇ cos y`, and
-- `sin (x · y) = sin x · sin y`).

/-- Counterexample on `boolImplDiffWeakRack Bool`: `sin Π ≠ O` for `e = O = true`. -/
theorem errata_weakRack_sin_pi_ne :
    let _ := boolImplDiffWeakRack Bool
    weakRackSin true (weakRackPi true true) ≠ true := by
  decide

/-- Counterexample on `boolImplDiffWeakRack Bool`: `cos (x ◇ y) ≠ cos x ◇ cos y`
for `e = x = y = false`. -/
theorem errata_weakRack_cos_diamond_ne :
    let _ := boolImplDiffWeakRack Bool
    weakRackCos false ((boolImplDiffWeakRack Bool).wdiamond false false) ≠
      (boolImplDiffWeakRack Bool).wdiamond
        (weakRackCos false false) (weakRackCos false false) := by
  decide

/-- Counterexample on `boolImplDiffWeakRack Bool`: `sin (x · y) ≠ sin x · sin y`
for `e = x = y = true`. -/
theorem errata_weakRack_sin_mul_ne :
    let _ := boolImplDiffWeakRack Bool
    weakRackSin true ((boolImplDiffWeakRack Bool).wmul true true) ≠
      (boolImplDiffWeakRack Bool).wmul
        (weakRackSin true true) (weakRackSin true true) := by
  decide

end Papers.arxiv_2605_18061
