module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florin Nichita, "Remembering Solomon
   Marcus", arXiv:2609.18224 (v1), https://arxiv.org/abs/2609.18224v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BooleanAlgebra.Basic
public import Papers.arxiv_2609_18224.Defs

/-!
# Rack Trigonometry, Weak Racks, Euler Formulas, and the Quantum Yang--Baxter Equation

This module formalizes Section 4 of Florin Nichita, *Remembering Solomon Marcus*
(`arXiv:2609.18224v1`), covering:

- The four-axiom characterization of racks and the group conjugation quandle;
- Rack trigonometric functions $\cos x = e \triangleleft x$ and
  $\sin x = x \diamond e = e \triangleleft^{-1} x$, their algebraic identities, and the
  induced trigonometric rack;
- Weak racks, Boolean algebra weak-rack constructions, weak-rack trigonometric identities, and
  explicit `Bool` counterexamples showing that the remaining three rack identities fail in
  general weak racks;
- Dual racks (`Rack.oppositeRack`), self-dual projection racks, the product-with-dual operation
  `prodDualAct` and exponential endomorphism `rackExp_prodDualAct`, the diagonal shelf
  homomorphism into `prodComponentRack`, the Euler formula and Euler identity in racks and
  weak racks, the hyperbolic Euler decomposition
  $\exp_e = \cosh \circ \sinh = \sinh \circ \cosh$, and set-theoretic solutions to the
  Quantum Yang--Baxter equation.

## Main declarations

- `Papers.arxiv_2609_18224.rackOfPaperAxioms`,
  `Papers.arxiv_2609_18224.rack_axioms_equiv`,
  `Papers.arxiv_2609_18224.group_conj_rack_formulas`.
- `Papers.arxiv_2609_18224.rackCos_pi`, `Papers.arxiv_2609_18224.rackSin_pi`,
  `Papers.arxiv_2609_18224.rackCos_act`, `Papers.arxiv_2609_18224.rackCos_invAct`,
  `Papers.arxiv_2609_18224.rackSin_act`, `Papers.arxiv_2609_18224.rackSin_invAct`,
  `Papers.arxiv_2609_18224.rackSin_rackCos`, `Papers.arxiv_2609_18224.rackCos_rackSin`,
  `Papers.arxiv_2609_18224.trigRack`.
- `Papers.arxiv_2609_18224.boolImpDiffWeakRack`,
  `Papers.arxiv_2609_18224.boolSupInfWeakRack`,
  `Papers.arxiv_2609_18224.weakRackCos_pi`, `Papers.arxiv_2609_18224.weakRackCos_act`,
  `Papers.arxiv_2609_18224.weakRackSin_invAct`,
  `Papers.arxiv_2609_18224.weakRackSin_weakRackCos`,
  `Papers.arxiv_2609_18224.exists_not_weakRackSin_pi`,
  `Papers.arxiv_2609_18224.exists_not_weakRackCos_invAct`,
  `Papers.arxiv_2609_18224.exists_not_weakRackSin_act`.
- `Papers.arxiv_2609_18224.dualRack_eq_oppositeRack`,
  `Papers.arxiv_2609_18224.projRack`, `Papers.arxiv_2609_18224.projRack_self_dual`,
  `Papers.arxiv_2609_18224.prodDualRack`,
  `Papers.arxiv_2609_18224.rackExp_prodDualAct`,
  `Papers.arxiv_2609_18224.prodComponentRack`, `Papers.arxiv_2609_18224.diagShelfHom`.
- `Papers.arxiv_2609_18224.euler_formula_rack`,
  `Papers.arxiv_2609_18224.euler_formula_rack_apply`,
  `Papers.arxiv_2609_18224.euler_identity_rack`,
  `Papers.arxiv_2609_18224.euler_formula_weakRack`,
  `Papers.arxiv_2609_18224.euler_identity_weakRack`.
- `Papers.arxiv_2609_18224.rackExp_eq_cosh_comp_sinh`,
  `Papers.arxiv_2609_18224.rackExp_eq_sinh_comp_cosh`,
  `Papers.arxiv_2609_18224.weakRackExp_eq_cosh_comp_sinh`,
  `Papers.arxiv_2609_18224.weakRackExp_eq_sinh_comp_cosh`.
- `Papers.arxiv_2609_18224.isSetTheoreticQYBE_weakRackExp`,
  `Papers.arxiv_2609_18224.isSetTheoreticQYBE_weakRackCosh`,
  `Papers.arxiv_2609_18224.isSetTheoreticQYBE_weakRackSinh`,
  `Papers.arxiv_2609_18224.isSetTheoreticQYBE_rackExp`,
  `Papers.arxiv_2609_18224.isSetTheoreticQYBE_rackCosh`,
  `Papers.arxiv_2609_18224.isSetTheoreticQYBE_rackSinh`.

## Source correspondence

- `SM5final5bis11.tex` Section 4.1 (lines 602--666): Definition 4.1 (`rackOfPaperAxioms`,
  `rack_axioms_equiv`), Remark 4.2 (`group_conj_rack_formulas`), rack trigonometric
  identities (`rackCos_pi` through `rackCos_rackSin`), and Remark 4.3 (`trigRack`).
- `SM5final5bis11.tex` Section 4.2 (lines 674--731): Definition 4.4 (`WeakRack` in `Defs.lean`),
  Remark 4.5 (`boolImpDiffWeakRack`, `boolSupInfWeakRack`), and weak-rack trigonometric
  identities and counterexamples (`weakRackCos_pi` through `exists_not_weakRackSin_act`).
- `SM5final5bis11.tex` Section 4.3 (lines 735--814 and 872--890): Definition 4.6
  (`dualRack_eq_oppositeRack`), Remark 4.7 (`projRack`, `projRack_self_dual`), product-with-dual
  rack and operation (`prodDualRack`, `rackExp_prodDualAct`), diagonal shelf morphism
  (`prodComponentRack`, `diagShelfHom`), Theorem 4.8 (`euler_formula_rack` through
  `euler_identity_weakRack`), hyperbolic Euler formulas (`rackExp_eq_cosh_comp_sinh` through
  `weakRackExp_eq_sinh_comp_cosh`), and Theorem 4.12 (`isSetTheoreticQYBE_weakRackExp` through
  `isSetTheoreticQYBE_rackSinh`).

## Formalization Notes

In `SM5final5bis11.tex` Section 4.2 (lines 713--725), the author states all six trigonometric
identities from Section 4.1 for general weak racks. Only three (`weakRackCos_pi`,
`weakRackCos_act`, `weakRackSin_invAct`) and the fundamental commutation identity
`weakRackSin_weakRackCos` hold in arbitrary weak racks; the remaining three fail on finite
Boolean weak racks (`exists_not_weakRackSin_pi`, `exists_not_weakRackCos_invAct`,
`exists_not_weakRackSin_act`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_18224

open scoped Quandles

/-! ### Section 4.1: Racks and Rack Trigonometry -/

/-- Construct a `Rack S` from two binary operations `act` ($a \cdot b = a \triangleleft b$) and
`invAct` ($b \diamond a = a \triangleleft^{-1} b$) satisfying left self-distributivity and
mutual left/right invertibility. -/
@[instance_reducible]
def rackOfPaperAxioms {S : Type*} (act invAct : S → S → S)
    (h_distrib : ∀ a b c : S, act a (act b c) = act (act a b) (act a c))
    (h_left_inv : ∀ a b : S, invAct a (act a b) = b)
    (h_right_inv : ∀ a b : S, act a (invAct a b) = b) : Rack S where
  act := act
  self_distrib := h_distrib _ _ _
  invAct := invAct
  left_inv a b := h_left_inv a b
  right_inv a b := h_right_inv a b

/-- Evaluation of the shelf action on `rackOfPaperAxioms`. -/
theorem rackOfPaperAxioms_act {S : Type*} (act invAct : S → S → S)
    (h_distrib : ∀ a b c : S, act a (act b c) = act (act a b) (act a c))
    (h_left_inv : ∀ a b : S, invAct a (act a b) = b)
    (h_right_inv : ∀ a b : S, act a (invAct a b) = b) (a b : S) :
    @Shelf.act S (rackOfPaperAxioms act invAct h_distrib h_left_inv h_right_inv).toShelf a b =
      act a b := by
  unfold rackOfPaperAxioms; rfl

/-- Evaluation of the inverse rack action on `rackOfPaperAxioms`. -/
theorem rackOfPaperAxioms_invAct {S : Type*} (act invAct : S → S → S)
    (h_distrib : ∀ a b c : S, act a (act b c) = act (act a b) (act a c))
    (h_left_inv : ∀ a b : S, invAct a (act a b) = b)
    (h_right_inv : ∀ a b : S, act a (invAct a b) = b) (a b : S) :
    @Rack.invAct S (rackOfPaperAxioms act invAct h_distrib h_left_inv h_right_inv) a b =
      invAct a b := by
  unfold rackOfPaperAxioms; rfl

/-- Equivalence between Mathlib's `Rack S` structure (with $a \cdot b = a \triangleleft b$ and
$b \diamond a = a \triangleleft^{-1} b$) and the four rack axioms: left self-distributivity of
$\triangleleft$, $(a \cdot b) \diamond a = b$, $a \cdot (b \diamond a) = b$, and right
self-distributivity $(c \diamond b) \diamond a = (c \diamond a) \diamond (b \diamond a)$. -/
theorem rack_axioms_equiv {S : Type*} (act invAct : S → S → S) :
    (∃ inst : Rack S, inst.act = act ∧ inst.invAct = invAct) ↔
      (∀ a b c : S, act a (act b c) = act (act a b) (act a c)) ∧
      (∀ a b : S, invAct a (act a b) = b) ∧
      (∀ a b : S, act a (invAct a b) = b) ∧
      (∀ a b c : S, invAct a (invAct b c) = invAct (invAct a b) (invAct a c)) := by
  constructor
  · rintro ⟨inst, rfl, rfl⟩
    refine ⟨fun _ _ _ ↦ @Shelf.self_distrib S inst.toShelf _ _ _,
      fun a b ↦ @Rack.invAct_act_eq S inst a b,
      fun a b ↦ @Rack.act_invAct_eq S inst a b,
      fun _ _ _ ↦ @Rack.self_distrib_inv S inst _ _ _⟩
  · rintro ⟨h1, h2, h3, _⟩
    exact ⟨rackOfPaperAxioms act invAct h1 h2 h3, rfl, rfl⟩

/-- In the conjugation quandle `Quandle.Conj G` of a group `G`, the rack action is
$a \triangleleft b = a b a^{-1}$ and the inverse action is
$a \triangleleft^{-1} b = a^{-1} b a$ (written $b \diamond a = a^{-1} b a$). -/
theorem group_conj_rack_formulas {G : Type*} [Group G] (a b : Quandle.Conj G) :
    a ◃ b = (a : G) * (b : G) * (a : G)⁻¹ ∧
      a ◃⁻¹ b = (a : G)⁻¹ * (b : G) * (a : G) :=
  ⟨rfl, rfl⟩

section RackTrig

variable {S : Type*} [Rack S]

/-- Rack cosine of $\Pi = e \triangleleft O$ equals $U = e \triangleleft (e \triangleleft O)$. -/
theorem rackCos_pi (e O : S) : rackCos e (rackPi e O) = rackU e O := by
  rw [rackCos_apply, rackPi_def, rackU_def]

/-- Rack sine of $\Pi = e \triangleleft O$ equals $O$. -/
theorem rackSin_pi (e O : S) : rackSin e (rackPi e O) = O := by
  rw [rackSin_apply, rackPi_def, Rack.invAct_act_eq]

/-- Rack cosine is a shelf endomorphism: $\cos(x \triangleleft y) = \cos x \triangleleft \cos y$. -/
theorem rackCos_act (e x y : S) : rackCos e (x ◃ y) = rackCos e x ◃ rackCos e y := by
  simp only [rackCos_apply]
  exact Shelf.self_distrib

/-- Rack cosine preserves the dual operation:
$\cos(y \triangleleft^{-1} x) = \cos y \triangleleft^{-1} \cos x$. -/
theorem rackCos_invAct (e x y : S) : rackCos e (y ◃⁻¹ x) = rackCos e y ◃⁻¹ rackCos e x := by
  simp only [rackCos_apply]
  rw [← Rack.left_cancel (e ◃ y), ← Shelf.self_distrib, Rack.act_invAct_eq, Rack.act_invAct_eq]

/-- Rack sine preserves the main rack operation:
$\sin(x \triangleleft y) = \sin x \triangleleft \sin y$. -/
theorem rackSin_act (e x y : S) : rackSin e (x ◃ y) = rackSin e x ◃ rackSin e y := by
  simp only [rackSin_apply]
  rw [← Rack.left_cancel e, Rack.act_invAct_eq, Shelf.self_distrib,
    Rack.act_invAct_eq, Rack.act_invAct_eq]

/-- Rack sine preserves the dual operation:
$\sin(y \triangleleft^{-1} x) = \sin y \triangleleft^{-1} \sin x$. -/
theorem rackSin_invAct (e x y : S) : rackSin e (y ◃⁻¹ x) = rackSin e y ◃⁻¹ rackSin e x := by
  simp only [rackSin_apply]
  exact Rack.self_distrib_inv

/-- Fundamental rack trigonometric inversion $\sin(\cos x) = x$. -/
theorem rackSin_rackCos (e x : S) : rackSin e (rackCos e x) = x := by
  rw [rackSin_apply, rackCos_apply, Rack.invAct_act_eq]

/-- Fundamental rack trigonometric inversion $\cos(\sin x) = x$. -/
theorem rackCos_rackSin (e x : S) : rackCos e (rackSin e x) = x := by
  rw [rackCos_apply, rackSin_apply, Rack.act_invAct_eq]

end RackTrig

/-- The rack structure on `S` induced by the trigonometric maps $a \cdot b = \cos_e b$ and
$a \triangleleft^{-1} b = \sin_e b$. -/
@[instance_reducible]
def trigRack {S : Type*} [Rack S] (e : S) : Rack S where
  act _ b := rackCos e b
  self_distrib := rfl
  invAct _ b := rackSin e b
  left_inv _ b := rackSin_rackCos e b
  right_inv _ b := rackCos_rackSin e b

/-- Evaluation of the shelf action on `trigRack`. -/
@[simp]
theorem trigRack_act {S : Type*} [Rack S] (e a b : S) :
    @Shelf.act S (trigRack e).toShelf a b = rackCos e b := by
  unfold trigRack; rfl

/-- Evaluation of the inverse rack action on `trigRack`. -/
@[simp]
theorem trigRack_invAct {S : Type*} [Rack S] (e a b : S) :
    @Rack.invAct S (trigRack e) a b = rackSin e b := by
  unfold trigRack; rfl

/-! ### Section 4.2: Weak Racks -/

/-- Weak rack on a Boolean algebra `B` given by Heyting implication $a \cdot b = a \Rightarrow b$
and set difference $b \diamond a = b \setminus a$ (`invAct a b = b \ a`). -/
@[instance_reducible]
def boolImpDiffWeakRack (B : Type*) [BooleanAlgebra B] : WeakRack B where
  act a b := a ⇨ b
  self_distrib := by
    intro x y z
    simp only [himp_eq, compl_sup, compl_compl]
    calc
      z ⊔ yᶜ ⊔ xᶜ = z ⊔ (xᶜ ⊔ yᶜ) := by rw [sup_assoc, sup_comm yᶜ xᶜ]
      _ = z ⊔ ((xᶜ ⊔ x) ⊓ (xᶜ ⊔ yᶜ)) := by rw [compl_sup_eq_top, top_inf_eq]
      _ = z ⊔ xᶜ ⊔ yᶜ ⊓ x := by rw [← sup_inf_left, ← sup_assoc, inf_comm yᶜ x]
  invAct a b := b \ a
  invAct_act_comm x y := by
    simp only [himp_eq, sdiff_eq]
    rw [inf_of_le_right le_sup_right, inf_comm y xᶜ, sup_comm, sup_inf_self]
  self_distrib_inv := by
    intro x y z
    simp only [sdiff_eq, compl_inf, compl_compl]
    calc
      z ⊓ yᶜ ⊓ xᶜ = z ⊓ (xᶜ ⊓ yᶜ) := by rw [inf_assoc, inf_comm yᶜ xᶜ]
      _ = z ⊓ ((xᶜ ⊓ x) ⊔ (xᶜ ⊓ yᶜ)) := by rw [compl_inf_eq_bot, bot_sup_eq]
      _ = z ⊓ xᶜ ⊓ (yᶜ ⊔ x) := by rw [← inf_sup_left, ← inf_assoc, sup_comm yᶜ x]

/-- Evaluation of the shelf action on `boolImpDiffWeakRack`. -/
@[simp]
theorem boolImpDiffWeakRack_act {B : Type*} [BooleanAlgebra B] (a b : B) :
    @Shelf.act B (boolImpDiffWeakRack B).toShelf a b = a ⇨ b := by
  unfold boolImpDiffWeakRack; rfl

/-- Evaluation of the inverse operation on `boolImpDiffWeakRack`. -/
@[simp]
theorem boolImpDiffWeakRack_invAct {B : Type*} [BooleanAlgebra B] (a b : B) :
    @WeakRack.invAct B (boolImpDiffWeakRack B) a b = b \ a := by
  unfold boolImpDiffWeakRack; rfl

/-- Weak rack on a Boolean algebra `B` given by supremum $a \cdot b = a \sqcup b$ and infimum
$b \diamond a = b \sqcap a$ (`invAct a b = b ⊓ a`). -/
@[instance_reducible]
def boolSupInfWeakRack (B : Type*) [BooleanAlgebra B] : WeakRack B where
  act a b := a ⊔ b
  self_distrib := by
    intro x y z
    ac_rfl
  invAct a b := b ⊓ a
  invAct_act_comm x y := by
    rw [inf_comm (x ⊔ y) x, inf_sup_self, inf_comm y x, sup_inf_self]
  self_distrib_inv := by
    intro x y z
    ac_rfl

/-- Evaluation of the shelf action on `boolSupInfWeakRack`. -/
@[simp]
theorem boolSupInfWeakRack_act {B : Type*} [BooleanAlgebra B] (a b : B) :
    @Shelf.act B (boolSupInfWeakRack B).toShelf a b = a ⊔ b := by
  unfold boolSupInfWeakRack; rfl

/-- Evaluation of the inverse operation on `boolSupInfWeakRack`. -/
@[simp]
theorem boolSupInfWeakRack_invAct {B : Type*} [BooleanAlgebra B] (a b : B) :
    @WeakRack.invAct B (boolSupInfWeakRack B) a b = b ⊓ a := by
  unfold boolSupInfWeakRack; rfl

section WeakRackTrig

variable {S : Type*} [WeakRack S]

/-- Weak-rack cosine of $\Pi = e \triangleleft O$ equals
$U = e \triangleleft (e \triangleleft O)$. -/
theorem weakRackCos_pi (e O : S) : weakRackCos e (rackPi e O) = rackU e O := by
  rw [weakRackCos_apply, rackPi_def, rackU_def]

/-- Weak-rack cosine is a shelf endomorphism:
$\cos(x \triangleleft y) = \cos x \triangleleft \cos y$. -/
theorem weakRackCos_act (e x y : S) :
    weakRackCos e (x ◃ y) = weakRackCos e x ◃ weakRackCos e y := by
  simp only [weakRackCos_apply]
  exact Shelf.self_distrib

/-- Weak-rack sine preserves the dual operation:
$\sin(x \diamond y) = \sin x \diamond \sin y$. -/
theorem weakRackSin_invAct (e x y : S) :
    weakRackSin e (WeakRack.invAct y x) =
      WeakRack.invAct (weakRackSin e y) (weakRackSin e x) := by
  simp only [weakRackSin_apply]
  exact WeakRack.self_distrib_inv

/-- Fundamental weak-rack trigonometric commutation $\sin(\cos x) = \cos(\sin x)$. -/
theorem weakRackSin_weakRackCos (e x : S) :
    weakRackSin e (weakRackCos e x) = weakRackCos e (weakRackSin e x) := by
  simp only [weakRackSin_apply, weakRackCos_apply]
  exact WeakRack.invAct_act_comm e x

end WeakRackTrig

/-- Counterexample showing $\sin \Pi = O$ can fail in a weak rack (realized on `Bool` with
`⊔`/`⊓`). -/
theorem exists_not_weakRackSin_pi :
    ∃ (S : Type) (inst : WeakRack S) (e O : S),
      @weakRackSin S inst e (@rackPi S inst.toShelf e O) ≠ O := by
  refine ⟨Bool, boolSupInfWeakRack Bool, false, true, ?_⟩
  simp only [weakRackSin_apply, rackPi_def, boolSupInfWeakRack_act, boolSupInfWeakRack_invAct]
  decide

/-- Counterexample showing $\cos(x \diamond y) = \cos x \diamond \cos y$ can fail in a weak rack
(realized on `Bool` with `⇨`/`\`). -/
theorem exists_not_weakRackCos_invAct :
    ∃ (S : Type) (inst : WeakRack S) (e x y : S),
      @weakRackCos S inst e (@WeakRack.invAct S inst y x) ≠
        @WeakRack.invAct S inst (@weakRackCos S inst e y) (@weakRackCos S inst e x) := by
  refine ⟨Bool, boolImpDiffWeakRack Bool, false, true, true, ?_⟩
  simp only [weakRackCos_apply, boolImpDiffWeakRack_act, boolImpDiffWeakRack_invAct]
  decide

/-- Counterexample showing $\sin(x \triangleleft y) = \sin x \triangleleft \sin y$ can fail in a
weak rack (realized on `Bool` with `⇨`/`\`). -/
theorem exists_not_weakRackSin_act :
    ∃ (S : Type) (inst : WeakRack S) (e x y : S),
      @weakRackSin S inst e (@Shelf.act S inst.toShelf x y) ≠
        @Shelf.act S inst.toShelf (@weakRackSin S inst e x) (@weakRackSin S inst e y) := by
  refine ⟨Bool, boolImpDiffWeakRack Bool, true, true, true, ?_⟩
  simp only [weakRackSin_apply, boolImpDiffWeakRack_act, boolImpDiffWeakRack_invAct]
  decide

/-! ### Section 4.3: Dual Rack, Product Racks, Euler Formulas, and QYBE -/

/-- Mathlib's opposite rack `Rack.oppositeRack` on `Sᵐᵒᵖ` realizes the dual rack with operations
$a * b = b \diamond a = a \triangleleft^{-1} b$ and
$a \triangleleft^{-1}_{\mathrm{op}} b = a \triangleleft b$. -/
theorem dualRack_eq_oppositeRack {S : Type*} [Rack S] (a b : S) :
    MulOpposite.op a ◃ MulOpposite.op b = MulOpposite.op (a ◃⁻¹ b) ∧
      MulOpposite.op a ◃⁻¹ MulOpposite.op b = MulOpposite.op (a ◃ b) :=
  ⟨Rack.op_act_op_eq, Rack.op_invAct_op_eq⟩

/-- The projection rack on `S` with $a \triangleleft b = b$ and $a \triangleleft^{-1} b = b$. -/
@[instance_reducible]
def projRack (S : Type*) : Rack S where
  act _ b := b
  self_distrib := rfl
  invAct _ b := b
  left_inv _ _ := rfl
  right_inv _ _ := rfl

/-- Evaluation of the shelf action on `projRack`. -/
@[simp]
theorem projRack_act {S : Type*} (a b : S) :
    @Shelf.act S (projRack S).toShelf a b = b := by
  unfold projRack; rfl

/-- Evaluation of the inverse rack action on `projRack`. -/
@[simp]
theorem projRack_invAct {S : Type*} (a b : S) :
    @Rack.invAct S (projRack S) a b = b := by
  unfold projRack; rfl

/-- The projection rack is self-dual: its main operation coincides with its dual operation. -/
theorem projRack_self_dual {S : Type*} (a b : S) :
    @Rack.invAct S (projRack S) a b = @Shelf.act S (projRack S).toShelf a b ∧
      @Shelf.act S (projRack S).toShelf b a = @Rack.invAct S (projRack S) b a := by
  simp only [projRack_act, projRack_invAct, and_self]

/-- Product-with-dual rack structure on `S × S` with main operation `□ = prodDualAct`,
$(x, y) \square (u, v) = (x \triangleleft u, y \triangleleft^{-1} v)$, and inverse operation
$(x, y) \triangleleft^{-1}_{\square} (u, v) = (x \triangleleft^{-1} u, y \triangleleft v)$. -/
@[instance_reducible]
def prodDualRack (S : Type*) [Rack S] : Rack (S × S) where
  act := prodDualAct
  self_distrib := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩
    simp only [prodDualAct_apply, Prod.mk.injEq]
    exact ⟨Shelf.self_distrib, Rack.self_distrib_inv⟩
  invAct p q := (p.1 ◃⁻¹ q.1, p.2 ◃ q.2)
  left_inv := by
    rintro ⟨x, y⟩ ⟨u, v⟩
    simp only [prodDualAct_apply, Rack.invAct_act_eq, Rack.act_invAct_eq]
  right_inv := by
    rintro ⟨x, y⟩ ⟨u, v⟩
    simp only [prodDualAct_apply, Rack.act_invAct_eq, Rack.invAct_act_eq]

/-- Evaluation of the shelf action on `prodDualRack`. -/
@[simp]
theorem prodDualRack_act {S : Type*} [Rack S] (p q : S × S) :
    @Shelf.act (S × S) (prodDualRack S).toShelf p q = prodDualAct p q := by
  unfold prodDualRack; rfl

/-- Evaluation of the inverse rack action on `prodDualRack`. -/
@[simp]
theorem prodDualRack_invAct {S : Type*} [Rack S] (p q : S × S) :
    @Rack.invAct (S × S) (prodDualRack S) p q = (p.1 ◃⁻¹ q.1, p.2 ◃ q.2) := by
  unfold prodDualRack; rfl

/-- The rack exponential map $\exp_a : S \times S \to S \times S$ is a shelf endomorphism for
the product-with-dual rack `prodDualRack`. -/
theorem rackExp_prodDualAct {S : Type*} [Rack S] (a : S) (p q : S × S) :
    rackExp a (prodDualAct p q) = prodDualAct (rackExp a p) (rackExp a q) := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [prodDualAct_apply, rackExp_apply, Prod.mk.injEq]
  exact ⟨Shelf.self_distrib, Rack.self_distrib_inv⟩

/-- Weak-rack analogue: `weakRackExp a` preserves the product-with-dual operation
`((x, y), (u, v)) ↦ (x ◃ u, WeakRack.invAct y v)`. -/
theorem weakRackExp_prodDualAct {S : Type*} [WeakRack S] (a : S) (x y u v : S) :
    weakRackExp a (x ◃ u, WeakRack.invAct y v) =
      ((weakRackExp a (x, y)).1 ◃ (weakRackExp a (u, v)).1,
       WeakRack.invAct (weakRackExp a (x, y)).2 (weakRackExp a (u, v)).2) := by
  simp only [weakRackExp_apply, Prod.mk.injEq]
  exact ⟨Shelf.self_distrib, WeakRack.self_distrib_inv⟩

/-- Componentwise product rack structure on `S × S` with $(x, y) \triangleleft (u, v) =
(x \triangleleft u, y \triangleleft v)$. -/
@[instance_reducible]
def prodComponentRack (S : Type*) [Rack S] : Rack (S × S) where
  act p q := (p.1 ◃ q.1, p.2 ◃ q.2)
  self_distrib := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩
    simp only [Prod.mk.injEq]
    exact ⟨Shelf.self_distrib, Shelf.self_distrib⟩
  invAct p q := (p.1 ◃⁻¹ q.1, p.2 ◃⁻¹ q.2)
  left_inv := by
    rintro ⟨x, y⟩ ⟨u, v⟩
    simp only [Rack.invAct_act_eq]
  right_inv := by
    rintro ⟨x, y⟩ ⟨u, v⟩
    simp only [Rack.act_invAct_eq]

/-- Evaluation of the shelf action on `prodComponentRack`. -/
@[simp]
theorem prodComponentRack_act {S : Type*} [Rack S] (p q : S × S) :
    @Shelf.act (S × S) (prodComponentRack S).toShelf p q = (p.1 ◃ q.1, p.2 ◃ q.2) := by
  unfold prodComponentRack; rfl

/-- Evaluation of the inverse rack action on `prodComponentRack`. -/
@[simp]
theorem prodComponentRack_invAct {S : Type*} [Rack S] (p q : S × S) :
    @Rack.invAct (S × S) (prodComponentRack S) p q = (p.1 ◃⁻¹ q.1, p.2 ◃⁻¹ q.2) := by
  unfold prodComponentRack; rfl

attribute [local instance] prodComponentRack

/-- The diagonal map $\Delta : S \to S \times S$, $x \mapsto (x, x)$, as a shelf/rack
homomorphism into `S × S` equipped with `prodComponentRack S`. -/
def diagShelfHom (S : Type*) [Rack S] : S →◃ S × S where
  toFun := diagMap
  map_act' := by
    intro x y
    simp only [diagMap_apply, prodComponentRack_act]

/-- Evaluation of `diagShelfHom` agrees with `diagMap`. -/
@[simp]
theorem diagShelfHom_apply {S : Type*} [Rack S] (x : S) :
    diagShelfHom S x = diagMap x := by
  unfold diagShelfHom; rfl

/-- Pointwise Euler formula in a rack: $\exp_e(x, x) = (\cos_e x, \sin_e x)$. -/
theorem euler_formula_rack_apply {S : Type*} [Rack S] (e x : S) :
    rackExp e (x, x) = (rackCos e x, rackSin e x) := by
  rw [rackExp_apply, rackCos_apply, rackSin_apply]

/-- Functional Euler formula in a rack:
$\exp_e \circ \Delta = (\cos_e \times \sin_e) \circ \Delta$. -/
theorem euler_formula_rack {S : Type*} [Rack S] (e : S) :
    rackExp e ∘ diagMap = Prod.map (rackCos e) (rackSin e) ∘ diagMap := by
  funext x
  simp only [Function.comp_apply, diagMap_apply, Prod.map_apply, euler_formula_rack_apply]

/-- Euler identity in a rack: $\exp_e(\Delta(\Pi)) = (U, O)$. -/
theorem euler_identity_rack {S : Type*} [Rack S] (e O : S) :
    rackExp e (diagMap (rackPi e O)) = (rackU e O, O) := by
  rw [diagMap_apply, euler_formula_rack_apply, rackCos_pi, rackSin_pi]

/-- Functional Euler formula in a weak rack:
$\exp_e \circ \Delta = (\cos_e \times \sin_e) \circ \Delta$. -/
theorem euler_formula_weakRack {S : Type*} [WeakRack S] (e : S) :
    weakRackExp e ∘ diagMap = Prod.map (weakRackCos e) (weakRackSin e) ∘ diagMap := by
  funext x
  simp only [Function.comp_apply, diagMap_apply, Prod.map_apply,
    weakRackExp_apply, weakRackCos_apply, weakRackSin_apply]

/-- Euler identity in a weak rack: $\exp_e(\Delta(\Pi)) = (U, \sin_e \Pi)$. -/
theorem euler_identity_weakRack {S : Type*} [WeakRack S] (e O : S) :
    weakRackExp e (diagMap (rackPi e O)) = (rackU e O, weakRackSin e (rackPi e O)) := by
  rw [diagMap_apply, weakRackExp_apply, rackPi_def, rackU_def, weakRackSin_apply]

/-- Hyperbolic Euler decomposition $\exp_e = \cosh_e \circ \sinh_e$ in a rack. -/
theorem rackExp_eq_cosh_comp_sinh {S : Type*} [Rack S] (e : S) :
    rackExp e = rackCosh e ∘ rackSinh e := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, rackExp_apply, rackCosh_apply, rackSinh_apply]

/-- Hyperbolic Euler decomposition $\exp_e = \sinh_e \circ \cosh_e$ in a rack. -/
theorem rackExp_eq_sinh_comp_cosh {S : Type*} [Rack S] (e : S) :
    rackExp e = rackSinh e ∘ rackCosh e := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, rackExp_apply, rackCosh_apply, rackSinh_apply]

/-- Hyperbolic Euler decomposition $\exp_e = \cosh_e \circ \sinh_e$ in a weak rack. -/
theorem weakRackExp_eq_cosh_comp_sinh {S : Type*} [WeakRack S] (e : S) :
    weakRackExp e = weakRackCosh e ∘ weakRackSinh e := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, weakRackExp_apply, weakRackCosh_apply, weakRackSinh_apply]

/-- Hyperbolic Euler decomposition $\exp_e = \sinh_e \circ \cosh_e$ in a weak rack. -/
theorem weakRackExp_eq_sinh_comp_cosh {S : Type*} [WeakRack S] (e : S) :
    weakRackExp e = weakRackSinh e ∘ weakRackCosh e := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, weakRackExp_apply, weakRackCosh_apply, weakRackSinh_apply]

private lemma isSetTheoreticQYBE_prodMap {X : Type*} {f g : X → X}
    (hcomm : ∀ y : X, g (f y) = f (g y)) :
    IsSetTheoreticQYBE (Prod.map f g) := by
  rw [isSetTheoreticQYBE_def]
  funext ⟨x, y, z⟩
  simp only [Function.comp_apply, qybe12_apply, qybe13_apply, qybe23_apply, Prod.map_apply, hcomm]

/-- The weak-rack exponential map $\exp_e$ satisfies the set-theoretic Quantum Yang--Baxter
equation. -/
theorem isSetTheoreticQYBE_weakRackExp {S : Type*} [WeakRack S] (e : S) :
    IsSetTheoreticQYBE (weakRackExp e) := by
  have h : weakRackExp e = Prod.map (e ◃ ·) (WeakRack.invAct e) := by
    funext ⟨x, y⟩
    simp only [weakRackExp_apply, Prod.map_apply]
  rw [h]
  exact isSetTheoreticQYBE_prodMap (WeakRack.invAct_act_comm e)

/-- The weak-rack hyperbolic cosine map $\cosh_e$ satisfies the set-theoretic Quantum Yang--Baxter
equation. -/
theorem isSetTheoreticQYBE_weakRackCosh {S : Type*} [WeakRack S] (e : S) :
    IsSetTheoreticQYBE (weakRackCosh e) := by
  have h : weakRackCosh e = Prod.map (e ◃ ·) id := by
    funext ⟨x, y⟩
    simp only [weakRackCosh_apply, Prod.map_apply, id_eq]
  rw [h]
  exact isSetTheoreticQYBE_prodMap (fun _ ↦ rfl)

/-- The weak-rack hyperbolic sine map $\sinh_e$ satisfies the set-theoretic Quantum Yang--Baxter
equation. -/
theorem isSetTheoreticQYBE_weakRackSinh {S : Type*} [WeakRack S] (e : S) :
    IsSetTheoreticQYBE (weakRackSinh e) := by
  have h : weakRackSinh e = Prod.map id (WeakRack.invAct e) := by
    funext ⟨x, y⟩
    simp only [weakRackSinh_apply, Prod.map_apply, id_eq]
  rw [h]
  exact isSetTheoreticQYBE_prodMap (fun _ ↦ rfl)

/-- The rack exponential map $\exp_e$ satisfies the set-theoretic Quantum Yang--Baxter
equation. -/
theorem isSetTheoreticQYBE_rackExp {S : Type*} [Rack S] (e : S) :
    IsSetTheoreticQYBE (rackExp e) := by
  have h : rackExp e = Prod.map (e ◃ ·) (e ◃⁻¹ ·) := by
    funext ⟨x, y⟩
    simp only [rackExp_apply, Prod.map_apply]
  rw [h]
  exact isSetTheoreticQYBE_prodMap (fun y ↦ by rw [Rack.invAct_act_eq, Rack.act_invAct_eq])

/-- The rack hyperbolic cosine map $\cosh_e$ satisfies the set-theoretic Quantum Yang--Baxter
equation. -/
theorem isSetTheoreticQYBE_rackCosh {S : Type*} [Rack S] (e : S) :
    IsSetTheoreticQYBE (rackCosh e) := by
  have h : rackCosh e = Prod.map (e ◃ ·) id := by
    funext ⟨x, y⟩
    simp only [rackCosh_apply, Prod.map_apply, id_eq]
  rw [h]
  exact isSetTheoreticQYBE_prodMap (fun _ ↦ rfl)

/-- The rack hyperbolic sine map $\sinh_e$ satisfies the set-theoretic Quantum Yang--Baxter
equation. -/
theorem isSetTheoreticQYBE_rackSinh {S : Type*} [Rack S] (e : S) :
    IsSetTheoreticQYBE (rackSinh e) := by
  have h : rackSinh e = Prod.map id (e ◃⁻¹ ·) := by
    funext ⟨x, y⟩
    simp only [rackSinh_apply, Prod.map_apply, id_eq]
  rw [h]
  exact isSetTheoreticQYBE_prodMap (fun _ ↦ rfl)

end Papers.arxiv_2609_18224
