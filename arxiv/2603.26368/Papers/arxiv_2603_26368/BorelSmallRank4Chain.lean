module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.BorelSmallRank4
import Mathlib.Data.Fin.VecNotation
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Chain Functor Morphing Classification for $B_4(\mathbb{F}_q)$ (`n = 4`)

Complete formalization of the chain functor case $F_{0,1} \oplus F_{1,2} \oplus F_{2,3}$ in
Section 5.2 (`n = 4`, lines 796–797) of Ehud Meir, *The Image of Functor Morphing*
(`arXiv:2603.26368v1`) under standard Lean axioms:
1. `chain4Left`, `chain4Right`, `chain4_le`, and `n4_chain_no_singletons`: interval endpoints for
   `F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3}` in `Fin 4` and impossibility of singleton extensions.
2. `Chain4Aut` and `n4_chain_autMulEquiv`: explicit 5-parameter description of
   `Aut (F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3})`, together with `n4_chain_isFunctorMorphing_iff`.
3. **Line 797 (Clifford theory for `n = 4`)**:
   `n4_chain_simple_equiv` (`Irr^{M,fm}(Aut(F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3})) ≃ Irr(Fqˣ)`).

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 796–797).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe u v

/-! ### The chain functor `F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3}` and Clifford theory (`n = 4`) -/

section Rank4Chain

/-- Left endpoints of `F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3}` in `Fin 4`. -/
def chain4Left : Fin 3 → Fin 4 := ![0, 1, 2]

/-- Right endpoints of `F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3}` in `Fin 4`. -/
def chain4Right : Fin 3 → Fin 4 := ![1, 2, 3]

/-- Order condition `chain4Left t ≤ chain4Right t`. -/
lemma chain4_le : ∀ t : Fin 3, chain4Left t ≤ chain4Right t := fun t ↦ by
  fin_cases t <;> decide

/-- No singleton summands can be added to `F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3}` in `Fin 4`. -/
theorem n4_chain_no_singletons :
    IsEmpty { s : Fin 4 // s ∉ Set.range chain4Left ∧ s ∉ Set.range chain4Right } :=
  ⟨fun ⟨s, hs0, hs1⟩ ↦ by
    fin_cases s
    · exact hs0 ⟨0, rfl⟩
    · exact hs0 ⟨1, rfl⟩
    · exact hs0 ⟨2, rfl⟩
    · exact hs1 ⟨2, rfl⟩⟩

/-- Explicit 5-parameter group isomorphic to `Aut (F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3})`, encoding
diagonal scalars `a, b, c ∈ Fqˣ` and off-diagonal steps `x ∈ Hom(F_{0,1}, F_{1,2})`,
`y ∈ Hom(F_{1,2}, F_{2,3})` with vanishing composition `F_{0,1} → F_{1,2} → F_{2,3}`. -/
@[ext]
structure Chain4Aut (Fq : Type u) [Field Fq] : Type u where
  /-- Diagonal scalar on `F_{0,1}`. -/
  a : Fqˣ
  /-- Diagonal scalar on `F_{1,2}`. -/
  b : Fqˣ
  /-- Diagonal scalar on `F_{2,3}`. -/
  c : Fqˣ
  /-- Off-diagonal entry `F_{0,1} ⟶ F_{1,2}`. -/
  x : Fq
  /-- Off-diagonal entry `F_{1,2} ⟶ F_{2,3}`. -/
  y : Fq

instance instGroupChain4Aut (Fq : Type u) [Field Fq] : Group (Chain4Aut Fq) where
  one := ⟨1, 1, 1, 0, 0⟩
  mul g₁ g₂ :=
    ⟨g₁.a * g₂.a, g₁.b * g₂.b, g₁.c * g₂.c,
      g₁.b.1 * g₂.x + g₁.x * g₂.a.1, g₁.c.1 * g₂.y + g₁.y * g₂.b.1⟩
  inv g := ⟨g.a⁻¹, g.b⁻¹, g.c⁻¹, -(g.b⁻¹.1 * g.x * g.a⁻¹.1), -(g.c⁻¹.1 * g.y * g.b⁻¹.1)⟩
  mul_assoc g₁ g₂ g₃ := by
    refine Chain4Aut.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _) ?_ ?_
    · change (g₁.b * g₂.b).1 * g₃.x + (g₁.b.1 * g₂.x + g₁.x * g₂.a.1) * g₃.a.1 =
        g₁.b.1 * (g₂.b.1 * g₃.x + g₂.x * g₃.a.1) + g₁.x * (g₂.a * g₃.a).1
      simp only [Units.val_mul]; ring
    · change (g₁.c * g₂.c).1 * g₃.y + (g₁.c.1 * g₂.y + g₁.y * g₂.b.1) * g₃.b.1 =
        g₁.c.1 * (g₂.c.1 * g₃.y + g₂.y * g₃.b.1) + g₁.y * (g₂.b * g₃.b).1
      simp only [Units.val_mul]; ring
  one_mul g := by
    refine Chain4Aut.ext (one_mul _) (one_mul _) (one_mul _) ?_ ?_
    · change (1 : Fqˣ).1 * g.x + (0 : Fq) * g.a.1 = g.x; simp
    · change (1 : Fqˣ).1 * g.y + (0 : Fq) * g.b.1 = g.y; simp
  mul_one g := by
    refine Chain4Aut.ext (mul_one _) (mul_one _) (mul_one _) ?_ ?_
    · change g.b.1 * (0 : Fq) + g.x * (1 : Fqˣ).1 = g.x; simp
    · change g.c.1 * (0 : Fq) + g.y * (1 : Fqˣ).1 = g.y; simp
  inv_mul_cancel g := by
    refine Chain4Aut.ext (inv_mul_cancel _) (inv_mul_cancel _) (inv_mul_cancel _) ?_ ?_
    · change g.b⁻¹.1 * g.x + -(g.b⁻¹.1 * g.x * g.a⁻¹.1) * g.a.1 = 0
      simp only [Units.val_inv_eq_inv_val]; field_simp [g.a.ne_zero, g.b.ne_zero]; ring
    · change g.c⁻¹.1 * g.y + -(g.c⁻¹.1 * g.y * g.b⁻¹.1) * g.b.1 = 0
      simp only [Units.val_inv_eq_inv_val]; field_simp [g.b.ne_zero, g.c.ne_zero]; ring

instance instFiniteChain4Aut (Fq : Type u) [Field Fq] [Finite Fq] : Finite (Chain4Aut Fq) :=
  Finite.of_injective (fun g : Chain4Aut Fq ↦ (g.a, g.b, g.c, g.x, g.y)) fun g₁ g₂ h ↦ by
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨ha, hb, hc, hx, hy⟩
    exact Chain4Aut.ext ha hb hc hx hy

@[simp] lemma chain4Aut_one_a {Fq : Type u} [Field Fq] : (1 : Chain4Aut Fq).a = 1 := rfl
@[simp] lemma chain4Aut_one_b {Fq : Type u} [Field Fq] : (1 : Chain4Aut Fq).b = 1 := rfl
@[simp] lemma chain4Aut_one_c {Fq : Type u} [Field Fq] : (1 : Chain4Aut Fq).c = 1 := rfl
@[simp] lemma chain4Aut_one_x {Fq : Type u} [Field Fq] : (1 : Chain4Aut Fq).x = 0 := rfl
@[simp] lemma chain4Aut_one_y {Fq : Type u} [Field Fq] : (1 : Chain4Aut Fq).y = 0 := rfl
@[simp] lemma chain4Aut_mul_a {Fq : Type u} [Field Fq] (g₁ g₂ : Chain4Aut Fq) :
    (g₁ * g₂).a = g₁.a * g₂.a := rfl
@[simp] lemma chain4Aut_mul_b {Fq : Type u} [Field Fq] (g₁ g₂ : Chain4Aut Fq) :
    (g₁ * g₂).b = g₁.b * g₂.b := rfl
@[simp] lemma chain4Aut_mul_c {Fq : Type u} [Field Fq] (g₁ g₂ : Chain4Aut Fq) :
    (g₁ * g₂).c = g₁.c * g₂.c := rfl
@[simp] lemma chain4Aut_mul_x {Fq : Type u} [Field Fq] (g₁ g₂ : Chain4Aut Fq) :
    (g₁ * g₂).x = g₁.b.1 * g₂.x + g₁.x * g₂.a.1 := rfl
@[simp] lemma chain4Aut_mul_y {Fq : Type u} [Field Fq] (g₁ g₂ : Chain4Aut Fq) :
    (g₁ * g₂).y = g₁.c.1 * g₂.y + g₁.y * g₂.b.1 := rfl
@[simp] lemma chain4Aut_inv_a {Fq : Type u} [Field Fq] (g : Chain4Aut Fq) :
    g⁻¹.a = g.a⁻¹ := rfl
@[simp] lemma chain4Aut_inv_b {Fq : Type u} [Field Fq] (g : Chain4Aut Fq) :
    g⁻¹.b = g.b⁻¹ := rfl
@[simp] lemma chain4Aut_inv_c {Fq : Type u} [Field Fq] (g : Chain4Aut Fq) :
    g⁻¹.c = g.c⁻¹ := rfl
@[simp] lemma chain4Aut_inv_x {Fq : Type u} [Field Fq] (g : Chain4Aut Fq) :
    g⁻¹.x = -(g.b⁻¹.1 * g.x * g.a⁻¹.1) := rfl
@[simp] lemma chain4Aut_inv_y {Fq : Type u} [Field Fq] (g : Chain4Aut Fq) :
    g⁻¹.y = -(g.c⁻¹.1 * g.y * g.b⁻¹.1) := rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma chain4_h00 : chain4Left 0 ≤ chain4Left 0 ∧ chain4Left 0 ≤ chain4Right 0 ∧
    chain4Right 0 ≤ chain4Right 0 := ⟨le_rfl, chain4_le 0, le_rfl⟩

private lemma chain4_h11 : chain4Left 1 ≤ chain4Left 1 ∧ chain4Left 1 ≤ chain4Right 1 ∧
    chain4Right 1 ≤ chain4Right 1 := ⟨le_rfl, chain4_le 1, le_rfl⟩

private lemma chain4_h22 : chain4Left 2 ≤ chain4Left 2 ∧ chain4Left 2 ≤ chain4Right 2 ∧
    chain4Right 2 ≤ chain4Right 2 := ⟨le_rfl, chain4_le 2, le_rfl⟩

private lemma chain4_h01 : chain4Left 0 ≤ chain4Left 1 ∧ chain4Left 1 ≤ chain4Right 0 ∧
    chain4Right 0 ≤ chain4Right 1 := by decide

private lemma chain4_h12 : chain4Left 1 ≤ chain4Left 2 ∧ chain4Left 2 ≤ chain4Right 1 ∧
    chain4Right 1 ≤ chain4Right 2 := by decide

private noncomputable def chain4MkHom {Fq : Type u} [Field Fq] [Finite Fq]
    (a b c x y : Fq) :
    intervalBiprod Fq 4 chain4Left chain4Right chain4_le ⟶
      intervalBiprod Fq 4 chain4Left chain4Right chain4_le :=
  biprodElem (i := 0) (j := 0) chain4_h00 a +
    biprodElem (i := 1) (j := 1) chain4_h11 b +
    biprodElem (i := 2) (j := 2) chain4_h22 c +
    biprodElem (i := 0) (j := 1) chain4_h01 x +
    biprodElem (i := 1) (j := 2) chain4_h12 y

private lemma chain4_hom_zero_of_not {Fq : Type u} [Field Fq] [Finite Fq]
    (i j : Fin 3) (hnot : ¬ (chain4Left i ≤ chain4Left j ∧ chain4Left j ≤ chain4Right i ∧
      chain4Right i ≤ chain4Right j))
    (η : intervalBiprod Fq 4 chain4Left chain4Right chain4_le ⟶
      intervalBiprod Fq 4 chain4Left chain4Right chain4_le) :
    intervalBiprodι Fq chain4Left chain4Right chain4_le i ≫ η ≫
      intervalBiprodπ Fq chain4Left chain4Right chain4_le j = 0 :=
  @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq 4 (chain4_le i) (chain4_le j) hnot) _ 0

private lemma chain4MkHom_comp {Fq : Type u} [Field Fq] [Finite Fq]
    (a₁ b₁ c₁ x₁ y₁ a₂ b₂ c₂ x₂ y₂ : Fq) :
    chain4MkHom (Fq := Fq) a₂ b₂ c₂ x₂ y₂ ≫ chain4MkHom a₁ b₁ c₁ x₁ y₁ =
      chain4MkHom (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) (b₁ * x₂ + x₁ * a₂) (c₁ * y₂ + y₁ * b₂) := by
  have hnot02 : ¬ (chain4Left 0 ≤ chain4Left 2 ∧ chain4Left 2 ≤ chain4Right 0 ∧
      chain4Right 0 ≤ chain4Right 2) := by decide
  have r0 : biprodElem (Fq := Fq) (hab := chain4_le) chain4_h00 a₂ ≫
        chain4MkHom a₁ b₁ c₁ x₁ y₁ =
      biprodElem chain4_h00 (a₁ * a₂) + biprodElem chain4_h01 (x₁ * a₂) := by
    dsimp only [chain4MkHom]
    simp only [Preadditive.comp_add]
    rw [biprodElem_comp_eq chain4_h00 chain4_h00 chain4_h00,
      biprodElem_comp_of_ne chain4_h00 chain4_h11 (by decide),
      biprodElem_comp_of_ne chain4_h00 chain4_h22 (by decide),
      biprodElem_comp_eq chain4_h00 chain4_h01 chain4_h01,
      biprodElem_comp_of_ne chain4_h00 chain4_h12 (by decide), add_zero, add_zero, add_zero,
      mul_comm a₂ a₁, mul_comm a₂ x₁]
  have r1 : biprodElem (Fq := Fq) (hab := chain4_le) chain4_h11 b₂ ≫
        chain4MkHom a₁ b₁ c₁ x₁ y₁ =
      biprodElem chain4_h11 (b₁ * b₂) + biprodElem chain4_h12 (y₁ * b₂) := by
    dsimp only [chain4MkHom]
    simp only [Preadditive.comp_add]
    rw [biprodElem_comp_of_ne chain4_h11 chain4_h00 (by decide),
      biprodElem_comp_eq chain4_h11 chain4_h11 chain4_h11,
      biprodElem_comp_of_ne chain4_h11 chain4_h22 (by decide),
      biprodElem_comp_of_ne chain4_h11 chain4_h01 (by decide),
      biprodElem_comp_eq chain4_h11 chain4_h12 chain4_h12, zero_add, add_zero, add_zero,
      mul_comm b₂ b₁, mul_comm b₂ y₁]
  have r2 : biprodElem (Fq := Fq) (hab := chain4_le) chain4_h22 c₂ ≫
        chain4MkHom a₁ b₁ c₁ x₁ y₁ =
      biprodElem chain4_h22 (c₁ * c₂) := by
    dsimp only [chain4MkHom]
    simp only [Preadditive.comp_add]
    rw [biprodElem_comp_of_ne chain4_h22 chain4_h00 (by decide),
      biprodElem_comp_of_ne chain4_h22 chain4_h11 (by decide),
      biprodElem_comp_eq chain4_h22 chain4_h22 chain4_h22,
      biprodElem_comp_of_ne chain4_h22 chain4_h01 (by decide),
      biprodElem_comp_of_ne chain4_h22 chain4_h12 (by decide), zero_add, zero_add, add_zero,
      add_zero, mul_comm c₂ c₁]
  have r01 : biprodElem (Fq := Fq) (hab := chain4_le) chain4_h01 x₂ ≫
        chain4MkHom a₁ b₁ c₁ x₁ y₁ = biprodElem chain4_h01 (b₁ * x₂) := by
    dsimp only [chain4MkHom]
    simp only [Preadditive.comp_add]
    rw [biprodElem_comp_of_ne chain4_h01 chain4_h00 (by decide),
      biprodElem_comp_eq chain4_h01 chain4_h11 chain4_h01,
      biprodElem_comp_of_ne chain4_h01 chain4_h22 (by decide),
      biprodElem_comp_of_ne chain4_h01 chain4_h01 (by decide),
      biprodElem_comp_zero_of_not chain4_h01 chain4_h12 hnot02,
      zero_add, add_zero, add_zero, add_zero, mul_comm x₂ b₁]
  have r12 : biprodElem (Fq := Fq) (hab := chain4_le) chain4_h12 y₂ ≫
        chain4MkHom a₁ b₁ c₁ x₁ y₁ = biprodElem chain4_h12 (c₁ * y₂) := by
    dsimp only [chain4MkHom]
    simp only [Preadditive.comp_add]
    rw [biprodElem_comp_of_ne chain4_h12 chain4_h00 (by decide),
      biprodElem_comp_of_ne chain4_h12 chain4_h11 (by decide),
      biprodElem_comp_eq chain4_h12 chain4_h22 chain4_h12,
      biprodElem_comp_of_ne chain4_h12 chain4_h01 (by decide),
      biprodElem_comp_of_ne chain4_h12 chain4_h12 (by decide),
      zero_add, zero_add, add_zero, add_zero, mul_comm y₂ c₁]
  conv_lhs => arg 1; dsimp only [chain4MkHom]
  simp only [Preadditive.add_comp]
  rw [r0, r1, r2, r01, r12]
  have hadd01 : biprodElem (Fq := Fq) (hab := chain4_le) chain4_h01 (b₁ * x₂) +
      biprodElem (Fq := Fq) (hab := chain4_le) chain4_h01 (x₁ * a₂) =
      biprodElem chain4_h01 (b₁ * x₂ + x₁ * a₂) :=
    (biprodElem_add chain4_h01 _ _).symm
  have hadd12 : biprodElem (Fq := Fq) (hab := chain4_le) chain4_h12 (c₁ * y₂) +
      biprodElem (Fq := Fq) (hab := chain4_le) chain4_h12 (y₁ * b₂) =
      biprodElem chain4_h12 (c₁ * y₂ + y₁ * b₂) :=
    (biprodElem_add chain4_h12 _ _).symm
  dsimp only [chain4MkHom]
  rw [← hadd01, ← hadd12]
  abel

private lemma chain4Scalar_mkHom {Fq : Type u} [Field Fq] [Finite Fq] (a b c x y : Fq) :
    biprodScalar (a := chain4Left) (b := chain4Right) (hab := chain4_le) (i := 0) (j := 0)
        chain4_h00 (chain4MkHom a b c x y) = a ∧
      biprodScalar (a := chain4Left) (b := chain4Right) (hab := chain4_le) (i := 1) (j := 1)
        chain4_h11 (chain4MkHom a b c x y) = b ∧
      biprodScalar (a := chain4Left) (b := chain4Right) (hab := chain4_le) (i := 2) (j := 2)
        chain4_h22 (chain4MkHom a b c x y) = c ∧
      biprodScalar (a := chain4Left) (b := chain4Right) (hab := chain4_le) (i := 0) (j := 1)
        chain4_h01 (chain4MkHom a b c x y) = x ∧
      biprodScalar (a := chain4Left) (b := chain4Right) (hab := chain4_le) (i := 1) (j := 2)
        chain4_h12 (chain4MkHom a b c x y) = y := by
  refine ⟨biprodScalar_intervalHom chain4_h00 ?_, biprodScalar_intervalHom chain4_h11 ?_,
    biprodScalar_intervalHom chain4_h22 ?_, biprodScalar_intervalHom chain4_h01 ?_,
    biprodScalar_intervalHom chain4_h12 ?_⟩ <;>
  · dsimp only [chain4MkHom]
    simp only [Preadditive.comp_add, Preadditive.add_comp]
    first
    | rw [ι_biprodElem_π_same chain4_h00, ι_biprodElem_π_ne_left chain4_h11 (by decide),
        ι_biprodElem_π_ne_left chain4_h22 (by decide),
        ι_biprodElem_π_ne_right chain4_h01 (by decide),
        ι_biprodElem_π_ne_left chain4_h12 (by decide), add_zero, add_zero, add_zero, add_zero]
    | rw [ι_biprodElem_π_ne_left chain4_h00 (by decide), ι_biprodElem_π_same chain4_h11,
        ι_biprodElem_π_ne_left chain4_h22 (by decide),
        ι_biprodElem_π_ne_left chain4_h01 (by decide),
        ι_biprodElem_π_ne_right chain4_h12 (by decide), zero_add, add_zero, add_zero, add_zero]
    | rw [ι_biprodElem_π_ne_left chain4_h00 (by decide),
        ι_biprodElem_π_ne_left chain4_h11 (by decide), ι_biprodElem_π_same chain4_h22,
        ι_biprodElem_π_ne_left chain4_h01 (by decide),
        ι_biprodElem_π_ne_left chain4_h12 (by decide), zero_add, zero_add, add_zero, add_zero]
    | rw [ι_biprodElem_π_ne_right chain4_h00 (by decide),
        ι_biprodElem_π_ne_left chain4_h11 (by decide),
        ι_biprodElem_π_ne_left chain4_h22 (by decide), ι_biprodElem_π_same chain4_h01,
        ι_biprodElem_π_ne_left chain4_h12 (by decide), zero_add, zero_add, zero_add, add_zero]
    | rw [ι_biprodElem_π_ne_left chain4_h00 (by decide),
        ι_biprodElem_π_ne_right chain4_h11 (by decide),
        ι_biprodElem_π_ne_left chain4_h22 (by decide),
        ι_biprodElem_π_ne_left chain4_h01 (by decide), ι_biprodElem_π_same chain4_h12,
        zero_add, zero_add, zero_add, zero_add]

private lemma chain4MkHom_eq_self {Fq : Type u} [Field Fq] [Finite Fq]
    (η : intervalBiprod Fq 4 chain4Left chain4Right chain4_le ⟶
      intervalBiprod Fq 4 chain4Left chain4Right chain4_le) :
    chain4MkHom (biprodScalar chain4_h00 η) (biprodScalar chain4_h11 η)
      (biprodScalar chain4_h22 η) (biprodScalar chain4_h01 η) (biprodScalar chain4_h12 η) =
      η := by
  apply intervalBiprod_hom_ext'; intro i
  apply intervalBiprod_hom_ext; intro j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · dsimp only [chain4MkHom]; simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [ι_biprodElem_π_same chain4_h00, ι_biprodElem_π_ne_left chain4_h11 (by decide),
      ι_biprodElem_π_ne_left chain4_h22 (by decide),
      ι_biprodElem_π_ne_right chain4_h01 (by decide),
      ι_biprodElem_π_ne_left chain4_h12 (by decide), add_zero, add_zero, add_zero, add_zero]
    exact intervalHom_eq_biprodScalar chain4_h00 η
  · dsimp only [chain4MkHom]; simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [ι_biprodElem_π_ne_right chain4_h00 (by decide),
      ι_biprodElem_π_ne_left chain4_h11 (by decide),
      ι_biprodElem_π_ne_left chain4_h22 (by decide), ι_biprodElem_π_same chain4_h01,
      ι_biprodElem_π_ne_left chain4_h12 (by decide), zero_add, zero_add, zero_add, add_zero]
    exact intervalHom_eq_biprodScalar chain4_h01 η
  · dsimp only [chain4MkHom]; simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [ι_biprodElem_π_ne_right chain4_h00 (by decide),
      ι_biprodElem_π_ne_left chain4_h11 (by decide),
      ι_biprodElem_π_ne_left chain4_h22 (by decide),
      ι_biprodElem_π_ne_right chain4_h01 (by decide),
      ι_biprodElem_π_ne_left chain4_h12 (by decide), add_zero, add_zero, add_zero, add_zero]
    exact (chain4_hom_zero_of_not 0 2 (by decide) η).symm
  · dsimp only [chain4MkHom]; simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [ι_biprodElem_π_ne_left chain4_h00 (by decide),
      ι_biprodElem_π_ne_right chain4_h11 (by decide),
      ι_biprodElem_π_ne_left chain4_h22 (by decide),
      ι_biprodElem_π_ne_left chain4_h01 (by decide),
      ι_biprodElem_π_ne_right chain4_h12 (by decide), add_zero, add_zero, add_zero, add_zero]
    exact (chain4_hom_zero_of_not 1 0 (by decide) η).symm
  · dsimp only [chain4MkHom]; simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [ι_biprodElem_π_ne_left chain4_h00 (by decide), ι_biprodElem_π_same chain4_h11,
      ι_biprodElem_π_ne_left chain4_h22 (by decide),
      ι_biprodElem_π_ne_left chain4_h01 (by decide),
      ι_biprodElem_π_ne_right chain4_h12 (by decide), zero_add, add_zero, add_zero, add_zero]
    exact intervalHom_eq_biprodScalar chain4_h11 η
  · dsimp only [chain4MkHom]; simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [ι_biprodElem_π_ne_left chain4_h00 (by decide),
      ι_biprodElem_π_ne_right chain4_h11 (by decide),
      ι_biprodElem_π_ne_left chain4_h22 (by decide),
      ι_biprodElem_π_ne_left chain4_h01 (by decide), ι_biprodElem_π_same chain4_h12,
      zero_add, zero_add, zero_add, zero_add]
    exact intervalHom_eq_biprodScalar chain4_h12 η
  · dsimp only [chain4MkHom]; simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [ι_biprodElem_π_ne_left chain4_h00 (by decide),
      ι_biprodElem_π_ne_left chain4_h11 (by decide),
      ι_biprodElem_π_ne_right chain4_h22 (by decide),
      ι_biprodElem_π_ne_left chain4_h01 (by decide),
      ι_biprodElem_π_ne_left chain4_h12 (by decide), add_zero, add_zero, add_zero, add_zero]
    exact (chain4_hom_zero_of_not 2 0 (by decide) η).symm
  · dsimp only [chain4MkHom]; simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [ι_biprodElem_π_ne_left chain4_h00 (by decide),
      ι_biprodElem_π_ne_left chain4_h11 (by decide),
      ι_biprodElem_π_ne_right chain4_h22 (by decide),
      ι_biprodElem_π_ne_left chain4_h01 (by decide),
      ι_biprodElem_π_ne_left chain4_h12 (by decide), add_zero, add_zero, add_zero, add_zero]
    exact (chain4_hom_zero_of_not 2 1 (by decide) η).symm
  · dsimp only [chain4MkHom]; simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [ι_biprodElem_π_ne_left chain4_h00 (by decide),
      ι_biprodElem_π_ne_left chain4_h11 (by decide), ι_biprodElem_π_same chain4_h22,
      ι_biprodElem_π_ne_left chain4_h01 (by decide),
      ι_biprodElem_π_ne_left chain4_h12 (by decide), zero_add, zero_add, add_zero, add_zero]
    exact intervalHom_eq_biprodScalar chain4_h22 η

private lemma chain4MkHom_one {Fq : Type u} [Field Fq] [Finite Fq] :
    chain4MkHom (Fq := Fq) 1 1 1 0 0 =
      𝟙 (intervalBiprod Fq 4 chain4Left chain4Right chain4_le) := by
  let F := intervalBiprod Fq 4 chain4Left chain4Right chain4_le
  have hd0 : biprodScalar chain4_h00 (𝟙 F) = 1 := biprodScalar_intervalHom chain4_h00 <| by
    rw [Category.id_comp, intervalBiprodι_π_self, intervalHom_one_self]
  have hd1 : biprodScalar chain4_h11 (𝟙 F) = 1 := biprodScalar_intervalHom chain4_h11 <| by
    rw [Category.id_comp, intervalBiprodι_π_self, intervalHom_one_self]
  have hd2 : biprodScalar chain4_h22 (𝟙 F) = 1 := biprodScalar_intervalHom chain4_h22 <| by
    rw [Category.id_comp, intervalBiprodι_π_self, intervalHom_one_self]
  have hx0 : biprodScalar chain4_h01 (𝟙 F) = 0 := biprodScalar_intervalHom chain4_h01 <| by
    rw [Category.id_comp, intervalBiprodι_π_ne Fq chain4Left chain4Right chain4_le
      (by decide : (0 : Fin 3) ≠ 1), intervalHom_zero]
  have hy0 : biprodScalar chain4_h12 (𝟙 F) = 0 := biprodScalar_intervalHom chain4_h12 <| by
    rw [Category.id_comp, intervalBiprodι_π_ne Fq chain4Left chain4Right chain4_le
      (by decide : (1 : Fin 3) ≠ 2), intervalHom_zero]
  nth_rw 1 [← hd0]
  nth_rw 1 [← hd1]
  rw [← hd2]
  nth_rw 1 [← hx0]
  rw [← hy0]
  exact chain4MkHom_eq_self (𝟙 F)

/-- Explicit 5-parameter group isomorphism `Aut (F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3}) ≃* Chain4Aut Fq`. -/
noncomputable def n4_chain_autMulEquiv (Fq : Type u) [Field Fq] [Finite Fq] :
    Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le) ≃* Chain4Aut Fq := by
  let F := intervalBiprod Fq 4 chain4Left chain4Right chain4_le
  let fa := biprodScalar (Fq := Fq) (a := chain4Left) (b := chain4Right) (hab := chain4_le)
    (i := 0) (j := 0) chain4_h00
  let fb := biprodScalar (Fq := Fq) (a := chain4Left) (b := chain4Right) (hab := chain4_le)
    (i := 1) (j := 1) chain4_h11
  let fc := biprodScalar (Fq := Fq) (a := chain4Left) (b := chain4Right) (hab := chain4_le)
    (i := 2) (j := 2) chain4_h22
  let fx := biprodScalar (Fq := Fq) (a := chain4Left) (b := chain4Right) (hab := chain4_le)
    (i := 0) (j := 1) chain4_h01
  let fy := biprodScalar (Fq := Fq) (a := chain4Left) (b := chain4Right) (hab := chain4_le)
    (i := 1) (j := 2) chain4_h12
  have hcomp_eq (η₁ η₂ : F ⟶ F) :
      fa (η₂ ≫ η₁) = fa η₁ * fa η₂ ∧ fb (η₂ ≫ η₁) = fb η₁ * fb η₂ ∧
        fc (η₂ ≫ η₁) = fc η₁ * fc η₂ ∧
        fx (η₂ ≫ η₁) = fb η₁ * fx η₂ + fx η₁ * fa η₂ ∧
        fy (η₂ ≫ η₁) = fc η₁ * fy η₂ + fy η₁ * fb η₂ := by
    have heq : η₂ ≫ η₁ =
        chain4MkHom (fa η₁ * fa η₂) (fb η₁ * fb η₂) (fc η₁ * fc η₂)
          (fb η₁ * fx η₂ + fx η₁ * fa η₂) (fc η₁ * fy η₂ + fy η₁ * fb η₂) := by
      conv_lhs => rw [← chain4MkHom_eq_self η₁, ← chain4MkHom_eq_self η₂, chain4MkHom_comp]
    rw [heq]
    exact chain4Scalar_mkHom _ _ _ _ _
  have hid_eq : fa (𝟙 F) = 1 ∧ fb (𝟙 F) = 1 ∧ fc (𝟙 F) = 1 ∧ fx (𝟙 F) = 0 ∧ fy (𝟙 F) = 0 := by
    rw [← chain4MkHom_one]
    exact chain4Scalar_mkHom 1 1 1 0 0
  refine
    { toFun := fun φ ↦
        ⟨⟨fa φ.asIso.hom, fa φ.asIso.inv,
            by rw [← (hcomp_eq φ.asIso.hom φ.asIso.inv).1, φ.asIso.inv_hom_id, hid_eq.1],
            by rw [← (hcomp_eq φ.asIso.inv φ.asIso.hom).1, φ.asIso.hom_inv_id, hid_eq.1]⟩,
         ⟨fb φ.asIso.hom, fb φ.asIso.inv,
            by rw [← (hcomp_eq φ.asIso.hom φ.asIso.inv).2.1, φ.asIso.inv_hom_id, hid_eq.2.1],
            by rw [← (hcomp_eq φ.asIso.inv φ.asIso.hom).2.1, φ.asIso.hom_inv_id, hid_eq.2.1]⟩,
         ⟨fc φ.asIso.hom, fc φ.asIso.inv,
            by rw [← (hcomp_eq φ.asIso.hom φ.asIso.inv).2.2.1, φ.asIso.inv_hom_id, hid_eq.2.2.1],
            by rw [← (hcomp_eq φ.asIso.inv φ.asIso.hom).2.2.1, φ.asIso.hom_inv_id,
              hid_eq.2.2.1]⟩,
         fx φ.asIso.hom, fy φ.asIso.hom⟩
      invFun := fun g ↦ Aut.of
        { hom := chain4MkHom g.a.1 g.b.1 g.c.1 g.x g.y
          inv := chain4MkHom g⁻¹.a.1 g⁻¹.b.1 g⁻¹.c.1 g⁻¹.x g⁻¹.y
          hom_inv_id := by
            rw [chain4MkHom_comp]
            have hinv : g⁻¹ * g = 1 := inv_mul_cancel g
            have ha : g⁻¹.a.1 * g.a.1 = 1 := congrArg (fun k : Chain4Aut Fq ↦ k.a.1) hinv
            have hb : g⁻¹.b.1 * g.b.1 = 1 := congrArg (fun k : Chain4Aut Fq ↦ k.b.1) hinv
            have hc : g⁻¹.c.1 * g.c.1 = 1 := congrArg (fun k : Chain4Aut Fq ↦ k.c.1) hinv
            have hx : g⁻¹.b.1 * g.x + g⁻¹.x * g.a.1 = 0 :=
              congrArg (fun k : Chain4Aut Fq ↦ k.x) hinv
            have hy : g⁻¹.c.1 * g.y + g⁻¹.y * g.b.1 = 0 :=
              congrArg (fun k : Chain4Aut Fq ↦ k.y) hinv
            rw [ha, hb, hc, hx, hy, chain4MkHom_one]
          inv_hom_id := by
            rw [chain4MkHom_comp]
            have hinv : g * g⁻¹ = 1 := mul_inv_cancel g
            have ha : g.a.1 * g⁻¹.a.1 = 1 := congrArg (fun k : Chain4Aut Fq ↦ k.a.1) hinv
            have hb : g.b.1 * g⁻¹.b.1 = 1 := congrArg (fun k : Chain4Aut Fq ↦ k.b.1) hinv
            have hc : g.c.1 * g⁻¹.c.1 = 1 := congrArg (fun k : Chain4Aut Fq ↦ k.c.1) hinv
            have hx : g.b.1 * g⁻¹.x + g.x * g⁻¹.a.1 = 0 :=
              congrArg (fun k : Chain4Aut Fq ↦ k.x) hinv
            have hy : g.c.1 * g⁻¹.y + g.y * g⁻¹.b.1 = 0 :=
              congrArg (fun k : Chain4Aut Fq ↦ k.y) hinv
            rw [ha, hb, hc, hx, hy, chain4MkHom_one] }
      left_inv := fun φ ↦ Aut.ext <| Iso.ext <| chain4MkHom_eq_self φ.asIso.hom
      right_inv := fun g ↦ by
        have hs := chain4Scalar_mkHom g.a.1 g.b.1 g.c.1 g.x g.y
        exact Chain4Aut.ext (Units.ext hs.1) (Units.ext hs.2.1) (Units.ext hs.2.2.1)
          hs.2.2.2.1 hs.2.2.2.2
      map_mul' := fun φ₁ φ₂ ↦ by
        have hc := hcomp_eq φ₁.asIso.hom φ₂.asIso.hom
        exact Chain4Aut.ext (Units.ext hc.1) (Units.ext hc.2.1) (Units.ext hc.2.2.1)
          hc.2.2.2.1 hc.2.2.2.2 }

theorem n4_chain_autMulEquiv_apply_a {Fq : Type u} [Field Fq] [Finite Fq]
    (φ : Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le)) :
    (n4_chain_autMulEquiv Fq φ).a.1 =
      biprodScalar ⟨le_rfl, chain4_le 0, le_rfl⟩ φ.asIso.hom := by
  rfl

theorem n4_chain_autMulEquiv_apply_b {Fq : Type u} [Field Fq] [Finite Fq]
    (φ : Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le)) :
    (n4_chain_autMulEquiv Fq φ).b.1 =
      biprodScalar ⟨le_rfl, chain4_le 1, le_rfl⟩ φ.asIso.hom := by
  rfl

theorem n4_chain_autMulEquiv_apply_c {Fq : Type u} [Field Fq] [Finite Fq]
    (φ : Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le)) :
    (n4_chain_autMulEquiv Fq φ).c.1 =
      biprodScalar ⟨le_rfl, chain4_le 2, le_rfl⟩ φ.asIso.hom := by
  rfl

theorem n4_chain_autMulEquiv_apply_x {Fq : Type u} [Field Fq] [Finite Fq]
    (φ : Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le)) :
    (n4_chain_autMulEquiv Fq φ).x =
      biprodScalar (by decide : chain4Left 0 ≤ chain4Left 1 ∧ chain4Left 1 ≤ chain4Right 0 ∧
        chain4Right 0 ≤ chain4Right 1) φ.asIso.hom := by
  rfl

theorem n4_chain_autMulEquiv_apply_y {Fq : Type u} [Field Fq] [Finite Fq]
    (φ : Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le)) :
    (n4_chain_autMulEquiv Fq φ).y =
      biprodScalar (by decide : chain4Left 1 ≤ chain4Left 2 ∧ chain4Left 2 ≤ chain4Right 1 ∧
        chain4Right 1 ≤ chain4Right 2) φ.asIso.hom := by
  rfl

/-- **Normal subgroup criterion for `n = 4` chain (`F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3}`)**: a simple
representation arises by functor morphing iff both normal parabolic subgroups `P_{F_{1,1}}` and
`P_{F_{2,2}}` act nontrivially on it. -/
theorem n4_chain_isFunctorMorphing_iff (Fq : Type u) [Field Fq] [Finite Fq]
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (U : FDRep K (Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le))) [Simple U] :
    IsFunctorMorphing K (borelMod Fq 4)
        (intervalBiprod Fq 4 chain4Left chain4Right chain4_le) U ↔
      (¬ ∀ γ ∈ parabolicSubgroup
          (borelIntervalSocle Fq 4 chain4Left chain4Right chain4_le 1),
        ∀ v : U, U.ρ γ v = v) ∧
      (¬ ∀ γ ∈ parabolicSubgroup
          (borelIntervalSocle Fq 4 chain4Left chain4Right chain4_le 2),
        ∀ v : U, U.ρ γ v = v) := by
  rw [proposition_5_5_rep_criterion_nontrivial chain4_le
    (by decide : Function.Injective chain4Left)
    (by decide : Function.Injective chain4Right) U]
  refine ⟨fun h ↦ ⟨h 1 0 rfl, h 2 1 rfl⟩, fun ⟨h1, h2⟩ i j hbj ↦ ?_⟩
  have hij : (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by
    fin_cases i <;> fin_cases j <;> simp_all [chain4Left, chain4Right]
  rcases hij with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h1
  · exact h2

private def n4RatioHom (Fq : Type u) [Field Fq] : Chain4Aut Fq →* Fqˣ × Fqˣ where
  toFun g := (g.a * g.b⁻¹, g.b * g.c⁻¹)
  map_one' := by ext <;> simp
  map_mul' g₁ g₂ := by
    ext <;> simp only [chain4Aut_mul_a, chain4Aut_mul_b, chain4Aut_mul_c, Prod.fst_mul,
      Prod.snd_mul, Units.val_mul, Units.val_inv_eq_inv_val] <;> ring

private def n4H (Fq : Type u) [Field Fq] : Subgroup (Chain4Aut Fq) :=
  (n4RatioHom Fq).ker

private instance instNormalN4H (Fq : Type u) [Field Fq] : (n4H Fq).Normal :=
  inferInstanceAs ((n4RatioHom Fq).ker.Normal)

private lemma n4H_mem {Fq : Type u} [Field Fq] (g : Chain4Aut Fq) :
    g ∈ n4H Fq ↔ g.a = g.b ∧ g.b = g.c := by
  change n4RatioHom Fq g = 1 ↔ _
  simp [n4RatioHom, Prod.ext_iff, mul_inv_eq_one]

private def n4HEquiv (Fq : Type u) [Field Fq] :
    n4H Fq ≃* Fqˣ × Multiplicative (Fq × Fq) where
  toFun h := (h.1.a, Multiplicative.ofAdd (h.1.a⁻¹.1 * h.1.x, h.1.a⁻¹.1 * h.1.y))
  invFun p := ⟨⟨p.1, p.1, p.1, p.1.1 * p.2.toAdd.1, p.1.1 * p.2.toAdd.2⟩,
    (n4H_mem _).mpr ⟨rfl, rfl⟩⟩
  left_inv h := Subtype.ext <| by
    obtain ⟨hab, hbc⟩ := (n4H_mem h.1).mp h.2
    ext <;> simp [hab, hbc]
  right_inv p := Prod.ext rfl <| by
    apply Multiplicative.toAdd.injective
    ext <;> simp
  map_mul' h₁ h₂ := Prod.ext rfl <| by
    apply Multiplicative.toAdd.injective
    obtain ⟨h1ab, h1bc⟩ := (n4H_mem h₁.1).mp h₁.2
    obtain ⟨h2ab, _⟩ := (n4H_mem h₂.1).mp h₂.2
    ext <;> simp only [Subgroup.coe_mul, chain4Aut_mul_a, chain4Aut_mul_x, chain4Aut_mul_y,
      Prod.snd_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, toAdd_ofAdd, Units.val_mul,
      Units.val_inv_eq_inv_val]
    · rw [← h1ab]
      field_simp [h₁.1.a.ne_zero, h₂.1.a.ne_zero]
      ring
    · rw [← h1bc, ← h1ab, ← h2ab]
      field_simp [h₁.1.a.ne_zero, h₂.1.a.ne_zero]
      ring

private lemma n4HEquiv_conj {Fq : Type u} [Field Fq] (g : Chain4Aut Fq) (h : n4H Fq) :
    n4HEquiv Fq ⟨g⁻¹ * h.1 * g, (inferInstance : (n4H Fq).Normal).conj_mem' h.1 h.2 g⟩ =
      ((n4HEquiv Fq h).1, Multiplicative.ofAdd
        ((g.b⁻¹ * g.a).1 * (n4HEquiv Fq h).2.toAdd.1,
          (g.c⁻¹ * g.b).1 * (n4HEquiv Fq h).2.toAdd.2)) := by
  obtain ⟨hab, hbc⟩ := (n4H_mem h.1).mp h.2
  have hconj_a : (g⁻¹ * h.1 * g).a = h.1.a := by
    simp only [chain4Aut_mul_a, chain4Aut_inv_a]; exact inv_mul_cancel_comm _ _
  have hconj_x : (g⁻¹ * h.1 * g).x = (g.b⁻¹ * g.a).1 * h.1.x := by
    simp only [chain4Aut_mul_b, chain4Aut_mul_x, chain4Aut_inv_b, chain4Aut_inv_x,
      Units.val_mul, Units.val_inv_eq_inv_val, ← hab]
    field_simp [g.a.ne_zero, g.b.ne_zero]
    ring
  have hconj_y : (g⁻¹ * h.1 * g).y = (g.c⁻¹ * g.b).1 * h.1.y := by
    simp only [chain4Aut_mul_c, chain4Aut_mul_y, chain4Aut_inv_c, chain4Aut_inv_y,
      Units.val_mul, Units.val_inv_eq_inv_val, ← hab, ← hbc]
    field_simp [g.b.ne_zero, g.c.ne_zero]
    ring
  refine Prod.ext hconj_a ?_
  apply Multiplicative.toAdd.injective
  ext <;> simp only [toAdd_ofAdd, n4HEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, hconj_a, hconj_x,
    hconj_y] <;> ring

private noncomputable def n4AddChar (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] : Multiplicative Fq →* Kˣ :=
  let _ := Fintype.ofFinite Fq
  (exists_nontrivial_char_of_nontrivial K (Multiplicative Fq) <| by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative Fq ≃ Fq), Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card).choose

private lemma n4AddChar_ne_one (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] : n4AddChar Fq K ≠ 1 :=
  let _ := Fintype.ofFinite Fq
  (exists_nontrivial_char_of_nontrivial K (Multiplicative Fq) <| by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative Fq ≃ Fq), Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card).choose_spec

private noncomputable def n4Lam (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (α : Fqˣ →* Kˣ) : n4H Fq →* Kˣ where
  toFun h := α (n4HEquiv Fq h).1 * n4AddChar Fq K (Multiplicative.ofAdd (n4HEquiv Fq h).2.toAdd.1) *
    n4AddChar Fq K (Multiplicative.ofAdd (n4HEquiv Fq h).2.toAdd.2)
  map_one' := by simp
  map_mul' h₁ h₂ := by
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, Prod.fst_add, Prod.snd_add,
      ofAdd_add]
    ac_rfl

private lemma n4Lam_conj {Fq : Type u} [Field Fq] [Finite Fq]
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (α : Fqˣ →* Kˣ) (g : Chain4Aut Fq) (h : n4H Fq) :
    TauCeti.conjLinearChar g (n4Lam Fq K α) h =
      α (n4HEquiv Fq h).1 *
        n4AddChar Fq K (Multiplicative.ofAdd ((g.b⁻¹ * g.a).1 * (n4HEquiv Fq h).2.toAdd.1)) *
        n4AddChar Fq K (Multiplicative.ofAdd ((g.c⁻¹ * g.b).1 * (n4HEquiv Fq h).2.toAdd.2)) := by
  rw [TauCeti.conjLinearChar_apply]
  have hconj : (MulAut.conjNormal g⁻¹) h =
      ⟨g⁻¹ * h.1 * g, (inferInstance : (n4H Fq).Normal).conj_mem' h.1 h.2 g⟩ :=
    Subtype.ext (by simp)
  rw [hconj]
  dsimp only [n4Lam, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [n4HEquiv_conj]; rfl

private lemma n4Lam_stab (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (α β : Fqˣ →* Kˣ) (g : Chain4Aut Fq)
    (hg : TauCeti.conjLinearChar g (n4Lam Fq K α) = n4Lam Fq K β) :
    α = β ∧ g ∈ n4H Fq := by
  have hαβ : α = β := MonoidHom.ext fun d ↦ by
    have h' := congrArg (fun f : n4H Fq →* Kˣ ↦ f ((n4HEquiv Fq).symm (d, 1))) hg
    rw [n4Lam_conj, (n4HEquiv Fq).apply_symm_apply] at h'
    dsimp only [n4Lam, MonoidHom.coe_mk, OneHom.coe_mk] at h'
    rw [(n4HEquiv Fq).apply_symm_apply] at h'
    simpa using h'
  have hkill (u : Fqˣ) (hu : ∀ a : Fq,
      n4AddChar Fq K (Multiplicative.ofAdd (u.1 * a)) =
        n4AddChar Fq K (Multiplicative.ofAdd a)) : u = 1 := by
    by_contra hne
    have hu1 : u.1 - 1 ≠ 0 := sub_ne_zero.mpr (fun h0 ↦ hne (Units.ext h0))
    apply n4AddChar_ne_one Fq K
    refine MonoidHom.ext fun y ↦ ?_
    let a : Fq := (u.1 - 1)⁻¹ * y.toAdd
    have ha := hu a
    have hua : u.1 * a - a = y.toAdd := by
      calc u.1 * a - a = (u.1 - 1) * ((u.1 - 1)⁻¹ * y.toAdd) := by ring
        _ = y.toAdd := mul_inv_cancel_left₀ hu1 _
    calc n4AddChar Fq K y
        = n4AddChar Fq K (Multiplicative.ofAdd (u.1 * a - a)) := by rw [hua, ofAdd_toAdd]
      _ = n4AddChar Fq K (Multiplicative.ofAdd (u.1 * a)) *
            (n4AddChar Fq K (Multiplicative.ofAdd a))⁻¹ := by
          rw [sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv]
      _ = 1 := by rw [ha, mul_inv_cancel]
  have huba : g.b⁻¹ * g.a = 1 := hkill _ fun a ↦ by
    have h' := congrArg
      (fun f : n4H Fq →* Kˣ ↦ f ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (a, 0)))) hg
    rw [n4Lam_conj, (n4HEquiv Fq).apply_symm_apply] at h'
    dsimp only [n4Lam, MonoidHom.coe_mk, OneHom.coe_mk] at h'
    rw [(n4HEquiv Fq).apply_symm_apply, hαβ] at h'
    simpa using h'
  have hucb : g.c⁻¹ * g.b = 1 := hkill _ fun b ↦ by
    have h' := congrArg
      (fun f : n4H Fq →* Kˣ ↦ f ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (0, b)))) hg
    rw [n4Lam_conj, (n4HEquiv Fq).apply_symm_apply] at h'
    dsimp only [n4Lam, MonoidHom.coe_mk, OneHom.coe_mk] at h'
    rw [(n4HEquiv Fq).apply_symm_apply, hαβ] at h'
    simpa using h'
  rw [n4H_mem]
  exact ⟨hαβ, (inv_mul_eq_one.mp huba).symm, (inv_mul_eq_one.mp hucb).symm⟩

private lemma n4_he4_of_elem {Fq : Type u} [Field Fq] [Finite Fq]
    (γ : Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le))
    {k i : Fin 3} (hki : chain4Right k = chain4Left i)
    (y : Multiplicative Fq)
    (hhom : γ.asIso.hom = 𝟙 _ +
      borelElemEnd Fq chain4Left chain4Right chain4_le hki y.toAdd) :
    ((k = 0 ∧ i = 1) → n4_chain_autMulEquiv Fq γ =
        ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (y.toAdd, 0))).1) ∧
      ((k = 1 ∧ i = 2) → n4_chain_autMulEquiv Fq γ =
        ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (0, y.toAdd))).1) := by
  have hdiag (t : Fin 3) (ht : t ≠ k ∨ t ≠ i) :
      biprodScalar ⟨le_rfl, chain4_le t, le_rfl⟩ γ.asIso.hom = 1 :=
    biprodScalar_intervalHom ⟨le_rfl, chain4_le t, le_rfl⟩ <| by
      rw [hhom, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        intervalBiprodι_π_self, borelElemEnd_def]
      simp only [Category.assoc]
      rcases ht with htk | hti
      · rw [← Category.assoc (intervalBiprodι Fq chain4Left chain4Right chain4_le t),
          intervalBiprodι_π_ne Fq chain4Left chain4Right chain4_le htk, zero_comp,
          add_zero, intervalHom_one_self]
      · rw [intervalBiprodι_π_ne Fq chain4Left chain4Right chain4_le hti.symm, comp_zero,
          comp_zero, comp_zero, add_zero, intervalHom_one_self]
  have hoff {r s : Fin 3}
      (hrs : chain4Left r ≤ chain4Left s ∧ chain4Left s ≤ chain4Right r ∧
        chain4Right r ≤ chain4Right s)
      (hne : r ≠ s) (heq : r = k ∧ s = i) :
      biprodScalar hrs γ.asIso.hom = y.toAdd :=
    biprodScalar_intervalHom hrs <| by
      rcases heq with ⟨rfl, rfl⟩
      rw [hhom, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        intervalBiprodι_π_ne Fq chain4Left chain4Right chain4_le hne, zero_add, borelElemEnd_def]
      simp only [Category.assoc, intervalBiprodι_π_self, Category.comp_id]
      rw [← Category.assoc, intervalBiprodι_π_self, Category.id_comp]
  have hoff0 {r s : Fin 3}
      (hrs : chain4Left r ≤ chain4Left s ∧ chain4Left s ≤ chain4Right r ∧
        chain4Right r ≤ chain4Right s)
      (hne : r ≠ s) (hneq : r ≠ k ∨ s ≠ i) :
      biprodScalar hrs γ.asIso.hom = 0 :=
    biprodScalar_intervalHom hrs <| by
      rw [hhom, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        intervalBiprodι_π_ne Fq chain4Left chain4Right chain4_le hne, zero_add, borelElemEnd_def]
      simp only [Category.assoc]
      rcases hneq with hrk | hsi
      · rw [← Category.assoc (intervalBiprodι Fq chain4Left chain4Right chain4_le r),
          intervalBiprodι_π_ne Fq chain4Left chain4Right chain4_le hrk, zero_comp,
          intervalHom_zero]
      · rw [intervalBiprodι_π_ne Fq chain4Left chain4Right chain4_le hsi.symm, comp_zero,
          comp_zero, comp_zero, intervalHom_zero]
  refine ⟨fun ⟨hk0, hi1⟩ ↦ ?_, fun ⟨hk1, hi2⟩ ↦ ?_⟩
  · subst hk0; subst hi1
    ext
    · rw [n4_chain_autMulEquiv_apply_a, hdiag 0 (Or.inr (by decide))]; rfl
    · rw [n4_chain_autMulEquiv_apply_b, hdiag 1 (Or.inl (by decide))]; rfl
    · rw [n4_chain_autMulEquiv_apply_c, hdiag 2 (Or.inl (by decide))]; rfl
    · rw [n4_chain_autMulEquiv_apply_x, hoff chain4_h01 (by decide) ⟨rfl, rfl⟩]
      dsimp only [n4HEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]; simp
    · rw [n4_chain_autMulEquiv_apply_y, hoff0 chain4_h12 (by decide) (Or.inl (by decide))]
      dsimp only [n4HEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]; simp
  · subst hk1; subst hi2
    ext
    · rw [n4_chain_autMulEquiv_apply_a, hdiag 0 (Or.inl (by decide))]; rfl
    · rw [n4_chain_autMulEquiv_apply_b, hdiag 1 (Or.inr (by decide))]; rfl
    · rw [n4_chain_autMulEquiv_apply_c, hdiag 2 (Or.inl (by decide))]; rfl
    · rw [n4_chain_autMulEquiv_apply_x, hoff0 chain4_h01 (by decide) (Or.inl (by decide))]
      dsimp only [n4HEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]; simp
    · rw [n4_chain_autMulEquiv_apply_y, hoff chain4_h12 (by decide) ⟨rfl, rfl⟩]
      dsimp only [n4HEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]; simp

private lemma n4_simple_ind (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (α : Fqˣ →* Kˣ) :
    Simple (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n4Lam Fq K α))) :=
  simple_indFDRep_ofLinearCharacter_of_stab_le (n4Lam Fq K α)
    fun g hg ↦ (n4Lam_stab Fq K α α g hg).2

private noncomputable def n4W (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (α : Fqˣ →* Kˣ) : TauCeti.SimpleClasses (FDRep K (Chain4Aut Fq)) :=
  let _ := n4_simple_ind Fq K α
  TauCeti.SimpleClasses.classOf
    (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n4Lam Fq K α)))

private lemma n4W_inj (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    Function.Injective (n4W Fq K) := fun α β h ↦ by
  let _ := n4_simple_ind Fq K α
  let _ := n4_simple_ind Fq K β
  change TauCeti.SimpleClasses.classOf _ = TauCeti.SimpleClasses.classOf _ at h
  rw [TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso] at h
  obtain ⟨e⟩ := h
  have hch :
      (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n4Lam Fq K α))).character =
        (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n4Lam Fq K β))).character :=
    FDRep.char_iso e
  obtain ⟨g, hg⟩ :=
    (TauCeti.character_indFDRep_ofLinearCharacter_eq_iff (n4Lam Fq K α) (n4Lam Fq K β)).mp hch
  exact (n4Lam_stab Fq K α β g hg).1

private lemma n4_hFM_W (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (α : Fqˣ →* Kˣ) :
    IsFunctorMorphing K (borelMod Fq 4)
        (intervalBiprod Fq 4 chain4Left chain4Right chain4_le)
        (simpleClasses_congr_mulEquiv K (n4_chain_autMulEquiv Fq) (n4W Fq K α)).repr := by
  let _ := n4_simple_ind Fq K α
  let e4 := n4_chain_autMulEquiv Fq
  rw [n4_chain_isFunctorMorphing_iff]
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Multiplicative Fq, n4AddChar Fq K y₀ ≠ 1 := by
    by_contra h1; push Not at h1; exact n4AddChar_ne_one Fq K (MonoidHom.ext h1)
  have h401 : chain4Right 0 = chain4Left 1 := by decide
  have h412 : chain4Right 1 = chain4Left 2 := by decide
  let τ₁ := (borelOffDiagParabolicEquiv (Fq := Fq) chain4Left chain4Right chain4_le
    (by decide : Function.Injective chain4Right) (by decide : (1 : Fin 3) ≠ 0) h401).symm y₀
  let τ₂ := (borelOffDiagParabolicEquiv (Fq := Fq) chain4Left chain4Right chain4_le
    (by decide : Function.Injective chain4Right) (by decide : (2 : Fin 3) ≠ 1) h412).symm y₀
  have he4_τ₁ : e4 τ₁.1 = ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (y₀.toAdd, 0))).1 :=
    (n4_he4_of_elem τ₁.1 h401 y₀ (borelOffDiagParabolicEquiv_symm_asIso_hom chain4Left
      chain4Right chain4_le (by decide) (by decide) h401 y₀)).1 ⟨rfl, rfl⟩
  have he4_τ₂ : e4 τ₂.1 = ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (0, y₀.toAdd))).1 :=
    (n4_he4_of_elem τ₂.1 h412 y₀ (borelOffDiagParabolicEquiv_symm_asIso_hom chain4Left
      chain4Right chain4_le (by decide) (by decide) h412 y₀)).2 ⟨rfl, rfl⟩
  refine ⟨fun htriv ↦ ?_, fun htriv ↦ ?_⟩
  · have hlam_ne : n4Lam Fq K α ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (y₀.toAdd, 0))) ≠
        1 := by
      dsimp only [n4Lam, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [(n4HEquiv Fq).apply_symm_apply]
      simpa [ofAdd_toAdd] using hy₀
    have hntB := not_trivial_action_indFDRep_ofLinearCharacter (n4Lam Fq K α)
      ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (y₀.toAdd, 0))).2 hlam_ne
    have hntU := not_trivial_action_congr_classOf e4
      (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n4Lam Fq K α))) he4_τ₁ hntB
    exact hntU (htriv τ₁.1 τ₁.2)
  · have hlam_ne : n4Lam Fq K α ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (0, y₀.toAdd))) ≠
        1 := by
      dsimp only [n4Lam, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [(n4HEquiv Fq).apply_symm_apply]
      simpa [ofAdd_toAdd] using hy₀
    have hntB := not_trivial_action_indFDRep_ofLinearCharacter (n4Lam Fq K α)
      ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (0, y₀.toAdd))).2 hlam_ne
    have hntU := not_trivial_action_congr_classOf e4
      (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n4Lam Fq K α))) he4_τ₂ hntB
    exact hntU (htriv τ₂.1 τ₂.2)

private lemma n4_hsurj (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (U : TauCeti.SimpleClasses
      (FDRep K (Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le))))
    (hFM : IsFunctorMorphing K (borelMod Fq 4)
      (intervalBiprod Fq 4 chain4Left chain4Right chain4_le) U.repr) :
    ∃ α : Fqˣ →* Kˣ,
      simpleClasses_congr_mulEquiv K (n4_chain_autMulEquiv Fq) (n4W Fq K α) = U := by
  let _ := Fintype.ofFinite Fq
  let e4 := n4_chain_autMulEquiv Fq
  let S := (simpleClasses_congr_mulEquiv K e4).symm U
  obtain ⟨isoS⟩ := simpleClasses_congr_mulEquiv_symm_repr_iso K e4 U
  let _ : CommGroup (n4H Fq) :=
    { mul_comm := fun h₁ h₂ ↦
        (n4HEquiv Fq).injective (by simp only [map_mul]; exact mul_comm _ _) }
  obtain ⟨v₀, χ, hv₀, hv₀_act⟩ := exists_linearChar_eigenvector (n4H Fq).subtype S.repr
  let α : Fqˣ →* Kˣ :=
    { toFun := fun d ↦ χ ((n4HEquiv Fq).symm (d, 1))
      map_one' := by
        change χ ((n4HEquiv Fq).symm 1) = 1
        rw [map_one, map_one]
      map_mul' := fun d₁ d₂ ↦ by
        rw [show (d₁ * d₂, (1 : Multiplicative (Fq × Fq))) = (d₁, 1) * (d₂, 1) from
          Prod.ext rfl (mul_one _).symm, map_mul, map_mul] }
  let ψ₁ : Multiplicative Fq →* Kˣ :=
    { toFun := fun y ↦ χ ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (y.toAdd, 0)))
      map_one' := by
        change χ ((n4HEquiv Fq).symm 1) = 1
        rw [map_one, map_one]
      map_mul' := fun y₁ y₂ ↦ by
        rw [← map_mul, ← map_mul]; congr 2
        refine Prod.ext (mul_one _).symm ?_
        apply Multiplicative.toAdd.injective
        ext <;> simp }
  let ψ₂ : Multiplicative Fq →* Kˣ :=
    { toFun := fun y ↦ χ ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (0, y.toAdd)))
      map_one' := by
        change χ ((n4HEquiv Fq).symm 1) = 1
        rw [map_one, map_one]
      map_mul' := fun y₁ y₂ ↦ by
        rw [← map_mul, ← map_mul]; congr 2
        refine Prod.ext (mul_one _).symm ?_
        apply Multiplicative.toAdd.injective
        ext <;> simp }
  have h401 : chain4Right 0 = chain4Left 1 := by decide
  have h412 : chain4Right 1 = chain4Left 2 := by decide
  let eP₁ := borelOffDiagParabolicEquiv (Fq := Fq) chain4Left chain4Right chain4_le
    (by decide : Function.Injective chain4Right) (by decide : (1 : Fin 3) ≠ 0) h401
  let eP₂ := borelOffDiagParabolicEquiv (Fq := Fq) chain4Left chain4Right chain4_le
    (by decide : Function.Injective chain4Right) (by decide : (2 : Fin 3) ≠ 1) h412
  have hψ₁_ne : ψ₁ ≠ 1 := fun h1 ↦ by
    have _ : (parabolicSubgroup
        (borelIntervalSocle Fq 4 chain4Left chain4Right chain4_le 1)).Normal :=
      normal_parabolicSubgroup_borelIntervalSocle chain4_le (by decide) 1
    have hcrit := ((n4_chain_isFunctorMorphing_iff Fq U.repr).mp hFM).1
    refine false_of_normal_res_fixed e4 U.repr S.repr isoS
      (parabolicSubgroup (borelIntervalSocle Fq 4 chain4Left chain4Right chain4_le 1))
      hcrit hv₀ fun γ hγ ↦ ?_
    let y := eP₁ ⟨γ, hγ⟩
    have hγ_eq : γ = (eP₁.symm y).1 := congrArg Subtype.val (eP₁.symm_apply_apply ⟨γ, hγ⟩).symm
    have he4_γ : e4 (eP₁.symm y).1 =
        ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (y.toAdd, 0))).1 :=
      (n4_he4_of_elem (eP₁.symm y).1 h401 y (borelOffDiagParabolicEquiv_symm_asIso_hom
        chain4Left chain4Right chain4_le (by decide) (by decide) h401 y)).1 ⟨rfl, rfl⟩
    rw [hγ_eq, he4_γ]
    have hv' := hv₀_act ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (y.toAdd, 0)))
    have hy1 : ψ₁ y = 1 := by rw [h1]; rfl
    change S.repr.ρ ((n4HEquiv Fq).symm _).1 v₀ = (ψ₁ y : K) • v₀ at hv'
    rwa [hy1, Units.val_one, one_smul] at hv'
  have hψ₂_ne : ψ₂ ≠ 1 := fun h1 ↦ by
    have _ : (parabolicSubgroup
        (borelIntervalSocle Fq 4 chain4Left chain4Right chain4_le 2)).Normal :=
      normal_parabolicSubgroup_borelIntervalSocle chain4_le (by decide) 2
    have hcrit := ((n4_chain_isFunctorMorphing_iff Fq U.repr).mp hFM).2
    refine false_of_normal_res_fixed e4 U.repr S.repr isoS
      (parabolicSubgroup (borelIntervalSocle Fq 4 chain4Left chain4Right chain4_le 2))
      hcrit hv₀ fun γ hγ ↦ ?_
    let y := eP₂ ⟨γ, hγ⟩
    have hγ_eq : γ = (eP₂.symm y).1 := congrArg Subtype.val (eP₂.symm_apply_apply ⟨γ, hγ⟩).symm
    have he4_γ : e4 (eP₂.symm y).1 =
        ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (0, y.toAdd))).1 :=
      (n4_he4_of_elem (eP₂.symm y).1 h412 y (borelOffDiagParabolicEquiv_symm_asIso_hom
        chain4Left chain4Right chain4_le (by decide) (by decide) h412 y)).2 ⟨rfl, rfl⟩
    rw [hγ_eq, he4_γ]
    have hv' := hv₀_act ((n4HEquiv Fq).symm (1, Multiplicative.ofAdd (0, y.toAdd)))
    have hy1 : ψ₂ y = 1 := by rw [h1]; rfl
    change S.repr.ρ ((n4HEquiv Fq).symm _).1 v₀ = (ψ₂ y : K) • v₀ at hv'
    rwa [hy1, Units.val_one, one_smul] at hv'
  obtain ⟨x₀, hx₀⟩ := exists_addChar_factor (n4AddChar Fq K) (n4AddChar_ne_one Fq K) ψ₁
  obtain ⟨y₀, hy₀⟩ := exists_addChar_factor (n4AddChar Fq K) (n4AddChar_ne_one Fq K) ψ₂
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hψ₁_ne <| MonoidHom.ext fun y ↦ by
    rw [← ofAdd_toAdd y, hx₀ y.toAdd, h0, zero_mul, ofAdd_zero, map_one]; rfl
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hψ₂_ne <| MonoidHom.ext fun y ↦ by
    rw [← ofAdd_toAdd y, hy₀ y.toAdd, h0, zero_mul, ofAdd_zero, map_one]; rfl
  let ux : Fqˣ := Units.mk0 x₀ hx₀_ne
  let uy : Fqˣ := Units.mk0 y₀ hy₀_ne
  let g₀ : Chain4Aut Fq := ⟨ux⁻¹ * uy⁻¹, uy⁻¹, 1, 0, 0⟩
  have hg₀_ba : g₀.b⁻¹ * g₀.a = ux⁻¹ := by simp [g₀]
  have hg₀_cb : g₀.c⁻¹ * g₀.b = uy⁻¹ := by simp [g₀]
  let w₀ : S.repr := S.repr.ρ g₀ v₀
  have hw₀ : w₀ ≠ 0 := fdRep_ρ_ne_zero S.repr g₀ hv₀
  have hw₀_act (h : n4H Fq) : S.repr.ρ h w₀ = (n4Lam Fq K α h : K) • w₀ := by
    let h' : n4H Fq :=
      ⟨g₀⁻¹ * h.1 * g₀, (inferInstance : (n4H Fq).Normal).conj_mem' h.1 h.2 g₀⟩
    have heqh : h.1 * g₀ = g₀ * h'.1 := by
      change h.1 * g₀ = g₀ * (g₀⁻¹ * h.1 * g₀); group
    have hmul : S.repr.ρ h w₀ = S.repr.ρ g₀ (S.repr.ρ h' v₀) := by
      dsimp only [w₀]
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, heqh]
    rw [hmul, show (S.repr.ρ h'.1) v₀ = S.repr.ρ ((n4H Fq).subtype h') v₀ from rfl,
      hv₀_act h', map_smul]
    congr 1
    have hχ_eq : χ h' = n4Lam Fq K α h := by
      let u₁ := (n4HEquiv Fq h).2.toAdd.1
      let u₂ := (n4HEquiv Fq h).2.toAdd.2
      have hh_dec : h' = (n4HEquiv Fq).symm
          ((n4HEquiv Fq h).1, Multiplicative.ofAdd (x₀⁻¹ * u₁, y₀⁻¹ * u₂)) := by
        apply (n4HEquiv Fq).injective
        rw [(n4HEquiv Fq).apply_symm_apply, n4HEquiv_conj g₀ h, hg₀_ba, hg₀_cb]
        rfl
      have hsplit : (n4HEquiv Fq).symm
            ((n4HEquiv Fq h).1, Multiplicative.ofAdd (x₀⁻¹ * u₁, y₀⁻¹ * u₂)) =
          (n4HEquiv Fq).symm ((n4HEquiv Fq h).1, 1) *
            (n4HEquiv Fq).symm (1, Multiplicative.ofAdd (x₀⁻¹ * u₁, 0)) *
            (n4HEquiv Fq).symm (1, Multiplicative.ofAdd (0, y₀⁻¹ * u₂)) := by
        rw [← map_mul, ← map_mul]
        congr 1
        ext <;> simp
      rw [hh_dec, hsplit, map_mul, map_mul]
      change α (n4HEquiv Fq h).1 * ψ₁ (Multiplicative.ofAdd (x₀⁻¹ * u₁)) *
          ψ₂ (Multiplicative.ofAdd (y₀⁻¹ * u₂)) =
        α (n4HEquiv Fq h).1 * n4AddChar Fq K (Multiplicative.ofAdd u₁) *
          n4AddChar Fq K (Multiplicative.ofAdd u₂)
      rw [hx₀ (x₀⁻¹ * u₁), hy₀ (y₀⁻¹ * u₂), ← mul_assoc, mul_inv_cancel₀ hx₀_ne, one_mul,
        ← mul_assoc, mul_inv_cancel₀ hy₀_ne, one_mul]
    rw [hχ_eq]
  let _ := n4_simple_ind Fq K α
  have hWS : n4W Fq K α = S := by
    have hce := classOf_indFDRep_ofLinearCharacter_eq (n4Lam Fq K α) S.repr hw₀ hw₀_act
    rwa [TauCeti.SimpleClasses.classOf_repr] at hce
  refine ⟨α, ?_⟩
  change simpleClasses_congr_mulEquiv K e4 (n4W Fq K α) = U
  rw [hWS]
  exact (simpleClasses_congr_mulEquiv K e4).apply_symm_apply U

/-- **Line 797 (Clifford theory for `n = 4`)**:
`Irr^{M,fm}(Aut(F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3})) ≃ Irr(Fqˣ)`. -/
noncomputable def n4_chain_simple_equiv (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    { U : TauCeti.SimpleClasses
        (FDRep K (Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le))) //
      IsFunctorMorphing K (borelMod Fq 4)
        (intervalBiprod Fq 4 chain4Left chain4Right chain4_le) U.repr } ≃
      TauCeti.SimpleClasses (FDRep K Fqˣ) :=
  let e4 := n4_chain_autMulEquiv Fq
  let e4_to_F₄ := simpleClasses_congr_mulEquiv K e4
  let mapSub : TauCeti.SimpleClasses (FDRep K Fqˣ) →
      { U : TauCeti.SimpleClasses
          (FDRep K (Aut (intervalBiprod Fq 4 chain4Left chain4Right chain4_le))) //
        IsFunctorMorphing K (borelMod Fq 4)
          (intervalBiprod Fq 4 chain4Left chain4Right chain4_le) U.repr } := fun C ↦
    let α := (simpleClassesCommGroupEquiv K Fqˣ) C
    ⟨e4_to_F₄ (n4W Fq K α), n4_hFM_W Fq K α⟩
  have hBij : Function.Bijective mapSub :=
    ⟨fun _ _ h ↦ (simpleClassesCommGroupEquiv K Fqˣ).injective <| n4W_inj Fq K <|
        e4_to_F₄.injective <| congrArg Subtype.val h,
     fun ⟨U, hU⟩ ↦ by
        obtain ⟨α, hα⟩ := n4_hsurj Fq K U hU
        refine ⟨(simpleClassesCommGroupEquiv K Fqˣ).symm α, Subtype.ext ?_⟩
        dsimp only [mapSub]
        rw [Equiv.apply_symm_apply]
        exact hα⟩
  (Equiv.ofBijective mapSub hBij).symm

end Rank4Chain

end Papers.arxiv_2603_26368
