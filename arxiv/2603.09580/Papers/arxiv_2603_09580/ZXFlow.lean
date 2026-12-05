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

public import Papers.arxiv_2603_09580.Semiwebs

/-!
# ZX-Flow, Strong ZX-Flow, and Focusing

This module formalizes Section 4 (`sec:zx-flow`) and Appendix C (`app:focusing`) of
Aleks Kissinger and John van de Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic
Computation with ZX-Diagrams"* (`arXiv:2603.09580`):

- **Definitions 4.1, 4.4, and 4.5 (`def:focused-zx-flow`)**: `ZXFlow`, `HasZXFlow`, `StrongZXFlow`,
  `HasStrongZXFlow`, `ZXFlow.IsFocused`, `StrongZXFlow.IsFocused`, `HasFocusedZXFlow`, and
  `HasFocusedStrongZXFlow` (including the zero-input-support condition on flow semiwebs asserted in
  Appendix E and used throughout Sections 4–5).
- **Theorem 4.6 (`thm:focused-zx-flow`)**: a ZX-diagram admits (strong) ZX-flow if and only if it
  admits *focused* (strong) ZX-flow (`ZXDiagram.hasZXFlow_iff_hasFocusedZXFlow`,
  `ZXDiagram.hasStrongZXFlow_iff_hasFocusedStrongZXFlow`).
- **Corollary 4.7 (`cor:strong-implies-weak`)**: every ZX-diagram with strong ZX-flow admits
  ZX-flow (`ZXDiagram.HasStrongZXFlow.toHasZXFlow`).

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4 and Appendix C.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u

namespace ZXDiagram

variable {n m : ℕ}

/-! ### 1. Definitions 4.1, 4.4, and 4.5: ZX-flow, strong ZX-flow, and focusing -/

/-- A *ZX-flow* on a ZX-diagram `D` (Definition 4.1, Section 4): a partial order `le` on the
non-Clifford spiders of `D`, logical Pauli semiwebs `lZ i, lX i` for each input wire `i` having
defects only at non-Clifford spiders, and flow Pauli semiwebs `flow ν` for each non-Clifford
spider `ν` with no input support, a `π`-defect at `ν`, and all other defects at non-Clifford
spiders `ν'` with `le ν ν'`. -/
structure ZXFlow (D : ZXDiagram.{u} n m) where
  /-- Partial order `≤` on non-Clifford spiders. -/
  le : D.Node → D.Node → Prop
  /-- Reflexivity on non-Clifford spiders. -/
  le_refl : ∀ ν, D.IsNonCliffordSpider ν → le ν ν
  /-- Transitivity on non-Clifford spiders. -/
  le_trans : ∀ ν₁ ν₂ ν₃, D.IsNonCliffordSpider ν₁ → D.IsNonCliffordSpider ν₂ →
    D.IsNonCliffordSpider ν₃ → le ν₁ ν₂ → le ν₂ ν₃ → le ν₁ ν₃
  /-- Antisymmetry on non-Clifford spiders. -/
  le_antisymm : ∀ ν₁ ν₂, D.IsNonCliffordSpider ν₁ → D.IsNonCliffordSpider ν₂ →
    le ν₁ ν₂ → le ν₂ ν₁ → ν₁ = ν₂
  /-- Logical `Z`-semiwebs `ℓ_Z(i)` for each input wire `i`. -/
  lZ : Fin n → PauliOp D.Wire
  /-- Logical `X`-semiwebs `ℓ_X(i)` for each input wire `i`. -/
  lX : Fin n → PauliOp D.Wire
  /-- Flow semiwebs `f(ν)` for each non-Clifford spider `ν`. -/
  flow : D.Node → PauliOp D.Wire
  /-- Each `ℓ_Z(i)` is a Pauli semiweb. -/
  lZ_semiweb : ∀ i, D.IsPauliSemiweb (lZ i)
  /-- Each `ℓ_Z(i)` restricts to `Z_i` on input wires. -/
  lZ_input : ∀ i, D.isInputZ i (lZ i)
  /-- Each `ℓ_Z(i)` only has defects at non-Clifford spiders. -/
  lZ_defects : ∀ i ν, D.HasDefect (lZ i) ν → D.IsNonCliffordSpider ν
  /-- Each `ℓ_X(i)` is a Pauli semiweb. -/
  lX_semiweb : ∀ i, D.IsPauliSemiweb (lX i)
  /-- Each `ℓ_X(i)` restricts to `X_i` on input wires. -/
  lX_input : ∀ i, D.isInputX i (lX i)
  /-- Each `ℓ_X(i)` only has defects at non-Clifford spiders. -/
  lX_defects : ∀ i ν, D.HasDefect (lX i) ν → D.IsNonCliffordSpider ν
  /-- Each `f(ν)` for non-Clifford `ν` is a Pauli semiweb. -/
  flow_semiweb : ∀ ν, D.IsNonCliffordSpider ν → D.IsPauliSemiweb (flow ν)
  /-- Each `f(ν)` has no support on input wires (Appendix E, `main.tex` L584, L614). -/
  flow_noInput : ∀ ν, D.IsNonCliffordSpider ν → D.noInputSupport (flow ν)
  /-- Each `f(ν)` has a `π`-defect at `ν`. -/
  flow_piDefect : ∀ ν, D.IsNonCliffordSpider ν → D.HasPiDefect (flow ν) ν
  /-- Every defect of `f(ν)` is at a non-Clifford spider `ν'` with `ν ≤ ν'`. -/
  flow_defects : ∀ ν, D.IsNonCliffordSpider ν → ∀ ν', D.HasDefect (flow ν) ν' →
    D.IsNonCliffordSpider ν' ∧ le ν ν'

/-- A ZX-diagram `D` has *ZX-flow* if there exists a `ZXFlow D` (Definition 4.1). -/
def HasZXFlow (D : ZXDiagram.{u} n m) : Prop :=
  Nonempty (ZXFlow D)

/-- Characterization of `HasZXFlow`. -/
theorem hasZXFlow_iff (D : ZXDiagram.{u} n m) : D.HasZXFlow ↔ Nonempty (ZXFlow D) :=
  Iff.rfl

/-- A *strong ZX-flow* on a ZX-diagram `D` (Definition 4.4, Section 4): a partial order `le` on
all spiders of `D`, logical Pauli semiwebs `lZ i, lX i` for each input wire `i`, and flow Pauli
semiwebs `flow ν` for every spider `ν` with no input support, a `π`-defect at `ν`, and all other
defects at spiders `ν'` with `le ν ν'`. -/
structure StrongZXFlow (D : ZXDiagram.{u} n m) where
  /-- Partial order `≤` on all spiders. -/
  le : D.Node → D.Node → Prop
  /-- Reflexivity on spiders. -/
  le_refl : ∀ ν, D.IsSpider ν → le ν ν
  /-- Transitivity on spiders. -/
  le_trans : ∀ ν₁ ν₂ ν₃, D.IsSpider ν₁ → D.IsSpider ν₂ → D.IsSpider ν₃ →
    le ν₁ ν₂ → le ν₂ ν₃ → le ν₁ ν₃
  /-- Antisymmetry on spiders. -/
  le_antisymm : ∀ ν₁ ν₂, D.IsSpider ν₁ → D.IsSpider ν₂ → le ν₁ ν₂ → le ν₂ ν₁ → ν₁ = ν₂
  /-- Logical `Z`-semiwebs `ℓ_Z(i)` for each input wire `i`. -/
  lZ : Fin n → PauliOp D.Wire
  /-- Logical `X`-semiwebs `ℓ_X(i)` for each input wire `i`. -/
  lX : Fin n → PauliOp D.Wire
  /-- Flow semiwebs `f(ν)` for each spider `ν`. -/
  flow : D.Node → PauliOp D.Wire
  /-- Each `ℓ_Z(i)` is a Pauli semiweb. -/
  lZ_semiweb : ∀ i, D.IsPauliSemiweb (lZ i)
  /-- Each `ℓ_Z(i)` restricts to `Z_i` on input wires. -/
  lZ_input : ∀ i, D.isInputZ i (lZ i)
  /-- Each `ℓ_X(i)` is a Pauli semiweb. -/
  lX_semiweb : ∀ i, D.IsPauliSemiweb (lX i)
  /-- Each `ℓ_X(i)` restricts to `X_i` on input wires. -/
  lX_input : ∀ i, D.isInputX i (lX i)
  /-- Each `f(ν)` for a spider `ν` is a Pauli semiweb. -/
  flow_semiweb : ∀ ν, D.IsSpider ν → D.IsPauliSemiweb (flow ν)
  /-- Each `f(ν)` has no support on input wires (Appendix E, `main.tex` L584, L614). -/
  flow_noInput : ∀ ν, D.IsSpider ν → D.noInputSupport (flow ν)
  /-- Each `f(ν)` has a `π`-defect at `ν`. -/
  flow_piDefect : ∀ ν, D.IsSpider ν → D.HasPiDefect (flow ν) ν
  /-- Every defect of `f(ν)` is at a spider `ν'` with `ν ≤ ν'`. -/
  flow_defects : ∀ ν, D.IsSpider ν → ∀ ν', D.HasDefect (flow ν) ν' → D.IsSpider ν' ∧ le ν ν'

/-- A ZX-diagram `D` has *strong ZX-flow* if there exists a `StrongZXFlow D` (Definition 4.4). -/
def HasStrongZXFlow (D : ZXDiagram.{u} n m) : Prop :=
  Nonempty (StrongZXFlow D)

/-- Characterization of `HasStrongZXFlow`. -/
theorem hasStrongZXFlow_iff (D : ZXDiagram.{u} n m) :
    D.HasStrongZXFlow ↔ Nonempty (StrongZXFlow D) :=
  Iff.rfl

/-- **Definition 4.5 (`def:focused-zx-flow`)**: a ZX-flow is *focused* if every logical semiweb
satisfies the **parity** condition at every spider and every flow semiweb `f(ν)` satisfies the
**parity** condition at every spider `ν' ≠ ν`. -/
def ZXFlow.IsFocused {D : ZXDiagram.{u} n m} (F : ZXFlow D) : Prop :=
  (∀ i ν, D.IsSpider ν → D.CondParityAt ν (F.lZ i)) ∧
  (∀ i ν, D.IsSpider ν → D.CondParityAt ν (F.lX i)) ∧
  (∀ ν, D.IsNonCliffordSpider ν → ∀ ν', D.IsSpider ν' → ν' ≠ ν → D.CondParityAt ν' (F.flow ν))

/-- Characterization of `ZXFlow.IsFocused`. -/
theorem ZXFlow.isFocused_iff {D : ZXDiagram.{u} n m} (F : ZXFlow D) :
    F.IsFocused ↔
      (∀ i ν, D.IsSpider ν → D.CondParityAt ν (F.lZ i)) ∧
      (∀ i ν, D.IsSpider ν → D.CondParityAt ν (F.lX i)) ∧
      (∀ ν, D.IsNonCliffordSpider ν → ∀ ν', D.IsSpider ν' → ν' ≠ ν →
        D.CondParityAt ν' (F.flow ν)) :=
  Iff.rfl

/-- **Definition 4.5 (`def:focused-zx-flow`)**: a strong ZX-flow is *focused* if every logical
semiweb satisfies the **parity** condition at every spider and every flow semiweb `f(ν)` satisfies
the **parity** condition at every spider `ν' ≠ ν`. -/
def StrongZXFlow.IsFocused {D : ZXDiagram.{u} n m} (F : StrongZXFlow D) : Prop :=
  (∀ i ν, D.IsSpider ν → D.CondParityAt ν (F.lZ i)) ∧
  (∀ i ν, D.IsSpider ν → D.CondParityAt ν (F.lX i)) ∧
  (∀ ν, D.IsSpider ν → ∀ ν', D.IsSpider ν' → ν' ≠ ν → D.CondParityAt ν' (F.flow ν))

/-- Characterization of `StrongZXFlow.IsFocused`. -/
theorem StrongZXFlow.isFocused_iff {D : ZXDiagram.{u} n m} (F : StrongZXFlow D) :
    F.IsFocused ↔
      (∀ i ν, D.IsSpider ν → D.CondParityAt ν (F.lZ i)) ∧
      (∀ i ν, D.IsSpider ν → D.CondParityAt ν (F.lX i)) ∧
      (∀ ν, D.IsSpider ν → ∀ ν', D.IsSpider ν' → ν' ≠ ν → D.CondParityAt ν' (F.flow ν)) :=
  Iff.rfl

/-- A ZX-diagram admits a focused ZX-flow. -/
def HasFocusedZXFlow (D : ZXDiagram.{u} n m) : Prop :=
  ∃ F : ZXFlow D, F.IsFocused

/-- Characterization of `HasFocusedZXFlow`. -/
theorem hasFocusedZXFlow_iff (D : ZXDiagram.{u} n m) :
    D.HasFocusedZXFlow ↔ ∃ F : ZXFlow D, F.IsFocused :=
  Iff.rfl

/-- A ZX-diagram admits a focused strong ZX-flow. -/
def HasFocusedStrongZXFlow (D : ZXDiagram.{u} n m) : Prop :=
  ∃ F : StrongZXFlow D, F.IsFocused

/-- Characterization of `HasFocusedStrongZXFlow`. -/
theorem hasFocusedStrongZXFlow_iff (D : ZXDiagram.{u} n m) :
    D.HasFocusedStrongZXFlow ↔ ∃ F : StrongZXFlow D, F.IsFocused :=
  Iff.rfl

/-! ### 2. Reusable semiweb helpers -/

/-- A spider with no adjacent wires automatically satisfies `CondParityAt`. -/
theorem condParityAt_of_adjWires_empty {D : ZXDiagram.{u} n m} {ν : D.Node}
    (hempty : D.adjWires ν = ∅) (w : PauliOp D.Wire) : D.CondParityAt ν w := by
  rw [D.condParityAt_iff]
  simp [hempty]

/-- Failure of `CondParityAt` at a spider under a semiweb always implies `HasDefect`. -/
theorem hasDefect_of_not_condParityAt {D : ZXDiagram.{u} n m} {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) {ν : D.Node} (hsp : D.IsSpider ν) (hnot : ¬ D.CondParityAt ν w) :
    D.HasDefect w ν := by
  have hne : (D.adjWires ν).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    exact hnot (condParityAt_of_adjWires_empty hempty w)
  exact (D.hasDefect_iff_of_semiweb hsw hsp).mpr ⟨hne, .inl hnot⟩

/-- Under a Pauli semiweb, opposite-type support on one wire adjacent to a spider implies
opposite-type support on all wires adjacent to that spider. -/
theorem fullOpp_of_exists_opp_of_semiweb {D : ZXDiagram.{u} n m} {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) {ν : D.Node} (hsp : D.IsSpider ν) {e : D.Wire}
    (he : e ∈ D.adjWires ν) (hopp : D.hasOppSupport ν w e) :
    ∀ e' ∈ D.adjWires ν, D.hasOppSupport ν w e' := by
  rcases (D.condAllOrNothing_iff w).mp ((D.isPauliSemiweb_iff_conds w).mp hsw).2 ν hsp
    with hno | hfull
  · exact (hno e he hopp).elim
  · exact hfull

/-- The identity Pauli operator `1` has no input support. -/
theorem noInputSupport_one (D : ZXDiagram.{u} n m) : D.noInputSupport 1 := by
  rw [D.noInputSupport_iff]
  intro i
  simp

/-- The list product of Pauli semiwebs is a Pauli semiweb. -/
theorem list_prod_isPauliSemiweb {D : ZXDiagram.{u} n m} {α : Type*}
    (L : List α) (g : α → PauliOp D.Wire) (hg : ∀ a ∈ L, D.IsPauliSemiweb (g a)) :
    D.IsPauliSemiweb (L.map g).prod := by
  induction L with
  | nil => simpa using D.isPauliSemiweb_one
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hg a List.mem_cons_self).mul (ih fun b hb ↦ hg b (List.mem_cons_of_mem a hb))

/-- The list product of Pauli operators with no input support has no input support. -/
theorem list_prod_noInputSupport {D : ZXDiagram.{u} n m} {α : Type*}
    (L : List α) (g : α → PauliOp D.Wire) (hg : ∀ a ∈ L, D.noInputSupport (g a)) :
    D.noInputSupport (L.map g).prod := by
  induction L with
  | nil => simpa using D.noInputSupport_one
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact D.noInputSupport_mul (hg a List.mem_cons_self)
      (ih fun b hb ↦ hg b (List.mem_cons_of_mem a hb))

private theorem parityBit_list_prod {D : ZXDiagram.{u} n m} {α : Type*}
    (L : List α) (g : α → PauliOp D.Wire) (hg : ∀ a ∈ L, D.IsPauliSemiweb (g a))
    {ν : D.Node} (hsp : D.IsSpider ν) :
    D.parityBit ν (L.map g).prod = (L.map fun a ↦ D.parityBit ν (g a)).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    have h1 : D.CondParityAt ν 1 :=
      ((D.condParity_iff 1).mp ((D.isPauliWeb_iff_conds 1).mp D.isPauliWeb_one).2.2.1) ν hsp
    exact (D.condParityAt_iff_parityBit_eq_zero D.isPauliSemiweb_one hsp).mp h1
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have htl := list_prod_isPauliSemiweb tl g fun b hb ↦ hg b (List.mem_cons_of_mem a hb)
    rw [D.parityBit_mul_of_semiweb (hg a List.mem_cons_self) htl hsp,
      ih fun b hb ↦ hg b (List.mem_cons_of_mem a hb)]

private theorem exists_factor_hasOppSupport_of_list_prod {D : ZXDiagram.{u} n m} {α : Type*}
    {ν : D.Node} (hsp : D.IsSpider ν) {e : D.Wire}
    (L : List α) (g : α → PauliOp D.Wire)
    (hopp : D.hasOppSupport ν (L.map g).prod e) :
    ∃ a ∈ L, D.hasOppSupport ν (g a) e := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hopp
    rcases (D.isSpider_iff ν).mp hsp with hZ | hX
    · simp [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero] at hopp
    · simp [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero] at hopp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons] at hopp
    by_cases ha : D.hasOppSupport ν (g a) e
    · exact ⟨a, List.mem_cons_self, ha⟩
    · have htl : D.hasOppSupport ν (tl.map g).prod e := by
        rcases (D.isSpider_iff ν).mp hsp with hZ | hX
        · rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, not_not] at ha
          rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, PauliOp.xVec_mul, Pi.add_apply,
            ha, zero_add] at hopp
          rwa [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero]
        · rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, not_not] at ha
          rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, PauliOp.zVec_mul, Pi.add_apply,
            ha, zero_add] at hopp
          rwa [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero]
      obtain ⟨b, hb, hbp⟩ := ih htl
      exact ⟨b, List.mem_cons_of_mem a hb, hbp⟩

private theorem noOppSupport_mul {D : ZXDiagram.{u} n m} {ν : D.Node} (hsp : D.IsSpider ν)
    {w₁ w₂ : PauliOp D.Wire}
    (h₁ : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w₁ e)
    (h₂ : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w₂ e) :
    ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν (w₁ * w₂) e := by
  intro e he
  have a := h₁ e he; have b := h₂ e he
  rcases (D.isSpider_iff ν).mp hsp with hZ | hX
  · rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, not_not] at a b
    rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, PauliOp.xVec_mul, Pi.add_apply, a, b]
    simp
  · rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, not_not] at a b
    rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, PauliOp.zVec_mul, Pi.add_apply, a, b]
    simp

/-! ### 3. Unified focusing construction, Theorem 4.6, and Corollary 4.7 -/

/-- Unified focusing theorem for a flow family on any subset `S` of spiders equipped with a
partial order `le`: transforms `f` into a focused flow family `f'` with the same partial order. -/
private theorem focus_flow_family {D : ZXDiagram.{u} n m}
    (S : D.Node → Prop) (hS_sp : ∀ ν, S ν → D.IsSpider ν)
    (le : D.Node → D.Node → Prop)
    (hle_refl : ∀ ν, S ν → le ν ν)
    (hle_trans : ∀ a b c, S a → S b → S c → le a b → le b c → le a c)
    (hle_antisymm : ∀ a b, S a → S b → le a b → le b a → a = b)
    (f : D.Node → PauliOp D.Wire)
    (hf_sw : ∀ ν, S ν → D.IsPauliSemiweb (f ν))
    (hf_noI : ∀ ν, S ν → D.noInputSupport (f ν))
    (hf_pi : ∀ ν, S ν → D.HasPiDefect (f ν) ν)
    (hf_def : ∀ ν, S ν → ∀ ν', D.HasDefect (f ν) ν' → S ν' ∧ le ν ν') :
    ∃ f' : D.Node → PauliOp D.Wire,
      (∀ ν, S ν → D.IsPauliSemiweb (f' ν)) ∧
      (∀ ν, S ν → D.noInputSupport (f' ν)) ∧
      (∀ ν, S ν → D.HasPiDefect (f' ν) ν) ∧
      (∀ ν, S ν → ∀ ν', D.HasDefect (f' ν) ν' → S ν' ∧ le ν ν') ∧
      (∀ ν, S ν → ∀ ν', D.IsSpider ν' → ν' ≠ ν → D.CondParityAt ν' (f' ν)) := by
  classical
  let upper : D.Node → Finset D.Node := fun ν ↦ Finset.univ.filter fun μ ↦ S μ ∧ le ν μ ∧ μ ≠ ν
  have hupper_lt : ∀ {ν μ}, S ν → S μ → le ν μ → μ ≠ ν → (upper μ).card < (upper ν).card := by
    intro ν μ hSν hSμ hle hne
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨μ, ?_, ?_⟩
      · simp [upper, hSμ, hle, hne]
      · simp [upper]
    · intro γ hγ
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      refine ⟨hγ.1, hle_trans ν μ γ hSν hSμ hγ.1 hle hγ.2.1, ?_⟩
      intro heq; subst heq
      exact hne (hle_antisymm μ γ hSμ hγ.1 hγ.2.1 hle)
  have hind : ∀ k : ℕ, ∃ f' : D.Node → PauliOp D.Wire,
      (∀ ν, S ν → D.IsPauliSemiweb (f' ν)) ∧
      (∀ ν, S ν → D.noInputSupport (f' ν)) ∧
      (∀ ν, S ν → D.HasPiDefect (f' ν) ν) ∧
      (∀ ν, S ν → ∀ ν', D.HasDefect (f' ν) ν' → S ν' ∧ le ν ν') ∧
      (∀ ν, S ν → (upper ν).card < k →
        ∀ ν', D.IsSpider ν' → ν' ≠ ν → D.CondParityAt ν' (f' ν)) := by
    intro k
    induction k with
    | zero => exact ⟨f, hf_sw, hf_noI, hf_pi, hf_def, fun _ _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
    | succ k ih =>
      obtain ⟨g, hg_sw, hg_noI, hg_pi, hg_def, hg_foc⟩ := ih
      let bad : D.Node → Finset D.Node := fun ν ↦
        Finset.univ.filter fun μ ↦ D.IsSpider μ ∧ μ ≠ ν ∧ D.parityBit μ (g ν) ≠ 0
      let g' : D.Node → PauliOp D.Wire := fun ν ↦
        if S ν ∧ (upper ν).card = k then g ν * ((bad ν).toList.map g).prod else g ν
      have hbad_mem : ∀ {ν μ}, S ν → μ ∈ bad ν → S μ ∧ le ν μ ∧ μ ≠ ν := by
        intro ν μ hSν hμ
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
        have hnotPar : ¬ D.CondParityAt μ (g ν) := fun h ↦
          hμ.2.2 ((D.condParityAt_iff_parityBit_eq_zero (hg_sw ν hSν) hμ.1).mp h)
        have hdef := hasDefect_of_not_condParityAt (hg_sw ν hSν) hμ.1 hnotPar
        obtain ⟨hSμ, hle⟩ := hg_def ν hSν μ hdef
        exact ⟨hSμ, hle, hμ.2.1⟩
      have hbad_lt : ∀ {ν μ}, S ν → (upper ν).card = k → μ ∈ bad ν → (upper μ).card < k := by
        intro ν μ hSν hcard hμ
        obtain ⟨hSμ, hle, hne⟩ := hbad_mem hSν hμ
        rw [← hcard]; exact hupper_lt hSν hSμ hle hne
      have hg'_sw : ∀ ν, S ν → D.IsPauliSemiweb (g' ν) := by
        intro ν hSν
        dsimp only [g']; split_ifs with h
        · exact (hg_sw ν hSν).mul (list_prod_isPauliSemiweb _ g fun μ hμ ↦
            hg_sw μ (hbad_mem hSν (Finset.mem_toList.mp hμ)).1)
        · exact hg_sw ν hSν
      have hg'_noI : ∀ ν, S ν → D.noInputSupport (g' ν) := by
        intro ν hSν
        dsimp only [g']; split_ifs with h
        · exact D.noInputSupport_mul (hg_noI ν hSν) (list_prod_noInputSupport _ g fun μ hμ ↦
            hg_noI μ (hbad_mem hSν (Finset.mem_toList.mp hμ)).1)
        · exact hg_noI ν hSν
      have hpar_g' : ∀ {ν}, S ν → (upper ν).card = k → ∀ γ, D.IsSpider γ →
          D.parityBit γ (g' ν) = if γ = ν then 1 else 0 := by
        intro ν hSν hcard γ hγsp
        have hprod_sw : D.IsPauliSemiweb ((bad ν).toList.map g).prod :=
          list_prod_isPauliSemiweb _ g fun μ hμ ↦ hg_sw μ (hbad_mem hSν (Finset.mem_toList.mp hμ)).1
        have hsum_eq : (((bad ν).toList.map fun μ ↦ D.parityBit γ (g μ)).sum) =
            ∑ μ ∈ bad ν, D.parityBit γ (g μ) := by
          rw [← List.sum_toFinset _ (Finset.nodup_toList (bad ν))]
          congr 1; ext μ; simp
        have hterm : ∀ μ ∈ bad ν, D.parityBit γ (g μ) = if μ = γ then 1 else 0 := by
          intro μ hμ
          obtain ⟨hSμ, _, _⟩ := hbad_mem hSν hμ
          by_cases hEq : μ = γ
          · subst hEq
            have hpi := (D.hasPiDefect_iff_of_semiweb (hg_sw μ hSμ) hγsp).mp (hg_pi μ hSμ)
            have hne0 : D.parityBit μ (g μ) ≠ 0 := fun h0 ↦
              hpi.2.1 ((D.condParityAt_iff_parityBit_eq_zero (hg_sw μ hSμ) hγsp).mpr h0)
            rcases zmod2_cases (D.parityBit μ (g μ)) with h0 | h1
            · exact (hne0 h0).elim
            · simp [h1]
          · have hpar := hg_foc μ hSμ (hbad_lt hSν hcard hμ) γ hγsp (Ne.symm hEq)
            simp [hEq, (D.condParityAt_iff_parityBit_eq_zero (hg_sw μ hSμ) hγsp).mp hpar]
        simp only [g', hSν, hcard, and_self, ↓reduceIte]
        rw [D.parityBit_mul_of_semiweb (hg_sw ν hSν) hprod_sw hγsp,
          parityBit_list_prod _ g (fun μ hμ ↦ hg_sw μ (hbad_mem hSν (Finset.mem_toList.mp hμ)).1)
            hγsp, hsum_eq, Finset.sum_congr rfl hterm]
        by_cases hγν : γ = ν
        · subst hγν
          have hnotmem : γ ∉ bad γ := by simp [bad]
          have hzero : (∑ μ ∈ bad γ, if μ = γ then (1 : ZMod 2) else 0) = 0 :=
            Finset.sum_eq_zero fun μ hμ ↦ ite_eq_right_iff.mpr fun heq ↦ (hnotmem (heq ▸ hμ)).elim
          rw [hzero, add_zero, ite_eq_left rfl]
          have hpi := (D.hasPiDefect_iff_of_semiweb (hg_sw γ hSν) hγsp).mp (hg_pi γ hSν)
          have hne0 : D.parityBit γ (g γ) ≠ 0 := fun h0 ↦
            hpi.2.1 ((D.condParityAt_iff_parityBit_eq_zero (hg_sw γ hSν) hγsp).mpr h0)
          rcases zmod2_cases (D.parityBit γ (g γ)) with h0 | h1
          · exact (hne0 h0).elim
          · exact h1
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hγν h).elim)]
          rcases zmod2_cases (D.parityBit γ (g ν)) with h0 | h1
          · have hnotmem : γ ∉ bad ν := by simp [bad, h0]
            have hzero : (∑ μ ∈ bad ν, if μ = γ then (1 : ZMod 2) else 0) = 0 :=
              Finset.sum_eq_zero fun μ hμ ↦
                ite_eq_right_iff.mpr fun heq ↦ (hnotmem (heq ▸ hμ)).elim
            rw [h0, hzero, add_zero]
          · have hmem : γ ∈ bad ν := by simp [bad, hγsp, hγν, h1]
            rw [Finset.sum_ite_eq' (bad ν) γ (fun _ ↦ (1 : ZMod 2)), ite_eq_left hmem, h1,
              zmod2_add_self]
      refine ⟨g', hg'_sw, hg'_noI, ?_, ?_, ?_⟩
      · intro ν hSν
        by_cases hcard : (upper ν).card = k
        · have hspν := hS_sp ν hSν
          have hpi := (D.hasPiDefect_iff_of_semiweb (hg_sw ν hSν) hspν).mp (hg_pi ν hSν)
          rw [D.hasPiDefect_iff_of_semiweb (hg'_sw ν hSν) hspν]
          refine ⟨hpi.1, ?_, ?_⟩
          · intro hpar
            have h0 := (D.condParityAt_iff_parityBit_eq_zero (hg'_sw ν hSν) hspν).mp hpar
            rw [hpar_g' hSν hcard ν hspν, ite_eq_left rfl] at h0
            exact (by decide : (1 : ZMod 2) ≠ 0) h0
          · by_cases hcl : IsCliffordPhase (D.phase ν)
            · exact .inl hcl
            · right
              have hnoOpp := hpi.2.2.resolve_left hcl
              simp only [g', hSν, hcard, and_self, ↓reduceIte]
              apply noOppSupport_mul hspν hnoOpp
              intro e he hopp
              obtain ⟨μ, hμL, hμopp⟩ := exists_factor_hasOppSupport_of_list_prod hspν _ g hopp
              obtain ⟨hSμ, hle, hne⟩ := hbad_mem hSν (Finset.mem_toList.mp hμL)
              have hfull := fullOpp_of_exists_opp_of_semiweb (hg_sw μ hSμ) hspν he hμopp
              have hdef : D.HasDefect (g μ) ν :=
                (D.hasDefect_iff_of_semiweb (hg_sw μ hSμ) hspν).mpr
                  ⟨hpi.1, .inr ⟨hfull, hcl⟩⟩
              exact hne (hle_antisymm μ ν hSμ hSν (hg_def μ hSμ ν hdef).2 hle)
        · simp only [g', hSν, hcard, and_false, ↓reduceIte]; exact hg_pi ν hSν
      · intro ν hSν γ hdef
        by_cases hcard : (upper ν).card = k
        · have hγsp : D.IsSpider γ := by
            rcases D.isSpider_or_isHGate γ with hsp | hh
            · exact hsp
            · exact (D.not_hasDefect_H_of_semiweb (hg'_sw ν hSν) hh hdef).elim
          by_cases hγν : γ = ν
          · subst hγν; exact ⟨hSν, hle_refl γ hSν⟩
          · have hpar0 : D.parityBit γ (g' ν) = 0 := by
              rw [hpar_g' hSν hcard γ hγsp, ite_eq_right_iff.mpr (fun h ↦ (hγν h).elim)]
            have hpar : D.CondParityAt γ (g' ν) :=
              (D.condParityAt_iff_parityBit_eq_zero (hg'_sw ν hSν) hγsp).mpr hpar0
            obtain ⟨hneγ, hcond⟩ := (D.hasDefect_iff_of_semiweb (hg'_sw ν hSν) hγsp).mp hdef
            obtain ⟨hfull, hnotCl⟩ := hcond.resolve_left (not_not.mpr hpar)
            obtain ⟨e, he⟩ := hneγ
            have hopp := hfull e he
            simp only [g', hSν, hcard, and_self, ↓reduceIte] at hopp
            by_cases h1 : D.hasOppSupport γ (g ν) e
            · have hfull1 := fullOpp_of_exists_opp_of_semiweb (hg_sw ν hSν) hγsp he h1
              exact hg_def ν hSν γ ((D.hasDefect_iff_of_semiweb (hg_sw ν hSν) hγsp).mpr
                ⟨⟨e, he⟩, .inr ⟨hfull1, hnotCl⟩⟩)
            · have hprod_opp : D.hasOppSupport γ ((bad ν).toList.map g).prod e := by
                rcases (D.isSpider_iff γ).mp hγsp with hZ | hX
                · rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, not_not] at h1
                  rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, PauliOp.xVec_mul, Pi.add_apply,
                    h1, zero_add] at hopp
                  rwa [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero]
                · rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, not_not] at h1
                  rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, PauliOp.zVec_mul, Pi.add_apply,
                    h1, zero_add] at hopp
                  rwa [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero]
              obtain ⟨μ, hμL, hμopp⟩ :=
                exists_factor_hasOppSupport_of_list_prod hγsp _ g hprod_opp
              obtain ⟨hSμ, hleνμ, _⟩ := hbad_mem hSν (Finset.mem_toList.mp hμL)
              have hfullμ := fullOpp_of_exists_opp_of_semiweb (hg_sw μ hSμ) hγsp he hμopp
              obtain ⟨hSγ, hleμγ⟩ := hg_def μ hSμ γ
                ((D.hasDefect_iff_of_semiweb (hg_sw μ hSμ) hγsp).mpr
                  ⟨⟨e, he⟩, .inr ⟨hfullμ, hnotCl⟩⟩)
              exact ⟨hSγ, hle_trans ν μ γ hSν hSμ hSγ hleνμ hleμγ⟩
        · simp only [g', hSν, hcard, and_false, ↓reduceIte] at hdef
          exact hg_def ν hSν γ hdef
      · intro ν hSν hlt γ hγsp hγν
        by_cases hcard : (upper ν).card = k
        · exact (D.condParityAt_iff_parityBit_eq_zero (hg'_sw ν hSν) hγsp).mpr
            (by rw [hpar_g' hSν hcard γ hγsp, ite_eq_right_iff.mpr (fun h ↦ (hγν h).elim)])
        · simp only [g', hSν, hcard, and_false, ↓reduceIte]
          exact hg_foc ν hSν (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hcard) γ hγsp hγν
  obtain ⟨f', hf'_sw, hf'_noI, hf'_pi, hf'_def, hf'_foc⟩ := hind (Fintype.card D.Node + 1)
  refine ⟨f', hf'_sw, hf'_noI, hf'_pi, hf'_def, fun ν hSν ↦ hf'_foc ν hSν ?_⟩
  exact Nat.lt_succ_of_le (Finset.card_le_univ (upper ν))

/-- Focus a single semiweb `w` (whose defects lie in `S`) using a focused flow family `f'`. -/
private theorem focus_single_semiweb {D : ZXDiagram.{u} n m}
    (S : D.Node → Prop)
    (f' : D.Node → PauliOp D.Wire)
    (hf'_sw : ∀ ν, S ν → D.IsPauliSemiweb (f' ν))
    (hf'_noI : ∀ ν, S ν → D.noInputSupport (f' ν))
    (hf'_pi : ∀ ν, S ν → D.HasPiDefect (f' ν) ν)
    (hf'_def : ∀ ν, S ν → ∀ ν', D.HasDefect (f' ν) ν' → S ν')
    (hf'_foc : ∀ ν, S ν → ∀ ν', D.IsSpider ν' → ν' ≠ ν → D.CondParityAt ν' (f' ν))
    (w : PauliOp D.Wire) (hw_sw : D.IsPauliSemiweb w)
    (hw_def : ∀ ν, D.HasDefect w ν → S ν) :
    ∃ w' : PauliOp D.Wire,
      D.IsPauliSemiweb w' ∧
      (∀ i, w'.symplecticVec (D.inputs i) = w.symplecticVec (D.inputs i)) ∧
      (∀ ν, D.HasDefect w' ν → S ν) ∧
      (∀ ν, D.IsSpider ν → D.CondParityAt ν w') := by
  classical
  let bad : Finset D.Node := Finset.univ.filter fun μ ↦ D.IsSpider μ ∧ D.parityBit μ w ≠ 0
  have hbad_S : ∀ μ ∈ bad, S μ := by
    intro μ hμ
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    have hnotPar : ¬ D.CondParityAt μ w := fun h ↦
      hμ.2 ((D.condParityAt_iff_parityBit_eq_zero hw_sw hμ.1).mp h)
    exact hw_def μ (hasDefect_of_not_condParityAt hw_sw hμ.1 hnotPar)
  let prod : PauliOp D.Wire := (bad.toList.map f').prod
  have hprod_sw : D.IsPauliSemiweb prod :=
    list_prod_isPauliSemiweb _ f' fun μ hμ ↦ hf'_sw μ (hbad_S μ (Finset.mem_toList.mp hμ))
  have hprod_noI : D.noInputSupport prod :=
    list_prod_noInputSupport _ f' fun μ hμ ↦ hf'_noI μ (hbad_S μ (Finset.mem_toList.mp hμ))
  let w' : PauliOp D.Wire := w * prod
  have hw'_sw : D.IsPauliSemiweb w' := hw_sw.mul hprod_sw
  have hw'_par : ∀ γ, D.IsSpider γ → D.CondParityAt γ w' := by
    intro γ hγsp
    rw [D.condParityAt_iff_parityBit_eq_zero hw'_sw hγsp,
      D.parityBit_mul_of_semiweb hw_sw hprod_sw hγsp,
      parityBit_list_prod _ f' (fun μ hμ ↦ hf'_sw μ (hbad_S μ (Finset.mem_toList.mp hμ))) hγsp]
    have hsum_eq : (bad.toList.map fun μ ↦ D.parityBit γ (f' μ)).sum =
        ∑ μ ∈ bad, D.parityBit γ (f' μ) := by
      rw [← List.sum_toFinset _ (Finset.nodup_toList bad)]
      congr 1; ext μ; simp
    have hterm : ∀ μ ∈ bad, D.parityBit γ (f' μ) = if μ = γ then 1 else 0 := by
      intro μ hμ
      have hSμ := hbad_S μ hμ
      by_cases hEq : μ = γ
      · subst hEq
        have hpi := (D.hasPiDefect_iff_of_semiweb (hf'_sw μ hSμ) hγsp).mp (hf'_pi μ hSμ)
        have hne0 : D.parityBit μ (f' μ) ≠ 0 := fun h0 ↦
          hpi.2.1 ((D.condParityAt_iff_parityBit_eq_zero (hf'_sw μ hSμ) hγsp).mpr h0)
        rcases zmod2_cases (D.parityBit μ (f' μ)) with h0 | h1
        · exact (hne0 h0).elim
        · simp [h1]
      · have hpar := hf'_foc μ hSμ γ hγsp (Ne.symm hEq)
        simp [hEq, (D.condParityAt_iff_parityBit_eq_zero (hf'_sw μ hSμ) hγsp).mp hpar]
    rw [hsum_eq, Finset.sum_congr rfl hterm]
    rcases zmod2_cases (D.parityBit γ w) with h0 | h1
    · have hnotmem : γ ∉ bad := by simp [bad, h0]
      have hzero : (∑ μ ∈ bad, if μ = γ then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun μ hμ ↦ ite_eq_right_iff.mpr fun heq ↦ (hnotmem (heq ▸ hμ)).elim
      rw [h0, hzero, add_zero]
    · have hmem : γ ∈ bad := by simp [bad, hγsp, h1]
      rw [Finset.sum_ite_eq' bad γ (fun _ ↦ (1 : ZMod 2)), ite_eq_left hmem, h1, zmod2_add_self]
  refine ⟨w', hw'_sw, fun i ↦ ?_, fun γ hdef ↦ ?_, hw'_par⟩
  · rw [PauliOp.symplecticVec_mul, Pi.add_apply, (D.noInputSupport_iff prod).mp hprod_noI i,
      add_zero]
  · have hγsp : D.IsSpider γ := by
      rcases D.isSpider_or_isHGate γ with hsp | hh
      · exact hsp
      · exact (D.not_hasDefect_H_of_semiweb hw'_sw hh hdef).elim
    obtain ⟨hneγ, hcond⟩ := (D.hasDefect_iff_of_semiweb hw'_sw hγsp).mp hdef
    obtain ⟨hfull, hnotCl⟩ := hcond.resolve_left (not_not.mpr (hw'_par γ hγsp))
    obtain ⟨e, he⟩ := hneγ
    have hopp := hfull e he
    by_cases h1 : D.hasOppSupport γ w e
    · have hfull1 := fullOpp_of_exists_opp_of_semiweb hw_sw hγsp he h1
      exact hw_def γ ((D.hasDefect_iff_of_semiweb hw_sw hγsp).mpr ⟨⟨e, he⟩, .inr ⟨hfull1, hnotCl⟩⟩)
    · have hprod_opp : D.hasOppSupport γ prod e := by
        rcases (D.isSpider_iff γ).mp hγsp with hZ | hX
        · rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, not_not] at h1
          rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, PauliOp.xVec_mul, Pi.add_apply,
            h1, zero_add] at hopp
          rwa [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero]
        · rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, not_not] at h1
          rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, PauliOp.zVec_mul, Pi.add_apply,
            h1, zero_add] at hopp
          rwa [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero]
      obtain ⟨μ, hμL, hμopp⟩ := exists_factor_hasOppSupport_of_list_prod hγsp _ f' hprod_opp
      have hSμ := hbad_S μ (Finset.mem_toList.mp hμL)
      have hfullμ := fullOpp_of_exists_opp_of_semiweb (hf'_sw μ hSμ) hγsp he hμopp
      exact hf'_def μ hSμ γ ((D.hasDefect_iff_of_semiweb (hf'_sw μ hSμ) hγsp).mpr
        ⟨⟨e, he⟩, .inr ⟨hfullμ, hnotCl⟩⟩)

/-- **Theorem 4.6 (`thm:focused-zx-flow`, ZX-flow case)**: a ZX-diagram admits ZX-flow if and only
if it admits *focused* ZX-flow. -/
theorem hasZXFlow_iff_hasFocusedZXFlow (D : ZXDiagram.{u} n m) :
    D.HasZXFlow ↔ D.HasFocusedZXFlow := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨f', hf'_sw, hf'_noI, hf'_pi, hf'_def, hf'_foc⟩ :=
      focus_flow_family D.IsNonCliffordSpider (fun ν h ↦ ((D.isNonCliffordSpider_iff ν).mp h).1)
        F.le F.le_refl F.le_trans F.le_antisymm
        F.flow F.flow_semiweb F.flow_noInput F.flow_piDefect F.flow_defects
    have hlZ' : ∀ i, ∃ w', D.IsPauliSemiweb w' ∧ D.isInputZ i w' ∧
        (∀ ν, D.HasDefect w' ν → D.IsNonCliffordSpider ν) ∧
        (∀ ν, D.IsSpider ν → D.CondParityAt ν w') := fun i ↦ by
      obtain ⟨w', hsw, hin, hdef, hpar⟩ := focus_single_semiweb D.IsNonCliffordSpider f'
        hf'_sw hf'_noI hf'_pi (fun ν h ν' hd ↦ (hf'_def ν h ν' hd).1) hf'_foc
        (F.lZ i) (F.lZ_semiweb i) (F.lZ_defects i)
      refine ⟨w', hsw, (D.isInputZ_iff i w').mpr fun i' ↦ ?_, hdef, hpar⟩
      rw [hin i']; exact (D.isInputZ_iff i (F.lZ i)).mp (F.lZ_input i) i'
    have hlX' : ∀ i, ∃ w', D.IsPauliSemiweb w' ∧ D.isInputX i w' ∧
        (∀ ν, D.HasDefect w' ν → D.IsNonCliffordSpider ν) ∧
        (∀ ν, D.IsSpider ν → D.CondParityAt ν w') := fun i ↦ by
      obtain ⟨w', hsw, hin, hdef, hpar⟩ := focus_single_semiweb D.IsNonCliffordSpider f'
        hf'_sw hf'_noI hf'_pi (fun ν h ν' hd ↦ (hf'_def ν h ν' hd).1) hf'_foc
        (F.lX i) (F.lX_semiweb i) (F.lX_defects i)
      refine ⟨w', hsw, (D.isInputX_iff i w').mpr fun i' ↦ ?_, hdef, hpar⟩
      rw [hin i']; exact (D.isInputX_iff i (F.lX i)).mp (F.lX_input i) i'
    choose lZ' hlZ'_spec using hlZ'
    choose lX' hlX'_spec using hlX'
    refine ⟨{
      le := F.le
      le_refl := F.le_refl
      le_trans := F.le_trans
      le_antisymm := F.le_antisymm
      lZ := lZ'
      lX := lX'
      flow := f'
      lZ_semiweb := fun i ↦ (hlZ'_spec i).1
      lZ_input := fun i ↦ (hlZ'_spec i).2.1
      lZ_defects := fun i ↦ (hlZ'_spec i).2.2.1
      lX_semiweb := fun i ↦ (hlX'_spec i).1
      lX_input := fun i ↦ (hlX'_spec i).2.1
      lX_defects := fun i ↦ (hlX'_spec i).2.2.1
      flow_semiweb := hf'_sw
      flow_noInput := hf'_noI
      flow_piDefect := hf'_pi
      flow_defects := hf'_def
    }, ?_⟩
    exact ⟨fun i ↦ (hlZ'_spec i).2.2.2, fun i ↦ (hlX'_spec i).2.2.2, hf'_foc⟩
  · rintro ⟨F, _⟩; exact ⟨F⟩

/-- **Theorem 4.6 (`thm:focused-zx-flow`, strong ZX-flow case)**: a ZX-diagram admits strong
ZX-flow if and only if it admits *focused* strong ZX-flow. -/
theorem hasStrongZXFlow_iff_hasFocusedStrongZXFlow (D : ZXDiagram.{u} n m) :
    D.HasStrongZXFlow ↔ D.HasFocusedStrongZXFlow := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨f', hf'_sw, hf'_noI, hf'_pi, hf'_def, hf'_foc⟩ :=
      focus_flow_family D.IsSpider (fun _ h ↦ h)
        F.le F.le_refl F.le_trans F.le_antisymm
        F.flow F.flow_semiweb F.flow_noInput F.flow_piDefect F.flow_defects
    have hsp_of_def : ∀ {w}, D.IsPauliSemiweb w → ∀ ν, D.HasDefect w ν → D.IsSpider ν := by
      intro w hsw ν hdef
      rcases D.isSpider_or_isHGate ν with hsp | hh
      · exact hsp
      · exact (D.not_hasDefect_H_of_semiweb hsw hh hdef).elim
    have hlZ' : ∀ i, ∃ w', D.IsPauliSemiweb w' ∧ D.isInputZ i w' ∧
        (∀ ν, D.IsSpider ν → D.CondParityAt ν w') := fun i ↦ by
      obtain ⟨w', hsw, hin, _, hpar⟩ := focus_single_semiweb D.IsSpider f'
        hf'_sw hf'_noI hf'_pi (fun ν h ν' hd ↦ (hf'_def ν h ν' hd).1) hf'_foc
        (F.lZ i) (F.lZ_semiweb i) (hsp_of_def (F.lZ_semiweb i))
      refine ⟨w', hsw, (D.isInputZ_iff i w').mpr fun i' ↦ ?_, hpar⟩
      rw [hin i']; exact (D.isInputZ_iff i (F.lZ i)).mp (F.lZ_input i) i'
    have hlX' : ∀ i, ∃ w', D.IsPauliSemiweb w' ∧ D.isInputX i w' ∧
        (∀ ν, D.IsSpider ν → D.CondParityAt ν w') := fun i ↦ by
      obtain ⟨w', hsw, hin, _, hpar⟩ := focus_single_semiweb D.IsSpider f'
        hf'_sw hf'_noI hf'_pi (fun ν h ν' hd ↦ (hf'_def ν h ν' hd).1) hf'_foc
        (F.lX i) (F.lX_semiweb i) (hsp_of_def (F.lX_semiweb i))
      refine ⟨w', hsw, (D.isInputX_iff i w').mpr fun i' ↦ ?_, hpar⟩
      rw [hin i']; exact (D.isInputX_iff i (F.lX i)).mp (F.lX_input i) i'
    choose lZ' hlZ'_spec using hlZ'
    choose lX' hlX'_spec using hlX'
    refine ⟨{
      le := F.le
      le_refl := F.le_refl
      le_trans := F.le_trans
      le_antisymm := F.le_antisymm
      lZ := lZ'
      lX := lX'
      flow := f'
      lZ_semiweb := fun i ↦ (hlZ'_spec i).1
      lZ_input := fun i ↦ (hlZ'_spec i).2.1
      lX_semiweb := fun i ↦ (hlX'_spec i).1
      lX_input := fun i ↦ (hlX'_spec i).2.1
      flow_semiweb := hf'_sw
      flow_noInput := hf'_noI
      flow_piDefect := hf'_pi
      flow_defects := hf'_def
    }, ?_⟩
    exact ⟨fun i ↦ (hlZ'_spec i).2.2, fun i ↦ (hlX'_spec i).2.2, hf'_foc⟩
  · rintro ⟨F, _⟩; exact ⟨F⟩

/-- **Corollary 4.7 (`cor:strong-implies-weak`)**: every ZX-diagram admitting a strong ZX-flow
admits a ZX-flow. -/
theorem HasStrongZXFlow.toHasZXFlow {D : ZXDiagram.{u} n m} (h : D.HasStrongZXFlow) :
    D.HasZXFlow := by
  obtain ⟨F, hF⟩ := (D.hasStrongZXFlow_iff_hasFocusedStrongZXFlow).mp h
  have hnonCl_of_par : ∀ {w}, D.IsPauliSemiweb w → ∀ ν,
      (D.IsSpider ν → D.CondParityAt ν w) → D.HasDefect w ν → D.IsNonCliffordSpider ν := by
    intro w hsw ν hpar hdef
    have hsp : D.IsSpider ν := by
      rcases D.isSpider_or_isHGate ν with hsp | hh
      · exact hsp
      · exact (D.not_hasDefect_H_of_semiweb hsw hh hdef).elim
    obtain ⟨_, hcond⟩ := (D.hasDefect_iff_of_semiweb hsw hsp).mp hdef
    obtain ⟨_, hnotCl⟩ := hcond.resolve_left (not_not.mpr (hpar hsp))
    exact (D.isNonCliffordSpider_iff ν).mpr ⟨hsp, hnotCl⟩
  refine ⟨{
    le := F.le
    le_refl := fun ν hν ↦ F.le_refl ν ((D.isNonCliffordSpider_iff ν).mp hν).1
    le_trans := fun a b c ha hb hc ↦
      F.le_trans a b c ((D.isNonCliffordSpider_iff a).mp ha).1
        ((D.isNonCliffordSpider_iff b).mp hb).1 ((D.isNonCliffordSpider_iff c).mp hc).1
    le_antisymm := fun a b ha hb ↦
      F.le_antisymm a b ((D.isNonCliffordSpider_iff a).mp ha).1
        ((D.isNonCliffordSpider_iff b).mp hb).1
    lZ := F.lZ
    lX := F.lX
    flow := F.flow
    lZ_semiweb := F.lZ_semiweb
    lZ_input := F.lZ_input
    lZ_defects := fun i ν hdef ↦ hnonCl_of_par (F.lZ_semiweb i) ν (hF.1 i ν) hdef
    lX_semiweb := F.lX_semiweb
    lX_input := F.lX_input
    lX_defects := fun i ν hdef ↦ hnonCl_of_par (F.lX_semiweb i) ν (hF.2.1 i ν) hdef
    flow_semiweb := fun ν hν ↦ F.flow_semiweb ν ((D.isNonCliffordSpider_iff ν).mp hν).1
    flow_noInput := fun ν hν ↦ F.flow_noInput ν ((D.isNonCliffordSpider_iff ν).mp hν).1
    flow_piDefect := fun ν hν ↦ F.flow_piDefect ν ((D.isNonCliffordSpider_iff ν).mp hν).1
    flow_defects := fun ν hν ν' hdef ↦ by
      have hspν := ((D.isNonCliffordSpider_iff ν).mp hν).1
      have ⟨_, hle⟩ := F.flow_defects ν hspν ν' hdef
      by_cases hEq : ν' = ν
      · subst hEq; exact ⟨hν, hle⟩
      · exact ⟨hnonCl_of_par (F.flow_semiweb ν hspν) ν' (fun hsp ↦ hF.2.2 ν hspν ν' hsp hEq) hdef,
          hle⟩
  }⟩

end ZXDiagram

end Papers.arxiv_2603_09580
