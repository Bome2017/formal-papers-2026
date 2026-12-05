module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kozicki, Alex Kavvos, "Relational
   Dualities and Bisimulation", arXiv:2605.06533, https://arxiv.org/abs/2605.06533. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06533.RelationalThomasonBisim

/-!
# Worked Example: Bisimulation Between Buffer Systems and Separation Witnesses

This module formalizes Section 5.2 of Piotr Kozicki and Alex Kavvos, *Relational Dualities and
Bisimulation* (`arXiv:2605.06533`, `main.tex:1572-1680`), together with concrete non-degenerate
inhabitation and separation witnesses for all categories and relational properties introduced in
the paper.

## Main definitions

- `Papers.arxiv_2605_06533.BufferX` and `BufferY`: state spaces of the two-slot and three-slot
  natural-number buffer systems (`main.tex:1582-1614`).
- `Papers.arxiv_2605_06533.bufferFrameX`, `bufferFrameY`: the corresponding Kripke frames.
- `Papers.arxiv_2605_06533.bufferBisim`: the non-functional bisimulation between `bufferFrameX`
  and `bufferFrameY` (`main.tex:1615-1623`).

## Main results

- `Papers.arxiv_2605_06533.isBisimulation_bufferBisim`: `bufferBisim` is a bisimulation.
- `Papers.arxiv_2605_06533.not_functional_bufferBisim`: `bufferBisim` is not the graph of any
  function (`main.tex:1622-1623`).
- `Papers.arxiv_2605_06533.buffer_diamond_emptyX`, `buffer_box_emptyX`,
  `buffer_diamond_emptyY`, `buffer_box_emptyY`, `buffer_left_sim_fullY`,
  `buffer_right_sim_fullY`: the six background-theory facts (`main.tex:1630-1643`).
- `Papers.arxiv_2605_06533.buffer_main_derivation`: the derived modal judgment
  `(◆ L_n ∪ ◆ R_n) ~[L(Q)] empty_Y` (`main.tex:1647-1680`).
- `Papers.arxiv_2605_06533.exists_simulation_not_bisimulation` and
  `Papers.arxiv_2605_06533.exists_frameHom_not_open`: separation witnesses showing strictness
  of the inclusions `FrmOpen ⊂ Frm`, `FrmBisim ⊂ FrmSim`, and `CABAOBisim ⊂ CABAOSim`.
-/

public section

namespace Papers.arxiv_2605_06533

open CategoryTheory
open scoped SetRel

/-! ## Section 5.2: Buffer Systems with Internal Branching -/

/-- State space of the two-slot buffer system `X` (`main.tex:1582-1585`). -/
inductive BufferX : Type where
  /-- The empty buffer state `empty_X`. -/
  | emptyX : BufferX
  /-- The left slot holding `n : ℕ`. -/
  | leftX : ℕ → BufferX
  /-- The right slot holding `n : ℕ`. -/
  | rightX : ℕ → BufferX
  deriving DecidableEq

/-- State space of the three-slot buffer system `Y` (`main.tex:1596-1599`). -/
inductive BufferY : Type where
  /-- The empty buffer state `empty_Y`. -/
  | emptyY : BufferY
  /-- Slot `A` holding `n : ℕ`. -/
  | slotA : ℕ → BufferY
  /-- Slot `B` holding `n : ℕ`. -/
  | slotB : ℕ → BufferY
  /-- Slot `C` holding `n : ℕ`. -/
  | slotC : ℕ → BufferY
  deriving DecidableEq

/-- Transition relation `→_X` on `BufferX` (`main.tex:1587-1595`). -/
def bufferRelX : SetRel BufferX BufferX :=
  {p : BufferX × BufferX |
    (∃ n : ℕ, p = (.emptyX, .leftX n)) ∨
    (∃ n : ℕ, p = (.emptyX, .rightX n)) ∨
    (∃ n : ℕ, p = (.leftX n, .emptyX)) ∨
    (∃ n : ℕ, p = (.rightX n, .emptyX))}

/-- Transition relation `→_Y` on `BufferY` (`main.tex:1600-1614`). -/
def bufferRelY : SetRel BufferY BufferY :=
  {p : BufferY × BufferY |
    (∃ n : ℕ, p = (.emptyY, .slotA n)) ∨
    (∃ n : ℕ, p = (.emptyY, .slotB n)) ∨
    (∃ n : ℕ, p = (.emptyY, .slotC n)) ∨
    (∃ n : ℕ, p = (.slotA n, .emptyY)) ∨
    (∃ n : ℕ, p = (.slotB n, .emptyY)) ∨
    (∃ n : ℕ, p = (.slotC n, .emptyY))}

/-- The two-slot buffer Kripke frame `(X, →_X)`. -/
@[expose]
def bufferFrameX : KripkeFrm.{0} :=
  KripkeFrm.of BufferX bufferRelX

/-- The three-slot buffer Kripke frame `(Y, →_Y)`. -/
@[expose]
def bufferFrameY : KripkeFrm.{0} :=
  KripkeFrm.of BufferY bufferRelY

/-- Predicate `F_X(n) = {L(n), R(n)}` of full states in `X` holding `n` (`main.tex:1620`). -/
def fullX (n : ℕ) : Set BufferX :=
  {BufferX.leftX n, BufferX.rightX n}

/-- Predicate `F_Y(n) = {A(n), B(n), C(n)}` of full states in `Y` holding `n`
(`main.tex:1620-1621`). -/
def fullY (n : ℕ) : Set BufferY :=
  {BufferY.slotA n, BufferY.slotB n, BufferY.slotC n}

/-- Singleton predicate `empty_X = {emptyX}` (`main.tex:1626`). -/
def emptyXPred : Set BufferX :=
  {BufferX.emptyX}

/-- Singleton predicate `L_n = {leftX n}` (`main.tex:1626-1627`). -/
def leftPred (n : ℕ) : Set BufferX :=
  {BufferX.leftX n}

/-- Singleton predicate `R_n = {rightX n}` (`main.tex:1627`). -/
def rightPred (n : ℕ) : Set BufferX :=
  {BufferX.rightX n}

/-- Singleton predicate `empty_Y = {emptyY}` (`main.tex:1628`). -/
def emptyYPred : Set BufferY :=
  {BufferY.emptyY}

/-- The non-functional bisimulation `Q : X ↛ Y` relating empty states and full states holding the
same natural number (`main.tex:1615-1623`). -/
def bufferBisim : SetRel BufferX BufferY :=
  {p : BufferX × BufferY |
    p = (.emptyX, .emptyY) ∨ ∃ n : ℕ, p.1 ∈ fullX n ∧ p.2 ∈ fullY n}

/-- `bufferBisim` is a bisimulation between `bufferFrameX` and `bufferFrameY`
(`main.tex:1615-1623`). -/
theorem isBisimulation_bufferBisim :
    IsBisimulation bufferRelX bufferRelY bufferBisim := by
  refine isBisimulation_iff.mpr ⟨isSimulation_of_forall ?_,
    isCosimulation_iff.mpr (isSimulation_of_forall ?_)⟩
  · rintro x y x' hxy hxx'
    rcases hxy with hEmp | ⟨n, hxFull, hyFull⟩
    · injection hEmp with hx hy
      subst hx; subst hy
      rcases hxx' with ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
      · injection h with _ hx'; subst hx'
        exact ⟨.slotA n, Or.inl ⟨n, rfl⟩, Or.inr ⟨n, Or.inl rfl, Or.inl rfl⟩⟩
      · injection h with _ hx'; subst hx'
        exact ⟨.slotA n, Or.inl ⟨n, rfl⟩, Or.inr ⟨n, Or.inr rfl, Or.inl rfl⟩⟩
      · injection h with h0 _; cases h0
      · injection h with h0 _; cases h0
    · rcases hxFull with rfl | rfl <;>
      · rcases hxx' with ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩
        · injection h with h0 _; cases h0
        · injection h with h0 _; cases h0
        · injection h with _ hx'; subst hx'
          rcases hyFull with rfl | rfl | rfl
          · exact ⟨.emptyY, Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))), Or.inl rfl⟩
          · exact ⟨.emptyY, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)))), Or.inl rfl⟩
          · exact ⟨.emptyY, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, rfl⟩)))), Or.inl rfl⟩
        · injection h with _ hx'; subst hx'
          rcases hyFull with rfl | rfl | rfl
          · exact ⟨.emptyY, Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))), Or.inl rfl⟩
          · exact ⟨.emptyY, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)))), Or.inl rfl⟩
          · exact ⟨.emptyY, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, rfl⟩)))), Or.inl rfl⟩
  · rintro y x y' hyx hyy'
    rcases hyx with hEmp | ⟨n, hxFull, hyFull⟩
    · injection hEmp with hx hy
      subst hx; subst hy
      rcases hyy' with ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
      · injection h with _ hy'; subst hy'
        exact ⟨.leftX n, Or.inl ⟨n, rfl⟩, Or.inr ⟨n, Or.inl rfl, Or.inl rfl⟩⟩
      · injection h with _ hy'; subst hy'
        exact ⟨.leftX n, Or.inl ⟨n, rfl⟩, Or.inr ⟨n, Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩
      · injection h with _ hy'; subst hy'
        exact ⟨.leftX n, Or.inl ⟨n, rfl⟩, Or.inr ⟨n, Or.inl rfl, Or.inr (Or.inr rfl)⟩⟩
      · injection h with h0 _; cases h0
      · injection h with h0 _; cases h0
      · injection h with h0 _; cases h0
    · rcases hyFull with rfl | rfl | rfl <;>
      · rcases hyy' with ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩
        · injection h with h0 _; cases h0
        · injection h with h0 _; cases h0
        · injection h with h0 _; cases h0
        · injection h with _ hy'; subst hy'
          rcases hxFull with rfl | rfl
          · exact ⟨.emptyX, Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)), Or.inl rfl⟩
          · exact ⟨.emptyX, Or.inr (Or.inr (Or.inr ⟨n, rfl⟩)), Or.inl rfl⟩
        · injection h with _ hy'; subst hy'
          rcases hxFull with rfl | rfl
          · exact ⟨.emptyX, Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)), Or.inl rfl⟩
          · exact ⟨.emptyX, Or.inr (Or.inr (Or.inr ⟨n, rfl⟩)), Or.inl rfl⟩
        · injection h with _ hy'; subst hy'
          rcases hxFull with rfl | rfl
          · exact ⟨.emptyX, Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)), Or.inl rfl⟩
          · exact ⟨.emptyX, Or.inr (Or.inr (Or.inr ⟨n, rfl⟩)), Or.inl rfl⟩

/-- `bufferBisim` is genuinely non-functional (`main.tex:1622-1623`). -/
theorem not_functional_bufferBisim :
    ¬ ∃ f : BufferX → BufferY, f.graph = bufferBisim := by
  rintro ⟨f, hf⟩
  have hA : BufferX.leftX 0 ~[bufferBisim] BufferY.slotA 0 :=
    Or.inr ⟨0, Or.inl rfl, Or.inl rfl⟩
  have hB : BufferX.leftX 0 ~[bufferBisim] BufferY.slotB 0 :=
    Or.inr ⟨0, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  rw [← hf] at hA hB
  have hEqA : f (.leftX 0) = .slotA 0 := hA
  have hEqB : f (.leftX 0) = .slotB 0 := hB
  have hcontra : BufferY.slotA 0 = BufferY.slotB 0 := hEqA.symm.trans hEqB
  cases hcontra

/-- Background theory fact 1 (`main.tex:1632`): `◆ empty_X = ⋃ n, F_X(n)`. -/
theorem buffer_diamond_emptyX :
    frameDiamond bufferRelX emptyXPred = ⋃ n : ℕ, fullX n := by
  ext w
  simp only [SetRel.mem_image, emptyXPred, Set.mem_singleton_iff, exists_eq_left, Set.mem_iUnion,
    fullX, Set.mem_insert_iff]
  constructor
  · rintro (⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩)
    · injection h with _ hw; subst hw; exact ⟨n, Or.inl rfl⟩
    · injection h with _ hw; subst hw; exact ⟨n, Or.inr rfl⟩
    · injection h with h0 _; cases h0
    · injection h with h0 _; cases h0
  · rintro ⟨n, rfl | rfl⟩
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr (Or.inl ⟨n, rfl⟩)

/-- Background theory fact 2 (`main.tex:1634`): `□ empty_X = ⋃ n, F_X(n)`. -/
theorem buffer_box_emptyX :
    frameBox bufferRelX emptyXPred = ⋃ n : ℕ, fullX n := by
  ext w
  simp only [SetRel.mem_core, emptyXPred, Set.mem_singleton_iff, Set.mem_iUnion, fullX,
    Set.mem_insert_iff]
  cases w with
  | emptyX =>
    constructor
    · intro h
      have h0 : BufferX.leftX 0 = BufferX.emptyX := h (Or.inl ⟨0, rfl⟩)
      cases h0
    · rintro ⟨n, h | h⟩ <;> cases h
  | leftX n =>
    constructor
    · intro _; exact ⟨n, Or.inl rfl⟩
    · intro _ v hv
      rcases hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      rfl
  | rightX n =>
    constructor
    · intro _; exact ⟨n, Or.inr rfl⟩
    · intro _ v hv
      rcases hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      rfl

/-- Background theory fact 3 (`main.tex:1638`): `◆ empty_Y = ⋃ n, F_Y(n)`. -/
theorem buffer_diamond_emptyY :
    frameDiamond bufferRelY emptyYPred = ⋃ n : ℕ, fullY n := by
  ext w
  simp only [SetRel.mem_image, emptyYPred, Set.mem_singleton_iff, exists_eq_left, Set.mem_iUnion,
    fullY, Set.mem_insert_iff]
  constructor
  · rintro (⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩)
    · injection h with _ hw; subst hw; exact ⟨n, Or.inl rfl⟩
    · injection h with _ hw; subst hw; exact ⟨n, Or.inr (Or.inl rfl)⟩
    · injection h with _ hw; subst hw; exact ⟨n, Or.inr (Or.inr rfl)⟩
    · injection h with h0 _; cases h0
    · injection h with h0 _; cases h0
    · injection h with h0 _; cases h0
  · rintro ⟨n, rfl | rfl | rfl⟩
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr (Or.inl ⟨n, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))

/-- Background theory fact 4 (`main.tex:1640`): `□ empty_Y = ⋃ n, F_Y(n)`. -/
theorem buffer_box_emptyY :
    frameBox bufferRelY emptyYPred = ⋃ n : ℕ, fullY n := by
  ext w
  simp only [SetRel.mem_core, emptyYPred, Set.mem_singleton_iff, Set.mem_iUnion, fullY,
    Set.mem_insert_iff]
  cases w with
  | emptyY =>
    constructor
    · intro h
      have h0 : BufferY.slotA 0 = BufferY.emptyY := h (Or.inl ⟨0, rfl⟩)
      cases h0
    · rintro ⟨n, h | h | h⟩ <;> cases h
  | slotA n =>
    constructor
    · intro _; exact ⟨n, Or.inl rfl⟩
    · intro _ v hv
      rcases hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      rfl
  | slotB n =>
    constructor
    · intro _; exact ⟨n, Or.inr (Or.inl rfl)⟩
    · intro _ v hv
      rcases hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      rfl
  | slotC n =>
    constructor
    · intro _; exact ⟨n, Or.inr (Or.inr rfl)⟩
    · intro _ v hv
      rcases hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      rfl

/-- Background theory fact 5 (`main.tex:1636`): `L_n ~[L(Q)] F_Y(n)`. -/
theorem buffer_left_sim_fullY (n : ℕ) :
    leftPred n ~[lowerRel bufferBisim] fullY n := by
  rw [mem_lowerRel]
  rintro x rfl
  exact ⟨.slotA n, Or.inl rfl, Or.inr ⟨n, Or.inl rfl, Or.inl rfl⟩⟩

/-- Background theory fact 6 (`main.tex:1642`): `R_n ~[L(Q)] F_Y(n)`. -/
theorem buffer_right_sim_fullY (n : ℕ) :
    rightPred n ~[lowerRel bufferBisim] fullY n := by
  rw [mem_lowerRel]
  rintro x rfl
  exact ⟨.slotA n, Or.inl rfl, Or.inr ⟨n, Or.inr rfl, Or.inl rfl⟩⟩

/-- **Worked Example Derivation (`main.tex:1647-1680`)**:
`(◆ L_n ∪ ◆ R_n) ~[L(Q)] empty_Y`, proved following the paper's exact derivation tree via
consequence, `□`-to-`◆`, and left disjunction. -/
theorem buffer_main_derivation (n : ℕ) :
    (frameDiamond bufferRelX (leftPred n) ∪ frameDiamond bufferRelX (rightPred n))
      ~[lowerRel bufferBisim] emptyYPred := by
  have hSub : fullY n ⊆ frameBox bufferRelY emptyYPred := by
    rw [buffer_box_emptyY]
    exact Set.subset_iUnion fullY n
  have hL : frameDiamond bufferRelX (leftPred n) ~[lowerRel bufferBisim] emptyYPred :=
    simulates_box_to_diamond isBisimulation_bufferBisim.isSimulation
      (simulates_consequence le_rfl (buffer_left_sim_fullY n) hSub)
  have hR : frameDiamond bufferRelX (rightPred n) ~[lowerRel bufferBisim] emptyYPred :=
    simulates_box_to_diamond isBisimulation_bufferBisim.isSimulation
      (simulates_consequence le_rfl (buffer_right_sim_fullY n) hSub)
  exact simulates_or_left hL hR

/-- Concrete infinite-state non-functional morphism witness in `FrmBisim` and `CABAOBisim`. -/
def bufferBisimMorphism :
    FrmBisim.of bufferFrameX ⟶ FrmBisim.of bufferFrameY :=
  ⟨bufferBisim, isBisimulation_bufferBisim⟩

/-- The induced bisimulatory relation in `CABAOBisim`. -/
theorem isBisimulatory_lowerRel_bufferBisim :
    IsBisimulatory (CABAOObj.ofKripkeFrm bufferFrameX) (CABAOObj.ofKripkeFrm bufferFrameY)
      (lowerRel bufferBisim) :=
  (lowerBisimFunctor.map bufferBisimMorphism).isBisimulatory

/-! ## Separation Witnesses Between the Categories -/

/-- Separation witness: there exist Kripke frames and a simulation between them that is not a
bisimulation (separating `FrmBisim` from `FrmSim`, and `CABAOBisim` from `CABAOSim`). -/
theorem exists_simulation_not_bisimulation :
    ∃ (F G : KripkeFrm.{0}) (Q : SetRel F G),
      IsSimulation F.rel G.rel Q ∧ ¬ IsBisimulation F.rel G.rel Q := by
  let F : KripkeFrm.{0} := KripkeFrm.of Bool ∅
  let G : KripkeFrm.{0} := KripkeFrm.of Bool {(false, true)}
  let Q : SetRel Bool Bool := {(false, false)}
  refine ⟨F, G, Q, ?_, ?_⟩
  · exact isSimulation_of_forall fun _ _ _ _ hxx' ↦ False.elim hxx'
  · intro hBisim
    obtain ⟨x', hxx', _⟩ :=
      (isCosimulation_iff.mp hBisim.isCosimulation).apply
        (show (false, false) ∈ Q.inv from rfl) (show (false, true) ∈ G.rel from rfl)
    exact False.elim hxx'

/-- Separation witness: there exist Kripke frames and a frame morphism that is not open
(separating `FrmOpen` from `KripkeFrm`, and `CABAO` from `CABAOW`). -/
theorem exists_frameHom_not_open :
    ∃ (F G : KripkeFrm.{0}) (f : F → G),
      IsFrameHom F.rel G.rel f ∧ ¬ IsOpenFrameHom F.rel G.rel f := by
  let F : KripkeFrm.{0} := KripkeFrm.of Bool ∅
  let G : KripkeFrm.{0} := KripkeFrm.of Bool {(false, true)}
  refine ⟨F, G, id, isFrameHom_of_forall (fun _ _ h ↦ False.elim h), ?_⟩
  intro hOpen
  obtain ⟨x', hxx', _⟩ := hOpen.open_lift (x := false) (y' := true) rfl
  exact False.elim hxx'

end Papers.arxiv_2605_06533
