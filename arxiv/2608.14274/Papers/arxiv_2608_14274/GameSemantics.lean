module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoláš Janota, Joao Marques-Silva,
   "Solving QBF by Clause Selection", arXiv:2608.14274, https://arxiv.org/abs/2608.14274.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14274.Defs

/-!
# Game-Theoretic Semantics and Clause-Selection Transitions (`arXiv:2608.14274`)

This module formalizes the two-player game view of closed PQCNF formulas, winning strategies for
the existential and universal players, monotone clause selection across quantification levels, and
the early loss rules of Section 4 (`sec:qbf`, `main.tex:384-457`).

## Main definitions

* `ExistsStrategy`, `ForallStrategy`, `playOutcome`: two-player QBF game strategies and plays
  (`main.tex:384-398`).
* `ExistsStrategy.IsWinning`, `ForallStrategy.IsWinning`: winning strategies for $\exists$ and
  $\forall$.
* `nextSelected`: monotone clause-selection transition at level $k$ (`main.tex:426-442`).
* `WinExists`: game-theoretic winning predicate $\mathrm{Win}_\exists(k, S)$ starting from
  quantification level $k$ with active clause set $S$.

## Main results

* `isTrue_iff_exists_winningStrategy`, `not_isTrue_iff_forall_winningStrategy`: a closed PQCNF is
  true iff $\exists$ has a winning strategy, and false iff $\forall$ has a winning strategy
  (`main.tex:397-398`).
* `isTrue_iff_winExists_zero`: exact equivalence between `PQCNF.IsTrue` (via `Cslib.Logic.PL.QBF`)
  and `WinExists F 0 F.matrix`.
* `winExists_mono`, `winExists_empty`, `not_winExists_of_no_later_lit`,
  `not_winExists_of_no_later_exists_lit`: monotonicity and both early loss rules
  (`main.tex:444-457`).
* `example2_exists_winningStrategy`, `example3_forall_winningStrategy`: formal verification of
  Examples 2 and 3 from Section 4 (`main.tex:399-420`).
-/

public section

namespace Papers.arxiv_2608_14274

open Cslib.Logic.PL

section Strategies

variable {V : Type*} [DecidableEq V]

/-- Update an assignment `σ` on a finite block `X` according to a local block assignment `m`. -/
def updateBlock (X : Finset V) (m : X → Bool) (σ : V → Bool) : V → Bool :=
  fun v => if hv : v ∈ X then m ⟨v, hv⟩ else σ v

/-- `updateBlock X m σ` agrees with `σ` outside `X`. -/
theorem updateBlock_of_notMem {X : Finset V} (m : X → Bool) (σ : V → Bool) {v : V}
    (hv : v ∉ X) : updateBlock X m σ v = σ v := by
  simp [updateBlock, hv]

/-- `updateBlock X m σ` agrees with `m` on `X`. -/
theorem updateBlock_of_mem {X : Finset V} (m : X → Bool) (σ : V → Bool) {v : V}
    (hv : v ∈ X) : updateBlock X m σ v = m ⟨v, hv⟩ := by
  simp [updateBlock, hv]

/-- A strategy for the existential player along a quantifier prefix `bs` (`main.tex:384-398`). -/
inductive ExistsStrategy (V : Type*) : List (Block V) → Type _
  /-- Base strategy at the end of the prefix. -/
  | nil : ExistsStrategy V []
  /-- At an existential block `X`, play a concrete assignment `move : X → Bool`. -/
  | exists_ {X : Finset V} {bs : List (Block V)}
      (move : X → Bool) (cont : ExistsStrategy V bs) :
      ExistsStrategy V (⟨.exists_, X⟩ :: bs)
  /-- At a universal block `X`, branch on the universal player's move `X → Bool`. -/
  | forall_ {X : Finset V} {bs : List (Block V)}
      (resp : (X → Bool) → ExistsStrategy V bs) :
      ExistsStrategy V (⟨.forall_, X⟩ :: bs)

/-- A strategy for the universal player along a quantifier prefix `bs` (`main.tex:384-398`). -/
inductive ForallStrategy (V : Type*) : List (Block V) → Type _
  /-- Base strategy at the end of the prefix. -/
  | nil : ForallStrategy V []
  /-- At an existential block `X`, branch on the existential player's move `X → Bool`. -/
  | exists_ {X : Finset V} {bs : List (Block V)}
      (resp : (X → Bool) → ForallStrategy V bs) :
      ForallStrategy V (⟨.exists_, X⟩ :: bs)
  /-- At a universal block `X`, play a concrete assignment `move : X → Bool`. -/
  | forall_ {X : Finset V} {bs : List (Block V)}
      (move : X → Bool) (cont : ForallStrategy V bs) :
      ForallStrategy V (⟨.forall_, X⟩ :: bs)

/-- The accumulated Boolean assignment produced by playing `es` against `fs` starting from `σ`. -/
def playOutcome : {bs : List (Block V)} →
    ExistsStrategy V bs → ForallStrategy V bs → (V → Bool) → (V → Bool)
  | [], .nil, .nil, σ => σ
  | ⟨.exists_, X⟩ :: _, .exists_ m cont, .exists_ resp, σ =>
      playOutcome cont (resp m) (updateBlock X m σ)
  | ⟨.forall_, X⟩ :: _, .forall_ resp, .forall_ m cont, σ =>
      playOutcome (resp m) cont (updateBlock X m σ)

/-- An existential strategy `es` is winning for `F` if every play against any universal strategy
satisfies the matrix (`main.tex:394-397`). -/
def ExistsStrategy.IsWinning (F : PQCNF V) (es : ExistsStrategy V F.prefixBlocks) : Prop :=
  ∀ fs : ForallStrategy V F.prefixBlocks, F.matrix.Sat (playOutcome es fs (fun _ => false))

/-- A universal strategy `fs` is winning for `F` if every play against any existential strategy
falsifies the matrix (`main.tex:396-398`). -/
def ForallStrategy.IsWinning (F : PQCNF V) (fs : ForallStrategy V F.prefixBlocks) : Prop :=
  ∀ es : ExistsStrategy V F.prefixBlocks, ¬ F.matrix.Sat (playOutcome es fs (fun _ => false))

private theorem evalBlocks_iff_exists_strategy (bs : List (Block V)) (φ : ClauseSet V)
    (σ : V → Bool) :
    PQCNF.evalBlocks bs σ φ ↔
      ∃ es : ExistsStrategy V bs, ∀ fs : ForallStrategy V bs, φ.Sat (playOutcome es fs σ) := by
  induction bs generalizing σ with
  | nil =>
    rw [PQCNF.evalBlocks_nil]
    constructor
    · intro h
      exact ⟨.nil, fun fs => by cases fs; exact h⟩
    · rintro ⟨es, h⟩
      cases es
      exact h .nil
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    cases q with
    | exists_ =>
      rw [PQCNF.evalBlocks_cons_exists]
      constructor
      · rintro ⟨τ, hagree, heval⟩
        let m : X → Bool := fun x => τ x.1
        have hupd : updateBlock X m σ = τ := by
          funext v
          by_cases hv : v ∈ X
          · simp [updateBlock, m, hv]
          · simp [updateBlock, hv, hagree v hv]
        rw [← hupd] at heval
        obtain ⟨cont, hcont⟩ := (ih (updateBlock X m σ)).mp heval
        refine ⟨.exists_ m cont, fun fs => ?_⟩
        cases fs with
        | exists_ resp => exact hcont (resp m)
      · rintro ⟨es, hes⟩
        cases es with
        | exists_ m cont =>
          refine ⟨updateBlock X m σ, fun v hv => updateBlock_of_notMem m σ hv, ?_⟩
          exact (ih (updateBlock X m σ)).mpr ⟨cont, fun fs => hes (.exists_ fun _ => fs)⟩
    | forall_ =>
      rw [PQCNF.evalBlocks_cons_forall]
      constructor
      · intro hall
        have hchoice : ∀ m : X → Bool,
            ∃ es : ExistsStrategy V bs,
              ∀ fs : ForallStrategy V bs, φ.Sat (playOutcome es fs (updateBlock X m σ)) := by
          intro m
          exact (ih (updateBlock X m σ)).mp (hall (updateBlock X m σ)
            fun v hv => updateBlock_of_notMem m σ hv)
        refine ⟨.forall_ fun m => Classical.choose (hchoice m), fun fs => ?_⟩
        cases fs with
        | forall_ m cont => exact Classical.choose_spec (hchoice m) cont
      · rintro ⟨es, hes⟩ τ hagree
        cases es with
        | forall_ resp =>
          let m : X → Bool := fun x => τ x.1
          have hupd : updateBlock X m σ = τ := by
            funext v
            by_cases hv : v ∈ X
            · simp [updateBlock, m, hv]
            · simp [updateBlock, hv, hagree v hv]
          rw [← hupd]
          exact (ih (updateBlock X m σ)).mpr ⟨resp m, fun fs => hes (.forall_ m fs)⟩

private theorem not_evalBlocks_iff_forall_strategy (bs : List (Block V)) (φ : ClauseSet V)
    (σ : V → Bool) :
    ¬ PQCNF.evalBlocks bs σ φ ↔
      ∃ fs : ForallStrategy V bs, ∀ es : ExistsStrategy V bs, ¬ φ.Sat (playOutcome es fs σ) := by
  induction bs generalizing σ with
  | nil =>
    rw [PQCNF.evalBlocks_nil]
    constructor
    · intro h
      exact ⟨.nil, fun es => by cases es; exact h⟩
    · rintro ⟨fs, h⟩
      cases fs
      exact h .nil
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    cases q with
    | exists_ =>
      rw [PQCNF.evalBlocks_cons_exists]
      simp only [not_exists, not_and]
      constructor
      · intro hall
        have hchoice : ∀ m : X → Bool,
            ∃ fs : ForallStrategy V bs,
              ∀ es : ExistsStrategy V bs, ¬ φ.Sat (playOutcome es fs (updateBlock X m σ)) := by
          intro m
          exact (ih (updateBlock X m σ)).mp (hall (updateBlock X m σ)
            fun v hv => updateBlock_of_notMem m σ hv)
        refine ⟨.exists_ fun m => Classical.choose (hchoice m), fun es => ?_⟩
        cases es with
        | exists_ m cont => exact Classical.choose_spec (hchoice m) cont
      · rintro ⟨fs, hfs⟩ τ hagree
        cases fs with
        | exists_ resp =>
          let m : X → Bool := fun x => τ x.1
          have hupd : updateBlock X m σ = τ := by
            funext v
            by_cases hv : v ∈ X
            · simp [updateBlock, m, hv]
            · simp [updateBlock, hv, hagree v hv]
          rw [← hupd]
          exact (ih (updateBlock X m σ)).mpr ⟨resp m, fun es => hfs (.exists_ m es)⟩
    | forall_ =>
      rw [PQCNF.evalBlocks_cons_forall]
      simp only [not_forall]
      constructor
      · rintro ⟨τ, hagree, hnot⟩
        let m : X → Bool := fun x => τ x.1
        have hupd : updateBlock X m σ = τ := by
          funext v
          by_cases hv : v ∈ X
          · simp [updateBlock, m, hv]
          · simp [updateBlock, hv, hagree v hv]
        rw [← hupd] at hnot
        obtain ⟨cont, hcont⟩ := (ih (updateBlock X m σ)).mp hnot
        refine ⟨.forall_ m cont, fun es => ?_⟩
        cases es with
        | forall_ resp => exact hcont (resp m)
      · rintro ⟨fs, hfs⟩
        cases fs with
        | forall_ m cont =>
          refine ⟨updateBlock X m σ, fun v hv => updateBlock_of_notMem m σ hv, ?_⟩
          exact (ih (updateBlock X m σ)).mpr ⟨cont, fun es => hfs (.forall_ fun _ => es)⟩

/-- Game-theoretic characterization of truth (`main.tex:397`): a PQCNF is true iff the
existential player has a winning strategy. -/
theorem isTrue_iff_exists_winningStrategy (F : PQCNF V) :
    F.IsTrue ↔ ∃ es : ExistsStrategy V F.prefixBlocks, es.IsWinning F := by
  rw [PQCNF.isTrue_iff_evalBlocks]
  exact evalBlocks_iff_exists_strategy F.prefixBlocks F.matrix (fun _ => false)

/-- Game-theoretic characterization of falsity (`main.tex:398`): a PQCNF is false iff the
universal player has a winning strategy. -/
theorem not_isTrue_iff_forall_winningStrategy (F : PQCNF V) :
    ¬ F.IsTrue ↔ ∃ fs : ForallStrategy V F.prefixBlocks, fs.IsWinning F := by
  rw [PQCNF.isTrue_iff_evalBlocks]
  exact not_evalBlocks_iff_forall_strategy F.prefixBlocks F.matrix (fun _ => false)

/-- Determinacy of the PQCNF game: either $\exists$ or $\forall$ has a winning strategy, and
not both. -/
theorem pqcnf_game_determinacy (F : PQCNF V) :
    ((∃ es : ExistsStrategy V F.prefixBlocks, es.IsWinning F) ∨
      (∃ fs : ForallStrategy V F.prefixBlocks, fs.IsWinning F)) ∧
    ¬ ((∃ es : ExistsStrategy V F.prefixBlocks, es.IsWinning F) ∧
      (∃ fs : ForallStrategy V F.prefixBlocks, fs.IsWinning F)) := by
  rw [← isTrue_iff_exists_winningStrategy, ← not_isTrue_iff_forall_winningStrategy]
  exact ⟨Classical.em F.IsTrue, fun ⟨h, hnot⟩ => hnot h⟩

end Strategies

section ClauseSelectionGame

variable {V : Type*} [DecidableEq V]

/-- Filter clauses that remain selected after assigning `σ` on block `X` (`main.tex:433-438`):
a clause stays selected iff it was selected and all its literals in `X` are falsified by `σ`. -/
def stepSelected (X : Finset V) (S : ClauseSet V) (σ : V → Bool) : ClauseSet V :=
  S.filter fun C => ∀ l ∈ C, l.1 ∈ X → σ l.1 ≠ l.2

/-- Level-$k$ clause selection transition for a PQCNF `F`. -/
def nextSelected (F : PQCNF V) (k : Fin F.prefixBlocks.length) (S : ClauseSet V)
    (σ : V → Bool) : ClauseSet V :=
  stepSelected (F.blockVars k) S σ

/-- Membership characterization for `stepSelected`. -/
theorem mem_stepSelected {X : Finset V} {S : ClauseSet V} {σ : V → Bool}
    {C : Finset (Literal V)} :
    C ∈ stepSelected X S σ ↔ C ∈ S ∧ ∀ l ∈ C, l.1 ∈ X → σ l.1 ≠ l.2 := by
  simp [stepSelected]

/-- Monotonicity of deselection (`main.tex:440-442`): once a clause is deselected, it stays
deselected. -/
theorem stepSelected_subset (X : Finset V) (S : ClauseSet V) (σ : V → Bool) :
    stepSelected X S σ ⊆ S :=
  Finset.filter_subset _ S

/-- `stepSelected` is monotone in the input clause set. -/
theorem stepSelected_mono {X : Finset V} {S₁ S₂ : ClauseSet V} (h : S₁ ⊆ S₂) (σ : V → Bool) :
    stepSelected X S₁ σ ⊆ stepSelected X S₂ σ :=
  Finset.filter_subset_filter _ h

/-- `stepSelected` depends only on the values of `σ` on `X`. -/
theorem stepSelected_congr {X : Finset V} {S : ClauseSet V} {σ τ : V → Bool}
    (h : ∀ v ∈ X, σ v = τ v) :
    stepSelected X S σ = stepSelected X S τ := by
  ext C
  simp only [mem_stepSelected]
  refine and_congr_right fun _ => forall₂_congr fun l _ => imp_congr_right fun hlX => ?_
  rw [h l.1 hlX]

/-- Membership characterization for `nextSelected`. -/
theorem mem_nextSelected {F : PQCNF V} {k : Fin F.prefixBlocks.length} {S : ClauseSet V}
    {σ : V → Bool} {C : Finset (Literal V)} :
    C ∈ nextSelected F k S σ ↔ C ∈ S ∧ ∀ l ∈ C, l.1 ∈ F.blockVars k → σ l.1 ≠ l.2 :=
  mem_stepSelected

/-- `nextSelected` shrinks the active clause set monotonically. -/
theorem nextSelected_subset (F : PQCNF V) (k : Fin F.prefixBlocks.length) (S : ClauseSet V)
    (σ : V → Bool) : nextSelected F k S σ ⊆ S :=
  stepSelected_subset (F.blockVars k) S σ

/-- `nextSelected` is monotone in `S`. -/
theorem nextSelected_mono {F : PQCNF V} {k : Fin F.prefixBlocks.length} {S₁ S₂ : ClauseSet V}
    (h : S₁ ⊆ S₂) (σ : V → Bool) :
    nextSelected F k S₁ σ ⊆ nextSelected F k S₂ σ :=
  stepSelected_mono h σ

/-- Auxiliary recursive winning predicate for the existential player on suffix `bs` with active
selected clause set `S`. -/
def WinExistsAux : List (Block V) → ClauseSet V → Prop
  | [], S => S = ∅
  | ⟨.exists_, X⟩ :: bs, S => ∃ σ : V → Bool, WinExistsAux bs (stepSelected X S σ)
  | ⟨.forall_, X⟩ :: bs, S => ∀ σ : V → Bool, WinExistsAux bs (stepSelected X S σ)

/-- Existential winning predicate $\mathrm{Win}_\exists(k, S)$ starting at level `k` (`0 ≤ k ≤ n`)
with currently selected clauses `S`. -/
def WinExists (F : PQCNF V) (k : ℕ) (S : ClauseSet V) : Prop :=
  WinExistsAux (F.prefixBlocks.drop k) S

/-- At the end of the prefix (`k = n`), $\exists$ wins iff no clauses remain selected. -/
theorem winExists_length_iff (F : PQCNF V) (S : ClauseSet V) :
    WinExists F F.prefixBlocks.length S ↔ S = ∅ := by
  simp [WinExists, WinExistsAux]

/-- Unfolding `WinExists` at an existential level `k`. -/
theorem winExists_exists_iff {F : PQCNF V} {k : Fin F.prefixBlocks.length}
    (hq : F.blockQuant k = .exists_) (S : ClauseSet V) :
    WinExists F k.val S ↔ ∃ σ : V → Bool, WinExists F (k.val + 1) (nextSelected F k S σ) := by
  unfold WinExists nextSelected
  rw [PQCNF.blockVars_eq, List.drop_eq_getElem_cons k.isLt]
  have hq' : F.prefixBlocks[k.val].quantifier = .exists_ := by
    simpa [PQCNF.blockQuant_eq] using hq
  have hbk : F.prefixBlocks[k.val] = ⟨.exists_, F.prefixBlocks[k.val].vars⟩ := by
    cases hb : F.prefixBlocks[k.val] with
    | mk q X =>
      have : q = .exists_ := by simpa [hb] using hq'
      subst this
      rfl
  rw [hbk]
  rfl

/-- Unfolding `WinExists` at a universal level `k`. -/
theorem winExists_forall_iff {F : PQCNF V} {k : Fin F.prefixBlocks.length}
    (hq : F.blockQuant k = .forall_) (S : ClauseSet V) :
    WinExists F k.val S ↔ ∀ σ : V → Bool, WinExists F (k.val + 1) (nextSelected F k S σ) := by
  unfold WinExists nextSelected
  rw [PQCNF.blockVars_eq, List.drop_eq_getElem_cons k.isLt]
  have hq' : F.prefixBlocks[k.val].quantifier = .forall_ := by
    simpa [PQCNF.blockQuant_eq] using hq
  have hbk : F.prefixBlocks[k.val] = ⟨.forall_, F.prefixBlocks[k.val].vars⟩ := by
    cases hb : F.prefixBlocks[k.val] with
    | mk q X =>
      have : q = .forall_ := by simpa [hb] using hq'
      subst this
      rfl
  rw [hbk]
  rfl

/-- `WinExistsAux` is anti-monotone in the active clause set `S`. -/
theorem winExistsAux_mono {bs : List (Block V)} {S₁ S₂ : ClauseSet V} (hsub : S₁ ⊆ S₂)
    (h : WinExistsAux bs S₂) : WinExistsAux bs S₁ := by
  induction bs generalizing S₁ S₂ with
  | nil =>
    simp only [WinExistsAux] at h ⊢
    exact Finset.subset_empty.mp (h ▸ hsub)
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    cases q with
    | exists_ =>
      obtain ⟨σ, hσ⟩ := h
      exact ⟨σ, ih (stepSelected_mono hsub σ) hσ⟩
    | forall_ =>
      intro σ
      exact ih (stepSelected_mono hsub σ) (h σ)

/-- Anti-monotonicity of `WinExists`: fewer selected clauses can only help $\exists$. -/
theorem winExists_mono {F : PQCNF V} {k : ℕ} {S₁ S₂ : ClauseSet V} (hsub : S₁ ⊆ S₂)
    (h : WinExists F k S₂) : WinExists F k S₁ :=
  winExistsAux_mono hsub h

/-- Early loss rule 1 (`main.tex:447`): if all clauses are deselected ($S = \emptyset$), the
universal player loses (i.e., $\exists$ wins). -/
theorem winExists_empty (F : PQCNF V) (k : ℕ) : WinExists F k ∅ := by
  unfold WinExists
  induction F.prefixBlocks.drop k with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    cases q with
    | exists_ => exact ⟨fun _ => false, by simpa [stepSelected] using ih⟩
    | forall_ => intro σ; simpa [stepSelected] using ih

private theorem evalBlocks_stepSelected_iff (X : Finset V) (bs : List (Block V))
    (hdisjX : ∀ b ∈ bs, Disjoint X b.vars) (S : ClauseSet V) (τ : V → Bool) :
    PQCNF.evalBlocks bs τ S ↔ PQCNF.evalBlocks bs τ (stepSelected X S τ) := by
  induction bs generalizing τ with
  | nil =>
    rw [PQCNF.evalBlocks_nil, PQCNF.evalBlocks_nil]
    simp only [ClauseSet.Sat, mem_stepSelected]
    constructor
    · intro h C ⟨hC, _⟩
      exact h C hC
    · intro h C hC
      by_cases hsatX : ∃ l ∈ C, l.1 ∈ X ∧ τ l.1 = l.2
      · obtain ⟨l, hl, _, hτ⟩ := hsatX
        exact ⟨l, hl, hτ⟩
      · refine h C ⟨hC, fun l hl hlX hτ => hsatX ⟨l, hl, hlX, hτ⟩⟩
  | cons b bs ih =>
    rcases b with ⟨q, Y⟩
    have hXY : Disjoint X Y := hdisjX ⟨q, Y⟩ List.mem_cons_self
    have hrest : ∀ b' ∈ bs, Disjoint X b'.vars :=
      fun b' hb' => hdisjX b' (List.mem_cons_of_mem _ hb')
    have hstep_eq : ∀ σ : V → Bool, (∀ x ∉ Y, σ x = τ x) →
        stepSelected X S σ = stepSelected X S τ := by
      intro σ hagree
      exact stepSelected_congr fun v hvX => hagree v (Finset.disjoint_left.mp hXY hvX)
    cases q with
    | exists_ =>
      rw [PQCNF.evalBlocks_cons_exists, PQCNF.evalBlocks_cons_exists]
      exact exists_congr fun σ => and_congr_right fun hagree => by
        rw [ih hrest σ, hstep_eq σ hagree]
    | forall_ =>
      rw [PQCNF.evalBlocks_cons_forall, PQCNF.evalBlocks_cons_forall]
      exact forall_congr' fun σ => imp_congr_right fun hagree => by
        rw [ih hrest σ, hstep_eq σ hagree]

private theorem evalBlocks_iff_winExistsAux (bs : List (Block V))
    (hdisj : ∀ i j : Fin bs.length, i ≠ j → Disjoint bs[i].vars bs[j].vars)
    (S : ClauseSet V) (σ : V → Bool)
    (hbound : ∀ C ∈ S, ∀ l ∈ C, (∃ b ∈ bs, l.1 ∈ b.vars) ∨ σ l.1 ≠ l.2) :
    PQCNF.evalBlocks bs σ S ↔ WinExistsAux bs S := by
  induction bs generalizing S σ with
  | nil =>
    rw [PQCNF.evalBlocks_nil]
    simp only [WinExistsAux, ClauseSet.Sat, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hsat C hC
      obtain ⟨l, hl, hσ⟩ := hsat C hC
      rcases hbound C hC l hl with ⟨b, hb, _⟩ | hne
      · simp at hb
      · exact hne hσ
    · intro hemp C hC
      exact absurd hC (hemp C)
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    have hdisjX : ∀ b' ∈ bs, Disjoint X b'.vars := by
      intro b' hb'
      obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb'
      let jfin : Fin bs.length := ⟨j, hj⟩
      have hne : (⟨0, Nat.zero_lt_succ _⟩ : Fin (bs.length + 1)) ≠ jfin.succ :=
        fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero j).symm
      have hd := hdisj ⟨0, Nat.zero_lt_succ _⟩ jfin.succ hne
      change Disjoint X bs[j].vars at hd
      rwa [hbj] at hd
    have hdisj' : ∀ i j : Fin bs.length, i ≠ j → Disjoint bs[i].vars bs[j].vars := by
      intro i j hij
      have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      simpa using hdisj i.succ j.succ hne
    have hbound_step : ∀ τ : V → Bool, (∀ x ∉ X, τ x = σ x) →
        ∀ C ∈ stepSelected X S τ, ∀ l ∈ C, (∃ b' ∈ bs, l.1 ∈ b'.vars) ∨ τ l.1 ≠ l.2 := by
      intro τ hagree C hC l hl
      obtain ⟨hCS, hnoX⟩ := mem_stepSelected.mp hC
      by_cases hlX : l.1 ∈ X
      · exact Or.inr (hnoX l hl hlX)
      · rcases hbound C hCS l hl with ⟨b', hb', hlb'⟩ | hne
        · rcases List.mem_cons.mp hb' with rfl | hb'mem
          · exact absurd hlb' hlX
          · exact Or.inl ⟨b', hb'mem, hlb'⟩
        · exact Or.inr (by rw [hagree l.1 hlX]; exact hne)
    cases q with
    | exists_ =>
      rw [PQCNF.evalBlocks_cons_exists]
      simp only [WinExistsAux]
      constructor
      · rintro ⟨τ, hagree, heval⟩
        rw [evalBlocks_stepSelected_iff X bs hdisjX S τ] at heval
        exact ⟨τ, (ih hdisj' (stepSelected X S τ) τ (hbound_step τ hagree)).mp heval⟩
      · rintro ⟨τ₀, hwin⟩
        let τ : V → Bool := fun v => if v ∈ X then τ₀ v else σ v
        have hagree : ∀ x ∉ X, τ x = σ x := fun x hx => by simp [τ, hx]
        have hstep : stepSelected X S τ = stepSelected X S τ₀ :=
          stepSelected_congr fun v hv => by simp [τ, hv]
        refine ⟨τ, hagree, ?_⟩
        rw [evalBlocks_stepSelected_iff X bs hdisjX S τ]
        exact (ih hdisj' (stepSelected X S τ) τ (hbound_step τ hagree)).mpr (hstep ▸ hwin)
    | forall_ =>
      rw [PQCNF.evalBlocks_cons_forall]
      simp only [WinExistsAux]
      constructor
      · intro hall τ₀
        let τ : V → Bool := fun v => if v ∈ X then τ₀ v else σ v
        have hagree : ∀ x ∉ X, τ x = σ x := fun x hx => by simp [τ, hx]
        have hstep : stepSelected X S τ = stepSelected X S τ₀ :=
          stepSelected_congr fun v hv => by simp [τ, hv]
        have heval := hall τ hagree
        rw [evalBlocks_stepSelected_iff X bs hdisjX S τ] at heval
        exact hstep ▸ (ih hdisj' (stepSelected X S τ) τ (hbound_step τ hagree)).mp heval
      · intro hall τ hagree
        rw [evalBlocks_stepSelected_iff X bs hdisjX S τ]
        exact (ih hdisj' (stepSelected X S τ) τ (hbound_step τ hagree)).mpr (hall τ)

/-- Exact equivalence between `PQCNF.IsTrue` (evaluating `Cslib.Logic.PL.QBF`) and the
clause-selection game predicate `WinExists F 0 F.matrix`. -/
theorem isTrue_iff_winExists_zero {F : PQCNF V} (hclosed : F.Closed)
    (hdisj : F.DisjointBlocks) :
    F.IsTrue ↔ WinExists F 0 F.matrix := by
  rw [PQCNF.isTrue_iff_evalBlocks, WinExists, List.drop_zero]
  refine evalBlocks_iff_winExistsAux F.prefixBlocks (PQCNF.disjointBlocks_iff F |>.mp hdisj)
    F.matrix (fun _ => false) ?_
  intro C hC l hl
  exact Or.inl (PQCNF.mem_prefixVars.mp
    ((PQCNF.closed_iff F).mp hclosed (mem_clauseSetVars.mpr ⟨C, hC, l.2, hl⟩)))

/-- Early loss rule 2 (exact prose form, `main.tex:448-450`): if a selected clause `C ∈ S`
contains no literal belonging to any block at level `≥ k`, then $\exists$ has already lost. -/
theorem not_winExists_of_no_later_lit {F : PQCNF V} {k : ℕ} {S : ClauseSet V}
    {C : Finset (Literal V)} (hCS : C ∈ S)
    (hno : ∀ j : Fin F.prefixBlocks.length, k ≤ j.val → ∀ l ∈ C, l.1 ∉ F.blockVars j) :
    ¬ WinExists F k S := by
  have hsub : ({C} : ClauseSet V) ⊆ S := Finset.singleton_subset_iff.mpr hCS
  intro hwin
  have hsingle : WinExistsAux (F.prefixBlocks.drop k) {C} := winExists_mono hsub hwin
  have hnoDrop : ∀ b ∈ F.prefixBlocks.drop k, ∀ l ∈ C, l.1 ∉ b.vars := by
    intro b hb l hl
    obtain ⟨m, hm, hbm⟩ := List.mem_iff_getElem.mp hb
    rw [List.length_drop] at hm
    rw [List.getElem_drop] at hbm
    have hlt : k + m < F.prefixBlocks.length := by omega
    have hnot := hno ⟨k + m, hlt⟩ (Nat.le_add_right k m) l hl
    rw [PQCNF.blockVars_eq] at hnot
    change l.1 ∉ F.prefixBlocks[k + m].vars at hnot
    rwa [hbm] at hnot
  clear hwin hsub hCS hno S
  generalize F.prefixBlocks.drop k = bs at hsingle hnoDrop
  induction bs with
  | nil =>
    exact Finset.singleton_ne_empty C hsingle
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    have hX : ∀ l ∈ C, l.1 ∉ X := hnoDrop ⟨q, X⟩ List.mem_cons_self
    have hstep : ∀ σ : V → Bool, stepSelected X {C} σ = {C} := by
      intro σ
      ext D
      simp only [mem_stepSelected, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl, fun l hl hlX => absurd hlX (hX l hl)⟩
    have hrest : ∀ b' ∈ bs, ∀ l ∈ C, l.1 ∉ b'.vars :=
      fun b' hb' => hnoDrop b' (List.mem_cons_of_mem _ hb')
    cases q with
    | exists_ =>
      obtain ⟨σ, hσ⟩ := hsingle
      rw [hstep σ] at hσ
      exact ih hσ hrest
    | forall_ =>
      have hσ := hsingle (fun _ => false)
      rw [hstep (fun _ => false)] at hσ
      exact ih hσ hrest

/-- Early loss rule 2 (universal-reduction form of Algorithm 3 line 509): if a non-tautological
selected clause `C ∈ S` contains no existential literal at any level `≥ k`, then $\forall$ can
falsify every remaining universal literal of `C` and $\exists$ has lost. -/
theorem not_winExists_of_no_later_exists_lit {F : PQCNF V} {k : ℕ} {S : ClauseSet V}
    {C : Finset (Literal V)} (hCS : C ∈ S) (hnt : ClauseNonTaut C)
    (hno : ∀ j : Fin F.prefixBlocks.length, k ≤ j.val →
      F.blockQuant j = .exists_ → ∀ l ∈ C, l.1 ∉ F.blockVars j) :
    ¬ WinExists F k S := by
  have hsub : ({C} : ClauseSet V) ⊆ S := Finset.singleton_subset_iff.mpr hCS
  intro hwin
  have hsingle : WinExistsAux (F.prefixBlocks.drop k) {C} := winExists_mono hsub hwin
  have hnoDrop : ∀ b ∈ F.prefixBlocks.drop k,
      b.quantifier = .exists_ → ∀ l ∈ C, l.1 ∉ b.vars := by
    intro b hb hq l hl
    obtain ⟨m, hm, hbm⟩ := List.mem_iff_getElem.mp hb
    rw [List.length_drop] at hm
    rw [List.getElem_drop] at hbm
    have hlt : k + m < F.prefixBlocks.length := by omega
    have hq' : F.blockQuant ⟨k + m, hlt⟩ = .exists_ := by
      rw [PQCNF.blockQuant_eq]
      change F.prefixBlocks[k + m].quantifier = .exists_
      rwa [hbm]
    have hnot := hno ⟨k + m, hlt⟩ (Nat.le_add_right k m) hq' l hl
    rw [PQCNF.blockVars_eq] at hnot
    change l.1 ∉ F.prefixBlocks[k + m].vars at hnot
    rwa [hbm] at hnot
  clear hwin hsub hCS hno S
  generalize F.prefixBlocks.drop k = bs at hsingle hnoDrop
  induction bs with
  | nil =>
    exact Finset.singleton_ne_empty C hsingle
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    have hrest : ∀ b' ∈ bs, b'.quantifier = .exists_ → ∀ l ∈ C, l.1 ∉ b'.vars :=
      fun b' hb' => hnoDrop b' (List.mem_cons_of_mem _ hb')
    cases q with
    | exists_ =>
      have hX : ∀ l ∈ C, l.1 ∉ X := hnoDrop ⟨.exists_, X⟩ List.mem_cons_self rfl
      obtain ⟨σ, hσ⟩ := hsingle
      have hstep : stepSelected X {C} σ = {C} := by
        ext D
        simp only [mem_stepSelected, Finset.mem_singleton]
        exact ⟨And.left, fun h => ⟨h, fun l hl hlX => absurd hlX (hX l (h ▸ hl))⟩⟩
      rw [hstep] at hσ
      exact ih hσ hrest
    | forall_ =>
      let σ : V → Bool := fun v => if (v, true) ∈ C then false else true
      have hσ := hsingle σ
      have hstep : stepSelected X {C} σ = {C} := by
        ext D
        simp only [mem_stepSelected, Finset.mem_singleton]
        refine ⟨And.left, fun h => ⟨h, fun l hl _ => ?_⟩⟩
        rw [h] at hl
        rcases l with ⟨v, b⟩
        cases b with
        | true => simp [σ, hl]
        | false =>
          have hpos : (v, true) ∉ C := (clauseNonTaut_iff C).mp hnt (v, false) hl
          simp [σ, hpos]
      rw [hstep] at hσ
      exact ih hσ hrest

end ClauseSelectionGame

section Section4Examples

/-- Example 2 (`main.tex:399-407`): $\forall u \exists e.\, \{\neg u \lor e, u \lor \neg e\}$.
Variables: `0 = u`, `1 = e`. -/
def example2PQCNF : PQCNF (Fin 2) where
  prefixBlocks := [⟨.forall_, {0}⟩, ⟨.exists_, {1}⟩]
  matrix := { {(0, false), (1, true)}, {(0, true), (1, false)} }

/-- Winning existential strategy $e \mapsto u$ for Example 2 (`main.tex:404-406`). -/
def example2Strategy : ExistsStrategy (Fin 2) example2PQCNF.prefixBlocks :=
  .forall_ fun mu => .exists_ (fun _ => mu ⟨0, by decide⟩) .nil

/-- Example 2 is true, witnessed by the explicit existential winning strategy $e \mapsto u$
(`main.tex:404-406`). -/
theorem example2_exists_winningStrategy :
    example2Strategy.IsWinning example2PQCNF ∧ example2PQCNF.IsTrue := by
  have hwin : example2Strategy.IsWinning example2PQCNF := by
    intro fs
    cases fs with
    | forall_ mu cont =>
      cases cont with
      | exists_ resp =>
        have hplay : playOutcome example2Strategy (.forall_ mu (.exists_ resp)) (fun _ => false) =
            updateBlock {1} (fun _ => mu ⟨0, by decide⟩)
              (updateBlock {0} mu (fun _ => false)) := by
          unfold example2Strategy
          change playOutcome (.exists_ (fun _ => mu ⟨0, by decide⟩) .nil)
            (.exists_ resp) (updateBlock {0} mu (fun _ => false)) = _
          change playOutcome .nil (resp (fun _ => mu ⟨0, by decide⟩))
            (updateBlock {1} (fun _ => mu ⟨0, by decide⟩) (updateBlock {0} mu (fun _ => false))) = _
          cases resp (fun _ => mu ⟨0, by decide⟩)
          rfl
        rw [hplay]
        intro C hC
        simp only [example2PQCNF, Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · cases hval : mu ⟨0, by decide⟩
          · exact ⟨(0, false), by decide, by simp [updateBlock, hval]⟩
          · exact ⟨(1, true), by decide, by simp [updateBlock]⟩
        · cases hval : mu ⟨0, by decide⟩
          · exact ⟨(1, false), by decide, by simp [updateBlock]⟩
          · exact ⟨(0, true), by decide, by simp [updateBlock, hval]⟩
  exact ⟨hwin, (isTrue_iff_exists_winningStrategy example2PQCNF).mpr ⟨example2Strategy, hwin⟩⟩

/-- Example 3 (`main.tex:409-420`):
$\exists e_1 \forall u \exists e_2.\, \{e_1 \lor u \lor e_2, e_1 \lor u \lor \neg e_2,
\neg e_1 \lor \neg u \lor e_2, \neg e_1 \lor \neg u \lor \neg e_2\}$.
Variables: `0 = e₁`, `1 = u`, `2 = e₂`. -/
def example3PQCNF : PQCNF (Fin 3) where
  prefixBlocks := [⟨.exists_, {0}⟩, ⟨.forall_, {1}⟩, ⟨.exists_, {2}⟩]
  matrix := {
    {(0, true), (1, true), (2, true)},
    {(0, true), (1, true), (2, false)},
    {(0, false), (1, false), (2, true)},
    {(0, false), (1, false), (2, false)}
  }

/-- Winning universal strategy $u \mapsto e_1$ for Example 3 (`main.tex:418-419`). -/
def example3Strategy : ForallStrategy (Fin 3) example3PQCNF.prefixBlocks :=
  .exists_ fun me1 => .forall_ (fun _ => me1 ⟨0, by decide⟩) (.exists_ fun _ => .nil)

/-- Example 3 is false, witnessed by the explicit universal winning strategy $u \mapsto e_1$
(`main.tex:418-419`). -/
theorem example3_forall_winningStrategy :
    example3Strategy.IsWinning example3PQCNF ∧ ¬ example3PQCNF.IsTrue := by
  have hwin : example3Strategy.IsWinning example3PQCNF := by
    intro es
    cases es with
    | exists_ me1 cont1 =>
      cases cont1 with
      | forall_ resp1 =>
        cases hcont2 : resp1 (fun _ => me1 ⟨0, by decide⟩) with
        | exists_ me2 cont2 =>
          cases cont2
          have hplay : playOutcome (bs := example3PQCNF.prefixBlocks)
              (.exists_ me1 (.forall_ resp1)) example3Strategy (fun _ => false) =
              updateBlock {2} me2
                (updateBlock {1} (fun _ => me1 ⟨0, by decide⟩)
                  (updateBlock {0} me1 (fun _ => false))) := by
            unfold example3Strategy
            change playOutcome (.forall_ resp1)
              (.forall_ (fun _ => me1 ⟨0, by decide⟩) (.exists_ fun _ => .nil))
              (updateBlock {0} me1 (fun _ => false)) = _
            change playOutcome (resp1 (fun _ => me1 ⟨0, by decide⟩))
              (.exists_ fun _ => .nil)
              (updateBlock {1} (fun _ => me1 ⟨0, by decide⟩)
                (updateBlock {0} me1 (fun _ => false))) = _
            rw [hcont2]
            rfl
          rw [hplay]
          intro hsat
          cases h1 : me1 ⟨0, by decide⟩ <;> cases h2 : me2 ⟨2, by decide⟩
          · obtain ⟨l, hl, hval⟩ := hsat {(0, true), (1, true), (2, true)} (by decide)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> simp [updateBlock, h1, h2] at hval
          · obtain ⟨l, hl, hval⟩ := hsat {(0, true), (1, true), (2, false)} (by decide)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> simp [updateBlock, h1, h2] at hval
          · obtain ⟨l, hl, hval⟩ := hsat {(0, false), (1, false), (2, true)} (by decide)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> simp [updateBlock, h1, h2] at hval
          · obtain ⟨l, hl, hval⟩ := hsat {(0, false), (1, false), (2, false)} (by decide)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> simp [updateBlock, h1, h2] at hval
  exact ⟨hwin, (not_isTrue_iff_forall_winningStrategy example3PQCNF).mpr ⟨example3Strategy, hwin⟩⟩

/-- Example 3 satisfies all Qesto standing hypotheses (`WellFormed` and `NoTautology`). -/
theorem example3PQCNF_wellFormed_and_noTautology :
    example3PQCNF.WellFormed ∧ NoTautology example3PQCNF.matrix := by
  have hclosed : example3PQCNF.Closed := by
    rw [PQCNF.closed_iff]
    intro v _
    rw [PQCNF.mem_prefixVars]
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by
      have : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      exact this v
    rcases hv with rfl | rfl | rfl
    · exact ⟨⟨.exists_, {0}⟩, List.mem_cons_self, by decide⟩
    · exact ⟨⟨.forall_, {1}⟩, List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩
    · exact ⟨⟨.exists_, {2}⟩,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by decide⟩
  have hdisj : example3PQCNF.DisjointBlocks := by
    rw [PQCNF.disjointBlocks_iff]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      have : i < 3 := hi; omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by
      have : j < 3 := hj; omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | simp [example3PQCNF]
  have hend : example3PQCNF.EndsWithExists :=
    (PQCNF.endsWithExists_iff _).mpr ⟨by decide, by decide⟩
  exact ⟨⟨hclosed, hdisj, hend⟩, by decide⟩

end Section4Examples

end Papers.arxiv_2608_14274

end
