module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bisping, Tobias Loch, Mustafa
   Mohsen, Alessio Nicolo Perna, Maximilian Lukas Stamm, "Tempus fugit: Anyone can understand
   temporal logic if they have to save the realm", arXiv:2607.05062,
   https://arxiv.org/abs/2607.05062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

/-!
# Syntax and Finite-Trace Semantics of PLTL (`arXiv:2607.05062`)

This module formalizes Definitions 1 and 2 of Benjamin Bisping, Tobias Loch, Mustafa Mohsen,
Alessio Nicolo Perna, and Maximilian Lukas Stamm, *"Tempus fugit: Anyone can understand temporal
logic if they have to save the realm"* (`arXiv:2607.05062`, Section 2, `main.tex:172-242`),
together with the finite-trace transformations (Section 3.2, `main.tex:334-353`) and syntactic
fragments (Section 3.2 and Section 4.1, `main.tex:350, 406-410`) used in the game.

## Main definitions

- `Papers.arxiv_2607_05062.Formula`: Syntax of linear temporal logic with past (`PLTL`) over a
  type `AP` of atomic propositions (Definition 1, `def:pltl-syntax`, `main.tex:172-198`).
- `Papers.arxiv_2607_05062.FiniteTrace`: Non-empty finite sequence `σ = σ₀ σ₁ ⋯ σ_{n-1}` of
  subsets of `AP` (Definition 2, `def:pltl-semantics`, `main.tex:203-206`).
- `Papers.arxiv_2607_05062.Satisfies`: Finite-trace satisfaction relation `σ, i ⊨ φ` for
  positions `0 ≤ i < n` (Definition 2, `def:pltl-semantics`, `main.tex:207-242`).
- `Papers.arxiv_2607_05062.Equiv`: Semantic equivalence of `PLTL` formulas over all finite
  traces and positions.
- `Papers.arxiv_2607_05062.FiniteTrace.updateAt`, `FiniteTrace.activateFrom`,
  `FiniteTrace.extend`, `FiniteTrace.extendWithDefault`, `FiniteTrace.reverse`: Trace operations
  modeling single-turn mutation, future rune activation, quasi-infinite trace extension, and time
  reversal.
- `Papers.arxiv_2607_05062.Formula.IsPropositional`, `Formula.IsPast`, `Formula.IsFuture`,
  `Formula.IsGameFragment`, `Formula.IsBTL`: Syntactic operator fragments from Sections 3.2 and
  4.1.
-/

public section

namespace Papers.arxiv_2607_05062

universe u

/-- Syntax of linear temporal logic with past (`PLTL`) over atomic propositions `AP`
(Definition 1, `def:pltl-syntax`, `main.tex:172-198`). -/
inductive Formula (AP : Type u) : Type u where
  /-- Atomic proposition `p ∈ AP`. -/
  | atom (p : AP)
  /-- Propositional negation `¬φ`. -/
  | neg (φ : Formula AP)
  /-- Propositional conjunction `φ ∧ ψ`. -/
  | conj (φ ψ : Formula AP)
  /-- Propositional disjunction `φ ∨ ψ`. -/
  | disj (φ ψ : Formula AP)
  /-- Propositional bi-implication `φ ↔ ψ`. -/
  | iff (φ ψ : Formula AP)
  /-- Future strong next `○φ`. -/
  | next (φ : Formula AP)
  /-- Future globally `□φ`. -/
  | globally (φ : Formula AP)
  /-- Future eventually `◇φ`. -/
  | eventually (φ : Formula AP)
  /-- Future until `φ U ψ`. -/
  | until (φ ψ : Formula AP)
  /-- Past strong previous `○⁻¹φ`. -/
  | previous (φ : Formula AP)
  /-- Past historically `□⁻¹φ`. -/
  | historically (φ : Formula AP)
  /-- Past once `◇⁻¹φ`. -/
  | once (φ : Formula AP)
  /-- Past since `φ S ψ`. -/
  | since (φ ψ : Formula AP)
  deriving DecidableEq

/-- A finite trace is a non-empty finite sequence `σ = σ₀ σ₁ ⋯ σ_{n-1}` with each `σᵢ ⊆ AP`
(Definition 2, `def:pltl-semantics`, `main.tex:203-206`). -/
@[ext]
structure FiniteTrace (AP : Type u) : Type u where
  /-- The underlying non-empty list of state valuations `σ₀, …, σ_{n-1}`. -/
  states : List (Set AP)
  /-- Non-emptiness of the finite trace (`n ≥ 1`). -/
  nonempty : states ≠ []

namespace FiniteTrace

variable {AP : Type u}

/-- The length `n ≥ 1` of a finite trace `σ`. -/
@[expose]
def length (σ : FiniteTrace AP) : ℕ := σ.states.length

/-- Every finite trace has positive length. -/
theorem length_pos (σ : FiniteTrace AP) : 0 < σ.length := by
  cases h : σ.states with
  | nil => exact (σ.nonempty h).elim
  | cons _ _ => simp [length, h]

/-- The length of a finite trace constructed from a list equals the list's length. -/
@[simp]
theorem length_mk (s : List (Set AP)) (h : s ≠ []) :
    (FiniteTrace.mk s h).length = s.length := rfl

/-- The valuation `σᵢ ⊆ AP` at time index `i : Fin σ.length`. -/
def state (σ : FiniteTrace AP) (i : Fin σ.length) : Set AP :=
  σ.states[i.val]'(i.isLt)

/-- Accessing the state of a trace built from a list indexes into that list. -/
@[simp]
theorem state_mk (s : List (Set AP)) (h : s ≠ []) (i : Fin s.length) :
    (FiniteTrace.mk s h).state i = s[i.val]'(i.isLt) := by
  rfl

/-- A single-step finite trace containing only the valuation `s`. -/
def singleton (s : Set AP) : FiniteTrace AP :=
  ⟨[s], List.cons_ne_nil _ _⟩

/-- The length of a singleton trace is `1`. -/
@[simp]
theorem length_singleton (s : Set AP) : (singleton s).length = 1 := by
  rfl

/-- The sole valuation of a singleton trace is `s`. -/
@[simp]
theorem state_singleton (s : Set AP) (i : Fin (singleton s).length) :
    (singleton s).state i = s := by
  have hi : i.val = 0 := by
    have hlt : i.val < 1 := i.isLt
    omega
  simp [singleton, state, hi]

instance instInhabited : Inhabited (FiniteTrace AP) :=
  ⟨singleton ∅⟩

/-- The initial time index `0` of a finite trace. -/
def firstIdx (σ : FiniteTrace AP) : Fin σ.length :=
  ⟨0, σ.length_pos⟩

/-- The natural-number value of `firstIdx` is `0`. -/
@[simp]
theorem firstIdx_val (σ : FiniteTrace AP) : σ.firstIdx.val = 0 := by
  rfl

/-- The final time index `n - 1` of a finite trace. -/
def lastIdx (σ : FiniteTrace AP) : Fin σ.length :=
  ⟨σ.length - 1, Nat.sub_lt σ.length_pos Nat.zero_lt_one⟩

/-- The natural-number value of `lastIdx` is `σ.length - 1`. -/
@[simp]
theorem lastIdx_val (σ : FiniteTrace AP) : σ.lastIdx.val = σ.length - 1 := by
  rfl

/-- Updating the valuation of a finite trace at a single position `i`, leaving all other positions
unchanged (modeling single-turn rune edits in Section 3.2, `main.tex:335`). -/
def updateAt (σ : FiniteTrace AP) (i : Fin σ.length) (s : Set AP) : FiniteTrace AP :=
  ⟨σ.states.set i.val s, by
    intro h
    have hlen : (σ.states.set i.val s).length = 0 := by simp [h]
    rw [List.length_set] at hlen
    exact σ.nonempty (List.eq_nil_of_length_eq_zero hlen)⟩

/-- `updateAt` preserves trace length. -/
@[simp]
theorem length_updateAt (σ : FiniteTrace AP) (i : Fin σ.length) (s : Set AP) :
    (σ.updateAt i s).length = σ.length := by
  exact List.length_set

/-- Transport a time index across `updateAt`. -/
def updateAtIdx (σ : FiniteTrace AP) (i : Fin σ.length) (s : Set AP)
    (j : Fin σ.length) : Fin (σ.updateAt i s).length :=
  j.cast (length_updateAt σ i s).symm

/-- `updateAtIdx` preserves the underlying natural number. -/
@[simp]
theorem updateAtIdx_val (σ : FiniteTrace AP) (i : Fin σ.length) (s : Set AP)
    (j : Fin σ.length) : (σ.updateAtIdx i s j).val = j.val := by
  rfl

/-- State lookup after `updateAt` returns `s` at `i` and leaves other positions unchanged. -/
theorem state_updateAt (σ : FiniteTrace AP) (i : Fin σ.length) (s : Set AP)
    (j : Fin (σ.updateAt i s).length) :
    (σ.updateAt i s).state j =
      if j.val = i.val then s else σ.state (j.cast (length_updateAt σ i s)) := by
  by_cases hji : j.val = i.val
  · simp [updateAt, state, hji]
  · have hij : i.val ≠ j.val := Ne.symm hji
    simp only [updateAt, state, hji, ite_false, List.getElem_set, hij]
    rfl

/-- At the updated position, `updateAt` yields the new valuation `s`. -/
@[simp]
theorem state_updateAt_self (σ : FiniteTrace AP) (i : Fin σ.length) (s : Set AP) :
    (σ.updateAt i s).state (σ.updateAtIdx i s i) = s := by
  rw [state_updateAt]
  simp

/-- At any position distinct from `i`, `updateAt` leaves the valuation unchanged. -/
theorem state_updateAt_ne (σ : FiniteTrace AP) (i j : Fin σ.length) (s : Set AP)
    (hji : j ≠ i) :
    (σ.updateAt i s).state (σ.updateAtIdx i s j) = σ.state j := by
  rw [state_updateAt]
  have hval : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
  have hcast : (σ.updateAtIdx i s j).cast (length_updateAt σ i s) = j := Fin.ext rfl
  simp [hval, hcast]

/-- Activate an atomic proposition `p` at all positions `j ≥ i` of a finite trace, leaving earlier
positions unchanged (modeling global future activation effects such as *Lightning rain* in
Section 3.2, `main.tex:337`). -/
def activateFrom (σ : FiniteTrace AP) (i : ℕ) (p : AP) : FiniteTrace AP :=
  ⟨σ.states.mapIdx fun j s ↦ if i ≤ j then insert p s else s, by
    intro h
    have hlen : (σ.states.mapIdx fun j s ↦ if i ≤ j then insert p s else s).length = 0 := by
      simp [h]
    rw [List.length_mapIdx] at hlen
    exact σ.nonempty (List.eq_nil_of_length_eq_zero hlen)⟩

/-- `activateFrom` preserves trace length. -/
@[simp]
theorem length_activateFrom (σ : FiniteTrace AP) (i : ℕ) (p : AP) :
    (σ.activateFrom i p).length = σ.length := by
  exact List.length_mapIdx

/-- Transport a time index across `activateFrom`. -/
def activateFromIdx (σ : FiniteTrace AP) (i : ℕ) (p : AP)
    (j : Fin σ.length) : Fin (σ.activateFrom i p).length :=
  j.cast (length_activateFrom σ i p).symm

/-- `activateFromIdx` preserves the underlying natural number. -/
@[simp]
theorem activateFromIdx_val (σ : FiniteTrace AP) (i : ℕ) (p : AP)
    (j : Fin σ.length) : (σ.activateFromIdx i p j).val = j.val := by
  rfl

/-- State lookup after `activateFrom` inserts `p` at positions `j ≥ i` and leaves `j < i`
unchanged. -/
theorem state_activateFrom (σ : FiniteTrace AP) (i : ℕ) (p : AP)
    (j : Fin (σ.activateFrom i p).length) :
    (σ.activateFrom i p).state j =
      if i ≤ j.val then insert p (σ.state (j.cast (length_activateFrom σ i p)))
      else σ.state (j.cast (length_activateFrom σ i p)) := by
  simp only [activateFrom, state, List.getElem_mapIdx]
  rfl

/-- At any position `j ≥ i`, `p` holds in `σ.activateFrom i p`. -/
theorem mem_state_activateFrom_of_le (σ : FiniteTrace AP) (i : ℕ) (p : AP)
    (j : Fin (σ.activateFrom i p).length) (hij : i ≤ j.val) :
    p ∈ (σ.activateFrom i p).state j := by
  rw [state_activateFrom]
  simp [hij]

/-- Every proposition holding in `σ` at `j` continues to hold after `activateFrom`. -/
theorem subset_state_activateFrom (σ : FiniteTrace AP) (i : ℕ) (p : AP)
    (j : Fin σ.length) :
    σ.state j ⊆ (σ.activateFrom i p).state (σ.activateFromIdx i p j) := by
  rw [state_activateFrom]
  have hcast : (σ.activateFromIdx i p j).cast (length_activateFrom σ i p) = j := Fin.ext rfl
  rw [hcast]
  split_ifs
  · exact Set.subset_insert p _
  · exact Set.Subset.rfl

/-- Extending a finite trace on the right by a list `ext` of additional future valuations
(Section 3.2, `main.tex:351-352`). -/
def extend (σ : FiniteTrace AP) (ext : List (Set AP)) : FiniteTrace AP :=
  ⟨σ.states ++ ext, List.append_ne_nil_of_left_ne_nil σ.nonempty ext⟩

/-- The length of an extended trace is `σ.length + ext.length`. -/
@[simp]
theorem length_extend (σ : FiniteTrace AP) (ext : List (Set AP)) :
    (σ.extend ext).length = σ.length + ext.length := by
  exact List.length_append

/-- Embed a time index of `σ` into `σ.extend ext`. -/
def embedLeft (σ : FiniteTrace AP) (ext : List (Set AP))
    (i : Fin σ.length) : Fin (σ.extend ext).length :=
  ⟨i.val, by
    rw [length_extend]
    exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

/-- `embedLeft` preserves the underlying natural number. -/
@[simp]
theorem embedLeft_val (σ : FiniteTrace AP) (ext : List (Set AP))
    (i : Fin σ.length) : (σ.embedLeft ext i).val = i.val := by
  rfl

/-- On indices within `σ`, `σ.extend ext` agrees with `σ`. -/
@[simp]
theorem state_extend_embedLeft (σ : FiniteTrace AP) (ext : List (Set AP))
    (i : Fin σ.length) :
    (σ.extend ext).state (σ.embedLeft ext i) = σ.state i := by
  simp [extend, embedLeft, state, List.getElem_append_left i.isLt]

/-- On indices beyond `σ`, `σ.extend ext` looks up into `ext`. -/
theorem state_extend_of_le (σ : FiniteTrace AP) (ext : List (Set AP))
    (j : Fin (σ.extend ext).length) (hj : σ.length ≤ j.val) :
    (σ.extend ext).state j = ext[j.val - σ.length]'(by
      have hlt : j.val < σ.length + ext.length := by simpa [length_extend] using j.isLt
      omega) := by
  have hj' : σ.states.length ≤ j.val := hj
  simp [extend, state, length, List.getElem_append_right hj']

/-- Quasi-infinite extension of a finite trace by `m` copies of a default future valuation `d`
(Section 3.2, `main.tex:351-352`). -/
@[expose]
def extendWithDefault (σ : FiniteTrace AP) (d : Set AP) (m : ℕ) : FiniteTrace AP :=
  σ.extend (List.replicate m d)

/-- Length of `extendWithDefault`. -/
@[simp]
theorem length_extendWithDefault (σ : FiniteTrace AP) (d : Set AP) (m : ℕ) :
    (σ.extendWithDefault d m).length = σ.length + m := by
  simp [extendWithDefault]

/-- Time reversal of a finite trace (`σ_{n-1} ⋯ σ₁ σ₀`). -/
def reverse (σ : FiniteTrace AP) : FiniteTrace AP :=
  ⟨σ.states.reverse, by
    intro h
    exact σ.nonempty (List.reverse_eq_nil_iff.mp h)⟩

/-- Time reversal preserves trace length. -/
@[simp]
theorem length_reverse (σ : FiniteTrace AP) : σ.reverse.length = σ.length := by
  exact List.length_reverse

/-- The reversed time index `n - 1 - i` inside `σ.reverse`. -/
def revIdx (σ : FiniteTrace AP) (i : Fin σ.length) : Fin σ.reverse.length :=
  ⟨σ.length - 1 - i.val, by
    rw [length_reverse]
    have hi : i.val < σ.length := i.isLt
    omega⟩

/-- The natural-number value of `revIdx`. -/
@[simp]
theorem revIdx_val (σ : FiniteTrace AP) (i : Fin σ.length) :
    (σ.revIdx i).val = σ.length - 1 - i.val := by
  rfl

/-- State lookup at the reversed index matches the original trace state. -/
@[simp]
theorem state_reverse_revIdx (σ : FiniteTrace AP) (i : Fin σ.length) :
    σ.reverse.state (σ.revIdx i) = σ.state i := by
  have hi : i.val < σ.states.length := i.isLt
  have h2 : σ.states.length - 1 - (σ.states.length - 1 - i.val) = i.val := by omega
  simp only [reverse, revIdx, state, length, List.getElem_reverse, h2]
  rfl

end FiniteTrace

/-- Finite-trace satisfaction relation `σ, i ⊨ φ` for `PLTL` formulas at position `0 ≤ i < n`
(Definition 2, `def:pltl-semantics`, `main.tex:203-242`). -/
def Satisfies {AP : Type u} (σ : FiniteTrace AP) (i : Fin σ.length) : Formula AP → Prop
  | .atom p => p ∈ σ.state i
  | .neg φ => ¬ Satisfies σ i φ
  | .conj φ ψ => Satisfies σ i φ ∧ Satisfies σ i ψ
  | .disj φ ψ => Satisfies σ i φ ∨ Satisfies σ i ψ
  | .iff φ ψ => Satisfies σ i φ ↔ Satisfies σ i ψ
  | .next φ => ∃ h : i.val + 1 < σ.length, Satisfies σ ⟨i.val + 1, h⟩ φ
  | .globally φ => ∀ j : Fin σ.length, i ≤ j → Satisfies σ j φ
  | .eventually φ => ∃ j : Fin σ.length, i ≤ j ∧ Satisfies σ j φ
  | .until φ ψ =>
      ∃ j : Fin σ.length, i ≤ j ∧ Satisfies σ j ψ ∧
        ∀ k : Fin σ.length, i ≤ k → k < j → Satisfies σ k φ
  | .previous φ =>
      ∃ _ : 0 < i.val,
        Satisfies σ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ φ
  | .historically φ => ∀ j : Fin σ.length, j ≤ i → Satisfies σ j φ
  | .once φ => ∃ j : Fin σ.length, j ≤ i ∧ Satisfies σ j φ
  | .since φ ψ =>
      ∃ j : Fin σ.length, j ≤ i ∧ Satisfies σ j ψ ∧
        ∀ k : Fin σ.length, j < k → k ≤ i → Satisfies σ k φ

section SatisfiesAPI

variable {AP : Type u} {σ : FiniteTrace AP} {i : Fin σ.length}

/-- Satisfaction of an atomic proposition `p` (Definition 2, `main.tex:212-213`). -/
@[simp]
theorem satisfies_atom (p : AP) :
    Satisfies σ i (.atom p) ↔ p ∈ σ.state i := by
  rfl

/-- Satisfaction of negation `¬φ` (Definition 2, `main.tex:214-215`). -/
@[simp]
theorem satisfies_neg (φ : Formula AP) :
    Satisfies σ i (.neg φ) ↔ ¬ Satisfies σ i φ := by
  rfl

/-- Satisfaction of conjunction `φ ∧ ψ` (Definition 2, `main.tex:216-217`). -/
theorem satisfies_conj (φ ψ : Formula AP) :
    Satisfies σ i (.conj φ ψ) ↔ Satisfies σ i φ ∧ Satisfies σ i ψ := by
  rfl

/-- Satisfaction of disjunction `φ ∨ ψ` (Definition 2, `main.tex:218-219`). -/
theorem satisfies_disj (φ ψ : Formula AP) :
    Satisfies σ i (.disj φ ψ) ↔ Satisfies σ i φ ∨ Satisfies σ i ψ := by
  rfl

/-- Satisfaction of bi-implication `φ ↔ ψ` (Definition 2, `main.tex:220-221`). -/
theorem satisfies_iff (φ ψ : Formula AP) :
    Satisfies σ i (.iff φ ψ) ↔ (Satisfies σ i φ ↔ Satisfies σ i ψ) := by
  rfl

/-- Satisfaction of strong next `○φ` (Definition 2, `main.tex:223-224`). -/
theorem satisfies_next (φ : Formula AP) :
    Satisfies σ i (.next φ) ↔
      ∃ h : i.val + 1 < σ.length, Satisfies σ ⟨i.val + 1, h⟩ φ := by
  rfl

/-- Satisfaction of globally `□φ` (Definition 2, `main.tex:225-226`). -/
theorem satisfies_globally (φ : Formula AP) :
    Satisfies σ i (.globally φ) ↔ ∀ j : Fin σ.length, i ≤ j → Satisfies σ j φ := by
  rfl

/-- Satisfaction of eventually `◇φ` (Definition 2, `main.tex:227-228`). -/
theorem satisfies_eventually (φ : Formula AP) :
    Satisfies σ i (.eventually φ) ↔ ∃ j : Fin σ.length, i ≤ j ∧ Satisfies σ j φ := by
  rfl

/-- Satisfaction of until `φ U ψ` (Definition 2, `main.tex:229-230`). -/
theorem satisfies_until (φ ψ : Formula AP) :
    Satisfies σ i (.until φ ψ) ↔
      ∃ j : Fin σ.length, i ≤ j ∧ Satisfies σ j ψ ∧
        ∀ k : Fin σ.length, i ≤ k → k < j → Satisfies σ k φ := by
  rfl

/-- Satisfaction of strong previous `○⁻¹φ` (Definition 2, `main.tex:232-233`). -/
theorem satisfies_previous (φ : Formula AP) :
    Satisfies σ i (.previous φ) ↔
      ∃ _ : 0 < i.val,
        Satisfies σ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ φ := by
  rfl

/-- Satisfaction of historically `□⁻¹φ` (Definition 2, `main.tex:234-235`). -/
theorem satisfies_historically (φ : Formula AP) :
    Satisfies σ i (.historically φ) ↔ ∀ j : Fin σ.length, j ≤ i → Satisfies σ j φ := by
  rfl

/-- Satisfaction of once `◇⁻¹φ` (Definition 2, `main.tex:236-237`). -/
theorem satisfies_once (φ : Formula AP) :
    Satisfies σ i (.once φ) ↔ ∃ j : Fin σ.length, j ≤ i ∧ Satisfies σ j φ := by
  rfl

/-- Satisfaction of since `φ S ψ` (Definition 2, `main.tex:238-239`). -/
theorem satisfies_since (φ ψ : Formula AP) :
    Satisfies σ i (.since φ ψ) ↔
      ∃ j : Fin σ.length, j ≤ i ∧ Satisfies σ j ψ ∧
        ∀ k : Fin σ.length, j < k → k ≤ i → Satisfies σ k φ := by
  rfl

end SatisfiesAPI

/-- Two `PLTL` formulas are semantically equivalent over finite traces if they agree at every
position of every finite trace. -/
def Equiv {AP : Type u} (φ ψ : Formula AP) : Prop :=
  ∀ (σ : FiniteTrace AP) (i : Fin σ.length), Satisfies σ i φ ↔ Satisfies σ i ψ

/-- Characterization of finite-trace semantic equivalence. -/
theorem equiv_iff {AP : Type u} {φ ψ : Formula AP} :
    Equiv φ ψ ↔ ∀ (σ : FiniteTrace AP) (i : Fin σ.length), Satisfies σ i φ ↔ Satisfies σ i ψ := by
  rfl

namespace Formula

variable {AP : Type u}

/-- The propositional fragment of `PLTL` (red part of Definition 1, used in level 1 of
*Tempus fugit*, `main.tex:179-184, 406`). -/
inductive IsPropositional : Formula AP → Prop where
  /-- An atomic proposition is propositional. -/
  | atom (p : AP) : IsPropositional (.atom p)
  /-- Negation preserves the propositional fragment. -/
  | neg {φ : Formula AP} : IsPropositional φ → IsPropositional (.neg φ)
  /-- Conjunction preserves the propositional fragment. -/
  | conj {φ ψ : Formula AP} : IsPropositional φ → IsPropositional ψ → IsPropositional (.conj φ ψ)
  /-- Disjunction preserves the propositional fragment. -/
  | disj {φ ψ : Formula AP} : IsPropositional φ → IsPropositional ψ → IsPropositional (.disj φ ψ)
  /-- Bi-implication preserves the propositional fragment. -/
  | iff {φ ψ : Formula AP} : IsPropositional φ → IsPropositional ψ → IsPropositional (.iff φ ψ)

/-- The past fragment of `PLTL` (propositional connectives plus past modalities
`○⁻¹, □⁻¹, ◇⁻¹, S`, `main.tex:190-194, 407`). -/
inductive IsPast : Formula AP → Prop where
  /-- An atomic proposition is in the past fragment. -/
  | atom (p : AP) : IsPast (.atom p)
  /-- Negation preserves the past fragment. -/
  | neg {φ : Formula AP} : IsPast φ → IsPast (.neg φ)
  /-- Conjunction preserves the past fragment. -/
  | conj {φ ψ : Formula AP} : IsPast φ → IsPast ψ → IsPast (.conj φ ψ)
  /-- Disjunction preserves the past fragment. -/
  | disj {φ ψ : Formula AP} : IsPast φ → IsPast ψ → IsPast (.disj φ ψ)
  /-- Bi-implication preserves the past fragment. -/
  | iff {φ ψ : Formula AP} : IsPast φ → IsPast ψ → IsPast (.iff φ ψ)
  /-- Strong previous preserves the past fragment. -/
  | previous {φ : Formula AP} : IsPast φ → IsPast (.previous φ)
  /-- Historically preserves the past fragment. -/
  | historically {φ : Formula AP} : IsPast φ → IsPast (.historically φ)
  /-- Once preserves the past fragment. -/
  | once {φ : Formula AP} : IsPast φ → IsPast (.once φ)
  /-- Since preserves the past fragment. -/
  | since {φ ψ : Formula AP} : IsPast φ → IsPast ψ → IsPast (.since φ ψ)

/-- The pure-future fragment of `PLTL` (propositional connectives plus future modalities
`○, □, ◇, U`, `main.tex:185-189, 408`). -/
inductive IsFuture : Formula AP → Prop where
  /-- An atomic proposition is in the future fragment. -/
  | atom (p : AP) : IsFuture (.atom p)
  /-- Negation preserves the future fragment. -/
  | neg {φ : Formula AP} : IsFuture φ → IsFuture (.neg φ)
  /-- Conjunction preserves the future fragment. -/
  | conj {φ ψ : Formula AP} : IsFuture φ → IsFuture ψ → IsFuture (.conj φ ψ)
  /-- Disjunction preserves the future fragment. -/
  | disj {φ ψ : Formula AP} : IsFuture φ → IsFuture ψ → IsFuture (.disj φ ψ)
  /-- Bi-implication preserves the future fragment. -/
  | iff {φ ψ : Formula AP} : IsFuture φ → IsFuture ψ → IsFuture (.iff φ ψ)
  /-- Strong next preserves the future fragment. -/
  | next {φ : Formula AP} : IsFuture φ → IsFuture (.next φ)
  /-- Globally preserves the future fragment. -/
  | globally {φ : Formula AP} : IsFuture φ → IsFuture (.globally φ)
  /-- Eventually preserves the future fragment. -/
  | eventually {φ : Formula AP} : IsFuture φ → IsFuture (.eventually φ)
  /-- Until preserves the future fragment. -/
  | until {φ ψ : Formula AP} : IsFuture φ → IsFuture ψ → IsFuture (.until φ ψ)

/-- The `until`/`since`-free fragment currently used on cards in *Tempus fugit*
(Section 3.2, `main.tex:350`). -/
inductive IsGameFragment : Formula AP → Prop where
  /-- An atomic proposition is in the game fragment. -/
  | atom (p : AP) : IsGameFragment (.atom p)
  /-- Negation preserves the game fragment. -/
  | neg {φ : Formula AP} : IsGameFragment φ → IsGameFragment (.neg φ)
  /-- Conjunction preserves the game fragment. -/
  | conj {φ ψ : Formula AP} : IsGameFragment φ → IsGameFragment ψ → IsGameFragment (.conj φ ψ)
  /-- Disjunction preserves the game fragment. -/
  | disj {φ ψ : Formula AP} : IsGameFragment φ → IsGameFragment ψ → IsGameFragment (.disj φ ψ)
  /-- Bi-implication preserves the game fragment. -/
  | iff {φ ψ : Formula AP} : IsGameFragment φ → IsGameFragment ψ → IsGameFragment (.iff φ ψ)
  /-- Strong next preserves the game fragment. -/
  | next {φ : Formula AP} : IsGameFragment φ → IsGameFragment (.next φ)
  /-- Globally preserves the game fragment. -/
  | globally {φ : Formula AP} : IsGameFragment φ → IsGameFragment (.globally φ)
  /-- Eventually preserves the game fragment. -/
  | eventually {φ : Formula AP} : IsGameFragment φ → IsGameFragment (.eventually φ)
  /-- Strong previous preserves the game fragment. -/
  | previous {φ : Formula AP} : IsGameFragment φ → IsGameFragment (.previous φ)
  /-- Historically preserves the game fragment. -/
  | historically {φ : Formula AP} : IsGameFragment φ → IsGameFragment (.historically φ)
  /-- Once preserves the game fragment. -/
  | once {φ : Formula AP} : IsGameFragment φ → IsGameFragment (.once φ)

/-- The Basic Temporal Logic (`BTL`) fragment of `PLTL`: propositional connectives plus
`□`, `◇`, `□⁻¹`, `◇⁻¹` (matching `Cslib.Logic.Modal.BTL`). -/
inductive IsBTL : Formula AP → Prop where
  /-- An atomic proposition is in the BTL fragment. -/
  | atom (p : AP) : IsBTL (.atom p)
  /-- Negation preserves the BTL fragment. -/
  | neg {φ : Formula AP} : IsBTL φ → IsBTL (.neg φ)
  /-- Conjunction preserves the BTL fragment. -/
  | conj {φ ψ : Formula AP} : IsBTL φ → IsBTL ψ → IsBTL (.conj φ ψ)
  /-- Disjunction preserves the BTL fragment. -/
  | disj {φ ψ : Formula AP} : IsBTL φ → IsBTL ψ → IsBTL (.disj φ ψ)
  /-- Bi-implication preserves the BTL fragment. -/
  | iff {φ ψ : Formula AP} : IsBTL φ → IsBTL ψ → IsBTL (.iff φ ψ)
  /-- Globally preserves the BTL fragment. -/
  | globally {φ : Formula AP} : IsBTL φ → IsBTL (.globally φ)
  /-- Eventually preserves the BTL fragment. -/
  | eventually {φ : Formula AP} : IsBTL φ → IsBTL (.eventually φ)
  /-- Historically preserves the BTL fragment. -/
  | historically {φ : Formula AP} : IsBTL φ → IsBTL (.historically φ)
  /-- Once preserves the BTL fragment. -/
  | once {φ : Formula AP} : IsBTL φ → IsBTL (.once φ)

end Formula

end Papers.arxiv_2607_05062
