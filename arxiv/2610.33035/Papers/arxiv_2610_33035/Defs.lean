module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality

/-!
# Core Definitions for the Autocomplete Election Model

This module establishes the foundational mathematical structures for ranked-choice ballots,
preference profiles, succession graphs, succession matrices, and probability distributions over
nonempty ballots, following Sections 2, 3, 4, and 8 of Duchin and Tapp (`arXiv:2610.33035v1`).

## Main declarations

- `Ballot`, `NonemptyBallot`, `Profile`: duplicate-free rankings on a finite candidate set `C`
  and multiset preference profiles.
- `extendedWalk`, `HasAdj`: extended ballot walks on `Option C` (`none` = `\star`, `some i` =
  candidate `i`) and immediate-succession adjacency.
- `mentionFreq`, `avgBallotLength`, `pairFreq`, `successionMatrix`: empirical mention
  frequencies, mean ballot length, substring frequencies, and the `(m + 1) × (m + 1)`
  succession matrix `M(P)`.
- `stoppingWeight`, `IsTwoSided`, `HasCandidateCycleThrough`, `IsAcyclicMatrix`,
  `IsFullCirculation`, `IsOrderedProfile`: structural properties of profiles and transition
  matrices.
- `BallotDist`, `distSuccessionMatrix`: probability distributions `ν ∈ Δ(ℬ)` on nonempty ballots
  and the induced succession-matrix map `g : Δ(ℬ) → ℳ`.
- `example3Profile`, `example3_successionMatrix_entries`: verification of the 3-candidate example in
  Section 3.

## Source correspondence

- Section 2 (`sec:prelims`), Section 3 (`sec:succession`, Definition of succession and
  autocomplete, 3-candidate Example), Section 4.2 (`def:stopping`), and Section 8 (`sec:iteration`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

/-- A ballot on a candidate type `C` is a duplicate-free list of ranked candidates. -/
abbrev Ballot (C : Type*) := {l : List C // l.Nodup}

/-- A nonempty ballot on a candidate type `C` is a nonempty duplicate-free list of candidates. -/
abbrev NonemptyBallot (C : Type*) := {l : List C // l.Nodup ∧ l ≠ []}

/-- A preference profile on `C` is a finite multiset of nonempty ballots. -/
abbrev Profile (C : Type*) := Multiset (NonemptyBallot C)

/-- The six ballot-generation rules considered in the autocomplete model. -/
inductive GenerationRule : Type where
  | reject
  | terminate
  | keepFirst
  | lerw
  | sarw
  | maxEntropy
  deriving DecidableEq, Repr

/-- The four random-walk reconstitution rules analyzed in the iteration dynamics. -/
def isIterationWalkRule : GenerationRule → Bool
  | .terminate | .sarw | .lerw | .keepFirst => true
  | .reject | .maxEntropy => false

section BallotBasics

variable {C : Type*}

/-- A candidate `i` is ranked on a nonempty ballot `σ`. -/
def RankedOn (i : C) (σ : NonemptyBallot C) : Prop := i ∈ σ.1

/-- The number of candidates ranked on a nonempty ballot `σ`. -/
def ballotLength (σ : NonemptyBallot C) : ℕ := σ.1.length

/-- A ballot is complete if it ranks every candidate in `C`. -/
def IsCompleteBallot [Fintype C] (σ : NonemptyBallot C) : Prop :=
  σ.1.length = Fintype.card C

/-- A ballot is a bullet vote if it ranks exactly one candidate. -/
def IsBulletVote (σ : NonemptyBallot C) : Prop := σ.1.length = 1

@[simp]
lemma rankedOn_iff (i : C) (σ : NonemptyBallot C) : RankedOn i σ ↔ i ∈ σ.1 := by
  unfold RankedOn; rfl

@[simp]
lemma ballotLength_eq (σ : NonemptyBallot C) : ballotLength σ = σ.1.length := by
  unfold ballotLength; rfl

@[simp]
lemma isCompleteBallot_iff [Fintype C] (σ : NonemptyBallot C) :
    IsCompleteBallot σ ↔ σ.1.length = Fintype.card C := by
  unfold IsCompleteBallot; rfl

@[simp]
lemma isBulletVote_iff (σ : NonemptyBallot C) :
    IsBulletVote σ ↔ σ.1.length = 1 := by
  unfold IsBulletVote; rfl

lemma ballotLength_pos (σ : NonemptyBallot C) : 0 < ballotLength σ :=
  List.length_pos_iff.mpr σ.2.2

lemma ballotLength_le_card [Fintype C] (σ : NonemptyBallot C) :
    ballotLength σ ≤ Fintype.card C :=
  σ.2.1.length_le_card

instance instFintypeNonemptyBallot [Fintype C] :
    Fintype (NonemptyBallot C) :=
  Fintype.ofEquiv {x : {l : List C // l.Nodup} // x.1 ≠ []}
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun σ => ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The extended walk on `Option C` obtained by bracketing a ballot with the start/stop symbol
`none` (`\star`). -/
def extendedWalk (σ : NonemptyBallot C) : List (Option C) :=
  none :: (σ.1.map some ++ [none])

lemma extendedWalk_def (σ : NonemptyBallot C) :
    extendedWalk σ = none :: (σ.1.map some ++ [none]) := by
  unfold extendedWalk; rfl

/-- Immediate succession `x → y` on the extended walk of a ballot `σ`. -/
def HasAdj (σ : NonemptyBallot C) (x y : Option C) : Prop :=
  (x, y) ∈ (extendedWalk σ).zip (extendedWalk σ).tail

lemma hasAdj_iff (σ : NonemptyBallot C) (x y : Option C) :
    HasAdj σ x y ↔ (x, y) ∈ (extendedWalk σ).zip (extendedWalk σ).tail := by
  unfold HasAdj; rfl

instance instDecidableHasAdj [DecidableEq C] (σ : NonemptyBallot C) (x y : Option C) :
    Decidable (HasAdj σ x y) :=
  inferInstanceAs (Decidable ((x, y) ∈ (extendedWalk σ).zip (extendedWalk σ).tail))

private lemma mem_zip_tail_iff_exists {α : Type*} (l : List α) (p : α × α) :
    p ∈ l.zip l.tail ↔ ∃ l₁ l₂, l = l₁ ++ p.1 :: p.2 :: l₂ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil, false_iff, not_exists]
      intro l₁ l₂ h
      cases l₁ <;> simp at h
    | cons b u =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨[], u, rfl⟩
        · obtain ⟨l₁, l₂, h_eq⟩ := ih.mp h
          exact ⟨a :: l₁, l₂, by simp [h_eq]⟩
      · rintro ⟨l₁, l₂, h_eq⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h_eq
          left
          exact Prod.ext h_eq.1.symm h_eq.2.1.symm
        | cons c l₁' =>
          simp only [List.cons_append, List.cons.injEq] at h_eq
          right
          exact ih.mpr ⟨l₁', l₂, h_eq.2⟩

lemma hasAdj_iff_exists (σ : NonemptyBallot C) (x y : Option C) :
    HasAdj σ x y ↔ ∃ l₁ l₂, extendedWalk σ = l₁ ++ x :: y :: l₂ :=
  mem_zip_tail_iff_exists (extendedWalk σ) (x, y)

private lemma nodup_map_some_append_none (σ : NonemptyBallot C) :
    (σ.1.map some ++ [none]).Nodup := by
  refine List.nodup_append.mpr ⟨σ.2.1.map (Option.some_injective C), List.nodup_singleton _, ?_⟩
  intro u hu v hv
  rcases List.mem_map.mp hu with ⟨c, _, rfl⟩
  rw [List.mem_singleton.mp hv]
  exact Option.some_ne_none c

private lemma mem_zip_tail_left_mem {α : Type*} {w : List α} {x y : α}
    (h : (x, y) ∈ w.zip w.tail) : x ∈ w :=
  (List.of_mem_zip h).1

private lemma mem_zip_tail_right_mem {α : Type*} {w : List α} {x y : α}
    (h : (x, y) ∈ w.zip w.tail) : y ∈ w.tail :=
  (List.of_mem_zip h).2

/-- In any list `w` where `x` occurs at most once (`w.Nodup`), if `x` has a successor in
`w.zip w.tail`, that successor is unique. -/
private lemma zip_tail_right_unique_of_nodup {α : Type*} {w : List α} (hw : w.Nodup)
    {x y₁ y₂ : α} (h₁ : (x, y₁) ∈ w.zip w.tail) (h₂ : (x, y₂) ∈ w.zip w.tail) :
    y₁ = y₂ := by
  induction w with
  | nil => simp at h₁
  | cons a t ih =>
    cases t with
    | nil => simp at h₁
    | cons b u =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h₁ h₂
      have ha_not : a ∉ b :: u := (List.nodup_cons.mp hw).1
      rcases h₁ with ⟨h1a, h1b⟩ | h1 <;> rcases h₂ with ⟨h2a, h2b⟩ | h2
      · exact h1b.trans h2b.symm
      · subst h1a
        exact absurd (mem_zip_tail_left_mem h2) ha_not
      · subst h2a
        exact absurd (mem_zip_tail_left_mem h1) ha_not
      · exact ih (List.nodup_cons.mp hw).2 h1 h2

/-- In any list `w` where `y` occurs at most once (`w.Nodup`), if `y` has a predecessor in
`w.zip w.tail`, that predecessor is unique. -/
private lemma zip_tail_left_unique_of_nodup {α : Type*} {w : List α} (hw : w.Nodup)
    {x₁ x₂ y : α} (h₁ : (x₁, y) ∈ w.zip w.tail) (h₂ : (x₂, y) ∈ w.zip w.tail) :
    x₁ = x₂ := by
  induction w with
  | nil => simp at h₁
  | cons a t ih =>
    cases t with
    | nil => simp at h₁
    | cons b u =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h₁ h₂
      have hb_not : b ∉ u := (List.nodup_cons.mp (List.nodup_cons.mp hw).2).1
      rcases h₁ with ⟨h1a, h1b⟩ | h1 <;> rcases h₂ with ⟨h2a, h2b⟩ | h2
      · exact h1a.trans h2a.symm
      · subst h1b
        have hy_u : y ∈ u := by simpa using mem_zip_tail_right_mem h2
        exact absurd hy_u hb_not
      · subst h2b
        have hy_u : y ∈ u := by simpa using mem_zip_tail_right_mem h1
        exact absurd hy_u hb_not
      · exact ih (List.nodup_cons.mp hw).2 h1 h2

private lemma hasAdj_some_iff_mem_zip_tail (σ : NonemptyBallot C) (i : C) (y : Option C) :
    HasAdj σ (some i) y ↔
      (some i, y) ∈ (σ.1.map some ++ [none]).zip (σ.1.map some ++ [none]).tail := by
  rcases σ with ⟨l, _, hne⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp [HasAdj, extendedWalk]

private lemma none_not_mem_map_some (l : List C) : (none : Option C) ∉ l.map some := by
  simp

private lemma not_mem_zip_tail_append_singleton {α : Type*} (l : List α) (z y : α) (hz : z ∉ l) :
    (z, y) ∉ (l ++ [z]).zip (l ++ [z]).tail := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at hz
    rcases hz with ⟨hne, hzt⟩
    cases t with
    | nil =>
      simp only [List.singleton_append, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton, Prod.mk.injEq, not_and]
      intro h
      exact absurd h hne
    | cons b u =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons,
        Prod.mk.injEq, not_or, not_and]
      exact ⟨fun h => absurd h hne, ih hzt⟩

lemma not_hasAdj_none_none (σ : NonemptyBallot C) : ¬ HasAdj σ none none := by
  intro h
  rcases σ with ⟨l, _, hne⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [HasAdj, extendedWalk, List.map_cons, List.cons_append, List.tail_cons,
      List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at h
    exact not_mem_zip_tail_append_singleton ((a :: t).map some) none none
      (none_not_mem_map_some _) h

lemma not_hasAdj_self (σ : NonemptyBallot C) (x : Option C) : ¬ HasAdj σ x x := by
  cases x with
  | none => exact not_hasAdj_none_none σ
  | some i =>
    intro h
    have hmem := (hasAdj_some_iff_mem_zip_tail σ i (some i)).mp h
    have hnodup := nodup_map_some_append_none σ
    obtain ⟨l₁, l₂, h_eq⟩ := (mem_zip_tail_iff_exists _ _).mp hmem
    rw [h_eq] at hnodup
    exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1 (List.mem_cons_self ..)

lemma hasAdj_none_some_iff (σ : NonemptyBallot C) (i : C) :
    HasAdj σ none (some i) ↔ σ.1.head? = some i := by
  rcases σ with ⟨l, hnodup, hne⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [HasAdj, extendedWalk, List.map_cons, List.cons_append, List.tail_cons,
      List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and, Option.some.injEq,
      List.head?_cons]
    constructor
    · rintro (rfl | hmem)
      · rfl
      · exact absurd hmem (not_mem_zip_tail_append_singleton ((a :: t).map some) none (some i)
          (none_not_mem_map_some _))
    · intro h
      left
      exact h.symm

lemma hasAdj_some_none_iff (σ : NonemptyBallot C) (i : C) :
    HasAdj σ (some i) none ↔ σ.1.getLast? = some i := by
  constructor
  · intro h
    have hmem := (hasAdj_some_iff_mem_zip_tail σ i none).mp h
    obtain ⟨l₁, l₂, h_eq⟩ := (mem_zip_tail_iff_exists _ _).mp hmem
    have hnodup := nodup_map_some_append_none σ
    rw [h_eq] at hnodup
    cases l₂ with
    | nil =>
      have hmap : σ.1.map some = l₁ ++ [some i] := by
        have := congrArg List.dropLast h_eq
        simpa using this
      have hlast : (σ.1.map some).getLast? = some (some i) := by
        rw [hmap]
        simp
      rw [List.getLast?_map] at hlast
      cases hgl : σ.1.getLast? with
      | none => simp [hgl] at hlast
      | some c =>
        simp only [hgl, Option.map_some, Option.some.injEq] at hlast
        exact congrArg some hlast
    | cons z l₂' =>
      exfalso
      refine not_mem_zip_tail_append_singleton (σ.1.map some) none z (none_not_mem_map_some _) ?_
      rw [mem_zip_tail_iff_exists]
      exact ⟨l₁ ++ [some i], l₂', by simpa [List.append_assoc] using h_eq⟩
  · intro hlast
    obtain ⟨p, a, hp⟩ := List.eq_nil_or_concat σ.1 |>.resolve_left σ.2.2
    rw [List.concat_eq_append] at hp
    rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    rw [hasAdj_iff_exists]
    refine ⟨none :: p.map some, [], ?_⟩
    simp [extendedWalk, hp]

lemma hasAdj_some_some_iff (σ : NonemptyBallot C) (i j : C) :
    HasAdj σ (some i) (some j) ↔ ∃ l₁ l₂, σ.1 = l₁ ++ i :: j :: l₂ := by
  rw [hasAdj_iff_exists]
  constructor
  · rintro ⟨l₁, l₂, h_eq⟩
    cases l₁ with
    | nil => simp [extendedWalk] at h_eq
    | cons a l₁' =>
      simp only [extendedWalk, List.cons_append, List.cons.injEq] at h_eq
      cases l₂ using List.reverseRecOn with
      | nil =>
        have := congrArg List.getLast? h_eq.2
        simp at this
      | append_singleton l₂' z =>
        have h_eq' : σ.1.map some ++ [none] = (l₁' ++ some i :: some j :: l₂') ++ [z] := by
          simpa [List.append_assoc] using h_eq.2
        have hz : none = z := by
          have hgl := congrArg List.getLast? h_eq'
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, List.getLast?_singleton, Option.some.injEq] at hgl
          exact hgl
        subst hz
        have hmap : σ.1.map some = l₁' ++ some i :: some j :: l₂' :=
          List.append_inj_left' h_eq' rfl
        have hi_elem : σ.1[l₁'.length]? = some i := by
          have hidx := congrArg (fun l => l[l₁'.length]?) hmap
          simp only [List.getElem?_map, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero] at hidx
          cases h0 : σ.1[l₁'.length]? with
          | none => simp [h0] at hidx
          | some c =>
            simp only [h0, Option.map_some, Option.some.injEq] at hidx
            exact congrArg some hidx
        have hj_elem : σ.1[l₁'.length + 1]? = some j := by
          have hidx := congrArg (fun l => l[l₁'.length + 1]?) hmap
          have hle : l₁'.length ≤ l₁'.length + 1 := Nat.le_succ _
          simp only [List.getElem?_map, List.getElem?_append_right hle,
            Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero] at hidx
          cases h1 : σ.1[l₁'.length + 1]? with
          | none => simp [h1] at hidx
          | some c =>
            simp only [h1, Option.map_some, Option.some.injEq] at hidx
            exact congrArg some hidx
        refine ⟨σ.1.take l₁'.length, σ.1.drop (l₁'.length + 2), ?_⟩
        have hsplit1 := List.take_append_drop l₁'.length σ.1
        have hd1 : (σ.1.drop l₁'.length).head? = some i := by
          rw [List.head?_drop]; exact hi_elem
        have hd2 : (σ.1.drop (l₁'.length + 1)).head? = some j := by
          rw [List.head?_drop]; exact hj_elem
        have hdrop1 : σ.1.drop l₁'.length = i :: j :: σ.1.drop (l₁'.length + 2) := by
          rw [← List.cons_head?_tail hd1, List.tail_drop,
            ← List.cons_head?_tail hd2, List.tail_drop]
        calc
          σ.1 = σ.1.take l₁'.length ++ σ.1.drop l₁'.length := hsplit1.symm
          _ = σ.1.take l₁'.length ++ i :: j :: σ.1.drop (l₁'.length + 2) := by rw [hdrop1]
  · rintro ⟨l₁, l₂, h_eq⟩
    refine ⟨none :: l₁.map some, l₂.map some ++ [none], ?_⟩
    simp [extendedWalk, h_eq]

/-- Every ballot `σ` has a unique successor `y : Option C` for `none` (`\star`), namely `some`
of its first candidate. -/
lemma existsUnique_hasAdj_none_left (σ : NonemptyBallot C) :
    ∃! y : Option C, HasAdj σ none y := by
  rcases σ with ⟨l, hnodup, hne⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    refine ⟨some a, (hasAdj_none_some_iff ⟨a :: t, hnodup, hne⟩ a).mpr rfl, ?_⟩
    intro y hy
    cases y with
    | none => exact absurd hy (not_hasAdj_none_none _)
    | some b =>
      have hb := (hasAdj_none_some_iff ⟨a :: t, hnodup, hne⟩ b).mp hy
      simp only [List.head?_cons, Option.some.injEq] at hb
      exact congrArg some hb.symm

/-- Every ballot `σ` has a unique predecessor `x : Option C` for `none` (`\star`), namely `some`
of its last candidate. -/
lemma existsUnique_hasAdj_none_right (σ : NonemptyBallot C) :
    ∃! x : Option C, HasAdj σ x none := by
  obtain ⟨p, a, hp⟩ := List.eq_nil_or_concat σ.1 |>.resolve_left σ.2.2
  rw [List.concat_eq_append] at hp
  have hgl : σ.1.getLast? = some a := by
    rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  refine ⟨some a, (hasAdj_some_none_iff σ a).mpr hgl, ?_⟩
  intro x hx
  cases x with
  | none => exact absurd hx (not_hasAdj_none_none _)
  | some b =>
    have hb := (hasAdj_some_none_iff σ b).mp hx
    rw [hgl, Option.some.injEq] at hb
    exact congrArg some hb.symm

/-- A candidate `i` has a unique successor `y : Option C` on `σ` iff `i` is ranked on `σ`. -/
lemma existsUnique_hasAdj_some_left_iff (σ : NonemptyBallot C) (i : C) :
    (∃! y : Option C, HasAdj σ (some i) y) ↔ i ∈ σ.1 := by
  constructor
  · rintro ⟨y, hy, _⟩
    cases y with
    | none => exact List.mem_of_getLast? ((hasAdj_some_none_iff σ i).mp hy)
    | some j =>
      obtain ⟨l₁, l₂, h_eq⟩ := (hasAdj_some_some_iff σ i j).mp hy
      rw [h_eq]; simp
  · intro hi
    obtain ⟨l₁, l₂, h_eq⟩ := List.append_of_mem hi
    have hnodup := nodup_map_some_append_none σ
    cases l₂ with
    | nil =>
      have hy₀ : HasAdj σ (some i) none :=
        (hasAdj_some_none_iff σ i).mpr (by simp [h_eq])
      exact ⟨none, hy₀, fun y hy =>
        zip_tail_right_unique_of_nodup hnodup
          ((hasAdj_some_iff_mem_zip_tail σ i y).mp hy)
          ((hasAdj_some_iff_mem_zip_tail σ i none).mp hy₀)⟩
    | cons j l₂' =>
      have hy₀ : HasAdj σ (some i) (some j) :=
        (hasAdj_some_some_iff σ i j).mpr ⟨l₁, l₂', h_eq⟩
      exact ⟨some j, hy₀, fun y hy =>
        zip_tail_right_unique_of_nodup hnodup
          ((hasAdj_some_iff_mem_zip_tail σ i y).mp hy)
          ((hasAdj_some_iff_mem_zip_tail σ i (some j)).mp hy₀)⟩

/-- A candidate `j` has a unique predecessor `x : Option C` on `σ` iff `j` is ranked on `σ`. -/
lemma existsUnique_hasAdj_some_right_iff (σ : NonemptyBallot C) (j : C) :
    (∃! x : Option C, HasAdj σ x (some j)) ↔ j ∈ σ.1 := by
  constructor
  · rintro ⟨x, hx, _⟩
    cases x with
    | none => exact List.mem_of_head? ((hasAdj_none_some_iff σ j).mp hx)
    | some i =>
      obtain ⟨l₁, l₂, h_eq⟩ := (hasAdj_some_some_iff σ i j).mp hx
      rw [h_eq]; simp
  · intro hj
    obtain ⟨l₁, l₂, h_eq⟩ := List.append_of_mem hj
    have hnodup := nodup_map_some_append_none σ
    cases l₁ using List.reverseRecOn with
    | nil =>
      have hx₀ : HasAdj σ none (some j) :=
        (hasAdj_none_some_iff σ j).mpr (by simp [h_eq])
      refine ⟨none, hx₀, fun x hx => ?_⟩
      cases x with
      | none => rfl
      | some k =>
        exfalso
        obtain ⟨m₁, m₂, hm⟩ := (hasAdj_some_some_iff σ k j).mp hx
        have hnodup_s := σ.2.1
        rw [h_eq] at hnodup_s
        have hj_not_l₂ : j ∉ l₂ := (List.nodup_cons.mp hnodup_s).1
        have hnd := σ.2.1
        rw [hm] at hnd
        have hk_not_jm₂ : k ∉ j :: m₂ :=
          (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
        have hk_mem_jl₂ : k ∈ j :: l₂ := by
          have : k ∈ m₁ ++ k :: j :: m₂ := by simp
          rw [← hm, h_eq] at this
          simpa using this
        simp only [List.mem_cons] at hk_mem_jl₂
        rcases hk_mem_jl₂ with rfl | _
        · exact hk_not_jm₂ (List.mem_cons_self ..)
        · cases m₁ with
          | nil =>
            simp only [List.nil_append] at hm
            have hcons := hm ▸ h_eq
            simp only [List.nil_append, List.cons.injEq] at hcons
            exact hj_not_l₂ (hcons.2 ▸ List.mem_cons_self ..)
          | cons b m₁' =>
            have hcons := hm ▸ h_eq
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hcons
            exact hj_not_l₂ (hcons.2 ▸ by simp)
    | append_singleton l₁' i =>
      have h_eq' : σ.1 = l₁' ++ i :: j :: l₂ := by simpa [List.append_assoc] using h_eq
      have hx₀ : HasAdj σ (some i) (some j) :=
        (hasAdj_some_some_iff σ i j).mpr ⟨l₁', l₂, h_eq'⟩
      refine ⟨some i, hx₀, fun x hx => ?_⟩
      cases x with
      | none =>
        exfalso
        have hh := (hasAdj_none_some_iff σ j).mp hx
        rw [h_eq'] at hh
        have hnodup_s := σ.2.1
        rw [h_eq'] at hnodup_s
        have hj_not_l₁' : j ∉ l₁' := fun hj_in =>
          (List.nodup_append.mp hnodup_s).2.2 j hj_in j
            (List.mem_cons_of_mem i (List.mem_cons_self ..)) rfl
        cases l₁' with
        | nil =>
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
          subst hh
          simp at hnodup_s
        | cons a t =>
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
          subst hh
          exact hj_not_l₁' (List.mem_cons_self ..)
      | some k =>
        exact zip_tail_left_unique_of_nodup hnodup
          ((hasAdj_some_iff_mem_zip_tail σ k (some j)).mp hx)
          ((hasAdj_some_iff_mem_zip_tail σ i (some j)).mp hx₀)

end BallotBasics

section ProfileSuccession

variable {C : Type*}

/-- Number of ballots in `P` that rank candidate `i`. -/
def mentionCount [DecidableEq C] (P : Profile C) (i : C) : ℕ :=
  (P.filter (fun σ => i ∈ σ.1)).card

/-- Fraction of ballots in `P` that rank candidate `i`. -/
noncomputable def mentionFreq [DecidableEq C] (P : Profile C) (i : C) : ℝ :=
  (mentionCount P i : ℝ) / (Multiset.card P : ℝ)

/-- Extended mention frequency `μ` on `Option C`, with `μ_⋆ = 1`. -/
noncomputable def extMentionFreq [DecidableEq C] (P : Profile C) : Option C → ℝ
  | none => 1
  | some i => mentionFreq P i

/-- Average ballot length `L` in a profile `P`. -/
noncomputable def avgBallotLength (P : Profile C) : ℝ :=
  ((P.map (fun σ => σ.1.length)).sum : ℝ) / (Multiset.card P : ℝ)

/-- Number of ballots in `P` in which `y` immediately follows `x` on the extended walk. -/
def pairCount [DecidableEq C] (P : Profile C) (x y : Option C) : ℕ :=
  (P.filter (fun σ => HasAdj σ x y)).card

/-- Absolute frequency `y_{xy}` of the adjacent pair `xy` across ballots in `P`. -/
noncomputable def pairFreq [DecidableEq C] (P : Profile C) (x y : Option C) : ℝ :=
  (pairCount P x y : ℝ) / (Multiset.card P : ℝ)

/-- The `(m + 1) × (m + 1)` succession matrix `M(P)` on `Option C` (`none` = `\star`). -/
noncomputable def successionMatrix [DecidableEq C] (P : Profile C) :
    Matrix (Option C) (Option C) ℝ :=
  Matrix.of fun x y =>
    match x with
    | none => pairFreq P none y
    | some i => (pairCount P (some i) y : ℝ) / (mentionCount P i : ℝ)

/-- Stopping weight `T_i = m_{i⋆}` of candidate `i` in a transition matrix `M`. -/
def stoppingWeight (M : Matrix (Option C) (Option C) ℝ) (i : C) : ℝ :=
  M (some i) none

/-- A transition matrix `M` on `Option C` is two-sided if every candidate has positive probability
of being ranked first (`m_{⋆i} > 0`) and positive stopping weight (`m_{i⋆} > 0`). -/
def IsTwoSided (M : Matrix (Option C) (Option C) ℝ) : Prop :=
  (∀ i : C, 0 < M none (some i)) ∧ (∀ i : C, 0 < M (some i) none)

/-- Candidate `i` lies on a positive-weight candidate cycle in `M` (a nonempty directed cycle
passing solely through candidates in `C`). -/
def HasCandidateCycleThrough (M : Matrix (Option C) (Option C) ℝ) (i : C) : Prop :=
  ∃ (k : ℕ) (γ : Fin (k + 1) → C),
    γ 0 = i ∧
    (∀ t : Fin k, 0 < M (some (γ t.castSucc)) (some (γ t.succ))) ∧
    0 < M (some (γ ⟨k, Nat.lt_succ_self k⟩)) (some (γ 0))

/-- `M` has at least one positive-weight candidate cycle. -/
def HasCandidateCycle (M : Matrix (Option C) (Option C) ℝ) : Prop :=
  ∃ i : C, HasCandidateCycleThrough M i

/-- `M` is acyclic if it has no positive-weight candidate cycle. -/
def IsAcyclicMatrix (M : Matrix (Option C) (Option C) ℝ) : Prop :=
  ¬ HasCandidateCycle M

/-- A preference profile `P` has full circulation if every candidate is sometimes ranked first,
sometimes ranked last, and lies on a positive-weight candidate cycle in `M(P)`. -/
def IsFullCirculation [DecidableEq C] (P : Profile C) : Prop :=
  (∀ i : C, 0 < successionMatrix P none (some i)) ∧
  (∀ i : C, 0 < successionMatrix P (some i) none) ∧
  (∀ i : C, HasCandidateCycleThrough (successionMatrix P) i)

/-- A profile `P` is ordered if there is a strict total order on `C` respected by every ballot
in `P`. -/
def IsOrderedProfile (P : Profile C) : Prop :=
  ∃ r : C → C → Prop, IsStrictTotalOrder C r ∧ ∀ σ ∈ P, σ.1.Pairwise r

lemma mentionCount_def [DecidableEq C] (P : Profile C) (i : C) :
    mentionCount P i = (P.filter (fun σ => i ∈ σ.1)).card := by
  unfold mentionCount; rfl

lemma mentionCount_pos_iff [DecidableEq C] (P : Profile C) (i : C) :
    0 < mentionCount P i ↔ ∃ σ ∈ P, i ∈ σ.1 := by
  unfold mentionCount
  rw [Multiset.card_pos]
  constructor
  · intro hne
    obtain ⟨σ, hmem⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨σ, (Multiset.mem_filter.mp hmem).1, (Multiset.mem_filter.mp hmem).2⟩
  · rintro ⟨σ, hσ, hi⟩
    intro hempty
    have hmem : σ ∈ (P.filter (fun τ => i ∈ τ.1)) := Multiset.mem_filter.mpr ⟨hσ, hi⟩
    rw [hempty] at hmem
    exact Multiset.notMem_zero σ hmem

@[simp]
lemma mentionFreq_def [DecidableEq C] (P : Profile C) (i : C) :
    mentionFreq P i = (mentionCount P i : ℝ) / (Multiset.card P : ℝ) := by
  unfold mentionFreq; rfl

@[simp]
lemma extMentionFreq_none [DecidableEq C] (P : Profile C) : extMentionFreq P none = 1 := by
  unfold extMentionFreq; rfl

@[simp]
lemma extMentionFreq_some [DecidableEq C] (P : Profile C) (i : C) :
    extMentionFreq P (some i) = mentionFreq P i := by
  unfold extMentionFreq; rfl

lemma avgBallotLength_def (P : Profile C) :
    avgBallotLength P = ((P.map (fun σ => σ.1.length)).sum : ℝ) / (Multiset.card P : ℝ) := by
  unfold avgBallotLength; rfl

lemma pairCount_def [DecidableEq C] (P : Profile C) (x y : Option C) :
    pairCount P x y = (P.filter (fun σ => HasAdj σ x y)).card := by
  unfold pairCount; rfl

lemma pairCount_pos_iff [DecidableEq C] (P : Profile C) (x y : Option C) :
    0 < pairCount P x y ↔ ∃ σ ∈ P, HasAdj σ x y := by
  unfold pairCount
  rw [Multiset.card_pos]
  constructor
  · intro hne
    obtain ⟨σ, hmem⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨σ, (Multiset.mem_filter.mp hmem).1, (Multiset.mem_filter.mp hmem).2⟩
  · rintro ⟨σ, hσ, hadj⟩
    intro hempty
    have hmem : σ ∈ (P.filter (fun τ => HasAdj τ x y)) := Multiset.mem_filter.mpr ⟨hσ, hadj⟩
    rw [hempty] at hmem
    exact Multiset.notMem_zero σ hmem

@[simp]
lemma pairFreq_def [DecidableEq C] (P : Profile C) (x y : Option C) :
    pairFreq P x y = (pairCount P x y : ℝ) / (Multiset.card P : ℝ) := by
  unfold pairFreq; rfl

@[simp]
lemma successionMatrix_none [DecidableEq C] (P : Profile C) (y : Option C) :
    successionMatrix P none y = pairFreq P none y := by
  unfold successionMatrix; rfl

@[simp]
lemma successionMatrix_some [DecidableEq C] (P : Profile C) (i : C) (y : Option C) :
    successionMatrix P (some i) y = (pairCount P (some i) y : ℝ) / (mentionCount P i : ℝ) := by
  unfold successionMatrix; rfl

@[simp]
lemma stoppingWeight_eq (M : Matrix (Option C) (Option C) ℝ) (i : C) :
    stoppingWeight M i = M (some i) none := by
  unfold stoppingWeight; rfl

lemma isTwoSided_iff (M : Matrix (Option C) (Option C) ℝ) :
    IsTwoSided M ↔ (∀ i : C, 0 < M none (some i)) ∧ (∀ i : C, 0 < M (some i) none) := by
  unfold IsTwoSided; rfl

lemma hasCandidateCycleThrough_iff (M : Matrix (Option C) (Option C) ℝ) (i : C) :
    HasCandidateCycleThrough M i ↔
      ∃ (k : ℕ) (γ : Fin (k + 1) → C),
        γ 0 = i ∧
        (∀ t : Fin k, 0 < M (some (γ t.castSucc)) (some (γ t.succ))) ∧
        0 < M (some (γ ⟨k, Nat.lt_succ_self k⟩)) (some (γ 0)) := by
  unfold HasCandidateCycleThrough; rfl

lemma hasCandidateCycle_iff (M : Matrix (Option C) (Option C) ℝ) :
    HasCandidateCycle M ↔ ∃ i : C, HasCandidateCycleThrough M i := by
  unfold HasCandidateCycle; rfl

lemma isAcyclicMatrix_iff (M : Matrix (Option C) (Option C) ℝ) :
    IsAcyclicMatrix M ↔ ¬ HasCandidateCycle M := by
  unfold IsAcyclicMatrix; rfl

lemma isFullCirculation_iff [DecidableEq C] (P : Profile C) :
    IsFullCirculation P ↔
      (∀ i : C, 0 < successionMatrix P none (some i)) ∧
      (∀ i : C, 0 < successionMatrix P (some i) none) ∧
      (∀ i : C, HasCandidateCycleThrough (successionMatrix P) i) := by
  unfold IsFullCirculation; rfl

lemma isOrderedProfile_iff (P : Profile C) :
    IsOrderedProfile P ↔
      ∃ r : C → C → Prop, IsStrictTotalOrder C r ∧ ∀ σ ∈ P, σ.1.Pairwise r := by
  unfold IsOrderedProfile; rfl

lemma isTwoSided_of_isFullCirculation [DecidableEq C] {P : Profile C} (hP : IsFullCirculation P) :
    IsTwoSided (successionMatrix P) :=
  ⟨hP.1, hP.2.1⟩

/-- Every candidate mentioned in `P` has `mentionCount P i > 0`. -/
lemma mentionCount_pos_of_mem [DecidableEq C] {P : Profile C} {i : C} {σ : NonemptyBallot C}
    (hσ : σ ∈ P) (hi : i ∈ σ.1) : 0 < mentionCount P i := by
  unfold mentionCount
  have hle : ({σ} : Profile C) ≤ P.filter (fun τ => i ∈ τ.1) :=
    Multiset.singleton_le.mpr (Multiset.mem_filter.mpr ⟨hσ, hi⟩)
  have hcard := Multiset.card_le_card hle
  simp only [Multiset.card_singleton] at hcard
  exact Nat.succ_le_iff.mp hcard

private lemma card_filter_cons_eq {α : Type*} (p : α → Prop) [DecidablePred p]
    (a : α) (Q : Multiset α) :
    (Multiset.filter p (a ::ₘ Q)).card =
      (if p a then 1 else 0) + (Multiset.filter p Q).card := by
  rw [Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

/-- Summing `pairCount P none y` over `y : Option C` yields `Multiset.card P`. -/
lemma sum_pairCount_none_left [Fintype C] [DecidableEq C] (P : Profile C) :
    ∑ y : Option C, pairCount P none y = Multiset.card P := by
  induction P using Multiset.induction_on with
  | empty => simp [pairCount]
  | @cons σ Q ih =>
    simp only [pairCount, card_filter_cons_eq, Finset.sum_add_distrib, Multiset.card_cons]
    have hih : ∑ y : Option C, (Multiset.filter (fun τ => HasAdj τ none y) Q).card =
        Multiset.card Q := ih
    rw [hih, Nat.add_comm]
    congr 1
    obtain ⟨y₀, hy₀, huniq⟩ := existsUnique_hasAdj_none_left σ
    rw [Finset.sum_eq_single y₀]
    · simp [hy₀]
    · intro y _ hyne
      have hnot : ¬ HasAdj σ none y := fun h => hyne (huniq y h)
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ y₀) hmem

/-- Summing `pairCount P x none` over `x : Option C` yields `Multiset.card P`. -/
lemma sum_pairCount_none_right [Fintype C] [DecidableEq C] (P : Profile C) :
    ∑ x : Option C, pairCount P x none = Multiset.card P := by
  induction P using Multiset.induction_on with
  | empty => simp [pairCount]
  | @cons σ Q ih =>
    simp only [pairCount, card_filter_cons_eq, Finset.sum_add_distrib, Multiset.card_cons]
    have hih : ∑ x : Option C, (Multiset.filter (fun τ => HasAdj τ x none) Q).card =
        Multiset.card Q := ih
    rw [hih, Nat.add_comm]
    congr 1
    obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_hasAdj_none_right σ
    rw [Finset.sum_eq_single x₀]
    · simp [hx₀]
    · intro x _ hxne
      have hnot : ¬ HasAdj σ x none := fun h => hxne (huniq x h)
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ x₀) hmem

/-- Summing `pairCount P (some i) y` over `y : Option C` yields `mentionCount P i`. -/
lemma sum_pairCount_some_left [Fintype C] [DecidableEq C] (P : Profile C) (i : C) :
    ∑ y : Option C, pairCount P (some i) y = mentionCount P i := by
  induction P using Multiset.induction_on with
  | empty => simp [pairCount, mentionCount]
  | @cons σ Q ih =>
    simp only [pairCount, mentionCount, card_filter_cons_eq, Finset.sum_add_distrib]
    have hih : ∑ y : Option C, (Multiset.filter (fun τ => HasAdj τ (some i) y) Q).card =
        (Multiset.filter (fun τ => i ∈ τ.1) Q).card := ih
    rw [hih]
    congr 1
    by_cases hi : i ∈ σ.1
    · obtain ⟨y₀, hy₀, huniq⟩ := (existsUnique_hasAdj_some_left_iff σ i).mpr hi
      simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single y₀]
      · simp [hy₀]
      · intro y _ hyne
        have hnot : ¬ HasAdj σ (some i) y := fun h => hyne (huniq y h)
        simp [hnot]
      · intro hmem
        exact absurd (Finset.mem_univ y₀) hmem
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hnot : ¬ HasAdj σ (some i) y := by
        intro hy
        cases y with
        | none => exact hi (List.mem_of_getLast? ((hasAdj_some_none_iff σ i).mp hy))
        | some j =>
          obtain ⟨l₁, l₂, h1⟩ := (hasAdj_some_some_iff σ i j).mp hy
          exact hi (by rw [h1]; simp)
      simp [hnot]

/-- Summing `pairCount P x (some j)` over `x : Option C` yields `mentionCount P j`. -/
lemma sum_pairCount_some_right [Fintype C] [DecidableEq C] (P : Profile C) (j : C) :
    ∑ x : Option C, pairCount P x (some j) = mentionCount P j := by
  induction P using Multiset.induction_on with
  | empty => simp [pairCount, mentionCount]
  | @cons σ Q ih =>
    simp only [pairCount, mentionCount, card_filter_cons_eq, Finset.sum_add_distrib]
    have hih : ∑ x : Option C, (Multiset.filter (fun τ => HasAdj τ x (some j)) Q).card =
        (Multiset.filter (fun τ => j ∈ τ.1) Q).card := ih
    rw [hih]
    congr 1
    by_cases hj : j ∈ σ.1
    · obtain ⟨x₀, hx₀, huniq⟩ := (existsUnique_hasAdj_some_right_iff σ j).mpr hj
      simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single x₀]
      · simp [hx₀]
      · intro x _ hxne
        have hnot : ¬ HasAdj σ x (some j) := fun h => hxne (huniq x h)
        simp [hnot]
      · intro hmem
        exact absurd (Finset.mem_univ x₀) hmem
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnot : ¬ HasAdj σ x (some j) := by
        intro hx
        cases x with
        | none => exact hj (List.mem_of_head? ((hasAdj_none_some_iff σ j).mp hx))
        | some i =>
          obtain ⟨l₁, l₂, h1⟩ := (hasAdj_some_some_iff σ i j).mp hx
          exact hj (by rw [h1]; simp)
      simp [hnot]

/-- Summing `mentionCount P i` over `i : C` equals the sum of ballot lengths in `P`. -/
lemma sum_mentionCount_eq_sum_length [Fintype C] [DecidableEq C] (P : Profile C) :
    ∑ i : C, mentionCount P i = (P.map (fun σ => σ.1.length)).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [mentionCount]
  | @cons σ Q ih =>
    simp only [mentionCount, card_filter_cons_eq, Finset.sum_add_distrib,
      Multiset.map_cons, Multiset.sum_cons]
    have hih : ∑ i : C, (Multiset.filter (fun τ => i ∈ τ.1) Q).card =
        (Multiset.map (fun τ => τ.1.length) Q).sum := ih
    rw [hih]
    congr 1
    have hnodup_card : (∑ i : C, if i ∈ σ.1 then 1 else 0) = σ.1.toFinset.card := by
      have hfilt : σ.1.toFinset = Finset.univ.filter (fun i : C => i ∈ σ.1) := by
        ext i; simp
      rw [hfilt, Finset.card_filter]
    rw [hnodup_card, List.toFinset_card_of_nodup σ.2.1]

/-- If `P` is nonempty and every candidate is ranked by at least one voter, `successionMatrix P`
is row-stochastic (`ProbabilityTheory.IsStochasticMatrix`). -/
theorem isStochasticMatrix_successionMatrix [Fintype C] [DecidableEq C] {P : Profile C}
    (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    ProbabilityTheory.IsStochasticMatrix (successionMatrix P) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · cases x with
    | none =>
      simp only [successionMatrix_none, pairFreq_def]
      positivity
    | some i =>
      simp only [successionMatrix_some]
      positivity
  · cases x with
    | none =>
      simp only [successionMatrix_none, pairFreq_def, ← Finset.sum_div]
      rw [← Nat.cast_sum, sum_pairCount_none_left]
      have hcard_pos : (0 : ℝ) < Multiset.card P :=
        Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
      exact div_self hcard_pos.ne'
    | some i =>
      simp only [successionMatrix_some, ← Finset.sum_div]
      rw [← Nat.cast_sum, sum_pairCount_some_left]
      obtain ⟨σ, hσ, hi⟩ := hment i
      have hm_pos : (0 : ℝ) < mentionCount P i :=
        Nat.cast_pos.mpr (mentionCount_pos_of_mem hσ hi)
      exact div_self hm_pos.ne'

end ProfileSuccession

section BallotDistributions

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- A probability distribution on nonempty ballots (`Δ(ℬ)` in Section 8). -/
abbrev BallotDist (C : Type*) := PMF (NonemptyBallot C)

/-- A ballot distribution `ν` has positive mentions if every candidate has positive probability
of appearing on a ballot drawn from `ν`. -/
def HasPositiveMentions (ν : BallotDist C) : Prop :=
  ∀ i : C, 0 < ∑ σ : NonemptyBallot C, if i ∈ σ.1 then (ν σ).toReal else 0

/-- Mention probability `μ_i(ν)` of candidate `i` under distribution `ν`. -/
def distMentionFreq (ν : BallotDist C) (i : C) : ℝ :=
  ∑ σ : NonemptyBallot C, if i ∈ σ.1 then (ν σ).toReal else 0

/-- Extended mention probability `μ(ν)` on `Option C`, with `μ_⋆(ν) = 1`. -/
def distExtMentionFreq (ν : BallotDist C) : Option C → ℝ
  | none => 1
  | some i => distMentionFreq ν i

omit [DecidableEq C] in
/-- Expected ballot length `L(ν)` under distribution `ν`. -/
def distAvgLength (ν : BallotDist C) : ℝ :=
  ∑ σ : NonemptyBallot C, (σ.1.length : ℝ) * (ν σ).toReal

/-- Pair occurrence probability `Y(ν)_{xy}` of immediate succession `xy` under `ν`. -/
def distPairFreq (ν : BallotDist C) (x y : Option C) : ℝ :=
  ∑ σ : NonemptyBallot C, if HasAdj σ x y then (ν σ).toReal else 0

/-- The succession-matrix map `g : Δ(ℬ) → ℳ` induced by a ballot distribution `ν`. -/
noncomputable def distSuccessionMatrix (ν : BallotDist C) : Matrix (Option C) (Option C) ℝ :=
  Matrix.of fun x y => distPairFreq ν x y / distExtMentionFreq ν x

omit [Fintype C] [DecidableEq C] in
/-- A ballot distribution `ν` is ordered if there exists a strict total order on `C` respected
by every ballot in the support of `ν`. -/
def IsOrderedDist (ν : BallotDist C) : Prop :=
  ∃ r : C → C → Prop, IsStrictTotalOrder C r ∧ ∀ σ : NonemptyBallot C, 0 < ν σ → σ.1.Pairwise r

lemma distMentionFreq_def (ν : BallotDist C) (i : C) :
    distMentionFreq ν i = ∑ σ : NonemptyBallot C, if i ∈ σ.1 then (ν σ).toReal else 0 := by
  unfold distMentionFreq; rfl

lemma hasPositiveMentions_iff (ν : BallotDist C) :
    HasPositiveMentions ν ↔ ∀ i : C, 0 < distMentionFreq ν i := by
  unfold HasPositiveMentions distMentionFreq; rfl

@[simp]
lemma distExtMentionFreq_none (ν : BallotDist C) : distExtMentionFreq ν none = 1 := by
  unfold distExtMentionFreq; rfl

@[simp]
lemma distExtMentionFreq_some (ν : BallotDist C) (i : C) :
    distExtMentionFreq ν (some i) = distMentionFreq ν i := by
  unfold distExtMentionFreq; rfl

omit [DecidableEq C] in
lemma distAvgLength_def (ν : BallotDist C) :
    distAvgLength ν = ∑ σ : NonemptyBallot C, (σ.1.length : ℝ) * (ν σ).toReal := by
  unfold distAvgLength; rfl

lemma distPairFreq_def (ν : BallotDist C) (x y : Option C) :
    distPairFreq ν x y = ∑ σ : NonemptyBallot C, if HasAdj σ x y then (ν σ).toReal else 0 := by
  unfold distPairFreq; rfl

@[simp]
lemma distSuccessionMatrix_apply (ν : BallotDist C) (x y : Option C) :
    distSuccessionMatrix ν x y = distPairFreq ν x y / distExtMentionFreq ν x := by
  unfold distSuccessionMatrix; rfl

omit [Fintype C] [DecidableEq C] in
lemma isOrderedDist_iff (ν : BallotDist C) :
    IsOrderedDist ν ↔
      ∃ r : C → C → Prop,
        IsStrictTotalOrder C r ∧ ∀ σ : NonemptyBallot C, 0 < ν σ → σ.1.Pairwise r := by
  unfold IsOrderedDist; rfl

/-- Total real probability mass of a `PMF` on a finite type equals `1`. -/
lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (ν : PMF α) :
    ∑ a : α, (ν a).toReal = 1 := by
  have htsum := ν.tsum_coe
  rw [tsum_fintype] at htsum
  have hne_top : ∀ a ∈ (Finset.univ : Finset α), ν a ≠ ⊤ := fun a _ => PMF.apply_ne_top ν a
  have h := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum hne_top, ENNReal.toReal_one] at h
  exact h

/-- `distPairFreq ν` is bounded by `1`. -/
lemma distPairFreq_le_one (ν : BallotDist C) (x y : Option C) :
    distPairFreq ν x y ≤ 1 := by
  calc
    distPairFreq ν x y
      ≤ ∑ σ : NonemptyBallot C, (ν σ).toReal := by
        refine Finset.sum_le_sum fun σ _ => ?_
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
    _ = 1 := sum_pmf_toReal_eq_one ν

/-- `distPairFreq ν x y` is nonnegative. -/
lemma distPairFreq_nonneg (ν : BallotDist C) (x y : Option C) :
    0 ≤ distPairFreq ν x y := by
  refine Finset.sum_nonneg fun σ _ => ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Summing `distPairFreq ν none y` over `y` gives `1`. -/
lemma sum_distPairFreq_none_left (ν : BallotDist C) :
    ∑ y : Option C, distPairFreq ν none y = 1 := by
  simp only [distPairFreq]
  rw [Finset.sum_comm]
  have hrow : ∀ σ : NonemptyBallot C,
      (∑ y : Option C, if HasAdj σ none y then (ν σ).toReal else 0) = (ν σ).toReal := by
    intro σ
    obtain ⟨y₀, hy₀, huniq⟩ := existsUnique_hasAdj_none_left σ
    rw [Finset.sum_eq_single y₀]
    · simp [hy₀]
    · intro y _ hyne
      have hnot : ¬ HasAdj σ none y := fun h => hyne (huniq y h)
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ y₀) hmem
  simp_rw [hrow]
  exact sum_pmf_toReal_eq_one ν

/-- Summing `distPairFreq ν x none` over `x` gives `1`. -/
lemma sum_distPairFreq_none_right (ν : BallotDist C) :
    ∑ x : Option C, distPairFreq ν x none = 1 := by
  simp only [distPairFreq]
  rw [Finset.sum_comm]
  have hcol : ∀ σ : NonemptyBallot C,
      (∑ x : Option C, if HasAdj σ x none then (ν σ).toReal else 0) = (ν σ).toReal := by
    intro σ
    obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_hasAdj_none_right σ
    rw [Finset.sum_eq_single x₀]
    · simp [hx₀]
    · intro x _ hxne
      have hnot : ¬ HasAdj σ x none := fun h => hxne (huniq x h)
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ x₀) hmem
  simp_rw [hcol]
  exact sum_pmf_toReal_eq_one ν

/-- Summing `distPairFreq ν (some i) y` over `y` gives `distMentionFreq ν i`. -/
lemma sum_distPairFreq_some_left (ν : BallotDist C) (i : C) :
    ∑ y : Option C, distPairFreq ν (some i) y = distMentionFreq ν i := by
  simp only [distPairFreq, distMentionFreq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hi : i ∈ σ.1
  · obtain ⟨y₀, hy₀, huniq⟩ := (existsUnique_hasAdj_some_left_iff σ i).mpr hi
    rw [Finset.sum_eq_single y₀]
    · simp [hi, hy₀]
    · intro y _ hyne
      have hnot : ¬ HasAdj σ (some i) y := fun h => hyne (huniq y h)
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ y₀) hmem
  · have hnone : ∀ y : Option C, ¬ HasAdj σ (some i) y := by
      intro y hy
      cases y with
      | none => exact hi (List.mem_of_getLast? ((hasAdj_some_none_iff σ i).mp hy))
      | some j =>
        obtain ⟨l₁, l₂, h1⟩ := (hasAdj_some_some_iff σ i j).mp hy
        exact hi (by rw [h1]; simp)
    simp [hi, hnone]

/-- Summing `distPairFreq ν x (some j)` over `x` gives `distMentionFreq ν j`. -/
lemma sum_distPairFreq_some_right (ν : BallotDist C) (j : C) :
    ∑ x : Option C, distPairFreq ν x (some j) = distMentionFreq ν j := by
  simp only [distPairFreq, distMentionFreq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hj : j ∈ σ.1
  · obtain ⟨x₀, hx₀, huniq⟩ := (existsUnique_hasAdj_some_right_iff σ j).mpr hj
    rw [Finset.sum_eq_single x₀]
    · simp [hj, hx₀]
    · intro x _ hxne
      have hnot : ¬ HasAdj σ x (some j) := fun h => hxne (huniq x h)
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ x₀) hmem
  · have hnone : ∀ x : Option C, ¬ HasAdj σ x (some j) := by
      intro x hx
      cases x with
      | none => exact hj (List.mem_of_head? ((hasAdj_none_some_iff σ j).mp hx))
      | some i =>
        obtain ⟨l₁, l₂, h1⟩ := (hasAdj_some_some_iff σ i j).mp hx
        exact hj (by rw [h1]; simp)
    simp [hj, hnone]

/-- For `ν ∈ Δ(ℬ)` with positive mentions, `distSuccessionMatrix ν` is row-stochastic. -/
theorem isStochasticMatrix_distSuccessionMatrix {ν : BallotDist C}
    (hment : HasPositiveMentions ν) :
    ProbabilityTheory.IsStochasticMatrix (distSuccessionMatrix ν) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [distSuccessionMatrix_apply]
    refine div_nonneg (distPairFreq_nonneg ν x y) ?_
    cases x with
    | none => simp
    | some i => exact le_of_lt (hment i)
  · cases x with
    | none =>
      simp only [distSuccessionMatrix_apply, distExtMentionFreq_none, div_one]
      exact sum_distPairFreq_none_left ν
    | some i =>
      simp only [distSuccessionMatrix_apply, distExtMentionFreq_some, ← Finset.sum_div]
      rw [sum_distPairFreq_some_left]
      exact div_self (hment i).ne'

end BallotDistributions

section SectionThreeExample

/-- Ballot `(A, C, B)` on `Fin 3` (`0 = A`, `1 = B`, `2 = C`). -/
private def exBallotACB : NonemptyBallot (Fin 3) :=
  ⟨[0, 2, 1], by decide, by decide⟩

/-- Bullet ballot `(C)` on `Fin 3`. -/
private def exBallotC : NonemptyBallot (Fin 3) :=
  ⟨[2], by decide, by decide⟩

/-- Ballot `(C, B, A)` on `Fin 3`. -/
private def exBallotCBA : NonemptyBallot (Fin 3) :=
  ⟨[2, 1, 0], by decide, by decide⟩

/-- Ballot `(A, B, C)` on `Fin 3`. -/
private def exBallotABC : NonemptyBallot (Fin 3) :=
  ⟨[0, 1, 2], by decide, by decide⟩

/-- The 120-voter 3-candidate profile from the Example in Section 3 (`sec:succession`):
`54 × (A, C, B) + 12 × (C) + 36 × (C, B, A) + 18 × (A, B, C)`. -/
def example3Profile : Profile (Fin 3) :=
  Multiset.replicate 54 exBallotACB +
  Multiset.replicate 12 exBallotC +
  Multiset.replicate 36 exBallotCBA +
  Multiset.replicate 18 exBallotABC

private lemma pairCount_add {C : Type*} [DecidableEq C] (P Q : Profile C) (x y : Option C) :
    pairCount (P + Q) x y = pairCount P x y + pairCount Q x y := by
  simp [pairCount, Multiset.filter_add]

private lemma pairCount_replicate {C : Type*} [DecidableEq C] (n : ℕ) (σ : NonemptyBallot C)
    (x y : Option C) :
    pairCount (Multiset.replicate n σ) x y = if HasAdj σ x y then n else 0 := by
  induction n with
  | zero => simp [pairCount]
  | succ n ih =>
    simp only [pairCount, Multiset.replicate_succ, card_filter_cons_eq] at ih ⊢
    rw [ih]
    split_ifs <;> omega

private lemma mentionCount_add {C : Type*} [DecidableEq C] (P Q : Profile C) (i : C) :
    mentionCount (P + Q) i = mentionCount P i + mentionCount Q i := by
  simp [mentionCount, Multiset.filter_add]

private lemma mentionCount_replicate {C : Type*} [DecidableEq C] (n : ℕ) (σ : NonemptyBallot C)
    (i : C) :
    mentionCount (Multiset.replicate n σ) i = if i ∈ σ.1 then n else 0 := by
  induction n with
  | zero => simp [mentionCount]
  | succ n ih =>
    simp only [mentionCount, Multiset.replicate_succ, card_filter_cons_eq] at ih ⊢
    rw [ih]
    split_ifs <;> omega

/-- Verification of the succession matrix entries for the Section 3 3-candidate example. -/
theorem example3_successionMatrix_entries :
    successionMatrix example3Profile none none = 0 ∧
    successionMatrix example3Profile none (some 0) = 3 / 5 ∧
    successionMatrix example3Profile none (some 1) = 0 ∧
    successionMatrix example3Profile none (some 2) = 2 / 5 ∧
    successionMatrix example3Profile (some 0) none = 1 / 3 ∧
    successionMatrix example3Profile (some 0) (some 0) = 0 ∧
    successionMatrix example3Profile (some 0) (some 1) = 1 / 6 ∧
    successionMatrix example3Profile (some 0) (some 2) = 1 / 2 ∧
    successionMatrix example3Profile (some 1) none = 1 / 2 ∧
    successionMatrix example3Profile (some 1) (some 0) = 1 / 3 ∧
    successionMatrix example3Profile (some 1) (some 1) = 0 ∧
    successionMatrix example3Profile (some 1) (some 2) = 1 / 6 ∧
    successionMatrix example3Profile (some 2) none = 1 / 4 ∧
    successionMatrix example3Profile (some 2) (some 0) = 0 ∧
    successionMatrix example3Profile (some 2) (some 1) = 3 / 4 ∧
    successionMatrix example3Profile (some 2) (some 2) = 0 := by
  simp only [successionMatrix_none, successionMatrix_some, pairFreq_def, example3Profile,
    Multiset.card_add, Multiset.card_replicate, pairCount_add, pairCount_replicate,
    mentionCount_add, mentionCount_replicate]
  norm_num [exBallotACB, exBallotC, exBallotCBA, exBallotABC, HasAdj, extendedWalk]

end SectionThreeExample

end Papers.arxiv_2610_33035

end
