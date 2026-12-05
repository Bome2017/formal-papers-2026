module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Using
   Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs",
   arXiv:2601.04626, https://arxiv.org/abs/2601.04626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition
public import CslibFrontier.DataStructure.StateTransition.CostHoare
public import Papers.arxiv_2601_04626.Defs
import Mathlib.Data.List.FinRange

/-!
# Abstract Stateful Data-Structure Specifications for Algorithm 1

This module defines deterministic `Cslib.DataStructure.StateTransitionSpec` interfaces for the
data structures used in Section 3 of Biedl and Gokhale (`arXiv:2601.04626`, `main.tex:517-723`),
following the `CslibFrontier` `StateTransitionSpec` / `CostHoare` pattern:

- **`PST`** (`main.tex:519-520`): McCreight's priority search tree storing tuples `(x, weight)`
  indexed by `Fin n`, supporting `insert`, `delete`, and `rangeMax lo hi`.
- **`HorizRay`** (`main.tex:570-635`): dynamic orthogonal ray shooting among pairwise-disjoint
  horizontal segments (`HorizDisjoint`), supporting `insert`, `delete`, and downward ray shooting
  `shootDown qx qy`.
- **`VertRay`** (`main.tex:638-655`): symmetric dynamic orthogonal ray shooting among
  pairwise-disjoint vertical segments (`VertDisjoint`), supporting `insert`, `delete`, and
  rightward ray shooting `shootRight qx qy`.
- **`DomArray`** (`main.tex:672-719`): constant-time domination status array on `Fin n`.
- **`rdvAlgoSpec`**: product specification combining all four interfaces, together with lifted
  client operations, operation-kind classification (`RdvOpKind`), parametric charge function
  (`rdvCharge`), and a canonical reference `StateTransitionImpl` witness (`rdvReferenceImpl`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_04626

open Cslib.DataStructure

/-! ### 1. Priority Search Tree (`PST`, `main.tex:519-520`) -/

namespace PST

/-- Operations of a priority search tree storing `(value, weight)` tuples indexed by `Fin n`. -/
inductive Op (n : ℕ) where
  /-- Insert item `i` with coordinate value `x` and priority weight `w`. -/
  | insert (i : Fin n) (x w : ℕ)
  /-- Delete item `i` from the priority search tree. -/
  | delete (i : Fin n)
  /-- Query the stored item whose value lies in `[lo, hi]` with maximum weight. -/
  | rangeMax (lo hi : ℕ)
  deriving DecidableEq, Repr

/-- Abstract state of a priority search tree: maps each index to `some (x, w)` when stored. -/
abbrev State (n : ℕ) := Fin n → Option (ℕ × ℕ)

/-- The empty priority search tree. -/
@[expose]
def empty (n : ℕ) : State n := fun _ => none

/-- Single fold step for deterministic `rangeMaxFn`. -/
@[expose]
def rangeMaxStep {n : ℕ} (s : State n) (lo hi : ℕ) (best : Option (Fin n)) (i : Fin n) :
    Option (Fin n) :=
  match s i with
  | none => best
  | some (x, w) =>
    if lo ≤ x ∧ x ≤ hi then
      match best with
      | none => some i
      | some j =>
        match s j with
        | some (_, wj) => if wj ≤ w then some i else some j
        | none => some i
    else best

/-- Deterministic range-maximum query over stored tuples with `lo ≤ x ≤ hi`. -/
@[expose]
def rangeMaxFn {n : ℕ} (s : State n) (lo hi : ℕ) : Option (Fin n) :=
  (List.finRange n).foldl (rangeMaxStep s lo hi) none

/-- Observation type returned by each `PST.Op`. -/
abbrev Op.Result {n : ℕ} : Op n → Type
  | .insert _ _ _ => Unit
  | .delete _ => Unit
  | .rangeMax _ _ => Option (Fin n)

/-- Pure transition function of the priority search tree specification. -/
abbrev step {n : ℕ} (s : State n) : (o : Op n) → State n × o.Result
  | .insert i x w => (Function.update s i (some (x, w)), ())
  | .delete i => (Function.update s i none, ())
  | .rangeMax lo hi => (s, rangeMaxFn s lo hi)

/-- Admissibility precondition: insertions target absent keys and deletions target present keys. -/
abbrev valid {n : ℕ} (s : State n) : Op n → Prop
  | .insert i _ _ => s i = none
  | .delete i => (s i).isSome
  | .rangeMax _ _ => True

/-- Deterministic `StateTransitionSpec` for McCreight's priority search tree. -/
abbrev spec (n : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := State n) (Op := Op n) (Result := Op.Result) step valid

private def ValidBest {n : ℕ} (s : State n) (lo hi : ℕ) : Option (Fin n) → Prop
  | none => True
  | some j => ∃ xj wj, s j = some (xj, wj) ∧ lo ≤ xj ∧ xj ≤ hi

private theorem rangeMaxStep_spec {n : ℕ} (s : State n) (lo hi : ℕ) (best : Option (Fin n))
    (i : Fin n) (hb : ValidBest s lo hi best) :
    ValidBest s lo hi (rangeMaxStep s lo hi best i) ∧
    (rangeMaxStep s lo hi best i = none →
      best = none ∧ ∀ x w, s i = some (x, w) → ¬(lo ≤ x ∧ x ≤ hi)) ∧
    (∀ q, rangeMaxStep s lo hi best i = some q →
      ∃ xq wq, s q = some (xq, wq) ∧ lo ≤ xq ∧ xq ≤ hi ∧
        (∀ j xj wj, best = some j → s j = some (xj, wj) → wj ≤ wq) ∧
        (∀ x w, s i = some (x, w) → lo ≤ x ∧ x ≤ hi → w ≤ wq)) := by
  unfold rangeMaxStep
  cases hsi : s i with
  | none =>
    refine ⟨hb, fun h => ⟨h, fun _ _ h' => by cases h'⟩, fun q hq => ?_⟩
    subst hq
    obtain ⟨xq, wq, hsq, hlo, hhi⟩ := hb
    refine ⟨xq, wq, hsq, hlo, hhi, ?_, fun _ _ h' => by cases h'⟩
    intro j xj wj hj hsj
    cases hj
    rw [hsq] at hsj
    cases hsj
    exact le_rfl
  | some xw =>
    rcases xw with ⟨x, w⟩
    by_cases hxr : lo ≤ x ∧ x ≤ hi
    · simp only [hxr, and_self, ↓reduceIte]
      cases hbest : best with
      | none =>
        refine ⟨⟨x, w, hsi, hxr.1, hxr.2⟩, (fun h => by cases h), fun q hq => ?_⟩
        cases hq
        refine ⟨x, w, hsi, hxr.1, hxr.2, (fun _ _ _ h => by cases h), ?_⟩
        intro _ _ h' _
        cases h'
        exact le_rfl
      | some j =>
        rw [hbest] at hb
        obtain ⟨xj, wj, hsj, hloj, hhij⟩ := hb
        simp only [hsj]
        by_cases hle : wj ≤ w
        · simp only [hle, ↓reduceIte]
          refine ⟨⟨x, w, hsi, hxr.1, hxr.2⟩, (fun h => by cases h), fun q hq => ?_⟩
          cases hq
          refine ⟨x, w, hsi, hxr.1, hxr.2, ?_, fun _ _ h' _ => by cases h'; exact le_rfl⟩
          intro j' xj' wj' hj' hsj'
          cases hj'
          rw [hsj] at hsj'
          cases hsj'
          exact hle
        · simp only [hle, ↓reduceIte]
          refine ⟨⟨xj, wj, hsj, hloj, hhij⟩, (fun h => by cases h), fun q hq => ?_⟩
          cases hq
          refine ⟨xj, wj, hsj, hloj, hhij, ?_, fun _ _ h' _ => by cases h'; omega⟩
          intro j' xj' wj' hj' hsj'
          cases hj'
          rw [hsj] at hsj'
          cases hsj'
          exact le_rfl
    · simp only [hxr, ↓reduceIte]
      refine ⟨hb, fun h => ⟨h, fun _ _ h' => by cases h'; exact hxr⟩, fun q hq => ?_⟩
      subst hq
      obtain ⟨xq, wq, hsq, hlo, hhi⟩ := hb
      refine ⟨xq, wq, hsq, hlo, hhi, ?_, fun _ _ h' hr => by cases h'; exact absurd hr hxr⟩
      intro j xj wj hj hsj
      cases hj
      rw [hsq] at hsj
      cases hsj
      exact le_rfl

private theorem foldl_rangeMaxStep_none {n : ℕ} (s : State n) (lo hi : ℕ) (l : List (Fin n))
    (best : Option (Fin n)) (hb : ValidBest s lo hi best)
    (h : l.foldl (rangeMaxStep s lo hi) best = none) :
    best = none ∧ ∀ i ∈ l, ∀ x w, s i = some (x, w) → ¬(lo ≤ x ∧ x ≤ hi) := by
  induction l generalizing best with
  | nil => exact ⟨h, fun _ hi => by cases hi⟩
  | cons a t ih =>
    simp only [List.foldl_cons] at h
    have hstep := rangeMaxStep_spec s lo hi best a hb
    obtain ⟨hnone, ht⟩ := ih (rangeMaxStep s lo hi best a) hstep.1 h
    obtain ⟨hbnone, ha⟩ := hstep.2.1 hnone
    refine ⟨hbnone, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hit
    · exact ha
    · exact ht i hit

private theorem foldl_rangeMaxStep_some {n : ℕ} (s : State n) (lo hi : ℕ) (l : List (Fin n))
    (best : Option (Fin n)) (hb : ValidBest s lo hi best) {q : Fin n}
    (h : l.foldl (rangeMaxStep s lo hi) best = some q) :
    ∃ xq wq, s q = some (xq, wq) ∧ lo ≤ xq ∧ xq ≤ hi ∧
      (∀ j xj wj, best = some j → s j = some (xj, wj) → wj ≤ wq) ∧
      (∀ i ∈ l, ∀ x w, s i = some (x, w) → lo ≤ x ∧ x ≤ hi → w ≤ wq) := by
  induction l generalizing best with
  | nil =>
    simp only [List.foldl_nil] at h
    subst h
    obtain ⟨xq, wq, hsq, hlo, hhi⟩ := hb
    refine ⟨xq, wq, hsq, hlo, hhi, ?_, fun _ hi => by cases hi⟩
    intro j xj wj hj hsj
    cases hj
    rw [hsq] at hsj
    cases hsj
    exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons] at h
    have hstep := rangeMaxStep_spec s lo hi best a hb
    obtain ⟨xq, wq, hsq, hlo, hhi, hbest', ht⟩ := ih (rangeMaxStep s lo hi best a) hstep.1 h
    refine ⟨xq, wq, hsq, hlo, hhi, ?_, fun i hmem x w hsi hxr => ?_⟩
    · intro j xj wj hbj hsj
      cases hne : rangeMaxStep s lo hi best a with
      | none =>
        have := (hstep.2.1 hne).1
        rw [hbj] at this
        cases this
      | some b =>
        obtain ⟨xb, wb, hsb, _, _, hdomb, _⟩ := hstep.2.2 b hne
        exact (hdomb j xj wj hbj hsj).trans (hbest' b xb wb hne hsb)
    · rcases List.mem_cons.mp hmem with rfl | hit
      · cases hne : rangeMaxStep s lo hi best i with
        | none => exact absurd hxr ((hstep.2.1 hne).2 x w hsi)
        | some b =>
          obtain ⟨xb, wb, hsb, _, _, _, hdoma⟩ := hstep.2.2 b hne
          exact (hdoma x w hsi hxr).trans (hbest' b xb wb hne hsb)
      · exact ht i hit x w hsi hxr

/-- `PST.rangeMaxFn` returns `none` iff no stored tuple has value in `[lo, hi]`. -/
theorem rangeMaxFn_eq_none_iff {n : ℕ} (s : State n) (lo hi : ℕ) :
    rangeMaxFn s lo hi = none ↔ ∀ i x w, s i = some (x, w) → ¬(lo ≤ x ∧ x ≤ hi) := by
  constructor
  · intro h i x w hsi
    exact (foldl_rangeMaxStep_none s lo hi (List.finRange n) none trivial h).2
      i (List.mem_finRange i) x w hsi
  · intro h
    cases hres : rangeMaxFn s lo hi with
    | none => rfl
    | some q =>
      obtain ⟨xq, wq, hsq, hlo, hhi, _, _⟩ :=
        foldl_rangeMaxStep_some s lo hi (List.finRange n) none trivial hres
      exact absurd ⟨hlo, hhi⟩ (h q xq wq hsq)

/-- When `PST.rangeMaxFn` returns `some q`, `q` is stored with value in `[lo, hi]` and maximizes
weight among all stored tuples whose value lies in `[lo, hi]`. -/
theorem rangeMaxFn_eq_some {n : ℕ} (s : State n) (lo hi : ℕ) {q : Fin n}
    (h : rangeMaxFn s lo hi = some q) :
    ∃ xq wq, s q = some (xq, wq) ∧ lo ≤ xq ∧ xq ≤ hi ∧
      ∀ i x w, s i = some (x, w) → lo ≤ x ∧ x ≤ hi → w ≤ wq := by
  obtain ⟨xq, wq, hsq, hlo, hhi, _, hmax⟩ :=
    foldl_rangeMaxStep_some s lo hi (List.finRange n) none trivial h
  exact ⟨xq, wq, hsq, hlo, hhi, fun i x w hsi hxr => hmax i (List.mem_finRange i) x w hsi hxr⟩

end PST

/-! ### 2. Dynamic Orthogonal Ray Shooting on Horizontal Segments (`HorizRay`) -/

namespace HorizRay

/-- Operations of a dynamic downward ray-shooting structure on disjoint horizontal segments
(`main.tex:570-635`). -/
inductive Op (n : ℕ) where
  /-- Insert horizontal segment `seg` with identifier `i`. -/
  | insert (i : Fin n) (seg : HorizSeg)
  /-- Delete horizontal segment `i`. -/
  | delete (i : Fin n)
  /-- Shoot a downward ray from `(qx, qy)` towards `y = +∞` and return the first hit segment. -/
  | shootDown (qx qy : ℕ)
  deriving DecidableEq

/-- Abstract state: maps each identifier `i : Fin n` to `some seg` if active, `none` if deleted. -/
abbrev State (n : ℕ) := Fin n → Option HorizSeg

/-- The empty horizontal-segment set. -/
@[expose]
def empty (n : ℕ) : State n := fun _ => none

/-- Pairwise disjointness invariant required by Giyora–Kaplan / Overmars ray shooting. -/
@[expose]
def PairwiseDisjoint {n : ℕ} (s : State n) : Prop :=
  ∀ i j si sj, i ≠ j → s i = some si → s j = some sj → HorizDisjoint si sj

/-- Single fold step selecting the active horizontal segment hit first (minimum `y`). -/
@[expose]
def shootDownStep {n : ℕ} (s : State n) (qx qy : ℕ) (best : Option (Fin n)) (i : Fin n) :
    Option (Fin n) :=
  match s i with
  | none => best
  | some seg =>
    if DownwardRayHits qx qy seg then
      match best with
      | none => some i
      | some j =>
        match s j with
        | some segj => if seg.y < segj.y then some i else some j
        | none => some i
    else best

/-- Deterministic downward ray-shooting query returning the active hit segment of minimum `y`. -/
@[expose]
def shootDownFn {n : ℕ} (s : State n) (qx qy : ℕ) : Option (Fin n) :=
  (List.finRange n).foldl (shootDownStep s qx qy) none

/-- Observation type returned by each `HorizRay.Op`. -/
abbrev Op.Result {n : ℕ} : Op n → Type
  | .insert _ _ => Unit
  | .delete _ => Unit
  | .shootDown _ _ => Option (Fin n)

/-- Pure transition function for horizontal ray shooting. -/
abbrev step {n : ℕ} (s : State n) : (o : Op n) → State n × o.Result
  | .insert i seg => (Function.update s i (some seg), ())
  | .delete i => (Function.update s i none, ())
  | .shootDown qx qy => (s, shootDownFn s qx qy)

/-- Admissibility precondition: inserted segments are disjoint from existing ones, deletions target
present segments, and queries run on pairwise-disjoint horizontal segments (`main.tex:570`). -/
abbrev valid {n : ℕ} (s : State n) : Op n → Prop
  | .insert i seg => s i = none ∧ ∀ j seg', s j = some seg' → HorizDisjoint seg seg'
  | .delete i => (s i).isSome
  | .shootDown _ _ => PairwiseDisjoint s

/-- Deterministic `StateTransitionSpec` for dynamic downward ray shooting among disjoint
horizontal segments. -/
abbrev spec (n : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := State n) (Op := Op n) (Result := Op.Result) step valid

private def ValidHit {n : ℕ} (s : State n) (qx qy : ℕ) : Option (Fin n) → Prop
  | none => True
  | some j => ∃ seg, s j = some seg ∧ DownwardRayHits qx qy seg

private theorem shootDownStep_spec {n : ℕ} (s : State n) (qx qy : ℕ) (best : Option (Fin n))
    (i : Fin n) (hb : ValidHit s qx qy best) :
    ValidHit s qx qy (shootDownStep s qx qy best i) ∧
    (shootDownStep s qx qy best i = none →
      best = none ∧ ∀ seg, s i = some seg → ¬ DownwardRayHits qx qy seg) ∧
    (∀ p, shootDownStep s qx qy best i = some p →
      ∃ segp, s p = some segp ∧ DownwardRayHits qx qy segp ∧
        (∀ j segj, best = some j → s j = some segj → segp.y ≤ segj.y) ∧
        (∀ seg, s i = some seg → DownwardRayHits qx qy seg → segp.y ≤ seg.y)) := by
  unfold shootDownStep
  cases hsi : s i with
  | none =>
    refine ⟨hb, fun h => ⟨h, fun _ h' => by cases h'⟩, fun p hp => ?_⟩
    subst hp
    obtain ⟨segp, hsp, hhit⟩ := hb
    refine ⟨segp, hsp, hhit, ?_, fun _ h' => by cases h'⟩
    intro j segj hj hsj
    cases hj
    rw [hsp] at hsj
    cases hsj
    exact le_rfl
  | some seg =>
    by_cases hhit : DownwardRayHits qx qy seg
    · simp only [hhit, ↓reduceIte]
      cases hbest : best with
      | none =>
        refine ⟨⟨seg, hsi, hhit⟩, (fun h => by cases h), fun p hp => ?_⟩
        cases hp
        refine ⟨seg, hsi, hhit, (fun _ _ h => by cases h), ?_⟩
        intro _ h' _
        cases h'
        exact le_rfl
      | some j =>
        rw [hbest] at hb
        obtain ⟨segj, hsj, hhitj⟩ := hb
        simp only [hsj]
        by_cases hlt : seg.y < segj.y
        · simp only [hlt, ↓reduceIte]
          refine ⟨⟨seg, hsi, hhit⟩, (fun h => by cases h), fun p hp => ?_⟩
          cases hp
          refine ⟨seg, hsi, hhit, ?_, fun _ h' _ => by cases h'; exact le_rfl⟩
          intro j' segj' hj' hsj'
          cases hj'
          rw [hsj] at hsj'
          cases hsj'
          exact Nat.le_of_lt hlt
        · simp only [hlt, ↓reduceIte]
          refine ⟨⟨segj, hsj, hhitj⟩, (fun h => by cases h), fun p hp => ?_⟩
          cases hp
          refine ⟨segj, hsj, hhitj, ?_, fun _ h' _ => by cases h'; omega⟩
          intro j' segj' hj' hsj'
          cases hj'
          rw [hsj] at hsj'
          cases hsj'
          exact le_rfl
    · simp only [hhit, ↓reduceIte]
      refine ⟨hb, fun h => ⟨h, fun _ h' => by cases h'; exact hhit⟩, fun p hp => ?_⟩
      subst hp
      obtain ⟨segp, hsp, hhitp⟩ := hb
      refine ⟨segp, hsp, hhitp, ?_, fun _ h' hh => by cases h'; exact absurd hh hhit⟩
      intro j segj hj hsj
      cases hj
      rw [hsp] at hsj
      cases hsj
      exact le_rfl

private theorem foldl_shootDownStep_none {n : ℕ} (s : State n) (qx qy : ℕ) (l : List (Fin n))
    (best : Option (Fin n)) (hb : ValidHit s qx qy best)
    (h : l.foldl (shootDownStep s qx qy) best = none) :
    best = none ∧ ∀ i ∈ l, ∀ seg, s i = some seg → ¬ DownwardRayHits qx qy seg := by
  induction l generalizing best with
  | nil => exact ⟨h, fun _ hi => by cases hi⟩
  | cons a t ih =>
    simp only [List.foldl_cons] at h
    have hstep := shootDownStep_spec s qx qy best a hb
    obtain ⟨hnone, ht⟩ := ih (shootDownStep s qx qy best a) hstep.1 h
    obtain ⟨hbnone, ha⟩ := hstep.2.1 hnone
    refine ⟨hbnone, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hit
    · exact ha
    · exact ht i hit

private theorem foldl_shootDownStep_some {n : ℕ} (s : State n) (qx qy : ℕ) (l : List (Fin n))
    (best : Option (Fin n)) (hb : ValidHit s qx qy best) {p : Fin n}
    (h : l.foldl (shootDownStep s qx qy) best = some p) :
    ∃ segp, s p = some segp ∧ DownwardRayHits qx qy segp ∧
      (∀ j segj, best = some j → s j = some segj → segp.y ≤ segj.y) ∧
      (∀ i ∈ l, ∀ seg, s i = some seg → DownwardRayHits qx qy seg → segp.y ≤ seg.y) := by
  induction l generalizing best with
  | nil =>
    simp only [List.foldl_nil] at h
    subst h
    obtain ⟨segp, hsp, hhit⟩ := hb
    refine ⟨segp, hsp, hhit, ?_, fun _ hi => by cases hi⟩
    intro j segj hj hsj
    cases hj
    rw [hsp] at hsj
    cases hsj
    exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons] at h
    have hstep := shootDownStep_spec s qx qy best a hb
    obtain ⟨segp, hsp, hhit, hbest', ht⟩ := ih (shootDownStep s qx qy best a) hstep.1 h
    refine ⟨segp, hsp, hhit, ?_, fun i hi seg hsi hh => ?_⟩
    · intro j segj hbj hsj
      cases hne : shootDownStep s qx qy best a with
      | none =>
        have := (hstep.2.1 hne).1
        rw [hbj] at this
        cases this
      | some b =>
        obtain ⟨segb, hsb, _, hdomb, _⟩ := hstep.2.2 b hne
        exact (hbest' b segb hne hsb).trans (hdomb j segj hbj hsj)
    · rcases List.mem_cons.mp hi with rfl | hit
      · cases hne : shootDownStep s qx qy best i with
        | none => exact absurd hh ((hstep.2.1 hne).2 seg hsi)
        | some b =>
          obtain ⟨segb, hsb, _, _, hdoma⟩ := hstep.2.2 b hne
          exact (hbest' b segb hne hsb).trans (hdoma seg hsi hh)
      · exact ht i hit seg hsi hh

/-- `HorizRay.shootDownFn` returns `none` iff the downward ray hits no active horizontal
segment. -/
theorem shootDownFn_eq_none_iff {n : ℕ} (s : State n) (qx qy : ℕ) :
    shootDownFn s qx qy = none ↔ ∀ i seg, s i = some seg → ¬ DownwardRayHits qx qy seg := by
  constructor
  · intro h i seg hsi
    exact (foldl_shootDownStep_none s qx qy (List.finRange n) none trivial h).2
      i (List.mem_finRange i) seg hsi
  · intro h
    cases hres : shootDownFn s qx qy with
    | none => rfl
    | some p =>
      obtain ⟨segp, hsp, hhit, _, _⟩ :=
        foldl_shootDownStep_some s qx qy (List.finRange n) none trivial hres
      exact absurd hhit (h p segp hsp)

/-- When `HorizRay.shootDownFn` returns `some p`, segment `p` is active, hit by the downward ray
from `(qx, qy)`, and has minimum `y`-coordinate among all active hit segments. -/
theorem shootDownFn_eq_some {n : ℕ} (s : State n) (qx qy : ℕ) {p : Fin n}
    (h : shootDownFn s qx qy = some p) :
    ∃ segp, s p = some segp ∧ DownwardRayHits qx qy segp ∧
      ∀ i seg, s i = some seg → DownwardRayHits qx qy seg → segp.y ≤ seg.y := by
  obtain ⟨segp, hsp, hhit, _, hmin⟩ :=
    foldl_shootDownStep_some s qx qy (List.finRange n) none trivial h
  exact ⟨segp, hsp, hhit, fun i seg hsi hh => hmin i (List.mem_finRange i) seg hsi hh⟩

end HorizRay

/-! ### 3. Dynamic Orthogonal Ray Shooting on Vertical Segments (`VertRay`) -/

namespace VertRay

/-- Operations of a dynamic rightward ray-shooting structure on disjoint vertical segments
(`main.tex:638-655`). -/
inductive Op (n : ℕ) where
  /-- Insert vertical segment `seg` with identifier `i`. -/
  | insert (i : Fin n) (seg : VertSeg)
  /-- Delete vertical segment `i`. -/
  | delete (i : Fin n)
  /-- Shoot a rightward ray from `(qx, qy)` towards `x = +∞` and return the first hit segment. -/
  | shootRight (qx qy : ℕ)
  deriving DecidableEq

/-- Abstract state: maps each identifier `i : Fin n` to `some seg` if active, `none` if deleted. -/
abbrev State (n : ℕ) := Fin n → Option VertSeg

/-- The empty vertical-segment set. -/
@[expose]
def empty (n : ℕ) : State n := fun _ => none

/-- Pairwise disjointness invariant required by Giyora–Kaplan / Overmars ray shooting. -/
@[expose]
def PairwiseDisjoint {n : ℕ} (s : State n) : Prop :=
  ∀ i j si sj, i ≠ j → s i = some si → s j = some sj → VertDisjoint si sj

/-- Single fold step selecting the active vertical segment hit first (minimum `x`). -/
@[expose]
def shootRightStep {n : ℕ} (s : State n) (qx qy : ℕ) (best : Option (Fin n)) (i : Fin n) :
    Option (Fin n) :=
  match s i with
  | none => best
  | some seg =>
    if RightwardRayHits qx qy seg then
      match best with
      | none => some i
      | some j =>
        match s j with
        | some segj => if seg.x < segj.x then some i else some j
        | none => some i
    else best

/-- Deterministic rightward ray-shooting query returning the active hit segment of minimum `x`. -/
@[expose]
def shootRightFn {n : ℕ} (s : State n) (qx qy : ℕ) : Option (Fin n) :=
  (List.finRange n).foldl (shootRightStep s qx qy) none

/-- Observation type returned by each `VertRay.Op`. -/
abbrev Op.Result {n : ℕ} : Op n → Type
  | .insert _ _ => Unit
  | .delete _ => Unit
  | .shootRight _ _ => Option (Fin n)

/-- Pure transition function for vertical ray shooting. -/
abbrev step {n : ℕ} (s : State n) : (o : Op n) → State n × o.Result
  | .insert i seg => (Function.update s i (some seg), ())
  | .delete i => (Function.update s i none, ())
  | .shootRight qx qy => (s, shootRightFn s qx qy)

/-- Admissibility precondition: inserted segments are disjoint from existing ones, deletions target
present segments, and queries run on pairwise-disjoint vertical segments (`main.tex:640`). -/
abbrev valid {n : ℕ} (s : State n) : Op n → Prop
  | .insert i seg => s i = none ∧ ∀ j seg', s j = some seg' → VertDisjoint seg seg'
  | .delete i => (s i).isSome
  | .shootRight _ _ => PairwiseDisjoint s

/-- Deterministic `StateTransitionSpec` for dynamic rightward ray shooting among disjoint
vertical segments. -/
abbrev spec (n : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := State n) (Op := Op n) (Result := Op.Result) step valid

private def ValidHit {n : ℕ} (s : State n) (qx qy : ℕ) : Option (Fin n) → Prop
  | none => True
  | some j => ∃ seg, s j = some seg ∧ RightwardRayHits qx qy seg

private theorem shootRightStep_spec {n : ℕ} (s : State n) (qx qy : ℕ) (best : Option (Fin n))
    (i : Fin n) (hb : ValidHit s qx qy best) :
    ValidHit s qx qy (shootRightStep s qx qy best i) ∧
    (shootRightStep s qx qy best i = none →
      best = none ∧ ∀ seg, s i = some seg → ¬ RightwardRayHits qx qy seg) ∧
    (∀ p, shootRightStep s qx qy best i = some p →
      ∃ segp, s p = some segp ∧ RightwardRayHits qx qy segp ∧
        (∀ j segj, best = some j → s j = some segj → segp.x ≤ segj.x) ∧
        (∀ seg, s i = some seg → RightwardRayHits qx qy seg → segp.x ≤ seg.x)) := by
  unfold shootRightStep
  cases hsi : s i with
  | none =>
    refine ⟨hb, fun h => ⟨h, fun _ h' => by cases h'⟩, fun p hp => ?_⟩
    subst hp
    obtain ⟨segp, hsp, hhit⟩ := hb
    refine ⟨segp, hsp, hhit, ?_, fun _ h' => by cases h'⟩
    intro j segj hj hsj
    cases hj
    rw [hsp] at hsj
    cases hsj
    exact le_rfl
  | some seg =>
    by_cases hhit : RightwardRayHits qx qy seg
    · simp only [hhit, ↓reduceIte]
      cases hbest : best with
      | none =>
        refine ⟨⟨seg, hsi, hhit⟩, (fun h => by cases h), fun p hp => ?_⟩
        cases hp
        refine ⟨seg, hsi, hhit, (fun _ _ h => by cases h), ?_⟩
        intro _ h' _
        cases h'
        exact le_rfl
      | some j =>
        rw [hbest] at hb
        obtain ⟨segj, hsj, hhitj⟩ := hb
        simp only [hsj]
        by_cases hlt : seg.x < segj.x
        · simp only [hlt, ↓reduceIte]
          refine ⟨⟨seg, hsi, hhit⟩, (fun h => by cases h), fun p hp => ?_⟩
          cases hp
          refine ⟨seg, hsi, hhit, ?_, fun _ h' _ => by cases h'; exact le_rfl⟩
          intro j' segj' hj' hsj'
          cases hj'
          rw [hsj] at hsj'
          cases hsj'
          exact Nat.le_of_lt hlt
        · simp only [hlt, ↓reduceIte]
          refine ⟨⟨segj, hsj, hhitj⟩, (fun h => by cases h), fun p hp => ?_⟩
          cases hp
          refine ⟨segj, hsj, hhitj, ?_, fun _ h' _ => by cases h'; omega⟩
          intro j' segj' hj' hsj'
          cases hj'
          rw [hsj] at hsj'
          cases hsj'
          exact le_rfl
    · simp only [hhit, ↓reduceIte]
      refine ⟨hb, fun h => ⟨h, fun _ h' => by cases h'; exact hhit⟩, fun p hp => ?_⟩
      subst hp
      obtain ⟨segp, hsp, hhitp⟩ := hb
      refine ⟨segp, hsp, hhitp, ?_, fun _ h' hh => by cases h'; exact absurd hh hhit⟩
      intro j segj hj hsj
      cases hj
      rw [hsp] at hsj
      cases hsj
      exact le_rfl

private theorem foldl_shootRightStep_none {n : ℕ} (s : State n) (qx qy : ℕ) (l : List (Fin n))
    (best : Option (Fin n)) (hb : ValidHit s qx qy best)
    (h : l.foldl (shootRightStep s qx qy) best = none) :
    best = none ∧ ∀ i ∈ l, ∀ seg, s i = some seg → ¬ RightwardRayHits qx qy seg := by
  induction l generalizing best with
  | nil => exact ⟨h, fun _ hi => by cases hi⟩
  | cons a t ih =>
    simp only [List.foldl_cons] at h
    have hstep := shootRightStep_spec s qx qy best a hb
    obtain ⟨hnone, ht⟩ := ih (shootRightStep s qx qy best a) hstep.1 h
    obtain ⟨hbnone, ha⟩ := hstep.2.1 hnone
    refine ⟨hbnone, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hit
    · exact ha
    · exact ht i hit

private theorem foldl_shootRightStep_some {n : ℕ} (s : State n) (qx qy : ℕ) (l : List (Fin n))
    (best : Option (Fin n)) (hb : ValidHit s qx qy best) {p : Fin n}
    (h : l.foldl (shootRightStep s qx qy) best = some p) :
    ∃ segp, s p = some segp ∧ RightwardRayHits qx qy segp ∧
      (∀ j segj, best = some j → s j = some segj → segp.x ≤ segj.x) ∧
      (∀ i ∈ l, ∀ seg, s i = some seg → RightwardRayHits qx qy seg → segp.x ≤ seg.x) := by
  induction l generalizing best with
  | nil =>
    simp only [List.foldl_nil] at h
    subst h
    obtain ⟨segp, hsp, hhit⟩ := hb
    refine ⟨segp, hsp, hhit, ?_, fun _ hi => by cases hi⟩
    intro j segj hj hsj
    cases hj
    rw [hsp] at hsj
    cases hsj
    exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons] at h
    have hstep := shootRightStep_spec s qx qy best a hb
    obtain ⟨segp, hsp, hhit, hbest', ht⟩ := ih (shootRightStep s qx qy best a) hstep.1 h
    refine ⟨segp, hsp, hhit, ?_, fun i hi seg hsi hh => ?_⟩
    · intro j segj hbj hsj
      cases hne : shootRightStep s qx qy best a with
      | none =>
        have := (hstep.2.1 hne).1
        rw [hbj] at this
        cases this
      | some b =>
        obtain ⟨segb, hsb, _, hdomb, _⟩ := hstep.2.2 b hne
        exact (hbest' b segb hne hsb).trans (hdomb j segj hbj hsj)
    · rcases List.mem_cons.mp hi with rfl | hit
      · cases hne : shootRightStep s qx qy best i with
        | none => exact absurd hh ((hstep.2.1 hne).2 seg hsi)
        | some b =>
          obtain ⟨segb, hsb, _, _, hdoma⟩ := hstep.2.2 b hne
          exact (hbest' b segb hne hsb).trans (hdoma seg hsi hh)
      · exact ht i hit seg hsi hh

/-- `VertRay.shootRightFn` returns `none` iff the rightward ray hits no active vertical segment. -/
theorem shootRightFn_eq_none_iff {n : ℕ} (s : State n) (qx qy : ℕ) :
    shootRightFn s qx qy = none ↔ ∀ i seg, s i = some seg → ¬ RightwardRayHits qx qy seg := by
  constructor
  · intro h i seg hsi
    exact (foldl_shootRightStep_none s qx qy (List.finRange n) none trivial h).2
      i (List.mem_finRange i) seg hsi
  · intro h
    cases hres : shootRightFn s qx qy with
    | none => rfl
    | some p =>
      obtain ⟨segp, hsp, hhit, _, _⟩ :=
        foldl_shootRightStep_some s qx qy (List.finRange n) none trivial hres
      exact absurd hhit (h p segp hsp)

/-- When `VertRay.shootRightFn` returns `some p`, segment `p` is active, hit by the rightward ray
from `(qx, qy)`, and has minimum `x`-coordinate among all active hit segments. -/
theorem shootRightFn_eq_some {n : ℕ} (s : State n) (qx qy : ℕ) {p : Fin n}
    (h : shootRightFn s qx qy = some p) :
    ∃ segp, s p = some segp ∧ RightwardRayHits qx qy segp ∧
      ∀ i seg, s i = some seg → RightwardRayHits qx qy seg → segp.x ≤ seg.x := by
  obtain ⟨segp, hsp, hhit, _, hmin⟩ :=
    foldl_shootRightStep_some s qx qy (List.finRange n) none trivial h
  exact ⟨segp, hsp, hhit, fun i seg hsi hh => hmin i (List.mem_finRange i) seg hsi hh⟩

end VertRay

/-! ### 4. Domination Status Array (`DomArray`) -/

namespace DomArray

/-- Operations of the boolean domination status array on `Fin n`. -/
inductive Op (n : ℕ) where
  /-- Test whether vertex `i` is currently marked dominated. -/
  | isDom (i : Fin n)
  /-- Mark vertex `i` as dominated. -/
  | markDom (i : Fin n)
  deriving DecidableEq, Repr

/-- Abstract state of the domination status array. -/
abbrev State (n : ℕ) := Fin n → Bool

/-- Initial state in which no vertex is marked dominated. -/
@[expose]
def empty (n : ℕ) : State n := Function.const (Fin n) false

/-- Every vertex is initially unmarked in `DomArray.empty n`. -/
theorem empty_apply (n : ℕ) (i : Fin n) : DomArray.empty n i = false := rfl

/-- Observation type returned by each `DomArray.Op`. -/
abbrev Op.Result {n : ℕ} : Op n → Type
  | .isDom _ => Bool
  | .markDom _ => Unit

/-- Pure transition function of the domination status array. -/
abbrev step {n : ℕ} (s : State n) : (o : Op n) → State n × o.Result
  | .isDom i => (s, s i)
  | .markDom i => (Function.update s i true, ())

/-- Admissibility precondition: each vertex is marked dominated at most once (`s i = false`). -/
abbrev valid {n : ℕ} (s : State n) : Op n → Prop
  | .isDom _ => True
  | .markDom i => s i = false

/-- Deterministic `StateTransitionSpec` for the domination status array. -/
abbrev spec (n : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := State n) (Op := Op n) (Result := Op.Result) step valid

end DomArray

/-! ### 5. Product Specification, Client Primitives, Charges, and Reference Implementation -/

/-- Combined interface for Algorithm 1 (`alg:reformulated_domset`, `main.tex:659-723`):
priority search tree `P`, horizontal ray shooting `S_H`, vertical ray shooting `S_V`, and
domination status array. -/
abbrev rdvAlgoSpec (n : ℕ) : StateTransitionSpec :=
  product (PST.spec n)
    (product (HorizRay.spec n)
      (product (VertRay.spec n) (DomArray.spec n)))

/-- Canonical deterministic transition function for `rdvAlgoSpec n`. -/
abbrev rdvAlgoStepFn (n : ℕ) :=
  productStepFn (PST.spec n)
    (product (HorizRay.spec n) (product (VertRay.spec n) (DomArray.spec n)))
    PST.step
    (productStepFn (HorizRay.spec n)
      (product (VertRay.spec n) (DomArray.spec n))
      HorizRay.step
      (productStepFn (VertRay.spec n) (DomArray.spec n) VertRay.step DomArray.step))

/-- Initial empty state of `rdvAlgoSpec n`. -/
@[expose]
def rdvInit (n : ℕ) : (rdvAlgoSpec n).State :=
  (PST.empty n, HorizRay.empty n, VertRay.empty n, DomArray.empty n)

/-- Insert `(x, w)` for vertex `i` into the priority search tree `P`. -/
abbrev pstInsert {n : ℕ} (i : Fin n) (x w : ℕ) : (rdvAlgoSpec n).Client Unit :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inl (.insert i x w))

/-- Delete vertex `i` from the priority search tree `P`. -/
abbrev pstDelete {n : ℕ} (i : Fin n) : (rdvAlgoSpec n).Client Unit :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inl (.delete i))

/-- Range-maximum query over `[lo, hi]` in the priority search tree `P`. -/
abbrev pstRangeMax {n : ℕ} (lo hi : ℕ) : (rdvAlgoSpec n).Client (Option (Fin n)) :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inl (.rangeMax lo hi))

/-- Insert horizontal segment `seg` for vertex `i` into `S_H`. -/
abbrev hRayInsert {n : ℕ} (i : Fin n) (seg : HorizSeg) : (rdvAlgoSpec n).Client Unit :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inr (.inl (.insert i seg)))

/-- Delete horizontal segment `i` from `S_H`. -/
abbrev hRayDelete {n : ℕ} (i : Fin n) : (rdvAlgoSpec n).Client Unit :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inr (.inl (.delete i)))

/-- Downward ray-shooting query from `(qx, qy)` in `S_H`. -/
abbrev hRayShoot {n : ℕ} (qx qy : ℕ) : (rdvAlgoSpec n).Client (Option (Fin n)) :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inr (.inl (.shootDown qx qy)))

/-- Insert vertical segment `seg` for vertex `i` into `S_V`. -/
abbrev vRayInsert {n : ℕ} (i : Fin n) (seg : VertSeg) : (rdvAlgoSpec n).Client Unit :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inr (.inr (.inl (.insert i seg))))

/-- Delete vertical segment `i` from `S_V`. -/
abbrev vRayDelete {n : ℕ} (i : Fin n) : (rdvAlgoSpec n).Client Unit :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inr (.inr (.inl (.delete i))))

/-- Rightward ray-shooting query from `(qx, qy)` in `S_V`. -/
abbrev vRayShoot {n : ℕ} (qx qy : ℕ) : (rdvAlgoSpec n).Client (Option (Fin n)) :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inr (.inr (.inl (.shootRight qx qy))))

/-- Check whether vertex `i` is marked dominated. -/
abbrev domCheck {n : ℕ} (i : Fin n) : (rdvAlgoSpec n).Client Bool :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inr (.inr (.inr (.isDom i))))

/-- Mark vertex `i` as dominated. -/
abbrev domMark {n : ℕ} (i : Fin n) : (rdvAlgoSpec n).Client Unit :=
  PFunctor.FreeM.lift (P := (rdvAlgoSpec n).signature) (.inr (.inr (.inr (.markDom i))))

/-- Classification of `rdvAlgoSpec` operations by data structure and operation kind. -/
inductive RdvOpKind where
  /-- Priority search tree insertion. -/
  | pstInsert
  /-- Priority search tree deletion. -/
  | pstDelete
  /-- Priority search tree range-maximum query. -/
  | pstRangeMax
  /-- Horizontal ray-shooting insertion. -/
  | hRayInsert
  /-- Horizontal ray-shooting deletion. -/
  | hRayDelete
  /-- Horizontal downward ray-shooting query. -/
  | hRayShoot
  /-- Vertical ray-shooting insertion. -/
  | vRayInsert
  /-- Vertical ray-shooting deletion. -/
  | vRayDelete
  /-- Vertical rightward ray-shooting query. -/
  | vRayShoot
  /-- Domination status array query or update. -/
  | domArray
  deriving DecidableEq, Repr

/-- Map an operation of `rdvAlgoSpec n` to its `RdvOpKind`. -/
@[expose]
def rdvOpKind {n : ℕ} : (rdvAlgoSpec n).Op → RdvOpKind
  | .inl (.insert _ _ _) => .pstInsert
  | .inl (.delete _) => .pstDelete
  | .inl (.rangeMax _ _) => .pstRangeMax
  | .inr (.inl (.insert _ _)) => .hRayInsert
  | .inr (.inl (.delete _)) => .hRayDelete
  | .inr (.inl (.shootDown _ _)) => .hRayShoot
  | .inr (.inr (.inl (.insert _ _))) => .vRayInsert
  | .inr (.inr (.inl (.delete _))) => .vRayDelete
  | .inr (.inr (.inl (.shootRight _ _))) => .vRayShoot
  | .inr (.inr (.inr _)) => .domArray

/-- `rdvOpKind` on a PST insertion. -/
theorem rdvOpKind_pstInsert {n : ℕ} (i : Fin n) (x w : ℕ) :
    rdvOpKind (.inl (.insert i x w) : (rdvAlgoSpec n).Op) = .pstInsert := rfl

/-- `rdvOpKind` on a PST deletion. -/
theorem rdvOpKind_pstDelete {n : ℕ} (i : Fin n) :
    rdvOpKind (.inl (.delete i) : (rdvAlgoSpec n).Op) = .pstDelete := rfl

/-- `rdvOpKind` on a PST range-maximum query. -/
theorem rdvOpKind_pstRangeMax {n : ℕ} (lo hi : ℕ) :
    rdvOpKind (.inl (.rangeMax lo hi) : (rdvAlgoSpec n).Op) = .pstRangeMax := rfl

/-- `rdvOpKind` on a horizontal ray-shooting insertion. -/
theorem rdvOpKind_hRayInsert {n : ℕ} (i : Fin n) (seg : HorizSeg) :
    rdvOpKind (.inr (.inl (.insert i seg)) : (rdvAlgoSpec n).Op) = .hRayInsert := rfl

/-- `rdvOpKind` on a horizontal ray-shooting deletion. -/
theorem rdvOpKind_hRayDelete {n : ℕ} (i : Fin n) :
    rdvOpKind (.inr (.inl (.delete i)) : (rdvAlgoSpec n).Op) = .hRayDelete := rfl

/-- `rdvOpKind` on a downward ray-shooting query. -/
theorem rdvOpKind_hRayShoot {n : ℕ} (qx qy : ℕ) :
    rdvOpKind (.inr (.inl (.shootDown qx qy)) : (rdvAlgoSpec n).Op) = .hRayShoot := rfl

/-- `rdvOpKind` on a vertical ray-shooting insertion. -/
theorem rdvOpKind_vRayInsert {n : ℕ} (i : Fin n) (seg : VertSeg) :
    rdvOpKind (.inr (.inr (.inl (.insert i seg))) : (rdvAlgoSpec n).Op) = .vRayInsert := rfl

/-- `rdvOpKind` on a vertical ray-shooting deletion. -/
theorem rdvOpKind_vRayDelete {n : ℕ} (i : Fin n) :
    rdvOpKind (.inr (.inr (.inl (.delete i))) : (rdvAlgoSpec n).Op) = .vRayDelete := rfl

/-- `rdvOpKind` on a rightward ray-shooting query. -/
theorem rdvOpKind_vRayShoot {n : ℕ} (qx qy : ℕ) :
    rdvOpKind (.inr (.inr (.inl (.shootRight qx qy))) : (rdvAlgoSpec n).Op) = .vRayShoot := rfl

/-- `rdvOpKind` on a domination-array operation. -/
theorem rdvOpKind_domArray {n : ℕ} (o : DomArray.Op n) :
    rdvOpKind (.inr (.inr (.inr o)) : (rdvAlgoSpec n).Op) = .domArray := rfl

/-- Parametric operation charge for `rdvAlgoSpec n`: charges PST operations via `pstCharge`,
horizontal ray-shooting operations via `hRayCharge`, vertical ray-shooting operations via
`vRayCharge`, and each domination-array access at unit cost `1`. -/
@[expose]
def rdvCharge {n : ℕ}
    (pstCharge : PST.State n → PST.Op n → ℕ)
    (hRayCharge : HorizRay.State n → HorizRay.Op n → ℕ)
    (vRayCharge : VertRay.State n → VertRay.Op n → ℕ) :
    (rdvAlgoSpec n).State → (rdvAlgoSpec n).Op → ℕ
  | (p, _, _, _), .inl o => pstCharge p o
  | (_, h, _, _), .inr (.inl o) => hRayCharge h o
  | (_, _, v, _), .inr (.inr (.inl o)) => vRayCharge v o
  | _, .inr (.inr (.inr _)) => 1

/-- Reference functional execution semantics of `rdvAlgoSpec n`, demonstrating that the abstract
interface is concretely inhabited. -/
@[expose]
def rdvReferenceExec (n : ℕ) : Execution (rdvAlgoSpec n) (rdvAlgoSpec n).State Unit :=
  fun s o a s' _ => (s', a) = rdvAlgoStepFn n s o

/-- Canonical reference `StateTransitionImpl` for `rdvAlgoSpec n`. -/
def rdvReferenceImpl (n : ℕ) : StateTransitionImpl (rdvAlgoSpec n) (rdvReferenceExec n) where
  rep s c := s = c
  total {s c} o hr _ := by
    subst hr
    exact ⟨(rdvAlgoStepFn n s o).2, (rdvAlgoStepFn n s o).1, (), Prod.mk.eta.symm⟩
  correct {s c} o {res c' _} hr _ hex := by
    subst hr
    exact ⟨c', (StateTransitionSpec.HasStepFn.step_iff (D := rdvAlgoSpec n)
      (f := rdvAlgoStepFn n) s o c' res).mpr hex, rfl⟩

end Papers.arxiv_2601_04626
