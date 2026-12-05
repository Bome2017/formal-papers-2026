module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, Gerard Sayson, "Some
   Generalizations of the Bridge and Torch Problem", arXiv:2608.05190 (v1),
   https://arxiv.org/abs/2608.05190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Finset.Max

/-!
# Core Definitions for Bridge and Torch Generalizations

Canonical state, step, schedule, and optimal crossing-time definitions for the bridge and torch
problem of arbitrary capacity `c` (Sections 2–3) and its parallel multi-torch extension on star
graphs `\mathcal{S}(k)` (Section 4) from `arXiv:2608.05190v1`.

## Main declarations

- `Papers.arxiv_2608_05190.Bank`, `Papers.arxiv_2608_05190.BridgeState`,
  `Papers.arxiv_2608_05190.BridgeStep`, `Papers.arxiv_2608_05190.BridgeSchedule`,
  `Papers.arxiv_2608_05190.optCost`, `Papers.arxiv_2608_05190.minCrossingTime`:
  state space, capacity-`c` crossing steps, schedules, trip counters, and minimum total crossing
  time `T_c(n)` on `{1, ..., n}` with crossing times `1 < 2 < ... < n`.
- `Papers.arxiv_2608_05190.StarGraph`, `Papers.arxiv_2608_05190.StarDir`,
  `Papers.arxiv_2608_05190.StarTorchMove`, `Papers.arxiv_2608_05190.StarState`,
  `Papers.arxiv_2608_05190.StarParallelStep`, `Papers.arxiv_2608_05190.StarSchedule`,
  `Papers.arxiv_2608_05190.starMinTime`:
  star graph `\mathcal{S}(k)` on `Option (Fin k)` centered at `none`, simultaneous edge- and
  person-disjoint parallel torch movements, and minimum total time `T(n, k, t)`.

## Source correspondence

- Section 2 (state space `(L, \lambda)`, canonical state `S_k`, optimal cost `OPT`, `T(n)`),
  Section 3 (capacity-`c` bridge and `T_3(n)`), and Section 4 (star graph `\mathcal{S}(k)`,
  parallel step constraints, and `T(n, k, t)`) of `arXiv:2608.05190v1`.

## Formalization Notes

None in the problem definitions; see `README.md#formalization-notes` for Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2608_05190

/-! ### Classical and Capacity-`c` Bridge and Torch Model -/

/-- Position of the single torch: either on the left bank (`left`) or right bank (`right`). -/
inductive Bank : Type
  | left
  | right
  deriving DecidableEq, Repr

/-- State of the `n`-person bridge and torch problem: the set `left ⊆ Fin n` of people currently
on the left bank together with the current `torch` bank. -/
@[ext]
structure BridgeState (n : ℕ) where
  /-- Subset of people currently on the left bank. -/
  left : Finset (Fin n)
  /-- Current bank of the torch. -/
  torch : Bank
  deriving DecidableEq

/-- Initial state `({1, ..., n}, L)` with all `n` people and the torch on the left bank. -/
def initialState (n : ℕ) : BridgeState n :=
  ⟨Finset.univ, .left⟩

/-- Canonical state `S_k = ({1, ..., k}, L)` inside `Fin n`. -/
def canonicalState (n k : ℕ) : BridgeState n :=
  ⟨Finset.univ.filter (fun i : Fin n ↦ i.val < k), .left⟩

/-- Terminal state `(∅, R)` with all people and the torch on the right bank. -/
def terminalState (n : ℕ) : BridgeState n :=
  ⟨∅, .right⟩

/-- Crossing time of person `i : Fin n`, equal to `i.val + 1 ∈ {1, ..., n}`. -/
def crossingTime {n : ℕ} (i : Fin n) : ℕ :=
  i.val + 1

/-- Time cost of a single bridge crossing by subset `A`, equal to the maximum crossing time among
the movers in `A` (and `0` if `A` is empty). -/
def moveCost {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.sup crossingTime

@[simp]
theorem crossingTime_pos {n : ℕ} (i : Fin n) : 0 < crossingTime i :=
  Nat.succ_pos i.val

theorem crossingTime_le {n : ℕ} (i : Fin n) : crossingTime i ≤ n :=
  i.isLt

theorem strictMono_crossingTime {n : ℕ} : StrictMono (crossingTime (n := n)) :=
  fun _ _ h ↦ Nat.succ_lt_succ h

@[simp]
theorem moveCost_empty {n : ℕ} : moveCost (∅ : Finset (Fin n)) = 0 :=
  Finset.sup_empty

@[simp]
theorem moveCost_singleton {n : ℕ} (i : Fin n) : moveCost ({i} : Finset (Fin n)) = crossingTime i :=
  Finset.sup_singleton

@[simp]
theorem moveCost_pair {n : ℕ} (i j : Fin n) :
    moveCost ({i, j} : Finset (Fin n)) = max (crossingTime i) (crossingTime j) :=
  Finset.sup_insert

theorem crossingTime_le_moveCost {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    crossingTime i ≤ moveCost A :=
  Finset.le_sup hi

theorem moveCost_le_iff {n : ℕ} {A : Finset (Fin n)} {k : ℕ} :
    moveCost A ≤ k ↔ ∀ i ∈ A, crossingTime i ≤ k :=
  Finset.sup_le_iff

theorem moveCost_mono {n : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) : moveCost A ≤ moveCost B :=
  Finset.sup_mono h

/-- Valid single bridge crossing of capacity `c` moving subset `A` between `u` and `v`. -/
inductive BridgeStep (c n : ℕ) : BridgeState n → BridgeState n → Finset (Fin n) → Prop
  | forward {L A : Finset (Fin n)} (hsub : A ⊆ L) (hne : A.Nonempty) (hcap : A.card ≤ c) :
      BridgeStep c n ⟨L, .left⟩ ⟨L \ A, .right⟩ A
  | backward {L A : Finset (Fin n)} (hsub : A ⊆ Lᶜ) (hne : A.Nonempty) (hcap : A.card ≤ c) :
      BridgeStep c n ⟨L, .right⟩ ⟨L ∪ A, .left⟩ A

theorem BridgeStep.nonempty {c n : ℕ} {u v : BridgeState n} {A : Finset (Fin n)}
    (h : BridgeStep c n u v A) : A.Nonempty := by
  cases h <;> assumption

theorem BridgeStep.card_le {c n : ℕ} {u v : BridgeState n} {A : Finset (Fin n)}
    (h : BridgeStep c n u v A) : A.card ≤ c := by
  cases h <;> assumption

/-- Explicit sequence of valid capacity-`c` bridge crossings from `u` to `v`. -/
inductive BridgeSchedule (c n : ℕ) : BridgeState n → BridgeState n → Type
  | nil (u : BridgeState n) : BridgeSchedule c n u u
  | cons {u v w : BridgeState n} (A : Finset (Fin n))
      (h : BridgeStep c n u v A) (rest : BridgeSchedule c n v w) :
      BridgeSchedule c n u w

/-- Total crossing time of a capacity-`c` schedule. -/
def BridgeSchedule.cost {c n : ℕ} : {u v : BridgeState n} → BridgeSchedule c n u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons A _ rest => moveCost A + rest.cost

/-- Number of crossings (forward or backward) made by person `p` in a schedule. -/
def BridgeSchedule.personTrips {c n : ℕ} (p : Fin n) :
    {u v : BridgeState n} → BridgeSchedule c n u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons A _ rest => (if p ∈ A then 1 else 0) + rest.personTrips p

/-- Concatenation of two bridge schedules. -/
def BridgeSchedule.append {c n : ℕ} :
    {u v w : BridgeState n} → BridgeSchedule c n u v → BridgeSchedule c n v w →
      BridgeSchedule c n u w
  | _, _, _, .nil _, s₂ => s₂
  | _, _, _, .cons A h rest, s₂ => .cons A h (rest.append s₂)

@[simp]
theorem BridgeSchedule.cost_nil {c n : ℕ} (u : BridgeState n) :
    (BridgeSchedule.nil u : BridgeSchedule c n u u).cost = 0 :=
  rfl

@[simp]
theorem BridgeSchedule.cost_cons {c n : ℕ} {u v w : BridgeState n}
    (A : Finset (Fin n)) (h : BridgeStep c n u v A) (rest : BridgeSchedule c n v w) :
    (BridgeSchedule.cons A h rest).cost = moveCost A + rest.cost :=
  rfl

@[simp]
theorem BridgeSchedule.cost_append {c n : ℕ} {u v w : BridgeState n}
    (s₁ : BridgeSchedule c n u v) (s₂ : BridgeSchedule c n v w) :
    (s₁.append s₂).cost = s₁.cost + s₂.cost := by
  induction s₁ with
  | nil => simp [BridgeSchedule.append]
  | cons A h rest ih => simp [BridgeSchedule.append, ih, Nat.add_assoc]

@[simp]
theorem BridgeSchedule.personTrips_nil {c n : ℕ} (p : Fin n) (u : BridgeState n) :
    (BridgeSchedule.nil u : BridgeSchedule c n u u).personTrips p = 0 :=
  rfl

@[simp]
theorem BridgeSchedule.personTrips_cons {c n : ℕ} (p : Fin n) {u v w : BridgeState n}
    (A : Finset (Fin n)) (h : BridgeStep c n u v A) (rest : BridgeSchedule c n v w) :
    (BridgeSchedule.cons A h rest).personTrips p =
      (if p ∈ A then 1 else 0) + rest.personTrips p :=
  rfl

@[simp]
theorem BridgeSchedule.personTrips_append {c n : ℕ} (p : Fin n) {u v w : BridgeState n}
    (s₁ : BridgeSchedule c n u v) (s₂ : BridgeSchedule c n v w) :
    (s₁.append s₂).personTrips p = s₁.personTrips p + s₂.personTrips p := by
  induction s₁ with
  | nil => simp [BridgeSchedule.append]
  | cons A h rest ih => simp [BridgeSchedule.append, ih, Nat.add_assoc]

/-- Minimum total crossing time `OPT(u → v)` from state `u` to state `v` on a capacity-`c`
bridge. -/
noncomputable def optCost (c n : ℕ) (u v : BridgeState n) : ℕ :=
  sInf { t : ℕ | ∃ s : BridgeSchedule c n u v, s.cost = t }

/-- Minimum total crossing time `T_c(n)` to move all `n` people across a capacity-`c` bridge. -/
noncomputable def minCrossingTime (c n : ℕ) : ℕ :=
  optCost c n (initialState n) (terminalState n)

theorem optCost_le {c n : ℕ} {u v : BridgeState n} (s : BridgeSchedule c n u v) :
    optCost c n u v ≤ s.cost :=
  Nat.sInf_le ⟨s, rfl⟩

theorem exists_optSchedule {c n : ℕ} {u v : BridgeState n}
    (hne : Nonempty (BridgeSchedule c n u v)) :
    ∃ s : BridgeSchedule c n u v, s.cost = optCost c n u v := by
  obtain ⟨s⟩ := hne
  exact Nat.sInf_mem
    (⟨s.cost, s, rfl⟩ : { t : ℕ | ∃ s : BridgeSchedule c n u v, s.cost = t }.Nonempty)

theorem le_optCost_of_forall {c n : ℕ} {u v : BridgeState n} {k : ℕ}
    (hne : Nonempty (BridgeSchedule c n u v)) (h : ∀ s : BridgeSchedule c n u v, k ≤ s.cost) :
    k ≤ optCost c n u v := by
  obtain ⟨s, hs⟩ := exists_optSchedule hne
  exact hs ▸ h s

/-! ### Star Graph Bridge and Torch Model -/

/-- The star graph `\mathcal{S}(k)` with `k` leaves on `Option (Fin k)`, centered at `none`. -/
abbrev StarGraph (k : ℕ) : SimpleGraph (Option (Fin k)) :=
  SimpleGraph.starGraph none

/-- Center vertex `s` of the star graph `\mathcal{S}(k)`. -/
def starCenter (k : ℕ) : Option (Fin k) :=
  none

/-- Leaf vertex `u_i` (`i : Fin k`) of the star graph `\mathcal{S}(k)`. -/
def starLeaf {k : ℕ} (i : Fin k) : Option (Fin k) :=
  some i

/-- Direction of a torch movement along a star edge `{s, u_e}`: either `outward` (`s → u_e`) or
`inward` (`u_e → s`). -/
inductive StarDir : Type
  | outward
  | inward
  deriving DecidableEq, Repr

/-- A single torch-movement along edge `edge : Fin k` in direction `dir` carrying `movers`. -/
@[ext]
structure StarTorchMove (n k : ℕ) where
  /-- Index of the star edge `{s, u_edge}` traversed by this movement. -/
  edge : Fin k
  /-- Direction along the edge (`outward` from center or `inward` to center). -/
  dir : StarDir
  /-- Subset of people participating in this torch-movement. -/
  movers : Finset (Fin n)
  deriving DecidableEq

/-- State of the `n`-person, `t`-torch problem on `\mathcal{S}(k)`: current vertex of each person
and number of torches at each vertex. -/
@[ext]
structure StarState (n k : ℕ) where
  /-- Current vertex (`none` for center, `some e` for leaf `u_e`) of each person. -/
  personPos : Fin n → Option (Fin k)
  /-- Number of torches located at each vertex. -/
  torchCount : Option (Fin k) → ℕ
  deriving DecidableEq

/-- Initial state on `\mathcal{S}(k)` with all `n` people and all `t` torches at the center. -/
def starInitialState (n k t : ℕ) : StarState n k where
  personPos := fun _ ↦ none
  torchCount := fun v ↦ match v with
    | none => t
    | some _ => 0

/-- Terminal condition on `\mathcal{S}(k)`: every person is at a leaf vertex. -/
def IsStarTerminal {n k : ℕ} (s : StarState n k) : Prop :=
  ∀ p : Fin n, (s.personPos p).isSome = true

/-- Validity of a single torch-movement `m` from state `s`: carries 1 or 2 people all currently at
the source endpoint of `m`. -/
def ValidStarMove {n k : ℕ} (s : StarState n k) (m : StarTorchMove n k) : Prop :=
  m.movers.Nonempty ∧ m.movers.card ≤ 2 ∧
    match m.dir with
    | .outward => ∀ p ∈ m.movers, s.personPos p = none
    | .inward => ∀ p ∈ m.movers, s.personPos p = some m.edge

/-- Parallel step constraint: no person participates in more than one torch-movement. -/
def DisjointStarPeople {n k : ℕ} (moves : List (StarTorchMove n k)) : Prop :=
  moves.Pairwise (fun m₁ m₂ ↦ Disjoint m₁.movers m₂.movers)

/-- Parallel step constraint: no star edge is traversed by more than one torch-movement. -/
def DisjointStarEdges {n k : ℕ} (moves : List (StarTorchMove n k)) : Prop :=
  moves.Pairwise (fun m₁ m₂ ↦ m₁.edge ≠ m₂.edge)

/-- Torch availability at the center and leaves for a simultaneous list of torch-movements. -/
def HasAvailableTorches {n k : ℕ} (s : StarState n k) (moves : List (StarTorchMove n k)) : Prop :=
  (moves.filter (fun m ↦ m.dir == .outward)).length ≤ s.torchCount none ∧
    ∀ m ∈ moves, m.dir = .inward → 1 ≤ s.torchCount (some m.edge)

/-- Updated person positions after executing a parallel step `moves`. -/
def stepStarPersonPos {n k : ℕ} (s : StarState n k) (moves : List (StarTorchMove n k))
    (p : Fin n) : Option (Fin k) :=
  match moves.find? (fun m ↦ p ∈ m.movers) with
  | none => s.personPos p
  | some m => match m.dir with
    | .outward => some m.edge
    | .inward => none

/-- Updated torch counts at each vertex after executing a parallel step `moves`. -/
def stepStarTorchCount {n k : ℕ} (s : StarState n k) (moves : List (StarTorchMove n k)) :
    Option (Fin k) → ℕ
  | none =>
      s.torchCount none - (moves.filter (fun m ↦ m.dir == .outward)).length +
        (moves.filter (fun m ↦ m.dir == .inward)).length
  | some e =>
      s.torchCount (some e) -
        (moves.filter (fun m ↦ m.dir == .inward && m.edge == e)).length +
        (moves.filter (fun m ↦ m.dir == .outward && m.edge == e)).length

/-- Valid parallel step transforming `s` into `s'` via simultaneous torch-movements `moves`. -/
def StarParallelStep (n k : ℕ) (s s' : StarState n k) (moves : List (StarTorchMove n k)) : Prop :=
  (∀ m ∈ moves, ValidStarMove s m) ∧ DisjointStarPeople moves ∧ DisjointStarEdges moves ∧
    HasAvailableTorches s moves ∧ s' = ⟨stepStarPersonPos s moves, stepStarTorchCount s moves⟩

/-- Duration of a parallel step, equal to the maximum crossing time among its torch-movements. -/
def parallelStepCost {n k : ℕ} (moves : List (StarTorchMove n k)) : ℕ :=
  moves.foldr (fun m acc ↦ max (moveCost m.movers) acc) 0

@[simp]
theorem parallelStepCost_nil {n k : ℕ} :
    parallelStepCost ([] : List (StarTorchMove n k)) = 0 :=
  rfl

@[simp]
theorem parallelStepCost_cons {n k : ℕ} (m : StarTorchMove n k) (ms : List (StarTorchMove n k)) :
    parallelStepCost (m :: ms) = max (moveCost m.movers) (parallelStepCost ms) :=
  rfl

theorem moveCost_le_parallelStepCost {n k : ℕ} {moves : List (StarTorchMove n k)}
    {m : StarTorchMove n k} (hm : m ∈ moves) :
    moveCost m.movers ≤ parallelStepCost moves := by
  induction moves with
  | nil => cases hm
  | cons x xs ih =>
    simp only [parallelStepCost_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact le_max_left _ _
    · exact le_trans (ih hm') (le_max_right _ _)

/-- Sequence of valid parallel steps on `\mathcal{S}(k)` from `s₁` to `s₂`. -/
inductive StarSchedule (n k : ℕ) : StarState n k → StarState n k → Type
  | nil (s : StarState n k) : StarSchedule n k s s
  | cons {s₁ s₂ s₃ : StarState n k} (moves : List (StarTorchMove n k))
      (h : StarParallelStep n k s₁ s₂ moves) (rest : StarSchedule n k s₂ s₃) :
      StarSchedule n k s₁ s₃

/-- Total duration of a parallel star-graph schedule. -/
def StarSchedule.cost {n k : ℕ} : {s₁ s₂ : StarState n k} → StarSchedule n k s₁ s₂ → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons moves _ rest => parallelStepCost moves + rest.cost

@[simp]
theorem StarSchedule.cost_nil {n k : ℕ} (s : StarState n k) :
    (StarSchedule.nil s : StarSchedule n k s s).cost = 0 :=
  rfl

@[simp]
theorem StarSchedule.cost_cons {n k : ℕ} {s₁ s₂ s₃ : StarState n k}
    (moves : List (StarTorchMove n k)) (h : StarParallelStep n k s₁ s₂ moves)
    (rest : StarSchedule n k s₂ s₃) :
    (StarSchedule.cons moves h rest).cost = parallelStepCost moves + rest.cost :=
  rfl

/-- Minimum total time `T(n, k, t)` to transport `n` people from the center of `\mathcal{S}(k)`
to the leaves using `t` torches. -/
noncomputable def starMinTime (n k t : ℕ) : ℕ :=
  sInf { c : ℕ | ∃ (s : StarState n k) (sched : StarSchedule n k (starInitialState n k t) s),
    IsStarTerminal s ∧ sched.cost = c }

theorem starMinTime_le {n k t : ℕ} {s : StarState n k}
    (sched : StarSchedule n k (starInitialState n k t) s) (hs : IsStarTerminal s) :
    starMinTime n k t ≤ sched.cost :=
  Nat.sInf_le ⟨s, sched, hs, rfl⟩

theorem le_starMinTime_of_forall {n k t b : ℕ}
    (hne : ∃ (s : StarState n k), Nonempty (StarSchedule n k (starInitialState n k t) s) ∧
      IsStarTerminal s)
    (h : ∀ (s : StarState n k) (sched : StarSchedule n k (starInitialState n k t) s),
      IsStarTerminal s → b ≤ sched.cost) :
    b ≤ starMinTime n k t := by
  obtain ⟨s₀, ⟨sched₀⟩, hs₀⟩ := hne
  refine le_csInf ⟨sched₀.cost, s₀, sched₀, hs₀, rfl⟩ ?_
  rintro c ⟨s, sched, hs, rfl⟩
  exact h s sched hs

theorem initialState_def (n : ℕ) : initialState n = ⟨Finset.univ, .left⟩ := rfl
theorem canonicalState_def (n k : ℕ) :
    canonicalState n k = ⟨Finset.univ.filter (fun i : Fin n ↦ i.val < k), .left⟩ := rfl
theorem terminalState_def (n : ℕ) : terminalState n = ⟨∅, .right⟩ := rfl
theorem crossingTime_def {n : ℕ} (i : Fin n) : crossingTime i = i.val + 1 := rfl
theorem moveCost_def {n : ℕ} (A : Finset (Fin n)) : moveCost A = A.sup crossingTime := rfl
theorem optCost_def (c n : ℕ) (u v : BridgeState n) :
    optCost c n u v = sInf { t : ℕ | ∃ s : BridgeSchedule c n u v, s.cost = t } := rfl
theorem minCrossingTime_def (c n : ℕ) :
    minCrossingTime c n = optCost c n (initialState n) (terminalState n) := rfl
theorem starCenter_def (k : ℕ) : starCenter k = none := rfl
theorem starLeaf_def {k : ℕ} (i : Fin k) : starLeaf i = some i := rfl
theorem starInitialState_def (n k t : ℕ) :
    starInitialState n k t =
      ⟨fun _ ↦ none, fun v ↦ match v with | none => t | some _ => 0⟩ := rfl
theorem isStarTerminal_iff {n k : ℕ} (s : StarState n k) :
    IsStarTerminal s ↔ ∀ p : Fin n, (s.personPos p).isSome = true := Iff.rfl
theorem validStarMove_iff {n k : ℕ} (s : StarState n k) (m : StarTorchMove n k) :
    ValidStarMove s m ↔ m.movers.Nonempty ∧ m.movers.card ≤ 2 ∧
      match m.dir with
      | .outward => ∀ p ∈ m.movers, s.personPos p = none
      | .inward => ∀ p ∈ m.movers, s.personPos p = some m.edge := Iff.rfl
theorem disjointStarPeople_iff {n k : ℕ} (moves : List (StarTorchMove n k)) :
    DisjointStarPeople moves ↔ moves.Pairwise (fun m₁ m₂ ↦ Disjoint m₁.movers m₂.movers) := Iff.rfl
theorem disjointStarEdges_iff {n k : ℕ} (moves : List (StarTorchMove n k)) :
    DisjointStarEdges moves ↔ moves.Pairwise (fun m₁ m₂ ↦ m₁.edge ≠ m₂.edge) := Iff.rfl
theorem hasAvailableTorches_iff {n k : ℕ} (s : StarState n k) (moves : List (StarTorchMove n k)) :
    HasAvailableTorches s moves ↔
      (moves.filter (fun m ↦ m.dir == .outward)).length ≤ s.torchCount none ∧
        ∀ m ∈ moves, m.dir = .inward → 1 ≤ s.torchCount (some m.edge) := Iff.rfl
theorem stepStarPersonPos_def {n k : ℕ} (s : StarState n k) (moves : List (StarTorchMove n k))
    (p : Fin n) :
    stepStarPersonPos s moves p =
      match moves.find? (fun m ↦ p ∈ m.movers) with
      | none => s.personPos p
      | some m => match m.dir with | .outward => some m.edge | .inward => none := rfl
theorem stepStarTorchCount_none {n k : ℕ} (s : StarState n k) (moves : List (StarTorchMove n k)) :
    stepStarTorchCount s moves none =
      s.torchCount none - (moves.filter (fun m ↦ m.dir == .outward)).length +
        (moves.filter (fun m ↦ m.dir == .inward)).length := rfl
theorem stepStarTorchCount_some {n k : ℕ} (s : StarState n k) (moves : List (StarTorchMove n k))
    (e : Fin k) :
    stepStarTorchCount s moves (some e) =
      s.torchCount (some e) -
        (moves.filter (fun m ↦ m.dir == .inward && m.edge == e)).length +
        (moves.filter (fun m ↦ m.dir == .outward && m.edge == e)).length := rfl
theorem starParallelStep_iff {n k : ℕ} (s s' : StarState n k)
    (moves : List (StarTorchMove n k)) :
    StarParallelStep n k s s' moves ↔
      (∀ m ∈ moves, ValidStarMove s m) ∧ DisjointStarPeople moves ∧ DisjointStarEdges moves ∧
        HasAvailableTorches s moves ∧
        s' = ⟨stepStarPersonPos s moves, stepStarTorchCount s moves⟩ := Iff.rfl

end Papers.arxiv_2608_05190
