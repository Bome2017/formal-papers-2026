module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Guo, Ajay Bansal, "CaVE: A
   Constraint Storage Approach to Handling Integrity Constraints", arXiv:2607.21207,
   https://arxiv.org/abs/2607.21207, DOI: https://doi.org/10.4204/EPTCS.450.32. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21207.CaVE
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Finset.Nat

/-!
# Section 5.2.2: Knight's Tour Encoding in CaVE

Formalization of the Knight's Tour combinatorial search encoding and query results in
Section 5.2.2 (`main.tex:624–730`) of Xiangyu Guo and Ajay Bansal, *"CaVE: A Constraint Storage
Approach to Handling Integrity Constraints"* (`arXiv:2607.21207`,
`main.tex`).

## Main definitions

- `knightDirections`: exact 8-branch Scheme `directions` predicate (`main.tex:652–660`).
- `KnightPred`, `knightArity`, `KnightVar`, `knightProgram`, and the four CaVE constraint handlers
  `knightSameStepHandler`, `knightSamePosHandler`, `knightAllStepsHandler`, `knightMoveHandler`
  matching `main.tex:629–660` verbatim (using 1-indexed coordinates `1..m`, `1..n`, and steps
  `1..m*n`).
- `IsKnightsTour`: a bijection `τ : Fin (m * n) ≃ Fin m × Fin n` where every consecutive step
  satisfies `knightDirections`.
- `knightQuery1List` and `knightQuery2List`: the two explicit $5 \times 5$ tours reported at
  `main.tex:684–685` and `main.tex:705–706`.

## Main results

- `knightDirections_iff`: equivalence with the standard
  `(|Δx| = 2 ∧ |Δy| = 1) ∨ (|Δx| = 1 ∧ |Δy| = 2)` knight-move characterization.
- `knightProgram_cave_stableModel_iff`: exact soundness and completeness of the paper's literal
  4-constraint Knight's Tour CaVE encoding on any `m × n` board with `m * n` steps (establishing
  step-uniqueness via pigeonhole on Constraints 2 and 3 despite Constraint 1's literal conjunction).
- `knightSameStepHandler_same_row_counterexample`: formalization-note witness showing that
  Constraint 1 in isolation (`main.tex:643`) permits two same-row positions at the same step.
- `knightsTour_five_parity` and `knightsTour_query3_impossible`: chessboard-parity proof that
  Query 3 (`main.tex:712–729`, placing `(4, 1)` at step 13) admits no solution.
- `knightsTour_query1_valid` and `knightsTour_query2_valid`: verification of the explicit Query 1
  and Query 2 outputs (`main.tex:684–685, 705–706`).
- `knightsTour_min_square_board`: no open Knight's tour exists on `2 × 2`, `3 × 3`, or `4 × 4`
  boards, while `5 × 5` admits a tour (`main.tex:626`).
-/

public section

namespace Papers.arxiv_2607_21207

/-! ### Legal knight movement (`main.tex:652–660`) -/

/-- Exact 8-branch `directions` verifier from `main.tex:652–660`. -/
def knightDirections (x₁ x₂ y₁ y₂ : ℤ) : Bool :=
  (decide (x₂ = x₁ + 2) && decide (y₂ = y₁ + 1)) ||
  (decide (x₂ = x₁ + 1) && decide (y₂ = y₁ + 2)) ||
  (decide (x₂ = x₁ - 1) && decide (y₂ = y₁ + 2)) ||
  (decide (x₂ = x₁ - 2) && decide (y₂ = y₁ + 1)) ||
  (decide (x₂ = x₁ - 2) && decide (y₂ = y₁ - 1)) ||
  (decide (x₂ = x₁ - 1) && decide (y₂ = y₁ - 2)) ||
  (decide (x₂ = x₁ + 1) && decide (y₂ = y₁ - 2)) ||
  (decide (x₂ = x₁ + 2) && decide (y₂ = y₁ - 1))

/-- Characterization of `knightDirections` in terms of coordinate differences. -/
theorem knightDirections_iff (x₁ x₂ y₁ y₂ : ℤ) :
    knightDirections x₁ x₂ y₁ y₂ = true ↔
      ((x₂ - x₁).natAbs = 2 ∧ (y₂ - y₁).natAbs = 1) ∨
      ((x₂ - x₁).natAbs = 1 ∧ (y₂ - y₁).natAbs = 2) := by
  unfold knightDirections
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Every knight move flips the parity of `x + y`. -/
theorem knightDirections_parity {x₁ x₂ y₁ y₂ : ℤ}
    (h : knightDirections x₁ x₂ y₁ y₂ = true) :
    (x₂ + y₂) % 2 ≠ (x₁ + y₁) % 2 := by
  rw [knightDirections_iff] at h
  omega

/-! ### Signature, normal program, and four CaVE constraints (`main.tex:629–660`) -/

/-- Predicate symbols for the Knight's Tour encoding (`main.tex:629–651`), parameterized to an
arbitrary `m × n` board (`rows` = `1..m`, `cols` = `1..n`, `steps` = `1..m*n`). -/
inductive KnightPred : Type where
  | rows
  | cols
  | steps
  | pick
  | free
  | jumped
  deriving DecidableEq

/-- Predicate arities for `KnightPred`. -/
@[expose]
def knightArity : KnightPred → ℕ
  | .rows => 1
  | .cols => 1
  | .steps => 1
  | .pick => 3
  | .free => 3
  | .jumped => 1

/-- Variables `{s1, x1, y1, s2, x2, y2}` used in the Knight's Tour CaVE constraints. -/
inductive KnightVar : Type where
  | s1 | x1 | y1 | s2 | x2 | y2
  deriving DecidableEq

/-- Helper for 1-argument tuples. -/
@[expose]
def karg1 {α : Type*} (a : α) : Fin 1 → α := fun _ ↦ a

/-- Helper for 3-argument tuples `(s, x, y)`. -/
@[expose]
def karg3 {α : Type*} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Ground atom constructors for `KnightPred` over 1-indexed `ℕ`. -/
def kRows (x : ℕ) : GroundAtom KnightPred knightArity ℕ := ⟨.rows, karg1 x⟩

/-- Ground atom `cols(y)`. -/
def kCols (y : ℕ) : GroundAtom KnightPred knightArity ℕ := ⟨.cols, karg1 y⟩

/-- Ground atom `steps(s)`. -/
def kSteps (s : ℕ) : GroundAtom KnightPred knightArity ℕ := ⟨.steps, karg1 s⟩

/-- Ground atom `pick(s, x, y)`. -/
def kPick (s x y : ℕ) : GroundAtom KnightPred knightArity ℕ := ⟨.pick, karg3 s x y⟩

/-- Ground atom `free(s, x, y)`. -/
def kFree (s x y : ℕ) : GroundAtom KnightPred knightArity ℕ := ⟨.free, karg3 s x y⟩

/-- Ground atom `jumped(s)`. -/
def kJumped (s : ℕ) : GroundAtom KnightPred knightArity ℕ := ⟨.jumped, karg1 s⟩

private lemma kRows_inj {a b : ℕ} (h : kRows a = kRows b) : a = b := by
  have hargs : karg1 a = karg1 b := by injection h
  exact congrFun hargs ⟨0, Nat.zero_lt_one⟩

private lemma kCols_inj {a b : ℕ} (h : kCols a = kCols b) : a = b := by
  have hargs : karg1 a = karg1 b := by injection h
  exact congrFun hargs ⟨0, Nat.zero_lt_one⟩

private lemma kSteps_inj {a b : ℕ} (h : kSteps a = kSteps b) : a = b := by
  have hargs : karg1 a = karg1 b := by injection h
  exact congrFun hargs ⟨0, Nat.zero_lt_one⟩

private lemma kPick_inj {s₁ x₁ y₁ s₂ x₂ y₂ : ℕ}
    (h : kPick s₁ x₁ y₁ = kPick s₂ x₂ y₂) : s₁ = s₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  have hargs : karg3 s₁ x₁ y₁ = karg3 s₂ x₂ y₂ := by injection h
  exact ⟨congrFun hargs ⟨0, by decide⟩, congrFun hargs ⟨1, by decide⟩,
    congrFun hargs ⟨2, by decide⟩⟩

private lemma kFree_inj {s₁ x₁ y₁ s₂ x₂ y₂ : ℕ}
    (h : kFree s₁ x₁ y₁ = kFree s₂ x₂ y₂) : s₁ = s₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  have hargs : karg3 s₁ x₁ y₁ = karg3 s₂ x₂ y₂ := by injection h
  exact ⟨congrFun hargs ⟨0, by decide⟩, congrFun hargs ⟨1, by decide⟩,
    congrFun hargs ⟨2, by decide⟩⟩

private lemma kJumped_inj {a b : ℕ} (h : kJumped a = kJumped b) : a = b := by
  have hargs : karg1 a = karg1 b := by injection h
  exact congrFun hargs ⟨0, Nat.zero_lt_one⟩

/-- The grounded normal logic program for the Knight's Tour on an `m × n` board (`main.tex:629–647`,
with 1-indexed rows `1..m`, columns `1..n`, and steps `1..m*n`). -/
def knightProgram (m n : ℕ) : NormalProgram (GroundAtom KnightPred knightArity ℕ) :=
  let rowFacts := (Finset.Icc 1 m).image fun x ↦ ⟨kRows x, [], []⟩
  let colFacts := (Finset.Icc 1 n).image fun y ↦ ⟨kCols y, [], []⟩
  let stepFacts := (Finset.Icc 1 (m * n)).image fun s ↦ ⟨kSteps s, [], []⟩
  let triples := (Finset.Icc 1 (m * n)) ×ˢ ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 n))
  let pickClauses := triples.image fun t ↦
    ⟨kPick t.1 t.2.1 t.2.2, [kRows t.2.1, kCols t.2.2, kSteps t.1], [kFree t.1 t.2.1 t.2.2]⟩
  let freeClauses := triples.image fun t ↦
    ⟨kFree t.1 t.2.1 t.2.2, [kRows t.2.1, kCols t.2.2, kSteps t.1], [kPick t.1 t.2.1 t.2.2]⟩
  let jumpClauses := triples.image fun t ↦
    ⟨kJumped t.1, [kPick t.1 t.2.1 t.2.2], []⟩
  rowFacts ∪ colFacts ∪ stepFacts ∪ pickClauses ∪ freeClauses ∪ jumpClauses

/-- Verifier checking `s₂ = s₁ + 1` (`main.tex:651`). -/
def nextStepVerifier : Verifier ℕ KnightVar where
  vars := [.s1, .s2]
  check f := decide (f ⟨1, by decide⟩ = f ⟨0, by decide⟩ + 1)

/-- Verifier checking `knightDirections x₁ x₂ y₁ y₂` (`main.tex:651`). -/
def knightDirVerifier : Verifier ℕ KnightVar where
  vars := [.x1, .x2, .y1, .y2]
  check f :=
    knightDirections
      (f ⟨0, by decide⟩ : ℤ) (f ⟨1, by decide⟩ : ℤ)
      (f ⟨2, by decide⟩ : ℤ) (f ⟨3, by decide⟩ : ℤ)

/-- Literal Constraint 1 from `main.tex:642–643`:
`(constrainto [(pick s1 x1 y1) (pick s2 x2 y2)] [(= s1 s2) (not (= x1 x2)) (not (= y1 y2))])`. -/
def knightSameStepHandler : ConstraintHandler KnightPred knightArity ℕ KnightVar where
  posEmitters :=
    [⟨.pick, karg3 (.var .s1) (.var .x1) (.var .y1)⟩,
     ⟨.pick, karg3 (.var .s2) (.var .x2) (.var .y2)⟩]
  negEmitters := []
  posVerifiers := [Verifier.eq .s1 .s2]
  negVerifiers := [Verifier.eq .x1 .x2, Verifier.eq .y1 .y2]

/-- Constraint 2 from `main.tex:644–645`: no square is visited at two distinct steps. -/
def knightSamePosHandler : ConstraintHandler KnightPred knightArity ℕ KnightVar where
  posEmitters :=
    [⟨.pick, karg3 (.var .s1) (.var .x1) (.var .y1)⟩,
     ⟨.pick, karg3 (.var .s2) (.var .x2) (.var .y2)⟩]
  negEmitters := []
  posVerifiers := [Verifier.eq .x1 .x2, Verifier.eq .y1 .y2]
  negVerifiers := [Verifier.eq .s1 .s2]

/-- Constraint 3 from `main.tex:648`: every step must jump to at least one square. -/
def knightAllStepsHandler : ConstraintHandler KnightPred knightArity ℕ KnightVar where
  posEmitters := [⟨.steps, karg1 (.var .s1)⟩]
  negEmitters := [⟨.jumped, karg1 (.var .s2)⟩]
  posVerifiers := [Verifier.eq .s1 .s2]
  negVerifiers := []

/-- Constraint 4 from `main.tex:650–651`: consecutive steps must differ by a legal knight move. -/
def knightMoveHandler : ConstraintHandler KnightPred knightArity ℕ KnightVar where
  posEmitters :=
    [⟨.pick, karg3 (.var .s1) (.var .x1) (.var .y1)⟩,
     ⟨.pick, karg3 (.var .s2) (.var .x2) (.var .y2)⟩]
  negEmitters := []
  posVerifiers := [nextStepVerifier]
  negVerifiers := [knightDirVerifier]

/-- Per-variable finite domains for grounding the Knight's Tour constraints on an `m × n` board. -/
def knightDom (m n : ℕ) : KnightVar → Finset ℕ
  | .s1 | .s2 => Finset.Icc 1 (m * n)
  | .x1 | .x2 => Finset.Icc 1 m
  | .y1 | .y2 => Finset.Icc 1 n

/-- Grounded finite integrity constraints for the Knight's Tour on an `m × n` board via
`ConstraintHandler.groundAll`. -/
def knightGroundedConstraints (m n : ℕ) :
    Finset (IntegrityConstraint (GroundAtom KnightPred knightArity ℕ)) :=
  knightSameStepHandler.groundAll (knightDom m n) 0 ∪
  knightSamePosHandler.groundAll (knightDom m n) 0 ∪
  knightAllStepsHandler.groundAll (knightDom m n) 0 ∪
  knightMoveHandler.groundAll (knightDom m n) 0

/-- Canonical Herbrand interpretation associated to a picked relation
`P : ℕ → ℕ → ℕ → Prop` on an `m × n` board. -/
def knightModel (m n : ℕ) (P : ℕ → ℕ → ℕ → Prop) :
    Set (GroundAtom KnightPred knightArity ℕ) :=
  {a | match a with
    | ⟨.rows, args⟩ => 1 ≤ args ⟨0, by decide⟩ ∧ args ⟨0, by decide⟩ ≤ m
    | ⟨.cols, args⟩ => 1 ≤ args ⟨0, by decide⟩ ∧ args ⟨0, by decide⟩ ≤ n
    | ⟨.steps, args⟩ => 1 ≤ args ⟨0, by decide⟩ ∧ args ⟨0, by decide⟩ ≤ m * n
    | ⟨.pick, args⟩ =>
        P (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) (args ⟨2, by decide⟩)
    | ⟨.free, args⟩ =>
        (1 ≤ args ⟨0, by decide⟩ ∧ args ⟨0, by decide⟩ ≤ m * n) ∧
        (1 ≤ args ⟨1, by decide⟩ ∧ args ⟨1, by decide⟩ ≤ m) ∧
        (1 ≤ args ⟨2, by decide⟩ ∧ args ⟨2, by decide⟩ ≤ n) ∧
        ¬ P (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) (args ⟨2, by decide⟩)
    | ⟨.jumped, args⟩ =>
        ∃ x y, (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n) ∧
          (1 ≤ args ⟨0, by decide⟩ ∧ args ⟨0, by decide⟩ ≤ m * n) ∧
          P (args ⟨0, by decide⟩) x y}

/-- An open Knight's tour on an `m × n` chessboard: a bijection
`τ : Fin (m * n) ≃ Fin m × Fin n` visiting every square exactly once such that consecutive
squares are connected by a legal knight move (`knightDirections`). -/
def IsKnightsTour (m n : ℕ) (τ : Fin (m * n) ≃ Fin m × Fin n) : Prop :=
  ∀ s : ℕ, (hs : s + 1 < m * n) →
    knightDirections
      ((τ ⟨s, Nat.lt_of_succ_lt hs⟩).1.1 + 1 : ℤ)
      ((τ ⟨s + 1, hs⟩).1.1 + 1 : ℤ)
      ((τ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1 + 1 : ℤ)
      ((τ ⟨s + 1, hs⟩).2.1 + 1 : ℤ) = true

/-- Relation `pick(s, x, y)` induced by a tour bijection `τ : Fin (m * n) ≃ Fin m × Fin n`
(using 1-indexed coordinates matching `main.tex:629–630`). -/
def tourPickRel {m n : ℕ} (τ : Fin (m * n) ≃ Fin m × Fin n) (s x y : ℕ) : Prop :=
  ∃ i : Fin (m * n), s = i.1 + 1 ∧ x = (τ i).1.1 + 1 ∧ y = (τ i).2.1 + 1

/-! ### Exact characterization of Knight's Tour stable models -/

private lemma mem_knightProgram_cases {m n : ℕ}
    {c : NormalClause (GroundAtom KnightPred knightArity ℕ)} (hc : c ∈ knightProgram m n) :
    (∃ x, 1 ≤ x ∧ x ≤ m ∧ c = ⟨kRows x, [], []⟩) ∨
    (∃ y, 1 ≤ y ∧ y ≤ n ∧ c = ⟨kCols y, [], []⟩) ∨
    (∃ s, 1 ≤ s ∧ s ≤ m * n ∧ c = ⟨kSteps s, [], []⟩) ∨
    (∃ s x y, (1 ≤ s ∧ s ≤ m * n) ∧ (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n) ∧
      c = ⟨kPick s x y, [kRows x, kCols y, kSteps s], [kFree s x y]⟩) ∨
    (∃ s x y, (1 ≤ s ∧ s ≤ m * n) ∧ (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n) ∧
      c = ⟨kFree s x y, [kRows x, kCols y, kSteps s], [kPick s x y]⟩) ∨
    (∃ s x y, (1 ≤ s ∧ s ≤ m * n) ∧ (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n) ∧
      c = ⟨kJumped s, [kPick s x y], []⟩) := by
  unfold knightProgram at hc
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hc
  rcases hc with (((((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨s, hs, rfl⟩) |
    ⟨⟨s, x, y⟩, ⟨hs, hx, hy⟩, rfl⟩) | ⟨⟨s, x, y⟩, ⟨hs, hx, hy⟩, rfl⟩) |
    ⟨⟨s, x, y⟩, ⟨hs, hx, hy⟩, rfl⟩)
  · exact Or.inl ⟨x, hx.1, hx.2, rfl⟩
  · exact Or.inr (Or.inl ⟨y, hy.1, hy.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s, hs.1, hs.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, x, y, hs, hx, hy, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, x, y, hs, hx, hy, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, x, y, hs, hx, hy, rfl⟩))))

private lemma rows_mem_kp {m n x : ℕ} (hx : 1 ≤ x ∧ x ≤ m) :
    ⟨kRows x, [], []⟩ ∈ knightProgram m n := by
  unfold knightProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))

private lemma cols_mem_kp {m n y : ℕ} (hy : 1 ≤ y ∧ y ≤ n) :
    ⟨kCols y, [], []⟩ ∈ knightProgram m n := by
  unfold knightProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩))))

private lemma steps_mem_kp {m n s : ℕ} (hs : 1 ≤ s ∧ s ≤ m * n) :
    ⟨kSteps s, [], []⟩ ∈ knightProgram m n := by
  unfold knightProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩)))

private lemma pick_mem_kp {m n s x y : ℕ}
    (hs : 1 ≤ s ∧ s ≤ m * n) (hx : 1 ≤ x ∧ x ≤ m) (hy : 1 ≤ y ∧ y ≤ n) :
    ⟨kPick s x y, [kRows x, kCols y, kSteps s], [kFree s x y]⟩ ∈ knightProgram m n := by
  unfold knightProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  exact Or.inl (Or.inl (Or.inr ⟨(s, x, y), ⟨hs, hx, hy⟩, rfl⟩))

private lemma free_mem_kp {m n s x y : ℕ}
    (hs : 1 ≤ s ∧ s ≤ m * n) (hx : 1 ≤ x ∧ x ≤ m) (hy : 1 ≤ y ∧ y ≤ n) :
    ⟨kFree s x y, [kRows x, kCols y, kSteps s], [kPick s x y]⟩ ∈ knightProgram m n := by
  unfold knightProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  exact Or.inl (Or.inr ⟨(s, x, y), ⟨hs, hx, hy⟩, rfl⟩)

private lemma jump_mem_kp {m n s x y : ℕ}
    (hs : 1 ≤ s ∧ s ≤ m * n) (hx : 1 ≤ x ∧ x ≤ m) (hy : 1 ≤ y ∧ y ≤ n) :
    ⟨kJumped s, [kPick s x y], []⟩ ∈ knightProgram m n := by
  unfold knightProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  exact Or.inr ⟨(s, x, y), ⟨hs, hx, hy⟩, rfl⟩

/-- Unconstrained stable models of `knightProgram m n` correspond 1-to-1 with arbitrary subsets
`P` of `{1..m*n} × {1..m} × {1..n}`. -/
theorem knightProgram_isStableModel_iff (m n : ℕ)
    (M : Set (GroundAtom KnightPred knightArity ℕ)) :
    IsStableModel (knightProgram m n) M ↔
      ∃ P : ℕ → ℕ → ℕ → Prop,
        (∀ s x y, P s x y →
          (1 ≤ s ∧ s ≤ m * n) ∧ (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n)) ∧
        M = knightModel m n P := by
  constructor
  · intro hM
    let P : ℕ → ℕ → ℕ → Prop := fun s x y ↦ kPick s x y ∈ M
    have hRows : ∀ x, kRows x ∈ M ↔ 1 ≤ x ∧ x ≤ m := by
      intro x
      constructor
      · intro hx
        rcases hM.exists_support hx with ⟨c, hc, hhead, _, _⟩
        rcases mem_knightProgram_cases hc with ⟨x', h1, h2, rfl⟩ | ⟨_, _, _, rfl⟩ |
          ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, rfl⟩
        · rcases kRows_inj hhead with rfl; exact ⟨h1, h2⟩
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
      · intro hx
        exact hM.satisfies_clause (rows_mem_kp hx) (by simp) (by simp)
    have hCols : ∀ y, kCols y ∈ M ↔ 1 ≤ y ∧ y ≤ n := by
      intro y
      constructor
      · intro hy
        rcases hM.exists_support hy with ⟨c, hc, hhead, _, _⟩
        rcases mem_knightProgram_cases hc with ⟨_, _, _, rfl⟩ | ⟨y', h1, h2, rfl⟩ |
          ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, rfl⟩
        · cases hhead
        · rcases kCols_inj hhead with rfl; exact ⟨h1, h2⟩
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
      · intro hy
        exact hM.satisfies_clause (cols_mem_kp hy) (by simp) (by simp)
    have hSteps : ∀ s, kSteps s ∈ M ↔ 1 ≤ s ∧ s ≤ m * n := by
      intro s
      constructor
      · intro hs
        rcases hM.exists_support hs with ⟨c, hc, hhead, _, _⟩
        rcases mem_knightProgram_cases hc with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
          ⟨s', h1, h2, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, rfl⟩
        · cases hhead
        · cases hhead
        · rcases kSteps_inj hhead with rfl; exact ⟨h1, h2⟩
        · cases hhead
        · cases hhead
        · cases hhead
      · intro hs
        exact hM.satisfies_clause (steps_mem_kp hs) (by simp) (by simp)
    have hPbnd : ∀ s x y, P s x y →
        (1 ≤ s ∧ s ≤ m * n) ∧ (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n) := by
      intro s x y hp
      rcases hM.exists_support hp with ⟨c, hc, hhead, _, _⟩
      rcases mem_knightProgram_cases hc with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, rfl⟩ | ⟨s', x', y', hs, hx, hy, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, rfl⟩
      · cases hhead
      · cases hhead
      · cases hhead
      · rcases kPick_inj hhead with ⟨rfl, rfl, rfl⟩; exact ⟨hs, hx, hy⟩
      · cases hhead
      · cases hhead
    have hFree : ∀ s x y, kFree s x y ∈ M ↔
        (1 ≤ s ∧ s ≤ m * n) ∧ (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n) ∧ ¬ P s x y := by
      intro s x y
      constructor
      · intro hf
        rcases hM.exists_support hf with ⟨c, hc, hhead, _, hneg⟩
        rcases mem_knightProgram_cases hc with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
          ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨s', x', y', hs, hx, hy, rfl⟩ |
          ⟨_, _, _, _, _, _, rfl⟩
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
        · rcases kFree_inj hhead with ⟨rfl, rfl, rfl⟩
          exact ⟨hs, hx, hy, hneg (kPick s' x' y') (by simp)⟩
        · cases hhead
      · rintro ⟨hs, hx, hy, hnp⟩
        refine hM.satisfies_clause (free_mem_kp hs hx hy) ?_ ?_
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact (hRows x).mpr hx
          · exact (hCols y).mpr hy
          · exact (hSteps s).mpr hs
        · intro b hb
          simp only [List.mem_singleton] at hb
          subst hb
          exact hnp
    have hJumped : ∀ s, kJumped s ∈ M ↔
        ∃ x y, (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n) ∧ (1 ≤ s ∧ s ≤ m * n) ∧ P s x y := by
      intro s
      constructor
      · intro hj
        rcases hM.exists_support hj with ⟨c, hc, hhead, hpos, _⟩
        rcases mem_knightProgram_cases hc with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
          ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
          ⟨s', x', y', hs, hx, hy, rfl⟩
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
        · rcases kJumped_inj hhead with rfl
          exact ⟨x', y', hx, hy, hs, hpos (kPick s' x' y') (by simp)⟩
      · rintro ⟨x, y, hx, hy, hs, hp⟩
        exact hM.satisfies_clause (jump_mem_kp hs hx hy) (by simpa using hp) (by simp)
    refine ⟨P, hPbnd, ?_⟩
    ext a
    rcases a with ⟨p, args⟩
    cases p with
    | rows =>
      have ha : GroundAtom.mk KnightPred.rows args = kRows (args ⟨0, by decide⟩) := by
        change GroundAtom.mk KnightPred.rows args = GroundAtom.mk KnightPred.rows (karg1 _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
      rw [ha, hRows]; rfl
    | cols =>
      have ha : GroundAtom.mk KnightPred.cols args = kCols (args ⟨0, by decide⟩) := by
        change GroundAtom.mk KnightPred.cols args = GroundAtom.mk KnightPred.cols (karg1 _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
      rw [ha, hCols]; rfl
    | steps =>
      have ha : GroundAtom.mk KnightPred.steps args = kSteps (args ⟨0, by decide⟩) := by
        change GroundAtom.mk KnightPred.steps args = GroundAtom.mk KnightPred.steps (karg1 _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
      rw [ha, hSteps]; rfl
    | pick =>
      have ha : GroundAtom.mk KnightPred.pick args =
          kPick (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) (args ⟨2, by decide⟩) := by
        change GroundAtom.mk KnightPred.pick args = GroundAtom.mk KnightPred.pick (karg3 _ _ _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      rw [ha]; rfl
    | free =>
      have ha : GroundAtom.mk KnightPred.free args =
          kFree (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) (args ⟨2, by decide⟩) := by
        change GroundAtom.mk KnightPred.free args = GroundAtom.mk KnightPred.free (karg3 _ _ _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      rw [ha, hFree]; rfl
    | jumped =>
      have ha : GroundAtom.mk KnightPred.jumped args = kJumped (args ⟨0, by decide⟩) := by
        change GroundAtom.mk KnightPred.jumped args = GroundAtom.mk KnightPred.jumped (karg1 _)
        congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
      rw [ha, hJumped]; rfl
  · rintro ⟨P, hPbnd, rfl⟩
    let M := knightModel m n P
    apply isStableModel_of_subset_leastModel_and_isDefiniteModel
    · intro a ha
      have hRowL : ∀ x, 1 ≤ x ∧ x ≤ m → kRows x ∈ leastModel (reduct (knightProgram m n) M) :=
        fun x hx ↦ mem_leastModel_of_reduct (rows_mem_kp hx) (by simp) (by simp)
      have hColL : ∀ y, 1 ≤ y ∧ y ≤ n → kCols y ∈ leastModel (reduct (knightProgram m n) M) :=
        fun y hy ↦ mem_leastModel_of_reduct (cols_mem_kp hy) (by simp) (by simp)
      have hStepL : ∀ s, 1 ≤ s ∧ s ≤ m * n →
          kSteps s ∈ leastModel (reduct (knightProgram m n) M) :=
        fun s hs ↦ mem_leastModel_of_reduct (steps_mem_kp hs) (by simp) (by simp)
      have hPickL : ∀ s x y, P s x y →
          kPick s x y ∈ leastModel (reduct (knightProgram m n) M) := by
        intro s x y hp
        rcases hPbnd s x y hp with ⟨hs, hx, hy⟩
        refine mem_leastModel_of_reduct (pick_mem_kp hs hx hy) ?_ ?_
        · intro b hb hmem
          simp only [List.mem_singleton] at hb
          subst hb
          exact hmem.2.2.2 hp
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact hRowL x hx
          · exact hColL y hy
          · exact hStepL s hs
      rcases a with ⟨p, args⟩
      cases p with
      | rows =>
        have hEq : GroundAtom.mk KnightPred.rows args = kRows (args ⟨0, by decide⟩) := by
          change GroundAtom.mk KnightPred.rows args = GroundAtom.mk KnightPred.rows (karg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
        rw [hEq]; exact hRowL _ ha
      | cols =>
        have hEq : GroundAtom.mk KnightPred.cols args = kCols (args ⟨0, by decide⟩) := by
          change GroundAtom.mk KnightPred.cols args = GroundAtom.mk KnightPred.cols (karg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
        rw [hEq]; exact hColL _ ha
      | steps =>
        have hEq : GroundAtom.mk KnightPred.steps args = kSteps (args ⟨0, by decide⟩) := by
          change GroundAtom.mk KnightPred.steps args = GroundAtom.mk KnightPred.steps (karg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
        rw [hEq]; exact hStepL _ ha
      | pick =>
        have hEq : GroundAtom.mk KnightPred.pick args =
            kPick (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) (args ⟨2, by decide⟩) := by
          change GroundAtom.mk KnightPred.pick args = GroundAtom.mk KnightPred.pick (karg3 _ _ _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        rw [hEq]; exact hPickL _ _ _ ha
      | free =>
        have hEq : GroundAtom.mk KnightPred.free args =
            kFree (args ⟨0, by decide⟩) (args ⟨1, by decide⟩) (args ⟨2, by decide⟩) := by
          change GroundAtom.mk KnightPred.free args = GroundAtom.mk KnightPred.free (karg3 _ _ _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        rw [hEq]
        rcases ha with ⟨hs, hx, hy, hnp⟩
        refine mem_leastModel_of_reduct (free_mem_kp hs hx hy) ?_ ?_
        · intro b hb hmem
          simp only [List.mem_singleton] at hb
          subst hb
          exact hnp hmem
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact hRowL _ hx
          · exact hColL _ hy
          · exact hStepL _ hs
      | jumped =>
        have hEq : GroundAtom.mk KnightPred.jumped args = kJumped (args ⟨0, by decide⟩) := by
          change GroundAtom.mk KnightPred.jumped args = GroundAtom.mk KnightPred.jumped (karg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
        rw [hEq]
        rcases ha with ⟨x, y, hx, hy, hs, hp⟩
        refine mem_leastModel_of_reduct (jump_mem_kp hs hx hy) (by simp) ?_
        intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact hPickL _ x y hp
    · rw [isDefiniteModel_reduct_iff]
      intro c hc hneg hbody
      rcases mem_knightProgram_cases hc with ⟨x, h1, h2, rfl⟩ | ⟨y, h1, h2, rfl⟩ |
        ⟨s, h1, h2, rfl⟩ | ⟨s, x, y, hs, hx, hy, rfl⟩ | ⟨s, x, y, hs, hx, hy, rfl⟩ |
        ⟨s, x, y, hs, hx, hy, rfl⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · change P s x y
        have hnf := hneg (kFree s x y) (by simp)
        by_contra hnp
        exact hnf ⟨hs, hx, hy, hnp⟩
      · exact ⟨hs, hx, hy, hneg (kPick s x y) (by simp)⟩
      · exact ⟨x, y, hx, hy, hs, hbody (kPick s x y) (by simp)⟩

private lemma mem_knightModel_ground_pick (m n : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (s x y : KnightVar) (σ : KnightVar → ℕ) :
    (PredAtom.mk (arity := knightArity) .pick (karg3 (.var s) (.var x) (.var y))).ground σ ∈
      knightModel m n P ↔ P (σ s) (σ x) (σ y) := by
  change P ((Term.var s).eval σ) ((Term.var x).eval σ) ((Term.var y).eval σ) ↔
    P (σ s) (σ x) (σ y)
  simp only [Term.eval_var]

private lemma mem_knightModel_ground_steps (m n : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (s : KnightVar) (σ : KnightVar → ℕ) :
    (PredAtom.mk (arity := knightArity) .steps (karg1 (.var s))).ground σ ∈
      knightModel m n P ↔ 1 ≤ σ s ∧ σ s ≤ m * n := by
  change (1 ≤ (Term.var s).eval σ ∧ (Term.var s).eval σ ≤ m * n) ↔ 1 ≤ σ s ∧ σ s ≤ m * n
  simp only [Term.eval_var]

private lemma mem_knightModel_ground_jumped (m n : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (s : KnightVar) (σ : KnightVar → ℕ) :
    (PredAtom.mk (arity := knightArity) .jumped (karg1 (.var s))).ground σ ∈
      knightModel m n P ↔
      ∃ x y, (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n) ∧
        (1 ≤ σ s ∧ σ s ≤ m * n) ∧ P (σ s) x y := by
  change (∃ x y, (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n) ∧
      (1 ≤ (Term.var s).eval σ ∧ (Term.var s).eval σ ≤ m * n) ∧ P ((Term.var s).eval σ) x y) ↔ _
  simp only [Term.eval_var]

/-- Soundness and completeness of the Section 5.2.2 literal 4-constraint Knight's Tour CaVE
encoding (`main.tex:639–660`) on any `m × n` board with `m * n` steps: the constrained stable
models correspond 1-to-1 with open Knight's tours `τ : Fin (m * n) ≃ Fin m × Fin n`. -/
theorem knightProgram_cave_stableModel_iff (m n : ℕ)
    (M : Set (GroundAtom KnightPred knightArity ℕ)) :
    IsConstrainedStableModel (knightProgram m n) (knightGroundedConstraints m n) M ↔
      ∃ τ : Fin (m * n) ≃ Fin m × Fin n,
        IsKnightsTour m n τ ∧ M = knightModel m n (tourPickRel τ) := by
  have hcon_iff :
      (∀ c ∈ knightGroundedConstraints m n, c.Satisfied M) ↔
        knightSameStepHandler.SatisfiedIn (fun x ↦ (knightDom m n x : Set ℕ)) M ∧
        knightSamePosHandler.SatisfiedIn (fun x ↦ (knightDom m n x : Set ℕ)) M ∧
        knightAllStepsHandler.SatisfiedIn (fun x ↦ (knightDom m n x : Set ℕ)) M ∧
        knightMoveHandler.SatisfiedIn (fun x ↦ (knightDom m n x : Set ℕ)) M := by
    simp only [knightGroundedConstraints, Finset.mem_union]
    rw [grounded_cave_satisfied_iff knightSameStepHandler (knightDom m n) 0 M,
      grounded_cave_satisfied_iff knightSamePosHandler (knightDom m n) 0 M,
      grounded_cave_satisfied_iff knightAllStepsHandler (knightDom m n) 0 M,
      grounded_cave_satisfied_iff knightMoveHandler (knightDom m n) 0 M]
    constructor
    · intro h
      exact ⟨fun c hc ↦ h c (Or.inl (Or.inl (Or.inl hc))),
        fun c hc ↦ h c (Or.inl (Or.inl (Or.inr hc))),
        fun c hc ↦ h c (Or.inl (Or.inr hc)),
        fun c hc ↦ h c (Or.inr hc)⟩
    · rintro ⟨h1, h2, h3, h4⟩ c (((hc | hc) | hc) | hc)
      · exact h1 c hc
      · exact h2 c hc
      · exact h3 c hc
      · exact h4 c hc
  rw [isConstrainedStableModel_iff, hcon_iff, knightProgram_isStableModel_iff]
  constructor
  · rintro ⟨⟨P, hPbnd, rfl⟩, _, hpos, hall, hmove⟩
    rw [ConstraintHandler.satisfiedIn_iff_not_violatedIn,
      ConstraintHandler.violatedIn_iff] at hpos hall hmove
    -- Step 1: Constraint 3 forces every step `i : Fin (m * n)` to pick some square `(x, y)`.
    have hstep_ex : ∀ i : Fin (m * n),
        ∃ p : Fin m × Fin n, P (i.1 + 1) (p.1.1 + 1) (p.2.1 + 1) := by
      intro i
      by_contra hno
      apply hall
      let σ : KnightVar → ℕ := fun _ ↦ i.1 + 1
      refine ⟨σ, ?_, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
      · intro v hv
        have hv' : v = .s1 ∨ v = .s2 := by
          rw [ConstraintHandler.mem_allVars_iff, ConstraintHandler.mem_emitterVars_iff] at hv
          simp only [knightAllStepsHandler, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, PredAtom.mem_vars_iff,
            karg1, Term.vars_var, Verifier.eq_vars] at hv
          rcases hv with (⟨_, rfl⟩ | ⟨_, rfl⟩) | (rfl | rfl) <;> simp
        rcases hv' with rfl | rfl <;> simp [knightDom, σ, Nat.succ_le_of_lt i.2]
      · rw [ConstraintHandler.emittersMatch_iff]
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [knightAllStepsHandler, List.mem_singleton] at he
          subst he
          exact (mem_knightModel_ground_steps m n P .s1 σ).mpr
            ⟨Nat.succ_pos i.1, Nat.succ_le_of_lt i.2⟩
        · intro e he hmem
          simp only [knightAllStepsHandler, List.mem_singleton] at he
          subst he
          rcases (mem_knightModel_ground_jumped m n P .s2 σ).mp hmem with ⟨x, y, hx, hy, _, hp⟩
          have hx' : x - 1 < m := by omega
          have hy' : y - 1 < n := by omega
          have hxy : P (i.1 + 1) ((x - 1) + 1) ((y - 1) + 1) := by
            have hx1 : x - 1 + 1 = x := by omega
            have hy1 : y - 1 + 1 = y := by omega
            rw [hx1, hy1]
            exact hp
          exact hno ⟨(⟨x - 1, hx'⟩, ⟨y - 1, hy'⟩), hxy⟩
      · rw [ConstraintHandler.verifiersHold_eq_true_iff]
        refine ⟨?_, by simp [knightAllStepsHandler]⟩
        intro v hv
        simp only [knightAllStepsHandler, List.mem_singleton] at hv
        subst hv
        exact (Verifier.eval_eq_iff .s1 .s2 σ).mpr rfl
    -- Step 2: Constraint 2 forces distinct steps never to share a square.
    have hpos_inj : ∀ s₁ s₂ x y, P s₁ x y → P s₂ x y → s₁ = s₂ := by
      intro s₁ s₂ x y hp1 hp2
      by_contra hne
      rcases hPbnd s₁ x y hp1 with ⟨hs1, hx, hy⟩
      rcases hPbnd s₂ x y hp2 with ⟨hs2, _, _⟩
      apply hpos
      let σ : KnightVar → ℕ
        | .s1 => s₁ | .x1 => x | .y1 => y | .s2 => s₂ | .x2 => x | .y2 => y
      refine ⟨σ, ?_, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
      · intro v _
        cases v <;> simp [knightDom, σ, hs1, hs2, hx, hy]
      · rw [ConstraintHandler.emittersMatch_iff]
        refine ⟨?_, by simp [knightSamePosHandler]⟩
        intro e he
        simp only [knightSamePosHandler, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact (mem_knightModel_ground_pick m n P .s1 .x1 .y1 σ).mpr hp1
        · exact (mem_knightModel_ground_pick m n P .s2 .x2 .y2 σ).mpr hp2
      · rw [ConstraintHandler.verifiersHold_eq_true_iff]
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [knightSamePosHandler, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact (Verifier.eval_eq_iff .x1 .x2 σ).mpr rfl
          · exact (Verifier.eval_eq_iff .y1 .y2 σ).mpr rfl
        · intro v hv
          simp only [knightSamePosHandler, List.mem_singleton] at hv
          subst hv
          rw [Bool.eq_false_iff, ne_eq, Verifier.eval_eq_iff]
          exact hne
    -- Step 3: Pigeonhole. Picking one square per step gives `Fin (m * n) ≃ Fin m × Fin n`,
    -- forcing every step to pick a unique square even without a stronger Constraint 1.
    classical
    let f : Fin (m * n) → Fin m × Fin n := fun i ↦ Classical.choose (hstep_ex i)
    have hf_spec : ∀ i, P (i.1 + 1) ((f i).1.1 + 1) ((f i).2.1 + 1) :=
      fun i ↦ Classical.choose_spec (hstep_ex i)
    have hf_inj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      have h1 := hpos_inj (i.1 + 1) (j.1 + 1) ((f i).1.1 + 1) ((f i).2.1 + 1)
        (hf_spec i) (hij ▸ hf_spec j)
      omega
    have hcard : Fintype.card (Fin (m * n)) = Fintype.card (Fin m × Fin n) := by
      simp [Fintype.card_prod]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
    let τ : Fin (m * n) ≃ Fin m × Fin n := Equiv.ofBijective f hf_bij
    have hP_eq : P = tourPickRel τ := by
      funext s x y
      apply propext
      constructor
      · intro hp
        rcases hPbnd s x y hp with ⟨hs, hx, hy⟩
        let sq : Fin m × Fin n := (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩)
        let i : Fin (m * n) := τ.symm sq
        have hτi : τ i = sq := τ.apply_symm_apply sq
        have hp' : P (i.1 + 1) x y := by
          have hfi := hf_spec i
          change P (i.1 + 1) ((τ i).1.1 + 1) ((τ i).2.1 + 1) at hfi
          rw [hτi] at hfi
          have hx1 : x - 1 + 1 = x := by omega
          have hy1 : y - 1 + 1 = y := by omega
          simpa [sq, hx1, hy1] using hfi
        have hs_eq : s = i.1 + 1 := hpos_inj s (i.1 + 1) x y hp hp'
        refine ⟨i, hs_eq, ?_, ?_⟩
        · rw [hτi]; change x = x - 1 + 1; omega
        · rw [hτi]; change y = y - 1 + 1; omega
      · rintro ⟨i, rfl, rfl, rfl⟩
        exact hf_spec i
    -- Step 4: Constraint 4 forces consecutive steps of `τ` to satisfy `knightDirections`.
    have htour : IsKnightsTour m n τ := by
      intro s hs
      by_contra hndir
      have hfalse : knightDirections
          ((τ ⟨s, Nat.lt_of_succ_lt hs⟩).1.1 + 1 : ℤ)
          ((τ ⟨s + 1, hs⟩).1.1 + 1 : ℤ)
          ((τ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1 + 1 : ℤ)
          ((τ ⟨s + 1, hs⟩).2.1 + 1 : ℤ) = false :=
        Bool.eq_false_iff.mpr hndir
      apply hmove
      let i₁ : Fin (m * n) := ⟨s, Nat.lt_of_succ_lt hs⟩
      let i₂ : Fin (m * n) := ⟨s + 1, hs⟩
      let σ : KnightVar → ℕ
        | .s1 => i₁.1 + 1 | .x1 => (τ i₁).1.1 + 1 | .y1 => (τ i₁).2.1 + 1
        | .s2 => i₂.1 + 1 | .x2 => (τ i₂).1.1 + 1 | .y2 => (τ i₂).2.1 + 1
      refine ⟨σ, ?_, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
      · intro v _
        cases v <;> simp [knightDom, σ, i₁, i₂, Nat.succ_le_of_lt, Nat.le_of_lt hs,
          Nat.succ_le_of_lt hs]
      · rw [ConstraintHandler.emittersMatch_iff]
        refine ⟨?_, by simp [knightMoveHandler]⟩
        intro e he
        simp only [knightMoveHandler, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact (mem_knightModel_ground_pick m n P .s1 .x1 .y1 σ).mpr
            (by simpa [σ, τ] using hf_spec i₁)
        · exact (mem_knightModel_ground_pick m n P .s2 .x2 .y2 σ).mpr
            (by simpa [σ, τ] using hf_spec i₂)
      · rw [ConstraintHandler.verifiersHold_eq_true_iff]
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [knightMoveHandler, List.mem_singleton] at hv
          subst hv
          rw [Verifier.eval_eq_check]
          simp [nextStepVerifier, σ, i₁, i₂]
        · intro v hv
          simp only [knightMoveHandler, List.mem_singleton] at hv
          subst hv
          rw [Verifier.eval_eq_check]
          simpa [knightDirVerifier, σ, i₁, i₂] using hfalse
    exact ⟨τ, htour, by rw [hP_eq]⟩
  · rintro ⟨τ, htour, rfl⟩
    refine ⟨⟨tourPickRel τ, ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro s x y ⟨i, rfl, rfl, rfl⟩
      exact ⟨⟨Nat.succ_pos _, Nat.succ_le_of_lt i.2⟩,
        ⟨Nat.succ_pos _, Nat.succ_le_of_lt (τ i).1.2⟩,
        ⟨Nat.succ_pos _, Nat.succ_le_of_lt (τ i).2.2⟩⟩
    · -- Constraint 1 satisfied (since every step picks a unique square).
      rw [ConstraintHandler.satisfiedIn_iff_not_violatedIn, ConstraintHandler.violatedIn_iff]
      rintro ⟨σ, _, hvat⟩
      rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
      rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, _⟩
      rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
      have hs : σ .s1 = σ .s2 :=
        (Verifier.eval_eq_iff .s1 .s2 σ).mp
          (hv.1 (Verifier.eq .s1 .s2) (by simp [knightSameStepHandler]))
      have hx : σ .x1 ≠ σ .x2 := by
        intro heq
        have h1 := (Verifier.eval_eq_iff .x1 .x2 σ).mpr heq
        have h2 := hv.2 (Verifier.eq .x1 .x2) (by simp [knightSameStepHandler])
        rw [h1] at h2; cases h2
      have hp1 : tourPickRel τ (σ .s1) (σ .x1) (σ .y1) :=
        (mem_knightModel_ground_pick m n (tourPickRel τ) .s1 .x1 .y1 σ).mp
          (hpos ⟨.pick, karg3 (.var .s1) (.var .x1) (.var .y1)⟩ (by simp [knightSameStepHandler]))
      have hp2 : tourPickRel τ (σ .s2) (σ .x2) (σ .y2) :=
        (mem_knightModel_ground_pick m n (tourPickRel τ) .s2 .x2 .y2 σ).mp
          (hpos ⟨.pick, karg3 (.var .s2) (.var .x2) (.var .y2)⟩ (by simp [knightSameStepHandler]))
      rcases hp1 with ⟨i, hi, hx1, _⟩
      rcases hp2 with ⟨j, hj, hx2, _⟩
      have hij : i = j := Fin.ext (by omega)
      subst hij
      exact hx (hx1.trans hx2.symm)
    · -- Constraint 2 satisfied (since `τ` is injective).
      rw [ConstraintHandler.satisfiedIn_iff_not_violatedIn, ConstraintHandler.violatedIn_iff]
      rintro ⟨σ, _, hvat⟩
      rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
      rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, _⟩
      rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
      have hx : σ .x1 = σ .x2 :=
        (Verifier.eval_eq_iff .x1 .x2 σ).mp
          (hv.1 (Verifier.eq .x1 .x2) (by simp [knightSamePosHandler]))
      have hy : σ .y1 = σ .y2 :=
        (Verifier.eval_eq_iff .y1 .y2 σ).mp
          (hv.1 (Verifier.eq .y1 .y2) (by simp [knightSamePosHandler]))
      have hs : σ .s1 ≠ σ .s2 := by
        intro heq
        have h1 := (Verifier.eval_eq_iff .s1 .s2 σ).mpr heq
        have h2 := hv.2 (Verifier.eq .s1 .s2) (by simp [knightSamePosHandler])
        rw [h1] at h2; cases h2
      have hp1 : tourPickRel τ (σ .s1) (σ .x1) (σ .y1) :=
        (mem_knightModel_ground_pick m n (tourPickRel τ) .s1 .x1 .y1 σ).mp
          (hpos ⟨.pick, karg3 (.var .s1) (.var .x1) (.var .y1)⟩ (by simp [knightSamePosHandler]))
      have hp2 : tourPickRel τ (σ .s2) (σ .x2) (σ .y2) :=
        (mem_knightModel_ground_pick m n (tourPickRel τ) .s2 .x2 .y2 σ).mp
          (hpos ⟨.pick, karg3 (.var .s2) (.var .x2) (.var .y2)⟩ (by simp [knightSamePosHandler]))
      rcases hp1 with ⟨i, hi, hx1, hy1⟩
      rcases hp2 with ⟨j, hj, hx2, hy2⟩
      have hτeq : τ i = τ j := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hij : i = j := τ.injective hτeq
      subst hij
      exact hs (hi.trans hj.symm)
    · -- Constraint 3 satisfied (every step `1..m*n` jumps).
      rw [ConstraintHandler.satisfiedIn_iff_not_violatedIn, ConstraintHandler.violatedIn_iff]
      rintro ⟨σ, _, hvat⟩
      rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
      rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, hneg⟩
      rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
      have hs : σ .s1 = σ .s2 :=
        (Verifier.eval_eq_iff .s1 .s2 σ).mp
          (hv.1 (Verifier.eq .s1 .s2) (by simp [knightAllStepsHandler]))
      have hstep : 1 ≤ σ .s1 ∧ σ .s1 ≤ m * n :=
        (mem_knightModel_ground_steps m n (tourPickRel τ) .s1 σ).mp
          (hpos ⟨.steps, karg1 (.var .s1)⟩ (by simp [knightAllStepsHandler]))
      have hnj : ¬ ∃ x y, (1 ≤ x ∧ x ≤ m) ∧ (1 ≤ y ∧ y ≤ n) ∧
          (1 ≤ σ .s2 ∧ σ .s2 ≤ m * n) ∧ tourPickRel τ (σ .s2) x y := fun h ↦
        hneg ⟨.jumped, karg1 (.var .s2)⟩ (by simp [knightAllStepsHandler])
          ((mem_knightModel_ground_jumped m n (tourPickRel τ) .s2 σ).mpr h)
      let i : Fin (m * n) := ⟨σ .s1 - 1, by omega⟩
      apply hnj
      refine ⟨(τ i).1.1 + 1, (τ i).2.1 + 1,
        ⟨Nat.succ_pos _, Nat.succ_le_of_lt (τ i).1.2⟩,
        ⟨Nat.succ_pos _, Nat.succ_le_of_lt (τ i).2.2⟩,
        hs ▸ hstep, i, ?_, rfl, rfl⟩
      change σ .s2 = (σ .s1 - 1) + 1
      omega
    · -- Constraint 4 satisfied (from `htour`).
      rw [ConstraintHandler.satisfiedIn_iff_not_violatedIn, ConstraintHandler.violatedIn_iff]
      rintro ⟨σ, _, hvat⟩
      rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
      rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, _⟩
      rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
      have hnext : σ .s2 = σ .s1 + 1 := by
        have h1 := hv.1 nextStepVerifier (by simp [knightMoveHandler])
        rw [Verifier.eval_eq_check] at h1
        simpa [nextStepVerifier] using h1
      have hndir : knightDirections (σ .x1 : ℤ) (σ .x2 : ℤ) (σ .y1 : ℤ) (σ .y2 : ℤ) = false := by
        have h2 := hv.2 knightDirVerifier (by simp [knightMoveHandler])
        rw [Verifier.eval_eq_check] at h2
        simpa [knightDirVerifier] using h2
      have hp1 : tourPickRel τ (σ .s1) (σ .x1) (σ .y1) :=
        (mem_knightModel_ground_pick m n (tourPickRel τ) .s1 .x1 .y1 σ).mp
          (hpos ⟨.pick, karg3 (.var .s1) (.var .x1) (.var .y1)⟩ (by simp [knightMoveHandler]))
      have hp2 : tourPickRel τ (σ .s2) (σ .x2) (σ .y2) :=
        (mem_knightModel_ground_pick m n (tourPickRel τ) .s2 .x2 .y2 σ).mp
          (hpos ⟨.pick, karg3 (.var .s2) (.var .x2) (.var .y2)⟩ (by simp [knightMoveHandler]))
      rcases hp1 with ⟨i, hi, hx1, hy1⟩
      rcases hp2 with ⟨j, hj, hx2, hy2⟩
      have hjval : j.1 = i.1 + 1 := by omega
      have hlt : i.1 + 1 < m * n := hjval ▸ j.2
      have hgood := htour i.1 hlt
      have hij : (⟨i.1 + 1, hlt⟩ : Fin (m * n)) = j := Fin.ext hjval.symm
      rw [hij] at hgood
      have hi' : (⟨i.1, Nat.lt_of_succ_lt hlt⟩ : Fin (m * n)) = i := rfl
      rw [hi'] at hgood
      rw [hx1, hx2, hy1, hy2] at hndir
      simp [hgood] at hndir

/-- Formalization-note witness (`main.tex:642–643`): Constraint 1 alone, written with the
conjunction `[(= s1 s2) (not (= x1 x2)) (not (= y1 y2))]`, does not reject an assignment that
picks two distinct squares `(1, 1)` and `(1, 2)` in the same row at step 1. (In the full `m × n`
program, Constraints 2 and 3 enforce step-uniqueness by pigeonhole.) -/
theorem knightSameStepHandler_same_row_counterexample :
    let P : ℕ → ℕ → ℕ → Prop := fun s x y ↦ s = 1 ∧ x = 1 ∧ (y = 1 ∨ y = 2)
    knightSameStepHandler.Satisfied (knightModel 5 5 P) := by
  intro P
  rw [ConstraintHandler.satisfied_iff_not_violated, ConstraintHandler.violated_iff]
  rintro ⟨σ, hvat⟩
  rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
  rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, _⟩
  rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
  have hxne : σ .x1 ≠ σ .x2 := by
    intro heq
    have h1 := (Verifier.eval_eq_iff .x1 .x2 σ).mpr heq
    have h2 := hv.2 (Verifier.eq .x1 .x2) (by simp [knightSameStepHandler])
    rw [h1] at h2; cases h2
  have hp1 : P (σ .s1) (σ .x1) (σ .y1) :=
    (mem_knightModel_ground_pick 5 5 P .s1 .x1 .y1 σ).mp
      (hpos ⟨.pick, karg3 (.var .s1) (.var .x1) (.var .y1)⟩ (by simp [knightSameStepHandler]))
  have hp2 : P (σ .s2) (σ .x2) (σ .y2) :=
    (mem_knightModel_ground_pick 5 5 P .s2 .x2 .y2 σ).mp
      (hpos ⟨.pick, karg3 (.var .s2) (.var .x2) (.var .y2)⟩ (by simp [knightSameStepHandler]))
  exact hxne (hp1.2.1.trans hp2.2.1.symm)

/-! ### Chessboard parity, Query 3 impossibility, and Query 1–2 verification (`main.tex:667–730`) -/

/-- Chessboard parity invariant on the `5 × 5` board: in every open Knight's tour `τ`,
the coordinate sum `(x + y) % 2` equals the 0-indexed step parity `s % 2` (so every odd 1-indexed
step lands on an even-sum square and every even 1-indexed step lands on an odd-sum square). -/
theorem knightsTour_five_parity {τ : Fin 25 ≃ Fin 5 × Fin 5} (h : IsKnightsTour 5 5 τ)
    (i : Fin 25) :
    ((τ i).1.1 + (τ i).2.1) % 2 = i.1 % 2 := by
  have hstep : ∀ s : ℕ, (hs : s < 25) →
      ((τ ⟨s, hs⟩).1.1 + (τ ⟨s, hs⟩).2.1) % 2 =
        (((τ ⟨0, by decide⟩).1.1 + (τ ⟨0, by decide⟩).2.1) + s) % 2 := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hmove := h s hs
      have hpar := knightDirections_parity hmove
      have hprev := ih (Nat.lt_of_succ_lt hs)
      omega
  have hstart : ((τ ⟨0, by decide⟩).1.1 + (τ ⟨0, by decide⟩).2.1) % 2 = 0 := by
    by_contra hne
    have h1 : ((τ ⟨0, by decide⟩).1.1 + (τ ⟨0, by decide⟩).2.1) % 2 = 1 := by omega
    let evenSteps : Finset (Fin 25) := Finset.univ.filter fun j : Fin 25 ↦ j.1 % 2 = 0
    let oddSquares : Finset (Fin 5 × Fin 5) :=
      Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ (p.1.1 + p.2.1) % 2 = 1
    have hsub : evenSteps.image τ ⊆ oddSquares := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      have hj0 : j.1 % 2 = 0 := (Finset.mem_filter.mp hj).2
      have hpar := hstep j.1 j.2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change ((τ ⟨j.1, j.2⟩).1.1 + (τ ⟨j.1, j.2⟩).2.1) % 2 = 1
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ τ.injective] at hle
    have hcard_e : evenSteps.card = 13 := by decide
    have hcard_o : oddSquares.card = 12 := by decide
    omega
  have hi := hstep i.1 i.2
  change ((τ ⟨i.1, i.2⟩).1.1 + (τ ⟨i.1, i.2⟩).2.1) % 2 = i.1 % 2
  omega

/-- Query 3 impossibility (`main.tex:712–729`): placing `(4, 1)` (0-indexed `(3, 0)`) at step 13
(0-indexed `12`) violates the `5 × 5` chessboard parity invariant, so no Knight's tour exists. -/
theorem knightsTour_query3_impossible :
    ¬ ∃ τ : Fin 25 ≃ Fin 5 × Fin 5,
        IsKnightsTour 5 5 τ ∧ τ ⟨12, by decide⟩ = (⟨3, by decide⟩, ⟨0, by decide⟩) := by
  rintro ⟨τ, htour, h12⟩
  have hpar := knightsTour_five_parity htour ⟨12, by decide⟩
  rw [h12] at hpar
  simp at hpar

/-- Explicit 0-indexed coordinates of Query 1's $5 \times 5$ tour (`main.tex:684–685`). -/
def knightQuery1List : List (Fin 5 × Fin 5) :=
  [(0, 0), (1, 2), (2, 0), (0, 1), (1, 3),
   (3, 4), (2, 2), (4, 1), (3, 3), (1, 4),
   (0, 2), (1, 0), (3, 1), (4, 3), (2, 4),
   (0, 3), (1, 1), (3, 0), (4, 2), (2, 1),
   (4, 0), (3, 2), (4, 4), (2, 3), (0, 4)]

/-- Explicit 0-indexed coordinates of Query 2's $5 \times 5$ tour (`main.tex:705–706`). -/
def knightQuery2List : List (Fin 5 × Fin 5) :=
  [(0, 0), (1, 2), (0, 4), (2, 3), (0, 2),
   (1, 0), (3, 1), (4, 3), (2, 4), (0, 3),
   (1, 1), (3, 0), (2, 2), (1, 4), (3, 3),
   (4, 1), (2, 0), (0, 1), (1, 3), (3, 4),
   (4, 2), (2, 1), (4, 0), (3, 2), (4, 4)]

private noncomputable def tourOfList {m n : ℕ} (l : List (Fin m × Fin n))
    (hlen : l.length = m * n) (hnodup : l.Nodup) : Fin (m * n) ≃ Fin m × Fin n :=
  let f : Fin (m * n) → Fin m × Fin n := fun i ↦ l[i.1]'(by rw [hlen]; exact i.2)
  have hinj : Function.Injective f := fun i j hij ↦ by
    apply Fin.ext
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i.1, by rw [hlen]; exact i.2⟩) (a₂ := ⟨j.1, by rw [hlen]; exact j.2⟩) hij
    exact Fin.mk.inj hidx
  have hcard : Fintype.card (Fin (m * n)) = Fintype.card (Fin m × Fin n) := by
    simp [Fintype.card_prod]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private def checkTourList {m n : ℕ} : List (Fin m × Fin n) → Bool
  | [] | [_] => true
  | p :: q :: rest =>
      knightDirections (p.1.1 + 1 : ℤ) (q.1.1 + 1 : ℤ) (p.2.1 + 1 : ℤ) (q.2.1 + 1 : ℤ) &&
      checkTourList (q :: rest)

private lemma checkTourList_spec {m n : ℕ} :
    ∀ (l : List (Fin m × Fin n)), checkTourList l = true →
      ∀ (s : ℕ) (hs : s + 1 < l.length),
        knightDirections
          ((l[s]'(Nat.lt_of_succ_lt hs)).1.1 + 1 : ℤ)
          ((l[s + 1]'hs).1.1 + 1 : ℤ)
          ((l[s]'(Nat.lt_of_succ_lt hs)).2.1 + 1 : ℤ)
          ((l[s + 1]'hs).2.1 + 1 : ℤ) = true
  | [], _, s, hs => by simp at hs
  | [_], _, s, hs => by simp at hs
  | p :: q :: rest, h, 0, _ => by
      simp only [checkTourList, Bool.and_eq_true] at h
      exact h.1
  | p :: q :: rest, h, s + 1, hs => by
      simp only [checkTourList, Bool.and_eq_true] at h
      exact checkTourList_spec (q :: rest) h.2 s (by simp only [List.length_cons] at hs ⊢; omega)

private lemma isKnightsTour_of_list {m n : ℕ} (l : List (Fin m × Fin n))
    (hlen : l.length = m * n) (hnodup : l.Nodup) (hsteps : checkTourList l = true) :
    IsKnightsTour m n (tourOfList l hlen hnodup) := fun s hs ↦
  checkTourList_spec l hsteps s (by rw [hlen]; exact hs)

/-- Verification of Query 1 (`main.tex:684–685`): the printed 25-step path is a valid `5 × 5`
Knight's tour starting at `(1, 1)` and induces a constrained stable model of `knightProgram 5 5`. -/
theorem knightsTour_query1_valid :
    ∃ τ : Fin 25 ≃ Fin 5 × Fin 5,
      IsKnightsTour 5 5 τ ∧
      τ ⟨0, by decide⟩ = (0, 0) ∧
      IsConstrainedStableModel (knightProgram 5 5) (knightGroundedConstraints 5 5)
        (knightModel 5 5 (tourPickRel (m := 5) (n := 5) τ)) := by
  have hlen : knightQuery1List.length = 25 := by decide
  have hnodup : knightQuery1List.Nodup := by decide
  have hsteps : checkTourList knightQuery1List = true := by decide
  have htour : IsKnightsTour 5 5 (tourOfList knightQuery1List hlen hnodup) :=
    isKnightsTour_of_list knightQuery1List hlen hnodup hsteps
  refine ⟨tourOfList knightQuery1List hlen hnodup, htour, rfl, ?_⟩
  exact (knightProgram_cave_stableModel_iff 5 5 _).mpr ⟨_, htour, rfl⟩

/-- Verification of Query 2 (`main.tex:705–706`): the printed 25-step path is a valid `5 × 5`
Knight's tour matching the fixed partial-answer steps `3, 4, 7, 8, 9, 12, 13, 14, 19, 20, 21`. -/
theorem knightsTour_query2_valid :
    ∃ τ : Fin 25 ≃ Fin 5 × Fin 5,
      IsKnightsTour 5 5 τ ∧
      τ ⟨2, by decide⟩ = (0, 4) ∧ τ ⟨3, by decide⟩ = (2, 3) ∧
      τ ⟨6, by decide⟩ = (3, 1) ∧ τ ⟨7, by decide⟩ = (4, 3) ∧
      τ ⟨8, by decide⟩ = (2, 4) ∧ τ ⟨11, by decide⟩ = (3, 0) ∧
      τ ⟨12, by decide⟩ = (2, 2) ∧ τ ⟨13, by decide⟩ = (1, 4) ∧
      τ ⟨18, by decide⟩ = (1, 3) ∧ τ ⟨19, by decide⟩ = (3, 4) ∧
      τ ⟨20, by decide⟩ = (4, 2) := by
  have hlen : knightQuery2List.length = 25 := by decide
  have hnodup : knightQuery2List.Nodup := by decide
  have hsteps : checkTourList knightQuery2List = true := by decide
  have htour : IsKnightsTour 5 5 (tourOfList knightQuery2List hlen hnodup) :=
    isKnightsTour_of_list knightQuery2List hlen hnodup hsteps
  exact ⟨tourOfList knightQuery2List hlen hnodup, htour,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Minimum viable square chessboard (`main.tex:626`) -/

private def comp4 (p : Fin 4 × Fin 4) : Option (Fin 6) :=
  match p.1.1, p.2.1 with
  | 0, 0 => some 0
  | 3, 3 => some 1
  | 0, 3 => some 2
  | 3, 0 => some 3
  | 0, 1 | 2, 0 | 3, 2 | 1, 3 => some 4
  | 1, 0 | 0, 2 | 2, 3 | 3, 1 => some 5
  | _, _ => none

private lemma comp4_knight_eq :
    ∀ p q : Fin 4 × Fin 4,
      knightDirections (p.1.1 + 1 : ℤ) (q.1.1 + 1 : ℤ) (p.2.1 + 1 : ℤ) (q.2.1 + 1 : ℤ) = true →
      ∀ c₁ c₂ : Fin 6, comp4 p = some c₁ → comp4 q = some c₂ → c₁ = c₂ := by
  decide

private lemma knightsTour_four_impossible :
    ¬ ∃ τ : Fin 16 ≃ Fin 4 × Fin 4, IsKnightsTour 4 4 τ := by
  rintro ⟨τ, htour⟩
  have hnonempty :
      ∀ c : Fin 6, (Finset.univ.filter fun i : Fin 16 ↦ comp4 (τ i) = some c).Nonempty := by
    intro c
    have hex_sq : ∃ p : Fin 4 × Fin 4, comp4 p = some c := by
      rcases c with ⟨k, hk⟩
      match k, hk with
      | 0, _ => exact ⟨(0, 0), rfl⟩
      | 1, _ => exact ⟨(3, 3), rfl⟩
      | 2, _ => exact ⟨(0, 3), rfl⟩
      | 3, _ => exact ⟨(3, 0), rfl⟩
      | 4, _ => exact ⟨(0, 1), rfl⟩
      | 5, _ => exact ⟨(1, 0), rfl⟩
    rcases hex_sq with ⟨p, hp⟩
    refine ⟨τ.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [τ.apply_symm_apply]
    exact hp
  let first (c : Fin 6) : Fin 16 :=
    (Finset.univ.filter fun i : Fin 16 ↦ comp4 (τ i) = some c).min' (hnonempty c)
  have hfirst_mem : ∀ c : Fin 6, comp4 (τ (first c)) = some c := fun c ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ (hnonempty c))).2
  have hfirst_le : ∀ c : Fin 6, ∀ i : Fin 16, comp4 (τ i) = some c → first c ≤ i :=
    fun c i hi ↦ Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hfirst_inj : Function.Injective first := by
    intro c₁ c₂ heq
    have h1 := hfirst_mem c₁
    have h2 := hfirst_mem c₂
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  let posComps : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 ↦ 0 < (first c).1
  let center : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ comp4 p = none
  have hpos_card : 5 ≤ posComps.card := by
    have hzero_le : (Finset.univ.filter fun c : Fin 6 ↦ (first c).1 = 0).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c₁ hc₁ c₂ hc₂
      have h1 : (first c₁).1 = 0 := (Finset.mem_filter.mp hc₁).2
      have h2 : (first c₂).1 = 0 := (Finset.mem_filter.mp hc₂).2
      exact hfirst_inj (Fin.ext (h1.trans h2.symm))
    have hsplit :
        posComps.card + (Finset.univ.filter fun c : Fin 6 ↦ (first c).1 = 0).card = 6 := by
      have hdisj : Disjoint posComps (Finset.univ.filter fun c : Fin 6 ↦ (first c).1 = 0) := by
        rw [Finset.disjoint_filter]
        intro c _ hpos0 hzero0
        omega
      have hunion :
          posComps ∪ (Finset.univ.filter fun c : Fin 6 ↦ (first c).1 = 0) = Finset.univ := by
        ext c
        simp only [posComps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      decide
    omega
  -- Map each `c ∈ posComps` to the preceding square `τ (first c - 1)`, which must lie in `center`.
  let prevSq (c : Fin 6) : Fin 4 × Fin 4 :=
    τ ⟨(first c).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (first c).2⟩
  have hprev_mem : ∀ c ∈ posComps, prevSq c ∈ center := by
    intro c hc
    have hpos0 : 0 < (first c).1 := (Finset.mem_filter.mp hc).2
    have hs : (first c).1 - 1 + 1 < 16 := by have := (first c).2; omega
    have hmove := htour ((first c).1 - 1) hs
    have hstep_eq : (⟨(first c).1 - 1 + 1, hs⟩ : Fin 16) = first c := Fin.ext (by dsimp; omega)
    rw [hstep_eq] at hmove
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases hprev : comp4 (prevSq c) with
    | none => rfl
    | some c' =>
      have hc'eq : c' = c :=
        comp4_knight_eq (prevSq c) (τ (first c)) hmove c' c hprev (hfirst_mem c)
      rw [hc'eq] at hprev
      have hle := hfirst_le c ⟨(first c).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (first c).2⟩
        hprev
      have : (first c).1 ≤ (first c).1 - 1 := hle
      omega
  have hprev_inj : Set.InjOn prevSq (posComps : Set (Fin 6)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have h1 : 0 < (first c₁).1 := (Finset.mem_filter.mp hc₁).2
    have h2 : 0 < (first c₂).1 := (Finset.mem_filter.mp hc₂).2
    have hfin := τ.injective heq
    have hval : (first c₁).1 - 1 = (first c₂).1 - 1 := congrArg Fin.val hfin
    exact hfirst_inj (Fin.ext (by omega))
  have hle_center : posComps.card ≤ center.card := by
    rw [← Finset.card_image_of_injOn hprev_inj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hprev_mem)
  have hcenter_card : center.card = 4 := by decide
  omega

/-- Minimum viable nontrivial square chessboard theorem (`main.tex:626`): no open Knight's tour
exists on a `2 × 2`, `3 × 3`, or `4 × 4` chessboard, while a `5 × 5` chessboard admits one. -/
theorem knightsTour_min_square_board :
    (¬ ∃ τ : Fin 4 ≃ Fin 2 × Fin 2, IsKnightsTour 2 2 τ) ∧
    (¬ ∃ τ : Fin 9 ≃ Fin 3 × Fin 3, IsKnightsTour 3 3 τ) ∧
    (¬ ∃ τ : Fin 16 ≃ Fin 4 × Fin 4, IsKnightsTour 4 4 τ) ∧
    (∃ τ : Fin 25 ≃ Fin 5 × Fin 5, IsKnightsTour 5 5 τ) := by
  refine ⟨?_, ?_, knightsTour_four_impossible, ?_⟩
  · rintro ⟨τ, htour⟩
    have h0 := htour 0 (by decide)
    have hno : ∀ p q : Fin 2 × Fin 2,
        knightDirections (p.1.1 + 1 : ℤ) (q.1.1 + 1 : ℤ) (p.2.1 + 1 : ℤ) (q.2.1 + 1 : ℤ) =
          false := by
      decide
    rw [hno] at h0
    cases h0
  · rintro ⟨τ, htour⟩
    let c : Fin 3 × Fin 3 := (⟨1, by decide⟩, ⟨1, by decide⟩)
    let i := τ.symm c
    have hcenter_iso : ∀ q : Fin 3 × Fin 3,
        knightDirections (c.1.1 + 1 : ℤ) (q.1.1 + 1 : ℤ) (c.2.1 + 1 : ℤ) (q.2.1 + 1 : ℤ) =
          false ∧
        knightDirections (q.1.1 + 1 : ℤ) (c.1.1 + 1 : ℤ) (q.2.1 + 1 : ℤ) (c.2.1 + 1 : ℤ) =
          false := by
      decide
    by_cases hlt : i.1 + 1 < 9
    · have hm := htour i.1 hlt
      have hi : (⟨i.1, Nat.lt_of_succ_lt hlt⟩ : Fin 9) = i := rfl
      rw [hi, τ.apply_symm_apply] at hm
      rw [(hcenter_iso _).1] at hm
      cases hm
    · have hgt : 0 < i.1 := by have := i.2; omega
      have hlt' : i.1 - 1 + 1 < 9 := by have := i.2; omega
      have hm := htour (i.1 - 1) hlt'
      have hi : (⟨i.1 - 1 + 1, hlt'⟩ : Fin 9) = i := Fin.ext (by dsimp only; omega)
      rw [hi, τ.apply_symm_apply] at hm
      rw [(hcenter_iso _).2] at hm
      cases hm
  · rcases knightsTour_query1_valid with ⟨τ, htour, _, _⟩
    exact ⟨τ, htour⟩

end Papers.arxiv_2607_21207

end
