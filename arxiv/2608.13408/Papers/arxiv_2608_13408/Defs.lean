module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Carfagna, Giovanni Manzini,
   "Solving Square-Submatrix Equation Systems", arXiv:2608.13408,
   https://arxiv.org/abs/2608.13408. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Square-Submatrix Equation Systems: Core Definitions and Position/Equation Graphs

Formalizes the foundational definitions of Section 2 (`sec:notation`) and Section 3 of
*Solving Square-Submatrix Equation Systems* (`arXiv:2608.13408` by Lorenzo Carfagna and
Giovanni Manzini):

* Untyped square submatrix equations (`Equation`), solution predicates (`IsSolution`), position
  graph `posGraph` ($G_{pos}(E)$), generic solution `genericSolution` ($\Phi(E)$), universal
  symbol-remapping property, and system equivalence `Equiv` ($E \equiv E'$).
* Typed square submatrix equations (`TypedEquation`) with anticlockwise corner indexing
  `0, 1, 2, 3` starting from top-left, typed equation multigraph endpoints `typedEnds`
  ($G_{eq}(E)$), type-$t$ slices `typeSlice`, and `IsTypeAcyclic` via
  `Cslib.Multigraph.IsAcyclic`.
* Sub-square extraction `TypedEquation.subSquare` in anchor-relative coordinates, enabling
  uniform corner-independent geometric reasoning across all four types.
* Base-16 $k$-special integers `IsKSpecial` ($\mathbb{S}_k$), bounded set `specialSet`
  ($\mathbb{S}_k^n$), repeated hexadecimal digits `repDigit`, and $k$-short / $k$-special
  equations and systems (`IsKShort`, `IsKSpecialEq`, `SysIsKShort`, `SysIsKSpecial`).
* Concrete verification of Example 1 (`ex:gpos`, Figure 1): the $4 \times 4$ system
  $\{e_A, e_B\}$ has 8 position-graph edges and 8 connected components.

All declarations live in `namespace Papers.arxiv_2608_13408` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_13408

open Finset

/-! ## Untyped Square Submatrix Equation Systems (Section 2, Definition 1) -/

/-- A square submatrix equation `(r₁, c₁, r₂, c₂, len)` on an `m × n` matrix, constraining
`A[r₁..r₁+len-1][c₁..c₁+len-1] = A[r₂..r₂+len-1][c₂..c₂+len-1]` with `1 ≤ len` and both
squares lying inside `[m] × [n]` (`main.tex:130-134`). -/
@[ext]
structure Equation (m n : ℕ) where
  /-- Top-left row index of the first square. -/
  r₁ : ℕ
  /-- Top-left column index of the first square. -/
  c₁ : ℕ
  /-- Top-left row index of the second square. -/
  r₂ : ℕ
  /-- Top-left column index of the second square. -/
  c₂ : ℕ
  /-- Side length of both squares. -/
  len : ℕ
  /-- Positive side length (`1 ≤ len`). -/
  len_pos : 0 < len
  /-- First square rows fit within `[m]`. -/
  r₁_bound : r₁ + len ≤ m
  /-- First square columns fit within `[n]`. -/
  c₁_bound : c₁ + len ≤ n
  /-- Second square rows fit within `[m]`. -/
  r₂_bound : r₂ + len ≤ m
  /-- Second square columns fit within `[n]`. -/
  c₂_bound : c₂ + len ≤ n
  deriving DecidableEq

/-- A matrix `A` satisfies equation `e` iff the two `e.len × e.len` submatrices match
entrywise (`main.tex:131`). -/
def Equation.Satisfies {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α)
    (e : Equation m n) : Prop :=
  ∀ (dr dc : ℕ) (hdr : dr < e.len) (hdc : dc < e.len),
    A ⟨e.r₁ + dr, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdr e.r₁) e.r₁_bound⟩
      ⟨e.c₁ + dc, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdc e.c₁) e.c₁_bound⟩ =
    A ⟨e.r₂ + dr, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdr e.r₂) e.r₂_bound⟩
      ⟨e.c₂ + dc, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdc e.c₂) e.c₂_bound⟩

/-- Characterization of `Equation.Satisfies`. -/
theorem Equation.satisfies_iff {m n : ℕ} {α : Type*} {A : Matrix (Fin m) (Fin n) α}
    {e : Equation m n} :
    e.Satisfies A ↔
      ∀ (dr dc : ℕ) (hdr : dr < e.len) (hdc : dc < e.len),
        A ⟨e.r₁ + dr, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdr e.r₁) e.r₁_bound⟩
          ⟨e.c₁ + dc, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdc e.c₁) e.c₁_bound⟩ =
        A ⟨e.r₂ + dr, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdr e.r₂) e.r₂_bound⟩
          ⟨e.c₂ + dc, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdc e.c₂) e.c₂_bound⟩ :=
  Iff.rfl

/-- A matrix `A` is a solution of an SSES `E` iff it satisfies every equation in `E`
(`main.tex:133`). -/
def IsSolution {m n : ℕ} {α : Type*} (E : Finset (Equation m n))
    (A : Matrix (Fin m) (Fin n) α) : Prop :=
  ∀ e ∈ E, e.Satisfies A

/-- Characterization of `IsSolution`. -/
theorem isSolution_iff {m n : ℕ} {α : Type*} {E : Finset (Equation m n)}
    {A : Matrix (Fin m) (Fin n) α} :
    IsSolution E A ↔ ∀ e ∈ E, e.Satisfies A := Iff.rfl

/-- Single-equation cell-matching relation: `p` and `q` are paired at some offset `(dr, dc)`
inside `e` (in either direction). -/
def Equation.Pairs {m n : ℕ} (e : Equation m n) (p q : Fin m × Fin n) : Prop :=
  ∃ dr dc : ℕ, dr < e.len ∧ dc < e.len ∧
    ((p.1.val = e.r₁ + dr ∧ p.2.val = e.c₁ + dc ∧
      q.1.val = e.r₂ + dr ∧ q.2.val = e.c₂ + dc) ∨
     (p.1.val = e.r₂ + dr ∧ p.2.val = e.c₂ + dc ∧
      q.1.val = e.r₁ + dr ∧ q.2.val = e.c₁ + dc))

/-- Characterization of `Equation.Pairs`. -/
theorem Equation.pairs_iff {m n : ℕ} {e : Equation m n} {p q : Fin m × Fin n} :
    e.Pairs p q ↔
      ∃ dr dc : ℕ, dr < e.len ∧ dc < e.len ∧
        ((p.1.val = e.r₁ + dr ∧ p.2.val = e.c₁ + dc ∧
          q.1.val = e.r₂ + dr ∧ q.2.val = e.c₂ + dc) ∨
         (p.1.val = e.r₂ + dr ∧ p.2.val = e.c₂ + dc ∧
          q.1.val = e.r₁ + dr ∧ q.2.val = e.c₁ + dc)) :=
  Iff.rfl

/-- Decidability of `Equation.Pairs`. -/
instance Equation.instDecidablePairs {m n : ℕ} (e : Equation m n) (p q : Fin m × Fin n) :
    Decidable (e.Pairs p q) :=
  decidable_of_iff
    (∃ dr : Fin e.len, ∃ dc : Fin e.len,
      (p.1.val = e.r₁ + dr.val ∧ p.2.val = e.c₁ + dc.val ∧
       q.1.val = e.r₂ + dr.val ∧ q.2.val = e.c₂ + dc.val) ∨
      (p.1.val = e.r₂ + dr.val ∧ p.2.val = e.c₂ + dc.val ∧
       q.1.val = e.r₁ + dr.val ∧ q.2.val = e.c₁ + dc.val))
    (by
      constructor
      · rintro ⟨⟨dr, hdr⟩, ⟨dc, hdc⟩, h⟩; exact ⟨dr, dc, hdr, hdc, h⟩
      · rintro ⟨dr, dc, hdr, hdc, h⟩; exact ⟨⟨dr, hdr⟩, ⟨dc, hdc⟩, h⟩)

/-- Symmetry of `Equation.Pairs`. -/
theorem Equation.Pairs.symm {m n : ℕ} {e : Equation m n} {p q : Fin m × Fin n}
    (h : e.Pairs p q) : e.Pairs q p := by
  rcases h with ⟨dr, dc, hdr, hdc, h1 | h2⟩
  · exact ⟨dr, dc, hdr, hdc, Or.inr ⟨h1.2.2.1, h1.2.2.2, h1.1, h1.2.1⟩⟩
  · exact ⟨dr, dc, hdr, hdc, Or.inl ⟨h2.2.2.1, h2.2.2.2, h2.1, h2.2.1⟩⟩

/-- The undirected position graph `G_{pos}(E)` on `[m] × [n]` whose edges connect distinct
positions equated by some equation in `E` (`main.tex:137-138`). -/
def posGraph {m n : ℕ} (E : Finset (Equation m n)) : SimpleGraph (Fin m × Fin n) where
  Adj p q := p ≠ q ∧ ∃ e ∈ E, e.Pairs p q
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨e, he, hp⟩ := h.2; ⟨e, he, hp.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `posGraph E`. -/
theorem posGraph_adj_iff {m n : ℕ} {E : Finset (Equation m n)} {p q : Fin m × Fin n} :
    (posGraph E).Adj p q ↔ p ≠ q ∧ ∃ e ∈ E, e.Pairs p q := Iff.rfl

/-- Decidable adjacency for `posGraph E`. -/
instance instDecidableRelPosGraphAdj {m n : ℕ} (E : Finset (Equation m n)) :
    DecidableRel (posGraph E).Adj := fun p q =>
  decidable_of_iff (p ≠ q ∧ ∃ e ∈ E, e.Pairs p q) posGraph_adj_iff.symm

/-- Monotonicity of `posGraph` with respect to equation-set inclusion. -/
theorem posGraph_mono {m n : ℕ} {E₁ E₂ : Finset (Equation m n)} (h : E₁ ⊆ E₂) :
    posGraph E₁ ≤ posGraph E₂ := by
  intro p q hpq
  rw [posGraph_adj_iff] at hpq ⊢
  rcases hpq with ⟨hne, e, he, hp⟩
  exact ⟨hne, e, h he, hp⟩

/-- `posGraph` turns finite unions of equation systems into graph suprema. -/
theorem posGraph_union {m n : ℕ} (E₁ E₂ : Finset (Equation m n)) :
    posGraph (E₁ ∪ E₂) = posGraph E₁ ⊔ posGraph E₂ := by
  ext p q
  simp only [posGraph_adj_iff, SimpleGraph.sup_adj, mem_union]
  constructor
  · rintro ⟨hne, e, he | he, hp⟩
    · exact Or.inl ⟨hne, e, he, hp⟩
    · exact Or.inr ⟨hne, e, he, hp⟩
  · rintro (⟨hne, e, he, hp⟩ | ⟨hne, e, he, hp⟩)
    · exact ⟨hne, e, Or.inl he, hp⟩
    · exact ⟨hne, e, Or.inr he, hp⟩

/-- A matrix satisfies `e` iff it is constant along every pair equated by `e`. -/
theorem Equation.satisfies_iff_pairs {m n : ℕ} {α : Type*} {A : Matrix (Fin m) (Fin n) α}
    {e : Equation m n} :
    e.Satisfies A ↔ ∀ p q, e.Pairs p q → A p.1 p.2 = A q.1 q.2 := by
  constructor
  · intro h p q ⟨dr, dc, hdr, hdc, hcase⟩
    have hsat := h dr dc hdr hdc
    have hr1 : e.r₁ + dr < m := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdr e.r₁) e.r₁_bound
    have hc1 : e.c₁ + dc < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdc e.c₁) e.c₁_bound
    have hr2 : e.r₂ + dr < m := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdr e.r₂) e.r₂_bound
    have hc2 : e.c₂ + dc < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdc e.c₂) e.c₂_bound
    rcases hcase with ⟨hp1, hp2, hq1, hq2⟩ | ⟨hp1, hp2, hq1, hq2⟩
    · have hp : p.1 = ⟨e.r₁ + dr, hr1⟩ := Fin.ext hp1
      have hp' : p.2 = ⟨e.c₁ + dc, hc1⟩ := Fin.ext hp2
      have hq : q.1 = ⟨e.r₂ + dr, hr2⟩ := Fin.ext hq1
      have hq' : q.2 = ⟨e.c₂ + dc, hc2⟩ := Fin.ext hq2
      rw [hp, hp', hq, hq']
      exact hsat
    · have hp : p.1 = ⟨e.r₂ + dr, hr2⟩ := Fin.ext hp1
      have hp' : p.2 = ⟨e.c₂ + dc, hc2⟩ := Fin.ext hp2
      have hq : q.1 = ⟨e.r₁ + dr, hr1⟩ := Fin.ext hq1
      have hq' : q.2 = ⟨e.c₁ + dc, hc1⟩ := Fin.ext hq2
      rw [hp, hp', hq, hq']
      exact hsat.symm
  · intro h dr dc hdr hdc
    have hr1 : e.r₁ + dr < m := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdr e.r₁) e.r₁_bound
    have hc1 : e.c₁ + dc < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdc e.c₁) e.c₁_bound
    have hr2 : e.r₂ + dr < m := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdr e.r₂) e.r₂_bound
    have hc2 : e.c₂ + dc < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hdc e.c₂) e.c₂_bound
    exact h (⟨e.r₁ + dr, hr1⟩, ⟨e.c₁ + dc, hc1⟩) (⟨e.r₂ + dr, hr2⟩, ⟨e.c₂ + dc, hc2⟩)
      ⟨dr, dc, hdr, hdc, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A matrix `A` is a solution of `E` iff it is constant on every connected component of
`posGraph E` (`main.tex:191-193`). -/
theorem isSolution_iff_reachable_eq {m n : ℕ} {α : Type*} {E : Finset (Equation m n)}
    {A : Matrix (Fin m) (Fin n) α} :
    IsSolution E A ↔ ∀ p q, (posGraph E).Reachable p q → A p.1 p.2 = A q.1 q.2 := by
  constructor
  · intro hsol p q hreach
    obtain ⟨w⟩ := hreach
    induction w with
    | nil => rfl
    | @cons u v z hadj _ ih =>
      rcases posGraph_adj_iff.mp hadj with ⟨_, e, he, hp⟩
      exact ((Equation.satisfies_iff_pairs.mp (hsol e he)) u v hp).trans ih
  · intro h e he
    rw [Equation.satisfies_iff_pairs]
    intro p q hp
    by_cases hpq : p = q
    · subst hpq; rfl
    · exact h p q (SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr ⟨hpq, e, he, hp⟩))

/-- The canonical generic solution `Φ(E)` assigning each position `(i, j)` its connected
component in `posGraph E` (`main.tex:136, 191-193`). -/
def genericSolution {m n : ℕ} (E : Finset (Equation m n)) :
    Matrix (Fin m) (Fin n) (posGraph E).ConnectedComponent :=
  Matrix.of fun i j ↦ (posGraph E).connectedComponentMk (i, j)

/-- The generic solution `Φ(E)` is a valid solution of `E` (`main.tex:191-193`). -/
theorem genericSolution_isSolution {m n : ℕ} (E : Finset (Equation m n)) :
    IsSolution E (genericSolution E) := by
  rw [isSolution_iff_reachable_eq]
  intro p q hreach
  exact SimpleGraph.ConnectedComponent.sound hreach

/-- Universal property of `Φ(E)`: `A` is a solution of `E` iff `A` is obtained from `Φ(E)`
by remapping alphabet symbols (`main.tex:136`). -/
theorem isSolution_iff_exists_remap {m n : ℕ} {α : Type*} (E : Finset (Equation m n))
    (A : Matrix (Fin m) (Fin n) α) :
    IsSolution E A ↔
      ∃ f : (posGraph E).ConnectedComponent → α,
        A = Matrix.of fun i j ↦ f (genericSolution E i j) := by
  constructor
  · intro hsol
    rw [isSolution_iff_reachable_eq] at hsol
    refine ⟨Quot.lift (fun p : Fin m × Fin n ↦ A p.1 p.2)
      (fun p q hr ↦ hsol p q hr), ?_⟩
    ext i j
    rfl
  · rintro ⟨f, rfl⟩
    rw [isSolution_iff_reachable_eq]
    intro p q hreach
    simp only [Matrix.of_apply, genericSolution]
    exact congrArg f (SimpleGraph.ConnectedComponent.sound hreach)

/-- Every solution of `E` uses at most as many distinct symbols as `Φ(E)` (`main.tex:136`). -/
theorem card_image_le_natCard_connectedComponent {m n : ℕ} {α : Type*} [DecidableEq α]
    (E : Finset (Equation m n)) (A : Matrix (Fin m) (Fin n) α) (hA : IsSolution E A) :
    (Finset.univ.image fun p : Fin m × Fin n ↦ A p.1 p.2).card ≤
      Nat.card (posGraph E).ConnectedComponent := by
  classical
  have : Finite (posGraph E).ConnectedComponent :=
    Finite.of_surjective (posGraph E).connectedComponentMk (fun c => c.exists_rep)
  let _ : Fintype (posGraph E).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨f, rfl⟩ := (isSolution_iff_exists_remap E A).mp hA
  have hsub : (Finset.univ.image fun p : Fin m × Fin n ↦
      f (genericSolution E p.1 p.2)) ⊆ Finset.univ.image f := by
    intro x hx
    rcases mem_image.mp hx with ⟨p, _, rfl⟩
    exact mem_image_of_mem f (mem_univ _)
  rw [Nat.card_eq_fintype_card]
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-- The generic solution `Φ(E)` attains the maximum number of distinct symbols, equal to the
number of connected components of `G_{pos}(E)` (`main.tex:136, 191`). -/
theorem card_image_genericSolution {m n : ℕ} (E : Finset (Equation m n))
    [DecidableEq (posGraph E).ConnectedComponent] :
    (Finset.univ.image fun p : Fin m × Fin n ↦ genericSolution E p.1 p.2).card =
      Nat.card (posGraph E).ConnectedComponent := by
  have : Finite (posGraph E).ConnectedComponent :=
    Finite.of_surjective (posGraph E).connectedComponentMk (fun c => c.exists_rep)
  let _ : Fintype (posGraph E).ConnectedComponent := Fintype.ofFinite _
  have hsurj : Function.Surjective (fun p : Fin m × Fin n ↦ genericSolution E p.1 p.2) := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ p => exact ⟨p, rfl⟩
  have himg : (Finset.univ.image fun p : Fin m × Fin n ↦ genericSolution E p.1 p.2) =
      Finset.univ := by
    ext c
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact hsurj c
  rw [himg, card_univ, Nat.card_eq_fintype_card]

/-- Two SSESs `E₁` and `E₂` are equivalent (`E₁ ≡ E₂`) iff their position graphs have the same
connected components, i.e., `Φ(E₁)` and `Φ(E₂)` induce the same partition (`main.tex:286`). -/
def Equiv {m n : ℕ} (E₁ E₂ : Finset (Equation m n)) : Prop :=
  ∀ p q : Fin m × Fin n, (posGraph E₁).Reachable p q ↔ (posGraph E₂).Reachable p q

/-- Reachability characterization of `Equiv`. -/
theorem equiv_iff {m n : ℕ} {E₁ E₂ : Finset (Equation m n)} :
    Equiv E₁ E₂ ↔
      ∀ p q : Fin m × Fin n, (posGraph E₁).Reachable p q ↔ (posGraph E₂).Reachable p q :=
  Iff.rfl

/-- Equivalence characterization via the generic solution kernel `Φ(E₁) = Φ(E₂)`. -/
theorem equiv_iff_genericSolution_eq {m n : ℕ} {E₁ E₂ : Finset (Equation m n)} :
    Equiv E₁ E₂ ↔
      ∀ p q : Fin m × Fin n,
        genericSolution E₁ p.1 p.2 = genericSolution E₁ q.1 q.2 ↔
          genericSolution E₂ p.1 p.2 = genericSolution E₂ q.1 q.2 := by
  simp only [Equiv, genericSolution, Matrix.of_apply, SimpleGraph.ConnectedComponent.eq]

/-- Over any nontrivial alphabet `α`, `E₁ ≡ E₂` holds iff `E₁` and `E₂` have the exact same
set of solutions. -/
theorem equiv_iff_isSolution_iff {m n : ℕ} {α : Type*} [Nontrivial α]
    {E₁ E₂ : Finset (Equation m n)} :
    Equiv E₁ E₂ ↔ ∀ A : Matrix (Fin m) (Fin n) α, IsSolution E₁ A ↔ IsSolution E₂ A := by
  classical
  constructor
  · intro h A
    simp only [isSolution_iff_reachable_eq]
    constructor <;> intro hA p q hr
    · exact hA p q ((h p q).mpr hr)
    · exact hA p q ((h p q).mp hr)
  · intro h p q
    obtain ⟨c₀, c₁, hne⟩ := exists_pair_ne α
    constructor
    · intro hpq
      let A : Matrix (Fin m) (Fin n) α :=
        Matrix.of fun i j ↦ if (posGraph E₂).Reachable p (i, j) then c₀ else c₁
      have hA2 : IsSolution E₂ A := by
        rw [isSolution_iff_reachable_eq]
        intro u v huv
        simp only [A, Matrix.of_apply]
        have : (posGraph E₂).Reachable p u ↔ (posGraph E₂).Reachable p v :=
          ⟨fun hpu => hpu.trans huv, fun hpv => hpv.trans huv.symm⟩
        rw [this]
      have hA1 : IsSolution E₁ A := (h A).mpr hA2
      have heq := (isSolution_iff_reachable_eq.mp hA1) p q hpq
      simp only [A, Matrix.of_apply, SimpleGraph.Reachable.refl, ↓reduceIte] at heq
      by_contra hnr
      simp only [hnr, ↓reduceIte] at heq
      exact hne heq
    · intro hpq
      let A : Matrix (Fin m) (Fin n) α :=
        Matrix.of fun i j ↦ if (posGraph E₁).Reachable p (i, j) then c₀ else c₁
      have hA1 : IsSolution E₁ A := by
        rw [isSolution_iff_reachable_eq]
        intro u v huv
        simp only [A, Matrix.of_apply]
        have : (posGraph E₁).Reachable p u ↔ (posGraph E₁).Reachable p v :=
          ⟨fun hpu => hpu.trans huv, fun hpv => hpv.trans huv.symm⟩
        rw [this]
      have hA2 : IsSolution E₂ A := (h A).mp hA1
      have heq := (isSolution_iff_reachable_eq.mp hA2) p q hpq
      simp only [A, Matrix.of_apply, SimpleGraph.Reachable.refl, ↓reduceIte] at heq
      by_contra hnr
      simp only [hnr, ↓reduceIte] at heq
      exact hne heq

/-- Reflexivity of system equivalence. -/
theorem Equiv.refl {m n : ℕ} (E : Finset (Equation m n)) : Equiv E E := fun _ _ => Iff.rfl

/-- Symmetry of system equivalence. -/
theorem Equiv.symm {m n : ℕ} {E₁ E₂ : Finset (Equation m n)} (h : Equiv E₁ E₂) :
    Equiv E₂ E₁ := fun p q => (h p q).symm

/-- Transitivity of system equivalence. -/
theorem Equiv.trans {m n : ℕ} {E₁ E₂ E₃ : Finset (Equation m n)}
    (h₁ : Equiv E₁ E₂) (h₂ : Equiv E₂ E₃) : Equiv E₁ E₃ :=
  fun p q => (h₁ p q).trans (h₂ p q)

/-! ## Typed Square Submatrix Equations and Equation Graph (Section 3, Definition 2) -/

/-- Whether corner `t : Fin 4` (numbered anticlockwise from top-left: `0` = TL, `1` = BL,
`2` = BR, `3` = TR; `main.tex:107`) lies on the bottom edge of a square. -/
@[expose] def cornerRowBottom (t : Fin 4) : Bool := t.val == 1 || t.val == 2

/-- Whether corner `t : Fin 4` lies on the right edge of a square. -/
@[expose] def cornerColRight (t : Fin 4) : Bool := t.val == 2 || t.val == 3

/-- The corner index `Fin 4` determined by `(rowBottom, colRight)`. -/
@[expose] def cornerOfBits (rowBottom colRight : Bool) : Fin 4 :=
  match rowBottom, colRight with
  | false, false => 0
  | true, false => 1
  | true, true => 2
  | false, true => 3

@[simp]
theorem cornerOfBits_bits (t : Fin 4) :
    cornerOfBits (cornerRowBottom t) (cornerColRight t) = t := by
  fin_cases t <;> rfl

@[simp]
theorem cornerRowBottom_cornerOfBits (rb cr : Bool) :
    cornerRowBottom (cornerOfBits rb cr) = rb := by
  cases rb <;> cases cr <;> rfl

@[simp]
theorem cornerColRight_cornerOfBits (rb cr : Bool) :
    cornerColRight (cornerOfBits rb cr) = cr := by
  cases rb <;> cases cr <;> rfl

/-- Directional shift: moves downward/rightward (`+ d`) when `dir = false` and
upward/leftward (`- d`) when `dir = true`. -/
@[expose] def shiftBy (dir : Bool) (x d : ℕ) : ℕ :=
  if dir then x - d else x + d

@[simp]
theorem shiftBy_false (x d : ℕ) : shiftBy false x d = x + d := rfl

@[simp]
theorem shiftBy_true (x d : ℕ) : shiftBy true x d = x - d := rfl

@[simp]
theorem shiftBy_zero (dir : Bool) (x : ℕ) : shiftBy dir x 0 = x := by
  cases dir <;> simp

theorem shiftBy_sub_eq_shiftBy_not {dir : Bool} {x a b : ℕ}
    (hba : b ≤ a) (ha : dir = true → a ≤ x) :
    shiftBy dir x (a - b) = shiftBy (!dir) (shiftBy dir x a) b := by
  cases dir
  · simp only [Bool.not_false, shiftBy_false, shiftBy_true]; omega
  · have hax : a ≤ x := ha rfl
    simp only [Bool.not_true, shiftBy_true, shiftBy_false]; omega

theorem shiftBy_add_eq_shiftBy {dir : Bool} {x a b : ℕ}
    (hab : dir = true → a + b ≤ x) :
    shiftBy dir x (a + b) = shiftBy dir (shiftBy dir x a) b := by
  cases dir
  · simp only [shiftBy_false]; omega
  · have hax : a + b ≤ x := hab rfl
    simp only [shiftBy_true]; omega

/-- Bounds check ensuring that a 1D interval of length `len` anchored at coordinate `coord`
in direction `dir` (`false` = top/left, `true` = bottom/right) stays inside `[bound]`. -/
@[expose] def InBounds1D (dir : Bool) (coord len bound : ℕ) : Prop :=
  if dir then len ≤ coord + 1 ∧ coord < bound else coord + len ≤ bound

theorem inBounds1D_false_iff {coord len bound : ℕ} :
    InBounds1D false coord len bound ↔ coord + len ≤ bound := Iff.rfl

theorem inBounds1D_true_iff {coord len bound : ℕ} :
    InBounds1D true coord len bound ↔ len ≤ coord + 1 ∧ coord < bound := Iff.rfl

/-- Decidability of `InBounds1D`. -/
instance instDecidableInBounds1D (dir : Bool) (coord len bound : ℕ) :
    Decidable (InBounds1D dir coord len bound) := by
  unfold InBounds1D
  cases dir <;> infer_instance

/-- Monotonicity of `InBounds1D` under shortening `len`. -/
theorem InBounds1D.mono_len {dir : Bool} {coord len₁ len₂ bound : ℕ}
    (h : InBounds1D dir coord len₂ bound) (hle : len₁ ≤ len₂) :
    InBounds1D dir coord len₁ bound := by
  cases dir <;> simp only [inBounds1D_false_iff, inBounds1D_true_iff] at h ⊢ <;> omega

/-- When `dir = true`, an in-bounds interval of length `len` satisfies `len - 1 ≤ coord`. -/
theorem InBounds1D.len_sub_one_le {dir : Bool} {coord len bound : ℕ}
    (h : InBounds1D dir coord len bound) (hd : dir = true) : len - 1 ≤ coord := by
  subst hd
  rw [inBounds1D_true_iff] at h
  omega

/-- Any anchor coordinate satisfying `InBounds1D` with `0 < len` lies strictly below `bound`. -/
theorem InBounds1D.lt_bound {dir : Bool} {coord len bound : ℕ}
    (h : InBounds1D dir coord len bound) (hlen : 0 < len) : coord < bound := by
  cases dir <;> simp only [InBounds1D, Bool.false_eq_true, ↓reduceIte] at h <;> omega

/-- Shifting an in-bounds coordinate inward by `u < len` remains strictly below `bound`. -/
theorem InBounds1D.shiftBy_lt {dir : Bool} {coord len bound u : ℕ}
    (h : InBounds1D dir coord len bound) (hu : u < len) : shiftBy dir coord u < bound := by
  cases dir <;> simp only [InBounds1D, shiftBy, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

/-- Top-left coordinate corresponding to anchor `coord`, direction `dir`, and side `len`. -/
@[expose] def topLeft1D (dir : Bool) (coord len : ℕ) : ℕ :=
  if dir then coord + 1 - len else coord

/-- Anchor coordinate corresponding to top-left `tl`, direction `dir`, and side `len`. -/
@[expose] def anchor1D (dir : Bool) (tl len : ℕ) : ℕ :=
  if dir then tl + len - 1 else tl

/-- Top-left translation stays within `[bound]`. -/
theorem InBounds1D.topLeft1D_add_le {dir : Bool} {coord len bound : ℕ}
    (h : InBounds1D dir coord len bound) :
    topLeft1D dir coord len + len ≤ bound := by
  cases dir <;> simp only [InBounds1D, topLeft1D, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

/-- Anchor translation of an in-bounds top-left coordinate satisfies `InBounds1D`. -/
theorem inBounds1D_anchor1D {dir : Bool} {tl len bound : ℕ}
    (hlen : 0 < len) (hb : tl + len ≤ bound) :
    InBounds1D dir (anchor1D dir tl len) len bound := by
  cases dir <;> simp only [InBounds1D, anchor1D, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Round-trip `topLeft1D (anchor1D tl) = tl`. -/
theorem topLeft1D_anchor1D (dir : Bool) (tl len : ℕ) (hlen : 0 < len) :
    topLeft1D dir (anchor1D dir tl len) len = tl := by
  cases dir
  · simp only [topLeft1D, anchor1D, Bool.false_eq_true, ↓reduceIte]
  · simp only [topLeft1D, anchor1D, ↓reduceIte]; omega

/-- Round-trip `anchor1D (topLeft1D coord) = coord`. -/
theorem anchor1D_topLeft1D {dir : Bool} {coord len bound : ℕ}
    (h : InBounds1D dir coord len bound) (hlen : 0 < len) :
    anchor1D dir (topLeft1D dir coord len) len = coord := by
  cases dir
  · simp only [topLeft1D, anchor1D, Bool.false_eq_true, ↓reduceIte]
  · simp only [InBounds1D, topLeft1D, anchor1D, ↓reduceIte] at h ⊢; omega

/-- Converting an inward offset `u < len` from anchor `coord` into the corresponding top-left
offset `dr < len` gives the exact same matrix index. -/
theorem InBounds1D.shiftBy_eq_topLeft1D_add {dir : Bool} {coord len bound u : ℕ}
    (h : InBounds1D dir coord len bound) (hu : u < len) :
    shiftBy dir coord u = topLeft1D dir coord len + (if dir then len - 1 - u else u) := by
  cases dir
  · simp only [shiftBy, topLeft1D, Bool.false_eq_true, ↓reduceIte]
  · simp only [InBounds1D, shiftBy, topLeft1D, ↓reduceIte] at h ⊢; omega

/-- A typed square submatrix equation `(r₁, c₁, r₂, c₂, len, corner)` referencing homologous
corner `corner ∈ {0, 1, 2, 3}` (numbered anticlockwise from top-left) of two `len × len`
submatrices of an `m × n` matrix (`main.tex:206-210`). -/
@[ext]
structure TypedEquation (m n : ℕ) where
  /-- Row coordinate of the reference corner of the first square. -/
  r₁ : ℕ
  /-- Column coordinate of the reference corner of the first square. -/
  c₁ : ℕ
  /-- Row coordinate of the reference corner of the second square. -/
  r₂ : ℕ
  /-- Column coordinate of the reference corner of the second square. -/
  c₂ : ℕ
  /-- Side length of both squares. -/
  len : ℕ
  /-- Reference corner type (`0` = TL, `1` = BL, `2` = BR, `3` = TR). -/
  corner : Fin 4
  /-- Positive side length (`1 ≤ len`). -/
  len_pos : 0 < len
  /-- Row bounds for the first square. -/
  r₁_bound : InBounds1D (cornerRowBottom corner) r₁ len m
  /-- Column bounds for the first square. -/
  c₁_bound : InBounds1D (cornerColRight corner) c₁ len n
  /-- Row bounds for the second square. -/
  r₂_bound : InBounds1D (cornerRowBottom corner) r₂ len m
  /-- Column bounds for the second square. -/
  c₂_bound : InBounds1D (cornerColRight corner) c₂ len n
  deriving DecidableEq

/-- Convert a typed equation to its underlying untyped (top-left) `Equation`. -/
def TypedEquation.toEquation {m n : ℕ} (e : TypedEquation m n) : Equation m n where
  r₁ := topLeft1D (cornerRowBottom e.corner) e.r₁ e.len
  c₁ := topLeft1D (cornerColRight e.corner) e.c₁ e.len
  r₂ := topLeft1D (cornerRowBottom e.corner) e.r₂ e.len
  c₂ := topLeft1D (cornerColRight e.corner) e.c₂ e.len
  len := e.len
  len_pos := e.len_pos
  r₁_bound := e.r₁_bound.topLeft1D_add_le
  c₁_bound := e.c₁_bound.topLeft1D_add_le
  r₂_bound := e.r₂_bound.topLeft1D_add_le
  c₂_bound := e.c₂_bound.topLeft1D_add_le

/-- Convert an untyped `Equation` to a `TypedEquation` anchored at corner `t : Fin 4`. -/
def Equation.toTyped {m n : ℕ} (e : Equation m n) (t : Fin 4) : TypedEquation m n where
  r₁ := anchor1D (cornerRowBottom t) e.r₁ e.len
  c₁ := anchor1D (cornerColRight t) e.c₁ e.len
  r₂ := anchor1D (cornerRowBottom t) e.r₂ e.len
  c₂ := anchor1D (cornerColRight t) e.c₂ e.len
  len := e.len
  corner := t
  len_pos := e.len_pos
  r₁_bound := inBounds1D_anchor1D e.len_pos e.r₁_bound
  c₁_bound := inBounds1D_anchor1D e.len_pos e.c₁_bound
  r₂_bound := inBounds1D_anchor1D e.len_pos e.r₂_bound
  c₂_bound := inBounds1D_anchor1D e.len_pos e.c₂_bound

/-- Re-anchor a typed equation at another corner `t : Fin 4` of the same two squares. -/
def TypedEquation.withCorner {m n : ℕ} (e : TypedEquation m n) (t : Fin 4) :
    TypedEquation m n :=
  e.toEquation.toTyped t

@[simp]
theorem TypedEquation.toEquation_len {m n : ℕ} (e : TypedEquation m n) :
    e.toEquation.len = e.len := by rfl

@[simp]
theorem Equation.toTyped_len {m n : ℕ} (e : Equation m n) (t : Fin 4) :
    (e.toTyped t).len = e.len := by rfl

@[simp]
theorem Equation.toTyped_corner {m n : ℕ} (e : Equation m n) (t : Fin 4) :
    (e.toTyped t).corner = t := by rfl

@[simp]
theorem Equation.toTyped_toEquation {m n : ℕ} (e : Equation m n) (t : Fin 4) :
    (e.toTyped t).toEquation = e := by
  ext <;> simp [Equation.toTyped, TypedEquation.toEquation, topLeft1D_anchor1D _ _ _ e.len_pos]

@[simp]
theorem TypedEquation.withCorner_toEquation {m n : ℕ} (e : TypedEquation m n) (t : Fin 4) :
    (e.withCorner t).toEquation = e.toEquation :=
  e.toEquation.toTyped_toEquation t

@[simp]
theorem TypedEquation.toEquation_toTyped_self {m n : ℕ} (e : TypedEquation m n) :
    e.toEquation.toTyped e.corner = e := by
  ext
  · exact anchor1D_topLeft1D e.r₁_bound e.len_pos
  · exact anchor1D_topLeft1D e.c₁_bound e.len_pos
  · exact anchor1D_topLeft1D e.r₂_bound e.len_pos
  · exact anchor1D_topLeft1D e.c₂_bound e.len_pos
  · rfl
  · rfl

@[simp]
theorem TypedEquation.withCorner_corner {m n : ℕ} (e : TypedEquation m n) (t : Fin 4) :
    (e.withCorner t).corner = t := by
  simp [withCorner]

@[simp]
theorem TypedEquation.withCorner_len {m n : ℕ} (e : TypedEquation m n) (t : Fin 4) :
    (e.withCorner t).len = e.len := by
  simp [withCorner]

/-- First-square cell at anchor-relative inward offset `(u, v)` (`u < e.len, v < e.len`). -/
def TypedEquation.cell₁ {m n : ℕ} (e : TypedEquation m n) (u v : ℕ)
    (hu : u < e.len) (hv : v < e.len) : Fin m × Fin n :=
  (⟨shiftBy (cornerRowBottom e.corner) e.r₁ u, e.r₁_bound.shiftBy_lt hu⟩,
   ⟨shiftBy (cornerColRight e.corner) e.c₁ v, e.c₁_bound.shiftBy_lt hv⟩)

/-- Second-square cell at anchor-relative inward offset `(u, v)` (`u < e.len, v < e.len`). -/
def TypedEquation.cell₂ {m n : ℕ} (e : TypedEquation m n) (u v : ℕ)
    (hu : u < e.len) (hv : v < e.len) : Fin m × Fin n :=
  (⟨shiftBy (cornerRowBottom e.corner) e.r₂ u, e.r₂_bound.shiftBy_lt hu⟩,
   ⟨shiftBy (cornerColRight e.corner) e.c₂ v, e.c₂_bound.shiftBy_lt hv⟩)

@[simp]
theorem TypedEquation.cell₁_fst_val {m n : ℕ} (e : TypedEquation m n) (u v : ℕ)
    (hu : u < e.len) (hv : v < e.len) :
    (e.cell₁ u v hu hv).1.val = shiftBy (cornerRowBottom e.corner) e.r₁ u := by rfl

@[simp]
theorem TypedEquation.cell₁_snd_val {m n : ℕ} (e : TypedEquation m n) (u v : ℕ)
    (hu : u < e.len) (hv : v < e.len) :
    (e.cell₁ u v hu hv).2.val = shiftBy (cornerColRight e.corner) e.c₁ v := by rfl

@[simp]
theorem TypedEquation.cell₂_fst_val {m n : ℕ} (e : TypedEquation m n) (u v : ℕ)
    (hu : u < e.len) (hv : v < e.len) :
    (e.cell₂ u v hu hv).1.val = shiftBy (cornerRowBottom e.corner) e.r₂ u := by rfl

@[simp]
theorem TypedEquation.cell₂_snd_val {m n : ℕ} (e : TypedEquation m n) (u v : ℕ)
    (hu : u < e.len) (hv : v < e.len) :
    (e.cell₂ u v hu hv).2.val = shiftBy (cornerColRight e.corner) e.c₂ v := by rfl

/-- Pairs of `e.toEquation` are precisely pairs of anchor-relative cells `(cell₁ u v, cell₂ u v)`
(in either direction). -/
theorem TypedEquation.toEquation_pairs_iff {m n : ℕ} (e : TypedEquation m n)
    (p q : Fin m × Fin n) :
    e.toEquation.Pairs p q ↔
      ∃ (u v : ℕ) (hu : u < e.len) (hv : v < e.len),
        (p = e.cell₁ u v hu hv ∧ q = e.cell₂ u v hu hv) ∨
        (p = e.cell₂ u v hu hv ∧ q = e.cell₁ u v hu hv) := by
  constructor
  · rintro ⟨dr, dc, hdr, hdc, hcase⟩
    rw [TypedEquation.toEquation_len] at hdr hdc
    let u := if cornerRowBottom e.corner then e.len - 1 - dr else dr
    let v := if cornerColRight e.corner then e.len - 1 - dc else dc
    have hu : u < e.len := by dsimp [u]; split_ifs <;> omega
    have hv : v < e.len := by dsimp [v]; split_ifs <;> omega
    have hu_inv : (if cornerRowBottom e.corner then e.len - 1 - u else u) = dr := by
      dsimp [u]; split_ifs <;> omega
    have hv_inv : (if cornerColRight e.corner then e.len - 1 - v else v) = dc := by
      dsimp [v]; split_ifs <;> omega
    refine ⟨u, v, hu, hv, ?_⟩
    rcases hcase with ⟨hp1, hp2, hq1, hq2⟩ | ⟨hp1, hp2, hq1, hq2⟩
    · left
      refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · simp only [cell₁, e.r₁_bound.shiftBy_eq_topLeft1D_add hu, hu_inv]
        exact hp1
      · simp only [cell₁, e.c₁_bound.shiftBy_eq_topLeft1D_add hv, hv_inv]
        exact hp2
      · simp only [cell₂, e.r₂_bound.shiftBy_eq_topLeft1D_add hu, hu_inv]
        exact hq1
      · simp only [cell₂, e.c₂_bound.shiftBy_eq_topLeft1D_add hv, hv_inv]
        exact hq2
    · right
      refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · simp only [cell₂, e.r₂_bound.shiftBy_eq_topLeft1D_add hu, hu_inv]
        exact hp1
      · simp only [cell₂, e.c₂_bound.shiftBy_eq_topLeft1D_add hv, hv_inv]
        exact hp2
      · simp only [cell₁, e.r₁_bound.shiftBy_eq_topLeft1D_add hu, hu_inv]
        exact hq1
      · simp only [cell₁, e.c₁_bound.shiftBy_eq_topLeft1D_add hv, hv_inv]
        exact hq2
  · rintro ⟨u, v, hu, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨if cornerRowBottom e.corner then e.len - 1 - u else u,
        if cornerColRight e.corner then e.len - 1 - v else v,
        by rw [TypedEquation.toEquation_len]; split_ifs <;> omega,
        by rw [TypedEquation.toEquation_len]; split_ifs <;> omega, Or.inl ?_⟩
      simp [cell₁, cell₂, toEquation, e.r₁_bound.shiftBy_eq_topLeft1D_add hu,
        e.c₁_bound.shiftBy_eq_topLeft1D_add hv, e.r₂_bound.shiftBy_eq_topLeft1D_add hu,
        e.c₂_bound.shiftBy_eq_topLeft1D_add hv]
    · refine ⟨if cornerRowBottom e.corner then e.len - 1 - u else u,
        if cornerColRight e.corner then e.len - 1 - v else v,
        by rw [TypedEquation.toEquation_len]; split_ifs <;> omega,
        by rw [TypedEquation.toEquation_len]; split_ifs <;> omega, Or.inr ?_⟩
      simp [cell₁, cell₂, toEquation, e.r₁_bound.shiftBy_eq_topLeft1D_add hu,
        e.c₁_bound.shiftBy_eq_topLeft1D_add hv, e.r₂_bound.shiftBy_eq_topLeft1D_add hu,
        e.c₂_bound.shiftBy_eq_topLeft1D_add hv]

/-- Anchor-relative sub-square constructor: extracts the `s × s` sub-equation covering
anchor-relative coordinates `[u₀, u₀ + s - 1] × [v₀, v₀ + s - 1]` of `e`, anchored at its
local corner `(flipR, flipC)` (`false` = near `e`'s anchor, `true` = far from `e`'s anchor). -/
def TypedEquation.subSquare {m n : ℕ} (e : TypedEquation m n) (u₀ v₀ s : ℕ)
    (flipR flipC : Bool) (hs : 0 < s) (hu : u₀ + s ≤ e.len) (hv : v₀ + s ≤ e.len) :
    TypedEquation m n where
  r₁ := shiftBy (cornerRowBottom e.corner) e.r₁ (if flipR then u₀ + s - 1 else u₀)
  c₁ := shiftBy (cornerColRight e.corner) e.c₁ (if flipC then v₀ + s - 1 else v₀)
  r₂ := shiftBy (cornerRowBottom e.corner) e.r₂ (if flipR then u₀ + s - 1 else u₀)
  c₂ := shiftBy (cornerColRight e.corner) e.c₂ (if flipC then v₀ + s - 1 else v₀)
  len := s
  corner := cornerOfBits (xor (cornerRowBottom e.corner) flipR)
    (xor (cornerColRight e.corner) flipC)
  len_pos := hs
  r₁_bound := by
    rw [cornerRowBottom_cornerOfBits]
    have hb := e.r₁_bound
    cases hsr : cornerRowBottom e.corner <;> cases flipR <;>
      simp only [hsr, InBounds1D, shiftBy, Bool.false_xor, Bool.true_xor, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega
  c₁_bound := by
    rw [cornerColRight_cornerOfBits]
    have hb := e.c₁_bound
    cases hsc : cornerColRight e.corner <;> cases flipC <;>
      simp only [hsc, InBounds1D, shiftBy, Bool.false_xor, Bool.true_xor, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega
  r₂_bound := by
    rw [cornerRowBottom_cornerOfBits]
    have hb := e.r₂_bound
    cases hsr : cornerRowBottom e.corner <;> cases flipR <;>
      simp only [hsr, InBounds1D, shiftBy, Bool.false_xor, Bool.true_xor, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega
  c₂_bound := by
    rw [cornerColRight_cornerOfBits]
    have hb := e.c₂_bound
    cases hsc : cornerColRight e.corner <;> cases flipC <;>
      simp only [hsc, InBounds1D, shiftBy, Bool.false_xor, Bool.true_xor, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega

@[simp]
theorem TypedEquation.subSquare_len {m n : ℕ} (e : TypedEquation m n) (u₀ v₀ s : ℕ)
    (flipR flipC : Bool) (hs : 0 < s) (hu : u₀ + s ≤ e.len) (hv : v₀ + s ≤ e.len) :
    (e.subSquare u₀ v₀ s flipR flipC hs hu hv).len = s := by rfl

@[simp]
theorem TypedEquation.subSquare_r₁ {m n : ℕ} (e : TypedEquation m n) (u₀ v₀ s : ℕ)
    (flipR flipC : Bool) (hs : 0 < s) (hu : u₀ + s ≤ e.len) (hv : v₀ + s ≤ e.len) :
    (e.subSquare u₀ v₀ s flipR flipC hs hu hv).r₁ =
      shiftBy (cornerRowBottom e.corner) e.r₁ (if flipR then u₀ + s - 1 else u₀) := by rfl

@[simp]
theorem TypedEquation.subSquare_c₁ {m n : ℕ} (e : TypedEquation m n) (u₀ v₀ s : ℕ)
    (flipR flipC : Bool) (hs : 0 < s) (hu : u₀ + s ≤ e.len) (hv : v₀ + s ≤ e.len) :
    (e.subSquare u₀ v₀ s flipR flipC hs hu hv).c₁ =
      shiftBy (cornerColRight e.corner) e.c₁ (if flipC then v₀ + s - 1 else v₀) := by rfl

@[simp]
theorem TypedEquation.subSquare_r₂ {m n : ℕ} (e : TypedEquation m n) (u₀ v₀ s : ℕ)
    (flipR flipC : Bool) (hs : 0 < s) (hu : u₀ + s ≤ e.len) (hv : v₀ + s ≤ e.len) :
    (e.subSquare u₀ v₀ s flipR flipC hs hu hv).r₂ =
      shiftBy (cornerRowBottom e.corner) e.r₂ (if flipR then u₀ + s - 1 else u₀) := by rfl

@[simp]
theorem TypedEquation.subSquare_c₂ {m n : ℕ} (e : TypedEquation m n) (u₀ v₀ s : ℕ)
    (flipR flipC : Bool) (hs : 0 < s) (hu : u₀ + s ≤ e.len) (hv : v₀ + s ≤ e.len) :
    (e.subSquare u₀ v₀ s flipR flipC hs hu hv).c₂ =
      shiftBy (cornerColRight e.corner) e.c₂ (if flipC then v₀ + s - 1 else v₀) := by rfl

private theorem shiftBy_subSquare_aux {dir flip : Bool} {coord len bound u₀ s w : ℕ}
    (hb : InBounds1D dir coord len bound) (hu : u₀ + s ≤ len) (hw : w < s) :
    shiftBy (xor dir flip) (shiftBy dir coord (if flip then u₀ + s - 1 else u₀)) w =
      shiftBy dir coord (if flip then u₀ + s - 1 - w else u₀ + w) := by
  cases dir <;> cases flip <;>
    simp only [InBounds1D, shiftBy, Bool.false_xor, Bool.true_xor, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega

/-- Every cell pair equated by `e.subSquare` is already equated by `e`. -/
theorem TypedEquation.subSquare_pairs_imp {m n : ℕ} (e : TypedEquation m n) (u₀ v₀ s : ℕ)
    (flipR flipC : Bool) (hs : 0 < s) (hu : u₀ + s ≤ e.len) (hv : v₀ + s ≤ e.len)
    {p q : Fin m × Fin n}
    (hp : (e.subSquare u₀ v₀ s flipR flipC hs hu hv).toEquation.Pairs p q) :
    e.toEquation.Pairs p q := by
  rw [toEquation_pairs_iff] at hp ⊢
  rcases hp with ⟨w₁, w₂, hw₁, hw₂, hcase⟩
  have hw₁' : w₁ < s := by simpa [subSquare_len] using hw₁
  have hw₂' : w₂ < s := by simpa [subSquare_len] using hw₂
  let u := if flipR then u₀ + s - 1 - w₁ else u₀ + w₁
  let v := if flipC then v₀ + s - 1 - w₂ else v₀ + w₂
  have hu' : u < e.len := by dsimp [u]; split_ifs <;> omega
  have hv' : v < e.len := by dsimp [v]; split_ifs <;> omega
  have h1 : (e.subSquare u₀ v₀ s flipR flipC hs hu hv).cell₁ w₁ w₂ hw₁ hw₂ =
      e.cell₁ u v hu' hv' := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [cell₁, subSquare, cornerRowBottom_cornerOfBits]
      exact shiftBy_subSquare_aux e.r₁_bound hu hw₁'
    · simp only [cell₁, subSquare, cornerColRight_cornerOfBits]
      exact shiftBy_subSquare_aux e.c₁_bound hv hw₂'
  have h2 : (e.subSquare u₀ v₀ s flipR flipC hs hu hv).cell₂ w₁ w₂ hw₁ hw₂ =
      e.cell₂ u v hu' hv' := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [cell₂, subSquare, cornerRowBottom_cornerOfBits]
      exact shiftBy_subSquare_aux e.r₂_bound hu hw₁'
    · simp only [cell₂, subSquare, cornerColRight_cornerOfBits]
      exact shiftBy_subSquare_aux e.c₂_bound hv hw₂'
  rw [h1, h2] at hcase
  exact ⟨u, v, hu', hv', hcase⟩

/-- Every anchor-relative offset `(u, v) ∈ [u₀, u₀ + s - 1] × [v₀, v₀ + s - 1]` is covered
by `e.subSquare`. -/
theorem TypedEquation.subSquare_covers {m n : ℕ} (e : TypedEquation m n) (u₀ v₀ s : ℕ)
    (flipR flipC : Bool) (hs : 0 < s) (hu : u₀ + s ≤ e.len) (hv : v₀ + s ≤ e.len)
    {u v : ℕ} (hu₁ : u₀ ≤ u) (hu₂ : u < u₀ + s) (hv₁ : v₀ ≤ v) (hv₂ : v < v₀ + s) :
    (e.subSquare u₀ v₀ s flipR flipC hs hu hv).toEquation.Pairs
      (e.cell₁ u v (Nat.lt_of_lt_of_le hu₂ hu) (Nat.lt_of_lt_of_le hv₂ hv))
      (e.cell₂ u v (Nat.lt_of_lt_of_le hu₂ hu) (Nat.lt_of_lt_of_le hv₂ hv)) := by
  rw [toEquation_pairs_iff]
  let w₁ := if flipR then u₀ + s - 1 - u else u - u₀
  let w₂ := if flipC then v₀ + s - 1 - v else v - v₀
  have hw₁ : w₁ < s := by dsimp [w₁]; split_ifs <;> omega
  have hw₂ : w₂ < s := by dsimp [w₂]; split_ifs <;> omega
  have hback₁ : (if flipR then u₀ + s - 1 - w₁ else u₀ + w₁) = u := by
    dsimp [w₁]; split_ifs <;> omega
  have hback₂ : (if flipC then v₀ + s - 1 - w₂ else v₀ + w₂) = v := by
    dsimp [w₂]; split_ifs <;> omega
  refine ⟨w₁, w₂, by simpa [subSquare_len] using hw₁, by simpa [subSquare_len] using hw₂,
    Or.inl ⟨?_, ?_⟩⟩
  · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [cell₁, subSquare, cornerRowBottom_cornerOfBits]
      rw [shiftBy_subSquare_aux e.r₁_bound hu hw₁, hback₁]
    · simp only [cell₁, subSquare, cornerColRight_cornerOfBits]
      rw [shiftBy_subSquare_aux e.c₁_bound hv hw₂, hback₂]
  · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [cell₂, subSquare, cornerRowBottom_cornerOfBits]
      rw [shiftBy_subSquare_aux e.r₂_bound hu hw₁, hback₁]
    · simp only [cell₂, subSquare, cornerColRight_cornerOfBits]
      rw [shiftBy_subSquare_aux e.c₂_bound hv hw₂, hback₂]

/-- Position graph of a typed equation system `E`. -/
def typedPosGraph {m n : ℕ} (E : Finset (TypedEquation m n)) : SimpleGraph (Fin m × Fin n) :=
  posGraph (E.image TypedEquation.toEquation)

/-- Relation between `typedPosGraph` and `posGraph`. -/
theorem typedPosGraph_eq {m n : ℕ} (E : Finset (TypedEquation m n)) :
    typedPosGraph E = posGraph (E.image TypedEquation.toEquation) := by rfl

/-- Equivalence `E₁ ≡ E₂` of typed equation systems (`main.tex:286`). -/
def TypedEquiv {m n : ℕ} (E₁ E₂ : Finset (TypedEquation m n)) : Prop :=
  Equiv (E₁.image TypedEquation.toEquation) (E₂.image TypedEquation.toEquation)

/-- Characterization of `TypedEquiv`. -/
theorem typedEquiv_iff {m n : ℕ} {E₁ E₂ : Finset (TypedEquation m n)} :
    TypedEquiv E₁ E₂ ↔ Equiv (E₁.image TypedEquation.toEquation)
      (E₂.image TypedEquation.toEquation) := Iff.rfl

/-- Reflexivity of typed system equivalence. -/
theorem TypedEquiv.refl {m n : ℕ} (E : Finset (TypedEquation m n)) : TypedEquiv E E :=
  Equiv.refl _

/-- Symmetry of typed system equivalence. -/
theorem TypedEquiv.symm {m n : ℕ} {E₁ E₂ : Finset (TypedEquation m n)} (h : TypedEquiv E₁ E₂) :
    TypedEquiv E₂ E₁ := Equiv.symm h

/-- Transitivity of typed system equivalence. -/
theorem TypedEquiv.trans {m n : ℕ} {E₁ E₂ E₃ : Finset (TypedEquation m n)}
    (h₁ : TypedEquiv E₁ E₂) (h₂ : TypedEquiv E₂ E₃) : TypedEquiv E₁ E₃ :=
  Equiv.trans h₁ h₂

/-- Reachability monotonicity for `posGraph` when every edge of `E₁` is reachable in `E₂`. -/
theorem posGraph_reachable_of_forall_pairs {m n : ℕ} {E₁ E₂ : Finset (Equation m n)}
    (h : ∀ e ∈ E₁, ∀ p q, e.Pairs p q → (posGraph E₂).Reachable p q) {p q : Fin m × Fin n}
    (hr : (posGraph E₁).Reachable p q) : (posGraph E₂).Reachable p q := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v z hadj _ ih =>
    rcases posGraph_adj_iff.mp hadj with ⟨_, e, he, hp⟩
    exact (h e he u v hp).trans ih

/-- Equivalence of `E₁` and `E₂` is preserved under finite union. -/
theorem Equiv.union {m n : ℕ} {E₁ E₂ F₁ F₂ : Finset (Equation m n)}
    (h₁ : Equiv E₁ E₂) (h₂ : Equiv F₁ F₂) : Equiv (E₁ ∪ F₁) (E₂ ∪ F₂) := by
  intro p q
  constructor
  · refine posGraph_reachable_of_forall_pairs fun e he u v hp => ?_
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · rcases mem_union.mp he with he1 | he2
      · have hr : (posGraph E₂).Reachable u v :=
          (h₁ u v).mp (SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr ⟨huv, e, he1, hp⟩))
        exact hr.mono (posGraph_mono subset_union_left)
      · have hr : (posGraph F₂).Reachable u v :=
          (h₂ u v).mp (SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr ⟨huv, e, he2, hp⟩))
        exact hr.mono (posGraph_mono subset_union_right)
  · refine posGraph_reachable_of_forall_pairs fun e he u v hp => ?_
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · rcases mem_union.mp he with he1 | he2
      · have hr : (posGraph E₁).Reachable u v :=
          (h₁ u v).mpr (SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr ⟨huv, e, he1, hp⟩))
        exact hr.mono (posGraph_mono subset_union_left)
      · have hr : (posGraph F₁).Reachable u v :=
          (h₂ u v).mpr (SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr ⟨huv, e, he2, hp⟩))
        exact hr.mono (posGraph_mono subset_union_right)

/-- Equivalence of typed systems is preserved under finite union. -/
theorem TypedEquiv.union {m n : ℕ} {E₁ E₂ F₁ F₂ : Finset (TypedEquation m n)}
    (h₁ : TypedEquiv E₁ E₂) (h₂ : TypedEquiv F₁ F₂) : TypedEquiv (E₁ ∪ F₁) (E₂ ∪ F₂) := by
  unfold TypedEquiv at h₁ h₂ ⊢
  rw [image_union, image_union]
  exact Equiv.union h₁ h₂

/-- Reference-corner endpoints of a typed equation in the typed equation multigraph `G_{eq}(E)`
(`main.tex:214-216`), compatible with `Cslib.Multigraph`. -/
def typedEnds {m n : ℕ} (e : TypedEquation m n) : Sym2 (Fin m × Fin n) :=
  s((⟨e.r₁, e.r₁_bound.lt_bound e.len_pos⟩, ⟨e.c₁, e.c₁_bound.lt_bound e.len_pos⟩),
    (⟨e.r₂, e.r₂_bound.lt_bound e.len_pos⟩, ⟨e.c₂, e.c₂_bound.lt_bound e.len_pos⟩))

/-- Explicit pair formula for `typedEnds`. -/
theorem typedEnds_eq {m n : ℕ} (e : TypedEquation m n) :
    typedEnds e = s((⟨e.r₁, e.r₁_bound.lt_bound e.len_pos⟩,
      ⟨e.c₁, e.c₁_bound.lt_bound e.len_pos⟩),
      (⟨e.r₂, e.r₂_bound.lt_bound e.len_pos⟩,
      ⟨e.c₂, e.c₂_bound.lt_bound e.len_pos⟩)) := by rfl

/-- The type-`t` subgraph edge set `G^t_{eq}(E)` (`main.tex:517`). -/
def typeSlice {m n : ℕ} (E : Finset (TypedEquation m n)) (t : Fin 4) :
    Finset (TypedEquation m n) :=
  E.filter (·.corner = t)

/-- Membership characterization for `typeSlice`. -/
theorem mem_typeSlice {m n : ℕ} {E : Finset (TypedEquation m n)} {t : Fin 4}
    {e : TypedEquation m n} : e ∈ typeSlice E t ↔ e ∈ E ∧ e.corner = t := by
  simp [typeSlice]

/-- `typeSlice E t` is a subset of `E`. -/
theorem typeSlice_subset {m n : ℕ} (E : Finset (TypedEquation m n)) (t : Fin 4) :
    typeSlice E t ⊆ E := filter_subset _ _

/-- A typed equation system `E` is type-acyclic iff for every `t ∈ {0, 1, 2, 3}`, the multigraph
`G^t_{eq}(E)` contains no cycle (including self-loops and parallel edges) (`main.tex:287`). -/
def IsTypeAcyclic {m n : ℕ} (E : Finset (TypedEquation m n)) : Prop :=
  ∀ t : Fin 4, Cslib.Multigraph.IsAcyclic typedEnds (typeSlice E t : Set (TypedEquation m n))

/-- Characterization of `IsTypeAcyclic`. -/
theorem isTypeAcyclic_iff {m n : ℕ} {E : Finset (TypedEquation m n)} :
    IsTypeAcyclic E ↔
      ∀ t : Fin 4, Cslib.Multigraph.IsAcyclic typedEnds (typeSlice E t : Set (TypedEquation m n)) :=
  Iff.rfl

/-- Monotonicity of type-acyclicity under subsets. -/
theorem IsTypeAcyclic.mono {m n : ℕ} {E₁ E₂ : Finset (TypedEquation m n)}
    (h₂ : IsTypeAcyclic E₂) (hsub : E₁ ⊆ E₂) : IsTypeAcyclic E₁ := fun t =>
  (h₂ t).mono (by exact_mod_cast filter_subset_filter _ hsub)

/-- The empty typed equation system is type-acyclic. -/
theorem isTypeAcyclic_empty (m n : ℕ) : IsTypeAcyclic (∅ : Finset (TypedEquation m n)) := by
  intro t
  simp only [typeSlice, filter_empty, coe_empty]
  exact Cslib.Multigraph.isAcyclic_empty

/-! ## Base-16 k-Special Integers and k-Short / k-Special Equations (Definitions 3 & 4) -/

/-- An integer `i ≥ 0` is `k`-special in base `16` iff all `k` least significant hexadecimal
digits of `i` are non-zero (`main.tex:248-252`, `def:kspecial`). -/
def IsKSpecial (k i : ℕ) : Prop :=
  ∀ j < k, (i / 16 ^ j) % 16 ≠ 0

/-- Digit characterization of `IsKSpecial`. -/
theorem isKSpecial_iff {k i : ℕ} : IsKSpecial k i ↔ ∀ j < k, (i / 16 ^ j) % 16 ≠ 0 := Iff.rfl

/-- Computable decidability of `IsKSpecial`. -/
instance instDecidableIsKSpecial (k i : ℕ) : Decidable (IsKSpecial k i) :=
  decidable_of_iff (∀ j : Fin k, (i / 16 ^ j.val) % 16 ≠ 0)
    (by exact ⟨fun h j hj => h ⟨j, hj⟩, fun h ⟨j, hj⟩ => h j hj⟩)

/-- The set `𝕊_k^n = 𝕊_k ∩ [n]` of `k`-special integers below `n` (`main.tex:250`). -/
def specialSet (k n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ IsKSpecial k i.val

/-- Membership characterization of `specialSet`. -/
@[simp]
theorem mem_specialSet {k n : ℕ} {x : Fin n} : x ∈ specialSet k n ↔ IsKSpecial k x.val := by
  simp [specialSet]

/-- The integer `(d⋯d)^k_{16} = ∑_{r=0}^{k-1} d · 16^r` consisting of `k` hexadecimal digits
equal to `d` (`main.tex:529, 533`). -/
def repDigit (d k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range k, d * 16 ^ r

@[simp]
theorem repDigit_zero (d : ℕ) : repDigit d 0 = 0 := by
  simp [repDigit]

@[simp]
theorem repDigit_succ (d k : ℕ) : repDigit d (k + 1) = repDigit d k + d * 16 ^ k := by
  simp [repDigit, Finset.sum_range_succ]

/-- An equation `e` is `k`-short iff `e.len ≤ 2 · 16^k` (`main.tex:274-277`, `def:d1`). -/
def IsKShort (k : ℕ) {m n : ℕ} (e : TypedEquation m n) : Prop :=
  e.len ≤ 2 * 16 ^ k

/-- Length characterization of `IsKShort`. -/
theorem isKShort_iff {k m n : ℕ} {e : TypedEquation m n} :
    IsKShort k e ↔ e.len ≤ 2 * 16 ^ k := Iff.rfl

/-- An equation `e` is `k`-special iff all four coordinates of its reference corner lie in
`𝕊_k` (`main.tex:274-277`, `def:d1`). -/
def IsKSpecialEq (k : ℕ) {m n : ℕ} (e : TypedEquation m n) : Prop :=
  IsKSpecial k e.r₁ ∧ IsKSpecial k e.c₁ ∧ IsKSpecial k e.r₂ ∧ IsKSpecial k e.c₂

/-- Coordinate characterization of `IsKSpecialEq`. -/
theorem isKSpecialEq_iff {k m n : ℕ} {e : TypedEquation m n} :
    IsKSpecialEq k e ↔
      IsKSpecial k e.r₁ ∧ IsKSpecial k e.c₁ ∧ IsKSpecial k e.r₂ ∧ IsKSpecial k e.c₂ := Iff.rfl

/-- Decidability of `IsKShort`. -/
instance instDecidableIsKShort (k : ℕ) {m n : ℕ} (e : TypedEquation m n) :
    Decidable (IsKShort k e) :=
  inferInstanceAs (Decidable (e.len ≤ 2 * 16 ^ k))

/-- Decidability of `IsKSpecialEq`. -/
instance instDecidableIsKSpecialEq (k : ℕ) {m n : ℕ} (e : TypedEquation m n) :
    Decidable (IsKSpecialEq k e) :=
  inferInstanceAs (Decidable (IsKSpecial k e.r₁ ∧ IsKSpecial k e.c₁ ∧
    IsKSpecial k e.r₂ ∧ IsKSpecial k e.c₂))

/-- A system `E` is `k`-short iff every equation in `E` is `k`-short (`main.tex:276`). -/
def SysIsKShort (k : ℕ) {m n : ℕ} (E : Finset (TypedEquation m n)) : Prop :=
  ∀ e ∈ E, IsKShort k e

/-- Characterization of `SysIsKShort`. -/
theorem sysIsKShort_iff {k m n : ℕ} {E : Finset (TypedEquation m n)} :
    SysIsKShort k E ↔ ∀ e ∈ E, IsKShort k e := Iff.rfl

/-- A system `E` is `k`-special iff every equation in `E` is `k`-special (`main.tex:276`). -/
def SysIsKSpecial (k : ℕ) {m n : ℕ} (E : Finset (TypedEquation m n)) : Prop :=
  ∀ e ∈ E, IsKSpecialEq k e

/-- Characterization of `SysIsKSpecial`. -/
theorem sysIsKSpecial_iff {k m n : ℕ} {E : Finset (TypedEquation m n)} :
    SysIsKSpecial k E ↔ ∀ e ∈ E, IsKSpecialEq k e := Iff.rfl

/-! ## Example 1 (`ex:gpos`, Figure 1, `main.tex:139-149`) -/

/-- Equation `e_A = (0, 0, 0, 2, 2)` of Example 1 (`main.tex:141`). -/
@[expose] def exampleEqA : Equation 4 4 where
  r₁ := 0
  c₁ := 0
  r₂ := 0
  c₂ := 2
  len := 2
  len_pos := by omega
  r₁_bound := by omega
  c₁_bound := by omega
  r₂_bound := by omega
  c₂_bound := by omega

/-- Equation `e_B = (0, 0, 2, 0, 2)` of Example 1 (`main.tex:141`). -/
@[expose] def exampleEqB : Equation 4 4 where
  r₁ := 0
  c₁ := 0
  r₂ := 2
  c₂ := 0
  len := 2
  len_pos := by omega
  r₁_bound := by omega
  c₁_bound := by omega
  r₂_bound := by omega
  c₂_bound := by omega

/-- The $4 \times 4$ equation system `E = {e_A, e_B}` of Example 1 (`main.tex:140-141`). -/
@[expose] def exampleSystem : Finset (Equation 4 4) := {exampleEqA, exampleEqB}

theorem exampleSystem_card : exampleSystem.card = 2 := by decide

/-- The explicit $4 \times 4$ generic solution matrix over `Fin 8` (symbols `a..h` = `0..7`)
shown in Figure 1 (`main.tex:175-187`). -/
@[expose] def exampleMatrix : Matrix (Fin 4) (Fin 4) (Fin 8) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 0, 2 | 2, 0 => 0
    | 0, 1 | 0, 3 | 2, 1 => 1
    | 1, 0 | 1, 2 | 3, 0 => 2
    | 1, 1 | 1, 3 | 3, 1 => 3
    | 2, 2 => 4
    | 2, 3 => 5
    | 3, 2 => 6
    | _, _ => 7

/-- `exampleMatrix` is a solution of `exampleSystem`. -/
theorem exampleMatrix_isSolution : IsSolution exampleSystem exampleMatrix := by
  intro e he dr dc hdr hdc
  simp only [exampleSystem, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl
  · change dr < 2 at hdr; change dc < 2 at hdc
    interval_cases dr <;> interval_cases dc <;> rfl
  · change dr < 2 at hdr; change dc < 2 at hdc
    interval_cases dr <;> interval_cases dc <;> rfl

private theorem exampleEqA_pairs_iff (p q : Fin 4 × Fin 4) :
    exampleEqA.Pairs p q ↔
      (p = ((0, 0) : Fin 4 × Fin 4) ∧ q = (0, 2)) ∨ (p = (0, 2) ∧ q = (0, 0)) ∨
      (p = (0, 1) ∧ q = (0, 3)) ∨ (p = (0, 3) ∧ q = (0, 1)) ∨
      (p = (1, 0) ∧ q = (1, 2)) ∨ (p = (1, 2) ∧ q = (1, 0)) ∨
      (p = (1, 1) ∧ q = (1, 3)) ∨ (p = (1, 3) ∧ q = (1, 1)) := by
  constructor
  · rintro ⟨dr, dc, hdr, hdc, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · change dr < 2 at hdr; change dc < 2 at hdc
      change p.1.val = 0 + dr at h1; change p.2.val = 0 + dc at h2
      change q.1.val = 0 + dr at h3; change q.2.val = 2 + dc at h4
      interval_cases dr <;> interval_cases dc
      · exact Or.inl ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
    · change dr < 2 at hdr; change dc < 2 at hdc
      change p.1.val = 0 + dr at h1; change p.2.val = 2 + dc at h2
      change q.1.val = 0 + dr at h3; change q.2.val = 0 + dc at h4
      interval_cases dr <;> interval_cases dc
      · exact Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 0, by decide, by decide, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨0, 0, by decide, by decide, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨0, 1, by decide, by decide, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨0, 1, by decide, by decide, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨1, 0, by decide, by decide, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨1, 0, by decide, by decide, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨1, 1, by decide, by decide, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨1, 1, by decide, by decide, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem exampleEqB_pairs_iff (p q : Fin 4 × Fin 4) :
    exampleEqB.Pairs p q ↔
      (p = ((0, 0) : Fin 4 × Fin 4) ∧ q = (2, 0)) ∨ (p = (2, 0) ∧ q = (0, 0)) ∨
      (p = (0, 1) ∧ q = (2, 1)) ∨ (p = (2, 1) ∧ q = (0, 1)) ∨
      (p = (1, 0) ∧ q = (3, 0)) ∨ (p = (3, 0) ∧ q = (1, 0)) ∨
      (p = (1, 1) ∧ q = (3, 1)) ∨ (p = (3, 1) ∧ q = (1, 1)) := by
  constructor
  · rintro ⟨dr, dc, hdr, hdc, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · change dr < 2 at hdr; change dc < 2 at hdc
      change p.1.val = 0 + dr at h1; change p.2.val = 0 + dc at h2
      change q.1.val = 2 + dr at h3; change q.2.val = 0 + dc at h4
      interval_cases dr <;> interval_cases dc
      · exact Or.inl ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
    · change dr < 2 at hdr; change dc < 2 at hdc
      change p.1.val = 2 + dr at h1; change p.2.val = 0 + dc at h2
      change q.1.val = 0 + dr at h3; change q.2.val = 0 + dc at h4
      interval_cases dr <;> interval_cases dc
      · exact Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨Prod.ext (Fin.ext h1) (Fin.ext h2), Prod.ext (Fin.ext h3) (Fin.ext h4)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 0, by decide, by decide, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨0, 0, by decide, by decide, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨0, 1, by decide, by decide, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨0, 1, by decide, by decide, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨1, 0, by decide, by decide, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨1, 0, by decide, by decide, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨1, 1, by decide, by decide, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨1, 1, by decide, by decide, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem exampleSystem_edgeFinset :
    (posGraph exampleSystem).edgeFinset =
      ({s((0, 0), (0, 2)), s((0, 1), (0, 3)), s((1, 0), (1, 2)), s((1, 1), (1, 3)),
        s((0, 0), (2, 0)), s((0, 1), (2, 1)), s((1, 0), (3, 0)), s((1, 1), (3, 1))} :
        Finset (Sym2 (Fin 4 × Fin 4))) := by
  refine Finset.ext fun e => ?_
  induction e using Sym2.ind with
  | _ p q =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, posGraph_adj_iff]
    simp only [exampleSystem, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
      exampleEqA_pairs_iff, exampleEqB_pairs_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨_, h⟩
      rcases h with
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
         ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
         ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp
    · intro h
      rcases h with
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact ⟨by decide, by simp⟩

/-- The position graph `G_{pos}(exampleSystem)` has exactly 8 edges (`main.tex:146-148`). -/
theorem exampleSystem_edge_card : (posGraph exampleSystem).edgeFinset.card = 8 := by
  rw [exampleSystem_edgeFinset]
  decide

private theorem exampleSystem_adj_of_mem {p q : Fin 4 × Fin 4}
    (h : s(p, q) ∈ ({s((0, 0), (0, 2)), s((0, 1), (0, 3)), s((1, 0), (1, 2)), s((1, 1), (1, 3)),
      s((0, 0), (2, 0)), s((0, 1), (2, 1)), s((1, 0), (3, 0)), s((1, 1), (3, 1))} :
      Finset (Sym2 (Fin 4 × Fin 4)))) :
    (posGraph exampleSystem).Adj p q := by
  rw [← exampleSystem_edgeFinset, SimpleGraph.mem_edgeFinset] at h
  exact h

private def exampleRep (r : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  match r.1.val, r.2.val with
  | 0, 0 | 0, 2 | 2, 0 => (0, 0)
  | 0, 1 | 0, 3 | 2, 1 => (0, 1)
  | 1, 0 | 1, 2 | 3, 0 => (1, 0)
  | 1, 1 | 1, 3 | 3, 1 => (1, 1)
  | _, _ => r

private def exampleCellOfSym (x : Fin 8) : Fin 4 × Fin 4 :=
  match x.val with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | 3 => (1, 1)
  | 4 => (2, 2)
  | 5 => (2, 3)
  | 6 => (3, 2)
  | _ => (3, 3)

private theorem exampleRep_eq_cellOfSym (r : Fin 4 × Fin 4) :
    exampleRep r = exampleCellOfSym (exampleMatrix r.1 r.2) := by
  rcases r with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- Two cells of `exampleMatrix` carry the same symbol iff they belong to the same connected
component of `G_{pos}(exampleSystem)` (`main.tex:192-193`). -/
theorem exampleMatrix_eq_iff_reachable (p q : Fin 4 × Fin 4) :
    exampleMatrix p.1 p.2 = exampleMatrix q.1 q.2 ↔
      (posGraph exampleSystem).Reachable p q := by
  constructor
  · intro heq
    have hrep : ∀ r : Fin 4 × Fin 4,
        (posGraph exampleSystem).Reachable r (exampleRep r) := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact SimpleGraph.Reachable.refl _
        | exact (exampleSystem_adj_of_mem (by decide)).reachable
    have hsame : exampleRep p = exampleRep q := by
      rw [exampleRep_eq_cellOfSym, exampleRep_eq_cellOfSym, heq]
    exact (hrep p).trans (hsame ▸ (hrep q).symm)
  · exact isSolution_iff_reachable_eq.mp exampleMatrix_isSolution p q

/-- `G_{pos}(exampleSystem)` has exactly 8 connected components (`main.tex:192`). -/
theorem exampleSystem_component_card :
    Nat.card (posGraph exampleSystem).ConnectedComponent = 8 := by
  let f : (posGraph exampleSystem).ConnectedComponent → Fin 8 :=
    Quot.lift (fun p : Fin 4 × Fin 4 ↦ exampleMatrix p.1 p.2)
      (fun p q hr ↦ (exampleMatrix_eq_iff_reachable p q).mpr hr)
  have hbij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ heq
      induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | _ p =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with
        | _ q =>
          exact SimpleGraph.ConnectedComponent.sound
            ((exampleMatrix_eq_iff_reachable p q).mp heq)
    · intro x
      fin_cases x
      · exact ⟨(posGraph exampleSystem).connectedComponentMk (0, 0), rfl⟩
      · exact ⟨(posGraph exampleSystem).connectedComponentMk (0, 1), rfl⟩
      · exact ⟨(posGraph exampleSystem).connectedComponentMk (1, 0), rfl⟩
      · exact ⟨(posGraph exampleSystem).connectedComponentMk (1, 1), rfl⟩
      · exact ⟨(posGraph exampleSystem).connectedComponentMk (2, 2), rfl⟩
      · exact ⟨(posGraph exampleSystem).connectedComponentMk (2, 3), rfl⟩
      · exact ⟨(posGraph exampleSystem).connectedComponentMk (3, 2), rfl⟩
      · exact ⟨(posGraph exampleSystem).connectedComponentMk (3, 3), rfl⟩
  rw [Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

end Papers.arxiv_2608_13408
