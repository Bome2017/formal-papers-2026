module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Fair
   Division with Soft Conflicts", arXiv:2602.20929, https://arxiv.org/abs/2602.20929. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Fair Division with Soft Conflicts

This module formalizes Section 2 (`sec:prelim`, `main.tex:109-129`) and the open conjecture of
Section 6 (`main.tex:494-496`) of Hirotaka Yoneda and Masataka Yoneda, *Fair Division with Soft
Conflicts* (`arXiv:2602.20929`).

We build directly on the canonical indivisible fair-division carriers from
`CslibFrontier.GameTheory.FairDivision.Indivisible.Basic` (`BundleAllocation`, `MonotoneValuation`,
`AdditiveValuation`, `MonotoneValuation.IsEF1`) and Mathlib's `SimpleGraph`.

## Main definitions

* `Papers.arxiv_2602_20929.IsIdentical`: identical additive valuation profiles.
* `Papers.arxiv_2602_20929.identicalValuation`: constructs an identical additive valuation from
  a single nonnegative item valuation.
* `Papers.arxiv_2602_20929.IsBalanced`: balanced allocations (`|A_i| - |A_j| ≤ 1`).
* `Papers.arxiv_2602_20929.edgeCount`, `violatedEdges`, `violations`: conflict-graph edge count
  and soft-conflict violation count.
* `Papers.arxiv_2602_20929.deg`, `degIn`, `edgesIn`, `edgesBetween`: vertex degree, degree into
  a subset, internal edges `E(X)`, and cut edges `E(X, Y)`.
* `Papers.arxiv_2602_20929.padValuation`, `padGraph`, `stripDummies`: adding and removing
  zero-valued isolated dummy goods (`main.tex:126`).
* `Papers.arxiv_2602_20929.SoftConflictConjecture`: Section 6 conjecture (`main.tex:494-496`).

## Main results

* `Papers.arxiv_2602_20929.isEF1_iff_paper`: equivalence between `MonotoneValuation.IsEF1` and
  Definition 1 (`main.tex:117-119`).
* `Papers.arxiv_2602_20929.violations_relabel`, `violations_eq_sum_edgesIn`,
  `violations_le_edgeCount`: invariance, bundle decomposition, and upper bound for violations.
* `Papers.arxiv_2602_20929.edgesBetween_ncard_eq_sum_degIn`,
  `sum_deg_eq_two_mul_edgeCount`: graph double-counting identities.
* `Papers.arxiv_2602_20929.violations_assignRound`: exact violation increase when assigning one
  fresh good to each agent.
* `Papers.arxiv_2602_20929.isEF1_stripDummies`, `violations_stripDummies`,
  `isBalanced_stripDummies`: preservation of EF1, violations, and balance when removing dummy goods.
-/

public section

namespace Papers.arxiv_2602_20929

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### EF1 Equivalence, Identical Valuations, and Balanced Allocations -/

/-- Equivalence between `CslibFrontier`'s `MonotoneValuation.IsEF1` and the paper's Definition 1
(`main.tex:117-119`): for all `i ≠ j`, either `A_j = ∅` or `v_i(A_i) ≥ v_i(A_j \ {g})` for some
`g ∈ A_j`. -/
theorem isEF1_iff_paper {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    V.IsEF1 A ↔
      ∀ i j : Fin n, i ≠ j →
        A.bundle j = ∅ ∨ ∃ g ∈ A.bundle j, V.val i (A.bundle j \ {g}) ≤ V.val i (A.bundle i) := by
  constructor
  · intro hEF1 i j _
    rcases (A.bundle j).eq_empty_or_nonempty with hEmpty | ⟨g, hg⟩
    · exact Or.inl hEmpty
    · rcases hEF1 i j with hle | hEx
      · exact Or.inr ⟨g, hg, (V.mono i Finset.sdiff_subset).trans hle⟩
      · exact Or.inr hEx
  · intro h i j
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inl le_rfl
    · rcases h i j hij with hEmpty | hEx
      · exact Or.inl (hEmpty ▸ V.mono i (Finset.empty_subset _))
      · exact Or.inr hEx

/-- An additive valuation profile is *identical* when all agents share the same item valuation
function (`main.tex:113`). -/
def IsIdentical {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (W : AdditiveValuation n m R) : Prop :=
  ∀ i j : Fin n, W.weight i = W.weight j

/-- Characterization of `IsIdentical`. -/
theorem isIdentical_iff {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    {W : AdditiveValuation n m R} :
    IsIdentical W ↔ ∀ i j : Fin n, W.weight i = W.weight j :=
  Iff.rfl

/-- Construct an identical additive valuation profile for `n` agents from a single nonnegative item
valuation `w : Fin m → R`. -/
def identicalValuation (n : ℕ) {m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (w : Fin m → R) (hw : ∀ g : Fin m, 0 ≤ w g) : AdditiveValuation n m R where
  weight _ := w
  weight_nonneg _ := hw

/-- Each agent in `identicalValuation n w hw` has item valuation `w`. -/
@[simp]
theorem identicalValuation_weight (n : ℕ) {m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (w : Fin m → R) (hw : ∀ g : Fin m, 0 ≤ w g) (i : Fin n) :
    (identicalValuation n w hw).weight i = w := by
  rfl

/-- `identicalValuation` satisfies `IsIdentical`. -/
theorem isIdentical_identicalValuation (n : ℕ) {m : ℕ} {R : Type*}
    [AddCommMonoid R] [PartialOrder R] (w : Fin m → R) (hw : ∀ g : Fin m, 0 ≤ w g) :
    IsIdentical (identicalValuation n w hw) :=
  fun _ _ ↦ rfl

/-- An allocation is *balanced* if bundle sizes differ by at most `1` (`main.tex:124`). -/
def IsBalanced {n m : ℕ} (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, (A.bundle i).card ≤ (A.bundle j).card + 1

/-- Characterization of `IsBalanced`. -/
theorem isBalanced_iff {n m : ℕ} {A : BundleAllocation n m} :
    IsBalanced A ↔ ∀ i j : Fin n, (A.bundle i).card ≤ (A.bundle j).card + 1 :=
  Iff.rfl

/-- Characterization of `IsBalanced` in terms of integer absolute difference `||A_i| - |A_j|| ≤ 1`.
-/
theorem isBalanced_iff_abs_sub_le_one {n m : ℕ} (A : BundleAllocation n m) :
    IsBalanced A ↔ ∀ i j : Fin n, |((A.bundle i).card : ℤ) - (A.bundle j).card| ≤ 1 := by
  constructor
  · intro h i j
    rw [abs_le]
    have h1 := h i j
    have h2 := h j i
    omega
  · intro h i j
    have hij := (abs_le.mp (h i j)).2
    omega

/-- The empty allocation is balanced. -/
theorem isBalanced_empty {n m : ℕ} : IsBalanced (BundleAllocation.empty : BundleAllocation n m) :=
  fun _ _ ↦ by simp

/-- Permuting bundles across agents preserves balance. -/
theorem isBalanced_relabel {n m : ℕ} {A : BundleAllocation n m} (σ : Equiv.Perm (Fin n)) :
    IsBalanced (A.relabel σ) ↔ IsBalanced A := by
  constructor
  · intro h i j
    simpa [BundleAllocation.relabel_bundle] using h (σ.symm i) (σ.symm j)
  · intro h i j
    exact h (σ i) (σ j)

/-- An allocation whose bundles all have the same cardinality `c` is balanced. -/
theorem isBalanced_of_const_card {n m : ℕ} {A : BundleAllocation n m} (c : ℕ)
    (hc : ∀ i : Fin n, (A.bundle i).card = c) : IsBalanced A :=
  fun i j ↦ by rw [hc i, hc j]; exact Nat.le_succ c

/-! ### Conflict Graph Quantities and Violations -/

/-- Number of edges `|E|` in a conflict graph `G` on `Fin m`. -/
noncomputable def edgeCount {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ :=
  G.edgeSet.ncard

/-- Set of conflict edges violated by allocation `A`: edges `{u, v} ∈ E` with `{u, v} ⊆ A_i` for
some agent `i` (`main.tex:122`). -/
def violatedEdges {n m : ℕ} (G : SimpleGraph (Fin m)) (A : BundleAllocation n m) :
    Set (Sym2 (Fin m)) :=
  {e ∈ G.edgeSet | ∃ i : Fin n, ∀ u ∈ e, u ∈ A.bundle i}

/-- Number of conflict violations in allocation `A` with respect to conflict graph `G`. -/
noncomputable def violations {n m : ℕ} (G : SimpleGraph (Fin m)) (A : BundleAllocation n m) : ℕ :=
  (violatedEdges G A).ncard

/-- Degree `d(v)` of vertex `v` in `G` (`main.tex:128`). -/
noncomputable def deg {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) : ℕ :=
  (G.neighborSet v).ncard

/-- Number `d_X(v)` of neighbors of `v` in `G` lying in subset `X` (`main.tex:128`). -/
noncomputable def degIn {m : ℕ} (G : SimpleGraph (Fin m)) (X : Finset (Fin m)) (v : Fin m) : ℕ :=
  (G.neighborSet v ∩ (X : Set (Fin m))).ncard

/-- Set `E(X)` of edges of `G` with both endpoints in `X` (`main.tex:128`). -/
def edgesIn {m : ℕ} (G : SimpleGraph (Fin m)) (X : Finset (Fin m)) : Set (Sym2 (Fin m)) :=
  {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ X}

/-- Set `E(X, Y)` of edges of `G` with one endpoint in `X` and the other in `Y` (`main.tex:128`).
-/
def edgesBetween {m : ℕ} (G : SimpleGraph (Fin m)) (X Y : Finset (Fin m)) : Set (Sym2 (Fin m)) :=
  {e ∈ G.edgeSet | ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)}

/-- Membership characterization for `violatedEdges`. -/
theorem mem_violatedEdges {n m : ℕ} {G : SimpleGraph (Fin m)} {A : BundleAllocation n m}
    {e : Sym2 (Fin m)} :
    e ∈ violatedEdges G A ↔ e ∈ G.edgeSet ∧ ∃ i : Fin n, ∀ u ∈ e, u ∈ A.bundle i :=
  Iff.rfl

/-- Membership characterization for `edgesIn`. -/
theorem mem_edgesIn {m : ℕ} {G : SimpleGraph (Fin m)} {X : Finset (Fin m)} {e : Sym2 (Fin m)} :
    e ∈ edgesIn G X ↔ e ∈ G.edgeSet ∧ ∀ u ∈ e, u ∈ X :=
  Iff.rfl

/-- Membership characterization for `edgesBetween`. -/
theorem mem_edgesBetween {m : ℕ} {G : SimpleGraph (Fin m)} {X Y : Finset (Fin m)}
    {e : Sym2 (Fin m)} :
    e ∈ edgesBetween G X Y ↔ e ∈ G.edgeSet ∧ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y) :=
  Iff.rfl

/-- `edgeCount G` is `G.edgeSet.ncard`. -/
theorem edgeCount_eq_ncard {m : ℕ} (G : SimpleGraph (Fin m)) :
    edgeCount G = G.edgeSet.ncard := by rfl

/-- `violations G A` is `(violatedEdges G A).ncard`. -/
theorem violations_eq_ncard {n m : ℕ} (G : SimpleGraph (Fin m)) (A : BundleAllocation n m) :
    violations G A = (violatedEdges G A).ncard := by rfl

/-- `deg G v` is `(G.neighborSet v).ncard`. -/
theorem deg_eq_ncard {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) :
    deg G v = (G.neighborSet v).ncard := by rfl

/-- `degIn G X v` is `(G.neighborSet v ∩ X).ncard`. -/
theorem degIn_eq_ncard {m : ℕ} (G : SimpleGraph (Fin m)) (X : Finset (Fin m)) (v : Fin m) :
    degIn G X v = (G.neighborSet v ∩ (X : Set (Fin m))).ncard := by rfl

/-- Existence of a violated edge implies `1 ≤ violations G A`. -/
theorem one_le_violations_of_mem {n m : ℕ} {G : SimpleGraph (Fin m)} {A : BundleAllocation n m}
    {e : Sym2 (Fin m)} (he : e ∈ violatedEdges G A) :
    1 ≤ violations G A :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he⟩

/-- `edgeCount G` agrees with `G.edgeFinset.card`. -/
theorem edgeCount_eq_card_edgeFinset {m : ℕ} (G : SimpleGraph (Fin m)) [Fintype G.edgeSet] :
    edgeCount G = G.edgeFinset.card := by
  rw [edgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- `deg G v` agrees with `G.degree v`. -/
theorem deg_eq_degree {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) [Fintype (G.neighborSet v)] :
    deg G v = G.degree v := by
  rw [deg, ← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- `degIn G X v` equals the number of elements of `X` adjacent to `v`. -/
theorem degIn_eq_card_filter {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (X : Finset (Fin m)) (v : Fin m) :
    degIn G X v = (X.filter fun u ↦ G.Adj v u).card := by
  rw [degIn]
  have hEq : G.neighborSet v ∩ (X : Set (Fin m)) =
      ((X.filter fun u ↦ G.Adj v u : Finset (Fin m)) : Set (Fin m)) := by
    ext u
    simp [SimpleGraph.mem_neighborSet, and_comm]
  rw [hEq, Set.ncard_coe_finset]

/-- Degree into any subset `X` is bounded by full degree. -/
theorem degIn_le_deg {m : ℕ} (G : SimpleGraph (Fin m)) (X : Finset (Fin m)) (v : Fin m) :
    degIn G X v ≤ deg G v :=
  Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

/-- Degree into any subset `X` is bounded by `|X|`. -/
theorem degIn_le_card {m : ℕ} (G : SimpleGraph (Fin m)) (X : Finset (Fin m)) (v : Fin m) :
    degIn G X v ≤ X.card := by
  rw [degIn, ← Set.ncard_coe_finset X]
  exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)

/-- Degree into the empty set is `0`. -/
@[simp]
theorem degIn_empty {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) : degIn G ∅ v = 0 := by
  simp [degIn]

/-- Degree into a disjoint union is the sum of degrees. -/
theorem degIn_union_of_disjoint {m : ℕ} (G : SimpleGraph (Fin m)) {X Y : Finset (Fin m)}
    (hXY : Disjoint X Y) (v : Fin m) :
    degIn G (X ∪ Y) v = degIn G X v + degIn G Y v := by
  classical
  rw [degIn_eq_card_filter, degIn_eq_card_filter, degIn_eq_card_filter, Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hXY)

/-- Degree into `insert u X` (for `u ∉ X`) increases by `1` iff `G.Adj v u`. -/
theorem degIn_insert_of_notMem {m : ℕ} (G : SimpleGraph (Fin m)) {X : Finset (Fin m)} {u : Fin m}
    (hu : u ∉ X) (v : Fin m) :
    degIn G (insert u X) v = degIn G X v + (by classical exact if G.Adj v u then 1 else 0) := by
  classical
  rw [degIn_eq_card_filter, degIn_eq_card_filter, Finset.filter_insert]
  split_ifs with hadj
  · rw [Finset.card_insert_of_notMem (by simp [hu])]
  · simp

/-- Degree into a pairwise-disjoint `biUnion` is the sum of degrees into each part. -/
theorem degIn_biUnion {m : ℕ} {ι : Type*} (G : SimpleGraph (Fin m)) (s : Finset ι)
    (f : ι → Finset (Fin m)) (hdisj : (s : Set ι).PairwiseDisjoint f) (v : Fin m) :
    degIn G (s.biUnion f) v = ∑ i ∈ s, degIn G (f i) v := by
  classical
  simp only [degIn_eq_card_filter, Finset.filter_biUnion]
  exact Finset.card_biUnion fun i hi j hj hij ↦
    Finset.disjoint_filter_filter (hdisj hi hj hij)

/-- The empty allocation has zero conflict violations. -/
@[simp]
theorem violations_empty {n m : ℕ} (G : SimpleGraph (Fin m)) :
    violations G (BundleAllocation.empty : BundleAllocation n m) = 0 := by
  have h : violatedEdges G (BundleAllocation.empty : BundleAllocation n m) = ∅ := by
    ext e
    simp only [violatedEdges, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro _ i hall
    induction e using Sym2.ind with
    | _ u v =>
      have hu := hall u (Sym2.mem_mk_left u v)
      simp at hu
  simp [violations, h]

/-- Total conflict violations never exceed `edgeCount G`. -/
theorem violations_le_edgeCount {n m : ℕ} (G : SimpleGraph (Fin m)) (A : BundleAllocation n m) :
    violations G A ≤ edgeCount G :=
  Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)

/-- Permuting bundles across agents leaves the number of conflict violations unchanged. -/
theorem violations_relabel {n m : ℕ} (G : SimpleGraph (Fin m)) (A : BundleAllocation n m)
    (σ : Equiv.Perm (Fin n)) :
    violations G (A.relabel σ) = violations G A := by
  unfold violations violatedEdges
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, BundleAllocation.relabel_bundle]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- Every violated edge lies in `E(A_i)` for a unique agent `i`, so `violations G A` equals the sum
of `|E(A_i)|` over all agents. -/
theorem violations_eq_sum_edgesIn {n m : ℕ} (G : SimpleGraph (Fin m)) (A : BundleAllocation n m) :
    violations G A = ∑ i : Fin n, (edgesIn G (A.bundle i)).ncard := by
  classical
  have hEq : violatedEdges G A =
      ((Finset.univ.biUnion fun i : Fin n ↦
        G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ A.bundle i : Finset (Sym2 (Fin m))) :
        Set (Sym2 (Fin m))) := by
    ext e
    simp [violatedEdges, SimpleGraph.mem_edgeFinset]
  rw [violations, hEq, Set.ncard_coe_finset]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : edgesIn G (A.bundle i) =
        ((G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ A.bundle i : Finset (Sym2 (Fin m))) :
          Set (Sym2 (Fin m))) := by
      ext e
      simp [edgesIn, SimpleGraph.mem_edgeFinset]
    rw [hi, Set.ncard_coe_finset]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun e hei hej ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hu_i := (Finset.mem_filter.mp hei).2 u (Sym2.mem_mk_left u v)
      have hu_j := (Finset.mem_filter.mp hej).2 u (Sym2.mem_mk_left u v)
      exact hij (A.eq_of_mem_bundle hu_i hu_j)

/-- For disjoint vertex sets `X` and `Y`, `|E(X, Y)| = ∑_{y ∈ Y} d_X(y)`. -/
theorem edgesBetween_ncard_eq_sum_degIn {m : ℕ} (G : SimpleGraph (Fin m)) {X Y : Finset (Fin m)}
    (hXY : Disjoint X Y) :
    (edgesBetween G X Y).ncard = ∑ y ∈ Y, degIn G X y := by
  classical
  let P : Finset (Fin m × Fin m) := (X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2
  have hImg : edgesBetween G X Y = ((P.image fun p ↦ s(p.1, p.2) : Finset (Sym2 (Fin m))) :
      Set (Sym2 (Fin m))) := by
    ext e
    simp only [edgesBetween, P, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_product, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨he, x, hx, y, hy, rfl⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, by simpa using he⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hadj⟩, rfl⟩
      exact ⟨by simpa using hadj, x, hx, y, hy, rfl⟩
  have hInj : Set.InjOn (fun p : Fin m × Fin m ↦ s(p.1, p.2)) (P : Set (Fin m × Fin m)) := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
    have hx₁ : x₁ ∈ X := (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1
    have hy₂ : y₂ ∈ Y := (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hx₁ (Finset.disjoint_right.mp hXY hy₂)
  rw [hImg, Set.ncard_coe_finset, Finset.card_image_of_injOn hInj]
  have hCard : P.card = ∑ y ∈ Y, (X.filter fun x ↦ G.Adj y x).card := by
    have hP : P = Y.biUnion fun y ↦ (X.filter fun x ↦ G.Adj y x).map
        ⟨fun x ↦ (x, y), fun _ _ h ↦ congrArg Prod.fst h⟩ := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨hx, hy⟩, hadj⟩
        exact ⟨y, hy, x, ⟨hx, G.adj_symm hadj⟩, rfl⟩
      · rintro ⟨y', hy', x', ⟨hx', hadj⟩, hEq⟩
        cases hEq
        exact ⟨⟨hx', hy'⟩, G.adj_symm hadj⟩
    rw [hP, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun y _ ↦ Finset.card_map _
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.snd hEq).symm
  rw [hCard]
  exact Finset.sum_congr rfl fun y _ ↦ (degIn_eq_card_filter G X y).symm

/-- Handshaking lemma in terms of `deg` and `edgeCount`: `∑_v d(v) = 2 |E|`. -/
theorem sum_deg_eq_two_mul_edgeCount {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∑ v : Fin m, deg G v = 2 * edgeCount G := by
  classical
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [edgeCount_eq_card_edgeFinset]
  simpa only [deg_eq_degree] using h

/-- For a simple graph on `m` vertices, `2 |E| ≤ m * (m - 1)`. -/
theorem two_mul_edgeCount_le {m : ℕ} (G : SimpleGraph (Fin m)) :
    2 * edgeCount G ≤ m * (m - 1) := by
  classical
  rw [← sum_deg_eq_two_mul_edgeCount]
  calc ∑ v : Fin m, deg G v
      ≤ ∑ _v : Fin m, (m - 1) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [deg_eq_degree]
        have h := G.degree_lt_card_verts v
        simp only [Fintype.card_fin] at h
        omega
    _ = m * (m - 1) := by simp

/-- For a simple graph on `m` vertices, `|E| ≤ m^2` over `ℝ`. -/
theorem edgeCount_le_sq_real {m : ℕ} (G : SimpleGraph (Fin m)) :
    (edgeCount G : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h := two_mul_edgeCount_le G
  have h2 : edgeCount G ≤ m * m := by
    have : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
    omega
  exact_mod_cast (by simpa [sq] using h2 : edgeCount G ≤ m ^ 2)

/-- Adding a single fresh good `g ∉ A.allocatedGoods` to agent `i` increases violations by
`d_{A_i}(g)`. -/
theorem violations_giveGood {n m : ℕ} (G : SimpleGraph (Fin m)) (A : BundleAllocation n m)
    (i : Fin n) (g : Fin m) (hg : g ∉ A.allocatedGoods) :
    violations G (A.giveGood i g hg) = violations G A + degIn G (A.bundle i) g := by
  classical
  rw [violations_eq_sum_edgesIn, violations_eq_sum_edgesIn]
  have hNotMem : g ∉ A.bundle i := fun hmem ↦ hg (BundleAllocation.mem_allocatedGoods.mpr ⟨i, hmem⟩)
  have hSplit :
      (edgesIn G (insert g (A.bundle i))).ncard =
        (edgesIn G (A.bundle i)).ncard + degIn G (A.bundle i) g := by
    let E₀ := G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ A.bundle i
    let E₁ := G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ insert g (A.bundle i)
    let Enew := ((A.bundle i).filter fun u ↦ G.Adj g u).image fun u ↦ s(g, u)
    have hE₀ : edgesIn G (A.bundle i) = (E₀ : Set (Sym2 (Fin m))) := by
      ext e; simp [edgesIn, E₀, SimpleGraph.mem_edgeFinset]
    have hE₁ : edgesIn G (insert g (A.bundle i)) = (E₁ : Set (Sym2 (Fin m))) := by
      ext e; simp [edgesIn, E₁, SimpleGraph.mem_edgeFinset]
    have hUnion : E₁ = E₀ ∪ Enew := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [E₁, E₀, Enew, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        constructor
        · rintro ⟨hadj, hx | hx, hy | hy⟩
          · exact absurd (hx.trans hy.symm) (G.ne_of_adj hadj)
          · exact Or.inr ⟨y, ⟨hy, hx ▸ hadj⟩, by rw [hx]⟩
          · exact Or.inr ⟨x, ⟨hx, hy ▸ G.adj_symm hadj⟩, by rw [hy, Sym2.eq_swap]⟩
          · exact Or.inl ⟨hadj, hx, hy⟩
        · rintro (⟨hadj, hx, hy⟩ | ⟨u, ⟨hu, hadj⟩, hEq⟩)
          · exact ⟨hadj, Or.inr hx, Or.inr hy⟩
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hadj, Or.inl rfl, Or.inr hu⟩
            · exact ⟨G.adj_symm hadj, Or.inr hu, Or.inl rfl⟩
    have hDisj : Disjoint E₀ Enew := by
      refine Finset.disjoint_left.mpr fun e he₀ henew ↦ ?_
      rcases Finset.mem_image.mp henew with ⟨u, _, rfl⟩
      exact hNotMem ((Finset.mem_filter.mp he₀).2 g (Sym2.mem_mk_left g u))
    have hCardNew : Enew.card = degIn G (A.bundle i) g := by
      rw [degIn_eq_card_filter]
      refine Finset.card_image_of_injOn fun u₁ _ u₂ _ hEq ↦ ?_
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [hE₁, hE₀, Set.ncard_coe_finset, Set.ncard_coe_finset, hUnion,
      Finset.card_union_of_disjoint hDisj, hCardNew]
  have hTerm : ∀ j : Fin n,
      (edgesIn G ((A.giveGood i g hg).bundle j)).ncard =
        (edgesIn G (A.bundle j)).ncard + if j = i then degIn G (A.bundle i) g else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [BundleAllocation.giveGood_bundle_self, ite_eq_left rfl, hSplit]
    · rw [BundleAllocation.giveGood_bundle_of_ne A g hg hji, ite_eq_right hji, add_zero]
  simp only [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Assign a round of `n` distinct unallocated goods `g : Fin n ↪ Fin m`, giving `g i` to agent
`i`. -/
def assignRound {n m : ℕ} (A : BundleAllocation n m) (g : Fin n ↪ Fin m)
    (hdisj : ∀ i : Fin n, g i ∉ A.allocatedGoods) : BundleAllocation n m where
  bundle i := insert (g i) (A.bundle i)
  pairwiseDisjoint i j hij := by
    refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with hEq | hmem
      · exact hij (g.injective hEq)
      · exact hdisj i (BundleAllocation.mem_allocatedGoods.mpr ⟨j, hmem⟩)
    · refine Finset.disjoint_insert_right.mpr ⟨?_, A.pairwiseDisjoint hij⟩
      intro hmem
      exact hdisj j (BundleAllocation.mem_allocatedGoods.mpr ⟨i, hmem⟩)

/-- Bundle of agent `i` after `assignRound`. -/
@[simp]
theorem assignRound_bundle {n m : ℕ} (A : BundleAllocation n m) (g : Fin n ↪ Fin m)
    (hdisj : ∀ i : Fin n, g i ∉ A.allocatedGoods) (i : Fin n) :
    (assignRound A g hdisj).bundle i = insert (g i) (A.bundle i) := by
  rfl

/-- Allocated goods after `assignRound`. -/
theorem allocatedGoods_assignRound {n m : ℕ} (A : BundleAllocation n m) (g : Fin n ↪ Fin m)
    (hdisj : ∀ i : Fin n, g i ∉ A.allocatedGoods) :
    (assignRound A g hdisj).allocatedGoods = A.allocatedGoods ∪ Finset.univ.image g := by
  ext x
  simp only [BundleAllocation.mem_allocatedGoods, assignRound_bundle, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl | hmem⟩
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨i, hmem⟩
  · rintro (⟨i, hmem⟩ | ⟨i, rfl⟩)
    · exact ⟨i, Or.inr hmem⟩
    · exact ⟨i, Or.inl rfl⟩

/-- Assigning one fresh good `g i` to each agent `i` increases violations by exactly
`∑ i, d_{A_i}(g i)` (no edge inside `{g 0, ..., g (n-1)}` is violated). -/
theorem violations_assignRound {n m : ℕ} (G : SimpleGraph (Fin m)) (A : BundleAllocation n m)
    (g : Fin n ↪ Fin m) (hdisj : ∀ i : Fin n, g i ∉ A.allocatedGoods) :
    violations G (assignRound A g hdisj) =
      violations G A + ∑ i : Fin n, degIn G (A.bundle i) (g i) := by
  classical
  rw [violations_eq_sum_edgesIn, violations_eq_sum_edgesIn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := violations_giveGood G A i (g i) (hdisj i)
  rw [violations_eq_sum_edgesIn, violations_eq_sum_edgesIn] at h1
  have hdiff :
      ∑ j ∈ Finset.univ.erase i, (edgesIn G ((A.giveGood i (g i) (hdisj i)).bundle j)).ncard =
        ∑ j ∈ Finset.univ.erase i, (edgesIn G (A.bundle j)).ncard := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [BundleAllocation.giveGood_bundle_of_ne A (g i) (hdisj i) (Finset.ne_of_mem_erase hj)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiff,
    BundleAllocation.giveGood_bundle_self] at h1
  simpa only [assignRound_bundle] using Nat.add_right_cancel (by omega :
    (edgesIn G (insert (g i) (A.bundle i))).ncard +
      ∑ j ∈ Finset.univ.erase i, (edgesIn G (A.bundle j)).ncard =
    ((edgesIn G (A.bundle i)).ncard + degIn G (A.bundle i) (g i)) +
      ∑ j ∈ Finset.univ.erase i, (edgesIn G (A.bundle j)).ncard)

/-- Cut edges `E(P, M)` lie inside `E(P ∪ M) \ E(P)` whenever `P` and `M` are disjoint. -/
theorem edgesBetween_subset_sdiff {m : ℕ} (G : SimpleGraph (Fin m)) {P M : Finset (Fin m)}
    (hPM : Disjoint P M) :
    edgesBetween G P M ⊆ edgesIn G (P ∪ M) \ edgesIn G P := by
  intro e ⟨he, x, hx, y, hy, hEq⟩
  subst hEq
  refine ⟨⟨he, fun u hu ↦ ?_⟩, fun hIn ↦ ?_⟩
  · rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact Finset.mem_union_left M hx
    · exact Finset.mem_union_right P hy
  · have hyP := hIn.2 y (Sym2.mem_mk_right x y)
    exact Finset.disjoint_left.mp hPM hyP hy

/-- `edgesIn` is monotone in the vertex subset. -/
theorem edgesIn_mono {m : ℕ} (G : SimpleGraph (Fin m)) {X Y : Finset (Fin m)} (hXY : X ⊆ Y) :
    edgesIn G X ⊆ edgesIn G Y :=
  fun _ ⟨he, hall⟩ ↦ ⟨he, fun u hu ↦ hXY (hall u hu)⟩

/-- Cardinality decomposition `|E(Y) \ E(X)| + |E(X)| = |E(Y)|` for `X ⊆ Y`. -/
theorem edgesIn_sdiff_ncard_add {m : ℕ} (G : SimpleGraph (Fin m)) {X Y : Finset (Fin m)}
    (hXY : X ⊆ Y) :
    (edgesIn G Y \ edgesIn G X).ncard + (edgesIn G X).ncard = (edgesIn G Y).ncard :=
  Set.ncard_sdiff_add_ncard_of_subset (edgesIn_mono G hXY) (Set.toFinite _)

/-- Telescoping bound `|E(P, M)| + |E(P)| ≤ |E(P ∪ M)|` for disjoint `P, M`. -/
theorem edgesBetween_ncard_le_edgesIn_sdiff {m : ℕ} (G : SimpleGraph (Fin m))
    {P M : Finset (Fin m)} (hPM : Disjoint P M) :
    (edgesBetween G P M).ncard + (edgesIn G P).ncard ≤ (edgesIn G (P ∪ M)).ncard := by
  have hSub := edgesBetween_subset_sdiff G hPM
  have hLe := Set.ncard_le_ncard hSub (Set.toFinite _)
  have hAdd := edgesIn_sdiff_ncard_add G (Finset.subset_union_left (s₁ := P) (s₂ := M))
  omega

/-- Edges inside any subset `X` are at most `edgeCount G`. -/
theorem edgesIn_ncard_le_edgeCount {m : ℕ} (G : SimpleGraph (Fin m)) (X : Finset (Fin m)) :
    (edgesIn G X).ncard ≤ edgeCount G :=
  Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)

/-- No edges lie inside the empty vertex subset. -/
theorem edgesIn_empty_ncard {m : ℕ} (G : SimpleGraph (Fin m)) :
    (edgesIn G ∅).ncard = 0 := by
  have hEmpty : edgesIn G ∅ = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [edgesIn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hall⟩
      exact Finset.notMem_empty x (hall x (Sym2.mem_mk_left x y))
  rw [hEmpty, Set.ncard_empty]

/-- If every bundle in `A` is empty (equivalently `A.allocatedGoods = ∅`), `A` has `0` violations.
-/
theorem violations_eq_zero_of_allocatedGoods_empty {n m : ℕ} (G : SimpleGraph (Fin m))
    {A : BundleAllocation n m} (hEmpty : A.allocatedGoods = ∅) :
    violations G A = 0 := by
  have hVEmpty : violatedEdges G A = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [violatedEdges, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, i, hall⟩
      have hx := BundleAllocation.mem_allocatedGoods.mpr ⟨i, hall x (Sym2.mem_mk_left x y)⟩
      rw [hEmpty] at hx
      exact Finset.notMem_empty x hx
  rw [violations, hVEmpty, Set.ncard_empty]

/-- Every vertex degree in a graph on `Fin m` is at most `m`. -/
theorem deg_le_verts {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) : deg G v ≤ m := by
  have hEq : deg G v = degIn G Finset.univ v := by
    rw [deg, degIn]
    congr 1
    ext w
    simp
  rw [hEq]
  exact (degIn_le_card G Finset.univ v).trans (by simp)

/-! ### Dummy Goods: Padding and Stripping (`main.tex:126`) -/

/-- Pad an additive valuation profile on `m` goods with `d` zero-valued dummy goods. -/
def padValuation {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (W : AdditiveValuation n m R) (d : ℕ) : AdditiveValuation n (m + d) R where
  weight i g := if h : g.val < m then W.weight i ⟨g.val, h⟩ else 0
  weight_nonneg i g := by
    split_ifs with h
    · exact W.weight_nonneg i ⟨g.val, h⟩
    · exact le_rfl

/-- Weight formula for `padValuation`. -/
theorem padValuation_weight {n m : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (W : AdditiveValuation n m R) (d : ℕ) (i : Fin n) (g : Fin (m + d)) :
    (padValuation W d).weight i g = if h : g.val < m then W.weight i ⟨g.val, h⟩ else 0 := by
  rfl

/-- Pad a conflict graph on `m` goods with `d` isolated dummy goods (`main.tex:126`). -/
def padGraph {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) : SimpleGraph (Fin (m + d)) where
  Adj u v := ∃ (hu : u.val < m) (hv : v.val < m), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, G.adj_symm hadj⟩⟩
  loopless := ⟨fun _ ⟨hu, _, hadj⟩ ↦ G.loopless.irrefl ⟨_, hu⟩ hadj⟩

/-- Remove the `d` dummy goods (indices `≥ m`) from an allocation on `m + d` goods. -/
def stripDummies {n m d : ℕ} (A : BundleAllocation n (m + d)) : BundleAllocation n m where
  bundle i := Finset.univ.filter fun g : Fin m ↦ Fin.castAdd d g ∈ A.bundle i
  pairwiseDisjoint i j hij := by
    refine Finset.disjoint_left.mpr fun g hgi hgj ↦ ?_
    have hi := (Finset.mem_filter.mp hgi).2
    have hj := (Finset.mem_filter.mp hgj).2
    exact hij (A.eq_of_mem_bundle hi hj)

/-- Membership characterization for `stripDummies`. -/
@[simp]
theorem mem_stripDummies {n m d : ℕ} (A : BundleAllocation n (m + d)) (i : Fin n) (g : Fin m) :
    g ∈ (stripDummies A).bundle i ↔ Fin.castAdd d g ∈ A.bundle i := by
  simp [stripDummies]

/-- Stripping dummy goods preserves completeness. -/
theorem isComplete_stripDummies {n m d : ℕ} {A : BundleAllocation n (m + d)} (hA : A.IsComplete) :
    (stripDummies A).IsComplete := fun g ↦ by
  obtain ⟨i, hi⟩ := hA (Fin.castAdd d g)
  exact ⟨i, (mem_stripDummies A i g).mpr hi⟩

/-- Bundle valuation under `padValuation` ignores dummy goods. -/
theorem bundleVal_padValuation {n m d : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (W : AdditiveValuation n m R) (i : Fin n) (S : Finset (Fin (m + d))) :
    (padValuation W d).bundleVal i S =
      W.bundleVal i (Finset.univ.filter fun g : Fin m ↦ Fin.castAdd d g ∈ S) := by
  unfold AdditiveValuation.bundleVal
  let emb : Fin m ↪ Fin (m + d) := Fin.castAddEmb d
  have hSum : ∑ g ∈ Finset.univ.filter (fun g : Fin m ↦ Fin.castAdd d g ∈ S), W.weight i g =
      ∑ x ∈ (Finset.univ.filter (fun g : Fin m ↦ Fin.castAdd d g ∈ S)).map emb,
        (padValuation W d).weight i x := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [emb, padValuation]
  rw [hSum]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨g, hg, rfl⟩
    exact (Finset.mem_filter.mp hg).2
  · intro x hx hnot
    by_cases hxm : x.val < m
    · exfalso
      apply hnot
      refine Finset.mem_map.mpr ⟨⟨x.val, hxm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [Fin.castAdd] using hx
      · ext; rfl
    · simp [padValuation, hxm]

/-- Removing zero-valued dummy goods preserves `EF1` (`main.tex:126`). -/
theorem isEF1_stripDummies {n m d : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] (W : AdditiveValuation n m R) {A : BundleAllocation n (m + d)}
    (hEF1 : (padValuation W d).toMonotoneValuation.IsEF1 A) :
    W.toMonotoneValuation.IsEF1 (stripDummies A) := by
  intro i j
  simp only [AdditiveValuation.toMonotoneValuation_val]
  have hiEq : (padValuation W d).bundleVal i (A.bundle i) =
      W.bundleVal i ((stripDummies A).bundle i) :=
    bundleVal_padValuation W i (A.bundle i)
  have hjEq : (padValuation W d).bundleVal i (A.bundle j) =
      W.bundleVal i ((stripDummies A).bundle j) :=
    bundleVal_padValuation W i (A.bundle j)
  rcases hEF1 i j with hle | ⟨g, hg, hle⟩
  · simp only [AdditiveValuation.toMonotoneValuation_val, hiEq, hjEq] at hle
    exact Or.inl hle
  · simp only [AdditiveValuation.toMonotoneValuation_val, hiEq] at hle
    by_cases hgm : g.val < m
    · right
      let g₀ : Fin m := ⟨g.val, hgm⟩
      have hg₀ : g₀ ∈ (stripDummies A).bundle j := by
        rw [mem_stripDummies]
        simpa [g₀, Fin.castAdd] using hg
      refine ⟨g₀, hg₀, ?_⟩
      have hSdiff : (padValuation W d).bundleVal i (A.bundle j \ {g}) =
          W.bundleVal i ((stripDummies A).bundle j \ {g₀}) := by
        rw [bundleVal_padValuation]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton, mem_stripDummies, g₀, Fin.ext_iff, Fin.val_castAdd]
      exact hSdiff ▸ hle
    · left
      have hSdiff : (padValuation W d).bundleVal i (A.bundle j \ {g}) =
          W.bundleVal i ((stripDummies A).bundle j) := by
        rw [bundleVal_padValuation]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton, mem_stripDummies]
        refine and_iff_left_of_imp fun _ hEq ↦ hgm ?_
        have := congrArg Fin.val hEq
        simp only [Fin.val_castAdd] at this
        omega
      exact hSdiff ▸ hle

/-- Adding isolated dummy vertices does not change `edgeCount`. -/
theorem edgeCount_padGraph {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) :
    edgeCount (padGraph G d) = edgeCount G := by
  let f : Sym2 (Fin m) → Sym2 (Fin (m + d)) := Sym2.map (Fin.castAdd d)
  have hf_inj : Function.Injective f := Sym2.map.injective (Fin.castAdd_injective m d)
  have hImg : (padGraph G d).edgeSet = f '' G.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, padGraph, Set.mem_image, f]
      constructor
      · rintro ⟨hu, hv, hadj⟩
        refine ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), hadj, ?_⟩
        change s(Fin.castAdd d ⟨u.val, hu⟩, Fin.castAdd d ⟨v.val, hv⟩) = s(u, v)
        rfl
      · rintro ⟨e', he', hEq⟩
        induction e' using Sym2.ind with
        | _ x y =>
          change s(Fin.castAdd d x, Fin.castAdd d y) = s(u, v) at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x.isLt, y.isLt, he'⟩
          · exact ⟨y.isLt, x.isLt, G.adj_symm he'⟩
  rw [edgeCount, edgeCount, hImg, Set.ncard_image_of_injective _ hf_inj]

/-- Removing isolated dummy goods preserves the number of conflict violations. -/
theorem violations_stripDummies {n m d : ℕ} (G : SimpleGraph (Fin m))
    (A : BundleAllocation n (m + d)) :
    violations G (stripDummies A) = violations (padGraph G d) A := by
  let f : Sym2 (Fin m) → Sym2 (Fin (m + d)) := Sym2.map (Fin.castAdd d)
  have hf_inj : Function.Injective f := Sym2.map.injective (Fin.castAdd_injective m d)
  have hImg : violatedEdges (padGraph G d) A = f '' violatedEdges G (stripDummies A) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [violatedEdges, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, padGraph,
        Set.mem_image, f]
      constructor
      · rintro ⟨⟨hu, hv, hadj⟩, i, hall⟩
        refine ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), ⟨hadj, i, ?_⟩, ?_⟩
        · intro x hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · rw [mem_stripDummies]
            simpa [Fin.castAdd] using hall u (Sym2.mem_mk_left u v)
          · rw [mem_stripDummies]
            simpa [Fin.castAdd] using hall v (Sym2.mem_mk_right u v)
        · change s(Fin.castAdd d ⟨u.val, hu⟩, Fin.castAdd d ⟨v.val, hv⟩) = s(u, v)
          rfl
      · rintro ⟨e', ⟨he', i, hall⟩, hEq⟩
        induction e' using Sym2.ind with
        | _ x y =>
          change s(Fin.castAdd d x, Fin.castAdd d y) = s(u, v) at hEq
          have hx : Fin.castAdd d x ∈ A.bundle i :=
            (mem_stripDummies A i x).mp (hall x (Sym2.mem_mk_left x y))
          have hy : Fin.castAdd d y ∈ A.bundle i :=
            (mem_stripDummies A i y).mp (hall y (Sym2.mem_mk_right x y))
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨⟨x.isLt, y.isLt, he'⟩, i, fun z hz ↦ ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
          · refine ⟨⟨y.isLt, x.isLt, G.adj_symm he'⟩, i, fun z hz ↦ ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  rw [violations, violations, hImg, Set.ncard_image_of_injective _ hf_inj]

/-- Removing dummy goods preserves balance when every agent initially has the same number `c` of
goods and at most `1` dummy good (`main.tex:217,461`). -/
theorem isBalanced_stripDummies {n m d : ℕ} {A : BundleAllocation n (m + d)} (c : ℕ)
    (hcard : ∀ i : Fin n, (A.bundle i).card = c)
    (hdummy : ∀ i : Fin n, ((A.bundle i).filter fun g : Fin (m + d) ↦ m ≤ g.val).card ≤ 1) :
    IsBalanced (stripDummies A) := by
  have hBundleCard : ∀ i : Fin n,
      ((stripDummies A).bundle i).card +
        ((A.bundle i).filter fun g : Fin (m + d) ↦ m ≤ g.val).card = c := by
    intro i
    have hMap : ((stripDummies A).bundle i).card =
        ((A.bundle i).filter fun g : Fin (m + d) ↦ g.val < m).card := by
      let emb : Fin m ↪ Fin (m + d) := Fin.castAddEmb d
      rw [← Finset.card_map emb]
      congr 1
      ext x
      simp only [Finset.mem_map, mem_stripDummies, Finset.mem_filter, emb, Fin.castAddEmb_apply]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨hg, g.isLt⟩
      · rintro ⟨hx, hxm⟩
        exact ⟨⟨x.val, hxm⟩, by simpa [Fin.castAdd] using hx, by ext; rfl⟩
    rw [hMap, ← hcard i]
    have hNot : ((A.bundle i).filter fun g : Fin (m + d) ↦ m ≤ g.val) =
        ((A.bundle i).filter fun g : Fin (m + d) ↦ ¬ g.val < m) := by
      ext g; simp
    rw [hNot, Finset.card_filter_add_card_filter_not]
  intro i j
  have hi := hBundleCard i
  have hj := hBundleCard j
  have hdi := hdummy i
  have hdj := hdummy j
  omega

/-- Every embedded original vertex keeps its exact degree in `padGraph G d`. -/
theorem deg_padGraph_castAdd {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) (g : Fin m) :
    deg (padGraph G d) (Fin.castAdd d g) = deg G g := by
  have hImg : (padGraph G d).neighborSet (Fin.castAdd d g) =
      Fin.castAdd d '' G.neighborSet g := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, padGraph, Set.mem_image]
    constructor
    · rintro ⟨_, hv, hadj⟩
      exact ⟨⟨v.val, hv⟩, hadj, Fin.ext rfl⟩
    · rintro ⟨v₀, hadj, rfl⟩
      exact ⟨g.isLt, v₀.isLt, hadj⟩
  rw [deg, deg, hImg, Set.ncard_image_of_injective _ (Fin.castAdd_injective m d)]

/-- Every dummy vertex (`m ≤ u.val`) is isolated in `padGraph G d`. -/
theorem deg_padGraph_dummy {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) {u : Fin (m + d)}
    (hu : m ≤ u.val) :
    deg (padGraph G d) u = 0 := by
  have hEmpty : (padGraph G d).neighborSet u = ∅ := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, padGraph, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hlt, _, _⟩
    omega
  rw [deg, hEmpty, Set.ncard_empty]

/-- If every vertex in `G` has degree at most `Δ`, the same holds in `padGraph G d` (dummy vertices
are isolated). -/
theorem deg_padGraph_le {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v : Fin m, (deg G v : ℝ) ≤ Δ) (u : Fin (m + d)) :
    (deg (padGraph G d) u : ℝ) ≤ Δ := by
  by_cases hum : u.val < m
  · let u₀ : Fin m := ⟨u.val, hum⟩
    have hImg : (padGraph G d).neighborSet u = Fin.castAdd d '' G.neighborSet u₀ := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, padGraph, Set.mem_image, u₀]
      constructor
      · rintro ⟨_, hv, hadj⟩
        exact ⟨⟨v.val, hv⟩, hadj, by ext; rfl⟩
      · rintro ⟨v₀, hadj, rfl⟩
        exact ⟨hum, v₀.isLt, hadj⟩
    rw [deg, hImg, Set.ncard_image_of_injective _ (Fin.castAdd_injective m d)]
    exact hdeg u₀
  · have hEmpty : (padGraph G d).neighborSet u = ∅ := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, padGraph, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hu, _, _⟩
      exact hum hu
    rw [deg, hEmpty, Set.ncard_empty]
    simpa using hΔ

/-! ### Section 6 Conjecture (`main.tex:494-496`) -/

/-- **Conjecture** (Yoneda & Yoneda, Section 6, `main.tex:494-496`): for every positive number `n`
of agents, every number `m` of goods, every nonnegative additive valuation profile `W`, and every
conflict graph `G`, there exists a complete EF1 allocation with at most `|E| / n` conflict
violations. -/
def SoftConflictConjecture : Prop :=
  ∀ (n m : ℕ), 0 < n →
    ∀ (W : AdditiveValuation n m ℝ) (G : SimpleGraph (Fin m)),
      ∃ A : BundleAllocation n m,
        A.IsComplete ∧ W.toMonotoneValuation.IsEF1 A ∧
          (violations G A : ℝ) ≤ (edgeCount G : ℝ) / n

end Papers.arxiv_2602_20929
