module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, Mahmood K. Shihab,
   "Some Stability Results on Graphs", arXiv:2602.03880 (v1), https://arxiv.org/abs/2602.03880v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Definitions for Stability Results on Weighted Graphs

This module defines the carrier of non-empty subgraphs of a simple graph together with
non-negative and positive subgraph weight functions, the uniform supremum norm on weight
differences, and the approximate and exact monotonicity, subadditivity, and convexity
predicates studied in Goswami and Shihab (`arXiv:2602.03880v1`).

## Main declarations

- `NonemptySubgraph`: the subtype `{ H : G.Subgraph // H.verts.Nonempty }` of non-empty subgraphs
  of a simple graph `G : SimpleGraph V`.
- `NonemptySubgraph.sup`, `NonemptySubgraph.iSup`, `NonemptySubgraph.top`: binary union, finite
  non-empty indexed union, and greatest element on `NonemptySubgraph G`.
- `IsNonnegWeight`, `IsPosWeight`: non-negativity and strict positivity of subgraph weights.
- `weightSupNorm`: uniform supremum norm `sSup (Set.range fun H ↦ |u H|)` of a weight difference.
- `IsApproxMonotone`, `IsMonotoneWeight`: `ε`-approximate and exact monotonicity on subgraphs.
- `IsApproxSubadditive`, `IsSubadditiveWeight`: `ε`-approximate and exact finite subadditivity on
  subgraph unions.
- `IsApproxConvex`, `IsConvexWeight`: `ε`-approximate and exact midpoint convexity along subgraph
  chains `H₁ ≤ H ≤ H₂`.

## Source correspondence

- `NonemptySubgraph`, `IsNonnegWeight`, `IsPosWeight`: Section 1 (Introduction, `Ulam_Graph__1_.tex`
  line 128), collection $\mathcal{H}$ of non-empty subgraphs of $G(V, E)$ with weight $w$.
- `IsApproxMonotone`, `IsMonotoneWeight`: Section 1 (`\label{E1}`, lines 130--136).
- `IsApproxSubadditive`, `IsSubadditiveWeight`: Section 1 (`\label{E2}`, lines 138--145).
- `IsConvexWeight`, `IsApproxConvex`: Section 1 (lines 146--150) and Section 2 (`\label{E99}`,
  lines 282--286).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_03880

open SimpleGraph

section Carriers

variable {V : Type*}

/-- The collection $\mathcal{H}$ of all non-empty subgraphs of a simple graph `G`. -/
abbrev NonemptySubgraph (G : SimpleGraph V) : Type _ :=
  { H : G.Subgraph // H.verts.Nonempty }

/-- Binary union of two non-empty subgraphs of `G`. -/
def NonemptySubgraph.sup {G : SimpleGraph V} (H₁ H₂ : NonemptySubgraph G) : NonemptySubgraph G :=
  ⟨H₁.1 ⊔ H₂.1, H₁.2.mono Set.subset_union_left⟩

@[simp]
theorem NonemptySubgraph.val_sup {G : SimpleGraph V} (H₁ H₂ : NonemptySubgraph G) :
    (H₁.sup H₂).1 = H₁.1 ⊔ H₂.1 := by
  unfold NonemptySubgraph.sup
  rfl

theorem NonemptySubgraph.left_le_sup {G : SimpleGraph V} (H₁ H₂ : NonemptySubgraph G) :
    H₁ ≤ H₁.sup H₂ := by
  change H₁.1 ≤ (H₁.sup H₂).1
  rw [NonemptySubgraph.val_sup]
  exact _root_.le_sup_left

theorem NonemptySubgraph.right_le_sup {G : SimpleGraph V} (H₁ H₂ : NonemptySubgraph G) :
    H₂ ≤ H₁.sup H₂ := by
  change H₂.1 ≤ (H₁.sup H₂).1
  rw [NonemptySubgraph.val_sup]
  exact _root_.le_sup_right

theorem NonemptySubgraph.sup_le {G : SimpleGraph V} {H₁ H₂ H₃ : NonemptySubgraph G}
    (h₁ : H₁ ≤ H₃) (h₂ : H₂ ≤ H₃) : H₁.sup H₂ ≤ H₃ := by
  change (H₁.sup H₂).1 ≤ H₃.1
  rw [NonemptySubgraph.val_sup]
  exact _root_.sup_le h₁ h₂

/-- Finite non-empty indexed union $\bigcup_{i=0}^n H_i$ of non-empty subgraphs of `G`. -/
def NonemptySubgraph.iSup {G : SimpleGraph V} {n : ℕ} (H : Fin (n + 1) → NonemptySubgraph G) :
    NonemptySubgraph G :=
  ⟨⨆ i, (H i).1, (H 0).2.mono (_root_.le_iSup (fun i ↦ (H i).1) 0).1⟩

@[simp]
theorem NonemptySubgraph.val_iSup {G : SimpleGraph V} {n : ℕ}
    (H : Fin (n + 1) → NonemptySubgraph G) :
    (NonemptySubgraph.iSup H).1 = ⨆ i, (H i).1 := by
  unfold NonemptySubgraph.iSup
  rfl

theorem NonemptySubgraph.le_iSup {G : SimpleGraph V} {n : ℕ}
    (H : Fin (n + 1) → NonemptySubgraph G) (i : Fin (n + 1)) :
    H i ≤ NonemptySubgraph.iSup H := by
  change (H i).1 ≤ (NonemptySubgraph.iSup H).1
  rw [NonemptySubgraph.val_iSup]
  exact _root_.le_iSup (fun j ↦ (H j).1) i

theorem NonemptySubgraph.iSup_le {G : SimpleGraph V} {n : ℕ}
    {H : Fin (n + 1) → NonemptySubgraph G} {K : NonemptySubgraph G}
    (h : ∀ i, H i ≤ K) : NonemptySubgraph.iSup H ≤ K := by
  change (NonemptySubgraph.iSup H).1 ≤ K.1
  rw [NonemptySubgraph.val_iSup]
  exact _root_.iSup_le h

@[simp]
theorem NonemptySubgraph.iSup_zero {G : SimpleGraph V} (H : Fin 1 → NonemptySubgraph G) :
    NonemptySubgraph.iSup H = H 0 := by
  ext : 1
  simp

theorem NonemptySubgraph.iSup_succ {G : SimpleGraph V} {n : ℕ}
    (H : Fin (n + 2) → NonemptySubgraph G) :
    NonemptySubgraph.iSup H =
      (NonemptySubgraph.iSup fun i : Fin (n + 1) ↦ H i.castSucc).sup (H (Fin.last (n + 1))) := by
  refine le_antisymm ?_ ?_
  · refine NonemptySubgraph.iSup_le fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact NonemptySubgraph.right_le_sup _ _
    · exact (NonemptySubgraph.le_iSup (fun k : Fin (n + 1) ↦ H k.castSucc) j).trans
        (NonemptySubgraph.left_le_sup _ _)
  · refine NonemptySubgraph.sup_le ?_ (NonemptySubgraph.le_iSup H (Fin.last (n + 1)))
    exact NonemptySubgraph.iSup_le fun j ↦ NonemptySubgraph.le_iSup H j.castSucc

/-- The full graph `G` viewed as the greatest element of `NonemptySubgraph G` when `V` is
non-empty. -/
def NonemptySubgraph.top (G : SimpleGraph V) [Nonempty V] : NonemptySubgraph G :=
  ⟨⊤, Set.univ_nonempty⟩

@[simp]
theorem NonemptySubgraph.val_top (G : SimpleGraph V) [Nonempty V] :
    (NonemptySubgraph.top G).1 = ⊤ := by
  unfold NonemptySubgraph.top
  rfl

theorem NonemptySubgraph.le_top {G : SimpleGraph V} [Nonempty V] (H : NonemptySubgraph G) :
    H ≤ NonemptySubgraph.top G := by
  change H.1 ≤ (NonemptySubgraph.top G).1
  rw [NonemptySubgraph.val_top]
  exact _root_.le_top

scoped instance instNonemptyNonemptySubgraph {G : SimpleGraph V} [Nonempty V] :
    Nonempty (NonemptySubgraph G) :=
  ⟨NonemptySubgraph.top G⟩

end Carriers

section WeightsAndNorm

open scoped Papers.arxiv_2602_03880

variable {V : Type*} {G : SimpleGraph V}

/-- Non-negativity of a weight function `w : NonemptySubgraph G → ℝ`. -/
def IsNonnegWeight (w : NonemptySubgraph G → ℝ) : Prop :=
  ∀ H : NonemptySubgraph G, 0 ≤ w H

theorem isNonnegWeight_def (w : NonemptySubgraph G → ℝ) :
    IsNonnegWeight w = ∀ H : NonemptySubgraph G, 0 ≤ w H := by
  unfold IsNonnegWeight
  rfl

@[simp]
theorem isNonnegWeight_iff {w : NonemptySubgraph G → ℝ} :
    IsNonnegWeight w ↔ ∀ H : NonemptySubgraph G, 0 ≤ w H := by
  rw [isNonnegWeight_def]

/-- Strict positivity of a weight function `w : NonemptySubgraph G → ℝ`. -/
def IsPosWeight (w : NonemptySubgraph G → ℝ) : Prop :=
  ∀ H : NonemptySubgraph G, 0 < w H

theorem isPosWeight_def (w : NonemptySubgraph G → ℝ) :
    IsPosWeight w = ∀ H : NonemptySubgraph G, 0 < w H := by
  unfold IsPosWeight
  rfl

@[simp]
theorem isPosWeight_iff {w : NonemptySubgraph G → ℝ} :
    IsPosWeight w ↔ ∀ H : NonemptySubgraph G, 0 < w H := by
  rw [isPosWeight_def]

theorem IsPosWeight.isNonnegWeight {w : NonemptySubgraph G → ℝ} (hw : IsPosWeight w) :
    IsNonnegWeight w :=
  fun H ↦ le_of_lt (isPosWeight_iff.mp hw H)

/-- The uniform supremum norm `sup_{H ∈ ℋ} |u(H)|` on real-valued functions of non-empty
subgraphs. -/
noncomputable def weightSupNorm (u : NonemptySubgraph G → ℝ) : ℝ :=
  sSup (Set.range fun H : NonemptySubgraph G ↦ |u H|)

theorem weightSupNorm_def (u : NonemptySubgraph G → ℝ) :
    weightSupNorm u = sSup (Set.range fun H : NonemptySubgraph G ↦ |u H|) := by
  unfold weightSupNorm
  rfl

theorem weightSupNorm_le_of_forall_abs_le [Nonempty V] {u : NonemptySubgraph G → ℝ} {C : ℝ}
    (hC : ∀ H : NonemptySubgraph G, |u H| ≤ C) :
    weightSupNorm u ≤ C := by
  rw [weightSupNorm_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨H, rfl⟩
  exact hC H

theorem abs_le_weightSupNorm {u : NonemptySubgraph G → ℝ}
    (hbdd : BddAbove (Set.range fun H : NonemptySubgraph G ↦ |u H|))
    (H : NonemptySubgraph G) :
    |u H| ≤ weightSupNorm u := by
  rw [weightSupNorm_def]
  exact le_csSup hbdd (Set.mem_range_self H)

theorem weightSupNorm_le_iff [Nonempty V] {u : NonemptySubgraph G → ℝ}
    (hbdd : BddAbove (Set.range fun H : NonemptySubgraph G ↦ |u H|)) {C : ℝ} :
    weightSupNorm u ≤ C ↔ ∀ H : NonemptySubgraph G, |u H| ≤ C :=
  ⟨fun h H ↦ (abs_le_weightSupNorm hbdd H).trans h, weightSupNorm_le_of_forall_abs_le⟩

end WeightsAndNorm

section StructuralPredicates

variable {V : Type*} {G : SimpleGraph V}

/-- `ε`-approximate monotonicity of a weighted graph `G(V, E, w)`:
`w(H) ≤ w(H') + ε` whenever `H ≤ H'`. -/
def IsApproxMonotone (w : NonemptySubgraph G → ℝ) (ε : ℝ) : Prop :=
  ∀ H H' : NonemptySubgraph G, H ≤ H' → w H ≤ w H' + ε

theorem isApproxMonotone_def (w : NonemptySubgraph G → ℝ) (ε : ℝ) :
    IsApproxMonotone w ε = ∀ H H' : NonemptySubgraph G, H ≤ H' → w H ≤ w H' + ε := by
  unfold IsApproxMonotone
  rfl

@[simp]
theorem isApproxMonotone_iff {w : NonemptySubgraph G → ℝ} {ε : ℝ} :
    IsApproxMonotone w ε ↔ ∀ H H' : NonemptySubgraph G, H ≤ H' → w H ≤ w H' + ε := by
  rw [isApproxMonotone_def]

/-- Exact monotonicity (increasingness) of a weighted graph `G(V, E, w)`:
`w(H) ≤ w(H')` whenever `H ≤ H'`. -/
def IsMonotoneWeight (w : NonemptySubgraph G → ℝ) : Prop :=
  ∀ H H' : NonemptySubgraph G, H ≤ H' → w H ≤ w H'

theorem isMonotoneWeight_def (w : NonemptySubgraph G → ℝ) :
    IsMonotoneWeight w = ∀ H H' : NonemptySubgraph G, H ≤ H' → w H ≤ w H' := by
  unfold IsMonotoneWeight
  rfl

@[simp]
theorem isMonotoneWeight_iff {w : NonemptySubgraph G → ℝ} :
    IsMonotoneWeight w ↔ ∀ H H' : NonemptySubgraph G, H ≤ H' → w H ≤ w H' := by
  rw [isMonotoneWeight_def]

theorem isApproxMonotone_zero_iff {w : NonemptySubgraph G → ℝ} :
    IsApproxMonotone w 0 ↔ IsMonotoneWeight w := by
  simp [isApproxMonotone_iff, isMonotoneWeight_iff]

/-- `ε`-approximate subadditivity of a weighted graph `G(V, E, w)`:
`w(⋃_{i=0}^n H_i) ≤ ∑_{i=0}^n w(H_i) + ε` for every finite non-empty family `H_0, ..., H_n`. -/
def IsApproxSubadditive (w : NonemptySubgraph G → ℝ) (ε : ℝ) : Prop :=
  ∀ (n : ℕ) (H : Fin (n + 1) → NonemptySubgraph G),
    w (NonemptySubgraph.iSup H) ≤ (∑ i, w (H i)) + ε

theorem isApproxSubadditive_def (w : NonemptySubgraph G → ℝ) (ε : ℝ) :
    IsApproxSubadditive w ε =
      ∀ (n : ℕ) (H : Fin (n + 1) → NonemptySubgraph G),
        w (NonemptySubgraph.iSup H) ≤ (∑ i, w (H i)) + ε := by
  unfold IsApproxSubadditive
  rfl

@[simp]
theorem isApproxSubadditive_iff {w : NonemptySubgraph G → ℝ} {ε : ℝ} :
    IsApproxSubadditive w ε ↔
      ∀ (n : ℕ) (H : Fin (n + 1) → NonemptySubgraph G),
        w (NonemptySubgraph.iSup H) ≤ (∑ i, w (H i)) + ε := by
  rw [isApproxSubadditive_def]

/-- Exact subadditivity of a weighted graph `G(V, E, w)`:
`w(⋃_{i=0}^n H_i) ≤ ∑_{i=0}^n w(H_i)` for every finite non-empty family `H_0, ..., H_n`. -/
def IsSubadditiveWeight (w : NonemptySubgraph G → ℝ) : Prop :=
  ∀ (n : ℕ) (H : Fin (n + 1) → NonemptySubgraph G),
    w (NonemptySubgraph.iSup H) ≤ ∑ i, w (H i)

theorem isSubadditiveWeight_def (w : NonemptySubgraph G → ℝ) :
    IsSubadditiveWeight w =
      ∀ (n : ℕ) (H : Fin (n + 1) → NonemptySubgraph G),
        w (NonemptySubgraph.iSup H) ≤ ∑ i, w (H i) := by
  unfold IsSubadditiveWeight
  rfl

@[simp]
theorem isSubadditiveWeight_iff {w : NonemptySubgraph G → ℝ} :
    IsSubadditiveWeight w ↔
      ∀ (n : ℕ) (H : Fin (n + 1) → NonemptySubgraph G),
        w (NonemptySubgraph.iSup H) ≤ ∑ i, w (H i) := by
  rw [isSubadditiveWeight_def]

theorem isApproxSubadditive_zero_iff {w : NonemptySubgraph G → ℝ} :
    IsApproxSubadditive w 0 ↔ IsSubadditiveWeight w := by
  simp [isApproxSubadditive_iff, isSubadditiveWeight_iff]

theorem IsSubadditiveWeight.sup_le {w : NonemptySubgraph G → ℝ} (hw : IsSubadditiveWeight w)
    (H₁ H₂ : NonemptySubgraph G) :
    w (H₁.sup H₂) ≤ w H₁ + w H₂ := by
  let F : Fin 2 → NonemptySubgraph G := ![H₁, H₂]
  have hsup : NonemptySubgraph.iSup F = H₁.sup H₂ := by
    rw [NonemptySubgraph.iSup_succ, NonemptySubgraph.iSup_zero]
    rfl
  have h := isSubadditiveWeight_iff.mp hw 1 F
  rw [hsup, Fin.sum_univ_two] at h
  exact h

theorem isSubadditiveWeight_of_binary {w : NonemptySubgraph G → ℝ}
    (hbin : ∀ H₁ H₂ : NonemptySubgraph G, w (H₁.sup H₂) ≤ w H₁ + w H₂) :
    IsSubadditiveWeight w := by
  rw [isSubadditiveWeight_iff]
  intro n
  induction n with
  | zero =>
    intro H
    simp
  | succ n ih =>
    intro H
    rw [NonemptySubgraph.iSup_succ, Fin.sum_univ_castSucc]
    exact (hbin _ _).trans (add_le_add_left (ih _) _)

theorem isSubadditiveWeight_iff_binary {w : NonemptySubgraph G → ℝ} :
    IsSubadditiveWeight w ↔ ∀ H₁ H₂ : NonemptySubgraph G, w (H₁.sup H₂) ≤ w H₁ + w H₂ :=
  ⟨fun h ↦ h.sup_le, isSubadditiveWeight_of_binary⟩

/-- `ε`-approximate convexity of a weighted graph `G(V, E, w)`:
`2 * w(H) ≤ w(H₁) + w(H₂) + ε` whenever `H₁ ≤ H ≤ H₂`. -/
def IsApproxConvex (w : NonemptySubgraph G → ℝ) (ε : ℝ) : Prop :=
  ∀ H₁ H H₂ : NonemptySubgraph G, H₁ ≤ H → H ≤ H₂ → 2 * w H ≤ w H₁ + w H₂ + ε

theorem isApproxConvex_def (w : NonemptySubgraph G → ℝ) (ε : ℝ) :
    IsApproxConvex w ε =
      ∀ H₁ H H₂ : NonemptySubgraph G, H₁ ≤ H → H ≤ H₂ → 2 * w H ≤ w H₁ + w H₂ + ε := by
  unfold IsApproxConvex
  rfl

@[simp]
theorem isApproxConvex_iff {w : NonemptySubgraph G → ℝ} {ε : ℝ} :
    IsApproxConvex w ε ↔
      ∀ H₁ H H₂ : NonemptySubgraph G, H₁ ≤ H → H ≤ H₂ → 2 * w H ≤ w H₁ + w H₂ + ε := by
  rw [isApproxConvex_def]

/-- Exact convexity of a weighted graph `G(V, E, w)`:
`2 * w(H) ≤ w(H₁) + w(H₂)` whenever `H₁ ≤ H ≤ H₂`. -/
def IsConvexWeight (w : NonemptySubgraph G → ℝ) : Prop :=
  ∀ H₁ H H₂ : NonemptySubgraph G, H₁ ≤ H → H ≤ H₂ → 2 * w H ≤ w H₁ + w H₂

theorem isConvexWeight_def (w : NonemptySubgraph G → ℝ) :
    IsConvexWeight w =
      ∀ H₁ H H₂ : NonemptySubgraph G, H₁ ≤ H → H ≤ H₂ → 2 * w H ≤ w H₁ + w H₂ := by
  unfold IsConvexWeight
  rfl

@[simp]
theorem isConvexWeight_iff {w : NonemptySubgraph G → ℝ} :
    IsConvexWeight w ↔
      ∀ H₁ H H₂ : NonemptySubgraph G, H₁ ≤ H → H ≤ H₂ → 2 * w H ≤ w H₁ + w H₂ := by
  rw [isConvexWeight_def]

theorem isApproxConvex_zero_iff {w : NonemptySubgraph G → ℝ} :
    IsApproxConvex w 0 ↔ IsConvexWeight w := by
  simp [isApproxConvex_iff, isConvexWeight_iff]

end StructuralPredicates

end Papers.arxiv_2602_03880
