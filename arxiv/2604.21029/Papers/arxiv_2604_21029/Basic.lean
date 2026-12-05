module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Emil Korladinov, Antonin Novak,
   Zdeněk Hanzálek, Erik Sonntag, František Štěpánek, "Integrated packing, placement,
   scheduling, and routing of personalized production: a pharmaceutical Industry 4.0 use-case
   with a planar transport system", arXiv:2604.21029 (v1), https://arxiv.org/abs/2604.21029.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Transport Layouts, Placements, and Inner SHPPN Cost

Foundational definitions and metric lemmas for the planar pharmaceutical production system of
Korladinov, Novák, Hanzálek, Sonntag, and Štěpánek (`arXiv:2604.21029v1`, Sections 2 and 5).
Defines the 2D lattice Manhattan ($\ell_1$) distance, the four canonical layout topologies
(`lineLayout`, `doubleLineLayout`, `squareLayout`, `ringLayout`), bijective tile placements
`Placement H k m`, covering routes (`SHPPNRoute`) and one-dispenser-per-drug permutation routes
(`DispenserPermRoute`), the exact equivalence of their minimum lengths (`shppnCost`), the
bi-level placement objective (`placementObj`), and open/closed walk lower bounds used in
complexity and scheduling proofs.

## Main declarations

- **Manhattan distance & walk lengths**: `manhattanDist`, `coordPathLength`,
  `manhattanDist_le_coordPathLength`, `coordPathLength_sublist_le`,
  `manhattanDist_mem_mem_le_coordPathLength`, `two_mul_manhattanDist_le_closed_coordPathLength`.
- **Canonical layout topologies**: `lineLayout`, `doubleLineLayout`, `squareLayout`,
  `ringLayout`, `card_lineLayout`, `card_doubleLineLayout`, `card_squareLayout`,
  `card_ringLayout`, `card_squareLayout_eight`, `card_ringLayout_seventeen`.
- **Placements & inner SHPPN**: `Placement`, `dispCoord`, `ifaceCoord`, `slotCoord`,
  `dispensersOnTile`, `SHPPNRoute`, `DispenserPermRoute`, `OrderFeasible`, `shppnCost`,
  `shppnCost_eq_sInf_dispenserPermRoute`, `placementTotalCost`, `placementObj`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2604.21029v1`): Section 2 (Problem
  Statement, lines 246–289) and Section 5 (, Eqs.
  , , lines 566–638).

## Formalization Notes

None in the foundational definitions; see `README.md#formalization-notes` for discrepancies in
Proposition 1 and Appendix B Eq. (B.4).
-/

@[expose] public section

namespace Papers.arxiv_2604_21029

/-! ### Section 1: Manhattan ($\ell_1$) Distance on the 2D Lattice -/

/-- Manhattan ($\ell_1$) distance between two tile coordinates on `ℕ × ℕ`. -/
def manhattanDist (p q : ℕ × ℕ) : ℕ :=
  Nat.dist p.1 q.1 + Nat.dist p.2 q.2

/-- Definitional unfolding of `manhattanDist`. -/
lemma manhattanDist_def (p q : ℕ × ℕ) :
    manhattanDist p q = Nat.dist p.1 q.1 + Nat.dist p.2 q.2 := rfl

@[simp] lemma manhattanDist_self (p : ℕ × ℕ) : manhattanDist p p = 0 := by
  simp [manhattanDist]

/-- Symmetry of Manhattan distance. -/
theorem manhattanDist_comm (p q : ℕ × ℕ) : manhattanDist p q = manhattanDist q p := by
  simp [manhattanDist, Nat.dist_comm]

/-- Manhattan distance vanishes if and only if the two coordinates coincide. -/
@[simp] theorem manhattanDist_eq_zero_iff {p q : ℕ × ℕ} :
    manhattanDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    simp only [manhattanDist, Nat.dist] at h
    exact Prod.ext (by omega) (by omega)
  · rintro rfl
    exact manhattanDist_self p

/-- Triangle inequality for Manhattan distance. -/
theorem manhattanDist_triangle (p q r : ℕ × ℕ) :
    manhattanDist p r ≤ manhattanDist p q + manhattanDist q r := by
  simp only [manhattanDist, Nat.dist]
  omega

/-- Manhattan distance between two points on the same row reduces to column distance. -/
@[simp] theorem manhattanDist_same_row (r a b : ℕ) :
    manhattanDist (r, a) (r, b) = Nat.dist a b := by
  simp [manhattanDist]

/-- Manhattan distance between two points on the same column reduces to row distance. -/
@[simp] theorem manhattanDist_same_col (a b c : ℕ) :
    manhattanDist (a, c) (b, c) = Nat.dist a b := by
  simp [manhattanDist]

/-! ### Section 2: Canonical Planar Layout Topologies -/

/-- Line layout $\mathcal{H}_{\text{line } k} = \{(1, 1), \ldots, (1, k)\}$. -/
def lineLayout (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 k).image fun j ↦ (1, j)

/-- Definitional unfolding of `lineLayout`. -/
lemma lineLayout_def (k : ℕ) :
    lineLayout k = (Finset.Icc 1 k).image fun j ↦ (1, j) := rfl

/-- Membership characterization for `lineLayout`. -/
@[simp] theorem mem_lineLayout_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ lineLayout k ↔ p.1 = 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ k := by
  simp only [lineLayout, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
    exact ⟨rfl, hj1, hjk⟩
  · rintro ⟨hp1, hp2, hpk⟩
    exact ⟨p.2, ⟨hp2, hpk⟩, Prod.ext hp1.symm rfl⟩

/-- Cardinality of `lineLayout k`. -/
@[simp] theorem card_lineLayout (k : ℕ) : (lineLayout k).card = k := by
  rw [lineLayout, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  simp

/-- Doubleline layout $\{1, 2\} \times \{1, \ldots, k\}$. -/
def doubleLineLayout (k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 2 ×ˢ Finset.Icc 1 k

/-- Definitional unfolding of `doubleLineLayout`. -/
lemma doubleLineLayout_def (k : ℕ) :
    doubleLineLayout k = Finset.Icc 1 2 ×ˢ Finset.Icc 1 k := rfl

/-- Membership characterization for `doubleLineLayout`. -/
@[simp] theorem mem_doubleLineLayout_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ doubleLineLayout k ↔ (1 ≤ p.1 ∧ p.1 ≤ 2) ∧ (1 ≤ p.2 ∧ p.2 ≤ k) := by
  simp [doubleLineLayout]

/-- Cardinality of `doubleLineLayout k`. -/
@[simp] theorem card_doubleLineLayout (k : ℕ) : (doubleLineLayout k).card = 2 * k := by
  simp [doubleLineLayout]

/-- Square layout $\{1, \ldots, n\}^2$. -/
def squareLayout (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 n ×ˢ Finset.Icc 1 n

/-- Definitional unfolding of `squareLayout`. -/
lemma squareLayout_def (n : ℕ) :
    squareLayout n = Finset.Icc 1 n ×ˢ Finset.Icc 1 n := rfl

/-- Membership characterization for `squareLayout`. -/
@[simp] theorem mem_squareLayout_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ squareLayout n ↔ (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) := by
  simp [squareLayout]

/-- Cardinality of `squareLayout n`. -/
@[simp] theorem card_squareLayout (n : ℕ) : (squareLayout n).card = n * n := by
  simp [squareLayout]

/-- Ring layout $\{1, \ldots, n\}^2 \setminus \{2, \ldots, n-1\}^2$ (hollow border of an
`n × n` grid). -/
def ringLayout (n : ℕ) : Finset (ℕ × ℕ) :=
  squareLayout n \ (Finset.Icc 2 (n - 1) ×ˢ Finset.Icc 2 (n - 1))

/-- Definitional unfolding of `ringLayout`. -/
lemma ringLayout_def (n : ℕ) :
    ringLayout n = squareLayout n \ (Finset.Icc 2 (n - 1) ×ˢ Finset.Icc 2 (n - 1)) := rfl

/-- Cardinality of `ringLayout n` for `n ≥ 2` is `4 * (n - 1)`. -/
theorem card_ringLayout {n : ℕ} (hn : 2 ≤ n) : (ringLayout n).card = 4 * (n - 1) := by
  have hsub : Finset.Icc 2 (n - 1) ×ˢ Finset.Icc 2 (n - 1) ⊆ squareLayout n := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, mem_squareLayout_iff] at hp ⊢
    omega
  rw [ringLayout, Finset.card_sdiff_of_subset hsub, card_squareLayout, Finset.card_product,
    Nat.card_Icc]
  have h1 : n - 1 + 1 - 2 = n - 2 := by omega
  rw [h1]
  have hsq : n * n = (n - 2) * (n - 2) + 4 * (n - 1) := by
    have h2 : n = (n - 2) + 2 := by omega
    have h3 : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [h2]
    rw [h3]
    ring
  omega

/-- The $8 \times 8$ square layout has `64` tiles. -/
theorem card_squareLayout_eight : (squareLayout 8).card = 64 := by
  simp

/-- The $17 \times 17$ ring layout $\{1,\ldots,17\}^2 \setminus \{2,\ldots,16\}^2$ has `64`
tiles. -/
theorem card_ringLayout_seventeen : (ringLayout 17).card = 64 := by
  rw [card_ringLayout (by omega)]

/-! ### Section 3: Coordinate Walk Lengths and Metric Lower Bounds -/

/-- Total Manhattan length of a sequence of 2D lattice coordinates. -/
def coordPathLength : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => manhattanDist x y + coordPathLength (y :: rest)

@[simp] lemma coordPathLength_nil : coordPathLength [] = 0 := rfl
@[simp] lemma coordPathLength_singleton (x : ℕ × ℕ) : coordPathLength [x] = 0 := rfl
@[simp] lemma coordPathLength_cons_cons (x y : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    coordPathLength (x :: y :: rest) = manhattanDist x y + coordPathLength (y :: rest) := rfl

/-- Additivity of `coordPathLength` at an intermediate vertex `a`. -/
theorem coordPathLength_append_cons (xs : List (ℕ × ℕ)) (a : ℕ × ℕ) (ys : List (ℕ × ℕ)) :
    coordPathLength (xs ++ a :: ys) =
      coordPathLength (xs ++ [a]) + coordPathLength (a :: ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons x' xs' =>
      simp only [List.cons_append, coordPathLength_cons_cons] at ih ⊢
      rw [ih, Nat.add_assoc]

/-- Prepending a step from `a` to `b` upper-bounds starting directly at `a`. -/
lemma coordPathLength_cons_le_add (a b : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    coordPathLength (a :: l) ≤ manhattanDist a b + coordPathLength (b :: l) := by
  cases l with
  | nil => simp
  | cons x rest =>
    simp only [coordPathLength_cons_cons]
    have htri := manhattanDist_triangle a b x
    omega

/-- Prepending `a` preserves monotonicity under `List.Sublist`. -/
theorem coordPathLength_cons_sublist_le {l₁ l₂ : List (ℕ × ℕ)} (hsub : l₁.Sublist l₂) :
    ∀ a : ℕ × ℕ, coordPathLength (a :: l₁) ≤ coordPathLength (a :: l₂) := by
  induction hsub with
  | slnil => intro a; exact le_rfl
  | cons b _ ih =>
    intro a
    calc coordPathLength (a :: _)
        ≤ manhattanDist a b + coordPathLength (b :: _) := coordPathLength_cons_le_add a b _
      _ ≤ manhattanDist a b + coordPathLength (b :: _) := Nat.add_le_add_left (ih b) _
      _ = coordPathLength (a :: b :: _) := rfl
  | cons_cons b _ ih =>
    intro a
    exact Nat.add_le_add_left (ih b) _

/-- Removing vertices from a walk (taking a sublist) never increases Manhattan walk length. -/
theorem coordPathLength_sublist_le {l₁ l₂ : List (ℕ × ℕ)} (hsub : l₁.Sublist l₂) :
    coordPathLength l₁ ≤ coordPathLength l₂ := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a hsub' ih =>
    rename_i l₁' l₂'
    cases l₂' with
    | nil =>
      have : l₁' = [] := List.sublist_nil.mp hsub'
      subst this; simp
    | cons b l₂'' =>
      rw [coordPathLength_cons_cons]
      omega
  | cons_cons a hsub' _ =>
    exact coordPathLength_cons_sublist_le hsub' a

/-- Direct distance between the first and last coordinates never exceeds walk length. -/
theorem manhattanDist_le_coordPathLength :
    ∀ (x : ℕ × ℕ) (rest : List (ℕ × ℕ)),
      manhattanDist x ((x :: rest).getLast (List.cons_ne_nil x rest)) ≤
        coordPathLength (x :: rest)
  | x, [] => by simp
  | x, y :: rest => by
    have ih := manhattanDist_le_coordPathLength y rest
    have hlast : (x :: y :: rest).getLast (List.cons_ne_nil x (y :: rest)) =
        (y :: rest).getLast (List.cons_ne_nil y rest) := rfl
    rw [hlast, coordPathLength_cons_cons]
    exact (manhattanDist_triangle x y _).trans (Nat.add_le_add_left ih _)

private lemma sublist_append_drop_left {α : Type*} {l₁ l₂ : List α} (p : List α)
    (h : l₁.Sublist l₂) : l₁.Sublist (p ++ l₂) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact List.Sublist.cons a ih

/-- Distance between any two coordinates appearing in a walk never exceeds the walk length. -/
theorem manhattanDist_mem_mem_le_coordPathLength {l : List (ℕ × ℕ)} {x y : ℕ × ℕ}
    (hx : x ∈ l) (hy : y ∈ l) : manhattanDist x y ≤ coordPathLength l := by
  rcases List.append_of_mem hx with ⟨l₁, l₂, rfl⟩
  have hy' : y ∈ l₁ ∨ y = x ∨ y ∈ l₂ := by
    simpa [List.mem_append, List.mem_cons] using hy
  rcases hy' with hy₁ | rfl | hy₂
  · rcases List.append_of_mem hy₁ with ⟨p, q, rfl⟩
    have hsub : [y, x].Sublist ((p ++ y :: q) ++ x :: l₂) := by
      rw [List.append_assoc, List.cons_append]
      exact sublist_append_drop_left p
        (List.Sublist.cons_cons y
          (sublist_append_drop_left q (List.Sublist.cons_cons x (List.nil_sublist _))))
    have hle := coordPathLength_sublist_le hsub
    simp only [coordPathLength_cons_cons, coordPathLength_singleton, Nat.add_zero] at hle
    rwa [manhattanDist_comm]
  · simp
  · rcases List.append_of_mem hy₂ with ⟨p, q, rfl⟩
    have hsub : [x, y].Sublist (l₁ ++ x :: (p ++ y :: q)) :=
      sublist_append_drop_left l₁
        (List.Sublist.cons_cons x
          (sublist_append_drop_left p (List.Sublist.cons_cons y (List.nil_sublist _))))
    have hle := coordPathLength_sublist_le hsub
    simpa [coordPathLength_cons_cons, coordPathLength_singleton] using hle

/-- On a closed walk starting and ending at `a`, twice the distance between any two visited
points never exceeds the walk length. -/
theorem two_mul_manhattanDist_le_closed_coordPathLength (a : ℕ × ℕ) (mid : List (ℕ × ℕ))
    {x y : ℕ × ℕ} (hx : x ∈ a :: mid) (hy : y ∈ a :: mid) :
    2 * manhattanDist x y ≤ coordPathLength (a :: (mid ++ [a])) := by
  have hsub_one : ∀ z ∈ mid, [a, z, a].Sublist (a :: (mid ++ [a])) := by
    intro z hz
    rcases List.append_of_mem hz with ⟨p, q, rfl⟩
    refine List.Sublist.cons_cons a ?_
    rw [List.append_assoc, List.cons_append]
    exact sublist_append_drop_left p
      (List.Sublist.cons_cons z
        (sublist_append_drop_left q (List.Sublist.cons_cons a (List.nil_sublist _))))
  rcases List.mem_cons.mp hx with rfl | hx'
  · rcases List.mem_cons.mp hy with rfl | hy'
    · simp
    · have hle := coordPathLength_sublist_le (hsub_one y hy')
      simp only [coordPathLength_cons_cons, coordPathLength_singleton, Nat.add_zero] at hle
      rw [manhattanDist_comm y x] at hle
      omega
  · rcases List.mem_cons.mp hy with rfl | hy'
    · have hle := coordPathLength_sublist_le (hsub_one x hx')
      simp only [coordPathLength_cons_cons, coordPathLength_singleton, Nat.add_zero] at hle
      rw [manhattanDist_comm y x] at hle
      omega
    · rcases List.append_of_mem hx' with ⟨p, q, hmid⟩
      have hy'' : y ∈ p ∨ y = x ∨ y ∈ q := by
        rw [hmid] at hy'
        simpa [List.mem_append, List.mem_cons] using hy'
      rcases hy'' with hyp | rfl | hyq
      · rcases List.append_of_mem hyp with ⟨p₁, p₂, rfl⟩
        have hsub : [a, y, x, a].Sublist (a :: (mid ++ [a])) := by
          rw [hmid]
          refine List.Sublist.cons_cons a ?_
          rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append]
          exact sublist_append_drop_left p₁
            (List.Sublist.cons_cons y
              (sublist_append_drop_left p₂
                (List.Sublist.cons_cons x
                  (sublist_append_drop_left q
                    (List.Sublist.cons_cons a (List.nil_sublist _))))))
        have hle := coordPathLength_sublist_le hsub
        simp only [coordPathLength_cons_cons, coordPathLength_singleton, Nat.add_zero] at hle
        have htri := manhattanDist_triangle x a y
        rw [manhattanDist_comm a y] at htri
        rw [manhattanDist_comm a y, manhattanDist_comm y x] at hle
        omega
      · simp
      · rcases List.append_of_mem hyq with ⟨q₁, q₂, rfl⟩
        have hsub : [a, x, y, a].Sublist (a :: (mid ++ [a])) := by
          rw [hmid]
          refine List.Sublist.cons_cons a ?_
          rw [List.append_assoc, List.cons_append, List.append_assoc, List.cons_append]
          exact sublist_append_drop_left p
            (List.Sublist.cons_cons x
              (sublist_append_drop_left q₁
                (List.Sublist.cons_cons y
                  (sublist_append_drop_left q₂
                    (List.Sublist.cons_cons a (List.nil_sublist _))))))
        have hle := coordPathLength_sublist_le hsub
        simp only [coordPathLength_cons_cons, coordPathLength_singleton, Nat.add_zero] at hle
        have htri := manhattanDist_triangle y a x
        rw [manhattanDist_comm a x] at htri hle
        rw [manhattanDist_comm y x] at htri
        omega

/-- Repeating the same coordinate `n` times at the head of a walk adds zero length. -/
lemma coordPathLength_replicate_append (x : ℕ × ℕ) (n : ℕ) (rest : List (ℕ × ℕ)) :
    coordPathLength (x :: (List.replicate n x ++ rest)) = coordPathLength (x :: rest) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, coordPathLength_cons_cons,
      manhattanDist_self, Nat.zero_add, ih]

/-! ### Section 4: Placements and Inner SHPPN Cost -/

/-- A bijective placement $\varphi : \mathcal{D}_{\text{tiles}} \cup \mathcal{I} \to \mathcal{H}$
assigning `k` unplaced dispensing tiles (`Sum.inl j`) and `m` interfaces (`Sum.inr i`) to the
available coordinates in layout `H`. -/
abbrev Placement (H : Finset (ℕ × ℕ)) (k m : ℕ) :=
  (Fin k ⊕ Fin m) ≃ {h : ℕ × ℕ // h ∈ H}

/-- Coordinate assigned to unplaced dispensing tile `j : Fin k` under placement `φ`. -/
def dispCoord {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) (j : Fin k) : ℕ × ℕ :=
  (φ (.inl j)).1

/-- Coordinate assigned to interface `i : Fin m` under placement `φ`. -/
def ifaceCoord {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) (i : Fin m) : ℕ × ℕ :=
  (φ (.inr i)).1

/-- Coordinate assigned to a slot `s : Fin k ⊕ Fin m` under placement `φ`. -/
def slotCoord {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) (s : Fin k ⊕ Fin m) : ℕ × ℕ :=
  (φ s).1

lemma dispCoord_def {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) (j : Fin k) :
    dispCoord φ j = (φ (.inl j)).1 := rfl

lemma ifaceCoord_def {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) (i : Fin m) :
    ifaceCoord φ i = (φ (.inr i)).1 := rfl

lemma slotCoord_def {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) (s : Fin k ⊕ Fin m) :
    slotCoord φ s = (φ s).1 := rfl

@[simp] lemma slotCoord_inl {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) (j : Fin k) :
    slotCoord φ (.inl j) = dispCoord φ j := rfl

@[simp] lemma slotCoord_inr {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) (i : Fin m) :
    slotCoord φ (.inr i) = ifaceCoord φ i := rfl

/-- Distinct slots receive distinct coordinates in `H`. -/
theorem slotCoord_injective {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) :
    Function.Injective (slotCoord φ) := fun _ _ h ↦ φ.injective (Subtype.ext h)

/-- Distinct dispensing tiles receive distinct coordinates. -/
theorem dispCoord_injective {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) :
    Function.Injective (dispCoord φ) := fun _ _ h ↦
  Sum.inl.inj (slotCoord_injective φ h)

/-- Distinct interfaces receive distinct coordinates. -/
theorem ifaceCoord_injective {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) :
    Function.Injective (ifaceCoord φ) := fun _ _ h ↦
  Sum.inr.inj (slotCoord_injective φ h)

/-- No dispensing tile shares a coordinate with an interface. -/
theorem dispCoord_ne_ifaceCoord {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m)
    (j : Fin k) (i : Fin m) : dispCoord φ j ≠ ifaceCoord φ i := fun h ↦ by
  cases slotCoord_injective φ h

/-- Every placed dispensing tile coordinate lies in `H`. -/
theorem dispCoord_mem {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) (j : Fin k) :
    dispCoord φ j ∈ H := (φ (.inl j)).2

/-- Every placed interface coordinate lies in `H`. -/
theorem ifaceCoord_mem {H : Finset (ℕ × ℕ)} {k m : ℕ} (φ : Placement H k m) (i : Fin m) :
    ifaceCoord φ i ∈ H := (φ (.inr i)).2

/-- Drugs dispensed at a physical tile `h ∈ H` under packing `D` and placement `φ`
($\varphi^{-1}(h)$ in the paper; empty for interface tiles). -/
def dispensersOnTile {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (h : {x : ℕ × ℕ // x ∈ H}) : Finset G :=
  match φ.symm h with
  | .inl j => D j
  | .inr _ => ∅

lemma dispensersOnTile_def {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (h : {x : ℕ × ℕ // x ∈ H}) :
    dispensersOnTile D φ h = match φ.symm h with | .inl j => D j | .inr _ => ∅ := rfl

@[simp] lemma dispensersOnTile_disp {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (j : Fin k) :
    dispensersOnTile D φ (φ (.inl j)) = D j := by
  simp [dispensersOnTile]

@[simp] lemma dispensersOnTile_iface {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (i : Fin m) :
    dispensersOnTile D φ (φ (.inr i)) = ∅ := by
  simp [dispensersOnTile]

/-- A feasible SHPPN covering route for order `S` starts at an interface `startIface`, visits a
sequence `tiles` of dispensing tiles covering every drug in `S`, and finishes at `endIface`. -/
@[ext] structure SHPPNRoute {G : Type*} {k : ℕ} (D : Fin k → Finset G) (m : ℕ)
    (S : Finset G) where
  /-- Starting interface tile. -/
  startIface : Fin m
  /-- Finishing interface tile. -/
  endIface : Fin m
  /-- Sequence of dispensing tiles visited between the interfaces. -/
  tiles : List (Fin k)
  /-- Every required drug in `S` is dispensed at some visited tile. -/
  covers : ∀ g ∈ S, ∃ j ∈ tiles, g ∈ D j

/-- Full coordinate sequence visited by an `SHPPNRoute` under placement `φ`. -/
def SHPPNRoute.coords {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ} {D : Fin k → Finset G}
    {S : Finset G} (φ : Placement H k m) (r : SHPPNRoute D m S) : List (ℕ × ℕ) :=
  ifaceCoord φ r.startIface :: (r.tiles.map (dispCoord φ) ++ [ifaceCoord φ r.endIface])

/-- Total Manhattan step count of an `SHPPNRoute` under placement `φ`. -/
def SHPPNRoute.length {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ} {D : Fin k → Finset G}
    {S : Finset G} (φ : Placement H k m) (r : SHPPNRoute D m S) : ℕ :=
  coordPathLength (r.coords φ)

lemma SHPPNRoute.coords_def {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ} {D : Fin k → Finset G}
    {S : Finset G} (φ : Placement H k m) (r : SHPPNRoute D m S) :
    r.coords φ =
      ifaceCoord φ r.startIface :: (r.tiles.map (dispCoord φ) ++ [ifaceCoord φ r.endIface]) :=
  rfl

lemma SHPPNRoute.length_def {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ} {D : Fin k → Finset G}
    {S : Finset G} (φ : Placement H k m) (r : SHPPNRoute D m S) :
    r.length φ = coordPathLength (r.coords φ) := rfl

/-- A one-dispenser-per-drug permutation route: selects one dispensing tile for each required drug
`g ∈ S` and visits them in a permutation order between a starting and finishing interface. -/
@[ext] structure DispenserPermRoute {G : Type*} {k : ℕ} (D : Fin k → Finset G) (m : ℕ)
    (S : Finset G) where
  /-- Starting interface tile. -/
  startIface : Fin m
  /-- Finishing interface tile. -/
  endIface : Fin m
  /-- Ordered list of `(drug, dispensing-tile)` selections, one per required drug in `S`. -/
  stops : List (G × Fin k)
  /-- Each drug appears at most once in `stops`. -/
  nodup_drugs : (stops.map Prod.fst).Nodup
  /-- The drugs in `stops` are precisely the required drugs `S`. -/
  covers_drugs : ∀ g, g ∈ stops.map Prod.fst ↔ g ∈ S
  /-- Every stop selects a tile actually supplying that drug. -/
  valid_stop : ∀ p ∈ stops, p.1 ∈ D p.2

/-- Underlying `SHPPNRoute` obtained by projecting a `DispenserPermRoute` to its tiles. -/
def DispenserPermRoute.toSHPPNRoute {G : Type*} {k m : ℕ} {D : Fin k → Finset G}
    {S : Finset G} (r : DispenserPermRoute D m S) : SHPPNRoute D m S where
  startIface := r.startIface
  endIface := r.endIface
  tiles := r.stops.map Prod.snd
  covers := by
    intro g hg
    have hmem : g ∈ r.stops.map Prod.fst := (r.covers_drugs g).mpr hg
    rcases List.mem_map.mp hmem with ⟨⟨g', j⟩, hp, rfl⟩
    exact ⟨j, List.mem_map.mpr ⟨(g', j), hp, rfl⟩, r.valid_stop (g', j) hp⟩

@[simp] lemma DispenserPermRoute.toSHPPNRoute_startIface {G : Type*} {k m : ℕ}
    {D : Fin k → Finset G} {S : Finset G} (r : DispenserPermRoute D m S) :
    r.toSHPPNRoute.startIface = r.startIface := rfl

@[simp] lemma DispenserPermRoute.toSHPPNRoute_endIface {G : Type*} {k m : ℕ}
    {D : Fin k → Finset G} {S : Finset G} (r : DispenserPermRoute D m S) :
    r.toSHPPNRoute.endIface = r.endIface := rfl

@[simp] lemma DispenserPermRoute.toSHPPNRoute_tiles {G : Type*} {k m : ℕ}
    {D : Fin k → Finset G} {S : Finset G} (r : DispenserPermRoute D m S) :
    r.toSHPPNRoute.tiles = r.stops.map Prod.snd := rfl

/-- Manhattan step count of a `DispenserPermRoute` under placement `φ`. -/
def DispenserPermRoute.length {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {S : Finset G} (φ : Placement H k m)
    (r : DispenserPermRoute D m S) : ℕ :=
  r.toSHPPNRoute.length φ

lemma DispenserPermRoute.length_def {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {S : Finset G} (φ : Placement H k m)
    (r : DispenserPermRoute D m S) :
    r.length φ = r.toSHPPNRoute.length φ := rfl

private noncomputable def extractStops {G : Type*} [DecidableEq G] {k : ℕ}
    (D : Fin k → Finset G) : Finset G → List (Fin k) → List (G × Fin k)
  | _, [] => []
  | rem, j :: js =>
    (rem ∩ D j).toList.map (fun g ↦ (g, j)) ++ extractStops D (rem \ D j) js

private lemma mem_extractStops_fst {G : Type*} [DecidableEq G] {k : ℕ}
    (D : Fin k → Finset G) :
    ∀ (rem : Finset G) (js : List (Fin k)) (g : G),
      g ∈ (extractStops D rem js).map Prod.fst ↔ g ∈ rem ∧ ∃ j ∈ js, g ∈ D j
  | rem, [], g => by simp [extractStops]
  | rem, j :: js, g => by
    simp only [extractStops, List.map_append, List.mem_append, List.map_map, Function.comp_def,
      List.map_id', Finset.mem_toList, Finset.mem_inter, mem_extractStops_fst, Finset.mem_sdiff,
      List.mem_cons]
    constructor
    · rintro (⟨hrem, hj⟩ | ⟨⟨hrem, _⟩, j', hj', hgj'⟩)
      · exact ⟨hrem, j, Or.inl rfl, hj⟩
      · exact ⟨hrem, j', Or.inr hj', hgj'⟩
    · rintro ⟨hrem, j', rfl | hj', hgj'⟩
      · exact Or.inl ⟨hrem, hgj'⟩
      · by_cases hgj : g ∈ D j
        · exact Or.inl ⟨hrem, hgj⟩
        · exact Or.inr ⟨⟨hrem, hgj⟩, j', hj', hgj'⟩

private lemma nodup_extractStops_fst {G : Type*} [DecidableEq G] {k : ℕ}
    (D : Fin k → Finset G) :
    ∀ (rem : Finset G) (js : List (Fin k)), ((extractStops D rem js).map Prod.fst).Nodup
  | _, [] => by simp [extractStops]
  | rem, j :: js => by
    simp only [extractStops, List.map_append, List.map_map, Function.comp_def, List.map_id']
    refine List.nodup_append.mpr ⟨Finset.nodup_toList _, nodup_extractStops_fst D _ js, ?_⟩
    intro g hg1 g' hg2 heq
    subst heq
    rw [Finset.mem_toList, Finset.mem_inter] at hg1
    rw [mem_extractStops_fst, Finset.mem_sdiff] at hg2
    exact hg2.1.2 hg1.2

private lemma valid_extractStops {G : Type*} [DecidableEq G] {k : ℕ}
    (D : Fin k → Finset G) :
    ∀ (rem : Finset G) (js : List (Fin k)) (p : G × Fin k),
      p ∈ extractStops D rem js → p.1 ∈ D p.2
  | _, [], p, hp => absurd hp (by simp [extractStops])
  | rem, j :: js, p, hp => by
    simp only [extractStops, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨g, hg, rfl⟩ | hp'
    · exact (Finset.mem_inter.mp (Finset.mem_toList.mp hg)).2
    · exact valid_extractStops D (rem \ D j) js p hp'

private lemma extractStops_length_le {G : Type*} [DecidableEq G] {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (b : ℕ × ℕ) :
    ∀ (a : ℕ × ℕ) (rem : Finset G) (js : List (Fin k)),
      coordPathLength
          (a :: (((extractStops D rem js).map (fun p ↦ dispCoord φ p.2)) ++ [b])) ≤
        coordPathLength (a :: (js.map (dispCoord φ) ++ [b]))
  | a, _, [] => le_rfl
  | a, rem, j :: js => by
    simp only [extractStops, List.map_append, List.map_map, Function.comp_def, List.append_assoc,
      List.map_cons, List.cons_append]
    set l := (rem ∩ D j).toList
    set rest := (extractStops D (rem \ D j) js).map (fun p ↦ dispCoord φ p.2) ++ [b]
    have hmap : l.map (fun _ ↦ dispCoord φ j) = List.replicate l.length (dispCoord φ j) := by
      simp [List.map_const']
    rw [hmap]
    cases hl : l.length with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      calc coordPathLength (a :: rest)
          ≤ manhattanDist a (dispCoord φ j) + coordPathLength (dispCoord φ j :: rest) :=
            coordPathLength_cons_le_add a (dispCoord φ j) rest
        _ ≤ manhattanDist a (dispCoord φ j) +
              coordPathLength (dispCoord φ j :: (js.map (dispCoord φ) ++ [b])) :=
            Nat.add_le_add_left (extractStops_length_le D φ b (dispCoord φ j) (rem \ D j) js) _
        _ = coordPathLength (a :: dispCoord φ j :: (js.map (dispCoord φ) ++ [b])) := rfl
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, coordPathLength_cons_cons,
        coordPathLength_replicate_append]
      exact Nat.add_le_add_left
        (extractStops_length_le D φ b (dispCoord φ j) (rem \ D j) js) _

/-- Every `SHPPNRoute` can be converted to a `DispenserPermRoute` of equal or smaller Manhattan
step count (via the triangle inequality). -/
theorem exists_dispenserPermRoute_length_le {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {S : Finset G} (φ : Placement H k m) (r : SHPPNRoute D m S) :
    ∃ r' : DispenserPermRoute D m S, r'.length φ ≤ r.length φ := by
  classical
  refine ⟨{
    startIface := r.startIface
    endIface := r.endIface
    stops := extractStops D S r.tiles
    nodup_drugs := nodup_extractStops_fst D S r.tiles
    covers_drugs := fun g ↦ by
      rw [mem_extractStops_fst]
      exact ⟨fun h ↦ h.1, fun hg ↦ ⟨hg, r.covers g hg⟩⟩
    valid_stop := valid_extractStops D S r.tiles
  }, ?_⟩
  simpa [DispenserPermRoute.length, DispenserPermRoute.toSHPPNRoute, SHPPNRoute.length,
    SHPPNRoute.coords, List.map_map, Function.comp_def] using
    extractStops_length_le D φ (ifaceCoord φ r.endIface) (ifaceCoord φ r.startIface) S r.tiles

/-- An order `S` is feasible for packing `D` and `m` interfaces iff there is at least one
interface and every drug in `S` is supplied by at least one dispensing tile. -/
def OrderFeasible {G : Type*} {k : ℕ} (D : Fin k → Finset G) (m : ℕ) (S : Finset G) : Prop :=
  0 < m ∧ ∀ g ∈ S, ∃ j : Fin k, g ∈ D j

lemma orderFeasible_def {G : Type*} {k : ℕ} (D : Fin k → Finset G) (m : ℕ) (S : Finset G) :
    OrderFeasible D m S = (0 < m ∧ ∀ g ∈ S, ∃ j : Fin k, g ∈ D j) := rfl

@[simp] lemma orderFeasible_iff {G : Type*} {k : ℕ} {D : Fin k → Finset G} {m : ℕ}
    {S : Finset G} : OrderFeasible D m S ↔ 0 < m ∧ ∀ g ∈ S, ∃ j : Fin k, g ∈ D j := Iff.rfl

/-- An order is feasible if and only if it admits an `SHPPNRoute`. -/
theorem orderFeasible_iff_nonempty_shppnRoute {G : Type*} {k m : ℕ}
    (D : Fin k → Finset G) (S : Finset G) :
    OrderFeasible D m S ↔ Nonempty (SHPPNRoute D m S) := by
  constructor
  · rintro ⟨hm, hcov⟩
    classical
    refine ⟨{
      startIface := ⟨0, hm⟩
      endIface := ⟨0, hm⟩
      tiles := List.finRange k
      covers := fun g hg ↦ by
        rcases hcov g hg with ⟨j, hj⟩
        exact ⟨j, List.mem_finRange j, hj⟩
    }⟩
  · rintro ⟨r⟩
    exact ⟨Fin.pos r.startIface, fun g hg ↦ by
      rcases r.covers g hg with ⟨j, _, hj⟩
      exact ⟨j, hj⟩⟩

/-- Shortest Hamiltonian Path with Neighborhoods (SHPPN) cost $\kappa_p(\varphi)$ for order `S`
under packing `D` and placement `φ` (minimum Manhattan step count over all feasible routes). -/
noncomputable def shppnCost {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (S : Finset G) : ℕ :=
  sInf {L : ℕ | ∃ r : SHPPNRoute D m S, r.length φ = L}

lemma shppnCost_def {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (S : Finset G) :
    shppnCost D φ S = sInf {L : ℕ | ∃ r : SHPPNRoute D m S, r.length φ = L} := rfl

/-- The SHPPN cost never exceeds the length of any feasible route. -/
theorem shppnCost_le {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {φ : Placement H k m} {S : Finset G} (r : SHPPNRoute D m S) :
    shppnCost D φ S ≤ r.length φ :=
  Nat.sInf_le ⟨r, rfl⟩

/-- The SHPPN cost never exceeds the length of any feasible `DispenserPermRoute`. -/
theorem shppnCost_le_dispenserPermRoute {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {φ : Placement H k m} {S : Finset G} (r : DispenserPermRoute D m S) :
    shppnCost D φ S ≤ r.length φ :=
  shppnCost_le r.toSHPPNRoute

/-- Every feasible order attains its SHPPN cost on some route. -/
theorem exists_shppnRoute_length_eq {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {φ : Placement H k m} {S : Finset G}
    (hfeas : OrderFeasible D m S) :
    ∃ r : SHPPNRoute D m S, r.length φ = shppnCost D φ S := by
  rcases (orderFeasible_iff_nonempty_shppnRoute D S).mp hfeas with ⟨r₀⟩
  exact Nat.sInf_mem (s := {L : ℕ | ∃ r : SHPPNRoute D m S, r.length φ = L}) ⟨r₀.length φ, r₀, rfl⟩

/-- Lower-bound characterization of `shppnCost` for feasible orders. -/
theorem le_shppnCost_iff {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {φ : Placement H k m} {S : Finset G}
    (hfeas : OrderFeasible D m S) {B : ℕ} :
    B ≤ shppnCost D φ S ↔ ∀ r : SHPPNRoute D m S, B ≤ r.length φ := by
  constructor
  · intro hB r
    exact hB.trans (shppnCost_le r)
  · intro h
    rcases exists_shppnRoute_length_eq (φ := φ) hfeas with ⟨r, hr⟩
    rw [← hr]
    exact h r

/-- Upper-bound characterization of `shppnCost` for feasible orders. -/
theorem shppnCost_le_iff {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {φ : Placement H k m} {S : Finset G}
    (hfeas : OrderFeasible D m S) {B : ℕ} :
    shppnCost D φ S ≤ B ↔ ∃ r : SHPPNRoute D m S, r.length φ ≤ B := by
  constructor
  · intro hB
    rcases exists_shppnRoute_length_eq (φ := φ) hfeas with ⟨r, hr⟩
    exact ⟨r, hr.le.trans hB⟩
  · rintro ⟨r, hr⟩
    exact (shppnCost_le r).trans hr

/-- The minimum over covering tile routes (`shppnCost`) coincides exactly with the minimum over
one-dispenser-per-drug permutation routes. -/
theorem shppnCost_eq_sInf_dispenserPermRoute {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {φ : Placement H k m} {S : Finset G}
    (hfeas : OrderFeasible D m S) :
    shppnCost D φ S = sInf {L : ℕ | ∃ r : DispenserPermRoute D m S, r.length φ = L} := by
  rcases exists_shppnRoute_length_eq (φ := φ) hfeas with ⟨r₀, hr₀⟩
  rcases exists_dispenserPermRoute_length_le φ r₀ with ⟨r', hr'⟩
  apply le_antisymm
  · refine le_csInf ⟨r'.length φ, r', rfl⟩ ?_
    rintro L ⟨r, rfl⟩
    exact shppnCost_le_dispenserPermRoute r
  · exact (Nat.sInf_le (s := {L : ℕ | ∃ r : DispenserPermRoute D m S, r.length φ = L})
      ⟨r', rfl⟩).trans (hr'.trans hr₀.le)

/-- Sum of SHPPN costs across a finite family of historical orders. -/
noncomputable def placementTotalCost {G ι : Type*} [Fintype ι] {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (orders : ι → Finset G) : ℕ :=
  ∑ p : ι, shppnCost D φ (orders p)

lemma placementTotalCost_def {G ι : Type*} [Fintype ι] {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (orders : ι → Finset G) :
    placementTotalCost D φ orders = ∑ p : ι, shppnCost D φ (orders p) := rfl

/-- Mean-step placement objective $\text{placement}(\varphi)$ averaged over historical orders. -/
noncomputable def placementObj {G ι : Type*} [Fintype ι] {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (orders : ι → Finset G) : ℝ :=
  (placementTotalCost D φ orders : ℝ) / (Fintype.card ι : ℝ)

lemma placementObj_def {G ι : Type*} [Fintype ι] {H : Finset (ℕ × ℕ)} {k m : ℕ}
    (D : Fin k → Finset G) (φ : Placement H k m) (orders : ι → Finset G) :
    placementObj D φ orders = (placementTotalCost D φ orders : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- Threshold characterization of `placementObj` for nonempty historical order sets. -/
theorem placementObj_le_iff {G ι : Type*} [Fintype ι] [Nonempty ι] {H : Finset (ℕ × ℕ)}
    {k m : ℕ} (D : Fin k → Finset G) (φ : Placement H k m) (orders : ι → Finset G) (B : ℝ) :
    placementObj D φ orders ≤ B ↔
      (placementTotalCost D φ orders : ℝ) ≤ B * (Fintype.card ι : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [placementObj_def, div_le_iff₀ hpos]

end Papers.arxiv_2604_21029
