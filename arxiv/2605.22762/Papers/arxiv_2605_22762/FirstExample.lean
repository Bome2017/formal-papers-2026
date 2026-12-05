module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeti Kamilya, Jarkko Kari, Katariina
   Paturi, "Minimality, transitivity and sensitivity of non-uniform cellular automata",
   arXiv:2605.22762, https://arxiv.org/abs/2605.22762. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22762.Defs

import Mathlib.Data.Finset.Max

/-!
# Strongly and Syndetically Transitive Non-Mixing One-Dimensional NUCA

This module formalizes the motivating one-dimensional two-state non-uniform cellular automaton
(NUCA) over $\Sigma = \{0, 1\}$ (`Fin 2`) with neighborhood $\{-1, 0, 1\} \subseteq \mathbb{Z}$,
where negative cells apply the right shift, cell $0$ toggles its own bit modulo $2$, and positive
cells apply the left shift. It proves, under standard Lean axioms, explicit formulas for all
forward iterates of the global map and establishes that the system is strongly transitive,
topologically transitive, and syndetically transitive, yet neither totally transitive, topologically
weakly mixing, nor topologically mixing.

## Main declarations

- `Papers.arxiv_2605_22762.cell1`, `Papers.arxiv_2605_22762.firstExampleNeighborhood`:
  embedding $\mathbb{Z} \to \mathrm{Cell}\,1$ and the three-cell neighborhood $\{-1, 0, 1\}$.
- `Papers.arxiv_2605_22762.rightShiftRule`, `Papers.arxiv_2605_22762.leftShiftRule`,
  `Papers.arxiv_2605_22762.toggleRule`, `Papers.arxiv_2605_22762.firstExampleDist`,
  `Papers.arxiv_2605_22762.firstExampleNUCA`:
  local rules, rule distribution, and full one-dimensional NUCA.
- `Papers.arxiv_2605_22762.firstExampleNUCA_fullMap_of_neg`,
  `Papers.arxiv_2605_22762.firstExampleNUCA_fullMap_of_zero`,
  `Papers.arxiv_2605_22762.firstExampleNUCA_fullMap_of_pos`, and their iterate formulas
  `Papers.arxiv_2605_22762.firstExampleNUCA_fullMap_iterate_of_neg`,
  `Papers.arxiv_2605_22762.firstExampleNUCA_fullMap_iterate_of_zero`,
  `Papers.arxiv_2605_22762.firstExampleNUCA_fullMap_iterate_of_pos`.
- `Papers.arxiv_2605_22762.isStronglyTransitive_firstExampleFull`,
  `Papers.arxiv_2605_22762.isStronglyTransitive_firstExample`,
  `Papers.arxiv_2605_22762.isTopologicallyTransitive_firstExampleFull`,
  `Papers.arxiv_2605_22762.isTopologicallyTransitive_firstExample`,
  `Papers.arxiv_2605_22762.isSyndeticallyTransitive_firstExampleFull`,
  `Papers.arxiv_2605_22762.isSyndeticallyTransitive_firstExample`:
  strong, topological, and syndetic transitivity for both `firstExampleNUCA.fullMap` and
  `firstExampleNUCA.globalMap`.
- `Papers.arxiv_2605_22762.not_isTotallyTransitive_firstExampleFull`,
  `Papers.arxiv_2605_22762.not_isTotallyTransitive_firstExample`,
  `Papers.arxiv_2605_22762.not_forall_isTopologicallyTransitive_iterate_firstExampleFull`,
  `Papers.arxiv_2605_22762.not_forall_isTopologicallyTransitive_iterate_firstExample`,
  `Papers.arxiv_2605_22762.not_isTopologicallyWeaklyMixing_firstExampleFull`,
  `Papers.arxiv_2605_22762.not_isTopologicallyWeaklyMixing_firstExample`,
  `Papers.arxiv_2605_22762.not_isTopologicallyMixing_firstExampleFull`,
  `Papers.arxiv_2605_22762.not_isTopologicallyMixing_firstExample`:
  failure of total transitivity, weak mixing, and mixing.

## Source correspondence

Corresponds to Section 2 (`Preliminaries`, `\label{ex:firstexample}` and the preceding syndetic
transitivity remark) of Supreeti Kamilya, Jarkko Kari, and Katariina Paturi, *Minimality,
transitivity and sensitivity of non-uniform cellular automata*, `arXiv:2605.22762`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_22762

open Filter Function Set TopologicalSpace
open scoped Topology Fin.NatCast

/-! ### 1. One-dimensional cells, neighborhood, local rules, and NUCA -/

section Construction

/-- Canonical embedding of an integer coordinate $k \in \mathbb{Z}$ as a cell in
`Cell 1 = Fin 1 → ℤ`. -/
def cell1 (k : ℤ) : Cell 1 := fun _ ↦ k

/-- Definitional unfolding of `cell1`. -/
lemma cell1_def (k : ℤ) : cell1 k = fun _ ↦ k := rfl

/-- Coordinate evaluation of `cell1`. -/
@[simp, grind =]
lemma cell1_apply (k : ℤ) (i : Fin 1) : cell1 k i = k := rfl

/-- Evaluating `cell1 (x 0)` recovers any `x : Cell 1`. -/
@[simp]
lemma cell1_zero_coord (x : Cell 1) : cell1 (x 0) = x := by
  ext i
  rw [Fin.eq_zero i]
  rfl

/-- `cell1 0` is the zero cell `0 : Cell 1`. -/
@[simp]
lemma cell1_zero : cell1 0 = 0 := rfl

/-- `cell1` preserves addition. -/
lemma cell1_add (a b : ℤ) : cell1 (a + b) = cell1 a + cell1 b := by
  ext i
  rfl

/-- `cell1` preserves negation. -/
lemma cell1_neg (a : ℤ) : cell1 (-a) = -cell1 a := by
  ext i
  rfl

/-- `cell1` preserves subtraction. -/
lemma cell1_sub (a b : ℤ) : cell1 (a - b) = cell1 a - cell1 b := by
  ext i
  rfl

/-- Injectivity of `cell1`. -/
lemma cell1_injective : Function.Injective cell1 := fun _ _ h ↦ congrFun h 0

/-- Equality criterion for `cell1`. -/
@[simp]
lemma cell1_eq_iff (a b : ℤ) : cell1 a = cell1 b ↔ a = b := cell1_injective.eq_iff

/-- The three-cell neighborhood $\{-1, 0, 1\} \subseteq \mathbb{Z}^1$ for the two-state NUCA. -/
def firstExampleNeighborhood : Finset (Cell 1) :=
  {cell1 (-1), cell1 0, cell1 1}

/-- Definitional unfolding of `firstExampleNeighborhood`. -/
lemma firstExampleNeighborhood_def :
    firstExampleNeighborhood = {cell1 (-1), cell1 0, cell1 1} := rfl

/-- Nonemptiness of `firstExampleNeighborhood`. -/
lemma firstExampleNeighborhood_nonempty : firstExampleNeighborhood.Nonempty :=
  ⟨cell1 0, by simp [firstExampleNeighborhood]⟩

/-- Membership characterization for `firstExampleNeighborhood`. -/
@[simp, grind =]
lemma mem_firstExampleNeighborhood_iff {y : Cell 1} :
    y ∈ firstExampleNeighborhood ↔ y = cell1 (-1) ∨ y = cell1 0 ∨ y = cell1 1 := by
  simp [firstExampleNeighborhood]

/-- Cell `-1` belongs to `firstExampleNeighborhood`. -/
lemma cell1_neg_one_mem_firstExampleNeighborhood :
    cell1 (-1) ∈ firstExampleNeighborhood := by simp

/-- Cell `0` belongs to `firstExampleNeighborhood`. -/
lemma cell1_zero_mem_firstExampleNeighborhood :
    cell1 0 ∈ firstExampleNeighborhood := by simp

/-- Cell `1` belongs to `firstExampleNeighborhood`. -/
lemma cell1_one_mem_firstExampleNeighborhood :
    cell1 1 ∈ firstExampleNeighborhood := by simp

/-- The right-shift local rule $f_\rightarrow(p) = p(-1)$ on neighborhood $\{-1, 0, 1\}$. -/
def rightShiftRule : LocalRule (Fin 2) 1 where
  neighborhood := firstExampleNeighborhood
  neighborhood_nonempty := firstExampleNeighborhood_nonempty
  rule p := p ⟨cell1 (-1), cell1_neg_one_mem_firstExampleNeighborhood⟩

/-- Neighborhood of `rightShiftRule`. -/
@[simp]
lemma rightShiftRule_neighborhood :
    rightShiftRule.neighborhood = firstExampleNeighborhood := rfl

/-- Transition function of `rightShiftRule`. -/
@[simp]
lemma rightShiftRule_rule (p : rightShiftRule.neighborhood → Fin 2) :
    rightShiftRule.rule p = p ⟨cell1 (-1), cell1_neg_one_mem_firstExampleNeighborhood⟩ := rfl

/-- The left-shift local rule $f_\leftarrow(p) = p(1)$ on neighborhood $\{-1, 0, 1\}$. -/
def leftShiftRule : LocalRule (Fin 2) 1 where
  neighborhood := firstExampleNeighborhood
  neighborhood_nonempty := firstExampleNeighborhood_nonempty
  rule p := p ⟨cell1 1, cell1_one_mem_firstExampleNeighborhood⟩

/-- Neighborhood of `leftShiftRule`. -/
@[simp]
lemma leftShiftRule_neighborhood :
    leftShiftRule.neighborhood = firstExampleNeighborhood := rfl

/-- Transition function of `leftShiftRule`. -/
@[simp]
lemma leftShiftRule_rule (p : leftShiftRule.neighborhood → Fin 2) :
    leftShiftRule.rule p = p ⟨cell1 1, cell1_one_mem_firstExampleNeighborhood⟩ := rfl

/-- The toggle local rule $g(p) = p(0) + 1 \pmod 2$ on neighborhood $\{-1, 0, 1\}$. -/
def toggleRule : LocalRule (Fin 2) 1 where
  neighborhood := firstExampleNeighborhood
  neighborhood_nonempty := firstExampleNeighborhood_nonempty
  rule p := p ⟨cell1 0, cell1_zero_mem_firstExampleNeighborhood⟩ + 1

/-- Neighborhood of `toggleRule`. -/
@[simp]
lemma toggleRule_neighborhood :
    toggleRule.neighborhood = firstExampleNeighborhood := rfl

/-- Transition function of `toggleRule`. -/
@[simp]
lemma toggleRule_rule (p : toggleRule.neighborhood → Fin 2) :
    toggleRule.rule p = p ⟨cell1 0, cell1_zero_mem_firstExampleNeighborhood⟩ + 1 := rfl

/-- Rule distribution on $\mathbb{Z}^1$ assigning `rightShiftRule` on negative cells, `toggleRule`
at $0$, and `leftShiftRule` on positive cells. -/
def firstExampleDist (x : Cell 1) : LocalRule (Fin 2) 1 :=
  if x 0 < 0 then rightShiftRule
  else if x 0 = 0 then toggleRule
  else leftShiftRule

/-- Definitional unfolding of `firstExampleDist`. -/
lemma firstExampleDist_def (x : Cell 1) :
    firstExampleDist x =
      if x 0 < 0 then rightShiftRule else if x 0 = 0 then toggleRule else leftShiftRule := rfl

/-- Value of `firstExampleDist` at a negative cell. -/
@[simp]
lemma firstExampleDist_of_neg {x : Cell 1} (hx : x 0 < 0) :
    firstExampleDist x = rightShiftRule :=
  ite_eq_left hx

/-- Value of `firstExampleDist` at cell `0`. -/
@[simp]
lemma firstExampleDist_of_zero {x : Cell 1} (hx : x 0 = 0) :
    firstExampleDist x = toggleRule := by
  dsimp only [firstExampleDist]
  rw [ite_eq_right (by omega : ¬ x 0 < 0), ite_eq_left hx]

/-- Value of `firstExampleDist` at a positive cell. -/
@[simp]
lemma firstExampleDist_of_pos {x : Cell 1} (hx : 0 < x 0) :
    firstExampleDist x = leftShiftRule := by
  dsimp only [firstExampleDist]
  rw [ite_eq_right (by omega : ¬ x 0 < 0), ite_eq_right (by omega : x 0 ≠ 0)]

/-- Every value of `firstExampleDist` lies in `{rightShiftRule, leftShiftRule, toggleRule}`. -/
lemma firstExampleDist_mem (x : Cell 1) :
    firstExampleDist x ∈
      ({rightShiftRule, leftShiftRule, toggleRule} : Set (LocalRule (Fin 2) 1)) := by
  rcases lt_trichotomy (x 0) 0 with h | h | h
  · rw [firstExampleDist_of_neg h]
    exact Set.mem_insert _ _
  · rw [firstExampleDist_of_zero h]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rw [firstExampleDist_of_pos h]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- The full one-dimensional two-state NUCA with rule set
$\{f_\rightarrow, f_\leftarrow, g\}$ and distribution `firstExampleDist`. -/
def firstExampleNUCA : SubsetNUCA (Fin 2) 1 Set.univ where
  ruleSet := {rightShiftRule, leftShiftRule, toggleRule}
  ruleSet_finite := by simp
  dist x := firstExampleDist x.1
  dist_mem x := firstExampleDist_mem x.1
  neighborhood_subset _ _ _ := trivial

/-- Evaluation of `firstExampleNUCA.dist` via `firstExampleDist`. -/
@[simp]
lemma firstExampleNUCA_dist (x : ↥(Set.univ : Set (Cell 1))) :
    firstExampleNUCA.dist x = firstExampleDist x.1 := rfl

end Construction

/-! ### 2. Explicit one-step and iterate evaluation formulas -/

section IterateFormulas

/-- One-step evaluation of `firstExampleNUCA.fullMap` at a negative cell `x 0 < 0`. -/
lemma firstExampleNUCA_fullMap_of_neg (c : Cell 1 → Fin 2) {x : Cell 1} (hx : x 0 < 0) :
    firstExampleNUCA.fullMap c x = c (cell1 (x 0 - 1)) := by
  rw [SubsetNUCA.fullMap_apply, firstExampleNUCA_dist, firstExampleDist_of_neg hx,
    rightShiftRule_rule]
  congr 1
  calc
    x + cell1 (-1) = cell1 (x 0) + cell1 (-1) := by rw [cell1_zero_coord]
    _ = cell1 (x 0 - 1) := by rw [← cell1_add, sub_eq_add_neg]

/-- One-step evaluation of `firstExampleNUCA.fullMap` at cell `0` (`x 0 = 0`). -/
lemma firstExampleNUCA_fullMap_of_zero (c : Cell 1 → Fin 2) {x : Cell 1} (hx : x 0 = 0) :
    firstExampleNUCA.fullMap c x = c x + 1 := by
  rw [SubsetNUCA.fullMap_apply, firstExampleNUCA_dist, firstExampleDist_of_zero hx,
    toggleRule_rule]
  simp

/-- One-step evaluation of `firstExampleNUCA.fullMap` at a positive cell `0 < x 0`. -/
lemma firstExampleNUCA_fullMap_of_pos (c : Cell 1 → Fin 2) {x : Cell 1} (hx : 0 < x 0) :
    firstExampleNUCA.fullMap c x = c (cell1 (x 0 + 1)) := by
  rw [SubsetNUCA.fullMap_apply, firstExampleNUCA_dist, firstExampleDist_of_pos hx,
    leftShiftRule_rule]
  congr 1
  calc
    x + cell1 1 = cell1 (x 0) + cell1 1 := by rw [cell1_zero_coord]
    _ = cell1 (x 0 + 1) := by rw [← cell1_add]

/-- Forward iterate evaluation of `firstExampleNUCA.fullMap` at a negative cell `x 0 < 0`:
$H^t(c)(x) = c(x - t)$. -/
@[simp]
theorem firstExampleNUCA_fullMap_iterate_of_neg (t : ℕ) (c : Cell 1 → Fin 2) {x : Cell 1}
    (hx : x 0 < 0) :
    firstExampleNUCA.fullMap^[t] c x = c (cell1 (x 0 - (t : ℤ))) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', firstExampleNUCA_fullMap_of_neg _ hx,
      ih (by simp only [cell1_apply]; omega), cell1_apply, Nat.cast_succ]
    congr 2
    omega

/-- Forward iterate evaluation of `firstExampleNUCA.fullMap` at cell `0` (`x 0 = 0`):
$H^t(c)(x) = c(x) + (t \bmod 2)$. -/
@[simp]
theorem firstExampleNUCA_fullMap_iterate_of_zero (t : ℕ) (c : Cell 1 → Fin 2) {x : Cell 1}
    (hx : x 0 = 0) :
    firstExampleNUCA.fullMap^[t] c x = c x + (t : Fin 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', firstExampleNUCA_fullMap_of_zero _ hx, ih, Nat.cast_succ,
      add_assoc]

/-- Forward iterate evaluation of `firstExampleNUCA.fullMap` at a positive cell `0 < x 0`:
$H^t(c)(x) = c(x + t)$. -/
@[simp]
theorem firstExampleNUCA_fullMap_iterate_of_pos (t : ℕ) (c : Cell 1 → Fin 2) {x : Cell 1}
    (hx : 0 < x 0) :
    firstExampleNUCA.fullMap^[t] c x = c (cell1 (x 0 + (t : ℤ))) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', firstExampleNUCA_fullMap_of_pos _ hx,
      ih (by simp only [cell1_apply]; omega), cell1_apply, Nat.cast_succ]
    congr 2
    omega

end IterateFormulas

/-! ### 3. Dynamical properties: strong, topological, and syndetic transitivity, and non-mixing -/

section DynamicalProperties

private lemma fin_two_cast_two_mul (k : ℕ) : ((2 * k : ℕ) : Fin 2) = 0 :=
  Fin.ext (by simp [Nat.mul_mod_right])

private lemma fin_two_add_one_eq_of_ne {u b : Fin 2} (h : u ≠ b) : u + 1 = b := by
  fin_cases u <;> fin_cases b <;> simp_all

private lemma fin_two_add_cast_parity (a b : Fin 2) (t : ℕ) :
    a + (t : Fin 2) = b ∨ a + ((t + 1 : ℕ) : Fin 2) = b := by
  by_cases h : a + (t : Fin 2) = b
  · exact Or.inl h
  · right
    rw [Nat.cast_succ, ← add_assoc]
    exact fin_two_add_one_eq_of_ne h

private lemma isOpen_fullCylinder {d : ℕ} {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (c : Cell d → α) (D : Finset (Cell d)) :
    IsOpen (fullCylinder c (D : Set (Cell d))) := by
  have heq : fullCylinder c (D : Set (Cell d)) =
      ⋂ x ∈ D, (fun e : Cell d → α ↦ e x) ⁻¹' {c x} := by
    ext e
    simp [mem_fullCylinder_iff]
  rw [heq]
  exact isOpen_biInter_finset fun x _ ↦ (isOpen_discrete {c x}).preimage (continuous_apply x)

private lemma nonempty_fullCylinder {d : ℕ} {α : Type*} (c : Cell d → α) (D : Set (Cell d)) :
    (fullCylinder c D).Nonempty :=
  ⟨c, fun _ _ ↦ rfl⟩

private lemma exists_fullCylinder_subset_of_isOpen {d : ℕ} {α : Type*} [TopologicalSpace α]
    {U : Set (Cell d → α)} (hU : IsOpen U) {c : Cell d → α} (hc : c ∈ U) :
    ∃ D : Finset (Cell d), fullCylinder c (D : Set (Cell d)) ⊆ U := by
  obtain ⟨I, t, ht, hIU⟩ := isOpen_pi_iff.mp hU c hc
  refine ⟨I, fun e he ↦ hIU fun i hi ↦ ?_⟩
  rw [mem_fullCylinder_iff.mp he i (Finset.mem_coe.mpr hi)]
  exact (ht i hi).2

private lemma exists_mem_fullCylinder_iterate_eq_of_ge (c e : Cell 1 → Fin 2)
    (D : Finset (Cell 1)) {t : ℕ}
    (htR : D.sup (fun x ↦ (x 0).natAbs) ≤ t)
    (ht0 : c 0 + (t : Fin 2) = e 0) :
    ∃ x ∈ fullCylinder c (D : Set (Cell 1)),
      firstExampleNUCA.fullMap^[t] x = e := by
  let R : ℕ := D.sup fun x ↦ (x 0).natAbs
  let x : Cell 1 → Fin 2 := fun z ↦
    if z 0 < -(R : ℤ) then e (cell1 (z 0 + (t : ℤ)))
    else if z 0 ≤ (R : ℤ) then c z
    else e (cell1 (z 0 - (t : ℤ)))
  have hxD : x ∈ fullCylinder c (D : Set (Cell 1)) := by
    intro z hz
    have hz_le : (z 0).natAbs ≤ R :=
      Finset.le_sup (f := fun y : Cell 1 ↦ (y 0).natAbs) hz
    have hbounds : ¬ z 0 < -(R : ℤ) ∧ z 0 ≤ (R : ℤ) := by omega
    dsimp only [x]
    rw [ite_eq_right hbounds.1, ite_eq_left hbounds.2]
  refine ⟨x, hxD, ?_⟩
  ext y
  rcases lt_trichotomy (y 0) 0 with hy_neg | hy_zero | hy_pos
  · rw [firstExampleNUCA_fullMap_iterate_of_neg t x hy_neg]
    have hlt : (cell1 (y 0 - (t : ℤ))) 0 < -(R : ℤ) := by
      rw [cell1_apply]
      change R ≤ t at htR
      omega
    dsimp only [x]
    rw [ite_eq_left hlt, cell1_apply]
    congr 1
    rw [sub_add_cancel, cell1_zero_coord]
  · rw [firstExampleNUCA_fullMap_iterate_of_zero t x hy_zero]
    have hbounds : ¬ y 0 < -(R : ℤ) ∧ y 0 ≤ (R : ℤ) := by omega
    dsimp only [x]
    rw [ite_eq_right hbounds.1, ite_eq_left hbounds.2]
    have hy0 : y = 0 := by
      rw [← cell1_zero_coord y, hy_zero, cell1_zero]
    rw [hy0, ht0]
  · rw [firstExampleNUCA_fullMap_iterate_of_pos t x hy_pos]
    have hnot1 : ¬ (cell1 (y 0 + (t : ℤ))) 0 < -(R : ℤ) := by
      rw [cell1_apply]
      omega
    have hnot2 : ¬ (cell1 (y 0 + (t : ℤ))) 0 ≤ (R : ℤ) := by
      rw [cell1_apply]
      change R ≤ t at htR
      omega
    dsimp only [x]
    rw [ite_eq_right hnot1, ite_eq_right hnot2, cell1_apply]
    congr 1
    rw [add_sub_cancel_right, cell1_zero_coord]

/-- `firstExampleNUCA.fullMap` is strongly transitive on `Cell 1 → Fin 2`. -/
theorem isStronglyTransitive_firstExampleFull :
    IsStronglyTransitive firstExampleNUCA.fullMap := by
  rw [isStronglyTransitive_iff_forall_mem]
  intro U hU ⟨c, hcU⟩ e
  obtain ⟨D, hDU⟩ := exists_fullCylinder_subset_of_isOpen hU hcU
  let R : ℕ := D.sup fun x ↦ (x 0).natAbs
  let r : ℕ := 2 * (R + 1) + if c 0 = e 0 then 0 else 1
  have hrR : R ≤ r := by
    dsimp only [r]
    omega
  have hr0 : c 0 + (r : Fin 2) = e 0 := by
    dsimp only [r]
    rw [Nat.cast_add, fin_two_cast_two_mul, zero_add]
    split_ifs with hce
    · simp [hce]
    · rw [Nat.cast_one]
      exact fin_two_add_one_eq_of_ne hce
  obtain ⟨e', he'D, he'r⟩ := exists_mem_fullCylinder_iterate_eq_of_ge c e D hrR hr0
  exact ⟨e', hDU he'D, r, he'r⟩

/-- `firstExampleNUCA.globalMap` is strongly transitive on `↥Set.univ → Fin 2`. -/
theorem isStronglyTransitive_firstExample :
    IsStronglyTransitive firstExampleNUCA.globalMap :=
  (isStronglyTransitive_iff_of_homeomorph firstExampleNUCA.semiconj_fullDomainConfigEquiv).mpr
    isStronglyTransitive_firstExampleFull

/-- `firstExampleNUCA.fullMap` is topologically transitive on `Cell 1 → Fin 2`. -/
theorem isTopologicallyTransitive_firstExampleFull :
    Dynamics.IsTopologicallyTransitive firstExampleNUCA.fullMap :=
  isStronglyTransitive_firstExampleFull.isTopologicallyTransitive

/-- `firstExampleNUCA.globalMap` is topologically transitive on `↥Set.univ → Fin 2`. -/
theorem isTopologicallyTransitive_firstExample :
    Dynamics.IsTopologicallyTransitive firstExampleNUCA.globalMap :=
  isStronglyTransitive_firstExample.isTopologicallyTransitive

/-- `firstExampleNUCA.fullMap` is syndetically transitive on `Cell 1 → Fin 2`. -/
theorem isSyndeticallyTransitive_firstExampleFull :
    IsSyndeticallyTransitive firstExampleNUCA.fullMap := by
  intro U V hU ⟨c, hcU⟩ hV ⟨e, heV⟩
  obtain ⟨D, hDU⟩ := exists_fullCylinder_subset_of_isOpen hU hcU
  let R : ℕ := D.sup fun x ↦ (x 0).natAbs
  refine ⟨Finset.range (R + 2), fun m ↦ ?_⟩
  let t₀ : ℕ := max m R
  rcases fin_two_add_cast_parity (c 0) (e 0) t₀ with ht₀ | ht₀
  · refine ⟨t₀ - m, Finset.mem_range.mpr (by dsimp only [t₀]; omega), ?_⟩
    have hm_eq : t₀ - m + m = t₀ := Nat.sub_add_cancel (le_max_left m R)
    rw [hm_eq, Dynamics.mem_hittingTimes_iff]
    obtain ⟨x, hxD, hxe⟩ :=
      exists_mem_fullCylinder_iterate_eq_of_ge c e D (le_max_right m R) ht₀
    exact ⟨e, ⟨x, hDU hxD, hxe⟩, heV⟩
  · refine ⟨t₀ + 1 - m, Finset.mem_range.mpr (by dsimp only [t₀]; omega), ?_⟩
    have hm_eq : t₀ + 1 - m + m = t₀ + 1 :=
      Nat.sub_add_cancel ((le_max_left m R).trans (Nat.le_succ t₀))
    rw [hm_eq, Dynamics.mem_hittingTimes_iff]
    obtain ⟨x, hxD, hxe⟩ :=
      exists_mem_fullCylinder_iterate_eq_of_ge c e D ((le_max_right m R).trans (Nat.le_succ t₀)) ht₀
    exact ⟨e, ⟨x, hDU hxD, hxe⟩, heV⟩

/-- `firstExampleNUCA.globalMap` is syndetically transitive on `↥Set.univ → Fin 2`. -/
theorem isSyndeticallyTransitive_firstExample :
    IsSyndeticallyTransitive firstExampleNUCA.globalMap :=
  (isSyndeticallyTransitive_iff_of_homeomorph firstExampleNUCA.semiconj_fullDomainConfigEquiv).mpr
    isSyndeticallyTransitive_firstExampleFull

/-- Every even forward iterate of `firstExampleNUCA.fullMap` fixes cell `0`. -/
lemma firstExampleNUCA_fullMap_iterate_two_mul_zero (k : ℕ) (c : Cell 1 → Fin 2) :
    (firstExampleNUCA.fullMap^[2 * k] c) 0 = c 0 := by
  rw [firstExampleNUCA_fullMap_iterate_of_zero _ c rfl, fin_two_cast_two_mul, add_zero]

/-- `firstExampleNUCA.fullMap^[2]` fixes cell `0`. -/
lemma firstExampleNUCA_fullMap_iterate_two_zero (c : Cell 1 → Fin 2) :
    (firstExampleNUCA.fullMap^[2] c) 0 = c 0 := by
  simp

/-- `firstExampleNUCA.fullMap` is not totally transitive (`firstExampleNUCA.fullMap^[2]` fails
topological transitivity). -/
theorem not_isTotallyTransitive_firstExampleFull :
    ¬ Dynamics.IsTotallyTransitive firstExampleNUCA.fullMap := by
  intro htot
  have h2 := htot 2 (by omega)
  let c₀ : Cell 1 → Fin 2 := fun _ ↦ 0
  let c₁ : Cell 1 → Fin 2 := fun _ ↦ 1
  let D₀ : Finset (Cell 1) := {0}
  obtain ⟨t, y, ⟨x, hx₀, hxy⟩, hy₁⟩ :=
    h2 (fullCylinder c₀ (D₀ : Set (Cell 1))) (fullCylinder c₁ (D₀ : Set (Cell 1)))
      (isOpen_fullCylinder c₀ D₀) (nonempty_fullCylinder c₀ _)
      (isOpen_fullCylinder c₁ D₀) (nonempty_fullCylinder c₁ _)
  have h0mem : (0 : Cell 1) ∈ (D₀ : Set (Cell 1)) := by simp [D₀]
  have hx0 : x 0 = 0 := mem_fullCylinder_iff.mp hx₀ 0 h0mem
  have hy0 : y 0 = 1 := mem_fullCylinder_iff.mp hy₁ 0 h0mem
  have hiter : y 0 = x 0 := by
    rw [← hxy, ← Function.iterate_mul, firstExampleNUCA_fullMap_iterate_two_mul_zero]
  have h01 : (0 : Fin 2) = 1 := hx0.symm.trans (hiter.symm.trans hy0)
  exact absurd h01 (by decide)

/-- `firstExampleNUCA.globalMap` is not totally transitive. -/
theorem not_isTotallyTransitive_firstExample :
    ¬ Dynamics.IsTotallyTransitive firstExampleNUCA.globalMap :=
  mt (isTotallyTransitive_iff_of_homeomorph firstExampleNUCA.semiconj_fullDomainConfigEquiv).mp
    not_isTotallyTransitive_firstExampleFull

/-- Not every natural iterate `firstExampleNUCA.fullMap^[n]` is topologically transitive. -/
theorem not_forall_isTopologicallyTransitive_iterate_firstExampleFull :
    ¬ ∀ n : ℕ, Dynamics.IsTopologicallyTransitive (firstExampleNUCA.fullMap^[n]) :=
  fun h ↦ not_isTotallyTransitive_firstExampleFull fun n _ ↦ h n

/-- Not every natural iterate `firstExampleNUCA.globalMap^[n]` is topologically transitive. -/
theorem not_forall_isTopologicallyTransitive_iterate_firstExample :
    ¬ ∀ n : ℕ, Dynamics.IsTopologicallyTransitive (firstExampleNUCA.globalMap^[n]) :=
  fun h ↦ not_isTotallyTransitive_firstExample fun n _ ↦ h n

private lemma prodMap_iterate_apply {S : Type*} (F : S → S) (t : ℕ) (p : S × S) :
    (Prod.map F F)^[t] p = (F^[t] p.1, F^[t] p.2) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, Prod.map_apply]

/-- `firstExampleNUCA.fullMap` is not topologically weakly mixing on `Cell 1 → Fin 2`. -/
theorem not_isTopologicallyWeaklyMixing_firstExampleFull :
    ¬ Dynamics.IsTopologicallyWeaklyMixing firstExampleNUCA.fullMap := by
  intro hwm
  let c₀ : Cell 1 → Fin 2 := fun _ ↦ 0
  let c₁ : Cell 1 → Fin 2 := fun _ ↦ 1
  let D₀ : Finset (Cell 1) := {0}
  let U₀ : Set (Cell 1 → Fin 2) := fullCylinder c₀ (D₀ : Set (Cell 1))
  let U₁ : Set (Cell 1 → Fin 2) := fullCylinder c₁ (D₀ : Set (Cell 1))
  have hU₀_open : IsOpen U₀ := isOpen_fullCylinder c₀ D₀
  have hU₁_open : IsOpen U₁ := isOpen_fullCylinder c₁ D₀
  have hU₀_ne : U₀.Nonempty := nonempty_fullCylinder c₀ _
  have hU₁_ne : U₁.Nonempty := nonempty_fullCylinder c₁ _
  obtain ⟨t, ⟨y₁, y₂⟩, ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hxy⟩, hy₁, hy₂⟩ :=
    hwm (U₀ ×ˢ U₀) (U₀ ×ˢ U₁) (hU₀_open.prod hU₀_open) (hU₀_ne.prod hU₀_ne)
      (hU₀_open.prod hU₁_open) (hU₀_ne.prod hU₁_ne)
  rw [prodMap_iterate_apply, Prod.mk.injEq] at hxy
  have h0mem : (0 : Cell 1) ∈ (D₀ : Set (Cell 1)) := by simp [D₀]
  have hx₁0 : x₁ 0 = 0 := mem_fullCylinder_iff.mp hx₁ 0 h0mem
  have hx₂0 : x₂ 0 = 0 := mem_fullCylinder_iff.mp hx₂ 0 h0mem
  have hy₁0 : y₁ 0 = 0 := mem_fullCylinder_iff.mp hy₁ 0 h0mem
  have hy₂0 : y₂ 0 = 1 := mem_fullCylinder_iff.mp hy₂ 0 h0mem
  have hiter₁ : y₁ 0 = (t : Fin 2) := by
    rw [← hxy.1, firstExampleNUCA_fullMap_iterate_of_zero t x₁ rfl, hx₁0, zero_add]
  have hiter₂ : y₂ 0 = (t : Fin 2) := by
    rw [← hxy.2, firstExampleNUCA_fullMap_iterate_of_zero t x₂ rfl, hx₂0, zero_add]
  have h01 : (0 : Fin 2) = 1 := hy₁0.symm.trans (hiter₁.trans (hiter₂.symm.trans hy₂0))
  exact absurd h01 (by decide)

/-- `firstExampleNUCA.globalMap` is not topologically weakly mixing on `↥Set.univ → Fin 2`. -/
theorem not_isTopologicallyWeaklyMixing_firstExample :
    ¬ Dynamics.IsTopologicallyWeaklyMixing firstExampleNUCA.globalMap :=
  mt (isTopologicallyWeaklyMixing_iff_of_homeomorph
    firstExampleNUCA.semiconj_fullDomainConfigEquiv).mp
    not_isTopologicallyWeaklyMixing_firstExampleFull

/-- `firstExampleNUCA.fullMap` is not topologically mixing on `Cell 1 → Fin 2`. -/
theorem not_isTopologicallyMixing_firstExampleFull :
    ¬ Dynamics.IsTopologicallyMixing firstExampleNUCA.fullMap :=
  fun hmix ↦ not_isTotallyTransitive_firstExampleFull hmix.isTotallyTransitive

/-- `firstExampleNUCA.globalMap` is not topologically mixing on `↥Set.univ → Fin 2`. -/
theorem not_isTopologicallyMixing_firstExample :
    ¬ Dynamics.IsTopologicallyMixing firstExampleNUCA.globalMap :=
  fun hmix ↦ not_isTotallyTransitive_firstExample hmix.isTotallyTransitive

end DynamicalProperties

end Papers.arxiv_2605_22762
