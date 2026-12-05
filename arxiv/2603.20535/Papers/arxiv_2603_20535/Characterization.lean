module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Beerbower, Jennifer Elder, Pamela
   E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, Molly Oldham, "Lehmer Parking
   Functions and Their Outcomes", arXiv:2603.20535, https://arxiv.org/abs/2603.20535. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20535.LehmerParking
public import Mathlib.Data.Fintype.Perm

/-!
# Characterization of Lehmer Parking Function Outcomes

This module formalizes Section 2 (`\label{def:arm_leg_drawing}`, and the
associated examples and boundary classifications) of Melissa Beerbower, Jennifer Elder, Pamela E.
Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, and Molly Oldham, *Lehmer Parking Functions
and Their Outcomes* (`arXiv:2603.20535v1`,
`Final_Article_August_2025.tex`).

In zero-indexed coordinates on `Fin n` (`i : Fin n` represents car or spot `i.1 + 1 ∈ {1, …, n}`),
the condition that an entry `(i, π_i)` lies at or above the antidiagonal (`π_i ≥ n - i + 1`)
becomes `i.rev ≤ π i`, and avoiding the arm-leg crossing pattern `n - j + 1 < n - i + 1 ≤ π_j < π_i`
becomes `∀ i j : Fin n, i < j → ¬ (i.rev ≤ π j ∧ π j < π i)`.

## Main declarations

- **Arm-leg diagrams and geometric disjointness**:
  `Papers.arxiv_2603_20535.antidiagonal`, `Papers.arxiv_2603_20535.card_antidiagonal`,
  `Papers.arxiv_2603_20535.IsAtOrAboveAntidiagonal`, `Papers.arxiv_2603_20535.armSegment`,
  `Papers.arxiv_2603_20535.legSegment`, `Papers.arxiv_2603_20535.AreArmsAndLegsDisjoint`,
  `Papers.arxiv_2603_20535.HasNonIntersectingArmLeg`,
  `Papers.arxiv_2603_20535.hasNonIntersectingArmLeg_iff_rev`,
  `Papers.arxiv_2603_20535.hasNonIntersectingArmLeg_iff_arms_legs_disjoint`,
  `Papers.arxiv_2603_20535.NonIntersectingArmLegPerm`.
- **Outcome characterization and equivalence**:
  `Papers.arxiv_2603_20535.hasNonIntersectingArmLeg_of_isLehmerOutcome`,
  `Papers.arxiv_2603_20535.isLehmerOutcome_of_hasNonIntersectingArmLeg`,
  `Papers.arxiv_2603_20535.isLehmerOutcome_iff_hasNonIntersectingArmLeg`,
  `Papers.arxiv_2603_20535.isLehmerOutcome_iff_arms_legs_disjoint`,
  `Papers.arxiv_2603_20535.isLehmerOutcome_iff_rev`,
  `Papers.arxiv_2603_20535.mem_lehmerOutcomes_iff_hasNonIntersectingArmLeg`,
  `Papers.arxiv_2603_20535.lehmerOutcomes_eq_filter`,
  `Papers.arxiv_2603_20535.lehmerOutcomesEquivNonIntersectingArmLeg`,
  `Papers.arxiv_2603_20535.card_lehmerOutcomes_eq_card_nonIntersectingArmLegPerm`.
- **Boundary classifications and concrete witnesses**:
  `Papers.arxiv_2603_20535.lehmerOutcomes_eq_univ_of_le_two`,
  `Papers.arxiv_2603_20535.lehmerOutcomes_ssubset_univ`,
  `Papers.arxiv_2603_20535.lehmerOutcomes_eq_univ_iff`,
  `Papers.arxiv_2603_20535.perm132Fin3`,
  `Papers.arxiv_2603_20535.not_isLehmerOutcome_perm132Fin3`,
  `Papers.arxiv_2603_20535.perm341526Fin6`,
  `Papers.arxiv_2603_20535.isLehmerOutcome_perm341526Fin6`,
  `Papers.arxiv_2603_20535.perm341625Fin6`,
  `Papers.arxiv_2603_20535.mem_armSegment_inter_legSegment_perm341625Fin6`,
  `Papers.arxiv_2603_20535.not_isLehmerOutcome_perm341625Fin6`.

## Source correspondence

Anchored to Section 2 of `Final_Article_August_2025.tex`
(`arXiv:2603.20535v1`):

- Section 2 (`132` non-example): `perm132Fin3`,
  `not_hasNonIntersectingArmLeg_perm132Fin3`, `not_isLehmerOutcome_perm132Fin3`,
  `lehmerOutcomes_eq_univ_of_le_two`, `lehmerOutcomes_ssubset_univ`, `lehmerOutcomes_eq_univ_iff`.
- `\label{def:arm_leg_drawing}`: `antidiagonal`, `IsAtOrAboveAntidiagonal`, `armSegment`,
  `legSegment`, `AreArmsAndLegsDisjoint`, `HasNonIntersectingArmLeg`,
  `hasNonIntersectingArmLeg_iff_arms_legs_disjoint`, `hasNonIntersectingArmLeg_iff_rev`,
  `NonIntersectingArmLegPerm`.
- `\label{perm:running_ex_1}` (and Figure 5): `perm341526Fin6`,
  `hasNonIntersectingArmLeg_perm341526Fin6`, `isLehmerOutcome_perm341526Fin6`, `perm341625Fin6`,
  `mem_armSegment_inter_legSegment_perm341625Fin6`, `not_hasNonIntersectingArmLeg_perm341625Fin6`,
  `not_isLehmerOutcome_perm341625Fin6`.
- `\label{prop:forward1}`: `hasNonIntersectingArmLeg_of_isLehmerOutcome`.
- `\label{prop:backwards1}`: `isLehmerOutcome_of_hasNonIntersectingArmLeg`.
- `\label{thm: characterization of inversion table outcomes}`:
  `isLehmerOutcome_iff_hasNonIntersectingArmLeg`, `isLehmerOutcome_iff_arms_legs_disjoint`,
  `isLehmerOutcome_iff_rev`, `mem_lehmerOutcomes_iff_hasNonIntersectingArmLeg`,
  `lehmerOutcomes_eq_filter`, `instDecidableIsLehmerOutcome`,
  `lehmerOutcomesEquivNonIntersectingArmLeg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20535

/-! ### Arm-leg diagrams and non-intersecting condition -/

section ArmLegDiagram

/-- The antidiagonal of the `n × n` grid `Fin n × Fin n`, consisting of points `(i, i.rev)`
(corresponding to `x + y = n + 1` in 1-indexed coordinates). -/
@[expose]
def antidiagonal (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 = p.1.rev

/-- Definitional unfolding of `antidiagonal`. -/
theorem antidiagonal_def (n : ℕ) :
    antidiagonal n = Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 = p.1.rev := by
  rfl

/-- Membership characterization for `antidiagonal`. -/
@[simp, grind =]
theorem mem_antidiagonal {n : ℕ} {p : Fin n × Fin n} :
    p ∈ antidiagonal n ↔ p.2 = p.1.rev := by
  simp only [antidiagonal_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The antidiagonal of the `n × n` grid has cardinality `n`. -/
theorem card_antidiagonal (n : ℕ) : (antidiagonal n).card = n := by
  have hcard : (antidiagonal n).card = (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
        ((mem_antidiagonal.mp hp₁).trans
          ((congrArg Fin.rev h).trans (mem_antidiagonal.mp hp₂).symm)))
      (fun i _ ↦ ⟨(i, i.rev), mem_antidiagonal.mpr rfl, rfl⟩)
  rw [hcard, Finset.card_univ, Fintype.card_fin]

/-- Predicate stating that entry `(i, π i)` of `π` lies at or above the antidiagonal
(`i.rev ≤ π i`). -/
@[expose]
def IsAtOrAboveAntidiagonal {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  i.rev ≤ π i

/-- Definitional unfolding of `IsAtOrAboveAntidiagonal`. -/
theorem isAtOrAboveAntidiagonal_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    IsAtOrAboveAntidiagonal π i = (i.rev ≤ π i) := by
  rfl

/-- Characterization of `IsAtOrAboveAntidiagonal`. -/
theorem isAtOrAboveAntidiagonal_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} :
    IsAtOrAboveAntidiagonal π i ↔ i.rev ≤ π i := by
  rfl

/-- Symmetry of the antidiagonal condition: `i.rev ≤ π i` if and only if `(π i).rev ≤ i`. -/
theorem isAtOrAboveAntidiagonal_iff_rev_le {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} :
    IsAtOrAboveAntidiagonal π i ↔ (π i).rev ≤ i := by
  rw [isAtOrAboveAntidiagonal_iff, ← Fin.rev_le_rev, Fin.rev_rev]

/-- Computable decidability instance for `IsAtOrAboveAntidiagonal`. -/
instance instDecidableIsAtOrAboveAntidiagonal {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    Decidable (IsAtOrAboveAntidiagonal π i) :=
  decidable_of_iff (i.rev ≤ π i) isAtOrAboveAntidiagonal_iff.symm

/-- The horizontal *arm* segment of entry `(j, π j)` on the grid `Fin n × Fin n`, consisting of
points `((π j).rev..j) × {π j}` connecting the antidiagonal point `((π j).rev, π j)` to `(j, π j)`
(empty when `(j, π j)` lies strictly below the antidiagonal). -/
@[expose]
def armSegment {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 = π j ∧ (π j).rev ≤ p.1 ∧ p.1 ≤ j

/-- Definitional unfolding of `armSegment`. -/
theorem armSegment_def {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    armSegment π j =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 = π j ∧ (π j).rev ≤ p.1 ∧ p.1 ≤ j := by
  rfl

/-- Membership characterization for `armSegment`. -/
@[simp, grind =]
theorem mem_armSegment {n : ℕ} {π : Equiv.Perm (Fin n)} {j : Fin n} {p : Fin n × Fin n} :
    p ∈ armSegment π j ↔ p.2 = π j ∧ (π j).rev ≤ p.1 ∧ p.1 ≤ j := by
  simp only [armSegment_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `armSegment π j` is nonempty if and only if `(j, π j)` lies at or above the antidiagonal. -/
theorem nonempty_armSegment_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    (armSegment π j).Nonempty ↔ IsAtOrAboveAntidiagonal π j := by
  rw [isAtOrAboveAntidiagonal_iff_rev_le]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨_, h1, h2⟩ := mem_armSegment.mp hp
    exact h1.trans h2
  · intro h
    exact ⟨(j, π j), mem_armSegment.mpr ⟨rfl, h, le_rfl⟩⟩

/-- Distinct indices have disjoint arm segments because they lie at distinct heights
`π j₁ ≠ π j₂`. -/
theorem disjoint_armSegment_of_ne {n : ℕ} (π : Equiv.Perm (Fin n)) {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) : Disjoint (armSegment π j₁) (armSegment π j₂) := by
  refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
  have hpi : π j₁ = π j₂ := (mem_armSegment.mp h1).1.symm.trans (mem_armSegment.mp h2).1
  exact hne (π.injective hpi)

/-- The vertical *leg* segment of entry `(i, π i)` on the grid `Fin n × Fin n`, consisting of
points `{i} × (i.rev..π i)` connecting the antidiagonal point `(i, i.rev)` to `(i, π i)`
(empty when `(i, π i)` lies strictly below the antidiagonal). -/
@[expose]
def legSegment {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = i ∧ i.rev ≤ p.2 ∧ p.2 ≤ π i

/-- Definitional unfolding of `legSegment`. -/
theorem legSegment_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    legSegment π i =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = i ∧ i.rev ≤ p.2 ∧ p.2 ≤ π i := by
  rfl

/-- Membership characterization for `legSegment`. -/
@[simp, grind =]
theorem mem_legSegment {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} {p : Fin n × Fin n} :
    p ∈ legSegment π i ↔ p.1 = i ∧ i.rev ≤ p.2 ∧ p.2 ≤ π i := by
  simp only [legSegment_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `legSegment π i` is nonempty if and only if `(i, π i)` lies at or above the antidiagonal. -/
theorem nonempty_legSegment_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (legSegment π i).Nonempty ↔ IsAtOrAboveAntidiagonal π i := by
  rw [isAtOrAboveAntidiagonal_iff]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨_, h1, h2⟩ := mem_legSegment.mp hp
    exact h1.trans h2
  · intro h
    exact ⟨(i, π i), mem_legSegment.mpr ⟨rfl, h, le_rfl⟩⟩

/-- Distinct indices have disjoint leg segments because they lie in distinct columns `i₁ ≠ i₂`. -/
theorem disjoint_legSegment_of_ne {n : ℕ} (π : Equiv.Perm (Fin n)) {i₁ i₂ : Fin n}
    (hne : i₁ ≠ i₂) : Disjoint (legSegment π i₁) (legSegment π i₂) := by
  refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
  have hi : i₁ = i₂ := (mem_legSegment.mp h1).1.symm.trans (mem_legSegment.mp h2).1
  exact hne hi

/-- The arm and leg segments of a single peak `(i, π i)` meet precisely at `(i, π i)` when
`IsAtOrAboveAntidiagonal π i`. -/
theorem mem_armSegment_inter_legSegment_self {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n)
    (p : Fin n × Fin n) :
    p ∈ armSegment π i ∩ legSegment π i ↔ IsAtOrAboveAntidiagonal π i ∧ p = (i, π i) := by
  rw [Finset.mem_inter, mem_armSegment, mem_legSegment, isAtOrAboveAntidiagonal_iff]
  constructor
  · rintro ⟨⟨hp2, _, _⟩, ⟨hp1, hrev, hle⟩⟩
    exact ⟨hrev.trans hle, Prod.ext hp1 hp2⟩
  · rintro ⟨hrev, rfl⟩
    have hrev' : (π i).rev ≤ i := by rwa [← Fin.rev_le_rev, Fin.rev_rev]
    exact ⟨⟨rfl, hrev', le_rfl⟩, ⟨rfl, hrev, le_rfl⟩⟩

/-- Geometric formulation of non-intersecting arm-leg diagrams: no arm segment of an entry
`(j, π j)` intersects the leg segment of a distinct entry `(i, π i)`. -/
@[expose]
def AreArmsAndLegsDisjoint {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≠ j → Disjoint (armSegment π j) (legSegment π i)

/-- Definitional unfolding of `AreArmsAndLegsDisjoint`. -/
theorem areArmsAndLegsDisjoint_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AreArmsAndLegsDisjoint π =
      ∀ i j : Fin n, i ≠ j → Disjoint (armSegment π j) (legSegment π i) := by
  rfl

/-- Characterization of `AreArmsAndLegsDisjoint`. -/
theorem areArmsAndLegsDisjoint_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    AreArmsAndLegsDisjoint π ↔
      ∀ i j : Fin n, i ≠ j → Disjoint (armSegment π j) (legSegment π i) := by
  rfl

/-- Computable decidability instance for `AreArmsAndLegsDisjoint`. -/
instance instDecidableAreArmsAndLegsDisjoint {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (AreArmsAndLegsDisjoint π) :=
  decidable_of_iff
    (∀ i j : Fin n, i ≠ j → Disjoint (armSegment π j) (legSegment π i))
    areArmsAndLegsDisjoint_iff.symm

/-- Predicate stating that `π : Equiv.Perm (Fin n)` has a non-intersecting arm-leg diagram,
expressed via pattern avoidance: there are no `i < j` with `i.rev ≤ π j < π i` (in 1-indexed
notation, `n - j + 1 < n - i + 1 ≤ π_j < π_i`). -/
@[expose]
def HasNonIntersectingArmLeg {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → ¬ (i.rev ≤ π j ∧ π j < π i)

/-- Definitional unfolding of `HasNonIntersectingArmLeg`. -/
theorem hasNonIntersectingArmLeg_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    HasNonIntersectingArmLeg π = ∀ i j : Fin n, i < j → ¬ (i.rev ≤ π j ∧ π j < π i) := by
  rfl

/-- Characterization of `HasNonIntersectingArmLeg`. -/
theorem hasNonIntersectingArmLeg_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    HasNonIntersectingArmLeg π ↔ ∀ i j : Fin n, i < j → ¬ (i.rev ≤ π j ∧ π j < π i) := by
  rfl

/-- Computable decidability instance for `HasNonIntersectingArmLeg`. -/
instance instDecidableHasNonIntersectingArmLeg {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (HasNonIntersectingArmLeg π) :=
  decidable_of_iff
    (∀ i j : Fin n, i < j → ¬ (i.rev ≤ π j ∧ π j < π i))
    hasNonIntersectingArmLeg_iff.symm

/-- Explicit four-term inequality form matching `n - j + 1 < n - i + 1 ≤ π_j < π_i`:
`HasNonIntersectingArmLeg π` holds iff no `i, j : Fin n` satisfy `j.rev < i.rev ≤ π j < π i`. -/
theorem hasNonIntersectingArmLeg_iff_rev {n : ℕ} (π : Equiv.Perm (Fin n)) :
    HasNonIntersectingArmLeg π ↔
      ∀ i j : Fin n, ¬ (j.rev < i.rev ∧ i.rev ≤ π j ∧ π j < π i) := by
  rw [hasNonIntersectingArmLeg_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Fin.rev_lt_rev]
  tauto

/-- Equivalence between pattern-avoidance form `HasNonIntersectingArmLeg` and geometric disjointness
of distinct arm and leg segments `AreArmsAndLegsDisjoint`. -/
theorem hasNonIntersectingArmLeg_iff_arms_legs_disjoint {n : ℕ} (π : Equiv.Perm (Fin n)) :
    HasNonIntersectingArmLeg π ↔ AreArmsAndLegsDisjoint π := by
  rw [hasNonIntersectingArmLeg_iff, areArmsAndLegsDisjoint_iff]
  constructor
  · intro h i j hne
    refine Finset.disjoint_left.mpr fun p hpArm hpLeg ↦ ?_
    obtain ⟨hp2, _, hpj⟩ := mem_armSegment.mp hpArm
    obtain ⟨hp1, hirev, hpi⟩ := mem_legSegment.mp hpLeg
    have hij : i < j := lt_of_le_of_ne (hp1 ▸ hpj) hne
    have hlt : π j < π i :=
      lt_of_le_of_ne (hp2 ▸ hpi) fun heq ↦ hne (π.injective heq).symm
    exact h i j hij ⟨hp2 ▸ hirev, hlt⟩
  · intro h i j hij ⟨hirev, hplt⟩
    have hdisj := h i j hij.ne
    have hpArm : (i, π j) ∈ armSegment π j := by
      rw [mem_armSegment]
      refine ⟨rfl, ?_, hij.le⟩
      rwa [← Fin.rev_le_rev, Fin.rev_rev]
    have hpLeg : (i, π j) ∈ legSegment π i :=
      mem_legSegment.mpr ⟨rfl, hirev, hplt.le⟩
    exact Finset.disjoint_left.mp hdisj hpArm hpLeg

/-- Permutations of `Fin n` with non-intersecting arm-leg diagrams. -/
abbrev NonIntersectingArmLegPerm (n : ℕ) : Type :=
  {π : Equiv.Perm (Fin n) // HasNonIntersectingArmLeg π}

end ArmLegDiagram

/-! ### Main characterization of Lehmer parking function outcomes -/

section Characterization

/-- Every outcome of a Lehmer parking function has a non-intersecting arm-leg diagram. -/
theorem hasNonIntersectingArmLeg_of_isLehmerOutcome {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : IsLehmerOutcome π) : HasNonIntersectingArmLeg π := by
  obtain ⟨x, hx, rfl⟩ := isLehmerOutcome_iff.mp h
  rw [hasNonIntersectingArmLeg_iff]
  intro i j hij ⟨hirev, hplt⟩
  have hrev : (Combinatorics.parkingOrder x
      (isParkingFunction_of_isLehmerParkingFunction hx) j).rev ≤ i := by
    rwa [← Fin.rev_le_rev, Fin.rev_rev]
  have hxi : x (Combinatorics.parkingOrder x
      (isParkingFunction_of_isLehmerParkingFunction hx) j) ≤ i :=
    (hx _).trans hrev
  have hlt := Combinatorics.parkingOrder_lt_of_between x
    (isParkingFunction_of_isLehmerParkingFunction hx) hxi hij
  exact not_lt_of_gt hplt hlt

/-- Every permutation with a non-intersecting arm-leg diagram is the outcome of a Lehmer parking
function, explicitly realized by `x k = min (π.symm k) k.rev`. -/
theorem isLehmerOutcome_of_hasNonIntersectingArmLeg {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : HasNonIntersectingArmLeg π) : IsLehmerOutcome π := by
  let x : Fin n → Fin n := fun k ↦ min (π.symm k) k.rev
  have hx : IsLehmerParkingFunction x := fun k ↦ min_le_right (π.symm k) k.rev
  refine isLehmerOutcome_iff.mpr ⟨x, hx, ?_⟩
  rw [Combinatorics.parkingOrder_eq_iff_symm]
  refine ⟨fun k ↦ min_le_left (π.symm k) k.rev, fun k t hxt hts ↦ ?_⟩
  have hkrev : k.rev ≤ t := by
    rcases min_le_iff.mp hxt with hle | hle
    · exact absurd hts (not_lt_of_ge hle)
    · exact hle
  have htrev : t.rev ≤ π (π.symm k) := by
    rw [π.apply_symm_apply, ← Fin.rev_le_rev, Fin.rev_rev]
    exact hkrev
  have hnot := (hasNonIntersectingArmLeg_iff.mp h) t (π.symm k) hts
  have hle : π t ≤ k := by
    by_contra hgt
    have hlt : π (π.symm k) < π t := by
      rw [π.apply_symm_apply]
      exact lt_of_not_ge hgt
    exact hnot ⟨htrev, hlt⟩
  exact lt_of_le_of_ne hle fun heq ↦
    hts.ne (π.injective (heq.trans (π.apply_symm_apply k).symm))

/-- **Characterization of Lehmer parking function outcomes**: a permutation `π : Equiv.Perm (Fin n)`
is the outcome of a Lehmer parking function if and only if its arm-leg diagram is
non-intersecting. -/
theorem isLehmerOutcome_iff_hasNonIntersectingArmLeg {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsLehmerOutcome π ↔ HasNonIntersectingArmLeg π :=
  ⟨hasNonIntersectingArmLeg_of_isLehmerOutcome, isLehmerOutcome_of_hasNonIntersectingArmLeg⟩

/-- Geometric formulation of the outcome characterization: `π` is a Lehmer outcome if and only if
arms and legs of distinct entries in its arm-leg diagram are disjoint. -/
theorem isLehmerOutcome_iff_arms_legs_disjoint {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsLehmerOutcome π ↔ AreArmsAndLegsDisjoint π :=
  (isLehmerOutcome_iff_hasNonIntersectingArmLeg π).trans
    (hasNonIntersectingArmLeg_iff_arms_legs_disjoint π)

/-- Pattern-avoidance form of the outcome characterization matching
`n - j + 1 < n - i + 1 ≤ π_j < π_i`: `π` is a Lehmer outcome if and only if no `i, j : Fin n`
satisfy `j.rev < i.rev ∧ i.rev ≤ π j ∧ π j < π i`. -/
theorem isLehmerOutcome_iff_rev {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsLehmerOutcome π ↔ ∀ i j : Fin n, ¬ (j.rev < i.rev ∧ i.rev ≤ π j ∧ π j < π i) :=
  (isLehmerOutcome_iff_hasNonIntersectingArmLeg π).trans (hasNonIntersectingArmLeg_iff_rev π)

/-- Membership in `lehmerOutcomes n` characterized by `HasNonIntersectingArmLeg`. -/
theorem mem_lehmerOutcomes_iff_hasNonIntersectingArmLeg {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∈ lehmerOutcomes n ↔ HasNonIntersectingArmLeg π :=
  mem_lehmerOutcomes.trans (isLehmerOutcome_iff_hasNonIntersectingArmLeg π)

/-- Explicit filter representation of `lehmerOutcomes n` by `HasNonIntersectingArmLeg`. -/
theorem lehmerOutcomes_eq_filter (n : ℕ) :
    lehmerOutcomes n = Finset.univ.filter HasNonIntersectingArmLeg := by
  ext π
  rw [mem_lehmerOutcomes_iff_hasNonIntersectingArmLeg, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Computable decidability instance for `IsLehmerOutcome` via `HasNonIntersectingArmLeg`. -/
instance instDecidableIsLehmerOutcome {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (IsLehmerOutcome π) :=
  decidable_of_iff (HasNonIntersectingArmLeg π)
    (isLehmerOutcome_iff_hasNonIntersectingArmLeg π).symm

/-- Canonical bijection between length-`n` Lehmer parking function outcomes and permutations with
non-intersecting arm-leg diagrams. -/
noncomputable def lehmerOutcomesEquivNonIntersectingArmLeg (n : ℕ) :
    {π : Equiv.Perm (Fin n) // π ∈ lehmerOutcomes n} ≃ NonIntersectingArmLegPerm n :=
  Equiv.subtypeEquivRight fun π ↦ mem_lehmerOutcomes_iff_hasNonIntersectingArmLeg π

/-- Underlying permutation of the forward image under
`lehmerOutcomesEquivNonIntersectingArmLeg`. -/
@[simp, grind =]
theorem lehmerOutcomesEquivNonIntersectingArmLeg_apply_coe {n : ℕ}
    (π : {π : Equiv.Perm (Fin n) // π ∈ lehmerOutcomes n}) :
    ((lehmerOutcomesEquivNonIntersectingArmLeg n π : NonIntersectingArmLegPerm n) :
      Equiv.Perm (Fin n)) = π.1 := by
  rfl

/-- Underlying permutation of the inverse image under
`lehmerOutcomesEquivNonIntersectingArmLeg`. -/
@[simp, grind =]
theorem lehmerOutcomesEquivNonIntersectingArmLeg_symm_apply_coe {n : ℕ}
    (π : NonIntersectingArmLegPerm n) :
    ((lehmerOutcomesEquivNonIntersectingArmLeg n).symm π : Equiv.Perm (Fin n)) = π.1 := by
  rfl

/-- The cardinality of `lehmerOutcomes n` equals `Fintype.card (NonIntersectingArmLegPerm n)`. -/
theorem card_lehmerOutcomes_eq_card_nonIntersectingArmLegPerm (n : ℕ) :
    (lehmerOutcomes n).card = Fintype.card (NonIntersectingArmLegPerm n) := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (lehmerOutcomesEquivNonIntersectingArmLeg n)

end Characterization

/-! ### Boundary classifications and concrete witnesses -/

section BoundaryAndWitnesses

/-- For `n ≤ 2`, every permutation of `Fin n` is a Lehmer parking function outcome. -/
theorem lehmerOutcomes_eq_univ_of_le_two {n : ℕ} (hn : n ≤ 2) :
    lehmerOutcomes n = Finset.univ := by
  rw [lehmerOutcomes_eq_filter, Finset.filter_eq_self]
  intro π _ i j hij ⟨hirev, hplt⟩
  have hpi_le : (π i : ℕ) < n := (π i).isLt
  have hi_lt : i.1 < j.1 := hij
  have hj_lt : j.1 < n := j.isLt
  have hirev_val : i.rev.1 = n - (i.1 + 1) := Fin.val_rev i
  have h1 : i.rev.1 ≤ (π j : ℕ) := hirev
  have h2 : (π j : ℕ) < (π i : ℕ) := hplt
  omega

/-- For `n ≥ 3`, `lehmerOutcomes n` is a strict subset of `Equiv.Perm (Fin n)`. -/
theorem lehmerOutcomes_ssubset_univ {n : ℕ} (hn : 3 ≤ n) :
    lehmerOutcomes n ⊂ Finset.univ := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
  let i : Fin n := ⟨n - 2, by omega⟩
  let j : Fin n := ⟨n - 1, by omega⟩
  let π : Equiv.Perm (Fin n) := Equiv.swap i j
  have hmem : π ∈ Finset.univ := Finset.mem_univ π
  rw [← heq, mem_lehmerOutcomes_iff_hasNonIntersectingArmLeg] at hmem
  have hij : i < j := by
    change i.1 < j.1
    dsimp only [i, j]
    omega
  have hrev : i.rev ≤ π j := by
    rw [Fin.le_def, Fin.val_rev]
    dsimp only [π, i, j]
    rw [Equiv.swap_apply_right]
    dsimp only [i]
    omega
  have hplt : π j < π i := by
    dsimp only [π]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact hij
  exact hmem i j hij ⟨hrev, hplt⟩

/-- Every permutation of `Fin n` is a Lehmer parking function outcome if and only if `n ≤ 2`. -/
theorem lehmerOutcomes_eq_univ_iff {n : ℕ} :
    lehmerOutcomes n = Finset.univ ↔ n ≤ 2 := by
  constructor
  · intro heq
    by_contra hgt
    exact (lehmerOutcomes_ssubset_univ (Nat.lt_of_not_ge hgt)).ne heq
  · exact lehmerOutcomes_eq_univ_of_le_two

/-- The permutation `132` on `Fin 3` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1`). -/
@[expose]
def perm132Fin3 : Equiv.Perm (Fin 3) where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv := by decide
  right_inv := by decide

/-- Pointwise evaluation of `perm132Fin3`. -/
@[simp, grind =]
theorem perm132Fin3_apply (i : Fin 3) : perm132Fin3 i = (![0, 2, 1] : Fin 3 → Fin 3) i := by
  rfl

/-- The permutation `132` fails the non-intersecting arm-leg condition. -/
theorem not_hasNonIntersectingArmLeg_perm132Fin3 :
    ¬ HasNonIntersectingArmLeg perm132Fin3 := by
  decide

/-- The permutation `132` is not the outcome of any Lehmer parking function. -/
theorem not_isLehmerOutcome_perm132Fin3 : ¬ IsLehmerOutcome perm132Fin3 := by
  rw [isLehmerOutcome_iff_hasNonIntersectingArmLeg]
  exact not_hasNonIntersectingArmLeg_perm132Fin3

/-- The permutation `341526` on `Fin 6` (`0 ↦ 2, 1 ↦ 3, 2 ↦ 0, 3 ↦ 4, 4 ↦ 1, 5 ↦ 5`). -/
@[expose]
def perm341526Fin6 : Equiv.Perm (Fin 6) where
  toFun := ![2, 3, 0, 4, 1, 5]
  invFun := ![2, 4, 0, 1, 3, 5]
  left_inv := by decide
  right_inv := by decide

/-- Pointwise evaluation of `perm341526Fin6`. -/
@[simp, grind =]
theorem perm341526Fin6_apply (i : Fin 6) :
    perm341526Fin6 i = (![2, 3, 0, 4, 1, 5] : Fin 6 → Fin 6) i := by
  rfl

/-- The permutation `341526` has a non-intersecting arm-leg diagram. -/
theorem hasNonIntersectingArmLeg_perm341526Fin6 :
    HasNonIntersectingArmLeg perm341526Fin6 := by
  decide

/-- The permutation `341526` is a Lehmer parking function outcome. -/
theorem isLehmerOutcome_perm341526Fin6 : IsLehmerOutcome perm341526Fin6 := by
  rw [isLehmerOutcome_iff_hasNonIntersectingArmLeg]
  exact hasNonIntersectingArmLeg_perm341526Fin6

/-- The permutation `341625` on `Fin 6` (`0 ↦ 2, 1 ↦ 3, 2 ↦ 0, 3 ↦ 5, 4 ↦ 1, 5 ↦ 4`). -/
@[expose]
def perm341625Fin6 : Equiv.Perm (Fin 6) where
  toFun := ![2, 3, 0, 5, 1, 4]
  invFun := ![2, 4, 0, 1, 5, 3]
  left_inv := by decide
  right_inv := by decide

/-- Pointwise evaluation of `perm341625Fin6`. -/
@[simp, grind =]
theorem perm341625Fin6_apply (i : Fin 6) :
    perm341625Fin6 i = (![2, 3, 0, 5, 1, 4] : Fin 6 → Fin 6) i := by
  rfl

/-- In `341625`, the arm of `(5, 4)` (1-indexed `(6, 5)`) and the leg of `(3, 5)` (1-indexed
`(4, 6)`) intersect at `(3, 4)` (1-indexed `(4, 5)`). -/
theorem mem_armSegment_inter_legSegment_perm341625Fin6 :
    ((3 : Fin 6), (4 : Fin 6)) ∈ armSegment perm341625Fin6 5 ∩ legSegment perm341625Fin6 3 := by
  decide

/-- The permutation `341625` fails the non-intersecting arm-leg condition. -/
theorem not_hasNonIntersectingArmLeg_perm341625Fin6 :
    ¬ HasNonIntersectingArmLeg perm341625Fin6 := by
  decide

/-- The permutation `341625` is not a Lehmer parking function outcome. -/
theorem not_isLehmerOutcome_perm341625Fin6 : ¬ IsLehmerOutcome perm341625Fin6 := by
  rw [isLehmerOutcome_iff_hasNonIntersectingArmLeg]
  exact not_hasNonIntersectingArmLeg_perm341625Fin6

end BoundaryAndWitnesses

end Papers.arxiv_2603_20535
