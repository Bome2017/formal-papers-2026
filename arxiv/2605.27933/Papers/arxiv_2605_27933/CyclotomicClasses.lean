module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Somphong Jitman and Panthakan Boonsuriyatham,
"Good Integers: (T,k)-Subclasses and Applications to Galois Duality in Coding Theory",
arXiv:2605.27933 (v1), https://arxiv.org/abs/2605.27933. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.Exponent
public import Papers.arxiv_2605_27933.GoodIntegers

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# `q ^ k`-Cyclotomic Classes on Finite Abelian Groups

For a finite additive commutative group `G`, natural numbers `q` and `k`, and an element `g : G`,
the `q ^ k`-cyclotomic class `S_{q^k}(g)` consists of all scalar multiples `(q ^ (k * j)) • g` for
`j ≥ 0`. When `q` is coprime to the order (or exponent) of `G`, these classes partition `G`, each
class `S_{q^k}(g)` has cardinality `ord_d(q ^ k)` where `d = addOrderOf g`, and stability under the
involution/permutation action `x ↦ -((q ^ T) • x)` (`type T`) is characterized entirely by
membership of `addOrderOf g` in `G_{(T, k)}(q, 1)`. All results are proved under standard Lean
axioms.

## Main declarations

* `cyclotomicClass`, `cyclotomicClasses`: the `q ^ k`-cyclotomic class `S_{q^k}(g)` of `g : G` and
  the finite family of all `q ^ k`-cyclotomic classes in `G`.
* `negPowSmulClass`: the class-level action `Q ↦ { -((q ^ T) • x) | x ∈ Q }` (`-q^T Q`).
* `IsTypeTCyclotomicClass`, `IsTypeTPrimeCyclotomicClass`, `IsTypeTClass`,
  `typeTCyclotomicClasses`, `typeTPrimeCyclotomicClasses`: type `T` and type `T'` predicates and
  finite collections of classes.
* `card_cyclotomicClass`, `card_cyclotomicClass_of_coprime_exponent`,
  `card_cyclotomicClass_of_coprime_addOrderOf`: cardinality `|S_{q^k}(g)| = ord_d(q ^ k)`.
* `isTypeTCyclotomicClass_iff_addOrderOf_mem_tkGoodIntegers`,
  `isTypeTCyclotomicClass_iff_of_addOrderOf_eq`,
  `isTypeTClass_iff_forall_addOrderOf_mem_tkGoodIntegers`: characterization of type `T` via
  `addOrderOf g ∈ G_{(T, k)}(q, 1)`.
* `isTypeTCyclotomicClass_iff_forall_oddMultMod`, `isTypeTCyclotomicClass_iff_sub_self`:
  `C_k(T)` propagation and `k - T` reflection symmetry of type `T`.
* `orderElemCount`, `card_typeTCyclotomicClasses`, `card_typeTPrimeCyclotomicClasses`,
  `card_typeTCyclotomicClasses_zmod`, `card_typeTPrimeCyclotomicClasses_zmod`: divisor-sum
  enumeration of type `T` and type `T'` `q ^ k`-cyclotomic classes on finite abelian groups and on
  `ZMod n`.

## Source correspondence

Formalizes Section 4 of Somphong Jitman and Panthakan Boonsuriyatham, *Good Integers:
`(T,k)`-Subclasses and Applications to Galois Duality in Coding Theory*, `arXiv:2605.27933v1`:
* `\label{sec4}`, `\label{lem:cosetsize}`: `cyclotomicClass`, `cyclotomicClasses`,
  `card_cyclotomicClass`, `coprime_exponent_of_coprime_card`, `coprime_card_iff_coprime_exponent`.
* `\label{ex:z35-q3k4}`, `\label{T-35}`: `z35CyclotomicReps`, `cyclotomicClasses_zmod_35_eq`,
  `card_cyclotomicClasses_zmod_35`, `z35_typeT_reps_table`.
* `\label{thm:abelian-type}` and Example 4:
  `isTypeTCyclotomicClass_iff_addOrderOf_mem_tkGoodIntegers`,
  `isTypeTCyclotomicClass_iff_of_addOrderOf_eq`, `z35_addOrderOf_reps`, `z35_divisors_tkGood`.
* `\label{thm:CkT-propagation}`, `\label{cor:type-k-minus-T}`:
  `isTypeTCyclotomicClass_iff_forall_oddMultMod`, `isTypeTCyclotomicClass_iff_sub_self`.
* `\label{prop:type-count}`, `\eqref{eq:typeT-count}`, `\eqref{eq:typeTp-count}`:
  `orderElemCount`, `orderElemCount_eq_totient_of_isAddCyclic`, `orderElemCount_zmod`,
  `orderOf_dvd_orderElemCount`, `card_typeTCyclotomicClasses`, `card_typeTPrimeCyclotomicClasses`,
  `card_typeTCyclotomicClasses_zmod`, `card_typeTPrimeCyclotomicClasses_zmod`.
* `\label{ex:enumeration-35}`: `zmod_35_70_140_280_typeT_counts`,
  `zmod_35_70_typeTPrime_counts`, `zmod_140_280_typeTPrime_counts`.

## Formalization Notes

In `arXiv:2605.27933v1`, the second table of `\label{ex:enumeration-35}` records the type `T'`
counts `\mathfrak{N}_{T'}(G, 3^4)` for `T = 0, 1, 2, 3` on `\mathbb{Z}_{140}` and `\mathbb{Z}_{280}`
as `(38, 28, 30, 28)` and `(78, 68, 70, 68)`. Because `3 ^ 4 = 81 ≡ 1 (mod 40)` has multiplicative
order `1` modulo every divisor of `40` and multiplicative order `3` modulo every multiple of `7`
dividing `280`, the total numbers of `81`-cyclotomic classes in `\mathbb{Z}_{140}` and
`\mathbb{Z}_{280}` are `20 + 120 / 3 = 60` and `40 + 240 / 3 = 120` (rather than `40` and `80`).
Subtracting the valid type `T` counts `(2, 12, 10, 12)` gives `(58, 48, 50, 48)` for
`\mathbb{Z}_{140}` and `(118, 108, 110, 108)` for `\mathbb{Z}_{280}`
(`zmod_140_280_typeTPrime_counts`).
-/

public section

namespace Papers.arxiv_2605_27933

/-! ### Cyclotomic classes, class actions, and basic API -/

/-- The `q ^ k`-cyclotomic class `S_{q^k}(g) = { (q ^ (k * j)) • g | j ≥ 0 }` of `g` in a finite
additive commutative group `G`. -/
def cyclotomicClass {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k : ℕ) (g : G) : Finset G :=
  (Finset.range (Fintype.card G + 1)).image (fun j ↦ (q ^ (k * j)) • g)

theorem cyclotomicClass_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k : ℕ) (g : G) :
    cyclotomicClass q k g =
      (Finset.range (Fintype.card G + 1)).image (fun j ↦ (q ^ (k * j)) • g) := by
  rfl

private lemma pow_mul_succ_nsmul {G : Type*} [AddCommMonoid G] (q k j : ℕ) (g : G) :
    (q ^ (k * (j + 1))) • g = (q ^ k) • ((q ^ (k * j)) • g) := by
  rw [Nat.mul_succ, pow_add, mul_comm (q ^ (k * j)) (q ^ k), mul_nsmul']

private lemma pow_mul_add_eq_of_eq {G : Type*} [AddCommMonoid G] {q k a b : ℕ} {g : G}
    (hab : (q ^ (k * a)) • g = (q ^ (k * b)) • g) (r : ℕ) :
    (q ^ (k * (a + r))) • g = (q ^ (k * (b + r))) • g := by
  induction r with
  | zero => simpa using hab
  | succ r ih => rw [← add_assoc, pow_mul_succ_nsmul, ih, ← pow_mul_succ_nsmul, add_assoc]

/-- An element `x : G` belongs to `cyclotomicClass q k g` if and only if `x = (q ^ (k * j)) • g`
for some `j : ℕ`. -/
@[simp, grind =] theorem mem_cyclotomicClass_iff {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k : ℕ} {g x : G} :
    x ∈ cyclotomicClass q k g ↔ ∃ j : ℕ, (q ^ (k * j)) • g = x := by
  rw [cyclotomicClass_def, Finset.mem_image]
  refine ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩, ?_⟩
  rintro ⟨j, rfl⟩
  have hcard : Fintype.card G < Fintype.card (Fin (Fintype.card G + 1)) := by simp
  obtain ⟨i₁, i₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card G + 1) ↦ (q ^ (k * i.1)) • g)
      hcard
  obtain ⟨a, b, hab_lt, hb_le, hab_eq⟩ :
      ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card G ∧ (q ^ (k * a)) • g = (q ^ (k * b)) • g := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨i₁.1, i₂.1, hlt, Nat.lt_succ_iff.mp i₂.2, heq⟩
    · exact ⟨i₂.1, i₁.1, hgt, Nat.lt_succ_iff.mp i₁.2, heq.symm⟩
  induction j using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < Fintype.card G + 1
    · exact ⟨m, Finset.mem_range.mpr hm, rfl⟩
    · obtain ⟨u, hu, hmu⟩ := ih (a + (m - b)) (by omega)
      refine ⟨u, hu, hmu.trans ?_⟩
      have hshift := pow_mul_add_eq_of_eq hab_eq (m - b)
      rwa [show b + (m - b) = m by omega] at hshift

/-- Every element belongs to its own `q ^ k`-cyclotomic class. -/
theorem self_mem_cyclotomicClass {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k : ℕ) (g : G) : g ∈ cyclotomicClass q k g :=
  mem_cyclotomicClass_iff.mpr ⟨0, by simp⟩

/-- Every `q ^ k`-cyclotomic class is nonempty. -/
theorem cyclotomicClass_nonempty {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k : ℕ) (g : G) : (cyclotomicClass q k g).Nonempty :=
  ⟨g, self_mem_cyclotomicClass q k g⟩

/-- Every scalar multiple `(q ^ (k * j)) • g` belongs to `cyclotomicClass q k g`. -/
theorem pow_mul_nsmul_mem_cyclotomicClass {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k j : ℕ) (g : G) : (q ^ (k * j)) • g ∈ cyclotomicClass q k g :=
  mem_cyclotomicClass_iff.mpr ⟨j, rfl⟩

/-- The `q ^ k`-cyclotomic class of `0` is the singleton `{0}`. -/
@[simp] theorem cyclotomicClass_zero {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k : ℕ) : cyclotomicClass q k (0 : G) = {0} := by
  ext x
  simp [eq_comm]

/-- Additive group homomorphisms commute with `cyclotomicClass`. -/
theorem image_addMonoidHom_cyclotomicClass {G H : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H] (φ : G →+ H) (q k : ℕ) (g : G) :
    (cyclotomicClass q k g).image φ = cyclotomicClass q k (φ g) := by
  ext y
  simp only [Finset.mem_image, mem_cyclotomicClass_iff]
  refine ⟨fun ⟨x, ⟨j, hj⟩, hy⟩ ↦ ⟨j, by rw [← map_nsmul, hj, hy]⟩, ?_⟩
  rintro ⟨j, rfl⟩
  exact ⟨(q ^ (k * j)) • g, ⟨j, rfl⟩, map_nsmul φ _ _⟩

/-- If `x ∈ cyclotomicClass q k g`, then `cyclotomicClass q k x ⊆ cyclotomicClass q k g`. -/
theorem cyclotomicClass_subset_of_mem {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q k : ℕ} {g x : G} (hx : x ∈ cyclotomicClass q k g) :
    cyclotomicClass q k x ⊆ cyclotomicClass q k g := by
  obtain ⟨j₀, rfl⟩ := mem_cyclotomicClass_iff.mp hx
  intro y hy
  obtain ⟨j₁, rfl⟩ := mem_cyclotomicClass_iff.mp hy
  refine mem_cyclotomicClass_iff.mpr ⟨j₁ + j₀, ?_⟩
  rw [mul_add, pow_add, mul_nsmul']

/-- The finite set of all `q ^ k`-cyclotomic classes of `G`. -/
def cyclotomicClasses (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k : ℕ) : Finset (Finset G) :=
  Finset.univ.image (cyclotomicClass q k)

theorem cyclotomicClasses_def (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k : ℕ) : cyclotomicClasses G q k = Finset.univ.image (cyclotomicClass q k) := by
  rfl

@[simp, grind =] theorem mem_cyclotomicClasses_iff {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k : ℕ} {Q : Finset G} :
    Q ∈ cyclotomicClasses G q k ↔ ∃ g : G, cyclotomicClass q k g = Q := by
  simp [cyclotomicClasses_def]

/-- `cyclotomicClass q k g` belongs to `cyclotomicClasses G q k` for every `g : G`. -/
theorem cyclotomicClass_mem_cyclotomicClasses {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (q k : ℕ) (g : G) : cyclotomicClass q k g ∈ cyclotomicClasses G q k :=
  mem_cyclotomicClasses_iff.mpr ⟨g, rfl⟩

/-- Every `Q ∈ cyclotomicClasses G q k` is nonempty. -/
theorem nonempty_of_mem_cyclotomicClasses {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q k : ℕ} {Q : Finset G} (hQ : Q ∈ cyclotomicClasses G q k) : Q.Nonempty := by
  obtain ⟨g, rfl⟩ := mem_cyclotomicClasses_iff.mp hQ
  exact cyclotomicClass_nonempty q k g

/-- The union of all `q ^ k`-cyclotomic classes of `G` is `Finset.univ`. -/
theorem biUnion_cyclotomicClasses (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k : ℕ) : (cyclotomicClasses G q k).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, mem_cyclotomicClasses_iff, id_eq, Finset.mem_univ, iff_true]
  exact ⟨cyclotomicClass q k x, ⟨x, rfl⟩, self_mem_cyclotomicClass q k x⟩

/-- Every `Q ∈ cyclotomicClasses G q k` is closed under `x ↦ (q ^ k) • x`. -/
theorem pow_nsmul_mem_of_mem_cyclotomicClasses {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k : ℕ} {Q : Finset G} (hQ : Q ∈ cyclotomicClasses G q k) {x : G}
    (hx : x ∈ Q) : (q ^ k) • x ∈ Q := by
  obtain ⟨g, rfl⟩ := mem_cyclotomicClasses_iff.mp hQ
  obtain ⟨j, rfl⟩ := mem_cyclotomicClass_iff.mp hx
  rw [← pow_mul_succ_nsmul]
  exact pow_mul_nsmul_mem_cyclotomicClass q k (j + 1) g

/-- The image `-q ^ T Q = { -((q ^ T) • x) | x ∈ Q }` of a subset `Q : Finset G`. -/
def negPowSmulClass {G : Type*} [AddCommGroup G] [DecidableEq G] (q T : ℕ)
    (Q : Finset G) : Finset G :=
  Q.image (fun x ↦ -((q ^ T) • x))

theorem negPowSmulClass_def {G : Type*} [AddCommGroup G] [DecidableEq G] (q T : ℕ)
    (Q : Finset G) : negPowSmulClass q T Q = Q.image (fun x ↦ -((q ^ T) • x)) := by
  rfl

@[simp, grind =] theorem mem_negPowSmulClass_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q T : ℕ} {Q : Finset G} {y : G} :
    y ∈ negPowSmulClass q T Q ↔ ∃ x ∈ Q, -((q ^ T) • x) = y := by
  simp [negPowSmulClass_def]

/-- Action of `negPowSmulClass q T` on `cyclotomicClass q k g`:
`-q^T S_{q^k}(g) = S_{q^k}(-q^T g)`. -/
@[simp] theorem negPowSmulClass_cyclotomicClass {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (q k T : ℕ) (g : G) :
    negPowSmulClass q T (cyclotomicClass q k g) = cyclotomicClass q k (-((q ^ T) • g)) := by
  let φ : G →+ G :=
    { toFun := fun x ↦ -((q ^ T) • x)
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [nsmul_add, neg_add] }
  simpa [negPowSmulClass_def, φ] using image_addMonoidHom_cyclotomicClass φ q k g

/-- `negPowSmulClass q T` maps `cyclotomicClasses G q k` into itself. -/
theorem negPowSmulClass_mem_cyclotomicClasses {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k T : ℕ} {Q : Finset G} (hQ : Q ∈ cyclotomicClasses G q k) :
    negPowSmulClass q T Q ∈ cyclotomicClasses G q k := by
  obtain ⟨g, rfl⟩ := mem_cyclotomicClasses_iff.mp hQ
  rw [negPowSmulClass_cyclotomicClass]
  exact cyclotomicClass_mem_cyclotomicClasses q k _

/-- On `ZMod n`, `negPowSmulClass q T Q` coincides with
`Q.image (fun x ↦ -((q : ZMod n) ^ T * x))`. -/
theorem negPowSmulClass_zmod_eq_image_mul {n : ℕ} (q T : ℕ) (Q : Finset (ZMod n)) :
    negPowSmulClass q T Q = Q.image (fun x : ZMod n ↦ -((q : ZMod n) ^ T * x)) := by
  rw [negPowSmulClass_def]
  refine Finset.image_congr fun x _ ↦ ?_
  rw [nsmul_eq_mul, Nat.cast_pow]

/-- `S_{q^k}(g)` is of type `T` when `S_{q^k}(g) = S_{q^k}(-((q ^ T) • g))`. -/
def IsTypeTCyclotomicClass {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k T : ℕ) (g : G) : Prop :=
  cyclotomicClass q k g = cyclotomicClass q k (-((q ^ T) • g))

theorem isTypeTCyclotomicClass_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k T : ℕ) (g : G) :
    IsTypeTCyclotomicClass q k T g =
      (cyclotomicClass q k g = cyclotomicClass q k (-((q ^ T) • g))) := by
  rfl

@[simp, grind =] theorem isTypeTCyclotomicClass_iff {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k T : ℕ} {g : G} :
    IsTypeTCyclotomicClass q k T g ↔
      cyclotomicClass q k g = cyclotomicClass q k (-((q ^ T) • g)) := by
  rfl

instance instDecidableIsTypeTCyclotomicClass {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (q k T : ℕ) (g : G) : Decidable (IsTypeTCyclotomicClass q k T g) :=
  inferInstanceAs (Decidable (cyclotomicClass q k g = cyclotomicClass q k (-((q ^ T) • g))))

/-- `S_{q^k}(g)` is of type `T'` when it is not of type `T`. -/
def IsTypeTPrimeCyclotomicClass {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k T : ℕ) (g : G) : Prop :=
  ¬ IsTypeTCyclotomicClass q k T g

theorem isTypeTPrimeCyclotomicClass_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k T : ℕ) (g : G) :
    IsTypeTPrimeCyclotomicClass q k T g = ¬ IsTypeTCyclotomicClass q k T g := by
  rfl

@[simp, grind =] theorem isTypeTPrimeCyclotomicClass_iff {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k T : ℕ} {g : G} :
    IsTypeTPrimeCyclotomicClass q k T g ↔ ¬ IsTypeTCyclotomicClass q k T g := by
  rfl

instance instDecidableIsTypeTPrimeCyclotomicClass {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (q k T : ℕ) (g : G) : Decidable (IsTypeTPrimeCyclotomicClass q k T g) :=
  inferInstanceAs (Decidable (¬ IsTypeTCyclotomicClass q k T g))

/-- Class-level stability predicate `Q = -q ^ T Q`. -/
def IsTypeTClass {G : Type*} [AddCommGroup G] [DecidableEq G] (q T : ℕ) (Q : Finset G) : Prop :=
  Q = negPowSmulClass q T Q

theorem isTypeTClass_def {G : Type*} [AddCommGroup G] [DecidableEq G] (q T : ℕ)
    (Q : Finset G) : IsTypeTClass q T Q = (Q = negPowSmulClass q T Q) := by
  rfl

@[simp, grind =] theorem isTypeTClass_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q T : ℕ} {Q : Finset G} :
    IsTypeTClass q T Q ↔ Q = negPowSmulClass q T Q := by
  rfl

instance instDecidableIsTypeTClass {G : Type*} [AddCommGroup G] [DecidableEq G]
    (q T : ℕ) (Q : Finset G) : Decidable (IsTypeTClass q T Q) :=
  inferInstanceAs (Decidable (Q = negPowSmulClass q T Q))

/-- `cyclotomicClass q k g` satisfies `IsTypeTClass q T` iff `IsTypeTCyclotomicClass q k T g`. -/
theorem isTypeTClass_cyclotomicClass_iff {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (q k T : ℕ) (g : G) :
    IsTypeTClass q T (cyclotomicClass q k g) ↔ IsTypeTCyclotomicClass q k T g := by
  rw [isTypeTClass_iff, negPowSmulClass_cyclotomicClass, isTypeTCyclotomicClass_iff]

/-- The finite set of `q ^ k`-cyclotomic classes of `G` of type `T`. -/
def typeTCyclotomicClasses (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k T : ℕ) : Finset (Finset G) :=
  (cyclotomicClasses G q k).filter (IsTypeTClass q T)

theorem typeTCyclotomicClasses_def (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k T : ℕ) :
    typeTCyclotomicClasses G q k T = (cyclotomicClasses G q k).filter (IsTypeTClass q T) := by
  rfl

@[simp, grind =] theorem mem_typeTCyclotomicClasses_iff {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k T : ℕ} {Q : Finset G} :
    Q ∈ typeTCyclotomicClasses G q k T ↔ Q ∈ cyclotomicClasses G q k ∧ IsTypeTClass q T Q := by
  rw [typeTCyclotomicClasses_def, Finset.mem_filter]

/-- The finite set of `q ^ k`-cyclotomic classes of `G` of type `T'`. -/
def typeTPrimeCyclotomicClasses (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k T : ℕ) : Finset (Finset G) :=
  (cyclotomicClasses G q k).filter (fun Q ↦ ¬ IsTypeTClass q T Q)

theorem typeTPrimeCyclotomicClasses_def (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (q k T : ℕ) :
    typeTPrimeCyclotomicClasses G q k T =
      (cyclotomicClasses G q k).filter (fun Q ↦ ¬ IsTypeTClass q T Q) := by
  rfl

@[simp, grind =] theorem mem_typeTPrimeCyclotomicClasses_iff {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {q k T : ℕ} {Q : Finset G} :
    Q ∈ typeTPrimeCyclotomicClasses G q k T ↔
      Q ∈ cyclotomicClasses G q k ∧ ¬ IsTypeTClass q T Q := by
  rw [typeTPrimeCyclotomicClasses_def, Finset.mem_filter]

/-- Type `T` and type `T'` classes partition `cyclotomicClasses G q k`. -/
theorem card_typeTCyclotomicClasses_add_card_typeTPrimeCyclotomicClasses
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (q k T : ℕ) :
    (typeTCyclotomicClasses G q k T).card + (typeTPrimeCyclotomicClasses G q k T).card =
      (cyclotomicClasses G q k).card := by
  rw [typeTCyclotomicClasses_def, typeTPrimeCyclotomicClasses_def]
  exact Finset.card_filter_add_card_filter_not (IsTypeTClass q T)

/-! ### Cardinality, equivalence-class structure, and coprimality -/

/-- If `|G|` is coprime to `q`, then the exponent of `G` is also coprime to `q`. -/
theorem coprime_exponent_of_coprime_card {G : Type*} [AddGroup G] [Fintype G] {q : ℕ}
    (hcop : Nat.Coprime (Fintype.card G) q) : Nat.Coprime (AddMonoid.exponent G) q :=
  hcop.coprime_dvd_left AddGroup.exponent_dvd_card

/-- For a finite additive group `G`, `q` is coprime to `|G|` if and only if `q` is coprime to
`AddMonoid.exponent G`. -/
theorem coprime_card_iff_coprime_exponent {G : Type*} [AddGroup G] [Fintype G] {q : ℕ} :
    Nat.Coprime q (Fintype.card G) ↔ Nat.Coprime q (AddMonoid.exponent G) := by
  refine ⟨fun h ↦ h.coprime_dvd_right AddGroup.exponent_dvd_card, fun h ↦ ?_⟩
  rw [Nat.Coprime]
  by_contra hne
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hpq : p ∣ q := hp_dvd.trans (Nat.gcd_dvd_left q (Fintype.card G))
  have hpG : p ∣ Fintype.card G := hp_dvd.trans (Nat.gcd_dvd_right q (Fintype.card G))
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card p hpG
  have hp_exp : p ∣ AddMonoid.exponent G := hg ▸ AddMonoid.addOrder_dvd_exponent g
  exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpq hp_exp)

private lemma zsmul_eq_zsmul_iff_intCast_eq_zmod {G : Type*} [AddCommGroup G] (g : G) (a b : ℤ) :
    a • g = b • g ↔ (a : ZMod (addOrderOf g)) = (b : ZMod (addOrderOf g)) := by
  rw [← addOrderOf_dvd_sub_iff_zsmul_eq_zsmul, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]

private lemma nsmul_eq_nsmul_iff_natCast_eq_zmod {G : Type*} [AddCommGroup G] (g : G) (a b : ℕ) :
    a • g = b • g ↔ (a : ZMod (addOrderOf g)) = (b : ZMod (addOrderOf g)) := by
  rw [← natCast_zsmul, ← natCast_zsmul, zsmul_eq_zsmul_iff_intCast_eq_zmod, Int.cast_natCast,
    Int.cast_natCast]

private lemma orderOf_pow_natCast_zmod_pos {d q : ℕ} (hd : 0 < d) (hcop : Nat.Coprime q d)
    (k : ℕ) : 0 < orderOf ((q ^ k : ℕ) : ZMod d) := by
  have : NeZero d := ⟨hd.ne'⟩
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime q hcop ^ k
  have hu : (u : ZMod d) = ((q ^ k : ℕ) : ZMod d) := by simp [u]
  rw [← hu, orderOf_units]
  exact (isOfFinOrder_of_finite _).orderOf_pos

/-- When `q` is coprime to `addOrderOf g`, `cyclotomicClass q k g` equals the image of
`Finset.range (orderOf ((q ^ k : ℕ) : ZMod (addOrderOf g)))`. -/
theorem cyclotomicClass_eq_image_range_orderOf {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q : ℕ} (k : ℕ) {g : G} (hcop : Nat.Coprime q (addOrderOf g)) :
    cyclotomicClass q k g =
      (Finset.range (orderOf ((q ^ k : ℕ) : ZMod (addOrderOf g)))).image
        (fun j ↦ (q ^ (k * j)) • g) := by
  set d := addOrderOf g
  set m := orderOf ((q ^ k : ℕ) : ZMod d)
  have hd_pos : 0 < d := (isOfFinAddOrder_of_finite _).addOrderOf_pos
  have hm_pos : 0 < m := orderOf_pow_natCast_zmod_pos hd_pos hcop k
  ext x
  simp only [mem_cyclotomicClass_iff, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
  rintro ⟨j, rfl⟩
  refine ⟨j % m, Nat.mod_lt j hm_pos, ?_⟩
  rw [nsmul_eq_nsmul_iff_natCast_eq_zmod]
  calc
    ((q ^ (k * (j % m)) : ℕ) : ZMod d) = ((q ^ k : ℕ) : ZMod d) ^ (j % m) := by
      push_cast; rw [pow_mul]
    _ = ((q ^ k : ℕ) : ZMod d) ^ j := pow_mod_orderOf ((q ^ k : ℕ) : ZMod d) j
    _ = ((q ^ (k * j) : ℕ) : ZMod d) := by push_cast; rw [pow_mul]

/-- Cardinality of `S_{q^k}(g)` when `q` is coprime to `addOrderOf g`:
`|S_{q^k}(g)| = ord_d(q ^ k)` where `d = addOrderOf g`. -/
theorem card_cyclotomicClass_of_coprime_addOrderOf {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q : ℕ} (k : ℕ) {g : G} (hcop : Nat.Coprime q (addOrderOf g)) :
    (cyclotomicClass q k g).card = orderOf ((q ^ k : ℕ) : ZMod (addOrderOf g)) := by
  rw [cyclotomicClass_eq_image_range_orderOf k hcop, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  rw [nsmul_eq_nsmul_iff_natCast_eq_zmod] at hij
  have hpow :
      ((q ^ k : ℕ) : ZMod (addOrderOf g)) ^ i = ((q ^ k : ℕ) : ZMod (addOrderOf g)) ^ j := by
    calc
      ((q ^ k : ℕ) : ZMod (addOrderOf g)) ^ i = ((q ^ (k * i) : ℕ) : ZMod (addOrderOf g)) := by
        push_cast; rw [pow_mul]
      _ = ((q ^ (k * j) : ℕ) : ZMod (addOrderOf g)) := hij
      _ = ((q ^ k : ℕ) : ZMod (addOrderOf g)) ^ j := by push_cast; rw [pow_mul]
  exact pow_injOn_Iio_orderOf hi hj hpow

/-- Cardinality of `S_{q^k}(g)` when `q` is coprime to `AddMonoid.exponent G`. -/
theorem card_cyclotomicClass_of_coprime_exponent {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q : ℕ} (k : ℕ) (hcop : Nat.Coprime q (AddMonoid.exponent G)) (g : G) :
    (cyclotomicClass q k g).card = orderOf ((q ^ k : ℕ) : ZMod (addOrderOf g)) :=
  card_cyclotomicClass_of_coprime_addOrderOf k
    (hcop.coprime_dvd_right (AddMonoid.addOrder_dvd_exponent g))

/-- Cardinality of `S_{q^k}(g)` when `q` is coprime to `|G|`:
`|S_{q^k}(g)| = ord_d(q ^ k)` where `d = addOrderOf g`. -/
theorem card_cyclotomicClass {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q : ℕ} (k : ℕ) (hcop : Nat.Coprime q (Fintype.card G)) (g : G) :
    (cyclotomicClass q k g).card = orderOf ((q ^ k : ℕ) : ZMod (addOrderOf g)) :=
  card_cyclotomicClass_of_coprime_exponent k
    (hcop.coprime_dvd_right AddGroup.exponent_dvd_card) g

/-- Every element of `S_{q^k}(g)` has the same additive order as `g` when
`gcd(q, addOrderOf g) = 1`. -/
theorem addOrderOf_eq_of_mem_cyclotomicClass {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k : ℕ} {g x : G} (hcop : Nat.Coprime q (addOrderOf g))
    (hx : x ∈ cyclotomicClass q k g) : addOrderOf x = addOrderOf g := by
  obtain ⟨j, rfl⟩ := mem_cyclotomicClass_iff.mp hx
  exact (hcop.pow_left (k * j)).symm.addOrderOf_nsmul

/-- When `gcd(q, addOrderOf g) = 1`, `x ∈ S_{q^k}(g)` implies `S_{q^k}(x) = S_{q^k}(g)`. -/
theorem cyclotomicClass_eq_of_mem {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q k : ℕ} {g x : G} (hcop : Nat.Coprime q (addOrderOf g))
    (hx : x ∈ cyclotomicClass q k g) : cyclotomicClass q k x = cyclotomicClass q k g := by
  refine Finset.Subset.antisymm (cyclotomicClass_subset_of_mem hx) ?_
  obtain ⟨j, rfl⟩ := mem_cyclotomicClass_iff.mp hx
  set d := addOrderOf g
  set m := orderOf ((q ^ k : ℕ) : ZMod d)
  have hd_pos : 0 < d := (isOfFinAddOrder_of_finite _).addOrderOf_pos
  have hm_pos : 0 < m := orderOf_pow_natCast_zmod_pos hd_pos hcop k
  have hsub : m * (j + 1) - j + j = m * (j + 1) :=
    Nat.sub_add_cancel (by nlinarith)
  have hg_mem : g ∈ cyclotomicClass q k ((q ^ (k * j)) • g) := by
    refine mem_cyclotomicClass_iff.mpr ⟨m * (j + 1) - j, ?_⟩
    rw [← mul_nsmul', ← pow_add, ← mul_add, hsub]
    conv_rhs => rw [← one_nsmul g]
    rw [nsmul_eq_nsmul_iff_natCast_eq_zmod]
    have hpow : ((q ^ k : ℕ) : ZMod d) ^ m = 1 := pow_orderOf_eq_one _
    calc
      ((q ^ (k * (m * (j + 1))) : ℕ) : ZMod d) = (((q ^ k : ℕ) : ZMod d) ^ m) ^ (j + 1) := by
        push_cast; rw [← pow_mul, ← pow_mul, ← mul_assoc]
      _ = ((1 : ℕ) : ZMod d) := by rw [hpow, one_pow, Nat.cast_one]
  exact cyclotomicClass_subset_of_mem hg_mem

/-- When `gcd(q, addOrderOf g) = 1`, `S_{q^k}(x) = S_{q^k}(g)` iff `x ∈ S_{q^k}(g)`. -/
theorem cyclotomicClass_eq_iff_mem {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q k : ℕ} {g x : G} (hcop : Nat.Coprime q (addOrderOf g)) :
    cyclotomicClass q k x = cyclotomicClass q k g ↔ x ∈ cyclotomicClass q k g :=
  ⟨fun h ↦ h ▸ self_mem_cyclotomicClass q k x, cyclotomicClass_eq_of_mem hcop⟩

/-- When `gcd(q, AddMonoid.exponent G) = 1`, distinct `q ^ k`-cyclotomic classes are disjoint. -/
theorem pairwiseDisjoint_cyclotomicClasses {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q : ℕ} (k : ℕ) (hcop : Nat.Coprime q (AddMonoid.exponent G)) :
    (cyclotomicClasses G q k : Set (Finset G)).PairwiseDisjoint id := by
  rintro Q₁ hQ₁ Q₂ hQ₂ hne
  rw [Finset.mem_coe, mem_cyclotomicClasses_iff] at hQ₁ hQ₂
  obtain ⟨g₁, rfl⟩ := hQ₁
  obtain ⟨g₂, rfl⟩ := hQ₂
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  have hc₁ := hcop.coprime_dvd_right (AddMonoid.addOrder_dvd_exponent g₁)
  have hc₂ := hcop.coprime_dvd_right (AddMonoid.addOrder_dvd_exponent g₂)
  exact (cyclotomicClass_eq_of_mem hc₁ hx₁).symm.trans (cyclotomicClass_eq_of_mem hc₂ hx₂)

/-- Scalar multiplication by `m` coprime to `AddMonoid.exponent G` is bijective on `G`. -/
theorem nsmul_bijective_of_coprime_exponent {G : Type*} [AddCommGroup G] [Finite G] {m : ℕ}
    (hcop : Nat.Coprime m (AddMonoid.exponent G)) : Function.Bijective (fun x : G ↦ m • x) := by
  refine Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_
  have hsub : m • (x - y) = 0 := by rw [nsmul_sub, sub_eq_zero, hxy]
  have hdvd : addOrderOf (x - y) ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub
  have hc : Nat.Coprime m (addOrderOf (x - y)) :=
    hcop.coprime_dvd_right (AddMonoid.addOrder_dvd_exponent (x - y))
  have hord : addOrderOf (x - y) ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl
  exact sub_eq_zero.mp (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp hord)

/-- When `gcd(q, AddMonoid.exponent G) = 1`, `x ↦ (q ^ k) • x` maps every
`Q ∈ cyclotomicClasses G q k` bijectively onto itself. -/
theorem image_pow_nsmul_eq_self_of_mem_cyclotomicClasses {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k : ℕ} (hcop : Nat.Coprime q (AddMonoid.exponent G)) {Q : Finset G}
    (hQ : Q ∈ cyclotomicClasses G q k) : Q.image (fun x ↦ (q ^ k) • x) = Q := by
  have hsub : Q.image (fun x ↦ (q ^ k) • x) ⊆ Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact pow_nsmul_mem_of_mem_cyclotomicClasses hQ hx
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective Q
    (nsmul_bijective_of_coprime_exponent (hcop.pow_left k)).1]

/-- When `gcd(q, AddMonoid.exponent G) = 1`, `negPowSmulClass q T` permutes
`cyclotomicClasses G q k`. -/
theorem bijOn_negPowSmulClass_cyclotomicClasses {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q : ℕ} (k T : ℕ) (hcop : Nat.Coprime q (AddMonoid.exponent G)) :
    Set.BijOn (negPowSmulClass q T)
      (cyclotomicClasses G q k : Set (Finset G))
      (cyclotomicClasses G q k : Set (Finset G)) := by
  have hmap : Set.MapsTo (negPowSmulClass q T)
      (cyclotomicClasses G q k : Set (Finset G)) (cyclotomicClasses G q k : Set (Finset G)) :=
    fun Q hQ ↦ negPowSmulClass_mem_cyclotomicClasses hQ
  have hinj_elem : Function.Injective (fun x : G ↦ -((q ^ T) • x)) :=
    neg_injective.comp (nsmul_bijective_of_coprime_exponent (hcop.pow_left T)).1
  have hinj : Set.InjOn (negPowSmulClass q T) (cyclotomicClasses G q k : Set (Finset G)) :=
    fun _ _ _ _ h ↦ Finset.image_injective hinj_elem h
  exact ⟨hmap, hinj, Finset.surjOn_of_injOn_of_card_le _ hmap hinj le_rfl⟩

/-! ### Characterization, `C_k(T)` propagation, and `k - T` reflection symmetry -/

/-- Element-level characterization: when `gcd(q, addOrderOf g) = 1`, `S_{q^k}(g)` is of type `T`
if and only if `addOrderOf g ∈ G_{(T, k)}(q, 1)`. -/
theorem isTypeTCyclotomicClass_iff_of_coprime_addOrderOf {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q : ℕ} (k T : ℕ) {g : G} (hcop : Nat.Coprime q (addOrderOf g)) :
    IsTypeTCyclotomicClass q k T g ↔ addOrderOf g ∈ tkGoodIntegers (q : ℤ) 1 T k := by
  set d := addOrderOf g
  have hd_pos : 0 < d := (isOfFinAddOrder_of_finite _).addOrderOf_pos
  rw [isTypeTCyclotomicClass_iff, mem_tkGoodIntegers_iff]
  constructor
  · intro hEq
    have hg_mem : g ∈ cyclotomicClass q k (-((q ^ T) • g)) :=
      hEq ▸ self_mem_cyclotomicClass q k g
    obtain ⟨j, hj⟩ := mem_cyclotomicClass_iff.mp hg_mem
    have hzero : (q ^ (k * j + T) + 1) • g = 0 := by
      rw [add_nsmul, one_nsmul, pow_add, mul_nsmul']
      rw [smul_neg] at hj
      rw [neg_eq_iff_eq_neg.mp hj, neg_add_cancel]
    have hdvd_nat : d ∣ q ^ (k * j + T) + 1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
    rcases eq_or_ne j 0 with rfl | hj_ne
    · set m := orderOf ((q ^ k : ℕ) : ZMod d)
      have hm_pos : 0 < m := orderOf_pow_natCast_zmod_pos hd_pos hcop k
      refine ⟨hd_pos, m, hm_pos, ?_⟩
      have hz0 : ((q ^ T + 1 : ℕ) : ZMod d) = 0 :=
        (ZMod.natCast_eq_zero_iff (q ^ T + 1) d).mpr (by simpa using hdvd_nat)
      have hzm : ((q ^ (k * m + T) + 1 : ℕ) : ZMod d) = 0 := by
        have hpow : ((q ^ k : ℕ) : ZMod d) ^ m = 1 := pow_orderOf_eq_one _
        calc
          ((q ^ (k * m + T) + 1 : ℕ) : ZMod d) =
              ((q ^ k : ℕ) : ZMod d) ^ m * ((q ^ T : ℕ) : ZMod d) + 1 := by
            push_cast; rw [pow_add, pow_mul]
          _ = ((q ^ T + 1 : ℕ) : ZMod d) := by rw [hpow, one_mul]; push_cast; rfl
          _ = 0 := hz0
      have hdvd_m : d ∣ q ^ (k * m + T) + 1 := (ZMod.natCast_eq_zero_iff _ d).mp hzm
      simpa using Int.natCast_dvd_natCast.mpr hdvd_m
    · refine ⟨hd_pos, j, Nat.pos_of_ne_zero hj_ne, ?_⟩
      simpa using Int.natCast_dvd_natCast.mpr hdvd_nat
  · rintro ⟨_, s, _, hdvd⟩
    have hdvd_nat : d ∣ q ^ (k * s + T) + 1 :=
      Int.natCast_dvd_natCast.mp (by simpa using hdvd)
    have hzero : (q ^ (k * s + T) + 1) • g = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd_nat
    have hg_mem : g ∈ cyclotomicClass q k (-((q ^ T) • g)) := by
      refine mem_cyclotomicClass_iff.mpr ⟨s, ?_⟩
      rw [smul_neg, ← mul_nsmul', ← pow_add]
      rw [add_nsmul, one_nsmul] at hzero
      exact neg_eq_of_add_eq_zero_right hzero
    have hcop_neg : Nat.Coprime q (addOrderOf (-((q ^ T) • g))) := by
      rw [addOrderOf_neg, (hcop.pow_left T).symm.addOrderOf_nsmul]
      exact hcop
    exact cyclotomicClass_eq_of_mem hcop_neg hg_mem

/-- Exponent-coprime characterization of type `T` cyclotomic classes. -/
theorem isTypeTCyclotomicClass_iff_of_coprime_exponent {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q : ℕ} (k T : ℕ) (hcop : Nat.Coprime q (AddMonoid.exponent G)) (g : G) :
    IsTypeTCyclotomicClass q k T g ↔ addOrderOf g ∈ tkGoodIntegers (q : ℤ) 1 T k :=
  isTypeTCyclotomicClass_iff_of_coprime_addOrderOf k T
    (hcop.coprime_dvd_right (AddMonoid.addOrder_dvd_exponent g))

/-- Characterization of type `T` `q ^ k`-cyclotomic classes on a finite abelian group `G` with
`gcd(q, |G|) = 1`: `S_{q^k}(g)` is of type `T` if and only if `addOrderOf g ∈ G_{(T, k)}(q, 1)`. -/
theorem isTypeTCyclotomicClass_iff_addOrderOf_mem_tkGoodIntegers {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {q : ℕ} (k T : ℕ) (hcop : Nat.Coprime q (Fintype.card G)) (g : G) :
    IsTypeTCyclotomicClass q k T g ↔ addOrderOf g ∈ tkGoodIntegers (q : ℤ) 1 T k :=
  isTypeTCyclotomicClass_iff_of_coprime_exponent k T
    (hcop.coprime_dvd_right AddGroup.exponent_dvd_card) g

/-- The type of `S_{q^k}(g)` depends only on `addOrderOf g`. -/
theorem isTypeTCyclotomicClass_iff_of_addOrderOf_eq {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [DecidableEq G₁] [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂] {q : ℕ} (k T : ℕ)
    (hcop₁ : Nat.Coprime q (Fintype.card G₁)) (hcop₂ : Nat.Coprime q (Fintype.card G₂))
    {g₁ : G₁} {g₂ : G₂} (hord : addOrderOf g₁ = addOrderOf g₂) :
    IsTypeTCyclotomicClass q k T g₁ ↔ IsTypeTCyclotomicClass q k T g₂ := by
  rw [isTypeTCyclotomicClass_iff_addOrderOf_mem_tkGoodIntegers k T hcop₁,
    isTypeTCyclotomicClass_iff_addOrderOf_mem_tkGoodIntegers k T hcop₂, hord]

/-- Class-level characterization: for `Q ∈ cyclotomicClasses G q k` and
`gcd(q, AddMonoid.exponent G) = 1`, `Q = -q ^ T Q` if and only if every element of `Q` has additive
order in `G_{(T, k)}(q, 1)`. -/
theorem isTypeTClass_iff_forall_addOrderOf_mem_tkGoodIntegers {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {q k T : ℕ} (hcop : Nat.Coprime q (AddMonoid.exponent G))
    {Q : Finset G} (hQ : Q ∈ cyclotomicClasses G q k) :
    IsTypeTClass q T Q ↔ ∀ x ∈ Q, addOrderOf x ∈ tkGoodIntegers (q : ℤ) 1 T k := by
  obtain ⟨g, rfl⟩ := mem_cyclotomicClasses_iff.mp hQ
  rw [isTypeTClass_cyclotomicClass_iff, isTypeTCyclotomicClass_iff_of_coprime_exponent k T hcop]
  refine ⟨fun hg x hx ↦ ?_, fun hall ↦ hall g (self_mem_cyclotomicClass q k g)⟩
  rwa [addOrderOf_eq_of_mem_cyclotomicClass
    (hcop.coprime_dvd_right (AddMonoid.addOrder_dvd_exponent g)) hx]

/-- Propagation of type `T` across `C_k(T)`: for `T < k` and `gcd(q, |G|) = 1`, `S_{q^k}(g)` is of
type `T` if and only if `S_{q^k}(g)` is of type `ℓ` for every `ℓ ∈ oddMultMod k T`. -/
theorem isTypeTCyclotomicClass_iff_forall_oddMultMod {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k T : ℕ} (hT : T < k) (hcop : Nat.Coprime q (Fintype.card G)) (g : G) :
    IsTypeTCyclotomicClass q k T g ↔ ∀ ℓ ∈ oddMultMod k T, IsTypeTCyclotomicClass q k ℓ g := by
  refine ⟨?_, fun hall ↦ hall T (self_mem_oddMultMod hT)⟩
  intro htype ℓ hℓ
  have hk_pos : 0 < k := by omega
  obtain ⟨i, rfl⟩ := (mem_oddMultMod_iff hk_pos).mp hℓ
  set d := addOrderOf g
  have hd_pos : 0 < d := (isOfFinAddOrder_of_finite _).addOrderOf_pos
  have hcop_g : Nat.Coprime q d :=
    (hcop.coprime_dvd_right AddGroup.exponent_dvd_card).coprime_dvd_right
      (AddMonoid.addOrder_dvd_exponent g)
  have hmem : -((q ^ T) • g) ∈ cyclotomicClass q k g := by
    rw [isTypeTCyclotomicClass_iff.mp htype]
    exact self_mem_cyclotomicClass q k _
  obtain ⟨s, hs⟩ := mem_cyclotomicClass_iff.mp hmem
  have hs_zmod : ((q ^ (k * s) : ℕ) : ZMod d) = -((q ^ T : ℕ) : ZMod d) := by
    have hs_int : ((q ^ (k * s) : ℕ) : ℤ) • g = (-((q ^ T : ℕ) : ℤ)) • g := by
      rw [natCast_zsmul, neg_zsmul, natCast_zsmul]
      exact hs
    simpa using (zsmul_eq_zsmul_iff_intCast_eq_zmod g _ _).mp hs_int
  have hodd_pow :
      (((q ^ k : ℕ) : ZMod d) ^ (s * (2 * i + 1))) = -((q : ZMod d) ^ ((2 * i + 1) * T)) := by
    calc
      (((q ^ k : ℕ) : ZMod d) ^ (s * (2 * i + 1))) =
          (((q ^ (k * s) : ℕ) : ZMod d)) ^ (2 * i + 1) := by
        push_cast; rw [← pow_mul, ← pow_mul, mul_assoc]
      _ = (-((q ^ T : ℕ) : ZMod d)) ^ (2 * i + 1) := by rw [hs_zmod]
      _ = -(((q ^ T : ℕ) : ZMod d) ^ (2 * i + 1)) := Odd.neg_pow ⟨i, rfl⟩ _
      _ = -((q : ZMod d) ^ ((2 * i + 1) * T)) := by push_cast; rw [← pow_mul, mul_comm]
  set r := ((2 * i + 1) * T) / k
  set ℓ := ((2 * i + 1) * T) % k
  set m := orderOf ((q ^ k : ℕ) : ZMod d)
  have hm_pos : 0 < m := orderOf_pow_natCast_zmod_pos hd_pos hcop_g k
  set u := s * (2 * i + 1)
  set e := m * (u + 1) - u
  have heu : e + u = m * (u + 1) := Nat.sub_add_cancel (by nlinarith)
  have hpow_m : ((q ^ k : ℕ) : ZMod d) ^ m = 1 := pow_orderOf_eq_one _
  have hdiv_mod : k * r + ℓ = (2 * i + 1) * T := Nat.div_add_mod ((2 * i + 1) * T) k
  have hz_eq : ((q ^ (k * (e + r)) : ℕ) : ZMod d) * (-((q ^ ℓ : ℕ) : ZMod d)) = 1 := by
    calc
      ((q ^ (k * (e + r)) : ℕ) : ZMod d) * (-((q ^ ℓ : ℕ) : ZMod d)) =
          ((q ^ k : ℕ) : ZMod d) ^ e * (-((q : ZMod d) ^ (k * r + ℓ))) := by
        push_cast; rw [pow_add, pow_mul, pow_add]; ring
      _ = ((q ^ k : ℕ) : ZMod d) ^ e * (((q ^ k : ℕ) : ZMod d) ^ u) := by
        rw [hdiv_mod, ← hodd_pow]
      _ = (((q ^ k : ℕ) : ZMod d) ^ m) ^ (u + 1) := by rw [← pow_add, heu, pow_mul]
      _ = 1 := by rw [hpow_m, one_pow]
  have hg_mem : g ∈ cyclotomicClass q k (-((q ^ ℓ) • g)) := by
    refine mem_cyclotomicClass_iff.mpr ⟨e + r, ?_⟩
    let a_int : ℤ := -((q ^ (k * (e + r)) * q ^ ℓ : ℕ) : ℤ)
    have hz_int : (a_int : ZMod d) = ((1 : ℤ) : ZMod d) := by
      dsimp only [a_int]
      rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Int.cast_one, ← mul_neg]
      exact hz_eq
    have hz_smul := (zsmul_eq_zsmul_iff_intCast_eq_zmod g a_int 1).mpr hz_int
    simp only [a_int, neg_zsmul, natCast_zsmul, one_zsmul] at hz_smul
    rwa [smul_neg, ← mul_nsmul']
  have hcop_neg : Nat.Coprime q (addOrderOf (-((q ^ ℓ) • g))) := by
    rw [addOrderOf_neg, (hcop_g.pow_left ℓ).symm.addOrderOf_nsmul]
    exact hcop_g
  exact isTypeTCyclotomicClass_iff.mpr (cyclotomicClass_eq_of_mem hcop_neg hg_mem)

/-- Reflection symmetry of type `T`: for `T < k` and `gcd(q, |G|) = 1`, `S_{q^k}(g)` is of type `T`
if and only if `S_{q^k}(g)` is of type `k - T`. -/
theorem isTypeTCyclotomicClass_iff_sub_self {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q k T : ℕ} (hT : T < k) (hcop : Nat.Coprime q (Fintype.card G)) (g : G) :
    IsTypeTCyclotomicClass q k T g ↔ IsTypeTCyclotomicClass q k (k - T) g := by
  rcases eq_or_ne T 0 with rfl | hT_ne
  · simp only [Nat.sub_zero, isTypeTCyclotomicClass_iff, pow_zero, one_nsmul]
    have hcop_neg : Nat.Coprime q (addOrderOf (-g)) := by
      rw [addOrderOf_neg]
      exact (hcop.coprime_dvd_right AddGroup.exponent_dvd_card).coprime_dvd_right
        (AddMonoid.addOrder_dvd_exponent g)
    have hmem : -((q ^ k) • g) ∈ cyclotomicClass q k (-g) :=
      mem_cyclotomicClass_iff.mpr ⟨1, by simp⟩
    rw [cyclotomicClass_eq_of_mem hcop_neg hmem]
  · rw [isTypeTCyclotomicClass_iff_forall_oddMultMod hT hcop,
      isTypeTCyclotomicClass_iff_forall_oddMultMod (by omega) hcop, oddMultMod_sub_self hT]

/-! ### Enumeration of type `T` and type `T'` cyclotomic classes -/

/-- Number `\mathcal{N}_G(d)` of elements in `G` of additive order `d`. -/
noncomputable def orderElemCount (G : Type*) [AddCommGroup G] [Fintype G] (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun g : G ↦ addOrderOf g = d)).card

theorem orderElemCount_def (G : Type*) [AddCommGroup G] [Fintype G] (d : ℕ) :
    orderElemCount G d = (Finset.univ.filter (fun g : G ↦ addOrderOf g = d)).card := by
  rfl

/-- In a finite cyclic additive group `G`, `\mathcal{N}_G(d) = φ(d)` for every `d ∣ |G|`. -/
theorem orderElemCount_eq_totient_of_isAddCyclic (G : Type*) [AddCommGroup G] [Fintype G]
    [IsAddCyclic G] {d : ℕ} (hd : d ∣ Fintype.card G) :
    orderElemCount G d = Nat.totient d :=
  IsAddCyclic.card_addOrderOf_eq_totient hd

/-- In `ZMod n` (`n ≠ 0`), `\mathcal{N}_{ZMod n}(d) = φ(d)` for every `d ∣ n`. -/
theorem orderElemCount_zmod {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    orderElemCount (ZMod n) d = Nat.totient d :=
  orderElemCount_eq_totient_of_isAddCyclic (ZMod n) (by rwa [ZMod.card])

private noncomputable def cyclotomicClassesOfOrder (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (q k d : ℕ) : Finset (Finset G) :=
  (Finset.univ.filter (fun g : G ↦ addOrderOf g = d)).image (cyclotomicClass q k)

private lemma cyclotomicClassesOfOrder_subset {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (q k d : ℕ) :
    cyclotomicClassesOfOrder G q k d ⊆ cyclotomicClasses G q k :=
  Finset.image_mono _ (Finset.filter_subset _ _)

private lemma card_cyclotomicClassesOfOrder_mul {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q : ℕ} (k : ℕ) {d : ℕ} (hcop : Nat.Coprime q (AddMonoid.exponent G)) :
    (cyclotomicClassesOfOrder G q k d).card * orderOf ((q ^ k : ℕ) : ZMod d) =
      orderElemCount G d := by
  have hdisj : (cyclotomicClassesOfOrder G q k d : Set (Finset G)).PairwiseDisjoint id :=
    (pairwiseDisjoint_cyclotomicClasses k hcop).subset (cyclotomicClassesOfOrder_subset q k d)
  have hbi :
      (cyclotomicClassesOfOrder G q k d).biUnion id =
        Finset.univ.filter (fun g : G ↦ addOrderOf g = d) := by
    ext x
    simp only [cyclotomicClassesOfOrder, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, id_eq]
    refine ⟨?_, fun hx ↦ ⟨cyclotomicClass q k x, ⟨x, hx, rfl⟩, self_mem_cyclotomicClass q k x⟩⟩
    rintro ⟨_, ⟨g, rfl, rfl⟩, hx⟩
    exact addOrderOf_eq_of_mem_cyclotomicClass
      (hcop.coprime_dvd_right (AddMonoid.addOrder_dvd_exponent g)) hx
  have hcard_each : ∀ Q ∈ cyclotomicClassesOfOrder G q k d,
      (id Q).card = orderOf ((q ^ k : ℕ) : ZMod d) := by
    intro Q hQ
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hQ
    have hg_ord : addOrderOf g = d := (Finset.mem_filter.mp hg).2
    change (cyclotomicClass q k g).card = orderOf ((q ^ k : ℕ) : ZMod d)
    rw [card_cyclotomicClass_of_coprime_exponent k hcop g, hg_ord]
  rw [orderElemCount_def, ← hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_each,
    Finset.sum_const, smul_eq_mul]

/-- When `gcd(q, AddMonoid.exponent G) = 1` and `d ∣ AddMonoid.exponent G`,
`ord_d(q ^ k)` divides `\mathcal{N}_G(d)`. -/
theorem orderOf_dvd_orderElemCount {G : Type*} [AddCommGroup G] [Fintype G] {q : ℕ} (k : ℕ)
    {d : ℕ} (hcop : Nat.Coprime q (AddMonoid.exponent G)) :
    orderOf ((q ^ k : ℕ) : ZMod d) ∣ orderElemCount G d := by
  classical
  exact ⟨(cyclotomicClassesOfOrder G q k d).card,
    (card_cyclotomicClassesOfOrder_mul k hcop).symm.trans (mul_comm _ _)⟩

private lemma card_cyclotomicClassesOfOrder {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q : ℕ} (k : ℕ) {d : ℕ} (hd : d ∈ (AddMonoid.exponent G).divisors)
    (hcop : Nat.Coprime q (AddMonoid.exponent G)) :
    (cyclotomicClassesOfOrder G q k d).card =
      orderElemCount G d / orderOf ((q ^ k : ℕ) : ZMod d) := by
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_dvd : d ∣ AddMonoid.exponent G := Nat.dvd_of_mem_divisors hd
  have hm_pos : 0 < orderOf ((q ^ k : ℕ) : ZMod d) :=
    orderOf_pow_natCast_zmod_pos hd_pos (hcop.coprime_dvd_right hd_dvd) k
  rw [← card_cyclotomicClassesOfOrder_mul (G := G) k hcop, Nat.mul_div_cancel _ hm_pos]

private lemma pairwiseDisjoint_cyclotomicClassesOfOrder {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {q : ℕ} (k : ℕ) (hcop : Nat.Coprime q (AddMonoid.exponent G)) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (cyclotomicClassesOfOrder G q k) := by
  rintro d₁ _ d₂ _ hne
  refine Finset.disjoint_left.mpr fun Q hQ₁ hQ₂ ↦ hne ?_
  obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hQ₁
  obtain ⟨g₂, hg₂, hEq⟩ := Finset.mem_image.mp hQ₂
  have h₁ : addOrderOf g₁ = d₁ := (Finset.mem_filter.mp hg₁).2
  have h₂ : addOrderOf g₂ = d₂ := (Finset.mem_filter.mp hg₂).2
  have hmem : g₁ ∈ cyclotomicClass q k g₂ := hEq ▸ self_mem_cyclotomicClass q k g₁
  have hord := addOrderOf_eq_of_mem_cyclotomicClass
    (hcop.coprime_dvd_right (AddMonoid.addOrder_dvd_exponent g₂)) hmem
  exact h₁.symm.trans (hord.trans h₂)

/-- Divisor-sum formula for the total number of `q ^ k`-cyclotomic classes of `G` when
`gcd(q, AddMonoid.exponent G) = 1`. -/
theorem card_cyclotomicClasses {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q : ℕ} (k : ℕ) (hcop : Nat.Coprime q (AddMonoid.exponent G)) :
    (cyclotomicClasses G q k).card =
      ∑ d ∈ (AddMonoid.exponent G).divisors,
        orderElemCount G d / orderOf ((q ^ k : ℕ) : ZMod d) := by
  have hbi :
      cyclotomicClasses G q k =
        (AddMonoid.exponent G).divisors.biUnion (cyclotomicClassesOfOrder G q k) := by
    ext Q
    simp only [mem_cyclotomicClasses_iff, Finset.mem_biUnion, cyclotomicClassesOfOrder,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨_, _, g, _, hQ⟩ ↦ ⟨g, hQ⟩⟩
    rintro ⟨g, rfl⟩
    refine ⟨addOrderOf g,
      Nat.mem_divisors.mpr
        ⟨AddMonoid.addOrder_dvd_exponent g, AddMonoid.exponent_ne_zero_of_finite⟩,
      g, rfl, rfl⟩
  rw [hbi, Finset.card_biUnion (pairwiseDisjoint_cyclotomicClassesOfOrder k hcop _)]
  exact Finset.sum_congr rfl fun d hd ↦ card_cyclotomicClassesOfOrder k hd hcop

/-- Bounded witness characterization of `d ∈ G_{(T, k)}(a, b)` in `ZMod d` for `0 < d`. -/
theorem mem_tkGoodIntegers_iff_exists_Icc {a b : ℤ} {T k d : ℕ} (hd : 0 < d) :
    d ∈ tkGoodIntegers a b T k ↔
      ∃ s ∈ Finset.Icc 1 (d * d + 1),
        ((a : ZMod d) ^ k) ^ s * (a : ZMod d) ^ T +
          ((b : ZMod d) ^ k) ^ s * (b : ZMod d) ^ T = 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  set x : ZMod d := (a : ZMod d) ^ k
  set y : ZMod d := (b : ZMod d) ^ k
  have hdvd_iff : ∀ s : ℕ,
      (d : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) ↔
        x ^ s * (a : ZMod d) ^ T + y ^ s * (b : ZMod d) ^ T = 0 := by
    intro s
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [pow_add, pow_mul, x, y]
  rw [mem_tkGoodIntegers_iff, and_iff_right hd]
  refine ⟨?_, fun ⟨s, hs, h0⟩ ↦ ⟨s, (Finset.mem_Icc.mp hs).1, (hdvd_iff s).mpr h0⟩⟩
  rintro ⟨s, hs_pos, hdvd⟩
  have hcard : Fintype.card (ZMod d × ZMod d) < Fintype.card (Fin (d * d + 1)) := by
    simp [Fintype.card_prod, ZMod.card]
  obtain ⟨i₁, i₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (d * d + 1) ↦ (x ^ (i.1 + 1), y ^ (i.1 + 1))) hcard
  obtain ⟨u, v, hu_pos, huv, hv_le, hxu, hyu⟩ :
      ∃ u v : ℕ, 0 < u ∧ u < v ∧ v ≤ d * d + 1 ∧ x ^ u = x ^ v ∧ y ^ u = y ^ v := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨i₁.1 + 1, i₂.1 + 1, Nat.succ_pos _, by omega, by omega,
        (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    · exact ⟨i₂.1 + 1, i₁.1 + 1, Nat.succ_pos _, by omega, by omega,
        (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
  suffices ∀ m : ℕ, 0 < m → x ^ m * (a : ZMod d) ^ T + y ^ m * (b : ZMod d) ^ T = 0 →
      ∃ w ∈ Finset.Icc 1 (d * d + 1),
        x ^ w * (a : ZMod d) ^ T + y ^ w * (b : ZMod d) ^ T = 0 from
    this s hs_pos ((hdvd_iff s).mp hdvd)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm_pos hm0
    by_cases hm : m ≤ d * d + 1
    · exact ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm⟩, hm0⟩
    · refine ih (u + (m - v)) (by omega) (by omega) ?_
      have hx_eq : x ^ (u + (m - v)) = x ^ m := by
        rw [pow_add, hxu, ← pow_add, show v + (m - v) = m by omega]
      have hy_eq : y ^ (u + (m - v)) = y ^ m := by
        rw [pow_add, hyu, ← pow_add, show v + (m - v) = m by omega]
      rwa [hx_eq, hy_eq]

instance instDecidableMemTkGoodIntegers (a b : ℤ) (T k d : ℕ) :
    Decidable (d ∈ tkGoodIntegers a b T k) :=
  if hd : 0 < d then
    decidable_of_iff' _ (mem_tkGoodIntegers_iff_exists_Icc hd)
  else
    isFalse fun h ↦ hd (mem_tkGoodIntegers_iff.mp h).1

/-- Enumeration of type `T` `q ^ k`-cyclotomic classes: when `gcd(q, AddMonoid.exponent G) = 1`,
the number of type `T` classes equals
`∑ d ∈ N.divisors with d ∈ G_{(T, k)}(q, 1), \mathcal{N}_G(d) / ord_d(q ^ k)`. -/
theorem card_typeTCyclotomicClasses {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q : ℕ} (k T : ℕ) (hcop : Nat.Coprime q (AddMonoid.exponent G)) :
    (typeTCyclotomicClasses G q k T).card =
      ∑ d ∈ (AddMonoid.exponent G).divisors with d ∈ tkGoodIntegers (q : ℤ) 1 T k,
        orderElemCount G d / orderOf ((q ^ k : ℕ) : ZMod d) := by
  have hbi :
      typeTCyclotomicClasses G q k T =
        ((AddMonoid.exponent G).divisors.filter
          (fun d ↦ d ∈ tkGoodIntegers (q : ℤ) 1 T k)).biUnion
            (cyclotomicClassesOfOrder G q k) := by
    ext Q
    simp only [mem_typeTCyclotomicClasses_iff, mem_cyclotomicClasses_iff, Finset.mem_biUnion,
      Finset.mem_filter, cyclotomicClassesOfOrder, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨g, rfl⟩, hT⟩
      rw [isTypeTClass_cyclotomicClass_iff,
        isTypeTCyclotomicClass_iff_of_coprime_exponent k T hcop] at hT
      exact ⟨addOrderOf g, ⟨Nat.mem_divisors.mpr ⟨AddMonoid.addOrder_dvd_exponent g,
        AddMonoid.exponent_ne_zero_of_finite⟩, hT⟩, g, rfl, rfl⟩
    · rintro ⟨d, ⟨_, hd_good⟩, g, rfl, rfl⟩
      refine ⟨⟨g, rfl⟩, ?_⟩
      rwa [isTypeTClass_cyclotomicClass_iff,
        isTypeTCyclotomicClass_iff_of_coprime_exponent k T hcop]
  rw [hbi, Finset.card_biUnion (pairwiseDisjoint_cyclotomicClassesOfOrder k hcop _)]
  exact Finset.sum_congr rfl fun d hd ↦
    card_cyclotomicClassesOfOrder k (Finset.mem_filter.mp hd).1 hcop

/-- Enumeration of type `T'` `q ^ k`-cyclotomic classes: when `gcd(q, AddMonoid.exponent G) = 1`,
the number of type `T'` classes equals
`∑ d ∈ N.divisors with d ∉ G_{(T, k)}(q, 1), \mathcal{N}_G(d) / ord_d(q ^ k)`. -/
theorem card_typeTPrimeCyclotomicClasses {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q : ℕ} (k T : ℕ) (hcop : Nat.Coprime q (AddMonoid.exponent G)) :
    (typeTPrimeCyclotomicClasses G q k T).card =
      ∑ d ∈ (AddMonoid.exponent G).divisors with d ∉ tkGoodIntegers (q : ℤ) 1 T k,
        orderElemCount G d / orderOf ((q ^ k : ℕ) : ZMod d) := by
  have hbi :
      typeTPrimeCyclotomicClasses G q k T =
        ((AddMonoid.exponent G).divisors.filter
          (fun d ↦ d ∉ tkGoodIntegers (q : ℤ) 1 T k)).biUnion
            (cyclotomicClassesOfOrder G q k) := by
    ext Q
    simp only [mem_typeTPrimeCyclotomicClasses_iff, mem_cyclotomicClasses_iff, Finset.mem_biUnion,
      Finset.mem_filter, cyclotomicClassesOfOrder, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨g, rfl⟩, hnT⟩
      rw [isTypeTClass_cyclotomicClass_iff,
        isTypeTCyclotomicClass_iff_of_coprime_exponent k T hcop] at hnT
      exact ⟨addOrderOf g, ⟨Nat.mem_divisors.mpr ⟨AddMonoid.addOrder_dvd_exponent g,
        AddMonoid.exponent_ne_zero_of_finite⟩, hnT⟩, g, rfl, rfl⟩
    · rintro ⟨d, ⟨_, hd_bad⟩, g, rfl, rfl⟩
      refine ⟨⟨g, rfl⟩, ?_⟩
      rwa [isTypeTClass_cyclotomicClass_iff,
        isTypeTCyclotomicClass_iff_of_coprime_exponent k T hcop]
  rw [hbi, Finset.card_biUnion (pairwiseDisjoint_cyclotomicClassesOfOrder k hcop _)]
  exact Finset.sum_congr rfl fun d hd ↦
    card_cyclotomicClassesOfOrder k (Finset.mem_filter.mp hd).1 hcop

/-- Cyclic specialization on `ZMod n`: total number of `q ^ k`-cyclotomic classes modulo `n`. -/
theorem card_cyclotomicClasses_zmod {n q : ℕ} [NeZero n] (k : ℕ) (hcop : Nat.Coprime q n) :
    (cyclotomicClasses (ZMod n) q k).card =
      ∑ d ∈ n.divisors, Nat.totient d / orderOf ((q ^ k : ℕ) : ZMod d) := by
  have hexp : AddMonoid.exponent (ZMod n) = n := ZMod.exponent n
  rw [card_cyclotomicClasses k (hexp.symm ▸ hcop), hexp]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [orderElemCount_zmod (Nat.dvd_of_mem_divisors hd)]

/-- Cyclic specialization on `ZMod n`: number of type `T` `q ^ k`-cyclotomic classes modulo `n`. -/
theorem card_typeTCyclotomicClasses_zmod {n q : ℕ} [NeZero n] (k T : ℕ) (hcop : Nat.Coprime q n) :
    (typeTCyclotomicClasses (ZMod n) q k T).card =
      ∑ d ∈ n.divisors with d ∈ tkGoodIntegers (q : ℤ) 1 T k,
        Nat.totient d / orderOf ((q ^ k : ℕ) : ZMod d) := by
  have hexp : AddMonoid.exponent (ZMod n) = n := ZMod.exponent n
  rw [card_typeTCyclotomicClasses k T (hexp.symm ▸ hcop), hexp]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [orderElemCount_zmod (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)]

/-- Cyclic specialization on `ZMod n`: number of type `T'` `q ^ k`-cyclotomic classes modulo `n`. -/
theorem card_typeTPrimeCyclotomicClasses_zmod {n q : ℕ} [NeZero n] (k T : ℕ)
    (hcop : Nat.Coprime q n) :
    (typeTPrimeCyclotomicClasses (ZMod n) q k T).card =
      ∑ d ∈ n.divisors with d ∉ tkGoodIntegers (q : ℤ) 1 T k,
        Nat.totient d / orderOf ((q ^ k : ℕ) : ZMod d) := by
  have hexp : AddMonoid.exponent (ZMod n) = n := ZMod.exponent n
  rw [card_typeTPrimeCyclotomicClasses k T (hexp.symm ▸ hcop), hexp]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [orderElemCount_zmod (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)]

/-! ### Concrete examples: `81`-cyclotomic classes on `ZMod 35`, `ZMod 70`, `ZMod 140`,
`ZMod 280` -/

/-- Canonical representatives of the `15` distinct `81`-cyclotomic classes in `ZMod 35`. -/
def z35CyclotomicReps : Finset (ZMod 35) :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 15, 19, 21, 28}

theorem z35CyclotomicReps_def :
    z35CyclotomicReps =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 15, 19, 21, 28} : Finset (ZMod 35)) := by
  rfl

private lemma cyclotomicClass_three_four_zmod_35 (g : ZMod 35) :
    cyclotomicClass 3 4 g = {g, 11 * g, 16 * g} := by
  ext x
  simp only [mem_cyclotomicClass_iff, Finset.mem_insert, Finset.mem_singleton]
  have hnsmul : ∀ j : ℕ, (3 ^ (4 * j)) • g = ((11 : ZMod 35) ^ (j % 3)) * g := by
    intro j
    rw [nsmul_eq_mul, Nat.cast_pow, pow_mul, show ((3 : ℕ) : ZMod 35) ^ 4 = 11 by decide,
      ← pow_eq_pow_of_modEq (Nat.mod_modEq j 3) (by decide : (11 : ZMod 35) ^ 3 = 1)]
  constructor
  · rintro ⟨j, rfl⟩
    rw [hnsmul j]
    have hj : j % 3 < 3 := Nat.mod_lt j (by decide)
    interval_cases (j % 3)
    · left; simp
    · right; left; simp
    · right; right; rw [show (11 : ZMod 35) ^ 2 = 16 by decide]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simpa using hnsmul 1⟩
    · refine ⟨2, ?_⟩
      rw [hnsmul 2, show (11 : ZMod 35) ^ (2 % 3) = 16 by decide]

/-- Explicit `81`-cyclotomic classes in `ZMod 35` and bijection with `z35CyclotomicReps`. -/
theorem cyclotomicClasses_zmod_35_eq :
    cyclotomicClass 3 4 (0 : ZMod 35) = {0} ∧
    cyclotomicClass 3 4 (1 : ZMod 35) = {1, 11, 16} ∧
    cyclotomicClass 3 4 (2 : ZMod 35) = {2, 22, 32} ∧
    cyclotomicClass 3 4 (3 : ZMod 35) = {3, 33, 13} ∧
    cyclotomicClass 3 4 (4 : ZMod 35) = {4, 9, 29} ∧
    cyclotomicClass 3 4 (5 : ZMod 35) = {5, 20, 10} ∧
    cyclotomicClass 3 4 (6 : ZMod 35) = {6, 31, 26} ∧
    cyclotomicClass 3 4 (7 : ZMod 35) = {7} ∧
    cyclotomicClass 3 4 (8 : ZMod 35) = {8, 18, 23} ∧
    cyclotomicClass 3 4 (12 : ZMod 35) = {12, 27, 17} ∧
    cyclotomicClass 3 4 (14 : ZMod 35) = {14} ∧
    cyclotomicClass 3 4 (15 : ZMod 35) = {15, 25, 30} ∧
    cyclotomicClass 3 4 (19 : ZMod 35) = {19, 34, 24} ∧
    cyclotomicClass 3 4 (21 : ZMod 35) = {21} ∧
    cyclotomicClass 3 4 (28 : ZMod 35) = {28} ∧
    cyclotomicClasses (ZMod 35) 3 4 = z35CyclotomicReps.image (cyclotomicClass 3 4) := by
  rw [cyclotomicClasses_def, z35CyclotomicReps_def,
    show (cyclotomicClass 3 4 : ZMod 35 → Finset (ZMod 35)) = fun g ↦ {g, 11 * g, 16 * g} from
      funext cyclotomicClass_three_four_zmod_35]
  decide

/-- There are `15` distinct `81`-cyclotomic classes in `ZMod 35`. -/
theorem card_cyclotomicClasses_zmod_35 : (cyclotomicClasses (ZMod 35) 3 4).card = 15 := by
  rw [cyclotomicClasses_def,
    show (cyclotomicClass 3 4 : ZMod 35 → Finset (ZMod 35)) = fun g ↦ {g, 11 * g, 16 * g} from
      funext cyclotomicClass_three_four_zmod_35]
  decide

/-- Type distribution table of `81`-cyclotomic class representatives in `ZMod 35` for
`T = 0, 1, 2, 3`. -/
theorem z35_typeT_reps_table :
    z35CyclotomicReps.filter (IsTypeTCyclotomicClass 3 4 0) = {0} ∧
    z35CyclotomicReps.filter (IsTypeTCyclotomicClass 3 4 1) = {0, 5, 15} ∧
    z35CyclotomicReps.filter (IsTypeTCyclotomicClass 3 4 2) = {0, 7, 14, 21, 28} ∧
    z35CyclotomicReps.filter (IsTypeTCyclotomicClass 3 4 3) = {0, 5, 15} := by
  have hfilt : ∀ T : ℕ,
      z35CyclotomicReps.filter (IsTypeTCyclotomicClass 3 4 T) =
        z35CyclotomicReps.filter (fun g : ZMod 35 ↦
          ({g, 11 * g, 16 * g} : Finset (ZMod 35)) =
            {-(((3 : ℕ) : ZMod 35) ^ T * g), 11 * -(((3 : ℕ) : ZMod 35) ^ T * g),
              16 * -(((3 : ℕ) : ZMod 35) ^ T * g)}) := by
    intro T
    refine Finset.filter_congr fun g _ ↦ ?_
    rw [isTypeTCyclotomicClass_iff, cyclotomicClass_three_four_zmod_35,
      cyclotomicClass_three_four_zmod_35, nsmul_eq_mul, Nat.cast_pow]
  rw [hfilt 0, hfilt 1, hfilt 2, hfilt 3, z35CyclotomicReps_def]
  decide

/-- Additive orders of the `15` `81`-cyclotomic class representatives in `ZMod 35`. -/
theorem z35_addOrderOf_reps :
    addOrderOf (0 : ZMod 35) = 1 ∧
    (∀ r ∈ ({1, 2, 3, 4, 6, 8, 12, 19} : Finset (ZMod 35)), addOrderOf r = 35) ∧
    (∀ r ∈ ({5, 15} : Finset (ZMod 35)), addOrderOf r = 7) ∧
    (∀ r ∈ ({7, 14, 21, 28} : Finset (ZMod 35)), addOrderOf r = 5) := by
  refine ⟨addOrderOf_zero, ?_, ?_, ?_⟩
  · intro r hr
    have hval : (r.val : ZMod 35) = r := ZMod.natCast_zmod_val r
    rw [← hval, ZMod.addOrderOf_coe r.val (by decide)]
    fin_cases hr <;> decide
  · intro r hr
    have hval : (r.val : ZMod 35) = r := ZMod.natCast_zmod_val r
    rw [← hval, ZMod.addOrderOf_coe r.val (by decide)]
    fin_cases hr <;> decide
  · intro r hr
    have hval : (r.val : ZMod 35) = r := ZMod.natCast_zmod_val r
    rw [← hval, ZMod.addOrderOf_coe r.val (by decide)]
    fin_cases hr <;> decide

private lemma mem_tkGoodIntegers_of_dvd {a b : ℤ} {T k d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (hdvd : d₁ ∣ d₂) (h₂ : d₂ ∈ tkGoodIntegers a b T k) : d₁ ∈ tkGoodIntegers a b T k := by
  obtain ⟨_, s, hs, hd⟩ := mem_tkGoodIntegers_iff.mp h₂
  exact mem_tkGoodIntegers_iff.mpr ⟨hd₁, s, hs, (Int.natCast_dvd_natCast.mpr hdvd).trans hd⟩

private lemma not_mem_tkGood_3_1_of_mod_eq_one {d T : ℕ}
    (h81 : ((81 : ℕ) : ZMod d) = 1) (hT : ((3 ^ T + 1 : ℕ) : ZMod d) ≠ 0) :
    d ∉ tkGoodIntegers 3 1 T 4 := by
  intro hmem
  obtain ⟨_, s, _, hdvd⟩ := mem_tkGoodIntegers_iff.mp hmem
  have hnat : d ∣ 3 ^ (4 * s + T) + 1 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
  have hz : ((3 ^ (4 * s + T) + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ d).mpr hnat
  have hcalc : ((3 ^ (4 * s + T) + 1 : ℕ) : ZMod d) = ((3 ^ T + 1 : ℕ) : ZMod d) := by
    calc
      ((3 ^ (4 * s + T) + 1 : ℕ) : ZMod d) =
          (((81 : ℕ) : ZMod d) ^ s) * ((3 ^ T : ℕ) : ZMod d) + 1 := by
        push_cast; rw [pow_add, pow_mul]; norm_num
      _ = ((3 ^ T + 1 : ℕ) : ZMod d) := by rw [h81, one_pow, one_mul]; push_cast; rfl
  exact hT (hcalc ▸ hz)

private lemma seven_not_mem_tkGood_3_1_even (T : ℕ) (hT : T = 0 ∨ T = 2) :
    7 ∉ tkGoodIntegers 3 1 T 4 := by
  intro hmem
  obtain ⟨_, s, _, hdvd⟩ := mem_tkGoodIntegers_iff.mp hmem
  have hnat : 7 ∣ 3 ^ (4 * s + T) + 1 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
  have hz : ((3 ^ (4 * s + T) + 1 : ℕ) : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ 7).mpr hnat
  have hpow : ((81 : ℕ) : ZMod 7) ^ s = ((81 : ℕ) : ZMod 7) ^ (s % 3) :=
    (pow_eq_pow_of_modEq (Nat.mod_modEq s 3) (by decide : ((81 : ℕ) : ZMod 7) ^ 3 = 1)).symm
  have hcalc : ((3 ^ (4 * s + T) + 1 : ℕ) : ZMod 7) =
      (((81 : ℕ) : ZMod 7) ^ (s % 3)) * ((3 ^ T : ℕ) : ZMod 7) + 1 := by
    rw [← hpow]; push_cast; rw [pow_add, pow_mul]; norm_num
  rw [hcalc] at hz
  have hlt : s % 3 < 3 := Nat.mod_lt s (by decide)
  rcases hT with rfl | rfl <;> interval_cases (s % 3) <;> exact absurd hz (by decide)

private lemma divisor_280_mem_tkGood_iff {d : ℕ} (hd : d ∈ (280 : ℕ).divisors) :
    (d ∈ tkGoodIntegers 3 1 0 4 ↔ d ∣ 2) ∧
    (d ∈ tkGoodIntegers 3 1 1 4 ↔ d ∣ 28) ∧
    (d ∈ tkGoodIntegers 3 1 2 4 ↔ d ∣ 10) ∧
    (d ∈ tkGoodIntegers 3 1 3 4 ↔ d ∣ 28) := by
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have h2_0 : 2 ∈ tkGoodIntegers 3 1 0 4 :=
    mem_tkGoodIntegers_iff.mpr ⟨by decide, 1, by decide, by decide⟩
  have h28_1 : 28 ∈ tkGoodIntegers 3 1 1 4 :=
    mem_tkGoodIntegers_iff.mpr ⟨by decide, 2, by decide, by decide⟩
  have h10_2 : 10 ∈ tkGoodIntegers 3 1 2 4 :=
    mem_tkGoodIntegers_iff.mpr ⟨by decide, 1, by decide, by decide⟩
  have h28_3 : 28 ∈ tkGoodIntegers 3 1 3 4 :=
    mem_tkGoodIntegers_iff.mpr ⟨by decide, 3, by decide, by decide⟩
  have hn4_0 : 4 ∉ tkGoodIntegers 3 1 0 4 :=
    not_mem_tkGood_3_1_of_mod_eq_one (by decide) (by decide)
  have hn4_2 : 4 ∉ tkGoodIntegers 3 1 2 4 :=
    not_mem_tkGood_3_1_of_mod_eq_one (by decide) (by decide)
  have hn8_1 : 8 ∉ tkGoodIntegers 3 1 1 4 :=
    not_mem_tkGood_3_1_of_mod_eq_one (by decide) (by decide)
  have hn8_3 : 8 ∉ tkGoodIntegers 3 1 3 4 :=
    not_mem_tkGood_3_1_of_mod_eq_one (by decide) (by decide)
  have hn5_0 : 5 ∉ tkGoodIntegers 3 1 0 4 :=
    not_mem_tkGood_3_1_of_mod_eq_one (by decide) (by decide)
  have hn5_1 : 5 ∉ tkGoodIntegers 3 1 1 4 :=
    not_mem_tkGood_3_1_of_mod_eq_one (by decide) (by decide)
  have hn5_3 : 5 ∉ tkGoodIntegers 3 1 3 4 :=
    not_mem_tkGood_3_1_of_mod_eq_one (by decide) (by decide)
  have hn7_0 : 7 ∉ tkGoodIntegers 3 1 0 4 := seven_not_mem_tkGood_3_1_even 0 (Or.inl rfl)
  have hn7_2 : 7 ∉ tkGoodIntegers 3 1 2 4 := seven_not_mem_tkGood_3_1_even 2 (Or.inr rfl)
  refine ⟨⟨fun h ↦ ?_, fun h ↦ mem_tkGoodIntegers_of_dvd hd_pos h h2_0⟩,
    ⟨fun h ↦ ?_, fun h ↦ mem_tkGoodIntegers_of_dvd hd_pos h h28_1⟩,
    ⟨fun h ↦ ?_, fun h ↦ mem_tkGoodIntegers_of_dvd hd_pos h h10_2⟩,
    ⟨fun h ↦ ?_, fun h ↦ mem_tkGoodIntegers_of_dvd hd_pos h h28_3⟩⟩
  · by_contra hnd
    have hcases : 4 ∣ d ∨ 5 ∣ d ∨ 7 ∣ d :=
      (by decide : ∀ m ∈ (280 : ℕ).divisors, ¬ m ∣ 2 → 4 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m) d hd hnd
    rcases hcases with hd4 | hd5 | hd7
    · exact hn4_0 (mem_tkGoodIntegers_of_dvd (by decide) hd4 h)
    · exact hn5_0 (mem_tkGoodIntegers_of_dvd (by decide) hd5 h)
    · exact hn7_0 (mem_tkGoodIntegers_of_dvd (by decide) hd7 h)
  · by_contra hnd
    have hcases : 8 ∣ d ∨ 5 ∣ d :=
      (by decide : ∀ m ∈ (280 : ℕ).divisors, ¬ m ∣ 28 → 8 ∣ m ∨ 5 ∣ m) d hd hnd
    rcases hcases with hd8 | hd5
    · exact hn8_1 (mem_tkGoodIntegers_of_dvd (by decide) hd8 h)
    · exact hn5_1 (mem_tkGoodIntegers_of_dvd (by decide) hd5 h)
  · by_contra hnd
    have hcases : 4 ∣ d ∨ 7 ∣ d :=
      (by decide : ∀ m ∈ (280 : ℕ).divisors, ¬ m ∣ 10 → 4 ∣ m ∨ 7 ∣ m) d hd hnd
    rcases hcases with hd4 | hd7
    · exact hn4_2 (mem_tkGoodIntegers_of_dvd (by decide) hd4 h)
    · exact hn7_2 (mem_tkGoodIntegers_of_dvd (by decide) hd7 h)
  · by_contra hnd
    have hcases : 8 ∣ d ∨ 5 ∣ d :=
      (by decide : ∀ m ∈ (280 : ℕ).divisors, ¬ m ∣ 28 → 8 ∣ m ∨ 5 ∣ m) d hd hnd
    rcases hcases with hd8 | hd5
    · exact hn8_3 (mem_tkGoodIntegers_of_dvd (by decide) hd8 h)
    · exact hn5_3 (mem_tkGoodIntegers_of_dvd (by decide) hd5 h)

/-- Membership of the divisors `1, 5, 7, 35` of `35` in `G_{(T, 4)}(3, 1)` for `T = 0, 1, 2, 3`. -/
theorem z35_divisors_tkGood :
    (∀ T ∈ ({0, 1, 2, 3} : Finset ℕ), 1 ∈ tkGoodIntegers 3 1 T 4) ∧
    (∀ T ∈ ({0, 1, 2, 3} : Finset ℕ), 35 ∉ tkGoodIntegers 3 1 T 4) ∧
    7 ∉ tkGoodIntegers 3 1 0 4 ∧ 7 ∈ tkGoodIntegers 3 1 1 4 ∧
    7 ∉ tkGoodIntegers 3 1 2 4 ∧ 7 ∈ tkGoodIntegers 3 1 3 4 ∧
    5 ∉ tkGoodIntegers 3 1 0 4 ∧ 5 ∉ tkGoodIntegers 3 1 1 4 ∧
    5 ∈ tkGoodIntegers 3 1 2 4 ∧ 5 ∉ tkGoodIntegers 3 1 3 4 := by
  have h35 := divisor_280_mem_tkGood_iff (by decide : 35 ∈ (280 : ℕ).divisors)
  have h7 := divisor_280_mem_tkGood_iff (by decide : 7 ∈ (280 : ℕ).divisors)
  have h5 := divisor_280_mem_tkGood_iff (by decide : 5 ∈ (280 : ℕ).divisors)
  refine ⟨fun T _ ↦ one_mem_tkGoodIntegers 3 1 T 4, ?_,
    by rw [h7.1]; decide, by rw [h7.2.1]; decide,
    by rw [h7.2.2.1]; decide, by rw [h7.2.2.2]; decide,
    by rw [h5.1]; decide, by rw [h5.2.1]; decide,
    by rw [h5.2.2.1]; decide, by rw [h5.2.2.2]; decide⟩
  intro T hT
  fin_cases hT
  · rw [h35.1]; decide
  · rw [h35.2.1]; decide
  · rw [h35.2.2.1]; decide
  · rw [h35.2.2.2]; decide

private lemma orderOf_81_zmod_of_mem_divisors_280 {d : ℕ} (hd : d ∈ (280 : ℕ).divisors) :
    orderOf ((81 : ℕ) : ZMod d) = if 7 ∣ d then 3 else 1 := by
  by_cases h7 : 7 ∣ d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h7 h]
    have hd280 : d ∣ 280 := Nat.dvd_of_mem_divisors hd
    have hpow3 : ((81 : ℕ) : ZMod d) ^ 3 = 1 := by
      have hdvd : d ∣ 531440 := hd280.trans (by decide : 280 ∣ 531440)
      have hz : ((531440 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ d).mpr hdvd
      rw [← Nat.cast_pow, show 81 ^ 3 = 531440 + 1 by decide, Nat.cast_add, hz, zero_add,
        Nat.cast_one]
    have hdvd3 : orderOf ((81 : ℕ) : ZMod d) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd3 with h1 | h3
    · exfalso
      have heq1 : ((81 : ℕ) : ZMod d) = 1 := orderOf_eq_one_iff.mp h1
      have hz80 : ((80 : ℕ) : ZMod d) = 0 := by
        have h81 : ((80 : ℕ) : ZMod d) + 1 = 1 := by
          nth_rw 1 [← Nat.cast_one]
          rw [← Nat.cast_add]
          exact heq1
        exact add_eq_right.mp h81
      have hd80 : d ∣ 80 := (ZMod.natCast_eq_zero_iff 80 d).mp hz80
      have h7_80 : 7 ∣ 80 := h7.trans hd80
      exact (by decide : ¬ 7 ∣ 80) h7_80
    · exact h3
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h7]
    have hd40 : d ∣ 40 :=
      (by decide : ∀ m ∈ (280 : ℕ).divisors, ¬ 7 ∣ m → m ∣ 40) d hd h7
    have hz40 : ((80 : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff 80 d).mpr (hd40.trans (by decide : 40 ∣ 80))
    have heq1 : ((81 : ℕ) : ZMod d) = 1 := by
      rw [show (81 : ℕ) = 80 + 1 by rfl, Nat.cast_add, hz40, zero_add, Nat.cast_one]
    rw [heq1, orderOf_one]

private lemma card_typeT_81_zmod_eq {n : ℕ} [NeZero n] (hn : n ∣ 280) (hcop : Nat.Coprime 3 n) :
    (typeTCyclotomicClasses (ZMod n) 3 4 0).card =
      (∑ d ∈ n.divisors with d ∣ 2, Nat.totient d / (if 7 ∣ d then 3 else 1)) ∧
    (typeTCyclotomicClasses (ZMod n) 3 4 1).card =
      (∑ d ∈ n.divisors with d ∣ 28, Nat.totient d / (if 7 ∣ d then 3 else 1)) ∧
    (typeTCyclotomicClasses (ZMod n) 3 4 2).card =
      (∑ d ∈ n.divisors with d ∣ 10, Nat.totient d / (if 7 ∣ d then 3 else 1)) ∧
    (typeTCyclotomicClasses (ZMod n) 3 4 3).card =
      (∑ d ∈ n.divisors with d ∣ 28, Nat.totient d / (if 7 ∣ d then 3 else 1)) := by
  have hsub : ∀ d ∈ n.divisors, d ∈ (280 : ℕ).divisors := fun d hd ↦
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hn, by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_typeTCyclotomicClasses_zmod 4 0 hcop]
    refine Finset.sum_congr
      (Finset.filter_congr fun d hd ↦ (divisor_280_mem_tkGood_iff (hsub d hd)).1) fun d hd ↦ ?_
    rw [show (3 ^ 4 : ℕ) = 81 by rfl,
      orderOf_81_zmod_of_mem_divisors_280 (hsub d (Finset.mem_filter.mp hd).1)]
  · rw [card_typeTCyclotomicClasses_zmod 4 1 hcop]
    refine Finset.sum_congr
      (Finset.filter_congr fun d hd ↦ (divisor_280_mem_tkGood_iff (hsub d hd)).2.1) fun d hd ↦ ?_
    rw [show (3 ^ 4 : ℕ) = 81 by rfl,
      orderOf_81_zmod_of_mem_divisors_280 (hsub d (Finset.mem_filter.mp hd).1)]
  · rw [card_typeTCyclotomicClasses_zmod 4 2 hcop]
    refine Finset.sum_congr
      (Finset.filter_congr fun d hd ↦ (divisor_280_mem_tkGood_iff (hsub d hd)).2.2.1)
      fun d hd ↦ ?_
    rw [show (3 ^ 4 : ℕ) = 81 by rfl,
      orderOf_81_zmod_of_mem_divisors_280 (hsub d (Finset.mem_filter.mp hd).1)]
  · rw [card_typeTCyclotomicClasses_zmod 4 3 hcop]
    refine Finset.sum_congr
      (Finset.filter_congr fun d hd ↦ (divisor_280_mem_tkGood_iff (hsub d hd)).2.2.2)
      fun d hd ↦ ?_
    rw [show (3 ^ 4 : ℕ) = 81 by rfl,
      orderOf_81_zmod_of_mem_divisors_280 (hsub d (Finset.mem_filter.mp hd).1)]

private lemma card_cyclotomicClasses_81_zmod_eq {n : ℕ} [NeZero n] (hn : n ∣ 280)
    (hcop : Nat.Coprime 3 n) :
    (cyclotomicClasses (ZMod n) 3 4).card =
      ∑ d ∈ n.divisors, Nat.totient d / (if 7 ∣ d then 3 else 1) := by
  rw [card_cyclotomicClasses_zmod 4 hcop]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd280 : d ∈ (280 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hn, by decide⟩
  rw [show (3 ^ 4 : ℕ) = 81 by rfl, orderOf_81_zmod_of_mem_divisors_280 hd280]

/-- Type `T` counts `\mathfrak{N}_T(G, 3^4)` for `G ∈ {ZMod 35, ZMod 70, ZMod 140, ZMod 280}` and
`T ∈ {0, 1, 2, 3}`: `(1, 3, 5, 3)`, `(2, 6, 10, 6)`, `(2, 12, 10, 12)`, `(2, 12, 10, 12)`. -/
theorem zmod_35_70_140_280_typeT_counts :
    ((typeTCyclotomicClasses (ZMod 35) 3 4 0).card,
      (typeTCyclotomicClasses (ZMod 35) 3 4 1).card,
      (typeTCyclotomicClasses (ZMod 35) 3 4 2).card,
      (typeTCyclotomicClasses (ZMod 35) 3 4 3).card) = (1, 3, 5, 3) ∧
    ((typeTCyclotomicClasses (ZMod 70) 3 4 0).card,
      (typeTCyclotomicClasses (ZMod 70) 3 4 1).card,
      (typeTCyclotomicClasses (ZMod 70) 3 4 2).card,
      (typeTCyclotomicClasses (ZMod 70) 3 4 3).card) = (2, 6, 10, 6) ∧
    ((typeTCyclotomicClasses (ZMod 140) 3 4 0).card,
      (typeTCyclotomicClasses (ZMod 140) 3 4 1).card,
      (typeTCyclotomicClasses (ZMod 140) 3 4 2).card,
      (typeTCyclotomicClasses (ZMod 140) 3 4 3).card) = (2, 12, 10, 12) ∧
    ((typeTCyclotomicClasses (ZMod 280) 3 4 0).card,
      (typeTCyclotomicClasses (ZMod 280) 3 4 1).card,
      (typeTCyclotomicClasses (ZMod 280) 3 4 2).card,
      (typeTCyclotomicClasses (ZMod 280) 3 4 3).card) = (2, 12, 10, 12) := by
  have h35 := card_typeT_81_zmod_eq (n := 35) (by decide) (by decide)
  have h70 := card_typeT_81_zmod_eq (n := 70) (by decide) (by decide)
  have h140 := card_typeT_81_zmod_eq (n := 140) (by decide) (by decide)
  have h280 := card_typeT_81_zmod_eq (n := 280) (by decide) (by decide)
  rw [h35.1, h35.2.1, h35.2.2.1, h35.2.2.2,
    h70.1, h70.2.1, h70.2.2.1, h70.2.2.2,
    h140.1, h140.2.1, h140.2.2.1, h140.2.2.2,
    h280.1, h280.2.1, h280.2.2.1, h280.2.2.2]
  decide

/-- Type `T'` counts `\mathfrak{N}_{T'}(G, 3^4)` for `ZMod 35` and `ZMod 70`:
`(14, 12, 10, 12)` and `(28, 24, 20, 24)`. -/
theorem zmod_35_70_typeTPrime_counts :
    ((typeTPrimeCyclotomicClasses (ZMod 35) 3 4 0).card,
      (typeTPrimeCyclotomicClasses (ZMod 35) 3 4 1).card,
      (typeTPrimeCyclotomicClasses (ZMod 35) 3 4 2).card,
      (typeTPrimeCyclotomicClasses (ZMod 35) 3 4 3).card) = (14, 12, 10, 12) ∧
    ((typeTPrimeCyclotomicClasses (ZMod 70) 3 4 0).card,
      (typeTPrimeCyclotomicClasses (ZMod 70) 3 4 1).card,
      (typeTPrimeCyclotomicClasses (ZMod 70) 3 4 2).card,
      (typeTPrimeCyclotomicClasses (ZMod 70) 3 4 3).card) = (28, 24, 20, 24) := by
  have ht := zmod_35_70_140_280_typeT_counts
  have hc35 : (cyclotomicClasses (ZMod 35) 3 4).card = 15 := by
    rw [card_cyclotomicClasses_81_zmod_eq (by decide) (by decide)]; decide
  have hc70 : (cyclotomicClasses (ZMod 70) 3 4).card = 30 := by
    rw [card_cyclotomicClasses_81_zmod_eq (by decide) (by decide)]; decide
  have hs35 :=
    fun T ↦ card_typeTCyclotomicClasses_add_card_typeTPrimeCyclotomicClasses (ZMod 35) 3 4 T
  have hs70 :=
    fun T ↦ card_typeTCyclotomicClasses_add_card_typeTPrimeCyclotomicClasses (ZMod 70) 3 4 T
  have h0_35 := hs35 0; have h1_35 := hs35 1; have h2_35 := hs35 2; have h3_35 := hs35 3
  have h0_70 := hs70 0; have h1_70 := hs70 1; have h2_70 := hs70 2; have h3_70 := hs70 3
  simp only [Prod.mk.injEq] at ht ⊢
  omega

/-- Total `81`-cyclotomic class counts (`60` and `120`) and corrected type `T'` counts
`\mathfrak{N}_{T'}(G, 3^4)` for `ZMod 140` (`(58, 48, 50, 48)`) and `ZMod 280`
(`(118, 108, 110, 108)`). -/
theorem zmod_140_280_typeTPrime_counts :
    (cyclotomicClasses (ZMod 140) 3 4).card = 60 ∧
    (cyclotomicClasses (ZMod 280) 3 4).card = 120 ∧
    ((typeTPrimeCyclotomicClasses (ZMod 140) 3 4 0).card,
      (typeTPrimeCyclotomicClasses (ZMod 140) 3 4 1).card,
      (typeTPrimeCyclotomicClasses (ZMod 140) 3 4 2).card,
      (typeTPrimeCyclotomicClasses (ZMod 140) 3 4 3).card) = (58, 48, 50, 48) ∧
    ((typeTPrimeCyclotomicClasses (ZMod 280) 3 4 0).card,
      (typeTPrimeCyclotomicClasses (ZMod 280) 3 4 1).card,
      (typeTPrimeCyclotomicClasses (ZMod 280) 3 4 2).card,
      (typeTPrimeCyclotomicClasses (ZMod 280) 3 4 3).card) = (118, 108, 110, 108) := by
  have ht := zmod_35_70_140_280_typeT_counts
  have hc140 : (cyclotomicClasses (ZMod 140) 3 4).card = 60 := by
    rw [card_cyclotomicClasses_81_zmod_eq (by decide) (by decide)]; decide
  have hc280 : (cyclotomicClasses (ZMod 280) 3 4).card = 120 := by
    rw [card_cyclotomicClasses_81_zmod_eq (by decide) (by decide)]; decide
  have hs140 :=
    fun T ↦ card_typeTCyclotomicClasses_add_card_typeTPrimeCyclotomicClasses (ZMod 140) 3 4 T
  have hs280 :=
    fun T ↦ card_typeTCyclotomicClasses_add_card_typeTPrimeCyclotomicClasses (ZMod 280) 3 4 T
  have h0_140 := hs140 0; have h1_140 := hs140 1; have h2_140 := hs140 2; have h3_140 := hs140 3
  have h0_280 := hs280 0; have h1_280 := hs280 1; have h2_280 := hs280 2; have h3_280 := hs280 3
  simp only [Prod.mk.injEq] at ht ⊢
  omega

end Papers.arxiv_2605_27933
