module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "A Cayley
   theorem for posets", arXiv:2602.00210 (v1), https://arxiv.org/abs/2602.00210. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.UpperLower.Antichain

/-!
# Antichain Domination Order, Maximal Elements, and Lower Cones

This module formalizes the preliminary constructions from Ivan Chajda and Helmut Länger,
"A Cayley theorem for posets" (`arXiv:2602.00210v1`):

1. **Subset domination on $2^P$ (`setDomination`)**:
   - The binary relation $B \le C \iff \forall x \in B, \exists y \in C, x \le y$ on `Set P`
     (`setDomination`), which is reflexive and transitive on every preorder (`setDomination_refl`,
     `setDomination_trans`), and is antisymmetric (coinciding with subset inclusion `⊆`) if and
     only if $P$ is an antichain (`antisymm_setDomination_iff_isAntichain_univ`).
2. **Partial order on $A(\mathbf P)$ (`antichain_le_antisymm`)**:
   - When restricted to bundled antichains `Order.Antichain P`, downward domination agrees with
     `Order.Antichain.instPartialOrder` (`setDomination_coe_iff`) and is antisymmetric on every
     partially ordered set (`antichain_le_antisymm`).
3. **Maximal elements and lower cones (`maxElements`, `lowerCone`, `cayleyMap`)**:
   - The antichain $\Max B$ of maximal elements of $B \subseteq P$ (`maxElements`), existence of
     maximal upper bounds under the Ascending Chain Condition `[WellFoundedGT P]`
     (`exists_mem_maxElements_ge`, `maxElements_nonempty`), lower cones
     $L(a, b) = \{x \in P \mid x \le a \wedge x \le b\}$ (`lowerCone`), and the Cayley map
     $f_a(x) := \Max L(a, x)$ (`cayleyMap`).

## Main declarations

- `Papers.arxiv_2602_00210.setDomination`, `Papers.arxiv_2602_00210.setDomination_refl`,
  `Papers.arxiv_2602_00210.setDomination_trans`,
  `Papers.arxiv_2602_00210.antisymm_setDomination_iff_isAntichain_univ`
- `Papers.arxiv_2602_00210.antichain_le_antisymm`
- `Papers.arxiv_2602_00210.maxElements`, `Papers.arxiv_2602_00210.exists_mem_maxElements_ge`,
  `Papers.arxiv_2602_00210.maxElements_nonempty`
- `Papers.arxiv_2602_00210.lowerCone`, `Papers.arxiv_2602_00210.cayleyMap`

## Source correspondence

- `Cha_Lae_Cayley.tex` (`arXiv:2602.00210v1`):
  - Lines 87–91 (subset relation on $2^P$ and antichain criterion for antisymmetry):
    `setDomination`, `setDomination_refl`, `setDomination_trans`,
    `setDomination_iff_subset_of_isAntichain_univ`,
    `antisymm_setDomination_of_isAntichain_univ`,
    `not_antisymm_setDomination_of_not_isAntichain_univ`,
    `antisymm_setDomination_iff_isAntichain_univ`
  - Lemma 1 (lines 93–99, $(A(\mathbf P), \le)$ is a poset): `setDomination_coe_iff`,
    `antichain_le_antisymm`
  - Lines 103–110 ($\Max B$, Ascending Chain Condition, $L(a, b)$, and $f_a(x) := \Max L(a, x)$):
    `maxElements`, `finite_wellFoundedGT`, `exists_mem_maxElements_ge`, `maxElements_nonempty`,
    `lowerCone`, `cayleyMap`

## Formalization Notes

None.
-/

@[expose] public section

open Order Set

namespace Papers.arxiv_2602_00210

section SubsetDomination

variable {P : Type*} [LE P]

/-- Downward domination relation on subsets $B, C \subseteq P$: $B \le C$ holds when every
element $x \in B$ is bounded above by at least one element $y \in C$. -/
def setDomination (B C : Set P) : Prop :=
  ∀ x ∈ B, ∃ y ∈ C, x ≤ y

/-- Definitional unfolding of `setDomination`. -/
lemma setDomination_def {B C : Set P} :
    setDomination B C ↔ ∀ x ∈ B, ∃ y ∈ C, x ≤ y :=
  Iff.rfl

/-- Subset inclusion implies `setDomination` on any reflexive relation. -/
theorem setDomination_of_subset {P : Type*} [Preorder P] {B C : Set P} (h : B ⊆ C) :
    setDomination B C :=
  fun x hx ↦ ⟨x, h hx, le_rfl⟩

/-- `setDomination` is reflexive on any preorder. -/
theorem setDomination_refl {P : Type*} [Preorder P] (B : Set P) :
    setDomination B B :=
  setDomination_of_subset Subset.rfl

/-- `setDomination` is transitive on any preorder. -/
theorem setDomination_trans {P : Type*} [Preorder P] {B C D : Set P}
    (hBC : setDomination B C) (hCD : setDomination C D) :
    setDomination B D := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hBC x hx
  obtain ⟨z, hz, hyz⟩ := hCD y hy
  exact ⟨z, hz, hxy.trans hyz⟩

/-- When $P$ is an antichain, every subset is an antichain and `setDomination` coincides with
subset inclusion `⊆`. -/
theorem setDomination_iff_subset_of_isAntichain_univ {P : Type*} [Preorder P]
    (hP : IsAntichain (· ≤ ·) (Set.univ : Set P)) (B C : Set P) :
    setDomination B C ↔ B ⊆ C := by
  refine ⟨fun hBC x hx ↦ ?_, setDomination_of_subset⟩
  obtain ⟨y, hy, hxy⟩ := hBC x hx
  obtain rfl : x = y := hP.eq trivial trivial hxy
  exact hy

/-- When $P$ is an antichain, `setDomination` on `Set P` is antisymmetric. -/
theorem antisymm_setDomination_of_isAntichain_univ {P : Type*} [Preorder P]
    (hP : IsAntichain (· ≤ ·) (Set.univ : Set P)) :
    Std.Antisymm (setDomination (P := P)) where
  antisymm B C hBC hCB := Subset.antisymm
    ((setDomination_iff_subset_of_isAntichain_univ hP B C).mp hBC)
    ((setDomination_iff_subset_of_isAntichain_univ hP C B).mp hCB)

/-- When a poset $P$ is not an antichain, there exist distinct comparable elements $a < b$, and
the distinct subsets $\{b\}$ and $\{a, b\}$ satisfy `setDomination {b} {a, b}` and
`setDomination {a, b} {b}`, so `setDomination` is not antisymmetric on `Set P`. -/
theorem not_antisymm_setDomination_of_not_isAntichain_univ {P : Type*} [PartialOrder P]
    (hP : ¬ IsAntichain (· ≤ ·) (Set.univ : Set P)) :
    ¬ Std.Antisymm (setDomination (P := P)) := by
  intro hAnti
  apply hP
  intro a _ b _ hab hle
  have h1 : setDomination ({b} : Set P) {a, b} :=
    setDomination_of_subset (Set.singleton_subset_iff.mpr (Or.inr rfl))
  have h2 : setDomination ({a, b} : Set P) {b} := by
    rintro x (hx | hx)
    · exact ⟨b, rfl, hx ▸ hle⟩
    · exact ⟨b, rfl, hx ▸ le_rfl⟩
  have heq : ({b} : Set P) = {a, b} := hAnti.antisymm _ _ h1 h2
  have ha : a ∈ ({b} : Set P) := heq ▸ Or.inl rfl
  exact hab (Set.mem_singleton_iff.mp ha)

/-- On any partially ordered set $P$, `setDomination` on $2^P$ is antisymmetric (hence forms a
partial order) if and only if $P$ is an antichain. -/
theorem antisymm_setDomination_iff_isAntichain_univ {P : Type*} [PartialOrder P] :
    Std.Antisymm (setDomination (P := P)) ↔ IsAntichain (· ≤ ·) (Set.univ : Set P) :=
  ⟨fun hAnti ↦ by
      by_contra hP
      exact not_antisymm_setDomination_of_not_isAntichain_univ hP hAnti,
    antisymm_setDomination_of_isAntichain_univ⟩

end SubsetDomination

section AntichainPoset

variable {P : Type*} [PartialOrder P]

/-- Restriction of `setDomination` to bundled antichains `Order.Antichain P` agrees with the
partial order `Order.Antichain.instPartialOrder`. -/
@[simp, grind =]
theorem setDomination_coe_iff (A B : Antichain P) :
    setDomination (A : Set P) (B : Set P) ↔ A ≤ B :=
  Antichain.le_iff.symm

/-- **Lemma 1 (`arXiv:2602.00210v1`)**: Restricted to the set $A(\mathbf P)$ of all antichains of
a poset $\mathbf P$, the domination relation is antisymmetric (and hence a partial order). -/
theorem antichain_le_antisymm {A B : Antichain P}
    (hAB : setDomination (A : Set P) (B : Set P))
    (hBA : setDomination (B : Set P) (A : Set P)) :
    A = B :=
  le_antisymm ((setDomination_coe_iff A B).mp hAB) ((setDomination_coe_iff B A).mp hBA)

end AntichainPoset

section MaxElementsAndLowerCone

variable {P : Type*} [PartialOrder P]

/-- The bundled antichain $\Max B$ of all maximal elements of a subset $B \subseteq P$. -/
def maxElements (B : Set P) : Antichain P :=
  ⟨{x : P | Maximal (· ∈ B) x}, setOfPred_maximal_antichain _⟩

/-- Definitional unfolding of `maxElements`. -/
lemma maxElements_def (B : Set P) :
    maxElements B = ⟨{x : P | Maximal (· ∈ B) x}, setOfPred_maximal_antichain _⟩ :=
  rfl

/-- Underlying set of `maxElements B`. -/
@[simp, norm_cast, grind =]
lemma coe_maxElements (B : Set P) :
    (maxElements B : Set P) = {x : P | Maximal (· ∈ B) x} :=
  rfl

/-- Membership criterion for `maxElements B`. -/
@[simp, grind =]
lemma mem_maxElements_iff {B : Set P} {x : P} :
    x ∈ maxElements B ↔ Maximal (· ∈ B) x :=
  Iff.rfl

/-- Every element of `maxElements B` belongs to `B`. -/
theorem maxElements_subset (B : Set P) : (maxElements B : Set P) ⊆ B :=
  setOfPred_maximal_subset _

/-- The maximal elements of the empty set form the empty antichain `⊥`. -/
@[simp]
lemma maxElements_empty : maxElements (∅ : Set P) = ⊥ := by
  ext x
  simp

/-- The maximal elements of a singleton `{a}` form `Antichain.singleton a`. -/
@[simp]
lemma maxElements_singleton (a : P) : maxElements ({a} : Set P) = Antichain.singleton a := by
  ext x
  simp

/-- If `B` is already an antichain, then `maxElements B` has underlying set `B`. -/
theorem coe_maxElements_of_isAntichain {B : Set P} (hB : IsAntichain (· ≤ ·) B) :
    (maxElements B : Set P) = B := by
  ext x
  simp only [coe_maxElements, Set.mem_ofPred_eq, Maximal]
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun y hy hxy ↦ (hB.eq hx hy hxy).ge⟩⟩

/-- Every finite partially ordered set satisfies the Ascending Chain Condition (`WellFoundedGT`). -/
theorem finite_wellFoundedGT (Q : Type*) [PartialOrder Q] [Finite Q] :
    WellFoundedGT Q :=
  inferInstance

/-- Under the Ascending Chain Condition (`[WellFoundedGT P]`), every element $a \in B$ is bounded
above by at least one maximal element $c \in \Max B$. -/
theorem exists_mem_maxElements_ge [WellFoundedGT P] {B : Set P} {a : P} (ha : a ∈ B) :
    ∃ c ∈ maxElements B, a ≤ c := by
  obtain ⟨c, hac, hc⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ B) a ha
  exact ⟨c, hc, hac⟩

/-- Under the Ascending Chain Condition (`[WellFoundedGT P]`), if $B \subseteq P$ is nonempty,
then $\Max B$ is nonempty. -/
theorem maxElements_nonempty [WellFoundedGT P] {B : Set P} (hB : B.Nonempty) :
    (maxElements B : Set P).Nonempty := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨c, hc, _⟩ := exists_mem_maxElements_ge ha
  exact ⟨c, hc⟩

/-- The lower cone $L(a, b) := \{x \in P \mid x \le a \text{ and } x \le b\}$ of $a, b \in P$. -/
def lowerCone (a b : P) : Set P :=
  {x : P | x ≤ a ∧ x ≤ b}

/-- Definitional unfolding of `lowerCone`. -/
lemma lowerCone_def (a b : P) : lowerCone a b = {x : P | x ≤ a ∧ x ≤ b} :=
  rfl

/-- Membership criterion for `lowerCone a b`. -/
@[simp, grind =]
lemma mem_lowerCone_iff {a b x : P} : x ∈ lowerCone a b ↔ x ≤ a ∧ x ≤ b :=
  Iff.rfl

/-- Symmetry of the lower cone $L(a, b) = L(b, a)$. -/
theorem lowerCone_comm (a b : P) : lowerCone a b = lowerCone b a := by
  ext x
  simp [and_comm]

/-- Self-lower cone $L(a, a) = \mathrm{Set.Iic}\ a$. -/
@[simp]
theorem lowerCone_self (a : P) : lowerCone a a = Set.Iic a := by
  ext x
  simp

/-- Lower cone as the intersection of principal downward intervals. -/
theorem lowerCone_eq_Iic_inter_Iic (a b : P) :
    lowerCone a b = Set.Iic a ∩ Set.Iic b :=
  rfl

/-- Monotonicity of `lowerCone` in its first argument. -/
theorem lowerCone_subset_of_le_left {a b c : P} (hab : a ≤ b) :
    lowerCone a c ⊆ lowerCone b c :=
  fun _ hx ↦ ⟨hx.1.trans hab, hx.2⟩

/-- Monotonicity of `lowerCone` in its second argument. -/
theorem lowerCone_subset_of_le_right {a b c : P} (hbc : b ≤ c) :
    lowerCone a b ⊆ lowerCone a c :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans hbc⟩

/-- The Cayley mapping $f_a : P \to A(\mathbf P)$ sending $x \in P$ to $\Max L(a, x)$. -/
def cayleyMap (a : P) : P → Antichain P :=
  fun x ↦ maxElements (lowerCone a x)

/-- Definitional unfolding of `cayleyMap`. -/
lemma cayleyMap_def (a : P) :
    cayleyMap a = fun x ↦ maxElements (lowerCone a x) :=
  rfl

/-- Pointwise evaluation of `cayleyMap a` at `x`. -/
@[grind =]
lemma cayleyMap_apply (a x : P) :
    cayleyMap a x = maxElements (lowerCone a x) :=
  rfl

/-- Underlying set of `cayleyMap a x`. -/
@[norm_cast, grind =]
lemma coe_cayleyMap_apply (a x : P) :
    (cayleyMap a x : Set P) = {y : P | Maximal (· ∈ lowerCone a x) y} :=
  rfl

/-- Membership criterion for `cayleyMap a x`. -/
@[grind =]
lemma mem_cayleyMap_iff {a x y : P} :
    y ∈ cayleyMap a x ↔ Maximal (· ∈ lowerCone a x) y :=
  Iff.rfl

/-- Diagonal evaluation $f_a(a) = \{a\}$ on every poset $P$. -/
@[simp]
theorem cayleyMap_self (a : P) :
    cayleyMap a a = Antichain.singleton a := by
  ext x
  simp only [mem_cayleyMap_iff, lowerCone_self, Set.mem_Iic, Maximal, Antichain.mem_singleton_iff]
  exact ⟨fun hx ↦ le_antisymm hx.1 (hx.2 le_rfl hx.1),
    fun h ↦ h ▸ ⟨le_rfl, fun _ hy _ ↦ hy⟩⟩

end MaxElementsAndLowerCone

end Papers.arxiv_2602_00210
