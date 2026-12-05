module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Lobatskii, Yakov Shubin, "On the
   maximum number of vectors in $\{0,\pm1\}^n$ with forbidden inner products", arXiv:2606.12178,
   https://arxiv.org/abs/2606.12178. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12178.EquivClasses

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Position Usage Counts and Upper Bounds

Formalizes Section 4.2 of Lobatskii and Shubin (`arXiv:2606.12178`) under standard Lean axioms:
the position-usage count `posUsage M a` (denoted `f(a)`), the double-counting identity over
positions and equivalence classes, the quadratic nonnegativity bound `posUsage M a ≤ 4` together
with its equality-case zero-sum characterization, the sharpened bound `posUsage M a ≤ 3` when
two vectors in the same class share `a` (and its corollaries for 5-clusters and snake heads), and
the exact count `posUsage M a = 2` for a common position of two compatible large snakes.

## Main declarations

- `posUsage`, `posUsage_def`: number of equivalence classes in `M / ~` using position `a`.
- `sum_posUsage_eq_sum_card_familyPosSet`, `sum_posUsage_int_eq_sum_card_familyPosSet`: double
  counting of position-class incidences (`\eqref{dc}`).
- `dotProduct_self_nonneg`, `dotProduct_self_eq_zero_iff`: Euclidean norm-squared helpers in `ℤ^n`.
- `posUsage_le_four`, `sum_sub_eq_zero_of_posUsage_eq_four`: general upper bound `f(a) ≤ 4` and
  equality-case zero-sum characterization.
- `posUsage_le_three_of_two_in_class`: sharpened bound `f(a) ≤ 3` when two vectors with inner
  product `3` share `a`.
- `posUsage_le_three_of_mem_fiveCluster`: `f(a) ≤ 3` for positions in a 5-cluster.
- `posUsage_le_three_of_mem_snakeHead`, `add_eq_two_smul_of_compatible_heads`,
  `posUsage_eq_two_of_compatible_snakes`: `f(a) ≤ 3` on snake heads and `f(a) = 2` on shared
  positions of compatible snakes of cardinality at least `4`.

## Source correspondence

`eng_main.tex`, Section 4.2 (lines 233–300):
- Line 236: `posUsage`, `posUsage_def`.
- `\eqref{dc}` (lines 239–241): `sum_posUsage_eq_sum_card_familyPosSet`,
  `sum_posUsage_int_eq_sum_card_familyPosSet`.
- `\label{lem31}` (lines 245–262): `posUsage_le_four`, `sum_sub_eq_zero_of_posUsage_eq_four`.
- `\label{lemheads}` (lines 266–275): `posUsage_le_three_of_two_in_class`.
- `\label{cla33}` (lines 279–285): `posUsage_le_three_of_mem_fiveCluster`.
- `\label{lemsuphead}` (lines 287–299): `posUsage_le_three_of_mem_snakeHead`,
  `add_eq_two_smul_of_compatible_heads`, `posUsage_eq_two_of_compatible_snakes`.

## Formalization Notes

None for Section 4.2.
-/

public section

namespace Papers.arxiv_2606_12178

/-! ### Position usage counts and double counting -/

/-- The number `f(a)` of equivalence classes in `M / ~` that use the position `a`. -/
def posUsage {n : ℕ} (M : Finset (Fin n → ℤ)) (a : Fin n → ℤ) : ℕ :=
  ((quotClasses M).filter fun K ↦ a ∈ familyPosSet K).card

theorem posUsage_def {n : ℕ} (M : Finset (Fin n → ℤ)) (a : Fin n → ℤ) :
    posUsage M a = ((quotClasses M).filter fun K ↦ a ∈ familyPosSet K).card := by
  rfl

@[simp]
theorem posUsage_eq_zero_of_notMem_positions {n : ℕ} (M : Finset (Fin n → ℤ))
    {a : Fin n → ℤ} (ha : a ∉ positions n) : posUsage M a = 0 := by
  rw [posUsage_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro K _ hK
  exact ha (familyPosSet_subset_positions K hK)

theorem posUsage_pos_iff {n : ℕ} (M : Finset (Fin n → ℤ)) (a : Fin n → ℤ) :
    0 < posUsage M a ↔ ∃ K ∈ quotClasses M, a ∈ familyPosSet K := by
  rw [posUsage_def, Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter]

theorem posUsage_pos_of_mem_familyPosSet {n : ℕ} {M K : Finset (Fin n → ℤ)}
    (hK : K ∈ quotClasses M) {a : Fin n → ℤ} (ha : a ∈ familyPosSet K) :
    0 < posUsage M a :=
  (posUsage_pos_iff M a).mpr ⟨K, hK, ha⟩

theorem posUsage_le_card_quotClasses {n : ℕ} (M : Finset (Fin n → ℤ)) (a : Fin n → ℤ) :
    posUsage M a ≤ (quotClasses M).card := by
  rw [posUsage_def]
  exact Finset.card_filter_le _ _

/-- Double-counting inequality for any subcollection `𝒜 ⊆ M / ~` whose position sets lie in
`P'`: `∑ K ∈ 𝒜, |p(K)| ≤ ∑ a ∈ P', f(a)`. -/
theorem sum_card_familyPosSet_subset_le_sum_posUsage {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒜 : Finset (Finset (Fin n → ℤ))} (h𝒜 : 𝒜 ⊆ quotClasses M)
    {P' : Finset (Fin n → ℤ)} (hP' : ∀ K ∈ 𝒜, familyPosSet K ⊆ P') :
    ∑ K ∈ 𝒜, (familyPosSet K).card ≤ ∑ a ∈ P', posUsage M a := by
  have h_eq1 :
      ∑ K ∈ 𝒜, (familyPosSet K).card =
        ∑ K ∈ 𝒜, ∑ a ∈ P', if a ∈ familyPosSet K then 1 else 0 := by
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hP' K hK)]
  have h_eq2 :
      ∑ a ∈ P', (𝒜.filter fun K ↦ a ∈ familyPosSet K).card =
        ∑ K ∈ 𝒜, ∑ a ∈ P', if a ∈ familyPosSet K then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.card_filter]
  rw [h_eq1, ← h_eq2]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [posUsage_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h𝒜)

/-- Double-counting identity: `∑ a ∈ P, f(a) = ∑ K ∈ M / ~, |p(K)|`. -/
theorem sum_posUsage_eq_sum_card_familyPosSet {n : ℕ} (M : Finset (Fin n → ℤ)) :
    ∑ a ∈ positions n, posUsage M a = ∑ K ∈ quotClasses M, (familyPosSet K).card := by
  have h_lhs :
      ∑ a ∈ positions n, posUsage M a =
        ∑ a ∈ positions n, ∑ K ∈ quotClasses M, if a ∈ familyPosSet K then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [posUsage_def, Finset.card_filter]
  have h_rhs :
      ∑ K ∈ quotClasses M, (familyPosSet K).card =
        ∑ K ∈ quotClasses M, ∑ a ∈ positions n, if a ∈ familyPosSet K then 1 else 0 := by
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (familyPosSet_subset_positions K)]
  rw [h_lhs, h_rhs, Finset.sum_comm]

/-- Integer-valued double-counting identity `∑ a ∈ P, f(a) = ∑ K ∈ M / ~, |p(K)|`. -/
theorem sum_posUsage_int_eq_sum_card_familyPosSet {n : ℕ} (M : Finset (Fin n → ℤ)) :
    ∑ a ∈ positions n, (posUsage M a : ℤ) =
      ∑ K ∈ quotClasses M, ((familyPosSet K).card : ℤ) := by
  exact_mod_cast sum_posUsage_eq_sum_card_familyPosSet M

/-! ### Euclidean norm-squared helpers in `ℤ^n` -/

/-- The squared Euclidean norm `(x, x)` of any vector `x : Fin n → ℤ` is nonnegative. -/
theorem dotProduct_self_nonneg {n : ℕ} (x : Fin n → ℤ) : 0 ≤ x ⬝ᵥ x := by
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

/-- A vector `x : Fin n → ℤ` satisfies `(x, x) = 0` if and only if `x = 0`. -/
theorem dotProduct_self_eq_zero_iff {n : ℕ} (x : Fin n → ℤ) : x ⬝ᵥ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x i * x i :=
      fun i _ ↦ mul_self_nonneg (x i)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
    ext i
    exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))
  · rintro rfl
    simp

/-! ### Lemma `lem31`: `f(a) ≤ 4` and its equality-case structure -/

private theorem sum_dotProduct_sum {n : ℕ} {α : Type*} (s t : Finset α)
    (f g : α → Fin n → ℤ) :
    (∑ x ∈ s, f x) ⬝ᵥ (∑ y ∈ t, g y) = ∑ x ∈ s, ∑ y ∈ t, f x ⬝ᵥ g y := by
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [dotProduct_sum]

private theorem dotProduct_sub_pos_self {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {w a : Fin n → ℤ} (hw : w ∈ M) (ha : a ∈ posSet w) :
    (w - a) ⬝ᵥ (w - a) = 3 := by
  have hsub := sub_pos_of_isTernarySeq (hM.isTernarySeq hw) ha
  rw [hsub.2.1, hM.dotProduct_self hw]
  norm_num

private theorem dotProduct_sub_pos_le_neg_one {n : ℕ} {M K₁ K₂ : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hK₁ : K₁ ∈ quotClasses M) (hK₂ : K₂ ∈ quotClasses M)
    (hne : K₁ ≠ K₂) {w₁ w₂ a : Fin n → ℤ} (ha : a ∈ positions n)
    (hw₁ : w₁ ∈ K₁) (hw₂ : w₂ ∈ K₂) (ha₁ : a ∈ posSet w₁) (ha₂ : a ∈ posSet w₂) :
    (w₁ - a) ⬝ᵥ (w₂ - a) ≤ -1 := by
  have hw₁₂ : w₁ ⬝ᵥ w₂ ≤ 0 := quotClasses_dot_le_zero_of_ne hM hK₁ hK₂ hne hw₁ hw₂
  have hw₁a : w₁ ⬝ᵥ a = 1 := (mem_posSet_iff.mp ha₁).2
  have hw₂a : w₂ ⬝ᵥ a = 1 := (mem_posSet_iff.mp ha₂).2
  have haw₂ : a ⬝ᵥ w₂ = 1 := by rw [dotProduct_comm, hw₂a]
  have haa : a ⬝ᵥ a = 1 := dotProduct_self_of_mem_positions ha
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hw₁a, haw₂, haa]
  linarith

private theorem exists_rep_for_pos {n : ℕ} (M : Finset (Fin n → ℤ)) (a : Fin n → ℤ) :
    ∃ w : Finset (Fin n → ℤ) → Fin n → ℤ,
      ∀ K ∈ (quotClasses M).filter fun K ↦ a ∈ familyPosSet K,
        w K ∈ K ∧ a ∈ posSet (w K) := by
  classical
  refine ⟨fun K ↦ if h : ∃ v ∈ K, a ∈ posSet v then Classical.choose h else 0, ?_⟩
  intro K hK
  have hex : ∃ v ∈ K, a ∈ posSet v :=
    mem_familyPosSet_iff.mp (Finset.mem_filter.mp hK).2
  dsimp only
  split_ifs
  exact Classical.choose_spec hex

private theorem dotProduct_sum_sub_le {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {a : Fin n → ℤ} (ha : a ∈ positions n) {w : Finset (Fin n → ℤ) → Fin n → ℤ}
    (hw : ∀ K ∈ (quotClasses M).filter fun K ↦ a ∈ familyPosSet K,
      w K ∈ K ∧ a ∈ posSet (w K)) :
    (∑ K ∈ (quotClasses M).filter fun K ↦ a ∈ familyPosSet K, (w K - a)) ⬝ᵥ
        (∑ K ∈ (quotClasses M).filter fun K ↦ a ∈ familyPosSet K, (w K - a)) ≤
      (posUsage M a : ℤ) * (4 - (posUsage M a : ℤ)) := by
  set 𝒞 := (quotClasses M).filter fun K ↦ a ∈ familyPosSet K
  have hs : (𝒞.card : ℤ) = (posUsage M a : ℤ) := by rw [posUsage_def]
  rw [sum_dotProduct_sum, ← hs]
  have hrow : ∀ K₁ ∈ 𝒞, ∑ K₂ ∈ 𝒞, (w K₁ - a) ⬝ᵥ (w K₂ - a) ≤ 4 - (𝒞.card : ℤ) := by
    intro K₁ hK₁
    rw [← Finset.add_sum_erase 𝒞 (fun K₂ ↦ (w K₁ - a) ⬝ᵥ (w K₂ - a)) hK₁]
    have hK₁_class : K₁ ∈ quotClasses M := (Finset.mem_filter.mp hK₁).1
    have hw₁ := hw K₁ hK₁
    have hdiag : (w K₁ - a) ⬝ᵥ (w K₁ - a) = 3 :=
      dotProduct_sub_pos_self hM (quotClasses_subset hK₁_class hw₁.1) hw₁.2
    have hoff : ∑ K₂ ∈ 𝒞.erase K₁, (w K₁ - a) ⬝ᵥ (w K₂ - a) ≤ -((𝒞.card : ℤ) - 1) := by
      have hterm :
          ∑ K₂ ∈ 𝒞.erase K₁, (w K₁ - a) ⬝ᵥ (w K₂ - a) ≤
            ∑ _K₂ ∈ 𝒞.erase K₁, (-1 : ℤ) := by
        refine Finset.sum_le_sum fun K₂ hK₂ ↦ ?_
        have hne : K₁ ≠ K₂ := (Finset.ne_of_mem_erase hK₂).symm
        have hK₂𝒞 : K₂ ∈ 𝒞 := Finset.mem_of_mem_erase hK₂
        have hK₂_class : K₂ ∈ quotClasses M := (Finset.mem_filter.mp hK₂𝒞).1
        have hw₂ := hw K₂ hK₂𝒞
        exact dotProduct_sub_pos_le_neg_one hM hK₁_class hK₂_class hne ha
          hw₁.1 hw₂.1 hw₁.2 hw₂.2
      have hcard_erase : ((𝒞.erase K₁).card : ℤ) = (𝒞.card : ℤ) - 1 := by
        have hpos : 1 ≤ 𝒞.card := Finset.card_pos.mpr ⟨K₁, hK₁⟩
        rw [Finset.card_erase_of_mem hK₁]
        omega
      rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at hterm
      linarith
    linarith
  calc
    ∑ K₁ ∈ 𝒞, ∑ K₂ ∈ 𝒞, (w K₁ - a) ⬝ᵥ (w K₂ - a)
        ≤ ∑ _K₁ ∈ 𝒞, (4 - (𝒞.card : ℤ)) := Finset.sum_le_sum hrow
    _ = (𝒞.card : ℤ) * (4 - (𝒞.card : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Every position `a ∈ P` is used by at most `4` equivalence classes, i.e., `f(a) ≤ 4`. -/
theorem posUsage_le_four {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {a : Fin n → ℤ} (ha : a ∈ positions n) : posUsage M a ≤ 4 := by
  obtain ⟨w, hw⟩ := exists_rep_for_pos M a
  set 𝒞 := (quotClasses M).filter fun K ↦ a ∈ familyPosSet K
  have hnonneg : 0 ≤ (∑ K ∈ 𝒞, (w K - a)) ⬝ᵥ (∑ K ∈ 𝒞, (w K - a)) :=
    dotProduct_self_nonneg _
  have hupper := dotProduct_sum_sub_le hM ha hw
  have hprod : 0 ≤ (posUsage M a : ℤ) * (4 - (posUsage M a : ℤ)) := hnonneg.trans hupper
  by_contra hgt
  push Not at hgt
  have h1 : (0 : ℤ) < (posUsage M a : ℤ) := by omega
  have h2 : 4 - (posUsage M a : ℤ) < 0 := by omega
  have hneg : (posUsage M a : ℤ) * (4 - (posUsage M a : ℤ)) < 0 := mul_neg_of_pos_of_neg h1 h2
  omega

/-- Equality-case structure when `f(a) = 4`: any choice of representatives `w K ∈ K` with
`a ∈ p(w K)` across the four classes using `a` satisfies `∑ K, (w K - a) = 0`. -/
theorem sum_sub_eq_zero_of_posUsage_eq_four {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) {a : Fin n → ℤ} (h4 : posUsage M a = 4)
    {w : Finset (Fin n → ℤ) → Fin n → ℤ}
    (hw : ∀ K ∈ (quotClasses M).filter fun K ↦ a ∈ familyPosSet K,
      w K ∈ K ∧ a ∈ posSet (w K)) :
    ∑ K ∈ (quotClasses M).filter fun K ↦ a ∈ familyPosSet K, (w K - a) = 0 := by
  obtain ⟨K, _, haK⟩ := (posUsage_pos_iff M a).mp (by omega : 0 < posUsage M a)
  have ha : a ∈ positions n := familyPosSet_subset_positions K haK
  set 𝒞 := (quotClasses M).filter fun K ↦ a ∈ familyPosSet K
  have hnonneg : 0 ≤ (∑ K ∈ 𝒞, (w K - a)) ⬝ᵥ (∑ K ∈ 𝒞, (w K - a)) :=
    dotProduct_self_nonneg _
  have hupper := dotProduct_sum_sub_le hM ha hw
  rw [h4] at hupper
  have hzero : (∑ K ∈ 𝒞, (w K - a)) ⬝ᵥ (∑ K ∈ 𝒞, (w K - a)) = 0 :=
    le_antisymm (le_trans hupper (by decide)) hnonneg
  exact (dotProduct_self_eq_zero_iff _).mp hzero

/-! ### Lemma `lemheads`, Claim `cla33`, and Lemma `lemsuphead` -/

/-- If two vectors `w₁, w₂ ∈ M` satisfy `(w₁, w₂) = 3` and share a position
`a ∈ p(w₁) ∩ p(w₂)`, then `f(a) ≤ 3`. -/
theorem posUsage_le_three_of_two_in_class {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) {a w₁ w₂ : Fin n → ℤ} (hw₁ : w₁ ∈ M) (hw₂ : w₂ ∈ M)
    (hdot : w₁ ⬝ᵥ w₂ = 3) (ha₁ : a ∈ posSet w₁) (ha₂ : a ∈ posSet w₂) :
    posUsage M a ≤ 3 := by
  have hne : w₁ ≠ w₂ := by
    intro heq
    subst heq
    have h4 := hM.dotProduct_self hw₁
    omega
  have haP : a ∈ positions n := posSet_subset_positions w₁ ha₁
  have hle4 : posUsage M a ≤ 4 := posUsage_le_four hM haP
  by_contra hgt
  push Not at hgt
  have h4 : posUsage M a = 4 := by omega
  set K₀ := classOf M w₁
  have hK₀_class : K₀ ∈ quotClasses M := classOf_mem_quotClasses hw₁
  have hw₁K₀ : w₁ ∈ K₀ := mem_classOf_self hM hw₁
  have hw₂K₀ : w₂ ∈ K₀ := mem_classOf_iff.mpr ⟨hw₂, by omega⟩
  have haK₀ : a ∈ familyPosSet K₀ := mem_familyPosSet_iff.mpr ⟨w₁, hw₁K₀, ha₁⟩
  set 𝒞 := (quotClasses M).filter fun K ↦ a ∈ familyPosSet K
  have hK₀𝒞 : K₀ ∈ 𝒞 := Finset.mem_filter.mpr ⟨hK₀_class, haK₀⟩
  obtain ⟨rep, hrep⟩ := exists_rep_for_pos M a
  classical
  let u₁ : Finset (Fin n → ℤ) → Fin n → ℤ := fun K ↦ if K = K₀ then w₁ else rep K
  let u₂ : Finset (Fin n → ℤ) → Fin n → ℤ := fun K ↦ if K = K₀ then w₂ else rep K
  have hu₁ : ∀ K ∈ 𝒞, u₁ K ∈ K ∧ a ∈ posSet (u₁ K) := by
    intro K hK
    dsimp [u₁]
    split_ifs with heq
    · subst heq; exact ⟨hw₁K₀, ha₁⟩
    · exact hrep K hK
  have hu₂ : ∀ K ∈ 𝒞, u₂ K ∈ K ∧ a ∈ posSet (u₂ K) := by
    intro K hK
    dsimp [u₂]
    split_ifs with heq
    · subst heq; exact ⟨hw₂K₀, ha₂⟩
    · exact hrep K hK
  have hsum₁ := sum_sub_eq_zero_of_posUsage_eq_four hM h4 hu₁
  have hsum₂ := sum_sub_eq_zero_of_posUsage_eq_four hM h4 hu₂
  rw [← Finset.add_sum_erase 𝒞 (fun K ↦ u₁ K - a) hK₀𝒞] at hsum₁
  rw [← Finset.add_sum_erase 𝒞 (fun K ↦ u₂ K - a) hK₀𝒞] at hsum₂
  have herase :
      ∑ K ∈ 𝒞.erase K₀, (u₁ K - a) = ∑ K ∈ 𝒞.erase K₀, (u₂ K - a) := by
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hneK : K ≠ K₀ := Finset.ne_of_mem_erase hK
    simp [u₁, u₂, hneK]
  have hu₁K₀ : u₁ K₀ = w₁ := by simp [u₁]
  have hu₂K₀ : u₂ K₀ = w₂ := by simp [u₂]
  rw [hu₁K₀] at hsum₁
  rw [hu₂K₀, ← herase] at hsum₂
  have hsub_eq : w₁ - a = w₂ - a := by
    have hdiff := congrArg (fun x ↦ x - ∑ K ∈ 𝒞.erase K₀, (u₁ K - a)) (hsum₁.trans hsum₂.symm)
    simpa [add_sub_cancel_right] using hdiff
  exact hne (sub_left_inj.mp hsub_eq)

/-- If `C` is a 5-cluster in `M`, then `f(a) ≤ 3` for every `a ∈ p(C)`. -/
theorem posUsage_le_three_of_mem_fiveCluster {n : ℕ} {M C : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hC : IsFiveCluster M C)
    {a : Fin n → ℤ} (ha : a ∈ familyPosSet C) : posUsage M a ≤ 3 := by
  rcases isFiveCluster_iff.mp hC with ⟨hCM, hC3, h, hhT, hh5, hvh⟩
  have hpos_eq : familyPosSet C = posSet h := hC.familyPosSet_eq hM hhT hh5 hvh
  have ha_h : a ∈ posSet h := hpos_eq ▸ ha
  have hcard_h : (posSet h).card = 5 := by
    have := card_posSet_int_of_isTernarySeq hhT
    omega
  have hcard_erase : ((posSet h).erase a).card = 4 := by
    rw [Finset.card_erase_of_mem ha_h, hcard_h]
  classical
  set C_hit := C.filter fun v ↦ a ∈ posSet v
  set C_miss := C.filter fun v ↦ a ∉ posSet v
  have hmiss_le : C_miss.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro v₁ hv₁ v₂ hv₂
    rcases Finset.mem_filter.mp hv₁ with ⟨hv₁C, hv₁a⟩
    rcases Finset.mem_filter.mp hv₂ with ⟨hv₂C, hv₂a⟩
    have hsub₁ : posSet v₁ ⊆ (posSet h).erase a :=
      Finset.subset_erase.mpr ⟨hC.posSet_subset_head hM hhT hvh hv₁C, hv₁a⟩
    have hsub₂ : posSet v₂ ⊆ (posSet h).erase a :=
      Finset.subset_erase.mpr ⟨hC.posSet_subset_head hM hhT hvh hv₂C, hv₂a⟩
    have hc₁ := hM.card_posSet (hCM hv₁C)
    have hc₂ := hM.card_posSet (hCM hv₂C)
    have heq₁ : posSet v₁ = (posSet h).erase a :=
      Finset.eq_of_subset_of_card_le hsub₁ (by omega)
    have heq₂ : posSet v₂ = (posSet h).erase a :=
      Finset.eq_of_subset_of_card_le hsub₂ (by omega)
    exact eq_of_posSet_subset_of_card_eq_of_isTernarySeq (hM.isTernarySeq (hCM hv₁C))
      (hM.isTernarySeq (hCM hv₂C)) (le_of_eq (heq₁.trans heq₂.symm)) (by omega)
  have hsplit : C_hit.card + C_miss.card = C.card :=
    Finset.card_filter_add_card_filter_not (fun v ↦ a ∈ posSet v)
  have hhit_lt : 1 < C_hit.card := by omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hhit_lt
  rcases Finset.mem_filter.mp hw₁ with ⟨hw₁C, ha₁⟩
  rcases Finset.mem_filter.mp hw₂ with ⟨hw₂C, ha₂⟩
  have hsub₁ := hC.posSet_subset_head hM hhT hvh hw₁C
  have hsub₂ := hC.posSet_subset_head hM hhT hvh hw₂C
  have hunion_le : (posSet w₁ ∪ posSet w₂).card ≤ 5 :=
    hcard_h ▸ Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
  have hinc := Finset.card_union_add_card_inter (posSet w₁) (posSet w₂)
  have hc₁ := hM.card_posSet (hCM hw₁C)
  have hc₂ := hM.card_posSet (hCM hw₂C)
  have hfilt_empty : (posSet w₁).filter (fun b ↦ -b ∈ posSet w₂) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro b hb hneg
    exact neg_not_mem_posSet (hsub₁ hb) (hsub₂ hneg)
  have hdot_calc := dotProduct_eq_card_posSet_sub_of_isTernarySeq
    (hM.isTernarySeq (hCM hw₁C)) (hM.isTernarySeq (hCM hw₂C))
  rw [hfilt_empty, Finset.card_empty] at hdot_calc
  have hdot : w₁ ⬝ᵥ w₂ = 3 := hM.dotProduct_eq_three_of_pos (hCM hw₁C) (hCM hw₂C) hne (by omega)
  exact posUsage_le_three_of_two_in_class hM (hCM hw₁C) (hCM hw₂C) hdot ha₁ ha₂

/-- If `a ∈ p(snakeHead S)` for a snake `S ∈ M / ~`, then `f(a) ≤ 3`. -/
theorem posUsage_le_three_of_mem_snakeHead {n : ℕ} {M S : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hS_class : S ∈ quotClasses M) (hS : IsSnake M S)
    {a : Fin n → ℤ} (ha : a ∈ posSet (snakeHead S)) : posUsage M a ≤ 3 := by
  have hS_sub : S ⊆ M := (isSnake_iff.mp hS).1
  have hS_card : 2 ≤ S.card := (isSnake_iff.mp hS).2.1
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hs := snakeHead_spec hS
  have ha₁ : a ∈ posSet w₁ := hS.posSet_head_subset hM hs.1 hs.2.1 hs.2.2 hw₁ ha
  have ha₂ : a ∈ posSet w₂ := hS.posSet_head_subset hM hs.1 hs.2.1 hs.2.2 hw₂ ha
  have hdot : w₁ ⬝ᵥ w₂ = 3 := quotClasses_pairwise_dot_three hM hS_class hw₁ hw₂ hne
  exact posUsage_le_three_of_two_in_class hM (hS_sub hw₁) (hS_sub hw₂) hdot ha₁ ha₂

/-- If two ternary norm-3 heads `h₁, h₂` satisfy `(h₁, h₂) ≤ -1` and share a position
`a ∈ p(h₁) ∩ p(h₂)`, then their other two positions cancel: `h₁ + h₂ = (2 : ℤ) • a`. -/
theorem add_eq_two_smul_of_compatible_heads {n : ℕ} {h₁ h₂ a : Fin n → ℤ}
    (hh₁ : Combinatorics.IsTernarySeq h₁) (hh₂ : Combinatorics.IsTernarySeq h₂)
    (hh₁3 : h₁ ⬝ᵥ h₁ = 3) (hh₂3 : h₂ ⬝ᵥ h₂ = 3) (hdot : h₁ ⬝ᵥ h₂ ≤ -1)
    (ha₁ : a ∈ posSet h₁) (ha₂ : a ∈ posSet h₂) :
    h₁ + h₂ = (2 : ℤ) • a := by
  have hsub₁ := sub_pos_of_isTernarySeq hh₁ ha₁
  have hsub₂ := sub_pos_of_isTernarySeq hh₂ ha₂
  have haP : a ∈ positions n := posSet_subset_positions h₁ ha₁
  have haa : a ⬝ᵥ a = 1 := dotProduct_self_of_mem_positions haP
  have hh₁a : h₁ ⬝ᵥ a = 1 := (mem_posSet_iff.mp ha₁).2
  have hh₂a : h₂ ⬝ᵥ a = 1 := (mem_posSet_iff.mp ha₂).2
  have hah₂ : a ⬝ᵥ h₂ = 1 := by rw [dotProduct_comm, hh₂a]
  have hcross : (h₁ - a) ⬝ᵥ (h₂ - a) ≤ -2 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hh₁a, hah₂, haa]
    linarith
  have hnorm_sum :
      ((h₁ - a) + (h₂ - a)) ⬝ᵥ ((h₁ - a) + (h₂ - a)) ≤ 0 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (h₂ - a) (h₁ - a),
      hsub₁.2.1, hsub₂.2.1, hh₁3, hh₂3]
    linarith
  have hnonneg : 0 ≤ ((h₁ - a) + (h₂ - a)) ⬝ᵥ ((h₁ - a) + (h₂ - a)) :=
    dotProduct_self_nonneg _
  have hzero : (h₁ - a) + (h₂ - a) = 0 :=
    (dotProduct_self_eq_zero_iff _).mp (by linarith)
  ext i
  have hi := congrFun hzero i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linarith

/-- If two compatible snakes `S₁, S₂ ∈ M / ~` each have cardinality at least `4` and share a
position `a ∈ p(snakeHead S₁) ∩ p(snakeHead S₂)`, then `f(a) = 2`. -/
theorem posUsage_eq_two_of_compatible_snakes {n : ℕ} {M S₁ S₂ : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hS₁_class : S₁ ∈ quotClasses M) (hS₂_class : S₂ ∈ quotClasses M)
    (hcomp : AreCompatibleSnakes M S₁ S₂) (hS₁_4 : 4 ≤ S₁.card) (hS₂_4 : 4 ≤ S₂.card)
    {a : Fin n → ℤ} (ha₁ : a ∈ posSet (snakeHead S₁)) (ha₂ : a ∈ posSet (snakeHead S₂)) :
    posUsage M a = 2 := by
  rcases areCompatibleSnakes_iff.mp hcomp with ⟨hS₁, hS₂, hdot⟩
  have hne : S₁ ≠ S₂ := hcomp.ne
  have hs₁ := snakeHead_spec hS₁
  have hs₂ := snakeHead_spec hS₂
  have hsum : snakeHead S₁ + snakeHead S₂ = (2 : ℤ) • a :=
    add_eq_two_smul_of_compatible_heads hs₁.1 hs₂.1 hs₁.2.1 hs₂.2.1 hdot ha₁ ha₂
  have hnot_mem : ∀ {w : Fin n → ℤ}, w ∈ M → w ∉ S₁ → w ∉ S₂ → a ∉ posSet w := by
    intro w hw hw₁ hw₂ haw
    have hd₁ := snake_nonmember_dot_le_zero hM hS₁_class hS₁ hS₁_4 hw hw₁
    have hd₂ := snake_nonmember_dot_le_zero hM hS₂_class hS₂ hS₂_4 hw hw₂
    have hwa : w ⬝ᵥ a = 1 := (mem_posSet_iff.mp haw).2
    have hadd : w ⬝ᵥ (snakeHead S₁ + snakeHead S₂) = 2 := by
      rw [hsum, dotProduct_smul, hwa]
      norm_num
    rw [dotProduct_add] at hadd
    linarith
  have hS₁_pos : a ∈ familyPosSet S₁ := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
    exact mem_familyPosSet_iff.mpr ⟨v, hv, hS₁.posSet_head_subset hM hs₁.1 hs₁.2.1 hs₁.2.2 hv ha₁⟩
  have hS₂_pos : a ∈ familyPosSet S₂ := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
    exact mem_familyPosSet_iff.mpr ⟨v, hv, hS₂.posSet_head_subset hM hs₂.1 hs₂.2.1 hs₂.2.2 hv ha₂⟩
  have hfilt :
      ((quotClasses M).filter fun K ↦ a ∈ familyPosSet K) = {S₁, S₂} := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hK, haK⟩
      rcases mem_familyPosSet_iff.mp haK with ⟨w, hwK, haw⟩
      by_contra hneither
      push Not at hneither
      have hd₁ := quotClasses_disjoint hM hK hS₁_class hneither.1
      have hd₂ := quotClasses_disjoint hM hK hS₂_class hneither.2
      have hw₁ : w ∉ S₁ := fun h ↦ Finset.disjoint_left.mp hd₁ hwK h
      have hw₂ : w ∉ S₂ := fun h ↦ Finset.disjoint_left.mp hd₂ hwK h
      exact hnot_mem (quotClasses_subset hK hwK) hw₁ hw₂ haw
    · rintro (rfl | rfl)
      · exact ⟨hS₁_class, hS₁_pos⟩
      · exact ⟨hS₂_class, hS₂_pos⟩
  rw [posUsage_def, hfilt, Finset.card_pair hne]

end Papers.arxiv_2606_12178
