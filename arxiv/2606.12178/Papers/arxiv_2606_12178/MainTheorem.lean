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

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2606_12178.Serpentaria
public import Papers.arxiv_2606_12178.ExtremalExample

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completion of the Upper Bound and Main Extremal Theorem

Formalizes Section 4.5 and `Theorem~\ref{bigtheorem}` of Lobatskii and Shubin (`arXiv:2606.12178`)
under standard Lean axioms: orthogonality and balance properties of serpentarium heads,
position-usage bounds `f(a) ≤ 3` on `P₁` and `f(a) = 2` on `P₂` with
`|P₁| + 2|P₂| = 24`, inequalities `\eqref{eq4}` and `\eqref{eq5}` giving
`|M| ≤ 8n - 48` for `n > 309`, and exact asymptotic maximum `8n - 48`.

## Main declarations

- `serpentarium_head_dot_eq_neg_one`, `serpentarium_sum_heads_eq_zero`,
  `serpentarium_card_head_pos_eq_neg`, `serpentarium_nonmember_dot_eq_zero`,
  `serpentarium_other_snake_head_dot_eq_zero`: serpentarium head properties.
- `headOncePositions`, `headMultPositions`, `posUsage_le_three_of_mem_headOncePositions`,
  `posUsage_eq_two_of_mem_headMultPositions`, `card_headOnce_add_two_mul_card_headMult`:
  head-position sets and double counting.
- `card_add_twentyFour_le_sum_posUsage`, `sum_posUsage_le_eight_mul_sub_twentyFour`,
  `card_le_eight_mul_sub_fortyEight`, `isSuitable_iff_forbid_one_two`,
  `bigtheorem_upper_bound`, `bigtheorem`, `isGreatest_card_isSuitable`,
  `sSup_card_isSuitable_eq`: final upper bound and main theorem.

## Source correspondence

`eng_main.tex`, lines 96, 102–104 and Section 4.5 (lines 375–470):
- Line 96: `isSuitable_iff_forbid_one_two`.
- `\label{lemserp}` (lines 377–413): `serpentarium_head_dot_eq_neg_one`,
  `serpentarium_sum_heads_eq_zero`, `serpentarium_card_head_pos_eq_neg`,
  `serpentarium_nonmember_dot_eq_zero`, `serpentarium_other_snake_head_dot_eq_zero`.
- `\eqref{eq4}` (lines 415–418): `card_add_twentyFour_le_sum_posUsage`.
- `\label{lemserpent}` (lines 420–456): `headOncePositions`, `headMultPositions`,
  `posUsage_le_three_of_mem_headOncePositions`, `posUsage_eq_two_of_mem_headMultPositions`,
  `card_heads_eq_two_of_mem_headMultPositions`.
- Line 458 and `\eqref{eq5}` (lines 458–462): `card_headOnce_add_two_mul_card_headMult`,
  `sum_posUsage_le_eight_mul_sub_twentyFour`.
- `\label{bigtheorem}` (lines 102–104, 464–470): `card_le_eight_mul_sub_fortyEight`,
  `bigtheorem_upper_bound`, `bigtheorem`, `isGreatest_card_isSuitable`,
  `sSup_card_isSuitable_eq`.

## Formalization Notes

None for Section 4.5 or the main theorem.
-/

public section

namespace Papers.arxiv_2606_12178

/-! ### Properties of serpentarium heads -/

private theorem mem_snakeClasses_of_mem_serpentarium {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} (h𝒮 : IsSerpentarium M 𝒮)
    {S : Finset (Fin n → ℤ)} (hS : S ∈ 𝒮) : S ∈ snakeClasses M :=
  mem_snakeClasses_iff.mpr
    ⟨(isSerpentarium_iff.mp h𝒮).1 hS, ((isSerpentarium_iff.mp h𝒮).2.2.1 S hS).1⟩

private theorem serpentarium_heads_card {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M) (h𝒮 : IsSerpentarium M 𝒮) :
    (𝒮.image snakeHead).card = 4 := by
  rw [Finset.card_image_of_injOn]
  · exact (isSerpentarium_iff.mp h𝒮).2.1
  · intro S₁ hS₁ S₂ hS₂ heq
    exact hM.eq_of_snakeHead_eq (mem_snakeClasses_of_mem_serpentarium h𝒮 hS₁)
      (mem_snakeClasses_of_mem_serpentarium h𝒮 hS₂) heq

private theorem serpentarium_head_dot_self {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} (h𝒮 : IsSerpentarium M 𝒮) {h : Fin n → ℤ}
    (hh : h ∈ 𝒮.image snakeHead) : h ⬝ᵥ h = 3 := by
  rcases Finset.mem_image.mp hh with ⟨S, hS, rfl⟩
  exact (snakeHead_spec ((isSerpentarium_iff.mp h𝒮).2.2.1 S hS).1).2.1

private theorem serpentarium_heads_sum_and_dot {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M) (h𝒮 : IsSerpentarium M 𝒮) :
    ∑ h ∈ 𝒮.image snakeHead, h = 0 ∧
      ∀ h₁ ∈ 𝒮.image snakeHead, ∀ h₂ ∈ 𝒮.image snakeHead, h₁ ≠ h₂ → h₁ ⬝ᵥ h₂ = -1 := by
  set ℋ := 𝒮.image snakeHead
  have hcard : ℋ.card = 4 := serpentarium_heads_card hM h𝒮
  have hpair := (isSerpentarium_iff.mp h𝒮).2.2.2
  have hoff_le : ∀ h₁ ∈ ℋ, ∀ h₂ ∈ ℋ, h₁ ≠ h₂ → h₁ ⬝ᵥ h₂ ≤ -1 := fun h₁ hh₁ h₂ hh₂ hne ↦ by
    rcases Finset.mem_image.mp hh₁ with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp hh₂ with ⟨S₂, hS₂, rfl⟩
    exact (areCompatibleSnakes_iff.mp (hpair hS₁ hS₂ (fun heq ↦ hne (by rw [heq])))).2.2
  have hrow_le : ∀ h₁ ∈ ℋ, ∑ h₂ ∈ ℋ, h₁ ⬝ᵥ h₂ ≤ 0 := fun h₁ hh₁ ↦ by
    rw [← Finset.add_sum_erase ℋ (fun h₂ ↦ h₁ ⬝ᵥ h₂) hh₁, serpentarium_head_dot_self h𝒮 hh₁]
    have hsum_le := Finset.sum_le_sum fun h₂ (hh₂ : h₂ ∈ ℋ.erase h₁) ↦
      hoff_le h₁ hh₁ h₂ (Finset.mem_of_mem_erase hh₂) (Finset.ne_of_mem_erase hh₂).symm
    have herase : (ℋ.erase h₁).card = 3 := by rw [Finset.card_erase_of_mem hh₁, hcard]
    rw [Finset.sum_const, nsmul_eq_mul, herase] at hsum_le; norm_num at hsum_le; linarith
  have hdot_expand :
      (∑ h ∈ ℋ, h) ⬝ᵥ (∑ h ∈ ℋ, h) = ∑ h₁ ∈ ℋ, ∑ h₂ ∈ ℋ, h₁ ⬝ᵥ h₂ := by
    rw [sum_dotProduct]; exact Finset.sum_congr rfl fun h₁ _ ↦ dotProduct_sum h₁ ℋ id
  have htot_zero : (∑ h ∈ ℋ, h) ⬝ᵥ (∑ h ∈ ℋ, h) = 0 := le_antisymm
    (by rw [hdot_expand]; simpa using Finset.sum_le_sum hrow_le) (dotProduct_self_nonneg _)
  have hrow_zero : ∀ h₁ ∈ ℋ, ∑ h₂ ∈ ℋ, h₁ ⬝ᵥ h₂ = 0 := by
    have hneg : ∑ h₁ ∈ ℋ, -(∑ h₂ ∈ ℋ, h₁ ⬝ᵥ h₂) = 0 := by
      rw [Finset.sum_neg_distrib, ← hdot_expand, htot_zero, neg_zero]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun h₁ hh₁ ↦
      neg_nonneg.mpr (hrow_le h₁ hh₁)).mp hneg
    exact fun h₁ hh₁ ↦ neg_eq_zero.mp (hall h₁ hh₁)
  refine ⟨(dotProduct_self_eq_zero_iff _).mp htot_zero, fun h₁ hh₁ h₂ hh₂ hne ↦ ?_⟩
  have hr := hrow_zero h₁ hh₁
  rw [← Finset.add_sum_erase ℋ (fun h ↦ h₁ ⬝ᵥ h) hh₁, serpentarium_head_dot_self h𝒮 hh₁] at hr
  have herase : (ℋ.erase h₁).card = 3 := by rw [Finset.card_erase_of_mem hh₁, hcard]
  have hgap : ∑ h ∈ ℋ.erase h₁, (-(h₁ ⬝ᵥ h) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, herase]
    norm_num; linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun h hh ↦ by
    have := hoff_le h₁ hh₁ h (Finset.mem_of_mem_erase hh) (Finset.ne_of_mem_erase hh).symm
    linarith).mp hgap
  linarith [hall h₂ (Finset.mem_erase.mpr ⟨hne.symm, hh₂⟩)]

/-- Distinct snake heads in a serpentarium have inner product `-1`. -/
theorem serpentarium_head_dot_eq_neg_one {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M) (h𝒮 : IsSerpentarium M 𝒮)
    {h₁ h₂ : Fin n → ℤ} (hh₁ : h₁ ∈ 𝒮.image snakeHead) (hh₂ : h₂ ∈ 𝒮.image snakeHead)
    (hne : h₁ ≠ h₂) : h₁ ⬝ᵥ h₂ = -1 :=
  (serpentarium_heads_sum_and_dot hM h𝒮).2 h₁ hh₁ h₂ hh₂ hne

/-- The heads of the snakes in a serpentarium sum to zero. -/
theorem serpentarium_sum_heads_eq_zero {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M) (h𝒮 : IsSerpentarium M 𝒮) :
    ∑ h ∈ 𝒮.image snakeHead, h = 0 :=
  (serpentarium_heads_sum_and_dot hM h𝒮).1

private theorem ternary_dot_mem_pos_eq_sub {n : ℕ} {h a : Fin n → ℤ}
    (hh : Combinatorics.IsTernarySeq h) (ha : a ∈ positions n) :
    h ⬝ᵥ a = (if a ∈ posSet h then (1 : ℤ) else 0) - if -a ∈ posSet h then 1 else 0 := by
  rcases mem_positions_iff_exists.mp ha with ⟨i, rfl | rfl⟩
  · simp only [dotProduct_unitPos_right, unitPos_mem_posSet_iff, neg_unitPos_mem_posSet_iff]
    rcases Combinatorics.isTernarySeq_iff.mp hh i with hi | hi | hi <;> simp [hi]
  · simp only [dotProduct_neg_unitPos_right, neg_neg, neg_unitPos_mem_posSet_iff,
      unitPos_mem_posSet_iff]
    rcases Combinatorics.isTernarySeq_iff.mp hh i with hi | hi | hi <;> simp [hi]

/-- Every position `a ∈ P` and its opposite `-a` appear in equally many heads of a
serpentarium. -/
theorem serpentarium_card_head_pos_eq_neg {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M) (h𝒮 : IsSerpentarium M 𝒮)
    {a : Fin n → ℤ} (ha : a ∈ positions n) :
    ((𝒮.image snakeHead).filter fun h ↦ a ∈ posSet h).card =
      ((𝒮.image snakeHead).filter fun h ↦ -a ∈ posSet h).card := by
  set ℋ := 𝒮.image snakeHead
  have hsnakes := (isSerpentarium_iff.mp h𝒮).2.2.1
  have hsum0 : (∑ h ∈ ℋ, h) ⬝ᵥ a = 0 := by
    rw [serpentarium_sum_heads_eq_zero hM h𝒮, zero_dotProduct]
  rw [sum_dotProduct] at hsum0
  have hrew : ∑ h ∈ ℋ, h ⬝ᵥ a = ∑ h ∈ ℋ,
      ((if a ∈ posSet h then (1 : ℤ) else 0) - if -a ∈ posSet h then 1 else 0) := by
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rcases Finset.mem_image.mp hh with ⟨S, hS, rfl⟩
    exact ternary_dot_mem_pos_eq_sub (snakeHead_spec (hsnakes S hS).1).1 ha
  rw [hrew, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at hsum0; omega

private theorem dotProduct_eq_zero_of_mem_serpentarium_heads_of_le_zero {n : ℕ}
    {M : Finset (Fin n → ℤ)} {𝒮 : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮 : IsSerpentarium M 𝒮) {x : Fin n → ℤ}
    (hle : ∀ h ∈ 𝒮.image snakeHead, x ⬝ᵥ h ≤ 0) :
    ∀ h ∈ 𝒮.image snakeHead, x ⬝ᵥ h = 0 := by
  set ℋ := 𝒮.image snakeHead
  have hsum0 : ∑ h ∈ ℋ, x ⬝ᵥ h = 0 := by
    rw [← dotProduct_sum, serpentarium_sum_heads_eq_zero hM h𝒮, dotProduct_zero]
  have hneg : ∑ h ∈ ℋ, -(x ⬝ᵥ h) = 0 := by rw [Finset.sum_neg_distrib, hsum0, neg_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun h hh ↦ neg_nonneg.mpr (hle h hh)).mp hneg
  exact fun h hh ↦ neg_eq_zero.mp (hall h hh)

/-- Every vector in `M` outside all snakes of a serpentarium is orthogonal to every head of that
serpentarium. -/
theorem serpentarium_nonmember_dot_eq_zero {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M) (h𝒮 : IsSerpentarium M 𝒮)
    {h : Fin n → ℤ} (hh : h ∈ 𝒮.image snakeHead) {v : Fin n → ℤ} (hv : v ∈ M)
    (hv𝒮 : ∀ S ∈ 𝒮, v ∉ S) : v ⬝ᵥ h = 0 := by
  have hsub := (isSerpentarium_iff.mp h𝒮).1
  have hsnakes := (isSerpentarium_iff.mp h𝒮).2.2.1
  refine dotProduct_eq_zero_of_mem_serpentarium_heads_of_le_zero hM h𝒮 (fun h' hh' ↦ ?_) h hh
  rcases Finset.mem_image.mp hh' with ⟨S, hS, rfl⟩
  exact snake_nonmember_dot_le_zero hM (hsub hS) (hsnakes S hS).1 (hsnakes S hS).2 hv (hv𝒮 S hS)

/-- The head of any snake `Sᵢ` of cardinality at least `4` outside a serpentarium is orthogonal
to every head of that serpentarium. -/
theorem serpentarium_other_snake_head_dot_eq_zero {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M) (h𝒮 : IsSerpentarium M 𝒮)
    {Sᵢ : Finset (Fin n → ℤ)} (hSᵢ_class : Sᵢ ∈ quotClasses M) (hSᵢ : IsSnake M Sᵢ)
    (hSᵢ_not : Sᵢ ∉ 𝒮) (hSᵢ_card : 4 ≤ Sᵢ.card) {h : Fin n → ℤ}
    (hh : h ∈ 𝒮.image snakeHead) : snakeHead Sᵢ ⬝ᵥ h = 0 := by
  have hsub := (isSerpentarium_iff.mp h𝒮).1
  have hsnakes := (isSerpentarium_iff.mp h𝒮).2.2.1
  refine dotProduct_eq_zero_of_mem_serpentarium_heads_of_le_zero hM h𝒮 (fun h' hh' ↦ ?_) h hh
  rcases Finset.mem_image.mp hh' with ⟨S, hS, rfl⟩
  have hdisj := quotClasses_disjoint hM hSᵢ_class (hsub hS) (fun heq ↦ hSᵢ_not (heq ▸ hS))
  by_contra hgt; push Not at hgt
  have hpos_map : Sᵢ.image (fun w ↦ -(w - snakeHead Sᵢ)) ⊆ posSet (snakeHead S) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨w, hwSᵢ, rfl⟩
    have hwh_le := snake_nonmember_dot_le_zero hM (hsub hS) (hsnakes S hS).1 (hsnakes S hS).2
      ((isSnake_iff.mp hSᵢ).1 hwSᵢ) (fun hwS ↦ Finset.disjoint_left.mp hdisj hwSᵢ hwS)
    obtain ⟨a, haP, _, _, hw_eq⟩ := hSᵢ.mem_eq_head_add hM hwSᵢ
    rw [show w - snakeHead Sᵢ = a from by rw [hw_eq]; simp]
    rw [hw_eq, add_dotProduct] at hwh_le
    have ha_le : snakeHead S ⬝ᵥ a ≤ -1 := by rw [dotProduct_comm]; linarith
    rw [ternary_dot_mem_pos_eq_sub (snakeHead_spec (hsnakes S hS).1).1 haP] at ha_le
    by_contra hnot; split_ifs at ha_le <;> omega
  have hcard_le := Finset.card_le_card hpos_map
  rw [Finset.card_image_of_injective _ (fun _ _ heq ↦ sub_left_inj.mp (neg_inj.mp heq)),
    (hsnakes S hS).1.card_posSet_snakeHead] at hcard_le
  omega

/-! ### Head position sets and usage bounds -/

/-- The set `P₁` of positions appearing in the head of exactly one snake from `𝒮₁ ∪ 𝒮₂`. -/
noncomputable def headOncePositions {n : ℕ}
    (𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))) : Finset (Fin n → ℤ) :=
  (positions n).filter fun a ↦
    (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).card = 1

theorem headOncePositions_def {n : ℕ} (𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))) :
    headOncePositions 𝒮₁ 𝒮₂ = (positions n).filter fun a ↦
      (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).card = 1 := by rfl

@[simp] theorem mem_headOncePositions_iff {n : ℕ}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} {a : Fin n → ℤ} :
    a ∈ headOncePositions 𝒮₁ 𝒮₂ ↔ a ∈ positions n ∧
      (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).card = 1 := by
  rw [headOncePositions_def, Finset.mem_filter]

theorem headOncePositions_subset_positions {n : ℕ} (𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))) :
    headOncePositions 𝒮₁ 𝒮₂ ⊆ positions n := by
  rw [headOncePositions_def]; exact Finset.filter_subset _ _

/-- The set `P₂` of positions appearing in the heads of at least two snakes from `𝒮₁ ∪ 𝒮₂`. -/
noncomputable def headMultPositions {n : ℕ}
    (𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))) : Finset (Fin n → ℤ) :=
  (positions n).filter fun a ↦
    2 ≤ (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).card

theorem headMultPositions_def {n : ℕ} (𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))) :
    headMultPositions 𝒮₁ 𝒮₂ = (positions n).filter fun a ↦
      2 ≤ (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).card := by rfl

@[simp] theorem mem_headMultPositions_iff {n : ℕ}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} {a : Fin n → ℤ} :
    a ∈ headMultPositions 𝒮₁ 𝒮₂ ↔ a ∈ positions n ∧
      2 ≤ (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).card := by
  rw [headMultPositions_def, Finset.mem_filter]

theorem headMultPositions_subset_positions {n : ℕ} (𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))) :
    headMultPositions 𝒮₁ 𝒮₂ ⊆ positions n := by
  rw [headMultPositions_def]; exact Finset.filter_subset _ _

theorem disjoint_headOncePositions_headMultPositions {n : ℕ}
    (𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))) :
    Disjoint (headOncePositions 𝒮₁ 𝒮₂) (headMultPositions 𝒮₁ 𝒮₂) := by
  rw [Finset.disjoint_left]; intro a ha₁ ha₂
  rw [mem_headOncePositions_iff] at ha₁; rw [mem_headMultPositions_iff] at ha₂; omega

/-- Every position used in exactly one head of `𝒮₁ ∪ 𝒮₂` is used by at most `3` equivalence
classes in `M / ~`. -/
theorem posUsage_le_three_of_mem_headOncePositions {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂)
    {a : Fin n → ℤ} (ha : a ∈ headOncePositions 𝒮₁ 𝒮₂) : posUsage M a ≤ 3 := by
  have hcard1 := (mem_headOncePositions_iff.mp ha).2
  obtain ⟨h, hh⟩ : (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases Finset.mem_filter.mp hh with ⟨hh_img, hah⟩
  rcases Finset.mem_image.mp hh_img with ⟨S, hS, rfl⟩
  rcases Finset.mem_union.mp hS with hS₁ | hS₂
  · exact posUsage_le_three_of_mem_snakeHead hM ((isSerpentarium_iff.mp h𝒮₁).1 hS₁)
      ((isSerpentarium_iff.mp h𝒮₁).2.2.1 S hS₁).1 hah
  · exact posUsage_le_three_of_mem_snakeHead hM ((isSerpentarium_iff.mp h𝒮₂).1 hS₂)
      ((isSerpentarium_iff.mp h𝒮₂).2.2.1 S hS₂).1 hah

private theorem disjoint_serpentarium_heads {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) :
    Disjoint (𝒮₁.image snakeHead) (𝒮₂.image snakeHead) := by
  rw [Finset.disjoint_left]; intro h hh₁ hh₂
  rcases Finset.mem_image.mp hh₁ with ⟨S₁, hS₁, rfl⟩
  rcases Finset.mem_image.mp hh₂ with ⟨S₂, hS₂, heq⟩
  have heqS : S₁ = S₂ := hM.eq_of_snakeHead_eq (mem_snakeClasses_of_mem_serpentarium h𝒮₁ hS₁)
    (mem_snakeClasses_of_mem_serpentarium h𝒮₂ hS₂) heq.symm
  exact Finset.disjoint_left.mp hdisj hS₁ (heqS ▸ hS₂)

private theorem card_union_heads_filter {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) (a : Fin n → ℤ) :
    (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).card =
      ((𝒮₁.image snakeHead).filter fun h ↦ a ∈ posSet h).card +
        ((𝒮₂.image snakeHead).filter fun h ↦ a ∈ posSet h).card := by
  rw [Finset.image_union, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun h hh₁ hh₂ ↦ Finset.disjoint_left.mp
    (disjoint_serpentarium_heads hM h𝒮₁ h𝒮₂ hdisj)
    (Finset.mem_filter.mp hh₁).1 (Finset.mem_filter.mp hh₂).1

private theorem card_head_filter_le_two_of_serp {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {a : Fin n → ℤ}
    (h2 : 2 ≤ ((𝒮₁.image snakeHead).filter fun h ↦ a ∈ posSet h).card) :
    (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).card ≤ 2 := by
  obtain ⟨h₁, hh₁F, h₂, hh₂F, hne⟩ := Finset.one_lt_card.mp (by omega : 1 <
    ((𝒮₁.image snakeHead).filter fun h ↦ a ∈ posSet h).card)
  rcases Finset.mem_filter.mp hh₁F with ⟨hh₁_img, ha₁⟩
  rcases Finset.mem_filter.mp hh₂F with ⟨hh₂_img, ha₂⟩
  rcases Finset.mem_image.mp hh₁_img with ⟨S₁, hS₁, rfl⟩
  rcases Finset.mem_image.mp hh₂_img with ⟨S₂, hS₂, rfl⟩
  have hs₁ := snakeHead_spec ((isSerpentarium_iff.mp h𝒮₁).2.2.1 S₁ hS₁).1
  have hs₂ := snakeHead_spec ((isSerpentarium_iff.mp h𝒮₁).2.2.1 S₂ hS₂).1
  have hsum := add_eq_two_smul_of_compatible_heads hs₁.1 hs₂.1 hs₁.2.1 hs₂.2.1
    (by linarith [serpentarium_head_dot_eq_neg_one hM h𝒮₁ hh₁_img hh₂_img hne]) ha₁ ha₂
  have hsub : (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h) ⊆
      {snakeHead S₁, snakeHead S₂} := by
    intro h₃ hh₃; rcases Finset.mem_filter.mp hh₃ with ⟨hh₃_img, ha₃⟩
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hsum_dot : (snakeHead S₁ + snakeHead S₂) ⬝ᵥ h₃ = 2 := by
      rw [hsum, smul_dotProduct, smul_eq_mul, dotProduct_comm, (mem_posSet_iff.mp ha₃).2]
      norm_num
    rcases Finset.mem_image.mp hh₃_img with ⟨S₃, hS₃, rfl⟩
    rcases Finset.mem_union.mp hS₃ with hS₃₁ | hS₃₂
    · have hS₃_img := Finset.mem_image_of_mem snakeHead hS₃₁
      have hd₁ := serpentarium_head_dot_eq_neg_one hM h𝒮₁ hh₁_img hS₃_img (Ne.symm hnot.1)
      have hd₂ := serpentarium_head_dot_eq_neg_one hM h𝒮₁ hh₂_img hS₃_img (Ne.symm hnot.2)
      rw [add_dotProduct, hd₁, hd₂] at hsum_dot; omega
    · have hS₃_not : S₃ ∉ 𝒮₁ := fun hm ↦ Finset.disjoint_left.mp hdisj hm hS₃₂
      have hS₃_info := (isSerpentarium_iff.mp h𝒮₂).2.2.1 S₃ hS₃₂
      have hd₁ := serpentarium_other_snake_head_dot_eq_zero hM h𝒮₁
        ((isSerpentarium_iff.mp h𝒮₂).1 hS₃₂) hS₃_info.1 hS₃_not hS₃_info.2 hh₁_img
      have hd₂ := serpentarium_other_snake_head_dot_eq_zero hM h𝒮₁
        ((isSerpentarium_iff.mp h𝒮₂).1 hS₃₂) hS₃_info.1 hS₃_not hS₃_info.2 hh₂_img
      rw [add_dotProduct, dotProduct_comm (snakeHead S₁), dotProduct_comm (snakeHead S₂),
        hd₁, hd₂] at hsum_dot; omega
  exact (Finset.card_le_card hsub).trans (Finset.card_pair hne).le

/-- Every position in `headMultPositions 𝒮₁ 𝒮₂` lies in the heads of exactly `2` snakes from
`𝒮₁ ∪ 𝒮₂`. -/
theorem card_heads_eq_two_of_mem_headMultPositions {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {a : Fin n → ℤ} (ha : a ∈ headMultPositions 𝒮₁ 𝒮₂) :
    (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).card = 2 := by
  have hge := (mem_headMultPositions_iff.mp ha).2
  have hsplit := card_union_heads_filter hM h𝒮₁ h𝒮₂ hdisj a
  have hle : (((𝒮₁ ∪ 𝒮₂).image snakeHead).filter fun h ↦ a ∈ posSet h).card ≤ 2 := by
    by_cases h1 : 2 ≤ ((𝒮₁.image snakeHead).filter fun h ↦ a ∈ posSet h).card
    · exact card_head_filter_le_two_of_serp hM h𝒮₁ h𝒮₂ hdisj h1
    · by_cases h2 : 2 ≤ ((𝒮₂.image snakeHead).filter fun h ↦ a ∈ posSet h).card
      · rw [Finset.union_comm]; exact card_head_filter_le_two_of_serp hM h𝒮₂ h𝒮₁ hdisj.symm h2
      · omega
  omega

private theorem posUsage_eq_two_of_same_serp {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M) (h𝒮 : IsSerpentarium M 𝒮)
    {a : Fin n → ℤ} (h2 : 2 ≤ ((𝒮.image snakeHead).filter fun h ↦ a ∈ posSet h).card) :
    posUsage M a = 2 := by
  obtain ⟨h₁, hh₁, h₂, hh₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 <
    ((𝒮.image snakeHead).filter fun h ↦ a ∈ posSet h).card)
  rcases Finset.mem_filter.mp hh₁ with ⟨hh₁_img, ha₁⟩
  rcases Finset.mem_filter.mp hh₂ with ⟨hh₂_img, ha₂⟩
  rcases Finset.mem_image.mp hh₁_img with ⟨S₁, hS₁, rfl⟩
  rcases Finset.mem_image.mp hh₂_img with ⟨S₂, hS₂, rfl⟩
  exact posUsage_eq_two_of_compatible_snakes hM ((isSerpentarium_iff.mp h𝒮).1 hS₁)
    ((isSerpentarium_iff.mp h𝒮).1 hS₂)
    ((isSerpentarium_iff.mp h𝒮).2.2.2 hS₁ hS₂ (fun heq ↦ hne (by rw [heq])))
    ((isSerpentarium_iff.mp h𝒮).2.2.1 S₁ hS₁).2 ((isSerpentarium_iff.mp h𝒮).2.2.1 S₂ hS₂).2
    ha₁ ha₂

private theorem not_mem_other_serp_of_unique_head {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂) (hdisj : Disjoint 𝒮₁ 𝒮₂)
    {S₁ S₅ : Finset (Fin n → ℤ)} (hS₁ : S₁ ∈ 𝒮₁) (hS₅ : S₅ ∈ 𝒮₂) {a v : Fin n → ℤ}
    (ha₁ : a ∈ posSet (snakeHead S₁)) (ha₅ : a ∈ posSet (snakeHead S₅))
    (hcard1 : ((𝒮₁.image snakeHead).filter fun h ↦ a ∈ posSet h).card = 1)
    (hvM : v ∈ M) (hav : a ∈ posSet v) (hv_not1 : v ∉ S₁) : ∀ S ∈ 𝒮₁, v ∉ S := by
  rintro S hS hvS
  have hne_S₁ : S ≠ S₁ := fun heq ↦ hv_not1 (heq ▸ hvS)
  have hh₁F : snakeHead S₁ ∈ (𝒮₁.image snakeHead).filter fun h ↦ a ∈ posSet h :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem snakeHead hS₁, ha₁⟩
  have ha_not_h : a ∉ posSet (snakeHead S) := fun hah ↦ by
    have heq_h : snakeHead S = snakeHead S₁ := Finset.card_le_one.mp hcard1.le _
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem snakeHead hS, hah⟩) _ hh₁F
    exact hne_S₁ (hM.eq_of_snakeHead_eq (mem_snakeClasses_of_mem_serpentarium h𝒮₁ hS)
      (mem_snakeClasses_of_mem_serpentarium h𝒮₁ hS₁) heq_h)
  have hSn := ((isSerpentarium_iff.mp h𝒮₁).2.2.1 S hS).1
  obtain ⟨b, hbP, hbh, hbnh, hv_eq⟩ := hSn.mem_eq_head_add hM hvS
  have hpos_v : posSet v = insert b (posSet (snakeHead S)) := by
    rw [hv_eq]; exact (add_pos_of_isTernarySeq (snakeHead_spec hSn).1 hbP hbh hbnh).2.2
  rw [hpos_v, Finset.mem_insert] at hav
  rcases hav with rfl | hah
  · have hv_not_𝒮₂ : ∀ T ∈ 𝒮₂, v ∉ T := fun T hT hvT ↦
      Finset.disjoint_left.mp (quotClasses_disjoint hM ((isSerpentarium_iff.mp h𝒮₁).1 hS)
        ((isSerpentarium_iff.mp h𝒮₂).1 hT) (fun heq ↦ Finset.disjoint_left.mp hdisj hS
          (heq ▸ hT))) hvS hvT
    have hh₅_img := Finset.mem_image_of_mem snakeHead hS₅
    have hv5 := serpentarium_nonmember_dot_eq_zero hM h𝒮₂ hh₅_img hvM hv_not_𝒮₂
    have hSh5 := serpentarium_other_snake_head_dot_eq_zero hM h𝒮₂
      ((isSerpentarium_iff.mp h𝒮₁).1 hS) hSn (fun hm ↦ Finset.disjoint_left.mp hdisj hS hm)
      ((isSerpentarium_iff.mp h𝒮₁).2.2.1 S hS).2 hh₅_img
    rw [hv_eq, add_dotProduct, hSh5, dotProduct_comm a, (mem_posSet_iff.mp ha₅).2] at hv5; omega
  · exact absurd hah ha_not_h

private theorem cross_serpentaria_linear_comb {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂) (hdisj : Disjoint 𝒮₁ 𝒮₂)
    {S₁ S₅ : Finset (Fin n → ℤ)} (hS₁ : S₁ ∈ 𝒮₁) (hS₅ : S₅ ∈ 𝒮₂)
    {h₂ h₆ a : Fin n → ℤ} (haP : a ∈ positions n)
    (ha₁ : a ∈ posSet (snakeHead S₁)) (ha₅ : a ∈ posSet (snakeHead S₅))
    (hh₂_img : h₂ ∈ 𝒮₁.image snakeHead) (ha₂ : -a ∈ posSet h₂)
    (hh₆_img : h₆ ∈ 𝒮₂.image snakeHead) (ha₆ : -a ∈ posSet h₆) :
    snakeHead S₁ + snakeHead S₅ - h₂ - h₆ = (4 : ℤ) • a := by
  have hh₁_img := Finset.mem_image_of_mem snakeHead hS₁
  have hh₅_img := Finset.mem_image_of_mem snakeHead hS₅
  have h12 := serpentarium_head_dot_eq_neg_one hM h𝒮₁ hh₁_img hh₂_img
    (fun heq ↦ neg_not_mem_posSet (heq ▸ ha₁) ha₂)
  have h56 := serpentarium_head_dot_eq_neg_one hM h𝒮₂ hh₅_img hh₆_img
    (fun heq ↦ neg_not_mem_posSet (heq ▸ ha₅) ha₆)
  have hcross : ∀ {hA hB : Fin n → ℤ},
      hA ∈ 𝒮₁.image snakeHead → hB ∈ 𝒮₂.image snakeHead → hA ⬝ᵥ hB = 0 := fun hhA hhB ↦ by
    rcases Finset.mem_image.mp hhB with ⟨SB, hSB, rfl⟩
    have hSB_info := (isSerpentarium_iff.mp h𝒮₂).2.2.1 SB hSB
    rw [dotProduct_comm]
    exact serpentarium_other_snake_head_dot_eq_zero hM h𝒮₁ ((isSerpentarium_iff.mp h𝒮₂).1 hSB)
      hSB_info.1 (fun hm ↦ Finset.disjoint_left.mp hdisj hm hSB) hSB_info.2 hhA
  have h15 := hcross hh₁_img hh₅_img; have h16 := hcross hh₁_img hh₆_img
  have h25 := hcross hh₂_img hh₅_img; have h26 := hcross hh₂_img hh₆_img
  have h11 := serpentarium_head_dot_self h𝒮₁ hh₁_img
  have h55 := serpentarium_head_dot_self h𝒮₂ hh₅_img
  have h22 := serpentarium_head_dot_self h𝒮₁ hh₂_img
  have h66 := serpentarium_head_dot_self h𝒮₂ hh₆_img
  have haa := dotProduct_self_of_mem_positions haP
  have h1a := (mem_posSet_iff.mp ha₁).2; have h5a := (mem_posSet_iff.mp ha₅).2
  have h2a : h₂ ⬝ᵥ a = -1 := by linarith [(mem_posSet_iff.mp ha₂).2, dotProduct_neg h₂ a]
  have h6a : h₆ ⬝ᵥ a = -1 := by linarith [(mem_posSet_iff.mp ha₆).2, dotProduct_neg h₆ a]
  set d := snakeHead S₁ + snakeHead S₅ - h₂ - h₆ - (4 : ℤ) • a
  have dh1 : d ⬝ᵥ snakeHead S₁ = 0 := by
    simp only [d, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (snakeHead S₅), dotProduct_comm h₂, dotProduct_comm h₆,
      dotProduct_comm a]; linarith
  have dh5 : d ⬝ᵥ snakeHead S₅ = 0 := by
    simp only [d, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm h₆, dotProduct_comm a]; linarith
  have dh2 : d ⬝ᵥ h₂ = 0 := by
    simp only [d, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (snakeHead S₅), dotProduct_comm h₆, dotProduct_comm a]; linarith
  have dh6 : d ⬝ᵥ h₆ = 0 := by
    simp only [d, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm a h₆]; linarith
  have da : d ⬝ᵥ a = 0 := by
    simp only [d, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
  have dd : d ⬝ᵥ d = 0 := by
    change d ⬝ᵥ (snakeHead S₁ + snakeHead S₅ - h₂ - h₆ - (4 : ℤ) • a) = 0
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff d).mp dd)

private theorem posUsage_eq_two_of_cross_serpentaria {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂) (hdisj : Disjoint 𝒮₁ 𝒮₂)
    {a : Fin n → ℤ} (haP : a ∈ positions n)
    (hcard1 : ((𝒮₁.image snakeHead).filter fun h ↦ a ∈ posSet h).card = 1)
    (hcard2 : ((𝒮₂.image snakeHead).filter fun h ↦ a ∈ posSet h).card = 1) :
    posUsage M a = 2 := by
  obtain ⟨h₁, hh₁F⟩ := Finset.card_pos.mp (by omega : 0 <
    ((𝒮₁.image snakeHead).filter fun h ↦ a ∈ posSet h).card)
  obtain ⟨h₅, hh₅F⟩ := Finset.card_pos.mp (by omega : 0 <
    ((𝒮₂.image snakeHead).filter fun h ↦ a ∈ posSet h).card)
  rcases Finset.mem_filter.mp hh₁F with ⟨hh₁_img, ha₁⟩
  rcases Finset.mem_filter.mp hh₅F with ⟨hh₅_img, ha₅⟩
  rcases Finset.mem_image.mp hh₁_img with ⟨S₁, hS₁, rfl⟩
  rcases Finset.mem_image.mp hh₅_img with ⟨S₅, hS₅, rfl⟩
  obtain ⟨h₂, hh₂F⟩ : ((𝒮₁.image snakeHead).filter fun h ↦ -a ∈ posSet h).Nonempty := by
    rw [← Finset.card_pos, ← serpentarium_card_head_pos_eq_neg hM h𝒮₁ haP]; omega
  obtain ⟨h₆, hh₆F⟩ : ((𝒮₂.image snakeHead).filter fun h ↦ -a ∈ posSet h).Nonempty := by
    rw [← Finset.card_pos, ← serpentarium_card_head_pos_eq_neg hM h𝒮₂ haP]; omega
  rcases Finset.mem_filter.mp hh₂F with ⟨hh₂_img, ha₂⟩
  rcases Finset.mem_filter.mp hh₆F with ⟨hh₆_img, ha₆⟩
  have hd0 := cross_serpentaria_linear_comb hM h𝒮₁ h𝒮₂ hdisj hS₁ hS₅ haP ha₁ ha₅
    hh₂_img ha₂ hh₆_img ha₆
  have hS₁_class := (isSerpentarium_iff.mp h𝒮₁).1 hS₁
  have hS₅_class := (isSerpentarium_iff.mp h𝒮₂).1 hS₅
  have hne_S : S₁ ≠ S₅ := fun heq ↦ Finset.disjoint_left.mp hdisj hS₁ (heq ▸ hS₅)
  have hmem_pos : ∀ {𝒮 : Finset (Finset (Fin n → ℤ))} (h𝒮 : IsSerpentarium M 𝒮)
      {S : Finset (Fin n → ℤ)} (hS : S ∈ 𝒮), a ∈ posSet (snakeHead S) → a ∈ familyPosSet S :=
    fun {𝒮} h𝒮 {S} hS haS ↦ by
      obtain ⟨v, hv⟩ := (Finset.card_pos (s := S)).mp
        (by have := ((isSerpentarium_iff.mp h𝒮).2.2.1 S hS).2; omega)
      have hs := ((isSerpentarium_iff.mp h𝒮).2.2.1 S hS).1
      exact mem_familyPosSet_iff.mpr ⟨v, hv, hs.posSet_head_subset hM (snakeHead_spec hs).1
        (snakeHead_spec hs).2.1 (snakeHead_spec hs).2.2 hv haS⟩
  have hfilt : ((quotClasses M).filter fun K ↦ a ∈ familyPosSet K) = {S₁, S₅} := by
    ext K; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hK, haK⟩; by_contra hneither; push Not at hneither
      rcases mem_familyPosSet_iff.mp haK with ⟨v, hvK, hav⟩
      have hvM : v ∈ M := quotClasses_subset hK hvK
      have hv_not1 : v ∉ S₁ := fun hv1 ↦
        Finset.disjoint_left.mp (quotClasses_disjoint hM hK hS₁_class hneither.1) hvK hv1
      have hv_not5 : v ∉ S₅ := fun hv5 ↦
        Finset.disjoint_left.mp (quotClasses_disjoint hM hK hS₅_class hneither.2) hvK hv5
      have hnot_S₁ := not_mem_other_serp_of_unique_head hM h𝒮₁ h𝒮₂ hdisj hS₁ hS₅ ha₁ ha₅
        hcard1 hvM hav hv_not1
      have hnot_S₂ := not_mem_other_serp_of_unique_head hM h𝒮₂ h𝒮₁ hdisj.symm hS₅ hS₁ ha₅ ha₁
        hcard2 hvM hav hv_not5
      have hv1 := serpentarium_nonmember_dot_eq_zero hM h𝒮₁ hh₁_img hvM hnot_S₁
      have hv2 := serpentarium_nonmember_dot_eq_zero hM h𝒮₁ hh₂_img hvM hnot_S₁
      have hv5 := serpentarium_nonmember_dot_eq_zero hM h𝒮₂ hh₅_img hvM hnot_S₂
      have hv6 := serpentarium_nonmember_dot_eq_zero hM h𝒮₂ hh₆_img hvM hnot_S₂
      have hcomb : v ⬝ᵥ (snakeHead S₁ + snakeHead S₅ - h₂ - h₆) = 0 := by
        simp only [dotProduct_sub, dotProduct_add]; linarith
      rw [hd0, dotProduct_smul, smul_eq_mul, (mem_posSet_iff.mp hav).2] at hcomb; omega
    · rintro (rfl | rfl)
      · exact ⟨hS₁_class, hmem_pos h𝒮₁ hS₁ ha₁⟩
      · exact ⟨hS₅_class, hmem_pos h𝒮₂ hS₅ ha₅⟩
  rw [posUsage_def, hfilt, Finset.card_pair hne_S]

/-- Every position used in at least two heads of `𝒮₁ ∪ 𝒮₂` is used by exactly `2` equivalence
classes in `M / ~`. -/
theorem posUsage_eq_two_of_mem_headMultPositions {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {a : Fin n → ℤ} (ha : a ∈ headMultPositions 𝒮₁ 𝒮₂) :
    posUsage M a = 2 := by
  have haP := (mem_headMultPositions_iff.mp ha).1
  have hcard2 := card_heads_eq_two_of_mem_headMultPositions hM h𝒮₁ h𝒮₂ hdisj ha
  rw [card_union_heads_filter hM h𝒮₁ h𝒮₂ hdisj a] at hcard2
  by_cases h1 : 2 ≤ ((𝒮₁.image snakeHead).filter fun h ↦ a ∈ posSet h).card
  · exact posUsage_eq_two_of_same_serp hM h𝒮₁ h1
  · by_cases h2 : 2 ≤ ((𝒮₂.image snakeHead).filter fun h ↦ a ∈ posSet h).card
    · exact posUsage_eq_two_of_same_serp hM h𝒮₂ h2
    · exact posUsage_eq_two_of_cross_serpentaria hM h𝒮₁ h𝒮₂ hdisj haP (by omega) (by omega)

/-- Double-counting the `24` incidences between positions and the `8` snake heads of two disjoint
serpentaria gives `|P₁| + 2|P₂| = 24`. -/
theorem card_headOnce_add_two_mul_card_headMult {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) :
    (headOncePositions 𝒮₁ 𝒮₂).card + 2 * (headMultPositions 𝒮₁ 𝒮₂).card = 24 := by
  set ℋ := (𝒮₁ ∪ 𝒮₂).image snakeHead
  let c : (Fin n → ℤ) → ℕ := fun a ↦ (ℋ.filter fun h ↦ a ∈ posSet h).card
  have hℋ_card : ℋ.card = 8 := by
    dsimp only [ℋ]; rw [Finset.image_union, Finset.card_union_of_disjoint
        (disjoint_serpentarium_heads hM h𝒮₁ h𝒮₂ hdisj),
      serpentarium_heads_card hM h𝒮₁, serpentarium_heads_card hM h𝒮₂]
  have hdc : ∑ a ∈ positions n, c a = 24 := by
    have hlhs : ∑ a ∈ positions n, c a =
        ∑ a ∈ positions n, ∑ h ∈ ℋ, if a ∈ posSet h then 1 else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by dsimp only [c]; rw [Finset.card_filter]
    have hrhs : ∑ h ∈ ℋ, (posSet h).card =
        ∑ h ∈ ℋ, ∑ a ∈ positions n, if a ∈ posSet h then 1 else 0 :=
      Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (posSet_subset_positions h)]
    have hconst : ∑ h ∈ ℋ, (posSet h).card = ∑ _h ∈ ℋ, 3 := Finset.sum_congr rfl fun h hh ↦ by
      rcases Finset.mem_image.mp hh with ⟨S, hS, rfl⟩
      rcases Finset.mem_union.mp hS with hS₁ | hS₂
      · exact ((isSerpentarium_iff.mp h𝒮₁).2.2.1 S hS₁).1.card_posSet_snakeHead
      · exact ((isSerpentarium_iff.mp h𝒮₂).2.2.1 S hS₂).1.card_posSet_snakeHead
    rw [hlhs, Finset.sum_comm, ← hrhs, hconst, Finset.sum_const, smul_eq_mul, hℋ_card]
  set P₁ := headOncePositions 𝒮₁ 𝒮₂; set P₂ := headMultPositions 𝒮₁ 𝒮₂
  have hsub : P₁ ∪ P₂ ⊆ positions n := Finset.union_subset
    (headOncePositions_subset_positions 𝒮₁ 𝒮₂) (headMultPositions_subset_positions 𝒮₁ 𝒮₂)
  have hsplit := Finset.sum_sdiff hsub (f := c)
  have hrest : ∑ a ∈ positions n \ (P₁ ∪ P₂), c a = 0 := Finset.sum_eq_zero fun a ha ↦ by
    rcases Finset.mem_sdiff.mp ha with ⟨haP, ha_not⟩
    rw [Finset.mem_union, not_or] at ha_not
    have hne1 : c a ≠ 1 := fun h1 ↦ ha_not.1 (mem_headOncePositions_iff.mpr ⟨haP, h1⟩)
    have hlt2 : ¬ 2 ≤ c a := fun h2 ↦ ha_not.2 (mem_headMultPositions_iff.mpr ⟨haP, h2⟩); omega
  have hP₁ : ∑ a ∈ P₁, c a = P₁.card := by
    rw [Finset.sum_congr rfl fun a ha ↦ (mem_headOncePositions_iff.mp ha).2,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hP₂ : ∑ a ∈ P₂, c a = 2 * P₂.card := by
    rw [Finset.sum_congr rfl fun a ha ↦
        card_heads_eq_two_of_mem_headMultPositions hM h𝒮₁ h𝒮₂ hdisj ha,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_union (disjoint_headOncePositions_headMultPositions 𝒮₁ 𝒮₂),
    hrest, zero_add, hP₁, hP₂] at hsplit
  omega

/-! ### Final upper bound and main theorem -/

/-- Lower bound on total position usage from two disjoint serpentaria: `|M| + 24 ≤ ∑ a, f(a)`. -/
theorem card_add_twentyFour_le_sum_posUsage {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) :
    (M.card : ℤ) + 24 ≤ ∑ a ∈ positions n, (posUsage M a : ℤ) := by
  have hsub : 𝒮₁ ∪ 𝒮₂ ⊆ snakeClasses M := fun S hS ↦ (Finset.mem_union.mp hS).elim
    (mem_snakeClasses_of_mem_serpentarium h𝒮₁) (mem_snakeClasses_of_mem_serpentarium h𝒮₂)
  have h8 : 8 ≤ (snakeClasses M).card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, (isSerpentarium_iff.mp h𝒮₁).2.1,
      (isSerpentarium_iff.mp h𝒮₂).2.1] at hle
    exact hle
  have hlower := sum_posUsage_ge_card_add hM
  have h8z : (8 : ℤ) ≤ ((snakeClasses M).card : ℤ) := by exact_mod_cast h8
  linarith

/-- Upper bound on total position usage from two disjoint serpentaria: `∑ a, f(a) ≤ 8n - 24`. -/
theorem sum_posUsage_le_eight_mul_sub_twentyFour {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ))} (hM : IsSuitable M)
    (h𝒮₁ : IsSerpentarium M 𝒮₁) (h𝒮₂ : IsSerpentarium M 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) :
    ∑ a ∈ positions n, (posUsage M a : ℤ) ≤ 8 * (n : ℤ) - 24 := by
  set P₁ := headOncePositions 𝒮₁ 𝒮₂
  set P₂ := headMultPositions 𝒮₁ 𝒮₂
  have hsub : P₁ ∪ P₂ ⊆ positions n := Finset.union_subset
    (headOncePositions_subset_positions 𝒮₁ 𝒮₂) (headMultPositions_subset_positions 𝒮₁ 𝒮₂)
  have hsplit := Finset.sum_sdiff hsub (f := posUsage M)
  have hdisjP := disjoint_headOncePositions_headMultPositions 𝒮₁ 𝒮₂
  have hrest : ∑ a ∈ positions n \ (P₁ ∪ P₂), posUsage M a ≤
      4 * (positions n \ (P₁ ∪ P₂)).card := by
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum fun a
      (ha : a ∈ positions n \ (P₁ ∪ P₂)) ↦ posUsage_le_four hM (Finset.sdiff_subset ha)
  have hP₁ : ∑ a ∈ P₁, posUsage M a ≤ 3 * P₁.card := by
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using
      Finset.sum_le_sum fun a ha ↦ posUsage_le_three_of_mem_headOncePositions hM h𝒮₁ h𝒮₂ ha
  have hP₂ : ∑ a ∈ P₂, posUsage M a = 2 * P₂.card := by
    rw [Finset.sum_congr rfl fun a ha ↦
        posUsage_eq_two_of_mem_headMultPositions hM h𝒮₁ h𝒮₂ hdisj ha,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_split : (positions n \ (P₁ ∪ P₂)).card + P₁.card + P₂.card = 2 * n := by
    rw [Finset.card_sdiff_of_subset hsub, add_assoc, ← Finset.card_union_of_disjoint hdisjP,
      Nat.sub_add_cancel (Finset.card_le_card hsub), card_positions]
  have h24 := card_headOnce_add_two_mul_card_headMult hM h𝒮₁ h𝒮₂ hdisj
  dsimp only [P₁, P₂] at hsplit hrest hP₁ hP₂ hcard_split
  rw [Finset.sum_union hdisjP] at hsplit
  have hnat : ∑ a ∈ positions n, posUsage M a + 24 ≤ 8 * n := by omega
  have hz : (∑ a ∈ positions n, (posUsage M a : ℤ)) + 24 ≤ 8 * (n : ℤ) := by exact_mod_cast hnat
  linarith

/-- For every `n > 309`, every suitable family `M ⊂ {0, ±1}^n` has cardinality at most
`8n - 48`. -/
theorem card_le_eight_mul_sub_fortyEight {n : ℕ} (hn : 309 < n) {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) : (M.card : ℤ) ≤ 8 * (n : ℤ) - 48 := by
  by_cases hcard : (M.card : ℤ) ≤ 8 * (n : ℤ) - 48
  · exact hcard
  · obtain ⟨𝒮₁, 𝒮₂, h𝒮₁, h𝒮₂, hdisj⟩ := exists_two_disjoint_serpentaria hn hM (by omega)
    have hlow := card_add_twentyFour_le_sum_posUsage hM h𝒮₁ h𝒮₂ hdisj
    have hup := sum_posUsage_le_eight_mul_sub_twentyFour hM h𝒮₁ h𝒮₂ hdisj
    linarith

/-- For ternary families whose vectors each have `4` nonzero coordinates, forbidding distinct
pairwise inner products `1` and `2` is equivalent to `IsSuitable M`. -/
theorem isSuitable_iff_forbid_one_two {n : ℕ} {M : Finset (Fin n → ℤ)} :
    IsSuitable M ↔
      (∀ m ∈ M, Combinatorics.IsTernarySeq m ∧ (vecSupp m).card = 4) ∧
        (∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≠ m₂ → m₁ ⬝ᵥ m₂ ≠ 1 ∧ m₁ ⬝ᵥ m₂ ≠ 2) := by
  rw [isSuitable_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun m hm ↦ ?_, fun m₁ hm₁ m₂ hm₂ hne ↦ ?_⟩
    · have ht := (h1 m hm).1
      have hcard := dotProduct_self_eq_card_vecSupp_of_isTernarySeq ht
      rw [(h1 m hm).2] at hcard
      exact ⟨ht, by omega⟩
    · have hmem := h2 m₁ hm₁ m₂ hm₂ hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun m hm ↦ ?_, fun m₁ hm₁ m₂ hm₂ hne ↦ ?_⟩
    · have ht := (h1 m hm).1
      have hcard := dotProduct_self_eq_card_vecSupp_of_isTernarySeq ht
      rw [(h1 m hm).2] at hcard
      exact ⟨ht, hcard⟩
    · have hm₁T := (h1 m₁ hm₁).1
      have hm₂T := (h1 m₂ hm₂).1
      have hc₁ : (posSet m₁).card = 4 := by
        rw [card_posSet_of_isTernarySeq hm₁T, (h1 m₁ hm₁).2]
      have hc₂ : (posSet m₂).card = 4 := by
        rw [card_posSet_of_isTernarySeq hm₂T, (h1 m₂ hm₂).2]
      have hdot := dotProduct_eq_card_posSet_sub_of_isTernarySeq hm₁T hm₂T
      have hle_inter : (posSet m₁ ∩ posSet m₂).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans hc₁.le
      have hle_opp : ((posSet m₁).filter fun a ↦ -a ∈ posSet m₂).card ≤ 4 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans hc₁.le
      have hne4 : m₁ ⬝ᵥ m₂ ≠ 4 := fun h4 ↦ by
        have hself : m₁ ⬝ᵥ m₁ = 4 := by
          rw [dotProduct_self_eq_card_vecSupp_of_isTernarySeq hm₁T, (h1 m₁ hm₁).2]; norm_num
        have hsub := card_inter_posSet_eq_of_dot_eq_self_of_isTernarySeq hm₁T hm₂T
          (h4.trans hself.symm)
        exact hne (eq_of_posSet_subset_of_card_eq_of_isTernarySeq hm₁T hm₂T hsub (by omega))
      obtain ⟨hf1, hf2⟩ := h2 m₁ hm₁ m₂ hm₂ hne
      have hbounds : -4 ≤ m₁ ⬝ᵥ m₂ ∧ m₁ ⬝ᵥ m₂ ≤ 3 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega

/-- Asymptotic upper bound: there exists `n₀` such that for all `n ≥ n₀`, every suitable
family `M ⊂ {0, ±1}^n` satisfies `|M| ≤ 8n - 48`. -/
theorem bigtheorem_upper_bound :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : Finset (Fin n → ℤ),
      IsSuitable M → (M.card : ℤ) ≤ 8 * (n : ℤ) - 48 :=
  ⟨310, fun _ hn _ hM ↦ card_le_eight_mul_sub_fortyEight (by omega) hM⟩

/-- For all sufficiently large `n`, there exists a suitable family of cardinality `8n - 48` and
no suitable family has cardinality strictly exceeding `8n - 48`. -/
theorem bigtheorem :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∃ M : Finset (Fin n → ℤ), IsSuitable M ∧ M.card = 8 * n - 48) ∧
        (∀ M : Finset (Fin n → ℤ), IsSuitable M → M.card ≤ 8 * n - 48) := by
  refine ⟨310, fun n hn ↦ ⟨exists_isSuitable_card_eq (by omega), fun M hM ↦ ?_⟩⟩
  have hle := card_le_eight_mul_sub_fortyEight (by omega : 309 < n) hM
  omega

/-- For all sufficiently large `n`, `8n - 48` is the greatest cardinality of a suitable family
in `{0, ±1}^n`. -/
theorem isGreatest_card_isSuitable :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      IsGreatest {k : ℕ | ∃ M : Finset (Fin n → ℤ), IsSuitable M ∧ M.card = k} (8 * n - 48) := by
  obtain ⟨n₀, hn₀⟩ := bigtheorem
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hex, hup⟩ := hn₀ n hn
  exact ⟨hex, fun k ⟨M, hM, hk⟩ ↦ hk ▸ hup M hM⟩

/-- For all sufficiently large `n`, the supremum of cardinalities of suitable families in
`{0, ±1}^n` equals `8n - 48`. -/
theorem sSup_card_isSuitable_eq :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      sSup {k : ℕ | ∃ M : Finset (Fin n → ℤ), IsSuitable M ∧ M.card = k} = 8 * n - 48 := by
  obtain ⟨n₀, hn₀⟩ := isGreatest_card_isSuitable
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).csSup_eq⟩

end Papers.arxiv_2606_12178
