module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Denis Paliy, Rafał Wrona,
   "Short Proofs for the Minimum Number of Determined Circles", arXiv:2610.18918 (v1),
   https://arxiv.org/abs/2610.18918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18918.Inversion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eight-Point Extremal Lower Bound

Formalization of the lower bound `C(P) ≥ 17` for admissible eight-point planar configurations in
Erdős Problem 506 under standard Lean axioms, via the seven-point three-point line lemma and
unit-radius planar inversion.

## Main declarations

- **Seven-point three-point line lemma**:
  `Papers.arxiv_2610_18918.linesThroughWithCount`,
  `Papers.arxiv_2610_18918.linesThroughWithCount_def`,
  `Papers.arxiv_2610_18918.mem_linesThroughWithCount_iff`,
  `Papers.arxiv_2610_18918.seven_points_three_point_lines`.
- **Eight-point lower bound**:
  `Papers.arxiv_2610_18918.not_collinear_of_mem_sphere`,
  `Papers.arxiv_2610_18918.eight_points_determinedCirclesCount_ge`.

## Source correspondence

`main_.tex` (`arXiv:2610.18918v1`, Section 2):

- Seven-point lemma:
  `linesThroughWithCount`, `seven_points_three_point_lines`.
- Eight-point lower bound (`\eqref{eq:count}`, `\eqref{eq:bounds}`):
  `eight_points_determinedCirclesCount_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18918

open AffineSubspace

/-! ### Part 1: Seven-point lemma -/

section SevenPoints

/-- Determined planar lines of `Q` passing through `x` and containing `k` points of `Q`. -/
noncomputable def linesThroughWithCount
    (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical exact (determinedLines Q).filter fun ℓ ↦ x ∈ ℓ ∧ linePointCount Q ℓ = k

/-- Definitional unfolding of `linesThroughWithCount`. -/
theorem linesThroughWithCount_def
    (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      x ∈ ℓ ∧ linePointCount Q ℓ = k] :
    linesThroughWithCount Q x k =
      (determinedLines Q).filter fun ℓ ↦ x ∈ ℓ ∧ linePointCount Q ℓ = k := by
  classical
  dsimp only [linesThroughWithCount]
  congr 1

/-- Membership characterization for `linesThroughWithCount Q x k`. -/
@[simp, grind =]
theorem mem_linesThroughWithCount_iff
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ linesThroughWithCount Q x k ↔
      ℓ ∈ determinedLines Q ∧ x ∈ ℓ ∧ linePointCount Q ℓ = k := by
  classical
  rw [linesThroughWithCount_def, Finset.mem_filter]

private lemma sum_determinedLines_choose_two
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∑ ℓ ∈ determinedLines Q, (linePointCount Q ℓ).choose 2 = Q.card.choose 2 := by
  classical
  let f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    fun ℓ ↦ (Q.filter (· ∈ ℓ)).powersetCard 2
  have hbi : (determinedLines Q).biUnion f = Q.powersetCard 2 := by
    ext e
    rw [Finset.mem_biUnion, Finset.mem_powersetCard]
    constructor
    · rintro ⟨ℓ, _, he⟩
      rw [Finset.mem_powersetCard] at he
      exact ⟨he.1.trans (Finset.filter_subset _ _), he.2⟩
    · rintro ⟨heQ, he2⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
      have haQ : a ∈ Q := heQ (Finset.mem_insert_self a {b})
      have hbQ : b ∈ Q := heQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      let ℓ := affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))
      have hℓ_det : ℓ ∈ determinedLines Q := by
        rw [mem_determinedLines_iff]
        refine ⟨isPlanarLine_affineSpan_pair hab, ?_⟩
        rw [linePointCount_def]
        have hsub : ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ Q.filter (· ∈ ℓ) := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> rw [hz]
          · exact Finset.mem_filter.mpr ⟨haQ, left_mem_affineSpan_pair ℝ a b⟩
          · exact Finset.mem_filter.mpr ⟨hbQ, right_mem_affineSpan_pair ℝ a b⟩
        exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
      refine ⟨ℓ, hℓ_det, Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, Finset.card_pair hab⟩⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> rw [hz]
      · exact Finset.mem_filter.mpr ⟨haQ, left_mem_affineSpan_pair ℝ a b⟩
      · exact Finset.mem_filter.mpr ⟨hbQ, right_mem_affineSpan_pair ℝ a b⟩
  have hdisj : Set.PairwiseDisjoint
      (determinedLines Q : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) f := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    change Disjoint (f ℓ₁) (f ℓ₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_powersetCard] at he₁ he₂
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he₁.2
    have ha₁ : a ∈ ℓ₁ := (Finset.mem_filter.mp (he₁.1 (Finset.mem_insert_self a {b}))).2
    have hb₁ : b ∈ ℓ₁ :=
      (Finset.mem_filter.mp (he₁.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).2
    have ha₂ : a ∈ ℓ₂ := (Finset.mem_filter.mp (he₂.1 (Finset.mem_insert_self a {b}))).2
    have hb₂ : b ∈ ℓ₂ :=
      (Finset.mem_filter.mp (he₂.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).2
    exact hne ((mem_determinedLines_iff.mp hℓ₁).1.eq_of_mem_of_mem
      (mem_determinedLines_iff.mp hℓ₂).1 hab ha₁ hb₁ ha₂ hb₂)
  have hcard_bi := Finset.card_biUnion hdisj
  dsimp only [f] at hcard_bi
  rw [hbi, Finset.card_powersetCard] at hcard_bi
  symm
  refine hcard_bi.trans (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  rw [Finset.card_powersetCard, linePointCount_def]

private lemma sum_linesThrough_pointCount_sub_one
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ Q)
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦ q ∈ ℓ] :
    ∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ q ∈ ℓ), (linePointCount Q ℓ - 1) = Q.card - 1 := by
  classical
  let Lq := (determinedLines Q).filter (fun ℓ ↦ q ∈ ℓ)
  let g : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun ℓ ↦ (Q.erase q).filter (· ∈ ℓ)
  have hbi : Lq.biUnion g = Q.erase q := by
    ext x
    rw [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨ℓ, _, hx⟩
      exact Finset.mem_erase.mp (Finset.mem_filter.mp hx).1
    · rintro ⟨hxq, hxQ⟩
      let ℓ := affineSpan ℝ ({q, x} : Set (EuclideanSpace ℝ (Fin 2)))
      have hℓ_det : ℓ ∈ determinedLines Q := by
        rw [mem_determinedLines_iff]
        refine ⟨isPlanarLine_affineSpan_pair hxq.symm, ?_⟩
        rw [linePointCount_def]
        have hsub : ({q, x} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ Q.filter (· ∈ ℓ) := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> rw [hz]
          · exact Finset.mem_filter.mpr ⟨hq, left_mem_affineSpan_pair ℝ q x⟩
          · exact Finset.mem_filter.mpr ⟨hxQ, right_mem_affineSpan_pair ℝ q x⟩
        exact (Finset.card_pair hxq.symm).symm.trans_le (Finset.card_le_card hsub)
      refine ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ_det, left_mem_affineSpan_pair ℝ q x⟩, ?_⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hxq, hxQ⟩, right_mem_affineSpan_pair ℝ q x⟩
  have hdisj : Set.PairwiseDisjoint
      (Lq : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) g := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    change Disjoint (g ℓ₁) (g ℓ₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter, Finset.mem_erase] at hx₁ hx₂
    rw [Finset.mem_coe, Finset.mem_filter] at hℓ₁ hℓ₂
    exact hne ((mem_determinedLines_iff.mp hℓ₁.1).1.eq_of_mem_of_mem
      (mem_determinedLines_iff.mp hℓ₂.1).1 hx₁.1.1.symm hℓ₁.2 hx₁.2 hℓ₂.2 hx₂.2)
  have hcard_bi := Finset.card_biUnion hdisj
  rw [hbi, Finset.card_erase_of_mem hq] at hcard_bi
  symm
  refine hcard_bi.trans (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  have hqℓ : q ∈ ℓ := (Finset.mem_filter.mp hℓ).2
  have hsub : (Q.erase q).filter (· ∈ ℓ) = (Q.filter (· ∈ ℓ)).erase q := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  dsimp only [g]
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hq, hqℓ⟩), linePointCount_def]

private lemma not_collinear_of_card_eq_seven
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : Q.card = 7)
    (hle3 : ∀ ℓ ∈ determinedLines Q, linePointCount Q ℓ ≤ 3) :
    ¬ Collinear ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  obtain ⟨ℓ, hℓ, hsub⟩ := (collinear_iff_exists_isPlanarLine _).mp hcol
  have hcnt : linePointCount Q ℓ = 7 := by
    classical
    have hfilt : Q.filter (· ∈ ℓ) = Q := Finset.filter_true_of_mem fun x hx ↦ hsub hx
    rw [linePointCount_def, hfilt, hcard]
  have hℓ_det : ℓ ∈ determinedLines Q := mem_determinedLines_iff.mpr ⟨hℓ, by omega⟩
  have := hle3 ℓ hℓ_det
  omega

private lemma le_one_of_pairwise_meet_in
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hL : L ⊆ determinedLines Q)
    (hmeet : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ∃ q ∈ Q, q ∈ ℓ₁ ∧ q ∈ ℓ₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Q)
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦ x ∈ ℓ] :
    (L.filter (fun ℓ ↦ x ∈ ℓ)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
  rw [Finset.mem_filter] at hℓ₁ hℓ₂
  by_contra hne
  obtain ⟨q, hqQ, hq₁, hq₂⟩ := hmeet ℓ₁ hℓ₁.1 ℓ₂ hℓ₂.1 hne
  have hxq : x ≠ q := fun h ↦ hx (h ▸ hqQ)
  exact hne ((mem_determinedLines_iff.mp (hL hℓ₁.1)).1.eq_of_mem_of_mem
    (mem_determinedLines_iff.mp (hL hℓ₂.1)).1 hxq hℓ₁.2 hq₁ hℓ₂.2 hq₂)

/-- Seven planar points with no four collinear determine at most six three-point lines, and
at equality every point outside the configuration lies on at most one two-point line and at most
one three-point line. -/
theorem seven_points_three_point_lines
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : Q.card = 7)
    (hle3 : ∀ ℓ ∈ determinedLines Q, linePointCount Q ℓ ≤ 3) :
    lineMultiplicityCount Q 3 ≤ 6 ∧
      (lineMultiplicityCount Q 3 = 6 →
        ∀ x ∉ Q,
          (linesThroughWithCount Q x 2).card ≤ 1 ∧
          (linesThroughWithCount Q x 3).card ≤ 1) := by
  classical
  have hnc : ¬ Collinear ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))) :=
    not_collinear_of_card_eq_seven hcard hle3
  have h23 : ∀ ℓ ∈ determinedLines Q, linePointCount Q ℓ = 2 ∨ linePointCount Q ℓ = 3 := by
    intro ℓ hℓ
    have h2 := (mem_determinedLines_iff.mp hℓ).2
    have h3 := hle3 ℓ hℓ
    omega
  let L₂ := (determinedLines Q).filter fun ℓ ↦ linePointCount Q ℓ = 2
  let L₃ := (determinedLines Q).filter fun ℓ ↦ linePointCount Q ℓ = 3
  have ht2_def : lineMultiplicityCount Q 2 = L₂.card := lineMultiplicityCount_def Q 2
  have ht3_def : lineMultiplicityCount Q 3 = L₃.card := lineMultiplicityCount_def Q 3
  have hdisj23 : Disjoint L₂ L₃ := by
    rw [Finset.disjoint_left]
    intro ℓ h2 h3
    rw [Finset.mem_filter] at h2 h3
    omega
  have hunion23 : L₂ ∪ L₃ = determinedLines Q := by
    ext ℓ
    simp only [L₂, L₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases h23 ℓ h with h2 | h3
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h3⟩
  have hsum21 : L₂.card + 3 * L₃.card = 21 := by
    have hsum := sum_determinedLines_choose_two Q
    rw [hcard] at hsum
    have h21 : (7 : ℕ).choose 2 = 21 := rfl
    have hc2 : (2 : ℕ).choose 2 = 1 := rfl
    have hc3 : (3 : ℕ).choose 2 = 3 := rfl
    rw [h21, ← hunion23, Finset.sum_union hdisj23] at hsum
    have hs2 : ∑ ℓ ∈ L₂, (linePointCount Q ℓ).choose 2 = L₂.card := by
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2, hc2],
        Finset.sum_const, smul_eq_mul, mul_one]
    have hs3 : ∑ ℓ ∈ L₃, (linePointCount Q ℓ).choose 2 = 3 * L₃.card := by
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2, hc3],
        Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨ℓ₀, hℓ₀_det, hℓ₀_cnt⟩ := exists_ordinaryLine_of_not_collinear hnc
  have ht2_pos : 1 ≤ L₂.card :=
    Finset.card_pos.mpr ⟨ℓ₀, Finset.mem_filter.mpr ⟨hℓ₀_det, hℓ₀_cnt⟩⟩
  have hle6 : lineMultiplicityCount Q 3 ≤ 6 := by rw [ht3_def]; omega
  refine ⟨hle6, fun ht3 x hx ↦ ?_⟩
  rw [ht3_def] at ht3
  have ht2 : L₂.card = 3 := by omega
  have hdeg_rel : ∀ q ∈ Q,
      (linesThroughWithCount Q q 2).card + 2 * (linesThroughWithCount Q q 3).card = 6 := by
    intro q hq
    have hsum := sum_linesThrough_pointCount_sub_one hq
    rw [hcard] at hsum
    let Lq := (determinedLines Q).filter (fun ℓ ↦ q ∈ ℓ)
    let Lq2 := Lq.filter fun ℓ ↦ linePointCount Q ℓ = 2
    let Lq3 := Lq.filter fun ℓ ↦ linePointCount Q ℓ = 3
    have hLq2 : Lq2 = linesThroughWithCount Q q 2 := by
      ext ℓ
      rw [mem_linesThroughWithCount_iff, Finset.mem_filter, Finset.mem_filter]
      tauto
    have hLq3 : Lq3 = linesThroughWithCount Q q 3 := by
      ext ℓ
      rw [mem_linesThroughWithCount_iff, Finset.mem_filter, Finset.mem_filter]
      tauto
    have hdisj_q : Disjoint Lq2 Lq3 := by
      rw [Finset.disjoint_left]
      intro ℓ h2 h3
      rw [Finset.mem_filter] at h2 h3
      omega
    have hunion_q : Lq2 ∪ Lq3 = Lq := by
      ext ℓ
      simp only [Lq2, Lq3, Lq, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · rintro ⟨hdet, hqℓ⟩
        rcases h23 ℓ hdet with h2 | h3
        · exact Or.inl ⟨⟨hdet, hqℓ⟩, h2⟩
        · exact Or.inr ⟨⟨hdet, hqℓ⟩, h3⟩
    change ∑ ℓ ∈ Lq, (linePointCount Q ℓ - 1) = 7 - 1 at hsum
    rw [← hunion_q, Finset.sum_union hdisj_q] at hsum
    have h21' : 2 - 1 = 1 := rfl
    have h31' : 3 - 1 = 2 := rfl
    have hs2 : ∑ ℓ ∈ Lq2, (linePointCount Q ℓ - 1) = Lq2.card := by
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2, h21'],
        Finset.sum_const, smul_eq_mul, mul_one]
    have hs3 : ∑ ℓ ∈ Lq3, (linePointCount Q ℓ - 1) = 2 * Lq3.card := by
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2, h31'],
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs2, hs3, hLq2, hLq3] at hsum
    omega
  have hd2_cases : ∀ q ∈ Q,
      (linesThroughWithCount Q q 2).card = 0 ∨ (linesThroughWithCount Q q 2).card = 2 := by
    intro q hq
    have hsub : linesThroughWithCount Q q 2 ⊆ L₂ := fun ℓ hℓ ↦ by
      rw [mem_linesThroughWithCount_iff] at hℓ
      exact Finset.mem_filter.mpr ⟨hℓ.1, hℓ.2.2⟩
    have hle3_q : (linesThroughWithCount Q q 2).card ≤ 3 := ht2 ▸ Finset.card_le_card hsub
    have hrel := hdeg_rel q hq
    omega
  have hmeet2 : ∀ ℓ₁ ∈ L₂, ∀ ℓ₂ ∈ L₂, ℓ₁ ≠ ℓ₂ → ∃ q ∈ Q, q ∈ ℓ₁ ∧ q ∈ ℓ₂ := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    by_contra hno
    push Not at hno
    have hcnt1 : (Q.filter (· ∈ ℓ₁)).card = 2 := by
      rw [← linePointCount_def, (Finset.mem_filter.mp hℓ₁).2]
    obtain ⟨q₁, q₂, hq12, hq_eq⟩ := Finset.card_eq_two.mp hcnt1
    have hq1_mem : q₁ ∈ Q.filter (· ∈ ℓ₁) := hq_eq ▸ Finset.mem_insert_self q₁ {q₂}
    have hq2_mem : q₂ ∈ Q.filter (· ∈ ℓ₁) :=
      hq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
    rw [Finset.mem_filter] at hq1_mem hq2_mem
    have hex_other : ∀ q ∈ Q, q ∈ ℓ₁ → ∃ m ∈ L₂, q ∈ m ∧ m ≠ ℓ₁ ∧ m ≠ ℓ₂ := by
      intro q hqQ hqℓ₁
      have hmem_q : ℓ₁ ∈ linesThroughWithCount Q q 2 :=
        mem_linesThroughWithCount_iff.mpr
          ⟨(Finset.mem_filter.mp hℓ₁).1, hqℓ₁, (Finset.mem_filter.mp hℓ₁).2⟩
      have hpos : 0 < (linesThroughWithCount Q q 2).card := Finset.card_pos.mpr ⟨ℓ₁, hmem_q⟩
      have hcard2 : (linesThroughWithCount Q q 2).card = 2 :=
        (hd2_cases q hqQ).resolve_left (by omega)
      have hpos_erase : 0 < ((linesThroughWithCount Q q 2).erase ℓ₁).card := by
        rw [Finset.card_erase_of_mem hmem_q, hcard2]
        omega
      obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos_erase
      rw [Finset.mem_erase, mem_linesThroughWithCount_iff] at hm
      have hmL₂ : m ∈ L₂ := Finset.mem_filter.mpr ⟨hm.2.1, hm.2.2.2⟩
      refine ⟨m, hmL₂, hm.2.2.1, hm.1, fun hmeq ↦ hno q hqQ hqℓ₁ (hmeq ▸ hm.2.2.1)⟩
    obtain ⟨m₁, hm1_L₂, hq1_m1, hm1_ne1, hm1_ne2⟩ := hex_other q₁ hq1_mem.1 hq1_mem.2
    obtain ⟨m₂, hm2_L₂, hq2_m2, hm2_ne1, hm2_ne2⟩ := hex_other q₂ hq2_mem.1 hq2_mem.2
    have hm12 : m₁ = m₂ := by
      let S := (L₂.erase ℓ₁).erase ℓ₂
      have hℓ₂_erase : ℓ₂ ∈ L₂.erase ℓ₁ := Finset.mem_erase.mpr ⟨hne.symm, hℓ₂⟩
      have hScard : S.card = 1 := by
        rw [Finset.card_erase_of_mem hℓ₂_erase, Finset.card_erase_of_mem hℓ₁, ht2]
      have hm1S : m₁ ∈ S :=
        Finset.mem_erase.mpr ⟨hm1_ne2, Finset.mem_erase.mpr ⟨hm1_ne1, hm1_L₂⟩⟩
      have hm2S : m₂ ∈ S :=
        Finset.mem_erase.mpr ⟨hm2_ne2, Finset.mem_erase.mpr ⟨hm2_ne1, hm2_L₂⟩⟩
      exact Finset.card_le_one.mp hScard.le m₁ hm1S m₂ hm2S
    rw [← hm12] at hq2_m2
    exact hm1_ne1 ((mem_determinedLines_iff.mp (Finset.mem_filter.mp hm1_L₂).1).1.eq_of_mem_of_mem
      (mem_determinedLines_iff.mp (Finset.mem_filter.mp hℓ₁).1).1
      hq12 hq1_m1 hq2_m2 hq1_mem.2 hq2_mem.2)
  have hmeet3 : ∀ ℓ₁ ∈ L₃, ∀ ℓ₂ ∈ L₃, ℓ₁ ≠ ℓ₂ → ∃ q ∈ Q, q ∈ ℓ₁ ∧ q ∈ ℓ₂ := by
    let I : EuclideanSpace ℝ (Fin 2) →
        Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ×
          AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
      fun q ↦ (linesThroughWithCount Q q 3).offDiag
    have hI_sub : Q.biUnion I ⊆ L₃.offDiag := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨q, _, hpq⟩
      rw [Finset.mem_offDiag] at hpq ⊢
      rcases hpq with ⟨hp1, hp2, hpne⟩
      rw [mem_linesThroughWithCount_iff] at hp1 hp2
      exact ⟨Finset.mem_filter.mpr ⟨hp1.1, hp1.2.2⟩,
        Finset.mem_filter.mpr ⟨hp2.1, hp2.2.2⟩, hpne⟩
    have hI_disj : Set.PairwiseDisjoint (Q : Set (EuclideanSpace ℝ (Fin 2))) I := by
      intro q₁ _ q₂ _ hq12
      change Disjoint (I q₁) (I q₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_offDiag] at hp₁ hp₂
      rcases hp₁ with ⟨hp1a, hp1b, hpne⟩
      rcases hp₂ with ⟨hp2a, hp2b, _⟩
      rw [mem_linesThroughWithCount_iff] at hp1a hp1b hp2a hp2b
      exact hpne ((mem_determinedLines_iff.mp hp1a.1).1.eq_of_mem_of_mem
        (mem_determinedLines_iff.mp hp1b.1).1 hq12
        hp1a.2.1 hp2a.2.1 hp1b.2.1 hp2b.2.1)
    have hsum_d2 : ∑ q ∈ Q, (linesThroughWithCount Q q 2).card = 6 := by
      have hcomm : ∑ q ∈ Q, (L₂.filter (fun ℓ ↦ q ∈ ℓ)).card =
          ∑ ℓ ∈ L₂, (Q.filter (· ∈ ℓ)).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
      have hL2_eq : ∀ q, L₂.filter (fun ℓ ↦ q ∈ ℓ) = linesThroughWithCount Q q 2 := fun q ↦ by
        ext ℓ; rw [mem_linesThroughWithCount_iff, Finset.mem_filter, Finset.mem_filter]; tauto
      simp_rw [← hL2_eq]
      rw [hcomm, Finset.sum_congr rfl fun ℓ hℓ ↦
        (linePointCount_def Q ℓ).symm.trans (Finset.mem_filter.mp hℓ).2,
        Finset.sum_const, smul_eq_mul, ht2]
    let Q₂ := Q.filter fun q ↦ (linesThroughWithCount Q q 2).card = 2
    let Q₀ := Q.filter fun q ↦ (linesThroughWithCount Q q 2).card = 0
    have hdisjQ : Disjoint Q₂ Q₀ := Finset.disjoint_left.mpr fun q h2 h0 ↦ by
      rw [Finset.mem_filter] at h2 h0; omega
    have hunionQ : Q₂ ∪ Q₀ = Q := by
      ext q; simp only [Q₂, Q₀, Finset.mem_union, Finset.mem_filter]
      exact ⟨by rintro (h | h) <;> exact h.1, fun hq ↦
        (hd2_cases q hq).elim (fun h0 ↦ Or.inr ⟨hq, h0⟩) (fun h2 ↦ Or.inl ⟨hq, h2⟩)⟩
    have hQ2_card : Q₂.card = 3 := by
      have hsplit := Finset.sum_union hdisjQ (f := fun q ↦ (linesThroughWithCount Q q 2).card)
      rw [hunionQ, hsum_d2] at hsplit
      have hs2 : ∑ q ∈ Q₂, (linesThroughWithCount Q q 2).card = 2 * Q₂.card := by
        rw [Finset.sum_congr rfl fun q hq ↦ (Finset.mem_filter.mp hq).2,
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hs0 : ∑ q ∈ Q₀, (linesThroughWithCount Q q 2).card = 0 := by
        rw [Finset.sum_congr rfl fun q hq ↦ (Finset.mem_filter.mp hq).2, Finset.sum_const_zero]
      omega
    have hQ0_card : Q₀.card = 4 := by
      have h7 := hcard
      rw [← hunionQ, Finset.card_union_of_disjoint hdisjQ] at h7
      omega
    have hbi_card : (Q.biUnion I).card = 30 := by
      rw [Finset.card_biUnion hI_disj]
      have hsplit := Finset.sum_union hdisjQ (f := fun q ↦ (I q).card)
      rw [hunionQ] at hsplit
      rw [hsplit]
      have hs2 : ∑ q ∈ Q₂, (I q).card = 2 * Q₂.card := by
        refine (Finset.sum_congr rfl fun q hq ↦ ?_).trans
          (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
        have hd3 : (linesThroughWithCount Q q 3).card = 2 := by
          have := hdeg_rel q (Finset.mem_filter.mp hq).1
          have := (Finset.mem_filter.mp hq).2
          omega
        simp [I, Finset.offDiag_card, hd3]
      have hs0 : ∑ q ∈ Q₀, (I q).card = 6 * Q₀.card := by
        refine (Finset.sum_congr rfl fun q hq ↦ ?_).trans
          (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
        have hd3 : (linesThroughWithCount Q q 3).card = 3 := by
          have := hdeg_rel q (Finset.mem_filter.mp hq).1
          have := (Finset.mem_filter.mp hq).2
          omega
        simp [I, Finset.offDiag_card, hd3]
      rw [hs2, hs0, hQ2_card, hQ0_card]
    have hL3_off_card : L₃.offDiag.card = 30 := by
      simp [Finset.offDiag_card, ht3]
    have hbi_eq : Q.biUnion I = L₃.offDiag :=
      Finset.eq_of_subset_of_card_le hI_sub (by omega)
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    have hmem : (ℓ₁, ℓ₂) ∈ Q.biUnion I := hbi_eq ▸ Finset.mem_offDiag.mpr ⟨hℓ₁, hℓ₂, hne⟩
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨q, hqQ, hqp⟩
    rw [Finset.mem_offDiag] at hqp
    rcases hqp with ⟨hqp1, hqp2, _⟩
    rw [mem_linesThroughWithCount_iff] at hqp1 hqp2
    exact ⟨q, hqQ, hqp1.2.1, hqp2.2.1⟩
  have hsub2 : L₂ ⊆ determinedLines Q := Finset.filter_subset _ _
  have hsub3 : L₃ ⊆ determinedLines Q := Finset.filter_subset _ _
  have heq2 : linesThroughWithCount Q x 2 = L₂.filter (fun ℓ ↦ x ∈ ℓ) := by
    ext ℓ
    rw [mem_linesThroughWithCount_iff, Finset.mem_filter, Finset.mem_filter]
    tauto
  have heq3 : linesThroughWithCount Q x 3 = L₃.filter (fun ℓ ↦ x ∈ ℓ) := by
    ext ℓ
    rw [mem_linesThroughWithCount_iff, Finset.mem_filter, Finset.mem_filter]
    tauto
  rw [heq2, heq3]
  exact ⟨le_one_of_pairwise_meet_in hsub2 hmeet2 hx, le_one_of_pairwise_meet_in hsub3 hmeet3 hx⟩

end SevenPoints

/-! ### Part 2: Lower bound for `n = 8` -/

section LowerBound

private lemma card_filter_add_card_filter_not
    {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact hx2.2 hx1.2
  have hunion : s.filter p ∪ s.filter (fun x ↦ ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  exact (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)

private lemma sum_collinear_triples
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hL4 : ∀ ℓ ∈ determinedLines P, linePointCount P ℓ ≤ 4)
    [DecidablePred fun t : Finset (EuclideanSpace ℝ (Fin 2)) ↦
      Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))] :
    ((P.powersetCard 3).filter
      fun t : Finset (EuclideanSpace ℝ (Fin 2)) ↦
        Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))).card =
      lineMultiplicityCount P 3 + 4 * lineMultiplicityCount P 4 := by
  classical
  let L34 := (determinedLines P).filter fun ℓ ↦ 3 ≤ linePointCount P ℓ
  let f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    fun ℓ ↦ (P.filter (· ∈ ℓ)).powersetCard 3
  have hbi : L34.biUnion f = (P.powersetCard 3).filter
      fun t : Finset (EuclideanSpace ℝ (Fin 2)) ↦
        Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext t
    rw [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨ℓ, hℓ, ht⟩
      rw [Finset.mem_filter] at hℓ
      rw [Finset.mem_powersetCard] at ht
      have ht_sub : (t : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ := fun x hx ↦
        (Finset.mem_filter.mp (ht.1 hx)).2
      exact ⟨⟨ht.1.trans (Finset.filter_subset _ _), ht.2⟩,
        (mem_determinedLines_iff.mp hℓ.1).1.collinear.subset ht_sub⟩
    · rintro ⟨⟨htP, ht3⟩, hcol⟩
      obtain ⟨ℓ, hℓ, hsub⟩ := (collinear_iff_exists_isPlanarLine _).mp hcol
      have ht_filt : t ⊆ P.filter (· ∈ ℓ) := fun x hx ↦
        Finset.mem_filter.mpr ⟨htP hx, hsub hx⟩
      have hcnt3 : 3 ≤ linePointCount P ℓ := by
        rw [linePointCount_def]
        exact ht3 ▸ Finset.card_le_card ht_filt
      have hℓ_det : ℓ ∈ determinedLines P := mem_determinedLines_iff.mpr ⟨hℓ, by omega⟩
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ_det, hcnt3⟩,
        Finset.mem_powersetCard.mpr ⟨ht_filt, ht3⟩⟩
  have hdisj : Set.PairwiseDisjoint
      (L34 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) f := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    change Disjoint (f ℓ₁) (f ℓ₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_powersetCard] at ht₁ ht₂
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
    have ha₁ : a ∈ ℓ₁ := (Finset.mem_filter.mp (ht₁.1 ha)).2
    have hb₁ : b ∈ ℓ₁ := (Finset.mem_filter.mp (ht₁.1 hb)).2
    have ha₂ : a ∈ ℓ₂ := (Finset.mem_filter.mp (ht₂.1 ha)).2
    have hb₂ : b ∈ ℓ₂ := (Finset.mem_filter.mp (ht₂.1 hb)).2
    rw [Finset.mem_coe, Finset.mem_filter] at hℓ₁ hℓ₂
    exact hne ((mem_determinedLines_iff.mp hℓ₁.1).1.eq_of_mem_of_mem
      (mem_determinedLines_iff.mp hℓ₂.1).1 hab ha₁ hb₁ ha₂ hb₂)
  have hcard_bi := Finset.card_biUnion hdisj
  dsimp only [f] at hcard_bi
  rw [hbi] at hcard_bi
  let L₃ := (determinedLines P).filter fun ℓ ↦ linePointCount P ℓ = 3
  let L₄ := (determinedLines P).filter fun ℓ ↦ linePointCount P ℓ = 4
  have hdisj34 : Disjoint L₃ L₄ := by
    rw [Finset.disjoint_left]
    intro ℓ h3 h4
    rw [Finset.mem_filter] at h3 h4
    omega
  have hunion34 : L₃ ∪ L₄ = L34 := by
    ext ℓ
    simp only [L₃, L₄, L34, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hdet, h3⟩ | ⟨hdet, h4⟩) <;> exact ⟨hdet, by omega⟩
    · rintro ⟨hdet, h3⟩
      have h4 := hL4 ℓ hdet
      rcases (by omega : linePointCount P ℓ = 3 ∨ linePointCount P ℓ = 4) with h | h
      · exact Or.inl ⟨hdet, h⟩
      · exact Or.inr ⟨hdet, h⟩
  have hsum : ∑ ℓ ∈ L34, ((P.filter (· ∈ ℓ)).powersetCard 3).card =
      L₃.card + 4 * L₄.card := by
    have hcongr : ∑ ℓ ∈ L34, ((P.filter (· ∈ ℓ)).powersetCard 3).card =
        ∑ ℓ ∈ L34, (linePointCount P ℓ).choose 3 :=
      Finset.sum_congr rfl fun ℓ _ ↦ by rw [Finset.card_powersetCard, linePointCount_def]
    rw [hcongr, ← hunion34, Finset.sum_union hdisj34]
    have hc3 : (3 : ℕ).choose 3 = 1 := rfl
    have hc4 : (4 : ℕ).choose 3 = 4 := rfl
    have hs3 : ∑ ℓ ∈ L₃, (linePointCount P ℓ).choose 3 = L₃.card := by
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2, hc3],
        Finset.sum_const, smul_eq_mul, mul_one]
    have hs4 : ∑ ℓ ∈ L₄, (linePointCount P ℓ).choose 3 = 4 * L₄.card := by
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2, hc4],
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs3, hs4]
  rw [hcard_bi, hsum, lineMultiplicityCount_def P 3, lineMultiplicityCount_def P 4]

/-- Any three distinct points lying on a circle in `EuclideanSpace ℝ (Fin 2)` are non-collinear. -/
theorem not_collinear_of_mem_sphere
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hcosph : EuclideanGeometry.Cospherical ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
    s.cospherical.subset fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption
  have hind : AffineIndependent ℝ ![a, b, c] := hcosph.affineIndependent_of_ne hab hac hbc
  have hrange : Set.range ![a, b, c] = {a, b, c} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  exact hrange ▸ affineIndependent_iff_not_collinear.mp hind

private lemma sum_noncollinear_triples
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hC4 : ∀ s ∈ determinedCircles P, circlePointCount P s ≤ 4)
    [DecidablePred fun t : Finset (EuclideanSpace ℝ (Fin 2)) ↦
      ¬ Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))] :
    ((P.powersetCard 3).filter
      fun t : Finset (EuclideanSpace ℝ (Fin 2)) ↦
        ¬ Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))).card =
      determinedCirclesCount P +
        3 * ((determinedCircles P).filter fun s ↦ circlePointCount P s = 4).card := by
  classical
  let g : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) →
      Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    fun s ↦ (P.filter (· ∈ s)).powersetCard 3
  have hbi : (determinedCircles P).biUnion g = (P.powersetCard 3).filter
      fun t : Finset (EuclideanSpace ℝ (Fin 2)) ↦
        ¬ Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext t
    rw [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨s, _, ht⟩
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.2
      have has : a ∈ s := (Finset.mem_filter.mp (ht.1 (Finset.mem_insert_self a _))).2
      have hbs : b ∈ s := (Finset.mem_filter.mp
        (ht.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)))).2
      have hcs : c ∈ s := (Finset.mem_filter.mp
        (ht.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self c))))).2
      refine ⟨⟨ht.1.trans (Finset.filter_subset _ _), ht.2⟩, ?_⟩
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        not_collinear_of_mem_sphere hab hac hbc has hbs hcs
    · rintro ⟨⟨htP, ht3⟩, hnc⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
      have hnc' : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
        simpa only [Finset.coe_insert, Finset.coe_singleton] using hnc
      obtain ⟨has, hbs, hcs⟩ := mem_circumcircle_of_not_collinear hnc'
      have haP : a ∈ P := htP (Finset.mem_insert_self a _)
      have hbP : b ∈ P := htP (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
      have hcP : c ∈ P := htP
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
      refine ⟨circumcircle a b c,
        mem_determinedCircles_iff.mpr ⟨a, haP, b, hbP, c, hcP, hnc', has, hbs, hcs⟩,
        Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, ?_⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨‹_›, ‹_›⟩
      · simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  have hdisj : Set.PairwiseDisjoint
      (determinedCircles P : Set (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))) g := by
    intro s₁ _ s₂ _ hne
    change Disjoint (g s₁) (g s₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_powersetCard] at ht₁ ht₂
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht₁.2
    have ha₁ : a ∈ s₁ := (Finset.mem_filter.mp (ht₁.1 (Finset.mem_insert_self a _))).2
    have hb₁ : b ∈ s₁ := (Finset.mem_filter.mp
      (ht₁.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)))).2
    have hc₁ : c ∈ s₁ := (Finset.mem_filter.mp
      (ht₁.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self c))))).2
    have ha₂ : a ∈ s₂ := (Finset.mem_filter.mp (ht₂.1 (Finset.mem_insert_self a _))).2
    have hb₂ : b ∈ s₂ := (Finset.mem_filter.mp
      (ht₂.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)))).2
    have hc₂ : c ∈ s₂ := (Finset.mem_filter.mp
      (ht₂.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self c))))).2
    rcases eq_or_eq_of_mem_sphere_of_mem_sphere hne hab ha₁ hb₁ hc₁ ha₂ hb₂ hc₂ with h | h
    · exact hac h.symm
    · exact hbc h.symm
  have hcard_bi := Finset.card_biUnion hdisj
  dsimp only [g] at hcard_bi
  rw [hbi] at hcard_bi
  let C₃ := (determinedCircles P).filter fun s ↦ circlePointCount P s = 3
  let C₄ := (determinedCircles P).filter fun s ↦ circlePointCount P s = 4
  have hdisj34 : Disjoint C₃ C₄ := by
    rw [Finset.disjoint_left]
    intro s h3 h4
    rw [Finset.mem_filter] at h3 h4
    omega
  have hunion34 : C₃ ∪ C₄ = determinedCircles P := by
    ext s
    simp only [C₃, C₄, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hs
      have h3 := (mem_determinedCircles_iff_circlePointCount.mp hs).2
      have h4 := hC4 s hs
      rcases (by omega : circlePointCount P s = 3 ∨ circlePointCount P s = 4) with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, h⟩
  have hsum : ∑ s ∈ determinedCircles P, ((P.filter (· ∈ s)).powersetCard 3).card =
      determinedCirclesCount P + 3 * C₄.card := by
    have hcongr : ∑ s ∈ determinedCircles P, ((P.filter (· ∈ s)).powersetCard 3).card =
        ∑ s ∈ determinedCircles P, (circlePointCount P s).choose 3 :=
      Finset.sum_congr rfl fun s _ ↦ by rw [Finset.card_powersetCard, circlePointCount_def]
    rw [hcongr, ← hunion34, Finset.sum_union hdisj34]
    have hc3 : (3 : ℕ).choose 3 = 1 := rfl
    have hc4 : (4 : ℕ).choose 3 = 4 := rfl
    have hs3 : ∑ s ∈ C₃, (circlePointCount P s).choose 3 = C₃.card := by
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2, hc3],
        Finset.sum_const, smul_eq_mul, mul_one]
    have hs4 : ∑ s ∈ C₄, (circlePointCount P s).choose 3 = 4 * C₄.card := by
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2, hc4],
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hdet_card : determinedCirclesCount P = C₃.card + C₄.card := by
      rw [determinedCirclesCount_def, ← hunion34, Finset.card_union_of_disjoint hdisj34]
    omega
  rw [hcard_bi, hsum]

private lemma sum_card_eq_mul
    {α β : Type*} [DecidableEq α] (P : Finset α) (F : Finset β) (S : β → Finset α)
    (hsub : ∀ b ∈ F, S b ⊆ P) (k : ℕ) (hk : ∀ b ∈ F, (S b).card = k) :
    ∑ x ∈ P, (F.filter fun b ↦ x ∈ S b).card = k * F.card := by
  classical
  have hcomm : ∑ x ∈ P, (F.filter fun b ↦ x ∈ S b).card =
      ∑ b ∈ F, (P.filter fun x ↦ x ∈ S b).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
  have hfilt : ∀ b ∈ F, P.filter (fun x ↦ x ∈ S b) = S b := fun b hb ↦ by
    ext x; rw [Finset.mem_filter]; exact and_iff_right_of_imp (fun hx ↦ hsub b hb hx)
  rw [hcomm, Finset.sum_congr rfl fun b hb ↦ by rw [hfilt b hb, hk b hb],
    Finset.sum_const, smul_eq_mul, mul_comm]

private lemma eight_points_local_bounds
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : P.card = 8)
    (hL4 : ∀ ℓ ∈ determinedLines P, linePointCount P ℓ ≤ 4)
    (hC4 : ∀ s ∈ determinedCircles P, circlePointCount P s ≤ 4)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P)
    [DecidablePred fun s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) ↦
      p ∈ s ∧ circlePointCount P s = 4]
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      p ∈ ℓ ∧ linePointCount P ℓ = 4]
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      p ∈ ℓ ∧ linePointCount P ℓ = 3]
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      p ∈ ℓ ∧ 3 ≤ linePointCount P ℓ] :
    let rp := ((determinedCircles P).filter fun s ↦ p ∈ s ∧ circlePointCount P s = 4).card +
      ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card
    let sp := ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ 3 ≤ linePointCount P ℓ).card
    rp ≤ 6 ∧ rp + sp ≤ 8 ∧
      (rp = 6 →
        ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 3).card ≤ 1 ∧
        ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card ≤ 1) := by
  classical
  intro rp sp
  let Q := invertErase P p
  have hQ_card : Q.card = 7 := (card_invertErase hp).trans (by rw [hcard])
  have hQ_le3 : ∀ ℓ ∈ determinedLines Q, linePointCount Q ℓ ≤ 3 :=
    linePointCount_invertErase_le_of_le hp hL4 hC4
  have hrp_eq : rp = lineMultiplicityCount Q 3 := by
    have hcirc := card_circlesThrough_eq_linesAvoiding hp (by omega : 2 ≤ 3)
    have hline := card_linesThrough_eq hp (by omega : 2 ≤ 3)
    have hsplit : lineMultiplicityCount Q 3 =
        ((determinedLines Q).filter fun ℓ ↦ p ∉ ℓ ∧ linePointCount Q ℓ = 3).card +
        ((determinedLines Q).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount Q ℓ = 3).card := by
      rw [lineMultiplicityCount_def,
        ← card_filter_add_card_filter_not _ (fun ℓ ↦ p ∉ ℓ)]
      congr 1
      · congr 1
        ext ℓ
        simp only [Finset.mem_filter]
        tauto
      · congr 1
        ext ℓ
        simp only [Finset.mem_filter, not_not]
        tauto
    dsimp only [rp]
    rw [hsplit, ← hcirc, ← hline]
  have h7 := seven_points_three_point_lines hQ_card hQ_le3
  have hrp6 : rp ≤ 6 := hrp_eq ▸ h7.1
  have hsp3 : sp ≤ 3 := by
    let Lp := (determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ 3 ≤ linePointCount P ℓ
    let h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
      fun ℓ ↦ (P.erase p).filter (· ∈ ℓ)
    have hsub : Lp.biUnion h ⊆ P.erase p :=
      Finset.biUnion_subset.mpr fun ℓ _ ↦ Finset.filter_subset _ _
    have hdisj : Set.PairwiseDisjoint
        (Lp : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) h := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      change Disjoint (h ℓ₁) (h ℓ₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter, Finset.mem_erase] at hx₁ hx₂
      rw [Finset.mem_coe, Finset.mem_filter] at hℓ₁ hℓ₂
      exact hne ((mem_determinedLines_iff.mp hℓ₁.1).1.eq_of_mem_of_mem
        (mem_determinedLines_iff.mp hℓ₂.1).1 hx₁.1.1.symm hℓ₁.2.1 hx₁.2 hℓ₂.2.1 hx₂.2)
    have h2le : 2 * Lp.card ≤ (P.erase p).card := by
      have hsum_le : ∑ _ℓ ∈ Lp, 2 ≤ ∑ ℓ ∈ Lp, (h ℓ).card := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        rw [Finset.mem_filter] at hℓ
        have hsub_e : (P.erase p).filter (· ∈ ℓ) = (P.filter (· ∈ ℓ)).erase p := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          tauto
        dsimp only [h]
        rw [hsub_e, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hℓ.2.1⟩),
          ← linePointCount_def]
        omega
      rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.card_biUnion hdisj] at hsum_le
      exact hsum_le.trans (Finset.card_le_card hsub)
    have herase : (P.erase p).card = 7 := by rw [Finset.card_erase_of_mem hp, hcard]
    have hsp_eq : sp = Lp.card := by
      dsimp only [sp, Lp]
    omega
  have h6_imp : rp = 6 →
      ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 3).card ≤ 1 ∧
      ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card ≤ 1 := by
    intro hr6
    obtain ⟨h2_le, h3_le⟩ := h7.2 (hrp_eq ▸ hr6) p (self_notMem_invertErase P p)
    have hline3 := card_linesThrough_eq hp (by omega : 2 ≤ 2)
    have hline4 := card_linesThrough_eq hp (by omega : 2 ≤ 3)
    have hQ2 : ((determinedLines Q).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount Q ℓ = 2).card =
        (linesThroughWithCount Q p 2).card := by
      congr 1
    have hQ3 : ((determinedLines Q).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount Q ℓ = 3).card =
        (linesThroughWithCount Q p 3).card := by
      congr 1
    refine ⟨?_, ?_⟩
    · calc ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 3).card
          = ((determinedLines Q).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount Q ℓ = 2).card := hline3
        _ = (linesThroughWithCount Q p 2).card := hQ2
        _ ≤ 1 := h2_le
    · calc ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card
          = ((determinedLines Q).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount Q ℓ = 3).card := hline4
        _ = (linesThroughWithCount Q p 3).card := hQ3
        _ ≤ 1 := h3_le
  have hrp_sp : rp + sp ≤ 8 := by
    by_cases hr6 : rp = 6
    · obtain ⟨h3, h4⟩ := h6_imp hr6
      let L3p := (determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 3
      let L4p := (determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4
      have hsub_sp : (determinedLines P).filter (fun ℓ ↦ p ∈ ℓ ∧ 3 ≤ linePointCount P ℓ) ⊆
          L3p ∪ L4p := by
        intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        have hle4 := hL4 ℓ hℓ.1
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases (by omega : linePointCount P ℓ = 3 ∨ linePointCount P ℓ = 4) with h | h
        · exact Or.inl ⟨hℓ.1, hℓ.2.1, h⟩
        · exact Or.inr ⟨hℓ.1, hℓ.2.1, h⟩
      have hsp2 : sp ≤ 2 := by
        calc sp ≤ (L3p ∪ L4p).card := Finset.card_le_card hsub_sp
          _ ≤ L3p.card + L4p.card := Finset.card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add h3 h4
      omega
    · omega
  exact ⟨hrp6, hrp_sp, h6_imp⟩

/-- Every admissible eight-point configuration in `EuclideanSpace ℝ (Fin 2)` determines at least
`17` circles. -/
theorem eight_points_determinedCirclesCount_ge
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsAdmissible P) (hcard : P.card = 8) :
    17 ≤ determinedCirclesCount P := by
  classical
  by_cases h5 : (∃ ℓ ∈ determinedLines P, 5 ≤ linePointCount P ℓ) ∨
      (∃ s ∈ determinedCircles P, 5 ≤ circlePointCount P s)
  · have h19 : 19 ≤ determinedCirclesCount P := by
      rcases h5 with ⟨ℓ, hℓ, hcnt⟩ | ⟨s, hs, hcnt⟩
      · exact nineteen_le_determinedCirclesCount_of_five_le_carrier hP hcard (by omega)
          (Or.inr ⟨ℓ, (mem_determinedLines_iff.mp hℓ).1, rfl⟩)
      · exact nineteen_le_determinedCirclesCount_of_five_le_carrier hP hcard (by omega)
          (Or.inl ⟨s, rfl⟩)
    omega
  push Not at h5
  have hL4 : ∀ ℓ ∈ determinedLines P, linePointCount P ℓ ≤ 4 :=
    fun ℓ hℓ ↦ Nat.lt_succ_iff.mp (h5.1 ℓ hℓ)
  have hC4 : ∀ s ∈ determinedCircles P, circlePointCount P s ≤ 4 :=
    fun s hs ↦ Nat.lt_succ_iff.mp (h5.2 s hs)
  let a₃ := lineMultiplicityCount P 3
  let a₄ := lineMultiplicityCount P 4
  let b₄ := ((determinedCircles P).filter fun s ↦ circlePointCount P s = 4).card
  let b := b₄ + a₄
  let L := a₃ + a₄
  have hcount : determinedCirclesCount P + 3 * b + L = 56 := by
    have hsplit := card_filter_add_card_filter_not
      (P.powersetCard 3)
      (fun t : Finset (EuclideanSpace ℝ (Fin 2)) ↦
        Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2))))
    rw [Finset.card_powersetCard, hcard, sum_collinear_triples P hL4,
      sum_noncollinear_triples P hC4] at hsplit
    have h56 : (8 : ℕ).choose 3 = 56 := rfl
    change a₃ + 4 * a₄ + (determinedCirclesCount P + 3 * b₄) = 56 at hsplit
    dsimp only [b, L]
    omega
  let rp : EuclideanSpace ℝ (Fin 2) → ℕ := fun p ↦
    ((determinedCircles P).filter fun s ↦ p ∈ s ∧ circlePointCount P s = 4).card +
      ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card
  let sp : EuclideanSpace ℝ (Fin 2) → ℕ := fun p ↦
    ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ 3 ≤ linePointCount P ℓ).card
  have hloc : ∀ p ∈ P, rp p ≤ 6 ∧ rp p + sp p ≤ 8 ∧
      (rp p = 6 →
        ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 3).card ≤ 1 ∧
        ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card ≤ 1) :=
    fun p hp ↦ eight_points_local_bounds hcard hL4 hC4 hp
  have hsum_c4 :
      ∑ p ∈ P, ((determinedCircles P).filter fun s ↦ p ∈ s ∧ circlePointCount P s = 4).card =
        4 * b₄ := by
    let C₄ := (determinedCircles P).filter fun s ↦ circlePointCount P s = 4
    have hC4_eq : ∀ p ∈ P,
        ((determinedCircles P).filter fun s ↦ p ∈ s ∧ circlePointCount P s = 4).card =
        (C₄.filter fun s ↦ p ∈ P.filter (· ∈ s)).card := fun p hp ↦
      congrArg Finset.card (by ext s; simp only [C₄, Finset.mem_filter]; tauto)
    rw [Finset.sum_congr rfl hC4_eq]
    exact sum_card_eq_mul P C₄ (fun s ↦ P.filter (· ∈ s)) (fun _ _ ↦ Finset.filter_subset _ _)
      4 fun s hs ↦ (circlePointCount_def P s).symm.trans (Finset.mem_filter.mp hs).2
  have hsum_l4 :
      ∑ p ∈ P, ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card =
        4 * a₄ := by
    let L₄ := (determinedLines P).filter fun ℓ ↦ linePointCount P ℓ = 4
    have hL4_eq : ∀ p ∈ P,
        ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card =
        (L₄.filter fun ℓ ↦ p ∈ P.filter (· ∈ ℓ)).card := fun p hp ↦
      congrArg Finset.card (by ext ℓ; simp only [L₄, Finset.mem_filter]; tauto)
    rw [Finset.sum_congr rfl hL4_eq]
    dsimp only [a₄]
    rw [lineMultiplicityCount_def]
    exact sum_card_eq_mul P L₄ (fun ℓ ↦ P.filter (· ∈ ℓ)) (fun _ _ ↦ Finset.filter_subset _ _)
      4 fun ℓ hℓ ↦ (linePointCount_def P ℓ).symm.trans (Finset.mem_filter.mp hℓ).2
  have hsum_l3 :
      ∑ p ∈ P, ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 3).card =
        3 * a₃ := by
    let L₃ := (determinedLines P).filter fun ℓ ↦ linePointCount P ℓ = 3
    have hL3_eq : ∀ p ∈ P,
        ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 3).card =
        (L₃.filter fun ℓ ↦ p ∈ P.filter (· ∈ ℓ)).card := fun p hp ↦
      congrArg Finset.card (by ext ℓ; simp only [L₃, Finset.mem_filter]; tauto)
    rw [Finset.sum_congr rfl hL3_eq]
    dsimp only [a₃]
    rw [lineMultiplicityCount_def]
    exact sum_card_eq_mul P L₃ (fun ℓ ↦ P.filter (· ∈ ℓ)) (fun _ _ ↦ Finset.filter_subset _ _)
      3 fun ℓ hℓ ↦ (linePointCount_def P ℓ).symm.trans (Finset.mem_filter.mp hℓ).2
  have hsum_rp : ∑ p ∈ P, rp p = 4 * b := by
    have hadd : ∑ p ∈ P, rp p =
        (∑ p ∈ P, ((determinedCircles P).filter fun s ↦ p ∈ s ∧ circlePointCount P s = 4).card) +
        (∑ p ∈ P, ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card) :=
      Finset.sum_add_distrib
    rw [hadd, hsum_c4, hsum_l4]
    dsimp only [b]
    omega
  have hsum_sp : ∑ p ∈ P, sp p = 3 * a₃ + 4 * a₄ := by
    have hsplit_sp : ∀ p,
        sp p = ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 3).card +
          ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card := by
      intro p
      let A := (determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 3
      let B := (determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun ℓ hA hB ↦ by
        rw [Finset.mem_filter] at hA hB; omega
      have hunion : A ∪ B =
          (determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ 3 ≤ linePointCount P ℓ := by
        ext ℓ
        simp only [A, B, Finset.mem_union, Finset.mem_filter]
        refine ⟨by rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h4⟩) <;> exact ⟨h1, h2, by omega⟩,
          fun ⟨h1, h2, h3⟩ ↦ ?_⟩
        have h4 := hL4 ℓ h1
        rcases (by omega : linePointCount P ℓ = 3 ∨ linePointCount P ℓ = 4) with h | h
        · exact Or.inl ⟨h1, h2, h⟩
        · exact Or.inr ⟨h1, h2, h⟩
      dsimp only [sp]
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [Finset.sum_congr rfl fun p _ ↦ hsplit_sp p, Finset.sum_add_distrib, hsum_l3, hsum_l4]
  have hb12 : b ≤ 12 := by
    have hle48 : ∑ p ∈ P, rp p ≤ ∑ _p ∈ P, 6 := Finset.sum_le_sum fun p hp ↦ (hloc p hp).1
    rw [Finset.sum_const, smul_eq_mul, hcard, hsum_rp] at hle48
    omega
  have h4b3L : 4 * b + 3 * L ≤ 64 := by
    have hle64 : ∑ p ∈ P, (rp p + sp p) ≤ ∑ _p ∈ P, 8 :=
      Finset.sum_le_sum fun p hp ↦ (hloc p hp).2.1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, hsum_rp, hsum_sp] at hle64
    dsimp only [L]
    omega
  by_cases hb11 : b ≤ 11
  · omega
  · have hb12_eq : b = 12 := by omega
    have hall6 : ∀ p ∈ P, rp p = 6 := by
      have hsum48 : ∑ p ∈ P, rp p = ∑ _p ∈ P, 6 := by
        rw [hsum_rp, hb12_eq, Finset.sum_const, smul_eq_mul, hcard]
      exact (Finset.sum_eq_sum_iff_of_le (fun p hp ↦ (hloc p hp).1)).mp hsum48
    have ha3_le : a₃ ≤ 2 := by
      have hle8 : ∑ p ∈ P,
          ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 3).card ≤
          ∑ _p ∈ P, 1 := Finset.sum_le_sum fun p hp ↦ ((hloc p hp).2.2 (hall6 p hp)).1
      rw [hsum_l3, Finset.sum_const, smul_eq_mul, hcard, mul_one] at hle8
      omega
    have ha4_le : a₄ ≤ 2 := by
      have hle8 : ∑ p ∈ P,
          ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = 4).card ≤
          ∑ _p ∈ P, 1 := Finset.sum_le_sum fun p hp ↦ ((hloc p hp).2.2 (hall6 p hp)).2
      rw [hsum_l4, Finset.sum_const, smul_eq_mul, hcard, mul_one] at hle8
      omega
    have hL3 : L ≤ 3 := by
      by_cases ha4_2 : a₄ = 2
      · have ha3_0 : a₃ = 0 := by
          by_contra ha3_ne
          obtain ⟨ℓ₃, hℓ₃⟩ := Finset.card_pos.mp (by omega : 0 < a₃)
          rw [Finset.mem_filter] at hℓ₃
          let L₄ := (determinedLines P).filter fun ℓ ↦ linePointCount P ℓ = 4
          obtain ⟨ℓ₁, ℓ₂, hℓ12, hL4_eq⟩ := Finset.card_eq_two.mp (ha4_2 : L₄.card = 2)
          have hL4_eq' : L₄ = {ℓ₁, ℓ₂} := hL4_eq
          have hℓ₁_mem : ℓ₁ ∈ L₄ := hL4_eq' ▸ Finset.mem_insert_self ℓ₁ {ℓ₂}
          have hℓ₂_mem : ℓ₂ ∈ L₄ :=
            hL4_eq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self ℓ₂)
          rw [Finset.mem_filter] at hℓ₁_mem hℓ₂_mem
          let S₁ := P.filter (· ∈ ℓ₁)
          let S₂ := P.filter (· ∈ ℓ₂)
          let S₃ := P.filter (· ∈ ℓ₃)
          have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
            rw [Finset.mem_filter] at hq₁ hq₂
            have hq1_le := ((hloc q hq₁.1).2.2 (hall6 q hq₁.1)).2
            have hsub2 : ({ℓ₁, ℓ₂} : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) ⊆
                (determinedLines P).filter fun ℓ ↦ q ∈ ℓ ∧ linePointCount P ℓ = 4 := by
              intro ℓ hℓ
              rw [Finset.mem_insert, Finset.mem_singleton] at hℓ
              rcases hℓ with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hℓ₁_mem.1, hq₁.2, hℓ₁_mem.2⟩
              · exact Finset.mem_filter.mpr ⟨hℓ₂_mem.1, hq₂.2, hℓ₂_mem.2⟩
            have hcard2 := (Finset.card_pair hℓ12).symm.trans_le (Finset.card_le_card hsub2)
            omega
          have hunion12 : S₁ ∪ S₂ = P := Finset.eq_of_subset_of_card_le
            (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (by
              rw [Finset.card_union_of_disjoint hdisj12, ← linePointCount_def, ← linePointCount_def,
                hℓ₁_mem.2, hℓ₂_mem.2, hcard])
          have hS3_eq : S₃ = (S₃ ∩ S₁) ∪ (S₃ ∩ S₂) := by
            have hS3_sub : S₃ ⊆ S₁ ∪ S₂ := hunion12.symm ▸ Finset.filter_subset _ _
            ext q; have hq_u := @hS3_sub q; simp only [Finset.mem_union, Finset.mem_inter] at hq_u ⊢
            tauto
          have hS3_card : (S₃ ∩ S₁).card + (S₃ ∩ S₂).card = 3 := by
            have hcard3 : S₃.card = 3 := by rw [← linePointCount_def, hℓ₃.2]
            have heq_sum := (congrArg Finset.card hS3_eq).trans
              (Finset.card_union_of_disjoint
                (hdisj12.mono Finset.inter_subset_right Finset.inter_subset_right))
            omega
          have htwo_eq : ∀ (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
              ℓ ∈ determinedLines P → 2 ≤ (S₃ ∩ P.filter (· ∈ ℓ)).card → ℓ₃ = ℓ := by
            intro ℓ hℓ_det h2
            obtain ⟨x, hx, y, hy, hxy⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < (S₃ ∩ P.filter (· ∈ ℓ)).card)
            rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx hy
            exact (mem_determinedLines_iff.mp hℓ₃.1).1.eq_of_mem_of_mem
              (mem_determinedLines_iff.mp hℓ_det).1 hxy hx.1.2 hy.1.2 hx.2.2 hy.2.2
          rcases (by omega : 2 ≤ (S₃ ∩ S₁).card ∨ 2 ≤ (S₃ ∩ S₂).card) with h2 | h2
          · have heq := htwo_eq ℓ₁ hℓ₁_mem.1 h2; rw [← heq, hℓ₃.2] at hℓ₁_mem; omega
          · have heq := htwo_eq ℓ₂ hℓ₂_mem.1 h2; rw [← heq, hℓ₃.2] at hℓ₂_mem; omega
        dsimp only [L]; omega
      · dsimp only [L]; omega
    omega

end LowerBound

end Papers.arxiv_2610_18918
