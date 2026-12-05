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

public import Papers.arxiv_2610_18918.EightPointWitness
public import Papers.arxiv_2610_18918.Inversion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointed Melchior Inequality and Asymptotic Sharpness

The pointed Melchior inequality for finite non-collinear planar point configurations together with
an external point, the sharp lower bound `f(n) = g(n)` for every `n ≥ 15`, and the combined main
theorem (`f(8) = 17` and `f(n) = g(n)` for all `n ≥ 15`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_18918.pointed_melchior_inequality`: Pointed Melchior inequality bounding the
  sum of reciprocal weights `(j_ℓ + 1)⁻¹` over determined lines `ℓ` of `Q` avoiding `o ∉ Q`.
- `Papers.arxiv_2610_18918.large_n_determinedCirclesCount_ge`: Lower bound
  `upperBoundCircles P.card ≤ determinedCirclesCount P` for every admissible planar configuration
  `P` with `15 ≤ P.card`.
- `Papers.arxiv_2610_18918.minDeterminedCircles_eq_upperBoundCircles`: Exact determination
  `minDeterminedCircles n = upperBoundCircles n` for every `n ≥ 15`.
- `Papers.arxiv_2610_18918.erdos_506_main`: Combined main result establishing
  `minDeterminedCircles 8 = 17` and `minDeterminedCircles n = upperBoundCircles n` for all `n ≥ 15`.

## Source correspondence

`main_.tex` (`arXiv:2610.18918v1`, Sections 1 and 3):

- Pointed Melchior inequality: `pointed_melchior_inequality`.
- Large-`n` lower bound and sharpness (, `n ≥ 15` case):
  `large_n_determinedCirclesCount_ge`, `minDeterminedCircles_eq_upperBoundCircles`.
- Combined main theorem: `erdos_506_main`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18918

open AffineSubspace

/-! ### Part 1: Pointed Melchior inequality -/

section PointedMelchior

private lemma linePointCount_insert_of_notMem
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {o : EuclideanSpace ℝ (Fin 2)}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hoℓ : o ∉ ℓ) :
    linePointCount (insert o Q) ℓ = linePointCount Q ℓ := by
  classical
  rw [linePointCount_def, linePointCount_def, Finset.filter_insert, ite_eq_right]
  intro h
  exact (hoℓ h).elim

private lemma linePointCount_insert_of_mem
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {o : EuclideanSpace ℝ (Fin 2)} (hoQ : o ∉ Q)
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hoℓ : o ∈ ℓ) :
    linePointCount (insert o Q) ℓ = linePointCount Q ℓ + 1 := by
  classical
  have ho_filt : o ∉ Q.filter (· ∈ ℓ) := fun h ↦ hoQ (Finset.mem_filter.mp h).1
  rw [linePointCount_def, linePointCount_def, Finset.filter_insert]
  split_ifs
  rw [Finset.card_insert_of_notMem ho_filt]

private lemma filter_congr_pred {α : Type*} (S : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x ∈ S, p x ↔ q x) :
    S.filter p = S.filter q := by
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right (hpq x)

private lemma filter_congr_inst {α : Type*} (S : Finset α) (p : α → Prop)
    (inst₁ inst₂ : DecidablePred p) :
    @Finset.filter α p inst₁ S = @Finset.filter α p inst₂ S := by
  ext x
  simp only [Finset.mem_filter]

private noncomputable def coveredByLinesThrough
    (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (o : EuclideanSpace ℝ (Fin 2)) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact
    ((determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ)).biUnion fun ℓ ↦ Q.filter (· ∈ ℓ)

private lemma mem_coveredByLinesThrough_iff
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {o q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ coveredByLinesThrough Q o ↔
      ∃ ℓ ∈ determinedLines Q, o ∈ ℓ ∧ q ∈ Q ∧ q ∈ ℓ := by
  classical
  rw [coveredByLinesThrough, Finset.mem_biUnion]
  constructor
  · rintro ⟨ℓ, hℓ, hq⟩
    rw [Finset.mem_filter] at hℓ hq
    exact ⟨ℓ, hℓ.1, hℓ.2, hq.1, hq.2⟩
  · rintro ⟨ℓ, hℓ, hoℓ, hqQ, hqℓ⟩
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hoℓ⟩, Finset.mem_filter.mpr ⟨hqQ, hqℓ⟩⟩

private lemma coveredByLinesThrough_subset
    (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (o : EuclideanSpace ℝ (Fin 2)) :
    coveredByLinesThrough Q o ⊆ Q := by
  classical
  rw [coveredByLinesThrough]
  exact Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _

private lemma card_coveredByLinesThrough
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {o : EuclideanSpace ℝ (Fin 2)} (ho : o ∉ Q) :
    (coveredByLinesThrough Q o).card =
      ∑ ℓ ∈ @Finset.filter _ (fun ℓ ↦ o ∈ ℓ) (Classical.decPred _) (determinedLines Q),
        linePointCount Q ℓ := by
  classical
  have hdisj :
      Set.PairwiseDisjoint
        ((@Finset.filter _ (fun ℓ ↦ o ∈ ℓ) (Classical.decPred _) (determinedLines Q) :
          Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) :
          Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
        (fun ℓ ↦ Q.filter (· ∈ ℓ)) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hℓ₁ hℓ₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    have hox : o ≠ x := fun h ↦ ho (h ▸ hx₁.1)
    exact hne ((mem_determinedLines_iff.mp hℓ₁.1).1.eq_of_mem_of_mem
      (mem_determinedLines_iff.mp hℓ₂.1).1 hox hℓ₁.2 hx₁.2 hℓ₂.2 hx₂.2)
  rw [coveredByLinesThrough, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun ℓ _ ↦ (linePointCount_def Q ℓ).symm

private lemma sum_new_ordinary_lines_insert
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {o : EuclideanSpace ℝ (Fin 2)} (ho : o ∉ Q)
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      o ∈ ℓ ∧ ℓ ∉ determinedLines Q]
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦ o ∈ ℓ] :
    ∑ ℓ ∈ (determinedLines (insert o Q)).filter (fun ℓ ↦ o ∈ ℓ ∧ ℓ ∉ determinedLines Q),
        ((3 : ℤ) - (linePointCount (insert o Q) ℓ : ℤ)) =
      (Q.card : ℤ) -
        ∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ), (linePointCount Q ℓ : ℤ) := by
  classical
  let N := (determinedLines (insert o Q)).filter (fun ℓ ↦ o ∈ ℓ ∧ ℓ ∉ determinedLines Q)
  let U := Q \ coveredByLinesThrough Q o
  let spanO : EuclideanSpace ℝ (Fin 2) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun q ↦ affineSpan ℝ ({o, q} : Set (EuclideanSpace ℝ (Fin 2)))
  have hN_cnt : ∀ ℓ ∈ N, linePointCount (insert o Q) ℓ = 2 := by
    intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ
    obtain ⟨hdet, hoℓ, hnot⟩ := hℓ
    obtain ⟨hpl, h2⟩ := mem_determinedLines_iff.mp hdet
    rw [linePointCount_insert_of_mem ho hoℓ] at h2 ⊢
    have hlt : ¬ 2 ≤ linePointCount Q ℓ := fun h ↦ hnot (mem_determinedLines_iff.mpr ⟨hpl, h⟩)
    omega
  have hN_eq : N = U.image spanO := by
    ext ℓ
    simp only [N, U, Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨hdet, hoℓ, hnot⟩
      obtain ⟨hpl, h2⟩ := mem_determinedLines_iff.mp hdet
      rw [linePointCount_insert_of_mem ho hoℓ] at h2
      have hlt : ¬ 2 ≤ linePointCount Q ℓ := fun h ↦ hnot (mem_determinedLines_iff.mpr ⟨hpl, h⟩)
      have h1 : (Q.filter (· ∈ ℓ)).card = 1 := by
        rw [← linePointCount_def]
        omega
      obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
      have hq_mem : q ∈ Q.filter (· ∈ ℓ) := hq_eq ▸ Finset.mem_singleton_self q
      rw [Finset.mem_filter] at hq_mem
      have hoq : o ≠ q := fun h ↦ ho (h ▸ hq_mem.1)
      have hq_not_cov : q ∉ coveredByLinesThrough Q o := by
        rw [mem_coveredByLinesThrough_iff]
        rintro ⟨m, hm_det, hom, _, hqm⟩
        have heq := hpl.eq_of_mem_of_mem (mem_determinedLines_iff.mp hm_det).1
          hoq hoℓ hq_mem.2 hom hqm
        exact hnot (heq ▸ hm_det)
      exact ⟨q, ⟨hq_mem.1, hq_not_cov⟩, (hpl.eq_affineSpan_of_mem hoq hoℓ hq_mem.2).symm⟩
    · rintro ⟨q, ⟨hqQ, hq_not_cov⟩, rfl⟩
      have hoq : o ≠ q := fun h ↦ ho (h ▸ hqQ)
      have hpl : IsPlanarLine (spanO q) := isPlanarLine_affineSpan_pair hoq
      have hoℓ : o ∈ spanO q := left_mem_affineSpan_pair ℝ o q
      have hqℓ : q ∈ spanO q := right_mem_affineSpan_pair ℝ o q
      have hnot : spanO q ∉ determinedLines Q := fun hdet ↦
        hq_not_cov (mem_coveredByLinesThrough_iff.mpr ⟨spanO q, hdet, hoℓ, hqQ, hqℓ⟩)
      have hpos : 1 ≤ linePointCount Q (spanO q) := by
        rw [linePointCount_def]
        exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hqℓ⟩⟩
      have h2 : 2 ≤ linePointCount (insert o Q) (spanO q) := by
        rw [linePointCount_insert_of_mem ho hoℓ]
        omega
      exact ⟨mem_determinedLines_iff.mpr ⟨hpl, h2⟩, hoℓ, hnot⟩
  have hinj : Set.InjOn spanO (U : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [U, Finset.mem_coe, Finset.mem_sdiff] at hq₁ hq₂
    have hoq₁ : o ≠ q₁ := fun h ↦ ho (h ▸ hq₁.1)
    have hpl : IsPlanarLine (spanO q₁) := isPlanarLine_affineSpan_pair hoq₁
    have hnot : spanO q₁ ∉ determinedLines Q := fun hdet ↦
      hq₁.2 (mem_coveredByLinesThrough_iff.mpr
        ⟨spanO q₁, hdet, left_mem_affineSpan_pair ℝ o q₁,
          hq₁.1, right_mem_affineSpan_pair ℝ o q₁⟩)
    have hle1 : (Q.filter (· ∈ spanO q₁)).card ≤ 1 := by
      rw [← linePointCount_def]
      by_contra hlt
      exact hnot (mem_determinedLines_iff.mpr ⟨hpl, by omega⟩)
    have h1_mem : q₁ ∈ Q.filter (· ∈ spanO q₁) :=
      Finset.mem_filter.mpr ⟨hq₁.1, right_mem_affineSpan_pair ℝ o q₁⟩
    have h2_mem : q₂ ∈ Q.filter (· ∈ spanO q₁) :=
      Finset.mem_filter.mpr ⟨hq₂.1, heq ▸ right_mem_affineSpan_pair ℝ o q₂⟩
    exact Finset.card_le_one.mp hle1 q₁ h1_mem q₂ h2_mem
  have hsum_one :
      ∑ ℓ ∈ N, ((3 : ℤ) - (linePointCount (insert o Q) ℓ : ℤ)) = ∑ ℓ ∈ N, (1 : ℤ) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hN_cnt ℓ hℓ]; norm_num
  have hcardN : N.card = Q.card - (coveredByLinesThrough Q o).card := by
    rw [hN_eq, Finset.card_image_of_injOn hinj,
      Finset.card_sdiff_of_subset (coveredByLinesThrough_subset Q o)]
  have hcov_le : (coveredByLinesThrough Q o).card ≤ Q.card :=
    Finset.card_le_card (coveredByLinesThrough_subset Q o)
  have hfilt_eq :
      @Finset.filter _ (fun ℓ ↦ o ∈ ℓ) (Classical.decPred _) (determinedLines Q) =
        (determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ) :=
    filter_congr_inst (determinedLines Q) (fun ℓ ↦ o ∈ ℓ) (Classical.decPred _) ‹_›
  rw [hsum_one, Finset.sum_const, nsmul_eq_mul, mul_one, hcardN,
    Nat.cast_sub hcov_le, card_coveredByLinesThrough ho, hfilt_eq, Nat.cast_sum]

private lemma melchior_insert_eq
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {o : EuclideanSpace ℝ (Fin 2)} (ho : o ∉ Q)
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦ o ∈ ℓ] :
    ∑ ℓ ∈ determinedLines (insert o Q), ((3 : ℤ) - (linePointCount (insert o Q) ℓ : ℤ)) =
      (∑ ℓ ∈ determinedLines Q, ((3 : ℤ) - (linePointCount Q ℓ : ℤ))) + (Q.card : ℤ) -
        ∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ),
          ((linePointCount Q ℓ : ℤ) + 1) := by
  classical
  let Q' := insert o Q
  have hsplit1 := Finset.sum_filter_add_sum_filter_not (determinedLines Q')
    (fun ℓ ↦ o ∈ ℓ) (fun ℓ ↦ (3 : ℤ) - (linePointCount Q' ℓ : ℤ))
  have hsplitQ := Finset.sum_filter_add_sum_filter_not (determinedLines Q)
    (fun ℓ ↦ o ∈ ℓ) (fun ℓ ↦ (3 : ℤ) - (linePointCount Q ℓ : ℤ))
  have hfilt_not :
      (determinedLines Q').filter (fun ℓ ↦ ¬ (o ∈ ℓ)) =
        (determinedLines Q).filter (fun ℓ ↦ ¬ (o ∈ ℓ)) := by
    ext ℓ
    simp only [Finset.mem_filter, mem_determinedLines_iff]
    constructor
    · rintro ⟨⟨hpl, h2⟩, hoℓ⟩
      rw [linePointCount_insert_of_notMem hoℓ] at h2
      exact ⟨⟨hpl, h2⟩, hoℓ⟩
    · rintro ⟨⟨hpl, h2⟩, hoℓ⟩
      rw [linePointCount_insert_of_notMem hoℓ]
      exact ⟨⟨hpl, h2⟩, hoℓ⟩
  have hsum_not :
      ∑ ℓ ∈ (determinedLines Q').filter (fun ℓ ↦ ¬ (o ∈ ℓ)),
          ((3 : ℤ) - (linePointCount Q' ℓ : ℤ)) =
        ∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ ¬ (o ∈ ℓ)),
          ((3 : ℤ) - (linePointCount Q ℓ : ℤ)) := by
    rw [hfilt_not]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [linePointCount_insert_of_notMem (Finset.mem_filter.mp hℓ).2]
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ((determinedLines Q').filter (fun ℓ ↦ o ∈ ℓ))
    (fun ℓ ↦ ℓ ∈ determinedLines Q)
    (fun ℓ ↦ (3 : ℤ) - (linePointCount Q' ℓ : ℤ))
  have hfilt2a :
      ((determinedLines Q').filter (fun ℓ ↦ o ∈ ℓ)).filter
          (fun ℓ ↦ ℓ ∈ determinedLines Q) =
        (determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ) := by
    ext ℓ
    simp only [Finset.mem_filter, mem_determinedLines_iff]
    constructor
    · rintro ⟨⟨_, hoℓ⟩, hpl, h2⟩
      exact ⟨⟨hpl, h2⟩, hoℓ⟩
    · rintro ⟨⟨hpl, h2⟩, hoℓ⟩
      have h2' : 2 ≤ linePointCount Q' ℓ := by
        rw [linePointCount_insert_of_mem ho hoℓ]
        omega
      exact ⟨⟨⟨hpl, h2'⟩, hoℓ⟩, hpl, h2⟩
  have hfilt2b :
      ((determinedLines Q').filter (fun ℓ ↦ o ∈ ℓ)).filter
          (fun ℓ ↦ ℓ ∉ determinedLines Q) =
        @Finset.filter _ (fun ℓ ↦ o ∈ ℓ ∧ ℓ ∉ determinedLines Q)
          (Classical.decPred _) (determinedLines Q') := by
    ext ℓ
    simp only [Finset.mem_filter, and_assoc]
  have hsum2a :
      ∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ),
          ((3 : ℤ) - (linePointCount Q' ℓ : ℤ)) =
        (∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ),
          ((3 : ℤ) - (linePointCount Q ℓ : ℤ))) -
        (((determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ)).card : ℤ) := by
    have hcongr :
        ∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ),
            ((3 : ℤ) - (linePointCount Q' ℓ : ℤ)) =
          ∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ),
            (((3 : ℤ) - (linePointCount Q ℓ : ℤ)) - 1) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [linePointCount_insert_of_mem ho (Finset.mem_filter.mp hℓ).2]
      push_cast
      ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hR_split :
      ∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ), ((linePointCount Q ℓ : ℤ) + 1) =
        (∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ), (linePointCount Q ℓ : ℤ)) +
          (((determinedLines Q).filter (fun ℓ ↦ o ∈ ℓ)).card : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnew := @sum_new_ordinary_lines_insert Q o ho (Classical.decPred _) ‹_›
  rw [← hsplit1, hsum_not, ← hsplit2, hfilt2a, hfilt2b, hsum2a, hnew]
  linarith

private lemma six_sub_div_twelve_le {k : ℕ} (hk : 2 ≤ k) :
    (6 - (k : ℚ)) / 12 ≤ 1 / ((k : ℚ) + 1) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hk_pos]
  rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | hk3
  · norm_num
  · have h2 : (0 : ℚ) ≤ (k : ℚ) - 2 := by exact_mod_cast (by omega : 0 ≤ (k : ℤ) - 2)
    have h3 : (0 : ℚ) ≤ (k : ℚ) - 3 := by exact_mod_cast (by omega : 0 ≤ (k : ℤ) - 3)
    nlinarith

private lemma one_div_le_div_nine {k : ℕ} (hk : 2 ≤ k) :
    1 / ((k : ℚ) + 1) ≤ ((k : ℚ) + 1) / 9 := by
  have hk_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hk3 : (3 : ℚ) ≤ (k : ℚ) + 1 := by exact_mod_cast (by omega : 3 ≤ k + 1)
  rw [div_le_div_iff₀ hk_pos (by norm_num)]
  nlinarith

/-- Pointed Melchior inequality: for a finite non-collinear planar point configuration `Q` and a
point `o ∉ Q`, the sum of `(linePointCount Q ℓ + 1)⁻¹` over all determined lines `ℓ` of `Q`
avoiding `o` is at least `(1 / 12) * ∑ ℓ, linePointCount Q ℓ - Q.card / 9 + 1 / 2`. -/
theorem pointed_melchior_inequality
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))))
    {o : EuclideanSpace ℝ (Fin 2)} (ho : o ∉ Q)
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦ o ∉ ℓ] :
    (1 : ℚ) / 12 * ∑ ℓ ∈ determinedLines Q, (linePointCount Q ℓ : ℚ) -
        (Q.card : ℚ) / 9 + 1 / 2 ≤
      ∑ ℓ ∈ (determinedLines Q).filter (fun ℓ ↦ o ∉ ℓ),
        (1 : ℚ) / (linePointCount Q ℓ + 1) := by
  classical
  have hnc' :
      ¬ Collinear ℝ ((insert o Q : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    fun h ↦ hnc (h.subset (Finset.coe_subset.mpr (Finset.subset_insert o Q)))
  have hmelQ : (3 : ℚ) ≤
      ∑ ℓ ∈ determinedLines Q, ((3 : ℚ) - (linePointCount Q ℓ : ℚ)) := by
    have hq := Int.cast_le (R := ℚ).mpr (melchior_inequality_plane hnc)
    simpa only [Int.cast_sum, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using hq
  have hins :
      ∑ ℓ ∈ determinedLines (insert o Q),
          ((3 : ℚ) - (linePointCount (insert o Q) ℓ : ℚ)) =
        (∑ ℓ ∈ determinedLines Q, ((3 : ℚ) - (linePointCount Q ℓ : ℚ))) + (Q.card : ℚ) -
          ∑ ℓ ∈ @Finset.filter _ (fun ℓ ↦ o ∈ ℓ) (Classical.decPred _) (determinedLines Q),
            ((linePointCount Q ℓ : ℚ) + 1) := by
    have hq := congrArg (Int.cast (R := ℚ))
      (@melchior_insert_eq Q o ho (Classical.decPred _))
    simpa only [Int.cast_sum, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_ofNat] using hq
  have hmelQ' : (3 : ℚ) ≤
      ∑ ℓ ∈ determinedLines (insert o Q),
        ((3 : ℚ) - (linePointCount (insert o Q) ℓ : ℚ)) := by
    have hq := Int.cast_le (R := ℚ).mpr (melchior_inequality_plane hnc')
    simpa only [Int.cast_sum, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using hq
  set I : ℚ := ∑ ℓ ∈ determinedLines Q, (linePointCount Q ℓ : ℚ)
  set D : ℚ := ∑ ℓ ∈ determinedLines Q, ((3 : ℚ) - (linePointCount Q ℓ : ℚ))
  set R : ℚ :=
    ∑ ℓ ∈ @Finset.filter _ (fun ℓ ↦ o ∈ ℓ) (Classical.decPred _) (determinedLines Q),
      ((linePointCount Q ℓ : ℚ) + 1)
  have hR_le : R ≤ D + (Q.card : ℚ) - 3 := by linarith
  have hID :
      I + 2 * D = ∑ ℓ ∈ determinedLines Q, ((6 : ℚ) - (linePointCount Q ℓ : ℚ)) := by
    simp only [I, D, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_all :
      (I + 2 * D) / 12 ≤
        ∑ ℓ ∈ determinedLines Q, (1 : ℚ) / (linePointCount Q ℓ + 1) := by
    rw [hID, Finset.sum_div]
    exact Finset.sum_le_sum fun ℓ hℓ ↦
      six_sub_div_twelve_le (mem_determinedLines_iff.mp hℓ).2
  have hsum_mem :
      ∑ ℓ ∈ @Finset.filter _ (fun ℓ ↦ o ∈ ℓ) (Classical.decPred _) (determinedLines Q),
          (1 : ℚ) / (linePointCount Q ℓ + 1) ≤
        R / 9 := by
    simp only [R, Finset.sum_div]
    exact Finset.sum_le_sum fun ℓ hℓ ↦
      one_div_le_div_nine (mem_determinedLines_iff.mp (Finset.mem_filter.mp hℓ).1).2
  have hsplit := Finset.sum_filter_add_sum_filter_not (determinedLines Q)
    (fun ℓ ↦ o ∉ ℓ) (fun ℓ ↦ (1 : ℚ) / (linePointCount Q ℓ + 1))
  have hfilt_mem :
      (determinedLines Q).filter (fun ℓ ↦ ¬ (o ∉ ℓ)) =
        @Finset.filter _ (fun ℓ ↦ o ∈ ℓ) (Classical.decPred _) (determinedLines Q) :=
    filter_congr_pred (determinedLines Q) _ _ fun _ _ ↦ not_not
  rw [hfilt_mem] at hsplit
  linarith

end PointedMelchior

/-! ### Part 2: Lower bound for `n ≥ 15` and asymptotic sharpness -/

section LargeN

private lemma upperBoundCircles_le_quad {n : ℕ} (hn : 2 ≤ n) :
    (upperBoundCircles n : ℚ) ≤ 1 + ((n : ℚ) - 2) ^ 2 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hle : (m + 1) / 2 ≤ 1 + (m + 1).choose 2 := by
    rw [Nat.choose_two_right]
    rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm1
    · norm_num
    · have hmul := Nat.div_le_div_right (c := 2) (Nat.le_mul_of_pos_right (m + 1) hm1)
      exact le_trans hmul (Nat.le_add_left _ 1)
  have hch_nat : 2 * (m + 1).choose 2 = (m + 1) * m := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
  have hch_q : 2 * (((m + 1).choose 2 : ℕ) : ℚ) = ((m : ℚ) + 1) * (m : ℚ) := by
    have hq : ((2 * (m + 1).choose 2 : ℕ) : ℚ) = (((m + 1) * m : ℕ) : ℚ) :=
      congrArg Nat.cast hch_nat
    push_cast at hq
    exact hq
  have hdiv_q : (m : ℚ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℚ) := by
    have hlt := Nat.lt_mul_div_succ (m + 1) (by omega : 0 < 2)
    have hnat : m ≤ 2 * ((m + 1) / 2) := by omega
    have hq : (m : ℚ) ≤ ((2 * ((m + 1) / 2) : ℕ) : ℚ) := Nat.cast_le.mpr hnat
    push_cast at hq
    exact hq
  rw [upperBoundCircles_def]
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  rw [hsub1]
  push_cast [hle]
  linarith

/-- For every admissible planar configuration `P` of `n ≥ 15` points, at least
`upperBoundCircles n` circles are determined. -/
theorem large_n_determinedCirclesCount_ge
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsAdmissible P) (hn : 15 ≤ P.card) :
    upperBoundCircles P.card ≤ determinedCirclesCount P := by
  classical
  by_cases hbig :
      (∃ s ∈ determinedCircles P, P.card < 2 * circlePointCount P s) ∨
        (∃ ℓ ∈ determinedLines P, P.card < 2 * linePointCount P ℓ)
  · rcases hbig with ⟨s, _, hlt⟩ | ⟨ℓ, hℓ, hlt⟩
    · exact upperBoundCircles_le_of_carrier hP hn hlt (Or.inl ⟨s, rfl⟩)
    · exact upperBoundCircles_le_of_carrier hP hn hlt
        (Or.inr ⟨ℓ, (mem_determinedLines_iff.mp hℓ).1, rfl⟩)
  · push Not at hbig
    have hC_le : ∀ s ∈ determinedCircles P, circlePointCount P s ≤ P.card / 2 :=
      fun s hs ↦ by have := hbig.1 s hs; omega
    have hL_le : ∀ ℓ ∈ determinedLines P, linePointCount P ℓ ≤ P.card / 2 :=
      fun ℓ hℓ ↦ by have := hbig.2 ℓ hℓ; omega
    let C_ceil : ℤ := ⌈(((P.card : ℚ) - 1) * ((P.card : ℚ) + 2)) / 3⌉
    have hp_bound : ∀ p ∈ P,
        (3 * (C_ceil : ℚ) - 4 * (P.card : ℚ) + 22) / 36 ≤
          ∑ ℓ ∈ (determinedLines (invertErase P p)).filter (fun ℓ ↦ p ∉ ℓ),
            (1 : ℚ) / (linePointCount (invertErase P p) ℓ + 1) := by
      intro p hp
      set Q := invertErase P p
      have hQ_card : Q.card = P.card - 1 := card_invertErase hp
      have hQ_nc : ¬ Collinear ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))) :=
        not_collinear_invertErase hP hp
      have hpQ : p ∉ Q := self_notMem_invertErase P p
      have hQ_le : ∀ ℓ ∈ determinedLines Q, linePointCount Q ℓ ≤ P.card / 2 - 1 :=
        linePointCount_invertErase_le_of_le hp hL_le hC_le
      have hQ_langer : ∀ ℓ ∈ determinedLines Q, 3 * linePointCount Q ℓ ≤ 2 * Q.card := by
        intro ℓ hℓ
        have h1 := hQ_le ℓ hℓ
        omega
      have hlanger := langer_inequality_plane hQ_nc hQ_langer
      have hQ_cast : (Q.card : ℚ) = (P.card : ℚ) - 1 := by
        rw [hQ_card, Nat.cast_sub (by omega : 1 ≤ P.card), Nat.cast_one]
      have hceil_eq : ⌈((Q.card : ℚ) * ((Q.card : ℚ) + 3)) / 3⌉ = C_ceil := by
        rw [hQ_cast]
        congr 1
        ring
      rw [hceil_eq] at hlanger
      have hI_ge : (C_ceil : ℚ) ≤
          ∑ ℓ ∈ determinedLines Q, (linePointCount Q ℓ : ℚ) := by
        have hq := Int.cast_le (R := ℚ).mpr hlanger
        simpa only [Int.cast_sum, Int.cast_natCast] using hq
      have hpt := pointed_melchior_inequality hQ_nc hpQ
      rw [hQ_cast] at hpt
      linarith
    have hsum_le :
        (P.card : ℚ) * (3 * (C_ceil : ℚ) - 4 * (P.card : ℚ) + 22) / 36 ≤
          (determinedCirclesCount P : ℚ) := by
      have h1 :
          ∑ p ∈ P, (3 * (C_ceil : ℚ) - 4 * (P.card : ℚ) + 22) / 36 ≤
            ∑ p ∈ P,
              ∑ ℓ ∈ (determinedLines (invertErase P p)).filter (fun ℓ ↦ p ∉ ℓ),
                (1 : ℚ) / (linePointCount (invertErase P p) ℓ + 1) :=
        Finset.sum_le_sum hp_bound
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc',
        sum_inv_linePointCount_add_one_eq_determinedCirclesCount hP] at h1
      exact h1
    rcases (by omega : P.card = 15 ∨ 16 ≤ P.card) with hn15 | hn16
    · have hC15 : C_ceil = 80 := by
        dsimp only [C_ceil]
        rw [hn15]
        norm_num
      rw [hn15, hC15] at hsum_le
      have h84 : (84 : ℚ) < (determinedCirclesCount P : ℚ) := by linarith
      have h85 : 85 ≤ determinedCirclesCount P := Nat.cast_lt.mp h84
      have hub15 : upperBoundCircles P.card = 85 := by
        rw [hn15, upperBoundCircles_def]
        simp only [Nat.choose_two_right]
      omega
    · have hceil_le : (((P.card : ℚ) - 1) * ((P.card : ℚ) + 2)) / 3 ≤ (C_ceil : ℚ) :=
        Int.le_ceil _
      set q : ℚ := (P.card : ℚ)
      have hq16 : (16 : ℚ) ≤ q := Nat.cast_le.mpr hn16
      have hq_nonneg : 0 ≤ q := by linarith
      have h3C : (q - 1) * (q + 2) ≤ 3 * (C_ceil : ℚ) := by linarith
      have hpoly_le :
          q * ((q - 1) * (q + 2) - 4 * q + 22) / 36 ≤
            q * (3 * (C_ceil : ℚ) - 4 * q + 22) / 36 := by
        gcongr
      have hub_le : (upperBoundCircles P.card : ℚ) ≤ 1 + (q - 2) ^ 2 / 2 :=
        upperBoundCircles_le_quad (by omega)
      have hpos_diff : 0 < (q * (q - 16) * (q - 5) + 12 * (q - 9)) / 36 := by
        have ha : 0 ≤ q - 16 := by linarith
        have hb : 0 ≤ q - 5 := by linarith
        have hc : 0 < q - 9 := by linarith
        positivity
      have hid :
          q * ((q - 1) * (q + 2) - 4 * q + 22) / 36 - (1 + (q - 2) ^ 2 / 2) =
            (q * (q - 16) * (q - 5) + 12 * (q - 9)) / 36 := by
        ring
      have hlt_q : (upperBoundCircles P.card : ℚ) < (determinedCirclesCount P : ℚ) := by
        linarith
      exact (Nat.cast_lt.mp hlt_q).le

/-- Exact minimum number of determined circles `f(n) = g(n)` for every `n ≥ 15`. -/
theorem minDeterminedCircles_eq_upperBoundCircles {n : ℕ} (hn : 15 ≤ n) :
    minDeterminedCircles n = upperBoundCircles n := by
  have hle : minDeterminedCircles n ≤ upperBoundCircles n :=
    minDeterminedCircles_le_upperBoundCircles (by omega)
  obtain ⟨P, hcard, hP, hcount⟩ := exists_isAdmissible_eq_minDeterminedCircles (by omega : 4 ≤ n)
  have hge : upperBoundCircles n ≤ minDeterminedCircles n := by
    have h := large_n_determinedCirclesCount_ge hP (hcard ▸ hn)
    rwa [hcard, hcount] at h
  exact le_antisymm hle hge

/-- Main theorem on the minimum number of determined circles: `f(8) = 17` and `f(n) = g(n)` for
every `n ≥ 15`. -/
theorem erdos_506_main :
    minDeterminedCircles 8 = 17 ∧
      ∀ n : ℕ, 15 ≤ n → minDeterminedCircles n = upperBoundCircles n :=
  ⟨minDeterminedCircles_eight, fun _ hn ↦ minDeterminedCircles_eq_upperBoundCircles hn⟩

end LargeN

end Papers.arxiv_2610_18918
