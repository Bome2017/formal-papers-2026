module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20606.FivePoint
public import Papers.arxiv_2608_20606.SixPoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems and Higher-Point Support Reductions

Formalization of Section 1 (`thm:main`, `\eqref{eq:correspondence}`) and Section 10
("Further remarks") from Eren Ercan, "Ptolemaic negative type and the values q(6) and q(7)"
(`arXiv:2608.20606`), under standard Lean axioms.

## Main declarations
- `bhklUniformThresholdConjecture_at_six`: verification of Conjecture 6.4 of Baker, Huh, Kummer,
  and Lorscheid at `n = 6` (`thm:main`).
- `main_values`, `bhkl_conjecture_at_six_and_seven`, `main_theorem`: the exact evaluations
  `P(5) = log_2(9 / 4)`, `P(6) = 1`, `q(6) = log_2(9 / 4)`, `q(7) = 1`, and the resulting
  verification of the BHKL uniform rank-`2` threshold conjecture at `n = 6` and `n = 7`
  (`thm:main`).
- `completeSplit_odd_adjacent_balanced_exp_eq`: algebraic identity explaining why the balanced
  `CS(k, k)` and adjacent `CS(k - 1, k + 1)` complete-split obstructions share the same
  exponent `log_2((2k + 2) / (2k - 2))` in `\eqref{eq:BHKL-conjecture}` (Section 10).
- `sevenPoint_two_five_of_three_four`, `sevenPoint_hasNegType_of_three_four`,
  `universalPtolemaicNegTypeExp_seven_of_three_four`: reduction of `P(7) = 2 * log_2(4 / 3)` (and
  `q(8) = 2 * log_2(4 / 3)`) to the `3 + 4` sign pattern (Section 10).
- `eightPoint_two_six_and_four_four_of_three_five`, `eightPoint_hasNegType_of_three_five`,
  `universalPtolemaicNegTypeExp_eight_of_three_five`: reduction of `2 + 6`, `4 + 4`, and
  `P(8) = log_2(5 / 3)` (and `q(9) = log_2(5 / 3)`) to the `3 + 5` sign pattern (Section 10).

## Source correspondence
- `thm:main`: `bhklUniformThresholdConjecture_at_six`, `main_values`,
  `bhkl_conjecture_at_six_and_seven`, `main_theorem`.
- Section 10 ("Further remarks"): `completeSplit_odd_adjacent_balanced_exp_eq`,
  `sevenPoint_two_five_of_three_four`, `sevenPoint_hasNegType_of_three_four`,
  `universalPtolemaicNegTypeExp_seven_of_three_four`,
  `eightPoint_two_six_and_four_four_of_three_five`, `eightPoint_hasNegType_of_three_five`,
  `universalPtolemaicNegTypeExp_eight_of_three_five`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Main Theorem (`thm:main`) -/

/-- Verification of `Matroid.BHKLUniformThresholdConjecture` at `n = 6`:
`q(6) = 2 * log_2(6 / (6 - 2)) = log_2(9 / 4)`. -/
theorem bhklUniformThresholdConjecture_at_six :
    Matroid.unifTwoThreshold 6 =
      if Even 6 then 2 * Real.logb 2 ((6 : ℝ) / ((6 : ℝ) - 2))
      else Real.logb 2 (((6 : ℝ) + 1) / ((6 : ℝ) - 3)) := by
  have h6 : Even 6 := ⟨3, rfl⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h6 h), unifTwoThreshold_six, qstar_def,
    show (6 : ℝ) / ((6 : ℝ) - 2) = 3 / 2 by norm_num,
    show (2 : ℝ) * Real.logb 2 (3 / 2) = ((2 : ℕ) : ℝ) * Real.logb 2 (3 / 2) by norm_num,
    ← Real.logb_pow, show (3 / 2 : ℝ) ^ (2 : ℕ) = 9 / 4 by norm_num]

/-- Exact values of `P(5)`, `P(6)`, `q(6)`, and `q(7)` (`thm:main`). -/
theorem main_values :
    Metric.universalPtolemaicNegTypeExp 5 = Real.logb 2 (9 / 4) ∧
      Metric.universalPtolemaicNegTypeExp 6 = 1 ∧
      Matroid.unifTwoThreshold 6 = Real.logb 2 (9 / 4) ∧
      Matroid.unifTwoThreshold 7 = 1 :=
  ⟨universalPtolemaicNegTypeExp_five.trans qstar_def,
    universalPtolemaicNegTypeExp_six,
    unifTwoThreshold_six.trans qstar_def,
    unifTwoThreshold_seven⟩

/-- Conjecture 6.4 of Baker, Huh, Kummer, and Lorscheid holds for `n = 6` and `n = 7`
(`thm:main`). -/
theorem bhkl_conjecture_at_six_and_seven :
    (Matroid.unifTwoThreshold 6 =
      if Even 6 then 2 * Real.logb 2 ((6 : ℝ) / ((6 : ℝ) - 2))
      else Real.logb 2 (((6 : ℝ) + 1) / ((6 : ℝ) - 3))) ∧
    (Matroid.unifTwoThreshold 7 =
      if Even 7 then 2 * Real.logb 2 ((7 : ℝ) / ((7 : ℝ) - 2))
      else Real.logb 2 (((7 : ℝ) + 1) / ((7 : ℝ) - 3))) :=
  ⟨bhklUniformThresholdConjecture_at_six, bhklUniformThresholdConjecture_at_seven⟩

/-- Combined statement of `thm:main`: exact values of `P(5)`, `P(6)`, `q(6)`, and `q(7)`,
together with the `n = 6, 7` cases of the BHKL uniform threshold formula. -/
theorem main_theorem :
    Metric.universalPtolemaicNegTypeExp 5 = Real.logb 2 (9 / 4) ∧
      Metric.universalPtolemaicNegTypeExp 6 = 1 ∧
      Matroid.unifTwoThreshold 6 = Real.logb 2 (9 / 4) ∧
      Matroid.unifTwoThreshold 7 = 1 ∧
      (Matroid.unifTwoThreshold 6 =
        if Even 6 then 2 * Real.logb 2 ((6 : ℝ) / ((6 : ℝ) - 2))
        else Real.logb 2 (((6 : ℝ) + 1) / ((6 : ℝ) - 3))) ∧
      (Matroid.unifTwoThreshold 7 =
        if Even 7 then 2 * Real.logb 2 ((7 : ℝ) / ((7 : ℝ) - 2))
        else Real.logb 2 (((7 : ℝ) + 1) / ((7 : ℝ) - 3))) :=
  ⟨main_values.1, main_values.2.1, main_values.2.2.1, main_values.2.2.2,
    bhkl_conjecture_at_six_and_seven.1, bhkl_conjecture_at_six_and_seven.2⟩

/-! ### Private helpers for Section 10 reductions -/

private lemma posCount_add_negCount_le_univ {X : Type*} [Fintype X] (c : X → ℝ) :
    posCount c + negCount c ≤ Fintype.card X := by
  classical
  let P : Finset X := Finset.univ.filter fun x ↦ 0 < c x
  let N : Finset X := Finset.univ.filter fun x ↦ c x < 0
  have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun x hxP hxN ↦
    by linarith [(Finset.mem_filter.mp hxP).2, (Finset.mem_filter.mp hxN).2]
  rw [posCount_def, negCount_def, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ (P ∪ N)

private lemma negTypeFormSelf_nonpos_of_posCount_add_negCount_le_six {X : Type*} [Fintype X]
    [MetricSpace X] [Metric.IsPtolemaic X] {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {c : X → ℝ} (hc_sum : ∑ x, c x = 0) (hle : posCount c + negCount c ≤ 6) :
    Metric.negTypeFormSelf X q c ≤ 0 := by
  classical
  let P : Finset X := Finset.univ.filter fun x ↦ 0 < c x
  let N : Finset X := Finset.univ.filter fun x ↦ c x < 0
  let S : Finset X := Finset.univ.filter fun x ↦ c x ≠ 0
  have hS_sub : S ⊆ P ∪ N := fun x hx ↦ by
    simp only [S, P, N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact lt_or_gt_of_ne hx.symm
  have hcard : Fintype.card ↥S ≤ 6 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_card hS_sub).trans ((Finset.card_union_le P N).trans
      (by simpa only [posCount_def, negCount_def] using hle))
  let cS : ↥S → ℝ := fun u ↦ c u.1
  have hcS_sum : ∑ u : ↥S, cS u = 0 := by
    rw [Finset.sum_coe_sort S c, Finset.sum_filter]
    trans ∑ x : X, c x
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : c x = 0 <;> simp [hx]
    · exact hc_sum
  have hform : Metric.negTypeFormSelf (↥S) q cS = Metric.negTypeFormSelf X q c := by
    simp only [Metric.negTypeFormSelf_def, cS, Subtype.dist_eq]
    have hinner (x : X) : (∑ v : ↥S, c x * c v.1 * dist x v.1 ^ q) =
        ∑ y : X, c x * c y * dist x y ^ q := by
      rw [Finset.sum_coe_sort S (fun y ↦ c x * c y * dist x y ^ q), Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : c y = 0 <;> simp [hy]
    have houter : (∑ u : ↥S, ∑ v : ↥S, c u.1 * c v.1 * dist u.1 v.1 ^ q) =
        ∑ u : ↥S, ∑ y : X, c u.1 * c y * dist u.1 y ^ q :=
      Finset.sum_congr rfl fun u _ ↦ hinner u.1
    rw [houter, Finset.sum_coe_sort S (fun x ↦ ∑ y : X, c x * c y * dist x y ^ q),
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : c x = 0 <;> simp [hx]
  rw [← hform]
  exact (Metric.hasNegType_iff_forall_fintype.mp (sixPoint_hasNegType_of_le_one hcard hq0 hq1))
    cS hcS_sum

private lemma hasCardSignPatternNegType_one_of_le_one
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (m : ℕ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (b : ℕ) :
    HasCardSignPatternNegType C m q 1 b := by
  classical
  rw [hasCardSignPatternNegType_def]
  intro X _ _ _ _ c hc ha _
  rw [Metric.negTypeFormSelf_eq_negTypeForm]
  exact oneAnchor_subunit hq0 hq1 id hc (by simpa only [posCount_def] using ha)

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons i s hi ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i).add ih

private lemma hasCardSignPatternNegType_of_succ_right
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop} {m : ℕ} {q : ℝ}
    {a b : ℕ} (habm : a + b < m) (hb1 : 1 ≤ b)
    (hsucc : HasCardSignPatternNegType C m q a (b + 1)) :
    HasCardSignPatternNegType C m q a b := by
  classical
  rw [hasCardSignPatternNegType_def] at hsucc ⊢
  intro X _ inst hm hC c hc ha hb
  let P : Finset X := Finset.univ.filter fun x ↦ 0 < c x
  let N : Finset X := Finset.univ.filter fun x ↦ c x < 0
  have hP_card : P.card = a := by simpa only [posCount_def] using ha
  have hN_card : N.card = b := by simpa only [negCount_def] using hb
  have hPN_lt : (P ∪ N).card < Fintype.card X := by
    have hle := Finset.card_union_le P N
    omega
  have hex_zero : ∃ z₀ : X, z₀ ∉ P ∪ N := by
    by_contra hall
    push Not at hall
    have huniv : P ∪ N = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ] at hPN_lt
    exact lt_irrefl _ hPN_lt
  obtain ⟨z₀, hz₀_not⟩ := hex_zero
  have hz₀_eq : c z₀ = 0 := by
    simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hz₀_not
    linarith
  have hN_nonempty : N.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hpN⟩ := hN_nonempty
  have hcp_neg : c p < 0 := (Finset.mem_filter.mp hpN).2
  have hpz₀ : p ≠ z₀ := fun h ↦ by linarith [h ▸ hz₀_eq]
  let cPert : ℝ → X → ℝ := fun t x ↦
    if x = z₀ then -t else if x = p then c p + t else c x
  have hcPert_zero : cPert 0 = c := by
    ext x
    by_cases hxz : x = z₀
    · rw [hxz]; simp [cPert, hz₀_eq]
    · by_cases hxp : x = p
      · rw [hxp]; simp [cPert, hpz₀]
      · simp [cPert, hxz, hxp]
  have hcPert_cont : Continuous (fun t : ℝ ↦ Metric.negTypeFormSelf X q (cPert t)) := by
    simp only [Metric.negTypeFormSelf_def]
    refine continuous_sum_real _ _ fun x ↦ continuous_sum_real _ _ fun y ↦ ?_
    have hc_cont (u : X) : Continuous (fun t : ℝ ↦ cPert t u) := by
      dsimp only [cPert]
      by_cases huz : u = z₀
      · simp only [huz, ↓reduceIte]; exact continuous_neg
      · by_cases hup : u = p
        · simp only [hup, hpz₀, ↓reduceIte]
          exact continuous_const.add (continuous_id : Continuous (fun t : ℝ ↦ t))
        · simp only [huz, hup, ↓reduceIte]; exact continuous_const
    exact ((hc_cont x).mul (hc_cont y)).mul continuous_const
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Metric.negTypeFormSelf X q (cPert t) ≤ 0 := by
    have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < t := self_mem_nhdsWithin
    have hlt : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < -c p :=
      nhdsWithin_le_nhds (Iio_mem_nhds (neg_pos.mpr hcp_neg))
    filter_upwards [hpos, hlt] with t ht0 ht_lt
    have hsum_t : ∑ x : X, cPert t x = 0 := by
      have hdiff (x : X) : cPert t x - c x =
          (if x = z₀ then -t else 0) + (if x = p then t else 0) := by
        by_cases hxz : x = z₀
        · rw [hxz]; simp [cPert, hz₀_eq, hpz₀.symm]
        · by_cases hxp : x = p
          · rw [hxp]; simp [cPert, hpz₀]
          · simp [cPert, hxz, hxp]
      have hsum_diff : ∑ x : X, (cPert t x - c x) = 0 := by
        simp_rw [hdiff, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      rw [Finset.sum_sub_distrib, hc, sub_zero] at hsum_diff
      exact hsum_diff
    have hpos_t : posCount (cPert t) = a := by
      rw [posCount_def, ← ha, posCount_def]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxz : x = z₀
      · rw [hxz]
        simp only [cPert, ↓reduceIte, hz₀_eq]
        constructor <;> intro h <;> linarith
      · by_cases hxp : x = p
        · rw [hxp]
          simp only [cPert, hpz₀, ↓reduceIte]
          constructor <;> intro h <;> linarith
        · simp [cPert, hxz, hxp]
    have hneg_t : negCount (cPert t) = b + 1 := by
      have hfilt : (Finset.univ.filter fun x : X ↦ cPert t x < 0) = insert z₀ N := by
        ext x
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hxz : x = z₀
        · rw [hxz]
          simp only [cPert, ↓reduceIte, true_or, iff_true]
          linarith
        · by_cases hxp : x = p
          · rw [hxp]
            simp only [cPert, hpz₀, ↓reduceIte, false_or]
            exact ⟨fun _ ↦ hcp_neg, fun _ ↦ by linarith⟩
          · simp [cPert, hxz, hxp]
      have hz₀_not_N : z₀ ∉ N := fun h ↦ hz₀_not (Finset.mem_union_right P h)
      rw [negCount_def, hfilt, Finset.card_insert_of_notMem hz₀_not_N, hN_card]
    exact hsucc X hm hC (cPert t) hsum_t hpos_t hneg_t
  have htend : Filter.Tendsto (fun t : ℝ ↦ Metric.negTypeFormSelf X q (cPert t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Metric.negTypeFormSelf X q c)) := by
    rw [← hcPert_zero]
    exact (hcPert_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend hev

/-! ### Section 10: Further remarks and higher-point reductions -/

/-- The adjacent complete-split space `CS(k - 1, k + 1)` and balanced complete-split space
`CS(k, k)` on `2 * k` points share the exact same upper-bound exponent
`log_2((k + 1) / (k - 1)) = log_2(((2k + 1) + 1) / ((2k + 1) - 3))` from the odd-`n` formula in
`\eqref{eq:BHKL-conjecture}` (Section 10). -/
theorem completeSplit_odd_adjacent_balanced_exp_eq {k : ℕ} (hk : 2 ≤ k) :
    Real.logb 2 ((((k - 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) /
        (((k - 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1))) =
      Real.logb 2 (((k : ℝ) + 1) * (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ∧
    Real.logb 2 (((k : ℝ) + 1) * (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) =
      Real.logb 2 ((((2 * k + 1 : ℕ) : ℝ) + 1) / (((2 * k + 1 : ℕ) : ℝ) - 3)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have h1 : (((k - 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) /
      (((k - 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) =
      ((k : ℝ) + 1) * (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    rw [hksub]
    push_cast
    field_simp [hk0, hk1]
    ring
  have h2 : ((k : ℝ) + 1) * (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
      (((2 * k + 1 : ℕ) : ℝ) + 1) / (((2 * k + 1 : ℕ) : ℝ) - 3) := by
    push_cast
    rw [show 2 * (k : ℝ) + 1 - 3 = 2 * ((k : ℝ) - 1) by ring]
    field_simp [hk0, hk1]
    ring
  exact ⟨congrArg (Real.logb 2) h1, congrArg (Real.logb 2) h2⟩

/-- For `0 < q ≤ 1`, validity of the `3 + 4` sign pattern on `7`-point Ptolemaic metric spaces
implies validity of the `2 + 5` sign pattern via `neighbor_reduction_card` and
`oneAnchor_subunit` (Section 10). -/
theorem sevenPoint_two_five_of_three_four {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (h34 : HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) 7 q 3 4) :
    HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) 7 q 2 5 :=
  neighbor_reduction_card isInversionClosed_isPtolemaic hq0
    (hasCardSignPatternNegType_one_of_le_one _ 7 hq0 hq1 6) h34

/-- For any `0 < q ≤ 1`, validity of the `3 + 4` sign pattern on `7`-point Ptolemaic metric
spaces implies `q`-negative type for every Ptolemaic metric space on at most `7` points
(Section 10). -/
theorem sevenPoint_hasNegType_of_three_four {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (h34 : HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) 7 q 3 4)
    {X : Type*} [Fintype X] [MetricSpace X] [Metric.IsPtolemaic X] (hcard : Fintype.card X ≤ 7) :
    Metric.HasNegType X q := by
  classical
  rw [Metric.hasNegType_iff_forall_fintype]
  suffices h : ∀ c : X → ℝ, ∑ x, c x = 0 → posCount c ≤ negCount c →
      Metric.negTypeFormSelf X q c ≤ 0 by
    intro c hc
    by_cases hle : posCount c ≤ negCount c
    · exact h c hc hle
    · rw [← Metric.negTypeFormSelf_neg]
      exact h (-c) (by simp [hc]) (by simpa using (Nat.not_le.mp hle).le)
  intro c hc hle
  by_cases h6 : posCount c + negCount c ≤ 6
  · exact negTypeFormSelf_nonpos_of_posCount_add_negCount_le_six hq0 hq1 hc h6
  have hsum7 : posCount c + negCount c = 7 := by
    have hu := posCount_add_negCount_le_univ c
    omega
  have hcard7 : Fintype.card X = 7 := by
    have hu := posCount_add_negCount_le_univ c
    omega
  let e : X ≃ Fin 7 := (Fintype.equivFin X).trans (finCongr hcard7)
  let inst : MetricSpace (Fin 7) := MetricSpace.induced e.symm e.symm.injective inferInstance
  let eIso : X ≃ᵢ Fin 7 :=
    { toEquiv := e
      isometry_toFun := fun x y ↦ by
        simp only [edist_dist]
        congr 1
        change @dist (Fin 7) inst.toDist (e x) (e y) = dist x y
        change dist (e.symm (e x)) (e.symm (e y)) = dist x y
        simp }
  have hptol : @Metric.IsPtolemaic (Fin 7) inst.toPseudoMetricSpace :=
    @Metric.IsPtolemaic.of_isometryEquiv X (Fin 7) inferInstance inst.toPseudoMetricSpace eIso
      inferInstance
  let c' : Fin 7 → ℝ := c ∘ e.symm
  have hc'_sum : ∑ i : Fin 7, c' i = 0 := by
    rw [Fintype.sum_equiv e.symm c' c fun _ ↦ rfl]
    exact hc
  have hpos_eq : posCount c' = posCount c := by
    rw [posCount_def, posCount_def]
    exact Finset.card_bij (fun i _ ↦ e.symm i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', Function.comp_apply] at hi ⊢
        exact hi)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun x hx ↦ ⟨e x, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', Function.comp_apply,
          Equiv.symm_apply_apply] at hx ⊢
        exact hx, by simp⟩)
  have hneg_eq : negCount c' = negCount c := by
    rw [negCount_def, negCount_def]
    exact Finset.card_bij (fun i _ ↦ e.symm i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', Function.comp_apply] at hi ⊢
        exact hi)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun x hx ↦ ⟨e x, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', Function.comp_apply,
          Equiv.symm_apply_apply] at hx ⊢
        exact hx, by simp⟩)
  have hform : Metric.negTypeFormSelf X q c =
      @Metric.negTypeFormSelf (Fin 7) inst.toPseudoMetricSpace _ q c' := by
    simp only [Metric.negTypeFormSelf_def]
    rw [← Fintype.sum_equiv e.symm (fun i ↦ ∑ j, c' i * c' j *
      (@dist (Fin 7) inst.toDist i j) ^ q) _ (fun i ↦ by
      rw [← Fintype.sum_equiv e.symm (fun j ↦ c' i * c' j *
        (@dist (Fin 7) inst.toDist i j) ^ q) _ (fun j ↦ by
        change c (e.symm i) * c (e.symm j) * dist (e.symm i) (e.symm j) ^ q = _
        rfl)])]
  rw [hform]
  have hpos_cases : posCount c = 1 ∨ posCount c = 2 ∨ posCount c = 3 := by
    have h0 : posCount c ≠ 0 := by
      intro h0
      have hz := eq_zero_of_posCount_eq_zero hc h0
      subst hz
      simp [posCount_def, negCount_def] at hsum7
    omega
  rcases hpos_cases with h1 | h2 | h3
  · have hpat := hasCardSignPatternNegType_one_of_le_one (fun Y _ _ ↦ Metric.IsPtolemaic Y)
      7 hq0 hq1 6
    rw [hasCardSignPatternNegType_def] at hpat
    exact @hpat (Fin 7) inferInstance inst (Fintype.card_fin 7) hptol c' hc'_sum
      (by omega) (by omega)
  · have hpat := sevenPoint_two_five_of_three_four hq0 hq1 h34
    rw [hasCardSignPatternNegType_def] at hpat
    exact @hpat (Fin 7) inferInstance inst (Fintype.card_fin 7) hptol c' hc'_sum
      (by omega) (by omega)
  · rw [hasCardSignPatternNegType_def] at h34
    exact @h34 (Fin 7) inferInstance inst (Fintype.card_fin 7) hptol c' hc'_sum
      (by omega) (by omega)

/-- Reduction of the seven-point threshold statement `P(7) = 2 * log_2(4 / 3)` (equivalently
`q(8) = 2 * log_2(4 / 3)`) to the `3 + 4` sign pattern on `7`-point Ptolemaic spaces
(Section 10). -/
theorem universalPtolemaicNegTypeExp_seven_of_three_four
    (h34 : HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X)
      7 (2 * Real.logb 2 (4 / 3)) 3 4) :
    Metric.universalPtolemaicNegTypeExp 7 = 2 * Real.logb 2 (4 / 3) ∧
      Matroid.unifTwoThreshold 8 = 2 * Real.logb 2 (4 / 3) := by
  have hq0 : 0 < 2 * Real.logb 2 (4 / 3) :=
    mul_pos two_pos (Real.logb_pos one_lt_two (by norm_num))
  have hq1 : 2 * Real.logb 2 (4 / 3) ≤ 1 := by
    rw [show (2 : ℝ) * Real.logb 2 (4 / 3) = ((2 : ℕ) : ℝ) * Real.logb 2 (4 / 3) by norm_num,
      ← Real.logb_pow, ← Real.logb_self_eq_one one_lt_two]
    exact (Real.logb_le_logb one_lt_two (by norm_num) zero_lt_two).mpr (by norm_num)
  have hmem : 2 * Real.logb 2 (4 / 3) ∈ Metric.ptolemaicNegTypeExpSet 7 := by
    rw [Metric.mem_ptolemaicNegTypeExpSet_iff]
    exact ⟨hq0, fun _ _ _ _ hcard ↦ sevenPoint_hasNegType_of_three_four hq0 hq1 h34 hcard.le⟩
  have hlb : 2 * Real.logb 2 (4 / 3) ≤ Metric.universalPtolemaicNegTypeExp 7 := by
    rw [Metric.universalPtolemaicNegTypeExp_def]
    exact le_csSup (Metric.ptolemaicNegTypeExpSet_bddAbove (by omega)) hmem
  have hub : Metric.universalPtolemaicNegTypeExp 7 ≤ 2 * Real.logb 2 (4 / 3) := by
    have h := Metric.universalPtolemaicNegTypeExp_le_logb_completeSplit (p := 3) (r := 4)
      (by omega) (by omega)
    norm_num at h
    rwa [show (16 / 9 : ℝ) = (4 / 3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Nat.cast_ofNat] at h
  have hP7 : Metric.universalPtolemaicNegTypeExp 7 = 2 * Real.logb 2 (4 / 3) :=
    le_antisymm hub hlb
  have hq8 : Matroid.unifTwoThreshold 8 = 2 * Real.logb 2 (4 / 3) := by
    rw [Matroid.unifTwoThreshold_eq_universalPtolemaicNegTypeExp (by omega)]
    exact hP7
  exact ⟨hP7, hq8⟩

/-- For `0 < q ≤ 1`, validity of the `3 + 5` sign pattern on `8`-point Ptolemaic metric spaces
implies both the `2 + 6` pattern (via `neighbor_reduction_card` with `1 + 7`) and the balanced
`4 + 4` pattern (via `balanced_reduction_card`) (Section 10). -/
theorem eightPoint_two_six_and_four_four_of_three_five {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (h35 : HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) 8 q 3 5) :
    HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) 8 q 2 6 ∧
      HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) 8 q 4 4 :=
  ⟨neighbor_reduction_card isInversionClosed_isPtolemaic hq0
      (hasCardSignPatternNegType_one_of_le_one _ 8 hq0 hq1 7) h35,
    balanced_reduction_card isInversionClosed_isPtolemaic hq0 (k := 4) h35⟩

/-- For any `0 < q ≤ 1`, validity of the `3 + 5` sign pattern on `8`-point Ptolemaic metric
spaces implies `q`-negative type for every `8`-point Ptolemaic metric space (Section 10). -/
theorem eightPoint_hasNegType_of_three_five {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (h35 : HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) 8 q 3 5)
    {X : Type*} [Fintype X] [MetricSpace X] [Metric.IsPtolemaic X] (hcard : Fintype.card X = 8) :
    Metric.HasNegType X q := by
  classical
  rw [Metric.hasNegType_iff_forall_fintype]
  suffices h : ∀ c : X → ℝ, ∑ x, c x = 0 → posCount c ≤ negCount c →
      Metric.negTypeFormSelf X q c ≤ 0 by
    intro c hc
    by_cases hle : posCount c ≤ negCount c
    · exact h c hc hle
    · rw [← Metric.negTypeFormSelf_neg]
      exact h (-c) (by simp [hc]) (by simpa using (Nat.not_le.mp hle).le)
  intro c hc hle
  by_cases h6 : posCount c + negCount c ≤ 6
  · exact negTypeFormSelf_nonpos_of_posCount_add_negCount_le_six hq0 hq1 hc h6
  let e : X ≃ Fin 8 := (Fintype.equivFin X).trans (finCongr hcard)
  let inst : MetricSpace (Fin 8) := MetricSpace.induced e.symm e.symm.injective inferInstance
  let eIso : X ≃ᵢ Fin 8 :=
    { toEquiv := e
      isometry_toFun := fun x y ↦ by
        simp only [edist_dist]
        congr 1
        change @dist (Fin 8) inst.toDist (e x) (e y) = dist x y
        change dist (e.symm (e x)) (e.symm (e y)) = dist x y
        simp }
  have hptol : @Metric.IsPtolemaic (Fin 8) inst.toPseudoMetricSpace :=
    @Metric.IsPtolemaic.of_isometryEquiv X (Fin 8) inferInstance inst.toPseudoMetricSpace eIso
      inferInstance
  let c' : Fin 8 → ℝ := c ∘ e.symm
  have hc'_sum : ∑ i : Fin 8, c' i = 0 := by
    rw [Fintype.sum_equiv e.symm c' c fun _ ↦ rfl]
    exact hc
  have hpos_eq : posCount c' = posCount c := by
    rw [posCount_def, posCount_def]
    exact Finset.card_bij (fun i _ ↦ e.symm i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', Function.comp_apply] at hi ⊢
        exact hi)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun x hx ↦ ⟨e x, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', Function.comp_apply,
          Equiv.symm_apply_apply] at hx ⊢
        exact hx, by simp⟩)
  have hneg_eq : negCount c' = negCount c := by
    rw [negCount_def, negCount_def]
    exact Finset.card_bij (fun i _ ↦ e.symm i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', Function.comp_apply] at hi ⊢
        exact hi)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun x hx ↦ ⟨e x, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', Function.comp_apply,
          Equiv.symm_apply_apply] at hx ⊢
        exact hx, by simp⟩)
  have hform : Metric.negTypeFormSelf X q c =
      @Metric.negTypeFormSelf (Fin 8) inst.toPseudoMetricSpace _ q c' := by
    simp only [Metric.negTypeFormSelf_def]
    rw [← Fintype.sum_equiv e.symm (fun i ↦ ∑ j, c' i * c' j *
      (@dist (Fin 8) inst.toDist i j) ^ q) _ (fun i ↦ by
      rw [← Fintype.sum_equiv e.symm (fun j ↦ c' i * c' j *
        (@dist (Fin 8) inst.toDist i j) ^ q) _ (fun j ↦ by
        change c (e.symm i) * c (e.symm j) * dist (e.symm i) (e.symm j) ^ q = _
        rfl)])]
  rw [hform]
  have hu := posCount_add_negCount_le_univ c
  have hsum_cases : posCount c + negCount c = 7 ∨ posCount c + negCount c = 8 := by omega
  have h0 : posCount c ≠ 0 := by
    intro h0
    have hz := eq_zero_of_posCount_eq_zero hc h0
    subst hz
    simp [posCount_def, negCount_def] at h6
  rcases hsum_cases with h7 | h8
  · have h34_8 : HasCardSignPatternNegType (fun Y _ _ ↦ Metric.IsPtolemaic Y) 8 q 3 4 :=
      hasCardSignPatternNegType_of_succ_right (by omega) (by omega) h35
    have h25_8 : HasCardSignPatternNegType (fun Y _ _ ↦ Metric.IsPtolemaic Y) 8 q 2 5 :=
      neighbor_reduction_card isInversionClosed_isPtolemaic hq0
        (hasCardSignPatternNegType_one_of_le_one _ 8 hq0 hq1 6) h34_8
    have hpos_cases : posCount c = 1 ∨ posCount c = 2 ∨ posCount c = 3 := by omega
    rcases hpos_cases with h1 | h2 | h3
    · have hpat := hasCardSignPatternNegType_one_of_le_one (fun Y _ _ ↦ Metric.IsPtolemaic Y)
        8 hq0 hq1 6
      rw [hasCardSignPatternNegType_def] at hpat
      exact @hpat (Fin 8) inferInstance inst (Fintype.card_fin 8) hptol c' hc'_sum
        (by omega) (by omega)
    · rw [hasCardSignPatternNegType_def] at h25_8
      exact @h25_8 (Fin 8) inferInstance inst (Fintype.card_fin 8) hptol c' hc'_sum
        (by omega) (by omega)
    · rw [hasCardSignPatternNegType_def] at h34_8
      exact @h34_8 (Fin 8) inferInstance inst (Fintype.card_fin 8) hptol c' hc'_sum
        (by omega) (by omega)
  · obtain ⟨h26_8, h44_8⟩ := eightPoint_two_six_and_four_four_of_three_five hq0 hq1 h35
    have hpos_cases : posCount c = 1 ∨ posCount c = 2 ∨ posCount c = 3 ∨ posCount c = 4 := by
      omega
    rcases hpos_cases with h1 | h2 | h3 | h4
    · have hpat := hasCardSignPatternNegType_one_of_le_one (fun Y _ _ ↦ Metric.IsPtolemaic Y)
        8 hq0 hq1 7
      rw [hasCardSignPatternNegType_def] at hpat
      exact @hpat (Fin 8) inferInstance inst (Fintype.card_fin 8) hptol c' hc'_sum
        (by omega) (by omega)
    · rw [hasCardSignPatternNegType_def] at h26_8
      exact @h26_8 (Fin 8) inferInstance inst (Fintype.card_fin 8) hptol c' hc'_sum
        (by omega) (by omega)
    · rw [hasCardSignPatternNegType_def] at h35
      exact @h35 (Fin 8) inferInstance inst (Fintype.card_fin 8) hptol c' hc'_sum
        (by omega) (by omega)
    · rw [hasCardSignPatternNegType_def] at h44_8
      exact @h44_8 (Fin 8) inferInstance inst (Fintype.card_fin 8) hptol c' hc'_sum
        (by omega) (by omega)

/-- Reduction of the eight-point threshold statement `P(8) = log_2(5 / 3)` (equivalently
`q(9) = log_2(5 / 3)`) to the `3 + 5` sign pattern on `8`-point Ptolemaic spaces
(Section 10). -/
theorem universalPtolemaicNegTypeExp_eight_of_three_five
    (h35 : HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X)
      8 (Real.logb 2 (5 / 3)) 3 5) :
    Metric.universalPtolemaicNegTypeExp 8 = Real.logb 2 (5 / 3) ∧
      Matroid.unifTwoThreshold 9 = Real.logb 2 (5 / 3) := by
  have hq0 : 0 < Real.logb 2 (5 / 3) := Real.logb_pos one_lt_two (by norm_num)
  have hq1 : Real.logb 2 (5 / 3) ≤ 1 := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact (Real.logb_le_logb one_lt_two (by norm_num) zero_lt_two).mpr (by norm_num)
  have hmem : Real.logb 2 (5 / 3) ∈ Metric.ptolemaicNegTypeExpSet 8 := by
    rw [Metric.mem_ptolemaicNegTypeExpSet_iff]
    exact ⟨hq0, fun _ _ _ _ hcard ↦ eightPoint_hasNegType_of_three_five hq0 hq1 h35 hcard⟩
  have hlb : Real.logb 2 (5 / 3) ≤ Metric.universalPtolemaicNegTypeExp 8 := by
    rw [Metric.universalPtolemaicNegTypeExp_def]
    exact le_csSup (Metric.ptolemaicNegTypeExpSet_bddAbove (by omega)) hmem
  have hub : Metric.universalPtolemaicNegTypeExp 8 ≤ Real.logb 2 (5 / 3) := by
    have h := Metric.universalPtolemaicNegTypeExp_le_logb_completeSplit (p := 4) (r := 4)
      (by omega) (by omega)
    norm_num at h
    exact h
  have hP8 : Metric.universalPtolemaicNegTypeExp 8 = Real.logb 2 (5 / 3) :=
    le_antisymm hub hlb
  have hq9 : Matroid.unifTwoThreshold 9 = Real.logb 2 (5 / 3) := by
    rw [Matroid.unifTwoThreshold_eq_universalPtolemaicNegTypeExp (by omega)]
    exact hP8
  exact ⟨hP8, hq9⟩

end Papers.arxiv_2608_20606
