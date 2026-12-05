module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torgeir Aambø, "Collective deterrence as a
   classification problem: Voting rules, deterrence credibility, and escalation risk",
   arXiv:2604.08482, https://arxiv.org/abs/2604.08482. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_08482/README.md.
-/

public import Papers.arxiv_2604_08482.FourMemberEvaluators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Numerical Summaries and Comparisons for the Four-Member Deterrence Example

Verified summary statistics, individual baseline evaluations, decimal bounds, scheme comparisons,
discrete-threshold Youden's `J` evaluations, and 13-environment majority-rule averages for the
four-member coalition example of Torgeir Aambø, *Collective deterrence as a classification problem:
Voting rules, deterrence credibility, and escalation risk* (`arXiv:2604.08482`,
Sections 4.3–4.5 and 5).

## Main declarations

- **Summary statistics** (`meanAucQ`, `minAucQ`, `maxAucQ`, `meanTrapz41Q`, `minTrapz41Q`,
  `maxTrapz41Q`, `meanYoudenJMaxQ`, `minYoudenJMaxQ`, `maxYoudenJMaxQ`): mean, minimum, and maximum
  across the 14 environments in `table1PQ` for all 7 schemes in `CoalitionScheme`, with exact
  rational closed forms (`meanAucQ_eq`, `meanTrapz41Q_eq`, `meanYoudenJMaxQ_eq`, etc.).
- **Tight decimal bounds and strict comparisons** (`auc_summary_intervals`,
  `trapz41_summary_intervals`, `youdenJMax_summary_intervals`, `meanAucQ_unbiased_lt_technology`,
  `meanAucQ_unbiased_lt_twoBloc`, `meanTrapz41Q_unbiased_lt_technology`,
  `meanYoudenJMaxQ_unbiased_lt_technology`, `meanYoudenJMaxQ_unbiased_lt_twoBloc`).
- **Discrete-threshold Youden's `J` evaluations** (`meanYoudenJAtIntQ`, `meanYoudenJAtIntQ_eq`,
  `meanYoudenJAtIntQ_lt_two`, `meanYoudenJAtIntQ_veto_lt_one`, `meanYoudenJAtIntQ_dictator_eq`,
  `youdenJQ_unbiased_two_eq_max`, `youdenJQ_technology_pair4_two_eq_max`,
  `youdenJQ_twoBloc_pair0_two_lt_max`, `youdenJQ_veto_pair3_one_lt_max`).
- **Baseline checks** (`openGridTrapz41Q_dictator_pair0`, `openGridTrapz41Q_dictator_pair7`,
  `openGridTrapz41Q_dictator_pair8`, `openGridTrapz41Q_pair0_sym`,
  `weightedScoreAucQ_dictator_pair7_pair8`).
- **Section 5 13-environment majority-rule averages** (`avgRetaliation13Q`, `avgEscalation13Q`,
  `avgRetaliation13Q_eq`, `avgRetaliation13Q_bounds`, `avgEscalation13Q_eq`,
  `avgEscalation13Q_bounds`).

## Source correspondence

- `3-ROC.tex` (Section 4.3 `ssec:the-example`): `openGridTrapz41Q_dictator_pair0`,
  `openGridTrapz41Q_dictator_pair7`, `openGridTrapz41Q_dictator_pair8`,
  `openGridTrapz41Q_pair0_sym`, `weightedScoreAucQ_dictator_pair7_pair8`.
- `3-ROC.tex` (Section 4.4 `table:AUC-statistics`): `meanAucQ_eq`, `minAucQ_eq`, `maxAucQ_eq`,
  `meanTrapz41Q_eq`, `minTrapz41Q_eq`, `maxTrapz41Q_eq`, `auc_summary_intervals`,
  `trapz41_summary_intervals`, `meanAucQ_unbiased_lt_technology`,
  `meanTrapz41Q_unbiased_lt_technology`.
- `3-ROC.tex` (Section 4.5 `table:J-statistics` and Remark 4.1): `meanYoudenJMaxQ_eq`,
  `minYoudenJMaxQ_eq`, `maxYoudenJMaxQ_eq`, `youdenJMax_summary_intervals`,
  `meanYoudenJMaxQ_unbiased_lt_technology`, `meanYoudenJMaxQ_unbiased_lt_twoBloc`,
  `meanYoudenJAtIntQ_lt_two`, `meanYoudenJAtIntQ_veto_lt_one`, `youdenJQ_unbiased_two_eq_max`,
  `youdenJQ_technology_pair4_two_eq_max`.
- `4-conclusions.tex` (Section 5): `avgRetaliation13Q`, `avgRetaliation13Q_eq`,
  `avgRetaliation13Q_bounds`, `avgEscalation13Q`, `avgEscalation13Q_eq`, `avgEscalation13Q_bounds`.

## Formalization Notes

Discrepancies between the exact numerical values proved here and `3-ROC.tex` (specifically
`dictator` AUC exceeding `0.5` under tie-adjusted Mann–Whitney AUC versus the `(0, 0)`-omitted
grid `openGridTrapz41Q`, `technology` outperforming `unbiased` on mean AUC and mean Youden's `J`,
and `geographical` max AUC) are documented in `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_08482

/-! ### Exact numerical statistics across the 14 environments and 7 schemes -/

section TableStatistics

/-- Mean tie-adjusted Mann–Whitney AUC of scheme `s` across the 14 environments. -/
def meanAucQ (s : CoalitionScheme) : ℚ :=
  (∑ k : Fin 14, weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) / 14
/-- Minimum tie-adjusted Mann–Whitney AUC of scheme `s` across the 14 environments. -/
def minAucQ (s : CoalitionScheme) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin 14 ↦ weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2)
/-- Maximum tie-adjusted Mann–Whitney AUC of scheme `s` across the 14 environments. -/
def maxAucQ (s : CoalitionScheme) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin 14 ↦ weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2)
/-- Mean 41-point open-grid trapezoidal AUC of scheme `s` across the 14 environments. -/
def meanTrapz41Q (s : CoalitionScheme) : ℚ :=
  (∑ k : Fin 14, openGridTrapz41Q (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) / 14
/-- Minimum 41-point open-grid trapezoidal AUC of scheme `s` across the 14 environments. -/
def minTrapz41Q (s : CoalitionScheme) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin 14 ↦ openGridTrapz41Q (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2)
/-- Maximum 41-point open-grid trapezoidal AUC of scheme `s` across the 14 environments. -/
def maxTrapz41Q (s : CoalitionScheme) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin 14 ↦ openGridTrapz41Q (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2)
/-- Mean maximum Youden's `J` statistic of scheme `s` across the 14 environments. -/
def meanYoudenJMaxQ (s : CoalitionScheme) : ℚ :=
  (∑ k : Fin 14, youdenJMaxQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) / 14
/-- Minimum maximum Youden's `J` statistic of scheme `s` across the 14 environments. -/
def minYoudenJMaxQ (s : CoalitionScheme) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin 14 ↦ youdenJMaxQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2)
/-- Maximum maximum Youden's `J` statistic of scheme `s` across the 14 environments. -/
def maxYoudenJMaxQ (s : CoalitionScheme) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin 14 ↦ youdenJMaxQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2)

/-- Unfolding formula for `meanAucQ`. -/
theorem meanAucQ_def (s : CoalitionScheme) :
    meanAucQ s =
      (∑ k : Fin 14, weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) / 14 := rfl
/-- Unfolding formula for `minAucQ`. -/
theorem minAucQ_def (s : CoalitionScheme) :
    minAucQ s = Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦ weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) := rfl
/-- Unfolding formula for `maxAucQ`. -/
theorem maxAucQ_def (s : CoalitionScheme) :
    maxAucQ s = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦ weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) := rfl
/-- Unfolding formula for `meanTrapz41Q`. -/
theorem meanTrapz41Q_def (s : CoalitionScheme) :
    meanTrapz41Q s =
      (∑ k : Fin 14, openGridTrapz41Q (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) / 14 := rfl
/-- Unfolding formula for `minTrapz41Q`. -/
theorem minTrapz41Q_def (s : CoalitionScheme) :
    minTrapz41Q s = Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦ openGridTrapz41Q (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) := rfl
/-- Unfolding formula for `maxTrapz41Q`. -/
theorem maxTrapz41Q_def (s : CoalitionScheme) :
    maxTrapz41Q s = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦ openGridTrapz41Q (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) := rfl
/-- Unfolding formula for `meanYoudenJMaxQ`. -/
theorem meanYoudenJMaxQ_def (s : CoalitionScheme) :
    meanYoudenJMaxQ s =
      (∑ k : Fin 14, youdenJMaxQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) / 14 := rfl
/-- Unfolding formula for `minYoudenJMaxQ`. -/
theorem minYoudenJMaxQ_def (s : CoalitionScheme) :
    minYoudenJMaxQ s = Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦ youdenJMaxQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) := rfl
/-- Unfolding formula for `maxYoudenJMaxQ`. -/
theorem maxYoudenJMaxQ_def (s : CoalitionScheme) :
    maxYoudenJMaxQ s = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦ youdenJMaxQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2) := rfl

private lemma schemeWeightsZ_sum_le (s : CoalitionScheme) : ∑ i : Fin 4, schemeWeightsZ s i ≤ 40 :=
  le_of_eq (sum_schemeWeightsZ s)
private lemma schemeWeightsQ_eq_fun (s : CoalitionScheme) :
    schemeWeightsQ s = fun i ↦ (schemeWeightsZ s i : ℚ) / 10 :=
  funext (schemeWeightsQ_eq_div_ten s)
private lemma weightedScoreAucQ_scheme_eq_fast (s : CoalitionScheme) (k : Fin 14) :
    weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 =
      ((fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).1 : ℚ) / (2 * 100 ^ 8) := by
  rw [schemeWeightsQ_eq_fun, table1PQ_def,
    weightedScoreAucQ_eq_aucNum (schemeWeightsZ_sum_le s) (table1PZ_le_100 k) (table1QZ_le_100 k),
    fastStats_eq (schemeWeightsZ_sum_le s) (table1PZ_le_100 k) (table1QZ_le_100 k)]
private lemma openGridTrapz41Q_scheme_eq_fast (s : CoalitionScheme) (k : Fin 14) :
    openGridTrapz41Q (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 =
      ((fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.1 : ℚ) / (2 * 100 ^ 8) := by
  rw [schemeWeightsQ_eq_fun, table1PQ_def,
    openGridTrapz41Q_eq_trapz41Num (schemeWeightsZ_sum_le s) (table1PZ_le_100 k)
      (table1QZ_le_100 k),
    fastStats_eq (schemeWeightsZ_sum_le s) (table1PZ_le_100 k) (table1QZ_le_100 k)]
private lemma youdenJMaxQ_scheme_eq_fast (s : CoalitionScheme) (k : Fin 14) :
    youdenJMaxQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 =
      ((fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.2 : ℚ) / 100 ^ 4 := by
  rw [schemeWeightsQ_eq_fun, table1PQ_def,
    youdenJMaxQ_eq_youdenJMaxNum (schemeWeightsZ_sum_le s) (table1PZ_le_100 k)
      (table1QZ_le_100 k),
    fastStats_eq (schemeWeightsZ_sum_le s) (table1PZ_le_100 k) (table1QZ_le_100 k)]

/-- Fast integer `(sum, min, max)` evaluator for exact AUC across the 14 environments. -/
def schemeAucSummary (s : CoalitionScheme) : ℕ × ℕ × ℕ :=
  (∑ k : Fin 14, (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).1,
   Finset.univ.inf' Finset.univ_nonempty
     (fun k : Fin 14 ↦ (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).1),
   Finset.univ.sup' Finset.univ_nonempty
     (fun k : Fin 14 ↦ (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).1))
/-- Fast integer `(sum, min, max)` evaluator for 41-point open-grid trapezoidal AUC. -/
def schemeTrapzSummary (s : CoalitionScheme) : ℕ × ℕ × ℕ :=
  (∑ k : Fin 14, (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.1,
   Finset.univ.inf' Finset.univ_nonempty
     (fun k : Fin 14 ↦ (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.1),
   Finset.univ.sup' Finset.univ_nonempty
     (fun k : Fin 14 ↦ (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.1))
/-- Fast integer `(sum, min, max)` evaluator for maximum Youden's `J`. -/
def schemeYoudenSummary (s : CoalitionScheme) : ℤ × ℤ × ℤ :=
  (∑ k : Fin 14, (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.2,
   Finset.univ.inf' Finset.univ_nonempty
     (fun k : Fin 14 ↦ (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.2),
   Finset.univ.sup' Finset.univ_nonempty
     (fun k : Fin 14 ↦ (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.2))

/-- Expected integer `(sum, min, max)` summary for exact AUC by scheme. -/
def expectedAucSummary : CoalitionScheme → ℕ × ℕ × ℕ
  | .unbiased => (258966566003922000, 12165755937500000, 19955132500000000)
  | .dictator => (219900000000000000, 11000000000000000, 18500000000000000)
  | .veto => (252144760028892000, 11921956062500000, 19822379500000000)
  | .technology => (259493949232090000, 12165755937500000, 19955132500000000)
  | .frontline => (257297280931292400, 12074790406250000, 19928242750000000)
  | .geographical => (255496101191830000, 12044468562500000, 19919279500000000)
  | .twoBloc => (258992782080408000, 12165755937500000, 19955132500000000)
/-- Expected integer `(sum, min, max)` summary for 41-point open-grid trapezoidal AUC. -/
def expectedTrapzSummary : CoalitionScheme → ℕ × ℕ × ℕ
  | .unbiased => (258917214167367317, 12128232655859375, 19955099874609375)
  | .dictator => (205619000000000000, 8525000000000000, 18050000000000000)
  | .veto => (252095408192337317, 11884432780859375, 19822346874609375)
  | .technology => (259444597395535317, 12128232655859375, 19955099874609375)
  | .frontline => (257247929094737717, 12037267124609375, 19928210124609375)
  | .geographical => (255446749355275317, 12006945280859375, 19919246874609375)
  | .twoBloc => (258943430243853317, 12128232655859375, 19955099874609375)
/-- Expected integer `(sum, min, max)` summary for maximum Youden's `J` by scheme. -/
def expectedYoudenSummary : CoalitionScheme → ℤ × ℤ × ℤ
  | .unbiased => (1058069061, 14950000, 97400000)
  | .dictator => (799000000, 10000000, 85000000)
  | .veto => (990275294, 12475000, 93400000)
  | .technology => (1078885241, 14950000, 97400000)
  | .frontline => (998998854, 14950000, 93400000)
  | .geographical => (1017580187, 14950000, 94600000)
  | .twoBloc => (1072069401, 14950000, 97400000)

private def listMinNat : List ℕ → ℕ → ℕ
  | [], acc => acc | x :: xs, acc => listMinNat xs (min acc x)
private def listMaxNat : List ℕ → ℕ → ℕ
  | [], acc => acc | x :: xs, acc => listMaxNat xs (max acc x)

private lemma list_sum_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih _)
private lemma list_sum_finRange_int {n : ℕ} (f : Fin n → ℤ) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih _)
private lemma listMinNat_eq (xs : List ℕ) (a : ℕ) : listMinNat xs a = xs.foldl min a := by
  induction xs generalizing a with | nil => rfl | cons _ _ ih => exact ih _
private lemma listMaxNat_eq (xs : List ℕ) (a : ℕ) : listMaxNat xs a = xs.foldl max a := by
  induction xs generalizing a with | nil => rfl | cons _ _ ih => exact ih _

private lemma foldl_min_eq_inf' {α : Type*} [LinearOrder α] (f : Fin 14 → α) :
    ((List.finRange 14).map f).foldl min (f 0) = Finset.univ.inf' Finset.univ_nonempty f := by
  have hfold : ∀ (xs : List α) (a : α),
      (∀ x ∈ xs, xs.foldl min a ≤ x) ∧ xs.foldl min a ≤ a ∧
      (xs.foldl min a = a ∨ ∃ x ∈ xs, xs.foldl min a = x) := by
    intro xs; induction xs with
    | nil => intro a; exact ⟨fun _ h ↦ by simp at h, le_rfl, Or.inl rfl⟩
    | cons y ys ih =>
      intro a; obtain ⟨h1, h2, h3⟩ := ih (min a y)
      simp only [List.foldl_cons]
      refine ⟨fun x hx ↦ ?_, le_trans h2 (min_le_left _ _), ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_trans h2 (min_le_right _ _)
        · exact h1 x hx
      · rcases h3 with heq | ⟨x, hx, heq⟩
        · rw [heq]; rcases min_choice a y with h | h
          · exact Or.inl h
          · exact Or.inr ⟨y, List.mem_cons_self, h⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, heq⟩
  obtain ⟨hmem, _, hsrc⟩ := hfold ((List.finRange 14).map f) (f 0)
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun k _ ↦ hmem (f k) (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
  · rcases hsrc with heq | ⟨x, hx, heq⟩
    · rw [heq]; exact Finset.inf'_le f (Finset.mem_univ 0)
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      rw [heq]; exact Finset.inf'_le f (Finset.mem_univ k)

private lemma foldl_max_eq_sup' {α : Type*} [LinearOrder α] (f : Fin 14 → α) :
    ((List.finRange 14).map f).foldl max (f 0) = Finset.univ.sup' Finset.univ_nonempty f := by
  have hfold : ∀ (xs : List α) (a : α),
      (∀ x ∈ xs, x ≤ xs.foldl max a) ∧ a ≤ xs.foldl max a ∧
      (xs.foldl max a = a ∨ ∃ x ∈ xs, xs.foldl max a = x) := by
    intro xs; induction xs with
    | nil => intro a; exact ⟨fun _ h ↦ by simp at h, le_rfl, Or.inl rfl⟩
    | cons y ys ih =>
      intro a; obtain ⟨h1, h2, h3⟩ := ih (max a y)
      simp only [List.foldl_cons]
      refine ⟨fun x hx ↦ ?_, le_trans (le_max_left _ _) h2, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_trans (le_max_right _ _) h2
        · exact h1 x hx
      · rcases h3 with heq | ⟨x, hx, heq⟩
        · rw [heq]; rcases max_choice a y with h | h
          · exact Or.inl h
          · exact Or.inr ⟨y, List.mem_cons_self, h⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, heq⟩
  obtain ⟨hmem, _, hsrc⟩ := hfold ((List.finRange 14).map f) (f 0)
  apply le_antisymm
  · rcases hsrc with heq | ⟨x, hx, heq⟩
    · rw [heq]; exact Finset.le_sup' f (Finset.mem_univ 0)
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      rw [heq]; exact Finset.le_sup' f (Finset.mem_univ k)
  · exact Finset.sup'_le _ _ fun k _ ↦ hmem (f k) (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

private def score4 (w0 w1 w2 w3 m : ℕ) : ℕ :=
  (if m % 2 == 1 then w0 else 0) + (if (m / 2) % 2 == 1 then w1 else 0) +
    (if (m / 4) % 2 == 1 then w2 else 0) + (if (m / 8) % 2 == 1 then w3 else 0)
private def vote4 (p0 p1 p2 p3 m : ℕ) : ℕ :=
  (if m % 2 == 1 then p0 else 100 - p0) * (if (m / 2) % 2 == 1 then p1 else 100 - p1) *
    (if (m / 4) % 2 == 1 then p2 else 100 - p2) * (if (m / 8) % 2 == 1 then p3 else 100 - p3)
private def distList4Aux (w0 w1 w2 w3 p0 p1 p2 p3 : ℕ) : ℕ → List ℕ
  | 0 => List.replicate 41 0
  | n + 1 =>
    listAddAt (distList4Aux w0 w1 w2 w3 p0 p1 p2 p3 n)
      (score4 w0 w1 w2 w3 n) (vote4 p0 p1 p2 p3 n)
private def scanFwdAuxNat :
    List ℕ → List ℕ → ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | x :: xs, y :: ys, (belowP, belowQ, auc, maxJ, _) =>
    scanFwdAuxNat xs ys (belowP + x, belowQ + y, auc + x * (2 * belowQ + y),
      max maxJ (belowQ - belowP), x * y)
  | _, _, st => st
private def fastStats4Nat (w p q : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let dP := distList4Aux w.1 w.2.1 w.2.2.1 w.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2 16
  let dQ := distList4Aux w.1 w.2.1 w.2.2.1 w.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2 16
  let res := scanFwdAuxNat dP dQ (0, 0, 0, 0, 0)
  (res.2.2.1, res.2.2.1 - res.2.2.2.2, res.2.2.2.1)

private lemma nat_bit_mod_eq {m : ℕ} (hm : m < 16) :
    (m.testBit 0 = (m % 2 == 1)) ∧ (m.testBit 1 = ((m / 2) % 2 == 1)) ∧
    (m.testBit 2 = ((m / 4) % 2 == 1)) ∧ (m.testBit 3 = ((m / 8) % 2 == 1)) := by
  have h : ∀ k : ℕ, k < 16 →
      (k.testBit 0 = (k % 2 == 1)) ∧ (k.testBit 1 = ((k / 2) % 2 == 1)) ∧
      (k.testBit 2 = ((k / 4) % 2 == 1)) ∧ (k.testBit 3 = ((k / 8) % 2 == 1)) := by decide
  exact h m hm

private lemma score4_eq (wZ : Fin 4 → ℕ) (m : Fin 16) :
    score4 (wZ 0) (wZ 1) (wZ 2) (wZ 3) m.val = scoreMaskZ wZ m := by
  obtain ⟨b0, b1, b2, b3⟩ := nat_bit_mod_eq m.isLt
  rw [score4, scoreMaskZ_def, Fin.sum_univ_four]
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hv0, hv1, hv2, hv3, b0, b1, b2, b3, add_assoc, add_assoc]
private lemma vote4_eq (pZ : Fin 4 → ℕ) (m : Fin 16) :
    vote4 (pZ 0) (pZ 1) (pZ 2) (pZ 3) m.val = voteMaskNum pZ m := by
  obtain ⟨b0, b1, b2, b3⟩ := nat_bit_mod_eq m.isLt
  rw [vote4, voteMaskNum_def, Fin.prod_univ_four]
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hv0, hv1, hv2, hv3, b0, b1, b2, b3, mul_assoc, mul_assoc]
private lemma distList4Aux_eq (wZ pZ : Fin 4 → ℕ) {n : ℕ} (hn : n ≤ 16) :
    distList4Aux (wZ 0) (wZ 1) (wZ 2) (wZ 3) (pZ 0) (pZ 1) (pZ 2) (pZ 3) n =
      distListAux wZ pZ n := by
  induction n with
  | zero => exact (distListAux_zero wZ pZ).symm
  | succ n ih =>
    have hlt : n < 16 := hn
    rw [distList4Aux, distListAux_succ_of_lt wZ pZ hlt, ih (Nat.le_of_lt hlt),
      ← score4_eq wZ ⟨n, hlt⟩, ← vote4_eq pZ ⟨n, hlt⟩]
private lemma scanFwdAux_eq_nat (xs ys : List ℕ) (bP bQ auc maxJ last : ℕ) :
    scanFwdAux xs ys (bP, bQ, auc, (maxJ : ℤ), last) =
      let r := scanFwdAuxNat xs ys (bP, bQ, auc, maxJ, last)
      (r.1, r.2.1, r.2.2.1, (r.2.2.2.1 : ℤ), r.2.2.2.2) := by
  induction xs generalizing ys bP bQ auc maxJ last with
  | nil => rw [scanFwdAux_nil_left]; cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rw [scanFwdAux_nil_right]; rfl
    | cons y ys =>
      rw [scanFwdAux_cons, scanFwdAuxNat]
      have hmax : max (maxJ : ℤ) ((bQ : ℤ) - (bP : ℤ)) = ((max maxJ (bQ - bP) : ℕ) : ℤ) := by
        omega
      rw [hmax]; exact ih ys _ _ _ _ _
private lemma fastStats_eq_fastStats4Nat (wZ pZ qZ : Fin 4 → ℕ) :
    fastStats wZ pZ qZ =
      let r := fastStats4Nat (wZ 0, wZ 1, wZ 2, wZ 3) (pZ 0, pZ 1, pZ 2, pZ 3)
        (qZ 0, qZ 1, qZ 2, qZ 3)
      (r.1, r.2.1, (r.2.2 : ℤ)) := by
  have hdp : distList wZ pZ =
      distList4Aux (wZ 0) (wZ 1) (wZ 2) (wZ 3) (pZ 0) (pZ 1) (pZ 2) (pZ 3) 16 := by
    rw [distList_def, distList4Aux_eq wZ pZ le_rfl]
  have hdq : distList wZ qZ =
      distList4Aux (wZ 0) (wZ 1) (wZ 2) (wZ 3) (qZ 0) (qZ 1) (qZ 2) (qZ 3) 16 := by
    rw [distList_def, distList4Aux_eq wZ qZ le_rfl]
  rw [fastStats_def, fastStats4Nat, hdp, hdq]; dsimp only
  have hs := scanFwdAux_eq_nat
    (distList4Aux (wZ 0) (wZ 1) (wZ 2) (wZ 3) (pZ 0) (pZ 1) (pZ 2) (pZ 3) 16)
    (distList4Aux (wZ 0) (wZ 1) (wZ 2) (wZ 3) (qZ 0) (qZ 1) (qZ 2) (qZ 3) 16)
    0 0 0 0 0
  have hz : ((0 : ℕ) : ℤ) = 0 := rfl
  rw [hz] at hs; rw [hs]

private def weights4 : CoalitionScheme → ℕ × ℕ × ℕ × ℕ
  | .unbiased => (10, 10, 10, 10) | .dictator => (40, 0, 0, 0) | .veto => (25, 5, 5, 5)
  | .technology => (12, 11, 9, 8) | .frontline => (16, 8, 8, 8)
  | .geographical => (16, 12, 8, 4) | .twoBloc => (13, 13, 7, 7)
private def table1PQ4 : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
  [ ((85, 85, 85, 85), (5, 5, 5, 5)), ((75, 75, 75, 75), (10, 10, 10, 10)),
    ((60, 60, 60, 60), (20, 20, 20, 20)), ((90, 80, 70, 60), (5, 10, 15, 20)),
    ((85, 70, 55, 40), (5, 10, 20, 30)), ((60, 65, 70, 75), (25, 20, 15, 10)),
    ((55, 65, 75, 85), (35, 25, 15, 5)), ((50, 60, 75, 90), (40, 30, 15, 5)),
    ((55, 55, 55, 55), (45, 45, 45, 45)), ((85, 55, 80, 50), (5, 25, 10, 30)),
    ((90, 88, 60, 50), (5, 6, 25, 30)), ((72, 58, 81, 63), (11, 22, 7, 19)),
    ((78, 82, 79, 40), (12, 10, 11, 35)), ((88, 55, 70, 83), (6, 28, 18, 10)) ]
private def summarize4 (w : ℕ × ℕ × ℕ × ℕ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  let v := table1PQ4.map fun pq ↦ fastStats4Nat w pq.1 pq.2
  let a := v.map (fun t ↦ t.1)
  let tr := v.map (fun t ↦ t.2.1)
  let j := v.map (fun t ↦ t.2.2)
  ((a.sum, listMinNat a (a.headD 0), listMaxNat a (a.headD 0)),
   (tr.sum, listMinNat tr (tr.headD 0), listMaxNat tr (tr.headD 0)),
   (j.sum, listMinNat j (j.headD 0), listMaxNat j (j.headD 0)))
private def expectedSummary4 (s : CoalitionScheme) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  let y := expectedYoudenSummary s
  (expectedAucSummary s, expectedTrapzSummary s,
    (y.1.toNat, y.2.1.toNat, y.2.2.toNat))

private lemma summarize4_unbiased :
    summarize4 (weights4 .unbiased) = expectedSummary4 .unbiased := by decide
private lemma summarize4_dictator :
    summarize4 (weights4 .dictator) = expectedSummary4 .dictator := by decide
private lemma summarize4_veto :
    summarize4 (weights4 .veto) = expectedSummary4 .veto := by decide
private lemma summarize4_technology :
    summarize4 (weights4 .technology) = expectedSummary4 .technology := by decide
private lemma summarize4_frontline :
    summarize4 (weights4 .frontline) = expectedSummary4 .frontline := by decide
private lemma summarize4_geographical :
    summarize4 (weights4 .geographical) = expectedSummary4 .geographical := by decide
private lemma summarize4_twoBloc :
    summarize4 (weights4 .twoBloc) = expectedSummary4 .twoBloc := by decide

private lemma summarize4_eq (s : CoalitionScheme) :
    summarize4 (weights4 s) = expectedSummary4 s := by
  cases s
  · exact summarize4_unbiased
  · exact summarize4_dictator
  · exact summarize4_veto
  · exact summarize4_technology
  · exact summarize4_frontline
  · exact summarize4_geographical
  · exact summarize4_twoBloc

private lemma weights4_eq (s : CoalitionScheme) :
    weights4 s = (schemeWeightsZ s 0, schemeWeightsZ s 1, schemeWeightsZ s 2,
      schemeWeightsZ s 3) := by cases s <;> rfl
private lemma table1PQ4_eq :
    table1PQ4 = (List.finRange 14).map fun k ↦
      ((table1PZ k 0, table1PZ k 1, table1PZ k 2, table1PZ k 3),
       (table1QZ k 0, table1QZ k 1, table1QZ k 2, table1QZ k 3)) := by decide
private def tripletOf (r : ℕ × ℕ × ℤ) : ℕ × ℕ × ℕ := (r.1, r.2.1, r.2.2.toNat)
private lemma tripletOf_fst (r : ℕ × ℕ × ℤ) : (tripletOf r).1 = r.1 := rfl
private lemma tripletOf_snd1 (r : ℕ × ℕ × ℤ) : (tripletOf r).2.1 = r.2.1 := rfl
private lemma tripletOf_snd2 (r : ℕ × ℕ × ℤ) : (tripletOf r).2.2 = r.2.2.toNat := rfl

private def fastStatsTriplet (s : CoalitionScheme) (k : Fin 14) : ℕ × ℕ × ℕ :=
  tripletOf (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k))

private lemma fastStats_map_nat (s : CoalitionScheme) :
    (table1PQ4.map fun pq ↦ fastStats4Nat (weights4 s) pq.1 pq.2) =
      (List.finRange 14).map (fastStatsTriplet s) := by
  rw [table1PQ4_eq, List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_; dsimp only [Function.comp_def, fastStatsTriplet]
  rw [weights4_eq s, fastStats_eq_fastStats4Nat]; dsimp only [tripletOf]
  rw [Int.toNat_natCast]

private lemma sum_map_int_natCast (xs : List ℕ) :
    (xs.map (Nat.cast : ℕ → ℤ)).sum = (xs.sum : ℤ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih]; push_cast; rfl

private lemma map_finRange14_headD {α : Type*} (f : Fin 14 → α) (d : α) :
    ((List.finRange 14).map f).headD d = f 0 := by
  rw [List.finRange_succ, List.map_cons]; rfl

private lemma schemeAucSummary_eq (s : CoalitionScheme) :
    schemeAucSummary s = expectedAucSummary s := by
  have h := congrArg Prod.fst (summarize4_eq s)
  unfold summarize4 expectedSummary4 at h; dsimp only at h
  rw [fastStats_map_nat, List.map_map] at h
  let f : Fin 14 → ℕ := fun k ↦ (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).1
  have hf : ((List.finRange 14).map ((fun t : ℕ × ℕ × ℕ ↦ t.1) ∘ fastStatsTriplet s)) =
      (List.finRange 14).map f :=
    List.map_congr_left fun k _ ↦ tripletOf_fst _
  rw [hf] at h
  have hhd : (List.map f (List.finRange 14)).headD 0 = f 0 := map_finRange14_headD f 0
  unfold schemeAucSummary
  rw [← h, hhd, listMinNat_eq, listMaxNat_eq, foldl_min_eq_inf', foldl_max_eq_sup',
    list_sum_finRange]
private lemma schemeTrapzSummary_eq (s : CoalitionScheme) :
    schemeTrapzSummary s = expectedTrapzSummary s := by
  have h := congrArg (fun t ↦ t.2.1) (summarize4_eq s)
  unfold summarize4 expectedSummary4 at h; dsimp only at h
  rw [fastStats_map_nat, List.map_map] at h
  let f : Fin 14 → ℕ := fun k ↦ (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.1
  have hf : ((List.finRange 14).map ((fun t : ℕ × ℕ × ℕ ↦ t.2.1) ∘ fastStatsTriplet s)) =
      (List.finRange 14).map f :=
    List.map_congr_left fun k _ ↦ tripletOf_snd1 _
  rw [hf] at h
  have hhd : (List.map f (List.finRange 14)).headD 0 = f 0 := map_finRange14_headD f 0
  unfold schemeTrapzSummary
  rw [← h, hhd, listMinNat_eq, listMaxNat_eq, foldl_min_eq_inf', foldl_max_eq_sup',
    list_sum_finRange]
private lemma schemeYoudenSummary_eq (s : CoalitionScheme) :
    schemeYoudenSummary s = expectedYoudenSummary s := by
  have h := congrArg (fun t ↦ t.2.2) (summarize4_eq s)
  unfold summarize4 expectedSummary4 at h; dsimp only at h
  rw [fastStats_map_nat, List.map_map] at h
  let g : Fin 14 → ℕ := fun k ↦ (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.2.toNat
  let f : Fin 14 → ℤ := fun k ↦ (fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.2
  have hg : ((List.finRange 14).map ((fun t : ℕ × ℕ × ℕ ↦ t.2.2) ∘ fastStatsTriplet s)) =
      (List.finRange 14).map g :=
    List.map_congr_left fun k _ ↦ tripletOf_snd2 _
  rw [hg] at h
  have hnonneg : ∀ k : Fin 14, 0 ≤ f k := fun k ↦ by
    dsimp only [f]; rw [fastStats_eq_fastStats4Nat]; exact Int.natCast_nonneg _
  have hmap : List.map (fun k ↦ (g k : ℤ)) (List.finRange 14) = List.map f (List.finRange 14) :=
    List.map_congr_left fun k _ ↦ Int.toNat_of_nonneg (hnonneg k)
  have hsum : (∑ k : Fin 14, f k) = ((List.map g (List.finRange 14)).sum : ℤ) := by
    rw [← list_sum_finRange_int f, ← hmap]
    change (List.map ((Nat.cast : ℕ → ℤ) ∘ g) (List.finRange 14)).sum = _
    rw [← List.map_map, sum_map_int_natCast]
  have hmin : Finset.univ.inf' Finset.univ_nonempty f =
      ((listMinNat (List.map g (List.finRange 14))
        ((List.map g (List.finRange 14)).headD 0) : ℕ) : ℤ) := by
    have hhd : (List.map g (List.finRange 14)).headD 0 = g 0 := map_finRange14_headD g 0
    rw [hhd, listMinNat_eq, foldl_min_eq_inf']
    have hmono : Monotone (Nat.cast : ℕ → ℤ) := fun _ _ hab ↦ Int.ofNat_le.mpr hab
    rw [Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty (Nat.cast : ℕ → ℤ)
      (fun _ _ ↦ hmono.map_min)]
    exact congrArg (Finset.univ.inf' Finset.univ_nonempty)
      (funext fun k ↦ (Int.toNat_of_nonneg (hnonneg k)).symm)
  have hmax : Finset.univ.sup' Finset.univ_nonempty f =
      ((listMaxNat (List.map g (List.finRange 14))
        ((List.map g (List.finRange 14)).headD 0) : ℕ) : ℤ) := by
    have hhd : (List.map g (List.finRange 14)).headD 0 = g 0 := map_finRange14_headD g 0
    rw [hhd, listMaxNat_eq, foldl_max_eq_sup']
    have hmono : Monotone (Nat.cast : ℕ → ℤ) := fun _ _ hab ↦ Int.ofNat_le.mpr hab
    rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (Nat.cast : ℕ → ℤ)
      (fun _ _ ↦ hmono.map_max)]
    exact congrArg (Finset.univ.sup' Finset.univ_nonempty)
      (funext fun k ↦ (Int.toNat_of_nonneg (hnonneg k)).symm)
  have hexp : ((expectedYoudenSummary s).1.toNat : ℤ) = (expectedYoudenSummary s).1 ∧
      ((expectedYoudenSummary s).2.1.toNat : ℤ) = (expectedYoudenSummary s).2.1 ∧
      ((expectedYoudenSummary s).2.2.toNat : ℤ) = (expectedYoudenSummary s).2.2 := by
    cases s <;> decide
  unfold schemeYoudenSummary; rw [hsum, hmin, hmax]
  have h1 := congrArg ((Nat.cast : ℕ → ℤ) ∘ Prod.fst) h
  have h2 := congrArg ((Nat.cast : ℕ → ℤ) ∘ fun t : ℕ × ℕ × ℕ ↦ t.2.1) h
  have h3 := congrArg ((Nat.cast : ℕ → ℤ) ∘ fun t : ℕ × ℕ × ℕ ↦ t.2.2) h
  dsimp only [Function.comp_def] at h1 h2 h3
  rw [h1, h2, h3, hexp.1, hexp.2.1, hexp.2.2]

private lemma finset_inf'_div_nat {D : ℚ} (hD : 0 ≤ D) (f : Fin 14 → ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (f k : ℚ) / D) =
      ((Finset.univ.inf' Finset.univ_nonempty f : ℕ) : ℚ) / D := by
  have hmono : Monotone (fun n : ℕ ↦ (n : ℚ) / D) :=
    fun _ _ hab ↦ div_le_div_of_nonneg_right (by exact_mod_cast hab) hD
  exact (Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty (fun n : ℕ ↦ (n : ℚ) / D)
    (fun _ _ ↦ hmono.map_min)).symm

private lemma finset_sup'_div_nat {D : ℚ} (hD : 0 ≤ D) (f : Fin 14 → ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (f k : ℚ) / D) =
      ((Finset.univ.sup' Finset.univ_nonempty f : ℕ) : ℚ) / D := by
  have hmono : Monotone (fun n : ℕ ↦ (n : ℚ) / D) :=
    fun _ _ hab ↦ div_le_div_of_nonneg_right (by exact_mod_cast hab) hD
  exact (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun n : ℕ ↦ (n : ℚ) / D)
    (fun _ _ ↦ hmono.map_max)).symm

private lemma finset_inf'_div_int {D : ℚ} (hD : 0 ≤ D) (f : Fin 14 → ℤ) :
    Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (f k : ℚ) / D) =
      ((Finset.univ.inf' Finset.univ_nonempty f : ℤ) : ℚ) / D := by
  have hmono : Monotone (fun z : ℤ ↦ (z : ℚ) / D) :=
    fun _ _ hab ↦ div_le_div_of_nonneg_right (by exact_mod_cast hab) hD
  exact (Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty (fun z : ℤ ↦ (z : ℚ) / D)
    (fun _ _ ↦ hmono.map_min)).symm

private lemma finset_sup'_div_int {D : ℚ} (hD : 0 ≤ D) (f : Fin 14 → ℤ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (f k : ℚ) / D) =
      ((Finset.univ.sup' Finset.univ_nonempty f : ℤ) : ℚ) / D := by
  have hmono : Monotone (fun z : ℤ ↦ (z : ℚ) / D) :=
    fun _ _ hab ↦ div_le_div_of_nonneg_right (by exact_mod_cast hab) hD
  exact (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun z : ℤ ↦ (z : ℚ) / D)
    (fun _ _ ↦ hmono.map_max)).symm

/-- Exact mean Mann–Whitney AUC in terms of the verified integer summary. -/
theorem meanAucQ_eq (s : CoalitionScheme) :
    meanAucQ s = ((expectedAucSummary s).1 : ℚ) / (28 * 100 ^ 8) := by
  rw [meanAucQ_def]; simp_rw [weightedScoreAucQ_scheme_eq_fast, ← Finset.sum_div]
  have hsum : (∑ k : Fin 14,
      ((fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).1 : ℚ)) =
      ((schemeAucSummary s).1 : ℚ) := by unfold schemeAucSummary; push_cast; rfl
  rw [hsum, schemeAucSummary_eq]; ring
/-- Exact minimum Mann–Whitney AUC in terms of the verified integer summary. -/
theorem minAucQ_eq (s : CoalitionScheme) :
    minAucQ s = ((expectedAucSummary s).2.1 : ℚ) / (2 * 100 ^ 8) := by
  rw [minAucQ_def]; simp_rw [weightedScoreAucQ_scheme_eq_fast]
  rw [finset_inf'_div_nat (by norm_num)]
  change ((schemeAucSummary s).2.1 : ℚ) / (2 * 100 ^ 8) = _; rw [schemeAucSummary_eq]
/-- Exact maximum Mann–Whitney AUC in terms of the verified integer summary. -/
theorem maxAucQ_eq (s : CoalitionScheme) :
    maxAucQ s = ((expectedAucSummary s).2.2 : ℚ) / (2 * 100 ^ 8) := by
  rw [maxAucQ_def]; simp_rw [weightedScoreAucQ_scheme_eq_fast]
  rw [finset_sup'_div_nat (by norm_num)]
  change ((schemeAucSummary s).2.2 : ℚ) / (2 * 100 ^ 8) = _; rw [schemeAucSummary_eq]
/-- Exact mean 41-point open-grid trapezoidal AUC in terms of the verified integer summary. -/
theorem meanTrapz41Q_eq (s : CoalitionScheme) :
    meanTrapz41Q s = ((expectedTrapzSummary s).1 : ℚ) / (28 * 100 ^ 8) := by
  rw [meanTrapz41Q_def]; simp_rw [openGridTrapz41Q_scheme_eq_fast, ← Finset.sum_div]
  have hsum : (∑ k : Fin 14,
      ((fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.1 : ℚ)) =
      ((schemeTrapzSummary s).1 : ℚ) := by unfold schemeTrapzSummary; push_cast; rfl
  rw [hsum, schemeTrapzSummary_eq]; ring
/-- Exact minimum 41-point open-grid trapezoidal AUC in terms of the verified integer summary. -/
theorem minTrapz41Q_eq (s : CoalitionScheme) :
    minTrapz41Q s = ((expectedTrapzSummary s).2.1 : ℚ) / (2 * 100 ^ 8) := by
  rw [minTrapz41Q_def]; simp_rw [openGridTrapz41Q_scheme_eq_fast]
  rw [finset_inf'_div_nat (by norm_num)]
  change ((schemeTrapzSummary s).2.1 : ℚ) / (2 * 100 ^ 8) = _; rw [schemeTrapzSummary_eq]
/-- Exact maximum 41-point open-grid trapezoidal AUC in terms of the verified integer summary. -/
theorem maxTrapz41Q_eq (s : CoalitionScheme) :
    maxTrapz41Q s = ((expectedTrapzSummary s).2.2 : ℚ) / (2 * 100 ^ 8) := by
  rw [maxTrapz41Q_def]; simp_rw [openGridTrapz41Q_scheme_eq_fast]
  rw [finset_sup'_div_nat (by norm_num)]
  change ((schemeTrapzSummary s).2.2 : ℚ) / (2 * 100 ^ 8) = _; rw [schemeTrapzSummary_eq]
/-- Exact mean maximum Youden's `J` statistic in terms of the verified integer summary. -/
theorem meanYoudenJMaxQ_eq (s : CoalitionScheme) :
    meanYoudenJMaxQ s = ((expectedYoudenSummary s).1 : ℚ) / (14 * 100 ^ 4) := by
  rw [meanYoudenJMaxQ_def]; simp_rw [youdenJMaxQ_scheme_eq_fast, ← Finset.sum_div]
  have hsum : (∑ k : Fin 14,
      ((fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).2.2 : ℚ)) =
      ((schemeYoudenSummary s).1 : ℚ) := by unfold schemeYoudenSummary; push_cast; rfl
  rw [hsum, schemeYoudenSummary_eq]; ring
/-- Exact minimum maximum Youden's `J` statistic in terms of the verified integer summary. -/
theorem minYoudenJMaxQ_eq (s : CoalitionScheme) :
    minYoudenJMaxQ s = ((expectedYoudenSummary s).2.1 : ℚ) / 100 ^ 4 := by
  rw [minYoudenJMaxQ_def]; simp_rw [youdenJMaxQ_scheme_eq_fast]
  rw [finset_inf'_div_int (by norm_num)]
  change ((schemeYoudenSummary s).2.1 : ℚ) / 100 ^ 4 = _; rw [schemeYoudenSummary_eq]
/-- Exact maximum maximum Youden's `J` statistic in terms of the verified integer summary. -/
theorem maxYoudenJMaxQ_eq (s : CoalitionScheme) :
    maxYoudenJMaxQ s = ((expectedYoudenSummary s).2.2 : ℚ) / 100 ^ 4 := by
  rw [maxYoudenJMaxQ_def]; simp_rw [youdenJMaxQ_scheme_eq_fast]
  rw [finset_sup'_div_int (by norm_num)]
  change ((schemeYoudenSummary s).2.2 : ℚ) / 100 ^ 4 = _; rw [schemeYoudenSummary_eq]

/-! #### Individual baseline checks (`Pair 0`, `Pair 7`, `Pair 8`) -/

/-- On environment index 8 (`table1PQ 8`, `p = q^c = 0.55`), the open-grid trapezoidal AUC of
`dictator` is `0.42625`. -/
theorem openGridTrapz41Q_dictator_pair8 :
    openGridTrapz41Q dictatorWeightsQ (table1PQ 8).1 (table1PQ 8).2 = 341 / 800 := by
  change openGridTrapz41Q (schemeWeightsQ .dictator) (table1PQ 8).1 (table1PQ 8).2 = 341 / 800
  rw [openGridTrapz41Q_scheme_eq_fast]
  have h : (fastStats (schemeWeightsZ .dictator) (table1PZ 8) (table1QZ 8)).2.1 =
      8525000000000000 := by decide
  rw [h]; norm_num

/-- On environment index 7 (`table1PQ 7`, `p_0 = 0.50, q_0 = 0.40`), the open-grid trapezoidal AUC
of `dictator` is `0.45`. -/
theorem openGridTrapz41Q_dictator_pair7 :
    openGridTrapz41Q dictatorWeightsQ (table1PQ 7).1 (table1PQ 7).2 = 9 / 20 := by
  change openGridTrapz41Q (schemeWeightsQ .dictator) (table1PQ 7).1 (table1PQ 7).2 = 9 / 20
  rw [openGridTrapz41Q_scheme_eq_fast]
  have h : (fastStats (schemeWeightsZ .dictator) (table1PZ 7) (table1QZ 7)).2.1 =
      9000000000000000 := by decide
  rw [h]; norm_num

/-- On environment index 0 (`table1PQ 0`, `p_0 = 0.85, q_0 = 0.05`), the open-grid trapezoidal AUC
of `dictator` is `0.87875`. -/
theorem openGridTrapz41Q_dictator_pair0 :
    openGridTrapz41Q dictatorWeightsQ (table1PQ 0).1 (table1PQ 0).2 = 703 / 800 := by
  change openGridTrapz41Q (schemeWeightsQ .dictator) (table1PQ 0).1 (table1PQ 0).2 = 703 / 800
  rw [openGridTrapz41Q_scheme_eq_fast]
  have h : (fastStats (schemeWeightsZ .dictator) (table1PZ 0) (table1QZ 0)).2.1 =
      17575000000000000 := by decide
  rw [h]; norm_num

/-- On environment index 0 (`table1PQ 0`), `unbiased`, `technology`, and `twoBloc` all achieve
open-grid trapezoidal AUC `51085055679 / 51200000000 ∈ [0.99775, 0.99776]`. -/
theorem openGridTrapz41Q_pair0_sym (s : CoalitionScheme)
    (hs : s = .unbiased ∨ s = .technology ∨ s = .twoBloc) :
    openGridTrapz41Q (schemeWeightsQ s) (table1PQ 0).1 (table1PQ 0).2 =
      51085055679 / 51200000000 ∧
    99775 / 100000 ≤ openGridTrapz41Q (schemeWeightsQ s) (table1PQ 0).1 (table1PQ 0).2 ∧
    openGridTrapz41Q (schemeWeightsQ s) (table1PQ 0).1 (table1PQ 0).2 ≤ 99776 / 100000 := by
  rw [openGridTrapz41Q_scheme_eq_fast]
  have h : (fastStats (schemeWeightsZ s) (table1PZ 0) (table1QZ 0)).2.1 =
      19955099874609375 := by rcases hs with rfl | rfl | rfl <;> decide
  rw [h]; refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- On environment indices 7 and 8 (`table1PQ 7`, `table1PQ 8`), the exact Mann–Whitney AUC of
`dictator` equals `11 / 20 = 0.55 > 1 / 2`. -/
theorem weightedScoreAucQ_dictator_pair7_pair8 :
    weightedScoreAucQ dictatorWeightsQ (table1PQ 7).1 (table1PQ 7).2 = 11 / 20 ∧
    weightedScoreAucQ dictatorWeightsQ (table1PQ 8).1 (table1PQ 8).2 = 11 / 20 := by
  change weightedScoreAucQ (schemeWeightsQ .dictator) (table1PQ 7).1 (table1PQ 7).2 = 11 / 20 ∧
    weightedScoreAucQ (schemeWeightsQ .dictator) (table1PQ 8).1 (table1PQ 8).2 = 11 / 20
  rw [weightedScoreAucQ_scheme_eq_fast, weightedScoreAucQ_scheme_eq_fast]
  have h7 : (fastStats (schemeWeightsZ .dictator) (table1PZ 7) (table1QZ 7)).1 =
      11000000000000000 := by decide
  have h8 : (fastStats (schemeWeightsZ .dictator) (table1PZ 8) (table1QZ 8)).1 =
      11000000000000000 := by decide
  rw [h7, h8]; exact ⟨by norm_num, by norm_num⟩

/-! #### Tight 3-decimal intervals and exact comparisons across all 7 schemes -/

/-- Tight `[a/1000, b/1000]` decimal intervals for exact AUC mean, min, and max of all schemes. -/
def aucBoundsThousandths : CoalitionScheme → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
  | .unbiased => ((924, 925), (608, 609), (997, 998))
  | .dictator => ((785, 786), (550, 550), (925, 925))
  | .veto => ((900, 901), (596, 597), (991, 992))
  | .technology => ((926, 927), (608, 609), (997, 998))
  | .frontline => ((918, 919), (603, 604), (996, 997))
  | .geographical => ((912, 913), (602, 603), (995, 996))
  | .twoBloc => ((924, 925), (608, 609), (997, 998))

/-- Tight `[a/1000, b/1000]` decimal intervals for open-grid trapezoidal AUC mean, min, and max. -/
def trapzBoundsThousandths : CoalitionScheme → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
  | .unbiased => ((924, 925), (606, 607), (997, 998))
  | .dictator => ((734, 735), (426, 427), (902, 903))
  | .veto => ((900, 901), (594, 595), (991, 992))
  | .technology => ((926, 927), (606, 607), (997, 998))
  | .frontline => ((918, 919), (601, 602), (996, 997))
  | .geographical => ((912, 913), (600, 601), (995, 996))
  | .twoBloc => ((924, 925), (606, 607), (997, 998))

/-- Tight `[a/1000, b/1000]` decimal intervals for maximum Youden's `J` mean, min, and max. -/
def youdenBoundsThousandths : CoalitionScheme → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
  | .unbiased => ((755, 756), (149, 150), (974, 974))
  | .dictator => ((570, 571), (100, 100), (850, 850))
  | .veto => ((707, 708), (124, 125), (934, 934))
  | .technology => ((770, 771), (149, 150), (974, 974))
  | .frontline => ((713, 714), (149, 150), (934, 934))
  | .geographical => ((726, 727), (149, 150), (946, 946))
  | .twoBloc => ((765, 766), (149, 150), (974, 974))

/-- Tight `[a/1000, b/1000]` decimal intervals for exact AUC mean, min, and max of all schemes. -/
theorem auc_summary_intervals (s : CoalitionScheme) :
    (((aucBoundsThousandths s).1.1 : ℚ) / 1000 ≤ meanAucQ s ∧
      meanAucQ s ≤ ((aucBoundsThousandths s).1.2 : ℚ) / 1000) ∧
    (((aucBoundsThousandths s).2.1.1 : ℚ) / 1000 ≤ minAucQ s ∧
      minAucQ s ≤ ((aucBoundsThousandths s).2.1.2 : ℚ) / 1000) ∧
    (((aucBoundsThousandths s).2.2.1 : ℚ) / 1000 ≤ maxAucQ s ∧
      maxAucQ s ≤ ((aucBoundsThousandths s).2.2.2 : ℚ) / 1000) := by
  rw [meanAucQ_eq, minAucQ_eq, maxAucQ_eq]
  cases s <;> dsimp only [aucBoundsThousandths, expectedAucSummary] <;>
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Tight `[a/1000, b/1000]` decimal intervals for open-grid trapezoidal AUC mean, min, and max. -/
theorem trapz41_summary_intervals (s : CoalitionScheme) :
    (((trapzBoundsThousandths s).1.1 : ℚ) / 1000 ≤ meanTrapz41Q s ∧
      meanTrapz41Q s ≤ ((trapzBoundsThousandths s).1.2 : ℚ) / 1000) ∧
    (((trapzBoundsThousandths s).2.1.1 : ℚ) / 1000 ≤ minTrapz41Q s ∧
      minTrapz41Q s ≤ ((trapzBoundsThousandths s).2.1.2 : ℚ) / 1000) ∧
    (((trapzBoundsThousandths s).2.2.1 : ℚ) / 1000 ≤ maxTrapz41Q s ∧
      maxTrapz41Q s ≤ ((trapzBoundsThousandths s).2.2.2 : ℚ) / 1000) := by
  rw [meanTrapz41Q_eq, minTrapz41Q_eq, maxTrapz41Q_eq]
  cases s <;> dsimp only [trapzBoundsThousandths, expectedTrapzSummary] <;>
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Tight `[a/1000, b/1000]` decimal intervals for Youden's `J` mean, min, and max. -/
theorem youdenJMax_summary_intervals (s : CoalitionScheme) :
    (((youdenBoundsThousandths s).1.1 : ℚ) / 1000 ≤ meanYoudenJMaxQ s ∧
      meanYoudenJMaxQ s ≤ ((youdenBoundsThousandths s).1.2 : ℚ) / 1000) ∧
    (((youdenBoundsThousandths s).2.1.1 : ℚ) / 1000 ≤ minYoudenJMaxQ s ∧
      minYoudenJMaxQ s ≤ ((youdenBoundsThousandths s).2.1.2 : ℚ) / 1000) ∧
    (((youdenBoundsThousandths s).2.2.1 : ℚ) / 1000 ≤ maxYoudenJMaxQ s ∧
      maxYoudenJMaxQ s ≤ ((youdenBoundsThousandths s).2.2.2 : ℚ) / 1000) := by
  rw [meanYoudenJMaxQ_eq, minYoudenJMaxQ_eq, maxYoudenJMaxQ_eq]
  cases s <;> dsimp only [youdenBoundsThousandths, expectedYoudenSummary] <;>
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Exact mean Mann–Whitney AUC is strictly larger for `technology` than `unbiased`. -/
theorem meanAucQ_unbiased_lt_technology : meanAucQ .unbiased < meanAucQ .technology := by
  rw [meanAucQ_eq, meanAucQ_eq]; dsimp only [expectedAucSummary]; norm_num

/-- Exact mean Mann–Whitney AUC is strictly larger for `twoBloc` than `unbiased`. -/
theorem meanAucQ_unbiased_lt_twoBloc : meanAucQ .unbiased < meanAucQ .twoBloc := by
  rw [meanAucQ_eq, meanAucQ_eq]; dsimp only [expectedAucSummary]; norm_num

/-- Mean 41-point open-grid trapezoidal AUC is strictly larger for `technology` than `unbiased`. -/
theorem meanTrapz41Q_unbiased_lt_technology :
    meanTrapz41Q .unbiased < meanTrapz41Q .technology := by
  rw [meanTrapz41Q_eq, meanTrapz41Q_eq]; dsimp only [expectedTrapzSummary]; norm_num

/-- Mean 41-point open-grid trapezoidal AUC is strictly larger for `twoBloc` than `unbiased`. -/
theorem meanTrapz41Q_unbiased_lt_twoBloc : meanTrapz41Q .unbiased < meanTrapz41Q .twoBloc := by
  rw [meanTrapz41Q_eq, meanTrapz41Q_eq]; dsimp only [expectedTrapzSummary]; norm_num

/-- Mean maximum Youden's `J` is strictly larger for `technology` than `unbiased`. -/
theorem meanYoudenJMaxQ_unbiased_lt_technology :
    meanYoudenJMaxQ .unbiased < meanYoudenJMaxQ .technology := by
  rw [meanYoudenJMaxQ_eq, meanYoudenJMaxQ_eq]; dsimp only [expectedYoudenSummary]; norm_num

/-- Mean maximum Youden's `J` is strictly larger for `twoBloc` than `unbiased`. -/
theorem meanYoudenJMaxQ_unbiased_lt_twoBloc :
    meanYoudenJMaxQ .unbiased < meanYoudenJMaxQ .twoBloc := by
  rw [meanYoudenJMaxQ_eq, meanYoudenJMaxQ_eq]; dsimp only [expectedYoudenSummary]; norm_num

/-! #### Discrete integer-threshold Youden's `J` evaluations (`τ ∈ {1, 2, 3, 4}`) -/

section DiscreteThresholds

private def bucketIndex4 (τ : Fin 4) : Fin 41 :=
  ⟨10 * (τ.val + 1), by have h := τ.isLt; omega⟩

/-- Mean Youden's `J` statistic of scheme `s` across the 14 environments at integer threshold
`τ.val + 1 ∈ {1, 2, 3, 4}`. -/
def meanYoudenJAtIntQ (s : CoalitionScheme) (τ : Fin 4) : ℚ :=
  (∑ k : Fin 14,
    youdenJQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 ((τ.val + 1 : ℕ) : ℚ)) / 14

/-- Unfolding formula for `meanYoudenJAtIntQ`. -/
theorem meanYoudenJAtIntQ_def (s : CoalitionScheme) (τ : Fin 4) :
    meanYoudenJAtIntQ s τ =
      (∑ k : Fin 14,
        youdenJQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 ((τ.val + 1 : ℕ) : ℚ)) /
        14 := rfl

private lemma retaliationNum_eq_sum_drop_distList4Aux (wZ pZ : Fin 4 → ℕ) (t : Fin 41) :
    retaliationNum wZ pZ t =
      ((distList4Aux (wZ 0) (wZ 1) (wZ 2) (wZ 3) (pZ 0) (pZ 1) (pZ 2) (pZ 3) 16).drop
        t.val).sum := by
  rw [retaliationNum_eq_sum_drop_distList, distList_def, distList4Aux_eq wZ pZ le_rfl]

private def youdenBucketDiff4Nat (w p q : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : ℤ :=
  let dP := distList4Aux w.1 w.2.1 w.2.2.1 w.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2 16
  let dQ := distList4Aux w.1 w.2.1 w.2.2.1 w.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2 16
  ((dP.drop t).sum : ℤ) - ((dQ.drop t).sum : ℤ)

private lemma youdenJQ_int_eq_youdenBucketDiff4Nat (s : CoalitionScheme) (k : Fin 14)
    (t : Fin 41) :
    youdenJQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 ((t.val : ℚ) / 10) =
      (youdenBucketDiff4Nat (weights4 s)
        (table1PZ k 0, table1PZ k 1, table1PZ k 2, table1PZ k 3)
        (table1QZ k 0, table1QZ k 1, table1QZ k 2, table1QZ k 3) t.val : ℚ) / 100 ^ 4 := by
  rw [youdenJQ_def, schemeWeightsQ_eq_fun, table1PQ_def,
    retaliationProbQ_eq_retaliationNum (schemeWeightsZ_sum_le s) (table1PZ_le_100 k) t,
    retaliationProbQ_eq_retaliationNum (schemeWeightsZ_sum_le s) (table1QZ_le_100 k) t,
    retaliationNum_eq_sum_drop_distList4Aux, retaliationNum_eq_sum_drop_distList4Aux, weights4_eq s]
  dsimp only [youdenBucketDiff4Nat]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

private def sumYoudenInt4 (w : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : ℤ :=
  (table1PQ4.map fun pq ↦ youdenBucketDiff4Nat w pq.1 pq.2 t).sum

/-- Expected 14-environment sum of Youden's `J` numerators at integer thresholds `1, 2, 3, 4`
(scaled by `100 ^ 4`). -/
def expectedYoudenIntSum : CoalitionScheme → Fin 4 → ℤ
  | .unbiased => ![648987413, 1058069061, 854759639, 320183887]
  | .dictator => ![799000000, 799000000, 799000000, 799000000]
  | .veto => ![977401174, 799000000, 879667887, 320183887]
  | .technology => ![864204787, 1013435187, 606868313, 320183887]
  | .frontline => ![977401174, 988229300, 746198226, 320183887]
  | .geographical => ![864204787, 1013435187, 606868313, 320183887]
  | .twoBloc => ![864204787, 1027894274, 606868313, 320183887]

private lemma sumYoudenInt4_unbiased :
    ∀ τ : Fin 4, sumYoudenInt4 (weights4 .unbiased) (bucketIndex4 τ).val =
      expectedYoudenIntSum .unbiased τ := by decide
private lemma sumYoudenInt4_dictator :
    ∀ τ : Fin 4, sumYoudenInt4 (weights4 .dictator) (bucketIndex4 τ).val =
      expectedYoudenIntSum .dictator τ := by decide
private lemma sumYoudenInt4_veto :
    ∀ τ : Fin 4, sumYoudenInt4 (weights4 .veto) (bucketIndex4 τ).val =
      expectedYoudenIntSum .veto τ := by decide
private lemma sumYoudenInt4_technology :
    ∀ τ : Fin 4, sumYoudenInt4 (weights4 .technology) (bucketIndex4 τ).val =
      expectedYoudenIntSum .technology τ := by decide
private lemma sumYoudenInt4_frontline :
    ∀ τ : Fin 4, sumYoudenInt4 (weights4 .frontline) (bucketIndex4 τ).val =
      expectedYoudenIntSum .frontline τ := by decide
private lemma sumYoudenInt4_geographical :
    ∀ τ : Fin 4, sumYoudenInt4 (weights4 .geographical) (bucketIndex4 τ).val =
      expectedYoudenIntSum .geographical τ := by decide
private lemma sumYoudenInt4_twoBloc :
    ∀ τ : Fin 4, sumYoudenInt4 (weights4 .twoBloc) (bucketIndex4 τ).val =
      expectedYoudenIntSum .twoBloc τ := by decide

private lemma sumYoudenInt4_eq (s : CoalitionScheme) (τ : Fin 4) :
    sumYoudenInt4 (weights4 s) (bucketIndex4 τ).val = expectedYoudenIntSum s τ := by
  cases s
  · exact sumYoudenInt4_unbiased τ
  · exact sumYoudenInt4_dictator τ
  · exact sumYoudenInt4_veto τ
  · exact sumYoudenInt4_technology τ
  · exact sumYoudenInt4_frontline τ
  · exact sumYoudenInt4_geographical τ
  · exact sumYoudenInt4_twoBloc τ

/-- Exact mean Youden's `J` statistic at integer threshold `τ.val + 1 ∈ {1, 2, 3, 4}`. -/
theorem meanYoudenJAtIntQ_eq (s : CoalitionScheme) (τ : Fin 4) :
    meanYoudenJAtIntQ s τ = (expectedYoudenIntSum s τ : ℚ) / (14 * 100 ^ 4) := by
  rw [meanYoudenJAtIntQ_def]
  have hcast : ∀ k : Fin 14,
      ((τ.val + 1 : ℕ) : ℚ) = ((bucketIndex4 τ).val : ℚ) / 10 := fun _ ↦ by
    dsimp [bucketIndex4]
    push_cast
    ring
  have hterm : ∀ k : Fin 14,
      youdenJQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 ((τ.val + 1 : ℕ) : ℚ) =
        (youdenBucketDiff4Nat (weights4 s)
          (table1PZ k 0, table1PZ k 1, table1PZ k 2, table1PZ k 3)
          (table1QZ k 0, table1QZ k 1, table1QZ k 2, table1QZ k 3)
          (bucketIndex4 τ).val : ℚ) / 100 ^ 4 := fun k ↦ by
    rw [hcast k, youdenJQ_int_eq_youdenBucketDiff4Nat]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_div]
  have hsum : ∑ k : Fin 14,
      youdenBucketDiff4Nat (weights4 s)
        (table1PZ k 0, table1PZ k 1, table1PZ k 2, table1PZ k 3)
        (table1QZ k 0, table1QZ k 1, table1QZ k 2, table1QZ k 3) (bucketIndex4 τ).val =
      sumYoudenInt4 (weights4 s) (bucketIndex4 τ).val := by
    rw [sumYoudenInt4, table1PQ4_eq, List.map_map, ← list_sum_finRange_int]
    rfl
  have hsumq : (∑ k : Fin 14,
      (youdenBucketDiff4Nat (weights4 s)
        (table1PZ k 0, table1PZ k 1, table1PZ k 2, table1PZ k 3)
        (table1QZ k 0, table1QZ k 1, table1QZ k 2, table1QZ k 3)
        (bucketIndex4 τ).val : ℚ)) =
      (expectedYoudenIntSum s τ : ℚ) := by
    have hz := hsum.trans (sumYoudenInt4_eq s τ)
    exact_mod_cast hz
  rw [hsumq]
  ring

/-- Among integer thresholds `{1, 2, 3, 4}`, `τ = 2` (`τ = 1 : Fin 4`) strictly maximizes the
14-environment mean Youden's `J` for `unbiased`, `technology`, `frontline`, `geographical`, and
`twoBloc`. -/
theorem meanYoudenJAtIntQ_lt_two (s : CoalitionScheme)
    (hs : s = .unbiased ∨ s = .technology ∨ s = .frontline ∨ s = .geographical ∨ s = .twoBloc)
    (τ : Fin 4) (hτ : τ ≠ 1) :
    meanYoudenJAtIntQ s τ < meanYoudenJAtIntQ s 1 := by
  rw [meanYoudenJAtIntQ_eq, meanYoudenJAtIntQ_eq]
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  have hlt : expectedYoudenIntSum s τ < expectedYoudenIntSum s 1 := by
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> fin_cases τ <;>
      first | contradiction | decide
  exact_mod_cast hlt

/-- Among integer thresholds `{1, 2, 3, 4}`, `τ = 1` (`τ = 0 : Fin 4`) strictly maximizes the
14-environment mean Youden's `J` for `veto`. -/
theorem meanYoudenJAtIntQ_veto_lt_one (τ : Fin 4) (hτ : τ ≠ 0) :
    meanYoudenJAtIntQ .veto τ < meanYoudenJAtIntQ .veto 0 := by
  rw [meanYoudenJAtIntQ_eq, meanYoudenJAtIntQ_eq]
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  have hlt : expectedYoudenIntSum .veto τ < expectedYoudenIntSum .veto 0 := by
    fin_cases τ <;> first | contradiction | decide
  exact_mod_cast hlt

/-- For `dictator`, every integer threshold `{1, 2, 3, 4}` achieves the global optimal mean
`meanYoudenJMaxQ .dictator`. -/
theorem meanYoudenJAtIntQ_dictator_eq (τ : Fin 4) :
    meanYoudenJAtIntQ .dictator τ = meanYoudenJMaxQ .dictator := by
  rw [meanYoudenJAtIntQ_eq, meanYoudenJMaxQ_eq]
  have h1 : expectedYoudenIntSum .dictator τ = 799000000 := by fin_cases τ <;> decide
  have h2 : (expectedYoudenSummary .dictator).1 = 799000000 := by decide
  rw [h1, h2]

/-- At integer threshold `τ = 2`, `unbiased` strictly outperforms `technology` on 14-environment
mean Youden's `J`. -/
theorem meanYoudenJAtIntQ_technology_lt_unbiased_two :
    meanYoudenJAtIntQ .technology 1 < meanYoudenJAtIntQ .unbiased 1 := by
  rw [meanYoudenJAtIntQ_eq, meanYoudenJAtIntQ_eq]
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  have hlt : expectedYoudenIntSum .technology 1 < expectedYoudenIntSum .unbiased 1 := by decide
  exact_mod_cast hlt

/-- For `unbiased` (majority rule), threshold `τ = 2` attains the global maximum `youdenJMaxQ` in
every single one of the 14 environments in `table1PQ`. -/
theorem youdenJQ_unbiased_two_eq_max (k : Fin 14) :
    youdenJQ (schemeWeightsQ .unbiased) (table1PQ k).1 (table1PQ k).2 2 =
      youdenJMaxQ (schemeWeightsQ .unbiased) (table1PQ k).1 (table1PQ k).2 := by
  have h2 : (2 : ℚ) = ((20 : Fin 41).val : ℚ) / 10 := by norm_num
  have hv : (20 : Fin 41).val = 20 := rfl
  rw [h2, youdenJQ_int_eq_youdenBucketDiff4Nat, hv, youdenJMaxQ_scheme_eq_fast,
    fastStats_eq_fastStats4Nat, ← weights4_eq .unbiased]
  dsimp only
  have heq : ∀ m : Fin 14,
      youdenBucketDiff4Nat (weights4 .unbiased)
        (table1PZ m 0, table1PZ m 1, table1PZ m 2, table1PZ m 3)
        (table1QZ m 0, table1QZ m 1, table1QZ m 2, table1QZ m 3) 20 =
      ((fastStats4Nat (weights4 .unbiased)
        (table1PZ m 0, table1PZ m 1, table1PZ m 2, table1PZ m 3)
        (table1QZ m 0, table1QZ m 1, table1QZ m 2, table1QZ m 3)).2.2 : ℤ) := by decide
  rw [heq k]

/-- On environment index 4 (`table1PQ 4`), `technology` attains its global maximum `youdenJMaxQ`
at integer threshold `τ = 2`. -/
theorem youdenJQ_technology_pair4_two_eq_max :
    youdenJQ (schemeWeightsQ .technology) (table1PQ 4).1 (table1PQ 4).2 2 =
      youdenJMaxQ (schemeWeightsQ .technology) (table1PQ 4).1 (table1PQ 4).2 := by
  have h2 : (2 : ℚ) = ((20 : Fin 41).val : ℚ) / 10 := by norm_num
  have hv : (20 : Fin 41).val = 20 := rfl
  rw [h2, youdenJQ_int_eq_youdenBucketDiff4Nat, hv, youdenJMaxQ_scheme_eq_fast,
    fastStats_eq_fastStats4Nat, ← weights4_eq .technology]
  dsimp only
  have heq :
      youdenBucketDiff4Nat (weights4 .technology)
        (table1PZ 4 0, table1PZ 4 1, table1PZ 4 2, table1PZ 4 3)
        (table1QZ 4 0, table1QZ 4 1, table1QZ 4 2, table1QZ 4 3) 20 =
      ((fastStats4Nat (weights4 .technology)
        (table1PZ 4 0, table1PZ 4 1, table1PZ 4 2, table1PZ 4 3)
        (table1QZ 4 0, table1QZ 4 1, table1QZ 4 2, table1QZ 4 3)).2.2 : ℤ) := by decide
  rw [heq]

/-- On environment index 4 (`table1PQ 4`), `technology` strictly outperforms `unbiased` on
Youden's `J` at threshold `τ = 2`. -/
theorem youdenJQ_pair4_unbiased_lt_technology :
    youdenJQ (schemeWeightsQ .unbiased) (table1PQ 4).1 (table1PQ 4).2 2 <
      youdenJQ (schemeWeightsQ .technology) (table1PQ 4).1 (table1PQ 4).2 2 := by
  have h2 : (2 : ℚ) = ((20 : Fin 41).val : ℚ) / 10 := by norm_num
  have hv : (20 : Fin 41).val = 20 := rfl
  rw [h2, youdenJQ_int_eq_youdenBucketDiff4Nat, youdenJQ_int_eq_youdenBucketDiff4Nat, hv]
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  have hlt :
      youdenBucketDiff4Nat (weights4 .unbiased)
        (table1PZ 4 0, table1PZ 4 1, table1PZ 4 2, table1PZ 4 3)
        (table1QZ 4 0, table1QZ 4 1, table1QZ 4 2, table1QZ 4 3) 20 <
      youdenBucketDiff4Nat (weights4 .technology)
        (table1PZ 4 0, table1PZ 4 1, table1PZ 4 2, table1PZ 4 3)
        (table1QZ 4 0, table1QZ 4 1, table1QZ 4 2, table1QZ 4 3) 20 := by decide
  exact_mod_cast hlt

/-- On environment index 0 (`table1PQ 0`), `twoBloc` at `τ = 2` is strictly below its unrestricted
continuous maximum `youdenJMaxQ`. -/
theorem youdenJQ_twoBloc_pair0_two_lt_max :
    youdenJQ (schemeWeightsQ .twoBloc) (table1PQ 0).1 (table1PQ 0).2 2 <
      youdenJMaxQ (schemeWeightsQ .twoBloc) (table1PQ 0).1 (table1PQ 0).2 := by
  have h2 : (2 : ℚ) = ((20 : Fin 41).val : ℚ) / 10 := by norm_num
  have hv : (20 : Fin 41).val = 20 := rfl
  rw [h2, youdenJQ_int_eq_youdenBucketDiff4Nat, hv, youdenJMaxQ_scheme_eq_fast,
    fastStats_eq_fastStats4Nat, ← weights4_eq .twoBloc]
  dsimp only
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  have hlt :
      youdenBucketDiff4Nat (weights4 .twoBloc)
        (table1PZ 0 0, table1PZ 0 1, table1PZ 0 2, table1PZ 0 3)
        (table1QZ 0 0, table1QZ 0 1, table1QZ 0 2, table1QZ 0 3) 20 <
      ((fastStats4Nat (weights4 .twoBloc)
        (table1PZ 0 0, table1PZ 0 1, table1PZ 0 2, table1PZ 0 3)
        (table1QZ 0 0, table1QZ 0 1, table1QZ 0 2, table1QZ 0 3)).2.2 : ℤ) := by decide
  exact_mod_cast hlt

/-- On environment index 3 (`table1PQ 3`), `veto` at `τ = 1` is strictly below its unrestricted
continuous maximum `youdenJMaxQ`. -/
theorem youdenJQ_veto_pair3_one_lt_max :
    youdenJQ (schemeWeightsQ .veto) (table1PQ 3).1 (table1PQ 3).2 1 <
      youdenJMaxQ (schemeWeightsQ .veto) (table1PQ 3).1 (table1PQ 3).2 := by
  have h1 : (1 : ℚ) = ((10 : Fin 41).val : ℚ) / 10 := by norm_num
  have hv : (10 : Fin 41).val = 10 := rfl
  rw [h1, youdenJQ_int_eq_youdenBucketDiff4Nat, hv, youdenJMaxQ_scheme_eq_fast,
    fastStats_eq_fastStats4Nat, ← weights4_eq .veto]
  dsimp only
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  have hlt :
      youdenBucketDiff4Nat (weights4 .veto)
        (table1PZ 3 0, table1PZ 3 1, table1PZ 3 2, table1PZ 3 3)
        (table1QZ 3 0, table1QZ 3 1, table1QZ 3 2, table1QZ 3 3) 10 <
      ((fastStats4Nat (weights4 .veto)
        (table1PZ 3 0, table1PZ 3 1, table1PZ 3 2, table1PZ 3 3)
        (table1QZ 3 0, table1QZ 3 1, table1QZ 3 2, table1QZ 3 3)).2.2 : ℤ) := by decide
  exact_mod_cast hlt

end DiscreteThresholds

end TableStatistics

/-! ### Section 5 13-environment majority-rule averages -/

section Conclusions

/-- Average retaliation probability `R(2)` for majority rule across the 13 non-outlier
environments (omitting environment index `8`). -/
def avgRetaliation13Q : ℚ :=
  (∑ k : Fin 14 with k ≠ 8, retaliationProbQ unbiasedWeightsQ (table1PQ k).1 2) / 13

/-- Unfolding formula for `avgRetaliation13Q`. -/
theorem avgRetaliation13Q_def : avgRetaliation13Q =
    (∑ k : Fin 14 with k ≠ 8, retaliationProbQ unbiasedWeightsQ (table1PQ k).1 2) / 13 := rfl

/-- Average escalation probability `F(2)` for majority rule across the 13 non-outlier
environments (omitting environment index `8`). -/
def avgEscalation13Q : ℚ :=
  (∑ k : Fin 14 with k ≠ 8, retaliationProbQ unbiasedWeightsQ (table1PQ k).2 2) / 13

/-- Unfolding formula for `avgEscalation13Q`. -/
theorem avgEscalation13Q_def : avgEscalation13Q =
    (∑ k : Fin 14 with k ≠ 8, retaliationProbQ unbiasedWeightsQ (table1PQ k).2 2) / 13 := rfl

/-- Exact rational value of the 13-environment majority-rule average retaliation probability. -/
theorem avgRetaliation13Q_eq : avgRetaliation13Q = 1198984689 / 1300000000 := by
  rw [avgRetaliation13Q_def]
  have hterm : ∀ k : Fin 14,
      retaliationProbQ unbiasedWeightsQ (table1PQ k).1 2 =
        (retaliationNum unbiasedWeightsZ (table1PZ k) 20 : ℚ) / 100 ^ 4 := by
    intro k; have h2 : ((20 : Fin 41).val : ℚ) / 10 = 2 := by norm_num
    rw [← h2]
    have h1 := retaliationProbQ_eq_retaliationNum
      (schemeWeightsZ_sum_le .unbiased) (table1PZ_le_100 k) 20
    have hw : (fun i ↦ (schemeWeightsZ .unbiased i : ℚ) / 10) = unbiasedWeightsQ := by
      rw [← schemeWeightsQ_eq_fun]; rfl
    rw [hw] at h1; exact h1
  have hfilt : ∀ k ∈ Finset.univ.filter (fun k : Fin 14 ↦ k ≠ 8),
      retaliationProbQ unbiasedWeightsQ (table1PQ k).1 2 =
        (retaliationNum unbiasedWeightsZ (table1PZ k) 20 : ℚ) / 100 ^ 4 := fun k _ ↦ hterm k
  rw [Finset.sum_congr rfl hfilt, ← Finset.sum_div]
  have hsum : ∑ k : Fin 14 with k ≠ 8, retaliationNum unbiasedWeightsZ (table1PZ k) 20 =
      1198984689 := by decide
  have hcast : (∑ k : Fin 14 with k ≠ 8, (retaliationNum unbiasedWeightsZ (table1PZ k) 20 : ℚ)) =
      1198984689 := by exact_mod_cast hsum
  rw [hcast]; norm_num

/-- Decimal interval `[0.922, 0.923]` for the 13-environment majority-rule average retaliation
probability. -/
theorem avgRetaliation13Q_bounds :
    922 / 1000 ≤ avgRetaliation13Q ∧ avgRetaliation13Q ≤ 923 / 1000 := by
  rw [avgRetaliation13Q_eq]; exact ⟨by norm_num, by norm_num⟩

/-- Exact rational value of the 13-environment majority-rule average escalation probability. -/
theorem avgEscalation13Q_eq : avgEscalation13Q = 38966407 / 325000000 := by
  rw [avgEscalation13Q_def]
  have hterm : ∀ k : Fin 14,
      retaliationProbQ unbiasedWeightsQ (table1PQ k).2 2 =
        (retaliationNum unbiasedWeightsZ (table1QZ k) 20 : ℚ) / 100 ^ 4 := by
    intro k; have h2 : ((20 : Fin 41).val : ℚ) / 10 = 2 := by norm_num
    rw [← h2]
    have h1 := retaliationProbQ_eq_retaliationNum
      (schemeWeightsZ_sum_le .unbiased) (table1QZ_le_100 k) 20
    have hw : (fun i ↦ (schemeWeightsZ .unbiased i : ℚ) / 10) = unbiasedWeightsQ := by
      rw [← schemeWeightsQ_eq_fun]; rfl
    rw [hw] at h1; exact h1
  have hfilt : ∀ k ∈ Finset.univ.filter (fun k : Fin 14 ↦ k ≠ 8),
      retaliationProbQ unbiasedWeightsQ (table1PQ k).2 2 =
        (retaliationNum unbiasedWeightsZ (table1QZ k) 20 : ℚ) / 100 ^ 4 := fun k _ ↦ hterm k
  rw [Finset.sum_congr rfl hfilt, ← Finset.sum_div]
  have hsum : ∑ k : Fin 14 with k ≠ 8, retaliationNum unbiasedWeightsZ (table1QZ k) 20 =
      155865628 := by decide
  have hcast : (∑ k : Fin 14 with k ≠ 8, (retaliationNum unbiasedWeightsZ (table1QZ k) 20 : ℚ)) =
      155865628 := by exact_mod_cast hsum
  rw [hcast]; norm_num

/-- Decimal interval `[0.119, 0.120]` for the 13-environment majority-rule average escalation
probability. -/
theorem avgEscalation13Q_bounds :
    119 / 1000 ≤ avgEscalation13Q ∧ avgEscalation13Q ≤ 120 / 1000 := by
  rw [avgEscalation13Q_eq]; exact ⟨by norm_num, by norm_num⟩

end Conclusions

end Papers.arxiv_2604_08482
