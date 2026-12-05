module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Shay Moran, Shlomo Moran,
   "Sorting from Counterexamples", arXiv:2608.21579 (v1), https://arxiv.org/abs/2608.21579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2608_21579.Defs

/-!
# Query Complexity, Randomized Learners, and Geometric Ranking Classes

This module develops the halting query count, counterexample trajectories, expected query
complexity of randomized proper learners, and geometric and polynomial ranking classes studied in
Noga Alon, Shay Moran, and Shlomo Moran, *Sorting from Counterexamples* (`arXiv:2608.21579v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21579.counterexampleHistory`: round-by-round counterexample trajectory prior
  to confirmation.
* `Papers.arxiv_2608_21579.queryCount`,
  `Papers.arxiv_2608_21579.queryCount_le_add_one_of_counterexample_bound`: halting query count in
  `ℝ≥0∞` and universal upper-bound bridge from counterexample-round bounds.
* `Papers.arxiv_2608_21579.IsMeasurableLearner`,
  `Papers.arxiv_2608_21579.expectedQueryCount`,
  `Papers.arxiv_2608_21579.worstCaseExpectedQueries`,
  `Papers.arxiv_2608_21579.worstCaseDetQueries`: measurable randomized proper learners and
  worst-case expected / deterministic query complexity.
* `Papers.arxiv_2608_21579.IsDirectionInduced`,
  `Papers.arxiv_2608_21579.IsGeometricRankingClass`,
  `Papers.arxiv_2608_21579.IsPolynomialInduced`,
  `Papers.arxiv_2608_21579.polynomialRankingClass`: `d`-dimensional geometric ranking classes and
  low-degree polynomial ranking classes `𝒫_{n,d}`.

## Source correspondence

* Query complexity and randomized learners: `main.tex`
  (Section 1, lines 139–161).
* Geometric ranking classes: `main.tex`
  (Section 1.1, lines 328–337, and Section 5, lines 1758–1789).
* Polynomial ranking classes `𝒫_{n,d}`: `main.tex`
  (Section 5.2, lines 2192–2200).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21579

open MeasureTheory Polynomial
open scoped ENNReal RealInnerProductSpace

/-! ### Counterexample trajectories and halting query count -/

/-- Counterexample trajectory after `t` rounds: `some (pastQ, pastC)` if all first `t` queries
received counterexamples without terminating, and `none` if `O` already returned `correct` on one
of the first `t` queries. -/
def counterexampleHistory {n : ℕ} (L : DetLearner n) (O : CounterexampleOracle n) :
    ℕ → Option (List (Equiv.Perm (Fin n)) × List (ItemPair n))
  | 0 => some ([], [])
  | t + 1 =>
      match counterexampleHistory L O t with
      | none => none
      | some (qs, cs) =>
          let π := L cs
          match O qs π with
          | .correct => none
          | .counterexample p => some (qs ++ [π], cs ++ [p])

@[simp]
theorem counterexampleHistory_zero {n : ℕ} (L : DetLearner n) (O : CounterexampleOracle n) :
    counterexampleHistory L O 0 = some ([], []) := by rfl

@[simp]
theorem counterexampleHistory_succ {n : ℕ} (L : DetLearner n) (O : CounterexampleOracle n)
    (t : ℕ) :
    counterexampleHistory L O (t + 1) =
      match counterexampleHistory L O t with
      | none => none
      | some (qs, cs) =>
          match O qs (L cs) with
          | .correct => none
          | .counterexample p => some (qs ++ [L cs], cs ++ [p]) := by rfl

/-- Total number of queries made by deterministic learner `L` against oracle `O` before `O`
confirms correctness, valued in `ℝ≥0∞` (`⊤` if the interaction never terminates). -/
noncomputable def queryCount {n : ℕ} (L : DetLearner n) (O : CounterexampleOracle n) : ℝ≥0∞ :=
  ⨅ fuel : ℕ, match queryCountUpTo L O fuel [] [] with
    | some q => (q : ℝ≥0∞)
    | none => ⊤

theorem queryCount_def {n : ℕ} (L : DetLearner n) (O : CounterexampleOracle n) :
    queryCount L O = ⨅ fuel : ℕ, match queryCountUpTo L O fuel [] [] with
      | some q => (q : ℝ≥0∞)
      | none => ⊤ := by rfl

theorem queryCount_eq_of_queryCountUpTo {n : ℕ} {L : DetLearner n} {O : CounterexampleOracle n}
    {fuel q : ℕ} (h : queryCountUpTo L O fuel [] [] = some q) :
    queryCount L O = (q : ℝ≥0∞) := by
  apply le_antisymm
  · refine iInf_le_of_le fuel ?_
    simp [h]
  · refine le_iInf fun m ↦ ?_
    cases hm : queryCountUpTo L O m [] [] with
    | none => exact le_top
    | some q' =>
      have hstab1 := queryCountUpTo_stable h (Nat.le_max_left q q')
      have hstab2 := queryCountUpTo_stable hm (Nat.le_max_right q q')
      have heq : q = q' := Option.some.inj (hstab1.symm.trans hstab2)
      simp [heq]

theorem one_le_queryCount {n : ℕ} (L : DetLearner n) (O : CounterexampleOracle n) :
    (1 : ℝ≥0∞) ≤ queryCount L O := by
  refine le_iInf fun fuel ↦ ?_
  cases h : queryCountUpTo L O fuel [] [] with
  | none => exact le_top
  | some q =>
    have h1 : (1 : ℕ) ≤ q := (queryCountUpTo_pos_and_le h).1
    change (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞)
    exact_mod_cast h1

private lemma counterexampleHistory_spec_aux {n : ℕ} (L : DetLearner n)
    (O : CounterexampleOracle n) (t : ℕ) :
    (∀ qs cs, counterexampleHistory L O t = some (qs, cs) →
      qs.length = t ∧ cs.length = t ∧
      activeReplies O [] qs =
        List.zipWith (fun π p ↦ (π, OracleReply.counterexample p)) qs cs ∧
      (∀ (idx : ℕ) (hiQ : idx < qs.length) (hiC : idx < cs.length),
        qs[idx] = L (cs.take idx) ∧
        O (qs.take idx) qs[idx] = .counterexample cs[idx]) ∧
      ∀ m, queryCountUpTo L O m [] [] =
        (queryCountUpTo L O (m - t) qs cs).map (· + t)) ∧
    (counterexampleHistory L O t = none →
      ∃ q ≤ t, queryCountUpTo L O t [] [] = some q) := by
  induction t with
  | zero =>
    refine ⟨?_, by simp⟩
    intro qs cs h
    simp only [counterexampleHistory_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, activeReplies_nil O [], fun idx hiQ _ ↦ (Nat.not_lt_zero idx hiQ).elim,
      fun m ↦ ?_⟩
    cases hq : queryCountUpTo L O m [] [] <;> simp
  | succ t ih =>
    obtain ⟨ih_some, ih_none⟩ := ih
    constructor
    · intro qs' cs' hsucc
      simp only [counterexampleHistory_succ] at hsucc
      cases ht : counterexampleHistory L O t with
      | none => simp [ht] at hsucc
      | some pair =>
        rcases pair with ⟨qs, cs⟩
        simp only [ht] at hsucc
        cases hO : O qs (L cs) with
        | correct => simp [hO] at hsucc
        | counterexample p =>
          simp only [hO, Option.some.injEq, Prod.mk.injEq] at hsucc
          obtain ⟨rfl, rfl⟩ := hsucc
          obtain ⟨hlenQ, hlenC, _, hstep, hfuel⟩ := ih_some qs cs ht
          have hact' : activeReplies O [] (qs ++ [L cs]) =
              List.zipWith (fun π q ↦ (π, OracleReply.counterexample q))
                (qs ++ [L cs]) (cs ++ [p]) := by
            have hprefix : ∀ (k : ℕ), k ≤ t →
                activeReplies O (qs.take k) ((qs.drop k) ++ [L cs]) =
                  List.zipWith (fun π q ↦ (π, OracleReply.counterexample q))
                    ((qs.drop k) ++ [L cs]) ((cs.drop k) ++ [p]) := by
              intro k hk
              obtain ⟨d, hd⟩ : ∃ d, k = t - d := ⟨t - k, by omega⟩
              subst hd
              induction d with
              | zero =>
                simp only [Nat.sub_zero, List.take_of_length_le hlenQ.le,
                  List.drop_of_length_le hlenQ.le, List.drop_of_length_le hlenC.le,
                  List.nil_append]
                simp [hO]
              | succ d ihd =>
                by_cases hdt : t ≤ d
                · have heq : t - (d + 1) = t - d := by omega
                  rw [heq]
                  exact ihd (by omega)
                · push Not at hdt
                  set idx := t - (d + 1)
                  have hidxQ : idx < qs.length := by omega
                  have hidxC : idx < cs.length := by omega
                  have hsucc_idx : idx + 1 = t - d := by omega
                  have hq_drop : qs.drop idx = qs[idx] :: qs.drop (idx + 1) :=
                    List.drop_eq_getElem_cons hidxQ
                  have hc_drop : cs.drop idx = cs[idx] :: cs.drop (idx + 1) :=
                    List.drop_eq_getElem_cons hidxC
                  have htake_snoc : qs.take idx ++ [qs[idx]] = qs.take (idx + 1) :=
                    (List.take_succ_eq_append_getElem hidxQ).symm
                  rw [hq_drop, hc_drop, List.cons_append, List.cons_append,
                    activeReplies_cons_of_counterexample (hstep idx hidxQ hidxC).2,
                    htake_snoc, hsucc_idx, ihd (by omega)]
                  rfl
            simpa using hprefix 0 (Nat.zero_le t)
          refine ⟨by simp [hlenQ], by simp [hlenC], hact', ?_, ?_⟩
          · intro idx hiQ' hiC'
            have hidx_lt : idx < t + 1 := by simpa [hlenQ] using hiQ'
            by_cases hit : idx < t
            · have hiQ : idx < qs.length := by omega
              have hiC : idx < cs.length := by omega
              obtain ⟨hqi, hOi⟩ := hstep idx hiQ hiC
              have hq_get : (qs ++ [L cs])[idx] = qs[idx] := List.getElem_append_left hiQ
              have hc_get : (cs ++ [p])[idx] = cs[idx] := List.getElem_append_left hiC
              have hq_take : (qs ++ [L cs]).take idx = qs.take idx :=
                List.take_append_of_le_length hiQ.le
              have hc_take : (cs ++ [p]).take idx = cs.take idx :=
                List.take_append_of_le_length hiC.le
              rw [hq_get, hc_get, hq_take, hc_take]
              exact ⟨hqi, hOi⟩
            · have hieq : idx = t := by omega
              subst idx
              have hq_get : (qs ++ [L cs])[t] = L cs := by simp [hlenQ]
              have hc_get : (cs ++ [p])[t] = p := by simp [hlenC]
              have hq_take : (qs ++ [L cs]).take t = qs := by
                simp [List.take_append_of_le_length hlenQ.symm.le, hlenQ]
              have hc_take : (cs ++ [p]).take t = cs := by
                simp [List.take_append_of_le_length hlenC.symm.le, hlenC]
              rw [hq_get, hc_get, hq_take, hc_take]
              exact ⟨rfl, hO⟩
          · intro m
            rw [hfuel m]
            by_cases hmt : m ≤ t
            · have h1 : m - t = 0 := by omega
              have h2 : m - (t + 1) = 0 := by omega
              simp [h1, h2]
            · obtain ⟨r, hr⟩ : ∃ r, m - t = r + 1 := ⟨m - t - 1, by omega⟩
              have hr' : m - (t + 1) = r := by omega
              rw [hr, hr']
              simp [hO, Option.map_map, Function.comp_def, Nat.add_right_comm, Nat.add_assoc]
    · intro hnone
      simp only [counterexampleHistory_succ] at hnone
      cases ht : counterexampleHistory L O t with
      | none =>
        obtain ⟨q, hqt, hq⟩ := ih_none ht
        exact ⟨q, by omega, queryCountUpTo_stable hq (by omega)⟩
      | some pair =>
        rcases pair with ⟨qs, cs⟩
        simp only [ht] at hnone
        obtain ⟨_, _, _, _, hfuel⟩ := ih_some qs cs ht
        cases hO : O qs (L cs) with
        | counterexample p => simp [hO] at hnone
        | correct =>
          refine ⟨t + 1, le_rfl, ?_⟩
          rw [hfuel (t + 1), show t + 1 - t = 1 by omega]
          simp [hO, Nat.add_comm]

/-- If `counterexampleHistory L O t = none`, the learner terminates within at most `t` queries. -/
theorem queryCount_le_of_counterexampleHistory_eq_none {n : ℕ} {L : DetLearner n}
    {O : CounterexampleOracle n} {t : ℕ} (h : counterexampleHistory L O t = none) :
    queryCount L O ≤ (t : ℝ≥0∞) := by
  obtain ⟨q, hqt, hq⟩ := (counterexampleHistory_spec_aux L O t).2 h
  rw [queryCount_eq_of_queryCountUpTo hq]
  exact_mod_cast hqt

/-- Specification of an active `T`-round counterexample prefix
`counterexampleHistory L O T = some (qs, cs)`. -/
theorem counterexampleHistory_eq_some_spec {n : ℕ} {L : DetLearner n}
    {O : CounterexampleOracle n} {T : ℕ} {qs : List (Equiv.Perm (Fin n))}
    {cs : List (ItemPair n)} (h : counterexampleHistory L O T = some (qs, cs)) :
    qs.length = T ∧ cs.length = T ∧
      activeReplies O [] qs =
        List.zipWith (fun π p ↦ (π, OracleReply.counterexample p)) qs cs ∧
      ∀ (idx : ℕ) (hiQ : idx < qs.length) (hiC : idx < cs.length),
        qs[idx] = L (cs.take idx) ∧
        O (qs.take idx) qs[idx] = .counterexample cs[idx] := by
  obtain ⟨h1, h2, h3, h4, _⟩ := (counterexampleHistory_spec_aux L O T).1 qs cs h
  exact ⟨h1, h2, h3, h4⟩

/-- If `counterexampleHistory L O t = some (qs, cs)`, then the learner made at least `t + 1`
queries (`t + 1 ≤ queryCount L O`). -/
theorem add_one_le_queryCount_of_counterexampleHistory_eq_some {n : ℕ} {L : DetLearner n}
    {O : CounterexampleOracle n} {t : ℕ} {qs : List (Equiv.Perm (Fin n))}
    {cs : List (ItemPair n)} (h : counterexampleHistory L O t = some (qs, cs)) :
    ((t + 1 : ℕ) : ℝ≥0∞) ≤ queryCount L O := by
  obtain ⟨_, _, _, _, hfuel⟩ := (counterexampleHistory_spec_aux L O t).1 qs cs h
  refine le_iInf fun m ↦ ?_
  rw [hfuel m]
  cases hq : queryCountUpTo L O (m - t) qs cs with
  | none => exact le_top
  | some r =>
    have hr : 1 ≤ r := (queryCountUpTo_pos_and_le hq).1
    simp only [Option.map_some]
    exact_mod_cast (by omega : t + 1 ≤ r + t)

/-- Along any `T`-round counterexample trajectory against an admissible `k`-lie oracle for
`target`, the number of untruthful counterexamples in `zipWith` form is at most `k`. -/
theorem untruthfulCount_zipWith_le_of_counterexampleHistory {n k T : ℕ}
    {target : Equiv.Perm (Fin n)} {L : DetLearner n} {O : CounterexampleOracle n}
    (hO : IsAdmissibleOracle k target O)
    {qs : List (Equiv.Perm (Fin n))} {cs : List (ItemPair n)}
    (h : counterexampleHistory L O T = some (qs, cs)) :
    untruthfulCount target
      (List.zipWith (fun π p ↦ (π, OracleReply.counterexample p)) qs cs) ≤ k := by
  obtain ⟨_, _, hact, _⟩ := counterexampleHistory_eq_some_spec h
  rw [← hact]
  exact ((isAdmissibleOracle_def k target O).mp hO).2 qs

/-- Universal upper-bound bridge: if every `T`-round counterexample trajectory satisfies
`(T : ℝ) ≤ R` (with `0 ≤ R`), then the learner terminates within at most `R + 1` queries. -/
theorem queryCount_le_add_one_of_counterexample_bound {n : ℕ} {L : DetLearner n}
    {O : CounterexampleOracle n} {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ (T : ℕ) (qs : List (Equiv.Perm (Fin n))) (cs : List (ItemPair n)),
      counterexampleHistory L O T = some (qs, cs) → (T : ℝ) ≤ R) :
    queryCount L O ≤ ENNReal.ofReal (R + 1) := by
  let M : ℕ := ⌊R⌋₊
  have hnone : counterexampleHistory L O (M + 1) = none := by
    cases hh : counterexampleHistory L O (M + 1) with
    | none => rfl
    | some pair =>
      exfalso
      have hle : ((M + 1 : ℕ) : ℝ) ≤ R := hbound (M + 1) pair.1 pair.2 hh
      have hlt : R < (M : ℝ) + 1 := Nat.lt_floor_add_one R
      push_cast at hle
      linarith
  calc queryCount L O
    _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) := queryCount_le_of_counterexampleHistory_eq_none hnone
    _ = ENNReal.ofReal ((M : ℝ) + 1) := by
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
    _ ≤ ENNReal.ofReal (R + 1) :=
        ENNReal.ofReal_le_ofReal (by linarith [Nat.floor_le hR])

/-! ### Randomized proper learners and worst-case expected query complexity -/

/-- A randomized proper learner `L : Ω → DetLearner n` is measurable if for every counterexample
history `h` and permutation `π`, the event `{ω | L ω h = π}` is measurable. -/
def IsMeasurableLearner {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (L : Ω → DetLearner n) : Prop :=
  ∀ (h : List (ItemPair n)) (π : Equiv.Perm (Fin n)), MeasurableSet {ω : Ω | L ω h = π}

theorem isMeasurableLearner_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (L : Ω → DetLearner n) :
    IsMeasurableLearner L ↔
      ∀ (h : List (ItemPair n)) (π : Equiv.Perm (Fin n)),
        MeasurableSet {ω : Ω | L ω h = π} := by rfl

theorem isMeasurableLearner_const {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (L₀ : DetLearner n) : IsMeasurableLearner (fun _ : Ω ↦ L₀) := by
  intro h π
  by_cases heq : L₀ h = π <;> simp [heq]

private lemma measurable_option_queryCountUpTo {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → DetLearner n} (hL : IsMeasurableLearner L) (O : CounterexampleOracle n)
    (fuel : ℕ) :
    ∀ (pastQ : List (Equiv.Perm (Fin n))) (pastC : List (ItemPair n)) (res : Option ℕ),
      MeasurableSet {ω : Ω | queryCountUpTo (L ω) O fuel pastQ pastC = res} := by
  induction fuel with
  | zero =>
    intro _ _ res
    cases res <;> simp
  | succ fuel ih =>
    intro pastQ pastC res
    have heq : {ω : Ω | queryCountUpTo (L ω) O (fuel + 1) pastQ pastC = res} =
        ⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          ({ω : Ω | L ω pastC = π} ∩
            match O pastQ π with
            | .correct => {ω : Ω | some 1 = res}
            | .counterexample p =>
                {ω : Ω | (queryCountUpTo (L ω) O fuel (pastQ ++ [π]) (pastC ++ [p])).map
                  (· + 1) = res}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff]
      refine ⟨fun h ↦ ⟨L ω pastC, trivial, rfl, ?_⟩, ?_⟩
      · simp only [queryCountUpTo_succ] at h
        cases hO : O pastQ (L ω pastC) <;> simpa [hO] using h
      · rintro ⟨π, _, hπ, h⟩
        simp only [queryCountUpTo_succ, hπ]
        cases hO : O pastQ π <;> simpa [hO] using h
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun π _ ↦ (hL pastC π).inter ?_
    cases O pastQ π with
    | correct =>
      by_cases h1 : some 1 = res <;> simp [h1]
    | counterexample p =>
      cases res with
      | none =>
        simpa [Option.map_eq_none_iff] using ih (pastQ ++ [π]) (pastC ++ [p]) none
      | some m =>
        cases m with
        | zero =>
          convert MeasurableSet.empty
          ext ω
          simp
        | succ m =>
          convert ih (pastQ ++ [π]) (pastC ++ [p]) (some m) using 1
          ext ω
          simp [Option.map_eq_some_iff]

/-- Under `IsMeasurableLearner L`, the halting query count `ω ↦ queryCount (L ω) O` is
measurable into `ℝ≥0∞`. -/
theorem IsMeasurableLearner.measurable_queryCount {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → DetLearner n} (hL : IsMeasurableLearner L) (O : CounterexampleOracle n) :
    Measurable (fun ω ↦ queryCount (L ω) O) := by
  classical
  refine Measurable.iInf fun fuel ↦ ?_
  intro s _
  have hpart : ((fun ω : Ω ↦ match queryCountUpTo (L ω) O fuel [] [] with
      | some q => (q : ℝ≥0∞)
      | none => ⊤) ⁻¹' s) =
      (if (⊤ : ℝ≥0∞) ∈ s then {ω : Ω | queryCountUpTo (L ω) O fuel [] [] = none} else ∅) ∪
      ⋃ q ∈ Finset.range (fuel + 1),
        if (q : ℝ≥0∞) ∈ s then {ω : Ω | queryCountUpTo (L ω) O fuel [] [] = some q} else ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Finset.mem_range]
    cases h : queryCountUpTo (L ω) O fuel [] [] with
    | none =>
      change (⊤ : ℝ≥0∞) ∈ s ↔ _
      constructor
      · intro htop
        left
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc htop).elim]
        exact h
      · rintro (h1 | ⟨q, _, hq⟩)
        · by_contra hntop
          rw [ite_eq_right_iff.mpr fun hc ↦ (hntop hc).elim] at h1
          exact h1
        · by_cases hqs : (q : ℝ≥0∞) ∈ s
          · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hqs).elim] at hq
            have h' : queryCountUpTo (L ω) O fuel [] [] = some q := hq
            rw [h] at h'
            cases h'
          · rw [ite_eq_right_iff.mpr fun hc ↦ (hqs hc).elim] at hq
            exact hq.elim
    | some q =>
      change (q : ℝ≥0∞) ∈ s ↔ _
      have hqle : q < fuel + 1 := Nat.lt_succ_of_le (queryCountUpTo_pos_and_le h).2
      constructor
      · intro hqs
        right
        refine ⟨q, hqle, ?_⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc hqs).elim]
        exact h
      · rintro (h1 | ⟨q', _, hq'⟩)
        · by_cases htop : (⊤ : ℝ≥0∞) ∈ s
          · rw [ite_eq_left_iff.mpr fun hc ↦ (hc htop).elim] at h1
            have h' : queryCountUpTo (L ω) O fuel [] [] = none := h1
            rw [h] at h'
            cases h'
          · rw [ite_eq_right_iff.mpr fun hc ↦ (htop hc).elim] at h1
            exact h1.elim
        · by_cases hq's : (q' : ℝ≥0∞) ∈ s
          · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hq's).elim] at hq'
            have h' : queryCountUpTo (L ω) O fuel [] [] = some q' := hq'
            rw [h] at h'
            injection h' with heq
            subst heq
            exact hq's
          · rw [ite_eq_right_iff.mpr fun hc ↦ (hq's hc).elim] at hq'
            exact hq'.elim
  rw [hpart]
  refine MeasurableSet.union ?_ (Finset.measurableSet_biUnion _ fun q _ ↦ ?_)
  · split_ifs
    · exact measurable_option_queryCountUpTo hL O fuel [] [] none
    · exact MeasurableSet.empty
  · split_ifs
    · exact measurable_option_queryCountUpTo hL O fuel [] [] (some q)
    · exact MeasurableSet.empty

/-- Expected query count `𝔼_{ω ~ μ}[queryCount (L ω) O]` of a randomized proper learner `L`
against oracle `O`, valued in `ℝ≥0∞`. -/
noncomputable def expectedQueryCount {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → DetLearner n) (O : CounterexampleOracle n) : ℝ≥0∞ :=
  ∫⁻ ω, queryCount (L ω) O ∂μ

theorem expectedQueryCount_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → DetLearner n) (O : CounterexampleOracle n) :
    expectedQueryCount μ L O = ∫⁻ ω, queryCount (L ω) O ∂μ := by rfl

@[simp]
theorem expectedQueryCount_const {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L₀ : DetLearner n)
    (O : CounterexampleOracle n) :
    expectedQueryCount μ (fun _ ↦ L₀) O = queryCount L₀ O := by
  simp [expectedQueryCount]

/-- Worst-case expected query complexity of randomized proper learner `L` (under probability
measure `μ`) over all target rankings `target ∈ H` and all admissible `k`-lie oracles `O`. -/
noncomputable def worstCaseExpectedQueries {n : ℕ} (H : Set (Equiv.Perm (Fin n))) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (L : Ω → DetLearner n) : ℝ≥0∞ :=
  ⨆ (target : Equiv.Perm (Fin n)) (_ : target ∈ H)
    (O : {O : CounterexampleOracle n // IsAdmissibleOracle k target O}),
    expectedQueryCount μ L O.1

theorem worstCaseExpectedQueries_def {n : ℕ} (H : Set (Equiv.Perm (Fin n))) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (L : Ω → DetLearner n) :
    worstCaseExpectedQueries H k μ L =
      ⨆ (target : Equiv.Perm (Fin n)) (_ : target ∈ H)
        (O : {O : CounterexampleOracle n // IsAdmissibleOracle k target O}),
        expectedQueryCount μ L O.1 := by rfl

/-- Worst-case deterministic query complexity of deterministic proper learner `L₀` over all
targets `target ∈ H` and all admissible `k`-lie oracles `O`. -/
noncomputable def worstCaseDetQueries {n : ℕ} (H : Set (Equiv.Perm (Fin n))) (k : ℕ)
    (L₀ : DetLearner n) : ℝ≥0∞ :=
  ⨆ (target : Equiv.Perm (Fin n)) (_ : target ∈ H)
    (O : {O : CounterexampleOracle n // IsAdmissibleOracle k target O}),
    queryCount L₀ O.1

theorem worstCaseDetQueries_def {n : ℕ} (H : Set (Equiv.Perm (Fin n))) (k : ℕ)
    (L₀ : DetLearner n) :
    worstCaseDetQueries H k L₀ =
      ⨆ (target : Equiv.Perm (Fin n)) (_ : target ∈ H)
        (O : {O : CounterexampleOracle n // IsAdmissibleOracle k target O}),
        queryCount L₀ O.1 := by rfl

theorem le_worstCaseExpectedQueries {n : ℕ} {H : Set (Equiv.Perm (Fin n))} {k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Ω → DetLearner n}
    {target : Equiv.Perm (Fin n)} (ht : target ∈ H)
    {O : CounterexampleOracle n} (hO : IsAdmissibleOracle k target O) :
    expectedQueryCount μ L O ≤ worstCaseExpectedQueries H k μ L :=
  le_iSup₂_of_le target ht (le_iSup (fun O' : {O' // IsAdmissibleOracle k target O'} ↦
    expectedQueryCount μ L O'.1) ⟨O, hO⟩)

theorem worstCaseExpectedQueries_const {n : ℕ} (H : Set (Equiv.Perm (Fin n))) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L₀ : DetLearner n) :
    worstCaseExpectedQueries H k μ (fun _ ↦ L₀) = worstCaseDetQueries H k L₀ := by
  simp [worstCaseExpectedQueries, worstCaseDetQueries]

theorem worstCaseDetQueries_le_iff {n : ℕ} {H : Set (Equiv.Perm (Fin n))} {k : ℕ}
    {L₀ : DetLearner n} {B : ℝ≥0∞} :
    worstCaseDetQueries H k L₀ ≤ B ↔
      ∀ target ∈ H, ∀ O : CounterexampleOracle n, IsAdmissibleOracle k target O →
        queryCount L₀ O ≤ B := by
  simp only [worstCaseDetQueries, iSup_le_iff, Subtype.forall]

/-! ### Geometric and polynomial ranking classes -/

/-- A ranking `π : Equiv.Perm (Fin n)` is induced by direction `w ∈ ℝ^d` under item vectors
`v : Fin n → EuclideanSpace ℝ (Fin d)` if `i ≺_π j ↔ ⟪v i, w⟫_ℝ < ⟪v j, w⟫_ℝ` for all `i, j`. -/
def IsDirectionInduced {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, Precedes π i j ↔ ⟪v i, w⟫ < ⟪v j, w⟫

theorem isDirectionInduced_def {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (π : Equiv.Perm (Fin n)) :
    IsDirectionInduced v w π ↔ ∀ i j : Fin n, Precedes π i j ↔ ⟪v i, w⟫ < ⟪v j, w⟫ := by rfl

/-- A set `H` of rankings over `Fin n` is `d`-dimensional geometric if there exist item vectors
`v₁, ..., vₙ ∈ ℝ^d` such that every `π ∈ H` is induced by some direction `w ∈ ℝ^d`. -/
def IsGeometricRankingClass {n : ℕ} (d : ℕ) (H : Set (Equiv.Perm (Fin n))) : Prop :=
  ∃ v : Fin n → EuclideanSpace ℝ (Fin d), ∀ π ∈ H,
    ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π

theorem isGeometricRankingClass_def {n : ℕ} (d : ℕ) (H : Set (Equiv.Perm (Fin n))) :
    IsGeometricRankingClass d H ↔
      ∃ v : Fin n → EuclideanSpace ℝ (Fin d), ∀ π ∈ H,
        ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π := by rfl

/-- A ranking `π : Equiv.Perm (Fin n)` is induced by a real polynomial `p ∈ ℝ[X]` on the points
`1, ..., n` (`x_i = (i : ℝ) + 1`) if `i ≺_π j ↔ p(x_i) < p(x_j)` for all `i, j : Fin n` (which in
particular forces `p(1), ..., p(n)` to be pairwise distinct). -/
def IsPolynomialInduced {n : ℕ} (p : ℝ[X]) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, Precedes π i j ↔ p.eval ((i : ℝ) + 1) < p.eval ((j : ℝ) + 1)

theorem isPolynomialInduced_def {n : ℕ} (p : ℝ[X]) (π : Equiv.Perm (Fin n)) :
    IsPolynomialInduced p π ↔
      ∀ i j : Fin n, Precedes π i j ↔ p.eval ((i : ℝ) + 1) < p.eval ((j : ℝ) + 1) := by rfl

/-- The class `𝒫_{n,d}` of rankings over `Fin n` induced on `1, ..., n` by real polynomials of
degree at most `d` taking pairwise distinct values on `{1, ..., n}`. -/
def polynomialRankingClass (n d : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {π : Equiv.Perm (Fin n) | ∃ p : ℝ[X], p.natDegree ≤ d ∧ IsPolynomialInduced p π}

theorem mem_polynomialRankingClass_iff {n d : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ polynomialRankingClass n d ↔
      ∃ p : ℝ[X], p.natDegree ≤ d ∧ IsPolynomialInduced p π := by rfl

end Papers.arxiv_2608_21579
