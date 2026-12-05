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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Finite-Coalition Evaluators for the Four-Member Deterrence Example

Exact rational and scaled-integer evaluators (including the verified linear-time bucket scan)
for the four-member coalition example of Torgeir Aambø, *Collective deterrence as a classification
problem: Voting rules, deterrence credibility, and escalation risk* (`arXiv:2604.08482`,
Sections 4.3–4.5).

## Main declarations

- **Seven weight schemes** (`CoalitionScheme`, `schemeWeightsQ`, `schemeWeightsZ`,
  `sum_schemeWeightsQ`): `unbiased`, `dictator`, `veto`, `technology`, `frontline`, `geographical`,
  and `twoBloc` on `Fin 4`, each summing to `4`.
- **Fourteen probability environments** (`table1PQZ`, `table1PQ`, `table1PUnit`, `table1QUnit`):
  the 14 `(p, q)` pairs in `Fin 14 → (Fin 4 → ℚ) × (Fin 4 → ℚ)` and `unitInterval`.
- **Exact rational evaluators** (`retaliationProbQ`, `weightedScoreAucQ`, `youdenJQ`,
  `youdenJMaxQ`, `openGridTrapz41Q`): subset-sum retaliation probability, tie-adjusted Mann–Whitney
  AUC, Youden's `J` statistic and its global supremum, and the 41-point open-grid trapezoidal AUC
  on `[0, 4]` without `(0, 0)`.
- **Fast integer bucket evaluators & linear scan equivalence** (`scoreDist100`, `retaliationNum`,
  `aucNum`, `trapz41Num`, `youdenJMaxNum`, `fastStats`, `fastStats_eq`): `Fin 16` mask, `Fin 41`
  bucket, and `List ℕ` scan evaluators proved equal to the `Finset (Fin 4)` definitions for all
  valid tenths weights (`∑ i, wZ i ≤ 40`) and hundredths probabilities (`pZ i, qZ i ≤ 100`).

## Source correspondence

- `3-ROC.tex` (Section 4.3 `ssec:the-example`): `CoalitionScheme`, `schemeWeightsQ`,
  `schemeWeightsZ`, `sum_schemeWeightsQ`.
- `3-ROC.tex` (Section 4.4 `table:p-q-vectors`): `table1PQZ`, `table1PZ`, `table1QZ`, `table1PQ`,
  `table1PUnit`, `table1QUnit`.
- `3-ROC.tex` (Sections 4.3–4.5 `ssec:the-example`, `table:AUC-statistics`, `table:J-statistics`):
  exact discrete evaluators `retaliationProbQ`, `weightedScoreAucQ`, `youdenJQ`, `youdenJMaxQ`,
  `openGridTrapz41Q`, and verified fast evaluator `fastStats`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2604_08482/FourMemberComputations.lean`
for the verified numerical discrepancies relative to `3-ROC.tex`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_08482

/-! ### Seven four-member coalition weight schemes -/

section WeightSchemes

/-- Unbiased (majority-rule) weight vector in tenths: `[10, 10, 10, 10]`. -/
def unbiasedWeightsZ : Fin 4 → ℕ := ![10, 10, 10, 10]
/-- Dictator weight vector in tenths: `[40, 0, 0, 0]`. -/
def dictatorWeightsZ : Fin 4 → ℕ := ![40, 0, 0, 0]
/-- Veto weight vector in tenths: `[25, 5, 5, 5]`. -/
def vetoWeightsZ : Fin 4 → ℕ := ![25, 5, 5, 5]
/-- Technology weight vector in tenths: `[12, 11, 9, 8]`. -/
def technologyWeightsZ : Fin 4 → ℕ := ![12, 11, 9, 8]
/-- Frontline weight vector in tenths: `[16, 8, 8, 8]`. -/
def frontlineWeightsZ : Fin 4 → ℕ := ![16, 8, 8, 8]
/-- Geographical weight vector in tenths: `[16, 12, 8, 4]`. -/
def geographicalWeightsZ : Fin 4 → ℕ := ![16, 12, 8, 4]
/-- Two-bloc weight vector in tenths: `[13, 13, 7, 7]`. -/
def twoBlocWeightsZ : Fin 4 → ℕ := ![13, 13, 7, 7]

/-- Unbiased (majority-rule) rational weight vector `[1, 1, 1, 1]`. -/
def unbiasedWeightsQ : Fin 4 → ℚ := ![1, 1, 1, 1]
/-- Dictator rational weight vector `[4, 0, 0, 0]`. -/
def dictatorWeightsQ : Fin 4 → ℚ := ![4, 0, 0, 0]
/-- Veto rational weight vector `[5/2, 1/2, 1/2, 1/2]`. -/
def vetoWeightsQ : Fin 4 → ℚ := ![5 / 2, 1 / 2, 1 / 2, 1 / 2]
/-- Technology rational weight vector `[6/5, 11/10, 9/10, 4/5]`. -/
def technologyWeightsQ : Fin 4 → ℚ := ![6 / 5, 11 / 10, 9 / 10, 4 / 5]
/-- Frontline rational weight vector `[8/5, 4/5, 4/5, 4/5]`. -/
def frontlineWeightsQ : Fin 4 → ℚ := ![8 / 5, 4 / 5, 4 / 5, 4 / 5]
/-- Geographical rational weight vector `[8/5, 6/5, 4/5, 2/5]`. -/
def geographicalWeightsQ : Fin 4 → ℚ := ![8 / 5, 6 / 5, 4 / 5, 2 / 5]
/-- Two-bloc rational weight vector `[13/10, 13/10, 7/10, 7/10]`. -/
def twoBlocWeightsQ : Fin 4 → ℚ := ![13 / 10, 13 / 10, 7 / 10, 7 / 10]

/-- The seven voting weight schemes analyzed for the four-member coalition. -/
inductive CoalitionScheme : Type
  | unbiased | dictator | veto | technology | frontline | geographical | twoBloc
  deriving DecidableEq, Repr

/-- Finite enumeration of the seven `CoalitionScheme` constructors. -/
instance : Fintype CoalitionScheme where
  elems := {.unbiased, .dictator, .veto, .technology, .frontline, .geographical, .twoBloc}
  complete s := by cases s <;> decide

/-- Integer weight vector in tenths associated to each `CoalitionScheme`. -/
def schemeWeightsZ : CoalitionScheme → Fin 4 → ℕ
  | .unbiased => unbiasedWeightsZ | .dictator => dictatorWeightsZ
  | .veto => vetoWeightsZ | .technology => technologyWeightsZ
  | .frontline => frontlineWeightsZ | .geographical => geographicalWeightsZ
  | .twoBloc => twoBlocWeightsZ

/-- Rational weight vector associated to each `CoalitionScheme`. -/
def schemeWeightsQ : CoalitionScheme → Fin 4 → ℚ
  | .unbiased => unbiasedWeightsQ | .dictator => dictatorWeightsQ
  | .veto => vetoWeightsQ | .technology => technologyWeightsQ
  | .frontline => frontlineWeightsQ | .geographical => geographicalWeightsQ
  | .twoBloc => twoBlocWeightsQ

/-- Every scheme's rational weights equal its integer tenth-weights divided by `10`. -/
theorem schemeWeightsQ_eq_div_ten (s : CoalitionScheme) (i : Fin 4) :
    schemeWeightsQ s i = (schemeWeightsZ s i : ℚ) / 10 := by
  cases s <;> fin_cases i <;>
    simp [schemeWeightsQ, schemeWeightsZ, unbiasedWeightsQ, unbiasedWeightsZ,
      dictatorWeightsQ, dictatorWeightsZ, vetoWeightsQ, vetoWeightsZ,
      technologyWeightsQ, technologyWeightsZ, frontlineWeightsQ, frontlineWeightsZ,
      geographicalWeightsQ, geographicalWeightsZ, twoBlocWeightsQ, twoBlocWeightsZ] <;>
    norm_num

/-- Every scheme's tenth-scaled integer weights sum to `40`. -/
theorem sum_schemeWeightsZ (s : CoalitionScheme) : ∑ i : Fin 4, schemeWeightsZ s i = 40 := by
  cases s <;> decide

/-- Every scheme's rational weights sum to `4`. -/
theorem sum_schemeWeightsQ (s : CoalitionScheme) : ∑ i : Fin 4, schemeWeightsQ s i = 4 := by
  have hsum : (∑ i : Fin 4, schemeWeightsQ s i) =
      (∑ i : Fin 4, (schemeWeightsZ s i : ℚ)) / 10 := by
    simp_rw [schemeWeightsQ_eq_div_ten, ← Finset.sum_div]
  rw [hsum]
  have hz : ∑ i : Fin 4, schemeWeightsZ s i = 40 := sum_schemeWeightsZ s
  have hq : (∑ i : Fin 4, (schemeWeightsZ s i : ℚ)) = 40 := by exact_mod_cast hz
  rw [hq]; norm_num

/-- Every scheme's rational weights are nonnegative. -/
theorem schemeWeightsQ_nonneg (s : CoalitionScheme) (i : Fin 4) : 0 ≤ schemeWeightsQ s i := by
  rw [schemeWeightsQ_eq_div_ten]; positivity

end WeightSchemes

/-! ### Fourteen probability-vector environments -/

section ProbabilityTable

/-- The 14 `(p, q)` probability-vector pairs scaled in hundredths (`0..100`). -/
def table1PQZ : Fin 14 → (Fin 4 → ℕ) × (Fin 4 → ℕ)
  | 0 => (![85, 85, 85, 85], ![5, 5, 5, 5]) | 1 => (![75, 75, 75, 75], ![10, 10, 10, 10])
  | 2 => (![60, 60, 60, 60], ![20, 20, 20, 20]) | 3 => (![90, 80, 70, 60], ![5, 10, 15, 20])
  | 4 => (![85, 70, 55, 40], ![5, 10, 20, 30]) | 5 => (![60, 65, 70, 75], ![25, 20, 15, 10])
  | 6 => (![55, 65, 75, 85], ![35, 25, 15, 5]) | 7 => (![50, 60, 75, 90], ![40, 30, 15, 5])
  | 8 => (![55, 55, 55, 55], ![45, 45, 45, 45]) | 9 => (![85, 55, 80, 50], ![5, 25, 10, 30])
  | 10 => (![90, 88, 60, 50], ![5, 6, 25, 30]) | 11 => (![72, 58, 81, 63], ![11, 22, 7, 19])
  | 12 => (![78, 82, 79, 40], ![12, 10, 11, 35]) | 13 => (![88, 55, 70, 83], ![6, 28, 18, 10])

/-- Hundredths-scaled aggressive-type voting probabilities `pZ` for environment `k`. -/
def table1PZ (k : Fin 14) : Fin 4 → ℕ := (table1PQZ k).1
/-- Hundredths-scaled benign-type false-alarm probabilities `qZ` for environment `k`. -/
def table1QZ (k : Fin 14) : Fin 4 → ℕ := (table1PQZ k).2
/-- Rational `(p, q)` probability-vector pairs for the 14 environments. -/
def table1PQ (k : Fin 14) : (Fin 4 → ℚ) × (Fin 4 → ℚ) :=
  (fun i ↦ (table1PZ k i : ℚ) / 100, fun i ↦ (table1QZ k i : ℚ) / 100)

/-- Unfolding formula for `table1PQ`. -/
theorem table1PQ_def (k : Fin 14) :
    table1PQ k = (fun i ↦ (table1PZ k i : ℚ) / 100, fun i ↦ (table1QZ k i : ℚ) / 100) := rfl

/-- Every hundredths entry of `table1PZ` is at most `100`. -/
theorem table1PZ_le_100 : ∀ k : Fin 14, ∀ i : Fin 4, table1PZ k i ≤ 100 := by decide
/-- Every hundredths entry of `table1QZ` is at most `100`. -/
theorem table1QZ_le_100 : ∀ k : Fin 14, ∀ i : Fin 4, table1QZ k i ≤ 100 := by decide
/-- Unfolding of the first component of `table1PQ`. -/
theorem table1PQ_fst_apply (k : Fin 14) (i : Fin 4) :
    (table1PQ k).1 i = (table1PZ k i : ℚ) / 100 := rfl
/-- Unfolding of the second component of `table1PQ`. -/
theorem table1PQ_snd_apply (k : Fin 14) (i : Fin 4) :
    (table1PQ k).2 i = (table1QZ k i : ℚ) / 100 := rfl

/-- Aggressive-type voting probability vectors in `unitInterval` across all 14 environments. -/
noncomputable def table1PUnit (k : Fin 14) (i : Fin 4) : unitInterval :=
  ⟨((table1PQ k).1 i : ℝ), by
    have hle : table1PZ k i ≤ 100 := table1PZ_le_100 k i
    rw [table1PQ_fst_apply]; push_cast
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hle) (by norm_num)⟩⟩

/-- Benign-type false-alarm probability vectors in `unitInterval` across all 14 environments. -/
noncomputable def table1QUnit (k : Fin 14) (i : Fin 4) : unitInterval :=
  ⟨((table1PQ k).2 i : ℝ), by
    have hle : table1QZ k i ≤ 100 := table1QZ_le_100 k i
    rw [table1PQ_snd_apply]; push_cast
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hle) (by norm_num)⟩⟩

/-- Real coercion of `table1PUnit` equals the rational probability cast to `ℝ`. -/
@[simp] theorem coe_table1PUnit (k : Fin 14) (i : Fin 4) :
    (table1PUnit k i : ℝ) = ((table1PQ k).1 i : ℝ) := rfl
/-- Real coercion of `table1QUnit` equals the rational probability cast to `ℝ`. -/
@[simp] theorem coe_table1QUnit (k : Fin 14) (i : Fin 4) :
    (table1QUnit k i : ℝ) = ((table1PQ k).2 i : ℝ) := rfl

end ProbabilityTable

/-! ### Rational finite-coalition evaluators -/

section RationalEvaluators

/-- Independent Bernoulli product probability of coalition vote set `S : Finset (Fin 4)` under
probability vector `pQ`. -/
def voteSetProbQ (pQ : Fin 4 → ℚ) (S : Finset (Fin 4)) : ℚ :=
  (∏ i ∈ S, pQ i) * (∏ i ∈ Sᶜ, (1 - pQ i))

/-- Unfolding formula for `voteSetProbQ`. -/
theorem voteSetProbQ_def (pQ : Fin 4 → ℚ) (S : Finset (Fin 4)) :
    voteSetProbQ pQ S = (∏ i ∈ S, pQ i) * (∏ i ∈ Sᶜ, (1 - pQ i)) := rfl

/-- Sum of `voteSetProbQ` over all `16` coalition vote sets equals `1`. -/
theorem sum_voteSetProbQ (pQ : Fin 4 → ℚ) :
    ∑ S : Finset (Fin 4), voteSetProbQ pQ S = 1 := by
  have hprod : (∏ i : Fin 4, (pQ i + (1 - pQ i))) =
      ∑ S : Finset (Fin 4), voteSetProbQ pQ S := by rw [Fintype.prod_add]; rfl
  rw [← hprod]; simp

/-- Weighted vote sum `∑ i ∈ S, wQ i` of coalition vote set `S`. -/
def coalitionScoreQ (wQ : Fin 4 → ℚ) (S : Finset (Fin 4)) : ℚ := ∑ i ∈ S, wQ i
/-- Unfolding formula for `coalitionScoreQ`. -/
theorem coalitionScoreQ_def (wQ : Fin 4 → ℚ) (S : Finset (Fin 4)) :
    coalitionScoreQ wQ S = ∑ i ∈ S, wQ i := rfl

/-- Probability that the weighted coalition vote sum meets or exceeds threshold `tau`. -/
def retaliationProbQ (wQ pQ : Fin 4 → ℚ) (tau : ℚ) : ℚ :=
  ∑ S : Finset (Fin 4) with tau ≤ coalitionScoreQ wQ S, voteSetProbQ pQ S
/-- Unfolding formula for `retaliationProbQ`. -/
theorem retaliationProbQ_def (wQ pQ : Fin 4 → ℚ) (tau : ℚ) :
    retaliationProbQ wQ pQ tau =
      ∑ S : Finset (Fin 4) with tau ≤ coalitionScoreQ wQ S, voteSetProbQ pQ S := rfl

/-- Tie-adjusted pairwise ROC kernel over `ℚ`. -/
def rocKernelQ (x y : ℚ) : ℚ := if y < x then 1 else if y = x then 1 / 2 else 0

/-- Unfolding formula for `rocKernelQ`. -/
theorem rocKernelQ_def (x y : ℚ) :
    rocKernelQ x y = if y < x then 1 else if y = x then 1 / 2 else 0 := rfl

/-- Exact tie-adjusted Mann–Whitney AUC of the weighted coalition score under `pQ` vs `qQ`. -/
def weightedScoreAucQ (wQ pQ qQ : Fin 4 → ℚ) : ℚ :=
  ∑ S₁ : Finset (Fin 4), ∑ S₀ : Finset (Fin 4),
    voteSetProbQ pQ S₁ * voteSetProbQ qQ S₀ *
      rocKernelQ (coalitionScoreQ wQ S₁) (coalitionScoreQ wQ S₀)

/-- Unfolding formula for `weightedScoreAucQ`. -/
theorem weightedScoreAucQ_def (wQ pQ qQ : Fin 4 → ℚ) :
    weightedScoreAucQ wQ pQ qQ =
      ∑ S₁ : Finset (Fin 4), ∑ S₀ : Finset (Fin 4),
        voteSetProbQ pQ S₁ * voteSetProbQ qQ S₀ *
          rocKernelQ (coalitionScoreQ wQ S₁) (coalitionScoreQ wQ S₀) := rfl

/-- Youden's `J` statistic `R(tau) - F(tau)` at threshold `tau`. -/
def youdenJQ (wQ pQ qQ : Fin 4 → ℚ) (tau : ℚ) : ℚ :=
  retaliationProbQ wQ pQ tau - retaliationProbQ wQ qQ tau
/-- Unfolding formula for `youdenJQ`. -/
theorem youdenJQ_def (wQ pQ qQ : Fin 4 → ℚ) (tau : ℚ) :
    youdenJQ wQ pQ qQ tau = retaliationProbQ wQ pQ tau - retaliationProbQ wQ qQ tau := rfl

/-- Global supremum of Youden's `J` statistic across all thresholds `tau : ℚ`. -/
def youdenJMaxQ (wQ pQ qQ : Fin 4 → ℚ) : ℚ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty
    (fun S : Finset (Fin 4) ↦ youdenJQ wQ pQ qQ (coalitionScoreQ wQ S)))
/-- Unfolding formula for `youdenJMaxQ`. -/
theorem youdenJMaxQ_def (wQ pQ qQ : Fin 4 → ℚ) :
    youdenJMaxQ wQ pQ qQ = max 0 (Finset.univ.sup' Finset.univ_nonempty
      (fun S : Finset (Fin 4) ↦ youdenJQ wQ pQ qQ (coalitionScoreQ wQ S))) := rfl

/-- Every threshold `tau : ℚ` has `youdenJQ wQ pQ qQ tau ≤ youdenJMaxQ wQ pQ qQ`. -/
theorem youdenJQ_le_youdenJMaxQ (wQ pQ qQ : Fin 4 → ℚ) (tau : ℚ) :
    youdenJQ wQ pQ qQ tau ≤ youdenJMaxQ wQ pQ qQ := by
  let A : Finset (Finset (Fin 4)) := Finset.univ.filter fun S ↦ tau ≤ coalitionScoreQ wQ S
  by_cases hA : A.Nonempty
  · let vals : Finset ℚ := A.image (coalitionScoreQ wQ)
    have hvals : vals.Nonempty := hA.image _
    obtain ⟨S₀, hS₀A, hS₀m⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals)
    have hmem : ∀ S : Finset (Fin 4),
        (tau ≤ coalitionScoreQ wQ S) ↔ (coalitionScoreQ wQ S₀ ≤ coalitionScoreQ wQ S) := by
      intro S; constructor
      · intro htau
        have hmem_vals : coalitionScoreQ wQ S ∈ vals :=
          Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htau⟩, rfl⟩
        rw [hS₀m]; exact vals.min'_le _ hmem_vals
      · intro hle; exact le_trans (Finset.mem_filter.mp hS₀A).2 hle
    have hJ : youdenJQ wQ pQ qQ tau = youdenJQ wQ pQ qQ (coalitionScoreQ wQ S₀) := by
      simp only [youdenJQ_def, retaliationProbQ_def]
      congr 1 <;> exact Finset.sum_congr (by ext S; simp [hmem S]) (fun _ _ ↦ rfl)
    rw [hJ, youdenJMaxQ_def]
    exact le_max_of_le_right
      (Finset.le_sup' (fun S ↦ youdenJQ wQ pQ qQ (coalitionScoreQ wQ S)) (Finset.mem_univ S₀))
  · have hfilt : (Finset.univ.filter fun S : Finset (Fin 4) ↦ tau ≤ coalitionScoreQ wQ S) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hA
    have hJ0 : youdenJQ wQ pQ qQ tau = 0 := by simp [youdenJQ_def, retaliationProbQ_def, hfilt]
    rw [hJ0, youdenJMaxQ_def]; exact le_max_left _ _

/-- Trapezoidal ROC area on the 41-point threshold grid `k / 10` (`k = 0, …, 40`) on `[0, 4]`
without appending `(0, 0)`. -/
def openGridTrapz41Q (wQ pQ qQ : Fin 4 → ℚ) : ℚ :=
  ∑ k : Fin 40, (1 / 2 : ℚ) *
    (retaliationProbQ wQ pQ ((k.castSucc : ℕ) / 10 : ℚ) +
      retaliationProbQ wQ pQ ((k.succ : ℕ) / 10 : ℚ)) *
    (retaliationProbQ wQ qQ ((k.castSucc : ℕ) / 10 : ℚ) -
      retaliationProbQ wQ qQ ((k.succ : ℕ) / 10 : ℚ))

/-- Unfolding formula for `openGridTrapz41Q`. -/
theorem openGridTrapz41Q_def (wQ pQ qQ : Fin 4 → ℚ) :
    openGridTrapz41Q wQ pQ qQ = ∑ k : Fin 40, (1 / 2 : ℚ) *
      (retaliationProbQ wQ pQ ((k.castSucc : ℕ) / 10 : ℚ) +
        retaliationProbQ wQ pQ ((k.succ : ℕ) / 10 : ℚ)) *
      (retaliationProbQ wQ qQ ((k.castSucc : ℕ) / 10 : ℚ) -
        retaliationProbQ wQ qQ ((k.succ : ℕ) / 10 : ℚ)) := rfl

end RationalEvaluators

/-! ### Fast `Fin 16` mask and `Fin 41` integer evaluators -/

section FastEvaluators

/-- Decode a 4-bit mask `m : Fin 16` into a subset of `Fin 4`. -/
def maskToFinset (m : Fin 16) : Finset (Fin 4) :=
  Finset.univ.filter fun i : Fin 4 ↦ m.val.testBit i.val

/-- Encode a subset `S : Finset (Fin 4)` into a 4-bit mask in `Fin 16`. -/
def finsetToMask (S : Finset (Fin 4)) : Fin 16 :=
  ⟨∑ i ∈ S, 2 ^ i.val, by
    have hsub : ∑ i ∈ S, 2 ^ i.val ≤ ∑ i : Fin 4, 2 ^ i.val :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have h15 : ∑ i : Fin 4, 2 ^ i.val = 15 := by decide
    omega⟩

/-- Encoding a decoded 4-bit mask recovers the original `Fin 16` mask. -/
theorem finsetToMask_maskToFinset : ∀ m : Fin 16, finsetToMask (maskToFinset m) = m := by decide

/-- Decoding an encoded `Finset (Fin 4)` recovers the original subset. -/
theorem maskToFinset_finsetToMask :
    ∀ S : Finset (Fin 4), maskToFinset (finsetToMask S) = S := by decide

/-- Equivalence between `Fin 16` bitmasks and `Finset (Fin 4)`. -/
def maskEquivFinset : Fin 16 ≃ Finset (Fin 4) where
  toFun := maskToFinset
  invFun := finsetToMask
  left_inv := finsetToMask_maskToFinset
  right_inv := maskToFinset_finsetToMask

/-- Integer vote-set likelihood numerator scaled by `100 ^ 4`. -/
def voteMaskNum (pZ : Fin 4 → ℕ) (m : Fin 16) : ℕ :=
  ∏ i : Fin 4, if m.val.testBit i.val then pZ i else 100 - pZ i

/-- Unfolding formula for `voteMaskNum`. -/
theorem voteMaskNum_def (pZ : Fin 4 → ℕ) (m : Fin 16) :
    voteMaskNum pZ m = ∏ i : Fin 4, if m.val.testBit i.val then pZ i else 100 - pZ i := rfl

/-- Integer weighted score of mask `m : Fin 16` in tenths. -/
def scoreMaskZ (wZ : Fin 4 → ℕ) (m : Fin 16) : ℕ :=
  ∑ i : Fin 4, if m.val.testBit i.val then wZ i else 0

/-- Unfolding formula for `scoreMaskZ`. -/
theorem scoreMaskZ_def (wZ : Fin 4 → ℕ) (m : Fin 16) :
    scoreMaskZ wZ m = ∑ i : Fin 4, if m.val.testBit i.val then wZ i else 0 := rfl

private lemma scoreMaskZ_le_sum (wZ : Fin 4 → ℕ) (m : Fin 16) :
    scoreMaskZ wZ m ≤ ∑ i : Fin 4, wZ i := by
  unfold scoreMaskZ
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs <;> omega

private lemma coalitionScoreQ_maskToFinset (wZ : Fin 4 → ℕ) (m : Fin 16) :
    coalitionScoreQ (fun i ↦ (wZ i : ℚ) / 10) (maskToFinset m) =
      (scoreMaskZ wZ m : ℚ) / 10 := by
  rw [coalitionScoreQ_def, maskToFinset, Finset.sum_filter]
  have hsum : (∑ x : Fin 4, if m.val.testBit x.val then (wZ x : ℚ) / 10 else 0) =
      ∑ x : Fin 4, ((if m.val.testBit x.val then (wZ x : ℚ) else 0) / 10) :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hsum, ← Finset.sum_div]; congr 1; unfold scoreMaskZ; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private lemma voteSetProbQ_maskToFinset {pZ : Fin 4 → ℕ} (hp : ∀ i, pZ i ≤ 100) (m : Fin 16) :
    voteSetProbQ (fun i ↦ (pZ i : ℚ) / 100) (maskToFinset m) =
      (voteMaskNum pZ m : ℚ) / 100 ^ 4 := by
  rw [voteSetProbQ_def]
  have hprod : (∏ i ∈ maskToFinset m, (pZ i : ℚ) / 100) *
      (∏ i ∈ (maskToFinset m)ᶜ, (1 - (pZ i : ℚ) / 100)) =
      ∏ i : Fin 4,
        (if m.val.testBit i.val then (pZ i : ℚ) / 100 else 1 - (pZ i : ℚ) / 100) := by
    rw [maskToFinset]
    have hcompl : (Finset.univ.filter (fun i : Fin 4 ↦ m.val.testBit i.val))ᶜ =
        Finset.univ.filter (fun i : Fin 4 ↦ ¬ m.val.testBit i.val) := by ext i; simp
    rw [hcompl, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin 4 ↦ m.val.testBit i.val)
      (fun i : Fin 4 ↦
        if m.val.testBit i.val then (pZ i : ℚ) / 100 else 1 - (pZ i : ℚ) / 100)]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [hprod]
  have hdiv : (voteMaskNum pZ m : ℚ) / 100 ^ 4 =
      ∏ i : Fin 4, ((if m.val.testBit i.val then pZ i else 100 - pZ i : ℕ) : ℚ) / 100 := by
    unfold voteMaskNum; push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  rw [hdiv]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hb : m.val.testBit i.val
  · simp [hb]
  · simp only [hb, ↓reduceIte, Bool.false_eq_true]; rw [Nat.cast_sub (hp i)]; push_cast; ring

/-- Integer score distribution at tenth-bucket `s : Fin 41`, scaled by `100 ^ 4`. -/
def scoreDist100 (wZ pZ : Fin 4 → ℕ) (s : Fin 41) : ℕ :=
  ∑ m : Fin 16, if scoreMaskZ wZ m = s.val then voteMaskNum pZ m else 0

/-- Strict upper tail sum of `scoreDist100` above bucket `s : Fin 41`. -/
def strictAboveNum (wZ pZ : Fin 4 → ℕ) (s : Fin 41) : ℕ :=
  ∑ t : Fin 41, if s < t then scoreDist100 wZ pZ t else 0

/-- Retaliation numerator at tenth-threshold `s : Fin 41`, scaled by `100 ^ 4`. -/
def retaliationNum (wZ pZ : Fin 4 → ℕ) (s : Fin 41) : ℕ :=
  ∑ t : Fin 41, if s ≤ t then scoreDist100 wZ pZ t else 0

/-- Integer Mann–Whitney AUC numerator over `Fin 41`, scaled by `2 * 100 ^ 8`. -/
def aucNum (wZ pZ qZ : Fin 4 → ℕ) : ℕ :=
  ∑ s : Fin 41, scoreDist100 wZ qZ s * (2 * strictAboveNum wZ pZ s + scoreDist100 wZ pZ s)

/-- Integer 41-point open-grid trapezoidal ROC numerator over `Fin 40`, scaled by `2 * 100 ^ 8`. -/
def trapz41Num (wZ pZ qZ : Fin 4 → ℕ) : ℕ :=
  ∑ k : Fin 40, scoreDist100 wZ qZ k.castSucc *
    (2 * strictAboveNum wZ pZ k.castSucc + scoreDist100 wZ pZ k.castSucc)

/-- Integer Youden's `J` maximum numerator over `Fin 41`, scaled by `100 ^ 4`. -/
def youdenJMaxNum (wZ pZ qZ : Fin 4 → ℕ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun s : Fin 41 ↦ (retaliationNum wZ pZ s : ℤ) - (retaliationNum wZ qZ s : ℤ))

private def scoreFin41 (wZ : Fin 4 → ℕ) (hw : ∑ i, wZ i ≤ 40) (m : Fin 16) : Fin 41 :=
  ⟨scoreMaskZ wZ m, Nat.lt_succ_of_le ((scoreMaskZ_le_sum wZ m).trans hw)⟩

private lemma sum_mask_fiberwise (wZ pZ : Fin 4 → ℕ) (hw : ∑ i, wZ i ≤ 40) (h : Fin 41 → ℕ) :
    ∑ m : Fin 16, voteMaskNum pZ m * h (scoreFin41 wZ hw m) =
      ∑ s : Fin 41, scoreDist100 wZ pZ s * h s := by
  have hL : ∀ s : Fin 41,
      (∑ m : Fin 16, if scoreFin41 wZ hw m = s then voteMaskNum pZ m * h (scoreFin41 wZ hw m)
        else 0) =
      scoreDist100 wZ pZ s * h s := by
    intro s; unfold scoreDist100; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : scoreFin41 wZ hw m = s
    · have hval : scoreMaskZ wZ m = s.val := congrArg Fin.val hm
      simp [hm, hval]
    · have hval : scoreMaskZ wZ m ≠ s.val := fun h' ↦ hm (Fin.ext h')
      simp [hm, hval]
  calc
    ∑ m : Fin 16, voteMaskNum pZ m * h (scoreFin41 wZ hw m)
        = ∑ m : Fin 16, ∑ s : Fin 41,
            if scoreFin41 wZ hw m = s then voteMaskNum pZ m * h (scoreFin41 wZ hw m) else 0 :=
      Finset.sum_congr rfl fun m _ ↦ by simp
    _ = ∑ s : Fin 41, ∑ m : Fin 16,
          if scoreFin41 wZ hw m = s then voteMaskNum pZ m * h (scoreFin41 wZ hw m) else 0 :=
      Finset.sum_comm
    _ = ∑ s : Fin 41, scoreDist100 wZ pZ s * h s := Finset.sum_congr rfl fun s _ ↦ hL s

private lemma sum_voteMaskNum {pZ : Fin 4 → ℕ} (hp : ∀ i, pZ i ≤ 100) :
    ∑ m : Fin 16, voteMaskNum pZ m = 100 ^ 4 := by
  have hq : ((∑ m : Fin 16, voteMaskNum pZ m : ℕ) : ℚ) / 100 ^ 4 = 1 := by
    push_cast; rw [Finset.sum_div]; simp_rw [← voteSetProbQ_maskToFinset hp]
    have hcomp : (∑ x : Fin 16, voteSetProbQ (fun i ↦ (pZ i : ℚ) / 100) (maskToFinset x)) =
        ∑ S : Finset (Fin 4), voteSetProbQ (fun i ↦ (pZ i : ℚ) / 100) S :=
      Equiv.sum_comp maskEquivFinset (fun S ↦ voteSetProbQ (fun i ↦ (pZ i : ℚ) / 100) S)
    rw [hcomp]; exact sum_voteSetProbQ _
  have hne : (100 ^ 4 : ℚ) ≠ 0 := by norm_num
  have hq' : ((∑ m : Fin 16, voteMaskNum pZ m : ℕ) : ℚ) = (100 ^ 4 : ℕ) := by
    rw [div_eq_one_iff_eq hne] at hq; exact_mod_cast hq
  exact_mod_cast hq'

private lemma sum_scoreDist100 (wZ pZ : Fin 4 → ℕ) (hw : ∑ i, wZ i ≤ 40)
    (hp : ∀ i, pZ i ≤ 100) :
    ∑ s : Fin 41, scoreDist100 wZ pZ s = 100 ^ 4 := by
  have h := sum_mask_fiberwise wZ pZ hw (fun _ ↦ 1)
  have h1 : (∑ m : Fin 16, voteMaskNum pZ m * 1) = 100 ^ 4 := by
    simpa only [mul_one] using sum_voteMaskNum hp
  simpa only [mul_one] using h.symm.trans h1

/-- `retaliationProbQ` at tenth threshold `(s.val : ℚ) / 10` equals `retaliationNum / 100^4`. -/
theorem retaliationProbQ_eq_retaliationNum {wZ pZ : Fin 4 → ℕ}
    (hw : ∑ i, wZ i ≤ 40) (hp : ∀ i, pZ i ≤ 100) (s : Fin 41) :
    retaliationProbQ (fun i ↦ (wZ i : ℚ) / 10) (fun i ↦ (pZ i : ℚ) / 100) ((s.val : ℚ) / 10) =
      (retaliationNum wZ pZ s : ℚ) / 100 ^ 4 := by
  rw [retaliationProbQ_def, Finset.sum_filter]
  rw [← Equiv.sum_comp maskEquivFinset
    (fun S ↦ if (s.val : ℚ) / 10 ≤ coalitionScoreQ (fun i ↦ (wZ i : ℚ) / 10) S then
      voteSetProbQ (fun i ↦ (pZ i : ℚ) / 100) S else 0)]
  simp only [maskEquivFinset, Equiv.coe_fn_mk, coalitionScoreQ_maskToFinset,
    voteSetProbQ_maskToFinset hp]
  have hle : ∀ m : Fin 16,
      ((s.val : ℚ) / 10 ≤ (scoreMaskZ wZ m : ℚ) / 10) ↔ s ≤ scoreFin41 wZ hw m := by
    intro m; rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10)]; exact_mod_cast Iff.rfl
  have hnat : ∑ m : Fin 16, (if s ≤ scoreFin41 wZ hw m then voteMaskNum pZ m else 0) =
      retaliationNum wZ pZ s := by
    have h := sum_mask_fiberwise wZ pZ hw (fun t ↦ if s ≤ t then 1 else 0)
    have h' : (∑ m : Fin 16, (if s ≤ scoreFin41 wZ hw m then voteMaskNum pZ m else 0)) =
        ∑ m : Fin 16, voteMaskNum pZ m * (if s ≤ scoreFin41 wZ hw m then 1 else 0) :=
      Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
    rw [h', h]; unfold retaliationNum
    exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
  rw [← hnat]; push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : s ≤ scoreFin41 wZ hw m
  · have hq : (s.val : ℚ) / 10 ≤ (scoreMaskZ wZ m : ℚ) / 10 := (hle m).mpr hm
    simp [hm, hq]
  · have hq : ¬ (s.val : ℚ) / 10 ≤ (scoreMaskZ wZ m : ℚ) / 10 := fun h ↦ hm ((hle m).mp h)
    simp [hm, hq]

/-- `weightedScoreAucQ` equals `aucNum / (2 * 100^8)` for all valid integer inputs. -/
theorem weightedScoreAucQ_eq_aucNum {wZ pZ qZ : Fin 4 → ℕ}
    (hw : ∑ i, wZ i ≤ 40) (hp : ∀ i, pZ i ≤ 100) (hq : ∀ i, qZ i ≤ 100) :
    weightedScoreAucQ (fun i ↦ (wZ i : ℚ) / 10) (fun i ↦ (pZ i : ℚ) / 100)
        (fun i ↦ (qZ i : ℚ) / 100) =
      (aucNum wZ pZ qZ : ℚ) / (2 * 100 ^ 8) := by
  rw [weightedScoreAucQ_def, ← Equiv.sum_comp maskEquivFinset]
  simp_rw [← Equiv.sum_comp maskEquivFinset]
  simp only [maskEquivFinset, Equiv.coe_fn_mk, coalitionScoreQ_maskToFinset,
    voteSetProbQ_maskToFinset hp, voteSetProbQ_maskToFinset hq]
  have hker : ∀ m₁ m₀ : Fin 16,
      rocKernelQ ((scoreMaskZ wZ m₁ : ℚ) / 10) ((scoreMaskZ wZ m₀ : ℚ) / 10) =
        ((if scoreFin41 wZ hw m₀ < scoreFin41 wZ hw m₁ then 2
          else if scoreFin41 wZ hw m₀ = scoreFin41 wZ hw m₁ then 1 else 0 : ℕ) : ℚ) / 2 := by
    intro m₁ m₀; unfold rocKernelQ
    have hlt : ((scoreMaskZ wZ m₀ : ℚ) / 10 < (scoreMaskZ wZ m₁ : ℚ) / 10) ↔
        scoreFin41 wZ hw m₀ < scoreFin41 wZ hw m₁ := by
      rw [div_lt_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10)]; exact_mod_cast Iff.rfl
    have heq : ((scoreMaskZ wZ m₀ : ℚ) / 10 = (scoreMaskZ wZ m₁ : ℚ) / 10) ↔
        scoreFin41 wZ hw m₀ = scoreFin41 wZ hw m₁ := by
      rw [div_left_inj₀ (by norm_num : (10 : ℚ) ≠ 0)]
      exact ⟨fun h ↦ Fin.ext (by exact_mod_cast h), fun h ↦ by exact_mod_cast congrArg Fin.val h⟩
    by_cases h1 : scoreFin41 wZ hw m₀ < scoreFin41 wZ hw m₁
    · have h1q : (scoreMaskZ wZ m₀ : ℚ) / 10 < (scoreMaskZ wZ m₁ : ℚ) / 10 := hlt.mpr h1
      rw [ite_eq_left h1q, ite_eq_left h1]; norm_num
    · have h1q : ¬ (scoreMaskZ wZ m₀ : ℚ) / 10 < (scoreMaskZ wZ m₁ : ℚ) / 10 :=
        fun h ↦ h1 (hlt.mp h)
      by_cases h2 : scoreFin41 wZ hw m₀ = scoreFin41 wZ hw m₁
      · have h2q : (scoreMaskZ wZ m₀ : ℚ) / 10 = (scoreMaskZ wZ m₁ : ℚ) / 10 := heq.mpr h2
        rw [ite_eq_right h1q, ite_eq_left h2q, ite_eq_right h1, ite_eq_left h2]; norm_num
      · have h2q : (scoreMaskZ wZ m₀ : ℚ) / 10 ≠ (scoreMaskZ wZ m₁ : ℚ) / 10 :=
          fun h ↦ h2 (heq.mp h)
        rw [ite_eq_right h1q, ite_eq_right h2q, ite_eq_right h1, ite_eq_right h2]; norm_num
  have h2d : ∑ m₁ : Fin 16, ∑ m₀ : Fin 16,
      voteMaskNum pZ m₁ * voteMaskNum qZ m₀ *
        (if scoreFin41 wZ hw m₀ < scoreFin41 wZ hw m₁ then 2
          else if scoreFin41 wZ hw m₀ = scoreFin41 wZ hw m₁ then 1 else 0) =
      aucNum wZ pZ qZ := by
    have hinner : ∀ m₁ : Fin 16, ∑ m₀ : Fin 16,
        voteMaskNum pZ m₁ * voteMaskNum qZ m₀ *
          (if scoreFin41 wZ hw m₀ < scoreFin41 wZ hw m₁ then 2
            else if scoreFin41 wZ hw m₀ = scoreFin41 wZ hw m₁ then 1 else 0) =
        ∑ s₀ : Fin 41, voteMaskNum pZ m₁ * scoreDist100 wZ qZ s₀ *
          (if s₀ < scoreFin41 wZ hw m₁ then 2
            else if s₀ = scoreFin41 wZ hw m₁ then 1 else 0) := by
      intro m₁
      have h := sum_mask_fiberwise wZ qZ hw (fun s₀ ↦ voteMaskNum pZ m₁ *
        (if s₀ < scoreFin41 wZ hw m₁ then 2 else if s₀ = scoreFin41 wZ hw m₁ then 1 else 0))
      calc
        _ = ∑ m₀ : Fin 16, voteMaskNum qZ m₀ * (voteMaskNum pZ m₁ *
              (if scoreFin41 wZ hw m₀ < scoreFin41 wZ hw m₁ then 2
                else if scoreFin41 wZ hw m₀ = scoreFin41 wZ hw m₁ then 1 else 0)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ s₀ : Fin 41, scoreDist100 wZ qZ s₀ * (voteMaskNum pZ m₁ *
              (if s₀ < scoreFin41 wZ hw m₁ then 2
                else if s₀ = scoreFin41 wZ hw m₁ then 1 else 0)) := h
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner]; rw [Finset.sum_comm]; unfold aucNum
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    have houter := sum_mask_fiberwise wZ pZ hw (fun s₁ ↦ scoreDist100 wZ qZ s₀ *
      (if s₀ < s₁ then 2 else if s₀ = s₁ then 1 else 0))
    have houter' : ∑ m₁ : Fin 16, voteMaskNum pZ m₁ * scoreDist100 wZ qZ s₀ *
        (if s₀ < scoreFin41 wZ hw m₁ then 2
          else if s₀ = scoreFin41 wZ hw m₁ then 1 else 0) =
        ∑ s₁ : Fin 41, scoreDist100 wZ qZ s₀ * scoreDist100 wZ pZ s₁ *
          (if s₀ < s₁ then 2 else if s₀ = s₁ then 1 else 0) := by
      calc
        _ = ∑ m₁ : Fin 16, voteMaskNum pZ m₁ * (scoreDist100 wZ qZ s₀ *
            (if s₀ < scoreFin41 wZ hw m₁ then 2
              else if s₀ = scoreFin41 wZ hw m₁ then 1 else 0)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [houter]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [houter']; unfold strictAboveNum
    have hself : scoreDist100 wZ qZ s₀ * scoreDist100 wZ pZ s₀ =
        ∑ s₁ : Fin 41,
          if s₀ = s₁ then scoreDist100 wZ qZ s₀ * scoreDist100 wZ pZ s₁ else 0 := by
      rw [Finset.sum_ite_eq Finset.univ s₀]; simp
    have hmul2 : scoreDist100 wZ qZ s₀ *
        (2 * ∑ t : Fin 41, if s₀ < t then scoreDist100 wZ pZ t else 0) =
        ∑ s₁ : Fin 41,
          scoreDist100 wZ qZ s₀ * (2 * if s₀ < s₁ then scoreDist100 wZ pZ s₁ else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [mul_add, hmul2, hself, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    by_cases hlt : s₀ < s₁
    · simp [hlt, ne_of_lt hlt]; ring
    · by_cases heq : s₀ = s₁
      · subst heq; simp
      · simp [hlt, heq]
  have hcast : ((aucNum wZ pZ qZ : ℕ) : ℚ) / (2 * 100 ^ 8) =
      ∑ m₁ : Fin 16, ∑ m₀ : Fin 16,
        ((voteMaskNum pZ m₁ : ℚ) / 100 ^ 4) * ((voteMaskNum qZ m₀ : ℚ) / 100 ^ 4) *
          (((if scoreFin41 wZ hw m₀ < scoreFin41 wZ hw m₁ then 2
            else if scoreFin41 wZ hw m₀ = scoreFin41 wZ hw m₁ then 1 else 0 : ℕ) : ℚ) / 2) := by
    rw [← h2d]; push_cast; simp_rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcast]
  exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₀ _ ↦ by rw [hker m₁ m₀]

private lemma retaliationNum_castSucc (wZ pZ : Fin 4 → ℕ) (k : Fin 40) :
    retaliationNum wZ pZ k.castSucc =
      strictAboveNum wZ pZ k.castSucc + scoreDist100 wZ pZ k.castSucc := by
  unfold retaliationNum strictAboveNum
  have hself : scoreDist100 wZ pZ k.castSucc =
      ∑ t : Fin 41, if t = k.castSucc then scoreDist100 wZ pZ t else 0 := by simp
  rw [hself, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hlt : k.castSucc < t
  · simp [hlt, le_of_lt hlt, ne_of_gt hlt]
  · by_cases heq : t = k.castSucc
    · subst heq; simp
    · have hnotle : ¬ k.castSucc ≤ t := fun hle ↦
        (lt_or_eq_of_le hle).elim hlt (fun h ↦ heq h.symm)
      simp [hlt, heq, hnotle]

private lemma retaliationNum_succ (wZ pZ : Fin 4 → ℕ) (k : Fin 40) :
    retaliationNum wZ pZ k.succ = strictAboveNum wZ pZ k.castSucc := by
  unfold retaliationNum strictAboveNum
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hiff : k.succ ≤ t ↔ k.castSucc < t := by
    change k.val + 1 ≤ t.val ↔ k.val < t.val; omega
  simp [hiff]

/-- `openGridTrapz41Q` equals `trapz41Num / (2 * 100^8)` for all valid integer inputs. -/
theorem openGridTrapz41Q_eq_trapz41Num {wZ pZ qZ : Fin 4 → ℕ}
    (hw : ∑ i, wZ i ≤ 40) (hp : ∀ i, pZ i ≤ 100) (hq : ∀ i, qZ i ≤ 100) :
    openGridTrapz41Q (fun i ↦ (wZ i : ℚ) / 10) (fun i ↦ (pZ i : ℚ) / 100)
        (fun i ↦ (qZ i : ℚ) / 100) =
      (trapz41Num wZ pZ qZ : ℚ) / (2 * 100 ^ 8) := by
  rw [openGridTrapz41Q_def]
  have hterm : ∀ k : Fin 40,
      (1 / 2 : ℚ) *
        (retaliationProbQ (fun i ↦ (wZ i : ℚ) / 10) (fun i ↦ (pZ i : ℚ) / 100)
            ((k.castSucc : ℕ) / 10 : ℚ) +
          retaliationProbQ (fun i ↦ (wZ i : ℚ) / 10) (fun i ↦ (pZ i : ℚ) / 100)
            ((k.succ : ℕ) / 10 : ℚ)) *
        (retaliationProbQ (fun i ↦ (wZ i : ℚ) / 10) (fun i ↦ (qZ i : ℚ) / 100)
            ((k.castSucc : ℕ) / 10 : ℚ) -
          retaliationProbQ (fun i ↦ (wZ i : ℚ) / 10) (fun i ↦ (qZ i : ℚ) / 100)
            ((k.succ : ℕ) / 10 : ℚ)) =
      ((scoreDist100 wZ qZ k.castSucc *
        (2 * strictAboveNum wZ pZ k.castSucc + scoreDist100 wZ pZ k.castSucc) : ℕ) : ℚ) /
          (2 * 100 ^ 8) := by
    intro k
    rw [retaliationProbQ_eq_retaliationNum hw hp k.castSucc,
      retaliationProbQ_eq_retaliationNum hw hp k.succ,
      retaliationProbQ_eq_retaliationNum hw hq k.castSucc,
      retaliationProbQ_eq_retaliationNum hw hq k.succ,
      retaliationNum_castSucc, retaliationNum_succ,
      retaliationNum_castSucc, retaliationNum_succ]
    push_cast; ring
  simp_rw [hterm, ← Finset.sum_div]
  unfold trapz41Num; push_cast; rfl

/-- `youdenJMaxQ` equals `youdenJMaxNum / 100^4` for all valid integer inputs. -/
theorem youdenJMaxQ_eq_youdenJMaxNum {wZ pZ qZ : Fin 4 → ℕ}
    (hw : ∑ i, wZ i ≤ 40) (hp : ∀ i, pZ i ≤ 100) (hq : ∀ i, qZ i ≤ 100) :
    youdenJMaxQ (fun i ↦ (wZ i : ℚ) / 10) (fun i ↦ (pZ i : ℚ) / 100)
        (fun i ↦ (qZ i : ℚ) / 100) =
      (youdenJMaxNum wZ pZ qZ : ℚ) / 100 ^ 4 := by
  let wQ := fun i ↦ (wZ i : ℚ) / 10
  let pQ := fun i ↦ (pZ i : ℚ) / 100
  let qQ := fun i ↦ (qZ i : ℚ) / 100
  have h0_ret : ∀ r : Fin 4 → ℚ, retaliationProbQ wQ r 0 = 1 := by
    intro r; rw [retaliationProbQ_def]
    have hall : ∀ S : Finset (Fin 4), 0 ≤ coalitionScoreQ wQ S := fun S ↦
      Finset.sum_nonneg fun i _ ↦ by dsimp [wQ]; positivity
    have hfilt : (Finset.univ.filter fun S : Finset (Fin 4) ↦ 0 ≤ coalitionScoreQ wQ S) =
        Finset.univ := by ext S; simp [hall S]
    rw [hfilt]; exact sum_voteSetProbQ r
  have h0_J : youdenJQ wQ pQ qQ (coalitionScoreQ wQ ∅) = 0 := by
    have hscore0 : coalitionScoreQ wQ ∅ = 0 := by simp [coalitionScoreQ]
    rw [hscore0, youdenJQ_def, h0_ret pQ, h0_ret qQ, sub_self]
  have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun S : Finset (Fin 4) ↦ youdenJQ wQ pQ qQ (coalitionScoreQ wQ S)) := by
    rw [← h0_J]
    exact Finset.le_sup' (fun S ↦ youdenJQ wQ pQ qQ (coalitionScoreQ wQ S))
      (Finset.mem_univ (∅ : Finset (Fin 4)))
  have hmax : youdenJMaxQ wQ pQ qQ = Finset.univ.sup' Finset.univ_nonempty
      (fun S : Finset (Fin 4) ↦ youdenJQ wQ pQ qQ (coalitionScoreQ wQ S)) := by
    rw [youdenJMaxQ_def, max_eq_right hnonneg]
  have hbridge : ∀ s : Fin 41,
      ((retaliationNum wZ pZ s : ℤ) - (retaliationNum wZ qZ s : ℤ) : ℚ) / 100 ^ 4 =
        youdenJQ wQ pQ qQ ((s.val : ℚ) / 10) := fun s ↦ by
    rw [youdenJQ_def, retaliationProbQ_eq_retaliationNum hw hp s,
      retaliationProbQ_eq_retaliationNum hw hq s]; push_cast; ring
  have hden : (0 : ℚ) ≤ 100 ^ 4 := by norm_num
  apply le_antisymm
  · rw [hmax]
    refine Finset.sup'_le _ _ fun S _ ↦ ?_
    let s : Fin 41 := scoreFin41 wZ hw (finsetToMask S)
    have hs : coalitionScoreQ wQ S = (s.val : ℚ) / 10 := by
      have hmask := coalitionScoreQ_maskToFinset wZ (finsetToMask S)
      rw [maskToFinset_finsetToMask] at hmask; exact hmask
    rw [hs, ← hbridge s]
    have hsup : (retaliationNum wZ pZ s : ℤ) - (retaliationNum wZ qZ s : ℤ) ≤
        youdenJMaxNum wZ pZ qZ :=
      Finset.le_sup'
        (fun t : Fin 41 ↦ (retaliationNum wZ pZ t : ℤ) - (retaliationNum wZ qZ t : ℤ))
        (Finset.mem_univ s)
    have hsupq : ((retaliationNum wZ pZ s : ℤ) - (retaliationNum wZ qZ s : ℤ) : ℚ) ≤
        (youdenJMaxNum wZ pZ qZ : ℚ) := by exact_mod_cast hsup
    exact div_le_div_of_nonneg_right hsupq hden
  · have hmono : Monotone (fun z : ℤ ↦ (z : ℚ) / 100 ^ 4) := fun _ _ hab ↦
      div_le_div_of_nonneg_right (by exact_mod_cast hab) hden
    let d : Fin 41 → ℤ := fun t ↦ (retaliationNum wZ pZ t : ℤ) - (retaliationNum wZ qZ t : ℤ)
    have hd : youdenJMaxNum wZ pZ qZ = Finset.univ.sup' Finset.univ_nonempty d := rfl
    have hsup_eq : (youdenJMaxNum wZ pZ qZ : ℚ) / 100 ^ 4 =
        Finset.univ.sup' Finset.univ_nonempty (fun s : Fin 41 ↦ (d s : ℚ) / 100 ^ 4) := by
      rw [hd]
      exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
        (fun z : ℤ ↦ (z : ℚ) / 100 ^ 4) (fun _ _ ↦ hmono.map_max)
    rw [hsup_eq]
    refine Finset.sup'_le _ _ fun s _ ↦ ?_
    have hle := youdenJQ_le_youdenJMaxQ wQ pQ qQ ((s.val : ℚ) / 10)
    have hb := hbridge s; push_cast at hb
    dsimp only [d]; push_cast; rw [hb]; exact hle

end FastEvaluators

/-! ### Linear-time `List ℕ` scan evaluator -/

section LinearScan

/-- Increment the `k`-th entry of a `List ℕ` by `v`. -/
def listAddAt : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => [] | x :: xs, 0, v => (x + v) :: xs | x :: xs, k + 1, v => x :: listAddAt xs k v

private def listGetD : List ℕ → ℕ → ℕ
  | [], _ => 0 | x :: _, 0 => x | _ :: xs, k + 1 => listGetD xs k

private lemma listAddAt_length (xs : List ℕ) (k v : ℕ) :
    (listAddAt xs k v).length = xs.length := by
  induction xs generalizing k with | nil => rfl | cons x xs ih => cases k <;> simp [listAddAt, ih]

private lemma listGetD_listAddAt (xs : List ℕ) (k v j : ℕ) (hj : j < xs.length) :
    listGetD (listAddAt xs k v) j = listGetD xs j + if j = k then v else 0 := by
  induction xs generalizing k j with
  | nil => simp at hj
  | cons x xs ih =>
    cases k with
    | zero => cases j <;> simp [listAddAt, listGetD]
    | succ k =>
      cases j with
      | zero => simp [listAddAt, listGetD]
      | succ j =>
        change listGetD (listAddAt xs k v) j = listGetD xs j + if j + 1 = k + 1 then v else 0
        rw [ih k j (Nat.lt_of_succ_lt_succ hj)]; simp

private lemma listGetD_replicate_zero (n j : ℕ) : listGetD (List.replicate n 0) j = 0 := by
  induction n generalizing j with
  | zero => simp [listGetD]
  | succ n ih => cases j <;> simp [List.replicate_succ, listGetD, ih]

/-- Auxiliary prefix accumulator building the 41-bucket distribution list across masks `0..n-1`. -/
def distListAux (wZ pZ : Fin 4 → ℕ) : ℕ → List ℕ
  | 0 => List.replicate 41 0
  | n + 1 =>
    let acc := distListAux wZ pZ n
    if h : n < 16 then listAddAt acc (scoreMaskZ wZ ⟨n, h⟩) (voteMaskNum pZ ⟨n, h⟩) else acc

/-- Base-case unfolding formula for `distListAux`. -/
theorem distListAux_zero (wZ pZ : Fin 4 → ℕ) :
    distListAux wZ pZ 0 = List.replicate 41 0 := rfl

/-- Unfolding formula for `distListAux` at `n + 1` with `n < 16`. -/
theorem distListAux_succ_of_lt (wZ pZ : Fin 4 → ℕ) {n : ℕ} (hn : n < 16) :
    distListAux wZ pZ (n + 1) =
      listAddAt (distListAux wZ pZ n) (scoreMaskZ wZ ⟨n, hn⟩) (voteMaskNum pZ ⟨n, hn⟩) := by
  change (if h : n < 16 then
    listAddAt (distListAux wZ pZ n) (scoreMaskZ wZ ⟨n, h⟩) (voteMaskNum pZ ⟨n, h⟩)
    else distListAux wZ pZ n) = _
  rw [dite_eq_left hn]

/-- Linear-time 41-bucket distribution list computed in 16 mask updates. -/
def distList (wZ pZ : Fin 4 → ℕ) : List ℕ := distListAux wZ pZ 16

/-- Unfolding formula for `distList`. -/
theorem distList_def (wZ pZ : Fin 4 → ℕ) : distList wZ pZ = distListAux wZ pZ 16 := rfl

private lemma distListAux_length (wZ pZ : Fin 4 → ℕ) (n : ℕ) :
    (distListAux wZ pZ n).length = 41 := by
  induction n with
  | zero => simp [distListAux]
  | succ n ih => unfold distListAux; split_ifs <;> simp [listAddAt_length, ih]

private lemma listGetD_distListAux (wZ pZ : Fin 4 → ℕ) (n j : ℕ) (hj : j < 41) :
    listGetD (distListAux wZ pZ n) j =
      ∑ m : Fin 16, if m.val < n ∧ scoreMaskZ wZ m = j then voteMaskNum pZ m else 0 := by
  induction n with
  | zero => unfold distListAux; rw [listGetD_replicate_zero]; simp
  | succ n ih =>
    unfold distListAux
    split_ifs with hn
    · have hlen : j < (distListAux wZ pZ n).length := by rw [distListAux_length]; exact hj
      rw [listGetD_listAddAt _ _ _ _ hlen, ih]
      have hsingle : (if j = scoreMaskZ wZ ⟨n, hn⟩ then voteMaskNum pZ ⟨n, hn⟩ else 0) =
          ∑ m : Fin 16, if m = ⟨n, hn⟩ ∧ scoreMaskZ wZ m = j then voteMaskNum pZ m else 0 := by
        have hstep : (∑ m : Fin 16,
            if m = ⟨n, hn⟩ ∧ scoreMaskZ wZ m = j then voteMaskNum pZ m else 0) =
            ∑ m : Fin 16, if m = ⟨n, hn⟩ then
              (if scoreMaskZ wZ m = j then voteMaskNum pZ m else 0) else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases h1 : m = ⟨n, hn⟩ <;> by_cases h2 : scoreMaskZ wZ m = j <;> simp [h1, h2]
        rw [hstep]; simp [eq_comm]
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hlt : m.val < n
      · have hne : m ≠ ⟨n, hn⟩ := fun h ↦ by subst h; exact lt_irrefl _ hlt
        simp [hlt, hne, Nat.lt_succ_of_lt hlt]
      · by_cases heq : m = ⟨n, hn⟩
        · subst heq; simp
        · have hne_val : m.val ≠ n := fun hv ↦ heq (Fin.ext hv)
          have hnot : ¬ m.val < n + 1 := fun hlt' ↦ hne_val (by omega)
          simp [hlt, heq, hnot]
    · rw [ih]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : m.val < 16 := m.isLt
      have hiff : m.val < n + 1 ↔ m.val < n := by omega
      simp [hiff]

private lemma listGetElem_eq_listGetD (xs : List ℕ) (k : ℕ) (hk : k < xs.length) :
    xs[k] = listGetD xs k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih => cases k with | zero => rfl | succ k => exact ih k (Nat.lt_of_succ_lt_succ hk)

private lemma distList_eq_map (wZ pZ : Fin 4 → ℕ) :
    distList wZ pZ = (List.range 41).map
      (fun s ↦ if h : s < 41 then scoreDist100 wZ pZ ⟨s, h⟩ else 0) := by
  apply List.ext_getElem
  · rw [distList, distListAux_length, List.length_map, List.length_range]
  · intro i hi₁ hi₂
    have hi : i < 41 := by simpa using hi₂
    rw [listGetElem_eq_listGetD _ i hi₁]; unfold distList
    rw [listGetD_distListAux wZ pZ 16 i hi]
    simp only [List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
    unfold scoreDist100
    exact Finset.sum_congr rfl fun m _ ↦ by simp [m.isLt]

private lemma sum_drop_map_range (f : ℕ → ℕ) (n k : ℕ) :
    (((List.range n).map f).drop k).sum = ∑ t ∈ Finset.range n, if k ≤ t then f t else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Finset.sum_range_succ, ← ih]
    rcases le_or_gt k n with hkn | hnk
    · have hlen : k ≤ ((List.range n).map f).length := by simpa using hkn
      rw [List.drop_append_of_le_length hlen, List.sum_append, List.map_singleton,
        List.sum_singleton]
      simp [hkn]
    · have hlen : ((List.range n).map f ++ [n].map f).length ≤ k := by simp; omega
      have hnil : ((List.range n).map f).drop k = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [List.drop_eq_nil_of_le hlen]
      simp [hnil, hnk.not_ge]

/-- `retaliationNum wZ pZ t` equals the tail sum of `distList wZ pZ` starting from bucket `t`. -/
theorem retaliationNum_eq_sum_drop_distList (wZ pZ : Fin 4 → ℕ) (t : Fin 41) :
    retaliationNum wZ pZ t = ((distList wZ pZ).drop t.val).sum := by
  rw [distList_eq_map, sum_drop_map_range, ← Fin.sum_univ_eq_sum_range, retaliationNum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [u.isLt, ↓reduceDIte]
  have hle : t.val ≤ u.val ↔ t ≤ u := Iff.rfl
  simp [hle]

/-- Tail-recursive single-pass accumulator over two 41-bucket lists. -/
def scanFwdAux : List ℕ → List ℕ → ℕ × ℕ × ℕ × ℤ × ℕ → ℕ × ℕ × ℕ × ℤ × ℕ
  | x :: xs, y :: ys, (belowP, belowQ, auc, maxJ, _) =>
    let maxJ' := max maxJ ((belowQ : ℤ) - (belowP : ℤ))
    let auc' := auc + x * (2 * belowQ + y)
    scanFwdAux xs ys (belowP + x, belowQ + y, auc', maxJ', x * y)
  | _, _, st => st

/-- Left-empty base case for `scanFwdAux`. -/
theorem scanFwdAux_nil_left (ys : List ℕ) (st : ℕ × ℕ × ℕ × ℤ × ℕ) :
    scanFwdAux [] ys st = st := rfl

/-- Right-empty base case for `scanFwdAux`. -/
theorem scanFwdAux_nil_right (xs : List ℕ) (st : ℕ × ℕ × ℕ × ℤ × ℕ) :
    scanFwdAux xs [] st = st := by cases xs <;> rfl

/-- Step equation for `scanFwdAux` on non-empty lists. -/
theorem scanFwdAux_cons (x y : ℕ) (xs ys : List ℕ)
    (bP bQ auc : ℕ) (maxJ : ℤ) (last : ℕ) :
    scanFwdAux (x :: xs) (y :: ys) (bP, bQ, auc, maxJ, last) =
      scanFwdAux xs ys
        (bP + x, bQ + y, auc + x * (2 * bQ + y), max maxJ ((bQ : ℤ) - (bP : ℤ)), x * y) := rfl

private lemma scanFwdAux_append (xs₁ xs₂ ys₁ ys₂ : List ℕ) (hlen : xs₁.length = ys₁.length)
    (st : ℕ × ℕ × ℕ × ℤ × ℕ) :
    scanFwdAux (xs₁ ++ xs₂) (ys₁ ++ ys₂) st =
      scanFwdAux xs₂ ys₂ (scanFwdAux xs₁ ys₁ st) := by
  induction xs₁ generalizing ys₁ st with
  | nil => cases ys₁ with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs₁ ih =>
    cases ys₁ with
    | nil => simp at hlen
    | cons y ys₁ => simp only [List.cons_append, scanFwdAux]; exact ih ys₁ (Nat.succ.inj hlen) _

private lemma scanFwdAux_range_spec (f g : ℕ → ℕ) (n : ℕ) :
    let res := scanFwdAux ((List.range n).map f) ((List.range n).map g) (0, 0, 0, 0, 0)
    res.1 = ∑ s ∈ Finset.range n, f s ∧
    res.2.1 = ∑ s ∈ Finset.range n, g s ∧
    res.2.2.1 = ∑ s ∈ Finset.range n, f s * (2 * (∑ t ∈ Finset.range s, g t) + g s) ∧
    (∀ hn : 0 < n, res.2.2.2.1 = Finset.sup' (Finset.range n)
      (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hn))
      (fun s ↦ (∑ t ∈ Finset.range s, g t : ℤ) - (∑ t ∈ Finset.range s, f t : ℤ))) ∧
    (∀ m, n = m + 1 → res.2.2.2.2 = f m * g m) := by
  induction n with
  | zero => simp [scanFwdAux]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.map_append, List.map_append,
      scanFwdAux_append _ _ _ _ (by simp)]
    rcases ih with ⟨ih1, ih2, ih3, ih4, _⟩
    set st := scanFwdAux (List.map f (List.range n)) (List.map g (List.range n)) (0, 0, 0, 0, 0)
    change (let res := scanFwdAux [f n] [g n] st;
      res.1 = ∑ s ∈ Finset.range (n + 1), f s ∧
      res.2.1 = ∑ s ∈ Finset.range (n + 1), g s ∧
      res.2.2.1 = ∑ s ∈ Finset.range (n + 1), f s * (2 * (∑ t ∈ Finset.range s, g t) + g s) ∧
      (∀ hn : 0 < n + 1, res.2.2.2.1 = Finset.sup' (Finset.range (n + 1))
        (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hn))
        (fun s ↦ (∑ t ∈ Finset.range s, g t : ℤ) - (∑ t ∈ Finset.range s, f t : ℤ))) ∧
      (∀ m, n + 1 = m + 1 → res.2.2.2.2 = f m * g m))
    simp only [scanFwdAux]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [ih1, Finset.sum_range_succ]
    · rw [ih2, Finset.sum_range_succ]
    · rw [ih3, ih2, Finset.sum_range_succ]
    · intro _; rw [ih1, ih2]
      cases n with
      | zero => simp [st, scanFwdAux, Finset.range_one]
      | succ k =>
        rw [ih4 (Nat.succ_pos k)]
        push_cast
        apply le_antisymm
        · refine max_le ?_ (Finset.le_sup' (f := fun s ↦
              (∑ t ∈ Finset.range s, (g t : ℤ)) - (∑ t ∈ Finset.range s, (f t : ℤ)))
            (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1))))
          exact Finset.sup'_le _ _ fun s hs ↦ Finset.le_sup' (f := fun s ↦
              (∑ t ∈ Finset.range s, (g t : ℤ)) - (∑ t ∈ Finset.range s, (f t : ℤ)))
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hs)))
        · refine Finset.sup'_le _ _ fun s hs ↦ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hs) with hlt | rfl
          · exact le_max_of_le_left (Finset.le_sup' (f := fun s ↦
                (∑ t ∈ Finset.range s, (g t : ℤ)) - (∑ t ∈ Finset.range s, (f t : ℤ)))
              (Finset.mem_range.mpr hlt))
          · exact le_max_right _ _
    · intro m hm; have hnm : n = m := Nat.succ.inj hm; subst hnm; rfl

/-- Fast linear-time evaluation of `(aucNum, trapz41Num, youdenJMaxNum)` for `(wZ, pZ, qZ)`. -/
def fastStats (wZ pZ qZ : Fin 4 → ℕ) : ℕ × ℕ × ℤ :=
  let dP := distList wZ pZ
  let dQ := distList wZ qZ
  let res := scanFwdAux dP dQ (0, 0, 0, 0, 0)
  (res.2.2.1, res.2.2.1 - res.2.2.2.2, res.2.2.2.1)

/-- Unfolding formula for `fastStats`. -/
theorem fastStats_def (wZ pZ qZ : Fin 4 → ℕ) :
    fastStats wZ pZ qZ =
      let res := scanFwdAux (distList wZ pZ) (distList wZ qZ) (0, 0, 0, 0, 0)
      (res.2.2.1, res.2.2.1 - res.2.2.2.2, res.2.2.2.1) := rfl

/-- `fastStats` agrees with `(aucNum, trapz41Num, youdenJMaxNum)` for all valid inputs. -/
theorem fastStats_eq {wZ pZ qZ : Fin 4 → ℕ}
    (hw : ∑ i, wZ i ≤ 40) (hp : ∀ i, pZ i ≤ 100) (hq : ∀ i, qZ i ≤ 100) :
    fastStats wZ pZ qZ = (aucNum wZ pZ qZ, trapz41Num wZ pZ qZ, youdenJMaxNum wZ pZ qZ) := by
  let f : ℕ → ℕ := fun s ↦ if h : s < 41 then scoreDist100 wZ pZ ⟨s, h⟩ else 0
  let g : ℕ → ℕ := fun s ↦ if h : s < 41 then scoreDist100 wZ qZ ⟨s, h⟩ else 0
  have hspec := scanFwdAux_range_spec f g 41
  dsimp only at hspec
  rcases hspec with ⟨_, _, hauc, hJ, hlast⟩
  have hfast : fastStats wZ pZ qZ =
      let res := scanFwdAux ((List.range 41).map f) ((List.range 41).map g) (0, 0, 0, 0, 0)
      (res.2.2.1, res.2.2.1 - res.2.2.2.2, res.2.2.2.1) := by
    unfold fastStats; rw [distList_eq_map, distList_eq_map]
  rw [hfast]; dsimp only
  have hbelow_eq : ∀ (r : Fin 4 → ℕ) (s : Fin 41),
      ∑ t ∈ Finset.range s.val, (if ht : t < 41 then scoreDist100 wZ r ⟨t, ht⟩ else 0) =
        ∑ t : Fin 41, if t < s then scoreDist100 wZ r t else 0 := by
    intro r s
    have hsplit : (∑ t ∈ Finset.range s.val,
        if ht : t < 41 then scoreDist100 wZ r ⟨t, ht⟩ else 0) =
        ∑ t ∈ Finset.range 41, if t < s.val then
          (if ht : t < 41 then scoreDist100 wZ r ⟨t, ht⟩ else 0) else 0 := by
      have hsub : Finset.range s.val ⊆ Finset.range 41 := Finset.range_mono (Nat.le_of_lt s.isLt)
      rw [← Finset.sum_sdiff hsub]
      have hz : ∑ t ∈ Finset.range 41 \ Finset.range s.val,
          (if t < s.val then (if ht : t < 41 then scoreDist100 wZ r ⟨t, ht⟩ else 0) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have hnot : ¬ t < s.val := by
          simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at ht; exact not_lt_of_ge ht.2
        simp [hnot]
      have hsub_eq : ∑ t ∈ Finset.range s.val,
          (if t < s.val then (if ht : t < 41 then scoreDist100 wZ r ⟨t, ht⟩ else 0) else 0) =
          ∑ t ∈ Finset.range s.val,
            if ht : t < 41 then scoreDist100 wZ r ⟨t, ht⟩ else 0 :=
        Finset.sum_congr rfl fun t ht ↦ by simp [Finset.mem_range.mp ht]
      rw [hz, zero_add, hsub_eq]
    rw [hsplit, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hlt : t < s
    · have hltv : t.val < s.val := hlt
      rw [ite_eq_left hltv, ite_eq_left hlt, dite_eq_left t.isLt]
    · have hltv : ¬ t.val < s.val := hlt
      rw [ite_eq_right hltv, ite_eq_right hlt]
  have hauc_eq : ∑ s ∈ Finset.range 41, f s * (2 * (∑ t ∈ Finset.range s, g t) + g s) =
      aucNum wZ pZ qZ := by
    let P : Fin 41 → ℕ := scoreDist100 wZ pZ
    let Q : Fin 41 → ℕ := scoreDist100 wZ qZ
    have h1 : ∑ s ∈ Finset.range 41, f s * (2 * (∑ t ∈ Finset.range s, g t) + g s) =
        ∑ s : Fin 41, P s * (2 * (∑ t : Fin 41, if t < s then Q t else 0) + Q s) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [f, g, P, Q]; rw [dite_eq_left s.isLt, dite_eq_left s.isLt, hbelow_eq qZ s]
    rw [h1]
    have h2 : ∑ s : Fin 41, P s * (2 * (∑ t : Fin 41, if t < s then Q t else 0) + Q s) =
        (∑ s : Fin 41, ∑ t : Fin 41, P s * (2 * (if t < s then Q t else 0))) +
          ∑ s : Fin 41, P s * Q s := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have h3 : aucNum wZ pZ qZ =
        (∑ s : Fin 41, ∑ t : Fin 41, Q s * (2 * (if s < t then P t else 0))) +
          ∑ s : Fin 41, Q s * P s := by
      unfold aucNum strictAboveNum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change Q s * (2 * (∑ t : Fin 41, if s < t then P t else 0) + P s) =
        (∑ t : Fin 41, Q s * (2 * (if s < t then P t else 0))) + Q s * P s
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    rw [h2, h3]
    have hswap : (∑ s : Fin 41, ∑ t : Fin 41, P s * (2 * (if t < s then Q t else 0))) =
        ∑ t : Fin 41, ∑ s : Fin 41, Q t * (2 * (if t < s then P s else 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hts : t < s
      · rw [ite_eq_left hts, ite_eq_left hts, mul_left_comm, mul_comm (P s) (Q t), mul_left_comm]
      · simp [hts]
    have hdiag : ∑ s : Fin 41, P s * Q s = ∑ s : Fin 41, Q s * P s :=
      Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    exact congrArg₂ (· + ·) hswap hdiag
  have htrapz_eq : aucNum wZ pZ qZ - f 40 * g 40 = trapz41Num wZ pZ qZ := by
    have ha : aucNum wZ pZ qZ = trapz41Num wZ pZ qZ + f 40 * g 40 := by
      unfold aucNum trapz41Num; rw [Fin.sum_univ_castSucc]
      have hlast : strictAboveNum wZ pZ (Fin.last 40) = 0 := by
        unfold strictAboveNum
        exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right (not_lt_of_ge (Fin.le_last t))
      have hf40 : f 40 = scoreDist100 wZ pZ (Fin.last 40) := rfl
      have hg40 : g 40 = scoreDist100 wZ qZ (Fin.last 40) := rfl
      rw [hlast, hf40, hg40]; ring
    omega
  have hcomp : ∀ r : Fin 4 → ℕ, (∀ i, r i ≤ 100) → ∀ s : Fin 41,
      retaliationNum wZ r s + (∑ t : Fin 41, if t < s then scoreDist100 wZ r t else 0) =
        100 ^ 4 := by
    intro r hr s; unfold retaliationNum
    rw [← Finset.sum_add_distrib, ← sum_scoreDist100 wZ r hw hr]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hst : s ≤ t
    · simp [hst, not_lt_of_ge hst]
    · simp [hst, lt_of_not_ge hst]
  have hJ_term : ∀ s : Fin 41,
      (∑ t ∈ Finset.range s.val, g t : ℤ) - (∑ t ∈ Finset.range s.val, f t : ℤ) =
        (retaliationNum wZ pZ s : ℤ) - (retaliationNum wZ qZ s : ℤ) := by
    intro s
    have hf : ∑ t ∈ Finset.range s.val, f t =
        ∑ t : Fin 41, if t < s then scoreDist100 wZ pZ t else 0 := hbelow_eq pZ s
    have hg : ∑ t ∈ Finset.range s.val, g t =
        ∑ t : Fin 41, if t < s then scoreDist100 wZ qZ t else 0 := hbelow_eq qZ s
    have hpz : (retaliationNum wZ pZ s : ℤ) + (∑ t ∈ Finset.range s.val, f t : ℕ) = 100 ^ 4 := by
      have h' : retaliationNum wZ pZ s + ∑ t ∈ Finset.range s.val, f t = 100 ^ 4 := by
        rw [hf]; exact hcomp pZ hp s
      exact_mod_cast h'
    have hqz : (retaliationNum wZ qZ s : ℤ) + (∑ t ∈ Finset.range s.val, g t : ℕ) = 100 ^ 4 := by
      have h' : retaliationNum wZ qZ s + ∑ t ∈ Finset.range s.val, g t = 100 ^ 4 := by
        rw [hg]; exact hcomp qZ hq s
      exact_mod_cast h'
    push_cast at hpz hqz; omega
  have hJ_eq : Finset.sup' (Finset.range 41)
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero 40))
      (fun s ↦ (∑ t ∈ Finset.range s, g t : ℤ) - (∑ t ∈ Finset.range s, f t : ℤ)) =
      youdenJMaxNum wZ pZ qZ := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun s hs ↦ ?_
      have hs41 : s < 41 := Finset.mem_range.mp hs
      rw [show s = (⟨s, hs41⟩ : Fin 41).val from rfl, hJ_term ⟨s, hs41⟩]
      exact Finset.le_sup'
        (fun t : Fin 41 ↦ (retaliationNum wZ pZ t : ℤ) - (retaliationNum wZ qZ t : ℤ))
        (Finset.mem_univ _)
    · refine Finset.sup'_le _ _ fun s _ ↦ ?_
      rw [← hJ_term s]
      exact Finset.le_sup'
        (fun k ↦ (∑ t ∈ Finset.range k, g t : ℤ) - (∑ t ∈ Finset.range k, f t : ℤ))
        (Finset.mem_range.mpr s.isLt)
  refine Prod.ext (hauc.trans hauc_eq) (Prod.ext ?_ ?_)
  · rw [hauc, hauc_eq, hlast 40 rfl, htrapz_eq]
  · rw [hJ (Nat.succ_pos 40), hJ_eq]

end LinearScan

end Papers.arxiv_2604_08482
