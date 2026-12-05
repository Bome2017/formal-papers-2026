module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, "Non-Adaptive Learning of Sparse
   Erdős--Rényi Graphs via Affine Splitting", arXiv:2609.33704 (v1),
   https://arxiv.org/abs/2609.33704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_33704.StageCovariance
public import Papers.arxiv_2609_33704.TypicalGraph

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Candidate Workload Analysis (`arXiv:2609.33704v1`)

Formalization of the global multi-stage candidate count and total workload bounds from Hoang Ta,
*Non-Adaptive Learning of Sparse Erdős--Rényi Graphs via Affine Splitting* (`arXiv:2609.33704v1`),
under standard Lean axioms:

1. **Stagewise conditional expectation and successive averaging**: `stageCondExp`, prefix
   dependence `stageCondExp_dependsOn_prefix`, coordinate-update invariance
   `stageCondExp_update_self` and `stageCondExp_update_of_le`, and total expectation
   `expectation_stageCondExp_eq`.
2. **Defective bounds, retained non-defective counts, and one-step recursion**: active stage level
   `stageLevel`, defective-pair bounds `stageDefectiveBound` and `totalDefectiveBound` with
   `totalDefectiveBound_le_of_isTypicalGraph`, initial bound `stageCandidateCount_zero_lt`,
   `stageNonDefectiveCandidates`, `stageRetainedNonDefectiveCount`, `stageCondMean`, `stageError`,
   `stageCandidateCount_succ_le`, `stageCondMean_le`, `stageCondExp_stageError_eq_zero`,
   `stageCondExp_stageError_sq_le`, and `stageCandidateCount_succ_le_centered`.
3. **Global $L^1$ and $L^2$ candidate sums, orthogonality, and Chebyshev tail bound**:
   `sum_expectation_stageCandidateCount_le`, `sum_expectation_stageCandidateCount_sq_le`,
   `expectation_stageError_mul_eq_zero`, `totalStageError`, `sum_stageError_mean_and_sq`,
   `workloadConstC3`, `workloadConstC4`, `prob_totalWorkload_gt_le`,
   `tendsto_sup_prob_totalWorkload_gt_zero`, and `exampleGraph_workload_witness`.

## Main declarations

- `Papers.arxiv_2609_33704.stageCondExp`, `stageCondExp_dependsOn_prefix`,
  `stageCondExp_update_of_le`, `expectation_stageCondExp_eq`
- `Papers.arxiv_2609_33704.stageLevel`, `stageDefectiveBound`, `totalDefectiveBound`,
  `totalDefectiveBound_le_of_isTypicalGraph`, `stageCandidateCount_zero_lt`
- `Papers.arxiv_2609_33704.stageNonDefectiveCandidates`, `stageRetainedNonDefectiveCount`,
  `stageCondMean`, `stageError`, `stageCandidateCount_succ_le`, `stageCondMean_le`,
  `stageCondExp_stageError_eq_zero`, `stageCondExp_stageError_sq_le`,
  `stageCandidateCount_succ_le_centered`
- `Papers.arxiv_2609_33704.sum_expectation_stageCandidateCount_le`,
  `sum_expectation_stageCandidateCount_sq_le`, `expectation_stageError_mul_eq_zero`,
  `totalStageError`, `sum_stageError_mean_and_sq`
- `Papers.arxiv_2609_33704.workloadConstC3`, `workloadConstC4`, `prob_totalWorkload_gt_le`,
  `tendsto_sup_prob_totalWorkload_gt_zero`, `exampleGraph_workload_witness`

## Source correspondence

Corresponds to `main.tex`, Section 4.2:
- `\label{eq:successive-averaging}`: `stageCondExp`, `stageCondExp_dependsOn_prefix`,
  `stageCondExp_update_of_le`, `expectation_stageCondExp_eq`.
- `\label{eq:beta-A}`, `\label{eq:A-Z0}`: `stageLevel`, `stageDefectiveBound`,
  `totalDefectiveBound`, `totalDefectiveBound_le_of_isTypicalGraph`, `stageCandidateCount_zero_lt`.
- `\label{eq:one-step-global}`, `\label{eq:recursion-centered}`:
  `stageNonDefectiveCandidates`, `stageRetainedNonDefectiveCount`, `stageCondMean`, `stageError`,
  `stageCandidateCount_succ_le`, `stageCondMean_le`, `stageCondExp_stageError_eq_zero`,
  `stageCondExp_stageError_sq_le`, `stageCandidateCount_succ_le_centered`.
- `\label{lem:first-moment}`, `\label{eq:first-step-global}`:
  `sum_expectation_stageCandidateCount_le`.
- `\label{lem:L2}`, `\label{eq:L2-step-full}`:
  `sum_expectation_stageCandidateCount_sq_le`.
- `\label{lem:orthogonality}`, `\label{eq:sum-errors}`:
  `expectation_stageError_mul_eq_zero`, `totalStageError`, `sum_stageError_mean_and_sq`.
- `\label{thm:workload}`, `\label{eq:S-second-bound}`: `workloadConstC3`, `workloadConstC4`,
  `prob_totalWorkload_gt_le`, `tendsto_sup_prob_totalWorkload_gt_zero`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory SimpleGraph Topology

namespace Papers.arxiv_2609_33704

/-! ### Stagewise Conditional Expectation and Successive Averaging -/

/-- Stagewise conditional expectation $\mathbb{E}_t[Y](\omega)$, averaging `Y` over the independent
affine family at stage `t` while holding all other stage families of `ω` fixed. -/
noncomputable def stageCondExp (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (t : Fin (totalStages m kbar)) (Y : DesignTrace m kbar p → ℝ)
    (ω : DesignTrace m kbar p) : ℝ :=
  ∫ a, Y (Function.update ω t a) ∂(affineFamilyMeasure (stageNumBlocks m kbar t.val) p)

/-- Definitional unfolding of `stageCondExp`. -/
theorem stageCondExp_def (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (t : Fin (totalStages m kbar)) (Y : DesignTrace m kbar p → ℝ)
    (ω : DesignTrace m kbar p) :
    stageCondExp m kbar p t Y ω =
      ∫ a, Y (Function.update ω t a)
        ∂(affineFamilyMeasure (stageNumBlocks m kbar t.val) p) := by
  rfl

/-- Updating `ω` at coordinate `t` leaves `stageCondExp m kbar p t Y` unchanged. -/
@[simp]
theorem stageCondExp_update_self (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (t : Fin (totalStages m kbar)) (Y : DesignTrace m kbar p → ℝ)
    (ω : DesignTrace m kbar p) (b : AffineFamily (stageNumBlocks m kbar t.val) p) :
    stageCondExp m kbar p t Y (Function.update ω t b) = stageCondExp m kbar p t Y ω := by
  rw [stageCondExp_def, stageCondExp_def]
  congr 1; ext a; rw [Function.update_idem]

private lemma update_eq_of_lt {m : ℕ} {kbar : ℝ} {p : ℕ} (ω : DesignTrace m kbar p)
    {s t : Fin (totalStages m kbar)} (hst : s.val < t.val)
    (a : AffineFamily (stageNumBlocks m kbar t.val) p) :
    Function.update ω t a s = ω s :=
  Function.update_of_ne
    (β := fun u : Fin (totalStages m kbar) ↦ AffineFamily (stageNumBlocks m kbar u.val) p)
    (fun h ↦ by subst h; omega) a ω

/-- If `Y` depends only on coordinates `s` with `s.val ≤ t.val`, then `stageCondExp m kbar p t Y`
depends only on coordinates strictly before `t` (`s.val < t.val`). -/
theorem stageCondExp_dependsOn_prefix {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (t : Fin (totalStages m kbar)) {Y : DesignTrace m kbar p → ℝ}
    (hY : ∀ ω ω' : DesignTrace m kbar p,
      (∀ s : Fin (totalStages m kbar), s.val ≤ t.val → ω s = ω' s) → Y ω = Y ω')
    {ω ω' : DesignTrace m kbar p}
    (hpre : ∀ s : Fin (totalStages m kbar), s.val < t.val → ω s = ω' s) :
    stageCondExp m kbar p t Y ω = stageCondExp m kbar p t Y ω' := by
  rw [stageCondExp_def, stageCondExp_def]
  congr 1; ext a
  refine hY _ _ fun s hs ↦ ?_
  by_cases hst : s = t
  · subst hst; simp
  · simp [hst, hpre s (lt_of_le_of_ne hs (Fin.val_ne_of_ne hst))]

/-- If `Y` depends only on coordinates `s.val ≤ t.val`, updating `ω` at any coordinate `u` with
`t.val ≤ u.val` leaves `stageCondExp m kbar p t Y` unchanged. -/
theorem stageCondExp_update_of_le {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {t u : Fin (totalStages m kbar)} (htu : t.val ≤ u.val) {Y : DesignTrace m kbar p → ℝ}
    (hY : ∀ ω ω' : DesignTrace m kbar p,
      (∀ s : Fin (totalStages m kbar), s.val ≤ t.val → ω s = ω' s) → Y ω = Y ω')
    (ω : DesignTrace m kbar p) (b : AffineFamily (stageNumBlocks m kbar u.val) p) :
    stageCondExp m kbar p t Y (Function.update ω u b) = stageCondExp m kbar p t Y ω :=
  stageCondExp_dependsOn_prefix t hY fun _ hs ↦ update_eq_of_lt ω (lt_of_lt_of_le hs htu) b

private lemma stageCondExp_const (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (t : Fin (totalStages m kbar)) (c : ℝ) (ω : DesignTrace m kbar p) :
    stageCondExp m kbar p t (fun _ ↦ c) ω = c := by
  rw [stageCondExp_def, integral_const, probReal_univ, one_smul]

private lemma stageCondExp_add (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (t : Fin (totalStages m kbar)) (X Y : DesignTrace m kbar p → ℝ) (ω : DesignTrace m kbar p) :
    stageCondExp m kbar p t (fun ω' ↦ X ω' + Y ω') ω =
      stageCondExp m kbar p t X ω + stageCondExp m kbar p t Y ω := by
  rw [stageCondExp_def, stageCondExp_def, stageCondExp_def]
  exact integral_add Integrable.of_finite Integrable.of_finite

private lemma stageCondExp_sub (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (t : Fin (totalStages m kbar)) (X Y : DesignTrace m kbar p → ℝ) (ω : DesignTrace m kbar p) :
    stageCondExp m kbar p t (fun ω' ↦ X ω' - Y ω') ω =
      stageCondExp m kbar p t X ω - stageCondExp m kbar p t Y ω := by
  rw [stageCondExp_def, stageCondExp_def, stageCondExp_def]
  exact integral_sub Integrable.of_finite Integrable.of_finite

private lemma stageCondExp_const_mul (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (t : Fin (totalStages m kbar)) (c : ℝ) (X : DesignTrace m kbar p → ℝ)
    (ω : DesignTrace m kbar p) :
    stageCondExp m kbar p t (fun ω' ↦ c * X ω') ω = c * stageCondExp m kbar p t X ω := by
  rw [stageCondExp_def, stageCondExp_def, integral_const_mul]

private lemma stageCondExp_mono {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (t : Fin (totalStages m kbar)) (X Y : DesignTrace m kbar p → ℝ)
    {ω : DesignTrace m kbar p}
    (hXY : ∀ a, X (Function.update ω t a) ≤ Y (Function.update ω t a)) :
    stageCondExp m kbar p t X ω ≤ stageCondExp m kbar p t Y ω := by
  rw [stageCondExp_def, stageCondExp_def]
  exact integral_mono Integrable.of_finite Integrable.of_finite hXY

private lemma integral_finset_sum_finite {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → Ω → ℝ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma designTraceMeasure_real_singleton (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (ω : DesignTrace m kbar p) :
    (designTraceMeasure m kbar p).real {ω} =
      ∏ s : Fin (totalStages m kbar),
        (affineFamilyMeasure (stageNumBlocks m kbar s.val) p).real {ω s} := by
  rw [designTraceMeasure_def, Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

/-- Law of total expectation for `stageCondExp`: the full expectation of `stageCondExp m kbar p t Y`
under `designTraceMeasure` equals the full expectation of `Y`. -/
theorem expectation_stageCondExp_eq (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (t : Fin (totalStages m kbar)) (Y : DesignTrace m kbar p → ℝ) :
    ∫ ω, stageCondExp m kbar p t Y ω ∂(designTraceMeasure m kbar p) =
      ∫ ω, Y ω ∂(designTraceMeasure m kbar p) := by
  let P := designTraceMeasure m kbar p
  let μt := affineFamilyMeasure (stageNumBlocks m kbar t.val) p
  let swapPair : DesignTrace m kbar p × AffineFamily (stageNumBlocks m kbar t.val) p →
      DesignTrace m kbar p × AffineFamily (stageNumBlocks m kbar t.val) p :=
    fun x ↦ (Function.update x.1 t x.2, x.1 t)
  have hinv : Function.Involutive swapPair := by
    rintro ⟨ω, a⟩
    refine Prod.ext (funext fun s ↦ ?_) (by simp [swapPair])
    by_cases hst : s = t <;> simp [swapPair, hst]
  have hweight : ∀ (ω : DesignTrace m kbar p)
      (a : AffineFamily (stageNumBlocks m kbar t.val) p),
      P.real {ω} * μt.real {a} = P.real {Function.update ω t a} * μt.real {ω t} := by
    intro ω a
    dsimp only [P, μt]
    rw [designTraceMeasure_real_singleton, designTraceMeasure_real_singleton,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
    have herase :
        (∏ s ∈ Finset.univ.erase t,
          (affineFamilyMeasure (stageNumBlocks m kbar s.val) p).real {Function.update ω t a s}) =
        ∏ s ∈ Finset.univ.erase t,
          (affineFamilyMeasure (stageNumBlocks m kbar s.val) p).real {ω s} :=
      Finset.prod_congr rfl fun s hs ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [Function.update_self, herase]; ring
  have hsum_μt : (∑ b : AffineFamily (stageNumBlocks m kbar t.val) p, μt.real {b}) = 1 := by
    simp [μt]
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, stageCondExp_def]
  have hexpand :
      (∑ ω : DesignTrace m kbar p, P.real {ω} * ∫ a, Y (Function.update ω t a) ∂μt) =
      ∑ x : DesignTrace m kbar p × AffineFamily (stageNumBlocks m kbar t.val) p,
        P.real {x.1} * μt.real {x.2} * Y (Function.update x.1 t x.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [smul_eq_mul]; ring
  rw [hexpand, ← Equiv.sum_comp hinv.toPerm]
  simp only [Function.Involutive.coe_toPerm, swapPair]
  have hrewrite :
      (∑ x : DesignTrace m kbar p × AffineFamily (stageNumBlocks m kbar t.val) p,
        P.real {Function.update x.1 t x.2} * μt.real {x.1 t} *
          Y (Function.update (Function.update x.1 t x.2) t (x.1 t))) =
      ∑ x : DesignTrace m kbar p × AffineFamily (stageNumBlocks m kbar t.val) p,
        P.real {x.1} * μt.real {x.2} * Y x.1 := by
    refine Finset.sum_congr rfl fun ⟨ω, a⟩ _ ↦ ?_
    rw [Function.update_idem, Function.update_eq_self, ← hweight ω a]
  rw [hrewrite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  calc ∑ b : AffineFamily (stageNumBlocks m kbar t.val) p, P.real {ω} * μt.real {b} * Y ω
      = (P.real {ω} * Y ω) * ∑ b, μt.real {b} := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = P.real {ω} * Y ω := by rw [hsum_μt, mul_one]

/-! ### Defective Bounds, Retained Non-Defective Counts, and One-Step Recursion -/

/-- Active hierarchy level at global stage `t`: equals `t` for `t < numLevels m kbar` and stays at
`numLevels m kbar` during the final singleton rounds. -/
noncomputable def stageLevel (m : ℕ) (kbar : ℝ) (t : ℕ) : ℕ :=
  min t (numLevels m kbar)

/-- Definitional unfolding of `stageLevel`. -/
theorem stageLevel_def (m : ℕ) (kbar : ℝ) (t : ℕ) :
    stageLevel m kbar t = min t (numLevels m kbar) := by
  rfl

/-- `stageLevel m kbar t` never exceeds `numLevels m kbar`. -/
theorem stageLevel_le_numLevels (m : ℕ) (kbar : ℝ) (t : ℕ) :
    stageLevel m kbar t ≤ numLevels m kbar :=
  Nat.min_le_right t (numLevels m kbar)

private lemma stageLevel_of_lt {m : ℕ} {kbar : ℝ} {t : ℕ} (ht : t < numLevels m kbar) :
    stageLevel m kbar t = t := by
  rw [stageLevel_def]; exact Nat.min_eq_left (le_of_lt ht)

private lemma stageLevel_of_le {m : ℕ} {kbar : ℝ} {t : ℕ} (ht : numLevels m kbar ≤ t) :
    stageLevel m kbar t = numLevels m kbar := by
  rw [stageLevel_def]; exact Nat.min_eq_right ht

/-- At every global stage `t`, `stageNumBlocks m kbar t` equals `numBlocks kbar` at `stageLevel`. -/
theorem stageNumBlocks_eq_numBlocks_stageLevel (m : ℕ) (kbar : ℝ) (t : ℕ) :
    stageNumBlocks m kbar t = numBlocks kbar (stageLevel m kbar t) := by
  by_cases ht : t < numLevels m kbar
  · rw [stageNumBlocks_of_lt ht, stageLevel_of_lt ht]
  · rw [stageNumBlocks_of_le (le_of_not_gt ht), stageLevel_of_le (le_of_not_gt ht)]

/-- Deterministic upper bound $\beta_t$ on defective candidate pairs at global stage `t`: equals
`defectivePairCount m kbar t G` for `t < numLevels m kbar` and `#G.edgeFinset` at final rounds. -/
noncomputable def stageDefectiveBound (m : ℕ) (kbar : ℝ) (G : SimpleGraph (Fin (2 ^ m)))
    (t : ℕ) : ℕ :=
  if t < numLevels m kbar then defectivePairCount m kbar t G
  else by classical exact #G.edgeFinset

/-- Definitional unfolding of `stageDefectiveBound`. -/
theorem stageDefectiveBound_def (m : ℕ) (kbar : ℝ) (G : SimpleGraph (Fin (2 ^ m))) (t : ℕ) :
    stageDefectiveBound m kbar G t =
      (if t < numLevels m kbar then defectivePairCount m kbar t G
       else by classical exact #G.edgeFinset) := by
  rfl

private lemma defectivePairCount_stageLevel_eq {m : ℕ} {kbar : ℝ}
    (G : SimpleGraph (Fin (2 ^ m))) (hm : baseBlockExp kbar ≤ m) (t : ℕ) :
    defectivePairCount m kbar (stageLevel m kbar t) G = stageDefectiveBound m kbar G t := by
  classical
  rw [stageDefectiveBound_def]
  split_ifs with ht
  · rw [stageLevel_of_lt ht]
  · rw [stageLevel_of_le (le_of_not_gt ht), defectivePairCount_numLevels G hm]

/-- Cumulative deterministic defective-pair bound $A = \sum_{t=0}^{M-1} \beta_t$. -/
noncomputable def totalDefectiveBound (m : ℕ) (kbar : ℝ) (G : SimpleGraph (Fin (2 ^ m))) : ℕ :=
  ∑ t ∈ Finset.range (totalStages m kbar), stageDefectiveBound m kbar G t

/-- Definitional unfolding of `totalDefectiveBound`. -/
theorem totalDefectiveBound_def (m : ℕ) (kbar : ℝ) (G : SimpleGraph (Fin (2 ^ m))) :
    totalDefectiveBound m kbar G =
      ∑ t ∈ Finset.range (totalStages m kbar), stageDefectiveBound m kbar G t := by
  rfl

/-- For every `ε`-typical graph `G` with `ε ≤ 1` and `baseBlockExp kbar ≤ m`, the cumulative
defective bound satisfies `totalDefectiveBound m kbar G ≤ 7 * kbar * m`. -/
theorem totalDefectiveBound_le_of_isTypicalGraph {m : ℕ} {q ε kbar : ℝ}
    {G : SimpleGraph (Fin (2 ^ m))} (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hm : baseBlockExp kbar ≤ m) :
    (totalDefectiveBound m kbar G : ℝ) ≤ 7 * kbar * (m : ℝ) := by
  classical
  rw [totalDefectiveBound_def, totalStages_def, Finset.sum_range_add, Nat.cast_add,
    Nat.cast_sum, Nat.cast_sum]
  have hnonfinal :
      (∑ j ∈ Finset.range (numLevels m kbar), (stageDefectiveBound m kbar G j : ℝ)) ≤
        5 * kbar * (m : ℝ) := by
    have heq :
        (∑ j ∈ Finset.range (numLevels m kbar), (stageDefectiveBound m kbar G j : ℝ)) =
          ∑ j ∈ Finset.range (numLevels m kbar), (defectivePairCount m kbar j G : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [stageDefectiveBound_def, ite_eq_left (Finset.mem_range.mp hj)]
    rw [heq]
    have hsum := sum_defectivePairCount_le_of_isTypicalGraph hG hε (hkbar ▸ hm)
    rwa [← hkbar] at hsum
  have hfinal_eq :
      (∑ τ ∈ Finset.range (finalRounds m),
        (stageDefectiveBound m kbar G (numLevels m kbar + τ) : ℝ)) =
      (m : ℝ) * (#G.edgeFinset : ℝ) := by
    have hcongr :
        (∑ τ ∈ Finset.range (finalRounds m),
          (stageDefectiveBound m kbar G (numLevels m kbar + τ) : ℝ)) =
        ∑ _τ ∈ Finset.range (finalRounds m), (#G.edgeFinset : ℝ) :=
      Finset.sum_congr rfl fun τ _ ↦ by rw [stageDefectiveBound_def, ite_eq_right (by omega)]
    rw [hcongr, Finset.sum_const, Finset.card_range, finalRounds_def, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [hfinal_eq]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at hnonfinal ⊢
    exact hnonfinal
  · rcases (isTypicalGraph_iff m q ε G).mp hG with ⟨⟨_, hedge_ub⟩, _, _, hweighted⟩
    rw [← hkbar] at hedge_ub hweighted
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (numLevels m kbar),
        (numBlocks kbar j : ℝ) * (internalEdgeCount m kbar j G : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hk_nn : 0 ≤ kbar := by
      have h3 : 0 ≤ 3 * kbar * (m : ℝ) := hsum_nn.trans hweighted
      nlinarith
    have hedge_le : (#G.edgeFinset : ℝ) ≤ 2 * kbar := by nlinarith
    rw [hfinal_eq]; nlinarith

private lemma choose_two_numBlocks_zero_lt {kbar : ℝ} (hk : 1 ≤ kbar) :
    ((numBlocks kbar 0).choose 2 : ℝ) < 2 * kbar := by
  set N := numBlocks kbar 0
  have hN_pos : 0 < N := numBlocks_pos kbar 0
  have htwo_choose : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
  have hlt_sq : 2 * (N.choose 2 : ℝ) < (N : ℝ) ^ 2 := by
    have hnat : 2 * N.choose 2 < N * N := by
      rw [htwo_choose]; exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hN_pos zero_lt_one) hN_pos
    have hcast : ((2 * N.choose 2 : ℕ) : ℝ) < ((N * N : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
    simpa [sq] using hcast
  have hN_lt : (N : ℝ) < 2 * √kbar := numBlocks_zero_lt_two_mul_sqrt hk
  have hN_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsq_lt : (N : ℝ) ^ 2 < 4 * kbar := by
    calc (N : ℝ) ^ 2 < (2 * √kbar) ^ 2 := by nlinarith
      _ = 4 * (√kbar) ^ 2 := by ring
      _ = 4 * kbar := by rw [Real.sq_sqrt (by linarith)]
  linarith

/-- For `1 ≤ kbar`, the initial candidate count satisfies $Z_0 = \binom{g_0}{2} < 2 \bar{k}$. -/
theorem stageCandidateCount_zero_lt (m : ℕ) {kbar : ℝ} (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (hk : 1 ≤ kbar) :
    (stageCandidateCount m kbar p G ω 0 : ℝ) < 2 * kbar := by
  rw [stageCandidateCount_zero]; exact choose_two_numBlocks_zero_lt hk

/-- Non-defective candidate subset $\mathcal{N}_t \subseteq \mathrm{PD}_t$ entering global stage
`t`, cast to `Sym2 (Fin (numBlocks kbar (stageLevel m kbar t)))`. -/
noncomputable def stageNonDefectiveCandidates (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (t : ℕ) :
    Finset (Sym2 (Fin (numBlocks kbar (stageLevel m kbar t)))) := by
  classical
  exact ((candidateSet m kbar p G ω t).map
    ⟨Sym2.map (Fin.cast (stageNumBlocks_eq_numBlocks_stageLevel m kbar t)),
      sym2_map_fin_cast_injective _⟩).filter
    (fun e ↦ ¬ IsDefectiveSym2 m kbar (stageLevel m kbar t) G e)

/-- Definitional unfolding of `stageNonDefectiveCandidates`. -/
theorem stageNonDefectiveCandidates_def (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (t : ℕ) :
    stageNonDefectiveCandidates m kbar p G ω t =
      by
        classical
        exact ((candidateSet m kbar p G ω t).map
          ⟨Sym2.map (Fin.cast (stageNumBlocks_eq_numBlocks_stageLevel m kbar t)),
            sym2_map_fin_cast_injective _⟩).filter
          (fun e ↦ ¬ IsDefectiveSym2 m kbar (stageLevel m kbar t) G e) := by
  rfl

private lemma sym2_map_fin_cast_isDiag {a b : ℕ} (h : a = b) (e : Sym2 (Fin a)) :
    (Sym2.map (Fin.cast h) e).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with | _ x y => simp [Fin.ext_iff]

private lemma stageNonDefectiveCandidates_not_isDiag (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (t : ℕ) :
    ∀ e ∈ stageNonDefectiveCandidates m kbar p G ω t, ¬ e.IsDiag := by
  classical
  intro e he
  rw [stageNonDefectiveCandidates_def, Finset.mem_filter, Finset.mem_map] at he
  rcases he with ⟨⟨e₀, he₀, rfl⟩, _⟩
  dsimp only [Function.Embedding.coeFn_mk]
  rw [sym2_map_fin_cast_isDiag]; exact candidateSet_not_isDiag m kbar p G ω t e₀ he₀

private lemma stageNonDefectiveCandidates_not_defective (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (t : ℕ) :
    ∀ e ∈ stageNonDefectiveCandidates m kbar p G ω t,
      ¬ IsDefectiveSym2 m kbar (stageLevel m kbar t) G e := by
  classical
  intro e he; rw [stageNonDefectiveCandidates_def, Finset.mem_filter] at he; exact he.2

private lemma card_stageNonDefectiveCandidates_le (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (t : ℕ) :
    #(stageNonDefectiveCandidates m kbar p G ω t) ≤ stageCandidateCount m kbar p G ω t := by
  classical
  rw [stageNonDefectiveCandidates_def, stageCandidateCount_def]
  exact (Finset.card_filter_le _ _).trans (Finset.card_map _).le

private lemma stageNonDefectiveCandidates_dependsOn_prefix (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m))) (t : ℕ)
    {ω ω' : DesignTrace m kbar p}
    (hpre : ∀ s : Fin (totalStages m kbar), s.val < t → ω s = ω' s) :
    stageNonDefectiveCandidates m kbar p G ω t = stageNonDefectiveCandidates m kbar p G ω' t := by
  rw [stageNonDefectiveCandidates_def, stageNonDefectiveCandidates_def,
    candidateSet_dependsOn_prefix m kbar p G t ω ω' hpre]

/-- Number $X_t$ of non-defective candidate pairs in $\mathcal{N}_t$ retained at stage `t`. -/
noncomputable def stageRetainedNonDefectiveCount (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m)))
    (t : Fin (totalStages m kbar)) (ω : DesignTrace m kbar p) : ℝ :=
  ∑ e ∈ stageNonDefectiveCandidates m kbar p G ω t.val,
    retentionInd m kbar (stageLevel m kbar t.val) p G e
      (fun u ↦ ω t (u.cast (stageNumBlocks_eq_numBlocks_stageLevel m kbar t.val).symm))

/-- Definitional unfolding of `stageRetainedNonDefectiveCount`. -/
theorem stageRetainedNonDefectiveCount_def (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m)))
    (t : Fin (totalStages m kbar)) (ω : DesignTrace m kbar p) :
    stageRetainedNonDefectiveCount m kbar p G t ω =
      ∑ e ∈ stageNonDefectiveCandidates m kbar p G ω t.val,
        retentionInd m kbar (stageLevel m kbar t.val) p G e
          (fun u ↦ ω t (u.cast (stageNumBlocks_eq_numBlocks_stageLevel m kbar t.val).symm)) := by
  rfl

private lemma stageRetainedNonDefectiveCount_nonneg (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m)))
    (t : Fin (totalStages m kbar)) (ω : DesignTrace m kbar p) :
    0 ≤ stageRetainedNonDefectiveCount m kbar p G t ω := by
  rw [stageRetainedNonDefectiveCount_def]
  exact Finset.sum_nonneg fun e _ ↦ retentionInd_nonneg _ _ _ _ _ e _

private lemma stageRetainedNonDefectiveCount_dependsOn_prefix (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m)))
    (t : Fin (totalStages m kbar)) {ω ω' : DesignTrace m kbar p}
    (hpre : ∀ s : Fin (totalStages m kbar), s.val ≤ t.val → ω s = ω' s) :
    stageRetainedNonDefectiveCount m kbar p G t ω =
      stageRetainedNonDefectiveCount m kbar p G t ω' := by
  rw [stageRetainedNonDefectiveCount_def, stageRetainedNonDefectiveCount_def,
    stageNonDefectiveCandidates_dependsOn_prefix m kbar p G t.val
      (fun s hs ↦ hpre s (le_of_lt hs)),
    hpre t le_rfl]

/-- Stagewise conditional mean $m_t = \mathbb{E}_t[X_t]$ of retained non-defective candidates. -/
noncomputable def stageCondMean (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : Fin (totalStages m kbar))
    (ω : DesignTrace m kbar p) : ℝ :=
  stageCondExp m kbar p t (stageRetainedNonDefectiveCount m kbar p G t) ω

/-- Definitional unfolding of `stageCondMean`. -/
theorem stageCondMean_def (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : Fin (totalStages m kbar))
    (ω : DesignTrace m kbar p) :
    stageCondMean m kbar p G t ω =
      stageCondExp m kbar p t (stageRetainedNonDefectiveCount m kbar p G t) ω := by
  rfl

private lemma stageCondMean_nonneg (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : Fin (totalStages m kbar)) (ω : DesignTrace m kbar p) :
    0 ≤ stageCondMean m kbar p G t ω := by
  rw [stageCondMean_def, stageCondExp_def]
  exact integral_nonneg fun a ↦
    stageRetainedNonDefectiveCount_nonneg m kbar p G t (Function.update ω t a)

private lemma stageCondMean_dependsOn_strictPrefix (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m)))
    (t : Fin (totalStages m kbar)) {ω ω' : DesignTrace m kbar p}
    (hpre : ∀ s : Fin (totalStages m kbar), s.val < t.val → ω s = ω' s) :
    stageCondMean m kbar p G t ω = stageCondMean m kbar p G t ω' := by
  rw [stageCondMean_def, stageCondMean_def]
  exact stageCondExp_dependsOn_prefix t
    (fun _ _ h ↦ stageRetainedNonDefectiveCount_dependsOn_prefix m kbar p G t h) hpre

/-- Centered stage error $\Delta_t = X_t - m_t$ at global stage `t`. -/
noncomputable def stageError (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : Fin (totalStages m kbar))
    (ω : DesignTrace m kbar p) : ℝ :=
  stageRetainedNonDefectiveCount m kbar p G t ω - stageCondMean m kbar p G t ω

/-- Definitional unfolding of `stageError`. -/
theorem stageError_def (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : Fin (totalStages m kbar))
    (ω : DesignTrace m kbar p) :
    stageError m kbar p G t ω =
      stageRetainedNonDefectiveCount m kbar p G t ω - stageCondMean m kbar p G t ω := by
  rfl

private lemma stageError_dependsOn_prefix (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : Fin (totalStages m kbar))
    {ω ω' : DesignTrace m kbar p}
    (hpre : ∀ s : Fin (totalStages m kbar), s.val ≤ t.val → ω s = ω' s) :
    stageError m kbar p G t ω = stageError m kbar p G t ω' := by
  rw [stageError_def, stageError_def,
    stageRetainedNonDefectiveCount_dependsOn_prefix m kbar p G t hpre,
    stageCondMean_dependsOn_strictPrefix m kbar p G t (fun s hs ↦ hpre s (le_of_lt hs))]

private noncomputable def retainedNonDefectiveAtLevel (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m)))
    (t : Fin (totalStages m kbar)) (ω : DesignTrace m kbar p)
    (j : ℕ) (hj : stageNumBlocks m kbar t.val = numBlocks kbar j) : ℝ := by
  classical
  let prev := (candidateSet m kbar p G ω t.val).map
    ⟨Sym2.map (Fin.cast hj), sym2_map_fin_cast_injective _⟩
  exact ∑ e ∈ prev.filter (fun e ↦ ¬ IsDefectiveSym2 m kbar j G e),
    retentionInd m kbar j p G e (fun u ↦ ω t (u.cast hj.symm))

private lemma retainedNonDefectiveAtLevel_congr {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : Fin (totalStages m kbar)) (ω : DesignTrace m kbar p)
    {j₁ j₂ : ℕ} (h : j₁ = j₂)
    (hj₁ : stageNumBlocks m kbar t.val = numBlocks kbar j₁)
    (hj₂ : stageNumBlocks m kbar t.val = numBlocks kbar j₂) :
    retainedNonDefectiveAtLevel m kbar p G t ω j₁ hj₁ =
      retainedNonDefectiveAtLevel m kbar p G t ω j₂ hj₂ := by
  subst h; rfl

private lemma card_retained_le_atLevel {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : Fin (totalStages m kbar)) (ω : DesignTrace m kbar p)
    (j : ℕ) (hj : stageNumBlocks m kbar t.val = numBlocks kbar j)
    (a : AffineFamily (numBlocks kbar j) p) (ha : a = fun u ↦ ω t (u.cast hj.symm))
    [DecidablePred (stageRetainsPair G j a)] :
    (#(((candidateSet m kbar p G ω t.val).map
        ⟨Sym2.map (Fin.cast hj), sym2_map_fin_cast_injective _⟩).filter
        (stageRetainsPair G j a)) : ℝ) ≤
      (defectivePairCount m kbar j G : ℝ) +
        retainedNonDefectiveAtLevel m kbar p G t ω j hj := by
  classical
  let prev := (candidateSet m kbar p G ω t.val).map
    ⟨Sym2.map (Fin.cast hj), sym2_map_fin_cast_injective _⟩
  let R := prev.filter (stageRetainsPair G j a)
  have hunion : R.filter (IsDefectiveSym2 m kbar j G) ∪
      R.filter (fun e ↦ ¬ IsDefectiveSym2 m kbar j G e) = R :=
    Finset.filter_union_filter_not_eq (IsDefectiveSym2 m kbar j G) R
  have hdisj : Disjoint (R.filter (IsDefectiveSym2 m kbar j G))
      (R.filter (fun e ↦ ¬ IsDefectiveSym2 m kbar j G e)) :=
    Finset.disjoint_filter_filter_not R R (IsDefectiveSym2 m kbar j G)
  have hsplit : #R = #(R.filter (IsDefectiveSym2 m kbar j G)) +
      #(R.filter (fun e ↦ ¬ IsDefectiveSym2 m kbar j G e)) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let L_cl : Finset (Sym2 (Fin (numBlocks kbar j))) :=
    @SimpleGraph.edgeFinset (Fin (numBlocks kbar j)) (levelGraph m kbar j G)
      (@SimpleGraph.fintypeEdgeSet (Fin (numBlocks kbar j)) (levelGraph m kbar j G)
        Sym2.instFintype (Classical.decRel (levelGraph m kbar j G).Adj))
  have hL_card : #L_cl = defectivePairCount m kbar j G := rfl
  have hdef_le : #(R.filter (IsDefectiveSym2 m kbar j G)) ≤ defectivePairCount m kbar j G := by
    rw [← hL_card]
    refine Finset.card_le_card fun e he ↦ ?_
    have hdef : IsDefectiveSym2 m kbar j G e := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      rw [isDefectiveSym2_mk] at hdef
      exact (@SimpleGraph.mem_edgeFinset _ (levelGraph m kbar j G) s(u, v) _).mpr hdef
  have hnd_eq : R.filter (fun e ↦ ¬ IsDefectiveSym2 m kbar j G e) =
      (prev.filter (fun e ↦ ¬ IsDefectiveSym2 m kbar j G e)).filter (stageRetainsPair G j a) := by
    ext e; simp only [R, Finset.mem_filter]; tauto
  have hsum : retainedNonDefectiveAtLevel m kbar p G t ω j hj =
      #((prev.filter (fun e ↦ ¬ IsDefectiveSym2 m kbar j G e)).filter
        (stageRetainsPair G j a)) := by
    dsimp only [retainedNonDefectiveAtLevel, prev]
    rw [← ha]
    have hterm : ∀ e ∈ prev.filter (fun e ↦ ¬ IsDefectiveSym2 m kbar j G e),
        retentionInd m kbar j p G e a = if stageRetainsPair G j a e then (1 : ℝ) else 0 := by
      intro e _
      by_cases h : stageRetainsPair G j a e
      · rw [ite_eq_left h, (retentionInd_eq_one_iff m kbar j p G e a).mpr
          ((stageRetainsPair_iff_mem_retentionEvent G a e).mp h)]
      · rw [ite_eq_right h, (retentionInd_eq_zero_iff m kbar j p G e a).mpr
          (fun hm ↦ h ((stageRetainsPair_iff_mem_retentionEvent G a e).mpr hm))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  rw [hsum, ← hnd_eq]
  exact_mod_cast (by omega : #R ≤ defectivePairCount m kbar j G +
    #(R.filter (fun e ↦ ¬ IsDefectiveSym2 m kbar j G e)))

/-- Deterministic one-step candidate recursion: for every stage `t < totalStages m kbar`,
`Z_{t+1} ≤ 6 * (β_t + X_t)`. -/
theorem stageCandidateCount_succ_le {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (hm : baseBlockExp kbar ≤ m)
    (t : Fin (totalStages m kbar)) (ω : DesignTrace m kbar p) :
    (stageCandidateCount m kbar p G ω (t.val + 1) : ℝ) ≤
      6 * ((stageDefectiveBound m kbar G t.val : ℝ) +
        stageRetainedNonDefectiveCount m kbar p G t ω) := by
  classical
  have hX0 : stageRetainedNonDefectiveCount m kbar p G t ω =
      retainedNonDefectiveAtLevel m kbar p G t ω (stageLevel m kbar t.val)
        (stageNumBlocks_eq_numBlocks_stageLevel m kbar t.val) := by
    rw [stageRetainedNonDefectiveCount_def, stageNonDefectiveCandidates_def]; rfl
  by_cases htL : t.val < numLevels m kbar
  · let prev := (candidateSet m kbar p G ω t.val).map
      ⟨Sym2.map (Fin.cast (stageNumBlocks_of_lt htL)), sym2_map_fin_cast_injective _⟩
    let R := prev.filter (stageRetainsPair G t.val (stageNonFinalFamily ω htL))
    have hnext_le : stageCandidateCount m kbar p G ω (t.val + 1) ≤ 6 * #R := by
      rw [stageCandidateCount_def]
      have hinj : #((candidateSet m kbar p G ω (t.val + 1)).map
          ⟨Sym2.map (Fin.cast (stageNumBlocks_succ_of_lt htL)),
            sym2_map_fin_cast_injective _⟩) ≤ #(R.biUnion (childrenPairs kbar t.val)) := by
        refine Finset.card_le_card fun c hc ↦ ?_
        rcases Finset.mem_map.mp hc with ⟨e', he', rfl⟩
        rcases (mem_candidateSet_succ_of_lt htL).mp he' with ⟨e, he, hret, hchild⟩
        exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr
          ⟨Finset.mem_map.mpr ⟨e, he, rfl⟩, hret⟩, hchild⟩
      rw [Finset.card_map] at hinj
      calc #(candidateSet m kbar p G ω (t.val + 1))
          ≤ #(R.biUnion (childrenPairs kbar t.val)) := hinj
        _ ≤ ∑ e ∈ R, #(childrenPairs kbar t.val e) := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ R, 6 := Finset.sum_le_sum fun e _ ↦ card_childrenPairs_le kbar t.val e
        _ = 6 * #R := by simp [Nat.mul_comm]
    have hR_le := card_retained_le_atLevel G t ω t.val (stageNumBlocks_of_lt htL)
      (stageNonFinalFamily ω htL) (by funext u; rw [stageNonFinalFamily_def])
    have hX_eq : stageRetainedNonDefectiveCount m kbar p G t ω =
        retainedNonDefectiveAtLevel m kbar p G t ω t.val (stageNumBlocks_of_lt htL) :=
      hX0.trans (retainedNonDefectiveAtLevel_congr G t ω (stageLevel_of_lt htL) _ _)
    have hβ_eq : stageDefectiveBound m kbar G t.val = defectivePairCount m kbar t.val G := by
      rw [stageDefectiveBound_def, ite_eq_left htL]
    have h6 : (stageCandidateCount m kbar p G ω (t.val + 1) : ℝ) ≤ 6 * (#R : ℝ) := by
      exact_mod_cast hnext_le
    rw [hβ_eq, hX_eq]; linarith
  · have htL' : numLevels m kbar ≤ t.val := le_of_not_gt htL
    let L := numLevels m kbar
    let prev := (candidateSet m kbar p G ω t.val).map
      ⟨Sym2.map (Fin.cast (stageNumBlocks_of_le htL')), sym2_map_fin_cast_injective _⟩
    let R := prev.filter (stageRetainsPair G L (stageFinalFamily ω htL' t.isLt))
    have hnext_le : stageCandidateCount m kbar p G ω (t.val + 1) ≤ 6 * #R := by
      rw [stageCandidateCount_def]
      have hinj : #((candidateSet m kbar p G ω (t.val + 1)).map
          ⟨Sym2.map (Fin.cast (stageNumBlocks_of_le (Nat.le_succ_of_le htL'))),
            sym2_map_fin_cast_injective _⟩) ≤ #R := by
        refine Finset.card_le_card fun c hc ↦ ?_
        rcases Finset.mem_map.mp hc with ⟨e', he', rfl⟩
        rcases (mem_candidateSet_succ_of_le htL' t.isLt).mp he' with ⟨e, he, hret, heq⟩
        dsimp only [Function.Embedding.coeFn_mk]
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨e, he, rfl⟩, hret⟩
      rw [Finset.card_map] at hinj; omega
    have hR_le := card_retained_le_atLevel G t ω L (stageNumBlocks_of_le htL')
      (stageFinalFamily ω htL' t.isLt) (by funext u; rw [stageFinalFamily_def])
    have hX_eq : stageRetainedNonDefectiveCount m kbar p G t ω =
        retainedNonDefectiveAtLevel m kbar p G t ω L (stageNumBlocks_of_le htL') :=
      hX0.trans (retainedNonDefectiveAtLevel_congr G t ω (stageLevel_of_le htL') _ _)
    have hβ_eq : stageDefectiveBound m kbar G t.val = defectivePairCount m kbar L G := by
      rw [stageDefectiveBound_def, ite_eq_right htL, defectivePairCount_numLevels G hm]
    have h6 : (stageCandidateCount m kbar p G ω (t.val + 1) : ℝ) ≤ 6 * (#R : ℝ) := by
      exact_mod_cast hnext_le
    rw [hβ_eq, hX_eq]; linarith

private lemma integral_affineFamily_cast {g₁ g₂ p : ℕ} [Fact (Nat.Prime p)]
    (h : g₁ = g₂) (f : AffineFamily g₂ p → ℝ) :
    ∫ a, f (fun u ↦ a (u.cast h.symm)) ∂(affineFamilyMeasure g₁ p) =
      ∫ b, f b ∂(affineFamilyMeasure g₂ p) := by
  subst h; rfl

/-- Stagewise conditional mean bound: for every typical graph `G` with `ε ≤ 1`, `1 ≤ kbar`,
`baseBlockExp kbar ≤ m`, and `p = designPrime kbar`, one has $m_t \le Z_t / 24$. -/
theorem stageCondMean_le {m : ℕ} {q ε kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar)
    (hm : baseBlockExp kbar ≤ m) (hp : p = designPrime kbar)
    (t : Fin (totalStages m kbar)) (ω : DesignTrace m kbar p) :
    stageCondMean m kbar p G t ω ≤ (stageCandidateCount m kbar p G ω t.val : ℝ) / 24 := by
  let j := stageLevel m kbar t.val
  let N := stageNonDefectiveCandidates m kbar p G ω t.val
  have heq_g : stageNumBlocks m kbar t.val = numBlocks kbar j :=
    stageNumBlocks_eq_numBlocks_stageLevel m kbar t.val
  have hint_eq : stageCondMean m kbar p G t ω =
      ∫ b, (∑ e ∈ N, retentionInd m kbar j p G e b)
        ∂(affineFamilyMeasure (numBlocks kbar j) p) := by
    rw [stageCondMean_def, stageCondExp_def]
    have hcongr :
        (fun a : AffineFamily (stageNumBlocks m kbar t.val) p ↦
          stageRetainedNonDefectiveCount m kbar p G t (Function.update ω t a)) =
        fun a ↦ ∑ e ∈ N, retentionInd m kbar j p G e (fun u ↦ a (u.cast heq_g.symm)) := by
      funext a
      rw [stageRetainedNonDefectiveCount_def,
        stageNonDefectiveCandidates_dependsOn_prefix m kbar p G t.val
          (fun _ hs ↦ update_eq_of_lt ω hs a), Function.update_self]
    rw [hcongr]
    exact integral_affineFamily_cast heq_g (fun b ↦ ∑ e ∈ N, retentionInd m kbar j p G e b)
  rw [hint_eq]
  have hmean := stage_nondefective_mean_le hG hε hkbar hk hm
    (stageLevel_le_numLevels m kbar t.val) hp N
    (stageNonDefectiveCandidates_not_isDiag m kbar p G ω t.val)
    (stageNonDefectiveCandidates_not_defective m kbar p G ω t.val)
  have hcard : (#N : ℝ) ≤ (stageCandidateCount m kbar p G ω t.val : ℝ) := by
    exact_mod_cast card_stageNonDefectiveCandidates_le m kbar p G ω t.val
  linarith

/-- The centered stage error has stagewise conditional expectation zero:
$\mathbb{E}_t[\Delta_t] = 0$. -/
@[simp]
theorem stageCondExp_stageError_eq_zero (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : Fin (totalStages m kbar))
    (ω : DesignTrace m kbar p) :
    stageCondExp m kbar p t (stageError m kbar p G t) ω = 0 := by
  have hm_const :
      stageCondExp m kbar p t (stageCondMean m kbar p G t) ω = stageCondMean m kbar p G t ω := by
    rw [stageCondExp_def]
    have hcongr : (fun a ↦ stageCondMean m kbar p G t (Function.update ω t a)) =
        fun _ ↦ stageCondMean m kbar p G t ω := by
      funext a; rw [stageCondMean_def, stageCondExp_update_self, ← stageCondMean_def]
    rw [hcongr, integral_const, probReal_univ, one_smul]
  have hsub := stageCondExp_sub m kbar p t
    (stageRetainedNonDefectiveCount m kbar p G t) (stageCondMean m kbar p G t) ω
  have herr_fn : stageError m kbar p G t =
      fun ω' ↦ stageRetainedNonDefectiveCount m kbar p G t ω' - stageCondMean m kbar p G t ω' :=
    funext fun ω' ↦ stageError_def m kbar p G t ω'
  rw [herr_fn, hsub, hm_const, ← stageCondMean_def, sub_self]

/-- Stagewise conditional second moment bound for the centered stage error:
$\mathbb{E}_t[\Delta_t^2] \le Z_t + \frac{7}{p} Z_t^2$. -/
theorem stageCondExp_stageError_sq_le (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : Fin (totalStages m kbar))
    (ω : DesignTrace m kbar p) :
    stageCondExp m kbar p t (fun ω' ↦ (stageError m kbar p G t ω') ^ 2) ω ≤
      (stageCandidateCount m kbar p G ω t.val : ℝ) +
        (7 / (p : ℝ)) * (stageCandidateCount m kbar p G ω t.val : ℝ) ^ 2 := by
  let j := stageLevel m kbar t.val
  let N := stageNonDefectiveCandidates m kbar p G ω t.val
  let F : AffineFamily (numBlocks kbar j) p → ℝ := fun b ↦ ∑ e ∈ N, retentionInd m kbar j p G e b
  have heq_g : stageNumBlocks m kbar t.val = numBlocks kbar j :=
    stageNumBlocks_eq_numBlocks_stageLevel m kbar t.val
  have hm_eq : stageCondMean m kbar p G t ω =
      ∫ b, F b ∂(affineFamilyMeasure (numBlocks kbar j) p) := by
    rw [stageCondMean_def, stageCondExp_def]
    have hcongr :
        (fun a : AffineFamily (stageNumBlocks m kbar t.val) p ↦
          stageRetainedNonDefectiveCount m kbar p G t (Function.update ω t a)) =
        fun a ↦ F (fun u ↦ a (u.cast heq_g.symm)) := by
      funext a
      rw [stageRetainedNonDefectiveCount_def,
        stageNonDefectiveCandidates_dependsOn_prefix m kbar p G t.val
          (fun _ hs ↦ update_eq_of_lt ω hs a), Function.update_self]
    rw [hcongr]; exact integral_affineFamily_cast heq_g F
  have hvar_eq : stageCondExp m kbar p t (fun ω' ↦ (stageError m kbar p G t ω') ^ 2) ω =
      Var[F; affineFamilyMeasure (numBlocks kbar j) p] := by
    rw [stageCondExp_def]
    have hcongr :
        (fun a : AffineFamily (stageNumBlocks m kbar t.val) p ↦
          (stageError m kbar p G t (Function.update ω t a)) ^ 2) =
        fun a ↦ (F (fun u ↦ a (u.cast heq_g.symm)) -
          ∫ b, F b ∂(affineFamilyMeasure (numBlocks kbar j) p)) ^ 2 := by
      funext a
      rw [stageError_def, stageCondMean_def, stageCondExp_update_self, ← stageCondMean_def, hm_eq,
        stageRetainedNonDefectiveCount_def,
        stageNonDefectiveCandidates_dependsOn_prefix m kbar p G t.val
          (fun _ hs ↦ update_eq_of_lt ω hs a), Function.update_self]
    rw [hcongr, integral_affineFamily_cast heq_g
        (fun b ↦ (F b - ∫ b', F b' ∂(affineFamilyMeasure (numBlocks kbar j) p)) ^ 2),
      variance_eq_integral (measurable_of_finite F).aemeasurable]
  rw [hvar_eq]
  have hvar_le : Var[F; affineFamilyMeasure (numBlocks kbar j) p] ≤
      (#N : ℝ) + (7 / (p : ℝ)) * (#N : ℝ) ^ 2 :=
    stage_nondefective_variance_le G N (stageNonDefectiveCandidates_not_isDiag m kbar p G ω t.val)
  have hcard : (#N : ℝ) ≤ (stageCandidateCount m kbar p G ω t.val : ℝ) := by
    exact_mod_cast card_stageNonDefectiveCandidates_le m kbar p G ω t.val
  have hcard_nn : 0 ≤ (#N : ℝ) := Nat.cast_nonneg _
  have h7p_nn : (0 : ℝ) ≤ 7 / (p : ℝ) := by positivity
  have hsq : (#N : ℝ) ^ 2 ≤ (stageCandidateCount m kbar p G ω t.val : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Centered one-step candidate recursion: for every typical graph `G`,
$Z_{t+1} \le 6 \beta_t + \frac{1}{4} Z_t + 6 \Delta_t$. -/
theorem stageCandidateCount_succ_le_centered {m : ℕ} {q ε kbar : ℝ} {p : ℕ}
    [Fact (Nat.Prime p)] {G : SimpleGraph (Fin (2 ^ m))}
    (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar)
    (hm : baseBlockExp kbar ≤ m) (hp : p = designPrime kbar)
    (t : Fin (totalStages m kbar)) (ω : DesignTrace m kbar p) :
    (stageCandidateCount m kbar p G ω (t.val + 1) : ℝ) ≤
      6 * (stageDefectiveBound m kbar G t.val : ℝ) +
        (1 / 4 : ℝ) * (stageCandidateCount m kbar p G ω t.val : ℝ) +
        6 * stageError m kbar p G t ω := by
  have hstep := stageCandidateCount_succ_le G hm t ω
  have hmean := stageCondMean_le hG hε hkbar hk hm hp t ω
  have herr := stageError_def m kbar p G t ω
  linarith

/-! ### Global First Moment, Second Moment, Orthogonality, and Total Workload Tail -/

private lemma one_le_m_of_one_le_kbar {m : ℕ} {q kbar : ℝ}
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar) : 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp at hkbar; linarith
  · exact hm_pos

/-- Global first-moment bound on stage candidate counts: for every typical graph `G` with `ε ≤ 1`,
`1 ≤ kbar`, `baseBlockExp kbar ≤ m`, and `p = designPrime kbar`, the summed expected candidate
counts satisfy $\sum_{t=0}^M \mathbb{E}[Z_t] \le \frac{4}{3}(Z_0 + 6A) \le \frac{176}{3}\bar{k}m$.
-/
theorem sum_expectation_stageCandidateCount_le {m : ℕ} {q ε kbar : ℝ} {p : ℕ}
    [Fact (Nat.Prime p)] {G : SimpleGraph (Fin (2 ^ m))}
    (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar)
    (hm : baseBlockExp kbar ≤ m) (hp : p = designPrime kbar) :
    (∑ t ∈ Finset.range (totalStages m kbar + 1),
        ∫ ω, (stageCandidateCount m kbar p G ω t : ℝ) ∂(designTraceMeasure m kbar p)) ≤
      (4 / 3 : ℝ) * (((numBlocks kbar 0).choose 2 : ℝ) +
        6 * (totalDefectiveBound m kbar G : ℝ)) ∧
    (4 / 3 : ℝ) * (((numBlocks kbar 0).choose 2 : ℝ) +
        6 * (totalDefectiveBound m kbar G : ℝ)) ≤
      (176 / 3 : ℝ) * kbar * (m : ℝ) := by
  let P := designTraceMeasure m kbar p
  let M := totalStages m kbar
  let E : ℕ → ℝ := fun t ↦ ∫ ω, (stageCandidateCount m kbar p G ω t : ℝ) ∂P
  have hE0 : E 0 = ((numBlocks kbar 0).choose 2 : ℝ) := by
    dsimp only [E]
    have hcongr : (fun ω : DesignTrace m kbar p ↦ (stageCandidateCount m kbar p G ω 0 : ℝ)) =
        fun _ ↦ ((numBlocks kbar 0).choose 2 : ℝ) := funext fun ω ↦ by rw [stageCandidateCount_zero]
    rw [hcongr, integral_const, probReal_univ, one_smul]
  have hstep : ∀ t ∈ Finset.range M,
      E (t + 1) ≤ 6 * (stageDefectiveBound m kbar G t : ℝ) + (1 / 4 : ℝ) * E t := by
    intro t ht
    let tFin : Fin M := ⟨t, Finset.mem_range.mp ht⟩
    have herr0 : ∫ ω, stageError m kbar p G tFin ω ∂P = 0 := by
      rw [← expectation_stageCondExp_eq m kbar p tFin]; simp
    have hint := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite
      (stageCandidateCount_succ_le_centered hG hε hkbar hk hm hp tFin)
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      herr0, mul_zero, add_zero] at hint
    exact hint
  set B₁ := ∑ t ∈ Finset.range (M + 1), E t
  have hsplit_succ' : B₁ = (∑ t ∈ Finset.range M, E (t + 1)) + E 0 := Finset.sum_range_succ' E M
  have hsplit_succ : B₁ = (∑ t ∈ Finset.range M, E t) + E M := Finset.sum_range_succ E M
  have hEM_nn : 0 ≤ E M := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hsum_step : (∑ t ∈ Finset.range M, E (t + 1)) ≤
      6 * (totalDefectiveBound m kbar G : ℝ) + (1 / 4 : ℝ) * (∑ t ∈ Finset.range M, E t) := by
    calc ∑ t ∈ Finset.range M, E (t + 1)
        ≤ ∑ t ∈ Finset.range M,
            (6 * (stageDefectiveBound m kbar G t : ℝ) + (1 / 4 : ℝ) * E t) :=
          Finset.sum_le_sum hstep
      _ = 6 * (totalDefectiveBound m kbar G : ℝ) + (1 / 4 : ℝ) * (∑ t ∈ Finset.range M, E t) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            totalDefectiveBound_def, Nat.cast_sum]
  refine ⟨by linarith, ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast one_le_m_of_one_le_kbar hkbar hk
  have hZ0_lt : ((numBlocks kbar 0).choose 2 : ℝ) < 2 * kbar := choose_two_numBlocks_zero_lt hk
  have hZ0_le : ((numBlocks kbar 0).choose 2 : ℝ) ≤ 2 * kbar * (m : ℝ) := by nlinarith
  have hA_le := totalDefectiveBound_le_of_isTypicalGraph hG hε hkbar hm
  linarith

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, (f i) ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Global second-moment bound on stage candidate counts: for every typical graph `G` with `ε ≤ 1`,
`1 ≤ kbar`, `baseBlockExp kbar ≤ m`, and `p = designPrime kbar`,
$\sum_{t=0}^M \mathbb{E}[Z_t^2] \le 3456 (Z_0^2 + A^2 + M)$. -/
theorem sum_expectation_stageCandidateCount_sq_le {m : ℕ} {q ε kbar : ℝ} {p : ℕ}
    [Fact (Nat.Prime p)] {G : SimpleGraph (Fin (2 ^ m))}
    (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar)
    (hm : baseBlockExp kbar ≤ m) (hp : p = designPrime kbar) :
    (∑ t ∈ Finset.range (totalStages m kbar + 1),
        ∫ ω, ((stageCandidateCount m kbar p G ω t : ℝ) ^ 2) ∂(designTraceMeasure m kbar p)) ≤
      3456 * (((numBlocks kbar 0).choose 2 : ℝ) ^ 2 +
        (totalDefectiveBound m kbar G : ℝ) ^ 2 + (totalStages m kbar : ℝ)) := by
  let P := designTraceMeasure m kbar p
  let M := totalStages m kbar
  let E2 : ℕ → ℝ := fun t ↦ ∫ ω, ((stageCandidateCount m kbar p G ω t : ℝ) ^ 2) ∂P
  have hp_ge : (2000 : ℝ) ≤ (p : ℝ) := by
    have hge := designPrime_ge kbar
    have hc : (C1Const : ℝ) = 2000 := rfl
    have hsqrt_ge : 1 ≤ √kbar := Real.one_le_sqrt.mpr hk
    rw [hc] at hge; rw [hp]; nlinarith
  have h252_p : 252 / (p : ℝ) ≤ 3 / 16 := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ)) (by norm_num)]; linarith
  have hE2_0 : E2 0 = ((numBlocks kbar 0).choose 2 : ℝ) ^ 2 := by
    dsimp only [E2]
    have hcongr : (fun ω : DesignTrace m kbar p ↦ ((stageCandidateCount m kbar p G ω 0 : ℝ) ^ 2)) =
        fun _ ↦ ((numBlocks kbar 0).choose 2 : ℝ) ^ 2 :=
      funext fun ω ↦ by rw [stageCandidateCount_zero]
    rw [hcongr, integral_const, probReal_univ, one_smul]
  have hstep : ∀ t ∈ Finset.range M,
      E2 (t + 1) ≤ (1 / 2 : ℝ) * E2 t + 1728 * ((stageDefectiveBound m kbar G t : ℝ) ^ 2 + 1) := by
    intro t ht
    let tFin : Fin M := ⟨t, Finset.mem_range.mp ht⟩
    set β := (stageDefectiveBound m kbar G t : ℝ)
    have hcond_le : ∀ ω : DesignTrace m kbar p,
        stageCondExp m kbar p tFin
          (fun ω' ↦ ((stageCandidateCount m kbar p G ω' (t + 1) : ℝ) ^ 2)) ω ≤
        (1 / 2 : ℝ) * ((stageCandidateCount m kbar p G ω t : ℝ) ^ 2) + 1728 * (β ^ 2 + 1) := by
      intro ω
      set z := (stageCandidateCount m kbar p G ω t : ℝ)
      set mt := stageCondMean m kbar p G tFin ω
      have hsq_pt : ∀ a,
          ((stageCandidateCount m kbar p G (Function.update ω tFin a) (t + 1) : ℝ) ^ 2) ≤
          36 * ((β + mt) ^ 2 + 2 * (β + mt) *
            stageError m kbar p G tFin (Function.update ω tFin a) +
            (stageError m kbar p G tFin (Function.update ω tFin a)) ^ 2) := by
        intro a
        have h1 := stageCandidateCount_succ_le G hm tFin (Function.update ω tFin a)
        have hZ_nn : 0 ≤ (stageCandidateCount m kbar p G (Function.update ω tFin a) (t + 1) : ℝ) :=
          Nat.cast_nonneg _
        have hm_upd : stageCondMean m kbar p G tFin (Function.update ω tFin a) = mt := by
          rw [stageCondMean_def, stageCondExp_update_self, ← stageCondMean_def]
        have herr_upd := stageError_def m kbar p G tFin (Function.update ω tFin a)
        rw [hm_upd] at herr_upd
        have hX_eq : stageRetainedNonDefectiveCount m kbar p G tFin (Function.update ω tFin a) =
            mt + stageError m kbar p G tFin (Function.update ω tFin a) := by linarith
        rw [hX_eq] at h1; nlinarith
      have hcond1 := stageCondExp_mono tFin
        (fun ω' ↦ ((stageCandidateCount m kbar p G ω' (t + 1) : ℝ) ^ 2))
        (fun ω' ↦ 36 * ((β + mt) ^ 2 + 2 * (β + mt) * stageError m kbar p G tFin ω' +
          (stageError m kbar p G tFin ω') ^ 2)) hsq_pt
      rw [stageCondExp_const_mul, stageCondExp_add, stageCondExp_add, stageCondExp_const,
        stageCondExp_const_mul, stageCondExp_stageError_eq_zero, mul_zero, add_zero] at hcond1
      have hvar : stageCondExp m kbar p tFin (fun ω' ↦ (stageError m kbar p G tFin ω') ^ 2) ω ≤
          z + (7 / (p : ℝ)) * z ^ 2 := stageCondExp_stageError_sq_le m kbar p G tFin ω
      have hmt_le : mt ≤ z / 24 := stageCondMean_le hG hε hkbar hk hm hp tFin ω
      have hmt_nn : 0 ≤ mt := stageCondMean_nonneg m kbar p G tFin ω
      have hβ_nn : 0 ≤ β := Nat.cast_nonneg _
      have hz_nn : 0 ≤ z := Nat.cast_nonneg _
      have h36var : 36 * stageCondExp m kbar p tFin
          (fun ω' ↦ (stageError m kbar p G tFin ω') ^ 2) ω ≤
          36 * z + (252 / (p : ℝ)) * z ^ 2 := by
        calc 36 * stageCondExp m kbar p tFin (fun ω' ↦ (stageError m kbar p G tFin ω') ^ 2) ω
            ≤ 36 * (z + (7 / (p : ℝ)) * z ^ 2) := mul_le_mul_of_nonneg_left hvar (by norm_num)
          _ = 36 * z + (252 / (p : ℝ)) * z ^ 2 := by ring
      have hquad1 : 36 * (β + mt) ^ 2 ≤ 72 * β ^ 2 + (1 / 8 : ℝ) * z ^ 2 := by
        have hbm : (β + mt) ^ 2 ≤ (β + z / 24) ^ 2 := by nlinarith
        have h2sq : (β + z / 24) ^ 2 ≤ 2 * β ^ 2 + 2 * (z / 24) ^ 2 := by
          nlinarith [sq_nonneg (β - z / 24)]
        linarith
      have hquad2 : (252 / (p : ℝ)) * z ^ 2 ≤ (3 / 16 : ℝ) * z ^ 2 :=
        mul_le_mul_of_nonneg_right h252_p (sq_nonneg z)
      have hquad3 : 36 * z ≤ (3 / 16 : ℝ) * z ^ 2 + 1728 := by nlinarith [sq_nonneg (z - 96)]
      linarith [sq_nonneg β]
    calc E2 (t + 1)
        = ∫ ω, stageCondExp m kbar p tFin
            (fun ω' ↦ ((stageCandidateCount m kbar p G ω' (t + 1) : ℝ) ^ 2)) ω ∂P :=
          (expectation_stageCondExp_eq m kbar p tFin _).symm
      _ ≤ ∫ ω, ((1 / 2 : ℝ) * ((stageCandidateCount m kbar p G ω t : ℝ) ^ 2) +
            1728 * (β ^ 2 + 1)) ∂P :=
          integral_mono Integrable.of_finite Integrable.of_finite hcond_le
      _ = (1 / 2 : ℝ) * E2 t + 1728 * (β ^ 2 + 1) := by
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
            integral_const, probReal_univ, one_smul]
  set B₂ := ∑ t ∈ Finset.range (M + 1), E2 t
  have hsplit_succ' : B₂ = (∑ t ∈ Finset.range M, E2 (t + 1)) + E2 0 := Finset.sum_range_succ' E2 M
  have hsplit_succ : B₂ = (∑ t ∈ Finset.range M, E2 t) + E2 M := Finset.sum_range_succ E2 M
  have hE2M_nn : 0 ≤ E2 M := integral_nonneg fun _ ↦ sq_nonneg _
  have hβ_sq_le : (∑ t ∈ Finset.range M, (stageDefectiveBound m kbar G t : ℝ) ^ 2) ≤
      (totalDefectiveBound m kbar G : ℝ) ^ 2 := by
    calc ∑ t ∈ Finset.range M, (stageDefectiveBound m kbar G t : ℝ) ^ 2
        ≤ (∑ t ∈ Finset.range M, (stageDefectiveBound m kbar G t : ℝ)) ^ 2 :=
          sum_sq_le_sq_sum_of_nonneg _ _ (fun _ _ ↦ Nat.cast_nonneg _)
      _ = (totalDefectiveBound m kbar G : ℝ) ^ 2 := by rw [totalDefectiveBound_def, Nat.cast_sum]
  have hsum_step : (∑ t ∈ Finset.range M, E2 (t + 1)) ≤
      (1 / 2 : ℝ) * (∑ t ∈ Finset.range M, E2 t) +
        1728 * ((totalDefectiveBound m kbar G : ℝ) ^ 2 + (M : ℝ)) := by
    calc ∑ t ∈ Finset.range M, E2 (t + 1)
        ≤ ∑ t ∈ Finset.range M,
            ((1 / 2 : ℝ) * E2 t + 1728 * ((stageDefectiveBound m kbar G t : ℝ) ^ 2 + 1)) :=
          Finset.sum_le_sum hstep
      _ = (1 / 2 : ℝ) * (∑ t ∈ Finset.range M, E2 t) + 1728 *
            ((∑ t ∈ Finset.range M, (stageDefectiveBound m kbar G t : ℝ) ^ 2) + (M : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ (1 / 2 : ℝ) * (∑ t ∈ Finset.range M, E2 t) +
            1728 * ((totalDefectiveBound m kbar G : ℝ) ^ 2 + (M : ℝ)) := by linarith
  have hZ0_sq_nn : 0 ≤ ((numBlocks kbar 0).choose 2 : ℝ) ^ 2 := sq_nonneg _
  linarith

/-- Martingale-difference orthogonality of centered stage errors: for `s.val < t.val`,
$\mathbb{E}[\Delta_s \Delta_t] = 0$. -/
theorem expectation_stageError_mul_eq_zero (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) {s t : Fin (totalStages m kbar)} (hst : s.val < t.val) :
    ∫ ω, stageError m kbar p G s ω * stageError m kbar p G t ω
      ∂(designTraceMeasure m kbar p) = 0 := by
  rw [← expectation_stageCondExp_eq m kbar p t]
  have hcond_zero : ∀ ω : DesignTrace m kbar p,
      stageCondExp m kbar p t
        (fun ω' ↦ stageError m kbar p G s ω' * stageError m kbar p G t ω') ω = 0 := by
    intro ω; rw [stageCondExp_def]
    have hcongr : (fun a ↦ stageError m kbar p G s (Function.update ω t a) *
          stageError m kbar p G t (Function.update ω t a)) =
        fun a ↦ stageError m kbar p G s ω * stageError m kbar p G t (Function.update ω t a) := by
      funext a; congr 1
      exact stageError_dependsOn_prefix m kbar p G s fun _ hu ↦
        update_eq_of_lt ω (lt_of_le_of_lt hu hst) a
    rw [hcongr, integral_const_mul, ← stageCondExp_def, stageCondExp_stageError_eq_zero, mul_zero]
  simp [hcond_zero]

/-- Cumulative centered stage error $S = \sum_{t=0}^{M-1} \Delta_t$. -/
noncomputable def totalStageError (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) : ℝ :=
  ∑ t : Fin (totalStages m kbar), stageError m kbar p G t ω

/-- Definitional unfolding of `totalStageError`. -/
theorem totalStageError_def (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    totalStageError m kbar p G ω =
      ∑ t : Fin (totalStages m kbar), stageError m kbar p G t ω := by
  rfl

/-- Zero-mean and Pythagorean second-moment identities for `totalStageError`:
$\mathbb{E}[S] = 0$ and $\mathbb{E}[S^2] = \sum_{t=0}^{M-1} \mathbb{E}[\Delta_t^2]$. -/
theorem sum_stageError_mean_and_sq (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) :
    ∫ ω, totalStageError m kbar p G ω ∂(designTraceMeasure m kbar p) = 0 ∧
    ∫ ω, (totalStageError m kbar p G ω) ^ 2 ∂(designTraceMeasure m kbar p) =
      ∑ t : Fin (totalStages m kbar),
        ∫ ω, (stageError m kbar p G t ω) ^ 2 ∂(designTraceMeasure m kbar p) := by
  let P := designTraceMeasure m kbar p
  constructor
  · have hfn : totalStageError m kbar p G =
        fun ω ↦ ∑ t ∈ Finset.univ, stageError m kbar p G t ω :=
      funext fun ω ↦ totalStageError_def m kbar p G ω
    rw [hfn, integral_finset_sum_finite P Finset.univ]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [← expectation_stageCondExp_eq m kbar p t]; simp
  · have hsq_expand : (fun ω ↦ (totalStageError m kbar p G ω) ^ 2) =
        fun ω ↦ ∑ s ∈ Finset.univ, ∑ t ∈ Finset.univ,
          stageError m kbar p G s ω * stageError m kbar p G t ω := by
      funext ω; rw [totalStageError_def, sq, Finset.sum_mul_sum]
    rw [hsq_expand, integral_finset_sum_finite P Finset.univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finset_sum_finite P Finset.univ]
    have hdiag : ∀ t : Fin (totalStages m kbar),
        ∫ ω, stageError m kbar p G s ω * stageError m kbar p G t ω ∂P =
          if t = s then ∫ ω, (stageError m kbar p G s ω) ^ 2 ∂P else 0 := by
      intro t
      by_cases hts : t = s
      · subst hts; simp [sq]
      · rw [ite_eq_right hts]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hts) with hlt | hgt
        · have hcomm : (fun ω ↦ stageError m kbar p G s ω * stageError m kbar p G t ω) =
              fun ω ↦ stageError m kbar p G t ω * stageError m kbar p G s ω := by funext ω; ring
          rw [hcomm]; exact expectation_stageError_mul_eq_zero m kbar p G hlt
        · exact expectation_stageError_mul_eq_zero m kbar p G hgt
    rw [Finset.sum_congr rfl (fun t _ ↦ hdiag t)]; simp [P]

/-- Explicit constant $C_3 = 88$ in the global workload threshold $C_3 \bar{k} m$. -/
def workloadConstC3 : ℝ := 88

/-- Definitional unfolding of `workloadConstC3`. -/
theorem workloadConstC3_def : workloadConstC3 = 88 := by
  rfl

/-- `workloadConstC3` is strictly positive. -/
theorem workloadConstC3_pos : 0 < workloadConstC3 := by
  rw [workloadConstC3_def]; norm_num

/-- Explicit constant $C_4 = 96000$ in the Chebyshev workload tail bound. -/
def workloadConstC4 : ℝ := 96000

/-- Definitional unfolding of `workloadConstC4`. -/
theorem workloadConstC4_def : workloadConstC4 = 96000 := by
  rfl

/-- `workloadConstC4` is strictly positive. -/
theorem workloadConstC4_pos : 0 < workloadConstC4 := by
  rw [workloadConstC4_def]; norm_num

/-- Pointwise workload tail bound for every fixed `ε`-typical graph `G`:
$\mathbb{P}[W > C_3 \bar{k} m] \le C_4 \left(\frac{1}{\bar{k} m} + \frac{1}{p} +
\frac{M}{p \bar{k}^2 m^2}\right)$. -/
theorem prob_totalWorkload_gt_le {m : ℕ} {q ε kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar)
    (hm : baseBlockExp kbar ≤ m) (hp : p = designPrime kbar) :
    (designTraceMeasure m kbar p).real
        {ω | workloadConstC3 * kbar * (m : ℝ) < (totalWorkload m kbar p G ω : ℝ)} ≤
      workloadConstC4 *
        (1 / (kbar * (m : ℝ)) + 1 / (p : ℝ) +
          (totalStages m kbar : ℝ) / ((p : ℝ) * kbar ^ 2 * (m : ℝ) ^ 2)) := by
  let P := designTraceMeasure m kbar p
  let M := totalStages m kbar
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast one_le_m_of_one_le_kbar hkbar hk
  have hkm_pos : 0 < kbar * (m : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hW_decomp : ∀ ω : DesignTrace m kbar p,
      (3 / 4 : ℝ) * (totalWorkload m kbar p G ω : ℝ) ≤
        ((numBlocks kbar 0).choose 2 : ℝ) + 6 * (totalDefectiveBound m kbar G : ℝ) +
          6 * totalStageError m kbar p G ω := by
    intro ω
    let Z : ℕ → ℝ := fun t ↦ (stageCandidateCount m kbar p G ω t : ℝ)
    have hW_eq : (totalWorkload m kbar p G ω : ℝ) = ∑ t ∈ Finset.range (M + 1), Z t := by
      rw [totalWorkload_def, Nat.cast_sum]
    have hsplit1 : (∑ t ∈ Finset.range (M + 1), Z t) = (∑ t ∈ Finset.range M, Z (t + 1)) + Z 0 :=
      Finset.sum_range_succ' Z M
    have hsplit2 : (∑ t ∈ Finset.range (M + 1), Z t) = (∑ t ∈ Finset.range M, Z t) + Z M :=
      Finset.sum_range_succ Z M
    have hZ0 : Z 0 = ((numBlocks kbar 0).choose 2 : ℝ) := by
      dsimp only [Z]; rw [stageCandidateCount_zero]
    have hZM_nn : 0 ≤ Z M := Nat.cast_nonneg _
    have hsum_rec : (∑ t ∈ Finset.range M, Z (t + 1)) ≤
        6 * (totalDefectiveBound m kbar G : ℝ) + (1 / 4 : ℝ) * (∑ t ∈ Finset.range M, Z t) +
          6 * totalStageError m kbar p G ω := by
      rw [← Fin.sum_univ_eq_sum_range (fun t ↦ Z (t + 1)) M]
      calc ∑ t : Fin M, Z (t.val + 1)
          ≤ ∑ t : Fin M, (6 * (stageDefectiveBound m kbar G t.val : ℝ) +
              (1 / 4 : ℝ) * Z t.val + 6 * stageError m kbar p G t ω) :=
            Finset.sum_le_sum fun t _ ↦
              stageCandidateCount_succ_le_centered hG hε hkbar hk hm hp t ω
        _ = 6 * (∑ t : Fin M, (stageDefectiveBound m kbar G t.val : ℝ)) +
              (1 / 4 : ℝ) * (∑ t : Fin M, Z t.val) +
              6 * (∑ t : Fin M, stageError m kbar p G t ω) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 6 * (totalDefectiveBound m kbar G : ℝ) + (1 / 4 : ℝ) * (∑ t ∈ Finset.range M, Z t) +
              6 * totalStageError m kbar p G ω := by
            rw [Fin.sum_univ_eq_sum_range (fun s ↦ (stageDefectiveBound m kbar G s : ℝ)) M,
              Fin.sum_univ_eq_sum_range Z M, totalDefectiveBound_def, Nat.cast_sum,
              totalStageError_def]
    linarith
  have hZ0_lt : ((numBlocks kbar 0).choose 2 : ℝ) < 2 * kbar := choose_two_numBlocks_zero_lt hk
  have hZ0_le : ((numBlocks kbar 0).choose 2 : ℝ) ≤ 2 * kbar * (m : ℝ) := by nlinarith
  have hA_le := totalDefectiveBound_le_of_isTypicalGraph hG hε hkbar hm
  set c := (11 / 3 : ℝ) * kbar * (m : ℝ)
  have hc_pos : 0 < c := by positivity
  have hevent_sub :
      {ω : DesignTrace m kbar p | workloadConstC3 * kbar * (m : ℝ) <
        (totalWorkload m kbar p G ω : ℝ)} ⊆
      {ω : DesignTrace m kbar p | c ^ 2 ≤ (totalStageError m kbar p G ω) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, workloadConstC3_def] at hω ⊢
    have hdecomp := hW_decomp ω
    have hc_lt : c < totalStageError m kbar p G ω := by dsimp [c]; linarith
    nlinarith
  have hS2_le : ∫ ω, (totalStageError m kbar p G ω) ^ 2 ∂P ≤
      (176 / 3 : ℝ) * kbar * (m : ℝ) + (1282176 / (p : ℝ)) * kbar ^ 2 * (m : ℝ) ^ 2 +
        (24192 : ℝ) * (M : ℝ) / (p : ℝ) := by
    rw [(sum_stageError_mean_and_sq m kbar p G).2]
    let E1 : ℕ → ℝ := fun t ↦ ∫ ω, (stageCandidateCount m kbar p G ω t : ℝ) ∂P
    let E2 : ℕ → ℝ := fun t ↦ ∫ ω, ((stageCandidateCount m kbar p G ω t : ℝ) ^ 2) ∂P
    have hterm_le : ∀ t : Fin M,
        ∫ ω, (stageError m kbar p G t ω) ^ 2 ∂P ≤ E1 t.val + (7 / (p : ℝ)) * E2 t.val := by
      intro t; rw [← expectation_stageCondExp_eq m kbar p t]
      calc ∫ ω, stageCondExp m kbar p t (fun ω' ↦ (stageError m kbar p G t ω') ^ 2) ω ∂P
          ≤ ∫ ω, ((stageCandidateCount m kbar p G ω t.val : ℝ) +
              (7 / (p : ℝ)) * (stageCandidateCount m kbar p G ω t.val : ℝ) ^ 2) ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite
              (stageCondExp_stageError_sq_le m kbar p G t)
        _ = E1 t.val + (7 / (p : ℝ)) * E2 t.val := by
            rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
    have hsum1 := sum_expectation_stageCandidateCount_le hG hε hkbar hk hm hp
    have hsum2 := sum_expectation_stageCandidateCount_sq_le hG hε hkbar hk hm hp
    have hE1M_nn : 0 ≤ E1 M := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hE2M_nn : 0 ≤ E2 M := integral_nonneg fun _ ↦ sq_nonneg _
    have hrange1 : (∑ t ∈ Finset.range M, E1 t) ≤ ∑ t ∈ Finset.range (M + 1), E1 t := by
      rw [Finset.sum_range_succ]; linarith
    have hrange2 : (∑ t ∈ Finset.range M, E2 t) ≤ ∑ t ∈ Finset.range (M + 1), E2 t := by
      rw [Finset.sum_range_succ]; linarith
    have hZ0_sq : ((numBlocks kbar 0).choose 2 : ℝ) ^ 2 ≤ 4 * kbar ^ 2 * (m : ℝ) ^ 2 := by
      have hnn : 0 ≤ ((numBlocks kbar 0).choose 2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hA_sq : (totalDefectiveBound m kbar G : ℝ) ^ 2 ≤ 49 * kbar ^ 2 * (m : ℝ) ^ 2 := by
      have hnn : 0 ≤ (totalDefectiveBound m kbar G : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h7p_nn : (0 : ℝ) ≤ 7 / (p : ℝ) := by positivity
    have hsum2_km : (7 / (p : ℝ)) * (∑ t ∈ Finset.range (M + 1), E2 t) ≤
        (1282176 / (p : ℝ)) * kbar ^ 2 * (m : ℝ) ^ 2 + (24192 : ℝ) * (M : ℝ) / (p : ℝ) := by
      have h3456 : (∑ t ∈ Finset.range (M + 1), E2 t) ≤
          183168 * kbar ^ 2 * (m : ℝ) ^ 2 + 3456 * (M : ℝ) := by
        dsimp only [E2, M, P]; linarith
      calc (7 / (p : ℝ)) * (∑ t ∈ Finset.range (M + 1), E2 t)
          ≤ (7 / (p : ℝ)) * (183168 * kbar ^ 2 * (m : ℝ) ^ 2 + 3456 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left h3456 h7p_nn
        _ = (1282176 / (p : ℝ)) * kbar ^ 2 * (m : ℝ) ^ 2 + (24192 : ℝ) * (M : ℝ) / (p : ℝ) := by
            ring
    calc ∑ t : Fin M, ∫ ω, (stageError m kbar p G t ω) ^ 2 ∂P
        ≤ ∑ t : Fin M, (E1 t.val + (7 / (p : ℝ)) * E2 t.val) :=
          Finset.sum_le_sum fun t _ ↦ hterm_le t
      _ = (∑ t ∈ Finset.range M, E1 t) + (7 / (p : ℝ)) * (∑ t ∈ Finset.range M, E2 t) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            Fin.sum_univ_eq_sum_range E1 M, Fin.sum_univ_eq_sum_range E2 M]
      _ ≤ (176 / 3 : ℝ) * kbar * (m : ℝ) +
            ((1282176 / (p : ℝ)) * kbar ^ 2 * (m : ℝ) ^ 2 + (24192 : ℝ) * (M : ℝ) / (p : ℝ)) := by
          have h1_le : (∑ t ∈ Finset.range M, E1 t) ≤ (176 / 3 : ℝ) * kbar * (m : ℝ) :=
            hrange1.trans (hsum1.1.trans hsum1.2)
          have h2_le := (mul_le_mul_of_nonneg_left hrange2 h7p_nn).trans hsum2_km
          linarith
      _ = (176 / 3 : ℝ) * kbar * (m : ℝ) + (1282176 / (p : ℝ)) * kbar ^ 2 * (m : ℝ) ^ 2 +
            (24192 : ℝ) * (M : ℝ) / (p : ℝ) := by ring
  have hmarkov : c ^ 2 * P.real {ω | c ^ 2 ≤ (totalStageError m kbar p G ω) ^ 2} ≤
      ∫ ω, (totalStageError m kbar p G ω) ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) Integrable.of_finite (c ^ 2)
  have hmono := measureReal_mono (μ := P) hevent_sub (measure_ne_top P _)
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  rw [← le_div_iff₀' hc2_pos] at hmarkov
  refine (hmono.trans hmarkov).trans ?_
  rw [div_le_iff₀ hc2_pos, workloadConstC4_def]
  refine hS2_le.trans ?_
  have hc2_eq : c ^ 2 = (121 / 9 : ℝ) * kbar ^ 2 * (m : ℝ) ^ 2 := by dsimp [c]; ring
  rw [hc2_eq]
  have hident :
      96000 * (1 / (kbar * (m : ℝ)) + 1 / (p : ℝ) + (M : ℝ) / ((p : ℝ) * kbar ^ 2 * (m : ℝ) ^ 2)) *
        ((121 / 9 : ℝ) * kbar ^ 2 * (m : ℝ) ^ 2) =
      (3872000 / 3 : ℝ) * kbar * (m : ℝ) +
        (3872000 / 3 : ℝ) * ((1 / (p : ℝ)) * kbar ^ 2 * (m : ℝ) ^ 2) +
        (3872000 / 3 : ℝ) * ((M : ℝ) / (p : ℝ)) := by
    have hk_ne : kbar ≠ 0 := by linarith
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp; ring
  rw [hident]
  have ht1 : (176 / 3 : ℝ) * kbar * (m : ℝ) ≤ (3872000 / 3 : ℝ) * kbar * (m : ℝ) := by nlinarith
  have ht2 : (1282176 / (p : ℝ)) * kbar ^ 2 * (m : ℝ) ^ 2 ≤
      (3872000 / 3 : ℝ) * ((1 / (p : ℝ)) * kbar ^ 2 * (m : ℝ) ^ 2) := by
    rw [show (1282176 / (p : ℝ)) * kbar ^ 2 * (m : ℝ) ^ 2 =
      1282176 * ((1 / (p : ℝ)) * kbar ^ 2 * (m : ℝ) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have ht3 : (24192 : ℝ) * (M : ℝ) / (p : ℝ) ≤ (3872000 / 3 : ℝ) * ((M : ℝ) / (p : ℝ)) := by
    rw [show (24192 : ℝ) * (M : ℝ) / (p : ℝ) = 24192 * ((M : ℝ) / (p : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- Asymptotic uniform vanishing workload tail: if `kbar m = q m * C(2 ^ m, 2)` satisfies
`kbar m → ∞` and `kbar m = o((2 ^ m) ^ 2)` with `q m ∈ [0, 1]`, then the `typicalEps (kbar m)`-
typical graph set is eventually nonempty, the explicit Chebyshev tail bound tends to `0`, and the
supremum of $\mathbb{P}[W > C_3 \bar{k} m]$ over all typical graphs tends to `0`. -/
theorem tendsto_sup_prob_totalWorkload_gt_zero (q : ℕ → ℝ)
    (hq : ∀ m, q m ∈ Set.Icc (0 : ℝ) 1)
    (hk_top : Filter.Tendsto (fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ))
      Filter.atTop Filter.atTop)
    (hk_littleO : Asymptotics.IsLittleO Filter.atTop
      (fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)) (fun m ↦ ((2 ^ m : ℕ) : ℝ) ^ 2)) :
    let kbar : ℕ → ℝ := fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)
    (∀ᶠ m in Filter.atTop,
      {G : SimpleGraph (Fin (2 ^ m)) |
        IsTypicalGraph m (q m) (typicalEps (kbar m)) G}.Nonempty) ∧
    Filter.Tendsto (fun m ↦ workloadConstC4 *
      (1 / (kbar m * (m : ℝ)) + 1 / (designPrime (kbar m) : ℝ) +
        (totalStages m (kbar m) : ℝ) /
          ((designPrime (kbar m) : ℝ) * (kbar m) ^ 2 * (m : ℝ) ^ 2)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m ↦ sSup ((fun G ↦
      (designTraceMeasure m (kbar m) (designPrime (kbar m))).real
        {ω | workloadConstC3 * kbar m * (m : ℝ) <
          (totalWorkload m (kbar m) (designPrime (kbar m)) G ω : ℝ)}) ''
      {G : SimpleGraph (Fin (2 ^ m)) |
        IsTypicalGraph m (q m) (typicalEps (kbar m)) G}))
      Filter.atTop (nhds 0) := by
  dsimp only
  set kbar : ℕ → ℝ := fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)
  have htyp_one := tendsto_prob_isTypicalGraph_one q hq hk_top hk_littleO
  dsimp only at htyp_one
  have hev_nonempty : ∀ᶠ m in Filter.atTop,
      {G : SimpleGraph (Fin (2 ^ m)) |
        IsTypicalGraph m (q m) (typicalEps (kbar m)) G}.Nonempty := by
    have hev_pos : ∀ᶠ m in Filter.atTop,
        (0 : ℝ) < (G(Fin (2 ^ m), ⟨q m, hq m⟩)).real
          {G : SimpleGraph (Fin (2 ^ m)) | IsTypicalGraph m (q m) (typicalEps (kbar m)) G} :=
      htyp_one.eventually (lt_mem_nhds zero_lt_one)
    filter_upwards [hev_pos] with m hm_pos
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hm_pos
    exact lt_irrefl 0 hm_pos
  have hk_inv_zero : Filter.Tendsto (fun m ↦ 1 / kbar m) Filter.atTop (nhds 0) :=
    hk_top.inv_tendsto_atTop.congr fun m ↦ (one_div (kbar m)).symm
  have hsqrt_k : Filter.Tendsto (fun m ↦ √(kbar m)) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hk_top).congr
      fun m ↦ (Real.sqrt_eq_rpow (kbar m)).symm
  have hp_top : Filter.Tendsto (fun m ↦ (designPrime (kbar m) : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun m ↦ ?_)
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2000) hsqrt_k)
    have hge := designPrime_ge (kbar m)
    have hc : (C1Const : ℝ) = 2000 := rfl
    rwa [hc] at hge
  have hp_inv_zero : Filter.Tendsto (fun m ↦ 1 / (designPrime (kbar m) : ℝ))
      Filter.atTop (nhds 0) :=
    hp_top.inv_tendsto_atTop.congr fun _ ↦ (one_div _).symm
  let rhs : ℕ → ℝ := fun m ↦ workloadConstC4 *
    (1 / (kbar m * (m : ℝ)) + 1 / (designPrime (kbar m) : ℝ) +
      (totalStages m (kbar m) : ℝ) /
        ((designPrime (kbar m) : ℝ) * (kbar m) ^ 2 * (m : ℝ) ^ 2))
  have hrhs_zero : Filter.Tendsto rhs Filter.atTop (nhds 0) := by
    have hmaj_zero : Filter.Tendsto
        (fun m ↦ workloadConstC4 * (1 / kbar m + 1 / (designPrime (kbar m) : ℝ) +
          2 * (1 / kbar m))) Filter.atTop (nhds 0) := by
      have h1 := (hk_inv_zero.add hp_inv_zero).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hk_inv_zero)
      simpa using (tendsto_const_nhds (x := workloadConstC4)).mul h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_zero ?_ ?_
    · filter_upwards [hk_top.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1] with m hkm hm1
      have hk0 : 0 < kbar m := by linarith
      have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hp0 : (0 : ℝ) < (designPrime (kbar m) : ℝ) :=
        Nat.cast_pos.mpr (designPrime_prime (kbar m)).pos
      have hc4 : 0 < workloadConstC4 := workloadConstC4_pos
      dsimp only [rhs]; positivity
    · filter_upwards [hk_top.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1] with m hkm hm1
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hp1 : (1 : ℝ) ≤ (designPrime (kbar m) : ℝ) := by
        exact_mod_cast (designPrime_prime (kbar m)).one_le
      have hM_le : (totalStages m (kbar m) : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast totalStages_le_two_mul m (kbar m)
      have hb1 : 1 / (kbar m * (m : ℝ)) ≤ 1 / kbar m :=
        one_div_le_one_div_of_le (by linarith) (by nlinarith)
      have hb3 : (totalStages m (kbar m) : ℝ) /
          ((designPrime (kbar m) : ℝ) * (kbar m) ^ 2 * (m : ℝ) ^ 2) ≤ 2 * (1 / kbar m) := by
        have hden_pos : 0 < (designPrime (kbar m) : ℝ) * (kbar m) ^ 2 * (m : ℝ) ^ 2 := by
          positivity
        have hk_pos : 0 < kbar m := by linarith
        rw [show 2 * (1 / kbar m) = 2 / kbar m by ring, div_le_div_iff₀ hden_pos hk_pos]
        have hkm_le : (totalStages m (kbar m) : ℝ) * kbar m ≤ 2 * (m : ℝ) * kbar m :=
          mul_le_mul_of_nonneg_right hM_le hk_pos.le
        have hkm_sq : kbar m * (m : ℝ) ≤ (kbar m) ^ 2 * (m : ℝ) ^ 2 :=
          mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
        nlinarith
      dsimp only [rhs]
      exact mul_le_mul_of_nonneg_left (by linarith) workloadConstC4_pos.le
  refine ⟨hev_nonempty, hrhs_zero, ?_⟩
  have hev_littleO : ∀ᶠ m in Filter.atTop,
      ‖kbar m‖ ≤ (1 / 8 : ℝ) * ‖((2 ^ m : ℕ) : ℝ) ^ 2‖ :=
    Asymptotics.isLittleO_iff.mp hk_littleO (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero ?_ ?_
  · filter_upwards [hev_nonempty] with m ⟨G₀, hG₀⟩
    let f : SimpleGraph (Fin (2 ^ m)) → ℝ := fun G ↦
      (designTraceMeasure m (kbar m) (designPrime (kbar m))).real
        {ω | workloadConstC3 * kbar m * (m : ℝ) <
          (totalWorkload m (kbar m) (designPrime (kbar m)) G ω : ℝ)}
    let S := {G : SimpleGraph (Fin (2 ^ m)) | IsTypicalGraph m (q m) (typicalEps (kbar m)) G}
    exact le_trans measureReal_nonneg (le_csSup (Set.toFinite (f '' S)).bddAbove ⟨G₀, hG₀, rfl⟩)
  · filter_upwards [hev_nonempty, hk_top.eventually_ge_atTop 1, hev_littleO]
      with m hne hkm hm_o
    have hk_nn : 0 ≤ kbar m := by linarith
    rw [Real.norm_of_nonneg hk_nn, Real.norm_of_nonneg (sq_nonneg _)] at hm_o
    have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have h4k_lt : 4 * kbar m < (2 ^ m : ℝ) ^ 2 := by
      have hm_o' : kbar m ≤ (1 / 8 : ℝ) * (2 ^ m : ℝ) ^ 2 := by simpa using hm_o
      linarith [sq_pos_of_pos hpow_pos]
    have h2sqrt : 2 * √(kbar m) < (2 ^ m : ℝ) := by
      have hsqrt_lt := Real.sqrt_lt_sqrt (by positivity) h4k_lt
      have hlhs : √(4 * kbar m) = 2 * √(kbar m) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      rwa [hlhs, Real.sqrt_sq hpow_pos.le] at hsqrt_lt
    have hm_exp : baseBlockExp (kbar m) ≤ m :=
      le_of_lt (baseBlockExp_lt_of_two_mul_sqrt_lt hkm h2sqrt)
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨G, hG, rfl⟩
    exact prob_totalWorkload_gt_le hG (typicalEps_le_one (kbar m)) rfl hkm hm_exp rfl

/-! ### Concrete Non-Vacuity Witness on `m = 3` (`n = 8`) -/

/-- Joint non-vacuity witness on `exampleGraph` (`m = 3`, `q = 1 / 7`, `ε = 1 / 2`, `kbar = 4`,
`p = designPrime 4`) confirming simultaneous habitability of all hypotheses of
`totalDefectiveBound_le_of_isTypicalGraph`, `sum_expectation_stageCandidateCount_le`,
`sum_expectation_stageCandidateCount_sq_le`, and `prob_totalWorkload_gt_le`. -/
theorem exampleGraph_workload_witness :
    let kbar : ℝ := 4
    let p : ℕ := designPrime kbar
    (totalDefectiveBound 3 kbar exampleGraph : ℝ) ≤ 7 * kbar * 3 ∧
    (∑ t ∈ Finset.range (totalStages 3 kbar + 1),
        ∫ ω, (stageCandidateCount 3 kbar p exampleGraph ω t : ℝ)
          ∂(designTraceMeasure 3 kbar p)) ≤
      (176 / 3 : ℝ) * kbar * 3 ∧
    (designTraceMeasure 3 kbar p).real
        {ω | workloadConstC3 * kbar * 3 < (totalWorkload 3 kbar p exampleGraph ω : ℝ)} ≤
      workloadConstC4 *
        (1 / (kbar * 3) + 1 / (p : ℝ) +
          (totalStages 3 kbar : ℝ) / ((p : ℝ) * kbar ^ 2 * (3 : ℝ) ^ 2)) := by
  intro kbar p
  have hkbar : kbar = (1 / 7 : ℝ) * ((2 ^ 3 : ℕ).choose 2 : ℝ) := by
    have hc : Nat.choose 8 2 = 28 := by decide
    dsimp [kbar]; rw [hc]; norm_num
  have hm : baseBlockExp kbar ≤ 3 := le_of_lt exampleGraph_hierarchy_range.2.2.1
  have hk : (1 : ℝ) ≤ kbar := by norm_num [kbar]
  have hε : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h3 : ((3 : ℕ) : ℝ) = 3 := Nat.cast_ofNat
  have h0 := totalDefectiveBound_le_of_isTypicalGraph exampleGraph_isTypicalGraph hε hkbar hm
  have h1 := (sum_expectation_stageCandidateCount_le (p := p)
    exampleGraph_isTypicalGraph hε hkbar hk hm rfl).1.trans
    (sum_expectation_stageCandidateCount_le (p := p)
      exampleGraph_isTypicalGraph hε hkbar hk hm rfl).2
  have hprob := prob_totalWorkload_gt_le (p := p) exampleGraph_isTypicalGraph hε hkbar hk hm rfl
  rw [h3] at h0 h1 hprob
  exact ⟨h0, h1, hprob⟩

end Papers.arxiv_2609_33704

end
