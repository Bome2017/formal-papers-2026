module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26599.CongestionAnalysis
public import Papers.arxiv_2608_26599.CycleUnwinding
public import Papers.arxiv_2608_26599.StationaryResampling

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max

/-!
# Full Relaxation Time and Burn-In Mixing Bounds for the JSV Chain

This module proves the $O(n^4)$ full variational relaxation-time bounds (`fullRelaxationTime`) for
the Jerrum–Sinclair–Vigoda (JSV) Metropolis chain under ideal, rough, and scaled hole weights, and
derives the $O(n^5 \log n)$ total-variation burn-in contraction bound starting from a maximum-weight
perfect matching (`maxWeightMatching`), under standard Lean axioms.

## Main declarations

* `sum_sq_sub_perfectBlock_ideal_le_dirichletForm`: canonical cycle-unwinding congestion bound
  showing that the $\pi_\emptyset \otimes \pi_\emptyset$ variance on
  $\mathcal{P} \times \mathcal{P}$ is at most $32 n^4 \mathcal{E}_{P^*}(f, f)$.
* `fullRelaxationTime_ideal_le`, `fullRelaxationTime_rough_le`,
  `fullRelaxationTime_scaledHoleWeight_ideal_le`, `fullRelaxationTime_scaledHoleWeight_rough_le`:
  $O(n^4)$ relaxation-time bounds for ideal weights ($\le 96 n^4$), rough weights ($\le 1536 n^4$),
  and scaled hole weights ($\le 160 n^4$ / $\le 2560 n^4$).
* `maxWeightMatching`, `jsvStationary_maxWeightMatching_ge_of_isRoughHoleWeight`,
  `jsvStationary_maxWeightMatching_ge_scaledHoleWeight`, `burnInSteps`,
  `tvDistVec_pow_maxWeightMatching_le`: explicit $O(n^5 \log n)$ burn-in mixing bounds from a
  maximum-activity perfect matching.

## Source correspondence (`main.tex`, `arXiv:2608.26599v1`)

* Section 2 (`sec:overview`, lines 200, 372) and Section 4.3 (`thm:hole-weight-boosting`, lines
  1204–1213): `fullRelaxationTime_ideal_le`, `fullRelaxationTime_rough_le`,
  `fullRelaxationTime_scaledHoleWeight_rough_le`, `maxWeightMatching`,
  `tvDistVec_pow_maxWeightMatching_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2608_26599

/-! ### 1. Perfect-Block Cycle-Unwinding Variance Bound under Ideal Weights -/

private theorem matchingSpace_dirichletForm_nonneg {n : ℕ} {lam w : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z) (f : MatchingSpace n → ℝ) :
    0 ≤ dirichletForm (jsvMatrix lam w) (jsvStationary lam w) f :=
  dirichletForm_nonneg (isStochasticMatrix_jsvMatrix hlam hw).nonneg
    (isProbDist_jsvStationary hlam hw).nonneg f

private theorem sum_sq_sub_perfectBlock_ideal_le_dirichletForm {n : ℕ}
    {lam : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j) (f : MatchingSpace n → ℝ) :
    ((1 / 2 : ℝ) * ∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
      (matchingWeight lam J.1 / perfectPartFn lam) *
        (matchingWeight lam F.1 / perfectPartFn lam) *
        (f (MatchingSpace.perfect J) - f (MatchingSpace.perfect F)) ^ 2) ≤
      32 * (n : ℝ) ^ 4 *
        dirichletForm (jsvMatrix lam (idealHoleWeight lam))
          (jsvStationary lam (idealHoleWeight lam)) f := by
  classical
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  have hw_pos : ∀ u z, 0 < wStar u z := idealHoleWeight_pos hlam
  let P := jsvMatrix lam wStar
  let π := jsvStationary lam wStar
  change _ ≤ 32 * (n : ℝ) ^ 4 * dirichletForm P π f
  have hP := (isStochasticMatrix_jsvMatrix hlam hw_pos).nonneg
  have hrev := isReversibleMeasure_jsvMatrix hlam hw_pos
  have hπ := jsvStationary_pos hlam hw_pos
  have hlam_nn : ∀ i j, 0 ≤ lam i j := fun i j ↦ (hlam i j).le
  have hZ0 := perfectPartFn_pos hlam
  have hZstar : jsvPartFn lam wStar = ((n : ℝ) ^ 2 + 1) * perfectPartFn lam := jsvPartFn_ideal hlam
  let cJF (J F : PerfectMatching n) : ℝ :=
    (matchingWeight lam J.1 / perfectPartFn lam) * (matchingWeight lam F.1 / perfectPartFn lam)
  have hcJF_nn (J F : PerfectMatching n) : 0 ≤ cJF J F :=
    mul_nonneg (div_pos (matchingWeight_pos hlam J.1) hZ0).le
      (div_pos (matchingWeight_pos hlam F.1) hZ0).le
  let γOf (J F : PerfectMatching n) :
      SimpleTransitionPath P (MatchingSpace.perfect J) (MatchingSpace.perfect F) :=
    ⟨perfectRoute J F, (isSimpleTransitionPath_iff _ _ _ _).mpr
      ⟨perfectRoute_head? J F, perfectRoute_getLast? J F, perfectRoute_nodup J F,
        (perfectRoute_isChain J F).imp fun {a b} hadj ↦
          ⟨hadj.ne, (jsvMatrix_pos_iff_of_ne hlam hw_pos hadj.ne).mpr hadj⟩⟩⟩
  have hpath_le (J F : PerfectMatching n) :
      (f (MatchingSpace.perfect J) - f (MatchingSpace.perfect F)) ^ 2 ≤
        (2 * (n : ℝ)) * ∑ e ∈ undirectedTransitions P,
          (if usesUndirectedEdge (γOf J F) e then 1 else 0) * sym2SqDiff f e := by
    have hlen : (pathLen (γOf J F) : ℝ) ≤ 2 * (n : ℝ) := by
      rw [pathLen_apply]
      have h1 : (perfectRoute J F).length - 1 ≤
          ((perfectRoute J F).zip (perfectRoute J F).tail).length := by
        rcases hpr : perfectRoute J F with _ | ⟨a, t⟩ <;> simp [List.length_zip]
      exact_mod_cast h1.trans (perfectRoute_length_steps_le J F)
    refine ((sq_sub_le_pathLen_mul_sum_undirectedTransitions hP (γOf J F) f).trans
      (mul_le_mul_of_nonneg_right hlen (sum_nonneg fun e _ ↦ sym2SqDiff_nonneg f e))).trans_eq ?_
    rw [sum_filter]; refine congrArg (2 * (n : ℝ) * ·) (sum_congr rfl fun e _ ↦ ?_)
    split_ifs <;> ring
  have hstep1 : ((1 / 2 : ℝ) * ∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
      cJF J F * (f (MatchingSpace.perfect J) - f (MatchingSpace.perfect F)) ^ 2) ≤
      ∑ e ∈ undirectedTransitions P, ((n : ℝ) * ∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
        if usesUndirectedEdge (γOf J F) e then cJF J F else 0) * sym2SqDiff f e := by
    rw [← Fintype.sum_prod_type (f := fun p : PerfectMatching n × PerfectMatching n ↦
      cJF p.1 p.2 * (f (MatchingSpace.perfect p.1) - f (MatchingSpace.perfect p.2)) ^ 2)]
    calc (1 / 2 : ℝ) * ∑ p : PerfectMatching n × PerfectMatching n,
          cJF p.1 p.2 * (f (MatchingSpace.perfect p.1) - f (MatchingSpace.perfect p.2)) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ p : PerfectMatching n × PerfectMatching n,
            cJF p.1 p.2 * ((2 * (n : ℝ)) * ∑ e ∈ undirectedTransitions P,
              (if usesUndirectedEdge (γOf p.1 p.2) e then 1 else 0) * sym2SqDiff f e) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_left (hpath_le p.1 p.2) (hcJF_nn p.1 p.2)) (by norm_num)
      _ = ∑ e ∈ undirectedTransitions P, ((n : ℝ) * ∑ J : PerfectMatching n,
            ∑ F : PerfectMatching n,
              if usesUndirectedEdge (γOf J F) e then cJF J F else 0) * sym2SqDiff f e := by
          rw [mul_sum]
          have hp (p : PerfectMatching n × PerfectMatching n) :
              (1 / 2 : ℝ) * (cJF p.1 p.2 * ((2 * (n : ℝ)) * ∑ e ∈ undirectedTransitions P,
                (if usesUndirectedEdge (γOf p.1 p.2) e then 1 else 0) * sym2SqDiff f e)) =
              ∑ e ∈ undirectedTransitions P,
                ((n : ℝ) * (if usesUndirectedEdge (γOf p.1 p.2) e then cJF p.1 p.2 else 0)) *
                  sym2SqDiff f e := by
            rw [mul_sum (a := (2 * (n : ℝ))), mul_sum (a := cJF p.1 p.2),
              mul_sum (a := (1 / 2 : ℝ))]
            refine sum_congr rfl fun e _ ↦ ?_
            split_ifs <;> ring
          rw [sum_congr rfl fun p _ ↦ hp p,
            sum_comm (s := (univ : Finset (PerfectMatching n × PerfectMatching n)))
              (t := undirectedTransitions P)]
          refine sum_congr rfl fun e _ ↦ ?_
          rw [← sum_mul, ← mul_sum, Fintype.sum_prod_type]
  have hdir_le (α β : MatchingSpace n) (_hne : α ≠ β) (hadj : IsJSVAdjacent α β) :
      (∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
        if (α, β) ∈ (perfectRoute J F).zip (perfectRoute J F).tail then cJF J F else 0) ≤
      2 * ((n : ℝ) ^ 2 + 1) * min (π α) (π β) := by
    rw [← Fintype.sum_prod_type (f := fun p : PerfectMatching n × PerfectMatching n ↦
      if (α, β) ∈ (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail then cJF p.1 p.2 else 0),
      ← sum_filter]
    have hnorm : (∑ p ∈ univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
          (α, β) ∈ (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail), cJF p.1 p.2) =
        (∑ p ∈ univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
          (α, β) ∈ (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail),
          matchingWeight lam p.1.1 * matchingWeight lam p.2.1) / (perfectPartFn lam) ^ 2 := by
      rw [sum_div]; refine sum_congr rfl fun p _ ↦ ?_; dsimp only [cJF]; ring
    have hπ_min_eq : ((n : ℝ) ^ 2 + 1) * min (π α) (π β) =
        min (jsvUnnormWeight lam wStar α) (jsvUnnormWeight lam wStar β) / perfectPartFn lam := by
      have hinv_nn : (0 : ℝ) ≤ (((n : ℝ) ^ 2 + 1) * perfectPartFn lam)⁻¹ := by positivity
      have hn2 : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
      have hmin : min (π α) (π β) =
          min (jsvUnnormWeight lam wStar α) (jsvUnnormWeight lam wStar β) /
            (((n : ℝ) ^ 2 + 1) * perfectPartFn lam) := by
        change min (jsvStationary lam wStar α) (jsvStationary lam wStar β) = _
        rw [jsvStationary_apply, jsvStationary_apply, hZstar, div_eq_mul_inv, div_eq_mul_inv,
          div_eq_mul_inv, mul_comm (min _ _), mul_min_of_nonneg _ _ hinv_nn, mul_comm,
          mul_comm _ (jsvUnnormWeight lam wStar β)]
      rw [hmin]; generalize min (jsvUnnormWeight lam wStar α) (jsvUnnormWeight lam wStar β) = m_ab
      field_simp [hn2, hZ0.ne']
    have hmin_le : (∑ p ∈ univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
          (α, β) ∈ (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail),
          matchingWeight lam p.1.1 * matchingWeight lam p.2.1) ≤
        2 * perfectPartFn lam *
          min (jsvUnnormWeight lam wStar α) (jsvUnnormWeight lam wStar β) := by
      rcases MatchingSpace.cases α with ⟨H₀, rfl⟩ | ⟨v₁, z₁, M₁, rfl⟩ <;>
        rcases MatchingSpace.cases β with ⟨H₁, rfl⟩ | ⟨v₂, z₂, M₂, rfl⟩
      · have hemp : univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
            (MatchingSpace.perfect H₀, MatchingSpace.perfect H₁) ∈
              (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro p hp
          rcases mem_perfectRoute_steps_cases (mem_filter.mp hp).2 with h1 | h2 | h3
          · rcases (isAdditionMove_def _ _).mp h1 with ⟨_, _, _, hbad, _⟩
            exact MatchingSpace.perfect_ne_nearPerfect _ _ hbad
          · rcases (isAdditionMove_def _ _).mp h2 with ⟨_, _, _, hbad, _⟩
            exact MatchingSpace.perfect_ne_nearPerfect _ _ hbad
          · rcases (isRightFixedSlideMove_def _ _).mp h3 with ⟨_, _, _, _, _, _, _, _, hbad, _⟩
            exact MatchingSpace.perfect_ne_nearPerfect _ _ hbad
        rw [hemp, sum_empty]
        exact mul_nonneg (by positivity)
          (le_min (jsvUnnormWeight_pos hlam hw_pos _).le (jsvUnnormWeight_pos hlam hw_pos _).le)
      · have hdel := sum_perfectRoute_deletion_le hlam_nn H₀ M₂
        rcases (isJSVAdjacent_def _ _).mp hadj with hadd | hdel_mv | hsr | hsl
        · rcases (isAdditionMove_def _ _).mp hadd with ⟨_, _, _, hbad, _⟩
          exact absurd hbad (MatchingSpace.perfect_ne_nearPerfect _ _)
        · rcases (isAdditionMove_def _ _).mp hdel_mv with ⟨u', z', N', hN', hH₀⟩
          obtain ⟨rfl, rfl⟩ := MatchingSpace.nearPerfect_eq_holes hN'
          obtain rfl := MatchingSpace.nearPerfect_inj.mp hN'
          have hH₀_eq : M₂.insertHole = H₀ := (MatchingSpace.perfect_inj.mp hH₀).symm
          have hins : lam v₂ z₂ ≤ wStar v₂ z₂ := by
            dsimp only [wStar]
            rw [idealHoleWeight_def, le_div_iff₀ (nearPerfectPartFn_pos hlam v₂ z₂)]
            exact lam_mul_nearPerfectPartFn_le_perfectPartFn hlam_nn v₂ z₂
          have hmin_wt : matchingWeight lam H₀.1 ≤
              min (jsvUnnormWeight lam wStar (MatchingSpace.perfect H₀))
                (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₂)) := by
            refine le_min ?_ ?_
            · rw [jsvUnnormWeight_perfect]
            · rw [jsvUnnormWeight_nearPerfect, ← hH₀_eq, M₂.matchingWeight_insertHole lam]
              exact mul_le_mul_of_nonneg_right hins (matchingWeight_pos hlam M₂.1).le
          have hmin_nn : 0 ≤ min (jsvUnnormWeight lam wStar (MatchingSpace.perfect H₀))
              (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₂)) :=
            le_min (jsvUnnormWeight_pos hlam hw_pos _).le (jsvUnnormWeight_pos hlam hw_pos _).le
          calc ∑ p ∈ univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
                (MatchingSpace.perfect H₀, MatchingSpace.nearPerfect M₂) ∈
                  (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail),
                matchingWeight lam p.1.1 * matchingWeight lam p.2.1
              ≤ matchingWeight lam H₀.1 * perfectPartFn lam := hdel
            _ ≤ min (jsvUnnormWeight lam wStar (MatchingSpace.perfect H₀))
                  (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₂)) *
                  perfectPartFn lam :=
                mul_le_mul_of_nonneg_right hmin_wt hZ0.le
            _ ≤ 2 * (min (jsvUnnormWeight lam wStar (MatchingSpace.perfect H₀))
                  (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₂)) *
                  perfectPartFn lam) :=
                le_mul_of_one_le_left (mul_nonneg hmin_nn hZ0.le) one_le_two
            _ = 2 * perfectPartFn lam *
                  min (jsvUnnormWeight lam wStar (MatchingSpace.perfect H₀))
                    (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₂)) := by ring
        · rcases (isRightFixedSlideMove_def _ _).mp hsr with ⟨_, _, _, _, _, _, _, _, hbad, _⟩
          exact absurd hbad (MatchingSpace.perfect_ne_nearPerfect _ _)
        · rcases (isLeftFixedSlideMove_def _ _).mp hsl with ⟨_, _, _, _, _, _, _, _, hbad, _⟩
          exact absurd hbad (MatchingSpace.perfect_ne_nearPerfect _ _)
      · have hadd := sum_perfectRoute_addition_le hlam_nn M₁ H₁
        rcases (isJSVAdjacent_def _ _).mp hadj with hadd_mv | hdel | hsr | hsl
        · rcases (isAdditionMove_def _ _).mp hadd_mv with ⟨u', z', N', hN', hH₁⟩
          obtain ⟨rfl, rfl⟩ := MatchingSpace.nearPerfect_eq_holes hN'
          obtain rfl := MatchingSpace.nearPerfect_inj.mp hN'
          have hH₁_eq : M₁.insertHole = H₁ := (MatchingSpace.perfect_inj.mp hH₁).symm
          have hins : lam v₁ z₁ ≤ wStar v₁ z₁ := by
            dsimp only [wStar]
            rw [idealHoleWeight_def, le_div_iff₀ (nearPerfectPartFn_pos hlam v₁ z₁)]
            exact lam_mul_nearPerfectPartFn_le_perfectPartFn hlam_nn v₁ z₁
          have hmin_wt : matchingWeight lam H₁.1 ≤
              min (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₁))
                (jsvUnnormWeight lam wStar (MatchingSpace.perfect H₁)) := by
            refine le_min ?_ ?_
            · rw [jsvUnnormWeight_nearPerfect, ← hH₁_eq, M₁.matchingWeight_insertHole lam]
              exact mul_le_mul_of_nonneg_right hins (matchingWeight_pos hlam M₁.1).le
            · rw [jsvUnnormWeight_perfect]
          have hmin_nn : 0 ≤ min (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₁))
              (jsvUnnormWeight lam wStar (MatchingSpace.perfect H₁)) :=
            le_min (jsvUnnormWeight_pos hlam hw_pos _).le (jsvUnnormWeight_pos hlam hw_pos _).le
          calc ∑ p ∈ _, _
              ≤ matchingWeight lam H₁.1 * perfectPartFn lam := hadd
            _ ≤ min (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₁))
                  (jsvUnnormWeight lam wStar (MatchingSpace.perfect H₁)) *
                  perfectPartFn lam :=
                mul_le_mul_of_nonneg_right hmin_wt hZ0.le
            _ ≤ 2 * (min (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₁))
                  (jsvUnnormWeight lam wStar (MatchingSpace.perfect H₁)) *
                  perfectPartFn lam) :=
                le_mul_of_one_le_left (mul_nonneg hmin_nn hZ0.le) one_le_two
            _ = 2 * perfectPartFn lam *
                  min (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₁))
                    (jsvUnnormWeight lam wStar (MatchingSpace.perfect H₁)) := by ring
        · rcases (isAdditionMove_def _ _).mp hdel with ⟨_, _, _, _, hbad⟩
          exact absurd hbad (MatchingSpace.nearPerfect_ne_perfect _ _)
        · rcases (isRightFixedSlideMove_def _ _).mp hsr with ⟨_, _, _, _, _, _, _, _, _, hbad⟩
          exact absurd hbad (MatchingSpace.perfect_ne_nearPerfect _ _)
        · rcases (isLeftFixedSlideMove_def _ _).mp hsl with ⟨_, _, _, _, _, _, _, _, _, hbad⟩
          exact absurd hbad (MatchingSpace.perfect_ne_nearPerfect _ _)
      · by_cases hslide : IsRightFixedSlideMove (MatchingSpace.nearPerfect M₁)
            (MatchingSpace.nearPerfect M₂)
        · have hsl := sum_perfectRoute_slide_le hlam_nn M₁ rfl hslide
          have hbound (u₁ : Fin n) : lam u₁ z₁ *
              (∑ q ∈ univ.filter (fun q : NearPerfectMatching n u₁ z₁ × PerfectMatching n ↦
                  (MatchingSpace.nearPerfect M₁, MatchingSpace.nearPerfect M₂) ∈
                    (canonicalRoute q.1 q.2).zip (canonicalRoute q.1 q.2).tail),
                matchingWeight lam q.1.1 * matchingWeight lam q.2.1) ≤
              2 * (lam u₁ z₁ * nearPerfectPartFn lam u₁ z₁) *
                min (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₁))
                  (jsvUnnormWeight lam wStar (MatchingSpace.nearPerfect M₂)) := by
            have hstep := sum_canonicalRoute_step_le_min_unnorm hlam u₁ z₁
              (MatchingSpace.nearPerfect M₁) (MatchingSpace.nearPerfect M₂)
            exact (mul_le_mul_of_nonneg_left hstep (hlam u₁ z₁).le).trans_eq (by ring)
          have hsum_col : (∑ u₁ : Fin n, lam u₁ z₁ * nearPerfectPartFn lam u₁ z₁) =
              perfectPartFn lam := sum_lam_mul_nearPerfectPartFn_left lam z₁
          refine hsl.trans ((sum_le_sum fun u₁ _ ↦ hbound u₁).trans_eq ?_)
          rw [← sum_mul, ← mul_sum, hsum_col]
        · have hzero : (∑ p ∈ univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
                (MatchingSpace.nearPerfect M₁, MatchingSpace.nearPerfect M₂) ∈
                  (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail),
              matchingWeight lam p.1.1 * matchingWeight lam p.2.1) = 0 :=
            sum_eq_zero fun p hp ↦ by
              exfalso; rcases mem_perfectRoute_steps_cases (mem_filter.mp hp).2 with h1 | h2 | h3
              · rcases (isAdditionMove_def _ _).mp h1 with ⟨_, _, _, _, hbad⟩
                exact MatchingSpace.nearPerfect_ne_perfect _ _ hbad
              · rcases (isAdditionMove_def _ _).mp h2 with ⟨_, _, _, _, hbad⟩
                exact MatchingSpace.nearPerfect_ne_perfect _ _ hbad
              · exact hslide h3
          rw [hzero]
          exact mul_nonneg (by positivity)
            (le_min (jsvUnnormWeight_pos hlam hw_pos _).le (jsvUnnormWeight_pos hlam hw_pos _).le)
    rw [hnorm, div_le_iff₀ (sq_pos_of_pos hZ0)]
    refine hmin_le.trans_eq ?_
    rw [show 2 * ((n : ℝ) ^ 2 + 1) * min (π α) (π β) * perfectPartFn lam ^ 2 =
      2 * (((n : ℝ) ^ 2 + 1) * min (π α) (π β)) * perfectPartFn lam ^ 2 by ring, hπ_min_eq]
    field_simp [hZ0.ne']
  have hstep2 (e : Sym2 (MatchingSpace n)) (he : e ∈ undirectedTransitions P) :
      ((n : ℝ) * ∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
        if usesUndirectedEdge (γOf J F) e then cJF J F else 0) ≤
      32 * (n : ℝ) ^ 4 * sym2Capacity P π e := by
    induction e using Sym2.ind with | _ α β =>
      have hab := (isUndirectedTransition_mk_iff hP hrev hπ α β).mp
        (mem_undirectedTransitions_iff.mp he)
      have hadj : IsJSVAdjacent α β := (jsvMatrix_pos_iff_of_ne hlam hw_pos hab.1).mp hab.2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        rcases MatchingSpace.cases α with ⟨M, rfl⟩ | ⟨v₀, _, _, _⟩
        · rcases MatchingSpace.cases β with ⟨M', rfl⟩ | ⟨u', _, _, _⟩
          · exfalso; rw [isJSVAdjacent_def] at hadj
            rcases hadj with h | h | h | h
            · rcases (isAdditionMove_def _ _).mp h with ⟨_, _, _, hbad, _⟩
              exact MatchingSpace.perfect_ne_nearPerfect _ _ hbad
            · rcases (isAdditionMove_def _ _).mp h with ⟨_, _, _, hbad, _⟩
              exact MatchingSpace.perfect_ne_nearPerfect _ _ hbad
            · rcases (isRightFixedSlideMove_def _ _).mp h with ⟨_, _, _, _, _, _, _, _, hbad, _⟩
              exact MatchingSpace.perfect_ne_nearPerfect _ _ hbad
            · rcases (isLeftFixedSlideMove_def _ _).mp h with ⟨_, _, _, _, _, _, _, _, hbad, _⟩
              exact MatchingSpace.perfect_ne_nearPerfect _ _ hbad
          · exact Nat.cast_pos.mpr u'.pos
        · exact Nat.cast_pos.mpr v₀.pos
      have hind_le (J F : PerfectMatching n) :
          (if usesUndirectedEdge (γOf J F) s(α, β) then cJF J F else 0) ≤
            (if (α, β) ∈ (perfectRoute J F).zip (perfectRoute J F).tail then cJF J F else 0) +
            (if (β, α) ∈ (perfectRoute J F).zip (perfectRoute J F).tail then cJF J F else 0) := by
        have hw_nn := hcJF_nn J F
        by_cases hedge : usesUndirectedEdge (γOf J F) s(α, β)
        · simp only [hedge, ↓reduceIte]
          rw [usesUndirectedEdge_mk_iff, usesDirectedStep_iff, usesDirectedStep_iff,
            pathDirectedSteps_apply] at hedge
          rcases hedge with h1 | h2 <;> split_ifs <;> linarith
        · simp only [hedge, ↓reduceIte]; refine add_nonneg ?_ ?_ <;> (split_ifs <;> linarith)
      have hsum_le : (∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
          if usesUndirectedEdge (γOf J F) s(α, β) then cJF J F else 0) ≤
          4 * ((n : ℝ) ^ 2 + 1) * min (π α) (π β) := by
        have h1 := sum_le_sum fun J (_ : J ∈ (univ : Finset (PerfectMatching n))) ↦
          sum_le_sum fun F (_ : F ∈ (univ : Finset (PerfectMatching n))) ↦ hind_le J F
        have h2 : (∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
            ((if (α, β) ∈ (perfectRoute J F).zip (perfectRoute J F).tail then cJF J F else 0) +
             (if (β, α) ∈ (perfectRoute J F).zip (perfectRoute J F).tail then cJF J F else 0))) =
            (∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
              if (α, β) ∈ (perfectRoute J F).zip (perfectRoute J F).tail then cJF J F else 0) +
            (∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
              if (β, α) ∈ (perfectRoute J F).zip (perfectRoute J F).tail then cJF J F else 0) := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun J _ ↦ sum_add_distrib
        have hle1 := hdir_le α β hab.1 hadj
        have hle2 := hdir_le β α hab.1.symm hadj.symm
        rw [min_comm] at hle2; linarith
      have hn_sq_le : (n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by
        have hn_nat : 1 ≤ n := by exact_mod_cast hn_pos
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_nat
        nlinarith
      have hmin_nn : 0 ≤ min (π α) (π β) := le_min (hπ _).le (hπ _).le
      rw [sym2Capacity_mk_of_reversible hrev α β,
        jsvStationary_mul_jsvMatrix_of_adj hlam hw_pos hadj]
      calc (n : ℝ) * ∑ J : PerfectMatching n, ∑ F : PerfectMatching n, _
          ≤ (n : ℝ) * (4 * ((n : ℝ) ^ 2 + 1) * min (π α) (π β)) :=
            mul_le_mul_of_nonneg_left hsum_le hn_pos.le
        _ ≤ (n : ℝ) * (4 * (2 * (n : ℝ) ^ 2) * min (π α) (π β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hn_sq_le (by positivity)) hmin_nn) hn_pos.le
        _ = 32 * (n : ℝ) ^ 4 * ((1 / (4 * (n : ℝ))) * min (π α) (π β)) := by
            field_simp [hn_pos.ne']; ring
  refine (hstep1.trans (sum_le_sum fun e he ↦
    mul_le_mul_of_nonneg_right (hstep2 e he) (sym2SqDiff_nonneg f e))).trans_eq ?_
  rw [dirichletForm_eq_sum_undirectedTransitions hP f, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-! ### 2. $O(n^4)$ Full Variational Relaxation-Time Bounds -/

private theorem fullRelaxationTime_ideal_var_le {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (f : MatchingSpace n → ℝ) :
    stationaryVar (jsvStationary lam (idealHoleWeight lam)) f ≤
      96 * (n : ℝ) ^ 4 *
        dirichletForm (jsvMatrix lam (idealHoleWeight lam))
          (jsvStationary lam (idealHoleWeight lam)) f := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  have hw_pos : ∀ u z, 0 < wStar u z := idealHoleWeight_pos hlam
  let π := jsvStationary lam wStar
  let P := jsvMatrix lam wStar
  let μP : MatchingSpace n → ℝ := condDist π (perfectBlock n)
  have hprob := isProbDist_jsvStationary hlam hw_pos
  have hdir_nn := matchingSpace_dirichletForm_nonneg hlam hw_pos f
  let a := stationaryExp μP f
  let wP (M : PerfectMatching n) : ℝ := matchingWeight lam M.1 / perfectPartFn lam
  have hwP_nn (M : PerfectMatching n) : 0 ≤ wP M :=
    (div_pos (matchingWeight_pos hlam M.1) (perfectPartFn_pos hlam)).le
  have hwP_sum : ∑ M : PerfectMatching n, wP M = 1 := by
    simp only [wP, ← sum_div, ← perfectPartFn_def]; exact div_self (perfectPartFn_pos hlam).ne'
  have hmean_P : a = ∑ F : PerfectMatching n, wP F * f (MatchingSpace.perfect F) := by
    dsimp only [a]
    rw [stationaryExp_def, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ perfectBlock n)]
    have h0 : ∑ x ∈ univ.filter (· ∉ perfectBlock n), μP x * f x = 0 :=
      sum_eq_zero fun x hx ↦ by
        dsimp only [μP]; rw [condDist_of_notMem (mem_filter.mp hx).2, zero_mul]
    rw [h0, add_zero, show univ.filter (· ∈ perfectBlock n) = perfectBlock n by ext x; simp,
      perfectBlock_def, sum_image MatchingSpace.perfect_injective.injOn]
    exact sum_congr rfl fun F _ ↦ by
      dsimp only [μP]; rw [condDist_perfectBlock_perfect hlam hw_pos F]
  let varP : ℝ := ∑ M : PerfectMatching n, wP M * (f (MatchingSpace.perfect M) - a) ^ 2
  have hvarP_nn : 0 ≤ varP := sum_nonneg fun M _ ↦ mul_nonneg (hwP_nn M) (sq_nonneg _)
  have hvarP_eq : varP = (1 / 2 : ℝ) * ∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
      wP J * wP F * (f (MatchingSpace.perfect J) - f (MatchingSpace.perfect F)) ^ 2 := by
    have hpt (J F : PerfectMatching n) :
        wP J * wP F * (f (MatchingSpace.perfect J) - f (MatchingSpace.perfect F)) ^ 2 =
          wP F * (wP J * (f (MatchingSpace.perfect J) - a) ^ 2) +
            wP J * (wP F * (f (MatchingSpace.perfect F) - a) ^ 2) -
            2 * (wP J * (f (MatchingSpace.perfect J) - a)) *
              (wP F * (f (MatchingSpace.perfect F) - a)) := by ring
    have hcenter : ∑ J : PerfectMatching n, wP J * (f (MatchingSpace.perfect J) - a) = 0 := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hwP_sum, one_mul, ← hmean_P, sub_self]
    have hdouble : (∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
        wP J * wP F * (f (MatchingSpace.perfect J) - f (MatchingSpace.perfect F)) ^ 2) =
        2 * varP := by
      simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hwP_sum, one_mul,
        hcenter, mul_zero, sub_zero]
      dsimp only [varP]; ring
    rw [hdouble]; ring
  have hvarP_le : varP ≤ 32 * (n : ℝ) ^ 4 * dirichletForm P π f := by
    rw [hvarP_eq]; exact sum_sq_sub_perfectBlock_ideal_le_dirichletForm hlam f
  have hvar0 : stationaryVar π f ≤ ∑ s : MatchingSpace n, π s * (f s - a) ^ 2 :=
    stationaryVar_le_sum_sq_sub hprob f a
  have hsplit : (∑ s : MatchingSpace n, π s * (f s - a) ^ 2) =
      (1 / ((n : ℝ) ^ 2 + 1)) * varP +
      (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
        ∑ I : NearPerfectMatching n u z,
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
            (f (MatchingSpace.nearPerfect I) - a) ^ 2) := by
    rw [MatchingSpace.sum_univ]; congr 1
    · dsimp only [varP]; rw [mul_sum]; refine sum_congr rfl fun J _ ↦ ?_
      change jsvStationary lam wStar (MatchingSpace.perfect J) * _ = _
      rw [jsvStationary_apply, jsvUnnormWeight_perfect, jsvPartFn_ideal hlam]
      have hZ0 := (perfectPartFn_pos hlam).ne'; have hn2 : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
      dsimp only [wP]; field_simp [hZ0, hn2]
    · refine sum_congr rfl fun u _ ↦ sum_congr rfl fun z _ ↦ ?_
      rw [mul_sum]; refine sum_congr rfl fun I _ ↦ ?_
      change jsvStationary lam wStar (MatchingSpace.nearPerfect I) * _ = _
      have hZstar := jsvPartFn_ideal hlam
      have hideal := idealHoleWeight_mul_nearPerfectPartFn hlam u z
      have hZ0 := (perfectPartFn_pos hlam).ne'; have hn2 : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
      have hZuz := (nearPerfectPartFn_pos hlam u z).ne'
      rw [jsvStationary_apply, jsvUnnormWeight_nearPerfect, hZstar]
      have hw_eq : wStar u z = perfectPartFn lam / nearPerfectPartFn lam u z := by
        rw [← hideal, mul_div_cancel_right₀ _ hZuz]
      rw [hw_eq]; field_simp [hZ0, hn2, hZuz]
  have hnear_le (u z : Fin n) :
      (∑ I : NearPerfectMatching n u z,
        (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
          (f (MatchingSpace.nearPerfect I) - a) ^ 2) ≤
      2 * (∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
        (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
          (f (MatchingSpace.nearPerfect I) - f (MatchingSpace.perfect (couplePerfect I F))) ^ 2) +
      2 * varP := by
    have htri (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
        (f (MatchingSpace.nearPerfect I) - a) ^ 2 ≤
          2 * (f (MatchingSpace.nearPerfect I) -
            f (MatchingSpace.perfect (couplePerfect I F))) ^ 2 +
          2 * (f (MatchingSpace.perfect (couplePerfect I F)) - a) ^ 2 := by
      nlinarith [sq_nonneg ((f (MatchingSpace.nearPerfect I) -
        f (MatchingSpace.perfect (couplePerfect I F))) -
        (f (MatchingSpace.perfect (couplePerfect I F)) - a))]
    have hlhs : (∑ I : NearPerfectMatching n u z,
        (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
          (f (MatchingSpace.nearPerfect I) - a) ^ 2) =
        ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
            (f (MatchingSpace.nearPerfect I) - a) ^ 2 := by
      refine sum_congr rfl fun I _ ↦ ?_
      have hF :
          ∑ F : PerfectMatching n, (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F =
            matchingWeight lam I.1 / nearPerfectPartFn lam u z := by
        rw [← mul_sum, hwP_sum, mul_one]
      rw [← sum_mul, hF]
    have hmarg : (∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
        (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
          (f (MatchingSpace.perfect (couplePerfect I F)) - a) ^ 2) = varP := by
      rw [← Fintype.sum_prod_type (f := fun p : NearPerfectMatching n u z × PerfectMatching n ↦
        (matchingWeight lam p.1.1 / nearPerfectPartFn lam u z) * wP p.2 *
          (f (MatchingSpace.perfect (couplePerfect p.1 p.2)) - a) ^ 2)]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (NearPerfectMatching n u z ×
          PerfectMatching n))) (t := (univ : Finset (PerfectMatching n)))
        (g := fun p ↦ couplePerfect p.1 p.2) (fun _ _ ↦ mem_univ _)]
      dsimp only [varP]; refine sum_congr rfl fun J _ ↦ ?_
      have hfib : ∑ p ∈ univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
            couplePerfect p.1 p.2 = J),
          matchingWeight lam p.1.1 / nearPerfectPartFn lam u z * wP p.2 *
            (f (MatchingSpace.perfect (couplePerfect p.1 p.2)) - a) ^ 2 =
          (∑ p ∈ univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
              couplePerfect p.1 p.2 = J),
            matchingWeight lam p.1.1 / nearPerfectPartFn lam u z * wP p.2) *
            (f (MatchingSpace.perfect J) - a) ^ 2 := by
        rw [sum_mul]; refine sum_congr rfl fun p hp ↦ ?_
        have hcpl : couplePerfect p.1 p.2 = J := (mem_filter.mp hp).2
        rw [hcpl]
      rw [hfib]; congr 1
      dsimp only [wP]; exact couple_I_J_marginal hlam J
    rw [hlhs, ← hmarg, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun I _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun F _ ↦ ?_
    have hc_nn : 0 ≤ (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F :=
      mul_nonneg (div_pos (matchingWeight_pos hlam I.1) (nearPerfectPartFn_pos hlam u z)).le
        (hwP_nn F)
    exact (mul_le_mul_of_nonneg_left (htri I F) hc_nn).trans_eq (by ring)
  have hsum_near : (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
      ∑ I : NearPerfectMatching n u z,
        (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
          (f (MatchingSpace.nearPerfect I) - a) ^ 2) ≤
      2 * (16 * (n : ℝ) ^ 3 * dirichletForm P π f) +
        (2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) * varP := by
    have hinv_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) ^ 2 + 1) := by positivity
    have h1 : (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
        ∑ I : NearPerfectMatching n u z,
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
            (f (MatchingSpace.nearPerfect I) - a) ^ 2) ≤
        2 * (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
          ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
            (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
              (f (MatchingSpace.nearPerfect I) -
                f (MatchingSpace.perfect (couplePerfect I F))) ^ 2) +
        (2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) * varP := by
      have hterm := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin n))) ↦
        sum_le_sum fun z (_ : z ∈ (univ : Finset (Fin n))) ↦
          mul_le_mul_of_nonneg_left (hnear_le u z) hinv_nn
      refine hterm.trans_eq ?_
      simp_rw [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hdir_sum : 2 * (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
        ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
            (f (MatchingSpace.nearPerfect I) -
              f (MatchingSpace.perfect (couplePerfect I F))) ^ 2) ≤
        2 * (16 * (n : ℝ) ^ 3 * dirichletForm P π f) :=
      mul_le_mul_of_nonneg_left (sum_sq_sub_couplePerfect_le_dirichletForm hlam f)
        (by norm_num : (0 : ℝ) ≤ 2)
    have hadd_dir : 2 * (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
        ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
            (f (MatchingSpace.nearPerfect I) -
              f (MatchingSpace.perfect (couplePerfect I F))) ^ 2) +
        (2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) * varP ≤
        2 * (16 * (n : ℝ) ^ 3 * dirichletForm P π f) +
        (2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) * varP :=
      add_le_add_left hdir_sum _
    exact h1.trans hadd_dir
  have hvarP_coeff : (1 + 2 * (n : ℝ) ^ 2) / ((n : ℝ) ^ 2 + 1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 + 1)]; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, sum_empty, add_zero] at hsplit hvar0 ⊢
    rw [show varP = 0 from by
      have h0 : a = f (MatchingSpace.perfect ((perfectMatchingEquivPerm 0).symm 1)) := by
        rw [hmean_P]
        have huniv : (univ : Finset (PerfectMatching 0)) =
            {(perfectMatchingEquivPerm 0).symm 1} := by
          ext M; simp only [mem_univ, mem_singleton, true_iff]; apply PerfectMatching.ext
          ext ⟨i, hi⟩; exact Fin.elim0 i
        rw [huniv, sum_singleton]
        have hw1 : wP ((perfectMatchingEquivPerm 0).symm 1) = 1 := by
          simpa [huniv] using hwP_sum
        rw [hw1, one_mul]
      dsimp only [varP]; refine sum_eq_zero fun M _ ↦ ?_
      have hM : M = (perfectMatchingEquivPerm 0).symm 1 := by
        apply PerfectMatching.ext; ext ⟨i, hi⟩; exact Fin.elim0 i
      rw [hM, h0, sub_self, zero_pow two_ne_zero, mul_zero]] at hsplit
    rw [hsplit] at hvar0
    linarith [stationaryVar_nonneg hprob.nonneg f,
      matchingSpace_dirichletForm_nonneg hlam hw_pos f]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn3_le_n4 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := by ring
        _ ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = (n : ℝ) ^ 4 := by ring
    have hvar_tot : stationaryVar π f ≤
        32 * (n : ℝ) ^ 3 * dirichletForm P π f + 2 * varP := by
      have h1 : stationaryVar π f ≤ (1 / ((n : ℝ) ^ 2 + 1)) * varP +
          (2 * (16 * (n : ℝ) ^ 3 * dirichletForm P π f) +
            (2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) * varP) :=
        hvar0.trans (hsplit.trans_le (add_le_add_right hsum_near _))
      have hcomb : (1 / ((n : ℝ) ^ 2 + 1)) * varP + (2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) * varP =
          ((1 + 2 * (n : ℝ) ^ 2) / ((n : ℝ) ^ 2 + 1)) * varP := by ring
      have h2var := mul_le_mul_of_nonneg_right hvarP_coeff hvarP_nn
      linarith
    have h1 : 32 * (n : ℝ) ^ 3 * dirichletForm P π f ≤ 32 * (n : ℝ) ^ 4 * dirichletForm P π f :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn3_le_n4 (by norm_num)) hdir_nn
    linarith

/-- Full variational relaxation-time bound under ideal hole weights: for positive activities
$\lambda$, $\tau_{\mathrm{rel}}(\lambda, w^*) \le 96 n^4$. -/
theorem fullRelaxationTime_ideal_le {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) :
    fullRelaxationTime lam (idealHoleWeight lam) ≤ 96 * (n : ℝ) ^ 4 := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  change fullRelaxationTime lam wStar ≤ 96 * (n : ℝ) ^ 4
  rw [fullRelaxationTime_def]
  exact variationalRelaxationTime_le_of_isPoincareConstant (by positivity)
    ((isPoincareConstant_iff _ _ _).mpr (fullRelaxationTime_ideal_var_le hlam))

/-- Full variational relaxation-time bound under rough hole weights: for positive activities
$\lambda$ and any rough hole weights $w$, $\tau_{\mathrm{rel}}(\lambda, w) \le 1536 n^4$. -/
theorem fullRelaxationTime_rough_le {n : ℕ} {lam w : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (hw : IsRoughHoleWeight lam w) :
    fullRelaxationTime lam w ≤ 1536 * (n : ℝ) ^ 4 := by
  linarith [fullRelaxationTime_le_of_isRoughHoleWeight hlam hw, fullRelaxationTime_ideal_le hlam]

private theorem fullRelaxationTime_scaledHoleWeight_ideal_var_le {n : ℕ}
    {lam : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j) (f : MatchingSpace n → ℝ) :
    stationaryVar (jsvStationary lam (scaledHoleWeight (idealHoleWeight lam))) f ≤
      160 * (n : ℝ) ^ 4 *
        dirichletForm (jsvMatrix lam (scaledHoleWeight (idealHoleWeight lam)))
          (jsvStationary lam (scaledHoleWeight (idealHoleWeight lam))) f := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  let wSc : Matrix (Fin n) (Fin n) ℝ := scaledHoleWeight wStar
  have hwStar_pos : ∀ u z, 0 < wStar u z := idealHoleWeight_pos hlam
  have hwSc_pos : ∀ u z, 0 < wSc u z := fun u z ↦ by
    dsimp only [wSc]; rw [scaledHoleWeight_apply]
    exact div_pos (hwStar_pos u z) (pow_pos (Nat.cast_pos.mpr u.pos) 2)
  let π := jsvStationary lam wSc
  let P := jsvMatrix lam wSc
  let πStar := jsvStationary lam wStar
  let PStar := jsvMatrix lam wStar
  change stationaryVar π f ≤ 160 * (n : ℝ) ^ 4 * dirichletForm P π f
  have hprob := isProbDist_jsvStationary hlam hwSc_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : stationaryVar π f = 0 := by
      have hmean : stationaryExp π f =
          f (MatchingSpace.perfect ((perfectMatchingEquivPerm 0).symm 1)) := by
        rw [stationaryExp_def, MatchingSpace.sum_univ]
        simp only [Finset.univ_eq_empty, sum_empty, add_zero]
        have huniv : (univ : Finset (PerfectMatching 0)) =
            {(perfectMatchingEquivPerm 0).symm 1} := by
          ext M; simp only [mem_univ, mem_singleton, true_iff]; apply PerfectMatching.ext
          ext ⟨i, hi⟩; exact Fin.elim0 i
        rw [huniv, sum_singleton]
        have hsum1 : π (MatchingSpace.perfect ((perfectMatchingEquivPerm 0).symm 1)) = 1 := by
          have hs := hprob.sum_eq_one
          change ∑ s : MatchingSpace 0, π s = 1 at hs
          rw [MatchingSpace.sum_univ] at hs
          simp only [Finset.univ_eq_empty, sum_empty, add_zero, huniv, sum_singleton] at hs
          exact hs
        rw [hsum1, one_mul]
      rw [stationaryVar_def, MatchingSpace.sum_univ]
      simp only [Finset.univ_eq_empty, sum_empty, add_zero]
      refine sum_eq_zero fun M _ ↦ ?_
      have hM : M = (perfectMatchingEquivPerm 0).symm 1 := by
        apply PerfectMatching.ext; ext ⟨i, hi⟩; exact Fin.elim0 i
      rw [hM, hmean, sub_self, zero_pow two_ne_zero, mul_zero]
    rw [hzero]
    exact mul_nonneg (by positivity) (matchingSpace_dirichletForm_nonneg hlam hwSc_pos f)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_sq : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
    have hZ0 := perfectPartFn_pos hlam
    have hZsc : jsvPartFn lam wSc = 2 * perfectPartFn lam := by
      rw [jsvPartFn_eq]
      have hsum : ∑ u : Fin n, ∑ z : Fin n, wSc u z * nearPerfectPartFn lam u z =
          perfectPartFn lam := by
        have hterm (u z : Fin n) : wSc u z * nearPerfectPartFn lam u z =
            perfectPartFn lam / (n : ℝ) ^ 2 := by
          dsimp only [wSc]; rw [scaledHoleWeight_apply, div_mul_eq_mul_div,
            idealHoleWeight_mul_nearPerfectPartFn hlam u z]
        simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_sq.ne']
      rw [hsum]; ring
    have hZstar : jsvPartFn lam wStar = ((n : ℝ) ^ 2 + 1) * perfectPartFn lam :=
      jsvPartFn_ideal hlam
    have hπ_sc_ge_half (s : MatchingSpace n) : (1 / 2 : ℝ) * πStar s ≤ π s := by
      rcases MatchingSpace.cases s with ⟨M, rfl⟩ | ⟨u, z, M, rfl⟩
      · change (1 / 2 : ℝ) * jsvStationary lam wStar (MatchingSpace.perfect M) ≤
          jsvStationary lam wSc (MatchingSpace.perfect M)
        rw [jsvStationary_apply, jsvStationary_apply, jsvUnnormWeight_perfect,
          jsvUnnormWeight_perfect, hZsc, hZstar]
        have hpos := matchingWeight_pos hlam M.1
        rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hn_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
        nlinarith [mul_nonneg hpos.le hZ0.le]
      · change (1 / 2 : ℝ) * jsvStationary lam wStar (MatchingSpace.nearPerfect M) ≤
          jsvStationary lam wSc (MatchingSpace.nearPerfect M)
        rw [jsvStationary_apply, jsvStationary_apply, jsvUnnormWeight_nearPerfect,
          jsvUnnormWeight_nearPerfect, hZsc, hZstar]
        dsimp only [wSc]; rw [scaledHoleWeight_apply]
        have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + 1 := by linarith
        have hpos := mul_pos (hwStar_pos u z) (matchingWeight_pos hlam M.1)
        have hden : 2 * (n : ℝ) ^ 2 * perfectPartFn lam ≤
            2 * (((n : ℝ) ^ 2 + 1) * perfectPartFn lam) := by
          have hm := mul_le_mul_of_nonneg_right hn2_le
            (by positivity : (0 : ℝ) ≤ 2 * perfectPartFn lam)
          linarith
        calc (1 / 2 : ℝ) * (wStar u z * matchingWeight lam M.1 /
              (((n : ℝ) ^ 2 + 1) * perfectPartFn lam))
            = wStar u z * matchingWeight lam M.1 /
                (2 * (((n : ℝ) ^ 2 + 1) * perfectPartFn lam)) := by
              field_simp [hn_sq.ne', hZ0.ne']
          _ ≤ wStar u z * matchingWeight lam M.1 / (2 * (n : ℝ) ^ 2 * perfectPartFn lam) :=
              div_le_div_of_nonneg_left hpos.le (by positivity) hden
          _ = wStar u z / (n : ℝ) ^ 2 * matchingWeight lam M.1 / (2 * perfectPartFn lam) := by
              field_simp [hn_sq.ne', hZ0.ne']
    have hdir_comp : dirichletForm PStar πStar f ≤ 2 * dirichletForm P π f := by
      rw [dirichletForm_def, dirichletForm_def, mul_left_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [mul_sum]; refine sum_le_sum fun s₁ _ ↦ ?_
      rw [mul_sum]; refine sum_le_sum fun s₂ _ ↦ ?_
      by_cases heq : s₁ = s₂
      · subst heq; simp
      · by_cases hadj : IsJSVAdjacent s₁ s₂
        · change πStar s₁ * PStar s₁ s₂ * _ ≤ 2 * (π s₁ * P s₁ s₂ * _)
          rw [jsvStationary_mul_jsvMatrix_of_adj hlam hwStar_pos hadj,
            jsvStationary_mul_jsvMatrix_of_adj hlam hwSc_pos hadj]
          have hm : min (πStar s₁) (πStar s₂) ≤ 2 * min (π s₁) (π s₂) := by
            rw [mul_min_of_nonneg _ _ (by norm_num)]
            exact min_le_min (by linarith [hπ_sc_ge_half s₁]) (by linarith [hπ_sc_ge_half s₂])
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
            (sq_nonneg _)).trans_eq (by ring)
        · change jsvStationary lam wStar s₁ * jsvMatrix lam wStar s₁ s₂ * _ ≤
            2 * (jsvStationary lam wSc s₁ * jsvMatrix lam wSc s₁ s₂ * _)
          rw [jsvMatrix_of_not_adj lam wStar heq hadj, jsvMatrix_of_not_adj lam wSc heq hadj]; simp
    let μP : MatchingSpace n → ℝ := condDist π (perfectBlock n)
    let a := stationaryExp μP f
    let wP (M : PerfectMatching n) : ℝ := matchingWeight lam M.1 / perfectPartFn lam
    have hwP_nn (M : PerfectMatching n) : 0 ≤ wP M :=
      (div_pos (matchingWeight_pos hlam M.1) (perfectPartFn_pos hlam)).le
    have hwP_sum : ∑ M : PerfectMatching n, wP M = 1 := by
      simp only [wP, ← sum_div, ← perfectPartFn_def]; exact div_self (perfectPartFn_pos hlam).ne'
    have hmean_P : a = ∑ F : PerfectMatching n, wP F * f (MatchingSpace.perfect F) := by
      dsimp only [a]
      rw [stationaryExp_def, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ perfectBlock n)]
      have h0 : ∑ x ∈ univ.filter (· ∉ perfectBlock n), μP x * f x = 0 :=
        sum_eq_zero fun x hx ↦ by
          dsimp only [μP]; rw [condDist_of_notMem (mem_filter.mp hx).2, zero_mul]
      rw [h0, add_zero, show univ.filter (· ∈ perfectBlock n) = perfectBlock n by ext x; simp,
        perfectBlock_def, sum_image MatchingSpace.perfect_injective.injOn]
      exact sum_congr rfl fun F _ ↦ by
        dsimp only [μP]; rw [condDist_perfectBlock_perfect hlam hwSc_pos F]
    let varP : ℝ := ∑ M : PerfectMatching n, wP M * (f (MatchingSpace.perfect M) - a) ^ 2
    have hvarP_eq : varP = (1 / 2 : ℝ) * ∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
        wP J * wP F * (f (MatchingSpace.perfect J) - f (MatchingSpace.perfect F)) ^ 2 := by
      have hpt (J F : PerfectMatching n) :
          wP J * wP F * (f (MatchingSpace.perfect J) - f (MatchingSpace.perfect F)) ^ 2 =
            wP F * (wP J * (f (MatchingSpace.perfect J) - a) ^ 2) +
              wP J * (wP F * (f (MatchingSpace.perfect F) - a) ^ 2) -
              2 * (wP J * (f (MatchingSpace.perfect J) - a)) *
                (wP F * (f (MatchingSpace.perfect F) - a)) := by ring
      have hcenter : ∑ J : PerfectMatching n, wP J * (f (MatchingSpace.perfect J) - a) = 0 := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hwP_sum, one_mul, ← hmean_P, sub_self]
      have hdouble : (∑ J : PerfectMatching n, ∑ F : PerfectMatching n,
          wP J * wP F * (f (MatchingSpace.perfect J) - f (MatchingSpace.perfect F)) ^ 2) =
          2 * varP := by
        simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hwP_sum, one_mul,
          hcenter, mul_zero, sub_zero]
        dsimp only [varP]; ring
      rw [hdouble]; ring
    have hvarP_le : varP ≤ 32 * (n : ℝ) ^ 4 * dirichletForm PStar πStar f := by
      rw [hvarP_eq]; exact sum_sq_sub_perfectBlock_ideal_le_dirichletForm hlam f
    have hvar0 : stationaryVar π f ≤ ∑ s : MatchingSpace n, π s * (f s - a) ^ 2 :=
      stationaryVar_le_sum_sq_sub hprob f a
    have hsplit : (∑ s : MatchingSpace n, π s * (f s - a) ^ 2) =
        (1 / 2 : ℝ) * varP +
        (∑ u : Fin n, ∑ z : Fin n, (1 / (2 * (n : ℝ) ^ 2)) *
          ∑ I : NearPerfectMatching n u z,
            (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
              (f (MatchingSpace.nearPerfect I) - a) ^ 2) := by
      rw [MatchingSpace.sum_univ]; congr 1
      · dsimp only [varP]; rw [mul_sum]; refine sum_congr rfl fun J _ ↦ ?_
        change jsvStationary lam wSc (MatchingSpace.perfect J) * _ = _
        rw [jsvStationary_apply, jsvUnnormWeight_perfect, hZsc]
        dsimp only [wP]; field_simp [hZ0.ne']
      · refine sum_congr rfl fun u _ ↦ sum_congr rfl fun z _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun I _ ↦ ?_
        change jsvStationary lam wSc (MatchingSpace.nearPerfect I) * _ = _
        have hideal := idealHoleWeight_mul_nearPerfectPartFn hlam u z
        have hZuz := (nearPerfectPartFn_pos hlam u z).ne'
        rw [jsvStationary_apply, jsvUnnormWeight_nearPerfect, hZsc]
        dsimp only [wSc]; rw [scaledHoleWeight_apply]
        have hw_eq : wStar u z = perfectPartFn lam / nearPerfectPartFn lam u z := by
          rw [← hideal, mul_div_cancel_right₀ _ hZuz]
        rw [hw_eq]; field_simp [hZ0.ne', hn_sq.ne', hZuz]
    have hnear_le (u z : Fin n) :
        (∑ I : NearPerfectMatching n u z,
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
            (f (MatchingSpace.nearPerfect I) - a) ^ 2) ≤
        2 * (∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
            (f (MatchingSpace.nearPerfect I) -
              f (MatchingSpace.perfect (couplePerfect I F))) ^ 2) +
        2 * varP := by
      have htri (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
          (f (MatchingSpace.nearPerfect I) - a) ^ 2 ≤
            2 * (f (MatchingSpace.nearPerfect I) -
              f (MatchingSpace.perfect (couplePerfect I F))) ^ 2 +
            2 * (f (MatchingSpace.perfect (couplePerfect I F)) - a) ^ 2 := by
        nlinarith [sq_nonneg ((f (MatchingSpace.nearPerfect I) -
          f (MatchingSpace.perfect (couplePerfect I F))) -
          (f (MatchingSpace.perfect (couplePerfect I F)) - a))]
      have hlhs : (∑ I : NearPerfectMatching n u z,
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
            (f (MatchingSpace.nearPerfect I) - a) ^ 2) =
          ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
            (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
              (f (MatchingSpace.nearPerfect I) - a) ^ 2 := by
        refine sum_congr rfl fun I _ ↦ ?_
        have hF : ∑ F : PerfectMatching n,
            (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F =
            matchingWeight lam I.1 / nearPerfectPartFn lam u z := by
          rw [← mul_sum, hwP_sum, mul_one]
        rw [← sum_mul, hF]
      have hmarg : (∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
            (f (MatchingSpace.perfect (couplePerfect I F)) - a) ^ 2) = varP := by
        rw [← Fintype.sum_prod_type (f := fun p : NearPerfectMatching n u z × PerfectMatching n ↦
          (matchingWeight lam p.1.1 / nearPerfectPartFn lam u z) * wP p.2 *
            (f (MatchingSpace.perfect (couplePerfect p.1 p.2)) - a) ^ 2)]
        rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (NearPerfectMatching n u z ×
            PerfectMatching n))) (t := (univ : Finset (PerfectMatching n)))
          (g := fun p ↦ couplePerfect p.1 p.2) (fun _ _ ↦ mem_univ _)]
        dsimp only [varP]; refine sum_congr rfl fun J _ ↦ ?_
        have hfib : ∑ p ∈ univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
              couplePerfect p.1 p.2 = J),
            matchingWeight lam p.1.1 / nearPerfectPartFn lam u z * wP p.2 *
              (f (MatchingSpace.perfect (couplePerfect p.1 p.2)) - a) ^ 2 =
            (∑ p ∈ univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
                couplePerfect p.1 p.2 = J),
              matchingWeight lam p.1.1 / nearPerfectPartFn lam u z * wP p.2) *
              (f (MatchingSpace.perfect J) - a) ^ 2 := by
          rw [sum_mul]; refine sum_congr rfl fun p hp ↦ ?_
          have hcpl : couplePerfect p.1 p.2 = J := (mem_filter.mp hp).2
          rw [hcpl]
        rw [hfib]; congr 1
        dsimp only [wP]; exact couple_I_J_marginal hlam J
      rw [hlhs, ← hmarg, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun I _ ↦ ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun F _ ↦ ?_
      have hc_nn : 0 ≤ (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F :=
        mul_nonneg (div_pos (matchingWeight_pos hlam I.1) (nearPerfectPartFn_pos hlam u z)).le
          (hwP_nn F)
      exact (mul_le_mul_of_nonneg_left (htri I F) hc_nn).trans_eq (by ring)
    have hcoeff_nn : 0 ≤ ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 := by positivity
    have hcoeff_le : ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 ≤ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      rw [div_le_iff₀ hn_sq]; nlinarith
    have hsum_near : (∑ u : Fin n, ∑ z : Fin n, (1 / (2 * (n : ℝ) ^ 2)) *
        ∑ I : NearPerfectMatching n u z,
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
            (f (MatchingSpace.nearPerfect I) - a) ^ 2) ≤
        ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 *
          (16 * (n : ℝ) ^ 3 * dirichletForm PStar πStar f) + varP := by
      have h1 : (∑ u : Fin n, ∑ z : Fin n, (1 / (2 * (n : ℝ) ^ 2)) *
          ∑ I : NearPerfectMatching n u z,
            (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
              (f (MatchingSpace.nearPerfect I) - a) ^ 2) ≤
          ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 *
            (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
              ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
                (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
                  (f (MatchingSpace.nearPerfect I) -
                    f (MatchingSpace.perfect (couplePerfect I F))) ^ 2) +
          varP := by
        have hinv2_nn : (0 : ℝ) ≤ 1 / (2 * (n : ℝ) ^ 2) := by positivity
        have hterm := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin n))) ↦
          sum_le_sum fun z (_ : z ∈ (univ : Finset (Fin n))) ↦
            mul_le_mul_of_nonneg_left (hnear_le u z) hinv2_nn
        have hc1 : (∑ u : Fin n, ∑ z : Fin n, (1 / (2 * (n : ℝ) ^ 2)) * (2 *
            ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
              matchingWeight lam I.1 / nearPerfectPartFn lam u z * wP F *
                (f (MatchingSpace.nearPerfect I) -
                  f (MatchingSpace.perfect (couplePerfect I F))) ^ 2)) =
            ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 *
              ∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
                ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
                  matchingWeight lam I.1 / nearPerfectPartFn lam u z * wP F *
                    (f (MatchingSpace.nearPerfect I) -
                      f (MatchingSpace.perfect (couplePerfect I F))) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
          rw [mul_sum]; refine sum_congr rfl fun z _ ↦ ?_
          have hn2 : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hn_sq.ne', hn2]
        have hc2 : (∑ _u : Fin n, ∑ _z : Fin n, (1 / (2 * (n : ℝ) ^ 2)) * (2 * varP)) = varP := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_sq.ne']
        refine hterm.trans_eq ?_
        simp_rw [mul_add, sum_add_distrib]
        rw [hc1, hc2]
      have hdir_sum : ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 *
          (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
            ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
              (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
                (f (MatchingSpace.nearPerfect I) -
                  f (MatchingSpace.perfect (couplePerfect I F))) ^ 2) ≤
          ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 *
            (16 * (n : ℝ) ^ 3 * dirichletForm PStar πStar f) :=
        mul_le_mul_of_nonneg_left (sum_sq_sub_couplePerfect_le_dirichletForm hlam f) hcoeff_nn
      have hadd_dir : ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 *
          (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
            ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
              (matchingWeight lam I.1 / nearPerfectPartFn lam u z) * wP F *
                (f (MatchingSpace.nearPerfect I) -
                  f (MatchingSpace.perfect (couplePerfect I F))) ^ 2) + varP ≤
          ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 *
            (16 * (n : ℝ) ^ 3 * dirichletForm PStar πStar f) + varP :=
        add_le_add_left hdir_sum varP
      exact h1.trans hadd_dir
    have hdirStar_nn := matchingSpace_dirichletForm_nonneg hlam hwStar_pos f
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn3_le_n4 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := by ring
        _ ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = (n : ℝ) ^ 4 := by ring
    have hfirst_le :
        ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * (16 * (n : ℝ) ^ 3 * dirichletForm PStar πStar f) ≤
          32 * (n : ℝ) ^ 4 * dirichletForm PStar πStar f := by
      have hstep :
          ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * (16 * (n : ℝ) ^ 3 * dirichletForm PStar πStar f) ≤
            2 * (16 * (n : ℝ) ^ 3 * dirichletForm PStar πStar f) :=
        mul_le_mul_of_nonneg_right hcoeff_le (mul_nonneg (by positivity) hdirStar_nn)
      have h34 : 2 * (16 * (n : ℝ) ^ 3 * dirichletForm PStar πStar f) ≤
          32 * (n : ℝ) ^ 4 * dirichletForm PStar πStar f := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn3_le_n4 (by norm_num : (0 : ℝ) ≤ 32)) hdirStar_nn
        linarith
      exact hstep.trans h34
    have htot_star : stationaryVar π f ≤ 80 * (n : ℝ) ^ 4 * dirichletForm PStar πStar f := by
      have hvar_split : stationaryVar π f ≤ (1 / 2 : ℝ) * varP +
          (((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 *
            (16 * (n : ℝ) ^ 3 * dirichletForm PStar πStar f) + varP) :=
        hvar0.trans (hsplit.trans_le (add_le_add_right hsum_near _))
      linarith
    have htot := htot_star.trans (mul_le_mul_of_nonneg_left hdir_comp (by positivity))
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
      (matchingSpace_dirichletForm_nonneg hlam hwSc_pos f)]

/-- Full variational relaxation-time bound under ideal scaled hole weights:
$\tau_{\mathrm{rel}}(\lambda, w^* / n^2) \le 160 n^4$. -/
theorem fullRelaxationTime_scaledHoleWeight_ideal_le {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) :
    fullRelaxationTime lam (scaledHoleWeight (idealHoleWeight lam)) ≤ 160 * (n : ℝ) ^ 4 := by
  let wSc : Matrix (Fin n) (Fin n) ℝ := scaledHoleWeight (idealHoleWeight lam)
  change fullRelaxationTime lam wSc ≤ 160 * (n : ℝ) ^ 4
  rw [fullRelaxationTime_def]
  exact variationalRelaxationTime_le_of_isPoincareConstant (by positivity)
    ((isPoincareConstant_iff _ _ _).mpr (fullRelaxationTime_scaledHoleWeight_ideal_var_le hlam))

/-- Full variational relaxation-time bound under rough scaled hole weights:
for any rough hole weights $w$, $\tau_{\mathrm{rel}}(\lambda, w / n^2) \le 2560 n^4$. -/
theorem fullRelaxationTime_scaledHoleWeight_rough_le {n : ℕ} {lam w : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (hw : IsRoughHoleWeight lam w) :
    fullRelaxationTime lam (scaledHoleWeight w) ≤ 2560 * (n : ℝ) ^ 4 := by
  linarith [fullRelaxationTime_scaledHoleWeight_le_of_isRoughHoleWeight hlam hw,
    fullRelaxationTime_scaledHoleWeight_ideal_le hlam]

/-! ### 3. Maximum-Weight Perfect Matching and $O(n^5 \log n)$ Burn-In Mixing -/

/-- A perfect matching maximizing `matchingWeight lam M.1` over `PerfectMatching n`. -/
noncomputable def maxWeightMatching {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ) : PerfectMatching n :=
  let M₀ : PerfectMatching n := (perfectMatchingEquivPerm n).symm 1
  (Finset.exists_max_image (univ : Finset (PerfectMatching n)) (fun M ↦ matchingWeight lam M.1)
    ⟨M₀, mem_univ M₀⟩).choose

theorem maxWeightMatching_def {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ) :
    maxWeightMatching lam =
      let M₀ : PerfectMatching n := (perfectMatchingEquivPerm n).symm 1
      (Finset.exists_max_image (univ : Finset (PerfectMatching n)) (fun M ↦ matchingWeight lam M.1)
        ⟨M₀, mem_univ M₀⟩).choose := by rfl

theorem matchingWeight_le_maxWeightMatching {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (M : PerfectMatching n) :
    matchingWeight lam M.1 ≤ matchingWeight lam (maxWeightMatching lam).1 :=
  let M₀ : PerfectMatching n := (perfectMatchingEquivPerm n).symm 1
  (Finset.exists_max_image (univ : Finset (PerfectMatching n)) (fun M ↦ matchingWeight lam M.1)
    ⟨M₀, mem_univ M₀⟩).choose_spec.2 M (mem_univ M)

theorem perfectPartFn_le_factorial_mul_maxWeightMatching {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ) :
    perfectPartFn lam ≤ (n.factorial : ℝ) * matchingWeight lam (maxWeightMatching lam).1 := by
  rw [perfectPartFn_def]
  refine (Finset.sum_le_sum fun M _ ↦ matchingWeight_le_maxWeightMatching lam M).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_perfectMatching, nsmul_eq_mul]

/-- Lower bound on the stationary probability of `maxWeightMatching lam` under rough hole weights:
$\pi(M_{\max}) \ge \frac{1}{(1 + 2 n^2) n!}$. -/
theorem jsvStationary_maxWeightMatching_ge_of_isRoughHoleWeight {n : ℕ}
    {lam w : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j)
    (hw : IsRoughHoleWeight lam w) :
    1 / ((1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ)) ≤
      jsvStationary lam w (MatchingSpace.perfect (maxWeightMatching lam)) := by
  have hw_pos := hw.pos hlam
  have hZ_pos := jsvPartFn_pos hlam hw_pos
  have hZ_le : jsvPartFn lam w ≤
      matchingWeight lam (maxWeightMatching lam).1 * ((1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ)) :=
    (jsvPartFn_le_of_isRoughHoleWeight hlam hw).trans (by
      rw [mul_comm (matchingWeight lam (maxWeightMatching lam).1), mul_assoc]
      exact mul_le_mul_of_nonneg_left (perfectPartFn_le_factorial_mul_maxWeightMatching lam)
        (by positivity))
  rw [jsvStationary_apply, jsvUnnormWeight_perfect,
    div_le_div_iff₀ (by positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)]) hZ_pos,
    one_mul]
  exact hZ_le

/-- Lower bound on the stationary probability of `maxWeightMatching lam` under scaled rough hole
weights: $\pi_{\mathrm{sc}}(M_{\max}) \ge \frac{1}{3 \, n!}$. -/
theorem jsvStationary_maxWeightMatching_ge_scaledHoleWeight {n : ℕ}
    {lam w : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j)
    (hw : IsRoughHoleWeight lam w) :
    1 / (3 * (n.factorial : ℝ)) ≤
      jsvStationary lam (scaledHoleWeight w) (MatchingSpace.perfect (maxWeightMatching lam)) := by
  have hwSc_pos : ∀ u z, 0 < scaledHoleWeight w u z := fun u z ↦ by
    rw [scaledHoleWeight_apply]
    exact div_pos (hw.pos hlam u z) (pow_pos (Nat.cast_pos.mpr u.pos) 2)
  have hZ_pos := jsvPartFn_pos hlam hwSc_pos
  have hZ_le : jsvPartFn lam (scaledHoleWeight w) ≤
      matchingWeight lam (maxWeightMatching lam).1 * (3 * (n.factorial : ℝ)) :=
    (jsvPartFn_scaledHoleWeight_le hlam hw).trans (by
      rw [mul_comm (matchingWeight lam (maxWeightMatching lam).1), mul_assoc]
      exact mul_le_mul_of_nonneg_left (perfectPartFn_le_factorial_mul_maxWeightMatching lam)
        (by norm_num))
  rw [jsvStationary_apply, jsvUnnormWeight_perfect,
    div_le_div_iff₀ (by positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)]) hZ_pos,
    one_mul]
  exact hZ_le

/-- Explicit burn-in transition count `⌈T * log (1 / (2 * η * p_min))⌉₊`, giving $O(n^5 \log n)$
burn-in mixing when `T = O(n^4)` and `1 / p_min = O(n^2 n!)`. -/
noncomputable def burnInSteps (T pMin η : ℝ) : ℕ :=
  ⌈T * Real.log (1 / (2 * η * pMin))⌉₊

theorem burnInSteps_def (T pMin η : ℝ) :
    burnInSteps T pMin η = ⌈T * Real.log (1 / (2 * η * pMin))⌉₊ := by rfl

/-- Generic total-variation burn-in contraction lemma for the JSV chain started at
`MatchingSpace.perfect (maxWeightMatching lam)`. -/
theorem tvDistVec_pow_maxWeightMatching_le {n : ℕ} (_hn : 1 ≤ n)
    {lam w : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z)
    {T pMin η : ℝ} (hT : 0 < T) (hpMin : 0 < pMin) (hη : 0 < η)
    (hrel : fullRelaxationTime lam w ≤ T)
    (hpi : pMin ≤ jsvStationary lam w (MatchingSpace.perfect (maxWeightMatching lam)))
    {t : ℕ} (ht : burnInSteps T pMin η ≤ t) :
    tvDistVec ((jsvMatrix lam w ^ t) (MatchingSpace.perfect (maxWeightMatching lam)))
      (jsvStationary lam w) ≤ η := by
  classical
  have hP := isStochasticMatrix_jsvMatrix hlam hw
  have hIrr := isIrreducible_jsvMatrix hlam hw
  have hrev := isReversibleMeasure_jsvMatrix hlam hw
  have hprob := isProbDist_jsvStationary hlam hw
  have hspec := spectrum_nonneg_jsvMatrix hlam hw
  have hrel' : variationalRelaxationTime (jsvMatrix lam w) (jsvStationary lam w) ≤ T := by
    rwa [← fullRelaxationTime_def]
  have htv := tvDistVec_pow_le_of_variationalRelaxationTime hP hIrr hrev hprob hspec hT hrel'
    (MatchingSpace.perfect (maxWeightMatching lam)) t
  have hsqrt : √(1 / jsvStationary lam w (MatchingSpace.perfect (maxWeightMatching lam))) ≤
      √(1 / pMin) :=
    Real.sqrt_le_sqrt (one_div_le_one_div_of_le hpMin hpi)
  have ht_real : T * Real.log (1 / (2 * η * pMin)) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have hexp : Real.exp (-((t : ℝ) / T)) ≤ Real.exp (-Real.log (1 / (2 * η * pMin))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ hT, mul_comm]; exact ht_real
  have harg_pos : 0 < 1 / (2 * η * pMin) := by positivity
  have hexp_eq : Real.exp (-Real.log (1 / (2 * η * pMin))) = 2 * η * pMin := by
    rw [Real.exp_neg, Real.exp_log harg_pos, one_div, inv_inv]
  have hpi_le_one : pMin ≤ 1 := hpi.trans (hprob.le_one _)
  have hsqrt_le : √(1 / pMin) * pMin ≤ 1 := by
    have hmul : √(1 / pMin) * pMin = √pMin := by
      have hspos : √pMin ≠ 0 := (Real.sqrt_pos.mpr hpMin).ne'
      rw [one_div, Real.sqrt_inv, inv_mul_eq_div, div_eq_iff hspos, ← Real.sqrt_mul hpMin.le,
        Real.sqrt_mul_self hpMin.le]
    rw [hmul, Real.sqrt_le_one]
    exact hpi_le_one
  calc tvDistVec ((jsvMatrix lam w ^ t) (MatchingSpace.perfect (maxWeightMatching lam)))
        (jsvStationary lam w)
      ≤ (1 / 2 : ℝ) * √(1 / jsvStationary lam w (MatchingSpace.perfect (maxWeightMatching lam))) *
          Real.exp (-((t : ℝ) / T)) := htv
    _ ≤ (1 / 2 : ℝ) * √(1 / pMin) * (2 * η * pMin) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) (hexp.trans_eq hexp_eq)
          (Real.exp_pos _).le (by positivity)
    _ = η * (√(1 / pMin) * pMin) := by ring
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left hsqrt_le hη.le
    _ = η := mul_one η

/-- Burn-in step bound under rough hole weights: `⌈(1536 n^4) log(1 / (2 η p_min))⌉₊` steps
suffice to reach total-variation distance at most `η`, and for `2 ≤ n` and `0 < η ≤ 1/2`,
`burnInSteps` is bounded by $O(n^5 \log(n / η))$. -/
theorem burnInSteps_rough_le {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    (burnInSteps (1536 * (n : ℝ) ^ 4) (1 / ((1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ))) η : ℝ) ≤
      8192 * (n : ℝ) ^ 5 * Real.log ((n : ℝ) / η) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_n_eta : 1 ≤ Real.log ((n : ℝ) / η) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) / η := by rw [le_div_iff₀ hη]; nlinarith
    have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [half_le_log_two]
    calc (1 : ℝ) ≤ 2 * Real.log 2 := h1
      _ = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
      _ = Real.log 4 := by norm_num
      _ ≤ Real.log ((n : ℝ) / η) := Real.log_le_log (by norm_num) h4
  have harg_eq : 1 / (2 * η * (1 / ((1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ)))) =
      (1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ) / (2 * η) := by
    field_simp
  have harg_le : (1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ) / (2 * η) ≤
      ((n : ℝ) / η) ^ (4 * n) := by
    have hnat : (1 + 2 * n ^ 2) * n.factorial ≤ n ^ (4 * n) := by
      have h1 : 1 + 2 * n ^ 2 ≤ n ^ 4 := by
        rcases eq_or_lt_of_le hn with rfl | hn3
        · norm_num
        · have h1sq : 1 ≤ n ^ 2 := by nlinarith
          have h3n : 3 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) (by omega)
          have hn34 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
          have hcube : n ^ 3 = n * n ^ 2 := by ring
          omega
      have h2 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      have h3 : n ^ (4 + n) ≤ n ^ (4 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      calc (1 + 2 * n ^ 2) * n.factorial
          ≤ n ^ 4 * n ^ n := Nat.mul_le_mul h1 h2
        _ = n ^ (4 + n) := by rw [← Nat.pow_add]
        _ ≤ n ^ (4 * n) := h3
    have hreal : (1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ) ≤ (n : ℝ) ^ (4 * n) := by
      exact_mod_cast hnat
    have hdiv_le : (1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ) / (2 * η) ≤
        (n : ℝ) ^ (4 * n) / η := by
      rw [div_le_div_iff₀ (by positivity) hη]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < n) (4 * n)]
    have heta_pow : (η⁻¹ : ℝ) ≤ η⁻¹ ^ (4 * n) := by
      have h1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr (by linarith)
      exact le_self_pow₀ h1 (by omega)
    calc (1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ) / (2 * η)
        ≤ (n : ℝ) ^ (4 * n) / η := hdiv_le
      _ = (n : ℝ) ^ (4 * n) * η⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ (n : ℝ) ^ (4 * n) * η⁻¹ ^ (4 * n) :=
          mul_le_mul_of_nonneg_left heta_pow (by positivity)
      _ = ((n : ℝ) / η) ^ (4 * n) := by rw [← mul_pow, ← div_eq_mul_inv]
  have hlog_le : Real.log (1 / (2 * η * (1 / ((1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ))))) ≤
      4 * (n : ℝ) * Real.log ((n : ℝ) / η) := by
    rw [harg_eq]
    calc Real.log ((1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ) / (2 * η))
        ≤ Real.log (((n : ℝ) / η) ^ (4 * n)) :=
          Real.log_le_log (by positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)]) harg_le
      _ = 4 * (n : ℝ) * Real.log ((n : ℝ) / η) := by rw [Real.log_pow]; push_cast; ring
  have hceil : (burnInSteps (1536 * (n : ℝ) ^ 4)
      (1 / ((1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ))) η : ℝ) <
      1536 * (n : ℝ) ^ 4 * Real.log (1 / (2 * η * (1 / ((1 + 2 * (n : ℝ) ^ 2) *
        (n.factorial : ℝ))))) + 1 := by
    rw [burnInSteps_def]
    exact Nat.ceil_lt_add_one (mul_nonneg (by positivity)
      (Real.log_nonneg (by
        rw [harg_eq, one_le_div (by positivity)]
        nlinarith [Nat.one_le_cast (α := ℝ).mpr (Nat.factorial_pos n)])))
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 5 * Real.log ((n : ℝ) / η) := by
    have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  calc (burnInSteps (1536 * (n : ℝ) ^ 4)
        (1 / ((1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ))) η : ℝ)
      ≤ 1536 * (n : ℝ) ^ 4 * Real.log (1 / (2 * η * (1 / ((1 + 2 * (n : ℝ) ^ 2) *
          (n.factorial : ℝ))))) + 1 := hceil.le
    _ ≤ 1536 * (n : ℝ) ^ 4 * (4 * (n : ℝ) * Real.log ((n : ℝ) / η)) + 1 := by
        gcongr
    _ = 6144 * (n : ℝ) ^ 5 * Real.log ((n : ℝ) / η) + 1 := by ring
    _ ≤ 8192 * (n : ℝ) ^ 5 * Real.log ((n : ℝ) / η) := by linarith

/-- Burn-in step bound under scaled rough hole weights: `⌈(2560 n^4) log(1 / (2 η / (3 n!)))⌉₊`
steps suffice to reach total-variation distance at most `η`, and for `2 ≤ n` and `0 < η ≤ 1/2`,
it is bounded by $O(n^5 \log(n / η))$. -/
theorem burnInSteps_scaled_le {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    (burnInSteps (2560 * (n : ℝ) ^ 4) (1 / (3 * (n.factorial : ℝ))) η : ℝ) ≤
      8192 * (n : ℝ) ^ 5 * Real.log ((n : ℝ) / η) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_n_eta : 1 ≤ Real.log ((n : ℝ) / η) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) / η := by rw [le_div_iff₀ hη]; nlinarith
    have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [half_le_log_two]
    calc (1 : ℝ) ≤ 2 * Real.log 2 := h1
      _ = Real.log 4 := by
          have := Real.log_pow (2 : ℝ) 2
          norm_num at this ⊢; linarith
      _ ≤ Real.log ((n : ℝ) / η) := Real.log_le_log (by norm_num) h4
  have harg_eq : 1 / (2 * η * (1 / (3 * (n.factorial : ℝ)))) =
      3 * (n.factorial : ℝ) / (2 * η) := by
    field_simp
  have harg_le : 3 * (n.factorial : ℝ) / (2 * η) ≤ ((n : ℝ) / η) ^ (3 * n) := by
    have hnat : 3 * n.factorial ≤ n ^ (3 * n) := by
      have h1 : 3 ≤ n ^ 2 := by have := Nat.pow_le_pow_left hn 2; omega
      have h2 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      have h3 : n ^ 2 ≤ n ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      calc 3 * n.factorial ≤ n ^ 2 * n ^ n := Nat.mul_le_mul h1 h2
        _ ≤ n ^ (2 * n) * n ^ n := Nat.mul_le_mul_right _ h3
        _ = n ^ (3 * n) := by rw [← Nat.pow_add]; ring_nf
    have hreal : 3 * (n.factorial : ℝ) ≤ (n : ℝ) ^ (3 * n) := by exact_mod_cast hnat
    have hdiv_le : 3 * (n.factorial : ℝ) / (2 * η) ≤ (n : ℝ) ^ (3 * n) / η := by
      rw [div_le_div_iff₀ (by positivity) hη]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < n) (3 * n)]
    have heta_pow : (η⁻¹ : ℝ) ≤ η⁻¹ ^ (3 * n) := by
      have h1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr (by linarith)
      exact le_self_pow₀ h1 (by omega)
    calc 3 * (n.factorial : ℝ) / (2 * η)
        ≤ (n : ℝ) ^ (3 * n) / η := hdiv_le
      _ = (n : ℝ) ^ (3 * n) * η⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ (n : ℝ) ^ (3 * n) * η⁻¹ ^ (3 * n) :=
          mul_le_mul_of_nonneg_left heta_pow (by positivity)
      _ = ((n : ℝ) / η) ^ (3 * n) := by rw [← mul_pow, ← div_eq_mul_inv]
  have hlog_le : Real.log (1 / (2 * η * (1 / (3 * (n.factorial : ℝ))))) ≤
      3 * (n : ℝ) * Real.log ((n : ℝ) / η) := by
    rw [harg_eq]
    calc Real.log (3 * (n.factorial : ℝ) / (2 * η))
        ≤ Real.log (((n : ℝ) / η) ^ (3 * n)) :=
          Real.log_le_log (by positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)]) harg_le
      _ = 3 * (n : ℝ) * Real.log ((n : ℝ) / η) := by rw [Real.log_pow]; push_cast; ring
  have hceil : (burnInSteps (2560 * (n : ℝ) ^ 4) (1 / (3 * (n.factorial : ℝ))) η : ℝ) <
      2560 * (n : ℝ) ^ 4 * Real.log (1 / (2 * η * (1 / (3 * (n.factorial : ℝ))))) + 1 := by
    rw [burnInSteps_def]
    exact Nat.ceil_lt_add_one (mul_nonneg (by positivity)
      (Real.log_nonneg (by
        rw [harg_eq, one_le_div (by positivity)]
        nlinarith [Nat.one_le_cast (α := ℝ).mpr (Nat.factorial_pos n)])))
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 5 * Real.log ((n : ℝ) / η) := by
    have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  calc (burnInSteps (2560 * (n : ℝ) ^ 4) (1 / (3 * (n.factorial : ℝ))) η : ℝ)
      ≤ 2560 * (n : ℝ) ^ 4 * Real.log (1 / (2 * η * (1 / (3 * (n.factorial : ℝ))))) + 1 := hceil.le
    _ ≤ 2560 * (n : ℝ) ^ 4 * (3 * (n : ℝ) * Real.log ((n : ℝ) / η)) + 1 := by gcongr
    _ = 7680 * (n : ℝ) ^ 5 * Real.log ((n : ℝ) / η) + 1 := by ring
    _ ≤ 8192 * (n : ℝ) ^ 5 * Real.log ((n : ℝ) / η) := by linarith

end Papers.arxiv_2608_26599
