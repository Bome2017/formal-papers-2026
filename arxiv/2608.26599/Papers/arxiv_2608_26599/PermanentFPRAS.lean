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

public import Papers.arxiv_2608_26599.CoolingEstimation

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Permanent FPRAS (`thm:main-permanent`)

Formalization of `thm:main-permanent` (Section 1, lines 209–217; Section 2, lines 242–323 and
352–382) of Xiaoyu Chen, Eric Vigoda, and Xiongxin Yang, *Faster FPRAS for the Permanent via
Restricted Poincaré Inequalities and Coupled Flows* (`arXiv:2608.26599v1`), completing the
accelerated simulated-annealing FPRAS for both $0/1$ matrices and arbitrary nonnegative matrices
strictly under standard Lean axioms.

## Main declarations

* `stageLam₁`, `stageLam₂`, `stageRatio_mem_Icc`, `unitPerm_eq_factorial_mul_prod_stageRatio`:
  the $(\ell + 1)$-stage annealing activity schedule from all-ones through `truncMatrix B` to `B`
  together with its telescoping identity `(n.factorial : ℝ) * ∏ k, r_k = B.permanent`.
* `unitSingleTrialPMF`, `unitSingleTrialPMF_fail_le_quarter`: single-trial simulated-annealing
  estimator for unit-scaled matrices, combining the adaptive cooling weight-refinement trajectory
  `coolingWeightsPMF` with `coolingLen n + 1` post-burn-in clamped ratio estimators and Chebyshev's
  inequality to achieve multiplicative $(1 \pm \varepsilon)$ accuracy with failure probability
  at most $1 / 4$.
* `permanentFPRAS`, `permanentFPRAS_accurate`, `permanentFPRASCost`, `permanentFPRASCost_le`:
  median-of-$R$ amplification ($R = O(\log(2 / \delta))$) for arbitrary nonnegative $n \times n$
  matrices (with direct handling of $n = 0$, $n = 1$, $\mathrm{per}(A) = 0$, and
  Bellman–Ford scaling reduction to `scaledMatrix A`), proving multiplicative
  $(1 \pm \varepsilon)$ accuracy with probability at least $1 - \delta$ and explicit
  $O(n^6 \varepsilon^{-2} \log^5 n \log(2 / \delta))$ Markov transition complexity.

## Source correspondence

* `arXiv:2608.26599v1` (`main.tex`):
  * Theorem 1 / `thm:main-permanent` (lines 209–217)
  * Section 2 (, , lines 242–323)
  * Proof of `thm:main-permanent` (lines 352–382)

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_26599

/-! ### 1. Stage Cooling Activity Schedule and Telescoping Identity -/

section StageSchedule

/-- Upper activity matrix `stageLam₁ B k` at annealing ratio stage `k : Fin (coolingLen n + 1)`:
equals `coolingMatrix B k.1`, which is strictly positive entrywise. -/
def stageLam₁ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin (coolingLen n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  coolingMatrix B k.1

theorem stageLam₁_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin (coolingLen n + 1)) :
    stageLam₁ B k = coolingMatrix B k.1 := by rfl

/-- Lower activity matrix `stageLam₂ B k` at annealing ratio stage `k : Fin (coolingLen n + 1)`:
equals `coolingMatrix B (k.1 + 1)` for `k.1 < coolingLen n`, and `B` at the final stage
`k = Fin.last (coolingLen n)`. -/
def stageLam₂ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin (coolingLen n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  if k.1 < coolingLen n then coolingMatrix B (k.1 + 1) else B

theorem stageLam₂_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin (coolingLen n + 1)) :
    stageLam₂ B k = if k.1 < coolingLen n then coolingMatrix B (k.1 + 1) else B := by rfl

theorem stageLam₁_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (coolingLen n + 1)) (i j : Fin n) : 0 < stageLam₁ B k i j :=
  coolingMatrix_pos B k.1 i j

theorem stageLam₂_nonneg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnitScaledMatrix B)
    (k : Fin (coolingLen n + 1)) (i j : Fin n) : 0 ≤ stageLam₂ B k i j := by
  rw [stageLam₂_def]
  split_ifs
  · exact (coolingMatrix_pos B (k.1 + 1) i j).le
  · exact ((isUnitScaledMatrix_iff B).mp hB).1 i j |>.1

theorem stageLam₂_le_stageLam₁ {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (_hB : IsUnitScaledMatrix B)
    (k : Fin (coolingLen n + 1)) (i j : Fin n) : stageLam₂ B k i j ≤ stageLam₁ B k i j := by
  rw [stageLam₁_def, stageLam₂_def]
  split_ifs with hlt
  · rw [coolingMatrix_def, coolingMatrix_def, coolingTime_def, coolingTime_def]
    exact coolingActivity_anti B
      (min_le_min_right _ ((coolingRawTime_strictMono i.pos).monotone (Nat.le_succ k.1))) i j
  · have hlast : k.1 = coolingLen n := by omega
    rw [hlast, coolingMatrix_coolingLen i.pos B, truncMatrix_apply]
    exact le_max_left _ _

/-- Exact stage ratio `perfectPartFn (stageLam₂ B k) / perfectPartFn (stageLam₁ B k)`. -/
def stageRatio {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin (coolingLen n + 1)) : ℝ :=
  perfectPartFn (stageLam₂ B k) / perfectPartFn (stageLam₁ B k)

theorem stageRatio_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin (coolingLen n + 1)) :
    stageRatio B k = perfectPartFn (stageLam₂ B k) / perfectPartFn (stageLam₁ B k) := by rfl

theorem stageRatio_mem_Icc {n : ℕ} (hn : 1 ≤ n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) (k : Fin (coolingLen n + 1)) :
    stageRatio B k ∈ Set.Icc (49 / 64 : ℝ) 1 := by
  rw [stageRatio_def, stageLam₁_def, stageLam₂_def]
  split_ifs with hlt
  · have hsucc := perfectPartFn_coolingMatrix_succ_mem_Icc hn hB k.1
    have hpos := perfectPartFn_pos (coolingMatrix_pos B k.1)
    exact ⟨(le_div_iff₀ hpos).mpr hsucc.1, (div_le_one hpos).mpr hsucc.2⟩
  · have hlast : k.1 = coolingLen n := by omega
    rw [hlast, coolingMatrix_coolingLen hn B]
    have hle := perfectPartFn_le_perfectPartFn_truncMatrix hB
    have hmul := perfectPartFn_truncMatrix_le_mul hB
    have hpos : 0 < perfectPartFn (truncMatrix B) :=
      lt_of_lt_of_le zero_lt_one ((one_le_perfectPartFn_of_isUnitScaledMatrix hB).trans hle)
    refine ⟨?_, (div_le_one hpos).mpr hle⟩
    rw [le_div_iff₀ hpos]
    have h45 : (49 / 64 : ℝ) ≤ 4 / 5 := by norm_num
    have h45_mul := mul_le_mul_of_nonneg_right h45 hpos.le
    linarith

theorem unitPerm_eq_factorial_mul_prod_stageRatio {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnitScaledMatrix B) :
    (n.factorial : ℝ) * ∏ k : Fin (coolingLen n + 1), stageRatio B k = B.permanent := by
  rw [Fin.prod_univ_castSucc]
  have hcast (j : Fin (coolingLen n)) :
      stageRatio B j.castSucc =
        perfectPartFn (coolingMatrix B (j.1 + 1)) / perfectPartFn (coolingMatrix B j.1) := by
    rw [stageRatio_def, stageLam₁_def, stageLam₂_def, Fin.val_castSucc]
    simp [j.isLt]
  have hlast : stageRatio B (Fin.last (coolingLen n)) =
      perfectPartFn B / perfectPartFn (truncMatrix B) := by
    rw [stageRatio_def, stageLam₁_def, stageLam₂_def, Fin.val_last]
    simp [coolingMatrix_coolingLen hn B]
  simp_rw [hcast, Fin.prod_univ_eq_prod_range
    (fun k ↦ perfectPartFn (coolingMatrix B (k + 1)) / perfectPartFn (coolingMatrix B k))]
  rw [hlast, ← mul_assoc, ← perfectPartFn_truncMatrix_eq_prod_coolingMatrix_ratios hn hB]
  have hpos : 0 < perfectPartFn (truncMatrix B) :=
    lt_of_lt_of_le zero_lt_one
      ((one_le_perfectPartFn_of_isUnitScaledMatrix hB).trans
        (perfectPartFn_le_perfectPartFn_truncMatrix hB))
  rw [mul_div_cancel₀ _ hpos.ne', perfectPartFn_eq_permanent]

end StageSchedule

/-! ### 2. Single-Trial Simulated-Annealing Permanent Estimator (`0 < per(B)`, Unit-Scaled) -/

section UnitSingleTrial

/-- Hole-weight matrix fed to the JSV chain at stage `k`, falling back to `1` if any entry is
non-positive (off the support of `coolingWeightsPMF`). -/
def stageWeightMatrix {n : ℕ}
    (wseq : Fin (coolingLen n + 1) → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (coolingLen n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  let _ := Classical.propDecidable
  if ∀ u z : Fin n, 0 < wseq k u z then scaledHoleWeight (wseq k) else Matrix.of fun _ _ ↦ 1

theorem stageWeightMatrix_def {n : ℕ}
    (wseq : Fin (coolingLen n + 1) → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (coolingLen n + 1)) :
    stageWeightMatrix wseq k = (let _ := Classical.propDecidable;
      if ∀ u z : Fin n, 0 < wseq k u z then scaledHoleWeight (wseq k) else Matrix.of fun _ _ ↦ 1) :=
  by rfl

theorem stageWeightMatrix_pos {n : ℕ}
    (wseq : Fin (coolingLen n + 1) → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin (coolingLen n + 1)) (u z : Fin n) :
    0 < stageWeightMatrix wseq k u z := by
  classical
  rw [stageWeightMatrix_def]
  split_ifs with hw
  · rw [scaledHoleWeight_apply]
    exact div_pos (hw u z) (pow_pos (Nat.cast_pos.mpr u.pos) 2)
  · simp

private theorem stageWeightMatrix_eq_of_pos {n : ℕ}
    {wseq : Fin (coolingLen n + 1) → Matrix (Fin n) (Fin n) ℝ}
    (k : Fin (coolingLen n + 1)) (hw : ∀ u z : Fin n, 0 < wseq k u z) :
    stageWeightMatrix wseq k = scaledHoleWeight (wseq k) := by
  classical
  simp [stageWeightMatrix_def, hw]

/-- Trajectory PMF across the `coolingLen n + 1` annealing ratio stages given a hole-weight
sequence `wseq : Fin (coolingLen n + 1) → Matrix (Fin n) (Fin n) ℝ`. -/
def unitStageProdPMF {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (wseq : Fin (coolingLen n + 1) → Matrix (Fin n) (Fin n) ℝ) :
    PMF (Fin (coolingLen n + 1) → Fin (stageBurnIn n ε + stageWindow n ε + 1) →
      MatchingSpace n) :=
  prodPMF fun k : Fin (coolingLen n + 1) ↦
    chainPrefixPMF (isStochasticMatrix_jsvMatrix (stageLam₁_pos B k) (stageWeightMatrix_pos wseq k))
      (MatchingSpace.perfect (maxWeightMatching (stageLam₁ B k)))
      (stageBurnIn n ε + stageWindow n ε)

theorem unitStageProdPMF_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (wseq : Fin (coolingLen n + 1) → Matrix (Fin n) (Fin n) ℝ) :
    unitStageProdPMF B ε wseq =
      prodPMF fun k : Fin (coolingLen n + 1) ↦
        chainPrefixPMF
          (isStochasticMatrix_jsvMatrix (stageLam₁_pos B k) (stageWeightMatrix_pos wseq k))
          (MatchingSpace.perfect (maxWeightMatching (stageLam₁ B k)))
          (stageBurnIn n ε + stageWindow n ε) := by rfl

/-- Deterministic permanent readout from `(coolingLen n + 1)` post-burn-in trajectories. -/
def unitStageProductEst {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (Ω : Fin (coolingLen n + 1) → Fin (stageBurnIn n ε + stageWindow n ε + 1) →
      MatchingSpace n) : ℝ :=
  (n.factorial : ℝ) * ∏ k : Fin (coolingLen n + 1),
    clampedStageRatioEst (stageLam₁ B k) (stageLam₂ B k) (stageBurnIn n ε) (stageWindow n ε) (Ω k)

theorem unitStageProductEst_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (Ω : Fin (coolingLen n + 1) → Fin (stageBurnIn n ε + stageWindow n ε + 1) →
      MatchingSpace n) :
    unitStageProductEst B ε Ω =
      (n.factorial : ℝ) * ∏ k : Fin (coolingLen n + 1),
        clampedStageRatioEst (stageLam₁ B k) (stageLam₂ B k) (stageBurnIn n ε) (stageWindow n ε)
          (Ω k) := by rfl

/-- Single complete execution of the permanent estimation algorithm on a unit-scaled matrix `B`:
first runs adaptive weight refinement along the cooling schedule (`coolingWeightsPMF`), then
samples independent JSV trajectories at all `coolingLen n + 1` stages and returns their clamped
telescoping product. -/
def unitSingleTrialPMF {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : PMF ℝ :=
  (coolingWeightsPMF B (coolingLen n) (coolingRefineEta n)).bind fun wseq ↦
    (unitStageProdPMF B ε wseq).map (unitStageProductEst B ε)

theorem unitSingleTrialPMF_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    unitSingleTrialPMF B ε =
      (coolingWeightsPMF B (coolingLen n) (coolingRefineEta n)).bind fun wseq ↦
        (unitStageProdPMF B ε wseq).map (unitStageProductEst B ε) := by rfl

private theorem chebyshev_stageProd_fail_le_eighth {n : ℕ} (hn : 2 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnitScaledMatrix B) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    {wseq : Fin (coolingLen n + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hw : IsAccurateWeightSeq B wseq) :
    ((unitStageProdPMF B ε wseq).toOuterMeasure
      {Ω | ¬ ((1 - ε) * B.permanent ≤ unitStageProductEst B ε Ω ∧
        unitStageProductEst B ε Ω ≤ (1 + ε) * B.permanent)}).toReal ≤ 1 / 8 := by
  classical
  let t_burn := stageBurnIn n ε
  let m := stageWindow n ε
  let Bad : Set (Fin (coolingLen n + 1) → Fin (t_burn + m + 1) → MatchingSpace n) :=
    {Ω | ¬ ((1 - ε) * B.permanent ≤ unitStageProductEst B ε Ω ∧
      unitStageProductEst B ε Ω ≤ (1 + ε) * B.permanent)}
  have hw_rough (k : Fin (coolingLen n + 1)) : IsRoughHoleWeight (stageLam₁ B k) (wseq k) := by
    rw [stageLam₁_def]
    exact ((isAccurateWeightSeq_def B wseq).mp hw k).isRoughHoleWeight
  have hw_pos (k : Fin (coolingLen n + 1)) (u z : Fin n) : 0 < wseq k u z :=
    (hw_rough k).pos (stageLam₁_pos B k) u z
  have hP_eq (k : Fin (coolingLen n + 1)) :
      chainPrefixPMF
        (isStochasticMatrix_jsvMatrix (stageLam₁_pos B k) (stageWeightMatrix_pos wseq k))
        (MatchingSpace.perfect (maxWeightMatching (stageLam₁ B k))) (t_burn + m) =
      chainPrefixPMF
        (isStochasticMatrix_jsvMatrix (stageLam₁_pos B k)
          (scaledHoleWeight_pos_of_rough (stageLam₁_pos B k) (hw_rough k)))
        (MatchingSpace.perfect (maxWeightMatching (stageLam₁ B k))) (t_burn + m) := by
    congr 1
    simp only [stageWeightMatrix_eq_of_pos k (hw_pos k)]
  let Pk (k : Fin (coolingLen n + 1)) := chainPrefixPMF
    (isStochasticMatrix_jsvMatrix (stageLam₁_pos B k) (stageWeightMatrix_pos wseq k))
    (MatchingSpace.perfect (maxWeightMatching (stageLam₁ B k))) (t_burn + m)
  let Yk (k : Fin (coolingLen n + 1)) (p : Fin (t_burn + m + 1) → MatchingSpace n) : ℝ :=
    clampedStageRatioEst (stageLam₁ B k) (stageLam₂ B k) t_burn m p / stageRatio B k
  have hsingle (k : Fin (coolingLen n + 1)) :
      (∀ p, Yk k p ∈ Set.Icc (1 / 2 : ℝ) 4) ∧
        1 - ε ^ 2 / (64 * ((coolingLen n + 1 : ℕ) : ℝ)) ≤ (∑ p, (Pk k p).toReal * Yk k p) ∧
        (∑ p, (Pk k p).toReal * Yk k p) ≤ 1 + ε ^ 2 / (64 * ((coolingLen n + 1 : ℕ) : ℝ)) ∧
        (∑ p, (Pk k p).toReal * Yk k p ^ 2) - 2 * (∑ p, (Pk k p).toReal * Yk k p) + 1 ≤
          ε ^ 2 / (64 * ((coolingLen n + 1 : ℕ) : ℝ)) := by
    have hb := singleStage_exp_and_sq_bounds hn (stageLam₁_pos B k) (stageLam₂_nonneg hB k)
      (stageLam₂_le_stageLam₁ hB k) (hw_rough k) hε0 hε1 (stageRatio_mem_Icc (by omega) hB k)
    dsimp only at hb
    change _ ∧ _ ∧ _ ∧ _
    simpa only [Pk, Yk, t_burn, m, hP_eq k, stageRatio_def] using hb
  let ek (k : Fin (coolingLen n + 1)) : ℝ := ∑ p, (Pk k p).toReal * Yk k p
  let sk (k : Fin (coolingLen n + 1)) : ℝ := ∑ p, (Pk k p).toReal * Yk k p ^ 2
  have hek (k : Fin (coolingLen n + 1)) :
      1 - ε ^ 2 / (64 * ((coolingLen n + 1 : ℕ) : ℝ)) ≤ ek k ∧
        ek k ≤ 1 + ε ^ 2 / (64 * ((coolingLen n + 1 : ℕ) : ℝ)) :=
    ⟨(hsingle k).2.1, (hsingle k).2.2.1⟩
  have hsk0 (k : Fin (coolingLen n + 1)) : 0 ≤ sk k :=
    sum_nonneg fun p _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hvark (k : Fin (coolingLen n + 1)) :
      sk k - 2 * ek k + 1 ≤ ε ^ 2 / (64 * ((coolingLen n + 1 : ℕ) : ℝ)) :=
    (hsingle k).2.2.2
  have ha_nn : 0 ≤ ε ^ 2 / (64 * ((coolingLen n + 1 : ℕ) : ℝ)) := by positivity
  have hma : ((coolingLen n + 1 : ℕ) : ℝ) *
      (ε ^ 2 / (64 * ((coolingLen n + 1 : ℕ) : ℝ))) ≤ ε ^ 2 / 64 := by
    have hL_pos : (0 : ℝ) < ((coolingLen n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hprod_mom := prod_second_moment_sub_one_le ha_nn hε0 hε1 hma hek hsk0 hvark
  have hZ_id (Ω : Fin (coolingLen n + 1) → Fin (t_burn + m + 1) → MatchingSpace n) :
      unitStageProductEst B ε Ω / B.permanent = ∏ k : Fin (coolingLen n + 1), Yk k (Ω k) := by
    have hper_eq := (unitPerm_eq_factorial_mul_prod_stageRatio (by omega) hB).symm
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hr_ne (k : Fin (coolingLen n + 1)) : stageRatio B k ≠ 0 := by
      linarith [(stageRatio_mem_Icc (by omega) hB k).1]
    have hprod_ne : ∏ k : Fin (coolingLen n + 1), stageRatio B k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr_ne k
    rw [unitStageProductEst_def, hper_eq]
    change ((n.factorial : ℝ) * ∏ k : Fin (coolingLen n + 1),
        clampedStageRatioEst (stageLam₁ B k) (stageLam₂ B k) t_burn m (Ω k)) /
      ((n.factorial : ℝ) * ∏ k : Fin (coolingLen n + 1), stageRatio B k) =
        ∏ k : Fin (coolingLen n + 1), Yk k (Ω k)
    simp only [Yk, Finset.prod_div_distrib]
    field_simp [hfac_ne, hprod_ne]
  have hE1 : ∑ Ω, ((unitStageProdPMF B ε wseq) Ω).toReal *
      (∏ k : Fin (coolingLen n + 1), Yk k (Ω k)) =
      ∏ k : Fin (coolingLen n + 1), ek k := by
    rw [unitStageProdPMF_def]
    exact prodPMF_exp_prod Pk Yk
  have hE2 :
      ∑ Ω, ((unitStageProdPMF B ε wseq) Ω).toReal *
        (∏ k : Fin (coolingLen n + 1), Yk k (Ω k)) ^ 2 =
      ∏ k : Fin (coolingLen n + 1), sk k := by
    have hsq_eq (Ω : Fin (coolingLen n + 1) → Fin (t_burn + m + 1) → MatchingSpace n) :
        (∏ k : Fin (coolingLen n + 1), Yk k (Ω k)) ^ 2 =
          ∏ k : Fin (coolingLen n + 1), Yk k (Ω k) ^ 2 := by
      rw [Finset.prod_pow]
    simp_rw [hsq_eq]
    rw [unitStageProdPMF_def]
    exact prodPMF_exp_prod Pk (fun k p ↦ Yk k p ^ 2)
  have hsum1 : ∑ Ω : Fin (coolingLen n + 1) → Fin (t_burn + m + 1) → MatchingSpace n,
      ((unitStageProdPMF B ε wseq) Ω).toReal = 1 :=
    (unitStageProdPMF B ε wseq).isProbDist_toProbDist.sum_eq_one
  have hE_sq :
      ∑ Ω, ((unitStageProdPMF B ε wseq) Ω).toReal *
        (∏ k : Fin (coolingLen n + 1), Yk k (Ω k) - 1) ^ 2 ≤ ε ^ 2 / 8 := by
    have hpt (Ω : Fin (coolingLen n + 1) → Fin (t_burn + m + 1) → MatchingSpace n) :
        ((unitStageProdPMF B ε wseq) Ω).toReal *
            (∏ k : Fin (coolingLen n + 1), Yk k (Ω k) - 1) ^ 2 =
          ((unitStageProdPMF B ε wseq) Ω).toReal *
              (∏ k : Fin (coolingLen n + 1), Yk k (Ω k)) ^ 2 -
            2 * (((unitStageProdPMF B ε wseq) Ω).toReal *
              (∏ k : Fin (coolingLen n + 1), Yk k (Ω k))) +
            ((unitStageProdPMF B ε wseq) Ω).toReal := by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hsum1]
    change (∑ Ω, ((unitStageProdPMF B ε wseq) Ω).toReal *
        (∏ k : Fin (coolingLen n + 1), Yk k (Ω k)) ^ 2) -
      2 * (∑ Ω, ((unitStageProdPMF B ε wseq) Ω).toReal *
        (∏ k : Fin (coolingLen n + 1), Yk k (Ω k))) + 1 ≤ ε ^ 2 / 8
    rw [hE1, hE2]
    exact hprod_mom
  have hper_pos : 0 < B.permanent := by
    rw [← perfectPartFn_eq_permanent]
    exact lt_of_lt_of_le zero_lt_one (one_le_perfectPartFn_of_isUnitScaledMatrix hB)
  have hBad_eq : Bad = {Ω | ε < |∏ k : Fin (coolingLen n + 1), Yk k (Ω k) - 1|} := by
    ext Ω
    simp only [Bad, Set.mem_ofPred_eq, ← hZ_id Ω]
    constructor
    · intro h
      by_contra! habs
      have h1 : 1 - ε ≤ unitStageProductEst B ε Ω / B.permanent := by
        linarith [(abs_le.mp habs).1]
      have h2 : unitStageProductEst B ε Ω / B.permanent ≤ 1 + ε := by
        linarith [(abs_le.mp habs).2]
      exact h ⟨(le_div_iff₀ hper_pos).mp h1, (div_le_iff₀ hper_pos).mp h2⟩
    · intro h ⟨hlo, hhi⟩
      have h1 : 1 - ε ≤ unitStageProductEst B ε Ω / B.permanent := (le_div_iff₀ hper_pos).mpr hlo
      have h2 : unitStageProductEst B ε Ω / B.permanent ≤ 1 + ε := (div_le_iff₀ hper_pos).mpr hhi
      have habs : |unitStageProductEst B ε Ω / B.permanent - 1| ≤ ε :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  have hmarkov : ε ^ 2 * ((unitStageProdPMF B ε wseq).toOuterMeasure Bad).toReal ≤
      ∑ Ω, ((unitStageProdPMF B ε wseq) Ω).toReal *
        (∏ k : Fin (coolingLen n + 1), Yk k (Ω k) - 1) ^ 2 := by
    rw [hBad_eq, toReal_toOuterMeasure_eq_sum_indicator, mul_sum]
    refine sum_le_sum fun Ω _ ↦ ?_
    by_cases hΩ : ε < |∏ k : Fin (coolingLen n + 1), Yk k (Ω k) - 1|
    · have hmem : Ω ∈ {Ω | ε < |∏ k : Fin (coolingLen n + 1), Yk k (Ω k) - 1|} := hΩ
      rw [Set.indicator_of_mem hmem, mul_comm]
      have hsq : ε ^ 2 ≤ (∏ k : Fin (coolingLen n + 1), Yk k (Ω k) - 1) ^ 2 := by
        have h1 : ε ^ 2 ≤ |∏ k : Fin (coolingLen n + 1), Yk k (Ω k) - 1| ^ 2 :=
          pow_le_pow_left₀ hε0.le hΩ.le 2
        rwa [sq_abs] at h1
      exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
    · have hnot : Ω ∉ {Ω | ε < |∏ k : Fin (coolingLen n + 1), Yk k (Ω k) - 1|} := hΩ
      rw [Set.indicator_of_notMem hnot, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hle_div : ((unitStageProdPMF B ε wseq).toOuterMeasure Bad).toReal ≤ (ε ^ 2 / 8) / ε ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hε0)).mpr (by linarith [hmarkov.trans hE_sq])
  change ((unitStageProdPMF B ε wseq).toOuterMeasure Bad).toReal ≤ 1 / 8
  refine hle_div.trans_eq ?_
  have hε2_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε0).ne'
  field_simp [hε2_ne]

/-- Single-trial accuracy of `unitSingleTrialPMF B ε`: for `2 ≤ n`, unit-scaled `B`, and
`0 < ε < 1`, the estimator lies in `[(1 - ε) per(B), (1 + ε) per(B)]` with failure probability at
most `1 / 4`. -/
theorem unitSingleTrialPMF_fail_le_quarter {n : ℕ} (hn : 2 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnitScaledMatrix B) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((unitSingleTrialPMF B ε).toOuterMeasure
      {z | ¬ ((1 - ε) * B.permanent ≤ z ∧ z ≤ (1 + ε) * B.permanent)}).toReal ≤ 1 / 4 := by
  classical
  let BadZ : Set ℝ := {z | ¬ ((1 - ε) * B.permanent ≤ z ∧ z ≤ (1 + ε) * B.permanent)}
  let BadW : Set (Fin (coolingLen n + 1) → Matrix (Fin n) (Fin n) ℝ) :=
    {wseq | ¬ IsAccurateWeightSeq B wseq}
  let p := coolingWeightsPMF B (coolingLen n) (coolingRefineEta n)
  have hterm (wseq : Fin (coolingLen n + 1) → Matrix (Fin n) (Fin n) ℝ) :
      p wseq * ((unitStageProdPMF B ε wseq).map (unitStageProductEst B ε)).toOuterMeasure BadZ ≤
        p wseq * ENNReal.ofReal (1 / 8) + BadW.indicator p wseq := by
    by_cases hgood : IsAccurateWeightSeq B wseq
    · have hnot : wseq ∉ BadW := by simp [BadW, hgood]
      rw [Set.indicator_of_notMem hnot, add_zero]
      gcongr
      rw [PMF.toOuterMeasure_map_apply]
      have hreal := chebyshev_stageProd_fail_le_eighth hn hB hε0 hε1 hgood
      rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal
    · have hmem : wseq ∈ BadW := hgood
      rw [Set.indicator_of_mem hmem]
      have hle1 : ((unitStageProdPMF B ε wseq).map
          (unitStageProductEst B ε)).toOuterMeasure BadZ ≤ 1 := by
        refine ((PMF.toOuterMeasure _).mono (Set.subset_univ _)).trans_eq ?_
        exact (PMF.toOuterMeasure_apply_eq_one_iff _ Set.univ).mpr (Set.subset_univ _)
      exact (mul_le_of_le_one_right bot_le hle1).trans le_add_self
  have htsum_le :
      (unitSingleTrialPMF B ε).toOuterMeasure BadZ ≤
        ENNReal.ofReal (1 / 8) + p.toOuterMeasure BadW := by
    rw [unitSingleTrialPMF_def, PMF.toOuterMeasure_bind_apply]
    calc (∑' wseq, p wseq *
            ((unitStageProdPMF B ε wseq).map (unitStageProductEst B ε)).toOuterMeasure BadZ)
        ≤ ∑' wseq, (p wseq * ENNReal.ofReal (1 / 8) + BadW.indicator p wseq) := tsum_le_tsum hterm
      _ = (∑' wseq, p wseq * ENNReal.ofReal (1 / 8)) + ∑' wseq, BadW.indicator p wseq :=
          Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
      _ = ENNReal.ofReal (1 / 8) + p.toOuterMeasure BadW := by
          rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul, ← PMF.toOuterMeasure_apply p BadW]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, toOuterMeasure_ne_top p BadW⟩) htsum_le
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (toOuterMeasure_ne_top p BadW),
    ENNReal.toReal_ofReal (by norm_num)] at hreal
  linarith [hreal, coolingWeightsPMF_fail_le_eighth hn hB]

end UnitSingleTrial

/-! ### 3. Main FPRAS for General Nonnegative Matrices (`thm:main-permanent`) -/

section MainTheorem

/-- Independent trial count `2 * ⌈4 * log (2 / δ)⌉₊ + 1` in median amplification for
`thm:main-permanent`: always odd and at least `8 * log (2 / δ)`. -/
def mainReps (δ : ℝ) : ℕ :=
  2 * ⌈4 * Real.log (2 / δ)⌉₊ + 1

theorem mainReps_def (δ : ℝ) : mainReps δ = 2 * ⌈4 * Real.log (2 / δ)⌉₊ + 1 := by rfl

theorem odd_mainReps (δ : ℝ) : Odd (mainReps δ) :=
  ⟨⌈4 * Real.log (2 / δ)⌉₊, rfl⟩

theorem eight_log_le_mainReps (δ : ℝ) : 8 * Real.log (2 / δ) ≤ (mainReps δ : ℝ) := by
  rw [mainReps_def]; push_cast
  linarith [Nat.le_ceil (4 * Real.log (2 / δ))]

theorem mainReps_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (mainReps δ : ℝ) ≤ 19 * Real.log (2 / δ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at hexp
      have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by linarith
      simpa using Real.log_le_log (Real.exp_pos (1 / 2))
        (((le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h2).trans_eq (by norm_num))
    exact h1.trans (Real.log_le_log (by norm_num)
      ((le_div_iff₀ hδ0).mpr (by linarith)))
  rw [mainReps_def]; push_cast
  have hceil : (⌈4 * Real.log (2 / δ)⌉₊ : ℝ) ≤ 4 * Real.log (2 / δ) + 1 :=
    (Nat.ceil_lt_add_one (by linarith)).le
  linarith

/-- Permanent FPRAS for arbitrary `n × n` nonnegative matrices (`thm:main-permanent`):
- handles `n = 0` (`per = 1`), `n = 1` (`A 0 0`), and `per(A) = 0` (returns `0`) directly;
- for `2 ≤ n` with `0 < A.permanent`, applies Bellman–Ford potential scaling (`scaledMatrix A`)
  unless `A` is already unit-scaled (in particular, all `0/1` matrices skip rescaling), runs
  `mainReps δ` independent executions of `unitSingleTrialPMF`, takes the sample median, and
  rescales by `∏ i, A i (scalingPerm A i)`. -/
def permanentFPRAS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) : PMF ℝ :=
  if n = 0 then
    PMF.pure 1
  else if hn1 : n = 1 then
    PMF.pure (A (Fin.cast hn1.symm 0) (Fin.cast hn1.symm 0))
  else
    let _ := Classical.propDecidable (A.permanent ≤ 0)
    let _ := Classical.propDecidable (IsUnitScaledMatrix A)
    if A.permanent ≤ 0 then
      PMF.pure 0
    else if IsUnitScaledMatrix A then
      (repPMF (unitSingleTrialPMF A ε) (mainReps δ)).map sampleMedian
    else
      let B := scaledMatrix A
      let scale := ∏ i : Fin n, A i (scalingPerm A i)
      (repPMF (unitSingleTrialPMF B ε) (mainReps δ)).map (fun Ω ↦ scale * sampleMedian Ω)

theorem permanentFPRAS_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) :
    permanentFPRAS A ε δ =
      (if n = 0 then
        PMF.pure 1
      else if hn1 : n = 1 then
        PMF.pure (A (Fin.cast hn1.symm 0) (Fin.cast hn1.symm 0))
      else
        let _ := Classical.propDecidable (A.permanent ≤ 0)
        let _ := Classical.propDecidable (IsUnitScaledMatrix A)
        if A.permanent ≤ 0 then
          PMF.pure 0
        else if IsUnitScaledMatrix A then
          (repPMF (unitSingleTrialPMF A ε) (mainReps δ)).map sampleMedian
        else
          let B := scaledMatrix A
          let scale := ∏ i : Fin n, A i (scalingPerm A i)
          (repPMF (unitSingleTrialPMF B ε) (mainReps δ)).map
            (fun Ω ↦ scale * sampleMedian Ω)) := by
  rfl

/-- Total Markov chain transitions executed by `permanentFPRAS A ε δ` when `2 ≤ n` and
`0 < A.permanent` (and `0` otherwise). -/
def permanentFPRASCost (n : ℕ) (ε δ : ℝ) : ℕ :=
  if n ≤ 1 then 0
  else
    mainReps δ * (coolingLen n * weightRefineCost n (coolingRefineEta n) +
      (coolingLen n + 1) * (stageBurnIn n ε + stageWindow n ε))

theorem permanentFPRASCost_def (n : ℕ) (ε δ : ℝ) :
    permanentFPRASCost n ε δ =
      (if n ≤ 1 then 0
      else
        mainReps δ * (coolingLen n * weightRefineCost n (coolingRefineEta n) +
          (coolingLen n + 1) * (stageBurnIn n ε + stageWindow n ε))) := by rfl

private theorem median_repPMF_fail_le {n : ℕ} (hn : 2 ≤ n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) :
    ((repPMF (unitSingleTrialPMF B ε) (mainReps δ)).toOuterMeasure
      {Ω : Fin (mainReps δ) → ℝ |
        ¬ ((1 - ε) * B.permanent ≤ sampleMedian Ω ∧
          sampleMedian Ω ≤ (1 + ε) * B.permanent)}).toReal ≤ δ := by
  classical
  let p := unitSingleTrialPMF B ε
  let Bad : Set ℝ := {z | ¬ ((1 - ε) * B.permanent ≤ z ∧ z ≤ (1 + ε) * B.permanent)}
  let BadMed : Set (Fin (mainReps δ) → ℝ) :=
    {Ω | ¬ ((1 - ε) * B.permanent ≤ sampleMedian Ω ∧ sampleMedian Ω ≤ (1 + ε) * B.permanent)}
  let TooManyBad : Set (Fin (mainReps δ) → ℝ) :=
    {Ω | mainReps δ / 2 + 1 ≤ (univ.filter (fun r : Fin (mainReps δ) ↦ Ω r ∈ Bad)).card}
  have hsub : BadMed ⊆ TooManyBad := by
    intro Ω hΩ
    change mainReps δ / 2 + 1 ≤ (univ.filter (fun r : Fin (mainReps δ) ↦ Ω r ∈ Bad)).card
    have hgood_lt : (univ.filter (fun r : Fin (mainReps δ) ↦
        Ω r ∈ Set.Icc ((1 - ε) * B.permanent) ((1 + ε) * B.permanent))).card <
        mainReps δ / 2 + 1 := by
      by_contra! hge
      have hmed := sampleMedian_mem_Icc_of_odd (odd_mainReps δ) Ω hge
      rw [Set.mem_Icc] at hmed
      exact hΩ hmed
    have hgood_eq : univ.filter (fun r : Fin (mainReps δ) ↦
        Ω r ∈ Set.Icc ((1 - ε) * B.permanent) ((1 + ε) * B.permanent)) =
        univ.filter (fun r : Fin (mainReps δ) ↦ ¬ (Ω r ∈ Bad)) := by
      ext r
      simp [Bad, Set.mem_Icc]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin (mainReps δ)))) (p := fun r ↦ Ω r ∈ Bad)
    rw [card_univ, Fintype.card_fin, ← hgood_eq] at hpart
    obtain ⟨k, hk⟩ := odd_mainReps δ
    omega
  have hmono : ((repPMF p (mainReps δ)).toOuterMeasure BadMed).toReal ≤
      ((repPMF p (mainReps δ)).toOuterMeasure TooManyBad).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((repPMF p (mainReps δ)).toOuterMeasure.mono hsub)
  have hchern := repPMF_median_badCount_le_exp (odd_mainReps δ) p Bad
    (unitSingleTrialPMF_fail_le_quarter hn hB hε0 hε1)
  have hexp : Real.exp (-((mainReps δ : ℝ) / 8)) ≤ δ := by
    have hR := eight_log_le_mainReps δ
    have hpos : 0 < 2 / δ := div_pos zero_lt_two hδ0
    have hlog : Real.log (2 / δ) = -Real.log (δ / 2) := by
      rw [show (2 / δ) = (δ / 2)⁻¹ by field_simp [hδ0.ne'], Real.log_inv]
    calc Real.exp (-((mainReps δ : ℝ) / 8))
        ≤ Real.exp (Real.log (δ / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := Real.exp_log (by positivity)
      _ ≤ δ := by linarith
  exact hmono.trans (hchern.trans hexp)

/-- Accuracy guarantee for `thm:main-permanent`: for every `n`, every entrywise nonnegative
matrix `A : Matrix (Fin n) (Fin n) ℝ` (in particular every `0/1` matrix), and all
`0 < ε, δ < 1`, `permanentFPRAS A ε δ` outputs a `(1 ± ε)` multiplicative approximation to
`A.permanent` with probability at least `1 - δ` (failure probability at most `δ`). -/
theorem permanentFPRAS_accurate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ((permanentFPRAS A ε δ).toOuterMeasure
      {z | ¬ ((1 - ε) * A.permanent ≤ z ∧ z ≤ (1 + ε) * A.permanent)}).toReal ≤ δ ∧
      ENNReal.ofReal (1 - δ) ≤
        (permanentFPRAS A ε δ).toOuterMeasure
          {z | (1 - ε) * A.permanent ≤ z ∧ z ≤ (1 + ε) * A.permanent} := by
  classical
  let BadZ : Set ℝ := {z | ¬ ((1 - ε) * A.permanent ≤ z ∧ z ≤ (1 + ε) * A.permanent)}
  have hfail : ((permanentFPRAS A ε δ).toOuterMeasure BadZ).toReal ≤ δ := by
    by_cases hn0 : n = 0
    · subst hn0
      have hper1 : A.permanent = 1 := by
        rw [← perfectPartFn_eq_permanent, perfectPartFn_def]
        let M₀ : PerfectMatching 0 := (perfectMatchingEquivPerm 0).symm 1
        have hM₀_empty : M₀.1 = ∅ :=
          Finset.eq_empty_of_forall_notMem fun (e : Fin 0 × Fin 0) _ ↦ Fin.elim0 e.1
        have huniq : ∀ M : PerfectMatching 0, M = M₀ := fun M ↦
          PerfectMatching.ext ((Finset.eq_empty_of_forall_notMem
            fun (e : Fin 0 × Fin 0) _ ↦ Fin.elim0 e.1).trans hM₀_empty.symm)
        rw [Finset.sum_eq_single M₀ (fun M _ hne ↦ absurd (huniq M) hne)
          (fun h ↦ absurd (mem_univ M₀) h), matchingWeight_def, hM₀_empty, Finset.prod_empty]
      have hp : permanentFPRAS A ε δ = PMF.pure 1 := by simp [permanentFPRAS_def]
      rw [hp, PMF.toOuterMeasure_pure_apply]
      have hgood : (1 : ℝ) ∈ {z | (1 - ε) * A.permanent ≤ z ∧ z ≤ (1 + ε) * A.permanent} := by
        rw [hper1]; constructor <;> linarith
      have hnot : (1 : ℝ) ∉ BadZ := fun h ↦ h hgood
      simp [hnot, hδ0.le]
    · by_cases hn1 : n = 1
      · subst hn1
        have hp : permanentFPRAS A ε δ = PMF.pure (A 0 0) := by
          rw [permanentFPRAS_def]; dsimp only
          simp [hn0]
        have hper_eq : A.permanent = A 0 0 := by
          rw [← perfectPartFn_eq_permanent, perfectPartFn_def]
          let M₀ : PerfectMatching 1 := (perfectMatchingEquivPerm 1).symm 1
          have hcard : Fintype.card (PerfectMatching 1) = 1 := by simp
          have huniq : ∀ M : PerfectMatching 1, M = M₀ := by
            intro M
            have : Subsingleton (PerfectMatching 1) :=
              Fintype.card_le_one_iff_subsingleton.mp hcard.le
            exact Subsingleton.elim M M₀
          rw [Finset.sum_eq_single M₀ (fun M _ hne ↦ absurd (huniq M) hne)
            (fun h ↦ absurd (mem_univ M₀) h), matchingWeight_def,
            perfectMatchingEquivPerm_symm_edges]
          have huniv1 : (univ : Finset (Fin 1)) = {0} := by ext x; simp [Fin.eq_zero x]
          rw [huniv1]; simp
        rw [hp, PMF.toOuterMeasure_pure_apply]
        have hgood : A 0 0 ∈ {z | (1 - ε) * A.permanent ≤ z ∧ z ≤ (1 + ε) * A.permanent} := by
          rw [hper_eq]
          have hnn := hA 0 0
          constructor <;> nlinarith
        have hnot : A 0 0 ∉ BadZ := fun h ↦ h hgood
        simp [hnot, hδ0.le]
      · have hn2 : 2 ≤ n := by omega
        by_cases hper0 : A.permanent ≤ 0
        · have hp : permanentFPRAS A ε δ = PMF.pure 0 := by
            rw [permanentFPRAS_def]; dsimp only
            split_ifs
            rfl
          have hper_nn : 0 ≤ A.permanent := by
            rw [← perfectPartFn_eq_permanent]
            exact perfectPartFn_nonneg hA
          have hper_eq : A.permanent = 0 := le_antisymm hper0 hper_nn
          rw [hp, PMF.toOuterMeasure_pure_apply]
          have hgood : (0 : ℝ) ∈ {z | (1 - ε) * A.permanent ≤ z ∧ z ≤ (1 + ε) * A.permanent} := by
            rw [hper_eq]; simp
          have hnot : (0 : ℝ) ∉ BadZ := fun h ↦ h hgood
          simp [hnot, hδ0.le]
        · have hper_pos : 0 < A.permanent := lt_of_not_ge hper0
          by_cases hunit : IsUnitScaledMatrix A
          · have hp : permanentFPRAS A ε δ =
                (repPMF (unitSingleTrialPMF A ε) (mainReps δ)).map sampleMedian := by
              rw [permanentFPRAS_def]; dsimp only
              split_ifs
              rfl
            rw [hp, PMF.toOuterMeasure_map_apply]
            exact median_repPMF_fail_le hn2 hunit hε0 hε1 hδ0
          · have hp : permanentFPRAS A ε δ =
                (repPMF (unitSingleTrialPMF (scaledMatrix A) ε) (mainReps δ)).map
                  (fun Ω ↦ (∏ i : Fin n, A i (scalingPerm A i)) * sampleMedian Ω) := by
              rw [permanentFPRAS_def]; dsimp only
              split_ifs
              rfl
            rw [hp, PMF.toOuterMeasure_map_apply]
            have hB : IsUnitScaledMatrix (scaledMatrix A) :=
              isUnitScaledMatrix_scaledMatrix hA hper_pos
            have hscale_pos : 0 < ∏ i : Fin n, A i (scalingPerm A i) :=
              Finset.prod_pos fun i _ ↦ entry_scalingPerm_pos hA hper_pos i
            have hper_eq := permanent_eq_mul_scaledMatrix hA hper_pos
            have hpre : (fun Ω : Fin (mainReps δ) → ℝ ↦
                  (∏ i : Fin n, A i (scalingPerm A i)) * sampleMedian Ω) ⁻¹' BadZ =
                {Ω | ¬ ((1 - ε) * (scaledMatrix A).permanent ≤ sampleMedian Ω ∧
                  sampleMedian Ω ≤ (1 + ε) * (scaledMatrix A).permanent)} := by
              ext Ω
              simp only [Set.mem_preimage, BadZ, Set.mem_ofPred_eq]
              refine not_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
              · rw [hper_eq] at h1
                exact (mul_le_mul_iff_right₀ hscale_pos).mp (by
                  calc (∏ i : Fin n, A i (scalingPerm A i)) *
                        ((1 - ε) * (scaledMatrix A).permanent)
                      = (1 - ε) * ((∏ i : Fin n, A i (scalingPerm A i)) *
                          (scaledMatrix A).permanent) := by ring
                    _ ≤ (∏ i : Fin n, A i (scalingPerm A i)) * sampleMedian Ω := h1)
              · rw [hper_eq] at h2
                exact (mul_le_mul_iff_right₀ hscale_pos).mp (by
                  calc (∏ i : Fin n, A i (scalingPerm A i)) * sampleMedian Ω
                      ≤ (1 + ε) * ((∏ i : Fin n, A i (scalingPerm A i)) *
                          (scaledMatrix A).permanent) := h2
                    _ = (∏ i : Fin n, A i (scalingPerm A i)) *
                          ((1 + ε) * (scaledMatrix A).permanent) := by ring)
              · rw [hper_eq]
                exact (by
                  calc (1 - ε) * ((∏ i : Fin n, A i (scalingPerm A i)) *
                        (scaledMatrix A).permanent)
                      = (∏ i : Fin n, A i (scalingPerm A i)) *
                          ((1 - ε) * (scaledMatrix A).permanent) := by ring
                    _ ≤ (∏ i : Fin n, A i (scalingPerm A i)) * sampleMedian Ω :=
                        mul_le_mul_of_nonneg_left h1 hscale_pos.le)
              · rw [hper_eq]
                exact (by
                  calc (∏ i : Fin n, A i (scalingPerm A i)) * sampleMedian Ω
                      ≤ (∏ i : Fin n, A i (scalingPerm A i)) *
                          ((1 + ε) * (scaledMatrix A).permanent) :=
                        mul_le_mul_of_nonneg_left h2 hscale_pos.le
                    _ = (1 + ε) * ((∏ i : Fin n, A i (scalingPerm A i)) *
                          (scaledMatrix A).permanent) := by ring)
            rw [hpre]
            exact median_repPMF_fail_le hn2 hB hε0 hε1 hδ0
  refine ⟨hfail, ?_⟩
  have hcompl : BadZᶜ = {z | (1 - ε) * A.permanent ≤ z ∧ z ≤ (1 + ε) * A.permanent} := by
    ext z; simp [BadZ]
  simpa only [hcompl] using ofReal_one_sub_le_toOuterMeasure_compl (permanentFPRAS A ε δ) hfail

/-- Specialization of `permanentFPRAS_accurate` to `0/1` matrices (`thm:main-permanent`). -/
theorem permanentFPRAS_zero_one_accurate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h01 : ∀ i j : Fin n, A i j = 0 ∨ A i j = 1) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((permanentFPRAS A ε δ).toOuterMeasure
      {z | ¬ ((1 - ε) * A.permanent ≤ z ∧ z ≤ (1 + ε) * A.permanent)}).toReal ≤ δ ∧
      ENNReal.ofReal (1 - δ) ≤
        (permanentFPRAS A ε δ).toOuterMeasure
          {z | (1 - ε) * A.permanent ≤ z ∧ z ≤ (1 + ε) * A.permanent} :=
  permanentFPRAS_accurate (fun i j ↦ by rcases h01 i j with h | h <;> linarith) hε0 hε1 hδ0 hδ1

/-- Explicit $O(n^6 \varepsilon^{-2} \log^5 n \log(2 / \delta))$ Markov transition complexity
bound for `thm:main-permanent`: for all `2 ≤ n` and `0 < ε, δ < 1`,
`permanentFPRASCost n ε δ ≤ C * n^6 * ε^(-2) * (log n)^5 * log(2 / δ)`. -/
theorem permanentFPRASCost_le {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (permanentFPRASCost n ε δ : ℝ) ≤
      10 ^ 18 * (n : ℝ) ^ 6 * ε⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 5 * Real.log (2 / δ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 1 / 2 ≤ Real.log (n : ℝ) :=
    (by linarith [half_le_log_two] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hn2)
  have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hinv_ge1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by
    have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
    exact one_le_pow₀ h1
  have href : ((coolingLen n * weightRefineCost n (coolingRefineEta n) : ℕ) : ℝ) ≤
      2 * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 5 * ε⁻¹ ^ 2 := by
    have h1 := coolingRefineTotalCost_le hn
    have hpos : 0 ≤ (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4 := by positivity
    calc ((coolingLen n * weightRefineCost n (coolingRefineEta n) : ℕ) : ℝ)
        ≤ 10 ^ 13 * ((n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4) * 1 := by linarith
      _ ≤ 10 ^ 13 * ((n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_le_2log (by positivity)
      _ = (2 * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 5) * 1 := by ring
      _ ≤ (2 * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 5) * ε⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left hinv_ge1 (by positivity)
  have hL1 : ((coolingLen n + 1 : ℕ) : ℝ) ≤ 352 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    push_cast; linarith [coolingLen_le_mul_log_sq hn]
  have hst : ((stageBurnIn n ε + stageWindow n ε : ℕ) : ℝ) ≤
      10 ^ 13 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 * ε⁻¹ ^ 2 := by
    simpa only [div_eq_mul_inv, inv_pow] using stageSteps_le hn hε0 hε1
  have hest : (((coolingLen n + 1) * (stageBurnIn n ε + stageWindow n ε) : ℕ) : ℝ) ≤
      704 * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 5 * ε⁻¹ ^ 2 := by
    rw [Nat.cast_mul]
    have hmul := mul_le_mul hL1 hst (Nat.cast_nonneg _) (by positivity)
    have h5 : (352 : ℝ) * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4 * ε⁻¹ ^ 2 ≤
        (352 : ℝ) * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4 * ε⁻¹ ^ 2 *
          (2 * Real.log (n : ℝ)) :=
      le_mul_of_one_le_right (by positivity) h1_le_2log
    calc ((coolingLen n + 1 : ℕ) : ℝ) * ((stageBurnIn n ε + stageWindow n ε : ℕ) : ℝ)
        ≤ (352 : ℝ) * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4 * ε⁻¹ ^ 2 := by
            linarith
      _ ≤ (352 : ℝ) * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4 * ε⁻¹ ^ 2 *
            (2 * Real.log (n : ℝ)) := h5
      _ = 704 * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 5 * ε⁻¹ ^ 2 := by ring
  have hreps : (mainReps δ : ℝ) ≤ 19 * Real.log (2 / δ) := mainReps_le hδ0 hδ1
  rw [permanentFPRASCost_def]
  have hnot_le1 : ¬ n ≤ 1 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le1)]
  push_cast
  have hinner : ((coolingLen n : ℝ) * (weightRefineCost n (coolingRefineEta n) : ℝ) +
      ((coolingLen n : ℝ) + 1) * ((stageBurnIn n ε : ℝ) + (stageWindow n ε : ℝ))) ≤
      706 * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 5 * ε⁻¹ ^ 2 := by
    have href' : (coolingLen n : ℝ) * (weightRefineCost n (coolingRefineEta n) : ℝ) ≤
        2 * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 5 * ε⁻¹ ^ 2 := by
      simpa [Nat.cast_mul] using href
    have hest' : ((coolingLen n : ℝ) + 1) * ((stageBurnIn n ε : ℝ) + (stageWindow n ε : ℝ)) ≤
        704 * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 5 * ε⁻¹ ^ 2 := by
      simpa [Nat.cast_mul, Nat.cast_add] using hest
    linarith
  have hlog2d : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hinner_nn : 0 ≤ ((coolingLen n : ℝ) * (weightRefineCost n (coolingRefineEta n) : ℝ) +
      ((coolingLen n : ℝ) + 1) * ((stageBurnIn n ε : ℝ) + (stageWindow n ε : ℝ))) := by positivity
  have hmul := mul_le_mul hreps hinner hinner_nn (by positivity)
  have hconst : (19 : ℝ) * (706 * 10 ^ 13) ≤ 10 ^ 18 := by norm_num
  have hpos : 0 ≤ (n : ℝ) ^ 6 * ε⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 5 * Real.log (2 / δ) := by
    positivity
  have hmul_eq : (19 * Real.log (2 / δ)) *
      (706 * 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 5 * ε⁻¹ ^ 2) =
      (19 * (706 * 10 ^ 13)) *
        ((n : ℝ) ^ 6 * ε⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 5 * Real.log (2 / δ)) := by ring
  calc (mainReps δ : ℝ) * ((coolingLen n : ℝ) * (weightRefineCost n (coolingRefineEta n) : ℝ) +
        ((coolingLen n : ℝ) + 1) * ((stageBurnIn n ε : ℝ) + (stageWindow n ε : ℝ)))
      ≤ (19 * (706 * 10 ^ 13)) *
          ((n : ℝ) ^ 6 * ε⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 5 * Real.log (2 / δ)) :=
        hmul.trans_eq hmul_eq
    _ ≤ 10 ^ 18 * ((n : ℝ) ^ 6 * ε⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 5 * Real.log (2 / δ)) :=
        mul_le_mul_of_nonneg_right hconst hpos
    _ = 10 ^ 18 * (n : ℝ) ^ 6 * ε⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 5 * Real.log (2 / δ) := by ring

end MainTheorem

end Papers.arxiv_2608_26599
