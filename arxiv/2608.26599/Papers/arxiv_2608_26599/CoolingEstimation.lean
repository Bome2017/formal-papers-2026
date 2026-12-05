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

public import Papers.arxiv_2608_26599.WeightRefinement
public import Papers.arxiv_2608_26599.CoolingSchedule

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Adaptive Cooling Weight Chain and Single-Stage Ratio Estimation

Formalization of the adaptive simulated-annealing weight-refinement trajectory (`BSVV08` Section 3
+ Theorem `thm:hole-weight-boosting`), finite-prefix expectation/product-expectation bridges,
and the single-stage clamped ratio estimator (`BSVV08` Section 4.5) for proving
`thm:main-permanent` under standard Lean axioms.

## Main declarations

* `coolingWeightsPMF`, `pos_of_mem_support_coolingWeightsPMF`,
  `coolingWeightsPMF_not_accurate_le`: inductive adaptive cooling chain of hole weights using
  `weightRefinementAlg` at each step, showing simultaneous accuracy across all
  `coolingLen n + 1` phases with failure probability at most `1 / 8`.
* `coolingRefineEta`, `coolingRefineTotalCost_le`: $\eta_{\mathrm{ref}} = 1 / (8 (\ell + 1))$
  and the $O(n^6 \log^4 n)$ total weight-refinement transition cost.
* `sum_toReal_chainPrefixPMF_mul`, `prodPMF_exp_prod`, `one_add_pow_le_exp_bound`: finite-prefix
  expectation bridge, independent product expectation factorization, and product moment bounds.
* `stageBurnIn`, `stageWindow`, `clampedStageRatioEst`, `singleStage_exp_and_sq_bounds`:
  single-stage empirical ratio estimator with $[1/2, 2]$ clamping, proving quadratic bias
  $O(\varepsilon^2 / (\ell + 1))$ and variance $O(\varepsilon^2 / (\ell + 1))$ in
  $O(n^5 (\log^2 n \cdot \varepsilon^{-2} + \log n))$ steps.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_26599

/-! ### 1. Adaptive Cooling Weight-Refinement Trajectory -/

section CoolingWeightChain

/-- Recursive `PMF` generating the sequence of hole-weight matrices `Fin (k + 1) → Matrix`
along the discrete cooling schedule `coolingMatrix B`: starting from the exact initial weights
`w₀(u, z) = n` at `k = 0`, each step `m + 1` refines `w m` at activity `coolingMatrix B (m + 1)`
with target failure probability `η`. -/
def coolingWeightsPMF {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, ℝ → PMF (Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ)
  | 0, _ => PMF.pure (fun _ ↦ Matrix.of fun _ _ ↦ (n : ℝ))
  | m + 1, η =>
    (coolingWeightsPMF B m η).bind fun wseq ↦
      (weightRefinementAlg (coolingMatrix B (m + 1)) (wseq (Fin.last m)) η).map
        (Fin.snoc (α := fun _ ↦ Matrix (Fin n) (Fin n) ℝ) wseq)

theorem coolingWeightsPMF_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    coolingWeightsPMF B 0 η = PMF.pure (fun _ ↦ Matrix.of fun _ _ ↦ (n : ℝ)) := by rfl

theorem coolingWeightsPMF_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (η : ℝ) :
    coolingWeightsPMF B (m + 1) η =
      (coolingWeightsPMF B m η).bind fun wseq ↦
        (weightRefinementAlg (coolingMatrix B (m + 1)) (wseq (Fin.last m)) η).map
          (Fin.snoc (α := fun _ ↦ Matrix (Fin n) (Fin n) ℝ) wseq) := by rfl

/-- Positivity invariance along the adaptive cooling weight-refinement chain when `1 ≤ n`. -/
theorem pos_of_mem_support_coolingWeightsPMF {n : ℕ} (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    ∀ (k : ℕ) {wseq : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ},
      wseq ∈ (coolingWeightsPMF B k η).support → ∀ i : Fin (k + 1), ∀ u z : Fin n, 0 < wseq i u z
  | 0, wseq, hwseq, i, u, z => by
    rw [coolingWeightsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hwseq
    subst hwseq
    simpa using Nat.cast_pos (α := ℝ).mpr hn
  | m + 1, wseq, hwseq, i, u, z => by
    rw [coolingWeightsPMF_succ, PMF.support_bind] at hwseq
    rcases Set.mem_iUnion₂.mp hwseq with ⟨w₀, hw₀, hw_map⟩
    rw [PMF.support_map] at hw_map
    rcases hw_map with ⟨w', hw', rfl⟩
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      exact pos_of_mem_support_weightRefinementAlg (coolingMatrix_pos B (m + 1))
        (pos_of_mem_support_coolingWeightsPMF hn B η m hw₀ (Fin.last m)) hw' u z
    · intro j
      rw [Fin.snoc_castSucc]
      exact pos_of_mem_support_coolingWeightsPMF hn B η m hw₀ j u z

private lemma isRoughHoleWeight_next_of_accurate {n : ℕ} {B w : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) (m : ℕ)
    (hw : IsAccurateHoleWeight (coolingMatrix B m) w) :
    IsRoughHoleWeight (coolingMatrix B (m + 1)) w := by
  rw [isRoughHoleWeight_iff]
  rw [isAccurateHoleWeight_iff] at hw
  intro u z
  have h1 := hw u z
  have h2 := idealHoleWeight_coolingMatrix_inv_ratio_sqrt_two hB m u z
  have hi_m_pos : 0 < idealHoleWeight (coolingMatrix B m) u z :=
    idealHoleWeight_pos (coolingMatrix_pos B m) u z
  have hi_next_pos : 0 < idealHoleWeight (coolingMatrix B (m + 1)) u z :=
    idealHoleWeight_pos (coolingMatrix_pos B (m + 1)) u z
  have hfac : w u z / idealHoleWeight (coolingMatrix B (m + 1)) u z =
      (w u z / idealHoleWeight (coolingMatrix B m) u z) *
        (idealHoleWeight (coolingMatrix B m) u z /
          idealHoleWeight (coolingMatrix B (m + 1)) u z) := by
    field_simp [hi_m_pos.ne', hi_next_pos.ne']
  have hs2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hinv_nn : 0 ≤ 1 / √(2 : ℝ) := by positivity
  rw [hfac]
  refine ⟨?_, ?_⟩
  · calc (1 / 2 : ℝ) = (1 / √(2 : ℝ)) * (1 / √(2 : ℝ)) := by
          rw [← mul_div_mul_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      _ ≤ (w u z / idealHoleWeight (coolingMatrix B m) u z) *
            (idealHoleWeight (coolingMatrix B m) u z /
              idealHoleWeight (coolingMatrix B (m + 1)) u z) :=
          mul_le_mul h1.1 h2.1 hinv_nn (hinv_nn.trans h1.1)
  · calc (w u z / idealHoleWeight (coolingMatrix B m) u z) *
            (idealHoleWeight (coolingMatrix B m) u z /
              idealHoleWeight (coolingMatrix B (m + 1)) u z)
        ≤ √(2 : ℝ) * √(2 : ℝ) :=
          mul_le_mul h1.2 h2.2 (hinv_nn.trans h2.1) hs2_pos.le
      _ = 2 := Real.mul_self_sqrt (by norm_num)

/-- Predicate stating that all hole-weight matrices in the sequence `wseq` are accurate for their
corresponding cooling matrices `coolingMatrix B i.1`. -/
def IsAccurateWeightSeq {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (wseq : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i : Fin (k + 1), IsAccurateHoleWeight (coolingMatrix B i.1) (wseq i)

theorem isAccurateWeightSeq_def {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (wseq : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsAccurateWeightSeq B wseq =
      ∀ i : Fin (k + 1), IsAccurateHoleWeight (coolingMatrix B i.1) (wseq i) := by rfl

/-- Failure probability along the adaptive cooling chain: for `2 ≤ n`, unit-scaled `B`, and
`0 < η < 1`, the probability that any step fails `IsAccurateHoleWeight` after `k` steps is at most
`k * η`. -/
theorem coolingWeightsPMF_not_accurate_le {n : ℕ} (hn : 2 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnitScaledMatrix B) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ k : ℕ,
      (coolingWeightsPMF B k η).toOuterMeasure {wseq | ¬ IsAccurateWeightSeq B wseq} ≤
        ENNReal.ofReal ((k : ℝ) * η)
  | 0 => by
    rw [coolingWeightsPMF_zero, PMF.toOuterMeasure_pure_apply]
    have hgood : IsAccurateWeightSeq B (fun (_ : Fin 1) ↦ Matrix.of fun _ _ ↦ (n : ℝ)) := by
      rw [isAccurateWeightSeq_def]
      intro i
      rw [isAccurateHoleWeight_iff]
      intro u z
      have h0 : i = 0 := Fin.eq_zero i
      rw [h0, Fin.val_zero, coolingMatrix_def, coolingTime_zero]
      have hid := idealHoleWeight_coolingActivity_zero hB u z
      have hacc := (isAccurateHoleWeight_iff _ _).mp
        (isAccurateHoleWeight_ideal (coolingActivity_pos B 0)) u z
      simpa [hid] using hacc
    simp [hgood]
  | m + 1 => by
    classical
    let p := coolingWeightsPMF B m η
    let Bad : Set (Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :=
      {wseq | ¬ IsAccurateWeightSeq B wseq}
    let Bad' : Set (Fin (m + 2) → Matrix (Fin n) (Fin n) ℝ) :=
      {wseq | ¬ IsAccurateWeightSeq B wseq}
    have hih := coolingWeightsPMF_not_accurate_le hn hB hη0 hη1 m
    change (p.bind fun wseq ↦
        (weightRefinementAlg (coolingMatrix B (m + 1)) (wseq (Fin.last m)) η).map
          (Fin.snoc (α := fun _ ↦ Matrix (Fin n) (Fin n) ℝ) wseq)).toOuterMeasure Bad' ≤
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * η)
    rw [PMF.toOuterMeasure_bind_apply]
    have hterm (wseq : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
        p wseq *
          ((weightRefinementAlg (coolingMatrix B (m + 1)) (wseq (Fin.last m)) η).map
            (Fin.snoc (α := fun _ ↦ Matrix (Fin n) (Fin n) ℝ) wseq)).toOuterMeasure Bad' ≤
          p wseq * ENNReal.ofReal η + Bad.indicator p wseq := by
      by_cases hgood : IsAccurateWeightSeq B wseq
      · have hnot : wseq ∉ Bad := by simp [Bad, hgood]
        rw [Set.indicator_of_notMem hnot, add_zero]
        gcongr
        rw [PMF.toOuterMeasure_map_apply]
        have hsub : (Fin.snoc (α := fun _ ↦ Matrix (Fin n) (Fin n) ℝ) wseq) ⁻¹' Bad' ⊆
            {w' | ¬ IsAccurateHoleWeight (coolingMatrix B (m + 1)) w'} := by
          intro w' hw' hacc
          apply hw'
          rw [isAccurateWeightSeq_def]
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa using hacc
          · intro j
            rw [isAccurateWeightSeq_def] at hgood
            simpa using hgood j
        have hrough : IsRoughHoleWeight (coolingMatrix B (m + 1)) (wseq (Fin.last m)) :=
          isRoughHoleWeight_next_of_accurate hB m
            ((isAccurateWeightSeq_def B wseq ▸ hgood) (Fin.last m))
        have halg := (weightRefinementAlg_accurate hn (coolingMatrix_pos B (m + 1))
          hrough hη0 hη1).1
        have hle :
            ((weightRefinementAlg (coolingMatrix B (m + 1)) (wseq (Fin.last m)) η).toOuterMeasure
              {w' | ¬ IsAccurateHoleWeight (coolingMatrix B (m + 1)) w'}) ≤ ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal halg
        exact ((PMF.toOuterMeasure _).mono hsub).trans hle
      · have hmem : wseq ∈ Bad := hgood
        rw [Set.indicator_of_mem hmem]
        have hle1 : ((weightRefinementAlg (coolingMatrix B (m + 1)) (wseq (Fin.last m)) η).map
            (Fin.snoc (α := fun _ ↦ Matrix (Fin n) (Fin n) ℝ) wseq)).toOuterMeasure Bad' ≤ 1 := by
          refine ((PMF.toOuterMeasure _).mono (Set.subset_univ _)).trans_eq ?_
          exact (PMF.toOuterMeasure_apply_eq_one_iff _ Set.univ).mpr (Set.subset_univ _)
        exact (mul_le_of_le_one_right bot_le hle1).trans le_add_self
    have htsum_le :
        (∑' wseq, p wseq *
          ((weightRefinementAlg (coolingMatrix B (m + 1)) (wseq (Fin.last m)) η).map
            (Fin.snoc (α := fun _ ↦ Matrix (Fin n) (Fin n) ℝ) wseq)).toOuterMeasure Bad') ≤
          (∑' wseq, (p wseq * ENNReal.ofReal η + Bad.indicator p wseq)) :=
      tsum_le_tsum hterm
    have hadd : (∑' wseq, (p wseq * ENNReal.ofReal η + Bad.indicator p wseq)) =
        (∑' wseq, p wseq * ENNReal.ofReal η) + ∑' wseq, Bad.indicator p wseq :=
      Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
    have hfirst : (∑' wseq, p wseq * ENNReal.ofReal η) = ENNReal.ofReal η := by
      rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
    have hsecond : (∑' wseq, Bad.indicator p wseq) = p.toOuterMeasure Bad :=
      (PMF.toOuterMeasure_apply p Bad).symm
    have hrhs :
        ENNReal.ofReal η + p.toOuterMeasure Bad ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * η) := by
      have hm1 : ENNReal.ofReal η + ENNReal.ofReal ((m : ℝ) * η) =
          ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * η) := by
        rw [← ENNReal.ofReal_add hη0.le (mul_nonneg (Nat.cast_nonneg m) hη0.le)]
        congr 1; push_cast; ring
      exact hm1 ▸ add_le_add le_rfl hih
    exact (htsum_le.trans_eq hadd).trans ((by rw [hfirst, hsecond] :
      (∑' wseq, p wseq * ENNReal.ofReal η) + ∑' wseq, Bad.indicator p wseq =
        ENNReal.ofReal η + p.toOuterMeasure Bad).le.trans hrhs)

/-- Per-phase failure target $\eta_{\mathrm{ref}} = 1 / (8 (\ell + 1))$ used in Phase 1. -/
def coolingRefineEta (n : ℕ) : ℝ := 1 / (8 * ((coolingLen n + 1 : ℕ) : ℝ))

theorem coolingRefineEta_def (n : ℕ) :
    coolingRefineEta n = 1 / (8 * ((coolingLen n + 1 : ℕ) : ℝ)) := by rfl

theorem coolingRefineEta_pos (n : ℕ) : 0 < coolingRefineEta n := by
  rw [coolingRefineEta_def]; positivity

theorem coolingRefineEta_lt_one (n : ℕ) : coolingRefineEta n < 1 := by
  rw [coolingRefineEta_def]
  have h1 : (1 : ℝ) ≤ ((coolingLen n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  rw [div_lt_one (by positivity)]; linarith

theorem coolingWeightsPMF_fail_le_eighth {n : ℕ} (hn : 2 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnitScaledMatrix B) :
    ((coolingWeightsPMF B (coolingLen n) (coolingRefineEta n)).toOuterMeasure
      {wseq | ¬ IsAccurateWeightSeq B wseq}).toReal ≤ 1 / 8 := by
  have hle := coolingWeightsPMF_not_accurate_le hn hB (coolingRefineEta_pos n)
    (coolingRefineEta_lt_one n) (coolingLen n)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (coolingRefineEta_pos n).le)] at hreal
  refine hreal.trans ?_
  rw [coolingRefineEta_def]
  have hpos : (0 : ℝ) < ((coolingLen n + 1 : ℕ) : ℝ) := by positivity
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  push_cast; linarith

/-- Explicit $O(n^6 (\log n)^4)$ transition-count bound for all `coolingLen n` refinement phases. -/
theorem coolingRefineTotalCost_le {n : ℕ} (hn : 2 ≤ n) :
    ((coolingLen n * weightRefineCost n (coolingRefineEta n) : ℕ) : ℝ) ≤
      10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 1 / 2 ≤ Real.log (n : ℝ) :=
    (by linarith [half_le_log_two] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hn2)
  have hL : (coolingLen n : ℝ) ≤ 350 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
    coolingLen_le_mul_log_sq hn
  have h1_le : (1 : ℝ) ≤ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hL1 : ((coolingLen n + 1 : ℕ) : ℝ) ≤ 352 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    push_cast; linarith
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hL1_n3 : ((coolingLen n + 1 : ℕ) : ℝ) ≤ 352 * (n : ℝ) ^ 3 := by
    have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
        exact hlog_le_n)
    calc ((coolingLen n + 1 : ℕ) : ℝ)
        ≤ 352 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := hL1
      _ ≤ 352 * (n : ℝ) * (n : ℝ) ^ 2 := by gcongr
      _ = 352 * (n : ℝ) ^ 3 := by ring
  have harg_le : 2 * (n : ℝ) / coolingRefineEta n ≤ (n : ℝ) ^ 17 := by
    rw [coolingRefineEta_def]
    have h2 : 2 * (n : ℝ) / (1 / (8 * ((coolingLen n + 1 : ℕ) : ℝ))) =
        16 * (n : ℝ) * ((coolingLen n + 1 : ℕ) : ℝ) := by
      rw [div_div_eq_mul_div, div_one]; ring
    rw [h2]
    have hpow : (5632 : ℝ) ≤ (n : ℝ) ^ 13 := by
      have h13 : (2 : ℝ) ^ 13 ≤ (n : ℝ) ^ 13 := pow_le_pow_left₀ (by norm_num) hn2 13
      linarith [show (5632 : ℝ) ≤ (2 : ℝ) ^ 13 by norm_num]
    calc 16 * (n : ℝ) * ((coolingLen n + 1 : ℕ) : ℝ)
        ≤ 16 * (n : ℝ) * (352 * (n : ℝ) ^ 3) := by gcongr
      _ = 5632 * (n : ℝ) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 13 * (n : ℝ) ^ 4 := by gcongr
      _ = (n : ℝ) ^ 17 := by ring
  have hlog_arg : Real.log (2 * (n : ℝ) / coolingRefineEta n) ≤ 17 * Real.log (n : ℝ) := by
    calc Real.log (2 * (n : ℝ) / coolingRefineEta n)
        ≤ Real.log ((n : ℝ) ^ 17) :=
          Real.log_le_log (div_pos (by positivity) (coolingRefineEta_pos n)) harg_le
      _ = 17 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hcost_one := weightRefineCost_le hn (coolingRefineEta_pos n) (coolingRefineEta_lt_one n)
  have hcost_le : (weightRefineCost n (coolingRefineEta n) : ℝ) ≤
      (16 * 10 ^ 8 * 17) * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 := by
    calc (weightRefineCost n (coolingRefineEta n) : ℝ)
        ≤ 16 * 10 ^ 8 * (n : ℝ) ^ 5 * Real.log (n : ℝ) *
            Real.log (2 * (n : ℝ) / coolingRefineEta n) := hcost_one
      _ ≤ 16 * 10 ^ 8 * (n : ℝ) ^ 5 * Real.log (n : ℝ) * (17 * Real.log (n : ℝ)) := by
          gcongr
      _ = (16 * 10 ^ 8 * 17) * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 := by ring
  rw [Nat.cast_mul]
  have hmul : (coolingLen n : ℝ) * (weightRefineCost n (coolingRefineEta n) : ℝ) ≤
      (350 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) *
        ((16 * 10 ^ 8 * 17) * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2) :=
    mul_le_mul hL hcost_le (Nat.cast_nonneg _) (by positivity)
  have hconst : (350 : ℝ) * (16 * 10 ^ 8 * 17) ≤ 10 ^ 13 := by norm_num
  have hpos : 0 ≤ (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4 := by positivity
  calc (coolingLen n : ℝ) * (weightRefineCost n (coolingRefineEta n) : ℝ)
      ≤ (350 * (16 * 10 ^ 8 * 17)) * ((n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4) := by linarith
    _ ≤ 10 ^ 13 * ((n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_right hconst hpos
    _ = 10 ^ 13 * (n : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 4 := by ring

end CoolingWeightChain

/-! ### 2. Finite-Prefix Expectations and Independent Product Bounds -/

section ProductExpectations

/-- Exact bridge between finite-sum expectation under `chainPrefixPMF hP x₀ k` and Bochner
integration of the finite prefix projection under `chainLawFrom hP x₀`. -/
theorem sum_toReal_chainPrefixPMF_mul {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (k : ℕ)
    (H : (Fin (k + 1) → S) → ℝ) :
    ∑ p : Fin (k + 1) → S, ((chainPrefixPMF hP x₀ k) p).toReal * H p =
      ∫ ω, H (fun i : Fin (k + 1) ↦ ω i) ∂(chainLawFrom hP x₀) := by
  rw [chainLawFrom_def,
    integral_markovChainLaw_prefix (diracProbVec_isProbDist x₀).nonneg
      (diracProbVec_isProbDist x₀).sum_eq_one hP.nonneg hP.row_sum k H]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [chainPrefixPMF_def, IsProbDist.toReal_toPMF_apply, chainPrefixProb_def]

/-- Factorization of product expectations over independent `prodPMF` coordinates. -/
theorem prodPMF_exp_prod {I : Type*} [Fintype I] [DecidableEq I] {Θ : I → Type*}
    [∀ i, Fintype (Θ i)] (P : ∀ i, PMF (Θ i)) (F : ∀ i, Θ i → ℝ) :
    ∑ Ω : (∀ i, Θ i), ((prodPMF P) Ω).toReal * (∏ i : I, F i (Ω i)) =
      ∏ i : I, ∑ x : Θ i, (P i x).toReal * F i x := by
  calc ∑ Ω : (∀ i, Θ i), ((prodPMF P) Ω).toReal * (∏ i : I, F i (Ω i))
      = ∑ Ω : (∀ i, Θ i), ∏ i : I, ((P i (Ω i)).toReal * F i (Ω i)) := by
          refine sum_congr rfl fun Ω _ ↦ ?_
          rw [toReal_prodPMF_apply, ← Finset.prod_mul_distrib]
    _ = ∏ i : I, ∑ x : Θ i, (P i x).toReal * F i x :=
          (Fintype.prod_sum fun i x ↦ (P i x).toReal * F i x).symm

private lemma one_sub_mul_le_pow {a : ℝ} (ha1 : a ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * a ≤ (1 - a) ^ m := by
  simpa [sub_eq_add_neg] using one_add_mul_le_pow (show (-2 : ℝ) ≤ -a by linarith) m

private lemma one_add_pow_le_one_add_two_mul {a : ℝ} (ha0 : 0 ≤ a) (m : ℕ)
    (hma : (m : ℝ) * a ≤ 1 / 2) :
    (1 + a) ^ m ≤ 1 + 2 * ((m : ℝ) * a) := by
  set x := (m : ℝ) * a
  have hexp1 : (1 + a) ^ m ≤ Real.exp x := by
    calc (1 + a) ^ m ≤ (Real.exp a) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp a]) m
      _ = Real.exp x := by rw [← Real.exp_nat_mul]
  have h1x : (1 - x) ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h1x_pos : 0 < 1 - x := by linarith
  have hexp2 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ h1x_pos h1x
  have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ h1x_pos]
    have hx_nn : 0 ≤ x := mul_nonneg (Nat.cast_nonneg m) ha0
    nlinarith
  exact hexp1.trans (hexp2.trans hinv)

/-- Product-moment error bound: for any sequence of independent finite-state expectations `e k` and
second moments `s k` over `Fin m` with `|e k - 1| ≤ a` and `s k - 2 * e k + 1 ≤ a`, if
`m * a ≤ ε ^ 2 / 64` and `0 < ε < 1`, then `(∏ k, s k) - 2 * (∏ k, e k) + 1 ≤ ε ^ 2 / 8`. -/
theorem prod_second_moment_sub_one_le {m : ℕ} {e s : Fin m → ℝ} {a ε : ℝ}
    (ha0 : 0 ≤ a) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hma : (m : ℝ) * a ≤ ε ^ 2 / 64)
    (he : ∀ k : Fin m, 1 - a ≤ e k ∧ e k ≤ 1 + a)
    (hs0 : ∀ k : Fin m, 0 ≤ s k)
    (hvar : ∀ k : Fin m, s k - 2 * e k + 1 ≤ a) :
    (∏ k : Fin m, s k) - 2 * (∏ k : Fin m, e k) + 1 ≤ ε ^ 2 / 8 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Finset.univ_eq_empty, prod_empty, mul_one]
    linarith [div_nonneg (sq_nonneg ε) (by norm_num : (0 : ℝ) ≤ 8)]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
    have ha1 : a ≤ 1 / 64 := by nlinarith
    have hm_a_le : (m : ℝ) * (3 * a) ≤ 1 / 2 := by nlinarith
    have he_nn (k : Fin m) : 0 ≤ e k := by linarith [(he k).1]
    have he_prod_lb : 1 - (m : ℝ) * a ≤ ∏ k : Fin m, e k := by
      calc 1 - (m : ℝ) * a ≤ (1 - a) ^ m := one_sub_mul_le_pow (by linarith) m
        _ = ∏ _k : Fin m, (1 - a) := by simp
        _ ≤ ∏ k : Fin m, e k := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun k _ ↦ (he k).1
    have hs_ub (k : Fin m) : s k ≤ 1 + 3 * a := by linarith [(he k).2, hvar k]
    have hs_prod_ub : ∏ k : Fin m, s k ≤ 1 + 6 * ((m : ℝ) * a) := by
      calc ∏ k : Fin m, s k ≤ ∏ _k : Fin m, (1 + 3 * a) :=
            Finset.prod_le_prod₀ (fun k _ ↦ hs0 k) fun k _ ↦ hs_ub k
        _ = (1 + 3 * a) ^ m := by simp
        _ ≤ 1 + 2 * ((m : ℝ) * (3 * a)) := one_add_pow_le_one_add_two_mul (by linarith) m hm_a_le
        _ = 1 + 6 * ((m : ℝ) * a) := by ring
    linarith

end ProductExpectations

/-! ### 3. Single-Stage Clamped Ratio Estimator and Second-Moment Analysis -/

section SingleStage

/-- Burn-in transition count per annealing ratio stage: reaches total-variation distance
`ε^2 / (64000000 * (coolingLen n + 1))` under scaled rough hole weights. -/
def stageBurnIn (n : ℕ) (ε : ℝ) : ℕ :=
  burnInSteps (2560 * (n : ℝ) ^ 4) (1 / (3 * (n.factorial : ℝ)))
    (ε ^ 2 / (64000000 * ((coolingLen n + 1 : ℕ) : ℝ)))

theorem stageBurnIn_def (n : ℕ) (ε : ℝ) :
    stageBurnIn n ε =
      burnInSteps (2560 * (n : ℝ) ^ 4) (1 / (3 * (n.factorial : ℝ)))
        (ε ^ 2 / (64000000 * ((coolingLen n + 1 : ℕ) : ℝ))) := by rfl

/-- Post-burn-in sampling window per annealing ratio stage: `⌈2^34 * n^4 * (ℓ + 1) / ε^2⌉₊`,
which is $O(n^5 (\log n)^2 \varepsilon^{-2})$. -/
def stageWindow (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈(17179869184 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) / ε ^ 2⌉₊

theorem stageWindow_def (n : ℕ) (ε : ℝ) :
    stageWindow n ε =
      ⌈(17179869184 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) / ε ^ 2⌉₊ := by rfl

theorem one_le_stageWindow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) : 1 ≤ stageWindow n ε := by
  rw [stageWindow_def]
  exact Nat.ceil_pos.mpr (by
    have h0 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hn) 4
    have h1 : (0 : ℝ) < ((coolingLen n + 1 : ℕ) : ℝ) := by positivity
    positivity)

/-- Stage observable on `MatchingSpace n`: equals `lam₂(M) / lam₁(M)` when `s = perfect M`, and `0`
on near-perfect matchings. -/
def stageRatioObs {n : ℕ} (lam₁ lam₂ : Matrix (Fin n) (Fin n) ℝ) : MatchingSpace n → ℝ
  | Sum.inl M => matchingWeight lam₂ M.1 / matchingWeight lam₁ M.1
  | Sum.inr _ => 0

theorem stageRatioObs_def {n : ℕ} (lam₁ lam₂ : Matrix (Fin n) (Fin n) ℝ) (s : MatchingSpace n) :
    stageRatioObs lam₁ lam₂ s = match s with
      | Sum.inl M => matchingWeight lam₂ M.1 / matchingWeight lam₁ M.1
      | Sum.inr _ => 0 := by rfl

@[simp] theorem stageRatioObs_perfect {n : ℕ} (lam₁ lam₂ : Matrix (Fin n) (Fin n) ℝ)
    (M : PerfectMatching n) :
    stageRatioObs lam₁ lam₂ (MatchingSpace.perfect M) =
      matchingWeight lam₂ M.1 / matchingWeight lam₁ M.1 := by
  rw [stageRatioObs_def, MatchingSpace.perfect_def]

@[simp] theorem stageRatioObs_nearPerfect {n : ℕ} (lam₁ lam₂ : Matrix (Fin n) (Fin n) ℝ)
    {u z : Fin n} (M : NearPerfectMatching n u z) :
    stageRatioObs lam₁ lam₂ (MatchingSpace.nearPerfect M) = 0 := by
  rw [stageRatioObs_def, MatchingSpace.nearPerfect_def]

theorem stageRatioObs_mem_Icc {n : ℕ} {lam₁ lam₂ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : ∀ i j, 0 < lam₁ i j) (h2 : ∀ i j, 0 ≤ lam₂ i j) (hle : ∀ i j, lam₂ i j ≤ lam₁ i j)
    (s : MatchingSpace n) :
    stageRatioObs lam₁ lam₂ s ∈ Set.Icc (0 : ℝ) 1 := by
  rcases MatchingSpace.cases s with ⟨M, rfl⟩ | ⟨u, z, M, rfl⟩
  · rw [stageRatioObs_perfect]
    have hpos : 0 < matchingWeight lam₁ M.1 := matchingWeight_pos h1 M.1
    have hnn : 0 ≤ matchingWeight lam₂ M.1 := matchingWeight_nonneg h2 M.1
    have hwle : matchingWeight lam₂ M.1 ≤ matchingWeight lam₁ M.1 := by
      rw [matchingWeight_def, matchingWeight_def]
      exact Finset.prod_le_prod₀ (fun e _ ↦ h2 e.1 e.2) fun e _ ↦ hle e.1 e.2
    exact ⟨div_nonneg hnn hpos.le, (div_le_one hpos).mpr hwle⟩
  · simp

/-- Indicator of the perfect-matching block on `MatchingSpace n`. -/
def perfectBlockInd {n : ℕ} (s : MatchingSpace n) : ℝ :=
  if s ∈ perfectBlock n then 1 else 0

@[simp] theorem perfectBlockInd_apply {n : ℕ} (s : MatchingSpace n) :
    perfectBlockInd s = if s ∈ perfectBlock n then 1 else 0 := by rfl

theorem perfectBlockInd_mem_Icc {n : ℕ} (s : MatchingSpace n) :
    perfectBlockInd s ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hs : s ∈ perfectBlock n <;> simp [hs]

/-- Stationary expectation of `stageRatioObs lam₁ lam₂` equals `π(P) * (Z_∅(lam₂) / Z_∅(lam₁))`. -/
theorem stationaryExp_stageRatioObs {n : ℕ} {lam₁ lam₂ w : Matrix (Fin n) (Fin n) ℝ}
    (h1 : ∀ i j, 0 < lam₁ i j) (hw : ∀ u z, 0 < w u z) :
    stationaryExp (jsvStationary lam₁ w) (stageRatioObs lam₁ lam₂) =
      blockMass (jsvStationary lam₁ w) (perfectBlock n) *
        (perfectPartFn lam₂ / perfectPartFn lam₁) := by
  rw [stationaryExp_def, MatchingSpace.sum_univ]
  have hzero : ∑ u : Fin n, ∑ z : Fin n, ∑ M : NearPerfectMatching n u z,
      jsvStationary lam₁ w (MatchingSpace.nearPerfect M) *
        stageRatioObs lam₁ lam₂ (MatchingSpace.nearPerfect M) = 0 := by
    refine sum_eq_zero fun u _ ↦ sum_eq_zero fun z _ ↦ sum_eq_zero fun M _ ↦ ?_
    simp
  have hsum_perf : ∑ M : PerfectMatching n,
      jsvStationary lam₁ w (MatchingSpace.perfect M) *
        stageRatioObs lam₁ lam₂ (MatchingSpace.perfect M) =
      perfectPartFn lam₂ / jsvPartFn lam₁ w := by
    have hpt (M : PerfectMatching n) :
        jsvStationary lam₁ w (MatchingSpace.perfect M) *
          stageRatioObs lam₁ lam₂ (MatchingSpace.perfect M) =
          matchingWeight lam₂ M.1 / jsvPartFn lam₁ w := by
      rw [jsvStationary_apply, jsvUnnormWeight_perfect, stageRatioObs_perfect]
      have hm := (matchingWeight_pos h1 M.1).ne'
      have hz := (jsvPartFn_pos h1 hw).ne'
      field_simp [hm, hz]
    simp_rw [hpt, ← sum_div, ← perfectPartFn_def]
  rw [hzero, add_zero, hsum_perf, blockMass_perfectBlock]
  have hz := (jsvPartFn_pos h1 hw).ne'
  have hp := (perfectPartFn_pos h1).ne'
  field_simp [hz, hp]

theorem stationaryExp_perfectBlockInd {n : ℕ} (lam w : Matrix (Fin n) (Fin n) ℝ) :
    stationaryExp (jsvStationary lam w) perfectBlockInd =
      blockMass (jsvStationary lam w) (perfectBlock n) := by
  rw [stationaryExp_def, blockMass_def]
  simp only [perfectBlockInd_apply, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_congr (by ext s; simp) fun _ _ ↦ rfl

/-- Post-burn-in empirical numerator, denominator, and `[1/2, 2]`-clamped stage ratio estimator
computed from a finite prefix trajectory `p : Fin (t_burn + m + 1) → MatchingSpace n`. -/
def stagePostBurnMean {n : ℕ} (f : MatchingSpace n → ℝ) (t_burn m : ℕ)
    (p : Fin (t_burn + m + 1) → MatchingSpace n) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, f (p ⟨t_burn + i.1, by have hi := i.2; omega⟩)

theorem stagePostBurnMean_def {n : ℕ} (f : MatchingSpace n → ℝ) (t_burn m : ℕ)
    (p : Fin (t_burn + m + 1) → MatchingSpace n) :
    stagePostBurnMean f t_burn m p =
      (1 / (m : ℝ)) * ∑ i : Fin m, f (p ⟨t_burn + i.1, by have hi := i.2; omega⟩) := by rfl

theorem stagePostBurnMean_mem_Icc {n : ℕ} {f : MatchingSpace n → ℝ}
    (hf : ∀ s, f s ∈ Set.Icc (0 : ℝ) 1) (t_burn : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (p : Fin (t_burn + m + 1) → MatchingSpace n) :
    stagePostBurnMean f t_burn m p ∈ Set.Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [stagePostBurnMean_def]
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ (hf _).1), ?_⟩
  calc (1 / (m : ℝ)) * ∑ i : Fin m, f (p ⟨t_burn + i.1, _⟩)
      ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hf _).2) (by positivity)
    _ = 1 := by simp [hm_pos.ne']

/-- Clamped stage ratio estimator `min 2 (max (1/2) (N̂ / max (1/6) D̂))` ∈ `[1/2, 2]`. -/
def clampedStageRatioEst {n : ℕ} (lam₁ lam₂ : Matrix (Fin n) (Fin n) ℝ)
    (t_burn m : ℕ) (p : Fin (t_burn + m + 1) → MatchingSpace n) : ℝ :=
  let nEst := stagePostBurnMean (stageRatioObs lam₁ lam₂) t_burn m p
  let dEst := stagePostBurnMean perfectBlockInd t_burn m p
  min 2 (max (1 / 2 : ℝ) (nEst / max (1 / 6 : ℝ) dEst))

theorem clampedStageRatioEst_def {n : ℕ} (lam₁ lam₂ : Matrix (Fin n) (Fin n) ℝ)
    (t_burn m : ℕ) (p : Fin (t_burn + m + 1) → MatchingSpace n) :
    clampedStageRatioEst lam₁ lam₂ t_burn m p =
      min 2 (max (1 / 2 : ℝ) (stagePostBurnMean (stageRatioObs lam₁ lam₂) t_burn m p /
        max (1 / 6 : ℝ) (stagePostBurnMean perfectBlockInd t_burn m p))) := by rfl

theorem clampedStageRatioEst_mem_Icc {n : ℕ} (lam₁ lam₂ : Matrix (Fin n) (Fin n) ℝ)
    (t_burn m : ℕ) (p : Fin (t_burn + m + 1) → MatchingSpace n) :
    clampedStageRatioEst lam₁ lam₂ t_burn m p ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  rw [clampedStageRatioEst_def]
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- Pointwise Taylor / clamping decomposition for `clampedStageRatioEst`:
for `nEst, dEst ∈ [0, 1]`, `r ∈ [49/64, 1]`, and `μD ∈ [1/3, 1]` with `μN = r * μD`, writing
`δN = nEst - μN` and `δD = dEst - μD` and `rHat = min 2 (max (1/2) (nEst / max (1/6) dEst))`,
we have `|rHat - r - (δN - r * δD) / μD| ≤ 9216 * (δN ^ 2 + δD ^ 2)` and
`(rHat - r) ^ 2 ≤ 144 * (δN ^ 2 + δD ^ 2)`. -/
private lemma clamped_ratio_taylor_pointwise {nEst dEst r μD : ℝ}
    (hnEst : nEst ∈ Set.Icc (0 : ℝ) 1) (hdEst : dEst ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (49 / 64 : ℝ) 1) (hμD : μD ∈ Set.Icc (1 / 3 : ℝ) 1) :
    let δN := nEst - r * μD
    let δD := dEst - μD
    let rHat := min 2 (max (1 / 2 : ℝ) (nEst / max (1 / 6 : ℝ) dEst))
    |rHat - r - (δN - r * δD) / μD| ≤ 9216 * (δN ^ 2 + δD ^ 2) ∧
      (rHat - r) ^ 2 ≤ 144 * (δN ^ 2 + δD ^ 2) := by
  dsimp only
  set δN := nEst - r * μD
  set δD := dEst - μD
  set rTilde := nEst / max (1 / 6 : ℝ) dEst
  set rHat := min 2 (max (1 / 2 : ℝ) rTilde)
  have hrHat_mem : rHat ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hrHat_sub_bd : |rHat - r| ≤ 2 := abs_le.mpr ⟨by linarith [hrHat_mem.1, hr.2],
    by linarith [hrHat_mem.2, hr.1]⟩
  have hδN_bd : |δN| ≤ 1 := by
    have hrmu : r * μD ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (by linarith [hr.1]) (by linarith [hμD.1]),
       (mul_le_of_le_one_left (by linarith [hμD.1]) hr.2).trans hμD.2⟩
    exact abs_le.mpr ⟨by linarith [hnEst.1, hrmu.2], by linarith [hnEst.2, hrmu.1]⟩
  have hδD_bd : |δD| ≤ 1 := abs_le.mpr ⟨by linarith [hdEst.1, hμD.2],
    by linarith [hdEst.2, hμD.1]⟩
  have hlin_bd : |(δN - r * δD) / μD| ≤ 6 := by
    have hr_nn : 0 ≤ r := by linarith [hr.1]
    have hnum : |δN - r * δD| ≤ 2 := by
      have h1 : |δN - r * δD| ≤ |δN| + |r * δD| := abs_sub _ _
      have h2 : |r * δD| ≤ |δD| := by
        rw [abs_mul, abs_of_nonneg hr_nn]
        exact mul_le_of_le_one_left (abs_nonneg δD) hr.2
      linarith [hδN_bd, hδD_bd]
    have hμ_pos : 0 < μD := by linarith [hμD.1]
    rw [abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
    linarith [hμD.1, abs_nonneg (δN - r * δD)]
  have htotal_bd : |rHat - r - (δN - r * δD) / μD| ≤ 8 :=
    (abs_sub _ _).trans (by linarith [hrHat_sub_bd, hlin_bd])
  by_cases hD : dEst < 1 / 6
  · have hδD_ge : (1 / 6 : ℝ) ≤ -δD := by linarith [hμD.1]
    have h1_le : (1 : ℝ) ≤ 36 * δD ^ 2 := by nlinarith
    have hsq_nn : 0 ≤ δN ^ 2 := sq_nonneg δN
    refine ⟨htotal_bd.trans (by nlinarith), ?_⟩
    have hr2 : (rHat - r) ^ 2 ≤ 4 := by
      have h : |rHat - r| ^ 2 ≤ (2 : ℝ) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) hrHat_sub_bd 2
      rw [sq_abs] at h
      linarith
    nlinarith
  · push Not at hD
    have hmaxD : max (1 / 6 : ℝ) dEst = dEst := max_eq_right hD
    have hrTilde_eq : rTilde = nEst / dEst := by dsimp only [rTilde]; rw [hmaxD]
    have hd_pos : 0 < dEst := by linarith
    have hμD_pos : 0 < μD := by linarith [hμD.1]
    have hdiff_id : rTilde - r = (δN - r * δD) / dEst := by
      rw [hrTilde_eq]
      field_simp [hd_pos.ne']
      dsimp only [δN, δD]; ring
    have hnum_bd : |δN - r * δD| ≤ |δN| + |δD| := by
      have hr_nn : 0 ≤ r := by linarith [hr.1]
      have h1 : |δN - r * δD| ≤ |δN| + |r * δD| := abs_sub _ _
      have h2 : |r * δD| ≤ |δD| := by
        rw [abs_mul, abs_of_nonneg hr_nn]
        exact mul_le_of_le_one_left (abs_nonneg δD) hr.2
      linarith
    have hdiff_abs : |rTilde - r| ≤ 6 * (|δN| + |δD|) := by
      rw [hdiff_id, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have h6 : |δN| + |δD| ≤ 6 * (|δN| + |δD|) * dEst := by
        have hsum_nn : 0 ≤ |δN| + |δD| := add_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith [hD]
      linarith
    have hclamp_dist : |rHat - r| ≤ |rTilde - r| := by
      rw [abs_le]
      rcases le_total rTilde (1 / 2 : ℝ) with hlo | hlo
      · have hm : rHat = 1 / 2 := by
          dsimp only [rHat]
          rw [max_eq_left hlo, min_eq_right (by norm_num)]
        rw [hm]
        exact ⟨by linarith [hr.1, neg_le_abs (rTilde - r)],
          by linarith [hr.1, abs_nonneg (rTilde - r)]⟩
      · rcases le_total rTilde 2 with hhi | hhi
        · have hm : rHat = rTilde := by
            dsimp only [rHat]
            rw [max_eq_right hlo, min_eq_right hhi]
          rw [hm]; exact abs_le.mp le_rfl
        · have hm : rHat = 2 := by
            dsimp only [rHat]
            rw [max_eq_right hlo, min_eq_left hhi]
          rw [hm]
          exact ⟨by linarith [hr.2, abs_nonneg (rTilde - r)],
            by linarith [hr.2, le_abs_self (rTilde - r)]⟩
    have hsq_bd : (rHat - r) ^ 2 ≤ 144 * (δN ^ 2 + δD ^ 2) := by
      have h1 : |rHat - r| ≤ 6 * (|δN| + |δD|) := hclamp_dist.trans hdiff_abs
      have h2 : (rHat - r) ^ 2 ≤ (6 * (|δN| + |δD|)) ^ 2 := by
        have hs : |rHat - r| ^ 2 ≤ (6 * (|δN| + |δD|)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at hs
      have h3 : (6 * (|δN| + |δD|)) ^ 2 ≤ 72 * (|δN| ^ 2 + |δD| ^ 2) := by
        nlinarith [sq_nonneg (|δN| - |δD|)]
      have h4 : |δN| ^ 2 + |δD| ^ 2 = δN ^ 2 + δD ^ 2 := by simp [sq_abs]
      linarith [sq_nonneg δN, sq_nonneg δD]
    refine ⟨?_, hsq_bd⟩
    by_cases hin : rTilde ∈ Set.Icc (1 / 2 : ℝ) 2
    · have hrHat_eq : rHat = rTilde := by
        dsimp only [rHat]
        rw [max_eq_right hin.1, min_eq_right hin.2]
      have hid2 : rHat - r - (δN - r * δD) / μD = -((δN - r * δD) * δD / (μD * dEst)) := by
        rw [hrHat_eq, hdiff_id]
        field_simp [hd_pos.ne', hμD_pos.ne']
        dsimp only [δD]; ring
      rw [hid2, abs_neg, abs_div, abs_mul, abs_of_pos (mul_pos hμD_pos hd_pos),
        div_le_iff₀ (mul_pos hμD_pos hd_pos)]
      have hprod : |δN - r * δD| * |δD| ≤ (|δN| + |δD|) * |δD| :=
        mul_le_mul_of_nonneg_right hnum_bd (abs_nonneg δD)
      have hquad : (|δN| + |δD|) * |δD| ≤ (1 / 2 : ℝ) * δN ^ 2 + (3 / 2 : ℝ) * δD ^ 2 := by
        nlinarith [sq_nonneg (|δN| - |δD|), sq_abs δN, sq_abs δD]
      have hden_ge : (1 / 18 : ℝ) ≤ μD * dEst := by nlinarith [hμD.1, hD]
      nlinarith [sq_nonneg δN, sq_nonneg δD]
    · have hfar : (1 / 4 : ℝ) ≤ |rTilde - r| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hin
        rcases hin with hlt | hgt
        · exact (by linarith [hr.1] : (1 / 4 : ℝ) ≤ r - rTilde).trans (by
            rw [← neg_sub rTilde r]; exact neg_le_abs (rTilde - r))
        · exact (by linarith [hr.2] : (1 / 4 : ℝ) ≤ rTilde - r).trans (le_abs_self (rTilde - r))
      have hsum_abs : (1 : ℝ) ≤ 24 * (|δN| + |δD|) := by linarith
      have h1_le : (1 : ℝ) ≤ 1152 * (δN ^ 2 + δD ^ 2) := by
        have hsq : (1 : ℝ) ^ 2 ≤ (24 * (|δN| + |δD|)) ^ 2 := by nlinarith
        have h2 : (24 * (|δN| + |δD|)) ^ 2 ≤ 1152 * (|δN| ^ 2 + |δD| ^ 2) := by
          nlinarith [sq_nonneg (|δN| - |δD|)]
        have h3 : |δN| ^ 2 + |δD| ^ 2 = δN ^ 2 + δD ^ 2 := by simp [sq_abs]
        linarith
      exact htotal_bd.trans (by nlinarith [sq_nonneg δN, sq_nonneg δD])

theorem scaledHoleWeight_pos_of_rough {n : ℕ} {lam w : Matrix (Fin n) (Fin n) ℝ}
    (h1 : ∀ i j, 0 < lam i j) (hw : IsRoughHoleWeight lam w) (u z : Fin n) :
    0 < scaledHoleWeight w u z := by
  rw [scaledHoleWeight_apply]
  exact div_pos (hw.pos h1 u z) (pow_pos (Nat.cast_pos.mpr u.pos) 2)

private lemma stagePostBurnMean_exp_sub_le {n : ℕ}
    {lam w : Matrix (Fin n) (Fin n) ℝ} (h1 : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z)
    (x₀ : MatchingSpace n) {t_burn m : ℕ} (hm : 1 ≤ m) {η_burn : ℝ}
    (htv : tvDistVec ((jsvMatrix lam w ^ t_burn) x₀) (jsvStationary lam w) ≤ η_burn)
    (f : MatchingSpace n → ℝ) (hf : ∀ s, f s ∈ Set.Icc (0 : ℝ) 1) :
    |∑ p, ((chainPrefixPMF (isStochasticMatrix_jsvMatrix h1 hw) x₀ (t_burn + m)) p).toReal *
        (stagePostBurnMean f t_burn m p - stationaryExp (jsvStationary lam w) f)| ≤
      η_burn := by
  let _ : MeasurableSpace (MatchingSpace n) := ⊤
  have _ : MeasurableSingletonClass (MatchingSpace n) := ⟨fun _ ↦ trivial⟩
  have hP := isStochasticMatrix_jsvMatrix h1 hw
  have hrev := isReversibleMeasure_jsvMatrix h1 hw
  have hπ_prob := isProbDist_jsvStationary h1 hw
  let P := chainPrefixPMF hP x₀ (t_burn + m)
  let π := jsvStationary lam w
  let G : (Fin m → MatchingSpace n) → ℝ := fun q ↦ (1 / (m : ℝ)) * ∑ i : Fin m, f (q i)
  have hm_cast : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hG : ∀ q, G q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦ by
    refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ (hf _).1), ?_⟩
    calc (1 / (m : ℝ)) * ∑ i : Fin m, f (q i)
        ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hf _).2) (by positivity)
      _ = 1 := by simp [hm_cast.ne']
  have hint_P : ∑ p, (P p).toReal * stagePostBurnMean f t_burn m p =
      ∫ ω, G (fun i : Fin m ↦ ω (t_burn + i)) ∂(chainLawFrom hP x₀) := by
    rw [sum_toReal_chainPrefixPMF_mul hP x₀ (t_burn + m)]
    rfl
  have hint_pi : ∫ ω, G (fun i : Fin m ↦ ω i) ∂(stationaryChainLaw hP hπ_prob) =
      stationaryExp π f := by
    have hpath : (fun ω : ℕ → MatchingSpace n ↦ G (fun i : Fin m ↦ ω i.1)) = pathMean f m := by
      ext ω; simp [G, pathMean_apply]
    simpa only [hpath] using integral_stationaryChainLaw_pathMean hP hrev hπ_prob hm f
  have hshift := abs_integral_shift_chainLawFrom_sub_le hP hπ_prob x₀ t_burn m zero_le_one hG
  rw [hint_pi, one_mul] at hshift
  have hsum1 : ∑ p : Fin (t_burn + m + 1) → MatchingSpace n, (P p).toReal = 1 :=
    P.isProbDist_toProbDist.sum_eq_one
  have hsub_eq : ∑ p, (P p).toReal * (stagePostBurnMean f t_burn m p - stationaryExp π f) =
      (∑ p, (P p).toReal * stagePostBurnMean f t_burn m p) - stationaryExp π f := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hsum1, one_mul]
  rw [hsub_eq, hint_P]
  exact hshift.trans htv

private lemma stagePostBurnMean_sq_sub_le {n : ℕ}
    {lam w : Matrix (Fin n) (Fin n) ℝ} (h1 : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z)
    (x₀ : MatchingSpace n) {t_burn m : ℕ} (hm : 1 ≤ m) {η_burn : ℝ}
    (htv : tvDistVec ((jsvMatrix lam w ^ t_burn) x₀) (jsvStationary lam w) ≤ η_burn)
    (hrel : variationalRelaxationTime (jsvMatrix lam w) (jsvStationary lam w) ≤
      2560 * (n : ℝ) ^ 4)
    (f : MatchingSpace n → ℝ) (hf : ∀ s, f s ∈ Set.Icc (0 : ℝ) 1)
    (hμ : stationaryExp (jsvStationary lam w) f ∈ Set.Icc (0 : ℝ) 1) :
    ∑ p, ((chainPrefixPMF (isStochasticMatrix_jsvMatrix h1 hw) x₀ (t_burn + m)) p).toReal *
        (stagePostBurnMean f t_burn m p - stationaryExp (jsvStationary lam w) f) ^ 2 ≤
      5120 * (n : ℝ) ^ 4 / (m : ℝ) + η_burn := by
  let _ : MeasurableSpace (MatchingSpace n) := ⊤
  have _ : MeasurableSingletonClass (MatchingSpace n) := ⟨fun _ ↦ trivial⟩
  have hP := isStochasticMatrix_jsvMatrix h1 hw
  have hIrr := isIrreducible_jsvMatrix h1 hw
  have hrev := isReversibleMeasure_jsvMatrix h1 hw
  have hπ_prob := isProbDist_jsvStationary h1 hw
  have hspec := spectrum_nonneg_jsvMatrix h1 hw
  let π := jsvStationary lam w
  let G : (Fin m → MatchingSpace n) → ℝ :=
    fun q ↦ ((1 / (m : ℝ)) * ∑ i : Fin m, f (q i) - stationaryExp π f) ^ 2
  have hm_cast : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hG : ∀ q, G q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦ by
    have hmean_q : (1 / (m : ℝ)) * ∑ i : Fin m, f (q i) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ (hf _).1), ?_⟩
      calc (1 / (m : ℝ)) * ∑ i : Fin m, f (q i)
          ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hf _).2) (by positivity)
        _ = 1 := by simp [hm_cast.ne']
    refine ⟨sq_nonneg _, ?_⟩
    have habs : |(1 / (m : ℝ)) * ∑ i : Fin m, f (q i) - stationaryExp π f| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hmean_q.1, hμ.2], by linarith [hmean_q.2, hμ.1]⟩
    have hsq : |(1 / (m : ℝ)) * ∑ i : Fin m, f (q i) - stationaryExp π f| ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    dsimp only [G]
    linarith
  have hint_P :
      ∑ p, ((chainPrefixPMF hP x₀ (t_burn + m)) p).toReal *
          (stagePostBurnMean f t_burn m p - stationaryExp π f) ^ 2 =
        ∫ ω, G (fun i : Fin m ↦ ω (t_burn + i)) ∂(chainLawFrom hP x₀) := by
    rw [sum_toReal_chainPrefixPMF_mul hP x₀ (t_burn + m)]
    rfl
  have hvar_pi : ∫ ω, G (fun i : Fin m ↦ ω i) ∂(stationaryChainLaw hP hπ_prob) =
      pathVariance hP hπ_prob (pathMean f m) := by
    rw [pathVariance_def, integral_stationaryChainLaw_pathMean hP hrev hπ_prob hm f]
    congr 1; ext ω; simp [G, pathMean_apply, π]
  have hshift := abs_integral_shift_chainLawFrom_sub_le hP hπ_prob x₀ t_burn m zero_le_one hG
  rw [hvar_pi, one_mul] at hshift
  have hpath_var := pathVariance_pathMean_le_relaxationTime hP hIrr hrev hπ_prob hspec f hm
  have hstat_var : stationaryVar π f ≤ 1 :=
    (stationaryVar_le_stationaryExp hπ_prob hf).trans hμ.2
  have hpi_bd : pathVariance hP hπ_prob (pathMean f m) ≤ 5120 * (n : ℝ) ^ 4 / (m : ℝ) :=
    calc pathVariance hP hπ_prob (pathMean f m)
        ≤ (2 * variationalRelaxationTime (jsvMatrix lam w) π / (m : ℝ)) * stationaryVar π f :=
          hpath_var
      _ ≤ (2 * (2560 * (n : ℝ) ^ 4) / (m : ℝ)) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrel (by norm_num)) hm_cast.le)
            hstat_var (stationaryVar_nonneg hπ_prob.nonneg f) (by positivity)
      _ = 5120 * (n : ℝ) ^ 4 / (m : ℝ) := by ring
  have hdiff := (abs_le.mp hshift).2
  rw [hint_P]
  linarith

private lemma ratio_estimator_moments {Ω : Type*} [Fintype Ω] (P : PMF Ω)
    (nEst dEst : Ω → ℝ) {r μD η_burn α εL : ℝ}
    (hnEst : ∀ p, nEst p ∈ Set.Icc (0 : ℝ) 1)
    (hdEst : ∀ p, dEst p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (49 / 64 : ℝ) 1) (hμD : μD ∈ Set.Icc (1 / 3 : ℝ) 1)
    (hη : 0 ≤ η_burn)
    (hlinN : |∑ p, (P p).toReal * (nEst p - r * μD)| ≤ η_burn)
    (hlinD : |∑ p, (P p).toReal * (dEst p - μD)| ≤ η_burn)
    (hsqN : ∑ p, (P p).toReal * (nEst p - r * μD) ^ 2 ≤ α + η_burn)
    (hsqD : ∑ p, (P p).toReal * (dEst p - μD) ^ 2 ≤ α + η_burn)
    (hεL_lin : 18432 * (2 * α + 2 * η_burn) + 8 * η_burn ≤ εL)
    (hεL_sq : 576 * (2 * α + 2 * η_burn) ≤ εL) :
    let Y (p : Ω) : ℝ := min 2 (max (1 / 2 : ℝ) (nEst p / max (1 / 6 : ℝ) (dEst p))) / r
    (∀ p, Y p ∈ Set.Icc (1 / 2 : ℝ) 4) ∧
      1 - εL ≤ (∑ p, (P p).toReal * Y p) ∧
      (∑ p, (P p).toReal * Y p) ≤ 1 + εL ∧
      (∑ p, (P p).toReal * Y p ^ 2) - 2 * (∑ p, (P p).toReal * Y p) + 1 ≤ εL := by
  dsimp only
  have hr_pos : 0 < r := by linarith [hr.1]
  have hμD_pos : 0 < μD := by linarith [hμD.1]
  let rHat (p : Ω) : ℝ := min 2 (max (1 / 2 : ℝ) (nEst p / max (1 / 6 : ℝ) (dEst p)))
  let Y (p : Ω) : ℝ := rHat p / r
  have hsum_sq : ∑ p, (P p).toReal * ((nEst p - r * μD) ^ 2 + (dEst p - μD) ^ 2) ≤
      2 * α + 2 * η_burn := by
    simp_rw [mul_add, sum_add_distrib]
    linarith
  have hpt_bd (p : Ω) :
      |Y p - 1 - ((nEst p - r * μD) - r * (dEst p - μD)) / (r * μD)| ≤
        (18432 : ℝ) * ((nEst p - r * μD) ^ 2 + (dEst p - μD) ^ 2) ∧
      (Y p - 1) ^ 2 ≤ (576 : ℝ) * ((nEst p - r * μD) ^ 2 + (dEst p - μD) ^ 2) := by
    have hc := clamped_ratio_taylor_pointwise (hnEst p) (hdEst p) hr hμD
    dsimp only at hc
    have hY1 :
        Y p - 1 - ((nEst p - r * μD) - r * (dEst p - μD)) / (r * μD) =
          (rHat p - r - ((nEst p - r * μD) - r * (dEst p - μD)) / μD) / r := by
      dsimp only [Y, rHat]
      field_simp [hr_pos.ne', hμD_pos.ne']
    have hdiv_r_le : ∀ x : ℝ, 0 ≤ x → x / r ≤ 2 * x := fun x _ ↦ by
      rw [div_le_iff₀ hr_pos]; nlinarith [hr.1]
    refine ⟨?_, ?_⟩
    · rw [hY1, abs_div, abs_of_pos hr_pos]
      exact (hdiv_r_le _ (abs_nonneg _)).trans (by linarith [hc.1])
    · have hsq_eq : (Y p - 1) ^ 2 = (rHat p - r) ^ 2 / r ^ 2 := by
        dsimp only [Y, rHat]; field_simp [hr_pos.ne']
      have hdiv_r2 : (rHat p - r) ^ 2 / r ^ 2 ≤ 4 * (rHat p - r) ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
        have hsq_r : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith [hr.1]
        have hnn : 0 ≤ (rHat p - r) ^ 2 := sq_nonneg _
        nlinarith [hsq_r, hnn]
      exact hsq_eq ▸ hdiv_r2.trans (by linarith [hc.2])
  have hsum1 : ∑ p : Ω, (P p).toReal = 1 := P.isProbDist_toProbDist.sum_eq_one
  have hP_nn (p : Ω) : 0 ≤ (P p).toReal := ENNReal.toReal_nonneg
  have hlin_comb :
      |∑ p, (P p).toReal * (((nEst p - r * μD) - r * (dEst p - μD)) / (r * μD))| ≤
        8 * η_burn := by
    have hrew : (∑ p, (P p).toReal * (((nEst p - r * μD) - r * (dEst p - μD)) / (r * μD))) =
        ((∑ p, (P p).toReal * (nEst p - r * μD)) -
          r * ∑ p, (P p).toReal * (dEst p - μD)) / (r * μD) := by
      have hterm (p : Ω) :
          (P p).toReal * (((nEst p - r * μD) - r * (dEst p - μD)) / (r * μD)) =
          ((P p).toReal * (nEst p - r * μD) -
            r * ((P p).toReal * (dEst p - μD))) / (r * μD) := by
        ring
      simp_rw [hterm, ← sum_div, sum_sub_distrib, ← mul_sum]
    rw [hrew, abs_div, abs_of_pos (mul_pos hr_pos hμD_pos),
      div_le_iff₀ (mul_pos hr_pos hμD_pos)]
    have hnum : |(∑ p, (P p).toReal * (nEst p - r * μD)) -
        r * ∑ p, (P p).toReal * (dEst p - μD)| ≤ 2 * η_burn := by
      calc |(∑ p, (P p).toReal * (nEst p - r * μD)) - r * ∑ p, (P p).toReal * (dEst p - μD)|
          ≤ |∑ p, (P p).toReal * (nEst p - r * μD)| +
              |r * ∑ p, (P p).toReal * (dEst p - μD)| := abs_sub _ _
        _ = |∑ p, (P p).toReal * (nEst p - r * μD)| +
              r * |∑ p, (P p).toReal * (dEst p - μD)| := by
            rw [abs_mul, abs_of_pos hr_pos]
        _ ≤ η_burn + 1 * η_burn :=
            add_le_add hlinN (mul_le_mul hr.2 hlinD (abs_nonneg _) zero_le_one)
        _ = 2 * η_burn := by ring
    have hden : (1 / 4 : ℝ) ≤ r * μD := by nlinarith [hr.1, hμD.1]
    nlinarith [hη]
  have hrem : |∑ p, (P p).toReal * (Y p - 1) -
      ∑ p, (P p).toReal * (((nEst p - r * μD) - r * (dEst p - μD)) / (r * μD))| ≤
      18432 * (2 * α + 2 * η_burn) := by
    rw [← sum_sub_distrib]
    calc |∑ p, ((P p).toReal * (Y p - 1) -
            (P p).toReal * (((nEst p - r * μD) - r * (dEst p - μD)) / (r * μD)))|
        ≤ ∑ p, |(P p).toReal * (Y p - 1) -
            (P p).toReal * (((nEst p - r * μD) - r * (dEst p - μD)) / (r * μD))| :=
            abs_sum_le_sum_abs _ _
      _ = ∑ p, (P p).toReal *
            |Y p - 1 - ((nEst p - r * μD) - r * (dEst p - μD)) / (r * μD)| := by
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hP_nn p)]
      _ ≤ ∑ p, (P p).toReal * (18432 * ((nEst p - r * μD) ^ 2 + (dEst p - μD) ^ 2)) :=
          sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpt_bd p).1 (hP_nn p)
      _ = 18432 * ∑ p, (P p).toReal * ((nEst p - r * μD) ^ 2 + (dEst p - μD) ^ 2) := by
          rw [mul_sum]; refine sum_congr rfl fun p _ ↦ by ring
      _ ≤ 18432 * (2 * α + 2 * η_burn) := mul_le_mul_of_nonneg_left hsum_sq (by norm_num)
  have hmean_err : |∑ p, (P p).toReal * Y p - 1| ≤ εL := by
    have h1 : (∑ p, (P p).toReal * Y p - 1) = ∑ p, (P p).toReal * (Y p - 1) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hsum1, one_mul]
    rw [h1]
    set S1 := ∑ p, (P p).toReal * (Y p - 1)
    set S2 := ∑ p, (P p).toReal * (((nEst p - r * μD) - r * (dEst p - μD)) / (r * μD))
    have htri : |S1| ≤ |S1 - S2| + |S2| := by
      simpa only [sub_add_cancel] using abs_add_le (S1 - S2) S2
    linarith [htri, hrem, hlin_comb, hεL_lin, hη]
  have hmean_bounds := abs_le.mp hmean_err
  refine ⟨fun p ↦ ?_, by linarith [hmean_bounds.1], by linarith [hmean_bounds.2], ?_⟩
  · have hc : rHat p ∈ Set.Icc (1 / 2 : ℝ) 2 :=
      ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
    have hnum_pos : 0 ≤ rHat p := by linarith [hc.1]
    refine ⟨?_, ?_⟩
    · calc (1 / 2 : ℝ) = (1 / 2 : ℝ) / 1 := by ring
        _ ≤ rHat p / 1 := div_le_div_of_nonneg_right hc.1 zero_le_one
        _ ≤ rHat p / r := div_le_div_of_nonneg_left hnum_pos hr_pos hr.2
    · calc rHat p / r ≤ 2 / r := div_le_div_of_nonneg_right hc.2 hr_pos.le
        _ ≤ 2 / (49 / 64 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr.1
        _ ≤ 4 := by norm_num
  · have hvar_eq : (∑ p, (P p).toReal * Y p ^ 2) - 2 * (∑ p, (P p).toReal * Y p) + 1 =
        ∑ p, (P p).toReal * (Y p - 1) ^ 2 := by
      have hpt (p : Ω) : (P p).toReal * (Y p - 1) ^ 2 =
          (P p).toReal * Y p ^ 2 - 2 * ((P p).toReal * Y p) + (P p).toReal := by ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum1]
    rw [hvar_eq]
    have hvar_bd : ∑ p, (P p).toReal * (Y p - 1) ^ 2 ≤ 576 * (2 * α + 2 * η_burn) :=
      calc ∑ p, (P p).toReal * (Y p - 1) ^ 2
          ≤ ∑ p, (P p).toReal * (576 * ((nEst p - r * μD) ^ 2 + (dEst p - μD) ^ 2)) :=
            sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpt_bd p).2 (hP_nn p)
        _ = 576 * ∑ p, (P p).toReal * ((nEst p - r * μD) ^ 2 + (dEst p - μD) ^ 2) := by
            rw [mul_sum]; refine sum_congr rfl fun p _ ↦ by ring
        _ ≤ 576 * (2 * α + 2 * η_burn) := mul_le_mul_of_nonneg_left hsum_sq (by norm_num)
    exact hvar_bd.trans hεL_sq

/-- Single-stage finite-prefix moment guarantee: for `n ≥ 2`, `0 < ε < 1`, rough weights `w` for
`lam₁`, and `0 ≤ lam₂ ≤ lam₁` with ratio `r = Z_∅(lam₂) / Z_∅(lam₁) ∈ [49/64, 1]`, the
normalized estimator `Y = clampedStageRatioEst lam₁ lam₂ (stageBurnIn n ε) (stageWindow n ε) / r`
satisfies `Y ∈ [1/2, 4]`, `|E[Y] - 1| ≤ ε^2 / (64 (ℓ + 1))`, and
`E[(Y - 1)^2] ≤ ε^2 / (64 (ℓ + 1))`. -/
theorem singleStage_exp_and_sq_bounds {n : ℕ} (hn : 2 ≤ n)
    {lam₁ lam₂ w : Matrix (Fin n) (Fin n) ℝ} (h1 : ∀ i j, 0 < lam₁ i j)
    (h2 : ∀ i j, 0 ≤ lam₂ i j) (hle : ∀ i j, lam₂ i j ≤ lam₁ i j)
    (hw : IsRoughHoleWeight lam₁ w) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : perfectPartFn lam₂ / perfectPartFn lam₁ ∈ Set.Icc (49 / 64 : ℝ) 1) :
    let P := chainPrefixPMF (isStochasticMatrix_jsvMatrix h1 (scaledHoleWeight_pos_of_rough h1 hw))
      (MatchingSpace.perfect (maxWeightMatching lam₁)) (stageBurnIn n ε + stageWindow n ε)
    let r := perfectPartFn lam₂ / perfectPartFn lam₁
    let Y (p : Fin (stageBurnIn n ε + stageWindow n ε + 1) → MatchingSpace n) : ℝ :=
      clampedStageRatioEst lam₁ lam₂ (stageBurnIn n ε) (stageWindow n ε) p / r
    let L := coolingLen n
    (∀ p, Y p ∈ Set.Icc (1 / 2 : ℝ) 4) ∧
      1 - ε ^ 2 / (64 * ((L + 1 : ℕ) : ℝ)) ≤ (∑ p, (P p).toReal * Y p) ∧
      (∑ p, (P p).toReal * Y p) ≤ 1 + ε ^ 2 / (64 * ((L + 1 : ℕ) : ℝ)) ∧
      (∑ p, (P p).toReal * Y p ^ 2) - 2 * (∑ p, (P p).toReal * Y p) + 1 ≤
        ε ^ 2 / (64 * ((L + 1 : ℕ) : ℝ)) := by
  dsimp only
  set wSc := scaledHoleWeight w
  have hwSc_pos : ∀ u z, 0 < wSc u z := scaledHoleWeight_pos_of_rough h1 hw
  set t_burn := stageBurnIn n ε
  set m := stageWindow n ε
  set η_burn := ε ^ 2 / (64000000 * ((coolingLen n + 1 : ℕ) : ℝ))
  set α := (1 / 3200000 : ℝ) * (ε ^ 2 / ((coolingLen n + 1 : ℕ) : ℝ))
  set εL := ε ^ 2 / (64 * ((coolingLen n + 1 : ℕ) : ℝ))
  have hη_pos : 0 < η_burn := by positivity
  set Pmat := jsvMatrix lam₁ wSc
  set π := jsvStationary lam₁ wSc
  set x₀ := MatchingSpace.perfect (maxWeightMatching lam₁)
  set P := chainPrefixPMF (isStochasticMatrix_jsvMatrix h1 hwSc_pos) x₀ (t_burn + m)
  set r := perfectPartFn lam₂ / perfectPartFn lam₁
  have hπ_prob := isProbDist_jsvStationary h1 hwSc_pos
  have hrel : variationalRelaxationTime Pmat π ≤ 2560 * (n : ℝ) ^ 4 := by
    rw [← fullRelaxationTime_def]; exact fullRelaxationTime_scaledHoleWeight_rough_le h1 hw
  have htv : tvDistVec ((Pmat ^ t_burn) x₀) π ≤ η_burn :=
    tvDistVec_pow_maxWeightMatching_le (by omega) h1 hwSc_pos (by positivity)
      (by positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)]) hη_pos
      (fullRelaxationTime_scaledHoleWeight_rough_le h1 hw)
      (jsvStationary_maxWeightMatching_ge_scaledHoleWeight h1 hw) le_rfl
  have hm_pos : 1 ≤ m := one_le_stageWindow (by omega) hε0
  set gN := stageRatioObs lam₁ lam₂
  set gD := @perfectBlockInd n
  set μN := stationaryExp π gN
  set μD := stationaryExp π gD
  have hμD_eq : μD = blockMass π (perfectBlock n) := stationaryExp_perfectBlockInd lam₁ wSc
  have hμD_mem : μD ∈ Set.Icc (1 / 3 : ℝ) 1 := by
    rw [hμD_eq]
    refine ⟨one_third_le_blockMass_perfectBlock_scaledHoleWeight h1 hw, ?_⟩
    rw [blockMass_def]
    exact (sum_le_univ_sum_of_nonneg fun s ↦ hπ_prob.nonneg s).trans_eq hπ_prob.sum_eq_one
  have hμN_eq : μN = r * μD := by
    change stationaryExp (jsvStationary lam₁ wSc) (stageRatioObs lam₁ lam₂) = _
    rw [stationaryExp_stageRatioObs h1 hwSc_pos, hμD_eq]; ring
  have hgN_range : ∀ s, gN s ∈ Set.Icc (0 : ℝ) 1 := stageRatioObs_mem_Icc h1 h2 hle
  have hgD_range : ∀ s, gD s ∈ Set.Icc (0 : ℝ) 1 := perfectBlockInd_mem_Icc
  have hμN_mem : μN ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨stationaryExp_nonneg hπ_prob.nonneg (fun s ↦ (hgN_range s).1),
     stationaryExp_le_one hπ_prob (fun s ↦ (hgN_range s).2)⟩
  have hlinN : |∑ p, (P p).toReal * (stagePostBurnMean gN t_burn m p - r * μD)| ≤ η_burn := by
    rw [← hμN_eq]
    exact stagePostBurnMean_exp_sub_le h1 hwSc_pos x₀ hm_pos htv gN hgN_range
  have hlinD : |∑ p, (P p).toReal * (stagePostBurnMean gD t_burn m p - μD)| ≤ η_burn :=
    stagePostBurnMean_exp_sub_le h1 hwSc_pos x₀ hm_pos htv gD hgD_range
  have hsqN : ∑ p, (P p).toReal * (stagePostBurnMean gN t_burn m p - r * μD) ^ 2 ≤
      5120 * (n : ℝ) ^ 4 / (m : ℝ) + η_burn := by
    rw [← hμN_eq]
    exact stagePostBurnMean_sq_sub_le h1 hwSc_pos x₀ hm_pos htv hrel gN hgN_range hμN_mem
  have hsqD : ∑ p, (P p).toReal * (stagePostBurnMean gD t_burn m p - μD) ^ 2 ≤
      5120 * (n : ℝ) ^ 4 / (m : ℝ) + η_burn :=
    stagePostBurnMean_sq_sub_le h1 hwSc_pos x₀ hm_pos htv hrel gD hgD_range
      ⟨by linarith [hμD_mem.1], hμD_mem.2⟩
  have hm_req : (17179869184 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) / ε ^ 2 ≤ (m : ℝ) :=
    Nat.le_ceil _
  have hm_inv : 5120 * (n : ℝ) ^ 4 / (m : ℝ) ≤ α := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hL_pos : (0 : ℝ) < ((coolingLen n + 1 : ℕ) : ℝ) := by positivity
    rw [show α = ε ^ 2 / (3200000 * ((coolingLen n + 1 : ℕ) : ℝ)) by dsimp only [α]; ring,
      div_le_div_iff₀ hm_pos_r (by positivity)]
    have h1_eq : 5120 * (n : ℝ) ^ 4 * (3200000 * ((coolingLen n + 1 : ℕ) : ℝ)) =
        (16384000000 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) := by ring
    have h2 : (16384000000 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) ≤
        (17179869184 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) := by
      have hn4_nn : 0 ≤ (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hceil_le : (17179869184 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) ≤
        (m : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε0)).mp hm_req
    linarith
  have hq_nn : 0 ≤ ε ^ 2 / ((coolingLen n + 1 : ℕ) : ℝ) := by positivity
  have hεL_lin : 18432 * (2 * α + 2 * η_burn) + 8 * η_burn ≤ εL := by
    rw [show 18432 * (2 * α + 2 * η_burn) + 8 * η_burn =
        (18432 * (2 / 3200000 + 2 / 64000000) + 8 / 64000000 : ℝ) *
          (ε ^ 2 / ((coolingLen n + 1 : ℕ) : ℝ)) by dsimp only [α, η_burn]; ring,
      show εL = (1 / 64 : ℝ) * (ε ^ 2 / ((coolingLen n + 1 : ℕ) : ℝ)) by dsimp only [εL]; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hq_nn
  have hεL_sq : 576 * (2 * α + 2 * η_burn) ≤ εL := by
    rw [show 576 * (2 * α + 2 * η_burn) =
        (576 * (2 / 3200000 + 2 / 64000000) : ℝ) *
          (ε ^ 2 / ((coolingLen n + 1 : ℕ) : ℝ)) by dsimp only [α, η_burn]; ring,
      show εL = (1 / 64 : ℝ) * (ε ^ 2 / ((coolingLen n + 1 : ℕ) : ℝ)) by dsimp only [εL]; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hq_nn
  exact ratio_estimator_moments P (stagePostBurnMean gN t_burn m)
    (stagePostBurnMean gD t_burn m)
    (fun p ↦ stagePostBurnMean_mem_Icc hgN_range t_burn hm_pos p)
    (fun p ↦ stagePostBurnMean_mem_Icc hgD_range t_burn hm_pos p)
    hr hμD_mem hη_pos.le hlinN hlinD (hsqN.trans (add_le_add hm_inv le_rfl))
    (hsqD.trans (add_le_add hm_inv le_rfl)) hεL_lin hεL_sq

/-- Total per-stage Markov steps `stageBurnIn n ε + stageWindow n ε` bounded by
$O(n^5 (\log n)^2 \varepsilon^{-2})$. -/
theorem stageSteps_le {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((stageBurnIn n ε + stageWindow n ε : ℕ) : ℝ) ≤
      10 ^ 13 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 1 / 2 ≤ Real.log (n : ℝ) :=
    (by linarith [half_le_log_two] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hn2)
  have hL1 : ((coolingLen n + 1 : ℕ) : ℝ) ≤ 352 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    push_cast; linarith [coolingLen_le_mul_log_sq hn]
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hL1_n3 : ((coolingLen n + 1 : ℕ) : ℝ) ≤ 352 * (n : ℝ) ^ 3 := by
    have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
        exact hlog_le_n)
    calc ((coolingLen n + 1 : ℕ) : ℝ)
        ≤ 352 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := hL1
      _ ≤ 352 * (n : ℝ) * (n : ℝ) ^ 2 := by gcongr
      _ = 352 * (n : ℝ) ^ 3 := by ring
  set η_burn := ε ^ 2 / (64000000 * ((coolingLen n + 1 : ℕ) : ℝ))
  have hη0 : 0 < η_burn := by positivity
  have hη1 : η_burn ≤ 1 / 2 := by
    dsimp only [η_burn]
    have h1 : (1 : ℝ) ≤ ((coolingLen n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show ε ^ 2 < 1 by nlinarith]
  have hburn_raw := burnInSteps_scaled_le hn hη0 hη1
  have hburn_arg : (n : ℝ) / η_burn =
      (64000000 * (n : ℝ) * ((coolingLen n + 1 : ℕ) : ℝ)) * (1 / ε ^ 2) := by
    dsimp only [η_burn]; field_simp
  have hn_pref_le : 64000000 * (n : ℝ) * ((coolingLen n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 39 := by
    have hconst : (64000000 : ℝ) * 352 ≤ (n : ℝ) ^ 35 := by
      have h35 : (2 : ℝ) ^ 35 ≤ (n : ℝ) ^ 35 := pow_le_pow_left₀ (by norm_num) hn2 35
      linarith [show (64000000 : ℝ) * 352 ≤ (2 : ℝ) ^ 35 by norm_num]
    calc 64000000 * (n : ℝ) * ((coolingLen n + 1 : ℕ) : ℝ)
        ≤ 64000000 * (n : ℝ) * (352 * (n : ℝ) ^ 3) := by gcongr
      _ = (64000000 * 352) * (n : ℝ) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 35 * (n : ℝ) ^ 4 := by gcongr
      _ = (n : ℝ) ^ 39 := by ring
  have hlog_inv_eps : Real.log (1 / ε ^ 2) ≤ 2 / ε ^ 2 := by
    have h1 : Real.log (1 / ε) ≤ 1 / ε :=
      (Real.log_le_sub_one_of_pos (one_div_pos.mpr hε0)).trans (by linarith)
    have h2 : 1 / ε ≤ 1 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith
    calc Real.log (1 / ε ^ 2) = Real.log ((1 / ε) ^ 2) := by congr 1; ring
      _ = 2 * Real.log (1 / ε) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (1 / ε ^ 2) := by linarith
      _ = 2 / ε ^ 2 := by ring
  have hlog_burn : Real.log ((n : ℝ) / η_burn) ≤ 86 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by
    rw [hburn_arg, Real.log_mul (by positivity) (by positivity)]
    have hlog_pref : Real.log (64000000 * (n : ℝ) * ((coolingLen n + 1 : ℕ) : ℝ)) ≤
        39 * Real.log (n : ℝ) := by
      calc Real.log (64000000 * (n : ℝ) * ((coolingLen n + 1 : ℕ) : ℝ))
          ≤ Real.log ((n : ℝ) ^ 39) := Real.log_le_log (by positivity) hn_pref_le
        _ = 39 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hinv_ge1 : (1 : ℝ) ≤ 1 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε0)).mpr (by nlinarith)
    have h2_le_log : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
    have h4_le_log2 : (1 : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hterm1 : 39 * Real.log (n : ℝ) ≤
        39 * Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) * (1 / ε ^ 2) := by
      have hstep : 39 * Real.log (n : ℝ) ≤
          39 * Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) := by nlinarith
      exact hstep.trans (le_mul_of_one_le_right (by positivity) hinv_ge1)
    have hterm2 : 2 / ε ^ 2 ≤ 2 * (4 * (Real.log (n : ℝ)) ^ 2) / ε ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hε0).le
      linarith
    calc Real.log (64000000 * (n : ℝ) * ((coolingLen n + 1 : ℕ) : ℝ)) + Real.log (1 / ε ^ 2)
        ≤ 39 * Real.log (n : ℝ) + 2 / ε ^ 2 := add_le_add hlog_pref hlog_inv_eps
      _ ≤ 39 * Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) * (1 / ε ^ 2) +
            2 * (4 * (Real.log (n : ℝ)) ^ 2) / ε ^ 2 := add_le_add hterm1 hterm2
      _ = 86 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by ring
  have hburn : (stageBurnIn n ε : ℝ) ≤ 704512 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by
    calc (stageBurnIn n ε : ℝ)
        ≤ 8192 * (n : ℝ) ^ 5 * Real.log ((n : ℝ) / η_burn) := hburn_raw
      _ ≤ 8192 * (n : ℝ) ^ 5 * (86 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2) := by
          exact mul_le_mul_of_nonneg_left hlog_burn (by positivity)
      _ = 704512 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by ring
  have hwin : (stageWindow n ε : ℝ) ≤
      7000000000000 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by
    rw [stageWindow_def]
    have hceil : (⌈(17179869184 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) /
        ε ^ 2⌉₊ : ℝ) ≤
        (17179869184 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) / ε ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : (1 : ℝ) ≤ 4 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by
      have hsq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hden : ε ^ 2 ≤ 1 := by nlinarith
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by linarith)
      nlinarith
    have hmain : (17179869184 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) / ε ^ 2 ≤
        6050000000000 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by
      have hmul : (17179869184 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) ≤
          (17179869184 : ℝ) * (n : ℝ) ^ 4 * (352 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
        gcongr
      have hc : (17179869184 : ℝ) * 352 ≤ 6050000000000 := by norm_num
      have hpos : 0 ≤ (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 := by positivity
      calc (17179869184 : ℝ) * (n : ℝ) ^ 4 * ((coolingLen n + 1 : ℕ) : ℝ) / ε ^ 2
          ≤ ((17179869184 : ℝ) * 352) * ((n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2) / ε ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hε0).le
            nlinarith
        _ ≤ 6050000000000 * ((n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2) / ε ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hε0).le
            exact mul_le_mul_of_nonneg_right hc hpos
        _ = 6050000000000 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by ring
    have hsum_bd : 6050000000000 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 +
        4 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 ≤
        7000000000000 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by
      have hpos : 0 ≤ (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by positivity
      have hrew : 6050000000000 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 +
          4 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 =
          (6050000000000 + 4) * ((n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2) := by ring
      have hrew2 : 7000000000000 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 =
          7000000000000 * ((n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2) := by ring
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_right (by norm_num) hpos
    exact hceil.trans ((add_le_add hmain h1_le).trans hsum_bd)
  rw [Nat.cast_add]
  have hconst : (704512 : ℝ) + 7000000000000 ≤ 10 ^ 13 := by norm_num
  have hpos : 0 ≤ (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by positivity
  have hadd_eq : 704512 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 +
      7000000000000 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 =
      ((704512 : ℝ) + 7000000000000) * ((n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2) := by ring
  calc (stageBurnIn n ε : ℝ) + (stageWindow n ε : ℝ)
      ≤ ((704512 : ℝ) + 7000000000000) *
          ((n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2) :=
        (add_le_add hburn hwin).trans_eq hadd_eq
    _ ≤ 10 ^ 13 * ((n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2) :=
        mul_le_mul_of_nonneg_right hconst hpos
    _ = 10 ^ 13 * (n : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 2 / ε ^ 2 := by ring

end SingleStage

end Papers.arxiv_2608_26599
