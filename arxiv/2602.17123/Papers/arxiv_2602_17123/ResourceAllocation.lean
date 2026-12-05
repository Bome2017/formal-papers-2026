module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sun Mao, Lei Liu, Kun Yang, F. Richard Yu, Duist Niyato, and Chau Yuen,
   "Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality",
   arXiv:2602.17123 (v1), https://arxiv.org/abs/2602.17123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_17123.Defs
public import Papers.arxiv_2602_17123.PowerControl

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local CPU-Cycle Frequency Optimization and Base Station Computation Resource Allocation

Closed-form optimal local CPU-cycle frequency solution (Theorem 3, eq. (21)), Karush-Kuhn-Tucker
optimality conditions for the base station edge computation allocation subproblem (eqs. (24)–(28),
Theorems 4, 5, and 6), global optimality sufficiency and necessity of KKT points, uniqueness of the
optimal allocation, and constructive existence of optimal KKT schedules via the Intermediate Value
Theorem for STAR-RIS-enhanced Metaverse AR systems (`arXiv:2602.17123v1`).

## Main declarations

- **Local CPU frequency optimization (Theorem 3)**: `optimalLocalFreq_pos`,
  `optimalLocalFreq_le_userMaxFreq`, `localFreq_energy_le_iff`, `optimalLocalFreq_feasible`,
  `le_optimalLocalFreq_of_feasible`, `optimalLocalFreq_minimizes_userLatency`,
  `optimalLocalFreq_minimizes_maxLatency`, `optimalLocalFreq_unique_of_bottleneck`.
- **BS computation resource allocation (Theorems 4–6 & KKT optimality)**:
  `bsKktPoint_multipliers_pos`, `bsKktPoint_sum_eq_bsMaxFreq`, `bsKktPoint_latency_eq`,
  `bsKktPoint_equal_latency`, `bsKktPoint_freq_eq`, `IsBsKktPoint.isOptimalBsStep`,
  `exists_isBsKktPoint`, `exists_isOptimalBsStep`, `isOptimalBsStep_eq_of_isBsKktPoint`,
  `isOptimalBsStep_unique`, `IsOptimalBsStep.exists_isBsKktPoint`,
  `isOptimalBsStep_sum_eq_bsMaxFreq`, `isOptimalBsStep_latency_eq`,
  `isOptimalBsStep_equal_latency`, `isOptimalBsStep_freq_eq`.

## Source correspondence

Corresponds to Section III-C and Section III-D of Sun Mao et al.,
*Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality*,
`arXiv:2602.17123v1`:
- Section III-C: Subproblem (20) and Theorem 3 (eqs. (20)–(23)).
- Section III-D: Subproblem (24), Lagrangian (25), KKT conditions (26), KKT necessity and
  uniqueness (`isOptimalBsStep_eq_of_isBsKktPoint`, `isOptimalBsStep_unique`,
  `IsOptimalBsStep.exists_isBsKktPoint`), and Theorems 4, 5, and 6 (eqs. (24), (27), (28):
  `isOptimalBsStep_sum_eq_bsMaxFreq`, `isOptimalBsStep_latency_eq`,
  `isOptimalBsStep_equal_latency`, `isOptimalBsStep_freq_eq`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_17123

/-! ### 1. Local CPU-Cycle Frequency Optimization (Section III-C, Theorem 3) -/

section LocalCpuOptimization

variable {K N : ℕ} (net : StarRisNetwork K N)

/-- Strict positivity of the closed-form local CPU frequency `optimalLocalFreq net p cfg y k`
whenever remaining energy budget `E_{k,max} - E_{c,k}` is strictly positive. -/
theorem optimalLocalFreq_pos (p : Fin K → ℝ) (cfg : StarRisConfig N) (y : Fin K → ℝ) (k : Fin K)
    (hE : net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k <
      net.userMaxEnergy k) :
    0 < optimalLocalFreq net p cfg y k := by
  rw [optimalLocalFreq_def]
  refine lt_min ?_ (net.userMaxFreq_pos k)
  exact Real.sqrt_pos.mpr
    (div_pos (sub_pos.mpr hE) (mul_pos net.switchedCap_pos (net.workload_pos k)))

/-- Upper bound `optimalLocalFreq net p cfg y k ≤ net.userMaxFreq k`. -/
theorem optimalLocalFreq_le_userMaxFreq (p : Fin K → ℝ) (cfg : StarRisConfig N)
    (y : Fin K → ℝ) (k : Fin K) :
    optimalLocalFreq net p cfg y k ≤ net.userMaxFreq k := by
  rw [optimalLocalFreq_def]
  exact min_le_right _ _

/-- Equivalence between the local computation energy budget inequality and the upper bound on `f`
for nonnegative frequency `f ≥ 0` when `ec ≤ net.userMaxEnergy k`. -/
theorem localFreq_energy_le_iff {k : Fin K} {ec f : ℝ} (hf : 0 ≤ f)
    (hEc : ec ≤ net.userMaxEnergy k) :
    net.switchedCap * net.workload k * f ^ 2 + ec ≤ net.userMaxEnergy k ↔
      f ≤ Real.sqrt ((net.userMaxEnergy k - ec) / (net.switchedCap * net.workload k)) := by
  have hw : 0 < net.switchedCap * net.workload k :=
    mul_pos net.switchedCap_pos (net.workload_pos k)
  have hrhs : 0 ≤ (net.userMaxEnergy k - ec) / (net.switchedCap * net.workload k) :=
    div_nonneg (sub_nonneg.mpr hEc) hw.le
  constructor
  · intro h
    have hsq : f ^ 2 ≤ (net.userMaxEnergy k - ec) / (net.switchedCap * net.workload k) :=
      (le_div_iff₀ hw).mpr (by linarith)
    rw [← Real.sqrt_sq hf]
    exact Real.sqrt_le_sqrt hsq
  · intro h
    have hsq : f ^ 2 ≤ (net.userMaxEnergy k - ec) / (net.switchedCap * net.workload k) := by
      rw [← Real.sqrt_sq hf] at h
      exact (Real.sqrt_le_sqrt_iff hrhs).mp h
    have hmul : net.switchedCap * net.workload k * f ^ 2 ≤ net.userMaxEnergy k - ec := by
      rw [mul_comm]
      exact (le_div_iff₀ hw).mp hsq
    linarith

/-- Feasibility of the closed-form local CPU frequency `optimalLocalFreq net p cfg y` for
`IsLocalFreqSubproblemFeasible` whenever every user has strictly positive residual energy
`E_{c,k} < E_{k,max}`. -/
theorem optimalLocalFreq_feasible (p : Fin K → ℝ) (cfg : StarRisConfig N) (y : Fin K → ℝ)
    (hE : ∀ k, net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k <
      net.userMaxEnergy k) :
    IsLocalFreqSubproblemFeasible net p cfg y (optimalLocalFreq net p cfg y) := by
  rw [isLocalFreqSubproblemFeasible_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ⟨optimalLocalFreq_pos net p cfg y k (hE k),
    optimalLocalFreq_le_userMaxFreq net p cfg y k⟩⟩
  have hpos := (optimalLocalFreq_pos net p cfg y k (hE k)).le
  refine (localFreq_energy_le_iff net hpos (hE k).le).mpr ?_
  rw [optimalLocalFreq_def]
  exact min_le_left _ _

/-- Pointwise upper bound on feasible local frequencies: any schedule `fL` satisfying
`IsLocalFreqSubproblemFeasible net p cfg y fL` satisfies `fL k ≤ optimalLocalFreq net p cfg y k`
for all `k`. -/
theorem le_optimalLocalFreq_of_feasible (p : Fin K → ℝ) (cfg : StarRisConfig N) (y : Fin K → ℝ)
    {fL : Fin K → ℝ} (hfeas : IsLocalFreqSubproblemFeasible net p cfg y fL) (k : Fin K) :
    fL k ≤ optimalLocalFreq net p cfg y k := by
  rw [isLocalFreqSubproblemFeasible_def] at hfeas
  rcases hfeas with ⟨hEng, hBnd⟩
  have hpos : 0 < fL k := (hBnd k).1
  have hw_nn : 0 ≤ net.switchedCap * net.workload k * fL k ^ 2 :=
    mul_nonneg (mul_nonneg net.switchedCap_pos.le (net.workload_pos k).le) (sq_nonneg _)
  have hEc_le : net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k ≤
      net.userMaxEnergy k := by
    linarith [hEng k]
  have hsqrt :
      fL k ≤ Real.sqrt ((net.userMaxEnergy k -
        net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k) /
        (net.switchedCap * net.workload k)) :=
    (localFreq_energy_le_iff net hpos.le hEc_le).mp (hEng k)
  rw [optimalLocalFreq_def]
  exact le_min hsqrt (hBnd k).2

/-- Per-user service latency minimization: for every user `k` and fixed communication and edge
delays `(tC k, tS k)`, `optimalLocalFreq` minimizes `w_k / f_{l,k} + tC k + tS k` over all
schedules satisfying `IsLocalFreqSubproblemFeasible`. -/
theorem optimalLocalFreq_minimizes_userLatency (p : Fin K → ℝ) (cfg : StarRisConfig N)
    (y : Fin K → ℝ) {fL : Fin K → ℝ} (hfeas : IsLocalFreqSubproblemFeasible net p cfg y fL)
    (tC tS : Fin K → ℝ) (k : Fin K) :
    localLatency net (optimalLocalFreq net p cfg y) k + tC k + tS k ≤
      localLatency net fL k + tC k + tS k := by
  have hfL_pos : 0 < fL k := by
    rw [isLocalFreqSubproblemFeasible_def] at hfeas
    exact (hfeas.2 k).1
  have hle : fL k ≤ optimalLocalFreq net p cfg y k :=
    le_optimalLocalFreq_of_feasible net p cfg y hfeas k
  have hloc : localLatency net (optimalLocalFreq net p cfg y) k ≤ localLatency net fL k := by
    rw [localLatency_def, localLatency_def]
    exact div_le_div_of_nonneg_left (net.workload_pos k).le hfL_pos hle
  linarith

/-- Global minimax optimality for local CPU frequency allocation: for nonempty user set
`[NeZero K]`, `optimalLocalFreq net p cfg y` achieves the minimum worst-case service latency among
all schedules satisfying `IsLocalFreqSubproblemFeasible`. -/
theorem optimalLocalFreq_minimizes_maxLatency [NeZero K] (p : Fin K → ℝ) (cfg : StarRisConfig N)
    (y : Fin K → ℝ) {fL : Fin K → ℝ} (hfeas : IsLocalFreqSubproblemFeasible net p cfg y fL)
    (tC tS : Fin K → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ localLatency net (optimalLocalFreq net p cfg y) k + tC k + tS k) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ localLatency net fL k + tC k + tS k) := by
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  exact (optimalLocalFreq_minimizes_userLatency net p cfg y hfeas tC tS k).trans
    (Finset.le_sup' (fun j ↦ localLatency net fL j + tC j + tS j) (Finset.mem_univ k))

/-- Uniqueness at any bottleneck user: for any feasible schedule `fL`, if user `k` attains latency
no greater than that of `optimalLocalFreq`, then `fL k = optimalLocalFreq net p cfg y k`. In
particular, for `K = 1` any minimax-optimal schedule equals `optimalLocalFreq`. -/
theorem optimalLocalFreq_unique_of_bottleneck (p : Fin K → ℝ) (cfg : StarRisConfig N)
    (y : Fin K → ℝ) {fL : Fin K → ℝ} (hfeas : IsLocalFreqSubproblemFeasible net p cfg y fL)
    (tC tS : Fin K → ℝ) (k : Fin K)
    (hopt : localLatency net fL k + tC k + tS k ≤
      localLatency net (optimalLocalFreq net p cfg y) k + tC k + tS k) :
    fL k = optimalLocalFreq net p cfg y k := by
  have hfL_pos : 0 < fL k := by
    rw [isLocalFreqSubproblemFeasible_def] at hfeas
    exact (hfeas.2 k).1
  have hle : fL k ≤ optimalLocalFreq net p cfg y k :=
    le_optimalLocalFreq_of_feasible net p cfg y hfeas k
  have hopt_pos : 0 < optimalLocalFreq net p cfg y k := hfL_pos.trans_le hle
  have hloc : localLatency net fL k ≤ localLatency net (optimalLocalFreq net p cfg y) k := by
    linarith
  rw [localLatency_def, localLatency_def, div_le_div_iff₀ hfL_pos hopt_pos] at hloc
  have hge : optimalLocalFreq net p cfg y k ≤ fL k := by
    nlinarith [net.workload_pos k]
  exact le_antisymm hle hge

end LocalCpuOptimization

/-! ### 2. BS Edge Computation Resource Allocation & KKT Analysis (Section III-D, Theorems 4–6) -/

section BsComputationAllocation

variable {K N : ℕ} (net : StarRisNetwork K N)

/-- Strict positivity of all KKT Lagrange multipliers `(a_{1,k}^*, a_2^*)` at any KKT point
`IsBsKktPoint net tL tC fS t a1 a2` when `[NeZero K]`. -/
theorem bsKktPoint_multipliers_pos [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    {a1 : Fin K → ℝ} {a2 : ℝ} (hkkt : IsBsKktPoint net tL tC fS t a1 a2) :
    (∀ k, 0 < a1 k) ∧ 0 < a2 := by
  rw [isBsKktPoint_def, isBsSubproblemFeasible_def] at hkkt
  rcases hkkt with ⟨⟨_, _, hfS_pos⟩, hstat_f, hstat_t, _, _, ha1_nn, ha2_nn⟩
  have ha1_pos : ∀ k, 0 < a1 k := by
    intro m
    by_contra hm_not
    have hm_zero : a1 m = 0 := le_antisymm (not_lt.mp hm_not) (ha1_nn m)
    have ha2_zero : a2 = 0 := by
      have hm := hstat_f m
      rw [hm_zero, neg_zero, zero_mul, zero_add] at hm
      exact hm
    have hall_zero : ∀ k, a1 k = 0 := by
      intro k
      have hk := hstat_f k
      rw [ha2_zero, add_zero] at hk
      have hcoeff_pos :
          0 < net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k ^ 2 :=
        div_pos
          (mul_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos k)))
            (net.cyclesPerBit_pos k))
          (sq_pos_of_pos (hfS_pos k))
      have hmul0 :
          a1 k * (net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k ^ 2) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul0).resolve_right hcoeff_pos.ne'
    have hsum0 : ∑ k : Fin K, a1 k = 0 := Finset.sum_eq_zero fun k _ ↦ hall_zero k
    linarith
  have ha2_pos : 0 < a2 := by
    have h0 := hstat_f (0 : Fin K)
    have ha2_eq :
        a2 = a1 (0 : Fin K) *
          (net.pixelBits * net.modelSize (0 : Fin K) ^ 2 * net.cyclesPerBit (0 : Fin K) /
            fS (0 : Fin K) ^ 2) := by
      linarith
    rw [ha2_eq]
    exact mul_pos (ha1_pos 0)
      (div_pos
        (mul_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos 0)))
          (net.cyclesPerBit_pos 0))
        (sq_pos_of_pos (hfS_pos 0)))
  exact ⟨ha1_pos, ha2_pos⟩

/-- **Theorem 4** (Section III-D, problem (24)): Full utilization of base-station edge computing
capacity at any KKT point `IsBsKktPoint net tL tC fS t a1 a2`: `∑ k, fS k = net.bsMaxFreq`. -/
theorem bsKktPoint_sum_eq_bsMaxFreq [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    {a1 : Fin K → ℝ} {a2 : ℝ} (hkkt : IsBsKktPoint net tL tC fS t a1 a2) :
    ∑ k : Fin K, fS k = net.bsMaxFreq := by
  have ha2_pos : 0 < a2 := (bsKktPoint_multipliers_pos net hkkt).2
  rw [isBsKktPoint_def] at hkkt
  have hcs := hkkt.2.2.2.2.1
  have hsub : ∑ k : Fin K, fS k - net.bsMaxFreq = 0 :=
    (mul_eq_zero.mp hcs).resolve_left ha2_pos.ne'
  linarith

/-- **Theorem 5** (Section III-D, eq. (27)): Every AR user's service latency equals the optimal
epigraph latency `t` at any KKT point `IsBsKktPoint net tL tC fS t a1 a2`. -/
theorem bsKktPoint_latency_eq [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    {a1 : Fin K → ℝ} {a2 : ℝ} (hkkt : IsBsKktPoint net tL tC fS t a1 a2) (k : Fin K) :
    tL k + tC k + edgeLatency net fS k = t := by
  have ha1_pos : 0 < a1 k := (bsKktPoint_multipliers_pos net hkkt).1 k
  rw [isBsKktPoint_def] at hkkt
  have hcs := hkkt.2.2.2.1 k
  have hsub :
      tL k + tC k + net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k - t = 0 :=
    (mul_eq_zero.mp hcs).resolve_left ha1_pos.ne'
  rw [edgeLatency_def]
  linarith

/-- **Theorem 5** (Section III-D, eq. (27)): Service latency fairness across all AR users at any
KKT point `IsBsKktPoint net tL tC fS t a1 a2`:
`tL k + tC k + edgeLatency net fS k = tL m + tC m + edgeLatency net fS m`. -/
theorem bsKktPoint_equal_latency [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    {a1 : Fin K → ℝ} {a2 : ℝ} (hkkt : IsBsKktPoint net tL tC fS t a1 a2) (k m : Fin K) :
    tL k + tC k + edgeLatency net fS k = tL m + tC m + edgeLatency net fS m := by
  rw [bsKktPoint_latency_eq net hkkt k, bsKktPoint_latency_eq net hkkt m]

/-- **Theorem 6** (Section III-D, eq. (28)): Closed-form KKT structure of base-station computation
allocation at any KKT point `IsBsKktPoint net tL tC fS t a1 a2`:
`fS k = d_k √(a_{1,k} β c_k / a_2)` for all `k`. -/
theorem bsKktPoint_freq_eq [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    {a1 : Fin K → ℝ} {a2 : ℝ} (hkkt : IsBsKktPoint net tL tC fS t a1 a2) (k : Fin K) :
    fS k = net.modelSize k * Real.sqrt (a1 k * net.pixelBits * net.cyclesPerBit k / a2) := by
  have ha2_pos : 0 < a2 := (bsKktPoint_multipliers_pos net hkkt).2
  rw [isBsKktPoint_def, isBsSubproblemFeasible_def] at hkkt
  rcases hkkt with ⟨⟨_, _, hfS_pos⟩, hstat_f, _⟩
  have hfk_pos : 0 < fS k := hfS_pos k
  have hk_eq := hstat_f k
  have hsq : fS k ^ 2 = net.modelSize k ^ 2 * (a1 k * net.pixelBits * net.cyclesPerBit k / a2) := by
    have hf0 : fS k ≠ 0 := hfk_pos.ne'
    have ha2_ne : a2 ≠ 0 := ha2_pos.ne'
    have hk_eq' :
        a2 * fS k ^ 2 = a1 k * net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k := by
      field_simp at hk_eq
      linarith
    field_simp
    linarith
  have hmul_sq :
      (net.modelSize k * Real.sqrt (a1 k * net.pixelBits * net.cyclesPerBit k / a2)) ^ 2 =
        fS k ^ 2 := by
    have hnn : 0 ≤ a1 k * net.pixelBits * net.cyclesPerBit k / a2 := by
      have harg_eq :
          a1 k * net.pixelBits * net.cyclesPerBit k / a2 =
            fS k ^ 2 / net.modelSize k ^ 2 := by
        rw [hsq]
        have hd0 : net.modelSize k ≠ 0 := (net.modelSize_pos k).ne'
        field_simp
      rw [harg_eq]
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [mul_pow, Real.sq_sqrt hnn, hsq]
  have hrhs_nn : 0 ≤ net.modelSize k * Real.sqrt (a1 k * net.pixelBits * net.cyclesPerBit k / a2) :=
    mul_nonneg (net.modelSize_pos k).le (Real.sqrt_nonneg _)
  exact (sq_eq_sq₀ hfk_pos.le hrhs_nn).mp hmul_sq.symm

/-- Global optimality sufficiency of KKT points: any primal-dual tuple satisfying `IsBsKktPoint`
yields a globally optimal schedule `IsOptimalBsStep net tL tC fS t`. -/
theorem IsBsKktPoint.isOptimalBsStep [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    {a1 : Fin K → ℝ} {a2 : ℝ} (hkkt : IsBsKktPoint net tL tC fS t a1 a2) :
    IsOptimalBsStep net tL tC fS t := by
  have hsum_F := bsKktPoint_sum_eq_bsMaxFreq net hkkt
  have hlat_eq := fun k ↦ bsKktPoint_latency_eq net hkkt k
  rw [isBsKktPoint_def, isBsSubproblemFeasible_def] at hkkt
  rcases hkkt with ⟨⟨ht, hsum, hfS_pos⟩, hstat_f, hstat_t, _, _, ha1_nn, ha2_nn⟩
  rw [isOptimalBsStep_def]
  refine ⟨⟨ht, hsum, hfS_pos⟩, fun fS' t' hfeas' ↦ ?_⟩
  rw [isBsSubproblemFeasible_def] at hfeas'
  rcases hfeas' with ⟨ht', hsum', hfS'_pos⟩
  have hterm :
      ∀ k : Fin K,
        a2 * (fS k - fS' k) ≤ a1 k * (edgeLatency net fS' k - edgeLatency net fS k) := by
    intro k
    have hfk : 0 < fS k := hfS_pos k
    have hfk' : 0 < fS' k := hfS'_pos k
    have ha2_eq :
        a2 = a1 k * (net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k ^ 2) := by
      linarith [hstat_f k]
    rw [edgeLatency_def, edgeLatency_def, ha2_eq]
    have hdiff :
        a1 k * (net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS' k -
          net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k) -
        a1 k * (net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k ^ 2) *
          (fS k - fS' k) =
        a1 k * net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k *
          (fS' k - fS k) ^ 2 / (fS' k * fS k ^ 2) := by
      have h0 : fS k ≠ 0 := hfk.ne'
      have h0' : fS' k ≠ 0 := hfk'.ne'
      field_simp
      ring
    have hnn :
        0 ≤ a1 k * net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k *
          (fS' k - fS k) ^ 2 / (fS' k * fS k ^ 2) :=
      div_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (ha1_nn k) net.pixelBits_pos.le) (sq_nonneg _))
            (net.cyclesPerBit_pos k).le)
          (sq_nonneg _))
        (mul_pos hfk' (sq_pos_of_pos hfk)).le
    rw [← hdiff] at hnn
    linarith
  have hsum_terms :
      a2 * (∑ k : Fin K, fS k - ∑ k : Fin K, fS' k) ≤
        ∑ k : Fin K, a1 k * (edgeLatency net fS' k - edgeLatency net fS k) := by
    calc
      a2 * (∑ k : Fin K, fS k - ∑ k : Fin K, fS' k)
        = ∑ k : Fin K, a2 * (fS k - fS' k) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ k : Fin K, a1 k * (edgeLatency net fS' k - edgeLatency net fS k) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
  have hlat_ineq :
      ∀ k : Fin K, edgeLatency net fS' k - edgeLatency net fS k ≤ t' - t := by
    intro k
    have hk1 := hlat_eq k
    have hk2 := ht' k
    linarith
  have hsum_lat :
      ∑ k : Fin K, a1 k * (edgeLatency net fS' k - edgeLatency net fS k) ≤
        ∑ k : Fin K, a1 k * (t' - t) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlat_ineq k) (ha1_nn k)
  have hsum_a1 : ∑ k : Fin K, a1 k = 1 := by linarith
  have hrhs_eq : ∑ k : Fin K, a1 k * (t' - t) = t' - t := by
    rw [← Finset.sum_mul, hsum_a1, one_mul]
  have hF_nonneg : 0 ≤ a2 * (∑ k : Fin K, fS k - ∑ k : Fin K, fS' k) :=
    mul_nonneg ha2_nn (by linarith)
  linarith

/-- Constructive existence of a KKT solution for base-station computation allocation: for
`[NeZero K]` and any local and communication latency vectors `(tL, tC)`, there exists a
primal-dual tuple `(fS, t, a1, a2)` satisfying `IsBsKktPoint net tL tC fS t a1 a2`, obtained by
solving `∑_k (β d_k^2 c_k) / (t - tL_k - tC_k) = F` via the Intermediate Value Theorem. -/
theorem exists_isBsKktPoint [NeZero K] (tL tC : Fin K → ℝ) :
    ∃ fS : Fin K → ℝ, ∃ t : ℝ, ∃ a1 : Fin K → ℝ, ∃ a2 : ℝ,
      IsBsKktPoint net tL tC fS t a1 a2 := by
  let u : Fin K → ℝ := fun k ↦ tL k + tC k
  let w : Fin K → ℝ := fun k ↦ net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k
  have hw_pos : ∀ k, 0 < w k := fun k ↦
    mul_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos k)))
      (net.cyclesPerBit_pos k)
  let U : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  have hu_le : ∀ k, u k ≤ U := fun k ↦ Finset.le_sup' u (Finset.mem_univ k)
  let W : ℝ := ∑ k : Fin K, w k
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ hw_pos k) Finset.univ_nonempty
  let F : ℝ := net.bsMaxFreq
  have hF_pos : 0 < F := net.bsMaxFreq_pos
  obtain ⟨kMax, _, hkMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  set δ₁ : ℝ := min (w kMax / (F + 1)) (W / F)
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (div_pos (hw_pos kMax) (by linarith)) (div_pos hW_pos hF_pos)
  set t₁ : ℝ := U + δ₁
  set t₂ : ℝ := U + W / F + 1
  have ht1_eq : t₁ = U + δ₁ := rfl
  have ht2_eq : t₂ = U + W / F + 1 := rfl
  have ht₁₂ : t₁ ≤ t₂ := by
    have hle : δ₁ ≤ W / F := min_le_right _ _
    linarith
  set g : ℝ → ℝ := fun t ↦ ∑ k : Fin K, w k / (t - u k)
  have hg_cont : ContinuousOn g (Set.Icc t₁ t₂) := by
    have hsum : ContinuousOn (fun t ↦ ∑ k ∈ (Finset.univ : Finset (Fin K)), w k / (t - u k))
        (Set.Icc t₁ t₂) := by
      refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun k s hk ih ↦ ?_
      simp_rw [Finset.sum_insert hk]
      refine ContinuousOn.add ?_ ih
      refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
        fun t ht ↦ ?_
      have h1 : t₁ ≤ t := ht.1
      exact (sub_pos.mpr ((hu_le k).trans_lt (by linarith))).ne'
    exact hsum
  have hg_hi : F ≤ g t₁ := by
    have hsub_pos : ∀ k : Fin K, 0 < t₁ - u k := fun k ↦ by linarith [hu_le k]
    have hterm_max : F + 1 ≤ w kMax / (t₁ - u kMax) := by
      have hsub_max : t₁ - u kMax = δ₁ := by
        calc
          t₁ - u kMax = (u kMax + δ₁) - u kMax := by rw [ht1_eq, ← hkMax]
          _ = δ₁ := by ring
      have hle_delta : δ₁ ≤ w kMax / (F + 1) := min_le_left _ _
      rw [hsub_max, le_div_iff₀ hδ₁_pos]
      have hmul := (le_div_iff₀ (show (0 : ℝ) < F + 1 by linarith)).mp hle_delta
      linarith
    have hle_sum : w kMax / (t₁ - u kMax) ≤ g t₁ :=
      Finset.single_le_sum (fun k _ ↦ div_nonneg (hw_pos k).le (hsub_pos k).le)
        (Finset.mem_univ kMax)
    linarith
  have hg_lo : g t₂ ≤ F := by
    have hterm_le : ∀ k : Fin K, w k / (t₂ - u k) ≤ w k / (W / F) := by
      intro k
      have hsub_ge : W / F ≤ t₂ - u k := by linarith [hu_le k]
      exact div_le_div_of_nonneg_left (hw_pos k).le (div_pos hW_pos hF_pos) hsub_ge
    calc
      g t₂ = ∑ k : Fin K, w k / (t₂ - u k) := rfl
      _ ≤ ∑ k : Fin K, w k / (W / F) := Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = W / (W / F) := by rw [← Finset.sum_div]
      _ = F := div_div_cancel₀ hW_pos.ne'
  obtain ⟨tStar, htStar_mem, htStar_eq⟩ :=
    intermediate_value_Icc' ht₁₂ hg_cont ⟨hg_lo, hg_hi⟩
  have hsub_pos : ∀ k, 0 < tStar - u k := by
    intro k
    have h1 : t₁ ≤ tStar := htStar_mem.1
    linarith [hu_le k]
  let fS : Fin K → ℝ := fun k ↦ w k / (tStar - u k)
  have hfS_pos : ∀ k, 0 < fS k := fun k ↦ div_pos (hw_pos k) (hsub_pos k)
  have hfS_sum : ∑ k : Fin K, fS k = net.bsMaxFreq := htStar_eq
  let S : ℝ := ∑ k : Fin K, fS k ^ 2 / w k
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ div_pos (sq_pos_of_pos (hfS_pos k)) (hw_pos k))
      Finset.univ_nonempty
  let a1 : Fin K → ℝ := fun k ↦ (fS k ^ 2 / w k) / S
  let a2 : ℝ := 1 / S
  refine ⟨fS, tStar, a1, a2, ?_⟩
  rw [isBsKktPoint_def, isBsSubproblemFeasible_def]
  have hlat : ∀ k, tL k + tC k + net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k =
      tStar := by
    intro k
    change u k + w k / (w k / (tStar - u k)) = tStar
    rw [div_div_cancel₀ (hw_pos k).ne']
    ring
  refine ⟨⟨fun k ↦ ?_, hfS_sum.le, hfS_pos⟩, fun k ↦ ?_, ?_, fun k ↦ ?_, ?_, fun k ↦ ?_,
      (div_pos one_pos hS_pos).le⟩
  · rw [edgeLatency_def, hlat k]
  · change -((fS k ^ 2 / w k) / S) * (w k / fS k ^ 2) + 1 / S = 0
    have hw0 : w k ≠ 0 := (hw_pos k).ne'
    have hf0 : fS k ≠ 0 := (hfS_pos k).ne'
    have hS0 : S ≠ 0 := hS_pos.ne'
    field_simp
    ring
  · have hsum_a1 : ∑ k : Fin K, a1 k = 1 := by
      change ∑ k : Fin K, (fS k ^ 2 / w k) / S = 1
      rw [← Finset.sum_div]
      exact div_self hS_pos.ne'
    linarith
  · rw [hlat k, sub_self, mul_zero]
  · rw [hfS_sum, sub_self, mul_zero]
  · exact div_nonneg (div_nonneg (sq_nonneg _) (hw_pos k).le) hS_pos.le

/-- Existence of a globally optimal base-station computation allocation: for any nonempty user set
`[NeZero K]` and any local and communication latency vectors `(tL, tC)`, there exists `(fS, t)`
satisfying `IsOptimalBsStep net tL tC fS t`. -/
theorem exists_isOptimalBsStep [NeZero K] (tL tC : Fin K → ℝ) :
    ∃ fS : Fin K → ℝ, ∃ t : ℝ, IsOptimalBsStep net tL tC fS t := by
  obtain ⟨fS, t, _, _, hkkt⟩ := exists_isBsKktPoint net tL tC
  exact ⟨fS, t, hkkt.isOptimalBsStep⟩

/-- Uniqueness of the globally optimal BS computation allocation relative to any KKT point: if
`IsBsKktPoint net tL tC fS t a1 a2` and `IsOptimalBsStep net tL tC fS' t'`, then `fS' = fS`
and `t' = t`. -/
theorem isOptimalBsStep_eq_of_isBsKktPoint [NeZero K] {tL tC fS fS' : Fin K → ℝ} {t t' : ℝ}
    {a1 : Fin K → ℝ} {a2 : ℝ}
    (hkkt : IsBsKktPoint net tL tC fS t a1 a2)
    (hopt : IsOptimalBsStep net tL tC fS' t') :
    fS' = fS ∧ t' = t := by
  have hopt_kkt : IsOptimalBsStep net tL tC fS t := hkkt.isOptimalBsStep
  have hpos_mult := bsKktPoint_multipliers_pos net hkkt
  have ha1_pos : ∀ k, 0 < a1 k := hpos_mult.1
  have hsum_F := bsKktPoint_sum_eq_bsMaxFreq net hkkt
  have hlat_eq := fun k ↦ bsKktPoint_latency_eq net hkkt k
  rw [isOptimalBsStep_def] at hopt hopt_kkt
  rcases hopt with ⟨hfeas', hmin'⟩
  rcases hopt_kkt with ⟨hfeas, hmin⟩
  have ht_eq : t' = t := le_antisymm (hmin' fS t hfeas) (hmin fS' t' hfeas')
  rw [isBsKktPoint_def, isBsSubproblemFeasible_def] at hkkt
  rcases hkkt with ⟨⟨_, _, hfS_pos⟩, hstat_f, _, _, _, ha1_nn, ha2_nn⟩
  rw [isBsSubproblemFeasible_def] at hfeas'
  rcases hfeas' with ⟨ht', hsum', hfS'_pos⟩
  let err : Fin K → ℝ := fun k ↦
    a1 k * net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k *
      (fS' k - fS k) ^ 2 / (fS' k * fS k ^ 2)
  have herr_nn : ∀ k : Fin K, 0 ≤ err k := fun k ↦
    div_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (ha1_nn k) net.pixelBits_pos.le) (sq_nonneg _))
          (net.cyclesPerBit_pos k).le)
        (sq_nonneg _))
      (mul_pos (hfS'_pos k) (sq_pos_of_pos (hfS_pos k))).le
  have herr_eq :
      ∀ k : Fin K,
        err k = a1 k * (edgeLatency net fS' k - edgeLatency net fS k) - a2 * (fS k - fS' k) := by
    intro k
    have ha2_eq :
        a2 = a1 k * (net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k ^ 2) := by
      linarith [hstat_f k]
    dsimp only [err]
    rw [edgeLatency_def, edgeLatency_def, ha2_eq]
    have h0 : fS k ≠ 0 := (hfS_pos k).ne'
    have h0' : fS' k ≠ 0 := (hfS'_pos k).ne'
    field_simp
    ring
  have herr_sum_eq :
      ∑ k : Fin K, err k =
        (∑ k : Fin K, a1 k * (edgeLatency net fS' k - edgeLatency net fS k)) -
          a2 * (∑ k : Fin K, fS k - ∑ k : Fin K, fS' k) := by
    simp_rw [herr_eq]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hlat_nonpos :
      ∑ k : Fin K, a1 k * (edgeLatency net fS' k - edgeLatency net fS k) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha1_nn k) ?_
    have hk1 := hlat_eq k
    have hk2 := ht' k
    linarith
  have hF_nonneg : 0 ≤ a2 * (∑ k : Fin K, fS k - ∑ k : Fin K, fS' k) :=
    mul_nonneg ha2_nn (by linarith)
  have herr_sum_zero : ∑ k : Fin K, err k = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun k _ ↦ herr_nn k)
  have herr_zero : ∀ k : Fin K, err k = 0 := fun k ↦
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ herr_nn j).mp herr_sum_zero) k (Finset.mem_univ k)
  have hfS_eq : fS' = fS := by
    funext k
    have hk := herr_zero k
    dsimp only [err] at hk
    have hden_pos : 0 < fS' k * fS k ^ 2 := mul_pos (hfS'_pos k) (sq_pos_of_pos (hfS_pos k))
    have hnum_zero :
        a1 k * net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k *
          (fS' k - fS k) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hk).resolve_right hden_pos.ne'
    have hc_pos :
        0 < a1 k * net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k :=
      mul_pos
        (mul_pos (mul_pos (ha1_pos k) net.pixelBits_pos) (sq_pos_of_pos (net.modelSize_pos k)))
        (net.cyclesPerBit_pos k)
    have hsq_zero : (fS' k - fS k) ^ 2 = 0 := (mul_eq_zero.mp hnum_zero).resolve_left hc_pos.ne'
    have hsub_zero : fS' k - fS k = 0 := sq_eq_zero_iff.mp hsq_zero
    linarith
  exact ⟨hfS_eq, ht_eq⟩

/-- Uniqueness of the globally optimal BS computation allocation for problem (24): any two
globally optimal solutions `IsOptimalBsStep` coincide. -/
theorem isOptimalBsStep_unique [NeZero K] {tL tC fS₁ fS₂ : Fin K → ℝ} {t₁ t₂ : ℝ}
    (h1 : IsOptimalBsStep net tL tC fS₁ t₁) (h2 : IsOptimalBsStep net tL tC fS₂ t₂) :
    fS₁ = fS₂ ∧ t₁ = t₂ := by
  obtain ⟨fS, t, a1, a2, hkkt⟩ := exists_isBsKktPoint net tL tC
  have ⟨hf1, ht1⟩ := isOptimalBsStep_eq_of_isBsKktPoint net hkkt h1
  have ⟨hf2, ht2⟩ := isOptimalBsStep_eq_of_isBsKktPoint net hkkt h2
  exact ⟨hf1.trans hf2.symm, ht1.trans ht2.symm⟩

/-- KKT necessity for problem (24): every globally optimal BS computation allocation
`IsOptimalBsStep net tL tC fS t` admits Lagrange multipliers `(a1, a2)` satisfying
`IsBsKktPoint net tL tC fS t a1 a2`. -/
theorem IsOptimalBsStep.exists_isBsKktPoint [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    (hopt : IsOptimalBsStep net tL tC fS t) :
    ∃ a1 : Fin K → ℝ, ∃ a2 : ℝ, IsBsKktPoint net tL tC fS t a1 a2 := by
  obtain ⟨fS₀, t₀, a1, a2, hkkt⟩ := Papers.arxiv_2602_17123.exists_isBsKktPoint net tL tC
  have ⟨hf, ht⟩ := isOptimalBsStep_eq_of_isBsKktPoint net hkkt hopt
  subst hf
  subst ht
  exact ⟨a1, a2, hkkt⟩

/-- **Theorem 4** (Section III-D, problem (24)): Full utilization of base-station edge
computing capacity for every globally optimal solution `IsOptimalBsStep net tL tC fS t`:
`∑ k, fS k = net.bsMaxFreq`. -/
theorem isOptimalBsStep_sum_eq_bsMaxFreq [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    (hopt : IsOptimalBsStep net tL tC fS t) :
    ∑ k : Fin K, fS k = net.bsMaxFreq := by
  obtain ⟨a1, a2, hkkt⟩ := hopt.exists_isBsKktPoint
  exact bsKktPoint_sum_eq_bsMaxFreq net hkkt

/-- **Theorem 5** (Section III-D, eq. (27)): Every AR user's service latency equals the optimal
epigraph latency `t` for every globally optimal solution `IsOptimalBsStep net tL tC fS t`. -/
theorem isOptimalBsStep_latency_eq [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    (hopt : IsOptimalBsStep net tL tC fS t) (k : Fin K) :
    tL k + tC k + edgeLatency net fS k = t := by
  obtain ⟨a1, a2, hkkt⟩ := hopt.exists_isBsKktPoint
  exact bsKktPoint_latency_eq net hkkt k

/-- **Theorem 5** (Section III-D, eq. (27)): Service latency fairness across all AR users for
every globally optimal solution `IsOptimalBsStep net tL tC fS t`:
`tL k + tC k + edgeLatency net fS k = tL m + tC m + edgeLatency net fS m`. -/
theorem isOptimalBsStep_equal_latency [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    (hopt : IsOptimalBsStep net tL tC fS t) (k m : Fin K) :
    tL k + tC k + edgeLatency net fS k = tL m + tC m + edgeLatency net fS m := by
  rw [isOptimalBsStep_latency_eq net hopt k, isOptimalBsStep_latency_eq net hopt m]

/-- **Theorem 6** (Section III-D, eq. (28)): Every globally optimal BS computation allocation
`IsOptimalBsStep net tL tC fS t` admits strictly positive KKT multipliers `(a1, a2)` satisfying
`IsBsKktPoint net tL tC fS t a1 a2` and `fS k = d_k √(a_{1,k} β c_k / a_2)` for all `k`. -/
theorem isOptimalBsStep_freq_eq [NeZero K] {tL tC fS : Fin K → ℝ} {t : ℝ}
    (hopt : IsOptimalBsStep net tL tC fS t) :
    ∃ a1 : Fin K → ℝ, ∃ a2 : ℝ,
      IsBsKktPoint net tL tC fS t a1 a2 ∧
      (∀ k, 0 < a1 k) ∧ 0 < a2 ∧
      ∀ k, fS k = net.modelSize k * Real.sqrt (a1 k * net.pixelBits * net.cyclesPerBit k / a2) := by
  obtain ⟨a1, a2, hkkt⟩ := hopt.exists_isBsKktPoint
  have ⟨ha1, ha2⟩ := bsKktPoint_multipliers_pos net hkkt
  exact ⟨a1, a2, hkkt, ha1, ha2, fun k ↦ bsKktPoint_freq_eq net hkkt k⟩

end BsComputationAllocation

end Papers.arxiv_2602_17123
