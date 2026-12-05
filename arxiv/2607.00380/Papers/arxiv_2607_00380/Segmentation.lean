module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stone Yao, Vipin Kumar, Roberto Guglielmi,
   "Physics Informed Neural Networks for Nonlinear Delay Differential Equations", arXiv:2607.00380,
   https://arxiv.org/abs/2607.00380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.ConstantDelay
public import Papers.arxiv_2607_00380.TrialSolution

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Domain Segmentation, Non-Uniform Collocation, Physics Losses, and Evaluation Metrics

This module formalizes the remaining methodological components of the segmented Trial-PINN
framework from Yao, Kumar, and Guglielmi (`arXiv:2607.00380`, Section 2):
1. **Domain segmentation**: `TimePartition T K` (`0 = t_0 < ... < t_K = T`, `0 < K`),
   `trivialPartition`, `uniformPartition` (including `[0, 20]` with `K = 4`, `[0, 10]` with
   `K = 10`, and `[0, 20]` with `K = 20`), `assembledPredictor`, `bcLoss`, and the continuity
   equivalence `continuousOn_assembledPredictor_iff_bcLoss_eq_zero`.
2. **Non-uniform collocation**: `nonUnifMap p u = 1 - (1 - u)^p` and inverse `nonUnifInverse`,
   bijectivity on `[0, 1]` (`0 < p`), strict rightward bias and strict concavity (`1 < p`),
   pushforward tail formulas under `volume.restrict (Set.Icc 0 1)`, and exact expectation
   `∫ u in (0 : ℝ)..1, nonUnifMap p u = p / (p + 1) > 1 / 2`.
3. **Physics losses & optimality**: `ddeDerivOperator`, `ddeCollocationLoss`,
   `segmentedDDECollocationLoss` (`K = 1` and equal-count reductions), `historyCollocationLoss`,
   and `totalDDEPINNLoss` (`K = 1` reduction to `NeuralNetwork.pinnLoss`), zero-loss
   characterization, and global `IsMinOn` optimality of `ODE.IsConstantDelaySolOn`.
4. **Evaluation metrics**: `ddeMAE`, `ddeRMSE`, and `ddeMultiRMSE` with metric axioms,
   `ddeMAE ≤ ddeRMSE`, coordinatewise mean-square decomposition, and finite-grid witnesses.

## Main declarations

- **Domain segmentation**: `TimePartition`, `TimePartition.horizon_pos`,
  `TimePartition.knots_nonneg`, `TimePartition.knots_le`, `TimePartition.segLeft`,
  `TimePartition.segRight`, `TimePartition.segLeft_lt_segRight`, `TimePartition.segLeft_nonneg`,
  `TimePartition.segRight_le`, `TimePartition.segRight_pos`, `TimePartition.segLeft_zero`,
  `TimePartition.segRight_last`, `TimePartition.segRight_eq_segLeft_succ`,
  `TimePartition.segWidth`, `TimePartition.segWidth_pos`, `TimePartition.sum_segWidth`,
  `trivialPartition`, `uniformPartition`, `knots_uniformPartition`, `segWidth_uniformPartition`,
  `trivialPartition_eq_uniformPartition`, `segWidth_benchmark_partitions`, `assembledPredictor`,
  `assembledPredictor_eq_history_of_nonpos`, `assembledPredictor_zero`,
  `assembledPredictor_eq_sub_of_mem_Ioc`, `assembledPredictor_eq_sub_zero_of_mem_Ioc`,
  `assembledPredictor_eq_sub_zero_at_zero`, `assembledPredictor_eq_last_of_gt`,
  `assembledPredictor_eq_const`, `assembledPredictor_trialSolution`, `bcLoss`, `bcLoss_nonneg`,
  `bcLoss_eq_zero_of_K_eq_one`, `bcLoss_eq_zero_iff`,
  `assembledPredictor_eqOn_Icc_of_bcLoss_eq_zero`,
  `continuousOn_assembledPredictor_iff_bcLoss_eq_zero`.
- **Non-uniform collocation**: `nonUnifMap`, `nonUnifInverse`, `nonUnifMap_zero`, `nonUnifMap_one`,
  `nonUnifMap_mapsTo_Icc`, `nonUnifInverse_mapsTo_Icc`, `strictMonoOn_nonUnifMap`,
  `strictMonoOn_nonUnifMap_Icc`, `nonUnifInverse_nonUnifMap`, `nonUnifMap_nonUnifInverse`,
  `bijOn_nonUnifMap`, `lt_nonUnifMap_of_mem_Ioo`, `strictConcaveOn_nonUnifMap`,
  `volume_restrict_Icc_preimage_nonUnifMap_Iic`, `volume_restrict_Icc_preimage_nonUnifMap_Ici`,
  `volume_restrict_Icc_preimage_nonUnifMap_Ici_gt`, `integral_nonUnifMap_Icc`,
  `integral_nonUnifMap_Icc_gt_half`.
- **Physics losses & optimality**: `ddeDerivOperator`, `physicsResidual_ddeDerivOperator`,
  `ddeCollocationLoss`, `ddeCollocationLoss_nonneg`, `ddeCollocationLoss_eq_zero_iff`,
  `segmentedDDECollocationLoss`, `segmentedDDECollocationLoss_nonneg`,
  `segmentedDDECollocationLoss_eq_zero_iff`, `segmentedDDECollocationLoss_K_one`,
  `segmentedDDECollocationLoss_eq_ddeCollocationLoss_of_card_eq`, `historyCollocationLoss`,
  `historyCollocationLoss_nonneg`, `historyCollocationLoss_eq_zero_iff`,
  `historyCollocationLoss_trialSolution_eq_zero`, `totalDDEPINNLoss`, `totalDDEPINNLoss_nonneg`,
  `totalDDEPINNLoss_K_one`, `totalDDEPINNLoss_K_one_eq_pinnLoss`,
  `totalDDEPINNLoss_trivialPartition_trialSolution`, `totalDDEPINNLoss_eq_zero_iff`,
  `totalDDEPINNLoss_eq_zero_of_isConstantDelaySolOn`,
  `isMinOn_totalDDEPINNLoss_of_isConstantDelaySolOn`, `exists_isMinOn_totalDDEPINNLoss_witness`.
- **Evaluation metrics**: `ddeMAE`, `ddeRMSE`, `ddeMultiRMSE`, `ddeMAE_nonneg`, `ddeMAE_self`,
  `ddeMAE_comm`, `ddeMAE_triangle`, `ddeMAE_eq_zero_iff`, `ddeRMSE_nonneg`, `ddeRMSE_self`,
  `ddeRMSE_comm`, `ddeRMSE_triangle`, `ddeRMSE_eq_zero_iff`, `ddeMAE_le_ddeRMSE`,
  `ddeMultiRMSE_nonneg`, `ddeMultiRMSE_self`, `ddeMultiRMSE_comm`, `ddeMultiRMSE_triangle`,
  `ddeMultiRMSE_eq_zero_iff`, `ddeMultiRMSE_sq_eq_mean_sq`, `ddeMultiRMSE_eq_sqrt_double_sum`,
  `exists_ddeMetrics_finFour_witness`, `exists_ddeMultiRMSE_finTwo_witness`.

## Source correspondence
- Domain Segmentation: `TimePartition`, `trivialPartition`,
  `uniformPartition`, `assembledPredictor`, `bcLoss`,
  `continuousOn_assembledPredictor_iff_bcLoss_eq_zero`.
- Collocation Strategies: `nonUnifMap`, `nonUnifInverse`,
  `strictMonoOn_nonUnifMap`, `bijOn_nonUnifMap`, `lt_nonUnifMap_of_mem_Ioo`,
  `strictConcaveOn_nonUnifMap`, `volume_restrict_Icc_preimage_nonUnifMap_Iic`,
  `volume_restrict_Icc_preimage_nonUnifMap_Ici_gt`, `integral_nonUnifMap_Icc`.
- Physics Loss Functions: `ddeDerivOperator`, `ddeCollocationLoss`,
  `segmentedDDECollocationLoss`, `historyCollocationLoss`, `totalDDEPINNLoss`,
  `totalDDEPINNLoss_K_one`, `isMinOn_totalDDEPINNLoss_of_isConstantDelaySolOn`.
- Evaluation (`MAE`, `RMSE`): `ddeMAE`, `ddeRMSE`, `ddeMultiRMSE`, `ddeMAE_le_ddeRMSE`,
  `ddeMultiRMSE_sq_eq_mean_sq`, and finite-grid witnesses.

## Formalization Notes
None.
-/

@[expose] public section

namespace SegmentedTrialPINN

open NeuralNetwork

/-! ### 1. Domain Segmentation and Piecewise Predictor Assembly -/

/-- Temporal partition `0 = t_0 < t_1 < ... < t_K = T` of `[0, T]` into `K ≥ 1` subintervals. -/
@[ext]
structure TimePartition (T : ℝ) (K : ℕ) where
  /-- Number of subintervals is positive (`K ≥ 1`). -/
  K_pos : 0 < K
  /-- Strictly increasing knot times `t_0, t_1, ..., t_K`. -/
  knots : Fin (K + 1) → ℝ
  /-- Left endpoint of the partition is `t_0 = 0`. -/
  knots_zero : knots 0 = 0
  /-- Right endpoint of the partition is `t_K = T`. -/
  knots_last : knots ⟨K, Nat.lt_succ_self K⟩ = T
  /-- Knots are strictly increasing: `t_i < t_j` for `i < j`. -/
  strictMono : StrictMono knots

namespace TimePartition

variable {T : ℝ} {K : ℕ}

/-- Every partitioned horizon `T` is strictly positive (`0 < T`). -/
theorem horizon_pos (P : TimePartition T K) : 0 < T := by
  have hlt : (0 : Fin (K + 1)) < ⟨K, Nat.lt_succ_self K⟩ := Fin.mk_lt_mk.mpr P.K_pos
  calc (0 : ℝ) = P.knots 0 := P.knots_zero.symm
    _ < P.knots ⟨K, Nat.lt_succ_self K⟩ := P.strictMono hlt
    _ = T := P.knots_last

/-- Every partition knot is nonnegative (`0 ≤ P.knots i`). -/
theorem knots_nonneg (P : TimePartition T K) (i : Fin (K + 1)) : 0 ≤ P.knots i := by
  rw [← P.knots_zero]
  exact P.strictMono.monotone (Fin.zero_le i)

/-- Every partition knot is at most the terminal horizon `T` (`P.knots i ≤ T`). -/
theorem knots_le (P : TimePartition T K) (i : Fin (K + 1)) : P.knots i ≤ T :=
  (P.strictMono.monotone (Fin.le_last i)).trans_eq P.knots_last

/-- Left endpoint `t_k` of the `k`-th subinterval `I_k = [t_k, t_{k+1}]`. -/
def segLeft (P : TimePartition T K) (k : Fin K) : ℝ := P.knots k.castSucc

lemma segLeft_def (P : TimePartition T K) (k : Fin K) : P.segLeft k = P.knots k.castSucc := rfl

@[simp, grind =] lemma segLeft_apply (P : TimePartition T K) (k : Fin K) :
    P.segLeft k = P.knots k.castSucc := rfl

/-- Right endpoint `t_{k+1}` of the `k`-th subinterval `I_k = [t_k, t_{k+1}]`. -/
def segRight (P : TimePartition T K) (k : Fin K) : ℝ := P.knots k.succ

lemma segRight_def (P : TimePartition T K) (k : Fin K) : P.segRight k = P.knots k.succ := rfl

@[simp, grind =] lemma segRight_apply (P : TimePartition T K) (k : Fin K) :
    P.segRight k = P.knots k.succ := rfl

/-- Each subinterval has strictly positive length: `P.segLeft k < P.segRight k`. -/
theorem segLeft_lt_segRight (P : TimePartition T K) (k : Fin K) : P.segLeft k < P.segRight k :=
  P.strictMono Fin.castSucc_lt_succ

/-- Every subinterval left endpoint is nonnegative (`0 ≤ P.segLeft k`). -/
theorem segLeft_nonneg (P : TimePartition T K) (k : Fin K) : 0 ≤ P.segLeft k :=
  P.knots_nonneg k.castSucc

/-- Every subinterval right endpoint is at most `T` (`P.segRight k ≤ T`). -/
theorem segRight_le (P : TimePartition T K) (k : Fin K) : P.segRight k ≤ T := P.knots_le k.succ

/-- Every subinterval right endpoint is strictly positive (`0 < P.segRight k`). -/
theorem segRight_pos (P : TimePartition T K) (k : Fin K) : 0 < P.segRight k :=
  (P.segLeft_nonneg k).trans_lt (P.segLeft_lt_segRight k)

/-- The first subinterval starts at `0`: `P.segLeft ⟨0, P.K_pos⟩ = 0`. -/
@[grind =] theorem segLeft_zero (P : TimePartition T K) : P.segLeft ⟨0, P.K_pos⟩ = 0 := by
  rw [segLeft_apply]; exact P.knots_zero

/-- The last subinterval ends at `T`: `P.segRight ⟨K - 1, _⟩ = T`. -/
@[grind =] theorem segRight_last (P : TimePartition T K) :
    P.segRight ⟨K - 1, Nat.sub_lt P.K_pos Nat.one_pos⟩ = T := by
  rw [segRight_apply]
  have hidx : (⟨K - 1, Nat.sub_lt P.K_pos Nat.one_pos⟩ : Fin K).succ =
      ⟨K, Nat.lt_succ_self K⟩ := Fin.ext (Nat.sub_add_cancel P.K_pos)
  rw [hidx, P.knots_last]

/-- Adjacent subintervals meet at shared knots: `P.segRight ⟨k, hk⟩ = P.segLeft ⟨k+1, hk1⟩`. -/
theorem segRight_eq_segLeft_succ (P : TimePartition T K) {k : ℕ} (hk1 : k + 1 < K) :
    P.segRight ⟨k, Nat.lt_of_succ_lt hk1⟩ = P.segLeft ⟨k + 1, hk1⟩ := rfl

/-- Width `t_{k+1} - t_k` of the `k`-th subinterval `I_k`. -/
def segWidth (P : TimePartition T K) (k : Fin K) : ℝ := P.segRight k - P.segLeft k

lemma segWidth_def (P : TimePartition T K) (k : Fin K) :
    P.segWidth k = P.segRight k - P.segLeft k := rfl

@[simp, grind =] lemma segWidth_apply (P : TimePartition T K) (k : Fin K) :
    P.segWidth k = P.segRight k - P.segLeft k := rfl

/-- Every subinterval width is strictly positive (`0 < P.segWidth k`). -/
theorem segWidth_pos (P : TimePartition T K) (k : Fin K) : 0 < P.segWidth k :=
  sub_pos.mpr (P.segLeft_lt_segRight k)

/-- The subinterval widths sum to the full horizon `T`: `∑ k : Fin K, P.segWidth k = T`. -/
theorem sum_segWidth (P : TimePartition T K) : ∑ k : Fin K, P.segWidth k = T := by
  let g : ℕ → ℝ := fun i ↦ P.knots ⟨min i K, Nat.lt_succ_of_le (min_le_right i K)⟩
  have hsum : ∑ k : Fin K, P.segWidth k = ∑ k ∈ Finset.range K, (g (k + 1) - g k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    rw [segWidth_apply, segRight_apply, segLeft_apply]
    congr 2 <;> exact Fin.ext (by simp)
  rw [hsum, Finset.sum_range_sub]
  simp only [g, min_self, Nat.zero_min]
  rw [P.knots_last, show (⟨0, Nat.lt_succ_of_le (Nat.zero_le K)⟩ : Fin (K + 1)) = 0 from rfl,
    P.knots_zero, sub_zero]

end TimePartition

section CanonicalPartitions

/-- Non-segmented partition of `[0, T]` into `K = 1` subinterval (`[0, T]`). -/
def trivialPartition (T : ℝ) (hT : 0 < T) : TimePartition T 1 where
  K_pos := Nat.one_pos
  knots i := (i : ℝ) * T
  knots_zero := by simp
  knots_last := by simp
  strictMono _ _ hij := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hT

/-- Uniform partition of `[0, T]` into `K ≥ 1` equal subintervals of length `T / K`. -/
noncomputable def uniformPartition (T : ℝ) (K : ℕ) (hT : 0 < T) (hK : 0 < K) :
    TimePartition T K where
  K_pos := hK
  knots i := (i : ℝ) * T / K
  knots_zero := by simp
  knots_last := by simp [(Nat.cast_ne_zero.mpr hK.ne')]
  strictMono _ _ hij := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hT) (Nat.cast_pos.mpr hK)

/-- Explicit knot formula for `uniformPartition`: `knots i = i * T / K`. -/
@[simp, grind =]
theorem knots_uniformPartition (T : ℝ) (K : ℕ) (hT : 0 < T) (hK : 0 < K) (i : Fin (K + 1)) :
    (uniformPartition T K hT hK).knots i = (i : ℝ) * T / K := rfl

/-- Every subinterval of `uniformPartition T K hT hK` has constant width `T / K`. -/
theorem segWidth_uniformPartition (T : ℝ) (K : ℕ) (hT : 0 < T) (hK : 0 < K) (k : Fin K) :
    (uniformPartition T K hT hK).segWidth k = T / K := by
  rw [TimePartition.segWidth_apply, TimePartition.segRight_apply, TimePartition.segLeft_apply,
    knots_uniformPartition, knots_uniformPartition]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

/-- `trivialPartition T hT` coincides with `uniformPartition T 1 hT Nat.one_pos`. -/
theorem trivialPartition_eq_uniformPartition (T : ℝ) (hT : 0 < T) :
    trivialPartition T hT = uniformPartition T 1 hT Nat.one_pos := by
  ext i; simp [trivialPartition, uniformPartition]

/-- Benchmark uniform partition instantiations: harmonic DDE (`K = 4` on `[0, 20]`, width `5`),
delayed logistic DDE (`K = 10` on `[0, 10]`, width `1`), and coupled 2D DDE (`K = 20` on
`[0, 20]`, width `1`). -/
theorem segWidth_benchmark_partitions :
    (∀ k : Fin 4, (uniformPartition 20 4 (by norm_num) (by norm_num)).segWidth k = 5) ∧
    (∀ k : Fin 10, (uniformPartition 10 10 (by norm_num) (by norm_num)).segWidth k = 1) ∧
    (∀ k : Fin 20, (uniformPartition 20 20 (by norm_num) (by norm_num)).segWidth k = 1) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    · rw [segWidth_uniformPartition]; norm_num

end CanonicalPartitions

section AssembledPredictor

/-- Piecewise global predictor assembled from history `h` and per-segment submodels
`sub : Fin K → ℝ → E`: evaluates `h t` for `t ≤ 0`, `sub 0 t` for `0 < t ≤ t_1`, `sub k t` for
`t ∈ (t_k, t_{k+1}]` (`k ≥ 1`), and `sub ⟨K - 1, _⟩ t` for `t > T`. -/
noncomputable def assembledPredictor {T : ℝ} {K : ℕ} {E : Type*}
    (P : TimePartition T K) (h : ℝ → E) (sub : Fin K → ℝ → E) (t : ℝ) : E :=
  if t ≤ 0 then h t
  else
    let S : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ t ≤ P.segRight k)
    if hS : S.Nonempty then sub (S.min' hS) t
    else sub ⟨K - 1, Nat.sub_lt P.K_pos Nat.one_pos⟩ t

lemma assembledPredictor_def {T : ℝ} {K : ℕ} {E : Type*}
    (P : TimePartition T K) (h : ℝ → E) (sub : Fin K → ℝ → E) (t : ℝ) :
    assembledPredictor P h sub t =
      if t ≤ 0 then h t
      else
        let S : Finset (Fin K) := Finset.univ.filter (fun k : Fin K ↦ t ≤ P.segRight k)
        if hS : S.Nonempty then sub (S.min' hS) t
        else sub ⟨K - 1, Nat.sub_lt P.K_pos Nat.one_pos⟩ t := rfl

/-- On the history region `t ≤ 0`, `assembledPredictor` returns `h t`. -/
theorem assembledPredictor_eq_history_of_nonpos {T : ℝ} {K : ℕ} {E : Type*}
    (P : TimePartition T K) (h : ℝ → E) (sub : Fin K → ℝ → E) {t : ℝ} (ht : t ≤ 0) :
    assembledPredictor P h sub t = h t := by
  rw [assembledPredictor_def, ite_eq_left ht]

/-- At `t = 0`, `assembledPredictor P h sub 0 = h 0`. -/
@[simp, grind =]
theorem assembledPredictor_zero {T : ℝ} {K : ℕ} {E : Type*}
    (P : TimePartition T K) (h : ℝ → E) (sub : Fin K → ℝ → E) :
    assembledPredictor P h sub 0 = h 0 :=
  assembledPredictor_eq_history_of_nonpos P h sub le_rfl

/-- On the half-open subinterval `(P.segLeft k, P.segRight k]`, `assembledPredictor` evaluates
`sub k t`. -/
theorem assembledPredictor_eq_sub_of_mem_Ioc {T : ℝ} {K : ℕ} {E : Type*}
    (P : TimePartition T K) (h : ℝ → E) (sub : Fin K → ℝ → E) {k : Fin K} {t : ℝ}
    (ht : t ∈ Set.Ioc (P.segLeft k) (P.segRight k)) :
    assembledPredictor P h sub t = sub k t := by
  have htpos : 0 < t := (P.segLeft_nonneg k).trans_lt ht.1
  let S : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ t ≤ P.segRight j)
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ht.2⟩
  have hS : S.Nonempty := ⟨k, hkS⟩
  have hmin : S.min' hS = k := by
    refine le_antisymm (Finset.min'_le S k hkS) (Finset.le_min' S hS k fun j hj ↦ ?_)
    have hknots : P.knots k.castSucc < P.knots j.succ := by
      rw [← P.segLeft_apply k, ← P.segRight_apply j]
      exact ht.1.trans_le (Finset.mem_filter.mp hj).2
    have hnat : k.1 < j.1 + 1 := P.strictMono.lt_iff_lt.mp hknots
    change k.1 ≤ j.1; omega
  rw [assembledPredictor_def, ite_eq_right (not_le.mpr htpos)]
  dsimp only; rw [dite_eq_left hS, hmin]

/-- On `(0, P.segRight ⟨0, P.K_pos⟩]`, `assembledPredictor` evaluates `sub ⟨0, P.K_pos⟩ t`. -/
theorem assembledPredictor_eq_sub_zero_of_mem_Ioc {T : ℝ} {K : ℕ} {E : Type*}
    (P : TimePartition T K) (h : ℝ → E) (sub : Fin K → ℝ → E) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ P.segRight ⟨0, P.K_pos⟩) :
    assembledPredictor P h sub t = sub ⟨0, P.K_pos⟩ t :=
  assembledPredictor_eq_sub_of_mem_Ioc P h sub ⟨by simpa only [P.segLeft_zero] using ht0, ht1⟩

/-- At `t = 0`, if `sub ⟨0, P.K_pos⟩ 0 = h 0`, then
`assembledPredictor P h sub 0 = sub ⟨0, P.K_pos⟩ 0`. -/
theorem assembledPredictor_eq_sub_zero_at_zero {T : ℝ} {K : ℕ} {E : Type*}
    (P : TimePartition T K) (h : ℝ → E) (sub : Fin K → ℝ → E)
    (h0 : sub ⟨0, P.K_pos⟩ 0 = h 0) :
    assembledPredictor P h sub 0 = sub ⟨0, P.K_pos⟩ 0 :=
  (assembledPredictor_zero P h sub).trans h0.symm

/-- Beyond the horizon `T < t`, `assembledPredictor` falls back to `sub ⟨K - 1, _⟩ t`. -/
theorem assembledPredictor_eq_last_of_gt {T : ℝ} {K : ℕ} {E : Type*}
    (P : TimePartition T K) (h : ℝ → E) (sub : Fin K → ℝ → E) {t : ℝ} (ht : T < t) :
    assembledPredictor P h sub t = sub ⟨K - 1, Nat.sub_lt P.K_pos Nat.one_pos⟩ t := by
  have htpos : 0 < t := P.horizon_pos.trans ht
  let S : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ t ≤ P.segRight j)
  have hS : ¬ S.Nonempty := by
    rintro ⟨j, hj⟩; exact ((Finset.mem_filter.mp hj).2.trans (P.segRight_le j)).not_gt ht
  rw [assembledPredictor_def, ite_eq_right (not_le.mpr htpos)]; dsimp only; rw [dite_eq_right hS]

/-- When every submodel equals a single curve `u` matching `h` for `t ≤ 0`,
`assembledPredictor` recovers `u` globally on `ℝ`. -/
theorem assembledPredictor_eq_const {T : ℝ} {K : ℕ} {E : Type*}
    (P : TimePartition T K) (h u : ℝ → E) (hu : ∀ t ≤ 0, u t = h t) :
    assembledPredictor P h (fun _ ↦ u) = u := by
  ext t; by_cases ht0 : t ≤ 0
  · rw [assembledPredictor_eq_history_of_nonpos P h _ ht0, hu t ht0]
  · rw [assembledPredictor_def, ite_eq_right ht0]; dsimp only; split_ifs <;> rfl

/-- For any partition `P`, assembling `fun _ ↦ trialSolution T h N` recovers
`trialSolution T h N` identically on `ℝ`. -/
@[simp] theorem assembledPredictor_trialSolution {T : ℝ} {K : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (P : TimePartition T K) (h N : ℝ → E) :
    assembledPredictor P h (fun _ ↦ trialSolution T h N) = trialSolution T h N :=
  assembledPredictor_eq_const P h (trialSolution T h N)
    fun _ ht ↦ trialSolution_eq_history_of_nonpos T h N ht

end AssembledPredictor

section InterfaceLoss

/-- Interface continuity penalty `∑_{k=1}^{K-1} ‖sub_k(t_k) - sub_{k-1}(t_k)‖^2` across the
`K - 1` interior knots between adjacent subintervals. -/
noncomputable def bcLoss {T : ℝ} {K : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (P : TimePartition T K) (sub : Fin K → ℝ → E) : ℝ :=
  ∑ k : Fin (K - 1),
    ‖sub ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩
        (P.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) -
      sub ⟨k.1, Nat.lt_trans (Nat.lt_succ_self k.1) (Nat.add_lt_of_lt_sub k.isLt)⟩
        (P.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩)‖ ^ 2

lemma bcLoss_def {T : ℝ} {K : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (P : TimePartition T K) (sub : Fin K → ℝ → E) :
    bcLoss P sub =
      ∑ k : Fin (K - 1),
        ‖sub ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩
            (P.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) -
          sub ⟨k.1, Nat.lt_trans (Nat.lt_succ_self k.1) (Nat.add_lt_of_lt_sub k.isLt)⟩
            (P.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩)‖ ^ 2 := rfl

/-- `bcLoss` is always nonnegative. -/
theorem bcLoss_nonneg {T : ℝ} {K : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (P : TimePartition T K) (sub : Fin K → ℝ → E) : 0 ≤ bcLoss P sub :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For `K = 1` (single-segment domain), `bcLoss` vanishes identically. -/
@[simp, grind =] theorem bcLoss_eq_zero_of_K_eq_one {T : ℝ} {E : Type*} [SeminormedAddCommGroup E]
    (P : TimePartition T 1) (sub : Fin 1 → ℝ → E) : bcLoss P sub = 0 := by simp [bcLoss_def]

/-- On a normed space `E`, `bcLoss P sub = 0` holds if and only if adjacent submodels agree at
every interior knot `t_{k+1}`. -/
theorem bcLoss_eq_zero_iff {T : ℝ} {K : ℕ} {E : Type*} [NormedAddCommGroup E]
    (P : TimePartition T K) (sub : Fin K → ℝ → E) :
    bcLoss P sub = 0 ↔
      ∀ k : Fin (K - 1),
        sub ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩
            (P.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) =
          sub ⟨k.1, Nat.lt_trans (Nat.lt_succ_self k.1) (Nat.add_lt_of_lt_sub k.isLt)⟩
            (P.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) := by
  rw [bcLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- When `sub 0 0 = h 0` and `bcLoss P sub = 0`, `assembledPredictor P h sub` agrees with `sub k`
on `[P.segLeft k, P.segRight k]` for every `k : Fin K`. -/
theorem assembledPredictor_eqOn_Icc_of_bcLoss_eq_zero {T : ℝ} {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] (P : TimePartition T K) {h : ℝ → E} {sub : Fin K → ℝ → E}
    (h0 : sub ⟨0, P.K_pos⟩ 0 = h 0) (hbc : bcLoss P sub = 0) (k : Fin K) :
    Set.EqOn (assembledPredictor P h sub) (sub k) (Set.Icc (P.segLeft k) (P.segRight k)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have hk_eq : k = ⟨0, P.K_pos⟩ := Fin.ext hk0
      subst hk_eq; rw [P.segLeft_zero, assembledPredictor_zero, h0]
    · let m : Fin (K - 1) := ⟨k.1 - 1, Nat.sub_lt_sub_right hkpos k.isLt⟩
      let hm0 : Fin K := ⟨m.1, Nat.lt_trans (Nat.lt_succ_self m.1) (Nat.add_lt_of_lt_sub m.isLt)⟩
      have hm1 : (⟨m.1 + 1, Nat.add_lt_of_lt_sub m.isLt⟩ : Fin K) = k :=
        Fin.ext (Nat.sub_add_cancel hkpos)
      have hksucc : hm0.succ = ⟨m.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub m.isLt)⟩ := rfl
      have hright_m : P.segRight hm0 = P.segLeft k := by
        rw [P.segRight_apply, P.segLeft_apply, hksucc]
        congr 1; exact Fin.ext (Nat.sub_add_cancel hkpos)
      have hknot : P.knots ⟨m.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub m.isLt)⟩ =
          P.segLeft k := by rw [← hksucc, ← P.segRight_apply, hright_m]
      have hmatch := (bcLoss_eq_zero_iff P sub).mp hbc m
      rw [assembledPredictor_eq_sub_of_mem_Ioc P h sub
        ⟨hright_m ▸ P.segLeft_lt_segRight hm0, hright_m.ge⟩]
      rw [hm1, hknot] at hmatch; exact hmatch.symm
  · exact assembledPredictor_eq_sub_of_mem_Ioc P h sub ⟨hlt, ht.2⟩

/-- **Continuity iff zero interface loss**: assuming `0 ≤ τ`, continuous history `h` on `[-τ, 0]`,
continuous submodels `sub k` on `[P.segLeft k, P.segRight k]`, and initial compatibility
`sub 0 0 = h 0`, `assembledPredictor P h sub` is continuous on `[-τ, T]` iff `bcLoss P sub = 0`. -/
theorem continuousOn_assembledPredictor_iff_bcLoss_eq_zero {T τ : ℝ} {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] (P : TimePartition T K) (hτ : 0 ≤ τ)
    {h : ℝ → E} {sub : Fin K → ℝ → E} (hh : ContinuousOn h (Set.Icc (-τ) 0))
    (hsub : ∀ k : Fin K, ContinuousOn (sub k) (Set.Icc (P.segLeft k) (P.segRight k)))
    (h0 : sub ⟨0, P.K_pos⟩ 0 = h 0) :
    ContinuousOn (assembledPredictor P h sub) (Set.Icc (-τ) T) ↔ bcLoss P sub = 0 := by
  constructor
  · intro hcont
    rw [bcLoss_eq_zero_iff]; intro k
    let k0 : Fin K := ⟨k.1, Nat.lt_trans (Nat.lt_succ_self k.1) (Nat.add_lt_of_lt_sub k.isLt)⟩
    let k1 : Fin K := ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩
    let a : ℝ := P.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩
    let b : ℝ := P.segRight k1
    let s : Set ℝ := Set.Ioo a b
    have ha_left : a = P.segRight k0 := rfl
    have ha_right : a = P.segLeft k1 := rfl
    have hlt_a : a < b := ha_right ▸ P.segLeft_lt_segRight k1
    have ha_mem_Icc : a ∈ Set.Icc (-τ) T :=
      ⟨(neg_nonpos.mpr hτ).trans (P.knots_nonneg _), P.knots_le _⟩
    have hne : (nhdsWithin a s).NeBot := by
      rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hlt_a.ne]
      exact ⟨le_rfl, hlt_a.le⟩
    have hlim_u : Filter.Tendsto (assembledPredictor P h sub) (nhdsWithin a s)
        (nhds (assembledPredictor P h sub a)) := (hcont a ha_mem_Icc).mono fun _ ht ↦
      ⟨ha_mem_Icc.1.trans ht.1.le, ht.2.le.trans (P.segRight_le k1)⟩
    have hlim_k1 : Filter.Tendsto (sub k1) (nhdsWithin a s) (nhds (sub k1 a)) :=
      ((hsub k1) a ⟨ha_right.le, hlt_a.le⟩).mono fun _ ht ↦ ⟨(ha_right ▸ ht.1).le, ht.2.le⟩
    have heq_on : Set.EqOn (assembledPredictor P h sub) (sub k1) s := fun _ ht ↦
      assembledPredictor_eq_sub_of_mem_Ioc P h sub ⟨ha_right ▸ ht.1, ht.2.le⟩
    have hua : assembledPredictor P h sub a = sub k1 a := tendsto_nhds_unique hlim_u
      (hlim_k1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ (heq_on ht).symm))
    have hua0 : assembledPredictor P h sub a = sub k0 a := assembledPredictor_eq_sub_of_mem_Ioc
      P h sub ⟨ha_left ▸ P.segLeft_lt_segRight k0, ha_left.le⟩
    exact hua.symm.trans hua0
  · intro hbc
    have h_prefix : ∀ m : ℕ, (hm : m ≤ K) → ContinuousOn (assembledPredictor P h sub)
        (Set.Icc (-τ) (P.knots ⟨m, Nat.lt_succ_of_le hm⟩)) := by
      intro m; induction m with
      | zero =>
        intro _; rw [show P.knots ⟨0, Nat.lt_succ_of_le (Nat.zero_le K)⟩ = 0 from P.knots_zero]
        exact hh.congr fun _ ht ↦ assembledPredictor_eq_history_of_nonpos P h sub ht.2
      | succ m ih =>
        intro hm; let km : Fin K := ⟨m, hm⟩
        have hleft_le : -τ ≤ P.knots ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ :=
          (neg_nonpos.mpr hτ).trans (P.knots_nonneg _)
        have hkm_left : P.knots ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ = P.segLeft km :=
          rfl
        have hkm_right : P.knots ⟨m + 1, Nat.lt_succ_of_le hm⟩ = P.segRight km := rfl
        have hcur : ContinuousOn (assembledPredictor P h sub)
            (Set.Icc (P.segLeft km) (P.segRight km)) :=
          (hsub km).congr fun _ ht ↦ assembledPredictor_eqOn_Icc_of_bcLoss_eq_zero P h0 hbc km ht
        rw [show Set.Icc (-τ) (P.knots ⟨m + 1, Nat.lt_succ_of_le hm⟩) =
            Set.Icc (-τ) (P.knots ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) ∪
              Set.Icc (P.segLeft km) (P.segRight km) from by
          rw [hkm_right, ← hkm_left]
          exact (Set.Icc_union_Icc_eq_Icc hleft_le
            (hkm_left ▸ hkm_right ▸ (P.segLeft_lt_segRight km).le)).symm]
        exact (ih (Nat.le_of_succ_le hm)).union_of_isClosed hcur isClosed_Icc isClosed_Icc
    simpa only [P.knots_last] using h_prefix K le_rfl

end InterfaceLoss

/-! ### 2. Non-Uniform Collocation Strategy -/

section NonUniformCollocation

/-- Power-law non-uniform collocation map `ψ_p(u) = 1 - (1 - u)^p` biasing uniform samples
`u ∈ [0, 1]` toward `1` when `p > 1`. -/
noncomputable def nonUnifMap (p u : ℝ) : ℝ := 1 - (1 - u) ^ p

lemma nonUnifMap_def (p u : ℝ) : nonUnifMap p u = 1 - (1 - u) ^ p := rfl

@[simp, grind =] lemma nonUnifMap_apply (p u : ℝ) : nonUnifMap p u = 1 - (1 - u) ^ p := rfl

/-- Explicit inverse `ψ_p⁻¹(t) = 1 - (1 - t)^(1/p)` of `nonUnifMap p` on `[0, 1]` for `p > 0`. -/
noncomputable def nonUnifInverse (p t : ℝ) : ℝ := 1 - (1 - t) ^ (1 / p)

lemma nonUnifInverse_def (p t : ℝ) : nonUnifInverse p t = 1 - (1 - t) ^ (1 / p) := rfl

@[simp, grind =] lemma nonUnifInverse_apply (p t : ℝ) :
    nonUnifInverse p t = 1 - (1 - t) ^ (1 / p) := rfl

/-- `nonUnifMap p` fixes the left endpoint `0`. -/
@[grind =] theorem nonUnifMap_zero (p : ℝ) : nonUnifMap p 0 = 0 := by simp [nonUnifMap_apply]

/-- For `p ≠ 0`, `nonUnifMap p` fixes the right endpoint `1`. -/
theorem nonUnifMap_one {p : ℝ} (hp : p ≠ 0) : nonUnifMap p 1 = 1 := by
  simp [nonUnifMap_apply, Real.zero_rpow hp]

/-- For `0 ≤ p`, `nonUnifMap p` maps `[0, 1]` into `[0, 1]`. -/
theorem nonUnifMap_mapsTo_Icc {p : ℝ} (hp : 0 ≤ p) :
    Set.MapsTo (nonUnifMap p) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro u hu
  have h1u0 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hnn : 0 ≤ (1 - u) ^ p := Real.rpow_nonneg h1u0 p
  have hle : (1 - u) ^ p ≤ 1 := Real.rpow_le_one h1u0 (by linarith [hu.1]) hp
  rw [nonUnifMap_apply]; exact ⟨sub_nonneg.mpr hle, by linarith⟩

/-- For `0 ≤ p`, `nonUnifInverse p` maps `[0, 1]` into `[0, 1]`. -/
theorem nonUnifInverse_mapsTo_Icc {p : ℝ} (hp : 0 ≤ p) :
    Set.MapsTo (nonUnifInverse p) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro t ht
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hp_inv : 0 ≤ 1 / p := div_nonneg zero_le_one hp
  have hnn : 0 ≤ (1 - t) ^ (1 / p) := Real.rpow_nonneg h1t0 (1 / p)
  have hle : (1 - t) ^ (1 / p) ≤ 1 := Real.rpow_le_one h1t0 (by linarith [ht.1]) hp_inv
  rw [nonUnifInverse_apply]; exact ⟨sub_nonneg.mpr hle, by linarith⟩

/-- For `0 < p`, `nonUnifMap p` is strictly monotone on `(-∞, 1]`. -/
theorem strictMonoOn_nonUnifMap {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (nonUnifMap p) (Set.Iic 1) := by
  intro u _ v hv huv
  have hrpow := Real.rpow_lt_rpow (sub_nonneg.mpr hv) (sub_lt_sub_left huv 1) hp
  rw [nonUnifMap_apply, nonUnifMap_apply]; linarith

/-- For `0 < p`, `nonUnifMap p` is strictly monotone on `[0, 1]`. -/
theorem strictMonoOn_nonUnifMap_Icc {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (nonUnifMap p) (Set.Icc 0 1) :=
  (strictMonoOn_nonUnifMap hp).mono Set.Icc_subset_Iic_self

/-- Left inverse identity `nonUnifInverse p (nonUnifMap p u) = u` for `0 < p` and `u ≤ 1`. -/
theorem nonUnifInverse_nonUnifMap {p u : ℝ} (hp : 0 < p) (hu : u ≤ 1) :
    nonUnifInverse p (nonUnifMap p u) = u := by
  rw [nonUnifInverse_apply, nonUnifMap_apply, sub_sub_cancel,
    ← Real.rpow_mul (sub_nonneg.mpr hu), mul_one_div_cancel hp.ne', Real.rpow_one, sub_sub_cancel]

/-- Right inverse identity `nonUnifMap p (nonUnifInverse p t) = t` for `0 < p` and `t ≤ 1`. -/
theorem nonUnifMap_nonUnifInverse {p t : ℝ} (hp : 0 < p) (ht : t ≤ 1) :
    nonUnifMap p (nonUnifInverse p t) = t := by
  rw [nonUnifMap_apply, nonUnifInverse_apply, sub_sub_cancel,
    ← Real.rpow_mul (sub_nonneg.mpr ht), one_div_mul_cancel hp.ne', Real.rpow_one, sub_sub_cancel]

/-- For `0 < p`, `nonUnifMap p` is a bijection from `[0, 1]` onto `[0, 1]`. -/
theorem bijOn_nonUnifMap {p : ℝ} (hp : 0 < p) :
    Set.BijOn (nonUnifMap p) (Set.Icc 0 1) (Set.Icc 0 1) :=
  Set.InvOn.bijOn
    ⟨fun _ hu ↦ nonUnifInverse_nonUnifMap hp hu.2, fun _ ht ↦ nonUnifMap_nonUnifInverse hp ht.2⟩
    (nonUnifMap_mapsTo_Icc hp.le) (nonUnifInverse_mapsTo_Icc hp.le)

/-- Strict rightward bias: when `1 < p`, every `u ∈ (0, 1)` satisfies `u < nonUnifMap p u`. -/
theorem lt_nonUnifMap_of_mem_Ioo {p u : ℝ} (hp : 1 < p) (hu : u ∈ Set.Ioo 0 1) :
    u < nonUnifMap p u := by
  have hpow : (1 - u) ^ p < 1 - u := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hu.2) (by linarith [hu.1]) hp
  rw [nonUnifMap_apply]; linarith

/-- For `1 < p`, `nonUnifMap p` is strictly concave on `[0, 1]`. -/
theorem strictConcaveOn_nonUnifMap {p : ℝ} (hp : 1 < p) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (nonUnifMap p) := by
  refine ⟨convex_Icc 0 1, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hcvx := (strictConvexOn_rpow hp).2 (Set.mem_Ici.mpr (sub_nonneg.mpr hu.2))
    (Set.mem_Ici.mpr (sub_nonneg.mpr hv.2)) (fun heq ↦ huv (by linarith)) ha hb hab
  rw [show a • (1 - u) + b • (1 - v) = 1 - (a • u + b • v) by
    simp only [smul_eq_mul]; linarith] at hcvx
  simp only [nonUnifMap_apply, smul_eq_mul] at hcvx ⊢; linarith

private lemma preimage_nonUnifMap_Iic_inter_Icc {p t : ℝ} (hp : 0 < p) (ht : t ∈ Set.Icc 0 1) :
    (nonUnifMap p ⁻¹' Set.Iic t) ∩ Set.Icc 0 1 = Set.Icc 0 (nonUnifInverse p t) := by
  ext u; have hinv := nonUnifInverse_mapsTo_Icc hp.le ht
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
  refine ⟨fun ⟨hle, hu0, hu1⟩ ↦ ⟨hu0, ?_⟩, fun ⟨hu0, hu_inv⟩ ↦ ⟨?_, hu0, hu_inv.trans hinv.2⟩⟩
  · rw [← nonUnifMap_nonUnifInverse hp ht.2] at hle
    exact (strictMonoOn_nonUnifMap hp).le_iff_le hu1 hinv.2 |>.mp hle
  · rw [← nonUnifMap_nonUnifInverse hp ht.2]
    exact (strictMonoOn_nonUnifMap hp).monotoneOn (hu_inv.trans hinv.2) hinv.2 hu_inv

private lemma preimage_nonUnifMap_Ici_inter_Icc {p t : ℝ} (hp : 0 < p) (ht : t ∈ Set.Icc 0 1) :
    (nonUnifMap p ⁻¹' Set.Ici t) ∩ Set.Icc 0 1 = Set.Icc (nonUnifInverse p t) 1 := by
  ext u; have hinv := nonUnifInverse_mapsTo_Icc hp.le ht
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Icc]
  refine ⟨fun ⟨hle, _, hu1⟩ ↦ ⟨?_, hu1⟩, fun ⟨hinv_u, hu1⟩ ↦ ⟨?_, hinv.1.trans hinv_u, hu1⟩⟩
  · rw [← nonUnifMap_nonUnifInverse hp ht.2] at hle
    exact (strictMonoOn_nonUnifMap hp).le_iff_le hinv.2 hu1 |>.mp hle
  · rw [← nonUnifMap_nonUnifInverse hp ht.2]
    exact (strictMonoOn_nonUnifMap hp).monotoneOn hinv.2 hu1 hinv_u

/-- Pushforward CDF under the uniform law on `[0, 1]`: for `0 < p` and `t ∈ [0, 1]`,
`P(nonUnifMap p U ≤ t) = 1 - (1 - t)^(1/p)`. -/
theorem volume_restrict_Icc_preimage_nonUnifMap_Iic {p t : ℝ} (hp : 0 < p)
    (ht : t ∈ Set.Icc 0 1) :
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real (nonUnifMap p ⁻¹' Set.Iic t) =
      1 - (1 - t) ^ (1 / p) := by
  have hinv := nonUnifInverse_mapsTo_Icc hp.le ht
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply' measurableSet_Icc,
    preimage_nonUnifMap_Iic_inter_Icc hp ht, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hinv.1, nonUnifInverse_apply]

/-- Pushforward survival probability under the uniform law on `[0, 1]`: for `0 < p` and
`t ∈ [0, 1]`, `P(t ≤ nonUnifMap p U) = (1 - t)^(1/p)`. -/
theorem volume_restrict_Icc_preimage_nonUnifMap_Ici {p t : ℝ} (hp : 0 < p)
    (ht : t ∈ Set.Icc 0 1) :
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real (nonUnifMap p ⁻¹' Set.Ici t) =
      (1 - t) ^ (1 / p) := by
  have hinv := nonUnifInverse_mapsTo_Icc hp.le ht
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply' measurableSet_Icc,
    preimage_nonUnifMap_Ici_inter_Icc hp ht, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hinv.2), nonUnifInverse_apply, sub_sub_cancel]

/-- Probabilistic rightward concentration: when `1 < p`, for every `t ∈ (0, 1)`, the mapped law
places strictly more probability mass in `[t, 1]` than the uniform law on `[0, 1]`. -/
theorem volume_restrict_Icc_preimage_nonUnifMap_Ici_gt {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Ioo 0 1) :
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ici t) <
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real (nonUnifMap p ⁻¹' Set.Ici t) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hunif :
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ici t) = 1 - t := by
    have hinter : Set.Ici t ∩ Set.Icc 0 1 = Set.Icc t 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨htu, _, hu1⟩ ↦ ⟨htu, hu1⟩, fun ⟨htu, hu1⟩ ↦ ⟨htu, ht.1.le.trans htu, hu1⟩⟩
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply' measurableSet_Icc,
      hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2.le)]
  rw [hunif, volume_restrict_Icc_preimage_nonUnifMap_Ici hp_pos (Set.Ioo_subset_Icc_self ht)]
  simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
    (sub_pos.mpr ht.2) (by linarith [ht.1]) ((div_lt_one hp_pos).mpr hp)

/-- Exact expectation of `nonUnifMap p` under uniform sampling on `[0, 1]` for `0 ≤ p`:
`∫ u in (0 : ℝ)..1, nonUnifMap p u = p / (p + 1)`. -/
theorem integral_nonUnifMap_Icc {p : ℝ} (hp : 0 ≤ p) :
    ∫ u in (0 : ℝ)..1, nonUnifMap p u = p / (p + 1) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [nonUnifMap_apply]
  · have hp1 : (0 : ℝ) < p + 1 := by linarith
    let F : ℝ → ℝ := fun u ↦ u + (1 - u) ^ (p + 1) / (p + 1)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (nonUnifMap p u) u := by
      intro u _
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (p + 1)) ((p + 1) * (1 - u) ^ p) (1 - u) := by
        simpa only [add_sub_cancel_right] using
          Real.hasDerivAt_rpow_const (x := 1 - u) (p := p + 1) (Or.inr (by linarith))
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      refine ((hasDerivAt_id u).add ((hpow.comp u hsub).div_const (p + 1))).congr_deriv ?_
      rw [nonUnifMap_apply]; field_simp [hp1.ne']; ring
    have hcont : Continuous (nonUnifMap p) :=
      continuous_const.sub ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp only [F]; rw [sub_self, Real.zero_rpow hp1.ne', sub_zero, Real.one_rpow]
    field_simp [hp1.ne']; ring

/-- For `1 < p`, the expected sample location under `nonUnifMap p` strictly exceeds `1 / 2`. -/
theorem integral_nonUnifMap_Icc_gt_half {p : ℝ} (hp : 1 < p) :
    (1 / 2 : ℝ) < ∫ u in (0 : ℝ)..1, nonUnifMap p u := by
  rw [integral_nonUnifMap_Icc (zero_le_one.trans hp.le),
    div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

end NonUniformCollocation

/-! ### 3. Physics Loss Functions and Global Optimality -/

section PhysicsLosses

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order DDE residual operator `(D u)(t) = u'(t) - f(t, u(t), historySwitch h u τ t)`
used to build collocation residuals via `NeuralNetwork.physicsResidual`. -/
noncomputable def ddeDerivOperator (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E)
    (u : ℝ → E) (t : ℝ) : E :=
  deriv u t - f t (u t) (historySwitch h u τ t)

lemma ddeDerivOperator_def (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (u : ℝ → E) (t : ℝ) :
    ddeDerivOperator f τ h u t = deriv u t - f t (u t) (historySwitch h u τ t) := rfl

@[simp, grind =] lemma ddeDerivOperator_apply (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E)
    (u : ℝ → E) (t : ℝ) :
    ddeDerivOperator f τ h u t = deriv u t - f t (u t) (historySwitch h u τ t) := rfl

/-- Matching `NeuralNetwork.physicsResidual` with `f_src = 0`:
`physicsResidual (ddeDerivOperator f τ h) 0 u t = deriv u t - f t (u t) (historySwitch h u τ t)`. -/
@[grind =] theorem physicsResidual_ddeDerivOperator (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E)
    (u : ℝ → E) (t : ℝ) :
    physicsResidual (ddeDerivOperator f τ h) 0 u t =
      deriv u t - f t (u t) (historySwitch h u τ t) := by
  rw [physicsResidual_apply, Pi.zero_apply, sub_zero, ddeDerivOperator_apply]

/-- Mean-squared DDE collocation residual loss on `pts : ι → ℝ`. -/
noncomputable def ddeCollocationLoss {ι : Type*} [Fintype ι]
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ι → ℝ) (u : ℝ → E) : ℝ :=
  physicsLoss (ddeDerivOperator f τ h) 0 pts u

lemma ddeCollocationLoss_def {ι : Type*} [Fintype ι]
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ι → ℝ) (u : ℝ → E) :
    ddeCollocationLoss f τ h pts u = physicsLoss (ddeDerivOperator f τ h) 0 pts u := rfl

/-- `ddeCollocationLoss` is always nonnegative. -/
theorem ddeCollocationLoss_nonneg {ι : Type*} [Fintype ι]
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ι → ℝ) (u : ℝ → E) :
    0 ≤ ddeCollocationLoss f τ h pts u := physicsLoss_nonneg _ 0 pts u

/-- On a nonempty grid, `ddeCollocationLoss` vanishes iff the DDE residual vanishes on `pts`. -/
theorem ddeCollocationLoss_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ι → ℝ) (u : ℝ → E) :
    ddeCollocationLoss f τ h pts u = 0 ↔
      ∀ i, deriv u (pts i) = f (pts i) (u (pts i)) (historySwitch h u τ (pts i)) := by
  rw [ddeCollocationLoss_def, physicsLoss_eq_zero_iff]
  simp only [Pi.zero_apply, ddeDerivOperator_apply, sub_eq_zero]

/-- Segment-averaged DDE collocation loss across `K` segments with per-segment points `pts`. -/
noncomputable def segmentedDDECollocationLoss {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ) (u : ℝ → E) : ℝ :=
  (∑ k : Fin K, ddeCollocationLoss f τ h (pts k) u) / (K : ℝ)

lemma segmentedDDECollocationLoss_def {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ) (u : ℝ → E) :
    segmentedDDECollocationLoss f τ h pts u =
      (∑ k : Fin K, ddeCollocationLoss f τ h (pts k) u) / (K : ℝ) := rfl

/-- `segmentedDDECollocationLoss` is always nonnegative. -/
theorem segmentedDDECollocationLoss_nonneg {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ) (u : ℝ → E) :
    0 ≤ segmentedDDECollocationLoss f τ h pts u :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ ddeCollocationLoss_nonneg f τ h (pts k) u)
    (Nat.cast_nonneg K)

/-- For `K ≥ 1` and nonempty grids `ι k`, `segmentedDDECollocationLoss` vanishes iff the DDE
residual vanishes at every `(k, j)`. -/
theorem segmentedDDECollocationLoss_eq_zero_iff {K : ℕ} (hK : 0 < K)
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ) (u : ℝ → E) :
    segmentedDDECollocationLoss f τ h pts u = 0 ↔
      ∀ k j, deriv u (pts k j) = f (pts k j) (u (pts k j)) (historySwitch h u τ (pts k j)) := by
  rw [segmentedDDECollocationLoss_def, div_eq_zero_iff, or_iff_left (Nat.cast_pos.mpr hK).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ ddeCollocationLoss_nonneg f τ h (pts k) u]
  simp only [Finset.mem_univ, forall_const, ddeCollocationLoss_eq_zero_iff]

/-- When `K = 1`, `segmentedDDECollocationLoss` reduces identically to `ddeCollocationLoss`. -/
@[simp] theorem segmentedDDECollocationLoss_K_one {ι : Fin 1 → Type*} [∀ k, Fintype (ι k)]
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin 1, ι k → ℝ) (u : ℝ → E) :
    segmentedDDECollocationLoss f τ h pts u = ddeCollocationLoss f τ h (pts 0) u := by
  rw [segmentedDDECollocationLoss_def]; simp

/-- When every segment has equal collocation count `n`, `segmentedDDECollocationLoss` equals
`ddeCollocationLoss` on `Σ k : Fin K, ι k`. -/
theorem segmentedDDECollocationLoss_eq_ddeCollocationLoss_of_card_eq {K n : ℕ}
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)] (hcard : ∀ k : Fin K, Fintype.card (ι k) = n)
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ) (u : ℝ → E) :
    segmentedDDECollocationLoss f τ h pts u =
      ddeCollocationLoss f τ h (fun p : Σ k : Fin K, ι k ↦ pts p.1 p.2) u := by
  rw [segmentedDDECollocationLoss_def, ddeCollocationLoss_def, physicsLoss_def]
  simp_rw [ddeCollocationLoss_def, physicsLoss_def, hcard]
  have hcard_sigma : Fintype.card (Σ k : Fin K, ι k) = K * n := by
    rw [Fintype.card_sigma]; simp [hcard]
  rw [hcard_sigma, Fintype.sum_sigma, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (n : ℝ)]

end Operators

section HistoryLoss

/-- Mean-squared history collocation loss `L_{hist}` on `ptsHist : ιH → ℝ` against `yHist`. -/
noncomputable def historyCollocationLoss {E : Type*} [SeminormedAddCommGroup E]
    {ιH : Type*} [Fintype ιH] (yHist : ℝ → E) (ptsHist : ιH → ℝ) (u : ℝ → E) : ℝ :=
  dirichletBoundaryLoss yHist ptsHist u

lemma historyCollocationLoss_def {E : Type*} [SeminormedAddCommGroup E]
    {ιH : Type*} [Fintype ιH] (yHist : ℝ → E) (ptsHist : ιH → ℝ) (u : ℝ → E) :
    historyCollocationLoss yHist ptsHist u = dirichletBoundaryLoss yHist ptsHist u := rfl

/-- `historyCollocationLoss` is always nonnegative. -/
theorem historyCollocationLoss_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {ιH : Type*} [Fintype ιH] (yHist : ℝ → E) (ptsHist : ιH → ℝ) (u : ℝ → E) :
    0 ≤ historyCollocationLoss yHist ptsHist u := dirichletBoundaryLoss_nonneg _ _ _

/-- On a nonempty history grid in a normed space, `historyCollocationLoss` vanishes iff
`u (ptsHist i) = yHist (ptsHist i)` for all `i`. -/
theorem historyCollocationLoss_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    {ιH : Type*} [Fintype ιH] [Nonempty ιH] (yHist : ℝ → E) (ptsHist : ιH → ℝ) (u : ℝ → E) :
    historyCollocationLoss yHist ptsHist u = 0 ↔ ∀ i, u (ptsHist i) = yHist (ptsHist i) :=
  dirichletBoundaryLoss_eq_zero_iff _ _ _

/-- Whenever `ptsHist i ∈ [-τ, 0]` and `yHist (ptsHist i) = h (ptsHist i)` for all `i`,
`historyCollocationLoss` vanishes identically on `trialSolution T h N` for every `N`. -/
theorem historyCollocationLoss_trialSolution_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ιH : Type*} [Fintype ιH] (T τ : ℝ) (h yHist : ℝ → E)
    (ptsHist : ιH → ℝ) (N : ℝ → E)
    (hpts : ∀ i, ptsHist i ∈ Set.Icc (-τ) 0) (hy : ∀ i, yHist (ptsHist i) = h (ptsHist i)) :
    historyCollocationLoss yHist ptsHist (trialSolution T h N) = 0 := by
  rw [historyCollocationLoss_def, dirichletBoundaryLoss_def]
  refine boundaryLoss_eq_zero_of_exact id yHist ptsHist fun i ↦ ?_
  rw [id_eq, trialSolution_eq_history_of_nonpos T h N (hpts i).2, hy i]

end HistoryLoss

section TotalLoss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Total weighted segmented Trial-PINN loss `wDDE * L_dde + wHist * L_hist + wBC * L_bc`
evaluated on the piecewise predictor `assembledPredictor P h sub`. -/
noncomputable def totalDDEPINNLoss {T : ℝ} {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    {ιH : Type*} [Fintype ιH] (P : TimePartition T K) (wDDE wHist wBC : ℝ)
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ)
    (yHist : ℝ → E) (ptsHist : ιH → ℝ) (sub : Fin K → ℝ → E) : ℝ :=
  let u := assembledPredictor P h sub
  wDDE * segmentedDDECollocationLoss f τ h pts u +
    wHist * historyCollocationLoss yHist ptsHist u + wBC * bcLoss P sub

lemma totalDDEPINNLoss_def {T : ℝ} {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    {ιH : Type*} [Fintype ιH] (P : TimePartition T K) (wDDE wHist wBC : ℝ)
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ)
    (yHist : ℝ → E) (ptsHist : ιH → ℝ) (sub : Fin K → ℝ → E) :
    totalDDEPINNLoss P wDDE wHist wBC f τ h pts yHist ptsHist sub =
      wDDE * segmentedDDECollocationLoss f τ h pts (assembledPredictor P h sub) +
        wHist * historyCollocationLoss yHist ptsHist (assembledPredictor P h sub) +
        wBC * bcLoss P sub := rfl

/-- `totalDDEPINNLoss` is nonnegative when `0 ≤ wDDE, wHist, wBC`. -/
theorem totalDDEPINNLoss_nonneg {T : ℝ} {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    {ιH : Type*} [Fintype ιH] (P : TimePartition T K) {wDDE wHist wBC : ℝ}
    (hwd : 0 ≤ wDDE) (hwh : 0 ≤ wHist) (hwb : 0 ≤ wBC)
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ)
    (yHist : ℝ → E) (ptsHist : ιH → ℝ) (sub : Fin K → ℝ → E) :
    0 ≤ totalDDEPINNLoss P wDDE wHist wBC f τ h pts yHist ptsHist sub := by
  rw [totalDDEPINNLoss_def]
  exact add_nonneg (add_nonneg (mul_nonneg hwd (segmentedDDECollocationLoss_nonneg _ _ _ _ _))
    (mul_nonneg hwh (historyCollocationLoss_nonneg _ _ _))) (mul_nonneg hwb (bcLoss_nonneg P sub))

/-- When `K = 1`, `bcLoss` vanishes and `totalDDEPINNLoss` reduces to the non-segmented PINN
loss `wDDE * ddeCollocationLoss + wHist * historyCollocationLoss`. -/
theorem totalDDEPINNLoss_K_one {T : ℝ} {ι : Fin 1 → Type*} [∀ k, Fintype (ι k)]
    {ιH : Type*} [Fintype ιH] (P : TimePartition T 1) (wDDE wHist wBC : ℝ)
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin 1, ι k → ℝ)
    (yHist : ℝ → E) (ptsHist : ιH → ℝ) (sub : Fin 1 → ℝ → E) :
    totalDDEPINNLoss P wDDE wHist wBC f τ h pts yHist ptsHist sub =
      wDDE * ddeCollocationLoss f τ h (pts 0) (assembledPredictor P h sub) +
        wHist * historyCollocationLoss yHist ptsHist (assembledPredictor P h sub) := by
  rw [totalDDEPINNLoss_def, segmentedDDECollocationLoss_K_one, bcLoss_eq_zero_of_K_eq_one,
    mul_zero, add_zero]

/-- For `K = 1`, `totalDDEPINNLoss` equals `NeuralNetwork.pinnLoss` directly. -/
theorem totalDDEPINNLoss_K_one_eq_pinnLoss {T : ℝ} {ι : Fin 1 → Type*} [∀ k, Fintype (ι k)]
    {ιH : Type*} [Fintype ιH] (P : TimePartition T 1) (wDDE wHist wBC : ℝ)
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin 1, ι k → ℝ)
    (yHist : ℝ → E) (ptsHist : ιH → ℝ) (sub : Fin 1 → ℝ → E) :
    totalDDEPINNLoss P wDDE wHist wBC f τ h pts yHist ptsHist sub =
      pinnLoss wDDE wHist (ddeDerivOperator f τ h) 0 id yHist (pts 0) ptsHist
        (assembledPredictor P h sub) := by
  rw [totalDDEPINNLoss_K_one, ddeCollocationLoss_def, historyCollocationLoss_def,
    dirichletBoundaryLoss_def, pinnLoss_def]

/-- Non-segmented `trivialPartition` reduction for `trialSolution`. -/
theorem totalDDEPINNLoss_trivialPartition_trialSolution {T : ℝ} (hT : 0 < T)
    {ι : Fin 1 → Type*} [∀ k, Fintype (ι k)] {ιH : Type*} [Fintype ιH]
    (wDDE wHist wBC : ℝ) (f : ℝ → E → E → E) (τ : ℝ) (h N : ℝ → E)
    (pts : ∀ k : Fin 1, ι k → ℝ) (yHist : ℝ → E) (ptsHist : ιH → ℝ) :
    totalDDEPINNLoss (trivialPartition T hT) wDDE wHist wBC f τ h pts yHist ptsHist
        (fun _ ↦ trialSolution T h N) =
      wDDE * ddeCollocationLoss f τ h (pts 0) (trialSolution T h N) +
        wHist * historyCollocationLoss yHist ptsHist (trialSolution T h N) := by
  rw [totalDDEPINNLoss_K_one, assembledPredictor_trialSolution]

/-- Zero-loss characterization: for `wDDE, wHist, wBC > 0` on nonempty grids,
`totalDDEPINNLoss = 0` iff the DDE residual, history match, and interface continuity all hold. -/
theorem totalDDEPINNLoss_eq_zero_iff {T : ℝ} {K : ℕ}
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    {ιH : Type*} [Fintype ιH] [Nonempty ιH]
    (P : TimePartition T K) {wDDE wHist wBC : ℝ}
    (hwd : 0 < wDDE) (hwh : 0 < wHist) (hwb : 0 < wBC)
    (f : ℝ → E → E → E) (τ : ℝ) (h : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ)
    (yHist : ℝ → E) (ptsHist : ιH → ℝ) (sub : Fin K → ℝ → E) :
    totalDDEPINNLoss P wDDE wHist wBC f τ h pts yHist ptsHist sub = 0 ↔
      (∀ k j, deriv (assembledPredictor P h sub) (pts k j) =
        f (pts k j) (assembledPredictor P h sub (pts k j))
          (historySwitch h (assembledPredictor P h sub) τ (pts k j))) ∧
      (∀ i, assembledPredictor P h sub (ptsHist i) = yHist (ptsHist i)) ∧
      (∀ k : Fin (K - 1),
        sub ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩
            (P.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) =
          sub ⟨k.1, Nat.lt_trans (Nat.lt_succ_self k.1) (Nat.add_lt_of_lt_sub k.isLt)⟩
            (P.knots ⟨k.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩)) := by
  let u := assembledPredictor P h sub
  have h1 := mul_nonneg hwd.le (segmentedDDECollocationLoss_nonneg f τ h pts u)
  have h2 := mul_nonneg hwh.le (historyCollocationLoss_nonneg yHist ptsHist u)
  have h3 := mul_nonneg hwb.le (bcLoss_nonneg P sub)
  rw [totalDDEPINNLoss_def]
  change wDDE * segmentedDDECollocationLoss f τ h pts u +
      wHist * historyCollocationLoss yHist ptsHist u + wBC * bcLoss P sub = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3, add_eq_zero_iff_of_nonneg h1 h2,
    mul_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right hwd.ne', or_iff_right hwh.ne',
    or_iff_right hwb.ne', segmentedDDECollocationLoss_eq_zero_iff P.K_pos,
    historyCollocationLoss_eq_zero_iff, bcLoss_eq_zero_iff, and_assoc]

private lemma assembledPredictor_eqOn_Ioo_const {T : ℝ} {K : ℕ} {E : Type*}
    (P : TimePartition T K) (h u : ℝ → E) :
    Set.EqOn (assembledPredictor P h (fun _ ↦ u)) u (Set.Ioo 0 T) := by
  intro t ht
  rw [assembledPredictor_def, ite_eq_right (not_le.mpr ht.1)]; dsimp only; split_ifs <;> rfl

/-- Any `ODE.IsConstantDelaySolOn τ T f h u` (`0 ≤ τ`) replicated across every segment achieves
zero `totalDDEPINNLoss` when `pts k j ∈ (0, T)` and `ptsHist i ∈ [-τ, 0]` matching `yHist`. -/
theorem totalDDEPINNLoss_eq_zero_of_isConstantDelaySolOn {T τ : ℝ} {K : ℕ}
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)] {ιH : Type*} [Fintype ιH]
    (P : TimePartition T K) (wDDE wHist wBC : ℝ) (hτ : 0 ≤ τ)
    (f : ℝ → E → E → E) (h u : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ)
    (yHist : ℝ → E) (ptsHist : ιH → ℝ) (hu : ODE.IsConstantDelaySolOn τ T f h u)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo 0 T) (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-τ) 0)
    (hy : ∀ i, yHist (ptsHist i) = h (ptsHist i)) :
    totalDDEPINNLoss P wDDE wHist wBC f τ h pts yHist ptsHist (fun _ ↦ u) = 0 := by
  let uAsm := assembledPredictor P h (fun _ ↦ u)
  have hseg : segmentedDDECollocationLoss f τ h pts uAsm = 0 := by
    rw [segmentedDDECollocationLoss_def]
    have hzero : ∀ k : Fin K, ddeCollocationLoss f τ h (pts k) uAsm = 0 := by
      intro k; rw [ddeCollocationLoss_def]
      refine physicsLoss_eq_zero_of_exact (ddeDerivOperator f τ h) 0 (pts k) fun j ↦ ?_
      have htj := hpts k j
      have hderiv : HasDerivAt uAsm (f (pts k j) (u (pts k j)) (u (pts k j - τ))) (pts k j) :=
        (hu.hasDerivAt htj).congr_of_eventuallyEq (Filter.eventually_of_mem
          (Ioo_mem_nhds htj.1 htj.2) fun _ hs ↦ assembledPredictor_eqOn_Ioo_const P h u hs)
      have hdel_eq : historySwitch h uAsm τ (pts k j) = u (pts k j - τ) := by
        by_cases htle : pts k j ≤ τ
        · rw [historySwitch_eq_history h uAsm htle]
          exact (hu.eqOn ⟨by linarith [htj.1], by linarith⟩).symm
        · have hτlt := lt_of_not_ge htle
          rw [historySwitch_eq_state h uAsm hτlt]
          exact assembledPredictor_eqOn_Ioo_const P h u ⟨sub_pos.mpr hτlt, by linarith [htj.2, hτ]⟩
      have hu_eq : uAsm (pts k j) = u (pts k j) := assembledPredictor_eqOn_Ioo_const P h u htj
      rw [Pi.zero_apply, ddeDerivOperator_apply, hderiv.deriv, hu_eq, hdel_eq, sub_self]
    simp [hzero]
  have hhist : historyCollocationLoss yHist ptsHist uAsm = 0 := by
    rw [historyCollocationLoss_def, dirichletBoundaryLoss_def]
    refine boundaryLoss_eq_zero_of_exact id yHist ptsHist fun i ↦ ?_
    dsimp only [uAsm]; rw [id_eq, assembledPredictor_eq_history_of_nonpos P h _ (hptsH i).2, hy i]
  have hbc : bcLoss P (fun _ ↦ u) = 0 := by rw [bcLoss_def]; simp
  rw [totalDDEPINNLoss_def]
  change wDDE * segmentedDDECollocationLoss f τ h pts uAsm +
      wHist * historyCollocationLoss yHist ptsHist uAsm + wBC * bcLoss P (fun _ ↦ u) = 0
  rw [hseg, hhist, hbc]; ring

/-- **Global optimality of exact DDE solutions**: for `wDDE, wHist, wBC ≥ 0` and `0 ≤ τ`, any
`ODE.IsConstantDelaySolOn τ T f h u` replicated across segments achieves `totalDDEPINNLoss = 0` and
is a global minimizer (`IsMinOn ... Set.univ`) over all `sub : Fin K → ℝ → E`. -/
theorem isMinOn_totalDDEPINNLoss_of_isConstantDelaySolOn {T τ : ℝ} {K : ℕ}
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)] {ιH : Type*} [Fintype ιH]
    (P : TimePartition T K) {wDDE wHist wBC : ℝ}
    (hwd : 0 ≤ wDDE) (hwh : 0 ≤ wHist) (hwb : 0 ≤ wBC) (hτ : 0 ≤ τ)
    (f : ℝ → E → E → E) (h u : ℝ → E) (pts : ∀ k : Fin K, ι k → ℝ)
    (yHist : ℝ → E) (ptsHist : ιH → ℝ) (hu : ODE.IsConstantDelaySolOn τ T f h u)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo 0 T) (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-τ) 0)
    (hy : ∀ i, yHist (ptsHist i) = h (ptsHist i)) :
    IsMinOn (totalDDEPINNLoss P wDDE wHist wBC f τ h pts yHist ptsHist) Set.univ
      (fun _ ↦ u) := by
  intro sub _
  rw [totalDDEPINNLoss_eq_zero_of_isConstantDelaySolOn P wDDE wHist wBC hτ f h u pts
    yHist ptsHist hu hpts hptsH hy]
  exact totalDDEPINNLoss_nonneg P hwd hwh hwb f τ h pts yHist ptsHist sub

/-- Non-vacuity witness on `[0, 1]` with `K = 2` and `τ = 1` for `u'(t) = 2 * t * u(t - 1)`. -/
theorem exists_isMinOn_totalDDEPINNLoss_witness :
    ∃ (P : TimePartition 1 2) (f : ℝ → ℝ → ℝ → ℝ) (h u : ℝ → ℝ)
      (pts : Fin 2 → Fin 1 → ℝ) (ptsHist : Fin 1 → ℝ) (subBad : Fin 2 → ℝ → ℝ),
      totalDDEPINNLoss P 2.5 1 2 f 1 h pts h ptsHist (fun _ ↦ u) = 0 ∧
      IsMinOn (totalDDEPINNLoss P 2.5 1 2 f 1 h pts h ptsHist) Set.univ (fun _ ↦ u) ∧
      0 < totalDDEPINNLoss P 2.5 1 2 f 1 h pts h ptsHist subBad := by
  let P := uniformPartition 1 2 one_pos (by norm_num)
  let f : ℝ → ℝ → ℝ → ℝ := fun t _ v ↦ 2 * t * v
  let h : ℝ → ℝ := fun _ ↦ 1
  let u : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 else 1 + t ^ 2
  let pts : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  let ptsHist : Fin 1 → ℝ := fun _ ↦ (-1 / 2 : ℝ)
  let subBad : Fin 2 → ℝ → ℝ := fun k t ↦ if k = 0 then u t else u t + 1
  have hcont : ContinuousOn u (Set.Icc (-1) 1) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
    refine ((continuousOn_const (c := (1 : ℝ))).congr
      fun _ ht ↦ by simp [u, ht.2]).union_of_isClosed
      ((Continuous.continuousOn (f := fun t : ℝ ↦ 1 + t ^ 2) (by fun_prop)).congr fun _ ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> simp [u, *]) isClosed_Icc isClosed_Icc
  have hu_sol : ODE.IsConstantDelaySolOn 1 1 f h u := by
    refine ⟨fun t ht ↦ by simp [u, h, ht.2], hcont, fun t ht ↦ ?_⟩
    have hdel : u (t - 1) = 1 := by simp [u, show t - 1 ≤ 0 by linarith [ht.2]]
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa [sq, two_mul] using (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_add 1)
    have hres : HasDerivWithinAt u (2 * t) (Set.Icc 0 1) t := by
      refine hd.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [u, not_le.mpr ht.1])
      rcases eq_or_lt_of_le hs.1 with rfl | hs0 <;> simp [u, *]
    simpa [f, hdel] using hres
  have hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 1 := fun k _ ↦ by fin_cases k <;> norm_num [pts]
  have hptsH : ∀ i, ptsHist i ∈ Set.Icc (-1 : ℝ) 0 := fun _ ↦ by norm_num [ptsHist]
  have hzero := totalDDEPINNLoss_eq_zero_of_isConstantDelaySolOn P 2.5 1 2 zero_le_one f h u
    pts h ptsHist hu_sol hpts hptsH fun _ ↦ rfl
  have hmin := isMinOn_totalDDEPINNLoss_of_isConstantDelaySolOn P
    (by norm_num : (0 : ℝ) ≤ 2.5) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
    zero_le_one f h u pts h ptsHist hu_sol hpts hptsH fun _ ↦ rfl
  have hbad_bc : 0 < bcLoss P subBad := by
    rw [bcLoss_def]; simp only [Nat.reduceSub, Fin.sum_univ_one, Fin.val_zero, zero_add]
    change 0 < ‖subBad 1 (P.knots 1) - subBad 0 (P.knots 1)‖ ^ 2
    have hne : subBad 1 (P.knots 1) - subBad 0 (P.knots 1) = 1 := by simp [subBad]
    rw [hne]; norm_num
  have hbad_pos : 0 < totalDDEPINNLoss P 2.5 1 2 f 1 h pts h ptsHist subBad := by
    rw [totalDDEPINNLoss_def]
    have hd_nn : 0 ≤ 2.5 * segmentedDDECollocationLoss f 1 h pts (assembledPredictor P h subBad) :=
      mul_nonneg (by norm_num) (segmentedDDECollocationLoss_nonneg f 1 h pts _)
    have hh_nn : 0 ≤ 1 * historyCollocationLoss h ptsHist (assembledPredictor P h subBad) :=
      mul_nonneg (by norm_num) (historyCollocationLoss_nonneg h ptsHist _)
    linarith
  exact ⟨P, f, h, u, pts, ptsHist, subBad, hzero, hmin, hbad_pos⟩

end TotalLoss

end PhysicsLosses

/-! ### 4. Evaluation Metrics (MAE, RMSE, Multi-Output RMSE) -/

section EvaluationMetrics

section SingleOutput

variable {ι : Type*} [Fintype ι]

/-- Mean absolute error `(∑ i, |yPred i - yRef i|) / |ι|` on a finite grid. -/
noncomputable def ddeMAE (yPred yRef : ι → ℝ) : ℝ := meanAbsError yPred yRef

lemma ddeMAE_def (yPred yRef : ι → ℝ) : ddeMAE yPred yRef = meanAbsError yPred yRef := rfl

/-- Root mean squared error `√((∑ i, (yPred i - yRef i)^2) / |ι|)` on a finite grid. -/
noncomputable def ddeRMSE (yPred yRef : ι → ℝ) : ℝ :=
  NumericalAnalysis.rootMeanSquareError yPred yRef

lemma ddeRMSE_def (yPred yRef : ι → ℝ) :
    ddeRMSE yPred yRef = NumericalAnalysis.rootMeanSquareError yPred yRef := rfl

/-- `ddeMAE` is always nonnegative. -/
theorem ddeMAE_nonneg (yPred yRef : ι → ℝ) : 0 ≤ ddeMAE yPred yRef := meanAbsError_nonneg _ _

/-- Reflexivity of `ddeMAE`: `ddeMAE y y = 0`. -/
@[simp, grind =] theorem ddeMAE_self (y : ι → ℝ) : ddeMAE y y = 0 := meanAbsError_self y

/-- Symmetry of `ddeMAE`: `ddeMAE yPred yRef = ddeMAE yRef yPred`. -/
theorem ddeMAE_comm (yPred yRef : ι → ℝ) : ddeMAE yPred yRef = ddeMAE yRef yPred :=
  meanAbsError_comm _ _

/-- Triangle inequality for `ddeMAE`. -/
theorem ddeMAE_triangle (u v w : ι → ℝ) : ddeMAE u w ≤ ddeMAE u v + ddeMAE v w :=
  meanAbsError_triangle u v w

/-- Definiteness of `ddeMAE`: on a finite grid, `ddeMAE yPred yRef = 0` iff `yPred = yRef`. -/
theorem ddeMAE_eq_zero_iff (yPred yRef : ι → ℝ) : ddeMAE yPred yRef = 0 ↔ yPred = yRef :=
  meanAbsError_eq_zero_iff _ _

/-- `ddeRMSE` is always nonnegative. -/
theorem ddeRMSE_nonneg (yPred yRef : ι → ℝ) : 0 ≤ ddeRMSE yPred yRef :=
  NumericalAnalysis.rootMeanSquareError_nonneg _ _

/-- Reflexivity of `ddeRMSE`: `ddeRMSE y y = 0`. -/
@[simp, grind =] theorem ddeRMSE_self (y : ι → ℝ) : ddeRMSE y y = 0 :=
  NumericalAnalysis.rootMeanSquareError_self y

/-- Symmetry of `ddeRMSE`: `ddeRMSE yPred yRef = ddeRMSE yRef yPred`. -/
theorem ddeRMSE_comm (yPred yRef : ι → ℝ) : ddeRMSE yPred yRef = ddeRMSE yRef yPred :=
  NumericalAnalysis.rootMeanSquareError_comm _ _

/-- Triangle inequality for `ddeRMSE`. -/
theorem ddeRMSE_triangle (u v w : ι → ℝ) : ddeRMSE u w ≤ ddeRMSE u v + ddeRMSE v w :=
  NumericalAnalysis.rootMeanSquareError_triangle u v w

/-- Definiteness of `ddeRMSE`: on a finite grid, `ddeRMSE yPred yRef = 0` iff `yPred = yRef`. -/
theorem ddeRMSE_eq_zero_iff (yPred yRef : ι → ℝ) : ddeRMSE yPred yRef = 0 ↔ yPred = yRef :=
  NumericalAnalysis.rootMeanSquareError_eq_zero_iff _ _

/-- Cauchy–Schwarz comparison on a nonempty finite grid: `ddeMAE ≤ ddeRMSE`. -/
theorem ddeMAE_le_ddeRMSE [Nonempty ι] (yPred yRef : ι → ℝ) :
    ddeMAE yPred yRef ≤ ddeRMSE yPred yRef := meanAbsError_le_rootMeanSquareError _ _

end SingleOutput

section MultiOutput

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Multi-output overall RMSE across `ι` grid points and `κ` state coordinates. -/
noncomputable def ddeMultiRMSE (yPred yRef : ι → κ → ℝ) : ℝ := overallRootMeanSquareError yPred yRef

lemma ddeMultiRMSE_def (yPred yRef : ι → κ → ℝ) :
    ddeMultiRMSE yPred yRef = overallRootMeanSquareError yPred yRef := rfl

/-- `ddeMultiRMSE` is always nonnegative. -/
theorem ddeMultiRMSE_nonneg (yPred yRef : ι → κ → ℝ) : 0 ≤ ddeMultiRMSE yPred yRef :=
  overallRootMeanSquareError_nonneg _ _

/-- Reflexivity of `ddeMultiRMSE`: `ddeMultiRMSE y y = 0`. -/
@[simp, grind =] theorem ddeMultiRMSE_self (y : ι → κ → ℝ) : ddeMultiRMSE y y = 0 :=
  overallRootMeanSquareError_self y

/-- Symmetry of `ddeMultiRMSE`. -/
theorem ddeMultiRMSE_comm (yPred yRef : ι → κ → ℝ) :
    ddeMultiRMSE yPred yRef = ddeMultiRMSE yRef yPred := overallRootMeanSquareError_comm _ _

/-- Triangle inequality for `ddeMultiRMSE`. -/
theorem ddeMultiRMSE_triangle (u v w : ι → κ → ℝ) :
    ddeMultiRMSE u w ≤ ddeMultiRMSE u v + ddeMultiRMSE v w :=
  overallRootMeanSquareError_triangle u v w

/-- Definiteness of `ddeMultiRMSE`: `ddeMultiRMSE yPred yRef = 0` iff `yPred = yRef`. -/
theorem ddeMultiRMSE_eq_zero_iff (yPred yRef : ι → κ → ℝ) :
    ddeMultiRMSE yPred yRef = 0 ↔ yPred = yRef := overallRootMeanSquareError_eq_zero_iff _ _

/-- Coordinatewise mean-square decomposition: `ddeMultiRMSE yPred yRef ^ 2` equals the average of
squared per-coordinate RMSEs `ddeRMSE (fun i ↦ yPred i j) (fun i ↦ yRef i j) ^ 2`. -/
theorem ddeMultiRMSE_sq_eq_mean_sq (yPred yRef : ι → κ → ℝ) :
    ddeMultiRMSE yPred yRef ^ 2 =
      (∑ j : κ, ddeRMSE (fun i ↦ yPred i j) (fun i ↦ yRef i j) ^ 2) / (Fintype.card κ : ℝ) := by
  rw [ddeMultiRMSE_def]
  simpa only [ddeRMSE_def] using overallRootMeanSquareError_sq_eq_mean_sq yPred yRef

/-- Double-sum formula for `ddeMultiRMSE`:
`√((∑ i, ∑ j, (yPred i j - yRef i j)^2) / (|ι| * |κ|))`. -/
theorem ddeMultiRMSE_eq_sqrt_double_sum (yPred yRef : ι → κ → ℝ) :
    ddeMultiRMSE yPred yRef =
      Real.sqrt ((∑ i : ι, ∑ j : κ, (yPred i j - yRef i j) ^ 2) /
        ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) :=
  overallRootMeanSquareError_eq_sqrt_double_sum _ _

end MultiOutput

section MetricWitnesses

private def witnessPredFin4 : Fin 4 → ℝ := ![1, 3, 2, 4]
private def witnessRefFin4 : Fin 4 → ℝ := ![1, 1, 2, 0]

/-- Concrete 4-point grid witness: for `yPred = ![1, 3, 2, 4]` and `yRef = ![1, 1, 2, 0]`,
`ddeMAE = 3 / 2` and `ddeRMSE = √5`, demonstrating `0 < ddeMAE < ddeRMSE`. -/
theorem exists_ddeMetrics_finFour_witness :
    ∃ yPred yRef : Fin 4 → ℝ,
      ddeMAE yPred yRef = 3 / 2 ∧ ddeRMSE yPred yRef = Real.sqrt 5 ∧
      0 < ddeMAE yPred yRef ∧ ddeMAE yPred yRef < ddeRMSE yPred yRef := by
  have hmae : ddeMAE witnessPredFin4 witnessRefFin4 = 3 / 2 := by
    rw [ddeMAE_def, meanAbsError_def, Fin.sum_univ_four]; norm_num [witnessPredFin4, witnessRefFin4]
  have hrmse : ddeRMSE witnessPredFin4 witnessRefFin4 = Real.sqrt 5 := by
    rw [ddeRMSE_def, NumericalAnalysis.rootMeanSquareError_def, Fin.sum_univ_four]
    norm_num [witnessPredFin4, witnessRefFin4]
  refine ⟨witnessPredFin4, witnessRefFin4, hmae, hrmse, by linarith, ?_⟩
  rw [hmae, hrmse]; exact Real.lt_sqrt_of_sq_lt (by norm_num)

private def witnessCoupledPred : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 3 else 4)

private def witnessCoupledRef : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 else 4)

/-- Concrete 2-output, 2-point witness for `ddeMultiRMSE`: `ddeMultiRMSE = √2` and
`ddeMultiRMSE ^ 2 = 2`. -/
theorem exists_ddeMultiRMSE_finTwo_witness :
    ∃ yPred yRef : Fin 2 → Fin 2 → ℝ,
      ddeMultiRMSE yPred yRef = Real.sqrt 2 ∧ ddeMultiRMSE yPred yRef ^ 2 = 2 := by
  have hval : ddeMultiRMSE witnessCoupledPred witnessCoupledRef = Real.sqrt 2 := by
    rw [ddeMultiRMSE_eq_sqrt_double_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [witnessCoupledPred, witnessCoupledRef]
  refine ⟨witnessCoupledPred, witnessCoupledRef, hval, ?_⟩
  rw [hval, Real.sq_sqrt (by norm_num)]

end MetricWitnesses

end EvaluationMetrics

end SegmentedTrialPINN
