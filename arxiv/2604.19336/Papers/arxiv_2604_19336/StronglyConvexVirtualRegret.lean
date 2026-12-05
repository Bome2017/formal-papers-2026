module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harekrushna Sahu, Pratik Jawanpuria, Pranay
   Sharma, "FedSEA: Achieving Benefit of Parallelization in Federated Online Learning",
   arXiv:2604.19336 (v1), https://arxiv.org/abs/2604.19336v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_19336.Algorithm
public import Papers.arxiv_2604_19336.IntermediateLemmas

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2604_19336.StochasticPreliminaries
import TauCeti.Analysis.Convex.Strong

/-!
# Consensus Error and Virtual Regret for Smooth Strongly Convex FedSEA

Formalizes the time-varying consensus error bound and the logarithmic virtual centralized regret
analysis of `FedSEA` in the smooth strongly convex setting (Section 4.3 of the source paper):

* `Papers.arxiv_2604_19336.thresholdTimeStronglyConvex` and
  `Papers.arxiv_2604_19336.earlyRoundPenaltyStronglyConvex`: threshold round $t_0$ and
  initial-phase accumulated penalty $E_{1:t_0-1}$.
* `Papers.arxiv_2604_19336.consensus_error_var_step`: time-varying step-size consensus error
  bound (`\label{lemma:bound of V_t with eta_t}`, Equation `(21)`).
* `Papers.arxiv_2604_19336.one_step_regret_stronglyConvex`: one-step strongly convex virtual
  progress inequality (`\label{eq:one_step_regret}`, Equation `(23)`).
* `Papers.arxiv_2604_19336.sum_consensusError_shifted_le`: shifted decaying step-size consensus
  drift bound.
* `Papers.arxiv_2604_19336.virtual_regret_stronglyConvex`: $\mathcal{O}(\log T)$ virtual
  centralized regret bound under shifted decaying step sizes
  $\eta_t = \frac{2}{\mu(t + s + 1)}$ (`\label{lemma:optimization error with strong convex}`,
  Equation `(22)`).

## Source correspondence

Corresponds to Section 4.3 (`\label{lemma:bound of V_t with eta_t}`,
Equations `(21)`–`(23)`) of `main.tex` (`arXiv:2604.19336v1`).

## Formalization Notes

See `README.md#formalization-notes` for the shifted step-size initialization
$\eta_t = \frac{2}{\mu(t + s + 1)}$ ensuring $\eta_t \le \frac{1}{4L(\tau - 1)}$ from round $0$.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_19336

section ThresholdAndPenalty

/-- Threshold round `t_0` after which the decaying step-size feedback coefficient on instantaneous
suboptimality is at most `1 / 2`. -/
def thresholdTimeStronglyConvex (L μ : ℝ) (τ : ℕ) : ℕ :=
  Nat.ceil (16 * L / μ + 24 * L * Real.sqrt (L / μ) * ((τ : ℝ) - 1) / μ)

/-- Defining formula for `Papers.arxiv_2604_19336.thresholdTimeStronglyConvex`. -/
theorem thresholdTimeStronglyConvex_def (L μ : ℝ) (τ : ℕ) :
    thresholdTimeStronglyConvex L μ τ =
      Nat.ceil (16 * L / μ + 24 * L * Real.sqrt (L / μ) * ((τ : ℝ) - 1) / μ) := rfl

/-- Finite initial-phase accumulated error over rounds `t` with `t + s + 1 < t_0` against
comparator `xStar`. -/
def earlyRoundPenaltyStronglyConvex {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ξ] {M : ℕ} (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (L μ : ℝ) (s T : ℕ) (xStar : E) : ℝ :=
  let P := seaProductMeasure M D
  let xClient := fedSeaClientIter gradF η τ x₁ (fun t m ω ↦ ω (t, m))
  let xVirtual := fedSeaVirtualIter xClient
  let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
  ∑ t ∈ (Finset.range T).filter (fun t ↦ t + s + 1 < thresholdTimeStronglyConvex L μ τ),
    (8 * L / (μ * ((t : ℝ) + s + 1)) +
      288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + s + 1) ^ 2)) *
      ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P

/-- Defining formula for `Papers.arxiv_2604_19336.earlyRoundPenaltyStronglyConvex`. -/
theorem earlyRoundPenaltyStronglyConvex_def {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ξ] {M : ℕ} (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (L μ : ℝ) (s T : ℕ) (xStar : E) :
    earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar =
      let P := seaProductMeasure M D
      let xClient := fedSeaClientIter gradF η τ x₁ (fun t m ω ↦ ω (t, m))
      let xVirtual := fedSeaVirtualIter xClient
      let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
      ∑ t ∈ (Finset.range T).filter (fun t ↦ t + s + 1 < thresholdTimeStronglyConvex L μ τ),
        (8 * L / (μ * ((t : ℝ) + s + 1)) +
          288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + s + 1) ^ 2)) *
          ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P := rfl

end ThresholdAndPenalty

section ElementaryBounds

private lemma harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ t ∈ Finset.range N, (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
    have h1 : (1 : ℝ) - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
      field_simp [hk_pos.ne', hk1_pos.ne']
      ring
    have h2 : Real.log (((k : ℝ) + 1) / (k : ℝ)) = Real.log ((k : ℝ) + 1) - Real.log k :=
      Real.log_div hk1_pos.ne' hk_pos.ne'
    rw [h1, h2] at hlog
    push_cast
    linarith

private lemma inv_sq_sum_succ_le_two_sub (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), (1 : ℝ) / ((t : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiff : (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
      rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (sq_pos_of_pos hk2)
        (mul_pos hk1 hk2)]
      nlinarith
    have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
    have hcast2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hcast1, hcast2]
    linarith

private lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 ≤ 2 := by
  cases N with
  | zero =>
    norm_num
  | succ n =>
    have h := inv_sq_sum_succ_le_two_sub n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

private lemma sum_weighted_le_max_mul_one_add_log {g : ℕ → ℝ} {Mval : ℝ} (hM_nn : 0 ≤ Mval)
    {T : ℕ} (hg : ∀ t ∈ Finset.range T, g t ≤ Mval) (s : ℕ) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) * g t ≤
      Mval * (1 + Real.log T) := by
  calc ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) * g t
      ≤ ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) * Mval := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        have hle : (t : ℝ) + 1 ≤ (t : ℝ) + (s : ℝ) + 1 := by linarith
        have hinv : (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) :=
          one_div_le_one_div_of_le hpos hle
        have h1 : (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) * g t ≤
            (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) * Mval :=
          mul_le_mul_of_nonneg_left (hg t ht) (by positivity)
        have h2 : (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) * Mval ≤
            (1 : ℝ) / ((t : ℝ) + 1) * Mval :=
          mul_le_mul_of_nonneg_right hinv hM_nn
        linarith
    _ = (∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1)) * Mval := by
        rw [← Finset.sum_mul]
    _ ≤ (1 + Real.log T) * Mval :=
        mul_le_mul_of_nonneg_right (harmonic_sum_le_one_add_log hT) hM_nn
    _ = Mval * (1 + Real.log T) := mul_comm _ _

private lemma sum_inv_sq_weighted_le {g : ℕ → ℝ} {Mval : ℝ} (hM_nn : 0 ≤ Mval)
    {T : ℕ} (hg : ∀ t ∈ Finset.range T, g t ≤ Mval) (s : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ^ 2 * g t ≤ 2 * Mval := by
  calc ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ^ 2 * g t
      ≤ ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 * Mval := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hpos : (0 : ℝ) < ((t : ℝ) + 1) ^ 2 := by positivity
        have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        have hle : ((t : ℝ) + 1) ^ 2 ≤ ((t : ℝ) + (s : ℝ) + 1) ^ 2 := by nlinarith
        have hinv : (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ^ 2 ≤ 1 / ((t : ℝ) + 1) ^ 2 :=
          one_div_le_one_div_of_le hpos hle
        have h1 : (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ^ 2 * g t ≤
            (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ^ 2 * Mval :=
          mul_le_mul_of_nonneg_left (hg t ht) (by positivity)
        have h2 : (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ^ 2 * Mval ≤
            (1 : ℝ) / ((t : ℝ) + 1) ^ 2 * Mval :=
          mul_le_mul_of_nonneg_right hinv hM_nn
        linarith
    _ = (∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ^ 2) * Mval := by
        rw [← Finset.sum_mul]
    _ ≤ 2 * Mval := mul_le_mul_of_nonneg_right (inv_sq_sum_le_two T) hM_nn

private lemma sum_step_sq_le {μ : ℝ} (hμ : 0 < μ) (s T : ℕ) :
    ∑ t ∈ Finset.range T, (2 / (μ * ((t : ℝ) + (s : ℝ) + 1))) ^ 2 ≤ 8 / μ ^ 2 := by
  have heq : ∑ t ∈ Finset.range T, (2 / (μ * ((t : ℝ) + (s : ℝ) + 1))) ^ 2 =
      (4 / μ ^ 2) * ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hden : (t : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hμ.ne', hden]
    ring
  rw [heq]
  have h1 := sum_inv_sq_weighted_le (g := fun _ ↦ (1 : ℝ)) zero_le_one
    (fun _ _ ↦ le_rfl) s (T := T)
  simp only [mul_one] at h1
  have h4 : (0 : ℝ) ≤ 4 / μ ^ 2 := by positivity
  calc (4 / μ ^ 2) * ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ^ 2
      ≤ (4 / μ ^ 2) * 2 := mul_le_mul_of_nonneg_left h1 h4
    _ = 8 / μ ^ 2 := by ring

private lemma thresholdTimeStronglyConvex_spec {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ)
    (τ : ℕ) (hτ : 1 ≤ τ) {n : ℕ} (hn : max 1 (thresholdTimeStronglyConvex L μ τ) ≤ n) :
    4 * L / (μ * (n : ℝ)) +
      144 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hceil : 16 * L / μ + 24 * L * Real.sqrt (L / μ) * ((τ : ℝ) - 1) / μ ≤ (n : ℝ) :=
    (Nat.le_of_ceil_le ((le_max_right 1 _).trans hn)).trans' le_rfl
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hterm1_nn : 0 ≤ 16 * L / μ := by positivity
  have hterm2_nn : 0 ≤ 24 * L * Real.sqrt (L / μ) * ((τ : ℝ) - 1) / μ := by positivity
  have hpart1 : 4 * L / (μ * (n : ℝ)) ≤ 1 / 4 := by
    have h16 : 16 * L / μ ≤ (n : ℝ) := by linarith
    have hmul : 16 * L ≤ μ * (n : ℝ) := by linarith [(div_le_iff₀ hμ).mp h16]
    rw [div_le_div_iff₀ (mul_pos hμ hn_pos) (by norm_num)]
    linarith
  have hpart2 : 144 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * (n : ℝ) ^ 2) ≤ 1 / 4 := by
    have h24 : 24 * L * Real.sqrt (L / μ) * ((τ : ℝ) - 1) / μ ≤ (n : ℝ) := by linarith
    have hsq : (24 * L * Real.sqrt (L / μ) * ((τ : ℝ) - 1) / μ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) h24
    have hsqrt : Real.sqrt (L / μ) ^ 2 = L / μ := Real.sq_sqrt (div_nonneg hL hμ.le)
    have h576 : 576 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3 ≤ (n : ℝ) ^ 2 := by
      have hid : (24 * L * Real.sqrt (L / μ) * ((τ : ℝ) - 1) / μ) ^ 2 =
          576 * L ^ 2 * (Real.sqrt (L / μ) ^ 2) * ((τ : ℝ) - 1) ^ 2 / μ ^ 2 := by ring
      rw [hid, hsqrt] at hsq
      convert hsq using 1
      field_simp [hμ.ne']
    have hmul : 576 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 ≤ μ ^ 3 * (n : ℝ) ^ 2 := by
      linarith [(div_le_iff₀ (pow_pos hμ 3)).mp h576]
    rw [div_le_div_iff₀ (mul_pos (pow_pos hμ 3) (sq_pos_of_pos hn_pos)) (by norm_num)]
    linarith
  linarith

private lemma step_size_pos_and_bound {L μ : ℝ} (hμ : 0 < μ) {τ : ℕ}
    (s : ℕ) (hs : 8 * L * ((τ : ℝ) - 1) ≤ μ * ((s : ℝ) + 1)) (t : ℕ) :
    let ηt := 2 / (μ * ((t : ℝ) + (s : ℝ) + 1))
    0 < ηt ∧ 4 * L * ((τ : ℝ) - 1) * ηt ≤ 1 := by
  intro ηt
  have hden : 0 < μ * ((t : ℝ) + (s : ℝ) + 1) := by positivity
  refine ⟨div_pos zero_lt_two hden, ?_⟩
  have hle : 8 * L * ((τ : ℝ) - 1) ≤ μ * ((t : ℝ) + (s : ℝ) + 1) := by
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have heq : 4 * L * ((τ : ℝ) - 1) * ηt =
      (8 * L * ((τ : ℝ) - 1)) / (μ * ((t : ℝ) + (s : ℝ) + 1)) := by
    dsimp [ηt]
    ring
  rw [heq, div_le_one hden]
  exact hle

private lemma antitone_telescoping_le {w a d : ℕ → ℝ} {T₁ T : ℕ} (hT : T₁ < T)
    (hw_nn : ∀ t ∈ Finset.Ico T₁ T, 0 ≤ w t)
    (hw_anti : ∀ t ∈ Finset.Ico T₁ T, t + 1 < T → w (t + 1) ≤ w t)
    (ha_nn : ∀ t, 0 ≤ a t) (hd_nn : ∀ t, 0 ≤ d t) :
    ∑ t ∈ Finset.Ico T₁ T, (w t * a t * d t - w t * a (t + 1) * d (t + 1)) ≤
      w T₁ * a T₁ * d T₁ := by
  have hstrong : ∀ N, T₁ + 1 ≤ N →
      (∀ t ∈ Finset.Ico T₁ N, 0 ≤ w t) →
      (∀ t ∈ Finset.Ico T₁ N, t + 1 < N → w (t + 1) ≤ w t) →
      ∑ t ∈ Finset.Ico T₁ N, (w t * a t * d t - w t * a (t + 1) * d (t + 1)) ≤
        w T₁ * a T₁ * d T₁ - w (N - 1) * a N * d N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _ _
      simp
    | succ k hk ih =>
      intro hwnn hwanti
      rw [Finset.sum_Ico_succ_top (by omega)]
      have ih' := ih
        (fun t ht ↦ hwnn t (Finset.Ico_subset_Ico_right (Nat.le_succ k) ht))
        (fun t ht hlt ↦ hwanti t (Finset.Ico_subset_Ico_right (Nat.le_succ k) ht) (by omega))
      have hk_mem : k - 1 ∈ Finset.Ico T₁ (k + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hk_anti : w k ≤ w (k - 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hwanti (k - 1) hk_mem (by omega)
      have had_nn : 0 ≤ a k * d k := mul_nonneg (ha_nn k) (hd_nn k)
      have hcross : 0 ≤ (w (k - 1) - w k) * (a k * d k) :=
        mul_nonneg (sub_nonneg.mpr hk_anti) had_nn
      rw [Nat.add_sub_cancel]
      linarith
  have hres := hstrong T hT hw_nn hw_anti
  have hlast_nn : 0 ≤ w (T - 1) * a T * d T :=
    mul_nonneg (mul_nonneg (hw_nn (T - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (ha_nn T)) (hd_nn T)
  linarith

end ElementaryBounds

section StronglyConvexVirtual

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma pointwise_stronglyConvex_inner_le {L μ : ℝ} (hμ : 0 < μ) {X : Set E}
    {fLoc : E → ℝ} {gLoc : E → E} (hstrong : StrongConvexOn X μ fLoc)
    (hsmooth : TauCeti.HasLipschitzGrad L fLoc gLoc) (xc : E) {xv xStar : E}
    (hxv : xv ∈ X) (hxStar : xStar ∈ X) :
    -⟪gLoc xc, xv - xStar⟫ ≤
      (L ^ 2 / μ) * ‖xc - xv‖ ^ 2 - (μ / 4) * ‖xv - xStar‖ ^ 2 - (fLoc xv - fLoc xStar) := by
  have hsplit : -⟪gLoc xc, xv - xStar⟫ =
      -⟪gLoc xc - gLoc xv, xv - xStar⟫ - ⟪gLoc xv, xv - xStar⟫ := by
    rw [inner_sub_left]
    ring
  have hcs : -⟪gLoc xc - gLoc xv, xv - xStar⟫ ≤ L * ‖xc - xv‖ * ‖xv - xStar‖ := by
    have h1 := neg_le_abs ⟪gLoc xc - gLoc xv, xv - xStar⟫
    have h2 := abs_real_inner_le_norm (gLoc xc - gLoc xv) (xv - xStar)
    have h3 := mul_le_mul_of_nonneg_right (hsmooth.lipschitz xc xv) (norm_nonneg (xv - xStar))
    linarith
  have hyoung : L * ‖xc - xv‖ * ‖xv - xStar‖ ≤
      (L ^ 2 / μ) * ‖xc - xv‖ ^ 2 + (μ / 4) * ‖xv - xStar‖ ^ 2 := by
    have hsq : 0 ≤ (2 * L * ‖xc - xv‖ - μ * ‖xv - xStar‖) ^ 2 := sq_nonneg _
    have hmul : 4 * μ * (L * ‖xc - xv‖ * ‖xv - xStar‖) ≤
        4 * L ^ 2 * ‖xc - xv‖ ^ 2 + μ ^ 2 * ‖xv - xStar‖ ^ 2 := by
      linarith
    have h4μ : 0 < 4 * μ := by positivity
    rw [← le_div_iff₀' h4μ] at hmul
    have heq : (4 * L ^ 2 * ‖xc - xv‖ ^ 2 + μ ^ 2 * ‖xv - xStar‖ ^ 2) / (4 * μ) =
        (L ^ 2 / μ) * ‖xc - xv‖ ^ 2 + (μ / 4) * ‖xv - xStar‖ ^ 2 := by
      field_simp [hμ.ne']
    linarith
  have hsc : fLoc xv + ⟪gLoc xv, xStar - xv⟫ + μ / 2 * ‖xStar - xv‖ ^ 2 ≤ fLoc xStar := by
    simpa using hstrong.add_add_le_of_hasFDerivWithinAt hxv hxStar
      ((hsmooth.hasFDerivAt xv).hasFDerivWithinAt)
  rw [norm_sub_rev xStar xv, show xStar - xv = -(xv - xStar) by abel, inner_neg_right] at hsc
  linarith

/-- **Time-varying step-size consensus error bound:**
under boundedness of the convex domain `X`, iterate invariance `x_{t,m} ∈ X` for `t < T`, and
step-size condition `4 * L * (τ - 1) * η_t ≤ 1` for `t < T`, the summed expected consensus error
satisfies
`∑_{t < T} E[V_t] ≤ 4(τ - 1) ∑_{t < T} η_t^2 σ_t^2 +`
`12(τ - 1)^2 ∑_{t < T} η_t^2 (ζ_t^2 + L E[f_t(x_t) - f_t(x_t^*)])`. -/
theorem consensus_error_var_step {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    (hτ : 1 ≤ τ) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {L : ℝ} (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    {X : Set E} (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (T : ℕ)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF η τ x₁ (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t))
    (hη_nonneg : ∀ t < T, 0 ≤ η t)
    (hη_step : ∀ t < T, 4 * L * ((τ : ℝ) - 1) * η t ≤ 1) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF η τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
      4 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T,
        (η t) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) +
      12 * ((τ : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range T,
        (η t) ^ 2 * (spatialHeterogeneitySq gradLocal gradGlobal X t +
          L * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P) := by
  intro ξ P xClient xVirtual fGlobal gradLocal gradGlobal
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · simp
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hdrift := sum_consensusError_step_seq_le gradF D σ η τ x₁ hτ hgradF
    hgradF_memLp hvar hL (fun t m x y ↦ (hsmooth t m).lipschitz x y) hX_bdd hX_conv T hx_mem
    hη_nonneg hη_step
  obtain ⟨ξ₀⟩ : Nonempty Ξ := Measure.nonempty_of_neZero (D 0 ⟨0, NeZero.pos M⟩ : Measure Ξ)
  have hhet_nn : ∀ t, 0 ≤ spatialHeterogeneitySq gradLocal gradGlobal X t :=
    fun t ↦ spatialHeterogeneitySq_nonneg gradLocal gradGlobal
      ⟨x₁, hx_mem 0 hT_pos ⟨0, NeZero.pos M⟩ (fun _ ↦ ξ₀)⟩ t
  have hinst_nn : ∀ t, 0 ≤ ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P :=
    fun t ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr (hxTimeStar t (Set.mem_univ (xVirtual t ω)))
  have hsum_le : 8 * ((τ : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range T,
        (η t) ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X t ≤
      12 * ((τ : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range T,
        (η t) ^ 2 * (spatialHeterogeneitySq gradLocal gradGlobal X t +
          L * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P) := by
    have h1 : ∑ t ∈ Finset.range T, (η t) ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X t ≤
        ∑ t ∈ Finset.range T, (η t) ^ 2 * (spatialHeterogeneitySq gradLocal gradGlobal X t +
          L * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P) := by
      refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg (η t))
      linarith [mul_nonneg hL (hinst_nn t)]
    have h2 : 0 ≤ ∑ t ∈ Finset.range T, (η t) ^ 2 *
        (spatialHeterogeneitySq gradLocal gradGlobal X t +
          L * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P) :=
      Finset.sum_nonneg fun t _ ↦
        mul_nonneg (sq_nonneg (η t)) (add_nonneg (hhet_nn t) (mul_nonneg hL (hinst_nn t)))
    nlinarith [sq_nonneg ((τ : ℝ) - 1)]
  linarith

/-- **One-step strongly convex virtual progress inequality:**
for `μ`-strongly convex and `L`-smooth expected local losses on `X` with `0 < μ` and `0 < η_t`,
`E[f_t(x_t) - f_t(x^*)] ≤ ((1 - η_t μ / 2) / (2 η_t)) E‖x_t - x^*‖^2 -`
`(1 / (2 η_t)) E‖x_{t+1} - x^*‖^2 + (L^2 / μ) E[V_t] + (η_t / 2) E‖g_t‖^2`. -/
theorem one_step_regret_stronglyConvex {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    {L μ : ℝ} (hμ : 0 < μ) {X : Set E}
    (hstrong : ∀ t m, StrongConvexOn X μ (expectedLocalLoss f (D t m)))
    (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hX_conv : Convex ℝ X) (t : ℕ)
    (hx_mem : ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF η τ x₁ (fun s j (ω' : ℕ × Fin M → Ξ) ↦ ω' (s, j)) t m ω ∈ X)
    (xStar : E) (hxStar : xStar ∈ X) (hη_pos : 0 < η t) :
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun s m ω ↦ ω (s, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF η τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let fGlobal := fun s ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D s m))
    ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P ≤
      ((1 - η t * μ / 2) / (2 * η t)) * ∫ ω, ‖xVirtual t ω - xStar‖ ^ 2 ∂P -
      (1 / (2 * η t)) * ∫ ω, ‖xVirtual (t + 1) ω - xStar‖ ^ 2 ∂P +
      (L ^ 2 / μ) * ∫ ω, consensusError xClient xVirtual t ω ∂P +
      (η t / 2) * ∫ ω, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ω (t, m))‖ ^ 2 ∂P := by
  intro ξ P xClient xVirtual fGlobal
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  let gradLocal := fun s m ↦ expectedLocalGrad gradF (D s m)
  have hlip : ∀ s m x y, ‖gradLocal s m x - gradLocal s m y‖ ≤ L * ‖x - y‖ :=
    fun s m x y ↦ (hsmooth s m).lipschitz x y
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hx_memLp : ∀ m, MemLp (xClient t m) 2 P :=
    fun m ↦ memLp_fedSeaClientIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t m
  have hv_memLp : MemLp (xVirtual t) 2 P :=
    memLp_fedSeaVirtualIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t
  have hg_memLp : ∀ m, MemLp (fun ω ↦ gradLocal t m (xClient t m ω)) 2 P :=
    fun m ↦ memLp_lipschitz_comp_of_memLp hL (hlip t m) (hx_memLp m)
  have hdiff_memLp : MemLp (fun ω ↦ xVirtual t ω - xStar) 2 P := hv_memLp.sub (memLp_const _)
  have hint_in :
      ∀ m, Integrable (fun ω ↦ ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫) P :=
    fun m ↦ integrable_inner_of_memLp (hg_memLp m) hdiff_memLp
  have hint_ce : Integrable (fun ω ↦ consensusError xClient xVirtual t ω) P :=
    integrable_consensusError_of_memLp xClient xVirtual t hx_memLp hv_memLp
  have hint_dist : Integrable (fun ω ↦ ‖xVirtual t ω - xStar‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hdiff_memLp
  have hglobal_smooth : TauCeti.HasLipschitzGrad L (fGlobal t) (expectedGlobalGrad (gradLocal t)) :=
    hasLipschitzGrad_expectedGlobalLoss (hsmooth t)
  have hint_f : Integrable (fun ω ↦ fGlobal t (xVirtual t ω) - fGlobal t xStar) P :=
    (integrable_smooth_comp_of_memLp hglobal_smooth hv_memLp).sub (integrable_const _)
  have hpt :
      ∀ ω, (M : ℝ)⁻¹ * ∑ m : Fin M, (-⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫) ≤
      (L ^ 2 / μ) * consensusError xClient xVirtual t ω - (μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2 -
        (fGlobal t (xVirtual t ω) - fGlobal t xStar) := by
    intro ω
    have hxv : xVirtual t ω ∈ X :=
      fedSeaVirtualIter_mem_of_mem hX_conv (fun m ↦ hx_mem m ω)
    have hsum : ∑ m : Fin M, (-⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫) ≤
        (L ^ 2 / μ) * ∑ m : Fin M, ‖xClient t m ω - xVirtual t ω‖ ^ 2 -
          (M : ℝ) * ((μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2) -
          ∑ m : Fin M, (expectedLocalLoss f (D t m) (xVirtual t ω) -
            expectedLocalLoss f (D t m) xStar) := by
      calc ∑ m : Fin M, (-⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫)
          ≤ ∑ m : Fin M, ((L ^ 2 / μ) * ‖xClient t m ω - xVirtual t ω‖ ^ 2 -
              (μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2 -
              (expectedLocalLoss f (D t m) (xVirtual t ω) -
                expectedLocalLoss f (D t m) xStar)) :=
            Finset.sum_le_sum fun m _ ↦
              pointwise_stronglyConvex_inner_le hμ (hstrong t m) (hsmooth t m)
                (xClient t m ω) hxv hxStar
        _ = (L ^ 2 / μ) * ∑ m : Fin M, ‖xClient t m ω - xVirtual t ω‖ ^ 2 -
              (M : ℝ) * ((μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2) -
              ∑ m : Fin M, (expectedLocalLoss f (D t m) (xVirtual t ω) -
                expectedLocalLoss f (D t m) xStar) := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM_pos.le)
    have hrhs_eq : (M : ℝ)⁻¹ * ((L ^ 2 / μ) * ∑ m : Fin M, ‖xClient t m ω - xVirtual t ω‖ ^ 2 -
          (M : ℝ) * ((μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2) -
          ∑ m : Fin M, (expectedLocalLoss f (D t m) (xVirtual t ω) -
            expectedLocalLoss f (D t m) xStar)) =
        (L ^ 2 / μ) * consensusError xClient xVirtual t ω -
          (μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2 -
          (fGlobal t (xVirtual t ω) - fGlobal t xStar) := by
      dsimp only [fGlobal]
      rw [consensusError_def, expectedGlobalLoss_def, expectedGlobalLoss_def,
        Finset.sum_sub_distrib]
      field_simp [hM_pos.ne']
    rwa [hrhs_eq] at hmul
  have hint_neg :
      ∀ m, Integrable (fun ω ↦ -⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫) P :=
    fun m ↦ (hint_in m).neg
  have hint_lhs : Integrable (fun ω ↦
      (M : ℝ)⁻¹ * ∑ m : Fin M, (-⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫)) P :=
    (integrable_finsetSum Finset.univ fun m _ ↦ hint_neg m).const_mul (M : ℝ)⁻¹
  have hint_rhs : Integrable (fun ω ↦
      (L ^ 2 / μ) * consensusError xClient xVirtual t ω - (μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2 -
        (fGlobal t (xVirtual t ω) - fGlobal t xStar)) P :=
    ((hint_ce.const_mul (L ^ 2 / μ)).sub (hint_dist.const_mul (μ / 4))).sub hint_f
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  have hlhs_eq : ∫ ω, (M : ℝ)⁻¹ * ∑ m : Fin M,
        (-⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫) ∂P =
      -(M : ℝ)⁻¹ * ∑ m : Fin M,
        ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_neg m]
    simp_rw [integral_neg, Finset.sum_neg_distrib]
    ring
  have hrhs_eq : ∫ ω, ((L ^ 2 / μ) * consensusError xClient xVirtual t ω -
        (μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2 -
        (fGlobal t (xVirtual t ω) - fGlobal t xStar)) ∂P =
      (L ^ 2 / μ) * ∫ ω, consensusError xClient xVirtual t ω ∂P -
        (μ / 4) * ∫ ω, ‖xVirtual t ω - xStar‖ ^ 2 ∂P -
        ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P := by
    have hi_ce : Integrable (fun ω ↦ (L ^ 2 / μ) * consensusError xClient xVirtual t ω) P :=
      hint_ce.const_mul _
    have hi_dist : Integrable (fun ω ↦ (μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2) P :=
      hint_dist.const_mul _
    have hsub1 : ∫ ω, ((L ^ 2 / μ) * consensusError xClient xVirtual t ω -
          (μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2 -
          (fGlobal t (xVirtual t ω) - fGlobal t xStar)) ∂P =
        ∫ ω, ((L ^ 2 / μ) * consensusError xClient xVirtual t ω -
          (μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2) ∂P -
        ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P :=
      integral_sub (hi_ce.sub hi_dist) hint_f
    have hsub2 : ∫ ω, ((L ^ 2 / μ) * consensusError xClient xVirtual t ω -
          (μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2) ∂P =
        ∫ ω, (L ^ 2 / μ) * consensusError xClient xVirtual t ω ∂P -
        ∫ ω, (μ / 4) * ‖xVirtual t ω - xStar‖ ^ 2 ∂P :=
      integral_sub hi_ce hi_dist
    rw [hsub1, hsub2, integral_const_mul, integral_const_mul]
  rw [hlhs_eq, hrhs_eq] at hint_mono
  have hdist_eq := one_step_virtual_dist_sq_eq gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip
    xStar t
  have h2η_pos : 0 < 2 * η t := by positivity
  have hin_scaled : -(2 * η t / M) * ∑ m : Fin M,
        ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P ≤
      2 * η t * ((L ^ 2 / μ) * ∫ ω, consensusError xClient xVirtual t ω ∂P -
        (μ / 4) * ∫ ω, ‖xVirtual t ω - xStar‖ ^ 2 ∂P -
        ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P) := by
    have heq : -(2 * η t / M) * ∑ m : Fin M,
          ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P =
        2 * η t * (-(M : ℝ)⁻¹ * ∑ m : Fin M,
          ∫ ω, ⟪gradLocal t m (xClient t m ω), xVirtual t ω - xStar⟫ ∂P) := by
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hint_mono h2η_pos.le
  have hstep_le : 2 * η t * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P ≤
      (1 - η t * μ / 2) * ∫ ω, ‖xVirtual t ω - xStar‖ ^ 2 ∂P -
        ∫ ω, ‖xVirtual (t + 1) ω - xStar‖ ^ 2 ∂P +
        2 * η t * (L ^ 2 / μ) * ∫ ω, consensusError xClient xVirtual t ω ∂P +
        (η t) ^ 2 * ∫ ω, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (xClient t m ω) (ω (t, m))‖ ^ 2 ∂P := by
    linarith
  rw [← le_div_iff₀' h2η_pos] at hstep_le
  refine hstep_le.trans_eq ?_
  field_simp [hη_pos.ne']

/-- **Shifted decaying step-size consensus error bound:**
for `η_t = 2 / (μ * (t + s + 1))` with `8 * L * (τ - 1) ≤ μ * (s + 1)` and iterates remaining
inside `X` for `t < T`, the summed expected consensus error over `T` rounds is bounded by
`(32 * (τ - 1) / μ^2) * σ_max^2 + (64 * (τ - 1)^2 / μ^2) * ζ_max^2`. -/
theorem sum_consensusError_shifted_le {M : ℕ} [NeZero M] (f : E → Ξ → ℝ)
    (gradF : E → Ξ → E) (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ)
    (τ : ℕ) (x₁ : E) {L μ : ℝ} (hτ : 1 ≤ τ) (hμ : 0 < μ)
    (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    {X : Set E} (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (s : ℕ) (hs : 8 * L * ((τ : ℝ) - 1) ≤ μ * ((s : ℝ) + 1))
    (T : ℕ)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun k : ℕ ↦ 2 / (μ * ((k : ℝ) + (s : ℝ) + 1))) τ x₁
        (fun k j (ω' : ℕ × Fin M → Ξ) ↦ ω' (k, j)) t m ω ∈ X) :
    let η : ℕ → ℝ := fun t : ℕ ↦ 2 / (μ * ((t : ℝ) + (s : ℝ) + 1))
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF η τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
      (32 * ((τ : ℝ) - 1) / μ ^ 2) * maxGradVarianceSq σ T +
      (64 * ((τ : ℝ) - 1) ^ 2 / μ ^ 2) *
        maxSpatialHeterogeneitySq gradLocal gradGlobal X T := by
  intro η ξ P xClient xVirtual gradLocal gradGlobal
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hη_prop : ∀ t, 0 < η t ∧ 4 * L * ((τ : ℝ) - 1) * η t ≤ 1 :=
    fun t ↦ step_size_pos_and_bound hμ s hs t
  have hdrift := sum_consensusError_step_seq_le gradF D σ η τ x₁ hτ hgradF
    hgradF_memLp hvar hL (fun t m x y ↦ (hsmooth t m).lipschitz x y) hX_bdd hX_conv T hx_mem
    (fun t _ ↦ (hη_prop t).1.le) (fun t _ ↦ (hη_prop t).2)
  have hstep_sq := sum_step_sq_le hμ s T
  have hσ_nn := maxGradVarianceSq_nonneg σ T
  have hζ_nn := maxSpatialHeterogeneitySq_nonneg gradLocal gradGlobal X T
  have h1 : 4 * ((τ : ℝ) - 1) * ∑ t ∈ Finset.range T,
        (η t) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) ≤
      (32 * ((τ : ℝ) - 1) / μ ^ 2) * maxGradVarianceSq σ T := by
    have ha : ∑ t ∈ Finset.range T, (η t) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) ≤
        (8 / μ ^ 2) * maxGradVarianceSq σ T := by
      calc ∑ t ∈ Finset.range T, (η t) ^ 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2)
          ≤ ∑ t ∈ Finset.range T, (η t) ^ 2 * maxGradVarianceSq σ T :=
            Finset.sum_le_sum fun t ht ↦
              mul_le_mul_of_nonneg_left (gradVarianceSq_le_max σ ht) (sq_nonneg (η t))
        _ = (∑ t ∈ Finset.range T, (η t) ^ 2) * maxGradVarianceSq σ T :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (8 / μ ^ 2) * maxGradVarianceSq σ T :=
            mul_le_mul_of_nonneg_right hstep_sq hσ_nn
    have hm := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * ((τ : ℝ) - 1))
    refine hm.trans_eq ?_
    ring
  have h2 : 8 * ((τ : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range T,
        (η t) ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X t ≤
      (64 * ((τ : ℝ) - 1) ^ 2 / μ ^ 2) * maxSpatialHeterogeneitySq gradLocal gradGlobal X T := by
    have ha : ∑ t ∈ Finset.range T, (η t) ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X t ≤
        (8 / μ ^ 2) * maxSpatialHeterogeneitySq gradLocal gradGlobal X T := by
      calc ∑ t ∈ Finset.range T, (η t) ^ 2 * spatialHeterogeneitySq gradLocal gradGlobal X t
          ≤ ∑ t ∈ Finset.range T,
              (η t) ^ 2 * maxSpatialHeterogeneitySq gradLocal gradGlobal X T :=
            Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
              (spatialHeterogeneitySq_le_max gradLocal gradGlobal X ht) (sq_nonneg (η t))
        _ = (∑ t ∈ Finset.range T, (η t) ^ 2) *
              maxSpatialHeterogeneitySq gradLocal gradGlobal X T := (Finset.sum_mul _ _ _).symm
        _ ≤ (8 / μ ^ 2) * maxSpatialHeterogeneitySq gradLocal gradGlobal X T :=
            mul_le_mul_of_nonneg_right hstep_sq hζ_nn
    have hm := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 8 * ((τ : ℝ) - 1) ^ 2)
    refine hm.trans_eq ?_
    ring
  linarith

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma mu_le_lipschitz_of_ne_aux {L μ : ℝ} {X : Set E} {fLoc : E → ℝ} {gLoc : E → E}
    (hstrong : StrongConvexOn X μ fLoc) (hsmooth : TauCeti.HasLipschitzGrad L fLoc gLoc)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) : μ ≤ L := by
  have hlow : fLoc x + ⟪gLoc x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ fLoc y := by
    simpa using hstrong.add_add_le_of_hasFDerivWithinAt hx hy
      ((hsmooth.hasFDerivAt x).hasFDerivWithinAt)
  have hupp := hsmooth.apply_le_add_inner_add_div_norm_sq x y
  have hsq : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy.symm)
  nlinarith

private lemma thresholdTimeStronglyConvex_le_quad {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {τ : ℕ} (hτ : 1 ≤ τ) :
    (thresholdTimeStronglyConvex L μ τ : ℝ) ≤ 41 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 2 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hκ_ge1 : (1 : ℝ) ≤ L / μ := (one_le_div hμ).mpr hμL
  have hτ_ge1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hτ1_nn : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr hτ_ge1
  have hκ_sq : L / μ ≤ (L / μ) ^ 2 := le_self_pow₀ hκ_ge1 (by norm_num)
  have hsqrt_le : Real.sqrt (L / μ) ≤ L / μ := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hκ_sq⟩
  have hterm1 : 16 * L / μ ≤ 16 * (L / μ) ^ 2 * (τ : ℝ) ^ 2 := by
    have h1 : (L / μ) ≤ (L / μ) ^ 2 * (τ : ℝ) ^ 2 :=
      hκ_sq.trans (le_mul_of_one_le_right (by positivity) (by nlinarith))
    linarith [show 16 * L / μ = 16 * (L / μ) by ring]
  have hterm2 : 24 * L * Real.sqrt (L / μ) * ((τ : ℝ) - 1) / μ ≤
      24 * (L / μ) ^ 2 * (τ : ℝ) ^ 2 := by
    have hmul : (L / μ) * Real.sqrt (L / μ) ≤ (L / μ) ^ 2 := by
      calc (L / μ) * Real.sqrt (L / μ) ≤ (L / μ) * (L / μ) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = (L / μ) ^ 2 := by ring
    have hτ_le : ((τ : ℝ) - 1) ≤ (τ : ℝ) ^ 2 := by nlinarith
    have hprod := mul_le_mul hmul hτ_le hτ1_nn (by positivity)
    have heq : 24 * L * Real.sqrt (L / μ) * ((τ : ℝ) - 1) / μ =
        24 * ((L / μ) * Real.sqrt (L / μ) * ((τ : ℝ) - 1)) := by ring
    linarith
  have hterm3 : (1 : ℝ) ≤ (L / μ) ^ 2 * (τ : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (L / μ) ^ 2 := one_le_pow₀ hκ_ge1
    have h2 : (1 : ℝ) ≤ (τ : ℝ) ^ 2 := one_le_pow₀ hτ_ge1
    nlinarith
  have hlt : (thresholdTimeStronglyConvex L μ τ : ℝ) <
      (16 * L / μ + 24 * L * Real.sqrt (L / μ) * ((τ : ℝ) - 1) / μ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hgoal_eq : 41 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 2 = 41 * (L / μ) ^ 2 * (τ : ℝ) ^ 2 := by ring
  linarith

private lemma stronglyConvex_weighted_K_bounds {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {τ s T T₁ : ℕ} (hT : 1 ≤ T) (hτ : 1 ≤ τ) (hT₁_le : T₁ ≤ T)
    (hT₁_t0 : T₁ ≤ thresholdTimeStronglyConvex L μ τ)
    {Ksq : ℕ → ℝ} {Kmax : ℝ} (hK_nn : 0 ≤ Kmax)
    (hK_le : ∀ t ∈ Finset.range T, Ksq t ≤ Kmax) :
    let c : ℕ → ℝ := fun t ↦
      4 * L / (μ * ((t : ℝ) + (s : ℝ) + 1)) +
        144 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + (s : ℝ) + 1) ^ 2)
    2 * ∑ t ∈ Finset.range T, c t * Ksq t + 2 * ∑ t ∈ Finset.range T₁, c t * Ksq t ≤
      (8 * L * Kmax / μ) * (1 + Real.log T) +
        (1480 * L ^ 3 * (τ : ℝ) ^ 2 / μ ^ 3) * Kmax := by
  intro c
  have hL : 0 ≤ L := le_trans hμ.le hμL
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hτ1_sq : ((τ : ℝ) - 1) ^ 2 ≤ (τ : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hinvsq : ∀ N ≤ T,
      2 * ∑ t ∈ Finset.range N,
        (144 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + (s : ℝ) + 1) ^ 2)) * Ksq t ≤
      (576 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * Kmax := by
    intro N hNT
    have heq : 2 * ∑ t ∈ Finset.range N,
          (144 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + (s : ℝ) + 1) ^ 2)) * Ksq t =
        (288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) *
          ∑ t ∈ Finset.range N, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ^ 2 * Ksq t := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hden : (t : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hμ.ne', hden]
      ring
    rw [heq]
    have hsum := sum_inv_sq_weighted_le hK_nn
      (fun t ht ↦ hK_le t (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht) hNT)))
      s (T := N)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hsplit : ∀ N : ℕ, 2 * ∑ t ∈ Finset.range N, c t * Ksq t =
      2 * ∑ t ∈ Finset.range N, (4 * L / (μ * ((t : ℝ) + (s : ℝ) + 1))) * Ksq t +
      2 * ∑ t ∈ Finset.range N,
        (144 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + (s : ℝ) + 1) ^ 2)) * Ksq t := by
    intro N
    dsimp [c]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
  have hlog_T : 2 * ∑ t ∈ Finset.range T, (4 * L / (μ * ((t : ℝ) + (s : ℝ) + 1))) * Ksq t ≤
      (8 * L * Kmax / μ) * (1 + Real.log T) := by
    have heq : 2 * ∑ t ∈ Finset.range T, (4 * L / (μ * ((t : ℝ) + (s : ℝ) + 1))) * Ksq t =
        (8 * L / μ) * ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) * Ksq t := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hden : (t : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hμ.ne', hden]
      ring
    rw [heq]
    have hsum := sum_weighted_le_max_mul_one_add_log hK_nn hK_le s hT
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hlin_T1 : 2 * ∑ t ∈ Finset.range T₁, (4 * L / (μ * ((t : ℝ) + (s : ℝ) + 1))) * Ksq t ≤
      (328 * L ^ 3 * (τ : ℝ) ^ 2 / μ ^ 3) * Kmax := by
    have heq : 2 * ∑ t ∈ Finset.range T₁, (4 * L / (μ * ((t : ℝ) + (s : ℝ) + 1))) * Ksq t =
        (8 * L / μ) * ∑ t ∈ Finset.range T₁, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) * Ksq t := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hden : (t : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hμ.ne', hden]
      ring
    have hsum_le : ∑ t ∈ Finset.range T₁, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) * Ksq t ≤
        (T₁ : ℝ) * Kmax := by
      calc ∑ t ∈ Finset.range T₁, (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) * Ksq t
          ≤ ∑ _t ∈ Finset.range T₁, Kmax := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have htT : t ∈ Finset.range T :=
              Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht) hT₁_le)
            have hinv1 : (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
              have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
              linarith
            have h1 := mul_le_mul_of_nonneg_left (hK_le t htT)
              (by positivity : 0 ≤ (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1))
            have h2 := mul_le_mul_of_nonneg_right hinv1 hK_nn
            linarith
        _ = (T₁ : ℝ) * Kmax := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [heq]
    have hT1_le_quad : (T₁ : ℝ) ≤ 41 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 2 :=
      (Nat.cast_le.mpr hT₁_t0).trans (thresholdTimeStronglyConvex_le_quad hμ hμL hτ)
    have hstep1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 8 * L / μ)
    have hstep2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT1_le_quad hK_nn)
      (by positivity : 0 ≤ 8 * L / μ)
    exact (hstep1.trans hstep2).trans_eq (by ring)
  have h1152 : (1152 * L ^ 3 / μ ^ 3 * Kmax) * ((τ : ℝ) - 1) ^ 2 ≤
      (1152 * L ^ 3 / μ ^ 3 * Kmax) * (τ : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hτ1_sq (by positivity)
  have hsqT := hinvsq T le_rfl
  have hsqT1 := hinvsq T₁ hT₁_le
  rw [hsplit T, hsplit T₁]
  linarith [show (576 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * Kmax +
      (576 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * Kmax =
      (1152 * L ^ 3 / μ ^ 3 * Kmax) * ((τ : ℝ) - 1) ^ 2 by ring,
    show (1480 * L ^ 3 * (τ : ℝ) ^ 2 / μ ^ 3) * Kmax =
      (1152 * L ^ 3 / μ ^ 3 * Kmax) * (τ : ℝ) ^ 2 +
      (328 * L ^ 3 * (τ : ℝ) ^ 2 / μ ^ 3) * Kmax by ring]

private lemma stronglyConvex_sigma_log_bound {M : ℕ} [NeZero M] {μ : ℝ} (hμ : 0 < μ)
    {s T : ℕ} (hT : 1 ≤ T) (σ : ℕ → Fin M → ℝ) :
    2 * ∑ t ∈ Finset.range T,
        (10 / ((M : ℝ) * μ * ((t : ℝ) + (s : ℝ) + 1))) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) ≤
      (20 * maxGradVarianceSq σ T / ((M : ℝ) * μ)) * (1 + Real.log T) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have heq : 2 * ∑ t ∈ Finset.range T,
        (10 / ((M : ℝ) * μ * ((t : ℝ) + (s : ℝ) + 1))) *
          ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) =
      (20 / ((M : ℝ) * μ)) * ∑ t ∈ Finset.range T,
        (1 : ℝ) / ((t : ℝ) + (s : ℝ) + 1) * ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    set a : ℝ := (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2
    have hden : (t : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hM_pos.ne', hμ.ne', hden]
    ring
  rw [heq]
  have hsum := sum_weighted_le_max_mul_one_add_log
    (maxGradVarianceSq_nonneg σ T) (fun t ht ↦ gradVarianceSq_le_max σ ht) s hT
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 20 / ((M : ℝ) * μ))).trans_eq (by ring)

/-- **Virtual centralized regret bound in the smooth strongly convex case:**
with shifted decaying step sizes `η_t = 2 / (μ * (t + s + 1))` satisfying
`8 * L * (τ - 1) ≤ μ * (s + 1)` and iterates remaining in `X` over rounds `t < T`, the virtual
regret over `T ≥ 1` rounds is bounded by
`(20 * σ_max^2 / (M * μ) + 8 * L * K_max^2 / μ) * (1 + log T)` plus `O(L^2 τ^2 / μ^3)` drift,
`(μ * s / 2) * ‖x_1 - x^*‖^2`, and the finite initial-phase penalty `E_{1:t_0-1}` evaluated
against `xStar`. -/
theorem virtual_regret_stronglyConvex {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (τ : ℕ) (x₁ : E)
    {L μ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hτ : 1 ≤ τ) (hμ : 0 < μ) {X : Set E}
    (hstrong : ∀ t m, StrongConvexOn X μ (expectedLocalLoss f (D t m)))
    (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (s : ℕ) (hs : 8 * L * ((τ : ℝ) - 1) ≤ μ * ((s : ℝ) + 1))
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun k : ℕ ↦ 2 / (μ * ((k : ℝ) + (s : ℝ) + 1))) τ x₁
        (fun k j (ω' : ℕ × Fin M → Ξ) ↦ ω' (k, j)) t m ω ∈ X)
    (xStar : E) (hxStar : xStar ∈ X) (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t)) :
    let η : ℕ → ℝ := fun t : ℕ ↦ 2 / (μ * ((t : ℝ) + (s : ℝ) + 1))
    let ξ : ℕ → Fin M → (ℕ × Fin M → Ξ) → Ξ := fun t m ω ↦ ω (t, m)
    let P := seaProductMeasure M D
    let xClient := fedSeaClientIter gradF η τ x₁ ξ
    let xVirtual := fedSeaVirtualIter xClient
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    ∑ t ∈ Finset.range T, ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P ≤
      (20 * maxGradVarianceSq σ T / (M * μ) +
        8 * L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T / μ) * (1 + Real.log T) +
      (192 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
      (1480 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
        (maxSpatialHeterogeneitySq gradLocal gradGlobal X T +
          L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 +
      earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar := by
  intro η ξ P xClient xVirtual fGlobal gradLocal gradGlobal
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hlog_nn : 0 ≤ 1 + Real.log T := by
    have h1T : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.log_nonneg h1T]
  have hσ_nn := maxGradVarianceSq_nonneg σ T
  have hζ_nn := maxSpatialHeterogeneitySq_nonneg gradLocal gradGlobal X T
  have hK_nn := maxTemporalHeterogeneitySq_nonneg fGlobal xStar xTimeStar T
  by_cases hX_ne : ∃ x ∈ X, ∃ y ∈ X, x ≠ y
  · rcases hX_ne with ⟨x_a, hx_a, x_b, hx_b, hab⟩
    have hμL : μ ≤ L :=
      mu_le_lipschitz_of_ne_aux (hstrong 0 ⟨0, NeZero.pos M⟩)
        (hsmooth 0 ⟨0, NeZero.pos M⟩) hx_a hx_b hab
    have hlip : ∀ t m x y, ‖gradLocal t m x - gradLocal t m y‖ ≤ L * ‖x - y‖ :=
      fun t m x y ↦ (hsmooth t m).lipschitz x y
    have hglobal_smooth : ∀ t, TauCeti.HasLipschitzGrad L (fGlobal t) (gradGlobal t) :=
      fun t ↦ hasLipschitzGrad_expectedGlobalLoss (hsmooth t)
    have hη_prop : ∀ t, 0 < η t ∧ 4 * L * ((τ : ℝ) - 1) * η t ≤ 1 :=
      fun t ↦ step_size_pos_and_bound hμ s hs t
    let Vreg : ℕ → ℝ := fun t ↦ ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P
    let instErr : ℕ → ℝ := fun t ↦ ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P
    let Ksq : ℕ → ℝ := fun t ↦ temporalHeterogeneitySq fGlobal xStar xTimeStar t
    let Vce : ℕ → ℝ := fun t ↦ ∫ ω, consensusError xClient xVirtual t ω ∂P
    let σsq : ℕ → ℝ := fun t ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2
    let d : ℕ → ℝ := fun t ↦ ∫ ω, ‖xVirtual t ω - xStar‖ ^ 2 ∂P
    let a : ℕ → ℝ := fun t ↦ μ * ((t : ℝ) + (s : ℝ)) / 4
    let c : ℕ → ℝ := fun t ↦
      4 * L / (μ * ((t : ℝ) + (s : ℝ) + 1)) +
        144 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + (s : ℝ) + 1) ^ 2)
    have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ by dsimp [a]; positivity
    have hd_nn : ∀ t, 0 ≤ d t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hVce_nn : ∀ t, 0 ≤ Vce t :=
      fun t ↦ integral_nonneg fun ω ↦ consensusError_nonneg xClient xVirtual t ω
    have hinst_nn : ∀ t, 0 ≤ instErr t :=
      fun t ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr (hxTimeStar t (Set.mem_univ (xVirtual t ω)))
    have hc_nn : ∀ t, 0 ≤ c t := fun t ↦ by dsimp [c]; positivity
    have hc_anti : ∀ t₁ t₂, t₁ ≤ t₂ → c t₂ ≤ c t₁ := by
      intro t₁ t₂ h12
      dsimp [c]
      have hpos1 : 0 < μ * ((t₁ : ℝ) + (s : ℝ) + 1) := by positivity
      have hcast : (t₁ : ℝ) ≤ t₂ := Nat.cast_le.mpr h12
      have hle1 : μ * ((t₁ : ℝ) + (s : ℝ) + 1) ≤ μ * ((t₂ : ℝ) + (s : ℝ) + 1) := by nlinarith
      have hpos2 : 0 < μ ^ 3 * ((t₁ : ℝ) + (s : ℝ) + 1) ^ 2 := by positivity
      have hle2 : μ ^ 3 * ((t₁ : ℝ) + (s : ℝ) + 1) ^ 2 ≤
          μ ^ 3 * ((t₂ : ℝ) + (s : ℝ) + 1) ^ 2 := by
        have ht1 : (0 : ℝ) ≤ (t₁ : ℝ) + (s : ℝ) + 1 := by positivity
        have hsq : ((t₁ : ℝ) + (s : ℝ) + 1) ^ 2 ≤ ((t₂ : ℝ) + (s : ℝ) + 1) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) hpos1 hle1)
        (div_le_div_of_nonneg_left (by positivity) hpos2 hle2)
    have hVreg_eq : ∀ t, Vreg t = instErr t - Ksq t := by
      intro t
      have hv_memLp : MemLp (xVirtual t) 2 P :=
        memLp_fedSeaVirtualIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t
      have hint_v : Integrable (fun ω ↦ fGlobal t (xVirtual t ω)) P :=
        integrable_smooth_comp_of_memLp (hglobal_smooth t) hv_memLp
      dsimp [Vreg, instErr, Ksq]
      rw [integral_sub hint_v (integrable_const _), integral_sub hint_v (integrable_const _),
        integral_const, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_smul, temporalHeterogeneitySq_def]
      ring
    have hstep : ∀ t < T, Vreg t ≤ a t * d t - a (t + 1) * d (t + 1) +
        (3 * L ^ 2 / μ) * Vce t + (10 / (M * μ * ((t : ℝ) + (s : ℝ) + 1))) * σsq t +
        c t * instErr t := by
      intro t ht
      have h1 := one_step_regret_stronglyConvex f gradF D σ η τ x₁ hμ hstrong hsmooth
        hgradF hgradF_memLp hvar hX_conv t (fun m ω ↦ hx_mem t ht m ω) xStar hxStar (hη_prop t).1
      have h2 := progress_per_iteration f gradF D σ η τ x₁ hgradF hgradF_memLp hvar hsmooth
        xTimeStar hxTimeStar t
      have h2_scaled := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η t / 2)
      have hcoeff_d : (1 - η t * μ / 2) / (2 * η t) = a t := by
        dsimp [η, a]
        have hden : (t : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hμ.ne', hden]
        ring
      have hcoeff_d1 : 1 / (2 * η t) = a (t + 1) := by
        dsimp [η, a]
        have hden : (t : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hμ.ne', hden]
        ring
      have hcoeff_ce : L ^ 2 / μ + (η t / 2) * (2 * L ^ 2) ≤ 3 * L ^ 2 / μ := by
        have hημ : η t * μ ≤ 2 := by
          dsimp [η]
          have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
          have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          have hden : 0 < μ * ((t : ℝ) + (s : ℝ) + 1) := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hden]
          nlinarith
        have heq : L ^ 2 / μ + (η t / 2) * (2 * L ^ 2) = (L ^ 2 / μ) * (1 + η t * μ) := by
          field_simp [hμ.ne']
        rw [heq]
        exact (mul_le_mul_of_nonneg_left (by linarith : 1 + η t * μ ≤ 3)
          (by positivity : 0 ≤ L ^ 2 / μ)).trans_eq (by ring)
      have hce_le : (L ^ 2 / μ + (η t / 2) * (2 * L ^ 2)) * Vce t ≤ (3 * L ^ 2 / μ) * Vce t :=
        mul_le_mul_of_nonneg_right hcoeff_ce (hVce_nn t)
      have h2_eq : (η t / 2) * ((10 / (M : ℝ)) *
            ((M : ℝ)⁻¹ * ∑ m : Fin M, (σ t m) ^ 2) +
            2 * L ^ 2 * ∫ ω, consensusError xClient xVirtual t ω ∂P +
            4 * L * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t (xTimeStar t)) ∂P) =
          (10 / (M * μ * ((t : ℝ) + (s : ℝ) + 1))) * σsq t +
          ((η t / 2) * (2 * L ^ 2)) * Vce t +
          (4 * L / (μ * ((t : ℝ) + (s : ℝ) + 1))) * instErr t := by
        dsimp only [η, σsq, Vce, instErr, xVirtual, xClient, ξ]
        have hden : (t : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hμ.ne', hM_pos.ne', hden]
      have hextra_nn : 0 ≤ (144 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 /
          (μ ^ 3 * ((t : ℝ) + (s : ℝ) + 1) ^ 2)) * instErr t :=
        mul_nonneg (by positivity) (hinst_nn t)
      have hc_eq : c t * instErr t = (4 * L / (μ * ((t : ℝ) + (s : ℝ) + 1))) * instErr t +
          (144 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 /
            (μ ^ 3 * ((t : ℝ) + (s : ℝ) + 1) ^ 2)) * instErr t := by
        dsimp [c]
        ring
      dsimp only [Vreg, d, Vce] at h1 ⊢
      rw [hcoeff_d, hcoeff_d1] at h1
      linarith
    let t₀ := thresholdTimeStronglyConvex L μ τ
    let T₁ := min T (t₀ - (s + 1))
    have hT₁_le : T₁ ≤ T := Nat.min_le_left _ _
    have hfilter_eq : (Finset.range T).filter (fun t ↦ t + s + 1 < t₀) = Finset.range T₁ := by
      ext t
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      omega
    let noise : ℕ → ℝ := fun t ↦
      (3 * L ^ 2 / μ) * Vce t + (10 / (M * μ * ((t : ℝ) + (s : ℝ) + 1))) * σsq t
    have hnoise_nn : ∀ t, 0 ≤ noise t := by
      intro t
      have hσ_t_nn : 0 ≤ σsq t :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hv_nn : 0 ≤ (3 * L ^ 2 / μ) * Vce t := mul_nonneg (by positivity) (hVce_nn t)
      have hs_nn : 0 ≤ (10 / (M * μ * ((t : ℝ) + (s : ℝ) + 1))) * σsq t :=
        mul_nonneg (by positivity) hσ_t_nn
      exact add_nonneg hv_nn hs_nn
    have hmain_sum : ∑ t ∈ Finset.range T, Vreg t ≤
        2 * (a 0 * d 0) + 2 * ∑ t ∈ Finset.range T, noise t +
          2 * ∑ t ∈ Finset.range T₁, c t * instErr t +
          2 * ∑ t ∈ Finset.range T, c t * Ksq t := by
      have hblock1 : ∑ t ∈ Finset.range T₁, Vreg t + a T₁ * d T₁ ≤
          a 0 * d 0 + ∑ t ∈ Finset.range T₁, noise t + ∑ t ∈ Finset.range T₁, c t * instErr t := by
        have hsum1 : ∑ t ∈ Finset.range T₁, Vreg t ≤
            ∑ t ∈ Finset.range T₁,
              (a t * d t - a (t + 1) * d (t + 1) + noise t + c t * instErr t) :=
          Finset.sum_le_sum fun t ht ↦ by
            have htT : t < T := lt_of_lt_of_le (Finset.mem_range.mp ht) hT₁_le
            linarith [hstep t htT]
        simp_rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun t ↦ a t * d t) T₁] at hsum1
        linarith
      by_cases hT₁_eq : T₁ = T
      · rw [hT₁_eq] at hblock1 ⊢
        have hadT_nn : 0 ≤ a T * d T := mul_nonneg (ha_nn T) (hd_nn T)
        have ha0_nn : 0 ≤ a 0 * d 0 := mul_nonneg (ha_nn 0) (hd_nn 0)
        have hns_nn : 0 ≤ ∑ t ∈ Finset.range T, noise t := Finset.sum_nonneg fun t _ ↦ hnoise_nn t
        have hie_nn : 0 ≤ ∑ t ∈ Finset.range T, c t * instErr t :=
          Finset.sum_nonneg fun t _ ↦ mul_nonneg (hc_nn t) (hinst_nn t)
        have hK_t_nn : 0 ≤ ∑ t ∈ Finset.range T, c t * Ksq t :=
          Finset.sum_nonneg fun t _ ↦
            mul_nonneg (hc_nn t) (sub_nonneg.mpr (hxTimeStar t (Set.mem_univ xStar)))
        linarith
      · have hT₁_lt : T₁ < T := lt_of_le_of_ne hT₁_le hT₁_eq
        have hrange_split : ∑ t ∈ Finset.range T, Vreg t =
            ∑ t ∈ Finset.range T₁, Vreg t + ∑ t ∈ Finset.Ico T₁ T, Vreg t :=
          (Finset.sum_range_add_sum_Ico Vreg hT₁_le).symm
        have hc_half : ∀ t, T₁ ≤ t → c t ≤ 1 / 2 := by
          intro t ht
          have hn_ge : max 1 t₀ ≤ t + s + 1 := by omega
          have hspec := thresholdTimeStronglyConvex_spec hL hμ τ hτ hn_ge
          have heq : c t = 4 * L / (μ * ((t + s + 1 : ℕ) : ℝ)) +
              144 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t + s + 1 : ℕ) : ℝ) ^ 2) := by
            dsimp [c]
            push_cast
            ring
          rw [heq]
          exact hspec
        let w : ℕ → ℝ := fun t ↦ 1 / (1 - c t)
        have hw_bounds : ∀ t, T₁ ≤ t → 1 ≤ w t ∧ w t ≤ 2 := by
          intro t ht
          have hct := hc_half t ht
          have hpos : 0 < 1 - c t := by linarith
          dsimp [w]
          refine ⟨(one_le_div hpos).mpr (by linarith [hc_nn t]),
            (div_le_iff₀ hpos).mpr (by linarith)⟩
        have hw_anti : ∀ t ∈ Finset.Ico T₁ T, t + 1 < T → w (t + 1) ≤ w t := by
          intro t ht _
          rw [Finset.mem_Ico] at ht
          have hpos : 0 < 1 - c t := by linarith [hc_half t ht.1]
          have hle : 1 - c t ≤ 1 - c (t + 1) := by linarith [hc_anti t (t + 1) (Nat.le_succ t)]
          dsimp [w]
          exact one_div_le_one_div_of_le hpos hle
        have hblock2_pt : ∀ t ∈ Finset.Ico T₁ T,
            Vreg t ≤ w t * a t * d t - w t * a (t + 1) * d (t + 1) +
              w t * noise t + w t * (c t * Ksq t) := by
          intro t ht
          rw [Finset.mem_Ico] at ht
          have h1mc_pos : 0 < 1 - c t := by linarith [hc_half t ht.1]
          have hst := hstep t ht.2
          rw [hVreg_eq t] at hst ⊢
          have hmul : (1 - c t) * (instErr t - Ksq t) ≤
              a t * d t - a (t + 1) * d (t + 1) + noise t + c t * Ksq t := by
            linarith
          have hw_pos : 0 < w t := by linarith [(hw_bounds t ht.1).1]
          have hscaled := mul_le_mul_of_nonneg_left hmul hw_pos.le
          have hlhs_w : w t * ((1 - c t) * (instErr t - Ksq t)) = instErr t - Ksq t := by
            dsimp [w]
            field_simp [h1mc_pos.ne']
          rw [hlhs_w] at hscaled
          refine hscaled.trans_eq ?_
          ring
        have hblock2 : ∑ t ∈ Finset.Ico T₁ T, Vreg t ≤
            w T₁ * a T₁ * d T₁ + 2 * ∑ t ∈ Finset.Ico T₁ T, noise t +
              2 * ∑ t ∈ Finset.Ico T₁ T, c t * Ksq t := by
          calc ∑ t ∈ Finset.Ico T₁ T, Vreg t
              ≤ ∑ t ∈ Finset.Ico T₁ T, (w t * a t * d t - w t * a (t + 1) * d (t + 1) +
                  w t * noise t + w t * (c t * Ksq t)) := Finset.sum_le_sum hblock2_pt
            _ = ∑ t ∈ Finset.Ico T₁ T, (w t * a t * d t - w t * a (t + 1) * d (t + 1)) +
                  ∑ t ∈ Finset.Ico T₁ T, w t * noise t +
                  ∑ t ∈ Finset.Ico T₁ T, w t * (c t * Ksq t) := by
                simp_rw [Finset.sum_add_distrib]
            _ ≤ w T₁ * a T₁ * d T₁ + 2 * ∑ t ∈ Finset.Ico T₁ T, noise t +
                  2 * ∑ t ∈ Finset.Ico T₁ T, c t * Ksq t := by
                have htel := antitone_telescoping_le hT₁_lt
                  (fun t ht ↦ by linarith [(hw_bounds t (Finset.mem_Ico.mp ht).1).1])
                  hw_anti ha_nn hd_nn
                have hn2 : ∑ t ∈ Finset.Ico T₁ T, w t * noise t ≤
                    2 * ∑ t ∈ Finset.Ico T₁ T, noise t := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
                    (hw_bounds t (Finset.mem_Ico.mp ht).1).2 (hnoise_nn t)
                have hk2 : ∑ t ∈ Finset.Ico T₁ T, w t * (c t * Ksq t) ≤
                    2 * ∑ t ∈ Finset.Ico T₁ T, c t * Ksq t := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
                    (hw_bounds t (Finset.mem_Ico.mp ht).1).2 ?_
                  exact mul_nonneg (hc_nn t) (sub_nonneg.mpr (hxTimeStar t (Set.mem_univ xStar)))
                linarith
        let W := w T₁
        have hW_bounds : 1 ≤ W ∧ W ≤ 2 := hw_bounds T₁ le_rfl
        let B₁ := a 0 * d 0 + ∑ t ∈ Finset.range T₁, noise t +
          ∑ t ∈ Finset.range T₁, c t * instErr t
        have hB₁_nn : 0 ≤ B₁ := by
          refine add_nonneg (add_nonneg (mul_nonneg (ha_nn 0) (hd_nn 0))
            (Finset.sum_nonneg fun t _ ↦ hnoise_nn t))
            (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hc_nn t) (hinst_nn t))
        have hS1_low : -∑ t ∈ Finset.range T₁, Vreg t ≤ ∑ t ∈ Finset.range T₁, Ksq t := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [hVreg_eq t]
          linarith [hinst_nn t]
        have haT1_bound : a T₁ * d T₁ ≤ B₁ + ∑ t ∈ Finset.range T₁, Ksq t := by linarith
        have hW_sub_bound : (W - 1) * ∑ t ∈ Finset.range T₁, Ksq t ≤
            2 * ∑ t ∈ Finset.range T₁, c t * Ksq t := by
          have hW1_le : W - 1 ≤ 2 * c T₁ := by
            have hcT1 := hc_half T₁ le_rfl
            have hpos : 0 < 1 - c T₁ := by linarith
            have heq : W - 1 = c T₁ / (1 - c T₁) := by
              dsimp [W, w]
              field_simp [hpos.ne']
              ring
            rw [heq, div_le_iff₀ hpos]
            nlinarith [hc_nn T₁]
          calc (W - 1) * ∑ t ∈ Finset.range T₁, Ksq t
              ≤ (2 * c T₁) * ∑ t ∈ Finset.range T₁, Ksq t :=
                mul_le_mul_of_nonneg_right hW1_le (Finset.sum_nonneg fun t _ ↦
                  sub_nonneg.mpr (hxTimeStar t (Set.mem_univ xStar)))
            _ = ∑ t ∈ Finset.range T₁, 2 * c T₁ * Ksq t := by
                rw [Finset.mul_sum]
            _ ≤ ∑ t ∈ Finset.range T₁, 2 * c t * Ksq t := by
                refine Finset.sum_le_sum fun t ht ↦ ?_
                rw [Finset.mem_range] at ht
                have hK_t_nn : 0 ≤ Ksq t := sub_nonneg.mpr (hxTimeStar t (Set.mem_univ xStar))
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (hc_anti t T₁ ht.le) zero_le_two) hK_t_nn
            _ = 2 * ∑ t ∈ Finset.range T₁, c t * Ksq t := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ ↦ by ring
        have hbridge : ∑ t ∈ Finset.range T₁, Vreg t + W * a T₁ * d T₁ ≤
            2 * B₁ + 2 * ∑ t ∈ Finset.range T₁, c t * Ksq t := by
          have heq : ∑ t ∈ Finset.range T₁, Vreg t + W * a T₁ * d T₁ =
              (∑ t ∈ Finset.range T₁, Vreg t + a T₁ * d T₁) + (W - 1) * (a T₁ * d T₁) := by ring
          have hmul1 : (W - 1) * (a T₁ * d T₁) ≤ (W - 1) * (B₁ + ∑ t ∈ Finset.range T₁, Ksq t) :=
            mul_le_mul_of_nonneg_left haT1_bound (sub_nonneg.mpr hW_bounds.1)
          have hmul2 : W * B₁ ≤ 2 * B₁ := mul_le_mul_of_nonneg_right hW_bounds.2 hB₁_nn
          linarith
        have hsplit_noise : ∑ t ∈ Finset.range T, noise t =
            ∑ t ∈ Finset.range T₁, noise t + ∑ t ∈ Finset.Ico T₁ T, noise t :=
          (Finset.sum_range_add_sum_Ico noise hT₁_le).symm
        have hsplit_K : ∑ t ∈ Finset.range T, c t * Ksq t =
            ∑ t ∈ Finset.range T₁, c t * Ksq t + ∑ t ∈ Finset.Ico T₁ T, c t * Ksq t :=
          (Finset.sum_range_add_sum_Ico (fun t ↦ c t * Ksq t) hT₁_le).symm
        linarith
    have hd0_eq : 2 * (a 0 * d 0) = (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 := by
      have h0 : (fun ω : ℕ × Fin M → Ξ ↦ ‖xVirtual 0 ω - xStar‖ ^ 2) =
          fun _ ↦ ‖x₁ - xStar‖ ^ 2 := by
        funext ω
        simp [xVirtual, xClient]
      have hd0 : d 0 = ‖x₁ - xStar‖ ^ 2 := by
        dsimp [d]
        rw [h0, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      rw [hd0]
      dsimp [a]
      ring
    have hearly_split : 2 * ∑ t ∈ Finset.range T₁, c t * instErr t =
        earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar +
          2 * ∑ t ∈ Finset.range T₁, c t * Ksq t := by
      rw [earlyRoundPenaltyStronglyConvex_def, hfilter_eq]
      dsimp only [xVirtual, xClient, ξ]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hc2 : 2 * c t = 8 * L / (μ * ((t : ℝ) + s + 1)) +
          288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + s + 1) ^ 2) := by
        dsimp [c]
        ring
      have hv' : ∫ ω, (fGlobal t (fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁
            (fun t m ω ↦ ω (t, m))) t ω) - fGlobal t xStar) ∂P = instErr t - Ksq t := hVreg_eq t
      rw [hv', ← hc2]
      ring
    have hK_comb := stronglyConvex_weighted_K_bounds hμ hμL hT hτ hT₁_le
      ((Nat.min_le_right T (t₀ - (s + 1))).trans (Nat.sub_le t₀ (s + 1)))
      hK_nn (fun t ht ↦ temporalHeterogeneitySq_le_max fGlobal xStar xTimeStar ht) (s := s)
    have hσ_log_le := stronglyConvex_sigma_log_bound hμ hT σ (s := s)
    have hτ1_sq : ((τ : ℝ) - 1) ^ 2 ≤ (τ : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hce_drift_le : 2 * ∑ t ∈ Finset.range T, (3 * L ^ 2 / μ) * Vce t ≤
        (192 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
        (1480 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
          maxSpatialHeterogeneitySq gradLocal gradGlobal X T := by
      have hce_sh := sum_consensusError_shifted_le f gradF D σ τ x₁ hτ hμ hsmooth
        hgradF hgradF_memLp hvar hX_bdd hX_conv s hs T hx_mem
      have heq : 2 * ∑ t ∈ Finset.range T, (3 * L ^ 2 / μ) * Vce t =
          (6 * L ^ 2 / μ) * ∑ t ∈ Finset.range T, Vce t := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [heq]
      have hm := mul_le_mul_of_nonneg_left hce_sh (by positivity : 0 ≤ 6 * L ^ 2 / μ)
      have h1 : (6 * L ^ 2 / μ) * ((32 * ((τ : ℝ) - 1) / μ ^ 2) * maxGradVarianceSq σ T) =
          (192 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T := by ring
      have h2 : (6 * L ^ 2 / μ) * ((64 * ((τ : ℝ) - 1) ^ 2 / μ ^ 2) *
            maxSpatialHeterogeneitySq gradLocal gradGlobal X T) ≤
          (1480 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
            maxSpatialHeterogeneitySq gradLocal gradGlobal X T := by
        have h384 : (384 * L ^ 2 / μ ^ 3 * maxSpatialHeterogeneitySq gradLocal gradGlobal X T) *
              ((τ : ℝ) - 1) ^ 2 ≤
            (384 * L ^ 2 / μ ^ 3 * maxSpatialHeterogeneitySq gradLocal gradGlobal X T) *
              (τ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hτ1_sq (by positivity)
        have hnn : 0 ≤ L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3 *
            maxSpatialHeterogeneitySq gradLocal gradGlobal X T := by positivity
        linarith [show (6 * L ^ 2 / μ) * ((64 * ((τ : ℝ) - 1) ^ 2 / μ ^ 2) *
            maxSpatialHeterogeneitySq gradLocal gradGlobal X T) =
            (384 * L ^ 2 / μ ^ 3 * maxSpatialHeterogeneitySq gradLocal gradGlobal X T) *
              ((τ : ℝ) - 1) ^ 2 by ring,
          show (384 * L ^ 2 / μ ^ 3 * maxSpatialHeterogeneitySq gradLocal gradGlobal X T) *
            (τ : ℝ) ^ 2 = 384 * (L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3 *
              maxSpatialHeterogeneitySq gradLocal gradGlobal X T) by ring,
          show (1480 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
            maxSpatialHeterogeneitySq gradLocal gradGlobal X T =
            1480 * (L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3 *
              maxSpatialHeterogeneitySq gradLocal gradGlobal X T) by ring]
      rw [mul_add] at hm
      linarith
    have hnoise_split : 2 * ∑ t ∈ Finset.range T, noise t =
        2 * ∑ t ∈ Finset.range T, (3 * L ^ 2 / μ) * Vce t +
        2 * ∑ t ∈ Finset.range T, (10 / (M * μ * ((t : ℝ) + (s : ℝ) + 1))) * σsq t := by
      dsimp [noise]
      rw [Finset.sum_add_distrib, mul_add]
    have hrhs_expand :
        (20 * maxGradVarianceSq σ T / (M * μ) +
          8 * L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T / μ) * (1 + Real.log T) +
        (192 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
        (1480 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
          (maxSpatialHeterogeneitySq gradLocal gradGlobal X T +
            L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
        (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 +
        earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar =
        (20 * maxGradVarianceSq σ T / (M * μ)) * (1 + Real.log T) +
        (8 * L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T / μ) * (1 + Real.log T) +
        (192 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
        (1480 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
          maxSpatialHeterogeneitySq gradLocal gradGlobal X T +
        (1480 * L ^ 3 * (τ : ℝ) ^ 2 / μ ^ 3) *
          maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T +
        (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 +
        earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar := by ring
    dsimp only [c, Ksq] at hK_comb
    linarith
  · push Not at hX_ne
    have hv_eq : ∀ t < T, ∀ ω, xVirtual t ω = xStar := fun t ht ω ↦
      hX_ne (xVirtual t ω) (fedSeaVirtualIter_mem_of_mem hX_conv fun m ↦ hx_mem t ht m ω)
        xStar hxStar
    have hvreg0 : ∑ t ∈ Finset.range T, ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have hfn : (fun ω ↦ fGlobal t (xVirtual t ω) - fGlobal t xStar) = fun _ ↦ 0 :=
          funext fun ω ↦ by rw [hv_eq t (Finset.mem_range.mp ht) ω, sub_self]
        rw [hfn, integral_zero]
    have hearly0 : earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar = 0 := by
      rw [earlyRoundPenaltyStronglyConvex_def]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have hfn : (fun ω : ℕ × Fin M → Ξ ↦ fGlobal t (xVirtual t ω) - fGlobal t xStar) =
          fun _ ↦ 0 := funext fun ω ↦ by rw [hv_eq t htT ω, sub_self]
      change _ * ∫ ω : ℕ × Fin M → Ξ, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P = 0
      rw [hfn, integral_zero, mul_zero]
    rw [hvreg0, hearly0]
    positivity

end StronglyConvexVirtual

end Papers.arxiv_2604_19336
