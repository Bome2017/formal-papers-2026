module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaito Harada, Taisuke Izumi, "A Simple
   Algorithm for the Directed Multiple Source Replacement Paths Problem", arXiv:2608.16615,
   https://arxiv.org/abs/2608.16615. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_16615.BFS
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiscale Landmarks, Near/Far Classification, and the Far-State Decomposition Lemma

This module formalizes Section 2 of Harada and Izumi, *A Simple Algorithm for the Directed
Multiple Source Replacement Paths Problem* (`arXiv:2608.16615`, lines 323–443):

- Distance scales `Δ_k = (c + 5) · 2^k · √(n / σ) · log₂ n` and top level
  `ℓ = ⌊log₂ √(σ n)⌋`.
- Independent multiscale landmark sampling `L_k` (`0 ≤ k ≤ ℓ`) with vertex sampling probability
  `p_k = 2^{-k} √(σ / n)` via `bernoulliPMF` and `Cslib.Probability.PMF.pi`.
- **Lemma 2 (`lem:landmark-size`)** and **Corollary 3**: high-probability upper bounds on
  `|L_k|` and `|L| = |⋃_k L_k|` via `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`.
- **Definition 4 (`def:near-far`)**: classification of every state `(t, e)` as either *near*
  or *`k`-far* for a unique `0 ≤ k ≤ ℓ`.
- **Lemma 5 (`lem:far`)**: deterministic lower bound and high-probability exact landmark
  decomposition for all sources `s ∈ S` and all `k`-far states `(t, e)` simultaneously.

## Main definitions

- `Papers.arxiv_2608_16615.delta`, `Papers.arxiv_2608_16615.maxLevel`,
  `Papers.arxiv_2608_16615.sampleProb`: multiscale parameters.
- `Papers.arxiv_2608_16615.landmarkPMF`: joint product PMF of all landmark levels.
- `Papers.arxiv_2608_16615.IsNear`, `Papers.arxiv_2608_16615.IsKFar`: state classification.
- `Papers.arxiv_2608_16615.farLandmarkMin`: the landmark-decomposition minimum in `ℕ∞`.
- `Papers.arxiv_2608_16615.LandmarkSizeEvent`, `Papers.arxiv_2608_16615.FarDecompEvent`:
  the two high-probability good events.

## Main results

- `Papers.arxiv_2608_16615.landmark_size_whp` (Lemma 2, `lem:landmark-size`).
- `Papers.arxiv_2608_16615.total_landmarks_whp` (Corollary 3).
- `Papers.arxiv_2608_16615.state_partition` (Definition 4 remark).
- `Papers.arxiv_2608_16615.far_state_dist_le_farLandmarkMin` and
  `Papers.arxiv_2608_16615.far_state_decomposition_whp` (Lemma 5, `lem:far`).
-/

public section

namespace Papers.arxiv_2608_16615

open scoped ENNReal NNReal
open Cslib.Probability.PMF

/-! ### Multiscale parameters and elementary inequalities -/

/-- Distance scale `Δ_k = (c + 5) · 2^k · √(n / σ) · log₂ n` (`arXiv:2608.16615`, Section 2.1). -/
noncomputable def delta (c : ℝ) (n σ k : ℕ) : ℝ :=
  (c + 5) * (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) / (σ : ℝ)) * Real.logb 2 (n : ℝ)

/-- Explicit formula for `delta c n σ k`. -/
theorem delta_eq (c : ℝ) (n σ k : ℕ) :
    delta c n σ k = (c + 5) * (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) / (σ : ℝ)) * Real.logb 2 (n : ℝ) :=
  by rfl

/-- Top landmark level `ℓ = ⌊log₂ √(σ n)⌋` (`arXiv:2608.16615`, Section 2.2), computed exactly
as `Nat.log 2 (Nat.sqrt (σ * n))` (proved equal to `Nat.floor (Real.logb 2 (Real.sqrt (σ * n)))`
in `maxLevel_eq_floor_logb_sqrt`). -/
def maxLevel (n σ : ℕ) : ℕ :=
  Nat.log 2 (Nat.sqrt (σ * n))

/-- Exact identity `maxLevel n σ = ⌊log₂ √(σ n)⌋` for all `n, σ : ℕ`. -/
theorem maxLevel_eq_floor_logb_sqrt (n σ : ℕ) :
    maxLevel n σ = Nat.floor (Real.logb 2 (Real.sqrt ((σ : ℝ) * (n : ℝ)))) := by
  unfold maxLevel
  by_cases h0 : σ * n = 0
  · have hcast : (σ : ℝ) * (n : ℝ) = 0 := by exact_mod_cast h0
    simp [h0, hcast]
  · have hpos : 1 ≤ σ * n := Nat.pos_of_ne_zero h0
    have hsqrt_pos : 1 ≤ Nat.sqrt (σ * n) := Nat.le_sqrt.mpr (by simpa using hpos)
    have hsn_pos : (0 : ℝ) < (σ : ℝ) * (n : ℝ) := by exact_mod_cast (show 0 < σ * n by omega)
    have hsqrt_rpos : 0 < Real.sqrt ((σ : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr hsn_pos
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((σ : ℝ) * (n : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hpos)
    have hlog_nonneg : 0 ≤ Real.logb 2 (Real.sqrt ((σ : ℝ) * (n : ℝ))) :=
      Real.logb_nonneg (b := 2) (by norm_num) hsqrt_ge1
    symm
    rw [Nat.floor_eq_iff hlog_nonneg]
    constructor
    · rw [Real.le_logb_iff_rpow_le (by norm_num) hsqrt_rpos, Real.rpow_natCast]
      have h1 : 2 ^ Nat.log 2 (Nat.sqrt (σ * n)) ≤ Nat.sqrt (σ * n) :=
        Nat.pow_log_le_self 2 (by omega)
      have h2 : (2 ^ Nat.log 2 (Nat.sqrt (σ * n))) ^ 2 ≤ σ * n := by
        simpa only [sq] using Nat.le_sqrt.mp h1
      have h2r : (((2 : ℝ) ^ Nat.log 2 (Nat.sqrt (σ * n))) ^ 2) ≤ (σ : ℝ) * (n : ℝ) := by
        exact_mod_cast h2
      calc
        (2 : ℝ) ^ Nat.log 2 (Nat.sqrt (σ * n))
            = Real.sqrt (((2 : ℝ) ^ Nat.log 2 (Nat.sqrt (σ * n))) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((σ : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt h2r
    · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hsqrt_rpos,
        show (2 : ℝ) ^ (((Nat.log 2 (Nat.sqrt (σ * n)) : ℕ) : ℝ) + 1) =
          (2 : ℝ) ^ (Nat.log 2 (Nat.sqrt (σ * n)) + 1) by
            rw [← Real.rpow_natCast]; push_cast; rfl]
      have h1 : Nat.sqrt (σ * n) < 2 ^ (Nat.log 2 (Nat.sqrt (σ * n)) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : σ * n < (2 ^ (Nat.log 2 (Nat.sqrt (σ * n)) + 1)) ^ 2 := by
        by_contra hle
        push Not at hle
        have := Nat.le_sqrt.mpr (by simpa only [sq] using hle)
        omega
      have h2r : (σ : ℝ) * (n : ℝ) < ((2 : ℝ) ^ (Nat.log 2 (Nat.sqrt (σ * n)) + 1)) ^ 2 := by
        exact_mod_cast h2
      calc
        Real.sqrt ((σ : ℝ) * (n : ℝ))
            < Real.sqrt (((2 : ℝ) ^ (Nat.log 2 (Nat.sqrt (σ * n)) + 1)) ^ 2) :=
              Real.sqrt_lt_sqrt (by positivity) h2r
        _ = (2 : ℝ) ^ (Nat.log 2 (Nat.sqrt (σ * n)) + 1) := Real.sqrt_sq (by positivity)

/-- Sampling probability `p_k = 2^{-k} · √(σ / n)` at level `k` (`arXiv:2608.16615`, §2.2). -/
noncomputable def sampleProb (n σ k : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ k) * Real.sqrt ((σ : ℝ) / (n : ℝ))

/-- `ℝ≥0`-valued sampling probability at level `k`. -/
noncomputable def sampleProbNN (n σ k : ℕ) : ℝ≥0 :=
  Real.toNNReal (sampleProb n σ k)

/-- `log 2 < 1`, proved directly from `1 + 1 < exp 1`. -/
theorem log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h

/-- For `n ≥ 2`, `1 ≤ log₂ n`. -/
theorem one_le_logb_two {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  simpa using hn'

/-- For `n ≥ 2`, `log n ≤ log₂ n` (since `0 < log 2 < 1`). -/
theorem log_le_logb_two {n : ℕ} (hn : 2 ≤ n) : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  rw [Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := log_two_lt_one.le
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  exact (le_div_iff₀ hlog2_pos).mpr (by nlinarith)

/-- For `n ≥ 2` and `a ≥ 0`, `exp (-a * log₂ n) ≤ n ^ (-a)`. -/
theorem exp_neg_mul_logb_le_rpow {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-(a * Real.logb 2 (n : ℝ))) ≤ (n : ℝ) ^ (-a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
  have hlog := log_le_logb_two hn
  nlinarith

/-- For `n ≥ 2` and `c ≥ 0`, `2 * n ^ (-(c + 1)) ≤ n ^ (-c)`. -/
theorem two_mul_rpow_neg_add_one_le {n : ℕ} (hn : 2 ≤ n) {c : ℝ} :
    2 * (n : ℝ) ^ (-(c + 1)) ≤ (n : ℝ) ^ (-c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ (-(c + 1)) = (n : ℝ) ^ (-c) * (n : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  rw [h1, Real.rpow_neg_one]
  have hpos : 0 ≤ (n : ℝ) ^ (-c) := (Real.rpow_pos_of_pos hn_pos _).le
  calc
    2 * ((n : ℝ) ^ (-c) * (n : ℝ)⁻¹)
        = (n : ℝ) ^ (-c) * (2 * (n : ℝ)⁻¹) := by ring
    _ ≤ (n : ℝ) ^ (-c) * 1 := by
        gcongr
        rw [mul_inv_le_iff₀ hn_pos, one_mul]
        exact hn2
    _ = (n : ℝ) ^ (-c) := mul_one _

/-- For `n ≥ 1`, `σ ≥ 1`, `2 ^ maxLevel n σ ≤ √(σ n)`. -/
theorem two_pow_maxLevel_le_sqrt {n σ : ℕ} (hn : 1 ≤ n) (hσ : 1 ≤ σ) :
    (2 : ℝ) ^ maxLevel n σ ≤ Real.sqrt ((σ : ℝ) * (n : ℝ)) := by
  have hsn : (1 : ℝ) ≤ (σ : ℝ) * (n : ℝ) := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hσ' : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
    nlinarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((σ : ℝ) * (n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hsn
  have hlog_nonneg : 0 ≤ Real.logb 2 (Real.sqrt ((σ : ℝ) * (n : ℝ))) :=
    Real.logb_nonneg (by norm_num) hsqrt_ge1
  have hfl : ((maxLevel n σ : ℕ) : ℝ) ≤ Real.logb 2 (Real.sqrt ((σ : ℝ) * (n : ℝ))) := by
    rw [maxLevel_eq_floor_logb_sqrt]
    exact Nat.floor_le hlog_nonneg
  rw [← Real.rpow_natCast]
  exact (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mp hfl

/-- For `n ≥ 1`, `σ ≥ 1`, `√(σ n) < 2 ^ (maxLevel n σ + 1)`. -/
theorem sqrt_lt_two_pow_maxLevel_succ {n σ : ℕ} (hn : 1 ≤ n) (hσ : 1 ≤ σ) :
    Real.sqrt ((σ : ℝ) * (n : ℝ)) < (2 : ℝ) ^ (maxLevel n σ + 1) := by
  have hsn_pos : (0 : ℝ) < (σ : ℝ) * (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((σ : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr hsn_pos
  have hlt : Real.logb 2 (Real.sqrt ((σ : ℝ) * (n : ℝ))) < ((maxLevel n σ : ℕ) : ℝ) + 1 := by
    rw [maxLevel_eq_floor_logb_sqrt]
    exact Nat.lt_floor_add_one _
  rw [show (2 : ℝ) ^ (maxLevel n σ + 1) = (2 : ℝ) ^ (((maxLevel n σ : ℕ) : ℝ) + 1) by
    rw [← Real.rpow_natCast]; push_cast; rfl]
  exact (Real.logb_lt_iff_lt_rpow (by norm_num) hsqrt_pos).mp hlt

/-- For `n ≥ 1`, `1 ≤ σ ≤ n`, `maxLevel n σ + 1 ≤ n`. -/
theorem maxLevel_add_one_le {n σ : ℕ} (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hσn : σ ≤ n) :
    maxLevel n σ + 1 ≤ n := by
  have h1 : (2 : ℝ) ^ maxLevel n σ ≤ (n : ℝ) := by
    calc
      (2 : ℝ) ^ maxLevel n σ ≤ Real.sqrt ((σ : ℝ) * (n : ℝ)) := two_pow_maxLevel_le_sqrt hn hσ
      _ ≤ Real.sqrt ((n : ℝ) * (n : ℝ)) := by
          apply Real.sqrt_le_sqrt
          have hσn' : (σ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hσn
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
      _ = (n : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg n)
  have hnat : 2 ^ maxLevel n σ ≤ n := by exact_mod_cast h1
  have hpow : maxLevel n σ + 1 ≤ 2 ^ maxLevel n σ := Nat.lt_two_pow_self
  omega

/-- For `n ≥ 2`, `1 ≤ σ ≤ n`, `(maxLevel n σ + 1 : ℝ) ≤ 2 * log₂ n`. -/
theorem maxLevel_add_one_le_two_mul_logb {n σ : ℕ} (hn : 2 ≤ n) (hσ : 1 ≤ σ) (hσn : σ ≤ n) :
    ((maxLevel n σ + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
  have hsn : Real.sqrt ((σ : ℝ) * (n : ℝ)) ≤ (n : ℝ) := by
    calc
      Real.sqrt ((σ : ℝ) * (n : ℝ)) ≤ Real.sqrt ((n : ℝ) * (n : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have hσn' : (σ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hσn
        nlinarith
      _ = (n : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg n)
  have hsqrt_pos : 0 < Real.sqrt ((σ : ℝ) * (n : ℝ)) := by
    apply Real.sqrt_pos.mpr
    have : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  have hfl : (maxLevel n σ : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [maxLevel_eq_floor_logb_sqrt]
    have hge1 : (1 : ℝ) ≤ Real.sqrt ((σ : ℝ) * (n : ℝ)) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have h1 := Nat.floor_le (Real.logb_nonneg (b := 2) (by norm_num) hge1)
    exact h1.trans (Real.logb_le_logb_of_le (by norm_num) hsqrt_pos hsn)
  have h1 := one_le_logb_two hn
  push_cast
  linarith

/-- Doubling relation `Δ_{k+1} = 2 · Δ_k`. -/
theorem delta_succ (c : ℝ) (n σ k : ℕ) :
    delta c n σ (k + 1) = 2 * delta c n σ k := by
  unfold delta
  rw [pow_succ]
  ring

/-- `Δ_k` is positive for `c ≥ 0`, `n ≥ 2`, `σ ≥ 1`. -/
theorem delta_pos {c : ℝ} (hc : 0 ≤ c) {n σ : ℕ} (hn : 2 ≤ n) (hσ : 1 ≤ σ) (k : ℕ) :
    0 < delta c n σ k := by
  unfold delta
  have hlog : 0 < Real.logb 2 (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_logb_two hn)
  have hdiv : (0 : ℝ) < (n : ℝ) / (σ : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 0 < σ by omega)
    exact div_pos ‹_› ‹_›
  have hsqrt : 0 < Real.sqrt ((n : ℝ) / (σ : ℝ)) := Real.sqrt_pos.mpr hdiv
  positivity

/-- Top scale exceeds `n`: for `c ≥ 0`, `n ≥ 2`, `1 ≤ σ ≤ n`, `n < Δ_{ℓ + 1}`. -/
theorem nat_lt_delta_maxLevel_succ {c : ℝ} (hc : 0 ≤ c) {n σ : ℕ} (hn : 2 ≤ n) (hσ : 1 ≤ σ) :
    (n : ℝ) < delta c n σ (maxLevel n σ + 1) := by
  unfold delta
  have h2 : Real.sqrt ((σ : ℝ) * (n : ℝ)) < (2 : ℝ) ^ (maxLevel n σ + 1) :=
    sqrt_lt_two_pow_maxLevel_succ (by omega) hσ
  have hlog : 1 ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 0 < σ by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hprod : Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.sqrt ((n : ℝ) / (σ : ℝ)) = (n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity),
      show (σ : ℝ) * (n : ℝ) * ((n : ℝ) / (σ : ℝ)) = (n : ℝ) * (n : ℝ) by field_simp,
      Real.sqrt_mul_self hn_pos.le]
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / (σ : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hn_pos hσ_pos)
  have hstep1 : (n : ℝ) < (2 : ℝ) ^ (maxLevel n σ + 1) * Real.sqrt ((n : ℝ) / (σ : ℝ)) := by
    calc
      (n : ℝ) = Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.sqrt ((n : ℝ) / (σ : ℝ)) := hprod.symm
      _ < (2 : ℝ) ^ (maxLevel n σ + 1) * Real.sqrt ((n : ℝ) / (σ : ℝ)) :=
        mul_lt_mul_of_pos_right h2 hsqrt_pos
  have h5 : (5 : ℝ) ≤ (c + 5) * Real.logb 2 (n : ℝ) := by nlinarith
  have hpos : 0 ≤ (2 : ℝ) ^ (maxLevel n σ + 1) * Real.sqrt ((n : ℝ) / (σ : ℝ)) := by positivity
  have hstep2 :
      5 * ((2 : ℝ) ^ (maxLevel n σ + 1) * Real.sqrt ((n : ℝ) / (σ : ℝ))) ≤
        ((c + 5) * Real.logb 2 (n : ℝ)) *
          ((2 : ℝ) ^ (maxLevel n σ + 1) * Real.sqrt ((n : ℝ) / (σ : ℝ))) :=
    mul_le_mul_of_nonneg_right h5 hpos
  have heq :
      (c + 5) * (2 : ℝ) ^ (maxLevel n σ + 1) * Real.sqrt ((n : ℝ) / (σ : ℝ)) *
          Real.logb 2 (n : ℝ) =
        ((c + 5) * Real.logb 2 (n : ℝ)) *
          ((2 : ℝ) ^ (maxLevel n σ + 1) * Real.sqrt ((n : ℝ) / (σ : ℝ))) := by ring
  linarith

/-- Product identity `p_k · Δ_k = (c + 5) · log₂ n`. -/
theorem sampleProb_mul_delta {c : ℝ} {n σ : ℕ} (hn : 1 ≤ n) (hσ : 1 ≤ σ) (k : ℕ) :
    sampleProb n σ k * delta c n σ k = (c + 5) * Real.logb 2 (n : ℝ) := by
  unfold sampleProb delta
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 0 < σ by omega)
  have hsqrt : Real.sqrt ((σ : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) / (σ : ℝ)) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (σ : ℝ) / (n : ℝ) * ((n : ℝ) / (σ : ℝ)) = 1 by field_simp,
      Real.sqrt_one]
  have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  calc
    1 / (2 : ℝ) ^ k * Real.sqrt ((σ : ℝ) / (n : ℝ)) *
        ((c + 5) * (2 : ℝ) ^ k * Real.sqrt ((n : ℝ) / (σ : ℝ)) * Real.logb 2 (n : ℝ))
        = (c + 5) * ((2 : ℝ) ^ k / (2 : ℝ) ^ k) *
            (Real.sqrt ((σ : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) / (σ : ℝ))) *
            Real.logb 2 (n : ℝ) := by ring
    _ = (c + 5) * 1 * 1 * Real.logb 2 (n : ℝ) := by rw [div_self h2ne, hsqrt]
    _ = (c + 5) * Real.logb 2 (n : ℝ) := by ring

/-- `0 ≤ sampleProb n σ k`. -/
theorem sampleProb_nonneg (n σ k : ℕ) : 0 ≤ sampleProb n σ k := by
  unfold sampleProb
  positivity

/-- For `1 ≤ σ ≤ n`, `sampleProb n σ k ≤ 1`. -/
theorem sampleProb_le_one {n σ : ℕ} (hσ : 1 ≤ σ) (hσn : σ ≤ n) (k : ℕ) :
    sampleProb n σ k ≤ 1 := by
  unfold sampleProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdiv : (σ : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast hσn
  have hsqrt : Real.sqrt ((σ : ℝ) / (n : ℝ)) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hdiv
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hinv : 1 / (2 : ℝ) ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hpow
  nlinarith [Real.sqrt_nonneg ((σ : ℝ) / (n : ℝ))]

/-- `sampleProbNN n σ k ≤ 1` when `1 ≤ σ ≤ n`. -/
theorem sampleProbNN_le_one {n σ : ℕ} (hσ : 1 ≤ σ) (hσn : σ ≤ n) (k : ℕ) :
    sampleProbNN n σ k ≤ 1 := by
  unfold sampleProbNN
  exact Real.toNNReal_le_one.mpr (sampleProb_le_one hσ hσn k)

/-- Coercion of `sampleProbNN` back to `ℝ`. -/
theorem coe_sampleProbNN (n σ k : ℕ) : (sampleProbNN n σ k : ℝ) = sampleProb n σ k :=
  Real.coe_toNNReal _ (sampleProb_nonneg n σ k)

/-! ### Multiscale landmark sampling distribution -/

/-- Bernoulli distribution on `Bool` with parameter `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])

@[simp]
theorem bernoulliPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp true = (p : ℝ≥0∞) := by rfl

@[simp]
theorem bernoulliPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp false = ((1 - p : ℝ≥0) : ℝ≥0∞) := by rfl

/-- Outcome of multiscale landmark sampling: for each level `k ∈ {0, ..., ℓ}` and each vertex
`v : Fin n`, a Boolean indicating whether `v ∈ L_k`. -/
abbrev LandmarkSample (n σ : ℕ) : Type :=
  Fin (maxLevel n σ + 1) → Fin n → Bool

/-- Independent Bernoulli sampling of level `k` landmarks with probability `p_k`. -/
noncomputable def levelPMF (n σ : ℕ) (hσ : 1 ≤ σ) (hσn : σ ≤ n)
    (k : Fin (maxLevel n σ + 1)) : PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin n =>
    bernoulliPMF (sampleProbNN n σ k.1) (sampleProbNN_le_one hσ hσn k.1)

/-- Joint product distribution over all landmark levels `0, ..., ℓ`. -/
noncomputable def landmarkPMF (n σ : ℕ) (hσ : 1 ≤ σ) (hσn : σ ≤ n) :
    PMF (LandmarkSample n σ) :=
  Cslib.Probability.PMF.pi (levelPMF n σ hσ hσn)

/-- The set `L_k` of sampled landmarks at level `k`. -/
def landmarkSet {n σ : ℕ} (L : LandmarkSample n σ) (k : Fin (maxLevel n σ + 1)) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => L k v = true

/-- The union `L = ⋃_{k=0}^ℓ L_k` of all sampled landmarks. -/
def allLandmarks {n σ : ℕ} (L : LandmarkSample n σ) : Finset (Fin n) :=
  Finset.univ.biUnion (landmarkSet L)

/-- Computable nodup list of landmarks at level `k`. -/
def landmarkList {n σ : ℕ} (L : LandmarkSample n σ) (k : Fin (maxLevel n σ + 1)) :
    List (Fin n) :=
  (List.finRange n).filter fun v => L k v

/-- Membership in `landmarkList L k` is equivalent to membership in `landmarkSet L k`. -/
theorem mem_landmarkList_iff {n σ : ℕ} (L : LandmarkSample n σ)
    (k : Fin (maxLevel n σ + 1)) (v : Fin n) :
    v ∈ landmarkList L k ↔ v ∈ landmarkSet L k := by
  simp [landmarkList, landmarkSet, List.mem_finRange]

/-- `landmarkList L k` has no duplicate vertices. -/
theorem landmarkList_nodup {n σ : ℕ} (L : LandmarkSample n σ) (k : Fin (maxLevel n σ + 1)) :
    (landmarkList L k).Nodup :=
  (List.nodup_finRange n).filter _

/-- The length of `landmarkList L k` equals `(landmarkSet L k).card`. -/
theorem length_landmarkList {n σ : ℕ} (L : LandmarkSample n σ) (k : Fin (maxLevel n σ + 1)) :
    (landmarkList L k).length = (landmarkSet L k).card := by
  rw [← List.toFinset_card_of_nodup (landmarkList_nodup L k)]
  congr 1
  ext v
  simp [mem_landmarkList_iff]

/-! ### Helper lemmas for PMF preimages and finite union bounds -/

/-- Event probability under a mapped PMF equals the preimage probability. -/
private theorem toOuterMeasure_map_eq {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have hs : MeasurableSet s := trivial
  have hfs : MeasurableSet (f ⁻¹' s) := trivial
  have hf : Measurable f := fun _ _ => trivial
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs,
      ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hfs,
      ← PMF.toMeasure_map f p hf,
      MeasureTheory.Measure.map_apply hf hs]

/-- Preimage of an event at level `k` under `landmarkPMF` has the same probability as under
`levelPMF`. -/
private theorem landmarkPMF_eval_toReal {n σ : ℕ} (hσ : 1 ≤ σ) (hσn : σ ≤ n)
    (k : Fin (maxLevel n σ + 1)) (E : Set (Fin n → Bool)) :
    ((landmarkPMF n σ hσ hσn).toOuterMeasure {L | L k ∈ E}).toReal =
      ((levelPMF n σ hσ hσn k).toOuterMeasure E).toReal := by
  have hmap : (landmarkPMF n σ hσ hσn).map (fun L => L k) = levelPMF n σ hσ hσn k :=
    Cslib.Probability.PMF.pi_map_eval (levelPMF n σ hσ hσn) k
  rw [← hmap, toOuterMeasure_map_eq]
  rfl

/-- Finite union bound in `ℝ` for `PMF.toOuterMeasure`. -/
theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤
      ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
      ext x; simp
    rw [hunion, Finset.sum_insert ha]
    have hle : p.toOuterMeasure (E a ∪ ⋃ i ∈ s, E i) ≤
        p.toOuterMeasure (E a) + p.toOuterMeasure (⋃ i ∈ s, E i) :=
      MeasureTheory.measure_union_le _ _
    have hreal : (p.toOuterMeasure (E a ∪ ⋃ i ∈ s, E i)).toReal ≤
        (p.toOuterMeasure (E a)).toReal + (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal :=
      ENNReal.toReal_le_add hle (toOuterMeasure_ne_top p _) (toOuterMeasure_ne_top p _)
    linarith

/-- Complement lower bound in `ℝ`: if `Pr[Eᶜ] ≤ ε`, then `1 - ε ≤ Pr[E]`. -/
theorem one_sub_le_toOuterMeasure_toReal_of_compl {α : Type*} (p : PMF α) (E : Set α) {ε : ℝ}
    (h : (p.toOuterMeasure Eᶜ).toReal ≤ ε) :
    1 - ε ≤ (p.toOuterMeasure E).toReal := by
  have hsum := toOuterMeasure_toReal_add_compl p E
  linarith

/-! ### Lemma 2 (`lem:landmark-size`) and Corollary 3 -/

/-- Good event of Lemma 2 (`lem:landmark-size`): every landmark level `k` has size at most
`(3 c + 7) √(σ n) log₂ n / 2^k`. -/
def LandmarkSizeEvent (c : ℝ) (n σ : ℕ) : Set (LandmarkSample n σ) :=
  {L | ∀ k : Fin (maxLevel n σ + 1),
    ((landmarkSet L k).card : ℝ) ≤
      (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) / (2 : ℝ) ^ k.1}

/-- Extract the level-`k` landmark cardinality bound from `L ∈ LandmarkSizeEvent c n σ`. -/
theorem LandmarkSizeEvent.card_le {c : ℝ} {n σ : ℕ} {L : LandmarkSample n σ}
    (hL : L ∈ LandmarkSizeEvent c n σ) (k : Fin (maxLevel n σ + 1)) :
    ((landmarkSet L k).card : ℝ) ≤
      (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) / (2 : ℝ) ^ k.1 :=
  hL k

/-- Single-level Chernoff bound in Lemma 2 (`lem:landmark-size`, `arXiv:2608.16615`, L347–361). -/
private theorem landmark_size_single_fail_le {c : ℝ} (hc : 0 ≤ c) {n σ : ℕ} (hn : 2 ≤ n)
    (hσ : 1 ≤ σ) (hσn : σ ≤ n) (k : Fin (maxLevel n σ + 1)) :
    ((landmarkPMF n σ hσ hσn).toOuterMeasure
      {L | ¬ (((landmarkSet L k).card : ℝ) ≤
        (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) /
          (2 : ℝ) ^ k.1)}).toReal ≤ (n : ℝ) ^ (-(c + 2)) := by
  let score : Fin n → Bool → ℝ := fun _ b => if b then 1 else 0
  let μ : ℝ := Real.sqrt ((σ : ℝ) * (n : ℝ)) / (2 : ℝ) ^ k.1
  let δ : ℝ := 3 * (c + 2) * Real.logb 2 (n : ℝ)
  have hlog : 1 ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
  have hδ_ge1 : 1 ≤ δ := by dsimp only [δ]; nlinarith
  have hδ_nonneg : 0 ≤ δ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 0 < σ by omega)
  have hmean_eq :
      (∑ i : Fin n, ∑ b : Bool,
        (bernoulliPMF (sampleProbNN n σ k.1) (sampleProbNN_le_one hσ hσn k.1) b).toReal *
          score i b) = μ := by
    have hterm (i : Fin n) :
        (∑ b : Bool,
          (bernoulliPMF (sampleProbNN n σ k.1) (sampleProbNN_le_one hσ hσn k.1) b).toReal *
            score i b) = sampleProb n σ k.1 := by
      simp [score, coe_sampleProbNN]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold sampleProb
    dsimp only [μ]
    have hsqrt : (n : ℝ) * Real.sqrt ((σ : ℝ) / (n : ℝ)) = Real.sqrt ((σ : ℝ) * (n : ℝ)) := by
      calc
        (n : ℝ) * Real.sqrt ((σ : ℝ) / (n : ℝ))
            = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt ((σ : ℝ) / (n : ℝ)) := by
              rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt ((n : ℝ) ^ 2 * ((σ : ℝ) / (n : ℝ))) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((σ : ℝ) * (n : ℝ)) := by congr 1; field_simp
    calc
      (n : ℝ) * (1 / (2 : ℝ) ^ k.1 * Real.sqrt ((σ : ℝ) / (n : ℝ)))
          = ((n : ℝ) * Real.sqrt ((σ : ℝ) / (n : ℝ))) / (2 : ℝ) ^ k.1 := by ring
      _ = Real.sqrt ((σ : ℝ) * (n : ℝ)) / (2 : ℝ) ^ k.1 := by rw [hsqrt]
  have hcard_eq (f : Fin n → Bool) :
      ((Finset.univ.filter fun v : Fin n => f v = true).card : ℝ) = ∑ i : Fin n, score i (f i) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases f i <;> simp [score]
  have hthresh : (1 + δ) * μ ≤
      (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) / (2 : ℝ) ^ k.1 := by
    dsimp only [δ, μ]
    have hpos : 0 ≤ Real.sqrt ((σ : ℝ) * (n : ℝ)) / (2 : ℝ) ^ k.1 := by positivity
    have hcoeff : 1 + 3 * (c + 2) * Real.logb 2 (n : ℝ) ≤ (3 * c + 7) * Real.logb 2 (n : ℝ) := by
      nlinarith
    calc
      (1 + 3 * (c + 2) * Real.logb 2 (n : ℝ)) * (Real.sqrt ((σ : ℝ) * (n : ℝ)) / (2 : ℝ) ^ k.1)
          ≤ ((3 * c + 7) * Real.logb 2 (n : ℝ)) * (Real.sqrt ((σ : ℝ) * (n : ℝ)) / (2 : ℝ) ^ k.1) :=
            mul_le_mul_of_nonneg_right hcoeff hpos
      _ = (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) / (2 : ℝ) ^ k.1 := by
            ring
  have hsub :
      {f : Fin n → Bool | ¬ (((Finset.univ.filter fun v : Fin n => f v = true).card : ℝ) ≤
        (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) / (2 : ℝ) ^ k.1)} ⊆
      {f : Fin n → Bool | (1 + δ) * μ ≤ ∑ i : Fin n, score i (f i)} := by
    intro f hf
    simp only [Set.mem_ofPred_eq, not_le] at hf ⊢
    rw [← hcard_eq f]
    linarith
  have hchernoff :=
    Cslib.Probability.PMF.pi_sum_ge_one_add_mul
      (p := fun _ : Fin n =>
        bernoulliPMF (sampleProbNN n σ k.1) (sampleProbNN_le_one hσ hσn k.1))
      score
      (fun _ b _ => by cases b <;> simp [score])
      (μ := μ) (δ := δ) (le_of_eq hmean_eq) hδ_nonneg
  have hμ_ge1 : 1 ≤ μ := by
    dsimp only [μ]
    rw [one_le_div (by positivity)]
    have hk_le : k.1 ≤ maxLevel n σ := Nat.lt_succ_iff.mp k.isLt
    calc
      (2 : ℝ) ^ k.1 ≤ (2 : ℝ) ^ maxLevel n σ := pow_le_pow_right₀ (by norm_num) hk_le
      _ ≤ Real.sqrt ((σ : ℝ) * (n : ℝ)) := two_pow_maxLevel_le_sqrt (by omega) hσ
  have hexp_le : Real.exp (-(δ ^ 2 * μ / (2 + δ))) ≤ (n : ℝ) ^ (-(c + 2)) := by
    have hdiv_ge : (c + 2) * Real.logb 2 (n : ℝ) ≤ δ ^ 2 * μ / (2 + δ) := by
      have h2d_pos : 0 < 2 + δ := by linarith
      rw [le_div_iff₀ h2d_pos]
      have h1 : 2 + δ ≤ 3 * δ := by linarith
      have h2 : δ / 3 = (c + 2) * Real.logb 2 (n : ℝ) := by dsimp only [δ]; ring
      have h3 : (c + 2) * Real.logb 2 (n : ℝ) * (2 + δ) ≤ δ ^ 2 := by
        rw [← h2]
        nlinarith
      have h4 : δ ^ 2 ≤ δ ^ 2 * μ := by nlinarith [sq_nonneg δ]
      linarith
    calc
      Real.exp (-(δ ^ 2 * μ / (2 + δ)))
          ≤ Real.exp (-((c + 2) * Real.logb 2 (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (n : ℝ) ^ (-(c + 2)) := exp_neg_mul_logb_le_rpow hn (by linarith)
  rw [show {L : LandmarkSample n σ | ¬ (((landmarkSet L k).card : ℝ) ≤
        (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) / (2 : ℝ) ^ k.1)} =
      {L : LandmarkSample n σ | L k ∈
        {f : Fin n → Bool | ¬ (((Finset.univ.filter fun v : Fin n => f v = true).card : ℝ) ≤
          (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) / (2 : ℝ) ^ k.1)}} by
    rfl]
  rw [landmarkPMF_eval_toReal hσ hσn k]
  exact (toOuterMeasure_toReal_mono (levelPMF n σ hσ hσn k) hsub).trans
    (hchernoff.trans hexp_le)

/-- Failure probability of Lemma 2 (`lem:landmark-size`) is at most `n ^ (-(c + 1))`. -/
theorem landmark_size_fail_le {c : ℝ} (hc : 0 ≤ c) {n σ : ℕ} (hn : 2 ≤ n)
    (hσ : 1 ≤ σ) (hσn : σ ≤ n) :
    ((landmarkPMF n σ hσ hσn).toOuterMeasure (LandmarkSizeEvent c n σ)ᶜ).toReal ≤
      (n : ℝ) ^ (-(c + 1)) := by
  let bad : Fin (maxLevel n σ + 1) → Set (LandmarkSample n σ) := fun k =>
    {L | ¬ (((landmarkSet L k).card : ℝ) ≤
      (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) / (2 : ℝ) ^ k.1)}
  have hcompl : (LandmarkSizeEvent c n σ)ᶜ = ⋃ k ∈ (Finset.univ : Finset (Fin (maxLevel n σ + 1))),
      bad k := by
    ext L
    simp [LandmarkSizeEvent, bad]
  rw [hcompl]
  have hunion := toOuterMeasure_biUnion_toReal_le (landmarkPMF n σ hσ hσn) Finset.univ bad
  have hsum :
      ∑ k ∈ (Finset.univ : Finset (Fin (maxLevel n σ + 1))),
        ((landmarkPMF n σ hσ hσn).toOuterMeasure (bad k)).toReal ≤
      ((maxLevel n σ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(c + 2)) := by
    calc
      ∑ k ∈ (Finset.univ : Finset (Fin (maxLevel n σ + 1))),
          ((landmarkPMF n σ hσ hσn).toOuterMeasure (bad k)).toReal
          ≤ ∑ _k ∈ (Finset.univ : Finset (Fin (maxLevel n σ + 1))), (n : ℝ) ^ (-(c + 2)) :=
            Finset.sum_le_sum fun k _ => landmark_size_single_fail_le hc hn hσ hσn k
      _ = ((maxLevel n σ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(c + 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlevels : ((maxLevel n σ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast maxLevel_add_one_le (by omega) hσ hσn
  have hpow : (n : ℝ) * (n : ℝ) ^ (-(c + 2)) = (n : ℝ) ^ (-(c + 1)) := by
    rw [show (n : ℝ) * (n : ℝ) ^ (-(c + 2)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c + 2)) by
          rw [Real.rpow_one],
      ← Real.rpow_add hn_pos]
    congr 1; ring
  calc
    ((landmarkPMF n σ hσ hσn).toOuterMeasure
        (⋃ k ∈ (Finset.univ : Finset (Fin (maxLevel n σ + 1))), bad k)).toReal
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin (maxLevel n σ + 1))),
            ((landmarkPMF n σ hσ hσn).toOuterMeasure (bad k)).toReal := hunion
    _ ≤ ((maxLevel n σ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(c + 2)) := hsum
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-(c + 2)) :=
          mul_le_mul_of_nonneg_right hlevels (Real.rpow_pos_of_pos hn_pos _).le
    _ = (n : ℝ) ^ (-(c + 1)) := hpow

/-- **Lemma 2 (`lem:landmark-size`, `arXiv:2608.16615`, L343–345):** With probability at least
`1 - n^{-(c+1)}` (and hence `≥ 1 - n^{-c}`), `|L_k| ≤ (3 c + 7) √(σ n) log₂ n / 2^k` holds for
every `0 ≤ k ≤ ℓ` simultaneously. -/
theorem landmark_size_whp {c : ℝ} (hc : 0 ≤ c) {n σ : ℕ} (hn : 2 ≤ n)
    (hσ : 1 ≤ σ) (hσn : σ ≤ n) :
    1 - (n : ℝ) ^ (-(c + 1)) ≤
      ((landmarkPMF n σ hσ hσn).toOuterMeasure (LandmarkSizeEvent c n σ)).toReal :=
  one_sub_le_toOuterMeasure_toReal_of_compl _ _ (landmark_size_fail_le hc hn hσ hσn)

/-- Deterministic consequence of `LandmarkSizeEvent` for Corollary 3:
`|L| ≤ 2 (3 c + 7) √(σ n) log₂ n`. -/
theorem card_allLandmarks_le_of_sizeEvent {c : ℝ} (hc : 0 ≤ c) {n σ : ℕ} (hn : 2 ≤ n)
    {L : LandmarkSample n σ} (hL : L ∈ LandmarkSizeEvent c n σ) :
    ((allLandmarks L).card : ℝ) ≤
      2 * (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) := by
  have hbi : (allLandmarks L).card ≤ ∑ k : Fin (maxLevel n σ + 1), (landmarkSet L k).card :=
    Finset.card_biUnion_le
  have hcast : ((allLandmarks L).card : ℝ) ≤
      ∑ k : Fin (maxLevel n σ + 1), ((landmarkSet L k).card : ℝ) := by
    exact_mod_cast hbi
  let A : ℝ := (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ)
  have hA_nonneg : 0 ≤ A := by
    have hlog := one_le_logb_two hn
    dsimp only [A]
    positivity
  have hsum_le :
      ∑ k : Fin (maxLevel n σ + 1), ((landmarkSet L k).card : ℝ) ≤
        A * ∑ k : Fin (maxLevel n σ + 1), ((1 / 2 : ℝ) ^ k.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk := hL k
    have hdiv : A * (1 / 2 : ℝ) ^ k.1 = A / (2 : ℝ) ^ k.1 := by
      rw [one_div_pow, mul_one_div]
    rw [hdiv]
    exact hk
  have hgeom : ∑ k : Fin (maxLevel n σ + 1), ((1 / 2 : ℝ) ^ k.1) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ k)]
    have hsum_range (m : ℕ) :
        ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [hsum_range]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (maxLevel n σ + 1) := by positivity
    linarith
  calc
    ((allLandmarks L).card : ℝ)
        ≤ ∑ k : Fin (maxLevel n σ + 1), ((landmarkSet L k).card : ℝ) := hcast
    _ ≤ A * ∑ k : Fin (maxLevel n σ + 1), ((1 / 2 : ℝ) ^ k.1) := hsum_le
    _ ≤ A * 2 := mul_le_mul_of_nonneg_left hgeom hA_nonneg
    _ = 2 * (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) := by
        dsimp only [A]; ring

/-- **Corollary 3 (`arXiv:2608.16615`, L365–367):** With probability at least `1 - n^{-(c+1)}`
(and hence `≥ 1 - n^{-c}`), `|L| ≤ 2 (3 c + 7) √(σ n) log₂ n = Õ(√(σ n))`. -/
theorem total_landmarks_whp {c : ℝ} (hc : 0 ≤ c) {n σ : ℕ} (hn : 2 ≤ n)
    (hσ : 1 ≤ σ) (hσn : σ ≤ n) :
    1 - (n : ℝ) ^ (-(c + 1)) ≤
      ((landmarkPMF n σ hσ hσn).toOuterMeasure
        {L | ((allLandmarks L).card : ℝ) ≤
          2 * (3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ)}).toReal :=
  (landmark_size_whp hc hn hσ hσn).trans
    (toOuterMeasure_toReal_mono _ fun _ hL => card_allLandmarks_le_of_sizeEvent hc hn hL)

/-! ### Definition 4 (`def:near-far`): Near and `k`-Far States -/

/-- **Definition 4 (near state, `arXiv:2608.16615`, L377–383):** A state `(t, e)` with `e = (u, v)`
for source `s` is *near* if `dist(v, t) < Δ₀`. -/
def IsNear {n : ℕ} (G : AdjDigraph n) (c : ℝ) (σ : ℕ) (s t : Fin n) (e : Fin n × Fin n) : Prop :=
  IsState G s t e ∧ (stateDistToTarget G s t e.2 : ℝ) < delta c n σ 0

/-- A near state has `dist(e.2, t) < Δ₀`. -/
theorem IsNear.lt_delta {n : ℕ} {G : AdjDigraph n} {c : ℝ} {σ : ℕ} {s t : Fin n}
    {e : Fin n × Fin n} (h : IsNear G c σ s t e) :
    (stateDistToTarget G s t e.2 : ℝ) < delta c n σ 0 :=
  h.2

/-- **Definition 4 (`k`-far state, `arXiv:2608.16615`, L377–383):** A state `(t, e)` with
`e = (u, v)` for source `s` is *`k`-far* (`0 ≤ k ≤ ℓ`) if `Δ_k ≤ dist(v, t) < 2 Δ_k = Δ_{k+1}`. -/
def IsKFar {n : ℕ} (G : AdjDigraph n) (c : ℝ) (σ : ℕ) (k : Fin (maxLevel n σ + 1))
    (s t : Fin n) (e : Fin n × Fin n) : Prop :=
  IsState G s t e ∧
    delta c n σ k.1 ≤ (stateDistToTarget G s t e.2 : ℝ) ∧
    (stateDistToTarget G s t e.2 : ℝ) < delta c n σ (k.1 + 1)

/-- A `k`-far state satisfies `Δ_k ≤ dist(e.2, t)`. -/
theorem IsKFar.ge_delta {n : ℕ} {G : AdjDigraph n} {c : ℝ} {σ : ℕ} {k : Fin (maxLevel n σ + 1)}
    {s t : Fin n} {e : Fin n × Fin n} (h : IsKFar G c σ k s t e) :
    delta c n σ k.1 ≤ (stateDistToTarget G s t e.2 : ℝ) :=
  h.2.1

/-- A `k`-far state satisfies `dist(e.2, t) < Δ_{k+1}`. -/
theorem IsKFar.lt_delta_succ {n : ℕ} {G : AdjDigraph n} {c : ℝ} {σ : ℕ}
    {k : Fin (maxLevel n σ + 1)} {s t : Fin n} {e : Fin n × Fin n} (h : IsKFar G c σ k s t e) :
    (stateDistToTarget G s t e.2 : ℝ) < delta c n σ (k.1 + 1) :=
  h.2.2

/-- Characterization of `IsNear` directly in terms of `dist G.toDigraph e.2 t`. -/
theorem isNear_iff_dist {n : ℕ} (G : AdjDigraph n) (c : ℝ) (σ : ℕ)
    (s t : Fin n) (e : Fin n × Fin n) :
    IsNear G c σ s t e ↔
      IsState G s t e ∧ ∃ d : ℕ, dist G.toDigraph e.2 t = (d : ℕ∞) ∧ (d : ℝ) < delta c n σ 0 := by
  constructor
  · rintro ⟨hst, hlt⟩
    exact ⟨hst, stateDistToTarget G s t e.2,
      (stateDistToTarget_eq_dist G s t e.2 hst.head_mem).symm, hlt⟩
  · rintro ⟨hst, d, hd, hlt⟩
    have hEq := stateDistToTarget_eq_dist G s t e.2 hst.head_mem
    rw [hd, Nat.cast_inj] at hEq
    exact ⟨hst, hEq ▸ hlt⟩

/-- Characterization of `IsKFar` directly in terms of `dist G.toDigraph e.2 t`. -/
theorem isKFar_iff_dist {n : ℕ} (G : AdjDigraph n) (c : ℝ) (σ : ℕ)
    (k : Fin (maxLevel n σ + 1)) (s t : Fin n) (e : Fin n × Fin n) :
    IsKFar G c σ k s t e ↔
      IsState G s t e ∧ ∃ d : ℕ, dist G.toDigraph e.2 t = (d : ℕ∞) ∧
        delta c n σ k.1 ≤ (d : ℝ) ∧ (d : ℝ) < delta c n σ (k.1 + 1) := by
  constructor
  · rintro ⟨hst, hge, hlt⟩
    exact ⟨hst, stateDistToTarget G s t e.2,
      (stateDistToTarget_eq_dist G s t e.2 hst.head_mem).symm, hge, hlt⟩
  · rintro ⟨hst, d, hd, hge, hlt⟩
    have hEq := stateDistToTarget_eq_dist G s t e.2 hst.head_mem
    rw [hd, Nat.cast_inj] at hEq
    exact ⟨hst, hEq ▸ hge, hEq ▸ hlt⟩

/-- `Δ_k` is strictly monotone in `k` (for `c ≥ 0`, `n ≥ 2`, `σ ≥ 1`). -/
theorem delta_strictMono {c : ℝ} (hc : 0 ≤ c) {n σ : ℕ} (hn : 2 ≤ n) (hσ : 1 ≤ σ) :
    StrictMono (delta c n σ) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [delta_succ]
  linarith [delta_pos hc hn hσ k]

/-- A state cannot be both near and `k`-far. -/
theorem not_isNear_and_isKFar {n : ℕ} {G : AdjDigraph n} {c : ℝ} (hc : 0 ≤ c) {σ : ℕ}
    (hn : 2 ≤ n) (hσ : 1 ≤ σ) {k : Fin (maxLevel n σ + 1)} {s t : Fin n} {e : Fin n × Fin n}
    (hnear : IsNear G c σ s t e) (hfar : IsKFar G c σ k s t e) : False := by
  have hle : delta c n σ 0 ≤ delta c n σ k.1 :=
    (delta_strictMono hc hn hσ).monotone (Nat.zero_le k.1)
  linarith [hnear.2, hfar.2.1]

/-- A state is `k`-far for at most one level `k`. -/
theorem isKFar_unique {n : ℕ} {G : AdjDigraph n} {c : ℝ} (hc : 0 ≤ c) {σ : ℕ}
    (hn : 2 ≤ n) (hσ : 1 ≤ σ) {k₁ k₂ : Fin (maxLevel n σ + 1)} {s t : Fin n} {e : Fin n × Fin n}
    (h₁ : IsKFar G c σ k₁ s t e) (h₂ : IsKFar G c σ k₂ s t e) : k₁ = k₂ := by
  by_contra hne
  have hlt_or : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  rcases hlt_or with hlt | hlt
  · have hmono : delta c n σ (k₁.1 + 1) ≤ delta c n σ k₂.1 :=
      (delta_strictMono hc hn hσ).monotone hlt
    linarith [h₁.2.2, h₂.2.1]
  · have hmono : delta c n σ (k₂.1 + 1) ≤ delta c n σ k₁.1 :=
      (delta_strictMono hc hn hσ).monotone hlt
    linarith [h₂.2.2, h₁.2.1]

/-- **State partition (`arXiv:2608.16615`, L384):** Every state `(t, e)` is either near or `k`-far
for a unique level `0 ≤ k ≤ ℓ`. -/
theorem state_partition {n : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c) {σ : ℕ}
    (hn : 2 ≤ n) (hσ : 1 ≤ σ) {s t : Fin n} {e : Fin n × Fin n} (hst : IsState G s t e) :
    IsNear G c σ s t e ∨ ∃! k : Fin (maxLevel n σ + 1), IsKFar G c σ k s t e := by
  by_cases hnear : (stateDistToTarget G s t e.2 : ℝ) < delta c n σ 0
  · exact Or.inl ⟨hst, hnear⟩
  · right
    push Not at hnear
    have hlt_n : stateDistToTarget G s t e.2 < n := by
      have hdist := stateDistToTarget_eq_dist G s t e.2 hst.head_mem
      simpa [Fintype.card_fin] using dist_lt_card hdist.symm
    have hlt_top : (stateDistToTarget G s t e.2 : ℝ) < delta c n σ (maxLevel n σ + 1) := by
      have h1 : (stateDistToTarget G s t e.2 : ℝ) < (n : ℝ) := by exact_mod_cast hlt_n
      exact h1.trans (nat_lt_delta_maxLevel_succ hc hn hσ)
    -- Smallest `k` with `d < Δ_{k+1}` gives the unique `k`-far level.
    have hex : ∃ m : ℕ, (stateDistToTarget G s t e.2 : ℝ) < delta c n σ (m + 1) :=
      ⟨maxLevel n σ, hlt_top⟩
    classical
    let k0 := Nat.find hex
    have hk0_lt : (stateDistToTarget G s t e.2 : ℝ) < delta c n σ (k0 + 1) := Nat.find_spec hex
    have hk0_le : k0 ≤ maxLevel n σ := Nat.find_min' hex hlt_top
    have hk0_ge : delta c n σ k0 ≤ (stateDistToTarget G s t e.2 : ℝ) := by
      cases hk : k0 with
      | zero => exact hnear
      | succ m =>
        have hmin := Nat.find_min hex (show m < k0 by omega)
        exact not_lt.mp hmin
    refine ⟨⟨k0, Nat.lt_succ_of_le hk0_le⟩, ⟨hst, hk0_ge, hk0_lt⟩, fun k' hk' => ?_⟩
    exact isKFar_unique hc hn hσ hk' ⟨hst, hk0_ge, hk0_lt⟩

/-! ### Lemma 5 (`lem:far`): Far-State Landmark Decomposition -/

/-- The landmark-decomposition minimum for a `k`-far state `(t, e)` at source `s`:
`min_{r ∈ L_k \ {t}, dist(r, t) ≤ Δ_k} (dist_{G \ e}(s, r) + dist(r, t))` in `ℕ∞`
(`⊤` when no feasible landmark exists). -/
noncomputable def farLandmarkMin {n σ : ℕ} (G : AdjDigraph n) (c : ℝ)
    (L : LandmarkSample n σ) (k : Fin (maxLevel n σ + 1))
    (s t : Fin n) (e : Fin n × Fin n) : ℕ∞ :=
  ⨅ (r : Fin n) (_ : r ∈ landmarkSet L k ∧ r ≠ t ∧
      ∃ d : ℕ, dist G.toDigraph r t = (d : ℕ∞) ∧ (d : ℝ) ≤ delta c n σ k.1),
    (dist (deleteEdge G.toDigraph e) s r + dist G.toDigraph r t)

/-- **Lemma 5 deterministic direction (`≤`, `arXiv:2608.16615`, L406–415):** For any landmark
sample `L`, any source `s`, and any `k`-far state `(t, e)`,
`dist_{G \ e}(s, t) ≤ farLandmarkMin G c L k s t e`. -/
theorem far_state_dist_le_farLandmarkMin {n σ : ℕ} (G : AdjDigraph n) (c : ℝ)
    (L : LandmarkSample n σ) (k : Fin (maxLevel n σ + 1))
    {s t : Fin n} {e : Fin n × Fin n} (hfar : IsKFar G c σ k s t e) :
    dist (deleteEdge G.toDigraph e) s t ≤ farLandmarkMin G c L k s t e := by
  unfold farLandmarkMin
  refine le_iInf fun r => le_iInf fun ⟨_, _, drt, hdrt, hdrt_le⟩ => ?_
  have hdvt : dist G.toDigraph e.2 t = (stateDistToTarget G s t e.2 : ℕ∞) :=
    (stateDistToTarget_eq_dist G s t e.2 hfar.1.head_mem).symm
  have hle_nat : drt ≤ stateDistToTarget G s t e.2 := by
    have : (drt : ℝ) ≤ (stateDistToTarget G s t e.2 : ℝ) := hdrt_le.trans hfar.2.1
    exact_mod_cast this
  have havoid : dist (deleteEdge G.toDigraph e) r t = (drt : ℕ∞) :=
    dist_deleteEdge_eq_of_le_dist_head (u := e.1) (v := e.2) hdrt hdvt hle_nat
  calc
    dist (deleteEdge G.toDigraph e) s t
        ≤ dist (deleteEdge G.toDigraph e) s r + dist (deleteEdge G.toDigraph e) r t :=
          dist_triangle (deleteEdge G.toDigraph e) s r t
    _ = dist (deleteEdge G.toDigraph e) s r + dist G.toDigraph r t := by rw [havoid, hdrt]

/-- Exact probability under `levelPMF` that a fixed subset `W` misses `L_k`: `(1 - p_k) ^ |W|`. -/
private theorem miss_subset_prob {n σ : ℕ} (hσ : 1 ≤ σ) (hσn : σ ≤ n)
    (k : Fin (maxLevel n σ + 1)) (W : Finset (Fin n)) :
    ((levelPMF n σ hσ hσn k).toOuterMeasure {f : Fin n → Bool | ∀ v ∈ W, f v = false}).toReal =
      (1 - sampleProb n σ k.1) ^ W.card := by
  classical
  let p := sampleProbNN n σ k.1
  have hp : p ≤ 1 := sampleProbNN_le_one hσ hσn k.1
  let q : Fin n → PMF Bool := fun _ => bernoulliPMF p hp
  let g : Fin n → Bool → ℝ := fun v b =>
    if v ∈ W ∧ b = true then 0 else (q v b).toReal
  have hprod_eq (f : Fin n → Bool) :
      (if ∀ v ∈ W, f v = false then (levelPMF n σ hσ hσn k f).toReal else 0) =
        ∏ v : Fin n, g v (f v) := by
    by_cases hf : ∀ v ∈ W, f v = false
    · rw [ite_eq_left hf]
      have hpi : (levelPMF n σ hσ hσn k f).toReal = ∏ v : Fin n, (q v (f v)).toReal := by
        simp only [levelPMF, Cslib.Probability.PMF.pi_apply, q]
        rw [ENNReal.toReal_prod]
      rw [hpi]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hnot : ¬ (v ∈ W ∧ f v = true) := by
        rintro ⟨hvW, hft⟩
        have := hf v hvW
        rw [hft] at this
        simp at this
      simp [g, hnot]
    · rw [ite_eq_right hf]
      push Not at hf
      obtain ⟨v, hvW, hfv⟩ := hf
      have hft : f v = true := by cases h : f v <;> simp_all
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by dsimp only [g]; rw [ite_eq_left ⟨hvW, hft⟩])
  rw [toOuterMeasure_apply_toReal]
  trans (∑ f : Fin n → Bool, ∏ v : Fin n, g v (f v))
  · refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : f ∈ {f : Fin n → Bool | ∀ v ∈ W, f v = false}
    · rw [ite_eq_left hf]
      have hf' : ∀ v ∈ W, f v = false := hf
      simpa only [ite_eq_left hf'] using hprod_eq f
    · rw [ite_eq_right hf]
      have hf' : ¬ ∀ v ∈ W, f v = false := hf
      simpa only [ite_eq_right hf'] using hprod_eq f
  · rw [← Fintype.prod_sum g]
    have hfactor (v : Fin n) :
        (∑ b : Bool, g v b) = if v ∈ W then (1 - sampleProb n σ k.1) else 1 := by
      rw [Fintype.sum_bool]
      have hsub_toReal : ((1 - p : ℝ≥0) : ℝ) = 1 - (p : ℝ) := NNReal.coe_sub hp
      by_cases hv : v ∈ W
      · simp only [g, hv, and_self, Bool.false_eq_true, and_false, ↓reduceIte, zero_add, q,
          bernoulliPMF_false, ENNReal.coe_toReal, hsub_toReal, p, coe_sampleProbNN]
      · simp only [g, hv, false_and, ↓reduceIte, q, bernoulliPMF_true, bernoulliPMF_false,
          ENNReal.coe_toReal, hsub_toReal]
        ring
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Single-state failure probability bound in Lemma 5 (`lem:far`, `arXiv:2608.16615`, L417–441). -/
private theorem far_state_single_fail_le {n σ : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) (hσ : 1 ≤ σ) (hσn : σ ≤ n) (k : Fin (maxLevel n σ + 1))
    {s t : Fin n} {e : Fin n × Fin n} (hfar : IsKFar G c σ k s t e) :
    ((landmarkPMF n σ hσ hσn).toOuterMeasure
      {L | dist (deleteEdge G.toDigraph e) s t ≠ farLandmarkMin G c L k s t e}).toReal ≤
      (n : ℝ) ^ (-(c + 4)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  generalize hD : dist (deleteEdge G.toDigraph e) s t = D
  cases D using ENat.recTopCoe with
  | top =>
    have hempty : {L : LandmarkSample n σ | (⊤ : ℕ∞) ≠ farLandmarkMin G c L k s t e} = ∅ := by
      ext L
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have hle := far_state_dist_le_farLandmarkMin G c L k hfar
      rw [hD] at hle
      exact (top_unique hle).symm
    rw [hempty]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact (Real.rpow_pos_of_pos hn_pos _).le
  | coe d =>
    obtain ⟨P, hP_path, hP_len⟩ := exists_shortest_isPath hD
    -- Show `⌊Δ_k⌋ ≤ d = P.length`.
    have hfloor_le_d : Nat.floor (delta c n σ k.1) ≤ d := by
      have hge1 : dist G.toDigraph s t ≤ dist (deleteEdge G.toDigraph e) s t :=
        dist_le_deleteEdge G.toDigraph e s t
      rw [hD] at hge1
      obtain ⟨dt, dy, _, ht, _, _, hdydt, _, _, hdist_yt⟩ :=
        mem_treeHeads_spec G s t e.2 hfar.1.head_mem
      have hdst : dist G.toDigraph s t = (dt : ℕ∞) := (bfs_dist_eq_some_iff G s t dt).mp ht
      rw [hdst] at hge1
      have hdt_le_d : dt ≤ d := Nat.cast_le.mp hge1
      have hdyt_eq : stateDistToTarget G s t e.2 = dt - dy := by
        have h1 := stateDistToTarget_eq_dist G s t e.2 hfar.1.head_mem
        rw [hdist_yt, Nat.cast_inj] at h1
        exact h1
      have hΔ_le_d : delta c n σ k.1 ≤ (d : ℝ) := by
        have h1 := hfar.2.1
        rw [hdyt_eq] at h1
        have h2 : ((dt - dy : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show dt - dy ≤ d by omega)
        linarith
      exact Nat.floor_le_of_le hΔ_le_d
    obtain ⟨W, hW_card, ht_notMem, hW_spec⟩ :=
      P.exists_suffix_vertices hP_path (hP_len.symm ▸ hfloor_le_d)
    -- If `W` hits `L_k`, then `farLandmarkMin ≤ d = dist_{G \ e}(s, t)`, hence equality holds.
    have hsub :
        {L : LandmarkSample n σ | (d : ℕ∞) ≠ farLandmarkMin G c L k s t e} ⊆
        {L : LandmarkSample n σ | L k ∈ {f : Fin n → Bool | ∀ v ∈ W, f v = false}} := by
      intro L hneq
      simp only [Set.mem_ofPred_eq] at hneq ⊢
      by_contra hhit
      push Not at hhit
      obtain ⟨r, hrW, hLr⟩ := hhit
      have hLr_true : L k r = true := by cases h : L k r <;> simp_all
      have hr_mem : r ∈ landmarkSet L k := by simp [landmarkSet, hLr_true]
      have hr_ne_t : r ≠ t := fun hEq => ht_notMem (hEq ▸ hrW)
      obtain ⟨p₁, p₂, hlen12, hp₂_le, _, _⟩ := hW_spec r hrW
      have hp₂_G : dist G.toDigraph r t ≤ (p₂.length : ℕ∞) :=
        (dist_le_deleteEdge G.toDigraph e r t).trans (dist_le_length p₂)
      cases hdrt : dist G.toDigraph r t using ENat.recTopCoe with
      | top =>
        rw [hdrt] at hp₂_G
        exact absurd (top_unique hp₂_G) (ENat.natCast_ne_top _)
      | coe drt =>
        rw [hdrt] at hp₂_G
        have hdrt_le_p2 : drt ≤ p₂.length := Nat.cast_le.mp hp₂_G
        have hdrt_le_Δ : (drt : ℝ) ≤ delta c n σ k.1 := by
          have h1 : (drt : ℝ) ≤ (Nat.floor (delta c n σ k.1) : ℝ) := by
            exact_mod_cast hdrt_le_p2.trans hp₂_le
          exact h1.trans (Nat.floor_le (delta_pos hc hn hσ k.1).le)
        have hmin_le : farLandmarkMin G c L k s t e ≤ (d : ℕ∞) := by
          unfold farLandmarkMin
          refine iInf_le_of_le r ?_
          refine iInf_le_of_le ⟨hr_mem, hr_ne_t, drt, hdrt, hdrt_le_Δ⟩ ?_
          calc
            dist (deleteEdge G.toDigraph e) s r + dist G.toDigraph r t
                ≤ (p₁.length : ℕ∞) + (p₂.length : ℕ∞) :=
                  add_le_add (dist_le_length p₁) (hdrt ▸ Nat.cast_le.mpr hdrt_le_p2)
            _ = ((p₁.length + p₂.length : ℕ) : ℕ∞) := by rw [Nat.cast_add]
            _ = (d : ℕ∞) := by rw [hlen12, hP_len]
        have hge := far_state_dist_le_farLandmarkMin G c L k hfar
        rw [hD] at hge
        exact hneq (le_antisymm hge hmin_le)
    have hprob :=
      (toOuterMeasure_toReal_mono (landmarkPMF n σ hσ hσn) hsub).trans_eq
        ((landmarkPMF_eval_toReal hσ hσn k _).trans (miss_subset_prob hσ hσn k W))
    rw [hW_card] at hprob
    -- Bound `(1 - p_k) ^ ⌊Δ_k⌋ ≤ exp(-p_k ⌊Δ_k⌋) ≤ exp(-(c+4) log₂ n) ≤ n^{-(c+4)}`.
    have hp_nonneg : 0 ≤ sampleProb n σ k.1 := sampleProb_nonneg n σ k.1
    have hp_le1 : sampleProb n σ k.1 ≤ 1 := sampleProb_le_one hσ hσn k.1
    have h1sub : 1 - sampleProb n σ k.1 ≤ Real.exp (-sampleProb n σ k.1) := by
      linarith [Real.add_one_le_exp (-sampleProb n σ k.1)]
    have hpow_le :
        (1 - sampleProb n σ k.1) ^ Nat.floor (delta c n σ k.1) ≤
          Real.exp (-(sampleProb n σ k.1 * (Nat.floor (delta c n σ k.1) : ℝ))) := by
      calc
        (1 - sampleProb n σ k.1) ^ Nat.floor (delta c n σ k.1)
            ≤ (Real.exp (-sampleProb n σ k.1)) ^ Nat.floor (delta c n σ k.1) :=
              pow_le_pow_left₀ (by linarith) h1sub _
        _ = Real.exp ((Nat.floor (delta c n σ k.1) : ℝ) * (-sampleProb n σ k.1)) := by
              rw [← Real.exp_nat_mul]
        _ = Real.exp (-(sampleProb n σ k.1 * (Nat.floor (delta c n σ k.1) : ℝ))) := by
              congr 1; ring
    have hexp_bound :
        (c + 4) * Real.logb 2 (n : ℝ) ≤
          sampleProb n σ k.1 * (Nat.floor (delta c n σ k.1) : ℝ) := by
      have hfl : delta c n σ k.1 - 1 < (Nat.floor (delta c n σ k.1) : ℝ) := by
        linarith [Nat.lt_floor_add_one (delta c n σ k.1)]
      have hprod := sampleProb_mul_delta (c := c) (show 1 ≤ n by omega) hσ k.1
      have hlog := one_le_logb_two hn
      have h1 : sampleProb n σ k.1 * (delta c n σ k.1 - 1) ≤
          sampleProb n σ k.1 * (Nat.floor (delta c n σ k.1) : ℝ) :=
        mul_le_mul_of_nonneg_left hfl.le hp_nonneg
      nlinarith
    calc
      ((landmarkPMF n σ hσ hσn).toOuterMeasure
          {L | (d : ℕ∞) ≠ farLandmarkMin G c L k s t e}).toReal
          ≤ (1 - sampleProb n σ k.1) ^ Nat.floor (delta c n σ k.1) := hprob
      _ ≤ Real.exp (-(sampleProb n σ k.1 * (Nat.floor (delta c n σ k.1) : ℝ))) := hpow_le
      _ ≤ Real.exp (-((c + 4) * Real.logb 2 (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (n : ℝ) ^ (-(c + 4)) := exp_neg_mul_logb_le_rpow hn (by linarith)

/-- Good event of Lemma 5 (`lem:far`): the landmark decomposition holds for every source `s ∈ S`
and every `k`-far state `(t, e)` simultaneously. -/
def FarDecompEvent {n : ℕ} (G : AdjDigraph n) (c : ℝ) (S : Finset (Fin n)) :
    Set (LandmarkSample n S.card) :=
  {L | ∀ s ∈ S, ∀ t : Fin n, ∀ e : Fin n × Fin n,
    ∀ k : Fin (maxLevel n S.card + 1), IsKFar G c S.card k s t e →
      dist (deleteEdge G.toDigraph e) s t = farLandmarkMin G c L k s t e}

/-- Extract the landmark decomposition identity from `L ∈ FarDecompEvent G c S`. -/
theorem FarDecompEvent.eq_farLandmarkMin {n : ℕ} {G : AdjDigraph n} {c : ℝ}
    {S : Finset (Fin n)} {L : LandmarkSample n S.card} (hL : L ∈ FarDecompEvent G c S)
    {s : Fin n} (hs : s ∈ S) (t : Fin n) (e : Fin n × Fin n)
    (k : Fin (maxLevel n S.card + 1)) (hfar : IsKFar G c S.card k s t e) :
    dist (deleteEdge G.toDigraph e) s t = farLandmarkMin G c L k s t e :=
  hL s hs t e k hfar

/-- Whenever `farLandmarkMin` takes a finite value `d`, it is attained by a feasible landmark
`r ∈ L_k \ {t}` with `dist(r, t) ≤ Δ_k`. -/
theorem exists_attaining_farLandmarkMin {n σ : ℕ} (G : AdjDigraph n) (c : ℝ)
    (L : LandmarkSample n σ) (k : Fin (maxLevel n σ + 1)) (s t : Fin n) (e : Fin n × Fin n)
    {d : ℕ} (hEq : farLandmarkMin G c L k s t e = (d : ℕ∞)) :
    ∃ (r : Fin n) (drt : ℕ),
      r ∈ landmarkSet L k ∧ r ≠ t ∧
      dist G.toDigraph r t = (drt : ℕ∞) ∧ (drt : ℝ) ≤ delta c n σ k.1 ∧
      dist (deleteEdge G.toDigraph e) s r + (drt : ℕ∞) = (d : ℕ∞) := by
  classical
  let P : Fin n → Prop := fun r =>
    r ∈ landmarkSet L k ∧ r ≠ t ∧
      ∃ drt : ℕ, dist G.toDigraph r t = (drt : ℕ∞) ∧ (drt : ℝ) ≤ delta c n σ k.1
  let F : Finset (Fin n) := Finset.univ.filter P
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : farLandmarkMin G c L k s t e = ⊤ := by
      unfold farLandmarkMin
      refine top_unique (le_iInf fun r => le_iInf fun hr => ?_)
      have hmem : r ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
      rw [hemp] at hmem
      simp at hmem
    rw [htop] at hEq
    exact ENat.natCast_ne_top d hEq.symm
  obtain ⟨r, hrF, hr_min⟩ :=
    Finset.exists_min_image F (fun r => dist (deleteEdge G.toDigraph e) s r + dist G.toDigraph r t)
      hF_ne
  have hrP : P r := (Finset.mem_filter.mp hrF).2
  obtain ⟨hr_mem, hr_ne, drt, hdrt, hdrt_le⟩ := hrP
  have hval_le : dist (deleteEdge G.toDigraph e) s r + dist G.toDigraph r t ≤ (d : ℕ∞) := by
    rw [← hEq]
    unfold farLandmarkMin
    refine le_iInf fun r' => le_iInf fun hr' => ?_
    exact hr_min r' (Finset.mem_filter.mpr ⟨Finset.mem_univ r', hr'⟩)
  have hval_ge : (d : ℕ∞) ≤ dist (deleteEdge G.toDigraph e) s r + dist G.toDigraph r t := by
    rw [← hEq]
    unfold farLandmarkMin
    exact iInf_le_of_le r (iInf_le_of_le ⟨hr_mem, hr_ne, drt, hdrt, hdrt_le⟩ le_rfl)
  refine ⟨r, drt, hr_mem, hr_ne, hdrt, hdrt_le, ?_⟩
  rw [← hdrt]
  exact le_antisymm hval_le hval_ge

/-- Failure probability of Lemma 5 (`lem:far`) is at most `n ^ (-(c + 1))`. -/
theorem far_decomp_fail_le {n : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) (S : Finset (Fin n)) (hS : 1 ≤ S.card) :
    ((landmarkPMF n S.card hS (S.card_le_univ.trans_eq (Fintype.card_fin n))).toOuterMeasure
      (FarDecompEvent G c S)ᶜ).toReal ≤ (n : ℝ) ^ (-(c + 1)) := by
  classical
  have hσn : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  let statePairs : Finset (Fin n × Fin n × Fin n) :=
    S.biUnion fun s => (allStates G s).toFinset.image fun p => (s, p.1, p.2)
  have hcard_pairs : statePairs.card ≤ S.card * (n * (n - 1)) := by
    calc
      statePairs.card
          ≤ ∑ s ∈ S, ((allStates G s).toFinset.image fun p => (s, p.1, p.2)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ s ∈ S, (allStates G s).toFinset.card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ s ∈ S, (allStates G s).length :=
            Finset.sum_le_sum fun _ _ => List.toFinset_card_le _
      _ ≤ ∑ _s ∈ S, n * (n - 1) := Finset.sum_le_sum fun s _ => length_allStates_le G s
      _ = S.card * (n * (n - 1)) := by simp [Finset.sum_const, smul_eq_mul]
  have hcard_le_cube : statePairs.card ≤ n ^ 3 := by
    have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h2 : S.card * (n * (n - 1)) ≤ n * (n * n) := Nat.mul_le_mul hσn h1
    simpa only [pow_three] using hcard_pairs.trans h2
  -- For each triple `(s, t, y) ∈ statePairs`, define the bad event for its unique `k`-far level.
  let badTriple : (Fin n × Fin n × Fin n) → Set (LandmarkSample n S.card) := fun ⟨s, t, y⟩ =>
    {L | ∃ (u : Fin n) (k : Fin (maxLevel n S.card + 1)),
      IsKFar G c S.card k s t (u, y) ∧
      dist (deleteEdge G.toDigraph (u, y)) s t ≠ farLandmarkMin G c L k s t (u, y)}
  have hsub : (FarDecompEvent G c S)ᶜ ⊆ ⋃ x ∈ statePairs, badTriple x := by
    intro L hL
    simp only [Set.mem_compl_iff, FarDecompEvent, Set.mem_ofPred_eq, not_forall] at hL
    obtain ⟨s, hs, t, e, k, hfar, hneq⟩ := hL
    refine Set.mem_iUnion₂.mpr ⟨(s, t, e.2), ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨(t, e.2), ?_, rfl⟩⟩
      exact List.mem_toFinset.mpr ((mem_allStates_iff G s t e.2).mpr hfar.1.head_mem)
    · exact ⟨e.1, k, hfar, hneq⟩
  have htriple_le (x : Fin n × Fin n × Fin n) :
      ((landmarkPMF n S.card hS hσn).toOuterMeasure (badTriple x)).toReal ≤
        (n : ℝ) ^ (-(c + 4)) := by
    rcases x with ⟨s, t, y⟩
    by_cases hex : ∃ (u : Fin n) (k : Fin (maxLevel n S.card + 1)),
        IsKFar G c S.card k s t (u, y)
    · obtain ⟨u, k, hfar⟩ := hex
      have hbad_sub : badTriple (s, t, y) ⊆
          {L | dist (deleteEdge G.toDigraph (u, y)) s t ≠
            farLandmarkMin G c L k s t (u, y)} := by
        intro L ⟨u', k', hfar', hneq'⟩
        have hu' : u' = u := Option.some.inj (hfar'.1.parent_eq.symm.trans hfar.1.parent_eq)
        subst hu'
        have hk' : k' = k := isKFar_unique hc hn hS hfar' hfar
        subst hk'
        exact hneq'
      exact (toOuterMeasure_toReal_mono _ hbad_sub).trans
        (far_state_single_fail_le G hc hn hS hσn k hfar)
    · have hemp : badTriple (s, t, y) = ∅ := by
        ext L
        simp only [badTriple, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, k, hfar, _⟩
        exact hex ⟨u, k, hfar⟩
      rw [hemp]
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact (Real.rpow_pos_of_pos hn_pos _).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (-(c + 4)) = (n : ℝ) ^ (-(c + 1)) := by
    rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos]
    congr 1; norm_num; ring
  calc
    ((landmarkPMF n S.card hS hσn).toOuterMeasure (FarDecompEvent G c S)ᶜ).toReal
        ≤ ((landmarkPMF n S.card hS hσn).toOuterMeasure
            (⋃ x ∈ statePairs, badTriple x)).toReal :=
          toOuterMeasure_toReal_mono _ hsub
    _ ≤ ∑ x ∈ statePairs,
          ((landmarkPMF n S.card hS hσn).toOuterMeasure (badTriple x)).toReal :=
          toOuterMeasure_biUnion_toReal_le _ statePairs badTriple
    _ ≤ ∑ _x ∈ statePairs, (n : ℝ) ^ (-(c + 4)) :=
          Finset.sum_le_sum fun x _ => htriple_le x
    _ = (statePairs.card : ℝ) * (n : ℝ) ^ (-(c + 4)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n ^ 3 : ℕ) : ℝ) * (n : ℝ) ^ (-(c + 4)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le_cube)
            (Real.rpow_pos_of_pos hn_pos _).le
    _ = (n : ℝ) ^ (-(c + 1)) := by simpa only [Nat.cast_pow] using hpow

/-- **Lemma 5 (`lem:far`, `arXiv:2608.16615`, L394–401):** With probability at least
`1 - n^{-(c+1)}` (and hence `≥ 1 - n^{-c}`), for every source `s ∈ S` and every `k`-far state
`(t, e)`, `dist_{G \ e}(s, t) = min_{r ∈ L_k \ {t}, dist(r, t) ≤ Δ_k} (dist_{G \ e}(s, r) +
dist(r, t))`. -/
theorem far_state_decomposition_whp {n : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) (S : Finset (Fin n)) (hS : 1 ≤ S.card) :
    1 - (n : ℝ) ^ (-(c + 1)) ≤
      ((landmarkPMF n S.card hS (S.card_le_univ.trans_eq (Fintype.card_fin n))).toOuterMeasure
        (FarDecompEvent G c S)).toReal :=
  one_sub_le_toOuterMeasure_toReal_of_compl _ _ (far_decomp_fail_le G hc hn S hS)

end Papers.arxiv_2608_16615
