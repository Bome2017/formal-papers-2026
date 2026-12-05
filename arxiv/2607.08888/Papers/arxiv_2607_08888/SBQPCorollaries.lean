module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Mandar Juvekar, Samuel King, "QMA
   Lower Bounds for Batch Verification via Approximate Degree", arXiv:2607.08888,
   https://arxiv.org/abs/2607.08888, DOI: https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.69.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08888.SBQPLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 3.4: Large-Error and Constant-Error SBQP Corollaries

This module proves Corollaries `c:large-error-to-sbqp` and `c:const-error-to-sbqp` of
`arXiv:2607.08888` from Theorem `t:sbqp-lb` (`sbqp_lb_dual`), in both dual-polynomial and
degree-lower-bound forms.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString PaperLib.QueryComplexity

namespace Papers.arxiv_2607_08888

/-- Elementary binomial upper bound `(Nat.choose m r : ℝ) ≤ (e * m / r)^r` for `1 ≤ r`. -/
private lemma choose_le_e_mul_div_pow (m r : ℕ) (hr : 1 ≤ r) :
    (Nat.choose m r : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (r : ℝ)) ^ r := by
  have hfac : (Nat.choose m r : ℝ) * (Nat.factorial r : ℝ) ≤ (m : ℝ) ^ r := by
    have hnat : Nat.choose m r * Nat.factorial r ≤ m ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m r
    exact_mod_cast hnat
  have hexp : (r : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ Real.exp (r : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) r) (r + 1)
    have hterm : (r : ℝ) ^ r / (Nat.factorial r : ℝ) ≤
        ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => (r : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self r))
    exact hterm.trans h1
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hfac_pos : (0 : ℝ) < Nat.factorial r := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have h1 : (Nat.choose m r : ℝ) ≤ (m : ℝ) ^ r / (Nat.factorial r : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hfac
  have h2 : (m : ℝ) ^ r / (Nat.factorial r : ℝ) ≤
      Real.exp (r : ℝ) * ((m : ℝ) / (r : ℝ)) ^ r := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hrpos r)]
    calc (m : ℝ) ^ r / (Nat.factorial r : ℝ) * (r : ℝ) ^ r
        = (m : ℝ) ^ r * ((r : ℝ) ^ r / (Nat.factorial r : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ r * Real.exp (r : ℝ) :=
          mul_le_mul_of_nonneg_left hexp (pow_nonneg (Nat.cast_nonneg _) _)
      _ = Real.exp (r : ℝ) * (m : ℝ) ^ r := mul_comm _ _
  have h3 : Real.exp (r : ℝ) * ((m : ℝ) / (r : ℝ)) ^ r = (Real.exp 1 * (m : ℝ) / (r : ℝ)) ^ r := by
    rw [show Real.exp (r : ℝ) = (Real.exp 1) ^ r by rw [← Real.exp_nat_mul, mul_one], ← mul_pow]
    congr 1; ring
  linarith

/-- Elementary lower bound `(1 - x)^m ≥ exp(-2 * m * x)` for `0 ≤ x ≤ 1/2`. -/
private lemma one_sub_pow_ge_exp_neg_two_mul {x : ℝ} {m : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * (m : ℝ) * x) ≤ (1 - x) ^ m := by
  have h1 : Real.exp (-2 * x) ≤ 1 - x := by
    have h := Real.add_one_le_exp (2 * x)
    have hmul : (1 - x) * (1 + 2 * x) ≥ 1 := by nlinarith
    have h12 : (1 - x) * Real.exp (2 * x) ≥ 1 := by
      have : (1 - x) * (1 + 2 * x) ≤ (1 - x) * Real.exp (2 * x) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hprod : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h12 (Real.exp_pos (-2 * x)).le]
  calc Real.exp (-2 * (m : ℝ) * x) = (Real.exp (-2 * x)) ^ m := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 - x) ^ m := pow_le_pow_left₀ (Real.exp_nonneg _) h1 m

/-- **Corollary 3.5 (Dual Form)** (`c:large-error-to-sbqp`, `sbqp-lower-bound.tex:213-218`):
for every constant `c > 0` and every `C₁ > 0` (active when `c < 1`, representing `ε ≤ 2^{-C₁ m}`),
there exist constants `τ > 0`, `c_deg > 0`, and `m₀ : ℕ` such that for all `m ≥ m₀`, `n`, `d ≥ 1`,
`f : BitString n → Bool`, and `ε ∈ [2^{-m-2}, 1/12]` (with `ε ≤ 2^{-C₁ m}` when `c < 1`),
if `signApproxDegree (1 - (m : ℝ) ^ (-c)) f > d`, then there is a relaxed
`(ε * 2^{τ √(m log₂(1/ε)) log₂ m}, ε, d')`-SBQP dual `Φ` for `AND_m ∘ f^m` with `‖Φ‖₁ = 1` and
`d' ≥ c_deg * d * √(m log₂(1/ε))`. -/
theorem large_error_to_sbqp_dual {c C₁ : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) :
    ∃ (τ c_deg : ℝ) (m₀ : ℕ), 0 < τ ∧ 0 < c_deg ∧
      ∀ {m n d : ℕ}, m₀ ≤ m → 1 ≤ d →
        ∀ {f : BooleanFunction n} {ε : ℝ},
          (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ ε → ε ≤ 1 / 12 →
          (c < 1 → ε ≤ (2 : ℝ) ^ (-C₁ * (m : ℝ))) →
          d < signApproxDegree (1 - (m : ℝ) ^ (-c)) f →
          ∃ (d' : ℕ) (Φ : BitString (m * n) → ℝ),
            c_deg * (d : ℝ) * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) ≤ (d' : ℝ) ∧
            l1Norm Φ = 1 ∧
            RelaxedSBQPDual
              (ε * (2 : ℝ) ^ (τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ)))
              ε d' (blockComp (andFun m) f) Φ := by
  let c_deg : ℝ := 1 / 200
  let τ : ℝ := min (1 / 800) (c / 400)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hsqrtC₁_pos : 0 < Real.sqrt C₁ := Real.sqrt_pos.mpr hC₁
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_unb : ∀ B : ℝ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → B ≤ Real.logb 2 (m : ℝ) := by
    intro B
    refine ⟨⌈(2 : ℝ) ^ (max B 0)⌉₊ + 1, fun m hm => ?_⟩
    have h1 : (2 : ℝ) ^ (max B 0) ≤ (m : ℝ) := by
      have hceil := Nat.le_ceil ((2 : ℝ) ^ (max B 0))
      have h2 : (⌈(2 : ℝ) ^ (max B 0)⌉₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h2
    exact le_trans (le_max_left B 0) h2
  let B0 : ℝ := max 16 (max (2 / τ) (max (1 / c) (4 * Real.logb 2 (Real.exp 1 * 50) + 1)))
  let B1 : ℝ := max (2 * (|Real.logb 2 (100 * Real.exp 1 / Real.sqrt C₁)| + 1) / c)
    (800 / (c * Real.log 2 * Real.sqrt C₁))
  obtain ⟨M1, hM1⟩ := hlog_unb (max B0 B1)
  refine ⟨τ, c_deg, max M1 3000000, hτ_pos, by positivity, ?_⟩
  intro m n d hm hd f ε hε_lo hε_hi hε_small hf
  have hmM1 : M1 ≤ m := le_trans (le_max_left _ _) hm
  have hm3 : 3000000 ≤ m := le_trans (le_max_right _ _) hm
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hlog_ge : max B0 B1 ≤ Real.logb 2 (m : ℝ) := hM1 m hmM1
  have hlog16 : (16 : ℝ) ≤ Real.logb 2 (m : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlog_ge)
  have hlog_tau : 2 / τ ≤ Real.logb 2 (m : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlog_ge))
  have hlog_c : 1 / c ≤ Real.logb 2 (m : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlog_ge)))
  have he50 : Real.logb 2 (Real.exp 1 * 50) ≤ (1 / 4) * Real.logb 2 (m : ℝ) := by
    have h1 : 4 * Real.logb 2 (Real.exp 1 * 50) + 1 ≤ Real.logb 2 (m : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlog_ge)))
    linarith
  have hlog_B1a : 2 * (|Real.logb 2 (100 * Real.exp 1 / Real.sqrt C₁)| + 1) / c ≤
      Real.logb 2 (m : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog_ge)
  have hlog_B1b : 800 / (c * Real.log 2 * Real.sqrt C₁) ≤ Real.logb 2 (m : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_ge)
  have h2mc : (2 : ℝ) ≤ (m : ℝ) ^ c := by
    have h1 : (1 : ℝ) ≤ c * Real.logb 2 (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_c hc.le
      rwa [mul_one_div_cancel hc.ne'] at this
    have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (c * Real.logb 2 (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_one, mul_comm c, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hm_pos] at h2
    exact h2
  set η : ℝ := (m : ℝ) ^ (-c)
  have hη0 : 0 < η := Real.rpow_pos_of_pos hm_pos _
  have hη_half : η ≤ 1 / 2 := by
    simp only [η, Real.rpow_neg hm_pos.le, one_div]
    exact inv_anti₀ (by norm_num) h2mc
  have hη1 : η < 1 := by linarith
  set γ : ℝ := 4 * ε
  have hγ_lo : (2 : ℝ) ^ (-(m : ℤ)) ≤ γ := by
    have : (2 : ℝ) ^ (-((m : ℤ) + 2)) * 4 = (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_neg, show ((m : ℤ) + 2) = (m : ℤ) + 2 by rfl, zpow_add₀ (by norm_num)]
      norm_num; field_simp
    linarith
  have hγ_hi : γ ≤ 1 / 3 := by simp only [γ]; linarith
  have hAnd := (and_oneSidedApproxDegree_bounds hm1 hγ_lo hγ_hi).1
  set d_ψ : ℕ := oneSidedApproxDegree γ (andFun m) - 1
  set S_g : ℝ := Real.sqrt ((m : ℝ) * Real.logb 2 (1 / γ))
  set S_e : ℝ := Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε))
  have hlog_g_ge : (1 : ℝ) ≤ Real.logb 2 (1 / γ) := by
    have h2 : (2 : ℝ) ≤ 1 / γ := by rw [le_div_iff₀ (by linarith)]; linarith
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hlog_e_ge : (3 : ℝ) ≤ Real.logb 2 (1 / ε) := by
    have h8 : (8 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε_pos]; linarith
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h8
    have hlog8 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    linarith
  have hlog_e_le : Real.logb 2 (1 / ε) ≤ (m : ℝ) + 2 := by
    have hinv : 1 / ε ≤ (2 : ℝ) ^ ((m : ℤ) + 2) := by
      rw [div_le_iff₀ hε_pos]
      have hmul : (2 : ℝ) ^ ((m : ℤ) + 2) * (2 : ℝ) ^ (-((m : ℤ) + 2)) = 1 := by
        rw [← zpow_add₀ (by norm_num)]; simp
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hε_lo (by positivity)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hinv
    rwa [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num), Int.cast_add,
      Int.cast_natCast, Int.cast_ofNat] at hlog
  have hlog_cmp : (1 / 3 : ℝ) * Real.logb 2 (1 / ε) ≤ Real.logb 2 (1 / γ) := by
    have h1 : Real.logb 2 (1 / γ) = Real.logb 2 (1 / ε) - 2 := by
      simp only [γ]
      rw [show 1 / (4 * ε) = (1 / ε) / 4 by ring, Real.logb_div (by positivity) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp
    linarith
  have hSg_ge_Se : (1 / 2 : ℝ) * S_e ≤ S_g := by
    calc (1 / 2 : ℝ) * S_e = Real.sqrt ((1 / 4 : ℝ) * ((m : ℝ) * Real.logb 2 (1 / ε))) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ S_g := Real.sqrt_le_sqrt (by nlinarith only [hlog_cmp, hlog_e_ge, hm_pos])
  have hsqrtm_ge : (1700 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have h1 : (1700 : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : 2890000 ≤ m)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1700)]; exact Real.sqrt_le_sqrt h1
  have hSe_ge_sqrtm : Real.sqrt (m : ℝ) ≤ S_e :=
    Real.sqrt_le_sqrt (by nlinarith only [hlog_e_ge, hm_pos])
  have hSg_ge_sqrtm : Real.sqrt (m : ℝ) ≤ S_g :=
    Real.sqrt_le_sqrt (by nlinarith only [hlog_g_ge, hm_pos])
  have hSg_ge_1700 : (1700 : ℝ) ≤ S_g := hsqrtm_ge.trans hSg_ge_sqrtm
  have hdψ_lt : d_ψ < oneSidedApproxDegree γ (andFun m) := by
    have hpos : (0 : ℝ) < (oneSidedApproxDegree γ (andFun m) : ℝ) := by linarith
    have hnat : 0 < oneSidedApproxDegree γ (andFun m) := by exact_mod_cast hpos
    omega
  have hdψ_ge : (1 / 25 : ℝ) * S_g - 1 < (d_ψ : ℝ) := by
    have hpos : 1 ≤ oneSidedApproxDegree γ (andFun m) := by omega
    simp only [d_ψ, Nat.cast_sub hpos, Nat.cast_one]; linarith
  let k : ℕ := 2 * (⌊S_g / 100⌋₊ + 1)
  have hk_even : Even k := ⟨⌊S_g / 100⌋₊ + 1, by simp [k, two_mul]⟩
  have hk_le : (k : ℝ) ≤ S_g / 50 + 2 := by
    have hfl : (⌊S_g / 100⌋₊ : ℝ) ≤ S_g / 100 := Nat.floor_le (by positivity)
    simp only [k, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hk1_ge : S_g / 50 ≤ ((k + 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (S_g / 100)
    simp only [k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hk1_ge_Se : S_e / 100 ≤ ((k + 1 : ℕ) : ℝ) := by linarith
  have hdk : k ≤ d_ψ := by
    have : (k : ℝ) < (d_ψ : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hdiff_ge : (1 / 200 : ℝ) * S_e ≤ ((d_ψ + 1 - k : ℕ) : ℝ) := by
    have hcast : ((d_ψ + 1 - k : ℕ) : ℝ) = (d_ψ : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]; linarith
  set R : ℝ := η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ)
  have hR_le : R ≤ (2 : ℝ) ^ (-(τ * S_e * Real.logb 2 (m : ℝ))) := by
    have hbase_pos : 0 < η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hR_exp : R ≤ Real.exp (2 * (m : ℝ) * η) *
        (η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
      have h1 := one_sub_pow_ge_exp_neg_two_mul (m := m) hη0.le hη_half
      have h2 := choose_le_e_mul_div_pow m (k + 1) (by omega)
      have hpow_pos : 0 < (1 - η) ^ m := pow_pos (by linarith) m
      have hinv : 1 / (1 - η) ^ m ≤ Real.exp (2 * (m : ℝ) * η) := by
        rw [div_le_iff₀ hpow_pos]
        have hmul : Real.exp (2 * (m : ℝ) * η) * Real.exp (-2 * (m : ℝ) * η) = 1 := by
          rw [← Real.exp_add]; simp
        exact hmul.symm.trans_le (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _))
      calc R = (1 / (1 - η) ^ m) * (η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ)) := by ring
        _ ≤ Real.exp (2 * (m : ℝ) * η) *
              (η ^ (k + 1) * (Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1)) :=
            mul_le_mul hinv (mul_le_mul_of_nonneg_left h2 (pow_nonneg hη0.le _))
              (mul_nonneg (pow_nonneg hη0.le _) (Nat.cast_nonneg _)) (Real.exp_nonneg _)
        _ = Real.exp (2 * (m : ℝ) * η) *
              (η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
            rw [← mul_pow]; congr 2; ring
    have hR_pow2 : Real.exp (2 * (m : ℝ) * η) *
        (η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) =
        (2 : ℝ) ^ (2 * (m : ℝ) * η / Real.log 2 +
          ((k + 1 : ℕ) : ℝ) * Real.logb 2 (η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
      rw [Real.rpow_add (by norm_num)]
      congr 1
      · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; field_simp [hlog2_pos.ne']
      · conv_lhs =>
          rw [← Real.rpow_natCast,
            ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hbase_pos,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    rw [hR_pow2] at hR_exp
    refine hR_exp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    by_cases hc1 : 1 ≤ c
    · have hmη : (m : ℝ) * η ≤ 1 := by
        have h1 : η ≤ (m : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
        rw [Real.rpow_neg_one] at h1
        have := mul_le_mul_of_nonneg_left h1 hm_pos.le
        rwa [mul_inv_cancel₀ hm_pos.ne'] at this
      have hterm1 : 2 * (m : ℝ) * η / Real.log 2 ≤ 4 := by
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        rw [div_le_iff₀ hlog2_pos]; nlinarith only [hmη, hlog2]
      have harg_le : η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.exp 1 * 50 / Real.sqrt (m : ℝ) := by
        calc η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)
            = ((m : ℝ) * η) * Real.exp 1 / ((k + 1 : ℕ) : ℝ) := by ring
          _ ≤ 1 * Real.exp 1 / (S_g / 50) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) hk1_ge
              nlinarith only [hmη, Real.exp_pos 1]
          _ = Real.exp 1 * 50 / S_g := by ring
          _ ≤ Real.exp 1 * 50 / Real.sqrt (m : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hm_pos) hSg_ge_sqrtm
      have hlog_arg : Real.logb 2 (η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          -(1 / 4 : ℝ) * Real.logb 2 (m : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hbase_pos harg_le
        rw [Real.logb_div (by positivity) (Real.sqrt_pos.mpr hm_pos).ne',
          Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hm_pos] at h1
        linarith
      have hterm2 : ((k + 1 : ℕ) : ℝ) *
          Real.logb 2 (η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          -(1 / 400 : ℝ) * S_e * Real.logb 2 (m : ℝ) := by
        have h1 : ((k + 1 : ℕ) : ℝ) *
            Real.logb 2 (η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
            ((k + 1 : ℕ) : ℝ) * (-(1 / 4 : ℝ) * Real.logb 2 (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_arg (by positivity)
        have h2 : (S_e / 100) * ((1 / 4 : ℝ) * Real.logb 2 (m : ℝ)) ≤
            ((k + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * Real.logb 2 (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1_ge_Se (by positivity)
        linarith
      have hτ_le : τ ≤ 1 / 800 := min_le_left _ _
      have h4_le : (4 : ℝ) ≤ (1 / 800 : ℝ) * S_e * Real.logb 2 (m : ℝ) := by
        have hSe1700 : (1700 : ℝ) ≤ S_e := hsqrtm_ge.trans hSe_ge_sqrtm
        nlinarith only [hSe1700, hlog16]
      have hτ_cmp : -(1 / 800 : ℝ) * S_e * Real.logb 2 (m : ℝ) ≤
          -(τ * S_e * Real.logb 2 (m : ℝ)) := by
        have : τ * (S_e * Real.logb 2 (m : ℝ)) ≤ (1 / 800 : ℝ) * (S_e * Real.logb 2 (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hτ_le (by positivity)
        linarith
      linarith
    · push Not at hc1
      have hε_c := hε_small hc1
      have hlog_e_C1 : C₁ * (m : ℝ) ≤ Real.logb 2 (1 / ε) := by
        have hinv : (2 : ℝ) ^ (C₁ * (m : ℝ)) ≤ 1 / ε := by
          rw [le_div_iff₀ hε_pos]
          have hmul : (2 : ℝ) ^ (C₁ * (m : ℝ)) * (2 : ℝ) ^ (-C₁ * (m : ℝ)) = 1 := by
            rw [← Real.rpow_add (by norm_num)]; simp [neg_mul]
          rw [← hmul]
          exact mul_le_mul_of_nonneg_left hε_c (by positivity)
        have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hinv
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      have hSe_C1 : Real.sqrt C₁ * (m : ℝ) ≤ S_e := by
        have h1 : C₁ * (m : ℝ) ^ 2 ≤ (m : ℝ) * Real.logb 2 (1 / ε) := by
          nlinarith only [hlog_e_C1, hm_pos]
        calc Real.sqrt C₁ * (m : ℝ) = Real.sqrt (C₁ * (m : ℝ) ^ 2) := by
              rw [Real.sqrt_mul hC₁.le, Real.sqrt_sq hm_pos.le]
          _ ≤ S_e := Real.sqrt_le_sqrt h1
      have hmη : (m : ℝ) * η ≤ (m : ℝ) := by
        have h1 : η ≤ 1 := hη1.le
        nlinarith only [h1, hm_pos]
      have hterm1 : 2 * (m : ℝ) * η / Real.log 2 ≤ (c / 400 : ℝ) * S_e * Real.logb 2 (m : ℝ) := by
        have h1 : 2 * (m : ℝ) * η / Real.log 2 ≤ 2 / Real.log 2 * (S_e / Real.sqrt C₁) := by
          have hm_le : (m : ℝ) ≤ S_e / Real.sqrt C₁ := (le_div_iff₀ hsqrtC₁_pos).mpr (by linarith)
          rw [show 2 * (m : ℝ) * η / Real.log 2 = 2 / Real.log 2 * ((m : ℝ) * η) by ring]
          exact mul_le_mul_of_nonneg_left (hmη.trans hm_le) (by positivity)
        have h2 : 2 / (Real.log 2 * Real.sqrt C₁) ≤ (c / 400 : ℝ) * Real.logb 2 (m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_B1b (show 0 ≤ c / 400 by positivity)
          have hcancel : c / 400 * (800 / (c * Real.log 2 * Real.sqrt C₁)) =
              2 / (Real.log 2 * Real.sqrt C₁) := by
            field_simp [hc.ne', hlog2_pos.ne', hsqrtC₁_pos.ne']; ring
          linarith
        have h3 : 2 / Real.log 2 * (S_e / Real.sqrt C₁) =
            (2 / (Real.log 2 * Real.sqrt C₁)) * S_e := by ring
        have h4 : (2 / (Real.log 2 * Real.sqrt C₁)) * S_e ≤
            ((c / 400 : ℝ) * Real.logb 2 (m : ℝ)) * S_e :=
          mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
        linarith
      have harg_le : η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          (100 * Real.exp 1 / Real.sqrt C₁) * η := by
        have hk1_C1 : Real.sqrt C₁ * (m : ℝ) / 100 ≤ ((k + 1 : ℕ) : ℝ) := by linarith
        calc η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)
            ≤ η * Real.exp 1 * (m : ℝ) / (Real.sqrt C₁ * (m : ℝ) / 100) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hk1_C1
          _ = (100 * Real.exp 1 / Real.sqrt C₁) * η := by field_simp [hm_pos.ne', hsqrtC₁_pos.ne']
      have hlog_arg : Real.logb 2 (η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          -(c / 2 : ℝ) * Real.logb 2 (m : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hbase_pos harg_le
        rw [Real.logb_mul (by positivity) hη0.ne',
          Real.logb_rpow_eq_mul_logb_of_pos hm_pos] at h1
        have h2 : Real.logb 2 (100 * Real.exp 1 / Real.sqrt C₁) ≤
          (c / 2) * Real.logb 2 (m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_B1a (show 0 ≤ c / 2 by positivity)
          have hcancel : c / 2 * (2 * (|Real.logb 2 (100 * Real.exp 1 / Real.sqrt C₁)| + 1) / c) =
              |Real.logb 2 (100 * Real.exp 1 / Real.sqrt C₁)| + 1 := by
            field_simp [hc.ne']
          linarith [le_abs_self (Real.logb 2 (100 * Real.exp 1 / Real.sqrt C₁))]
        linarith
      have hterm2 : ((k + 1 : ℕ) : ℝ) *
          Real.logb 2 (η * Real.exp 1 * (m : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          -(c / 200 : ℝ) * S_e * Real.logb 2 (m : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hlog_arg
          (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity)
        have h2 := mul_le_mul_of_nonneg_right hk1_ge_Se
          (show (0 : ℝ) ≤ (c / 2) * Real.logb 2 (m : ℝ) by positivity)
        linarith
      have hτ_le : τ ≤ c / 400 := min_le_right _ _
      have hτ_cmp : -(c / 400 : ℝ) * S_e * Real.logb 2 (m : ℝ) ≤
          -(τ * S_e * Real.logb 2 (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hτ_le (show 0 ≤ S_e * Real.logb 2 (m : ℝ) by positivity)
        linarith
      linarith
  have hpow_le_ε : (2 : ℝ) ^ (-(τ * S_e * Real.logb 2 (m : ℝ))) ≤ ε := by
    have hlog_le_2Se : Real.logb 2 (1 / ε) ≤ 2 * S_e := by
      have hsq : Real.logb 2 (1 / ε) ^ 2 ≤ (2 * S_e) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
        have h1 : Real.logb 2 (1 / ε) ≤ 2 * (m : ℝ) := by linarith
        nlinarith only [h1, hlog_e_ge]
      nlinarith only [hsq, hlog_e_ge, Real.sqrt_nonneg ((m : ℝ) * Real.logb 2 (1 / ε))]
    have h2_le : (2 : ℝ) ≤ τ * Real.logb 2 (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_tau hτ_pos.le
      rwa [mul_div_cancel₀ _ hτ_pos.ne'] at this
    have hexp : Real.logb 2 (1 / ε) ≤ τ * S_e * Real.logb 2 (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2_le
        (Real.sqrt_nonneg ((m : ℝ) * Real.logb 2 (1 / ε)))
      nlinarith only [hmul, hlog_le_2Se]
    have h1 : (2 : ℝ) ^ (Real.logb 2 (1 / ε)) ≤ (2 : ℝ) ^ (τ * S_e * Real.logb 2 (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h1 hε_pos.le
    rw [one_div, inv_mul_cancel₀ hε_pos.ne'] at this
    linarith
  set M : ℝ := ε * (2 : ℝ) ^ (τ * S_e * Real.logb 2 (m : ℝ))
  have heq1 : ε ≤ γ / 2 - R := by
    have : γ / 2 = 2 * ε := by simp only [γ]; ring
    linarith
  have heq2 : η ^ (k + 1) / (2 * (1 - η) ^ m) * (Nat.choose m (k + 1) : ℝ) ≤ ε / M := by
    have hdiv : ε / M = (2 : ℝ) ^ (-(τ * S_e * Real.logb 2 (m : ℝ))) := by
      simp only [M, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hε_pos.ne']
    rw [hdiv]
    have hhalf : η ^ (k + 1) / (2 * (1 - η) ^ m) * (Nat.choose m (k + 1) : ℝ) = R / 2 := by
      simp only [R]; ring
    rw [hhalf]
    have hR_nn : 0 ≤ R := by positivity
    linarith
  obtain ⟨Φ, hΦ_l1, hΦ_dual⟩ := sbqp_lb_dual hk_even hdk hη0 hη1 hε_pos heq1 heq2 hf hdψ_lt
  refine ⟨(d + 1) * (d_ψ + 1 - k) - 1, Φ, ?_, hΦ_l1, hΦ_dual⟩
  have hpos_prod : 1 ≤ (d + 1) * (d_ψ + 1 - k) := Nat.mul_pos (by omega) (by omega)
  rw [Nat.cast_sub hpos_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hSe_ge_200 : (200 : ℝ) ≤ S_e := by linarith
  have h1 : c_deg * (d : ℝ) * S_e + c_deg * S_e - 1 ≤
      ((d : ℝ) + 1) * ((d_ψ + 1 - k : ℕ) : ℝ) - 1 := by
    have := mul_le_mul_of_nonneg_left hdiff_ge (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)
    simp only [c_deg]; linarith
  have h2 : (1 : ℝ) ≤ c_deg * S_e := by simp only [c_deg]; linarith
  linarith

/-- **Corollary 3.5** (`c:large-error-to-sbqp`, `sbqp-lower-bound.tex:213-218`):
degree lower bound form of `large_error_to_sbqp_dual`. -/
theorem large_error_to_sbqp {c C₁ : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) :
    ∃ (τ c_deg : ℝ) (m₀ : ℕ), 0 < τ ∧ 0 < c_deg ∧
      ∀ {m n d : ℕ}, m₀ ≤ m → 1 ≤ d →
        ∀ {f : BooleanFunction n} {ε M : ℝ},
          (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ ε → ε ≤ 1 / 12 →
          (c < 1 → ε ≤ (2 : ℝ) ^ (-C₁ * (m : ℝ))) →
          0 < M →
          M ≤ ε * (2 : ℝ) ^ (τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ)) →
          d < signApproxDegree (1 - (m : ℝ) ^ (-c)) f →
          ∀ {d' : ℕ}, (d' : ℝ) < c_deg * (d : ℝ) * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) →
            ¬ HasSBQPApproxDeg d' M ε (blockComp (andFun m) f) := by
  obtain ⟨τ, c_deg, m₀, hτ, hc_deg, hdual⟩ := large_error_to_sbqp_dual hc hC₁
  refine ⟨τ, c_deg, m₀, hτ, hc_deg, ?_⟩
  intro m n d hm hd f ε M hε_lo hε_hi hε_small hM_pos hM_le hf d' hd' happrox
  obtain ⟨d'', Φ, hd''_ge, _, hR⟩ := hdual hm hd hε_lo hε_hi hε_small hf
  have hM_max_pos : 0 <
      ε * (2 : ℝ) ^ (τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ)) :=
    lt_of_lt_of_le hM_pos hM_le
  have hd'_le : d' ≤ d'' := by
    have : (d' : ℝ) < (d'' : ℝ) := lt_of_lt_of_le hd' hd''_ge
    exact_mod_cast le_of_lt this
  exact sbqp_dual hM_max_pos (le_trans (by positivity) hε_lo) hR
    ((happrox.mono_M hM_le).mono_deg hd'_le)

/-- Normalized parity witnesses `m - 1 < oneSidedApproxDegree (2^{-m}) (andFun m)` for `1 ≤ m`. -/
private lemma oneSidedApproxDegree_and_gt_sub_one {m : ℕ} (hm : 1 ≤ m) :
    m - 1 < oneSidedApproxDegree ((2 : ℝ) ^ (-(m : ℤ))) (andFun m) := by
  rw [lt_oneSidedApproxDegree_iff (by positivity)]
  let ψ : BitString m → ℝ := fun x =>
    -((2 : ℝ) ^ (-(m : ℤ))) * (-1 : ℝ) ^ m * chi ℝ Finset.univ x
  have hphd : PureHighDegree ψ (m - 1) := by
    rw [pureHighDegree_iff_fourierCoeff]
    intro S hS
    have hne : (Finset.univ : Finset (Fin m)) ≠ S := by
      intro h; subst h
      have : m ≤ m - 1 := by simpa using hS
      omega
    have hsum : ∑ x : BitString m, chi ℝ Finset.univ x * chi ℝ S x = 0 := by
      have hexp := expect_chi_mul_chi (Finset.univ : Finset (Fin m)) S
      simp only [hne, ↓reduceIte, expect_eq_sum_div_card] at hexp
      have hcard : ((Fintype.card (BitString m) : ℕ) : ℝ) ≠ 0 := by simp
      exact (div_eq_zero_iff.mp hexp).resolve_right hcard
    rw [fourierCoeff_eq_sum]
    have hnum : ∑ x : BitString m, ψ x * chi ℝ S x = 0 := by
      simp only [ψ]
      rw [show ∑ x : BitString m, -((2 : ℝ) ^ (-(m : ℤ))) * (-1 : ℝ) ^ m *
            chi ℝ Finset.univ x * chi ℝ S x =
          (-((2 : ℝ) ^ (-(m : ℤ))) * (-1 : ℝ) ^ m) *
            ∑ x : BitString m, chi ℝ Finset.univ x * chi ℝ S x by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
      rw [hsum, mul_zero]
    rw [hnum, zero_div]
  have hl1 : l1Norm ψ = 1 := by
    simp only [l1Norm_eq_sum, ψ, abs_mul, abs_neg, abs_chi, mul_one,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ))),
      show |(-1 : ℝ) ^ m| = 1 by rw [abs_pow, abs_neg, abs_one, one_pow]]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
    field_simp
  have htrue_eq : ∀ x : BitString m, andFun m x = true ↔ x = fun _ => true := by
    intro x
    constructor
    · intro hx; funext i
      simp only [andFun_apply, decide_eq_true_eq] at hx
      by_contra h
      have hlt : weight x < m := by
        have hsub : (Finset.univ.filter fun j : Fin m => x j = true) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
          have hmem : i ∈ Finset.univ.filter (fun j : Fin m => x j = true) :=
            heq.symm ▸ Finset.mem_univ i
          exact h (Finset.mem_filter.mp hmem).2
        simpa [weight] using Finset.card_lt_card hsub
      omega
    · rintro rfl
      simp only [andFun_apply, decide_eq_true_eq]
      have : weight (fun _ : Fin m => true) = m := by simp [weight]
      rw [this]
  have hψ_true : ψ (fun _ => true) = -((2 : ℝ) ^ (-(m : ℤ))) := by
    simp only [ψ, chi_const_true, Finset.card_univ, Fintype.card_fin]
    rw [mul_assoc, ← pow_add, show m + m = 2 * m by ring, pow_mul]
    norm_num
  have hcorr : (2 : ℝ) ^ (-(m : ℤ)) < innerSum ψ (fun x => signVal (andFun m x)) := by
    have hbal : ∑ x : BitString m, ψ x = 0 := pureHighDegree_sum_eq_zero hphd
    have hdiff : innerSum ψ (fun x => signVal (andFun m x)) =
        (∑ x : BitString m, ψ x) - 2 * ψ (fun _ => true) := by
      simp only [innerSum_eq_sum]
      have hpt : ∀ x : BitString m, ψ x * signVal (andFun m x) =
          ψ x - if x = fun _ => true then 2 * ψ x else 0 := by
        intro x
        by_cases hx : x = fun _ => true
        · subst hx; simp [(htrue_eq _).mpr rfl]; ring
        · have hf : andFun m x = false := Bool.eq_false_iff.mpr fun ht => hx ((htrue_eq x).mp ht)
          simp [hx, hf]
      simp_rw [hpt]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hdiff, hbal, zero_sub, hψ_true]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    linarith
  have hos : ∀ x : BitString m, andFun m x = true → ψ x ≤ 0 := by
    intro x hx
    rw [(htrue_eq x).mp hx, hψ_true]
    have : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    linarith
  exact ⟨ψ, hphd, hl1, hcorr, hos⟩

/-- **Corollary 3.6 (Dual Form)** (`c:const-error-to-sbqp`, `sbqp-lower-bound.tex:266-297`):
there exist universal constants `c_deg > 0` and `m₀ : ℕ` such that for all `m ≥ m₀`, `n`, `d ≥ 1`,
and `f : BitString n → Bool`, if `signApproxDegree (1/3) f > d`, then there is a relaxed
`(2^{m-1}, 2^{-m-2}, d')`-SBQP dual `Φ` for `AND_m ∘ f^m` with `‖Φ‖₁ =
  1` and `d' ≥ c_deg * d * m`. -/
theorem const_error_to_sbqp_dual :
    ∃ (c_deg : ℝ) (m₀ : ℕ), 0 < c_deg ∧
      ∀ {m n d : ℕ}, m₀ ≤ m → 1 ≤ d →
        ∀ {f : BooleanFunction n},
          d < signApproxDegree (1 / 3) f →
          ∃ (d' : ℕ) (Φ : BitString (m * n) → ℝ),
            c_deg * (d : ℝ) * (m : ℝ) ≤ (d' : ℝ) ∧
            l1Norm Φ = 1 ∧
            RelaxedSBQPDual ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ (-((m : ℤ) + 2))) d'
              (blockComp (andFun m) f) Φ := by
  refine ⟨1 / (4 * (3 : ℝ) ^ 19), 4 * 3 ^ 19, by positivity, ?_⟩
  intro m n d hm hd f hf
  have hamp := signApproxDegree_one_third_le_of_large_error f
  have hpos99 : 1 ≤ signApproxDegree (99 / 100) f := by
    by_contra h0
    have hz : signApproxDegree (99 / 100) f = 0 := by omega
    rw [hz, mul_zero] at hamp
    omega
  set d₀ : ℕ := signApproxDegree (99 / 100) f - 1
  have hd₀_lt : d₀ < signApproxDegree (1 - (1 / 100 : ℝ)) f := by
    rw [show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num]; omega
  have hd₀_ge : (d : ℝ) + 1 ≤ (3 : ℝ) ^ 19 * ((d₀ : ℝ) + 1) := by
    have hnat : d + 1 ≤ 3 ^ 19 * (d₀ + 1) := by omega
    exact_mod_cast hnat
  have hm1 : 1 ≤ m := by omega
  have hAnd : m - 1 < oneSidedApproxDegree ((2 : ℝ) ^ (-(m : ℤ))) (andFun m) :=
    oneSidedApproxDegree_and_gt_sub_one hm1
  let k : ℕ := 2 * ((m + 3) / 4)
  have hk_even : Even k := ⟨(m + 3) / 4, by simp [k, two_mul]⟩
  have h2k1 : m ≤ 2 * (k + 1) := by omega
  have hdk : k ≤ m - 1 := by omega
  have hmk_ge : (m : ℝ) / 4 ≤ ((m - 1 + 1 - k : ℕ) : ℝ) := by
    have hnat : m ≤ 4 * (m - 1 + 1 - k) := by omega
    have hcast : (m : ℝ) ≤ 4 * ((m - 1 + 1 - k : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hR_le : (1 / 100 : ℝ) ^ (k + 1) / (1 - (1 / 100 : ℝ)) ^ m * (Nat.choose m (k + 1) : ℝ) ≤
      (2 : ℝ) ^ (-(2 * (m : ℤ))) := by
    have hpow1 : (1 / 100 : ℝ) ^ (k + 1) ≤ (1 / 10 : ℝ) ^ m := by
      rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h2k1
    have hch : (Nat.choose m (k + 1) : ℝ) ≤ (2 : ℝ) ^ m := by
      have hnat : Nat.choose m (k + 1) ≤ 2 ^ m := by
        by_cases hle : k + 1 ≤ m
        · rw [← Nat.sum_range_choose m]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      exact_mod_cast hnat
    have h99 : (0 : ℝ) < (99 / 100 : ℝ) ^ m := by positivity
    calc (1 / 100 : ℝ) ^ (k + 1) / (1 - (1 / 100 : ℝ)) ^ m * (Nat.choose m (k + 1) : ℝ)
        ≤ (1 / 10 : ℝ) ^ m / (99 / 100 : ℝ) ^ m * (2 : ℝ) ^ m := by
          rw [show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num]
          exact mul_le_mul (div_le_div_of_nonneg_right hpow1 h99.le) hch
            (Nat.cast_nonneg _) (by positivity)
      _ = (20 / 99 : ℝ) ^ m := by
          rw [← div_pow, ← mul_pow]; congr 1; norm_num
      _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      _ = (2 : ℝ) ^ (-(2 * (m : ℤ))) := by
          rw [zpow_neg, show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
            pow_mul]; norm_num; rw [one_div, inv_pow]
  have h2m_le : (2 : ℝ) ^ (-(2 * (m : ℤ))) ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    omega
  have heq1 : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-(m : ℤ)) / 2 -
      (1 / 100 : ℝ) ^ (k + 1) / (1 - (1 / 100 : ℝ)) ^ m * (Nat.choose m (k + 1) : ℝ) := by
    have hhalf : (2 : ℝ) ^ (-(m : ℤ)) / 2 = 2 * (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
      rw [zpow_neg, zpow_neg, show (m : ℤ) + 2 = (m : ℤ) + 2 by rfl, zpow_add₀ (by norm_num)]
      norm_num; field_simp; ring
    linarith
  have heq2 : (1 / 100 : ℝ) ^ (k + 1) / (2 * (1 - (1 / 100 : ℝ)) ^ m) *
      (Nat.choose m (k + 1) : ℝ) ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) / (2 : ℝ) ^ (m - 1) := by
    have hdiv : (2 : ℝ) ^ (-((m : ℤ) + 2)) / (2 : ℝ) ^ (m - 1) =
        (2 : ℝ) ^ (-(2 * (m : ℤ))) / 2 := by
      rw [← zpow_natCast (2 : ℝ) (m - 1), ← zpow_sub₀ (by norm_num),
        show (2 : ℝ) ^ (-(2 * (m : ℤ))) / 2 = (2 : ℝ) ^ (-(2 * (m : ℤ)) - 1) by
          rw [zpow_sub₀ (by norm_num), zpow_one]]
      congr 1; omega
    rw [hdiv, show (1 / 100 : ℝ) ^ (k + 1) / (2 * (1 - (1 / 100 : ℝ)) ^ m) *
        (Nat.choose m (k + 1) : ℝ) =
        ((1 / 100 : ℝ) ^ (k + 1) / (1 - (1 / 100 : ℝ)) ^ m * (Nat.choose m (k + 1) : ℝ)) / 2 by
      ring]
    linarith
  obtain ⟨Φ, hΦ_l1, hΦ_dual⟩ := sbqp_lb_dual hk_even hdk (by norm_num : (0 : ℝ) < 1 / 100)
    (by norm_num) (by positivity) heq1 heq2 hd₀_lt hAnd
  refine ⟨(d₀ + 1) * (m - 1 + 1 - k) - 1, Φ, ?_, hΦ_l1, hΦ_dual⟩
  have hpos_prod : 1 ≤ (d₀ + 1) * (m - 1 + 1 - k) := Nat.mul_pos (by omega) (by omega)
  rw [Nat.cast_sub hpos_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : ((d : ℝ) + 1) / (3 : ℝ) ^ 19 ≤ (d₀ : ℝ) + 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2 : ((d : ℝ) + 1) / (3 : ℝ) ^ 19 * ((m : ℝ) / 4) ≤
      ((d₀ : ℝ) + 1) * ((m - 1 + 1 - k : ℕ) : ℝ) :=
    mul_le_mul h1 hmk_ge (by positivity) (by positivity)
  have hm_ge : (4 * (3 : ℝ) ^ 19 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h3 : (1 : ℝ) ≤ (1 / (4 * (3 : ℝ) ^ 19)) * (m : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have h4 : (1 / (4 * (3 : ℝ) ^ 19)) * (d : ℝ) * (m : ℝ) + (1 / (4 * (3 : ℝ) ^ 19)) * (m : ℝ) =
      ((d : ℝ) + 1) / (3 : ℝ) ^ 19 * ((m : ℝ) / 4) := by ring
  linarith

/-- **Corollary 3.6** (`c:const-error-to-sbqp`, `sbqp-lower-bound.tex:266-269`):
degree lower bound form of `const_error_to_sbqp_dual`. -/
theorem const_error_to_sbqp :
    ∃ (c_deg : ℝ) (m₀ : ℕ), 0 < c_deg ∧
      ∀ {m n d : ℕ}, m₀ ≤ m → 1 ≤ d →
        ∀ {f : BooleanFunction n},
          d < signApproxDegree (1 / 3) f →
          ∀ {d' : ℕ}, (d' : ℝ) < c_deg * (d : ℝ) * (m : ℝ) →
            ¬ HasSBQPApproxDeg d' ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ (-((m : ℤ) + 2)))
              (blockComp (andFun m) f) := by
  obtain ⟨c_deg, m₀, hc_deg, hdual⟩ := const_error_to_sbqp_dual
  refine ⟨c_deg, m₀, hc_deg, ?_⟩
  intro m n d hm hd f hf d' hd' happrox
  obtain ⟨d'', Φ, hd''_ge, _, hR⟩ := hdual hm hd hf
  have hd'_le : d' ≤ d'' := by
    have : (d' : ℝ) < (d'' : ℝ) := lt_of_lt_of_le hd' hd''_ge
    exact_mod_cast le_of_lt this
  exact sbqp_dual (by positivity) (by positivity) hR (happrox.mono_deg hd'_le)

end Papers.arxiv_2607_08888
