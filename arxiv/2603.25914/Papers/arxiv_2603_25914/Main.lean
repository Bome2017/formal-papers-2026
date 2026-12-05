module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "An $Ω((\log n/\log\log
   n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures", arXiv:2603.25914,
   https://arxiv.org/abs/2603.25914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25914.Applications
public import Papers.arxiv_2603_25914.Correlation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Lower Bounds and Applications (Corollary 3.3, Lemma 3.10, Theorem 1.2, Corollary 1.6)

Completes the main proof of `arXiv:2603.25914`:

* `exists_N0_polylog_le_rpow`: elementary polylog-vs-polynomial comparison
  `C * (log₂ n)^b ≤ n^a` for all sufficiently large `n`.
* `corollary_choice_parameters` (`cor:choice_parameters`): concrete Chronogram parameter choice
  producing a 2.5-round protocol with `|U| ≤ 10 C_w n (log₂ n)^{κ+1}`, `|Φ(U)| ≤ n - √n`,
  `|A_q| ≤ (log₂ n)³`, and advantage `≥ (9/20) n^{-η}` where `η = min(δ/16, 1/10)`.
* `lemma_comm_lb` (`lem:comm_lb`): non-existence of such 2.5-round protocols for Inner Product
  over `𝔽₂` for sufficiently large `n`.
* `thm_main_informal` (`thm:main_informal`) and `thm_main_max_lower_bound`:
  `Ω((log n / log log n)²)` cell-probe lower bound for the Multiphase Problem with Inner Product
  over `𝔽₂`.
* `corollary_matvec_lower_bound`, `corollary_kpath_lower_bound`,
  `corollary_erickson_lower_bound` (Corollary 1.6): `Ω((log n / log log n)²)` lower bounds for
  Dynamic Matrix-Vector Multiplication over `𝔽₂`, Dynamic `k`-Path Parity, and Erickson's
  Problem (Counting Version).
* `nonvacuity_multiphase_ds` and `nonvacuity_multiphase_protocol`: joint non-vacuity witnesses
  on non-degenerate parameters (`m = 2, n = 2`).
-/

public section

namespace Papers.arxiv_2603_25914

open Cslib Cslib.CellProbe Cslib.BitString Cslib.Probability.PMF PaperLib.InformationTheory
open scoped BigOperators

/-! ### Elementary Polylog-vs-Polynomial Comparison -/

/-- Elementary bound: for any `x > 0` and `ε > 0`, `Real.log x ≤ x ^ ε / ε`. -/
private theorem log_le_rpow_div_self {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hε]
  linarith

/-- For any `C : ℝ`, `a > 0`, and `b : ℝ`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`,
`C * (Real.logb 2 n) ^ b ≤ (n : ℝ) ^ a`. -/
theorem exists_N0_polylog_le_rpow (C a b : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → C * (Real.logb 2 (n : ℝ)) ^ b ≤ (n : ℝ) ^ a := by
  let b' : ℕ := max (Nat.ceil b) 1
  have hb'_pos : (0 : ℝ) < (b' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_le : b ≤ (b' : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr (le_max_left _ _))
  set ε : ℝ := a / (2 * (b' : ℝ))
  have hε : 0 < ε := by positivity
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := max C 0 / (ε * Real.log 2) ^ b'
  have hK_nn : 0 ≤ K := by positivity
  -- Pick `N₀` large enough so `Real.logb 2 N₀ ≥ 1` and `N₀ ^ (a / 2) ≥ K`:
  let N₀ : ℕ := max 4 (Nat.ceil ((max K 1) ^ (2 / a)) + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) this
  have hlogb_le : Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ ε / (ε * Real.log 2) := by
    rw [Real.logb, div_le_div_iff₀ hln2 (by positivity)]
    have := log_le_rpow_div_self hn_pos hε
    rw [le_div_iff₀ hε] at this
    nlinarith
  have hpow_le : (Real.logb 2 (n : ℝ)) ^ b ≤ ((n : ℝ) ^ ε / (ε * Real.log 2)) ^ b' := by
    have h1 : (Real.logb 2 (n : ℝ)) ^ b ≤ (Real.logb 2 (n : ℝ)) ^ (b' : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog2_ge1 hb_le
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ (by linarith) hlogb_le b')
  have hrhs_pow : ((n : ℝ) ^ ε / (ε * Real.log 2)) ^ b' =
      (n : ℝ) ^ (a / 2) / (ε * Real.log 2) ^ b' := by
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul hn_pos.le]
    congr 2
    dsimp [ε]; field_simp
  have hhalf_ge : K ≤ (n : ℝ) ^ (a / 2) := by
    have hN : (max K 1) ^ (2 / a) ≤ (n : ℝ) := by
      have h1 : Nat.ceil ((max K 1) ^ (2 / a)) ≤ n := by
        have := (le_max_right 4 (Nat.ceil ((max K 1) ^ (2 / a)) + 1)).trans hn
        omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have hpow := Real.rpow_le_rpow (by positivity) hN (show 0 ≤ a / 2 by positivity)
    rw [← Real.rpow_mul (by positivity), show (2 / a) * (a / 2) = 1 by field_simp,
      Real.rpow_one] at hpow
    exact (le_max_left K 1).trans hpow
  calc C * (Real.logb 2 (n : ℝ)) ^ b
      ≤ max C 0 * (Real.logb 2 (n : ℝ)) ^ b :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    _ ≤ max C 0 * ((n : ℝ) ^ (a / 2) / (ε * Real.log 2) ^ b') :=
        mul_le_mul_of_nonneg_left (hrhs_pow ▸ hpow_le) (le_max_right C 0)
    _ = K * (n : ℝ) ^ (a / 2) := by dsimp [K]; ring
    _ ≤ (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (a / 2) :=
        mul_le_mul_of_nonneg_right hhalf_ge (by positivity)
    _ = (n : ℝ) ^ a := by rw [← Real.rpow_add hn_pos]; congr 1; ring

/-- Averaging `P.advantageFixed` over `vecS ~ μS^m` equals `P.advantage`. -/
theorem advantage_eq_sum_advantageFixed {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n)
    (f : BitString n → BitString n → Bool) (μS : PMF (BitString n)) :
    P.advantage f μS =
      ∑ vecS : Fin m → BitString n, ((pi fun _ : Fin m => μS) vecS).toReal *
        P.advantageFixed f vecS :=
  P.advantage_eq_sum_fixed f μS

/-- Basic bounds on `L = log₂ n` when `max (20 C_w + 20) (16 + 4 C_w) ≤ L`. -/
private lemma choice_params_L_bounds {C_w L : ℝ} (hCw : 0 < C_w)
    (hL_ge : max (20 * C_w + 20) (16 + 4 * C_w) ≤ L) :
    (16 : ℝ) ≤ L ∧ 0 < L ∧ (4 : ℝ) ≤ Real.logb 2 L ∧ 0 < Real.logb 2 L := by
  have hL16 : (16 : ℝ) ≤ L := by linarith [le_max_right (20 * C_w + 20) (16 + 4 * C_w)]
  have hL_pos : 0 < L := by linarith
  have hlogL4 : (4 : ℝ) ≤ Real.logb 2 L := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hL16
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h1
    norm_num at h1; exact h1
  exact ⟨hL16, hL_pos, hlogL4, by linarith⟩

/-! ### Corollary 3.3 (`cor:choice_parameters`) -/

/-- Pure parameter-selection algebra for `corollary_choice_parameters`: packages the Chronogram
parameter bounds `(β, p, ℓ)` and derived quantities `nMin`, `K` cleanly to keep proof terms
compact. -/
private lemma choice_params_setup {C_w κ η c : ℝ} {n w t_u t_tot : ℕ}
    (hCw : 0 < C_w) (hκ : 0 < κ) (hη : 0 < η) (hη10 : η ≤ 1 / 10)
    (hc_def : c = η / (200 * (κ + 2) * (κ + 4)))
    (hn16 : 16 ≤ n) (hL_ge : max (20 * C_w + 20) (16 + 4 * C_w) ≤ Real.logb 2 (n : ℝ))
    (hN2 : 8 * (17 * C_w + 1) ^ 2 * Real.logb 2 (n : ℝ) ^ (2 * (κ + 1)) ≤ (n : ℝ) ^ (1 / 6 : ℝ))
    (hw1 : 1 ≤ w) (hwU : (w : ℝ) ≤ C_w * Real.logb 2 (n : ℝ))
    (htu1 : 1 ≤ t_u) (htuU : (t_u : ℝ) ≤ Real.logb 2 (n : ℝ) ^ κ)
    (httotU : (t_tot : ℝ) ≤ c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2) :
    let L : ℝ := Real.logb 2 (n : ℝ)
    let β : ℕ := 16 * w * t_u + 1
    let p : ℝ := 1 / (16 * (w : ℝ) * (t_u : ℝ))
    let ℓ : ℕ := Nat.floor (Real.logb (β : ℝ) ((n : ℝ) / 2))
    let K : ℕ := 100 * t_tot / ℓ
    let nMin : ℕ := β ^ (2 * ℓ / 3)
    2 ≤ β ∧ 3 ≤ ℓ ∧ totalEpochSize β ℓ ≤ n ∧ 0 < p ∧ p < 1 / 3 ∧
      2 * (w : ℝ) * (t_u : ℝ) / ((β : ℝ) - 1) + 4 * p * (w : ℝ) * (t_u : ℝ) ≤ 1 / 2 ∧
      4 * Real.sqrt (n : ℝ) ≤ (nMin : ℝ) ∧
      (K : ℝ) ≤ 200 * (κ + 2) * c * (L / Real.logb 2 L) ∧
      (t_tot : ℝ) + 1 ≤ L ^ 2 := by
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨hL16, hL_pos, hlogL4, hlogL_pos⟩ := choice_params_L_bounds hCw hL_ge
  let β : ℕ := 16 * w * t_u + 1
  let p : ℝ := 1 / (16 * (w : ℝ) * (t_u : ℝ))
  let ℓ : ℕ := Nat.floor (Real.logb (β : ℝ) ((n : ℝ) / 2))
  let K : ℕ := 100 * t_tot / ℓ
  let iMin : ℕ := 2 * ℓ / 3
  let nMin : ℕ := β ^ iMin
  have hβ_ge17 : 17 ≤ β := by dsimp [β]; nlinarith
  have hβ2 : 2 ≤ β := by omega
  have hβ_pos : (0 : ℝ) < (β : ℝ) := by positivity
  have hβ_gt1 : (1 : ℝ) < (β : ℝ) := by exact_mod_cast (show 1 < β by omega)
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 / 3 := by
    dsimp [p]
    have hwt : (16 : ℝ) ≤ 16 * (w : ℝ) * (t_u : ℝ) := by
      have hwR : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw1
      have htR : (1 : ℝ) ≤ (t_u : ℝ) := Nat.one_le_cast.mpr htu1
      nlinarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hβp : 2 * (w : ℝ) * (t_u : ℝ) / ((β : ℝ) - 1) + 4 * p * (w : ℝ) * (t_u : ℝ) ≤ 1 / 2 := by
    have hsub : (β : ℝ) - 1 = 16 * (w : ℝ) * (t_u : ℝ) := by dsimp [β]; push_cast; ring
    rw [hsub]
    dsimp [p]
    field_simp
    norm_num
  have hβ_le_base : (β : ℝ) ≤ (17 * C_w + 1) * L ^ (κ + 1) := by
    have hwt : (w : ℝ) * (t_u : ℝ) ≤ C_w * L ^ (κ + 1) := by
      have := mul_le_mul hwU htuU (by positivity) (by positivity)
      rw [show C_w * L * L ^ κ = C_w * (L ^ (1 : ℝ) * L ^ κ) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hL_pos, add_comm (1 : ℝ) κ] at this
      exact this
    have hL1 : (1 : ℝ) ≤ L ^ (κ + 1) := Real.one_le_rpow (by linarith) (by positivity)
    dsimp [β]; push_cast; nlinarith
  have hβ_le_L : (β : ℝ) ≤ L ^ (κ + 2) := by
    have h2 : (17 * C_w + 1) * L ^ (κ + 1) ≤ L * L ^ (κ + 1) := by
      have hL17 : 17 * C_w + 1 ≤ L := by linarith [le_max_left (20 * C_w + 20) (16 + 4 * C_w)]
      exact mul_le_mul_of_nonneg_right hL17 (by positivity)
    have h3 : L * L ^ (κ + 1) = L ^ (κ + 2) := by
      rw [show L * L ^ (κ + 1) = L ^ (1 : ℝ) * L ^ (κ + 1) by rw [Real.rpow_one],
        ← Real.rpow_add hL_pos]
      congr 1; ring
    linarith
  have hlogβ_le : Real.logb 2 (β : ℝ) ≤ (κ + 2) * Real.logb 2 L := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hβ_pos hβ_le_L
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hL_pos] at h1
  have hlogβ_pos : 0 < Real.logb 2 (β : ℝ) := Real.logb_pos (by norm_num) hβ_gt1
  have hlogb_eq : Real.logb (β : ℝ) ((n : ℝ) / 2) = (L - 1) / Real.logb 2 (β : ℝ) := by
    dsimp only [L]
    rw [Real.logb, Real.logb, Real.logb, Real.log_div hn_pos.ne' (by norm_num)]
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlnβ : Real.log (β : ℝ) ≠ 0 := (Real.log_pos hβ_gt1).ne'
    field_simp
  have hβ2_le : 8 * (β : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    have h2 : 8 * (β : ℝ) ^ 2 ≤ 8 * ((17 * C_w + 1) * L ^ (κ + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ_pos.le hβ_le_base 2) (by norm_num)
    have h3 : 8 * ((17 * C_w + 1) * L ^ (κ + 1)) ^ 2 =
        8 * (17 * C_w + 1) ^ 2 * L ^ (2 * (κ + 1)) := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ (κ + 1)), ← Real.rpow_mul hL_pos.le]
      rw [show (κ + 1) * (2 : ℕ) = 2 * (κ + 1) by push_cast; ring]
      ring
    exact (h2.trans h3.le).trans hN2
  have hlogβ_small : Real.logb 2 (β : ℝ) ≤ L / 12 := by
    have hβ_sq : (β : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
      have : (0 : ℝ) ≤ (β : ℝ) ^ 2 := by positivity
      linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hβ_sq
    rw [Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog
    norm_num at hlog
    linarith
  have hlogb_ge12 : (11 : ℝ) ≤ Real.logb (β : ℝ) ((n : ℝ) / 2) := by
    rw [hlogb_eq, le_div_iff₀ hlogβ_pos]
    linarith
  have hℓ_low : L / (2 * (κ + 2) * Real.logb 2 L) ≤ (ℓ : ℝ) := by
    have hdiv_ge : (L - 1) / ((κ + 2) * Real.logb 2 L) ≤ Real.logb (β : ℝ) ((n : ℝ) / 2) := by
      rw [hlogb_eq]
      exact div_le_div_of_nonneg_left (by linarith) hlogβ_pos hlogβ_le
    have hfloor : Real.logb (β : ℝ) ((n : ℝ) / 2) - 1 ≤ (ℓ : ℝ) := by
      have := Nat.sub_one_lt_floor (Real.logb (β : ℝ) ((n : ℝ) / 2))
      linarith
    have h1011 : (10 / 11 : ℝ) * Real.logb (β : ℝ) ((n : ℝ) / 2) ≤ (ℓ : ℝ) := by linarith
    have hL10 : (1 / 2 : ℝ) * L ≤ (10 / 11 : ℝ) * (L - 1) := by linarith
    calc L / (2 * (κ + 2) * Real.logb 2 L)
        = (1 / 2 : ℝ) * L / ((κ + 2) * Real.logb 2 L) := by
          have hne : (κ + 2) * Real.logb 2 L ≠ 0 := by positivity
          field_simp
      _ ≤ (10 / 11 : ℝ) * (L - 1) / ((κ + 2) * Real.logb 2 L) :=
          div_le_div_of_nonneg_right hL10 (by positivity)
      _ = (10 / 11 : ℝ) * ((L - 1) / ((κ + 2) * Real.logb 2 L)) := by ring
      _ ≤ (10 / 11 : ℝ) * Real.logb (β : ℝ) ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)
      _ ≤ (ℓ : ℝ) := h1011
  have hℓ3 : 3 ≤ ℓ := Nat.le_floor (by linarith [hlogb_ge12])
  have hepoch : totalEpochSize β ℓ ≤ n := by
    have hsum := sum_pow_lt_div β (ℓ + 1) hβ2
    simp only [Nat.add_sub_cancel] at hsum
    have hpow_le_half : (β : ℝ) ^ ℓ ≤ (n : ℝ) / 2 := by
      have h1 : (ℓ : ℝ) ≤ Real.logb (β : ℝ) ((n : ℝ) / 2) :=
        Nat.floor_le (Real.logb_nonneg hβ_gt1 (by linarith [hn16R]))
      have h2 := Real.rpow_le_rpow_of_exponent_le hβ_gt1.le h1
      rw [Real.rpow_natCast, Real.rpow_logb hβ_pos hβ_gt1.ne' (by positivity)] at h2
      exact h2
    have h2pow : 2 * β ^ ℓ ≤ n := by
      have : (2 : ℝ) * (β : ℝ) ^ ℓ ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have htot2 : totalEpochSize β ℓ ≤ 2 * β ^ ℓ := by
      have hmul : totalEpochSize β ℓ * (β - 1) ≤ (2 * β ^ ℓ) * (β - 1) := by
        calc totalEpochSize β ℓ * (β - 1) ≤ β ^ (ℓ + 1) := hsum
          _ = β ^ ℓ * β := by rw [pow_succ]
          _ ≤ β ^ ℓ * (2 * (β - 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * β ^ ℓ) * (β - 1) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    exact htot2.trans h2pow
  have hnMin_ge : 4 * Real.sqrt (n : ℝ) ≤ (nMin : ℝ) := by
    have hβ_pow : (n : ℝ) / (2 * (β : ℝ)) ≤ (β : ℝ) ^ ℓ := by
      have hlt : Real.logb (β : ℝ) ((n : ℝ) / 2) < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hpow := Real.rpow_le_rpow_of_exponent_le hβ_gt1.le hlt.le
      rw [Real.rpow_logb hβ_pos hβ_gt1.ne' (by positivity),
        Real.rpow_add hβ_pos, Real.rpow_natCast, Real.rpow_one] at hpow
      exact (div_le_iff₀ (mul_pos two_pos hβ_pos)).mpr (by linarith)
    have hexp : 2 * ℓ ≤ 3 * iMin + 3 := by dsimp [iMin]; omega
    have hcube : ((β : ℝ) ^ ℓ) ^ 2 ≤ ((nMin : ℝ) * (β : ℝ)) ^ 3 := by
      have hNat : (β ^ ℓ) ^ 2 ≤ (nMin * β) ^ 3 := by
        dsimp [nMin]
        rw [← pow_mul, mul_pow, ← pow_mul, ← pow_add, show iMin * 3 + 3 = 3 * iMin + 3 by ring,
          show ℓ * 2 = 2 * ℓ by ring]
        exact Nat.pow_le_pow_right (by omega) hexp
      exact_mod_cast hNat
    have hcube_low : ((n : ℝ) / (2 * (β : ℝ))) ^ 2 ≤ ((nMin : ℝ) * (β : ℝ)) ^ 3 :=
      (pow_le_pow_left₀ (by positivity) hβ_pow 2).trans hcube
    have h64 : (64 * Real.sqrt (n : ℝ) ^ 3) * (β : ℝ) ^ 3 ≤ ((n : ℝ) / (2 * (β : ℝ))) ^ 2 := by
      have hβ6 : (8 * (β : ℝ) ^ 2) ^ 3 ≤ ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hβ2_le 3
      have hn_half : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]
        congr 1; norm_num
      rw [hn_half] at hβ6
      have hβ5 : 256 * (β : ℝ) ^ 5 ≤ Real.sqrt (n : ℝ) := by
        have h512 : 512 * (β : ℝ) ^ 6 = (8 * (β : ℝ) ^ 2) ^ 3 := by ring
        have hstep : 256 * (β : ℝ) ^ 5 ≤ 512 * (β : ℝ) ^ 6 := by
          have hβ5nn : (0 : ℝ) ≤ (β : ℝ) ^ 5 := by positivity
          calc 256 * (β : ℝ) ^ 5 = 256 * (β : ℝ) ^ 5 * 1 := by ring
            _ ≤ 512 * (β : ℝ) ^ 5 * (β : ℝ) :=
              mul_le_mul (by linarith) hβ_gt1.le (by norm_num) (by positivity)
            _ = 512 * (β : ℝ) ^ 6 := by ring
        linarith
      have hsq : Real.sqrt (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) = (n : ℝ) ^ 2 := by
        rw [show Real.sqrt (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) =
          (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 by ring, Real.mul_self_sqrt hn_pos.le]
      have hdiv_eq : ((n : ℝ) / (2 * (β : ℝ))) ^ 2 = (n : ℝ) ^ 2 / (4 * (β : ℝ) ^ 2) := by
        field_simp; ring
      rw [hdiv_eq, le_div_iff₀ (by positivity)]
      have h256 : (64 * Real.sqrt (n : ℝ) ^ 3) * (β : ℝ) ^ 3 * (4 * (β : ℝ) ^ 2) =
          Real.sqrt (n : ℝ) ^ 3 * (256 * (β : ℝ) ^ 5) := by ring
      rw [h256, ← hsq]
      exact mul_le_mul_of_nonneg_left hβ5 (by positivity)
    have h3le : (4 * Real.sqrt (n : ℝ) * (β : ℝ)) ^ 3 ≤ ((nMin : ℝ) * (β : ℝ)) ^ 3 := by
      have hlhs : (4 * Real.sqrt (n : ℝ) * (β : ℝ)) ^ 3 =
          (64 * Real.sqrt (n : ℝ) ^ 3) * (β : ℝ) ^ 3 := by ring
      rw [hlhs]
      exact h64.trans hcube_low
    have hmul_le : 4 * Real.sqrt (n : ℝ) * (β : ℝ) ≤ (nMin : ℝ) * (β : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hpow_lt : ((nMin : ℝ) * (β : ℝ)) ^ 3 < (4 * Real.sqrt (n : ℝ) * (β : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      linarith
    exact le_of_mul_le_mul_right hmul_le hβ_pos
  have hc_pos : 0 < c := by rw [hc_def]; positivity
  have hK_le : (K : ℝ) ≤ 200 * (κ + 2) * c * (L / Real.logb 2 L) := by
    have h1 : (K : ℝ) ≤ 100 * (t_tot : ℝ) / (ℓ : ℝ) := by
      dsimp [K]
      have := Nat.cast_div_le (m := 100 * t_tot) (n := ℓ) (α := ℝ)
      push_cast at this; exact this
    have h2 : 100 * (t_tot : ℝ) / (ℓ : ℝ) ≤
        100 * (c * (L / Real.logb 2 L) ^ 2) / (L / (2 * (κ + 2) * Real.logb 2 L)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left httotU (by norm_num))
        (by positivity) hℓ_low
    have h3 : 100 * (c * (L / Real.logb 2 L) ^ 2) / (L / (2 * (κ + 2) * Real.logb 2 L)) =
        200 * (κ + 2) * c * (L / Real.logb 2 L) := by field_simp; ring
    linarith
  have httot_le_L2 : (t_tot : ℝ) + 1 ≤ L ^ 2 := by
    have hc1 : c ≤ 1 / 2 := by
      rw [hc_def, div_le_iff₀ (by positivity)]
      nlinarith
    have h16 : (16 : ℝ) ≤ (Real.logb 2 L) ^ 2 := by
      calc (16 : ℝ) = 4 * 4 := by norm_num
        _ ≤ Real.logb 2 L * Real.logb 2 L := mul_le_mul hlogL4 hlogL4 (by norm_num) hlogL_pos.le
        _ = (Real.logb 2 L) ^ 2 := (sq _).symm
    have hdiv2 : (L / Real.logb 2 L) ^ 2 ≤ L ^ 2 / 16 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h16
    have hmul_c : c * (L / Real.logb 2 L) ^ 2 ≤ (1 / 2) * (L ^ 2 / 16) :=
      mul_le_mul hc1 hdiv2 (by positivity) (by norm_num)
    have hL2_16 : (16 : ℝ) ≤ L ^ 2 := by
      calc (16 : ℝ) ≤ 16 * 16 := by norm_num
        _ ≤ L * L := mul_le_mul hL16 hL16 (by norm_num) hL_pos.le
        _ = L ^ 2 := (sq _).symm
    linarith
  exact ⟨hβ2, hℓ3, hepoch, hp0, hp1, hβp, hnMin_ge, hK_le, httot_le_L2⟩

/-- Advantage-bound algebra for `corollary_choice_parameters`. -/
private lemma choice_params_adv_bound {C_w κ η c : ℝ} {n w t_u t_tot K nMin : ℕ}
    (hCw : 0 < C_w) (hκ : 0 < κ) (hη : 0 < η) (hη10 : η ≤ 1 / 10)
    (hc_def : c = η / (200 * (κ + 2) * (κ + 4)))
    (hn16 : 16 ≤ n) (hL_ge : max (20 * C_w + 20) (16 + 4 * C_w) ≤ Real.logb 2 (n : ℝ))
    (hN5_n : 6400 * C_w * Real.logb 2 (n : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ))
    (hw1 : 1 ≤ w) (hwU : (w : ℝ) ≤ C_w * Real.logb 2 (n : ℝ))
    (htu1 : 1 ≤ t_u) (hwt : (w : ℝ) * (t_u : ℝ) ≤ C_w * Real.logb 2 (n : ℝ) ^ (κ + 1))
    (hnMin_ge : 4 * Real.sqrt (n : ℝ) ≤ (nMin : ℝ))
    (hK_le : (K : ℝ) ≤ 200 * (κ + 2) * c *
      (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))))
    (httot_le_L2 : (t_tot : ℝ) + 1 ≤ Real.logb 2 (n : ℝ) ^ 2) :
    let p : ℝ := 1 / (16 * (w : ℝ) * (t_u : ℝ))
    (9 / 20 : ℝ) * (n : ℝ) ^ (-η) ≤
      (9 / 10 : ℝ) * ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
        (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ))) := by
  intro p
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨hL16, hL_pos, hlogL4, hlogL_pos⟩ := choice_params_L_bounds hCw hL_ge
  have hpk_ge : (n : ℝ) ^ (-η) ≤ ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) * p ^ K := by
    have hden : 16 * (w : ℝ) * (t_u : ℝ) * ((t_tot : ℝ) + 1) ≤ L ^ (κ + 4) := by
      have h16Cw : 16 * C_w ≤ L := by linarith [le_max_left (20 * C_w + 20) (16 + 4 * C_w)]
      have hmul1 : 16 * (w : ℝ) * (t_u : ℝ) * ((t_tot : ℝ) + 1) ≤
          (16 * C_w) * L ^ (κ + 1) * L ^ 2 := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hwt (by norm_num : (0 : ℝ) ≤ 16))
          httot_le_L2 (by positivity) (by positivity)
        linarith
      have hmul2 : (16 * C_w) * L ^ (κ + 1) * L ^ 2 ≤ L * L ^ (κ + 1) * L ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16Cw (by positivity))
          (by positivity)
      have hexp : L * L ^ (κ + 1) * L ^ 2 = L ^ (κ + 4) := by
        rw [show L * L ^ (κ + 1) * L ^ 2 =
          L ^ (1 : ℝ) * L ^ (κ + 1) * L ^ (2 : ℝ) by rw [Real.rpow_one, Real.rpow_two],
          ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
        congr 1; ring
      linarith
    have hbase : L ^ (-(κ + 4)) ≤ p / ((t_tot : ℝ) + 1) := by
      rw [Real.rpow_neg hL_pos.le]
      dsimp [p]
      rw [div_div, one_div]
      exact inv_anti₀ (by positivity) hden
    have hpowK : (L ^ (-(κ + 4))) ^ K ≤ ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) * p ^ K := by
      have heq : ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) * p ^ K = (p / ((t_tot : ℝ) + 1)) ^ K := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_comm, ← div_eq_mul_inv,
          ← div_pow]
      rw [heq]
      exact pow_le_pow_left₀ (by positivity) hbase K
    have hexp_le : (K : ℝ) * ((κ + 4) * Real.logb 2 L) ≤ η * L := by
      have hmul := mul_le_mul_of_nonneg_right hK_le (show 0 ≤ (κ + 4) * Real.logb 2 L by positivity)
      have hsimp : 200 * (κ + 2) * c * (L / Real.logb 2 L) * ((κ + 4) * Real.logb 2 L) =
          η * L := by rw [hc_def]; field_simp
      linarith
    have hn_eq : (n : ℝ) ^ (-η) = (2 : ℝ) ^ (-(η * L)) := by
      rw [show (n : ℝ) = (2 : ℝ) ^ L from
        (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm,
        ← Real.rpow_mul (by norm_num), show L * -η = -(η * L) by ring]
    have hL_eq : (L ^ (-(κ + 4))) ^ K = (2 : ℝ) ^ (-((K : ℝ) * ((κ + 4) * Real.logb 2 L))) := by
      have h2L : (2 : ℝ) ^ (Real.logb 2 L) = L := Real.rpow_logb (by norm_num) (by norm_num) hL_pos
      rw [← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL_pos.le]
      conv_lhs => rw [← h2L]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hn_eq]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hexp_le)).trans
      (hL_eq ▸ hpowK)
  have hch_le : Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ)) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-η) := by
    have hpt : p * (t_u : ℝ) = 1 / (16 * (w : ℝ)) := by dsimp [p]; field_simp
    have h2ln2 : (3 / 10 : ℝ) ≤ 2 * Real.log 2 - 1 := by have := Real.log_two_gt_d9; linarith
    have hexp_ge : Real.log (2 * (n : ℝ) ^ η) ≤ (2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ) := by
      have hstep1 : (2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ) =
          (2 * Real.log 2 - 1) * ((p * (t_u : ℝ)) * (nMin : ℝ)) := by ring
      rw [hstep1, hpt]
      have hstep2 : (3 / 10 : ℝ) * ((1 / (16 * C_w * L)) * (4 * Real.sqrt (n : ℝ))) ≤
          (2 * Real.log 2 - 1) * ((1 / (16 * (w : ℝ))) * (nMin : ℝ)) := by
        have h1 : 1 / (16 * C_w * L) ≤ 1 / (16 * (w : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [hwU])
        have h2 : (1 / (16 * C_w * L)) * (4 * Real.sqrt (n : ℝ)) ≤
            (1 / (16 * (w : ℝ))) * (nMin : ℝ) :=
          mul_le_mul h1 hnMin_ge (by positivity) (by positivity)
        exact mul_le_mul h2ln2 h2 (by positivity) (by linarith)
      have hstep3 :
          480 * L ≤ (3 / 10 : ℝ) * ((1 / (16 * C_w * L)) * (4 * Real.sqrt (n : ℝ))) := by
        rw [show (3 / 10 : ℝ) * ((1 / (16 * C_w * L)) * (4 * Real.sqrt (n : ℝ))) =
            (3 * Real.sqrt (n : ℝ)) / (40 * C_w * L) by ring, le_div_iff₀ (by positivity)]
        linarith [hN5_n, show 480 * L * (40 * C_w * L) = 3 * (6400 * C_w * L ^ 2) by ring]
      have hlog_ub : Real.log (2 * (n : ℝ) ^ η) ≤ 2 * L := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos]
        have hln2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have hη1 : η ≤ 1 := hη10.trans (by norm_num)
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
        have hlogn : Real.log (n : ℝ) ≤ L := by
          dsimp only [L]
          rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
          have hmul := mul_le_mul_of_nonneg_left hln2 hlogn_nn
          linarith
        have hmul := mul_le_mul_of_nonneg_right hη1 hlogn_nn
        linarith [hln2, hlogn, hmul, hL16]
      linarith
    have h1 : Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ)) ≤
        Real.exp (-Real.log (2 * (n : ℝ) ^ η)) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
    rw [Real.rpow_neg hn_pos.le, one_div, ← mul_inv_rev, mul_comm ((n : ℝ) ^ η) 2]
    exact h1
  have hinv_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-η) ≤
      ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) *
        (p ^ K - Real.exp (-(2 * Real.log 2 - 1) * p * (t_u * nMin : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hch_le
      (show (0 : ℝ) ≤ (t_tot + 1 : ℝ) ^ (-(K : ℝ)) by positivity)
    have hle1 : ((t_tot + 1 : ℝ) ^ (-(K : ℝ))) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by positivity))
    have h2 := mul_le_mul_of_nonneg_right hle1 (show (0 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-η) by
      positivity)
    rw [mul_sub]
    linarith
  linarith

/-- **Corollary 3.3 (`cor:choice_parameters`)**:
For any `δ, C_w, κ > 0`, letting `η := min (δ / 16) (1 / 10)` and
`c := η / (200 * (κ + 2) * (κ + 4))`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`,
any dynamic cell-probe data structure for the Multiphase Problem for `f` with `m ≥ n^(1 + δ)`,
`1 ≤ w ≤ C_w log₂ n`, `cells ≤ 2^w`, `1 ≤ t_u ≤ (log₂ n)^κ`, and
`1 ≤ t_tot ≤ c * (log₂ n / log₂(log₂ n))^2` yields a 2.5-round protocol `P` with
* `|U| ≤ 10 * C_w * n * (log₂ n)^(κ + 1)`,
* `|Φ(U)| ≤ n - √n`,
* `|A_q| ≤ (C_w + 1) * (log₂ n)^3`, and
* `P.advantageFixed f vecS ≥ (9 / 20) * n^(-η)` for every fixed database `vecS`. -/
theorem corollary_choice_parameters {δ C_w κ : ℝ} (hδ : 0 < δ) (hCw : 0 < C_w) (hκ : 0 < κ) :
    let η : ℝ := min (δ / 16) (1 / 10)
    let c : ℝ := η / (200 * (κ + 2) * (κ + 4))
    ∃ N₀ : ℕ, ∀ {m n cells w t_u t_tot : ℕ} [NeZero m]
      {f : BitString n → BitString n → Bool}
      (_ds : MultiphaseDataStructure (m := m) f cells w t_u t_tot),
      N₀ ≤ n → (n : ℝ) ^ (1 + δ) ≤ (m : ℝ) →
      1 ≤ w → (w : ℝ) ≤ C_w * Real.logb 2 (n : ℝ) → cells ≤ 2 ^ w →
      1 ≤ t_u → (t_u : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ κ →
      1 ≤ t_tot → (t_tot : ℝ) ≤ c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 →
      ∃ P : MultiphaseProtocol25 m n,
        P.HasMsgUBound (10 * C_w * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ (κ + 1)) ∧
        P.HasMsgPhiBound ((n : ℝ) - Real.sqrt (n : ℝ)) ∧
        P.HasMsgABound ((C_w + 1) * (Real.logb 2 (n : ℝ)) ^ 3) ∧
        ∀ vecS : Fin m → BitString n, (9 / 20 : ℝ) * (n : ℝ) ^ (-η) ≤ P.advantageFixed f vecS := by
  intro η c
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hc : 0 < c := by positivity
  obtain ⟨N2, hN2⟩ := exists_N0_polylog_le_rpow
    (8 * (17 * C_w + 1) ^ 2) (1 / 6) (2 * (κ + 1)) (by norm_num)
  obtain ⟨N3, hN3⟩ := exists_N0_polylog_le_rpow 10 (1 / 2) (κ + 2) (by norm_num)
  obtain ⟨N5, hN5⟩ := exists_N0_polylog_le_rpow (6400 * C_w) (1 / 2) 2 (by norm_num)
  let N_base : ℕ := max (Nat.ceil ((2 : ℝ) ^ (max (20 * C_w + 20) (16 + 4 * C_w))))
    (Nat.ceil ((2 : ℝ) ^ (1 / (η : ℝ) + 16)))
  let N₀ : ℕ := max (max N2 (max N3 N5)) (max N_base 16)
  refine ⟨N₀, fun {m n cells w t_u t_tot} _ {f} ds hn _hm_low hw1 hwU hcells
      htu1 htuU httot1 httotU => ?_⟩
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_ge : max (20 * C_w + 20) (16 + 4 * C_w) ≤ L := by
    have h1 : Nat.ceil ((2 : ℝ) ^ (max (20 * C_w + 20) (16 + 4 * C_w))) ≤ n :=
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have h2 : (2 : ℝ) ^ (max (20 * C_w + 20) (16 + 4 * C_w)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h3
  obtain ⟨hL16, hL_pos, hlogL4, hlogL_pos⟩ := choice_params_L_bounds hCw hL_ge
  have hN2_n := hN2 n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hN3_n : 10 * L ^ (κ + 2) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact hN3 n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn)))
  have hN5_n : 6400 * C_w * L ^ 2 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two L]
    exact hN5 n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn)))
  set β : ℕ := 16 * w * t_u + 1
  set p : ℝ := 1 / (16 * (w : ℝ) * (t_u : ℝ))
  set ℓ : ℕ := Nat.floor (Real.logb (β : ℝ) ((n : ℝ) / 2))
  set K : ℕ := 100 * t_tot / ℓ
  set iMin : ℕ := 2 * ℓ / 3
  set nMin : ℕ := β ^ iMin
  obtain ⟨hβ2, hℓ3, hepoch, hp0, hp1, hβp, hnMin_ge, hK_le, httot_le_L2⟩ :=
    choice_params_setup hCw hκ hη (min_le_right _ _) rfl hn16 hL_ge hN2_n hw1 hwU htu1 htuU httotU
  change 2 ≤ β at hβ2
  change 3 ≤ ℓ at hℓ3
  change totalEpochSize β ℓ ≤ n at hepoch
  change 0 < p at hp0
  change p < 1 / 3 at hp1
  change 4 * Real.sqrt (n : ℝ) ≤ (nMin : ℝ) at hnMin_ge
  change (K : ℝ) ≤ 200 * (κ + 2) * c * (L / Real.logb 2 L) at hK_le
  change (t_tot : ℝ) + 1 ≤ L ^ 2 at httot_le_L2
  -- Invoke `new_simulation_theorem`!
  obtain ⟨P, hU, hPhi, hA, hAdv⟩ :=
    new_simulation_theorem ds hcells hw1 htu1 httot1 hβ2 hℓ3 hepoch hp0 hp1 hβp
  have hwt : (w : ℝ) * (t_u : ℝ) ≤ C_w * L ^ (κ + 1) := by
    have := mul_le_mul hwU htuU (by positivity) (by positivity)
    rw [show C_w * L * L ^ κ = C_w * (L ^ (1 : ℝ) * L ^ κ) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hL_pos, add_comm (1 : ℝ) κ] at this
    exact this
  have hlog_ℓ : Real.logb 2 ((ℓ : ℝ) + 1) ≤ L := by
    have hlt : ℓ < n := by
      have hβ_le_n : β ^ ℓ ≤ n := by
        have hmem : ℓ - 1 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
        have hstep : β ^ ℓ ≤ totalEpochSize β ℓ := by
          calc β ^ ℓ = β ^ ((ℓ - 1) + 1) := by congr 1; omega
            _ ≤ totalEpochSize β ℓ :=
              Finset.single_le_sum (f := fun k => β ^ (k + 1)) (fun _ _ => Nat.zero_le _) hmem
        exact hstep.trans hepoch
      exact lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < β)) hβ_le_n
    have hℓ_le_n : (ℓ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hℓ_le_n
  have hlog_tun : Real.logb 2 ((t_u : ℝ) * (n : ℝ) + 1) ≤ 2 * L := by
    have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) - 1 := by
      have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      linarith
    have hLκ : L ^ κ ≤ 10 * L ^ (κ + 2) := by
      have hle : L ^ κ ≤ L ^ (κ + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hnn : (0 : ℝ) ≤ L ^ (κ + 2) := by positivity
      linarith
    have htu_n : (t_u : ℝ) ≤ (n : ℝ) - 1 := by linarith [htuU, hLκ, hN3_n, hsqrt_le]
    have htu_le_n : (t_u : ℝ) * (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) htu_le_n
    rwa [Real.logb_pow] at hlog
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · -- (1) `|U| ≤ 10 C_w n L^(κ + 1)`:
    refine hU.trans ?_
    have hCwL : (1 : ℝ) ≤ C_w * L ^ (κ + 1) := by
      have h1' : (1 : ℝ) ≤ (w : ℝ) * (t_u : ℝ) := by
        have := Nat.mul_le_mul hw1 htu1; exact_mod_cast this
      linarith
    have hL_le_n : L ≤ (n : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 2 by positivity)
      rw [Real.log_div hn_pos.ne' (by norm_num)] at hlog
      have hln2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hln2_hi : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      dsimp only [L]
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have hmul : (n : ℝ) * (1 / 2) ≤ (n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hln2_lo (by positivity)
      linarith [hlog, hln2_hi, hmul]
    have hw_le_wt : (t_u : ℝ) ≤ C_w * L ^ (κ + 1) := by
      have hwR : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw1
      have htu0 : (0 : ℝ) ≤ (t_u : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hwR htu0
      linarith [h1, hwt]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hprod1 : (2 * (w : ℝ) + 2) * ((t_u : ℝ) * (n : ℝ)) ≤ 4 * C_w * (n : ℝ) * L ^ (κ + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hwt hn_nn
      have h2 := mul_le_mul_of_nonneg_right hw_le_wt hn_nn
      have heq : (2 * (w : ℝ) + 2) * ((t_u : ℝ) * (n : ℝ)) =
          2 * ((w : ℝ) * (t_u : ℝ) * (n : ℝ)) + 2 * ((t_u : ℝ) * (n : ℝ)) := by ring
      rw [heq]
      linarith
    have hrest : (n : ℝ) + Real.logb 2 ((ℓ : ℝ) + 1) +
        Real.logb 2 ((t_u : ℝ) * (n : ℝ) + 1) + 1 ≤ 6 * C_w * (n : ℝ) * L ^ (κ + 1) := by
      have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hsum4 : (n : ℝ) + Real.logb 2 ((ℓ : ℝ) + 1) +
          Real.logb 2 ((t_u : ℝ) * (n : ℝ) + 1) + 1 ≤ 5 * (n : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hCwL hn_nn
      linarith
    linarith
  · -- (2) `|Φ(U)| ≤ n - √n`:
    refine hPhi.trans ?_
    have h10L : 10 * L ≤ Real.sqrt (n : ℝ) := by
      have hL1 : L ≤ L ^ (κ + 2) := by
        calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
          _ ≤ L ^ (κ + 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    have hover : Real.logb 2 ((ℓ : ℝ) + 1) + 2 * Real.logb 2 ((t_u : ℝ) * (n : ℝ) + 1) + 2 ≤
        Real.sqrt (n : ℝ) := by linarith
    change (n : ℝ) - (nMin : ℝ) / 2 + Real.logb 2 ((ℓ : ℝ) + 1) +
      2 * Real.logb 2 ((t_u : ℝ) * (n : ℝ) + 1) + 2 ≤ (n : ℝ) - Real.sqrt (n : ℝ)
    linarith
  · -- (3) `|A_q| ≤ (C_w + 1) * L ^ 3`:
    refine hA.trans ?_
    have hK_le_L : (K : ℝ) ≤ L := by
      have hcoef : 200 * (κ + 2) * c ≤ 1 := by
        dsimp [c]
        have h1 : 200 * (κ + 2) * (η / (200 * (κ + 2) * (κ + 4))) = η / (κ + 4) := by
          field_simp
        rw [h1]
        have : η ≤ 1 / 10 := min_le_right _ _
        rw [div_le_one (by positivity)]; linarith
      have hdiv : L / Real.logb 2 L ≤ L := div_le_self hL_pos.le (by linarith)
      have hdiv_nn : 0 ≤ L / Real.logb 2 L := by positivity
      calc (K : ℝ) ≤ 200 * (κ + 2) * c * (L / Real.logb 2 L) := hK_le
        _ ≤ 1 * L := mul_le_mul hcoef hdiv hdiv_nn (by norm_num)
        _ = L := one_mul L
    have hlog_ttot : Real.logb 2 ((t_tot : ℝ) + 1) ≤ 2 * Real.logb 2 L := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) httot_le_L2
      rwa [Real.logb_pow] at h
    have hlogL_le_L : Real.logb 2 L ≤ L := by
      have hlog := Real.log_le_sub_one_of_pos (show 0 < L / 2 by positivity)
      rw [Real.log_div hL_pos.ne' (by norm_num)] at hlog
      have hln2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hln2_hi : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have hmul : L * (1 / 2) ≤ L * Real.log 2 := mul_le_mul_of_nonneg_left hln2_lo hL_pos.le
      linarith [hlog, hln2_hi, hmul]
    have h2w1 : (2 * (w : ℝ) + 1) * (t_tot : ℝ) ≤ (C_w + 1 / 2) * L ^ 3 := by
      have h2w : 2 * (w : ℝ) + 1 ≤ (2 * C_w + 1) * L := by linarith [hwU, hL16]
      have hdiv : (L / Real.logb 2 L) ^ 2 ≤ L ^ 2 := by
        rw [div_pow]
        have h1le : (1 : ℝ) ≤ (Real.logb 2 L) ^ 2 := by
          calc (1 : ℝ) ≤ 4 * 4 := by norm_num
            _ ≤ Real.logb 2 L * Real.logb 2 L :=
              mul_le_mul hlogL4 hlogL4 (by norm_num) hlogL_pos.le
            _ = (Real.logb 2 L) ^ 2 := (sq _).symm
        exact div_le_self (by positivity) h1le
      have hc1 : c ≤ 1 / 2 := by
        dsimp [c]
        have hη10 : η ≤ 1 / 10 := min_le_right _ _
        rw [div_le_iff₀ (by positivity)]
        have hprod : (8 : ℝ) ≤ (κ + 2) * (κ + 4) := by
          have := mul_le_mul (show (2 : ℝ) ≤ κ + 2 by linarith)
            (show (4 : ℝ) ≤ κ + 4 by linarith) (by norm_num) (by positivity)
          linarith
        linarith [hη10, hprod]
      have httot_L2 : (t_tot : ℝ) ≤ L ^ 2 / 2 :=
        httotU.trans ((mul_le_mul hc1 hdiv (by positivity) (by norm_num)).trans (by linarith))
      have hmul := mul_le_mul h2w httot_L2 (by positivity) (by positivity)
      have hL3 : (2 * C_w + 1) * L * (L ^ 2 / 2) = (C_w + 1 / 2) * L ^ 3 := by ring
      linarith
    have hKL : (K : ℝ) * Real.logb 2 ((t_tot : ℝ) + 1) ≤ 2 * L ^ 2 := by
      have hlog_ttot_2L : Real.logb 2 ((t_tot : ℝ) + 1) ≤ 2 * L := by
        linarith [hlog_ttot, hlogL_le_L]
      have hlog_ttot_nn : 0 ≤ Real.logb 2 ((t_tot : ℝ) + 1) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hmul := mul_le_mul hK_le_L hlog_ttot_2L hlog_ttot_nn hL_pos.le
      linarith [hmul, show L * (2 * L) = 2 * L ^ 2 by ring]
    have hL2_le_L3 : L ^ 2 ≤ L ^ 3 / 16 := by
      have hmul := mul_le_mul_of_nonneg_left hL16 (show (0 : ℝ) ≤ L ^ 2 by positivity)
      linarith [hmul, show L ^ 2 * L = L ^ 3 by ring]
    have hL_le_L2 : L ≤ L ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L by linarith) hL_pos.le
      linarith [hmul, show L * L = L ^ 2 by ring]
    change (2 * (w : ℝ) + 1) * (t_tot : ℝ) + (K : ℝ) * Real.logb 2 ((t_tot : ℝ) + 1) +
      Real.logb 2 ((t_tot : ℝ) + 1) + 2 ≤ (C_w + 1) * L ^ 3
    have h16L : (16 : ℝ) ≤ L ^ 2 := by
      calc (16 : ℝ) ≤ 16 * 16 := by norm_num
        _ ≤ L * L := mul_le_mul hL16 hL16 (by norm_num) hL_pos.le
        _ = L ^ 2 := (sq _).symm
    linarith [h2w1, hKL, hlog_ttot, hlogL_le_L, hL_le_L2, hL2_le_L3, h16L]
  · -- (4) Per-database advantage lower bound `(9 / 20) n^(-η) ≤ P.advantageFixed f vecS`:
    intro vecS
    refine le_trans ?_ (hAdv vecS)
    exact choice_params_adv_bound hCw hκ hη (min_le_right _ _) rfl hn16 hL_ge hN5_n hw1 hwU
      htu1 hwt hnMin_ge hK_le httot_le_L2

/-! ### Lemma 3.10 (`lem:comm_lb`) and Main Theorem (`thm:main_informal`) -/

/-- **Lemma 3.10 (`lem:comm_lb`)**:
For any `δ, C_w, κ > 0`, letting `η := min (δ / 16) (1 / 10)`, for all sufficiently large `n`
and `m ≥ n^(1 + δ)`, no 2.5-round Multiphase Communication Game protocol for Inner Product over
`𝔽₂` can simultaneously satisfy the Corollary 3.3 message-length and advantage bounds. -/
theorem lemma_comm_lb {δ C_w κ : ℝ} (hδ : 0 < δ) (hCw : 0 < C_w) :
    let η : ℝ := min (δ / 16) (1 / 10)
    ∃ N₁ : ℕ, ∀ {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n),
      N₁ ≤ n → (n : ℝ) ^ (1 + δ) ≤ (m : ℝ) →
      P.HasMsgUBound (10 * C_w * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ (κ + 1)) →
      P.HasMsgPhiBound ((n : ℝ) - Real.sqrt (n : ℝ)) →
      P.HasMsgABound ((C_w + 1) * (Real.logb 2 (n : ℝ)) ^ 3) →
      ¬((9 / 20 : ℝ) * (n : ℝ) ^ (-η) ≤
        P.advantage innerProductBool (uniformOfFintype (BitString n))) := by
  intro η
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨N1, hN1⟩ := exists_N0_polylog_le_rpow (8 * (C_w + 2)) (1 / 10) 3 (by norm_num)
  obtain ⟨N2, hN2⟩ := exists_N0_polylog_le_rpow (40 * C_w) (δ / 2) (κ + 1) (by positivity)
  obtain ⟨N3, hN3⟩ := exists_N0_polylog_le_rpow (δ / 2) (1 / 2) 1 (by norm_num)
  let N_alg : ℕ := max (Nat.ceil ((11 : ℝ) ^ (5 : ℕ)))
    (max (Nat.ceil ((20 : ℝ) ^ (1 / (min (δ / 16) (1 / 10)))))
      (Nat.ceil ((2 : ℝ) ^ (100 : ℕ))))
  let N₁ : ℕ := max (max N1 (max N2 N3)) N_alg
  refine ⟨N₁, fun {m n} _ P hn hm hU hPhi hA hadv => ?_⟩
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hn_ge_11_5 : (11 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((11 : ℝ) ^ (5 : ℕ)) ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [show (0 : ℝ) < (11 : ℝ) ^ (5 : ℕ) by norm_num]
  have hL_ge100 : (100 : ℝ) ≤ L := by
    have h1 : Nat.ceil ((2 : ℝ) ^ (100 : ℕ)) ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3
  have hL_pos : 0 < L := by linarith
  set α : ℝ := (n : ℝ) ^ (-(1 / 5 : ℝ))
  set B : ℝ := (C_w + 2) * L ^ 3
  set γ : ℝ := (δ / 8) * L
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 / 10 := by
    have h1 : (11 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) hn_ge_11_5 (show 0 ≤ (1 / 5 : ℝ) by norm_num)
      rw [← Real.rpow_natCast (11 : ℝ), ← Real.rpow_mul (by norm_num)] at hp
      norm_num at hp
      exact hp
    rw [show α = ((n : ℝ) ^ (1 / 5 : ℝ))⁻¹ by dsimp [α]; rw [Real.rpow_neg hn_pos.le]]
    have : ((n : ℝ) ^ (1 / 5 : ℝ))⁻¹ ≤ (11 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    linarith
  have hB_ge : ((n : ℝ) - Real.sqrt (n : ℝ)) / (m : ℝ) + (C_w + 1) * L ^ 3 ≤ B := by
    have h1 : ((n : ℝ) - Real.sqrt (n : ℝ)) / (m : ℝ) ≤ 1 := by
      have hm1 : (n : ℝ) ≤ (m : ℝ) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ (m : ℝ) := hm
      rw [div_le_one (by linarith)]
      have := Real.sqrt_nonneg (n : ℝ)
      linarith
    have hL1 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith)
    dsimp [B]; nlinarith
  have hB_gt : α < B := by
    have hL1 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith)
    have h1 : (1 : ℝ) ≤ B := by dsimp [B]; nlinarith
    linarith
  have hmin : (n : ℝ) + 2 * γ ≤
      ((n : ℝ) - 2 * B / α ^ 2 - 1) + ((n : ℝ) - ((n : ℝ) - Real.sqrt (n : ℝ)) - 10 * α - 1) := by
    have h2B : 2 * B / α ^ 2 ≤ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) := by
      have hαsq : (α ^ 2)⁻¹ = (n : ℝ) ^ (2 / 5 : ℝ) := by
        dsimp [α]
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
          show -(1 / 5 : ℝ) * (2 : ℕ) = -(2 / 5 : ℝ) by norm_num,
          Real.rpow_neg hn_pos.le, inv_inv]
      rw [div_eq_mul_inv, hαsq]
      have hN1_b := hN1 n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hN1_b
      change 8 * (C_w + 2) * L ^ 3 ≤ (n : ℝ) ^ (1 / 10 : ℝ) at hN1_b
      have hmul : 2 * B * (n : ℝ) ^ (2 / 5 : ℝ) =
          (1 / 4 : ℝ) * ((8 * (C_w + 2) * L ^ 3) * (n : ℝ) ^ (2 / 5 : ℝ)) := by dsimp [B]; ring
      rw [hmul, Real.sqrt_eq_rpow]
      have hstep : (1 / 4 : ℝ) * ((8 * (C_w + 2) * L ^ 3) * (n : ℝ) ^ (2 / 5 : ℝ)) ≤
          (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hN1_b (by positivity)) (by norm_num)
      rw [← Real.rpow_add hn_pos,
        show (1 / 10 : ℝ) + 2 / 5 = 1 / 2 by norm_num] at hstep
      exact hstep
    have h2γ : 2 * γ ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
      have hN3_b := hN3 n ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_left _ _).trans hn)))
      rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at hN3_b
      dsimp [γ]; linarith
    have hsqrt_ge : (16 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]
      linarith
    linarith
  have hcorr :
      10 * C_w * (n : ℝ) * L ^ (κ + 1) / ((1 - α) ^ 2 * (m : ℝ)) ≤ (2 : ℝ) ^ (-2 * γ) := by
    have h1mα : (1 / 2 : ℝ) ≤ (1 - α) ^ 2 := by nlinarith
    have hstep1 : 10 * C_w * (n : ℝ) * L ^ (κ + 1) / ((1 - α) ^ 2 * (m : ℝ)) ≤
        20 * C_w * L ^ (κ + 1) * (n : ℝ) ^ (-δ) := by
      have hden_pos : 0 < (1 - α) ^ 2 * (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have : (0 : ℝ) < (n : ℝ) ^ (1 + δ) := by positivity
          linarith
        exact mul_pos (by nlinarith) hm_pos
      rw [div_le_iff₀ hden_pos]
      have hpow : (n : ℝ) ^ (-δ) * (n : ℝ) ^ (1 + δ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, show -δ + (1 + δ) = 1 by ring, Real.rpow_one]
      have hmul : (1 / 2 : ℝ) * (n : ℝ) ^ (1 + δ) ≤ (1 - α) ^ 2 * (m : ℝ) :=
        mul_le_mul h1mα hm (by positivity) (by nlinarith)
      calc 10 * C_w * (n : ℝ) * L ^ (κ + 1)
          = 20 * C_w * L ^ (κ + 1) * ((n : ℝ) ^ (-δ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 + δ))) := by
            rw [show (n : ℝ) ^ (-δ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 + δ)) =
              (1 / 2 : ℝ) * ((n : ℝ) ^ (-δ) * (n : ℝ) ^ (1 + δ)) by ring, hpow]; ring
        _ ≤ 20 * C_w * L ^ (κ + 1) * ((n : ℝ) ^ (-δ) * ((1 - α) ^ 2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul (by positivity))
              (by positivity)
        _ = 20 * C_w * L ^ (κ + 1) * (n : ℝ) ^ (-δ) * ((1 - α) ^ 2 * (m : ℝ)) := by ring
    have hstep2 : 20 * C_w * L ^ (κ + 1) * (n : ℝ) ^ (-δ) ≤ (n : ℝ) ^ (-(δ / 2)) := by
      have hN2_b := hN2 n ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_left _ _).trans hn)))
      have hmul := mul_le_mul_of_nonneg_right hN2_b (show 0 ≤ (n : ℝ) ^ (-δ) by positivity)
      rw [← Real.rpow_add hn_pos, show δ / 2 + -δ = -(δ / 2) by ring] at hmul
      have hnn : (0 : ℝ) ≤ 20 * C_w * L ^ (κ + 1) * (n : ℝ) ^ (-δ) := by positivity
      change 40 * C_w * L ^ (κ + 1) * (n : ℝ) ^ (-δ) ≤ _ at hmul
      linarith
    have hstep3 : (n : ℝ) ^ (-(δ / 2)) ≤ (2 : ℝ) ^ (-2 * γ) := by
      rw [show (n : ℝ) = (2 : ℝ) ^ L from
        (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm,
        ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      dsimp [γ]; nlinarith
    exact hstep1.trans (hstep2.trans hstep3)
  have hub := lemma_comm_lb_nonasymptotic P hU hPhi hA hB_ge hα0 hα1 hB_gt hmin hcorr
  have hstrict : 3 * (2 : ℝ) ^ (-γ) + 2 * α < (9 / 20 : ℝ) * (n : ℝ) ^ (-η) := by
    have hn_ge_20 : (20 : ℝ) ≤ (n : ℝ) ^ η := by
      have h1 : Nat.ceil ((20 : ℝ) ^ (1 / η)) ≤ n :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      have h2 : (20 : ℝ) ^ (1 / η) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have h3 := Real.rpow_le_rpow (by positivity) h2 hη.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one] at h3
    have h2γ_le : (2 : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-η) * (n : ℝ) ^ (-η) := by
      rw [← Real.rpow_add hn_pos,
        show (n : ℝ) = (2 : ℝ) ^ L from
          (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm,
        ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hη_le : η ≤ δ / 16 := min_le_left _ _
      dsimp [γ]; nlinarith
    have hα_le : α ≤ (n : ℝ) ^ (-η) * (n : ℝ) ^ (-η) := by
      rw [← Real.rpow_add hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hη_le : η ≤ 1 / 10 := min_le_right _ _
      linarith
    have hinv20 : (n : ℝ) ^ (-η) ≤ 1 / 20 := by
      rw [Real.rpow_neg hn_pos.le, one_div]
      exact inv_anti₀ (by norm_num) hn_ge_20
    have hpos : (0 : ℝ) < (n : ℝ) ^ (-η) := by positivity
    nlinarith
  linarith

/-- **Main Theorem (`thm:main_informal`)**:
For the Multiphase Problem with Inner Product over `𝔽₂`, for any `δ, C_w, κ > 0`, there exist
`c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, `m ≥ n^(1 + δ)`, word size `1 ≤ w ≤ C_w log₂ n`,
`cells ≤ 2^w`, and update time `1 ≤ t_u ≤ (log₂ n)^κ`, every dynamic cell-probe data structure
must have query time `t_tot ≥ c * (log₂ n / log₂ (log₂ n))^2`. -/
theorem thm_main_informal {δ C_w κ : ℝ} (hδ : 0 < δ) (hCw : 0 < C_w) (hκ : 0 < κ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {m n cells w t_u t_tot : ℕ} [NeZero m]
      (_ds : MultiphaseDataStructure (m := m) (n := n) innerProductBool cells w t_u t_tot),
      N₀ ≤ n → (n : ℝ) ^ (1 + δ) ≤ (m : ℝ) →
      1 ≤ w → (w : ℝ) ≤ C_w * Real.logb 2 (n : ℝ) → cells ≤ 2 ^ w →
      1 ≤ t_u → (t_u : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ κ →
      c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤ (t_tot : ℝ) := by
  let η : ℝ := min (δ / 16) (1 / 10)
  let c : ℝ := η / (200 * (κ + 2) * (κ + 4))
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hc : 0 < c := by positivity
  obtain ⟨N0, hN0⟩ := corollary_choice_parameters hδ hCw hκ
  obtain ⟨N1, hN1⟩ := lemma_comm_lb (κ := κ) hδ hCw
  refine ⟨c, hc, max N0 (max N1 16), fun {m n cells w t_u t_tot} _ ds hn hm hw1 hwU hcells
      htu1 htuU => ?_⟩
  by_contra hlt
  push Not at hlt
  have httot1 : 1 ≤ t_tot := by
    by_contra h0
    have ht0 : t_tot = 0 := by omega
    have hn1 : 0 < n := by
      have : 16 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      omega
    let q0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    have hconst : ∀ m1 m2 : Mem cells w, (ds.queryTree q0).eval m1 = (ds.queryTree q0).eval m2 := by
      have hdep : (ds.queryTree q0).depth = 0 := Nat.eq_zero_of_le_zero (ht0 ▸ ds.query_depth_le q0)
      cases htr : ds.queryTree q0 with
      | pure v => intro _ _; rfl
      | liftBind op cont =>
        exfalso
        have hpos : 0 < ProbeTree.depth (PFunctor.FreeM.liftBind op cont) := by
          cases op with
          | read _ => rw [ProbeTree.depth]; exact Nat.succ_pos _
          | write _ _ => rw [ProbeTree.depth]; exact Nat.succ_pos _
        rw [htr] at hdep
        omega
    let vecS : Fin m → BitString n := fun _ _ => true
    let X0 : BitString n := fun _ => false
    let X1 : BitString n := fun i => decide (i.1 = 0)
    have heq := hconst ((ds.toIndexedScheme vecS).runSeq (updateOps X0)).2
      ((ds.toIndexedScheme vecS).runSeq (updateOps X1)).2
    rw [ds.correct_toIndexedScheme_updateOps, ds.correct_toIndexedScheme_updateOps] at heq
    have hf0 : innerProductBool (vecS q0) X0 = false := by
      change (∑ _i : Fin n, (true : Bool) * false) = false
      have h0 : (true : Bool) * false = 0 := by decide
      simp [h0]; rfl
    have hf1 : innerProductBool (vecS q0) X1 = true := by
      change (∑ i : Fin n, (true : Bool) * decide (i.1 = 0)) = true
      rw [Finset.sum_eq_single ⟨0, hn1⟩]
      · simp only [decide_true]; decide
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp only [hne, decide_false]; decide
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hf0, hf1] at heq
    exact Bool.false_ne_true heq
  obtain ⟨P, hU, hPhi, hA, hAdv⟩ := hN0 ds ((le_max_left _ _).trans hn) hm hw1 hwU hcells
    htu1 htuU httot1 hlt.le
  have hadv_all : (9 / 20 : ℝ) * (n : ℝ) ^ (-η) ≤
      P.advantage innerProductBool (uniformOfFintype (BitString n)) := by
    rw [advantage_eq_sum_advantageFixed]
    calc (9 / 20 : ℝ) * (n : ℝ) ^ (-η)
        = ∑ vecS : Fin m → BitString n,
            ((pi fun _ : Fin m => uniformOfFintype (BitString n)) vecS).toReal *
              ((9 / 20 : ℝ) * (n : ℝ) ^ (-η)) := by rw [← Finset.sum_mul, sum_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun vecS _ =>
          mul_le_mul_of_nonneg_left (hAdv vecS) ENNReal.toReal_nonneg
  exact hN1 P ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) hm hU hPhi hA hadv_all

/-- **Main Theorem (max-time form)**:
Unconditional `Ω((log n / log log n)²)` lower bound on `max {t_u, t_tot}` for the Multiphase
Problem with Inner Product over `𝔽₂`. -/
theorem thm_main_max_lower_bound {δ C_w : ℝ} (hδ : 0 < δ) (hCw : 0 < C_w) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {m n cells w t_u t_tot : ℕ} [NeZero m]
      (_ds : MultiphaseDataStructure (m := m) (n := n) innerProductBool cells w t_u t_tot),
      N₀ ≤ n → (n : ℝ) ^ (1 + δ) ≤ (m : ℝ) →
      1 ≤ w → (w : ℝ) ≤ C_w * Real.logb 2 (n : ℝ) → cells ≤ 2 ^ w → 1 ≤ t_u →
      c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
        (max t_u t_tot : ℝ) := by
  obtain ⟨c, hc, N₀, hmain⟩ := thm_main_informal hδ hCw (by norm_num : (0 : ℝ) < 3)
  refine ⟨min c 1, lt_min hc one_pos, max N₀ 16, fun {m n cells w t_u t_tot} _ ds hn hm hw1 hwU
      hcells htu1 => ?_⟩
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hL4 : (4 : ℝ) ≤ L := by
    have h1 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h1
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h2
    norm_num at h2; exact h2
  have hlogL2 : (2 : ℝ) ≤ Real.logb 2 L := by
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hL4
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h2
    norm_num at h2; exact h2
  by_cases htu_big : (L : ℝ) ^ (3 : ℝ) ≤ (t_u : ℝ)
  · have hstep : min c 1 * (L / Real.logb 2 L) ^ 2 ≤ L ^ (3 : ℝ) := by
      have h1 : (L / Real.logb 2 L) ^ 2 ≤ L ^ 2 := by
        rw [div_pow]
        exact div_le_self (by positivity) (by nlinarith)
      have h2 : L ^ 2 ≤ L ^ (3 : ℝ) := by
        rw [show L ^ 2 = L ^ (2 : ℝ) from (Real.rpow_two L).symm]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h3 : min c 1 ≤ 1 := min_le_right _ _
      nlinarith
    exact hstep.trans (htu_big.trans (by exact_mod_cast le_max_left t_u t_tot))
  · push Not at htu_big
    have httot := hmain ds ((le_max_left _ _).trans hn) hm hw1 hwU hcells htu1 htu_big.le
    have h1 : min c 1 * (L / Real.logb 2 L) ^ 2 ≤ c * (L / Real.logb 2 L) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    exact h1.trans (httot.trans (by exact_mod_cast le_max_right t_u t_tot))

/-! ### Corollary 1.6: Lower Bounds for the Three Application Problems -/

/-- **Corollary 1.6 (Problem 1.3)**: Dynamic Matrix-Vector Multiplication over `𝔽₂`. -/
theorem corollary_matvec_lower_bound {δ C_w : ℝ} (hδ : 0 < δ) (hCw : 0 < C_w) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {m n cells w t_u t_tot : ℕ} [NeZero m]
      (_ds : DynamicMatVecF2 m n cells w t_u t_tot),
      N₀ ≤ n → (n : ℝ) ^ (1 + δ) ≤ (m : ℝ) →
      1 ≤ w → (w : ℝ) ≤ C_w * Real.logb 2 (n : ℝ) → cells ≤ 2 ^ w → 1 ≤ t_u →
      c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
        (max t_u t_tot : ℝ) :=
  thm_main_max_lower_bound hδ hCw

/-- **Corollary 1.6 (Problem 1.4)**: Dynamic `k`-Path Parity (`k ≥ 2`). -/
theorem corollary_kpath_lower_bound {δ C_w : ℝ} (hδ : 0 < δ) (hCw : 0 < C_w) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {m n k cells w t_u t_tot : ℕ} [NeZero m]
      (_hk : 2 ≤ k)
      (_ds : DynamicKPathParityDataStructure (m + n + (k - 1)) k cells w t_u t_tot),
      N₀ ≤ n → (n : ℝ) ^ (1 + δ) ≤ (m : ℝ) →
      1 ≤ w → (w : ℝ) ≤ C_w * Real.logb 2 (n : ℝ) → cells ≤ 2 ^ w → 1 ≤ t_u →
      c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
        (max t_u t_tot : ℝ) := by
  obtain ⟨c, hc, N₀, hmain⟩ := thm_main_max_lower_bound hδ hCw
  refine ⟨c, hc, N₀, fun {m n k cells w t_u t_tot} _ hk ds hn hm hw1 hwU hcells htu1 => ?_⟩
  exact hmain (dynamicKPathParity_to_multiphase hk ds) hn hm hw1 hwU hcells htu1

/-- **Corollary 1.6 (Problem 1.5)**: Erickson's Problem (Counting Version). -/
theorem corollary_erickson_lower_bound {δ C_w : ℝ} (hδ : 0 < δ) (hCw : 0 < C_w) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {m n cells w t_u t_tot : ℕ} [NeZero m]
      (_ds : EricksonDataStructure m (n + 2) cells w t_u t_tot),
      N₀ ≤ n → (n : ℝ) ^ (1 + δ) ≤ (m : ℝ) →
      1 ≤ w → (w : ℝ) ≤ C_w * Real.logb 2 (n : ℝ) → cells ≤ 2 ^ w → 1 ≤ t_u →
      c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
        (max t_u t_tot : ℝ) := by
  obtain ⟨c, hc, N₀, hmain⟩ := thm_main_max_lower_bound hδ hCw
  refine ⟨c / 3, by positivity, N₀, fun {m n cells w t_u t_tot} _ ds hn hm hw1 hwU
      hcells htu1 => ?_⟩
  have hred := hmain (erickson_to_multiphase ds) hn hm hw1 hwU hcells htu1
  have hmax : (max (t_u : ℝ) ((2 * t_u + t_tot : ℕ) : ℝ)) ≤
      3 * (max (t_u : ℝ) (t_tot : ℝ)) := by
    have h1 : (t_u : ℝ) ≤ max (t_u : ℝ) (t_tot : ℝ) := le_max_left _ _
    have h2 : (t_tot : ℝ) ≤ max (t_u : ℝ) (t_tot : ℝ) := le_max_right _ _
    have hle : (t_u : ℝ) ≤ ((2 * t_u + t_tot : ℕ) : ℝ) := by push_cast; linarith
    rw [max_eq_right hle]
    push_cast
    linarith
  have hred' : c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
      max (t_u : ℝ) ((2 * t_u + t_tot : ℕ) : ℝ) := by
    simpa only [Nat.cast_max] using hred
  linarith

/-! ### Joint Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Instances -/

/-- Non-degenerate joint non-vacuity witness for `MultiphaseDataStructure`:
on `m = 2, n = 2, cells = 4, w = 2, t_u = 1, t_tot = 3` (with `cells ≤ 2^w`), there exists a
genuine dynamic cell-probe data structure solving `innerProductBool`. -/
theorem nonvacuity_multiphase_ds :
    Nonempty (MultiphaseDataStructure (m := 2) (n := 2) innerProductBool 4 2 1 3) := by
  -- Cells `0, 1` hold `X 0, X 1`; cells `2, 3` hold `vecS 0, vecS 1` encoded in `Fin 4`.
  let enc2 (s : BitString 2) : Fin 4 :=
    ⟨(if s 0 then 1 else 0) + 2 * (if s 1 then 1 else 0), by
      cases s 0 <;> cases s 1 <;> decide⟩
  let dec2 (v : Fin 4) : BitString 2 := fun i =>
    if i.1 = 0 then decide (v.1 % 2 = 1) else decide (v.1 / 2 = 1)
  have hdec (s : BitString 2) : dec2 (enc2 s) = s := by
    funext i; fin_cases i <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
      simp [enc2, dec2, h0, h1]
  let ds : MultiphaseDataStructure (m := 2) (n := 2) innerProductBool 4 2 1 3 :=
    { preprocess := fun vecS c =>
        if c.1 = 2 then enc2 (vecS 0)
        else if c.1 = 3 then enc2 (vecS 1)
        else ⟨0, by norm_num⟩
      updateStep := fun _ op =>
        ProbeTree.write (S := 4) (w := 2) ⟨op.1.1, by omega⟩
          (if op.2 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩)
      queryTree := fun q =>
        PFunctor.FreeM.liftBind (.read (S := 4) (w := 2) ⟨0, by norm_num⟩) fun v0 =>
          PFunctor.FreeM.liftBind (.read (S := 4) (w := 2) ⟨1, by norm_num⟩) fun v1 =>
            PFunctor.FreeM.liftBind (.read (S := 4) (w := 2) ⟨2 + q.1, by omega⟩) fun vs =>
              PFunctor.FreeM.pure (innerProductBool (dec2 vs)
                (fun i => if i.1 = 0 then decide (v0.1 = 1) else decide (v1.1 = 1)))
      update_depth_le := fun _ _ => by
        change ProbeTree.depth
          (PFunctor.FreeM.liftBind (ProbeOp.write _ _) PFunctor.FreeM.pure) ≤ 1
        simp [ProbeTree.depth]
      query_depth_le := fun _ => by simp [ProbeTree.depth, Finset.sup_const]
      correct := fun vecS X q => by
        have hmem :
            let scheme : IndexedScheme (MultiphaseUpdateOp 2) (fun _ => PUnit) 4 2 :=
              ⟨fun c => if c.1 = 2 then enc2 (vecS 0)
                else if c.1 = 3 then enc2 (vecS 1) else ⟨0, by norm_num⟩,
               fun _ op => ProbeTree.write (S := 4) (w := 2) ⟨op.1.1, by omega⟩
                 (if op.2 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩)⟩
            let mF := (scheme.runSeq (List.ofFn fun i : Fin 2 => (i, X i))).2
            mF ⟨0, by norm_num⟩ = (if X 0 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩) ∧
            mF ⟨1, by norm_num⟩ = (if X 1 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩) ∧
            mF ⟨2 + q.1, by omega⟩ = enc2 (vecS q) := by
          simp only [IndexedScheme.runSeq, IndexedScheme.runInterval, List.ofFn_succ,
            List.ofFn_zero, ProbeTree.run_write]
          fin_cases q <;> simp [Function.update]
        dsimp only [ProbeTree.eval, ProbeTree.run]
        rw [hmem.1, hmem.2.1, hmem.2.2, hdec]
        congr 1
        funext i
        fin_cases i <;> cases h0 : X 0 <;> cases h1 : X 1 <;> simp [h0, h1] }
  exact ⟨ds⟩

/-- Non-degenerate joint non-vacuity witness for `MultiphaseProtocol25`:
on `m = 2, n = 2`, there exists a 2.5-round protocol achieving advantage `1` on
`innerProductBool` with `|U| ≤ 2`, `|Φ(U)| ≤ 0`, `|A_q| ≤ 2`. -/
theorem nonvacuity_multiphase_protocol :
    ∃ P : MultiphaseProtocol25 2 2,
      P.HasMsgUBound 2 ∧ P.HasMsgPhiBound 0 ∧ P.HasMsgABound 2 ∧
      P.advantage innerProductBool (uniformOfFintype (BitString 2)) = 1 := by
  let P : MultiphaseProtocol25 2 2 :=
    { MsgU := BitString 2
      MsgPhi := PUnit
      MsgA := BitString 2
      RandPhi := PUnit
      RandA := PUnit
      RandB := PUnit
      merlin := fun _ X => X
      phi := fun _ _ => PUnit.unit
      alice := fun vecS _ _ q => vecS q
      bob := fun X _ _ _ a _ => innerProductBool a X
      randPhiDist := PMF.pure PUnit.unit
      randADist := PMF.pure PUnit.unit
      randBDist := PMF.pure PUnit.unit }
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · change Real.logb 2 (Fintype.card (BitString 2)) ≤ 2
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  · change Real.logb 2 (Fintype.card PUnit) ≤ 0
    simp
  · change Real.logb 2 (Fintype.card (BitString 2)) ≤ 2
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  · exact P.advantage_eq_one_of_forall_eq _ _ fun _ _ _ _ _ _ => rfl

end Papers.arxiv_2603_25914
