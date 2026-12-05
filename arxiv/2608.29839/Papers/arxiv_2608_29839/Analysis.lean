module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Prabhat, Snigdha Thakur, Ankur Raina,
   "Ancilla-mediated fixed-point quantum search using Grover iterations", arXiv:2608.29839,
   https://arxiv.org/abs/2608.29839. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29839.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Probability Bounds and Query Complexity

Exact analytical proofs for Section 3 of Yash Prabhat, Snigdha Thakur, and Ankur Raina,
*Ancilla-mediated fixed-point quantum search using Grover iterations* (`arXiv:2608.29839`).

## Main results

* `Papers.arxiv_2608_29839.groverOptIter_le_maxGroverIter`: the small-angle Grover iteration
  count `ε` is maximized at `M = 1` (Eqs. (6), (22), `eq: epsilon`, `eq: t_max_iter`).
* `Papers.arxiv_2608_29839.scheduleLen_pow_bounds` and `scheduleLen_reaches_peak`: the schedule
  length `a = ⌈log₂(π √N)⌉` satisfies `(π / 2) √N ≤ 2^{a - 1} < π √N` and reaches
  `2^{a - 1} θ_min ≥ π / 2` (Eq. (24), `eq: 2^a`).
* `Papers.arxiv_2608_29839.existsUnique_critical_index`: for every `θ ∈ (0, π / 2)`, there is a
  unique index `c` with `π / 4 ≤ 2^c θ < π / 2`, and `c + 1 ≤ a - 1` when `1 ≤ M < N`
  (Eq. (28), `eq: jtheta`).
* `Papers.arxiv_2608_29839.no_critical_index_at_pi_div_two`: disproof at the right endpoint
  `θ = π / 2` (clarifying `main.tex:603`, where `θ = π / 2` instead converges at `j = 0` with
  probability `1`).
* `Papers.arxiv_2608_29839.twoCheckProb_ge_twentyFive_div_twentySeven`, `twoCheckProb_ge_09259`,
  `twoCheckProb_min_attained`: exact sharp minimum `25 / 27 > 0.9259` of
  `p_{c,1}(x) = 1 - cos²(x) cos²(2x)` on `[π / 4, π / 2]`, attained at `x = arccos(1 / √6)`
  (Eqs. (29)–(30), (33), `eq: P_Sj1`, `eq: pc1x`, `eq: Pjbound`).
* `Papers.arxiv_2608_29839.cumSuccessProb_eq_one_sub_prod` and `cumSuccessProb_mono`:
  telescoping formula `P_j = 1 - ∏_{m=0}^j cos²(2^m θ)` and monotonic fixed-point convergence
  (Eq. (32), `Eq: Pj`).
* `Papers.arxiv_2608_29839.cumOracleCost_eq`, `worstCase_oracle_bound`,
  `exists_check_guaranteed_bound`, `noSolution_oracle_bound`: exact oracle counts `O_j = 2^j`,
  worst-case guarantee `P_t ≥ 25 / 27` in `O_t < π √(N / M)` queries, and `M = 0` exhaustion cost
  `O_{a - 1} ∈ [(π / 2) √N, π √N)` (Eqs. (34)–(36), `eq: oc`, `eq: OT`).
* `Papers.arxiv_2608_29839.expectedQueries_le_three_halves_sqrt`: unconditional upper bound
  `𝔼(O_j) ≤ 𝔼_total(θ, j) ≤ (3 / 2) √(N / M)` via Viète's cosine product identity
  (Eqs. (37), (39)).
-/

public section

namespace Papers.arxiv_2608_29839

open Finset Real
open Cslib.Quantum

section SearchAngleAndSchedule

/-- For `1 ≤ M ≤ N`, the search angle `θ = arcsin(√(M / N))` is strictly positive and at most
`π / 2`. -/
theorem fpSearchAngle_pos {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    0 < fpSearchAngle N M := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M) hMN)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  exact Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (div_pos hM' hN))

/-- For `1 ≤ M < N`, the search angle `θ = arcsin(√(M / N))` is strictly less than `π / 2`. -/
theorem fpSearchAngle_lt_pi_div_two {N M : ℕ} (hMN : M < N) :
    fpSearchAngle N M < Real.pi / 2 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le M) hMN)
  have hlt : (M : ℝ) / N < 1 := (div_lt_one hN).mpr (by exact_mod_cast hMN)
  have hsqrt : Real.sqrt ((M : ℝ) / N) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) hlt
  change Real.arcsin (Real.sqrt ((M : ℝ) / N)) < Real.pi / 2
  rw [← Real.arcsin_one]
  exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg ((M : ℝ) / N)]) hsqrt le_rfl

/-- `fpSearchAngle N M` is monotonically non-decreasing in `M`. -/
theorem fpSearchAngle_mono_right {N M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    fpSearchAngle N M₁ ≤ fpSearchAngle N M₂ := by
  apply Real.arcsin_le_arcsin
  apply Real.sqrt_le_sqrt
  gcongr

/-- The small-angle optimal Grover iteration count `ε(N, M)` is bounded above by its worst-case
`M = 1` value `ε₀(N)` (Eqs. (6), (22), `eq: epsilon`, `eq: t_max_iter`). -/
theorem groverOptIter_le_maxGroverIter {N M : ℕ} (hM : 1 ≤ M) :
    groverOptIter N M ≤ maxGroverIter N := by
  rw [maxGroverIter_eq, groverOptIter_eq_floor, groverOptIter_eq_floor]
  apply Nat.floor_mono
  have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hdiv : (N : ℝ) / M ≤ (N : ℝ) / (1 : ℕ) := by
    simp only [Nat.cast_one, div_one]
    exact div_le_self (Nat.cast_nonneg N) hM'
  have hsqrt : Real.sqrt ((N : ℝ) / M) ≤ Real.sqrt ((N : ℝ) / (1 : ℕ)) :=
    Real.sqrt_le_sqrt hdiv
  have hpi : 0 ≤ Real.pi / 4 := by positivity
  linarith [mul_le_mul_of_nonneg_left hsqrt hpi]

/-- Exact peak-angle comparison: because `sin θ < θ` for `θ > 0`, the exact angle-solution peak
`π / (4θ) - 1/2` is strictly below the small-angle approximation `(π / 4) √(N / M) - 1/2`
(Eqs. (5)–(6), `main.tex:276–283`). -/
theorem exact_peak_lt_small_angle_approx {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    Real.pi / (4 * fpSearchAngle N M) - 1 / 2 <
      Real.pi / 4 * Real.sqrt ((N : ℝ) / M) - 1 / 2 := by
  set θ := fpSearchAngle N M
  have hθ0 : 0 < θ := fpSearchAngle_pos hM hMN
  have hsin : Real.sin θ = Real.sqrt ((M : ℝ) / N) := sin_searchAngle hMN
  have hlt : Real.sqrt ((M : ℝ) / N) < θ := hsin ▸ Real.sin_lt hθ0
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M) hMN)
  have hpos : 0 < Real.sqrt ((M : ℝ) / N) := Real.sqrt_pos.mpr (div_pos hM' hN')
  have hinv : 1 / θ < Real.sqrt ((N : ℝ) / M) := by
    have h1 : 1 / θ < 1 / Real.sqrt ((M : ℝ) / N) := one_div_lt_one_div_of_lt hpos hlt
    have h2 : 1 / Real.sqrt ((M : ℝ) / N) = Real.sqrt ((N : ℝ) / M) := by
      rw [one_div, ← Real.sqrt_inv, inv_div]
    linarith
  have hpi4 : 0 < Real.pi / 4 := by positivity
  have hmul : Real.pi / 4 * (1 / θ) < Real.pi / 4 * Real.sqrt ((N : ℝ) / M) :=
    mul_lt_mul_of_pos_left hinv hpi4
  have hrew : Real.pi / (4 * θ) = Real.pi / 4 * (1 / θ) := by ring
  linarith

/-- For every `N ≥ 1`, the schedule length `a(N) = ⌈log₂(π √N)⌉` satisfies `2 ≤ a(N)`. -/
theorem two_le_scheduleLen {N : ℕ} (hN : 1 ≤ N) : 2 ≤ scheduleLen N := by
  rw [scheduleLen_eq_ceil]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrt : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN1
  have hpi : (2 : ℝ) < Real.pi * Real.sqrt N := by
    have := Real.pi_gt_three
    nlinarith
  have hlog : (1 : ℝ) < Real.logb 2 (Real.pi * Real.sqrt N) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)]
    simpa using hpi
  have hceil : (1 : ℝ) < ((⌈Real.logb 2 (Real.pi * Real.sqrt N)⌉₊ : ℕ) : ℝ) :=
    lt_of_lt_of_le hlog (Nat.le_ceil _)
  have hnat : 1 < ⌈Real.logb 2 (Real.pi * Real.sqrt N)⌉₊ := by exact_mod_cast hceil
  omega

/-- Exact power-of-two bounds on the final schedule scale `2^{a(N) - 1}` for `N ≥ 1`:
`(π / 2) √N ≤ 2^{a(N) - 1} < π √N` (`main.tex:202–204`, Eq. (24), `eq: 2^a`). -/
theorem scheduleLen_pow_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.pi / 2 * Real.sqrt N ≤ (2 : ℝ) ^ (scheduleLen N - 1) ∧
      (2 : ℝ) ^ (scheduleLen N - 1) < Real.pi * Real.sqrt N := by
  have ha2 : 2 ≤ scheduleLen N := two_le_scheduleLen hN
  have ha1 : 1 ≤ scheduleLen N := by omega
  have hpos : 0 < Real.pi * Real.sqrt N :=
    mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N)))
  have hlog_nonneg : 0 ≤ Real.logb 2 (Real.pi * Real.sqrt N) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hsqrt : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    nlinarith [Real.pi_gt_three]
  have hle : Real.logb 2 (Real.pi * Real.sqrt N) ≤ (scheduleLen N : ℝ) := by
    rw [scheduleLen_eq_ceil]
    exact Nat.le_ceil _
  have hlt : (scheduleLen N : ℝ) < Real.logb 2 (Real.pi * Real.sqrt N) + 1 := by
    rw [scheduleLen_eq_ceil]
    exact Nat.ceil_lt_add_one hlog_nonneg
  have hcast : ((scheduleLen N - 1 : ℕ) : ℝ) = (scheduleLen N : ℝ) - 1 := by
    rw [Nat.cast_sub ha1, Nat.cast_one]
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hlow_rpow : Real.pi * Real.sqrt N ≤ (2 : ℝ) ^ (scheduleLen N : ℝ) := by
    calc Real.pi * Real.sqrt N
        = (2 : ℝ) ^ Real.logb 2 (Real.pi * Real.sqrt N) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (2 : ℝ) ^ (scheduleLen N : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase.le hle
  have hlow_nat : (2 : ℝ) ^ (scheduleLen N : ℝ) = 2 * (2 : ℝ) ^ (scheduleLen N - 1) := by
    rw [Real.rpow_natCast]
    conv_lhs => rw [show scheduleLen N = (scheduleLen N - 1) + 1 by omega]
    rw [pow_succ']
  have hhigh_rpow : (2 : ℝ) ^ ((scheduleLen N - 1 : ℕ) : ℝ) < Real.pi * Real.sqrt N := by
    calc (2 : ℝ) ^ ((scheduleLen N - 1 : ℕ) : ℝ)
        < (2 : ℝ) ^ Real.logb 2 (Real.pi * Real.sqrt N) :=
          Real.rpow_lt_rpow_of_exponent_lt hbase (by linarith)
      _ = Real.pi * Real.sqrt N := Real.rpow_logb (by norm_num) (by norm_num) hpos
  rw [Real.rpow_natCast] at hhigh_rpow
  exact ⟨by linarith, hhigh_rpow⟩

/-- The doubling schedule with `a = ⌈log₂(π √N)⌉` reaches past the first amplitude peak
`π / 2` even in the worst case `M = 1`: `2^{a - 1} θ_min ≥ π / 2` (Eq. (24), `eq: 2^a`). -/
theorem scheduleLen_reaches_peak {N : ℕ} (hN : 1 ≤ N) :
    Real.pi / 2 ≤ (2 : ℝ) ^ (scheduleLen N - 1) * fpSearchAngle N 1 := by
  have hsN : Real.sqrt N ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < N)).ne'
  have hθ0 : 0 ≤ fpSearchAngle N 1 := searchAngle_nonneg N 1
  have hsin : Real.sin (fpSearchAngle N 1) = 1 / Real.sqrt N := by
    rw [sin_searchAngle hN, Nat.cast_one, Real.sqrt_div (by norm_num),
      Real.sqrt_one]
  have hθ_ge : 1 / Real.sqrt N ≤ fpSearchAngle N 1 := by
    rw [← hsin]
    exact Real.sin_le hθ0
  have hpow := (scheduleLen_pow_bounds hN).1
  calc Real.pi / 2
      = (Real.pi / 2 * Real.sqrt N) * (1 / Real.sqrt N) := by field_simp [hsN]
    _ ≤ (2 : ℝ) ^ (scheduleLen N - 1) * fpSearchAngle N 1 :=
        mul_le_mul hpow hθ_ge (by positivity) (by positivity)

/-- At `N = 2`, the closed form `scheduleLen 2 = 3` strictly exceeds the smallest integer `a = 2`
satisfying `2^{a - 1} θ_min ≥ π / 2` (since `θ_min = π / 4` gives `2^{2 - 1} θ_min = π / 2`). -/
theorem scheduleLen_two_strictly_gt_minimal :
    Real.pi / 2 ≤ (2 : ℝ) ^ (2 - 1) * fpSearchAngle 2 1 ∧ scheduleLen 2 = 3 := by
  have hθ : fpSearchAngle 2 1 = Real.pi / 4 := by
    change Real.arcsin (Real.sqrt ((1 : ℕ) / (2 : ℕ) : ℝ)) = Real.pi / 4
    have hval : Real.sqrt ((1 : ℕ) / (2 : ℕ) : ℝ) = Real.sqrt 2 / 2 := by
      rw [Nat.cast_one, Nat.cast_ofNat, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp
      linarith
    rw [hval, ← Real.sin_pi_div_four]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine ⟨by rw [hθ]; norm_num; linarith, ?_⟩
  rw [scheduleLen_eq_ceil]
  simp only [Nat.cast_ofNat]
  have hsqrt2_gt : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_lt : Real.sqrt 2 < (1.42 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have h4 : (4 : ℝ) < Real.pi * Real.sqrt 2 := by nlinarith
  have h8 : Real.pi * Real.sqrt 2 < (8 : ℝ) := by nlinarith
  have hlo : (2 : ℝ) < Real.logb 2 (Real.pi * Real.sqrt 2) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)]
    norm_num
    exact h4
  have hhi : Real.logb 2 (Real.pi * Real.sqrt 2) < 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
    norm_num
    exact h8
  have hge : 2 < ⌈Real.logb 2 (Real.pi * Real.sqrt 2)⌉₊ := by
    have : (2 : ℝ) < ((⌈Real.logb 2 (Real.pi * Real.sqrt 2)⌉₊ : ℕ) : ℝ) :=
      lt_of_lt_of_le hlo (Nat.le_ceil _)
    exact_mod_cast this
  have hle : ⌈Real.logb 2 (Real.pi * Real.sqrt 2)⌉₊ ≤ 3 :=
    Nat.ceil_le.mpr (by exact_mod_cast hhi.le)
  omega

end SearchAngleAndSchedule

section CriticalIndexAndTwoCheckProb

/-- For every `θ ∈ (0, π / 2)`, there exists a unique index `c : ℕ` such that
`π / 4 ≤ 2^c θ < π / 2` (Eq. (28), `eq: jtheta`; sharpened from `(0, π / 2]` at `main.tex:603`). -/
theorem existsUnique_critical_index {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    ∃! c : ℕ, Real.pi / 4 ≤ checkAngle θ c ∧ checkAngle θ c < Real.pi / 2 := by
  classical
  have hne : ∃ k : ℕ, Real.pi / 4 ≤ (2 : ℝ) ^ k * θ := by
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi / (4 * θ))
    refine ⟨k, ?_⟩
    have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have h1 : Real.pi / 4 < (k : ℝ) * θ := by
      have h4θ : 0 < 4 * θ := by positivity
      have := (div_lt_iff₀ h4θ).mp hk
      linarith
    have h2 : (k : ℝ) * θ ≤ (2 : ℝ) ^ k * θ :=
      mul_le_mul_of_nonneg_right hpow hθ0.le
    linarith
  let c := Nat.find hne
  have hc_lo : Real.pi / 4 ≤ checkAngle θ c := by
    rw [checkAngle_eq_mul]
    exact Nat.find_spec hne
  have hc_hi : checkAngle θ c < Real.pi / 2 := by
    cases hc : c with
    | zero =>
      simpa [checkAngle_zero] using hθ
    | succ k =>
      have hk : ¬ Real.pi / 4 ≤ (2 : ℝ) ^ k * θ := Nat.find_min hne (by omega : k < c)
      push Not at hk
      rw [checkAngle_eq_mul, pow_succ']
      linarith
  refine ⟨c, ⟨hc_lo, hc_hi⟩, ?_⟩
  intro c' ⟨hc'_lo, hc'_hi⟩
  rw [checkAngle_eq_mul] at hc_lo hc_hi hc'_lo hc'_hi
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hsucc : c' + 1 ≤ c := hlt
    have hpow : (2 : ℝ) ^ (c' + 1) ≤ (2 : ℝ) ^ c :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsucc
    have h2 : Real.pi / 2 ≤ (2 : ℝ) ^ c * θ := by
      calc Real.pi / 2
          = 2 * (Real.pi / 4) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ c' * θ) := by linarith [hc'_lo]
        _ = (2 : ℝ) ^ (c' + 1) * θ := by rw [pow_succ']; ring
        _ ≤ (2 : ℝ) ^ c * θ := mul_le_mul_of_nonneg_right hpow hθ0.le
    linarith [hc_hi]
  · have hsucc : c + 1 ≤ c' := hgt
    have hpow : (2 : ℝ) ^ (c + 1) ≤ (2 : ℝ) ^ c' :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsucc
    have h2 : Real.pi / 2 ≤ (2 : ℝ) ^ c' * θ := by
      calc Real.pi / 2
          = 2 * (Real.pi / 4) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ c * θ) := by linarith [hc_lo]
        _ = (2 : ℝ) ^ (c + 1) * θ := by rw [pow_succ']; ring
        _ ≤ (2 : ℝ) ^ c' * θ := mul_le_mul_of_nonneg_right hpow hθ0.le
    linarith [hc'_hi]

/-- Endpoint disproof (`main.tex:603`): at `θ = π / 2` (all states marked, `M = N`), no index
`c : ℕ` satisfies `π / 4 ≤ 2^c θ < π / 2`, because `2^c (π / 2) ≥ π / 2` for every `c`.
The algorithm instead converges at `j = 0` with probability `1` (`cumSuccessProb_at_pi_div_two`). -/
theorem no_critical_index_at_pi_div_two :
    ¬ ∃ c : ℕ, Real.pi / 4 ≤ checkAngle (Real.pi / 2) c ∧
      checkAngle (Real.pi / 2) c < Real.pi / 2 := by
  rintro ⟨c, _, hc_hi⟩
  rw [checkAngle_eq_mul] at hc_hi
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpi : 0 < Real.pi / 2 := by positivity
  have hge : Real.pi / 2 ≤ (2 : ℝ) ^ c * (Real.pi / 2) := by
    simpa using mul_le_mul_of_nonneg_right hpow hpi.le
  exact not_lt_of_ge hge hc_hi

/-- For `1 ≤ M < N`, both `c` and `c + 1` lie inside the schedule `{0, ..., a(N) - 1}`:
`c + 1 ≤ scheduleLen N - 1` (ensuring Eq. (33) applies to the full schedule). -/
theorem critical_index_succ_le_scheduleLen_sub_one {N M c : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (hc : checkAngle (fpSearchAngle N M) c < Real.pi / 2) :
    c + 1 ≤ scheduleLen N - 1 := by
  rw [checkAngle_eq_mul] at hc
  have hN : 1 ≤ N := by omega
  have hθ0 : 0 < fpSearchAngle N M := fpSearchAngle_pos hM hMN.le
  have hpeak : Real.pi / 2 ≤ (2 : ℝ) ^ (scheduleLen N - 1) * fpSearchAngle N M := by
    calc Real.pi / 2
        ≤ (2 : ℝ) ^ (scheduleLen N - 1) * fpSearchAngle N 1 := scheduleLen_reaches_peak hN
      _ ≤ (2 : ℝ) ^ (scheduleLen N - 1) * fpSearchAngle N M :=
          mul_le_mul_of_nonneg_left (fpSearchAngle_mono_right hM) (by positivity)
  have hpow_lt : (2 : ℝ) ^ c < (2 : ℝ) ^ (scheduleLen N - 1) := by
    nlinarith [hc, hpeak]
  have hnat_lt : c < scheduleLen N - 1 := by
    by_contra hge
    push Not at hge
    have : (2 : ℝ) ^ (scheduleLen N - 1) ≤ (2 : ℝ) ^ c :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
    linarith
  omega

/-- Equivalent product form `p_{c,1}(x) = 1 - cos²(x) cos²(2x)` (Eq. (30), `eq: pc1x`). -/
theorem twoCheckProb_eq_one_sub (x : ℝ) :
    twoCheckProb x = 1 - Real.cos x ^ 2 * Real.cos (2 * x) ^ 2 := by
  rw [twoCheckProb_eq_add]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq (2 * x)]

/-- Exact sharp upper bound `cos²(x) cos²(2x) ≤ 2 / 27` on `[π / 4, π / 2]` (`main.tex:603`),
proved algebraically via `2 / 27 - t (2t - 1)² = (2 - 3t)(6t - 1)² / 27` with `t = cos²(x)`. -/
theorem cos_sq_mul_cos_two_sq_le {x : ℝ} (hlo : Real.pi / 4 ≤ x) (hhi : x ≤ Real.pi / 2) :
    Real.cos x ^ 2 * Real.cos (2 * x) ^ 2 ≤ 2 / 27 := by
  have hcos_nonneg : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩
  have hcos_le : Real.cos x ≤ Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hlo
  set t := Real.cos x ^ 2
  have ht_le : t ≤ 1 / 2 := by
    have hsq : Real.cos x ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 :=
      pow_le_pow_left₀ hcos_nonneg hcos_le 2
    have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hcos2 : Real.cos (2 * x) = 2 * t - 1 := by
    simpa [t] using Real.cos_two_mul x
  rw [hcos2]
  have hnonneg : 0 ≤ (2 - 3 * t) * (6 * t - 1) ^ 2 / 27 := by
    have h1 : 0 ≤ 2 - 3 * t := by linarith
    exact div_nonneg (mul_nonneg h1 (sq_nonneg _)) (by norm_num)
  linarith [show (2 : ℝ) / 27 - t * (2 * t - 1) ^ 2 = (2 - 3 * t) * (6 * t - 1) ^ 2 / 27 by ring]

/-- Sharp lower bound `p_{c,1}(x) ≥ 25 / 27` for all `x ∈ [π / 4, π / 2]` (`main.tex:603`). -/
theorem twoCheckProb_ge_twentyFive_div_twentySeven {x : ℝ}
    (hlo : Real.pi / 4 ≤ x) (hhi : x ≤ Real.pi / 2) :
    25 / 27 ≤ twoCheckProb x := by
  rw [twoCheckProb_eq_one_sub]
  linarith [cos_sq_mul_cos_two_sq_le hlo hhi]

/-- Decimal lower bound `p_{c,1}(x) ≥ 0.9259` for all `x ∈ [π / 4, π / 2]`
(Eq. (33), `eq: Pjbound`). -/
theorem twoCheckProb_ge_09259 {x : ℝ} (hlo : Real.pi / 4 ≤ x) (hhi : x ≤ Real.pi / 2) :
    (9259 : ℝ) / 10000 ≤ twoCheckProb x := by
  linarith [twoCheckProb_ge_twentyFive_div_twentySeven hlo hhi]

/-- Endpoint value `p_{c,1}(π / 4) = 1` (`main.tex:603`). -/
theorem twoCheckProb_pi_div_four : twoCheckProb (Real.pi / 4) = 1 := by
  rw [twoCheckProb_eq_one_sub]
  have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h, Real.cos_pi_div_two]
  ring

/-- Sharpness witness (`main.tex:603`): at `x* = arccos(1 / √6) ∈ (π / 4, π / 2)`,
`cos²(x*) cos²(2x*) = 2 / 27` and `p_{c,1}(x*) = 25 / 27` (strictly below `0.926`). -/
theorem twoCheckProb_min_attained :
    let x := Real.arccos (1 / Real.sqrt 6)
    Real.pi / 4 < x ∧ x < Real.pi / 2 ∧
      Real.cos x ^ 2 * Real.cos (2 * x) ^ 2 = 2 / 27 ∧
      twoCheckProb x = 25 / 27 ∧ twoCheckProb x < (926 : ℝ) / 1000 := by
  intro x
  have hval_pos : 0 < 1 / Real.sqrt 6 :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hval_lt : 1 / Real.sqrt 6 < Real.sqrt 2 / 2 := by
    have hsq : (1 / Real.sqrt 6) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hval_le1 : 1 / Real.sqrt 6 ≤ 1 := by
    have hs2 : Real.sqrt 2 / 2 ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    linarith
  have hcos_x : Real.cos x = 1 / Real.sqrt 6 :=
    Real.cos_arccos (by linarith) hval_le1
  have hx_gt : Real.pi / 4 < x := by
    have h1 : Real.pi / 4 = Real.arccos (Real.sqrt 2 / 2) := by
      rw [← Real.cos_pi_div_four,
        Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    rw [h1]
    exact Real.arccos_lt_arccos (by linarith) hval_lt (by
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith)
  have hx_lt : x < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hval_pos hval_le1
  have hcos_sq : Real.cos x ^ 2 = 1 / 6 := by
    rw [hcos_x, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hprod : Real.cos x ^ 2 * Real.cos (2 * x) ^ 2 = 2 / 27 := by
    rw [Real.cos_two_mul, hcos_sq]
    norm_num
  have hp : twoCheckProb x = 25 / 27 := by
    rw [twoCheckProb_eq_one_sub, hprod]
    norm_num
  exact ⟨hx_gt, hx_lt, hprod, hp, by rw [hp]; norm_num⟩

end CriticalIndexAndTwoCheckProb

section TelescopingAndWorstCaseBounds

private theorem prod_le_one_of_unit {α : Type*} {s : Finset α} {f : α → ℝ}
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) :
    ∏ a ∈ s, f a ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ b ∈ s, f b :=
      Finset.prod_nonneg fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb)
    have hs1 : ∏ b ∈ s, f b ≤ 1 :=
      ih (fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ h1 b (Finset.mem_insert_of_mem hb))
    exact (mul_le_mul_of_nonneg_right ha1 hs0).trans (by simpa using hs1)

private theorem prod_le_prod_of_subset_unit {α : Type*} {s t : Finset α}
    (hst : s ⊆ t) {f : α → ℝ} (h0 : ∀ a ∈ t, 0 ≤ f a) (h1 : ∀ a ∈ t, f a ≤ 1) :
    ∏ a ∈ t, f a ≤ ∏ a ∈ s, f a := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs_nonneg : 0 ≤ ∏ a ∈ s, f a := Finset.prod_nonneg fun a ha ↦ h0 a (hst ha)
  have hdiff_le : ∏ a ∈ t \ s, f a ≤ 1 :=
    prod_le_one_of_unit (fun a ha ↦ h0 a (Finset.mem_sdiff.mp ha).1)
      (fun a ha ↦ h1 a (Finset.mem_sdiff.mp ha).1)
  calc (∏ a ∈ t \ s, f a) * ∏ a ∈ s, f a
      ≤ 1 * ∏ a ∈ s, f a := mul_le_mul_of_nonneg_right hdiff_le hs_nonneg
    _ = ∏ a ∈ s, f a := one_mul _

/-- Telescoping cumulative success probability `P_j = 1 - ∏_{m=0}^j cos²(2^m θ)`
(Eq. (32), `Eq: Pj`). -/
theorem cumSuccessProb_eq_one_sub_prod (θ : ℝ) (j : ℕ) :
    cumSuccessProb θ j = 1 - ∏ m ∈ Finset.range (j + 1), Real.cos (checkAngle θ m) ^ 2 := by
  induction j with
  | zero =>
    simp only [cumSuccessProb_zero_idx, firstSuccessProb_eq_mul, zero_add, Finset.range_one,
      Finset.prod_singleton, Finset.range_zero, Finset.prod_empty, mul_one]
    linarith [Real.sin_sq_add_cos_sq (checkAngle θ 0)]
  | succ j ih =>
    rw [cumSuccessProb_succ, ih, firstSuccessProb_eq_mul, Finset.prod_range_succ (n := j + 1)]
    have hsc := Real.sin_sq_add_cos_sq (checkAngle θ (j + 1))
    set P := ∏ m ∈ Finset.range (j + 1), Real.cos (checkAngle θ m) ^ 2
    linear_combination P * hsc

/-- Fixed-point monotonicity: `P_j` is monotonically non-decreasing in `j` (eliminating
Grover's soufflé over-rotation problem). -/
theorem cumSuccessProb_mono (θ : ℝ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    cumSuccessProb θ j₁ ≤ cumSuccessProb θ j₂ := by
  rw [cumSuccessProb_eq_sum, cumSuccessProb_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
  intro l _ _
  rw [firstSuccessProb_eq_mul]
  exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

/-- For any `c` with `c + 1 ≤ j`, `P_j ≥ p_{c,1}(2^c θ)` (Eq. (33), `eq: Pjbound`). -/
theorem cumSuccessProb_ge_twoCheckProb (θ : ℝ) {c j : ℕ} (hcj : c + 1 ≤ j) :
    twoCheckProb (checkAngle θ c) ≤ cumSuccessProb θ j := by
  rw [cumSuccessProb_eq_one_sub_prod, twoCheckProb_eq_one_sub]
  have hsub : ({c, c + 1} : Finset ℕ) ⊆ Finset.range (j + 1) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_range]
    omega
  have hprod := prod_le_prod_of_subset_unit hsub
    (f := fun m ↦ Real.cos (checkAngle θ m) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun m _ ↦ Real.cos_sq_le_one _)
  have hpair : ∏ m ∈ ({c, c + 1} : Finset ℕ), Real.cos (checkAngle θ m) ^ 2 =
      Real.cos (checkAngle θ c) ^ 2 * Real.cos (2 * checkAngle θ c) ^ 2 := by
    rw [Finset.prod_pair (by omega : c ≠ c + 1), checkAngle_succ]
  linarith

/-- When `θ = π / 2` (all states marked), convergence occurs with probability `1` already at
check `j = 0`, and for every `j`. -/
theorem cumSuccessProb_at_pi_div_two (j : ℕ) :
    cumSuccessProb (Real.pi / 2) j = 1 := by
  rw [cumSuccessProb_eq_one_sub_prod]
  have hzero : ∏ m ∈ Finset.range (j + 1), Real.cos (checkAngle (Real.pi / 2) m) ^ 2 = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos j)) (by simp [Real.cos_pi_div_two])
  linarith

/-- When `θ = 0` (`M = 0`, no solution exists), convergence probability is `0` for every `j`. -/
theorem cumSuccessProb_zero (j : ℕ) : cumSuccessProb 0 j = 0 := by
  rw [cumSuccessProb_eq_one_sub_prod]
  have hone : ∏ m ∈ Finset.range (j + 1), Real.cos (checkAngle 0 m) ^ 2 = 1 :=
    Finset.prod_eq_one fun m _ ↦ by simp [checkAngle_eq_mul]
  linarith

/-- Exact cumulative oracle cost `O_j = 2^j` through check `j` (Eq. (35)). -/
theorem cumOracleCost_eq (j : ℕ) : cumOracleCost j = 2 ^ j := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [cumOracleCost_succ, ih, stepOracleCost_succ, pow_succ']
    omega

/-- Strict worst-case query bound at check `c + 1`: `O_{c + 1} = 2^{c + 1} < π √(N / M)`
for every `1 ≤ M < N` and critical index `c` (Eq. (36), `eq: OT`). -/
theorem worstCase_oracle_bound {N M c : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (hc : checkAngle (fpSearchAngle N M) c < Real.pi / 2) :
    (cumOracleCost (c + 1) : ℝ) < Real.pi * Real.sqrt ((N : ℝ) / M) := by
  rw [checkAngle_eq_mul] at hc
  set θ := fpSearchAngle N M
  have hθ0 : 0 < θ := fpSearchAngle_pos hM hMN.le
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsin : Real.sin θ = Real.sqrt ((M : ℝ) / N) := sin_searchAngle hMN.le
  have hsin_lt : Real.sqrt ((M : ℝ) / N) < θ := hsin ▸ Real.sin_lt hθ0
  have hpos : 0 < Real.sqrt ((M : ℝ) / N) := Real.sqrt_pos.mpr (div_pos hM' hN')
  have h2c1 : (2 : ℝ) ^ (c + 1) * θ < Real.pi := by
    rw [pow_succ']
    linarith [hc]
  have hlt1 : (2 : ℝ) ^ (c + 1) < Real.pi / θ := (lt_div_iff₀ hθ0).mpr h2c1
  have hlt2 : Real.pi / θ < Real.pi * Real.sqrt ((N : ℝ) / M) := by
    have hdiv : Real.pi / θ < Real.pi / Real.sqrt ((M : ℝ) / N) :=
      div_lt_div_of_pos_left Real.pi_pos hpos hsin_lt
    have hsqrt : Real.pi / Real.sqrt ((M : ℝ) / N) = Real.pi * Real.sqrt ((N : ℝ) / M) := by
      rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
    linarith
  rw [cumOracleCost_eq]
  push_cast
  linarith

/-- Unified worst-case guarantee for all `1 ≤ M ≤ N`: there exists a check index
`t ≤ scheduleLen N - 1` achieving `P_t ≥ 25 / 27 > 0.9259` with strictly fewer than
`π √(N / M)` oracle calls (Eqs. (33), (36)). -/
theorem exists_check_guaranteed_bound {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∃ t ≤ scheduleLen N - 1,
      25 / 27 ≤ cumSuccessProb (fpSearchAngle N M) t ∧
      (cumOracleCost t : ℝ) < Real.pi * Real.sqrt ((N : ℝ) / M) := by
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · have hself : fpSearchAngle M M = Real.pi / 2 := searchAngle_self (by omega)
      rw [hself, cumSuccessProb_at_pi_div_two]
      norm_num
    · have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      rw [cumOracleCost_eq, pow_zero, Nat.cast_one, div_self hM', Real.sqrt_one, mul_one]
      linarith [Real.pi_gt_three]
  · obtain ⟨c, ⟨hc_lo, hc_hi⟩, _⟩ :=
      existsUnique_critical_index (fpSearchAngle_pos hM hMN) (fpSearchAngle_lt_pi_div_two hlt)
    refine ⟨c + 1, critical_index_succ_le_scheduleLen_sub_one hM hlt hc_hi, ?_,
      worstCase_oracle_bound hM hlt hc_hi⟩
    calc (25 : ℝ) / 27
        ≤ twoCheckProb (checkAngle (fpSearchAngle N M) c) :=
          twoCheckProb_ge_twentyFive_div_twentySeven hc_lo hc_hi.le
      _ ≤ cumSuccessProb (fpSearchAngle N M) (c + 1) :=
          cumSuccessProb_ge_twoCheckProb _ le_rfl

/-- The full schedule of length `a(N)` guarantees convergence probability at least
`25 / 27 > 0.9259` for every `1 ≤ M ≤ N` (Eq. (33), `eq: Pjbound`). -/
theorem cumSuccessProb_schedule_ge {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    25 / 27 ≤ cumSuccessProb (fpSearchAngle N M) (scheduleLen N - 1) := by
  obtain ⟨t, ht, hprob, _⟩ := exists_check_guaranteed_bound hM hMN
  exact le_trans hprob (cumSuccessProb_mono _ ht)

/-- Worst-case oracle cost when no solution exists (`M = 0`): the exhausted schedule incurs
`O_{a(N) - 1} = 2^{a(N) - 1} ∈ [(π / 2) √N, π √N)` oracle calls (`main.tex:202–204`). -/
theorem noSolution_oracle_bound {N : ℕ} (hN : 1 ≤ N) :
    Real.pi / 2 * Real.sqrt N ≤ (cumOracleCost (scheduleLen N - 1) : ℝ) ∧
      (cumOracleCost (scheduleLen N - 1) : ℝ) < Real.pi * Real.sqrt N := by
  rw [cumOracleCost_eq]
  push_cast
  exact scheduleLen_pow_bounds hN

end TelescopingAndWorstCaseBounds

section ExpectedQueryComplexity

/-- Viète's doubling-product identity:
`sin(2^l θ) = 2^l sin(θ) ∏_{m=0}^{l-1} cos(2^m θ)`. -/
theorem viete_sin_two_pow (θ : ℝ) (l : ℕ) :
    Real.sin (checkAngle θ l) =
      (2 : ℝ) ^ l * Real.sin θ * ∏ m ∈ Finset.range l, Real.cos (checkAngle θ m) := by
  induction l with
  | zero =>
    simp [checkAngle_zero]
  | succ l ih =>
    rw [checkAngle_succ, Real.sin_two_mul, ih, Finset.prod_range_succ, pow_succ']
    ring

/-- Survival-probability decay bound from Viète's identity: for `sin θ ≠ 0`,
`∏_{m=0}^{l-1} cos²(2^m θ) ≤ 1 / (4^l sin² θ)`. -/
theorem prod_cos_sq_le_inv_four_pow {θ : ℝ} (hsin : Real.sin θ ≠ 0) (l : ℕ) :
    ∏ m ∈ Finset.range l, Real.cos (checkAngle θ m) ^ 2 ≤
      1 / ((4 : ℝ) ^ l * Real.sin θ ^ 2) := by
  have hv := viete_sin_two_pow θ l
  have hsq : Real.sin (checkAngle θ l) ^ 2 =
      (4 : ℝ) ^ l * Real.sin θ ^ 2 * ∏ m ∈ Finset.range l, Real.cos (checkAngle θ m) ^ 2 := by
    have hprod_sq : (∏ m ∈ Finset.range l, Real.cos (checkAngle θ m)) ^ 2 =
        ∏ m ∈ Finset.range l, Real.cos (checkAngle θ m) ^ 2 := by
      rw [Finset.prod_pow]
    have h4 : ((2 : ℝ) ^ l) ^ 2 = (4 : ℝ) ^ l := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc Real.sin (checkAngle θ l) ^ 2
        = ((2 : ℝ) ^ l * Real.sin θ * ∏ m ∈ Finset.range l, Real.cos (checkAngle θ m)) ^ 2 := by
          rw [hv]
      _ = ((2 : ℝ) ^ l) ^ 2 * Real.sin θ ^ 2 *
            (∏ m ∈ Finset.range l, Real.cos (checkAngle θ m)) ^ 2 := by ring
      _ = (4 : ℝ) ^ l * Real.sin θ ^ 2 *
            ∏ m ∈ Finset.range l, Real.cos (checkAngle θ m) ^ 2 := by rw [h4, hprod_sq]
  have hden : 0 < (4 : ℝ) ^ l * Real.sin θ ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero hsin)
  rw [le_div_iff₀' hden]
  linarith [Real.sin_sq_le_one (checkAngle θ l)]

/-- Exact linearity-of-expectation identity for the stopping-time expected query count:
`𝔼_total(θ, j) = ∑_{l=0}^j o_l ∏_{m=0}^{l-1} cos²(2^m θ)`. -/
theorem expectedTotalQueries_eq_sum_stepOracleCost (θ : ℝ) (j : ℕ) :
    expectedTotalQueries θ j =
      ∑ l ∈ Finset.range (j + 1),
        (stepOracleCost l : ℝ) * ∏ m ∈ Finset.range l, Real.cos (checkAngle θ m) ^ 2 := by
  induction j with
  | zero =>
    simp only [expectedTotalQueries_eq_add, expectedConvergedQueries_eq_sum,
      firstSuccessProb_eq_mul, zero_add, Finset.range_one, Finset.sum_singleton,
      Finset.prod_singleton, Finset.range_zero, Finset.prod_empty, mul_one, cumOracleCost_eq,
      pow_zero, Nat.cast_one, one_mul, stepOracleCost_zero]
    linarith [Real.sin_sq_add_cos_sq (checkAngle θ 0)]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    rw [expectedTotalQueries_eq_add, expectedTotalQueries_eq_add,
      expectedConvergedQueries_eq_sum, expectedConvergedQueries_eq_sum,
      Finset.sum_range_succ, firstSuccessProb_eq_mul,
      Finset.prod_range_succ (n := j + 1), cumOracleCost_eq, cumOracleCost_eq,
      stepOracleCost_succ]
    set S := ∑ l ∈ Finset.range (j + 1), (cumOracleCost l : ℝ) * firstSuccessProb θ l
    set Q := ∏ m ∈ Finset.range (j + 1), Real.cos (checkAngle θ m) ^ 2
    have hsc := Real.sin_sq_add_cos_sq (checkAngle θ (j + 1))
    push_cast
    rw [pow_succ']
    linear_combination 2 * (2 : ℝ) ^ j * Q * hsc

/-- The paper's truncated expectation `𝔼(O_j)` (Eq. (37)) is bounded above by the full
stopping-time expectation `𝔼_total(θ, j)`. -/
theorem expectedConvergedQueries_le_expectedTotalQueries (θ : ℝ) (j : ℕ) :
    expectedConvergedQueries θ j ≤ expectedTotalQueries θ j := by
  rw [expectedTotalQueries_eq_add]
  have hnonneg :
      0 ≤ (cumOracleCost j : ℝ) * ∏ m ∈ Finset.range (j + 1), Real.cos (checkAngle θ m) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private theorem sum_half_pow_shifted (L m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (L + 1 + k) =
      (1 / 2 : ℝ) ^ L - (1 / 2 : ℝ) ^ (L + m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : L + 1 + m = (L + m) + 1 := by omega
    have h2 : L + (m + 1) = (L + m) + 1 := by omega
    rw [h1, h2, pow_succ]
    ring

/-- Unconditional analytical upper bound on expected oracle calls:
for every `θ` with `0 < sin θ` and every `j : ℕ`,
`𝔼_total(θ, j) ≤ 3 / (2 sin θ)`. -/
theorem expectedTotalQueries_le_three_halves_inv_sin {θ : ℝ} (hsin : 0 < Real.sin θ) (j : ℕ) :
    expectedTotalQueries θ j ≤ 3 / (2 * Real.sin θ) := by
  set s := Real.sin θ
  have hs1 : s ≤ 1 := Real.sin_le_one θ
  have hinv_ge1 : 1 ≤ 1 / s := (one_le_div hsin).mpr hs1
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 / s) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hinv_ge1
  set L := ⌊Real.logb 2 (1 / s)⌋₊
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hL_le : (2 : ℝ) ^ L ≤ 1 / s := by
    calc (2 : ℝ) ^ L
        = (2 : ℝ) ^ (L : ℝ) := (Real.rpow_natCast 2 L).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 (1 / s) :=
          Real.rpow_le_rpow_of_exponent_le hbase.le (Nat.floor_le hlog_nonneg)
      _ = 1 / s := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hL_gt : 1 / s < (2 : ℝ) ^ (L + 1) := by
    calc 1 / s
        = (2 : ℝ) ^ Real.logb 2 (1 / s) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ < (2 : ℝ) ^ ((L : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt hbase (Nat.lt_floor_add_one _)
      _ = (2 : ℝ) ^ (L + 1) := by rw [← Nat.cast_add_one, Real.rpow_natCast]
  set q : ℕ → ℝ := fun l ↦ ∏ m ∈ Finset.range l, Real.cos (checkAngle θ m) ^ 2
  have hq_nonneg : ∀ l, 0 ≤ q l := fun l ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hq_le1 : ∀ l, q l ≤ 1 := fun l ↦
    prod_le_one_of_unit (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ Real.cos_sq_le_one _)
  rw [expectedTotalQueries_eq_sum_stepOracleCost]
  have hsum_le : ∑ l ∈ Finset.range (j + 1), (stepOracleCost l : ℝ) * q l ≤
      (2 : ℝ) ^ L + 1 / (2 * (2 : ℝ) ^ L * s ^ 2) := by
    by_cases hjL : j ≤ L
    · have hsub : Finset.range (j + 1) ⊆ Finset.range (L + 1) :=
        Finset.range_mono (Nat.succ_le_succ hjL)
      have h1 : ∑ l ∈ Finset.range (j + 1), (stepOracleCost l : ℝ) * q l ≤
          ∑ l ∈ Finset.range (L + 1), (stepOracleCost l : ℝ) := by
        calc ∑ l ∈ Finset.range (j + 1), (stepOracleCost l : ℝ) * q l
            ≤ ∑ l ∈ Finset.range (j + 1), (stepOracleCost l : ℝ) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have := mul_le_mul_of_nonneg_left (hq_le1 l) (Nat.cast_nonneg (stepOracleCost l))
              simpa using this
          _ ≤ ∑ l ∈ Finset.range (L + 1), (stepOracleCost l : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      have h2 : ∑ l ∈ Finset.range (L + 1), (stepOracleCost l : ℝ) = (2 : ℝ) ^ L := by
        have := congrArg (Nat.cast (R := ℝ)) (cumOracleCost_eq L)
        simpa [cumOracleCost_eq_sum] using this
      have htail_nonneg : 0 ≤ 1 / (2 * (2 : ℝ) ^ L * s ^ 2) := by positivity
      linarith
    · push Not at hjL
      set m := j - L
      have hj_eq : j + 1 = (L + 1) + m := by omega
      rw [hj_eq, Finset.sum_range_add]
      have hhead : ∑ l ∈ Finset.range (L + 1), (stepOracleCost l : ℝ) * q l ≤ (2 : ℝ) ^ L := by
        calc ∑ l ∈ Finset.range (L + 1), (stepOracleCost l : ℝ) * q l
            ≤ ∑ l ∈ Finset.range (L + 1), (stepOracleCost l : ℝ) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have := mul_le_mul_of_nonneg_left (hq_le1 l) (Nat.cast_nonneg (stepOracleCost l))
              simpa using this
          _ = (2 : ℝ) ^ L := by
              have := congrArg (Nat.cast (R := ℝ)) (cumOracleCost_eq L)
              simpa [cumOracleCost_eq_sum] using this
      have htail : ∑ k ∈ Finset.range m,
          (stepOracleCost (L + 1 + k) : ℝ) * q (L + 1 + k) ≤
          1 / (2 * (2 : ℝ) ^ L * s ^ 2) := by
        have hterm : ∀ k ∈ Finset.range m,
            (stepOracleCost (L + 1 + k) : ℝ) * q (L + 1 + k) ≤
              (1 / (2 * s ^ 2)) * (1 / 2 : ℝ) ^ (L + 1 + k) := by
          intro k _
          have hstep : (stepOracleCost (L + 1 + k) : ℝ) = (2 : ℝ) ^ (L + k) := by
            have hrew : L + 1 + k = (L + k) + 1 := by omega
            rw [hrew, stepOracleCost_succ]
            push_cast
            rfl
          have hq := prod_cos_sq_le_inv_four_pow hsin.ne' (L + 1 + k)
          have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ (2 : ℝ) ^ (L + k) by positivity)
          rw [hstep]
          have hrew2 : (2 : ℝ) ^ (L + k) * (1 / ((4 : ℝ) ^ (L + 1 + k) * s ^ 2)) =
              (1 / (2 * s ^ 2)) * (1 / 2 : ℝ) ^ (L + 1 + k) := by
            have h4 : (4 : ℝ) ^ (L + 1 + k) = (2 : ℝ) ^ (L + 1 + k) * (2 : ℝ) ^ (L + 1 + k) := by
              rw [← mul_pow]
              norm_num
            have h2a : (2 : ℝ) ^ (L + 1 + k) = 2 * (2 : ℝ) ^ (L + k) := by
              rw [show L + 1 + k = (L + k) + 1 by omega, pow_succ']
            rw [h4, h2a, one_div_pow]
            field_simp
            rw [h2a]
            ring
          linarith
        calc ∑ k ∈ Finset.range m, (stepOracleCost (L + 1 + k) : ℝ) * q (L + 1 + k)
            ≤ ∑ k ∈ Finset.range m, (1 / (2 * s ^ 2)) * (1 / 2 : ℝ) ^ (L + 1 + k) :=
              Finset.sum_le_sum hterm
          _ = (1 / (2 * s ^ 2)) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (L + 1 + k) := by
              rw [Finset.mul_sum]
          _ = (1 / (2 * s ^ 2)) * ((1 / 2 : ℝ) ^ L - (1 / 2 : ℝ) ^ (L + m)) := by
              rw [sum_half_pow_shifted]
          _ ≤ (1 / (2 * s ^ 2)) * (1 / 2 : ℝ) ^ L := by
              have hsub_le : (1 / 2 : ℝ) ^ L - (1 / 2 : ℝ) ^ (L + m) ≤ (1 / 2 : ℝ) ^ L := by
                linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L + m) by positivity]
              exact mul_le_mul_of_nonneg_left hsub_le (by positivity)
          _ = 1 / (2 * (2 : ℝ) ^ L * s ^ 2) := by
              rw [one_div_pow]
              field_simp
      linarith
  set u := (2 : ℝ) ^ L * s
  have hu_pos : 0 < u := by positivity
  have hu_le1 : u ≤ 1 := (le_div_iff₀ hsin).mp hL_le
  have hu_gt_half : 1 / 2 < u := by
    rw [pow_succ'] at hL_gt
    have := (div_lt_iff₀ hsin).mp hL_gt
    linarith
  have hquad : u + 1 / (2 * u) ≤ 3 / 2 := by
    have hneg : (2 * u - 1) * (u - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2u : 0 < 2 * u := by positivity
    rw [← sub_nonneg]
    have hrew : (3 : ℝ) / 2 - (u + 1 / (2 * u)) = -((2 * u - 1) * (u - 1)) / (2 * u) := by
      field_simp
      ring
    rw [hrew]
    exact div_nonneg (by linarith) h2u.le
  have hrew_bound : (2 : ℝ) ^ L + 1 / (2 * (2 : ℝ) ^ L * s ^ 2) = (u + 1 / (2 * u)) / s := by
    simp only [u]
    field_simp
  have hfinal : (u + 1 / (2 * u)) / s ≤ 3 / (2 * s) := by
    rw [show (3 : ℝ) / (2 * s) = (3 / 2) / s by ring]
    exact div_le_div_of_nonneg_right hquad hsin.le
  linarith

/-- Unconditional `O(√(N / M))` expected query complexity bound (Eqs. (37), (39)):
for every `1 ≤ M ≤ N` and every schedule cutoff `j : ℕ`, both the truncated convergence
expectation `𝔼(O_j)` and the exact stopping-time expectation `𝔼_total(θ, j)` are at most
`(3 / 2) √(N / M)`. -/
theorem expectedQueries_le_three_halves_sqrt {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (j : ℕ) :
    expectedConvergedQueries (fpSearchAngle N M) j ≤ 3 / 2 * Real.sqrt ((N : ℝ) / M) ∧
      expectedTotalQueries (fpSearchAngle N M) j ≤ 3 / 2 * Real.sqrt ((N : ℝ) / M) := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M) hMN)
  have hsin : Real.sin (fpSearchAngle N M) = Real.sqrt ((M : ℝ) / N) := sin_searchAngle hMN
  have hsin_pos : 0 < Real.sin (fpSearchAngle N M) := by
    rw [hsin]
    exact Real.sqrt_pos.mpr (div_pos hM' hN')
  have htot := expectedTotalQueries_le_three_halves_inv_sin hsin_pos j
  have hrew : 3 / (2 * Real.sin (fpSearchAngle N M)) = 3 / 2 * Real.sqrt ((N : ℝ) / M) := by
    rw [hsin]
    have hinv : (Real.sqrt ((M : ℝ) / N))⁻¹ = Real.sqrt ((N : ℝ) / M) := by
      rw [← Real.sqrt_inv, inv_div]
    rw [show (3 : ℝ) / (2 * Real.sqrt ((M : ℝ) / N)) =
      3 / 2 * (Real.sqrt ((M : ℝ) / N))⁻¹ by ring, hinv]
  rw [hrew] at htot
  exact ⟨le_trans (expectedConvergedQueries_le_expectedTotalQueries _ j) htot, htot⟩

end ExpectedQueryComplexity

end Papers.arxiv_2608_29839
