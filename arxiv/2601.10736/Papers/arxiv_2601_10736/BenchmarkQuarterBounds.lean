module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_10736.BridgeWindows

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Benchmark Discriminant, Expanded Formula, and Quarter-`π` Bounds

Core benchmark definitions and quarter-`π` discriminant enclosure lemmas along the paper's
benchmark parameter set `y₀ = 1`, `ε = 8 / 100`, `z₀ = 1 / 4` (Section 3, "Results",
lines 429 and 532--595) of Johannes Hagel,
*Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion* (`arXiv:2601.10736v1`).

## Main declarations

- **Benchmark discriminant and box-plot indicator**:
  `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc`,
  `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_def`,
  `Papers.arxiv_2601_10736.Dynamics.benchmarkIndicator`,
  `Papers.arxiv_2601_10736.Dynamics.benchmarkIndicator_def`,
  `Papers.arxiv_2601_10736.Dynamics.benchmark_K_eq`,
  `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_formula`.
- **Signed cubic-discriminant enclosures and quarter-`π` bounds**:
  `Papers.arxiv_2601_10736.Dynamics.discrLoNegC`,
  `Papers.arxiv_2601_10736.Dynamics.discrHiNegC`,
  `Papers.arxiv_2601_10736.Dynamics.discr_bounds_of_c_neg`,
  `Papers.arxiv_2601_10736.Dynamics.discrLoPosC`,
  `Papers.arxiv_2601_10736.Dynamics.discrHiPosC`,
  `Papers.arxiv_2601_10736.Dynamics.discr_bounds_of_c_pos`,
  `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_pos_of_three_quarter_pi`,
  `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_pos_at_zero`,
  `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_pos_at_pi_div_two`,
  `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_even_quarter_bounds`,
  `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_odd_quarter_bounds`.

## Source correspondence

From `paper4.tex` (`arXiv:2601.10736v1`, Section 3):
- Benchmark parameter evaluation `y₀ = 1`, `ε = 0.08`, `z₀ = 0.25` (`Section 3`, lines 429 and
  532--595): `benchmarkDisc`, `benchmarkIndicator`, `benchmark_K_eq`, `benchmarkDisc_formula`.
- Early-time and quarter-`π` discriminant enclosures supporting the onset and period-halving
  evaluations (`Section 3`, lines 534--588; Figures 3--6): `benchmarkDisc_pos_at_zero`,
  `benchmarkDisc_pos_at_pi_div_two`, `benchmarkDisc_pos_of_three_quarter_pi`,
  `benchmarkDisc_even_quarter_bounds`, `benchmarkDisc_odd_quarter_bounds`.
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

open scoped ContDiff

/-- Scalar cubic discriminant along the paper's benchmark parameter set `y₀ = 1`, `ε = 8 / 100`,
and `z₀ = 1 / 4` (`paper4.tex`, Section 3, line 429 and lines 532--595). -/
@[expose] noncomputable def benchmarkDisc (t : ℝ) : ℝ :=
  bridgeDiscriminant (8 / 100) (yExpPert 1 (8 / 100))
    (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) t

/-- Definitional unfolding of `benchmarkDisc`. -/
theorem benchmarkDisc_def (t : ℝ) : benchmarkDisc t = bridgeDiscriminant (8 / 100)
    (yExpPert 1 (8 / 100)) (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) t := rfl

/-- Box-plot bridge indicator along the paper's benchmark parameter set `y₀ = 1`, `ε = 8 / 100`,
and `z₀ = 1 / 4` (`paper4.tex`, Figure 6, lines 582--588). -/
@[expose] noncomputable def benchmarkIndicator (t : ℝ) : ℝ :=
  bridgeIndicator (8 / 100) (yExpPert 1 (8 / 100))
    (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) t

/-- Definitional unfolding of `benchmarkIndicator`. -/
theorem benchmarkIndicator_def (t : ℝ) : benchmarkIndicator t = bridgeIndicator (8 / 100)
    (yExpPert 1 (8 / 100)) (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) t := rfl

/-- Exact rational value `7 / 96` of the initial level constant along the benchmark parameter
set `y₀ = 1`, `ε = 8 / 100`, `z₀ = 1 / 4`. -/
theorem benchmark_K_eq :
    initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4) = 7 / 96 := by
  rw [initialLevelK_yExpPert zero_lt_one]
  norm_num

/-- Expanded polynomial discriminant formula for `benchmarkDisc t` in terms of `u = pertExponent 1
(8 / 100)` and its first two time derivatives. -/
theorem benchmarkDisc_formula (t : ℝ) :
    let u := pertExponent 1 (8 / 100)
    let e := Real.exp (-u t / 2)
    let du := deriv u t
    let d2u := deriv^[2] u t
    let B := du ^ 2 + 2 * d2u + 4
    let C := -(8 / 100 : ℝ) * (du * Real.cos t + 2 * Real.sin t)
    let a := -(8 / 3 : ℝ) * e
    let b := -Real.exp (2 * u t) * B
    let c := Real.exp (u t) * C
    let d := (1 / 625 : ℝ) * (Real.cos t) ^ 2 + (7 / 24 : ℝ) * Real.exp (u t)
    benchmarkDisc t =
      18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
        4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 := by
  intro u e du d2u B C a b c d
  have hy_exp : yExpPert 1 (8 / 100) = fun s ↦ (1 : ℝ) * Real.exp (u s) :=
    funext fun s ↦ yExpPert_def 1 (8 / 100) s
  have hu2 : ContDiff ℝ 2 u := (contDiff_pertExponent 1 (8 / 100)).of_le le_top
  have ha_eq : (momentumDiscCubic (8 / 100) (yExpPert 1 (8 / 100)) (7 / 96) t).a = a := by
    rw [momentumDiscCubic_a_of_exp hy_exp zero_lt_one (7 / 96) t, Real.one_rpow, mul_one]
  have hb_eq : (momentumDiscCubic (8 / 100) (yExpPert 1 (8 / 100)) (7 / 96) t).b = b := by
    rw [momentumDiscCubic_b_of_exp hy_exp hu2 (7 / 96) t, yExpPert_def, one_mul]
    have hexp2 : Real.exp (2 * pertExponent 1 (8 / 100) t) =
        (Real.exp (pertExponent 1 (8 / 100) t)) ^ 2 := by
      rw [sq, ← Real.exp_add, two_mul]
    dsimp only [b, B, du, d2u, u]
    rw [hexp2]
  have hc_eq : (momentumDiscCubic (8 / 100) (yExpPert 1 (8 / 100)) (7 / 96) t).c = c := by
    rw [momentumDiscCubic_c_of_exp hy_exp hu2 (7 / 96) t, yExpPert_def, one_mul]
    dsimp only [c, C, du]; ring
  have hd_eq : (momentumDiscCubic (8 / 100) (yExpPert 1 (8 / 100)) (7 / 96) t).d = d := by
    rw [momentumDiscCubic_d_eq, yExpPert_def, one_mul]
    dsimp only [d]; ring
  rw [benchmarkDisc, benchmark_K_eq, bridgeDiscriminant_eq_remark_formula,
    ha_eq, hb_eq, hc_eq, hd_eq]

private lemma sqrt_two_bounds :
    (141421 / 100000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (141422 / 100000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma pi_bounds_d4 :
    (31415 / 10000 : ℝ) < Real.pi ∧ Real.pi < (31416 / 10000 : ℝ) :=
  ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩

private lemma exp_bounds_of_u_bounds {u u_lo u_hi : ℝ}
    (hlo : u_lo ≤ u) (hhi : u ≤ u_hi) (hmin : -(1 / 2 : ℝ) ≤ u_lo) (hmax : u_hi ≤ 1 / 2) :
    let y_lo := -u_hi / 2
    let y_hi := -u_lo / 2
    (1 + y_lo + y_lo ^ 2 / 2 + y_lo ^ 3 / 6 + y_lo ^ 4 / 24 - 1 / 100000) ≤
        Real.exp (-u / 2) ∧
      Real.exp (-u / 2) ≤
        (1 + y_hi + y_hi ^ 2 / 2 + y_hi ^ 3 / 6 + y_hi ^ 4 / 24 + 1 / 100000) := by
  intro y_lo y_hi
  have htaylor : ∀ y : ℝ, |y| ≤ 1 / 4 →
      |Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24)| ≤ 1 / 100000 := by
    intro y hy
    have hy1 : |y| ≤ 1 := hy.trans (by norm_num)
    have hb := Real.exp_bound hy1 (n := 5) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at hb
    have hpow5 : |y| ^ 5 * ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) ≤ 1 / 100000 := by
      have h5 : |y| ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (abs_nonneg y) hy 5
      have hfac : (Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5) = 1 / 100 := by
        simp [Nat.factorial]; norm_num
      rw [hfac]; linarith
    exact hb.trans hpow5
  have hy_lo_abs : |y_lo| ≤ 1 / 4 := by
    rw [abs_le]; dsimp only [y_lo]; constructor <;> linarith
  have hy_hi_abs : |y_hi| ≤ 1 / 4 := by
    rw [abs_le]; dsimp only [y_hi]; constructor <;> linarith
  have h1 := (abs_le.mp (htaylor y_lo hy_lo_abs)).1
  have h2 := (abs_le.mp (htaylor y_hi hy_hi_abs)).2
  have hm1 : Real.exp y_lo ≤ Real.exp (-u / 2) :=
    Real.exp_le_exp.mpr (by dsimp only [y_lo]; linarith)
  have hm2 : Real.exp (-u / 2) ≤ Real.exp y_hi :=
    Real.exp_le_exp.mpr (by dsimp only [y_hi]; linarith)
  exact ⟨by linarith, by linarith⟩

private lemma exp_bounds_from_u {x x_lo x_hi : ℝ}
    (hlo : x_lo ≤ x) (hhi : x ≤ x_hi) (hmin : -(1 / 2 : ℝ) ≤ x_lo) (hmax : x_hi ≤ 1 / 2) :
    let t_lo := x_lo / 2
    let t_hi := x_hi / 2
    (1 + t_lo + t_lo ^ 2 / 2 + t_lo ^ 3 / 6 + t_lo ^ 4 / 24 - 1 / 100000) ≤
        Real.exp (x / 2) ∧
      Real.exp (x / 2) ≤
        (1 + t_hi + t_hi ^ 2 / 2 + t_hi ^ 3 / 6 + t_hi ^ 4 / 24 + 1 / 100000) := by
  have h := exp_bounds_of_u_bounds (u := -x) (u_lo := -x_hi) (u_hi := -x_lo)
    (by linarith) (by linarith) (by linarith) (by linarith)
  simpa [neg_div, neg_neg] using h

private lemma trig_even_quarter_pi (m : ℕ) :
    let t : ℝ := (2 * (m : ℝ) + 1 / 4) * Real.pi
    Real.sin t = Real.sqrt 2 / 2 ∧
      Real.cos t = Real.sqrt 2 / 2 ∧
      Real.sin (2 * t) = 1 ∧
      Real.cos (2 * t) = 0 ∧
      Real.sin (3 * t) = Real.sqrt 2 / 2 ∧
      Real.cos (3 * t) = -(Real.sqrt 2 / 2) ∧
      Real.sin (4 * t) = 0 ∧
      Real.cos (4 * t) = -1 := by
  intro t
  have h1 : t = Real.pi / 4 + m * (2 * Real.pi) := by dsimp only [t]; ring
  have h2 : 2 * t = Real.pi / 2 + (2 * m : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  have h3 : 3 * t = (Real.pi - Real.pi / 4) + (3 * m : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  have h4 : 4 * t = Real.pi + (4 * m : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_four]
  · rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_four]
  · rw [h2, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · rw [h2, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  · rw [h3, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub, Real.sin_pi_div_four]
  · rw [h3, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_four]
  · rw [h4, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  · rw [h4, Real.cos_add_nat_mul_two_pi, Real.cos_pi]

private lemma trig_odd_quarter_pi (m : ℕ) :
    let t : ℝ := (2 * (m : ℝ) + 1 + 1 / 4) * Real.pi
    Real.sin t = -(Real.sqrt 2 / 2) ∧
      Real.cos t = -(Real.sqrt 2 / 2) ∧
      Real.sin (2 * t) = 1 ∧
      Real.cos (2 * t) = 0 ∧
      Real.sin (3 * t) = -(Real.sqrt 2 / 2) ∧
      Real.cos (3 * t) = Real.sqrt 2 / 2 ∧
      Real.sin (4 * t) = 0 ∧
      Real.cos (4 * t) = -1 := by
  intro t
  have h1 : t = (Real.pi / 4 + Real.pi) + m * (2 * Real.pi) := by dsimp only [t]; ring
  have h2 : 2 * t = Real.pi / 2 + (2 * m + 1 : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  have h3 : 3 * t = (Real.pi - Real.pi / 4 + Real.pi) + (3 * m + 1 : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  have h4 : 4 * t = Real.pi + (4 * m + 2 : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_four]
  · rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_four]
  · rw [h2, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · rw [h2, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  · rw [h3, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_sub, Real.sin_pi_div_four]
  · rw [h3, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_sub, Real.cos_pi_div_four,
      neg_neg]
  · rw [h4, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  · rw [h4, Real.cos_add_nat_mul_two_pi, Real.cos_pi]

private lemma trig_three_quarter_pi (k : ℕ) :
    let t : ℝ := ((k : ℝ) + 3 / 4) * Real.pi
    Real.sin (2 * t) = -1 ∧
      Real.cos (2 * t) = 0 ∧
      Real.sin (4 * t) = 0 ∧
      Real.cos (4 * t) = -1 := by
  intro t
  have h2 : 2 * t = -Real.pi / 2 + (k + 1 : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  have h4 : 4 * t = Real.pi + (2 * k + 1 : ℕ) * (2 * Real.pi) := by
    dsimp only [t]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2, Real.sin_add_nat_mul_two_pi]; simp [neg_div]
  · rw [h2, Real.cos_add_nat_mul_two_pi]; simp [neg_div]
  · rw [h4, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  · rw [h4, Real.cos_add_nat_mul_two_pi, Real.cos_pi]

private lemma discr_pos_three_quarter_branch
    {e y B C cs e_lo e_hi y_lo y_hi a_max b_min b_max c_max d_lo d_hi m1 m2 m3 m4 : ℝ}
    (he_gt : e_lo < e) (he_lt : e < e_hi) (he_lo_nn : 0 ≤ e_lo)
    (hy_pos : 0 < y) (hy_gt : y_lo < y) (hy_lt : y < y_hi) (hy_lo_nn : 0 ≤ y_lo)
    (hB_gt : (688 / 100 : ℝ) ≤ B) (hB_lt : B < (733 / 100 : ℝ))
    (hC_lo : -(17 / 100 : ℝ) ≤ C) (hC_hi : C ≤ (17 / 100 : ℝ))
    (hcos2_nn : 0 ≤ cs) (hcos2_le : cs ≤ 1)
    (ha_chk : (8 / 3 : ℝ) * e_hi ≤ a_max)
    (hb_lo_chk : y_hi ^ 2 * (733 / 100 : ℝ) ≤ b_max)
    (hb_hi_chk : b_min ≤ y_lo ^ 2 * (688 / 100 : ℝ))
    (hb_min_pos : 0 < b_min)
    (hc_chk : y_hi * (17 / 100 : ℝ) ≤ c_max) (hc_max_nn : 0 ≤ c_max)
    (hd_lo_chk : d_lo ≤ (7 / 24 : ℝ) * y_lo) (hd_lo_pos : 0 < d_lo)
    (hd_hi_chk : (1 / 625 : ℝ) + (7 / 24 : ℝ) * y_hi ≤ d_hi)
    (hm1 : m1 ≤ -(c_max * (18 * (a_max * b_max) * d_hi)))
    (hm2 : m2 < 4 * b_min ^ 3 * d_lo)
    (hm3 : m3 ≤ -(4 * a_max * c_max ^ 3))
    (hm4 : m4 ≤ -(27 * (a_max ^ 2 * d_hi ^ 2)))
    (hsum : 0 < m1 + m2 + m3 + m4) :
    let a : ℝ := -(8 / 3 : ℝ) * e
    let b : ℝ := -y ^ 2 * B
    let c : ℝ := y * C
    let d : ℝ := (1 / 625 : ℝ) * cs + (7 / 24 : ℝ) * y
    0 < 18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
      4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 := by
  intro a b c d
  have ha_pos : 0 < -a := by dsimp only [a]; linarith
  have ha_le : -a ≤ a_max := by dsimp only [a]; linarith
  have hb_pos : 0 < -b := by
    dsimp only [b]
    have hsq : y_lo ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hy_lo_nn hy_gt.le 2
    have hm := mul_le_mul hsq hB_gt (by norm_num) (sq_nonneg y)
    linarith
  have hb_ge : b_min ≤ -b := by
    dsimp only [b]
    have hsq : y_lo ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hy_lo_nn hy_gt.le 2
    have hm := mul_le_mul hsq hB_gt (by norm_num) (sq_nonneg y)
    linarith
  have hb_le : -b ≤ b_max := by
    dsimp only [b]
    have hsq : y ^ 2 ≤ y_hi ^ 2 := pow_le_pow_left₀ hy_pos.le hy_lt.le 2
    have hm := mul_le_mul hsq hB_lt.le (by linarith) (sq_nonneg y_hi)
    linarith
  have hc_lo : -c_max ≤ c := by
    dsimp only [c]
    have hm1 := mul_le_mul_of_nonneg_left hC_lo hy_pos.le
    have hm2 := mul_le_mul_of_nonpos_right hy_lt.le (by norm_num : -(17 / 100 : ℝ) ≤ 0)
    linarith
  have hc_hi : c ≤ c_max := by
    dsimp only [c]
    have hm1 := mul_le_mul_of_nonneg_left hC_hi hy_pos.le
    have hm2 := mul_le_mul_of_nonneg_right hy_lt.le (by norm_num : (0 : ℝ) ≤ 17 / 100)
    linarith
  have hd_gt : d_lo < d := by dsimp only [d]; linarith
  have hd_lt : d < d_hi := by dsimp only [d]; linarith
  have h1 : m1 ≤ 18 * a * b * c * d := by
    have hab_nn : 0 ≤ (-a) * (-b) := mul_nonneg ha_pos.le hb_pos.le
    have hab : (-a) * (-b) ≤ a_max * b_max := mul_le_mul ha_le hb_le hb_pos.le (by linarith)
    have hab_max_nn : 0 ≤ a_max * b_max := le_trans hab_nn hab
    have habd : 18 * ((-a) * (-b)) * d ≤ 18 * (a_max * b_max) * d_hi :=
      mul_le_mul (by linarith) hd_lt.le (by linarith) (by linarith [hab_max_nn])
    have hmul1 : (-c_max) * (18 * ((-a) * (-b)) * d) ≤ c * (18 * ((-a) * (-b)) * d) :=
      mul_le_mul_of_nonneg_right hc_lo (mul_nonneg (by linarith [hab_nn]) (by linarith))
    have hmul2 : (-c_max) * (18 * (a_max * b_max) * d_hi) ≤
        (-c_max) * (18 * ((-a) * (-b)) * d) :=
      mul_le_mul_of_nonpos_left habd (by linarith)
    have hassoc : c * (18 * ((-a) * (-b)) * d) = 18 * a * b * c * d := by ring
    linarith
  have h2 : m2 < -4 * b ^ 3 * d := by
    have hb3 : b_min ^ 3 ≤ (-b) ^ 3 := pow_le_pow_left₀ hb_min_pos.le hb_ge 3
    have hm := mul_le_mul hb3 hd_gt.le hd_lo_pos.le (pow_nonneg hb_pos.le 3)
    have hassoc : 4 * (-b) ^ 3 * d = -4 * b ^ 3 * d := by ring
    linarith
  have h3 : m3 ≤ -4 * a * c ^ 3 := by
    have hc3_lo : (-c_max) ^ 3 ≤ c ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hc_lo
    have h1m : (4 * (-a)) * ((-c_max) ^ 3) ≤ (4 * (-a)) * c ^ 3 :=
      mul_le_mul_of_nonneg_left hc3_lo (by linarith)
    have h2m : (4 * a_max) * ((-c_max) ^ 3) ≤ (4 * (-a)) * ((-c_max) ^ 3) := by
      have hnc3 : (-c_max) ^ 3 ≤ 0 := by
        have := pow_nonneg hc_max_nn 3
        linarith [show (-c_max) ^ 3 = -(c_max ^ 3) by ring]
      exact mul_le_mul_of_nonpos_right (by linarith) hnc3
    have hassoc1 : (4 * (-a)) * c ^ 3 = -4 * a * c ^ 3 := by ring
    have hassoc2 : (4 * a_max) * ((-c_max) ^ 3) = -(4 * a_max * c_max ^ 3) := by ring
    linarith
  have h4 : m4 ≤ -27 * a ^ 2 * d ^ 2 := by
    have ha2 : (-a) ^ 2 ≤ a_max ^ 2 := pow_le_pow_left₀ ha_pos.le ha_le 2
    have hd2 : d ^ 2 ≤ d_hi ^ 2 := pow_le_pow_left₀ (by linarith) hd_lt.le 2
    have hm := mul_le_mul ha2 hd2 (sq_nonneg d) (sq_nonneg a_max)
    have hassoc : -27 * a ^ 2 * d ^ 2 = -27 * ((-a) ^ 2 * d ^ 2) := by ring
    linarith
  nlinarith only [h1, h2, h3, h4, hsum, sq_nonneg b, sq_nonneg c]

/-- Strict positivity of `benchmarkDisc` at all three-quarter-`π` points `(k + 3/4)π`
for `366 ≤ k ≤ 372`. -/
theorem benchmarkDisc_pos_of_three_quarter_pi (k : ℕ) (hk1 : (366 : ℝ) ≤ k)
    (hk2 : (k : ℝ) ≤ 372) :
    0 < benchmarkDisc (((k : ℝ) + 3 / 4) * Real.pi) := by
  set t : ℝ := ((k : ℝ) + 3 / 4) * Real.pi
  obtain ⟨hsin2, hcos2, hsin4, hcos4⟩ := trig_three_quarter_pi k
  change Real.sin (2 * t) = -1 at hsin2; change Real.cos (2 * t) = 0 at hcos2
  change Real.sin (4 * t) = 0 at hsin4; change Real.cos (4 * t) = -1 at hcos4
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4
  have ht_gt : (1152 : ℝ) < t := by dsimp only [t]; nlinarith only [hk1, hpi_gt]
  have ht_lt : t < (1172 : ℝ) := by dsimp only [t]; nlinarith only [hk2, hpi_lt]
  have hsin_sq : Real.sin t ^ 2 = 1 / 2 := by
    have h := Real.cos_two_mul t; linarith only [h, hcos2, Real.sin_sq_add_cos_sq t]
  have hs1 : -(71 / 100 : ℝ) ≤ Real.sin t := by nlinarith only [hsin_sq]
  have hs1' : Real.sin t ≤ 71 / 100 := by nlinarith only [hsin_sq]
  have hc1 := Real.neg_one_le_cos t; have hc1' := Real.cos_le_one t
  have hs3 := Real.neg_one_le_sin (3 * t); have hs3' := Real.sin_le_one (3 * t)
  have hc3 := Real.neg_one_le_cos (3 * t); have hc3' := Real.cos_le_one (3 * t)
  let u := pertExponent 1 (8 / 100)
  have hu_eq : u t = (8 / 100 : ℝ) * ((1 / 3 : ℝ) * Real.sin t + 1 / 6) +
      (8 / 100) ^ 2 * (-(7 / 288 : ℝ) - (1 / 24 : ℝ) * Real.cos t -
        (1 / 72 : ℝ) * Real.cos (3 * t) - (5 / 96 : ℝ) * t) := by
    dsimp only [u]; rw [pertExponent_def, rho1_one, rho2_one, rho1Core_def, rho2Core_def,
      hsin2, hcos2, hcos4]; ring
  have hdu_eq : deriv u t = (8 / 100 : ℝ) * ((1 / 3 : ℝ) * Real.cos t) +
      (8 / 100) ^ 2 * ((1 / 24 : ℝ) * Real.sin t + 23 / 288 +
        (1 / 24 : ℝ) * Real.sin (3 * t)) := by
    dsimp only [u]; rw [deriv_pertExponent, deriv_rho1, deriv_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv_rho1Core, deriv_rho2Core, hsin2, hsin4, hcos2]; ring
  have hd2u_eq : deriv^[2] u t = (8 / 100 : ℝ) * (-(1 / 3 : ℝ) * Real.sin t - 2 / 3) +
      (8 / 100) ^ 2 * ((1 / 24 : ℝ) * Real.cos t + 1 / 9 +
        (1 / 8 : ℝ) * Real.cos (3 * t) + (5 / 24 : ℝ) * t) := by
    dsimp only [u]; rw [deriv2_pertExponent, deriv2_rho1, deriv2_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv2_rho1Core, deriv2_rho2Core, hsin2, hcos2, hcos4]; ring
  have hu_lo : -(40 / 100 : ℝ) ≤ u t := by rw [hu_eq]; linarith
  have hu_hi : u t ≤ -(35 / 100 : ℝ) := by rw [hu_eq]; linarith
  have hdu_lo : -(1 / 25 : ℝ) ≤ deriv u t := by rw [hdu_eq]; linarith
  have hdu_hi : deriv u t ≤ 1 / 25 := by rw [hdu_eq]; linarith
  have hd2u_lo : (144 / 100 : ℝ) ≤ deriv^[2] u t := by rw [hd2u_eq]; linarith
  have hd2u_hi : deriv^[2] u t ≤ (166 / 100 : ℝ) := by rw [hd2u_eq]; linarith
  have hy_eq : Real.exp (u t) = (Real.exp (u t / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hy2_eq : Real.exp (2 * u t) = (Real.exp (u t)) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  have hB_gt : (688 / 100 : ℝ) ≤ (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4 := by
    linarith only [hd2u_lo, sq_nonneg (deriv u t)]
  have hB_lt : (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4 < (733 / 100 : ℝ) := by
    nlinarith only [hdu_lo, hdu_hi, hd2u_hi]
  have hC_lo : -(17 / 100 : ℝ) ≤ -(8 / 100) * (deriv u t * Real.cos t + 2 * Real.sin t) := by
    nlinarith only [hdu_lo, hdu_hi, hc1, hc1', hs1, hs1']
  have hC_hi : -(8 / 100) * (deriv u t * Real.cos t + 2 * Real.sin t) ≤ (17 / 100 : ℝ) := by
    nlinarith only [hdu_lo, hdu_hi, hc1, hc1', hs1, hs1']
  have hcos2_nn : 0 ≤ (Real.cos t) ^ 2 := sq_nonneg _
  have hcos2_le : (Real.cos t) ^ 2 ≤ 1 := by nlinarith only [hc1, hc1']
  have hform := benchmarkDisc_formula t
  dsimp only at hform
  rw [hform, hy2_eq]
  obtain ⟨he_lo, he_hi⟩ := exp_bounds_of_u_bounds hu_lo hu_hi (by norm_num) (by norm_num)
  obtain ⟨hyh_lo, hyh_hi⟩ := exp_bounds_from_u hu_lo hu_hi (by norm_num) (by norm_num)
  have he_gt : (1191 / 1000 : ℝ) < Real.exp (-u t / 2) := by linarith
  have he_lt : Real.exp (-u t / 2) < (1222 / 1000 : ℝ) := by linarith
  have hy_gt : (670 / 1000 : ℝ) < Real.exp (u t) := by rw [hy_eq]; nlinarith only [hyh_lo]
  have hy_lt : Real.exp (u t) < (705 / 1000 : ℝ) := by
    have hp : 0 ≤ Real.exp (u t / 2) := (Real.exp_pos _).le
    rw [hy_eq]; nlinarith only [hyh_hi, hp]
  exact discr_pos_three_quarter_branch
    (e_lo := 1191 / 1000) (e_hi := 1222 / 1000) (y_lo := 670 / 1000) (y_hi := 705 / 1000)
    (a_max := 326 / 100) (b_min := 308 / 100) (b_max := 365 / 100) (c_max := 12 / 100)
    (d_lo := 195 / 1000) (d_hi := 208 / 1000)
    (m1 := -(535 / 100)) (m2 := 227 / 10) (m3 := -(3 / 100)) (m4 := -(1242 / 100))
    he_gt he_lt (by norm_num) (Real.exp_pos _) hy_gt hy_lt (by norm_num)
    hB_gt hB_lt hC_lo hC_hi hcos2_nn hcos2_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Lower bound for the cubic discriminant polynomial when `a, b, c < 0 < d`. -/
@[expose] def discrLoNegC (a_min b_min b_max c_min d_min d_max : ℝ) : ℝ :=
  18 * a_min * b_min * c_min * d_max - 4 * b_max ^ 3 * d_min -
    4 * a_min * c_min ^ 3 - 27 * a_min ^ 2 * d_max ^ 2

/-- Upper bound for the cubic discriminant polynomial when `a, b, c < 0 < d`. -/
@[expose] def discrHiNegC (a_max b_min b_max c_min c_max d_min d_max : ℝ) : ℝ :=
  18 * a_max * b_max * c_max * d_min - 4 * b_min ^ 3 * d_max + b_min ^ 2 * c_min ^ 2 -
    4 * a_max * c_max ^ 3 - 27 * a_max ^ 2 * d_min ^ 2

/-- Interval enclosure of the cubic discriminant polynomial under `a, b, c < 0 < d`. -/
theorem discr_bounds_of_c_neg
    {a a_min a_max b b_min b_max c c_min c_max d d_min d_max : ℝ}
    (ha_lo : a_min ≤ a) (ha_hi : a ≤ a_max) (ha_neg : a_max < 0)
    (hb_lo : b_min ≤ b) (hb_hi : b ≤ b_max) (hb_neg : b_max < 0)
    (hc_lo : c_min ≤ c) (hc_hi : c ≤ c_max) (hc_neg : c_max < 0)
    (hd_lo : d_min ≤ d) (hd_hi : d ≤ d_max) (hd_pos : 0 < d_min) :
    discrLoNegC a_min b_min b_max c_min d_min d_max ≤
      18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
        4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 ∧
      18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
        4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 ≤
      discrHiNegC a_max b_min b_max c_min c_max d_min d_max := by
  have ha_min_neg : a_min < 0 := by linarith
  have hb_min_neg : b_min < 0 := by linarith
  have hc_min_neg : c_min < 0 := by linarith
  have hd_max_pos : 0 < d_max := by linarith
  have hab_nn : 0 ≤ (-a) * (-b) := mul_nonneg (by linarith) (by linarith)
  have hab_min_nn : 0 ≤ (-a_min) * (-b_min) := mul_nonneg (by linarith) (by linarith)
  have hab_max_nn : 0 ≤ (-a_max) * (-b_max) := mul_nonneg (by linarith) (by linarith)
  have hab_lo : (-a_max) * (-b_max) ≤ (-a) * (-b) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hab_hi : (-a) * (-b) ≤ (-a_min) * (-b_min) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h1_lo : 18 * a_min * b_min * c_min * d_max ≤ 18 * a * b * c * d := by
    have h1a : 18 * ((-a) * (-b)) * (-c) ≤ 18 * ((-a_min) * (-b_min)) * (-c_min) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h1b : 18 * ((-a) * (-b)) * (-c) * d ≤ 18 * ((-a_min) * (-b_min)) * (-c_min) * d_max :=
      mul_le_mul h1a hd_hi (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith [show 18 * ((-a) * (-b)) * (-c) * d = -(18 * a * b * c * d) by ring,
      show 18 * ((-a_min) * (-b_min)) * (-c_min) * d_max =
        -(18 * a_min * b_min * c_min * d_max) by ring]
  have h1_hi : 18 * a * b * c * d ≤ 18 * a_max * b_max * c_max * d_min := by
    have h1a : 18 * ((-a_max) * (-b_max)) * (-c_max) ≤ 18 * ((-a) * (-b)) * (-c) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h1b : 18 * ((-a_max) * (-b_max)) * (-c_max) * d_min ≤ 18 * ((-a) * (-b)) * (-c) * d :=
      mul_le_mul h1a hd_lo hd_pos.le (mul_nonneg (by linarith) (by linarith))
    linarith [show 18 * ((-a) * (-b)) * (-c) * d = -(18 * a * b * c * d) by ring,
      show 18 * ((-a_max) * (-b_max)) * (-c_max) * d_min =
        -(18 * a_max * b_max * c_max * d_min) by ring]
  have hb3_lo : -4 * b_max ^ 3 * d_min ≤ -4 * b ^ 3 * d := by
    have nb3 : (-b_max) ^ 3 ≤ (-b) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hnb3 : 0 ≤ (-b) ^ 3 := pow_nonneg (by linarith) 3
    have hm : 4 * (-b_max) ^ 3 * d_min ≤ 4 * (-b) ^ 3 * d :=
      mul_le_mul (by linarith) hd_lo hd_pos.le (by linarith)
    linarith [show 4 * (-b) ^ 3 * d = -4 * b ^ 3 * d by ring,
      show 4 * (-b_max) ^ 3 * d_min = -4 * b_max ^ 3 * d_min by ring]
  have hb3_hi : -4 * b ^ 3 * d ≤ -4 * b_min ^ 3 * d_max := by
    have nb3 : (-b) ^ 3 ≤ (-b_min) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hnb_min3 : 0 ≤ (-b_min) ^ 3 := pow_nonneg (by linarith) 3
    have hm : 4 * (-b) ^ 3 * d ≤ 4 * (-b_min) ^ 3 * d_max :=
      mul_le_mul (by linarith) hd_hi (by linarith) (by linarith)
    linarith [show 4 * (-b) ^ 3 * d = -4 * b ^ 3 * d by ring,
      show 4 * (-b_min) ^ 3 * d_max = -4 * b_min ^ 3 * d_max by ring]
  have hbc_nn : 0 ≤ b ^ 2 * c ^ 2 := by positivity
  have hbc_hi : b ^ 2 * c ^ 2 ≤ b_min ^ 2 * c_min ^ 2 := by
    have hb2 : (-b) ^ 2 ≤ (-b_min) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hc2 : (-c) ^ 2 ≤ (-c_min) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hm : (-b) ^ 2 * (-c) ^ 2 ≤ (-b_min) ^ 2 * (-c_min) ^ 2 :=
      mul_le_mul hb2 hc2 (by positivity) (by positivity)
    linarith [show (-b) ^ 2 * (-c) ^ 2 = b ^ 2 * c ^ 2 by ring,
      show (-b_min) ^ 2 * (-c_min) ^ 2 = b_min ^ 2 * c_min ^ 2 by ring]
  have hac3_lo : -4 * a_min * c_min ^ 3 ≤ -4 * a * c ^ 3 := by
    have hc3 : (-c) ^ 3 ≤ (-c_min) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hnc3 : 0 ≤ (-c) ^ 3 := pow_nonneg (by linarith) 3
    have hm : 4 * (-a) * (-c) ^ 3 ≤ 4 * (-a_min) * (-c_min) ^ 3 :=
      mul_le_mul (by linarith) hc3 (by linarith) (by linarith)
    linarith [show 4 * (-a) * (-c) ^ 3 = -(-4 * a * c ^ 3) by ring,
      show 4 * (-a_min) * (-c_min) ^ 3 = -(-4 * a_min * c_min ^ 3) by ring]
  have hac3_hi : -4 * a * c ^ 3 ≤ -4 * a_max * c_max ^ 3 := by
    have hc3 : (-c_max) ^ 3 ≤ (-c) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hnc_max3 : 0 ≤ (-c_max) ^ 3 := pow_nonneg (by linarith) 3
    have hm : 4 * (-a_max) * (-c_max) ^ 3 ≤ 4 * (-a) * (-c) ^ 3 :=
      mul_le_mul (by linarith) hc3 (by linarith) (by linarith)
    linarith [show 4 * (-a) * (-c) ^ 3 = -(-4 * a * c ^ 3) by ring,
      show 4 * (-a_max) * (-c_max) ^ 3 = -(-4 * a_max * c_max ^ 3) by ring]
  have ha2d2_lo : -27 * a_min ^ 2 * d_max ^ 2 ≤ -27 * a ^ 2 * d ^ 2 := by
    have ha2 : (-a) ^ 2 ≤ (-a_min) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hd2 : d ^ 2 ≤ d_max ^ 2 := pow_le_pow_left₀ (by linarith) hd_hi 2
    have hm : 27 * (-a) ^ 2 * d ^ 2 ≤ 27 * (-a_min) ^ 2 * d_max ^ 2 :=
      mul_le_mul (by linarith) hd2 (by positivity) (by positivity)
    linarith [show 27 * (-a) ^ 2 * d ^ 2 = -(-27 * a ^ 2 * d ^ 2) by ring,
      show 27 * (-a_min) ^ 2 * d_max ^ 2 = -(-27 * a_min ^ 2 * d_max ^ 2) by ring]
  have ha2d2_hi : -27 * a ^ 2 * d ^ 2 ≤ -27 * a_max ^ 2 * d_min ^ 2 := by
    have ha2 : (-a_max) ^ 2 ≤ (-a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hd2 : d_min ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hd_pos.le hd_lo 2
    have hm : 27 * (-a_max) ^ 2 * d_min ^ 2 ≤ 27 * (-a) ^ 2 * d ^ 2 :=
      mul_le_mul (by linarith) hd2 (by positivity) (by positivity)
    linarith [show 27 * (-a) ^ 2 * d ^ 2 = -(-27 * a ^ 2 * d ^ 2) by ring,
      show 27 * (-a_max) ^ 2 * d_min ^ 2 = -(-27 * a_max ^ 2 * d_min ^ 2) by ring]
  unfold discrLoNegC discrHiNegC
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `benchmarkDisc` at `t = 0`. -/
theorem benchmarkDisc_pos_at_zero : 0 < benchmarkDisc 0 := by
  have hform := benchmarkDisc_formula 0
  dsimp only at hform
  rw [hform, pertExponent_zero, deriv_pertExponent_zero, deriv2_pertExponent_zero,
    Real.cos_zero, Real.sin_zero, Real.exp_zero]
  norm_num

/-- Strict positivity of `benchmarkDisc` at `t = π / 2`. -/
theorem benchmarkDisc_pos_at_pi_div_two : 0 < benchmarkDisc (Real.pi / 2) := by
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_bounds_d4
  let u := pertExponent 1 (8 / 100)
  have hu_eq : u (Real.pi / 2) = (8 / 100 : ℝ) * (1 / 3) +
      (8 / 100 : ℝ) ^ 2 * (-(11 / 144 : ℝ)) := by
    dsimp only [u]; rw [pertExponent_def, rho1_one, rho2_one, rho1Core_def, rho2Core_def]
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring,
      show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
      show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_add]
    ring
  have hdu_eq : deriv u (Real.pi / 2) = (8 / 100 : ℝ) * (1 / 3) +
      (8 / 100 : ℝ) ^ 2 * (-5 * Real.pi / 96) := by
    dsimp only [u]; rw [deriv_pertExponent, deriv_rho1, deriv_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv_rho1Core, deriv_rho2Core]
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring,
      show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
      show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_add]
    ring
  have hd2u_eq : deriv^[2] u (Real.pi / 2) = (8 / 100 : ℝ) * (-1 / 3) +
      (8 / 100 : ℝ) ^ 2 * (-1 / 18) := by
    dsimp only [u]; rw [deriv2_pertExponent, deriv2_rho1, deriv2_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv2_rho1Core, deriv2_rho2Core]
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring,
      show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
      show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_add]
    ring
  have hu_lo : (25 / 1000 : ℝ) ≤ u (Real.pi / 2) := by rw [hu_eq]; norm_num
  have hu_hi : u (Real.pi / 2) ≤ (27 / 1000 : ℝ) := by rw [hu_eq]; norm_num
  obtain ⟨he_lo, he_hi⟩ := exp_bounds_of_u_bounds hu_lo hu_hi (by norm_num) (by norm_num)
  obtain ⟨hyh_lo, hyh_hi⟩ := exp_bounds_from_u hu_lo hu_hi (by norm_num) (by norm_num)
  have hy_eq : Real.exp (u (Real.pi / 2)) = (Real.exp (u (Real.pi / 2) / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hy_lo : (1025 / 1000 : ℝ) < Real.exp (u (Real.pi / 2)) := by
    rw [hy_eq]; nlinarith only [hyh_lo]
  have hy_hi : Real.exp (u (Real.pi / 2)) < (1028 / 1000 : ℝ) := by
    have hpos : 0 ≤ Real.exp (u (Real.pi / 2) / 2) := (Real.exp_pos _).le
    rw [hy_eq]; nlinarith only [hyh_hi, hpos]
  have hdu_lo : (25 / 1000 : ℝ) < deriv u (Real.pi / 2) := by rw [hdu_eq]; linarith
  have hdu_hi : deriv u (Real.pi / 2) < (26 / 1000 : ℝ) := by rw [hdu_eq]; linarith
  have hform := benchmarkDisc_formula (Real.pi / 2)
  dsimp only at hform
  rw [hform, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hy2_eq : Real.exp (2 * u (Real.pi / 2)) = (Real.exp (u (Real.pi / 2))) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  rw [hy2_eq, hd2u_eq]
  generalize Real.exp (-u (Real.pi / 2) / 2) = e at he_lo he_hi
  generalize Real.exp (u (Real.pi / 2)) = y at hy_lo hy_hi
  generalize deriv u (Real.pi / 2) = du at hdu_lo hdu_hi
  set B := du ^ 2 + 2 * ((8 / 100 : ℝ) * (-1 / 3) + (8 / 100 : ℝ) ^ 2 * (-1 / 18)) + 4
  have hB_lo : (3946 / 1000 : ℝ) < B := by dsimp only [B]; nlinarith only [hdu_lo, hdu_hi]
  have hB_hi : B < (3948 / 1000 : ℝ) := by dsimp only [B]; nlinarith only [hdu_lo, hdu_hi]
  set a := -(8 / 3 : ℝ) * e
  set b := -y ^ 2 * B
  set c := y * (-(8 / 100 : ℝ) * (du * 0 + 2 * 1))
  set d := (1 / 625 : ℝ) * 0 ^ 2 + (7 / 24 : ℝ) * y
  have ha_lo : -(264 / 100 : ℝ) < a := by dsimp only [a]; linarith
  have ha_hi : a < -(262 / 100 : ℝ) := by dsimp only [a]; linarith
  have hb_lo : -(418 / 100 : ℝ) < b := by
    dsimp only [b]; nlinarith only [hy_lo, hy_hi, hB_lo, hB_hi]
  have hb_hi : b < -(414 / 100 : ℝ) := by
    dsimp only [b]; nlinarith only [hy_lo, hy_hi, hB_lo, hB_hi]
  have hc_lo : -(17 / 100 : ℝ) < c := by dsimp only [c]; linarith
  have hc_hi : c < -(16 / 100 : ℝ) := by dsimp only [c]; linarith
  have hd_lo : (298 / 1000 : ℝ) < d := by dsimp only [d]; linarith
  have hd_hi : d < (301 / 1000 : ℝ) := by dsimp only [d]; linarith
  change 0 < 18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
    4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2
  have hb := discr_bounds_of_c_neg ha_lo.le ha_hi.le (by norm_num)
    hb_lo.le hb_hi.le (by norm_num) hc_lo.le hc_hi.le (by norm_num)
    hd_lo.le hd_hi.le (by norm_num)
  have h1 := hb.1; unfold discrLoNegC at h1; norm_num at h1; linarith

/-- Lower bound for the cubic discriminant polynomial when `a, b < 0 < c, d`. -/
@[expose] def discrLoPosC (a_min a_max b_max c_min d_min d_max : ℝ) : ℝ :=
  18 * a_max * b_max * c_min * d_min - 4 * b_max ^ 3 * d_min +
    b_max ^ 2 * c_min ^ 2 - 4 * a_max * c_min ^ 3 - 27 * a_min ^ 2 * d_max ^ 2

/-- Upper bound for the cubic discriminant polynomial when `a, b < 0 < c, d`. -/
@[expose] def discrHiPosC (a_min a_max b_min c_max d_min d_max : ℝ) : ℝ :=
  18 * a_min * b_min * c_max * d_max - 4 * b_min ^ 3 * d_max + b_min ^ 2 * c_max ^ 2 -
    4 * a_min * c_max ^ 3 - 27 * a_max ^ 2 * d_min ^ 2

/-- Interval enclosure of the cubic discriminant polynomial under `a, b < 0 < c, d`. -/
theorem discr_bounds_of_c_pos
    {a a_min a_max b b_min b_max c c_min c_max d d_min d_max : ℝ}
    (ha_lo : a_min ≤ a) (ha_hi : a ≤ a_max) (ha_neg : a_max < 0)
    (hb_lo : b_min ≤ b) (hb_hi : b ≤ b_max) (hb_neg : b_max < 0)
    (hc_lo : c_min ≤ c) (hc_hi : c ≤ c_max) (hc_pos : 0 < c_min)
    (hd_lo : d_min ≤ d) (hd_hi : d ≤ d_max) (hd_pos : 0 < d_min) :
    discrLoPosC a_min a_max b_max c_min d_min d_max ≤
      18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
        4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 ∧
      18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
        4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 ≤
      discrHiPosC a_min a_max b_min c_max d_min d_max := by
  have ha_min_neg : a_min < 0 := by linarith
  have hb_min_neg : b_min < 0 := by linarith
  have hd_max_pos : 0 < d_max := by linarith
  have hab_nn : 0 ≤ (-a) * (-b) := mul_nonneg (by linarith) (by linarith)
  have hab_min_nn : 0 ≤ (-a_min) * (-b_min) := mul_nonneg (by linarith) (by linarith)
  have hab_max_nn : 0 ≤ (-a_max) * (-b_max) := mul_nonneg (by linarith) (by linarith)
  have hab_lo : (-a_max) * (-b_max) ≤ (-a) * (-b) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hab_hi : (-a) * (-b) ≤ (-a_min) * (-b_min) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h1_lo : 18 * a_max * b_max * c_min * d_min ≤ 18 * a * b * c * d := by
    have h1a : 18 * ((-a_max) * (-b_max)) * c_min ≤ 18 * ((-a) * (-b)) * c :=
      mul_le_mul (by linarith) hc_lo hc_pos.le (by linarith)
    have h1b : 18 * ((-a_max) * (-b_max)) * c_min * d_min ≤ 18 * ((-a) * (-b)) * c * d :=
      mul_le_mul h1a hd_lo hd_pos.le (mul_nonneg (by linarith) (by linarith))
    linarith [show 18 * ((-a) * (-b)) * c * d = 18 * a * b * c * d by ring,
      show 18 * ((-a_max) * (-b_max)) * c_min * d_min =
        18 * a_max * b_max * c_min * d_min by ring]
  have h1_hi : 18 * a * b * c * d ≤ 18 * a_min * b_min * c_max * d_max := by
    have h1a : 18 * ((-a) * (-b)) * c ≤ 18 * ((-a_min) * (-b_min)) * c_max :=
      mul_le_mul (by linarith) hc_hi (by linarith) (by linarith)
    have h1b : 18 * ((-a) * (-b)) * c * d ≤ 18 * ((-a_min) * (-b_min)) * c_max * d_max :=
      mul_le_mul h1a hd_hi (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith [show 18 * ((-a) * (-b)) * c * d = 18 * a * b * c * d by ring,
      show 18 * ((-a_min) * (-b_min)) * c_max * d_max =
        18 * a_min * b_min * c_max * d_max by ring]
  have hb3_lo : -4 * b_max ^ 3 * d_min ≤ -4 * b ^ 3 * d := by
    have nb3 : (-b_max) ^ 3 ≤ (-b) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hnb3 : 0 ≤ (-b) ^ 3 := pow_nonneg (by linarith) 3
    have hm : 4 * (-b_max) ^ 3 * d_min ≤ 4 * (-b) ^ 3 * d :=
      mul_le_mul (by linarith) hd_lo hd_pos.le (by linarith)
    linarith [show 4 * (-b) ^ 3 * d = -4 * b ^ 3 * d by ring,
      show 4 * (-b_max) ^ 3 * d_min = -4 * b_max ^ 3 * d_min by ring]
  have hb3_hi : -4 * b ^ 3 * d ≤ -4 * b_min ^ 3 * d_max := by
    have nb3 : (-b) ^ 3 ≤ (-b_min) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hnbm3 : 0 ≤ (-b_min) ^ 3 := pow_nonneg (by linarith) 3
    have hm : 4 * (-b) ^ 3 * d ≤ 4 * (-b_min) ^ 3 * d_max :=
      mul_le_mul (by linarith) hd_hi (by linarith) (by linarith)
    linarith [show 4 * (-b) ^ 3 * d = -4 * b ^ 3 * d by ring,
      show 4 * (-b_min) ^ 3 * d_max = -4 * b_min ^ 3 * d_max by ring]
  have hbc_lo : b_max ^ 2 * c_min ^ 2 ≤ b ^ 2 * c ^ 2 := by
    have hb2 : (-b_max) ^ 2 ≤ (-b) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hc2 : c_min ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc_pos.le hc_lo 2
    have hm : (-b_max) ^ 2 * c_min ^ 2 ≤ (-b) ^ 2 * c ^ 2 :=
      mul_le_mul hb2 hc2 (sq_nonneg c_min) (by positivity)
    linarith [show (-b) ^ 2 * c ^ 2 = b ^ 2 * c ^ 2 by ring,
      show (-b_max) ^ 2 * c_min ^ 2 = b_max ^ 2 * c_min ^ 2 by ring]
  have hbc_hi : b ^ 2 * c ^ 2 ≤ b_min ^ 2 * c_max ^ 2 := by
    have hb2 : (-b) ^ 2 ≤ (-b_min) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hc2 : c ^ 2 ≤ c_max ^ 2 := pow_le_pow_left₀ (by linarith) hc_hi 2
    have hm : (-b) ^ 2 * c ^ 2 ≤ (-b_min) ^ 2 * c_max ^ 2 :=
      mul_le_mul hb2 hc2 (sq_nonneg c) (by positivity)
    linarith [show (-b) ^ 2 * c ^ 2 = b ^ 2 * c ^ 2 by ring,
      show (-b_min) ^ 2 * c_max ^ 2 = b_min ^ 2 * c_max ^ 2 by ring]
  have hac3_lo : -4 * a_max * c_min ^ 3 ≤ -4 * a * c ^ 3 := by
    have hc3 : c_min ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ hc_pos.le hc_lo 3
    have hcmin3 : 0 ≤ c_min ^ 3 := pow_nonneg hc_pos.le 3
    have hm : 4 * (-a_max) * c_min ^ 3 ≤ 4 * (-a) * c ^ 3 :=
      mul_le_mul (by linarith) hc3 (by linarith) (by linarith)
    linarith [show 4 * (-a) * c ^ 3 = -4 * a * c ^ 3 by ring,
      show 4 * (-a_max) * c_min ^ 3 = -4 * a_max * c_min ^ 3 by ring]
  have hac3_hi : -4 * a * c ^ 3 ≤ -4 * a_min * c_max ^ 3 := by
    have hc3 : c ^ 3 ≤ c_max ^ 3 := pow_le_pow_left₀ (by linarith) hc_hi 3
    have hc3_nn : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
    have hm : 4 * (-a) * c ^ 3 ≤ 4 * (-a_min) * c_max ^ 3 :=
      mul_le_mul (by linarith) hc3 (by linarith) (by linarith)
    linarith [show 4 * (-a) * c ^ 3 = -4 * a * c ^ 3 by ring,
      show 4 * (-a_min) * c_max ^ 3 = -4 * a_min * c_max ^ 3 by ring]
  have ha2d2_lo : -27 * a_min ^ 2 * d_max ^ 2 ≤ -27 * a ^ 2 * d ^ 2 := by
    have ha2 : (-a) ^ 2 ≤ (-a_min) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hd2 : d ^ 2 ≤ d_max ^ 2 := pow_le_pow_left₀ (by linarith) hd_hi 2
    have hm : 27 * (-a) ^ 2 * d ^ 2 ≤ 27 * (-a_min) ^ 2 * d_max ^ 2 :=
      mul_le_mul (by linarith) hd2 (by positivity) (by positivity)
    linarith [show 27 * (-a) ^ 2 * d ^ 2 = -(-27 * a ^ 2 * d ^ 2) by ring,
      show 27 * (-a_min) ^ 2 * d_max ^ 2 = -(-27 * a_min ^ 2 * d_max ^ 2) by ring]
  have ha2d2_hi : -27 * a ^ 2 * d ^ 2 ≤ -27 * a_max ^ 2 * d_min ^ 2 := by
    have ha2 : (-a_max) ^ 2 ≤ (-a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hd2 : d_min ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hd_pos.le hd_lo 2
    have hm : 27 * (-a_max) ^ 2 * d_min ^ 2 ≤ 27 * (-a) ^ 2 * d ^ 2 :=
      mul_le_mul (by linarith) hd2 (by positivity) (by positivity)
    linarith [show 27 * (-a) ^ 2 * d ^ 2 = -(-27 * a ^ 2 * d ^ 2) by ring,
      show 27 * (-a_max) ^ 2 * d_min ^ 2 = -(-27 * a_max ^ 2 * d_min ^ 2) by ring]
  unfold discrLoPosC discrHiPosC
  exact ⟨by linarith, by linarith⟩

/-- Interval enclosure of `benchmarkDisc ((2m + 1/4)π)` at even quarter-`π` phases. -/
theorem benchmarkDisc_even_quarter_bounds (m : ℕ) {t_lo t_hi u_lo u_hi d2u_lo d2u_hi : ℝ}
    (ht_lo : t_lo < (2 * (m : ℝ) + 1 / 4) * Real.pi)
    (ht_hi : (2 * (m : ℝ) + 1 / 4) * Real.pi < t_hi)
    (hu_lo : u_lo ≤ (8 / 100 : ℝ) * ((1 / 6 : ℝ) * Real.sqrt 2 - 1 / 6) +
      (8 / 100 : ℝ) ^ 2 * (-(7 / 288 : ℝ) - (1 / 72 : ℝ) * Real.sqrt 2 + (5 / 96 : ℝ) * t_lo))
    (hu_hi : (8 / 100 : ℝ) * ((1 / 6 : ℝ) * Real.sqrt 2 - 1 / 6) +
      (8 / 100 : ℝ) ^ 2 * (-(7 / 288 : ℝ) -
        (1 / 72 : ℝ) * Real.sqrt 2 + (5 / 96 : ℝ) * t_hi) ≤ u_hi)
    (hd2u_lo : d2u_lo ≤ (8 / 100 : ℝ) * (-(1 / 6 : ℝ) * Real.sqrt 2 + 2 / 3) +
      (8 / 100 : ℝ) ^ 2 * (-(1 / 24 : ℝ) * Real.sqrt 2 + 1 / 9 - (5 / 24 : ℝ) * t_hi))
    (hd2u_hi : (8 / 100 : ℝ) * (-(1 / 6 : ℝ) * Real.sqrt 2 + 2 / 3) +
      (8 / 100 : ℝ) ^ 2 * (-(1 / 24 : ℝ) * Real.sqrt 2 + 1 / 9 - (5 / 24 : ℝ) * t_lo) ≤ d2u_hi)
    (hmin : -(1 / 2 : ℝ) ≤ u_lo) (hmax : u_hi ≤ 1 / 2)
    {e_lo e_hi yh_lo yh_hi : ℝ}
    (he_lo : e_lo ≤ 1 + (-u_hi / 2) + (-u_hi / 2) ^ 2 / 2 + (-u_hi / 2) ^ 3 / 6 +
      (-u_hi / 2) ^ 4 / 24 - 1 / 100000)
    (he_hi : 1 + (-u_lo / 2) + (-u_lo / 2) ^ 2 / 2 + (-u_lo / 2) ^ 3 / 6 +
      (-u_lo / 2) ^ 4 / 24 + 1 / 100000 ≤ e_hi)
    (hyh_pos : 0 < yh_lo)
    (hyh_lo : yh_lo ≤ 1 + (u_lo / 2) + (u_lo / 2) ^ 2 / 2 + (u_lo / 2) ^ 3 / 6 +
      (u_lo / 2) ^ 4 / 24 - 1 / 100000)
    (hyh_hi : 1 + (u_hi / 2) + (u_hi / 2) ^ 2 / 2 + (u_hi / 2) ^ 3 / 6 +
      (u_hi / 2) ^ 4 / 24 + 1 / 100000 ≤ yh_hi)
    (he_lo_pos : 0 < e_lo)
    (hB_lo_pos : 0 < (187 / 10000 : ℝ) ^ 2 + 2 * d2u_lo + 4) :
    discrLoNegC (-(8 / 3 : ℝ) * e_hi)
        (-yh_hi ^ 4 * ((189 / 10000 : ℝ) ^ 2 + 2 * d2u_hi + 4))
        (-yh_lo ^ 4 * ((187 / 10000 : ℝ) ^ 2 + 2 * d2u_lo + 4))
        (yh_hi ^ 2 * (-(8 / 100 : ℝ) * ((189 / 10000 : ℝ) * (141422 / 200000) + 141422 / 100000)))
        ((1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_lo ^ 2)
        ((1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_hi ^ 2) ≤
      benchmarkDisc ((2 * (m : ℝ) + 1 / 4) * Real.pi) ∧
    benchmarkDisc ((2 * (m : ℝ) + 1 / 4) * Real.pi) ≤
      discrHiNegC (-(8 / 3 : ℝ) * e_lo)
        (-yh_hi ^ 4 * ((189 / 10000 : ℝ) ^ 2 + 2 * d2u_hi + 4))
        (-yh_lo ^ 4 * ((187 / 10000 : ℝ) ^ 2 + 2 * d2u_lo + 4))
        (yh_hi ^ 2 * (-(8 / 100 : ℝ) * ((189 / 10000 : ℝ) * (141422 / 200000) + 141422 / 100000)))
        (yh_lo ^ 2 * (-(8 / 100 : ℝ) * ((187 / 10000 : ℝ) * (141421 / 200000) + 141421 / 100000)))
        ((1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_lo ^ 2)
        ((1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_hi ^ 2) := by
  set t : ℝ := (2 * (m : ℝ) + 1 / 4) * Real.pi
  obtain ⟨hs1, hc1, hs2, hc2, hs3, hc3, hs4, hc4⟩ := trig_even_quarter_pi m
  change Real.sin t = _ at hs1; change Real.cos t = _ at hc1
  change Real.sin (2 * t) = _ at hs2; change Real.cos (2 * t) = _ at hc2
  change Real.sin (3 * t) = _ at hs3; change Real.cos (3 * t) = _ at hc3
  change Real.sin (4 * t) = _ at hs4; change Real.cos (4 * t) = _ at hc4
  obtain ⟨hr2_gt, hr2_lt⟩ := sqrt_two_bounds
  let u := pertExponent 1 (8 / 100)
  have hu_eq : u t = (8 / 100 : ℝ) * ((1 / 6 : ℝ) * Real.sqrt 2 - 1 / 6) +
      (8 / 100 : ℝ) ^ 2 * (-(7 / 288 : ℝ) - (1 / 72 : ℝ) * Real.sqrt 2 + (5 / 96 : ℝ) * t) := by
    dsimp only [u]; rw [pertExponent_def, rho1_one, rho2_one, rho1Core_def, rho2Core_def,
      hs1, hs2, hc1, hc2, hc3, hc4]; ring
  have hdu_eq : deriv u t = (8 / 100 : ℝ) * ((1 / 6 : ℝ) * Real.sqrt 2) +
      (8 / 100 : ℝ) ^ 2 * ((1 / 24 : ℝ) * Real.sqrt 2 - 23 / 288) := by
    dsimp only [u]; rw [deriv_pertExponent, deriv_rho1, deriv_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv_rho1Core, deriv_rho2Core, hs1, hs2, hs3, hs4, hc1, hc2]; ring
  have hd2u_eq : deriv^[2] u t = (8 / 100 : ℝ) * (-(1 / 6 : ℝ) * Real.sqrt 2 + 2 / 3) +
      (8 / 100 : ℝ) ^ 2 * (-(1 / 24 : ℝ) * Real.sqrt 2 + 1 / 9 - (5 / 24 : ℝ) * t) := by
    dsimp only [u]; rw [deriv2_pertExponent, deriv2_rho1, deriv2_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv2_rho1Core, deriv2_rho2Core, hs1, hs2, hc1, hc2, hc3, hc4]; ring
  have hu_lo' : u_lo ≤ u t := by rw [hu_eq]; linarith
  have hu_hi' : u t ≤ u_hi := by rw [hu_eq]; linarith
  have hdu_lo : (187 / 10000 : ℝ) ≤ deriv u t := by rw [hdu_eq]; linarith
  have hdu_hi : deriv u t ≤ (189 / 10000 : ℝ) := by rw [hdu_eq]; linarith
  have hd2u_lo' : d2u_lo ≤ deriv^[2] u t := by rw [hd2u_eq]; linarith
  have hd2u_hi' : deriv^[2] u t ≤ d2u_hi := by rw [hd2u_eq]; linarith
  obtain ⟨he_lo', he_hi'⟩ := exp_bounds_of_u_bounds hu_lo' hu_hi' hmin hmax
  obtain ⟨hyh_lo', hyh_hi'⟩ := exp_bounds_from_u hu_lo' hu_hi' hmin hmax
  have he_b1 : e_lo ≤ Real.exp (-u t / 2) := he_lo.trans he_lo'
  have he_b2 : Real.exp (-u t / 2) ≤ e_hi := he_hi'.trans he_hi
  have hyh_b1 : yh_lo ≤ Real.exp (u t / 2) := hyh_lo.trans hyh_lo'
  have hyh_b2 : Real.exp (u t / 2) ≤ yh_hi := hyh_hi'.trans hyh_hi
  have hy_eq : Real.exp (u t) = (Real.exp (u t / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hy_b1 : yh_lo ^ 2 ≤ Real.exp (u t) := by
    rw [hy_eq]; exact pow_le_pow_left₀ hyh_pos.le hyh_b1 2
  have hy_b2 : Real.exp (u t) ≤ yh_hi ^ 2 := by
    rw [hy_eq]; exact pow_le_pow_left₀ (Real.exp_pos _).le hyh_b2 2
  have hy2_eq : Real.exp (2 * u t) = (Real.exp (u t)) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  have hy2_b1 : yh_lo ^ 4 ≤ Real.exp (2 * u t) := by
    rw [hy2_eq, show yh_lo ^ 4 = (yh_lo ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg yh_lo) hy_b1 2
  have hy2_b2 : Real.exp (2 * u t) ≤ yh_hi ^ 4 := by
    rw [hy2_eq, show yh_hi ^ 4 = (yh_hi ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hy_b2 2
  have hB_b1 :
      (187 / 10000 : ℝ) ^ 2 + 2 * d2u_lo + 4 ≤ (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4 := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 187 / 10000) hdu_lo 2
    linarith only [hsq, hd2u_lo']
  have hB_b2 :
      (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4 ≤ (189 / 10000 : ℝ) ^ 2 + 2 * d2u_hi + 4 := by
    have hsq := pow_le_pow_left₀ (by linarith only [hdu_lo] : 0 ≤ deriv u t) hdu_hi 2
    linarith only [hsq, hd2u_hi']
  have hB_nn : 0 ≤ (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4 := by
    linarith only [hB_b1, hB_lo_pos]
  have hC_b1 : -(8 / 100 : ℝ) * ((189 / 10000 : ℝ) * (141422 / 200000) + 141422 / 100000) ≤
      -(8 / 100 : ℝ) * (deriv u t * Real.cos t + 2 * Real.sin t) := by
    have hm : deriv u t * Real.cos t ≤ (189 / 10000 : ℝ) * (141422 / 200000) := by
      rw [hc1]
      exact mul_le_mul hdu_hi (show Real.sqrt 2 / 2 ≤ 141422 / 200000 by linarith only [hr2_lt])
        (by positivity) (by norm_num)
    rw [hs1]; linarith only [hm, hr2_lt]
  have hC_b2 : -(8 / 100 : ℝ) * (deriv u t * Real.cos t + 2 * Real.sin t) ≤
      -(8 / 100 : ℝ) * ((187 / 10000 : ℝ) * (141421 / 200000) + 141421 / 100000) := by
    have hm : (187 / 10000 : ℝ) * (141421 / 200000) ≤ deriv u t * Real.cos t := by
      rw [hc1]
      exact mul_le_mul hdu_lo (show 141421 / 200000 ≤ Real.sqrt 2 / 2 by linarith only [hr2_gt])
        (by norm_num) (by linarith only [hdu_lo])
    rw [hs1]; linarith only [hm, hr2_gt]
  have hcos_sq : (Real.cos t) ^ 2 = 1 / 2 := by
    rw [hc1, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hform := benchmarkDisc_formula t
  dsimp only at hform
  rw [hform, hcos_sq]
  generalize Real.exp (-u t / 2) = e at he_b1 he_b2
  generalize Real.exp (u t) = y at hy_b1 hy_b2
  generalize Real.exp (2 * u t) = y2 at hy2_b1 hy2_b2
  generalize (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4 = B at hB_b1 hB_b2 hB_nn
  generalize -(8 / 100 : ℝ) * (deriv u t * Real.cos t + 2 * Real.sin t) = C at hC_b1 hC_b2
  have ha_lo : -(8 / 3 : ℝ) * e_hi ≤ -(8 / 3 : ℝ) * e := by linarith only [he_b2]
  have ha_hi : -(8 / 3 : ℝ) * e ≤ -(8 / 3 : ℝ) * e_lo := by linarith only [he_b1]
  have ha_neg : -(8 / 3 : ℝ) * e_lo < 0 := by linarith only [he_lo_pos]
  have hyh_hi_nn : 0 ≤ yh_hi := hyh_pos.le.trans (hyh_b1.trans hyh_b2)
  have hy2_nn : 0 ≤ y2 := (pow_nonneg hyh_pos.le 4).trans hy2_b1
  have hy_nn : 0 ≤ y := (sq_nonneg yh_lo).trans hy_b1
  have hb_lo : -yh_hi ^ 4 * ((189 / 10000 : ℝ) ^ 2 + 2 * d2u_hi + 4) ≤ -y2 * B := by
    have hm := mul_le_mul hy2_b2 hB_b2 hB_nn (pow_nonneg hyh_hi_nn 4)
    linarith only [hm]
  have hb_hi : -y2 * B ≤ -yh_lo ^ 4 * ((187 / 10000 : ℝ) ^ 2 + 2 * d2u_lo + 4) := by
    have hm := mul_le_mul hy2_b1 hB_b1 (by linarith only [hB_lo_pos]) hy2_nn
    linarith only [hm]
  have hb_neg : -yh_lo ^ 4 * ((187 / 10000 : ℝ) ^ 2 + 2 * d2u_lo + 4) < 0 := by
    have h4 : 0 < yh_lo ^ 4 := pow_pos hyh_pos 4
    nlinarith only [h4, hB_lo_pos]
  have hC_neg : C < 0 := lt_of_le_of_lt hC_b2 (by norm_num)
  have hc_lo : yh_hi ^ 2 * (-(8 / 100 : ℝ) * ((189 / 10000 : ℝ) * (141422 / 200000) +
      141422 / 100000)) ≤ y * C := by
    have hm := mul_le_mul hy_b2 (by linarith only [hC_b1] : -C ≤ -(-(8 / 100 : ℝ) *
      ((189 / 10000 : ℝ) * (141422 / 200000) + 141422 / 100000)))
      (by linarith only [hC_neg]) (sq_nonneg yh_hi)
    linarith only [hm]
  have hc_hi : y * C ≤ yh_lo ^ 2 * (-(8 / 100 : ℝ) * ((187 / 10000 : ℝ) * (141421 / 200000) +
      141421 / 100000)) := by
    have hm := mul_le_mul hy_b1 (by linarith only [hC_b2] : -(-(8 / 100 : ℝ) *
      ((187 / 10000 : ℝ) * (141421 / 200000) + 141421 / 100000)) ≤ -C)
      (by linarith only [hC_neg]) hy_nn
    linarith only [hm]
  have hc_neg : yh_lo ^ 2 * (-(8 / 100 : ℝ) * ((187 / 10000 : ℝ) * (141421 / 200000) +
      141421 / 100000)) < 0 := by
    have h2 : 0 < yh_lo ^ 2 := sq_pos_of_pos hyh_pos
    nlinarith only [h2]
  have hd_lo :
      (1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_lo ^ 2 ≤ (1 / 625 : ℝ) * (1 / 2) + (7 / 24 : ℝ) * y := by
    linarith only [hy_b1]
  have hd_hi :
      (1 / 625 : ℝ) * (1 / 2) + (7 / 24 : ℝ) * y ≤ (1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_hi ^ 2 := by
    linarith only [hy_b2]
  have hd_pos : 0 < (1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_lo ^ 2 := by positivity
  exact discr_bounds_of_c_neg ha_lo ha_hi ha_neg hb_lo hb_hi hb_neg
    hc_lo hc_hi hc_neg hd_lo hd_hi hd_pos

/-- Interval enclosure of `benchmarkDisc ((2m + 1 + 1/4)π)` at odd quarter-`π` phases. -/
theorem benchmarkDisc_odd_quarter_bounds (m : ℕ) {t_lo t_hi u_lo u_hi d2u_lo d2u_hi : ℝ}
    (ht_lo : t_lo < (2 * (m : ℝ) + 1 + 1 / 4) * Real.pi)
    (ht_hi : (2 * (m : ℝ) + 1 + 1 / 4) * Real.pi < t_hi)
    (hu_lo : u_lo ≤ (8 / 100 : ℝ) * (-(1 / 6 : ℝ) * Real.sqrt 2 - 1 / 6) +
      (8 / 100 : ℝ) ^ 2 * (-(7 / 288 : ℝ) + (1 / 72 : ℝ) * Real.sqrt 2 + (5 / 96 : ℝ) * t_lo))
    (hu_hi : (8 / 100 : ℝ) * (-(1 / 6 : ℝ) * Real.sqrt 2 - 1 / 6) +
      (8 / 100 : ℝ) ^ 2 * (-(7 / 288 : ℝ) +
        (1 / 72 : ℝ) * Real.sqrt 2 + (5 / 96 : ℝ) * t_hi) ≤ u_hi)
    (hd2u_lo : d2u_lo ≤ (8 / 100 : ℝ) * ((1 / 6 : ℝ) * Real.sqrt 2 + 2 / 3) +
      (8 / 100 : ℝ) ^ 2 * ((1 / 24 : ℝ) * Real.sqrt 2 + 1 / 9 - (5 / 24 : ℝ) * t_hi))
    (hd2u_hi : (8 / 100 : ℝ) * ((1 / 6 : ℝ) * Real.sqrt 2 + 2 / 3) +
      (8 / 100 : ℝ) ^ 2 * ((1 / 24 : ℝ) * Real.sqrt 2 + 1 / 9 - (5 / 24 : ℝ) * t_lo) ≤ d2u_hi)
    (hmin : -(1 / 2 : ℝ) ≤ u_lo) (hmax : u_hi ≤ 1 / 2)
    {e_lo e_hi yh_lo yh_hi : ℝ}
    (he_lo : e_lo ≤ 1 + (-u_hi / 2) + (-u_hi / 2) ^ 2 / 2 + (-u_hi / 2) ^ 3 / 6 +
      (-u_hi / 2) ^ 4 / 24 - 1 / 100000)
    (he_hi : 1 + (-u_lo / 2) + (-u_lo / 2) ^ 2 / 2 + (-u_lo / 2) ^ 3 / 6 +
      (-u_lo / 2) ^ 4 / 24 + 1 / 100000 ≤ e_hi)
    (hyh_pos : 0 < yh_lo)
    (hyh_lo : yh_lo ≤ 1 + (u_lo / 2) + (u_lo / 2) ^ 2 / 2 + (u_lo / 2) ^ 3 / 6 +
      (u_lo / 2) ^ 4 / 24 - 1 / 100000)
    (hyh_hi : 1 + (u_hi / 2) + (u_hi / 2) ^ 2 / 2 + (u_hi / 2) ^ 3 / 6 +
      (u_hi / 2) ^ 4 / 24 + 1 / 100000 ≤ yh_hi)
    (he_lo_pos : 0 < e_lo)
    (hB_lo_pos : 0 < (19744 / 1000000 : ℝ) ^ 2 + 2 * d2u_lo + 4) :
    discrLoPosC (-(8 / 3 : ℝ) * e_hi) (-(8 / 3 : ℝ) * e_lo)
        (-yh_lo ^ 4 * ((19744 / 1000000 : ℝ) ^ 2 + 2 * d2u_lo + 4))
        (yh_lo ^ 2 * (-(8 / 100 : ℝ) *
          ((19745 / 1000000 : ℝ) * (141422 / 100000) - 141421 / 100000)))
        ((1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_lo ^ 2)
        ((1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_hi ^ 2) ≤
      benchmarkDisc ((2 * (m : ℝ) + 1 + 1 / 4) * Real.pi) ∧
    benchmarkDisc ((2 * (m : ℝ) + 1 + 1 / 4) * Real.pi) ≤
      discrHiPosC (-(8 / 3 : ℝ) * e_hi) (-(8 / 3 : ℝ) * e_lo)
        (-yh_hi ^ 4 * ((19745 / 1000000 : ℝ) ^ 2 + 2 * d2u_hi + 4))
        (yh_hi ^ 2 * (-(8 / 100 : ℝ) *
          ((19744 / 1000000 : ℝ) * (141421 / 200000) - 141422 / 100000)))
        ((1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_lo ^ 2)
        ((1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_hi ^ 2) := by
  set t : ℝ := (2 * (m : ℝ) + 1 + 1 / 4) * Real.pi
  obtain ⟨hs1, hc1, hs2, hc2, hs3, hc3, hs4, hc4⟩ := trig_odd_quarter_pi m
  change Real.sin t = _ at hs1; change Real.cos t = _ at hc1
  change Real.sin (2 * t) = _ at hs2; change Real.cos (2 * t) = _ at hc2
  change Real.sin (3 * t) = _ at hs3; change Real.cos (3 * t) = _ at hc3
  change Real.sin (4 * t) = _ at hs4; change Real.cos (4 * t) = _ at hc4
  obtain ⟨hr2_gt, hr2_lt⟩ := sqrt_two_bounds
  let u := pertExponent 1 (8 / 100)
  have hu_eq : u t = (8 / 100 : ℝ) * (-(1 / 6 : ℝ) * Real.sqrt 2 - 1 / 6) +
      (8 / 100 : ℝ) ^ 2 * (-(7 / 288 : ℝ) + (1 / 72 : ℝ) * Real.sqrt 2 + (5 / 96 : ℝ) * t) := by
    dsimp only [u]; rw [pertExponent_def, rho1_one, rho2_one, rho1Core_def, rho2Core_def,
      hs1, hs2, hc1, hc2, hc3, hc4]; ring
  have hdu_eq : deriv u t = (8 / 100 : ℝ) * (-(1 / 6 : ℝ) * Real.sqrt 2) +
      (8 / 100 : ℝ) ^ 2 * (-(1 / 24 : ℝ) * Real.sqrt 2 - 23 / 288) := by
    dsimp only [u]; rw [deriv_pertExponent, deriv_rho1, deriv_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv_rho1Core, deriv_rho2Core, hs1, hs2, hs3, hs4, hc1, hc2]; ring
  have hd2u_eq : deriv^[2] u t = (8 / 100 : ℝ) * ((1 / 6 : ℝ) * Real.sqrt 2 + 2 / 3) +
      (8 / 100 : ℝ) ^ 2 * ((1 / 24 : ℝ) * Real.sqrt 2 + 1 / 9 - (5 / 24 : ℝ) * t) := by
    dsimp only [u]; rw [deriv2_pertExponent, deriv2_rho1, deriv2_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv2_rho1Core, deriv2_rho2Core, hs1, hs2, hc1, hc2, hc3, hc4]; ring
  have hu_lo' : u_lo ≤ u t := by rw [hu_eq]; linarith only [hu_lo, hr2_gt, hr2_lt, ht_lo]
  have hu_hi' : u t ≤ u_hi := by rw [hu_eq]; linarith only [hu_hi, hr2_gt, hr2_lt, ht_hi]
  have hdu_lo : -(19745 / 1000000 : ℝ) ≤ deriv u t := by
    rw [hdu_eq]; linarith only [hr2_gt, hr2_lt]
  have hdu_hi : deriv u t ≤ -(19744 / 1000000 : ℝ) := by
    rw [hdu_eq]; linarith only [hr2_gt, hr2_lt]
  have hd2u_lo' : d2u_lo ≤ deriv^[2] u t := by
    rw [hd2u_eq]; linarith only [hd2u_lo, hr2_gt, hr2_lt, ht_hi]
  have hd2u_hi' : deriv^[2] u t ≤ d2u_hi := by
    rw [hd2u_eq]; linarith only [hd2u_hi, hr2_gt, hr2_lt, ht_lo]
  obtain ⟨he_lo', he_hi'⟩ := exp_bounds_of_u_bounds hu_lo' hu_hi' hmin hmax
  obtain ⟨hyh_lo', hyh_hi'⟩ := exp_bounds_from_u hu_lo' hu_hi' hmin hmax
  have he_b1 : e_lo ≤ Real.exp (-u t / 2) := he_lo.trans he_lo'
  have he_b2 : Real.exp (-u t / 2) ≤ e_hi := he_hi'.trans he_hi
  have hyh_b1 : yh_lo ≤ Real.exp (u t / 2) := hyh_lo.trans hyh_lo'
  have hyh_b2 : Real.exp (u t / 2) ≤ yh_hi := hyh_hi'.trans hyh_hi
  have hy_eq : Real.exp (u t) = (Real.exp (u t / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hy_b1 : yh_lo ^ 2 ≤ Real.exp (u t) := by
    rw [hy_eq]; exact pow_le_pow_left₀ hyh_pos.le hyh_b1 2
  have hy_b2 : Real.exp (u t) ≤ yh_hi ^ 2 := by
    rw [hy_eq]; exact pow_le_pow_left₀ (Real.exp_pos _).le hyh_b2 2
  have hy2_eq : Real.exp (2 * u t) = (Real.exp (u t)) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  have hy2_b1 : yh_lo ^ 4 ≤ Real.exp (2 * u t) := by
    rw [hy2_eq, show yh_lo ^ 4 = (yh_lo ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg yh_lo) hy_b1 2
  have hy2_b2 : Real.exp (2 * u t) ≤ yh_hi ^ 4 := by
    rw [hy2_eq, show yh_hi ^ 4 = (yh_hi ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hy_b2 2
  have hB_b1 : (19744 / 1000000 : ℝ) ^ 2 + 2 * d2u_lo + 4 ≤
      (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4 := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19744 / 1000000)
      (by linarith only [hdu_hi] : (19744 / 1000000 : ℝ) ≤ -deriv u t) 2
    linarith only [hsq, hd2u_lo', show (-deriv u t) ^ 2 = (deriv u t) ^ 2 by ring]
  have hB_b2 : (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4 ≤
      (19745 / 1000000 : ℝ) ^ 2 + 2 * d2u_hi + 4 := by
    have hsq := pow_le_pow_left₀ (by linarith only [hdu_hi] : 0 ≤ -deriv u t)
      (by linarith only [hdu_lo] : -deriv u t ≤ 19745 / 1000000) 2
    linarith only [hsq, hd2u_hi', show (-deriv u t) ^ 2 = (deriv u t) ^ 2 by ring]
  have hB_nn : 0 ≤ (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4 := by
    linarith only [hB_b1, hB_lo_pos]
  have hC_b1 : -(8 / 100 : ℝ) *
      ((19745 / 1000000 : ℝ) * (141422 / 100000) - 141421 / 100000) ≤
      -(8 / 100 : ℝ) * (deriv u t * Real.cos t + 2 * Real.sin t) := by
    have hm : deriv u t * Real.cos t ≤ (19745 / 1000000 : ℝ) * (141422 / 100000) := by
      rw [hc1]
      have hm' := mul_le_mul (show -deriv u t ≤ 19745 / 1000000 by linarith only [hdu_lo])
        (show Real.sqrt 2 / 2 ≤ 141422 / 100000 by linarith only [hr2_lt])
        (by positivity) (by norm_num)
      have hmul : (-deriv u t) * (Real.sqrt 2 / 2) = deriv u t * -(Real.sqrt 2 / 2) := by ring
      linarith only [hm', hmul]
    rw [hs1]; linarith only [hm, hr2_gt, show 2 * -(Real.sqrt 2 / 2) = -Real.sqrt 2 by ring]
  have hC_b2 : -(8 / 100 : ℝ) * (deriv u t * Real.cos t + 2 * Real.sin t) ≤
      -(8 / 100 : ℝ) *
        ((19744 / 1000000 : ℝ) * (141421 / 200000) - 141422 / 100000) := by
    have hm : (19744 / 1000000 : ℝ) * (141421 / 200000) ≤ deriv u t * Real.cos t := by
      rw [hc1]
      have hm' := mul_le_mul (show (19744 / 1000000 : ℝ) ≤ -deriv u t by linarith only [hdu_hi])
        (show 141421 / 200000 ≤ Real.sqrt 2 / 2 by linarith only [hr2_gt])
        (by norm_num) (by linarith only [hdu_hi])
      have hmul : (-deriv u t) * (Real.sqrt 2 / 2) = deriv u t * -(Real.sqrt 2 / 2) := by ring
      linarith only [hm', hmul]
    rw [hs1]; linarith only [hm, hr2_lt, show 2 * -(Real.sqrt 2 / 2) = -Real.sqrt 2 by ring]
  have hcos_sq : (Real.cos t) ^ 2 = 1 / 2 := by
    rw [hc1, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hform := benchmarkDisc_formula t
  dsimp only at hform
  rw [hform, hcos_sq]
  generalize Real.exp (-u t / 2) = e at he_b1 he_b2
  generalize Real.exp (u t) = y at hy_b1 hy_b2
  generalize Real.exp (2 * u t) = y2 at hy2_b1 hy2_b2
  generalize (deriv u t) ^ 2 + 2 * deriv^[2] u t + 4 = B at hB_b1 hB_b2 hB_nn
  generalize -(8 / 100 : ℝ) * (deriv u t * Real.cos t + 2 * Real.sin t) = C at hC_b1 hC_b2
  have ha_lo : -(8 / 3 : ℝ) * e_hi ≤ -(8 / 3 : ℝ) * e := by linarith only [he_b2]
  have ha_hi : -(8 / 3 : ℝ) * e ≤ -(8 / 3 : ℝ) * e_lo := by linarith only [he_b1]
  have ha_neg : -(8 / 3 : ℝ) * e_lo < 0 := by linarith only [he_lo_pos]
  have hyh_hi_nn : 0 ≤ yh_hi := hyh_pos.le.trans (hyh_b1.trans hyh_b2)
  have hy2_nn : 0 ≤ y2 := (pow_nonneg hyh_pos.le 4).trans hy2_b1
  have hb_lo : -yh_hi ^ 4 * ((19745 / 1000000 : ℝ) ^ 2 + 2 * d2u_hi + 4) ≤ -y2 * B := by
    have hm := mul_le_mul hy2_b2 hB_b2 hB_nn (pow_nonneg hyh_hi_nn 4)
    linarith only [hm]
  have hb_hi : -y2 * B ≤ -yh_lo ^ 4 * ((19744 / 1000000 : ℝ) ^ 2 + 2 * d2u_lo + 4) := by
    have hm := mul_le_mul hy2_b1 hB_b1 (by linarith only [hB_lo_pos]) hy2_nn
    linarith only [hm]
  have hb_neg : -yh_lo ^ 4 * ((19744 / 1000000 : ℝ) ^ 2 + 2 * d2u_lo + 4) < 0 := by
    have h4 : 0 < yh_lo ^ 4 := pow_pos hyh_pos 4
    nlinarith only [h4, hB_lo_pos]
  have hC_lo_pos : 0 < -(8 / 100 : ℝ) *
      ((19745 / 1000000 : ℝ) * (141422 / 100000) - 141421 / 100000) := by
    norm_num
  have hC_nn : 0 ≤ C := hC_lo_pos.le.trans hC_b1
  have hy_nn : 0 ≤ y := (sq_nonneg yh_lo).trans hy_b1
  have hc_lo : yh_lo ^ 2 * (-(8 / 100 : ℝ) *
      ((19745 / 1000000 : ℝ) * (141422 / 100000) - 141421 / 100000)) ≤ y * C :=
    mul_le_mul hy_b1 hC_b1 hC_lo_pos.le hy_nn
  have hc_hi : y * C ≤ yh_hi ^ 2 * (-(8 / 100 : ℝ) *
      ((19744 / 1000000 : ℝ) * (141421 / 200000) - 141422 / 100000)) :=
    mul_le_mul hy_b2 hC_b2 hC_nn (sq_nonneg yh_hi)
  have hc_pos : 0 < yh_lo ^ 2 * (-(8 / 100 : ℝ) *
      ((19745 / 1000000 : ℝ) * (141422 / 100000) - 141421 / 100000)) :=
    mul_pos (sq_pos_of_pos hyh_pos) hC_lo_pos
  have hd_lo :
      (1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_lo ^ 2 ≤ (1 / 625 : ℝ) * (1 / 2) + (7 / 24 : ℝ) * y := by
    linarith only [hy_b1]
  have hd_hi :
      (1 / 625 : ℝ) * (1 / 2) + (7 / 24 : ℝ) * y ≤ (1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_hi ^ 2 := by
    linarith only [hy_b2]
  have hd_pos : 0 < (1 / 1250 : ℝ) + (7 / 24 : ℝ) * yh_lo ^ 2 := by positivity
  exact discr_bounds_of_c_pos ha_lo ha_hi ha_neg hb_lo hb_hi hb_neg
    hc_lo hc_hi hc_pos hd_lo hd_hi hd_pos

end Papers.arxiv_2601_10736.Dynamics

end
