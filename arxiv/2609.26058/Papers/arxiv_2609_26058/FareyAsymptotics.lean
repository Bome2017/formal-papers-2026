module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.GaugeSetup

import Papers.arxiv_2609_26058.PolygonCriterion
import Papers.arxiv_2609_26058.ModulusBound
import Papers.arxiv_2609_26058.FareyRefinement
import Papers.arxiv_2609_26058.KarpelevicTheorem
import Papers.arxiv_2609_26058.UniformAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Farey Asymptotics and Vertex Complexity

Formalization of the complexity and asymptotic consequences (`cor:complexity-asymptotic`,
`eq:badly-approximable-loss`, `eq:uniform-relative-loss`, `eq:uniform-vertex-budget`) from
*A proof of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* **Rational vs. irrational characterization**: `candidateModulus_eq_one_iff_den_le`,
  `radialMax_eq_one_iff_den_le`, `candidateModulus_lt_one_of_irrational`, and
  `radialMax_lt_one_of_irrational`.
* **Badly approximable loss rates (`eq:badly-approximable-loss`)**:
  `badlyApproximable_radius_gap_asymptotic`, `badlyApproximable_radialMax_gap_asymptotic`, and
  `badlyApproximable_contraction_loss_asymptotic`.
* **Uniform relative loss (`eq:uniform-relative-loss`)**: `uniform_relative_loss_eq` and
  `uniform_relative_loss_tendsto`.
* **Vertex budgets (`eq:uniform-vertex-budget`)**: `vertexBudgetAngle`, `vertexBudgetUnif`,
  `exists_polygon_accuracy_iff`, `vertexBudget_rho_independent`,
  `vertexBudgetAngle_tendsto_atTop_of_irrational`, `badlyApproximable_vertexBudget_asymptotic`,
  `vertexBudgetUnif_eq`, and `vertexBudgetUnif_tendsto`.
* **Non-vacuity witness**: `fareyAsymptotics_nonvacuity_witness` at $x = \sqrt{2} - 1$.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2609_26058

open scoped Pointwise Topology

/-! ### Helper Lemmas -/

private lemma two_pi_mul_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * Real.pi * x ∈ Set.Icc 0 Real.pi :=
  ⟨mul_nonneg Real.two_pi_pos.le hx0, by nlinarith [Real.pi_pos]⟩

private lemma cos_pi_div_pos_four_le {N : ℕ} (hN : 4 ≤ N) :
    0 < Real.cos (Real.pi / N) := by
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hpos : 0 < Real.pi / N := div_pos hpi (by positivity)
  have hlt : Real.pi / N < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩

private lemma one_half_le_cos_pi_div {N : ℕ} (hN : 4 ≤ N) :
    (1 / 2 : ℝ) ≤ Real.cos (Real.pi / N) := by
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hle : Real.pi / N ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcos := Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ hle
  rwa [Real.cos_pi_div_three] at hcos

private lemma one_half_le_candidateModulus {N : ℕ} (hN : 4 ≤ N) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) : (1 / 2 : ℝ) ≤ candidateModulus N θ := by
  have hcos := cos_pi_div_le_radialMax (by omega : 3 ≤ N) θ
  rw [radialMax_eq_candidateModulus hN hθ] at hcos
  exact (one_half_le_cos_pi_div hN).trans hcos

private lemma candidateModulus_lt_one_of_not_mem_fareyPos {N : ℕ} (hN : 4 ≤ N) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hnot : ∀ r ∈ fareyPos N, (r : ℝ) ≠ x) :
    candidateModulus N (2 * Real.pi * x) < 1 := by
  have hleft := isConsecutiveFareyPos_fareyLeftEndpoint (by omega) hx0 hx1 hnot
  dsimp only at hleft
  have hx_div : (2 * Real.pi * x) / (2 * Real.pi) = x := by
    field_simp [Real.two_pi_pos.ne']
  have hmod := candidateModulus_eq_of_between (by omega) hleft.1
    (by rw [hx_div]; exact hleft.2.1) (by rw [hx_div]; exact hleft.2.2)
  rw [hx_div] at hmod
  have hspec := orientFareyPair_spec (by omega) hleft.1 hleft.2.1 hleft.2.2
  have hbud := angle_budget (by omega) hleft.1 hleft.2.1 hleft.2.2
  dsimp only at hmod hspec hbud
  rcases hspec with ⟨hq, hqs, _, _, _, _, _, _, _, _, _, _, hm, _⟩
  rcases hbud with ⟨_, _, _, hA, hB, hAB, _, _⟩
  rw [hmod]
  exact (candidateRoot_mem_Ioo hq (lt_trans hq hqs) hm hA hB hAB).2

private lemma tendsto_sin_div_nhdsNE :
    Filter.Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
  have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at hd
  exact hd.congr fun u ↦ by rw [inv_mul_eq_div]

private lemma tendsto_inv_cos_sub_one_atTop :
    Filter.Tendsto (fun N : ℕ ↦ 1 / Real.cos (Real.pi / (N : ℝ)) - 1) Filter.atTop (𝓝 0) := by
  have h0 : Filter.Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcos : Filter.Tendsto (fun N : ℕ ↦ Real.cos (Real.pi / (N : ℝ))) Filter.atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.cos_zero] using
      (Real.continuous_cos.continuousAt.tendsto.comp h0)
  have hres := (tendsto_const_nhds (x := (1 : ℝ))).div hcos one_ne_zero |>.sub_const (1 : ℝ)
  simpa using hres

/-! ### Rational vs. Irrational Characterization -/

/-- For `N ≥ 4` and rational `x ∈ [0, 1/2]`, `candidateModulus N (2π x) = 1` if and only if
`x.den ≤ N`. -/
theorem candidateModulus_eq_one_iff_den_le {N : ℕ} (hN : 4 ≤ N) {x : ℚ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    candidateModulus N (2 * Real.pi * (x : ℝ)) = 1 ↔ x.den ≤ N := by
  have hx0R : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hx1R : (x : ℝ) ≤ 1 / 2 := by
    have h : (x : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hx1
    simpa [Rat.cast_div] using h
  have hθ := two_pi_mul_mem_Icc hx0R hx1R
  constructor
  · intro h1
    by_contra hnot
    have hdisj : ∀ r ∈ fareyPos N, (r : ℝ) ≠ (x : ℝ) := by
      intro r hr hrx
      have hrxQ : r = x := Rat.cast_inj.mp hrx
      have hden := (Rat.mem_fareyFinset.mp (mem_fareyPos_iff.mp hr).1).2
      rw [hrxQ] at hden
      exact hnot hden
    have hlt := candidateModulus_lt_one_of_not_mem_fareyPos hN hx0R hx1R hdisj
    linarith
  · intro hden
    have hx_mem : x ∈ fareyPos N :=
      mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr ⟨⟨hx0, hx1.trans (by norm_num)⟩, hden⟩, hx1⟩
    exact candidateModulus_eq_one_of_mem hθ.1 hθ.2 hx_mem
      (by field_simp [Real.two_pi_pos.ne'])

/-- For `N ≥ 4` and rational `x ∈ [0, 1/2]`, `radialMax N (2π x) = 1` if and only if
`x.den ≤ N`. -/
theorem radialMax_eq_one_iff_den_le {N : ℕ} (hN : 4 ≤ N) {x : ℚ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    radialMax N (2 * Real.pi * (x : ℝ)) = 1 ↔ x.den ≤ N := by
  have hx0R : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hx1R : (x : ℝ) ≤ 1 / 2 := by
    have h : (x : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hx1
    simpa [Rat.cast_div] using h
  rw [radialMax_eq_candidateModulus hN (two_pi_mul_mem_Icc hx0R hx1R)]
  exact candidateModulus_eq_one_iff_den_le hN hx0 hx1

/-- For `N ≥ 4` and irrational `x ∈ [0, 1/2]`, `candidateModulus N (2π x) < 1`. -/
theorem candidateModulus_lt_one_of_irrational {N : ℕ} (hN : 4 ≤ N) {x : ℝ}
    (hx : Irrational x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    candidateModulus N (2 * Real.pi * x) < 1 :=
  candidateModulus_lt_one_of_not_mem_fareyPos hN hx0 hx1 fun r _ hrx ↦ hx ⟨r, hrx⟩

/-- For `N ≥ 4` and irrational `x ∈ [0, 1/2]`, `radialMax N (2π x) < 1`. -/
theorem radialMax_lt_one_of_irrational {N : ℕ} (hN : 4 ≤ N) {x : ℝ}
    (hx : Irrational x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    radialMax N (2 * Real.pi * x) < 1 := by
  rw [radialMax_eq_candidateModulus hN (two_pi_mul_mem_Icc hx0 hx1)]
  exact candidateModulus_lt_one_of_irrational hN hx hx0 hx1

/-! ### Badly Approximable Loss Rates -/

private lemma one_sub_rat_den_eq (r : ℚ) : (1 - r).den = r.den := by
  rw [show (1 : ℚ) - r = -r + (1 : ℤ) by push_cast; ring, Rat.add_intCast_den, Rat.neg_den]

private lemma rat_div_den_le {p : ℤ} {q : ℕ} (hq : 0 < q) :
    ((p : ℚ) / (q : ℚ)).den ≤ q := by
  have hd : ((p : ℚ) / (q : ℚ)).den ∣ q :=
    Int.ofNat_dvd.mp (by simpa [Rat.divInt_eq_div] using Rat.den_dvd p (q : ℤ))
  exact Nat.le_of_dvd hq hd

private lemma badlyApproximable_leadingTerm_bounds_aux {cx : ℝ}
    (hcx : 0 < cx) {N : ℕ} (hN : 4 ≤ N) {p r : ℤ} {q s : ℕ} {y : ℝ}
    (hq : 0 < q) (hqs : q < s) (hsN : s ≤ N) (hadd : N < q + s)
    (hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    (hy_lo : (p : ℝ) / q < y) (hy_hi : y < (r : ℝ) / s)
    (hm : 1 ≤ arcM N q)
    (hy_ba : ∀ u : ℚ, cx / (u.den : ℝ) ^ 2 ≤ |y - (u : ℝ)|) :
    let m := arcM N q
    let t := fareyIntervalProp p r q s y
    2 * Real.pi ^ 2 * cx ^ 3 / (N : ℝ) ^ 3 ≤ fareyLeadingTerm q s m t ∧
      fareyLeadingTerm q s m t ≤ 16 * Real.pi ^ 2 / (cx * (N : ℝ) ^ 3) := by
  dsimp only
  set m := arcM N q
  set t := fareyIntervalProp p r q s y
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr (lt_trans hq hqs)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hNR : (0 : ℝ) < N := by positivity
  have hpi := Real.pi_pos
  have hp_ba : cx / (q : ℝ) ^ 2 ≤ y - (p : ℝ) / q := by
    have h1 := hy_ba ((p : ℚ) / (q : ℚ))
    have hden_le : (((p : ℚ) / (q : ℚ)).den : ℝ) ≤ q := by
      exact_mod_cast rat_div_den_le hq
    have hden_pos : (0 : ℝ) < ((p : ℚ) / (q : ℚ)).den := by exact_mod_cast Rat.den_pos _
    have hsq_le : (((p : ℚ) / (q : ℚ)).den : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le hden_le 2
    have hdiv_le : cx / (q : ℝ) ^ 2 ≤ cx / (((p : ℚ) / (q : ℚ)).den : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hcx.le (pow_pos hden_pos 2) hsq_le
    have habs : |y - (((p : ℚ) / (q : ℚ) : ℚ) : ℝ)| = y - (p : ℝ) / q := by
      push_cast; exact abs_of_pos (sub_pos.mpr hy_lo)
    linarith only [h1, hdiv_le, habs]
  have hr_ba : cx / (s : ℝ) ^ 2 ≤ (r : ℝ) / s - y := by
    have h1 := hy_ba ((r : ℚ) / (s : ℚ))
    have hden_le : (((r : ℚ) / (s : ℚ)).den : ℝ) ≤ s := by
      exact_mod_cast rat_div_den_le (lt_trans hq hqs)
    have hden_pos : (0 : ℝ) < ((r : ℚ) / (s : ℚ)).den := by exact_mod_cast Rat.den_pos _
    have hsq_le : (((r : ℚ) / (s : ℚ)).den : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le hden_le 2
    have hdiv_le : cx / (s : ℝ) ^ 2 ≤ cx / (((r : ℚ) / (s : ℚ)).den : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hcx.le (pow_pos hden_pos 2) hsq_le
    have habs : |y - (((r : ℚ) / (s : ℚ) : ℚ) : ℝ)| = (r : ℝ) / s - y := by
      push_cast; rw [abs_sub_comm]; exact abs_of_pos (sub_pos.mpr hy_hi)
    linarith only [h1, hdiv_le, habs]
  have hdetR : (r : ℝ) * q - (p : ℝ) * s = 1 := by exact_mod_cast hdet
  have hgap : (r : ℝ) / s - (p : ℝ) / q = 1 / ((q : ℝ) * s) := by
    field_simp; linarith only [hdetR]
  have hgap_pos : 0 < (r : ℝ) / s - (p : ℝ) / q := by rw [hgap]; positivity
  have ht_eq : t = (y - (p : ℝ) / q) / ((r : ℝ) / s - (p : ℝ) / q) :=
    fareyIntervalProp_eq_div hq (lt_trans hq hqs) hdet y
  have ht_mem : t ∈ Set.Ioo 0 1 := by
    rw [ht_eq]
    exact ⟨div_pos (sub_pos.mpr hy_lo) hgap_pos,
      (div_lt_one hgap_pos).mpr (by linarith only [hy_hi])⟩
  have ht0 : 0 < t := ht_mem.1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_mem.2
  have ht_mul : t = (q : ℝ) * s * (y - (p : ℝ) / q) := by
    rw [ht_eq, hgap]; field_simp
  have h1t_mul : 1 - t = (q : ℝ) * s * ((r : ℝ) / s - y) := by
    rw [ht_mul]; field_simp; linarith only [hdetR]
  have ht_lb_sq : cx * s / q ≤ t := by
    rw [ht_mul]
    calc cx * s / q = (q : ℝ) * s * (cx / (q : ℝ) ^ 2) := by field_simp
      _ ≤ (q : ℝ) * s * (y - (p : ℝ) / q) := mul_le_mul_of_nonneg_left hp_ba (by positivity)
  have h1t_lb_sq : cx * q / s ≤ 1 - t := by
    rw [h1t_mul]
    calc cx * q / s = (q : ℝ) * s * (cx / (s : ℝ) ^ 2) := by field_simp
      _ ≤ (q : ℝ) * s * ((r : ℝ) / s - y) := mul_le_mul_of_nonneg_left hr_ba (by positivity)
  have hqsR : (q : ℝ) < s := by exact_mod_cast hqs
  have hsN_R : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hq_lb_s : cx * s ≤ q := (div_le_one hqR).mp (ht_lb_sq.trans ht_mem.2.le)
  have ht_lb : cx ≤ t := by
    have h1 : 1 ≤ (s : ℝ) / q := (one_le_div hqR).mpr hqsR.le
    calc cx = cx * 1 := (mul_one cx).symm
      _ ≤ cx * ((s : ℝ) / q) := mul_le_mul_of_nonneg_left h1 hcx.le
      _ = cx * s / q := by ring
      _ ≤ t := ht_lb_sq
  have h1t_lb : cx ^ 2 ≤ 1 - t := by
    have h1 : cx ≤ (q : ℝ) / s := (le_div_iff₀ hsR).mpr hq_lb_s
    calc cx ^ 2 = cx * cx := sq cx
      _ ≤ cx * ((q : ℝ) / s) := mul_le_mul_of_nonneg_left h1 hcx.le
      _ = cx * q / s := by ring
      _ ≤ 1 - t := h1t_lb_sq
  have ht1t_lb : cx ^ 3 ≤ t * (1 - t) := by
    calc cx ^ 3 = cx * cx ^ 2 := by ring
      _ ≤ t * (1 - t) := mul_le_mul ht_lb h1t_lb (by positivity) ht_mem.1.le
  have ht1t_ub : t * (1 - t) ≤ 1 := by
    have : t * (1 - t) ≤ 1 * 1 :=
      mul_le_mul ht_mem.2.le (by linarith only [ht_mem.1]) h1t_pos.le zero_le_one
    linarith only [this]
  have hN_lt_2s : (N : ℝ) / 2 < s := by
    have : N < 2 * s := by omega
    have : (N : ℝ) < 2 * (s : ℝ) := by exact_mod_cast this
    linarith only [this]
  have hm_eq : m = N / q := arcM_def N q
  have hmq_le : (m : ℝ) * q ≤ N := by
    have : m * q ≤ N := by rw [hm_eq]; exact Nat.div_mul_le_self N q
    exact_mod_cast this
  have hN_lt_2mq : (N : ℝ) / 2 < (m : ℝ) * q := by
    have h1 : N < (m + 1) * q := by
      rw [hm_eq, add_mul, one_mul, mul_comm (N / q) q]
      have hdiv := Nat.div_add_mod N q
      have hmod := Nat.mod_lt N hq
      omega
    have h2 : N < 2 * m * q := by
      have : (m + 1) * q ≤ 2 * m * q := Nat.mul_le_mul_right q (by omega)
      omega
    have h2R : (N : ℝ) < 2 * (m : ℝ) * q := by exact_mod_cast h2
    linarith only [h2R]
  have hqs_lb : cx / 4 * (N : ℝ) ^ 2 ≤ (q : ℝ) * s := by
    have hmul1 : cx * ((N : ℝ) / 2) ≤ cx * s := mul_le_mul_of_nonneg_left hN_lt_2s.le hcx.le
    have hq_lb : cx / 2 * (N : ℝ) ≤ q := by linarith only [hmul1, hq_lb_s]
    have hmul2 : (cx / 2 * (N : ℝ)) * ((N : ℝ) / 2) ≤ (q : ℝ) * s :=
      mul_le_mul hq_lb hN_lt_2s.le (by positivity) (by positivity)
    linarith only [hmul2]
  have hqs_ub : (q : ℝ) * s ≤ (N : ℝ) ^ 2 := by
    have hqN : (q : ℝ) ≤ N := le_trans hqsR.le hsN_R
    have h := mul_le_mul hqN hsN_R hsR.le hNR.le
    linarith only [h]
  have hsum_lb : 1 / (N : ℝ) ≤ t / s + (1 - t) / ((m : ℝ) * q) := by
    have h1 : t / (N : ℝ) ≤ t / s := div_le_div_of_nonneg_left ht_mem.1.le hsR hsN_R
    have h2 : (1 - t) / (N : ℝ) ≤ (1 - t) / ((m : ℝ) * q) :=
      div_le_div_of_nonneg_left h1t_pos.le (by positivity) hmq_le
    linarith only [h1, h2,
      show t / (N : ℝ) + (1 - t) / (N : ℝ) = 1 / (N : ℝ) by field_simp; ring]
  have hsum_ub : t / s + (1 - t) / ((m : ℝ) * q) ≤ 2 / (N : ℝ) := by
    have h1 : t / s ≤ t / ((N : ℝ) / 2) :=
      div_le_div_of_nonneg_left ht_mem.1.le (by positivity) hN_lt_2s.le
    have h2 : (1 - t) / ((m : ℝ) * q) ≤ (1 - t) / ((N : ℝ) / 2) :=
      div_le_div_of_nonneg_left h1t_pos.le (by positivity) hN_lt_2mq.le
    linarith only [h1, h2,
      show t / ((N : ℝ) / 2) + (1 - t) / ((N : ℝ) / 2) = 2 / (N : ℝ) by field_simp; ring]
  rw [fareyLeadingTerm_def]
  constructor
  · have hA_lb : 2 * Real.pi ^ 2 * cx ^ 3 / (N : ℝ) ^ 2 ≤
        2 * Real.pi ^ 2 * t * (1 - t) / ((q : ℝ) * s) := by
      have hnum : 2 * Real.pi ^ 2 * cx ^ 3 ≤ 2 * Real.pi ^ 2 * t * (1 - t) := by
        have h := mul_le_mul_of_nonneg_left ht1t_lb (by positivity : 0 ≤ 2 * Real.pi ^ 2)
        linarith only [h]
      exact div_le_div₀ (by positivity) hnum (by positivity) hqs_ub
    calc 2 * Real.pi ^ 2 * cx ^ 3 / (N : ℝ) ^ 3
        = (2 * Real.pi ^ 2 * cx ^ 3 / (N : ℝ) ^ 2) * (1 / (N : ℝ)) := by ring
      _ ≤ (2 * Real.pi ^ 2 * t * (1 - t) / ((q : ℝ) * s)) *
            (t / s + (1 - t) / ((m : ℝ) * q)) :=
          mul_le_mul hA_lb hsum_lb (by positivity) (by positivity)
  · have hA_ub : 2 * Real.pi ^ 2 * t * (1 - t) / ((q : ℝ) * s) ≤
        8 * Real.pi ^ 2 / (cx * (N : ℝ) ^ 2) := by
      have hnum : 2 * Real.pi ^ 2 * t * (1 - t) ≤ 2 * Real.pi ^ 2 := by
        have h := mul_le_mul_of_nonneg_left ht1t_ub (by positivity : 0 ≤ 2 * Real.pi ^ 2)
        linarith only [h]
      calc 2 * Real.pi ^ 2 * t * (1 - t) / ((q : ℝ) * s)
          ≤ 2 * Real.pi ^ 2 / (cx / 4 * (N : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hqs_lb
        _ = 8 * Real.pi ^ 2 / (cx * (N : ℝ) ^ 2) := by ring
    calc (2 * Real.pi ^ 2 * t * (1 - t) / ((q : ℝ) * s)) *
          (t / s + (1 - t) / ((m : ℝ) * q))
        ≤ (8 * Real.pi ^ 2 / (cx * (N : ℝ) ^ 2)) * (2 / (N : ℝ)) :=
          mul_le_mul hA_ub hsum_ub (by positivity) (by positivity)
      _ = 16 * Real.pi ^ 2 / (cx * (N : ℝ) ^ 3) := by ring

private lemma badlyApproximable_leadingTerm_bounds {x cx : ℝ}
    (hcx : 0 < cx) (hba : ∀ r : ℚ, cx / (r.den : ℝ) ^ 2 ≤ |x - (r : ℝ)|)
    {N : ℕ} (hN : 4 ≤ N) (hnot : ∀ r ∈ fareyPos N, (r : ℝ) ≠ x)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    let f := fareyLeftEndpoint N x
    let g := Rat.fareySucc N f
    let d := orientFareyPair f g x
    let p := d.1; let q := d.2.1; let r := d.2.2.1; let s := d.2.2.2.1; let y := d.2.2.2.2
    let m := arcM N q
    let t := fareyIntervalProp p r q s y
    2 * Real.pi ^ 2 * cx ^ 3 / (N : ℝ) ^ 3 ≤ fareyLeadingTerm q s m t ∧
      fareyLeadingTerm q s m t ≤ 16 * Real.pi ^ 2 / (cx * (N : ℝ) ^ 3) := by
  dsimp only
  have hcons := isConsecutiveFareyPos_fareyLeftEndpoint (by omega) hx0 hx1 hnot
  dsimp only at hcons
  have hspec := orientFareyPair_spec (by omega) hcons.1 hcons.2.1 hcons.2.2
  dsimp only at hspec
  rcases hspec with ⟨hq, hqs, hsN, hadd, _, hdet, hy_lo, hy_hi, _, _, _, _, hm, _⟩
  have hy_ba : ∀ u : ℚ, cx / (u.den : ℝ) ^ 2 ≤
      |(orientFareyPair (fareyLeftEndpoint N x)
        (Rat.fareySucc N (fareyLeftEndpoint N x)) x).2.2.2.2 - (u : ℝ)| := by
    intro u
    by_cases hle :
        (fareyLeftEndpoint N x).den ≤ (Rat.fareySucc N (fareyLeftEndpoint N x)).den
    · rw [orientFareyPair_of_le hle]
      exact hba u
    · rw [orientFareyPair_of_lt (lt_of_not_ge hle)]
      have h1 := hba (1 - u)
      rw [one_sub_rat_den_eq, Rat.cast_sub, Rat.cast_one] at h1
      rwa [show 1 - x - (u : ℝ) = -(x - (1 - (u : ℝ))) by ring, abs_neg]
  exact badlyApproximable_leadingTerm_bounds_aux hcx hN hq hqs hsN hadd hdet hy_lo hy_hi hm hy_ba

/-- For a badly approximable `x ∈ [0, 1/2]`, `1 - candidateModulus N (2π x)` is bounded above and
below by positive constant multiples of `N ^ (-3)`. -/
theorem badlyApproximable_radius_gap_asymptotic {x : ℝ}
    (hx : TauCeti.BadlyApproximable x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 4 ≤ N →
      c₁ / (N : ℝ) ^ 3 ≤ 1 - candidateModulus N (2 * Real.pi * x) ∧
        1 - candidateModulus N (2 * Real.pi * x) ≤ c₂ / (N : ℝ) ^ 3 := by
  obtain ⟨cx, hcx, hba⟩ := TauCeti.badlyApproximable_iff_forall_ratCast.mp hx
  obtain ⟨C, hC_pos, hunif⟩ := uniform_farey_asymptotic
  have hirr : Irrational x := hx.irrational
  have hnot_mem : ∀ N : ℕ, ∀ r ∈ fareyPos N, (r : ℝ) ≠ x := fun N r _ hrx ↦ hirr ⟨r, hrx⟩
  let a₁ : ℝ := Real.pi ^ 2 * cx ^ 3
  let a₂ : ℝ := 24 * Real.pi ^ 2 / cx
  have ha₁_pos : 0 < a₁ := by positivity
  have ha₂_pos : 0 < a₂ := by positivity
  let N₀ : ℕ := max 4 (⌈Real.sqrt (2 * C)⌉₊ + 1)
  have hN₀_4 : 4 ≤ N₀ := le_max_left 4 _
  have hlarge : ∀ N : ℕ, N₀ ≤ N →
      a₁ / (N : ℝ) ^ 3 ≤ 1 - candidateModulus N (2 * Real.pi * x) ∧
        1 - candidateModulus N (2 * Real.pi * x) ≤ a₂ / (N : ℝ) ^ 3 := by
    intro N hN
    have hN4 : 4 ≤ N := hN₀_4.trans hN
    have hcons := isConsecutiveFareyPos_fareyLeftEndpoint (by omega) hx0 hx1 (hnot_mem N)
    dsimp only at hcons
    have hx_div : 2 * Real.pi * x / (2 * Real.pi) = x := by field_simp [Real.two_pi_pos.ne']
    have hb := hunif N hN4 (fareyLeftEndpoint N x) (Rat.fareySucc N (fareyLeftEndpoint N x))
      hcons.1 (2 * Real.pi * x) (by rw [hx_div]; exact hcons.2.1) (by rw [hx_div]; exact hcons.2.2)
    dsimp only at hb
    rw [hx_div] at hb
    have hC_half : C / (N : ℝ) ^ 2 ≤ 1 / 2 := by
      have hlt : Real.sqrt (2 * C) < (N : ℝ) := by
        have h1 : Real.sqrt (2 * C) < (⌈Real.sqrt (2 * C)⌉₊ + 1 : ℕ) := by
          push_cast; linarith [Nat.le_ceil (Real.sqrt (2 * C))]
        have h2 : (⌈Real.sqrt (2 * C)⌉₊ + 1 : ℕ) ≤ N := le_trans (le_max_right 4 _) hN
        exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
      have hsq : 2 * C < (N : ℝ) ^ 2 := by
        have h0 := Real.sqrt_nonneg (2 * C)
        have hm := mul_self_lt_mul_self h0 hlt
        rwa [Real.mul_self_sqrt (by positivity), ← sq] at hm
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hsq]
    have hrel := abs_le.mp (hb.trans hC_half)
    have hL_bd := badlyApproximable_leadingTerm_bounds hcx hba hN4 (hnot_mem N) hx0 hx1
    dsimp only at hL_bd
    let d := orientFareyPair (fareyLeftEndpoint N x)
      (Rat.fareySucc N (fareyLeftEndpoint N x)) x
    let L : ℝ := fareyLeadingTerm d.2.1 d.2.2.2.1 (arcM N d.2.1)
      (fareyIntervalProp d.1 d.2.2.1 d.2.1 d.2.2.2.1 d.2.2.2.2)
    change |(1 - candidateModulus N (2 * Real.pi * x)) / L - 1| ≤ C / (N : ℝ) ^ 2 at hb
    change -(1 / 2 : ℝ) ≤ (1 - candidateModulus N (2 * Real.pi * x)) / L - 1 ∧
      (1 - candidateModulus N (2 * Real.pi * x)) / L - 1 ≤ 1 / 2 at hrel
    change 2 * Real.pi ^ 2 * cx ^ 3 / (N : ℝ) ^ 3 ≤ L ∧
      L ≤ 16 * Real.pi ^ 2 / (cx * (N : ℝ) ^ 3) at hL_bd
    have hNR_pos : (0 : ℝ) < N := by positivity
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_bd.1
    have hgap_lo : (1 / 2 : ℝ) * L ≤ 1 - candidateModulus N (2 * Real.pi * x) := by
      have h1 := mul_le_mul_of_nonneg_right
        (by linarith only [hrel.1] : (1 / 2 : ℝ) ≤ (1 - candidateModulus N (2 * Real.pi * x)) / L)
        hL_pos.le
      rwa [div_mul_cancel₀ _ hL_pos.ne'] at h1
    have hgap_hi : 1 - candidateModulus N (2 * Real.pi * x) ≤ (3 / 2 : ℝ) * L := by
      have h1 := mul_le_mul_of_nonneg_right
        (by linarith only [hrel.2] : (1 - candidateModulus N (2 * Real.pi * x)) / L ≤ 3 / 2)
        hL_pos.le
      rwa [div_mul_cancel₀ _ hL_pos.ne'] at h1
    constructor
    · calc a₁ / (N : ℝ) ^ 3
          = (1 / 2 : ℝ) * (2 * Real.pi ^ 2 * cx ^ 3 / (N : ℝ) ^ 3) := by dsimp only [a₁]; ring
        _ ≤ (1 / 2 : ℝ) * L := mul_le_mul_of_nonneg_left hL_bd.1 (by norm_num)
        _ ≤ 1 - candidateModulus N (2 * Real.pi * x) := hgap_lo
    · calc 1 - candidateModulus N (2 * Real.pi * x)
          ≤ (3 / 2 : ℝ) * L := hgap_hi
        _ ≤ (3 / 2 : ℝ) * (16 * Real.pi ^ 2 / (cx * (N : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hL_bd.2 (by norm_num)
        _ = a₂ / (N : ℝ) ^ 3 := by dsimp only [a₂]; ring
  let S : Finset ℕ := Finset.Icc 4 N₀
  have h4S : 4 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, hN₀_4⟩
  have hS_ne : S.Nonempty := ⟨4, h4S⟩
  let g : ℕ → ℝ := fun N ↦ (N : ℝ) ^ 3 * (1 - candidateModulus N (2 * Real.pi * x))
  have hg_pos : ∀ N ∈ S, 0 < g N := fun N hNS ↦ by
    have hN4 : 4 ≤ N := (Finset.mem_Icc.mp hNS).1
    have hlt := candidateModulus_lt_one_of_irrational hN4 hirr hx0 hx1
    have hN_pos : (0 : ℝ) < N := by positivity
    exact mul_pos (by positivity) (sub_pos.mpr hlt)
  let b₁ : ℝ := S.inf' hS_ne g
  let b₂ : ℝ := S.sup' hS_ne g
  have hb₁_pos : 0 < b₁ := (Finset.lt_inf'_iff hS_ne).mpr hg_pos
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le (hg_pos 4 h4S) (Finset.le_sup' g h4S)
  refine ⟨min a₁ b₁, max a₂ b₂, lt_min ha₁_pos hb₁_pos, lt_max_of_lt_left ha₂_pos, fun N hN ↦ ?_⟩
  by_cases hle : N ≤ N₀
  · have hNS : N ∈ S := Finset.mem_Icc.mpr ⟨hN, hle⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
    have hlo : b₁ ≤ g N := Finset.inf'_le g hNS
    have hhi : g N ≤ b₂ := Finset.le_sup' g hNS
    constructor
    · calc min a₁ b₁ / (N : ℝ) ^ 3
          ≤ b₁ / (N : ℝ) ^ 3 := div_le_div_of_nonneg_right (min_le_right _ _) hN_pos.le
        _ ≤ g N / (N : ℝ) ^ 3 := div_le_div_of_nonneg_right hlo hN_pos.le
        _ = 1 - candidateModulus N (2 * Real.pi * x) := by dsimp only [g]; field_simp
    · calc 1 - candidateModulus N (2 * Real.pi * x)
          = g N / (N : ℝ) ^ 3 := by dsimp only [g]; field_simp
        _ ≤ b₂ / (N : ℝ) ^ 3 := div_le_div_of_nonneg_right hhi hN_pos.le
        _ ≤ max a₂ b₂ / (N : ℝ) ^ 3 := div_le_div_of_nonneg_right (le_max_right _ _) hN_pos.le
  · obtain ⟨hlo, hhi⟩ := hlarge N (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
    exact ⟨(div_le_div_of_nonneg_right (min_le_left a₁ b₁) hN_pos.le).trans hlo,
      hhi.trans (div_le_div_of_nonneg_right (le_max_left a₂ b₂) hN_pos.le)⟩

/-- For a badly approximable `x ∈ [0, 1/2]`, `1 - radialMax N (2π x)` is bounded above and
below by positive constant multiples of `N ^ (-3)`. -/
theorem badlyApproximable_radialMax_gap_asymptotic {x : ℝ}
    (hx : TauCeti.BadlyApproximable x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 4 ≤ N →
      c₁ / (N : ℝ) ^ 3 ≤ 1 - radialMax N (2 * Real.pi * x) ∧
        1 - radialMax N (2 * Real.pi * x) ≤ c₂ / (N : ℝ) ^ 3 := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := badlyApproximable_radius_gap_asymptotic hx hx0 hx1
  refine ⟨c₁, c₂, hc₁, hc₂, fun N hN ↦ ?_⟩
  rw [radialMax_eq_candidateModulus hN (two_pi_mul_mem_Icc hx0 hx1)]
  exact hbd N hN

/-- For `ρ > 0` and badly approximable `x ∈ [0, 1/2]`, the relative contraction excess
`optimalContractionFactor N ρ (2π x) / ρ - 1` is bounded above and below by positive constant
multiples of `N ^ (-3)`. -/
theorem badlyApproximable_contraction_loss_asymptotic {ρ x : ℝ} (hρ : 0 < ρ)
    (hx : TauCeti.BadlyApproximable x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 4 ≤ N →
      c₁ / (N : ℝ) ^ 3 ≤ optimalContractionFactor N ρ (2 * Real.pi * x) / ρ - 1 ∧
        optimalContractionFactor N ρ (2 * Real.pi * x) / ρ - 1 ≤ c₂ / (N : ℝ) ^ 3 := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := badlyApproximable_radius_gap_asymptotic hx hx0 hx1
  refine ⟨c₁, 2 * c₂, hc₁, by positivity, fun N hN ↦ ?_⟩
  have hθ := two_pi_mul_mem_Icc hx0 hx1
  have hopt := (optimalContractionFactor_eq_div_radialMax hN hρ hθ.1 hθ.2).1
  rw [radialMax_eq_candidateModulus hN hθ] at hopt
  have hK_half := one_half_le_candidateModulus hN hθ
  have hK_pos : 0 < candidateModulus N (2 * Real.pi * x) := by linarith
  have hK_le1 := candidateModulus_le_one N (2 * Real.pi * x)
  have heq : optimalContractionFactor N ρ (2 * Real.pi * x) / ρ - 1 =
      (1 - candidateModulus N (2 * Real.pi * x)) / candidateModulus N (2 * Real.pi * x) := by
    rw [hopt]; field_simp
  rw [heq]
  obtain ⟨hlo, hhi⟩ := hbd N hN
  constructor
  · calc c₁ / (N : ℝ) ^ 3
        ≤ 1 - candidateModulus N (2 * Real.pi * x) := hlo
      _ = (1 - candidateModulus N (2 * Real.pi * x)) / 1 := (div_one _).symm
      _ ≤ (1 - candidateModulus N (2 * Real.pi * x)) / candidateModulus N (2 * Real.pi * x) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hK_le1) hK_pos hK_le1
  · calc (1 - candidateModulus N (2 * Real.pi * x)) / candidateModulus N (2 * Real.pi * x)
        ≤ (1 - candidateModulus N (2 * Real.pi * x)) / (1 / 2) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hK_le1) (by norm_num) hK_half
      _ = 2 * (1 - candidateModulus N (2 * Real.pi * x)) := by ring
      _ ≤ 2 * (c₂ / (N : ℝ) ^ 3) := by linarith
      _ = (2 * c₂) / (N : ℝ) ^ 3 := by ring

/-! ### Uniform Relative Contraction Loss -/

/-- For `N ≥ 4` and `ρ > 0`, the maximum relative contraction excess over `θ ∈ [0, π]` equals
`1 / cos (π / N) - 1` (attained at `θ = π / N`). -/
theorem uniform_relative_loss_eq {N : ℕ} (hN : 4 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    IsGreatest
      ((fun θ ↦ optimalContractionFactor N ρ θ / ρ - 1) '' Set.Icc 0 Real.pi)
      (1 / Real.cos (Real.pi / N) - 1) ∧
    sSup ((fun θ ↦ optimalContractionFactor N ρ θ / ρ - 1) '' Set.Icc 0 Real.pi) =
      1 / Real.cos (Real.pi / N) - 1 := by
  have hcos_pos := cos_pi_div_pos_four_le hN
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hθ₀ : Real.pi / N ∈ Set.Icc 0 Real.pi :=
    ⟨div_nonneg Real.pi_pos.le (by positivity),
      div_le_self Real.pi_pos.le (by linarith)⟩
  have hmem : 1 / Real.cos (Real.pi / N) - 1 ∈
      (fun θ ↦ optimalContractionFactor N ρ θ / ρ - 1) '' Set.Icc 0 Real.pi := by
    refine ⟨Real.pi / N, hθ₀, ?_⟩
    dsimp only
    rw [(optimalContractionFactor_eq_div_radialMax hN hρ hθ₀.1 hθ₀.2).1,
      radialMax_eq_candidateModulus hN hθ₀, candidateModulus_pi_div hN]
    field_simp
  have hgreat : IsGreatest
      ((fun θ ↦ optimalContractionFactor N ρ θ / ρ - 1) '' Set.Icc 0 Real.pi)
      (1 / Real.cos (Real.pi / N) - 1) := by
    refine ⟨hmem, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    dsimp only
    rw [(optimalContractionFactor_eq_div_radialMax hN hρ hθ.1 hθ.2).1]
    have hcos_le : Real.cos (Real.pi / N) ≤ radialMax N θ := cos_pi_div_le_radialMax (by omega) θ
    have hdiv : ρ / radialMax N θ / ρ = 1 / radialMax N θ := by field_simp
    rw [hdiv]
    exact sub_le_sub_right (div_le_div_of_nonneg_left zero_le_one hcos_pos hcos_le) 1
  exact ⟨hgreat, hgreat.csSup_eq⟩

/-- Asymptotic equivalence `1 / cos (π / N) - 1 ~ π ^ 2 / (2 N ^ 2)` as `N → ∞`. -/
theorem uniform_relative_loss_tendsto :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 / Real.cos (Real.pi / (N : ℝ)) - 1) / (Real.pi ^ 2 / (2 * (N : ℝ) ^ 2)))
      Filter.atTop (𝓝 1) := by
  have hhalf_tend : Filter.Tendsto (fun N : ℕ ↦ Real.pi / (2 * (N : ℝ))) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hhalf_ne : ∀ᶠ N : ℕ in Filter.atTop, Real.pi / (2 * (N : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  have hsinc : Filter.Tendsto
      (fun N : ℕ ↦ Real.sin (Real.pi / (2 * (N : ℝ))) / (Real.pi / (2 * (N : ℝ))))
      Filter.atTop (𝓝 1) :=
    tendsto_sin_div_nhdsNE.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhalf_tend hhalf_ne)
  have hcos_tend : Filter.Tendsto (fun N : ℕ ↦ Real.cos (Real.pi / (N : ℝ)))
      Filter.atTop (𝓝 1) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.cos_zero] using
      (Real.continuous_cos.continuousAt.tendsto.comp h0)
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ (Real.sin (Real.pi / (2 * (N : ℝ))) / (Real.pi / (2 * (N : ℝ)))) ^ 2 /
        Real.cos (Real.pi / (N : ℝ)))
      Filter.atTop (𝓝 1) := by
    simpa [Pi.div_def, Pi.pow_def] using (hsinc.pow 2).div hcos_tend one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with N hN
  have hcos_pos := cos_pi_div_pos_four_le hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hpi := Real.pi_pos
  have hsub : 1 - Real.cos (Real.pi / (N : ℝ)) =
      2 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := by
    have hc := Real.cos_two_mul (Real.pi / (2 * (N : ℝ)))
    have hs := Real.sin_sq_add_cos_sq (Real.pi / (2 * (N : ℝ)))
    rw [show 2 * (Real.pi / (2 * (N : ℝ))) = Real.pi / (N : ℝ) by ring] at hc
    linarith
  calc (Real.sin (Real.pi / (2 * (N : ℝ))) / (Real.pi / (2 * (N : ℝ)))) ^ 2 /
        Real.cos (Real.pi / (N : ℝ))
      = (2 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 / Real.cos (Real.pi / (N : ℝ))) /
          (Real.pi ^ 2 / (2 * (N : ℝ) ^ 2)) := by
        field_simp [hcos_pos.ne', hN_pos.ne', hpi.ne']
    _ = (1 / Real.cos (Real.pi / (N : ℝ)) - 1) / (Real.pi ^ 2 / (2 * (N : ℝ) ^ 2)) := by
        rw [← hsub, show (1 - Real.cos (Real.pi / (N : ℝ))) / Real.cos (Real.pi / (N : ℝ)) =
          1 / Real.cos (Real.pi / (N : ℝ)) - 1 by field_simp [hcos_pos.ne']]

/-! ### Required Vertex Counts (`cor:complexity-asymptotic`, `eq:uniform-vertex-budget`) -/

/-- Minimum vertex count `N ≥ 4` achieving relative contraction accuracy `≤ ε` at angle `2π x`. -/
noncomputable def vertexBudgetAngle (x ε : ℝ) : ℕ :=
  sInf {N : ℕ | 4 ≤ N ∧ 1 / candidateModulus N (2 * Real.pi * x) - 1 ≤ ε}

/-- Definitional unfolding of `vertexBudgetAngle`. -/
theorem vertexBudgetAngle_def (x ε : ℝ) :
    vertexBudgetAngle x ε =
      sInf {N : ℕ | 4 ≤ N ∧ 1 / candidateModulus N (2 * Real.pi * x) - 1 ≤ ε} := by
  rfl

/-- Minimum vertex count `N ≥ 4` guaranteeing relative contraction accuracy `≤ ε` uniformly over
every angle `θ ∈ [0, π]` (with an angle-dependent polygon). -/
noncomputable def vertexBudgetUnif (ε : ℝ) : ℕ :=
  sInf {N : ℕ | 4 ≤ N ∧ ∀ θ ∈ Set.Icc 0 Real.pi, 1 / candidateModulus N θ - 1 ≤ ε}

/-- Definitional unfolding of `vertexBudgetUnif`. -/
theorem vertexBudgetUnif_def (ε : ℝ) :
    vertexBudgetUnif ε =
      sInf {N : ℕ | 4 ≤ N ∧ ∀ θ ∈ Set.Icc 0 Real.pi, 1 / candidateModulus N θ - 1 ≤ ε} := by
  rfl

private lemma exists_unif_vertex_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ θ ∈ Set.Icc 0 Real.pi, 1 / candidateModulus N θ - 1 ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_inv_cos_sub_one_atTop).eventually (ge_mem_nhds hε))
  refine ⟨max 4 N₀, le_max_left 4 N₀, fun θ hθ ↦ ?_⟩
  have hcos_pos := cos_pi_div_pos_four_le (le_max_left 4 N₀)
  have hle : Real.cos (Real.pi / ((max 4 N₀ : ℕ) : ℝ)) ≤
      candidateModulus (max 4 N₀) θ := by
    have h := cos_pi_div_le_radialMax (by omega : 3 ≤ max 4 N₀) θ
    rwa [radialMax_eq_candidateModulus (le_max_left 4 N₀) hθ] at h
  have h1 : 1 / candidateModulus (max 4 N₀) θ - 1 ≤
      1 / Real.cos (Real.pi / ((max 4 N₀ : ℕ) : ℝ)) - 1 :=
    sub_le_sub_right (div_le_div_of_nonneg_left zero_le_one hcos_pos hle) 1
  exact h1.trans (hN₀ (max 4 N₀) (le_max_right 4 N₀))

/-- For `N ≥ 4`, `ρ > 0`, `θ ∈ [0, π]`, and `ε ≥ 0`, there exists an allowed `≤ N`-vertex
polygon achieving gauge contraction factor `(1 + ε) * ρ` at `T_{ρ,θ}` if and only if
`optimalContractionFactor N ρ θ / ρ - 1 ≤ ε`. -/
theorem exists_polygon_accuracy_iff {N : ℕ} (hN : 4 ≤ N) {ρ θ ε : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hε : 0 ≤ ε) :
    (∃ P : Set ℂ, IsAllowedPolygon N P ∧
      ∀ v : ℂ, gauge P (planarRotMul ρ θ v) ≤ (1 + ε) * ρ * gauge P v) ↔
      optimalContractionFactor N ρ θ / ρ - 1 ≤ ε := by
  constructor
  · rintro ⟨P, hP_allow, hP_gauge⟩
    have hγ : 0 < (1 + ε) * ρ := mul_pos (by linarith) hρ
    have hP_parts := (isAllowedPolygon_def N P).mp hP_allow
    have hsub : (planarRotMul ρ θ) '' P ⊆ ((1 + ε) * ρ) • P :=
      (image_subset_smul_iff_gauge_le hP_parts.1 hP_parts.2.2.1 hγ (planarRotMul ρ θ)).mpr
        hP_gauge
    have hopt_le : optimalContractionFactor N ρ θ ≤ (1 + ε) * ρ := by
      rw [optimalContractionFactor_def]
      exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hγ, P, hP_allow, hsub⟩
    rw [sub_le_iff_le_add, div_le_iff₀ hρ]
    linarith
  · intro hle
    obtain ⟨hopt, P, hP_allow, _, hP_gauge⟩ :=
      optimalContractionFactor_eq_div_radialMax hN hρ hθ.1 hθ.2
    have hopt_le : ρ / radialMax N θ ≤ (1 + ε) * ρ := by
      rw [← hopt]
      rw [sub_le_iff_le_add, div_le_iff₀ hρ] at hle
      linarith
    refine ⟨P, hP_allow, fun v ↦ (hP_gauge v).trans ?_⟩
    exact mul_le_mul_of_nonneg_right hopt_le (gauge_nonneg v)

/-- Both the angle-dependent and uniform vertex budgets are independent of the scaling `ρ > 0`. -/
theorem vertexBudget_rho_independent {ρ x : ℝ} (hρ : 0 < ρ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (ε : ℝ) :
    sInf {N : ℕ | 4 ≤ N ∧ optimalContractionFactor N ρ (2 * Real.pi * x) / ρ - 1 ≤ ε} =
        vertexBudgetAngle x ε ∧
      sInf {N : ℕ | 4 ≤ N ∧
          ∀ θ ∈ Set.Icc 0 Real.pi, optimalContractionFactor N ρ θ / ρ - 1 ≤ ε} =
        vertexBudgetUnif ε := by
  have hopt_eq : ∀ {N : ℕ}, 4 ≤ N → ∀ {θ : ℝ}, θ ∈ Set.Icc 0 Real.pi →
      optimalContractionFactor N ρ θ / ρ - 1 = 1 / candidateModulus N θ - 1 := by
    intro N hN θ hθ
    rw [(optimalContractionFactor_eq_div_radialMax hN hρ hθ.1 hθ.2).1,
      radialMax_eq_candidateModulus hN hθ]
    field_simp
  have hθx := two_pi_mul_mem_Icc hx0 hx1
  constructor
  · rw [vertexBudgetAngle_def]
    congr 1; ext N
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hN
    rw [hopt_eq hN hθx]
  · rw [vertexBudgetUnif_def]
    congr 1; ext N
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hN
    exact forall₂_congr fun θ hθ ↦ by rw [hopt_eq hN hθ]

private lemma four_le_vertexBudgetAngle_and_le {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hε : 0 < ε) :
    4 ≤ vertexBudgetAngle x ε ∧
      1 / candidateModulus (vertexBudgetAngle x ε) (2 * Real.pi * x) - 1 ≤ ε := by
  obtain ⟨N, hN4, hN_unif⟩ := exists_unif_vertex_budget hε
  have hne : ({N : ℕ | 4 ≤ N ∧ 1 / candidateModulus N (2 * Real.pi * x) - 1 ≤ ε}).Nonempty :=
    ⟨N, hN4, hN_unif (2 * Real.pi * x) (two_pi_mul_mem_Icc hx0 hx1)⟩
  rw [vertexBudgetAngle_def]
  exact Nat.sInf_mem hne

/-- For irrational `x ∈ [0, 1/2]`, `vertexBudgetAngle x ε` satisfies `4 ≤ vertexBudgetAngle x ε`,
attains relative excess `≤ ε` for `ε > 0`, and diverges to `∞` as `ε ↓ 0`. -/
theorem vertexBudgetAngle_tendsto_atTop_of_irrational {x : ℝ} (hx : Irrational x)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Filter.Tendsto (fun ε : ℝ ↦ (vertexBudgetAngle x ε : ℝ)) (𝓝[>] 0) Filter.atTop ∧
      ∀ ε : ℝ, 0 < ε →
        4 ≤ vertexBudgetAngle x ε ∧
          1 / candidateModulus (vertexBudgetAngle x ε) (2 * Real.pi * x) - 1 ≤ ε := by
  refine ⟨?_, fun ε hε ↦ four_le_vertexBudgetAngle_and_le hx0 hx1 hε⟩
  rw [Filter.tendsto_atTop]
  intro M
  let K : ℕ := max 4 ⌈M⌉₊
  have hK4 : 4 ≤ K := le_max_left 4 ⌈M⌉₊
  have hθ := two_pi_mul_mem_Icc hx0 hx1
  have hK_lt : candidateModulus K (2 * Real.pi * x) < 1 :=
    candidateModulus_lt_one_of_irrational hK4 hx hx0 hx1
  have hK_pos : 0 < candidateModulus K (2 * Real.pi * x) :=
    candidateModulus_pos (by omega) hθ
  let ε₀ : ℝ := 1 / candidateModulus K (2 * Real.pi * x) - 1
  have hε₀ : 0 < ε₀ := sub_pos.mpr ((one_lt_div hK_pos).mpr hK_lt)
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hatt := four_le_vertexBudgetAngle_and_le hx0 hx1 hε.1
  have hK_lt_B : K < vertexBudgetAngle x ε := by
    by_contra hle
    rw [not_lt] at hle
    have hmono := candidateModulus_le_of_le hatt.1 hle hθ
    have hB_pos : 0 < candidateModulus (vertexBudgetAngle x ε) (2 * Real.pi * x) :=
      candidateModulus_pos (by omega) hθ
    have hinv : ε₀ ≤ 1 / candidateModulus (vertexBudgetAngle x ε) (2 * Real.pi * x) - 1 :=
      sub_le_sub_right (div_le_div_of_nonneg_left zero_le_one hB_pos hmono) 1
    linarith [hε.2, hatt.2]
  have hMK : M ≤ (K : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 4 ⌈M⌉₊)
  exact hMK.trans (by exact_mod_cast hK_lt_B.le)

/-- For a badly approximable `x ∈ [0, 1/2]`, `vertexBudgetAngle x ε` has exact order
`ε ^ (-1/3)` as `ε ↓ 0`. -/
theorem badlyApproximable_vertexBudget_asymptotic {x : ℝ}
    (hx : TauCeti.BadlyApproximable x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    ∃ c₁ c₂ ε₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        c₁ * ε ^ (-(1 / 3 : ℝ)) ≤ (vertexBudgetAngle x ε : ℝ) ∧
          (vertexBudgetAngle x ε : ℝ) ≤ c₂ * ε ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hloss⟩ :=
    badlyApproximable_contraction_loss_asymptotic zero_lt_one hx hx0 hx1
  have hθ := two_pi_mul_mem_Icc hx0 hx1
  have hloss_K : ∀ N : ℕ, 4 ≤ N →
      a₁ / (N : ℝ) ^ 3 ≤ 1 / candidateModulus N (2 * Real.pi * x) - 1 ∧
        1 / candidateModulus N (2 * Real.pi * x) - 1 ≤ a₂ / (N : ℝ) ^ 3 := by
    intro N hN
    have hopt := (optimalContractionFactor_eq_div_radialMax hN zero_lt_one hθ.1 hθ.2).1
    rw [radialMax_eq_candidateModulus hN hθ] at hopt
    have h := hloss N hN
    rwa [hopt, div_one] at h
  refine ⟨a₁ ^ (1 / 3 : ℝ), 2 * a₂ ^ (1 / 3 : ℝ), a₂ / 64,
    Real.rpow_pos_of_pos ha₁ _, by positivity, by positivity, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_neg_rpow : (ε⁻¹) ^ (1 / 3 : ℝ) = ε ^ (-(1 / 3 : ℝ)) := by
    rw [Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le]
  have hrpow_mul_inv : ∀ a : ℝ, 0 < a →
      (a / ε) ^ (1 / 3 : ℝ) = a ^ (1 / 3 : ℝ) * ε ^ (-(1 / 3 : ℝ)) := fun a ha ↦ by
    rw [div_eq_mul_inv, Real.mul_rpow ha.le (inv_nonneg.mpr hε_pos.le), hε_neg_rpow]
  have hatt := four_le_vertexBudgetAngle_and_le hx0 hx1 hε_pos
  have hB_lo : a₁ / (vertexBudgetAngle x ε : ℝ) ^ 3 ≤ ε := (hloss_K _ hatt.1).1.trans hatt.2
  have hB_pos : (0 : ℝ) < vertexBudgetAngle x ε := Nat.cast_pos.mpr (by omega)
  have hB_cube : a₁ / ε ≤ (vertexBudgetAngle x ε : ℝ) ^ 3 := by
    rw [div_le_iff₀ hε_pos]
    rw [div_le_iff₀ (by positivity)] at hB_lo
    linarith
  have hlo : a₁ ^ (1 / 3 : ℝ) * ε ^ (-(1 / 3 : ℝ)) ≤ (vertexBudgetAngle x ε : ℝ) := by
    rw [← hrpow_mul_inv a₁ ha₁]
    have h1 := Real.rpow_le_rpow (div_pos ha₁ hε_pos).le hB_cube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h2 : ((vertexBudgetAngle x ε : ℝ) ^ 3) ^ (1 / 3 : ℝ) = vertexBudgetAngle x ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]
      norm_num
    linarith
  let u : ℝ := (a₂ / ε) ^ (1 / 3 : ℝ)
  have h64_lt : (64 : ℝ) < a₂ / ε := by
    rw [lt_div_iff₀ hε_pos]
    have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mp hε.2
    linarith
  have hu_cube : u ^ 3 = a₂ / ε := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ha₂ hε_pos).le]
    norm_num
  have h4_lt_u : 4 < u := by
    by_contra hle
    rw [not_lt] at hle
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos ha₂ hε_pos) _
    have h3 : u ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ hu_pos.le hle 3
    linarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
  let M : ℕ := ⌈u⌉₊
  have hM4 : 4 ≤ M := by
    by_contra hlt
    have hM3 : (M : ℝ) ≤ 3 := by exact_mod_cast (by omega : M ≤ 3)
    linarith [Nat.le_ceil u]
  have hM_mem : 1 / candidateModulus M (2 * Real.pi * x) - 1 ≤ ε := by
    have hM_le := (hloss_K M hM4).2
    have hu_le_M : u ≤ (M : ℝ) := Nat.le_ceil u
    have hcube_le : a₂ / ε ≤ (M : ℝ) ^ 3 := by
      rw [← hu_cube]
      exact pow_le_pow_left₀ (by linarith) hu_le_M 3
    have hM3_pos : (0 : ℝ) < (M : ℝ) ^ 3 := by positivity
    have ha₂_le : a₂ / (M : ℝ) ^ 3 ≤ ε := by
      rw [div_le_iff₀ hM3_pos]
      rw [div_le_iff₀ hε_pos] at hcube_le
      linarith
    exact hM_le.trans ha₂_le
  have hB_le_M : vertexBudgetAngle x ε ≤ M := by
    rw [vertexBudgetAngle_def]
    exact Nat.sInf_le ⟨hM4, hM_mem⟩
  have hhi : (vertexBudgetAngle x ε : ℝ) ≤ 2 * a₂ ^ (1 / 3 : ℝ) * ε ^ (-(1 / 3 : ℝ)) := by
    have hM_lt : (M : ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
    have hB_le : (vertexBudgetAngle x ε : ℝ) ≤ (M : ℝ) := by exact_mod_cast hB_le_M
    have h2u : u + 1 ≤ 2 * u := by linarith
    have hu_eq : u = a₂ ^ (1 / 3 : ℝ) * ε ^ (-(1 / 3 : ℝ)) := hrpow_mul_inv a₂ ha₂
    linarith [show 2 * u = 2 * a₂ ^ (1 / 3 : ℝ) * ε ^ (-(1 / 3 : ℝ)) by rw [hu_eq]; ring]
  exact ⟨hlo, hhi⟩

/-- Exact formula (`eq:uniform-vertex-budget`) for the uniform vertex budget when `ε > 0`:
`vertexBudgetUnif ε = max 4 ⌈π / arccos ((1 + ε)⁻¹)⌉₊`. -/
theorem vertexBudgetUnif_eq {ε : ℝ} (hε : 0 < ε) :
    vertexBudgetUnif ε = max 4 ⌈Real.pi / Real.arccos ((1 + ε)⁻¹)⌉₊ := by
  let a : ℝ := Real.arccos ((1 + ε)⁻¹)
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hinv_pos : 0 < (1 + ε)⁻¹ := inv_pos.mpr h1ε_pos
  have hinv_lt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hcos_a : Real.cos a = (1 + ε)⁻¹ :=
    Real.cos_arccos (by linarith) hinv_lt.le
  have ha_nn : 0 ≤ a := Real.arccos_nonneg _
  have ha_le_pi : a ≤ Real.pi := Real.arccos_le_pi _
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nn fun h ↦ by
    rw [← h, Real.cos_zero] at hcos_a
    linarith
  have hset : {N : ℕ | 4 ≤ N ∧ ∀ θ ∈ Set.Icc 0 Real.pi, 1 / candidateModulus N θ - 1 ≤ ε} =
      {N : ℕ | max 4 ⌈Real.pi / a⌉₊ ≤ N} := by
    ext N
    simp only [Set.mem_ofPred_eq, max_le_iff]
    constructor
    · rintro ⟨hN4, hθ⟩
      have hN_pos : (0 : ℝ) < N := by positivity
      have hcos_pos := cos_pi_div_pos_four_le hN4
      have hpiN_le : Real.pi / N ≤ Real.pi :=
        div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ N))
      have hpiN_bd := hθ (Real.pi / N) ⟨div_nonneg Real.pi_pos.le hN_pos.le, hpiN_le⟩
      rw [candidateModulus_pi_div hN4] at hpiN_bd
      have hcos_ge : Real.cos a ≤ Real.cos (Real.pi / N) := by
        rw [hcos_a]
        have h1 : 1 / Real.cos (Real.pi / N) ≤ 1 + ε := by linarith
        rwa [one_div, inv_le_comm₀ hcos_pos h1ε_pos] at h1
      have hpiN_le_a : Real.pi / N ≤ a := by
        by_contra hlt
        rw [not_le] at hlt
        have := Real.strictAntiOn_cos ⟨ha_nn, ha_le_pi⟩
          ⟨div_nonneg Real.pi_pos.le hN_pos.le, hpiN_le⟩ hlt
        linarith
      have hceil : ⌈Real.pi / a⌉₊ ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ ha_pos).mpr
        (by rw [mul_comm]; exact (div_le_iff₀ hN_pos).mp hpiN_le_a))
      exact ⟨hN4, hceil⟩
    · rintro ⟨hN4, hceil⟩
      refine ⟨hN4, fun θ hθ ↦ ?_⟩
      have hN_pos : (0 : ℝ) < N := by positivity
      have hcos_pos := cos_pi_div_pos_four_le hN4
      have hpiN_le : Real.pi / N ≤ Real.pi :=
        div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ N))
      have hdiv_le : Real.pi / a ≤ N := Nat.ceil_le.mp hceil
      have hpiN_le_a : Real.pi / N ≤ a := (div_le_iff₀ hN_pos).mpr
        (by rw [mul_comm]; exact (div_le_iff₀ ha_pos).mp hdiv_le)
      have hcos_ge : (1 + ε)⁻¹ ≤ Real.cos (Real.pi / N) := by
        rw [← hcos_a]
        exact Real.strictAntiOn_cos.antitoneOn ⟨div_nonneg Real.pi_pos.le hN_pos.le, hpiN_le⟩
          ⟨ha_nn, ha_le_pi⟩ hpiN_le_a
      have hinv_le : 1 / Real.cos (Real.pi / N) ≤ 1 + ε := by
        rw [one_div, inv_le_comm₀ hcos_pos h1ε_pos]
        exact hcos_ge
      have hK_ge : Real.cos (Real.pi / N) ≤ candidateModulus N θ := by
        have h := cos_pi_div_le_radialMax (by omega : 3 ≤ N) θ
        rwa [radialMax_eq_candidateModulus hN4 hθ] at h
      have h1 : 1 / candidateModulus N θ - 1 ≤ 1 / Real.cos (Real.pi / N) - 1 :=
        sub_le_sub_right (div_le_div_of_nonneg_left zero_le_one hcos_pos hK_ge) 1
      linarith
  rw [vertexBudgetUnif_def, hset]
  let M : ℕ := max 4 ⌈Real.pi / a⌉₊
  have hM_ne : ({N : ℕ | M ≤ N}).Nonempty := ⟨M, show M ≤ M from le_rfl⟩
  change sInf {N : ℕ | M ≤ N} = M
  exact le_antisymm (Nat.sInf_le (s := {N : ℕ | M ≤ N}) (show M ≤ M from le_rfl))
    (Nat.sInf_mem hM_ne)

/-- Asymptotic equivalence `vertexBudgetUnif ε ~ π / sqrt (2 ε)` as `ε ↓ 0`. -/
theorem vertexBudgetUnif_tendsto :
    Filter.Tendsto
      (fun ε : ℝ ↦ (vertexBudgetUnif ε : ℝ) / (Real.pi / Real.sqrt (2 * ε)))
      (𝓝[>] 0) (𝓝 1) := by
  let a : ℝ → ℝ := fun ε ↦ Real.arccos ((1 + ε)⁻¹)
  have ha_tend : Filter.Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun ε : ℝ ↦ (1 + ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ (1 + ε)⁻¹) 0 :=
        (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [a, Function.comp_def, Real.arccos_one] using
      (Real.continuous_arccos.continuousAt.tendsto.comp h1)
  have hhalf_tend : Filter.Tendsto (fun ε : ℝ ↦ a ε / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ha_tend.div_const 2
  have ha_props : ∀ ε : ℝ, 0 < ε →
      0 < a ε ∧ a ε < Real.pi / 2 ∧ Real.cos (a ε) = (1 + ε)⁻¹ := by
    intro ε hε
    have h1ε_pos : 0 < 1 + ε := by linarith
    have hinv_pos : 0 < (1 + ε)⁻¹ := inv_pos.mpr h1ε_pos
    have hinv_lt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hcos : Real.cos (a ε) = (1 + ε)⁻¹ :=
      Real.cos_arccos (by linarith) hinv_lt.le
    have ha_nn : 0 ≤ a ε := Real.arccos_nonneg _
    have ha_le_pi : a ε ≤ Real.pi := Real.arccos_le_pi _
    have ha_pos : 0 < a ε := lt_of_le_of_ne ha_nn fun h ↦ by
      rw [← h, Real.cos_zero] at hcos
      linarith
    have ha_lt_pi2 : a ε < Real.pi / 2 := by
      by_contra hle
      rw [not_lt] at hle
      have hcos_le : Real.cos (a ε) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hle (ha_le_pi.trans (by linarith [Real.pi_pos]))
      linarith
    exact ⟨ha_pos, ha_lt_pi2, hcos⟩
  have hhalf_ne : ∀ᶠ ε : ℝ in 𝓝[>] 0, a ε / 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (div_pos (ha_props ε hε).1 (by norm_num)).ne'
  have hsinc : Filter.Tendsto (fun ε : ℝ ↦ Real.sin (a ε / 2) / (a ε / 2)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sin_div_nhdsNE.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhalf_tend hhalf_ne)
  have hsqrt_cos : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (Real.cos (a ε))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Filter.Tendsto (fun ε : ℝ ↦ Real.cos (a ε)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def, Real.cos_zero] using
        (Real.continuous_cos.continuousAt.tendsto.comp ha_tend)
    simpa [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hc)
  have hratio_tend : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * ε) / a ε) (𝓝[>] 0) (𝓝 1) := by
    have hdiv : Filter.Tendsto
        (fun ε : ℝ ↦ (Real.sin (a ε / 2) / (a ε / 2)) / Real.sqrt (Real.cos (a ε)))
        (𝓝[>] 0) (𝓝 1) := by
      simpa [Pi.div_def] using hsinc.div hsqrt_cos one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    obtain ⟨ha_pos, ha_lt, hcos⟩ := ha_props ε hε_pos
    have hcos_pos : 0 < Real.cos (a ε) := by rw [hcos]; positivity
    have hsin_pos : 0 < Real.sin (a ε / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h1 : 1 - Real.cos (a ε) = 2 * Real.sin (a ε / 2) ^ 2 := by
      have hc := Real.cos_two_mul (a ε / 2)
      have hs := Real.sin_sq_add_cos_sq (a ε / 2)
      rw [show 2 * (a ε / 2) = a ε by ring] at hc
      linarith
    have h2 : ε = (1 - Real.cos (a ε)) / Real.cos (a ε) := by
      rw [hcos, inv_eq_one_div]
      have hne : 1 + ε ≠ 0 := by linarith
      field_simp [hne]
      ring
    have h2ε_eq : 2 * ε = (2 * Real.sin (a ε / 2)) ^ 2 / Real.cos (a ε) :=
      calc 2 * ε = 2 * ((1 - Real.cos (a ε)) / Real.cos (a ε)) := by rw [← h2]
        _ = (2 * Real.sin (a ε / 2)) ^ 2 / Real.cos (a ε) := by rw [h1]; ring
    rw [h2ε_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    field_simp [ha_pos.ne']
  have hupper_tend : Filter.Tendsto
      (fun ε : ℝ ↦ Real.sqrt (2 * ε) / a ε + Real.sqrt (2 * ε) / Real.pi)
      (𝓝[>] 0) (𝓝 1) := by
    have hsqrt2ε : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * ε) / Real.pi) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
        have ht : Filter.Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun ε : ℝ ↦ 2 * ε) 0 :=
            continuousAt_const.mul continuousAt_id
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp ht)
      simpa using h0.div_const Real.pi
    simpa [Pi.add_def] using hratio_tend.add hsqrt2ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hratio_tend hupper_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    obtain ⟨ha_pos, _, _⟩ := ha_props ε hε_pos
    have hsqrt_pos : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by positivity)
    have hpi_pos := Real.pi_pos
    have hceil_le : Real.pi / a ε ≤ (vertexBudgetUnif ε : ℝ) := by
      rw [vertexBudgetUnif_eq hε_pos]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈Real.pi / a ε⌉₊)
    calc Real.sqrt (2 * ε) / a ε
        = (Real.pi / a ε) / (Real.pi / Real.sqrt (2 * ε)) := by
          field_simp [ha_pos.ne', hpi_pos.ne', hsqrt_pos.ne']
      _ ≤ (vertexBudgetUnif ε : ℝ) / (Real.pi / Real.sqrt (2 * ε)) :=
          div_le_div_of_nonneg_right hceil_le (by positivity)
  · filter_upwards [ha_tend.eventually (ge_mem_nhds (by positivity : 0 < Real.pi / 4)),
        self_mem_nhdsWithin] with ε ha_small hε
    have hε_pos : 0 < ε := hε
    obtain ⟨ha_pos, _, _⟩ := ha_props ε hε_pos
    have hsqrt_pos : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by positivity)
    have hpi_pos := Real.pi_pos
    have h4_le : 4 ≤ Real.pi / a ε := (le_div_iff₀ ha_pos).mpr (by linarith)
    have h4_ceil : 4 ≤ ⌈Real.pi / a ε⌉₊ := by
      by_contra hlt
      have h3 : (⌈Real.pi / a ε⌉₊ : ℝ) ≤ 3 := by exact_mod_cast (by omega : ⌈Real.pi / a ε⌉₊ ≤ 3)
      linarith [Nat.le_ceil (Real.pi / a ε)]
    have hB_eq : (vertexBudgetUnif ε : ℝ) = (⌈Real.pi / a ε⌉₊ : ℝ) := by
      rw [vertexBudgetUnif_eq hε_pos, max_eq_right h4_ceil]
    have hB_lt : (vertexBudgetUnif ε : ℝ) ≤ Real.pi / a ε + 1 := by
      rw [hB_eq]
      exact (Nat.ceil_lt_add_one (div_nonneg hpi_pos.le ha_pos.le)).le
    calc (vertexBudgetUnif ε : ℝ) / (Real.pi / Real.sqrt (2 * ε))
        ≤ (Real.pi / a ε + 1) / (Real.pi / Real.sqrt (2 * ε)) :=
          div_le_div_of_nonneg_right hB_lt (by positivity)
      _ = Real.sqrt (2 * ε) / a ε + Real.sqrt (2 * ε) / Real.pi := by
          field_simp [ha_pos.ne', hpi_pos.ne', hsqrt_pos.ne']

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness at `x = √2 - 1`: `x` is badly approximable in `(0, 1/2)` and satisfies all
three asymptotic estimates `badlyApproximable_radius_gap_asymptotic`,
`badlyApproximable_contraction_loss_asymptotic`, and
`badlyApproximable_vertexBudget_asymptotic`. -/
theorem fareyAsymptotics_nonvacuity_witness :
    let x : ℝ := Real.sqrt 2 - 1
    TauCeti.BadlyApproximable x ∧ 0 < x ∧ x < 1 / 2 ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 4 ≤ N →
        c₁ / (N : ℝ) ^ 3 ≤ 1 - candidateModulus N (2 * Real.pi * x) ∧
          1 - candidateModulus N (2 * Real.pi * x) ≤ c₂ / (N : ℝ) ^ 3) ∧
      (∀ ρ : ℝ, 0 < ρ → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 4 ≤ N →
        c₁ / (N : ℝ) ^ 3 ≤ optimalContractionFactor N ρ (2 * Real.pi * x) / ρ - 1 ∧
          optimalContractionFactor N ρ (2 * Real.pi * x) / ρ - 1 ≤ c₂ / (N : ℝ) ^ 3) ∧
      (∃ c₁ c₂ ε₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
        c₁ * ε ^ (-(1 / 3 : ℝ)) ≤ (vertexBudgetAngle x ε : ℝ) ∧
          (vertexBudgetAngle x ε : ℝ) ≤ c₂ * ε ^ (-(1 / 3 : ℝ))) := by
  dsimp only
  have hba : TauCeti.BadlyApproximable (Real.sqrt 2 - 1) := by
    rw [show Real.sqrt 2 - 1 = Real.sqrt 2 + ((-1 : ℚ) : ℝ) by push_cast; ring]
    exact TauCeti.badlyApproximable_add_ratCast_iff.mpr TauCeti.badlyApproximable_sqrt_two
  have h1_lt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hx0 : 0 < Real.sqrt 2 - 1 := sub_pos.mpr h1_lt
  have hx1 : Real.sqrt 2 - 1 < 1 / 2 := by linarith
  exact ⟨hba, hx0, hx1,
    badlyApproximable_radius_gap_asymptotic hba hx0.le hx1.le,
    fun ρ hρ ↦ badlyApproximable_contraction_loss_asymptotic hρ hba hx0.le hx1.le,
    badlyApproximable_vertexBudget_asymptotic hba hx0.le hx1.le⟩

end Papers.arxiv_2609_26058
