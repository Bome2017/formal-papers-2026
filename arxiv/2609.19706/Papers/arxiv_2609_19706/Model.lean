module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Pannunzio, Ashley Shaffer, Gregory
   Shaver, Shreyas Sundaram, "Optimal Strategies in a Sequential Contest with Failures",
   arXiv:2609.19706, https://arxiv.org/abs/2609.19706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Sequential Contest Model, Failure Functions, and Follower Best Response

Formalization of the Stackelberg sequential contest with effort-dependent failure probabilities
from Sections 2, 2.1, and 3.1 of *Optimal Strategies in a Sequential Contest with Failures*
(`arXiv:2609.19706`).

## Main declarations

- `Papers.arxiv_2609_19706.failureProb`: effort-dependent failure probability function
  with monotonicity, strict monotonicity on `[0, xMax]`, continuity on `[0, ∞)`, and deterministic
  large-exponent limits (`tendsto_failureProb_atTop_of_lt`, `tendsto_failureProb_atTop_of_ge`).
- `Papers.arxiv_2609_19706.SequentialContest`: parameter structure for the two-player sequential
  contest with normalized costs `c1Bar`, `c2Bar`, relative ability `alpha`, follower threshold
  `xThreshold`, interior candidate `xHat`, and regime boundaries `alphaCrit`, `alphaStar`.
- `Papers.arxiv_2609_19706.SequentialContest.expectedUtility1`,
  `Papers.arxiv_2609_19706.SequentialContest.optStrategy1`,
  `Papers.arxiv_2609_19706.SequentialContest.player1_optStrategy_isMaxOn`: follower expected
  utility and optimal best-response strategy maximizing expected utility on `[0, ∞)`.

## Source correspondence

Anchored to `main.tex`:

- Section 2 and Section 2.1 (`sec:Problem_Formulation`, `subsec:failurefunction`,
  Equation (1) `eqn:failure function`): `failureProb`, `tendsto_failureProb_atTop_of_lt`,
  `tendsto_failureProb_atTop_of_ge`, `SequentialContest`, `SequentialContest.f1`,
  `SequentialContest.f2`.
- Section 3.1 (`subsec:player_1_analysis`, Equation (2) `eqn:player_1_utility`,
  Theorem 1 `thrm:player_1_strategy`, Equation (3) `eqn:threshold_effort`):
  `SequentialContest.c1Bar`, `SequentialContest.xThreshold`, `SequentialContest.expectedUtility1`,
  `SequentialContest.optStrategy1`, `SequentialContest.player1_optStrategy_isMaxOn`.
- Leader-analysis parameters (Equation (7) `eqn:x_hat`): `SequentialContest.c2Bar`,
  `SequentialContest.alpha`, `SequentialContest.alphaCrit`, `SequentialContest.xHat`,
  `SequentialContest.alphaStar`.
-/

@[expose] public section

namespace Papers.arxiv_2609_19706

open Filter
open scoped Topology

/-! ### Failure Probability Function -/

/-- Effort-dependent failure probability `f(x) = (x / xMax)^r` on `(0, xMax)`, extended by `0`
for `x ≤ 0` and `1` for `x ≥ xMax`. -/
noncomputable def failureProb (xMax r x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < xMax then (x / xMax) ^ r else 1

/-- Definitional unfolding lemma for `failureProb`. -/
theorem failureProb_def (xMax r x : ℝ) :
    failureProb xMax r x = if x ≤ 0 then 0 else if x < xMax then (x / xMax) ^ r else 1 :=
  rfl

/-- Zero effort produces zero failure probability. -/
@[simp]
theorem failureProb_zero (xMax r : ℝ) : failureProb xMax r 0 = 0 := by
  simp [failureProb]

/-- Nonpositive effort produces zero failure probability. -/
theorem failureProb_of_le_zero {xMax r x : ℝ} (hx : x ≤ 0) : failureProb xMax r x = 0 := by
  simp [failureProb, hx]

/-- On `(0, xMax)`, `failureProb` equals `(x / xMax) ^ r`. -/
theorem failureProb_of_pos_of_lt {xMax r x : ℝ} (hx0 : 0 < x) (hx : x < xMax) :
    failureProb xMax r x = (x / xMax) ^ r := by
  simp [failureProb, hx0.not_ge, hx]

/-- On `[0, xMax)` with `0 < r`, `failureProb` equals `(x / xMax) ^ r`. -/
theorem failureProb_of_lt {xMax r x : ℝ} (hx0 : 0 ≤ x) (hx : x < xMax) (hr : 0 < r) :
    failureProb xMax r x = (x / xMax) ^ r := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [hr.ne']
  · exact failureProb_of_pos_of_lt hx_pos hx

/-- For `0 < xMax` and `xMax ≤ x`, `failureProb` equals `1`. -/
theorem failureProb_of_ge {xMax r x : ℝ} (hxMax : 0 < xMax) (hx : xMax ≤ x) :
    failureProb xMax r x = 1 := by
  have hx_pos : 0 < x := lt_of_lt_of_le hxMax hx
  simp [failureProb, hx_pos.not_ge, hx.not_gt]

/-- `failureProb` is always nonnegative. -/
theorem failureProb_nonneg (xMax r x : ℝ) : 0 ≤ failureProb xMax r x := by
  rw [failureProb_def]
  split_ifs with h1 h2
  · exact le_rfl
  · have hx : 0 < x := lt_of_not_ge h1
    have hxMax : 0 < xMax := lt_trans hx h2
    exact Real.rpow_nonneg (div_nonneg hx.le hxMax.le) r
  · exact zero_le_one

/-- For `0 ≤ r`, `failureProb` is at most `1`. -/
theorem failureProb_le_one {xMax r x : ℝ} (hr : 0 ≤ r) : failureProb xMax r x ≤ 1 := by
  rw [failureProb_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · have hx : 0 < x := lt_of_not_ge h1
    have hxMax : 0 < xMax := lt_trans hx h2
    exact Real.rpow_le_one (div_nonneg hx.le hxMax.le) ((div_le_one hxMax).mpr h2.le) hr
  · exact le_rfl

/-- For `0 < xMax` and `0 < r`, `failureProb xMax r x < 1` if and only if `x < xMax`. -/
theorem failureProb_lt_one_iff {xMax r x : ℝ} (hxMax : 0 < xMax) (hr : 0 < r) :
    failureProb xMax r x < 1 ↔ x < xMax := by
  by_cases hle : x ≤ 0
  · rw [failureProb_of_le_zero hle]
    exact ⟨fun _ ↦ lt_of_le_of_lt hle hxMax, fun _ ↦ zero_lt_one⟩
  · have hx : 0 < x := lt_of_not_ge hle
    by_cases hlt : x < xMax
    · rw [failureProb_of_pos_of_lt hx hlt]
      refine ⟨fun _ ↦ hlt, fun _ ↦ ?_⟩
      exact Real.rpow_lt_one (div_nonneg hx.le hxMax.le) ((div_lt_one hxMax).mpr hlt) hr
    · have hge : xMax ≤ x := le_of_not_gt hlt
      rw [failureProb_of_ge hxMax hge]
      simp [hlt]

/-- For `0 < r`, `failureProb xMax r` is strictly increasing on `[0, xMax]`. -/
theorem strictMonoOn_failureProb {xMax r : ℝ} (hr : 0 < r) :
    StrictMonoOn (failureProb xMax r) (Set.Icc 0 xMax) := by
  intro a ha b hb hab
  rcases ha.1.eq_or_lt with rfl | ha_pos
  · have hb_pos : 0 < b := hab
    have hxMax : 0 < xMax := lt_of_lt_of_le hb_pos hb.2
    rw [failureProb_zero]
    rcases hb.2.eq_or_lt with rfl | hb_lt
    · rw [failureProb_of_ge hxMax le_rfl]
      exact zero_lt_one
    · rw [failureProb_of_pos_of_lt hb_pos hb_lt]
      exact Real.rpow_pos_of_pos (div_pos hb_pos hxMax) r
  · have hxMax : 0 < xMax := lt_of_lt_of_le (lt_trans ha_pos hab) hb.2
    have ha_lt : a < xMax := lt_of_lt_of_le hab hb.2
    rw [failureProb_of_pos_of_lt ha_pos ha_lt]
    rcases hb.2.eq_or_lt with rfl | hb_lt
    · rw [failureProb_of_ge hxMax le_rfl]
      exact Real.rpow_lt_one (div_nonneg ha_pos.le hxMax.le) ((div_lt_one hxMax).mpr ha_lt) hr
    · have hb_pos : 0 < b := lt_trans ha_pos hab
      rw [failureProb_of_pos_of_lt hb_pos hb_lt]
      exact Real.rpow_lt_rpow (div_nonneg ha_pos.le hxMax.le)
        (div_lt_div_of_pos_right hab hxMax) hr

/-- For `0 ≤ r`, `failureProb xMax r` is monotone on `ℝ`. -/
theorem monotone_failureProb {xMax r : ℝ} (hr : 0 ≤ r) :
    Monotone (failureProb xMax r) := by
  intro a b hab
  by_cases ha0 : a ≤ 0
  · rw [failureProb_of_le_zero ha0]
    exact failureProb_nonneg xMax r b
  · have ha_pos : 0 < a := lt_of_not_ge ha0
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    by_cases ha_lt : a < xMax
    · have hxMax : 0 < xMax := lt_trans ha_pos ha_lt
      rw [failureProb_of_pos_of_lt ha_pos ha_lt]
      by_cases hb_lt : b < xMax
      · rw [failureProb_of_pos_of_lt hb_pos hb_lt]
        exact Real.rpow_le_rpow (div_nonneg ha_pos.le hxMax.le)
          (div_le_div_of_nonneg_right hab hxMax.le) hr
      · rw [failureProb_of_ge hxMax (le_of_not_gt hb_lt)]
        exact Real.rpow_le_one (div_nonneg ha_pos.le hxMax.le)
          ((div_le_one hxMax).mpr ha_lt.le) hr
    · have ha_ge : xMax ≤ a := le_of_not_gt ha_lt
      have hb_ge : xMax ≤ b := le_trans ha_ge hab
      simp [failureProb, ha_pos.not_ge, ha_lt, hb_pos.not_ge, hb_ge.not_gt]

/-- For `0 ≤ r`, `failureProb xMax r` is monotone on `[0, ∞)`. -/
theorem monotoneOn_failureProb {xMax r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (failureProb xMax r) (Set.Ici 0) :=
  (monotone_failureProb hr).monotoneOn _

private theorem failureProb_eq_min_max {xMax r x : ℝ} (hxMax : 0 < xMax) (hr : 0 < r) :
    failureProb xMax r x = min ((max 0 x / xMax) ^ r) 1 := by
  by_cases hle : x ≤ 0
  · have hmax : max 0 x = 0 := max_eq_left hle
    rw [failureProb_of_le_zero hle, hmax, zero_div, Real.zero_rpow hr.ne']
    exact (min_eq_left zero_le_one).symm
  · have hx : 0 < x := lt_of_not_ge hle
    have hmax : max 0 x = x := max_eq_right hx.le
    rw [hmax]
    by_cases hlt : x < xMax
    · rw [failureProb_of_pos_of_lt hx hlt]
      have hle1 : (x / xMax) ^ r ≤ 1 :=
        Real.rpow_le_one (div_nonneg hx.le hxMax.le) ((div_le_one hxMax).mpr hlt.le) hr.le
      exact (min_eq_left hle1).symm
    · have hge : xMax ≤ x := le_of_not_gt hlt
      rw [failureProb_of_ge hxMax hge]
      have h1le : 1 ≤ (x / xMax) ^ r :=
        Real.one_le_rpow ((one_le_div hxMax).mpr hge) hr.le
      exact (min_eq_right h1le).symm

/-- For `0 < xMax` and `0 < r`, `failureProb xMax r` is continuous on `ℝ`. -/
theorem continuous_failureProb {xMax r : ℝ} (hxMax : 0 < xMax) (hr : 0 < r) :
    Continuous (failureProb xMax r) := by
  have heq : failureProb xMax r = fun x ↦ min ((max 0 x / xMax) ^ r) 1 := by
    funext x
    exact failureProb_eq_min_max hxMax hr
  rw [heq]
  have hbase : Continuous fun x : ℝ ↦ max 0 x / xMax :=
    (continuous_const.max continuous_id).div_const xMax
  exact ((Real.continuous_rpow_const hr.le).comp hbase).min continuous_const

/-- For `0 < xMax` and `1 ≤ r`, `failureProb xMax r` is continuous on `[0, ∞)`. -/
theorem continuousOn_failureProb {xMax r : ℝ} (hxMax : 0 < xMax) (hr : 1 ≤ r) :
    ContinuousOn (failureProb xMax r) (Set.Ici 0) :=
  (continuous_failureProb hxMax (lt_of_lt_of_le zero_lt_one hr)).continuousOn

/-- As `r → ∞`, `failureProb xMax r x` converges to `0` for any `0 ≤ x < xMax`. -/
theorem tendsto_failureProb_atTop_of_lt {xMax x : ℝ} (hx0 : 0 ≤ x) (hx : x < xMax) :
    Tendsto (fun r ↦ failureProb xMax r x) atTop (𝓝 0) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · have hxMax : 0 < xMax := lt_trans hx_pos hx
    have heq : (fun r ↦ failureProb xMax r x) = fun r ↦ (x / xMax) ^ r := by
      funext r
      exact failureProb_of_pos_of_lt hx_pos hx
    rw [heq]
    have hneg1 : (-1 : ℝ) < x / xMax := by
      have hpos : 0 < x / xMax := div_pos hx_pos hxMax
      linarith
    exact tendsto_rpow_atTop_of_base_lt_one (x / xMax) hneg1 ((div_lt_one hxMax).mpr hx)

/-- As `r → ∞`, `failureProb xMax r x` converges to `1` for any `x ≥ xMax > 0`. -/
theorem tendsto_failureProb_atTop_of_ge {xMax x : ℝ} (hxMax : 0 < xMax) (hx : xMax ≤ x) :
    Tendsto (fun r ↦ failureProb xMax r x) atTop (𝓝 1) := by
  have heq : (fun r ↦ failureProb xMax r x) = fun _ ↦ (1 : ℝ) := by
    funext r
    exact failureProb_of_ge hxMax hx
  rw [heq]
  exact tendsto_const_nhds

/-! ### Sequential Contest Model and Derived Parameters -/

/-- Parameters of the two-player Stackelberg sequential contest with effort-dependent failure
probabilities. Player 2 moves first as leader; Player 1 moves second as follower. -/
@[ext]
structure SequentialContest where
  /-- Maximum effort parameter of Player 1 (the follower). -/
  x1Max : ℝ
  /-- Maximum effort parameter of Player 2 (the leader). -/
  x2Max : ℝ
  /-- Common exponent parameter `r ≥ 1` of the failure functions. -/
  r : ℝ
  /-- Failure cost incurred by Player 1 upon failing. -/
  c1 : ℝ
  /-- Failure cost incurred by Player 2 upon failing. -/
  c2 : ℝ
  /-- Winning prize. -/
  W1 : ℝ
  /-- Losing prize. -/
  W2 : ℝ
  /-- Positivity of Player 1's maximum effort. -/
  x1Max_pos : 0 < x1Max
  /-- Positivity of Player 2's maximum effort. -/
  x2Max_pos : 0 < x2Max
  /-- Standing assumption `1 ≤ r`. -/
  one_le_r : 1 ≤ r
  /-- Nonnegativity of Player 1's failure cost. -/
  c1_nonneg : 0 ≤ c1
  /-- Nonnegativity of Player 2's failure cost. -/
  c2_nonneg : 0 ≤ c2
  /-- Nonnegativity of the losing prize. -/
  W2_nonneg : 0 ≤ W2
  /-- Strict prize gap `W2 < W1`. -/
  W2_lt_W1 : W2 < W1

namespace SequentialContest

/-- Player 1's failure probability function. -/
noncomputable def f1 (G : SequentialContest) (x : ℝ) : ℝ :=
  failureProb G.x1Max G.r x

/-- Player 2's failure probability function. -/
noncomputable def f2 (G : SequentialContest) (x : ℝ) : ℝ :=
  failureProb G.x2Max G.r x

/-- Definitional unfolding for `f1`. -/
theorem f1_def (G : SequentialContest) (x : ℝ) : G.f1 x = failureProb G.x1Max G.r x :=
  rfl

/-- Definitional unfolding for `f2`. -/
theorem f2_def (G : SequentialContest) (x : ℝ) : G.f2 x = failureProb G.x2Max G.r x :=
  rfl

/-- Positivity of the exponent `r`. -/
theorem r_pos (G : SequentialContest) : 0 < G.r :=
  lt_of_lt_of_le zero_lt_one G.one_le_r

/-- Positivity of the prize gap `W1 - W2`. -/
theorem prizeGap_pos (G : SequentialContest) : 0 < G.W1 - G.W2 :=
  sub_pos.mpr G.W2_lt_W1

/-- Player 1's failure probability vanishes at zero effort. -/
@[simp]
theorem f1_zero (G : SequentialContest) : G.f1 0 = 0 :=
  failureProb_zero G.x1Max G.r

/-- Player 2's failure probability vanishes at zero effort. -/
@[simp]
theorem f2_zero (G : SequentialContest) : G.f2 0 = 0 :=
  failureProb_zero G.x2Max G.r

/-- Player 1's failure probability is always nonnegative. -/
theorem f1_nonneg (G : SequentialContest) (x : ℝ) : 0 ≤ G.f1 x :=
  failureProb_nonneg G.x1Max G.r x

/-- Player 2's failure probability is always nonnegative. -/
theorem f2_nonneg (G : SequentialContest) (x : ℝ) : 0 ≤ G.f2 x :=
  failureProb_nonneg G.x2Max G.r x

/-- Player 1's failure probability is at most `1`. -/
theorem f1_le_one (G : SequentialContest) (x : ℝ) : G.f1 x ≤ 1 :=
  failureProb_le_one G.r_pos.le

/-- Player 2's failure probability is at most `1`. -/
theorem f2_le_one (G : SequentialContest) (x : ℝ) : G.f2 x ≤ 1 :=
  failureProb_le_one G.r_pos.le

/-- Player 1's failure probability is monotone on `ℝ`. -/
theorem monotone_f1 (G : SequentialContest) : Monotone G.f1 :=
  monotone_failureProb G.r_pos.le

/-- Player 2's failure probability is monotone on `ℝ`. -/
theorem monotone_f2 (G : SequentialContest) : Monotone G.f2 :=
  monotone_failureProb G.r_pos.le

/-- Player 1's failure probability is strictly increasing on `[0, x1Max]`. -/
theorem strictMonoOn_f1 (G : SequentialContest) : StrictMonoOn G.f1 (Set.Icc 0 G.x1Max) :=
  strictMonoOn_failureProb G.r_pos

/-- Player 2's failure probability is strictly increasing on `[0, x2Max]`. -/
theorem strictMonoOn_f2 (G : SequentialContest) : StrictMonoOn G.f2 (Set.Icc 0 G.x2Max) :=
  strictMonoOn_failureProb G.r_pos

/-- Player 1's normalized failure cost `c1 / (W1 - W2)`. -/
noncomputable def c1Bar (G : SequentialContest) : ℝ :=
  G.c1 / (G.W1 - G.W2)

/-- Player 2's normalized failure cost `c2 / (W1 - W2)`. -/
noncomputable def c2Bar (G : SequentialContest) : ℝ :=
  G.c2 / (G.W1 - G.W2)

/-- Definitional unfolding for `c1Bar`. -/
theorem c1Bar_def (G : SequentialContest) : G.c1Bar = G.c1 / (G.W1 - G.W2) :=
  rfl

/-- Definitional unfolding for `c2Bar`. -/
theorem c2Bar_def (G : SequentialContest) : G.c2Bar = G.c2 / (G.W1 - G.W2) :=
  rfl

/-- Player 1's normalized failure cost is nonnegative. -/
theorem c1Bar_nonneg (G : SequentialContest) : 0 ≤ G.c1Bar :=
  div_nonneg G.c1_nonneg G.prizeGap_pos.le

/-- Player 2's normalized failure cost is nonnegative. -/
theorem c2Bar_nonneg (G : SequentialContest) : 0 ≤ G.c2Bar :=
  div_nonneg G.c2_nonneg G.prizeGap_pos.le

/-- Positivity of `1 + c1Bar`. -/
theorem one_add_c1Bar_pos (G : SequentialContest) : 0 < 1 + G.c1Bar :=
  add_pos_of_pos_of_nonneg zero_lt_one G.c1Bar_nonneg

/-- Positivity of `1 + c2Bar`. -/
theorem one_add_c2Bar_pos (G : SequentialContest) : 0 < 1 + G.c2Bar :=
  add_pos_of_pos_of_nonneg zero_lt_one G.c2Bar_nonneg

/-- Relative ability ratio `(x1Max / x2Max) ^ r`. -/
noncomputable def alpha (G : SequentialContest) : ℝ :=
  (G.x1Max / G.x2Max) ^ G.r

/-- Definitional unfolding for `alpha`. -/
theorem alpha_def (G : SequentialContest) : G.alpha = (G.x1Max / G.x2Max) ^ G.r :=
  rfl

/-- Positivity of the relative ability ratio `alpha`. -/
theorem alpha_pos (G : SequentialContest) : 0 < G.alpha :=
  Real.rpow_pos_of_pos (div_pos G.x1Max_pos G.x2Max_pos) G.r

/-- Player 1's challenge threshold effort `x1Max * (1 / (1 + c1Bar)) ^ (1 / r)`. -/
noncomputable def xThreshold (G : SequentialContest) : ℝ :=
  G.x1Max * (1 / (1 + G.c1Bar)) ^ (1 / G.r)

/-- Definitional unfolding for `xThreshold`. -/
theorem xThreshold_def (G : SequentialContest) :
    G.xThreshold = G.x1Max * (1 / (1 + G.c1Bar)) ^ (1 / G.r) :=
  rfl

/-- Positivity of Player 1's challenge threshold effort. -/
theorem xThreshold_pos (G : SequentialContest) : 0 < G.xThreshold :=
  mul_pos G.x1Max_pos (Real.rpow_pos_of_pos (one_div_pos.mpr G.one_add_c1Bar_pos) (1 / G.r))

/-- Player 1's challenge threshold never exceeds `x1Max`. -/
theorem xThreshold_le_x1Max (G : SequentialContest) : G.xThreshold ≤ G.x1Max := by
  rw [xThreshold_def]
  have h1 : 1 / (1 + G.c1Bar) ≤ 1 := by
    rw [div_le_one G.one_add_c1Bar_pos]
    linarith [G.c1Bar_nonneg]
  have hpow : (1 / (1 + G.c1Bar)) ^ (1 / G.r) ≤ 1 :=
    Real.rpow_le_one (one_div_nonneg.mpr G.one_add_c1Bar_pos.le) h1 (one_div_nonneg.mpr G.r_pos.le)
  exact mul_le_of_le_one_right G.x1Max_pos.le hpow

/-- Player 1's threshold effort is strictly below `x1Max` iff `0 < c1Bar`. -/
theorem xThreshold_lt_x1Max_iff (G : SequentialContest) : G.xThreshold < G.x1Max ↔ 0 < G.c1Bar := by
  rw [xThreshold_def, mul_lt_iff_lt_one_right G.x1Max_pos]
  have hr_inv : 0 < 1 / G.r := one_div_pos.mpr G.r_pos
  have hbase_nonneg : 0 ≤ 1 / (1 + G.c1Bar) := one_div_nonneg.mpr G.one_add_c1Bar_pos.le
  constructor
  · intro h
    by_contra hc1
    have hc1_eq : G.c1Bar = 0 := le_antisymm (le_of_not_gt hc1) G.c1Bar_nonneg
    simp [hc1_eq] at h
  · intro hc1
    have hlt1 : 1 / (1 + G.c1Bar) < 1 := by
      rw [div_lt_one G.one_add_c1Bar_pos]
      linarith
    exact Real.rpow_lt_one hbase_nonneg hlt1 hr_inv

private theorem rpow_one_div_rpow (G : SequentialContest) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / G.r)) ^ G.r = a := by
  rw [← Real.rpow_mul ha, one_div_mul_cancel G.r_pos.ne', Real.rpow_one]

/-- Player 1's failure probability at the threshold effort equals `1 / (1 + c1Bar)`. -/
theorem f1_xThreshold (G : SequentialContest) : G.f1 G.xThreshold = 1 / (1 + G.c1Bar) := by
  by_cases hc1 : 0 < G.c1Bar
  · have hlt : G.xThreshold < G.x1Max := G.xThreshold_lt_x1Max_iff.mpr hc1
    rw [f1_def, failureProb_of_pos_of_lt G.xThreshold_pos hlt, xThreshold_def,
      mul_div_cancel_left₀ _ G.x1Max_pos.ne']
    exact G.rpow_one_div_rpow (one_div_nonneg.mpr G.one_add_c1Bar_pos.le)
  · have hc1_eq : G.c1Bar = 0 := le_antisymm (le_of_not_gt hc1) G.c1Bar_nonneg
    have hxt : G.xThreshold = G.x1Max := by simp [xThreshold_def, hc1_eq]
    rw [f1_def, hxt, failureProb_of_ge G.x1Max_pos le_rfl, hc1_eq]
    norm_num

/-- Power identity `(xThreshold / x2Max) ^ r = alpha / (1 + c1Bar)`. -/
theorem xThreshold_div_x2Max_rpow (G : SequentialContest) :
    (G.xThreshold / G.x2Max) ^ G.r = G.alpha / (1 + G.c1Bar) := by
  have hmul :
      G.xThreshold / G.x2Max = (G.x1Max / G.x2Max) * (1 / (1 + G.c1Bar)) ^ (1 / G.r) := by
    rw [xThreshold_def]
    ring
  rw [hmul, Real.mul_rpow (div_nonneg G.x1Max_pos.le G.x2Max_pos.le)
    (Real.rpow_nonneg (one_div_nonneg.mpr G.one_add_c1Bar_pos.le) _),
    G.rpow_one_div_rpow (one_div_nonneg.mpr G.one_add_c1Bar_pos.le), ← alpha_def,
    mul_one_div]

/-- `xThreshold < x2Max` holds if and only if `alpha < 1 + c1Bar`. -/
theorem xThreshold_lt_x2Max_iff (G : SequentialContest) :
    G.xThreshold < G.x2Max ↔ G.alpha < 1 + G.c1Bar := by
  have hdiv : G.xThreshold < G.x2Max ↔ G.xThreshold / G.x2Max < 1 :=
    (div_lt_one G.x2Max_pos).symm
  have hpow : G.xThreshold / G.x2Max < 1 ↔ (G.xThreshold / G.x2Max) ^ G.r < 1 := by
    have hpos : 0 ≤ G.xThreshold / G.x2Max := div_nonneg G.xThreshold_pos.le G.x2Max_pos.le
    rw [← Real.rpow_lt_rpow_iff hpos zero_le_one G.r_pos, Real.one_rpow]
  rw [hdiv, hpow, G.xThreshold_div_x2Max_rpow, div_lt_one G.one_add_c1Bar_pos]

/-- `xThreshold ≤ x2Max` holds if and only if `alpha ≤ 1 + c1Bar`. -/
theorem xThreshold_le_x2Max_iff (G : SequentialContest) :
    G.xThreshold ≤ G.x2Max ↔ G.alpha ≤ 1 + G.c1Bar := by
  have hdiv : G.xThreshold ≤ G.x2Max ↔ G.xThreshold / G.x2Max ≤ 1 :=
    (div_le_one G.x2Max_pos).symm
  have hpow : G.xThreshold / G.x2Max ≤ 1 ↔ (G.xThreshold / G.x2Max) ^ G.r ≤ 1 := by
    have hpos : 0 ≤ G.xThreshold / G.x2Max := div_nonneg G.xThreshold_pos.le G.x2Max_pos.le
    rw [← Real.rpow_le_rpow_iff hpos zero_le_one G.r_pos, Real.one_rpow]
  rw [hdiv, hpow, G.xThreshold_div_x2Max_rpow, div_le_one G.one_add_c1Bar_pos]

/-- Player 2's failure probability at `xThreshold`. -/
theorem f2_xThreshold (G : SequentialContest) :
    G.f2 G.xThreshold = min (G.alpha / (1 + G.c1Bar)) 1 := by
  by_cases hlt : G.xThreshold < G.x2Max
  · have ha : G.alpha / (1 + G.c1Bar) < 1 :=
      (div_lt_one G.one_add_c1Bar_pos).mpr (G.xThreshold_lt_x2Max_iff.mp hlt)
    rw [f2_def, failureProb_of_pos_of_lt G.xThreshold_pos hlt, G.xThreshold_div_x2Max_rpow,
      min_eq_left ha.le]
  · have hge : G.x2Max ≤ G.xThreshold := le_of_not_gt hlt
    have ha : 1 ≤ G.alpha / (1 + G.c1Bar) :=
      (one_le_div G.one_add_c1Bar_pos).mpr (not_lt.mp (mt G.xThreshold_lt_x2Max_iff.mpr hlt))
    rw [f2_def, failureProb_of_ge G.x2Max_pos hge, min_eq_right ha]

/-- Critical `alpha` threshold separating boundary and interior optima on `[0, xThreshold)`. -/
noncomputable def alphaCrit (G : SequentialContest) : ℝ :=
  1 / (2 / (1 + G.c1Bar) + G.c2Bar)

/-- Definitional unfolding for `alphaCrit`. -/
theorem alphaCrit_def (G : SequentialContest) :
    G.alphaCrit = 1 / (2 / (1 + G.c1Bar) + G.c2Bar) :=
  rfl

private theorem alphaCrit_denom_pos (G : SequentialContest) :
    0 < 2 / (1 + G.c1Bar) + G.c2Bar :=
  add_pos_of_pos_of_nonneg (div_pos two_pos G.one_add_c1Bar_pos) G.c2Bar_nonneg

/-- Positivity of the critical threshold `alphaCrit`. -/
theorem alphaCrit_pos (G : SequentialContest) : 0 < G.alphaCrit :=
  one_div_pos.mpr G.alphaCrit_denom_pos

/-- Upper bound `alphaCrit < 1 + c1Bar`. -/
theorem alphaCrit_lt_one_add_c1Bar (G : SequentialContest) : G.alphaCrit < 1 + G.c1Bar := by
  rw [alphaCrit_def, div_lt_iff₀ G.alphaCrit_denom_pos]
  have hprod : (1 + G.c1Bar) * (2 / (1 + G.c1Bar) + G.c2Bar) = 2 + (1 + G.c1Bar) * G.c2Bar := by
    field_simp [G.one_add_c1Bar_pos.ne']
  rw [hprod]
  have hnonneg : 0 ≤ (1 + G.c1Bar) * G.c2Bar := mul_nonneg G.one_add_c1Bar_pos.le G.c2Bar_nonneg
  linarith

/-- Interior critical point for Player 2 on `[0, xThreshold)`. -/
noncomputable def xHat (G : SequentialContest) : ℝ :=
  G.x2Max * ((1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha)) ^ (1 / G.r)

/-- Definitional unfolding for `xHat`. -/
theorem xHat_def (G : SequentialContest) :
    G.xHat = G.x2Max * ((1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha)) ^ (1 / G.r) :=
  rfl

/-- Positivity of `xHat` under `c2Bar * alpha < 1`. -/
theorem xHat_pos_of_lt (G : SequentialContest) (h : G.c2Bar * G.alpha < 1) : 0 < G.xHat := by
  rw [xHat_def]
  have hinner : 0 < (1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha) := by linarith
  exact mul_pos G.x2Max_pos (Real.rpow_pos_of_pos hinner _)

/-- Strict upper bound `xHat < x2Max` under `c2Bar * alpha < 1`. -/
theorem xHat_lt_x2Max_of_lt (G : SequentialContest) (h : G.c2Bar * G.alpha < 1) :
    G.xHat < G.x2Max := by
  rw [xHat_def, mul_lt_iff_lt_one_right G.x2Max_pos]
  have hinner_pos : 0 ≤ (1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha) := by linarith
  have hprod_nonneg : 0 ≤ G.c2Bar * G.alpha := mul_nonneg G.c2Bar_nonneg G.alpha_pos.le
  have hinner_lt : (1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha) < 1 := by linarith
  exact Real.rpow_lt_one hinner_pos hinner_lt (one_div_pos.mpr G.r_pos)

/-- Player 2's failure probability at `xHat` when `c2Bar * alpha < 1`. -/
theorem f2_xHat_of_lt (G : SequentialContest) (h : G.c2Bar * G.alpha < 1) :
    G.f2 G.xHat = (1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha) := by
  rw [f2_def, failureProb_of_pos_of_lt (G.xHat_pos_of_lt h) (G.xHat_lt_x2Max_of_lt h),
    xHat_def, mul_div_cancel_left₀ _ G.x2Max_pos.ne']
  have hinner_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha) := by linarith
  exact G.rpow_one_div_rpow hinner_nonneg

/-- Comparison between `xHat` and `xThreshold` when `c2Bar * alpha < 1`. -/
theorem xHat_lt_xThreshold_iff (G : SequentialContest) (h : G.c2Bar * G.alpha < 1) :
    G.xHat < G.xThreshold ↔ G.alphaCrit < G.alpha := by
  have hxHat_div :
      (G.xHat / G.x2Max) ^ G.r = (1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha) := by
    rw [xHat_def, mul_div_cancel_left₀ _ G.x2Max_pos.ne']
    exact G.rpow_one_div_rpow (by linarith)
  have hdiv : G.xHat < G.xThreshold ↔ G.xHat / G.x2Max < G.xThreshold / G.x2Max :=
    (div_lt_div_iff_of_pos_right G.x2Max_pos).symm
  have hpow : G.xHat / G.x2Max < G.xThreshold / G.x2Max ↔
      (G.xHat / G.x2Max) ^ G.r < (G.xThreshold / G.x2Max) ^ G.r :=
    (Real.rpow_lt_rpow_iff (div_nonneg (G.xHat_pos_of_lt h).le G.x2Max_pos.le)
      (div_nonneg G.xThreshold_pos.le G.x2Max_pos.le) G.r_pos).symm
  rw [hdiv, hpow, hxHat_div, G.xThreshold_div_x2Max_rpow]
  have h1 : (1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha) < G.alpha / (1 + G.c1Bar) ↔
      1 < G.alpha * (2 / (1 + G.c1Bar) + G.c2Bar) := by
    constructor <;> intro hineq
    · have h2 : 1 - G.c2Bar * G.alpha < 2 * (G.alpha / (1 + G.c1Bar)) := by linarith
      calc
        1 < 2 * (G.alpha / (1 + G.c1Bar)) + G.c2Bar * G.alpha := by linarith
        _ = G.alpha * (2 / (1 + G.c1Bar) + G.c2Bar) := by ring
    · have h2 : 1 < 2 * (G.alpha / (1 + G.c1Bar)) + G.c2Bar * G.alpha := by
        calc
          1 < G.alpha * (2 / (1 + G.c1Bar) + G.c2Bar) := hineq
          _ = 2 * (G.alpha / (1 + G.c1Bar)) + G.c2Bar * G.alpha := by ring
      linarith
  rw [h1, alphaCrit_def, div_lt_iff₀ G.alphaCrit_denom_pos]

/-- Player 1's failure probability at `xHat` when `c2Bar * alpha < 1` and `alphaCrit ≤ alpha`. -/
theorem f1_xHat_of_lt (G : SequentialContest) (h1 : G.c2Bar * G.alpha < 1)
    (h2 : G.alphaCrit ≤ G.alpha) :
    G.f1 G.xHat = (1 / 2 : ℝ) * (1 / G.alpha - G.c2Bar) := by
  have hx_le : G.xHat ≤ G.xThreshold := by
    rcases h2.eq_or_lt with heq | hlt
    · have hxHat_div :
          (G.xHat / G.x2Max) ^ G.r = (1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha) := by
        rw [xHat_def, mul_div_cancel_left₀ _ G.x2Max_pos.ne']
        exact G.rpow_one_div_rpow (by linarith)
      have hpow_eq : (G.xHat / G.x2Max) ^ G.r = (G.xThreshold / G.x2Max) ^ G.r := by
        rw [hxHat_div, G.xThreshold_div_x2Max_rpow, ← heq, alphaCrit_def]
        have hden : 2 + G.c2Bar * (1 + G.c1Bar) ≠ 0 := by
          have : 0 ≤ G.c2Bar * (1 + G.c1Bar) := mul_nonneg G.c2Bar_nonneg G.one_add_c1Bar_pos.le
          linarith
        have hc : 2 / (1 + G.c1Bar) + G.c2Bar =
            (2 + G.c2Bar * (1 + G.c1Bar)) / (1 + G.c1Bar) := by
          field_simp [G.one_add_c1Bar_pos.ne']
        rw [hc, one_div_div]
        field_simp [hden, G.one_add_c1Bar_pos.ne']
        ring
      have hdiv_eq : G.xHat / G.x2Max = G.xThreshold / G.x2Max := by
        have hpos1 : 0 ≤ G.xHat / G.x2Max := div_nonneg (G.xHat_pos_of_lt h1).le G.x2Max_pos.le
        have hpos2 : 0 ≤ G.xThreshold / G.x2Max := div_nonneg G.xThreshold_pos.le G.x2Max_pos.le
        rw [← Real.rpow_rpow_inv hpos1 G.r_pos.ne', ← Real.rpow_rpow_inv hpos2 G.r_pos.ne', hpow_eq]
      exact (div_left_inj₀ G.x2Max_pos.ne').mp hdiv_eq |>.le
    · exact ((G.xHat_lt_xThreshold_iff h1).mpr hlt).le
  have hx_le_x1 : G.xHat ≤ G.x1Max := le_trans hx_le G.xThreshold_le_x1Max
  have hxHat_rpow :
      (G.xHat / G.x1Max) ^ G.r = (1 / 2 : ℝ) * (1 / G.alpha - G.c2Bar) := by
    have hmul :
        G.xHat / G.x1Max =
          (G.x2Max / G.x1Max) * ((1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha)) ^ (1 / G.r) := by
      rw [xHat_def]
      ring
    have hr1 : (G.x2Max / G.x1Max) ^ G.r = 1 / G.alpha := by
      rw [alpha_def, ← inv_div G.x1Max G.x2Max,
        Real.inv_rpow (div_nonneg G.x1Max_pos.le G.x2Max_pos.le), one_div]
    rw [hmul, Real.mul_rpow (div_nonneg G.x2Max_pos.le G.x1Max_pos.le)
      (Real.rpow_nonneg (by linarith) _), hr1, G.rpow_one_div_rpow (by linarith)]
    field_simp [G.alpha_pos.ne']
  rcases hx_le_x1.eq_or_lt with heq | hlt
  · have hpow_eq : (G.xHat / G.x1Max) ^ G.r = 1 := by
      rw [heq, div_self G.x1Max_pos.ne', Real.one_rpow]
    rw [f1_def, heq, failureProb_of_ge G.x1Max_pos le_rfl]
    calc
      (1 : ℝ) = (G.xHat / G.x1Max) ^ G.r := hpow_eq.symm
      _ = (1 / 2 : ℝ) * (1 / G.alpha - G.c2Bar) := hxHat_rpow
  · rw [f1_def, failureProb_of_pos_of_lt (G.xHat_pos_of_lt h1) hlt, hxHat_rpow]

/-- Indifference threshold `alphaStar` for Player 2 when `c1Bar * c2Bar < 1`. -/
noncomputable def alphaStar (G : SequentialContest) : ℝ :=
  (2 + G.c2Bar + 2 * Real.sqrt (G.c1Bar * (1 + G.c2Bar) / (1 + G.c1Bar))) /
    (4 * ((1 + G.c2Bar) / (1 + G.c1Bar)) + G.c2Bar ^ 2)

/-- Definitional unfolding for `alphaStar`. -/
theorem alphaStar_def (G : SequentialContest) :
    G.alphaStar =
      (2 + G.c2Bar + 2 * Real.sqrt (G.c1Bar * (1 + G.c2Bar) / (1 + G.c1Bar))) /
        (4 * ((1 + G.c2Bar) / (1 + G.c1Bar)) + G.c2Bar ^ 2) :=
  rfl

/-- Positivity of the indifference threshold `alphaStar`. -/
theorem alphaStar_pos (G : SequentialContest) : 0 < G.alphaStar := by
  rw [alphaStar_def]
  have hnum : 0 < 2 + G.c2Bar + 2 * Real.sqrt (G.c1Bar * (1 + G.c2Bar) / (1 + G.c1Bar)) := by
    have hc2 : 0 ≤ G.c2Bar := G.c2Bar_nonneg
    have hsq : 0 ≤ Real.sqrt (G.c1Bar * (1 + G.c2Bar) / (1 + G.c1Bar)) := Real.sqrt_nonneg _
    linarith
  have hden : 0 < 4 * ((1 + G.c2Bar) / (1 + G.c1Bar)) + G.c2Bar ^ 2 := by
    have hfrac : 0 < (1 + G.c2Bar) / (1 + G.c1Bar) :=
      div_pos G.one_add_c2Bar_pos G.one_add_c1Bar_pos
    have hsq : 0 ≤ G.c2Bar ^ 2 := sq_nonneg G.c2Bar
    linarith
  exact div_pos hnum hden

/-! ### Player 1 Expected Utility and Optimal Best Response -/

/-- Player 1's expected utility for attempting effort `x` after observing that Player 2 has
successfully invested effort `x2`. -/
noncomputable def expectedUtility1 (G : SequentialContest) (x2 x : ℝ) : ℝ :=
  if x < x2 then G.W2 - G.c1 * G.f1 x else G.W1 * (1 - G.f1 x) + (G.W2 - G.c1) * G.f1 x

/-- Definitional unfolding for `expectedUtility1`. -/
theorem expectedUtility1_def (G : SequentialContest) (x2 x : ℝ) :
    G.expectedUtility1 x2 x =
      if x < x2 then G.W2 - G.c1 * G.f1 x else G.W1 * (1 - G.f1 x) + (G.W2 - G.c1) * G.f1 x :=
  rfl

/-- Player 1's expected utility at `x = 0` (folding). -/
theorem expectedUtility1_zero (G : SequentialContest) (x2 : ℝ) :
    G.expectedUtility1 x2 0 = if 0 < x2 then G.W2 else G.W1 := by
  rw [expectedUtility1_def]
  split_ifs with h <;> simp

/-- On `[0, x2)`, Player 1's expected utility is antitone. -/
theorem antitoneOn_expectedUtility1_Ico (G : SequentialContest) (x2 : ℝ) :
    AntitoneOn (G.expectedUtility1 x2) (Set.Ico 0 x2) := by
  intro a ha b hb hab
  rw [expectedUtility1_def, expectedUtility1_def]
  simp only [ha.2, hb.2, ↓reduceIte]
  have hf : G.f1 a ≤ G.f1 b := G.monotone_f1 hab
  have hc1 : G.c1 * G.f1 a ≤ G.c1 * G.f1 b := mul_le_mul_of_nonneg_left hf G.c1_nonneg
  linarith

/-- On `[x2, ∞)`, Player 1's expected utility is antitone. -/
theorem antitoneOn_expectedUtility1_Ici (G : SequentialContest) (x2 : ℝ) :
    AntitoneOn (G.expectedUtility1 x2) (Set.Ici x2) := by
  intro a ha b hb hab
  have ha' : ¬ a < x2 := not_lt_of_ge ha
  have hb' : ¬ b < x2 := not_lt_of_ge hb
  rw [expectedUtility1_def, expectedUtility1_def]
  simp only [ha', hb', ↓reduceIte]
  have hf : G.f1 a ≤ G.f1 b := G.monotone_f1 hab
  have hcoeff : 0 < G.W1 - G.W2 + G.c1 := add_pos_of_pos_of_nonneg G.prizeGap_pos G.c1_nonneg
  have h1 : G.W1 * (1 - G.f1 b) + (G.W2 - G.c1) * G.f1 b =
      G.W1 - (G.W1 - G.W2 + G.c1) * G.f1 b := by ring
  have h2 : G.W1 * (1 - G.f1 a) + (G.W2 - G.c1) * G.f1 a =
      G.W1 - (G.W1 - G.W2 + G.c1) * G.f1 a := by ring
  rw [h1, h2]
  nlinarith

/-- Player 1's optimal best-response effort to Player 2's successful investment `x2`:
challenge by matching `x2` when `x2 < xThreshold`, and fold (`0`) otherwise. -/
noncomputable def optStrategy1 (G : SequentialContest) (x2 : ℝ) : ℝ :=
  if x2 < G.xThreshold then x2 else 0

/-- Definitional unfolding for `optStrategy1`. -/
theorem optStrategy1_def (G : SequentialContest) (x2 : ℝ) :
    G.optStrategy1 x2 = if x2 < G.xThreshold then x2 else 0 :=
  rfl

/-- Player 1's expected utility under the optimal strategy `optStrategy1`. -/
theorem expectedUtility1_optStrategy1 (G : SequentialContest) (x2 : ℝ) :
    G.expectedUtility1 x2 (G.optStrategy1 x2) =
      if x2 < G.xThreshold then G.W1 * (1 - G.f1 x2) + (G.W2 - G.c1) * G.f1 x2 else G.W2 := by
  rw [optStrategy1_def]
  split_ifs with h
  · rw [expectedUtility1_def]
    simp
  · have hx2_pos : 0 < x2 := lt_of_lt_of_le G.xThreshold_pos (le_of_not_gt h)
    rw [expectedUtility1_zero]
    simp [hx2_pos]

/-- Player 1's optimal strategy is nonnegative whenever `0 ≤ x2`. -/
theorem player1_optStrategy_nonneg (G : SequentialContest) {x2 : ℝ} (hx2 : 0 ≤ x2) :
    0 ≤ G.optStrategy1 x2 := by
  rw [optStrategy1_def]
  split_ifs
  · exact hx2
  · exact le_rfl

private theorem expectedUtility1_challenge_sub_fold (G : SequentialContest) (x : ℝ) :
    G.W1 * (1 - G.f1 x) + (G.W2 - G.c1) * G.f1 x - G.W2 =
      (G.W1 - G.W2 + G.c1) * (1 / (1 + G.c1Bar) - G.f1 x) := by
  have hgap : G.W1 - G.W2 ≠ 0 := G.prizeGap_pos.ne'
  have hsum : G.W1 - G.W2 + G.c1 ≠ 0 :=
    (add_pos_of_pos_of_nonneg G.prizeGap_pos G.c1_nonneg).ne'
  rw [c1Bar_def]
  have h1c : 1 + G.c1 / (G.W1 - G.W2) = (G.W1 - G.W2 + G.c1) / (G.W1 - G.W2) := by
    field_simp [hgap]
  rw [h1c, one_div_div]
  calc
    G.W1 * (1 - G.f1 x) + (G.W2 - G.c1) * G.f1 x - G.W2
      = (G.W1 - G.W2) - (G.W1 - G.W2 + G.c1) * G.f1 x := by ring
    _ = (G.W1 - G.W2 + G.c1) * ((G.W1 - G.W2) / (G.W1 - G.W2 + G.c1) - G.f1 x) := by
      field_simp [hsum]

private theorem expectedUtility1_self (G : SequentialContest) (x2 : ℝ) :
    G.expectedUtility1 x2 x2 = G.W1 * (1 - G.f1 x2) + (G.W2 - G.c1) * G.f1 x2 := by
  rw [expectedUtility1_def]
  simp

/-- Player 1's strategy `optStrategy1` maximizes expected utility over `[0, ∞)` for any
successfully invested effort `0 ≤ x2` by Player 2. -/
theorem player1_optStrategy_isMaxOn (G : SequentialContest) {x2 : ℝ} (hx2 : 0 ≤ x2) :
    IsMaxOn (G.expectedUtility1 x2) (Set.Ici 0) (G.optStrategy1 x2) := by
  intro x hx
  have hx0 : 0 ≤ x := hx
  have hpiece : G.expectedUtility1 x2 x ≤
      if x2 < G.xThreshold then G.W1 * (1 - G.f1 x2) + (G.W2 - G.c1) * G.f1 x2 else G.W2 := by
    have hcoeff : 0 < G.W1 - G.W2 + G.c1 := add_pos_of_pos_of_nonneg G.prizeGap_pos G.c1_nonneg
    split_ifs with hlt
    · have hf_lt : G.f1 x2 < 1 / (1 + G.c1Bar) := by
        rw [← G.f1_xThreshold]
        exact G.strictMonoOn_f1 ⟨hx2, le_trans hlt.le G.xThreshold_le_x1Max⟩
          ⟨G.xThreshold_pos.le, G.xThreshold_le_x1Max⟩ hlt
      have hfold_lt : G.W2 < G.W1 * (1 - G.f1 x2) + (G.W2 - G.c1) * G.f1 x2 := by
        have hdiff : 0 < G.W1 * (1 - G.f1 x2) + (G.W2 - G.c1) * G.f1 x2 - G.W2 := by
          rw [G.expectedUtility1_challenge_sub_fold]
          exact mul_pos hcoeff (sub_pos.mpr hf_lt)
        linarith
      by_cases hx_lt : x < x2
      · have h0_lt : 0 < x2 := lt_of_le_of_lt hx0 hx_lt
        have hle_zero : G.expectedUtility1 x2 x ≤ G.expectedUtility1 x2 0 :=
          G.antitoneOn_expectedUtility1_Ico x2 ⟨le_rfl, h0_lt⟩ ⟨hx0, hx_lt⟩ hx0
        rw [G.expectedUtility1_zero] at hle_zero
        simp only [h0_lt, ↓reduceIte] at hle_zero
        exact le_trans hle_zero hfold_lt.le
      · have hx_ge : x2 ≤ x := le_of_not_gt hx_lt
        have hle_x2 : G.expectedUtility1 x2 x ≤ G.expectedUtility1 x2 x2 :=
          G.antitoneOn_expectedUtility1_Ici x2 le_rfl hx_ge hx_ge
        rwa [G.expectedUtility1_self] at hle_x2
    · have hge : G.xThreshold ≤ x2 := le_of_not_gt hlt
      have hf_ge : 1 / (1 + G.c1Bar) ≤ G.f1 x2 := by
        rw [← G.f1_xThreshold]
        exact G.monotone_f1 hge
      have hchal_le : G.W1 * (1 - G.f1 x2) + (G.W2 - G.c1) * G.f1 x2 ≤ G.W2 := by
        have hdiff : G.W1 * (1 - G.f1 x2) + (G.W2 - G.c1) * G.f1 x2 - G.W2 ≤ 0 := by
          rw [G.expectedUtility1_challenge_sub_fold]
          exact mul_nonpos_of_nonneg_of_nonpos hcoeff.le (sub_nonpos.mpr hf_ge)
        linarith
      by_cases hx_lt : x < x2
      · have h0_lt : 0 < x2 := lt_of_lt_of_le G.xThreshold_pos hge
        have hle_zero : G.expectedUtility1 x2 x ≤ G.expectedUtility1 x2 0 :=
          G.antitoneOn_expectedUtility1_Ico x2 ⟨le_rfl, h0_lt⟩ ⟨hx0, hx_lt⟩ hx0
        rw [G.expectedUtility1_zero] at hle_zero
        simpa [h0_lt] using hle_zero
      · have hx_ge : x2 ≤ x := le_of_not_gt hx_lt
        have hle_x2 : G.expectedUtility1 x2 x ≤ G.expectedUtility1 x2 x2 :=
          G.antitoneOn_expectedUtility1_Ici x2 le_rfl hx_ge hx_ge
        rw [G.expectedUtility1_self] at hle_x2
        exact le_trans hle_x2 hchal_le
  simpa [G.expectedUtility1_optStrategy1 x2] using hpiece

end SequentialContest

end Papers.arxiv_2609_19706
