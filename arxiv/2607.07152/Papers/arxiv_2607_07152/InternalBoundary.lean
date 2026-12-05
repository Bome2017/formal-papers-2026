module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Xie, Lei Wei, Nikola Bešinović, and
   Meng Wang, "Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework",
   arXiv:2607.07152 (v1), https://arxiv.org/abs/2607.07152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   Papers/arxiv_2607_07152/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_07152.LinkModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shared Right-of-Way Link Flows and Moving-Bottleneck Internal Boundaries

Continuous-time shared right-of-way (ROW) link transmission model (Section 2.2.2) and
moving-bottleneck internal boundary algorithms (Appendix A) of Ning Xie, Lei Wei, Nikola
Bešinović, and Meng Wang, *Link-Based Multimodal Traffic Dynamics Model in Continuous-Time
Framework* (`arXiv:2607.07152v1`), formalized under standard Lean axioms (`⊤ : WithTop ℝ` denotes
an unbinding `M = +∞` bound). All declarations live in `namespace Papers.arxiv_2607_07152`.

## Main declarations

* `sharedSendingFlow`, `sharedReceivingFlow`, `sharedReceivingFlowLiteral`.
* `alg3PointA`, `alg3PointBLiteral`, `alg3PointB`, `alg4PointD`,
  `alg3PointBLiteral_counterexample`, `alg3Line770_future_time_counterexample`,
  `alg3Line776_future_time_counterexample`.
* `alg3TramPreEntrySet`, `alg3TramEntryTime?`, `alg3Step2RoadDownstream`,
  `alg3Step3RoadUpstream`, `alg3RoadDownstreamInternal`, `alg3RoadUpstreamInternal`.
* `alg4RoadOutflowRate`, `alg4RoadCongestedDensity`, `alg4RoadCongestedSpeed`,
  `alg4RoadShockOriginSet`, `alg4RoadShockOriginTime?`, `alg4Step2TramUpstream`,
  `alg4TramUpstreamInternal`, `alg4TramDownstreamInternal`.
* `benchmarkCongestedRoadCurves`, `benchmarkLinkGeometry_alg3_internal_active`,
  `benchmarkLinkGeometry_alg4_internal_active`.

## Source correspondence

* Section 2.2.2:
  - Equal-speed no-influence rule (`manuscript.tex` line 147):
    `alg3RoadDownstreamInternal_eq_top_of_freeFlowSpeed_le`,
    `alg3RoadUpstreamInternal_eq_top_of_freeFlowSpeed_le`,
    `sharedRoadFlows_eq_general_of_freeFlowSpeed_le`.
  - Eq. (3): `sharedSendingFlow`.
  - Eq. (4): `sharedReceivingFlow`,
    `sharedReceivingFlowLiteral`.
* Appendix A:
  - Algorithm 3: `alg3TramPreEntrySet`,
    `alg3TramEntryTime?`, `alg3PointA`, `alg3PointBLiteral`, `alg3PointB`,
    `alg3Step2RoadDownstream`, `alg3Step3RoadUpstream`, `alg3RoadDownstreamInternal`,
    `alg3RoadUpstreamInternal`.
  - Algorithm 4: `alg4RoadOutflowRate`,
    `alg4RoadCongestedDensity`, `alg4RoadCongestedSpeed`, `alg4RoadShockOriginSet`,
    `alg4RoadShockOriginTime?`, `alg4PointD`, `alg4Step2TramUpstream`,
    `alg4TramUpstreamInternal`, `alg4TramDownstreamInternal`.

## Formalization Notes

1. **Redundant branch in Eq. (4)** (`manuscript.tex` lines 161–166): `sharedReceivingFlow` repairs
   `sharedReceivingFlowLiteral` by using `generalReceivingFlow`.
2. **Causal evaluation time in Algorithm 3 Steps 2–3** (`manuscript.tex` lines 770, 776–777): at
   `A = (x_A, t_A)` and `B = (x_B, t_B)`, printed `t - x_• / v_r` and `t - (L - x_•) / w_r` can
   exceed `t_•` (`alg3Line770_future_time_counterexample`,
   `alg3Line776_future_time_counterexample`).
3. **Missing link-length offset in Algorithm 3 Step 3** (`manuscript.tex` lines 774–775): printed
   `x_B, t_B` omit `-v_t L` and `-L`, yielding `t_B > t` (`alg3PointBLiteral_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2607_07152

/-! ### Shared right-of-way link flows with internal boundary conditions -/

/-- Shared right-of-way cumulative sending flow incorporating an upstream internal boundary bound
`barNu : WithTop ℝ` (where `⊤` represents an unbinding `M = +∞` internal bound). -/
noncomputable def sharedSendingFlow (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (barNu : WithTop ℝ) (t : ℝ) : ℝ :=
  if t - G.length / (G.fd m).freeFlowSpeed < 0 then 0
  else barNu.recTopCoe (generalSendingFlow G m C t) (min (generalSendingFlow G m C t))

/-- Unfolding equation for `sharedSendingFlow`. -/
theorem sharedSendingFlow_def (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (barNu : WithTop ℝ) (t : ℝ) :
    sharedSendingFlow G m C barNu t =
      if t - G.length / (G.fd m).freeFlowSpeed < 0 then 0
      else barNu.recTopCoe (generalSendingFlow G m C t) (min (generalSendingFlow G m C t)) := rfl

/-- Unbinding upstream bound (`⊤`) reduces `sharedSendingFlow` to `generalSendingFlow`. -/
@[simp, grind =] theorem sharedSendingFlow_top (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (t : ℝ) : sharedSendingFlow G m C ⊤ t = generalSendingFlow G m C t := by
  rw [sharedSendingFlow_def]; split_ifs with h
  · exact (generalSendingFlow_of_lt G m C (sub_lt_zero.1 h)).symm
  · rfl

/-- Evaluation of `sharedSendingFlow` at a finite internal boundary bound `(u : WithTop ℝ)`. -/
@[simp, grind =] theorem sharedSendingFlow_coe (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (u t : ℝ) :
    sharedSendingFlow G m C (u : WithTop ℝ) t =
      if t - G.length / (G.fd m).freeFlowSpeed < 0 then 0
      else min (generalSendingFlow G m C t) u := rfl

/-- For `t ≥ L / v` and finite bound `u`, `sharedSendingFlow` equals the three-way minimum. -/
theorem sharedSendingFlow_coe_of_le (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (u : ℝ) {t : ℝ} (ht : G.length / (G.fd m).freeFlowSpeed ≤ t) :
    sharedSendingFlow G m C (u : WithTop ℝ) t =
      min (C.inflow (t - G.length / (G.fd m).freeFlowSpeed))
        (min u (C.outflow (t - G.length / (G.fd m).freeFlowSpeed) +
          (G.fd m).satFlow * (G.length / (G.fd m).freeFlowSpeed))) := by
  rw [sharedSendingFlow_coe]; split_ifs with h; · linarith
  rw [generalSendingFlow_of_le G m C ht]; ac_rfl

/-- Shared-ROW sending flow never exceeds dedicated-ROW sending flow. -/
theorem sharedSendingFlow_le_generalSendingFlow (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (barNu : WithTop ℝ) (t : ℝ) :
    sharedSendingFlow G m C barNu t ≤ generalSendingFlow G m C t := by
  cases barNu with
  | top => simp
  | coe u =>
    rw [sharedSendingFlow_coe]; split_ifs with h
    · rw [generalSendingFlow_of_lt G m C (sub_lt_zero.1 h)]
    · exact min_le_left _ _

/-- Shared-ROW sending flow is nonnegative whenever `0 ≤ barNu`. -/
theorem sharedSendingFlow_nonneg_of_nonneg (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    {barNu : WithTop ℝ} (hu : (0 : WithTop ℝ) ≤ barNu) (t : ℝ) :
    0 ≤ sharedSendingFlow G m C barNu t := by
  cases barNu with
  | top => exact (generalSendingFlow_nonneg G m C t).trans_eq (sharedSendingFlow_top G m C t).symm
  | coe u =>
    rw [sharedSendingFlow_coe]; split_ifs; · exact le_rfl
    exact le_min (generalSendingFlow_nonneg G m C t) (WithTop.coe_le_coe.1 hu)

/-- Shared right-of-way cumulative receiving flow incorporating a downstream internal boundary
bound `barNd : WithTop ℝ` (where `⊤` represents an unbinding `M = +∞` internal bound). -/
noncomputable def sharedReceivingFlow (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (barNd : WithTop ℝ) (t : ℝ) : ℝ :=
  if t - G.length / (G.fd m).waveSpeed < 0 then (G.fd m).jamDensity * G.length
  else barNd.recTopCoe (generalReceivingFlow G m C t) (min (generalReceivingFlow G m C t))

/-- Unfolding equation for `sharedReceivingFlow`. -/
theorem sharedReceivingFlow_def (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (barNd : WithTop ℝ) (t : ℝ) :
    sharedReceivingFlow G m C barNd t =
      if t - G.length / (G.fd m).waveSpeed < 0 then (G.fd m).jamDensity * G.length
      else barNd.recTopCoe (generalReceivingFlow G m C t) (min (generalReceivingFlow G m C t)) :=
  rfl

/-- Unbinding downstream bound (`⊤`) reduces `sharedReceivingFlow` to `generalReceivingFlow`. -/
@[simp, grind =] theorem sharedReceivingFlow_top (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (t : ℝ) : sharedReceivingFlow G m C ⊤ t = generalReceivingFlow G m C t := by
  rw [sharedReceivingFlow_def]; split_ifs with h
  · exact (generalReceivingFlow_of_lt G m C (sub_lt_zero.1 h)).symm
  · rfl

/-- Evaluation of `sharedReceivingFlow` at a finite internal boundary bound `(d : WithTop ℝ)`. -/
@[simp, grind =] theorem sharedReceivingFlow_coe (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (d t : ℝ) :
    sharedReceivingFlow G m C (d : WithTop ℝ) t =
      if t - G.length / (G.fd m).waveSpeed < 0 then (G.fd m).jamDensity * G.length
      else min (generalReceivingFlow G m C t) d := rfl

/-- Shared-ROW receiving flow never exceeds dedicated-ROW receiving flow. -/
theorem sharedReceivingFlow_le_generalReceivingFlow (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (barNd : WithTop ℝ) (t : ℝ) :
    sharedReceivingFlow G m C barNd t ≤ generalReceivingFlow G m C t := by
  cases barNd with
  | top => simp
  | coe d =>
    rw [sharedReceivingFlow_coe]; split_ifs with h
    · rw [generalReceivingFlow_of_lt G m C (sub_lt_zero.1 h)]
    · exact min_le_left _ _

/-- Literal printed shared right-of-way cumulative receiving flow retaining `s * (L / w)`. -/
noncomputable def sharedReceivingFlowLiteral (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (barNd : WithTop ℝ) (t : ℝ) : ℝ :=
  if t - G.length / (G.fd m).waveSpeed < 0 then (G.fd m).jamDensity * G.length
  else barNd.recTopCoe (generalReceivingFlowLiteral G m C t)
    (min (generalReceivingFlowLiteral G m C t))

/-- Unfolding equation for `sharedReceivingFlowLiteral`. -/
theorem sharedReceivingFlowLiteral_def (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (barNd : WithTop ℝ) (t : ℝ) :
    sharedReceivingFlowLiteral G m C barNd t =
      if t - G.length / (G.fd m).waveSpeed < 0 then (G.fd m).jamDensity * G.length
      else barNd.recTopCoe (generalReceivingFlowLiteral G m C t)
        (min (generalReceivingFlowLiteral G m C t)) := rfl

/-- When `barNd = ⊤`, `sharedReceivingFlowLiteral` recovers `generalReceivingFlowLiteral`. -/
@[simp, grind =] theorem sharedReceivingFlowLiteral_top (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (t : ℝ) :
    sharedReceivingFlowLiteral G m C ⊤ t = generalReceivingFlowLiteral G m C t := by
  rw [sharedReceivingFlowLiteral_def]; split_ifs with h
  · exact (generalReceivingFlowLiteral_of_lt G m C (sub_lt_zero.1 h)).symm
  · rfl

/-- Evaluation of `sharedReceivingFlowLiteral` at a finite bound `(d : WithTop ℝ)`. -/
@[simp, grind =] theorem sharedReceivingFlowLiteral_coe (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (d t : ℝ) :
    sharedReceivingFlowLiteral G m C (d : WithTop ℝ) t =
      if t - G.length / (G.fd m).waveSpeed < 0 then (G.fd m).jamDensity * G.length
      else min (generalReceivingFlowLiteral G m C t) d := rfl

/-! ### Characteristic wave intersections and internal boundary algorithms -/

/-- Space-time intersection `(x_A, t_A)` of `x = v_t * (τ - t_b)` and `x = w_r * (t - τ)`. -/
noncomputable def alg3PointA (v_t w_r t t_b : ℝ) : ℝ × ℝ :=
  (v_t * w_r * (t - t_b) / (v_t + w_r), (v_t * t_b + w_r * t) / (v_t + w_r))

/-- Unfolding equation for `alg3PointA`. -/
theorem alg3PointA_def (v_t w_r t t_b : ℝ) :
    alg3PointA v_t w_r t t_b =
      (v_t * w_r * (t - t_b) / (v_t + w_r), (v_t * t_b + w_r * t) / (v_t + w_r)) := rfl

/-- Spatial coordinate `x_A` of `alg3PointA`. -/
@[simp, grind =] theorem alg3PointA_fst (v_t w_r t t_b : ℝ) :
    (alg3PointA v_t w_r t t_b).1 = v_t * w_r * (t - t_b) / (v_t + w_r) := rfl

/-- Temporal coordinate `t_A` of `alg3PointA`. -/
@[simp, grind =] theorem alg3PointA_snd (v_t w_r t t_b : ℝ) :
    (alg3PointA v_t w_r t t_b).2 = (v_t * t_b + w_r * t) / (v_t + w_r) := rfl

/-- Exact trajectory and wave equations for `alg3PointA` whenever `v_t + w_r ≠ 0`. -/
theorem alg3PointA_wave_eqs {v_t w_r t t_b : ℝ} (hsum : v_t + w_r ≠ 0) :
    (alg3PointA v_t w_r t t_b).1 = v_t * ((alg3PointA v_t w_r t t_b).2 - t_b) ∧
      (alg3PointA v_t w_r t t_b).1 = w_r * (t - (alg3PointA v_t w_r t t_b).2) := by
  simp only [alg3PointA_fst, alg3PointA_snd]; constructor <;> · field_simp [hsum]; ring

/-- Unique characterization of `alg3PointA` when `v_t + w_r ≠ 0`. -/
theorem eq_alg3PointA_iff {v_t w_r t t_b : ℝ} (hsum : v_t + w_r ≠ 0) (p : ℝ × ℝ) :
    p = alg3PointA v_t w_r t t_b ↔ p.1 = v_t * (p.2 - t_b) ∧ p.1 = w_r * (t - p.2) := by
  refine ⟨by rintro rfl; exact alg3PointA_wave_eqs hsum, fun ⟨h1, h2⟩ ↦ ?_⟩
  ext
  · rw [alg3PointA_fst, eq_div_iff hsum]; linarith [congrArg (w_r * ·) h1, congrArg (v_t * ·) h2]
  · rw [alg3PointA_snd, eq_div_iff hsum]; linarith

/-- Strict interior bounds `0 < x_A < L` and `t_b < t_A < t` for `alg3PointA`. -/
theorem alg3PointA_bounds {L v_t w_r t t_b : ℝ} (hvt : 0 < v_t) (hwr : 0 < w_r)
    (hlo : t - L / w_r - L / v_t < t_b) (hhi : t_b < t) :
    0 < (alg3PointA v_t w_r t t_b).1 ∧ (alg3PointA v_t w_r t t_b).1 < L ∧
      t_b < (alg3PointA v_t w_r t t_b).2 ∧ (alg3PointA v_t w_r t t_b).2 < t := by
  have hsum : 0 < v_t + w_r := add_pos hvt hwr
  simp only [alg3PointA_fst, alg3PointA_snd]
  refine ⟨div_pos (mul_pos (mul_pos hvt hwr) (sub_pos.2 hhi)) hsum, ?_,
    by rw [lt_div_iff₀ hsum]; nlinarith, by rw [div_lt_iff₀ hsum]; nlinarith⟩
  rw [div_lt_iff₀ hsum]
  have hmul := mul_lt_mul_of_pos_left (by linarith : t - t_b < L / w_r + L / v_t) (mul_pos hvt hwr)
  have hrhs : v_t * w_r * (L / w_r + L / v_t) = L * (v_t + w_r) := by
    have h1 := hvt.ne'; have h2 := hwr.ne'; field_simp [h1, h2]
  linarith

/-- For `0 < v_t` and `0 < w_r`, `t - (L - x_A) / w_r` exceeds `t_A` iff `L / 2 < x_A`. -/
theorem alg3Line770_evalTime_gt_tA_iff {L v_t w_r t t_b : ℝ} (hvt : 0 < v_t) (hwr : 0 < w_r) :
    (alg3PointA v_t w_r t t_b).2 < t - (L - (alg3PointA v_t w_r t t_b).1) / w_r ↔
      L / 2 < (alg3PointA v_t w_r t t_b).1 := by
  have hcong := (alg3PointA_wave_eqs (t := t) (t_b := t_b) (add_pos hvt hwr).ne').2
  set xA := (alg3PointA v_t w_r t t_b).1; set tA := (alg3PointA v_t w_r t t_b).2
  have hdiff : t - tA = xA / w_r := (eq_div_iff hwr.ne').2 (by linarith)
  constructor <;> intro hlt
  · linarith [(div_lt_div_iff_of_pos_right hwr).1 (by linarith : (L - xA) / w_r < xA / w_r)]
  · linarith [(div_lt_div_iff_of_pos_right hwr).2 (by linarith : L - xA < xA)]

/-- Benchmark counterexample (`L = 320`, `v_t = 8`, `v_r = 14`, `w_r = 28 / 5`, `t = 60`, `t_b = 0`)
where `L / 2 < x_A < L` forces `t - x_A / v_r` and `t - (L - x_A) / w_r` above `t_A`. -/
theorem alg3Line770_future_time_counterexample :
    let pA := alg3PointA 8 (28 / 5) 60 0
    (60 : ℝ) - 320 / (28 / 5) - 320 / 8 < 0 ∧ (0 : ℝ) < 60 ∧ 320 / 2 < pA.1 ∧ pA.1 < 320 ∧
      pA.2 < 60 - pA.1 / 14 ∧ pA.2 < 60 - (320 - pA.1) / (28 / 5) := by norm_num [alg3PointA_def]

/-- Literal printed upstream intersection coordinates omitting the link-length offset `L`. -/
noncomputable def alg3PointBLiteral (v_t v_r t t_b : ℝ) : ℝ × ℝ :=
  (v_t * v_r * (t - t_b) / (v_r - v_t), (v_t * t_b - v_r * t) / (v_t - v_r))

/-- Unfolding equation for `alg3PointBLiteral`. -/
theorem alg3PointBLiteral_def (v_t v_r t t_b : ℝ) :
    alg3PointBLiteral v_t v_r t t_b =
      (v_t * v_r * (t - t_b) / (v_r - v_t), (v_t * t_b - v_r * t) / (v_t - v_r)) := rfl

/-- Spatial coordinate of `alg3PointBLiteral`. -/
@[simp, grind =] theorem alg3PointBLiteral_fst (v_t v_r t t_b : ℝ) :
    (alg3PointBLiteral v_t v_r t t_b).1 = v_t * v_r * (t - t_b) / (v_r - v_t) := rfl

/-- Temporal coordinate of `alg3PointBLiteral`. -/
@[simp, grind =] theorem alg3PointBLiteral_snd (v_t v_r t t_b : ℝ) :
    (alg3PointBLiteral v_t v_r t t_b).2 = (v_t * t_b - v_r * t) / (v_t - v_r) := rfl

/-- Whenever `0 < v_t < v_r` and `t_b < t`, `alg3PointBLiteral` satisfies `t < t_{B,lit}`. -/
theorem alg3PointBLiteral_snd_gt_of_lt {v_t v_r t t_b : ℝ} (hvt : 0 < v_t) (hvr : v_t < v_r)
    (htb : t_b < t) : t < (alg3PointBLiteral v_t v_r t t_b).2 := by
  rw [alg3PointBLiteral_snd]; have hden : 0 < v_r - v_t := sub_pos.2 hvr
  have heq : (v_t * t_b - v_r * t) / (v_t - v_r) = (v_r * t - v_t * t_b) / (v_r - v_t) := by
    have hne : v_t - v_r ≠ 0 := by linarith
    field_simp [hne, hden.ne']; ring
  rw [heq, lt_div_iff₀ hden]; nlinarith

/-- Benchmark counterexample (`v_t = 8`, `v_r = 14`, `w_r = 28 / 5`, `L = 320`, `t = 40`, `t_b = 5`)
where `x_{B,lit} > L`, `t_{B,lit} > t`, and `t - (L - x_{B,lit}) / w_r > t`. -/
theorem alg3PointBLiteral_counterexample :
    let pB := alg3PointBLiteral 8 14 40 5
    (40 : ℝ) - 320 / 8 ≤ 5 ∧ (5 : ℝ) < 40 - 320 / 14 ∧
      320 < pB.1 ∧ 40 < pB.2 ∧ 40 < 40 - (320 - pB.1) / (28 / 5) := by
  norm_num [alg3PointBLiteral_def]

/-- Repaired intersection `(x_B, t_B)` of `x = v_t * (τ - t_b)` and `L - x = v_r * (t - τ)`. -/
noncomputable def alg3PointB (L v_t v_r t t_b : ℝ) : ℝ × ℝ :=
  ((v_t * v_r * (t - t_b) - v_t * L) / (v_r - v_t), (v_r * t - v_t * t_b - L) / (v_r - v_t))

/-- Unfolding equation for `alg3PointB`. -/
theorem alg3PointB_def (L v_t v_r t t_b : ℝ) :
    alg3PointB L v_t v_r t t_b =
      ((v_t * v_r * (t - t_b) - v_t * L) / (v_r - v_t),
        (v_r * t - v_t * t_b - L) / (v_r - v_t)) := rfl

/-- Spatial coordinate `x_B` of `alg3PointB`. -/
@[simp, grind =] theorem alg3PointB_fst (L v_t v_r t t_b : ℝ) :
    (alg3PointB L v_t v_r t t_b).1 = (v_t * v_r * (t - t_b) - v_t * L) / (v_r - v_t) := rfl

/-- Temporal coordinate `t_B` of `alg3PointB`. -/
@[simp, grind =] theorem alg3PointB_snd (L v_t v_r t t_b : ℝ) :
    (alg3PointB L v_t v_r t t_b).2 = (v_r * t - v_t * t_b - L) / (v_r - v_t) := rfl

/-- Exact characteristic equations for `alg3PointB` whenever `v_r ≠ v_t`. -/
theorem alg3PointB_wave_eqs {L v_t v_r t t_b : ℝ} (hdiff : v_r - v_t ≠ 0) :
    (alg3PointB L v_t v_r t t_b).1 = v_t * ((alg3PointB L v_t v_r t t_b).2 - t_b) ∧
      L - (alg3PointB L v_t v_r t t_b).1 = v_r * (t - (alg3PointB L v_t v_r t t_b).2) := by
  simp only [alg3PointB_fst, alg3PointB_snd]; constructor <;> · field_simp [hdiff]; ring

/-- Unique characterization of `alg3PointB` when `v_r ≠ v_t`. -/
theorem eq_alg3PointB_iff {L v_t v_r t t_b : ℝ} (hdiff : v_r - v_t ≠ 0) (p : ℝ × ℝ) :
    p = alg3PointB L v_t v_r t t_b ↔ p.1 = v_t * (p.2 - t_b) ∧ L - p.1 = v_r * (t - p.2) := by
  refine ⟨by rintro rfl; exact alg3PointB_wave_eqs hdiff, fun ⟨h1, h2⟩ ↦ ?_⟩
  ext
  · rw [alg3PointB_fst, eq_div_iff hdiff]; linarith [congrArg (v_r * ·) h1, congrArg (v_t * ·) h2]
  · rw [alg3PointB_snd, eq_div_iff hdiff]; linarith

/-- Space-time bounds `0 < x_B ≤ L` and `t_b < t_B ≤ t` for `alg3PointB`. -/
theorem alg3PointB_bounds {L v_t v_r t t_b : ℝ} (hvt : 0 < v_t) (hvr : v_t < v_r)
    (hlo : t - L / v_t ≤ t_b) (hhi : t_b < t - L / v_r) :
    0 < (alg3PointB L v_t v_r t t_b).1 ∧ (alg3PointB L v_t v_r t t_b).1 ≤ L ∧
      t_b < (alg3PointB L v_t v_r t t_b).2 ∧ (alg3PointB L v_t v_r t t_b).2 ≤ t := by
  have hden : 0 < v_r - v_t := sub_pos.2 hvr
  have hnum_pos : 0 < v_r * (t - t_b) - L := by
    linarith [(div_lt_iff₀ (hvt.trans hvr)).1 (by linarith : L / v_r < t - t_b)]
  have hnum_le : v_t * (t - t_b) ≤ L := by
    linarith [(le_div_iff₀ hvt).1 (by linarith : t - t_b ≤ L / v_t)]
  simp only [alg3PointB_fst, alg3PointB_snd]
  refine ⟨?_, by rw [div_le_iff₀ hden]; nlinarith,
    by rw [lt_div_iff₀ hden]; linarith, by rw [div_le_iff₀ hden]; linarith⟩
  rw [show v_t * v_r * (t - t_b) - v_t * L = v_t * (v_r * (t - t_b) - L) by ring]
  exact div_pos (mul_pos hvt hnum_pos) hden

/-- Strict interior bounds `0 < x_B < L` and `t_b < t_B < t` for `alg3PointB`. -/
theorem alg3PointB_strict_bounds {L v_t v_r t t_b : ℝ} (hvt : 0 < v_t)
    (hvr : v_t < v_r) (hlo : t - L / v_t < t_b) (hhi : t_b < t - L / v_r) :
    0 < (alg3PointB L v_t v_r t t_b).1 ∧ (alg3PointB L v_t v_r t t_b).1 < L ∧
      t_b < (alg3PointB L v_t v_r t t_b).2 ∧ (alg3PointB L v_t v_r t t_b).2 < t := by
  obtain ⟨hx0, _, htb, _⟩ := alg3PointB_bounds hvt hvr hlo.le hhi
  have hden : 0 < v_r - v_t := sub_pos.2 hvr
  have hnum_lt : v_t * (t - t_b) < L := by
    linarith [(lt_div_iff₀ hvt).1 (by linarith : t - t_b < L / v_t)]
  exact ⟨hx0, by rw [alg3PointB_fst, div_lt_iff₀ hden]; nlinarith, htb,
    by rw [alg3PointB_snd, div_lt_iff₀ hden]; linarith⟩

/-- For `0 < v_t < v_r`, `t - x_B / v_r` strictly exceeds `t_B` iff `x_B < L / 2`. -/
theorem alg3Line776_evalTime_gt_tB_iff {L v_t v_r t t_b : ℝ} (hvt : 0 < v_t) (hvr : v_t < v_r) :
    (alg3PointB L v_t v_r t t_b).2 < t - (alg3PointB L v_t v_r t t_b).1 / v_r ↔
      (alg3PointB L v_t v_r t t_b).1 < L / 2 := by
  have hvr_pos : 0 < v_r := hvt.trans hvr
  have hwave := (alg3PointB_wave_eqs (L := L) (t := t) (t_b := t_b) (sub_pos.2 hvr).ne').2
  set xB := (alg3PointB L v_t v_r t t_b).1; set tB := (alg3PointB L v_t v_r t t_b).2
  have hdiff : t - tB = (L - xB) / v_r := (eq_div_iff hvr_pos.ne').2 (by linarith)
  constructor <;> intro hlt
  · linarith [(div_lt_div_iff_of_pos_right hvr_pos).1 (by linarith : xB / v_r < (L - xB) / v_r)]
  · linarith [(div_lt_div_iff_of_pos_right hvr_pos).2 (by linarith : xB < L - xB)]

/-- Benchmark counterexample (`L = 320`, `v_t = 8`, `v_r = 14`, `t = 40`, `t_b = 10`) where
`0 < x_B < L / 2`, so `t - x_B / v_r` strictly exceeds `t_B`. -/
theorem alg3Line776_future_time_counterexample :
    let pB := alg3PointB 320 8 14 40 10
    (40 : ℝ) - 320 / 8 ≤ 10 ∧ (10 : ℝ) < 40 - 320 / 14 ∧
      0 < pB.1 ∧ pB.1 < 320 / 2 ∧ pB.2 < 40 - pB.1 / 14 := by norm_num [alg3PointB_def]

/-- Intersection `(x_D, t_D)` of `x = v_r * (τ - t_C)` and `L - x = v' * (t - τ)`. -/
noncomputable def alg4PointD (L v_r v' t t_C : ℝ) : ℝ × ℝ :=
  ((v_r * L - v_r * v' * (t - t_C)) / (v_r - v'), t_C + (L - v' * (t - t_C)) / (v_r - v'))

/-- Unfolding equation for `alg4PointD`. -/
theorem alg4PointD_def (L v_r v' t t_C : ℝ) :
    alg4PointD L v_r v' t t_C =
      ((v_r * L - v_r * v' * (t - t_C)) / (v_r - v'),
        t_C + (L - v' * (t - t_C)) / (v_r - v')) := rfl

/-- Spatial coordinate `x_D` of `alg4PointD`. -/
@[simp, grind =] theorem alg4PointD_fst (L v_r v' t t_C : ℝ) :
    (alg4PointD L v_r v' t t_C).1 = (v_r * L - v_r * v' * (t - t_C)) / (v_r - v') := rfl

/-- Temporal coordinate `t_D` of `alg4PointD`. -/
@[simp, grind =] theorem alg4PointD_snd (L v_r v' t t_C : ℝ) :
    (alg4PointD L v_r v' t t_C).2 = t_C + (L - v' * (t - t_C)) / (v_r - v') := rfl

/-- Exact trajectory equations for `alg4PointD` whenever `v_r ≠ v'`. -/
theorem alg4PointD_wave_eqs {L v_r v' t t_C : ℝ} (hdiff : v_r - v' ≠ 0) :
    (alg4PointD L v_r v' t t_C).1 = v_r * ((alg4PointD L v_r v' t t_C).2 - t_C) ∧
      L - (alg4PointD L v_r v' t t_C).1 = v' * (t - (alg4PointD L v_r v' t t_C).2) := by
  simp only [alg4PointD_fst, alg4PointD_snd]; constructor <;> · field_simp [hdiff]; ring

/-- Unique characterization of `alg4PointD` when `v_r ≠ v'`. -/
theorem eq_alg4PointD_iff {L v_r v' t t_C : ℝ} (hdiff : v_r - v' ≠ 0) (p : ℝ × ℝ) :
    p = alg4PointD L v_r v' t t_C ↔ p.1 = v_r * (p.2 - t_C) ∧ L - p.1 = v' * (t - p.2) := by
  refine ⟨by rintro rfl; exact alg4PointD_wave_eqs hdiff, fun ⟨h1, h2⟩ ↦ ?_⟩
  ext
  · rw [alg4PointD_fst, eq_div_iff hdiff]; linarith [congrArg (v' * ·) h1, congrArg (v_r * ·) h2]
  · rw [alg4PointD_snd]; linarith [(eq_div_iff hdiff).2 (by linarith : (p.2 - t_C) * (v_r - v') =
      L - v' * (t - t_C))]

/-- Strict interior bounds `0 < x_D < L` and `t_C < t_D < t` for `alg4PointD`. -/
theorem alg4PointD_bounds {L v_r v' t t_C : ℝ} (hv' : 0 < v') (hvr : v' < v_r)
    (hlo : t - L / v' < t_C) (hhi : t_C < t - L / v_r) :
    0 < (alg4PointD L v_r v' t t_C).1 ∧ (alg4PointD L v_r v' t t_C).1 < L ∧
      t_C < (alg4PointD L v_r v' t t_C).2 ∧ (alg4PointD L v_r v' t t_C).2 < t := by
  have hden : 0 < v_r - v' := sub_pos.2 hvr; have hvr_pos : 0 < v_r := hv'.trans hvr
  have h1 : v' * (t - t_C) < L := by linarith [(lt_div_iff₀ hv').1 (by linarith : t - t_C < L / v')]
  have h2 : L < v_r * (t - t_C) := by
    linarith [(div_lt_iff₀ hvr_pos).1 (by linarith : L / v_r < t - t_C)]
  have htD_gt : 0 < (L - v' * (t - t_C)) / (v_r - v') := div_pos (by linarith) hden
  simp only [alg4PointD_fst, alg4PointD_snd]
  refine ⟨?_, by rw [div_lt_iff₀ hden]; nlinarith, by linarith, ?_⟩
  · rw [show v_r * L - v_r * v' * (t - t_C) = v_r * (L - v' * (t - t_C)) by ring]
    exact div_pos (mul_pos hvr_pos (by linarith)) hden
  · have hsub : t - (t_C + (L - v' * (t - t_C)) / (v_r - v')) =
        (v_r * (t - t_C) - L) / (v_r - v') := by field_simp [hden.ne']; ring
    linarith [div_pos (by linarith : 0 < v_r * (t - t_C) - L) hden]

/-! ### Tram entry time identification and road internal boundary conditions -/

/-- Strict-past times `s < t` where tramway inflow is strictly below `C_tram.pastInflowSup t`. -/
def alg3TramPreEntrySet (C_tram : LinkCurves) (t : ℝ) : Set ℝ :=
  {s ∈ Set.Iio t | C_tram.inflow s < C_tram.pastInflowSup t}

/-- Unfolding equation for `alg3TramPreEntrySet`. -/
theorem alg3TramPreEntrySet_def (C_tram : LinkCurves) (t : ℝ) :
    alg3TramPreEntrySet C_tram t = {s ∈ Set.Iio t | C_tram.inflow s < C_tram.pastInflowSup t} := rfl

/-- Membership characterization for `alg3TramPreEntrySet`. -/
@[simp, grind =] theorem mem_alg3TramPreEntrySet_iff {C_tram : LinkCurves} {t s : ℝ} :
    s ∈ alg3TramPreEntrySet C_tram t ↔ s < t ∧ C_tram.inflow s < C_tram.pastInflowSup t := Iff.rfl

/-- By monotonicity, `alg3TramPreEntrySet` equals `{s | C_tram.inflow s < pastInflowSup t}`. -/
theorem alg3TramPreEntrySet_eq (C_tram : LinkCurves) (t : ℝ) :
    alg3TramPreEntrySet C_tram t = {s : ℝ | C_tram.inflow s < C_tram.pastInflowSup t} := by
  ext s; simp only [mem_alg3TramPreEntrySet_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hlt; by_contra hge
  exact hlt.not_ge ((C_tram.pastInflowSup_le_inflow t).trans (C_tram.inflow_mono (not_lt.1 hge)))

/-- Most recent tramway upstream entry time prior to `t`, returning `some (sSup ...)` when
`alg3TramPreEntrySet C_tram t` is nonempty and `none` otherwise. -/
noncomputable def alg3TramEntryTime? (C_tram : LinkCurves) (t : ℝ) : Option ℝ := by
  classical
  exact if (alg3TramPreEntrySet C_tram t).Nonempty then
    some (sSup (alg3TramPreEntrySet C_tram t)) else none

private lemma alg3TramEntryTime?_of_nonempty {C_tram : LinkCurves} {t : ℝ}
    (hne : (alg3TramPreEntrySet C_tram t).Nonempty) :
    alg3TramEntryTime? C_tram t = some (sSup (alg3TramPreEntrySet C_tram t)) := by
  classical dsimp [alg3TramEntryTime?]; rw [ite_eq_left hne]

private lemma alg3TramEntryTime?_of_not_nonempty {C_tram : LinkCurves} {t : ℝ}
    (hemp : ¬ (alg3TramPreEntrySet C_tram t).Nonempty) : alg3TramEntryTime? C_tram t = none := by
  classical dsimp [alg3TramEntryTime?]; rw [ite_eq_right hemp]

/-- Characterization of `alg3TramEntryTime? C_tram t = some t_b`. -/
theorem alg3TramEntryTime?_eq_some_iff {C_tram : LinkCurves} {t t_b : ℝ} :
    alg3TramEntryTime? C_tram t = some t_b ↔
      (alg3TramPreEntrySet C_tram t).Nonempty ∧ sSup (alg3TramPreEntrySet C_tram t) = t_b := by
  by_cases hne : (alg3TramPreEntrySet C_tram t).Nonempty
  · rw [alg3TramEntryTime?_of_nonempty hne, Option.some.injEq]
    exact ⟨fun h ↦ ⟨hne, h⟩, fun h ↦ h.2⟩
  · rw [alg3TramEntryTime?_of_not_nonempty hne]; exact ⟨by rintro ⟨⟩, fun h ↦ absurd h.1 hne⟩

/-- On an empty tramway link, no tram entry time exists prior to `t`. -/
@[simp, grind =] theorem alg3TramEntryTime?_empty (t : ℝ) :
    alg3TramEntryTime? LinkCurves.empty t = none := by
  apply alg3TramEntryTime?_of_not_nonempty; rintro ⟨_, -, hlt⟩; simp at hlt

/-- Any identified tram entry time `t_b` satisfies `t_b ≤ t`. -/
theorem alg3TramEntryTime?_le_of_eq_some {C_tram : LinkCurves} {t t_b : ℝ}
    (h : alg3TramEntryTime? C_tram t = some t_b) : t_b ≤ t := by
  obtain ⟨hne, rfl⟩ := alg3TramEntryTime?_eq_some_iff.1 h; exact csSup_le hne fun _ hs ↦ hs.1.le

/-- For `t ≤ t₁`, `alg3TramEntryTime?` on `LinkCurves.singleArrival t₁` returns `none`. -/
@[simp, grind =] theorem alg3TramEntryTime?_singleArrival_of_le {t t₁ : ℝ} (hle : t ≤ t₁) :
    alg3TramEntryTime? (LinkCurves.singleArrival t₁) t = none := by
  apply alg3TramEntryTime?_of_not_nonempty; rintro ⟨s, hs, hlt⟩
  rw [LinkCurves.singleArrival_pastInflowSup_of_le hle, LinkCurves.singleArrival_inflow,
    ite_eq_left (hs.trans_le hle)] at hlt; exact lt_irrefl 0 hlt

/-- For `t₁ < t`, `alg3TramEntryTime?` on `LinkCurves.singleArrival t₁` recovers `some t₁`. -/
@[simp, grind =] theorem alg3TramEntryTime?_singleArrival_of_lt {t₁ t : ℝ} (hlt : t₁ < t) :
    alg3TramEntryTime? (LinkCurves.singleArrival t₁) t = some t₁ := by
  have hset : alg3TramPreEntrySet (LinkCurves.singleArrival t₁) t = Set.Iio t₁ := by
    ext s; rw [mem_alg3TramPreEntrySet_iff, LinkCurves.singleArrival_pastInflowSup_of_lt hlt,
      LinkCurves.singleArrival_inflow, Set.mem_Iio]
    split_ifs with hs
    · exact ⟨fun _ ↦ hs, fun _ ↦ ⟨hs.trans hlt, zero_lt_one⟩⟩
    · exact ⟨fun h ↦ absurd h.2 (lt_irrefl 1), fun h ↦ absurd h hs⟩
  have hne : (alg3TramPreEntrySet (LinkCurves.singleArrival t₁) t).Nonempty :=
    hset ▸ ⟨t₁ - 1, Set.mem_Iio.2 (by linarith)⟩
  rw [alg3TramEntryTime?_of_nonempty hne, hset, Option.some.injEq]
  refine le_antisymm (csSup_le ⟨t₁ - 1, Set.mem_Iio.2 (by linarith)⟩ fun _ hs ↦ hs.le) ?_
  by_contra hlt_sup; push Not at hlt_sup
  have hm : (sSup (Set.Iio t₁) + t₁) / 2 ∈ Set.Iio t₁ := Set.mem_Iio.2 (by linarith)
  linarith [le_csSup (⟨t₁, fun _ hs ↦ hs.le⟩ : BddAbove (Set.Iio t₁)) hm]

/-- Fixed-entry-time road downstream internal boundary evaluator `N̄_d^{[r]}(0, t)` (`WithTop ℝ`)
induced by a slower tram (`v_t < v_r`) entering at `t_b` with relative road pass capacity `q_r`,
evaluated causally at `alg3PointA v_t w_r t t_b`. -/
noncomputable def alg3Step2RoadDownstream (G : LinkGeometry) (C_road : LinkCurves)
    (q_r t_b t : ℝ) : WithTop ℝ :=
  let Fr := G.fd .road; let Ft := G.fd .tram
  if Ft.freeFlowSpeed < Fr.freeFlowSpeed ∧
      t - G.length / Fr.waveSpeed - G.length / Ft.freeFlowSpeed < t_b ∧ t_b < t then
    let pA := alg3PointA Ft.freeFlowSpeed Fr.waveSpeed t t_b
    let nA := min (C_road.inflow (pA.2 - pA.1 / Fr.freeFlowSpeed))
      (min (C_road.inflow t_b + q_r * (pA.2 - t_b))
        (C_road.outflow (pA.2 - (G.length - pA.1) / Fr.waveSpeed) +
          Fr.jamDensity * (G.length - pA.1)))
    ((nA + pA.1 * Fr.jamDensity : ℝ) : WithTop ℝ)
  else ⊤

/-- Unfolding equation for `alg3Step2RoadDownstream`. -/
theorem alg3Step2RoadDownstream_def (G : LinkGeometry) (C_road : LinkCurves) (q_r t_b t : ℝ) :
    alg3Step2RoadDownstream G C_road q_r t_b t =
      if (G.fd .tram).freeFlowSpeed < (G.fd .road).freeFlowSpeed ∧
          t - G.length / (G.fd .road).waveSpeed - G.length / (G.fd .tram).freeFlowSpeed < t_b ∧
          t_b < t then
        let pA := alg3PointA (G.fd .tram).freeFlowSpeed (G.fd .road).waveSpeed t t_b
        ((min (C_road.inflow (pA.2 - pA.1 / (G.fd .road).freeFlowSpeed))
            (min (C_road.inflow t_b + q_r * (pA.2 - t_b))
              (C_road.outflow (pA.2 - (G.length - pA.1) / (G.fd .road).waveSpeed) +
                (G.fd .road).jamDensity * (G.length - pA.1))) +
            pA.1 * (G.fd .road).jamDensity : ℝ) : WithTop ℝ)
      else ⊤ := rfl

/-- Outside the active slower-tram downstream window, `alg3Step2RoadDownstream` is `⊤`. -/
theorem alg3Step2RoadDownstream_of_not_mem (G : LinkGeometry) (C_road : LinkCurves) (q_r t_b t : ℝ)
    (h : ¬ ((G.fd .tram).freeFlowSpeed < (G.fd .road).freeFlowSpeed ∧
      t - G.length / (G.fd .road).waveSpeed - G.length / (G.fd .tram).freeFlowSpeed < t_b ∧
      t_b < t)) : alg3Step2RoadDownstream G C_road q_r t_b t = ⊤ := by
  rw [alg3Step2RoadDownstream_def]; split_ifs; rfl

/-- Before or at the tram entry time (`t ≤ t_b`), `alg3Step2RoadDownstream` is `⊤`. -/
@[simp, grind =] theorem alg3Step2RoadDownstream_of_le (G : LinkGeometry) (C_road : LinkCurves)
    (q_r : ℝ) {t_b t : ℝ} (ht : t ≤ t_b) : alg3Step2RoadDownstream G C_road q_r t_b t = ⊤ :=
  alg3Step2RoadDownstream_of_not_mem G C_road q_r t_b t fun h ↦ h.2.2.not_ge ht

/-- When `v_r ≤ v_t`, `alg3Step2RoadDownstream` is inactive (`⊤`). -/
theorem alg3Step2RoadDownstream_eq_top_of_freeFlowSpeed_le (G : LinkGeometry) (C_road : LinkCurves)
    (q_r t_b t : ℝ) (hle : (G.fd .road).freeFlowSpeed ≤ (G.fd .tram).freeFlowSpeed) :
    alg3Step2RoadDownstream G C_road q_r t_b t = ⊤ :=
  alg3Step2RoadDownstream_of_not_mem G C_road q_r t_b t fun h ↦ h.1.not_ge hle

/-- For `t ≥ L / w_r`, active `alg3Step2RoadDownstream` never exceeds `generalReceivingFlow`. -/
theorem alg3Step2RoadDownstream_le_generalReceivingFlow (G : LinkGeometry) (C_road : LinkCurves)
    (q_r t_b : ℝ) {t : ℝ} (ht : G.length / (G.fd .road).waveSpeed ≤ t)
    (hspeed : (G.fd .tram).freeFlowSpeed < (G.fd .road).freeFlowSpeed)
    (hact : t - G.length / (G.fd .road).waveSpeed - G.length / (G.fd .tram).freeFlowSpeed < t_b ∧
      t_b < t) :
    alg3Step2RoadDownstream G C_road q_r t_b t ≤
      (generalReceivingFlow G .road C_road t : WithTop ℝ) := by
  rw [alg3Step2RoadDownstream_def, ite_eq_left ⟨hspeed, hact⟩,
    generalReceivingFlow_of_le G .road C_road ht, WithTop.coe_le_coe]
  set Fr := G.fd .road; set Ft := G.fd .tram
  set pA := alg3PointA Ft.freeFlowSpeed Fr.waveSpeed t t_b
  have hcong := (alg3PointA_wave_eqs (t := t) (t_b := t_b)
    (add_pos Ft.freeFlowSpeed_pos Fr.waveSpeed_pos).ne').2
  have htime : pA.2 - (G.length - pA.1) / Fr.waveSpeed = t - G.length / Fr.waveSpeed := by
    have hwr : Fr.waveSpeed ≠ 0 := Fr.waveSpeed_pos.ne'; field_simp [hwr]; linarith
  rw [htime]
  linarith [(min_le_right (C_road.inflow (pA.2 - pA.1 / Fr.freeFlowSpeed)) _).trans
    (min_le_right (C_road.inflow t_b + q_r * (pA.2 - t_b))
      (C_road.outflow (t - G.length / Fr.waveSpeed) + Fr.jamDensity * (G.length - pA.1)))]

/-- Fixed-entry-time road upstream internal boundary evaluator `N̄_u^{[r]}(L, t)` (`WithTop ℝ`)
induced by a tram entering at `t_b` with relative road pass capacity `q_r`, evaluated at
`alg3PointB L v_t v_r t t_b`. -/
noncomputable def alg3Step3RoadUpstream (G : LinkGeometry) (C_road : LinkCurves)
    (q_r t_b t : ℝ) : WithTop ℝ :=
  let Fr := G.fd .road; let Ft := G.fd .tram
  if t - G.length / Ft.freeFlowSpeed ≤ t_b ∧ t_b < t - G.length / Fr.freeFlowSpeed then
    let pB := alg3PointB G.length Ft.freeFlowSpeed Fr.freeFlowSpeed t t_b
    let downB := C_road.outflow (pB.2 - (G.length - pB.1) / Fr.waveSpeed) +
      Fr.jamDensity * (G.length - pB.1)
    let nB := min (C_road.inflow (pB.2 - pB.1 / Fr.freeFlowSpeed))
      (min (C_road.inflow t_b + q_r * (pB.2 - t_b)) downB)
    if nB < downB then (nB : WithTop ℝ) else ⊤
  else ⊤

/-- Unfolding equation for `alg3Step3RoadUpstream`. -/
theorem alg3Step3RoadUpstream_def (G : LinkGeometry) (C_road : LinkCurves) (q_r t_b t : ℝ) :
    alg3Step3RoadUpstream G C_road q_r t_b t =
      if t - G.length / (G.fd .tram).freeFlowSpeed ≤ t_b ∧
          t_b < t - G.length / (G.fd .road).freeFlowSpeed then
        let pB := alg3PointB G.length (G.fd .tram).freeFlowSpeed (G.fd .road).freeFlowSpeed t t_b
        let downB := C_road.outflow (pB.2 - (G.length - pB.1) / (G.fd .road).waveSpeed) +
          (G.fd .road).jamDensity * (G.length - pB.1)
        let nB := min (C_road.inflow (pB.2 - pB.1 / (G.fd .road).freeFlowSpeed))
          (min (C_road.inflow t_b + q_r * (pB.2 - t_b)) downB)
        if nB < downB then (nB : WithTop ℝ) else ⊤
      else ⊤ := rfl

/-- Outside the active upstream interaction window, `alg3Step3RoadUpstream` is `⊤`. -/
theorem alg3Step3RoadUpstream_of_not_mem (G : LinkGeometry) (C_road : LinkCurves) (q_r t_b t : ℝ)
    (h : ¬ (t - G.length / (G.fd .tram).freeFlowSpeed ≤ t_b ∧
      t_b < t - G.length / (G.fd .road).freeFlowSpeed)) :
    alg3Step3RoadUpstream G C_road q_r t_b t = ⊤ := by
  rw [alg3Step3RoadUpstream_def]; split_ifs; rfl

/-- When `v_r ≤ v_t`, `alg3Step3RoadUpstream` is inactive (`⊤`). -/
theorem alg3Step3RoadUpstream_eq_top_of_freeFlowSpeed_le (G : LinkGeometry) (C_road : LinkCurves)
    (q_r t_b t : ℝ) (hle : (G.fd .road).freeFlowSpeed ≤ (G.fd .tram).freeFlowSpeed) :
    alg3Step3RoadUpstream G C_road q_r t_b t = ⊤ := by
  apply alg3Step3RoadUpstream_of_not_mem; rintro ⟨hlo, hhi⟩
  linarith [div_le_div_of_nonneg_left G.length_pos.le (G.fd .road).freeFlowSpeed_pos hle]

/-- End-to-end road downstream internal boundary condition `N̄_d^{[r]}(0, t)` (`WithTop ℝ`),
identifying `t_b` via `alg3TramEntryTime?` and evaluating `alg3Step2RoadDownstream`. -/
noncomputable def alg3RoadDownstreamInternal (G : LinkGeometry) (C_road C_tram : LinkCurves)
    (q_r t : ℝ) : WithTop ℝ :=
  match alg3TramEntryTime? C_tram t with
  | some t_b => alg3Step2RoadDownstream G C_road q_r t_b t
  | none => ⊤

/-- Unfolding equation for `alg3RoadDownstreamInternal`. -/
theorem alg3RoadDownstreamInternal_def (G : LinkGeometry) (C_road C_tram : LinkCurves) (q_r t : ℝ) :
    alg3RoadDownstreamInternal G C_road C_tram q_r t =
      match alg3TramEntryTime? C_tram t with
      | some t_b => alg3Step2RoadDownstream G C_road q_r t_b t
      | none => ⊤ := rfl

/-- End-to-end road upstream internal boundary condition `N̄_u^{[r]}(L, t)` (`WithTop ℝ`),
identifying `t_b` via `alg3TramEntryTime?` and evaluating `alg3Step3RoadUpstream`. -/
noncomputable def alg3RoadUpstreamInternal (G : LinkGeometry) (C_road C_tram : LinkCurves)
    (q_r t : ℝ) : WithTop ℝ :=
  match alg3TramEntryTime? C_tram t with
  | some t_b => alg3Step3RoadUpstream G C_road q_r t_b t
  | none => ⊤

/-- Unfolding equation for `alg3RoadUpstreamInternal`. -/
theorem alg3RoadUpstreamInternal_def (G : LinkGeometry) (C_road C_tram : LinkCurves) (q_r t : ℝ) :
    alg3RoadUpstreamInternal G C_road C_tram q_r t =
      match alg3TramEntryTime? C_tram t with
      | some t_b => alg3Step3RoadUpstream G C_road q_r t_b t
      | none => ⊤ := rfl

/-- With an empty tramway link, `alg3RoadDownstreamInternal` is unbinding (`⊤`). -/
@[simp, grind =] theorem alg3RoadDownstreamInternal_empty_tram (G : LinkGeometry)
    (C_road : LinkCurves) (q_r t : ℝ) :
    alg3RoadDownstreamInternal G C_road LinkCurves.empty q_r t = ⊤ := by
  simp [alg3RoadDownstreamInternal_def]

/-- With an empty tramway link, `alg3RoadUpstreamInternal` is unbinding (`⊤`). -/
@[simp, grind =] theorem alg3RoadUpstreamInternal_empty_tram (G : LinkGeometry)
    (C_road : LinkCurves) (q_r t : ℝ) :
    alg3RoadUpstreamInternal G C_road LinkCurves.empty q_r t = ⊤ := by
  simp [alg3RoadUpstreamInternal_def]

/-- When `v_r ≤ v_t` (including equal speeds `v_t = v_r`), `alg3RoadDownstreamInternal` is `⊤`. -/
theorem alg3RoadDownstreamInternal_eq_top_of_freeFlowSpeed_le (G : LinkGeometry)
    (C_road C_tram : LinkCurves) (q_r t : ℝ)
    (hle : (G.fd .road).freeFlowSpeed ≤ (G.fd .tram).freeFlowSpeed) :
    alg3RoadDownstreamInternal G C_road C_tram q_r t = ⊤ := by
  rw [alg3RoadDownstreamInternal_def]; cases alg3TramEntryTime? C_tram t with
  | none => rfl
  | some t_b => exact alg3Step2RoadDownstream_eq_top_of_freeFlowSpeed_le G C_road q_r t_b t hle

/-- When `v_r ≤ v_t` (including equal speeds `v_t = v_r`), `alg3RoadUpstreamInternal` is `⊤`. -/
theorem alg3RoadUpstreamInternal_eq_top_of_freeFlowSpeed_le (G : LinkGeometry)
    (C_road C_tram : LinkCurves) (q_r t : ℝ)
    (hle : (G.fd .road).freeFlowSpeed ≤ (G.fd .tram).freeFlowSpeed) :
    alg3RoadUpstreamInternal G C_road C_tram q_r t = ⊤ := by
  rw [alg3RoadUpstreamInternal_def]; cases alg3TramEntryTime? C_tram t with
  | none => rfl
  | some t_b => exact alg3Step3RoadUpstream_eq_top_of_freeFlowSpeed_le G C_road q_r t_b t hle

/-- When `v_r ≤ v_t`, road sending and receiving flows operate without tram moving-bottleneck
influence. -/
theorem sharedRoadFlows_eq_general_of_freeFlowSpeed_le (G : LinkGeometry)
    (C_road C_tram : LinkCurves) (q_r t : ℝ)
    (hle : (G.fd .road).freeFlowSpeed ≤ (G.fd .tram).freeFlowSpeed) :
    sharedSendingFlow G .road C_road (alg3RoadUpstreamInternal G C_road C_tram q_r t) t =
        generalSendingFlow G .road C_road t ∧
      sharedReceivingFlow G .road C_road (alg3RoadDownstreamInternal G C_road C_tram q_r t) t =
        generalReceivingFlow G .road C_road t := by
  rw [alg3RoadUpstreamInternal_eq_top_of_freeFlowSpeed_le G C_road C_tram q_r t hle,
    alg3RoadDownstreamInternal_eq_top_of_freeFlowSpeed_le G C_road C_tram q_r t hle,
    sharedSendingFlow_top, sharedReceivingFlow_top]; exact ⟨rfl, rfl⟩

/-- After a single-tram arrival at `t_b < t`, `alg3RoadDownstreamInternal` equals
`alg3Step2RoadDownstream` at `t_b`. -/
@[simp, grind =] theorem alg3RoadDownstreamInternal_singleArrival_of_lt (G : LinkGeometry)
    (C_road : LinkCurves) (q_r : ℝ) {t_b t : ℝ} (hlt : t_b < t) :
    alg3RoadDownstreamInternal G C_road (LinkCurves.singleArrival t_b) q_r t =
      alg3Step2RoadDownstream G C_road q_r t_b t := by simp [alg3RoadDownstreamInternal_def, hlt]

/-- For `t ≤ t_b`, `alg3RoadDownstreamInternal` on `LinkCurves.singleArrival t_b` is `⊤`. -/
@[simp, grind =] theorem alg3RoadDownstreamInternal_singleArrival_of_le (G : LinkGeometry)
    (C_road : LinkCurves) (q_r : ℝ) {t t_b : ℝ} (hle : t ≤ t_b) :
    alg3RoadDownstreamInternal G C_road (LinkCurves.singleArrival t_b) q_r t = ⊤ := by
  simp [alg3RoadDownstreamInternal_def, hle]

/-- After a single-tram arrival at `t_b < t`, `alg3RoadUpstreamInternal` equals
`alg3Step3RoadUpstream` at `t_b`. -/
@[simp, grind =] theorem alg3RoadUpstreamInternal_singleArrival_of_lt (G : LinkGeometry)
    (C_road : LinkCurves) (q_r : ℝ) {t_b t : ℝ} (hlt : t_b < t) :
    alg3RoadUpstreamInternal G C_road (LinkCurves.singleArrival t_b) q_r t =
      alg3Step3RoadUpstream G C_road q_r t_b t := by simp [alg3RoadUpstreamInternal_def, hlt]

/-- For `t ≤ t_b`, `alg3RoadUpstreamInternal` on `LinkCurves.singleArrival t_b` is `⊤`. -/
@[simp, grind =] theorem alg3RoadUpstreamInternal_singleArrival_of_le (G : LinkGeometry)
    (C_road : LinkCurves) (q_r : ℝ) {t t_b : ℝ} (hle : t ≤ t_b) :
    alg3RoadUpstreamInternal G C_road (LinkCurves.singleArrival t_b) q_r t = ⊤ := by
  simp [alg3RoadUpstreamInternal_def, hle]

/-- For `t ≥ L / w_r`, when `alg3TramEntryTime? C_tram t = some t_b` lies in the active slower-tram
downstream window, `alg3RoadDownstreamInternal` is bounded above by `generalReceivingFlow`. -/
theorem alg3RoadDownstreamInternal_le_generalReceivingFlow (G : LinkGeometry)
    (C_road C_tram : LinkCurves) (q_r : ℝ) {t_b t : ℝ}
    (hentry : alg3TramEntryTime? C_tram t = some t_b) (ht : G.length / (G.fd .road).waveSpeed ≤ t)
    (hspeed : (G.fd .tram).freeFlowSpeed < (G.fd .road).freeFlowSpeed)
    (hact : t - G.length / (G.fd .road).waveSpeed - G.length / (G.fd .tram).freeFlowSpeed < t_b ∧
      t_b < t) :
    alg3RoadDownstreamInternal G C_road C_tram q_r t ≤
      (generalReceivingFlow G .road C_road t : WithTop ℝ) := by
  rw [alg3RoadDownstreamInternal_def, hentry]
  exact alg3Step2RoadDownstream_le_generalReceivingFlow G C_road q_r t_b ht hspeed hact

/-! ### Road congested-wave identification and tramway internal boundary conditions -/

/-- Instantaneous downstream road traffic outflow rate `∂_t N^{[r]}(L, t)` at the link exit. -/
noncomputable def alg4RoadOutflowRate (C_road : LinkCurves) (t : ℝ) : ℝ := deriv C_road.outflow t

/-- Unfolding equation for `alg4RoadOutflowRate`. -/
theorem alg4RoadOutflowRate_def (C_road : LinkCurves) (t : ℝ) :
    alg4RoadOutflowRate C_road t = deriv C_road.outflow t := rfl

/-- Evaluation of `alg4RoadOutflowRate` when `C_road.outflow` has derivative `q` at `t`. -/
theorem alg4RoadOutflowRate_eq_of_hasDerivAt {C_road : LinkCurves} {t q : ℝ}
    (h : HasDerivAt C_road.outflow q t) : alg4RoadOutflowRate C_road t = q := h.deriv

/-- By monotonicity of cumulative outflow, `alg4RoadOutflowRate` is nonnegative at all times. -/
theorem alg4RoadOutflowRate_nonneg (C_road : LinkCurves) (t : ℝ) :
    0 ≤ alg4RoadOutflowRate C_road t := C_road.outflow_mono.deriv_nonneg

/-- On an empty road link, `alg4RoadOutflowRate` vanishes identically. -/
@[simp, grind =] theorem alg4RoadOutflowRate_empty (t : ℝ) :
    alg4RoadOutflowRate LinkCurves.empty t = 0 := by
  simp [alg4RoadOutflowRate_def, LinkCurves.empty_def]

/-- Congested-branch downstream road density `ρ_j^{[r]} - q^{[r]}(L, t) / w^{[r]}` associated with
`alg4RoadOutflowRate C_road t`. -/
noncomputable def alg4RoadCongestedDensity (G : LinkGeometry) (C_road : LinkCurves) (t : ℝ) : ℝ :=
  (G.fd .road).congestedDensity (alg4RoadOutflowRate C_road t)

/-- Unfolding equation for `alg4RoadCongestedDensity`. -/
theorem alg4RoadCongestedDensity_def (G : LinkGeometry) (C_road : LinkCurves) (t : ℝ) :
    alg4RoadCongestedDensity G C_road t =
      (G.fd .road).congestedDensity (alg4RoadOutflowRate C_road t) := rfl

/-- On an empty road link, `alg4RoadCongestedDensity` equals road jam density `ρ_j^{[r]}`. -/
@[simp, grind =] theorem alg4RoadCongestedDensity_empty (G : LinkGeometry) (t : ℝ) :
    alg4RoadCongestedDensity G LinkCurves.empty t = (G.fd .road).jamDensity := by
  simp [alg4RoadCongestedDensity_def]

/-- When `alg4RoadOutflowRate C_road t < w_r * ρ_j`, `alg4RoadCongestedDensity` is positive. -/
theorem alg4RoadCongestedDensity_pos_of_lt (G : LinkGeometry) (C_road : LinkCurves) {t : ℝ}
    (hq : alg4RoadOutflowRate C_road t < (G.fd .road).waveSpeed * (G.fd .road).jamDensity) :
    0 < alg4RoadCongestedDensity G C_road t := (G.fd .road).congestedDensity_pos_of_lt hq

/-- On a pure triangular road diagram with `alg4RoadOutflowRate C_road t ≤ s^{[r]}`,
`alg4RoadCongestedDensity` is the greatest density in `[0, ρ_j]` with flux equal to outflow rate. -/
theorem isGreatest_preimage_flux_alg4RoadCongestedDensity {G : LinkGeometry} {C_road : LinkCurves}
    {v_f w ρ_j t : ℝ} (hv : 0 < v_f) (hw : 0 < w) (hρ : 0 < ρ_j)
    (hroad : G.fd .road = TriangularFD.ofTriangular v_f w ρ_j hv hw hρ)
    (hqs : alg4RoadOutflowRate C_road t ≤ (G.fd .road).satFlow) :
    IsGreatest {ρ ∈ Set.Icc 0 ρ_j | (G.fd .road).flux ρ = alg4RoadOutflowRate C_road t}
      (alg4RoadCongestedDensity G C_road t) := by
  rw [alg4RoadCongestedDensity_def]; rw [hroad] at hqs ⊢
  exact TriangularFD.isGreatest_preimage_flux_congestedDensity hv hw hρ
    (alg4RoadOutflowRate_nonneg C_road t) hqs

/-- Congested-branch downstream road traffic speed `q^{[r]}(L, t) / ρ^{[r]}(L, t)` associated with
`alg4RoadOutflowRate C_road t` and `alg4RoadCongestedDensity G C_road t`. -/
noncomputable def alg4RoadCongestedSpeed (G : LinkGeometry) (C_road : LinkCurves) (t : ℝ) : ℝ :=
  (G.fd .road).congestedSpeed (alg4RoadOutflowRate C_road t)

/-- Unfolding equation for `alg4RoadCongestedSpeed`. -/
theorem alg4RoadCongestedSpeed_def (G : LinkGeometry) (C_road : LinkCurves) (t : ℝ) :
    alg4RoadCongestedSpeed G C_road t =
      (G.fd .road).congestedSpeed (alg4RoadOutflowRate C_road t) := rfl

/-- Ratio representation `alg4RoadCongestedSpeed = alg4RoadOutflowRate / alg4RoadCongestedDensity`
for downstream road speed. -/
theorem alg4RoadCongestedSpeed_eq_div (G : LinkGeometry) (C_road : LinkCurves) (t : ℝ) :
    alg4RoadCongestedSpeed G C_road t =
      alg4RoadOutflowRate C_road t / alg4RoadCongestedDensity G C_road t := rfl

/-- On an empty road link, `alg4RoadCongestedSpeed` vanishes. -/
@[simp, grind =] theorem alg4RoadCongestedSpeed_empty (G : LinkGeometry) (t : ℝ) :
    alg4RoadCongestedSpeed G LinkCurves.empty t = 0 := by simp [alg4RoadCongestedSpeed_def]

/-- When `alg4RoadOutflowRate C_road t < w_r * ρ_j`, `alg4RoadCongestedSpeed` is nonnegative. -/
theorem alg4RoadCongestedSpeed_nonneg (G : LinkGeometry) (C_road : LinkCurves) {t : ℝ}
    (hq : alg4RoadOutflowRate C_road t < (G.fd .road).waveSpeed * (G.fd .road).jamDensity) :
    0 ≤ alg4RoadCongestedSpeed G C_road t :=
  (G.fd .road).congestedSpeed_nonneg (alg4RoadOutflowRate_nonneg C_road t) hq

/-- On a pure triangular road diagram with `alg4RoadOutflowRate C_road t ≤ s^{[r]}`,
`alg4RoadCongestedSpeed` does not exceed road free-flow speed. -/
theorem alg4RoadCongestedSpeed_le_freeFlowSpeed_of_ofTriangular {G : LinkGeometry}
    {C_road : LinkCurves} {v_f w ρ_j t : ℝ} (hv : 0 < v_f) (hw : 0 < w) (hρ : 0 < ρ_j)
    (hroad : G.fd .road = TriangularFD.ofTriangular v_f w ρ_j hv hw hρ)
    (hqs : alg4RoadOutflowRate C_road t ≤ (G.fd .road).satFlow) :
    alg4RoadCongestedSpeed G C_road t ≤ (G.fd .road).freeFlowSpeed := by
  rw [alg4RoadCongestedSpeed_def]; rw [hroad] at hqs ⊢
  exact TriangularFD.congestedSpeed_le_freeFlowSpeed_of_ofTriangular hv hw hρ hqs

/-- On a pure triangular road diagram with `alg4RoadOutflowRate C_road t < s^{[r]}`,
`alg4RoadCongestedSpeed` is strictly below road free-flow speed. -/
theorem alg4RoadCongestedSpeed_lt_freeFlowSpeed_of_ofTriangular {G : LinkGeometry}
    {C_road : LinkCurves} {v_f w ρ_j t : ℝ} (hv : 0 < v_f) (hw : 0 < w) (hρ : 0 < ρ_j)
    (hroad : G.fd .road = TriangularFD.ofTriangular v_f w ρ_j hv hw hρ)
    (hqs : alg4RoadOutflowRate C_road t < (G.fd .road).satFlow) :
    alg4RoadCongestedSpeed G C_road t < (G.fd .road).freeFlowSpeed := by
  rw [alg4RoadCongestedSpeed_def]; rw [hroad] at hqs ⊢
  exact TriangularFD.congestedSpeed_lt_freeFlowSpeed_of_ofTriangular hv hw hρ hqs

/-- Strict-past times `s < t` at which road upstream inflow matches `C_road.pastOutflowSup t`. -/
def alg4RoadShockOriginSet (C_road : LinkCurves) (t : ℝ) : Set ℝ :=
  {s ∈ Set.Iio t | C_road.inflow s = C_road.pastOutflowSup t}

/-- Unfolding equation for `alg4RoadShockOriginSet`. -/
theorem alg4RoadShockOriginSet_def (C_road : LinkCurves) (t : ℝ) :
    alg4RoadShockOriginSet C_road t =
      {s ∈ Set.Iio t | C_road.inflow s = C_road.pastOutflowSup t} := rfl

/-- Membership characterization for `alg4RoadShockOriginSet`. -/
@[simp, grind =] theorem mem_alg4RoadShockOriginSet_iff {C_road : LinkCurves} {t s : ℝ} :
    s ∈ alg4RoadShockOriginSet C_road t ↔ s < t ∧ C_road.inflow s = C_road.pastOutflowSup t :=
  Iff.rfl

private lemma bddAbove_alg4RoadShockOriginSet (C_road : LinkCurves) (t : ℝ) :
    BddAbove (alg4RoadShockOriginSet C_road t) := ⟨t, fun _ hs ↦ hs.1.le⟩

/-- Upstream road characteristic origin time `t_C` matching `C_road.pastOutflowSup t`, returning
`some (sSup ...)` when `alg4RoadShockOriginSet C_road t` is nonempty and `none` otherwise. -/
noncomputable def alg4RoadShockOriginTime? (C_road : LinkCurves) (t : ℝ) : Option ℝ := by
  classical
  exact if (alg4RoadShockOriginSet C_road t).Nonempty then
    some (sSup (alg4RoadShockOriginSet C_road t)) else none

private lemma alg4RoadShockOriginTime?_of_nonempty {C_road : LinkCurves} {t : ℝ}
    (hne : (alg4RoadShockOriginSet C_road t).Nonempty) :
    alg4RoadShockOriginTime? C_road t = some (sSup (alg4RoadShockOriginSet C_road t)) := by
  classical dsimp [alg4RoadShockOriginTime?]; rw [ite_eq_left hne]

private lemma alg4RoadShockOriginTime?_of_not_nonempty {C_road : LinkCurves} {t : ℝ}
    (hemp : ¬ (alg4RoadShockOriginSet C_road t).Nonempty) :
    alg4RoadShockOriginTime? C_road t = none := by
  classical dsimp [alg4RoadShockOriginTime?]; rw [ite_eq_right hemp]

/-- Characterization of `alg4RoadShockOriginTime? C_road t = some t_C`. -/
theorem alg4RoadShockOriginTime?_eq_some_iff {C_road : LinkCurves} {t t_C : ℝ} :
    alg4RoadShockOriginTime? C_road t = some t_C ↔
      (alg4RoadShockOriginSet C_road t).Nonempty ∧
        sSup (alg4RoadShockOriginSet C_road t) = t_C := by
  by_cases hne : (alg4RoadShockOriginSet C_road t).Nonempty
  · rw [alg4RoadShockOriginTime?_of_nonempty hne, Option.some.injEq]
    exact ⟨fun h ↦ ⟨hne, h⟩, fun h ↦ h.2⟩
  · rw [alg4RoadShockOriginTime?_of_not_nonempty hne]; exact ⟨by rintro ⟨⟩, fun h ↦ absurd h.1 hne⟩

/-- Any identified upstream road shock-origin time `t_C` satisfies `t_C ≤ t`. -/
theorem alg4RoadShockOriginTime?_le_of_eq_some {C_road : LinkCurves} {t t_C : ℝ}
    (h : alg4RoadShockOriginTime? C_road t = some t_C) : t_C ≤ t := by
  obtain ⟨hne, rfl⟩ := alg4RoadShockOriginTime?_eq_some_iff.1 h
  exact csSup_le hne fun _ hs ↦ hs.1.le

private lemma pastOutflowSup_eq_outflow_of_continuousAt {C : LinkCurves} {t : ℝ}
    (hcont : ContinuousAt C.outflow t) : C.pastOutflowSup t = C.outflow t := by
  apply le_antisymm (C.pastOutflowSup_le_outflow t)
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (Ioi_mem_nhds hlt))
  have hball : t - δ / 2 ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, show t - δ / 2 - t = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ)]; linarith
  exact (hsub hball).not_ge (C.outflow_le_pastOutflowSup (by linarith))

/-- For continuous `C_road.inflow` with `s₀ < t`, `C_road.inflow s₀ ≤ C_road.pastOutflowSup t`, and
`C_road.pastOutflowSup t < C_road.inflow t`, `alg4RoadShockOriginTime? C_road t` attains a greatest
strict-past origin time `t_C ∈ [s₀, t)` satisfying `C_road.inflow t_C = C_road.pastOutflowSup t`. -/
theorem exists_alg4RoadShockOriginTime?_of_continuous_inflow {C_road : LinkCurves}
    (hcont : Continuous C_road.inflow) {s₀ t : ℝ} (hs₀ : s₀ < t)
    (hlo : C_road.inflow s₀ ≤ C_road.pastOutflowSup t)
    (hhi : C_road.pastOutflowSup t < C_road.inflow t) :
    ∃ t_C : ℝ, alg4RoadShockOriginTime? C_road t = some t_C ∧
      s₀ ≤ t_C ∧ t_C < t ∧ C_road.inflow t_C = C_road.pastOutflowSup t := by
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc hs₀.le hcont.continuousOn ⟨hlo, hhi.le⟩
  have hs₁_lt : s₁ < t := lt_of_le_of_ne hs₁_mem.2 fun heq ↦ by rw [heq] at hs₁_eq; linarith
  have hne : (alg4RoadShockOriginSet C_road t).Nonempty := ⟨s₁, hs₁_lt, hs₁_eq⟩
  set t_C := sSup (alg4RoadShockOriginSet C_road t)
  have hs₁_le : s₁ ≤ t_C := le_csSup (bddAbove_alg4RoadShockOriginSet C_road t) ⟨hs₁_lt, hs₁_eq⟩
  have htC_le : t_C ≤ t := csSup_le hne fun _ hs ↦ hs.1.le
  have hle : C_road.inflow t_C ≤ C_road.pastOutflowSup t := by
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
      (hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt))
    have hball : t_C - δ / 2 ∈ Metric.ball t_C δ := by
      rw [Metric.mem_ball, Real.dist_eq, show t_C - δ / 2 - t_C = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ)]; linarith
    have hin : C_road.pastOutflowSup t < C_road.inflow (t_C - δ / 2) := hsub hball
    have hub : t_C ≤ t_C - δ / 2 := csSup_le hne fun s hs ↦ by
      by_contra hlt_s; linarith [C_road.inflow_mono (not_le.1 hlt_s).le, hs.2]
    linarith
  have htC_eq : C_road.inflow t_C = C_road.pastOutflowSup t :=
    le_antisymm hle (hs₁_eq ▸ C_road.inflow_mono hs₁_le)
  exact ⟨t_C, alg4RoadShockOriginTime?_of_nonempty hne, hs₁_mem.1.trans hs₁_le,
    lt_of_le_of_ne htC_le fun heq ↦ by rw [heq] at htC_eq; linarith, htC_eq⟩

/-- Fixed-parameter tramway upstream internal boundary evaluator `N̄_u^{[t]}(L, t)` (`WithTop ℝ`)
when `v' < v_t` and `v' < v_r`, evaluated at `alg4PointD L v_r v' t t_C`. -/
noncomputable def alg4Step2TramUpstream (G : LinkGeometry) (C_tram : LinkCurves)
    (v' t_C t : ℝ) : WithTop ℝ :=
  let Fr := G.fd .road; let Ft := G.fd .tram
  if v' < Ft.freeFlowSpeed ∧ v' < Fr.freeFlowSpeed then
    let pD := alg4PointD G.length Fr.freeFlowSpeed v' t t_C
    ((min (C_tram.inflow (pD.2 - pD.1 / Ft.freeFlowSpeed))
        (C_tram.outflow (pD.2 - (G.length - pD.1) / Ft.waveSpeed) +
          Ft.jamDensity * (G.length - pD.1)) : ℝ) : WithTop ℝ)
  else ⊤

/-- Unfolding equation for `alg4Step2TramUpstream`. -/
theorem alg4Step2TramUpstream_def (G : LinkGeometry) (C_tram : LinkCurves) (v' t_C t : ℝ) :
    alg4Step2TramUpstream G C_tram v' t_C t =
      if v' < (G.fd .tram).freeFlowSpeed ∧ v' < (G.fd .road).freeFlowSpeed then
        let pD := alg4PointD G.length (G.fd .road).freeFlowSpeed v' t t_C
        ((min (C_tram.inflow (pD.2 - pD.1 / (G.fd .tram).freeFlowSpeed))
            (C_tram.outflow (pD.2 - (G.length - pD.1) / (G.fd .tram).waveSpeed) +
              (G.fd .tram).jamDensity * (G.length - pD.1)) : ℝ) : WithTop ℝ)
      else ⊤ := rfl

/-- When `v_t ≤ v'`, `alg4Step2TramUpstream` is inactive (`⊤`). -/
@[simp, grind =] theorem alg4Step2TramUpstream_of_le (G : LinkGeometry) (C_tram : LinkCurves)
    (v' t_C t : ℝ) (hv : (G.fd .tram).freeFlowSpeed ≤ v') :
    alg4Step2TramUpstream G C_tram v' t_C t = ⊤ := by
  rw [alg4Step2TramUpstream_def]; split_ifs with h; exacts [absurd h.1 (not_lt.2 hv), rfl]

/-- When `v' < v_t` and `v' < v_r`, `alg4Step2TramUpstream` evaluates the Lax–Hopf minimum at
`alg4PointD`. -/
@[simp, grind =] theorem alg4Step2TramUpstream_of_lt (G : LinkGeometry) (C_tram : LinkCurves)
    (v' t_C t : ℝ) (hvt : v' < (G.fd .tram).freeFlowSpeed) (hvr : v' < (G.fd .road).freeFlowSpeed) :
    alg4Step2TramUpstream G C_tram v' t_C t =
      let pD := alg4PointD G.length (G.fd .road).freeFlowSpeed v' t t_C
      ((min (C_tram.inflow (pD.2 - pD.1 / (G.fd .tram).freeFlowSpeed))
          (C_tram.outflow (pD.2 - (G.length - pD.1) / (G.fd .tram).waveSpeed) +
            (G.fd .tram).jamDensity * (G.length - pD.1)) : ℝ) : WithTop ℝ) := by
  rw [alg4Step2TramUpstream_def]; split_ifs with h; exacts [rfl, absurd ⟨hvt, hvr⟩ h]

/-- End-to-end tramway upstream internal boundary condition `N̄_u^{[t]}(L, t)` (`WithTop ℝ`)
checking `0 < alg4RoadCongestedDensity`, `v' < v_t`, and `v' < v_r`, and evaluating
`alg4Step2TramUpstream` at `alg4RoadShockOriginTime? C_road t`. -/
noncomputable def alg4TramUpstreamInternal (G : LinkGeometry) (C_road C_tram : LinkCurves)
    (t : ℝ) : WithTop ℝ :=
  let ρ_r := alg4RoadCongestedDensity G C_road t; let v' := alg4RoadCongestedSpeed G C_road t
  if 0 < ρ_r ∧ v' < (G.fd .tram).freeFlowSpeed ∧ v' < (G.fd .road).freeFlowSpeed then
    match alg4RoadShockOriginTime? C_road t with
    | some t_C => alg4Step2TramUpstream G C_tram v' t_C t
    | none => ⊤
  else ⊤

/-- Unfolding equation for `alg4TramUpstreamInternal`. -/
theorem alg4TramUpstreamInternal_def (G : LinkGeometry) (C_road C_tram : LinkCurves) (t : ℝ) :
    alg4TramUpstreamInternal G C_road C_tram t =
      if 0 < alg4RoadCongestedDensity G C_road t ∧
          alg4RoadCongestedSpeed G C_road t < (G.fd .tram).freeFlowSpeed ∧
          alg4RoadCongestedSpeed G C_road t < (G.fd .road).freeFlowSpeed then
        match alg4RoadShockOriginTime? C_road t with
        | some t_C => alg4Step2TramUpstream G C_tram (alg4RoadCongestedSpeed G C_road t) t_C t
        | none => ⊤
      else ⊤ := rfl

/-- When `v_t ≤ alg4RoadCongestedSpeed G C_road t`, `alg4TramUpstreamInternal` is `⊤`. -/
@[simp, grind =] theorem alg4TramUpstreamInternal_of_le (G : LinkGeometry)
    (C_road C_tram : LinkCurves) (t : ℝ)
    (hv : (G.fd .tram).freeFlowSpeed ≤ alg4RoadCongestedSpeed G C_road t) :
    alg4TramUpstreamInternal G C_road C_tram t = ⊤ := by
  rw [alg4TramUpstreamInternal_def]; split_ifs with h; exacts [absurd h.2.1 (not_lt.2 hv), rfl]

/-- Under `v_t ≤ v_r` and `alg4RoadOutflowRate C_road t < w_r * ρ_j^{[r]}`, the speed guard in
`alg4TramUpstreamInternal` is equivalent to `alg4RoadCongestedSpeed G C_road t < v_t`. -/
theorem alg4TramUpstreamInternal_guard_iff {G : LinkGeometry} {C_road : LinkCurves} {t : ℝ}
    (hspeed : (G.fd .tram).freeFlowSpeed ≤ (G.fd .road).freeFlowSpeed)
    (hq : alg4RoadOutflowRate C_road t < (G.fd .road).waveSpeed * (G.fd .road).jamDensity) :
    (0 < alg4RoadCongestedDensity G C_road t ∧
        alg4RoadCongestedSpeed G C_road t < (G.fd .tram).freeFlowSpeed ∧
        alg4RoadCongestedSpeed G C_road t < (G.fd .road).freeFlowSpeed) ↔
      alg4RoadCongestedSpeed G C_road t < (G.fd .tram).freeFlowSpeed :=
  ⟨fun h ↦ h.2.1, fun hvt ↦
    ⟨alg4RoadCongestedDensity_pos_of_lt G C_road hq, hvt, hvt.trans_le hspeed⟩⟩

/-- Under `v_t ≤ v_r` and `alg4RoadOutflowRate C_road t < w_r * ρ_j^{[r]}`,
`alg4TramUpstreamInternal` branches solely on `alg4RoadCongestedSpeed G C_road t < v_t`. -/
theorem alg4TramUpstreamInternal_eq_of_freeFlowSpeed_le {G : LinkGeometry}
    {C_road : LinkCurves} (C_tram : LinkCurves) {t : ℝ}
    (hspeed : (G.fd .tram).freeFlowSpeed ≤ (G.fd .road).freeFlowSpeed)
    (hq : alg4RoadOutflowRate C_road t < (G.fd .road).waveSpeed * (G.fd .road).jamDensity) :
    alg4TramUpstreamInternal G C_road C_tram t =
      if alg4RoadCongestedSpeed G C_road t < (G.fd .tram).freeFlowSpeed then
        match alg4RoadShockOriginTime? C_road t with
        | some t_C => alg4Step2TramUpstream G C_tram (alg4RoadCongestedSpeed G C_road t) t_C t
        | none => ⊤
      else ⊤ := by
  rw [alg4TramUpstreamInternal_def]
  by_cases hvt : alg4RoadCongestedSpeed G C_road t < (G.fd .tram).freeFlowSpeed
  · rw [ite_eq_left ((alg4TramUpstreamInternal_guard_iff hspeed hq).2 hvt), ite_eq_left hvt]
  · rw [ite_eq_right (mt (alg4TramUpstreamInternal_guard_iff hspeed hq).1 hvt), ite_eq_right hvt]

/-- On a pure triangular road diagram with `alg4RoadOutflowRate C_road t < s^{[r]}`,
`alg4TramUpstreamInternal` branches solely on `alg4RoadCongestedSpeed G C_road t < v_t`. -/
theorem alg4TramUpstreamInternal_eq_of_ofTriangular {G : LinkGeometry} {C_road : LinkCurves}
    (C_tram : LinkCurves) {v_f w ρ_j t : ℝ} (hv : 0 < v_f) (hw : 0 < w) (hρ : 0 < ρ_j)
    (hroad : G.fd .road = TriangularFD.ofTriangular v_f w ρ_j hv hw hρ)
    (hqs : alg4RoadOutflowRate C_road t < (G.fd .road).satFlow) :
    alg4TramUpstreamInternal G C_road C_tram t =
      if alg4RoadCongestedSpeed G C_road t < (G.fd .tram).freeFlowSpeed then
        match alg4RoadShockOriginTime? C_road t with
        | some t_C => alg4Step2TramUpstream G C_tram (alg4RoadCongestedSpeed G C_road t) t_C t
        | none => ⊤
      else ⊤ := by
  have hvr := alg4RoadCongestedSpeed_lt_freeFlowSpeed_of_ofTriangular hv hw hρ hroad hqs
  have hρ_pos := alg4RoadCongestedDensity_pos_of_lt G C_road
    (hqs.trans_le (G.fd .road).satFlow_le_wave_mul_jam)
  rw [alg4TramUpstreamInternal_def]
  by_cases hvt : alg4RoadCongestedSpeed G C_road t < (G.fd .tram).freeFlowSpeed
  · rw [ite_eq_left ⟨hρ_pos, hvt, hvr⟩, ite_eq_left hvt]
  · rw [ite_eq_right fun h ↦ hvt h.2.1, ite_eq_right hvt]

/-- Tramway downstream internal boundary condition `N̄_d^{[t]}(0, t)` (`WithTop ℝ`) accounting for
remaining road-equivalent link storage plus previous tram entries. -/
noncomputable def alg4TramDownstreamInternal (G : LinkGeometry) (C_road C_tram : LinkCurves)
    (t : ℝ) : WithTop ℝ :=
  ((generalReceivingFlow G .road C_road t - C_road.pastInflowSup t +
      C_tram.pastInflowSup t : ℝ) : WithTop ℝ)

/-- Unfolding equation for `alg4TramDownstreamInternal`. -/
theorem alg4TramDownstreamInternal_def (G : LinkGeometry) (C_road C_tram : LinkCurves) (t : ℝ) :
    alg4TramDownstreamInternal G C_road C_tram t =
      ((generalReceivingFlow G .road C_road t - C_road.pastInflowSup t +
          C_tram.pastInflowSup t : ℝ) : WithTop ℝ) := rfl

/-- On an initially empty link, `alg4TramDownstreamInternal` equals `(ρ_j^{[r]} * L : WithTop ℝ)`.
-/
@[simp, grind =] theorem alg4TramDownstreamInternal_empty (G : LinkGeometry) (t : ℝ) :
    alg4TramDownstreamInternal G LinkCurves.empty LinkCurves.empty t =
      (((G.fd .road).jamDensity * G.length : ℝ) : WithTop ℝ) := by
  simp [alg4TramDownstreamInternal_def]

/-- Whenever `C_road.pastInflowSup t ≤ generalReceivingFlow G .road C_road t`,
`alg4TramDownstreamInternal` is at least `C_tram.pastInflowSup t`. -/
theorem pastInflowSup_le_alg4TramDownstreamInternal (G : LinkGeometry) (C_road C_tram : LinkCurves)
    {t : ℝ} (hfeas : C_road.pastInflowSup t ≤ generalReceivingFlow G .road C_road t) :
    (C_tram.pastInflowSup t : WithTop ℝ) ≤ alg4TramDownstreamInternal G C_road C_tram t := by
  rw [alg4TramDownstreamInternal_def, WithTop.coe_le_coe]; linarith

/-! ### Concrete benchmark evaluations of end-to-end internal boundary operators -/

/-- Concrete benchmark evaluation on `benchmarkLinkGeometry` with `LinkCurves.singleArrival 10`,
steady road demand `1 / 2` veh/s, and relative pass capacity `q_r = 1 / 10` veh/s: both
`alg3RoadUpstreamInternal` (at `t = 40` s) and `alg3RoadDownstreamInternal` (at `t = 60` s) yield
finite bounds `< ⊤` strictly tightening `sharedSendingFlow` and `sharedReceivingFlow`. -/
theorem benchmarkLinkGeometry_alg3_internal_active :
    let C_road := LinkCurves.steadyFreeFlow (1 / 2) 40 (by norm_num) (by norm_num)
    let C_tram := LinkCurves.singleArrival 10
    alg3TramEntryTime? C_tram 40 = some 10 ∧
      alg3RoadUpstreamInternal benchmarkLinkGeometry C_road C_tram (1 / 10) 40 =
        ((20 / 3 : ℝ) : WithTop ℝ) ∧
      sharedSendingFlow benchmarkLinkGeometry .road C_road
          (alg3RoadUpstreamInternal benchmarkLinkGeometry C_road C_tram (1 / 10) 40) 40 <
        generalSendingFlow benchmarkLinkGeometry .road C_road 40 ∧
      alg3RoadDownstreamInternal benchmarkLinkGeometry C_road C_tram (1 / 10) 60 =
        ((470 / 17 : ℝ) : WithTop ℝ) ∧
      sharedReceivingFlow benchmarkLinkGeometry .road C_road
          (alg3RoadDownstreamInternal benchmarkLinkGeometry C_road C_tram (1 / 10) 60) 60 <
        generalReceivingFlow benchmarkLinkGeometry .road C_road 60 := by
  intro C_road C_tram
  have hup : alg3RoadUpstreamInternal benchmarkLinkGeometry C_road C_tram (1 / 10) 40 =
      ((20 / 3 : ℝ) : WithTop ℝ) := by
    rw [alg3RoadUpstreamInternal_singleArrival_of_lt _ _ _ (by norm_num),
      alg3Step3RoadUpstream_def]; norm_num [C_road, alg3PointB_def]
  have hsend : sharedSendingFlow benchmarkLinkGeometry .road C_road
        (alg3RoadUpstreamInternal benchmarkLinkGeometry C_road C_tram (1 / 10) 40) 40 <
      generalSendingFlow benchmarkLinkGeometry .road C_road 40 := by
    rw [hup, sharedSendingFlow_coe, generalSendingFlow_def]; norm_num [C_road]
  have hdown : alg3RoadDownstreamInternal benchmarkLinkGeometry C_road C_tram (1 / 10) 60 =
      ((470 / 17 : ℝ) : WithTop ℝ) := by
    rw [alg3RoadDownstreamInternal_singleArrival_of_lt _ _ _ (by norm_num),
      alg3Step2RoadDownstream_def]; norm_num [C_road, alg3PointA_def]
  have hrecv : sharedReceivingFlow benchmarkLinkGeometry .road C_road
        (alg3RoadDownstreamInternal benchmarkLinkGeometry C_road C_tram (1 / 10) 60) 60 <
      generalReceivingFlow benchmarkLinkGeometry .road C_road 60 := by
    rw [hdown, sharedReceivingFlow_coe, generalReceivingFlow_of_le benchmarkLinkGeometry .road
      C_road (by norm_num)]; norm_num [C_road]
  exact ⟨alg3TramEntryTime?_singleArrival_of_lt (by norm_num), hup, hsend, hdown, hrecv⟩

/-- Benchmark congested road cumulative curves with upstream arrival rate `1 / 2` veh/s from `t = 0`
and downstream bottleneck discharge rate `7 / 25` veh/s after `t = 40` s. -/
noncomputable def benchmarkCongestedRoadCurves : LinkCurves where
  inflow t := max 0 (1 / 2 * t)
  outflow t := max 0 (7 / 25 * (t - 40))
  inflow_nonneg_of_nonneg _ _ := le_max_left _ _
  outflow_nonneg_of_nonneg _ _ := le_max_left _ _
  inflow_mono _ _ hab := max_le_max_left 0 (by linarith)
  outflow_mono _ _ hab := max_le_max_left 0 (by linarith)
  outflow_le_inflow t := by
    rcases le_or_gt t 40 with ht | ht
    · rw [max_eq_left (by linarith)]; exact le_max_left _ _
    · exact max_le_max_left 0 (by linarith)

/-- Upstream cumulative inflow of `benchmarkCongestedRoadCurves`. -/
@[simp, grind =] theorem benchmarkCongestedRoadCurves_inflow (t : ℝ) :
    benchmarkCongestedRoadCurves.inflow t = max 0 (1 / 2 * t) := rfl

/-- Downstream cumulative outflow of `benchmarkCongestedRoadCurves`. -/
@[simp, grind =] theorem benchmarkCongestedRoadCurves_outflow (t : ℝ) :
    benchmarkCongestedRoadCurves.outflow t = max 0 (7 / 25 * (t - 40)) := rfl

/-- Concrete benchmark evaluation on `benchmarkLinkGeometry` at `t = 100` s with
`benchmarkCongestedRoadCurves` and steady tram arrivals (`1 / 10` veh/s): downstream road outflow
rate `7 / 25` veh/s induces congested density `3 / 40` veh/m, congested speed `56 / 15 < 8` m/s,
and shock-origin time `t_C = 168 / 5` s, yielding finite `alg4TramUpstreamInternal = 5454 / 1925`
that strictly tightens `sharedSendingFlow` below `generalSendingFlow`. -/
theorem benchmarkLinkGeometry_alg4_internal_active :
    let C_road := benchmarkCongestedRoadCurves
    let C_tram := LinkCurves.steadyFreeFlow (1 / 10) 100 (by norm_num) (by norm_num)
    alg4RoadOutflowRate C_road 100 = 7 / 25 ∧
      alg4RoadCongestedDensity benchmarkLinkGeometry C_road 100 = 3 / 40 ∧
      alg4RoadCongestedSpeed benchmarkLinkGeometry C_road 100 = 56 / 15 ∧
      alg4RoadShockOriginTime? C_road 100 = some (168 / 5) ∧
      alg4TramUpstreamInternal benchmarkLinkGeometry C_road C_tram 100 =
        ((5454 / 1925 : ℝ) : WithTop ℝ) ∧
      alg4TramUpstreamInternal benchmarkLinkGeometry C_road C_tram 100 < ⊤ ∧
      sharedSendingFlow benchmarkLinkGeometry .tram C_tram
          (alg4TramUpstreamInternal benchmarkLinkGeometry C_road C_tram 100) 100 <
        generalSendingFlow benchmarkLinkGeometry .tram C_tram 100 := by
  intro C_road C_tram
  have hderiv : HasDerivAt C_road.outflow (7 / 25) 100 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (7 / 25 : ℝ) * (τ - 40)) ((7 / 25 : ℝ) * 1) 100 :=
      ((hasDerivAt_id (100 : ℝ)).sub_const 40).const_mul (7 / 25)
    rw [mul_one] at hlin; refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (40 : ℝ) < 100)] with τ (hτ : 40 < τ)
    exact max_eq_right (by linarith)
  have hrate : alg4RoadOutflowRate C_road 100 = 7 / 25 :=
    alg4RoadOutflowRate_eq_of_hasDerivAt hderiv
  have hdens : alg4RoadCongestedDensity benchmarkLinkGeometry C_road 100 = 3 / 40 := by
    rw [alg4RoadCongestedDensity_def, hrate, TriangularFD.congestedDensity_def]; norm_num
  have hspeed : alg4RoadCongestedSpeed benchmarkLinkGeometry C_road 100 = 56 / 15 := by
    rw [alg4RoadCongestedSpeed_eq_div, hrate, hdens]; norm_num
  have hpast : C_road.pastOutflowSup 100 = 84 / 5 := by
    rw [pastOutflowSup_eq_outflow_of_continuousAt hderiv.continuousAt]; norm_num [C_road]
  obtain ⟨t_C, hshock, htC_nonneg, -, htC_inflow⟩ :=
    exists_alg4RoadShockOriginTime?_of_continuous_inflow (C_road := C_road)
      (continuous_const.max (continuous_const.mul continuous_id))
      (s₀ := 0) (t := 100) (by norm_num) (by norm_num [C_road, hpast])
      (by norm_num [C_road, hpast])
  have htC_eq : t_C = 168 / 5 := by
    rw [benchmarkCongestedRoadCurves_inflow, hpast,
      max_eq_right (by linarith : (0 : ℝ) ≤ 1 / 2 * t_C)] at htC_inflow; linarith
  rw [htC_eq] at hshock
  have hup : alg4TramUpstreamInternal benchmarkLinkGeometry C_road C_tram 100 =
      ((5454 / 1925 : ℝ) : WithTop ℝ) := by
    rw [alg4TramUpstreamInternal_def, hdens, hspeed, hshock]
    norm_num [C_tram, alg4Step2TramUpstream_def, alg4PointD_def]
  have hsend : sharedSendingFlow benchmarkLinkGeometry .tram C_tram
        (alg4TramUpstreamInternal benchmarkLinkGeometry C_road C_tram 100) 100 <
      generalSendingFlow benchmarkLinkGeometry .tram C_tram 100 := by
    rw [hup, sharedSendingFlow_coe, generalSendingFlow_def]; norm_num [C_tram]
  exact ⟨hrate, hdens, hspeed, hshock, hup, hup ▸ WithTop.coe_lt_top _, hsend⟩

end Papers.arxiv_2607_07152
