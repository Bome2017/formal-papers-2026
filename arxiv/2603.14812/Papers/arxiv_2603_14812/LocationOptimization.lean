module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueshan Lin, Wei Feng, Yunfei Chen, Yongxu
   Zhu, Ning Ge, Shi Jin, "Latency-Constrained Resource Synergization for Mission-Oriented 6G
   Non-Terrestrial Networks", arXiv:2603.14812 (v1), https://arxiv.org/abs/2603.14812v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2603_14812.SystemModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EIH Location Optimization Equivalence and SCA Soundness (Theorem 6 and `(P9)`)

Formalizes the random-matrix ergodic-rate placement problem `(P7)`, its slack-variable
relaxation `(P8)`, the intermediate equality formulation `(P11)`, and the successive convex
approximation (SCA) subproblem `(P9)` from Section IV-C and Appendix E.

## Main declarations

- `nuRateFn`, `nuRateFn_strictMonoOn`: monotonicity of `f(ν) = 2 log ν + 1/ν - 1` on `[1, ∞)`.
- `FeasibleP6`, `IsOptimalP6`, `FeasibleP7`, `IsOptimalP7`, `FeasibleP8`, `IsOptimalP8`,
  `FeasibleP11`: feasibility and global optimality predicates for `(P6)`, `(P7)`, `(P8)`, and
  `(P11)`.
- `feasibleP7_iff_feasibleP11`: exact equivalence between `(P7)` and `(P11)`.
- `p7_p8_equivalence`: Theorem 6 proving exact equivalence of `(P7)` and `(P8)` and tightness
  of all slack inequalities `(18b)`–`(18f)` at optimality.
- `FeasibleP9`, `feasibleP9_imp_feasibleP8`, `anchor_feasibleP9`: first-order Taylor
  majorization bounds and inner-approximation soundness for the SCA subproblem `(P9)` in
  Algorithm 1.

## Source correspondence

- `Manuscript.tex` (`arXiv:2603.14812v1`), Section IV-C:
  Problems `(P6)` (`problem 6`), `(P7)` (`problem 7`), `(P8)` (`problem 8`), `(P9)` (`problem 9`),
  Theorem `theo placement prob equiv`, Algorithm `algorithm 1`, and Appendix E (`problem apdx2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_14812

open scoped BigOperators
open Set

/-! ### Auxiliary Rate Function `f(ν) = 2 log ν + 1/ν - 1` and Channel Log Constant -/

/-- Auxiliary function `f(ν) = 2 log ν + 1 / ν - 1` appearing in `(P8)` and Appendix E. -/
noncomputable def nuRateFn (x : ℝ) : ℝ :=
  2 * Real.log x + 1 / x - 1

/-- Unfolding lemma for `nuRateFn`. -/
theorem nuRateFn_def (x : ℝ) : nuRateFn x = 2 * Real.log x + 1 / x - 1 :=
  rfl

/-- `nuRateFn 1 = 0`. -/
@[simp]
theorem nuRateFn_one : nuRateFn 1 = 0 := by
  simp [nuRateFn]

/-- `nuRateFn` is strictly increasing on `[1, ∞)`. -/
theorem nuRateFn_strictMonoOn : StrictMonoOn nuRateFn (Ici (1 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (1 : ℝ))
  · intro x hx
    have hx0 : x ≠ 0 := by linarith [show (1 : ℝ) ≤ x from hx]
    exact (((Real.continuousAt_log hx0).const_mul 2).add
      (continuousAt_const.div continuousAt_id hx0)).sub continuousAt_const |>.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : x ≠ 0 := by linarith
    have hd : HasDerivAt nuRateFn ((2 * x - 1) / x ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.log t) (2 * x⁻¹) x :=
        (Real.hasDerivAt_log hx0).const_mul 2
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / x ^ 2) x := by
        convert hasDerivAt_inv hx0 using 1
        · ext t
          exact one_div t
        · field_simp [hx0]
      have h3 : HasDerivAt (fun t : ℝ ↦ 2 * Real.log t + 1 / t - 1)
          (2 * x⁻¹ + -1 / x ^ 2) x := (h1.add h2).sub_const 1
      have hfn : (fun t : ℝ ↦ 2 * Real.log t + 1 / t - 1) = nuRateFn := rfl
      have hval : 2 * x⁻¹ + -1 / x ^ 2 = (2 * x - 1) / x ^ 2 := by
        field_simp [hx0]
        ring
      rwa [hfn, hval] at h3
    rw [hd.deriv]
    have hnum : 0 < 2 * x - 1 := by linarith
    positivity

/-- `nuRateFn x > 0` for all `x > 1`. -/
theorem nuRateFn_pos {x : ℝ} (hx : 1 < x) : 0 < nuRateFn x := by
  rw [← nuRateFn_one]
  exact nuRateFn_strictMonoOn (le_rfl : (1 : ℝ) ∈ Ici 1) (le_of_lt hx) hx

/-- If `1 ≤ x` and `0 < nuRateFn x`, then `1 < x`. -/
theorem one_lt_of_nuRateFn_pos {x : ℝ} (hx1 : 1 ≤ x) (hpos : 0 < nuRateFn x) : 1 < x := by
  rcases eq_or_lt_of_le hx1 with rfl | hgt
  · simp at hpos
  · exact hgt

/-- Constant `C_u = log(p_u / σ²) + 2 log(c / (4 π f)) - (log 10 / 10) η_NLoS` in `(P8)`. -/
noncomputable def channelLogConst (p σSq c f ηNLoS : ℝ) : ℝ :=
  Real.log (p / σSq) + 2 * Real.log (c / (4 * Real.pi * f)) - (Real.log 10 / 10) * ηNLoS

/-- Unfolding lemma for `channelLogConst`. -/
theorem channelLogConst_def (p σSq c f ηNLoS : ℝ) :
    channelLogConst p σSq c f ηNLoS =
      Real.log (p / σSq) + 2 * Real.log (c / (4 * Real.pi * f)) - (Real.log 10 / 10) * ηNLoS :=
  rfl

/-- Objective function `a₁ ∑_u B_u + a₂ R^{S,*}_total + a₃ F^*_total` of `(P7)`–`(P9)`. -/
def placementObjective {ι : Type*} [Fintype ι]
    (a₁ a₂ a₃ RStotOpt FtotOpt : ℝ) (B : ι → ℝ) : ℝ :=
  a₁ * (∑ u : ι, B u) + a₂ * RStotOpt + a₃ * FtotOpt

/-- Evaluation lemma for `placementObjective`. -/
@[simp]
theorem placementObjective_apply {ι : Type*} [Fintype ι]
    (a₁ a₂ a₃ RStotOpt FtotOpt : ℝ) (B : ι → ℝ) :
    placementObjective a₁ a₂ a₃ RStotOpt FtotOpt B =
      a₁ * (∑ u : ι, B u) + a₂ * RStotOpt + a₃ * FtotOpt :=
  rfl

/-! ### Feasibility and Optimality Predicates for `(P6)`, `(P7)`, `(P11)`, and `(P8)` -/

/-- Feasibility predicate for the exact ergodic location-bandwidth problem `(P6)` (Eq. `(16b)`),
subject to positive user bandwidths `0 < B_u` and exact Rayleigh ergodic rate equality. -/
def FeasibleP6 {ι : Type*} (hux huy D p σSq : ι → ℝ)
    (Treq H c f ηLoS ηNLoS a b : ℝ) (hx hy : ℝ) (B : ι → ℝ) : Prop :=
  (∀ u, 0 < B u) ∧
  (∀ u,
    userErgodicRate c f ηLoS ηNLoS a b H hx hy (hux u) (huy u) (p u) (σSq u) (B u) =
      D u / Treq)

/-- Global optimality predicate for problem `(P6)` (Eqs. `(16a)`–`(16b)`). -/
def IsOptimalP6 {ι : Type*} [Fintype ι] (hux huy D p σSq : ι → ℝ)
    (Treq H c f ηLoS ηNLoS a b a₁ a₂ a₃ RStotOpt FtotOpt : ℝ)
    (hxStar hyStar : ℝ) (BStar : ι → ℝ) : Prop :=
  FeasibleP6 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hxStar hyStar BStar ∧
  ∀ hx hy B, FeasibleP6 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx hy B →
    placementObjective a₁ a₂ a₃ RStotOpt FtotOpt BStar ≤
      placementObjective a₁ a₂ a₃ RStotOpt FtotOpt B

/-- Feasibility predicate for problem `(P7)` (Eqs. `(17b)`–`(17d)`). -/
def FeasibleP7 {ι : Type*} (hux huy D p σSq : ι → ℝ)
    (Treq H c f ηLoS ηNLoS a b : ℝ) (hx hy : ℝ) (B ν : ι → ℝ) : Prop :=
  (∀ u, 0 < B u) ∧
  (∀ u, 1 ≤ ν u) ∧
  (∀ u,
    let l := largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H
    Real.log (1 + p u * l ^ 2 / (σSq u * ν u)) + Real.log (ν u) -
      p u * l ^ 2 / (p u * l ^ 2 + σSq u * ν u) = D u * Real.log 2 / (Treq * B u)) ∧
  (∀ u,
    let l := largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H
    1 - 1 / ν u = p u * l ^ 2 / (p u * l ^ 2 + σSq u * ν u))

/-- Global optimality predicate for problem `(P7)`. -/
def IsOptimalP7 {ι : Type*} [Fintype ι] (hux huy D p σSq : ι → ℝ)
    (Treq H c f ηLoS ηNLoS a b a₁ a₂ a₃ RStotOpt FtotOpt : ℝ)
    (hxStar hyStar : ℝ) (BStar νStar : ι → ℝ) : Prop :=
  FeasibleP7 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hxStar hyStar BStar νStar ∧
  ∀ hx hy B ν, FeasibleP7 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx hy B ν →
    placementObjective a₁ a₂ a₃ RStotOpt FtotOpt BStar ≤
      placementObjective a₁ a₂ a₃ RStotOpt FtotOpt B

/-- Feasibility predicate for the intermediate equality problem `(P11)` (Eqs. `(33b)`–`(33g)`). -/
def FeasibleP11 {ι : Type*} (hux huy D p σSq : ι → ℝ)
    (Treq H c f ηLoS ηNLoS a b : ℝ) (hx hy : ℝ) (B ν Q Pr θ : ι → ℝ) : Prop :=
  (∀ u, 0 < B u) ∧
  (∀ u, 1 < ν u) ∧
  (∀ u, 0 < Q u) ∧
  (∀ u, 0 < Pr u ∧ Pr u ≤ 1) ∧
  (∀ u, 0 ≤ θ u ∧ θ u ≤ Real.pi / 2) ∧
  (∀ u, nuRateFn (ν u) = D u * Real.log 2 / (Treq * B u)) ∧
  (∀ u, Real.log (ν u * (ν u - 1)) =
    (Real.log 10 / 10) * (ηNLoS - ηLoS) * Pr u - Real.log (Q u) +
      channelLogConst (p u) (σSq u) c f ηNLoS) ∧
  (∀ u, Q u = (hx - hux u) ^ 2 + (hy - huy u) ^ 2 + H ^ 2) ∧
  (∀ u, 1 / Pr u = 1 + a * Real.exp (-b * (θ u - a))) ∧
  (∀ u, Real.sin (θ u) = H / Real.sqrt (Q u))

/-- Feasibility predicate for the relaxed problem `(P8)` (Eqs. `(18b)`–`(18i)`). -/
def FeasibleP8 {ι : Type*} (hux huy D p σSq : ι → ℝ)
    (Treq H c f ηLoS ηNLoS a b : ℝ) (hx hy : ℝ) (B ν Q Pr θ : ι → ℝ) : Prop :=
  (∀ u, 0 < B u) ∧
  (∀ u, D u * Real.log 2 / (Treq * B u) ≤ nuRateFn (ν u)) ∧
  (∀ u, Real.log (ν u * (ν u - 1)) ≤
    (Real.log 10 / 10) * (ηNLoS - ηLoS) * Pr u - Real.log (Q u) +
      channelLogConst (p u) (σSq u) c f ηNLoS) ∧
  (∀ u, (hx - hux u) ^ 2 + (hy - huy u) ^ 2 + H ^ 2 ≤ Q u) ∧
  (∀ u, 1 + a * Real.exp (-b * (θ u - a)) ≤ 1 / Pr u) ∧
  (∀ u, Real.sin (θ u) ≤ H / Real.sqrt (Q u)) ∧
  (∀ u, 1 ≤ ν u) ∧
  (∀ u, 0 ≤ Pr u ∧ Pr u ≤ 1) ∧
  (∀ u, 0 ≤ θ u ∧ θ u ≤ Real.pi / 2)

/-- Global optimality predicate for problem `(P8)`. -/
def IsOptimalP8 {ι : Type*} [Fintype ι] (hux huy D p σSq : ι → ℝ)
    (Treq H c f ηLoS ηNLoS a b a₁ a₂ a₃ RStotOpt FtotOpt : ℝ)
    (hxStar hyStar : ℝ) (BStar νStar QStar PrStar θStar : ι → ℝ) : Prop :=
  FeasibleP8 hux huy D p σSq Treq H c f ηLoS ηNLoS a b
    hxStar hyStar BStar νStar QStar PrStar θStar ∧
  ∀ hx hy B ν Q Pr θ,
    FeasibleP8 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx hy B ν Q Pr θ →
      placementObjective a₁ a₂ a₃ RStotOpt FtotOpt BStar ≤
        placementObjective a₁ a₂ a₃ RStotOpt FtotOpt B

/-! ### Private Helpers for `(P7)` ↔ `(P11)` ↔ `(P8)` -/

private lemma p7_eq_iff_quad {p σSq l ν : ℝ}
    (hp : 0 < p) (hσ : 0 < σSq) (hl : 0 < l) (hν : 1 ≤ ν) :
    (1 - 1 / ν = p * l ^ 2 / (p * l ^ 2 + σSq * ν)) ↔
      (1 < ν ∧ ν * (ν - 1) = (p / σSq) * l ^ 2) := by
  have hν0 : 0 < ν := by linarith
  have hden : 0 < p * l ^ 2 + σSq * ν := by positivity
  constructor
  · intro h
    have hmul : (1 - 1 / ν) * (p * l ^ 2 + σSq * ν) = p * l ^ 2 := (eq_div_iff hden.ne').mp h
    have hquad : σSq * (ν * (ν - 1)) = p * l ^ 2 := by
      have : (ν - 1) * (p * l ^ 2 + σSq * ν) = ν * (p * l ^ 2) := by
        have h1 : (1 - 1 / ν) * ν = ν - 1 := by field_simp [hν0.ne']
        nlinarith
      linarith
    have hq2 : ν * (ν - 1) = (p / σSq) * l ^ 2 := by
      field_simp [hσ.ne'] at hquad ⊢
      linarith
    have hpos : 0 < ν * (ν - 1) := by
      rw [hq2]
      positivity
    refine ⟨?_, hq2⟩
    by_contra hle
    push Not at hle
    have : ν * (ν - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν0.le (sub_nonpos.mpr hle)
    linarith
  · rintro ⟨hνgt, hquad⟩
    have hq2 : σSq * (ν * (ν - 1)) = p * l ^ 2 := by
      field_simp [hσ.ne'] at hquad
      linarith
    rw [eq_div_iff hden.ne']
    have h1 : (1 - 1 / ν) * ν = ν - 1 := by field_simp [hν0.ne']
    nlinarith

private lemma log_gain_eq_rhs {p σSq c f ηLoS ηNLoS a b hx hy hux huy H : ℝ}
    (hp : 0 < p) (hσ : 0 < σSq) (hc : 0 < c) (hf : 0 < f) (hH : 0 < H) :
    let l := largeScaleGain c f ηLoS ηNLoS a b hx hy hux huy H
    let Q := userDistance hx hy hux huy H ^ 2
    let Pr := losProbability a b (elevationAngle hx hy hux huy H)
    Real.log ((p / σSq) * l ^ 2) =
      (Real.log 10 / 10) * (ηNLoS - ηLoS) * Pr - Real.log Q +
        channelLogConst p σSq c f ηNLoS := by
  intro l Q Pr
  have hd : 0 < userDistance hx hy hux huy H := userDistance_pos hH
  have hQ : 0 < Q := sq_pos_of_pos hd
  have hcf : 0 < c / (4 * Real.pi * f) := by positivity [Real.pi_pos]
  have h10 : 0 < (10 : ℝ) ^ (((ηNLoS - ηLoS) * Pr - ηNLoS) / 10) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlsq : l ^ 2 = (c / (4 * Real.pi * f)) ^ 2 * Q⁻¹ *
      (10 : ℝ) ^ (((ηNLoS - ηLoS) * Pr - ηNLoS) / 10) := by
    dsimp [l, Q, Pr]
    rw [largeScaleGain_sq_eq]
    field_simp [hf.ne', Real.pi_pos.ne', hd.ne']
  rw [hlsq, ← mul_assoc, ← mul_assoc,
    Real.log_mul (by positivity) h10.ne',
    Real.log_mul (by positivity) (inv_ne_zero hQ.ne'),
    Real.log_mul (div_pos hp hσ).ne' (sq_pos_of_pos hcf).ne',
    Real.log_pow, Real.log_inv, Real.log_rpow (by norm_num : (0 : ℝ) < 10),
    channelLogConst_def]
  push_cast
  ring

/-! ### Equivalence of `(P7)`, `(P11)`, and `(P8)` (Theorem 6 / Appendix E) -/

/-- Equivalence between `(P7)` and the intermediate equality formulation `(P11)` (Appendix E). -/
theorem feasibleP7_iff_feasibleP11 {ι : Type*} {hux huy D p σSq : ι → ℝ}
    {Treq H c f ηLoS ηNLoS a b : ℝ}
    (hp : ∀ u, 0 < p u) (hσ : ∀ u, 0 < σSq u)
    (hH : 0 < H) (hc : 0 < c) (hf : 0 < f) (ha : 0 < a)
    {hx hy : ℝ} {B ν : ι → ℝ} :
    FeasibleP7 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx hy B ν ↔
      ∃ Q Pr θ, FeasibleP11 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx hy B ν Q Pr θ := by
  constructor
  · rintro ⟨hB, hν, hrate, hquad⟩
    refine ⟨fun u ↦ userDistance hx hy (hux u) (huy u) H ^ 2,
      fun u ↦ losProbability a b (elevationAngle hx hy (hux u) (huy u) H),
      fun u ↦ elevationAngle hx hy (hux u) (huy u) H, ?_⟩
    have hq : ∀ u, 1 < ν u ∧
        ν u * (ν u - 1) = (p u / σSq u) *
          largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 :=
      fun u ↦ (p7_eq_iff_quad (hp u) (hσ u) (largeScaleGain_pos hc hf hH) (hν u)).mp (hquad u)
    refine ⟨hB, fun u ↦ (hq u).1,
      fun u ↦ sq_pos_of_pos (userDistance_pos hH),
      fun u ↦ ⟨losProbability_pos ha, (losProbability_lt_one ha).le⟩,
      fun u ↦ ⟨(elevationAngle_pos hH).le, elevationAngle_le_pi_div_two _ _ _ _ _⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      have hνgt := (hq u).1
      have hν0 : ν u ≠ 0 := by linarith
      have hrat : p u * largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 /
          (σSq u * ν u) = ν u - 1 := by
        have := (hq u).2
        field_simp [(hσ u).ne', hν0] at this ⊢
        linarith
      have h1 : 1 + p u * largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 /
          (σSq u * ν u) = ν u := by linarith
      have h2 := hquad u
      have hr := hrate u
      dsimp only at hr h2
      rw [h1, ← h2] at hr
      rw [nuRateFn_def]
      linarith
    · intro u
      rw [(hq u).2]
      exact log_gain_eq_rhs (hp u) (hσ u) hc hf hH
    · intro u
      exact userDistance_sq hx hy (hux u) (huy u) H
    · intro u
      dsimp only
      rw [losProbability_def, one_div_one_div]
    · intro u
      dsimp only
      rw [Real.sqrt_sq (userDistance_pos hH).le, sin_elevationAngle hH]
  · rintro ⟨Q, Pr, θ, hB, hν, _, hPr, hθ, hrate, hlog, hQeq, hPreq, hθeq⟩
    have hθ_id : ∀ u, θ u = elevationAngle hx hy (hux u) (huy u) H := by
      intro u
      have hd : userDistance hx hy (hux u) (huy u) H = Real.sqrt (Q u) := by
        rw [hQeq u, userDistance_def]
      rw [elevationAngle_def, hd, ← hθeq u, Real.arcsin_sin]
      · linarith [(hθ u).1, Real.pi_pos]
      · exact (hθ u).2
    have hPr_id : ∀ u, Pr u = losProbability a b (elevationAngle hx hy (hux u) (huy u) H) := by
      intro u
      have hden : 0 < 1 + a * Real.exp (-b * (θ u - a)) := by positivity
      have := hPreq u
      rw [losProbability_def, ← hθ_id u]
      have hPr0 : Pr u ≠ 0 := (hPr u).1.ne'
      field_simp [hPr0, hden.ne'] at this ⊢
      linarith
    have hq : ∀ u, ν u * (ν u - 1) =
        (p u / σSq u) * largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 := by
      intro u
      have hνgt := hν u
      have hpos1 : 0 < ν u * (ν u - 1) := mul_pos (by linarith) (sub_pos.mpr hνgt)
      have hl := largeScaleGain_pos (ηLoS := ηLoS) (ηNLoS := ηNLoS) (a := a) (b := b)
        (hx := hx) (hy := hy) (hux := hux u) (huy := huy u) hc hf hH
      have hpos2 : 0 < (p u / σSq u) *
          largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 :=
        mul_pos (div_pos (hp u) (hσ u)) (sq_pos_of_pos hl)
      apply Real.log_injOn_pos hpos1 hpos2
      rw [hlog u, log_gain_eq_rhs (hp u) (hσ u) hc hf hH, hPr_id u, hQeq u, userDistance_sq]
    have hquad : ∀ u,
        1 - 1 / ν u = p u * largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 /
          (p u * largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 + σSq u * ν u) :=
      fun u ↦ (p7_eq_iff_quad (hp u) (hσ u) (largeScaleGain_pos hc hf hH) (hν u).le).mpr
        ⟨hν u, hq u⟩
    refine ⟨hB, fun u ↦ (hν u).le, ?_, hquad⟩
    intro u
    dsimp only
    have hνgt := hν u
    have hν0 : ν u ≠ 0 := by linarith
    have hrat : p u * largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 /
        (σSq u * ν u) = ν u - 1 := by
      have := hq u
      field_simp [(hσ u).ne', hν0] at this ⊢
      linarith
    have h1 : 1 + p u * largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 /
        (σSq u * ν u) = ν u := by linarith
    rw [h1, ← hquad u]
    have hr := hrate u
    rw [nuRateFn_def] at hr
    linarith

/-- Every `(P7)`-feasible solution lifts directly to a `(P8)`-feasible solution with the same
bandwidth allocation `B`. -/
theorem feasibleP7_to_feasibleP8 {ι : Type*} {hux huy D p σSq : ι → ℝ}
    {Treq H c f ηLoS ηNLoS a b : ℝ}
    (hp : ∀ u, 0 < p u) (hσ : ∀ u, 0 < σSq u)
    (hH : 0 < H) (hc : 0 < c) (hf : 0 < f) (ha : 0 < a)
    {hx hy : ℝ} {B ν : ι → ℝ}
    (h7 : FeasibleP7 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx hy B ν) :
    ∃ Q Pr θ, FeasibleP8 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx hy B ν Q Pr θ := by
  rcases (feasibleP7_iff_feasibleP11 hp hσ hH hc hf ha).mp h7 with ⟨Q, Pr, θ, h11⟩
  rcases h11 with ⟨hB, hν, _, hPr, hθ, hrate, hlog, hQeq, hPreq, hθeq⟩
  exact ⟨Q, Pr, θ, hB, fun u ↦ (hrate u).ge, fun u ↦ (hlog u).le, fun u ↦ (hQeq u).ge,
    fun u ↦ (hPreq u).ge, fun u ↦ (hθeq u).le, fun u ↦ (hν u).le,
    fun u ↦ ⟨(hPr u).1.le, (hPr u).2⟩, hθ⟩

/-- Every `(P8)`-feasible solution can be tightened at the same EIH coordinates `(hx, hy)` to a
`(P7)`-feasible solution with `BStar u ≤ B u` for all `u`. -/
theorem feasibleP8_to_feasibleP7 {ι : Type*} {hux huy D p σSq : ι → ℝ}
    {Treq H c f ηLoS ηNLoS a b : ℝ}
    (hD : ∀ u, 0 < D u) (hp : ∀ u, 0 < p u) (hσ : ∀ u, 0 < σSq u)
    (hTreq : 0 < Treq) (hH : 0 < H) (hc : 0 < c) (hf : 0 < f)
    (hη : ηLoS < ηNLoS) (ha : 0 < a) (hb : 0 < b)
    {hx hy : ℝ} {B ν Q Pr θ : ι → ℝ}
    (h8 : FeasibleP8 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx hy B ν Q Pr θ) :
    ∃ BStar νStar,
      FeasibleP7 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx hy BStar νStar ∧
      ∀ u, BStar u ≤ B u := by
  rcases h8 with ⟨hB, hrate, hlog, hQlo, hPrhi, hθhi, hν1, hPr01, hθ01⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let QStar : ι → ℝ := fun u ↦ userDistance hx hy (hux u) (huy u) H ^ 2
  let θStar : ι → ℝ := fun u ↦ elevationAngle hx hy (hux u) (huy u) H
  let PrStar : ι → ℝ := fun u ↦ losProbability a b (θStar u)
  let νStar : ι → ℝ := fun u ↦
    (1 + Real.sqrt (1 + 4 * (p u / σSq u) *
      largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2)) / 2
  let BStar : ι → ℝ := fun u ↦ D u * Real.log 2 / (Treq * nuRateFn (νStar u))
  have hQpos : ∀ u, 0 < Q u := fun u ↦ lt_of_lt_of_le (by positivity) (hQlo u)
  have hQStar_le : ∀ u, QStar u ≤ Q u := by
    intro u
    dsimp [QStar]
    rw [userDistance_sq]
    exact hQlo u
  have hθ_le : ∀ u, θ u ≤ θStar u := by
    intro u
    dsimp [θStar]
    rw [elevationAngle_def]
    have h1 : Real.sin (θ u) ≤
        Real.sin (Real.arcsin (H / userDistance hx hy (hux u) (huy u) H)) := by
      rw [← elevationAngle_def, sin_elevationAngle hH]
      refine le_trans (hθhi u) (div_le_div_of_nonneg_left hH.le (userDistance_pos hH) ?_)
      rw [← Real.sqrt_sq (userDistance_pos hH).le]
      exact Real.sqrt_le_sqrt (hQStar_le u)
    have h2 : θ u ≤ Real.pi / 2 := (hθ01 u).2
    have h3 : 0 ≤ Real.arcsin (H / userDistance hx hy (hux u) (huy u) H) :=
      Real.arcsin_nonneg.mpr (div_nonneg hH.le (userDistance_pos hH).le)
    by_contra hlt
    push Not at hlt
    have hsin_lt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) h2 hlt
    linarith
  have hPr_le : ∀ u, Pr u ≤ PrStar u := by
    intro u
    have hPrpos : 0 < Pr u := by
      by_contra hle
      push Not at hle
      have h0 : Pr u = 0 := le_antisymm hle (hPr01 u).1
      have := hPrhi u
      rw [h0, div_zero] at this
      linarith [mul_pos ha (Real.exp_pos (-b * (θ u - a)))]
    have hPr_le_los : Pr u ≤ losProbability a b (θ u) := by
      rw [losProbability_def, le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hPrpos).mp (hPrhi u)
      linarith
    exact le_trans hPr_le_los (losProbability_mono ha hb (hθ_le u))
  have hνStar_gt : ∀ u, 1 < νStar u := by
    intro u
    dsimp [νStar]
    have hl := largeScaleGain_pos (ηLoS := ηLoS) (ηNLoS := ηNLoS) (a := a) (b := b)
      (hx := hx) (hy := hy) (hux := hux u) (huy := huy u) hc hf hH
    have hpos : 0 < 4 * (p u / σSq u) *
        largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 :=
      mul_pos (mul_pos (by norm_num) (div_pos (hp u) (hσ u))) (sq_pos_of_pos hl)
    have hsq : 1 < Real.sqrt (1 + 4 * (p u / σSq u) *
        largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + 4 * (p u / σSq u) *
            largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2) :=
          Real.sqrt_lt_sqrt zero_le_one (by linarith [hpos])
    linarith
  have hνStar_quad : ∀ u, νStar u * (νStar u - 1) =
      (p u / σSq u) * largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 := by
    intro u
    dsimp [νStar]
    have hl := largeScaleGain_pos (ηLoS := ηLoS) (ηNLoS := ηNLoS) (a := a) (b := b)
      (hx := hx) (hy := hy) (hux := hux u) (huy := huy u) hc hf hH
    have hpos : 0 < 4 * (p u / σSq u) *
        largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 :=
      mul_pos (mul_pos (by norm_num) (div_pos (hp u) (hσ u))) (sq_pos_of_pos hl)
    set S := 1 + 4 * (p u / σSq u) *
      largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2
    have hS : 0 ≤ S := by dsimp [S]; linarith
    calc
      (1 + Real.sqrt S) / 2 * ((1 + Real.sqrt S) / 2 - 1)
          = (Real.sqrt S ^ 2 - 1) / 4 := by ring
      _ = (S - 1) / 4 := by rw [Real.sq_sqrt hS]
      _ = (p u / σSq u) * largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H ^ 2 := by
          dsimp [S]
          ring
  have hν_le_νStar : ∀ u, ν u ≤ νStar u := by
    intro u
    have hνgt : 1 < ν u := by
      apply one_lt_of_nuRateFn_pos (hν1 u)
      exact lt_of_lt_of_le (div_pos (mul_pos (hD u) hlog2) (mul_pos hTreq (hB u))) (hrate u)
    have hlog_le : Real.log (ν u * (ν u - 1)) ≤ Real.log (νStar u * (νStar u - 1)) := by
      rw [hνStar_quad u, log_gain_eq_rhs (hp u) (hσ u) hc hf hH]
      have h1 := hlog u
      have h2 : (Real.log 10 / 10) * (ηNLoS - ηLoS) * Pr u ≤
          (Real.log 10 / 10) * (ηNLoS - ηLoS) * PrStar u := by
        apply mul_le_mul_of_nonneg_left (hPr_le u)
        have : 0 < Real.log 10 := Real.log_pos (by norm_num)
        have : 0 < ηNLoS - ηLoS := sub_pos.mpr hη
        positivity
      have h3 : Real.log (QStar u) ≤ Real.log (Q u) :=
        Real.log_le_log (sq_pos_of_pos (userDistance_pos hH)) (hQStar_le u)
      dsimp [QStar, PrStar, θStar] at h2 h3 ⊢
      linarith
    have hquad_le : ν u * (ν u - 1) ≤ νStar u * (νStar u - 1) :=
      (Real.log_le_log_iff (mul_pos (by linarith) (sub_pos.mpr hνgt))
        (mul_pos (by linarith [hνStar_gt u]) (sub_pos.mpr (hνStar_gt u)))).mp hlog_le
    by_contra hlt
    push Not at hlt
    have : νStar u * (νStar u - 1) < ν u * (ν u - 1) := by nlinarith [hνStar_gt u]
    linarith
  have h11 : FeasibleP11 hux huy D p σSq Treq H c f ηLoS ηNLoS a b
      hx hy BStar νStar QStar PrStar θStar := by
    refine ⟨?_, hνStar_gt, fun u ↦ sq_pos_of_pos (userDistance_pos hH),
      fun u ↦ ⟨losProbability_pos ha, (losProbability_lt_one ha).le⟩,
      fun u ↦ ⟨(elevationAngle_pos hH).le, elevationAngle_le_pi_div_two _ _ _ _ _⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      dsimp [BStar]
      have := nuRateFn_pos (hνStar_gt u)
      positivity [hD u]
    · intro u
      dsimp [BStar]
      have hpos := nuRateFn_pos (hνStar_gt u)
      field_simp [(hD u).ne', hlog2.ne', hTreq.ne', hpos.ne']
    · intro u
      rw [hνStar_quad u]
      exact log_gain_eq_rhs (hp u) (hσ u) hc hf hH
    · intro u
      exact userDistance_sq hx hy (hux u) (huy u) H
    · intro u
      dsimp [PrStar]
      rw [losProbability_def, one_div_one_div]
    · intro u
      dsimp [QStar, θStar]
      rw [Real.sqrt_sq (userDistance_pos hH).le, sin_elevationAngle hH]
  refine ⟨BStar, νStar,
    (feasibleP7_iff_feasibleP11 hp hσ hH hc hf ha).mpr ⟨QStar, PrStar, θStar, h11⟩, fun u ↦ ?_⟩
  dsimp [BStar]
  have hf_le : nuRateFn (ν u) ≤ nuRateFn (νStar u) :=
    nuRateFn_strictMonoOn.monotoneOn (hν1 u) (le_of_lt (hνStar_gt u)) (hν_le_νStar u)
  have hpos1 : 0 < nuRateFn (ν u) :=
    lt_of_lt_of_le (div_pos (mul_pos (hD u) hlog2) (mul_pos hTreq (hB u))) (hrate u)
  have hpos2 : 0 < nuRateFn (νStar u) := nuRateFn_pos (hνStar_gt u)
  rw [div_le_iff₀ (mul_pos hTreq hpos2)]
  have h1 := (div_le_iff₀ (mul_pos hTreq (hB u))).mp (hrate u)
  have hmul : nuRateFn (ν u) * (Treq * B u) ≤ nuRateFn (νStar u) * (Treq * B u) :=
    mul_le_mul_of_nonneg_right hf_le (mul_nonneg hTreq.le (hB u).le)
  linarith

/-- **Theorem 6**: problems `(P7)` and `(P8)` are
equivalent — any optimal solution to `(P7)` lifts to an optimal solution to `(P8)` with the
same objective, and conversely any optimal solution to `(P8)` yields an optimal solution to
`(P7)` with the same objective and tight slack inequalities `(18b)`–`(18f)` when `0 < a₁`. -/
theorem p7_p8_equivalence {ι : Type*} [Fintype ι] {hux huy D p σSq : ι → ℝ}
    {Treq H c f ηLoS ηNLoS a b a₁ a₂ a₃ RStotOpt FtotOpt : ℝ}
    (hD : ∀ u, 0 < D u) (hp : ∀ u, 0 < p u) (hσ : ∀ u, 0 < σSq u)
    (hTreq : 0 < Treq) (hH : 0 < H) (hc : 0 < c) (hf : 0 < f)
    (hη : ηLoS < ηNLoS) (ha : 0 < a) (hb : 0 < b) (ha₁ : 0 < a₁) :
    (∀ hxStar hyStar BStar νStar,
      IsOptimalP7 hux huy D p σSq Treq H c f ηLoS ηNLoS a b a₁ a₂ a₃ RStotOpt FtotOpt
        hxStar hyStar BStar νStar →
      ∃ QStar PrStar θStar,
        IsOptimalP8 hux huy D p σSq Treq H c f ηLoS ηNLoS a b a₁ a₂ a₃ RStotOpt FtotOpt
          hxStar hyStar BStar νStar QStar PrStar θStar) ∧
    (∀ hxStar hyStar BStar νStar QStar PrStar θStar,
      IsOptimalP8 hux huy D p σSq Treq H c f ηLoS ηNLoS a b a₁ a₂ a₃ RStotOpt FtotOpt
        hxStar hyStar BStar νStar QStar PrStar θStar →
      ∃ νP7, IsOptimalP7 hux huy D p σSq Treq H c f ηLoS ηNLoS a b a₁ a₂ a₃ RStotOpt FtotOpt
        hxStar hyStar BStar νP7) := by
  refine ⟨?_, ?_⟩
  · intro hxStar hyStar BStar νStar ⟨h7, hopt7⟩
    rcases feasibleP7_to_feasibleP8 hp hσ hH hc hf ha h7 with ⟨QStar, PrStar, θStar, h8⟩
    refine ⟨QStar, PrStar, θStar, h8, fun hx hy B ν Q Pr θ h8' ↦ ?_⟩
    rcases feasibleP8_to_feasibleP7 hD hp hσ hTreq hH hc hf hη ha hb h8' with ⟨B', ν', h7', hBle⟩
    refine le_trans (hopt7 hx hy B' ν' h7') ?_
    simp only [placementObjective_apply]
    gcongr
    exact hBle _
  · intro hxStar hyStar BStar νStar QStar PrStar θStar ⟨h8, hopt8⟩
    rcases feasibleP8_to_feasibleP7 hD hp hσ hTreq hH hc hf hη ha hb h8 with ⟨B', ν', h7', hBle⟩
    rcases feasibleP7_to_feasibleP8 hp hσ hH hc hf ha h7' with ⟨Q', Pr', θ', h8'⟩
    have hobj_le := hopt8 hxStar hyStar B' ν' Q' Pr' θ' h8'
    simp only [placementObjective_apply] at hobj_le
    have hsum_le : ∑ u : ι, BStar u ≤ ∑ u : ι, B' u := by nlinarith
    have hBeq : B' = BStar := by
      ext u
      have heq : B' u = BStar u :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hBle i)).mp
          (le_antisymm (Finset.sum_le_sum (fun i _ ↦ hBle i)) hsum_le) u (Finset.mem_univ u)
      exact heq
    subst hBeq
    refine ⟨ν', h7', fun hx hy B ν h7 ↦ ?_⟩
    rcases feasibleP7_to_feasibleP8 hp hσ hH hc hf ha h7 with ⟨Q, Pr, θ, h8''⟩
    exact hopt8 hx hy B ν Q Pr θ h8''

/-! ### Successive Convex Approximation `(P9)` Soundness and Monotone Descent (Algorithm 1) -/

/-- Feasibility predicate for the convex SCA subproblem `(P9)` (Eqs. `(19)`–`(22)`) around
the current linearization point `(ν', Q', Pr', θ')`. -/
def FeasibleP9 {ι : Type*} (hux huy D p σSq : ι → ℝ)
    (Treq H c f ηLoS ηNLoS a b : ℝ) (ν' Q' Pr' θ' : ι → ℝ)
    (hx hy : ℝ) (B ν Q Pr θ : ι → ℝ) : Prop :=
  (∀ u, 0 < B u) ∧
  (∀ u, D u * Real.log 2 / (Treq * B u) ≤ nuRateFn (ν u)) ∧
  (∀ u, Real.log (ν' u * (ν' u - 1)) +
      (2 * ν' u - 1) / (ν' u * (ν' u - 1)) * (ν u - ν' u) ≤
    (Real.log 10 / 10) * (ηNLoS - ηLoS) * Pr u -
      (Real.log (Q' u) + (Q u - Q' u) / Q' u) +
      channelLogConst (p u) (σSq u) c f ηNLoS) ∧
  (∀ u, (hx - hux u) ^ 2 + (hy - huy u) ^ 2 + H ^ 2 ≤ Q u) ∧
  (∀ u, 1 + a * Real.exp (-b * (θ u - a)) ≤
    1 / Pr' u - (Pr u - Pr' u) / Pr' u ^ 2) ∧
  (∀ u, Real.sin (θ' u) + Real.cos (θ' u) * (θ u - θ' u) ≤
    H / Real.sqrt (Q' u) - H * (Q u - Q' u) / (2 * Q' u * Real.sqrt (Q' u))) ∧
  (∀ u, 1 ≤ ν u) ∧
  (∀ u, 0 < Pr u ∧ Pr u ≤ 1) ∧
  (∀ u, 0 ≤ θ u ∧ θ u ≤ Real.pi / 2)

/-- First-order concavity upper bound for `log(ν(ν - 1))` on `(1, ∞)`. -/
theorem log_mul_sub_one_le_taylor {ν' ν : ℝ} (hν' : 1 < ν') (hν : 1 < ν) :
    Real.log (ν * (ν - 1)) ≤
      Real.log (ν' * (ν' - 1)) + (2 * ν' - 1) / (ν' * (ν' - 1)) * (ν - ν') := by
  have hν'0 : 0 < ν' := by linarith
  have hν'1 : 0 < ν' - 1 := sub_pos.mpr hν'
  have hν0 : 0 < ν := by linarith
  have hν1 : 0 < ν - 1 := sub_pos.mpr hν
  have hlog1 : Real.log (ν / ν') ≤ ν / ν' - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hν0 hν'0)
  have hlog2 : Real.log ((ν - 1) / (ν' - 1)) ≤ (ν - 1) / (ν' - 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hν1 hν'1)
  have hid1 : Real.log (ν * (ν - 1)) - Real.log (ν' * (ν' - 1)) =
      Real.log (ν / ν') + Real.log ((ν - 1) / (ν' - 1)) := by
    rw [Real.log_mul hν0.ne' hν1.ne', Real.log_mul hν'0.ne' hν'1.ne',
      Real.log_div hν0.ne' hν'0.ne', Real.log_div hν1.ne' hν'1.ne']
    ring
  have hid2 : (ν / ν' - 1) + ((ν - 1) / (ν' - 1) - 1) =
      (2 * ν' - 1) / (ν' * (ν' - 1)) * (ν - ν') := by
    field_simp [hν'0.ne', hν'1.ne']
    ring
  linarith

/-- First-order convexity lower bound for `-log Q` on `(0, ∞)`. -/
theorem neg_log_taylor_le_neg_log {Q' Q : ℝ} (hQ' : 0 < Q') (hQ : 0 < Q) :
    -(Real.log Q' + (Q - Q') / Q') ≤ -Real.log Q := by
  have h := Real.log_le_sub_one_of_pos (div_pos hQ hQ')
  rw [Real.log_div hQ.ne' hQ'.ne'] at h
  have hid : Q / Q' - 1 = (Q - Q') / Q' := by field_simp [hQ'.ne']
  linarith

/-- First-order convexity lower bound for `1 / Pr` on `(0, ∞)`. -/
theorem inv_taylor_le_inv {Pr' Pr : ℝ} (hPr' : 0 < Pr') (hPr : 0 < Pr) :
    1 / Pr' - (Pr - Pr') / Pr' ^ 2 ≤ 1 / Pr := by
  have hdiff : 1 / Pr - (1 / Pr' - (Pr - Pr') / Pr' ^ 2) =
      (Pr - Pr') ^ 2 / (Pr * Pr' ^ 2) := by
    field_simp [hPr.ne', hPr'.ne']
    ring
  have hnonneg : 0 ≤ (Pr - Pr') ^ 2 / (Pr * Pr' ^ 2) := by positivity
  linarith

/-- First-order concavity upper bound for `sin θ` on `[0, π / 2]`. -/
theorem sin_le_taylor {θ' θ : ℝ}
    (hθ'0 : 0 ≤ θ') (hθ'1 : θ' ≤ Real.pi / 2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    Real.sin θ ≤ Real.sin θ' + Real.cos θ' * (θ - θ') := by
  rcases lt_trichotomy θ' θ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin (fun t ↦ Real.cos t) hlt
      Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
    have hcos : Real.cos c ≤ Real.cos θ' :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθ'0 (by linarith [hc.2, Real.pi_pos]) hc.1.le
    have hdiff : 0 < θ - θ' := sub_pos.mpr hlt
    have heq : Real.sin θ - Real.sin θ' = Real.cos c * (θ - θ') :=
      ((eq_div_iff hdiff.ne').mp hslope).symm
    nlinarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin (fun t ↦ Real.cos t) hgt
      Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
    have hcos : Real.cos θ' ≤ Real.cos c :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hc.1]) (by linarith [Real.pi_pos]) hc.2.le
    have hdiff : 0 < θ' - θ := sub_pos.mpr hgt
    have heq : Real.sin θ' - Real.sin θ = Real.cos c * (θ' - θ) :=
      ((eq_div_iff hdiff.ne').mp hslope).symm
    nlinarith

/-- First-order convexity lower bound for `H / √Q` on `(0, ∞)` when `0 ≤ H`. -/
theorem inv_sqrt_taylor_le {Q' Q H : ℝ} (hQ' : 0 < Q') (hQ : 0 < Q) (hH : 0 ≤ H) :
    H / Real.sqrt Q' - H * (Q - Q') / (2 * Q' * Real.sqrt Q') ≤ H / Real.sqrt Q := by
  set s := Real.sqrt Q
  set s' := Real.sqrt Q'
  have hs : 0 < s := Real.sqrt_pos.mpr hQ
  have hs' : 0 < s' := Real.sqrt_pos.mpr hQ'
  have hQeq : Q = s ^ 2 := (Real.sq_sqrt hQ.le).symm
  have hQ'eq : Q' = s' ^ 2 := (Real.sq_sqrt hQ'.le).symm
  rw [hQeq, hQ'eq]
  have hdiff : H / s - (H / s' - H * (s ^ 2 - s' ^ 2) / (2 * s' ^ 2 * s')) =
      H * (s - s') ^ 2 * (2 * s' + s) / (2 * s * s' ^ 3) := by
    field_simp [hs.ne', hs'.ne']
    ring
  have hnonneg : 0 ≤ H * (s - s') ^ 2 * (2 * s' + s) / (2 * s * s' ^ 3) := by positivity
  linarith

/-- Every feasible iterate of the SCA subproblem `(P9)` is feasible for `(P8)` (conservative
inner approximation property of Algorithm 1). -/
theorem feasibleP9_imp_feasibleP8 {ι : Type*} {hux huy D p σSq : ι → ℝ}
    {Treq H c f ηLoS ηNLoS a b : ℝ} {ν' Q' Pr' θ' : ι → ℝ}
    (hD : ∀ u, 0 < D u) (hTreq : 0 < Treq) (hH : 0 < H)
    (hν' : ∀ u, 1 < ν' u) (hQ' : ∀ u, 0 < Q' u)
    (hPr' : ∀ u, 0 < Pr' u) (hθ' : ∀ u, 0 ≤ θ' u ∧ θ' u ≤ Real.pi / 2)
    {hx hy : ℝ} {B ν Q Pr θ : ι → ℝ}
    (h9 : FeasibleP9 hux huy D p σSq Treq H c f ηLoS ηNLoS a b ν' Q' Pr' θ' hx hy B ν Q Pr θ) :
    FeasibleP8 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx hy B ν Q Pr θ := by
  rcases h9 with ⟨hB, hrate, hlog, hQlo, hPrhi, hθhi, hν1, hPr01, hθ01⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hB, hrate, ?_, hQlo, ?_, ?_, hν1, fun u ↦ ⟨(hPr01 u).1.le, (hPr01 u).2⟩, hθ01⟩
  · intro u
    have hνgt : 1 < ν u := one_lt_of_nuRateFn_pos (hν1 u)
      (lt_of_lt_of_le (div_pos (mul_pos (hD u) hlog2) (mul_pos hTreq (hB u))) (hrate u))
    have hQpos : 0 < Q u := lt_of_lt_of_le (by positivity) (hQlo u)
    have h1 := log_mul_sub_one_le_taylor (hν' u) hνgt
    have h2 := neg_log_taylor_le_neg_log (hQ' u) hQpos
    have h3 := hlog u
    linarith
  · intro u
    exact le_trans (hPrhi u) (inv_taylor_le_inv (hPr' u) (hPr01 u).1)
  · intro u
    have hQpos : 0 < Q u := lt_of_lt_of_le (by positivity) (hQlo u)
    have h1 := sin_le_taylor (hθ' u).1 (hθ' u).2 (hθ01 u).1 (hθ01 u).2
    have h2 := inv_sqrt_taylor_le (hQ' u) hQpos hH.le
    have h3 := hθhi u
    linarith

/-- Any `(P11)`-feasible point `(hx', hy', B', ν', Q', Pr', θ')` is automatically feasible for
the linearized subproblem `(P9)` centered at itself, ensuring monotone descent in Algorithm 1. -/
theorem anchor_feasibleP9 {ι : Type*} {hux huy D p σSq : ι → ℝ}
    {Treq H c f ηLoS ηNLoS a b : ℝ} {hx' hy' : ℝ} {B' ν' Q' Pr' θ' : ι → ℝ}
    (h11 : FeasibleP11 hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx' hy' B' ν' Q' Pr' θ') :
    FeasibleP9 hux huy D p σSq Treq H c f ηLoS ηNLoS a b
      ν' Q' Pr' θ' hx' hy' B' ν' Q' Pr' θ' := by
  rcases h11 with ⟨hB, hν, hQ, hPr, hθ, hrate, hlog, hQeq, hPreq, hθeq⟩
  refine ⟨hB, fun u ↦ (hrate u).ge, ?_, fun u ↦ (hQeq u).ge, ?_, ?_,
    fun u ↦ (hν u).le, hPr, hθ⟩
  · intro u
    simp [hlog u]
  · intro u
    simp [hPreq u]
  · intro u
    simp [hθeq u]

/-- Geometric center initialization `(hx₀, hy₀)` of sensors in Algorithm 1. -/
noncomputable def algo1InitCoords {ι : Type*} [Fintype ι] (hux huy : ι → ℝ) : ℝ × ℝ :=
  ((∑ u : ι, hux u) / (Fintype.card ι : ℝ), (∑ u : ι, huy u) / (Fintype.card ι : ℝ))

/-- Initial slack and primal variables `(B₀, ν₀, Q₀, Pr₀, θ₀)` generated from `(hx₀, hy₀)` in
Algorithm 1. -/
noncomputable def algo1InitVars {ι : Type*} (hux huy D p σSq : ι → ℝ)
    (Treq H c f ηLoS ηNLoS a b hx0 hy0 : ℝ) :
    (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  let Q0 : ι → ℝ := fun u ↦ userDistance hx0 hy0 (hux u) (huy u) H ^ 2
  let θ0 : ι → ℝ := fun u ↦ elevationAngle hx0 hy0 (hux u) (huy u) H
  let Pr0 : ι → ℝ := fun u ↦ losProbability a b (θ0 u)
  let ν0 : ι → ℝ := fun u ↦
    (1 + Real.sqrt (1 + 4 * (p u / σSq u) *
      largeScaleGain c f ηLoS ηNLoS a b hx0 hy0 (hux u) (huy u) H ^ 2)) / 2
  let B0 : ι → ℝ := fun u ↦ D u * Real.log 2 / (Treq * nuRateFn (ν0 u))
  (B0, ν0, Q0, Pr0, θ0)

/-- The initialization of Algorithm 1 satisfies `FeasibleP11`, and hence
is feasible for `(P7)`, `(P8)`, and the initial linearized SCA subproblem `(P9)`. -/
theorem algo1Init_feasibleP11 {ι : Type*} {hux huy D p σSq : ι → ℝ}
    {Treq H c f ηLoS ηNLoS a b : ℝ}
    (hD : ∀ u, 0 < D u) (hp : ∀ u, 0 < p u) (hσ : ∀ u, 0 < σSq u)
    (hTreq : 0 < Treq) (hH : 0 < H) (hc : 0 < c) (hf : 0 < f) (ha : 0 < a)
    (hx0 hy0 : ℝ) :
    let v := algo1InitVars hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx0 hy0
    FeasibleP11 hux huy D p σSq Treq H c f ηLoS ηNLoS a b
      hx0 hy0 v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 := by
  intro v
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hν0_gt : ∀ u, 1 < v.2.1 u := by
    intro u
    dsimp [v, algo1InitVars]
    have hl := largeScaleGain_pos (ηLoS := ηLoS) (ηNLoS := ηNLoS) (a := a) (b := b)
      (hx := hx0) (hy := hy0) (hux := hux u) (huy := huy u) hc hf hH
    have hpos : 0 < 4 * (p u / σSq u) *
        largeScaleGain c f ηLoS ηNLoS a b hx0 hy0 (hux u) (huy u) H ^ 2 :=
      mul_pos (mul_pos (by norm_num) (div_pos (hp u) (hσ u))) (sq_pos_of_pos hl)
    have hsq : 1 < Real.sqrt (1 + 4 * (p u / σSq u) *
        largeScaleGain c f ηLoS ηNLoS a b hx0 hy0 (hux u) (huy u) H ^ 2) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + 4 * (p u / σSq u) *
            largeScaleGain c f ηLoS ηNLoS a b hx0 hy0 (hux u) (huy u) H ^ 2) :=
          Real.sqrt_lt_sqrt zero_le_one (by linarith [hpos])
    linarith
  have hν0_quad : ∀ u, v.2.1 u * (v.2.1 u - 1) =
      (p u / σSq u) * largeScaleGain c f ηLoS ηNLoS a b hx0 hy0 (hux u) (huy u) H ^ 2 := by
    intro u
    dsimp [v, algo1InitVars]
    have hl := largeScaleGain_pos (ηLoS := ηLoS) (ηNLoS := ηNLoS) (a := a) (b := b)
      (hx := hx0) (hy := hy0) (hux := hux u) (huy := huy u) hc hf hH
    have hpos : 0 < 4 * (p u / σSq u) *
        largeScaleGain c f ηLoS ηNLoS a b hx0 hy0 (hux u) (huy u) H ^ 2 :=
      mul_pos (mul_pos (by norm_num) (div_pos (hp u) (hσ u))) (sq_pos_of_pos hl)
    set S := 1 + 4 * (p u / σSq u) *
      largeScaleGain c f ηLoS ηNLoS a b hx0 hy0 (hux u) (huy u) H ^ 2
    have hS : 0 ≤ S := by dsimp [S]; linarith
    calc
      (1 + Real.sqrt S) / 2 * ((1 + Real.sqrt S) / 2 - 1)
          = (Real.sqrt S ^ 2 - 1) / 4 := by ring
      _ = (S - 1) / 4 := by rw [Real.sq_sqrt hS]
      _ = (p u / σSq u) * largeScaleGain c f ηLoS ηNLoS a b hx0 hy0 (hux u) (huy u) H ^ 2 := by
          dsimp [S]
          ring
  refine ⟨?_, hν0_gt, fun u ↦ sq_pos_of_pos (userDistance_pos hH),
    fun u ↦ ⟨losProbability_pos ha, (losProbability_lt_one ha).le⟩,
    fun u ↦ ⟨(elevationAngle_pos hH).le, elevationAngle_le_pi_div_two _ _ _ _ _⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have hpos := nuRateFn_pos (hν0_gt u)
    dsimp [v, algo1InitVars] at hpos ⊢
    exact div_pos (mul_pos (hD u) hlog2) (mul_pos hTreq hpos)
  · intro u
    have hpos := nuRateFn_pos (hν0_gt u)
    dsimp [v, algo1InitVars] at hpos ⊢
    field_simp [(hD u).ne', hlog2.ne', hTreq.ne', hpos.ne']
  · intro u
    rw [hν0_quad u]
    exact log_gain_eq_rhs (hp u) (hσ u) hc hf hH
  · intro u
    exact userDistance_sq hx0 hy0 (hux u) (huy u) H
  · intro u
    dsimp [v, algo1InitVars]
    rw [losProbability_def, one_div_one_div]
  · intro u
    dsimp [v, algo1InitVars]
    rw [Real.sqrt_sq (userDistance_pos hH).le, sin_elevationAngle hH]

example : ∃ hux huy D p σSq : Fin 2 → ℝ, ∃ Treq H c f ηLoS ηNLoS a b hx0 hy0 : ℝ,
    0 < Treq ∧ 0 < H ∧ 0 < c ∧ 0 < f ∧ 0 < a ∧ 0 < b ∧ ηLoS < ηNLoS ∧
    let v := algo1InitVars hux huy D p σSq Treq H c f ηLoS ηNLoS a b hx0 hy0
    FeasibleP11 hux huy D p σSq Treq H c f ηLoS ηNLoS a b
      hx0 hy0 v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 ∧
    FeasibleP9 hux huy D p σSq Treq H c f ηLoS ηNLoS a b
      v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 hx0 hy0 v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 ∧
    FeasibleP8 hux huy D p σSq Treq H c f ηLoS ηNLoS a b
      hx0 hy0 v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 := by
  let hux : Fin 2 → ℝ := fun u ↦ if u = 0 then 100 else -100
  let huy : Fin 2 → ℝ := fun _ ↦ 0
  let D : Fin 2 → ℝ := fun _ ↦ 10
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let σSq : Fin 2 → ℝ := fun _ ↦ 1
  let coords := algo1InitCoords hux huy
  have h11 := algo1Init_feasibleP11 (hux := hux) (huy := huy) (D := D) (p := p) (σSq := σSq)
    (Treq := 10) (H := 1000) (c := 3e8) (f := 5.8e9) (ηLoS := 0.1) (ηNLoS := 21)
    (a := 4.88) (b := 0.429) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    coords.1 coords.2
  have h9 := anchor_feasibleP9 h11
  have h8 := feasibleP9_imp_feasibleP8 (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
    h11.2.1 h11.2.2.1 (fun u ↦ (h11.2.2.2.1 u).1) h11.2.2.2.2.1 h9
  exact ⟨hux, huy, D, p, σSq, 10, 1000, 3e8, 5.8e9, 0.1, 21, 4.88, 0.429, coords.1, coords.2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    h11, h9, h8⟩

end Papers.arxiv_2603_14812
