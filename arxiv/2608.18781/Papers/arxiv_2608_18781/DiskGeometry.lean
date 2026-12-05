module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, "Characterizations of
   extremal hyperbolic rates via Herglotz measures and Koenigs linearization", arXiv:2608.18781,
   https://arxiv.org/abs/2608.18781. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WolffDenjoy.ConformalChart
public import PaperLib.Analysis.Complex.WolffDenjoy.HerglotzRate
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Analysis.Complex.Herglotz

import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
import PaperLib.Analysis.Complex.HyperbolicDomain.Basic
import PaperLib.Analysis.Complex.WolffDenjoy.ErgodicRates
import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
import PaperLib.Probability.FreeConvolution.NevanlinnaMeasure
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Pick.Nevanlinna

/-!
# Disk Hyperbolic Geometry, Julia Lower Bound, Sharpness, and Koenigs Metric Asymptotics

Formalization of the unit-disk hyperbolic geometry, asymptotic boundary estimates, first-order
hyperbolic rate, Julia lower bound, sharpness automorphism, extremal/non-extremal rate
characterizations, Herglotz--Nevanlinna representations, and Koenigs metric comparison from
Section 2 of Rahim Kargar, *Characterizations of extremal hyperbolic rates via Herglotz measures
and Koenigs linearization*, `arXiv:2608.18781` (verified under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2608_18781

open Asymptotics Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal

/-! ### Section 1: Curvature-`-1` Disk Hyperbolic Distance and Basic Predicates -/

section BasicDefinitions

/-- The hyperbolic distance on `Metric.ball (0 : ℂ) 1` normalized to Gaussian curvature `-1`. -/
noncomputable def diskHyperbolicDist (z w : ℂ) : ℝ :=
  2 * TauCeti.hyperbolicDist z w

/-- Defining formula for `diskHyperbolicDist`. -/
theorem diskHyperbolicDist_def (z w : ℂ) :
    diskHyperbolicDist z w = 2 * TauCeti.hyperbolicDist z w := by rfl

/-- On `ball 0 1`, `diskHyperbolicDist` agrees with `(domainHyperbolicDist (ball 0 1)).toReal`. -/
theorem diskHyperbolicDist_eq_domainHyperbolicDist_toReal {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    diskHyperbolicDist z w = (Complex.domainHyperbolicDist (ball (0 : ℂ) 1) z w).toReal := by
  rw [Complex.domainHyperbolicDist_ball_zero_one hz hw,
    ENNReal.toReal_ofReal (mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg z w)),
    diskHyperbolicDist_def]

/-- Logarithmic closed form for `diskHyperbolicDist` on the open unit disk. -/
theorem diskHyperbolicDist_eq_log {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    diskHyperbolicDist z w =
      Real.log ((1 + ‖(z - w) / (1 - conj w * z)‖) / (1 - ‖(z - w) / (1 - conj w * z)‖)) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden : 0 < ‖1 - conj w * z‖ := by
    have hmul : ‖conj w * z‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg w, norm_nonneg z]
    have h1 := norm_sub_norm_le (1 : ℂ) (conj w * z)
    rw [norm_one] at h1; linarith
  rw [diskHyperbolicDist_def, TauCeti.hyperbolicDist_eq_half_log hz' hw',
    show (2 : ℝ) * (1 / 2 * Real.log _) = Real.log _ by ring, norm_div]
  congr 1; field_simp [hden.ne']

/-- Symmetry of `diskHyperbolicDist`. -/
theorem diskHyperbolicDist_comm (z w : ℂ) :
    diskHyperbolicDist z w = diskHyperbolicDist w z := by
  rw [diskHyperbolicDist_def, diskHyperbolicDist_def, TauCeti.hyperbolicDist_comm]

/-- Nonnegativity of `diskHyperbolicDist`. -/
theorem diskHyperbolicDist_nonneg (z w : ℂ) : 0 ≤ diskHyperbolicDist z w :=
  mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg z w)

/-- Reflexivity of `diskHyperbolicDist`. -/
theorem diskHyperbolicDist_self (z : ℂ) : diskHyperbolicDist z z = 0 := by
  rw [diskHyperbolicDist_def, TauCeti.hyperbolicDist_self, mul_zero]

/-- Triangle inequality for `diskHyperbolicDist` on the open unit disk. -/
theorem diskHyperbolicDist_triangle {z w u : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hu : u ∈ ball (0 : ℂ) 1) :
    diskHyperbolicDist z w ≤ diskHyperbolicDist z u + diskHyperbolicDist u w := by
  rw [diskHyperbolicDist_def, diskHyperbolicDist_def, diskHyperbolicDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (TauCeti.hyperbolicDist_triangle hz hw hu) two_pos.le

/-- The horocycle quotient `‖τ - y‖ ^ 2 / (1 - ‖y‖ ^ 2)` at boundary point `τ`. -/
noncomputable def horocycleQuotient (τ y : ℂ) : ℝ :=
  ‖τ - y‖ ^ 2 / (1 - ‖y‖ ^ 2)

/-- Defining formula for `horocycleQuotient`. -/
theorem horocycleQuotient_def (τ y : ℂ) :
    horocycleQuotient τ y = ‖τ - y‖ ^ 2 / (1 - ‖y‖ ^ 2) := by rfl

/-- A disk self-map `g` has a non-extremal hyperbolic rate when it is not extremal. -/
def HasNonExtremalHyperbolicRate (g : ℂ → ℂ) (α : ℝ) : Prop :=
  ¬ Complex.HasExtremalHyperbolicRate g α

/-- Defining formula for `HasNonExtremalHyperbolicRate`. -/
theorem hasNonExtremalHyperbolicRate_def (g : ℂ → ℂ) (α : ℝ) :
    HasNonExtremalHyperbolicRate g α ↔ ¬ Complex.HasExtremalHyperbolicRate g α := Iff.rfl

/-- Characterization of `HasNonExtremalHyperbolicRate`. -/
@[simp, grind =]
theorem hasNonExtremalHyperbolicRate_iff {g : ℂ → ℂ} {α : ℝ} :
    HasNonExtremalHyperbolicRate g α ↔ ¬ Complex.HasExtremalHyperbolicRate g α := Iff.rfl

/-- `φ` is a conformal map from `ball 0 1` onto `{w : ℂ | 0 < w.im}` sending `τ` to infinity. -/
def IsConformalDiskToUhpAt (φ : ℂ → ℂ) (τ : ℂ) : Prop :=
  DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
    BijOn φ (ball (0 : ℂ) 1) {w : ℂ | 0 < w.im} ∧
    Tendsto φ (𝓝[ball (0 : ℂ) 1] τ) (cobounded ℂ)

/-- Defining formula for `IsConformalDiskToUhpAt`. -/
theorem isConformalDiskToUhpAt_def (φ : ℂ → ℂ) (τ : ℂ) :
    IsConformalDiskToUhpAt φ τ ↔
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
        BijOn φ (ball (0 : ℂ) 1) {w : ℂ | 0 < w.im} ∧
        Tendsto φ (𝓝[ball (0 : ℂ) 1] τ) (cobounded ℂ) := Iff.rfl

/-- Characterization of `IsConformalDiskToUhpAt`. -/
@[simp, grind =]
theorem isConformalDiskToUhpAt_iff {φ : ℂ → ℂ} {τ : ℂ} :
    IsConformalDiskToUhpAt φ τ ↔
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
        BijOn φ (ball (0 : ℂ) 1) {w : ℂ | 0 < w.im} ∧
        Tendsto φ (𝓝[ball (0 : ℂ) 1] τ) (cobounded ℂ) := Iff.rfl

end BasicDefinitions

/-! ### Section 2: Boundary Asymptotic Estimate for Disk Hyperbolic Distance -/

section BoundaryAsymptotic

private lemma norm_one_sub_conj_mul_bounds {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖w‖ ≤ ‖1 - conj w * z‖ ∧ ‖1 - conj w * z‖ ≤ 1 + ‖w‖ := by
  have hmul : ‖conj w * z‖ ≤ ‖w‖ := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg w) (mem_ball_zero_iff.mp hz).le
  have h1 := norm_sub_norm_le (1 : ℂ) (conj w * z)
  have h2 := norm_sub_le (1 : ℂ) (conj w * z)
  rw [norm_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Exact error identity for `diskHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2))`. -/
theorem diskHyperbolicDist_sub_log_eq {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    diskHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2)) =
      Real.log (‖1 - conj w * z‖ ^ 2 / (1 - ‖w‖ ^ 2)) +
        2 * Real.log (1 + ‖(z - w) / (1 - conj w * z)‖) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  set p : ℝ := TauCeti.pseudoHyperbolicExpr z w
  have hp_nn : 0 ≤ p := TauCeti.pseudoHyperbolicExpr_nonneg z w
  have hp_lt : p < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz hw
  have h1z : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz'
  have h1w : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw'
  have hden : 0 < ‖1 - conj w * z‖ := by linarith [(norm_one_sub_conj_mul_bounds (w := w) hz).1]
  have hid := TauCeti.one_sub_pseudoHyperbolicExpr_sq hz' hw'
  have hfac : (1 + p) / (1 - p) =
      (1 / (1 - ‖z‖ ^ 2)) * (‖1 - conj w * z‖ ^ 2 / (1 - ‖w‖ ^ 2)) * (1 + p) ^ 2 := by
    have h1mp2 : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
    calc (1 + p) / (1 - p) = (1 + p) ^ 2 / (1 - p ^ 2) := by
            rw [h1mp2]; field_simp [show 1 - p ≠ 0 by linarith, show 1 + p ≠ 0 by linarith]
      _ = (1 / (1 - ‖z‖ ^ 2)) * (‖1 - conj w * z‖ ^ 2 / (1 - ‖w‖ ^ 2)) * (1 + p) ^ 2 := by
            rw [hid]; field_simp [h1z.ne', h1w.ne', hden.ne']
  rw [diskHyperbolicDist_eq_log hz hw, ← TauCeti.pseudoHyperbolicExpr_def z w, hfac,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  norm_num; ring

/-- Uniform global boundary asymptotic bound on `ball 0 1` depending only on `w`. -/
theorem abs_diskHyperbolicDist_sub_log_le {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    |diskHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2))| ≤
      Real.log (4 * (1 + ‖w‖) / (1 - ‖w‖)) := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1mw : 0 < 1 - ‖w‖ := sub_pos.mpr hw'
  have h1pw : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
  have h1w2 : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw'
  have ⟨hlo, hhi⟩ := norm_one_sub_conj_mul_bounds (w := w) hz
  have hp_lt : ‖(z - w) / (1 - conj w * z)‖ < 1 := by
    rw [← TauCeti.pseudoHyperbolicExpr_def]
    exact TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz hw
  have h1w2_fac : 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
  have hlog_lo : Real.log ((1 - ‖w‖) / (1 + ‖w‖)) ≤
      Real.log (‖1 - conj w * z‖ ^ 2 / (1 - ‖w‖ ^ 2)) := by
    refine Real.log_le_log (div_pos h1mw h1pw) ?_
    rw [show (1 - ‖w‖) / (1 + ‖w‖) = (1 - ‖w‖) ^ 2 / (1 - ‖w‖ ^ 2) by
      rw [h1w2_fac]; field_simp [h1mw.ne', h1pw.ne']]
    exact div_le_div_of_nonneg_right ((sq_le_sq₀ h1mw.le (by linarith)).mpr hlo) h1w2.le
  have hlog_hi : Real.log (‖1 - conj w * z‖ ^ 2 / (1 - ‖w‖ ^ 2)) ≤
      Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := by
    refine Real.log_le_log (div_pos (pow_pos (by linarith) 2) h1w2) ?_
    rw [show (1 + ‖w‖) / (1 - ‖w‖) = (1 + ‖w‖) ^ 2 / (1 - ‖w‖ ^ 2) by
      rw [h1w2_fac]; field_simp [h1mw.ne', h1pw.ne']]
    exact div_le_div_of_nonneg_right ((sq_le_sq₀ (by linarith) h1pw.le).mpr hhi) h1w2.le
  have hp_lo : 0 ≤ Real.log (1 + ‖(z - w) / (1 - conj w * z)‖) :=
    Real.log_nonneg (by linarith [norm_nonneg ((z - w) / (1 - conj w * z))])
  have hp_hi : Real.log (1 + ‖(z - w) / (1 - conj w * z)‖) ≤ Real.log 2 :=
    Real.log_le_log (by linarith [norm_nonneg ((z - w) / (1 - conj w * z))]) (by linarith)
  have h4eq : Real.log ((1 + ‖w‖) / (1 - ‖w‖)) + 2 * Real.log 2 =
      Real.log (4 * (1 + ‖w‖) / (1 - ‖w‖)) := by
    rw [show 4 * (1 + ‖w‖) / (1 - ‖w‖) = 2 ^ 2 * ((1 + ‖w‖) / (1 - ‖w‖)) by ring,
      Real.log_mul (by norm_num) (div_pos h1pw h1mw).ne', Real.log_pow]
    norm_num; ring
  have hneg : -Real.log (4 * (1 + ‖w‖) / (1 - ‖w‖)) ≤ Real.log ((1 - ‖w‖) / (1 + ‖w‖)) := by
    rw [← Real.log_inv, inv_div]
    exact Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left h1mw.le h1pw (by linarith))
  rw [diskHyperbolicDist_sub_log_eq hz hw, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Uniform `O(1)` boundary asymptotic relation on `ball 0 1`. -/
theorem diskHyperbolicDist_sub_log_isBigO {w τ : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (fun z ↦ diskHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2))) =O[𝓝[ball (0 : ℂ) 1] τ]
      (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  exact ⟨Real.log (4 * (1 + ‖w‖) / (1 - ‖w‖)), eventually_nhdsWithin_of_forall fun z hz ↦ by
    simpa using abs_diskHyperbolicDist_sub_log_le hz hw⟩

/-- Exact boundary limit of `diskHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2))` as
`z → τ` from within `ball 0 1` for `τ ∈ sphere 0 1`. -/
theorem tendsto_diskHyperbolicDist_sub_log {w τ : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1) :
    Tendsto (fun z ↦ diskHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2)))
      (𝓝[ball (0 : ℂ) 1] τ)
      (𝓝 (Real.log (4 * ‖1 - conj w * τ‖ ^ 2 / (1 - ‖w‖ ^ 2)))) := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hτ' : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  have h1w2 : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw'
  have hden_pos : 0 < ‖1 - conj w * τ‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (conj w * τ)
    rw [norm_one, norm_mul, RCLike.norm_conj, hτ', mul_one] at h1; linarith
  have hphi_tau : ‖(τ - w) / (1 - conj w * τ)‖ = 1 := by
    have hconj_eq : 1 - conj w * τ = τ * conj (τ - w) := by
      rw [map_sub, mul_sub, show τ * conj τ = 1 by rw [Complex.mul_conj', hτ']; norm_num,
        mul_comm τ (conj w)]
    rw [norm_div, hconj_eq, norm_mul, hτ', one_mul, RCLike.norm_conj,
      div_self (norm_pos_iff.mpr (sub_ne_zero.mpr fun (h : τ = w) ↦ by subst h; linarith)).ne']
  let G : ℂ → ℝ := fun z ↦
    Real.log (‖1 - conj w * z‖ ^ 2 / (1 - ‖w‖ ^ 2)) +
      2 * Real.log (1 + ‖(z - w) / (1 - conj w * z)‖)
  have hG_cont : ContinuousAt G τ := by
    have h1 : ContinuousAt (fun z : ℂ ↦ 1 - conj w * z) τ :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    have hphi : ContinuousAt (fun z : ℂ ↦ (z - w) / (1 - conj w * z)) τ :=
      (continuousAt_id.sub continuousAt_const).div h1 (norm_pos_iff.mp hden_pos)
    refine (((h1.norm.pow 2).div_const _).log (div_pos (pow_pos hden_pos 2) h1w2).ne').add ?_
    exact continuousAt_const.mul ((continuousAt_const.add hphi.norm).log
      (show (1 : ℝ) + ‖(τ - w) / (1 - conj w * τ)‖ ≠ 0 by rw [hphi_tau]; norm_num))
  have hG_val : G τ = Real.log (4 * ‖1 - conj w * τ‖ ^ 2 / (1 - ‖w‖ ^ 2)) := by
    dsimp only [G]
    rw [hphi_tau, show (1 : ℝ) + 1 = 2 by norm_num,
      show 4 * ‖1 - conj w * τ‖ ^ 2 / (1 - ‖w‖ ^ 2) =
        2 ^ 2 * (‖1 - conj w * τ‖ ^ 2 / (1 - ‖w‖ ^ 2)) by ring,
      Real.log_mul (by norm_num) (div_pos (pow_pos hden_pos 2) h1w2).ne', Real.log_pow]
    norm_num; ring
  have hlim : Tendsto G (𝓝[ball (0 : ℂ) 1] τ) (𝓝 (G τ)) :=
    hG_cont.tendsto.mono_left nhdsWithin_le_nhds
  rw [hG_val] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
    (diskHyperbolicDist_sub_log_eq hz hw).symm)

/-- Explicit attainment of the sharp boundary asymptotic constant at a boundary point `τ` with
`conj w * τ = -‖w‖`. -/
theorem exists_boundary_asymp_limit_attained {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ τ ∈ sphere (0 : ℂ) 1,
      conj w * τ = -((‖w‖ : ℝ) : ℂ) ∧
      Real.log (4 * ‖1 - conj w * τ‖ ^ 2 / (1 - ‖w‖ ^ 2)) =
        Real.log (4 * (1 + ‖w‖) / (1 - ‖w‖)) := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1mw : 0 < 1 - ‖w‖ := sub_pos.mpr hw'
  have h1pw : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
  have htau : ∃ τ ∈ sphere (0 : ℂ) 1, conj w * τ = -((‖w‖ : ℝ) : ℂ) := by
    by_cases hw0 : w = 0
    · exact ⟨1, by simp, by simp [hw0]⟩
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      refine ⟨-(w / (‖w‖ : ℂ)), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_neg, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg w), div_self hwn]
      · rw [mul_neg, ← mul_div_assoc, Complex.conj_mul', sq, mul_div_assoc,
          div_self (by exact_mod_cast hwn), mul_one]
  obtain ⟨τ, hτ, hprod⟩ := htau
  refine ⟨τ, hτ, hprod, ?_⟩
  rw [hprod, sub_neg_eq_add, show (1 : ℂ) + ((‖w‖ : ℝ) : ℂ) = ((1 + ‖w‖ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg h1pw.le]
  congr 1
  rw [show 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) by ring]
  field_simp [h1mw.ne', h1pw.ne']

/-- Sharpness of the uniform boundary asymptotic constant over boundary directions `τ`. -/
theorem sSup_boundary_asymp_limit_eq {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    sSup ((fun τ ↦ Real.log (4 * ‖1 - conj w * τ‖ ^ 2 / (1 - ‖w‖ ^ 2))) '' sphere (0 : ℂ) 1) =
      Real.log (4 * (1 + ‖w‖) / (1 - ‖w‖)) := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1mw : 0 < 1 - ‖w‖ := sub_pos.mpr hw'
  have h1pw : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
  have h1w2 : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw'
  obtain ⟨τ₀, hτ₀, _, hτ₀_eq⟩ := exists_boundary_asymp_limit_attained hw
  refine IsGreatest.csSup_eq ⟨⟨τ₀, hτ₀, hτ₀_eq⟩, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hτ' : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  have hle : ‖1 - conj w * τ‖ ≤ 1 + ‖w‖ := by
    have := norm_sub_le (1 : ℂ) (conj w * τ)
    rwa [norm_one, norm_mul, RCLike.norm_conj, hτ', mul_one] at this
  have hpos : 0 < ‖1 - conj w * τ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj w * τ)
    rw [norm_one, norm_mul, RCLike.norm_conj, hτ', mul_one] at this; linarith
  rw [show 4 * (1 + ‖w‖) / (1 - ‖w‖) = 4 * (1 + ‖w‖) ^ 2 / (1 - ‖w‖ ^ 2) by
    rw [show 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) by ring]; field_simp [h1mw.ne', h1pw.ne']]
  exact Real.log_le_log (div_pos (by positivity) h1w2)
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hpos.le h1pw.le).mpr hle) (by norm_num)) h1w2.le)

/-- Exact boundary error identity for base point `w = 0`. -/
theorem diskHyperbolicDist_zero_sub_log_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskHyperbolicDist z 0 - Real.log (1 / (1 - ‖z‖ ^ 2)) = 2 * Real.log (1 + ‖z‖) := by
  simpa using diskHyperbolicDist_sub_log_eq hz (mem_ball_self one_pos)

/-- For `w = 0`, the boundary error is strictly less than `Real.log 4` on `ball 0 1`. -/
theorem diskHyperbolicDist_zero_sub_log_lt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskHyperbolicDist z 0 - Real.log (1 / (1 - ‖z‖ ^ 2)) < Real.log 4 := by
  rw [diskHyperbolicDist_zero_sub_log_eq hz, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  exact Real.log_lt_log (by linarith [norm_nonneg z]) (by linarith [mem_ball_zero_iff.mp hz])

end BoundaryAsymptotic

/-! ### Section 3: First-Order Asymptotic Hyperbolic Rate -/

section FirstOrderRate

private lemma im_rotCayley {τ y : ℂ} (hτ : ‖τ‖ = 1) :
    (I * (τ + y) / (τ - y)).im = (1 - ‖y‖ ^ 2) / ‖τ - y‖ ^ 2 := by
  have hmul : I * (τ + y) / (τ - y) = I * ((τ + y) / (τ - y)) := by ring
  have hτ2 : τ.re * τ.re + τ.im * τ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hτ]; norm_num
  have hy2 : y.re * y.re + y.im * y.im = ‖y‖ ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hnum : (τ + y).re * (τ - y).re + (τ + y).im * (τ - y).im = 1 - ‖y‖ ^ 2 := by
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]; linarith
  rw [hmul, Complex.I_mul_im, Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div, hnum]

private lemma tendsto_one_sub_sq_norm_div_stolz {g : ℂ → ℂ} {τ : ℂ} {α M : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α) (hM : 1 < M) :
    Tendsto (fun z ↦ (1 - ‖g z‖ ^ 2) / (1 - ‖z‖ ^ 2))
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 α) := by
  have hτ : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hg.mem_sphere
  have hτ_ne : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hα_pos : 0 < α := hg.alpha_pos
  have hang := hg.hasAngularDerivAt
  have hquot : Tendsto (fun z ↦ (τ - g z) / (τ - z))
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 (α : ℂ)) :=
    Complex.hasNontangentialLimit_iff.mp (Complex.hasAngularDerivAt_iff.mp hang).2.2 M hM
  have hg_lim : Tendsto g (𝓝[Complex.stolzRegion τ M] τ) (𝓝 τ) :=
    Complex.hasNontangentialLimit_iff.mp hang.hasNontangentialLimit M hM
  have hz_lim : Tendsto (fun z : ℂ ↦ z) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 τ) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let φ : ℂ → ℂ := fun y ↦ I * (τ + y) / (τ - y)
  have hq_lim : Tendsto (fun z ↦ φ (g z) / φ z)
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 ((α⁻¹ : ℝ) : ℂ)) := by
    have h2τ : τ + τ ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hτ_ne
    have hnum : Tendsto (fun z ↦ (τ + g z) / (τ + z))
        (𝓝[Complex.stolzRegion τ M] τ) (𝓝 (1 : ℂ)) := by
      have hdiv := ((tendsto_const_nhds (x := τ)).add hg_lim).div
        ((tendsto_const_nhds (x := τ)).add hz_lim) h2τ
      rwa [div_self h2τ] at hdiv
    have hinv : Tendsto (fun z ↦ ((τ - g z) / (τ - z))⁻¹)
        (𝓝[Complex.stolzRegion τ M] τ) (𝓝 ((α⁻¹ : ℝ) : ℂ)) := by
      simpa using hquot.inv₀ (by exact_mod_cast hα_pos.ne')
    have hprod0 := hnum.mul hinv
    rw [one_mul] at hprod0
    refine hprod0.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    have hzb : z ∈ ball (0 : ℂ) 1 := (Complex.mem_stolzRegion_iff.mp hz).1
    have hτz : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      linarith [h ▸ hτ, mem_ball_zero_iff.mp hzb]
    have hτgz : τ - g z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      linarith [h ▸ hτ, mem_ball_zero_iff.mp (hg.mapsTo hzb)]
    have hadd_ne : τ + z ≠ 0 := fun h0 ↦ by
      have : ‖z‖ = ‖τ‖ := by rw [show z = -τ by linear_combination h0, norm_neg]
      linarith [mem_ball_zero_iff.mp hzb]
    dsimp only [φ]; field_simp [hτz, hτgz, hadd_ne, Complex.I_ne_zero]
  have him_lim : Tendsto (fun z ↦ (φ (g z)).im / (φ z).im)
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 α⁻¹) := by
    have herr : Tendsto (fun z ↦ ‖φ (g z) / φ z - ((α⁻¹ : ℝ) : ℂ)‖ * M)
        (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
      simpa using (hq_lim.sub (tendsto_const_nhds (x := ((α⁻¹ : ℝ) : ℂ)))).norm.mul_const M
    rw [Metric.tendsto_nhds] at herr ⊢
    intro ε hε
    filter_upwards [herr ε hε, self_mem_nhdsWithin] with z hz_err hz_stolz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (by linarith))] at hz_err
    obtain ⟨hzb, hst⟩ := Complex.mem_stolzRegion_iff.mp hz_stolz
    have h1z2 : 0 < 1 - ‖z‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hzb)
    have hτz_pos : 0 < ‖τ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      linarith [h ▸ hτ, mem_ball_zero_iff.mp hzb])
    have hφ_im : (φ z).im = (1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2 := im_rotCayley hτ
    have hφ_im_pos : 0 < (φ z).im := by rw [hφ_im]; positivity
    have hφ_ne : φ z ≠ 0 := fun h0 ↦ by rw [h0] at hφ_im_pos; simp at hφ_im_pos
    have hratio : ‖φ z‖ / (φ z).im ≤ M := by
      have hnorm : ‖φ z‖ = ‖τ + z‖ / ‖τ - z‖ := by
        dsimp only [φ]; rw [norm_div, norm_mul, Complex.norm_I, one_mul]
      rw [hnorm, hφ_im, show (‖τ + z‖ / ‖τ - z‖) / ((1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2) =
        ‖τ + z‖ * ‖τ - z‖ / (1 - ‖z‖ ^ 2) by field_simp [hτz_pos.ne', h1z2.ne'], div_le_iff₀ h1z2]
      have hsum : ‖τ + z‖ ≤ 1 + ‖z‖ := (norm_add_le τ z).trans_eq (by rw [hτ])
      nlinarith [mul_le_mul hsum hst.le (norm_nonneg _) (by linarith [norm_nonneg z])]
    have hdiff : (φ (g z)).im / (φ z).im - α⁻¹ =
        ((φ (g z) / φ z - ((α⁻¹ : ℝ) : ℂ)) * φ z).im / (φ z).im := by
      have heq : (φ (g z) / φ z - ((α⁻¹ : ℝ) : ℂ)) * φ z = φ (g z) - ((α⁻¹ : ℝ) : ℂ) * φ z := by
        rw [sub_mul, div_mul_cancel₀ _ hφ_ne]
      rw [heq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, sub_div, mul_div_cancel_right₀ _ hφ_im_pos.ne']
    rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hφ_im_pos]
    calc |((φ (g z) / φ z - ((α⁻¹ : ℝ) : ℂ)) * φ z).im| / (φ z).im
        ≤ ‖(φ (g z) / φ z - ((α⁻¹ : ℝ) : ℂ)) * φ z‖ / (φ z).im :=
          div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) hφ_im_pos.le
      _ = ‖φ (g z) / φ z - ((α⁻¹ : ℝ) : ℂ)‖ * (‖φ z‖ / (φ z).im) := by
          rw [norm_mul, mul_div_assoc]
      _ ≤ ‖φ (g z) / φ z - ((α⁻¹ : ℝ) : ℂ)‖ * M :=
          mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
      _ < ε := hz_err
  have hnorm_sq : Tendsto (fun z ↦ ‖(τ - g z) / (τ - z)‖ ^ 2)
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 (α ^ 2)) := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hα_pos.le] using hquot.norm.pow 2
  have hprod := him_lim.mul hnorm_sq
  rw [show α⁻¹ * α ^ 2 = α by field_simp [hα_pos.ne']] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  have hzb : z ∈ ball (0 : ℂ) 1 := (Complex.mem_stolzRegion_iff.mp hz).1
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hzb)
  have hτz : ‖τ - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    linarith [h ▸ hτ, mem_ball_zero_iff.mp hzb])
  have hτgz : ‖τ - g z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    linarith [h ▸ hτ, mem_ball_zero_iff.mp (hg.mapsTo hzb)])
  rw [im_rotCayley hτ, im_rotCayley hτ, norm_div]
  field_simp [h1z2.ne', hτz, hτgz]

/-- Single-step non-tangential hyperbolic distance increment for a hyperbolic disk self-map. -/
theorem tendsto_diskHyperbolicDist_step {g : ℂ → ℂ} {τ w : ℂ} {α M : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α) (hw : w ∈ ball (0 : ℂ) 1) (hM : 1 < M) :
    Tendsto (fun z ↦ diskHyperbolicDist (g z) w - diskHyperbolicDist z w)
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 (Real.log (1 / α))) := by
  have hE := tendsto_diskHyperbolicDist_sub_log hw hg.mem_sphere
  have hz_ball : Tendsto (fun z : ℂ ↦ z) (𝓝[Complex.stolzRegion τ M] τ) (𝓝[ball (0 : ℂ) 1] τ) :=
    (tendsto_id (x := 𝓝[ball (0 : ℂ) 1] τ)).mono_left
      (nhdsWithin_mono τ (Complex.stolzRegion_subset_ball τ M))
  have hgz_ball : Tendsto g (𝓝[Complex.stolzRegion τ M] τ) (𝓝[ball (0 : ℂ) 1] τ) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨Complex.hasNontangentialLimit_iff.mp hg.hasAngularDerivAt.hasNontangentialLimit M hM,
        eventually_nhdsWithin_of_forall fun _ hz ↦ hg.mapsTo (Complex.mem_stolzRegion_iff.mp hz).1⟩
  have hE_diff : Tendsto
      (fun z ↦ (diskHyperbolicDist (g z) w - Real.log (1 / (1 - ‖g z‖ ^ 2))) -
        (diskHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2))))
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
    simpa using (hE.comp hgz_ball).sub (hE.comp hz_ball)
  have hlog : Tendsto (fun z ↦ -Real.log ((1 - ‖g z‖ ^ 2) / (1 - ‖z‖ ^ 2)))
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 (Real.log (1 / α))) := by
    have h1 := ((tendsto_one_sub_sq_norm_div_stolz hg hM).log hg.alpha_pos.ne').neg
    rwa [← Real.log_inv, inv_eq_one_div] at h1
  have hsum := hlog.add hE_diff
  rw [add_zero] at hsum
  refine hsum.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  have hzb := (Complex.mem_stolzRegion_iff.mp hz).1
  have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hzb)
  have h1gz := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hg.mapsTo hzb))
  rw [Real.log_div h1gz.ne' h1z.ne', Real.log_div one_ne_zero h1gz.ne',
    Real.log_div one_ne_zero h1z.ne', Real.log_one]
  ring

/-- First-order asymptotic hyperbolic escape rate along every orbit of a hyperbolic disk map. -/
theorem tendsto_diskHyperbolicDist_div_nat {g : ℂ → ℂ} {τ z w : ℂ} {α : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α)
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ diskHyperbolicDist (g^[n] z) w / n)
      atTop (𝓝 (Real.log (1 / α))) := by
  obtain ⟨M, hM, hstolz⟩ := hg.exists_stolzRegion_iterate hz
  have horb : Tendsto (fun k : ℕ ↦ g^[k] z) atTop (𝓝[Complex.stolzRegion τ M] τ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg.tendsto_iterate hz, Eventually.of_forall hstolz⟩
  have hstep : Tendsto
      (fun k : ℕ ↦ diskHyperbolicDist (g^[k + 1] z) w - diskHyperbolicDist (g^[k] z) w)
      atTop (𝓝 (Real.log (1 / α))) :=
    ((tendsto_diskHyperbolicDist_step hg hw hM).comp horb).congr fun k ↦ by
      simp only [Function.comp_apply, Function.iterate_succ_apply']
  have htel : Tendsto
      (fun n : ℕ ↦ (diskHyperbolicDist (g^[n] z) w - diskHyperbolicDist z w) / (n : ℝ))
      atTop (𝓝 (Real.log (1 / α))) :=
    hstep.cesaro.congr fun n ↦ by
      rw [Finset.sum_range_sub (fun k ↦ diskHyperbolicDist (g^[k] z) w) n,
        Function.iterate_zero_apply, div_eq_inv_mul]
  have hadd := htel.add (tendsto_const_div_atTop_nhds_zero_nat (diskHyperbolicDist z w))
  rw [add_zero] at hadd
  refine hadd.congr fun n ↦ ?_
  rw [sub_div, sub_add_cancel]

end FirstOrderRate

/-! ### Section 4: Universal Julia Lower Bound -/

section JuliaLowerBound

/-- Universal lower bound on the hyperbolic distance along any orbit of a hyperbolic disk
self-map `g` with Denjoy--Wolff point `τ` and multiplier `α ∈ (0, 1)`. -/
theorem julia_lower_bound {g : ℂ → ℂ} {τ z w : ℂ} {α : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α)
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (n : ℕ) :
    (n : ℝ) * Real.log (1 / α) -
        Real.log (16 * horocycleQuotient τ z * ((1 + ‖w‖) / (1 - ‖w‖))) ≤
      diskHyperbolicDist (g^[n] z) w := by
  have hτ : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hg.mem_sphere
  have hα_pos : 0 < α := hg.alpha_pos
  have hzn : g^[n] z ∈ ball (0 : ℂ) 1 := hg.mapsTo.iterate n hz
  have hzn_lt : ‖g^[n] z‖ < 1 := mem_ball_zero_iff.mp hzn
  have h1zn2 : 0 < 1 - ‖g^[n] z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzn_lt
  have hRz_pos : 0 < horocycleQuotient τ z := by
    rw [horocycleQuotient_def]
    exact div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      linarith [h ▸ hτ, mem_ball_zero_iff.mp hz])) 2)
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))
  have hrad : 1 - ‖g^[n] z‖ ≤ 2 * horocycleQuotient τ z * α ^ n :=
    Complex.one_sub_norm_iterate_le_of_hasAngularDerivAt hg.differentiableOn hg.mapsTo hτ
      hα_pos.le hg.hasAngularDerivAt hz n
  have h1zn2_le : 1 - ‖g^[n] z‖ ^ 2 ≤ 4 * α ^ n * horocycleQuotient τ z := by
    have hfac : 1 - ‖g^[n] z‖ ^ 2 = (1 - ‖g^[n] z‖) * (1 + ‖g^[n] z‖) := by ring
    rw [hfac]; nlinarith [norm_nonneg (g^[n] z), sub_pos.mpr hzn_lt]
  have hlog_zn : (n : ℝ) * Real.log (1 / α) - Real.log (4 * horocycleQuotient τ z) ≤
      Real.log (1 / (1 - ‖g^[n] z‖ ^ 2)) := by
    have hle := Real.log_le_log (by positivity) (one_div_le_one_div_of_le h1zn2 h1zn2_le)
    have hlhs : Real.log (1 / (4 * α ^ n * horocycleQuotient τ z)) =
        (n : ℝ) * Real.log (1 / α) - Real.log (4 * horocycleQuotient τ z) := by
      rw [show 1 / (4 * α ^ n * horocycleQuotient τ z) =
          (1 / α) ^ n / (4 * horocycleQuotient τ z) by
            rw [one_div_pow]; field_simp [hα_pos.ne', hRz_pos.ne'],
        Real.log_div (pow_pos (one_div_pos.mpr hα_pos) n).ne' (by positivity), Real.log_pow]
    rwa [hlhs] at hle
  have hbd := (abs_le.mp (abs_diskHyperbolicDist_sub_log_le hzn hw)).1
  have h1mw : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  have h1pw : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
  have hcomb : Real.log (4 * horocycleQuotient τ z) + Real.log (4 * (1 + ‖w‖) / (1 - ‖w‖)) =
      Real.log (16 * horocycleQuotient τ z * ((1 + ‖w‖) / (1 - ‖w‖))) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
  linarith

end JuliaLowerBound

/-! ### Section 5: Sharpness of the Linear Coefficient -/

section Sharpness

/-- Canonical hyperbolic automorphism of `ball 0 1` with Denjoy--Wolff point `1` and
multiplier `α ∈ (0, 1)`. -/
noncomputable def sharpnessAutomorph (α : ℝ) (z : ℂ) : ℂ :=
  (((1 + α : ℝ) : ℂ) * z + ((1 - α : ℝ) : ℂ)) /
    (((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ))

/-- Defining formula for `sharpnessAutomorph`. -/
theorem sharpnessAutomorph_def (α : ℝ) (z : ℂ) :
    sharpnessAutomorph α z =
      (((1 + α : ℝ) : ℂ) * z + ((1 - α : ℝ) : ℂ)) /
        (((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ)) := by rfl

private lemma sharpnessAutomorph_den_ne_zero {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ)) ≠ 0 := by
  intro h0
  have heq : ‖((1 - α : ℝ) : ℂ) * z‖ = ‖((1 + α : ℝ) : ℂ)‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (by linarith)] at heq
  have hle : |1 - α| * ‖z‖ ≤ |1 - α| :=
    mul_le_of_le_one_right (abs_nonneg _) (mem_ball_zero_iff.mp hz).le
  have habs : |1 - α| < 1 + α := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma sharpnessAutomorph_mapsTo_of_pos {α : ℝ} (hα : 0 < α) :
    MapsTo (sharpnessAutomorph α) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff, sharpnessAutomorph_def, norm_div,
    div_lt_one (norm_pos_iff.mpr (sharpnessAutomorph_den_ne_zero hα hz))]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hz2 : z.re * z.re + z.im * z.im < 1 := by
    simpa [Complex.sq_norm, Complex.normSq_apply] using
      (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr (mem_ball_zero_iff.mp hz)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  nlinarith

/-- `sharpnessAutomorph α` fixes `1`. -/
theorem sharpnessAutomorph_one (α : ℝ) : sharpnessAutomorph α 1 = 1 := by
  rw [sharpnessAutomorph_def, mul_one, mul_one,
    show ((1 + α : ℝ) : ℂ) + ((1 - α : ℝ) : ℂ) = 2 by push_cast; ring,
    show ((1 - α : ℝ) : ℂ) + ((1 + α : ℝ) : ℂ) = 2 by push_cast; ring, div_self two_ne_zero]

/-- `sharpnessAutomorph α` fixes `-1` for every `α ≠ 0`. -/
theorem sharpnessAutomorph_neg_one {α : ℝ} (hα : α ≠ 0) : sharpnessAutomorph α (-1) = -1 := by
  rw [sharpnessAutomorph_def,
    show ((1 + α : ℝ) : ℂ) * (-1) + ((1 - α : ℝ) : ℂ) = -((2 * α : ℝ) : ℂ) by push_cast; ring,
    show ((1 - α : ℝ) : ℂ) * (-1) + ((1 + α : ℝ) : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; ring,
    neg_div, div_self (by exact_mod_cast mul_ne_zero two_ne_zero hα)]

/-- Derivative of `sharpnessAutomorph α` away from its pole. -/
theorem hasDerivAt_sharpnessAutomorph {α : ℝ} {z : ℂ}
    (hden : (((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ)) ≠ 0) :
    HasDerivAt (sharpnessAutomorph α)
      (((4 * α : ℝ) : ℂ) / (((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ)) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ ((1 + α : ℝ) : ℂ) * w + ((1 - α : ℝ) : ℂ))
      ((1 + α : ℝ) : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((1 + α : ℝ) : ℂ)).add_const ((1 - α : ℝ) : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ ((1 - α : ℝ) : ℂ) * w + ((1 + α : ℝ) : ℂ))
      ((1 - α : ℝ) : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((1 - α : ℝ) : ℂ)).add_const ((1 + α : ℝ) : ℂ)
  have hq := h1.div h2 hden
  rwa [show ((1 + α : ℝ) : ℂ) * (((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ)) -
      (((1 + α : ℝ) : ℂ) * z + ((1 - α : ℝ) : ℂ)) * ((1 - α : ℝ) : ℂ) = ((4 * α : ℝ) : ℂ) by
    push_cast; ring] at hq

/-- The derivative of `sharpnessAutomorph α` at `1` equals `α`. -/
theorem hasDerivAt_sharpnessAutomorph_one (α : ℝ) :
    HasDerivAt (sharpnessAutomorph α) (α : ℂ) 1 := by
  have hden : (((1 - α : ℝ) : ℂ) * 1 + ((1 + α : ℝ) : ℂ)) = 2 := by push_cast; ring
  have h := hasDerivAt_sharpnessAutomorph (α := α) (z := 1) (by rw [hden]; exact two_ne_zero)
  rw [hden, show ((4 * α : ℝ) : ℂ) / (2 : ℂ) ^ 2 = (α : ℂ) by push_cast; ring] at h
  exact h

/-- The derivative of `sharpnessAutomorph α` at `-1` equals `α⁻¹` for `α ≠ 0`. -/
theorem hasDerivAt_sharpnessAutomorph_neg_one {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt (sharpnessAutomorph α) ((α⁻¹ : ℝ) : ℂ) (-1) := by
  have hden : (((1 - α : ℝ) : ℂ) * (-1) + ((1 + α : ℝ) : ℂ)) = ((2 * α : ℝ) : ℂ) := by
    push_cast; ring
  have h := hasDerivAt_sharpnessAutomorph (α := α) (z := -1)
    (by rw [hden]; exact_mod_cast mul_ne_zero two_ne_zero hα)
  rw [hden, show ((4 * α : ℝ) : ℂ) / ((2 * α : ℝ) : ℂ) ^ 2 = ((α⁻¹ : ℝ) : ℂ) by
    push_cast; field_simp [show (α : ℂ) ≠ 0 by exact_mod_cast hα]; ring] at h
  exact h

/-- `sharpnessAutomorph α` is a bijection of `ball 0 1` onto itself for `α ∈ Ioo 0 1`. -/
theorem bijOn_sharpnessAutomorph {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    BijOn (sharpnessAutomorph α) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hcomp : ∀ (β : ℝ), 0 < β → ∀ z ∈ ball (0 : ℂ) 1,
      sharpnessAutomorph β⁻¹ (sharpnessAutomorph β z) = z := fun β hβ z hz ↦ by
    have hden := sharpnessAutomorph_den_ne_zero hβ hz
    have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hden' := sharpnessAutomorph_den_ne_zero (inv_pos.mpr hβ)
      (sharpnessAutomorph_mapsTo_of_pos hβ hz)
    simp only [sharpnessAutomorph_def] at hden' ⊢
    push_cast at hden hden' ⊢
    rw [div_eq_iff hden']
    set d : ℂ := (1 - (β : ℂ)) * z + (1 + (β : ℂ))
    field_simp [hden, hβc]
    dsimp only [d]
    ring
  refine ⟨sharpnessAutomorph_mapsTo_of_pos hα.1, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · have := congrArg (sharpnessAutomorph α⁻¹) heq
    rwa [hcomp α hα.1 z₁ hz₁, hcomp α hα.1 z₂ hz₂] at this
  · exact ⟨sharpnessAutomorph α⁻¹ w, sharpnessAutomorph_mapsTo_of_pos (inv_pos.mpr hα.1) hw,
      by simpa [inv_inv] using hcomp α⁻¹ (inv_pos.mpr hα.1) w hw⟩

/-- For every `α ∈ Ioo 0 1`, `sharpnessAutomorph α` is a hyperbolic disk map at `1` with
multiplier `α`. -/
theorem isHyperbolicDiskMap_sharpnessAutomorph {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Complex.IsHyperbolicDiskMap (sharpnessAutomorph α) 1 α := by
  have hdiff : DifferentiableOn ℂ (sharpnessAutomorph α) (ball (0 : ℂ) 1) := fun z hz ↦
    (hasDerivAt_sharpnessAutomorph
      (sharpnessAutomorph_den_ne_zero hα.1 hz)).differentiableAt.differentiableWithinAt
  rw [Complex.isHyperbolicDiskMap_iff_hasAngularDerivAt hdiff (bijOn_sharpnessAutomorph hα).mapsTo]
  refine ⟨?_, hα.2⟩
  rw [Complex.hasAngularDerivAt_iff, Complex.hasNontangentialLimit_iff]
  refine ⟨norm_one, norm_one, fun M _ ↦ ?_⟩
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sharpnessAutomorph_one α)
  have hle : 𝓝[Complex.stolzRegion 1 M] (1 : ℂ) ≤ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_mono 1 fun z hz h1 ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (Complex.mem_stolzRegion_iff.mp hz).1
      rw [h1, norm_one] at hz1; exact lt_irrefl 1 hz1
  refine (hslope.mono_left hle).congr' (eventually_nhdsWithin_of_forall fun z _ ↦ ?_)
  simp only [slope_def_field, sharpnessAutomorph_one]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-- Exact iterate hyperbolic distance for `sharpnessAutomorph α` starting at `0`. -/
theorem diskHyperbolicDist_sharpnessAutomorph_iterate {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    diskHyperbolicDist ((sharpnessAutomorph α)^[n] 0) 0 = (n : ℝ) * Real.log (1 / α) := by
  have hα0 : 0 < α := hα.1
  have hiter : ∀ k : ℕ,
      (sharpnessAutomorph α)^[k] 0 = (((1 - α ^ k) / (1 + α ^ k) : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, sharpnessAutomorph_def]
      have h1pk : (1 + (α : ℂ) ^ k) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < 1 + α ^ k by positivity).ne'
      have h1pk1 : (1 + (α : ℂ) ^ (k + 1)) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < 1 + α ^ (k + 1) by positivity).ne'
      have hden_ne : ((1 - α : ℝ) : ℂ) * (((1 - α ^ k) / (1 + α ^ k) : ℝ) : ℂ) +
          ((1 + α : ℝ) : ℂ) ≠ 0 := by
        rw [← ih]
        exact sharpnessAutomorph_den_ne_zero hα0
          ((bijOn_sharpnessAutomorph hα).mapsTo.iterate k (mem_ball_self one_pos))
      push_cast at hden_ne ⊢
      rw [div_eq_iff hden_ne]
      field_simp [h1pk, h1pk1]
      ring
  have hmem := (bijOn_sharpnessAutomorph hα).mapsTo.iterate n (mem_ball_self one_pos)
  rw [diskHyperbolicDist_eq_log hmem (mem_ball_self one_pos)]
  simp only [sub_zero, map_zero, zero_mul, div_one]
  rw [hiter n, Complex.norm_real]
  have hαn_pos : 0 < α ^ n := pow_pos hα.1 n
  have hαn_le : α ^ n ≤ 1 := pow_le_one₀ hα.1.le hα.2.le
  rw [Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
    show (1 + (1 - α ^ n) / (1 + α ^ n)) / (1 - (1 - α ^ n) / (1 + α ^ n)) = (1 / α) ^ n by
      rw [one_div_pow]; field_simp [show 1 + α ^ n ≠ 0 by linarith, hαn_pos.ne']; ring,
    Real.log_pow]

/-- Optimality of the linear slope `Real.log (1 / α)` in the universal Julia lower bound. -/
theorem julia_lower_bound_slope_optimal {β α : ℝ} (hβ : 0 < β) (hβα : β < α) (hα : α < 1) :
    ¬ ∃ C : ℝ, ∀ g τ, Complex.IsHyperbolicDiskMap g τ α →
        ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, ∀ n : ℕ,
          (n : ℝ) * Real.log (1 / β) - C ≤ diskHyperbolicDist (g^[n] z) w := by
  rintro ⟨C, hC⟩
  have hα_pos : 0 < α := hβ.trans hβα
  have hδ : 0 < Real.log (1 / β) - Real.log (1 / α) := by
    linarith [Real.log_lt_log (one_div_pos.mpr hα_pos) (one_div_lt_one_div_of_lt hβ hβα)]
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (Real.log (1 / β) - Real.log (1 / α)))
  have hbd := hC (sharpnessAutomorph α) 1 (isHyperbolicDiskMap_sharpnessAutomorph ⟨hα_pos, hα⟩)
    0 (mem_ball_self one_pos) 0 (mem_ball_self one_pos) n
  rw [diskHyperbolicDist_sharpnessAutomorph_iterate ⟨hα_pos, hα⟩ n] at hbd
  linarith [(div_lt_iff₀ hδ).mp hn]

/-- At `τ = 1` and `z = w = 0`, the explicit Julia lower-bound constant equals `Real.log 16`. -/
theorem sharpness_constant_eq_log_sixteen :
    Real.log (16 * horocycleQuotient 1 0 * ((1 + ‖(0 : ℂ)‖) / (1 - ‖(0 : ℂ)‖))) =
      Real.log 16 := by
  simp [horocycleQuotient_def]

end Sharpness

/-! ### Section 6: Extremal and Non-Extremal Rate Characterizations -/

section ExtremalRateCharacterizations

/-- Basepoint and initial-point independence of `Complex.HasExtremalHyperbolicRate`. -/
theorem hasExtremalHyperbolicRate_iff_forall {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {α : ℝ} :
    Complex.HasExtremalHyperbolicRate g α ↔
      ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, ∃ C : ℝ, ∀ n : ℕ,
        |diskHyperbolicDist (g^[n] z) w - n * Real.log (1 / α)| ≤ C := by
  rw [Complex.hasExtremalHyperbolicRate_iff,
    Complex.hasExtremalHyperbolicRateOn_iff_forall Complex.isHyperbolicDomain_ball_zero_one hg
      hmaps]
  refine forall₂_congr fun z hz ↦ forall₂_congr fun w hw ↦ exists_congr fun C ↦
    forall_congr' fun n ↦ ?_
  rw [diskHyperbolicDist_eq_domainHyperbolicDist_toReal (hmaps.iterate n hz) hw]

/-- Equivalence of `Complex.HasExtremalHyperbolicRate` with eventual boundedness by a positive
constant `C > 0` for any fixed `z, w ∈ ball 0 1`. -/
theorem hasExtremalHyperbolicRate_iff_eventually {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {α : ℝ} {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.HasExtremalHyperbolicRate g α ↔
      ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        |diskHyperbolicDist (g^[n] z) w - n * Real.log (1 / α)| ≤ C := by
  constructor
  · intro hext
    obtain ⟨C, hC⟩ := (hasExtremalHyperbolicRate_iff_forall hg hmaps).mp hext z hz w hw
    exact ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right C 1), 0,
      fun n _ ↦ (hC n).trans (le_max_left C 1)⟩
  · rintro ⟨C, _, n₀, hC⟩
    let a : ℕ → ℝ := fun n ↦ |diskHyperbolicDist (g^[n] z) w - n * Real.log (1 / α)|
    rw [Complex.hasExtremalHyperbolicRate_iff, Complex.hasExtremalHyperbolicRateOn_iff]
    refine ⟨z, hz, w, hw, max C ((Finset.range (n₀ + 1)).sup' ⟨0, by simp⟩ a), fun n ↦ ?_⟩
    rw [← diskHyperbolicDist_eq_domainHyperbolicDist_toReal (hmaps.iterate n hz) hw]
    by_cases hn : n₀ ≤ n
    · exact (hC n hn).trans (le_max_left _ _)
    · exact (Finset.le_sup' a (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

/-- For a hyperbolic disk self-map, extremality is equivalent to upper boundedness of the
deviation `diskHyperbolicDist (g^[n] z) w - n * Real.log (1 / α)`. -/
theorem hasExtremalHyperbolicRate_iff_bddAbove {g : ℂ → ℂ} {τ z w : ℂ} {α : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α)
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.HasExtremalHyperbolicRate g α ↔
      BddAbove (Set.range fun n : ℕ ↦
        diskHyperbolicDist (g^[n] z) w - n * Real.log (1 / α)) := by
  constructor
  · intro hext
    obtain ⟨C, hC⟩ :=
      (hasExtremalHyperbolicRate_iff_forall hg.differentiableOn hg.mapsTo).mp hext z hz w hw
    exact ⟨C, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hC n)).2⟩
  · rintro ⟨M, hM⟩
    set K : ℝ := Real.log (16 * horocycleQuotient τ z * ((1 + ‖w‖) / (1 - ‖w‖)))
    rw [Complex.hasExtremalHyperbolicRate_iff, Complex.hasExtremalHyperbolicRateOn_iff]
    refine ⟨z, hz, w, hw, max |M| |K|, fun n ↦ ?_⟩
    rw [← diskHyperbolicDist_eq_domainHyperbolicDist_toReal (hg.mapsTo.iterate n hz) hw, abs_le]
    have hhi := hM (Set.mem_range_self n)
    have hlo := julia_lower_bound hg hz hw n
    exact ⟨by linarith [le_abs_self K, le_max_right |M| |K|],
      by linarith [le_abs_self M, le_max_left |M| |K|]⟩

private lemma exists_ge_of_not_bddAbove {a : ℕ → ℝ} (h : ¬ BddAbove (Set.range a))
    (M : ℝ) (N : ℕ) : ∃ n ≥ N, M ≤ a n := by
  by_contra hcon
  push Not at hcon
  refine h ⟨max M ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ a), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · exact (hcon n hn).le.trans (le_max_left _ _)
  · exact (Finset.le_sup' a (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

/-- A hyperbolic disk self-map is non-extremal if and only if the `limsup` of its deviation equals
`⊤`. -/
theorem hasNonExtremalHyperbolicRate_iff_limsup_eq_top {g : ℂ → ℂ} {τ z w : ℂ} {α : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α)
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    HasNonExtremalHyperbolicRate g α ↔
      limsup (fun n : ℕ ↦
        ((diskHyperbolicDist (g^[n] z) w - n * Real.log (1 / α) : ℝ) : EReal)) atTop = ⊤ := by
  rw [hasNonExtremalHyperbolicRate_iff, hasExtremalHyperbolicRate_iff_bddAbove hg hz hw]
  set a : ℕ → ℝ := fun n ↦ diskHyperbolicDist (g^[n] z) w - n * Real.log (1 / α)
  constructor
  · intro hnot
    have hge : ∀ r : ℝ, (r : EReal) ≤ limsup (fun n : ℕ ↦ (a n : EReal)) atTop := fun r ↦ by
      refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hr⟩ := exists_ge_of_not_bddAbove hnot r N
      exact ⟨n, hn, EReal.coe_le_coe_iff.mpr hr⟩
    cases hx : limsup (fun n : ℕ ↦ (a n : EReal)) atTop with
    | top => rfl
    | bot => have := hge 0; rw [hx] at this; exact absurd this (by simp)
    | coe r =>
      have := hge (r + 1)
      rw [hx, EReal.coe_le_coe_iff] at this
      linarith
  · intro htop ⟨M, hM⟩
    have hle : limsup (fun n : ℕ ↦ (a n : EReal)) atTop ≤ (M : EReal) :=
      limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hM (Set.mem_range_self n)))
    exact (EReal.coe_lt_top M).not_ge (htop ▸ hle)

/-- A hyperbolic disk self-map is non-extremal if and only if its deviation diverges to `+∞`
along some strictly increasing subsequence. -/
theorem hasNonExtremalHyperbolicRate_iff_exists_subseq {g : ℂ → ℂ} {τ z w : ℂ} {α : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α)
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    HasNonExtremalHyperbolicRate g α ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ diskHyperbolicDist (g^[φ j] z) w - (φ j : ℝ) * Real.log (1 / α))
          atTop atTop := by
  rw [hasNonExtremalHyperbolicRate_iff, hasExtremalHyperbolicRate_iff_bddAbove hg hz hw]
  set a : ℕ → ℝ := fun n ↦ diskHyperbolicDist (g^[n] z) w - n * Real.log (1 / α)
  constructor
  · intro hnot
    have hstep : ∀ (j N : ℕ), ∃ n ≥ N, (j : ℝ) ≤ a n :=
      fun j N ↦ exists_ge_of_not_bddAbove hnot (j : ℝ) N
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
      (fun j prev ↦ Classical.choose (hstep (j + 1) (prev + 1)))
    have hφ_lt : ∀ j : ℕ, φ j < φ (j + 1) := fun j ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hstep (j + 1) (φ j + 1))).1
    have hφ_ge : ∀ j : ℕ, (j : ℝ) ≤ a (φ j) := fun j ↦ by
      cases j with
      | zero => exact (Classical.choose_spec (hstep 0 0)).2
      | succ j => exact (Classical.choose_spec (hstep (j + 1) (φ j + 1))).2
    exact ⟨φ, strictMono_nat_of_lt_succ hφ_lt,
      tendsto_atTop_mono hφ_ge tendsto_natCast_atTop_atTop⟩
  · rintro ⟨φ, _, hlim⟩ ⟨M, hM⟩
    obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp hlim (M + 1)).exists
    linarith [hM (Set.mem_range_self (φ j))]

end ExtremalRateCharacterizations

/-! ### Section 7: Herglotz and Nevanlinna Representations -/

section HerglotzNevanlinna

/-- Unique Herglotz representation on `ball 0 1` for holomorphic functions with nonnegative
real part. -/
theorem herglotz_disk_representation {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (p z).re) :
    ∃! μ : Measure Circle, IsFiniteMeasure μ ∧
      ∀ z ∈ ball (0 : ℂ) 1, p z = μ.herglotzTransform z + ((p 0).im : ℂ) * I := by
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hp hre
  refine ⟨μ, ⟨hμ, hrep⟩, fun ν ⟨hν, hνrep⟩ ↦ ?_⟩
  let _ := hμ
  let _ := hν
  exact MeasureTheory.Measure.ext_of_herglotzTransform_eq fun z hz ↦
    add_right_cancel ((hνrep z hz).symm.trans (hrep z hz))

private lemma inv_one_add_sq_smul_nevanlinnaKernel {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    (1 + t ^ 2 : ℝ)⁻¹ • TauCeti.nevanlinnaKernel z t =
      ((t : ℂ) - z)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2) := by
  have htz : (t : ℂ) - z ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have h1t : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne'
  rw [TauCeti.nevanlinnaKernel_def, Complex.real_smul]
  push_cast; field_simp [htz, h1t]; ring

/-- Nevanlinna integral representation characterization of holomorphic functions with nonnegative
imaginary part on the upper half-plane. -/
theorem nevanlinna_uhp_representation_iff {f : ℂ → ℂ} :
    (DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧
        ∀ z ∈ {z : ℂ | 0 < z.im}, 0 ≤ (f z).im) ↔
      ∃ (a b : ℝ) (ν : Measure ℝ), 0 ≤ b ∧
        Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ν ∧
        ∀ z ∈ {z : ℂ | 0 < z.im},
          f z = (a : ℂ) + (b : ℂ) * z +
            ∫ t : ℝ, (((t : ℂ) - z)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂ν := by
  constructor
  · rintro ⟨hf, him⟩
    obtain ⟨⟨a, ⟨b, hb⟩, ν⟩, ⟨hint, hrep⟩, _⟩ :=
      Complex.existsUnique_nevanlinna_of_pick_infinite hf him
    exact ⟨a, b, ν, hb, hint, hrep⟩
  · rintro ⟨a, b, ν, hb, hν_int, hrep⟩
    let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 + t ^ 2)⁻¹
    have hw_meas : Measurable w := by fun_prop
    have hw_lt : ∀ᵐ t ∂ν, w t < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    let ρ : Measure ℝ := ν.withDensity w
    have hρ_fin : IsFiniteMeasure ρ := isFiniteMeasure_withDensity <| by
      have hf := hν_int.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at hf
      have hcongr : (fun t : ℝ ↦ w t) = fun t : ℝ ↦ ‖(1 + t ^ 2)⁻¹‖ₑ := by
        ext t; dsimp only [w]; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity)]
      rw [hcongr]; exact hf.ne
    let _ := hρ_fin
    have hρ_rep : ∀ z : ℂ, 0 < z.im →
        f z = (a : ℂ) + (b : ℂ) * z + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂ρ := fun z hz ↦ by
      rw [hrep z hz, integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      change (((t : ℂ) - z)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)) =
        (ENNReal.ofReal (1 + t ^ 2)⁻¹).toReal • TauCeti.nevanlinnaKernel z t
      rw [ENNReal.toReal_ofReal (by positivity), inv_one_add_sq_smul_nevanlinnaKernel hz t]
    refine ⟨?_, fun z hz ↦
      (mul_nonneg hb (show (0 : ℝ) < z.im from hz).le).trans (Complex.uhp_mul_im_le_im hρ_rep hz)⟩
    have hdiff_rhs : DifferentiableOn ℂ
        (fun z : ℂ ↦ (a : ℂ) + ((b + ρ.real Set.univ : ℝ) : ℂ) * z -
          (1 + z ^ 2) * PaperLib.ProbabilityTheory.cauchyTransform ρ z)
        {z : ℂ | 0 < z.im} :=
      ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)).sub
        (((differentiableOn_const _).add (differentiableOn_id.pow 2)).mul
          PaperLib.ProbabilityTheory.differentiableOn_cauchyTransform)
    exact hdiff_rhs.congr fun z hz ↦ by
      rw [hρ_rep z hz, ProbabilityTheory.nevanlinna_eq_sub_cauchyTransform ρ hz a b]

/-- Uniqueness of the Nevanlinna representation triple `(a, b, ν)` on the upper half-plane. -/
theorem nevanlinna_uhp_representation_unique {f : ℂ → ℂ}
    {a₁ b₁ a₂ b₂ : ℝ} {ν₁ ν₂ : Measure ℝ}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hν₁ : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ν₁)
    (hν₂ : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ν₂)
    (hrep₁ : ∀ z ∈ {z : ℂ | 0 < z.im},
      f z = (a₁ : ℂ) + (b₁ : ℂ) * z +
        ∫ t : ℝ, (((t : ℂ) - z)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂ν₁)
    (hrep₂ : ∀ z ∈ {z : ℂ | 0 < z.im},
      f z = (a₂ : ℂ) + (b₂ : ℂ) * z +
        ∫ t : ℝ, (((t : ℂ) - z)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂ν₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ ν₁ = ν₂ := by
  have ⟨hf_diff, hf_im⟩ := nevanlinna_uhp_representation_iff.mpr ⟨a₁, b₁, ν₁, hb₁, hν₁, hrep₁⟩
  obtain ⟨p, _, hp_uniq⟩ := Complex.existsUnique_nevanlinna_of_pick_infinite hf_diff hf_im
  have heq : (⟨a₁, ⟨b₁, hb₁⟩, ν₁⟩ : ℝ × {b : ℝ // 0 ≤ b} × Measure ℝ) =
      ⟨a₂, ⟨b₂, hb₂⟩, ν₂⟩ := (hp_uniq _ ⟨hν₁, hrep₁⟩).trans (hp_uniq _ ⟨hν₂, hrep₂⟩).symm
  exact ⟨congrArg Prod.fst heq, congrArg (fun q ↦ q.2.1.1) heq, congrArg (fun q ↦ q.2.2) heq⟩

end HerglotzNevanlinna

/-! ### Section 8: Koenigs Metric Comparison in Stolz Regions -/

section KoenigsMetric

/-- Non-tangential comparison between `diskHyperbolicDist z w` and `Real.log ‖h z‖` when
`h z / φ_τ z` has a nonzero non-tangential limit `L` at `τ ∈ sphere 0 1`. -/
theorem koenigs_metric_asymp {φ_τ h : ℂ → ℂ} {τ L w : ℂ} {M : ℝ}
    (hτ : τ ∈ sphere (0 : ℂ) 1) (hφ : IsConformalDiskToUhpAt φ_τ τ)
    (hL : L ≠ 0) (hlim : Complex.HasNontangentialLimit (fun z ↦ h z / φ_τ z) τ L)
    (hw : w ∈ ball (0 : ℂ) 1) (hM : 1 < M) :
    ∃ C > 0, ∀ᶠ z in 𝓝[Complex.stolzRegion τ M] τ,
      |diskHyperbolicDist z w - Real.log ‖h z‖| ≤ C := by
  have hτ' : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  obtain ⟨a, b, ha, hφ_eq⟩ :=
    Complex.biholomorph_ball_uhp_eq_affine_cayley_of_tendsto_cobounded hτ hφ.1 hφ.2.1 hφ.2.2
  have hq_lim := Complex.hasNontangentialLimit_iff.mp hlim M hM
  have hlog_q := hq_lim.norm.log (norm_ne_zero_iff.mpr hL)
  have hev_h : ∀ᶠ z in 𝓝[Complex.stolzRegion τ M] τ,
      |Real.log ‖h z‖ - Real.log ‖φ_τ z‖| ≤ |Real.log ‖L‖| + 1 := by
    have hq_pos := hq_lim.norm.eventually (Ioi_mem_nhds (norm_pos_iff.mpr hL))
    have hlog_near : ∀ᶠ z in 𝓝[Complex.stolzRegion τ M] τ,
        |Real.log ‖h z / φ_τ z‖ - Real.log ‖L‖| ≤ 1 := by
      filter_upwards [(Metric.tendsto_nhds.mp hlog_q) 1 one_pos] with z hz
      exact (Real.dist_eq _ _ ▸ hz).le
    filter_upwards [self_mem_nhdsWithin, hq_pos, hlog_near] with z hz hpos hnear
    have hφ_im : 0 < (φ_τ z).im := hφ.2.1.mapsTo (Complex.mem_stolzRegion_iff.mp hz).1
    have hφ_norm : 0 < ‖φ_τ z‖ := norm_pos_iff.mpr fun h0 ↦ by rw [h0] at hφ_im; simp at hφ_im
    have hh_norm : 0 < ‖h z‖ :=
      (div_pos_iff_of_pos_right hφ_norm).mp (norm_div (h z) (φ_τ z) ▸ hpos)
    rw [show Real.log ‖h z‖ - Real.log ‖φ_τ z‖ = Real.log ‖h z / φ_τ z‖ by
      rw [norm_div, Real.log_div hh_norm.ne' hφ_norm.ne']]
    linarith [abs_sub_abs_le_abs_sub (Real.log ‖h z / φ_τ z‖) (Real.log ‖L‖)]
  have hmul_lim : Tendsto (fun z ↦ ‖(τ - z) * φ_τ z‖)
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 (2 * a)) := by
    have hz_lim : Tendsto (fun z : ℂ ↦ z) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 τ) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have haux := (((tendsto_const_nhds (x := τ)).add hz_lim).const_mul I).const_mul (a : ℂ) |>.add
      (((tendsto_const_nhds (x := τ)).sub hz_lim).const_mul (b : ℂ))
    have hnorm_lim : ‖(a : ℂ) * (I * (τ + τ)) + (b : ℂ) * (τ - τ)‖ = 2 * a := by
      rw [sub_self, mul_zero, add_zero, ← two_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.norm_I, Complex.norm_ofNat, hτ']
      ring
    rw [← hnorm_lim]
    refine haux.norm.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    have hzb := (Complex.mem_stolzRegion_iff.mp hz).1
    have hτz : τ - z ≠ 0 :=
      sub_ne_zero.mpr fun h0 ↦ by linarith [h0 ▸ hτ', mem_ball_zero_iff.mp hzb]
    dsimp only; rw [hφ_eq z hzb]; congr 1; field_simp [hτz]
  have hev_φ : ∀ᶠ z in 𝓝[Complex.stolzRegion τ M] τ,
      |Real.log ‖φ_τ z‖ - Real.log (1 / (1 - ‖z‖ ^ 2))| ≤
        max |Real.log (a / M)| |Real.log (6 * a)| := by
    have hnear : ∀ᶠ z in 𝓝[Complex.stolzRegion τ M] τ, |‖(τ - z) * φ_τ z‖ - 2 * a| < a := by
      filter_upwards [(Metric.tendsto_nhds.mp hmul_lim) a ha] with z hz
      exact Real.dist_eq _ _ ▸ hz
    filter_upwards [self_mem_nhdsWithin, hnear] with z hz hbd
    obtain ⟨hzb, hhi_st⟩ := Complex.mem_stolzRegion_iff.mp hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hzb
    have h1mz : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
    have h1z2 : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_lt
    have hφ_im : 0 < (φ_τ z).im := hφ.2.1.mapsTo hzb
    have hφ_norm : 0 < ‖φ_τ z‖ := norm_pos_iff.mpr fun h0 ↦ by rw [h0] at hφ_im; simp at hφ_im
    have hτz_pos : 0 < ‖τ - z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h0 ↦ by linarith [h0 ▸ hτ'])
    have habs := abs_lt.mp hbd; rw [norm_mul] at habs
    have hlo_st : 1 - ‖z‖ ≤ ‖τ - z‖ := by
      have := norm_sub_norm_le τ z; rwa [hτ'] at this
    have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
    have hratio_lo : 1 / M < (1 - ‖z‖ ^ 2) / ‖τ - z‖ := by
      rw [div_lt_div_iff₀ (by linarith) hτz_pos, one_mul, hfac]; nlinarith [norm_nonneg z]
    have hratio_hi : (1 - ‖z‖ ^ 2) / ‖τ - z‖ ≤ 2 := by
      rw [div_le_iff₀ hτz_pos, hfac]; nlinarith [norm_nonneg z]
    have hprod_eq : ‖φ_τ z‖ * (1 - ‖z‖ ^ 2) =
        (‖τ - z‖ * ‖φ_τ z‖) * ((1 - ‖z‖ ^ 2) / ‖τ - z‖) := by field_simp [hτz_pos.ne']
    have hprod_lo : a / M ≤ ‖φ_τ z‖ * (1 - ‖z‖ ^ 2) := by
      rw [hprod_eq, div_eq_mul_one_div]
      exact mul_le_mul (by linarith) hratio_lo.le (by positivity) (by linarith)
    have hprod_hi : ‖φ_τ z‖ * (1 - ‖z‖ ^ 2) ≤ 6 * a := by
      rw [hprod_eq]; nlinarith [div_nonneg h1z2.le hτz_pos.le]
    rw [show Real.log ‖φ_τ z‖ - Real.log (1 / (1 - ‖z‖ ^ 2)) =
        Real.log (‖φ_τ z‖ * (1 - ‖z‖ ^ 2)) by
      rw [Real.log_div one_ne_zero h1z2.ne', Real.log_one, zero_sub, sub_neg_eq_add,
        ← Real.log_mul hφ_norm.ne' h1z2.ne'], abs_le]
    have h1 := Real.log_le_log (by positivity) hprod_lo
    have h2 := Real.log_le_log (mul_pos hφ_norm h1z2) hprod_hi
    exact ⟨by linarith [neg_abs_le (Real.log (a / M)),
        le_max_left |Real.log (a / M)| |Real.log (6 * a)|],
      by linarith [le_abs_self (Real.log (6 * a)),
        le_max_right |Real.log (a / M)| |Real.log (6 * a)|]⟩
  set C : ℝ := Real.log (4 * (1 + ‖w‖) / (1 - ‖w‖)) +
    max |Real.log (a / M)| |Real.log (6 * a)| + (|Real.log ‖L‖| + 1) + 1
  have hC_pos : 0 < C := by
    have hlog_nn : 0 ≤ Real.log (4 * (1 + ‖w‖) / (1 - ‖w‖)) :=
      Real.log_nonneg ((one_le_div (sub_pos.mpr (mem_ball_zero_iff.mp hw))).mpr
        (by linarith [norm_nonneg w]))
    linarith [abs_nonneg (Real.log ‖L‖),
      (abs_nonneg (Real.log (a / M))).trans (le_max_left _ |Real.log (6 * a)|)]
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev_h, hev_φ] with z hz hh_bd hφ_bd
  have hdisk_bd := abs_diskHyperbolicDist_sub_log_le (Complex.mem_stolzRegion_iff.mp hz).1 hw
  rw [show diskHyperbolicDist z w - Real.log ‖h z‖ =
      (diskHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2))) -
        (Real.log ‖φ_τ z‖ - Real.log (1 / (1 - ‖z‖ ^ 2))) -
        (Real.log ‖h z‖ - Real.log ‖φ_τ z‖) by ring]
  have h1 := abs_sub (diskHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2)))
    (Real.log ‖φ_τ z‖ - Real.log (1 / (1 - ‖z‖ ^ 2)))
  have h2 := abs_sub ((diskHyperbolicDist z w - Real.log (1 / (1 - ‖z‖ ^ 2))) -
    (Real.log ‖φ_τ z‖ - Real.log (1 / (1 - ‖z‖ ^ 2)))) (Real.log ‖h z‖ - Real.log ‖φ_τ z‖)
  linarith

/-- Big-O formulation of `koenigs_metric_asymp` in Stolz regions. -/
theorem koenigs_metric_asymp_isBigO {φ_τ h : ℂ → ℂ} {τ L w : ℂ} {M : ℝ}
    (hτ : τ ∈ sphere (0 : ℂ) 1) (hφ : IsConformalDiskToUhpAt φ_τ τ)
    (hL : L ≠ 0) (hlim : Complex.HasNontangentialLimit (fun z ↦ h z / φ_τ z) τ L)
    (hw : w ∈ ball (0 : ℂ) 1) (hM : 1 < M) :
    (fun z ↦ diskHyperbolicDist z w - Real.log ‖h z‖) =O[𝓝[Complex.stolzRegion τ M] τ]
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := koenigs_metric_asymp hτ hφ hL hlim hw hM
  rw [Asymptotics.isBigO_iff]
  exact ⟨C, hC.mono fun _ hz ↦ by simpa using hz⟩

end KoenigsMetric

end Papers.arxiv_2608_18781
