module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Papers.arxiv_2605_11944.MarginalFlows
public import Papers.arxiv_2605_11944.TiltingOperators

import PaperLib.Analysis.ODE.NagumoViability
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spatial `C²` Cusp Velocity Setup and Positive Product Coupling

This module constructs the spatial `C²` cusp velocity counterexample witness
`cuspTransferAssumptions d hd` on `closedUnitBall d` (`0 < d`) together with its scalar `C²`
profile, smooth time-switching functions, reference and product couplings, and near-origin /
boundary velocity and divergence formulas.

## Main declarations

- `Papers.«arxiv-2605.11944».cuspProfile`, `Papers.«arxiv-2605.11944».cuspDeriv1`,
  `Papers.«arxiv-2605.11944».switchPhi1`, `Papers.«arxiv-2605.11944».switchPhi2`.
- `Papers.«arxiv-2605.11944».cuspReferenceCoupling`,
  `Papers.«arxiv-2605.11944».cuspVelocityFields`,
  `Papers.«arxiv-2605.11944».cuspTransferAssumptions`,
  `Papers.«arxiv-2605.11944».cuspPositiveCoupling`.

## Source correspondence

- `main.tex`: Appendix B (`\label{ass:compact_X}`--
  `\label{ass:initial_regularity}`), Appendix C (`\label{lem:density_bounds}`,
  `\label{lem:score_time_lip}`), and Appendix F.2 (`\label{lem:forcing_regularity}`,
  `\label{prop:ab_stability}`).

## Formalization notes

- Demonstrates that spatial `C²` regularity of `u_t` alone does not yield spatial or temporal
  Lipschitz continuity of `∇ log μ_t`, `ζ_t`, or `a_t` without `HasLipschitzDivGrad` (see
  `Papers/arxiv-2605.11944/README.md`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

/-! ### 1. One-dimensional `C²` cusp profile and smooth time-switching functions -/

private abbrev cuspAxisVec {d : ℕ} (hd : 0 < d) : Euclid d :=
  EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

private lemma norm_cuspAxisVec {d : ℕ} (hd : 0 < d) : ‖cuspAxisVec hd‖ = 1 := by
  simp [cuspAxisVec, EuclideanSpace.single, PiLp.norm_single]

private lemma inner_cuspAxisVec_self {d : ℕ} (hd : 0 < d) :
    ⟪cuspAxisVec hd, cuspAxisVec hd⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_cuspAxisVec hd, one_pow]

/-- One-dimensional `C²` cusp profile `s ↦ (4/15) s² √s` for `0 ≤ s` and `0` for `s < 0`. -/
def cuspProfile (s : ℝ) : ℝ :=
  if 0 ≤ s then (4 / 15 : ℝ) * s ^ 2 * Real.sqrt s else 0

/-- First derivative `(2/3) s √s` (for `0 ≤ s`) of `cuspProfile`. -/
def cuspDeriv1 (s : ℝ) : ℝ :=
  if 0 ≤ s then (2 / 3 : ℝ) * s * Real.sqrt s else 0

private def cuspDeriv2 (s : ℝ) : ℝ :=
  if 0 ≤ s then Real.sqrt s else 0

/-- Evaluation of `cuspProfile` for `0 ≤ s`. -/
theorem cuspProfile_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    cuspProfile s = (4 / 15 : ℝ) * s ^ 2 * Real.sqrt s :=
  ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Vanishing of `cuspProfile` for `s ≤ 0`. -/
theorem cuspProfile_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : cuspProfile s = 0 := by
  dsimp only [cuspProfile]; split_ifs with h0
  · have : s = 0 := le_antisymm hs h0; subst this; simp
  · rfl

/-- Evaluation of `cuspDeriv1` for `0 ≤ s`. -/
theorem cuspDeriv1_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    cuspDeriv1 s = (2 / 3 : ℝ) * s * Real.sqrt s :=
  ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Vanishing of `cuspDeriv1` for `s ≤ 0`. -/
theorem cuspDeriv1_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : cuspDeriv1 s = 0 := by
  dsimp only [cuspDeriv1]; split_ifs with h0
  · have : s = 0 := le_antisymm hs h0; subst this; simp
  · rfl

private lemma continuous_cuspDeriv2 : Continuous cuspDeriv2 := by
  have heq : cuspDeriv2 = fun s : ℝ ↦ Real.sqrt (max 0 s) := by
    ext s; dsimp only [cuspDeriv2]; split_ifs with hs
    · rw [max_eq_right hs]
    · rw [max_eq_left (not_le.mp hs).le, Real.sqrt_zero]
  rw [heq]; exact Real.continuous_sqrt.comp (continuous_const.max continuous_id)

private lemma hasDerivAt_cuspDeriv1 (s : ℝ) : HasDerivAt cuspDeriv1 (cuspDeriv2 s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : cuspDeriv1 =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      simp [cuspDeriv1, not_le.mpr ht]
    simpa [cuspDeriv2, not_le.mpr hs] using
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero, cuspDeriv1, cuspDeriv2]
    simp only [le_refl, ↓reduceIte, Real.sqrt_zero, zero_add]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |t|) :=
        continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
      simpa using hc.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hlim
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, cuspDeriv1]
    split_ifs with ht
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · have hnn : 0 ≤ (2 / 3 : ℝ) * t * Real.sqrt t :=
          mul_nonneg (mul_nonneg (by norm_num) ht_pos.le) (Real.sqrt_nonneg t)
        rw [mul_zero, sub_zero, abs_of_pos ht_pos, abs_of_nonneg hnn]
        field_simp [ht_pos.ne']; simp
    · simp
  · have hev : cuspDeriv1 =ᶠ[𝓝 s] fun t : ℝ ↦ (2 / 3 : ℝ) * t * Real.sqrt t := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      simp [cuspDeriv1, ht.le]
    have hd := (((hasDerivAt_id s).const_mul (2 / 3 : ℝ)).mul
      (Real.hasDerivAt_sqrt hs.ne')).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    simp only [cuspDeriv2, hs.le, ↓reduceIte, id_eq]
    have hsp : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    field_simp [hsp.ne']
    nlinarith [Real.sq_sqrt hs.le]

/-- Pointwise differentiability of `cuspProfile` with derivative `cuspDeriv1`. -/
theorem hasDerivAt_cuspProfile (s : ℝ) : HasDerivAt cuspProfile (cuspDeriv1 s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : cuspProfile =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      simp [cuspProfile, not_le.mpr ht]
    simpa [cuspDeriv1, not_le.mpr hs] using
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero, cuspProfile, cuspDeriv1]
    simp only [le_refl, ↓reduceIte, zero_pow two_ne_zero, mul_zero, zero_mul, zero_add, sub_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ (4 / 15 : ℝ) * |t| * Real.sqrt |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (4 / 15 : ℝ) * |t| * Real.sqrt |t|) :=
        (continuous_const.mul continuous_abs).mul (Real.continuous_sqrt.comp continuous_abs)
      simpa using hc.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hlim
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, cuspProfile]
    split_ifs with ht
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · rw [abs_of_pos ht_pos,
          abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) (Real.sqrt_nonneg t))]
        field_simp [ht_pos.ne']; exact le_rfl
    · simp only [abs_zero, mul_zero]; positivity
  · have hev : cuspProfile =ᶠ[𝓝 s] fun t : ℝ ↦ (4 / 15 : ℝ) * t ^ 2 * Real.sqrt t := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      simp [cuspProfile, ht.le]
    have hd := (((hasDerivAt_pow 2 s).const_mul (4 / 15 : ℝ)).mul
      (Real.hasDerivAt_sqrt hs.ne')).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    simp only [cuspDeriv1, hs.le, ↓reduceIte, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hsp : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    field_simp [hsp.ne']
    nlinarith [Real.sq_sqrt hs.le]

/-- `C²` smoothness of `cuspProfile` on `ℝ`. -/
theorem contDiff_cuspProfile : ContDiff ℝ 2 cuspProfile := by
  have h11 : ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 := by norm_num
  have h1 : ContDiff ℝ (1 : ℕ∞) cuspDeriv1 :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_cuspDeriv1 x).differentiableAt,
      by simpa only [funext fun x ↦ (hasDerivAt_cuspDeriv1 x).deriv]
        using continuous_cuspDeriv2⟩
  have h2 := (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mpr
    ⟨fun x ↦ (hasDerivAt_cuspProfile x).differentiableAt, by simp,
      by simpa only [funext fun x ↦ (hasDerivAt_cuspProfile x).deriv] using h1⟩
  rwa [h11] at h2

/-- Continuity of `cuspDeriv1`. -/
theorem continuous_cuspDeriv1 : Continuous cuspDeriv1 := by
  have hc : Continuous (deriv cuspProfile) :=
    (contDiff_cuspProfile.of_le (m := 1) (by norm_num)).continuous_deriv le_rfl
  simpa only [funext fun z ↦ (hasDerivAt_cuspProfile z).deriv] using hc

/-- Nonnegativity of `cuspProfile`. -/
theorem cuspProfile_nonneg (s : ℝ) : 0 ≤ cuspProfile s := by
  dsimp only [cuspProfile]; split_ifs with hs
  · positivity
  · exact le_rfl

/-- Nonnegativity of `cuspDeriv1`. -/
theorem cuspDeriv1_nonneg (s : ℝ) : 0 ≤ cuspDeriv1 s := by
  dsimp only [cuspDeriv1]; split_ifs with hs
  · positivity
  · exact le_rfl

private lemma sqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 :=
  (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr (by norm_num)

/-- Bound `cuspProfile s ≤ 1 / 16` for `s ≤ 1 / 4`. -/
theorem cuspProfile_le_of_le_quarter {s : ℝ} (hs : s ≤ 1 / 4) :
    cuspProfile s ≤ 1 / 16 := by
  dsimp only [cuspProfile]; split_ifs with h0
  · have hsq : Real.sqrt s ≤ 1 / 2 := (Real.sqrt_le_sqrt hs).trans_eq sqrt_quarter
    have hp : s ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ h0 hs 2
    nlinarith [Real.sqrt_nonneg s]
  · norm_num

/-- Bound `cuspDeriv1 s ≤ 1 / 4` for `s ≤ 1 / 4`. -/
theorem cuspDeriv1_le_of_le_quarter {s : ℝ} (hs : s ≤ 1 / 4) :
    cuspDeriv1 s ≤ 1 / 4 := by
  dsimp only [cuspDeriv1]; split_ifs with h0
  · have hsq : Real.sqrt s ≤ 1 / 2 := (Real.sqrt_le_sqrt hs).trans_eq sqrt_quarter
    nlinarith [Real.sqrt_nonneg s]
  · norm_num

/-- Bound `cuspProfile s ≤ s` on `[0, 1 / 4]`. -/
theorem cuspProfile_le_self_of_nonneg_of_le_quarter {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) :
    cuspProfile s ≤ s := by
  rw [cuspProfile_of_nonneg hs0]
  have hsq : Real.sqrt s ≤ 1 / 2 := (Real.sqrt_le_sqrt hs).trans_eq sqrt_quarter
  nlinarith [Real.sqrt_nonneg s]

/-- Smooth cutoff `1 - smoothTransition (12 * (t - 1/4))`, active on `[0, 1/4]` and `0` on
`[1/3, 1]`. -/
def switchPhi1 (t : ℝ) : ℝ := 1 - Real.smoothTransition (12 * (t - 1 / 4))

/-- Smooth turn-on `smoothTransition (12 * (t - 5/12))`, `0` on `[0, 5/12]` and `1` on
`[1/2, 1]`. -/
def switchPhi2 (t : ℝ) : ℝ := Real.smoothTransition (12 * (t - 5 / 12))

/-- Smoothness of `switchPhi1`. -/
theorem contDiff_switchPhi1 : ContDiff ℝ ∞ switchPhi1 :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- Smoothness of `switchPhi2`. -/
theorem contDiff_switchPhi2 : ContDiff ℝ ∞ switchPhi2 :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- Nonnegativity of `switchPhi1`. -/
theorem switchPhi1_nonneg (t : ℝ) : 0 ≤ switchPhi1 t :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

/-- Upper bound `switchPhi1 t ≤ 1`. -/
theorem switchPhi1_le_one (t : ℝ) : switchPhi1 t ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg _)

/-- Nonnegativity of `switchPhi2`. -/
theorem switchPhi2_nonneg (t : ℝ) : 0 ≤ switchPhi2 t :=
  Real.smoothTransition.nonneg _

/-- Upper bound `switchPhi2 t ≤ 1`. -/
theorem switchPhi2_le_one (t : ℝ) : switchPhi2 t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `switchPhi1 t = 1` for `t ≤ 1 / 4`. -/
theorem switchPhi1_eq_one {t : ℝ} (ht : t ≤ 1 / 4) : switchPhi1 t = 1 := by
  rw [switchPhi1, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- `switchPhi1 t = 0` for `1 / 3 ≤ t`. -/
theorem switchPhi1_eq_zero {t : ℝ} (ht : 1 / 3 ≤ t) : switchPhi1 t = 0 := by
  rw [switchPhi1, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- `switchPhi2 t = 0` for `t ≤ 5 / 12`. -/
theorem switchPhi2_eq_zero {t : ℝ} (ht : t ≤ 5 / 12) : switchPhi2 t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `switchPhi2 t = 1` for `1 / 2 ≤ t`. -/
theorem switchPhi2_eq_one {t : ℝ} (ht : 1 / 2 ≤ t) : switchPhi2 t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Uniform lower bound `switchPhi2 (11 / 24) ≤ switchPhi2 t` for `11 / 24 ≤ t`. -/
theorem switchPhi2_ge_half_val {t : ℝ} (ht : 11 / 24 ≤ t) :
    Real.smoothTransition (1 / 2) ≤ switchPhi2 t :=
  Real.smoothTransition.monotone (by linarith)

private lemma exists_lip_on_Icc_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |f t - f s| ≤ L * |t - s| := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max M 0, le_max_right M 0, fun t ht s hs ↦ ?_⟩
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hf.differentiable one_ne_zero x)
    (fun x hx ↦ norm_deriv_eq_norm_fderiv.trans_le ((hM x hx).trans (le_max_left M 0))) hs ht
  simpa only [Real.norm_eq_abs] using h

/-! ### 2. Cusp reference coupling, velocity fields, and positive product coupling -/

private lemma c2ScalarNormOn_const_le {d : ℕ} (X : Set (Euclid d)) (c : ℝ) :
    c2ScalarNormOn X (fun _ : Euclid d ↦ c) ≤ |c| := by
  have hg : gradient (fun _ : Euclid d ↦ c) = 0 := by ext x i; simp [gradient]
  have hf : fderiv ℝ (gradient (fun _ : Euclid d ↦ c)) = 0 := by rw [hg]; ext x w i; simp
  have h1 := supNormOn_le_of_forall_le (X := X) (f := fun _ : Euclid d ↦ c) (abs_nonneg c)
    fun _ _ ↦ by simp
  have h2 : supNormOn X (gradient (fun _ : Euclid d ↦ c)) ≤ 0 :=
    hg ▸ supNormOn_le_of_forall_le le_rfl fun _ _ ↦ by simp
  have h3 : supNormOn X (fderiv ℝ (gradient (fun _ : Euclid d ↦ c))) ≤ 0 :=
    hf ▸ supNormOn_le_of_forall_le le_rfl fun _ _ ↦ by simp
  rw [c2ScalarNormOn_def]; linarith

private lemma setIntegral_closedUnitBall_inv (d : ℕ) :
    ∫ _ in (closedUnitBall d).carrier, ((closedUnitBall d).vol.real Set.univ)⁻¹ = 1 := by
  rw [setIntegral_const]
  have hvol : (closedUnitBall d).vol Set.univ = volume (closedUnitBall d).carrier :=
    Measure.restrict_apply_univ _
  have hVB : volume.real (closedUnitBall d).carrier = (closedUnitBall d).vol.real Set.univ := by
    rw [Measure.real, Measure.real, hvol]
  rw [hVB, smul_eq_mul]; exact mul_inv_cancel₀ (closedUnitBall d).vol_univ_pos.ne'

/-- Uniform product reference coupling `π'(x, y) = V⁻²` on `closedUnitBall d`. -/
def cuspReferenceCoupling (d : ℕ) (_hd : 0 < d) : ReferenceCoupling (closedUnitBall d) where
  π0Density _ := ((closedUnitBall d).vol.real Set.univ)⁻¹ *
    ((closedUnitBall d).vol.real Set.univ)⁻¹
  μ0Density _ := ((closedUnitBall d).vol.real Set.univ)⁻¹
  ν0Density _ := ((closedUnitBall d).vol.real Set.univ)⁻¹
  C_OT := |Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹ *
    ((closedUnitBall d).vol.real Set.univ)⁻¹)|
  hC_OT_nonneg := abs_nonneg _
  C_μν := |Real.log ((closedUnitBall d).vol.real Set.univ)⁻¹|
  hC_μν_nonneg := abs_nonneg _
  π0_pos := by
    intro _ _ _ _; have hV := inv_pos.mpr (closedUnitBall d).vol_univ_pos; exact mul_pos hV hV
  π0_measurable := measurable_const
  log_π0_bound_lip := ⟨0, le_rfl, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  marginal_fst := fun _ _ ↦ by
    rw [MeasureTheory.integral_const_mul, setIntegral_closedUnitBall_inv d, mul_one]
  marginal_snd := fun _ _ ↦ by
    rw [MeasureTheory.integral_mul_const, setIntegral_closedUnitBall_inv d, one_mul]
  μ0_mass_one := setIntegral_closedUnitBall_inv d
  μ0_pos := fun _ _ ↦ inv_pos.mpr (closedUnitBall d).vol_univ_pos
  ν0_pos := fun _ _ ↦ inv_pos.mpr (closedUnitBall d).vol_univ_pos
  log_μ0_contDiff := contDiff_const
  log_ν0_contDiff := contDiff_const
  log_μ0_c2_le := c2ScalarNormOn_const_le _ _
  log_ν0_c2_le := c2ScalarNormOn_const_le _ _

private def cuspSpatialField (d : ℕ) (hd : 0 < d) (x : Euclid d) : Euclid d :=
  ((unitBallBump d x : ℝ) * cuspProfile ⟪x, cuspAxisVec hd⟫_ℝ) • cuspAxisVec hd

private def cuspBumpField (d : ℕ) (hd : 0 < d) (x : Euclid d) : Euclid d :=
  (unitBallBump d x : ℝ) • cuspAxisVec hd

private lemma contDiff_cuspSpatialField {d : ℕ} (hd : 0 < d) :
    ContDiff ℝ 2 (cuspSpatialField d hd) := by
  have hbump : ContDiff ℝ 2 (fun x : Euclid d ↦ (unitBallBump d x : ℝ)) :=
    (unitBallBump d).contDiff
  have hinner : ContDiff ℝ 2 (fun x : Euclid d ↦ ⟪x, cuspAxisVec hd⟫_ℝ) := by
    have heq : (fun x : Euclid d ↦ ⟪x, cuspAxisVec hd⟫_ℝ) = innerSL ℝ (cuspAxisVec hd) :=
      funext fun x ↦ real_inner_comm (cuspAxisVec hd) x
    rw [heq]; exact (innerSL ℝ (cuspAxisVec hd)).contDiff
  exact (hbump.mul (contDiff_cuspProfile.comp hinner)).smul contDiff_const

private lemma contDiff_cuspBumpField {d : ℕ} (hd : 0 < d) :
    ContDiff ℝ 2 (cuspBumpField d hd) :=
  ((unitBallBump d).contDiff (n := 2)).smul contDiff_const

private lemma cuspSpatialField_eq_zero_of_half_le_norm {d : ℕ} (hd : 0 < d) {x : Euclid d}
    (hx : 1 / 2 ≤ ‖x‖) : cuspSpatialField d hd x = 0 := by
  have hzero := (unitBallBump d).zero_of_le_dist (by
    change (1 / 2 : ℝ) ≤ dist x 0; rw [dist_zero_right]; exact hx)
  simp [cuspSpatialField, hzero]

private lemma cuspBumpField_eq_zero_of_half_le {d : ℕ} (hd : 0 < d) {x : Euclid d}
    (hx : 1 / 2 ≤ ‖x‖) : cuspBumpField d hd x = 0 := by
  have hzero := (unitBallBump d).zero_of_le_dist (by
    change (1 / 2 : ℝ) ≤ dist x 0; rw [dist_zero_right]; exact hx)
  simp [cuspBumpField, hzero]

private lemma exists_bound_iteratedFDeriv_of_half_ball {d : ℕ} {w : Euclid d → Euclid d}
    (hw : ContDiff ℝ 2 w) (hsupp : ∀ x : Euclid d, 1 / 2 ≤ ‖x‖ → w x = 0)
    (r : ℕ) (hr : r ≤ 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Euclid d, ‖iteratedFDeriv ℝ r w x‖ ≤ M := by
  have hr2 : (r : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hr
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euclid d) 1).exists_bound_of_continuousOn
    (hw.continuous_iteratedFDeriv hr2).continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Euclid d) 1
  · exact (hC x hx).trans (le_max_left C 0)
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hmem : x ∈ (Metric.closedBall (0 : Euclid d) (1 / 2))ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith
    have hev : w =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with y hy
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact hsupp y hy.le
    rw [(hev.iteratedFDeriv ℝ r).self_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact le_max_right C 0

private lemma exists_lip_and_deriv_bound_of_half_ball {d : ℕ} {w : Euclid d → Euclid d}
    (hw : ContDiff ℝ 2 w) (hsupp : ∀ x : Euclid d, 1 / 2 ≤ ‖x‖ → w x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x y : Euclid d, ‖w x - w y‖ ≤ K * ‖x - y‖) ∧
      ∀ x : Euclid d, ‖fderiv ℝ w x‖ ≤ K ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ K := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_bound_iteratedFDeriv_of_half_ball hw hsupp 1 (by decide)
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_iteratedFDeriv_of_half_ball hw hsupp 2 le_rfl
  have hw_diff : Differentiable ℝ w := (hw.of_le (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfd (z : Euclid d) : ‖fderiv ℝ w z‖ ≤ max M₁ M₂ := by
    rw [← norm_iteratedFDeriv_one]; exact (hM₁ z).trans (le_max_left M₁ M₂)
  exact ⟨max M₁ M₂, hM₁0.trans (le_max_left M₁ M₂), fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hw_diff z) (fun z _ ↦ hfd z)
      (mem_univ y) (mem_univ x),
    fun x ↦ ⟨hfd x, (hM₂ x).trans (le_max_right M₁ M₂)⟩⟩

private lemma supNormOn_add_le {α β : Type*} [TopologicalSpace α] [SeminormedAddCommGroup β]
    {X : Set α} (hX : IsCompact X) {f g : α → β}
    (hf : ContinuousOn f X) (hg : ContinuousOn g X) :
    supNormOn X (fun x ↦ f x + g x) ≤ supNormOn X f + supNormOn X g :=
  supNormOn_le_of_forall_le (add_nonneg (supNormOn_nonneg X f) (supNormOn_nonneg X g))
    fun x hx ↦ (norm_add_le (f x) (g x)).trans (add_le_add
      (norm_le_supNormOn_of_continuousOn hX hf hx) (norm_le_supNormOn_of_continuousOn hX hg hx))

private lemma supNormOn_const_smul_le' {α β : Type*} [TopologicalSpace α] [SeminormedAddCommGroup β]
    [NormedSpace ℝ β] {X : Set α} (hX : IsCompact X) (c : ℝ) {f : α → β} (hf : ContinuousOn f X) :
    supNormOn X (fun x ↦ c • f x) ≤ |c| * supNormOn X f :=
  supNormOn_le_of_forall_le (mul_nonneg (abs_nonneg c) (supNormOn_nonneg X f)) fun x hx ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_supNormOn_of_continuousOn hX hf hx) (abs_nonneg c)

private lemma c1VecNormOn_zero {d : ℕ} (X : Set (Euclid d)) :
    c1VecNormOn X (fun _ : Euclid d ↦ (0 : Euclid d)) ≤ 0 := by
  rw [c1VecNormOn_def]
  have hs0 : supNormOn X (fun _ : Euclid d ↦ (0 : Euclid d)) ≤ 0 :=
    supNormOn_le_of_forall_le le_rfl fun _ _ ↦ by simp
  have hs1 (i : Fin d) : supNormOn X (fun x ↦ fderiv ℝ (fun _ : Euclid d ↦ (0 : Euclid d)) x
      (EuclideanSpace.single i (1 : ℝ))) ≤ 0 :=
    supNormOn_le_of_forall_le le_rfl fun _ _ ↦ by simp
  linarith [(Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun i _ ↦ hs1 i).trans_eq
    Finset.sum_const_zero]

private lemma c2VecNormOn_zero {d : ℕ} (X : Set (Euclid d)) :
    c2VecNormOn X (fun _ : Euclid d ↦ (0 : Euclid d)) ≤ 0 := by
  rw [c2VecNormOn_def]
  have hs2 (i j : Fin d) : supNormOn X (fun x ↦
      iteratedFDeriv ℝ 2 (fun _ : Euclid d ↦ (0 : Euclid d)) x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]) ≤ 0 :=
    supNormOn_le_of_forall_le le_rfl fun _ _ ↦ by simp
  have hsum2 : (∑ i : Fin d, ∑ j : Fin d, supNormOn X (fun x ↦
      iteratedFDeriv ℝ 2 (fun _ : Euclid d ↦ (0 : Euclid d)) x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)])) ≤ 0 :=
    (Finset.sum_le_sum fun i _ ↦
      (Finset.sum_le_sum fun j _ ↦ hs2 i j).trans_eq Finset.sum_const_zero).trans_eq
      Finset.sum_const_zero
  linarith [c1VecNormOn_zero X]

private lemma c1VecNormOn_add_le' {d : ℕ} {X : Set (Euclid d)} (hX : IsCompact X)
    {u₁ u₂ : Euclid d → Euclid d} (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) :
    c1VecNormOn X (fun x ↦ u₁ x + u₂ x) ≤ c1VecNormOn X u₁ + c1VecNormOn X u₂ := by
  have hd₁ : Differentiable ℝ u₁ := hu₁.differentiable one_ne_zero
  have hd₂ : Differentiable ℝ u₂ := hu₂.differentiable one_ne_zero
  rw [c1VecNormOn_def, c1VecNormOn_def, c1VecNormOn_def]
  have hsum : (∑ i : Fin d, supNormOn X
        (fun x ↦ fderiv ℝ (fun y ↦ u₁ y + u₂ y) x (EuclideanSpace.single i (1 : ℝ)))) ≤
      (∑ i : Fin d, supNormOn X (fun x ↦ fderiv ℝ u₁ x (EuclideanSpace.single i (1 : ℝ)))) +
        ∑ i : Fin d, supNormOn X (fun x ↦ fderiv ℝ u₂ x (EuclideanSpace.single i (1 : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hfd : (fun x ↦ fderiv ℝ (fun y ↦ u₁ y + u₂ y) x (EuclideanSpace.single i (1 : ℝ))) =
        fun x ↦ fderiv ℝ u₁ x (EuclideanSpace.single i (1 : ℝ)) +
          fderiv ℝ u₂ x (EuclideanSpace.single i (1 : ℝ)) := funext fun x ↦ by
      change fderiv ℝ (u₁ + u₂) x _ = _; rw [fderiv_add (hd₁ x) (hd₂ x), add_apply]
    rw [hfd]
    exact supNormOn_add_le hX
      (((hu₁.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
      (((hu₂.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
  linarith [supNormOn_add_le hX hu₁.continuous.continuousOn hu₂.continuous.continuousOn]

private lemma c2VecNormOn_add_le' {d : ℕ} {X : Set (Euclid d)} (hX : IsCompact X)
    {u₁ u₂ : Euclid d → Euclid d} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) :
    c2VecNormOn X (fun x ↦ u₁ x + u₂ x) ≤ c2VecNormOn X u₁ + c2VecNormOn X u₂ := by
  have hc (w : Euclid d → Euclid d) (hw : ContDiff ℝ 2 w) (i j : Fin d) :
      Continuous (fun x ↦ iteratedFDeriv ℝ 2 w x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euclid d) (Euclid d)
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]).continuous.comp
      (hw.continuous_iteratedFDeriv le_rfl)
  rw [c2VecNormOn_def, c2VecNormOn_def, c2VecNormOn_def]
  have hsum : (∑ i : Fin d, ∑ j : Fin d, supNormOn X (fun x ↦
        iteratedFDeriv ℝ 2 (fun y ↦ u₁ y + u₂ y) x
          ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)])) ≤
      (∑ i : Fin d, ∑ j : Fin d, supNormOn X (fun x ↦ iteratedFDeriv ℝ 2 u₁ x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)])) +
      ∑ i : Fin d, ∑ j : Fin d, supNormOn X (fun x ↦ iteratedFDeriv ℝ 2 u₂ x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h2 : (fun x ↦ iteratedFDeriv ℝ 2 (fun y ↦ u₁ y + u₂ y) x
          ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]) =
        fun x ↦ iteratedFDeriv ℝ 2 u₁ x
            ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] +
          iteratedFDeriv ℝ 2 u₂ x
            ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := funext fun x ↦ by
      change iteratedFDeriv ℝ 2 (u₁ + u₂) x _ = _
      rw [iteratedFDeriv_add_apply (hu₁.contDiffAt.of_le le_rfl) (hu₂.contDiffAt.of_le le_rfl),
        add_apply]
    rw [h2]
    exact supNormOn_add_le hX (hc u₁ hu₁ i j).continuousOn (hc u₂ hu₂ i j).continuousOn
  linarith [c1VecNormOn_add_le' hX (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num))]

private lemma c1VecNormOn_const_smul_le' {d : ℕ} {X : Set (Euclid d)} (hX : IsCompact X) (c : ℝ)
    {u : Euclid d → Euclid d} (hu : ContDiff ℝ 1 u) :
    c1VecNormOn X (fun x ↦ c • u x) ≤ |c| * c1VecNormOn X u := by
  have hd : Differentiable ℝ u := hu.differentiable one_ne_zero
  rw [c1VecNormOn_def, c1VecNormOn_def, mul_add, Finset.mul_sum]
  refine add_le_add (supNormOn_const_smul_le' hX c hu.continuous.continuousOn)
    (Finset.sum_le_sum fun i _ ↦ ?_)
  have hf : (fun x ↦ fderiv ℝ (fun y ↦ c • u y) x (EuclideanSpace.single i (1 : ℝ))) =
      fun x ↦ c • fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) := funext fun x ↦ by
    change (fderiv ℝ (c • u) x) _ = _; rw [fderiv_const_smul (hd x), smul_apply]
  rw [hf]
  exact supNormOn_const_smul_le' hX c
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)

private lemma c2VecNormOn_const_smul_le' {d : ℕ} {X : Set (Euclid d)} (hX : IsCompact X) (c : ℝ)
    {u : Euclid d → Euclid d} (hu : ContDiff ℝ 2 u) :
    c2VecNormOn X (fun x ↦ c • u x) ≤ |c| * c2VecNormOn X u := by
  have hc (i j : Fin d) : Continuous (fun x ↦ iteratedFDeriv ℝ 2 u x
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euclid d) (Euclid d)
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]).continuous.comp
      (hu.continuous_iteratedFDeriv le_rfl)
  rw [c2VecNormOn_def, c2VecNormOn_def, mul_add, Finset.mul_sum]
  refine add_le_add (c1VecNormOn_const_smul_le' hX c (hu.of_le (by norm_num)))
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have h2 : (fun x ↦ iteratedFDeriv ℝ 2 (fun y ↦ c • u y) x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]) =
      fun x ↦ c • iteratedFDeriv ℝ 2 u x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := funext fun x ↦ by
    rw [iteratedFDeriv_const_smul_apply' (hu.contDiffAt.of_le le_rfl), smul_apply]
  rw [h2]; exact supNormOn_const_smul_le' hX c (hc i j).continuousOn

/-- Compactly supported spatial `C²` cusp velocity fields `(u_t, v_t)` on `closedUnitBall d`. -/
def cuspVelocityFields (d : ℕ) (hd : 0 < d) : MarginalVelocityFields (closedUnitBall d) where
  u t x := switchPhi1 t • cuspSpatialField d hd x + switchPhi2 t • cuspBumpField d hd x
  v _ _ := 0
  C_uv := c2VecNormOn (closedUnitBall d).carrier (cuspSpatialField d hd) +
    c2VecNormOn (closedUnitBall d).carrier (cuspBumpField d hd)
  hC_uv_nonneg := add_nonneg (c2VecNormOn_nonneg _ _) (c2VecNormOn_nonneg _ _)
  L_uv := Classical.choose (exists_lip_on_Icc_of_contDiff (contDiff_switchPhi1.of_le (by simp))) *
      c1VecNormOn (closedUnitBall d).carrier (cuspSpatialField d hd) +
    Classical.choose (exists_lip_on_Icc_of_contDiff (contDiff_switchPhi2.of_le (by simp))) *
      c1VecNormOn (closedUnitBall d).carrier (cuspBumpField d hd)
  hL_uv_nonneg := add_nonneg
    (mul_nonneg (Classical.choose_spec
      (exists_lip_on_Icc_of_contDiff (contDiff_switchPhi1.of_le (by simp)))).1
      (c1VecNormOn_nonneg _ _))
    (mul_nonneg (Classical.choose_spec
      (exists_lip_on_Icc_of_contDiff (contDiff_switchPhi2.of_le (by simp)))).1
      (c1VecNormOn_nonneg _ _))
  u_cont := ((contDiff_switchPhi1.continuous.comp continuous_fst).smul
    ((contDiff_cuspSpatialField hd).continuous.comp continuous_snd)).add
    ((contDiff_switchPhi2.continuous.comp continuous_fst).smul
    ((contDiff_cuspBumpField hd).continuous.comp continuous_snd))
  v_cont := continuous_const
  u_contDiff := fun t _ ↦ ((contDiff_cuspSpatialField hd).const_smul (switchPhi1 t)).add
    ((contDiff_cuspBumpField hd).const_smul (switchPhi2 t))
  v_contDiff := fun _ _ ↦ contDiff_const
  u_iterated_cont := fun r hr ↦ by
    have hr2 : (r : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hr
    have hw1 := contDiff_cuspSpatialField hd
    have hw2 := contDiff_cuspBumpField hd
    have heq : (fun p : ℝ × Euclid d ↦ iteratedFDeriv ℝ r
          (fun x ↦ switchPhi1 p.1 • cuspSpatialField d hd x +
            switchPhi2 p.1 • cuspBumpField d hd x) p.2) =
        fun p ↦ switchPhi1 p.1 • iteratedFDeriv ℝ r (cuspSpatialField d hd) p.2 +
          switchPhi2 p.1 • iteratedFDeriv ℝ r (cuspBumpField d hd) p.2 := funext fun p ↦ by
      change iteratedFDeriv ℝ r
        ((fun y ↦ switchPhi1 p.1 • cuspSpatialField d hd y) +
          (fun y ↦ switchPhi2 p.1 • cuspBumpField d hd y)) p.2 = _
      rw [iteratedFDeriv_add_apply ((hw1.contDiffAt.of_le hr2).const_smul _)
          ((hw2.contDiffAt.of_le hr2).const_smul _),
        iteratedFDeriv_const_smul_apply' (hw1.contDiffAt.of_le hr2),
        iteratedFDeriv_const_smul_apply' (hw2.contDiffAt.of_le hr2)]
    rw [heq]
    exact (((contDiff_switchPhi1.continuous.comp continuous_fst).smul
      ((hw1.continuous_iteratedFDeriv hr2).comp continuous_snd)).add
      ((contDiff_switchPhi2.continuous.comp continuous_fst).smul
      ((hw2.continuous_iteratedFDeriv hr2).comp continuous_snd))).continuousOn
  v_iterated_cont := fun r _ ↦ by
    have heq : (fun p : ℝ × Euclid d ↦ iteratedFDeriv ℝ r (fun _ : Euclid d ↦ (0 : Euclid d)) p.2) =
        fun _ ↦ 0 := funext fun p ↦ by simp
    rw [heq]; exact continuousOn_const
  global_spatial_bound := by
    obtain ⟨K₁, hK₁0, hlip₁, hder₁⟩ := exists_lip_and_deriv_bound_of_half_ball
      (contDiff_cuspSpatialField hd) (fun x hx ↦ cuspSpatialField_eq_zero_of_half_le_norm hd hx)
    obtain ⟨K₂, _, hlip₂, hder₂⟩ := exists_lip_and_deriv_bound_of_half_ball
      (contDiff_cuspBumpField hd) (fun x hx ↦ cuspBumpField_eq_zero_of_half_le hd hx)
    set K := max K₁ K₂
    have hK0 : 0 ≤ K := hK₁0.trans (le_max_left K₁ K₂)
    have hw1 := contDiff_cuspSpatialField hd
    have hw2 := contDiff_cuspBumpField hd
    refine ⟨K + K, add_nonneg hK0 hK0, fun t _ ↦ ⟨fun x y ↦ ⟨?_,
      by simpa using mul_nonneg (add_nonneg hK0 hK0) (norm_nonneg (x - y))⟩, fun x ↦ ?_⟩⟩
    · have hsub : (switchPhi1 t • cuspSpatialField d hd x + switchPhi2 t • cuspBumpField d hd x) -
          (switchPhi1 t • cuspSpatialField d hd y + switchPhi2 t • cuspBumpField d hd y) =
          switchPhi1 t • (cuspSpatialField d hd x - cuspSpatialField d hd y) +
            switchPhi2 t • (cuspBumpField d hd x - cuspBumpField d hd y) := by
        rw [smul_sub, smul_sub]; abel
      rw [hsub]
      have h1 : ‖switchPhi1 t • (cuspSpatialField d hd x - cuspSpatialField d hd y)‖ ≤
          K * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (switchPhi1_nonneg t)]
        exact (mul_le_mul (switchPhi1_le_one t)
          ((hlip₁ x y).trans (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (norm_nonneg _)))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : ‖switchPhi2 t • (cuspBumpField d hd x - cuspBumpField d hd y)‖ ≤
          K * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (switchPhi2_nonneg t)]
        exact (mul_le_mul (switchPhi2_le_one t)
          ((hlip₂ x y).trans (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (norm_nonneg _)))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    · have hd1 : DifferentiableAt ℝ (switchPhi1 t • cuspSpatialField d hd) x :=
        ((hw1.of_le (by norm_num)).differentiable one_ne_zero x).const_smul _
      have hd2 : DifferentiableAt ℝ (switchPhi2 t • cuspBumpField d hd) x :=
        ((hw2.of_le (by norm_num)).differentiable one_ne_zero x).const_smul _
      have hfd : ‖fderiv ℝ (fun y ↦ switchPhi1 t • cuspSpatialField d hd y +
            switchPhi2 t • cuspBumpField d hd y) x‖ ≤ K + K := by
        change ‖fderiv ℝ ((switchPhi1 t • cuspSpatialField d hd) +
          (switchPhi2 t • cuspBumpField d hd)) x‖ ≤ K + K
        rw [fderiv_add hd1 hd2,
          fderiv_const_smul ((hw1.of_le (by norm_num)).differentiable one_ne_zero x),
          fderiv_const_smul ((hw2.of_le (by norm_num)).differentiable one_ne_zero x)]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (switchPhi1_nonneg t)]
          exact (mul_le_mul (switchPhi1_le_one t) ((hder₁ x).1.trans (le_max_left K₁ K₂))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [norm_smul, Real.norm_of_nonneg (switchPhi2_nonneg t)]
          exact (mul_le_mul (switchPhi2_le_one t) ((hder₂ x).1.trans (le_max_right K₁ K₂))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hit2 : ‖iteratedFDeriv ℝ 2 (fun y ↦ switchPhi1 t • cuspSpatialField d hd y +
            switchPhi2 t • cuspBumpField d hd y) x‖ ≤ K + K := by
        change ‖iteratedFDeriv ℝ 2
          ((fun y ↦ switchPhi1 t • cuspSpatialField d hd y) +
            (fun y ↦ switchPhi2 t • cuspBumpField d hd y)) x‖ ≤ K + K
        rw [iteratedFDeriv_add_apply ((hw1.contDiffAt.of_le le_rfl).const_smul _)
            ((hw2.contDiffAt.of_le le_rfl).const_smul _),
          iteratedFDeriv_const_smul_apply' (hw1.contDiffAt.of_le le_rfl),
          iteratedFDeriv_const_smul_apply' (hw2.contDiffAt.of_le le_rfl)]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (switchPhi1_nonneg t)]
          exact (mul_le_mul (switchPhi1_le_one t) ((hder₁ x).2.trans (le_max_left K₁ K₂))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [norm_smul, Real.norm_of_nonneg (switchPhi2_nonneg t)]
          exact (mul_le_mul (switchPhi2_le_one t) ((hder₂ x).2.trans (le_max_right K₁ K₂))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      refine ⟨hfd, hit2, ?_, ?_⟩ <;> simp [hK0]
  c2_bound := fun t _ ↦ by
    set B := (closedUnitBall d).carrier
    have hadd := c2VecNormOn_add_le' (closedUnitBall d).isCompact
      ((contDiff_cuspSpatialField hd).const_smul (switchPhi1 t))
      ((contDiff_cuspBumpField hd).const_smul (switchPhi2 t))
    have h1 := (c2VecNormOn_const_smul_le' (closedUnitBall d).isCompact (switchPhi1 t)
      (contDiff_cuspSpatialField hd)).trans ((mul_le_mul_of_nonneg_right
      (by rw [abs_of_nonneg (switchPhi1_nonneg t)]; exact switchPhi1_le_one t)
      (c2VecNormOn_nonneg B _)).trans_eq (one_mul _))
    have h2 := (c2VecNormOn_const_smul_le' (closedUnitBall d).isCompact (switchPhi2 t)
      (contDiff_cuspBumpField hd)).trans ((mul_le_mul_of_nonneg_right
      (by rw [abs_of_nonneg (switchPhi2_nonneg t)]; exact switchPhi2_le_one t)
      (c2VecNormOn_nonneg B _)).trans_eq (one_mul _))
    linarith [c2VecNormOn_zero B]
  time_lip_c1 := fun t ht s hs ↦ by
    set B := (closedUnitBall d).carrier
    have h0 : c1VecNormOn B (fun _ : Euclid d ↦ (0 : Euclid d) - 0) ≤ 0 := by
      simp only [sub_zero]; exact c1VecNormOn_zero B
    have hsub : (fun x ↦ (switchPhi1 t • cuspSpatialField d hd x +
          switchPhi2 t • cuspBumpField d hd x) -
          (switchPhi1 s • cuspSpatialField d hd x + switchPhi2 s • cuspBumpField d hd x)) =
        fun x ↦ (switchPhi1 t - switchPhi1 s) • cuspSpatialField d hd x +
          (switchPhi2 t - switchPhi2 s) • cuspBumpField d hd x := by
      ext x; rw [sub_smul, sub_smul]; abel_nf
    rw [hsub]
    have hL1 := (Classical.choose_spec
      (exists_lip_on_Icc_of_contDiff (contDiff_switchPhi1.of_le (by simp)))).2 t ht s hs
    have hL2 := (Classical.choose_spec
      (exists_lip_on_Icc_of_contDiff (contDiff_switchPhi2.of_le (by simp)))).2 t ht s hs
    have hadd := c1VecNormOn_add_le' (closedUnitBall d).isCompact
      (((contDiff_cuspSpatialField hd).of_le (by norm_num)).const_smul
        (switchPhi1 t - switchPhi1 s))
      (((contDiff_cuspBumpField hd).of_le (by norm_num)).const_smul
        (switchPhi2 t - switchPhi2 s))
    have h1 := (c1VecNormOn_const_smul_le' (closedUnitBall d).isCompact
      (switchPhi1 t - switchPhi1 s) ((contDiff_cuspSpatialField hd).of_le (by norm_num))).trans
      (mul_le_mul_of_nonneg_right hL1 (c1VecNormOn_nonneg B _))
    have h2 := (c1VecNormOn_const_smul_le' (closedUnitBall d).isCompact
      (switchPhi2 t - switchPhi2 s) ((contDiff_cuspBumpField hd).of_le (by norm_num))).trans
      (mul_le_mul_of_nonneg_right hL2 (c1VecNormOn_nonneg B _))
    linarith
  u_tangent := fun t _ x hx ↦ by
    have hx_mem := (closedUnitBall d).isCompact.isClosed.frontier_subset hx
    have hnorm : (1 / 2 : ℝ) ≤ ‖x‖ := by
      by_contra hlt; push Not at hlt
      exact hx.2 (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (by rw [Metric.mem_ball, dist_zero_right]; linarith))
    have hu0 : switchPhi1 t • cuspSpatialField d hd x +
        switchPhi2 t • cuspBumpField d hd x = 0 := by
      rw [cuspSpatialField_eq_zero_of_half_le_norm hd hnorm,
        cuspBumpField_eq_zero_of_half_le hd hnorm, smul_zero, smul_zero, add_zero]
    have h0cone : (0 : Euclid d) ∈ tangentConeAt ℝ≥0 (closedUnitBall d).carrier x := by
      simpa using ODE.sub_mem_tangentConeAt_of_convex (closedUnitBall d).convex hx_mem hx_mem
    simp [hu0, h0cone]
  v_tangent := fun _ _ x hx ↦ by
    have hx_mem := (closedUnitBall d).isCompact.isClosed.frontier_subset hx
    have h0cone : (0 : Euclid d) ∈ tangentConeAt ℝ≥0 (closedUnitBall d).carrier x := by
      simpa using ODE.sub_mem_tangentConeAt_of_convex (closedUnitBall d).convex hx_mem hx_mem
    simp [h0cone]

/-- Unfolding identity for `(cuspVelocityFields d hd).u`. -/
@[simp] theorem cuspVelocityFields_u_apply {d : ℕ} (hd : 0 < d) (t : ℝ) (x : Euclid d) :
    (cuspVelocityFields d hd).u t x =
      (1 - Real.smoothTransition (12 * (t - 1 / 4))) •
        ((unitBallBump d x : ℝ) *
          (if 0 ≤ ⟪x, EuclideanSpace.single ⟨0, hd⟩ 1⟫_ℝ then
            (4 / 15 : ℝ) * ⟪x, EuclideanSpace.single ⟨0, hd⟩ 1⟫_ℝ ^ 2 *
              Real.sqrt ⟪x, EuclideanSpace.single ⟨0, hd⟩ 1⟫_ℝ else 0)) •
        EuclideanSpace.single ⟨0, hd⟩ 1 +
      Real.smoothTransition (12 * (t - 5 / 12)) •
        (unitBallBump d x : ℝ) • EuclideanSpace.single ⟨0, hd⟩ 1 := by rfl

/-- Unfolding identity for `(cuspVelocityFields d hd).v`. -/
@[simp] theorem cuspVelocityFields_v_apply {d : ℕ} (hd : 0 < d) (t : ℝ) (y : Euclid d) :
    (cuspVelocityFields d hd).v t y = 0 := by rfl

/-- Near-origin reduction of `(cuspVelocityFields d hd).u t x` for `‖x‖ < 1 / 4`. -/
theorem cuspVelocityFields_u_of_norm_lt_quarter {d : ℕ} (hd : 0 < d) (t : ℝ)
    {x : Euclid d} (hx : ‖x‖ < 1 / 4) :
    (cuspVelocityFields d hd).u t x =
      (switchPhi1 t * cuspProfile ⟪x, EuclideanSpace.single ⟨0, hd⟩ 1⟫_ℝ + switchPhi2 t) •
        EuclideanSpace.single ⟨0, hd⟩ 1 := by
  have hx_cb : x ∈ Metric.closedBall (0 : Euclid d) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx.le
  have hbump : (unitBallBump d x : ℝ) = 1 := (unitBallBump d).one_of_mem_closedBall hx_cb
  change switchPhi1 t • cuspSpatialField d hd x + switchPhi2 t • cuspBumpField d hd x = _
  dsimp only [cuspSpatialField, cuspBumpField, cuspAxisVec]
  rw [hbump, one_mul, one_smul, smul_smul, add_smul]

/-- Vanishing of `(cuspVelocityFields d hd).u t x` outside the half-ball (`1 / 2 ≤ ‖x‖`). -/
theorem cuspVelocityFields_u_eq_zero_of_half_le {d : ℕ} (hd : 0 < d) (t : ℝ)
    {x : Euclid d} (hx : 1 / 2 ≤ ‖x‖) :
    (cuspVelocityFields d hd).u t x = 0 := by
  change switchPhi1 t • cuspSpatialField d hd x + switchPhi2 t • cuspBumpField d hd x = 0
  rw [cuspSpatialField_eq_zero_of_half_le_norm hd hx,
    cuspBumpField_eq_zero_of_half_le hd hx, smul_zero, smul_zero, add_zero]

/-- Explicit divergence of `(cuspVelocityFields d hd).u t` on the open ball `‖x‖ < 1 / 4`. -/
theorem divergence_cusp_u_of_norm_lt_quarter {d : ℕ} (hd : 0 < d) (t : ℝ)
    {x : Euclid d} (hx : ‖x‖ < 1 / 4) :
    divergence ((cuspVelocityFields d hd).u t) x =
      switchPhi1 t * cuspDeriv1 ⟪x, EuclideanSpace.single ⟨0, hd⟩ 1⟫_ℝ := by
  have hx_ball : x ∈ Metric.ball (0 : Euclid d) (1 / 4) := by
    rwa [Metric.mem_ball, dist_zero_right]
  have hev : (cuspVelocityFields d hd).u t =ᶠ[𝓝 x]
      fun y ↦ (switchPhi1 t * cuspProfile ⟪y, cuspAxisVec hd⟫_ℝ + switchPhi2 t) •
        cuspAxisVec hd := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact cuspVelocityFields_u_of_norm_lt_quarter hd t hy
  let L₀ : Euclid d →L[ℝ] ℝ := innerSL ℝ (cuspAxisVec hd)
  have hL₀ : HasFDerivAt (fun y : Euclid d ↦ ⟪y, cuspAxisVec hd⟫_ℝ) L₀ x := by
    have heq : (fun y : Euclid d ↦ ⟪y, cuspAxisVec hd⟫_ℝ) = L₀ :=
      funext fun y ↦ real_inner_comm (cuspAxisVec hd) y
    rw [heq]; exact L₀.hasFDerivAt
  have hfd_eq : fderiv ℝ ((cuspVelocityFields d hd).u t) x =
      (((switchPhi1 t * cuspDeriv1 ⟪x, cuspAxisVec hd⟫_ℝ) • L₀).smulRight (cuspAxisVec hd)) := by
    have hd_at :=
      ((((hasDerivAt_cuspProfile ⟪x, cuspAxisVec hd⟫_ℝ).comp_hasFDerivAt x hL₀).const_mul
        (switchPhi1 t)).add_const (switchPhi2 t)).smul_const (cuspAxisVec hd)
    simpa only [smul_eq_mul, smul_smul] using (hd_at.congr_of_eventuallyEq hev).fderiv
  rw [divergence_eq_sum_single, hfd_eq]
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp only [ContinuousLinearMap.smulRight_apply, smul_apply, L₀, innerSL_apply_apply,
      inner_smul_right, smul_eq_mul]
    have heq : (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : Euclid d) = cuspAxisVec hd := rfl
    rw [heq, inner_cuspAxisVec_self hd, mul_one, mul_one]
  · intro i _ hi
    have horth : ⟪cuspAxisVec hd, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 := by
      have hb0 : b ⟨0, hd⟩ = cuspAxisVec hd := EuclideanSpace.basisFun_apply (Fin d) ℝ ⟨0, hd⟩
      have hbi : b i = EuclideanSpace.single i (1 : ℝ) := EuclideanSpace.basisFun_apply (Fin d) ℝ i
      rw [← hb0, ← hbi]
      exact b.orthonormal.2 hi.symm
    simp [ContinuousLinearMap.smulRight_apply, L₀, horth]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `TransferAssumptions d` witness on `closedUnitBall d` with `C²` cusp velocity field. -/
@[expose] def cuspTransferAssumptions (d : ℕ) (hd : 0 < d) : TransferAssumptions d :=
  ⟨closedUnitBall d, cuspReferenceCoupling d hd, cuspVelocityFields d hd⟩

/-- Unfolding identity for `cuspTransferAssumptions`. -/
theorem cuspTransferAssumptions_def (d : ℕ) (hd : 0 < d) :
    cuspTransferAssumptions d hd =
      ⟨closedUnitBall d, cuspReferenceCoupling d hd, cuspVelocityFields d hd⟩ := by rfl

/-- State space of `cuspTransferAssumptions d hd`. -/
@[simp] theorem cuspTransferAssumptions_Omega (d : ℕ) (hd : 0 < d) :
    (cuspTransferAssumptions d hd).Ω = closedUnitBall d := by rfl

/-- Velocity fields of `cuspTransferAssumptions d hd`. -/
@[simp] theorem cuspTransferAssumptions_vel (d : ℕ) (hd : 0 < d) :
    (cuspTransferAssumptions d hd).vel = cuspVelocityFields d hd := by rfl

/-- Reference coupling of `cuspTransferAssumptions d hd`. -/
@[simp] theorem cuspTransferAssumptions_ref (d : ℕ) (hd : 0 < d) :
    (cuspTransferAssumptions d hd).ref = cuspReferenceCoupling d hd := by rfl

/-- Constant initial source density of `cuspTransferAssumptions d hd`. -/
@[simp] theorem cuspReferenceCoupling_mu0 (d : ℕ) (hd : 0 < d) (x : Euclid d) :
    (cuspReferenceCoupling d hd).μ0Density x = ((closedUnitBall d).vol.real Set.univ)⁻¹ := by rfl

/-- Vanishing target forcing `forcingEta` under `cuspTransferAssumptions d hd`. -/
theorem forcingEta_cusp_eq_zero {d : ℕ} (hd : 0 < d) (t : ℝ) :
    forcingEta (cuspTransferAssumptions d hd) t = fun _ ↦ 0 := by
  ext y
  rw [forcingEta_def, cuspTransferAssumptions_vel]
  have hdiv0 : divergence (fun _ : Euclid d ↦ (0 : Euclid d)) y = 0 := by
    rw [divergence_eq_sum_single]; simp
  have hv0 : (cuspVelocityFields d hd).v t = fun _ ↦ 0 := by
    funext z; exact cuspVelocityFields_v_apply hd t z
  rw [hv0, hdiv0, neg_zero, inner_zero_left, sub_zero]

/-- Product positive coupling `π_t(x, y) = μ_t(x) ν_t(y)` along `cuspTransferAssumptions d hd`. -/
def cuspPositiveCoupling {d : ℕ} (hd : 0 < d) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PositiveCouplingOn (closedUnitBall d) where
  «π» := fun z ↦ μDensity (cuspTransferAssumptions d hd) t z.1 *
    νDensity (cuspTransferAssumptions d hd) t z.2
  μ := μDensity (cuspTransferAssumptions d hd) t
  ν := νDensity (cuspTransferAssumptions d hd) t
  π_cont := ((contDiff_one_μDensity (cuspTransferAssumptions d hd) ht).continuous.comp
    continuous_fst).mul ((contDiff_one_νDensity (cuspTransferAssumptions d hd) ht).continuous.comp
    continuous_snd) |>.continuousOn
  μ_cont := (contDiff_one_μDensity (cuspTransferAssumptions d hd) ht).continuous.continuousOn
  ν_cont := (contDiff_one_νDensity (cuspTransferAssumptions d hd) ht).continuous.continuousOn
  π_pos := fun x _ y _ ↦ mul_pos (μDensity_pos _ t x) (νDensity_pos _ t y)
  μ_pos := fun x _ ↦ μDensity_pos _ t x
  ν_pos := fun y _ ↦ νDensity_pos _ t y
  marginal_fst := fun x _ ↦ by
    dsimp only
    rw [MeasureTheory.integral_const_mul, ← cuspTransferAssumptions_Omega d hd,
      νDensity_mass_one (cuspTransferAssumptions d hd) ht, mul_one]
  marginal_snd := fun y _ ↦ by
    dsimp only
    rw [MeasureTheory.integral_mul_const, ← cuspTransferAssumptions_Omega d hd,
      μDensity_mass_one (cuspTransferAssumptions d hd) ht, one_mul]
  μ_mass_one := by
    rw [← cuspTransferAssumptions_Omega d hd]
    exact μDensity_mass_one (cuspTransferAssumptions d hd) ht

/-- Joint density of `cuspPositiveCoupling`. -/
@[simp] theorem cuspPositiveCoupling_pi {d : ℕ} (hd : 0 < d) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (z : Euclid d × Euclid d) :
    (cuspPositiveCoupling hd t ht).«π» z =
      μDensity (cuspTransferAssumptions d hd) t z.1 *
        νDensity (cuspTransferAssumptions d hd) t z.2 := by rfl

/-- First marginal density of `cuspPositiveCoupling`. -/
@[simp] theorem cuspPositiveCoupling_μ {d : ℕ} (hd : 0 < d) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : Euclid d) :
    (cuspPositiveCoupling hd t ht).μ x = μDensity (cuspTransferAssumptions d hd) t x := by rfl

/-- Second marginal density of `cuspPositiveCoupling`. -/
@[simp] theorem cuspPositiveCoupling_ν {d : ℕ} (hd : 0 < d) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (y : Euclid d) :
    (cuspPositiveCoupling hd t ht).ν y = νDensity (cuspTransferAssumptions d hd) t y := by rfl

end Papers.arxiv_2605_11944
