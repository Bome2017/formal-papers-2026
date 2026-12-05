module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lukas Ecker and Thomas Voglhuber-Brunnmaier, "Adaptive
Average Current-Mode Control of a Buck Converter Supplying Plasma Arc Loads",
arXiv:2610.07930v1 (v1), https://arxiv.org/abs/2610.07930v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2610_07930/README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_07930.Defs

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Optimization.Control.Passivity.LocalLaSalle
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lyapunov Stability and Convergence of the Adaptive Current Loop

Stability, global forward well-posedness, asymptotic tracking convergence, and parameter
convergence for the unsaturated closed-loop adaptive current-mode error system
(`arXiv:2610.07930v1`, Section 3.2).

## Main declarations

* `Dynamics.BuckArc.lyapunovCandidate_nonneg`,
  `Dynamics.BuckArc.lyapunovCandidate_pos_of_ne_zero`,
  `Dynamics.BuckArc.hasDerivWithinAt_lyapunovCandidate`: positivity and negative
  semidefinite orbital derivative of the quadratic Lyapunov candidate `V(e)`.
* `Dynamics.BuckArc.errorSystem_lyapunov_antitone`,
  `Dynamics.BuckArc.errorSystem_error_bounds`,
  `Dynamics.BuckArc.errorSystem_isBounded`,
  `Dynamics.BuckArc.errorSystem_trackingError_sq_integrableOn`,
  `Dynamics.BuckArc.errorSystem_lyapunov_convergence`: monotonicity of `V`, uniform error
  bounds, square-integrability of `e_I`, and Barbalat asymptotic current tracking
  `e_I(t) → 0`.
* `Dynamics.BuckArc.existsUnique_closedLoopErrorSolOn`: global forward existence and
  uniqueness on `[0, ∞)` for any initial error vector under bounded continuous reference
  signals `(I_{L,\mathrm{ref}}, \dot{I}_{L,\mathrm{ref}})`.
* `Dynamics.BuckArc.errorSystem_constantRef_convergence`: LaSalle convergence to
  `Dynamics.BuckArc.zeroErrorSubspace` (`e_I(t) → 0`, `e_{R_L}(t) → 0`, constant `e_L`,
  and `e_I ∈ L²([0, ∞))`) for constant nonzero references.

## Source correspondence

* Staged source `cas-dc-sample.tex` (`arXiv:2610.07930v1`,
  Section 3.2 `\label{subsec:stability}`):
  - `\label{eq:V_candidate}`, `\label{eq:Vdot_negative}`:
    `lyapunovCandidate_nonneg`, `lyapunovCandidate_pos_of_ne_zero`,
    `hasDerivWithinAt_lyapunovCandidate`.
  - `\label{eq:tracking_convergence}`,
    `\label{eq:Vddot}`:
    `errorSystem_lyapunov_antitone`, `errorSystem_error_bounds`,
    `errorSystem_isBounded`, `errorSystem_trackingError_sq_integrableOn`,
    `errorSystem_lyapunov_convergence`, `existsUnique_closedLoopErrorSolOn`.
  - `\label{cor:RL_convergence}`:
    `errorSystem_constantRef_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Dynamics.BuckArc

/-! ### Lyapunov Candidate and Orbital Derivative -/

/-- Nonnegativity of the quadratic Lyapunov candidate `V(e)` for positive inductance and
adaptation gains. -/
theorem lyapunovCandidate_nonneg {p : BuckConverterParams} {k : AdaptiveCurrentGains}
    (hl : 0 < p.l) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (e : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ lyapunovCandidate p k e := by
  rw [lyapunovCandidate_def]
  positivity

/-- Positive definiteness of the quadratic Lyapunov candidate `V(e)` for nonzero error vectors
under positive inductance and adaptation gains. -/
theorem lyapunovCandidate_pos_of_ne_zero {p : BuckConverterParams} {k : AdaptiveCurrentGains}
    (hl : 0 < p.l) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    {e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0) :
    0 < lyapunovCandidate p k e := by
  have hne : ∃ i : Fin 3, e i ≠ 0 := by
    by_contra! hall
    exact he (by ext i; exact hall i)
  obtain ⟨i, hi⟩ := hne
  rw [lyapunovCandidate_def]
  have h0 : 0 ≤ (1 / 2 : ℝ) * p.l * (e 0) ^ 2 := by positivity
  have h1 : 0 ≤ (1 / (2 * k.gammaR)) * (e 1) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / (2 * k.gammaL)) * (e 2) ^ 2 := by positivity
  fin_cases i
  · have hp : 0 < (1 / 2 : ℝ) * p.l * (e 0) ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hi)
    linarith
  · have hp : 0 < (1 / (2 * k.gammaR)) * (e 1) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero hi)
    linarith
  · have hp : 0 < (1 / (2 * k.gammaL)) * (e 2) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero hi)
    linarith

private noncomputable def coordCLM {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ i

private lemma hasDerivWithinAt_lyapunovCandidate_at {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ}
    {e : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (hl : 0 < p.l) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (he : HasDerivWithinAt e (errorVectorField p k iref irefDot t (e t)) s t) :
    HasDerivWithinAt (fun r ↦ lyapunovCandidate p k (e r)) (-k.ke * (e t 0) ^ 2) s t := by
  have hcomp (i : Fin 3) :
      HasDerivWithinAt (fun r ↦ e r i) (errorVectorField p k iref irefDot t (e t) i) s t :=
    (coordCLM i).hasFDerivAt.comp_hasDerivWithinAt t he
  have hsq (i : Fin 3) :
      HasDerivWithinAt (fun r ↦ (e r i) ^ 2)
        (2 * e t i * errorVectorField p k iref irefDot t (e t) i) s t :=
    (((hcomp i).mul (hcomp i)).congr (fun r _ ↦ sq (e r i)) (sq (e t i))).congr_deriv
      (by ring)
  have h0 := (hsq 0).const_mul ((1 / 2 : ℝ) * p.l)
  have h1 := (hsq 1).const_mul (1 / (2 * k.gammaR))
  have h2 := (hsq 2).const_mul (1 / (2 * k.gammaL))
  have hsum := ((h0.add h1).add h2).congr
    (fun r _ ↦ (lyapunovCandidate_def p k (e r)).symm)
    (lyapunovCandidate_def p k (e t)).symm
  refine hsum.congr_deriv ?_
  rw [errorVectorField_apply_zero, errorVectorField_apply_one, errorVectorField_apply_two]
  field_simp [hl.ne', hgammaR.ne', hgammaL.ne']
  ring

/-- Orbital derivative of the quadratic Lyapunov candidate along any closed-loop error
trajectory: `\dot{V}(e(t)) = -K_e e_I(t)^2`. -/
theorem hasDerivWithinAt_lyapunovCandidate {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ}
    {e : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (hl : 0 < p.l) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (he : IsClosedLoopErrorSolOn p k iref irefDot e s) (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ lyapunovCandidate p k (e r)) (-k.ke * (e t 0) ^ 2) s t :=
  hasDerivWithinAt_lyapunovCandidate_at hl hgammaR hgammaL
    ((isClosedLoopErrorSolOn_iff p k iref irefDot e s).mp he t ht)

/-! ### Boundedness, Square-Integrability, and Barbalat Convergence -/

/-- Non-increasing property of the Lyapunov candidate along closed-loop error trajectories on
`[0, ∞)`. -/
theorem errorSystem_lyapunov_antitone {p : BuckConverterParams} {k : AdaptiveCurrentGains}
    {iref irefDot : ℝ → ℝ} {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (he : IsClosedLoopErrorSolOn p k iref irefDot e (Ici 0)) :
    AntitoneOn (fun t ↦ lyapunovCandidate p k (e t)) (Ici 0) := by
  have hVd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ lyapunovCandidate p k (e r)) (-k.ke * (e t 0) ^ 2) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_lyapunovCandidate hl hgammaR hgammaL he ht
  refine PaperLib.Dynamics.antitoneOn_Ici_of_hasDerivWithinAt_nonpos
    (fun t ht ↦ (hVd t ht).continuousWithinAt)
    (fun t ht ↦ (hVd t ht).mono (Ici_subset_Ici.mpr ht))
    (fun t _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hke.le) (sq_nonneg _))

private lemma lyapunovCandidate_coord_sq_le {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} (hl : 0 < p.l) (hgammaR : 0 < k.gammaR)
    (hgammaL : 0 < k.gammaL) (e : EuclideanSpace ℝ (Fin 3)) :
    (e 0) ^ 2 ≤ 2 * lyapunovCandidate p k e / p.l ∧
    (e 1) ^ 2 ≤ 2 * k.gammaR * lyapunovCandidate p k e ∧
    (e 2) ^ 2 ≤ 2 * k.gammaL * lyapunovCandidate p k e := by
  rw [lyapunovCandidate_def]
  have h0 : 0 ≤ (1 / 2 : ℝ) * p.l * (e 0) ^ 2 := by positivity
  have h1 : 0 ≤ (1 / (2 * k.gammaR)) * (e 1) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / (2 * k.gammaL)) * (e 2) ^ 2 := by positivity
  refine ⟨(le_div_iff₀ hl).mpr (by nlinarith), ?_, ?_⟩
  · calc (e 1) ^ 2 = (2 * k.gammaR) * ((1 / (2 * k.gammaR)) * (e 1) ^ 2) := by
          field_simp [hgammaR.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · calc (e 2) ^ 2 = (2 * k.gammaL) * ((1 / (2 * k.gammaL)) * (e 2) ^ 2) := by
          field_simp [hgammaL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma lyapunovCandidate_abs_bounds_of_le {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} (hl : 0 < p.l) (hgammaR : 0 < k.gammaR)
    (hgammaL : 0 < k.gammaL) {e : EuclideanSpace ℝ (Fin 3)} {V₀ : ℝ}
    (hle : lyapunovCandidate p k e ≤ V₀) :
    |e 0| ≤ Real.sqrt (2 * V₀ / p.l) ∧
    |e 1| ≤ Real.sqrt (2 * k.gammaR * V₀) ∧
    |e 2| ≤ Real.sqrt (2 * k.gammaL * V₀) := by
  obtain ⟨h0, h1, h2⟩ := lyapunovCandidate_coord_sq_le hl hgammaR hgammaL e
  have h0' : (e 0) ^ 2 ≤ 2 * V₀ / p.l :=
    h0.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hl.le)
  have h1' : (e 1) ^ 2 ≤ 2 * k.gammaR * V₀ :=
    h1.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have h2' : (e 2) ^ 2 ≤ 2 * k.gammaL * V₀ :=
    h2.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Real.sqrt_sq_eq_abs] <;> exact Real.sqrt_le_sqrt (by assumption)

/-- Uniform coordinate bounds on `[0, ∞)` for the current tracking error and parameter
estimation errors in terms of the initial Lyapunov value `V(e(0))`. -/
theorem errorSystem_error_bounds {p : BuckConverterParams} {k : AdaptiveCurrentGains}
    {iref irefDot : ℝ → ℝ} {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (he : IsClosedLoopErrorSolOn p k iref irefDot e (Ici 0)) :
    ∀ t ≥ 0,
      |e t 0| ≤ Real.sqrt (2 * lyapunovCandidate p k (e 0) / p.l) ∧
      |e t 1| ≤ Real.sqrt (2 * k.gammaR * lyapunovCandidate p k (e 0)) ∧
      |e t 2| ≤ Real.sqrt (2 * k.gammaL * lyapunovCandidate p k (e 0)) := by
  have hanti := errorSystem_lyapunov_antitone hl hke hgammaR hgammaL he
  intro t ht
  exact lyapunovCandidate_abs_bounds_of_le hl hgammaR hgammaL
    (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)

/-- Boundedness of the forward closed-loop error trajectory image `e '' [0, ∞)`. -/
theorem errorSystem_isBounded {p : BuckConverterParams} {k : AdaptiveCurrentGains}
    {iref irefDot : ℝ → ℝ} {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (he : IsClosedLoopErrorSolOn p k iref irefDot e (Ici 0)) :
    Bornology.IsBounded (e '' Ici 0) := by
  have hbd := errorSystem_error_bounds hl hke hgammaR hgammaL he
  set M₀ := Real.sqrt (2 * lyapunovCandidate p k (e 0) / p.l)
  set M₁ := Real.sqrt (2 * k.gammaR * lyapunovCandidate p k (e 0))
  set M₂ := Real.sqrt (2 * k.gammaL * lyapunovCandidate p k (e 0))
  refine isBounded_iff_forall_norm_le.mpr ⟨M₀ + M₁ + M₂, ?_⟩
  rintro x ⟨t, ht, rfl⟩
  obtain ⟨h0, h1, h2⟩ := hbd t ht
  have hsq : ‖e t‖ ^ 2 ≤ (|e t 0| + |e t 1| + |e t 2|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [abs_nonneg (e t 0), abs_nonneg (e t 1), abs_nonneg (e t 2),
      sq_abs (e t 0), sq_abs (e t 1), sq_abs (e t 2)]
  have hle : ‖e t‖ ≤ |e t 0| + |e t 1| + |e t 2| :=
    le_of_sq_le_sq hsq (by positivity)
  linarith

/-- Square-integrability of the current tracking error on `[0, ∞)` with explicit `L²` energy
bound `∫_{0}^{\infty} e_I(t)^2 dt ≤ V(e(0)) / K_e`. -/
theorem errorSystem_trackingError_sq_integrableOn {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ} {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (he : IsClosedLoopErrorSolOn p k iref irefDot e (Ici 0)) :
    IntegrableOn (fun t ↦ (e t 0) ^ 2) (Ici 0) volume ∧
      ∫ t in Ici (0 : ℝ), (e t 0) ^ 2 ≤ lyapunovCandidate p k (e 0) / k.ke := by
  let V : ℝ → ℝ := fun t ↦ lyapunovCandidate p k (e t)
  let f : ℝ → ℝ := fun t ↦ (e t 0) ^ 2
  have he_cont : ContinuousOn e (Ici 0) := fun t ht ↦
    ((isClosedLoopErrorSolOn_iff p k iref irefDot e (Ici 0)).mp he t ht).continuousWithinAt
  have hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (-k.ke * f t) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_lyapunovCandidate hl hgammaR hgammaL he ht
  have hV_cont : ContinuousOn V (Ici 0) := fun t ht ↦ (hVd t ht).continuousWithinAt
  have hf_cont : ContinuousOn f (Ici 0) :=
    ((PiLp.continuous_apply 2 _ 0).pow 2).comp_continuousOn he_cont
  have hbound : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, f t ≤ V 0 / k.ke := fun T hT ↦ by
    have hint_k : IntervalIntegrable (fun t ↦ -k.ke * f t) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT]
      exact continuousOn_const.mul (hf_cont.mono Icc_subset_Ici_self)
    have hftc : ∫ t in (0 : ℝ)..T, (-k.ke * f t) = V T - V 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
        (hV_cont.mono Icc_subset_Ici_self)
        (fun x hx ↦ (hVd x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
        hint_k
    have hpull : ∫ t in (0 : ℝ)..T, (-k.ke * f t) = -k.ke * ∫ t in (0 : ℝ)..T, f t :=
      intervalIntegral.integral_const_mul (-k.ke) f
    have hVT : 0 ≤ V T := lyapunovCandidate_nonneg hl hgammaR hgammaL (e T)
    have hmul : k.ke * ∫ t in (0 : ℝ)..T, f t ≤ V 0 := by linarith
    exact (le_div_iff₀' hke).mpr hmul
  have hint_Ioc : ∀ T : ℝ, IntegrableOn f (Ioc 0 T) volume := fun T ↦ by
    rcases le_or_gt 0 T with hT | hT
    · exact (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (not_lt.mpr hT.le)]; exact integrableOn_empty
  have hint_Ioi : IntegrableOn f (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (V 0 / k.ke) 0 hint_Ioc tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have heq : ∫ t in (0 : ℝ)..T, ‖f t‖ = ∫ t in (0 : ℝ)..T, f t :=
      intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (sq_nonneg _)
    rw [heq]
    exact hbound T hT
  have hint_Ici : IntegrableOn f (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hint_Ioi
  refine ⟨hint_Ici, ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id)
    (eventually_atTop.mpr ⟨0, hbound⟩)

private lemma exists_tendsto_of_antitoneOn_Ici {g : ℝ → ℝ}
    (hanti : AntitoneOn g (Ici 0)) (hbdd : BddBelow (g '' Ici 0)) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  refine ⟨sInf (g '' Ici 0), Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hne : (g '' Ici (0 : ℝ)).Nonempty := Set.Nonempty.image g ⟨0, mem_Ici.mpr le_rfl⟩
  obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  refine ⟨max T 0, fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd ⟨s, hs0, rfl⟩))]
  linarith [hanti hT0 hs0 ((le_max_left T 0).trans hs)]

private lemma errorVectorField_coord0_abs_le {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ}
    {mRef mDot M₀ M₁ M₂ t : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hmRef : |iref t| ≤ mRef) (hmDot : |irefDot t| ≤ mDot)
    (h0 : |v 0| ≤ M₀) (h1 : |v 1| ≤ M₁) (h2 : |v 2| ≤ M₂) :
    |errorVectorField p k iref irefDot t v 0| ≤
      (k.ke / p.l) * M₀ + ((mRef + M₀) / p.l) * M₁ + (mDot / p.l) * M₂ := by
  rw [errorVectorField_apply_zero]
  have htri : |-(k.ke / p.l) * v 0 + ((iref t - v 0) / p.l) * v 1 + (irefDot t / p.l) * v 2| ≤
      |-(k.ke / p.l) * v 0| + |((iref t - v 0) / p.l) * v 1| + |(irefDot t / p.l) * v 2| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have ht0 : |-(k.ke / p.l) * v 0| ≤ (k.ke / p.l) * M₀ := by
    rw [abs_mul, abs_neg, abs_of_pos (div_pos hke hl)]
    exact mul_le_mul_of_nonneg_left h0 (div_pos hke hl).le
  have ht1 : |((iref t - v 0) / p.l) * v 1| ≤ ((mRef + M₀) / p.l) * M₁ := by
    rw [abs_mul, abs_div, abs_of_pos hl]
    exact mul_le_mul (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hmRef h0))
      hl.le) h1 (abs_nonneg _)
      (div_nonneg (add_nonneg ((abs_nonneg _).trans hmRef) ((abs_nonneg _).trans h0)) hl.le)
  have ht2 : |(irefDot t / p.l) * v 2| ≤ (mDot / p.l) * M₂ := by
    rw [abs_mul, abs_div, abs_of_pos hl]
    exact mul_le_mul (div_le_div_of_nonneg_right hmDot hl.le) h2 (abs_nonneg _)
      (div_nonneg ((abs_nonneg _).trans hmDot) hl.le)
  exact htri.trans (add_le_add (add_le_add ht0 ht1) ht2)

/-- Uniform error boundedness, square-integrability of `e_I`, and asymptotic current tracking
convergence `e_I(t) → 0` for closed-loop error solutions under bounded reference signals. -/
theorem errorSystem_lyapunov_convergence {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ} {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    {mRef mDot : ℝ}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (hiref_bd : ∀ t ≥ 0, |iref t| ≤ mRef)
    (hirefDot_bd : ∀ t ≥ 0, |irefDot t| ≤ mDot)
    (he : IsClosedLoopErrorSolOn p k iref irefDot e (Ici 0)) :
    (∀ t ≥ 0,
      |e t 0| ≤ Real.sqrt (2 * lyapunovCandidate p k (e 0) / p.l) ∧
      |e t 1| ≤ Real.sqrt (2 * k.gammaR * lyapunovCandidate p k (e 0)) ∧
      |e t 2| ≤ Real.sqrt (2 * k.gammaL * lyapunovCandidate p k (e 0))) ∧
    IntegrableOn (fun t ↦ (e t 0) ^ 2) (Ici 0) volume ∧
    ∫ t in Ici (0 : ℝ), (e t 0) ^ 2 ≤ lyapunovCandidate p k (e 0) / k.ke ∧
    Tendsto (fun t ↦ e t 0) atTop (𝓝 0) := by
  have hbd := errorSystem_error_bounds hl hke hgammaR hgammaL he
  obtain ⟨hint, hint_le⟩ := errorSystem_trackingError_sq_integrableOn hl hke hgammaR hgammaL he
  refine ⟨hbd, hint, hint_le, ?_⟩
  let g : ℝ → ℝ := fun t ↦ lyapunovCandidate p k (e t)
  let g' : ℝ → ℝ := fun t ↦ -k.ke * (e t 0) ^ 2
  have hanti : AntitoneOn g (Ici 0) := errorSystem_lyapunov_antitone hl hke hgammaR hgammaL he
  have hbdd : BddBelow (g '' Ici 0) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; exact lyapunovCandidate_nonneg hl hgammaR hgammaL (e t)⟩
  obtain ⟨L, hg_lim⟩ := exists_tendsto_of_antitoneOn_Ici hanti hbdd
  have hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt g (g' t) (Ici t) t := fun t ht ↦
    (hasDerivWithinAt_lyapunovCandidate hl hgammaR hgammaL he ht).mono (Ici_subset_Ici.mpr ht)
  have hg_cont : ContinuousOn g (Ici 0) := fun t ht ↦
    (hasDerivWithinAt_lyapunovCandidate hl hgammaR hgammaL he ht).continuousWithinAt
  set M₀ := Real.sqrt (2 * lyapunovCandidate p k (e 0) / p.l)
  set M₁ := Real.sqrt (2 * k.gammaR * lyapunovCandidate p k (e 0))
  set M₂ := Real.sqrt (2 * k.gammaL * lyapunovCandidate p k (e 0))
  set D₀ := (k.ke / p.l) * M₀ + ((mRef + M₀) / p.l) * M₁ + (mDot / p.l) * M₂
  set C := 2 * k.ke * M₀ * D₀
  have hC_nn : 0 ≤ C := by
    have hmRef_nn : 0 ≤ mRef := (abs_nonneg (iref 0)).trans (hiref_bd 0 le_rfl)
    have hmDot_nn : 0 ≤ mDot := (abs_nonneg (irefDot 0)).trans (hirefDot_bd 0 le_rfl)
    positivity
  have hg'_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt g' (-2 * k.ke * e t 0 * errorVectorField p k iref irefDot t (e t) 0)
        (Ici 0) t := fun t ht ↦ by
    have he0 : HasDerivWithinAt (fun r ↦ e r 0)
        (errorVectorField p k iref irefDot t (e t) 0) (Ici 0) t :=
      (coordCLM 0).hasFDerivAt.comp_hasDerivWithinAt t
        ((isClosedLoopErrorSolOn_iff p k iref irefDot e (Ici 0)).mp he t ht)
    exact (((he0.mul he0).congr (fun r _ ↦ sq (e r 0))
      (sq (e t 0))).const_mul (-k.ke)).congr_deriv (by ring)
  have hg''_bd : ∀ t ∈ Ici (0 : ℝ),
      ‖-2 * k.ke * e t 0 * errorVectorField p k iref irefDot t (e t) 0‖ ≤ C := fun t ht ↦ by
    obtain ⟨h0, h1, h2⟩ := hbd t ht
    have hvf := errorVectorField_coord0_abs_le hl hke (hiref_bd t ht) (hirefDot_bd t ht) h0 h1 h2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hke]
    calc 2 * k.ke * |e t 0| * |errorVectorField p k iref irefDot t (e t) 0|
      _ ≤ 2 * k.ke * M₀ * D₀ := by gcongr
  have hg'_lip : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |g' t - g' s| ≤ C * |t - s| :=
    fun s hs t ht ↦ by
      simpa only [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hg'_deriv hg''_bd hs ht
  have hg'_uc : UniformContinuousOn g' (Ici 0) := Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ by
    refine ⟨ε / (C + 1), div_pos hε (by positivity), fun x hx y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |g' x - g' y| ≤ C * |x - y| := hg'_lip y hy x hx
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hxy.le hC_nn
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < C + 1)]; nlinarith
  have hg'_lim : Tendsto g' atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hg_cont hg_lim hg_deriv hg'_uc
  have hsq_lim : Tendsto (fun t ↦ (e t 0) ^ 2) atTop (𝓝 0) := by
    simpa [g', hke.ne'] using hg'_lim.const_mul (-k.ke)⁻¹
  have habs_lim : Tendsto (fun t ↦ |e t 0|) atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    rw [Real.sqrt_zero] at hs
    exact hs.congr fun t ↦ Real.sqrt_sq_eq_abs (e t 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs_lim

/-! ### Global Forward Existence and Uniqueness -/

private def clampCoord (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma abs_clampCoord_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampCoord R x| ≤ R := by
  dsimp [clampCoord]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampCoord_eq_self {R x : ℝ} (hx : |x| ≤ R) : clampCoord R x = x := by
  dsimp [clampCoord]
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  rw [min_eq_right hx2, max_eq_right hx1]

private lemma abs_clampCoord_sub_le (R x y : ℝ) :
    |clampCoord R x - clampCoord R y| ≤ |x - y| := by
  dsimp [clampCoord]
  have hle (a b : ℝ) : max (-R) (min R a) ≤ max (-R) (min R b) + |a - b| := by
    refine max_le (by linarith [le_max_left (-R) (min R b), abs_nonneg (a - b)]) ?_
    have h1 : min R a ≤ min R b + |a - b| := by
      rw [← sub_le_iff_le_add]
      refine le_min (by linarith [min_le_left R a, abs_nonneg (a - b)]) ?_
      linarith [min_le_right R a, le_abs_self (a - b)]
    linarith [le_max_right (-R) (min R b)]
  rw [abs_le]
  exact ⟨by linarith [hle y x, abs_sub_comm x y], by linarith [hle x y]⟩

private lemma continuous_clampCoord (R : ℝ) : Continuous (clampCoord R) :=
  continuous_const.max (continuous_const.min continuous_id)

private noncomputable def clampError (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![clampCoord R (v 0), clampCoord R (v 1), clampCoord R (v 2)]

private lemma clampError_apply (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    clampError R v i = clampCoord R (v i) := by
  fin_cases i <;> rfl

private lemma clampError_abs_le {R : ℝ} (hR : 0 ≤ R) (v : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : |clampError R v i| ≤ R := by
  rw [clampError_apply]
  exact abs_clampCoord_le hR (v i)

private lemma clampError_eq_self {R : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i : Fin 3, |v i| ≤ R) : clampError R v = v := by
  ext i
  rw [clampError_apply]
  exact clampCoord_eq_self (hv i)

private lemma norm_clampError_sub_le (R : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖clampError R u - clampError R v‖ ≤ ‖u - v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, clampError_apply, clampError_apply,
    ← sq_abs (clampCoord R (u i) - clampCoord R (v i)), ← sq_abs (u i - v i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampCoord_sub_le R (u i) (v i)) 2

private lemma continuous_clampError (R : ℝ) : Continuous (clampError R) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> exact (continuous_clampCoord R).comp (PiLp.continuous_apply 2 _ _)

private lemma errorVectorField_sub_norm_le {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ} {mRef mDot R t : ℝ}
    (hl : 0 < p.l) (hmRef : |iref t| ≤ mRef) (hmDot : |irefDot t| ≤ mDot)
    {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ i : Fin 3, |u i| ≤ R) (hv : ∀ i : Fin 3, |v i| ≤ R) :
    ‖errorVectorField p k iref irefDot t u - errorVectorField p k iref irefDot t v‖ ≤
      ((|k.ke| / p.l + (mRef + 2 * R) / p.l + mDot / p.l) +
        |k.gammaR| * (mRef + 2 * R) + |k.gammaL| * mDot) * ‖u - v‖ := by
  have hR : 0 ≤ R := (abs_nonneg (u 0)).trans (hu 0)
  have hmRef_nn : 0 ≤ mRef := (abs_nonneg (iref t)).trans hmRef
  have hmDot_nn : 0 ≤ mDot := (abs_nonneg (irefDot t)).trans hmDot
  set d := errorVectorField p k iref irefDot t u - errorVectorField p k iref irefDot t v
  have hcoord (i : Fin 3) : |u i - v i| ≤ ‖u - v‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) i
  have hd0 : |d 0| ≤ (|k.ke| / p.l + (mRef + 2 * R) / p.l + mDot / p.l) * ‖u - v‖ := by
    have heq : d 0 = -(k.ke / p.l) * (u 0 - v 0) +
        ((iref t - u 0) * (u 1 - v 1) - (u 0 - v 0) * v 1) / p.l +
        (irefDot t / p.l) * (u 2 - v 2) := by
      simp only [d, PiLp.sub_apply, errorVectorField_apply_zero]; field_simp [hl.ne']; ring
    have htri : |d 0| ≤ |-(k.ke / p.l) * (u 0 - v 0)| +
        |((iref t - u 0) * (u 1 - v 1) - (u 0 - v 0) * v 1) / p.l| +
        |(irefDot t / p.l) * (u 2 - v 2)| :=
      heq ▸ (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have ht0 : |-(k.ke / p.l) * (u 0 - v 0)| ≤ (|k.ke| / p.l) * ‖u - v‖ := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos hl]
      exact mul_le_mul_of_nonneg_left (hcoord 0) (div_nonneg (abs_nonneg _) hl.le)
    have ht1 : |((iref t - u 0) * (u 1 - v 1) - (u 0 - v 0) * v 1) / p.l| ≤
        ((mRef + 2 * R) / p.l) * ‖u - v‖ := by
      rw [abs_div, abs_of_pos hl, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hl.le
      have hnum : |(iref t - u 0) * (u 1 - v 1) - (u 0 - v 0) * v 1| ≤
          (|iref t| + |u 0|) * |u 1 - v 1| + |u 0 - v 0| * |v 1| := by
        refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_mul]))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
      calc _ ≤ (mRef + R) * ‖u - v‖ + ‖u - v‖ * R :=
            hnum.trans (add_le_add (mul_le_mul (add_le_add hmRef (hu 0)) (hcoord 1)
              (abs_nonneg _) (by positivity))
              (mul_le_mul (hcoord 0) (hv 1) (abs_nonneg _) (norm_nonneg _)))
        _ = (mRef + 2 * R) * ‖u - v‖ := by ring
    have ht2 : |(irefDot t / p.l) * (u 2 - v 2)| ≤ (mDot / p.l) * ‖u - v‖ := by
      rw [abs_mul, abs_div, abs_of_pos hl]
      exact mul_le_mul (div_le_div_of_nonneg_right hmDot hl.le) (hcoord 2)
        (abs_nonneg _) (div_nonneg hmDot_nn hl.le)
    calc |d 0| ≤ _ := htri
      _ ≤ (|k.ke| / p.l) * ‖u - v‖ + ((mRef + 2 * R) / p.l) * ‖u - v‖ +
            (mDot / p.l) * ‖u - v‖ := add_le_add (add_le_add ht0 ht1) ht2
      _ = _ := by ring
  have hd1 : |d 1| ≤ (|k.gammaR| * (mRef + 2 * R)) * ‖u - v‖ := by
    have heq : d 1 = -k.gammaR * (iref t - (u 0 + v 0)) * (u 0 - v 0) := by
      simp only [d, PiLp.sub_apply, errorVectorField_apply_one]; ring
    rw [heq, abs_mul, abs_mul, abs_neg]
    have hmid : |iref t - (u 0 + v 0)| ≤ mRef + 2 * R :=
      (abs_sub _ _).trans (add_le_add hmRef (by linarith [abs_add_le (u 0) (v 0), hu 0, hv 0]))
    have hc0 := hcoord 0
    calc |k.gammaR| * |iref t - (u 0 + v 0)| * |u 0 - v 0|
      _ ≤ |k.gammaR| * (mRef + 2 * R) * ‖u - v‖ := by gcongr
  have hd2 : |d 2| ≤ (|k.gammaL| * mDot) * ‖u - v‖ := by
    have heq : d 2 = -k.gammaL * irefDot t * (u 0 - v 0) := by
      simp only [d, PiLp.sub_apply, errorVectorField_apply_two]; ring
    rw [heq, abs_mul, abs_mul, abs_neg]
    have hc0 := hcoord 0
    calc |k.gammaL| * |irefDot t| * |u 0 - v 0|
      _ ≤ |k.gammaL| * mDot * ‖u - v‖ := by gcongr
  have hsq : ‖d‖ ^ 2 ≤ (|d 0| + |d 1| + |d 2|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [abs_nonneg (d 0), abs_nonneg (d 1), abs_nonneg (d 2),
      sq_abs (d 0), sq_abs (d 1), sq_abs (d 2)]
  have hnorm : ‖d‖ ≤ |d 0| + |d 1| + |d 2| := le_of_sq_le_sq hsq (by positivity)
  calc ‖d‖ ≤ |d 0| + |d 1| + |d 2| := hnorm
    _ ≤ (|k.ke| / p.l + (mRef + 2 * R) / p.l + mDot / p.l) * ‖u - v‖ +
          (|k.gammaR| * (mRef + 2 * R)) * ‖u - v‖ + (|k.gammaL| * mDot) * ‖u - v‖ := by gcongr
    _ = _ := by ring

private noncomputable def clampedErrorField (p : BuckConverterParams)
    (k : AdaptiveCurrentGains) (iref irefDot : ℝ → ℝ) (R t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  errorVectorField p k (fun s ↦ iref (max s 0)) (fun s ↦ irefDot (max s 0))
    t (clampError R v)

private lemma continuous_uncurry_clampedErrorField {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ}
    (hiref_cont : ContinuousOn iref (Ici 0))
    (hirefDot_cont : ContinuousOn irefDot (Ici 0)) (R : ℝ) :
    Continuous (Function.uncurry (clampedErrorField p k iref irefDot R)) := by
  let irefPos : ℝ → ℝ := fun t ↦ iref (max t 0)
  let irefDotPos : ℝ → ℝ := fun t ↦ irefDot (max t 0)
  have h1 : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ irefPos q.1 :=
    (hiref_cont.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ le_max_right t 0).comp continuous_fst
  have h2 : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ irefDotPos q.1 :=
    (hirefDot_cont.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ le_max_right t 0).comp continuous_fst
  have hc (i : Fin 3) : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ clampError R q.2 i :=
    (PiLp.continuous_apply 2 _ i).comp ((continuous_clampError R).comp continuous_snd)
  have hpi : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      ![-(k.ke / p.l) * (clampError R q.2 0) +
          ((irefPos q.1 - clampError R q.2 0) / p.l) * (clampError R q.2 1) +
          (irefDotPos q.1 / p.l) * (clampError R q.2 2),
        -k.gammaR * (irefPos q.1 - clampError R q.2 0) * (clampError R q.2 0),
        -k.gammaL * irefDotPos q.1 * (clampError R q.2 0)] := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact ((continuous_const.mul (hc 0)).add
        (((h1.sub (hc 0)).div_const p.l).mul (hc 1))).add ((h2.div_const p.l).mul (hc 2))
    · exact (continuous_const.mul (h1.sub (hc 0))).mul (hc 0)
    · exact (continuous_const.mul h2).mul (hc 0)
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi).congr fun q ↦ ?_
  ext i
  fin_cases i
  · exact (errorVectorField_apply_zero p k irefPos irefDotPos q.1 (clampError R q.2)).symm
  · exact (errorVectorField_apply_one p k irefPos irefDotPos q.1 (clampError R q.2)).symm
  · exact (errorVectorField_apply_two p k irefPos irefDotPos q.1 (clampError R q.2)).symm

private lemma clampedErrorField_sub_norm_le {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ} {mRef mDot R : ℝ}
    (hl : 0 < p.l) (hR : 0 ≤ R)
    (hiref_bd : ∀ t ≥ 0, |iref t| ≤ mRef) (hirefDot_bd : ∀ t ≥ 0, |irefDot t| ≤ mDot)
    (t : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖clampedErrorField p k iref irefDot R t u - clampedErrorField p k iref irefDot R t v‖ ≤
      ((|k.ke| / p.l + (mRef + 2 * R) / p.l + mDot / p.l) +
        |k.gammaR| * (mRef + 2 * R) + |k.gammaL| * mDot) * ‖u - v‖ := by
  have hmRef_nn : 0 ≤ mRef := (abs_nonneg (iref 0)).trans (hiref_bd 0 le_rfl)
  have hmDot_nn : 0 ≤ mDot := (abs_nonneg (irefDot 0)).trans (hirefDot_bd 0 le_rfl)
  have hsub := errorVectorField_sub_norm_le (p := p) (k := k)
    (iref := fun s ↦ iref (max s 0)) (irefDot := fun s ↦ irefDot (max s 0))
    (mRef := mRef) (mDot := mDot) (R := R) (t := t) hl
    (hiref_bd (max t 0) (le_max_right t 0))
    (hirefDot_bd (max t 0) (le_max_right t 0))
    (clampError_abs_le hR u) (clampError_abs_le hR v)
  exact hsub.trans (mul_le_mul_of_nonneg_left (norm_clampError_sub_le R u v) (by positivity))

private lemma clampedErrorField_eq_of_le {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ} {R s : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hs : 0 ≤ s) (hv : ∀ i : Fin 3, |v i| ≤ R) :
    clampedErrorField p k iref irefDot R s v = errorVectorField p k iref irefDot s v := by
  dsimp only [clampedErrorField]
  rw [clampError_eq_self hv, errorVectorField_def, errorVectorField_def]
  simp only [max_eq_left hs]

private lemma continuous_lyapunovCandidate (p : BuckConverterParams)
    (k : AdaptiveCurrentGains) : Continuous (lyapunovCandidate p k) :=
  (((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).pow 2)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).pow 2))).add
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 2).pow 2))).congr
    fun u ↦ (lyapunovCandidate_def p k u).symm

private noncomputable def escapeRadius (p : BuckConverterParams)
    (k : AdaptiveCurrentGains) (V₀ : ℝ) : ℝ :=
  max (Real.sqrt (2 * V₀ / p.l))
    (max (Real.sqrt (2 * k.gammaR * V₀)) (Real.sqrt (2 * k.gammaL * V₀))) + 1

private lemma escapeRadius_pos (p : BuckConverterParams)
    (k : AdaptiveCurrentGains) (V₀ : ℝ) : 0 < escapeRadius p k V₀ := by
  dsimp [escapeRadius]; positivity

private lemma abs_lt_escapeRadius_of_lyapunov_le {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} (hl : 0 < p.l) (hgammaR : 0 < k.gammaR)
    (hgammaL : 0 < k.gammaL) {v : EuclideanSpace ℝ (Fin 3)} {V₀ : ℝ}
    (hle : lyapunovCandidate p k v ≤ V₀) :
    ∀ i : Fin 3, |v i| < escapeRadius p k V₀ := by
  obtain ⟨h0, h1, h2⟩ := lyapunovCandidate_abs_bounds_of_le hl hgammaR hgammaL hle
  intro i
  fin_cases i
  · exact h0.trans_lt (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
  · exact h1.trans_lt
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (lt_add_one _))
  · exact h2.trans_lt
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (lt_add_one _))

private lemma clampedSol_abs_lt_escapeRadius {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    {e₀ : EuclideanSpace ℝ (Fin 3)} {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (he_init : e 0 = e₀)
    (he_deriv : ∀ t : ℝ, HasDerivAt e
      (clampedErrorField p k iref irefDot (escapeRadius p k (lyapunovCandidate p k e₀)) t (e t))
      t) :
    ∀ t ≥ 0, ∀ i : Fin 3, |e t i| < escapeRadius p k (lyapunovCandidate p k e₀) := by
  let V₀ := lyapunovCandidate p k e₀
  let R := escapeRadius p k V₀
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun t ↦ (he_deriv t).continuousAt
  have he₀_lt : ∀ i : Fin 3, |e₀ i| < R :=
    abs_lt_escapeRadius_of_lyapunov_le hl hgammaR hgammaL (le_refl V₀)
  intro t ht
  by_contra! hnot
  let S : Set ℝ := {s ∈ Icc 0 t | ∃ i : Fin 3, R ≤ |e s i|}
  have hS_closed : IsClosed S := by
    rw [show S = Icc 0 t ∩ ⋃ i : Fin 3, {s : ℝ | R ≤ |e s i|} by ext s; simp [S]]
    exact isClosed_Icc.inter (isClosed_iUnion_of_finite fun i ↦
      isClosed_le continuous_const ((PiLp.continuous_apply 2 _ i).comp he_cont).abs)
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let tstar := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hnot⟩ hS_bdd
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun heq0 ↦ by
    obtain ⟨i₀, hi₀⟩ := htstar_mem.2
    rw [← heq0, he_init] at hi₀
    exact not_lt_of_ge hi₀ (he₀_lt i₀)
  have hlt_Ico : ∀ s ∈ Ico 0 tstar, ∀ i : Fin 3, |e s i| < R := fun s hs i ↦ by
    by_contra! hge
    exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, i, hge⟩)
  have hle_tstar : ∀ i : Fin 3, |e tstar i| ≤ R := fun i ↦ by
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    exact le_of_tendsto
      ((((PiLp.continuous_apply 2 _ i).comp he_cont).abs).continuousAt.continuousWithinAt)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_Ico s hs i).le)
  have hle_Icc : ∀ s ∈ Icc 0 tstar, ∀ i : Fin 3, |e s i| ≤ R := fun s hs i ↦
    hs.2.lt_or_eq.elim (fun hlt ↦ (hlt_Ico s ⟨hs.1, hlt⟩ i).le) fun heq ↦ heq ▸ hle_tstar i
  have hVd : ∀ s ∈ Ico 0 tstar,
      HasDerivWithinAt (fun r ↦ lyapunovCandidate p k (e r)) (-k.ke * (e s 0) ^ 2)
        (Ici s) s := fun s hs ↦ by
    have hF_eq := clampedErrorField_eq_of_le (p := p) (k := k) (iref := iref)
      (irefDot := irefDot) hs.1 (hle_Icc s (Ico_subset_Icc_self hs))
    exact hasDerivWithinAt_lyapunovCandidate_at hl hgammaR hgammaL
      (hF_eq ▸ he_deriv s).hasDerivWithinAt
  have hV_cont : ContinuousOn (fun r ↦ lyapunovCandidate p k (e r)) (Icc 0 tstar) :=
    ((continuous_lyapunovCandidate p k).comp he_cont).continuousOn
  have hanti := PaperLib.Dynamics.antitoneOn_Icc_of_hasDerivWithinAt_nonpos hV_cont hVd
    (fun s _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hke.le) (sq_nonneg _))
  have hVtstar_le : lyapunovCandidate p k (e tstar) ≤ V₀ :=
    (hanti (left_mem_Icc.mpr htstar_pos.le) (right_mem_Icc.mpr htstar_pos.le)
      htstar_pos.le).trans_eq (congrArg (lyapunovCandidate p k) he_init)
  obtain ⟨i₀, hi₀⟩ := htstar_mem.2
  exact not_lt_of_ge hi₀ (abs_lt_escapeRadius_of_lyapunov_le hl hgammaR hgammaL hVtstar_le i₀)

private lemma closedLoopErrorSolOn_unique {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ} {mRef mDot : ℝ}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (hiref_bd : ∀ t ≥ 0, |iref t| ≤ mRef) (hirefDot_bd : ∀ t ≥ 0, |irefDot t| ≤ mDot)
    {e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (hinit : e₁ 0 = e₂ 0)
    (he₁ : IsClosedLoopErrorSolOn p k iref irefDot e₁ (Ici 0))
    (he₂ : IsClosedLoopErrorSolOn p k iref irefDot e₂ (Ici 0)) :
    EqOn e₁ e₂ (Ici 0) := by
  intro t ht
  let R := escapeRadius p k (lyapunovCandidate p k (e₁ 0))
  let K := (|k.ke| / p.l + (mRef + 2 * R) / p.l + mDot / p.l) +
    |k.gammaR| * (mRef + 2 * R) + |k.gammaL| * mDot
  have hsol_cont (sol : ℝ → EuclideanSpace ℝ (Fin 3))
      (hsol : IsClosedLoopErrorSolOn p k iref irefDot sol (Ici 0)) : ContinuousOn sol (Ici 0) :=
    fun s hs ↦
      ((isClosedLoopErrorSolOn_iff p k iref irefDot sol (Ici 0)).mp hsol s hs).continuousWithinAt
  have hsol_bd (sol : ℝ → EuclideanSpace ℝ (Fin 3)) (h0 : sol 0 = e₁ 0)
      (hsol : IsClosedLoopErrorSolOn p k iref irefDot sol (Ici 0)) :
      ∀ s ≥ 0, ∀ i : Fin 3, |sol s i| ≤ R := fun s hs i ↦ by
    have hanti := errorSystem_lyapunov_antitone hl hke hgammaR hgammaL hsol
    have hV : lyapunovCandidate p k (sol s) ≤ lyapunovCandidate p k (e₁ 0) :=
      h0 ▸ hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    exact (abs_lt_escapeRadius_of_lyapunov_le hl hgammaR hgammaL hV i).le
  have hdiff_cont : ContinuousOn (fun s ↦ e₁ s - e₂ s) (Icc 0 t) :=
    ((hsol_cont e₁ he₁).sub (hsol_cont e₂ he₂)).mono Icc_subset_Ici_self
  have hdiff_deriv : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun r ↦ e₁ r - e₂ r)
        (errorVectorField p k iref irefDot s (e₁ s) -
          errorVectorField p k iref irefDot s (e₂ s)) (Ici s) s := fun s hs ↦
    (((isClosedLoopErrorSolOn_iff p k iref irefDot e₁ (Ici 0)).mp he₁ s hs.1).mono
      (Ici_subset_Ici.mpr hs.1)).sub
    (((isClosedLoopErrorSolOn_iff p k iref irefDot e₂ (Ici 0)).mp he₂ s hs.1).mono
      (Ici_subset_Ici.mpr hs.1))
  have hdiff_init : ‖e₁ 0 - e₂ 0‖ ≤ 0 := by rw [hinit, sub_self, norm_zero]
  have hdiff_bd : ∀ s ∈ Ico 0 t,
      ‖errorVectorField p k iref irefDot s (e₁ s) -
        errorVectorField p k iref irefDot s (e₂ s)‖ ≤ K * ‖e₁ s - e₂ s‖ + 0 := fun s hs ↦ by
    rw [add_zero]
    exact errorVectorField_sub_norm_le hl (hiref_bd s hs.1) (hirefDot_bd s hs.1)
      (hsol_bd e₁ rfl he₁ s hs.1) (hsol_bd e₂ hinit.symm he₂ s hs.1)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    hdiff_cont hdiff_deriv hdiff_init hdiff_bd t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Global forward existence and uniqueness on `[0, ∞)` of the closed-loop error ODE solution
for any initial error vector under continuous, bounded reference signals
`(I_{L,\mathrm{ref}}, \dot{I}_{L,\mathrm{ref}})`. -/
theorem existsUnique_closedLoopErrorSolOn {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iref irefDot : ℝ → ℝ} {mRef mDot : ℝ}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    (hiref_cont : ContinuousOn iref (Ici 0))
    (hirefDot_cont : ContinuousOn irefDot (Ici 0))
    (hiref_bd : ∀ t ≥ 0, |iref t| ≤ mRef)
    (hirefDot_bd : ∀ t ≥ 0, |irefDot t| ≤ mDot)
    (e₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ e : ℝ → EuclideanSpace ℝ (Fin 3),
      e 0 = e₀ ∧ IsClosedLoopErrorSolOn p k iref irefDot e (Ici 0) ∧
      ∀ e', e' 0 = e₀ → IsClosedLoopErrorSolOn p k iref irefDot e' (Ici 0) →
        EqOn e' e (Ici 0) := by
  let R := escapeRadius p k (lyapunovCandidate p k e₀)
  have hF_cont := continuous_uncurry_clampedErrorField (p := p) (k := k)
    hiref_cont hirefDot_cont R
  have hF_lip := clampedErrorField_sub_norm_le (p := p) (k := k) hl
    (escapeRadius_pos p k (lyapunovCandidate p k e₀)).le hiref_bd hirefDot_bd
  let e : ℝ → EuclideanSpace ℝ (Fin 3) :=
    ODE.nonautFlowGlobal (clampedErrorField p k iref irefDot R) 0 e₀
  have he_init : e 0 = e₀ :=
    ODE.nonautFlowGlobal_init (clampedErrorField p k iref irefDot R) 0 e₀
  have he_deriv : ∀ t : ℝ, HasDerivAt e (clampedErrorField p k iref irefDot R t (e t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 e₀
  have he_lt := clampedSol_abs_lt_escapeRadius hl hke hgammaR hgammaL he_init he_deriv
  have he_sol : IsClosedLoopErrorSolOn p k iref irefDot e (Ici 0) := by
    rw [isClosedLoopErrorSolOn_iff]
    intro t ht
    have hF_eq := clampedErrorField_eq_of_le (p := p) (k := k) (iref := iref)
      (irefDot := irefDot) ht (fun i ↦ (he_lt t ht i).le)
    exact hF_eq ▸ (he_deriv t).hasDerivWithinAt
  exact ⟨e, he_init, he_sol, fun e' he'_init he'_sol ↦
    closedLoopErrorSolOn_unique hl hke hgammaR hgammaL hiref_bd hirefDot_bd
      (he'_init.trans he_init.symm) he'_sol he_sol⟩

/-! ### Constant Nonzero Reference Convergence (LaSalle Invariance) -/

private noncomputable def proj01 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 0, v 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  cont := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact PiLp.continuous_apply 2 _ 0
    · exact PiLp.continuous_apply 2 _ 1

private noncomputable def constRefField2 (p : BuckConverterParams)
    (k : AdaptiveCurrentGains) (iRefBar : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(k.ke / p.l) * u 0 + ((iRefBar - u 0) / p.l) * u 1,
      -k.gammaR * (iRefBar - u 0) * u 0]

private noncomputable def lyapunov2 (p : BuckConverterParams)
    (k : AdaptiveCurrentGains) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * p.l * (u 0) ^ 2 + (1 / (2 * k.gammaR)) * (u 1) ^ 2

private lemma constantRef_coord2_const {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iRefBar : ℝ} {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (he : IsClosedLoopErrorSolOn p k (fun _ ↦ iRefBar) (fun _ ↦ 0) e (Ici 0)) :
    (∀ t ≥ 0, HasDerivWithinAt (fun r ↦ e r 2) 0 (Ici 0) t) ∧ ∀ t ≥ 0, e t 2 = e 0 2 := by
  have he2_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun r ↦ e r 2) 0 (Ici 0) t := fun t ht ↦ by
    have hd : HasDerivWithinAt (fun r ↦ e r 2)
        (errorVectorField p k (fun _ ↦ iRefBar) (fun _ ↦ 0) t (e t) 2) (Ici 0) t :=
      (coordCLM 2).hasFDerivAt.comp_hasDerivWithinAt t
        ((isClosedLoopErrorSolOn_iff p k (fun _ ↦ iRefBar) (fun _ ↦ 0) e (Ici 0)).mp he t ht)
    simpa [errorVectorField_apply_two] using hd
  refine ⟨he2_deriv, fun t ht ↦ ?_⟩
  have hnorm : ‖e t 2 - e 0 2‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le he2_deriv
      (fun _ _ ↦ by simp) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht)
  rw [zero_mul] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

private lemma constantRef_proj01_hasDerivWithinAt {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iRefBar : ℝ} {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (he : IsClosedLoopErrorSolOn p k (fun _ ↦ iRefBar) (fun _ ↦ 0) e (Ici 0)) :
    ∀ t ≥ 0, HasDerivWithinAt (fun r ↦ proj01 (e r))
      (constRefField2 p k iRefBar (proj01 (e t))) (Ici 0) t := fun t ht ↦ by
  have hd := proj01.hasFDerivAt.comp_hasDerivWithinAt t
    ((isClosedLoopErrorSolOn_iff p k (fun _ ↦ iRefBar) (fun _ ↦ 0) e (Ici 0)).mp he t ht)
  refine hd.congr_deriv ?_
  ext i
  fin_cases i <;> simp [proj01, constRefField2, errorVectorField_apply_zero,
    errorVectorField_apply_one]

private lemma lyapunov2_hasDerivWithinAt {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iRefBar : ℝ} (hl : 0 < p.l) (hgammaR : 0 < k.gammaR)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hw : HasDerivWithinAt w (constRefField2 p k iRefBar (w t)) s t) :
    HasDerivWithinAt (lyapunov2 p k ∘ w) (-k.ke * (w t 0) ^ 2) s t := by
  have hc (i : Fin 2) :
      HasDerivWithinAt (fun r ↦ w r i) (constRefField2 p k iRefBar (w t) i) s t :=
    (coordCLM i).hasFDerivAt.comp_hasDerivWithinAt t hw
  have hsq (i : Fin 2) :
      HasDerivWithinAt (fun r ↦ (w r i) ^ 2)
        (2 * w t i * constRefField2 p k iRefBar (w t) i) s t :=
    (((hc i).mul (hc i)).congr (fun r _ ↦ sq (w r i)) (sq (w t i))).congr_deriv (by ring)
  refine (((hsq 0).const_mul ((1 / 2 : ℝ) * p.l)).add
    ((hsq 1).const_mul (1 / (2 * k.gammaR)))).congr_deriv ?_
  simp only [constRefField2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hl.ne', hgammaR.ne']
  ring

private lemma continuous_constRefField2 (p : BuckConverterParams)
    (k : AdaptiveCurrentGains) (iRefBar : ℝ) : Continuous (constRefField2 p k iRefBar) := by
  have hc0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 := PiLp.continuous_apply 2 _ 1
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (continuous_const.mul hc0).add (((continuous_const.sub hc0).div_const p.l).mul hc1)
  · exact (continuous_const.mul (continuous_const.sub hc0)).mul hc0

private lemma continuous_lyapunov2 (p : BuckConverterParams)
    (k : AdaptiveCurrentGains) : Continuous (lyapunov2 p k) :=
  (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).pow 2)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).pow 2))

private lemma lyapunov2_pos_of_ne_zero {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} (hl : 0 < p.l) (hgammaR : 0 < k.gammaR)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    0 < lyapunov2 p k u := by
  have hne : ∃ i : Fin 2, u i ≠ 0 := by by_contra! hall; exact hu (by ext i; exact hall i)
  obtain ⟨i, hi⟩ := hne
  dsimp [lyapunov2]
  have h0 : 0 ≤ (1 / 2 : ℝ) * p.l * (u 0) ^ 2 := by positivity
  have h1 : 0 ≤ (1 / (2 * k.gammaR)) * (u 1) ^ 2 := by positivity
  fin_cases i
  · have hp : 0 < (1 / 2 : ℝ) * p.l * (u 0) ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hi)
    linarith
  · have hp : 0 < (1 / (2 * k.gammaR)) * (u 1) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero hi)
    linarith

private lemma constRef_proj01_mem_closedBall {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} (hl : 0 < p.l) (hgammaR : 0 < k.gammaR)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hanti : AntitoneOn (lyapunov2 p k ∘ z) (Ici 0)) :
    ∀ t ≥ 0, z t ∈ Metric.closedBall 0
      (Real.sqrt (2 * lyapunov2 p k (z 0) / p.l) +
        Real.sqrt (2 * k.gammaR * lyapunov2 p k (z 0)) + 1) := fun t ht ↦ by
  have hLt : lyapunov2 p k (z t) ≤ lyapunov2 p k (z 0) :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have h0_nn : 0 ≤ (1 / 2 : ℝ) * p.l * (z t 0) ^ 2 := by positivity
  have h1_nn : 0 ≤ (1 / (2 * k.gammaR)) * (z t 1) ^ 2 := by positivity
  have h0_abs : |z t 0| ≤ Real.sqrt (2 * lyapunov2 p k (z 0) / p.l) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hl).mpr (by dsimp [lyapunov2] at hLt ⊢; nlinarith))
  have h1_abs : |z t 1| ≤ Real.sqrt (2 * k.gammaR * lyapunov2 p k (z 0)) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    calc (z t 1) ^ 2 = (2 * k.gammaR) * ((1 / (2 * k.gammaR)) * (z t 1) ^ 2) := by
          field_simp [hgammaR.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [lyapunov2] at hLt ⊢; linarith) (by positivity)
  have hsq : ‖z t‖ ^ 2 ≤ (|z t 0| + |z t 1|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [abs_nonneg (z t 0), abs_nonneg (z t 1), sq_abs (z t 0), sq_abs (z t 1)]
  have hnorm : ‖z t‖ ≤ Real.sqrt (2 * lyapunov2 p k (z 0) / p.l) +
      Real.sqrt (2 * k.gammaR * lyapunov2 p k (z 0)) + 1 :=
    (le_of_sq_le_sq hsq (by positivity)).trans (by linarith)
  simpa [Metric.mem_closedBall, dist_zero_right] using hnorm

private lemma constRef_lasalle_invariance {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {iRefBar : ℝ}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hiRefBar : iRefBar ≠ 0)
    {z_tilde : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz_d : ∀ t ≥ 0, HasDerivAt z_tilde (constRefField2 p k iRefBar (z_tilde t)) t)
    (hconst : ∀ t ≥ 0, lyapunov2 p k (z_tilde t) = lyapunov2 p k (z_tilde 0)) :
    Tendsto z_tilde atTop (𝓝 0) := by
  have hzt0 : ∀ t ≥ (0 : ℝ), z_tilde t 0 = 0 := fun t ht ↦ by
    have hd1 : HasDerivWithinAt (lyapunov2 p k ∘ z_tilde) (-k.ke * (z_tilde t 0) ^ 2) (Ici 0) t :=
      lyapunov2_hasDerivWithinAt hl hgammaR (hz_d t ht).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (lyapunov2 p k ∘ z_tilde) 0 (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) (lyapunov2 p k (z_tilde 0))).congr
        (fun r hr ↦ hconst r hr) (hconst t ht)
    have heq : -k.ke * (z_tilde t 0) ^ 2 = 0 :=
      (hd1.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
        (hd2.derivWithin (uniqueDiffOn_Ici 0 t ht))
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z_tilde t 0), hke])
  have hzt1 : ∀ t ≥ (0 : ℝ), z_tilde t 1 = 0 := fun t ht ↦ by
    have hd1 : HasDerivWithinAt (fun r ↦ z_tilde r 0)
        (constRefField2 p k iRefBar (z_tilde t) 0) (Ici 0) t :=
      (coordCLM 0).hasFDerivAt.comp_hasDerivWithinAt t (hz_d t ht).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun r ↦ z_tilde r 0) 0 (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr (fun r hr ↦ hzt0 r hr) (hzt0 t ht)
    have heq : constRefField2 p k iRefBar (z_tilde t) 0 = 0 :=
      (hd1.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
        (hd2.derivWithin (uniqueDiffOn_Ici 0 t ht))
    simp only [constRefField2, PiLp.toLp_apply, Matrix.cons_val_zero, hzt0 t ht,
      mul_zero, sub_zero, zero_add] at heq
    exact (mul_eq_zero.mp heq).resolve_left (div_ne_zero hiRefBar hl.ne')
  have hzero : ∀ t ≥ (0 : ℝ), z_tilde t = 0 := fun t ht ↦ by
    ext i; fin_cases i <;> [exact hzt0 t ht; exact hzt1 t ht]
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hzero t ht).symm⟩)

private lemma infDist_zeroErrorSubspace_tendsto_zero {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (htend0 : Tendsto (fun t ↦ e t 0) atTop (𝓝 0))
    (htend1 : Tendsto (fun t ↦ e t 1) atTop (𝓝 0)) :
    Tendsto (fun t ↦ Metric.infDist (e t) zeroErrorSubspace) atTop (𝓝 0) := by
  have hle_norm : ∀ t : ℝ,
      Metric.infDist (e t) zeroErrorSubspace ≤ ‖e t - WithLp.toLp 2 ![0, 0, e t 2]‖ :=
    fun t ↦ by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem ((mem_zeroErrorSubspace_iff _).mpr ⟨rfl, rfl⟩)
  have hdiff_tend : Tendsto (fun t ↦ ‖e t - WithLp.toLp 2 ![0, 0, e t 2]‖) atTop (𝓝 0) := by
    have hsq_tend : Tendsto (fun t ↦ (e t 0) ^ 2 + (e t 1) ^ 2) atTop (𝓝 0) := by
      simpa using (htend0.pow 2).add (htend1.pow 2)
    have hsqrt_tend := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt_tend
    refine hsqrt_tend.congr fun t ↦ ?_
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hle_norm hdiff_tend

/-- Under a constant nonzero reference `I_{L,\mathrm{ref}}(t) ≡ \bar{I}_{L,\mathrm{ref}} ≠ 0`,
both the current tracking error and the series-resistance estimation error converge to zero,
the inductance estimate remains constant, the state converges to `zeroErrorSubspace`, and
`e_I` is square-integrable on `[0, ∞)`. -/
theorem errorSystem_constantRef_convergence {p : BuckConverterParams}
    {k : AdaptiveCurrentGains} {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hl : 0 < p.l) (hke : 0 < k.ke) (hgammaR : 0 < k.gammaR) (hgammaL : 0 < k.gammaL)
    {iRefBar : ℝ} (hiRefBar : iRefBar ≠ 0)
    (he : IsClosedLoopErrorSolOn p k (fun _ ↦ iRefBar) (fun _ ↦ 0) e (Ici 0)) :
    Tendsto (fun t ↦ e t 0) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ e t 1) atTop (𝓝 0) ∧
    ((∀ t ≥ 0, HasDerivWithinAt (fun r ↦ e r 2) 0 (Ici 0) t) ∧
      ∀ t ≥ 0, e t 2 = e 0 2) ∧
    Tendsto (fun t ↦ Metric.infDist (e t) zeroErrorSubspace) atTop (𝓝 0) ∧
    IntegrableOn (fun t ↦ (e t 0) ^ 2) (Ici 0) volume := by
  obtain ⟨_, hint, _, htend0⟩ := errorSystem_lyapunov_convergence hl hke hgammaR hgammaL
    (mRef := |iRefBar|) (mDot := 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp) he
  obtain ⟨he2_deriv, he2_const⟩ := constantRef_coord2_const he
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ proj01 (e t)
  have hz_deriv := constantRef_proj01_hasDerivWithinAt he
  have hL₂_anti : AntitoneOn (lyapunov2 p k ∘ z) (Ici 0) := by
    have hVd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (lyapunov2 p k ∘ z) (-k.ke * (z t 0) ^ 2) (Ici 0) t :=
      fun t ht ↦ lyapunov2_hasDerivWithinAt hl hgammaR (hz_deriv t ht)
    exact PaperLib.Dynamics.antitoneOn_Ici_of_hasDerivWithinAt_nonpos
      (fun t ht ↦ (hVd t ht).continuousWithinAt)
      (fun t ht ↦ (hVd t ht).mono (Ici_subset_Ici.mpr ht))
      (fun t _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hke.le) (sq_nonneg _))
  set R₂ := Real.sqrt (2 * lyapunov2 p k (z 0) / p.l) +
    Real.sqrt (2 * k.gammaR * lyapunov2 p k (z 0)) + 1
  have hztend : Tendsto z atTop (𝓝 0) :=
    PaperLib.Dynamics.tendsto_of_local_lasalle (isCompact_closedBall 0 R₂)
      (continuous_constRefField2 p k iRefBar).continuousOn
      (constRef_proj01_mem_closedBall hl hgammaR hL₂_anti) hz_deriv
      (continuous_lyapunov2 p k).continuousOn (by simp [lyapunov2])
      (fun u _ hu ↦ lyapunov2_pos_of_ne_zero hl hgammaR hu) hL₂_anti
      (fun _ _ hz_d hconst ↦
        constRef_lasalle_invariance hl hke hgammaR hiRefBar hz_d hconst)
  have htend1 : Tendsto (fun t ↦ e t 1) atTop (𝓝 0) :=
    ((coordCLM (d := 2) 1).continuous.continuousAt.tendsto.comp hztend).congr fun _ ↦ rfl
  exact ⟨htend0, htend1, ⟨he2_deriv, he2_const⟩,
    infDist_zeroErrorSubspace_tendsto_zero htend0 htend1, hint⟩

end Dynamics.BuckArc
