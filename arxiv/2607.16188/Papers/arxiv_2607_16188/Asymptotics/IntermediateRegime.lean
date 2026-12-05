module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2607_16188.Asymptotics.TaylorExpansion
public import Papers.arxiv_2607_16188.Formulation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Asymptotic Analysis of the Intermediate Control Regime (`u = O(ε)`)

Section 3.2 (`\label{sec:intermediate_regime}`, lines 61–156) of Pearson W. Miller, *"Optimal
control of symmetry-breaking dynamics near criticality"* (`arXiv:2607.16188`), under standard Lean
axioms: Rescaling (`IsIntermediateRescaledPMP`, `intermediate_rescaled_pmp_iff_physical`,
`isIntermediateRescaledPMP_eq_scaled_form`, `isIntermediateRescaledPMP_of_local_min`,
`bolzaObjective_physical_eq_intermediate_rescaled`), Hierarchy (`intermediate_two_stage_hierarchy`,
`intermediate_order_half_critical_modes`), Solvability & 1D LQR (`intermediateSaddleHam`,
`intermediate_solvability_eq117_118`, `intermediateSaddleHam_const_along_traj`,
`intermediateReducedBolza`, `IsIntermediateReducedTrajectory`, `intermediateReducedBolza_sub_eq`,
`intermediate_reduced_bolza_optimality`, `intermediate_reduced_bolza_unique`), Riccati & feedback
(`IsScalarRiccatiSol`, `intermediateFeedbackPi`, `intermediateFeedbackControl`,
`intermediateFeedbackControl_eq_neg_adjoint`, `hasDerivAt_intermediateFeedbackPi`,
`isScalarRiccatiSol_intermediateFeedbackPi`, `intermediate_riccati_linear_synthesis`,
`intermediate_riccati_synthesis_optimal`, `intermediate_physical_decay_rate`,
`intermediate_feedback_scale_invariance`), Stable-mode slaving (`intRhoS`, `intEtaSC`, `intEtaCS`,
`intBetaS`, `intBetaS_eq_sum`, `intermediate_stable_mode_slaving`), and witness
(`intermediate_riccati_saddle_nonvacuity`).
Note: `sec3_asymptotics.tex` line 104 writes $c^{*i}$ for $c^{*(1),i}$ in Eqs. 111, 120, 137.
-/

public section
open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace
namespace Papers.arxiv_2607_16188

variable {n m : ℕ}

/-! ### 1. Intermediate-Regime Rescalings (Eqs. 65–87) -/

/-- Rescaled intermediate-regime Pontryagin optimality conditions (Eqs. 84–86) in slow time
`τ = ε^{1/2} t ∈ [0, T_τ]` with `χ = ε^{1/2} χ̃`, `ζ = ε ζ̃`, `q = ε^{-1/2} p`. -/
def IsIntermediateRescaledPMP (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ →
    EuclideanSpace ℝ (Fin n)) (c_star : ℝ → EuclideanSpace ℝ (Fin n))
    (chiTilde zetaTilde eps T_tau : ℝ) (c₀ : EuclideanSpace ℝ (Fin n))
    (c q : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  c 0 = c₀ ∧ ContinuousOn c (Icc 0 T_tau) ∧ ContinuousOn q (Icc 0 T_tau) ∧
    (∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt c ((Real.sqrt eps)⁻¹ • r (c τ) (u τ) eps)
      (Icc 0 T_tau) τ) ∧ (∀ τ ∈ Icc 0 T_tau, HasDerivAt c ((Real.sqrt eps)⁻¹ •
      r (c τ) (u τ) eps) τ ∨ τ = 0 ∨ τ = T_tau) ∧ (∀ τ ∈ Icc 0 T_tau, HasDerivAt q
      (-(zetaTilde • (c τ - c_star τ)) - (Real.sqrt eps)⁻¹ • (fderiv ℝ (fun x ↦
        r x (u τ) eps) (c τ)).adjoint (q τ)) τ) ∧ q T_tau = chiTilde • (c T_tau - c_star T_tau) ∧
    ∀ τ ∈ Icc 0 T_tau, u τ + Real.sqrt eps •
      (fderiv ℝ (fun v ↦ r (c τ) v eps) (u τ)).adjoint (q τ) = 0

lemma isIntermediateRescaledPMP_def (r c_star chiTilde zetaTilde eps T_tau c₀ c q u) :
    IsIntermediateRescaledPMP (n := n) (m := m) r c_star chiTilde zetaTilde eps T_tau c₀ c q u =
      (c 0 = c₀ ∧ ContinuousOn c (Icc 0 T_tau) ∧ ContinuousOn q (Icc 0 T_tau) ∧
        (∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt c ((Real.sqrt eps)⁻¹ • r (c τ) (u τ) eps)
          (Icc 0 T_tau) τ) ∧ (∀ τ ∈ Icc 0 T_tau, HasDerivAt c ((Real.sqrt eps)⁻¹ •
          r (c τ) (u τ) eps) τ ∨ τ = 0 ∨ τ = T_tau) ∧ (∀ τ ∈ Icc 0 T_tau, HasDerivAt q
          (-(zetaTilde • (c τ - c_star τ)) - (Real.sqrt eps)⁻¹ • (fderiv ℝ (fun x ↦
          r x (u τ) eps) (c τ)).adjoint (q τ)) τ) ∧ q T_tau = chiTilde •
          (c T_tau - c_star T_tau) ∧ ∀ τ ∈ Icc 0 T_tau, u τ + Real.sqrt eps •
          (fderiv ℝ (fun v ↦ r (c τ) v eps) (u τ)).adjoint (q τ) = 0) := by rfl

@[simp, grind =] lemma isIntermediateRescaledPMP_iff
    {r c_star chiTilde zetaTilde eps T_tau c₀ c q u} :
    IsIntermediateRescaledPMP (n := n) (m := m) r c_star chiTilde zetaTilde eps T_tau c₀ c q u ↔
      c 0 = c₀ ∧ ContinuousOn c (Icc 0 T_tau) ∧ ContinuousOn q (Icc 0 T_tau) ∧
        (∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt c ((Real.sqrt eps)⁻¹ • r (c τ) (u τ) eps)
          (Icc 0 T_tau) τ) ∧ (∀ τ ∈ Icc 0 T_tau, HasDerivAt c ((Real.sqrt eps)⁻¹ •
          r (c τ) (u τ) eps) τ ∨ τ = 0 ∨ τ = T_tau) ∧ (∀ τ ∈ Icc 0 T_tau, HasDerivAt q
          (-(zetaTilde • (c τ - c_star τ)) - (Real.sqrt eps)⁻¹ • (fderiv ℝ (fun x ↦
          r x (u τ) eps) (c τ)).adjoint (q τ)) τ) ∧ q T_tau = chiTilde •
          (c T_tau - c_star T_tau) ∧ ∀ τ ∈ Icc 0 T_tau, u τ + Real.sqrt eps •
          (fderiv ℝ (fun v ↦ r (c τ) v eps) (u τ)).adjoint (q τ) = 0 := by rfl

/-- Exact equivalence between physical-time nonlinear Pontryagin optimality conditions and the
rescaled slow-time intermediate-regime PMP system Eqs. (84)–(86) (`ε > 0`). -/
theorem intermediate_rescaled_pmp_iff_physical
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_star : ℝ → EuclideanSpace ℝ (Fin n)} {chiTilde zetaTilde eps T : ℝ} (heps : 0 < eps)
    {c₀ : EuclideanSpace ℝ (Fin n)} {c q : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    let s := Real.sqrt eps; let T_tau := s * T; let chi := s * chiTilde
    let zeta := eps * zetaTilde; let c_phys := fun t ↦ c (s * t)
    let u_phys := fun t ↦ u (s * t); let c_star_phys := fun t ↦ c_star (s * t)
    let p_phys := fun t ↦ s • q (s * t)
    (IsStateTrajectory r eps T c₀ c_phys u_phys ∧ ContinuousOn p_phys (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt c_phys (r (c_phys t) (u_phys t) eps) t ∨ t = 0 ∨ t = T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt p_phys (-((fderiv ℝ (fun x ↦ r x (u_phys t) eps)
        (c_phys t)).adjoint (p_phys t)) - zeta • (c_phys t - c_star_phys t)) t) ∧
      p_phys T = chi • (c_phys T - c_star_phys T) ∧ ∀ t ∈ Icc 0 T,
        u_phys t + (fderiv ℝ (fun v ↦ r (c_phys t) v eps) (u_phys t)).adjoint (p_phys t) = 0) ↔
      IsIntermediateRescaledPMP r c_star chiTilde zetaTilde eps T_tau c₀ c q u := by
  intro s T_tau chi zeta c_phys u_phys c_star_phys p_phys
  have hs_pos := Real.sqrt_pos.mpr heps; have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s * s = eps := Real.mul_self_sqrt heps.le
  have hm_to : MapsTo (s * ·) (Icc 0 T) (Icc 0 T_tau) :=
    fun _ ht ↦ ⟨mul_nonneg hs_pos.le ht.1, mul_le_mul_of_nonneg_left ht.2 hs_pos.le⟩
  have hm_bk : MapsTo (s⁻¹ * ·) (Icc 0 T_tau) (Icc 0 T) := fun _ ht ↦
    ⟨mul_nonneg (inv_nonneg.mpr hs_pos.le) ht.1,
      by change s⁻¹ * _ ≤ T; rw [← div_eq_inv_mul, div_le_iff₀ hs_pos]; linarith [ht.2]⟩
  have hφ t : HasDerivAt (s * ·) s t := ((hasDerivAt_id' t).const_mul s).congr_deriv (mul_one s)
  have hψ τ : HasDerivAt (s⁻¹ * ·) s⁻¹ τ :=
    ((hasDerivAt_id' τ).const_mul s⁻¹).congr_deriv (mul_one s⁻¹)
  have hcb τ : c τ = c_phys (s⁻¹ * τ) := by simp only [c_phys, mul_inv_cancel_left₀ hs_ne]
  have hqb τ : q τ = s⁻¹ • p_phys (s⁻¹ * τ) := by
    simp only [p_phys, mul_inv_cancel_left₀ hs_ne, inv_smul_smul₀ hs_ne]
  rw [isIntermediateRescaledPMP_iff, isStateTrajectory_iff]; constructor
  · rintro ⟨⟨hc0, hc_c, hc_dW⟩, hp_c, hc_d, hp_d, hp_T, hstat⟩
    refine ⟨by simpa [c_phys] using hc0,
      (hc_c.comp (continuous_const.mul continuous_id).continuousOn hm_bk).congr fun t _ ↦ hcb t,
      ((continuousOn_const (c := s⁻¹)).smul (hp_c.comp (continuous_const.mul
        continuous_id).continuousOn hm_bk)).congr fun t _ ↦ hqb t,
      fun τ ht ↦ (((hc_dW _ (hm_bk ht)).scomp τ (hψ τ).hasDerivWithinAt hm_bk).congr
        (fun x _ ↦ hcb x) (hcb τ)).congr_deriv (by simp [c_phys, u_phys, hs_ne, s]),
      fun τ ht ↦ (hc_d _ (hm_bk ht)).elim (fun hd ↦ Or.inl
        (((hd.scomp τ (hψ τ)).congr_of_eventuallyEq (Eventually.of_forall hcb)).congr_deriv
          (by simp [c_phys, u_phys, hs_ne, s])))
        (Or.inr ∘ Or.imp
          (fun h ↦ by dsimp only at h; rw [← mul_inv_cancel_left₀ hs_ne τ, h, mul_zero])
          fun h ↦ by dsimp only at h; rw [← mul_inv_cancel_left₀ hs_ne τ, h]),
      fun τ ht ↦ ((((hp_d _ (hm_bk ht)).scomp τ (hψ τ)).const_smul s⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall hqb)).congr_deriv (by
          simp only [c_phys, u_phys, c_star_phys, p_phys, mul_inv_cancel_left₀ hs_ne, map_smul,
            zeta, smul_sub, smul_neg, smul_smul]
          rw [show s⁻¹ * (s⁻¹ * s) = s⁻¹ by field_simp [hs_ne],
            show s⁻¹ * (s⁻¹ * (eps * zetaTilde)) = zetaTilde by rw [← hs_sq]; field_simp [hs_ne]]
          abel),
      by simpa only [p_phys, chi, c_phys, c_star_phys, T_tau, smul_smul, inv_mul_cancel₀ hs_ne,
        one_smul, inv_mul_cancel_left₀ hs_ne] using congrArg (s⁻¹ • ·) hp_T,
      fun τ ht ↦ by
        simpa only [c_phys, u_phys, p_phys, mul_inv_cancel_left₀ hs_ne, map_smul, s] using
          hstat (s⁻¹ * τ) (hm_bk ht)⟩
  · rintro ⟨hc0, hc_c, hq_c, hc_dW, hc_d, hq_d, hq_T, hstat⟩
    refine ⟨⟨by simpa [c_phys] using hc0,
      hc_c.comp (continuous_const.mul continuous_id).continuousOn hm_to, fun t ht ↦
      ((hc_dW _ (hm_to ht)).scomp t (hφ t).hasDerivWithinAt hm_to).congr_deriv
        (by simp [c_phys, u_phys, smul_smul, hs_ne, s])⟩,
      (continuousOn_const (c := s)).smul (hq_c.comp (continuous_const.mul
        continuous_id).continuousOn hm_to),
      fun t ht ↦ (hc_d _ (hm_to ht)).elim (fun hd ↦ Or.inl ((hd.scomp t (hφ t)).congr_deriv
        (by simp [c_phys, u_phys, smul_smul, hs_ne, s])))
        (Or.inr ∘ Or.imp (fun h ↦ (mul_eq_zero.mp h).resolve_left hs_ne) (mul_left_cancel₀ hs_ne)),
      fun t ht ↦ (((hq_d _ (hm_to ht)).scomp t (hφ t)).const_smul s).congr_deriv (by
        simp only [c_phys, u_phys, c_star_phys, p_phys, zeta, smul_sub, smul_neg, smul_smul,
          map_smul, mul_inv_cancel₀ hs_ne, one_smul, s]
        rw [show s * (s * zetaTilde) = eps * zetaTilde by rw [← mul_assoc, hs_sq]]; abel),
      by change s • q T_tau = (s * chiTilde) • (c T_tau - c_star T_tau); rw [hq_T, smul_smul],
      fun t ht ↦ by
        simpa only [c_phys, u_phys, p_phys, map_smul, s] using hstat (s * t) (hm_to ht)⟩

/-- Un-inverted slow-time form Eqs. (84)–(86) of `IsIntermediateRescaledPMP`. -/
theorem isIntermediateRescaledPMP_eq_scaled_form {r c_star chiTilde zetaTilde eps T_tau c₀ c q u}
    (heps : 0 < eps) (hpmp : IsIntermediateRescaledPMP (n := n) (m := m)
      r c_star chiTilde zetaTilde eps T_tau c₀ c q u) :
    (∀ τ ∈ Ioo 0 T_tau, Real.sqrt eps • deriv c τ = r (c τ) (u τ) eps) ∧
      (∀ τ ∈ Icc 0 T_tau, Real.sqrt eps • deriv q τ = -((Real.sqrt eps * zetaTilde) •
        (c τ - c_star τ)) - (fderiv ℝ (fun x ↦ r x (u τ) eps) (c τ)).adjoint (q τ)) ∧
      q T_tau = chiTilde • (c T_tau - c_star T_tau) ∧ ∀ τ ∈ Icc 0 T_tau, u τ + Real.sqrt eps •
        (fderiv ℝ (fun v ↦ r (c τ) v eps) (u τ)).adjoint (q τ) = 0 := by
  have hs_ne := (Real.sqrt_pos.mpr heps).ne'; rw [isIntermediateRescaledPMP_iff] at hpmp
  rcases hpmp with ⟨_, _, _, hc_dW, _, hq_d, hq_T, hstat⟩
  exact ⟨fun τ ht ↦ by rw [((hc_dW τ (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).deriv, smul_inv_smul₀ hs_ne],
    fun τ ht ↦ by rw [(hq_d τ ht).deriv, smul_sub, smul_neg, smul_inv_smul₀ hs_ne, smul_smul],
    hq_T, hstat⟩

/-- Rescaled intermediate-regime Pontryagin necessity obtained directly from
`pontryagin_necessity_of_local_min` on physical horizon `T = T_τ / ε^{1/2}` (`ε, T_τ > 0`). -/
theorem isIntermediateRescaledPMP_of_local_min {r : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {c_star : ℝ → EuclideanSpace ℝ (Fin n)} {chiTilde zetaTilde eps T_tau : ℝ}
    (heps : 0 < eps) (hT : 0 < T_tau) {c₀ : EuclideanSpace ℝ (Fin n)}
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {U_r : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} (hU_open : IsOpen U_r)
    (hr_smooth : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r z.1 z.2 eps) U_r) (hc_star : ContinuousOn c_star (Icc 0 T_tau)) (hc_init : c 0 = c₀)
    (hc_cont : ContinuousOn c (Icc 0 T_tau)) (hc_derivW : ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt
      c ((Real.sqrt eps)⁻¹ • r (c τ) (u τ) eps) (Icc 0 T_tau) τ)
    (hu_cont : ContinuousOn u (Icc 0 T_tau)) (hmem : ∀ τ ∈ Icc 0 T_tau, (c τ, u τ) ∈ U_r)
    (hloc : ∃ δ > 0, ∀ c' u', IsStateTrajectory r eps (T_tau / Real.sqrt eps) c₀ c' u' →
      ContinuousOn u' (Icc 0 (T_tau / Real.sqrt eps)) → (∀ t ∈ Icc 0 (T_tau / Real.sqrt eps),
        (c' t, u' t) ∈ U_r) → (∀ t ∈ Icc 0 (T_tau / Real.sqrt eps),
        ‖c' t - c (Real.sqrt eps * t)‖ < δ ∧ ‖u' t - u (Real.sqrt eps * t)‖ < δ) →
      bolzaObjective (fun t ↦ c_star (Real.sqrt eps * t)) (Real.sqrt eps * chiTilde)
        (eps * zetaTilde) (T_tau / Real.sqrt eps) (fun t ↦ c (Real.sqrt eps * t))
        (fun t ↦ u (Real.sqrt eps * t)) ≤ bolzaObjective (fun t ↦ c_star (Real.sqrt eps * t))
          (Real.sqrt eps * chiTilde) (eps * zetaTilde) (T_tau / Real.sqrt eps) c' u') :
    ∃ q : ℝ → EuclideanSpace ℝ (Fin n),
      IsIntermediateRescaledPMP r c_star chiTilde zetaTilde eps T_tau c₀ c q u := by
  let s := Real.sqrt eps; have hs_pos := Real.sqrt_pos.mpr heps; have hs_ne : s ≠ 0 := hs_pos.ne'
  let T := T_tau / s; have hT_eq : s * T = T_tau := mul_div_cancel₀ T_tau hs_ne
  have hcφ : ContinuousOn (s * ·) (Icc 0 T) := (continuous_const.mul continuous_id).continuousOn
  have hmaps : MapsTo (s * ·) (Icc 0 T) (Icc 0 T_tau) := fun t ht ↦
    ⟨mul_nonneg hs_pos.le ht.1, by rw [← hT_eq]; exact mul_le_mul_of_nonneg_left ht.2 hs_pos.le⟩
  have htraj : IsStateTrajectory r eps T c₀ (fun t ↦ c (s * t)) (fun t ↦ u (s * t)) := by
    rw [isStateTrajectory_iff]
    exact ⟨by simpa using hc_init, hc_cont.comp hcφ hmaps, fun t ht ↦
      ((hc_derivW _ (hmaps ht)).scomp t (((hasDerivAt_id' t).const_mul s).congr_deriv
        (mul_one s)).hasDerivWithinAt hmaps).congr_deriv (by simp [smul_smul, hs_ne, s])⟩
  obtain ⟨p, hp_c, hc_d, hp_d, hp_T, hstat⟩ := pontryagin_necessity_of_local_min
    (div_pos hT hs_pos) hU_open hr_smooth (hc_star.comp hcφ hmaps) htraj (hu_cont.comp hcφ hmaps)
    (fun t ht ↦ hmem (s * t) (hmaps ht)) hloc
  refine ⟨fun τ ↦ s⁻¹ • p (s⁻¹ * τ), ?_⟩; rw [← hT_eq]
  refine (intermediate_rescaled_pmp_iff_physical heps (c := c) (u := u) (c_star := c_star)
    (chiTilde := chiTilde) (zetaTilde := zetaTilde)).mp ?_
  rw [show (fun t ↦ s • (s⁻¹ • p (s⁻¹ * (s * t)))) = p from
    funext fun t ↦ by simp only [inv_mul_cancel_left₀ hs_ne, smul_inv_smul₀ hs_ne]]
  exact ⟨htraj, hp_c, hc_d, hp_d, hp_T, hstat⟩

/-- Exact Bolza objective identity under `τ = ε^{1/2} t`, `χ = ε^{1/2} χ̃`, `ζ = ε ζ̃`. -/
theorem bolzaObjective_physical_eq_intermediate_rescaled {c_star : ℝ → EuclideanSpace ℝ (Fin n)}
    {chiTilde zetaTilde eps T : ℝ} (heps : 0 < eps) {c : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    bolzaObjective (fun t ↦ c_star (Real.sqrt eps * t)) (Real.sqrt eps * chiTilde)
        (eps * zetaTilde) T (fun t ↦ c (Real.sqrt eps * t)) (fun t ↦ u (Real.sqrt eps * t)) =
      (Real.sqrt eps)⁻¹ * ((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..(Real.sqrt eps * T),
        (eps * zetaTilde * ‖c τ - c_star τ‖ ^ 2 + ‖u τ‖ ^ 2)) + Real.sqrt eps *
        ((chiTilde / 2 : ℝ) * ‖c (Real.sqrt eps * T) - c_star (Real.sqrt eps * T)‖ ^ 2) := by
  rw [bolzaObjective_apply, intervalIntegral.integral_const_mul]
  let g := fun τ ↦ eps * zetaTilde * ‖c τ - c_star τ‖ ^ 2 + ‖u τ‖ ^ 2
  have hcomp : (∫ t in (0 : ℝ)..T, g (Real.sqrt eps * t)) = (Real.sqrt eps)⁻¹ •
      ∫ τ in (0 : ℝ)..(Real.sqrt eps * T), g τ := by
    simpa [mul_zero, smul_eq_mul] using intervalIntegral.integral_comp_mul_left g
      (Real.sqrt_pos.mpr heps).ne' (a := (0 : ℝ)) (b := T)
  change (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, g (Real.sqrt eps * t)) + _ = _
  rw [hcomp, smul_eq_mul]; ring

/-! ### 2. Two-Stage Asymptotic Hierarchy (Eqs. 93–114) -/

private lemma tendsto_sqrt_zero (A : Set ℝ) : Tendsto Real.sqrt (𝓝[A] (0 : ℝ)) (𝓝 0) := by
  simpa only [Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma eventually_nonneg_sqrt_le_one :
    ∀ᶠ eps in 𝓝[≥] (0 : ℝ), 0 ≤ eps ∧ eps < 1 ∧ Real.sqrt eps ≤ 1 := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
    self_mem_nhdsWithin] with eps heps hge
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
  exact ⟨hge, heps, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps.le⟩

private lemma isBigO_ep15_id : (fun eps : ℝ ↦ eps * Real.sqrt eps) =O[𝓝[≥] (0 : ℝ)] id :=
  Asymptotics.IsBigO.of_bound 1 (eventually_nonneg_sqrt_le_one.mono fun eps ⟨hge, _, hs1⟩ ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg hge (Real.sqrt_nonneg eps)), id_eq,
      Real.norm_of_nonneg hge, one_mul]; exact mul_le_of_le_one_right hge hs1)

private lemma isBigO_id_sqrt : (id : ℝ → ℝ) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
  Asymptotics.IsBigO.of_bound 1 (eventually_nonneg_sqrt_le_one.mono fun eps ⟨hge, _, _⟩ ↦ by
    rw [id_eq, Real.norm_of_nonneg hge, Real.norm_of_nonneg (Real.sqrt_nonneg eps), one_mul]
    nlinarith [Real.mul_self_sqrt hge, Real.sqrt_nonneg eps])

private lemma isBigO_sq_ep15 :
    (fun eps : ℝ ↦ eps ^ 2) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps :=
  ((Asymptotics.isBigO_refl id (𝓝[≥] (0 : ℝ))).mul isBigO_id_sqrt).congr'
    (Eventually.of_forall fun _ ↦ (sq _).symm) EventuallyEq.rfl

private lemma adjoint_sub_isBigO {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {L L₀ : ℝ → E →L[ℝ] F} {g : ℝ → ℝ} (hL : (fun eps ↦ L eps - L₀ eps) =O[𝓝[≥] (0 : ℝ)] g) :
    (fun eps ↦ (L eps).adjoint - (L₀ eps).adjoint) =O[𝓝[≥] (0 : ℝ)] g :=
  (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by
    rw [one_mul, ← map_sub, LinearIsometryEquiv.norm_map])).trans hL

private lemma isBigO_half_one_extract_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₁ v₂ : E} (h : (fun eps ↦ Real.sqrt eps • v₁ + eps • v₂)
      =O[𝓝[>] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps) : v₁ = 0 ∧ v₂ = 0 := by
  have hs_t := tendsto_sqrt_zero (Ioi 0)
  have h1 : v₁ = 0 := by
    have h_div : (fun eps ↦ v₁ + Real.sqrt eps • v₂) =O[𝓝[>] (0 : ℝ)] id :=
      ((Asymptotics.isBigO_refl (fun eps : ℝ ↦ (Real.sqrt eps)⁻¹) _).smul h).congr' (by
        filter_upwards [self_mem_nhdsWithin] with eps (hp : 0 < eps)
        have hs := (Real.sqrt_pos.mpr hp).ne'
        have hm := (congrArg ((Real.sqrt eps)⁻¹ * ·) (Real.mul_self_sqrt hp.le).symm).trans
          (inv_mul_cancel_left₀ hs _)
        rw [smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul, smul_smul, hm]) (by
        filter_upwards [self_mem_nhdsWithin] with eps (hp : 0 < eps)
        rw [smul_eq_mul]; field_simp [(Real.sqrt_pos.mpr hp).ne']; rfl)
    have hsub : Tendsto (fun _ : ℝ ↦ v₁) (𝓝[>] (0 : ℝ)) (𝓝 (0 - 0)) :=
      ((h_div.trans_tendsto (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).sub
        (by simpa using hs_t.smul (tendsto_const_nhds (x := v₂)))).congr'
        (Eventually.of_forall fun _ ↦ add_sub_cancel_right _ _)
    exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [sub_zero] using hsub)
  subst h1
  have h_div : (fun _ : ℝ ↦ v₂) =O[𝓝[>] (0 : ℝ)] Real.sqrt :=
    ((Asymptotics.isBigO_refl Inv.inv (𝓝[>] (0 : ℝ))).smul h).congr' (by
      filter_upwards [self_mem_nhdsWithin] with eps (hp : 0 < eps)
      simp [smul_smul, inv_mul_cancel₀ hp.ne']) (by
      filter_upwards [self_mem_nhdsWithin] with eps (hp : 0 < eps)
      rw [smul_eq_mul, inv_mul_cancel_left₀ hp.ne'])
  exact ⟨rfl, tendsto_nhds_unique tendsto_const_nhds (h_div.trans_tendsto hs_t)⟩

private lemma isBigO_order_one_and_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v₁ v₂ : E} (hf : (fun eps ↦ f eps - (Real.sqrt eps • v₁ + eps • v₂))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps) :
    (fun eps ↦ f eps - Real.sqrt eps • v₁) =O[𝓝[≥] (0 : ℝ)] id ∧
      f =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  have ho2 : (fun eps : ℝ ↦ eps • v₂) =O[𝓝[≥] (0 : ℝ)] id :=
    Asymptotics.IsBigO.of_bound ‖v₂‖ (Eventually.of_forall fun _ ↦ by
      rw [norm_smul, id_eq, mul_comm])
  have ho1 : (fun eps ↦ f eps - Real.sqrt eps • v₁) =O[𝓝[≥] (0 : ℝ)] id :=
    ((hf.trans isBigO_ep15_id).add ho2).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; abel) EventuallyEq.rfl
  have hlead : (fun eps ↦ Real.sqrt eps • v₁) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
    Asymptotics.IsBigO.of_bound ‖v₁‖ (Eventually.of_forall fun _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm])
  exact ⟨ho1, by simpa only [sub_add_cancel] using (ho1.trans isBigO_id_sqrt).add hlead⟩

private lemma sqrt_smul_sub_isBigO_ep15 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (hf : (fun eps ↦ f eps - Real.sqrt eps • v) =O[𝓝[≥] (0 : ℝ)] id) :
    (fun eps ↦ Real.sqrt eps • f eps - eps • v)
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps :=
  ((Asymptotics.isBigO_refl Real.sqrt (𝓝[≥] (0 : ℝ))).smul hf).congr' (by
    filter_upwards [self_mem_nhdsWithin] with eps hge
    rw [smul_sub, smul_smul, Real.mul_self_sqrt hge])
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [id_eq, smul_eq_mul, mul_comm])

private lemma isBigO_clm_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L_rem : ℝ → E →L[ℝ] F} {q : ℝ → E} {A B : ℝ → ℝ}
    (hL : L_rem =O[𝓝[≥] (0 : ℝ)] A) (hq : q =O[𝓝[≥] (0 : ℝ)] B) :
    (fun eps ↦ L_rem eps (q eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ A eps * B eps :=
  (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun eps ↦ by
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (L_rem eps).le_opNorm (q eps))).trans (hL.norm_left.mul hq.norm_left)

private lemma r_asymptotic_expansion_order_two {r : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)} (hr0 : r 0 0 0 = 0)
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0) {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : EuclideanSpace ℝ (Fin m))
    (hc_exp : (fun eps ↦ c eps - (Real.sqrt eps • c₁ + eps • c₂)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦
      eps * Real.sqrt eps) (hu_exp : (fun eps ↦ u eps - (Real.sqrt eps • u₁ + eps • u₂))
        =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps) :
    let r_o1 := fderiv ℝ (fun x ↦ r x 0 0) 0 c₁ + controlJacobianAtOrigin r u₁
    let r_o2 := fderiv ℝ (fun x ↦ r x 0 0) 0 c₂ + controlJacobianAtOrigin r u₂ + (1 / 2 : ℝ) •
      secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r +
      secondControlStateDerivAtOrigin r u₁ c₁ + (1 / 2 : ℝ) • secondControlDerivAtOrigin r u₁ u₁
    (fun eps ↦ r (c eps) (u eps) eps - (Real.sqrt eps • r_o1 + eps • r_o2))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
  intro r_o1 r_o2; let cHat := fun eps ↦ Real.sqrt eps • c₁ + eps • c₂
  let uHat := fun eps ↦ Real.sqrt eps • u₁ + eps • u₂
  obtain ⟨r_o3, htay3⟩ : ∃ r_o3, (fun eps ↦ r (cHat eps) (uHat eps) eps - (Real.sqrt eps • r_o1 +
      eps • r_o2 + (eps * Real.sqrt eps) • r_o3)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 :=
    ⟨_, r_asymptotic_expansion_order_three hr0 hr4 c₁ c₂ 0 u₁ u₂ 0 (c := cHat) (u := uHat)
      (by simp [cHat, Asymptotics.isBigO_zero]) (by simp [uHat, Asymptotics.isBigO_zero])⟩
  have ho3 : (fun eps : ℝ ↦ (eps * Real.sqrt eps) • r_o3) =O[𝓝[≥] (0 : ℝ)]
      fun eps ↦ eps * Real.sqrt eps :=
    Asymptotics.IsBigO.of_bound ‖r_o3‖ (Eventually.of_forall fun _ ↦ by rw [norm_smul, mul_comm])
  have hHat_o2 : (fun eps ↦ r (cHat eps) (uHat eps) eps - (Real.sqrt eps • r_o1 + eps • r_o2))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := ((htay3.trans isBigO_sq_ep15).add
    ho3).congr' (Eventually.of_forall fun _ ↦ by dsimp only; abel) EventuallyEq.rfl
  obtain ⟨K, s, hs_mem, hK⟩ :=
    (hr4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).exists_lipschitzOnWith
  have hs_t := tendsto_sqrt_zero (Ici 0)
  have he_t : Tendsto (fun eps : ℝ ↦ eps) (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have h_hat_t {k : ℕ} (a b : EuclideanSpace ℝ (Fin k)) :
      Tendsto (fun eps : ℝ ↦ Real.sqrt eps • a + eps • b) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    simpa using (hs_t.smul (tendsto_const_nhds (x := a))).add
      (he_t.smul (tendsto_const_nhds (x := b)))
  have hlip_ev : ∀ᶠ eps in 𝓝[≥] (0 : ℝ), ‖r (c eps) (u eps) eps - r (cHat eps) (uHat eps) eps‖ ≤
      (K : ℝ) * (‖c eps - cHat eps‖ + ‖u eps - uHat eps‖) := by
    filter_upwards [(((isBigO_order_one_and_sqrt hc_exp).2.trans_tendsto hs_t).prodMk_nhds
      (((isBigO_order_one_and_sqrt hu_exp).2.trans_tendsto hs_t).prodMk_nhds he_t)) hs_mem,
      ((h_hat_t c₁ c₂).prodMk_nhds ((h_hat_t u₁ u₂).prodMk_nhds he_t)) hs_mem] with eps h1 h2
    refine (hK.norm_sub_le h1 h2).trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg K))
    rw [show (c eps, u eps, eps) - (cHat eps, uHat eps, eps) =
      (c eps - cHat eps, u eps - uHat eps, 0) from by ext <;> simp, Prod.norm_def, Prod.norm_def,
      norm_zero, max_eq_left (norm_nonneg _)]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  exact ((Asymptotics.IsBigO.of_bound (K : ℝ) (hlip_ev.mono fun eps hb ↦ by
      rwa [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))])).trans
    (hc_exp.norm_left.add hu_exp.norm_left) |>.add hHat_o2).congr'
    (Eventually.of_forall fun _ ↦ by abel_nf) EventuallyEq.rfl

private lemma isBigO_clm_apply_order_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ → E →L[ℝ] F}
    {L₀ L₁ : E →L[ℝ] F} {q : ℝ → E} {q₁ q₂ : E}
    (hL : (fun eps ↦ L eps - (L₀ + Real.sqrt eps • L₁)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps)
    (hq : (fun eps ↦ q eps - (Real.sqrt eps • q₁ + eps • q₂))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps) :
    (fun eps ↦ L eps (q eps) - (Real.sqrt eps • L₀ q₁ + eps • (L₀ q₂ + L₁ q₁)))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
  let L_hat : ℝ → E →L[ℝ] F := fun eps ↦ L₀ + Real.sqrt eps • L₁
  let q_hat : ℝ → E := fun eps ↦ Real.sqrt eps • q₁ + eps • q₂
  have hL_bdd : L_hat =O[𝓝[≥] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
    Asymptotics.IsBigO.of_bound (‖L₀‖ + ‖L₁‖) (eventually_nonneg_sqrt_le_one.mono
      fun eps ⟨_, _, hs1⟩ ↦ by
        rw [norm_one, mul_one]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; nlinarith [norm_nonneg L₁])
  have h1 := isBigO_clm_sub_apply hL (isBigO_order_one_and_sqrt hq).2
  have h2 := (isBigO_clm_sub_apply hL_bdd hq).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ one_mul _)
  have h3 : (fun eps : ℝ ↦ (eps * Real.sqrt eps) • L₁ q₂) =O[𝓝[≥] (0 : ℝ)]
      fun eps ↦ eps * Real.sqrt eps :=
    Asymptotics.IsBigO.of_bound ‖L₁ q₂‖ (Eventually.of_forall fun _ ↦ by rw [norm_smul, mul_comm])
  refine ((h1.add h2).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with eps hge
  have hexp : L_hat eps (q_hat eps) = Real.sqrt eps • L₀ q₁ + eps • (L₀ q₂ + L₁ q₁) +
      (eps * Real.sqrt eps) • L₁ q₂ := by
    simp only [L_hat, q_hat, add_apply, smul_apply, map_add, map_smul, smul_add, smul_smul,
      Real.mul_self_sqrt hge]; abel
  have hdiff : (L eps - L_hat eps) (q eps) + L_hat eps (q eps - q_hat eps) =
      L eps (q eps) - L_hat eps (q_hat eps) := by simp only [sub_apply, map_sub]; abel
  rw [hdiff, hexp]; abel

/-- **Two-stage intermediate-regime asymptotic hierarchy** at orders $O(\varepsilon^{1/2})$
(Eqs. 93–96) and $O(\varepsilon)$ (Eqs. 109–113), derived from
`r_asymptotic_expansion_order_three`, `fderiv_state_asymptotic_order_one`, and
`fderiv_control_asymptotic_order_zero`. -/
theorem intermediate_two_stage_hierarchy {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    ℝ → EuclideanSpace ℝ (Fin n)} (hr0 : r 0 0 0 = 0)
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0) {zetaTilde : ℝ}
    {c_eps q_eps c_star_eps dc_eps dq_eps : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_eps : ℝ → EuclideanSpace ℝ (Fin m)} (c₁ c₂ q₁ q₂ c_star₁ dc₁ dq₁ :
      EuclideanSpace ℝ (Fin n)) (u₁ u₂ : EuclideanSpace ℝ (Fin m))
    (hc_exp : (fun eps ↦ c_eps eps - (Real.sqrt eps • c₁ + eps • c₂)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦
      eps * Real.sqrt eps) (hq_exp : (fun eps ↦ q_eps eps - (Real.sqrt eps • q₁ + eps • q₂))
        =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps)
    (hu_exp : (fun eps ↦ u_eps eps - (Real.sqrt eps • u₁ + eps • u₂)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦
      eps * Real.sqrt eps)
    (hcs_exp : (fun eps ↦ c_star_eps eps - Real.sqrt eps • c_star₁) =O[𝓝[≥] (0 : ℝ)] id)
    (hdc_exp : (fun eps ↦ dc_eps eps - Real.sqrt eps • dc₁) =O[𝓝[≥] (0 : ℝ)] id)
    (hdq_exp : (fun eps ↦ dq_eps eps - Real.sqrt eps • dq₁) =O[𝓝[≥] (0 : ℝ)] id)
    (heq84 : ∀ᶠ eps in 𝓝[>] (0 : ℝ), Real.sqrt eps • dc_eps eps = r (c_eps eps) (u_eps eps) eps)
    (heq85 : ∀ᶠ eps in 𝓝[>] (0 : ℝ), Real.sqrt eps • dq_eps eps = -(Real.sqrt eps * zetaTilde) •
      (c_eps eps - c_star_eps eps) - (fderiv ℝ (fun x ↦ r x (u_eps eps) eps)
        (c_eps eps)).adjoint (q_eps eps))
    (heq86 : ∀ᶠ eps in 𝓝[>] (0 : ℝ), u_eps eps + Real.sqrt eps • (fderiv ℝ (fun v ↦
      r (c_eps eps) v eps) (u_eps eps)).adjoint (q_eps eps) = 0) :
    (jacobianAtOrigin r *ᵥ WithLp.ofLp c₁ = 0 ∧ WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r = 0 ∧
      u₁ = 0) ∧ (dc₁ = WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) +
        controlJacobianAtOrigin r u₂ + (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ +
        paramDerivAtOrigin r ∧ dq₁ = -(zetaTilde • (c₁ - c_star₁)) - WithLp.toLp 2
          (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r) - (secondStateDerivAtOrigin r c₁).adjoint q₁ ∧
      u₂ = -(controlJacobianAtOrigin r).adjoint q₁) := by
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] (0 : ℝ) := nhdsWithin_mono 0 Ioi_subset_Ici_self
  obtain ⟨hc_o1, hc_sqrt⟩ := isBigO_order_one_and_sqrt hc_exp
  obtain ⟨hq_o1, hq_sqrt⟩ := isBigO_order_one_and_sqrt hq_exp
  obtain ⟨hu_o1, hu_sqrt⟩ := isBigO_order_one_and_sqrt hu_exp
  have h_ctrl : u₁ = 0 ∧ u₂ = -(controlJacobianAtOrigin r).adjoint q₁ := by
    have hDu_q : (fun eps ↦ (fderiv ℝ (fun v ↦ r (c_eps eps) v eps) (u_eps eps)).adjoint
          (q_eps eps) - Real.sqrt eps • (controlJacobianAtOrigin r).adjoint q₁)
        =O[𝓝[≥] (0 : ℝ)] id :=
      (((isBigO_clm_sub_apply (adjoint_sub_isBigO (fderiv_control_asymptotic_order_zero
        (hr4.of_le (by norm_num)) hc_sqrt hu_sqrt)) hq_sqrt).congr' EventuallyEq.rfl
        (eventually_nhdsWithin_of_forall fun _ hge ↦ Real.mul_self_sqrt hge)).add
          (((controlJacobianAtOrigin r).adjoint.isBigO_comp _ _).trans hq_o1)).congr'
        (Eventually.of_forall fun _ ↦ by simp only [sub_apply, map_sub, map_smul]; abel)
        EventuallyEq.rfl
    have hu_extract : (fun eps ↦ Real.sqrt eps • u₁ + eps • (u₂ + (controlJacobianAtOrigin
        r).adjoint q₁)) =O[𝓝[>] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
      refine ((hu_exp.add (sqrt_smul_sub_isBigO_ep15 hDu_q)).mono hmono).neg_left.congr' ?_
        EventuallyEq.rfl
      filter_upwards [heq86] with eps heq
      rw [← sub_zero (Real.sqrt eps • u₁ + eps • (u₂ + (controlJacobianAtOrigin r).adjoint q₁)),
        ← heq, smul_add]; abel
    obtain ⟨hu₁, hu₂_add⟩ := isBigO_half_one_extract_int hu_extract
    exact ⟨hu₁, eq_neg_of_add_eq_zero_left hu₂_add⟩
  obtain ⟨hu₁, hu₂⟩ := h_ctrl; subst hu₁
  have h_state : jacobianAtOrigin r *ᵥ WithLp.ofLp c₁ = 0 ∧ dc₁ = WithLp.toLp 2
      (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) + controlJacobianAtOrigin r u₂ +
      (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r := by
    have hA (z : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (fun x ↦ r x 0 0) 0 z =
        WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp z) := by
      ext i; rw [WithLp.ofLp_toLp, jacobianAtOrigin_def, jacobianAt_mulVec]
    have hc_extract : (fun eps ↦ Real.sqrt eps • (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ
          WithLp.ofLp c₁)) + eps • (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) +
            controlJacobianAtOrigin r u₂ + (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ +
            paramDerivAtOrigin r - dc₁)) =O[𝓝[>] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
      refine (((sqrt_smul_sub_isBigO_ep15 hdc_exp).sub (r_asymptotic_expansion_order_two hr0 hr4
        c₁ c₂ 0 u₂ hc_exp hu_exp)).mono hmono).congr' ?_ EventuallyEq.rfl
      filter_upwards [heq84] with eps heq; rw [heq, hA c₁, hA c₂]
      simp only [map_zero, zero_apply, smul_zero, add_zero, smul_sub]; abel
    obtain ⟨hc1_Lp, hc2_sub⟩ := isBigO_half_one_extract_int hc_extract
    exact ⟨by ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hc1_Lp,
      (sub_eq_zero.mp hc2_sub).symm⟩
  have h_cost : WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r = 0 ∧ dq₁ = -(zetaTilde • (c₁ - c_star₁)) -
      WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r) -
      (secondStateDerivAtOrigin r c₁).adjoint q₁ := by
    have hDc_adj : (fun eps ↦ (fderiv ℝ (fun x ↦ r x (u_eps eps) eps) (c_eps eps)).adjoint -
          ((fderiv ℝ (fun x ↦ r x 0 0) 0).adjoint +
            Real.sqrt eps • (secondStateDerivAtOrigin r c₁).adjoint)) =O[𝓝[≥] (0 : ℝ)]
          fun eps ↦ eps :=
      (adjoint_sub_isBigO (by simpa only [map_zero, add_zero] using
        fderiv_state_asymptotic_order_one (hr4.of_le (by norm_num)) c₁ 0 hc_o1 hu_o1)).congr'
        (Eventually.of_forall fun _ ↦ by simp only [map_add, map_smul]) EventuallyEq.rfl
    have h_track : (fun eps ↦ -(Real.sqrt eps * zetaTilde) • (c_eps eps - c_star_eps eps) -
          eps • (-(zetaTilde • (c₁ - c_star₁)))) =O[𝓝[≥] (0 : ℝ)]
          fun eps ↦ eps * Real.sqrt eps := by
      have hdiff : (fun eps ↦ (c_eps eps - c_star_eps eps) - Real.sqrt eps • (c₁ - c_star₁))
          =O[𝓝[≥] (0 : ℝ)] id := (hc_o1.sub hcs_exp).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [smul_sub]; abel) EventuallyEq.rfl
      refine ((sqrt_smul_sub_isBigO_ep15 hdiff).const_smul_left (-zetaTilde)).congr'
        (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
      simp only [Pi.smul_apply, smul_sub, smul_smul, neg_mul, mul_comm zetaTilde, neg_smul,
        smul_neg]; abel
    have hq_extract : (fun eps ↦ Real.sqrt eps • (-(WithLp.toLp 2 (WithLp.ofLp q₁ ᵥ*
          jacobianAtOrigin r))) + eps • (-(zetaTilde • (c₁ - c_star₁)) - WithLp.toLp 2
            (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r) - (secondStateDerivAtOrigin r c₁).adjoint q₁ -
              dq₁)) =O[𝓝[>] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
      refine (((sqrt_smul_sub_isBigO_ep15 hdq_exp).sub h_track).add
        (isBigO_clm_apply_order_one hDc_adj hq_exp)).mono hmono |>.congr' ?_ EventuallyEq.rfl
      filter_upwards [heq85] with eps heq
      rw [heq, adjoint_fderiv_state_eq_vecMul r 0 0 0 q₁,
        adjoint_fderiv_state_eq_vecMul r 0 0 0 q₂, ← jacobianAtOrigin_def]
      simp only [smul_add, smul_sub, smul_neg, neg_smul]; abel
    obtain ⟨hq1_Lp, hq2_sub⟩ := isBigO_half_one_extract_int hq_extract
    refine ⟨?_, (sub_eq_zero.mp hq2_sub).symm⟩
    ext i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (neg_eq_zero.mp hq1_Lp)
  exact ⟨⟨h_state.1, h_cost.1, rfl⟩, ⟨h_state.2, h_cost.2, hu₂⟩⟩

/-- Leading-order nullspace parameterization Eqs. (101)–(102) and projected terminal boundary
condition `Q(T_τ) = χ̃ (A(T_τ) - A*(T_τ))` under `IsCriticalJacobian`. -/
theorem intermediate_order_half_critical_modes [NeZero n] {r c_ss v_c w_c}
    (hcrit : IsCriticalJacobian (n := n) (m := m) r c_ss v_c w_c) :
    (∀ c₁ : EuclideanSpace ℝ (Fin n),
      jacobianAtOrigin r *ᵥ WithLp.ofLp c₁ = 0 ↔ c₁ = inner ℝ w_c c₁ • v_c) ∧
    (∀ q₁ : EuclideanSpace ℝ (Fin n),
      WithLp.ofLp q₁ ᵥ* jacobianAtOrigin r = 0 ↔ q₁ = inner ℝ v_c q₁ • w_c) ∧
    (∀ (chiTilde A Q : ℝ) (c_star₁ : EuclideanSpace ℝ (Fin n)),
      Q • w_c = chiTilde • (A • v_c - c_star₁) → Q = chiTilde * (A - inner ℝ v_c c_star₁)) := by
  have hvc : inner ℝ v_c v_c = 1 := by rw [real_inner_self_eq_norm_sq, hcrit.2.2.2.2.2.1, one_pow]
  have hvw : inner ℝ v_c w_c = 1 := real_inner_comm w_c v_c ▸ hcrit.2.2.2.2.2.2.1
  refine ⟨fun c₁ ↦ ⟨fun hc₁ ↦ ?_, fun hc₁ ↦ ?_⟩, fun q₁ ↦ ⟨fun hq₁ ↦ ?_, fun hq₁ ↦ ?_⟩,
      fun chiTilde A Q c_star₁ hterm ↦ ?_⟩
  · obtain ⟨A, hA⟩ := Submodule.mem_span_singleton.mp ((hcrit.mem_ker_iff c₁).mp hc₁)
    rw [← hA, inner_smul_right, hcrit.2.2.2.2.2.2.1, mul_one]
  · rw [hc₁]; exact (hcrit.mem_ker_iff _).mpr (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
  · obtain ⟨Q, hQ⟩ := Submodule.mem_span_singleton.mp ((hcrit.mem_ker_transpose_iff q₁).mp hq₁)
    rw [← hQ, inner_smul_right, hvw, mul_one]
  · rw [hq₁]; exact (hcrit.mem_ker_transpose_iff _).mpr (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
  · have hp := congrArg (inner ℝ v_c) hterm
    rwa [inner_smul_right, hvw, mul_one, inner_smul_right, inner_sub_right, inner_smul_right,
      hvc, mul_one] at hp


/-! ### 3. Critical-Mode Solvability, Inverted Saddle Hamiltonian, and 1D Driftless LQR -/

/-- Inverted saddle Hamiltonian `H(A, Q) = (ζ̃ / 2) * (A - A*)² - (β_c / 2) * Q²` (line 123). -/
noncomputable def intermediateSaddleHam (beta_c zetaTilde A_star A Q : ℝ) : ℝ :=
  (zetaTilde / 2 : ℝ) * (A - A_star) ^ 2 - (beta_c / 2 : ℝ) * Q ^ 2
lemma intermediateSaddleHam_def (beta_c zetaTilde A_star A Q : ℝ) :
    intermediateSaddleHam beta_c zetaTilde A_star A Q =
      (zetaTilde / 2 : ℝ) * (A - A_star) ^ 2 - (beta_c / 2 : ℝ) * Q ^ 2 := by rfl
@[simp, grind =] lemma intermediateSaddleHam_apply (beta_c zetaTilde A_star A Q : ℝ) :
    intermediateSaddleHam beta_c zetaTilde A_star A Q =
      (zetaTilde / 2 : ℝ) * (A - A_star) ^ 2 - (beta_c / 2 : ℝ) * Q ^ 2 := by rfl

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) : f b = f a := by
  obtain rfl | hlt := eq_or_lt_of_le hab; · rfl
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hf hd
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

private lemma critical_mode_deriv_decomp {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hwv : inner ℝ w_c v_c = 1) {τ : ℝ} {A Q : ℝ → ℝ} {c₁ q₁ : ℝ → EuclideanSpace ℝ (Fin n)}
    {dc₁ dq₁ : EuclideanSpace ℝ (Fin n)} (hc₁ : ∀ t, c₁ t = A t • v_c)
    (hq₁ : ∀ t, q₁ t = Q t • w_c) (hc₁_d : HasDerivAt c₁ dc₁ τ) (hq₁_d : HasDerivAt q₁ dq₁ τ) :
    HasDerivAt A (inner ℝ w_c dc₁) τ ∧ HasDerivAt Q (inner ℝ v_c dq₁) τ ∧
      dc₁ = inner ℝ w_c dc₁ • v_c ∧ dq₁ = inner ℝ v_c dq₁ • w_c := by
  have hA : HasDerivAt A (inner ℝ w_c dc₁) τ := ((innerSL ℝ w_c).hasFDerivAt.comp_hasDerivAt τ
    hc₁_d).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      change A t = inner ℝ w_c (c₁ t); rw [hc₁ t, inner_smul_right, hwv, mul_one])
  have hQ : HasDerivAt Q (inner ℝ v_c dq₁) τ := ((innerSL ℝ v_c).hasFDerivAt.comp_hasDerivAt τ
    hq₁_d).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      change Q t = inner ℝ v_c (q₁ t); rw [hq₁ t, inner_smul_right, real_inner_comm, hwv, mul_one])
  exact ⟨hA, hQ, hc₁_d.unique ((hA.smul_const v_c).congr_of_eventuallyEq (Eventually.of_forall
    hc₁)), hq₁_d.unique ((hQ.smul_const w_c).congr_of_eventuallyEq (Eventually.of_forall hq₁))⟩

/-- **Critical-mode solvability conditions Eqs. (117)–(118)**: projecting the $O(\varepsilon)$
equations for `c₁(τ) = A(τ) v_c`, `q₁(τ) = Q(τ) w_c` onto `w_c`, `v_c` yields
`dA/dτ = -β_c Q`, `dQ/dτ = -ζ̃ (A - A*)` with `0 < β_c = criticalControlCoupling r w_c`. -/
theorem intermediate_solvability_eq117_118 [NeZero n] {r c_ss v_c w_c}
    (hcrit : IsCriticalJacobian (n := n) (m := m) r c_ss v_c w_c)
    (hpitch : IsPitchforkDegeneracy r v_c w_c) (hctrl : IsCriticalControllable r w_c)
    {zetaTilde τ : ℝ} {A Q : ℝ → ℝ} {c₁ q₁ dc₁ dq₁ c_star₁ u₂} {c₂ q₂ : EuclideanSpace ℝ (Fin n)}
    (hc₁ : ∀ t, c₁ t = A t • v_c) (hq₁ : ∀ t, q₁ t = Q t • w_c)
    (hc₁_d : HasDerivAt c₁ dc₁ τ) (hq₁_d : HasDerivAt q₁ dq₁ τ)
    (hdc : dc₁ = WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) + controlJacobianAtOrigin
      r u₂ + (1 / 2 : ℝ) • secondStateDerivAtOrigin r (c₁ τ) (c₁ τ) + paramDerivAtOrigin r)
    (hdq : dq₁ = -(zetaTilde • (c₁ τ - c_star₁)) - WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ*
      jacobianAtOrigin r) - (secondStateDerivAtOrigin r (c₁ τ)).adjoint (q₁ τ))
    (hu2 : u₂ = -(controlJacobianAtOrigin r).adjoint (q₁ τ)) :
    HasDerivAt A (-criticalControlCoupling r w_c * Q τ) τ ∧
      HasDerivAt Q (-zetaTilde * (A τ - inner ℝ v_c c_star₁)) τ ∧
      0 < criticalControlCoupling r w_c := by
  have hwv := hcrit.2.2.2.2.2.2.1; have hAv := hcrit.2.2.2.2.2.2.2.1
  have hwA := hcrit.2.2.2.2.2.2.2.2.1
  have hvw : inner ℝ v_c w_c = 1 := real_inner_comm w_c v_c ▸ hwv
  have hvv : inner ℝ v_c v_c = 1 := by rw [real_inner_self_eq_norm_sq, hcrit.2.2.2.2.2.1, one_pow]
  obtain ⟨hA_d, hQ_d, hdc_v, hdq_v⟩ := critical_mode_deriv_decomp hwv hc₁ hq₁ hc₁_d hq₁_d
  rw [hdc_v, hc₁ τ] at hdc; rw [hdq_v, hc₁ τ, hq₁ τ] at hdq; rw [hq₁ τ] at hu2
  rw [isPitchforkDegeneracy_iff] at hpitch
  have hdot (x y : EuclideanSpace ℝ (Fin n)) : inner ℝ x y = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  have hdA : inner ℝ w_c dc₁ = -criticalControlCoupling r w_c * Q τ := by
    have hp := congrArg (inner ℝ w_c) hdc; rw [inner_smul_right, hwv, mul_one] at hp
    have h1 : inner ℝ w_c (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂)) = 0 := by
      rw [hdot, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec, hwA, zero_dotProduct]
    have h2 : inner ℝ w_c (controlJacobianAtOrigin r u₂) =
        -criticalControlCoupling r w_c * Q τ := by
      rw [hu2, map_neg, map_smul, map_smul, inner_neg_right, inner_smul_right,
        ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
        ← criticalControlCoupling_def]; ring
    have h3 : inner ℝ w_c ((1 / 2 : ℝ) • secondStateDerivAtOrigin r (A τ • v_c) (A τ • v_c)) = 0 :=
      by simp only [map_smul, smul_apply, smul_smul, inner_smul_right, hpitch.1, mul_zero]
    rwa [inner_add_right, inner_add_right, inner_add_right, h1, h2, h3, hpitch.2.1, zero_add,
      add_zero, add_zero] at hp
  have hdQ : inner ℝ v_c dq₁ = -zetaTilde * (A τ - inner ℝ v_c c_star₁) := by
    have hp := congrArg (inner ℝ v_c) hdq; rw [inner_smul_right, hvw, mul_one] at hp
    have h1 : inner ℝ v_c (-(zetaTilde • (A τ • v_c - c_star₁))) = -zetaTilde * (A τ - inner ℝ v_c
        c_star₁) := by rw [inner_neg_right, inner_smul_right, inner_sub_right, inner_smul_right,
          hvv, mul_one]; ring
    have h2 : inner ℝ v_c (WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r)) = 0 := by
      rw [hdot]; dsimp only; rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, hAv, dotProduct_zero]
    have h3 : inner ℝ v_c ((secondStateDerivAtOrigin r (A τ • v_c)).adjoint (Q τ • w_c)) = 0 := by
      rw [map_smul, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, map_smul,
        smul_apply, inner_smul_left, real_inner_comm, hpitch.1, mul_zero, mul_zero]
    rwa [inner_sub_right, inner_sub_right, h1, h2, h3, sub_zero, sub_zero] at hp
  exact ⟨hdA ▸ hA_d, hdQ ▸ hQ_d, criticalControlCoupling_pos_of_isCriticalControllable hctrl⟩

/-- **Inverted saddle Hamiltonian conservation** along trajectories solving Eqs. (117)–(118) on
`[a, b]` for constant `A*`. -/
theorem intermediateSaddleHam_const_along_traj {beta_c zetaTilde A_star a b : ℝ} {A Q : ℝ → ℝ}
    (hode : ∀ t ∈ Icc a b,
      HasDerivAt A (-beta_c * Q t) t ∧ HasDerivAt Q (-zetaTilde * (A t - A_star)) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    intermediateSaddleHam beta_c zetaTilde A_star (A t) (Q t) =
      intermediateSaddleHam beta_c zetaTilde A_star (A a) (Q a) := by
  have hder : ∀ s ∈ Icc a t, HasDerivAt
      (fun u ↦ intermediateSaddleHam beta_c zetaTilde A_star (A u) (Q u)) 0 s := fun s hs ↦ by
    have h := hode s ⟨hs.1, hs.2.trans ht.2⟩
    refine ((((h.1.sub_const A_star).pow 2).const_mul (zetaTilde / 2)).sub
      ((h.2.pow 2).const_mul (beta_c / 2))).congr_of_eventuallyEq (Eventually.of_forall fun u ↦
        (intermediateSaddleHam_apply beta_c zetaTilde A_star (A u) (Q u)).symm) |>.congr_deriv
      (by norm_num; ring)
  exact const_of_hasDerivAt_zero ht.1 (fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt)
    fun s hs ↦ hder s ⟨hs.1.le, hs.2.le⟩

/-- 1D driftless LQR Bolza objective on `[0, T_τ]`:
`(1/2) * ∫_0^{T_τ} (ζ̃ (A - A*)² + u²) dτ + (χ̃ / 2) * (A(T_τ) - A*(T_τ))²`. -/
noncomputable def intermediateReducedBolza (A_star : ℝ → ℝ) (chiTilde zetaTilde T_tau : ℝ)
    (A u : ℝ → ℝ) : ℝ :=
  ((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..T_tau, (zetaTilde * (A τ - A_star τ) ^ 2 + u τ ^ 2)) +
    (chiTilde / 2 : ℝ) * (A T_tau - A_star T_tau) ^ 2
lemma intermediateReducedBolza_def (A_star chiTilde zetaTilde T_tau A u) :
    intermediateReducedBolza A_star chiTilde zetaTilde T_tau A u = ((1 / 2 : ℝ) * ∫ τ in
      (0 : ℝ)..T_tau, (zetaTilde * (A τ - A_star τ) ^ 2 + u τ ^ 2)) + (chiTilde / 2 : ℝ) *
      (A T_tau - A_star T_tau) ^ 2 := by rfl
@[simp, grind =] lemma intermediateReducedBolza_apply (A_star chiTilde zetaTilde T_tau A u) :
    intermediateReducedBolza A_star chiTilde zetaTilde T_tau A u = ((1 / 2 : ℝ) * ∫ τ in
      (0 : ℝ)..T_tau, (zetaTilde * (A τ - A_star τ) ^ 2 + u τ ^ 2)) + (chiTilde / 2 : ℝ) *
      (A T_tau - A_star T_tau) ^ 2 := by rfl

/-- Admissible 1D driftless state trajectory `dA/dτ = √β_c * u` on `[0, T_τ]` with `A(0) = A₀`. -/
def IsIntermediateReducedTrajectory (beta_c T_tau A₀ : ℝ) (A u : ℝ → ℝ) : Prop :=
  A 0 = A₀ ∧ ContinuousOn A (Icc 0 T_tau) ∧
    ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt A (Real.sqrt beta_c * u τ) (Icc 0 T_tau) τ
lemma isIntermediateReducedTrajectory_def (beta_c T_tau A₀ A u) :
    IsIntermediateReducedTrajectory beta_c T_tau A₀ A u = (A 0 = A₀ ∧ ContinuousOn A (Icc 0 T_tau)
      ∧ ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt A (Real.sqrt beta_c * u τ) (Icc 0 T_tau) τ) := by rfl
@[simp, grind =] lemma isIntermediateReducedTrajectory_iff {beta_c T_tau A₀ A u} :
    IsIntermediateReducedTrajectory beta_c T_tau A₀ A u ↔ (A 0 = A₀ ∧ ContinuousOn A (Icc 0 T_tau)
      ∧ ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt A (Real.sqrt beta_c * u τ) (Icc 0 T_tau) τ) := by rfl

/-- **Exact quadratic cost-gap identity** for the 1D driftless LQR problem around a solution
`(A, Q)` of Eqs. (117)–(118) with `Q(T_τ) = χ̃ (A(T_τ) - A*(T_τ))` and `u = -√β_c Q`. -/
theorem intermediateReducedBolza_sub_eq {A_star : ℝ → ℝ} {beta_c chiTilde zetaTilde T_tau A₀ : ℝ}
    (hbeta : 0 ≤ beta_c) (hT : 0 ≤ T_tau) (hAs : ContinuousOn A_star (Icc 0 T_tau))
    {A Q A' u' : ℝ → ℝ} (hA0 : A 0 = A₀) (hA_cont : ContinuousOn A (Icc 0 T_tau))
    (hQ_cont : ContinuousOn Q (Icc 0 T_tau)) (hA_deriv : ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt A
      (-beta_c * Q τ) (Icc 0 T_tau) τ) (hQ_deriv : ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt Q
      (-zetaTilde * (A τ - A_star τ)) (Icc 0 T_tau) τ) (hQ_term : Q T_tau = chiTilde * (A T_tau -
      A_star T_tau)) (htraj' : IsIntermediateReducedTrajectory beta_c T_tau A₀ A' u')
    (hu' : ContinuousOn u' (Icc 0 T_tau)) :
    let u : ℝ → ℝ := fun τ ↦ -(Real.sqrt beta_c * Q τ)
    intermediateReducedBolza A_star chiTilde zetaTilde T_tau A' u' - intermediateReducedBolza
      A_star chiTilde zetaTilde T_tau A u = intermediateReducedBolza (fun _ ↦ 0) chiTilde
      zetaTilde T_tau (fun τ ↦ A' τ - A τ) (fun τ ↦ u' τ - u τ) := by
  intro u; rw [isIntermediateReducedTrajectory_iff] at htraj'
  have hu_cont : ContinuousOn u (Icc 0 T_tau) := (continuousOn_const.mul hQ_cont).neg
  let δA := fun τ ↦ A' τ - A τ; let δu := fun τ ↦ u' τ - u τ
  let prod_d := fun τ ↦ (Real.sqrt beta_c * δu τ) * Q τ + δA τ * (-zetaTilde * (A τ - A_star τ))
  have hδA : ContinuousOn δA (Icc 0 T_tau) := htraj'.2.1.sub hA_cont
  have hprodd : ContinuousOn prod_d (Icc 0 T_tau) := ((continuousOn_const.mul
    (hu'.sub hu_cont)).mul hQ_cont).add (hδA.mul (continuousOn_const.mul (hA_cont.sub hAs)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (hδA.mul hQ_cont)
    (fun τ hτ ↦ by
      have htI := Ioo_subset_Icc_self hτ; have hn := Icc_mem_nhds hτ.1 hτ.2
      convert (((htraj'.2.2 τ htI).sub (hA_deriv τ htI)).hasDerivAt hn).mul
        ((hQ_deriv τ htI).hasDerivAt hn) using 1
      simp only [prod_d, δA, δu, u, Pi.sub_apply]
      linear_combination Q τ ^ 2 * Real.mul_self_sqrt hbeta)
    (hprodd.intervalIntegrable_of_Icc hT)
  rw [Pi.mul_apply, Pi.mul_apply, show δA 0 * Q 0 = 0 by simp [δA, htraj'.1, hA0], sub_zero,
    hQ_term] at hftc
  have hibp : ∫ τ in (0 : ℝ)..T_tau, (-(zetaTilde * (A τ - A_star τ) * δA τ) - u τ * δu τ) =
      chiTilde * (A T_tau - A_star T_tau) * δA T_tau := by
    rw [intervalIntegral.integral_congr (g := prod_d) fun _ _ ↦ by dsimp only [prod_d, u]; ring,
      hftc]; ring
  have h1 : IntervalIntegrable (fun τ ↦ zetaTilde * (A' τ - A_star τ) ^ 2 + u' τ ^ 2)
      volume 0 T_tau := ((continuousOn_const.mul ((htraj'.2.1.sub hAs).pow 2)).add
    (hu'.pow 2)).intervalIntegrable_of_Icc hT
  have h2 : IntervalIntegrable (fun τ ↦ zetaTilde * (A τ - A_star τ) ^ 2 + u τ ^ 2)
      volume 0 T_tau := ((continuousOn_const.mul ((hA_cont.sub hAs).pow 2)).add
    (hu_cont.pow 2)).intervalIntegrable_of_Icc hT
  have h3 : IntervalIntegrable (fun τ ↦ -2 * (-(zetaTilde * (A τ - A_star τ) * δA τ) - u τ * δu
      τ)) volume 0 T_tau := (continuousOn_const.mul (((continuousOn_const.mul (hA_cont.sub
        hAs)).mul hδA).neg.sub (hu_cont.mul (hu'.sub hu_cont)))).intervalIntegrable_of_Icc hT
  have h4 : IntervalIntegrable (fun τ ↦ zetaTilde * δA τ ^ 2 + δu τ ^ 2) volume 0 T_tau :=
    ((continuousOn_const.mul (hδA.pow 2)).add ((hu'.sub hu_cont).pow 2)).intervalIntegrable_of_Icc
      hT
  have hint_diff : (∫ τ in (0 : ℝ)..T_tau, (zetaTilde * (A' τ - A_star τ) ^ 2 + u' τ ^ 2)) -
      (∫ τ in (0 : ℝ)..T_tau, (zetaTilde * (A τ - A_star τ) ^ 2 + u τ ^ 2)) = -2 * (∫ τ in
        (0 : ℝ)..T_tau, (-(zetaTilde * (A τ - A_star τ) * δA τ) - u τ * δu τ)) + ∫ τ in
        (0 : ℝ)..T_tau, (zetaTilde * δA τ ^ 2 + δu τ ^ 2) := by
    rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_const_mul (-2),
      ← intervalIntegral.integral_add h3 h4]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [δA, δu]; ring
  rw [intermediateReducedBolza_apply, intermediateReducedBolza_apply,
    intermediateReducedBolza_apply]; simp only [sub_zero] at hint_diff ⊢
  have hterm : (chiTilde / 2 : ℝ) * (A' T_tau - A_star T_tau) ^ 2 - (chiTilde / 2 : ℝ) *
      (A T_tau - A_star T_tau) ^ 2 = chiTilde * (A T_tau - A_star T_tau) * δA T_tau +
      (chiTilde / 2 : ℝ) * δA T_tau ^ 2 := by dsimp only [δA]; ring
  linear_combination (1 / 2 : ℝ) * hint_diff + hterm - hibp

/-- **Global optimality for the 1D driftless LQR problem**: any solution `(A, Q)` of Eqs.
(117)–(118) with `Q(T_τ) = χ̃ (A(T_τ) - A*(T_τ))` minimizes `intermediateReducedBolza`. -/
theorem intermediate_reduced_bolza_optimality {A_star : ℝ → ℝ}
    {beta_c chiTilde zetaTilde T_tau A₀} (hbeta : 0 ≤ beta_c) (hchi : 0 ≤ chiTilde)
    (hzeta : 0 ≤ zetaTilde) (hT : 0 ≤ T_tau) (hAs : ContinuousOn A_star (Icc 0 T_tau))
    {A Q A' u' : ℝ → ℝ} (hA0 : A 0 = A₀) (hA_cont : ContinuousOn A (Icc 0 T_tau))
    (hQ_cont : ContinuousOn Q (Icc 0 T_tau)) (hA_deriv : ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt A
      (-beta_c * Q τ) (Icc 0 T_tau) τ) (hQ_deriv : ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt Q
      (-zetaTilde * (A τ - A_star τ)) (Icc 0 T_tau) τ) (hQ_term : Q T_tau = chiTilde * (A T_tau -
      A_star T_tau)) (htraj' : IsIntermediateReducedTrajectory beta_c T_tau A₀ A' u')
    (hu' : ContinuousOn u' (Icc 0 T_tau)) :
    intermediateReducedBolza A_star chiTilde zetaTilde T_tau A
        (fun τ ↦ -(Real.sqrt beta_c * Q τ)) ≤
      intermediateReducedBolza A_star chiTilde zetaTilde T_tau A' u' := by
  have hgap := intermediateReducedBolza_sub_eq hbeta hT hAs hA0 hA_cont hQ_cont hA_deriv hQ_deriv
    hQ_term htraj' hu'
  have hnn : 0 ≤ intermediateReducedBolza (fun _ ↦ 0) chiTilde zetaTilde T_tau
      (fun τ ↦ A' τ - A τ) (fun τ ↦ u' τ - (-(Real.sqrt beta_c * Q τ))) := by
    rw [intermediateReducedBolza_apply]; exact add_nonneg (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ by positivity))
      (mul_nonneg (div_nonneg hchi (by norm_num)) (sq_nonneg _))
  linarith

/-- **Uniqueness of the 1D driftless LQR optimizer** on `[0, T_τ]` (`T_τ > 0`). -/
theorem intermediate_reduced_bolza_unique {A_star : ℝ → ℝ} {beta_c chiTilde zetaTilde T_tau A₀}
    (hbeta : 0 ≤ beta_c) (hchi : 0 ≤ chiTilde) (hzeta : 0 ≤ zetaTilde) (hT : 0 < T_tau)
    (hAs : ContinuousOn A_star (Icc 0 T_tau)) {A Q A' u' : ℝ → ℝ} (hA0 : A 0 = A₀)
    (hA_cont : ContinuousOn A (Icc 0 T_tau)) (hQ_cont : ContinuousOn Q (Icc 0 T_tau))
    (hA_deriv : ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt A (-beta_c * Q τ) (Icc 0 T_tau) τ)
    (hQ_deriv : ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt Q (-zetaTilde * (A τ - A_star τ))
      (Icc 0 T_tau) τ) (hQ_term : Q T_tau = chiTilde * (A T_tau - A_star T_tau))
    (htraj' : IsIntermediateReducedTrajectory beta_c T_tau A₀ A' u')
    (hu' : ContinuousOn u' (Icc 0 T_tau))
    (hopt : intermediateReducedBolza A_star chiTilde zetaTilde T_tau A' u' ≤
      intermediateReducedBolza A_star chiTilde zetaTilde T_tau A
        (fun τ ↦ -(Real.sqrt beta_c * Q τ))) :
    (∀ τ ∈ Icc 0 T_tau, u' τ = -(Real.sqrt beta_c * Q τ)) ∧
      (∀ τ ∈ Icc 0 T_tau, A' τ = A τ) := by
  let u := fun τ ↦ -(Real.sqrt beta_c * Q τ)
  have hle := intermediate_reduced_bolza_optimality hbeta hchi hzeta hT.le hAs hA0 hA_cont hQ_cont
    hA_deriv hQ_deriv hQ_term htraj' hu'
  have hgap := intermediateReducedBolza_sub_eq hbeta hT.le hAs hA0 hA_cont hQ_cont hA_deriv
    hQ_deriv hQ_term htraj' hu'
  have hzero : intermediateReducedBolza (fun _ ↦ 0) chiTilde zetaTilde T_tau
      (fun τ ↦ A' τ - A τ) (fun τ ↦ u' τ - u τ) = 0 := by linarith
  rw [intermediateReducedBolza_apply] at hzero; simp only [sub_zero] at hzero
  rw [isIntermediateReducedTrajectory_iff] at htraj'
  have hf_cont : ContinuousOn (fun τ ↦ zetaTilde * (A' τ - A τ) ^ 2 + (u' τ - u τ) ^ 2)
      (Icc 0 T_tau) := (continuousOn_const.mul ((htraj'.2.1.sub hA_cont).pow 2)).add
    ((hu'.sub (continuousOn_const.mul hQ_cont).neg).pow 2)
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..T_tau, (zetaTilde * (A' τ - A τ) ^ 2 + (u' τ - u τ) ^ 2) :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ by positivity
  have hterm_nn : 0 ≤ (chiTilde / 2 : ℝ) * (A' T_tau - A T_tau) ^ 2 := by positivity
  have hf_zero := continuousOn_eq_zero_of_intervalIntegral_eq_zero hT hf_cont
    (fun _ _ ↦ by positivity) (by linarith)
  have hu_eq : ∀ τ ∈ Icc 0 T_tau, u' τ = u τ := fun τ hτ ↦ by
    have h1 : 0 ≤ zetaTilde * (A' τ - A τ) ^ 2 := by positivity
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [hf_zero τ hτ])
      (sq_nonneg _)))
  refine ⟨hu_eq, fun τ hτ ↦ sub_eq_zero.mp ?_⟩
  rw [← show A' 0 - A 0 = 0 by simp [htraj'.1, hA0]]
  exact const_of_hasDerivAt_zero hτ.1 ((htraj'.2.1.sub hA_cont).mono (Icc_subset_Icc_right hτ.2))
    fun s hs ↦ by
      have hsI : s ∈ Icc 0 T_tau := ⟨hs.1.le, hs.2.le.trans hτ.2⟩
      convert ((htraj'.2.2 s hsI).sub (hA_deriv s hsI)).hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2, hτ.2])) using 1
      rw [hu_eq s hsI]; dsimp only [u]; linear_combination Q s * Real.mul_self_sqrt hbeta

/-! ### 4. Scalar Riccati ODE and Closed-Form `tanh`/`artanh` Feedback (Eqs. 129–137) -/

/-- `Pi` solves the backward scalar Riccati ODE (Eq. 129) `-dΠ/dτ = ζ̃ - β_c Π²` on `[0, T_τ]`
with terminal condition `Π(T_τ) = χ̃`. -/
def IsScalarRiccatiSol (beta_c zetaTilde chiTilde T_tau : ℝ) (Pi : ℝ → ℝ) : Prop :=
  Pi T_tau = chiTilde ∧ ContinuousOn Pi (Icc 0 T_tau) ∧
    ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt Pi (-(zetaTilde - beta_c * Pi τ ^ 2)) (Icc 0 T_tau) τ
lemma isScalarRiccatiSol_def (beta_c zetaTilde chiTilde T_tau Pi) :
    IsScalarRiccatiSol beta_c zetaTilde chiTilde T_tau Pi = (Pi T_tau = chiTilde ∧ ContinuousOn Pi
      (Icc 0 T_tau) ∧ ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt Pi
        (-(zetaTilde - beta_c * Pi τ ^ 2)) (Icc 0 T_tau) τ) := by rfl
@[simp, grind =] lemma isScalarRiccatiSol_iff {beta_c zetaTilde chiTilde T_tau Pi} :
    IsScalarRiccatiSol beta_c zetaTilde chiTilde T_tau Pi ↔ (Pi T_tau = chiTilde ∧ ContinuousOn Pi
      (Icc 0 T_tau) ∧ ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt Pi
        (-(zetaTilde - beta_c * Pi τ ^ 2)) (Icc 0 T_tau) τ) := by rfl

/-- Explicit `tanh`/`artanh` scalar Riccati feedback gain Eq. (133):
`Π(τ) = -√(ζ̃ / β_c) * tanh(√(ζ̃ β_c) (τ - T_τ) - artanh(χ̃ √(β_c / ζ̃)))`. -/
noncomputable def intermediateFeedbackPi (beta_c zetaTilde chiTilde T_tau τ : ℝ) : ℝ :=
  -Real.sqrt (zetaTilde / beta_c) * Real.tanh (Real.sqrt (zetaTilde * beta_c) * (τ - T_tau) -
    Real.artanh (chiTilde * Real.sqrt (beta_c / zetaTilde)))
lemma intermediateFeedbackPi_def (beta_c zetaTilde chiTilde T_tau) :
    intermediateFeedbackPi beta_c zetaTilde chiTilde T_tau = fun τ ↦ -Real.sqrt (zetaTilde /
      beta_c) * Real.tanh (Real.sqrt (zetaTilde * beta_c) * (τ - T_tau) -
        Real.artanh (chiTilde * Real.sqrt (beta_c / zetaTilde))) := by rfl
@[simp, grind =] lemma intermediateFeedbackPi_apply (beta_c zetaTilde chiTilde T_tau τ) :
    intermediateFeedbackPi beta_c zetaTilde chiTilde T_tau τ = -Real.sqrt (zetaTilde / beta_c) *
      Real.tanh (Real.sqrt (zetaTilde * beta_c) * (τ - T_tau) -
        Real.artanh (chiTilde * Real.sqrt (beta_c / zetaTilde))) := by rfl

/-- Intermediate-regime feedback control law Eq. (137):
`u^(2)(τ) = -Π(τ) (B₀† w_c) (w_c · c₁ - v_c · c₁*(τ))`. -/
noncomputable def intermediateFeedbackControl (r : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) (v_c w_c : EuclideanSpace ℝ (Fin n))
    (c_star₁ : ℝ → EuclideanSpace ℝ (Fin n)) (beta_c zetaTilde chiTilde T_tau τ : ℝ)
    (c₁ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  -(intermediateFeedbackPi beta_c zetaTilde chiTilde T_tau τ *
    (inner ℝ w_c c₁ - inner ℝ v_c (c_star₁ τ))) • ((controlJacobianAtOrigin r).adjoint w_c)
lemma intermediateFeedbackControl_def (r v_c w_c c_star₁ beta_c zetaTilde chiTilde T_tau) :
    intermediateFeedbackControl (n := n) (m := m) r v_c w_c c_star₁ beta_c zetaTilde chiTilde
      T_tau = fun τ c₁ ↦ -(intermediateFeedbackPi beta_c zetaTilde chiTilde T_tau τ *
        (inner ℝ w_c c₁ - inner ℝ v_c (c_star₁ τ))) •
        ((controlJacobianAtOrigin r).adjoint w_c) := by rfl
@[simp, grind =] lemma intermediateFeedbackControl_apply
    (r v_c w_c c_star₁ beta_c zetaTilde chiTilde T_tau τ c₁) :
    intermediateFeedbackControl (n := n) (m := m) r v_c w_c c_star₁ beta_c zetaTilde chiTilde
      T_tau τ c₁ = -(intermediateFeedbackPi beta_c zetaTilde chiTilde T_tau τ *
        (inner ℝ w_c c₁ - inner ℝ v_c (c_star₁ τ))) •
        ((controlJacobianAtOrigin r).adjoint w_c) := by rfl

/-- On `c₁ = A • v_c` with `inner ℝ w_c v_c = 1`, `intermediateFeedbackControl` equals
`-B₀† (Q • w_c)` for `Q = Π(τ) (A - A*)`. -/
theorem intermediateFeedbackControl_eq_neg_adjoint (r : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hwv : inner ℝ w_c v_c = 1) (c_star₁ : ℝ → EuclideanSpace ℝ (Fin n))
    (beta_c zetaTilde chiTilde T_tau τ A : ℝ) :
    intermediateFeedbackControl r v_c w_c c_star₁ beta_c zetaTilde chiTilde T_tau τ (A • v_c) =
      -((controlJacobianAtOrigin r).adjoint ((intermediateFeedbackPi beta_c zetaTilde chiTilde
        T_tau τ * (A - inner ℝ v_c (c_star₁ τ))) • w_c)) := by
  rw [intermediateFeedbackControl_apply, inner_smul_right, hwv, mul_one, map_smul, neg_smul]

/-- Pointwise derivative of `intermediateFeedbackPi`: for `0 < β_c` and `0 < ζ̃`,
`dΠ/dτ = -(ζ̃ - β_c Π(τ)²)` everywhere on `ℝ`. -/
theorem hasDerivAt_intermediateFeedbackPi {beta_c zetaTilde : ℝ} (hbeta : 0 < beta_c)
    (hzeta : 0 < zetaTilde) (chiTilde T_tau τ : ℝ) :
    HasDerivAt (intermediateFeedbackPi beta_c zetaTilde chiTilde T_tau) (-(zetaTilde - beta_c *
      intermediateFeedbackPi beta_c zetaTilde chiTilde T_tau τ ^ 2)) τ := by
  let omega := Real.sqrt (zetaTilde * beta_c); let amp := Real.sqrt (zetaTilde / beta_c)
  let th : ℝ → ℝ := fun t ↦
    omega * (t - T_tau) - Real.artanh (chiTilde * Real.sqrt (beta_c / zetaTilde))
  have hth : HasDerivAt th omega τ := by
    convert (((hasDerivAt_id' τ).sub_const T_tau).const_mul omega).sub_const _ using 1; ring
  refine ((((Real.hasDerivAt_tanh (th τ)).comp τ hth).const_mul (-amp)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (intermediateFeedbackPi_apply beta_c zetaTilde chiTilde T_tau
      t).symm)).congr_deriv ?_
  have h_ao : amp * omega = zetaTilde := by
    dsimp only [amp, omega]; rw [← Real.sqrt_mul (div_pos hzeta hbeta).le, show (zetaTilde / beta_c)
      * (zetaTilde * beta_c) = zetaTilde ^ 2 by field_simp [hbeta.ne'], Real.sqrt_sq hzeta.le]
  have h_as : beta_c * amp ^ 2 = zetaTilde := by
    dsimp only [amp]; rw [Real.sq_sqrt (div_pos hzeta hbeta).le]; field_simp [hbeta.ne']
  rw [← Real.one_sub_tanh_sq (th τ), intermediateFeedbackPi_apply]
  change -amp * ((1 - Real.tanh (th τ) ^ 2) * omega) =
    -(zetaTilde - beta_c * (-amp * Real.tanh (th τ)) ^ 2)
  linear_combination -(1 - Real.tanh (th τ) ^ 2) * h_ao - Real.tanh (th τ) ^ 2 * h_as

/-- **`intermediateFeedbackPi` solves `IsScalarRiccatiSol`** (Eqs. 129, 133) under `0 < β_c`,
`0 < ζ̃`, and the domain guard `|χ̃ * √(β_c / ζ̃)| < 1` preventing `Real.artanh` totalization. -/
theorem isScalarRiccatiSol_intermediateFeedbackPi {beta_c zetaTilde chiTilde : ℝ}
    (hbeta : 0 < beta_c) (hzeta : 0 < zetaTilde)
    (hguard : |chiTilde * Real.sqrt (beta_c / zetaTilde)| < 1) (T_tau : ℝ) :
    IsScalarRiccatiSol beta_c zetaTilde chiTilde T_tau
      (intermediateFeedbackPi beta_c zetaTilde chiTilde T_tau) := by
  have hinv : Real.sqrt (zetaTilde / beta_c) * Real.sqrt (beta_c / zetaTilde) = 1 := by
    rw [← Real.sqrt_mul (div_pos hzeta hbeta).le, show (zetaTilde / beta_c) * (beta_c / zetaTilde)
      = 1 by field_simp [hbeta.ne', hzeta.ne'], Real.sqrt_one]
  rw [isScalarRiccatiSol_iff]; refine ⟨?_, fun τ _ ↦ (hasDerivAt_intermediateFeedbackPi hbeta
    hzeta chiTilde T_tau τ).continuousAt.continuousWithinAt, fun τ _ ↦
      (hasDerivAt_intermediateFeedbackPi hbeta hzeta chiTilde T_tau τ).hasDerivWithinAt⟩
  rw [intermediateFeedbackPi_apply, sub_self, mul_zero, zero_sub, Real.tanh_neg,
    Real.tanh_artanh (abs_lt.mp hguard)]; linear_combination chiTilde * hinv

/-- **General closed-loop linear synthesis theorem**: if `Π` solves `IsScalarRiccatiSol` on
`[0, T_τ]` (`T_τ ≥ 0`), `Q(τ) = Π(τ) (A(τ) - A*)`, and `dA/dτ = -β_c Q(τ)`, then `(A, Q)` solves
Eqs. (117)–(118) with terminal transversality `Q(T_τ) = χ̃ (A(T_τ) - A*)`. -/
theorem intermediate_riccati_linear_synthesis {beta_c zetaTilde chiTilde T_tau A_star : ℝ}
    (hT : 0 ≤ T_tau) {Pi A Q : ℝ → ℝ} (hPi : IsScalarRiccatiSol beta_c zetaTilde chiTilde T_tau Pi)
    (hA_cont : ContinuousOn A (Icc 0 T_tau))
    (hA_deriv : ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt A (-beta_c * Q τ) (Icc 0 T_tau) τ)
    (hQ_eq : ∀ τ ∈ Icc 0 T_tau, Q τ = Pi τ * (A τ - A_star)) :
    ContinuousOn Q (Icc 0 T_tau) ∧ (∀ τ ∈ Icc 0 T_tau,
        HasDerivWithinAt Q (-zetaTilde * (A τ - A_star)) (Icc 0 T_tau) τ) ∧
      Q T_tau = chiTilde * (A T_tau - A_star) := by
  rw [isScalarRiccatiSol_iff] at hPi; rcases hPi with ⟨hPi_T, hPi_cont, hPi_deriv⟩
  refine ⟨(hPi_cont.mul (hA_cont.sub continuousOn_const)).congr fun τ hτ ↦ hQ_eq τ hτ,
    fun τ hτ ↦ (((hPi_deriv τ hτ).mul ((hA_deriv τ hτ).sub_const A_star)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun s hs ↦ hQ_eq s hs) (hQ_eq τ hτ)).congr_deriv
      (by rw [hQ_eq τ hτ]; ring), by rw [hQ_eq T_tau (right_mem_Icc.mpr hT), hPi_T]⟩

/-- **Closed-loop global LQR optimality via scalar Riccati synthesis**. -/
theorem intermediate_riccati_synthesis_optimal {beta_c zetaTilde chiTilde T_tau A₀ A_star : ℝ}
    (hbeta : 0 ≤ beta_c) (hchi : 0 ≤ chiTilde) (hzeta : 0 ≤ zetaTilde) (hT : 0 ≤ T_tau)
    {Pi A Q A' u' : ℝ → ℝ} (hPi : IsScalarRiccatiSol beta_c zetaTilde chiTilde T_tau Pi)
    (hA0 : A 0 = A₀) (hA_cont : ContinuousOn A (Icc 0 T_tau))
    (hA_deriv : ∀ τ ∈ Icc 0 T_tau, HasDerivWithinAt A (-beta_c * Q τ) (Icc 0 T_tau) τ)
    (hQ_eq : ∀ τ ∈ Icc 0 T_tau, Q τ = Pi τ * (A τ - A_star))
    (htraj' : IsIntermediateReducedTrajectory beta_c T_tau A₀ A' u')
    (hu' : ContinuousOn u' (Icc 0 T_tau)) :
    intermediateReducedBolza (fun _ ↦ A_star) chiTilde zetaTilde T_tau A
        (fun τ ↦ -(Real.sqrt beta_c * Q τ)) ≤
      intermediateReducedBolza (fun _ ↦ A_star) chiTilde zetaTilde T_tau A' u' := by
  obtain ⟨hQ_c, hQ_d, hQ_T⟩ := intermediate_riccati_linear_synthesis hT hPi hA_cont hA_deriv hQ_eq
  exact intermediate_reduced_bolza_optimality hbeta hchi hzeta hT continuousOn_const hA0 hA_cont
    hQ_c hA_deriv hQ_d hQ_T htraj' hu'

/-- Physical-time decay rate `ω_phys = √(ζ β_c) = ε^{1/2} √(ζ̃ β_c)` under `ζ = ε ζ̃`. -/
theorem intermediate_physical_decay_rate {eps zetaTilde beta_c : ℝ} (heps : 0 ≤ eps) :
    Real.sqrt ((eps * zetaTilde) * beta_c) = Real.sqrt eps * Real.sqrt (zetaTilde * beta_c) := by
  rw [mul_assoc, Real.sqrt_mul heps]

/-- Scale invariance of `χ √(β_c / ζ) = χ̃ √(β_c / ζ̃)` and boundary-layer exponent under
`χ = √ε χ̃`, `ζ = ε ζ̃`. -/
theorem intermediate_feedback_scale_invariance {eps beta_c zetaTilde chiTilde t T : ℝ}
    (heps : 0 < eps) :
    (Real.sqrt eps * chiTilde) * Real.sqrt (beta_c / (eps * zetaTilde)) =
        chiTilde * Real.sqrt (beta_c / zetaTilde) ∧
      Real.sqrt (zetaTilde * beta_c) * (Real.sqrt eps * t - Real.sqrt eps * T) =
        Real.sqrt ((eps * zetaTilde) * beta_c) * (t - T) := by
  refine ⟨?_, by rw [intermediate_physical_decay_rate heps.le]; ring⟩
  rw [show beta_c / (eps * zetaTilde) = eps⁻¹ * (beta_c / zetaTilde) by ring,
    Real.sqrt_mul (inv_nonneg.mpr heps.le), Real.sqrt_inv]
  field_simp [(Real.sqrt_pos.mpr heps).ne']

/-! ### 5. Stable-Mode Slaving (Eqs. 149, 153) -/

/-- Parameter-forcing modal projection `ρ_s = w_s^i r^i_ε` (line 155). -/
noncomputable def intRhoS (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ →
    EuclideanSpace ℝ (Fin n)) (w_s : Fin n → ℂ) : ℂ :=
  w_s ⬝ᵥ fun i ↦ (paramDerivAtOrigin r i : ℂ)
lemma intRhoS_def (r w_s) :
    intRhoS (n := n) (m := m) r w_s = w_s ⬝ᵥ fun i ↦ (paramDerivAtOrigin r i : ℂ) := by rfl
@[simp, grind =] lemma intRhoS_apply (r w_s) :
    intRhoS (n := n) (m := m) r w_s = w_s ⬝ᵥ fun i ↦ (paramDerivAtOrigin r i : ℂ) := by rfl

/-- Critical-to-stable quadratic coupling `η_{sc} = w_s^m r^m_{jk} v_c^j v_c^k` (line 155). -/
noncomputable def intEtaSC (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ →
    EuclideanSpace ℝ (Fin n)) (v_c : EuclideanSpace ℝ (Fin n)) (w_s : Fin n → ℂ) : ℂ :=
  w_s ⬝ᵥ fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ)
lemma intEtaSC_def (r v_c w_s) : intEtaSC (n := n) (m := m) r v_c w_s =
    w_s ⬝ᵥ fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ) := by rfl
@[simp, grind =] lemma intEtaSC_apply (r v_c w_s) : intEtaSC (n := n) (m := m) r v_c w_s =
    w_s ⬝ᵥ fun i ↦ (secondStateDerivAtOrigin r v_c v_c i : ℂ) := by rfl

/-- Stable-to-critical quadratic costate coupling `η_{cs} = w_c^m r^m_{ij} v_s^i v_c^j` (155). -/
noncomputable def intEtaCS (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ →
    EuclideanSpace ℝ (Fin n)) (v_c w_c : EuclideanSpace ℝ (Fin n)) (v_s : Fin n → ℂ) : ℂ :=
  (fun i ↦ (w_c i : ℂ)) ⬝ᵥ complexApplyCLM (secondStateDerivAtOrigin r v_c) v_s
lemma intEtaCS_def (r v_c w_c v_s) : intEtaCS (n := n) (m := m) r v_c w_c v_s =
    (fun i ↦ (w_c i : ℂ)) ⬝ᵥ complexApplyCLM (secondStateDerivAtOrigin r v_c) v_s := by rfl
@[simp, grind =] lemma intEtaCS_apply (r v_c w_c v_s) : intEtaCS (n := n) (m := m) r v_c w_c v_s =
    (fun i ↦ (w_c i : ℂ)) ⬝ᵥ complexApplyCLM (secondStateDerivAtOrigin r v_c) v_s := by rfl

/-- Critical-to-stable control Gramian coupling `β_s = w_s^m r^m_α r^n_α w_c^n` (line 155). -/
noncomputable def intBetaS (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ →
    EuclideanSpace ℝ (Fin n)) (w_c : EuclideanSpace ℝ (Fin n)) (w_s : Fin n → ℂ) : ℂ :=
  w_s ⬝ᵥ fun i ↦ (controlJacobianAtOrigin r ((controlJacobianAtOrigin r).adjoint w_c) i : ℂ)
lemma intBetaS_def (r w_c w_s) : intBetaS (n := n) (m := m) r w_c w_s = w_s ⬝ᵥ fun i ↦
    (controlJacobianAtOrigin r ((controlJacobianAtOrigin r).adjoint w_c) i : ℂ) := by rfl
@[simp, grind =] lemma intBetaS_apply (r w_c w_s) : intBetaS (n := n) (m := m) r w_c w_s =
    w_s ⬝ᵥ fun i ↦
      (controlJacobianAtOrigin r ((controlJacobianAtOrigin r).adjoint w_c) i : ℂ) := by rfl

/-- Sum representation `β_s = ∑ α, (w_s · B₀ e_α) * (w_c · B₀ e_α)`. -/
theorem intBetaS_eq_sum (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ →
    EuclideanSpace ℝ (Fin n)) (w_c : EuclideanSpace ℝ (Fin n)) (w_s : Fin n → ℂ) :
    intBetaS r w_c w_s = ∑ α : Fin m, (w_s ⬝ᵥ fun i ↦ (controlJacobianAtOrigin r
      (EuclideanSpace.basisFun (Fin m) ℝ α) i : ℂ)) * (inner ℝ w_c (controlJacobianAtOrigin r
        (EuclideanSpace.basisFun (Fin m) ℝ α)) : ℂ) := by
  have hB : (controlJacobianAtOrigin r).adjoint w_c = ∑ α : Fin m, inner ℝ w_c
      (controlJacobianAtOrigin r (EuclideanSpace.basisFun (Fin m) ℝ α)) •
        EuclideanSpace.basisFun (Fin m) ℝ α := by
    ext α; rw [show ((controlJacobianAtOrigin r).adjoint w_c) α = inner ℝ (EuclideanSpace.basisFun
      (Fin m) ℝ α) ((controlJacobianAtOrigin r).adjoint w_c) by simp [EuclideanSpace.basisFun_apply,
        PiLp.inner_apply], ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [intBetaS_apply, hB, map_sum]; simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul,
    PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, dotProduct,
    Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_ofReal_complexApplyCLM
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (w_c : EuclideanSpace ℝ (Fin n)) (v_s : Fin n → ℂ) :
    (fun i ↦ (L.adjoint w_c i : ℂ)) ⬝ᵥ v_s = (fun i ↦ (w_c i : ℂ)) ⬝ᵥ complexApplyCLM L v_s := by
  let vRe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (v_s j).re
  let vIm : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (v_s j).im
  have hin (a b : EuclideanSpace ℝ (Fin n)) : (fun i ↦ (a i : ℂ)) ⬝ᵥ (fun i ↦ (b i : ℂ)) =
      (inner ℝ a b : ℂ) := by simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    dotProduct, mul_comm, Complex.ofReal_sum, Complex.ofReal_mul]
  conv_lhs => rw [show v_s = (fun j ↦ (vRe j : ℂ)) + Complex.I • (fun j ↦ (vIm j : ℂ)) from
    funext fun j ↦ Complex.ext (by simp [vRe]) (by simp [vIm])]
  rw [show complexApplyCLM L v_s = (fun i ↦ (L vRe i : ℂ)) + Complex.I • (fun i ↦ (L vIm i : ℂ))
    from rfl, dotProduct_add, dotProduct_smul, smul_eq_mul, hin, hin,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hin, hin]

/-- **Stable-mode slaving Eqs. (149) and (153)**: in a biorthogonal eigenbasis `(λ, v, w)` for
`jacobianAtOrigin r` with `v 0 = v_c`, `w 0 = w_c`, the $O(\varepsilon)$ equations fix stable
modes `a_s = w_s · c₂`, `q_s = q₂ · v_s` (`s ≠ 0`, `λ_s ≠ 0`) algebraically in `(A, Q, A*_s)`. -/
theorem intermediate_stable_mode_slaving [NeZero n] {r v_c w_c} (hwv : inner ℝ w_c v_c = 1)
    {lam : Fin n → ℂ} {v w : Fin n → Fin n → ℂ}
    (hbio : IsBiorthogonalEigenpairs (jacobianAtOrigin (m := m) r) lam v w)
    (hv0 : v 0 = fun i ↦ (v_c i : ℂ)) (hw0 : w 0 = fun i ↦ (w_c i : ℂ))
    {zetaTilde τ : ℝ} {A Q : ℝ → ℝ} {c₁ q₁ dc₁ dq₁ c_star₁ u₂} {c₂ q₂ : EuclideanSpace ℝ (Fin n)}
    (hc₁ : ∀ t, c₁ t = A t • v_c) (hq₁ : ∀ t, q₁ t = Q t • w_c)
    (hc₁_d : HasDerivAt c₁ dc₁ τ) (hq₁_d : HasDerivAt q₁ dq₁ τ)
    (hdc : dc₁ = WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂) + controlJacobianAtOrigin
      r u₂ + (1 / 2 : ℝ) • secondStateDerivAtOrigin r (c₁ τ) (c₁ τ) + paramDerivAtOrigin r)
    (hdq : dq₁ = -(zetaTilde • (c₁ τ - c_star₁)) - WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ*
      jacobianAtOrigin r) - (secondStateDerivAtOrigin r (c₁ τ)).adjoint (q₁ τ))
    (hu2 : u₂ = -(controlJacobianAtOrigin r).adjoint (q₁ τ)) :
    ((fun i ↦ (c₂ i : ℂ)) = ∑ k : Fin n, (w k ⬝ᵥ fun i ↦ (c₂ i : ℂ)) • v k) ∧
    ((fun i ↦ (q₂ i : ℂ)) = ∑ k : Fin n, ((fun i ↦ (q₂ i : ℂ)) ⬝ᵥ v k) • w k) ∧
    ∀ s : Fin n, s ≠ 0 → lam s ≠ 0 →
      let a_s : ℂ := w s ⬝ᵥ fun i ↦ (c₂ i : ℂ); let q_s : ℂ := (fun i ↦ (q₂ i : ℂ)) ⬝ᵥ v s
      let A_star_s : ℂ := v s ⬝ᵥ fun i ↦ (c_star₁ i : ℂ)
      a_s = (-(A τ : ℂ) ^ 2 / 2 * intEtaSC r v_c (w s) - intRhoS r (w s) +
          intBetaS r w_c (w s) * (Q τ : ℂ)) / lam s ∧
        q_s = ((zetaTilde : ℂ) * (A_star_s - (A τ : ℂ) * (v s ⬝ᵥ v 0)) -
          intEtaCS r v_c w_c (v s) * (A τ : ℂ) * (Q τ : ℂ)) / lam s := by
  rw [isBiorthogonalEigenpairs_iff] at hbio
  refine ⟨(spectral_expansion_of_biorthogonal hbio.2.1 _).1,
    (spectral_expansion_of_biorthogonal hbio.2.1 _).2, fun s hs hlam_s ↦ ?_⟩
  obtain ⟨_, _, hdc_v, hdq_v⟩ := critical_mode_deriv_decomp hwv hc₁ hq₁ hc₁_d hq₁_d
  let toC : EuclideanSpace ℝ (Fin n) → Fin n → ℂ := fun z i ↦ (z i : ℂ)
  have hc_add (a b) : toC (a + b) = toC a + toC b := funext fun _ ↦ Complex.ofReal_add _ _
  have hc_sub (a b) : toC (a - b) = toC a - toC b := funext fun _ ↦ Complex.ofReal_sub _ _
  have hc_neg (a) : toC (-a) = -toC a := funext fun _ ↦ Complex.ofReal_neg _
  have hc_smul (c : ℝ) (a : EuclideanSpace ℝ (Fin n)) : toC (c • a) = (c : ℂ) • toC a :=
    funext fun _ ↦ Complex.ofReal_mul _ _
  constructor
  · have hp := congrArg (fun z ↦ w s ⬝ᵥ toC z) hdc
    rw [hc₁ τ, show secondStateDerivAtOrigin r (A τ • v_c) (A τ • v_c) = (A τ * A τ) •
      secondStateDerivAtOrigin r v_c v_c by simp [smul_smul], smul_smul, hu2, hq₁ τ, map_neg,
      map_smul, map_smul] at hp
    simp only [hc_add, hc_neg, hc_smul, dotProduct_add, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] at hp
    have hl : w s ⬝ᵥ toC dc₁ = 0 := by
      rw [show toC dc₁ = (inner ℝ w_c dc₁ : ℂ) • v 0 from funext fun i ↦ by
        have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hdc_v
        simp only [PiLp.smul_apply, smul_eq_mul] at hi; simp [toC, hv0, hi], dotProduct_smul,
        smul_eq_mul, hbio.2.1 s 0, ite_eq_right_iff.mpr fun h ↦ absurd h hs, mul_zero]
    have hA : w s ⬝ᵥ toC (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ WithLp.ofLp c₂)) = lam s * (w s ⬝ᵥ
        toC c₂) := by
      rw [show toC (WithLp.toLp 2 (jacobianAtOrigin r *ᵥ c₂.ofLp)) =
        (jacobianAtOrigin r).map (algebraMap ℝ ℂ) *ᵥ toC c₂ from funext fun _ ↦ by
          simp [toC, Matrix.mulVec, dotProduct, Complex.coe_algebraMap],
        Matrix.dotProduct_mulVec, hbio.2.2.2 s, smul_dotProduct, smul_eq_mul]
    rw [hl, hA, ← intBetaS_apply, ← intEtaSC_apply, ← intRhoS_apply] at hp
    exact eq_div_of_mul_eq hlam_s (by linear_combination -hp)
  · have hp := congrArg (fun z ↦ toC z ⬝ᵥ v s) hdq
    rw [hc₁ τ, hq₁ τ, show (secondStateDerivAtOrigin r (A τ • v_c)).adjoint (Q τ • w_c) =
      (A τ * Q τ) • (secondStateDerivAtOrigin r v_c).adjoint w_c by
        simp [smul_smul, mul_comm (Q τ) (A τ)]] at hp
    simp only [hc_sub, hc_neg, hc_smul, sub_dotProduct, neg_dotProduct, smul_dotProduct,
      smul_eq_mul, Complex.ofReal_mul] at hp
    have hl : toC dq₁ ⬝ᵥ v s = 0 := by
      rw [show toC dq₁ = (inner ℝ v_c dq₁ : ℂ) • w 0 from funext fun i ↦ by
        have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hdq_v
        simp only [PiLp.smul_apply, smul_eq_mul] at hi; simp [toC, hw0, hi], smul_dotProduct,
        smul_eq_mul, hbio.2.1 0 s, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hs, mul_zero]
    have hA : toC (WithLp.toLp 2 (WithLp.ofLp q₂ ᵥ* jacobianAtOrigin r)) ⬝ᵥ v s = lam s *
        (toC q₂ ⬝ᵥ v s) := by
      rw [show toC (WithLp.toLp 2 (q₂.ofLp ᵥ* jacobianAtOrigin r)) = toC q₂ ᵥ*
        (jacobianAtOrigin r).map (algebraMap ℝ ℂ) from funext fun _ ↦ by
          simp [toC, Matrix.vecMul, dotProduct, Complex.coe_algebraMap],
        ← Matrix.dotProduct_mulVec, hbio.2.2.1 s, dotProduct_smul, smul_eq_mul]
    rw [hl, hA, show toC v_c = v 0 from hv0.symm, dotProduct_comm (v 0) (v s), dotProduct_comm
      (toC c_star₁) (v s), dotProduct_ofReal_complexApplyCLM, ← intEtaCS_apply] at hp
    exact eq_div_of_mul_eq hlam_s (by dsimp only; linear_combination hp)

/-! ### 6. Concrete Non-Vacuity Witness (Scalar Riccati + Inverted Saddle + 1D LQR) -/

/-- Explicit nontrivial witness (`β_c = 1, ζ̃ = 4, χ̃ = 1, T_τ = 1, A* = 1`) verifying
`IsScalarRiccatiSol`, Eqs. (117)–(118), terminal transversality `Q(1) = χ̃ (A(1) - A*) ≠ 0`,
Hamiltonian conservation `H ≡ 2`, closed-loop synthesis, and global 1D LQR optimality. -/
theorem intermediate_riccati_saddle_nonvacuity :
    let beta_c : ℝ := 1; let zetaTilde : ℝ := 4; let chiTilde : ℝ := 1
    let T_tau : ℝ := 1; let A_star : ℝ := 1
    let Pi : ℝ → ℝ := intermediateFeedbackPi beta_c zetaTilde chiTilde T_tau
    let c₀ : ℝ := Real.artanh (chiTilde * Real.sqrt (beta_c / zetaTilde))
    let A : ℝ → ℝ := fun τ ↦ A_star + Real.cosh (2 * (τ - T_tau) - c₀)
    let Q : ℝ → ℝ := fun τ ↦ -2 * Real.sinh (2 * (τ - T_tau) - c₀)
    IsScalarRiccatiSol beta_c zetaTilde chiTilde T_tau Pi ∧ (∀ τ : ℝ, HasDerivAt A
      (-beta_c * Q τ) τ ∧ HasDerivAt Q (-zetaTilde * (A τ - A_star)) τ) ∧ (∀ τ : ℝ, Q τ = Pi τ
      * (A τ - A_star)) ∧ (Q T_tau = chiTilde * (A T_tau - A_star) ∧ Q T_tau ≠ 0) ∧ (∀ τ : ℝ,
      intermediateSaddleHam beta_c zetaTilde A_star (A τ) (Q τ) = 2) ∧ (∀ A' u' : ℝ → ℝ,
      IsIntermediateReducedTrajectory beta_c T_tau (A 0) A' u' → ContinuousOn u' (Icc 0 T_tau) →
      intermediateReducedBolza (fun _ ↦ A_star) chiTilde zetaTilde T_tau A (fun τ ↦
        -(Real.sqrt beta_c * Q τ)) ≤ intermediateReducedBolza (fun _ ↦ A_star) chiTilde
          zetaTilde T_tau A' u') := by
  intro beta_c zetaTilde chiTilde T_tau A_star Pi c₀ A Q
  have hs : Real.sqrt (beta_c / zetaTilde) = 1 / 2 := by rw [show beta_c / zetaTilde = (1 / 2) ^ 2
    by norm_num [beta_c, zetaTilde], Real.sqrt_sq (by norm_num)]
  have hg : |chiTilde * Real.sqrt (beta_c / zetaTilde)| < 1 := by rw [hs]; norm_num [chiTilde]
  have hRic := isScalarRiccatiSol_intermediateFeedbackPi (beta_c := beta_c)
    (zetaTilde := zetaTilde) (chiTilde := chiTilde) (by norm_num) (by norm_num) hg T_tau
  have h_ode : ∀ τ : ℝ, HasDerivAt A (-beta_c * Q τ) τ ∧
      HasDerivAt Q (-zetaTilde * (A τ - A_star)) τ := fun τ ↦ by
    have ht : HasDerivAt (fun s ↦ 2 * (s - T_tau) - c₀) 2 τ := by
      convert (((hasDerivAt_id' τ).sub_const T_tau).const_mul 2).sub_const c₀ using 1; ring
    exact ⟨(((Real.hasDerivAt_cosh _).comp τ ht).const_add A_star).congr_deriv (by
      dsimp only [Q, beta_c]; ring), (((Real.hasDerivAt_sinh _).comp τ ht).const_mul
        (-2)).congr_deriv (by dsimp only [A, zetaTilde, A_star]; ring)⟩
  have h_fb : ∀ τ : ℝ, Q τ = Pi τ * (A τ - A_star) := fun τ ↦ by
    have ha : Real.sqrt (zetaTilde / beta_c) = 2 := by rw [show zetaTilde / beta_c = 2 ^ 2 by
      norm_num [zetaTilde, beta_c], Real.sqrt_sq (by norm_num)]
    have ho : Real.sqrt (zetaTilde * beta_c) = 2 := by rw [show zetaTilde * beta_c = 2 ^ 2 by
      norm_num [zetaTilde, beta_c], Real.sqrt_sq (by norm_num)]
    dsimp only [Pi, Q, A, A_star, c₀]; rw [intermediateFeedbackPi_apply, ha, ho,
      add_sub_cancel_left, Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos _).ne']
  refine ⟨hRic, h_ode, h_fb, ⟨hRic.1 ▸ h_fb T_tau, by
    have hc₀ : 0 < c₀ := Real.artanh_pos ⟨by rw [hs]; norm_num [chiTilde], (abs_lt.mp hg).2⟩
    dsimp only [Q]; rw [sub_self, mul_zero, zero_sub, Real.sinh_neg]
    linarith [Real.sinh_pos_iff.mpr hc₀]⟩, fun τ ↦ by
      rw [intermediateSaddleHam_apply]; dsimp only [beta_c, zetaTilde, A_star, A, Q]
      linear_combination 2 * Real.cosh_sq_sub_sinh_sq (2 * (τ - T_tau) - c₀),
    fun A' u' htraj' hu' ↦ intermediate_riccati_synthesis_optimal (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hRic rfl (fun τ _ ↦ (h_ode τ).1.continuousAt.continuousWithinAt)
      (fun τ _ ↦ (h_ode τ).1.hasDerivWithinAt) (fun τ _ ↦ h_fb τ) htraj' hu'⟩

end Papers.arxiv_2607_16188
