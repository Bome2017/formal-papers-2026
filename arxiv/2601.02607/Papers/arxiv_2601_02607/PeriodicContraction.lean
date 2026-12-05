module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.PeriodicGreenOp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Constructive Periodic Orbit Existence, Uniqueness, and $O(1/\omega)$ Bounds

Formalization under standard Lean axioms of the $\Pi$-periodic closed-loop orbit
($\Pi = 2\pi/\omega$) for the split-filter distributed wave-PDE extremum seeking system
(`Papers.arxiv_2601_02607.IsGlobalClosedLoopSplitESC`), establishing constructive existence via
the Banach fixed-point theorem on `greenOrbitOp`, $C^3$ regularity bootstrap, local uniqueness,
and uniform $O(1/\omega)$ state and boundary-estimate bounds (Section 4, repaired
`\eqref{vasco}` and `\eqref{eq:output8}` of Muchave, Coutinho, Oliveira, and Krstić,
`arXiv:2601.02607v1`).

## Main declarations

- `Papers.arxiv_2601_02607.exists_periodic_orbit_core`: constructive existence and uniqueness
  in the unit ball of the $\Pi$-periodic solution $(Z^\Pi, \xi^\Pi)$ via `ContractingWith (1/2)`,
  together with $C^1$ ODE verification, $C^3$ regularity bootstrap for $\xi^\Pi$ and $\zeta^\Pi$,
  and vanishing period integrals $\int_0^\Pi \xi^\Pi = \int_0^\Pi \zeta^\Pi = 0$.
- `Papers.arxiv_2601_02607.global_wave_eq_dalembert_of_neumann`: global d'Alembert formula on
  $[0, D] \times \mathbb{R}$ for $C^2$ Neumann wave-equation solutions.
- `Papers.arxiv_2601_02607.exists_periodic_closedLoopSplitESC`: lift to a $\Pi$-periodic
  global solution $(\alpha^\Pi, \theta^\Pi, \Theta^\Pi, \xi^\Pi)$ of
  `IsGlobalClosedLoopSplitESC`, local uniqueness in a uniform ball, the repaired $L^2$
  periodic-orbit bound `\eqref{vasco}`, and the boundary-estimate offset bound
  $|\hat{\theta}^\Pi(t) - \Theta^\ast / D| \le M_{\mathrm{orb}} / \omega$ (`\eqref{eq:output8}`).

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 4 (`\label{teor}`, repaired `\eqref{vasco}`, `\eqref{eq:output8}`).

## Formalization Notes

- Proves the repaired $L^2$ periodic-orbit bound
  $(|\vartheta^\Pi(t)|^2 + \|u^\Pi(\cdot, t)\|_{L^2(0, D)}^2 + |\xi^\Pi(t)|^2)^{1/2}
  \le M_{\mathrm{orb}} / \omega$ and the boundary equilibrium offset
  $|\hat{\theta}^\Pi(t) - \Theta^\ast / D| \le M_{\mathrm{orb}} / \omega$ for the split-filter
  closed-loop system; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped Interval NNReal

noncomputable section

/-! ### Section 3: Existence, Uniqueness, and $O(1/\omega)$ Bounds for the Periodic Orbit -/

private lemma greenComponent_periodic_ode {D a ω c c₀ K yStar H r : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hr : 0 < r) (hω : 0 < ω) {Z ξ : ℝ →ᵇ ℝ}
    (hZDeriv : ∀ t, HasDerivAt Z (D * ξ t) t) (t : ℝ) :
    let ζ := periodicWaveZeta c₀ D ξ
    let L := waveOpL c₀ D ζ
    let ϑ := fun s ↦ Z s - L s
    HasDerivAt (greenComponent D a ω c c₀ K yStar H r Z ξ)
      (-r * greenComponent D a ω c c₀ K yStar H r Z ξ t +
        c * ∑ j : Fin 4, oscCoeff a K yStar H j (ϑ t) (L t) * oscHarmonic ω j t) t := by
  intro ζ L ϑ
  have hLDeriv : ∀ s, HasDerivAt L (D * ξ s - ∫ q in (s - 2 * D)..s, (ζ : ℝ → ℝ) q) s := fun s ↦ by
    have hd := hasDerivAt_waveOpL c₀ D ζ.continuous s
    rwa [periodicWaveZeta_difference_eq hc₀ D ξ s] at hd
  have hϑDeriv : ∀ s, HasDerivAt ϑ (∫ q in (s - 2 * D)..s, (ζ : ℝ → ℝ) q) s := fun s ↦
    ((hZDeriv s).sub (hLDeriv s)).congr_deriv (by ring)
  set B_0 := stateBoundConst D c₀ * max ‖Z‖ ‖ξ‖
  have hB_0 : 0 ≤ B_0 :=
    mul_nonneg (stateBoundConst_nonneg D c₀) (le_max_of_le_left (norm_nonneg _))
  have hOscNonneg := oscBounds_nonneg a K yStar H hB_0
  have hBdd := fun j s ↦ oscCoeff_bounds_of_stateBound a K yStar H hD hc₀ Z ξ B_0 le_rfl j s
  have hc := oscCoeff_continuous_pair (D := D) (c₀ := c₀) a K yStar H Z ξ
  have hg := hasDerivAt_greenIbpTerm hω hr (le_max_of_le_left hOscNonneg.1)
    (fun j s ↦ hasDerivAt_oscCoeff a K yStar H j (hϑDeriv s) (hLDeriv s))
    hc.2 (fun j s ↦ (hBdd j s).1.trans (le_max_left _ _))
    (fun j s ↦ (hBdd j s).2.trans (le_max_right _ _)) t
  rw [greenComponent_def]
  exact (hg.const_mul c).congr_deriv (by dsimp only; ring)

private lemma greenComponent_unique_of_periodic_ode {D a ω c c₀ K yStar H r : ℝ} (hD : 0 < D)
    (hc₀ : 0 < c₀) (hr : 0 < r) (hω : 0 < ω) {Z ξ : ℝ →ᵇ ℝ} {y : ℝ → ℝ}
    (hZDeriv : ∀ t, HasDerivAt Z (D * ξ t) t) (hPer : Function.Periodic y (ODE.ditherPeriod ω))
    (hCont : Continuous y)
    (hODE : ∀ t, HasDerivAt y (-r * y t + c * ∑ j : Fin 4,
      oscCoeff a K yStar H j (Z t - waveOpL c₀ D (periodicWaveZeta c₀ D ξ) t)
        (waveOpL c₀ D (periodicWaveZeta c₀ D ξ) t) * oscHarmonic ω j t) t) (t : ℝ) :
    y t = greenComponent D a ω c c₀ K yStar H r Z ξ t := by
  set g := greenComponent D a ω c c₀ K yStar H r Z ξ
  have hgODE := greenComponent_periodic_ode (D := D) (a := a) (ω := ω) (c := c) (c₀ := c₀)
    (K := K) (yStar := yStar) (H := H) hD hc₀ hr hω hZDeriv
  set δ := fun s ↦ y s - g s
  have hExp : ∀ s, HasDerivAt (fun x ↦ Real.exp (r * x) * δ x) 0 s := fun s ↦ by
    have hd : HasDerivAt δ (-r * δ s) s :=
      ((hODE s).sub (hgODE s)).congr_deriv (by dsimp only [δ]; ring)
    exact (((Real.hasDerivAt_exp (r * s)).comp s (hasDerivAt_const_mul r)).mul hd).congr_deriv
      (by dsimp only [Function.comp_def]; ring)
  have hConst : ∀ s, Real.exp (r * s) * δ s = δ 0 := fun s ↦ by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hExp x)
      (continuous_const.intervalIntegrable 0 s)
    simp only [intervalIntegral.integral_zero, mul_zero, Real.exp_zero, one_mul] at hi; linarith
  have hB : 0 ≤ stateBoundConst D c₀ * max ‖Z‖ ‖ξ‖ :=
    mul_nonneg (stateBoundConst_nonneg D c₀) (le_max_of_le_left (norm_nonneg _))
  set Mg := |c| * (4 * (2 * oscAmpBound a K yStar H (stateBoundConst D c₀ * max ‖Z‖ ‖ξ‖) +
    oscDerivAmpBound a K yStar H (stateBoundConst D c₀ * max ‖Z‖ ‖ξ‖) / r) / ω)
  obtain ⟨My, hMy⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ODE.ditherPeriod ω)).bddAbove_image
    hCont.abs.continuousOn
  have hδ0 : δ 0 = 0 := by
    by_contra hne
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)).eventually_gt_atTop
        ((My + Mg + 1) / |δ 0|))
    have hGt : My + Mg + 1 < Real.exp (r * R) * |δ 0| :=
      ((div_lt_iff₀ (abs_pos.mpr hne)).mp (hR R le_rfl)).trans_eq' (by ring)
    have hEq : δ (-R) = Real.exp (r * R) * δ 0 := by
      calc δ (-R) = (Real.exp (r * R) * Real.exp (r * (-R))) * δ (-R) := by
            rw [← Real.exp_add, show r * R + r * (-R) = 0 by ring, Real.exp_zero, one_mul]
        _ = Real.exp (r * R) * δ 0 := by rw [mul_assoc, hConst (-R)]
    obtain ⟨q, hq, hqEq⟩ := hPer.exists_mem_Ico₀ (ODE.ditherPeriod_pos hω) (-R)
    have hBd : |δ (-R)| ≤ My + Mg := (abs_sub _ _).trans (add_le_add
      (hqEq ▸ hMy ⟨q, Ico_subset_Icc_self hq, rfl⟩)
      (greenComponent_bound hD hc₀ hr hω hB le_rfl (-R)))
    rw [hEq, abs_mul, abs_of_pos (Real.exp_pos _)] at hBd; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((hConst t).trans hδ0)).resolve_left (Real.exp_ne_zero _))

private lemma greenOrbitOp_closed_invariant_ode {D a ω c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hc : 4 * (-D * (K * H)) < c) (hωGt : (mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H
      hD ha hc₀ hK hH hc).ωBar_orb < ω) :
    let P := mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hc
    let hω := P.hω_pos.trans hωGt
    let op := greenOrbitOp D a ω c c₀ K yStar H hD hc₀ hK hH hc hω
    let T := ODE.ditherPeriod ω
    let S : Set ((ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) :=
      Metric.closedBall (0 : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) 1 ∩
      (⋂ t : ℝ, {p | p.1 (t + T) - p.1 t = 0}) ∩
      (⋂ t : ℝ, {p | p.2 (t + T) - p.2 t = 0}) ∩
      (⋂ t : ℝ, {p | p.1 t - p.1 0 - ∫ s in (0 : ℝ)..t, D * p.2 s = 0})
    IsClosed S ∧ MapsTo op S S ∧
      ∀ p ∈ S, ∀ t, HasDerivAt (op p).1 (D * (op p).2 t) t ∧
        HasDerivAt (op p).2 (-c * (op p).2 t + c * (K * H * (op p).1 t +
          ∑ j : Fin 4, oscCoeff a K yStar H j
            (p.1 t - waveOpL c₀ D (periodicWaveZeta c₀ D p.2) t)
            (waveOpL c₀ D (periodicWaveZeta c₀ D p.2) t) * oscHarmonic ω j t)) t := by
  intro P hω op T S
  set r₁ := filterRoot1 D c K H; set r₂ := filterRoot2 D c K H
  have hr := filterRoots_spec hD hK hH hc
  have hr₁ : 0 < r₁ := hr.1; have hr₂ : r₁ < r₂ := hr.2.1; have hr₂Pos : 0 < r₂ := hr₁.trans hr₂
  have hCont1 (t : ℝ) : Continuous fun p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) ↦ p.1 t :=
    (BoundedContinuousFunction.lipschitz_eval_const t).continuous.comp continuous_fst
  have hCont2 (t : ℝ) : Continuous fun p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) ↦ p.2 t :=
    (BoundedContinuousFunction.lipschitz_eval_const t).continuous.comp continuous_snd
  have hClosedS : IsClosed S := by
    refine (((Metric.isClosed_closedBall.inter (isClosed_iInter fun t ↦
      isClosed_eq ((hCont1 (t + T)).sub (hCont1 t)) continuous_const)).inter
      (isClosed_iInter fun t ↦
        isClosed_eq ((hCont2 (t + T)).sub (hCont2 t)) continuous_const)).inter
      (isClosed_iInter fun t ↦ ?_))
    have hIntCont : Continuous fun p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) ↦ ∫ s in (0 : ℝ)..t, D * p.2 s :=
      continuous_iff_continuousAt.mpr fun p₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ by
        refine ⟨ε / (|D| * |t| + 1), by positivity, fun p hp ↦ ?_⟩
        rw [Real.dist_eq, ← intervalIntegral.integral_sub
          (f := fun s ↦ D * p.2 s) (g := fun s ↦ D * p₀.2 s)
          ((continuous_const.mul p.2.continuous).intervalIntegrable 0 t)
          ((continuous_const.mul p₀.2.continuous).intervalIntegrable 0 t)]
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (C := |D| * dist p p₀) (f := fun s ↦ D * p.2 s - D * p₀.2 s) fun s _ ↦ by
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
            have hd : ‖p.2 - p₀.2‖ ≤ dist p p₀ := by
              rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact le_max_right _ _
            exact mul_le_mul_of_nonneg_left ((norm_coe_le_norm (p.2 - p₀.2) s).trans hd)
              (abs_nonneg D)
        rw [Real.norm_eq_abs, sub_zero] at hn
        have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < |D| * |t| + 1)).mp hp
        nlinarith [dist_nonneg (x := p) (y := p₀)]
    exact isClosed_eq (((hCont1 t).sub (hCont1 0)).sub hIntCont) continuous_const
  have hOpDeriv : ∀ p ∈ S, ∀ t, HasDerivAt (op p).1 (D * (op p).2 t) t ∧
      HasDerivAt (op p).2 (-c * (op p).2 t + c * (K * H * (op p).1 t +
        ∑ j : Fin 4, oscCoeff a K yStar H j
          (p.1 t - waveOpL c₀ D (periodicWaveZeta c₀ D p.2) t)
          (waveOpL c₀ D (periodicWaveZeta c₀ D p.2) t) * oscHarmonic ω j t)) t := by
    intro p hpS t
    have hpZDeriv : ∀ s, HasDerivAt p.1 (D * p.2 s) s := fun s ↦ by
      have hfn : (p.1 : ℝ → ℝ) = fun r ↦ p.1 0 + ∫ q in (0 : ℝ)..r, D * p.2 q := funext fun r ↦ by
        linarith [sub_eq_zero.mp (mem_iInter.mp hpS.2 r)]
      rw [hfn]
      exact (intervalIntegral.integral_hasDerivAt_right
        ((continuous_const.mul p.2.continuous).intervalIntegrable 0 s)
        ((continuous_const.mul p.2.continuous).stronglyMeasurableAtFilter _ _)
        (continuous_const.mul p.2.continuous).continuousAt).const_add (p.1 0)
    have hy1 := greenComponent_periodic_ode (D := D) (a := a) (ω := ω) (c := c) (c₀ := c₀)
      (K := K) (yStar := yStar) (H := H) hD hc₀ hr₁ hω hpZDeriv t
    have hy2 := greenComponent_periodic_ode (D := D) (a := a) (ω := ω) (c := c) (c₀ := c₀)
      (K := K) (yStar := yStar) (H := H) hD hc₀ hr₂Pos hω hpZDeriv t
    set F := ∑ j : Fin 4, oscCoeff a K yStar H j
      (p.1 t - waveOpL c₀ D (periodicWaveZeta c₀ D p.2) t)
      (waveOpL c₀ D (periodicWaveZeta c₀ D p.2) t) * oscHarmonic ω j t
    set y₁ := greenComponent D a ω c c₀ K yStar H r₁ p.1 p.2
    set y₂ := greenComponent D a ω c c₀ K yStar H r₂ p.1 p.2
    have hEq1 : ((op p).1 : ℝ → ℝ) = fun s ↦ (D / (r₂ - r₁)) * (y₁ s - y₂ s) :=
      funext fun s ↦ (greenOrbitOp_apply (a := a) (yStar := yStar) hD hc₀ hK hH hc hω p s).1
    have hEq2 : ((op p).2 : ℝ → ℝ) = fun s ↦ (r₂ * y₂ s - r₁ * y₁ s) / (r₂ - r₁) :=
      funext fun s ↦ (greenOrbitOp_apply (a := a) (yStar := yStar) hD hc₀ hK hH hc hω p s).2
    have hAdd := hr.2.2.1; have hMul := hr.2.2.2; have h21 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr₂.ne'
    have hd1 : HasDerivAt (op p).1 (D * (op p).2 t) t := by
      rw [hEq1, (greenOrbitOp_apply (a := a) (yStar := yStar) hD hc₀ hK hH hc hω p t).2]
      refine ((hy1.sub hy2).const_mul (D / (r₂ - r₁))).congr_deriv ?_
      change D / (r₂ - r₁) * ((-r₁ * y₁ t + c * F) - (-r₂ * y₂ t + c * F)) =
        D * ((r₂ * y₂ t - r₁ * y₁ t) / (r₂ - r₁))
      field_simp [h21]; ring
    have hd2 : HasDerivAt (op p).2 (-c * (op p).2 t + c * (K * H * (op p).1 t + F)) t := by
      have hap := greenOrbitOp_apply (a := a) (yStar := yStar) hD hc₀ hK hH hc hω p t
      rw [hap.1, hap.2, hEq2]
      refine (((hy2.const_mul r₂).sub (hy1.const_mul r₁)).div_const (r₂ - r₁)).congr_deriv ?_
      have hSq1 : r₁ ^ 2 = c * r₁ - c * (-D * (K * H)) := by nlinarith
      have hSq2 : r₂ ^ 2 = c * r₂ - c * (-D * (K * H)) := by nlinarith
      change (r₂ * (-r₂ * y₂ t + c * F) - r₁ * (-r₁ * y₁ t + c * F)) / (r₂ - r₁) =
        -c * ((r₂ * y₂ t - r₁ * y₁ t) / (r₂ - r₁)) +
          c * (K * H * (D / (r₂ - r₁) * (y₁ t - y₂ t)) + F)
      field_simp [h21]
      linear_combination (-(y₂ t)) * hSq2 + (y₁ t) * hSq1
    exact ⟨hd1, hd2⟩
  have hMaps : MapsTo op S S := fun p hpS ↦ by
    have hBall : op p ∈ Metric.closedBall (0 : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) 1 := by
      have hCorbLe : P.C_orb ≤ ω :=
        (mkPeriodicOrbitConstants_C_orb_le_ωBar_orb hD ha hc₀ hK hH hc).trans hωGt.le
      simpa using (greenOrbitOp_norm_le hD ha hc₀ hK hH hc hω thetaStar p
        (by simpa using Metric.mem_closedBall.mp hpS.1.1.1)).trans ((div_le_one hω).mpr hCorbLe)
    have hPer := greenOrbitOp_periodic (a := a) (yStar := yStar) hD hc₀ hK hH hc hω
      (fun t ↦ sub_eq_zero.mp (mem_iInter.mp hpS.1.1.2 t))
      (fun t ↦ sub_eq_zero.mp (mem_iInter.mp hpS.1.2 t))
    refine ⟨⟨⟨hBall, mem_iInter.mpr fun t ↦ sub_eq_zero.mpr (hPer.1 t)⟩,
        mem_iInter.mpr fun t ↦ sub_eq_zero.mpr (hPer.2 t)⟩, mem_iInter.mpr fun t ↦ ?_⟩
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hOpDeriv p hpS s).1)
      ((continuous_const.mul (op p).2.continuous).intervalIntegrable 0 t)
    change (op p).1 t - (op p).1 0 - ∫ s in (0 : ℝ)..t, D * (op p).2 s = 0
    linarith
  exact ⟨hClosedS, hMaps, hOpDeriv⟩

/-- Every continuous $T$-periodic function ($T > 0$) is globally bounded. -/
theorem periodic_abs_bdd {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hCont : Continuous f)
    (hPer : Function.Periodic f T) : ∃ C, ∀ t, |f t| ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hCont.abs.continuousOn
  refine ⟨M, fun t ↦ ?_⟩
  obtain ⟨q, _, hEq⟩ := hPer.exists_mem_Ico₀ hT t
  rw [hEq]; exact hM ⟨q, Ico_subset_Icc_self ‹_›, rfl⟩

/-- Periodicity is preserved by iterated derivatives. -/
theorem periodic_iteratedDeriv {f : ℝ → ℝ} {T : ℝ} (hPer : Function.Periodic f T) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) T := by
  induction k generalizing f with
  | zero => simpa only [iteratedDeriv_zero] using hPer
  | succ k ih =>
    intro t; rw [iteratedDeriv_succ']
    exact ih (fun s ↦ by
      rw [← deriv_comp_add_const f T s, show (fun x ↦ f (x + T)) = f from funext hPer]) t

/-- If `F` has global derivative `f` of class $C^m$, then `F` is $C^{m+1}$. -/
theorem contDiff_of_hasDerivAt {F f : ℝ → ℝ} {m : ℕ}
    (hF : ∀ t, HasDerivAt F (f t) t) (hf : ContDiff ℝ m f) : ContDiff ℝ (m + 1) F := by
  have hEq : deriv F = f := funext fun t ↦ (hF t).deriv
  change ContDiff ℝ ((m : WithTop ℕ∞) + 1) F
  refine contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hF t).differentiableAt,
    fun h ↦ absurd h (WithTop.coe_ne_top), by rwa [hEq]⟩

private lemma periodic_orbit_contDiff_step {D a ω c c₀ K yStar H : ℝ} (hc₀ : 0 < c₀) (hω : 0 < ω)
    {Z ξ : ℝ →ᵇ ℝ} (hPerξ : Function.Periodic ξ (ODE.ditherPeriod ω))
    (hZDeriv : ∀ t, HasDerivAt Z (D * ξ t) t)
    (hξDeriv : ∀ t, HasDerivAt ξ (-c * ξ t + c * (K * H * Z t +
      ∑ j : Fin 4, oscCoeff a K yStar H j (Z t - waveOpL c₀ D (periodicWaveZeta c₀ D ξ) t)
        (waveOpL c₀ D (periodicWaveZeta c₀ D ξ) t) * oscHarmonic ω j t)) t)
    {m : ℕ} (hm : ContDiff ℝ m (ξ : ℝ → ℝ)) : ContDiff ℝ (m + 1) (ξ : ℝ → ℝ) := by
  set ζ := periodicWaveZeta c₀ D ξ; set L := waveOpL c₀ D ζ
  have hZCD : ContDiff ℝ (m + 1) (Z : ℝ → ℝ) :=
    contDiff_of_hasDerivAt hZDeriv (contDiff_const.mul hm)
  have hξBdd : ∃ C, ∀ t, |ξ t| ≤ C :=
    ⟨‖ξ‖, fun t ↦ by simpa [Real.norm_eq_abs] using ξ.norm_coe_le_norm t⟩
  have hζCD0 := periodicWaveZeta_contDiff (D := D) hc₀ hξBdd hm fun k hk ↦
    periodic_abs_bdd (ODE.ditherPeriod_pos hω)
      (hm.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)) (periodic_iteratedDeriv hPerξ k)
  rw [show ofNormedAddCommGroup (ξ : ℝ → ℝ) hm.continuous hξBdd.choose
      (fun t ↦ by simpa [Real.norm_eq_abs] using hξBdd.choose_spec t) = ξ from rfl] at hζCD0
  have hΦCD := contDiff_of_hasDerivAt (fun t ↦ intervalIntegral.integral_hasDerivAt_right
    (ζ.continuous.intervalIntegrable 0 t) (ζ.continuous.stronglyMeasurableAtFilter _ _)
    ζ.continuous.continuousAt) hζCD0
  have hWinCD : ContDiff ℝ m fun t ↦ ∫ s in (t - 2 * D)..t, (ζ : ℝ → ℝ) s := by
    rw [show (fun t ↦ ∫ s in (t - 2 * D)..t, (ζ : ℝ → ℝ) s) = fun t ↦ (∫ s in (0 : ℝ)..t,
        (ζ : ℝ → ℝ) s) - ∫ s in (0 : ℝ)..(t - 2 * D), (ζ : ℝ → ℝ) s from funext fun t ↦ by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (ζ.continuous.intervalIntegrable (μ := volume) 0 (t - 2 * D))
        (ζ.continuous.intervalIntegrable (μ := volume) (t - 2 * D) t)] ]
    exact (hΦCD.sub (hΦCD.comp (contDiff_id.sub contDiff_const))).of_le
      (by exact_mod_cast Nat.le_succ m)
  have hLCD : ContDiff ℝ (m + 1) L := contDiff_of_hasDerivAt (fun t ↦ by
    have hd := hasDerivAt_waveOpL c₀ D ζ.continuous t
    rwa [periodicWaveZeta_difference_eq hc₀ D ξ t] at hd) ((contDiff_const.mul hm).sub hWinCD)
  have hZm : ContDiff ℝ m (Z : ℝ → ℝ) := hZCD.of_le (by exact_mod_cast Nat.le_succ m)
  have hLm : ContDiff ℝ m L := hLCD.of_le (by exact_mod_cast Nat.le_succ m)
  have hTerm (j : Fin 4) : ContDiff ℝ m fun t ↦
      oscCoeff a K yStar H j (Z t - L t) (L t) * oscHarmonic ω j t :=
    ((contDiff_oscCoeff (n := m) a K yStar H j).comp ((hZm.sub hLm).prodMk hLm)).mul
      (contDiff_oscHarmonic (n := m) ω j)
  have hSumCD : ContDiff ℝ m fun t ↦
      ∑ j : Fin 4, oscCoeff a K yStar H j (Z t - L t) (L t) * oscHarmonic ω j t := by
    simp_rw [Fin.sum_univ_four]; exact (((hTerm 0).add (hTerm 1)).add (hTerm 2)).add (hTerm 3)
  exact contDiff_of_hasDerivAt hξDeriv
    ((contDiff_const.mul hm).add (contDiff_const.mul ((contDiff_const.mul hZm).add hSumCD)))

/-- Constructive existence, local uniqueness, $C^3$ regularity, and vanishing period integrals
for the $\Pi$-periodic core orbit `(Z^Π, ξ^Π)` solving the reduced closed-loop ODE system. -/
theorem exists_periodic_orbit_core {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hc : 4 * (-D * (K * H)) < c) :
    let P := mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hc
    ∀ {ω : ℝ}, P.ωBar_orb < ω →
      ∃ p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ),
        (let Z := p.1; let ξ := p.2
         let ζ := periodicWaveZeta c₀ D ξ
         let L := waveOpL c₀ D ζ
         let ϑ := fun s ↦ Z s - L s
         ‖p‖ ≤ 1 ∧ Function.Periodic Z (ODE.ditherPeriod ω) ∧
           Function.Periodic ξ (ODE.ditherPeriod ω) ∧
           (∀ t, HasDerivAt Z (D * ξ t) t) ∧
           (∀ t, HasDerivAt ξ (-c * ξ t + c * (K * H * Z t +
             ∑ j : Fin 4, oscCoeff a K yStar H j (ϑ t) (L t) * oscHarmonic ω j t)) t) ∧
           ‖p‖ ≤ P.C_orb / ω ∧
           ContDiff ℝ 3 (ξ : ℝ → ℝ) ∧ ContDiff ℝ 3 (ζ : ℝ → ℝ) ∧
           (∫ s in (0 : ℝ)..(ODE.ditherPeriod ω), (ξ : ℝ → ℝ) s) = 0 ∧
           (∫ s in (0 : ℝ)..(ODE.ditherPeriod ω), (ζ : ℝ → ℝ) s) = 0) ∧
        ∀ q : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ),
          ‖q‖ ≤ 1 → Function.Periodic q.1 (ODE.ditherPeriod ω) →
            Function.Periodic q.2 (ODE.ditherPeriod ω) →
            (∀ t, HasDerivAt q.1 (D * q.2 t) t) →
            (∀ t, HasDerivAt q.2 (-c * q.2 t + c * (K * H * q.1 t +
              ∑ j : Fin 4, oscCoeff a K yStar H j
                (q.1 t - waveOpL c₀ D (periodicWaveZeta c₀ D q.2) t)
                (waveOpL c₀ D (periodicWaveZeta c₀ D q.2) t) * oscHarmonic ω j t)) t) →
            q = p := by
  intro P ω hωGt
  have hω : 0 < ω := P.hω_pos.trans hωGt
  set T := ODE.ditherPeriod ω; have hT : 0 < T := ODE.ditherPeriod_pos hω
  set op := greenOrbitOp D a ω c c₀ K yStar H hD hc₀ hK hH hc hω
  set S : Set ((ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) :=
    Metric.closedBall (0 : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) 1 ∩
    (⋂ t : ℝ, {p | p.1 (t + T) - p.1 t = 0}) ∩
    (⋂ t : ℝ, {p | p.2 (t + T) - p.2 t = 0}) ∩
    (⋂ t : ℝ, {p | p.1 t - p.1 0 - ∫ s in (0 : ℝ)..t, D * p.2 s = 0})
  obtain ⟨hClosedS, hMaps, hOpDeriv⟩ := greenOrbitOp_closed_invariant_ode hD ha hc₀ hK hH hc hωGt
  have h0S : (0 : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) ∈ S :=
    ⟨⟨⟨Metric.mem_closedBall_self zero_le_one, mem_iInter.mpr fun _ ↦ by simp⟩,
      mem_iInter.mpr fun _ ↦ by simp⟩, mem_iInter.mpr fun _ ↦ by simp⟩
  have hContract : ContractingWith (1 / 2 : ℝ≥0) (hMaps.restrict op S S) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun p₁ p₂ ↦ ?_⟩
    change dist (op p₁.1) (op p₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist p₁.1 p₂.1
    simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      greenOrbitOp_dist_le hD ha hc₀ hK hH hc thetaStar hωGt
        (by simpa using Metric.mem_closedBall.mp p₁.2.1.1.1)
        (by simpa using Metric.mem_closedBall.mp p₂.2.1.1.1)
  obtain ⟨pStar, hpStarS, hpStarFix, _, _⟩ :=
    hContract.exists_fixedPoint' hClosedS.isComplete hMaps h0S (edist_ne_top _ _)
  have hpNorm : ‖pStar‖ ≤ 1 := by simpa using Metric.mem_closedBall.mp hpStarS.1.1.1
  have hPer1 : Function.Periodic pStar.1 T := fun t ↦ sub_eq_zero.mp (mem_iInter.mp hpStarS.1.1.2 t)
  have hPer2 : Function.Periodic pStar.2 T := fun t ↦ sub_eq_zero.mp (mem_iInter.mp hpStarS.1.2 t)
  have hZDeriv : ∀ t, HasDerivAt pStar.1 (D * pStar.2 t) t := fun t ↦ by
    have h1 := (hOpDeriv pStar hpStarS t).1; rwa [hpStarFix.eq] at h1
  have hξDeriv : ∀ t, HasDerivAt pStar.2 (-c * pStar.2 t + c * (K * H * pStar.1 t +
      ∑ j : Fin 4, oscCoeff a K yStar H j
        (pStar.1 t - waveOpL c₀ D (periodicWaveZeta c₀ D pStar.2) t)
        (waveOpL c₀ D (periodicWaveZeta c₀ D pStar.2) t) * oscHarmonic ω j t)) t := fun t ↦ by
    have h2 := (hOpDeriv pStar hpStarS t).2; rwa [hpStarFix.eq] at h2
  have hCorb : ‖pStar‖ ≤ P.C_orb / ω :=
    hpStarFix.symm ▸ greenOrbitOp_norm_le hD ha hc₀ hK hH hc hω thetaStar pStar hpNorm
  have hξCD3 : ContDiff ℝ 3 (pStar.2 : ℝ → ℝ) :=
    periodic_orbit_contDiff_step hc₀ hω hPer2 hZDeriv hξDeriv
      (periodic_orbit_contDiff_step hc₀ hω hPer2 hZDeriv hξDeriv
        (periodic_orbit_contDiff_step hc₀ hω hPer2 hZDeriv hξDeriv
          (contDiff_zero.mpr pStar.2.continuous)))
  have hζCD3 : ContDiff ℝ 3 (periodicWaveZeta c₀ D pStar.2 : ℝ → ℝ) := by
    have hξBdd : ∃ C, ∀ t, |pStar.2 t| ≤ C :=
      ⟨‖pStar.2‖, fun t ↦ by simpa [Real.norm_eq_abs] using pStar.2.norm_coe_le_norm t⟩
    have h0 := periodicWaveZeta_contDiff (D := D) hc₀ hξBdd hξCD3 fun k hk ↦
      periodic_abs_bdd hT (hξCD3.continuous_iteratedDeriv k (by exact_mod_cast hk))
        (periodic_iteratedDeriv hPer2 k)
    rwa [show ofNormedAddCommGroup (pStar.2 : ℝ → ℝ) hξCD3.continuous hξBdd.choose
        (fun t ↦ by simpa [Real.norm_eq_abs] using hξBdd.choose_spec t) = pStar.2 from rfl] at h0
  have hIntξ : (∫ s in (0 : ℝ)..T, (pStar.2 : ℝ → ℝ) s) = 0 := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hZDeriv s)
      ((continuous_const.mul pStar.2.continuous).intervalIntegrable 0 T)
    rw [intervalIntegral.integral_const_mul,
      show pStar.1 T = pStar.1 (0 + T) by rw [zero_add], hPer1 0, sub_self] at hi
    exact (mul_eq_zero.mp hi).resolve_left hD.ne'
  have hIntζ := periodicWaveZeta_integral_zero (D := D) hc₀ hPer2 hIntξ
  refine ⟨pStar, ⟨hpNorm, hPer1, hPer2, hZDeriv, hξDeriv, hCorb, hξCD3, hζCD3, hIntξ, hIntζ⟩, ?_⟩
  intro q hqNorm hqPer1 hqPer2 hqZ hqξ
  set r₁ := filterRoot1 D c K H; set r₂ := filterRoot2 D c K H
  have hr := filterRoots_spec hD hK hH hc
  have hgap : filterRoot2 D c K H - filterRoot1 D c K H ≠ 0 := sub_ne_zero.mpr hr.2.1.ne'
  have huEq : ∀ r₀ r₁' : ℝ, r₀ + r₁' = c → r₀ * r₁' = c * (-D * (K * H)) →
      ∀ t, (r₀ / D) * q.1 t + q.2 t = greenComponent D a ω c c₀ K yStar H r₁' q.1 q.2 t :=
    fun r₀ r₁' hSum hProd t ↦ by
      have hr₁' : 0 < r₁' := by
        nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr hD) (mul_neg_of_pos_of_neg hK hH)]
      refine greenComponent_unique_of_periodic_ode hD hc₀ hr₁' hω hqZ (fun s ↦ by
        change r₀ / D * q.1 (s + T) + q.2 (s + T) = r₀ / D * q.1 s + q.2 s
        rw [hqPer1 s, hqPer2 s]) ((continuous_const.mul q.1.continuous).add q.2.continuous)
        (fun s ↦ (((hqZ s).const_mul (r₀ / D)).add (hqξ s)).congr_deriv ?_) t
      set S_osc := ∑ j : Fin 4, oscCoeff a K yStar H j
        (q.1 s - waveOpL c₀ D (periodicWaveZeta c₀ D q.2) s)
        (waveOpL c₀ D (periodicWaveZeta c₀ D q.2) s) * oscHarmonic ω j s
      change (r₀ / D) * (D * q.2 s) + (-c * q.2 s + c * (K * H * q.1 s + S_osc)) =
        -r₁' * ((r₀ / D) * q.1 s + q.2 s) + c * S_osc
      field_simp [hD.ne']; linear_combination (D * q.2 s) * hSum + q.1 s * hProd
  have hu₁ := huEq r₂ r₁ (by linarith [hr.2.2.1]) (by linarith [hr.2.2.2])
  have hu₂ := huEq r₁ r₂ hr.2.2.1 hr.2.2.2
  have hqFix : op q = q := by
    ext t
    · rw [(greenOrbitOp_apply (a := a) (yStar := yStar) hD hc₀ hK hH hc hω q t).1,
        ← hu₁ t, ← hu₂ t, div_mul_eq_mul_div, div_eq_iff hgap]
      change D * ((filterRoot2 D c K H / D * q.1 t + q.2 t) -
        (filterRoot1 D c K H / D * q.1 t + q.2 t)) =
        q.1 t * (filterRoot2 D c K H - filterRoot1 D c K H)
      field_simp [hD.ne']; ring
    · rw [(greenOrbitOp_apply (a := a) (yStar := yStar) hD hc₀ hK hH hc hω q t).2,
        ← hu₁ t, ← hu₂ t, div_eq_iff hgap]
      change filterRoot2 D c K H * (filterRoot1 D c K H / D * q.1 t + q.2 t) -
        filterRoot1 D c K H * (filterRoot2 D c K H / D * q.1 t + q.2 t) =
        q.2 t * (filterRoot2 D c K H - filterRoot1 D c K H)
      field_simp [hD.ne']; ring
  have hqS : q ∈ S := by
    refine ⟨⟨⟨by simpa using hqNorm, mem_iInter.mpr fun t ↦ sub_eq_zero.mpr (hqPer1 t)⟩,
        mem_iInter.mpr fun t ↦ sub_eq_zero.mpr (hqPer2 t)⟩, mem_iInter.mpr fun t ↦ ?_⟩
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hqZ s)
      ((continuous_const.mul q.2.continuous).intervalIntegrable 0 t)
    change q.1 t - q.1 0 - ∫ s in (0 : ℝ)..t, D * q.2 s = 0; linarith
  exact Subtype.ext_iff.mp
    (hContract.fixedPoint_unique' (Subtype.ext hqFix) (Subtype.ext hpStarFix) :
      (⟨q, hqS⟩ : S) = ⟨pStar, hpStarS⟩)

private lemma hasDerivAt_pair_left (y t : ℝ) : HasDerivAt (fun z : ℝ ↦ (z, t)) (1, 0) y :=
  (hasDerivAt_id y).prodMk (hasDerivAt_const y t)

private lemma hasDerivAt_pair_right (y t : ℝ) : HasDerivAt (fun s : ℝ ↦ (y, s)) (0, 1) t :=
  (hasDerivAt_const t y).prodMk (hasDerivAt_id t)

/-- Spatial slice derivative for $C^{m+1}$ maps $\mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
theorem hasDerivAt_fst_c1 {m : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ (m + 1) (Function.uncurry g)) (y s : ℝ) :
    HasDerivAt (fun z ↦ g z s) (deriv (fun z ↦ g z s) y) y :=
  (((hg.differentiable (by positivity)).comp
    (differentiable_id.prodMk (differentiable_const s))).differentiableAt).hasDerivAt

/-- Temporal slice derivative for $C^{m+1}$ maps $\mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
theorem hasDerivAt_snd_c1 {m : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ (m + 1) (Function.uncurry g)) (y s : ℝ) :
    HasDerivAt (fun r ↦ g y r) (deriv (fun r ↦ g y r) s) s :=
  (((hg.differentiable (by positivity)).comp
    ((differentiable_const y).prodMk differentiable_id)).differentiableAt).hasDerivAt

/-- Partial spatial and temporal derivatives of a $C^{m+1}$ map are $C^m$. -/
theorem contDiff_dir_c {m : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ (m + 1) (Function.uncurry g)) :
    ContDiff ℝ m (Function.uncurry fun y s ↦ deriv (fun z ↦ g z s) y) ∧
      ContDiff ℝ m (Function.uncurry fun y s ↦ deriv (fun r ↦ g y r) s) := by
  have hx : (Function.uncurry fun y s ↦ deriv (fun z ↦ g z s) y) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := funext fun p ↦ by
    change deriv (Function.uncurry g ∘ fun z ↦ (z, p.2)) p.1 = _
    exact ((hg.differentiable (by positivity) p).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_pair_left p.1 p.2)).deriv
  have ht : (Function.uncurry fun y s ↦ deriv (fun r ↦ g y r) s) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (0, 1) := funext fun p ↦ by
    change deriv (Function.uncurry g ∘ fun r ↦ (p.1, r)) p.2 = _
    exact ((hg.differentiable (by positivity) p).hasFDerivAt.comp_hasDerivAt p.2
      (hasDerivAt_pair_right p.1 p.2)).deriv
  rw [hx, ht]
  exact ⟨(hg.fderiv_right (m := m) (by exact_mod_cast le_rfl)).clm_apply contDiff_const,
    (hg.fderiv_right (m := m) (by exact_mod_cast le_rfl)).clm_apply contDiff_const⟩

/-- Spatial partial derivative of a $C^{m+1}$ map is $C^m$. -/
theorem contDiff_dx_of_contDiff {m : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ (m + 1) (Function.uncurry g)) :
    ContDiff ℝ m (Function.uncurry fun x t ↦ deriv (fun z ↦ g z t) x) := (contDiff_dir_c hg).1

/-- Temporal partial derivative of a $C^{m+1}$ map is $C^m$. -/
theorem contDiff_dt_of_contDiff {m : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ (m + 1) (Function.uncurry g)) :
    ContDiff ℝ m (Function.uncurry fun x t ↦ deriv (fun s ↦ g x s) t) := (contDiff_dir_c hg).2

/-- Mixed partial derivative symmetry for $C^2$ maps on $\mathbb{R}^2$. -/
theorem deriv_x_dt_comm_local {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x t : ℝ) :
    deriv (fun z ↦ deriv (fun s ↦ f (z, s)) t) x =
      deriv (fun s ↦ deriv (fun z ↦ f (z, s)) x) t := by
  have hsymm : IsSymmSndFDerivAt ℝ f (x, t) := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hdt (z : ℝ) : deriv (fun s ↦ f (z, s)) t = fderiv ℝ f (z, t) (0, 1) := by
    change deriv (f ∘ fun s ↦ (z, s)) t = _
    exact ((hf.differentiable (by decide) (z, t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pair_right z t)).deriv
  have hdx (s : ℝ) : deriv (fun z ↦ f (z, s)) x = fderiv ℝ f (x, s) (1, 0) := by
    change deriv (f ∘ fun z ↦ (z, s)) x = _
    exact ((hf.differentiable (by decide) (x, s)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_pair_left x s)).deriv
  have hd1 := hf.fderiv_right (m := 1) le_rfl
  have h1 : HasDerivAt (fun z ↦ fderiv ℝ f (z, t) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (x, t) (1, 0) (0, 1)) x := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
        (x, t) (hd1.differentiable (by decide) (x, t)).hasFDerivAt).comp_hasDerivAt x
        (hasDerivAt_pair_left x t)
  have h2 : HasDerivAt (fun s ↦ fderiv ℝ f (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (1, 0)) t := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
        (x, t) (hd1.differentiable (by decide) (x, t)).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_pair_right x t)
  simp_rw [hdt, hdx]; rw [h1.deriv, h2.deriv, hsymm.eq (1, 0) (0, 1)]

/-- Smoothness of `trajectoryBeta D a ω` of arbitrary order. -/
theorem contDiff_trajectoryBeta {n : WithTop ℕ∞} (D a ω : ℝ) :
    ContDiff ℝ n (Function.uncurry (trajectoryBeta D a ω)) := by
  change ContDiff ℝ n fun p : ℝ × ℝ ↦
    (a * ω / Real.sin (ω * D)) * Real.cos (ω * p.1) * Real.sin (ω * p.2)
  fun_prop

/-- Smoothness of `alphaBar D a ω α` inherited from `α`. -/
theorem contDiff_alphaBar_of_smooth {D a ω : ℝ} {n : WithTop ℕ∞} {α : ℝ → ℝ → ℝ}
    (hSmooth : ContDiff ℝ n (Function.uncurry α)) :
    ContDiff ℝ n (Function.uncurry (alphaBar D a ω α)) :=
  hSmooth.sub (contDiff_trajectoryBeta D a ω)

/-- Differentiation under the interval integral for $C^1$ integrands on $\mathbb{R}^2$. -/
theorem hasDerivAt_integral_of_contDiff1 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (a b t : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in a..b, g y s) (∫ y in a..b, deriv (fun s ↦ g y s) t) t := by
  have hgSwap : ContDiff ℝ 1 (Function.uncurry fun s y ↦ g y s) :=
    hg.comp (contDiff_snd.prodMk contDiff_fst)
  have hIntDeriv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s y ↦ g y s) (x₀ := t) (u := univ) Filter.univ_mem
    (a := a) (b := b) hgSwap.contDiffOn).hasDerivAt
  have hFderivInt : IntervalIntegrable (fun y ↦ fderiv ℝ (fun s ↦ g y s) t) volume a b := by
    have heq : (fun y ↦ fderiv ℝ (fun s ↦ g y s) t) =
        fun y ↦ (fderiv ℝ (Function.uncurry g) (y, t)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ) := funext fun y ↦
      ((hg.differentiable (by decide) (y, t)).hasFDerivAt.comp t
        ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))).fderiv
    rw [heq]
    exact (((hg.fderiv_right (m := 0) le_rfl).continuous.comp
      (continuous_id.prodMk (continuous_const (y := t)))).clm_comp
      continuous_const).intervalIntegrable a b
  have hEval : (∫ y in a..b, fderiv ℝ (fun s ↦ g y s) t) 1 =
      ∫ y in a..b, deriv (fun s ↦ g y s) t := by
    have hpt : ∀ y, (fderiv ℝ (fun s ↦ g y s) t) 1 = deriv (fun s ↦ g y s) t := fun y ↦
      (hasDerivAt_snd_c1 (m := 0) hg y t).deriv.symm
    simp only [intervalIntegral, sub_apply, ContinuousLinearMap.integral_apply hFderivInt.1,
      ContinuousLinearMap.integral_apply hFderivInt.2, hpt]
  rwa [hEval] at hIntDeriv

private lemma hasDerivAt_diag_c1 {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g))
    (y s c : ℝ) :
    HasDerivAt (fun r ↦ g r (c * r + s))
      (deriv (fun z ↦ g z (c * y + s)) y + c * deriv (fun q ↦ g y q) (c * y + s)) y := by
  have df1 : deriv (fun z ↦ g z (c * y + s)) y =
      fderiv ℝ (Function.uncurry g) (y, c * y + s) (1, 0) := by
    change deriv (Function.uncurry g ∘ fun z ↦ (z, c * y + s)) y = _
    exact ((hg.differentiable (by decide) (y, c * y + s)).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_pair_left y (c * y + s))).deriv
  have df2 : deriv (fun q ↦ g y q) (c * y + s) =
      fderiv ℝ (Function.uncurry g) (y, c * y + s) (0, 1) := by
    change deriv (Function.uncurry g ∘ fun q ↦ (y, q)) (c * y + s) = _
    exact ((hg.differentiable (by decide) (y, c * y + s)).hasFDerivAt.comp_hasDerivAt (c * y + s)
      (hasDerivAt_pair_right y (c * y + s))).deriv
  have harg : HasDerivAt (fun r ↦ (r, c * r + s)) ((1 : ℝ), c) y :=
    (hasDerivAt_id y).prodMk
      ((((hasDerivAt_id y).const_mul c).add_const s).congr_deriv (by ring))
  have hv : ((1 : ℝ), c) = (1, 0) + c • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  exact ((hg.differentiable (by decide) (y, c * y + s)).hasFDerivAt.comp_hasDerivAt y
    harg).congr_deriv (by
      change fderiv ℝ (Function.uncurry g) (y, c * y + s) ((1 : ℝ), c) = _
      rw [hv, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul,
        ← df1, ← df2])

/-- Global d'Alembert representation on $[0, D] \times \mathbb{R}$ for $C^2$ wave-equation
solutions satisfying the homogeneous Neumann boundary condition at $x = 0$. -/
theorem global_wave_eq_dalembert_of_neumann {D : ℝ} {u : ℝ → ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (Function.uncurry u))
    (hWave : ∀ x ∈ Icc (0 : ℝ) D, ∀ t : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t = deriv (fun z ↦ deriv (fun w ↦ u w t) z) x)
    (hNeumann : ∀ t : ℝ, deriv (fun z ↦ u z t) 0 = 0) :
    let ζ : ℝ → ℝ := fun s ↦ (1 / 2) * u 0 (s + D)
    ∀ x ∈ Icc (0 : ℝ) D, ∀ t : ℝ, u x t = ζ (t + x - D) + ζ (t - x - D) := by
  intro ζ x hx t
  let ux : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ u z s) y
  let ut : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun r ↦ u y r) s
  have ⟨hux1, hut1⟩ := contDiff_dir_c (m := 1) hu2
  have hDiag : ∀ c : ℝ, c = -1 ∨ c = 1 → ∀ y ∈ Icc (0 : ℝ) D, ∀ t₀ : ℝ,
      ut y (c * y + t₀) - c * ux y (c * y + t₀) = ut 0 t₀ - c * ux 0 t₀ := fun c hc y hy t₀ ↦ by
    have hhi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
      (f := fun r ↦ ut r (c * r + t₀) - c * ux r (c * r + t₀)) (f' := fun _ ↦ 0)
      (fun r hr ↦ by
        have hrD : r ∈ Icc (0 : ℝ) D :=
          ⟨(uIcc_of_le hy.1 ▸ hr).1, (uIcc_of_le hy.1 ▸ hr).2.trans hy.2⟩
        have hComm : deriv (fun z ↦ ut z (c * r + t₀)) r =
            deriv (fun q ↦ ux r q) (c * r + t₀) := by
          change deriv (fun z ↦ deriv (fun q ↦ Function.uncurry u (z, q)) (c * r + t₀)) r =
            deriv (fun q ↦ deriv (fun z ↦ Function.uncurry u (z, q)) r) (c * r + t₀)
          exact deriv_x_dt_comm_local hu2 r (c * r + t₀)
        refine ((hasDerivAt_diag_c1 hut1 r t₀ c).sub
          ((hasDerivAt_diag_c1 hux1 r t₀ c).const_mul c)).congr_deriv ?_
        have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> ring
        rw [hWave r hrD (c * r + t₀), hComm]
        calc deriv (fun q ↦ ux r q) (c * r + t₀) + c * deriv (fun z ↦ ux z (c * r + t₀)) r -
              c * (deriv (fun z ↦ ux z (c * r + t₀)) r +
                c * deriv (fun q ↦ ux r q) (c * r + t₀))
              = (1 - c * c) * deriv (fun q ↦ ux r q) (c * r + t₀) := by ring
          _ = 0 := by rw [hc2, sub_self, zero_mul])
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, mul_zero, zero_add] at hhi; linarith
  have huxEq (y : ℝ) (hy : y ∈ Icc (0 : ℝ) D) :
      ux y t = (1 / 2) * (ut 0 (t + y) - ut 0 (t - y)) := by
    have h1 := hDiag (-1) (Or.inl rfl) y hy (t + y); have h2 := hDiag 1 (Or.inr rfl) y hy (t - y)
    have hn1 : ux 0 (t + y) = 0 := hNeumann (t + y)
    have hn2 : ux 0 (t - y) = 0 := hNeumann (t - y)
    rw [show (-1 : ℝ) * y + (t + y) = t by ring] at h1
    rw [show (1 : ℝ) * y + (t - y) = t by ring] at h2
    rw [hn1] at h1; rw [hn2] at h2; linarith
  have hInt : (∫ y in (0 : ℝ)..x, ux y t) = u x t - u 0 t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (f := fun z ↦ u z t)
      (fun z _ ↦ hasDerivAt_fst_c1 (m := 1) hu2 z t)
      ((hux1.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 x)
  have hInt2 : (∫ y in (0 : ℝ)..x, (1 / 2) * (ut 0 (t + y) - ut 0 (t - y))) =
      (1 / 2) * (u 0 (t + x) + u 0 (t - x)) - u 0 t := by
    have hu0 (r : ℝ) : HasDerivAt (fun s ↦ u 0 s) (ut 0 r) r := hasDerivAt_snd_c1 (m := 1) hu2 0 r
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (f := fun y ↦ (1 / 2) * (u 0 (t + y) + u 0 (t - y)))
      (f' := fun y ↦ (1 / 2) * (ut 0 (t + y) - ut 0 (t - y)))
      (fun y _ ↦ by
        have d1 : HasDerivAt (fun y ↦ u 0 (t + y)) (ut 0 (t + y)) y :=
          ((hu0 (t + y)).scomp y ((hasDerivAt_const y t).add (hasDerivAt_id y))).congr_deriv
            (by ring)
        have d2 : HasDerivAt (fun y ↦ u 0 (t - y)) (-ut 0 (t - y)) y :=
          ((hu0 (t - y)).scomp y ((hasDerivAt_const y t).sub (hasDerivAt_id y))).congr_deriv
            (by ring)
        exact ((d1.add d2).const_mul (1 / 2)).congr_deriv (by ring))
      ((continuous_const.mul (((hut1.continuous.comp (continuous_const.prodMk
        (continuous_const.add continuous_id))).sub (hut1.continuous.comp
        (continuous_const.prodMk (continuous_const.sub continuous_id)))))).intervalIntegrable
          0 x)
    simp only [add_zero, sub_zero] at hftc; linarith
  have hcongr := intervalIntegral.integral_congr (a := 0) (b := x) (μ := volume) fun y hy ↦
    huxEq y ⟨(uIcc_of_le hx.1 ▸ hy).1, (uIcc_of_le hx.1 ▸ hy).2.trans hx.2⟩
  dsimp only [ζ]
  rw [show t + x - D + D = t + x by ring, show t - x - D + D = t - x by ring]
  linarith

/-! ### Section 4: Lift to `IsGlobalClosedLoopSplitESC`, Local Uniqueness & $O(1/\omega)$ Bounds -/

private lemma periodic_const_mul_add_dalembert {D T : ℝ} {ζ : ℝ → ℝ}
    (hPer : Function.Periodic ζ T) :
    ∀ x, Function.Periodic (fun t ↦ ζ (t + x - D) + ζ (t - x - D)) T := fun x t ↦ by
  dsimp only
  rw [show t + T + x - D = (t + x - D) + T by ring,
    show t + T - x - D = (t - x - D) + T by ring, hPer _, hPer _]

private lemma hasDerivAt_shift_t {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (a b t : ℝ) :
    HasDerivAt (fun s ↦ f (s + a - b)) (f' (t + a - b)) t :=
  ((hf (t + a - b)).comp t (((hasDerivAt_id' t).add_const a).sub_const b)).congr_deriv (by ring)

private lemma hasDerivAt_shift_t_sub {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (a b t : ℝ) : HasDerivAt (fun s ↦ f (s - a - b)) (f' (t - a - b)) t :=
  ((hf (t - a - b)).comp t (((hasDerivAt_id' t).sub_const a).sub_const b)).congr_deriv (by ring)

private lemma hasDerivAt_shift_x_add {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (t b x : ℝ) : HasDerivAt (fun z ↦ f (t + z - b)) (f' (t + x - b)) x :=
  ((hf (t + x - b)).comp x (((hasDerivAt_id' x).const_add t).sub_const b)).congr_deriv (by ring)

private lemma hasDerivAt_shift_x_sub {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (t b x : ℝ) : HasDerivAt (fun z ↦ f (t - z - b)) (-f' (t - x - b)) x :=
  ((hf (t - x - b)).comp x
    (by simpa using ((hasDerivAt_id' x).const_sub t).sub_const b)).congr_deriv (by ring)

private lemma dalembert_wave_and_neumann {D : ℝ} {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 3 Φ) :
    let ψ : ℝ → ℝ → ℝ := fun x t ↦ Φ (t + x - D) + Φ (t - x - D)
    ContDiff ℝ 3 (Function.uncurry ψ) ∧
      (∀ x t, deriv (fun s ↦ deriv (fun r ↦ ψ x r) s) t =
        deriv (fun z ↦ deriv (fun w ↦ ψ w t) z) x) ∧
      (∀ t, deriv (fun z ↦ ψ z t) 0 = 0) := by
  intro ψ
  have hψCD : ContDiff ℝ 3 (Function.uncurry ψ) := by
    change ContDiff ℝ 3 fun p : ℝ × ℝ ↦ Φ (p.2 + p.1 - D) + Φ (p.2 - p.1 - D)
    exact (hΦ.comp ((contDiff_snd.add contDiff_fst).sub contDiff_const)).add
      (hΦ.comp ((contDiff_snd.sub contDiff_fst).sub contDiff_const))
  have hΦd (s : ℝ) : HasDerivAt Φ (deriv Φ s) s := (hΦ.differentiable (by decide) s).hasDerivAt
  have hΦ2 : ContDiff ℝ 2 (deriv Φ) := (contDiff_succ_iff_deriv.mp hΦ).2.2
  have hΦdd (s : ℝ) : HasDerivAt (deriv Φ) (deriv (deriv Φ) s) s :=
    (hΦ2.differentiable (by decide) s).hasDerivAt
  have hDx (x t : ℝ) : deriv (fun z ↦ ψ z t) x = deriv Φ (t + x - D) - deriv Φ (t - x - D) := by
    have d1 := hasDerivAt_shift_x_add hΦd t D x
    have d2 := hasDerivAt_shift_x_sub hΦd t D x
    exact ((d1.add d2).congr_deriv (by ring)).deriv
  have hDt (x t : ℝ) : deriv (fun s ↦ ψ x s) t = deriv Φ (t + x - D) + deriv Φ (t - x - D) :=
    ((hasDerivAt_shift_t hΦd x D t).add (hasDerivAt_shift_t_sub hΦd x D t)).deriv
  refine ⟨hψCD, fun x t ↦ ?_, fun t ↦ by rw [hDx 0 t, add_zero, sub_zero, sub_self]⟩
  rw [show (fun s ↦ deriv (fun r ↦ ψ x r) s) = fun s ↦ deriv Φ (s + x - D) + deriv Φ (s - x - D)
      from funext (hDt x),
    show (fun z ↦ deriv (fun w ↦ ψ w t) z) = fun z ↦ deriv Φ (t + z - D) - deriv Φ (t - z - D)
      from funext fun z ↦ hDx z t]
  have hd1 := ((hasDerivAt_shift_t hΦdd x D t).add (hasDerivAt_shift_t_sub hΦdd x D t)).deriv
  have hd2 := ((hasDerivAt_shift_x_add hΦdd t D x).sub (hasDerivAt_shift_x_sub hΦdd t D x)).deriv
  change deriv (fun s ↦ deriv Φ (s + x - D) + deriv Φ (s - x - D)) t = _ at hd1
  change deriv (fun z ↦ deriv Φ (t + z - D) - deriv Φ (t - z - D)) x = _ at hd2
  rw [hd1, hd2]; ring

private lemma wave_eq_add_mul_trajectoryBeta {D a ω cβ : ℝ} {f g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (hEq : ∀ x t, f x t = g x t + cβ * trajectoryBeta D a ω x t)
    (hW : ∀ x ∈ Icc (0 : ℝ) D, ∀ t,
      deriv (fun s ↦ deriv (fun r ↦ g x r) s) t = deriv (fun z ↦ deriv (fun w ↦ g w t) z) x) :
    ∀ x ∈ Icc (0 : ℝ) D, ∀ t,
      deriv (fun s ↦ deriv (fun r ↦ f x r) s) t = deriv (fun z ↦ deriv (fun w ↦ f w t) z) x := by
  intro x hx t
  let bt (z r : ℝ) := cβ * ((a * ω ^ 2 / Real.sin (ω * D)) * Real.cos (ω * z) * Real.cos (ω * r))
  let bx (z r : ℝ) := cβ * (-(a * ω ^ 2 / Real.sin (ω * D)) * Real.sin (ω * z) * Real.sin (ω * r))
  have hdT (s : ℝ) : deriv (fun r ↦ f x r) s = deriv (fun r ↦ g x r) s + bt x s := by
    rw [show (fun r ↦ f x r) = fun r ↦ g x r + cβ * trajectoryBeta D a ω x r from funext (hEq x)]
    have d : HasDerivAt (fun r ↦ g x r + cβ * trajectoryBeta D a ω x r) _ s :=
      (hasDerivAt_snd_c1 (m := 2) hg x s).add
        ((hasDerivAt_trajectoryBeta_t D a ω x s).const_mul cβ)
    exact d.deriv
  have hdX (z : ℝ) : deriv (fun w ↦ f w t) z = deriv (fun w ↦ g w t) z + bx z t := by
    rw [show (fun w ↦ f w t) = fun w ↦ g w t + cβ * trajectoryBeta D a ω w t from
      funext fun w ↦ hEq w t]
    have d : HasDerivAt (fun w ↦ g w t + cβ * trajectoryBeta D a ω w t) _ z :=
      (hasDerivAt_fst_c1 (m := 2) hg z t).add
        ((hasDerivAt_trajectoryBeta_x D a ω z t).const_mul cβ)
    exact d.deriv
  have hβtt : HasDerivAt (fun s ↦ bt x s) (cβ * (-ω ^ 2 * trajectoryBeta D a ω x t)) t := by
    have d := (hasDerivAt_trajectoryBeta_tt D a ω x t).const_mul cβ
    simp_rw [deriv_trajectoryBeta_t] at d; exact d
  have hβxx : HasDerivAt (fun z ↦ bx z t) (cβ * (-ω ^ 2 * trajectoryBeta D a ω x t)) x := by
    have d := (hasDerivAt_trajectoryBeta_xx D a ω x t).const_mul cβ
    simp_rw [deriv_trajectoryBeta_x] at d; exact d
  have h1 := ((hasDerivAt_snd_c1 (m := 1) (contDiff_dt_of_contDiff (m := 2) hg) x t).add hβtt).deriv
  have h2 := ((hasDerivAt_fst_c1 (m := 1) (contDiff_dx_of_contDiff (m := 2) hg) x t).add hβxx).deriv
  change deriv (fun s ↦ deriv (fun r ↦ g x r) s + bt x s) t = _ at h1
  change deriv (fun z ↦ deriv (fun w ↦ g w t) z + bx z t) x = _ at h2
  rw [funext hdT, funext hdX, h1, h2, hW x hx t]

/-- Constructive existence, local uniqueness, and uniform $O(1/\omega)$ bounds (`\eqref{vasco}` and
`\eqref{eq:output8}`) for the $\Pi$-periodic global solution of `IsGlobalClosedLoopSplitESC`. -/
theorem exists_periodic_closedLoopSplitESC {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hc : 4 * (-D * (K * H)) < c) :
    let P := mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hc
    ∀ {ω : ℝ}, P.ωBar_orb < ω → IsNonResonantFreq D ω →
      ∃ (αPi : ℝ → ℝ → ℝ) (θPi ΘPi ξPi : ℝ → ℝ),
        IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H αPi θPi ΘPi ξPi ∧
        (∀ x, Function.Periodic (αPi x) (ODE.ditherPeriod ω)) ∧
        Function.Periodic θPi (ODE.ditherPeriod ω) ∧
        Function.Periodic ΘPi (ODE.ditherPeriod ω) ∧
        Function.Periodic ξPi (ODE.ditherPeriod ω) ∧
        (∀ t, (vartheta a ω thetaStar ΘPi t ^ 2 +
          (∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t ^ 2) +
          ξPi t ^ 2) ^ (1 / 2 : ℝ) ≤ P.M_orb / ω) ∧
        (∀ t, |thetaHat D a ω θPi t - thetaStar / D| ≤ P.M_orb / ω) ∧
        (∀ (α' : ℝ → ℝ → ℝ) (θ' Θ' ξ' : ℝ → ℝ),
          IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α' θ' Θ' ξ' →
          (∀ x, Function.Periodic (α' x) (ODE.ditherPeriod ω)) →
          Function.Periodic θ' (ODE.ditherPeriod ω) →
          Function.Periodic Θ' (ODE.ditherPeriod ω) →
          Function.Periodic ξ' (ODE.ditherPeriod ω) →
          (∀ t, |backsteppingZ D c₀ (vartheta a ω thetaStar Θ')
              (fun x s ↦ deriv (alphaBar D a ω α' x) s) t| ≤ 1 ∧ |ξ' t| ≤ 1) →
          (∀ t, ξ' t = ξPi t) ∧ (∀ t, Θ' t = ΘPi t) ∧ (∀ t, θ' t = θPi t) ∧
            (∀ x ∈ Icc (0 : ℝ) D, ∀ t, α' x t = αPi x t)) := by
  intro P ω hωGt hFreq
  have hω : 0 < ω := P.hω_pos.trans hωGt
  set T := ODE.ditherPeriod ω; have hT : 0 < T := ODE.ditherPeriod_pos hω
  obtain ⟨⟨ZPi, ξPi⟩, ⟨_, hZPer, hξPer, hZDeriv, hξDeriv, hNormLe, hξCD3, hζCD3, _, hIntζ⟩,
    hCoreUniq⟩ := exists_periodic_orbit_core hD ha hc₀ hK hH hc hωGt
  set ζPi := periodicWaveZeta c₀ D ξPi; set LPi := waveOpL c₀ D ζPi
  let Φζ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (ζPi : ℝ → ℝ) s
  have hΦζDeriv (t : ℝ) : HasDerivAt Φζ (ζPi t) t :=
    intervalIntegral.integral_hasDerivAt_right (ζPi.continuous.intervalIntegrable 0 t)
      (ζPi.continuous.stronglyMeasurableAtFilter _ _) ζPi.continuous.continuousAt
  have hΦζCD4 : ContDiff ℝ 4 Φζ := contDiff_of_hasDerivAt hΦζDeriv hζCD3
  have hΦζPer : Function.Periodic Φζ T :=
    periodic_antideriv_of_integral_zero ζPi.continuous (periodic_periodicWaveZeta hc₀ D hξPer) hIntζ
  set C₀ : ℝ := (ZPi 0 - LPi 0 + thetaStar -
    ∫ y in (0 : ℝ)..D, (Φζ (y - D) + Φζ (-y - D))) / D
  let ψ : ℝ → ℝ → ℝ := fun x t ↦ Φζ (t + x - D) + Φζ (t - x - D)
  let αBarPi : ℝ → ℝ → ℝ := fun x t ↦ ψ x t + C₀
  let αPi : ℝ → ℝ → ℝ := fun x t ↦ αBarPi x t + trajectoryBeta D a ω x t
  let θPi : ℝ → ℝ := fun t ↦ αPi D t
  let ΘPi : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..D, αPi y t
  let uPi : ℝ → ℝ → ℝ := fun x s ↦ deriv (alphaBar D a ω αPi x) s
  obtain ⟨hψCD, hψWave, hψNeu⟩ := dalembert_wave_and_neumann (D := D) (hΦζCD4.of_le (by decide))
  have hαBarCD3 : ContDiff ℝ 3 (Function.uncurry αBarPi) := hψCD.add contDiff_const
  have hBetaCD3 : ContDiff ℝ 3 (Function.uncurry (trajectoryBeta D a ω)) :=
    contDiff_trajectoryBeta D a ω
  have hαPiCD3 : ContDiff ℝ 3 (Function.uncurry αPi) := hαBarCD3.add hBetaCD3
  have hαBarEq (x t : ℝ) : alphaBar D a ω αPi x t = αBarPi x t := by rw [alphaBar_apply]; ring
  have huPiEq (x t : ℝ) : uPi x t = ζPi (t + x - D) + ζPi (t - x - D) := by
    rw [show uPi x = deriv (fun s ↦ Φζ (s + x - D) + Φζ (s - x - D) + C₀) from
      congrArg deriv (funext fun s ↦ hαBarEq x s)]
    exact (((hasDerivAt_shift_t hΦζDeriv x D t).add
      (hasDerivAt_shift_t_sub hΦζDeriv x D t)).add_const C₀).deriv
  have huPiCD2 : ContDiff ℝ 2 (Function.uncurry uPi) := by
    rw [show Function.uncurry uPi = fun p : ℝ × ℝ ↦
        (ζPi : ℝ → ℝ) (p.2 + p.1 - D) + (ζPi : ℝ → ℝ) (p.2 - p.1 - D) from
      funext fun p ↦ huPiEq p.1 p.2]
    have hζ2 : ContDiff ℝ 2 (ζPi : ℝ → ℝ) := hζCD3.of_le (by decide)
    exact (hζ2.comp ((contDiff_snd.add contDiff_fst).sub contDiff_const)).add
      (hζ2.comp ((contDiff_snd.sub contDiff_fst).sub contDiff_const))
  have hDalProps (t : ℝ) :=
    (funext fun x ↦ funext fun s ↦ (huPiEq x s).symm :
      (fun x s ↦ ζPi (s + x - D) + ζPi (s - x - D)) = uPi) ▸
    waveOpL_eq_backstepping_of_dalembert (c₀ := c₀) (D := D) (hζCD3.of_le (by decide)) t
  have hϑPiDeriv (t : ℝ) : HasDerivAt (fun s ↦ (∫ y in (0 : ℝ)..D, αBarPi y s) - thetaStar)
      (∫ y in (0 : ℝ)..D, uPi y t) t :=
    ((hasDerivAt_integral_of_contDiff1 (hαBarCD3.of_le (by decide)) 0 D t).sub_const
      thetaStar).congr_deriv (intervalIntegral.integral_congr fun y _ ↦ by
        dsimp only [uPi]; rw [show alphaBar D a ω αPi y = αBarPi y from funext fun s ↦ hαBarEq y s])
  have hLPiDeriv (t : ℝ) : HasDerivAt LPi (D * ξPi t - ∫ y in (0 : ℝ)..D, uPi y t) t := by
    have hd := hasDerivAt_waveOpL c₀ D ζPi.continuous t
    rwa [periodicWaveZeta_difference_eq hc₀ D ξPi t, ← (hDalProps t).1] at hd
  have hZϑL (t : ℝ) : (∫ y in (0 : ℝ)..D, αBarPi y t) - thetaStar = ZPi t - LPi t := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ ↦ (0 : ℝ))
      (fun s _ ↦ (((hϑPiDeriv s).add (hLPiDeriv s)).sub (hZDeriv s)).congr_deriv
        (show (∫ y in (0 : ℝ)..D, uPi y s) + (D * ξPi s - ∫ y in (0 : ℝ)..D, uPi y s) -
          D * ξPi s = 0 by ring)) (continuous_const.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_zero] at hi
    change 0 = ((∫ y in (0 : ℝ)..D, αBarPi y t) - thetaStar + LPi t - ZPi t) -
      ((∫ y in (0 : ℝ)..D, αBarPi y 0) - thetaStar + LPi 0 - ZPi 0) at hi
    have h1 : IntervalIntegrable (fun y ↦ Φζ (y - D) + Φζ (-y - D)) volume 0 D :=
      ((hΦζCD4.continuous.comp (continuous_id.sub continuous_const)).add
        (hΦζCD4.continuous.comp (continuous_id.neg.sub continuous_const))).intervalIntegrable 0 D
    have h0 : (∫ y in (0 : ℝ)..D, αBarPi y 0) - thetaStar + LPi 0 - ZPi 0 = 0 := by
      dsimp only [αBarPi, ψ]
      rw [show (fun y ↦ Φζ (0 + y - D) + Φζ (0 - y - D) + C₀) =
            fun y ↦ (Φζ (y - D) + Φζ (-y - D)) + C₀ from funext fun y ↦ by rw [zero_add, zero_sub],
        intervalIntegral.integral_add h1 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [C₀]; field_simp [hD.ne']; ring
    linarith
  have hαBarPiWave : ∀ x ∈ Icc (0 : ℝ) D, ∀ t,
      deriv (fun s ↦ deriv (fun r ↦ αBarPi x r) s) t =
        deriv (fun z ↦ deriv (fun w ↦ αBarPi w t) z) x := fun x _ t ↦ by
    rw [show (fun s ↦ deriv (fun r ↦ αBarPi x r) s) = fun s ↦ deriv (fun r ↦ ψ x r) s from
        funext fun s ↦ ((hasDerivAt_snd_c1 (m := 2) hψCD x s).add_const C₀).deriv,
      show (fun z ↦ deriv (fun w ↦ αBarPi w t) z) = fun z ↦ deriv (fun w ↦ ψ w t) z from
        funext fun z ↦ ((hasDerivAt_fst_c1 (m := 2) hψCD z t).add_const C₀).deriv, hψWave x t]
  have hαPiWave : ∀ x ∈ Icc (0 : ℝ) D, ∀ t : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ αPi x r) s) t =
        deriv (fun z ↦ deriv (fun w ↦ αPi w t) z) x :=
    wave_eq_add_mul_trajectoryBeta (cβ := 1) hαBarCD3 (fun x t ↦ by dsimp only [αPi]; ring)
      hαBarPiWave
  have hαPiNeumann (t : ℝ) : deriv (fun z ↦ αPi z t) 0 = 0 := by
    have h := (((hasDerivAt_fst_c1 (m := 2) hψCD 0 t).add_const C₀).add
      (hasDerivAt_trajectoryBeta_x D a ω 0 t)).deriv
    change deriv (fun z ↦ αPi z t) 0 = _ at h; rw [h, hψNeu t]; simp
  have hϑPiEq (t : ℝ) : vartheta a ω thetaStar ΘPi t = ZPi t - LPi t := by
    have hΘEq : ΘPi t = (∫ y in (0 : ℝ)..D, αBarPi y t) + ODE.sinusoidalDither a ω t := by
      have h1 : IntervalIntegrable (fun y ↦ αBarPi y t) volume 0 D :=
        (hαBarCD3.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 D
      have h2 : IntervalIntegrable (fun y ↦ trajectoryBeta D a ω y t) volume 0 D :=
        (hBetaCD3.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 D
      dsimp only [ΘPi, αPi]
      rw [intervalIntegral.integral_add h1 h2, integral_trajectoryBeta_eq hFreq]
    rw [vartheta_apply, capThetaHat_apply, hΘEq]; linarith [hZϑL t]
  have hθHatSimp (t : ℝ) : D * thetaHat D a ω θPi t - thetaStar =
      ZPi t - D * c₀ * ∫ y in (0 : ℝ)..D, uPi y t := by
    have hBarWave : ∀ y ∈ Icc (0 : ℝ) D,
        deriv (fun s ↦ uPi y s) t = deriv (fun z ↦ deriv (fun w ↦ αBarPi w t) z) y := fun y hy ↦ by
      rw [show uPi y = fun s ↦ deriv (fun r ↦ αBarPi y r) s from
        funext fun s ↦ congrArg (deriv · s) (funext fun r ↦ hαBarEq y r)]
      exact hαBarPiWave y hy t
    have hNeuBar : deriv (fun w ↦ αBarPi w t) 0 = 0 := by
      have h := ((hasDerivAt_fst_c1 (m := 2) hψCD 0 t).add_const C₀).deriv
      change deriv (fun w ↦ αBarPi w t) 0 = _ at h; rw [h, hψNeu t]
    have hIBP := integral_backsteppingG_mul_dt_u (θHatVal := thetaHat D a ω θPi t)
      (ϑVal := ZPi t - LPi t) (thetaStar := thetaStar) hD.le hBarWave
      (fun y _ ↦ hasDerivAt_fst_c1 (m := 2) hαBarCD3 y t)
      (fun y _ ↦ hasDerivAt_fst_c1 (m := 1) (contDiff_dx_of_contDiff (m := 2) hαBarCD3) y t)
      ((contDiff_dx_of_contDiff (m := 1) (contDiff_dx_of_contDiff (m := 2)
        hαBarCD3)).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn hNeuBar
      (by simp only [thetaHat_apply, θPi, αPi, perturbationSignal_def, trajectoryBeta_apply]; ring)
      (hZϑL t).symm
    have h2 := (hDalProps t).2.2; rw [deriv_backsteppingG_self] at h2; linarith
  have hDotThetaHat (t : ℝ) :
      HasDerivAt (thetaHat D a ω θPi) (splitFilterBoundaryControl D c₀ ξPi uPi t) t := by
    rw [show thetaHat D a ω θPi = fun s ↦ (ZPi s - D * c₀ * (∫ y in (0 : ℝ)..D, uPi y s) +
        thetaStar) / D from funext fun s ↦ by have hs := hθHatSimp s; field_simp [hD.ne']; linarith]
    have hUInt := hasDerivAt_integral_of_contDiff1 (huPiCD2.of_le (by decide)) 0 D t
    refine ((((hZDeriv t).sub (hUInt.const_mul (D * c₀))).add_const thetaStar).div_const
      D).congr_deriv (by rw [splitFilterBoundaryControl_apply]; field_simp [hD.ne'])
  have hFilterOde (t : ℝ) : HasDerivAt ξPi (-c * ξPi t +
      c * demodulatedFilterTarget D a ω c₀ K yStar thetaStar H θPi ΘPi uPi t) t := by
    have hSub : -deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, uPi y t) +
        D * thetaHat D a ω θPi t - ΘPi t + ODE.sinusoidalDither a ω t = LPi t := by
      have h1 := hθHatSimp t; have h2 := hϑPiEq t; rw [deriv_backsteppingG_self]
      have hd : ΘPi t - ODE.sinusoidalDither a ω t - thetaStar = ZPi t - LPi t := by
        simpa [vartheta_apply, capThetaHat_apply] using h2
      linarith
    rw [demodulatedFilterTarget_apply, staticMap_eq_ditheredQuadraticOutput, hϑPiEq t, hSub,
      demodulated_eq_kh_add_osc ha K yStar H ω (ZPi t - LPi t) (LPi t)]
    exact (hξDeriv t).congr_deriv (by ring)
  have hGlobal : IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H αPi θPi ΘPi ξPi :=
    { input_eq_integral := fun _ ↦ rfl, smooth_alpha := hαPiCD3, wave_eq := hαPiWave,
      neumann_zero := hαPiNeumann, dirichlet_D := fun _ ↦ rfl,
      dot_thetaHat := hDotThetaHat, filter_ode := hFilterOde }
  have hαPer (x t : ℝ) : αPi x (t + T) = αPi x t := by
    have hp := periodic_const_mul_add_dalembert (D := D) hΦζPer x t
    have hs : Real.sin (ω * (t + T)) = Real.sin (ω * t) := by
      rw [mul_add, ODE.mul_ditherPeriod hω.ne', Real.sin_add_two_pi]
    exact congrArg₂ (· + ·) (congrArg (· + C₀) hp) (by simp only [trajectoryBeta_apply, hs])
  have hθPer : Function.Periodic θPi T := hαPer D
  have hΘPer : Function.Periodic ΘPi T := fun t ↦
    intervalIntegral.integral_congr fun y _ ↦ hαPer y t
  set M_ζ := ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹
  set M_L := 2 * D ^ 2 * (c₀ + 1) * M_ζ
  have hμ : 0 < 1 - |waveReflectionMu c₀| := sub_pos.mpr (abs_waveReflectionMu_lt_one hc₀)
  have hMζ : 0 ≤ M_ζ := by dsimp only [M_ζ]; positivity
  have hML : 0 ≤ M_L := by dsimp only [M_L]; positivity
  have hZNorm : ‖ZPi‖ ≤ P.C_orb / ω := (le_max_left _ _).trans hNormLe
  have hξNorm : ‖ξPi‖ ≤ P.C_orb / ω := (le_max_right _ _).trans hNormLe
  have hζPt (s : ℝ) : |ζPi s| ≤ M_ζ * (P.C_orb / ω) := by
    simpa only [Real.norm_eq_abs] using (ζPi.norm_coe_le_norm s).trans
      ((norm_periodicWaveZeta_le hc₀ D ξPi).trans (mul_le_mul_of_nonneg_left hξNorm hMζ))
  have hLPt (t : ℝ) : |LPi t| ≤ M_L * (P.C_orb / ω) := by
    simpa only [M_L, mul_assoc] using abs_waveOpL_le hc₀.le hD.le (fun s _ ↦ hζPt s) (t := t)
  have hZPt (t : ℝ) : |ZPi t| ≤ P.C_orb / ω :=
    (Real.norm_eq_abs (ZPi t) ▸ ZPi.norm_coe_le_norm t).trans hZNorm
  have hξPt (t : ℝ) : |ξPi t| ≤ P.C_orb / ω :=
    (Real.norm_eq_abs (ξPi t) ▸ ξPi.norm_coe_le_norm t).trans hξNorm
  have hϑBnd (t : ℝ) : |vartheta a ω thetaStar ΘPi t| ≤ (1 + M_L) * (P.C_orb / ω) := by
    rw [hϑPiEq t]; exact (abs_sub _ _).trans ((add_le_add (hZPt t) (hLPt t)).trans_eq (by ring))
  have hMorbDef := mkPeriodicOrbitConstants_M_orb (yStar := yStar) (thetaStar := thetaStar)
    hD ha hc₀ hK hH hc
  have hL2Bnd (t : ℝ) : (vartheta a ω thetaStar ΘPi t ^ 2 +
      (∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t ^ 2) +
      ξPi t ^ 2) ^ (1 / 2 : ℝ) ≤ P.M_orb / ω := by
    have huPt (y : ℝ) : deriv (alphaBar D a ω αPi y) t ^ 2 ≤ (2 * M_ζ * (P.C_orb / ω)) ^ 2 := by
      have h1 : |uPi y t| ≤ 2 * M_ζ * (P.C_orb / ω) := by
        rw [huPiEq y t]; exact (abs_add_le _ _).trans ((add_le_add (hζPt _) (hζPt _)).trans_eq
          (by ring))
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hIntLe : (∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t ^ 2) ≤
        (2 * M_ζ * Real.sqrt D * (P.C_orb / ω)) ^ 2 := by
      have hm := intervalIntegral.integral_mono_on hD.le (((huPiCD2.continuous.comp
        (continuous_id.prodMk continuous_const)).pow 2).intervalIntegrable 0 D)
        (intervalIntegrable_const (μ := volume)) fun y _ ↦ huPt y
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      exact hm.trans_eq (by
        rw [show (2 * M_ζ * Real.sqrt D * (P.C_orb / ω)) ^ 2 =
          (2 * M_ζ) ^ 2 * Real.sqrt D ^ 2 * (P.C_orb / ω) ^ 2 by ring, Real.sq_sqrt hD.le]; ring)
    have hsq : Real.sqrt ((1 + M_L) ^ 2 + (2 * M_ζ * Real.sqrt D) ^ 2 + 1) ^ 2 =
        (1 + M_L) ^ 2 + (2 * M_ζ * Real.sqrt D) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have ht1 : vartheta a ω thetaStar ΘPi t ^ 2 ≤ ((1 + M_L) * (P.C_orb / ω)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hϑBnd t) 2
    have ht3 : ξPi t ^ 2 ≤ (P.C_orb / ω) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hξPt t) 2
    have hSum : vartheta a ω thetaStar ΘPi t ^ 2 +
        (∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t ^ 2) + ξPi t ^ 2 ≤
        (Real.sqrt ((1 + M_L) ^ 2 + (2 * M_ζ * Real.sqrt D) ^ 2 + 1) * (P.C_orb / ω)) ^ 2 := by
      rw [mul_pow, hsq]; exact (add_le_add (add_le_add ht1 hIntLe) ht3).trans_eq (by ring)
    rw [← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_sqrt hSum).trans ?_
    rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg P.hC_pos.le hω.le)), hMorbDef,
      mul_div_assoc]
    dsimp only [M_L, M_ζ]
    exact mul_le_mul_of_nonneg_right
      (by linarith [div_nonneg hML hD.le, div_nonneg zero_le_one hD.le])
      (div_nonneg P.hC_pos.le hω.le)
  have hθBnd (t : ℝ) : |thetaHat D a ω θPi t - thetaStar / D| ≤ P.M_orb / ω := by
    have hEq : thetaHat D a ω θPi t - thetaStar / D =
        (ZPi t - D * c₀ * ∫ y in (0 : ℝ)..D, uPi y t) / D := by
      have hs := hθHatSimp t; field_simp [hD.ne']; linarith
    have hIntULe : |∫ y in (0 : ℝ)..D, uPi y t| ≤ D * (2 * M_ζ * (P.C_orb / ω)) := by
      have hm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := D)
        (C := 2 * M_ζ * (P.C_orb / ω)) (f := fun y ↦ uPi y t) fun y _ ↦ by
          rw [Real.norm_eq_abs, huPiEq y t]
          exact (abs_add_le _ _).trans ((add_le_add (hζPt _) (hζPt _)).trans_eq (by ring))
      rwa [Real.norm_eq_abs, sub_zero, abs_of_pos hD, mul_comm] at hm
    have hc₀Le : 2 * D * c₀ * M_ζ ≤ M_L / D := by
      rw [le_div_iff₀ hD]; dsimp only [M_L]; nlinarith [sq_nonneg D]
    rw [hEq, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have h2 : |D * c₀ * ∫ y in (0 : ℝ)..D, uPi y t| ≤ D * (M_L / D) * (P.C_orb / ω) := by
      rw [abs_mul, abs_mul, abs_of_pos hD, abs_of_pos hc₀]
      have hm1 := mul_le_mul_of_nonneg_left hIntULe (by positivity : 0 ≤ D * c₀)
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₀Le hD.le)
        (div_nonneg P.hC_pos.le hω.le)
      linarith [show D * c₀ * (D * (2 * M_ζ * (P.C_orb / ω))) =
        D * (2 * D * c₀ * M_ζ) * (P.C_orb / ω) by ring]
    have hMLD : P.C_orb / ω + D * (M_L / D) * (P.C_orb / ω) =
        (1 / D + M_L / D) * P.C_orb / ω * D := by field_simp [hD.ne']
    refine ((abs_sub _ _).trans (add_le_add (hZPt t) h2)).trans ?_
    rw [hMLD, hMorbDef]; dsimp only [M_L, M_ζ]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))
      P.hC_pos.le) hω.le) hD.le
  refine ⟨αPi, θPi, ΘPi, ξPi, hGlobal, hαPer, hθPer, hΘPer, hξPer, hL2Bnd, hθBnd, ?_⟩
  intro α' θ' Θ' ξ' hGl' hα'Per hθ'Per hΘ'Per hξ'Per hBall'
  have hCls' := hGl'.toIsClosedLoopSplitESC
  let u' : ℝ → ℝ → ℝ := fun x s ↦ deriv (alphaBar D a ω α' x) s
  let Z' : ℝ → ℝ := backsteppingZ D c₀ (vartheta a ω thetaStar Θ') u'
  have hBar'3 := contDiff_alphaBar_of_smooth (D := D) (a := a) (ω := ω) hGl'.smooth_alpha
  have hu'2 := contDiff_dt_of_contDiff (m := 2) hBar'3
  have hBarDx2 := contDiff_dx_of_contDiff (m := 2) hBar'3
  have hBar'Wave := wave_eq_add_mul_trajectoryBeta (a := a) (ω := ω) (cβ := -1)
    (f := alphaBar D a ω α') hGl'.smooth_alpha (fun x t ↦ by rw [alphaBar_apply]; ring)
    hGl'.wave_eq
  have hu'Wave : ∀ x ∈ Icc (0 : ℝ) D, ∀ t,
      deriv (fun s ↦ deriv (fun r ↦ u' x r) s) t = deriv (fun z ↦ deriv (fun w ↦ u' w t) z) x := by
    intro x hx t
    have hfn1 : (fun z ↦ deriv (fun w ↦ u' w t) z) =
        fun z ↦ deriv (fun s ↦ deriv (fun w ↦ alphaBar D a ω α' w s) z) t :=
      funext fun z ↦ deriv_x_dt_comm_local (hBar'3.of_le (by decide)) z t
    have hfn2 : (fun s ↦ deriv (fun z ↦ deriv (fun w ↦ alphaBar D a ω α' w s) z) x) =
        fun s ↦ deriv (fun r ↦ u' x r) s := funext fun s ↦ (hBar'Wave x hx s).symm
    have hcomm := deriv_x_dt_comm_local (hBarDx2.of_le (by decide)) x t
    change deriv (fun z ↦ deriv (fun s ↦ deriv (fun w ↦ alphaBar D a ω α' w s) z) t) x =
      deriv (fun s ↦ deriv (fun z ↦ deriv (fun w ↦ alphaBar D a ω α' w s) z) x) t at hcomm
    rw [hfn1, hcomm, hfn2]
  have hu'Neumann : ∀ t, deriv (fun z ↦ u' z t) 0 = 0 := fun t ↦ by
    have hz : (fun s ↦ deriv (fun z ↦ alphaBar D a ω α' z s) 0) = fun _ ↦ 0 := funext fun s ↦ by
      have hd := ((hasDerivAt_fst_c1 (m := 2) hGl'.smooth_alpha 0 s).sub
        (hasDerivAt_trajectoryBeta_x D a ω 0 s)).deriv
      change deriv (fun z ↦ alphaBar D a ω α' z s) 0 = _ at hd; rw [hd, hGl'.neumann_zero s]; simp
    have hcomm := deriv_x_dt_comm_local (hBar'3.of_le (by decide)) 0 t
    change deriv (fun z ↦ deriv (fun s ↦ alphaBar D a ω α' z s) t) 0 =
      deriv (fun s ↦ deriv (fun z ↦ alphaBar D a ω α' z s) 0) t at hcomm
    rw [show (fun z ↦ u' z t) = fun z ↦ deriv (fun s ↦ alphaBar D a ω α' z s) t from rfl,
      hcomm, hz, deriv_const]
  have hDal' := global_wave_eq_dalembert_of_neumann (D := D) hu'2 hu'Wave hu'Neumann
  let ζ' : ℝ → ℝ := fun s ↦ (1 / 2) * u' 0 (s + D)
  have hζ'CD2 : ContDiff ℝ 2 ζ' := by
    change ContDiff ℝ 2 fun s ↦ (1 / 2) * Function.uncurry u' (0, s + D)
    exact contDiff_const.mul (hu'2.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const)))
  have hαBar'Per (x : ℝ) : Function.Periodic (fun t ↦ alphaBar D a ω α' x t) T := fun t ↦ by
    have hs : Real.sin (ω * (t + T)) = Real.sin (ω * t) := by
      rw [mul_add, ODE.mul_ditherPeriod hω.ne', Real.sin_add_two_pi]
    dsimp only; rw [alphaBar_apply, alphaBar_apply, hα'Per x t, trajectoryBeta_apply,
      trajectoryBeta_apply, hs]
  have hu'Per (x : ℝ) : Function.Periodic (u' x) T := fun t ↦ by
    dsimp only [u']; rw [← deriv_comp_add_const (fun s ↦ alphaBar D a ω α' x s) T t]
    exact congrArg (deriv · t) (funext fun s ↦ hαBar'Per x s)
  have hζ'Per : Function.Periodic ζ' T := fun s ↦ by
    dsimp only [ζ']; rw [show s + T + D = s + D + T by ring, hu'Per 0 _]
  obtain ⟨Mζ', hζ'Bdd⟩ := periodic_abs_bdd hT hζ'CD2.continuous hζ'Per
  let ξ'B : ℝ →ᵇ ℝ := ofNormedAddCommGroup ξ'
    (continuous_iff_continuousAt.mpr fun t ↦ (hGl'.filter_ode t).continuousAt) 1
    fun t ↦ by simpa only [Real.norm_eq_abs] using (hBall' t).2
  have hZ'Per : Function.Periodic Z' T := fun t ↦ by
    have hVPer : Function.Periodic (vartheta a ω thetaStar Θ') T := fun s ↦ by
      rw [vartheta_apply, capThetaHat_apply, vartheta_apply, capThetaHat_apply, hΘ'Per s,
        ODE.periodic_sinusoidalDither hω.ne' a s]
    have h1 := intervalIntegral.integral_congr (a := 0) (b := D) (μ := volume) fun y _ ↦ hu'Per y t
    have h2 : (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u' y s) (t + T)) =
        ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u' y s) t :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [← deriv_comp_add_const (u' y) T t,
          show (fun s ↦ u' y (s + T)) = u' y from funext fun s ↦ hu'Per y s]
    simp only [Z', backsteppingZ_apply, hVPer t, h1, h2]
  have hZ'Deriv : ∀ t, HasDerivAt Z' (D * ξ' t) t := fun t ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (-t / T)
    have htShift : 0 ≤ t + (n : ℝ) * T := by have := (div_lt_iff₀ hT).mp hn; linarith
    have hd := hCls'.hasDerivAt_backsteppingZ hD.le hFreq htShift
    have hComp := (hd.comp t ((hasDerivAt_id' t).add_const ((n : ℝ) * T))).congr_deriv (mul_one _)
    rwa [show (Z' ∘ fun s ↦ s + (n : ℝ) * T) = Z' from funext (hZ'Per.nat_mul n),
      (hξ'Per.nat_mul n) t] at hComp
  let Z'B : ℝ →ᵇ ℝ := ofNormedAddCommGroup Z'
    (continuous_iff_continuousAt.mpr fun t ↦ (hZ'Deriv t).continuousAt) 1
    fun t ↦ by simpa only [Z', Real.norm_eq_abs] using (hBall' t).1
  have hζ'Diff (t : ℝ) : (1 + c₀) * ζ' t + (1 - c₀) * ζ' (t - 2 * D) = ξ'B t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-t / T)
    have htShift : 0 ≤ t + (n : ℝ) * T := by have := (div_lt_iff₀ hT).mp hn; linarith
    set t' := t + (n : ℝ) * T
    have hDirU : u' D t' = splitFilterBoundaryControl D c₀ ξ' u' t' := by
      have heq : alphaBar D a ω α' D = thetaHat D a ω θ' := funext fun s ↦ by
        rw [alphaBar_apply, hGl'.dirichlet_D s, thetaHat_apply, perturbationSignal_def]
      dsimp only [u']; rw [heq]; exact (hGl'.dot_thetaHat t').deriv
    have hDirDal : u' D t' = ζ' t' + ζ' (t' - 2 * D) := by
      have h := hDal' D ⟨hD.le, le_rfl⟩ t'; dsimp only [u', ζ'] at h ⊢
      rwa [show t' + D - D = t' by ring, show t' - D - D = t' - 2 * D by ring] at h
    have hIntDt : (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u' y s) t') = ζ' t' - ζ' (t' - 2 * D) := by
      rw [intervalIntegral.integral_congr fun y hy ↦ by
        rw [show (fun s ↦ u' y s) = fun s ↦ ζ' (s + y - D) + ζ' (s - y - D) from
          funext fun s ↦ hDal' y (uIcc_of_le hD.le ▸ hy) s] ]
      exact (waveOpL_eq_backstepping_of_dalembert (c₀ := c₀) (D := D)
        (hζ'CD2.of_le (by decide)) t').2.1
    rw [splitFilterBoundaryControl_apply, hIntDt] at hDirU
    have hEq' : (1 + c₀) * ζ' t' + (1 - c₀) * ζ' (t' - 2 * D) = ξ' t' := by linarith
    have hp2 : ζ' (t + (n : ℝ) * T - 2 * D) = ζ' (t - 2 * D) := by
      rw [show t + (n : ℝ) * T - 2 * D = (t - 2 * D) + (n : ℝ) * T by ring]
      exact (hζ'Per.nat_mul n) (t - 2 * D)
    dsimp only [t'] at hEq'
    rwa [(hζ'Per.nat_mul n) t, hp2, (hξ'Per.nat_mul n) t] at hEq'
  have hζ'Eq (t : ℝ) : ζ' t = periodicWaveZeta c₀ D ξ'B t :=
    periodicWaveZeta_unique hc₀ hζ'Bdd hζ'Diff t
  have hWaveL' (t : ℝ) : waveOpL c₀ D (periodicWaveZeta c₀ D ξ'B) t =
      -deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u' y t) +
        (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u' y s) t) := by
    have hc1 := (waveOpL_eq_backstepping_of_dalembert (c₀ := c₀) (D := D)
      (hζ'CD2.of_le (by decide)) t).2.2
    have hLCon := congrArg (waveOpL c₀ D · t) (funext fun s ↦ (hζ'Eq s).symm)
    have hIC1 := intervalIntegral.integral_congr (a := 0) (b := D) (μ := volume) fun y hy ↦
      (hDal' y (uIcc_of_le hD.le ▸ hy) t).symm
    have hIC2 : (∫ y in (0 : ℝ)..D, backsteppingG D y *
          deriv (fun s ↦ ζ' (s + y - D) + ζ' (s - y - D)) t) =
        ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u' y s) t :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [show (fun s ↦ ζ' (s + y - D) + ζ' (s - y - D)) = u' y from
          funext fun s ↦ (hDal' y (uIcc_of_le hD.le ▸ hy) s).symm]
    rw [hLCon, ← hc1, hIC1, hIC2]
  have hϑ'Eq (t : ℝ) : vartheta a ω thetaStar Θ' t =
      Z'B t - waveOpL c₀ D (periodicWaveZeta c₀ D ξ'B) t := by
    dsimp only [Z'B, coe_ofNormedAddCommGroup, Z']; rw [hWaveL' t, backsteppingZ_apply]; ring
  have hξ'Ode (t : ℝ) : HasDerivAt ξ'B (-c * ξ'B t + c * (K * H * Z'B t +
      ∑ j : Fin 4, oscCoeff a K yStar H j
        (Z'B t - waveOpL c₀ D (periodicWaveZeta c₀ D ξ'B) t)
        (waveOpL c₀ D (periodicWaveZeta c₀ D ξ'B) t) * oscHarmonic ω j t)) t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-t / T)
    have htShift : 0 ≤ t + (n : ℝ) * T := by have := (div_lt_iff₀ hT).mp hn; linarith
    set t' := t + (n : ℝ) * T
    have hd := hGl'.filter_ode t'
    rw [hCls'.demodulatedFilterTarget_eq_of_backsteppingZ hD.le hFreq htShift,
      demodulated_eq_kh_add_osc ha K yStar H ω _ _] at hd
    have hComp : HasDerivAt (fun s ↦ ξ' (s + (n : ℝ) * T))
        (-c * ξ' t' + c * (K * H * Z' t' +
          ∑ j : Fin 4, oscCoeff a K yStar H j (vartheta a ω thetaStar Θ' t')
            (Z' t' - vartheta a ω thetaStar Θ' t') * oscHarmonic ω j t')) t := by
      refine (hd.comp t ((hasDerivAt_id' t).add_const _)).congr_deriv ?_
      change (-c * ξ' t' + c * (K * H * (vartheta a ω thetaStar Θ' t' +
          (Z' t' - vartheta a ω thetaStar Θ' t')) + _)) * 1 = _
      ring
    have hϑ'S : vartheta a ω thetaStar Θ' t' = vartheta a ω thetaStar Θ' t := by
      rw [vartheta_apply, capThetaHat_apply, vartheta_apply, capThetaHat_apply,
        (hΘ'Per.nat_mul n) t, ((ODE.periodic_sinusoidalDither hω.ne' a).nat_mul n) t]
    have hOscPer (j : Fin 4) : oscHarmonic ω j (t + (n : ℝ) * T) = oscHarmonic ω j t :=
      (periodic_oscHarmonic hω.ne' j).nat_mul n t
    dsimp only [t'] at hComp
    rw [show (fun s ↦ ξ' (s + (n : ℝ) * T)) = ξ' from funext (hξ'Per.nat_mul n),
      (hξ'Per.nat_mul n) t, (hZ'Per.nat_mul n) t, hϑ'S] at hComp
    simp_rw [hOscPer] at hComp
    exact hComp.congr_deriv (by rw [hϑ'Eq t]; dsimp only [ξ'B, Z'B, coe_ofNormedAddCommGroup]; ring)
  have hBall'B : ‖(Z'B, ξ'B)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le
      ((norm_le zero_le_one).mpr fun t ↦ by
        dsimp only [Z'B, coe_ofNormedAddCommGroup, Z']; rw [Real.norm_eq_abs]; exact (hBall' t).1)
      ((norm_le zero_le_one).mpr fun t ↦ by
        dsimp only [ξ'B, coe_ofNormedAddCommGroup]; rw [Real.norm_eq_abs]; exact (hBall' t).2)
  have hCoreEq : (Z'B, ξ'B) = (ZPi, ξPi) :=
    hCoreUniq (Z'B, ξ'B) hBall'B (fun t ↦ hZ'Per t) (fun t ↦ hξ'Per t) hZ'Deriv hξ'Ode
  have hZEq : Z'B = ZPi := congrArg Prod.fst hCoreEq
  have hξBEq : ξ'B = ξPi := congrArg Prod.snd hCoreEq
  have hξEq (t : ℝ) : ξ' t = ξPi t := congrArg (fun f : ℝ →ᵇ ℝ ↦ f t) hξBEq
  have hζEq (t : ℝ) : ζ' t = ζPi t := by rw [hζ'Eq t, hξBEq]
  have huEq : ∀ x ∈ Icc (0 : ℝ) D, ∀ t, u' x t = uPi x t := fun x hx t ↦ by
    have h := hDal' x hx t; change u' x t = ζ' (t + x - D) + ζ' (t - x - D) at h
    rw [h, huPiEq x t, hζEq _, hζEq _]
  have hΘEq (t : ℝ) : Θ' t = ΘPi t := by
    have h : vartheta a ω thetaStar Θ' t = vartheta a ω thetaStar ΘPi t := by
      rw [hϑ'Eq t, hϑPiEq t, hZEq, hξBEq]
    simp only [vartheta_apply, capThetaHat_apply] at h; linarith
  let Δ : ℝ → ℝ → ℝ := fun x t ↦ α' x t - αPi x t
  have hΔCD3 : ContDiff ℝ 3 (Function.uncurry Δ) := hGl'.smooth_alpha.sub hαPiCD3
  have hΔDt : ∀ x ∈ Icc (0 : ℝ) D, ∀ t, deriv (fun s ↦ Δ x s) t = 0 := fun x hx t ↦ by
    have hfn : (fun s ↦ Δ x s) = fun s ↦ alphaBar D a ω α' x s - alphaBar D a ω αPi x s :=
      funext fun s ↦ by dsimp only [Δ]; rw [alphaBar_apply, alphaBar_apply]; ring
    have hda : HasDerivAt (fun r ↦ alphaBar D a ω α' x r - alphaBar D a ω αPi x r)
        (u' x t - uPi x t) t :=
      ((hasDerivAt_snd_c1 (m := 2) hBar'3 x t).sub
        (hasDerivAt_snd_c1 (m := 2) (contDiff_alphaBar_of_smooth (D := D) (a := a) (ω := ω)
          hαPiCD3) x t)).congr_deriv (show _ = u' x t - uPi x t by rfl)
    rw [hfn, hda.deriv, huEq x hx t, sub_self]
  have hΔConstT (x : ℝ) (hx : x ∈ Icc (0 : ℝ) D) (t : ℝ) : Δ x t = Δ x 0 :=
    is_const_of_deriv_eq_zero
      (fun s ↦ (hasDerivAt_snd_c1 (m := 2) hΔCD3 x s).differentiableAt) (hΔDt x hx) t 0
  have hΔxx0 : ∀ y ∈ Icc (0 : ℝ) D, deriv (fun z ↦ deriv (fun w ↦ Δ w 0) z) y = 0 := fun y hy ↦ by
    have hdxFn : (fun z ↦ deriv (fun w ↦ Δ w 0) z) =
        fun z ↦ deriv (fun w ↦ α' w 0) z - deriv (fun w ↦ αPi w 0) z := funext fun z ↦
      ((hasDerivAt_fst_c1 (m := 2) hGl'.smooth_alpha z 0).sub
        (hasDerivAt_fst_c1 (m := 2) hαPiCD3 z 0)).deriv
    have hd2 := ((hasDerivAt_fst_c1 (m := 1) (contDiff_dx_of_contDiff (m := 2) hGl'.smooth_alpha)
        y 0).sub (hasDerivAt_fst_c1 (m := 1) (contDiff_dx_of_contDiff (m := 2) hαPiCD3) y 0)).deriv
    change deriv (fun z ↦ deriv (fun w ↦ α' w 0) z - deriv (fun w ↦ αPi w 0) z) y = _ at hd2
    have hdtFn : (fun s ↦ deriv (fun r ↦ α' y r) s - deriv (fun r ↦ αPi y r) s) =
        fun s ↦ deriv (fun r ↦ Δ y r) s := funext fun s ↦
      ((hasDerivAt_snd_c1 (m := 2) hGl'.smooth_alpha y s).sub
        (hasDerivAt_snd_c1 (m := 2) hαPiCD3 y s)).deriv.symm
    have hd2t := ((hasDerivAt_snd_c1 (m := 1) (contDiff_dt_of_contDiff (m := 2) hGl'.smooth_alpha)
        y 0).sub (hasDerivAt_snd_c1 (m := 1) (contDiff_dt_of_contDiff (m := 2) hαPiCD3) y 0)).deriv
    change deriv (fun r ↦ deriv (fun s ↦ α' y s) r - deriv (fun s ↦ αPi y s) r) 0 = _ at hd2t
    rw [hdxFn, hd2, ← hGl'.wave_eq y hy 0, ← hαPiWave y hy 0, ← hd2t, hdtFn,
      funext (hΔDt y hy), deriv_const]
  have hEq0OfIcc {f : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (deriv f z) z)
      (h0 : ∀ z ∈ Icc (0 : ℝ) D, deriv f z = 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) : f x = f 0 := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (f' := fun _ ↦ 0)
      (fun z hz ↦ (hf z).congr_deriv
        (h0 z ⟨(uIcc_of_le hx.1 ▸ hz).1, (uIcc_of_le hx.1 ▸ hz).2.trans hx.2⟩))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hi; linarith
  have hΔdx0 : ∀ x ∈ Icc (0 : ℝ) D, deriv (fun w ↦ Δ w 0) x = 0 := fun x hx ↦ by
    have hd := ((hasDerivAt_fst_c1 (m := 2) hGl'.smooth_alpha 0 0).sub
      (hasDerivAt_fst_c1 (m := 2) hαPiCD3 0 0)).deriv
    change deriv (fun w ↦ Δ w 0) 0 = _ at hd
    rw [hGl'.neumann_zero 0, hαPiNeumann 0, sub_self] at hd
    exact (hEq0OfIcc (fun z ↦ hasDerivAt_fst_c1 (m := 1) (contDiff_dx_of_contDiff (m := 2) hΔCD3)
      z 0) hΔxx0 hx).trans hd
  have hΔConstX (x : ℝ) (hx : x ∈ Icc (0 : ℝ) D) : Δ x 0 = Δ 0 0 :=
    hEq0OfIcc (fun z ↦ hasDerivAt_fst_c1 (m := 2) hΔCD3 z 0) hΔdx0 hx
  have hΔ00 : Δ 0 0 = 0 := by
    have hi1 : (∫ y in (0 : ℝ)..D, Δ y 0) = D * Δ 0 0 := by
      rw [intervalIntegral.integral_congr fun y hy ↦ hΔConstX y (uIcc_of_le hD.le ▸ hy),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hcA : Continuous fun y ↦ α' y 0 :=
      hGl'.smooth_alpha.continuous.comp (continuous_id.prodMk continuous_const)
    have hcP : Continuous fun y ↦ αPi y 0 :=
      hαPiCD3.continuous.comp (continuous_id.prodMk continuous_const)
    have hi2 : (∫ y in (0 : ℝ)..D, Δ y 0) = Θ' 0 - ΘPi 0 := by
      rw [intervalIntegral.integral_sub (hcA.intervalIntegrable 0 D) (hcP.intervalIntegrable 0 D),
        ← hGl'.input_eq_integral 0, ← hGlobal.input_eq_integral 0]
    exact (mul_eq_zero.mp (by rw [← hi1, hi2, hΘEq 0, sub_self])).resolve_left hD.ne'
  have hαEq : ∀ x ∈ Icc (0 : ℝ) D, ∀ t, α' x t = αPi x t := fun x hx t ↦ sub_eq_zero.mp (by
    dsimp only [Δ] at hΔConstT hΔConstX hΔ00; linarith [hΔConstT x hx t, hΔConstX x hx, hΔ00])
  exact ⟨hξEq, hΘEq, fun t ↦ by
    rw [← hGl'.dirichlet_D t, ← hGlobal.dirichlet_D t]; exact hαEq D ⟨hD.le, le_rfl⟩ t, hαEq⟩

end

end Papers.arxiv_2601_02607
