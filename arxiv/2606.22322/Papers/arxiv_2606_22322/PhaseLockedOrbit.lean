/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian M. Escobar Ruiz, Miguel E. Gómez
   Quintanar, Lidia Jiménez-Lara, Jaume Llibre, "Singular barriers and quartic integrability
   breaking in the TTW system", arXiv:2606.22322 (v2), https://arxiv.org/abs/2606.22322v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22322.PeriodicOrbit
public import Papers.arxiv_2606_22322.Superintegrable
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Perturbative Continuation of the Phase-Locked Periodic Orbit $\Gamma_\varepsilon(h)$

This module formalizes the persistence, uniform $O(\varepsilon)$ orbital proximity, and
nondegeneracy of the phase-locked periodic orbit $\Gamma_\varepsilon(h)$ in Section 4
(`\label{eq:avg-unpert-periodic}`–`\label{eq:avg-multiplier-det}`)
of Escobar Ruiz, Gómez Quintanar, Jiménez-Lara, and Llibre (`arXiv:2606.22322v2`):
applying the Implicit Function Theorem to the displacement map $\Delta_\varepsilon(r, \alpha)$
at $(r^*, 0) = (h/2, 0)$ yields a $T_\varepsilon$-periodic orbit
$\Gamma_\varepsilon(h) \subset \{\mathcal{H} = h\}$ in `quadrant σ₁ σ₂` with
$|r_\varepsilon - h/2| = O(\varepsilon)$, $|\alpha_\varepsilon| = O(\varepsilon)$,
$|s_\varepsilon - h/2| = O(\varepsilon)$, $T_\varepsilon = \pi / \sqrt{2} + O(\varepsilon)$,
uniform $O(\varepsilon)$ proximity to the unperturbed phase-locked orbit $\Gamma_0(t)$, and
$\lim_{\varepsilon \to 0} \det(DP_\varepsilon(r_\varepsilon, \alpha_\varepsilon) - I)/\varepsilon^2
  = \frac{\pi^2 a^2}{32}(3h^2 - 16\gamma) \neq 0$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22322.unpertPhaseLockedOrbit`: the limiting unperturbed ($\varepsilon = 0$)
  phase-locked periodic orbit $\Gamma_0(t)$ on $\{\mathcal{H}_{\gamma, 0} = h\}$.
* `Papers.arxiv_2606_22322.unpertPhaseLockedOrbit_eq_explicitSol` and
  `Papers.arxiv_2606_22322.unpertPhaseLockedOrbit_props`: identification with `explicitSol`,
  turning-point initial condition, $\pi/\sqrt{2}$-periodicity, Hamilton's equations, and energy $h$.
* `Papers.arxiv_2606_22322.exists_phaseLocked_periodicOrbit_with_rates`: full persistence,
  reduced polar section chart, $O(\varepsilon)$ parameter/initial-condition/period/trajectory
  proximity rates, and second-order multiplier determinant limit.
* `Papers.arxiv_2606_22322.exists_phaseLocked_periodicOrbit` and
  `Papers.arxiv_2606_22322.phaseLocked_periodicOrbit_rates`: downstream persistence and rate
  interfaces for $\Gamma_\varepsilon(h)$.

## Source correspondence

* Unperturbed phase-locked orbit, $O(\varepsilon)$ rates, uniform orbital proximity, persistence,
  and multiplier determinant of $\Gamma_\varepsilon(h)$:
  `main_JBC_.tex`, Section 4
  (`\label{eq:avg-unpert-periodic}`–`\label{eq:avg-multiplier-det}`, lines 711–930).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ContDiff NNReal

/-! ### 1. Unperturbed phase-locked periodic orbit $\Gamma_0(t)$ -/

/-- Unperturbed ($\varepsilon = 0$) phase-locked periodic orbit $\Gamma_0(t)$ on the energy
surface $\mathcal{H}_{\gamma, 0} = h$ in quadrant $(\sigma_1, \sigma_2)$, satisfying
$$X_0^2(t) = Y_0^2(t) = \frac{h}{4} + R^*\cos(2\sqrt{2}\,t), \qquad
  R^* = \mathrm{polarRadius}\,\gamma\,(h/2).$$ -/
def unpertPhaseLockedOrbit (γ h σ₁ σ₂ t : ℝ) : PhaseSpace :=
  polarCoord γ σ₁ σ₂ (h / 2) (2 * Real.sqrt 2 * t) (h / 2) 0

lemma unpertPhaseLockedOrbit_def (γ h σ₁ σ₂ t : ℝ) :
    unpertPhaseLockedOrbit γ h σ₁ σ₂ t =
      polarCoord γ σ₁ σ₂ (h / 2) (2 * Real.sqrt 2 * t) (h / 2) 0 := rfl

/-- Identification of `unpertPhaseLockedOrbit` with the superintegrable `explicitSol` at
equal 1D energies $E_X = E_Y = h / 2$ and phases $t_{0X} = t_{0Y} = 0$. -/
theorem unpertPhaseLockedOrbit_eq_explicitSol {γ h σ₁ σ₂ : ℝ} (hγ : 0 ≤ γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (t : ℝ) :
    unpertPhaseLockedOrbit γ h σ₁ σ₂ t =
      explicitSol γ (h / 2) (h / 2) 0 0 σ₁ σ₂ t := by
  have hR : polarRadius γ (h / 2) = oscAmplitude γ (h / 2) := by
    rw [polarRadius_def, barrierScale_sq hγ]
    rfl
  have hσ₁_inv : σ₁⁻¹ = σ₁ := inv_eq_of_mul_eq_one_right (by linear_combination hσ₁)
  have hσ₂_inv : σ₂⁻¹ = σ₂ := inv_eq_of_mul_eq_one_right (by linear_combination hσ₂)
  apply phaseSpace_ext
  · change σ₁ * Real.sqrt ((h / 2) / 2 + polarRadius γ (h / 2) * Real.cos (2 * Real.sqrt 2 * t)) =
      σ₁ * Real.sqrt ((h / 2) / 2 + oscAmplitude γ (h / 2) * Real.cos (2 * Real.sqrt 2 * (t - 0)))
    rw [hR, sub_zero]
  · change σ₂ * Real.sqrt ((h / 2) / 2 +
        polarRadius γ (h / 2) * Real.cos (2 * Real.sqrt 2 * t + 0)) =
      σ₂ * Real.sqrt ((h / 2) / 2 + oscAmplitude γ (h / 2) * Real.cos (2 * Real.sqrt 2 * (t - 0)))
    rw [hR, add_zero, sub_zero]
  · change -(Real.sqrt 2 * polarRadius γ (h / 2) * Real.sin (2 * Real.sqrt 2 * t)) /
        (σ₁ * Real.sqrt ((h / 2) / 2 + polarRadius γ (h / 2) * Real.cos (2 * Real.sqrt 2 * t))) =
      -(Real.sqrt 2 * σ₁ * oscAmplitude γ (h / 2) * Real.sin (2 * Real.sqrt 2 * (t - 0))) /
        Real.sqrt ((h / 2) / 2 + oscAmplitude γ (h / 2) * Real.cos (2 * Real.sqrt 2 * (t - 0)))
    rw [hR, sub_zero, div_eq_mul_inv, mul_inv, hσ₁_inv]
    ring
  · change -(Real.sqrt 2 * polarRadius γ (h / 2) * Real.sin (2 * Real.sqrt 2 * t + 0)) /
        (σ₂ * Real.sqrt ((h / 2) / 2 +
          polarRadius γ (h / 2) * Real.cos (2 * Real.sqrt 2 * t + 0))) =
      -(Real.sqrt 2 * σ₂ * oscAmplitude γ (h / 2) * Real.sin (2 * Real.sqrt 2 * (t - 0))) /
        Real.sqrt ((h / 2) / 2 + oscAmplitude γ (h / 2) * Real.cos (2 * Real.sqrt 2 * (t - 0)))
    rw [hR, add_zero, sub_zero, div_eq_mul_inv, mul_inv, hσ₂_inv]
    ring

/-- For $\gamma > 0$, $h > 4\sqrt{\gamma}$, and $\sigma_1^2 = \sigma_2^2 = 1$,
`unpertPhaseLockedOrbit γ h σ₁ σ₂ t` stays in `quadrant σ₁ σ₂` for all $t \in \mathbb{R}$. -/
theorem unpertPhaseLockedOrbit_mem_quadrant {γ h σ₁ σ₂ : ℝ} (hγ : 0 < γ)
    (hh : 4 * Real.sqrt γ < h) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (t : ℝ) :
    unpertPhaseLockedOrbit γ h σ₁ σ₂ t ∈ quadrant σ₁ σ₂ := by
  have hbar : barrierScale γ < h / 2 := by rw [barrierScale_def]; linarith
  exact polarCoord_mem_quadrant hγ hσ₁ hσ₂ hbar hbar

/-- Properties of the unperturbed phase-locked periodic orbit $\Gamma_0(t)$:
1. $\Gamma_0(0) = (\sigma_1\sqrt{h/4 + R^*}, \sigma_2\sqrt{h/4 + R^*}, 0, 0)$;
2. $\Gamma_0$ is $(\pi / \sqrt{2})$-periodic;
3. $\Gamma_0$ solves Hamilton's equations for `ttwHamiltonian γ 0`;
4. $\mathcal{H}_{\gamma, 0}(\Gamma_0(t)) = h$ for all $t \in \mathbb{R}$. -/
theorem unpertPhaseLockedOrbit_props {γ h σ₁ σ₂ : ℝ} (hγ : 0 < γ)
    (hh : 4 * Real.sqrt γ < h) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) :
    unpertPhaseLockedOrbit γ h σ₁ σ₂ 0 =
      mkPhase (σ₁ * Real.sqrt (h / 4 + polarRadius γ (h / 2)))
        (σ₂ * Real.sqrt (h / 4 + polarRadius γ (h / 2))) 0 0 ∧
    Function.Periodic (unpertPhaseLockedOrbit γ h σ₁ σ₂) (Real.pi / Real.sqrt 2) ∧
    (∀ t, HasDerivAt (unpertPhaseLockedOrbit γ h σ₁ σ₂)
      (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ 0)
        (unpertPhaseLockedOrbit γ h σ₁ σ₂ t)) t) ∧
    (∀ t, ttwHamiltonian γ 0 (unpertPhaseLockedOrbit γ h σ₁ σ₂ t) = h) := by
  have hbar : barrierScale γ < h / 2 := by rw [barrierScale_def]; linarith
  have h0 : unpertPhaseLockedOrbit γ h σ₁ σ₂ 0 =
      mkPhase (σ₁ * Real.sqrt (h / 4 + polarRadius γ (h / 2)))
        (σ₂ * Real.sqrt (h / 4 + polarRadius γ (h / 2))) 0 0 := by
    apply phaseSpace_ext <;>
      simp only [unpertPhaseLockedOrbit_def, posX_polarCoord, posY_polarCoord,
        momX_polarCoord, momY_polarCoord, posX_mkPhase, posY_mkPhase,
        momX_mkPhase, momY_mkPhase, mul_zero, Real.cos_zero, Real.sin_zero,
        zero_add] <;> ring_nf
  have hper : Function.Periodic (unpertPhaseLockedOrbit γ h σ₁ σ₂) (Real.pi / Real.sqrt 2) := by
    intro t
    have hmul : 2 * Real.sqrt 2 * (t + Real.pi / Real.sqrt 2) =
        2 * Real.sqrt 2 * t + 2 * Real.pi := by
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [h2ne]
    apply phaseSpace_ext <;>
      simp only [unpertPhaseLockedOrbit_def, posX_polarCoord, posY_polarCoord,
        momX_polarCoord, momY_polarCoord, hmul, add_zero, Real.cos_add_two_pi,
        Real.sin_add_two_pi]
  have hderiv : ∀ t, HasDerivAt (unpertPhaseLockedOrbit γ h σ₁ σ₂)
      (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ 0)
        (unpertPhaseLockedOrbit γ h σ₁ σ₂ t)) t := by
    intro t
    have hres := hasDerivAt_polarCoord_of_polarRhs (γ := γ) (ε := 0) (a := 0)
      (σ₁ := σ₁) (σ₂ := σ₂) (t := t)
      (r := fun _ ↦ h / 2) (θ := fun τ ↦ 2 * Real.sqrt 2 * τ)
      (s := fun _ ↦ h / 2) (α := fun _ ↦ 0)
      hγ hσ₁ hσ₂ hbar hbar
      (by simpa [polarRhs_def] using hasDerivAt_const t (h / 2))
      (by simpa [polarRhs_def] using (hasDerivAt_id' t).const_mul (2 * Real.sqrt 2))
      (by simpa [polarRhs_def] using hasDerivAt_const t (h / 2))
      (by simpa [polarRhs_def] using hasDerivAt_const t (0 : ℝ))
    change HasDerivAt (fun τ ↦ polarCoord γ σ₁ σ₂ (h / 2) (2 * Real.sqrt 2 * τ) (h / 2) 0)
      (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ 0)
        (polarCoord γ σ₁ σ₂ (h / 2) (2 * Real.sqrt 2 * t) (h / 2) 0)) t
    simpa [mul_zero] using hres
  have hH : ∀ t, ttwHamiltonian γ 0 (unpertPhaseLockedOrbit γ h σ₁ σ₂ t) = h := by
    intro t
    have h1 := ttwHamiltonian_polarCoord (γ := γ) (ε := 0) (a := 0)
      (σ₁ := σ₁) (σ₂ := σ₂) (r := h / 2) (θ := 2 * Real.sqrt 2 * t) (s := h / 2) (α := 0)
      hγ hσ₁ hσ₂ hbar hbar
    simp only [zero_mul, polarHamiltonian_def] at h1
    dsimp only [unpertPhaseLockedOrbit_def]
    rw [h1]
    ring
  exact ⟨h0, hper, hderiv, hH⟩

/-! ### 2. Implicit Function Theorem branch, periodic gluing, and multiplier helpers -/

/-- Implicit Function Theorem continuation of the simple zero $(h/2, 0)$ of the averaged map to a
smooth fixed-point branch $(r_\varepsilon, \alpha_\varepsilon)$ of $\Delta_\varepsilon = 0$ with
nonvanishing Jacobian determinant. -/
private lemma exists_ift_fixed_branch {γ a h ε₄ δ₄ : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hh : 4 * Real.sqrt γ < h) (hε₄ : 0 < ε₄) (hδ₄ : 0 < δ₄)
    {Δ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hΔ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (ℝ × ℝ) ↦ Δ q.1 q.2)
      ({ε | |ε| < ε₄} ×ˢ ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄})))
    (hΔ0 : ∀ r α, |r - h / 2| < δ₄ → |α| < δ₄ →
      Δ 0 (r, α) = (avgF11 γ a h r α, avgF12 γ a h r α)) :
    ∃ (ε₀ : ℝ) (rε αε : ℝ → ℝ),
      0 < ε₀ ∧ ε₀ ≤ ε₄ ∧
      rε 0 = h / 2 ∧ αε 0 = 0 ∧
      ContDiffAt ℝ (⊤ : ℕ∞) rε 0 ∧
      ContDiffAt ℝ (⊤ : ℕ∞) αε 0 ∧
      Tendsto rε (nhds 0) (nhds (h / 2)) ∧
      Tendsto αε (nhds 0) (nhds 0) ∧
      Tendsto (fun ε ↦ (fderiv ℝ (Δ ε) (rε ε, αε ε)).det) (nhds 0)
        (nhds (Real.pi ^ 2 * a ^ 2 / 32 * (3 * h ^ 2 - 16 * γ))) ∧
      (∀ ε, |ε| < ε₀ →
        |rε ε - h / 2| < δ₄ / 2 ∧
        |αε ε| < δ₄ / 2 ∧
        Δ ε (rε ε, αε ε) = (0, 0) ∧
        (fderiv ℝ (Δ ε) (rε ε, αε ε)).det ≠ 0) := by
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ Δ q.1 q.2
  let domG : Set (ℝ × (ℝ × ℝ)) :=
    {ε | |ε| < ε₄} ×ˢ ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄})
  have hU_domG : IsOpen domG :=
    (isOpen_lt continuous_abs continuous_const).prod
      (((isOpen_lt continuous_abs continuous_const).preimage
        (continuous_id.sub continuous_const)).prod (isOpen_lt continuous_abs continuous_const))
  have h0_memG : ((0 : ℝ), (h / 2, (0 : ℝ))) ∈ domG := by
    simp [domG, hε₄, hδ₄]
  have hG_at : ContDiffAt ℝ (⊤ : ℕ∞) G (0, (h / 2, 0)) :=
    hΔ_smooth.contDiffAt (hU_domG.mem_nhds h0_memG)
  have hG0 : G (0, (h / 2, 0)) = (0, 0) := by
    dsimp [G]
    rw [hΔ0 (h / 2) 0 (by simpa using hδ₄) (by simpa using hδ₄),
      avgF11_half_zero, avgF12_half_zero]
  let avgMap : ℝ × ℝ → ℝ × ℝ := fun p ↦ (avgF11 γ a h p.1 p.2, avgF12 γ a h p.1 p.2)
  have hG_slice_eq : (fun p : ℝ × ℝ ↦ G (0, p)) =ᶠ[nhds (h / 2, 0)] avgMap := by
    have hopen2 : IsOpen ({r | |r - h / 2| < δ₄} ×ˢ {α | |α| < δ₄}) :=
      ((isOpen_lt continuous_abs continuous_const).preimage
        (continuous_id.sub continuous_const)).prod (isOpen_lt continuous_abs continuous_const)
    filter_upwards [hopen2.mem_nhds ⟨by simpa using hδ₄, by simpa using hδ₄⟩] with p hp
    exact hΔ0 p.1 p.2 hp.1 hp.2
  have hG_inr_eq : fderiv ℝ G (0, (h / 2, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      fderiv ℝ avgMap (h / 2, 0) := by
    have h1 := (hG_at.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ G (0, p))
        (fderiv ℝ G (0, (h / 2, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (h / 2, 0) :=
      h1.comp (h / 2, 0) (hasFDerivAt_prodMk_right _ _)
    rw [← h2.fderiv, hG_slice_eq.fderiv_eq]
  have hdet0 : (fderiv ℝ avgMap (h / 2, 0)).det ≠ 0 :=
    fderiv_avgSystem_half_zero_det_ne_zero hγ ha hh
  have hinvG : (fderiv ℝ G (0, (h / 2, 0)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hG_inr_eq]
    exact ⟨((fderiv ℝ avgMap (h / 2, 0)).toLinearMap.equivOfDetNeZero
      hdet0).toContinuousLinearEquiv, rfl⟩
  let branch : ℝ → ℝ × ℝ := hG_at.implicitFunction (by simp) hinvG
  have hbranch_at : ContDiffAt ℝ (⊤ : ℕ∞) branch 0 :=
    hG_at.contDiffAt_implicitFunction (by simp) hinvG
  have hbranch0 : branch 0 = (h / 2, 0) :=
    hG_at.implicitFunction_apply_self (by simp) hinvG
  let rε : ℝ → ℝ := fun ε ↦ (branch ε).1
  let αε : ℝ → ℝ := fun ε ↦ (branch ε).2
  have hr_smooth : ContDiffAt ℝ (⊤ : ℕ∞) rε 0 := hbranch_at.fst
  have hα_smooth : ContDiffAt ℝ (⊤ : ℕ∞) αε 0 := hbranch_at.snd
  have hr0 : rε 0 = h / 2 := by simp [rε, hbranch0]
  have hα0 : αε 0 = 0 := by simp [αε, hbranch0]
  have hr_at : ContinuousAt rε 0 := hbranch_at.continuousAt.fst
  have hα_at : ContinuousAt αε 0 := hbranch_at.continuousAt.snd
  have hr_lim : Tendsto rε (nhds 0) (nhds (h / 2)) := by have h := hr_at.tendsto; rwa [hr0] at h
  have hα_lim : Tendsto αε (nhds 0) (nhds 0) := by have h := hα_at.tendsto; rwa [hα0] at h
  have hdet_cont : ContinuousAt (fun ε : ℝ ↦ (fderiv ℝ (Δ ε) (rε ε, αε ε)).det) 0 := by
    have hcont_fderiv : ContinuousAt (fderiv ℝ G) (0, (h / 2, 0)) :=
      ((hΔ_smooth.contDiffAt (hU_domG.mem_nhds h0_memG)).fderiv_right
        (m := (0 : ℕ∞)) (by simp)).continuousAt
    have hfd_G : ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦
        fderiv ℝ G q ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (0, (h / 2, 0)) :=
      ContinuousAt.comp
        (g := ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))))
        (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).continuous.continuousAt) hcont_fderiv
    have hmap_at : ContinuousAt (fun ε : ℝ ↦ (ε, (rε ε, αε ε))) 0 :=
      continuousAt_id.prodMk (hr_at.prodMk hα_at)
    have h0_memG' : ((0 : ℝ), (rε 0, αε 0)) ∈ domG := by rw [hr0, hα0]; exact h0_memG
    have hfd_slice : ∀ᶠ ε in nhds 0,
        fderiv ℝ (Δ ε) (rε ε, αε ε) =
          fderiv ℝ G (ε, (rε ε, αε ε)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) := by
      filter_upwards [hmap_at.eventually (hU_domG.mem_nhds h0_memG')] with ε hmem
      have hG_at_ε : DifferentiableAt ℝ G (ε, (rε ε, αε ε)) :=
        (hΔ_smooth.differentiableOn (by simp) _ hmem).differentiableAt (hU_domG.mem_nhds hmem)
      exact (hG_at_ε.hasFDerivAt.comp (rε ε, αε ε)
        (hasFDerivAt_prodMk_right ε (rε ε, αε ε))).fderiv
    have hdet_CLM : Continuous (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L.det) := by
      have heq : (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L.det) =
          fun L ↦ (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
        ext L
        rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd]
        rfl
      rw [heq]
      fun_prop
    have hfd_G' : ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦
        fderiv ℝ G q ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (0, (rε 0, αε 0)) := by
      rw [hr0, hα0]; exact hfd_G
    have hcomp_cont : ContinuousAt
        (fun ε : ℝ ↦ (fderiv ℝ G (ε, (rε ε, αε ε)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).det)
        0 :=
      ContinuousAt.comp (g := fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L.det) hdet_CLM.continuousAt
        (ContinuousAt.comp
          (g := fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ G q ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
          hfd_G' hmap_at)
    exact hcomp_cont.congr_of_eventuallyEq (hfd_slice.mono fun _ h ↦ by simp [h])
  have hdet_val0 : (fderiv ℝ (Δ 0) (rε 0, αε 0)).det =
      Real.pi ^ 2 * a ^ 2 / 32 * (3 * h ^ 2 - 16 * γ) := by
    rw [hr0, hα0, hG_slice_eq.fderiv_eq]
    exact fderiv_avgSystem_half_zero_det hγ hh
  have hdet_lim : Tendsto (fun ε : ℝ ↦ (fderiv ℝ (Δ ε) (rε ε, αε ε)).det) (nhds 0)
      (nhds (Real.pi ^ 2 * a ^ 2 / 32 * (3 * h ^ 2 - 16 * γ))) := by
    have ht := hdet_cont.tendsto
    rwa [hdet_val0] at ht
  have hdet_at0 : (fderiv ℝ (Δ 0) (rε 0, αε 0)).det ≠ 0 := by
    rw [hr0, hα0, hG_slice_eq.fderiv_eq]
    exact hdet0
  have hG_ev : ∀ᶠ ε in nhds 0, Δ ε (rε ε, αε ε) = (0, 0) := by
    filter_upwards [hG_at.eventually_apply_implicitFunction (by simp) hinvG] with ε hε
    simpa [G, rε, αε, hG0] using hε
  have hev_all : ∀ᶠ ε in nhds 0,
      |rε ε - h / 2| < δ₄ / 2 ∧ |αε ε| < δ₄ / 2 ∧
      Δ ε (rε ε, αε ε) = (0, 0) ∧ (fderiv ℝ (Δ ε) (rε ε, αε ε)).det ≠ 0 := by
    filter_upwards [hr_lim.eventually (Metric.ball_mem_nhds (h / 2) (half_pos hδ₄)),
      hα_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hδ₄)),
      hG_ev, hdet_cont.eventually_ne hdet_at0] with ε h1 h2 h3 h4
    rw [Real.dist_eq] at h1
    rw [Real.dist_eq, sub_zero] at h2
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev_all
  refine ⟨min ε₄ ρ, rε, αε, lt_min hε₄ hρ, min_le_left _ _, hr0, hα0,
    hr_smooth, hα_smooth, hr_lim, hα_lim, hdet_lim, fun ε hε ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact lt_of_lt_of_le hε (min_le_right _ _)

/-- Periodic extension of a single-period curve `η` on `[0, T]` to all of `ℝ`. -/
private def periodicGlue (T : ℝ) (η : ℝ → PhaseSpace) (t : ℝ) : PhaseSpace :=
  η (t - (⌊t / T⌋ : ℝ) * T)

private lemma periodicGlue_props {T : ℝ} (hT : 0 < T) {η : ℝ → PhaseSpace}
    {X : PhaseSpace → PhaseSpace} (hper0 : η T = η 0)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt η (X (η t)) t) :
    periodicGlue T η 0 = η 0 ∧
    Function.Periodic (periodicGlue T η) T ∧
    (∀ t, ∃ s ∈ Set.Icc (0 : ℝ) T, periodicGlue T η t = η s) ∧
    (∀ t, HasDerivAt (periodicGlue T η) (X (periodicGlue T η t)) t) := by
  have hrem_ico : ∀ t : ℝ, t - (⌊t / T⌋ : ℝ) * T ∈ Set.Ico (0 : ℝ) T := fun t ↦
    ⟨by have hle := Int.floor_le (t / T); rw [le_div_iff₀ hT] at hle; linarith,
      by have hlt := Int.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT] at hlt; linarith⟩
  have h0 : periodicGlue T η 0 = η 0 := by simp [periodicGlue]
  have hper : Function.Periodic (periodicGlue T η) T := by
    intro t
    dsimp only [periodicGlue]
    rw [show (t + T) / T = t / T + 1 by rw [add_div, div_self hT.ne'], Int.floor_add_one]
    push_cast
    congr 1
    ring
  refine ⟨h0, hper, fun t ↦ ⟨_, Set.Ico_subset_Icc_self (hrem_ico t), rfl⟩, fun t ↦ ?_⟩
  set k : ℤ := ⌊t / T⌋
  set s : ℝ := t - (k : ℝ) * T
  have hs_ico : s ∈ Set.Ico (0 : ℝ) T := hrem_ico t
  by_cases hs0 : s = 0
  · have ht_eq : t = (k : ℝ) * T := by dsimp [s] at hs0; linarith
    have hΓ_t : periodicGlue T η t = η 0 := by
      dsimp only [periodicGlue]
      change η s = η 0
      rw [hs0]
    have hright : HasDerivWithinAt (periodicGlue T η) (X (periodicGlue T η t)) (Set.Ici t) t := by
      have hico : Set.Ico t (t + T) ∈ nhdsWithin t (Set.Ici t) :=
        mem_nhdsWithin.mpr
          ⟨Set.Iio (t + T), isOpen_Iio, Set.mem_Iio.mpr (by linarith), fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
      have hev : periodicGlue T η =ᶠ[nhdsWithin t (Set.Ici t)] fun τ ↦ η (τ - t) := by
        filter_upwards [hico] with τ hτ
        have hfl : ⌊τ / T⌋ = k := by
          rw [Int.floor_eq_iff]
          exact ⟨by rw [le_div_iff₀ hT]; linarith [hτ.1, ht_eq],
            by rw [div_lt_iff₀ hT]; linarith [hτ.2, ht_eq]⟩
        dsimp only [periodicGlue]
        rw [hfl, ht_eq]
      have hd_eta0 : HasDerivAt η (X (η 0)) ((fun τ ↦ τ - t) t) := by
        dsimp only
        rw [sub_self]
        exact hderiv 0 ⟨le_rfl, hT.le⟩
      have hd0 : HasDerivWithinAt (fun τ ↦ η (τ - t)) (X (η 0)) (Set.Ici t) t :=
        ((HasDerivAt.scomp (h := fun τ ↦ τ - t) t hd_eta0
          ((hasDerivAt_id' t).sub_const t)).congr_deriv (one_smul ℝ _)).hasDerivWithinAt
      rw [hΓ_t]
      exact hd0.congr_of_eventuallyEq hev (by simp [hΓ_t])
    have hleft : HasDerivWithinAt (periodicGlue T η) (X (periodicGlue T η t)) (Set.Iic t) t := by
      have hioc : Set.Ioc (t - T) t ∈ nhdsWithin t (Set.Iic t) :=
        mem_nhdsWithin.mpr
          ⟨Set.Ioi (t - T), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith), fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
      have hev : periodicGlue T η =ᶠ[nhdsWithin t (Set.Iic t)] fun τ ↦ η (τ - t + T) := by
        filter_upwards [hioc] with τ hτ
        by_cases hτt : τ = t
        · subst hτt
          simp [hΓ_t, hper0]
        · have hτ_lt : τ < t := lt_of_le_of_ne hτ.2 hτt
          have hfl : ⌊τ / T⌋ = k - 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            exact ⟨by rw [le_div_iff₀ hT]; linarith [hτ.1, ht_eq],
              by rw [div_lt_iff₀ hT]; linarith [hτ_lt, ht_eq]⟩
          dsimp only [periodicGlue]
          rw [hfl, ht_eq]
          push_cast
          congr 1
          ring
      have hd_etaT : HasDerivAt η (X (η T)) ((fun τ ↦ τ - t + T) t) := by
        dsimp only
        rw [sub_self, zero_add]
        exact hderiv T ⟨hT.le, le_rfl⟩
      have hdT : HasDerivWithinAt (fun τ ↦ η (τ - t + T)) (X (η T)) (Set.Iic t) t :=
        ((HasDerivAt.scomp (h := fun τ ↦ τ - t + T) t hd_etaT
          (((hasDerivAt_id' t).sub_const t).add_const T)).congr_deriv
          (one_smul ℝ _)).hasDerivWithinAt
      rw [hΓ_t, ← hper0]
      exact hdT.congr_of_eventuallyEq hev (by simp [hΓ_t, hper0])
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
    exact hleft.union hright
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_ico.1 (Ne.symm hs0)
    have hfl_ev : ∀ᶠ τ in nhds t, ⌊τ / T⌋ = k := by
      have hioo : Set.Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) ∈ nhds t :=
        isOpen_Ioo.mem_nhds ⟨by dsimp [s] at hs_pos; linarith,
          by have hlt := hs_ico.2; dsimp [s] at hlt; linarith⟩
      filter_upwards [hioo] with τ hτ
      rw [Int.floor_eq_iff]
      exact ⟨by rw [le_div_iff₀ hT]; exact hτ.1.le, by rw [div_lt_iff₀ hT]; exact hτ.2⟩
    have hev : periodicGlue T η =ᶠ[nhds t] fun τ ↦ η (τ - (k : ℝ) * T) :=
      hfl_ev.mono fun τ hτ ↦ by dsimp only [periodicGlue]; rw [hτ]
    have hd : HasDerivAt (fun τ ↦ η (τ - (k : ℝ) * T)) (X (η s)) t :=
      (HasDerivAt.scomp (h := fun τ ↦ τ - (k : ℝ) * T) t
        (hderiv s (Set.Ico_subset_Icc_self hs_ico))
        ((hasDerivAt_id' t).sub_const ((k : ℝ) * T))).congr_deriv (one_smul ℝ _)
    change HasDerivAt (periodicGlue T η) (X (η s)) t
    exact hd.congr_of_eventuallyEq hev

/-- Exact multiplier determinant factorization
$\det(DP_\varepsilon(p_0) - I) = \varepsilon^2 \det D\Delta_\varepsilon(p_0)$. -/
private lemma poincare_multiplier_det_eq {ε : ℝ}
    {P Δ : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hP_ev : P =ᶠ[nhds p₀] fun p : ℝ × ℝ ↦ p + ε • Δ p)
    (hΔ_diff : DifferentiableAt ℝ Δ p₀) :
    (fderiv ℝ P p₀ - ContinuousLinearMap.id ℝ (ℝ × ℝ)).det =
      ε ^ 2 * (fderiv ℝ Δ p₀).det := by
  have hfd_P : fderiv ℝ P p₀ = ContinuousLinearMap.id ℝ (ℝ × ℝ) + ε • fderiv ℝ Δ p₀ := by
    rw [hP_ev.fderiv_eq]
    exact ((hasFDerivAt_id p₀).add (hΔ_diff.hasFDerivAt.const_smul ε)).fderiv
  rw [hfd_P, add_sub_cancel_left, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul, Module.finrank_prod, Module.finrank_self]

/-- Non-unit multiplier determinant $\det(DP_\varepsilon(p_0) - I) \neq 0$ from
$P_\varepsilon(p) = p + \varepsilon \Delta_\varepsilon(p)$ and
$\det D\Delta_\varepsilon(p_0) \neq 0$. -/
private lemma poincare_multiplier_det_ne_zero {ε : ℝ} (hε : ε ≠ 0)
    {P Δ : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hP_ev : P =ᶠ[nhds p₀] fun p : ℝ × ℝ ↦ p + ε • Δ p)
    (hΔ_diff : DifferentiableAt ℝ Δ p₀)
    (hdetΔ : (fderiv ℝ Δ p₀).det ≠ 0) :
    (fderiv ℝ P p₀ - ContinuousLinearMap.id ℝ (ℝ × ℝ)).det ≠ 0 := by
  rw [poincare_multiplier_det_eq hP_ev hΔ_diff]
  exact mul_ne_zero (pow_ne_zero 2 hε) hdetΔ

/-- Linear $O(\varepsilon)$ bound near $\varepsilon = 0$ for any function differentiable at $0$. -/
private lemma exists_linear_bound_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : DifferentiableAt ℝ f 0) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ ε, |ε| < δ → ‖f ε - f 0‖ ≤ C * |ε| := by
  have hlo : (fun ε : ℝ ↦ f ε - f 0 - ε • deriv f 0) =o[nhds 0] (fun ε : ℝ ↦ ε) := by
    simpa using hf.hasDerivAt.isLittleO
  have hev : ∀ᶠ ε in nhds (0 : ℝ), ‖f ε - f 0 - ε • deriv f 0‖ ≤ 1 * ‖ε‖ :=
    hlo.bound zero_lt_one
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
  refine ⟨δ, 1 + ‖deriv f 0‖, hδ, by positivity, fun ε hε ↦ ?_⟩
  have h1 := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hε)
  have h2 : ‖f ε - f 0‖ ≤ ‖f ε - f 0 - ε • deriv f 0‖ + ‖ε • deriv f 0‖ := by
    calc ‖f ε - f 0‖
        = ‖(f ε - f 0 - ε • deriv f 0) + ε • deriv f 0‖ := by abel_nf
      _ ≤ ‖f ε - f 0 - ε • deriv f 0‖ + ‖ε • deriv f 0‖ := norm_add_le _ _
  rw [Real.norm_eq_abs, one_mul] at h1
  rw [norm_smul, Real.norm_eq_abs] at h2
  nlinarith

/-- Homogeneity of `gronwallBound` in `(δ, ε)`. -/
private lemma gronwallBound_mul (δ K e r x : ℝ) :
    gronwallBound (δ * r) K (e * r) x = r * gronwallBound δ K e x := by
  by_cases hK : K = 0
  · subst hK; simp [gronwallBound_K0]; ring
  · simp [gronwallBound_of_K_ne_0 hK]; ring

private lemma mkPhase_eq_linComb (X Y PX PY : ℝ) :
    mkPhase X Y PX PY =
      X • mkPhase 1 0 0 0 + Y • mkPhase 0 1 0 0 +
      PX • mkPhase 0 0 1 0 + PY • mkPhase 0 0 0 1 := by
  apply phaseSpace_ext
  · change X = X * 1 + Y * 0 + PX * 0 + PY * 0; ring
  · change Y = X * 0 + Y * 1 + PX * 0 + PY * 0; ring
  · change PX = X * 0 + Y * 0 + PX * 1 + PY * 0; ring
  · change PY = X * 0 + Y * 0 + PX * 0 + PY * 1; ring

private def unpertVectorField (γ : ℝ) (z : PhaseSpace) : PhaseSpace :=
  mkPhase (momX z) (momY z) (-2 * posX z + 2 * γ / posX z ^ 3)
    (-2 * posY z + 2 * γ / posY z ^ 3)

private lemma unpertVectorField_smooth_on_barrierFree (γ : ℝ) :
    ContDiffOn ℝ ⊤ (unpertVectorField γ) barrierFreeDomain := by
  let p1 := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  let p2 := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  have hposX : ContDiffOn ℝ ⊤ posX barrierFreeDomain :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp p1).contDiff.contDiffOn
  have hposY : ContDiffOn ℝ ⊤ posY barrierFreeDomain :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp p1).contDiff.contDiffOn
  have hmomX : ContDiffOn ℝ ⊤ momX barrierFreeDomain :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp p2).contDiff.contDiffOn
  have hmomY : ContDiffOn ℝ ⊤ momY barrierFreeDomain :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp p2).contDiff.contDiffOn
  have hV0_eq : unpertVectorField γ = fun z ↦
      momX z • mkPhase 1 0 0 0 + momY z • mkPhase 0 1 0 0 +
      (-2 * posX z + 2 * γ * (posX z ^ 3)⁻¹) • mkPhase 0 0 1 0 +
      (-2 * posY z + 2 * γ * (posY z ^ 3)⁻¹) • mkPhase 0 0 0 1 := by
    ext1 z; dsimp only [unpertVectorField]; rw [mkPhase_eq_linComb]; simp only [div_eq_mul_inv]
  rw [hV0_eq]
  have hX3 : ContDiffOn ℝ ⊤ (fun z ↦ -2 * posX z + 2 * γ * (posX z ^ 3)⁻¹) barrierFreeDomain :=
    (contDiffOn_const.mul hposX).add
      (contDiffOn_const.mul ((hposX.pow 3).inv fun z hz ↦ pow_ne_zero 3 hz.1))
  have hY3 : ContDiffOn ℝ ⊤ (fun z ↦ -2 * posY z + 2 * γ * (posY z ^ 3)⁻¹) barrierFreeDomain :=
    (contDiffOn_const.mul hposY).add
      (contDiffOn_const.mul ((hposY.pow 3).inv fun z hz ↦ pow_ne_zero 3 hz.2))
  exact (((hmomX.smul contDiffOn_const).add (hmomY.smul contDiffOn_const)).add
    (hX3.smul contDiffOn_const)).add (hY3.smul contDiffOn_const)

/-- Compact neighborhood tube around $\Gamma_0([0, T_{\max}])$ inside `quadrant σ₁ σ₂`,
global Lipschitz constant for the unperturbed vector field $V_0$, linear-in-$|\varepsilon|$
perturbation bound for $X_{\gamma, \varepsilon a} - V_0$, and Lipschitz bound for $\Gamma_0$. -/
private lemma unpertVectorField_tube_bounds {γ a h σ₁ σ₂ T_max : ℝ} (hγ : 0 < γ)
    (hh : 4 * Real.sqrt γ < h) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (_hT : 0 < T_max) :
    let Γ₀ := unpertPhaseLockedOrbit γ h σ₁ σ₂
    let V0 : PhaseSpace → PhaseSpace := unpertVectorField γ
    ∃ (ρ₀ : ℝ) (L : ℝ≥0) (M M_Γ₀ : ℝ),
      0 < ρ₀ ∧ 0 < M ∧ 0 < M_Γ₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ z ∈ Metric.closedBall (Γ₀ t) ρ₀,
        z ∈ quadrant σ₁ σ₂ ∧ V0 z = symplecticForm.hamiltonianVectorField (ttwHamiltonian γ 0) z) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, LipschitzOnWith L V0 (Metric.closedBall (Γ₀ t) ρ₀)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ z ∈ Metric.closedBall (Γ₀ t) ρ₀, ∀ ε : ℝ,
        dist (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a)) z) (V0 z) ≤
          M * |ε|) ∧
      (∀ t₁ ∈ Set.Icc (0 : ℝ) T_max, ∀ t₂ ∈ Set.Icc (0 : ℝ) T_max,
        ‖Γ₀ t₁ - Γ₀ t₂‖ ≤ M_Γ₀ * |t₁ - t₂|) := by
  intro Γ₀ V0
  obtain ⟨_, _, hΓ₀_deriv, _⟩ := unpertPhaseLockedOrbit_props hγ hh hσ₁ hσ₂
  have hΓ₀_cont : Continuous Γ₀ := continuous_iff_continuousAt.mpr fun t ↦
    (hΓ₀_deriv t).continuousAt
  let K_tube : Set PhaseSpace := Γ₀ '' Set.Icc 0 T_max
  have hK_compact : IsCompact K_tube := isCompact_Icc.image hΓ₀_cont
  have hK_sub : K_tube ⊆ quadrant σ₁ σ₂ := by
    rintro z ⟨t, _, rfl⟩
    exact unpertPhaseLockedOrbit_mem_quadrant hγ hh hσ₁ hσ₂ t
  obtain ⟨ρ₀, hρ₀, hthick_sub⟩ :=
    hK_compact.exists_cthickening_subset_open (isOpen_quadrant σ₁ σ₂) hK_sub
  let N_tube : Set PhaseSpace := Metric.cthickening ρ₀ K_tube
  have hN_compact : IsCompact N_tube :=
    Metric.isCompact_of_isClosed_isBounded
      Metric.isClosed_cthickening hK_compact.isBounded.cthickening
  have hN_bf : N_tube ⊆ barrierFreeDomain :=
    hthick_sub.trans quadrant_subset_barrierFreeDomain
  have hV0_smooth : ContDiffOn ℝ ⊤ V0 barrierFreeDomain :=
    unpertVectorField_smooth_on_barrierFree γ
  have hV0_diff : ∀ z ∈ N_tube, DifferentiableAt ℝ V0 z := fun z hz ↦
    ((hV0_smooth.contDiffAt (isOpen_barrierFreeDomain.mem_nhds (hN_bf hz))).differentiableAt
      (by simp))
  have hfderiv_cont : ContinuousOn (fderiv ℝ V0) N_tube :=
    (hV0_smooth.continuousOn_fderiv_of_isOpen isOpen_barrierFreeDomain (by simp)).mono hN_bf
  obtain ⟨L₀, hL₀⟩ := hN_compact.exists_bound_of_continuousOn hfderiv_cont
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right L₀ 0⟩
  let P_pert : PhaseSpace → PhaseSpace := fun z ↦
    mkPhase 0 0 (-2 * a * posX z * posY z ^ 2) (-2 * a * posX z ^ 2 * posY z)
  have hP_pert_cont : Continuous P_pert := by
    have hP_eq : P_pert = fun z ↦
        (0 : ℝ) • mkPhase 1 0 0 0 + (0 : ℝ) • mkPhase 0 1 0 0 +
        (-2 * a * posX z * posY z ^ 2) • mkPhase 0 0 1 0 +
        (-2 * a * posX z ^ 2 * posY z) • mkPhase 0 0 0 1 := by
      ext1 z; dsimp only [P_pert]; rw [mkPhase_eq_linComb]
    rw [hP_eq]
    have hcX : Continuous posX := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      continuous_fst
    have hcY : Continuous posY := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      continuous_fst
    fun_prop
  obtain ⟨M₀, hM₀⟩ := hN_compact.exists_bound_of_continuousOn hP_pert_cont.continuousOn
  let M : ℝ := max M₀ 1
  have hV0_tube_cont : ContinuousOn (fun t ↦ V0 (Γ₀ t)) (Set.Icc 0 T_max) :=
    (hV0_smooth.continuousOn.comp hΓ₀_cont.continuousOn
      fun t _ ↦ quadrant_subset_barrierFreeDomain
        (unpertPhaseLockedOrbit_mem_quadrant hγ hh hσ₁ hσ₂ t))
  obtain ⟨M_Γ0, hM_Γ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hV0_tube_cont
  let M_Γ₀ : ℝ := max M_Γ0 1
  have hball_sub : ∀ t ∈ Set.Icc (0 : ℝ) T_max, Metric.closedBall (Γ₀ t) ρ₀ ⊆ N_tube := by
    intro t ht z hz
    have hmem_K : Γ₀ t ∈ K_tube := ⟨t, ht, rfl⟩
    exact Metric.closedBall_subset_cthickening hmem_K ρ₀ hz
  refine ⟨ρ₀, L, M, M_Γ₀, hρ₀, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · intro t ht z hz
    have hz_N := hball_sub t ht hz
    have hz_q : z ∈ quadrant σ₁ σ₂ := hthick_sub hz_N
    have hz_bf : z ∈ barrierFreeDomain := quadrant_subset_barrierFreeDomain hz_q
    refine ⟨hz_q, ?_⟩
    rw [symplecticForm_hamiltonianVectorField_ttwHamiltonian γ 0 hz_bf]
    apply phaseSpace_ext <;> simp only [mul_zero, zero_mul, sub_zero] <;> rfl
  · intro t ht
    refine (convex_closedBall (Γ₀ t) ρ₀).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ hV0_diff z (hball_sub t ht hz)) fun z hz ↦ ?_
    change ‖fderiv ℝ V0 z‖ ≤ (L : ℝ)
    exact (hL₀ z (hball_sub t ht hz)).trans (le_max_left L₀ 0)
  · intro t ht z hz ε
    have hz_bf : z ∈ barrierFreeDomain := hN_bf (hball_sub t ht hz)
    rw [symplecticForm_hamiltonianVectorField_ttwHamiltonian γ (ε * a) hz_bf, dist_eq_norm]
    have hdiff : mkPhase (momX z) (momY z)
          (-2 * posX z + 2 * γ / posX z ^ 3 - 2 * (ε * a) * posX z * posY z ^ 2)
          (-2 * posY z + 2 * γ / posY z ^ 3 - 2 * (ε * a) * posX z ^ 2 * posY z) - V0 z =
        ε • P_pert z := by
      apply phaseSpace_ext
      · change momX z - momX z = ε * 0; ring
      · change momY z - momY z = ε * 0; ring
      · change (-2 * posX z + 2 * γ / posX z ^ 3 - 2 * (ε * a) * posX z * posY z ^ 2) -
          (-2 * posX z + 2 * γ / posX z ^ 3) = ε * (-2 * a * posX z * posY z ^ 2); ring
      · change (-2 * posY z + 2 * γ / posY z ^ 3 - 2 * (ε * a) * posX z ^ 2 * posY z) -
          (-2 * posY z + 2 * γ / posY z ^ 3) = ε * (-2 * a * posX z ^ 2 * posY z); ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hM₀ z (hball_sub t ht hz)).trans (le_max_left M₀ 1)) (abs_nonneg ε)
  · intro t₁ ht₁ t₂ ht₂
    let M_nn : ℝ≥0 := ⟨M_Γ₀, by positivity⟩
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) T_max, ‖V0 (Γ₀ t)‖₊ ≤ M_nn := fun t ht ↦
      (hM_Γ0 t ht).trans (le_max_left M_Γ0 1)
    have hderiv_V0 : ∀ t ∈ Set.Icc (0 : ℝ) T_max, HasDerivAt Γ₀ (V0 (Γ₀ t)) t := by
      intro t _
      have hz_bf : Γ₀ t ∈ barrierFreeDomain :=
        quadrant_subset_barrierFreeDomain (unpertPhaseLockedOrbit_mem_quadrant hγ hh hσ₁ hσ₂ t)
      have h1 := hΓ₀_deriv t
      rw [symplecticForm_hamiltonianVectorField_ttwHamiltonian γ 0 hz_bf] at h1
      convert h1 using 2
      apply phaseSpace_ext <;> simp only [mul_zero, zero_mul, sub_zero] <;> rfl
    have hlip := (convex_Icc (0 : ℝ) T_max).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (hderiv_V0 t ht).hasDerivWithinAt) hbd
    have hdist := hlip.dist_le_mul t₁ ht₁ t₂ ht₂
    rw [dist_eq_norm, Real.dist_eq] at hdist
    exact hdist

/-- Exit-time Grönwall bound: if `Γ_ε` solves Hamilton's equations for `ttwHamiltonian γ (ε * a)`
with `‖Γ_ε 0 - Γ₀ 0‖ ≤ C_ic * |ε|` and `gronwallBound C_ic L M T_max * |ε| < ρ₀`, then
`Γ_ε t` remains inside `closedBall (Γ₀ t) ρ₀` and satisfies `‖Γ_ε t - Γ₀ t‖ ≤ C_traj * |ε|` on
`[0, T_max]`. -/
private lemma exit_time_gronwall_bound {γ a T_max ρ₀ C_ic M : ℝ} {L : ℝ≥0}
    (hT : 0 < T_max) (hρ₀ : 0 < ρ₀) (hC_ic : 0 ≤ C_ic) (hM : 0 < M)
    {Γ₀ : ℝ → PhaseSpace} {V0 : PhaseSpace → PhaseSpace}
    (hΓ₀_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T_max, HasDerivAt Γ₀ (V0 (Γ₀ t)) t)
    (hV0_lip : ∀ t ∈ Set.Icc (0 : ℝ) T_max, LipschitzOnWith L V0 (Metric.closedBall (Γ₀ t) ρ₀))
    (hpert_bd : ∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ z ∈ Metric.closedBall (Γ₀ t) ρ₀, ∀ ε : ℝ,
      dist (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a)) z) (V0 z) ≤
        M * |ε|)
    {ε : ℝ} {Γε_fn : ℝ → PhaseSpace}
    (hΓ_deriv : ∀ t, HasDerivAt Γε_fn
      (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a)) (Γε_fn t)) t)
    (hΓ_ic : ‖Γε_fn 0 - Γ₀ 0‖ ≤ C_ic * |ε|)
    (hsmall : gronwallBound C_ic (L : ℝ) M T_max * |ε| < ρ₀) :
    ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      ‖Γε_fn t - Γ₀ t‖ ≤ gronwallBound C_ic (L : ℝ) M T_max * |ε| := by
  let C_traj : ℝ := gronwallBound C_ic (L : ℝ) M T_max
  have hΓε_cont : Continuous Γε_fn := continuous_iff_continuousAt.mpr fun t ↦
    (hΓ_deriv t).continuousAt
  have hΓ₀_cont : ContinuousOn Γ₀ (Set.Icc 0 T_max) :=
    fun t ht ↦ (hΓ₀_deriv t ht).continuousAt.continuousWithinAt
  have hC_le : C_ic ≤ C_traj := by
    calc C_ic = gronwallBound C_ic (L : ℝ) M 0 := (gronwallBound_x0 _ _ _).symm
      _ ≤ C_traj := gronwallBound_mono hC_ic hM.le L.coe_nonneg hT.le
  have hmono : ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      gronwallBound (C_ic * |ε|) (L : ℝ) (M * |ε|) t ≤ C_traj * |ε| := fun t ht ↦ by
    rw [gronwallBound_mul, mul_comm |ε|]
    exact mul_le_mul_of_nonneg_right
      (gronwallBound_mono hC_ic hM.le L.coe_nonneg ht.2) (abs_nonneg ε)
  have hstay : ∀ t ∈ Set.Icc (0 : ℝ) T_max, dist (Γε_fn t) (Γ₀ t) < ρ₀ := by
    by_contra hnot
    push Not at hnot
    let S_bad : Set ℝ := {t ∈ Set.Icc (0 : ℝ) T_max | ρ₀ ≤ dist (Γε_fn t) (Γ₀ t)}
    have hS_ne : S_bad.Nonempty := by obtain ⟨t, ht, hle⟩ := hnot; exact ⟨t, ht, hle⟩
    have hdist_cont : ContinuousOn (fun t ↦ dist (Γε_fn t) (Γ₀ t)) (Set.Icc 0 T_max) :=
      fun t ht ↦ (continuous_dist.continuousAt.comp
        (hΓε_cont.continuousAt.prodMk (hΓ₀_deriv t ht).continuousAt)).continuousWithinAt
    have hS_closed : IsClosed S_bad :=
      hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S_bad := ⟨0, fun _ ht ↦ ht.1.1⟩
    set t₀ : ℝ := sInf S_bad
    have ht₀_mem : t₀ ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_ne0 : t₀ ≠ 0 := by
      intro h0
      have hbad : ρ₀ ≤ dist (Γε_fn 0) (Γ₀ 0) := by simpa [h0] using ht₀_mem.2
      rw [dist_eq_norm] at hbad
      have hle_ic : C_ic * |ε| ≤ C_traj * |ε| :=
        mul_le_mul_of_nonneg_right hC_le (abs_nonneg ε)
      linarith
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (Ne.symm ht₀_ne0)
    have ht₀_le : t₀ ≤ T_max := ht₀_mem.1.2
    have hsub_mem : ∀ t ∈ Set.Ico 0 t₀, Γε_fn t ∈ Metric.closedBall (Γ₀ t) ρ₀ := by
      intro t ht
      have ht_icc : t ∈ Set.Icc 0 T_max := ⟨ht.1, ht.2.le.trans ht₀_le⟩
      have ht_not : t ∉ S_bad := notMem_of_lt_csInf ht.2 hS_bdd
      have hlt : dist (Γε_fn t) (Γ₀ t) < ρ₀ := by
        by_contra hge
        exact ht_not ⟨ht_icc, not_lt.mp hge⟩
      exact hlt.le
    have hgron := dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ z ↦ V0 z) (s := fun t ↦ Metric.closedBall (Γ₀ t) ρ₀) (K := L)
      (f := Γε_fn) (g := Γ₀)
      (f' := fun t ↦ symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a)) (Γε_fn t))
      (g' := fun t ↦ V0 (Γ₀ t)) (a := 0) (b := t₀)
      (εf := M * |ε|) (εg := 0) (δ := C_ic * |ε|)
      (fun t ht ↦ hV0_lip t ⟨ht.1, ht.2.le.trans ht₀_le⟩)
      hΓε_cont.continuousOn (fun t _ ↦ (hΓ_deriv t).hasDerivWithinAt)
      (fun t ht ↦ hpert_bd t ⟨ht.1, ht.2.le.trans ht₀_le⟩ _ (hsub_mem t ht) ε)
      hsub_mem
      (hΓ₀_cont.mono (Set.Icc_subset_Icc_right ht₀_le))
      (fun t ht ↦ (hΓ₀_deriv t ⟨ht.1, ht.2.le.trans ht₀_le⟩).hasDerivWithinAt)
      (fun _ _ ↦ by rw [dist_self])
      (fun _ _ ↦ Metric.mem_closedBall_self hρ₀.le)
      (by simpa [dist_eq_norm] using hΓ_ic)
      t₀ ⟨ht₀_pos.le, le_rfl⟩
    rw [add_zero, sub_zero] at hgron
    have h1 := hgron.trans (hmono t₀ ht₀_mem.1)
    linarith [ht₀_mem.2]
  have hgron_all := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ z ↦ V0 z) (s := fun t ↦ Metric.closedBall (Γ₀ t) ρ₀) (K := L)
    (f := Γε_fn) (g := Γ₀)
    (f' := fun t ↦ symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a)) (Γε_fn t))
    (g' := fun t ↦ V0 (Γ₀ t)) (a := 0) (b := T_max)
    (εf := M * |ε|) (εg := 0) (δ := C_ic * |ε|)
    (fun t ht ↦ hV0_lip t (Set.Ico_subset_Icc_self ht))
    hΓε_cont.continuousOn (fun t _ ↦ (hΓ_deriv t).hasDerivWithinAt)
    (fun t ht ↦ hpert_bd t (Set.Ico_subset_Icc_self ht) _
      (hstay t (Set.Ico_subset_Icc_self ht)).le ε)
    (fun t ht ↦ (hstay t (Set.Ico_subset_Icc_self ht)).le)
    hΓ₀_cont
    (fun t ht ↦ (hΓ₀_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ ↦ by rw [dist_self])
    (fun _ _ ↦ Metric.mem_closedBall_self hρ₀.le)
    (by simpa [dist_eq_norm] using hΓ_ic)
  intro t ht
  have h1 := hgron_all t ht
  rw [add_zero, sub_zero, dist_eq_norm] at h1
  exact h1.trans (hmono t ht)

/-- $O(\varepsilon)$ period bound $|T_\varepsilon - \pi / \sqrt{2}| \le C_{\mathrm{per}}
|\varepsilon|$ derived from $T_\varepsilon \to \pi / \sqrt{2}$, $T_\varepsilon$-periodicity of
$\Gamma_\varepsilon$, and uniform $O(\varepsilon)$ proximity to $\Gamma_0$ on $[0, T_0 + 1]$. -/
private lemma period_linear_rate_of_traj_bound {γ h σ₁ σ₂ ε_traj C_traj : ℝ}
    (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h) (hσ₁ : σ₁ ^ 2 = 1) (_hσ₂ : σ₂ ^ 2 = 1)
    (hε_traj : 0 < ε_traj) (hC_traj : 0 < C_traj)
    {Tε : ℝ → ℝ} {Γε : ℝ → ℝ → PhaseSpace}
    (hT_lim : Tendsto Tε (nhds 0) (nhds (Real.pi / Real.sqrt 2)))
    (hT_pos : ∀ ε, 0 < |ε| → |ε| < ε_traj → 0 < Tε ε)
    (hΓ_per : ∀ ε, 0 < |ε| → |ε| < ε_traj → Function.Periodic (Γε ε) (Tε ε))
    (hΓ_bound : ∀ ε, 0 < |ε| → |ε| < ε_traj →
      ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / Real.sqrt 2 + 1),
        ‖Γε ε t - unpertPhaseLockedOrbit γ h σ₁ σ₂ t‖ ≤ C_traj * |ε|) :
    ∃ (ε_p C_per : ℝ), 0 < ε_p ∧ ε_p ≤ ε_traj ∧ 0 < C_per ∧
      ∀ ε, 0 < |ε| → |ε| < ε_p → |Tε ε - Real.pi / Real.sqrt 2| ≤ C_per * |ε| := by
  let Γ₀ := unpertPhaseLockedOrbit γ h σ₁ σ₂
  let T₀ : ℝ := Real.pi / Real.sqrt 2
  have hbar : barrierScale γ < h / 2 := by rw [barrierScale_def]; linarith
  have hR_pos : 0 < polarRadius γ (h / 2) := polarRadius_pos hγ hbar
  have hrad_pos : 0 < h / 4 + polarRadius γ (h / 2) := by
    have h0 := polarRadialFactor_pos hγ hbar 0
    rw [Real.cos_zero, mul_one] at h0
    linarith
  let δ_T : ℝ := min 1 (Real.pi / (4 * Real.sqrt 2))
  have hδ_T_pos : 0 < δ_T := lt_min zero_lt_one (by positivity)
  obtain ⟨ρ_T, hρ_T_pos, hρ_T_ball⟩ :=
    Metric.nhds_basis_ball.eventually_iff.mp (hT_lim.eventually (Metric.ball_mem_nhds T₀ hδ_T_pos))
  let c_per : ℝ :=
    (Real.sqrt 2 * polarRadius γ (h / 2) * (2 / Real.pi) * (2 * Real.sqrt 2)) /
      Real.sqrt (h / 4 + polarRadius γ (h / 2))
  have hc_per_pos : 0 < c_per := by positivity
  let C_per : ℝ := 2 * C_traj / c_per
  refine ⟨min ε_traj ρ_T, C_per, lt_min hε_traj hρ_T_pos, min_le_left _ _, by positivity, ?_⟩
  intro ε hε_pos hε_lt
  have hε_traj' : |ε| < ε_traj := hε_lt.trans_le (min_le_left _ _)
  have hε_ρ : |ε| < ρ_T := hε_lt.trans_le (min_le_right _ _)
  have hT_dist : |Tε ε - T₀| < δ_T := by
    have hmem := hρ_T_ball (by simpa [Metric.mem_ball, Real.dist_eq] using hε_ρ)
    simpa [Metric.mem_ball, Real.dist_eq] using hmem
  have hT_pos' : 0 < Tε ε := hT_pos ε hε_pos hε_traj'
  have hT_le : Tε ε ≤ T₀ + 1 := by
    have h1 := (abs_lt.mp hT_dist).2
    linarith [min_le_left 1 (Real.pi / (4 * Real.sqrt 2))]
  have hT_icc : Tε ε ∈ Set.Icc (0 : ℝ) (T₀ + 1) := ⟨hT_pos'.le, hT_le⟩
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (T₀ + 1) := ⟨le_rfl, by positivity⟩
  have hper_eq : Γε ε (Tε ε) = Γε ε 0 := by simpa using (hΓ_per ε hε_pos hε_traj') 0
  have hΓ₀_diff : ‖Γ₀ (Tε ε) - Γ₀ 0‖ ≤ 2 * C_traj * |ε| := by
    calc ‖Γ₀ (Tε ε) - Γ₀ 0‖
        = ‖(Γ₀ (Tε ε) - Γε ε (Tε ε)) + (Γε ε 0 - Γ₀ 0)‖ := by rw [hper_eq]; abel_nf
      _ ≤ ‖Γ₀ (Tε ε) - Γε ε (Tε ε)‖ + ‖Γε ε 0 - Γ₀ 0‖ := norm_add_le _ _
      _ = ‖Γε ε (Tε ε) - Γ₀ (Tε ε)‖ + ‖Γε ε 0 - Γ₀ 0‖ := by rw [norm_sub_rev]
      _ ≤ C_traj * |ε| + C_traj * |ε| :=
        add_le_add (hΓ_bound ε hε_pos hε_traj' (Tε ε) hT_icc)
          (hΓ_bound ε hε_pos hε_traj' 0 h0_icc)
      _ = 2 * C_traj * |ε| := by ring
  have hmomX_le : |momX (Γ₀ (Tε ε))| ≤ 2 * C_traj * |ε| := by
    have hmom0 : momX (Γ₀ 0) = 0 := by
      simp [Γ₀, unpertPhaseLockedOrbit_def, momX_polarCoord]
    have hcomp : |momX (Γ₀ (Tε ε))| = |(Γ₀ (Tε ε) - Γ₀ 0).2 0| := by
      calc |momX (Γ₀ (Tε ε))|
          = |momX (Γ₀ (Tε ε)) - momX (Γ₀ 0)| := by rw [hmom0, sub_zero]
        _ = |(Γ₀ (Tε ε) - Γ₀ 0).2 0| := rfl
    rw [hcomp]
    have h1 : |(Γ₀ (Tε ε) - Γ₀ 0).2 0| ≤ ‖(Γ₀ (Tε ε) - Γ₀ 0).2‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Γ₀ (Tε ε) - Γ₀ 0).2 (0 : Fin 2)
    have h2 : ‖(Γ₀ (Tε ε) - Γ₀ 0).2‖ ≤ ‖Γ₀ (Tε ε) - Γ₀ 0‖ := norm_snd_le _
    exact (h1.trans h2).trans hΓ₀_diff
  have harg_bd : |2 * Real.sqrt 2 * (Tε ε - T₀)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2)]
    have hle : |Tε ε - T₀| ≤ Real.pi / (4 * Real.sqrt 2) :=
      hT_dist.le.trans (min_le_right _ _)
    calc 2 * Real.sqrt 2 * |Tε ε - T₀|
        ≤ 2 * Real.sqrt 2 * (Real.pi / (4 * Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = Real.pi / 2 := by
          have h2ne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [h2ne]; ring
  have hsin_eq : Real.sin (2 * Real.sqrt 2 * Tε ε) =
      Real.sin (2 * Real.sqrt 2 * (Tε ε - T₀)) := by
    have harg : 2 * Real.sqrt 2 * Tε ε = 2 * Real.sqrt 2 * (Tε ε - T₀) + 2 * Real.pi := by
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      dsimp only [T₀]; field_simp [h2ne]; ring
    rw [harg, Real.sin_add_two_pi]
  have hsin_lb : 2 / Real.pi * (2 * Real.sqrt 2 * |Tε ε - T₀|) ≤
      |Real.sin (2 * Real.sqrt 2 * Tε ε)| := by
    rw [hsin_eq]
    have h1 := Real.mul_abs_le_abs_sin harg_bd
    rwa [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2)] at h1
  have hden_pos : 0 < (h / 2) / 2 + polarRadius γ (h / 2) * Real.cos (2 * Real.sqrt 2 * Tε ε) :=
    polarRadialFactor_pos hγ hbar (2 * Real.sqrt 2 * Tε ε)
  have hden_le : Real.sqrt (h / 2 / 2 + polarRadius γ (h / 2) * Real.cos (2 * Real.sqrt 2 * Tε ε)) ≤
      Real.sqrt (h / 4 + polarRadius γ (h / 2)) := by
    apply Real.sqrt_le_sqrt
    nlinarith [Real.cos_le_one (2 * Real.sqrt 2 * Tε ε), hR_pos]
  have hσ₁_abs : |σ₁| = 1 := by
    rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl <;> simp
  have hmom_lb : c_per * |Tε ε - T₀| ≤ |momX (Γ₀ (Tε ε))| := by
    simp only [Γ₀, unpertPhaseLockedOrbit_def, momX_polarCoord]
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_mul, hσ₁_abs, one_mul,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)), abs_of_pos hR_pos,
      abs_of_pos (Real.sqrt_pos.mpr hden_pos)]
    have hden_sqrt_pos :
        0 < Real.sqrt (h / 2 / 2 + polarRadius γ (h / 2) * Real.cos (2 * Real.sqrt 2 * Tε ε)) :=
      Real.sqrt_pos.mpr hden_pos
    have heq_lhs :
        c_per * |Tε ε - T₀| =
          Real.sqrt 2 * polarRadius γ (h / 2) * (2 / Real.pi * (2 * Real.sqrt 2 * |Tε ε - T₀|)) /
            Real.sqrt (h / 4 + polarRadius γ (h / 2)) := by
      dsimp only [c_per]; ring
    rw [heq_lhs]
    gcongr
  have h1 : c_per * |Tε ε - T₀| ≤ 2 * C_traj * |ε| := hmom_lb.trans hmomX_le
  calc |Tε ε - Real.pi / Real.sqrt 2|
      = |Tε ε - T₀| := rfl
    _ ≤ (2 * C_traj * |ε|) / c_per := (le_div_iff₀ hc_per_pos).mpr (by linarith)
    _ = C_per * |ε| := by dsimp only [C_per]; ring

/-- Uniform all-time proximity with period rescaling `t ↦ t * (Tε / T₀)` from the single-period
bound on `[0, T₀ + 1]`, periodicity, and Lipschitz continuity of `Γ₀`. -/
private lemma rescaled_periodic_bound {T₀ Tε C_traj C_per M_Γ₀ ε : ℝ}
    (hT₀ : 0 < T₀) (hTε : 0 < Tε) (hTε_le : Tε ≤ T₀ + 1)
    (hT_rate : |Tε - T₀| ≤ C_per * |ε|)
    {Γε_fn Γ₀ : ℝ → PhaseSpace}
    (hΓε_per : Function.Periodic Γε_fn Tε) (hΓ₀_per : Function.Periodic Γ₀ T₀)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) (T₀ + 1), ‖Γε_fn s - Γ₀ s‖ ≤ C_traj * |ε|)
    (hΓ₀_lip : ∀ t₁ ∈ Set.Icc (0 : ℝ) (T₀ + 1), ∀ t₂ ∈ Set.Icc (0 : ℝ) (T₀ + 1),
      ‖Γ₀ t₁ - Γ₀ t₂‖ ≤ M_Γ₀ * |t₁ - t₂|) (hM_Γ₀ : 0 ≤ M_Γ₀) :
    ∀ t : ℝ, ‖Γε_fn (t * (Tε / T₀)) - Γ₀ t‖ ≤ (C_traj + M_Γ₀ * C_per) * |ε| := by
  intro t
  set k : ℤ := ⌊t / T₀⌋
  set s : ℝ := t - (k : ℝ) * T₀
  have hs_ge : 0 ≤ s := by
    have hle := Int.floor_le (t / T₀)
    rw [le_div_iff₀ hT₀] at hle
    dsimp only [s]; linarith
  have hs_lt : s < T₀ := by
    have hlt := Int.lt_floor_add_one (t / T₀)
    rw [div_lt_iff₀ hT₀] at hlt
    dsimp only [s]; linarith
  have hs_icc : s ∈ Set.Icc (0 : ℝ) (T₀ + 1) := ⟨hs_ge, by linarith⟩
  have ht_eq : t = s + (k : ℝ) * T₀ := by dsimp only [s]; ring
  have hΓ₀_eq : Γ₀ t = Γ₀ s := by
    rw [ht_eq]; exact (hΓ₀_per.int_mul k) s
  let s' : ℝ := s * (Tε / T₀)
  have hscaled_eq : t * (Tε / T₀) = s' + (k : ℝ) * Tε := by
    dsimp only [s']
    rw [ht_eq]
    field_simp [hT₀.ne']
  have hΓε_eq : Γε_fn (t * (Tε / T₀)) = Γε_fn s' := by
    rw [hscaled_eq]; exact (hΓε_per.int_mul k) s'
  have hs'_ge : 0 ≤ s' := mul_nonneg hs_ge (div_nonneg hTε.le hT₀.le)
  have hs'_le : s' ≤ T₀ + 1 := by
    have h1 : s' ≤ T₀ * (Tε / T₀) :=
      mul_le_mul_of_nonneg_right hs_lt.le (div_nonneg hTε.le hT₀.le)
    rw [mul_div_cancel₀ _ hT₀.ne'] at h1
    exact h1.trans hTε_le
  have hs'_icc : s' ∈ Set.Icc (0 : ℝ) (T₀ + 1) := ⟨hs'_ge, hs'_le⟩
  have hs_diff : |s' - s| ≤ C_per * |ε| := by
    have hfac : s' - s = (s / T₀) * (Tε - T₀) := by
      dsimp only [s']; field_simp [hT₀.ne']
    rw [hfac, abs_mul, abs_of_nonneg (div_nonneg hs_ge hT₀.le)]
    have hs_div_le : s / T₀ ≤ 1 := (div_le_one hT₀).mpr hs_lt.le
    calc (s / T₀) * |Tε - T₀| ≤ 1 * |Tε - T₀| :=
          mul_le_mul_of_nonneg_right hs_div_le (abs_nonneg _)
      _ = |Tε - T₀| := one_mul _
      _ ≤ C_per * |ε| := hT_rate
  rw [hΓε_eq, hΓ₀_eq]
  calc ‖Γε_fn s' - Γ₀ s‖
      = ‖(Γε_fn s' - Γ₀ s') + (Γ₀ s' - Γ₀ s)‖ := by abel_nf
    _ ≤ ‖Γε_fn s' - Γ₀ s'‖ + ‖Γ₀ s' - Γ₀ s‖ := norm_add_le _ _
    _ ≤ C_traj * |ε| + M_Γ₀ * |s' - s| :=
      add_le_add (hbound s' hs'_icc) (hΓ₀_lip s' hs'_icc s hs_icc)
    _ ≤ C_traj * |ε| + M_Γ₀ * (C_per * |ε|) := by gcongr
    _ = (C_traj + M_Γ₀ * C_per) * |ε| := by ring

/-! ### 3. Phase-locked periodic orbit $\Gamma_\varepsilon(h)$ and non-unit multiplier -/

/-- **Persistence, $O(\varepsilon)$ rates, uniform orbital proximity, and second-order multiplier
determinant limit for $\Gamma_\varepsilon(h)$**:
for $\gamma > 0$, $a \neq 0$, $h > 4\sqrt{\gamma}$, and $\sigma_1^2 = \sigma_2^2 = 1$, there
exist $\varepsilon_0 > 0$, $C > 0$, fixed points $(r_\varepsilon, \alpha_\varepsilon)$, periods
$T_\varepsilon > 0$, periodic curves $\Gamma_\varepsilon : \mathbb{R} \to \mathrm{PhaseSpace}$,
an energy-surface branch $S_\varepsilon$, a reduced polar section chart
$\psi_\varepsilon$, and reduced Poincaré return maps $P_\varepsilon$ satisfying all properties of
`exists_phaseLocked_periodicOrbit` together with:
1. Exact energy constraint at $\theta = 0$:
   $r_\varepsilon + s_\varepsilon + \varepsilon a(r_\varepsilon / 2 + R(r_\varepsilon))
   (s_\varepsilon / 2 + R(s_\varepsilon)\cos\alpha_\varepsilon) = h$
   with $s_\varepsilon = S_\varepsilon(\varepsilon, 0, r_\varepsilon, \alpha_\varepsilon)$ and
   $\Gamma_\varepsilon(0) = \mathrm{polarCoord}\,\gamma\,\sigma_1\,\sigma_2\,r_\varepsilon\,0\,
   s_\varepsilon\,\alpha_\varepsilon$;
2. $O(\varepsilon)$ rates for parameters, initial condition, and period:
   $|r_\varepsilon - h/2| \le C|\varepsilon|$, $|\alpha_\varepsilon| \le C|\varepsilon|$,
   $|s_\varepsilon - h/2| \le C|\varepsilon|$,
   $\|\Gamma_\varepsilon(0) - \Gamma_0(0)\| \le C|\varepsilon|$, and
   $|T_\varepsilon - \pi/\sqrt{2}| \le C|\varepsilon|$;
3. Uniform $O(\varepsilon)$ orbital proximity to $\Gamma_0(t)$ on $[0, \pi/\sqrt{2}]$ and
   uniformly for all $t \in \mathbb{R}$ under time rescaling $t \mapsto t\,T_\varepsilon /
   (\pi / \sqrt{2})$;
4. Exact second-order multiplier determinant limit:
   $\lim_{\varepsilon \to 0} \frac{\det(DP_\varepsilon(r_\varepsilon, \alpha_\varepsilon) - I)}
   {\varepsilon^2} = \frac{\pi^2 a^2}{32}(3h^2 - 16\gamma)$. -/
theorem exists_phaseLocked_periodicOrbit_with_rates {γ a h σ₁ σ₂ : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hh : 4 * Real.sqrt γ < h) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) :
    ∃ (ε₀ C : ℝ) (rε αε Tε : ℝ → ℝ) (Γε : ℝ → ℝ → PhaseSpace)
      (Sε : ℝ → ℝ → ℝ → ℝ → ℝ) (ψε : ℝ → ℝ → ℝ → ℝ → PhaseSpace)
      (Pε : ℝ → ℝ × ℝ → ℝ × ℝ),
      0 < ε₀ ∧ 0 < C ∧
      (∀ ε, 0 < |ε| → |ε| < ε₀ →
        let X := symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a))
        0 < Tε ε ∧
        (∀ t, Γε ε t ∈ quadrant σ₁ σ₂) ∧
        (∀ t, ttwHamiltonian γ (ε * a) (Γε ε t) = h) ∧
        (∀ t, HasDerivAt (Γε ε) (X (Γε ε t)) t) ∧
        Function.Periodic (Γε ε) (Tε ε) ∧
        Γε ε 0 = ψε ε 0 (rε ε) (αε ε) ∧
        Γε ε 0 = polarCoord γ σ₁ σ₂ (rε ε) 0 (Sε ε 0 (rε ε) (αε ε)) (αε ε) ∧
        rε ε + Sε ε 0 (rε ε) (αε ε) +
          ε * a * (rε ε / 2 + polarRadius γ (rε ε)) *
            (Sε ε 0 (rε ε) (αε ε) / 2 +
              polarRadius γ (Sε ε 0 (rε ε) (αε ε)) * Real.cos (αε ε)) = h ∧
        Pε ε (rε ε, αε ε) = (rε ε, αε ε) ∧
        (fderiv ℝ (Pε ε) (rε ε, αε ε) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).det ≠ 0 ∧
        |rε ε - h / 2| ≤ C * |ε| ∧
        |αε ε| ≤ C * |ε| ∧
        |Sε ε 0 (rε ε) (αε ε) - h / 2| ≤ C * |ε| ∧
        ‖Γε ε 0 - unpertPhaseLockedOrbit γ h σ₁ σ₂ 0‖ ≤ C * |ε| ∧
        |Tε ε - Real.pi / Real.sqrt 2| ≤ C * |ε| ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / Real.sqrt 2),
          ‖Γε ε t - unpertPhaseLockedOrbit γ h σ₁ σ₂ t‖ ≤ C * |ε|) ∧
        (∀ t : ℝ,
          ‖Γε ε (t * (Tε ε / (Real.pi / Real.sqrt 2))) -
            unpertPhaseLockedOrbit γ h σ₁ σ₂ t‖ ≤ C * |ε|) ∧
        (∃ (Uθ Ur Uα : Set ℝ), IsOpen Uθ ∧ IsOpen Ur ∧ IsOpen Uα ∧
          (0 : ℝ) ∈ Uθ ∧ rε ε ∈ Ur ∧ αε ε ∈ Uα ∧
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun q : ℝ × ℝ × ℝ ↦ ψε ε q.1 q.2.1 q.2.2) (Uθ ×ˢ (Ur ×ˢ Uα)) ∧
          (∀ θ ∈ Uθ, ∀ r ∈ Ur, ∀ α ∈ Uα,
            ψε ε θ r α ∈ quadrant σ₁ σ₂ ∧
            ttwHamiltonian γ (ε * a) (ψε ε θ r α) = h) ∧
          (∀ r ∈ Ur, ∀ α ∈ Uα,
            barrierScale γ < r ∧ barrierScale γ < Sε ε 0 r α ∧
            ψε ε 0 r α = polarCoord γ σ₁ σ₂ r 0 (Sε ε 0 r α) α) ∧
          (∃ cθ : ℝ, 0 < cθ ∧
            fderiv ℝ (fun θ ↦ ψε ε θ (rε ε) (αε ε)) 0 (1 : ℝ) = cθ • X (Γε ε 0)) ∧
          LinearIndependent ℝ
            ![fderiv ℝ (fun θ ↦ ψε ε θ (rε ε) (αε ε)) 0 (1 : ℝ),
              fderiv ℝ (fun r ↦ ψε ε 0 r (αε ε)) (rε ε) (1 : ℝ),
              fderiv ℝ (fun α ↦ ψε ε 0 (rε ε) α) (αε ε) (1 : ℝ)] ∧
          (∃ W₀ : Set (ℝ × ℝ), IsOpen W₀ ∧ (rε ε, αε ε) ∈ W₀ ∧
            W₀ ⊆ Ur ×ˢ Uα ∧
            DifferentiableOn ℝ (Pε ε) W₀ ∧
            ∀ p ∈ W₀, ∃ (τ : ℝ) (θ_p : ℝ → ℝ) (η : ℝ → PhaseSpace),
              0 < τ ∧ τ ≤ Tε ε + 1 ∧
              θ_p 0 = 0 ∧ θ_p τ = 2 * Real.pi ∧
              (∀ t ∈ Set.Ioo (0 : ℝ) τ, θ_p t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) ∧
              η 0 = ψε ε 0 p.1 p.2 ∧
              η τ = ψε ε 0 (Pε ε p).1 (Pε ε p).2 ∧
              (∀ t ∈ Set.Icc (0 : ℝ) τ,
                η t = ψε ε (θ_p t) p.1 p.2 ∧
                η t ∈ quadrant σ₁ σ₂ ∧
                HasDerivAt η (X (η t)) t)))) ∧
      Tendsto rε (nhds 0) (nhds (h / 2)) ∧
      Tendsto αε (nhds 0) (nhds 0) ∧
      Tendsto Tε (nhds 0) (nhds (Real.pi / Real.sqrt 2)) ∧
      Tendsto (fun ε ↦ Γε ε 0) (nhds 0)
        (nhds (mkPhase (σ₁ * Real.sqrt (h / 4 + polarRadius γ (h / 2)))
          (σ₂ * Real.sqrt (h / 4 + polarRadius γ (h / 2))) 0 0)) ∧
      Tendsto (fun ε ↦ (fderiv ℝ (Pε ε) (rε ε, αε ε) -
        ContinuousLinearMap.id ℝ (ℝ × ℝ)).det / ε ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds (Real.pi ^ 2 * a ^ 2 / 32 * (3 * h ^ 2 - 16 * γ))) := by
  obtain ⟨ε₄, δ₄, S, P, Δ, ψε, τMap, θOfTime, ηMap, hε₄, hδ₄,
    hS_smooth, hP_smooth, hΔ_smooth, hP_decomp, hΔ0, hS0, hτ_cont, hτ0, hchart⟩ :=
    exists_polar_return_chart (a := a) hγ hh hσ₁ hσ₂
  obtain ⟨ε₀, rε, αε, hε₀, hε₀_le, hr0, hα0, hr_smooth, hα_smooth,
    hr_lim, hα_lim, hdet_lim, hbranch⟩ :=
    exists_ift_fixed_branch hγ ha hh hε₄ hδ₄ hΔ_smooth hΔ0
  let Tε : ℝ → ℝ := fun ε ↦ τMap ε (rε ε) (αε ε)
  let Γε : ℝ → ℝ → PhaseSpace := fun ε ↦ periodicGlue (Tε ε) (ηMap ε (rε ε) (αε ε))
  let sε : ℝ → ℝ := fun ε ↦ S ε 0 (rε ε) (αε ε)
  let g0 : ℝ → PhaseSpace := fun ε ↦ polarCoord γ σ₁ σ₂ (rε ε) 0 (sε ε) (αε ε)
  let Γ₀ := unpertPhaseLockedOrbit γ h σ₁ σ₂
  let T₀ : ℝ := Real.pi / Real.sqrt 2
  have hT₀_pos : 0 < T₀ := by positivity
  have hT_lim : Tendsto Tε (nhds 0) (nhds T₀) := by
    have hcont0 := hτ_cont 0 (h / 2) 0 (by simpa using hε₄)
      (by simpa using hδ₄) (by simpa using hδ₄)
    have harg : Tendsto (fun ε : ℝ ↦ (ε, rε ε, αε ε)) (nhds 0) (nhds (0, h / 2, 0)) :=
      tendsto_id.prodMk_nhds (hr_lim.prodMk_nhds hα_lim)
    rw [show T₀ = τMap 0 (h / 2) 0 from hτ0.symm]
    exact hcont0.tendsto.comp harg
  have hS_dom : IsOpen ({e : ℝ | |e| < ε₄} ×ˢ ((Set.univ : Set ℝ) ×ˢ
      ({q : ℝ | |q - h / 2| < δ₄} ×ˢ {b : ℝ | |b| < δ₄}))) :=
    (isOpen_lt continuous_abs continuous_const).prod
      (isOpen_univ.prod (((isOpen_lt continuous_abs continuous_const).preimage
        (continuous_id.sub continuous_const)).prod (isOpen_lt continuous_abs continuous_const)))
  have hS_val0 : sε 0 = h / 2 := by
    have h1 := hS0 0 (h / 2) 0 (by simpa using hδ₄) (by simpa using hδ₄)
    dsimp only [sε]
    rw [hr0, hα0]
    linarith
  have hs_smooth : ContDiffAt ℝ (⊤ : ℕ∞) sε 0 := by
    have hS_at0 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2) (0, 0, h / 2, 0) :=
      hS_smooth.contDiffAt
        (hS_dom.mem_nhds ⟨by simpa using hε₄, trivial, by simpa using hδ₄, by simpa using hδ₄⟩)
    have hS_at0' : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2) (0, (0 : ℝ), rε 0, αε 0) := by
      rw [hr0, hα0]; exact hS_at0
    have harg_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun ε : ℝ ↦ (ε, (0 : ℝ), rε ε, αε ε)) 0 :=
      contDiffAt_id.prodMk (contDiffAt_const.prodMk (hr_smooth.prodMk hα_smooth))
    exact hS_at0'.comp 0 harg_sm
  have hs_lim : Tendsto sε (nhds 0) (nhds (h / 2)) := by
    have h := hs_smooth.continuousAt.tendsto
    rwa [hS_val0] at h
  have hhalf_gt : barrierScale γ < h / 2 :=
    ((hchart 0 (by simpa using hε₄)).2.2.1 (h / 2) 0 (by simpa using hδ₄)
      (by simpa using hδ₄)).1
  have hpc_open :
      IsOpen {q : ℝ × ℝ × ℝ × ℝ | barrierScale γ < q.1 ∧ barrierScale γ < q.2.2.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hg0_smooth : ContDiffAt ℝ (⊤ : ℕ∞) g0 0 := by
    have hpc_at0 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ polarCoord γ σ₁ σ₂ q.1 q.2.1 q.2.2.1 q.2.2.2)
        (h / 2, 0, h / 2, 0) :=
      (contDiffOn_polarCoord_prod hγ hσ₁ hσ₂).contDiffAt (hpc_open.mem_nhds ⟨hhalf_gt, hhalf_gt⟩)
    have hpc_at0' : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ polarCoord γ σ₁ σ₂ q.1 q.2.1 q.2.2.1 q.2.2.2)
        (rε 0, (0 : ℝ), sε 0, αε 0) := by
      rw [hr0, hS_val0, hα0]; exact hpc_at0
    have harg_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun ε : ℝ ↦ (rε ε, (0 : ℝ), sε ε, αε ε)) 0 :=
      hr_smooth.prodMk (contDiffAt_const.prodMk (hs_smooth.prodMk hα_smooth))
    exact hpc_at0'.comp 0 harg_sm
  have hg0_val0 : g0 0 = Γ₀ 0 := by
    dsimp only [g0, Γ₀, unpertPhaseLockedOrbit_def]
    rw [hr0, hS_val0, hα0, mul_zero]
  have hΓ0_ev : (fun ε ↦ Γε ε 0) =ᶠ[nhds 0] g0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with ε hε_ball
    have hε_lt : |ε| < ε₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hε_ball
    have hε4 : |ε| < ε₄ := hε_lt.trans_le hε₀_le
    obtain ⟨hr_b, hα_b, hΔ_z, _⟩ := hbranch ε hε_lt
    have hr4 : |rε ε - h / 2| < δ₄ := hr_b.trans (half_lt_self hδ₄)
    have hα4 : |αε ε| < δ₄ := hα_b.trans (half_lt_self hδ₄)
    obtain ⟨_, _, hψ_zero, htraj⟩ := hchart ε hε4
    obtain ⟨_, _, hτ_pos, _, _, _, hη0, hητ, hη_cc⟩ := htraj (rε ε) (αε ε) hr4 hα4
    have hP_fix : P ε (rε ε, αε ε) = (rε ε, αε ε) := by
      rw [hP_decomp ε (rε ε) (αε ε) hε4 hr4 hα4, hΔ_z]; simp
    have hper0 : ηMap ε (rε ε) (αε ε) (Tε ε) = ηMap ε (rε ε) (αε ε) 0 := by
      dsimp only [Tε]; rw [hητ, hP_fix, hη0]
    have hg0_eq := (periodicGlue_props hτ_pos hper0 fun t ht ↦ (hη_cc t ht).2.2.2).1
    dsimp only [Γε, g0, sε]
    rw [hg0_eq, hη0, (hψ_zero (rε ε) (αε ε) hr4 hα4).2.2]
  have hΓ0_lim : Tendsto (fun ε ↦ Γε ε 0) (nhds 0)
      (nhds (mkPhase (σ₁ * Real.sqrt (h / 4 + polarRadius γ (h / 2)))
        (σ₂ * Real.sqrt (h / 4 + polarRadius γ (h / 2))) 0 0)) := by
    have hpc_val : g0 0 =
        mkPhase (σ₁ * Real.sqrt (h / 4 + polarRadius γ (h / 2)))
          (σ₂ * Real.sqrt (h / 4 + polarRadius γ (h / 2))) 0 0 := by
      rw [hg0_val0]
      exact (unpertPhaseLockedOrbit_props hγ hh hσ₁ hσ₂).1
    rw [← hpc_val]
    exact hg0_smooth.continuousAt.tendsto.congr' hΓ0_ev.symm
  have hdom2_open : IsOpen ({r : ℝ | |r - h / 2| < δ₄} ×ˢ {α : ℝ | |α| < δ₄}) :=
    ((isOpen_lt continuous_abs continuous_const).preimage
      (continuous_id.sub continuous_const)).prod (isOpen_lt continuous_abs continuous_const)
  have hdom3_open : IsOpen ({e : ℝ | |e| < ε₄} ×ˢ
      ({r : ℝ | |r - h / 2| < δ₄} ×ˢ {α : ℝ | |α| < δ₄})) :=
    (isOpen_lt continuous_abs continuous_const).prod hdom2_open
  have hP_decomp_nhds : ∀ ε, |ε| < ε₀ →
      (P ε =ᶠ[nhds (rε ε, αε ε)] fun p : ℝ × ℝ ↦ p + ε • Δ ε p) ∧
      DifferentiableAt ℝ (Δ ε) (rε ε, αε ε) := by
    intro ε hε_lt
    have hε4 : |ε| < ε₄ := hε_lt.trans_le hε₀_le
    obtain ⟨hr_b, hα_b, _, _⟩ := hbranch ε hε_lt
    have hr4 : |rε ε - h / 2| < δ₄ := hr_b.trans (half_lt_self hδ₄)
    have hα4 : |αε ε| < δ₄ := hα_b.trans (half_lt_self hδ₄)
    refine ⟨?_, ?_⟩
    · filter_upwards [hdom2_open.mem_nhds ⟨hr4, hα4⟩] with p hp
      exact hP_decomp ε p.1 p.2 hε4 hp.1 hp.2
    · have hΔ_at : DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ) ↦ Δ q.1 q.2)
          (ε, (rε ε, αε ε)) :=
        (hΔ_smooth.differentiableOn (by simp) _ ⟨hε4, hr4, hα4⟩).differentiableAt
          (hdom3_open.mem_nhds ⟨hε4, hr4, hα4⟩)
      exact hΔ_at.comp (rε ε, αε ε) ((differentiableAt_const ε).prodMk differentiableAt_id)
  -- Core properties of the constructed objects on `0 < |ε| < ε₀`
  have hcore : ∀ ε, 0 < |ε| → |ε| < ε₀ →
      let X := symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a))
      0 < Tε ε ∧
      (∀ t, Γε ε t ∈ quadrant σ₁ σ₂) ∧
      (∀ t, ttwHamiltonian γ (ε * a) (Γε ε t) = h) ∧
      (∀ t, HasDerivAt (Γε ε) (X (Γε ε t)) t) ∧
      Function.Periodic (Γε ε) (Tε ε) ∧
      Γε ε 0 = ψε ε 0 (rε ε) (αε ε) ∧
      Γε ε 0 = g0 ε ∧
      rε ε + sε ε + ε * a * (rε ε / 2 + polarRadius γ (rε ε)) *
        (sε ε / 2 + polarRadius γ (sε ε) * Real.cos (αε ε)) = h ∧
      P ε (rε ε, αε ε) = (rε ε, αε ε) ∧
      (fderiv ℝ (P ε) (rε ε, αε ε) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).det ≠ 0 := by
    intro ε hε_pos hε_lt
    have hε4 : |ε| < ε₄ := hε_lt.trans_le hε₀_le
    obtain ⟨hr_b, hα_b, hΔ_eq, hdetΔ⟩ := hbranch ε hε_lt
    have hr4 : |rε ε - h / 2| < δ₄ := hr_b.trans (half_lt_self hδ₄)
    have hα4 : |αε ε| < δ₄ := hα_b.trans (half_lt_self hδ₄)
    obtain ⟨_, _, hψ_zero, htraj⟩ := hchart ε hε4
    obtain ⟨_, _, hT_pos, _, _, _, hη0, hηT, hη_cc⟩ := htraj (rε ε) (αε ε) hr4 hα4
    have hP_fix : P ε (rε ε, αε ε) = (rε ε, αε ε) := by
      rw [hP_decomp ε (rε ε) (αε ε) hε4 hr4 hα4, hΔ_eq]; simp
    have hper0 : ηMap ε (rε ε) (αε ε) (Tε ε) = ηMap ε (rε ε) (αε ε) 0 := by
      dsimp only [Tε]; rw [hηT, hP_fix, hη0]
    obtain ⟨hg0, hΓ_per, hΓ_mem, hΓ_deriv⟩ :=
      periodicGlue_props hT_pos hper0 fun t ht ↦ (hη_cc t ht).2.2.2
    have hΓ0_ψ : Γε ε 0 = ψε ε 0 (rε ε) (αε ε) := hg0.trans hη0
    have hψ_bar := hψ_zero (rε ε) (αε ε) hr4 hα4
    have hΓ0_g0 : Γε ε 0 = g0 ε := hΓ0_ψ.trans hψ_bar.2.2
    have hΓ_quad : ∀ t, Γε ε t ∈ quadrant σ₁ σ₂ := fun t ↦ by
      obtain ⟨s, hs, heq⟩ := hΓ_mem t
      rw [show Γε ε t = _ from heq]
      exact (hη_cc s hs).2.1
    have hΓ_H : ∀ t, ttwHamiltonian γ (ε * a) (Γε ε t) = h := fun t ↦ by
      obtain ⟨s, hs, heq⟩ := hΓ_mem t
      rw [show Γε ε t = _ from heq]
      exact (hη_cc s hs).2.2.1
    have hE_eq : rε ε + sε ε + ε * a * (rε ε / 2 + polarRadius γ (rε ε)) *
        (sε ε / 2 + polarRadius γ (sε ε) * Real.cos (αε ε)) = h := by
      have hH0 := hΓ_H 0
      rw [hΓ0_g0] at hH0
      have hpc_H := ttwHamiltonian_polarCoord (γ := γ) (ε := ε) (a := a)
        (σ₁ := σ₁) (σ₂ := σ₂) (r := rε ε) (θ := 0) (s := sε ε) (α := αε ε)
        hγ hσ₁ hσ₂ hψ_bar.1 hψ_bar.2.1
      dsimp only [g0] at hH0
      rw [hpc_H, polarHamiltonian_def] at hH0
      simpa only [Real.cos_zero, mul_one, zero_add] using hH0
    obtain ⟨hP_ev, hΔ_diff⟩ := hP_decomp_nhds ε hε_lt
    have hmult_ne : (fderiv ℝ (P ε) (rε ε, αε ε) -
        ContinuousLinearMap.id ℝ (ℝ × ℝ)).det ≠ 0 :=
      poincare_multiplier_det_ne_zero (abs_pos.mp hε_pos) hP_ev hΔ_diff hdetΔ
    exact ⟨hT_pos, hΓ_quad, hΓ_H, hΓ_deriv, hΓ_per, hΓ0_ψ, hΓ0_g0, hE_eq, hP_fix, hmult_ne⟩
  -- Linear O(ε) bounds at ε = 0 for rε, αε, sε, and Γε(0)
  obtain ⟨δ_r, C_r, hδ_r, hC_r, hr_bd⟩ :=
    exists_linear_bound_of_differentiableAt (hr_smooth.differentiableAt (by simp))
  obtain ⟨δ_α, C_α, hδ_α, hC_α, hα_bd⟩ :=
    exists_linear_bound_of_differentiableAt (hα_smooth.differentiableAt (by simp))
  obtain ⟨δ_s, C_s, hδ_s, hC_s, hs_bd⟩ :=
    exists_linear_bound_of_differentiableAt (hs_smooth.differentiableAt (by simp))
  obtain ⟨δ_g0, C_ic, hδ_g0, hC_ic, hg0_bd⟩ :=
    exists_linear_bound_of_differentiableAt (hg0_smooth.differentiableAt (by simp))
  obtain ⟨δ_ev, hδ_ev, hΓ0_ball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hΓ0_ev
  have hΓ0_ic_bd : ∀ ε, |ε| < min δ_g0 δ_ev → ‖Γε ε 0 - Γ₀ 0‖ ≤ C_ic * |ε| := by
    intro ε hε
    have heq : Γε ε 0 = g0 ε := hΓ0_ball
      (by simpa [Metric.mem_ball, Real.dist_eq] using hε.trans_le (min_le_right _ _))
    rw [heq, ← hg0_val0]
    exact hg0_bd ε (hε.trans_le (min_le_left _ _))
  -- Tube bounds and Grönwall trajectory proximity on [0, T₀ + 1]
  have hT_max_pos : 0 < T₀ + 1 := by positivity
  obtain ⟨ρ₀, L, M, M_Γ₀, hρ₀, hM, hM_Γ₀, htube_quad, hV0_lip, hpert_bd, hΓ₀_lip⟩ :=
    unpertVectorField_tube_bounds (a := a) hγ hh hσ₁ hσ₂ hT_max_pos
  let V0 : PhaseSpace → PhaseSpace := unpertVectorField γ
  have hΓ₀_V0_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (T₀ + 1), HasDerivAt Γ₀ (V0 (Γ₀ t)) t := by
    intro t ht
    dsimp only [V0]
    rw [(htube_quad t ht (Γ₀ t) (Metric.mem_closedBall_self hρ₀.le)).2]
    exact (unpertPhaseLockedOrbit_props hγ hh hσ₁ hσ₂).2.2.1 t
  let C_traj : ℝ := gronwallBound C_ic (L : ℝ) M (T₀ + 1)
  have hC_ic_le_traj : C_ic ≤ C_traj := by
    calc C_ic = gronwallBound C_ic (L : ℝ) M 0 := (gronwallBound_x0 _ _ _).symm
      _ ≤ C_traj := gronwallBound_mono hC_ic.le hM.le L.coe_nonneg hT_max_pos.le
  have hC_traj_pos : 0 < C_traj := lt_of_lt_of_le hC_ic hC_ic_le_traj
  let δ_gron : ℝ := ρ₀ / C_traj
  have hδ_gron : 0 < δ_gron := div_pos hρ₀ hC_traj_pos
  let ε_traj : ℝ := min ε₀ (min (min δ_g0 δ_ev) δ_gron)
  have hε_traj : 0 < ε_traj := lt_min hε₀ (lt_min (lt_min hδ_g0 hδ_ev) hδ_gron)
  have hΓ_traj_bd : ∀ ε, 0 < |ε| → |ε| < ε_traj →
      ∀ t ∈ Set.Icc (0 : ℝ) (T₀ + 1), ‖Γε ε t - Γ₀ t‖ ≤ C_traj * |ε| := by
    intro ε hε_pos hε_lt
    have hε_gr : |ε| < δ_gron :=
      hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsmall : C_traj * |ε| < ρ₀ := by
      calc C_traj * |ε| < C_traj * (ρ₀ / C_traj) := mul_lt_mul_of_pos_left hε_gr hC_traj_pos
        _ = ρ₀ := mul_div_cancel₀ _ hC_traj_pos.ne'
    exact exit_time_gronwall_bound hT_max_pos hρ₀ hC_ic.le hM hΓ₀_V0_deriv hV0_lip
      hpert_bd (hcore ε hε_pos (hε_lt.trans_le (min_le_left _ _))).2.2.2.1
      (hΓ0_ic_bd ε (hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) hsmall
  -- Period linear rate O(ε)
  obtain ⟨ε_p, C_per, hε_p, hε_p_le, hC_per, hT_rate⟩ :=
    period_linear_rate_of_traj_bound hγ hh hσ₁ hσ₂ hε_traj hC_traj_pos hT_lim
      (fun ε hε_pos hε_lt ↦ (hcore ε hε_pos (hε_lt.trans_le (min_le_left _ _))).1)
      (fun ε hε_pos hε_lt ↦ (hcore ε hε_pos (hε_lt.trans_le (min_le_left _ _))).2.2.2.2.1)
      hΓ_traj_bd
  -- Final ε₀ and unified rate constant C
  let ε_final : ℝ := min ε_p (min (min δ_r δ_α) (min δ_s (1 / C_per)))
  have hε_final : 0 < ε_final :=
    lt_min hε_p (lt_min (lt_min hδ_r hδ_α) (lt_min hδ_s (one_div_pos.mpr hC_per)))
  let C_final : ℝ :=
    max (max C_r C_α) (max (max C_s C_ic) (max C_per (C_traj + M_Γ₀ * C_per)))
  have hC_final : 0 < C_final := by positivity
  -- Second-order multiplier determinant limit on nhdsWithin 0 {0}ᶜ
  have hev_det :
      (fun ε ↦ (fderiv ℝ (P ε) (rε ε, αε ε) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).det / ε ^ 2)
        =ᶠ[nhdsWithin (0 : ℝ) {0}ᶜ]
      (fun ε ↦ (fderiv ℝ (Δ ε) (rε ε, αε ε)).det) := by
    have hmem : Metric.ball (0 : ℝ) ε₀ ∩ ({0}ᶜ : Set ℝ) ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
      Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε₀)) self_mem_nhdsWithin
    filter_upwards [hmem] with ε ⟨hε_ball, hε_ne⟩
    have hε_lt : |ε| < ε₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hε_ball
    obtain ⟨hP_ev, hΔ_diff⟩ := hP_decomp_nhds ε hε_lt
    rw [poincare_multiplier_det_eq hP_ev hΔ_diff, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε_ne)]
  refine ⟨ε_final, C_final, rε, αε, Tε, Γε, S, ψε, P, hε_final, hC_final, ?_,
    hr_lim, hα_lim, hT_lim, hΓ0_lim,
    (hdet_lim.mono_left nhdsWithin_le_nhds).congr' hev_det.symm⟩
  intro ε hε_pos hε_lt
  have hε_p' : |ε| < ε_p := hε_lt.trans_le (min_le_left _ _)
  have hε_traj' : |ε| < ε_traj := hε_p'.trans_le hε_p_le
  have hε_0' : |ε| < ε₀ := hε_traj'.trans_le (min_le_left _ _)
  have hε_4' : |ε| < ε₄ := hε_0'.trans_le hε₀_le
  have hε_r' : |ε| < δ_r :=
    hε_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hε_α' : |ε| < δ_α :=
    hε_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hε_s' : |ε| < δ_s :=
    hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_T1' : |ε| < 1 / C_per :=
    hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε_ic' : |ε| < min δ_g0 δ_ev :=
    hε_traj'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hT_pos', hΓ_quad, hΓ_H, hΓ_deriv, hΓ_per', hΓ0_ψ, hΓ0_g0, hE_eq, hP_fix, hmult_ne⟩ :=
    hcore ε hε_pos hε_0'
  have hmul_C : ∀ {x c : ℝ}, x ≤ c * |ε| → c ≤ C_final → x ≤ C_final * |ε| :=
    fun hxc hc ↦ hxc.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg ε))
  have hr_le_C : |rε ε - h / 2| ≤ C_final * |ε| :=
    hmul_C (by simpa [Real.norm_eq_abs, hr0] using hr_bd ε hε_r')
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hα_le_C : |αε ε| ≤ C_final * |ε| :=
    hmul_C (by simpa [Real.norm_eq_abs, hα0] using hα_bd ε hε_α')
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hs_le_C : |sε ε - h / 2| ≤ C_final * |ε| :=
    hmul_C (by simpa [Real.norm_eq_abs, hS_val0] using hs_bd ε hε_s')
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hΓ0_le_C : ‖Γε ε 0 - Γ₀ 0‖ ≤ C_final * |ε| :=
    hmul_C (hΓ0_ic_bd ε hε_ic')
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hT_le_C : |Tε ε - Real.pi / Real.sqrt 2| ≤ C_final * |ε| :=
    hmul_C (hT_rate ε hε_pos hε_p')
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC_rescaled_le : C_traj + M_Γ₀ * C_per ≤ C_final :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC_traj_le : C_traj ≤ C_final :=
    (by nlinarith [hM_Γ₀.le, hC_per.le] : C_traj ≤ C_traj + M_Γ₀ * C_per).trans hC_rescaled_le
  have hΓ_Icc_C : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / Real.sqrt 2),
      ‖Γε ε t - Γ₀ t‖ ≤ C_final * |ε| := fun t ht ↦
    hmul_C (hΓ_traj_bd ε hε_pos hε_traj' t ⟨ht.1, by dsimp [T₀]; linarith [ht.2]⟩) hC_traj_le
  have hTε_le : Tε ε ≤ T₀ + 1 := by
    have hT_dist1 : |Tε ε - T₀| ≤ 1 := (hT_rate ε hε_pos hε_p').trans (by
      calc C_per * |ε| ≤ C_per * (1 / C_per) :=
            mul_le_mul_of_nonneg_left hε_T1'.le hC_per.le
        _ = 1 := mul_div_cancel₀ _ hC_per.ne')
    linarith [(abs_le.mp hT_dist1).2]
  have hΓ_all_C : ∀ t : ℝ,
      ‖Γε ε (t * (Tε ε / (Real.pi / Real.sqrt 2))) - Γ₀ t‖ ≤ C_final * |ε| := fun t ↦
    hmul_C (rescaled_periodic_bound hT₀_pos hT_pos' hTε_le (hT_rate ε hε_pos hε_p') hΓ_per'
      (unpertPhaseLockedOrbit_props hγ hh hσ₁ hσ₂).2.1 (hΓ_traj_bd ε hε_pos hε_traj')
      hΓ₀_lip hM_Γ₀.le t) hC_rescaled_le
  obtain ⟨hr_b, hα_b, _, _⟩ := hbranch ε hε_0'
  have hr4 : |rε ε - h / 2| < δ₄ := hr_b.trans (half_lt_self hδ₄)
  have hα4 : |αε ε| < δ₄ := hα_b.trans (half_lt_self hδ₄)
  obtain ⟨hψ_diff, hψ_quad_H, hψ_zero, htraj⟩ := hchart ε hε_4'
  let Uθ : Set ℝ := Set.Ioo (-Real.pi) (3 * Real.pi)
  let Ur : Set ℝ := {r : ℝ | |r - h / 2| < δ₄}
  let Uα : Set ℝ := {α : ℝ | |α| < δ₄}
  have hUθ : IsOpen Uθ := isOpen_Ioo
  have hUr : IsOpen Ur :=
    (isOpen_lt continuous_abs continuous_const).preimage (continuous_id.sub continuous_const)
  have hUα : IsOpen Uα := isOpen_lt continuous_abs continuous_const
  have h0θ : (0 : ℝ) ∈ Uθ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨hθ_tan, hψ_indep, _⟩ := htraj (rε ε) (αε ε) hr4 hα4
  have hθ_tan' : ∃ cθ : ℝ, 0 < cθ ∧
      fderiv ℝ (fun θ ↦ ψε ε θ (rε ε) (αε ε)) 0 (1 : ℝ) =
        cθ • symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a)) (Γε ε 0) := by
    rw [hΓ0_ψ]; exact hθ_tan
  have hτ_at : ContinuousAt (fun p : ℝ × ℝ ↦ τMap ε p.1 p.2) (rε ε, αε ε) :=
    (hτ_cont ε (rε ε) (αε ε) hε_4' hr4 hα4).comp
      (continuousAt_const.prodMk (continuousAt_fst.prodMk continuousAt_snd))
  have hτ_mem : {p : ℝ × ℝ | τMap ε p.1 p.2 < Tε ε + 1} ∈ nhds (rε ε, αε ε) :=
    hτ_at.preimage_mem_nhds (isOpen_Iio.mem_nhds (lt_add_one (Tε ε)))
  obtain ⟨V_τ, hVτ_sub, hVτ_open, hp₀_Vτ⟩ := mem_nhds_iff.mp hτ_mem
  let W₀ : Set (ℝ × ℝ) := (Ur ×ˢ Uα) ∩ V_τ
  have hW₀_open : IsOpen W₀ := (hUr.prod hUα).inter hVτ_open
  have hp₀_W₀ : (rε ε, αε ε) ∈ W₀ := ⟨⟨hr4, hα4⟩, hp₀_Vτ⟩
  have hP_diff : DifferentiableOn ℝ (P ε) W₀ := fun p hp ↦
    ((hP_smooth.differentiableOn (by simp) _ ⟨hε_4', hp.1.1, hp.1.2⟩).differentiableAt
      (hdom3_open.mem_nhds ⟨hε_4', hp.1.1, hp.1.2⟩)).comp p
      ((differentiableAt_const ε).prodMk differentiableAt_id) |>.differentiableWithinAt
  refine ⟨hT_pos', hΓ_quad, hΓ_H, hΓ_deriv, hΓ_per', hΓ0_ψ, hΓ0_g0, hE_eq, hP_fix, hmult_ne,
    hr_le_C, hα_le_C, hs_le_C, hΓ0_le_C, hT_le_C, hΓ_Icc_C, hΓ_all_C,
    Uθ, Ur, Uα, hUθ, hUr, hUα, h0θ, hr4, hα4, hψ_diff,
    (fun θ hθ r hr α hα ↦ hψ_quad_H θ hθ r α hr hα),
    (fun r hr α hα ↦ hψ_zero r α hr hα),
    hθ_tan', hψ_indep, W₀, hW₀_open, hp₀_W₀, Set.inter_subset_left, hP_diff, ?_⟩
  intro p hp
  obtain ⟨_, _, hτp_pos, hθp0, hθpτ, hθp_oo, hηp0, hηpτ, hηp_cc⟩ := htraj p.1 p.2 hp.1.1 hp.1.2
  exact ⟨τMap ε p.1 p.2, θOfTime ε p.1 p.2, ηMap ε p.1 p.2,
    hτp_pos, (hVτ_sub hp.2).le, hθp0, hθpτ, hθp_oo, hηp0, hηpτ,
    fun t ht ↦ ⟨(hηp_cc t ht).1, (hηp_cc t ht).2.1, (hηp_cc t ht).2.2.2⟩⟩

/-- **Persistence of the phase-locked periodic orbit $\Gamma_\varepsilon(h)$ with non-unit
characteristic multiplier** (`arXiv:2606.22322v2`, Section 4):
downstream persistence and polar return-map interface projected from
`exists_phaseLocked_periodicOrbit_with_rates`. -/
theorem exists_phaseLocked_periodicOrbit {γ a h σ₁ σ₂ : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hh : 4 * Real.sqrt γ < h) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) :
    ∃ (ε₀ : ℝ) (rε αε Tε : ℝ → ℝ) (Γε : ℝ → ℝ → PhaseSpace)
      (Sε : ℝ → ℝ → ℝ → ℝ → ℝ) (ψε : ℝ → ℝ → ℝ → ℝ → PhaseSpace)
      (Pε : ℝ → ℝ × ℝ → ℝ × ℝ),
      0 < ε₀ ∧
      (∀ ε, 0 < |ε| → |ε| < ε₀ →
        let X := symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a))
        0 < Tε ε ∧
        (∀ t, Γε ε t ∈ quadrant σ₁ σ₂) ∧
        (∀ t, ttwHamiltonian γ (ε * a) (Γε ε t) = h) ∧
        (∀ t, HasDerivAt (Γε ε) (X (Γε ε t)) t) ∧
        Function.Periodic (Γε ε) (Tε ε) ∧
        Γε ε 0 = ψε ε 0 (rε ε) (αε ε) ∧
        Pε ε (rε ε, αε ε) = (rε ε, αε ε) ∧
        (fderiv ℝ (Pε ε) (rε ε, αε ε) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).det ≠ 0 ∧
        (∃ (Uθ Ur Uα : Set ℝ), IsOpen Uθ ∧ IsOpen Ur ∧ IsOpen Uα ∧
          (0 : ℝ) ∈ Uθ ∧ rε ε ∈ Ur ∧ αε ε ∈ Uα ∧
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun q : ℝ × ℝ × ℝ ↦ ψε ε q.1 q.2.1 q.2.2) (Uθ ×ˢ (Ur ×ˢ Uα)) ∧
          (∀ θ ∈ Uθ, ∀ r ∈ Ur, ∀ α ∈ Uα,
            ψε ε θ r α ∈ quadrant σ₁ σ₂ ∧
            ttwHamiltonian γ (ε * a) (ψε ε θ r α) = h) ∧
          (∀ r ∈ Ur, ∀ α ∈ Uα,
            barrierScale γ < r ∧ barrierScale γ < Sε ε 0 r α ∧
            ψε ε 0 r α = polarCoord γ σ₁ σ₂ r 0 (Sε ε 0 r α) α) ∧
          (∃ cθ : ℝ, 0 < cθ ∧
            fderiv ℝ (fun θ ↦ ψε ε θ (rε ε) (αε ε)) 0 (1 : ℝ) = cθ • X (Γε ε 0)) ∧
          LinearIndependent ℝ
            ![fderiv ℝ (fun θ ↦ ψε ε θ (rε ε) (αε ε)) 0 (1 : ℝ),
              fderiv ℝ (fun r ↦ ψε ε 0 r (αε ε)) (rε ε) (1 : ℝ),
              fderiv ℝ (fun α ↦ ψε ε 0 (rε ε) α) (αε ε) (1 : ℝ)] ∧
          (∃ W₀ : Set (ℝ × ℝ), IsOpen W₀ ∧ (rε ε, αε ε) ∈ W₀ ∧
            W₀ ⊆ Ur ×ˢ Uα ∧
            DifferentiableOn ℝ (Pε ε) W₀ ∧
            ∀ p ∈ W₀, ∃ (τ : ℝ) (θ_p : ℝ → ℝ) (η : ℝ → PhaseSpace),
              0 < τ ∧ τ ≤ Tε ε + 1 ∧
              θ_p 0 = 0 ∧ θ_p τ = 2 * Real.pi ∧
              (∀ t ∈ Set.Ioo (0 : ℝ) τ, θ_p t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) ∧
              η 0 = ψε ε 0 p.1 p.2 ∧
              η τ = ψε ε 0 (Pε ε p).1 (Pε ε p).2 ∧
              (∀ t ∈ Set.Icc (0 : ℝ) τ,
                η t = ψε ε (θ_p t) p.1 p.2 ∧
                η t ∈ quadrant σ₁ σ₂ ∧
                HasDerivAt η (X (η t)) t)))) ∧
      Tendsto rε (nhds 0) (nhds (h / 2)) ∧
      Tendsto αε (nhds 0) (nhds 0) ∧
      Tendsto Tε (nhds 0) (nhds (Real.pi / Real.sqrt 2)) ∧
      Tendsto (fun ε ↦ Γε ε 0) (nhds 0)
        (nhds (mkPhase (σ₁ * Real.sqrt (h / 4 + polarRadius γ (h / 2)))
          (σ₂ * Real.sqrt (h / 4 + polarRadius γ (h / 2))) 0 0)) := by
  obtain ⟨ε₀, _, rε, αε, Tε, Γε, Sε, ψε, Pε, hε₀, _, horb,
    hr_lim, hα_lim, hT_lim, hΓ_lim, _⟩ :=
    exists_phaseLocked_periodicOrbit_with_rates hγ ha hh hσ₁ hσ₂
  refine ⟨ε₀, rε, αε, Tε, Γε, Sε, ψε, Pε, hε₀, fun ε hε_pos hε_lt ↦ ?_,
    hr_lim, hα_lim, hT_lim, hΓ_lim⟩
  obtain ⟨hT, hquad, hH, hderiv, hper, hΓ0, _, _, hP_fix, hmult,
    _, _, _, _, _, _, _, hchart⟩ := horb ε hε_pos hε_lt
  exact ⟨hT, hquad, hH, hderiv, hper, hΓ0, hP_fix, hmult, hchart⟩

/-- Quantitative $O(\varepsilon)$ rates, exact energy constraint at $\theta = 0$, uniform
$O(\varepsilon)$ orbital proximity to $\Gamma_0(t)$ (both on $[0, \pi/\sqrt{2}]$ and globally
under time rescaling $t \mapsto t\,T_\varepsilon / (\pi/\sqrt{2})$), and second-order multiplier
determinant limit
$$\lim_{\varepsilon \to 0} \frac{\det(DP_\varepsilon(r_\varepsilon, \alpha_\varepsilon) - I)}
  {\varepsilon^2} = \frac{\pi^2 a^2}{32}(3h^2 - 16\gamma)$$
for the persistent phase-locked periodic orbit family $\Gamma_\varepsilon(h)$
(`arXiv:2606.22322v2`, Section 4,
  Eqs. `\eqref{eq:avg-s-eps-energy}`–`\eqref{eq:avg-multiplier-det}`). -/
theorem phaseLocked_periodicOrbit_rates {γ a h σ₁ σ₂ : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hh : 4 * Real.sqrt γ < h) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) :
    ∃ (ε₀ C : ℝ) (rε αε sε Tε : ℝ → ℝ) (Γε : ℝ → ℝ → PhaseSpace)
      (Pε : ℝ → ℝ × ℝ → ℝ × ℝ),
      0 < ε₀ ∧ 0 < C ∧
      (∀ ε, 0 < |ε| → |ε| < ε₀ →
        let X := symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a))
        0 < Tε ε ∧
        (∀ t, Γε ε t ∈ quadrant σ₁ σ₂) ∧
        (∀ t, ttwHamiltonian γ (ε * a) (Γε ε t) = h) ∧
        (∀ t, HasDerivAt (Γε ε) (X (Γε ε t)) t) ∧
        Function.Periodic (Γε ε) (Tε ε) ∧
        Γε ε 0 = polarCoord γ σ₁ σ₂ (rε ε) 0 (sε ε) (αε ε) ∧
        rε ε + sε ε +
          ε * a * (rε ε / 2 + polarRadius γ (rε ε)) *
            (sε ε / 2 + polarRadius γ (sε ε) * Real.cos (αε ε)) = h ∧
        Pε ε (rε ε, αε ε) = (rε ε, αε ε) ∧
        (fderiv ℝ (Pε ε) (rε ε, αε ε) - ContinuousLinearMap.id ℝ (ℝ × ℝ)).det ≠ 0 ∧
        |rε ε - h / 2| ≤ C * |ε| ∧
        |αε ε| ≤ C * |ε| ∧
        |sε ε - h / 2| ≤ C * |ε| ∧
        ‖Γε ε 0 - unpertPhaseLockedOrbit γ h σ₁ σ₂ 0‖ ≤ C * |ε| ∧
        |Tε ε - Real.pi / Real.sqrt 2| ≤ C * |ε| ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / Real.sqrt 2),
          ‖Γε ε t - unpertPhaseLockedOrbit γ h σ₁ σ₂ t‖ ≤ C * |ε|) ∧
        (∀ t : ℝ,
          ‖Γε ε (t * (Tε ε / (Real.pi / Real.sqrt 2))) -
            unpertPhaseLockedOrbit γ h σ₁ σ₂ t‖ ≤ C * |ε|)) ∧
      Tendsto rε (nhds 0) (nhds (h / 2)) ∧
      Tendsto αε (nhds 0) (nhds 0) ∧
      Tendsto Tε (nhds 0) (nhds (Real.pi / Real.sqrt 2)) ∧
      Tendsto (fun ε ↦ Γε ε 0) (nhds 0)
        (nhds (mkPhase (σ₁ * Real.sqrt (h / 4 + polarRadius γ (h / 2)))
          (σ₂ * Real.sqrt (h / 4 + polarRadius γ (h / 2))) 0 0)) ∧
      Tendsto (fun ε ↦ (fderiv ℝ (Pε ε) (rε ε, αε ε) -
        ContinuousLinearMap.id ℝ (ℝ × ℝ)).det / ε ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds (Real.pi ^ 2 * a ^ 2 / 32 * (3 * h ^ 2 - 16 * γ))) := by
  obtain ⟨ε₀, C, rε, αε, Tε, Γε, Sε, _, Pε, hε₀, hC, horb,
    hr_lim, hα_lim, hT_lim, hΓ_lim, hdet_lim⟩ :=
    exists_phaseLocked_periodicOrbit_with_rates hγ ha hh hσ₁ hσ₂
  refine ⟨ε₀, C, rε, αε, (fun ε ↦ Sε ε 0 (rε ε) (αε ε)), Tε, Γε, Pε, hε₀, hC,
    fun ε hε_pos hε_lt ↦ ?_, hr_lim, hα_lim, hT_lim, hΓ_lim, hdet_lim⟩
  obtain ⟨hT, hquad, hH, hderiv, hper, _, hΓ0_pc, hE, hP_fix, hmult,
    hr_bd, hα_bd, hs_bd, hΓ0_bd, hT_bd, hΓ_Icc, hΓ_all, _⟩ := horb ε hε_pos hε_lt
  exact ⟨hT, hquad, hH, hderiv, hper, hΓ0_pc, hE, hP_fix, hmult,
    hr_bd, hα_bd, hs_bd, hΓ0_bd, hT_bd, hΓ_Icc, hΓ_all⟩

end Papers.arxiv_2606_22322
