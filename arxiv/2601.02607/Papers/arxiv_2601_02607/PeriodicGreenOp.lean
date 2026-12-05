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

public import Papers.arxiv_2601_02607.PeriodicOrbit
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Diagonalized Hurwitz Green's Operator and Uniform State Bounds

Diagonalized Green's integral operator, integration-by-parts $O(1/\omega)$ estimates, state and
Lipschitz bounds, and $C^r$ regularity helpers for the $\Pi$-periodic split-filter closed-loop
orbit (`Papers.arxiv_2601_02607.PeriodicContraction` and
`Papers.arxiv_2601_02607.PeriodicAveraging`).

## Main declarations

- `Papers.arxiv_2601_02607.PeriodicOrbitConstants`,
  `Papers.arxiv_2601_02607.mkPeriodicOrbitConstants`: explicit $\omega$-independent constants
  $(\bar{\omega}_{\mathrm{orb}}, M_{\mathrm{orb}})$ ensuring self-mapping and `1/2`-contraction.
- `Papers.arxiv_2601_02607.greenIbpTerm`, `Papers.arxiv_2601_02607.hasDerivAt_greenIbpTerm`:
  single-exponent Green's convolution functional after integration by parts and its ODE identity.
- `Papers.arxiv_2601_02607.stateBound_le`, `Papers.arxiv_2601_02607.stateLip_le`:
  uniform state and Lipschitz bounds for $(\zeta, L, \vartheta, \dot{\vartheta}, \dot{L})$.
- `Papers.arxiv_2601_02607.greenComponent`, `Papers.arxiv_2601_02607.greenOrbitOp`:
  diagonalized Hurwitz Green's contraction operator on `(ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)` with periodicity,
  $O(1/\omega)$ norm, and `1/2`-Lipschitz estimates.
- `Papers.arxiv_2601_02607.periodicWaveZeta_contDiff`,
  `Papers.arxiv_2601_02607.periodicWaveZeta_integral_zero`,
  `Papers.arxiv_2601_02607.periodic_antideriv_of_integral_zero`:
  $C^r$ regularity and zero-mean period-integral preservation for the traveling-wave series.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 4 (`\label{teor}`, repaired `\eqref{vasco}`, `\eqref{eq:output8}`).
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped Interval NNReal

noncomputable section

/-! ### Section 1: Single-Exponent Green's Integral and Parametric Calculus -/

/-- Explicit $\omega$-independent constants for the periodic-orbit contraction and
$O(1/\omega)$ estimates. -/
structure PeriodicOrbitConstants (D a c c₀ K yStar thetaStar H : ℝ) where
  /-- Uniform bound on $|\zeta|$, $|\vartheta|$, $|L|$, $|\dot{\vartheta}|$, $|\dot{L}|$ for
  $(Z, \xi)$ in the closed unit ball. -/
  B_state : ℝ
  /-- Lipschitz constant for `(ϑ, L, dϑ, dL)` in terms of `max ‖ΔZ‖ ‖Δξ‖`. -/
  K_state : ℝ
  /-- Frequency threshold $\bar{\omega}_{\mathrm{orb}} > 0$ ensuring self-mapping and
  `1/2`-contraction. -/
  ωBar_orb : ℝ
  /-- Orbit amplitude constant $C_{\mathrm{orb}} > 0$ with
  `max ‖Z^Π‖ ‖ξ^Π‖ ≤ C_orb / ω`. -/
  C_orb : ℝ
  /-- Final $L^2$ periodic-orbit and boundary-offset constant $M_{\mathrm{orb}} > 0$. -/
  M_orb : ℝ
  hB_pos : 1 ≤ B_state
  hK_pos : 0 < K_state
  hω_pos : 0 < ωBar_orb
  hC_pos : 0 < C_orb
  hM_pos : 0 < M_orb

private lemma integrableOn_exp_neg_mul_Ici {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-r * τ)) (Ici (0 : ℝ)) :=
  (integrableOn_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) 0).congr_set_ae Ioi_ae_eq_Ici.symm

private lemma integral_exp_neg_mul_Ici {r : ℝ} (hr : 0 < r) :
    (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ)) = 1 / r := by
  rw [integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) 0, mul_zero, Real.exp_zero]
  field_simp [hr.ne']

/-- Green's convolution functional after one integration by parts against `oscAntideriv`. -/
def greenIbpTerm (ω r : ℝ) (A dA : Fin 4 → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin 4, (A j t * oscAntideriv ω j t -
    ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) *
      (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ))

theorem greenIbpTerm_def (ω r : ℝ) (A dA : Fin 4 → ℝ → ℝ) :
    greenIbpTerm ω r A dA = fun t ↦ ∑ j : Fin 4, (A j t * oscAntideriv ω j t -
      ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) *
        (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ)) := by rfl

@[simp, grind =] theorem greenIbpTerm_apply (ω r : ℝ) (A dA : Fin 4 → ℝ → ℝ) (t : ℝ) :
    greenIbpTerm ω r A dA t = ∑ j : Fin 4, (A j t * oscAntideriv ω j t -
      ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) *
        (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ)) := by rfl

private lemma greenIbp_integrand_norm_le {ω r MA MdA : ℝ} (hω : 0 < ω) (hr : 0 < r)
    {A dA : Fin 4 → ℝ → ℝ} (hABdd : ∀ j t, |A j t| ≤ MA) (hdABdd : ∀ j t, |dA j t| ≤ MdA)
    (j : Fin 4) (t τ : ℝ) :
    ‖Real.exp (-r * τ) * (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ)‖ ≤
      ((r * MA + MdA) / ω) * Real.exp (-r * τ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hlin : |r * A j (t - τ) + dA j (t - τ)| ≤ r * MA + MdA := (abs_add_le _ _).trans
    (add_le_add (by rw [abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left (hABdd j _) hr.le)
      (hdABdd j _))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le)
    (abs_oscAntideriv_le hω j _) (abs_nonneg _)
    (mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans hlin))).trans_eq (by ring)

private lemma greenIbp_integrand_integrableOn {ω r MA MdA : ℝ} (hω : 0 < ω) (hr : 0 < r)
    {A dA : Fin 4 → ℝ → ℝ} (hACont : ∀ j, Continuous (A j)) (hdACont : ∀ j, Continuous (dA j))
    (hABdd : ∀ j t, |A j t| ≤ MA) (hdABdd : ∀ j t, |dA j t| ≤ MdA) (j : Fin 4) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-r * τ) *
      (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ)) (Ici (0 : ℝ)) := by
  have _ : Continuous (oscAntideriv ω j) := (contDiff_oscAntideriv (n := 0) ω j).continuous
  have _ := hACont j; have _ := hdACont j
  exact ((integrableOn_exp_neg_mul_Ici hr).const_mul ((r * MA + MdA) / ω)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)).restrict
    (Eventually.of_forall (greenIbp_integrand_norm_le hω hr hABdd hdABdd j t))

theorem greenIbpTerm_bound {ω r MA MdA : ℝ} (hω : 0 < ω) (hr : 0 < r)
    (hMA : 0 ≤ MA) (_hMdA : 0 ≤ MdA) {A dA : Fin 4 → ℝ → ℝ}
    (hACont : ∀ j, Continuous (A j)) (hdACont : ∀ j, Continuous (dA j))
    (hABdd : ∀ j t, |A j t| ≤ MA) (hdABdd : ∀ j t, |dA j t| ≤ MdA) (t : ℝ) :
    |greenIbpTerm ω r A dA t| ≤ 4 * (2 * MA + MdA / r) / ω := by
  have hjLe (j : Fin 4) :
      |A j t * oscAntideriv ω j t - ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) *
          (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ)| ≤
        (2 * MA + MdA / r) / ω := by
    have h1 : |A j t * oscAntideriv ω j t| ≤ MA / ω := by
      rw [abs_mul]; exact (mul_le_mul (hABdd j t) (abs_oscAntideriv_le hω j t)
        (abs_nonneg _) hMA).trans_eq (by ring)
    have hnorm := (norm_integral_le_integral_norm _).trans (integral_mono
      (greenIbp_integrand_integrableOn hω hr hACont hdACont hABdd hdABdd j t).norm
      ((integrableOn_exp_neg_mul_Ici hr).const_mul _)
      (greenIbp_integrand_norm_le hω hr hABdd hdABdd j t))
    rw [Real.norm_eq_abs, integral_const_mul, integral_exp_neg_mul_Ici hr] at hnorm
    have h2 : |∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) *
        (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ)| ≤ (MA + MdA / r) / ω :=
      hnorm.trans_eq (by field_simp [hr.ne', hω.ne'])
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hjLe j).trans_eq
    (by simp; ring))

theorem greenIbpTerm_sub {ω r M : ℝ} (hω : 0 < ω) (hr : 0 < r)
    {A₁ dA₁ A₂ dA₂ : Fin 4 → ℝ → ℝ}
    (hA₁ : ∀ j, Continuous (A₁ j)) (hdA₁ : ∀ j, Continuous (dA₁ j))
    (hA₂ : ∀ j, Continuous (A₂ j)) (hdA₂ : ∀ j, Continuous (dA₂ j))
    (hABdd₁ : ∀ j t, |A₁ j t| ≤ M) (hdABdd₁ : ∀ j t, |dA₁ j t| ≤ M)
    (hABdd₂ : ∀ j t, |A₂ j t| ≤ M) (hdABdd₂ : ∀ j t, |dA₂ j t| ≤ M) (t : ℝ) :
    greenIbpTerm ω r A₁ dA₁ t - greenIbpTerm ω r A₂ dA₂ t =
      greenIbpTerm ω r (fun j s ↦ A₁ j s - A₂ j s) (fun j s ↦ dA₁ j s - dA₂ j s) t := by
  simp only [greenIbpTerm_apply]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun τ : ℝ ↦ Real.exp (-r * τ) *
        (r * (A₁ j (t - τ) - A₂ j (t - τ)) + (dA₁ j (t - τ) - dA₂ j (t - τ))) *
        oscAntideriv ω j (t - τ)) =
      fun τ ↦ Real.exp (-r * τ) * (r * A₁ j (t - τ) + dA₁ j (t - τ)) * oscAntideriv ω j (t - τ) -
        Real.exp (-r * τ) * (r * A₂ j (t - τ) + dA₂ j (t - τ)) * oscAntideriv ω j (t - τ) from
      funext fun τ ↦ by ring,
    integral_sub (greenIbp_integrand_integrableOn hω hr hA₁ hdA₁ hABdd₁ hdABdd₁ j t)
      (greenIbp_integrand_integrableOn hω hr hA₂ hdA₂ hABdd₂ hdABdd₂ j t)]; ring

theorem continuous_greenIbpTerm {ω r M : ℝ} (hω : 0 < ω) (hr : 0 < r)
    {A dA : Fin 4 → ℝ → ℝ} (hACont : ∀ j, Continuous (A j)) (hdACont : ∀ j, Continuous (dA j))
    (hABdd : ∀ j t, |A j t| ≤ M) (hdABdd : ∀ j t, |dA j t| ≤ M) :
    Continuous (greenIbpTerm ω r A dA) := by
  have hOscCont (j : Fin 4) : Continuous (oscAntideriv ω j) :=
    (contDiff_oscAntideriv (n := 0) ω j).continuous
  have hTerm (j : Fin 4) : Continuous fun t ↦ A j t * oscAntideriv ω j t -
      ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) *
        (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ) := by
    have _ := hACont j; have _ := hdACont j; have _ := hOscCont j
    exact ((hACont j).mul (hOscCont j)).sub (continuous_of_dominated
      (μ := volume.restrict (Ici (0 : ℝ)))
      (bound := fun τ : ℝ ↦ ((r * M + M) / ω) * Real.exp (-r * τ))
      (fun t ↦ (Continuous.aestronglyMeasurable (by fun_prop)).restrict)
      (fun t ↦ Eventually.of_forall (greenIbp_integrand_norm_le hω hr hABdd hdABdd j t))
      ((integrableOn_exp_neg_mul_Ici hr).const_mul _)
      (Eventually.of_forall fun τ ↦ by fun_prop))
  rw [greenIbpTerm_def]
  simp only [Fin.sum_univ_four]; exact (((hTerm 0).add (hTerm 1)).add (hTerm 2)).add (hTerm 3)

theorem periodic_greenIbpTerm {ω r T : ℝ} {A dA : Fin 4 → ℝ → ℝ}
    (hA : ∀ j, Function.Periodic (A j) T) (hdA : ∀ j, Function.Periodic (dA j) T)
    (hOsc : ∀ j, Function.Periodic (oscAntideriv ω j) T) :
    Function.Periodic (greenIbpTerm ω r A dA) T := fun t ↦
  Finset.sum_congr rfl fun j _ ↦ by
    simp only [(hA j) t, (hOsc j) t]; congr 1
    exact setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ by
      rw [show t + T - τ = (t - τ) + T by ring, (hA j) _, (hdA j) _, (hOsc j) _]

private lemma setIntegral_Ioi_comp_sub_left {φ : ℝ → ℝ} (hφCont : Continuous φ) (t : ℝ)
    (hφ : IntegrableOn φ (Iic t)) :
    (∫ τ in Ioi (0 : ℝ), φ (t - τ)) = ∫ s in Iic t, φ s := by
  have hSubBot : Tendsto (fun R : ℝ ↦ t - R) atTop atBot :=
    Filter.tendsto_atBot.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨t - B, fun R hR ↦ by linarith⟩
  have hEq : (fun R : ℝ ↦ ∫ τ in (0 : ℝ)..R, φ (t - τ)) = fun R : ℝ ↦ ∫ s in (t - R)..t, φ s :=
    funext fun R ↦ by
      simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left φ t (a := 0) (b := R)
  have hIoiInt : IntegrableOn (fun τ : ℝ ↦ φ (t - τ)) (Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun R : ℝ ↦ R)
      (∫ s in Iic t, ‖φ s‖) 0 (fun R ↦ (hφCont.comp (by fun_prop)).integrableOn_Ioc)
      tendsto_id (Eventually.of_forall fun R ↦ ?_)
    rw [show (∫ τ in (0 : ℝ)..R, ‖φ (t - τ)‖) = ∫ s in (t - R)..t, ‖φ s‖ by
      simpa only [sub_zero] using
        intervalIntegral.integral_comp_sub_left (fun s ↦ ‖φ s‖) t (a := 0) (b := R)]
    rcases le_or_gt 0 R with hR | hR
    · rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hφ.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        Ioc_subset_Iic_self.eventuallySubset
    · rw [intervalIntegral.integral_of_ge (by linarith)]
      exact (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)).trans
        (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ norm_nonneg _)
  have hLim1 : Tendsto (fun R : ℝ ↦ ∫ τ in (0 : ℝ)..R, φ (t - τ)) atTop
      (𝓝 (∫ τ in Ioi (0 : ℝ), φ (t - τ))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hIoiInt tendsto_id
  rw [hEq] at hLim1
  exact tendsto_nhds_unique hLim1 (intervalIntegral_tendsto_integral_Iic t hφ hSubBot)

/-- Core ODE verification for the Green's convolution integral when $A_j$ is $C^1$ with
derivative `dA j`: $\frac{d}{dt} \text{greenIbpTerm}(\omega, r, A, dA)(t) + r \cdot
\text{greenIbpTerm}(\omega, r, A, dA)(t) = \sum_{j=0}^3 A_j(t) e_j(t)$. -/
theorem hasDerivAt_greenIbpTerm {ω r M : ℝ} (hω : 0 < ω) (hr : 0 < r) (hM : 0 ≤ M)
    {A dA : Fin 4 → ℝ → ℝ} (hADeriv : ∀ j t, HasDerivAt (A j) (dA j t) t)
    (hdACont : ∀ j, Continuous (dA j))
    (hABdd : ∀ j t, |A j t| ≤ M) (hdABdd : ∀ j t, |dA j t| ≤ M) (t₀ : ℝ) :
    HasDerivAt (greenIbpTerm ω r A dA)
      (-r * greenIbpTerm ω r A dA t₀ + ∑ j : Fin 4, A j t₀ * oscHarmonic ω j t₀) t₀ := by
  have hACont (j : Fin 4) : Continuous (A j) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hADeriv j s).continuousAt
  have hOscCont (j : Fin 4) : Continuous (oscAntideriv ω j) :=
    (contDiff_oscAntideriv (n := 0) ω j).continuous
  have hjDeriv (j : Fin 4) :
      HasDerivAt (fun t ↦ A j t * oscAntideriv ω j t -
          ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) *
            (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ))
        (-r * (A j t₀ * oscAntideriv ω j t₀ -
            ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) *
              (r * A j (t₀ - τ) + dA j (t₀ - τ)) * oscAntideriv ω j (t₀ - τ)) +
          A j t₀ * oscHarmonic ω j t₀) t₀ := by
    let φ : ℝ → ℝ := fun s ↦ Real.exp (r * s) * (r * A j s + dA j s) * oscAntideriv ω j s
    have hφCont : Continuous φ := by
      have _ := hACont j; have _ := hdACont j; have _ := hOscCont j; fun_prop
    have hφIic (t : ℝ) : IntegrableOn φ (Iic t) := by
      refine ((integrableOn_exp_mul_Iic hr t).const_mul ((r * M + M) / ω)).mono'
        hφCont.aestronglyMeasurable.restrict (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlin : |r * A j s + dA j s| ≤ r * M + M := (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left (hABdd j _) hr.le)
        (hdABdd j _))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le)
        (abs_oscAntideriv_le hω j s) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hIntEq (t : ℝ) : (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) *
          (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ)) =
        Real.exp (-r * t) * ∫ s in Iic t, φ s := by
      rw [integral_Ici_eq_integral_Ioi, ← setIntegral_Ioi_comp_sub_left hφCont t (hφIic t),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      dsimp only [φ]; rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]; congr 2; congr 1; ring
    have hIicDeriv : HasDerivAt (fun t ↦ ∫ s in Iic t, φ s) (φ t₀) t₀ := by
      have hSplit : ∀ t, (∫ s in Iic t, φ s) = (∫ s in Iic t₀, φ s) + ∫ s in t₀..t, φ s :=
        fun t ↦ by rw [← intervalIntegral.integral_Iic_sub_Iic (hφIic t₀) (hφIic t)]; ring
      rw [funext hSplit]
      simpa using (intervalIntegral.integral_hasDerivAt_right (hφCont.intervalIntegrable t₀ t₀)
        (hφCont.stronglyMeasurableAtFilter _ _) hφCont.continuousAt).const_add
        (∫ s in Iic t₀, φ s)
    have hConvDeriv : HasDerivAt (fun t ↦ Real.exp (-r * t) * ∫ s in Iic t, φ s)
        (-r * (Real.exp (-r * t₀) * ∫ s in Iic t₀, φ s) +
          (r * A j t₀ + dA j t₀) * oscAntideriv ω j t₀) t₀ := by
      have hExpDeriv : HasDerivAt (fun t : ℝ ↦ Real.exp (-r * t)) (-r * Real.exp (-r * t₀)) t₀ :=
        ((Real.hasDerivAt_exp (-r * t₀)).comp t₀ (hasDerivAt_const_mul (-r))).congr_deriv (by ring)
      refine (hExpDeriv.mul hIicDeriv).congr_deriv ?_
      have hexp0 : Real.exp (-r * t₀) * Real.exp (r * t₀) = 1 := by
        rw [← Real.exp_add, show -r * t₀ + r * t₀ = 0 by ring, Real.exp_zero]
      have hid : Real.exp (-r * t₀) * φ t₀ = (r * A j t₀ + dA j t₀) * oscAntideriv ω j t₀ := by
        dsimp only [φ]; rw [show Real.exp (-r * t₀) * (Real.exp (r * t₀) * (r * A j t₀ + dA j t₀) *
            oscAntideriv ω j t₀) = (Real.exp (-r * t₀) * Real.exp (r * t₀)) *
            ((r * A j t₀ + dA j t₀) * oscAntideriv ω j t₀) by ring, hexp0, one_mul]
      rw [hid]; ring
    have hfn : (fun t ↦ A j t * oscAntideriv ω j t - ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) *
          (r * A j (t - τ) + dA j (t - τ)) * oscAntideriv ω j (t - τ)) =
        fun t ↦ A j t * oscAntideriv ω j t - Real.exp (-r * t) * ∫ s in Iic t, φ s :=
      funext fun t ↦ by rw [hIntEq t]
    rw [hfn]
    refine (((hADeriv j t₀).mul (hasDerivAt_oscAntideriv hω.ne' j t₀)).sub hConvDeriv).congr_deriv
      ?_
    rw [hIntEq t₀]; ring
  rw [greenIbpTerm_def]
  exact (HasDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) ↦ hjDeriv j).congr_deriv
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])

/-! ### Section 2: Diagonalized Green's Contraction on the $\Pi$-Periodic Unit Ball -/

/-- Uniform state-bound multiplier on the unit ball of `(Z, ξ)`. -/
def stateBoundConst (D c₀ : ℝ) : ℝ :=
  let M_ζ := ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹
  let M_L := 2 * D ^ 2 * (c₀ + 1) * M_ζ
  max 1 (max M_ζ (max M_L (max (1 + M_L) (max (2 * D * M_ζ) (D + 2 * D * M_ζ)))))

theorem stateBoundConst_def (D c₀ : ℝ) :
    stateBoundConst D c₀ =
      let M_ζ := ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹
      let M_L := 2 * D ^ 2 * (c₀ + 1) * M_ζ
      max 1 (max M_ζ (max M_L (max (1 + M_L) (max (2 * D * M_ζ) (D + 2 * D * M_ζ))))) := by
  rfl

theorem one_le_stateBoundConst (D c₀ : ℝ) : 1 ≤ stateBoundConst D c₀ :=
  le_max_left _ _

theorem stateBoundConst_nonneg (D c₀ : ℝ) : 0 ≤ stateBoundConst D c₀ :=
  zero_le_one.trans (one_le_stateBoundConst D c₀)

/-- Explicit $\omega$-independent constants ensuring self-mapping, `1/2`-contraction, and the
uniform $O(1/\omega)$ periodic-orbit bounds. -/
def mkPeriodicOrbitConstants (D a c c₀ K yStar thetaStar H : ℝ)
    (hD : 0 < D) (_ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hc : 4 * (-D * (K * H)) < c) : PeriodicOrbitConstants D a c c₀ K yStar thetaStar H :=
  let r₁ := filterRoot1 D c K H; let r₂ := filterRoot2 D c K H; let B_st := stateBoundConst D c₀
  let gap := r₂ - r₁; let kScale := max (D / gap) (max (r₁ / gap) (r₂ / gap))
  let C_green := 4 * (2 * oscAmpBound a K yStar H B_st + oscDerivAmpBound a K yStar H B_st / r₁)
  let C_lip :=
    4 * (2 * oscLipBound a K yStar H B_st + oscDerivLipBound a K yStar H B_st / r₁) * B_st
  let C_orb := max 1 (2 * kScale * |c| * C_green)
  let ωBar := max 1 (max C_orb (4 * kScale * |c| * C_lip))
  let M_ζ := ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹
  let M_L := 2 * D ^ 2 * (c₀ + 1) * M_ζ
  let M_state := 1 + M_L; let C_u := 2 * M_ζ * Real.sqrt D; let C_θ := 1 / D + M_L / D
  let M_orb := (Real.sqrt (M_state ^ 2 + C_u ^ 2 + 1) + C_θ + 1) * C_orb
  have hr := filterRoots_spec hD hK hH hc; have hr₁ : 0 < r₁ := hr.1
  have hgap : 0 < gap := sub_pos.mpr hr.2.1
  have hμ : 0 < 1 - |waveReflectionMu c₀| := sub_pos.mpr (abs_waveReflectionMu_lt_one hc₀)
  have hMζ : 0 ≤ M_ζ := by dsimp only [M_ζ]; positivity
  have hML : 0 ≤ M_L := by dsimp only [M_L]; positivity
  have hMst : 0 ≤ M_state := by dsimp only [M_state]; positivity
  have hCu : 0 ≤ C_u := by dsimp only [C_u]; positivity
  have hCθ : 0 ≤ C_θ := by dsimp only [C_θ]; positivity
  have hCorb : 0 < C_orb := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMorb : 0 < M_orb := mul_pos (by
    have hsq : 1 ≤ Real.sqrt (M_state ^ 2 + C_u ^ 2 + 1) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg M_state, sq_nonneg C_u])
    linarith) hCorb
  { B_state := B_st, K_state := B_st, ωBar_orb := ωBar, C_orb := C_orb, M_orb := M_orb
    hB_pos := le_max_left _ _, hK_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    hω_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _), hC_pos := hCorb, hM_pos := hMorb }

theorem mkPeriodicOrbitConstants_B_state {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hc : 4 * (-D * (K * H)) < c) :
    (mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hc).B_state =
      stateBoundConst D c₀ := by rfl

theorem mkPeriodicOrbitConstants_C_orb {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hc : 4 * (-D * (K * H)) < c) :
    (mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hc).C_orb =
      let r₁ := filterRoot1 D c K H; let r₂ := filterRoot2 D c K H; let B_st := stateBoundConst D c₀
      let gap := r₂ - r₁; let kScale := max (D / gap) (max (r₁ / gap) (r₂ / gap))
      let C_green := 4 * (2 * oscAmpBound a K yStar H B_st + oscDerivAmpBound a K yStar H B_st / r₁)
      max 1 (2 * kScale * |c| * C_green) := by rfl

theorem mkPeriodicOrbitConstants_ωBar_orb {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hc : 4 * (-D * (K * H)) < c) :
    let P := mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hc
    let r₁ := filterRoot1 D c K H; let r₂ := filterRoot2 D c K H; let B_st := stateBoundConst D c₀
    let gap := r₂ - r₁; let kScale := max (D / gap) (max (r₁ / gap) (r₂ / gap))
    let C_lip :=
      4 * (2 * oscLipBound a K yStar H B_st + oscDerivLipBound a K yStar H B_st / r₁) * B_st
    P.ωBar_orb = max 1 (max P.C_orb (4 * kScale * |c| * C_lip)) := by rfl

theorem mkPeriodicOrbitConstants_M_orb {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hc : 4 * (-D * (K * H)) < c) :
    let P := mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hc
    let M_ζ := ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹
    let M_L := 2 * D ^ 2 * (c₀ + 1) * M_ζ
    P.M_orb = (Real.sqrt ((1 + M_L) ^ 2 + (2 * M_ζ * Real.sqrt D) ^ 2 + 1) +
      (1 / D + M_L / D) + 1) * P.C_orb := by rfl

theorem mkPeriodicOrbitConstants_C_orb_le_ωBar_orb {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hc : 4 * (-D * (K * H)) < c) :
    let P := mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hc
    P.C_orb ≤ P.ωBar_orb := by
  intro P
  rw [mkPeriodicOrbitConstants_ωBar_orb]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem stateBound_le {D c₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀) (Z ξ : ℝ →ᵇ ℝ) (t : ℝ) :
    let ζ := periodicWaveZeta c₀ D ξ; let L := waveOpL c₀ D ζ
    let ϑ := fun s ↦ Z s - L s; let dϑ := fun s ↦ ∫ r in (s - 2 * D)..s, (ζ : ℝ → ℝ) r
    let dL := fun s ↦ D * ξ s - ∫ r in (s - 2 * D)..s, (ζ : ℝ → ℝ) r
    |ζ t| ≤ stateBoundConst D c₀ * ‖ξ‖ ∧ |L t| ≤ stateBoundConst D c₀ * ‖ξ‖ ∧
      |ϑ t| ≤ stateBoundConst D c₀ * max ‖Z‖ ‖ξ‖ ∧
      |dϑ t| ≤ stateBoundConst D c₀ * ‖ξ‖ ∧ |dL t| ≤ stateBoundConst D c₀ * ‖ξ‖ := by
  intro ζ L ϑ dϑ dL
  set M_ζ := ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹; set M_L := 2 * D ^ 2 * (c₀ + 1) * M_ζ
  have hμ : 0 < 1 - |waveReflectionMu c₀| := sub_pos.mpr (abs_waveReflectionMu_lt_one hc₀)
  have hζBdd (s : ℝ) : |ζ s| ≤ M_ζ * ‖ξ‖ := by
    simpa only [Real.norm_eq_abs] using
      (ζ.norm_coe_le_norm s).trans (norm_periodicWaveZeta_le hc₀ D ξ)
  have hLBdd : |L t| ≤ M_L * ‖ξ‖ := by
    simpa only [M_L, mul_assoc] using abs_waveOpL_le hc₀.le hD.le (fun s _ ↦ hζBdd s) (t := t)
  have hdϑBdd : |dϑ t| ≤ (2 * D * M_ζ) * ‖ξ‖ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - 2 * D) (b := t)
      (C := M_ζ * ‖ξ‖) (f := fun r ↦ (ζ : ℝ → ℝ) r) fun s _ ↦ by
        simpa only [Real.norm_eq_abs] using hζBdd s
    rw [Real.norm_eq_abs, show t - (t - 2 * D) = 2 * D by ring,
      abs_of_nonneg (by linarith : 0 ≤ 2 * D)] at hnorm
    exact hnorm.trans_eq (by ring)
  have hdLBdd : |dL t| ≤ (D + 2 * D * M_ζ) * ‖ξ‖ := by
    have hDξ : |D * ξ t| ≤ D * ‖ξ‖ := by
      rw [abs_mul, abs_of_pos hD]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using ξ.norm_coe_le_norm t)
        hD.le
    exact ((abs_sub (D * ξ t) (dϑ t)).trans (add_le_add hDξ hdϑBdd)).trans_eq (by ring)
  have hϑBdd : |ϑ t| ≤ (1 + M_L) * max ‖Z‖ ‖ξ‖ := by
    have hZt : |Z t| ≤ max ‖Z‖ ‖ξ‖ :=
      (by simpa only [Real.norm_eq_abs] using Z.norm_coe_le_norm t : |Z t| ≤ ‖Z‖).trans
        (le_max_left _ _)
    have hLt : |L t| ≤ M_L * max ‖Z‖ ‖ξ‖ :=
      hLBdd.trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (by dsimp only [M_L, M_ζ]; positivity))
    exact (abs_sub (Z t) (L t)).trans ((add_le_add hZt hLt).trans_eq (by ring))
  have h0 : 0 ≤ ‖ξ‖ := norm_nonneg _; have hm0 : 0 ≤ max ‖Z‖ ‖ξ‖ := le_max_of_le_right h0
  rw [stateBoundConst_def]
  exact ⟨(hζBdd t).trans (mul_le_mul_of_nonneg_right (by grind) h0),
    hLBdd.trans (mul_le_mul_of_nonneg_right (by grind) h0),
    hϑBdd.trans (mul_le_mul_of_nonneg_right (by grind) hm0),
    hdϑBdd.trans (mul_le_mul_of_nonneg_right (by grind) h0),
    hdLBdd.trans (mul_le_mul_of_nonneg_right (by grind) h0)⟩

theorem stateLip_le {D c₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀) (Z₁ ξ₁ Z₂ ξ₂ : ℝ →ᵇ ℝ) (t : ℝ) :
    let ζ₁ := periodicWaveZeta c₀ D ξ₁; let ζ₂ := periodicWaveZeta c₀ D ξ₂
    let L₁ := waveOpL c₀ D ζ₁; let L₂ := waveOpL c₀ D ζ₂
    let ϑ₁ := fun s ↦ Z₁ s - L₁ s; let ϑ₂ := fun s ↦ Z₂ s - L₂ s
    let dϑ₁ := fun s ↦ ∫ r in (s - 2 * D)..s, (ζ₁ : ℝ → ℝ) r
    let dϑ₂ := fun s ↦ ∫ r in (s - 2 * D)..s, (ζ₂ : ℝ → ℝ) r
    let dL₁ := fun s ↦ D * ξ₁ s - ∫ r in (s - 2 * D)..s, (ζ₁ : ℝ → ℝ) r
    let dL₂ := fun s ↦ D * ξ₂ s - ∫ r in (s - 2 * D)..s, (ζ₂ : ℝ → ℝ) r
    |ϑ₁ t - ϑ₂ t| ≤ stateBoundConst D c₀ * max ‖Z₁ - Z₂‖ ‖ξ₁ - ξ₂‖ ∧
      |L₁ t - L₂ t| ≤ stateBoundConst D c₀ * max ‖Z₁ - Z₂‖ ‖ξ₁ - ξ₂‖ ∧
      |dϑ₁ t - dϑ₂ t| ≤ stateBoundConst D c₀ * max ‖Z₁ - Z₂‖ ‖ξ₁ - ξ₂‖ ∧
      |dL₁ t - dL₂ t| ≤ stateBoundConst D c₀ * max ‖Z₁ - Z₂‖ ‖ξ₁ - ξ₂‖ := by
  intro ζ₁ ζ₂ L₁ L₂ ϑ₁ ϑ₂ dϑ₁ dϑ₂ dL₁ dL₂
  set δ := max ‖Z₁ - Z₂‖ ‖ξ₁ - ξ₂‖; have hleδ : ‖ξ₁ - ξ₂‖ ≤ δ := le_max_right _ _
  have hsb0 : 0 ≤ stateBoundConst D c₀ := stateBoundConst_nonneg D c₀
  have hζSub : ζ₁ - ζ₂ = periodicWaveZeta c₀ D (ξ₁ - ξ₂) := (periodicWaveZeta_sub hc₀ D ξ₁ ξ₂).symm
  have hLSub : L₁ t - L₂ t = waveOpL c₀ D (periodicWaveZeta c₀ D (ξ₁ - ξ₂)) t := by
    rw [waveOpL_sub c₀ D ζ₁.continuous ζ₂.continuous t]
    exact congrArg (fun f ↦ waveOpL c₀ D f t) (funext fun s ↦ by rw [← sub_apply ζ₁ ζ₂ s, hζSub])
  have hdϑSub : dϑ₁ t - dϑ₂ t =
      ∫ r in (t - 2 * D)..t, (periodicWaveZeta c₀ D (ξ₁ - ξ₂) : ℝ → ℝ) r := by
    dsimp only [dϑ₁, dϑ₂]
    rw [← intervalIntegral.integral_sub (ζ₁.continuous.intervalIntegrable _ _)
      (ζ₂.continuous.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [← sub_apply ζ₁ ζ₂ s, hζSub]
  have hdLSub : dL₁ t - dL₂ t =
      D * (ξ₁ - ξ₂) t - ∫ r in (t - 2 * D)..t, (periodicWaveZeta c₀ D (ξ₁ - ξ₂) : ℝ → ℝ) r := by
    dsimp only [dL₁, dL₂]; rw [sub_apply, sub_sub_sub_comm, hdϑSub, mul_sub]
  have hϑSub : ϑ₁ t - ϑ₂ t = (Z₁ - Z₂) t - waveOpL c₀ D (periodicWaveZeta c₀ D (ξ₁ - ξ₂)) t := by
    dsimp only [ϑ₁, ϑ₂]; rw [sub_apply]; linarith [hLSub]
  have hb := stateBound_le hD hc₀ (Z₁ - Z₂) (ξ₁ - ξ₂) t
  exact ⟨hϑSub ▸ hb.2.2.1, (hLSub ▸ hb.2.1).trans (mul_le_mul_of_nonneg_left hleδ hsb0),
    (show |dϑ₁ t - dϑ₂ t| ≤ _ by rw [hdϑSub]; exact hb.2.2.2.1).trans
      (mul_le_mul_of_nonneg_left hleδ hsb0),
    (show |dL₁ t - dL₂ t| ≤ _ by rw [hdLSub]; exact hb.2.2.2.2).trans
      (mul_le_mul_of_nonneg_left hleδ hsb0)⟩

theorem continuous_waveOpL_of_continuous {c₀ D : ℝ} {ζ : ℝ → ℝ} (hζ : Continuous ζ) :
    Continuous (waveOpL c₀ D ζ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_waveOpL c₀ D hζ t).continuousAt

theorem continuous_window_integral_of_continuous {D : ℝ} {ζ : ℝ → ℝ} (hζ : Continuous ζ) :
    Continuous fun t ↦ ∫ r in (t - 2 * D)..t, ζ r := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hSplit : ∀ s, (∫ r in (s - 2 * D)..s, ζ r) =
      (∫ r in (0 : ℝ)..s, ζ r) - ∫ r in (0 : ℝ)..(s - 2 * D), ζ r := fun s ↦ by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hζ.intervalIntegrable (μ := volume) 0 (s - 2 * D))
      (hζ.intervalIntegrable (μ := volume) (s - 2 * D) s)]
  rw [funext hSplit]
  exact ((intervalIntegral.integral_hasDerivAt_right (hζ.intervalIntegrable (μ := volume) 0 t)
      (hζ.stronglyMeasurableAtFilter _ _) hζ.continuousAt).sub
    ((intervalIntegral.integral_hasDerivAt_right (hζ.intervalIntegrable (μ := volume) 0 (t - 2 * D))
      (hζ.stronglyMeasurableAtFilter _ _) hζ.continuousAt).scomp t
      ((hasDerivAt_id t).sub_const _))).continuousAt

theorem periodic_window_integral {D T : ℝ} {ζ : ℝ → ℝ} (hPer : Function.Periodic ζ T) :
    Function.Periodic (fun t ↦ ∫ r in (t - 2 * D)..t, ζ r) T := fun t ↦ by
  dsimp only; rw [← show t - 2 * D + T = t + T - 2 * D by ring,
    ← intervalIntegral.integral_comp_add_right ζ T]
  exact intervalIntegral.integral_congr fun s _ ↦ hPer s

theorem oscCoeffDeriv_eq_fderiv (a K yStar H : ℝ) (j : Fin 4) (ϑ₀ L₀ dϑ dL : ℝ) :
    oscCoeffDeriv a K yStar H j ϑ₀ L₀ dϑ dL =
      fderiv ℝ (Function.uncurry (oscCoeff a K yStar H j)) (ϑ₀, L₀) (dϑ, dL) := by
  have h1 : HasDerivAt (fun r ↦ ϑ₀ + dϑ * r) dϑ 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul dϑ).const_add ϑ₀).congr_deriv (mul_one dϑ)
  have h2 : HasDerivAt (fun r ↦ L₀ + dL * r) dL 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul dL).const_add L₀).congr_deriv (mul_one dL)
  have hc1 := hasDerivAt_oscCoeff a K yStar H j h1 h2
  rw [mul_zero, add_zero, mul_zero, add_zero] at hc1
  have hdiff := (contDiff_oscCoeff (n := 1) a K yStar H j).differentiable (by decide) (ϑ₀, L₀)
  have hfderiv : HasFDerivAt (Function.uncurry (oscCoeff a K yStar H j))
      (fderiv ℝ (Function.uncurry (oscCoeff a K yStar H j)) (ϑ₀, L₀))
      (ϑ₀ + dϑ * 0, L₀ + dL * 0) := by simpa using hdiff.hasFDerivAt
  have hp : HasDerivAt (fun r ↦ (ϑ₀ + dϑ * r, L₀ + dL * r)) (dϑ, dL) 0 := h1.prodMk h2
  have hcomp := hfderiv.comp_hasDerivAt 0 hp
  change HasDerivAt (fun r ↦ oscCoeff a K yStar H j (ϑ₀ + dϑ * r) (L₀ + dL * r)) _ 0 at hcomp
  exact hc1.unique hcomp

theorem contDiff_oscCoeffDeriv_comp {m : ℕ} (a K yStar H : ℝ) (j : Fin 4)
    {ϑ L dϑ dL : ℝ → ℝ} (hϑ : ContDiff ℝ m ϑ) (hL : ContDiff ℝ m L)
    (hdϑ : ContDiff ℝ m dϑ) (hdL : ContDiff ℝ m dL) :
    ContDiff ℝ m fun s ↦ oscCoeffDeriv a K yStar H j (ϑ s) (L s) (dϑ s) (dL s) := by
  rw [show (fun s ↦ oscCoeffDeriv a K yStar H j (ϑ s) (L s) (dϑ s) (dL s)) =
      fun s ↦ fderiv ℝ (Function.uncurry (oscCoeff a K yStar H j)) (ϑ s, L s) (dϑ s, dL s) from
    funext fun s ↦ oscCoeffDeriv_eq_fderiv a K yStar H j (ϑ s) (L s) (dϑ s) (dL s)]
  exact (((contDiff_oscCoeff (n := (m + 1 : ℕ)) a K yStar H j).fderiv_right (m := m)
    (by exact_mod_cast le_rfl)).comp (hϑ.prodMk hL)).clm_apply (hdϑ.prodMk hdL)

theorem continuous_oscCoeffDeriv_comp (a K yStar H : ℝ) (j : Fin 4)
    {ϑ L dϑ dL : ℝ → ℝ} (hϑ : Continuous ϑ) (hL : Continuous L)
    (hdϑ : Continuous dϑ) (hdL : Continuous dL) :
    Continuous fun s ↦ oscCoeffDeriv a K yStar H j (ϑ s) (L s) (dϑ s) (dL s) :=
  (contDiff_oscCoeffDeriv_comp (m := 0) a K yStar H j (contDiff_zero.mpr hϑ)
    (contDiff_zero.mpr hL) (contDiff_zero.mpr hdϑ) (contDiff_zero.mpr hdL)).continuous

/-- Single-exponent Green's component associated to a pair `(Z, ξ) : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)`. -/
def greenComponent (D a ω c c₀ K yStar H r : ℝ) (Z ξ : ℝ →ᵇ ℝ) (t : ℝ) : ℝ :=
  let ζ := periodicWaveZeta c₀ D ξ; let L := waveOpL c₀ D ζ
  let ϑ := fun s ↦ Z s - L s; let dϑ := fun s ↦ ∫ q in (s - 2 * D)..s, (ζ : ℝ → ℝ) q
  c * greenIbpTerm ω r (fun j s ↦ oscCoeff a K yStar H j (ϑ s) (L s))
    (fun j s ↦ oscCoeffDeriv a K yStar H j (ϑ s) (L s) (dϑ s) (D * ξ s - dϑ s)) t

theorem greenComponent_def (D a ω c c₀ K yStar H r : ℝ) (Z ξ : ℝ →ᵇ ℝ) :
    greenComponent D a ω c c₀ K yStar H r Z ξ = fun t ↦
      let ζ := periodicWaveZeta c₀ D ξ; let L := waveOpL c₀ D ζ
      let ϑ := fun s ↦ Z s - L s; let dϑ := fun s ↦ ∫ q in (s - 2 * D)..s, (ζ : ℝ → ℝ) q
      c * greenIbpTerm ω r (fun j s ↦ oscCoeff a K yStar H j (ϑ s) (L s))
        (fun j s ↦ oscCoeffDeriv a K yStar H j (ϑ s) (L s) (dϑ s) (D * ξ s - dϑ s)) t := by
  rfl

@[simp, grind =] theorem greenComponent_apply (D a ω c c₀ K yStar H r : ℝ) (Z ξ : ℝ →ᵇ ℝ)
    (t : ℝ) :
    greenComponent D a ω c c₀ K yStar H r Z ξ t =
      let ζ := periodicWaveZeta c₀ D ξ; let L := waveOpL c₀ D ζ
      let ϑ := fun s ↦ Z s - L s; let dϑ := fun s ↦ ∫ q in (s - 2 * D)..s, (ζ : ℝ → ℝ) q
      c * greenIbpTerm ω r (fun j s ↦ oscCoeff a K yStar H j (ϑ s) (L s))
        (fun j s ↦ oscCoeffDeriv a K yStar H j (ϑ s) (L s) (dϑ s) (D * ξ s - dϑ s)) t := by
  rfl

theorem oscCoeff_bounds_of_stateBound {D : ℝ} (a : ℝ) {c₀ : ℝ} (K yStar H : ℝ)
    (hD : 0 < D) (hc₀ : 0 < c₀) (Z ξ : ℝ →ᵇ ℝ) (B : ℝ)
    (hBZ : stateBoundConst D c₀ * max ‖Z‖ ‖ξ‖ ≤ B) (j : Fin 4) (s : ℝ) :
    let ζ := periodicWaveZeta c₀ D ξ; let L := waveOpL c₀ D ζ
    let ϑ := fun q ↦ Z q - L q; let dϑ := fun q ↦ ∫ r in (q - 2 * D)..q, (ζ : ℝ → ℝ) r
    |oscCoeff a K yStar H j (ϑ s) (L s)| ≤ oscAmpBound a K yStar H B ∧
      |oscCoeffDeriv a K yStar H j (ϑ s) (L s) (dϑ s) (D * ξ s - dϑ s)| ≤
        oscDerivAmpBound a K yStar H B := by
  intro ζ L ϑ dϑ
  have hb := stateBound_le hD hc₀ Z ξ s
  have hms : 0 ≤ stateBoundConst D c₀ := stateBoundConst_nonneg D c₀
  have hxi : stateBoundConst D c₀ * ‖ξ‖ ≤ B :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hms).trans hBZ
  have hcb := oscCoeff_bounds a K yStar H j (hb.2.2.1.trans hBZ) (hb.2.1.trans hxi)
    (hb.2.2.2.1.trans hxi) (hb.2.2.2.2.trans hxi) (hb.2.2.1.trans hBZ) (hb.2.1.trans hxi)
    (hb.2.2.2.1.trans hxi) (hb.2.2.2.2.trans hxi)
    (by rw [sub_self, abs_zero]) (by rw [sub_self, abs_zero])
    (by rw [sub_self, abs_zero]) (by rw [sub_self, abs_zero])
  exact ⟨hcb.1, hcb.2.1⟩

theorem oscCoeff_continuous_pair {D c₀ : ℝ} (a K yStar H : ℝ) (Z ξ : ℝ →ᵇ ℝ) :
    let ζ := periodicWaveZeta c₀ D ξ; let L := waveOpL c₀ D ζ
    let ϑ := fun q ↦ Z q - L q; let dϑ := fun q ↦ ∫ r in (q - 2 * D)..q, (ζ : ℝ → ℝ) r
    (∀ j, Continuous fun s ↦ oscCoeff a K yStar H j (ϑ s) (L s)) ∧
      (∀ j, Continuous fun s ↦ oscCoeffDeriv a K yStar H j (ϑ s) (L s) (dϑ s) (D * ξ s - dϑ s)) :=
  let hL := continuous_waveOpL_of_continuous (periodicWaveZeta c₀ D ξ).continuous
  let hdϑ := continuous_window_integral_of_continuous (D := D) (periodicWaveZeta c₀ D ξ).continuous
  ⟨fun j ↦ (contDiff_oscCoeff (n := 0) a K yStar H j).continuous.comp
      ((Z.continuous.sub hL).prodMk hL),
   fun j ↦ continuous_oscCoeffDeriv_comp a K yStar H j (Z.continuous.sub hL) hL hdϑ
     ((continuous_const.mul ξ.continuous).sub hdϑ)⟩

theorem greenComponent_bound {D a ω c c₀ K yStar H r B : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hr : 0 < r) (hω : 0 < ω) (hB : 0 ≤ B) {Z ξ : ℝ →ᵇ ℝ}
    (hBZ : stateBoundConst D c₀ * max ‖Z‖ ‖ξ‖ ≤ B) (t : ℝ) :
    |greenComponent D a ω c c₀ K yStar H r Z ξ t| ≤
      |c| * (4 * (2 * oscAmpBound a K yStar H B + oscDerivAmpBound a K yStar H B / r) / ω) := by
  have hOn := oscBounds_nonneg a K yStar H hB
  have hc := oscCoeff_continuous_pair (D := D) (c₀ := c₀) a K yStar H Z ξ
  have hb := fun j s ↦ oscCoeff_bounds_of_stateBound a K yStar H hD hc₀ Z ξ B hBZ j s
  rw [greenComponent_apply, abs_mul]
  exact mul_le_mul_of_nonneg_left (greenIbpTerm_bound hω hr hOn.1 hOn.2.1 hc.1 hc.2
    (fun j s ↦ (hb j s).1) (fun j s ↦ (hb j s).2) t) (abs_nonneg c)

/-- Diagonalized Hurwitz Green's operator `T(Z, ξ)` on `(ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)`. -/
def greenOrbitOp (D a ω c c₀ K yStar H : ℝ) (hD : 0 < D) (hc₀ : 0 < c₀)
    (hK : 0 < K) (hH : H < 0) (hc : 4 * (-D * (K * H)) < c) (hω : 0 < ω)
    (p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) :=
  let r₁ := filterRoot1 D c K H; let r₂ := filterRoot2 D c K H
  let B := stateBoundConst D c₀ * max ‖p.1‖ ‖p.2‖
  have hB : 0 ≤ B := mul_nonneg (stateBoundConst_nonneg D c₀) (le_max_of_le_left (norm_nonneg _))
  have hr := filterRoots_spec hD hK hH hc
  have hCont := oscCoeff_continuous_pair a K yStar H p.1 p.2
  have hBdd : ∀ j s, |oscCoeff a K yStar H j (p.1 s - waveOpL c₀ D (periodicWaveZeta c₀ D p.2) s)
        (waveOpL c₀ D (periodicWaveZeta c₀ D p.2) s)| ≤
      max (oscAmpBound a K yStar H B) (oscDerivAmpBound a K yStar H B) ∧
      |oscCoeffDeriv a K yStar H j (p.1 s - waveOpL c₀ D (periodicWaveZeta c₀ D p.2) s)
        (waveOpL c₀ D (periodicWaveZeta c₀ D p.2) s)
        (∫ r in (s - 2 * D)..s, (periodicWaveZeta c₀ D p.2 : ℝ → ℝ) r)
        (D * p.2 s - ∫ r in (s - 2 * D)..s, (periodicWaveZeta c₀ D p.2 : ℝ → ℝ) r)| ≤
      max (oscAmpBound a K yStar H B) (oscDerivAmpBound a K yStar H B) := fun j s ↦ by
    have hb := oscCoeff_bounds_of_stateBound a K yStar H hD hc₀ p.1 p.2 B le_rfl j s
    exact ⟨hb.1.trans (le_max_left _ _), hb.2.trans (le_max_right _ _)⟩
  have hy1Cont := continuous_const.mul (continuous_greenIbpTerm hω hr.1 hCont.1 hCont.2
    (fun j s ↦ (hBdd j s).1) (fun j s ↦ (hBdd j s).2))
  have hy2Cont := continuous_const.mul (continuous_greenIbpTerm hω (hr.1.trans hr.2.1)
    hCont.1 hCont.2 (fun j s ↦ (hBdd j s).1) (fun j s ↦ (hBdd j s).2))
  let B1 := |c| * (4 * (2 * oscAmpBound a K yStar H B + oscDerivAmpBound a K yStar H B / r₁) / ω)
  let B2 := |c| * (4 * (2 * oscAmpBound a K yStar H B + oscDerivAmpBound a K yStar H B / r₂) / ω)
  let gap := r₂ - r₁
  let zNext := fun t ↦ (D / gap) * (greenComponent D a ω c c₀ K yStar H r₁ p.1 p.2 t -
    greenComponent D a ω c c₀ K yStar H r₂ p.1 p.2 t)
  let xiNext := fun t ↦ (r₂ * greenComponent D a ω c c₀ K yStar H r₂ p.1 p.2 t -
    r₁ * greenComponent D a ω c c₀ K yStar H r₁ p.1 p.2 t) / gap
  have hy1Bdd (t : ℝ) : ‖greenComponent D a ω c c₀ K yStar H r₁ p.1 p.2 t‖ ≤ B1 := by
    rw [Real.norm_eq_abs]; exact greenComponent_bound hD hc₀ hr.1 hω hB le_rfl t
  have hy2Bdd (t : ℝ) : ‖greenComponent D a ω c c₀ K yStar H r₂ p.1 p.2 t‖ ≤ B2 := by
    rw [Real.norm_eq_abs]; exact greenComponent_bound hD hc₀ (hr.1.trans hr.2.1) hω hB le_rfl t
  have hzBdd (t : ℝ) : ‖zNext t‖ ≤ |D / gap| * (B1 + B2) := by
    rw [Real.norm_eq_abs]; dsimp only [zNext]; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (by simpa [Real.norm_eq_abs] using hy1Bdd t)
      (by simpa [Real.norm_eq_abs] using hy2Bdd t))) (abs_nonneg _)
  have hxiBdd (t : ℝ) : ‖xiNext t‖ ≤ (|r₂| * B2 + |r₁| * B1) / |gap| := by
    rw [Real.norm_eq_abs]; dsimp only [xiNext]; rw [abs_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg gap)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using hy2Bdd t) (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using hy1Bdd t) (abs_nonneg _)
  (ofNormedAddCommGroup zNext (continuous_const.mul (hy1Cont.sub hy2Cont))
      (|D / gap| * (B1 + B2)) hzBdd,
    ofNormedAddCommGroup xiNext
      (((continuous_const.mul hy2Cont).sub (continuous_const.mul hy1Cont)).div_const gap)
      ((|r₂| * B2 + |r₁| * B1) / |gap|) hxiBdd)

theorem greenOrbitOp_apply {D a ω c c₀ K yStar H : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hK : 0 < K) (hH : H < 0) (hc : 4 * (-D * (K * H)) < c) (hω : 0 < ω)
    (p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) (t : ℝ) :
    let r₁ := filterRoot1 D c K H; let r₂ := filterRoot2 D c K H
    let y₁ := greenComponent D a ω c c₀ K yStar H r₁ p.1 p.2 t
    let y₂ := greenComponent D a ω c c₀ K yStar H r₂ p.1 p.2 t
    (greenOrbitOp D a ω c c₀ K yStar H hD hc₀ hK hH hc hω p).1 t = (D / (r₂ - r₁)) * (y₁ - y₂) ∧
    (greenOrbitOp D a ω c c₀ K yStar H hD hc₀ hK hH hc hω p).2 t =
      (r₂ * y₂ - r₁ * y₁) / (r₂ - r₁) := by
  dsimp only [greenOrbitOp]; exact ⟨rfl, rfl⟩

theorem greenOrbitOp_periodic {D a ω c c₀ K yStar H : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hK : 0 < K) (hH : H < 0) (hc : 4 * (-D * (K * H)) < c) (hω : 0 < ω)
    {p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)} (hPer1 : Function.Periodic p.1 (ODE.ditherPeriod ω))
    (hPer2 : Function.Periodic p.2 (ODE.ditherPeriod ω)) :
    Function.Periodic (greenOrbitOp D a ω c c₀ K yStar H hD hc₀ hK hH hc hω p).1
      (ODE.ditherPeriod ω) ∧
    Function.Periodic (greenOrbitOp D a ω c c₀ K yStar H hD hc₀ hK hH hc hω p).2
      (ODE.ditherPeriod ω) := by
  set T := ODE.ditherPeriod ω; have hζPer := periodic_periodicWaveZeta hc₀ D hPer2
  have hLPer := periodic_waveOpL c₀ D hζPer; have hdϑPer := periodic_window_integral (D := D) hζPer
  have hgPer (r : ℝ) : Function.Periodic (greenComponent D a ω c c₀ K yStar H r p.1 p.2) T :=
    fun t ↦ congrArg (c * ·) (periodic_greenIbpTerm
      (fun j s ↦ by dsimp only; rw [hPer1 s, hLPer s])
      (fun j s ↦ by have h1 := hdϑPer s; dsimp only at h1 ⊢; rw [hPer1 s, hLPer s, h1, hPer2 s])
      (fun j ↦ periodic_oscAntideriv hω.ne' j) t)
  exact ⟨fun t ↦ by rw [(greenOrbitOp_apply hD hc₀ hK hH hc hω p (t + T)).1,
      (greenOrbitOp_apply hD hc₀ hK hH hc hω p t).1, hgPer _ t, hgPer _ t],
    fun t ↦ by rw [(greenOrbitOp_apply hD hc₀ hK hH hc hω p (t + T)).2,
      (greenOrbitOp_apply hD hc₀ hK hH hc hω p t).2, hgPer _ t, hgPer _ t]⟩

theorem greenOrbitOp_combine_le {D c K H kScale B : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hH : H < 0) (hc : 4 * (-D * (K * H)) < c) (hB : 0 ≤ B)
    (hk : max (D / (filterRoot2 D c K H - filterRoot1 D c K H))
      (max (filterRoot1 D c K H / (filterRoot2 D c K H - filterRoot1 D c K H))
        (filterRoot2 D c K H / (filterRoot2 D c K H - filterRoot1 D c K H))) ≤ kScale)
    {y₁ y₂ : ℝ} (hy₁ : |y₁| ≤ B) (hy₂ : |y₂| ≤ B) :
    let r₁ := filterRoot1 D c K H; let r₂ := filterRoot2 D c K H
    |(D / (r₂ - r₁)) * (y₁ - y₂)| ≤ 2 * kScale * B ∧
      |(r₂ * y₂ - r₁ * y₁) / (r₂ - r₁)| ≤ 2 * kScale * B := by
  intro r₁ r₂; have hr := filterRoots_spec hD hK hH hc
  have hgap : 0 < r₂ - r₁ := sub_pos.mpr hr.2.1; have hr₂Pos : 0 < r₂ := hr.1.trans hr.2.1
  have hk0 : 0 ≤ kScale := le_trans (by positivity : 0 ≤ D / (r₂ - r₁)) ((le_max_left _ _).trans hk)
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_pos (div_pos hD hgap)]
    exact (mul_le_mul ((le_max_left _ _).trans hk) ((abs_sub _ _).trans (add_le_add hy₁ hy₂))
      (abs_nonneg _) hk0).trans_eq (by ring)
  · rw [abs_div, abs_of_pos hgap]
    have hr₂B : |r₂ * y₂| ≤ r₂ * B := by
      rw [abs_mul, abs_of_pos hr₂Pos]; exact mul_le_mul_of_nonneg_left hy₂ hr₂Pos.le
    have hr₁B : |r₁ * y₁| ≤ r₁ * B := by
      rw [abs_mul, abs_of_pos hr.1]; exact mul_le_mul_of_nonneg_left hy₁ hr.1.le
    have htri := (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hr₂B hr₁B))
      hgap.le).trans_eq
      (show (r₂ * B + r₁ * B) / (r₂ - r₁) = (r₂ / (r₂ - r₁)) * B + (r₁ / (r₂ - r₁)) * B by ring)
    exact htri.trans ((add_le_add
      (mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_right _ _)).trans hk) hB)
      (mul_le_mul_of_nonneg_right (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
        hB)).trans_eq (by ring))

theorem greenOrbitOp_norm_le {D a ω c c₀ K yStar H : ℝ} (hD : 0 < D) (ha : a ≠ 0)
    (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0) (hc : 4 * (-D * (K * H)) < c) (hω : 0 < ω)
    (thetaStar : ℝ) (p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) (hp : ‖p‖ ≤ 1) :
    let P := mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hc
    ‖greenOrbitOp D a ω c c₀ K yStar H hD hc₀ hK hH hc hω p‖ ≤ P.C_orb / ω := by
  intro P; set r₁ := filterRoot1 D c K H; set r₂ := filterRoot2 D c K H
  have hr := filterRoots_spec hD hK hH hc; set B_st := stateBoundConst D c₀
  have hB0 : 0 ≤ B_st := stateBoundConst_nonneg D c₀
  have hOscNonneg := oscBounds_nonneg a K yStar H hB0
  set C_green := 4 * (2 * oscAmpBound a K yStar H B_st + oscDerivAmpBound a K yStar H B_st / r₁)
  set kScale := max (D / (r₂ - r₁)) (max (r₁ / (r₂ - r₁)) (r₂ / (r₂ - r₁)))
  have hBZ : B_st * max ‖p.1‖ ‖p.2‖ ≤ B_st := by
    simpa [Prod.norm_def] using mul_le_mul_of_nonneg_left hp hB0
  have hgB : ∀ r ≥ r₁, ∀ t, |greenComponent D a ω c c₀ K yStar H r p.1 p.2 t| ≤
      |c| * C_green / ω := fun r hrLe t ↦ by
    have hb := greenComponent_bound (ω := ω) (c := c) (a := a) (K := K) (yStar := yStar) (H := H)
      hD hc₀ (hr.1.trans_le hrLe) hω hB0 hBZ t
    have hdiv := div_le_div_of_nonneg_left hOscNonneg.2.1 hr.1 hrLe
    refine hb.trans ?_; rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by dsimp only [C_green]; linarith) (abs_nonneg c)) hω.le
  have hCg0 : 0 ≤ |c| * C_green / ω := by
    have h1 := hOscNonneg.1; have h2 := hOscNonneg.2.1; have hr1 := hr.1
    dsimp only [C_green]; positivity
  have hCorb : 2 * kScale * (|c| * C_green / ω) ≤ P.C_orb / ω := by
    have hle : 2 * kScale * |c| * C_green ≤ P.C_orb := by
      dsimp only [P]; rw [mkPeriodicOrbitConstants_C_orb]; exact le_max_right _ _
    rw [show 2 * kScale * (|c| * C_green / ω) = (2 * kScale * |c| * C_green) / ω by ring]
    exact div_le_div_of_nonneg_right hle hω.le
  rw [Prod.norm_def]
  refine max_le ((norm_le (div_nonneg P.hC_pos.le hω.le)).mpr fun t ↦ ?_)
      ((norm_le (div_nonneg P.hC_pos.le hω.le)).mpr fun t ↦ ?_)
  · rw [Real.norm_eq_abs, (greenOrbitOp_apply hD hc₀ hK hH hc hω p t).1]
    exact (greenOrbitOp_combine_le hD hK hH hc hCg0 le_rfl (hgB r₁ le_rfl t)
      (hgB r₂ hr.2.1.le t)).1.trans hCorb
  · rw [Real.norm_eq_abs, (greenOrbitOp_apply hD hc₀ hK hH hc hω p t).2]
    exact (greenOrbitOp_combine_le hD hK hH hc hCg0 le_rfl (hgB r₁ le_rfl t)
      (hgB r₂ hr.2.1.le t)).2.trans hCorb

theorem greenOrbitOp_dist_le {D a c c₀ K yStar H : ℝ} (hD : 0 < D) (ha : a ≠ 0)
    (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0) (hc : 4 * (-D * (K * H)) < c) (thetaStar : ℝ)
    {ω' : ℝ} (hωGt : (mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H
      hD ha hc₀ hK hH hc).ωBar_orb < ω')
    {p₁ p₂ : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)} (hp₁ : ‖p₁‖ ≤ 1) (hp₂ : ‖p₂‖ ≤ 1) :
    let hω : 0 < ω' := (mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H
      hD ha hc₀ hK hH hc).hω_pos.trans hωGt
    dist (greenOrbitOp D a ω' c c₀ K yStar H hD hc₀ hK hH hc hω p₁)
      (greenOrbitOp D a ω' c c₀ K yStar H hD hc₀ hK hH hc hω p₂) ≤ (1 / 2 : ℝ) * dist p₁ p₂ := by
  intro hω
  set P := mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hc
  set r₁ := filterRoot1 D c K H; set r₂ := filterRoot2 D c K H
  have hr := filterRoots_spec hD hK hH hc; set B_st := stateBoundConst D c₀
  have hB0 : 0 ≤ B_st := stateBoundConst_nonneg D c₀
  have hOscNonneg := oscBounds_nonneg a K yStar H hB0
  set δ := dist p₁ p₂; have hδ0 : 0 ≤ δ := dist_nonneg
  have hδEq : δ = max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ := by
    dsimp only [δ]; rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  set C_lip :=
    4 * (2 * oscLipBound a K yStar H B_st + oscDerivLipBound a K yStar H B_st / r₁) * B_st
  set kScale := max (D / (r₂ - r₁)) (max (r₁ / (r₂ - r₁)) (r₂ / (r₂ - r₁)))
  let gComp := greenComponent D a ω' c c₀ K yStar H
  have hdiffBound : ∀ r ≥ r₁, ∀ t,
      |gComp r p₁.1 p₁.2 t - gComp r p₂.1 p₂.2 t| ≤ |c| * C_lip * δ / ω' := by
    intro r hrLe t; have hrPos : 0 < r := hr.1.trans_le hrLe
    let Lfn (q : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) := waveOpL c₀ D (periodicWaveZeta c₀ D q.2)
    let ϑfn (q : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) s := q.1 s - Lfn q s
    let dϑfn (q : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) s :=
      ∫ u in (s - 2 * D)..s, (periodicWaveZeta c₀ D q.2 : ℝ → ℝ) u
    let Afn (q : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) j s := oscCoeff a K yStar H j (ϑfn q s) (Lfn q s)
    let dAfn (q : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) j s :=
      oscCoeffDeriv a K yStar H j (ϑfn q s) (Lfn q s) (dϑfn q s) (D * q.2 s - dϑfn q s)
    have hc1 := oscCoeff_continuous_pair (D := D) (c₀ := c₀) a K yStar H p₁.1 p₁.2
    have hc2 := oscCoeff_continuous_pair (D := D) (c₀ := c₀) a K yStar H p₂.1 p₂.2
    have hB1 : B_st * max ‖p₁.1‖ ‖p₁.2‖ ≤ B_st := by
      simpa [Prod.norm_def] using mul_le_mul_of_nonneg_left hp₁ hB0
    have hB2 : B_st * max ‖p₂.1‖ ‖p₂.2‖ ≤ B_st := by
      simpa [Prod.norm_def] using mul_le_mul_of_nonneg_left hp₂ hB0
    have hb1 := fun j s ↦ oscCoeff_bounds_of_stateBound a K yStar H hD hc₀ p₁.1 p₁.2 B_st hB1 j s
    have hb2 := fun j s ↦ oscCoeff_bounds_of_stateBound a K yStar H hD hc₀ p₂.1 p₂.2 B_st hB2 j s
    have hDiffBdd : ∀ j s, |Afn p₁ j s - Afn p₂ j s| ≤ oscLipBound a K yStar H B_st * (B_st * δ) ∧
        |dAfn p₁ j s - dAfn p₂ j s| ≤ oscDerivLipBound a K yStar H B_st * (B_st * δ) := fun j s ↦ by
      have s1 := stateBound_le hD hc₀ p₁.1 p₁.2 s; have s2 := stateBound_le hD hc₀ p₂.1 p₂.2 s
      have hL := stateLip_le hD hc₀ p₁.1 p₁.2 p₂.1 p₂.2 s; rw [← hδEq] at hL
      have hp12 : ‖p₁.2‖ ≤ 1 := (le_max_right _ _).trans hp₁
      have hp22 : ‖p₂.2‖ ≤ 1 := (le_max_right _ _).trans hp₂
      have hcb := oscCoeff_bounds a K yStar H j
        (s1.2.2.1.trans hB1) (s1.2.1.trans (mul_le_of_le_one_right hB0 hp12))
        (s1.2.2.2.1.trans (mul_le_of_le_one_right hB0 hp12))
        (s1.2.2.2.2.trans (mul_le_of_le_one_right hB0 hp12))
        (s2.2.2.1.trans hB2) (s2.2.1.trans (mul_le_of_le_one_right hB0 hp22))
        (s2.2.2.2.1.trans (mul_le_of_le_one_right hB0 hp22))
        (s2.2.2.2.2.trans (mul_le_of_le_one_right hB0 hp22))
        hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
      exact ⟨hcb.2.2.1, hcb.2.2.2⟩
    have hsub := greenIbpTerm_sub (A₁ := Afn p₁) (dA₁ := dAfn p₁) (A₂ := Afn p₂) (dA₂ := dAfn p₂)
      hω hrPos hc1.1 hc1.2 hc2.1 hc2.2
      (fun j s ↦ (hb1 j s).1.trans (le_max_left _ _))
      (fun j s ↦ (hb1 j s).2.trans (le_max_right _ _))
      (fun j s ↦ (hb2 j s).1.trans (le_max_left _ _))
      (fun j s ↦ (hb2 j s).2.trans (le_max_right _ _)) t
    have hMA0 : 0 ≤ oscLipBound a K yStar H B_st * (B_st * δ) :=
      mul_nonneg hOscNonneg.2.2.1 (mul_nonneg hB0 hδ0)
    have hdMA0 : 0 ≤ oscDerivLipBound a K yStar H B_st * (B_st * δ) :=
      mul_nonneg hOscNonneg.2.2.2 (mul_nonneg hB0 hδ0)
    have htb := greenIbpTerm_bound (A := fun j s ↦ Afn p₁ j s - Afn p₂ j s)
      (dA := fun j s ↦ dAfn p₁ j s - dAfn p₂ j s) hω hrPos hMA0 hdMA0
      (fun j ↦ (hc1.1 j).sub (hc2.1 j)) (fun j ↦ (hc1.2 j).sub (hc2.2 j))
      (fun j s ↦ (hDiffBdd j s).1) (fun j s ↦ (hDiffBdd j s).2) t
    rw [← hsub] at htb
    have hterm : |greenIbpTerm ω' r (Afn p₁) (dAfn p₁) t -
        greenIbpTerm ω' r (Afn p₂) (dAfn p₂) t| ≤ C_lip * δ / ω' := by
      refine htb.trans (div_le_div_of_nonneg_right ?_ hω.le); dsimp only [C_lip]
      nlinarith [div_le_div_of_nonneg_left hdMA0 hr.1 hrLe,
        show (oscDerivLipBound a K yStar H B_st / r₁) * B_st * δ =
          (oscDerivLipBound a K yStar H B_st * (B_st * δ)) / r₁ by ring]
    dsimp only [gComp]; rw [greenComponent_apply, greenComponent_apply, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left hterm (abs_nonneg c)).trans_eq (by ring)
  have hωScale : 4 * kScale * |c| * C_lip ≤ ω' := by
    have hle : 4 * kScale * |c| * C_lip ≤ P.ωBar_orb := by
      dsimp only [P]; rw [mkPeriodicOrbitConstants_ωBar_orb]
      exact (le_max_right _ _).trans (le_max_right _ _)
    exact hle.trans hωGt.le
  have hhalf : (2 * kScale * |c| * C_lip) / ω' ≤ 1 / 2 := (div_le_iff₀ hω).mpr (by linarith)
  have hBound0 : 0 ≤ |c| * C_lip * δ / ω' := by
    have _ := hOscNonneg.2.2.1; have _ := hOscNonneg.2.2.2; have _ := hr.1
    dsimp only [C_lip]; positivity
  have hGoal : 2 * kScale * (|c| * C_lip * δ / ω') ≤ (1 / 2 : ℝ) * δ :=
    ((mul_le_mul_of_nonneg_right hhalf hδ0).trans_eq' (by ring))
  have hComb := fun t ↦ greenOrbitOp_combine_le hD hK hH hc hBound0 le_rfl
    (hdiffBound r₁ le_rfl t) (hdiffBound r₂ hr.2.1.le t)
  rw [Prod.dist_eq]
  refine max_le ((dist_le (by positivity)).mpr fun t ↦ ?_)
    ((dist_le (by positivity)).mpr fun t ↦ ?_)
  · rw [Real.dist_eq, (greenOrbitOp_apply hD hc₀ hK hH hc hω p₁ t).1,
      (greenOrbitOp_apply hD hc₀ hK hH hc hω p₂ t).1]
    rw [show (D / (r₂ - r₁)) * (gComp r₁ p₁.1 p₁.2 t - gComp r₂ p₁.1 p₁.2 t) -
        (D / (r₂ - r₁)) * (gComp r₁ p₂.1 p₂.2 t - gComp r₂ p₂.1 p₂.2 t) =
        (D / (r₂ - r₁)) * ((gComp r₁ p₁.1 p₁.2 t - gComp r₁ p₂.1 p₂.2 t) -
          (gComp r₂ p₁.1 p₁.2 t - gComp r₂ p₂.1 p₂.2 t)) by ring]
    exact (hComb t).1.trans hGoal
  · rw [Real.dist_eq, (greenOrbitOp_apply hD hc₀ hK hH hc hω p₁ t).2,
      (greenOrbitOp_apply hD hc₀ hK hH hc hω p₂ t).2]
    rw [show (r₂ * gComp r₂ p₁.1 p₁.2 t - r₁ * gComp r₁ p₁.1 p₁.2 t) / (r₂ - r₁) -
        (r₂ * gComp r₂ p₂.1 p₂.2 t - r₁ * gComp r₁ p₂.1 p₂.2 t) / (r₂ - r₁) =
        (r₂ * (gComp r₂ p₁.1 p₁.2 t - gComp r₂ p₂.1 p₂.2 t) -
          r₁ * (gComp r₁ p₁.1 p₁.2 t - gComp r₁ p₂.1 p₂.2 t)) / (r₂ - r₁) by ring]
    exact (hComb t).2.trans hGoal

theorem periodicWaveZeta_contDiff {c₀ D : ℝ} (hc₀ : 0 < c₀) {m : ℕ} {ξ : ℝ → ℝ}
    (hξBdd : ∃ C, ∀ t, |ξ t| ≤ C) (hξ : ContDiff ℝ m ξ)
    (hξDerivBdd : ∀ k ≤ m, ∃ C, ∀ t, |iteratedDeriv k ξ t| ≤ C) :
    ContDiff ℝ m fun t ↦ (periodicWaveZeta c₀ D
      (ofNormedAddCommGroup ξ hξ.continuous hξBdd.choose
        fun t ↦ by simpa [Real.norm_eq_abs] using hξBdd.choose_spec t)) t := by
  induction m generalizing ξ with
  | zero => exact contDiff_zero.mpr (periodicWaveZeta c₀ D _).continuous
  | succ m ih =>
    have hξ1 : ContDiff ℝ 1 ξ := hξ.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hDiff : Differentiable ℝ ξ := hξ1.differentiable (by decide)
    have hdBdd : ∃ C, ∀ t, |deriv ξ t| ≤ C := by
      obtain ⟨C, hC⟩ := hξDerivBdd 1 (Nat.le_add_left 1 m)
      exact ⟨C, fun t ↦ by simpa only [iteratedDeriv_one] using hC t⟩
    have hdCD : ContDiff ℝ m (deriv ξ) := (contDiff_succ_iff_deriv.mp hξ).2.2
    let ξB : ℝ →ᵇ ℝ := ofNormedAddCommGroup ξ hξ.continuous hξBdd.choose
      fun t ↦ by simpa [Real.norm_eq_abs] using hξBdd.choose_spec t
    let dξB : ℝ →ᵇ ℝ := ofNormedAddCommGroup (deriv ξ) hdCD.continuous hdBdd.choose
      fun t ↦ by simpa [Real.norm_eq_abs] using hdBdd.choose_spec t
    have hZetaDeriv := hasDerivAt_periodicWaveZeta (ξ := ξB) (ξ' := dξB) hc₀ D fun t ↦ by
      simpa only [ξB, dξB, coe_ofNormedAddCommGroup] using (hDiff t).hasDerivAt
    change ContDiff ℝ ((m : WithTop ℕ∞) + 1) fun t ↦ (periodicWaveZeta c₀ D ξB) t
    refine contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hZetaDeriv t).differentiableAt,
      fun h ↦ absurd h (WithTop.coe_ne_top), ?_⟩
    rw [show deriv (fun t ↦ (periodicWaveZeta c₀ D ξB) t) =
        fun t ↦ (periodicWaveZeta c₀ D dξB) t from funext fun t ↦ (hZetaDeriv t).deriv]
    exact ih hdBdd hdCD fun k hk ↦ by
      obtain ⟨C, hC⟩ := hξDerivBdd (k + 1) (Nat.add_le_add_right hk 1)
      exact ⟨C, fun t ↦ by simpa only [← iteratedDeriv_succ'] using hC t⟩

theorem periodicWaveZeta_integral_zero {c₀ D T : ℝ} (hc₀ : 0 < c₀)
    {ξ : ℝ →ᵇ ℝ} (hξPer : Function.Periodic ξ T)
    (hIntZero : ∫ s in (0 : ℝ)..T, ξ s = 0) :
    ∫ s in (0 : ℝ)..T, (periodicWaveZeta c₀ D ξ : ℝ → ℝ) s = 0 := by
  set ζ := periodicWaveZeta c₀ D ξ
  have hζPer : Function.Periodic (ζ : ℝ → ℝ) T := periodic_periodicWaveZeta hc₀ D hξPer
  have hIntShift : (∫ s in (0 : ℝ)..T, (ζ : ℝ → ℝ) (s - 2 * D)) =
      ∫ s in (0 : ℝ)..T, (ζ : ℝ → ℝ) s := by
    rw [show (fun s ↦ (ζ : ℝ → ℝ) (s - 2 * D)) = fun s ↦ (ζ : ℝ → ℝ) (s + (-2 * D)) from
        funext fun s ↦ congrArg (ζ : ℝ → ℝ) (by ring),
      intervalIntegral.integral_comp_add_right (ζ : ℝ → ℝ) (-2 * D), zero_add, add_comm T (-2 * D)]
    exact (hζPer.intervalIntegral_add_eq (-2 * D) 0).trans (by rw [zero_add])
  have hsum : ∫ s in (0 : ℝ)..T, ((1 + c₀) * (ζ : ℝ → ℝ) s +
      (1 - c₀) * (ζ : ℝ → ℝ) (s - 2 * D)) = ∫ s in (0 : ℝ)..T, ξ s :=
    intervalIntegral.integral_congr fun s _ ↦ periodicWaveZeta_difference_eq hc₀ D ξ s
  have hi1 : IntervalIntegrable (fun s ↦ (1 + c₀) * (ζ : ℝ → ℝ) s) volume 0 T :=
    (continuous_const.mul ζ.continuous).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun s ↦ (1 - c₀) * (ζ : ℝ → ℝ) (s - 2 * D)) volume 0 T :=
    (continuous_const.mul
      (ζ.continuous.comp (continuous_id.sub continuous_const))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul (1 + c₀) (fun s ↦ (ζ : ℝ → ℝ) s),
    intervalIntegral.integral_const_mul (1 - c₀) (fun s ↦ (ζ : ℝ → ℝ) (s - 2 * D)),
    hIntShift, hIntZero] at hsum
  linarith

theorem periodic_antideriv_of_integral_zero {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f)
    (hPer : Function.Periodic f T) (hInt : ∫ s in (0 : ℝ)..T, f s = 0) :
    Function.Periodic (fun t ↦ ∫ s in (0 : ℝ)..t, f s) T := fun t ↦ by
  dsimp only
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 t) (hf.intervalIntegrable (μ := volume) t (t + T))
  rw [hPer.intervalIntegral_add_eq t 0, zero_add, hInt, add_zero] at hadd
  exact hadd.symm

end

end Papers.arxiv_2601_02607
