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

public import Papers.arxiv_2601_02607.PeriodicContraction

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Split-Filter Perturbation Energy, Wave Dissipation, and Orbit Bounds

Foundational Lyapunov functionals and a priori bounds for the local exponential stability proof
of the $\Pi$-periodic split-filter closed-loop orbit (`Papers.arxiv_2601_02607.PeriodicStability`)
for Section 4 (Theorem 1) of Muchave, Coutinho, Oliveira, and Krstić
(`arXiv:2601.02607v1`), *Extremum Seeking Control for Wave-PDE Actuation with Distributed Effects*.

## Main declarations

- `Papers.arxiv_2601_02607.splitPerturbationEnergy`: full $L^2$ perturbation energy between a
  closed-loop split-filter trajectory and a $\Pi$-periodic orbit.
- `Papers.arxiv_2601_02607.periodicOrbit_state_bounds_of_bounded`: $O(1/\omega)$ bounds on the
  periodic orbit components $(\vartheta^\Pi, L^\Pi, \dot{\vartheta}^\Pi, \dot{L}^\Pi)$.
- `Papers.arxiv_2601_02607.abs_theta_sub_thetaPi_le_const_mul_sqrt`: boundary trace estimate
  bounding $|\theta(t) - \theta^\Pi(t)|$ by `splitPerturbationEnergy`.
- `Papers.arxiv_2601_02607.wave_diff_energy_bounds`,
  `Papers.arxiv_2601_02607.wave_diff_energy_hasDerivAt_le`,
  `Papers.arxiv_2601_02607.hurwitzOdeV`: positive spatial-weight wave energy and 2×2 Hurwitz ODE
  Lyapunov functional.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 4 (`\label{teor}`, `\eqref{eq:output6}`–`\eqref{eq:output8}`).
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped Interval

noncomputable section

/-! ### Section 1: Perturbation Energy and Positive-Weight Wave Dissipation -/

/-- Full $L^2$ perturbation energy measuring the distance between a closed-loop split-filter
trajectory $(\alpha, \Theta, \xi)$ and a $\Pi$-periodic orbit $(\alpha^\Pi, \Theta^\Pi, \xi^\Pi)$:
$$|\vartheta(t) - \vartheta^\Pi(t)|^2 + \|\partial_x(\alpha - \alpha^\Pi)(t)\|^2 +
  \|\partial_t(\alpha - \alpha^\Pi)(t)\|^2 + |\xi(t) - \xi^\Pi(t)|^2.$$ -/
def splitPerturbationEnergy (D : ℝ) (α αPi : ℝ → ℝ → ℝ)
    (Θ ΘPi ξ ξPi : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Θ t - ΘPi t) ^ 2 +
    (∫ y in (0 : ℝ)..D, deriv (fun z ↦ α z t - αPi z t) y ^ 2) +
    (∫ y in (0 : ℝ)..D, deriv (fun s ↦ α y s - αPi y s) t ^ 2) +
    (ξ t - ξPi t) ^ 2

theorem splitPerturbationEnergy_def (D : ℝ) (α αPi : ℝ → ℝ → ℝ)
    (Θ ΘPi ξ ξPi : ℝ → ℝ) :
    splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi = fun t ↦
      (Θ t - ΘPi t) ^ 2 +
        (∫ y in (0 : ℝ)..D, deriv (fun z ↦ α z t - αPi z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ α y s - αPi y s) t ^ 2) +
        (ξ t - ξPi t) ^ 2 := by rfl

@[simp, grind =] theorem splitPerturbationEnergy_apply (D : ℝ) (α αPi : ℝ → ℝ → ℝ)
    (Θ ΘPi ξ ξPi : ℝ → ℝ) (t : ℝ) :
    splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t =
      (Θ t - ΘPi t) ^ 2 +
        (∫ y in (0 : ℝ)..D, deriv (fun z ↦ α z t - αPi z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ α y s - αPi y s) t ^ 2) +
        (ξ t - ξPi t) ^ 2 := by rfl

theorem splitPerturbationEnergy_nonneg {D : ℝ} (hD : 0 ≤ D) (α αPi : ℝ → ℝ → ℝ)
    (Θ ΘPi ξ ξPi : ℝ → ℝ) (t : ℝ) :
    0 ≤ splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t := by
  rw [splitPerturbationEnergy_apply]
  have h1 : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun z ↦ α z t - αPi z t) y ^ 2 :=
    intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun s ↦ α y s - αPi y s) t ^ 2 :=
    intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _
  linarith [sq_nonneg (Θ t - ΘPi t), sq_nonneg (ξ t - ξPi t)]

/-- Squared Cauchy–Schwarz inequality $(\int_a^b g)^2 \le (b - a)\int_a^b g^2$. -/
theorem sq_integral_le_mul_sq {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg2 : IntervalIntegrable (fun y ↦ g y ^ 2) volume a b) :
    (∫ y in a..b, g y) ^ 2 ≤ (b - a) * ∫ y in a..b, g y ^ 2 := by
  have hpos := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab hg2
  have hneg0 := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab
    (by simpa only [neg_sq] using hg2 : IntervalIntegrable (fun y ↦ (-g y) ^ 2) volume a b)
  simp only [intervalIntegral.integral_neg, neg_sq] at hneg0
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, hpos⟩) 2
  have hnn : 0 ≤ ∫ y in a..b, g y ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rwa [sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab), Real.sq_sqrt hnn] at hsq

private lemma integral_pos_weighted_deriv_mul_self {D : ℝ} (hD : 0 ≤ D) {f : ℝ → ℝ}
    (hfCont : Continuous f) (hf'Cont : Continuous (deriv f))
    (hfDeriv : ∀ y, HasDerivAt f (deriv f y) y) :
    (∫ y in (0 : ℝ)..D, y * deriv f y * f y) =
      (D / 2) * f D ^ 2 - (1 / 2) * ∫ y in (0 : ℝ)..D, f y ^ 2 := by
  have hcongr : (∫ y in (0 : ℝ)..D, y * deriv f y * f y) =
      ∫ y in (0 : ℝ)..D, (y * f y) * deriv f y :=
    intervalIntegral.integral_congr fun y _ ↦ by ring
  have huDeriv : ∀ y, HasDerivAt (fun z ↦ z * f z) (f y + y * deriv f y) y := fun y ↦
    ((hasDerivAt_id y).mul (hfDeriv y)).congr_deriv (by simp)
  have hu'Cont : Continuous fun y ↦ f y + y * deriv f y := hfCont.add (continuous_id.mul hf'Cont)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ huDeriv y) (fun y _ ↦ hfDeriv y)
    (hu'Cont.intervalIntegrable 0 D) (hf'Cont.intervalIntegrable 0 D)
  have hi1 : IntervalIntegrable (fun y ↦ f y ^ 2) volume 0 D :=
    (hfCont.pow 2).intervalIntegrable 0 D
  have hi2 : IntervalIntegrable (fun y ↦ (y * f y) * deriv f y) volume 0 D :=
    ((continuous_id.mul hfCont).mul hf'Cont).intervalIntegrable 0 D
  have hsplit : (∫ y in (0 : ℝ)..D, (f y + y * deriv f y) * f y) =
      (∫ y in (0 : ℝ)..D, f y ^ 2) + ∫ y in (0 : ℝ)..D, (y * f y) * deriv f y := by
    rw [show (fun y ↦ (f y + y * deriv f y) * f y) =
          fun y ↦ f y ^ 2 + (y * f y) * deriv f y from funext fun y ↦ by ring,
      intervalIntegral.integral_add hi1 hi2]
  have _ := hD; rw [hcongr]; rw [hsplit] at hibp; linarith

/-- Comparison principle: $f'(s) \le -\rho f(s)$ on $(0, \infty)$ implies
$f(t) \le f(0) e^{-\rho t}$ for $t \ge 0$. -/
theorem mul_exp_le_of_deriv_le {f : ℝ → ℝ} {ρ : ℝ}
    (hCont : ContinuousOn f (Ici (0 : ℝ)))
    (hDeriv : ∀ s > 0, HasDerivAt f (deriv f s) s ∧ deriv f s ≤ -ρ * f s)
    {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ f 0 * Real.exp (-ρ * t) := by
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (ρ * s) * f s
  have hPhiCont : ContinuousOn Φ (Ici (0 : ℝ)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (ρ * s)).continuousOn).mul hCont
  have hPhiDiff : ∀ s ∈ interior (Ici (0 : ℝ)),
      HasDerivAt Φ (Real.exp (ρ * s) * (ρ * f s + deriv f s)) s := fun s hs ↦ by
    have hsPos : 0 < s := by rwa [interior_Ici, mem_Ioi] at hs
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (ρ * r)) (Real.exp (ρ * s) * ρ) s :=
      (Real.hasDerivAt_exp (ρ * s)).comp s (hasDerivAt_const_mul ρ)
    exact (he.mul (hDeriv s hsPos).1).congr_deriv (by ring)
  have hAnti : AntitoneOn Φ (Ici (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hPhiCont
      (fun s hs ↦ (hPhiDiff s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hsPos : 0 < s := by rwa [interior_Ici, mem_Ioi] at hs
        rw [(hPhiDiff s hs).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(hDeriv s hsPos).2]))
  have hLe0 : Φ t ≤ Φ 0 := hAnti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  dsimp only [Φ] at hLe0; rw [mul_zero, Real.exp_zero, one_mul] at hLe0
  calc
    f t = (Real.exp (ρ * t) * f t) * Real.exp (-ρ * t) := by
      rw [mul_assoc, mul_comm (f t), ← mul_assoc, ← Real.exp_add,
        show ρ * t + -ρ * t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ f 0 * Real.exp (-ρ * t) := mul_le_mul_of_nonneg_right hLe0 (Real.exp_pos _).le

/-- Coercivity and upper bound for the positive spatial-weight wave energy functional. -/
theorem wave_diff_energy_bounds {D δ : ℝ} (hD : 0 < D) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / (4 * D))
    {wx wt : ℝ → ℝ → ℝ} (hwxCont : Continuous (Function.uncurry wx))
    (hwtCont : Continuous (Function.uncurry wt)) (t : ℝ) :
    let E := (1 / 2) * ((∫ y in (0 : ℝ)..D, wx y t ^ 2) + (∫ y in (0 : ℝ)..D, wt y t ^ 2)) +
      δ * ∫ y in (0 : ℝ)..D, y * wx y t * wt y t
    (1 / 4) * ((∫ y in (0 : ℝ)..D, wx y t ^ 2) + (∫ y in (0 : ℝ)..D, wt y t ^ 2)) ≤ E ∧
      E ≤ (3 / 4) * ((∫ y in (0 : ℝ)..D, wx y t ^ 2) + (∫ y in (0 : ℝ)..D, wt y t ^ 2)) := by
  have hwxC : Continuous fun y ↦ wx y t := hwxCont.comp (continuous_id.prodMk continuous_const)
  have hwtC : Continuous fun y ↦ wt y t := hwtCont.comp (continuous_id.prodMk continuous_const)
  have hiX : IntervalIntegrable (fun y ↦ wx y t ^ 2) volume 0 D :=
    (hwxC.pow 2).intervalIntegrable 0 D
  have hiT : IntervalIntegrable (fun y ↦ wt y t ^ 2) volume 0 D :=
    (hwtC.pow 2).intervalIntegrable 0 D
  have hiC : IntervalIntegrable (fun y ↦ y * wx y t * wt y t) volume 0 D :=
    ((continuous_id.mul hwxC).mul hwtC).intervalIntegrable 0 D
  have hPt : ∀ y ∈ Icc (0 : ℝ) D, |y * wx y t * wt y t| ≤ D * (wx y t ^ 2 + wt y t ^ 2) := by
    intro y hy
    have hw : |y| ≤ D := abs_le.mpr ⟨by linarith [hy.1, hD], hy.2⟩
    have hab : 2 * |wx y t * wt y t| ≤ wx y t ^ 2 + wt y t ^ 2 := by
      rw [abs_mul]; nlinarith [sq_abs (wx y t), sq_abs (wt y t), sq_nonneg (|wx y t| - |wt y t|)]
    calc
      |y * wx y t * wt y t| = |y| * |wx y t * wt y t| := by rw [mul_assoc, abs_mul]
      _ ≤ D * |wx y t * wt y t| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      _ ≤ D * (wx y t ^ 2 + wt y t ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (wx y t * wt y t)]) hD.le
  have hMaj := (hiX.add hiT).const_mul D
  have hMajEq : (∫ y in (0 : ℝ)..D, D * (wx y t ^ 2 + wt y t ^ 2)) =
      D * ((∫ y in (0 : ℝ)..D, wx y t ^ 2) + (∫ y in (0 : ℝ)..D, wt y t ^ 2)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hiX hiT]
  have hLo :=
    intervalIntegral.integral_mono_on hD.le hMaj.neg hiC fun y hy ↦ neg_le_of_abs_le (hPt y hy)
  have hHi :=
    intervalIntegral.integral_mono_on hD.le hiC hMaj fun y hy ↦ le_of_abs_le (hPt y hy)
  dsimp only [Pi.neg_apply] at hLo
  rw [intervalIntegral.integral_neg, hMajEq] at hLo
  rw [hMajEq] at hHi
  have hδD : δ * D ≤ 1 / 4 := by
    have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * D)).mp hδ1
    linarith [show δ * (4 * D) = 4 * (δ * D) by ring]
  have hXnn : 0 ≤ ∫ y in (0 : ℝ)..D, wx y t ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  have hTnn : 0 ≤ ∫ y in (0 : ℝ)..D, wt y t ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Time-derivative dissipation estimate for the positive spatial-weight wave energy along
$\partial_{tt}\Delta = \partial_{xx}\Delta$, $\partial_x\Delta(0, t) = 0$, and
$\partial_t\Delta(D, t) = \tilde{\xi}(t) - c_0\partial_x\Delta(D, t)$. -/
theorem wave_diff_energy_hasDerivAt_le {D c₀ δ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ c₀ / (D * (1 + c₀ ^ 2)))
    {Δ : ℝ → ℝ → ℝ} (hΔCD3 : ContDiff ℝ 3 (Function.uncurry Δ))
    (hWave : ∀ x ∈ Icc (0 : ℝ) D, ∀ t ≥ 0,
      deriv (fun s ↦ deriv (fun r ↦ Δ x r) s) t = deriv (fun z ↦ deriv (fun w ↦ Δ w t) z) x)
    (hNeu : ∀ t ≥ 0, deriv (fun z ↦ Δ z t) 0 = 0)
    (xiTilde : ℝ → ℝ)
    (hBC_D : ∀ t ≥ 0, deriv (fun s ↦ Δ D s) t = xiTilde t - c₀ * deriv (fun z ↦ Δ z t) D) :
    let wx : ℝ → ℝ → ℝ := fun y t ↦ deriv (fun z ↦ Δ z t) y
    let wt : ℝ → ℝ → ℝ := fun y t ↦ deriv (fun s ↦ Δ y s) t
    let E : ℝ → ℝ := fun t ↦
      (1 / 2) * ((∫ y in (0 : ℝ)..D, wx y t ^ 2) + (∫ y in (0 : ℝ)..D, wt y t ^ 2)) +
        δ * ∫ y in (0 : ℝ)..D, y * wx y t * wt y t
    ∀ t ≥ 0, HasDerivAt E (deriv E t) t ∧
      deriv E t ≤ -(δ / 2) * ((∫ y in (0 : ℝ)..D, wx y t ^ 2) + (∫ y in (0 : ℝ)..D, wt y t ^ 2)) +
        (1 / (2 * c₀) + δ * D / 2) * xiTilde t ^ 2 := by
  intro wx wt E t ht
  have hwxCD2 : ContDiff ℝ 2 (Function.uncurry wx) := contDiff_dx_of_contDiff (m := 2) hΔCD3
  have hwtCD2 : ContDiff ℝ 2 (Function.uncurry wt) := contDiff_dt_of_contDiff (m := 2) hΔCD3
  have hwx1 : ContDiff ℝ 1 (Function.uncurry wx) := hwxCD2.of_le (by decide)
  have hwt1 : ContDiff ℝ 1 (Function.uncurry wt) := hwtCD2.of_le (by decide)
  have hCross1 : ContDiff ℝ 1 (Function.uncurry fun y s ↦ y * wx y s * wt y s) := by
    change ContDiff ℝ 1 fun p : ℝ × ℝ ↦ p.1 * Function.uncurry wx p * Function.uncurry wt p
    exact (contDiff_fst.mul hwx1).mul hwt1
  have hd1 := hasDerivAt_integral_of_contDiff1 (g := fun y s ↦ wx y s ^ 2) (hwx1.pow 2) 0 D t
  have hd2 := hasDerivAt_integral_of_contDiff1 (g := fun y s ↦ wt y s ^ 2) (hwt1.pow 2) 0 D t
  have hd3 := hasDerivAt_integral_of_contDiff1 hCross1 0 D t
  have hd1Eq : (∫ y in (0 : ℝ)..D, deriv (fun s ↦ wx y s ^ 2) t) =
      2 * ∫ y in (0 : ℝ)..D, wx y t * deriv (fun z ↦ wt z t) y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have d0 := hasDerivAt_snd_c1 (m := 1) hwxCD2 y t
    have dsq : HasDerivAt (fun s ↦ wx y s ^ 2) (2 * wx y t * deriv (fun s ↦ wx y s) t) t := by
      simpa only [sq, Pi.mul_def] using (d0.mul d0).congr_deriv (by ring)
    have hcomm : deriv (fun s ↦ wx y s) t = deriv (fun z ↦ wt z t) y :=
      (deriv_x_dt_comm_local (hΔCD3.of_le (by decide)) y t).symm
    rw [dsq.deriv, hcomm]; ring
  have hd2Eq : (∫ y in (0 : ℝ)..D, deriv (fun s ↦ wt y s ^ 2) t) =
      2 * ∫ y in (0 : ℝ)..D, deriv (fun z ↦ wx z t) y * wt y t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have d0 := hasDerivAt_snd_c1 (m := 1) hwtCD2 y t
    have dsq : HasDerivAt (fun s ↦ wt y s ^ 2) (2 * wt y t * deriv (fun s ↦ wt y s) t) t := by
      simpa only [sq, Pi.mul_def] using (d0.mul d0).congr_deriv (by ring)
    have hw := hWave y (uIcc_of_le hD.le ▸ hy) t ht
    change deriv (fun s ↦ wt y s) t = deriv (fun z ↦ wx z t) y at hw
    rw [dsq.deriv, hw]; ring
  have hwxC : Continuous fun y ↦ wx y t :=
    hwx1.continuous.comp (continuous_id.prodMk continuous_const)
  have hwtC : Continuous fun y ↦ wt y t :=
    hwt1.continuous.comp (continuous_id.prodMk continuous_const)
  have hwx'C : Continuous fun y ↦ deriv (fun z ↦ wx z t) y :=
    (contDiff_dx_of_contDiff (m := 1) hwxCD2).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hwt'C : Continuous fun y ↦ deriv (fun z ↦ wt z t) y :=
    (contDiff_dx_of_contDiff (m := 1) hwtCD2).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hd3Eq : (∫ y in (0 : ℝ)..D, deriv (fun s ↦ y * wx y s * wt y s) t) =
      (∫ y in (0 : ℝ)..D, y * deriv (fun z ↦ wt z t) y * wt y t) +
        (∫ y in (0 : ℝ)..D, y * deriv (fun z ↦ wx z t) y * wx y t) := by
    have hiA : IntervalIntegrable (fun y ↦ y * deriv (fun z ↦ wt z t) y * wt y t) volume 0 D :=
      ((continuous_id.mul hwt'C).mul hwtC).intervalIntegrable 0 D
    have hiB : IntervalIntegrable (fun y ↦ y * deriv (fun z ↦ wx z t) y * wx y t) volume 0 D :=
      ((continuous_id.mul hwx'C).mul hwxC).intervalIntegrable 0 D
    rw [← intervalIntegral.integral_add hiA hiB]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have d1 := hasDerivAt_snd_c1 (m := 1) hwxCD2 y t
    have d2 := hasDerivAt_snd_c1 (m := 1) hwtCD2 y t
    have dm : HasDerivAt (fun r ↦ y * wx y r * wt y r)
        (y * deriv (fun r ↦ wx y r) t * wt y t +
          y * wx y t * deriv (fun r ↦ wt y r) t) t := by
      simpa only [Pi.mul_def] using ((d1.const_mul y).mul d2).congr_deriv (by ring)
    have hcomm : deriv (fun s ↦ wx y s) t = deriv (fun z ↦ wt z t) y :=
      (deriv_x_dt_comm_local (hΔCD3.of_le (by decide)) y t).symm
    have hw := hWave y (uIcc_of_le hD.le ▸ hy) t ht
    change deriv (fun s ↦ wt y s) t = deriv (fun z ↦ wx z t) y at hw
    rw [dm.deriv, hcomm, hw]; ring
  have hIBP_en := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ hasDerivAt_fst_c1 (m := 1) hwxCD2 y t)
    (fun y _ ↦ hasDerivAt_fst_c1 (m := 1) hwtCD2 y t)
    (hwx'C.intervalIntegrable 0 D) (hwt'C.intervalIntegrable 0 D)
  have hIBP_wt := integral_pos_weighted_deriv_mul_self hD.le hwtC hwt'C
    (fun y ↦ hasDerivAt_fst_c1 (m := 1) hwtCD2 y t)
  have hIBP_wx := integral_pos_weighted_deriv_mul_self hD.le hwxC hwx'C
    (fun y ↦ hasDerivAt_fst_c1 (m := 1) hwxCD2 y t)
  have hDerivE : HasDerivAt E _ t := ((hd1.add hd2).const_mul (1 / 2)).add (hd3.const_mul δ)
  refine ⟨hDerivE.deriv ▸ hDerivE, ?_⟩
  rw [hDerivE.deriv, hd1Eq, hd2Eq, hd3Eq, hIBP_wt, hIBP_wx]
  have hSumIBP : (∫ y in (0 : ℝ)..D, wx y t * deriv (fun z ↦ wt z t) y) +
      (∫ y in (0 : ℝ)..D, deriv (fun z ↦ wx z t) y * wt y t) = wx D t * wt D t := by
    have h0 : wx 0 t = 0 := hNeu t ht
    rw [h0, zero_mul, sub_zero] at hIBP_en
    linarith
  have hSumEq : (1 / 2) * (2 * (∫ y in (0 : ℝ)..D, wx y t * deriv (fun z ↦ wt z t) y) +
      2 * (∫ y in (0 : ℝ)..D, deriv (fun z ↦ wx z t) y * wt y t)) = wx D t * wt D t := by
    linarith
  have hwtD : wt D t = xiTilde t - c₀ * wx D t := hBC_D t ht
  set p := wx D t
  have hQuad : -c₀ * p ^ 2 + xiTilde t * p + (δ * D / 2) * (p ^ 2 + (xiTilde t - c₀ * p) ^ 2) ≤
      (1 / (2 * c₀) + δ * D / 2) * xiTilde t ^ 2 := by
    have hδc : δ * D * (1 + c₀ ^ 2) ≤ c₀ := by
      have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < D * (1 + c₀ ^ 2))).mp hδ2
      linarith [show δ * (D * (1 + c₀ ^ 2)) = δ * D * (1 + c₀ ^ 2) by ring]
    have hδc0 : δ * D * c₀ ≤ 1 := by
      have h1 : c₀ ^ 2 ≤ 1 + c₀ ^ 2 := by linarith
      have h2 : δ * D * c₀ ^ 2 ≤ c₀ := by nlinarith [mul_nonneg hδ0 hD.le]
      have h3 : c₀ * (δ * D * c₀ - 1) ≤ 0 := by nlinarith
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h3 hc₀)
    have habs : (1 - δ * D * c₀) * p * xiTilde t ≤ |p| * |xiTilde t| := by
      have h1 : 1 - δ * D * c₀ ≤ 1 := by linarith [mul_nonneg (mul_nonneg hδ0 hD.le) hc₀.le]
      have h2 : 0 ≤ 1 - δ * D * c₀ := sub_nonneg.mpr hδc0
      calc
        (1 - δ * D * c₀) * p * xiTilde t ≤ |(1 - δ * D * c₀) * p * xiTilde t| := le_abs_self _
        _ = (1 - δ * D * c₀) * (|p| * |xiTilde t|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg h2, mul_assoc]
        _ ≤ 1 * (|p| * |xiTilde t|) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |p| * |xiTilde t| := one_mul _
    have hCS : |p| * |xiTilde t| ≤ (c₀ / 2) * p ^ 2 + (1 / (2 * c₀)) * xiTilde t ^ 2 := by
      have hsq : 0 ≤ (c₀ * |p| - |xiTilde t|) ^ 2 := sq_nonneg _
      have h2c : (c₀ * |p| - |xiTilde t|) ^ 2 =
          c₀ ^ 2 * p ^ 2 - 2 * c₀ * (|p| * |xiTilde t|) + xiTilde t ^ 2 := by
        rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
      have h2c' : 2 * c₀ * (|p| * |xiTilde t|) ≤ c₀ ^ 2 * p ^ 2 + xiTilde t ^ 2 := by linarith
      have hd := div_le_div_of_nonneg_right h2c' (by positivity : 0 ≤ 2 * c₀)
      have hL : 2 * c₀ * (|p| * |xiTilde t|) / (2 * c₀) = |p| * |xiTilde t| := by
        field_simp [hc₀.ne']
      have hR : (c₀ ^ 2 * p ^ 2 + xiTilde t ^ 2) / (2 * c₀) =
          (c₀ / 2) * p ^ 2 + (1 / (2 * c₀)) * xiTilde t ^ 2 := by
        field_simp [hc₀.ne']
      linarith
    nlinarith [sq_nonneg p]
  have hMain : wx D t * wt D t = -c₀ * p ^ 2 + xiTilde t * p := by rw [hwtD]; dsimp only [p]; ring
  rw [hSumEq, hMain, hwtD]
  linarith [hQuad]

/-! ### Section 2: Hurwitz 2×2 ODE Lyapunov Functional and Periodic-Orbit Bounds -/

/-- Exact 2×2 Hurwitz Lyapunov quadratic for $(\dot{Z} = D\eta, \dot{\eta} = c K H Z - c\eta)$
when $D > 0$, $c > 0$, $K > 0$, $H < 0$. -/
def hurwitzOdeV (D c K H Z η : ℝ) : ℝ :=
  (1 / 2) * ((-K * H) * Z ^ 2 + (D / c) * η ^ 2) +
    (c ^ 2 / (2 * D * (-D * K * H))) * (Z + (D / c) * η) ^ 2

theorem hurwitzOdeV_bounds {D c K H : ℝ} (hD : 0 < D) (hc : 0 < c) (hK : 0 < K) (hH : H < 0)
    (Z η : ℝ) :
    let m := min (-K * H / 2) (D / (2 * c))
    let M := max (-K * H / 2) (D / (2 * c)) +
      (c ^ 2 / (D * (-D * K * H))) * max 1 ((D / c) ^ 2)
    m * (Z ^ 2 + η ^ 2) ≤ hurwitzOdeV D c K H Z η ∧
      hurwitzOdeV D c K H Z η ≤ M * (Z ^ 2 + η ^ 2) := by
  have hKH : 0 < -K * H := mul_pos (neg_pos.mpr hH) hK |>.trans_eq (by ring)
  have hk1 : 0 < -D * K * H := by nlinarith
  have hε : 0 ≤ c ^ 2 / (2 * D * (-D * K * H)) := by positivity
  have hLo : min (-K * H / 2) (D / (2 * c)) * (Z ^ 2 + η ^ 2) ≤ hurwitzOdeV D c K H Z η := by
    dsimp only [hurwitzOdeV]
    have h1 : min (-K * H / 2) (D / (2 * c)) * Z ^ 2 ≤ (1 / 2) * ((-K * H) * Z ^ 2) :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg Z)).trans_eq (by ring)
    have h2 : min (-K * H / 2) (D / (2 * c)) * η ^ 2 ≤ (1 / 2) * ((D / c) * η ^ 2) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg η)).trans_eq (by ring)
    have h3 : 0 ≤ (c ^ 2 / (2 * D * (-D * K * H))) * (Z + (D / c) * η) ^ 2 := by positivity
    linarith
  have hHi : hurwitzOdeV D c K H Z η ≤
      (max (-K * H / 2) (D / (2 * c)) +
        (c ^ 2 / (D * (-D * K * H))) * max 1 ((D / c) ^ 2)) * (Z ^ 2 + η ^ 2) := by
    dsimp only [hurwitzOdeV]
    have hSq : (Z + (D / c) * η) ^ 2 ≤ 2 * (Z ^ 2 + (D / c) ^ 2 * η ^ 2) := by
      nlinarith [sq_nonneg (Z - (D / c) * η)]
    have hMx : Z ^ 2 + (D / c) ^ 2 * η ^ 2 ≤ max 1 ((D / c) ^ 2) * (Z ^ 2 + η ^ 2) := by
      nlinarith [le_max_left (1 : ℝ) ((D / c) ^ 2), le_max_right (1 : ℝ) ((D / c) ^ 2),
        sq_nonneg Z, sq_nonneg η]
    have hE : (c ^ 2 / (2 * D * (-D * K * H))) * (Z + (D / c) * η) ^ 2 ≤
        (c ^ 2 / (D * (-D * K * H))) * max 1 ((D / c) ^ 2) * (Z ^ 2 + η ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left
        (hSq.trans (mul_le_mul_of_nonneg_left hMx zero_le_two)) hε
      exact hmul.trans_eq (by ring)
    have h1 : (1 / 2) * ((-K * H) * Z ^ 2) ≤ max (-K * H / 2) (D / (2 * c)) * Z ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg Z)).trans_eq' (by ring)
    have h2 : (1 / 2) * ((D / c) * η ^ 2) ≤ max (-K * H / 2) (D / (2 * c)) * η ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η)).trans_eq' (by ring)
    linarith
  exact ⟨hLo, hHi⟩

theorem hasDerivAt_hurwitzOdeV {D c K H : ℝ} (hD : 0 < D) (hc : 0 < c) (hK : 0 < K)
    (hH : H < 0) {Z η rZ rη : ℝ → ℝ} {t : ℝ}
    (hZ : HasDerivAt Z (D * η t + rZ t) t)
    (hη : HasDerivAt η (c * K * H * Z t - c * η t + rη t) t) :
    let ε := c ^ 2 / (D * (-D * K * H))
    let gZ := (-K * H) * Z t + ε * (Z t + (D / c) * η t)
    let gη := (D / c) * η t + ε * (D / c) * (Z t + (D / c) * η t)
    HasDerivAt (fun s ↦ hurwitzOdeV D c K H (Z s) (η s))
      (-(D / 2) * η t ^ 2 - (c ^ 2 / (2 * D)) * Z t ^ 2 -
        (D * η t + c * Z t) ^ 2 / (2 * D) + gZ * rZ t + gη * rη t) t := by
  have hk1 : -D * K * H ≠ 0 := by
    have hKH : 0 < K * (-H) := mul_pos hK (neg_pos.mpr hH)
    have hpos : 0 < -D * K * H := by nlinarith
    exact hpos.ne'
  have hZ2 : HasDerivAt (fun s ↦ Z s ^ 2) (2 * Z t * (D * η t + rZ t)) t := by
    simpa only [sq, Pi.mul_def] using (hZ.mul hZ).congr_deriv (by ring)
  have hη2 : HasDerivAt (fun s ↦ η s ^ 2) (2 * η t * (c * K * H * Z t - c * η t + rη t)) t := by
    simpa only [sq, Pi.mul_def] using (hη.mul hη).congr_deriv (by ring)
  have hC : HasDerivAt (fun s ↦ (Z s + (D / c) * η s) ^ 2)
      (2 * (Z t + (D / c) * η t) *
        ((D * η t + rZ t) + (D / c) * (c * K * H * Z t - c * η t + rη t))) t := by
    have hs := hZ.add (hη.const_mul (D / c))
    simpa only [sq, Pi.mul_def, Pi.add_def] using
      (hs.mul hs).congr_deriv (by simp only [Pi.add_apply]; ring)
  refine (((((hZ2.const_mul (-K * H)).add (hη2.const_mul (D / c))).const_mul (1 / 2)).add
    (hC.const_mul (c ^ 2 / (2 * D * (-D * K * H))))).congr_deriv ?_)
  field_simp [hD.ne', hc.ne', hH.ne, hk1]; ring

theorem hurwitzOdeV_grad_le {D c K H : ℝ} (hD : 0 < D) (hc : 0 < c) (hK : 0 < K)
    (hH : H < 0) (Z η rZ rη : ℝ) :
    let ε := c ^ 2 / (D * (-D * K * H))
    let G := max (-K * H + ε) (ε * (D / c)) + max (ε * (D / c)) (D / c + ε * (D / c) ^ 2)
    let gZ := (-K * H) * Z + ε * (Z + (D / c) * η)
    let gη := (D / c) * η + ε * (D / c) * (Z + (D / c) * η)
    gZ * rZ + gη * rη ≤ G * (|Z| + |η|) * (|rZ| + |rη|) := by
  intro ε G gZ gη
  have hKH : 0 < -K * H := mul_pos (neg_pos.mpr hH) hK |>.trans_eq (by ring)
  have hk1 : 0 < -D * K * H := by nlinarith
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have h1 : |gZ| ≤ max (-K * H + ε) (ε * (D / c)) * (|Z| + |η|) := by
    have heq : gZ = (-K * H + ε) * Z + (ε * (D / c)) * η := by dsimp only [gZ]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (-K * H + ε) Z, abs_mul (ε * (D / c)) η,
      abs_of_nonneg (by positivity : 0 ≤ -K * H + ε),
      abs_of_nonneg (by positivity : 0 ≤ ε * (D / c))]
    have hm1 : (-K * H + ε) * |Z| ≤ max (-K * H + ε) (ε * (D / c)) * |Z| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hm2 : (ε * (D / c)) * |η| ≤ max (-K * H + ε) (ε * (D / c)) * |η| :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    linarith
  have h2 : |gη| ≤ max (ε * (D / c)) (D / c + ε * (D / c) ^ 2) * (|Z| + |η|) := by
    have heq : gη = (ε * (D / c)) * Z + (D / c + ε * (D / c) ^ 2) * η := by
      dsimp only [gη]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (ε * (D / c)) Z, abs_mul (D / c + ε * (D / c) ^ 2) η,
      abs_of_nonneg (by positivity : 0 ≤ ε * (D / c)),
      abs_of_nonneg (by positivity : 0 ≤ D / c + ε * (D / c) ^ 2)]
    have hm1 : (ε * (D / c)) * |Z| ≤ max (ε * (D / c)) (D / c + ε * (D / c) ^ 2) * |Z| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hm2 : (D / c + ε * (D / c) ^ 2) * |η| ≤
        max (ε * (D / c)) (D / c + ε * (D / c) ^ 2) * |η| :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    linarith
  calc
    gZ * rZ + gη * rη ≤ |gZ| * |rZ| + |gη| * |rη| :=
      add_le_add (le_abs_self _ |>.trans_eq (abs_mul _ _))
        (le_abs_self _ |>.trans_eq (abs_mul _ _))
    _ ≤ |gZ| * (|rZ| + |rη|) + |gη| * (|rZ| + |rη|) := add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _))
    _ = (|gZ| + |gη|) * (|rZ| + |rη|) := by ring
    _ ≤ (G * (|Z| + |η|)) * (|rZ| + |rη|) := by
      refine mul_le_mul_of_nonneg_right ((add_le_add h1 h2).trans_eq (by dsimp only [G]; ring))
        (by positivity)
    _ = G * (|Z| + |η|) * (|rZ| + |rη|) := by ring

/-- Uniform bounds on the periodic-orbit states $(\vartheta^\Pi, L^\Pi, \dot{\vartheta}^\Pi,
\dot{L}^\Pi)$ for large $\omega$. -/
theorem periodicOrbit_state_bounds_of_bounded {D a ω c c₀ K yStar thetaStar H Mξ : ℝ}
    (hD : 0 < D) (hc₀ : 0 < c₀) (hω : 0 < ω) (hMξ : 0 ≤ Mξ)
    {αPi : ℝ → ℝ → ℝ} {θPi ΘPi ξPi : ℝ → ℝ}
    (hGl : IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H αPi θPi ΘPi ξPi)
    (hαPer : ∀ x, Function.Periodic (αPi x) (ODE.ditherPeriod ω))
    (_hξPer : Function.Periodic ξPi (ODE.ditherPeriod ω))
    (hξBdd : ∀ t, |ξPi t| ≤ Mξ) (hϑBdd : ∀ t, |vartheta a ω thetaStar ΘPi t| ≤ Mξ) :
    let M_ζ := ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹
    let C_pi := max 1 (2 * D ^ 2 * (c₀ + 1) * M_ζ + D + 2 * D * M_ζ)
    ∀ t : ℝ,
      |vartheta a ω thetaStar ΘPi t| ≤ C_pi * Mξ ∧
      |backsteppingZ D c₀ (vartheta a ω thetaStar ΘPi)
          (fun x s ↦ deriv (alphaBar D a ω αPi x) s) t -
        vartheta a ω thetaStar ΘPi t| ≤ C_pi * Mξ ∧
      |∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t| ≤ C_pi * Mξ ∧
      |D * ξPi t - ∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t| ≤ C_pi * Mξ := by
  intro M_ζ C_pi t
  set T := ODE.ditherPeriod ω; have hT : 0 < T := ODE.ditherPeriod_pos hω
  let uPi : ℝ → ℝ → ℝ := fun x s ↦ deriv (alphaBar D a ω αPi x) s
  have hBar3 := contDiff_alphaBar_of_smooth (D := D) (a := a) (ω := ω) hGl.smooth_alpha
  have huPi2 := contDiff_dt_of_contDiff (m := 2) hBar3
  have hBarDx2 := contDiff_dx_of_contDiff (m := 2) hBar3
  have hBarWave : ∀ x ∈ Icc (0 : ℝ) D, ∀ s,
      deriv (fun r ↦ deriv (fun q ↦ alphaBar D a ω αPi x q) r) s =
        deriv (fun z ↦ deriv (fun w ↦ alphaBar D a ω αPi w s) z) x := fun x hx s ↦ by
    have heqT : (fun r ↦ deriv (fun q ↦ alphaBar D a ω αPi x q) r) =
        fun r ↦ deriv (fun q ↦ αPi x q) r - deriv (fun q ↦ trajectoryBeta D a ω x q) r :=
      funext fun r ↦ by
        have dB := hasDerivAt_trajectoryBeta_t D a ω x r
        have hd : HasDerivAt (fun q ↦ alphaBar D a ω αPi x q)
            (deriv (fun q ↦ αPi x q) r - deriv (fun q ↦ trajectoryBeta D a ω x q) r) r := by
          simpa only [alphaBar_apply, Pi.sub_def] using
            ((hasDerivAt_snd_c1 (m := 2) hGl.smooth_alpha x r).sub dB).congr_deriv
              (by rw [dB.deriv])
        exact hd.deriv
    have heqX : (fun z ↦ deriv (fun w ↦ alphaBar D a ω αPi w s) z) =
        fun z ↦ deriv (fun w ↦ αPi w s) z - deriv (fun w ↦ trajectoryBeta D a ω w s) z :=
      funext fun z ↦ by
        have dB := hasDerivAt_trajectoryBeta_x D a ω z s
        have hd : HasDerivAt (fun w ↦ alphaBar D a ω αPi w s)
            (deriv (fun w ↦ αPi w s) z - deriv (fun w ↦ trajectoryBeta D a ω w s) z) z := by
          simpa only [alphaBar_apply, Pi.sub_def] using
            ((hasDerivAt_fst_c1 (m := 2) hGl.smooth_alpha z s).sub dB).congr_deriv
              (by rw [dB.deriv])
        exact hd.deriv
    have hd1 : deriv (fun r ↦ deriv (fun q ↦ αPi x q) r -
          deriv (fun q ↦ trajectoryBeta D a ω x q) r) s =
        deriv (fun r ↦ deriv (fun q ↦ αPi x q) r) s - -ω ^ 2 * trajectoryBeta D a ω x s := by
      have dT := hasDerivAt_snd_c1 (m := 1) (contDiff_dt_of_contDiff (m := 2) hGl.smooth_alpha) x s
      have dB := hasDerivAt_trajectoryBeta_tt D a ω x s
      have hd : HasDerivAt (fun r ↦ deriv (fun q ↦ αPi x q) r -
            deriv (fun q ↦ trajectoryBeta D a ω x q) r)
          (deriv (fun r ↦ deriv (fun q ↦ αPi x q) r) s - -ω ^ 2 * trajectoryBeta D a ω x s) s := by
        simpa only [Pi.sub_def] using dT.sub dB
      exact hd.deriv
    have hd2 : deriv (fun z ↦ deriv (fun w ↦ αPi w s) z -
          deriv (fun w ↦ trajectoryBeta D a ω w s) z) x =
        deriv (fun z ↦ deriv (fun w ↦ αPi w s) z) x - -ω ^ 2 * trajectoryBeta D a ω x s := by
      have dX := hasDerivAt_fst_c1 (m := 1) (contDiff_dx_of_contDiff (m := 2) hGl.smooth_alpha) x s
      have dB := hasDerivAt_trajectoryBeta_xx D a ω x s
      have hd : HasDerivAt (fun z ↦ deriv (fun w ↦ αPi w s) z -
            deriv (fun w ↦ trajectoryBeta D a ω w s) z)
          (deriv (fun z ↦ deriv (fun w ↦ αPi w s) z) x - -ω ^ 2 * trajectoryBeta D a ω x s) x := by
        simpa only [Pi.sub_def] using dX.sub dB
      exact hd.deriv
    rw [heqT, heqX, hd1, hd2, hGl.wave_eq x hx s]
  have huPiWave : ∀ x ∈ Icc (0 : ℝ) D, ∀ s,
      deriv (fun r ↦ deriv (fun q ↦ uPi x q) r) s = deriv (fun z ↦ deriv (fun w ↦ uPi w s) z) x :=
    fun x hx s ↦ by
      have hfn1 : (fun z ↦ deriv (fun w ↦ uPi w s) z) =
          fun z ↦ deriv (fun r ↦ deriv (fun w ↦ alphaBar D a ω αPi w r) z) s :=
        funext fun z ↦ deriv_x_dt_comm_local (hBar3.of_le (by decide)) z s
      have hfn2 : (fun r ↦ deriv (fun z ↦ deriv (fun w ↦ alphaBar D a ω αPi w r) z) x) =
          fun r ↦ deriv (fun q ↦ uPi x q) r := funext fun r ↦ (hBarWave x hx r).symm
      have hcomm := deriv_x_dt_comm_local (hBarDx2.of_le (by decide)) x s
      change deriv (fun z ↦ deriv (fun r ↦ deriv (fun w ↦ alphaBar D a ω αPi w r) z) s) x =
        deriv (fun r ↦ deriv (fun z ↦ deriv (fun w ↦ alphaBar D a ω αPi w r) z) x) s at hcomm
      rw [hfn1, hcomm, hfn2]
  have huPiNeumann : ∀ s, deriv (fun z ↦ uPi z s) 0 = 0 := fun s ↦ by
    have hz : (fun r ↦ deriv (fun z ↦ alphaBar D a ω αPi z r) 0) = fun _ ↦ 0 := funext fun r ↦ by
      have hd := ((hasDerivAt_fst_c1 (m := 2) hGl.smooth_alpha 0 r).sub
        (hasDerivAt_trajectoryBeta_x D a ω 0 r)).deriv
      change deriv (fun z ↦ alphaBar D a ω αPi z r) 0 = _ at hd
      rw [hd, hGl.neumann_zero r]; simp
    have hcomm := deriv_x_dt_comm_local (hBar3.of_le (by decide)) 0 s
    change deriv (fun z ↦ deriv (fun r ↦ alphaBar D a ω αPi z r) s) 0 =
      deriv (fun r ↦ deriv (fun z ↦ alphaBar D a ω αPi z r) 0) s at hcomm
    rw [show (fun z ↦ uPi z s) = fun z ↦ deriv (fun r ↦ alphaBar D a ω αPi z r) s from rfl,
      hcomm, hz, deriv_const]
  have hDal := global_wave_eq_dalembert_of_neumann (D := D) huPi2 huPiWave huPiNeumann
  let ζ : ℝ → ℝ := fun s ↦ (1 / 2) * uPi 0 (s + D)
  have hζCD2 : ContDiff ℝ 2 ζ := by
    change ContDiff ℝ 2 fun s ↦ (1 / 2) * Function.uncurry uPi (0, s + D)
    exact contDiff_const.mul (huPi2.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const)))
  have hαBarPer (x : ℝ) : Function.Periodic (fun s ↦ alphaBar D a ω αPi x s) T := fun s ↦ by
    have hs : Real.sin (ω * (s + T)) = Real.sin (ω * s) := by
      rw [mul_add, ODE.mul_ditherPeriod hω.ne', Real.sin_add_two_pi]
    dsimp only; rw [alphaBar_apply, alphaBar_apply, hαPer x s, trajectoryBeta_apply,
      trajectoryBeta_apply, hs]
  have huPiPer (x : ℝ) : Function.Periodic (uPi x) T := fun s ↦ by
    dsimp only [uPi]; rw [← deriv_comp_add_const (fun r ↦ alphaBar D a ω αPi x r) T s]
    exact congrArg (deriv · s) (funext fun r ↦ hαBarPer x r)
  have hζPer : Function.Periodic ζ T := fun s ↦ by
    dsimp only [ζ]; rw [show s + T + D = s + D + T by ring, huPiPer 0 _]
  obtain ⟨_, hζBdd⟩ := periodic_abs_bdd hT hζCD2.continuous hζPer
  let ξB : ℝ →ᵇ ℝ := ofNormedAddCommGroup ξPi
    (continuous_iff_continuousAt.mpr fun s ↦ (hGl.filter_ode s).continuousAt) Mξ
    fun s ↦ by simpa only [Real.norm_eq_abs] using hξBdd s
  have hζDiff (s : ℝ) : (1 + c₀) * ζ s + (1 - c₀) * ζ (s - 2 * D) = ξB s := by
    have hDirU : uPi D s = splitFilterBoundaryControl D c₀ ξPi uPi s := by
      have heq : alphaBar D a ω αPi D = thetaHat D a ω θPi := funext fun r ↦ by
        rw [alphaBar_apply, hGl.dirichlet_D r, thetaHat_apply, perturbationSignal_def]
      dsimp only [uPi]; rw [heq]; exact (hGl.dot_thetaHat s).deriv
    have hDirDal : uPi D s = ζ s + ζ (s - 2 * D) := by
      have h := hDal D ⟨hD.le, le_rfl⟩ s; dsimp only [uPi, ζ] at h ⊢
      rwa [show s + D - D = s by ring, show s - D - D = s - 2 * D by ring] at h
    have hIntDt : (∫ y in (0 : ℝ)..D, deriv (fun r ↦ uPi y r) s) = ζ s - ζ (s - 2 * D) := by
      rw [intervalIntegral.integral_congr fun y hy ↦ by
        rw [show (fun r ↦ uPi y r) = fun r ↦ ζ (r + y - D) + ζ (r - y - D) from
          funext fun r ↦ hDal y (uIcc_of_le hD.le ▸ hy) r] ]
      exact (waveOpL_eq_backstepping_of_dalembert (c₀ := c₀) (D := D)
        (hζCD2.of_le (by decide)) s).2.1
    rw [splitFilterBoundaryControl_apply, hIntDt] at hDirU
    dsimp only [ξB, coe_ofNormedAddCommGroup]; linarith
  have hζEq (s : ℝ) : ζ s = periodicWaveZeta c₀ D ξB s :=
    periodicWaveZeta_unique hc₀ hζBdd hζDiff s
  have hζPt (s : ℝ) : |ζ s| ≤ M_ζ * Mξ := by
    rw [hζEq s]
    have h1 : |periodicWaveZeta c₀ D ξB s| ≤ ‖periodicWaveZeta c₀ D ξB‖ :=
      (periodicWaveZeta c₀ D ξB).norm_coe_le_norm s
    have h2 : ‖periodicWaveZeta c₀ D ξB‖ ≤ M_ζ * ‖ξB‖ := norm_periodicWaveZeta_le hc₀ D ξB
    have h3 : ‖ξB‖ ≤ Mξ := norm_ofNormedAddCommGroup_le _ hMξ _
    have hMζ0 : 0 ≤ M_ζ := by
      have hμ := sub_pos.mpr (abs_waveReflectionMu_lt_one hc₀); positivity
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hMζ0))
  have hWaveL : backsteppingZ D c₀ (vartheta a ω thetaStar ΘPi) uPi t -
      vartheta a ω thetaStar ΘPi t = waveOpL c₀ D (periodicWaveZeta c₀ D ξB) t := by
    have hc1 := (waveOpL_eq_backstepping_of_dalembert (c₀ := c₀) (D := D)
      (hζCD2.of_le (by decide)) t).2.2
    have hLCon := congrArg (waveOpL c₀ D · t) (funext fun s ↦ (hζEq s).symm)
    have hIC1 := intervalIntegral.integral_congr (a := 0) (b := D) (μ := volume) fun y hy ↦
      (hDal y (uIcc_of_le hD.le ▸ hy) t).symm
    have hIC2 : (∫ y in (0 : ℝ)..D, backsteppingG D y *
          deriv (fun s ↦ ζ (s + y - D) + ζ (s - y - D)) t) =
        ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ uPi y s) t :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [show (fun s ↦ ζ (s + y - D) + ζ (s - y - D)) = uPi y from
          funext fun s ↦ (hDal y (uIcc_of_le hD.le ▸ hy) s).symm]
    rw [backsteppingZ_apply, hLCon, ← hc1, hIC1, hIC2]; ring
  have hL : |backsteppingZ D c₀ (vartheta a ω thetaStar ΘPi) uPi t -
      vartheta a ω thetaStar ΘPi t| ≤ 2 * D ^ 2 * (c₀ + 1) * M_ζ * Mξ := by
    rw [hWaveL]
    refine (abs_waveOpL_le (M := M_ζ * Mξ) hc₀.le hD.le (fun s _ ↦ ?_)).trans_eq (by ring)
    rw [← hζEq s]; exact hζPt s
  have huInt : |∫ y in (0 : ℝ)..D, uPi y t| ≤ 2 * D * M_ζ * Mξ := by
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := D)
      (C := 2 * M_ζ * Mξ) (f := fun y ↦ uPi y t) fun y hy ↦ by
        dsimp only [uPi]
        rw [Real.norm_eq_abs, hDal y (uIcc_of_le hD.le ▸ Set.uIoc_subset_uIcc hy) t]
        exact (abs_add_le _ _).trans ((add_le_add (hζPt _) (hζPt _)).trans_eq (by ring))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hD] at hm; linarith
  have hdL : |D * ξPi t - ∫ y in (0 : ℝ)..D, uPi y t| ≤ (D + 2 * D * M_ζ) * Mξ := by
    have h1 : |D * ξPi t| ≤ D * Mξ := by
      rw [abs_mul, abs_of_pos hD]; exact mul_le_mul_of_nonneg_left (hξBdd t) hD.le
    exact (abs_sub _ _).trans ((add_le_add h1 huInt).trans_eq (by ring))
  have hMζ0 : 0 ≤ M_ζ := by have hμ := sub_pos.mpr (abs_waveReflectionMu_lt_one hc₀); positivity
  have hc1 : 1 ≤ C_pi := le_max_left _ _
  have hc2 : 2 * D ^ 2 * (c₀ + 1) * M_ζ ≤ C_pi :=
    (le_add_of_nonneg_right hD.le).trans
      ((le_add_of_nonneg_right (by positivity : 0 ≤ 2 * D * M_ζ)).trans (le_max_right _ _))
  have hc3 : 2 * D * M_ζ ≤ C_pi :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * D ^ 2 * (c₀ + 1) * M_ζ + D)).trans
      (le_max_right _ _)
  have hc4 : D + 2 * D * M_ζ ≤ C_pi :=
    ((le_add_of_nonneg_left (by positivity : 0 ≤ 2 * D ^ 2 * (c₀ + 1) * M_ζ)).trans_eq
      (by ring)).trans (le_max_right _ _)
  refine ⟨(hϑBdd t).trans (le_mul_of_one_le_left hMξ hc1),
    hL.trans (mul_le_mul_of_nonneg_right hc2 hMξ),
    huInt.trans (mul_le_mul_of_nonneg_right hc3 hMξ),
    hdL.trans (mul_le_mul_of_nonneg_right hc4 hMξ)⟩

/-- Boundary trace estimate: along any closed-loop split-filter trajectory and periodic orbit,
$|\theta(t) - \theta^\Pi(t)| \le C_\theta \sqrt{E_{\mathrm{pert}}(t)}$ for all $t \ge 0$. -/
theorem abs_theta_sub_thetaPi_le_const_mul_sqrt {D a ω c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (_hFreq : IsNonResonantFreq D ω)
    {α αPi : ℝ → ℝ → ℝ} {θ Θ ξ θPi ΘPi ξPi : ℝ → ℝ}
    (hCls : IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ)
    (hGlPi : IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H αPi θPi ΘPi ξPi)
    {t : ℝ} (ht : 0 ≤ t) :
    |θ t - θPi t| ≤ (1 / D + Real.sqrt D) *
      Real.sqrt (splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t) := by
  let Δ : ℝ → ℝ → ℝ := fun x s ↦ α x s - αPi x s
  have hΔCD3 : ContDiff ℝ 3 (Function.uncurry Δ) := hCls.smooth_alpha.sub hGlPi.smooth_alpha
  have hΔd : ∀ y, HasDerivAt (fun z ↦ Δ z t) (deriv (fun z ↦ Δ z t) y) y := fun y ↦
    hasDerivAt_fst_c1 (m := 2) hΔCD3 y t
  have hΔ'Cont : Continuous fun y ↦ deriv (fun z ↦ Δ z t) y :=
    (contDiff_dx_of_contDiff (m := 2) hΔCD3).continuous.comp (continuous_id.prodMk continuous_const)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := D)
    (u := fun y ↦ y) (u' := fun _ ↦ 1) (v := fun z ↦ Δ z t) (v' := fun z ↦ deriv (fun w ↦ Δ w t) z)
    (fun y _ ↦ hasDerivAt_id y) (fun y _ ↦ hΔd y)
    intervalIntegrable_const (hΔ'Cont.intervalIntegrable 0 D)
  have hΘInt : (∫ y in (0 : ℝ)..D, Δ y t) = Θ t - ΘPi t := by
    have hc1 : IntervalIntegrable (fun y ↦ α y t) volume 0 D :=
      (hCls.smooth_alpha.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable
        0 D
    have hc2 : IntervalIntegrable (fun y ↦ αPi y t) volume 0 D :=
      (hGlPi.smooth_alpha.continuous.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable 0 D
    rw [show (∫ y in (0 : ℝ)..D, Δ y t) = (∫ y in (0 : ℝ)..D, α y t) - ∫ y in (0 : ℝ)..D, αPi y t
        from intervalIntegral.integral_sub hc1 hc2,
      ← hCls.actuation.input_eq_integral t ht, ← hGlPi.input_eq_integral t]
  have hDir : Δ D t = θ t - θPi t := by
    dsimp only [Δ]; rw [hCls.actuation.dirichlet_D t ht, hGlPi.dirichlet_D t]
  simp only [one_mul, zero_mul, sub_zero] at hibp
  have hEq : D * (θ t - θPi t) =
      (Θ t - ΘPi t) + ∫ y in (0 : ℝ)..D, y * deriv (fun z ↦ Δ z t) y := by
    rw [← hDir, ← hΘInt]; linarith
  have hCS_y : (∫ y in (0 : ℝ)..D, y * deriv (fun z ↦ Δ z t) y) ^ 2 ≤
      D ^ 3 * ∫ y in (0 : ℝ)..D, deriv (fun z ↦ Δ z t) y ^ 2 := by
    have hhi : IntervalIntegrable (fun y ↦ (y * deriv (fun z ↦ Δ z t) y) ^ 2) volume 0 D :=
      ((continuous_id.mul hΔ'Cont).pow 2).intervalIntegrable 0 D
    have hm := sq_integral_le_mul_sq hD.le hhi
    have hpt : (∫ y in (0 : ℝ)..D, (y * deriv (fun z ↦ Δ z t) y) ^ 2) ≤
        D ^ 2 * ∫ y in (0 : ℝ)..D, deriv (fun z ↦ Δ z t) y ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hD.le hhi
        ((hΔ'Cont.pow 2).const_mul (D ^ 2) |>.intervalIntegrable 0 D) fun y hy ↦ ?_
      have hy2 : y ^ 2 ≤ D ^ 2 := by nlinarith [hy.1, hy.2]
      calc
        (y * deriv (fun z ↦ Δ z t) y) ^ 2 = y ^ 2 * deriv (fun z ↦ Δ z t) y ^ 2 := by ring
        _ ≤ D ^ 2 * deriv (fun z ↦ Δ z t) y ^ 2 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg _)
    have h1 := hm.trans (mul_le_mul_of_nonneg_left hpt (sub_nonneg.mpr hD.le))
    simpa [sub_zero, ← mul_assoc, show D * D ^ 2 = D ^ 3 by ring] using h1
  set E := splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t
  have hXnn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun z ↦ Δ z t) y ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  have hTnn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun s ↦ Δ y s) t ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  have hΘle : |Θ t - ΘPi t| ≤ Real.sqrt E := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt
      (by dsimp only [E, splitPerturbationEnergy]; linarith [sq_nonneg (ξ t - ξPi t)])
  have hXle : |∫ y in (0 : ℝ)..D, y * deriv (fun z ↦ Δ z t) y| ≤
      D * Real.sqrt D * Real.sqrt E := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    have hX : (∫ y in (0 : ℝ)..D, deriv (fun z ↦ Δ z t) y ^ 2) ≤ E := by
      dsimp only [E, splitPerturbationEnergy]
      linarith [sq_nonneg (Θ t - ΘPi t), sq_nonneg (ξ t - ξPi t)]
    have hsq : (∫ y in (0 : ℝ)..D, y * deriv (fun z ↦ Δ z t) y) ^ 2 ≤
        (D * Real.sqrt D) ^ 2 * E := by
      rw [mul_pow, Real.sq_sqrt hD.le, show D ^ 2 * D = D ^ 3 by ring]
      exact hCS_y.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
  have hDθ : D * |θ t - θPi t| ≤ (1 + D * Real.sqrt D) * Real.sqrt E := by
    have h1 : D * |θ t - θPi t| = |D * (θ t - θPi t)| := by rw [abs_mul, abs_of_pos hD]
    rw [h1, hEq]
    exact (abs_add_le _ _).trans ((add_le_add hΘle hXle).trans_eq (by ring))
  have hd := div_le_div_of_nonneg_right hDθ hD.le
  rw [mul_div_cancel_left₀ _ hD.ne'] at hd
  exact hd.trans_eq (by field_simp [hD.ne'])

end

end Papers.arxiv_2601_02607
