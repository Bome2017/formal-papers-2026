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

public import Papers.arxiv_2601_02607.Backstepping

import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Repaired Lyapunov Functional, Coercivity, and Norm Equivalence

Formalization under standard Lean axioms of the repaired Lyapunov functional and norm-equivalence
estimates in Section 3.1 (`\eqref{eq:35}`, `\eqref{eq:62}`, repaired `\eqref{eq:64}`,
`\eqref{eq:Z_bound}`, `\eqref{eq:V_ineq}`) of Muchave, Coutinho, Oliveira, and Krstić
(`arXiv:2601.02607v1`), *Extremum Seeking Control for Wave-PDE Actuation with Distributed
Effects*:
- `stateEnergyOmega` ($\Omega(t)$, `\eqref{eq:35}`), `lyapunovEnergyE` ($E(t)$ with domain-scaled
  weight $(y - 2D)$, repaired `\eqref{eq:64}`), `lyapunovV` ($V(t) = \frac{1}{2}Z(t)^2 + E(t)$,
  `\eqref{eq:62}`), and coercivity `lyapunovEnergyE_bounds` and
  `quarter_mul_norm_sq_le_lyapunovEnergyE`.
- Norm equivalence $\underline{M}\Omega(t) \le V(t) \le \overline{M}\Omega(t)$
  (`\eqref{eq:Z_bound}`, `\eqref{eq:V_ineq}`): `backsteppingZ_sq_le_const_mul_stateEnergyOmega`,
  `lyapunovV_le_const_mul_stateEnergyOmega`, and `const_mul_stateEnergyOmega_le_lyapunovV`.

## Main declarations

- `Papers.arxiv_2601_02607.stateEnergyOmega`, `Papers.arxiv_2601_02607.stateEnergyOmega_nonneg`:
  closed-loop distributed error energy $\Omega(t)$ (`\eqref{eq:35}`).
- `Papers.arxiv_2601_02607.lyapunovEnergyE`, `Papers.arxiv_2601_02607.lyapunovV`:
  repaired wave-PDE energy functional $E(t)$ and composite Lyapunov functional $V(t)$
  (`\eqref{eq:62}`, repaired `\eqref{eq:64}`).
- `Papers.arxiv_2601_02607.lyapunovEnergyE_bounds`,
  `Papers.arxiv_2601_02607.quarter_mul_norm_sq_le_lyapunovEnergyE`:
  coercivity and quadratic energy bounds on $[0, D]$.
- `Papers.arxiv_2601_02607.backsteppingZ_sq_le_const_mul_stateEnergyOmega`,
  `Papers.arxiv_2601_02607.lyapunovV_le_const_mul_stateEnergyOmega`,
  `Papers.arxiv_2601_02607.const_mul_stateEnergyOmega_le_lyapunovV`:
  norm equivalence $\underline{M}\Omega(t) \le V(t) \le \overline{M}\Omega(t)$
  (`\eqref{eq:Z_bound}`, `\eqref{eq:V_ineq}`).

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 3.1 (`\eqref{eq:35}`, `\eqref{eq:62}`, repaired `\eqref{eq:64}`, `\eqref{eq:Z_bound}`,
  `\eqref{eq:V_ineq}`).

## Formalization Notes

- Uses the repaired cross-term weight $(y - 2D)$ in `lyapunovEnergyE` (instead of $(y - 2)$ in
  `\eqref{eq:64}`) so that the $y = D$ dissipation rate is $-\frac{\delta D}{2}
  \partial_x w(D, t)^2 \le 0$ for all $D > 0$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

/-! ### Section 1: State Energy $\Omega(t)$ and Repaired Lyapunov Functional $V(t)$ -/

/-- State energy functional $\Omega(t) = |\vartheta(t)|^2 + \|\partial_x u(t)\|^2 +
\|\partial_t u(t)\|^2$ (`\eqref{eq:35}`). -/
def stateEnergyOmega (D : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (ϑ t) ^ 2 + (∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2) +
    (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2)

theorem stateEnergyOmega_def (D : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    stateEnergyOmega D ϑ u = fun t ↦
      (ϑ t) ^ 2 + (∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2) := by rfl

@[simp, grind =] theorem stateEnergyOmega_apply (D : ℝ) (ϑ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (t : ℝ) :
    stateEnergyOmega D ϑ u t =
      (ϑ t) ^ 2 + (∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2) := by rfl

/-- Non-negativity of `stateEnergyOmega D ϑ u t` whenever $D \ge 0$. -/
theorem stateEnergyOmega_nonneg {D : ℝ} (hD : 0 ≤ D) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ stateEnergyOmega D ϑ u t := by
  rw [stateEnergyOmega_apply]
  have h1 : 0 ≤ (ϑ t) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2 :=
    intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2 :=
    intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _
  linarith

/-- Repaired wave-PDE energy functional $E(t)$ with domain-scaled cross-term weight $(y - 2D)$
(repaired `\eqref{eq:64}`). -/
def lyapunovEnergyE (D δ : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((∫ y in (0 : ℝ)..D, deriv (fun z ↦ w z t) y ^ 2) +
    (∫ y in (0 : ℝ)..D, deriv (fun s ↦ w y s) t ^ 2)) +
    δ * ∫ y in (0 : ℝ)..D, (y - 2 * D) * deriv (fun z ↦ w z t) y * deriv (fun s ↦ w y s) t

theorem lyapunovEnergyE_def (D δ : ℝ) (w : ℝ → ℝ → ℝ) :
    lyapunovEnergyE D δ w = fun t ↦
      (1 / 2) * ((∫ y in (0 : ℝ)..D, deriv (fun z ↦ w z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ w y s) t ^ 2)) +
        δ * ∫ y in (0 : ℝ)..D, (y - 2 * D) * deriv (fun z ↦ w z t) y * deriv (fun s ↦ w y s) t :=
  by rfl

@[simp, grind =] theorem lyapunovEnergyE_apply (D δ : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapunovEnergyE D δ w t =
      (1 / 2) * ((∫ y in (0 : ℝ)..D, deriv (fun z ↦ w z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ w y s) t ^ 2)) +
        δ * ∫ y in (0 : ℝ)..D, (y - 2 * D) * deriv (fun z ↦ w z t) y * deriv (fun s ↦ w y s) t :=
  by rfl

/-- Composite Lyapunov functional $V(t) = \frac{1}{2} Z(t)^2 + E(t)$ (`\eqref{eq:62}`). -/
def lyapunovV (D c₀ KBar δ : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * backsteppingZ D c₀ ϑ u t ^ 2 +
    lyapunovEnergyE D δ (backsteppingW D c₀ KBar ϑ u) t

theorem lyapunovV_def (D c₀ KBar δ : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    lyapunovV D c₀ KBar δ ϑ u = fun t ↦
      (1 / 2) * backsteppingZ D c₀ ϑ u t ^ 2 +
        lyapunovEnergyE D δ (backsteppingW D c₀ KBar ϑ u) t := by rfl

@[simp, grind =] theorem lyapunovV_apply (D c₀ KBar δ : ℝ) (ϑ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapunovV D c₀ KBar δ ϑ u t =
      (1 / 2) * backsteppingZ D c₀ ϑ u t ^ 2 +
        lyapunovEnergyE D δ (backsteppingW D c₀ KBar ϑ u) t := by rfl

/-- Coercivity and upper bound for `lyapunovEnergyE` on $[0, D]$:
$$\left(\frac{1}{2} - \delta D\right)(\|\partial_x w(t)\|^2 + \|\partial_t w(t)\|^2) \le E(t)
\le \left(\frac{1}{2} + \delta D\right)(\|\partial_x w(t)\|^2 + \|\partial_t w(t)\|^2).$$ -/
theorem lyapunovEnergyE_bounds {D δ t : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ) {w : ℝ → ℝ → ℝ}
    (hContX : ContinuousOn (fun y ↦ deriv (fun z ↦ w z t) y) (Icc (0 : ℝ) D))
    (hContT : ContinuousOn (fun y ↦ deriv (fun s ↦ w y s) t) (Icc (0 : ℝ) D)) :
    ((1 / 2) - δ * D) * ((∫ y in (0 : ℝ)..D, deriv (fun z ↦ w z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ w y s) t ^ 2)) ≤
      lyapunovEnergyE D δ w t ∧
    lyapunovEnergyE D δ w t ≤
      ((1 / 2) + δ * D) * ((∫ y in (0 : ℝ)..D, deriv (fun z ↦ w z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ w y s) t ^ 2)) := by
  have huIcc : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le hD
  have hIntX2 : IntervalIntegrable (fun y ↦ deriv (fun z ↦ w z t) y ^ 2) volume 0 D :=
    (huIcc ▸ (hContX.pow 2)).intervalIntegrable
  have hIntT2 : IntervalIntegrable (fun y ↦ deriv (fun s ↦ w y s) t ^ 2) volume 0 D :=
    (huIcc ▸ (hContT.pow 2)).intervalIntegrable
  have hIntCross : IntervalIntegrable
      (fun y ↦ (y - 2 * D) * deriv (fun z ↦ w z t) y * deriv (fun s ↦ w y s) t) volume 0 D :=
    (huIcc ▸ (((continuousOn_id.sub continuousOn_const).mul hContX).mul hContT)).intervalIntegrable
  have hIntMaj := (hIntX2.add hIntT2).const_mul D
  have hPt : ∀ y ∈ Icc (0 : ℝ) D,
      |(y - 2 * D) * deriv (fun z ↦ w z t) y * deriv (fun s ↦ w y s) t| ≤
        D * (deriv (fun z ↦ w z t) y ^ 2 + deriv (fun s ↦ w y s) t ^ 2) := by
    intro y hy
    set a := deriv (fun z ↦ w z t) y
    set b := deriv (fun s ↦ w y s) t
    have hw : |y - 2 * D| ≤ 2 * D := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hab : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
      rw [abs_mul]; nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
    calc
      |(y - 2 * D) * a * b| = |y - 2 * D| * |a * b| := by rw [mul_assoc, abs_mul]
      _ ≤ (2 * D) * |a * b| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      _ = D * (2 * |a * b|) := by ring
      _ ≤ D * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left hab hD
  have hLower := intervalIntegral.integral_mono_on hD hIntMaj.neg hIntCross
    fun y hy ↦ neg_le_of_abs_le (hPt y hy)
  have hUpper := intervalIntegral.integral_mono_on hD hIntCross hIntMaj
    fun y hy ↦ le_of_abs_le (hPt y hy)
  have hMajEq : (∫ y in (0 : ℝ)..D,
      D * (deriv (fun z ↦ w z t) y ^ 2 + deriv (fun s ↦ w y s) t ^ 2)) =
      D * ((∫ y in (0 : ℝ)..D, deriv (fun z ↦ w z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ w y s) t ^ 2)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hIntX2 hIntT2]
  dsimp only [Pi.neg_apply] at hLower
  rw [intervalIntegral.integral_neg, hMajEq] at hLower
  rw [hMajEq] at hUpper
  rw [lyapunovEnergyE_apply]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For $0 < D$ and $0 \le \delta \le \frac{1}{4D}$, `lyapunovEnergyE` dominates
$\frac{1}{4}(\|\partial_x w(t)\|^2 + \|\partial_t w(t)\|^2)$. -/
theorem quarter_mul_norm_sq_le_lyapunovEnergyE {D δ t : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / (4 * D)) {w : ℝ → ℝ → ℝ}
    (hContX : ContinuousOn (fun y ↦ deriv (fun z ↦ w z t) y) (Icc (0 : ℝ) D))
    (hContT : ContinuousOn (fun y ↦ deriv (fun s ↦ w y s) t) (Icc (0 : ℝ) D)) :
    (1 / 4) * ((∫ y in (0 : ℝ)..D, deriv (fun z ↦ w z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ w y s) t ^ 2)) ≤
      lyapunovEnergyE D δ w t := by
  have hE := (lyapunovEnergyE_bounds hD.le hδ hContX hContT).1
  have hδD : δ * D ≤ 1 / 4 := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * D)).mp hδ1
    linarith [show δ * (4 * D) = 4 * (δ * D) by ring]
  have hXnn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun z ↦ w z t) y ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  have hTnn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun s ↦ w y s) t ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  nlinarith

/-! ### Section 2: Cauchy–Schwarz, Poincaré Inequality, and Norm Equivalence -/

private lemma integral_sq_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    0 ≤ ∫ y in a..b, f y ^ 2 :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

private lemma two_sq_add_le (A B : ℝ) : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by
  nlinarith [sq_nonneg (A - B)]

private lemma three_sq_add_le (A B C : ℝ) : (A + B + C) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + C ^ 2) := by
  nlinarith [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (B - C)]

private lemma div_sub_sq_le_of_six_sq {c₀ A B C p1 p2 p3 : ℝ} (h1c2 : 1 - c₀ ^ 2 ≠ 0)
    (hNum : (A + B + C) ^ 2 ≤ 6 * (p1 + c₀ ^ 2 * p2 + p3)) :
    ((A + B + C) / (1 - c₀ ^ 2)) ^ 2 ≤
      (6 / (1 - c₀ ^ 2) ^ 2) * p1 + (6 / (1 - c₀ ^ 2) ^ 2) * c₀ ^ 2 * p2 +
        (6 / (1 - c₀ ^ 2) ^ 2) * p3 := by
  rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero h1c2)]
  exact hNum.trans_eq (by field_simp [h1c2])

/-- Squared Cauchy–Schwarz inequality $(\int_a^b g)^2 \le (b - a) \int_a^b g^2$ via
`TauCeti.integral_le_sqrt_mul_sqrt_integral_sq`. -/
private theorem sq_integral_le_mul_integral_sq {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg2 : IntervalIntegrable (fun y ↦ g y ^ 2) volume a b) :
    (∫ y in a..b, g y) ^ 2 ≤ (b - a) * ∫ y in a..b, g y ^ 2 := by
  have hpos := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab hg2
  have hneg0 := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab
    (by simpa only [neg_sq] using hg2 : IntervalIntegrable (fun y ↦ (-g y) ^ 2) volume a b)
  simp only [intervalIntegral.integral_neg, neg_sq] at hneg0
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, hpos⟩) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (integral_sq_nonneg hab g)] at hsq

private lemma integral_sq_Icc_bounds {D y : ℝ} (hy : y ∈ Icc (0 : ℝ) D) {f : ℝ → ℝ}
    (hInt : IntervalIntegrable (fun z ↦ f z ^ 2) volume 0 D) :
    (∫ z in (0 : ℝ)..y, f z ^ 2) ≤ (∫ z in (0 : ℝ)..D, f z ^ 2) ∧
    (∫ z in y..D, f z ^ 2) ≤ (∫ z in (0 : ℝ)..D, f z ^ 2) := by
  have huIcc : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le (hy.1.trans hy.2)
  have hAdj := intervalIntegral.integral_add_adjacent_intervals
    (hInt.mono_set (uIcc_subset_uIcc_left (huIcc ▸ hy)))
    (hInt.mono_set (uIcc_subset_uIcc_right (huIcc ▸ hy)))
  have hL := integral_sq_nonneg hy.1 f; have hR := integral_sq_nonneg hy.2 f
  exact ⟨by linarith, by linarith⟩

/-- Pointwise quadratic majorant integration over $[0, D]$ without context blowup. -/
private theorem integral_lin_comb_sq_le {D c₁ c₂ c₃ : ℝ} (hD : 0 ≤ D)
    {f g h : ℝ → ℝ}
    (hfCont : ContinuousOn f (Icc (0 : ℝ) D))
    (hgCont : ContinuousOn g (Icc (0 : ℝ) D))
    (hhCont : ContinuousOn h (Icc (0 : ℝ) D))
    (hZ : ℝ)
    (hPt : ∀ y ∈ Icc (0 : ℝ) D, f y ^ 2 ≤ c₁ * g y ^ 2 + c₂ * h y ^ 2 + c₃ * hZ) :
    (∫ y in (0 : ℝ)..D, f y ^ 2) ≤
      c₁ * (∫ y in (0 : ℝ)..D, g y ^ 2) + c₂ * (∫ y in (0 : ℝ)..D, h y ^ 2) + D * c₃ * hZ := by
  have huIcc : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le hD
  have hIntF := (huIcc ▸ (hfCont.pow 2)).intervalIntegrable (μ := volume)
  have hIntG := (huIcc ▸ (hgCont.pow 2)).intervalIntegrable (μ := volume)
  have hIntH := (huIcc ▸ (hhCont.pow 2)).intervalIntegrable (μ := volume)
  have hIntC : IntervalIntegrable (fun _ : ℝ ↦ c₃ * hZ) volume 0 D := intervalIntegrable_const
  have hMono := intervalIntegral.integral_mono_on hD hIntF
    (((hIntG.const_mul c₁).add (hIntH.const_mul c₂)).add hIntC) hPt
  rw [intervalIntegral.integral_add ((hIntG.const_mul c₁).add (hIntH.const_mul c₂)) hIntC,
    intervalIntegral.integral_add (hIntG.const_mul c₁) (hIntH.const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hMono
  simp only [Pi.pow_apply] at hMono
  linarith [show D * (c₃ * hZ) = D * c₃ * hZ by ring]

/-- Poincaré inequality on $[0, D]$ for functions vanishing at $D$:
$\int_0^D f(y)^2\,dy \le D^2 \int_0^D f'(z)^2\,dz$. -/
private theorem integral_sq_le_sq_mul_integral_deriv_sq_of_eq_zero {D : ℝ} (hD : 0 ≤ D)
    {f f' : ℝ → ℝ}
    (hfDeriv : ∀ y ∈ Icc (0 : ℝ) D, HasDerivAt f (f' y) y)
    (hf'Cont : ContinuousOn f' (Icc (0 : ℝ) D)) (hfD : f D = 0) :
    ∫ y in (0 : ℝ)..D, f y ^ 2 ≤ D ^ 2 * ∫ z in (0 : ℝ)..D, f' z ^ 2 := by
  have huIcc : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le hD
  have hfCont : ContinuousOn f (Icc (0 : ℝ) D) := fun y hy ↦
    (hfDeriv y hy).continuousAt.continuousWithinAt
  have hIntF2 := (huIcc ▸ (hfCont.pow 2)).intervalIntegrable (μ := volume)
  have hIntF'2 := (huIcc ▸ (hf'Cont.pow 2)).intervalIntegrable (μ := volume)
  have hIntC : IntervalIntegrable (fun _ : ℝ ↦ D * ∫ z in (0 : ℝ)..D, f' z ^ 2) volume 0 D :=
    intervalIntegrable_const
  have hPt : ∀ y ∈ Icc (0 : ℝ) D, f y ^ 2 ≤ D * ∫ z in (0 : ℝ)..D, f' z ^ 2 := fun y hy ↦ by
    have hyIcc : [[y, D]] = Icc y D := uIcc_of_le hy.2
    have hSubIcc : Icc y D ⊆ Icc (0 : ℝ) D := Icc_subset_Icc_left hy.1
    have hFTC : ∫ z in y..D, f' z = -f y := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz ↦ hfDeriv z (hSubIcc (hyIcc ▸ hz)))
        (hyIcc ▸ (hf'Cont.mono hSubIcc)).intervalIntegrable, hfD, zero_sub]
    have hCS := sq_integral_le_mul_integral_sq hy.2
      (hyIcc ▸ ((hf'Cont.pow 2).mono hSubIcc)).intervalIntegrable
    rw [hFTC, neg_sq] at hCS
    exact hCS.trans (mul_le_mul (by linarith [hy.1]) (integral_sq_Icc_bounds hy hIntF'2).2
      (integral_sq_nonneg hy.2 f') hD)
  exact (intervalIntegral.integral_mono_on hD hIntF2 hIntC hPt).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring)

private lemma hasDerivAt_pair_left (y t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) y :=
  (hasDerivAt_id y).prodMk (hasDerivAt_const y t)

private lemma hasDerivAt_pair_right (y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (y, s)) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t y).prodMk (hasDerivAt_id t)

private lemma hasDerivAt_fst_of_contDiff1 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (y τ : ℝ) :
    HasDerivAt (fun z ↦ g z τ) (deriv (fun z ↦ g z τ) y) y :=
  (((hg.differentiable (by decide)).comp
    (differentiable_id.prodMk (differentiable_const τ))).differentiableAt).hasDerivAt

private lemma hasDerivAt_snd_of_contDiff1 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (y τ : ℝ) :
    HasDerivAt (fun r ↦ g y r) (deriv (fun r ↦ g y r) τ) τ :=
  (((hg.differentiable (by decide)).comp
    ((differentiable_const y).prodMk differentiable_id)).differentiableAt).hasDerivAt

private lemma contDiff_fderiv_dir {f : ℝ × ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1) f) (v : ℝ × ℝ) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ f p v) :=
  ((hf.fderiv_right (m := m) (by exact_mod_cast le_rfl)).clm_apply contDiff_const)

private lemma continuous_deriv_fst_of_contDiff2 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (t : ℝ) :
    Continuous fun y ↦ deriv (fun z ↦ g z t) y := by
  have heq : (fun y ↦ deriv (fun z ↦ g z t) y) =
      fun y ↦ fderiv ℝ (Function.uncurry g) (y, t) (1, 0) := funext fun y ↦ by
    change deriv (Function.uncurry g ∘ fun z ↦ (z, t)) y = _
    exact ((hg.differentiable (by decide) (y, t)).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_pair_left y t)).deriv
  rw [heq]; exact (contDiff_fderiv_dir (m := 1) hg (1, 0)).continuous.comp
    (continuous_id.prodMk continuous_const)

private lemma continuous_deriv_snd_of_contDiff2 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (t : ℝ) :
    Continuous fun y ↦ deriv (fun s ↦ g y s) t := by
  have heq : (fun y ↦ deriv (fun s ↦ g y s) t) =
      fun y ↦ fderiv ℝ (Function.uncurry g) (y, t) (0, 1) := funext fun y ↦ by
    change deriv (Function.uncurry g ∘ fun s ↦ (y, s)) t = _
    exact ((hg.differentiable (by decide) (y, t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pair_right y t)).deriv
  rw [heq]; exact (contDiff_fderiv_dir (m := 1) hg (0, 1)).continuous.comp
    (continuous_id.prodMk continuous_const)

/-- Spatial continuity of $\partial_x u(\cdot, t)$ and $\partial_t u(\cdot, t)$ for $C^2$ states. -/
private theorem continuous_deriv_u_x_and_t {u : ℝ → ℝ → ℝ}
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) :
    Continuous (fun y ↦ deriv (fun z ↦ u z t) y) ∧
    Continuous (fun y ↦ deriv (fun s ↦ u y s) t) :=
  ⟨continuous_deriv_fst_of_contDiff2 hSmooth t, continuous_deriv_snd_of_contDiff2 hSmooth t⟩

private lemma backsteppingG_bounds {D y : ℝ} (hy : y ∈ Icc (0 : ℝ) D) :
    0 ≤ backsteppingG D y ∧ backsteppingG D y ≤ D ^ 2 / 2 := by
  rw [backsteppingG_apply]
  have hy1 := hy.1; have hy2 := hy.2
  constructor <;> nlinarith [sq_nonneg y]

/-- Upper bound on $Z(t)^2$ in terms of $\Omega(t)$ (`\eqref{eq:Z_bound}`). -/
theorem backsteppingZ_sq_le_const_mul_stateEnergyOmega {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u)) :
    ∃ m > 0, ∀ t ≥ 0,
      backsteppingZ D c₀ ϑ u t ^ 2 ≤ m * stateEnergyOmega D ϑ u t := by
  rcases hParams with ⟨hD, hc₀, _, hK, _⟩
  set denom : ℝ := 1 - D ^ 2 * c₀ * KBar
  have hDenomPos : 0 < denom := by
    have hneg : D ^ 2 * c₀ * KBar < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hD) hc₀) hK
    dsimp only [denom]; linarith
  set C_t : ℝ := D ^ 5 * (1 / 2 + c₀ ^ 2) ^ 2
  set C_x : ℝ := D ^ 5 * c₀ ^ 2
  set m : ℝ := 3 * max 1 (max C_t C_x) / denom ^ 2
  refine ⟨m, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨huxCont, hutCont⟩ := continuous_deriv_u_x_and_t hSmooth t
  have huCont : Continuous fun y ↦ u y t :=
    hSmooth.continuous.comp (continuous_id.prodMk continuous_const)
  let tail : ℝ → ℝ := fun y ↦ ∫ z in y..D, deriv (fun w ↦ u w t) z
  have hFTC : ∀ y, tail y = u D t - u y t := fun y ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hasDerivAt_fst_of_contDiff1 (hSmooth.of_le (by decide)) z t)
      (huxCont.intervalIntegrable y D)
  have hTailEq : ∀ y, u y t =
      KBar * backsteppingZ D c₀ ϑ u t -
        c₀ * (∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t) - tail y := fun y ↦ by
    have hsub : u y t = u D t - tail y := by linarith [hFTC y]
    rw [hsub, hSys.dirichlet_D t ht, idealControlLaw_apply]
  have hTailCont : Continuous tail := by
    have hsub : tail = fun y ↦ u D t - u y t := funext hFTC
    rw [hsub]; exact continuous_const.sub huCont
  have hIntU : (∫ y in (0 : ℝ)..D, u y t) =
      D * KBar * backsteppingZ D c₀ ϑ u t -
        D * c₀ * (∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t) -
        ∫ y in (0 : ℝ)..D, tail y := by
    rw [show (fun y ↦ u y t) = fun y ↦
          (KBar * backsteppingZ D c₀ ϑ u t -
            c₀ * (∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t)) - tail y from funext hTailEq,
      intervalIntegral.integral_sub intervalIntegrable_const
        (hTailCont.intervalIntegrable 0 D), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  let wKernel : ℝ → ℝ := fun y ↦ backsteppingG D y - D ^ 2 * c₀ ^ 2
  have hGCont : Continuous (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
  have hAlg : denom * backsteppingZ D c₀ ϑ u t =
      ϑ t + (∫ y in (0 : ℝ)..D, wKernel y * deriv (fun s ↦ u y s) t) -
        D * c₀ * ∫ y in (0 : ℝ)..D, tail y := by
    have hKernelInt : (∫ y in (0 : ℝ)..D, wKernel y * deriv (fun s ↦ u y s) t) =
        (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t) -
          D ^ 2 * c₀ ^ 2 * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t := by
      rw [show (fun y ↦ wKernel y * deriv (fun s ↦ u y s) t) = fun y ↦
            backsteppingG D y * deriv (fun s ↦ u y s) t -
              (D ^ 2 * c₀ ^ 2) * deriv (fun s ↦ u y s) t from funext fun y ↦ by
            dsimp only [wKernel]; ring,
        intervalIntegral.integral_sub
          (f := fun y ↦ backsteppingG D y * deriv (fun s ↦ u y s) t)
          (g := fun y ↦ (D ^ 2 * c₀ ^ 2) * deriv (fun s ↦ u y s) t)
          ((hGCont.mul hutCont).intervalIntegrable 0 D)
          ((hutCont.const_mul _).intervalIntegrable 0 D),
        intervalIntegral.integral_const_mul]
    calc
      denom * backsteppingZ D c₀ ϑ u t =
          backsteppingZ D c₀ ϑ u t - D ^ 2 * c₀ * KBar * backsteppingZ D c₀ ϑ u t := by
        dsimp only [denom]; ring
      _ = (ϑ t - deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u y t) +
            ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t) -
          D ^ 2 * c₀ * KBar * backsteppingZ D c₀ ϑ u t := by rw [backsteppingZ_apply]
      _ = ϑ t + (∫ y in (0 : ℝ)..D, wKernel y * deriv (fun s ↦ u y s) t) -
            D * c₀ * ∫ y in (0 : ℝ)..D, tail y := by
        rw [deriv_backsteppingG_self, hIntU, hKernelInt]; ring
  have hKernelCont : Continuous wKernel := hGCont.sub continuous_const
  have hKernelUtCont : Continuous fun y ↦ wKernel y * deriv (fun s ↦ u y s) t :=
    hKernelCont.mul hutCont
  have hTerm1 : (∫ y in (0 : ℝ)..D, wKernel y * deriv (fun s ↦ u y s) t) ^ 2 ≤
      C_t * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2 := by
    have hCS := sq_integral_le_mul_integral_sq hD.le ((hKernelUtCont.pow 2).intervalIntegrable 0 D)
    rw [sub_zero] at hCS
    have hMono := integral_lin_comb_sq_le hD.le (h := fun _ ↦ (0 : ℝ))
      (c₁ := (D ^ 2 * (1 / 2 + c₀ ^ 2)) ^ 2) (c₂ := 0) (c₃ := 0)
      hKernelUtCont.continuousOn hutCont.continuousOn continuousOn_const 0 fun y hy ↦ by
        obtain ⟨_, hGD⟩ := backsteppingG_bounds hy
        have habs : |wKernel y| ≤ D ^ 2 * (1 / 2 + c₀ ^ 2) := by
          dsimp only [wKernel]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg D, sq_nonneg c₀]
        simp only [zero_mul, add_zero]; rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((sq_abs (wKernel y)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)
    simp only [zero_mul, add_zero] at hMono
    exact (hCS.trans (mul_le_mul_of_nonneg_left hMono hD.le)).trans_eq (by dsimp only [C_t]; ring)
  have hTerm2 : (D * c₀ * ∫ y in (0 : ℝ)..D, tail y) ^ 2 ≤
      C_x * ∫ z in (0 : ℝ)..D, deriv (fun w ↦ u w t) z ^ 2 := by
    have hCS1 := sq_integral_le_mul_integral_sq hD.le ((hTailCont.pow 2).intervalIntegrable 0 D)
    rw [sub_zero] at hCS1
    have hMono := integral_lin_comb_sq_le hD.le
      (g := fun _ ↦ (0 : ℝ)) (h := fun _ ↦ (0 : ℝ)) (c₁ := 0) (c₂ := 0) (c₃ := 1)
      hTailCont.continuousOn continuousOn_const continuousOn_const
      (D * ∫ z in (0 : ℝ)..D, deriv (fun w ↦ u w t) z ^ 2) fun y hy ↦ by
        simp only [zero_mul, zero_add, one_mul]
        exact (sq_integral_le_mul_integral_sq hy.2 ((huxCont.pow 2).intervalIntegrable y D)).trans
          (mul_le_mul (by linarith [hy.1])
            (integral_sq_Icc_bounds hy ((huxCont.pow 2).intervalIntegrable 0 D)).2
            (integral_sq_nonneg hy.2 _) hD.le)
    simp only [zero_mul, zero_add, mul_one] at hMono
    calc
      (D * c₀ * ∫ y in (0 : ℝ)..D, tail y) ^ 2 =
          D ^ 2 * c₀ ^ 2 * (∫ y in (0 : ℝ)..D, tail y) ^ 2 := by ring
      _ ≤ D ^ 2 * c₀ ^ 2 * (D * (D * (D * ∫ z in (0 : ℝ)..D, deriv (fun w ↦ u w t) z ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (hCS1.trans (mul_le_mul_of_nonneg_left hMono hD.le)) (by positivity)
      _ = C_x * ∫ z in (0 : ℝ)..D, deriv (fun w ↦ u w t) z ^ 2 := by dsimp only [C_x]; ring
  have h3sq : (denom * backsteppingZ D c₀ ϑ u t) ^ 2 ≤
      3 * ((ϑ t) ^ 2 + (∫ y in (0 : ℝ)..D, wKernel y * deriv (fun s ↦ u y s) t) ^ 2 +
        (D * c₀ * ∫ y in (0 : ℝ)..D, tail y) ^ 2) := by
    rw [hAlg, sub_eq_add_neg]
    simpa only [neg_sq] using three_sq_add_le (ϑ t)
      (∫ y in (0 : ℝ)..D, wKernel y * deriv (fun s ↦ u y s) t)
      (-(D * c₀ * ∫ y in (0 : ℝ)..D, tail y))
  have hIxNn := integral_sq_nonneg hD.le fun z ↦ deriv (fun w ↦ u w t) z
  have hItNn := integral_sq_nonneg hD.le fun y ↦ deriv (fun s ↦ u y s) t
  have hM1 : (1 : ℝ) ≤ max 1 (max C_t C_x) := le_max_left _ _
  have hMCt : C_t ≤ max 1 (max C_t C_x) := (le_max_left _ _).trans (le_max_right _ _)
  have hMCx : C_x ≤ max 1 (max C_t C_x) := (le_max_right _ _).trans (le_max_right _ _)
  have hDenomSq : 0 < denom ^ 2 := sq_pos_of_pos hDenomPos
  have hBound : denom ^ 2 * backsteppingZ D c₀ ϑ u t ^ 2 ≤
      3 * max 1 (max C_t C_x) * stateEnergyOmega D ϑ u t := by
    rw [stateEnergyOmega_apply]; nlinarith [sq_nonneg (ϑ t)]
  rw [← mul_div_cancel_left₀ (backsteppingZ D c₀ ϑ u t ^ 2) hDenomSq.ne']
  exact (div_le_div_of_nonneg_right hBound hDenomSq.le).trans_eq (by dsimp only [m]; ring)

/-- Uniform bounds on $|\gamma(y)|$ and $|\gamma'(y)|$ on $[0, D]$ for $D \ge 0$. -/
private theorem exists_bound_backsteppingGamma_on_Icc {D : ℝ} (hD : 0 ≤ D) (c₀ KBar : ℝ) :
    ∃ Cg > 0, ∃ Cgp > 0, ∀ y ∈ Icc (0 : ℝ) D,
      |backsteppingGamma D c₀ KBar y| ≤ Cg ∧
      |deriv (backsteppingGamma D c₀ KBar) y| ≤ Cgp := by
  have _ := hD
  have hContG : ContinuousOn (backsteppingGamma D c₀ KBar) (Icc (0 : ℝ) D) := fun y _ ↦
    (hasDerivAt_backsteppingGamma D c₀ KBar y).continuousAt.continuousWithinAt
  have hContGp : ContinuousOn (deriv (backsteppingGamma D c₀ KBar)) (Icc (0 : ℝ) D) := fun y _ ↦
    (hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).continuousAt.continuousWithinAt
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hContG
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hContGp
  refine ⟨max M1 1, by positivity, max M2 1, by positivity, fun y hy ↦ ?_⟩
  exact ⟨(Real.norm_eq_abs _ ▸ hM1 y hy).trans (le_max_left _ _),
    (Real.norm_eq_abs _ ▸ hM2 y hy).trans (le_max_left _ _)⟩

/-- Shared $L^2(0, D)$ bound for backstepping inverse derivative formulas
$f(y) = (g(y) + b(y) Z - c_0 (h(y) + e(y) Z)) / (1 - c_0^2)$. -/
private theorem backstepping_div_sq_integral_le {D c₀ Z Cb Ce : ℝ}
    (hD : 0 ≤ D) (h1c2 : 1 - c₀ ^ 2 ≠ 0) {f g h b e : ℝ → ℝ}
    (hfCont : ContinuousOn f (Icc (0 : ℝ) D))
    (hgCont : ContinuousOn g (Icc (0 : ℝ) D))
    (hhCont : ContinuousOn h (Icc (0 : ℝ) D))
    (hEq : ∀ y ∈ Icc (0 : ℝ) D, f y = (g y + b y * Z - c₀ * (h y + e y * Z)) / (1 - c₀ ^ 2))
    (hb : ∀ y ∈ Icc (0 : ℝ) D, b y ^ 2 ≤ Cb ^ 2)
    (he : ∀ y ∈ Icc (0 : ℝ) D, e y ^ 2 ≤ Ce ^ 2) :
    (∫ y in (0 : ℝ)..D, f y ^ 2) ≤
      (6 / (1 - c₀ ^ 2) ^ 2) * (∫ y in (0 : ℝ)..D, g y ^ 2) +
      (6 / (1 - c₀ ^ 2) ^ 2) * c₀ ^ 2 * (∫ y in (0 : ℝ)..D, h y ^ 2) +
      D * ((6 / (1 - c₀ ^ 2) ^ 2) * (Cb ^ 2 + c₀ ^ 2 * Ce ^ 2)) * Z ^ 2 := by
  refine integral_lin_comb_sq_le hD hfCont hgCont hhCont (Z ^ 2) fun y hy ↦ ?_
  rw [hEq y hy, sub_eq_add_neg]
  have h3 := three_sq_add_le (g y) (b y * Z) (-(c₀ * (h y + e y * Z)))
  have hB : (b y * Z) ^ 2 ≤ Cb ^ 2 * Z ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hb y hy) (sq_nonneg _)
  have hC : (-(c₀ * (h y + e y * Z))) ^ 2 ≤
      2 * c₀ ^ 2 * h y ^ 2 + 2 * c₀ ^ 2 * Ce ^ 2 * Z ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left (two_sq_add_le (h y) (e y * Z)) (sq_nonneg c₀)
    have hq : (e y * Z) ^ 2 ≤ Ce ^ 2 * Z ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (he y hy) (sq_nonneg _)
    have hq' := mul_le_mul_of_nonneg_left hq (sq_nonneg c₀)
    calc
      (-(c₀ * (h y + e y * Z))) ^ 2 = c₀ ^ 2 * (h y + e y * Z) ^ 2 := by rw [neg_sq, mul_pow]
      _ ≤ c₀ ^ 2 * (2 * (h y ^ 2 + (e y * Z) ^ 2)) := h2
      _ ≤ 2 * c₀ ^ 2 * h y ^ 2 + 2 * c₀ ^ 2 * Ce ^ 2 * Z ^ 2 := by
        linarith [show c₀ ^ 2 * (2 * (h y ^ 2 + (e y * Z) ^ 2)) =
            2 * c₀ ^ 2 * h y ^ 2 + 2 * (c₀ ^ 2 * (e y * Z) ^ 2) by ring,
          show c₀ ^ 2 * (Ce ^ 2 * Z ^ 2) = c₀ ^ 2 * Ce ^ 2 * Z ^ 2 by ring]
  have hNum : (g y + b y * Z + -(c₀ * (h y + e y * Z))) ^ 2 ≤
      6 * (g y ^ 2 + c₀ ^ 2 * h y ^ 2 + (Cb ^ 2 + c₀ ^ 2 * Ce ^ 2) * Z ^ 2) := by
    have hsum3 : (g y + b y * Z + -(c₀ * (h y + e y * Z))) ^ 2 ≤
        3 * (g y ^ 2 + Cb ^ 2 * Z ^ 2 +
          (2 * c₀ ^ 2 * h y ^ 2 + 2 * c₀ ^ 2 * Ce ^ 2 * Z ^ 2)) :=
      h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num : (0 : ℝ) ≤ 3))
    linarith [sq_nonneg (g y), sq_nonneg (Cb * Z),
      show (Cb * Z) ^ 2 = Cb ^ 2 * Z ^ 2 by ring,
      show 3 * (g y ^ 2 + Cb ^ 2 * Z ^ 2 +
          (2 * c₀ ^ 2 * h y ^ 2 + 2 * c₀ ^ 2 * Ce ^ 2 * Z ^ 2)) +
        3 * (g y ^ 2 + (Cb * Z) ^ 2) =
        6 * (g y ^ 2 + c₀ ^ 2 * h y ^ 2 + (Cb ^ 2 + c₀ ^ 2 * Ce ^ 2) * Z ^ 2) by ring]
  exact (div_sub_sq_le_of_six_sq h1c2 hNum).trans_eq (by ring)

/-- Continuity of $\partial_x w(\cdot, t)$ and $\partial_t w(\cdot, t)$ on $[0, D]$. -/
private theorem continuousOn_deriv_backsteppingW {D c₀ KBar : ℝ}
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn
      (fun y ↦ deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y) (Icc (0 : ℝ) D) ∧
    ContinuousOn
      (fun y ↦ deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t) (Icc (0 : ℝ) D) := by
  obtain ⟨huxCont, hutCont⟩ := continuous_deriv_u_x_and_t hSmooth t
  have hContG : ContinuousOn (backsteppingGamma D c₀ KBar) (Icc (0 : ℝ) D) := fun y _ ↦
    (hasDerivAt_backsteppingGamma D c₀ KBar y).continuousAt.continuousWithinAt
  have hContGp : ContinuousOn (deriv (backsteppingGamma D c₀ KBar)) (Icc (0 : ℝ) D) := fun y _ ↦
    (hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).continuousAt.continuousWithinAt
  refine ⟨?_, ?_⟩
  · have heq : (fun y ↦ deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y) =
        fun y ↦ deriv (fun z ↦ u z t) y -
          deriv (backsteppingGamma D c₀ KBar) y * backsteppingZ D c₀ ϑ u t +
          c₀ * deriv (fun s ↦ u y s) t :=
      funext fun y ↦ deriv_backsteppingW_x D c₀ KBar ϑ hSmooth y t
    rw [heq]
    exact (huxCont.continuousOn.sub (hContGp.mul continuousOn_const)).add
      (continuousOn_const.mul hutCont.continuousOn)
  · have heq : EqOn (fun y ↦ deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t)
        (fun y ↦ deriv (fun s ↦ u y s) t +
          (-D * KBar) * backsteppingGamma D c₀ KBar y * backsteppingZ D c₀ ϑ u t +
          c₀ * deriv (fun z ↦ u z t) y) (Icc (0 : ℝ) D) :=
      fun y hy ↦ deriv_backsteppingW_t hSys hSmooth hy ht
    exact ((hutCont.continuousOn.add
      ((continuousOn_const.mul hContG).mul continuousOn_const)).add
      (continuousOn_const.mul huxCont.continuousOn)).congr heq

/-- Upper bound of the Lyapunov norm equivalence $V(t) \le \overline{M} \Omega(t)$
(`\eqref{eq:V_ineq}`). -/
theorem lyapunovV_le_const_mul_stateEnergyOmega {D c₀ KBar δ : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar) (hδ : 0 ≤ δ)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u)) :
    ∃ MBar > 0, ∀ t ≥ 0,
      lyapunovV D c₀ KBar δ ϑ u t ≤ MBar * stateEnergyOmega D ϑ u t := by
  obtain ⟨m, hmPos, hmBound⟩ := backsteppingZ_sq_le_const_mul_stateEnergyOmega hParams hSys hSmooth
  have hD := hParams.1
  obtain ⟨Cg, _, Cgp, _, hGBound⟩ := exists_bound_backsteppingGamma_on_Icc hD.le c₀ KBar
  set lam : ℝ := -D * KBar
  set C_wx : ℝ := 3 * max (max 1 (c₀ ^ 2)) (D * Cgp ^ 2)
  set C_wt : ℝ := 3 * max (max 1 (c₀ ^ 2)) (D * lam ^ 2 * Cg ^ 2)
  set MBar : ℝ := (1 / 2) * m + (1 / 2 + δ * D) * (C_wx + C_wt) * (1 + m)
  refine ⟨MBar, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨huxCont, hutCont⟩ := continuous_deriv_u_x_and_t hSmooth t
  obtain ⟨hwxCont, hwtCont⟩ := continuousOn_deriv_backsteppingW hSys hSmooth ht
  have hEUpper := (lyapunovEnergyE_bounds hD.le hδ hwxCont hwtCont).2
  have hIxNn := integral_sq_nonneg hD.le fun z ↦ deriv (fun w ↦ u w t) z
  have hItNn := integral_sq_nonneg hD.le fun y ↦ deriv (fun s ↦ u y s) t
  have hZnn : 0 ≤ backsteppingZ D c₀ ϑ u t ^ 2 := sq_nonneg _
  have hWxInt := integral_lin_comb_sq_le hD.le (c₁ := 3) (c₂ := 3 * c₀ ^ 2) (c₃ := 3 * Cgp ^ 2)
    hwxCont huxCont.continuousOn hutCont.continuousOn (backsteppingZ D c₀ ϑ u t ^ 2) fun y hy ↦ by
      rw [deriv_backsteppingW_x D c₀ KBar ϑ hSmooth y t, sub_eq_add_neg]
      have hGp : deriv (backsteppingGamma D c₀ KBar) y ^ 2 ≤ Cgp ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGBound y hy).2 2
      have h3 := three_sq_add_le (deriv (fun z ↦ u z t) y)
        (-(deriv (backsteppingGamma D c₀ KBar) y * backsteppingZ D c₀ ϑ u t))
        (c₀ * deriv (fun s ↦ u y s) t)
      have hB : (-(deriv (backsteppingGamma D c₀ KBar) y * backsteppingZ D c₀ ϑ u t)) ^ 2 ≤
          Cgp ^ 2 * backsteppingZ D c₀ ϑ u t ^ 2 := by
        rw [neg_sq, mul_pow]; exact mul_le_mul_of_nonneg_right hGp (sq_nonneg _)
      linarith [show (c₀ * deriv (fun s ↦ u y s) t) ^ 2 =
        c₀ ^ 2 * deriv (fun s ↦ u y s) t ^ 2 by ring]
  have hWtInt := integral_lin_comb_sq_le hD.le
    (c₁ := 3) (c₂ := 3 * c₀ ^ 2) (c₃ := 3 * lam ^ 2 * Cg ^ 2)
    hwtCont hutCont.continuousOn huxCont.continuousOn (backsteppingZ D c₀ ϑ u t ^ 2) fun y hy ↦ by
      rw [deriv_backsteppingW_t hSys hSmooth hy ht]
      have hG : backsteppingGamma D c₀ KBar y ^ 2 ≤ Cg ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGBound y hy).1 2
      have h3 := three_sq_add_le (deriv (fun s ↦ u y s) t)
        (lam * backsteppingGamma D c₀ KBar y * backsteppingZ D c₀ ϑ u t)
        (c₀ * deriv (fun z ↦ u z t) y)
      have hB : (lam * backsteppingGamma D c₀ KBar y * backsteppingZ D c₀ ϑ u t) ^ 2 ≤
          lam ^ 2 * Cg ^ 2 * backsteppingZ D c₀ ϑ u t ^ 2 := by
        rw [show (lam * backsteppingGamma D c₀ KBar y * backsteppingZ D c₀ ϑ u t) ^ 2 =
          lam ^ 2 * backsteppingGamma D c₀ KBar y ^ 2 * backsteppingZ D c₀ ϑ u t ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (sq_nonneg _)) (sq_nonneg _)
      linarith [show (c₀ * deriv (fun z ↦ u z t) y) ^ 2 =
        c₀ ^ 2 * deriv (fun z ↦ u z t) y ^ 2 by ring]
  have hWxBound : (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) ≤
      C_wx * (stateEnergyOmega D ϑ u t + backsteppingZ D c₀ ϑ u t ^ 2) := by
    set M := max (max 1 (c₀ ^ 2)) (D * Cgp ^ 2)
    have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hMc : c₀ ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hMg : D * Cgp ^ 2 ≤ M := le_max_right _ _
    rw [stateEnergyOmega_apply]; dsimp only [C_wx]; nlinarith [sq_nonneg (ϑ t)]
  have hWtBound : (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2) ≤
      C_wt * (stateEnergyOmega D ϑ u t + backsteppingZ D c₀ ϑ u t ^ 2) := by
    set M := max (max 1 (c₀ ^ 2)) (D * lam ^ 2 * Cg ^ 2)
    have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hMc : c₀ ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hMg : D * lam ^ 2 * Cg ^ 2 ≤ M := le_max_right _ _
    rw [stateEnergyOmega_apply]; dsimp only [C_wt]; nlinarith [sq_nonneg (ϑ t)]
  have hZ := hmBound t ht
  have hSumW : (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) +
      (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2) ≤
      (C_wx + C_wt) * (1 + m) * stateEnergyOmega D ϑ u t := by
    have h1 := mul_le_mul_of_nonneg_left hZ (show 0 ≤ C_wx by positivity)
    have h2 := mul_le_mul_of_nonneg_left hZ (show 0 ≤ C_wt by positivity)
    linarith [show (C_wx + C_wt) * (1 + m) * stateEnergyOmega D ϑ u t =
      C_wx * stateEnergyOmega D ϑ u t + C_wx * (m * stateEnergyOmega D ϑ u t) +
      C_wt * stateEnergyOmega D ϑ u t + C_wt * (m * stateEnergyOmega D ϑ u t) by ring]
  have hE2 := mul_le_mul_of_nonneg_left hSumW (show 0 ≤ 1 / 2 + δ * D by positivity)
  rw [lyapunovV_apply]; dsimp only [MBar]
  linarith [show ((1 / 2) * m + (1 / 2 + δ * D) * (C_wx + C_wt) * (1 + m)) *
      stateEnergyOmega D ϑ u t = (1 / 2) * (m * stateEnergyOmega D ϑ u t) +
      (1 / 2 + δ * D) * ((C_wx + C_wt) * (1 + m) * stateEnergyOmega D ϑ u t) by ring]

/-- Lower bound of the Lyapunov norm equivalence $\underline{M} \Omega(t) \le V(t)$
(`\eqref{eq:V_ineq}`). -/
theorem const_mul_stateEnergyOmega_le_lyapunovV {D c₀ KBar δ : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / (4 * D))
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u)) :
    ∃ MUnder > 0, ∀ t ≥ 0,
      MUnder * stateEnergyOmega D ϑ u t ≤ lyapunovV D c₀ KBar δ ϑ u t := by
  rcases hParams with ⟨hD, hc₀, hc1, _, hDenom⟩
  have hcm1 : c₀ ≠ -1 := by linarith
  have h1c2 : 1 - c₀ ^ 2 ≠ 0 := fun h0 ↦ by
    rcases sq_eq_one_iff.mp (by linarith : c₀ ^ 2 = 1) with rfl | rfl
    · exact hc1 rfl
    · exact hcm1 rfl
  obtain ⟨Cg, _, Cgp, _, hGBound⟩ := exists_bound_backsteppingGamma_on_Icc hD.le c₀ KBar
  set lam : ℝ := -D * KBar
  set invDen : ℝ := 6 / (1 - c₀ ^ 2) ^ 2
  set C_u : ℝ := 2 * invDen * max (max 1 (c₀ ^ 2))
    (D * (lam ^ 2 * Cg ^ 2 + c₀ ^ 2 * Cgp ^ 2 + Cgp ^ 2 + c₀ ^ 2 * lam ^ 2 * Cg ^ 2))
  set C_wL2 : ℝ := 9 * max (D ^ 2) (max (D * Cg ^ 2) (c₀ ^ 2 * D ^ 2 * C_u))
  set C_th : ℝ := 9 * max 1 (max (D ^ 3 * c₀ ^ 2 * C_wL2) (D ^ 5 / 4 * C_u))
  set C_tot : ℝ := (C_th + C_u) * 4
  refine ⟨1 / C_tot, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨huxCont, hutCont⟩ := continuous_deriv_u_x_and_t hSmooth t
  obtain ⟨hwxCont, hwtCont⟩ := continuousOn_deriv_backsteppingW hSys hSmooth ht
  have hEQuarter := quarter_mul_norm_sq_le_lyapunovEnergyE hD hδ hδ1 hwxCont hwtCont
  have hWxNn := integral_sq_nonneg hD.le fun z ↦
    deriv (fun w ↦ backsteppingW D c₀ KBar ϑ u w t) z
  have hWtNn := integral_sq_nonneg hD.le fun y ↦
    deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t
  have hZnn : 0 ≤ backsteppingZ D c₀ ϑ u t ^ 2 := sq_nonneg _
  set W_energy : ℝ :=
    backsteppingZ D c₀ ϑ u t ^ 2 +
      (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) +
      (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2)
  have hWNn : 0 ≤ W_energy := by dsimp only [W_energy]; linarith
  have hWLe4V : W_energy ≤ 4 * lyapunovV D c₀ KBar δ ϑ u t := by
    rw [lyapunovV_apply]; dsimp only [W_energy]; linarith
  have hGsq : ∀ y ∈ Icc (0 : ℝ) D,
      ((-lam) * backsteppingGamma D c₀ KBar y) ^ 2 ≤ (-lam * Cg) ^ 2 := fun y hy ↦ by
    rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGBound y hy).1 2) (sq_nonneg _)
  have hGpsq : ∀ y ∈ Icc (0 : ℝ) D, deriv (backsteppingGamma D c₀ KBar) y ^ 2 ≤ Cgp ^ 2 :=
    fun y hy ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGBound y hy).2 2
  have hUtInt := backstepping_div_sq_integral_le hD.le h1c2
    (Z := backsteppingZ D c₀ ϑ u t) (Cb := -lam * Cg) (Ce := Cgp)
    hutCont.continuousOn hwtCont hwxCont
    (fun y hy ↦ by
      rw [deriv_u_t_eq_div_of_backsteppingW hc1 hcm1 hSys hSmooth hy ht]; dsimp only [lam]; ring)
    hGsq hGpsq
  have hUxInt := backstepping_div_sq_integral_le hD.le h1c2
    (Z := backsteppingZ D c₀ ϑ u t) (Cb := Cgp) (Ce := -lam * Cg)
    huxCont.continuousOn hwxCont hwtCont
    (fun y hy ↦ by
      rw [deriv_u_x_eq_div_of_backsteppingW hc1 hcm1 hSys hSmooth hy ht]; dsimp only [lam]; ring)
    hGpsq hGsq
  have hDerivSum : (∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2) +
      (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2) ≤ C_u * W_energy := by
    set M := max (max 1 (c₀ ^ 2))
      (D * (lam ^ 2 * Cg ^ 2 + c₀ ^ 2 * Cgp ^ 2 + Cgp ^ 2 + c₀ ^ 2 * lam ^ 2 * Cg ^ 2))
    have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hMc : c₀ ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hMg : D * (lam ^ 2 * Cg ^ 2 + c₀ ^ 2 * Cgp ^ 2 + Cgp ^ 2 + c₀ ^ 2 * lam ^ 2 * Cg ^ 2) ≤
        M := le_max_right _ _
    have ha : (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) ≤
        M * ∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hM1 hWxNn
    have hb := mul_le_mul_of_nonneg_right hMc hWxNn
    have hc : (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2) ≤
        M * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hM1 hWtNn
    have hd := mul_le_mul_of_nonneg_right hMc hWtNn
    have he := mul_le_mul_of_nonneg_right hMg hZnn
    have hZnnM : 0 ≤ M * backsteppingZ D c₀ ϑ u t ^ 2 := mul_nonneg (by positivity) hZnn
    have hsum :
        ((∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) +
          c₀ ^ 2 * (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2)) +
        ((∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2) +
          c₀ ^ 2 * (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2)) +
        (D * (lam ^ 2 * Cg ^ 2 + c₀ ^ 2 * Cgp ^ 2 + Cgp ^ 2 + c₀ ^ 2 * lam ^ 2 * Cg ^ 2)) *
          backsteppingZ D c₀ ϑ u t ^ 2 ≤ 2 * (M * W_energy) := by
      dsimp only [W_energy]
      linarith [show 2 * (M * (backsteppingZ D c₀ ϑ u t ^ 2 +
          (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) +
          (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2))) =
        M * backsteppingZ D c₀ ϑ u t ^ 2 + M * backsteppingZ D c₀ ϑ u t ^ 2 +
        (M * (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) +
          M * (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2)) +
        (M * (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2) +
          M * (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2)) by ring]
    have hAdd := add_le_add hUxInt hUtInt
    have hRHS :
        (6 / (1 - c₀ ^ 2) ^ 2 *
            (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) +
          6 / (1 - c₀ ^ 2) ^ 2 * c₀ ^ 2 *
            (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2) +
          D * (6 / (1 - c₀ ^ 2) ^ 2 * (Cgp ^ 2 + c₀ ^ 2 * (-lam * Cg) ^ 2)) *
            backsteppingZ D c₀ ϑ u t ^ 2) +
        (6 / (1 - c₀ ^ 2) ^ 2 *
            (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2) +
          6 / (1 - c₀ ^ 2) ^ 2 * c₀ ^ 2 *
            (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) +
          D * (6 / (1 - c₀ ^ 2) ^ 2 * ((-lam * Cg) ^ 2 + c₀ ^ 2 * Cgp ^ 2)) *
            backsteppingZ D c₀ ϑ u t ^ 2) ≤
        2 * invDen * (M * W_energy) := by
      calc
        _ = invDen *
            (((∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2) +
              c₀ ^ 2 *
                (∫ y in (0 : ℝ)..D, deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) y ^ 2)) +
            ((∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2) +
              c₀ ^ 2 *
                (∫ y in (0 : ℝ)..D, deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u y s) t ^ 2)) +
            (D * (lam ^ 2 * Cg ^ 2 + c₀ ^ 2 * Cgp ^ 2 + Cgp ^ 2 + c₀ ^ 2 * lam ^ 2 * Cg ^ 2)) *
              backsteppingZ D c₀ ϑ u t ^ 2) := by dsimp only [invDen]; ring
        _ ≤ invDen * (2 * (M * W_energy)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * invDen * (M * W_energy) := by ring
    dsimp only [C_u, M] at *
    linarith [show 2 * invDen * M * W_energy = 2 * invDen * (M * W_energy) by ring]
  have hItLeCu : (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2) ≤ C_u * W_energy := by
    have hIxNn := integral_sq_nonneg hD.le fun z ↦ deriv (fun w ↦ u w t) z; linarith
  have hDenom' : Real.exp ((-D * KBar) * D) +
      backsteppingR c₀ * Real.exp (-(-D * KBar) * D) ≠ 0 := by
    dsimp only [lam] at hDenom
    rw [← neg_mul] at hDenom
    exact hDenom
  have hWPoincare : (∫ y in (0 : ℝ)..D, backsteppingW D c₀ KBar ϑ u y t ^ 2) ≤
      D ^ 2 * ∫ z in (0 : ℝ)..D, deriv (fun ξ ↦ backsteppingW D c₀ KBar ϑ u ξ t) z ^ 2 :=
    integral_sq_le_sq_mul_integral_deriv_sq_of_eq_zero hD.le
      (fun y _ ↦ (hasDerivAt_backsteppingW_x D c₀ KBar ϑ hSmooth y t).congr_deriv
        (deriv_backsteppingW_x D c₀ KBar ϑ hSmooth y t).symm)
      hwxCont (backsteppingW_dirichlet_D hDenom' hSys ht)
  have huCont : Continuous fun y ↦ u y t :=
    hSmooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hwCont : Continuous fun y ↦ backsteppingW D c₀ KBar ϑ u y t :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_backsteppingW_x D c₀ KBar ϑ hSmooth y t).continuousAt
  have hUL2Int := integral_lin_comb_sq_le hD.le (h := fun _ ↦ (0 : ℝ)) (c₁ := 3) (c₂ := 0) (c₃ := 3)
    huCont.continuousOn hwCont.continuousOn continuousOn_const
    (Cg ^ 2 * backsteppingZ D c₀ ϑ u t ^ 2 +
      c₀ ^ 2 * D * ∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t ^ 2)
    fun y hy ↦ by
      rw [u_eq_of_backsteppingW D c₀ KBar ϑ u y t, sub_eq_add_neg]
      have hG : backsteppingGamma D c₀ KBar y ^ 2 ≤ Cg ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGBound y hy).1 2
      have h3 := three_sq_add_le (backsteppingW D c₀ KBar ϑ u y t)
        (backsteppingGamma D c₀ KBar y * backsteppingZ D c₀ ϑ u t)
        (-(c₀ * ∫ s in (0 : ℝ)..y, deriv (fun r ↦ u s r) t))
      have hB : (backsteppingGamma D c₀ KBar y * backsteppingZ D c₀ ϑ u t) ^ 2 ≤
          Cg ^ 2 * backsteppingZ D c₀ ϑ u t ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hG (sq_nonneg _)
      have hIntSq : (∫ s in (0 : ℝ)..y, deriv (fun r ↦ u s r) t) ^ 2 ≤
          D * ∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t ^ 2 :=
        (sq_integral_le_mul_integral_sq hy.1 ((hutCont.pow 2).intervalIntegrable 0 y)).trans
          (mul_le_mul (by linarith [hy.2])
            (integral_sq_Icc_bounds hy ((hutCont.pow 2).intervalIntegrable 0 D)).1
            (integral_sq_nonneg hy.1 _) hD.le)
      have hC : (-(c₀ * ∫ s in (0 : ℝ)..y, deriv (fun r ↦ u s r) t)) ^ 2 ≤
          c₀ ^ 2 * (D * ∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t ^ 2) := by
        rw [neg_sq, mul_pow]; exact mul_le_mul_of_nonneg_left hIntSq (sq_nonneg c₀)
      have hBC := add_le_add hB hC
      linarith [show 3 * (backsteppingW D c₀ KBar ϑ u y t ^ 2 +
          (backsteppingGamma D c₀ KBar y * backsteppingZ D c₀ ϑ u t) ^ 2 +
          (-(c₀ * ∫ s in (0 : ℝ)..y, deriv (fun r ↦ u s r) t)) ^ 2) =
        3 * backsteppingW D c₀ KBar ϑ u y t ^ 2 +
          3 * ((backsteppingGamma D c₀ KBar y * backsteppingZ D c₀ ϑ u t) ^ 2 +
            (-(c₀ * ∫ s in (0 : ℝ)..y, deriv (fun r ↦ u s r) t)) ^ 2) by ring,
        show c₀ ^ 2 * D * ∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t ^ 2 =
          c₀ ^ 2 * (D * ∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t ^ 2) by ring]
  have hUL2 : (∫ y in (0 : ℝ)..D, u y t ^ 2) ≤ C_wL2 * W_energy := by
    simp only [zero_mul, add_zero] at hUL2Int
    have h1 : (∫ y in (0 : ℝ)..D, backsteppingW D c₀ KBar ϑ u y t ^ 2) ≤ D ^ 2 * W_energy :=
      hWPoincare.trans (mul_le_mul_of_nonneg_left
        (by dsimp only [W_energy]; linarith) (sq_nonneg D))
    have h2 : D * Cg ^ 2 * backsteppingZ D c₀ ϑ u t ^ 2 ≤ (D * Cg ^ 2) * W_energy :=
      mul_le_mul_of_nonneg_left (by dsimp only [W_energy]; linarith) (by positivity)
    have h3 : c₀ ^ 2 * D ^ 2 * ∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t ^ 2 ≤
        (c₀ ^ 2 * D ^ 2 * C_u) * W_energy :=
      (mul_le_mul_of_nonneg_left hItLeCu (by positivity)).trans_eq (by ring)
    set M := max (D ^ 2) (max (D * Cg ^ 2) (c₀ ^ 2 * D ^ 2 * C_u))
    have ha := h1.trans (mul_le_mul_of_nonneg_right (show D ^ 2 ≤ M from le_max_left _ _) hWNn)
    have hb := h2.trans (mul_le_mul_of_nonneg_right
      (show D * Cg ^ 2 ≤ M from (le_max_left _ _).trans (le_max_right _ _)) hWNn)
    have hc := h3.trans (mul_le_mul_of_nonneg_right
      (show c₀ ^ 2 * D ^ 2 * C_u ≤ M from (le_max_right _ _).trans (le_max_right _ _)) hWNn)
    dsimp only [C_wL2]
    linarith [show 9 * M * W_energy =
          3 * (M * W_energy) + 3 * (M * W_energy) + 3 * (M * W_energy) by ring,
      show D * 3 * (Cg ^ 2 * backsteppingZ D c₀ ϑ u t ^ 2 +
        c₀ ^ 2 * D * ∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t ^ 2) =
        3 * (D * Cg ^ 2 * backsteppingZ D c₀ ϑ u t ^ 2) +
        3 * (c₀ ^ 2 * D ^ 2 * ∫ s in (0 : ℝ)..D, deriv (fun r ↦ u s r) t ^ 2) by ring]
  have hThetaBound : (ϑ t) ^ 2 ≤ C_th * W_energy := by
    have hVartheta := vartheta_eq_of_backsteppingZ D c₀ ϑ u t
    rw [deriv_backsteppingG_self] at hVartheta
    have h3sq : (ϑ t) ^ 2 ≤
        3 * (backsteppingZ D c₀ ϑ u t ^ 2 + D ^ 2 * c₀ ^ 2 * (∫ y in (0 : ℝ)..D, u y t) ^ 2 +
          (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t) ^ 2) := by
      rw [hVartheta, sub_eq_add_neg]
      simpa only [neg_sq, show (-D * c₀ * ∫ y in (0 : ℝ)..D, u y t) ^ 2 =
        D ^ 2 * c₀ ^ 2 * (∫ y in (0 : ℝ)..D, u y t) ^ 2 by ring] using
        three_sq_add_le (backsteppingZ D c₀ ϑ u t) (-D * c₀ * ∫ y in (0 : ℝ)..D, u y t)
          (-(∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t))
    have hCS_u := sq_integral_le_mul_integral_sq hD.le ((huCont.pow 2).intervalIntegrable 0 D)
    rw [sub_zero] at hCS_u
    have hGCont : Continuous (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
    have hGutCont : Continuous fun y ↦ backsteppingG D y * deriv (fun s ↦ u y s) t :=
      hGCont.mul hutCont
    have hCS_g := sq_integral_le_mul_integral_sq hD.le ((hGutCont.pow 2).intervalIntegrable 0 D)
    rw [sub_zero] at hCS_g
    have hGMono := integral_lin_comb_sq_le hD.le (h := fun _ ↦ (0 : ℝ))
      (c₁ := (D ^ 2 / 2) ^ 2) (c₂ := 0) (c₃ := 0)
      hGutCont.continuousOn hutCont.continuousOn continuousOn_const 0 fun y hy ↦ by
        obtain ⟨hG0, hGD⟩ := backsteppingG_bounds hy
        simp only [zero_mul, add_zero]; rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG0 hGD 2) (sq_nonneg _)
    simp only [zero_mul, add_zero, mul_zero] at hGMono
    have hTermU : D ^ 2 * c₀ ^ 2 * (∫ y in (0 : ℝ)..D, u y t) ^ 2 ≤
        (D ^ 3 * c₀ ^ 2 * C_wL2) * W_energy :=
      (mul_le_mul_of_nonneg_left (hCS_u.trans (mul_le_mul_of_nonneg_left hUL2 hD.le))
        (by positivity)).trans_eq (by ring)
    have hTermG : (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t) ^ 2 ≤
        (D ^ 5 / 4 * C_u) * W_energy :=
      (hCS_g.trans (mul_le_mul_of_nonneg_left
        (hGMono.trans (mul_le_mul_of_nonneg_left hItLeCu (by positivity))) hD.le)).trans_eq
        (by ring)
    set M := max 1 (max (D ^ 3 * c₀ ^ 2 * C_wL2) (D ^ 5 / 4 * C_u))
    have hb1 : backsteppingZ D c₀ ϑ u t ^ 2 ≤ M * W_energy :=
      (by dsimp only [W_energy]; linarith : backsteppingZ D c₀ ϑ u t ^ 2 ≤ W_energy).trans
        (by simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ M from le_max_left _ _) hWNn)
    have hb2 := hTermU.trans (mul_le_mul_of_nonneg_right
      (show D ^ 3 * c₀ ^ 2 * C_wL2 ≤ M from (le_max_left _ _).trans (le_max_right _ _)) hWNn)
    have hb3 := hTermG.trans (mul_le_mul_of_nonneg_right
      (show D ^ 5 / 4 * C_u ≤ M from (le_max_right _ _).trans (le_max_right _ _)) hWNn)
    have hSum3 : 3 * (backsteppingZ D c₀ ϑ u t ^ 2 +
          D ^ 2 * c₀ ^ 2 * (∫ y in (0 : ℝ)..D, u y t) ^ 2 +
          (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t) ^ 2) ≤
        9 * (M * W_energy) := by
      linarith [show 9 * (M * W_energy) = 3 * (M * W_energy + M * W_energy + M * W_energy) by ring]
    exact h3sq.trans (hSum3.trans_eq (by dsimp only [C_th]; ring))
  have hOmegaLe : stateEnergyOmega D ϑ u t ≤ C_tot * lyapunovV D c₀ KBar δ ϑ u t := by
    rw [stateEnergyOmega_apply]
    have hScale := mul_le_mul_of_nonneg_left hWLe4V (show 0 ≤ C_th + C_u by positivity)
    dsimp only [C_tot]
    linarith [show (C_th + C_u) * W_energy = C_th * W_energy + C_u * W_energy by ring,
      show (C_th + C_u) * 4 * lyapunovV D c₀ KBar δ ϑ u t =
        (C_th + C_u) * (4 * lyapunovV D c₀ KBar δ ϑ u t) by ring]
  rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < C_tot)]
  exact hOmegaLe

end

end Papers.arxiv_2601_02607
