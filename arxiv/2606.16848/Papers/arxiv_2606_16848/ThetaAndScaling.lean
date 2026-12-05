module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, "Exact solution of the
   Glauber-Ising model on the finite-length semi-open chain", arXiv:2606.16848 (v2),
   https://arxiv.org/abs/2606.16848, DOI: https://doi.org/10.3390/e28070771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CosineTheta
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi Theta Functions in Nome Parameterization and Modular Identities

This module bridges Mathlib's `jacobiTheta₂` and PaperLib's `Real.jacobiThetaSeries` and
`Real.jacobiTheta₂Cos` to the Abramowitz–Stegun nome conventions $\vartheta_2(z, q)$,
$\vartheta_3(z, q)$, and $\vartheta_4(z, q)$ used in Malte Henkel's *Exact solution of the
Glauber-Ising model on the finite-length semi-open chain* (`arXiv:2606.16848v2`).

## Main declarations

* `Papers.«arxiv-2606.16848».jacobiThetaThree`: $\vartheta_3(z, q) = 1 + 2 \sum_{k=1}^{\infty}
  q^{k^2} \cos(2 k z)$ (reusing `Real.jacobiThetaSeries q z`).
* `Papers.«arxiv-2606.16848».jacobiThetaFour`: $\vartheta_4(z, q) = \vartheta_3(z + \pi/2, q)$.
* `Papers.«arxiv-2606.16848».jacobiThetaTwo`: $\vartheta_2(z, q) = \sum_{n \in \mathbb{Z}}
  q^{(n + 1/2)^2} \cos((2n + 1) z)$.
* `Papers.«arxiv-2606.16848».jacobiThetaThreeComplex`: complex extension
  $\vartheta_3(z, e^{i \pi \tau}) = \mathrm{jacobiTheta}_2(z / \pi, \tau)$.
* `Papers.«arxiv-2606.16848».jacobiThetaThreeComplex_modular`: Jacobi imaginary transformation
  $\vartheta_3(\pi u, e^{-\pi t}) = t^{-1/2} \exp(-\pi u^2 / t)
  \vartheta_3(i \pi u / t, e^{-\pi / t})$ for $t > 0$.
* `Papers.«arxiv-2606.16848».integral_jacobiThetaThree_modular`: corrected modular integral
  identity for $\int_0^{x/y} \vartheta_3(\frac{\pi}{2} u, e^{-\pi^2 / (4 y^2)})\,\mathrm{d}u$.
* `Papers.«arxiv-2606.16848».integral_jacobiThetaThree_eq_sub_integral_jacobiThetaTwo`:
  corrected integral identity relating $\vartheta_3$ and $\vartheta_2$ in Equation (2.6).

## Source correspondence

* Equation (2.6), lines 354–360 (`Glauber-semiouvert.tex`): $\vartheta_3$ to $\vartheta_2$
  integral identity.
* Equation (2.3.4), lines 530–533 (`Glauber-semiouvert.tex`): modular integral identity.
* Equation (2.3.5), lines 535–538 (`Glauber-semiouvert.tex`): Jacobi imaginary transformation.
* Equation (3.8), lines 634–636 (`Glauber-semiouvert.tex`): $\vartheta_4(z, q)$ shift relation.

## Formalization notes

1. In Equations (2.6) and (2.2.7b) (lines 358 and 439 of `Glauber-semiouvert.tex`), the integral
   term carries a prefactor $-\frac{2}{\pi} \int_0^{|x|/N} \mathrm{d}v\, \vartheta_2(\pi v,
   e^{-4\pi^2 t/N^2})$, whereas exact Fourier-series integration of $\vartheta_3(\frac{\pi}{2}(u +
   y), e^{-\pi^2 s})$ yields $-2 \int_0^y \mathrm{d}v\, \vartheta_2(\pi v, e^{-4\pi^2 s})$. See
   `erratum_eq_2_6_counterexample` in `Papers/arxiv-2606.16848/ErrataCounterexamples.lean`.
2. In Equation (2.3.4) (line 532 of `Glauber-semiouvert.tex`), the right-hand side writes
   $\frac{2y}{\sqrt{\pi}} \int_0^{x/y} \mathrm{d}u\, e^{-y u^2 / 2} \vartheta_3(i u y,
   e^{-4 y^2})$, whereas exact application of Equation (2.3.5) yields
   $\frac{2y}{\sqrt{\pi}} \int_0^{x/y} \mathrm{d}u\, e^{-y^2 u^2} \vartheta_3(2 i u y^2,
   e^{-4 y^2})$. See `erratum_eq_2_3_4_counterexample` and `## Formalization Notes` in
   `Papers/arxiv-2606.16848/README.md`.
-/

public section

open Complex Real MeasureTheory Set Filter Topology
open scoped Real Interval

namespace Papers.arxiv_2606_16848

/-- The Jacobi theta function $\vartheta_3(z, q) = 1 + 2 \sum_{k=1}^{\infty} q^{k^2} \cos(2 k z)$
in Abramowitz–Stegun nome parameterization, defined via `Real.jacobiThetaSeries`. -/
@[expose] noncomputable def jacobiThetaThree (z q : ℝ) : ℝ :=
  Real.jacobiThetaSeries q z

/-- Definitional unfolding of `jacobiThetaThree`. -/
lemma jacobiThetaThree_def (z q : ℝ) :
    jacobiThetaThree z q = Real.jacobiThetaSeries q z := rfl

/-- Series expansion $\vartheta_3(z, q) = 1 + 2 \sum_{n=0}^{\infty} q^{(n+1)^2} \cos(2(n+1)z)$. -/
theorem jacobiThetaThree_eq_one_add_two_mul_tsum (z q : ℝ) :
    jacobiThetaThree z q =
      1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * z) :=
  Real.jacobiThetaSeries_def q z

/-- Bridge between $\vartheta_3(\pi Y, e^{-\pi X})$ and `Real.jacobiTheta₂Cos X Y` for $X > 0$. -/
theorem jacobiThetaThree_exp_neg_pi_mul_eq_jacobiTheta₂Cos {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiThetaThree (Real.pi * Y) (Real.exp (-Real.pi * X)) = Real.jacobiTheta₂Cos X Y := by
  rw [jacobiThetaThree_eq_one_add_two_mul_tsum, Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hX Y]
  congr 2
  refine tsum_congr fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; ring

/-- Bridge between $\vartheta_3(\frac{\pi}{2} u, e^{-\pi^2 s})$ and
`Real.jacobiTheta₂Cos (Real.pi * s) (u / 2)` for $s > 0$. -/
theorem jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos {s : ℝ} (hs : 0 < s) (u : ℝ) :
    jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * s)) =
      Real.jacobiTheta₂Cos (Real.pi * s) (u / 2) := by
  have hpi : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  rw [show Real.pi / 2 * u = Real.pi * (u / 2) by ring,
    show -Real.pi ^ 2 * s = -Real.pi * (Real.pi * s) by ring]
  exact jacobiThetaThree_exp_neg_pi_mul_eq_jacobiTheta₂Cos hpi (u / 2)

/-- Continuity of `Real.jacobiTheta₂Cos X` for $X > 0$. -/
theorem continuous_jacobiTheta₂Cos {X : ℝ} (hX : 0 < X) :
    Continuous (Real.jacobiTheta₂Cos X) := by
  have hc : Continuous fun Y : ℂ ↦ jacobiTheta₂ Y (Complex.I * (X : ℂ)) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (differentiableAt_jacobiTheta₂_fst z (by simpa using hX)).continuousAt
  have h1 : Continuous fun Y : ℝ ↦ (jacobiTheta₂ (Y : ℂ) (Complex.I * (X : ℂ))).re :=
    Complex.continuous_re.comp (hc.comp Complex.continuous_ofReal)
  refine h1.congr fun Y ↦ ?_
  rw [← Real.ofReal_jacobiTheta₂Cos hX Y, Complex.ofReal_re]

/-- Continuity of $z \mapsto \vartheta_3(z, e^{-\pi X})$ for $X > 0$. -/
theorem continuous_jacobiThetaThree_exp_neg_pi_mul {X : ℝ} (hX : 0 < X) :
    Continuous fun z : ℝ ↦ jacobiThetaThree z (Real.exp (-Real.pi * X)) := by
  have hc := (continuous_jacobiTheta₂Cos hX).comp (continuous_id.div_const Real.pi)
  refine hc.congr fun z ↦ ?_
  have h := jacobiThetaThree_exp_neg_pi_mul_eq_jacobiTheta₂Cos hX (z / Real.pi)
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  exact h.symm

/-- Evenness $\vartheta_3(-z, q) = \vartheta_3(z, q)$. -/
@[simp]
theorem jacobiThetaThree_neg_left (z q : ℝ) :
    jacobiThetaThree (-z) q = jacobiThetaThree z q := by
  simp only [jacobiThetaThree_eq_one_add_two_mul_tsum, mul_neg, Real.cos_neg]

/-- Periodicity $\vartheta_3(z + \pi, q) = \vartheta_3(z, q)$. -/
@[simp]
theorem jacobiThetaThree_add_pi (z q : ℝ) :
    jacobiThetaThree (z + Real.pi) q = jacobiThetaThree z q := by
  simp only [jacobiThetaThree_eq_one_add_two_mul_tsum]
  congr 2
  refine tsum_congr fun n ↦ ?_
  congr 1
  have h : 2 * ((n + 1 : ℕ) : ℝ) * (z + Real.pi) =
      2 * ((n + 1 : ℕ) : ℝ) * z + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi]

/-- Value at $z = 0$ for exponential nome $q = e^{-\pi X}$ ($X > 0$):
$\vartheta_3(0, e^{-\pi X}) = \vartheta_3(X)$. -/
theorem jacobiThetaThree_zero_exp_neg_pi_mul {X : ℝ} (hX : 0 < X) :
    jacobiThetaThree 0 (Real.exp (-Real.pi * X)) = Real.jacobiTheta₃ X := by
  have h := jacobiThetaThree_exp_neg_pi_mul_eq_jacobiTheta₂Cos hX 0
  simpa using h

/-- The Jacobi theta function $\vartheta_4(z, q) = \vartheta_3(z + \pi / 2, q)$
(Abramowitz–Stegun (16.27.4)). -/
@[expose] noncomputable def jacobiThetaFour (z q : ℝ) : ℝ :=
  jacobiThetaThree (z + Real.pi / 2) q

/-- Definitional unfolding of `jacobiThetaFour`. -/
lemma jacobiThetaFour_def (z q : ℝ) :
    jacobiThetaFour z q = jacobiThetaThree (z + Real.pi / 2) q := rfl

/-- Alternating series representation
$\vartheta_4(z, q) = 1 + 2 \sum_{n=0}^{\infty} (-1)^{n+1} q^{(n+1)^2} \cos(2(n+1)z)$. -/
theorem jacobiThetaFour_eq_one_add_two_mul_tsum (z q : ℝ) :
    jacobiThetaFour z q =
      1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2) *
        Real.cos (2 * ((n + 1 : ℕ) : ℝ) * z) := by
  rw [jacobiThetaFour_def, jacobiThetaThree_eq_one_add_two_mul_tsum]
  congr 2
  refine tsum_congr fun n ↦ ?_
  have h : 2 * ((n + 1 : ℕ) : ℝ) * (z + Real.pi / 2) =
      2 * ((n + 1 : ℕ) : ℝ) * z + ((n + 1 : ℕ) : ℝ) * Real.pi := by ring
  rw [h, Real.cos_add_nat_mul_pi]
  ring

/-- Reflection shift $\vartheta_3(\frac{\pi}{2} - z, q) = \vartheta_4(z, q)$ used in Equation
(3.8). -/
theorem jacobiThetaThree_half_pi_sub (z q : ℝ) :
    jacobiThetaThree (Real.pi / 2 - z) q = jacobiThetaFour z q := by
  rw [← jacobiThetaThree_neg_left, show -(Real.pi / 2 - z) = z + Real.pi / 2 - Real.pi by ring,
    ← jacobiThetaThree_add_pi (z + Real.pi / 2 - Real.pi) q, jacobiThetaFour_def]
  congr 1
  ring

/-- Substitution identity $\vartheta_3(\frac{\pi}{2}(1 - w), q) = \vartheta_4(\frac{\pi}{2} w, q)$
for Equation (3.8). -/
theorem jacobiThetaThree_half_pi_mul_one_sub (w q : ℝ) :
    jacobiThetaThree (Real.pi / 2 * (1 - w)) q = jacobiThetaFour (Real.pi / 2 * w) q := by
  rw [show Real.pi / 2 * (1 - w) = Real.pi / 2 - Real.pi / 2 * w by ring]
  exact jacobiThetaThree_half_pi_sub (Real.pi / 2 * w) q

/-- The Jacobi theta function $\vartheta_2(z, q) = \sum_{n \in \mathbb{Z}} q^{(n + 1/2)^2}
\cos((2n + 1)z)$ for $q > 0$ (Abramowitz–Stegun (16.27.2)). -/
@[expose] noncomputable def jacobiThetaTwo (z q : ℝ) : ℝ :=
  ∑' n : ℤ, q ^ (((n : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (n : ℝ) + 1) * z)

/-- Definitional unfolding of `jacobiThetaTwo`. -/
lemma jacobiThetaTwo_def (z q : ℝ) :
    jacobiThetaTwo z q =
      ∑' n : ℤ, q ^ (((n : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (n : ℝ) + 1) * z) := rfl

private lemma summable_rpow_half_sq_nat {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Summable fun n : ℕ ↦ q ^ (((n : ℝ) + 1 / 2) ^ 2) := by
  refine (summable_geometric_of_lt_one hq₀.le hq₁).of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg hq₀.le _) fun n ↦ ?_
  rw [← Real.rpow_natCast q n]
  have hge : (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁.le hge

/-- One-sided cosine series $\vartheta_2(z, q) = 2 \sum_{n=0}^{\infty} q^{(n + 1/2)^2}
\cos((2n + 1)z)$ for $0 < q < 1$. -/
theorem jacobiThetaTwo_eq_two_mul_tsum_nat {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (z : ℝ) :
    jacobiThetaTwo z q =
      2 * ∑' n : ℕ, q ^ (((n : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (n : ℝ) + 1) * z) := by
  have hpos : Summable fun n : ℕ ↦
      q ^ (((n : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (n : ℝ) + 1) * z) := by
    refine (summable_rpow_half_sq_nat hq₀ hq₁).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq₀ _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hq₀.le _) (Real.abs_cos_le_one _)
  have hneg : Summable fun n : ℕ ↦
      q ^ (((-(n + 1 : ℤ) : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * (-(n + 1 : ℤ) : ℝ) + 1) * z) := by
    refine hpos.congr fun n ↦ ?_
    push_cast
    have h1 : (-((n : ℝ) + 1) + 1 / 2) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 := by ring
    have h2 : (2 * -((n : ℝ) + 1) + 1) * z = -((2 * (n : ℝ) + 1) * z) := by ring
    rw [h1, h2, Real.cos_neg]
  rw [jacobiThetaTwo_def, tsum_of_nat_of_neg_add_one]
  · have h1 : (fun n : ℕ ↦ q ^ (((n : ℤ) : ℝ) + 1 / 2) ^ 2 *
        Real.cos ((2 * ((n : ℤ) : ℝ) + 1) * z)) =
        fun n : ℕ ↦ q ^ (((n : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (n : ℝ) + 1) * z) := by
      ext n; simp
    have h2 : (fun n : ℕ ↦ q ^ ((((-(n + 1 : ℕ) : ℤ) : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * ((-(n + 1 : ℕ) : ℤ) : ℝ) + 1) * z)) =
        fun n : ℕ ↦ q ^ (((n : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (n : ℝ) + 1) * z) := by
      ext n
      push_cast
      have e1 : (-((n : ℝ) + 1) + 1 / 2) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 := by ring
      have e2 : (2 * -((n : ℝ) + 1) + 1) * z = -((2 * (n : ℝ) + 1) * z) := by ring
      rw [e1, e2, Real.cos_neg]
    change (∑' n : ℕ, q ^ (((n : ℤ) : ℝ) + 1 / 2) ^ 2 *
          Real.cos ((2 * ((n : ℤ) : ℝ) + 1) * z)) +
        (∑' n : ℕ, q ^ ((((-(n + 1 : ℕ) : ℤ) : ℝ) + 1 / 2) ^ 2) *
          Real.cos ((2 * ((-(n + 1 : ℕ) : ℤ) : ℝ) + 1) * z)) = _
    rw [h1, h2]
    ring
  · simpa using hpos
  · simpa using hneg

/-- Complex Jacobi theta function $\vartheta_3(z, e^{i \pi \tau}) = \mathrm{jacobiTheta}_2(z / \pi,
\tau)$ matching the complex argument conventions of Equation (2.3.5). -/
@[expose] noncomputable def jacobiThetaThreeComplex (z τ : ℂ) : ℂ :=
  jacobiTheta₂ (z / (Real.pi : ℂ)) τ

/-- Definitional unfolding of `jacobiThetaThreeComplex`. -/
lemma jacobiThetaThreeComplex_def (z τ : ℂ) :
    jacobiThetaThreeComplex z τ = jacobiTheta₂ (z / (Real.pi : ℂ)) τ := rfl

/-- Agreement between `jacobiThetaThreeComplex` on real arguments and `jacobiThetaThree`. -/
theorem jacobiThetaThreeComplex_ofReal_re (u : ℝ) {t : ℝ} (ht : 0 < t) :
    (jacobiThetaThreeComplex (u : ℂ) (Complex.I * (t : ℂ))).re =
      jacobiThetaThree u (Real.exp (-Real.pi * t)) := by
  have hr₀ : 0 < Real.exp (-Real.pi * t) := Real.exp_pos _
  have hr₁ : Real.exp (-Real.pi * t) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) ht)
  rw [jacobiThetaThree_def, Real.jacobiThetaSeries_eq_re_jacobiTheta₂ hr₀ hr₁ u,
    jacobiThetaThreeComplex_def, Real.log_exp]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- **Equation (2.3.5)**: Jacobi imaginary transformation
$\vartheta_3(\pi u, e^{-\pi t}) = t^{-1/2} \exp(-\pi u^2 / t)
\vartheta_3(i \pi u / t, e^{-\pi / t})$ for $u \in \mathbb{C}$ and $t > 0$. -/
theorem jacobiThetaThreeComplex_modular (u : ℂ) {t : ℝ} (ht : 0 < t) :
    jacobiThetaThreeComplex ((Real.pi : ℂ) * u) (Complex.I * (t : ℂ)) =
      (t : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp (-(Real.pi : ℂ) * u ^ 2 / (t : ℂ)) *
        jacobiThetaThreeComplex (Complex.I * (Real.pi : ℂ) * u / (t : ℂ))
          (Complex.I / (t : ℂ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [jacobiThetaThreeComplex_def]
  rw [mul_div_cancel_left₀ u hpi, jacobiTheta₂_functional_equation u (Complex.I * (t : ℂ))]
  have h1 : -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have h2 : 1 / (t : ℂ) ^ (1 / 2 : ℂ) = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [one_div, Complex.cpow_neg]
  have h3 : -(Real.pi : ℂ) * Complex.I * u ^ 2 / (Complex.I * (t : ℂ)) =
      -(Real.pi : ℂ) * u ^ 2 / (t : ℂ) := by
    field_simp [ht0, Complex.I_ne_zero]
  have h4 : -1 / (Complex.I * (t : ℂ)) = Complex.I / (t : ℂ) := by
    field_simp [ht0, Complex.I_ne_zero]
    rw [Complex.I_sq]
  have h5 : jacobiTheta₂ (u / (Complex.I * (t : ℂ))) (Complex.I / (t : ℂ)) =
      jacobiTheta₂ (Complex.I * (Real.pi : ℂ) * u / (t : ℂ) / (Real.pi : ℂ))
        (Complex.I / (t : ℂ)) := by
    rw [← jacobiTheta₂_neg_left]
    congr 1
    field_simp [hpi, ht0, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [h1, h2, h3, h4, h5]

/-- Pointwise modular transformation for the integrand in Equation (2.3.4): for $y > 0$ and
$u \in \mathbb{R}$,
$\vartheta_3(\frac{\pi}{2} u, e^{-\pi^2 / (4 y^2)}) = \frac{2y}{\sqrt{\pi}} e^{-y^2 u^2}
\mathrm{Re}\vartheta_3(2 i u y^2, e^{-4 y^2})$. -/
theorem jacobiThetaThree_half_pi_modular (u : ℝ) {y : ℝ} (hy : 0 < y) :
    jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 / (4 * y ^ 2))) =
      2 * y / Real.sqrt Real.pi * Real.exp (-y ^ 2 * u ^ 2) *
        (jacobiThetaThreeComplex (2 * Complex.I * (u : ℂ) * (y : ℂ) ^ 2)
          (Complex.I * ((4 * y ^ 2 / Real.pi : ℝ) : ℂ))).re := by
  let t : ℝ := Real.pi / (4 * y ^ 2)
  have ht : 0 < t := div_pos Real.pi_pos (by positivity)
  have hlhs : (jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 / (4 * y ^ 2))) : ℂ) =
      jacobiThetaThreeComplex ((Real.pi : ℂ) * ((u / 2 : ℝ) : ℂ)) (Complex.I * (t : ℂ)) := by
    have hre := jacobiThetaThreeComplex_ofReal_re (Real.pi / 2 * u) ht
    have him :
        (jacobiThetaThreeComplex ((Real.pi / 2 * u : ℝ) : ℂ) (Complex.I * (t : ℂ))).im = 0 := by
      have harg : ((Real.pi / 2 * u : ℝ) : ℂ) / (Real.pi : ℂ) = ((u / 2 : ℝ) : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
      rw [jacobiThetaThreeComplex_def, harg]
      exact congrArg Complex.im (Real.ofReal_jacobiTheta₂Cos ht (u / 2)).symm
    have heq : jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 / (4 * y ^ 2))) =
        (jacobiThetaThreeComplex ((Real.pi / 2 * u : ℝ) : ℂ) (Complex.I * (t : ℂ))).re := by
      rw [hre]
      congr 2
      dsimp only [t]
      field_simp
    have hcast : ((Real.pi / 2 * u : ℝ) : ℂ) = (Real.pi : ℂ) * ((u / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [← hcast]
    apply Complex.ext
    · simp only [Complex.ofReal_re, heq]
    · simp only [Complex.ofReal_im, him]
  have hmod := jacobiThetaThreeComplex_modular ((u / 2 : ℝ) : ℂ) ht
  have hpref : ((t : ℂ) ^ (-(1 / 2 : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * ((u / 2 : ℝ) : ℂ) ^ 2 / (t : ℂ))) =
      ((2 * y / Real.sqrt Real.pi * Real.exp (-y ^ 2 * u ^ 2) : ℝ) : ℂ) := by
    have hpow : (t : ℂ) ^ (-(1 / 2 : ℂ)) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]
      congr 1
      push_cast
      norm_num
    have htr : t ^ (-(1 / 2 : ℝ)) = 2 * y / Real.sqrt Real.pi := by
      rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_nonneg,
        show 4 * y ^ 2 = (2 * y) ^ 2 by ring, Real.sqrt_sq (by positivity), inv_div]
    have hexp : -(Real.pi : ℂ) * ((u / 2 : ℝ) : ℂ) ^ 2 / (t : ℂ) =
        ((-y ^ 2 * u ^ 2 : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      dsimp only [t]; push_cast; field_simp [hpi, hy0]; ring
    rw [hpow, htr, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have harg1 : Complex.I * (Real.pi : ℂ) * ((u / 2 : ℝ) : ℂ) / (t : ℂ) =
      2 * Complex.I * (u : ℂ) * (y : ℂ) ^ 2 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [t]; push_cast; field_simp [hpi]; ring
  have harg2 : Complex.I / (t : ℂ) = Complex.I * ((4 * y ^ 2 / Real.pi : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [t]; push_cast; field_simp [hpi]
  have hfull := hlhs.trans hmod
  rw [hpref, harg1, harg2] at hfull
  have hre := congrArg Complex.re hfull
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  exact hre

/-- **Corrected Equation (2.3.4)**: modular integral identity for the semi-open scaling
correlator, valid for all $x \in \mathbb{R}$ and $y > 0$:
$$\int_0^{x/y} \vartheta_3\left(\frac{\pi}{2} u, e^{-\pi^2 / (4 y^2)}\right)\,\mathrm{d}u
= \frac{2y}{\sqrt{\pi}} \int_0^{x/y} e^{-y^2 u^2}
\mathrm{Re}\vartheta_3(2 i u y^2, e^{-4 y^2})\,\mathrm{d}u.$$ -/
theorem integral_jacobiThetaThree_modular (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ u in (0 : ℝ)..(x / y),
      jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 / (4 * y ^ 2)))) =
      2 * y / Real.sqrt Real.pi *
        ∫ u in (0 : ℝ)..(x / y),
          Real.exp (-y ^ 2 * u ^ 2) *
            (jacobiThetaThreeComplex (2 * Complex.I * (u : ℂ) * (y : ℂ) ^ 2)
              (Complex.I * ((4 * y ^ 2 / Real.pi : ℝ) : ℂ))).re := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [jacobiThetaThree_half_pi_modular u hy, mul_assoc]

private lemma hasSum_jacobiThetaThree_half_pi_mul_add {s : ℝ} (hs : 0 < s) (y u : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) *
        Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (u + y)))
      (jacobiThetaThree (Real.pi / 2 * (u + y)) (Real.exp (-Real.pi ^ 2 * s)) - 1) := by
  have hpi : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  rw [jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs (u + y),
    Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hpi ((u + y) / 2), add_sub_cancel_left]
  have hsum : Summable fun n : ℕ ↦
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * s)) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((u + y) / 2)) := by
    refine (Real.summable_exp_neg_pi_mul_sq_nat hpi).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  convert hsum.hasSum.mul_left 2 using 2 with n
  rw [show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * s) =
      -Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2 by ring,
    show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((u + y) / 2) =
      Real.pi * ((n + 1 : ℕ) : ℝ) * (u + y) by ring]
  ring

private lemma integral_zero_one_cos_pi_mul_nat (y : ℝ) (m : ℕ) (hm : m ≠ 0) :
    (∫ u in (0 : ℝ)..(1 : ℝ), Real.cos (Real.pi * (m : ℝ) * (u + y))) =
      if Even m then 0 else -2 / (Real.pi * (m : ℝ)) * Real.sin (Real.pi * (m : ℝ) * y) := by
  have hm0 : (Real.pi * (m : ℝ)) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr hm)
  have hderiv : ∀ u ∈ [[(0 : ℝ), (1 : ℝ)]],
      HasDerivAt (fun t ↦ Real.sin (Real.pi * (m : ℝ) * (t + y)) / (Real.pi * (m : ℝ)))
        (Real.cos (Real.pi * (m : ℝ) * (u + y))) u := by
    intro u _
    have h1 : HasDerivAt (fun t ↦ Real.pi * (m : ℝ) * (t + y)) (Real.pi * (m : ℝ)) u := by
      simpa using ((hasDerivAt_id u).add_const y).const_mul (Real.pi * (m : ℝ))
    have h2 := (Real.hasDerivAt_sin _).comp u h1
    simpa [mul_div_cancel_right₀ _ hm0] using h2.div_const (Real.pi * (m : ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.add continuous_const))).intervalIntegrable 0 1)]
  rw [show Real.pi * (m : ℝ) * (1 + y) = Real.pi * (m : ℝ) * y + (m : ℝ) * Real.pi by ring,
    Real.sin_add_nat_mul_pi, zero_add]
  rcases Nat.even_or_odd m with he | ho
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h), he.neg_one_pow]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ho)), ho.neg_one_pow]
    ring

/-- Normalization integral $\int_0^1 \vartheta_3(\frac{\pi}{2} u, e^{-\pi^2 s})\,\mathrm{d}u = 1$
for all $s > 0$. -/
theorem integral_jacobiThetaThree_zero_one {s : ℝ} (hs : 0 < s) :
    (∫ u in (0 : ℝ)..(1 : ℝ),
      jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * s))) = 1 := by
  have hpi : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  have hdom : Summable fun n : ℕ ↦ 2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have heq : (fun n : ℕ ↦ 2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2)) =
        (fun n : ℕ ↦ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * s))) := by
      ext n; congr 2; ring
    rw [heq]
    exact (Real.summable_exp_neg_pi_mul_sq_nat hpi).mul_left 2
  have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume)
    (F := fun n : ℕ ↦ fun u : ℝ ↦
      2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) *
        Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * u))
    (fun n : ℕ ↦ fun _ : ℝ ↦
      2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2))
    (fun n ↦ (Continuous.aestronglyMeasurable
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).restrict)
    (fun n ↦ ae_of_all _ fun u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    (ae_of_all _ fun _ _ ↦ hdom)
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun u _ ↦ by
      simpa using hasSum_jacobiThetaThree_half_pi_mul_add hs 0 u)
  have hterm : ∀ n : ℕ,
      (∫ u in (0 : ℝ)..(1 : ℝ),
        2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * u)) = 0 := by
    intro n
    rw [intervalIntegral.integral_const_mul]
    have h0 := integral_zero_one_cos_pi_mul_nat 0 (n + 1) (Nat.succ_ne_zero n)
    simp only [add_zero, mul_zero, Real.sin_zero, ite_self] at h0
    rw [h0, mul_zero]
  simp_rw [hterm] at hhas
  have hzero_eq : (∫ t in (0 : ℝ)..(1 : ℝ),
      jacobiThetaThree (Real.pi / 2 * t) (Real.exp (-Real.pi ^ 2 * s)) - 1) = 0 := by
    simpa [neg_mul] using (hasSum_zero.unique hhas).symm
  have hint1 : IntervalIntegrable
      (fun u ↦ jacobiThetaThree (Real.pi / 2 * u) (Real.exp (-Real.pi ^ 2 * s)))
      volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hc := (continuous_jacobiTheta₂Cos hpi).comp (continuous_id.div_const 2)
    exact hc.congr fun u ↦ (jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs u).symm
  have hsub := intervalIntegral.integral_sub hint1 (intervalIntegrable_const (c := 1))
  rw [hzero_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hsub
  linarith

private lemma hasSum_ite_even_zero_succ {f : ℕ → ℝ} {L : ℝ}
    (hf : HasSum (fun k : ℕ ↦ f (2 * k + 1)) L) :
    HasSum (fun n : ℕ ↦ if Even (n + 1) then (0 : ℝ) else f (n + 1)) L := by
  let term : ℕ → ℝ := fun m ↦ if Even m then 0 else f m
  have h0 : term 0 = 0 := by simp [term]
  have hterm_sum : HasSum term L := by
    rw [← Equiv.hasSum_iff Equiv.natSumNatEquivNat]
    have hL : HasSum (Sum.elim (fun _ : ℕ ↦ (0 : ℝ)) (fun k : ℕ ↦ f (2 * k + 1))) (0 + L) :=
      HasSum.sum hasSum_zero hf
    rw [zero_add] at hL
    refine hL.congr_fun fun x ↦ ?_
    rcases x with k | k
    · simp only [Function.comp_apply, Equiv.natSumNatEquivNat_apply, Sum.elim_inl, term]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul k) h
    · simp only [Function.comp_apply, Equiv.natSumNatEquivNat_apply, Sum.elim_inr, term]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_two_mul_add_one k)
  have hshifted := (hasSum_nat_add_iff' 1 (f := term)).mpr hterm_sum
  simp only [Finset.sum_range_one, h0, sub_zero] at hshifted
  exact hshifted

/-- **Corrected Equation (2.6) integral identity**: for $s > 0$ and $y \in \mathbb{R}$,
$$\int_0^1 \vartheta_3\left(\frac{\pi}{2}(u + y), e^{-\pi^2 s}\right)\,\mathrm{d}u =
1 - 2 \int_0^y \vartheta_2\left(\pi v, e^{-4 \pi^2 s}\right)\,\mathrm{d}v.$$
Notice that the normalization factor in front of the $\vartheta_2$ integral is $2$, not $2 / \pi$
as printed in Equations (2.6) and (2.2.7b) of `Glauber-semiouvert.tex`. -/
theorem integral_jacobiThetaThree_eq_sub_integral_jacobiThetaTwo {s : ℝ} (hs : 0 < s) (y : ℝ) :
    (∫ u in (0 : ℝ)..(1 : ℝ),
      jacobiThetaThree (Real.pi / 2 * (u + y)) (Real.exp (-Real.pi ^ 2 * s))) =
      1 - 2 *
        ∫ v in (0 : ℝ)..y, jacobiThetaTwo (Real.pi * v) (Real.exp (-4 * Real.pi ^ 2 * s)) := by
  have hpi : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  have hq0 : 0 < Real.exp (-4 * Real.pi ^ 2 * s) := Real.exp_pos _
  have hq1 : Real.exp (-4 * Real.pi ^ 2 * s) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hdom : Summable fun n : ℕ ↦ 2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have heq : (fun n : ℕ ↦ 2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2)) =
        (fun n : ℕ ↦ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * s))) := by
      ext n; congr 2; ring
    rw [heq]
    exact (Real.summable_exp_neg_pi_mul_sq_nat hpi).mul_left 2
  have hhas1 := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume)
    (F := fun n : ℕ ↦ fun u : ℝ ↦
      2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) *
        Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (u + y)))
    (fun n : ℕ ↦ fun _ : ℝ ↦ 2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2))
    (fun n ↦ (Continuous.aestronglyMeasurable
      (continuous_const.mul
        (Real.continuous_cos.comp
          (continuous_const.mul (continuous_id.add continuous_const))))).restrict)
    (fun n ↦ ae_of_all _ fun u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    (ae_of_all _ fun _ _ ↦ hdom)
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun u _ ↦ hasSum_jacobiThetaThree_half_pi_mul_add hs y u)
  have hterm1 : ∀ n : ℕ,
      (∫ u in (0 : ℝ)..(1 : ℝ),
        2 * Real.exp (-Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (u + y))) =
      if Even (n + 1) then 0 else
        -4 / Real.pi *
          (Real.exp (-4 * Real.pi ^ 2 * s) ^ (((((n + 1 : ℕ) : ℝ) / 2) ^ 2)) *
            (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * y) / ((n + 1 : ℕ) : ℝ))) := by
    intro n
    rw [intervalIntegral.integral_const_mul,
      integral_zero_one_cos_pi_mul_nat y (n + 1) (Nat.succ_ne_zero n)]
    split_ifs with he
    · ring
    · rw [← Real.exp_mul]
      have hexp : -4 * Real.pi ^ 2 * s * (((n + 1 : ℕ) : ℝ) / 2) ^ 2 =
          -Real.pi ^ 2 * s * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
      rw [hexp]
      field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
      ring
  simp_rw [hterm1] at hhas1
  have hhas2 := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := y) (μ := volume)
    (f := fun v : ℝ ↦ jacobiThetaTwo (Real.pi * v) (Real.exp (-4 * Real.pi ^ 2 * s)))
    (F := fun k : ℕ ↦ fun v : ℝ ↦
      2 * Real.exp (-4 * Real.pi ^ 2 * s) ^ (((k : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * (k : ℝ) + 1) * (Real.pi * v)))
    (fun k : ℕ ↦ fun _ : ℝ ↦ 2 * Real.exp (-4 * Real.pi ^ 2 * s) ^ (((k : ℝ) + 1 / 2) ^ 2))
    (fun k ↦ (Continuous.aestronglyMeasurable
      (continuous_const.mul
        (Real.continuous_cos.comp
          (continuous_const.mul (continuous_const.mul continuous_id))))).restrict)
    (fun k ↦ ae_of_all _ fun v _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    (ae_of_all _ fun _ _ ↦ (summable_rpow_half_sq_nat hq0 hq1).mul_left 2)
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun v _ ↦ by
      rw [jacobiThetaTwo_eq_two_mul_tsum_nat hq0 hq1 (Real.pi * v)]
      have hpos : Summable fun k : ℕ ↦
          Real.exp (-4 * Real.pi ^ 2 * s) ^ (((k : ℝ) + 1 / 2) ^ 2) *
            Real.cos ((2 * (k : ℝ) + 1) * (Real.pi * v)) := by
        refine (summable_rpow_half_sq_nat hq0 hq1).of_norm_bounded fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hq0.le _) (Real.abs_cos_le_one _)
      convert hpos.hasSum.mul_left 2 using 2 with k
      ring)
  have hterm2 : ∀ k : ℕ,
      (∫ v in (0 : ℝ)..y,
        2 * Real.exp (-4 * Real.pi ^ 2 * s) ^ (((k : ℝ) + 1 / 2) ^ 2) *
          Real.cos ((2 * (k : ℝ) + 1) * (Real.pi * v))) =
      2 / Real.pi *
        (Real.exp (-4 * Real.pi ^ 2 * s) ^ (((((2 * k + 1 : ℕ) : ℝ) / 2) ^ 2)) *
          (Real.sin (Real.pi * ((2 * k + 1 : ℕ) : ℝ) * y) / ((2 * k + 1 : ℕ) : ℝ))) := by
    intro k
    rw [intervalIntegral.integral_const_mul]
    have hk0 : ((2 * k + 1 : ℕ) : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
    have hderiv : ∀ v ∈ [[(0 : ℝ), y]],
        HasDerivAt (fun t ↦ Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * t) /
            (((2 * k + 1 : ℕ) : ℝ) * Real.pi))
          (Real.cos ((2 * (k : ℝ) + 1) * (Real.pi * v))) v := by
      intro v _
      have h1 : HasDerivAt (fun t ↦ ((2 * k + 1 : ℕ) : ℝ) * Real.pi * t)
          (((2 * k + 1 : ℕ) : ℝ) * Real.pi) v := by
        simpa using (hasDerivAt_id v).const_mul (((2 * k + 1 : ℕ) : ℝ) * Real.pi)
      have h2 := (Real.hasDerivAt_sin _).comp v h1
      refine (h2.div_const (((2 * k + 1 : ℕ) : ℝ) * Real.pi)).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hk0]
      congr 1
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.mul continuous_id))).intervalIntegrable 0 y)]
    simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
    have hhalf : (k : ℝ) + 1 / 2 = ((2 * k + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    have hang : ((2 * k + 1 : ℕ) : ℝ) * Real.pi * y =
        Real.pi * ((2 * k + 1 : ℕ) : ℝ) * y := by ring
    rw [hhalf, hang]
    ring
  simp_rw [hterm2] at hhas2
  have hodd_sum : HasSum (fun k : ℕ ↦
      -4 / Real.pi *
        (Real.exp (-4 * Real.pi ^ 2 * s) ^ (((((2 * k + 1 : ℕ) : ℝ) / 2) ^ 2)) *
          (Real.sin (Real.pi * ((2 * k + 1 : ℕ) : ℝ) * y) / ((2 * k + 1 : ℕ) : ℝ))))
      (-2 * ∫ v in (0 : ℝ)..y,
        jacobiThetaTwo (Real.pi * v) (Real.exp (-4 * Real.pi ^ 2 * s))) := by
    convert hhas2.mul_left (-2 : ℝ) using 2 with k
    ring
  have hsplit := hasSum_ite_even_zero_succ (f := fun m : ℕ ↦
    -4 / Real.pi *
      (Real.exp (-4 * Real.pi ^ 2 * s) ^ (((m : ℝ) / 2) ^ 2) *
        (Real.sin (Real.pi * (m : ℝ) * y) / (m : ℝ)))) hodd_sum
  have heq_sums := hhas1.unique hsplit
  have hint1 : IntervalIntegrable
      (fun u ↦ jacobiThetaThree (Real.pi / 2 * (u + y)) (Real.exp (-Real.pi ^ 2 * s)))
      volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hc := (continuous_jacobiTheta₂Cos hpi).comp
      ((continuous_id.add (continuous_const (y := y))).div_const 2)
    exact hc.congr fun u ↦ (jacobiThetaThree_half_pi_mul_eq_jacobiTheta₂Cos hs (u + y)).symm
  have hsub := intervalIntegral.integral_sub hint1 (intervalIntegrable_const (c := 1))
  rw [heq_sums, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hsub
  linarith

end Papers.arxiv_2606_16848
