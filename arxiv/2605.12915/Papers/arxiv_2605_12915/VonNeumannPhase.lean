module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BiquadraticQ2
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cell-Average Sinc Factors, Center-Node Fourier Factors, and $3 \times 3$ Phase Arrays

This module formalizes Appendix C (`main.tex` L2392–2450) and the Fourier phase array foundations
of Section 6 (`main.tex` L1850–1866) of Duraisamy (`arXiv:2605.12915v1`), establishing the exact
cell-average Fourier factors, conservative Simpson cell-center inversion factors, and $3 \times 3$
nodal phase arrays adjacent to a vertical cell interface:

1. **Cell-average sinc factor and 1D/2D Fourier cell-average integrals**
   (Appendix C, L2397–2404):
   `cellSincFactor`, symmetry and unit-bound properties, and exact 1D/2D interval integral
   identities `inv_mul_integral_cos_eq_sinc`, `inv_mul_integral_exp_I_eq_sinc`,
   `inv_sq_mul_integral_exp_I_eq_cellSincFactor`, and `inv_sq_mul_integral_cell_exp_I`.
2. **Conservative Simpson center-node Fourier factor and right/left cell specializations**
   (Appendix C, L2405–2448):
   `centerFourierFactor` (bridged to `FiniteElement.centerNodeFromAvg`), `rightCenterPhase`,
   `leftCenterPhase`, and their reflection, tangential-evenness, and complex-conjugation dualities.
3. **Right and left $3 \times 3$ nodal phase arrays and conservative Simpson averages**
   (Appendix C, L2419–2432):
   `phaseArrayR` and `phaseArrayL`, mirror and conjugation-reflection symmetries across $x = 0$,
   and exact 2D Simpson cell averages `simpsonAvg2D_phaseArrayR` and `simpsonAvg2D_phaseArrayL`.

## Main declarations

* `Papers.arxiv_2605_12915.cellSincFactor`,
  `Papers.arxiv_2605_12915.inv_mul_integral_cos_eq_sinc`,
  `Papers.arxiv_2605_12915.inv_sq_mul_integral_exp_I_eq_cellSincFactor`,
  `Papers.arxiv_2605_12915.inv_sq_mul_integral_cell_exp_I`
* `Papers.arxiv_2605_12915.centerFourierFactor`,
  `Papers.arxiv_2605_12915.centerFourierFactor_eq_centerNodeFromAvg`,
  `Papers.arxiv_2605_12915.rightCenterPhase`,
  `Papers.arxiv_2605_12915.leftCenterPhase`
* `Papers.arxiv_2605_12915.phaseArrayR`,
  `Papers.arxiv_2605_12915.phaseArrayL`,
  `Papers.arxiv_2605_12915.simpsonAvg2D_phaseArrayR`,
  `Papers.arxiv_2605_12915.simpsonAvg2D_phaseArrayL`

## Source correspondence

* `main.tex` (`arXiv:2605.12915v1`):
  - Section 6 (L1850–1866): dimensionless wave numbers $(\xi, \eta) = (k_x h, k_y h)$ and
    cell-average factor $\sigma(\xi, \eta)$.
  - Appendix C (L2392–2450):
    `\label{eq:linear-center-fourier-factor}` (L2405–2415), right and left $3 \times 3$ phase
    arrays $\Phi^R, \Phi^L$ (L2419–2431), and explicit right/left cell-center factors
    $\mathcal{C}_R, \mathcal{C}_L$ (L2437–2448).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_12915

open FiniteElement

/-- Two-dimensional cell-average Fourier factor
$\sigma(\xi, \eta) = \mathrm{sinc}(\xi / 2)\,\mathrm{sinc}(\eta / 2)$
(`main.tex` L1864, L2397–2401). -/
def cellSincFactor (ξ η : ℝ) : ℝ := Real.sinc (ξ / 2) * Real.sinc (η / 2)

/-- Definitional equation for `cellSincFactor`. -/
theorem cellSincFactor_def (ξ η : ℝ) :
    cellSincFactor ξ η = Real.sinc (ξ / 2) * Real.sinc (η / 2) := by rfl

/-- At zero dimensionless wavevector $(\xi, \eta) = (0, 0)$, `cellSincFactor 0 0 = 1`. -/
theorem cellSincFactor_zero_zero : cellSincFactor 0 0 = 1 := by
  simp [cellSincFactor]

/-- Specialization of `cellSincFactor` at $\xi = 0$. -/
@[simp] theorem cellSincFactor_zero_left (η : ℝ) : cellSincFactor 0 η = Real.sinc (η / 2) := by
  simp [cellSincFactor]

/-- Specialization of `cellSincFactor` at $\eta = 0$. -/
@[simp] theorem cellSincFactor_zero_right (ξ : ℝ) : cellSincFactor ξ 0 = Real.sinc (ξ / 2) := by
  simp [cellSincFactor]

/-- Evenness of `cellSincFactor` in its first argument $\xi$. -/
theorem cellSincFactor_neg_left (ξ η : ℝ) : cellSincFactor (-ξ) η = cellSincFactor ξ η := by
  rw [cellSincFactor_def, neg_div, Real.sinc_neg, cellSincFactor_def]

/-- Evenness of `cellSincFactor` in its second argument $\eta$. -/
theorem cellSincFactor_neg_right (ξ η : ℝ) : cellSincFactor ξ (-η) = cellSincFactor ξ η := by
  rw [cellSincFactor_def, neg_div, Real.sinc_neg, cellSincFactor_def]

/-- Simultaneous negation invariance `cellSincFactor (-ξ) (-η) = cellSincFactor ξ η`. -/
theorem cellSincFactor_neg_neg (ξ η : ℝ) : cellSincFactor (-ξ) (-η) = cellSincFactor ξ η := by
  rw [cellSincFactor_neg_left, cellSincFactor_neg_right]

/-- Exchange symmetry `cellSincFactor ξ η = cellSincFactor η ξ`. -/
theorem cellSincFactor_comm (ξ η : ℝ) : cellSincFactor ξ η = cellSincFactor η ξ :=
  mul_comm _ _

/-- Uniform unit bound `|cellSincFactor ξ η| ≤ 1` for all $(\xi, \eta) \in \mathbb{R}^2$. -/
theorem abs_cellSincFactor_le_one (ξ η : ℝ) : |cellSincFactor ξ η| ≤ 1 := by
  rw [cellSincFactor_def, abs_mul]
  exact (mul_le_mul (Real.abs_sinc_le_one _) (Real.abs_sinc_le_one _) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- Joint continuity of `cellSincFactor` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_cellSincFactor : Continuous fun p : ℝ × ℝ ↦ cellSincFactor p.1 p.2 :=
  (Real.continuous_sinc.comp (continuous_fst.div_const 2)).mul
    (Real.continuous_sinc.comp (continuous_snd.div_const 2))

/-- Exact 1D real cosine cell-average identity: for $h \neq 0$,
$h^{-1} \int_{-h/2}^{h/2} \cos(k x)\,dx = \mathrm{sinc}(k h / 2)$. -/
theorem inv_mul_integral_cos_eq_sinc {h : ℝ} (hh : h ≠ 0) (k : ℝ) :
    h⁻¹ * (∫ x in -(h / 2)..(h / 2), Real.cos (k * x)) = Real.sinc (k * h / 2) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Real.sinc_zero, sub_neg_eq_add, add_halves, inv_mul_cancel₀ hh]
  · have hcomp := intervalIntegral.mul_integral_comp_mul_left (a := -(h / 2)) (b := h / 2)
      (f := Real.cos) k
    rw [integral_cos, show k * -(h / 2) = -(k * h / 2) by ring,
      show k * (h / 2) = k * h / 2 by ring, Real.sin_neg, sub_neg_eq_add, ← two_mul] at hcomp
    have hint : (∫ x in -(h / 2)..(h / 2), Real.cos (k * x)) =
        2 * Real.sin (k * h / 2) / k := by
      rw [eq_div_iff hk, mul_comm, hcomp]
    have hkh : k * h / 2 ≠ 0 := div_ne_zero (mul_ne_zero hk hh) two_ne_zero
    rw [hint, Real.sinc_of_ne_zero hkh]
    field_simp [hh, hk]

/-- Exact 1D complex Fourier cell-average identity: for $h \neq 0$,
$h^{-1} \int_{-h/2}^{h/2} e^{i k x}\,dx = \mathrm{sinc}(k h / 2)$. -/
theorem inv_mul_integral_exp_I_eq_sinc {h : ℝ} (hh : h ≠ 0) (k : ℝ) :
    (h : ℂ)⁻¹ * (∫ x in -(h / 2)..(h / 2), Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))) =
      (Real.sinc (k * h / 2) : ℂ) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, add_halves, Complex.real_smul, mul_one,
      zero_div, Real.sinc_zero, Complex.ofReal_one, inv_mul_cancel₀ hhC]
  · have hfn : (fun x : ℝ ↦ Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))) =
        fun x : ℝ ↦ Complex.exp (((k * x : ℝ) : ℂ) * Complex.I) := by
      ext x; rw [mul_comm]
    rw [hfn]
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (a := -(h / 2)) (b := h / 2)
      (f := fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I)) k
    rw [show k * -(h / 2) = -(k * h / 2) by ring, show k * (h / 2) = k * h / 2 by ring,
      integral_exp_mul_I_eq_sinc, Complex.real_smul] at hcomp
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hint : (∫ x in -(h / 2)..(h / 2), Complex.exp (((k * x : ℝ) : ℂ) * Complex.I)) =
        (2 * ((k * h / 2 : ℝ) : ℂ) * (Real.sinc (k * h / 2) : ℂ)) / (k : ℂ) := by
      rw [eq_div_iff hkC, mul_comm, hcomp]
    rw [hint]
    push_cast
    field_simp [hhC, hkC]

/-- Exact 2D complex Fourier cell-average identity on $[-h/2, h/2]^2$: for $h \neq 0$,
$(h^2)^{-1} \int_{-h/2}^{h/2} \int_{-h/2}^{h/2} e^{i(k_x x + k_y y)}\,dy\,dx =
\sigma(k_x h, k_y h)$ (`main.tex` L2397–2401). -/
theorem inv_sq_mul_integral_exp_I_eq_cellSincFactor {h : ℝ} (hh : h ≠ 0) (kx ky : ℝ) :
    ((h ^ 2 : ℝ) : ℂ)⁻¹ *
        (∫ x in -(h / 2)..(h / 2), ∫ y in -(h / 2)..(h / 2),
          Complex.exp (Complex.I * ((kx * x + ky * y : ℝ) : ℂ))) =
      (cellSincFactor (kx * h) (ky * h) : ℂ) := by
  have hsplit : ∀ x y : ℝ, Complex.exp (Complex.I * ((kx * x + ky * y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((kx * x : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ky * y : ℝ) : ℂ)) := fun x y ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hh2 : ((h ^ 2 : ℝ) : ℂ)⁻¹ = (h : ℂ)⁻¹ * (h : ℂ)⁻¹ := by
    rw [sq, Complex.ofReal_mul, mul_inv_rev]
  rw [hh2, show (h : ℂ)⁻¹ * (h : ℂ)⁻¹ *
      ((∫ x in -(h / 2)..(h / 2), Complex.exp (Complex.I * ((kx * x : ℝ) : ℂ))) *
        (∫ y in -(h / 2)..(h / 2), Complex.exp (Complex.I * ((ky * y : ℝ) : ℂ)))) =
      ((h : ℂ)⁻¹ * ∫ x in -(h / 2)..(h / 2), Complex.exp (Complex.I * ((kx * x : ℝ) : ℂ))) *
        ((h : ℂ)⁻¹ * ∫ y in -(h / 2)..(h / 2), Complex.exp (Complex.I * ((ky * y : ℝ) : ℂ))) by
    ring,
    inv_mul_integral_exp_I_eq_sinc hh kx, inv_mul_integral_exp_I_eq_sinc hh ky,
    cellSincFactor_def, Complex.ofReal_mul]

/-- Exact 2D Fourier cell-average over a translated square cell
$[x_c - h/2, x_c + h/2] \times [y_c - h/2, y_c + h/2]$: equals
$\sigma(k_x h, k_y h) e^{i(k_x x_c + k_y y_c)}$, matching the cell-average term in
`\label{eq:linear-center-fourier-factor}` (`main.tex` L2410). -/
theorem inv_sq_mul_integral_cell_exp_I {h : ℝ} (hh : h ≠ 0) (kx ky xc yc : ℝ) :
    ((h ^ 2 : ℝ) : ℂ)⁻¹ *
        (∫ x in (xc - h / 2)..(xc + h / 2), ∫ y in (yc - h / 2)..(yc + h / 2),
          Complex.exp (Complex.I * ((kx * x + ky * y : ℝ) : ℂ))) =
      (cellSincFactor (kx * h) (ky * h) : ℂ) *
        Complex.exp (Complex.I * ((kx * xc + ky * yc : ℝ) : ℂ)) := by
  have hy : ∀ x : ℝ, (∫ y in (yc - h / 2)..(yc + h / 2),
        Complex.exp (Complex.I * ((kx * x + ky * y : ℝ) : ℂ))) =
      ∫ v in -(h / 2)..(h / 2),
        Complex.exp (Complex.I * ((kx * x + ky * (v + yc) : ℝ) : ℂ)) := fun x ↦ by
    simpa [sub_eq_add_neg, add_comm] using
      (intervalIntegral.integral_comp_add_right
        (fun y : ℝ ↦ Complex.exp (Complex.I * ((kx * x + ky * y : ℝ) : ℂ))) yc
        (a := -(h / 2)) (b := h / 2)).symm
  simp_rw [hy]
  have hx : (∫ x in (xc - h / 2)..(xc + h / 2), ∫ v in -(h / 2)..(h / 2),
        Complex.exp (Complex.I * ((kx * x + ky * (v + yc) : ℝ) : ℂ))) =
      ∫ u in -(h / 2)..(h / 2), ∫ v in -(h / 2)..(h / 2),
        Complex.exp (Complex.I * ((kx * (u + xc) + ky * (v + yc) : ℝ) : ℂ)) := by
    simpa [sub_eq_add_neg, add_comm] using
      (intervalIntegral.integral_comp_add_right
        (fun x : ℝ ↦ ∫ v in -(h / 2)..(h / 2),
          Complex.exp (Complex.I * ((kx * x + ky * (v + yc) : ℝ) : ℂ))) xc
        (a := -(h / 2)) (b := h / 2)).symm
  rw [hx]
  have hfactor : ∀ u v : ℝ,
      Complex.exp (Complex.I * ((kx * (u + xc) + ky * (v + yc) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((kx * xc + ky * yc : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((kx * u + ky * v : ℝ) : ℂ)) := fun u v ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hfactor, intervalIntegral.integral_const_mul]
  rw [← mul_assoc, mul_comm _ (Complex.exp _), mul_assoc,
    inv_sq_mul_integral_exp_I_eq_cellSincFactor hh kx ky, mul_comm]

/-- General conservative center-node Fourier factor $C_h(\mathbf{k}; \mathbf{x}_c)$ on a cell of
width $h$ centered at $(x_c, y_c)$ (`main.tex` `\label{eq:linear-center-fourier-factor}`,
L2406–2414):
$\frac{9}{4}\bigl[\sigma(k_x h, k_y h) e^{i\mathbf{k}\cdot\mathbf{x}_c} -
\frac{1}{36}\sum_{q=1}^4 e^{i\mathbf{k}\cdot\mathbf{x}_q} -
\frac{1}{9}\sum_{e=1}^4 e^{i\mathbf{k}\cdot\mathbf{x}_e}\bigr]$. -/
def centerFourierFactor (kx ky h xc yc : ℝ) : ℂ :=
  (9 / 4 : ℂ) *
    ((cellSincFactor (kx * h) (ky * h) : ℂ) *
        Complex.exp (Complex.I * ((kx * xc + ky * yc : ℝ) : ℂ)) -
      (1 / 36 : ℂ) *
        (Complex.exp (Complex.I * ((kx * (xc - h / 2) + ky * (yc - h / 2) : ℝ) : ℂ)) +
         Complex.exp (Complex.I * ((kx * (xc - h / 2) + ky * (yc + h / 2) : ℝ) : ℂ)) +
         Complex.exp (Complex.I * ((kx * (xc + h / 2) + ky * (yc - h / 2) : ℝ) : ℂ)) +
         Complex.exp (Complex.I * ((kx * (xc + h / 2) + ky * (yc + h / 2) : ℝ) : ℂ))) -
      (1 / 9 : ℂ) *
        (Complex.exp (Complex.I * ((kx * (xc - h / 2) + ky * yc : ℝ) : ℂ)) +
         Complex.exp (Complex.I * ((kx * (xc + h / 2) + ky * yc : ℝ) : ℂ)) +
         Complex.exp (Complex.I * ((kx * xc + ky * (yc - h / 2) : ℝ) : ℂ)) +
         Complex.exp (Complex.I * ((kx * xc + ky * (yc + h / 2) : ℝ) : ℂ))))

/-- Definitional equation for `centerFourierFactor`. -/
theorem centerFourierFactor_def (kx ky h xc yc : ℝ) :
    centerFourierFactor kx ky h xc yc =
      (9 / 4 : ℂ) *
        ((cellSincFactor (kx * h) (ky * h) : ℂ) *
            Complex.exp (Complex.I * ((kx * xc + ky * yc : ℝ) : ℂ)) -
          (1 / 36 : ℂ) *
            (Complex.exp (Complex.I * ((kx * (xc - h / 2) + ky * (yc - h / 2) : ℝ) : ℂ)) +
             Complex.exp (Complex.I * ((kx * (xc - h / 2) + ky * (yc + h / 2) : ℝ) : ℂ)) +
             Complex.exp (Complex.I * ((kx * (xc + h / 2) + ky * (yc - h / 2) : ℝ) : ℂ)) +
             Complex.exp (Complex.I * ((kx * (xc + h / 2) + ky * (yc + h / 2) : ℝ) : ℂ))) -
          (1 / 9 : ℂ) *
            (Complex.exp (Complex.I * ((kx * (xc - h / 2) + ky * yc : ℝ) : ℂ)) +
             Complex.exp (Complex.I * ((kx * (xc + h / 2) + ky * yc : ℝ) : ℂ)) +
             Complex.exp (Complex.I * ((kx * xc + ky * (yc - h / 2) : ℝ) : ℂ)) +
             Complex.exp (Complex.I * ((kx * xc + ky * (yc + h / 2) : ℝ) : ℂ)))) := by rfl

/-- Bridge to `FiniteElement.centerNodeFromAvg`: `centerFourierFactor` is the exact 2D Simpson
conservative center-node inversion of the cell-averaged Fourier mode on `[xc - h/2, xc + h/2] ×
[yc - h/2, yc + h/2]`. -/
theorem centerFourierFactor_eq_centerNodeFromAvg (kx ky h xc yc : ℝ) :
    centerFourierFactor kx ky h xc yc =
      centerNodeFromAvg
        ((cellSincFactor (kx * h) (ky * h) : ℂ) *
          Complex.exp (Complex.I * ((kx * xc + ky * yc : ℝ) : ℂ)))
        (fun a b ↦ Complex.exp (Complex.I *
          ((kx * (xc + nodeRef a * (h / 2)) + ky * (yc + nodeRef b * (h / 2)) : ℝ) : ℂ))) := by
  rw [centerFourierFactor_def, centerNodeFromAvg_def]
  simp only [nodeRef_zero, nodeRef_one, nodeRef_two, Complex.real_smul]
  have hsub : ∀ z : ℝ, z + -1 * (h / 2) = z - h / 2 := fun z ↦ by ring
  have hzero : ∀ z : ℝ, z + 0 * (h / 2) = z := fun z ↦ by ring
  have hadd : ∀ z : ℝ, z + 1 * (h / 2) = z + h / 2 := fun z ↦ by ring
  simp only [hsub, hzero, hadd]
  push_cast; ring

/-- Right-cell center-node Fourier factor $\mathcal{C}_R(\xi, \eta)$ relative to the vertical face
midpoint $P = (0, 0)$ (`main.tex` L2438–2442). -/
def rightCenterPhase (ξ η : ℝ) : ℂ :=
  (9 / 4 : ℂ) *
    ((cellSincFactor ξ η : ℂ) * Complex.exp (Complex.I * ((ξ / 2 : ℝ) : ℂ)) -
      (Complex.exp (-Complex.I * ((η / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((η / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((ξ - η / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((ξ + η / 2 : ℝ) : ℂ))) / 36 -
      (1 + Complex.exp (Complex.I * (ξ : ℂ)) +
        Complex.exp (Complex.I * (((ξ - η) / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * (((ξ + η) / 2 : ℝ) : ℂ))) / 9)

/-- Definitional equation for `rightCenterPhase`. -/
theorem rightCenterPhase_def (ξ η : ℝ) :
    rightCenterPhase ξ η =
      (9 / 4 : ℂ) *
        ((cellSincFactor ξ η : ℂ) * Complex.exp (Complex.I * ((ξ / 2 : ℝ) : ℂ)) -
          (Complex.exp (-Complex.I * ((η / 2 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((η / 2 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((ξ - η / 2 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((ξ + η / 2 : ℝ) : ℂ))) / 36 -
          (1 + Complex.exp (Complex.I * (ξ : ℂ)) +
            Complex.exp (Complex.I * (((ξ - η) / 2 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * (((ξ + η) / 2 : ℝ) : ℂ))) / 9) := by rfl

/-- Left-cell center-node Fourier factor $\mathcal{C}_L(\xi, \eta)$ relative to the vertical face
midpoint $P = (0, 0)$ (`main.tex` L2443–2447). -/
def leftCenterPhase (ξ η : ℝ) : ℂ :=
  (9 / 4 : ℂ) *
    ((cellSincFactor ξ η : ℂ) * Complex.exp (-Complex.I * ((ξ / 2 : ℝ) : ℂ)) -
      (Complex.exp (-Complex.I * ((ξ + η / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((-ξ + η / 2 : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((η / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((η / 2 : ℝ) : ℂ))) / 36 -
      (Complex.exp (-Complex.I * (ξ : ℂ)) + 1 +
        Complex.exp (-Complex.I * (((ξ + η) / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * (((-ξ + η) / 2 : ℝ) : ℂ))) / 9)

/-- Definitional equation for `leftCenterPhase`. -/
theorem leftCenterPhase_def (ξ η : ℝ) :
    leftCenterPhase ξ η =
      (9 / 4 : ℂ) *
        ((cellSincFactor ξ η : ℂ) * Complex.exp (-Complex.I * ((ξ / 2 : ℝ) : ℂ)) -
          (Complex.exp (-Complex.I * ((ξ + η / 2 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((-ξ + η / 2 : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((η / 2 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((η / 2 : ℝ) : ℂ))) / 36 -
          (Complex.exp (-Complex.I * (ξ : ℂ)) + 1 +
            Complex.exp (-Complex.I * (((ξ + η) / 2 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * (((-ξ + η) / 2 : ℝ) : ℂ))) / 9) := by rfl

/-- At $(\xi, \eta) = (0, 0)$, `rightCenterPhase 0 0 = 1`. -/
@[simp] theorem rightCenterPhase_zero_zero : rightCenterPhase 0 0 = 1 := by
  rw [rightCenterPhase_def]; simp; norm_num

/-- At $(\xi, \eta) = (0, 0)$, `leftCenterPhase 0 0 = 1`. -/
@[simp] theorem leftCenterPhase_zero_zero : leftCenterPhase 0 0 = 1 := by
  rw [leftCenterPhase_def]; simp; norm_num

/-- Exact specialization of `centerFourierFactor` at the right cell center $(h/2, 0)$
(`main.tex` L2433–2442). -/
theorem centerFourierFactor_right_cell (kx ky h : ℝ) :
    centerFourierFactor kx ky h (h / 2) 0 = rightCenterPhase (kx * h) (ky * h) := by
  rw [centerFourierFactor_def, rightCenterPhase_def]
  have h0 : Complex.exp (Complex.I * ((kx * (h / 2 - h / 2) + ky * 0 : ℝ) : ℂ)) = 1 := by
    rw [sub_self, mul_zero, mul_zero, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [h0]
  have e1 : Complex.I * ((kx * (h / 2) + ky * 0 : ℝ) : ℂ) =
      Complex.I * ((kx * h / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : Complex.I * ((kx * (h / 2 - h / 2) + ky * (0 - h / 2) : ℝ) : ℂ) =
      -Complex.I * ((ky * h / 2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : Complex.I * ((kx * (h / 2 - h / 2) + ky * (0 + h / 2) : ℝ) : ℂ) =
      Complex.I * ((ky * h / 2 : ℝ) : ℂ) := by push_cast; ring
  have e4 : Complex.I * ((kx * (h / 2 + h / 2) + ky * (0 - h / 2) : ℝ) : ℂ) =
      Complex.I * ((kx * h - ky * h / 2 : ℝ) : ℂ) := by push_cast; ring
  have e5 : Complex.I * ((kx * (h / 2 + h / 2) + ky * (0 + h / 2) : ℝ) : ℂ) =
      Complex.I * ((kx * h + ky * h / 2 : ℝ) : ℂ) := by push_cast; ring
  have e6 : Complex.I * ((kx * (h / 2 + h / 2) + ky * 0 : ℝ) : ℂ) =
      Complex.I * ((kx * h : ℝ) : ℂ) := by push_cast; ring
  have e7 : Complex.I * ((kx * (h / 2) + ky * (0 - h / 2) : ℝ) : ℂ) =
      Complex.I * (((kx * h - ky * h) / 2 : ℝ) : ℂ) := by push_cast; ring
  have e8 : Complex.I * ((kx * (h / 2) + ky * (0 + h / 2) : ℝ) : ℂ) =
      Complex.I * (((kx * h + ky * h) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  ring

/-- Exact specialization of `centerFourierFactor` at the left cell center $(-h/2, 0)$
(`main.tex` L2433–2447). -/
theorem centerFourierFactor_left_cell (kx ky h : ℝ) :
    centerFourierFactor kx ky h (-(h / 2)) 0 = leftCenterPhase (kx * h) (ky * h) := by
  rw [centerFourierFactor_def, leftCenterPhase_def]
  have h0 : Complex.exp (Complex.I * ((kx * (-(h / 2) + h / 2) + ky * 0 : ℝ) : ℂ)) = 1 := by
    rw [neg_add_cancel, mul_zero, mul_zero, add_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
  rw [h0]
  have e1 : Complex.I * ((kx * -(h / 2) + ky * 0 : ℝ) : ℂ) =
      -Complex.I * ((kx * h / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : Complex.I * ((kx * (-(h / 2) - h / 2) + ky * (0 - h / 2) : ℝ) : ℂ) =
      -Complex.I * ((kx * h + ky * h / 2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : Complex.I * ((kx * (-(h / 2) - h / 2) + ky * (0 + h / 2) : ℝ) : ℂ) =
      Complex.I * ((-(kx * h) + ky * h / 2 : ℝ) : ℂ) := by push_cast; ring
  have e4 : Complex.I * ((kx * (-(h / 2) + h / 2) + ky * (0 - h / 2) : ℝ) : ℂ) =
      -Complex.I * ((ky * h / 2 : ℝ) : ℂ) := by push_cast; ring
  have e5 : Complex.I * ((kx * (-(h / 2) + h / 2) + ky * (0 + h / 2) : ℝ) : ℂ) =
      Complex.I * ((ky * h / 2 : ℝ) : ℂ) := by push_cast; ring
  have e6 : Complex.I * ((kx * (-(h / 2) - h / 2) + ky * 0 : ℝ) : ℂ) =
      -Complex.I * ((kx * h : ℝ) : ℂ) := by push_cast; ring
  have e7 : Complex.I * ((kx * -(h / 2) + ky * (0 - h / 2) : ℝ) : ℂ) =
      -Complex.I * (((kx * h + ky * h) / 2 : ℝ) : ℂ) := by push_cast; ring
  have e8 : Complex.I * ((kx * -(h / 2) + ky * (0 + h / 2) : ℝ) : ℂ) =
      Complex.I * (((-(kx * h) + ky * h) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  ring

/-- Reflection symmetry `rightCenterPhase (-ξ) η = leftCenterPhase ξ η`. -/
theorem rightCenterPhase_neg_left (ξ η : ℝ) :
    rightCenterPhase (-ξ) η = leftCenterPhase ξ η := by
  rw [rightCenterPhase_def, leftCenterPhase_def, cellSincFactor_neg_left]
  have e1 : Complex.I * ((-ξ / 2 : ℝ) : ℂ) = -Complex.I * ((ξ / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : Complex.I * ((-ξ - η / 2 : ℝ) : ℂ) = -Complex.I * ((ξ + η / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have e3 : Complex.I * ((-ξ : ℝ) : ℂ) = -Complex.I * (ξ : ℂ) := by push_cast; ring
  have e4 : Complex.I * (((-ξ - η) / 2 : ℝ) : ℂ) = -Complex.I * (((ξ + η) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, e2, e3, e4]
  ring

/-- Reflection symmetry `leftCenterPhase (-ξ) η = rightCenterPhase ξ η`. -/
theorem leftCenterPhase_neg_left (ξ η : ℝ) :
    leftCenterPhase (-ξ) η = rightCenterPhase ξ η := by
  rw [← rightCenterPhase_neg_left, neg_neg]

/-- Tangential evenness `rightCenterPhase ξ (-η) = rightCenterPhase ξ η`. -/
theorem rightCenterPhase_neg_right (ξ η : ℝ) :
    rightCenterPhase ξ (-η) = rightCenterPhase ξ η := by
  rw [rightCenterPhase_def, rightCenterPhase_def, cellSincFactor_neg_right]
  have e1 : -Complex.I * ((-η / 2 : ℝ) : ℂ) = Complex.I * ((η / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : Complex.I * ((-η / 2 : ℝ) : ℂ) = -Complex.I * ((η / 2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : ξ - -η / 2 = ξ + η / 2 := by ring
  have e4 : ξ + -η / 2 = ξ - η / 2 := by ring
  have e5 : (ξ - -η) / 2 = (ξ + η) / 2 := by ring
  have e6 : (ξ + -η) / 2 = (ξ - η) / 2 := by ring
  rw [e1, e2, e3, e4, e5, e6]
  ring

/-- Tangential evenness `leftCenterPhase ξ (-η) = leftCenterPhase ξ η`. -/
theorem leftCenterPhase_neg_right (ξ η : ℝ) :
    leftCenterPhase ξ (-η) = leftCenterPhase ξ η := by
  rw [← rightCenterPhase_neg_left, rightCenterPhase_neg_right, rightCenterPhase_neg_left]

private lemma star_exp_I_mul_ofReal (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma star_exp_neg_I_mul_ofReal (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]

/-- Complex-conjugation duality `leftCenterPhase ξ η = starRingEnd ℂ (rightCenterPhase ξ η)`. -/
theorem leftCenterPhase_eq_conj_rightCenterPhase (ξ η : ℝ) :
    leftCenterPhase ξ η = starRingEnd ℂ (rightCenterPhase ξ η) := by
  rw [rightCenterPhase_def, leftCenterPhase_def]
  simp only [map_mul, map_sub, map_add, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
    star_exp_I_mul_ofReal, star_exp_neg_I_mul_ofReal]
  have e1 : -Complex.I * ((ξ - η / 2 : ℝ) : ℂ) = Complex.I * ((-ξ + η / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have e2 : -Complex.I * (((ξ - η) / 2 : ℝ) : ℂ) = Complex.I * (((-ξ + η) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, e2]
  ring

/-- Complex-conjugation duality `rightCenterPhase ξ η = starRingEnd ℂ (leftCenterPhase ξ η)`. -/
theorem rightCenterPhase_eq_conj_leftCenterPhase (ξ η : ℝ) :
    rightCenterPhase ξ η = starRingEnd ℂ (leftCenterPhase ξ η) := by
  rw [leftCenterPhase_eq_conj_rightCenterPhase, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Right-cell $3 \times 3$ Fourier phase array $\Phi^R(\xi, \eta)$ relative to $P = (0, 0)$
(`main.tex` L2419–2424). -/
def phaseArrayR (ξ η : ℝ) (i j : Fin 3) : ℂ :=
  match i, j with
  | 0, 0 => Complex.exp (-Complex.I * ((η / 2 : ℝ) : ℂ))
  | 0, 1 => 1
  | 0, 2 => Complex.exp (Complex.I * ((η / 2 : ℝ) : ℂ))
  | 1, 0 => Complex.exp (Complex.I * (((ξ - η) / 2 : ℝ) : ℂ))
  | 1, 1 => rightCenterPhase ξ η
  | 1, 2 => Complex.exp (Complex.I * (((ξ + η) / 2 : ℝ) : ℂ))
  | 2, 0 => Complex.exp (Complex.I * ((ξ - η / 2 : ℝ) : ℂ))
  | 2, 1 => Complex.exp (Complex.I * (ξ : ℂ))
  | 2, 2 => Complex.exp (Complex.I * ((ξ + η / 2 : ℝ) : ℂ))

/-- Definitional equation for `phaseArrayR`. -/
theorem phaseArrayR_def (ξ η : ℝ) (i j : Fin 3) :
    phaseArrayR ξ η i j = match i, j with
      | 0, 0 => Complex.exp (-Complex.I * ((η / 2 : ℝ) : ℂ))
      | 0, 1 => 1
      | 0, 2 => Complex.exp (Complex.I * ((η / 2 : ℝ) : ℂ))
      | 1, 0 => Complex.exp (Complex.I * (((ξ - η) / 2 : ℝ) : ℂ))
      | 1, 1 => rightCenterPhase ξ η
      | 1, 2 => Complex.exp (Complex.I * (((ξ + η) / 2 : ℝ) : ℂ))
      | 2, 0 => Complex.exp (Complex.I * ((ξ - η / 2 : ℝ) : ℂ))
      | 2, 1 => Complex.exp (Complex.I * (ξ : ℂ))
      | 2, 2 => Complex.exp (Complex.I * ((ξ + η / 2 : ℝ) : ℂ)) := by rfl

/-- Left-cell $3 \times 3$ Fourier phase array $\Phi^L(\xi, \eta)$ relative to $P = (0, 0)$
(`main.tex` L2426–2431). -/
def phaseArrayL (ξ η : ℝ) (i j : Fin 3) : ℂ :=
  match i, j with
  | 0, 0 => Complex.exp (-Complex.I * ((ξ + η / 2 : ℝ) : ℂ))
  | 0, 1 => Complex.exp (-Complex.I * (ξ : ℂ))
  | 0, 2 => Complex.exp (Complex.I * ((-ξ + η / 2 : ℝ) : ℂ))
  | 1, 0 => Complex.exp (-Complex.I * (((ξ + η) / 2 : ℝ) : ℂ))
  | 1, 1 => leftCenterPhase ξ η
  | 1, 2 => Complex.exp (Complex.I * (((-ξ + η) / 2 : ℝ) : ℂ))
  | 2, 0 => Complex.exp (-Complex.I * ((η / 2 : ℝ) : ℂ))
  | 2, 1 => 1
  | 2, 2 => Complex.exp (Complex.I * ((η / 2 : ℝ) : ℂ))

/-- Definitional equation for `phaseArrayL`. -/
theorem phaseArrayL_def (ξ η : ℝ) (i j : Fin 3) :
    phaseArrayL ξ η i j = match i, j with
      | 0, 0 => Complex.exp (-Complex.I * ((ξ + η / 2 : ℝ) : ℂ))
      | 0, 1 => Complex.exp (-Complex.I * (ξ : ℂ))
      | 0, 2 => Complex.exp (Complex.I * ((-ξ + η / 2 : ℝ) : ℂ))
      | 1, 0 => Complex.exp (-Complex.I * (((ξ + η) / 2 : ℝ) : ℂ))
      | 1, 1 => leftCenterPhase ξ η
      | 1, 2 => Complex.exp (Complex.I * (((-ξ + η) / 2 : ℝ) : ℂ))
      | 2, 0 => Complex.exp (-Complex.I * ((η / 2 : ℝ) : ℂ))
      | 2, 1 => 1
      | 2, 2 => Complex.exp (Complex.I * ((η / 2 : ℝ) : ℂ)) := by rfl

/-- At $(\xi, \eta) = (0, 0)$, every entry of `phaseArrayR` equals `1`. -/
@[simp] theorem phaseArrayR_zero_zero (i j : Fin 3) : phaseArrayR 0 0 i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp [phaseArrayR]

/-- At $(\xi, \eta) = (0, 0)$, every entry of `phaseArrayL` equals `1`. -/
@[simp] theorem phaseArrayL_zero_zero (i j : Fin 3) : phaseArrayL 0 0 i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp [phaseArrayL]

/-- Mirror reflection `phaseArrayL ξ η i j = phaseArrayR (-ξ) η (Fin.rev i) j` across the vertical
edge $x = 0$. -/
theorem phaseArrayL_eq_phaseArrayR_neg_rev (ξ η : ℝ) (i j : Fin 3) :
    phaseArrayL ξ η i j = phaseArrayR (-ξ) η (Fin.rev i) j := by
  fin_cases i <;> fin_cases j <;> dsimp [phaseArrayL, phaseArrayR]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring
  · exact (rightCenterPhase_neg_left ξ η).symm

/-- Conjugation-reflection symmetry
`phaseArrayL ξ η i j = starRingEnd ℂ (phaseArrayR ξ (-η) (Fin.rev i) j)`. -/
theorem phaseArrayL_eq_conj_phaseArrayR_neg_rev (ξ η : ℝ) (i j : Fin 3) :
    phaseArrayL ξ η i j = starRingEnd ℂ (phaseArrayR ξ (-η) (Fin.rev i) j) := by
  fin_cases i <;> fin_cases j <;> dsimp [phaseArrayL, phaseArrayR]
  · rw [star_exp_I_mul_ofReal]; congr 1; push_cast; ring
  · rw [star_exp_I_mul_ofReal]
  · rw [star_exp_I_mul_ofReal]; congr 1; push_cast; ring
  · rw [star_exp_I_mul_ofReal]; congr 1; push_cast; ring
  · rw [rightCenterPhase_neg_right, leftCenterPhase_eq_conj_rightCenterPhase]
  · rw [star_exp_I_mul_ofReal]; congr 1; push_cast; ring
  · rw [star_exp_neg_I_mul_ofReal]; congr 1; push_cast; ring
  · exact (map_one _).symm
  · rw [star_exp_I_mul_ofReal]; congr 1; push_cast; ring

/-- Column-reversal symmetry `phaseArrayR ξ (-η) i (Fin.rev j) = phaseArrayR ξ η i j`. -/
theorem phaseArrayR_neg_right_rev_col (ξ η : ℝ) (i j : Fin 3) :
    phaseArrayR ξ (-η) i (Fin.rev j) = phaseArrayR ξ η i j :=
  match i, j with
  | 0, 0 => by dsimp [phaseArrayR]; congr 1; push_cast; ring
  | 0, 1 => rfl
  | 0, 2 => by dsimp [phaseArrayR]; congr 1; push_cast; ring
  | 1, 0 => rfl
  | 1, 1 => rightCenterPhase_neg_right ξ η
  | 1, 2 => by dsimp [phaseArrayR]; congr 1; push_cast; ring
  | 2, 0 => by dsimp [phaseArrayR]; congr 1; push_cast; ring
  | 2, 1 => rfl
  | 2, 2 => by dsimp [phaseArrayR]; congr 1; push_cast; ring

/-- Conservative 2D Simpson cell average of `phaseArrayR`: equals the exact right-cell Fourier
average $\sigma(\xi, \eta) e^{i\xi/2}$. -/
theorem simpsonAvg2D_phaseArrayR (ξ η : ℝ) :
    simpsonAvg2D (phaseArrayR ξ η) =
      (cellSincFactor ξ η : ℂ) * Complex.exp (Complex.I * ((ξ / 2 : ℝ) : ℂ)) := by
  rw [simpsonAvg2D_def]
  simp only [phaseArrayR, rightCenterPhase_def, Complex.real_smul]
  push_cast; ring

/-- Conservative 2D Simpson cell average of `phaseArrayL`: equals the exact left-cell Fourier
average $\sigma(\xi, \eta) e^{-i\xi/2}$. -/
theorem simpsonAvg2D_phaseArrayL (ξ η : ℝ) :
    simpsonAvg2D (phaseArrayL ξ η) =
      (cellSincFactor ξ η : ℂ) * Complex.exp (-Complex.I * ((ξ / 2 : ℝ) : ℂ)) := by
  rw [simpsonAvg2D_def]
  simp only [phaseArrayL, leftCenterPhase_def, Complex.real_smul]
  push_cast; ring

end Papers.arxiv_2605_12915

end
