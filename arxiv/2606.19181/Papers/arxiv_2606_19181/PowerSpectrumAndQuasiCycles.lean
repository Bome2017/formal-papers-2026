module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Di Patti, Duccio Fanelli, Perla
   Rosi, "Noise seeded oscillators: on the role of demographic fluctuations in a
   multi-populations model", arXiv:2606.19181 (v1), https://arxiv.org/abs/2606.19181v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2606_19181.JacobianAndLinearNoise

import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Linear Noise Power Spectrum, Denominator Identity, and Quasi-Cycle Suppression

This module formalizes Section 3 of Di Patti, Fanelli, and Rosi (`arXiv:2606.19181v1`), analyzing
the Fourier-space linear noise approximation around the deterministic fixed point
`(x^*, y^*, z^*) = (1/2, 1/2, α_z / δ_z)` and the suppression of noise-seeded oscillations by
the mediator species `Z`.

## Main declarations

* `Papers.arxiv_2606_19181.fourierResolvent3`,
  `Papers.arxiv_2606_19181.fourierResolvent3_eq_neg_jacobianSteadyState_sub`,
  `Papers.arxiv_2606_19181.fourier_linearLangevin_iff`,
  `Papers.arxiv_2606_19181.det_fourierResolvent3`,
  `Papers.arxiv_2606_19181.det_fourierResolvent3_ne_zero`,
  `Papers.arxiv_2606_19181.fourierResolvent3Inv`,
  `Papers.arxiv_2606_19181.fourierResolvent3_mul_inv`,
  `Papers.arxiv_2606_19181.inv_mul_fourierResolvent3`,
  `Papers.arxiv_2606_19181.fourierResolvent3_inv_eq`:
  the `3 × 3` complex Fourier resolvent `Φ(ω) = -J - i ω I₃`, linkage to
  `jacobianSteadyState`, equivalence with the Fourier-transformed linear Langevin equation,
  determinant, invertibility for all real frequencies `ω`, and explicit inverse matrix.
* `Papers.arxiv_2606_19181.denomCoeffA`, `Papers.arxiv_2606_19181.denomCoeffB`,
  `Papers.arxiv_2606_19181.denomCoeffCExact`, `Papers.arxiv_2606_19181.denomCoeffCPaper`,
  `Papers.arxiv_2606_19181.det_mul_conjTranspose_fourierResolvent3`,
  `Papers.arxiv_2606_19181.paper_denominatorP_ne_of_pos`,
  `Papers.arxiv_2606_19181.paper_denominatorP_benchmark_counterexample`:
  exact factorization of `det(Φ(ω)) * det(Φ(ω)ᴴ)` and counterexample showing that the printed
  coefficient `C` omits the square on `1 - γ * (α_z / δ_z)`.
* `Papers.arxiv_2606_19181.diagonalNoiseCov3`,
  `Papers.arxiv_2606_19181.diagonalNoiseCov3_eq_lnaDiffusionMatrix_mul_transpose`,
  `Papers.arxiv_2606_19181.powerSpectrum3`,
  `Papers.arxiv_2606_19181.powerSpectrum3_isHermitian`,
  `Papers.arxiv_2606_19181.powerSpectrum3_00_eq_div_det_mul_conj`,
  `Papers.arxiv_2606_19181.powerSpectrum3_11_eq_div_det_mul_conj`,
  `Papers.arxiv_2606_19181.powerSpectrum3_22_eq`,
  `Papers.arxiv_2606_19181.strictAntiOn_powerSpectrum3_22_re`:
  the Hermitian power spectral density matrix `P(ω) = Φ(ω)⁻¹ G Gᵀ (Φ(ω)⁻¹)ᴴ`, exact linkage to
  `lnaDiffusionMatrix`, common denominator representation of `P₁₁` and `P₂₂`, closed-form
  Lorentzian formula `P₃₃(ω) = 2 α_z / (δ_z^2 + ω^2)` for species `Z`, and strict monotonicity
  for `ω ≥ 0` showing that species `Z` exhibits no nonzero spectral peak.
* `Papers.arxiv_2606_19181.peakFreq3`,
  `Papers.arxiv_2606_19181.peakFreq3_sq_eq_denomCoeffA`,
  `Papers.arxiv_2606_19181.resonantTerm_minimized_at_peakFreq3`,
  `Papers.arxiv_2606_19181.peakFreq3_pos`,
  `Papers.arxiv_2606_19181.strictAntiOn_peakFreq3_gamma`,
  `Papers.arxiv_2606_19181.peakFreq3_zero`,
  `Papers.arxiv_2606_19181.tendsto_peakFreq3_suppression`:
  approximate quasi-cycle peak frequency `ω^* = (r / 4) (V₁ / V) (1 - γ^2 (α_z / δ_z)^2)`,
  positivity under the steepness constraint, strict decrease in `γ ≥ 0` from its uncoupled
  maximum at `γ = 0`, and convergence to `0` as `γ → δ_z / α_z`.

## Source correspondence

* `main_JComplex.tex`, Section 3 (lines 176–271):
  Eqs. `\eqref{eq:Lang_lin}`–`\eqref{eq:omegaPeak}`.

## Formalization Notes

* In `main_JComplex.tex` line 240 (the definition of `C` in Eq. `\eqref{eq:denominatorP}`), the
  factor `1 - γ * (α_z / δ_z)` appears to the first power instead of squared:
  `C_exact = (V₁ / V)^4 * (1 + γ * (α_z / δ_z))^4 * (1 + (r^2 / 8) * (1 - γ * (α_z / δ_z))^2)`.
  See `det_mul_conjTranspose_fourierResolvent3`, `paper_denominatorP_ne_of_pos`, and
  `paper_denominatorP_benchmark_counterexample`.
-/

public section

namespace Papers.arxiv_2606_19181

open scoped ComplexConjugate Matrix

noncomputable section

/-! ### Fourier resolvent matrix `Φ(ω)` and its explicit inverse -/

/-- The `3 × 3` complex Fourier resolvent matrix `Φ(ω) = -J - i ω I₃` linearized about the
equilibrium `(1/2, 1/2, α_z / δ_z)` in rescaled time `τ₁ = t / V₁`. -/
def fourierResolvent3 (r γ α_z δ_z V V₁ ω : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I,
        ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ),
        ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)],
      ![-((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ),
        ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I,
        ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)],
      ![0, 0, ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I]]

lemma fourierResolvent3_def (r γ α_z δ_z V V₁ ω : ℝ) :
    fourierResolvent3 r γ α_z δ_z V V₁ ω =
      Matrix.of
        ![![((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I,
            ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ),
            ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)],
          ![-((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ),
            ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I,
            ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)],
          ![0, 0, ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I]] := by
  simp only [fourierResolvent3]

/-- Identification of `fourierResolvent3` with `-J - (i ω) • I₃`, where `J` is the steady-state
Jacobian `jacobianSteadyState`. -/
theorem fourierResolvent3_eq_neg_jacobianSteadyState_sub (r γ α_z δ_z V V₁ ω : ℝ) :
    fourierResolvent3 r γ α_z δ_z V V₁ ω =
      -(jacobianSteadyState r γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) -
        (Complex.I * Complex.ofReal ω) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fourierResolvent3_def, jacobianSteadyState_def, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul, ↓reduceIte, mul_one, Complex.coe_algebraMap] <;>
    push_cast <;>
    ring_nf

/-- Equivalence between the Fourier-transformed linear Langevin system
`-(i ω) • ζ = J *ᵥ ζ + G *ᵥ l` and the resolvent linear system `Φ(ω) *ᵥ ζ = G *ᵥ l`. -/
theorem fourier_linearLangevin_iff (r γ α_z δ_z V V₁ ω : ℝ) (ζ l : Fin 3 → ℂ) :
    -(Complex.I * Complex.ofReal ω) • ζ =
        (jacobianSteadyState r γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ ζ +
          (lnaDiffusionMatrix γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ l ↔
      fourierResolvent3 r γ α_z δ_z V V₁ ω *ᵥ ζ =
        (lnaDiffusionMatrix γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ l := by
  rw [fourierResolvent3_eq_neg_jacobianSteadyState_sub]
  simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor <;> intro h
  · calc
      -((jacobianSteadyState r γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ ζ) -
          (Complex.I * Complex.ofReal ω) • ζ
        = -((jacobianSteadyState r γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ ζ) +
            (-(Complex.I * Complex.ofReal ω) • ζ) := by
          rw [sub_eq_add_neg, neg_smul]
      _ = -((jacobianSteadyState r γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ ζ) +
            ((jacobianSteadyState r γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ ζ +
              (lnaDiffusionMatrix γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ l) := by
          rw [h]
      _ = (lnaDiffusionMatrix γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ l := by abel
  · calc
      -(Complex.I * Complex.ofReal ω) • ζ
        = (jacobianSteadyState r γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ ζ +
            (-((jacobianSteadyState r γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ ζ) -
              (Complex.I * Complex.ofReal ω) • ζ) := by
          rw [neg_smul]
          abel
      _ = (jacobianSteadyState r γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ ζ +
            (lnaDiffusionMatrix γ α_z δ_z V V₁).map (algebraMap ℝ ℂ) *ᵥ l := by
          rw [h]

/-- Determinant of the `3 × 3` complex Fourier resolvent `Φ(ω)`. -/
theorem det_fourierResolvent3 (r γ α_z δ_z V V₁ ω : ℝ) :
    (fourierResolvent3 r γ α_z δ_z V V₁ ω).det =
      (((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
        ((((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I) ^ 2 +
          (((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ)) ^ 2) := by
  rw [fourierResolvent3_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma resolvent_z3_ne_zero {δ_z : ℝ} (hδ : 0 < δ_z) (ω : ℝ) :
    (((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.zero_re] at hre
  linarith

private lemma resolvent_d2_ne_zero {a₀ : ℝ} (ha : 0 < a₀) (w₀ ω : ℝ) :
    (((a₀ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) ^ 2 + ((w₀ : ℝ) : ℂ) ^ 2 ≠ 0 := by
  intro h
  by_cases hω : ω = 0
  · subst hω
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, sq, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    have ha2 : 0 < a₀ * a₀ := mul_pos ha ha
    have hw2 : 0 ≤ w₀ * w₀ := mul_self_nonneg w₀
    linarith
  · have him := congrArg Complex.im h
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
      sub_zero, Complex.sub_im, zero_sub, mul_neg, add_zero, Complex.zero_im] at him
    have hne : -2 * a₀ * ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt ha)) hω
    apply hne
    linarith

/-- Nonvanishing of `det Φ(ω)` for every real frequency `ω` in the physical parameter regime. -/
theorem det_fourierResolvent3_ne_zero {r γ α_z δ_z V V₁ : ℝ}
    (hδ : 0 < δ_z) (hα : 0 ≤ α_z) (hγ : 0 ≤ γ) (hV : 0 < V) (hV₁ : 0 < V₁) (ω : ℝ) :
    (fourierResolvent3 r γ α_z δ_z V V₁ ω).det ≠ 0 := by
  rw [det_fourierResolvent3]
  have ha : 0 < V₁ / V * (1 + γ * (α_z / δ_z)) := by positivity
  exact mul_ne_zero (resolvent_z3_ne_zero hδ ω) (resolvent_d2_ne_zero ha _ ω)

/-- Explicit inverse `Φ(ω)⁻¹` of the `3 × 3` complex Fourier resolvent matrix. -/
def fourierResolvent3Inv (r γ α_z δ_z V V₁ ω : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a : ℂ := ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  let w : ℂ := ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ)
  let c : ℂ := ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)
  let z3 : ℂ := ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  let d2 : ℂ := a ^ 2 + w ^ 2
  Matrix.of
    ![![a / d2, -w / d2, -c * (a - w) / (z3 * d2)],
      ![w / d2, a / d2, -c * (w + a) / (z3 * d2)],
      ![0, 0, z3⁻¹]]

lemma fourierResolvent3Inv_def (r γ α_z δ_z V V₁ ω : ℝ) :
    fourierResolvent3Inv r γ α_z δ_z V V₁ ω =
      let a : ℂ := ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I
      let w : ℂ := ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ)
      let c : ℂ := ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)
      let z3 : ℂ := ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I
      let d2 : ℂ := a ^ 2 + w ^ 2
      Matrix.of
        ![![a / d2, -w / d2, -c * (a - w) / (z3 * d2)],
          ![w / d2, a / d2, -c * (w + a) / (z3 * d2)],
          ![0, 0, z3⁻¹]] := by
  simp only [fourierResolvent3Inv]

/-- Right inverse identity `Φ(ω) * Φ(ω)⁻¹ = 1`. -/
theorem fourierResolvent3_mul_inv {r γ α_z δ_z V V₁ : ℝ}
    (hδ : 0 < δ_z) (hα : 0 ≤ α_z) (hγ : 0 ≤ γ) (hV : 0 < V) (hV₁ : 0 < V₁) (ω : ℝ) :
    fourierResolvent3 r γ α_z δ_z V V₁ ω * fourierResolvent3Inv r γ α_z δ_z V V₁ ω = 1 := by
  have ha : 0 < V₁ / V * (1 + γ * (α_z / δ_z)) := by positivity
  rw [fourierResolvent3_def, fourierResolvent3Inv_def]
  set z1 : ℂ := ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  set w : ℂ := ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ)
  set c : ℂ := ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)
  set z3 : ℂ := ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  have hz3 : z3 ≠ 0 := resolvent_z3_ne_zero hδ ω
  have hd2 : z1 ^ 2 + w ^ 2 ≠ 0 := resolvent_d2_ne_zero ha _ ω
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_ne_one,
      one_ne_zero, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hz3, hd2] <;>
    ring

/-- Left inverse identity `Φ(ω)⁻¹ * Φ(ω) = 1`. -/
theorem inv_mul_fourierResolvent3 {r γ α_z δ_z V V₁ : ℝ}
    (hδ : 0 < δ_z) (hα : 0 ≤ α_z) (hγ : 0 ≤ γ) (hV : 0 < V) (hV₁ : 0 < V₁) (ω : ℝ) :
    fourierResolvent3Inv r γ α_z δ_z V V₁ ω * fourierResolvent3 r γ α_z δ_z V V₁ ω = 1 := by
  have ha : 0 < V₁ / V * (1 + γ * (α_z / δ_z)) := by positivity
  rw [fourierResolvent3_def, fourierResolvent3Inv_def]
  set z1 : ℂ := ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  set w : ℂ := ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ)
  set c : ℂ := ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)
  set z3 : ℂ := ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  have hz3 : z3 ≠ 0 := resolvent_z3_ne_zero hδ ω
  have hd2 : z1 ^ 2 + w ^ 2 ≠ 0 := resolvent_d2_ne_zero ha _ ω
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_ne_one,
      one_ne_zero, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hz3, hd2] <;>
    ring

/-- Identification of the Mathlib matrix inverse `(Φ(ω))⁻¹` with `fourierResolvent3Inv`. -/
theorem fourierResolvent3_inv_eq {r γ α_z δ_z V V₁ : ℝ}
    (hδ : 0 < δ_z) (hα : 0 ≤ α_z) (hγ : 0 ≤ γ) (hV : 0 < V) (hV₁ : 0 < V₁) (ω : ℝ) :
    (fourierResolvent3 r γ α_z δ_z V V₁ ω)⁻¹ = fourierResolvent3Inv r γ α_z δ_z V V₁ ω :=
  Matrix.inv_eq_right_inv (fourierResolvent3_mul_inv hδ hα hγ hV hV₁ ω)

/-! ### Denominator factorization identity and erratum counterexample -/

/-- Coefficient `A = (r^2 / 16) (V₁^2 / V^2) (1 - γ^2 (α_z / δ_z)^2)^2` in the power spectrum
denominator factorization. -/
def denomCoeffA (r γ α_z δ_z V V₁ : ℝ) : ℝ :=
  (r ^ 2 / 16) * (V₁ ^ 2 / V ^ 2) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) ^ 2

/-- Coefficient `B = (V₁^2 / V^2) (1 + γ (α_z / δ_z))^2` in the power spectrum denominator
factorization. -/
def denomCoeffB (γ α_z δ_z V V₁ : ℝ) : ℝ :=
  (V₁ ^ 2 / V ^ 2) * (1 + γ * (α_z / δ_z)) ^ 2

/-- Corrected constant term `C_exact` in `det(Φ(ω)) * det(Φ(ω)ᴴ)` with squared factor
`(1 - γ (α_z / δ_z))^2`. -/
def denomCoeffCExact (r γ α_z δ_z V V₁ : ℝ) : ℝ :=
  (V₁ ^ 4 / V ^ 4) * (1 + γ * (α_z / δ_z)) ^ 4 *
    (1 + (r ^ 2 / 8) * (1 - γ * (α_z / δ_z)) ^ 2)

/-- Printed constant term `C` in the power-spectrum denominator, which has a first-power
factor `1 - γ (α_z / δ_z)` instead of `(1 - γ (α_z / δ_z))^2`. -/
def denomCoeffCPaper (r γ α_z δ_z V V₁ : ℝ) : ℝ :=
  (V₁ ^ 4 / V ^ 4) * (1 + γ * (α_z / δ_z)) ^ 4 *
    (1 + (r ^ 2 / 8) * (1 - γ * (α_z / δ_z)))

lemma denomCoeffA_def (r γ α_z δ_z V V₁ : ℝ) :
    denomCoeffA r γ α_z δ_z V V₁ =
      (r ^ 2 / 16) * (V₁ ^ 2 / V ^ 2) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) ^ 2 := by
  simp only [denomCoeffA]

lemma denomCoeffB_def (γ α_z δ_z V V₁ : ℝ) :
    denomCoeffB γ α_z δ_z V V₁ = (V₁ ^ 2 / V ^ 2) * (1 + γ * (α_z / δ_z)) ^ 2 := by
  simp only [denomCoeffB]

lemma denomCoeffCExact_def (r γ α_z δ_z V V₁ : ℝ) :
    denomCoeffCExact r γ α_z δ_z V V₁ =
      (V₁ ^ 4 / V ^ 4) * (1 + γ * (α_z / δ_z)) ^ 4 *
        (1 + (r ^ 2 / 8) * (1 - γ * (α_z / δ_z)) ^ 2) := by
  simp only [denomCoeffCExact]

lemma denomCoeffCPaper_def (r γ α_z δ_z V V₁ : ℝ) :
    denomCoeffCPaper r γ α_z δ_z V V₁ =
      (V₁ ^ 4 / V ^ 4) * (1 + γ * (α_z / δ_z)) ^ 4 *
        (1 + (r ^ 2 / 8) * (1 - γ * (α_z / δ_z))) := by
  simp only [denomCoeffCPaper]

private lemma complex_factor_mul_conj (δ a w ω : ℝ) :
    (((δ : ℂ) - (ω : ℂ) * Complex.I) *
        ((((a : ℂ) - (ω : ℂ) * Complex.I) ^ 2 + (w : ℂ) ^ 2))) *
      (((δ : ℂ) + (ω : ℂ) * Complex.I) *
        ((((a : ℂ) + (ω : ℂ) * Complex.I) ^ 2 + (w : ℂ) ^ 2))) =
      (((δ ^ 2 + ω ^ 2) * ((a ^ 2 - ω ^ 2 + w ^ 2) ^ 2 + 4 * a ^ 2 * ω ^ 2) : ℝ) : ℂ) := by
  have h1 : (((δ : ℂ) - (ω : ℂ) * Complex.I) * ((δ : ℂ) + (ω : ℂ) * Complex.I)) =
      (δ : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by
    calc
      (((δ : ℂ) - (ω : ℂ) * Complex.I) * ((δ : ℂ) + (ω : ℂ) * Complex.I))
        = (δ : ℂ) ^ 2 - (ω : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (δ : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have h2 :
      ((((a : ℂ) - (ω : ℂ) * Complex.I) ^ 2 + (w : ℂ) ^ 2) *
        (((a : ℂ) + (ω : ℂ) * Complex.I) ^ 2 + (w : ℂ) ^ 2)) =
      (((a : ℂ) ^ 2 - (ω : ℂ) ^ 2 + (w : ℂ) ^ 2) ^ 2 + 4 * (a : ℂ) ^ 2 * (ω : ℂ) ^ 2) := by
    calc
      ((((a : ℂ) - (ω : ℂ) * Complex.I) ^ 2 + (w : ℂ) ^ 2) *
          (((a : ℂ) + (ω : ℂ) * Complex.I) ^ 2 + (w : ℂ) ^ 2))
        = ((a : ℂ) ^ 2 + (ω : ℂ) ^ 2 * Complex.I ^ 2 + (w : ℂ) ^ 2) ^ 2 -
            4 * (a : ℂ) ^ 2 * (ω : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((a : ℂ) ^ 2 - (ω : ℂ) ^ 2 + (w : ℂ) ^ 2) ^ 2 + 4 * (a : ℂ) ^ 2 * (ω : ℂ) ^ 2 := by
        rw [Complex.I_sq]; ring
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  calc
    (((δ : ℂ) - (ω : ℂ) * Complex.I) *
        ((((a : ℂ) - (ω : ℂ) * Complex.I) ^ 2 + (w : ℂ) ^ 2))) *
      (((δ : ℂ) + (ω : ℂ) * Complex.I) *
        ((((a : ℂ) + (ω : ℂ) * Complex.I) ^ 2 + (w : ℂ) ^ 2)))
      = (((δ : ℂ) - (ω : ℂ) * Complex.I) * ((δ : ℂ) + (ω : ℂ) * Complex.I)) *
          ((((a : ℂ) - (ω : ℂ) * Complex.I) ^ 2 + (w : ℂ) ^ 2) *
            (((a : ℂ) + (ω : ℂ) * Complex.I) ^ 2 + (w : ℂ) ^ 2)) := by ring
    _ = ((δ : ℂ) ^ 2 + (ω : ℂ) ^ 2) *
          (((a : ℂ) ^ 2 - (ω : ℂ) ^ 2 + (w : ℂ) ^ 2) ^ 2 + 4 * (a : ℂ) ^ 2 * (ω : ℂ) ^ 2) := by
        rw [h1, h2]

/-- Exact factorization of `det(Φ(ω)) * det(Φ(ω)ᴴ)` for all real parameters and frequencies. -/
theorem det_mul_conjTranspose_fourierResolvent3 (r γ α_z δ_z V V₁ ω : ℝ) :
    (fourierResolvent3 r γ α_z δ_z V V₁ ω).det *
        (fourierResolvent3 r γ α_z δ_z V V₁ ω)ᴴ.det =
      (((δ_z ^ 2 + ω ^ 2) *
          ((ω ^ 2 - denomCoeffA r γ α_z δ_z V V₁) ^ 2 +
            2 * ω ^ 2 * denomCoeffB γ α_z δ_z V V₁ +
            denomCoeffCExact r γ α_z δ_z V V₁) : ℝ) : ℂ) := by
  rw [Matrix.det_conjTranspose, det_fourierResolvent3]
  set a₀ : ℝ := V₁ / V * (1 + γ * (α_z / δ_z))
  set w₀ : ℝ := V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)
  have hstar :
      star ((((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
        ((((a₀ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) ^ 2 + ((w₀ : ℝ) : ℂ) ^ 2)) =
      (((δ_z : ℝ) : ℂ) + (ω : ℂ) * Complex.I) *
        ((((a₀ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) ^ 2 + ((w₀ : ℝ) : ℂ) ^ 2) := by
    simp only [Complex.star_def, map_mul, map_add, map_sub, map_pow, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  rw [hstar, complex_factor_mul_conj]
  congr 1
  simp only [a₀, w₀, denomCoeffA_def, denomCoeffB_def, denomCoeffCExact_def]
  ring

/-- Strict inequality `C_exact < C_paper` in the positive physical coupling regime
`0 < γ * (α_z / δ_z) < 1`. -/
lemma denomCoeffCExact_lt_denomCoeffCPaper {r γ α_z δ_z V V₁ : ℝ}
    (hr : 0 < r) (hγ : 0 < γ) (hα : 0 < α_z) (hδ : 0 < δ_z) (hV : 0 < V) (hV₁ : 0 < V₁)
    (hcond : 0 < 1 - γ * (α_z / δ_z)) :
    denomCoeffCExact r γ α_z δ_z V V₁ < denomCoeffCPaper r γ α_z δ_z V V₁ := by
  rw [denomCoeffCExact_def, denomCoeffCPaper_def]
  set u := γ * (α_z / δ_z)
  have hu_pos : 0 < u := by positivity
  have h1u_pos : 0 < 1 - u := hcond
  have hsq : (1 - u) ^ 2 < 1 - u := by nlinarith
  have hfac : 0 < (V₁ ^ 4 / V ^ 4) * (1 + u) ^ 4 := by positivity
  have hr2 : 0 < r ^ 2 / 8 := by positivity
  have hterm : (r ^ 2 / 8) * (1 - u) ^ 2 < (r ^ 2 / 8) * (1 - u) :=
    mul_lt_mul_of_pos_left hsq hr2
  exact mul_lt_mul_of_pos_left (by linarith) hfac

/-- Discrepancy of the printed denominator formula for every real frequency `ω` whenever
`0 < r, γ, α_z, δ_z, V, V₁` and `0 < 1 - γ * (α_z / δ_z)`. -/
theorem paper_denominatorP_ne_of_pos {r γ α_z δ_z V V₁ : ℝ}
    (hr : 0 < r) (hγ : 0 < γ) (hα : 0 < α_z) (hδ : 0 < δ_z) (hV : 0 < V) (hV₁ : 0 < V₁)
    (hcond : 0 < 1 - γ * (α_z / δ_z)) (ω : ℝ) :
    (fourierResolvent3 r γ α_z δ_z V V₁ ω).det *
        (fourierResolvent3 r γ α_z δ_z V V₁ ω)ᴴ.det ≠
      (((δ_z ^ 2 + ω ^ 2) *
          ((ω ^ 2 - denomCoeffA r γ α_z δ_z V V₁) ^ 2 +
            2 * ω ^ 2 * denomCoeffB γ α_z δ_z V V₁ +
            denomCoeffCPaper r γ α_z δ_z V V₁) : ℝ) : ℂ) := by
  rw [det_mul_conjTranspose_fourierResolvent3]
  intro h
  have hreal := Complex.ofReal_inj.mp h
  have hC := denomCoeffCExact_lt_denomCoeffCPaper hr hγ hα hδ hV hV₁ hcond
  have hfreq : 0 < δ_z ^ 2 + ω ^ 2 := by positivity
  nlinarith

/-- Exact rational value of `denomCoeffCExact` at the benchmark parameter tuple
`(r, γ, α_z, δ_z, V, V₁) = (50, 0.9, 0.4, 0.8, 200, 100)`. -/
theorem denomCoeffCExact_benchmark_eq :
    denomCoeffCExact 50 0.9 0.4 0.8 200 100 = 2162158017 / 81920000 := by
  rw [denomCoeffCExact_def]
  norm_num

/-- Exact rational value of `denomCoeffCPaper` at the benchmark parameter tuple
`(r, γ, α_z, δ_z, V, V₁) = (50, 0.9, 0.4, 0.8, 200, 100)`. -/
theorem denomCoeffCPaper_benchmark_eq :
    denomCoeffCPaper 50 0.9 0.4 0.8 200 100 = 978169623 / 20480000 := by
  rw [denomCoeffCPaper_def]
  norm_num

/-- Explicit counterexample to the printed denominator formula at the benchmark parameters
`(r, γ, α_z, δ_z, V, V₁) = (50, 0.9, 0.4, 0.8, 200, 100)` for all frequencies `ω`. -/
theorem paper_denominatorP_benchmark_counterexample (ω : ℝ) :
    (fourierResolvent3 50 0.9 0.4 0.8 200 100 ω).det *
        (fourierResolvent3 50 0.9 0.4 0.8 200 100 ω)ᴴ.det ≠
      (((0.8 ^ 2 + ω ^ 2) *
          ((ω ^ 2 - denomCoeffA 50 0.9 0.4 0.8 200 100) ^ 2 +
            2 * ω ^ 2 * denomCoeffB 0.9 0.4 0.8 200 100 +
            denomCoeffCPaper 50 0.9 0.4 0.8 200 100) : ℝ) : ℂ) :=
  paper_denominatorP_ne_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ω

/-! ### Power spectral density matrix `P(ω)` and Lorentzian spectrum of species `Z` -/

/-- Diagonal noise covariance matrix `G Gᵀ` evaluated at the equilibrium
`(1/2, 1/2, α_z / δ_z)`. -/
def diagonalNoiseCov3 (γ α_z δ_z V V₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal
    ![(((V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ),
      (((V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ),
      ((2 * α_z : ℝ) : ℂ)]

lemma diagonalNoiseCov3_def (γ α_z δ_z V V₁ : ℝ) :
    diagonalNoiseCov3 γ α_z δ_z V V₁ =
      Matrix.diagonal
        ![(((V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ),
          (((V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ),
          ((2 * α_z : ℝ) : ℂ)] := by
  simp only [diagonalNoiseCov3]

/-- Identification of `diagonalNoiseCov3` with the complexified outer product `G * Gᵀ` of the
linear noise approximation diffusion matrix `lnaDiffusionMatrix` for `0 ≤ γ`, `0 ≤ α_z`, `0 < δ_z`.
-/
theorem diagonalNoiseCov3_eq_lnaDiffusionMatrix_mul_transpose {γ α_z δ_z : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 ≤ α_z) (hδ : 0 < δ_z) (V V₁ : ℝ) :
    diagonalNoiseCov3 γ α_z δ_z V V₁ =
      (lnaDiffusionMatrix γ α_z δ_z V V₁ *
        (lnaDiffusionMatrix γ α_z δ_z V V₁).transpose).map (algebraMap ℝ ℂ) := by
  rw [lnaDiffusionMatrix_mul_transpose hγ hα hδ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalNoiseCov3_def]

private lemma diagonalNoiseCov3_conjTranspose (γ α_z δ_z V V₁ : ℝ) :
    (diagonalNoiseCov3 γ α_z δ_z V V₁)ᴴ = diagonalNoiseCov3 γ α_z δ_z V V₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalNoiseCov3_def]

/-- Linear noise power spectral density matrix `P(ω) = Φ(ω)⁻¹ G Gᵀ (Φ(ω)⁻¹)ᴴ`. -/
def powerSpectrum3 (r γ α_z δ_z V V₁ ω : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fourierResolvent3Inv r γ α_z δ_z V V₁ ω *
    diagonalNoiseCov3 γ α_z δ_z V V₁ *
    (fourierResolvent3Inv r γ α_z δ_z V V₁ ω)ᴴ

lemma powerSpectrum3_def (r γ α_z δ_z V V₁ ω : ℝ) :
    powerSpectrum3 r γ α_z δ_z V V₁ ω =
      fourierResolvent3Inv r γ α_z δ_z V V₁ ω *
        diagonalNoiseCov3 γ α_z δ_z V V₁ *
        (fourierResolvent3Inv r γ α_z δ_z V V₁ ω)ᴴ := by
  simp only [powerSpectrum3]

/-- Hermitian symmetry `P(ω)ᴴ = P(ω)` of the linear noise power spectral density matrix. -/
theorem powerSpectrum3_isHermitian (r γ α_z δ_z V V₁ ω : ℝ) :
    (powerSpectrum3 r γ α_z δ_z V V₁ ω).IsHermitian := by
  rw [Matrix.IsHermitian, powerSpectrum3_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, diagonalNoiseCov3_conjTranspose, Matrix.mul_assoc]

/-- Common-denominator representation of the excitatory diagonal spectrum `P₁₁(ω)` over
`det(Φ(ω)) * det(Φ(ω)ᴴ)`. -/
theorem powerSpectrum3_00_eq_div_det_mul_conj {r γ α_z δ_z V V₁ : ℝ}
    (hδ : 0 < δ_z) (hα : 0 ≤ α_z) (hγ : 0 ≤ γ) (hV : 0 < V) (hV₁ : 0 < V₁) (ω : ℝ) :
    let a : ℂ := ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    let w : ℂ := ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ)
    let c : ℂ := ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)
    let z3 : ℂ := ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    let g1 : ℂ := (((V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ)
    let g3 : ℂ := ((2 * α_z : ℝ) : ℂ)
    powerSpectrum3 r γ α_z δ_z V V₁ ω 0 0 =
      ((a * z3) * g1 * star (a * z3) + (-w * z3) * g1 * star (-w * z3) +
        (-c * (a - w)) * g3 * star (-c * (a - w))) /
        ((fourierResolvent3 r γ α_z δ_z V V₁ ω).det *
          (fourierResolvent3 r γ α_z δ_z V V₁ ω)ᴴ.det) := by
  dsimp only
  set a : ℂ := ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  set w : ℂ := ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ)
  set c : ℂ := ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)
  set z3 : ℂ := ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  set d2 : ℂ := a ^ 2 + w ^ 2
  set g1 : ℂ := (((V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ)
  set g3 : ℂ := ((2 * α_z : ℝ) : ℂ)
  have ha0 : 0 < V₁ / V * (1 + γ * (α_z / δ_z)) := by positivity
  have hz3 : z3 ≠ 0 := resolvent_z3_ne_zero hδ ω
  have hd2 : d2 ≠ 0 := resolvent_d2_ne_zero ha0 _ ω
  have hdet : (fourierResolvent3 r γ α_z δ_z V V₁ ω).det = z3 * d2 :=
    det_fourierResolvent3 r γ α_z δ_z V V₁ ω
  rw [Matrix.det_conjTranspose, hdet]
  simp only [powerSpectrum3_def, fourierResolvent3Inv_def, diagonalNoiseCov3_def,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte,
    mul_zero, add_zero, zero_add]
  have ha_eq : ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I = a := rfl
  have hw_eq : ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ) = w := rfl
  have hc_eq : ((γ * (V₁ / (2 * V)) : ℝ) : ℂ) = c := rfl
  have hz3_eq : ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I = z3 := rfl
  have hd2_eq : a ^ 2 + w ^ 2 = d2 := rfl
  have hg1_eq : (((V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) = g1 := rfl
  have hg3_eq : ((2 * α_z : ℝ) : ℂ) = g3 := rfl
  simp only [ha_eq, hw_eq, hc_eq, hz3_eq, hd2_eq, hg1_eq, hg3_eq, star_mul', star_div₀]
  have hsz3 : star z3 ≠ 0 := star_ne_zero.mpr hz3
  have hsd2 : star d2 ≠ 0 := star_ne_zero.mpr hd2
  field_simp [hz3, hd2, hsz3, hsd2]

/-- Common-denominator representation of the inhibitory diagonal spectrum `P₂₂(ω)` over
`det(Φ(ω)) * det(Φ(ω)ᴴ)`. -/
theorem powerSpectrum3_11_eq_div_det_mul_conj {r γ α_z δ_z V V₁ : ℝ}
    (hδ : 0 < δ_z) (hα : 0 ≤ α_z) (hγ : 0 ≤ γ) (hV : 0 < V) (hV₁ : 0 < V₁) (ω : ℝ) :
    let a : ℂ := ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    let w : ℂ := ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ)
    let c : ℂ := ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)
    let z3 : ℂ := ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    let g1 : ℂ := (((V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ)
    let g3 : ℂ := ((2 * α_z : ℝ) : ℂ)
    powerSpectrum3 r γ α_z δ_z V V₁ ω 1 1 =
      ((w * z3) * g1 * star (w * z3) + (a * z3) * g1 * star (a * z3) +
        (-c * (w + a)) * g3 * star (-c * (w + a))) /
        ((fourierResolvent3 r γ α_z δ_z V V₁ ω).det *
          (fourierResolvent3 r γ α_z δ_z V V₁ ω)ᴴ.det) := by
  dsimp only
  set a : ℂ := ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  set w : ℂ := ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ)
  set c : ℂ := ((γ * (V₁ / (2 * V)) : ℝ) : ℂ)
  set z3 : ℂ := ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  set d2 : ℂ := a ^ 2 + w ^ 2
  set g1 : ℂ := (((V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ)
  set g3 : ℂ := ((2 * α_z : ℝ) : ℂ)
  have ha0 : 0 < V₁ / V * (1 + γ * (α_z / δ_z)) := by positivity
  have hz3 : z3 ≠ 0 := resolvent_z3_ne_zero hδ ω
  have hd2 : d2 ≠ 0 := resolvent_d2_ne_zero ha0 _ ω
  have hdet : (fourierResolvent3 r γ α_z δ_z V V₁ ω).det = z3 * d2 :=
    det_fourierResolvent3 r γ α_z δ_z V V₁ ω
  rw [Matrix.det_conjTranspose, hdet]
  simp only [powerSpectrum3_def, fourierResolvent3Inv_def, diagonalNoiseCov3_def,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte,
    mul_zero, add_zero, zero_add]
  have ha_eq : ((V₁ / V * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) - (ω : ℂ) * Complex.I = a := rfl
  have hw_eq : ((V₁ / V * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) : ℝ) : ℂ) = w := rfl
  have hc_eq : ((γ * (V₁ / (2 * V)) : ℝ) : ℂ) = c := rfl
  have hz3_eq : ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I = z3 := rfl
  have hd2_eq : a ^ 2 + w ^ 2 = d2 := rfl
  have hg1_eq : (((V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) : ℝ) : ℂ) = g1 := rfl
  have hg3_eq : ((2 * α_z : ℝ) : ℂ) = g3 := rfl
  simp only [ha_eq, hw_eq, hc_eq, hz3_eq, hd2_eq, hg1_eq, hg3_eq, star_mul', star_div₀]
  have hsz3 : star z3 ≠ 0 := star_ne_zero.mpr hz3
  have hsd2 : star d2 ≠ 0 := star_ne_zero.mpr hd2
  field_simp [hz3, hd2, hsz3, hsd2]

/-- Exact closed-form power spectral density `P₃₃(ω) = 2 α_z / (δ_z^2 + ω^2)` for species `Z`. -/
theorem powerSpectrum3_22_eq (r γ α_z δ_z V V₁ ω : ℝ) (hδ : 0 < δ_z) :
    powerSpectrum3 r γ α_z δ_z V V₁ ω 2 2 =
      ((2 * α_z / (δ_z ^ 2 + ω ^ 2) : ℝ) : ℂ) := by
  rw [powerSpectrum3_def]
  simp only [fourierResolvent3Inv_def, diagonalNoiseCov3_def, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, zero_add]
  set z3 : ℂ := ((δ_z : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  have hz3 : z3 ≠ 0 := resolvent_z3_ne_zero hδ ω
  have hstar_z3 : star z3 ≠ 0 := star_ne_zero.mpr hz3
  have hprod : z3 * star z3 = ((δ_z ^ 2 + ω ^ 2 : ℝ) : ℂ) := by
    simp only [z3, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_add, Complex.ofReal_pow]
    calc
      (((δ_z : ℂ) - (ω : ℂ) * Complex.I) * ((δ_z : ℂ) - (ω : ℂ) * -Complex.I))
        = (δ_z : ℂ) ^ 2 - (ω : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (δ_z : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [star_inv₀, Complex.ofReal_div]
  calc
    z3⁻¹ * ((2 * α_z : ℝ) : ℂ) * (star z3)⁻¹
      = ((2 * α_z : ℝ) : ℂ) / (z3 * star z3) := by
        rw [div_eq_mul_inv, mul_inv]
        ring
    _ = ((2 * α_z : ℝ) : ℂ) / ((δ_z ^ 2 + ω ^ 2 : ℝ) : ℂ) := by
        rw [hprod]

/-- Real part of the species-`Z` power spectral density entry `P₃₃(ω)`. -/
lemma powerSpectrum3_22_re_eq (r γ α_z δ_z V V₁ ω : ℝ) (hδ : 0 < δ_z) :
    (powerSpectrum3 r γ α_z δ_z V V₁ ω 2 2).re = 2 * α_z / (δ_z ^ 2 + ω ^ 2) := by
  rw [powerSpectrum3_22_eq r γ α_z δ_z V V₁ ω hδ, Complex.ofReal_re]

/-- Strict antitonicity of `ω ↦ Re(P₃₃(ω))` on `[0, ∞)`: species `Z` has no nonzero spectral peak
and achieves its maximum at `ω = 0`. -/
theorem strictAntiOn_powerSpectrum3_22_re (r γ α_z δ_z V V₁ : ℝ)
    (hα : 0 < α_z) (hδ : 0 < δ_z) :
    StrictAntiOn (fun ω : ℝ ↦ (powerSpectrum3 r γ α_z δ_z V V₁ ω 2 2).re) (Set.Ici 0) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  dsimp only
  rw [powerSpectrum3_22_re_eq r γ α_z δ_z V V₁ ω₁ hδ,
    powerSpectrum3_22_re_eq r γ α_z δ_z V V₁ ω₂ hδ]
  have hω₁_nonneg : 0 ≤ ω₁ := hω₁
  have hsq : ω₁ ^ 2 < ω₂ ^ 2 := by nlinarith
  have hnum : 0 < 2 * α_z := by positivity
  have hden1 : 0 < δ_z ^ 2 + ω₁ ^ 2 := by positivity
  have hden_lt : δ_z ^ 2 + ω₁ ^ 2 < δ_z ^ 2 + ω₂ ^ 2 := by linarith
  exact div_lt_div_of_pos_left hnum hden1 hden_lt

/-! ### Approximate peak frequency `ω^*` and quasi-cycle suppression -/

/-- Approximate quasi-cycle peak frequency `ω^* = (r / 4) (V₁ / V) (1 - γ^2 (α_z / δ_z)^2)`
minimizing the resonant factor `(ω^2 - A)^2` in the power spectrum denominator. -/
def peakFreq3 (r γ α_z δ_z V V₁ : ℝ) : ℝ :=
  (r / 4) * (V₁ / V) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)

lemma peakFreq3_def (r γ α_z δ_z V V₁ : ℝ) :
    peakFreq3 r γ α_z δ_z V V₁ = (r / 4) * (V₁ / V) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) := by
  simp only [peakFreq3]

/-- Identity `(ω^*)^2 = A` linking the approximate peak frequency to the denominator coefficient
`A`. -/
theorem peakFreq3_sq_eq_denomCoeffA (r γ α_z δ_z V V₁ : ℝ) :
    (peakFreq3 r γ α_z δ_z V V₁) ^ 2 = denomCoeffA r γ α_z δ_z V V₁ := by
  rw [peakFreq3_def, denomCoeffA_def]
  ring

/-- Global minimization of the resonant term `(ω^2 - A)^2 ≥ 0` at `ω = ω^*`. -/
theorem resonantTerm_minimized_at_peakFreq3 (r γ α_z δ_z V V₁ ω : ℝ) :
    0 ≤ (ω ^ 2 - denomCoeffA r γ α_z δ_z V V₁) ^ 2 ∧
      ((peakFreq3 r γ α_z δ_z V V₁) ^ 2 - denomCoeffA r γ α_z δ_z V V₁) ^ 2 = 0 := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [peakFreq3_sq_eq_denomCoeffA, sub_self, sq, mul_zero]

/-- Strict positivity of the approximate peak frequency `ω^*` under the steepness positivity
constraint `1 - γ (α_z / δ_z) > 0`. -/
theorem peakFreq3_pos {r γ α_z δ_z V V₁ : ℝ}
    (hr : 0 < r) (hγ : 0 ≤ γ) (hα : 0 ≤ α_z) (hδ : 0 < δ_z) (hV : 0 < V) (hV₁ : 0 < V₁)
    (hcond : 0 < 1 - γ * (α_z / δ_z)) :
    0 < peakFreq3 r γ α_z δ_z V V₁ := by
  rw [peakFreq3_def]
  have hsum : 0 < 1 + γ * (α_z / δ_z) := by positivity
  have hdiff : 1 - γ ^ 2 * (α_z / δ_z) ^ 2 =
      (1 - γ * (α_z / δ_z)) * (1 + γ * (α_z / δ_z)) := by
    ring
  rw [hdiff]
  have hpref : 0 < (r / 4) * (V₁ / V) := by positivity
  exact mul_pos hpref (mul_pos hcond hsum)

/-- Value of `ω^*` at `γ = 0`, recovering the uncoupled two-population peak frequency
`(r / 4) (V₁ / V)`. -/
@[simp]
theorem peakFreq3_zero (r α_z δ_z V V₁ : ℝ) :
    peakFreq3 r 0 α_z δ_z V V₁ = (r / 4) * (V₁ / V) := by
  simp [peakFreq3]

/-- Strict antitonicity of `γ ↦ ω^*(γ)` on `[0, ∞)` for fixed positive parameters
`r, α_z, δ_z, V, V₁`: increasing the coupling `γ` strictly decreases the quasi-cycle frequency
from its maximum at `γ = 0`. -/
theorem strictAntiOn_peakFreq3_gamma {r α_z δ_z V V₁ : ℝ}
    (hr : 0 < r) (hα : 0 < α_z) (hδ : 0 < δ_z) (hV : 0 < V) (hV₁ : 0 < V₁) :
    StrictAntiOn (fun γ : ℝ ↦ peakFreq3 r γ α_z δ_z V V₁) (Set.Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  dsimp only
  rw [peakFreq3_def, peakFreq3_def]
  have hγ₁_nonneg : 0 ≤ γ₁ := hγ₁
  have hsq : γ₁ ^ 2 < γ₂ ^ 2 := by nlinarith
  have hratio : 0 < (α_z / δ_z) ^ 2 := by positivity
  have hpref : 0 < (r / 4) * (V₁ / V) := by positivity
  have hmul : γ₁ ^ 2 * (α_z / δ_z) ^ 2 < γ₂ ^ 2 * (α_z / δ_z) ^ 2 :=
    mul_lt_mul_of_pos_right hsq hratio
  exact mul_lt_mul_of_pos_left (by linarith) hpref

/-- Vanishing of `ω^*` at the critical coupling `γ = δ_z / α_z`. -/
theorem peakFreq3_critical_gamma (r α_z δ_z V V₁ : ℝ) (hα : α_z ≠ 0) (hδ : δ_z ≠ 0) :
    peakFreq3 r (δ_z / α_z) α_z δ_z V V₁ = 0 := by
  rw [peakFreq3_def]
  field_simp [hα, hδ]
  ring

/-- Suppression of quasi-cycles: as `γ → δ_z / α_z` (equivalently `γ (α_z / δ_z) → 1`), the
approximate peak frequency `ω^*(γ)` converges to `0`. -/
theorem tendsto_peakFreq3_suppression (r α_z δ_z V V₁ : ℝ) (hα : α_z ≠ 0) (hδ : δ_z ≠ 0) :
    Filter.Tendsto (fun γ : ℝ ↦ peakFreq3 r γ α_z δ_z V V₁) (nhds (δ_z / α_z)) (nhds 0) := by
  have hcont : Continuous (fun γ : ℝ ↦ peakFreq3 r γ α_z δ_z V V₁) := by
    simp only [peakFreq3_def]
    fun_prop
  simpa [peakFreq3_critical_gamma r α_z δ_z V V₁ hα hδ] using hcont.tendsto (δ_z / α_z)

end

end Papers.arxiv_2606_19181
