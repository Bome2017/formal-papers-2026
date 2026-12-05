module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coppini, Barbara Prinari, "Novel
   periodic solutions and rogue waves of the defocusing scalar and coupled Ablowitz-Ladik
   systems on a nonzero background", arXiv:2606.05123 (v1), https://arxiv.org/abs/2606.05123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scalar Defocusing Ablowitz–Ladik Equation and Hirota Bilinear Operators

This module formalizes the scalar differential-difference equations, gauge and conjugation
symmetries, plane-wave backgrounds, continuous and discrete Hirota bilinear operators, rational
ansatz reduction, and linearized perturbative expansions for `arXiv:2606.05123v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.IsStandardAL`: standard focusing/defocusing scalar Ablowitz–Ladik
  equation with linear `-2 q_n` dispersion term.
* `Papers.arxiv_2606_05123.IsDefocusingALAt` / `IsDefocusingAL`: gauge-transformed scalar
  defocusing Ablowitz–Ladik equation `i ∂_t q_n + (q_{n+1} + q_{n-1})(1 - ‖q_n‖²) = 0`.
* `Papers.arxiv_2606_05123.IsPrintedSignAL`: opposite-sign scalar equation
  `i ∂_t q_n = (q_{n+1} + q_{n-1})(1 - ‖q_n‖²)`, related to `IsDefocusingAL` by complex
  conjugation and to `IsStandardAL 1` by the gauge factor `e^{2 i t}`.
* `Papers.arxiv_2606_05123.planeWaveDispersion`, `planeWaveAL`: discrete plane-wave background
  `ρ e^{i(k₀ n + ω₀ t)}` with `ω₀ = 2(1 - ρ²) cos k₀`.
* `Papers.arxiv_2606_05123.hirotaDerivT`, `hirotaShiftPos`, `scalarHirotaH1`, `scalarHirotaH2`,
  `scalarHirotaAnsatz`, `isDefocusingALAt_scalarHirotaAnsatz`,
  `isDefocusingAL_scalarHirotaAnsatz`: continuous/discrete Hirota operators, scalar bilinear
  system, and exact rational decomposition theorems.
* `Papers.arxiv_2606_05123.scalarLinearL1`, `scalarLinearL2`, `scalarSecondForcing1`,
  `scalarSecondForcing2`: linearized Hirota operators and perturbative Taylor expansion in `ε`.

## Source correspondence

* `paper.tex:240-244`: `IsStandardAL`.
* `paper.tex:281-295`: `IsDefocusingAL`, `IsPrintedSignAL`,
  `isStandardAL_one_gauge_iff`, `isPrintedSignAL_conj_iff`.
* `paper.tex:412-468`:
  `planeWaveDispersion`, `planeWaveAL`, `hirotaDerivT`, `hirotaShiftPos`, `scalarHirotaH1`,
  `scalarHirotaH2`, `scalarHirota_residual_decomp`, `isDefocusingAL_scalarHirotaAnsatz`.
* `paper.tex:470-494`: `scalarLinearL1`, `scalarLinearL2`,
  `scalarSecondForcing1`, `scalarSecondForcing2`, `scalarHirotaH1_perturb2`,
  `scalarHirotaH2_perturb2`.

## Formalization Notes

* In `paper.tex:284`, the scalar equation is displayed with `=` rather than
  `+ ... = 0`, whereas the rational substitution in `paper.tex:421-468` and all scalar solutions
  in Sections 2.2–2.4 solve `i ∂_t q_n + (q_{n+1} + q_{n-1})(1 - |q_n|²) = 0` (matching the
  scalar reduction `q_n^{(2)} = 0` of `\label{e:IDM}` at `paper.tex:835`). Verified by
  `not_isPrintedSignAL_planeWaveAL`.
* In `paper.tex:483`, the displayed linearized operator omits
  `cos k₀` on `-2 g_n^{(1)}` and `-2 f_n^{(1)}` and writes `e^{i k₀} f_{n+1}^{(1)}` instead of
  `e^{-i k₀} f_{n+1}^{(1)}` (whereas `paper.tex:502-503` and `paper.tex:886` use the true
  linearization `scalarLinearL1`). Verified by `not_scalarLinearL1Printed_eq_scalarLinearL1`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex

/-! ### Scalar Ablowitz–Ladik equations and symmetries -/

/-- The standard scalar Ablowitz–Ladik differential-difference equation with nonlinearity sign
parameter `σ` (`σ = -1` focusing, `σ = 1` defocusing) and linear dispersion term `-2 q_n`. -/
def IsStandardAL (σ : ℝ) (q : ℤ → ℝ → ℂ) : Prop :=
  ∀ (n : ℤ) (t : ℝ), DifferentiableAt ℝ (q n) t ∧
    I * deriv (q n) t =
      q (n + 1) t - 2 * q n t + q (n - 1) t -
        (σ : ℂ) * (‖q n t‖ ^ 2 : ℝ) * (q (n + 1) t + q (n - 1) t)

@[simp]
theorem isStandardAL_iff (σ : ℝ) (q : ℤ → ℝ → ℂ) :
    IsStandardAL σ q ↔
      ∀ (n : ℤ) (t : ℝ), DifferentiableAt ℝ (q n) t ∧
        I * deriv (q n) t =
          q (n + 1) t - 2 * q n t + q (n - 1) t -
            (σ : ℂ) * (‖q n t‖ ^ 2 : ℝ) * (q (n + 1) t + q (n - 1) t) := by rfl

/-- Pointwise satisfaction at `(n, t)` of the gauge-transformed scalar defocusing Ablowitz–Ladik
equation `i ∂_t q_n + (q_{n+1} + q_{n-1})(1 - ‖q_n‖²) = 0`. -/
def IsDefocusingALAt (q : ℤ → ℝ → ℂ) (n : ℤ) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (q n) t ∧
    I * deriv (q n) t + (q (n + 1) t + q (n - 1) t) * (1 - (‖q n t‖ ^ 2 : ℝ)) = 0

@[simp]
theorem isDefocusingALAt_iff (q : ℤ → ℝ → ℂ) (n : ℤ) (t : ℝ) :
    IsDefocusingALAt q n t ↔
      DifferentiableAt ℝ (q n) t ∧
        I * deriv (q n) t + (q (n + 1) t + q (n - 1) t) * (1 - (‖q n t‖ ^ 2 : ℝ)) = 0 := by rfl

/-- Global satisfaction for all `(n, t) ∈ ℤ × ℝ` of the gauge-transformed scalar defocusing
Ablowitz–Ladik equation `i ∂_t q_n + (q_{n+1} + q_{n-1})(1 - ‖q_n‖²) = 0`. -/
def IsDefocusingAL (q : ℤ → ℝ → ℂ) : Prop :=
  ∀ (n : ℤ) (t : ℝ), IsDefocusingALAt q n t

@[simp]
theorem isDefocusingAL_iff (q : ℤ → ℝ → ℂ) :
    IsDefocusingAL q ↔ ∀ (n : ℤ) (t : ℝ), IsDefocusingALAt q n t := by rfl

/-- The opposite-sign scalar defocusing Ablowitz–Ladik equation
`i ∂_t q_n = (q_{n+1} + q_{n-1})(1 - ‖q_n‖²)`. -/
def IsPrintedSignAL (q : ℤ → ℝ → ℂ) : Prop :=
  ∀ (n : ℤ) (t : ℝ), DifferentiableAt ℝ (q n) t ∧
    I * deriv (q n) t = (q (n + 1) t + q (n - 1) t) * (1 - (‖q n t‖ ^ 2 : ℝ))

@[simp]
theorem isPrintedSignAL_iff (q : ℤ → ℝ → ℂ) :
    IsPrintedSignAL q ↔
      ∀ (n : ℤ) (t : ℝ), DifferentiableAt ℝ (q n) t ∧
        I * deriv (q n) t = (q (n + 1) t + q (n - 1) t) * (1 - (‖q n t‖ ^ 2 : ℝ)) := by rfl

/-- Pointwise `HasDerivAt` criterion for `IsDefocusingALAt`. -/
theorem isDefocusingALAt_of_hasDerivAt {q : ℤ → ℝ → ℂ} {n : ℤ} {t : ℝ} {q' : ℂ}
    (hd : HasDerivAt (q n) q' t)
    (heq : I * q' + (q (n + 1) t + q (n - 1) t) * (1 - (‖q n t‖ ^ 2 : ℝ)) = 0) :
    IsDefocusingALAt q n t :=
  ⟨hd.differentiableAt, hd.deriv.symm ▸ heq⟩

/-- Pointwise `HasDerivAt` criterion for `IsStandardAL`. -/
theorem isStandardAL_of_hasDerivAt {σ : ℝ} {q : ℤ → ℝ → ℂ} {q' : ℤ → ℝ → ℂ}
    (hd : ∀ n t, HasDerivAt (q n) (q' n t) t)
    (heq : ∀ n t, I * q' n t =
      q (n + 1) t - 2 * q n t + q (n - 1) t -
        (σ : ℂ) * (‖q n t‖ ^ 2 : ℝ) * (q (n + 1) t + q (n - 1) t)) :
    IsStandardAL σ q :=
  fun n t ↦ ⟨(hd n t).differentiableAt, (hd n t).deriv.symm ▸ heq n t⟩

/-- Multiplying a solution of `IsDefocusingALAt` by a unit-modulus constant preserves the
equation. -/
theorem isDefocusingALAt_const_mul {q : ℤ → ℝ → ℂ} {c : ℂ} (hc : ‖c‖ = 1) {n : ℤ} {t : ℝ}
    (hq : IsDefocusingALAt q n t) :
    IsDefocusingALAt (fun m s ↦ c * q m s) n t := by
  rcases hq with ⟨hd, heq⟩
  have hd' : HasDerivAt (fun s ↦ c * q n s) (c * deriv (q n) t) t :=
    hd.hasDerivAt.const_mul c
  refine isDefocusingALAt_of_hasDerivAt hd' ?_
  rw [norm_mul, hc, one_mul]
  linear_combination c * heq

/-- Multiplying a global solution of `IsDefocusingAL` by a unit-modulus constant preserves the
equation. -/
theorem isDefocusingAL_const_mul {q : ℤ → ℝ → ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    (hq : IsDefocusingAL q) :
    IsDefocusingAL (fun m s ↦ c * q m s) :=
  fun n t ↦ isDefocusingALAt_const_mul hc (hq n t)

private lemma hasDerivAt_conj_real {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ f') t :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_ofReal_real (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

/-- Complex conjugation maps solutions of `IsDefocusingAL` bijectively onto solutions of
`IsPrintedSignAL`. -/
theorem isPrintedSignAL_conj_iff (q : ℤ → ℝ → ℂ) :
    IsPrintedSignAL (fun n t ↦ starRingEnd ℂ (q n t)) ↔ IsDefocusingAL q := by
  constructor
  · intro h n t
    rcases h n t with ⟨hd, heq⟩
    have hq_diff : DifferentiableAt ℝ (q n) t := by
      have h1 := hasDerivAt_conj_real hd.hasDerivAt
      simpa [RingHomCompTriple.comp_apply] using h1.differentiableAt
    refine ⟨hq_diff, ?_⟩
    have hcd : deriv (fun s ↦ starRingEnd ℂ (q n s)) t = starRingEnd ℂ (deriv (q n) t) :=
      (hasDerivAt_conj_real hq_diff.hasDerivAt).deriv
    rw [hcd, RCLike.norm_conj] at heq
    have hconj := congrArg (starRingEnd ℂ) heq
    simp only [map_mul, conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply, map_add, map_sub,
      map_one, conj_ofReal] at hconj
    linear_combination -hconj
  · intro h n t
    rcases h n t with ⟨hd, heq⟩
    have hcd := hasDerivAt_conj_real hd.hasDerivAt
    refine ⟨hcd.differentiableAt, ?_⟩
    rw [hcd.deriv, RCLike.norm_conj]
    have hconj := congrArg (starRingEnd ℂ) heq
    simp only [map_add, map_mul, conj_I, map_sub, map_one, conj_ofReal, map_zero] at hconj
    linear_combination -hconj

private lemma hasDerivAt_exp_const_mul_I (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((ω : ℂ) * I * s))
      ((ω : ℂ) * I * Complex.exp ((ω : ℂ) * I * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (ω : ℂ) * I * (s : ℂ)) ((ω : ℂ) * I) t := by
    simpa [mul_one] using (hasDerivAt_ofReal_real t).const_mul ((ω : ℂ) * I)
  simpa [mul_comm] using hlin.cexp

/-- The gauge transformation `u_n(t) = q_n(t) e^{2 i t}` maps `IsPrintedSignAL` onto the
defocusing `IsStandardAL 1` equation with the `-2 u_n` linear term restored. -/
theorem isStandardAL_one_gauge_iff (q : ℤ → ℝ → ℂ) :
    IsStandardAL 1 (fun n t ↦ q n t * Complex.exp (2 * I * t)) ↔ IsPrintedSignAL q := by
  have hexp_ne : ∀ t : ℝ, Complex.exp (2 * I * (t : ℂ)) ≠ 0 :=
    fun t ↦ Complex.exp_ne_zero _
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (2 * I * (t : ℂ))‖ = 1 := by
    intro t
    have h : (2 : ℂ) * I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  constructor
  · intro h n t
    rcases h n t with ⟨hd, heq⟩
    have hexp_neg : HasDerivAt (fun s : ℝ ↦ Complex.exp ((-2 : ℝ) * I * s))
        ((-2 : ℝ) * I * Complex.exp ((-2 : ℝ) * I * t)) t :=
      hasDerivAt_exp_const_mul_I (-2) t
    have hprod : DifferentiableAt ℝ
        (fun s : ℝ ↦ (q n s * Complex.exp (2 * I * s)) * Complex.exp ((-2 : ℝ) * I * s)) t :=
      hd.mul hexp_neg.differentiableAt
    have hq_eq : (fun s : ℝ ↦ (q n s * Complex.exp (2 * I * s)) *
        Complex.exp ((-2 : ℝ) * I * s)) = q n := by
      ext s
      rw [mul_assoc, ← Complex.exp_add]
      have h0 : (2 : ℂ) * I * (s : ℂ) + ((-2 : ℝ) : ℂ) * I * (s : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, mul_one]
    rw [hq_eq] at hprod
    refine ⟨hprod, ?_⟩
    have hexp_pos : HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * I * (s : ℂ)))
        (2 * I * Complex.exp (2 * I * (t : ℂ))) t := by
      simpa using hasDerivAt_exp_const_mul_I 2 t
    have hd_prod : HasDerivAt (fun s : ℝ ↦ q n s * Complex.exp (2 * I * (s : ℂ)))
        (deriv (q n) t * Complex.exp (2 * I * (t : ℂ)) +
          q n t * (2 * I * Complex.exp (2 * I * (t : ℂ)))) t :=
      hprod.hasDerivAt.mul hexp_pos
    rw [hd_prod.deriv, norm_mul, hexp_norm t, mul_one, Complex.ofReal_one, one_mul] at heq
    have hcancel : (I * deriv (q n) t -
        (q (n + 1) t + q (n - 1) t) * (1 - (‖q n t‖ ^ 2 : ℝ))) *
        Complex.exp (2 * I * (t : ℂ)) = 0 := by
      have hI2 : I * (2 * I) = (-2 : ℂ) := by
        calc I * (2 * I) = 2 * (I * I) := by ring
        _ = -2 := by rw [I_mul_I]; ring
      linear_combination heq - (q n t * Complex.exp (2 * I * (t : ℂ))) * hI2
    rcases mul_eq_zero.mp hcancel with h0 | hexp0
    · exact sub_eq_zero.mp h0
    · exact absurd hexp0 (hexp_ne t)
  · intro h n t
    rcases h n t with ⟨hd, heq⟩
    have hexp_pos : HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * I * (s : ℂ)))
        (2 * I * Complex.exp (2 * I * (t : ℂ))) t := by
      simpa using hasDerivAt_exp_const_mul_I 2 t
    have hprod : HasDerivAt (fun s : ℝ ↦ q n s * Complex.exp (2 * I * (s : ℂ)))
        (deriv (q n) t * Complex.exp (2 * I * (t : ℂ)) +
          q n t * (2 * I * Complex.exp (2 * I * (t : ℂ)))) t :=
      hd.hasDerivAt.mul hexp_pos
    refine ⟨hprod.differentiableAt, ?_⟩
    rw [hprod.deriv, norm_mul, hexp_norm t, mul_one, Complex.ofReal_one, one_mul]
    have hI2 : I * (2 * I) = (-2 : ℂ) := by
      calc I * (2 * I) = 2 * (I * I) := by ring
      _ = -2 := by rw [I_mul_I]; ring
    linear_combination Complex.exp (2 * I * (t : ℂ)) * heq +
      (q n t * Complex.exp (2 * I * (t : ℂ))) * hI2

/-! ### Plane-wave background and sign-convention discrepancy -/

/-- Dispersion relation `ω₀(k₀) = 2(1 - ρ²) cos k₀` of the discrete plane-wave background. -/
noncomputable def planeWaveDispersion (ρ k₀ : ℝ) : ℝ :=
  2 * (1 - ρ ^ 2) * Real.cos k₀

theorem planeWaveDispersion_def :
    planeWaveDispersion = fun (ρ k₀ : ℝ) ↦ 2 * (1 - ρ ^ 2) * Real.cos k₀ := by
  rfl

@[simp]
theorem planeWaveDispersion_apply (ρ k₀ : ℝ) :
    planeWaveDispersion ρ k₀ = 2 * (1 - ρ ^ 2) * Real.cos k₀ := by
  rfl

/-- Discrete plane-wave background `q_n(t) = ρ e^{i(k₀ n + ω₀ t)}` on the lattice. -/
noncomputable def planeWaveAL (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  (ρ : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (n : ℂ) + (planeWaveDispersion ρ k₀ : ℂ) * (t : ℂ)))

theorem planeWaveAL_def :
    planeWaveAL = fun (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) ↦
      (ρ : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (n : ℂ) +
        (planeWaveDispersion ρ k₀ : ℂ) * (t : ℂ))) := by
  rfl

@[simp]
theorem planeWaveAL_apply (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    planeWaveAL ρ k₀ n t =
      (ρ : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (n : ℂ) +
        (planeWaveDispersion ρ k₀ : ℂ) * (t : ℂ))) := by
  rfl

/-- Modulus of the discrete plane-wave background `planeWaveAL`. -/
theorem norm_planeWaveAL (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    ‖planeWaveAL ρ k₀ n t‖ = |ρ| := by
  rw [planeWaveAL, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h : I * ((k₀ : ℂ) * (n : ℂ) + (planeWaveDispersion ρ k₀ : ℂ) * (t : ℂ)) =
      (((k₀ * (n : ℝ) + planeWaveDispersion ρ k₀ * t) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Time derivative of the discrete plane-wave background `planeWaveAL`. -/
theorem hasDerivAt_planeWaveAL (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (planeWaveAL ρ k₀ n)
      (I * (planeWaveDispersion ρ k₀ : ℂ) * planeWaveAL ρ k₀ n t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦
      I * ((k₀ : ℂ) * (n : ℂ) + (planeWaveDispersion ρ k₀ : ℂ) * (s : ℂ)))
      (I * (planeWaveDispersion ρ k₀ : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (planeWaveDispersion ρ k₀ : ℂ) * (s : ℂ))
        (planeWaveDispersion ρ k₀ : ℂ) t := by
      simpa [mul_one] using
        (hasDerivAt_ofReal_real t).const_mul (planeWaveDispersion ρ k₀ : ℂ)
    exact (h1.const_add ((k₀ : ℂ) * (n : ℂ))).const_mul I
  have hexp : HasDerivAt (planeWaveAL ρ k₀ n)
      ((ρ : ℂ) * (Complex.exp (I * ((k₀ : ℂ) * (n : ℂ) +
        (planeWaveDispersion ρ k₀ : ℂ) * (t : ℂ))) *
        (I * (planeWaveDispersion ρ k₀ : ℂ)))) t :=
    hlin.cexp.const_mul (ρ : ℂ)
  refine hexp.congr_deriv ?_
  rw [planeWaveAL]
  ring

private lemma exp_pos_add_exp_neg_I_mul_ofReal (k₀ : ℝ) :
    Complex.exp (I * (k₀ : ℂ)) + Complex.exp (-I * (k₀ : ℂ)) = 2 * (Real.cos k₀ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : I * (k₀ : ℂ) = (k₀ : ℂ) * I := mul_comm _ _
  have h2 : -I * (k₀ : ℂ) = -(k₀ : ℂ) * I := by ring
  rw [h1, h2]
  ring

private lemma planeWaveAL_shift_add_one (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    planeWaveAL ρ k₀ (n + 1) t = Complex.exp (I * (k₀ : ℂ)) * planeWaveAL ρ k₀ n t := by
  simp only [planeWaveAL, Int.cast_add, Int.cast_one]
  have h : I * ((k₀ : ℂ) * ((n : ℂ) + 1) + (planeWaveDispersion ρ k₀ : ℂ) * (t : ℂ)) =
      I * (k₀ : ℂ) + I * ((k₀ : ℂ) * (n : ℂ) + (planeWaveDispersion ρ k₀ : ℂ) * (t : ℂ)) := by
    ring
  rw [h, Complex.exp_add]
  ring

private lemma planeWaveAL_shift_sub_one (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    planeWaveAL ρ k₀ (n - 1) t = Complex.exp (-I * (k₀ : ℂ)) * planeWaveAL ρ k₀ n t := by
  simp only [planeWaveAL, Int.cast_sub, Int.cast_one]
  have h : I * ((k₀ : ℂ) * ((n : ℂ) - 1) + (planeWaveDispersion ρ k₀ : ℂ) * (t : ℂ)) =
      -I * (k₀ : ℂ) + I * ((k₀ : ℂ) * (n : ℂ) + (planeWaveDispersion ρ k₀ : ℂ) * (t : ℂ)) := by
    ring
  rw [h, Complex.exp_add]
  ring

/-- The discrete plane-wave background `planeWaveAL ρ k₀` is an exact global solution of
`IsDefocusingAL` for all `ρ, k₀ ∈ ℝ`. -/
theorem isDefocusingAL_planeWaveAL (ρ k₀ : ℝ) :
    IsDefocusingAL (planeWaveAL ρ k₀) := by
  intro n t
  refine isDefocusingALAt_of_hasDerivAt (hasDerivAt_planeWaveAL ρ k₀ n t) ?_
  rw [norm_planeWaveAL, sq_abs, planeWaveAL_shift_add_one, planeWaveAL_shift_sub_one]
  have hcos := exp_pos_add_exp_neg_I_mul_ofReal k₀
  have hI2 : I * I = (-1 : ℂ) := I_mul_I
  simp only [planeWaveDispersion_apply]
  push_cast at hcos ⊢
  linear_combination
    (2 * (1 - (ρ : ℂ) ^ 2) * Complex.cos (k₀ : ℂ) * planeWaveAL ρ k₀ n t) * hI2 +
    (planeWaveAL ρ k₀ n t * (1 - (ρ : ℂ) ^ 2)) * hcos

/-- Counterexample on the small-background domain `0 < ρ < 1`: the constant-wavenumber background
`planeWaveAL ρ 0` does not satisfy `IsPrintedSignAL`
(`i ∂_t q_n = (q_{n+1} + q_{n-1})(1 - |q_n|²)`), demonstrating that the Hirota dispersion
convention requires `IsDefocusingAL`. -/
theorem not_isPrintedSignAL_planeWaveAL {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ¬ IsPrintedSignAL (planeWaveAL ρ 0) := by
  intro h
  rcases h 0 0 with ⟨_, heq⟩
  rw [(hasDerivAt_planeWaveAL ρ 0 0 0).deriv, norm_planeWaveAL, sq_abs,
    planeWaveAL_shift_add_one, planeWaveAL_shift_sub_one] at heq
  simp only [planeWaveAL, planeWaveDispersion_apply, Real.cos_zero, Int.cast_zero,
    Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one] at heq
  have hI2 : I * I = (-1 : ℂ) := I_mul_I
  have hreal : (4 * ρ * (1 - ρ ^ 2) : ℝ) = 0 := by
    have h0 : ((4 * ρ * (1 - ρ ^ 2) : ℝ) : ℂ) = 0 := by
      push_cast at heq ⊢
      linear_combination -heq + (2 * (1 - (ρ : ℂ) ^ 2) * (ρ : ℂ)) * hI2
    exact Complex.ofReal_eq_zero.mp h0
  have hpos : 0 < 4 * ρ * (1 - ρ ^ 2) := by
    have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
    positivity
  linarith

/-! ### Continuous and discrete Hirota bilinear operators and scalar reduction -/

/-- Continuous Hirota bilinear time derivative `D_t(a · b)(t) = a'(t) b(t) - a(t) b'(t)`. -/
noncomputable def hirotaDerivT (a b : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv a t * b t - a t * deriv b t

theorem hirotaDerivT_def :
    hirotaDerivT = fun (a b : ℝ → ℂ) (t : ℝ) ↦ deriv a t * b t - a t * deriv b t := by rfl

@[simp]
theorem hirotaDerivT_apply (a b : ℝ → ℂ) (t : ℝ) :
    hirotaDerivT a b t = deriv a t * b t - a t * deriv b t := by rfl

/-- Discrete Hirota shift operator `e^{D_n}(a · b)_n = a_{n+1} b_{n-1}`. -/
def hirotaShiftPos (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  a (n + 1) * b (n - 1)

theorem hirotaShiftPos_def :
    hirotaShiftPos = fun (a b : ℤ → ℂ) (n : ℤ) ↦ a (n + 1) * b (n - 1) := by rfl

@[simp]
theorem hirotaShiftPos_apply (a b : ℤ → ℂ) (n : ℤ) :
    hirotaShiftPos a b n = a (n + 1) * b (n - 1) := by rfl

/-- First scalar Hirota bilinear operator `H₁[g, f]` for the defocusing Ablowitz–Ladik equation
on a plane-wave background of amplitude `ρ` and wavenumber `k₀`. -/
noncomputable def scalarHirotaH1 (ρ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  I * (deriv (g n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g n t) +
    ((1 - ρ ^ 2 : ℝ) : ℂ) *
      (Complex.exp (I * (k₀ : ℂ)) * g (n + 1) t * (f (n - 1) t : ℂ) +
        Complex.exp (-I * (k₀ : ℂ)) * g (n - 1) t * (f (n + 1) t : ℂ) -
        2 * (Real.cos k₀ : ℂ) * g n t * (f n t : ℂ))

theorem scalarHirotaH1_def :
    scalarHirotaH1 = fun (ρ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) ↦
      I * (deriv (g n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g n t) +
        ((1 - ρ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (I * (k₀ : ℂ)) * g (n + 1) t * (f (n - 1) t : ℂ) +
            Complex.exp (-I * (k₀ : ℂ)) * g (n - 1) t * (f (n + 1) t : ℂ) -
            2 * (Real.cos k₀ : ℂ) * g n t * (f n t : ℂ)) := by rfl

@[simp]
theorem scalarHirotaH1_apply (ρ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    scalarHirotaH1 ρ k₀ g f n t =
      I * (deriv (g n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g n t) +
        ((1 - ρ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (I * (k₀ : ℂ)) * g (n + 1) t * (f (n - 1) t : ℂ) +
            Complex.exp (-I * (k₀ : ℂ)) * g (n - 1) t * (f (n + 1) t : ℂ) -
            2 * (Real.cos k₀ : ℂ) * g n t * (f n t : ℂ)) := by rfl

/-- Second scalar Hirota bilinear operator
`H₂[g, f] = f_n² - ρ² ‖g_n‖² - (1 - ρ²) f_{n-1} f_{n+1}`. -/
noncomputable def scalarHirotaH2 (ρ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℝ :=
  f n t ^ 2 - ρ ^ 2 * ‖g n t‖ ^ 2 - (1 - ρ ^ 2) * (f (n - 1) t * f (n + 1) t)

theorem scalarHirotaH2_def :
    scalarHirotaH2 = fun (ρ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) ↦
      f n t ^ 2 - ρ ^ 2 * ‖g n t‖ ^ 2 - (1 - ρ ^ 2) * (f (n - 1) t * f (n + 1) t) := by rfl

@[simp]
theorem scalarHirotaH2_apply (ρ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) :
    scalarHirotaH2 ρ g f n t =
      f n t ^ 2 - ρ ^ 2 * ‖g n t‖ ^ 2 - (1 - ρ ^ 2) * (f (n - 1) t * f (n + 1) t) := by rfl

/-- Representation of `scalarHirotaH1` in terms of `hirotaDerivT` and `hirotaShiftPos`. -/
theorem scalarHirotaH1_eq_hirotaOps (ρ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    {n : ℤ} {t : ℝ} (hdf : DifferentiableAt ℝ (f n) t) :
    scalarHirotaH1 ρ k₀ g f n t =
      I * hirotaDerivT (g n) (fun s ↦ (f n s : ℂ)) t +
        ((1 - ρ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (I * (k₀ : ℂ)) * hirotaShiftPos (fun m ↦ g m t) (fun m ↦ (f m t : ℂ)) n +
            Complex.exp (-I * (k₀ : ℂ)) * hirotaShiftPos (fun m ↦ (f m t : ℂ)) (fun m ↦ g m t) n -
            2 * (Real.cos k₀ : ℂ) * g n t * (f n t : ℂ)) := by
  have hofReal : deriv (fun s : ℝ ↦ (f n s : ℂ)) t = Complex.ofReal (deriv (f n) t) :=
    (HasDerivAt.ofReal_comp hdf.hasDerivAt).deriv
  simp only [scalarHirotaH1_apply, hirotaDerivT_apply, hirotaShiftPos_apply, hofReal]
  ring

/-- Scalar Hirota rational ansatz `q_n(t) = ρ e^{i(k₀ n + ω₀ t)} g_n(t) / f_n(t)`. -/
noncomputable def scalarHirotaAnsatz (ρ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  planeWaveAL ρ k₀ n t * (g n t / (f n t : ℂ))

theorem scalarHirotaAnsatz_def :
    scalarHirotaAnsatz = fun (ρ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) ↦
      planeWaveAL ρ k₀ n t * (g n t / (f n t : ℂ)) := by rfl

@[simp]
theorem scalarHirotaAnsatz_apply (ρ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) :
    scalarHirotaAnsatz ρ k₀ g f n t = planeWaveAL ρ k₀ n t * (g n t / (f n t : ℂ)) := by rfl

/-- Master rational-carrier derivative-and-shift decomposition for any plane-wave carrier
`ρ e^{i(k₀ n + 2 α cos k₀ t)} g_n / f_n` and nonlinear density `N`. -/
theorem rationalCarrierDecomp (ρ α k₀ N : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    {n : ℤ} {t : ℝ}
    (hdg : DifferentiableAt ℝ (g n) t) (hdf : DifferentiableAt ℝ (f n) t)
    (hfm : f (n - 1) t ≠ 0) (hfn : f n t ≠ 0) (hfp : f (n + 1) t ≠ 0) :
    let ω₀ : ℝ := 2 * α * Real.cos k₀
    let pw : ℤ → ℝ → ℂ := fun m s ↦
      (ρ : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (m : ℂ) + (ω₀ : ℂ) * (s : ℂ)))
    let q : ℤ → ℝ → ℂ := fun m s ↦ pw m s * (g m s / (f m s : ℂ))
    DifferentiableAt ℝ (q n) t ∧
      I * deriv (q n) t + (q (n + 1) t + q (n - 1) t) * (1 - (N : ℂ)) =
        pw n t *
          ((I * (deriv (g n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g n t) +
              (α : ℂ) * (Complex.exp (I * (k₀ : ℂ)) * g (n + 1) t * (f (n - 1) t : ℂ) +
                Complex.exp (-I * (k₀ : ℂ)) * g (n - 1) t * (f (n + 1) t : ℂ) -
                2 * (Real.cos k₀ : ℂ) * g n t * (f n t : ℂ))) / (f n t : ℂ) ^ 2 +
            (Complex.exp (I * (k₀ : ℂ)) * g (n + 1) t * (f (n - 1) t : ℂ) +
              Complex.exp (-I * (k₀ : ℂ)) * g (n - 1) t * (f (n + 1) t : ℂ)) /
              ((f (n - 1) t : ℂ) * (f n t : ℂ) ^ 2 * (f (n + 1) t : ℂ)) *
              ((f n t : ℂ) ^ 2 * (1 - (N : ℂ)) -
                (α : ℂ) * (f (n - 1) t : ℂ) * (f (n + 1) t : ℂ))) := by
  intro ω₀ pw q
  have hfnC : (f n t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfn
  have hfmC : (f (n - 1) t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfm
  have hfpC : (f (n + 1) t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfp
  have hpw_deriv : HasDerivAt (pw n) (I * (ω₀ : ℂ) * pw n t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦
        I * ((k₀ : ℂ) * (n : ℂ) + (ω₀ : ℂ) * (s : ℂ))) (I * (ω₀ : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (ω₀ : ℂ) * (s : ℂ)) (ω₀ : ℂ) t := by
        simpa [mul_one] using (hasDerivAt_ofReal_real t).const_mul (ω₀ : ℂ)
      exact (h1.const_add ((k₀ : ℂ) * (n : ℂ))).const_mul I
    have hexp : HasDerivAt (pw n)
        ((ρ : ℂ) * (Complex.exp (I * ((k₀ : ℂ) * (n : ℂ) + (ω₀ : ℂ) * (t : ℂ))) *
          (I * (ω₀ : ℂ)))) t :=
      hlin.cexp.const_mul (ρ : ℂ)
    refine hexp.congr_deriv ?_
    simp only [pw]
    ring
  have hquot_deriv : HasDerivAt (fun s : ℝ ↦ g n s / (f n s : ℂ))
      ((deriv (g n) t * (f n t : ℂ) - g n t * Complex.ofReal (deriv (f n) t)) /
        (f n t : ℂ) ^ 2) t :=
    hdg.hasDerivAt.div (HasDerivAt.ofReal_comp hdf.hasDerivAt) hfnC
  have hq_deriv : HasDerivAt (q n)
      (I * (ω₀ : ℂ) * pw n t * (g n t / (f n t : ℂ)) +
        pw n t * ((deriv (g n) t * (f n t : ℂ) - g n t * Complex.ofReal (deriv (f n) t)) /
          (f n t : ℂ) ^ 2)) t :=
    hpw_deriv.mul hquot_deriv
  refine ⟨hq_deriv.differentiableAt, ?_⟩
  rw [hq_deriv.deriv]
  have hpwp : pw (n + 1) t = Complex.exp (I * (k₀ : ℂ)) * pw n t := by
    simp only [pw, Int.cast_add, Int.cast_one]
    have h : I * ((k₀ : ℂ) * ((n : ℂ) + 1) + (ω₀ : ℂ) * (t : ℂ)) =
        I * (k₀ : ℂ) + I * ((k₀ : ℂ) * (n : ℂ) + (ω₀ : ℂ) * (t : ℂ)) := by ring
    rw [h, Complex.exp_add]; ring
  have hpwm : pw (n - 1) t = Complex.exp (-I * (k₀ : ℂ)) * pw n t := by
    simp only [pw, Int.cast_sub, Int.cast_one]
    have h : I * ((k₀ : ℂ) * ((n : ℂ) - 1) + (ω₀ : ℂ) * (t : ℂ)) =
        -I * (k₀ : ℂ) + I * ((k₀ : ℂ) * (n : ℂ) + (ω₀ : ℂ) * (t : ℂ)) := by ring
    rw [h, Complex.exp_add]; ring
  simp only [q, hpwp, hpwm, ω₀]
  have hI2 : I * I = (-1 : ℂ) := I_mul_I
  field_simp [hfnC, hfmC, hfpC]
  push_cast
  linear_combination
    (2 * (α : ℂ) * Complex.cos (k₀ : ℂ) * pw n t * g n t * (f n t : ℂ) *
      (f (n - 1) t : ℂ) * (f (n + 1) t : ℂ)) * hI2

/-- Exact rational decomposition of the scalar defocusing Ablowitz–Ladik equation into the
bilinear operators `scalarHirotaH1` and `scalarHirotaH2`. -/
theorem scalarHirota_residual_decomp (ρ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    {n : ℤ} {t : ℝ}
    (hdg : DifferentiableAt ℝ (g n) t) (hdf : DifferentiableAt ℝ (f n) t)
    (hfm : f (n - 1) t ≠ 0) (hfn : f n t ≠ 0) (hfp : f (n + 1) t ≠ 0) :
    let q := scalarHirotaAnsatz ρ k₀ g f
    DifferentiableAt ℝ (q n) t ∧
      I * deriv (q n) t + (q (n + 1) t + q (n - 1) t) * (1 - (‖q n t‖ ^ 2 : ℝ)) =
        planeWaveAL ρ k₀ n t *
          (scalarHirotaH1 ρ k₀ g f n t / (f n t : ℂ) ^ 2 +
            (Complex.exp (I * (k₀ : ℂ)) * g (n + 1) t * (f (n - 1) t : ℂ) +
              Complex.exp (-I * (k₀ : ℂ)) * g (n - 1) t * (f (n + 1) t : ℂ)) /
              ((f (n - 1) t : ℂ) * (f n t : ℂ) ^ 2 * (f (n + 1) t : ℂ)) *
              (scalarHirotaH2 ρ g f n t : ℂ)) := by
  intro q
  rcases rationalCarrierDecomp ρ (1 - ρ ^ 2) k₀ (‖q n t‖ ^ 2) g f hdg hdf hfm hfn hfp
    with ⟨hdq, heq⟩
  refine ⟨hdq, ?_⟩
  have hnorm_sq : ((f n t : ℂ) ^ 2 * (1 - ((‖q n t‖ ^ 2 : ℝ) : ℂ)) -
      ((1 - ρ ^ 2 : ℝ) : ℂ) * (f (n - 1) t : ℂ) * (f (n + 1) t : ℂ)) =
      (scalarHirotaH2 ρ g f n t : ℂ) := by
    have hqn : ‖q n t‖ ^ 2 = ρ ^ 2 * ‖g n t‖ ^ 2 / f n t ^ 2 := by
      simp only [q, scalarHirotaAnsatz_apply, norm_mul, norm_div, norm_planeWaveAL,
        Complex.norm_real, Real.norm_eq_abs]
      rw [mul_pow, div_pow, sq_abs, sq_abs, mul_div_assoc]
    have hfn2 : f n t ^ 2 ≠ 0 := pow_ne_zero 2 hfn
    have hreal : f n t ^ 2 * (1 - ‖q n t‖ ^ 2) - (1 - ρ ^ 2) * f (n - 1) t * f (n + 1) t =
        scalarHirotaH2 ρ g f n t := by
      rw [hqn, scalarHirotaH2_apply]
      field_simp [hfn2]
    calc (f n t : ℂ) ^ 2 * (1 - ((‖q n t‖ ^ 2 : ℝ) : ℂ)) -
          ((1 - ρ ^ 2 : ℝ) : ℂ) * (f (n - 1) t : ℂ) * (f (n + 1) t : ℂ)
        = ((f n t ^ 2 * (1 - ‖q n t‖ ^ 2) -
            (1 - ρ ^ 2) * f (n - 1) t * f (n + 1) t : ℝ) : ℂ) := by push_cast; ring
      _ = (scalarHirotaH2 ρ g f n t : ℂ) := congrArg Complex.ofReal hreal
  rw [hnorm_sq] at heq
  exact heq

/-- Pointwise scalar Hirota bilinear reduction: if `scalarHirotaH1 = 0` and `scalarHirotaH2 = 0`
at `(n, t)` and `f` is nonvanishing at `n - 1, n, n + 1`, then `scalarHirotaAnsatz ρ k₀ g f`
satisfies `IsDefocusingALAt` at `(n, t)`. -/
theorem isDefocusingALAt_scalarHirotaAnsatz {ρ k₀ : ℝ} {g : ℤ → ℝ → ℂ} {f : ℤ → ℝ → ℝ}
    {n : ℤ} {t : ℝ}
    (hdg : DifferentiableAt ℝ (g n) t) (hdf : DifferentiableAt ℝ (f n) t)
    (hfm : f (n - 1) t ≠ 0) (hfn : f n t ≠ 0) (hfp : f (n + 1) t ≠ 0)
    (hH1 : scalarHirotaH1 ρ k₀ g f n t = 0)
    (hH2 : scalarHirotaH2 ρ g f n t = 0) :
    IsDefocusingALAt (scalarHirotaAnsatz ρ k₀ g f) n t := by
  rcases scalarHirota_residual_decomp ρ k₀ g f hdg hdf hfm hfn hfp with ⟨hdq, heq⟩
  refine ⟨hdq, ?_⟩
  rw [heq, hH1, hH2]
  simp

/-- Global scalar Hirota bilinear reduction: if `f` is everywhere nonvanishing and `(g, f)` solves
`scalarHirotaH1 = 0` and `scalarHirotaH2 = 0` on `ℤ × ℝ`, then `scalarHirotaAnsatz ρ k₀ g f` is a
global solution of `IsDefocusingAL`. -/
theorem isDefocusingAL_scalarHirotaAnsatz {ρ k₀ : ℝ} {g : ℤ → ℝ → ℂ} {f : ℤ → ℝ → ℝ}
    (hdg : ∀ n t, DifferentiableAt ℝ (g n) t)
    (hdf : ∀ n t, DifferentiableAt ℝ (f n) t)
    (hf_ne : ∀ n t, f n t ≠ 0)
    (hH1 : ∀ n t, scalarHirotaH1 ρ k₀ g f n t = 0)
    (hH2 : ∀ n t, scalarHirotaH2 ρ g f n t = 0) :
    IsDefocusingAL (scalarHirotaAnsatz ρ k₀ g f) :=
  fun n t ↦ isDefocusingALAt_scalarHirotaAnsatz (hdg n t) (hdf n t)
    (hf_ne (n - 1) t) (hf_ne n t) (hf_ne (n + 1) t) (hH1 n t) (hH2 n t)

/-! ### Linearized Hirota operators and perturbative expansion -/

/-- First linearized scalar Hirota operator `L₁[g⁽¹⁾, f⁽¹⁾]` around the unit background
`f⁽⁰⁾ = g⁽⁰⁾ = 1`. -/
noncomputable def scalarLinearL1 (ρ k₀ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  I * (deriv (g₁ n) t - Complex.ofReal (deriv (f₁ n) t)) +
    ((1 - ρ ^ 2 : ℝ) : ℂ) *
      (Complex.exp (I * (k₀ : ℂ)) * g₁ (n + 1) t +
        Complex.exp (-I * (k₀ : ℂ)) * g₁ (n - 1) t -
        2 * (Real.cos k₀ : ℂ) * g₁ n t +
        Complex.exp (I * (k₀ : ℂ)) * (f₁ (n - 1) t : ℂ) +
        Complex.exp (-I * (k₀ : ℂ)) * (f₁ (n + 1) t : ℂ) -
        2 * (Real.cos k₀ : ℂ) * (f₁ n t : ℂ))

theorem scalarLinearL1_def :
    scalarLinearL1 = fun (ρ k₀ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) ↦
      I * (deriv (g₁ n) t - Complex.ofReal (deriv (f₁ n) t)) +
        ((1 - ρ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (I * (k₀ : ℂ)) * g₁ (n + 1) t +
            Complex.exp (-I * (k₀ : ℂ)) * g₁ (n - 1) t -
            2 * (Real.cos k₀ : ℂ) * g₁ n t +
            Complex.exp (I * (k₀ : ℂ)) * (f₁ (n - 1) t : ℂ) +
            Complex.exp (-I * (k₀ : ℂ)) * (f₁ (n + 1) t : ℂ) -
            2 * (Real.cos k₀ : ℂ) * (f₁ n t : ℂ)) := by rfl

@[simp]
theorem scalarLinearL1_apply (ρ k₀ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) :
    scalarLinearL1 ρ k₀ g₁ f₁ n t =
      I * (deriv (g₁ n) t - Complex.ofReal (deriv (f₁ n) t)) +
        ((1 - ρ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (I * (k₀ : ℂ)) * g₁ (n + 1) t +
            Complex.exp (-I * (k₀ : ℂ)) * g₁ (n - 1) t -
            2 * (Real.cos k₀ : ℂ) * g₁ n t +
            Complex.exp (I * (k₀ : ℂ)) * (f₁ (n - 1) t : ℂ) +
            Complex.exp (-I * (k₀ : ℂ)) * (f₁ (n + 1) t : ℂ) -
            2 * (Real.cos k₀ : ℂ) * (f₁ n t : ℂ)) := by rfl

/-- Second linearized scalar Hirota operator `L₂[g⁽¹⁾, f⁽¹⁾]` around `f⁽⁰⁾ = g⁽⁰⁾ = 1`. -/
def scalarLinearL2 (ρ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  -ρ ^ 2 * (2 * (g₁ n t).re - 2 * f₁ n t) -
    (1 - ρ ^ 2) * (f₁ (n + 1) t + f₁ (n - 1) t - 2 * f₁ n t)

theorem scalarLinearL2_def :
    scalarLinearL2 = fun (ρ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) ↦
      -ρ ^ 2 * (2 * (g₁ n t).re - 2 * f₁ n t) -
        (1 - ρ ^ 2) * (f₁ (n + 1) t + f₁ (n - 1) t - 2 * f₁ n t) := by rfl

@[simp]
theorem scalarLinearL2_apply (ρ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) :
    scalarLinearL2 ρ g₁ f₁ n t =
      -ρ ^ 2 * (2 * (g₁ n t).re - 2 * f₁ n t) -
        (1 - ρ ^ 2) * (f₁ (n + 1) t + f₁ (n - 1) t - 2 * f₁ n t) := by rfl

/-- Quadratic forcing term on the right-hand side of `L₁[g⁽²⁾, f⁽²⁾]` at order `ε²`. -/
noncomputable def scalarSecondForcing1 (ρ k₀ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  -(I * ((f₁ n t : ℂ) * deriv (g₁ n) t - g₁ n t * Complex.ofReal (deriv (f₁ n) t)) +
    ((1 - ρ ^ 2 : ℝ) : ℂ) *
      (Complex.exp (I * (k₀ : ℂ)) * (f₁ (n - 1) t : ℂ) * g₁ (n + 1) t +
        Complex.exp (-I * (k₀ : ℂ)) * (f₁ (n + 1) t : ℂ) * g₁ (n - 1) t -
        2 * (Real.cos k₀ : ℂ) * (f₁ n t : ℂ) * g₁ n t))

@[simp]
theorem scalarSecondForcing1_apply (ρ k₀ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    scalarSecondForcing1 ρ k₀ g₁ f₁ n t =
      -(I * ((f₁ n t : ℂ) * deriv (g₁ n) t - g₁ n t * Complex.ofReal (deriv (f₁ n) t)) +
        ((1 - ρ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (I * (k₀ : ℂ)) * (f₁ (n - 1) t : ℂ) * g₁ (n + 1) t +
            Complex.exp (-I * (k₀ : ℂ)) * (f₁ (n + 1) t : ℂ) * g₁ (n - 1) t -
            2 * (Real.cos k₀ : ℂ) * (f₁ n t : ℂ) * g₁ n t)) := by rfl

/-- Quadratic forcing term on the right-hand side of `L₂[g⁽²⁾, f⁽²⁾]` at order `ε²`. -/
noncomputable def scalarSecondForcing2 (ρ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℝ :=
  (1 - ρ ^ 2) * f₁ (n - 1) t * f₁ (n + 1) t + ρ ^ 2 * ‖g₁ n t‖ ^ 2 - f₁ n t ^ 2

@[simp]
theorem scalarSecondForcing2_apply (ρ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    scalarSecondForcing2 ρ g₁ f₁ n t =
      (1 - ρ ^ 2) * f₁ (n - 1) t * f₁ (n + 1) t + ρ ^ 2 * ‖g₁ n t‖ ^ 2 - f₁ n t ^ 2 := by rfl

/-- Exact `ε`-expansion of `scalarHirotaH1` for `g = 1 + ε g₁ + ε² g₂`, `f = 1 + ε f₁ + ε² f₂`,
confirming that `scalarLinearL1` is the exact `O(ε)` linearization around `f⁽⁰⁾ = g⁽⁰⁾ = 1`. -/
theorem scalarHirotaH1_perturb2 (ρ k₀ ε : ℝ) (g₁ g₂ : ℤ → ℝ → ℂ) (f₁ f₂ : ℤ → ℝ → ℝ)
    {n : ℤ} {t : ℝ}
    (hdg₁ : DifferentiableAt ℝ (g₁ n) t) (hdg₂ : DifferentiableAt ℝ (g₂ n) t)
    (hdf₁ : DifferentiableAt ℝ (f₁ n) t) (hdf₂ : DifferentiableAt ℝ (f₂ n) t) :
    let g : ℤ → ℝ → ℂ := fun m s ↦ 1 + (ε : ℂ) * g₁ m s + (ε : ℂ) ^ 2 * g₂ m s
    let f : ℤ → ℝ → ℝ := fun m s ↦ 1 + ε * f₁ m s + ε ^ 2 * f₂ m s
    scalarHirotaH1 ρ k₀ g f n t =
      (ε : ℂ) * scalarLinearL1 ρ k₀ g₁ f₁ n t +
        (ε : ℂ) ^ 2 * (scalarLinearL1 ρ k₀ g₂ f₂ n t - scalarSecondForcing1 ρ k₀ g₁ f₁ n t) +
        (ε : ℂ) ^ 3 *
          (I * (deriv (g₂ n) t * (f₁ n t : ℂ) + deriv (g₁ n) t * (f₂ n t : ℂ) -
              Complex.ofReal (deriv (f₂ n) t) * g₁ n t -
              Complex.ofReal (deriv (f₁ n) t) * g₂ n t) +
            ((1 - ρ ^ 2 : ℝ) : ℂ) *
              (Complex.exp (I * (k₀ : ℂ)) *
                  (g₂ (n + 1) t * (f₁ (n - 1) t : ℂ) + g₁ (n + 1) t * (f₂ (n - 1) t : ℂ)) +
                Complex.exp (-I * (k₀ : ℂ)) *
                  (g₂ (n - 1) t * (f₁ (n + 1) t : ℂ) + g₁ (n - 1) t * (f₂ (n + 1) t : ℂ)) -
                2 * (Real.cos k₀ : ℂ) *
                  (g₂ n t * (f₁ n t : ℂ) + g₁ n t * (f₂ n t : ℂ)))) +
        (ε : ℂ) ^ 4 * scalarHirotaH1 ρ k₀ g₂ f₂ n t := by
  intro g f
  have hdg : deriv (g n) t = (ε : ℂ) * deriv (g₁ n) t + (ε : ℂ) ^ 2 * deriv (g₂ n) t := by
    have h1 := (hdg₁.hasDerivAt.const_mul (ε : ℂ)).add (hdg₂.hasDerivAt.const_mul ((ε : ℂ) ^ 2))
    simpa [g, add_assoc] using (h1.const_add (1 : ℂ)).deriv
  have hdf : deriv (f n) t = ε * deriv (f₁ n) t + ε ^ 2 * deriv (f₂ n) t := by
    have h1 := (hdf₁.hasDerivAt.const_mul ε).add (hdf₂.hasDerivAt.const_mul (ε ^ 2))
    simpa [f, add_assoc] using (h1.const_add (1 : ℝ)).deriv
  simp only [scalarHirotaH1_apply, scalarLinearL1_apply, scalarSecondForcing1_apply, hdg, hdf]
  simp only [g, f]
  have hcos := exp_pos_add_exp_neg_I_mul_ofReal k₀
  push_cast at hcos ⊢
  linear_combination ((1 - (ρ : ℂ) ^ 2)) * hcos

/-- Exact `ε`-expansion of `scalarHirotaH2` for `g = 1 + ε g₁ + ε² g₂`, `f = 1 + ε f₁ + ε² f₂`,
confirming `scalarLinearL2` at order `ε` and `scalarSecondForcing2` at order `ε²`. -/
theorem scalarHirotaH2_perturb2 (ρ ε : ℝ) (g₁ g₂ : ℤ → ℝ → ℂ) (f₁ f₂ : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    let g : ℤ → ℝ → ℂ := fun m s ↦ 1 + (ε : ℂ) * g₁ m s + (ε : ℂ) ^ 2 * g₂ m s
    let f : ℤ → ℝ → ℝ := fun m s ↦ 1 + ε * f₁ m s + ε ^ 2 * f₂ m s
    scalarHirotaH2 ρ g f n t =
      ε * scalarLinearL2 ρ g₁ f₁ n t +
        ε ^ 2 * (scalarLinearL2 ρ g₂ f₂ n t - scalarSecondForcing2 ρ g₁ f₁ n t) +
        ε ^ 3 * (2 * f₁ n t * f₂ n t -
          2 * ρ ^ 2 * ((g₁ n t).re * (g₂ n t).re + (g₁ n t).im * (g₂ n t).im) -
          (1 - ρ ^ 2) * (f₁ (n - 1) t * f₂ (n + 1) t + f₂ (n - 1) t * f₁ (n + 1) t)) +
        ε ^ 4 * scalarHirotaH2 ρ g₂ f₂ n t := by
  intro g f
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z ↦ (Complex.normSq_eq_norm_sq z).symm
  simp only [scalarHirotaH2_apply, scalarLinearL2_apply, scalarSecondForcing2_apply, hnorm,
    Complex.normSq_apply]
  simp only [g, f, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sq,
    add_im, one_im, mul_im, add_zero]
  ring

/-- The literal formula displayed for the first linearized operator before substituting the
exponential ansatz, omitting `cos k₀` on `-2 g₁` and `-2 f₁` and repeating `e^{i k₀}` on
`f₁(n + 1)`. -/
noncomputable def scalarLinearL1Printed (ρ k₀ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f₁ : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  I * (deriv (g₁ n) t - Complex.ofReal (deriv (f₁ n) t)) +
    ((1 - ρ ^ 2 : ℝ) : ℂ) *
      (Complex.exp (I * (k₀ : ℂ)) * g₁ (n + 1) t +
        Complex.exp (-I * (k₀ : ℂ)) * g₁ (n - 1) t -
        2 * g₁ n t +
        Complex.exp (I * (k₀ : ℂ)) * (f₁ (n - 1) t : ℂ) +
        Complex.exp (I * (k₀ : ℂ)) * (f₁ (n + 1) t : ℂ) -
        2 * (f₁ n t : ℂ))

/-- Counterexample on `0 < ρ < 1`: for `k₀ = π / 2` and constant `g₁ = 1, f₁ = 0`, the true
`O(ε)` linearization `scalarLinearL1` equals `0` whereas `scalarLinearL1Printed` equals
`-2(1 - ρ²) ≠ 0`. -/
theorem not_scalarLinearL1Printed_eq_scalarLinearL1 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    scalarLinearL1Printed ρ (Real.pi / 2) (fun _ _ ↦ 1) (fun _ _ ↦ 0) 0 0 ≠
      scalarLinearL1 ρ (Real.pi / 2) (fun _ _ ↦ 1) (fun _ _ ↦ 0) 0 0 := by
  have hcos0 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  simp only [scalarLinearL1Printed, scalarLinearL1_apply, deriv_const, Complex.ofReal_zero,
    sub_self, mul_zero, zero_add, mul_one, hcos0, add_zero]
  intro heq
  have h0 : ((-2 * (1 - ρ ^ 2) : ℝ) : ℂ) = 0 := by
    push_cast at heq ⊢
    linear_combination heq
  have hreal : -2 * (1 - ρ ^ 2) = 0 := Complex.ofReal_eq_zero.mp h0
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  linarith

end Papers.arxiv_2606_05123

end
