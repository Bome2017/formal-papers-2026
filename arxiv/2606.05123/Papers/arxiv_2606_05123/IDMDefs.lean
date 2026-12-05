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

public import Papers.arxiv_2606_05123.Defs

/-!
# Coupled Integrable Discrete Manakov (IDM) System and Vector Hirota Reductions

This module formalizes the two-component Integrable Discrete Manakov (IDM) differential-difference
equations and both Hirota bilinear reduction schemes (the dark-bright ansatz and the general
two-plane-wave vector ansatz) for `arXiv:2606.05123v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.IsGeneralIDM`, `IsDefocusingIDMAt`, `IsDefocusingIDM`: coupled
  two-component integrable discrete Manakov (IDM) system and scalar reduction equivalence
  `isDefocusingIDM_zero_right_iff`.
* `Papers.arxiv_2606_05123.idmDarkBrightH1a`, `idmDarkBrightH1b`, `idmDarkBrightH2`,
  `idmDarkBrightAnsatz1`, `idmDarkBrightAnsatz2`, `isDefocusingIDMAt_darkBrightAnsatz`,
  `isDefocusingIDM_darkBrightAnsatz`: Hirota bilinear reduction for dark-bright IDM solutions.
* `Papers.arxiv_2606_05123.idmVectorDispersion`, `idmVectorH1`, `idmVectorH3`,
  `idmVectorAnsatz`, `isDefocusingIDMAt_vectorAnsatz`, `isDefocusingIDM_vectorAnsatz`: Hirota
  bilinear reduction for general two-component plane-wave IDM solutions.

## Source correspondence

* `paper.tex:260-266`, `paper.tex:834-840`: `IsGeneralIDM`, `IsDefocusingIDM`.
* `paper.tex:931-961`: `idmDarkBrightH1a`, `idmDarkBrightH1b`,
  `idmDarkBrightH2`, `isDefocusingIDM_darkBrightAnsatz`.
* `paper.tex:1044-1061`: `idmVectorDispersion`, `idmVectorH1`,
  `idmVectorH3`, `isDefocusingIDM_vectorAnsatz`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex

/-! ### Coupled Integrable Discrete Manakov (IDM) equations -/

/-- General focusing/defocusing two-component Integrable Discrete Manakov (IDM) system with
nonlinearity parameter `σ` (`σ = 1` focusing, `σ = -1` defocusing in the `+ σ(|q₁|² + |q₂|²)`
sign convention). -/
def IsGeneralIDM (σ : ℝ) (q₁ q₂ : ℤ → ℝ → ℂ) : Prop :=
  ∀ (n : ℤ) (t : ℝ),
    DifferentiableAt ℝ (q₁ n) t ∧ DifferentiableAt ℝ (q₂ n) t ∧
      I * deriv (q₁ n) t +
        (q₁ (n + 1) t + q₁ (n - 1) t) *
          (1 + (σ : ℂ) * ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) = 0 ∧
      I * deriv (q₂ n) t +
        (q₂ (n + 1) t + q₂ (n - 1) t) *
          (1 + (σ : ℂ) * ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) = 0

@[simp]
theorem isGeneralIDM_iff (σ : ℝ) (q₁ q₂ : ℤ → ℝ → ℂ) :
    IsGeneralIDM σ q₁ q₂ ↔
      ∀ (n : ℤ) (t : ℝ),
        DifferentiableAt ℝ (q₁ n) t ∧ DifferentiableAt ℝ (q₂ n) t ∧
          I * deriv (q₁ n) t +
            (q₁ (n + 1) t + q₁ (n - 1) t) *
              (1 + (σ : ℂ) * ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) = 0 ∧
          I * deriv (q₂ n) t +
            (q₂ (n + 1) t + q₂ (n - 1) t) *
              (1 + (σ : ℂ) * ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) = 0 := by
  rfl

/-- Pointwise satisfaction at `(n, t)` of the defocusing two-component Integrable Discrete
Manakov (IDM) system
`i ∂_t q_n^{(j)} + (q_{n+1}^{(j)} + q_{n-1}^{(j)})(1 - ‖q_n^{(1)}‖² - ‖q_n^{(2)}‖²) = 0`. -/
def IsDefocusingIDMAt (q₁ q₂ : ℤ → ℝ → ℂ) (n : ℤ) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (q₁ n) t ∧ DifferentiableAt ℝ (q₂ n) t ∧
    I * deriv (q₁ n) t +
      (q₁ (n + 1) t + q₁ (n - 1) t) *
        (1 - ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) = 0 ∧
    I * deriv (q₂ n) t +
      (q₂ (n + 1) t + q₂ (n - 1) t) *
        (1 - ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) = 0

@[simp]
theorem isDefocusingIDMAt_iff (q₁ q₂ : ℤ → ℝ → ℂ) (n : ℤ) (t : ℝ) :
    IsDefocusingIDMAt q₁ q₂ n t ↔
      DifferentiableAt ℝ (q₁ n) t ∧ DifferentiableAt ℝ (q₂ n) t ∧
        I * deriv (q₁ n) t +
          (q₁ (n + 1) t + q₁ (n - 1) t) *
            (1 - ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) = 0 ∧
        I * deriv (q₂ n) t +
          (q₂ (n + 1) t + q₂ (n - 1) t) *
            (1 - ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) = 0 := by
  rfl

/-- Global satisfaction on `ℤ × ℝ` of the defocusing Integrable Discrete Manakov (IDM) system. -/
def IsDefocusingIDM (q₁ q₂ : ℤ → ℝ → ℂ) : Prop :=
  ∀ (n : ℤ) (t : ℝ), IsDefocusingIDMAt q₁ q₂ n t

@[simp]
theorem isDefocusingIDM_iff (q₁ q₂ : ℤ → ℝ → ℂ) :
    IsDefocusingIDM q₁ q₂ ↔ ∀ (n : ℤ) (t : ℝ), IsDefocusingIDMAt q₁ q₂ n t := by
  rfl

/-- `IsDefocusingIDM` coincides with `IsGeneralIDM (-1)`. -/
theorem isDefocusingIDM_iff_isGeneralIDM_neg_one (q₁ q₂ : ℤ → ℝ → ℂ) :
    IsDefocusingIDM q₁ q₂ ↔ IsGeneralIDM (-1) q₁ q₂ := by
  simp only [IsDefocusingIDM, IsDefocusingIDMAt, IsGeneralIDM, Complex.ofReal_neg,
    Complex.ofReal_one, neg_one_mul, sub_eq_add_neg]

/-- Setting the second component identically to zero reduces `IsDefocusingIDM` to
`IsDefocusingAL`. -/
theorem isDefocusingIDM_zero_right_iff (q : ℤ → ℝ → ℂ) :
    IsDefocusingIDM q (fun _ _ ↦ 0) ↔ IsDefocusingAL q := by
  rw [isDefocusingAL_iff]
  constructor
  · intro h n t
    rcases h n t with ⟨hd1, _, heq1, _⟩
    rw [isDefocusingALAt_iff]
    refine ⟨hd1, ?_⟩
    simpa using heq1
  · intro h n t
    have hnt := h n t
    rw [isDefocusingALAt_iff] at hnt
    rcases hnt with ⟨hd, heq⟩
    refine ⟨hd, differentiableAt_const 0, ?_, by simp⟩
    simpa using heq

/-! ### Dark-bright Hirota operators for the IDM system -/

/-- First Hirota bilinear operator `H_{1a}[g^{(1)}, f]` for dark-bright IDM solutions
(coinciding with `scalarHirotaH1 ρ k₀ g₁ f`). -/
noncomputable def idmDarkBrightH1a (ρ k₀ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaH1 ρ k₀ g₁ f n t

@[simp]
theorem idmDarkBrightH1a_apply (ρ k₀ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    idmDarkBrightH1a ρ k₀ g₁ f n t = scalarHirotaH1 ρ k₀ g₁ f n t := by
  rfl

/-- Second Hirota bilinear operator `H_{1b}[g^{(2)}, f]` for the bright component of dark-bright
IDM solutions. -/
noncomputable def idmDarkBrightH1b (ρ : ℝ) (g₂ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  I * (deriv (g₂ n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g₂ n t) +
    ((1 - ρ ^ 2 : ℝ) : ℂ) * (g₂ (n + 1) t * (f (n - 1) t : ℂ) + g₂ (n - 1) t * (f (n + 1) t : ℂ))

@[simp]
theorem idmDarkBrightH1b_apply (ρ : ℝ) (g₂ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) :
    idmDarkBrightH1b ρ g₂ f n t =
      I * (deriv (g₂ n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g₂ n t) +
        ((1 - ρ ^ 2 : ℝ) : ℂ) *
          (g₂ (n + 1) t * (f (n - 1) t : ℂ) + g₂ (n - 1) t * (f (n + 1) t : ℂ)) := by
  rfl

/-- Third Hirota bilinear operator `H₂[g^{(1)}, g^{(2)}, f]` for dark-bright IDM solutions. -/
noncomputable def idmDarkBrightH2 (ρ : ℝ) (g₁ g₂ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℝ :=
  f n t ^ 2 - (1 - ρ ^ 2) * f (n + 1) t * f (n - 1) t - (ρ ^ 2 * ‖g₁ n t‖ ^ 2 + ‖g₂ n t‖ ^ 2)

@[simp]
theorem idmDarkBrightH2_apply (ρ : ℝ) (g₁ g₂ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    idmDarkBrightH2 ρ g₁ g₂ f n t =
      f n t ^ 2 - (1 - ρ ^ 2) * f (n + 1) t * f (n - 1) t -
        (ρ ^ 2 * ‖g₁ n t‖ ^ 2 + ‖g₂ n t‖ ^ 2) := by
  rfl

/-- Dark component rational ansatz `q_n^{(1)}(t) = ρ e^{i(k₀ n + ω₀ t)} g_n^{(1)}(t) / f_n(t)`. -/
noncomputable def idmDarkBrightAnsatz1 (ρ k₀ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaAnsatz ρ k₀ g₁ f n t

@[simp]
theorem idmDarkBrightAnsatz1_apply (ρ k₀ : ℝ) (g₁ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    idmDarkBrightAnsatz1 ρ k₀ g₁ f n t = scalarHirotaAnsatz ρ k₀ g₁ f n t := by
  rfl

/-- Bright component rational ansatz `q_n^{(2)}(t) = g_n^{(2)}(t) / f_n(t)`. -/
noncomputable def idmDarkBrightAnsatz2 (g₂ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  g₂ n t / (f n t : ℂ)

@[simp]
theorem idmDarkBrightAnsatz2_apply (g₂ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) :
    idmDarkBrightAnsatz2 g₂ f n t = g₂ n t / (f n t : ℂ) := by
  rfl

/-- Pointwise Hirota bilinear reduction for dark-bright solutions of the defocusing IDM system. -/
theorem isDefocusingIDMAt_darkBrightAnsatz {ρ k₀ : ℝ} {g₁ g₂ : ℤ → ℝ → ℂ} {f : ℤ → ℝ → ℝ}
    {n : ℤ} {t : ℝ}
    (hdg₁ : DifferentiableAt ℝ (g₁ n) t) (hdg₂ : DifferentiableAt ℝ (g₂ n) t)
    (hdf : DifferentiableAt ℝ (f n) t)
    (hfm : f (n - 1) t ≠ 0) (hfn : f n t ≠ 0) (hfp : f (n + 1) t ≠ 0)
    (hH1a : idmDarkBrightH1a ρ k₀ g₁ f n t = 0)
    (hH1b : idmDarkBrightH1b ρ g₂ f n t = 0)
    (hH2 : idmDarkBrightH2 ρ g₁ g₂ f n t = 0) :
    IsDefocusingIDMAt (idmDarkBrightAnsatz1 ρ k₀ g₁ f) (idmDarkBrightAnsatz2 g₂ f) n t := by
  let q₁ := idmDarkBrightAnsatz1 ρ k₀ g₁ f
  let q₂ := idmDarkBrightAnsatz2 g₂ f
  have hfnC : (f n t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfn
  have hfmC : (f (n - 1) t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfm
  have hfpC : (f (n + 1) t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfp
  have hfn2 : f n t ^ 2 ≠ 0 := pow_ne_zero 2 hfn
  have hnorm_sum : (f n t : ℂ) ^ 2 *
      (1 - ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) -
      ((1 - ρ ^ 2 : ℝ) : ℂ) * (f (n - 1) t : ℂ) * (f (n + 1) t : ℂ) =
      (idmDarkBrightH2 ρ g₁ g₂ f n t : ℂ) := by
    have hq1_sq : ‖q₁ n t‖ ^ 2 = ρ ^ 2 * ‖g₁ n t‖ ^ 2 / f n t ^ 2 := by
      simp only [q₁, idmDarkBrightAnsatz1_apply, scalarHirotaAnsatz_apply, norm_mul, norm_div,
        norm_planeWaveAL, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_pow, div_pow, sq_abs, sq_abs, mul_div_assoc]
    have hq2_sq : ‖q₂ n t‖ ^ 2 = ‖g₂ n t‖ ^ 2 / f n t ^ 2 := by
      simp only [q₂, idmDarkBrightAnsatz2_apply, norm_div, Complex.norm_real, Real.norm_eq_abs]
      rw [div_pow, sq_abs]
    have hreal : f n t ^ 2 * (1 - (‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2)) -
        (1 - ρ ^ 2) * f (n - 1) t * f (n + 1) t = idmDarkBrightH2 ρ g₁ g₂ f n t := by
      rw [hq1_sq, hq2_sq, idmDarkBrightH2_apply]
      field_simp [hfn2]
      ring
    calc (f n t : ℂ) ^ 2 * (1 - ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) -
          ((1 - ρ ^ 2 : ℝ) : ℂ) * (f (n - 1) t : ℂ) * (f (n + 1) t : ℂ)
        = ((f n t ^ 2 * (1 - (‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2)) -
            (1 - ρ ^ 2) * f (n - 1) t * f (n + 1) t : ℝ) : ℂ) := by push_cast; ring
      _ = (idmDarkBrightH2 ρ g₁ g₂ f n t : ℂ) := congrArg Complex.ofReal hreal
  have hq₁_eq : q₁ = fun (m : ℤ) (s : ℝ) ↦
      (ρ : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (m : ℂ) +
        ((2 * (1 - ρ ^ 2) * Real.cos k₀ : ℝ) : ℂ) * (s : ℂ))) * (g₁ m s / (f m s : ℂ)) := by
    ext m s
    simp [q₁, idmDarkBrightAnsatz1_apply, scalarHirotaAnsatz_apply, planeWaveAL_apply,
      planeWaveDispersion_apply]
  let N_val : ℝ := ‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2
  rcases rationalCarrierDecomp ρ (1 - ρ ^ 2) k₀ N_val g₁ f
      hdg₁ hdf hfm hfn hfp with ⟨hdq₁, heq₁⟩
  have hq₂_deriv : HasDerivAt (q₂ n)
      ((deriv (g₂ n) t * (f n t : ℂ) - g₂ n t * Complex.ofReal (deriv (f n) t)) /
        (f n t : ℂ) ^ 2) t :=
    hdg₂.hasDerivAt.div (HasDerivAt.ofReal_comp hdf.hasDerivAt) hfnC
  have hdq₁' : DifferentiableAt ℝ (idmDarkBrightAnsatz1 ρ k₀ g₁ f n) t := by
    change DifferentiableAt ℝ (q₁ n) t
    rw [hq₁_eq]
    exact hdq₁
  refine ⟨hdq₁', hq₂_deriv.differentiableAt, ?_, ?_⟩
  · change (f n t : ℂ) ^ 2 * (1 - (N_val : ℂ)) -
        ((1 - ρ ^ 2 : ℝ) : ℂ) * (f (n - 1) t : ℂ) * (f (n + 1) t : ℂ) =
        (idmDarkBrightH2 ρ g₁ g₂ f n t : ℂ) at hnorm_sum
    rw [hnorm_sum] at heq₁
    have hH1a' : I * (deriv (g₁ n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g₁ n t) +
        ((1 - ρ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (I * (k₀ : ℂ)) * g₁ (n + 1) t * (f (n - 1) t : ℂ) +
            Complex.exp (-I * (k₀ : ℂ)) * g₁ (n - 1) t * (f (n + 1) t : ℂ) -
            2 * (Real.cos k₀ : ℂ) * g₁ n t * (f n t : ℂ)) = 0 := by
      simpa only [idmDarkBrightH1a_apply, scalarHirotaH1_apply] using hH1a
    rw [hH1a', hH2] at heq₁
    change I * deriv (q₁ n) t + (q₁ (n + 1) t + q₁ (n - 1) t) * (1 - (N_val : ℂ)) = 0
    rw [hq₁_eq]
    simpa using heq₁
  · rw [hq₂_deriv.deriv]
    have heq₂ : I * ((deriv (g₂ n) t * (f n t : ℂ) - g₂ n t * Complex.ofReal (deriv (f n) t)) /
          (f n t : ℂ) ^ 2) +
        (q₂ (n + 1) t + q₂ (n - 1) t) * (1 - ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) =
        idmDarkBrightH1b ρ g₂ f n t / (f n t : ℂ) ^ 2 +
          (g₂ (n + 1) t * (f (n - 1) t : ℂ) + g₂ (n - 1) t * (f (n + 1) t : ℂ)) /
            ((f (n - 1) t : ℂ) * (f n t : ℂ) ^ 2 * (f (n + 1) t : ℂ)) *
            (idmDarkBrightH2 ρ g₁ g₂ f n t : ℂ) := by
      rw [← hnorm_sum]
      simp only [q₂, idmDarkBrightAnsatz2_apply, idmDarkBrightH1b_apply]
      field_simp [hfnC, hfmC, hfpC]
      ring
    rw [heq₂, hH1b, hH2]
    simp

/-- Global Hirota bilinear reduction for dark-bright solutions of the defocusing IDM system. -/
theorem isDefocusingIDM_darkBrightAnsatz {ρ k₀ : ℝ} {g₁ g₂ : ℤ → ℝ → ℂ} {f : ℤ → ℝ → ℝ}
    (hdg₁ : ∀ n t, DifferentiableAt ℝ (g₁ n) t)
    (hdg₂ : ∀ n t, DifferentiableAt ℝ (g₂ n) t)
    (hdf : ∀ n t, DifferentiableAt ℝ (f n) t)
    (hf_ne : ∀ n t, f n t ≠ 0)
    (hH1a : ∀ n t, idmDarkBrightH1a ρ k₀ g₁ f n t = 0)
    (hH1b : ∀ n t, idmDarkBrightH1b ρ g₂ f n t = 0)
    (hH2 : ∀ n t, idmDarkBrightH2 ρ g₁ g₂ f n t = 0) :
    IsDefocusingIDM (idmDarkBrightAnsatz1 ρ k₀ g₁ f) (idmDarkBrightAnsatz2 g₂ f) :=
  fun n t ↦ isDefocusingIDMAt_darkBrightAnsatz (hdg₁ n t) (hdg₂ n t) (hdf n t)
    (hf_ne (n - 1) t) (hf_ne n t) (hf_ne (n + 1) t) (hH1a n t) (hH1b n t) (hH2 n t)

/-! ### Two-plane-wave vector Hirota operators for the IDM system -/

/-- Dispersion relation `ω₀(k₀^{(j)}) = 2(1 - ρ₁² - ρ₂²) cos k₀^{(j)}` for a two-component vector
plane-wave background of amplitudes `(ρ₁, ρ₂)`. -/
noncomputable def idmVectorDispersion (ρ₁ ρ₂ k₀ : ℝ) : ℝ :=
  2 * (1 - ρ₁ ^ 2 - ρ₂ ^ 2) * Real.cos k₀

theorem idmVectorDispersion_def :
    idmVectorDispersion = fun (ρ₁ ρ₂ k₀ : ℝ) ↦ 2 * (1 - ρ₁ ^ 2 - ρ₂ ^ 2) * Real.cos k₀ := by
  rfl

@[simp]
theorem idmVectorDispersion_apply (ρ₁ ρ₂ k₀ : ℝ) :
    idmVectorDispersion ρ₁ ρ₂ k₀ = 2 * (1 - ρ₁ ^ 2 - ρ₂ ^ 2) * Real.cos k₀ := by
  rfl

/-- Componentwise Hirota bilinear operator `H_j[g^{(j)}, f]` for the two-component plane-wave IDM
ansatz with total background norm squared `ρ̃² = ρ₁² + ρ₂²`. -/
noncomputable def idmVectorH1 (ρ₁ ρ₂ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  I * (deriv (g n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g n t) +
    ((1 - ρ₁ ^ 2 - ρ₂ ^ 2 : ℝ) : ℂ) *
      (Complex.exp (I * (k₀ : ℂ)) * g (n + 1) t * (f (n - 1) t : ℂ) +
        Complex.exp (-I * (k₀ : ℂ)) * g (n - 1) t * (f (n + 1) t : ℂ) -
        2 * (Real.cos k₀ : ℂ) * g n t * (f n t : ℂ))

@[simp]
theorem idmVectorH1_apply (ρ₁ ρ₂ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    idmVectorH1 ρ₁ ρ₂ k₀ g f n t =
      I * (deriv (g n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g n t) +
        ((1 - ρ₁ ^ 2 - ρ₂ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (I * (k₀ : ℂ)) * g (n + 1) t * (f (n - 1) t : ℂ) +
            Complex.exp (-I * (k₀ : ℂ)) * g (n - 1) t * (f (n + 1) t : ℂ) -
            2 * (Real.cos k₀ : ℂ) * g n t * (f n t : ℂ)) := by
  rfl

/-- Coupled amplitude-norm Hirota bilinear operator
`H₃[g^{(1)}, g^{(2)}, f] = f_n² - ρ₁² ‖g_n^{(1)}‖² - ρ₂² ‖g_n^{(2)}‖²`
`- (1 - ρ₁² - ρ₂²) f_{n-1} f_{n+1}`. -/
noncomputable def idmVectorH3 (ρ₁ ρ₂ : ℝ) (g₁ g₂ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℝ :=
  f n t ^ 2 - ρ₁ ^ 2 * ‖g₁ n t‖ ^ 2 - ρ₂ ^ 2 * ‖g₂ n t‖ ^ 2 -
    (1 - ρ₁ ^ 2 - ρ₂ ^ 2) * f (n - 1) t * f (n + 1) t

@[simp]
theorem idmVectorH3_apply (ρ₁ ρ₂ : ℝ) (g₁ g₂ : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    idmVectorH3 ρ₁ ρ₂ g₁ g₂ f n t =
      f n t ^ 2 - ρ₁ ^ 2 * ‖g₁ n t‖ ^ 2 - ρ₂ ^ 2 * ‖g₂ n t‖ ^ 2 -
        (1 - ρ₁ ^ 2 - ρ₂ ^ 2) * f (n - 1) t * f (n + 1) t := by
  rfl

/-- Rational plane-wave carrier
`q_n^{(j)}(t) = ρ_j e^{i(k₀^{(j)} n + ω₀(k₀^{(j)}) t)} g_n^{(j)} / f_n`
for a single component of the two-wave vector IDM system. -/
noncomputable def idmVectorAnsatz (ρ₁ ρ₂ ρⱼ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  (ρⱼ : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (n : ℂ) +
    (idmVectorDispersion ρ₁ ρ₂ k₀ : ℂ) * (t : ℂ))) * (g n t / (f n t : ℂ))

theorem idmVectorAnsatz_def :
    idmVectorAnsatz = fun (ρ₁ ρ₂ ρⱼ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) ↦
      (ρⱼ : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (n : ℂ) +
        (idmVectorDispersion ρ₁ ρ₂ k₀ : ℂ) * (t : ℂ))) * (g n t / (f n t : ℂ)) := by
  rfl

@[simp]
theorem idmVectorAnsatz_apply (ρ₁ ρ₂ ρⱼ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    idmVectorAnsatz ρ₁ ρ₂ ρⱼ k₀ g f n t =
      (ρⱼ : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (n : ℂ) +
        (idmVectorDispersion ρ₁ ρ₂ k₀ : ℂ) * (t : ℂ))) * (g n t / (f n t : ℂ)) := by
  rfl

/-- Pointwise modulus of a plane-wave component `idmVectorAnsatz`. -/
theorem norm_idmVectorAnsatz (ρ₁ ρ₂ ρⱼ k₀ : ℝ) (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℝ)
    (n : ℤ) (t : ℝ) :
    ‖idmVectorAnsatz ρ₁ ρ₂ ρⱼ k₀ g f n t‖ = |ρⱼ| * (‖g n t‖ / |f n t|) := by
  rw [idmVectorAnsatz_apply, norm_mul, norm_mul, norm_div, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h : I * ((k₀ : ℂ) * (n : ℂ) + (idmVectorDispersion ρ₁ ρ₂ k₀ : ℂ) * (t : ℂ)) =
      (((k₀ * (n : ℝ) + idmVectorDispersion ρ₁ ρ₂ k₀ * t) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Pointwise Hirota bilinear reduction for two-component plane-wave solutions of
`IsDefocusingIDM`. -/
theorem isDefocusingIDMAt_vectorAnsatz {ρ₁ ρ₂ k₀₁ k₀₂ : ℝ} {g₁ g₂ : ℤ → ℝ → ℂ}
    {f : ℤ → ℝ → ℝ} {n : ℤ} {t : ℝ}
    (hdg₁ : DifferentiableAt ℝ (g₁ n) t) (hdg₂ : DifferentiableAt ℝ (g₂ n) t)
    (hdf : DifferentiableAt ℝ (f n) t)
    (hfm : f (n - 1) t ≠ 0) (hfn : f n t ≠ 0) (hfp : f (n + 1) t ≠ 0)
    (hH1 : idmVectorH1 ρ₁ ρ₂ k₀₁ g₁ f n t = 0)
    (hH2 : idmVectorH1 ρ₁ ρ₂ k₀₂ g₂ f n t = 0)
    (hH3 : idmVectorH3 ρ₁ ρ₂ g₁ g₂ f n t = 0) :
    IsDefocusingIDMAt (idmVectorAnsatz ρ₁ ρ₂ ρ₁ k₀₁ g₁ f)
      (idmVectorAnsatz ρ₁ ρ₂ ρ₂ k₀₂ g₂ f) n t := by
  let q₁ := idmVectorAnsatz ρ₁ ρ₂ ρ₁ k₀₁ g₁ f
  let q₂ := idmVectorAnsatz ρ₁ ρ₂ ρ₂ k₀₂ g₂ f
  have hfn2 : f n t ^ 2 ≠ 0 := pow_ne_zero 2 hfn
  have hnorm_sum : (f n t : ℂ) ^ 2 *
      (1 - ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) -
      ((1 - ρ₁ ^ 2 - ρ₂ ^ 2 : ℝ) : ℂ) * (f (n - 1) t : ℂ) * (f (n + 1) t : ℂ) =
      (idmVectorH3 ρ₁ ρ₂ g₁ g₂ f n t : ℂ) := by
    have hq1_sq : ‖q₁ n t‖ ^ 2 = ρ₁ ^ 2 * ‖g₁ n t‖ ^ 2 / f n t ^ 2 := by
      simp only [q₁, norm_idmVectorAnsatz]
      rw [mul_pow, div_pow, sq_abs, sq_abs, mul_div_assoc]
    have hq2_sq : ‖q₂ n t‖ ^ 2 = ρ₂ ^ 2 * ‖g₂ n t‖ ^ 2 / f n t ^ 2 := by
      simp only [q₂, norm_idmVectorAnsatz]
      rw [mul_pow, div_pow, sq_abs, sq_abs, mul_div_assoc]
    have hreal : f n t ^ 2 * (1 - (‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2)) -
        (1 - ρ₁ ^ 2 - ρ₂ ^ 2) * f (n - 1) t * f (n + 1) t = idmVectorH3 ρ₁ ρ₂ g₁ g₂ f n t := by
      rw [hq1_sq, hq2_sq, idmVectorH3_apply]
      field_simp [hfn2]
      ring
    calc (f n t : ℂ) ^ 2 * (1 - ((‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2 : ℝ) : ℂ)) -
          ((1 - ρ₁ ^ 2 - ρ₂ ^ 2 : ℝ) : ℂ) * (f (n - 1) t : ℂ) * (f (n + 1) t : ℂ)
        = ((f n t ^ 2 * (1 - (‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2)) -
            (1 - ρ₁ ^ 2 - ρ₂ ^ 2) * f (n - 1) t * f (n + 1) t : ℝ) : ℂ) := by push_cast; ring
      _ = (idmVectorH3 ρ₁ ρ₂ g₁ g₂ f n t : ℂ) := congrArg Complex.ofReal hreal
  have hq₁_eq : q₁ = fun (m : ℤ) (s : ℝ) ↦
      (ρ₁ : ℂ) * Complex.exp (I * ((k₀₁ : ℂ) * (m : ℂ) +
        ((2 * (1 - ρ₁ ^ 2 - ρ₂ ^ 2) * Real.cos k₀₁ : ℝ) : ℂ) * (s : ℂ))) *
        (g₁ m s / (f m s : ℂ)) := by
    ext m s
    simp [q₁, idmVectorAnsatz_apply, idmVectorDispersion_apply]
  have hq₂_eq : q₂ = fun (m : ℤ) (s : ℝ) ↦
      (ρ₂ : ℂ) * Complex.exp (I * ((k₀₂ : ℂ) * (m : ℂ) +
        ((2 * (1 - ρ₁ ^ 2 - ρ₂ ^ 2) * Real.cos k₀₂ : ℝ) : ℂ) * (s : ℂ))) *
        (g₂ m s / (f m s : ℂ)) := by
    ext m s
    simp [q₂, idmVectorAnsatz_apply, idmVectorDispersion_apply]
  let N_val : ℝ := ‖q₁ n t‖ ^ 2 + ‖q₂ n t‖ ^ 2
  rcases rationalCarrierDecomp ρ₁ (1 - ρ₁ ^ 2 - ρ₂ ^ 2) k₀₁ N_val
      g₁ f hdg₁ hdf hfm hfn hfp with ⟨hdq₁, heq₁⟩
  rcases rationalCarrierDecomp ρ₂ (1 - ρ₁ ^ 2 - ρ₂ ^ 2) k₀₂ N_val
      g₂ f hdg₂ hdf hfm hfn hfp with ⟨hdq₂, heq₂⟩
  change (f n t : ℂ) ^ 2 * (1 - (N_val : ℂ)) -
      ((1 - ρ₁ ^ 2 - ρ₂ ^ 2 : ℝ) : ℂ) * (f (n - 1) t : ℂ) * (f (n + 1) t : ℂ) =
      (idmVectorH3 ρ₁ ρ₂ g₁ g₂ f n t : ℂ) at hnorm_sum
  have hdq₁' : DifferentiableAt ℝ (idmVectorAnsatz ρ₁ ρ₂ ρ₁ k₀₁ g₁ f n) t := by
    change DifferentiableAt ℝ (q₁ n) t
    rw [hq₁_eq]
    exact hdq₁
  have hdq₂' : DifferentiableAt ℝ (idmVectorAnsatz ρ₁ ρ₂ ρ₂ k₀₂ g₂ f n) t := by
    change DifferentiableAt ℝ (q₂ n) t
    rw [hq₂_eq]
    exact hdq₂
  refine ⟨hdq₁', hdq₂', ?_, ?_⟩
  · rw [hnorm_sum] at heq₁
    have hH1' : I * (deriv (g₁ n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g₁ n t) +
        ((1 - ρ₁ ^ 2 - ρ₂ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (I * (k₀₁ : ℂ)) * g₁ (n + 1) t * (f (n - 1) t : ℂ) +
            Complex.exp (-I * (k₀₁ : ℂ)) * g₁ (n - 1) t * (f (n + 1) t : ℂ) -
            2 * (Real.cos k₀₁ : ℂ) * g₁ n t * (f n t : ℂ)) = 0 := by
      simpa only [idmVectorH1_apply] using hH1
    rw [hH1', hH3] at heq₁
    change I * deriv (q₁ n) t + (q₁ (n + 1) t + q₁ (n - 1) t) * (1 - (N_val : ℂ)) = 0
    rw [hq₁_eq]
    simpa using heq₁
  · rw [hnorm_sum] at heq₂
    have hH2' : I * (deriv (g₂ n) t * (f n t : ℂ) - Complex.ofReal (deriv (f n) t) * g₂ n t) +
        ((1 - ρ₁ ^ 2 - ρ₂ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (I * (k₀₂ : ℂ)) * g₂ (n + 1) t * (f (n - 1) t : ℂ) +
            Complex.exp (-I * (k₀₂ : ℂ)) * g₂ (n - 1) t * (f (n + 1) t : ℂ) -
            2 * (Real.cos k₀₂ : ℂ) * g₂ n t * (f n t : ℂ)) = 0 := by
      simpa only [idmVectorH1_apply] using hH2
    rw [hH2', hH3] at heq₂
    change I * deriv (q₂ n) t + (q₂ (n + 1) t + q₂ (n - 1) t) * (1 - (N_val : ℂ)) = 0
    rw [hq₂_eq]
    simpa using heq₂

/-- Global Hirota bilinear reduction for two-component plane-wave solutions of
`IsDefocusingIDM`. -/
theorem isDefocusingIDM_vectorAnsatz {ρ₁ ρ₂ k₀₁ k₀₂ : ℝ} {g₁ g₂ : ℤ → ℝ → ℂ} {f : ℤ → ℝ → ℝ}
    (hdg₁ : ∀ n t, DifferentiableAt ℝ (g₁ n) t)
    (hdg₂ : ∀ n t, DifferentiableAt ℝ (g₂ n) t)
    (hdf : ∀ n t, DifferentiableAt ℝ (f n) t)
    (hf_ne : ∀ n t, f n t ≠ 0)
    (hH1 : ∀ n t, idmVectorH1 ρ₁ ρ₂ k₀₁ g₁ f n t = 0)
    (hH2 : ∀ n t, idmVectorH1 ρ₁ ρ₂ k₀₂ g₂ f n t = 0)
    (hH3 : ∀ n t, idmVectorH3 ρ₁ ρ₂ g₁ g₂ f n t = 0) :
    IsDefocusingIDM (idmVectorAnsatz ρ₁ ρ₂ ρ₁ k₀₁ g₁ f)
      (idmVectorAnsatz ρ₁ ρ₂ ρ₂ k₀₂ g₂ f) :=
  fun n t ↦ isDefocusingIDMAt_vectorAnsatz (hdg₁ n t) (hdg₂ n t) (hdf n t)
    (hf_ne (n - 1) t) (hf_ne n t) (hf_ne (n + 1) t) (hH1 n t) (hH2 n t) (hH3 n t)

end Papers.arxiv_2606_05123

end
