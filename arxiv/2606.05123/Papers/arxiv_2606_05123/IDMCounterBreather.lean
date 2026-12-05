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

public import Papers.arxiv_2606_05123.IDMCounterAlgebra

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Counter-Propagating Vector IDM Akhmediev Breathers and Existence Region

This module formalizes the second-order Hirota counter-propagating Akhmediev-type breather
solutions `(idmCounterSol1, idmCounterSol2)` of the defocusing two-component Integrable Discrete
Manakov (IDM) system, verifying their exact time derivatives, all three Hirota bilinear equations
(`idmVectorH1` for both components and `idmVectorH3`), global all-time positivity `f_n(t) > 0`
and `IsDefocusingIDM` regularity, spatial periodicity, homoclinic temporal asymptotics, and a
rigorous concrete existence witness for the Figure 7–8 parameters
`(ρ₁, ρ₂, k₀, k) = (0.4, 0.5, 0.3, 0.1)` of `arXiv:2606.05123v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.idmCounterSigmaR`, `idmCounterSigmaI`, `idmCounterSigma_eq`:
  real and imaginary temporal growth/oscillation rates `σ_r + i σ_i = -4 i Σ sin k`.
* `Papers.arxiv_2606_05123.idmCounterF`, `idmCounterG1`, `idmCounterG2`, `idmCounterSol1`,
  `idmCounterSol2`: counter-propagating Hirota tau-functions, physical vector fields, and
  wavenumber-exchange symmetry.
* `Papers.arxiv_2606_05123.hasDerivAt_idmCounterF`, `hasDerivAt_idmCounterG1`,
  `hasDerivAt_idmCounterG2`, `idmVectorH1_idmCounterG1`, `idmVectorH1_idmCounterG2`,
  `idmVectorH3_idmCounter`: exact time derivatives and Hirota bilinear verification.
* `Papers.arxiv_2606_05123.idmCounterF_pos`, `isDefocusingIDM_idmCounterSol`: global
  positivity and `IsDefocusingIDM` solution theorem for all `ε ∈ ℝ`.
* `Papers.arxiv_2606_05123.norm_idmCounterSol1_periodic_int`,
  `norm_idmCounterSol2_periodic_int`, `tendsto_idmCounterG1_div_F_atBot`,
  `tendsto_idmCounterG1_div_F_atTop`, `tendsto_norm_idmCounterSol1_atBot`,
  `tendsto_norm_idmCounterSol1_atTop`: spatial periodicity and homoclinic temporal asymptotics.
* `Papers.arxiv_2606_05123.idmDiscriminant_fig7_pos`, `exists_idmCounterSol_fig8`:
  rigorous positive discriminant proof and joint existence/regularity witness for Figures 7–8.

## Source correspondence

* `paper.tex:1056-1060`, `paper.tex:1071-1131`, `paper.tex:1164-1172`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex Filter

/-! ### Section 1: Hirota tau-functions, physical fields, and component symmetry -/

/-- Real temporal growth rate `σ_r = 4 (Im Σ) sin k` (`paper.tex:1087`). -/
noncomputable def idmCounterSigmaR (k : ℝ) (sig : ℂ) : ℝ := 4 * sig.im * Real.sin k

@[simp] theorem idmCounterSigmaR_apply (k : ℝ) (sig : ℂ) :
    idmCounterSigmaR k sig = 4 * sig.im * Real.sin k := by rfl

/-- Imaginary temporal frequency `σ_i = -4 (Re Σ) sin k` (`paper.tex:1087`). -/
noncomputable def idmCounterSigmaI (k : ℝ) (sig : ℂ) : ℝ := -4 * sig.re * Real.sin k

@[simp] theorem idmCounterSigmaI_apply (k : ℝ) (sig : ℂ) :
    idmCounterSigmaI k sig = -4 * sig.re * Real.sin k := by rfl

/-- Defining complex relation `i (σ_r + i σ_i) = 4 Σ sin k` (`paper.tex:1087`). -/
theorem idmCounterSigma_eq (k : ℝ) (sig : ℂ) :
    I * ((idmCounterSigmaR k sig : ℂ) + I * (idmCounterSigmaI k sig : ℂ)) =
      4 * sig * (Real.sin k : ℂ) := by
  apply Complex.ext <;> simp [idmCounterSigmaR_apply, idmCounterSigmaI_apply]

/-- Common real Hirota denominator `f_n(t)` (`paper.tex:1074, 1109, 1121`). -/
noncomputable def idmCounterF (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  1 + 2 * ε * Real.exp (idmCounterSigmaR k sig * t) *
      Real.cos (2 * k * (n : ℝ) + idmCounterSigmaI k sig * t) +
    ε ^ 2 * idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) *
      Real.exp (2 * idmCounterSigmaR k sig * t)

@[simp] theorem idmCounterF_apply (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmCounterF ρ₁ ρ₂ k₀ k sig ε n t =
      1 + 2 * ε * Real.exp (idmCounterSigmaR k sig * t) *
          Real.cos (2 * k * (n : ℝ) + idmCounterSigmaI k sig * t) +
        ε ^ 2 *
          idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) *
          Real.exp (2 * idmCounterSigmaR k sig * t) := by rfl

/-- First-component Hirota numerator `g_n^{(1)}(t)` (`paper.tex:1075, 1110, 1121`). -/
noncomputable def idmCounterG1 (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  let a := idmCounterA ρ₁ ρ₂ k₀ k sig
  let γ := idmCounterGamma ρ₁ ρ₂ k a (idmCounterB ρ₁ ρ₂ k₀ k sig)
  1 + (ε : ℂ) * (Real.exp (idmCounterSigmaR k sig * t) : ℂ) *
      (a * Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) +
        (starRingEnd ℂ a)⁻¹ *
          Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ))) +
    (ε : ℂ) ^ 2 * (a / starRingEnd ℂ a) * (γ : ℂ) *
      (Real.exp (2 * idmCounterSigmaR k sig * t) : ℂ)

@[simp] theorem idmCounterG1_apply (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t =
      1 + (ε : ℂ) * (Real.exp (idmCounterSigmaR k sig * t) : ℂ) *
          (idmCounterA ρ₁ ρ₂ k₀ k sig *
              Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) +
            (starRingEnd ℂ (idmCounterA ρ₁ ρ₂ k₀ k sig))⁻¹ *
              Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ))) +
        (ε : ℂ) ^ 2 * (idmCounterA ρ₁ ρ₂ k₀ k sig / starRingEnd ℂ (idmCounterA ρ₁ ρ₂ k₀ k sig)) *
          (idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig)
            (idmCounterB ρ₁ ρ₂ k₀ k sig) : ℂ) *
          (Real.exp (2 * idmCounterSigmaR k sig * t) : ℂ) := by rfl

/-- Second-component Hirota numerator `g_n^{(2)}(t)` (`paper.tex:1076, 1111, 1122`). -/
noncomputable def idmCounterG2 (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  let b := idmCounterB ρ₁ ρ₂ k₀ k sig
  let γ := idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) b
  1 + (ε : ℂ) * (Real.exp (idmCounterSigmaR k sig * t) : ℂ) *
      (b * Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) +
        (starRingEnd ℂ b)⁻¹ *
          Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ))) +
    (ε : ℂ) ^ 2 * (b / starRingEnd ℂ b) * (γ : ℂ) *
      (Real.exp (2 * idmCounterSigmaR k sig * t) : ℂ)

@[simp] theorem idmCounterG2_apply (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t =
      1 + (ε : ℂ) * (Real.exp (idmCounterSigmaR k sig * t) : ℂ) *
          (idmCounterB ρ₁ ρ₂ k₀ k sig *
              Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) +
            (starRingEnd ℂ (idmCounterB ρ₁ ρ₂ k₀ k sig))⁻¹ *
              Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ))) +
        (ε : ℂ) ^ 2 * (idmCounterB ρ₁ ρ₂ k₀ k sig / starRingEnd ℂ (idmCounterB ρ₁ ρ₂ k₀ k sig)) *
          (idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig)
            (idmCounterB ρ₁ ρ₂ k₀ k sig) : ℂ) *
          (Real.exp (2 * idmCounterSigmaR k sig * t) : ℂ) := by rfl

/-- First physical component `q_n^{(1)}(t)` of the counter-propagating breather
(`paper.tex:1121`). -/
noncomputable def idmCounterSol1 (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  idmVectorAnsatz ρ₁ ρ₂ ρ₁ k₀ (idmCounterG1 ρ₁ ρ₂ k₀ k sig ε) (idmCounterF ρ₁ ρ₂ k₀ k sig ε) n t

@[simp] theorem idmCounterSol1_apply (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmCounterSol1 ρ₁ ρ₂ k₀ k sig ε n t =
      idmVectorAnsatz ρ₁ ρ₂ ρ₁ k₀ (idmCounterG1 ρ₁ ρ₂ k₀ k sig ε)
        (idmCounterF ρ₁ ρ₂ k₀ k sig ε) n t := by rfl

/-- Second physical component `q_n^{(2)}(t)` of the counter-propagating breather
(`paper.tex:1122`). -/
noncomputable def idmCounterSol2 (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  idmVectorAnsatz ρ₁ ρ₂ ρ₂ (-k₀) (idmCounterG2 ρ₁ ρ₂ k₀ k sig ε)
    (idmCounterF ρ₁ ρ₂ k₀ k sig ε) n t

@[simp] theorem idmCounterSol2_apply (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmCounterSol2 ρ₁ ρ₂ k₀ k sig ε n t =
      idmVectorAnsatz ρ₁ ρ₂ ρ₂ (-k₀) (idmCounterG2 ρ₁ ρ₂ k₀ k sig ε)
        (idmCounterF ρ₁ ρ₂ k₀ k sig ε) n t := by rfl

/-- Pointwise modulus of `idmCounterSol1` in terms of `g₁ / f`. -/
theorem norm_idmCounterSol1 (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    ‖idmCounterSol1 ρ₁ ρ₂ k₀ k sig ε n t‖ =
      |ρ₁| * ‖idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t / (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ)‖ := by
  rw [idmCounterSol1_apply, norm_idmVectorAnsatz, norm_div, Complex.norm_real, Real.norm_eq_abs]

/-- Pointwise modulus of `idmCounterSol2` in terms of `g₂ / f`. -/
theorem norm_idmCounterSol2 (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    ‖idmCounterSol2 ρ₁ ρ₂ k₀ k sig ε n t‖ =
      |ρ₂| * ‖idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t / (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ)‖ := by
  rw [idmCounterSol2_apply, norm_idmVectorAnsatz, norm_div, Complex.norm_real, Real.norm_eq_abs]

/-- Symmetry of `idmR0` under component exchange `(ρ₁, ρ₂) ↦ (ρ₂, ρ₁)`. -/
theorem idmR0_comm (ρ₁ ρ₂ : ℝ) : idmR0 ρ₂ ρ₁ = idmR0 ρ₁ ρ₂ := by
  simp only [idmR0_apply]; ring

/-- Invariance of `idmQuarticPoly` under `(ρ₁, ρ₂, k₀) ↦ (ρ₂, ρ₁, -k₀)`. -/
theorem idmQuarticPoly_swap (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) :
    idmQuarticPoly ρ₂ ρ₁ (-k₀) k sig = idmQuarticPoly ρ₁ ρ₂ k₀ k sig := by
  have hs0 : idmQuarticS0 ρ₂ ρ₁ (-k₀) k = idmQuarticS0 ρ₁ ρ₂ k₀ k := by
    simp only [idmQuarticS0_apply, idmR0_comm, Real.cos_neg]
  have hs1 : idmQuarticS1 ρ₂ ρ₁ (-k₀) k = idmQuarticS1 ρ₁ ρ₂ k₀ k := by
    simp only [idmQuarticS1_apply, idmR0_comm, Real.cos_neg, Real.sin_neg]; ring
  have hs2 : idmQuarticS2 ρ₂ ρ₁ (-k₀) k = idmQuarticS2 ρ₁ ρ₂ k₀ k := by
    simp only [idmQuarticS2_apply, idmR0_comm, show 2 * (-k₀) = -(2 * k₀) by ring,
      Real.cos_neg, Real.sin_neg, neg_sq]; ring_nf
  simp only [idmQuarticPoly_apply, hs0, hs1, hs2]

/-- Invariance of `idmCounterGamma` under `(ρ₁, ρ₂, k₀) ↦ (ρ₂, ρ₁, -k₀)`. -/
theorem idmCounterGamma_swap (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) :
    idmCounterGamma ρ₂ ρ₁ k (idmCounterA ρ₂ ρ₁ (-k₀) k sig) (idmCounterB ρ₂ ρ₁ (-k₀) k sig) =
      idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) := by
  have ha : idmCounterA ρ₂ ρ₁ (-k₀) k sig = idmCounterB ρ₁ ρ₂ k₀ k sig := by
    rw [idmCounterB_eq_idmCounterA_neg]; simp only [idmCounterA_apply, idmR0_comm]
  have hb : idmCounterB ρ₂ ρ₁ (-k₀) k sig = idmCounterA ρ₁ ρ₂ k₀ k sig := by
    rw [idmCounterB_eq_idmCounterA_neg, neg_neg]; simp only [idmCounterA_apply, idmR0_comm]
  rw [ha, hb, idmCounterGamma_apply, idmCounterGamma_apply]
  congr 1
  · simp only [idmCounterGammaNum_apply]; rw [mul_comm (idmCounterB ρ₁ ρ₂ k₀ k sig)]; ring
  · simp only [idmCounterGammaDen_apply]; ring

/-- Invariance of `idmCounterF` under `(ρ₁, ρ₂, k₀) ↦ (ρ₂, ρ₁, -k₀)`. -/
theorem idmCounterF_swap (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmCounterF ρ₂ ρ₁ (-k₀) k sig ε n t = idmCounterF ρ₁ ρ₂ k₀ k sig ε n t := by
  simp only [idmCounterF_apply, idmCounterGamma_swap]

/-- Counter-propagating symmetry `idmCounterG2 ρ₁ ρ₂ k₀ = idmCounterG1 ρ₂ ρ₁ (-k₀)`. -/
theorem idmCounterG2_eq_idmCounterG1_swap (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t = idmCounterG1 ρ₂ ρ₁ (-k₀) k sig ε n t := by
  have hb : idmCounterB ρ₁ ρ₂ k₀ k sig = idmCounterA ρ₂ ρ₁ (-k₀) k sig := by
    rw [idmCounterB_eq_idmCounterA_neg]; simp only [idmCounterA_apply, idmR0_comm]
  simp only [idmCounterG2_apply, idmCounterG1_apply, idmCounterGamma_swap, hb]

/-! ### Section 2: Time derivatives and exact Hirota bilinear verification -/

private noncomputable def counterE (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  (ε : ℂ) * Complex.exp (((idmCounterSigmaR k sig * t : ℝ) : ℂ) +
    I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ))

private noncomputable def counterEc (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  (ε : ℂ) * Complex.exp (((idmCounterSigmaR k sig * t : ℝ) : ℂ) -
    I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ))

private lemma counterEc_eq_conj (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    counterEc k sig ε n t = starRingEnd ℂ (counterE k sig ε n t) := by
  simp only [counterEc, counterE, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_add,
    Complex.conj_I, neg_mul, sub_eq_add_neg]

private lemma counterE_eq_exp_mul (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    counterE k sig ε n t = (ε : ℂ) * (Real.exp (idmCounterSigmaR k sig * t) : ℂ) *
      Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) := by
  simp only [counterE, Complex.exp_add, Complex.ofReal_exp]; ring

private lemma counterEc_eq_exp_mul (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    counterEc k sig ε n t = (ε : ℂ) * (Real.exp (idmCounterSigmaR k sig * t) : ℂ) *
      Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) := by
  simp only [counterEc, sub_eq_add_neg, Complex.exp_add, Complex.ofReal_exp, neg_mul]; ring

private lemma counterE_mul_counterEc (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    counterE k sig ε n t * counterEc k sig ε n t =
      (ε : ℂ) ^ 2 * (Real.exp (2 * idmCounterSigmaR k sig * t) : ℂ) := by
  rw [counterE, counterEc, mul_mul_mul_comm, ← sq, ← Complex.exp_add]
  have h1 : (((idmCounterSigmaR k sig * t : ℝ) : ℂ) +
        I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) +
      (((idmCounterSigmaR k sig * t : ℝ) : ℂ) -
        I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) =
      ((2 * idmCounterSigmaR k sig * t : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.ofReal_exp]

private lemma counterE_add_counterEc (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    counterE k sig ε n t + counterEc k sig ε n t =
      ((2 * ε * Real.exp (idmCounterSigmaR k sig * t) *
        Real.cos (2 * k * (n : ℝ) + idmCounterSigmaI k sig * t) : ℝ) : ℂ) := by
  rw [counterE_eq_exp_mul, counterEc_eq_exp_mul]
  set θ := 2 * k * (n : ℝ) + idmCounterSigmaI k sig * t
  have hcos : Complex.exp (I * (θ : ℂ)) + Complex.exp (-I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
    rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, show -I * (θ : ℂ) = -(θ : ℂ) * I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos]
    ring
  calc (ε : ℂ) * (Real.exp (idmCounterSigmaR k sig * t) : ℂ) * Complex.exp (I * (θ : ℂ)) +
        (ε : ℂ) * (Real.exp (idmCounterSigmaR k sig * t) : ℂ) * Complex.exp (-I * (θ : ℂ))
      = (ε : ℂ) * (Real.exp (idmCounterSigmaR k sig * t) : ℂ) *
          (Complex.exp (I * (θ : ℂ)) + Complex.exp (-I * (θ : ℂ))) := by ring
    _ = ((2 * ε * Real.exp (idmCounterSigmaR k sig * t) * Real.cos θ : ℝ) : ℂ) := by
      rw [hcos]; push_cast; ring

private lemma counterE_shift (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    counterE k sig ε (n + 1) t = Complex.exp (I * (2 * k : ℂ)) * counterE k sig ε n t ∧
      counterE k sig ε (n - 1) t = Complex.exp (-I * (2 * k : ℂ)) * counterE k sig ε n t ∧
      counterEc k sig ε (n + 1) t = Complex.exp (-I * (2 * k : ℂ)) * counterEc k sig ε n t ∧
      counterEc k sig ε (n - 1) t = Complex.exp (I * (2 * k : ℂ)) * counterEc k sig ε n t := by
  have hp : ((idmCounterSigmaR k sig * t : ℝ) : ℂ) +
      I * ((2 * k * ((n + 1 : ℤ) : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ) =
      I * (2 * k : ℂ) + (((idmCounterSigmaR k sig * t : ℝ) : ℂ) +
        I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) := by push_cast; ring
  have hm : ((idmCounterSigmaR k sig * t : ℝ) : ℂ) +
      I * ((2 * k * ((n - 1 : ℤ) : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ) =
      -I * (2 * k : ℂ) + (((idmCounterSigmaR k sig * t : ℝ) : ℂ) +
        I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) := by push_cast; ring
  have hpc : ((idmCounterSigmaR k sig * t : ℝ) : ℂ) -
      I * ((2 * k * ((n + 1 : ℤ) : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ) =
      -I * (2 * k : ℂ) + (((idmCounterSigmaR k sig * t : ℝ) : ℂ) -
        I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) := by push_cast; ring
  have hmc : ((idmCounterSigmaR k sig * t : ℝ) : ℂ) -
      I * ((2 * k * ((n - 1 : ℤ) : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ) =
      I * (2 * k : ℂ) + (((idmCounterSigmaR k sig * t : ℝ) : ℂ) -
        I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [counterE, counterEc, hp, hm, hpc, hmc, Complex.exp_add] <;> ring

private lemma counterSigma_add_eq (k : ℝ) (sig : ℂ) :
    (idmCounterSigmaR k sig : ℂ) + I * (idmCounterSigmaI k sig : ℂ) =
      -4 * I * sig * (Real.sin k : ℂ) := by
  have h := congrArg (-I * ·) (idmCounterSigma_eq k sig)
  calc (idmCounterSigmaR k sig : ℂ) + I * (idmCounterSigmaI k sig : ℂ)
      = -I * (I * ((idmCounterSigmaR k sig : ℂ) + I * (idmCounterSigmaI k sig : ℂ))) := by
        rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    _ = -4 * I * sig * (Real.sin k : ℂ) := by rw [h]; ring

private lemma counterSigma_sub_eq (k : ℝ) (sig : ℂ) :
    (idmCounterSigmaR k sig : ℂ) - I * (idmCounterSigmaI k sig : ℂ) =
      4 * I * starRingEnd ℂ sig * (Real.sin k : ℂ) := by
  have h := congrArg (starRingEnd ℂ) (counterSigma_add_eq k sig)
  simpa only [map_add, map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, neg_mul, neg_neg, sub_eq_add_neg] using h

private lemma hasDerivAt_lin_mul (b t : ℝ) : HasDerivAt (fun s : ℝ ↦ b * s) b t :=
  ((hasDerivAt_id' t).const_mul b).congr_deriv (mul_one b)

private lemma hasDerivAt_lin_real (a b t : ℝ) : HasDerivAt (fun s : ℝ ↦ a + b * s) b t :=
  (hasDerivAt_lin_mul b t).const_add a

private lemma hasDerivAt_counterE_sig (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (counterE k sig ε n)
      (((idmCounterSigmaR k sig : ℂ) + I * (idmCounterSigmaI k sig : ℂ)) *
        counterE k sig ε n t) t := by
  have hre := (hasDerivAt_lin_mul (idmCounterSigmaR k sig) t).ofReal_comp
  have him := (hasDerivAt_lin_real (2 * k * (n : ℝ)) (idmCounterSigmaI k sig) t).ofReal_comp
  refine ((hre.add (him.const_mul I)).cexp.const_mul (ε : ℂ)).congr_deriv ?_
  dsimp only [counterE]; simp only [Pi.add_apply]; ring

private lemma hasDerivAt_counterEc_sig (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (counterEc k sig ε n)
      (((idmCounterSigmaR k sig : ℂ) - I * (idmCounterSigmaI k sig : ℂ)) *
        counterEc k sig ε n t) t := by
  have hre := (hasDerivAt_lin_mul (idmCounterSigmaR k sig) t).ofReal_comp
  have him := (hasDerivAt_lin_real (2 * k * (n : ℝ)) (idmCounterSigmaI k sig) t).ofReal_comp
  refine ((hre.sub (him.const_mul I)).cexp.const_mul (ε : ℂ)).congr_deriv ?_
  dsimp only [counterEc]; simp only [Pi.sub_apply]; ring

private lemma hasDerivAt_counterE (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (counterE k sig ε n)
      (-4 * I * sig * (Real.sin k : ℂ) * counterE k sig ε n t) t := by
  refine (hasDerivAt_counterE_sig k sig ε n t).congr_deriv ?_
  rw [counterSigma_add_eq]

private lemma hasDerivAt_counterEc (k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (counterEc k sig ε n)
      (4 * I * starRingEnd ℂ sig * (Real.sin k : ℂ) * counterEc k sig ε n t) t := by
  refine (hasDerivAt_counterEc_sig k sig ε n t).congr_deriv ?_
  rw [counterSigma_sub_eq]

private lemma counterF_eq_poly (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    let γ := idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig)
    (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ) = 1 + counterE k sig ε n t + counterEc k sig ε n t +
      (γ : ℂ) * counterE k sig ε n t * counterEc k sig ε n t := by
  dsimp only
  have hadd := counterE_add_counterEc k sig ε n t
  have hmul := counterE_mul_counterEc k sig ε n t
  rw [idmCounterF_apply, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_one, ← hadd]
  have h2 : ((ε ^ 2 * idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig)
      (idmCounterB ρ₁ ρ₂ k₀ k sig) * Real.exp (2 * idmCounterSigmaR k sig * t) : ℝ) : ℂ) =
      (idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig)
        (idmCounterB ρ₁ ρ₂ k₀ k sig) : ℂ) *
        (counterE k sig ε n t * counterEc k sig ε n t) := by
    rw [hmul]; push_cast; ring
  rw [h2]; ring

private lemma counterG1_eq_poly (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    let a := idmCounterA ρ₁ ρ₂ k₀ k sig
    let γ := idmCounterGamma ρ₁ ρ₂ k a (idmCounterB ρ₁ ρ₂ k₀ k sig)
    idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t = 1 + a * counterE k sig ε n t +
      (starRingEnd ℂ a)⁻¹ * counterEc k sig ε n t +
      (a / starRingEnd ℂ a) * (γ : ℂ) * counterE k sig ε n t * counterEc k sig ε n t := by
  dsimp only
  have hmul := counterE_mul_counterEc k sig ε n t
  rw [idmCounterG1_apply, counterE_eq_exp_mul, counterEc_eq_exp_mul]
  rw [counterE_eq_exp_mul, counterEc_eq_exp_mul] at hmul
  linear_combination ((idmCounterA ρ₁ ρ₂ k₀ k sig / starRingEnd ℂ (idmCounterA ρ₁ ρ₂ k₀ k sig)) *
    (idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig)
      (idmCounterB ρ₁ ρ₂ k₀ k sig) : ℂ)) * hmul.symm

private lemma counterG2_eq_poly (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    let b := idmCounterB ρ₁ ρ₂ k₀ k sig
    let γ := idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) b
    idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t = 1 + b * counterE k sig ε n t +
      (starRingEnd ℂ b)⁻¹ * counterEc k sig ε n t +
      (b / starRingEnd ℂ b) * (γ : ℂ) * counterE k sig ε n t * counterEc k sig ε n t := by
  dsimp only
  have hmul := counterE_mul_counterEc k sig ε n t
  rw [idmCounterG2_apply, counterE_eq_exp_mul, counterEc_eq_exp_mul]
  rw [counterE_eq_exp_mul, counterEc_eq_exp_mul] at hmul
  linear_combination ((idmCounterB ρ₁ ρ₂ k₀ k sig / starRingEnd ℂ (idmCounterB ρ₁ ρ₂ k₀ k sig)) *
    (idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig)
      (idmCounterB ρ₁ ρ₂ k₀ k sig) : ℂ)) * hmul.symm

/-- Exact time derivative of `idmCounterF` (`paper.tex:1057-1058`). -/
theorem hasDerivAt_idmCounterF (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    let σr := idmCounterSigmaR k sig
    let σi := idmCounterSigmaI k sig
    let γ := idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig)
    HasDerivAt (idmCounterF ρ₁ ρ₂ k₀ k sig ε n)
      (2 * ε * Real.exp (σr * t) *
          (σr * Real.cos (2 * k * (n : ℝ) + σi * t) - σi * Real.sin (2 * k * (n : ℝ) + σi * t)) +
        2 * ε ^ 2 * γ * σr * Real.exp (2 * σr * t)) t := by
  dsimp only
  have he1 := (hasDerivAt_lin_mul (idmCounterSigmaR k sig) t).exp
  have hcos := (hasDerivAt_lin_real (2 * k * (n : ℝ)) (idmCounterSigmaI k sig) t).cos
  have he2 := (hasDerivAt_lin_mul (2 * idmCounterSigmaR k sig) t).exp
  have hd := ((hasDerivAt_const t (1 : ℝ)).add ((he1.const_mul (2 * ε)).mul hcos)).add
    (he2.const_mul (ε ^ 2 * idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig)
      (idmCounterB ρ₁ ρ₂ k₀ k sig)))
  exact (hd.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp only [Pi.add_apply, Pi.mul_apply]; rw [idmCounterF_apply])

private lemma hasDerivAt_counterGOf (k : ℝ) (sig c : ℂ) (γ ε : ℝ) (n : ℤ) (t : ℝ) :
    let σr := idmCounterSigmaR k sig
    let σi := idmCounterSigmaI k sig
    HasDerivAt (fun s : ℝ ↦
        1 + (ε : ℂ) * (Real.exp (σr * s) : ℂ) *
            (c * Complex.exp (I * ((2 * k * (n : ℝ) + σi * s : ℝ) : ℂ)) +
              (starRingEnd ℂ c)⁻¹ *
                Complex.exp (-I * ((2 * k * (n : ℝ) + σi * s : ℝ) : ℂ))) +
          (ε : ℂ) ^ 2 * (c / starRingEnd ℂ c) * (γ : ℂ) * (Real.exp (2 * σr * s) : ℂ))
      ((ε : ℂ) * (Real.exp (σr * t) : ℂ) *
          (c * ((σr : ℂ) + I * (σi : ℂ)) *
              Complex.exp (I * ((2 * k * (n : ℝ) + σi * t : ℝ) : ℂ)) +
            (starRingEnd ℂ c)⁻¹ * ((σr : ℂ) - I * (σi : ℂ)) *
              Complex.exp (-I * ((2 * k * (n : ℝ) + σi * t : ℝ) : ℂ))) +
        2 * (σr : ℂ) * (ε : ℂ) ^ 2 * (c / starRingEnd ℂ c) * (γ : ℂ) *
          (Real.exp (2 * σr * t) : ℂ)) t := by
  have hE := hasDerivAt_counterE_sig k sig ε n t
  have hEc := hasDerivAt_counterEc_sig k sig ε n t
  have hd := (((hasDerivAt_const t (1 : ℂ)).add (hE.const_mul c)).add
    (hEc.const_mul (starRingEnd ℂ c)⁻¹)).add
    ((hE.mul hEc).const_mul ((c / starRingEnd ℂ c) * (γ : ℂ)))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · have hmul := counterE_mul_counterEc k sig ε n t
    rw [counterE_eq_exp_mul, counterEc_eq_exp_mul] at hmul ⊢
    linear_combination
      ((c / starRingEnd ℂ c) * (γ : ℂ) * (2 * (idmCounterSigmaR k sig : ℂ))) * hmul
  · simp only [Pi.add_apply, Pi.mul_apply]
    have hmul := counterE_mul_counterEc k sig ε n s
    rw [counterE_eq_exp_mul, counterEc_eq_exp_mul] at hmul ⊢
    linear_combination -((c / starRingEnd ℂ c) * (γ : ℂ)) * hmul

/-- Exact time derivative of `idmCounterG1` (`paper.tex:1057`). -/
theorem hasDerivAt_idmCounterG1 (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    let a := idmCounterA ρ₁ ρ₂ k₀ k sig
    let σr := idmCounterSigmaR k sig
    let σi := idmCounterSigmaI k sig
    let γ := idmCounterGamma ρ₁ ρ₂ k a (idmCounterB ρ₁ ρ₂ k₀ k sig)
    HasDerivAt (idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n)
      ((ε : ℂ) * (Real.exp (σr * t) : ℂ) *
          (a * ((σr : ℂ) + I * (σi : ℂ)) *
              Complex.exp (I * ((2 * k * (n : ℝ) + σi * t : ℝ) : ℂ)) +
            (starRingEnd ℂ a)⁻¹ * ((σr : ℂ) - I * (σi : ℂ)) *
              Complex.exp (-I * ((2 * k * (n : ℝ) + σi * t : ℝ) : ℂ))) +
        2 * (σr : ℂ) * (ε : ℂ) ^ 2 * (a / starRingEnd ℂ a) * (γ : ℂ) *
          (Real.exp (2 * σr * t) : ℂ)) t :=
  (hasDerivAt_counterGOf k sig (idmCounterA ρ₁ ρ₂ k₀ k sig)
    (idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig))
    ε n t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by rw [idmCounterG1_apply])

/-- Exact time derivative of `idmCounterG2` (`paper.tex:1058`). -/
theorem hasDerivAt_idmCounterG2 (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    let b := idmCounterB ρ₁ ρ₂ k₀ k sig
    let σr := idmCounterSigmaR k sig
    let σi := idmCounterSigmaI k sig
    let γ := idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) b
    HasDerivAt (idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n)
      ((ε : ℂ) * (Real.exp (σr * t) : ℂ) *
          (b * ((σr : ℂ) + I * (σi : ℂ)) *
              Complex.exp (I * ((2 * k * (n : ℝ) + σi * t : ℝ) : ℂ)) +
            (starRingEnd ℂ b)⁻¹ * ((σr : ℂ) - I * (σi : ℂ)) *
              Complex.exp (-I * ((2 * k * (n : ℝ) + σi * t : ℝ) : ℂ))) +
        2 * (σr : ℂ) * (ε : ℂ) ^ 2 * (b / starRingEnd ℂ b) * (γ : ℂ) *
          (Real.exp (2 * σr * t) : ℂ)) t :=
  (hasDerivAt_counterGOf k sig (idmCounterB ρ₁ ρ₂ k₀ k sig)
    (idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig))
    ε n t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by rw [idmCounterG2_apply])

private lemma deriv_counterF_poly (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    let γ := idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig)
    let E := counterE k sig ε n t
    let Ec := counterEc k sig ε n t
    let dE := -4 * I * sig * (Real.sin k : ℂ) * E
    let dEc := 4 * I * starRingEnd ℂ sig * (Real.sin k : ℂ) * Ec
    ((deriv (idmCounterF ρ₁ ρ₂ k₀ k sig ε n) t : ℝ) : ℂ) =
      dE + dEc + (γ : ℂ) * (dE * Ec + E * dEc) := by
  have hF0 := hasDerivAt_idmCounterF ρ₁ ρ₂ k₀ k sig ε n t
  have hF : HasDerivAt (fun s : ℝ ↦ (idmCounterF ρ₁ ρ₂ k₀ k sig ε n s : ℂ))
      ((deriv (idmCounterF ρ₁ ρ₂ k₀ k sig ε n) t : ℝ) : ℂ) t := by
    rw [hF0.deriv]; exact hF0.ofReal_comp
  have hE := hasDerivAt_counterE k sig ε n t
  have hEc := hasDerivAt_counterEc k sig ε n t
  have hF2 := (((hasDerivAt_const t (1 : ℂ)).add hE).add hEc).add
    ((hE.mul hEc).const_mul ((idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig)
      (idmCounterB ρ₁ ρ₂ k₀ k sig) : ℂ)))
  have hF2' := hF2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp only [Pi.add_apply, Pi.mul_apply]
    exact (counterF_eq_poly ρ₁ ρ₂ k₀ k sig ε n s).trans (by ring))
  exact (hF.unique hF2').trans (by ring)

private lemma deriv_counterG1_poly (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) (ε : ℝ) (n : ℤ) (t : ℝ) :
    let a := idmCounterA ρ₁ ρ₂ k₀ k sig
    let γ := idmCounterGamma ρ₁ ρ₂ k a (idmCounterB ρ₁ ρ₂ k₀ k sig)
    let E := counterE k sig ε n t
    let Ec := counterEc k sig ε n t
    let dE := -4 * I * sig * (Real.sin k : ℂ) * E
    let dEc := 4 * I * starRingEnd ℂ sig * (Real.sin k : ℂ) * Ec
    deriv (idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n) t =
      a * dE + (starRingEnd ℂ a)⁻¹ * dEc + (a / starRingEnd ℂ a) * (γ : ℂ) *
        (dE * Ec + E * dEc) := by
  have hG1 := hasDerivAt_idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t
  have hE := hasDerivAt_counterE k sig ε n t
  have hEc := hasDerivAt_counterEc k sig ε n t
  have hG2 := (((hasDerivAt_const t (1 : ℂ)).add (hE.const_mul (idmCounterA ρ₁ ρ₂ k₀ k sig))).add
    (hEc.const_mul (starRingEnd ℂ (idmCounterA ρ₁ ρ₂ k₀ k sig))⁻¹)).add
    ((hE.mul hEc).const_mul ((idmCounterA ρ₁ ρ₂ k₀ k sig /
      starRingEnd ℂ (idmCounterA ρ₁ ρ₂ k₀ k sig)) *
      (idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig)
        (idmCounterB ρ₁ ρ₂ k₀ k sig) : ℂ)))
  have hG2' := hG2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp only [Pi.add_apply, Pi.mul_apply]
    exact (counterG1_eq_poly ρ₁ ρ₂ k₀ k sig ε n s).trans (by ring))
  rw [hG1.deriv]; exact (hG1.unique hG2').trans (by ring)

private lemma sub_ofReal_ne_zero {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) : z - (r : ℂ) ≠ 0 :=
  fun h ↦ hz (by simpa using congrArg Complex.im h)

private lemma add_ofReal_ne_zero {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) : z + (r : ℂ) ≠ 0 := by
  simpa [sub_neg_eq_add] using sub_ofReal_ne_zero hz (-r)

private lemma exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (I * (x : ℂ)) = (Real.cos x : ℂ) + I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm _ I]

private lemma exp_neg_I_mul_ofReal (x : ℝ) :
    Complex.exp (-I * (x : ℂ)) = (Real.cos x : ℂ) - I * (Real.sin x : ℂ) := by
  have h : -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma h1_counter_11_zero {R0 ck0 sk0 ck sk : ℝ} {sig sigc a ac : ℂ}
    (hck0 : (ck0 : ℂ) ^ 2 + (sk0 : ℂ) ^ 2 = 1) (hck : (ck : ℂ) ^ 2 + (sk : ℂ) ^ 2 = 1)
    (hDa : sig - ((R0 * (sk0 * ck + ck0 * sk) : ℝ) : ℂ) ≠ 0)
    (hDac : sigc - ((R0 * (sk0 * ck + ck0 * sk) : ℝ) : ℂ) ≠ 0)
    (hsig_sub : sig - sigc ≠ 0)
    (ha : a = (sig - ((R0 * (sk0 * ck - ck0 * sk) : ℝ) : ℂ)) /
      (sig - ((R0 * (sk0 * ck + ck0 * sk) : ℝ) : ℂ)))
    (hac : ac = (sigc - ((R0 * (sk0 * ck - ck0 * sk) : ℝ) : ℂ)) /
      (sigc - ((R0 * (sk0 * ck + ck0 * sk) : ℝ) : ℂ))) :
    let gam : ℂ := 1 - 4 * (sk : ℂ) ^ 2 * ((R0 : ℂ) ^ 2 * (ck : ℂ) ^ 2 - sig * sigc) /
      (sig - sigc) ^ 2
    4 * (R0 : ℂ) * a * (ck : ℂ) * ac * (sk : ℂ) ^ 2 * (sk0 : ℂ) -
      2 * (R0 : ℂ) * a * (ck : ℂ) * ac * (sk0 : ℂ) +
      4 * (R0 : ℂ) * a * (ck0 : ℂ) * ac * (sk : ℂ) ^ 3 -
      4 * (R0 : ℂ) * a * (ck0 : ℂ) * ac * (sk : ℂ) -
      4 * (R0 : ℂ) * (ck : ℂ) * (sk : ℂ) ^ 2 * (sk0 : ℂ) +
      2 * (R0 : ℂ) * (ck : ℂ) * (sk0 : ℂ) +
      4 * (R0 : ℂ) * (ck0 : ℂ) * (sk : ℂ) ^ 3 -
      4 * (R0 : ℂ) * (ck0 : ℂ) * (sk : ℂ) +
      a * ac * sig + a * ac * sigc + a * gam * sig - a * gam * sigc -
      ac * gam * sig + ac * gam * sigc - sig - sigc = 0 := by
  dsimp only; rw [ha, hac]; field_simp [hDa, hDac, hsig_sub]; push_cast
  linear_combination
    (8 * (R0 : ℂ) ^ 3 * (ck0 : ℂ) * (sk : ℂ) ^ 3 * (sig - sigc) ^ 2 * (1 - (sk0 : ℂ) ^ 2)) *
      (sub_eq_zero.mpr hck) -
    (8 * (R0 : ℂ) ^ 3 * (ck0 : ℂ) * (sk : ℂ) ^ 3 * (sig - sigc) ^ 2 * (1 - (sk : ℂ) ^ 2)) *
      (sub_eq_zero.mpr hck0)

private lemma h1_counter_poly_zero {R0 ck0 sk0 ck sk : ℝ} {sig sigc a ac gam E Ec : ℂ}
    (hac_ne : ac ≠ 0) (hck0 : (ck0 : ℂ) ^ 2 + (sk0 : ℂ) ^ 2 = 1)
    (hck : (ck : ℂ) ^ 2 + (sk : ℂ) ^ 2 = 1)
    (hDa : sig - ((R0 * (sk0 * ck + ck0 * sk) : ℝ) : ℂ) ≠ 0)
    (hDac : sigc - ((R0 * (sk0 * ck + ck0 * sk) : ℝ) : ℂ) ≠ 0)
    (hsig_sub : sig - sigc ≠ 0)
    (ha : a = (sig - ((R0 * (sk0 * ck - ck0 * sk) : ℝ) : ℂ)) /
      (sig - ((R0 * (sk0 * ck + ck0 * sk) : ℝ) : ℂ)))
    (hac : ac = (sigc - ((R0 * (sk0 * ck - ck0 * sk) : ℝ) : ℂ)) /
      (sigc - ((R0 * (sk0 * ck + ck0 * sk) : ℝ) : ℂ)))
    (hgam : gam = 1 - 4 * (sk : ℂ) ^ 2 * ((R0 : ℂ) ^ 2 * (ck : ℂ) ^ 2 - sig * sigc) /
      (sig - sigc) ^ 2)
    (heq2 : 4 * (1 + a) * (R0 : ℂ) * (ck0 : ℂ) * (sk : ℂ) ^ 2 +
      (1 - a) * (4 * sig * (sk : ℂ) - 4 * (R0 : ℂ) * (sk : ℂ) * (ck : ℂ) * (sk0 : ℂ)) = 0)
    (heq2c : 4 * (1 + ac) * (R0 : ℂ) * (ck0 : ℂ) * (sk : ℂ) ^ 2 +
      (1 - ac) * (4 * sigc * (sk : ℂ) - 4 * (R0 : ℂ) * (sk : ℂ) * (ck : ℂ) * (sk0 : ℂ)) = 0) :
    let eik0 := (ck0 : ℂ) + I * (sk0 : ℂ)
    let emik0 := (ck0 : ℂ) - I * (sk0 : ℂ)
    let e2ik := ((ck : ℂ) + I * (sk : ℂ)) ^ 2
    let em2ik := ((ck : ℂ) - I * (sk : ℂ)) ^ 2
    let f0 := 1 + E + Ec + gam * E * Ec
    let fp := 1 + e2ik * E + em2ik * Ec + gam * (e2ik * E) * (em2ik * Ec)
    let fm := 1 + em2ik * E + e2ik * Ec + gam * (em2ik * E) * (e2ik * Ec)
    let g0 := 1 + a * E + ac⁻¹ * Ec + (a / ac) * gam * E * Ec
    let gp := 1 + a * (e2ik * E) + ac⁻¹ * (em2ik * Ec) + (a / ac) * gam * (e2ik * E) * (em2ik * Ec)
    let gm := 1 + a * (em2ik * E) + ac⁻¹ * (e2ik * Ec) + (a / ac) * gam * (em2ik * E) * (e2ik * Ec)
    let dE := -4 * I * sig * (sk : ℂ) * E
    let dEc := 4 * I * sigc * (sk : ℂ) * Ec
    let df := dE + dEc + gam * (dE * Ec + E * dEc)
    let dg := a * dE + ac⁻¹ * dEc + (a / ac) * gam * (dE * Ec + E * dEc)
    I * (dg * f0 - df * g0) + (R0 : ℂ) *
      (eik0 * gp * fm + emik0 * gm * fp - 2 * (ck0 : ℂ) * g0 * f0) = 0 := by
  dsimp only
  have h11 := h1_counter_11_zero hck0 hck hDa hDac hsig_sub ha hac; rw [← hgam] at h11
  set ep := ((ck : ℂ) + I * (sk : ℂ)) ^ 2; set em := ((ck : ℂ) - I * (sk : ℂ)) ^ 2
  set eik0 := (ck0 : ℂ) + I * (sk0 : ℂ); set emik0 := (ck0 : ℂ) - I * (sk0 : ℂ)
  set c2k := 1 - 2 * (sk : ℂ) ^ 2; set s2k := 2 * (ck : ℂ) * (sk : ℂ)
  have hep_em : ep * em = 1 := by
    have h1 : ((ck : ℂ) + I * (sk : ℂ)) * ((ck : ℂ) - I * (sk : ℂ)) = 1 := by
      calc _ = (ck : ℂ) ^ 2 - I ^ 2 * (sk : ℂ) ^ 2 := by ring
        _ = 1 := by rw [I_sq]; linear_combination hck
    calc ep * em = (((ck : ℂ) + I * (sk : ℂ)) * ((ck : ℂ) - I * (sk : ℂ))) ^ 2 := by
          dsimp only [ep, em]; ring
      _ = 1 := by rw [h1, one_pow]
  have hep_add : ep + em = 2 * c2k := by
    dsimp only [ep, em, c2k]; rw [add_sq, sub_sq, mul_pow, I_sq]; linear_combination 2 * hck
  have hep_sub : ep - em = 2 * I * s2k := by dsimp only [ep, em, s2k]; ring
  have he0_add : eik0 + emik0 = 2 * (ck0 : ℂ) := by dsimp only [eik0, emik0]; ring
  have he0_sub : eik0 - emik0 = 2 * I * (sk0 : ℂ) := by dsimp only [eik0, emik0]; ring
  have h_e0_p : eik0 * ep + emik0 * em = 2 * ((ck0 : ℂ) * c2k - (sk0 : ℂ) * s2k) := by
    calc eik0 * ep + emik0 * em
        = ((eik0 + emik0) * (ep + em) + (eik0 - emik0) * (ep - em)) / 2 := by ring
      _ = (2 * (ck0 : ℂ) * (2 * c2k) + (2 * I * (sk0 : ℂ)) * (2 * I * s2k)) / 2 := by
          rw [he0_add, he0_sub, hep_add, hep_sub]
      _ = 2 * ((ck0 : ℂ) * c2k - (sk0 : ℂ) * s2k) := by
          rw [show (2 * I * (sk0 : ℂ)) * (2 * I * s2k) = 4 * I ^ 2 * (sk0 : ℂ) * s2k by ring,
            I_sq]; ring
  have h_e0_m : eik0 * em + emik0 * ep = 2 * ((ck0 : ℂ) * c2k + (sk0 : ℂ) * s2k) := by
    linear_combination -h_e0_p + (2 * (ck0 : ℂ)) * hep_add + (2 * c2k) * he0_add
  have hep2_add : ep ^ 2 + em ^ 2 = 2 * (c2k ^ 2 - s2k ^ 2) := by
    have h1 := congrArg (· ^ 2) hep_add; have h2 := congrArg (· ^ 2) hep_sub
    rw [mul_pow, mul_pow, I_sq] at h2; linear_combination (h1 + h2) / 2
  have hep2_sub : ep ^ 2 - em ^ 2 = 4 * I * c2k * s2k := by
    calc ep ^ 2 - em ^ 2 = (ep + em) * (ep - em) := by ring
      _ = 4 * I * c2k * s2k := by rw [hep_add, hep_sub]; ring
  have h_e0_p2 : eik0 * ep ^ 2 + emik0 * em ^ 2 =
      2 * ((ck0 : ℂ) * (c2k ^ 2 - s2k ^ 2) - 2 * (sk0 : ℂ) * c2k * s2k) := by
    calc eik0 * ep ^ 2 + emik0 * em ^ 2
        = ((eik0 + emik0) * (ep ^ 2 + em ^ 2) + (eik0 - emik0) * (ep ^ 2 - em ^ 2)) / 2 := by ring
      _ = (2 * (ck0 : ℂ) * (2 * (c2k ^ 2 - s2k ^ 2)) +
            (2 * I * (sk0 : ℂ)) * (4 * I * c2k * s2k)) / 2 := by
          rw [he0_add, he0_sub, hep2_add, hep2_sub]
      _ = 2 * ((ck0 : ℂ) * (c2k ^ 2 - s2k ^ 2) - 2 * (sk0 : ℂ) * c2k * s2k) := by
          rw [show (2 * I * (sk0 : ℂ)) * (4 * I * c2k * s2k) =
            8 * I ^ 2 * (sk0 : ℂ) * c2k * s2k by ring, I_sq]; ring
  have h_e0_m2 : eik0 * em ^ 2 + emik0 * ep ^ 2 =
      2 * ((ck0 : ℂ) * (c2k ^ 2 - s2k ^ 2) + 2 * (sk0 : ℂ) * c2k * s2k) := by
    linear_combination -h_e0_p2 + (2 * (ck0 : ℂ)) * hep2_add +
      (2 * (c2k ^ 2 - s2k ^ 2)) * he0_add
  have h_e0_sum : eik0 + emik0 - 2 * (ck0 : ℂ) = 0 := sub_eq_zero.mpr he0_add
  have h_c10 : (4 * sig * (sk : ℂ) * (a - 1) +
      (R0 : ℂ) * (a * (eik0 * ep + emik0 * em) + (eik0 * em + emik0 * ep) -
        2 * (ck0 : ℂ) * (a + 1))) = 0 := by
    rw [h_e0_p, h_e0_m]; dsimp only [c2k, s2k]; linear_combination -heq2
  have h_c01 : -4 * sigc * (sk : ℂ) * (1 - ac) +
      (R0 : ℂ) * (ac * (eik0 * ep + emik0 * em) + (eik0 * em + emik0 * ep) -
        2 * (ck0 : ℂ) * (ac + 1)) = 0 := by
    rw [h_e0_p, h_e0_m]; dsimp only [c2k, s2k]; linear_combination -heq2c
  have h_c11 : 4 * (sk : ℂ) * (a * ac * sig + a * ac * sigc + a * gam * sig - a * gam * sigc -
        ac * gam * sig + ac * gam * sigc - sig - sigc) +
      (R0 : ℂ) * (a * ac * (eik0 * ep ^ 2 + emik0 * em ^ 2) + (eik0 * em ^ 2 + emik0 * ep ^ 2) -
        2 * (ck0 : ℂ) * (a * ac + 1) + (a * gam + ac * gam) * (eik0 + emik0 - 2 * (ck0 : ℂ))) =
      0 := by
    rw [h_e0_p2, h_e0_m2, h_e0_sum]; dsimp only [c2k, s2k]
    linear_combination 4 * (sk : ℂ) * h11 -
      8 * (R0 : ℂ) * (ck0 : ℂ) * (sk : ℂ) ^ 2 * (a * ac + 1) * (sub_eq_zero.mpr hck)
  have h_prod : ((a * (4 * sig * (sk : ℂ) * E) * ac - 4 * sigc * (sk : ℂ) * Ec +
        a * gam * (4 * sig * (sk : ℂ) * E * Ec - 4 * sigc * (sk : ℂ) * E * Ec)) *
        (1 + E + Ec + gam * E * Ec) -
      (4 * sig * (sk : ℂ) * E - 4 * sigc * (sk : ℂ) * Ec +
        gam * (4 * sig * (sk : ℂ) * E * Ec - 4 * sigc * (sk : ℂ) * E * Ec)) *
        (ac * (1 + a * E) + Ec + a * gam * E * Ec)) +
      (R0 : ℂ) * (eik0 * (ac * (1 + a * (ep * E)) + em * Ec + a * gam * (ep * E) * (em * Ec)) *
          (1 + em * E + ep * Ec + gam * (em * E) * (ep * Ec)) +
        emik0 * (ac * (1 + a * (em * E)) + ep * Ec + a * gam * (em * E) * (ep * Ec)) *
          (1 + ep * E + em * Ec + gam * (ep * E) * (em * Ec)) -
        2 * (ck0 : ℂ) * (ac * (1 + a * E) + Ec + a * gam * E * Ec) *
          (1 + E + Ec + gam * E * Ec)) = 0 := by
    have hsplit : ((a * (4 * sig * (sk : ℂ) * E) * ac - 4 * sigc * (sk : ℂ) * Ec +
          a * gam * (4 * sig * (sk : ℂ) * E * Ec - 4 * sigc * (sk : ℂ) * E * Ec)) *
          (1 + E + Ec + gam * E * Ec) -
        (4 * sig * (sk : ℂ) * E - 4 * sigc * (sk : ℂ) * Ec +
          gam * (4 * sig * (sk : ℂ) * E * Ec - 4 * sigc * (sk : ℂ) * E * Ec)) *
          (ac * (1 + a * E) + Ec + a * gam * E * Ec)) +
        (R0 : ℂ) * (eik0 * (ac * (1 + a * (ep * E)) + em * Ec + a * gam * (ep * E) * (em * Ec)) *
            (1 + em * E + ep * Ec + gam * (em * E) * (ep * Ec)) +
          emik0 * (ac * (1 + a * (em * E)) + ep * Ec + a * gam * (em * E) * (ep * Ec)) *
            (1 + ep * E + em * Ec + gam * (ep * E) * (em * Ec)) -
          2 * (ck0 : ℂ) * (ac * (1 + a * E) + Ec + a * gam * E * Ec) *
            (1 + E + Ec + gam * E * Ec)) =
        (R0 : ℂ) * (ac + a * gam ^ 2 * E ^ 2 * Ec ^ 2) * (eik0 + emik0 - 2 * (ck0 : ℂ)) +
          (R0 : ℂ) * (a * ac * E ^ 2 + Ec ^ 2) * (eik0 + emik0 - 2 * (ck0 : ℂ)) +
          (ac * E + gam * E * Ec ^ 2) * (4 * sig * (sk : ℂ) * (a - 1) +
            (R0 : ℂ) * (a * (eik0 * ep + emik0 * em) + (eik0 * em + emik0 * ep) -
              2 * (ck0 : ℂ) * (a + 1))) +
          (Ec + a * gam * E ^ 2 * Ec) * (-4 * sigc * (sk : ℂ) * (1 - ac) +
            (R0 : ℂ) * (ac * (eik0 * ep + emik0 * em) + (eik0 * em + emik0 * ep) -
              2 * (ck0 : ℂ) * (ac + 1))) +
          E * Ec * (4 * (sk : ℂ) * (a * ac * sig + a * ac * sigc + a * gam * sig -
              a * gam * sigc - ac * gam * sig + ac * gam * sigc - sig - sigc) +
            (R0 : ℂ) * (a * ac * (eik0 * ep ^ 2 + emik0 * em ^ 2) +
              (eik0 * em ^ 2 + emik0 * ep ^ 2) - 2 * (ck0 : ℂ) * (a * ac + 1) +
              (a * gam + ac * gam) * (eik0 + emik0 - 2 * (ck0 : ℂ)))) := by
      rw [show a * gam * (ep * E) * (em * Ec) = a * gam * (ep * em) * E * Ec by ring,
        show gam * (em * E) * (ep * Ec) = gam * (ep * em) * E * Ec by ring,
        show a * gam * (em * E) * (ep * Ec) = a * gam * (ep * em) * E * Ec by ring,
        show gam * (ep * E) * (em * Ec) = gam * (ep * em) * E * Ec by ring, hep_em, mul_one]
      linear_combination
        (R0 : ℂ) * (a * ac * E ^ 2 + Ec ^ 2) * (eik0 + emik0) * (sub_eq_zero.mpr hep_em)
    rw [hsplit, h_c11, h_e0_sum, h_c10, h_c01]; ring
  apply mul_left_cancel₀ hac_ne; rw [mul_zero, ← h_prod]
  field_simp [hac_ne]; rw [I_sq]; ring

/-- Exact satisfaction of the first component Hirota bilinear equation `idmVectorH1` by
`(idmCounterG1, idmCounterF)` (`paper.tex:1057`). -/
theorem idmVectorH1_idmCounterG1 {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} (ε : ℝ) (n : ℤ) (t : ℝ)
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0) :
    idmVectorH1 ρ₁ ρ₂ k₀ (idmCounterG1 ρ₁ ρ₂ k₀ k sig ε)
      (idmCounterF ρ₁ ρ₂ k₀ k sig ε) n t = 0 := by
  have hgam_eq : idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig)
      (idmCounterB ρ₁ ρ₂ k₀ k sig) = idmCounterGammaS ρ₁ ρ₂ k sig :=
    idmCounterGamma_eq_idmCounterGammaS hR hρ hc0 hsk hsig hP4
  set a := idmCounterA ρ₁ ρ₂ k₀ k sig; set ac := starRingEnd ℂ a
  set R0 := idmR0 ρ₁ ρ₂; set E := counterE k sig ε n t; set Ec := counterEc k sig ε n t
  have ha_ne : a ≠ 0 := idmCounterA_ne_zero ρ₁ ρ₂ k₀ k hsig
  have hac_ne : ac ≠ 0 := star_ne_zero.mpr ha_ne
  have hDa : sig - ((R0 * (Real.sin k₀ * Real.cos k + Real.cos k₀ * Real.sin k) : ℝ) : ℂ) ≠ 0 :=
    sub_ofReal_ne_zero hsig _
  have hDac : starRingEnd ℂ sig -
      ((R0 * (Real.sin k₀ * Real.cos k + Real.cos k₀ * Real.sin k) : ℝ) : ℂ) ≠ 0 :=
    sub_ofReal_ne_zero (by simpa using neg_ne_zero.mpr hsig) _
  have hsig_sub : sig - starRingEnd ℂ sig ≠ 0 := by
    rw [show sig - starRingEnd ℂ sig = 2 * I * (sig.im : ℂ) by apply Complex.ext <;> simp; ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (Complex.ofReal_ne_zero.mpr hsig)
  have ha_eq : a = (sig - ((R0 * (Real.sin k₀ * Real.cos k -
      Real.cos k₀ * Real.sin k) : ℝ) : ℂ)) /
      (sig - ((R0 * (Real.sin k₀ * Real.cos k + Real.cos k₀ * Real.sin k) : ℝ) : ℂ)) := by
    simp only [a, idmCounterA_apply, R0, Real.sin_sub, Real.sin_add]
  have hac_eq : ac = (starRingEnd ℂ sig - ((R0 * (Real.sin k₀ * Real.cos k -
      Real.cos k₀ * Real.sin k) : ℝ) : ℂ)) /
      (starRingEnd ℂ sig - ((R0 * (Real.sin k₀ * Real.cos k +
        Real.cos k₀ * Real.sin k) : ℝ) : ℂ)) := by
    simp only [ac, ha_eq, map_div₀, map_sub, Complex.conj_ofReal]
  have hgamC : (idmCounterGammaS ρ₁ ρ₂ k sig : ℂ) =
      1 - 4 * (Real.sin k : ℂ) ^ 2 * ((R0 : ℂ) ^ 2 * (Real.cos k : ℂ) ^ 2 -
        sig * starRingEnd ℂ sig) / (sig - starRingEnd ℂ sig) ^ 2 := by
    rw [idmCounterGammaS_apply]
    have hnorm : ((‖sig‖ ^ 2 : ℝ) : ℂ) = sig * starRingEnd ℂ sig := by
      rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    have hsub2 : (sig - starRingEnd ℂ sig) ^ 2 = -4 * (sig.im : ℂ) ^ 2 := by
      rw [show sig - starRingEnd ℂ sig = 2 * I * (sig.im : ℂ) by
        apply Complex.ext <;> simp; ring, mul_pow, mul_pow, I_sq]; ring
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_mul, ← hnorm, hsub2]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hsig]; ring
  have heq2 : 4 * (1 + a) * (R0 : ℂ) * (Real.cos k₀ : ℂ) * (Real.sin k : ℂ) ^ 2 +
      (1 - a) * (4 * sig * (Real.sin k : ℂ) -
        4 * (R0 : ℂ) * (Real.sin k : ℂ) * (Real.cos k : ℂ) * (Real.sin k₀ : ℂ)) = 0 := by
    have h := (idmCounterEq2_eq_zero_iff hsk (sub_ofReal_ne_zero hsig _)).mpr (rfl : a = _)
    rw [idmCounterEq2_apply] at h
    have hs2k : (Real.sin (2 * k) : ℂ) = 2 * (Real.sin k : ℂ) * (Real.cos k : ℂ) := by
      exact_mod_cast Real.sin_two_mul k
    rw [hs2k] at h; linear_combination h
  have heq2c : 4 * (1 + ac) * (R0 : ℂ) * (Real.cos k₀ : ℂ) * (Real.sin k : ℂ) ^ 2 +
      (1 - ac) * (4 * starRingEnd ℂ sig * (Real.sin k : ℂ) -
        4 * (R0 : ℂ) * (Real.sin k : ℂ) * (Real.cos k : ℂ) * (Real.sin k₀ : ℂ)) = 0 := by
    simpa only [map_add, map_mul, map_sub, map_one, map_pow, map_ofNat, Complex.conj_ofReal,
      map_zero] using congrArg (starRingEnd ℂ) heq2
  have hck0 : (Real.cos k₀ : ℂ) ^ 2 + (Real.sin k₀ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq k₀
  have hck : (Real.cos k : ℂ) ^ 2 + (Real.sin k : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq k
  have hpoly := h1_counter_poly_zero hac_ne hck0 hck hDa hDac hsig_sub ha_eq hac_eq hgamC
    heq2 heq2c (E := E) (Ec := Ec)
  dsimp only at hpoly
  have he2ik : Complex.exp (I * (2 * k : ℂ)) =
      ((Real.cos k : ℂ) + I * (Real.sin k : ℂ)) ^ 2 := by
    rw [← exp_I_mul_ofReal, show I * (2 * k : ℂ) = I * (k : ℂ) + I * (k : ℂ) by ring,
      Complex.exp_add, ← sq]
  have hem2ik : Complex.exp (-I * (2 * k : ℂ)) =
      ((Real.cos k : ℂ) - I * (Real.sin k : ℂ)) ^ 2 := by
    rw [← exp_neg_I_mul_ofReal, show -I * (2 * k : ℂ) = (-I * (k : ℂ)) + (-I * (k : ℂ)) by ring,
      Complex.exp_add, ← sq]
  rcases counterE_shift k sig ε n t with ⟨hEp, hEm, hEcp, hEcm⟩
  rw [idmVectorH1_apply, deriv_counterG1_poly, deriv_counterF_poly]
  simp_rw [counterF_eq_poly, counterG1_eq_poly]
  rw [hEp, hEm, hEcp, hEcm, he2ik, hem2ik, hgam_eq, exp_I_mul_ofReal k₀,
    exp_neg_I_mul_ofReal k₀, show (1 - ρ₁ ^ 2 - ρ₂ ^ 2 : ℝ) = R0 by simp [R0]]
  exact hpoly

/-- Exact satisfaction of the second component Hirota bilinear equation `idmVectorH1` by
`(idmCounterG2, idmCounterF)` (`paper.tex:1058`). -/
theorem idmVectorH1_idmCounterG2 {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} (ε : ℝ) (n : ℤ) (t : ℝ)
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0) :
    idmVectorH1 ρ₁ ρ₂ (-k₀) (idmCounterG2 ρ₁ ρ₂ k₀ k sig ε)
      (idmCounterF ρ₁ ρ₂ k₀ k sig ε) n t = 0 := by
  have hg : idmCounterG2 ρ₁ ρ₂ k₀ k sig ε = idmCounterG1 ρ₂ ρ₁ (-k₀) k sig ε := by
    ext m s; exact idmCounterG2_eq_idmCounterG1_swap ρ₁ ρ₂ k₀ k sig ε m s
  have hf : idmCounterF ρ₁ ρ₂ k₀ k sig ε = idmCounterF ρ₂ ρ₁ (-k₀) k sig ε := by
    ext m s; exact (idmCounterF_swap ρ₁ ρ₂ k₀ k sig ε m s).symm
  have h1 := idmVectorH1_idmCounterG1 (ρ₁ := ρ₂) (ρ₂ := ρ₁) (k₀ := -k₀) (k := k) ε n t
    (by rwa [idmR0_comm]) (by linarith) (by simpa using hc0) hsk hsig
    (by rwa [idmQuarticPoly_swap])
  rw [← hg, ← hf] at h1
  simpa only [idmVectorH1_apply, show (1 - ρ₁ ^ 2 - ρ₂ ^ 2 : ℝ) = 1 - ρ₂ ^ 2 - ρ₁ ^ 2 by ring]
    using h1

private lemma h3_counter_poly_zero {r1 r2 : ℝ} {a ac b bc gam c2k c4k s2k_sq E Ec : ℂ}
    (ha : a ≠ 0) (hac : ac ≠ 0) (hb : b ≠ 0) (hbc : bc ≠ 0)
    (hs2k : 2 * s2k_sq = 1 - c4k)
    (heq3 : -2 * a * b + (1 + a ^ 2) * b * (r1 : ℂ) ^ 2 + a * (1 + b ^ 2) * (r2 : ℂ) ^ 2 +
      2 * a * b * (1 - (r1 : ℂ) ^ 2 - (r2 : ℂ) ^ 2) * c2k = 0)
    (heq3c : -2 * ac * bc + (1 + ac ^ 2) * bc * (r1 : ℂ) ^ 2 +
      ac * (1 + bc ^ 2) * (r2 : ℂ) ^ 2 +
      2 * ac * bc * (1 - (r1 : ℂ) ^ 2 - (r2 : ℂ) ^ 2) * c2k = 0)
    (hgam : ((r1 : ℂ) ^ 2 * (b * bc) * (1 - 2 * c4k * (a * ac) + (a * ac) ^ 2) +
        (r2 : ℂ) ^ 2 * (a * ac) * (1 - 2 * c4k * (b * bc) + (b * bc) ^ 2) -
        4 * (a * ac * b * bc) * s2k_sq) -
      gam * (-(r1 : ℂ) ^ 2 * (a - ac) ^ 2 * (b * bc) -
        (r2 : ℂ) ^ 2 * (b - bc) ^ 2 * (a * ac)) = 0) :
    let f0 := 1 + E + Ec + gam * E * Ec
    let fm_fp := (1 + gam * E * Ec) ^ 2 + 2 * c2k * (1 + gam * E * Ec) * (E + Ec) +
      E ^ 2 + Ec ^ 2 + 2 * c4k * E * Ec
    let g1 := 1 + a * E + ac⁻¹ * Ec + (a / ac) * gam * E * Ec
    let g1c := 1 + ac * Ec + a⁻¹ * E + (ac / a) * gam * E * Ec
    let g2 := 1 + b * E + bc⁻¹ * Ec + (b / bc) * gam * E * Ec
    let g2c := 1 + bc * Ec + b⁻¹ * E + (bc / b) * gam * E * Ec
    f0 ^ 2 - (r1 : ℂ) ^ 2 * g1 * g1c - (r2 : ℂ) ^ 2 * g2 * g2c -
      (1 - (r1 : ℂ) ^ 2 - (r2 : ℂ) ^ 2) * fm_fp = 0 := by
  dsimp only
  field_simp [ha, hac, hb, hbc]
  linear_combination
    (-(ac * bc * (E + gam * E * Ec ^ 2))) * heq3 -
    (a * b * (Ec + gam * E ^ 2 * Ec)) * heq3c -
    (E * Ec) * hgam -
    (2 * a * ac * b * bc * E * Ec) * (sub_eq_zero.mpr hs2k)

/-- Exact satisfaction of the coupled norm Hirota equation `idmVectorH3` by
`(idmCounterG1, idmCounterG2, idmCounterF)` (`paper.tex:1059`). -/
theorem idmVectorH3_idmCounter {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} (ε : ℝ) (n : ℤ) (t : ℝ)
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0) :
    idmVectorH3 ρ₁ ρ₂ (idmCounterG1 ρ₁ ρ₂ k₀ k sig ε)
      (idmCounterG2 ρ₁ ρ₂ k₀ k sig ε) (idmCounterF ρ₁ ρ₂ k₀ k sig ε) n t = 0 := by
  set a := idmCounterA ρ₁ ρ₂ k₀ k sig; set ac := starRingEnd ℂ a
  set b := idmCounterB ρ₁ ρ₂ k₀ k sig; set bc := starRingEnd ℂ b
  set γ := idmCounterGamma ρ₁ ρ₂ k a b; set E := counterE k sig ε n t
  set Ec := counterEc k sig ε n t
  have ha : a ≠ 0 := idmCounterA_ne_zero ρ₁ ρ₂ k₀ k hsig
  have hac : ac ≠ 0 := star_ne_zero.mpr ha
  have hb : b ≠ 0 := idmCounterB_ne_zero ρ₁ ρ₂ k₀ k hsig
  have hbc : bc ≠ 0 := star_ne_zero.mpr hb
  have heq3 : idmCounterEq3 ρ₁ ρ₂ k a b = 0 :=
    (idmCounterEq3_eq_zero_iff hR hsk (sub_ofReal_ne_zero hsig _)
      (add_ofReal_ne_zero hsig _)).mpr hP4
  have heq3' : -2 * a * b + (1 + a ^ 2) * b * (ρ₁ : ℂ) ^ 2 + a * (1 + b ^ 2) * (ρ₂ : ℂ) ^ 2 +
      2 * a * b * (1 - (ρ₁ : ℂ) ^ 2 - (ρ₂ : ℂ) ^ 2) * (Real.cos (2 * k) : ℂ) = 0 := by
    rw [idmCounterEq3_apply, idmR0_apply] at heq3
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] using heq3
  have heq3c : -2 * ac * bc + (1 + ac ^ 2) * bc * (ρ₁ : ℂ) ^ 2 +
      ac * (1 + bc ^ 2) * (ρ₂ : ℂ) ^ 2 +
      2 * ac * bc * (1 - (ρ₁ : ℂ) ^ 2 - (ρ₂ : ℂ) ^ 2) * (Real.cos (2 * k) : ℂ) = 0 := by
    simpa only [map_add, map_mul, map_sub, map_neg, map_one, map_pow, map_ofNat,
      Complex.conj_ofReal, map_zero] using congrArg (starRingEnd ℂ) heq3'
  have hden := (idmCounterGammaDen_pos hR hρ hc0 hsk hsig).ne'
  have hgam_eq : idmCounterGammaNum ρ₁ ρ₂ k a b - γ * idmCounterGammaDen ρ₁ ρ₂ a b = 0 := by
    rw [show γ = idmCounterGamma ρ₁ ρ₂ k a b from rfl, idmCounterGamma_apply,
      div_mul_cancel₀ _ hden, sub_self]
  have hna : (‖a‖ : ℂ) ^ 2 = a * ac := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
  have hnb : (‖b‖ : ℂ) ^ 2 = b * bc := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
  have hnab : (‖a * b‖ : ℂ) ^ 2 = a * ac * b * bc := by
    rw [norm_mul, Complex.ofReal_mul, mul_pow, hna, hnb]; ring
  have haim : (a - ac) ^ 2 = -4 * (a.im : ℂ) ^ 2 := by
    apply Complex.ext <;> simp [ac, sq, mul_im, mul_re]; ring
  have hbim : (b - bc) ^ 2 = -4 * (b.im : ℂ) ^ 2 := by
    apply Complex.ext <;> simp [bc, sq, mul_im, mul_re]; ring
  have hgamC : ((ρ₁ : ℂ) ^ 2 * (b * bc) * (1 - 2 * (Real.cos (4 * k) : ℂ) * (a * ac) +
        (a * ac) ^ 2) +
      (ρ₂ : ℂ) ^ 2 * (a * ac) * (1 - 2 * (Real.cos (4 * k) : ℂ) * (b * bc) +
        (b * bc) ^ 2) - 4 * (a * ac * b * bc) * ((Real.sin (2 * k) : ℂ) ^ 2)) -
      (γ : ℂ) * (-(ρ₁ : ℂ) ^ 2 * (a - ac) ^ 2 * (b * bc) -
        (ρ₂ : ℂ) ^ 2 * (b - bc) ^ 2 * (a * ac)) = 0 := by
    have h0 := congrArg Complex.ofReal hgam_eq
    rw [idmCounterGammaNum_apply, idmCounterGammaDen_apply] at h0
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero] at h0
    rw [show (‖a‖ : ℂ) ^ 4 = ((‖a‖ : ℂ) ^ 2) ^ 2 by ring,
      show (‖b‖ : ℂ) ^ 4 = ((‖b‖ : ℂ) ^ 2) ^ 2 by ring, hna, hnb, hnab] at h0
    rw [haim, hbim]; linear_combination h0
  have hs2k : 2 * (Real.sin (2 * k) : ℂ) ^ 2 = 1 - (Real.cos (4 * k) : ℂ) := by
    exact_mod_cast (by
      have := Real.cos_two_mul' (2 * k); rw [show 2 * (2 * k) = 4 * k by ring] at this
      linarith [Real.sin_sq_add_cos_sq (2 * k)] : 2 * Real.sin (2 * k) ^ 2 = 1 - Real.cos (4 * k))
  have hpoly := h3_counter_poly_zero ha hac hb hbc hs2k heq3' heq3c hgamC (E := E) (Ec := Ec)
  dsimp only at hpoly
  set ep := Complex.exp (I * (2 * k : ℂ)); set em := Complex.exp (-I * (2 * k : ℂ))
  have hep_em : ep * em = 1 := by
    dsimp only [ep, em]
    rw [← Complex.exp_add, show I * (2 * k : ℂ) + -I * (2 * k : ℂ) = 0 by ring, Complex.exp_zero]
  have hep_add : ep + em = 2 * (Real.cos (2 * k) : ℂ) := by
    dsimp only [ep, em]
    rw [show I * (2 * k : ℂ) = I * ((2 * k : ℝ) : ℂ) by push_cast; ring,
      show -I * (2 * k : ℂ) = -I * ((2 * k : ℝ) : ℂ) by push_cast; ring,
      exp_I_mul_ofReal, exp_neg_I_mul_ofReal]; ring
  have hep_sq : ep ^ 2 + em ^ 2 = 2 * (Real.cos (4 * k) : ℂ) := by
    have hp : ep ^ 2 = Complex.exp (I * ((4 * k : ℝ) : ℂ)) := by
      dsimp only [ep]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have hm : em ^ 2 = Complex.exp (-I * ((4 * k : ℝ) : ℂ)) := by
      dsimp only [em]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hp, hm, exp_I_mul_ofReal, exp_neg_I_mul_ofReal]; ring
  have hfm_fp : (1 + em * E + ep * Ec + (γ : ℂ) * (em * E) * (ep * Ec)) *
      (1 + ep * E + em * Ec + (γ : ℂ) * (ep * E) * (em * Ec)) =
      (1 + (γ : ℂ) * E * Ec) ^ 2 +
        2 * (Real.cos (2 * k) : ℂ) * (1 + (γ : ℂ) * E * Ec) * (E + Ec) +
        E ^ 2 + Ec ^ 2 + 2 * (Real.cos (4 * k) : ℂ) * E * Ec := by
    calc _ = (1 + (γ : ℂ) * (ep * em) * E * Ec) ^ 2 +
            (ep + em) * (1 + (γ : ℂ) * (ep * em) * E * Ec) * (E + Ec) +
            (ep * em) * (E ^ 2 + Ec ^ 2) + (ep ^ 2 + em ^ 2) * E * Ec := by ring
      _ = _ := by rw [hep_em, hep_add, hep_sq]; ring
  have hg1_conj : starRingEnd ℂ (idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t) =
      1 + ac * Ec + a⁻¹ * E + (ac / a) * (γ : ℂ) * E * Ec := by
    rw [counterG1_eq_poly]
    simp only [map_add, map_one, map_mul, map_inv₀, map_div₀, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply, ← counterEc_eq_conj,
      show starRingEnd ℂ (counterEc k sig ε n t) = counterE k sig ε n t by
        rw [counterEc_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]]
    dsimp only [a, ac, γ, E, Ec]; ring
  have hg2_conj : starRingEnd ℂ (idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t) =
      1 + bc * Ec + b⁻¹ * E + (bc / b) * (γ : ℂ) * E * Ec := by
    rw [counterG2_eq_poly]
    simp only [map_add, map_one, map_mul, map_inv₀, map_div₀, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply, ← counterEc_eq_conj,
      show starRingEnd ℂ (counterEc k sig ε n t) = counterE k sig ε n t by
        rw [counterEc_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]]
    dsimp only [b, bc, γ, E, Ec]; ring
  have hg1_norm : (‖idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t‖ : ℂ) ^ 2 =
      (1 + a * E + ac⁻¹ * Ec + (a / ac) * (γ : ℂ) * E * Ec) *
        (1 + ac * Ec + a⁻¹ * E + (ac / a) * (γ : ℂ) * E * Ec) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      hg1_conj, counterG1_eq_poly]
  have hg2_norm : (‖idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t‖ : ℂ) ^ 2 =
      (1 + b * E + bc⁻¹ * Ec + (b / bc) * (γ : ℂ) * E * Ec) *
        (1 + bc * Ec + b⁻¹ * E + (bc / b) * (γ : ℂ) * E * Ec) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      hg2_conj, counterG2_eq_poly]
  rcases counterE_shift k sig ε n t with ⟨hEp, hEm, hEcp, hEcm⟩
  apply Complex.ofReal_inj.mp; rw [idmVectorH3_apply]; push_cast
  rw [hg1_norm, hg2_norm, counterF_eq_poly, counterF_eq_poly, counterF_eq_poly,
    hEp, hEm, hEcp, hEcm, mul_assoc (1 - (ρ₁ : ℂ) ^ 2 - (ρ₂ : ℂ) ^ 2)]
  change (1 + E + Ec + (γ : ℂ) * E * Ec) ^ 2 - _ - _ -
      (1 - (ρ₁ : ℂ) ^ 2 - (ρ₂ : ℂ) ^ 2) *
        ((1 + em * E + ep * Ec + (γ : ℂ) * (em * E) * (ep * Ec)) *
          (1 + ep * E + em * Ec + (γ : ℂ) * (ep * E) * (em * Ec))) = 0
  rw [hfm_fp, ← mul_assoc ((ρ₁ : ℂ) ^ 2), ← mul_assoc ((ρ₂ : ℂ) ^ 2)]
  dsimp only [a, ac, b, bc, γ, E, Ec] at hpoly ⊢
  exact hpoly

/-! ### Section 3: Global all-time regularity and `IsDefocusingIDM` -/

/-- Global strict positivity `0 < idmCounterF` on `ℤ × ℝ` for all `ε : ℝ` (`paper.tex:1121`). -/
theorem idmCounterF_pos {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hR : 0 < idmR0 ρ₁ ρ₂) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0)
    (ε : ℝ) (n : ℤ) (t : ℝ) :
    0 < idmCounterF ρ₁ ρ₂ k₀ k sig ε n t := by
  set a := idmCounterA ρ₁ ρ₂ k₀ k sig
  set b := idmCounterB ρ₁ ρ₂ k₀ k sig
  set γ := idmCounterGamma ρ₁ ρ₂ k a b
  have ha : a ≠ 0 := idmCounterA_ne_zero ρ₁ ρ₂ k₀ k hsig
  have hb : b ≠ 0 := idmCounterB_ne_zero ρ₁ ρ₂ k₀ k hsig
  have hden : 0 < idmCounterGammaDen ρ₁ ρ₂ a b := idmCounterGammaDen_pos hR.ne' hρ hc0 hsk hsig
  have heq3 : idmCounterEq3 ρ₁ ρ₂ k a b = 0 :=
    (idmCounterEq3_eq_zero_iff hR.ne' hsk (sub_ofReal_ne_zero hsig _)
      (add_ofReal_ne_zero hsig _)).mpr hP4
  have hγ : 1 < γ := one_lt_idmCounterGamma hR hρ hsk ha hb hden heq3
  set X := ε * Real.exp (idmCounterSigmaR k sig * t)
  set θ := 2 * k * (n : ℝ) + idmCounterSigmaI k sig * t
  have hF : idmCounterF ρ₁ ρ₂ k₀ k sig ε n t =
      (1 + X * Real.cos θ) ^ 2 + X ^ 2 * (γ - Real.cos θ ^ 2) := by
    rw [idmCounterF_apply, show 2 * idmCounterSigmaR k sig * t =
        idmCounterSigmaR k sig * t + idmCounterSigmaR k sig * t by ring, Real.exp_add]
    dsimp only [X, θ, γ, a, b]; ring
  rw [hF]
  have hγ_cos : 0 < γ - Real.cos θ ^ 2 := by linarith [Real.cos_sq_le_one θ]
  by_cases hX : X = 0
  · simp [hX]
  · have h1 : 0 ≤ (1 + X * Real.cos θ) ^ 2 := sq_nonneg _
    have h2 : 0 < X ^ 2 * (γ - Real.cos θ ^ 2) := mul_pos (sq_pos_of_ne_zero hX) hγ_cos
    linarith

/-- Global all-time satisfaction of `IsDefocusingIDM` on `ℤ × ℝ` for every `ε : ℝ`
(`paper.tex:1119-1124`). -/
theorem isDefocusingIDM_idmCounterSol {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hR : 0 < idmR0 ρ₁ ρ₂) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0)
    (ε : ℝ) :
    IsDefocusingIDM (idmCounterSol1 ρ₁ ρ₂ k₀ k sig ε) (idmCounterSol2 ρ₁ ρ₂ k₀ k sig ε) :=
  isDefocusingIDM_vectorAnsatz
    (fun n t ↦ (hasDerivAt_idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t).differentiableAt)
    (fun n t ↦ (hasDerivAt_idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t).differentiableAt)
    (fun n t ↦ (hasDerivAt_idmCounterF ρ₁ ρ₂ k₀ k sig ε n t).differentiableAt)
    (fun n t ↦ (idmCounterF_pos hR hρ hc0 hsk hsig hP4 ε n t).ne')
    (fun n t ↦ idmVectorH1_idmCounterG1 ε n t hR.ne' hρ hc0 hsk hsig hP4)
    (fun n t ↦ idmVectorH1_idmCounterG2 ε n t hR.ne' hρ hc0 hsk hsig hP4)
    (fun n t ↦ idmVectorH3_idmCounter ε n t hR.ne' hρ hc0 hsk hsig hP4)

/-! ### Section 4: Spatial periodicity and homoclinic temporal asymptotics -/

/-- Exact spatial periodicity of `idmCounterF` when `k p = π m` (`paper.tex:1121`). -/
theorem idmCounterF_periodic_int {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} {p m : ℤ}
    (hkp : k * (p : ℝ) = Real.pi * (m : ℝ)) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmCounterF ρ₁ ρ₂ k₀ k sig ε (n + p) t = idmCounterF ρ₁ ρ₂ k₀ k sig ε n t := by
  have harg : 2 * k * ((n + p : ℤ) : ℝ) + idmCounterSigmaI k sig * t =
      (2 * k * (n : ℝ) + idmCounterSigmaI k sig * t) + (m : ℝ) * (2 * Real.pi) := by
    push_cast; linear_combination 2 * hkp
  rw [idmCounterF_apply, idmCounterF_apply, harg, Real.cos_periodic.int_mul]

/-- Exact spatial periodicity of `idmCounterG1` when `k p = π m` (`paper.tex:1121`). -/
theorem idmCounterG1_periodic_int {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} {p m : ℤ}
    (hkp : k * (p : ℝ) = Real.pi * (m : ℝ)) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmCounterG1 ρ₁ ρ₂ k₀ k sig ε (n + p) t = idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t := by
  have hkpC : (k : ℂ) * (p : ℂ) = (Real.pi : ℂ) * (m : ℂ) := by exact_mod_cast hkp
  have harg : ((2 * k * ((n + p : ℤ) : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ) =
      ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi) := by
    push_cast; linear_combination 2 * hkpC
  have hexp_p : Complex.exp (I * ((2 * k * ((n + p : ℤ) : ℝ) +
      idmCounterSigmaI k sig * t : ℝ) : ℂ)) =
      Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) := by
    rw [harg, mul_add, Complex.exp_add, show I * ((m : ℂ) * (2 * Real.pi)) =
        (m : ℤ) * (2 * Real.pi * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp_m : Complex.exp (-I * ((2 * k * ((n + p : ℤ) : ℝ) +
      idmCounterSigmaI k sig * t : ℝ) : ℂ)) =
      Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) := by
    rw [harg, mul_add, Complex.exp_add, show -I * ((m : ℂ) * (2 * Real.pi)) =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [idmCounterG1_apply, idmCounterG1_apply, hexp_p, hexp_m]

/-- Exact spatial periodicity of `idmCounterG2` when `k p = π m` (`paper.tex:1122`). -/
theorem idmCounterG2_periodic_int {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} {p m : ℤ}
    (hkp : k * (p : ℝ) = Real.pi * (m : ℝ)) (ε : ℝ) (n : ℤ) (t : ℝ) :
    idmCounterG2 ρ₁ ρ₂ k₀ k sig ε (n + p) t = idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t := by
  rw [idmCounterG2_eq_idmCounterG1_swap, idmCounterG2_eq_idmCounterG1_swap]
  exact idmCounterG1_periodic_int hkp ε n t

/-- Spatial periodicity of the modulus `‖idmCounterSol1‖` when `k p = π m`. -/
theorem norm_idmCounterSol1_periodic_int {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} {p m : ℤ}
    (hkp : k * (p : ℝ) = Real.pi * (m : ℝ)) (ε : ℝ) (n : ℤ) (t : ℝ) :
    ‖idmCounterSol1 ρ₁ ρ₂ k₀ k sig ε (n + p) t‖ = ‖idmCounterSol1 ρ₁ ρ₂ k₀ k sig ε n t‖ := by
  rw [norm_idmCounterSol1, norm_idmCounterSol1, idmCounterG1_periodic_int hkp,
    idmCounterF_periodic_int hkp]

/-- Spatial periodicity of the modulus `‖idmCounterSol2‖` when `k p = π m`. -/
theorem norm_idmCounterSol2_periodic_int {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} {p m : ℤ}
    (hkp : k * (p : ℝ) = Real.pi * (m : ℝ)) (ε : ℝ) (n : ℤ) (t : ℝ) :
    ‖idmCounterSol2 ρ₁ ρ₂ k₀ k sig ε (n + p) t‖ = ‖idmCounterSol2 ρ₁ ρ₂ k₀ k sig ε n t‖ := by
  rw [norm_idmCounterSol2, norm_idmCounterSol2, idmCounterG2_periodic_int hkp,
    idmCounterF_periodic_int hkp]

private lemma tendsto_exp_mul_atBot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ Real.exp (r * t)) atBot (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hr)

private lemma tendsto_exp_neg_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))

private lemma tendsto_ofReal_apply {f : ℝ → ℝ} {l : Filter ℝ} {x : ℝ}
    (hf : Tendsto f l (nhds x)) : Tendsto (fun t ↦ (f t : ℂ)) l (nhds (x : ℂ)) :=
  (Complex.continuous_ofReal.tendsto x).comp hf

private lemma tendsto_mul_bounded_real {u b : ℝ → ℝ} {C : ℝ} {l : Filter ℝ}
    (hu : Tendsto u l (nhds 0)) (hb : ∀ t, |b t| ≤ C) :
    Tendsto (fun t ↦ u t * b t) l (nhds 0) := by
  have hC : 0 ≤ C := (abs_nonneg (b 0)).trans (hb 0)
  refine squeeze_zero_norm (fun t ↦ ?_) (by simpa using (hu.norm.mul_const C))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb t) (abs_nonneg (u t))

private lemma tendsto_mul_bounded_complex {u : ℝ → ℝ} {b : ℝ → ℂ} {C : ℝ} {l : Filter ℝ}
    (hu : Tendsto u l (nhds 0)) (hb : ∀ t, ‖b t‖ ≤ C) :
    Tendsto (fun t ↦ (u t : ℂ) * b t) l (nhds (0 : ℂ)) := by
  have hC : 0 ≤ C := (norm_nonneg (b 0)).trans (hb 0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ ?_) (by simpa using (hu.norm.mul_const C)))
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hb t) (norm_nonneg (u t))

private lemma counterOsc_norm_le (a : ℂ) (k : ℝ) (sig : ℂ) (n : ℤ) (t : ℝ) :
    ‖a * Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) +
      (starRingEnd ℂ a)⁻¹ *
        Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ))‖ ≤
      ‖a‖ + ‖(starRingEnd ℂ a)⁻¹‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  · rw [norm_mul, show -I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ) =
      I * ((-(2 * k * (n : ℝ) + idmCounterSigmaI k sig * t) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Negative-time homoclinic limit `idmCounterG1 / idmCounterF → 1` as `t → -∞`
(`paper.tex:1121, 1133`). -/
theorem tendsto_idmCounterG1_div_F_atBot {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hσ : 0 < idmCounterSigmaR k sig) (ε : ℝ) (n : ℤ) :
    Tendsto (fun t ↦ idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t /
      (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ)) atBot (nhds 1) := by
  set a := idmCounterA ρ₁ ρ₂ k₀ k sig
  set γ := idmCounterGamma ρ₁ ρ₂ k a (idmCounterB ρ₁ ρ₂ k₀ k sig)
  have he1 := tendsto_exp_mul_atBot hσ
  have he2 := tendsto_exp_mul_atBot (by linarith : 0 < 2 * idmCounterSigmaR k sig)
  have hf_t1 : Tendsto (fun t ↦ 2 * ε * (Real.exp (idmCounterSigmaR k sig * t) *
      Real.cos (2 * k * (n : ℝ) + idmCounterSigmaI k sig * t))) atBot (nhds 0) := by
    simpa only [mul_zero] using (tendsto_mul_bounded_real he1
      (fun t ↦ Real.abs_cos_le_one (2 * k * (n : ℝ) + idmCounterSigmaI k sig * t))).const_mul
      (2 * ε)
  have hf_t2 : Tendsto (fun t ↦ ε ^ 2 * γ * Real.exp (2 * idmCounterSigmaR k sig * t))
      atBot (nhds 0) := by
    simpa only [mul_zero] using he2.const_mul (ε ^ 2 * γ)
  have hf : Tendsto (fun t ↦ (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ)) atBot (nhds 1) := by
    have hr : Tendsto (idmCounterF ρ₁ ρ₂ k₀ k sig ε n) atBot (nhds 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hf_t1).add hf_t2
      rw [add_zero, add_zero] at h
      refine h.congr fun t ↦ ?_
      rw [idmCounterF_apply]; ring
    simpa only [Complex.ofReal_one] using tendsto_ofReal_apply hr
  have hg_t1 : Tendsto (fun t ↦ (ε : ℂ) * ((Real.exp (idmCounterSigmaR k sig * t) : ℂ) *
      (a * Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) +
        (starRingEnd ℂ a)⁻¹ *
          Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)))))
      atBot (nhds 0) := by
    simpa only [mul_zero] using (tendsto_mul_bounded_complex he1
      (counterOsc_norm_le a k sig n)).const_mul (ε : ℂ)
  have hg_t2 : Tendsto (fun t ↦ (ε : ℂ) ^ 2 * (a / starRingEnd ℂ a) * (γ : ℂ) *
      (Real.exp (2 * idmCounterSigmaR k sig * t) : ℂ)) atBot (nhds 0) := by
    have h := (tendsto_ofReal_apply he2).const_mul ((ε : ℂ) ^ 2 * (a / starRingEnd ℂ a) * (γ : ℂ))
    simpa only [Complex.ofReal_zero, mul_zero, mul_assoc] using h
  have hg : Tendsto (idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n) atBot (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℂ))).add hg_t1).add hg_t2
    rw [add_zero, add_zero] at h
    refine h.congr fun t ↦ ?_
    rw [idmCounterG1_apply]; ring
  have hres := hg.div hf one_ne_zero
  rw [div_one] at hres
  exact Filter.Tendsto.congr (fun t ↦ Pi.div_apply _ _ t) hres

/-- Negative-time homoclinic limit `idmCounterG2 / idmCounterF → 1` as `t → -∞`
(`paper.tex:1122, 1133`). -/
theorem tendsto_idmCounterG2_div_F_atBot {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hσ : 0 < idmCounterSigmaR k sig) (ε : ℝ) (n : ℤ) :
    Tendsto (fun t ↦ idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t /
      (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ)) atBot (nhds 1) := by
  have heq : (fun t ↦ idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t /
      (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ)) =
      fun t ↦ idmCounterG1 ρ₂ ρ₁ (-k₀) k sig ε n t /
        (idmCounterF ρ₂ ρ₁ (-k₀) k sig ε n t : ℂ) := by
    ext t; rw [idmCounterG2_eq_idmCounterG1_swap, idmCounterF_swap]
  rw [heq]
  exact tendsto_idmCounterG1_div_F_atBot hσ ε n

/-- Negative-time homoclinic amplitude limit `‖idmCounterSol1‖ → |ρ₁|` as `t → -∞`. -/
theorem tendsto_norm_idmCounterSol1_atBot {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hσ : 0 < idmCounterSigmaR k sig) (ε : ℝ) (n : ℤ) :
    Tendsto (fun t ↦ ‖idmCounterSol1 ρ₁ ρ₂ k₀ k sig ε n t‖) atBot (nhds |ρ₁|) := by
  simp_rw [norm_idmCounterSol1]
  have h := (tendsto_norm.comp (tendsto_idmCounterG1_div_F_atBot (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    (k₀ := k₀) hσ ε n)).const_mul |ρ₁|
  simpa using h

/-- Negative-time homoclinic amplitude limit `‖idmCounterSol2‖ → |ρ₂|` as `t → -∞`. -/
theorem tendsto_norm_idmCounterSol2_atBot {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hσ : 0 < idmCounterSigmaR k sig) (ε : ℝ) (n : ℤ) :
    Tendsto (fun t ↦ ‖idmCounterSol2 ρ₁ ρ₂ k₀ k sig ε n t‖) atBot (nhds |ρ₂|) := by
  simp_rw [norm_idmCounterSol2]
  have h := (tendsto_norm.comp (tendsto_idmCounterG2_div_F_atBot (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    (k₀ := k₀) hσ ε n)).const_mul |ρ₂|
  simpa using h

/-- Positive-time homoclinic limit `idmCounterG1 / idmCounterF → a / a*` as `t → +∞`
(`paper.tex:1121, 1133`). -/
theorem tendsto_idmCounterG1_div_F_atTop {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} {ε : ℝ}
    (hσ : 0 < idmCounterSigmaR k sig) (hε : ε ≠ 0)
    (hγ : idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) ≠ 0)
    (n : ℤ) :
    Tendsto (fun t ↦ idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t /
        (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ)) atTop
      (nhds (idmCounterA ρ₁ ρ₂ k₀ k sig / starRingEnd ℂ (idmCounterA ρ₁ ρ₂ k₀ k sig))) := by
  set a := idmCounterA ρ₁ ρ₂ k₀ k sig
  set γ := idmCounterGamma ρ₁ ρ₂ k a (idmCounterB ρ₁ ρ₂ k₀ k sig)
  set D : ℝ → ℝ := fun t ↦ ε ^ 2 * γ * Real.exp (2 * idmCounterSigmaR k sig * t)
  have hD_ne : ∀ t, (D t : ℂ) ≠ 0 := fun t ↦
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) hγ)
      (Real.exp_ne_zero _))
  have hexp_inv : ∀ t : ℝ, Real.exp (-idmCounterSigmaR k sig * t) =
      (Real.exp (idmCounterSigmaR k sig * t))⁻¹ := fun t ↦ by rw [← Real.exp_neg]; congr 1; ring
  have hexp2_inv : ∀ t : ℝ, Real.exp (-(2 * idmCounterSigmaR k sig) * t) =
      (Real.exp (2 * idmCounterSigmaR k sig * t))⁻¹ := fun t ↦ by
    rw [← Real.exp_neg]; congr 1; ring
  have hexp_sq : ∀ t : ℝ, Real.exp (2 * idmCounterSigmaR k sig * t) =
      Real.exp (idmCounterSigmaR k sig * t) ^ 2 := fun t ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have he1 := tendsto_exp_neg_mul_atTop hσ
  have he2 := tendsto_exp_neg_mul_atTop (by linarith : 0 < 2 * idmCounterSigmaR k sig)
  have hf_lim : Tendsto (fun t ↦ (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ) / (D t : ℂ))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun t ↦ (2 / (ε * γ)) * (Real.exp (-idmCounterSigmaR k sig * t) *
        Real.cos (2 * k * (n : ℝ) + idmCounterSigmaI k sig * t))) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_mul_bounded_real he1
        (fun t ↦ Real.abs_cos_le_one (2 * k * (n : ℝ) + idmCounterSigmaI k sig * t))).const_mul
        (2 / (ε * γ))
    have h2 : Tendsto (fun t ↦ (1 / (ε ^ 2 * γ)) *
        Real.exp (-(2 * idmCounterSigmaR k sig) * t)) atTop (nhds 0) := by
      simpa only [mul_zero] using he2.const_mul (1 / (ε ^ 2 * γ))
    have hr : Tendsto (fun t ↦ idmCounterF ρ₁ ρ₂ k₀ k sig ε n t / D t) atTop (nhds 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add h1).add h2
      rw [add_zero, add_zero] at h
      refine h.congr fun t ↦ ?_
      have hpos := (Real.exp_pos (idmCounterSigmaR k sig * t)).ne'
      rw [idmCounterF_apply, hexp_inv, hexp2_inv]
      dsimp only [D]; rw [hexp_sq]; field_simp [hε, hγ, hpos]; ring
    have hc := tendsto_ofReal_apply hr
    rw [Complex.ofReal_one] at hc
    exact hc.congr fun t ↦ Complex.ofReal_div _ _
  have hg_lim : Tendsto (fun t ↦ idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t / (D t : ℂ))
      atTop (nhds (a / starRingEnd ℂ a)) := by
    have h1 : Tendsto (fun t ↦ (((ε * γ : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Real.exp (-idmCounterSigmaR k sig * t) : ℂ) *
          (a * Complex.exp (I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)) +
            (starRingEnd ℂ a)⁻¹ *
              Complex.exp (-I * ((2 * k * (n : ℝ) + idmCounterSigmaI k sig * t : ℝ) : ℂ)))))
        atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_mul_bounded_complex he1
        (counterOsc_norm_le a k sig n)).const_mul (((ε * γ : ℝ)⁻¹ : ℝ) : ℂ)
    have h2 : Tendsto (fun t ↦ (((ε ^ 2 * γ : ℝ)⁻¹ : ℝ) : ℂ) *
        (Real.exp (-(2 * idmCounterSigmaR k sig) * t) : ℂ)) atTop (nhds 0) := by
      simpa only [Complex.ofReal_zero, mul_zero] using
        (tendsto_ofReal_apply he2).const_mul (((ε ^ 2 * γ : ℝ)⁻¹ : ℝ) : ℂ)
    have h := ((tendsto_const_nhds (x := a / starRingEnd ℂ a)).add h1).add h2
    rw [add_zero, add_zero] at h
    refine h.congr fun t ↦ ?_
    have hpos : (Real.exp (idmCounterSigmaR k sig * t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have heC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    have hgC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
    rw [idmCounterG1_apply, hexp_inv, hexp2_inv]
    dsimp only [D]; rw [hexp_sq]; push_cast; field_simp [heC, hgC, hpos]; ring
  have hdiv : (fun t ↦ idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t /
      (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ)) =
      fun t ↦ (idmCounterG1 ρ₁ ρ₂ k₀ k sig ε n t / (D t : ℂ)) /
        ((idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ) / (D t : ℂ)) := by
    ext t; rw [div_div_div_cancel_right₀ (hD_ne t)]
  rw [hdiv]
  have hres := hg_lim.div hf_lim one_ne_zero
  rw [div_one] at hres
  exact Filter.Tendsto.congr (fun t ↦ Pi.div_apply _ _ t) hres

/-- Positive-time homoclinic limit `idmCounterG2 / idmCounterF → b / b*` as `t → +∞`
(`paper.tex:1122, 1133`). -/
theorem tendsto_idmCounterG2_div_F_atTop {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} {ε : ℝ}
    (hσ : 0 < idmCounterSigmaR k sig) (hε : ε ≠ 0)
    (hγ : idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) ≠ 0)
    (n : ℤ) :
    Tendsto (fun t ↦ idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t /
        (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ)) atTop
      (nhds (idmCounterB ρ₁ ρ₂ k₀ k sig / starRingEnd ℂ (idmCounterB ρ₁ ρ₂ k₀ k sig))) := by
  have heq : (fun t ↦ idmCounterG2 ρ₁ ρ₂ k₀ k sig ε n t /
      (idmCounterF ρ₁ ρ₂ k₀ k sig ε n t : ℂ)) =
      fun t ↦ idmCounterG1 ρ₂ ρ₁ (-k₀) k sig ε n t /
        (idmCounterF ρ₂ ρ₁ (-k₀) k sig ε n t : ℂ) := by
    ext t; rw [idmCounterG2_eq_idmCounterG1_swap, idmCounterF_swap]
  have hb : idmCounterB ρ₁ ρ₂ k₀ k sig = idmCounterA ρ₂ ρ₁ (-k₀) k sig := by
    rw [idmCounterB_eq_idmCounterA_neg]; simp only [idmCounterA_apply, idmR0_comm]
  rw [heq, hb]
  exact tendsto_idmCounterG1_div_F_atTop hσ hε (by rwa [idmCounterGamma_swap]) n

/-- Positive-time homoclinic amplitude limit `‖idmCounterSol1‖ → |ρ₁|` as `t → +∞`. -/
theorem tendsto_norm_idmCounterSol1_atTop {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} {ε : ℝ}
    (hσ : 0 < idmCounterSigmaR k sig) (hε : ε ≠ 0)
    (hγ : idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) ≠ 0)
    (ha : idmCounterA ρ₁ ρ₂ k₀ k sig ≠ 0) (n : ℤ) :
    Tendsto (fun t ↦ ‖idmCounterSol1 ρ₁ ρ₂ k₀ k sig ε n t‖) atTop (nhds |ρ₁|) := by
  simp_rw [norm_idmCounterSol1]
  have h := (tendsto_norm.comp (tendsto_idmCounterG1_div_F_atTop hσ hε hγ n)).const_mul |ρ₁|
  have hnorm : ‖idmCounterA ρ₁ ρ₂ k₀ k sig / starRingEnd ℂ (idmCounterA ρ₁ ρ₂ k₀ k sig)‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr ha)]
  rwa [hnorm, mul_one] at h

/-- Positive-time homoclinic amplitude limit `‖idmCounterSol2‖ → |ρ₂|` as `t → +∞`. -/
theorem tendsto_norm_idmCounterSol2_atTop {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ} {ε : ℝ}
    (hσ : 0 < idmCounterSigmaR k sig) (hε : ε ≠ 0)
    (hγ : idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) ≠ 0)
    (hb : idmCounterB ρ₁ ρ₂ k₀ k sig ≠ 0) (n : ℤ) :
    Tendsto (fun t ↦ ‖idmCounterSol2 ρ₁ ρ₂ k₀ k sig ε n t‖) atTop (nhds |ρ₂|) := by
  simp_rw [norm_idmCounterSol2]
  have h := (tendsto_norm.comp (tendsto_idmCounterG2_div_F_atTop hσ hε hγ n)).const_mul |ρ₂|
  have hnorm : ‖idmCounterB ρ₁ ρ₂ k₀ k sig / starRingEnd ℂ (idmCounterB ρ₁ ρ₂ k₀ k sig)‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hb)]
  rwa [hnorm, mul_one] at h

/-! ### Section 5: Concrete existence and regularity witness for Figures 7–8 -/

private lemma cos_three_tenths_bounds :
    (954 / 1000 : ℝ) ≤ Real.cos (3 / 10) ∧ Real.cos (3 / 10) ≤ 956 / 1000 := by
  have hb := abs_sub_le_iff.mp (Real.cos_bound (by norm_num : |(3 / 10 : ℝ)| ≤ 1))
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)] at hb
  exact ⟨by linarith, by linarith⟩

private lemma sin_three_tenths_bounds :
    (295 / 1000 : ℝ) ≤ Real.sin (3 / 10) ∧ Real.sin (3 / 10) ≤ 296 / 1000 := by
  have hb := abs_sub_le_iff.mp (Real.sin_bound (by norm_num : |(3 / 10 : ℝ)| ≤ 1))
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)] at hb
  exact ⟨by linarith, by linarith⟩

private lemma cos_one_tenth_bounds :
    (994 / 1000 : ℝ) ≤ Real.cos (1 / 10) ∧ Real.cos (1 / 10) ≤ 996 / 1000 := by
  have hb := abs_sub_le_iff.mp (Real.cos_bound (by norm_num : |(1 / 10 : ℝ)| ≤ 1))
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at hb
  exact ⟨by linarith, by linarith⟩

private lemma sq_bounds_of_nonneg {x lo hi : ℝ} (hlo : 0 ≤ lo) (hl : lo ≤ x) (hu : x ≤ hi) :
    lo ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ hi ^ 2 :=
  ⟨pow_le_pow_left₀ hlo hl 2, pow_le_pow_left₀ (hlo.trans hl) hu 2⟩

/-- Rigorous positivity `0 < Δ` of the Ferrari–Cardano quartic discriminant at the Figure 7–8
parameters `(ρ₁, ρ₂, k₀, k) = (4 / 10, 5 / 10, 3 / 10, 1 / 10)` (`paper.tex:1129, 1169`). -/
theorem idmDiscriminant_fig7_pos :
    0 < idmDiscriminant (4 / 10) (5 / 10) (3 / 10) (1 / 10) := by
  rcases cos_three_tenths_bounds with ⟨hc3_l, hc3_u⟩
  rcases sin_three_tenths_bounds with ⟨hs3_l, hs3_u⟩
  rcases cos_one_tenth_bounds with ⟨hc1_l, hc1_u⟩
  rcases sq_bounds_of_nonneg (by norm_num) hc3_l hc3_u with ⟨hc3_2l, hc3_2u⟩
  rcases sq_bounds_of_nonneg (by norm_num) hs3_l hs3_u with ⟨hs3_2l, hs3_2u⟩
  rcases sq_bounds_of_nonneg (by norm_num) hc1_l hc1_u with ⟨hc1_2l, hc1_2u⟩
  set c03 := Real.cos (3 / 10); set s03 := Real.sin (3 / 10); set c01 := Real.cos (1 / 10)
  have hc3_sq : (910 / 1000 : ℝ) ≤ c03 ^ 2 ∧ c03 ^ 2 ≤ 914 / 1000 :=
    ⟨by linarith, by linarith⟩
  have hs3_sq : (87 / 1000 : ℝ) ≤ s03 ^ 2 ∧ s03 ^ 2 ≤ 88 / 1000 :=
    ⟨by linarith, by linarith⟩
  have hc1_sq : (988 / 1000 : ℝ) ≤ c01 ^ 2 ∧ c01 ^ 2 ≤ 993 / 1000 :=
    ⟨by linarith, by linarith⟩
  have hR0 : idmR0 (4 / 10) (5 / 10) = 59 / 100 := by rw [idmR0_apply]; norm_num
  have hs0_hi : idmQuarticS0 (4 / 10) (5 / 10) (3 / 10) (1 / 10) ≤ -49 / 10000 := by
    rw [idmQuarticS0_apply, hR0]
    have h1 : c03 ^ 2 - c01 ^ 2 ≤ -74 / 1000 := by linarith [hc3_sq.2, hc1_sq.1]
    have h2 : (324 / 1000 : ℝ) ≤ c03 ^ 2 - (59 / 100) * c01 ^ 2 := by
      linarith [hc3_sq.1, hc1_sq.2]
    nlinarith only [h1, h2]
  have hs1_bounds : 0 ≤ idmQuarticS1 (4 / 10) (5 / 10) (3 / 10) (1 / 10) ∧
      idmQuarticS1 (4 / 10) (5 / 10) (3 / 10) (1 / 10) ≤ 170 / 10000 := by
    rw [idmQuarticS1_apply, hR0]
    have hp1 : 0 ≤ c03 ^ 2 := sq_nonneg c03
    have hp2 : 0 ≤ s03 := by linarith
    have hp3 : 0 ≤ c01 := by linarith
    have hp4 : c03 ^ 2 * s03 ≤ (914 / 1000) * (296 / 1000) :=
      mul_le_mul hc3_sq.2 hs3_u hp2 (by norm_num)
    have hp5 : (c03 ^ 2 * s03) * c01 ≤ ((914 / 1000) * (296 / 1000)) * (996 / 1000) :=
      mul_le_mul hp4 hc1_u hp3 (by norm_num)
    exact ⟨by positivity, by linarith⟩
  have hs2_bounds : (-291 / 1000 : ℝ) ≤ idmQuarticS2 (4 / 10) (5 / 10) (3 / 10) (1 / 10) ∧
      idmQuarticS2 (4 / 10) (5 / 10) (3 / 10) (1 / 10) ≤ -284 / 1000 := by
    rw [idmQuarticS2_apply, hR0, Real.cos_two_mul, Real.cos_two_mul]
    have hc23 : (820 / 1000 : ℝ) ≤ 2 * c03 ^ 2 - 1 ∧ 2 * c03 ^ 2 - 1 ≤ 828 / 1000 :=
      ⟨by linarith [hc3_sq.1], by linarith [hc3_sq.2]⟩
    have hc21 : (976 / 1000 : ℝ) ≤ 2 * c01 ^ 2 - 1 ∧ 2 * c01 ^ 2 - 1 ≤ 986 / 1000 :=
      ⟨by linarith [hc1_sq.1], by linarith [hc1_sq.2]⟩
    have hm_lo : (820 / 1000 : ℝ) * (976 / 1000) ≤ (2 * c03 ^ 2 - 1) * (2 * c01 ^ 2 - 1) :=
      mul_le_mul hc23.1 hc21.1 (by norm_num) (by linarith [hc23.1])
    have hm_hi : (2 * c03 ^ 2 - 1) * (2 * c01 ^ 2 - 1) ≤ (828 / 1000) * (986 / 1000) :=
      mul_le_mul hc23.2 hc21.2 (by linarith [hc21.1]) (by norm_num)
    exact ⟨by linarith [hs3_sq.2], by linarith [hs3_sq.1]⟩
  set s0 := idmQuarticS0 (4 / 10) (5 / 10) (3 / 10) (1 / 10)
  set s1 := idmQuarticS1 (4 / 10) (5 / 10) (3 / 10) (1 / 10)
  set s2 := idmQuarticS2 (4 / 10) (5 / 10) (3 / 10) (1 / 10)
  have hs0_s2 : (-49 / 10000 : ℝ) * (-284 / 1000) ≤ s0 * s2 := by
    nlinarith only [hs0_hi, hs2_bounds.2]
  have hs2_cu : (-284 / 1000 : ℝ) ^ 3 ≥ s2 ^ 3 := by
    nlinarith only [hs2_bounds.2, sq_nonneg (s2 - (-284 / 1000)),
      show s2 ^ 3 - (-284 / 1000) ^ 3 = (s2 - (-284 / 1000)) *
        ((s2 + (-284 / 1000) / 2) ^ 2 + 3 / 4 * (-284 / 1000) ^ 2) by ring]
  have hs1_sq : s1 ^ 2 ≤ (170 / 10000 : ℝ) ^ 2 := by
    nlinarith only [hs1_bounds.1, hs1_bounds.2]
  have hs2_sq : s2 ^ 2 ≤ (-291 / 1000 : ℝ) ^ 2 := by
    nlinarith only [hs2_bounds.1, hs2_bounds.2]
  set q := 72 * s0 * s2 - 2 * s2 ^ 3 - 27 * s1 ^ 2
  set p := s0 + s2 ^ 2 / 12
  have hq_lo : (138 / 1000 : ℝ) ≤ q := by dsimp only [q]; linarith
  have hq_sq : (138 / 1000 : ℝ) ^ 2 ≤ q ^ 2 := by nlinarith only [hq_lo]
  have hp_hi : p ≤ 22 / 10000 := by dsimp only [p]; linarith
  have hp_cu : p ^ 3 ≤ (22 / 10000 : ℝ) ^ 3 := by
    have hdiff : (22 / 10000 : ℝ) ^ 3 - p ^ 3 =
        ((22 / 10000 : ℝ) - p) * ((p + (22 / 10000 : ℝ) / 2) ^ 2 +
          3 / 4 * (22 / 10000 : ℝ) ^ 2) := by ring
    have hnn : 0 ≤ (22 / 10000 : ℝ) ^ 3 - p ^ 3 := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hp_hi) (by positivity)
    linarith
  rw [idmDiscriminant_apply, idmDiscriminantOf_apply]
  change 0 < q ^ 2 / (4 * 216 ^ 2) - p ^ 3 / 27
  linarith

/-- Concrete existence, positive temporal growth rate, all-time positivity `0 < idmCounterF`,
and global `IsDefocusingIDM` solution witness for the Figure 7–8 counter-propagating breather
parameters `(ρ₁, ρ₂, k₀, k) = (4 / 10, 5 / 10, 3 / 10, 1 / 10)` (`paper.tex:1129, 1169`). -/
theorem exists_idmCounterSol_fig8 :
    ∃ sig : ℂ,
      idmQuarticPoly (4 / 10) (5 / 10) (3 / 10) (1 / 10) sig = 0 ∧
      0 < sig.im ∧
      0 < idmCounterSigmaR (1 / 10) sig ∧
      (∀ (ε : ℝ) (n : ℤ) (t : ℝ),
        0 < idmCounterF (4 / 10) (5 / 10) (3 / 10) (1 / 10) sig ε n t) ∧
      (∀ ε : ℝ,
        IsDefocusingIDM (idmCounterSol1 (4 / 10) (5 / 10) (3 / 10) (1 / 10) sig ε)
          (idmCounterSol2 (4 / 10) (5 / 10) (3 / 10) (1 / 10) sig ε)) := by
  obtain ⟨sig, hP4, him⟩ := idm_exists_nonreal_root_of_disc_pos idmDiscriminant_fig7_pos
  have hR : 0 < idmR0 (4 / 10) (5 / 10) := by rw [idmR0_apply]; norm_num
  have hρ : (0 : ℝ) < (4 / 10) ^ 2 + (5 / 10) ^ 2 := by norm_num
  have hc0 : Real.cos (3 / 10) ≠ 0 :=
    (Real.cos_pos_of_le_one (by norm_num : |(3 / 10 : ℝ)| ≤ 1)).ne'
  have hs1 : 0 < Real.sin (1 / 10) :=
    Real.sin_pos_of_pos_of_le_one (by norm_num) (by norm_num)
  have hσ : 0 < idmCounterSigmaR (1 / 10) sig := by
    rw [idmCounterSigmaR_apply]; positivity
  refine ⟨sig, hP4, him, hσ, ?_, ?_⟩
  · exact fun ε n t ↦ idmCounterF_pos hR hρ hc0 hs1.ne' him.ne' hP4 ε n t
  · exact fun ε ↦ isDefocusingIDM_idmCounterSol hR hρ hc0 hs1.ne' him.ne' hP4 ε

end Papers.arxiv_2606_05123

end
