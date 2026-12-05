module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihan Aliyev, Shahin Mamedov, "Solution of
   the boundary problem for the axial-vector field in the hard-wall AdS/QCD model",
   arXiv:2605.03070 (v1), https://arxiv.org/abs/2605.03070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Axial-Vector Equation of Motion and Rescaled Boundary-Value Problem

Formalization of Sections 2 and 3 of Nihan Aliyev and Shahin Mamedov, "Solution of the boundary
problem for the axial-vector field in the hard-wall AdS/QCD model" (`arXiv:2605.03070v1`),
establishing the hard-wall AdS/QCD parameters, the chiral condensate profile, the physical
second-order boundary-value problem on `[0, z_m]`, and its exact equivalence with the rescaled
singularity-free boundary-value problem on `[0, q * z_m]`.

## Main declarations

- Model parameters and chiral condensate profile:
  - `Papers.arxiv_2605_03070.qcdParamA`, `Papers.arxiv_2605_03070.qcdParamA_def`,
    `Papers.arxiv_2605_03070.qcdParamA_apply`, `Papers.arxiv_2605_03070.qcdParamA_pos`,
    `Papers.arxiv_2605_03070.qcdParamA_ne_zero`
  - `Papers.arxiv_2605_03070.qcdCouplingSq`, `Papers.arxiv_2605_03070.qcdCouplingSq_def`,
    `Papers.arxiv_2605_03070.qcdCouplingSq_apply`, `Papers.arxiv_2605_03070.qcdCouplingSq_pos`,
    `Papers.arxiv_2605_03070.qcdCouplingSq_mul_qcdParamA_sq`
  - `Papers.arxiv_2605_03070.axialCondensateV`,
    `Papers.arxiv_2605_03070.axialCondensateV_def`,
    `Papers.arxiv_2605_03070.axialCondensateV_apply`,
    `Papers.arxiv_2605_03070.axialCondensateV_zero`,
    `Papers.arxiv_2605_03070.contDiff_axialCondensateV`,
    `Papers.arxiv_2605_03070.continuous_axialCondensateV`,
    `Papers.arxiv_2605_03070.axialCondensateV_eq_mul_rescaled`
- Rescaled potential and sign properties:
  - `Papers.arxiv_2605_03070.axialReducedFactor`,
    `Papers.arxiv_2605_03070.axialReducedFactor_def`,
    `Papers.arxiv_2605_03070.axialReducedFactor_apply`,
    `Papers.arxiv_2605_03070.contDiff_axialReducedFactor`,
    `Papers.arxiv_2605_03070.continuous_axialReducedFactor`,
    `Papers.arxiv_2605_03070.axialReducedFactor_nonneg_of_sq_ge_one`
  - `Papers.arxiv_2605_03070.axialPotential`, `Papers.arxiv_2605_03070.axialPotential_def`,
    `Papers.arxiv_2605_03070.axialPotential_apply`,
    `Papers.arxiv_2605_03070.axialPotential_zero`,
    `Papers.arxiv_2605_03070.contDiff_axialPotential`,
    `Papers.arxiv_2605_03070.continuous_axialPotential`,
    `Papers.arxiv_2605_03070.axialPotential_nonneg_of_nonneg`
- Boundary-value problems and coordinate-rescaling equivalence:
  - `Papers.arxiv_2605_03070.IsAxialRescaledBVP`,
    `Papers.arxiv_2605_03070.isAxialRescaledBVP_def`,
    `Papers.arxiv_2605_03070.isAxialRescaledBVP_iff`,
    `Papers.arxiv_2605_03070.IsAxialRescaledBVP.congr`,
    `Papers.arxiv_2605_03070.isAxialRescaledBVP_of_contDiff`
  - `Papers.arxiv_2605_03070.IsAxialOriginalBVP`,
    `Papers.arxiv_2605_03070.isAxialOriginalBVP_def`,
    `Papers.arxiv_2605_03070.isAxialOriginalBVP_iff`,
    `Papers.arxiv_2605_03070.isAxialRescaledBVP_iff_isAxialOriginalBVP`,
    `Papers.arxiv_2605_03070.isAxialOriginalBVP_of_isAxialRescaledBVP`

## Source correspondence

In `main.tex` (`arXiv:2605.03070v1`):
- Section 2 (`\label{4}`–`\label{5}`): `qcdParamA`, `qcdCouplingSq`, `axialCondensateV`.
- Section 3 (`\label{8}`–`\label{15}`): `axialReducedFactor`, `axialPotential`,
  `IsAxialOriginalBVP`, `IsAxialRescaledBVP`, `isAxialRescaledBVP_iff_isAxialOriginalBVP`.

## Formalization Notes

- In `arXiv:2605.03070v1`, Eq. (12) prints a parenthetical `(A(z_0) = 0)` where the rescaled
  infrared Neumann boundary condition corresponding to Eq. (9) (`A'(z_m) = 0`) is
  `A'(z_0) = 0`; `IsAxialRescaledBVP` formalizes the physical condition `A'(z_0) = 0`.
-/

public section

namespace Papers.arxiv_2605_03070

open Filter Set
open scoped Topology ContDiff

/-! ### 1. Model Parameters and Chiral Condensate Profile -/

/-- Model parameter $a = \sqrt{N_c} / (2\pi)$ entering the chiral condensate profile in the
hard-wall AdS/QCD model. -/
noncomputable def qcdParamA (N_c : ℝ) : ℝ := Real.sqrt N_c / (2 * Real.pi)

/-- Definitional equation for `qcdParamA`. -/
theorem qcdParamA_def :
    qcdParamA = fun N_c : ℝ ↦ Real.sqrt N_c / (2 * Real.pi) := by rfl

/-- Evaluation lemma for `qcdParamA`. -/
@[simp, grind =]
theorem qcdParamA_apply (N_c : ℝ) :
    qcdParamA N_c = Real.sqrt N_c / (2 * Real.pi) := by rfl

/-- Positivity of `qcdParamA N_c` for positive number of colors `N_c`. -/
theorem qcdParamA_pos {N_c : ℝ} (hN : 0 < N_c) : 0 < qcdParamA N_c :=
  div_pos (Real.sqrt_pos.mpr hN) (mul_pos two_pos Real.pi_pos)

/-- Non-vanishing of `qcdParamA N_c` for positive number of colors `N_c`. -/
theorem qcdParamA_ne_zero {N_c : ℝ} (hN : 0 < N_c) : qcdParamA N_c ≠ 0 :=
  (qcdParamA_pos hN).ne'

/-- Squared five-dimensional gauge coupling $g_5^2 = 12\pi^2 / N_c$ in the hard-wall AdS/QCD
model. -/
noncomputable def qcdCouplingSq (N_c : ℝ) : ℝ := 12 * Real.pi ^ 2 / N_c

/-- Definitional equation for `qcdCouplingSq`. -/
theorem qcdCouplingSq_def :
    qcdCouplingSq = fun N_c : ℝ ↦ 12 * Real.pi ^ 2 / N_c := by rfl

/-- Evaluation lemma for `qcdCouplingSq`. -/
@[simp, grind =]
theorem qcdCouplingSq_apply (N_c : ℝ) :
    qcdCouplingSq N_c = 12 * Real.pi ^ 2 / N_c := by rfl

/-- Positivity of `qcdCouplingSq N_c` for positive number of colors `N_c`. -/
theorem qcdCouplingSq_pos {N_c : ℝ} (hN : 0 < N_c) : 0 < qcdCouplingSq N_c :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hN

/-- Coupling-condensate product identity $g_5^2 a^2 = 3$ for any positive `N_c`. -/
theorem qcdCouplingSq_mul_qcdParamA_sq {N_c : ℝ} (hN : 0 < N_c) :
    qcdCouplingSq N_c * qcdParamA N_c ^ 2 = 3 := by
  rw [qcdCouplingSq_apply, qcdParamA_apply, div_pow, Real.sq_sqrt hN.le]
  have hN_ne : N_c ≠ 0 := hN.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

/-- Chiral condensate profile $v(z) = \frac{1}{2} a m_q z + \frac{1}{2a} \sigma z^3$ in the
five-dimensional hard-wall AdS/QCD background. -/
noncomputable def axialCondensateV (m_q σ a z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a * m_q * z + (1 / (2 * a)) * σ * z ^ 3

/-- Definitional equation for `axialCondensateV`. -/
theorem axialCondensateV_def :
    axialCondensateV = fun m_q σ a z : ℝ ↦
      (1 / 2 : ℝ) * a * m_q * z + (1 / (2 * a)) * σ * z ^ 3 := by rfl

/-- Evaluation lemma for `axialCondensateV`. -/
@[simp, grind =]
theorem axialCondensateV_apply (m_q σ a z : ℝ) :
    axialCondensateV m_q σ a z =
      (1 / 2 : ℝ) * a * m_q * z + (1 / (2 * a)) * σ * z ^ 3 := by rfl

/-- Vanishing of the chiral condensate profile at the ultraviolet boundary `z = 0`. -/
@[grind =]
theorem axialCondensateV_zero (m_q σ a : ℝ) : axialCondensateV m_q σ a 0 = 0 := by
  simp

/-- Smoothness of `axialCondensateV m_q σ a` of arbitrary order `n`. -/
theorem contDiff_axialCondensateV (m_q σ a : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (axialCondensateV m_q σ a) := by
  rw [axialCondensateV_def]
  fun_prop

/-- Continuity of `axialCondensateV m_q σ a`. -/
theorem continuous_axialCondensateV (m_q σ a : ℝ) :
    Continuous (axialCondensateV m_q σ a) :=
  (contDiff_axialCondensateV m_q σ a (n := 0)).continuous

/-- Rescaled factorization of the chiral condensate profile in terms of `q * z` when `q ≠ 0`. -/
theorem axialCondensateV_eq_mul_rescaled {q : ℝ} (hq : q ≠ 0) (m_q σ a z : ℝ) :
    axialCondensateV m_q σ a z =
      (q * z) * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * (q * z) ^ 2) := by
  rw [axialCondensateV_apply]
  by_cases ha : a = 0
  · subst ha
    simp
  · field_simp

/-! ### 2. Rescaled Coefficient Potential -/

/-- Dimensionless quadratic condensate factor
$g_5^2 \left(\frac{1}{2q} a m_q + \frac{1}{2 a q^3} \sigma z^2\right)^2 - 1$ appearing in the
rescaled axial-vector equation. -/
noncomputable def axialReducedFactor (q g₅ m_q σ a z : ℝ) : ℝ :=
  g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 - 1

/-- Definitional equation for `axialReducedFactor`. -/
theorem axialReducedFactor_def :
    axialReducedFactor = fun q g₅ m_q σ a z : ℝ ↦
      g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 - 1 := by rfl

/-- Evaluation lemma for `axialReducedFactor`. -/
@[simp, grind =]
theorem axialReducedFactor_apply (q g₅ m_q σ a z : ℝ) :
    axialReducedFactor q g₅ m_q σ a z =
      g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 - 1 := by rfl

/-- Coefficient potential $f(z)$ in the rescaled second-order axial-vector differential equation
$z A''(z) - A'(z) = f(z) A(z)$. -/
noncomputable def axialPotential (q g₅ m_q σ a z : ℝ) : ℝ :=
  z * axialReducedFactor q g₅ m_q σ a z

/-- Definitional equation for `axialPotential`. -/
theorem axialPotential_def :
    axialPotential = fun q g₅ m_q σ a z : ℝ ↦
      z * axialReducedFactor q g₅ m_q σ a z := by rfl

/-- Evaluation lemma for `axialPotential`. -/
@[simp, grind =]
theorem axialPotential_apply (q g₅ m_q σ a z : ℝ) :
    axialPotential q g₅ m_q σ a z =
      z * axialReducedFactor q g₅ m_q σ a z := by rfl

/-- Vanishing of the rescaled coefficient potential at `z = 0`. -/
@[grind =]
theorem axialPotential_zero (q g₅ m_q σ a : ℝ) :
    axialPotential q g₅ m_q σ a 0 = 0 := by
  simp

/-- Smoothness of `axialReducedFactor q g₅ m_q σ a` of arbitrary order `n`. -/
theorem contDiff_axialReducedFactor (q g₅ m_q σ a : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (axialReducedFactor q g₅ m_q σ a) := by
  rw [axialReducedFactor_def]
  fun_prop

/-- Continuity of `axialReducedFactor q g₅ m_q σ a`. -/
theorem continuous_axialReducedFactor (q g₅ m_q σ a : ℝ) :
    Continuous (axialReducedFactor q g₅ m_q σ a) :=
  (contDiff_axialReducedFactor q g₅ m_q σ a (n := 0)).continuous

/-- Smoothness of `axialPotential q g₅ m_q σ a` of arbitrary order `n`. -/
theorem contDiff_axialPotential (q g₅ m_q σ a : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (axialPotential q g₅ m_q σ a) := by
  rw [axialPotential_def]
  exact contDiff_id.mul (contDiff_axialReducedFactor q g₅ m_q σ a)

/-- Continuity of `axialPotential q g₅ m_q σ a`. -/
theorem continuous_axialPotential (q g₅ m_q σ a : ℝ) :
    Continuous (axialPotential q g₅ m_q σ a) :=
  (contDiff_axialPotential q g₅ m_q σ a (n := 0)).continuous

/-- Non-negativity of `axialReducedFactor` when the constant condensate term already satisfies
$g_5^2 (a m_q / (2q))^2 \ge 1$ and $m_q \sigma \ge 0$. -/
theorem axialReducedFactor_nonneg_of_sq_ge_one {q g₅ m_q σ a : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0)
    (hsq : 1 ≤ g₅ ^ 2 * ((1 / (2 * q)) * a * m_q) ^ 2)
    (hmσ : 0 ≤ m_q * σ) (z : ℝ) :
    0 ≤ axialReducedFactor q g₅ m_q σ a z := by
  have hdecomp : axialReducedFactor q g₅ m_q σ a z =
      (g₅ ^ 2 * ((1 / (2 * q)) * a * m_q) ^ 2 - 1) +
        g₅ ^ 2 * (m_q * σ) * z ^ 2 / (2 * q ^ 4) +
        g₅ ^ 2 * ((1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 := by
    rw [axialReducedFactor_apply]
    field_simp
    ring
  rw [hdecomp]
  have h1 : 0 ≤ g₅ ^ 2 * ((1 / (2 * q)) * a * m_q) ^ 2 - 1 := sub_nonneg.mpr hsq
  have h2 : 0 ≤ g₅ ^ 2 * (m_q * σ) * z ^ 2 / (2 * q ^ 4) := by positivity
  have h3 : 0 ≤ g₅ ^ 2 * ((1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 := by positivity
  linarith

/-- Non-negativity of `axialPotential` on `0 ≤ z` when $g_5^2 (a m_q / (2q))^2 \ge 1$ and
$m_q \sigma \ge 0$. -/
theorem axialPotential_nonneg_of_nonneg {q g₅ m_q σ a z : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0)
    (hsq : 1 ≤ g₅ ^ 2 * ((1 / (2 * q)) * a * m_q) ^ 2)
    (hmσ : 0 ≤ m_q * σ) (hz : 0 ≤ z) :
    0 ≤ axialPotential q g₅ m_q σ a z := by
  rw [axialPotential_apply]
  exact mul_nonneg hz (axialReducedFactor_nonneg_of_sq_ge_one hq ha hsq hmσ z)

/-! ### 3. Boundary-Value Problems and Rescaling Equivalence -/

/-- Rescaled boundary-value problem on `[0, z₀]` for the axial-vector wave function `A`:
`z A''(z) - A'(z) = axialPotential q g₅ m_q σ a z * A z` on `(0, z₀)` with `A(0) = 1` and
`A'(z₀) = 0`. -/
def IsAxialRescaledBVP (q g₅ m_q σ a z₀ : ℝ) (A : ℝ → ℝ) : Prop :=
  ContinuousOn A (Set.Icc 0 z₀) ∧
  ContinuousOn (derivWithin A (Set.Icc 0 z₀)) (Set.Icc 0 z₀) ∧
  (∀ z ∈ Set.Icc 0 z₀,
    HasDerivWithinAt A (derivWithin A (Set.Icc 0 z₀) z) (Set.Icc 0 z₀) z) ∧
  A 0 = 1 ∧
  derivWithin A (Set.Icc 0 z₀) z₀ = 0 ∧
  ∀ z ∈ Set.Ioo 0 z₀,
    HasDerivAt (derivWithin A (Set.Icc 0 z₀))
      (deriv (derivWithin A (Set.Icc 0 z₀)) z) z ∧
    z * deriv (derivWithin A (Set.Icc 0 z₀)) z - derivWithin A (Set.Icc 0 z₀) z =
      axialPotential q g₅ m_q σ a z * A z

/-- Definitional equation for `IsAxialRescaledBVP`. -/
theorem isAxialRescaledBVP_def (q g₅ m_q σ a z₀ : ℝ) (A : ℝ → ℝ) :
    IsAxialRescaledBVP q g₅ m_q σ a z₀ A =
      (ContinuousOn A (Set.Icc 0 z₀) ∧
      ContinuousOn (derivWithin A (Set.Icc 0 z₀)) (Set.Icc 0 z₀) ∧
      (∀ z ∈ Set.Icc 0 z₀,
        HasDerivWithinAt A (derivWithin A (Set.Icc 0 z₀) z) (Set.Icc 0 z₀) z) ∧
      A 0 = 1 ∧
      derivWithin A (Set.Icc 0 z₀) z₀ = 0 ∧
      ∀ z ∈ Set.Ioo 0 z₀,
        HasDerivAt (derivWithin A (Set.Icc 0 z₀))
          (deriv (derivWithin A (Set.Icc 0 z₀)) z) z ∧
        z * deriv (derivWithin A (Set.Icc 0 z₀)) z - derivWithin A (Set.Icc 0 z₀) z =
          axialPotential q g₅ m_q σ a z * A z) := by rfl

/-- Equivalence unfolding `IsAxialRescaledBVP`. -/
@[simp, grind =]
theorem isAxialRescaledBVP_iff (q g₅ m_q σ a z₀ : ℝ) (A : ℝ → ℝ) :
    IsAxialRescaledBVP q g₅ m_q σ a z₀ A ↔
      ContinuousOn A (Set.Icc 0 z₀) ∧
      ContinuousOn (derivWithin A (Set.Icc 0 z₀)) (Set.Icc 0 z₀) ∧
      (∀ z ∈ Set.Icc 0 z₀,
        HasDerivWithinAt A (derivWithin A (Set.Icc 0 z₀) z) (Set.Icc 0 z₀) z) ∧
      A 0 = 1 ∧
      derivWithin A (Set.Icc 0 z₀) z₀ = 0 ∧
      ∀ z ∈ Set.Ioo 0 z₀,
        HasDerivAt (derivWithin A (Set.Icc 0 z₀))
          (deriv (derivWithin A (Set.Icc 0 z₀)) z) z ∧
        z * deriv (derivWithin A (Set.Icc 0 z₀)) z - derivWithin A (Set.Icc 0 z₀) z =
          axialPotential q g₅ m_q σ a z * A z := by exact Iff.rfl

private lemma isAxialRescaledBVP_imp_of_eqOn {q g₅ m_q σ a z₀ : ℝ} {A₁ A₂ : ℝ → ℝ}
    (hEq : Set.EqOn A₁ A₂ (Set.Icc 0 z₀)) (hz₀ : 0 < z₀)
    (h₁ : IsAxialRescaledBVP q g₅ m_q σ a z₀ A₁) :
    IsAxialRescaledBVP q g₅ m_q σ a z₀ A₂ := by
  rw [isAxialRescaledBVP_iff] at h₁ ⊢
  rcases h₁ with ⟨hCont, hDCont, hHasD, h0, hz₀_d, hODE⟩
  have hu : UniqueDiffOn ℝ (Set.Icc 0 z₀) := uniqueDiffOn_Icc hz₀
  have hDEq : Set.EqOn (derivWithin A₁ (Set.Icc 0 z₀)) (derivWithin A₂ (Set.Icc 0 z₀))
      (Set.Icc 0 z₀) :=
    fun z hz ↦ derivWithin_congr hEq (hEq hz)
  refine ⟨hCont.congr hEq.symm, hDCont.congr hDEq.symm, fun z hz ↦ ?_, ?_, ?_, fun z hz ↦ ?_⟩
  · have hd := (hHasD z hz).congr hEq.symm (hEq hz).symm
    rwa [hDEq hz] at hd
  · rw [← hEq ⟨le_rfl, hz₀.le⟩, h0]
  · rw [← hDEq ⟨hz₀.le, le_rfl⟩, hz₀_d]
  · obtain ⟨hDA, hEqODE⟩ := hODE z hz
    have hEv : derivWithin A₁ (Set.Icc 0 z₀) =ᶠ[𝓝 z] derivWithin A₂ (Set.Icc 0 z₀) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)
        fun y hy ↦ hDEq (Set.Ioo_subset_Icc_self hy)
    have hDA₂ : HasDerivAt (derivWithin A₂ (Set.Icc 0 z₀))
        (deriv (derivWithin A₂ (Set.Icc 0 z₀)) z) z := by
      have hd := hDA.congr_of_eventuallyEq hEv.symm
      rwa [hEv.deriv_eq] at hd
    refine ⟨hDA₂, ?_⟩
    have hzIcc : z ∈ Set.Icc 0 z₀ := Set.Ioo_subset_Icc_self hz
    rw [← hEv.deriv_eq, ← hDEq hzIcc, ← hEq hzIcc]
    exact hEqODE

/-- Congruence of `IsAxialRescaledBVP` under agreement on `[0, z₀]` when `0 < z₀`. -/
theorem IsAxialRescaledBVP.congr {q g₅ m_q σ a z₀ : ℝ} {A₁ A₂ : ℝ → ℝ}
    (hEq : Set.EqOn A₁ A₂ (Set.Icc 0 z₀)) (hz₀ : 0 < z₀) :
    IsAxialRescaledBVP q g₅ m_q σ a z₀ A₁ ↔ IsAxialRescaledBVP q g₅ m_q σ a z₀ A₂ :=
  ⟨isAxialRescaledBVP_imp_of_eqOn hEq hz₀, isAxialRescaledBVP_imp_of_eqOn hEq.symm hz₀⟩

/-- Sufficient condition for `IsAxialRescaledBVP` from global `C^2` regularity and classical
derivatives on `(0, z₀)`. -/
theorem isAxialRescaledBVP_of_contDiff {q g₅ m_q σ a z₀ : ℝ} {A : ℝ → ℝ}
    (hz₀ : 0 < z₀) (hA : ContDiff ℝ 2 A) (hA0 : A 0 = 1) (hAz₀ : deriv A z₀ = 0)
    (hODE : ∀ z ∈ Set.Ioo 0 z₀,
      z * deriv (deriv A) z - deriv A z = axialPotential q g₅ m_q σ a z * A z) :
    IsAxialRescaledBVP q g₅ m_q σ a z₀ A := by
  rw [isAxialRescaledBVP_iff]
  have hA1 : ContDiff ℝ 1 A := hA.of_le (by norm_num)
  have hAdiff : Differentiable ℝ A := hA1.differentiable (by norm_num)
  have hA'diff : Differentiable ℝ (deriv A) := hA.differentiable_deriv_two
  have hA'cont : Continuous (deriv A) := hA1.continuous_deriv_one
  have hu : UniqueDiffOn ℝ (Set.Icc 0 z₀) := uniqueDiffOn_Icc hz₀
  have hEqD : Set.EqOn (derivWithin A (Set.Icc 0 z₀)) (deriv A) (Set.Icc 0 z₀) :=
    fun z hz ↦ (hAdiff z).hasDerivAt.hasDerivWithinAt.derivWithin (hu z hz)
  refine ⟨hA.continuous.continuousOn, hA'cont.continuousOn.congr hEqD, fun z hz ↦ ?_,
    hA0, ?_, fun z hz ↦ ?_⟩
  · rw [hEqD hz]
    exact (hAdiff z).hasDerivAt.hasDerivWithinAt
  · rw [hEqD ⟨hz₀.le, le_rfl⟩, hAz₀]
  · have hEv : derivWithin A (Set.Icc 0 z₀) =ᶠ[𝓝 z] deriv A :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)
        fun y hy ↦ hEqD (Set.Ioo_subset_Icc_self hy)
    have hDA : HasDerivAt (derivWithin A (Set.Icc 0 z₀))
        (deriv (derivWithin A (Set.Icc 0 z₀)) z) z := by
      have hd := (hA'diff z).hasDerivAt.congr_of_eventuallyEq hEv
      rwa [← hEv.deriv_eq] at hd
    refine ⟨hDA, ?_⟩
    rw [hEv.deriv_eq, hEqD (Set.Ioo_subset_Icc_self hz)]
    exact hODE z hz

/-- Physical boundary-value problem on `[0, z_m]` in the original coordinate $z \in (0, z_m)$:
$\left(\frac{A_{\mathrm{phys}}'(z)}{z}\right)' + \frac{q^2}{z} A_{\mathrm{phys}}(z)
- \frac{g_5^2}{z^3} v(z)^2 A_{\mathrm{phys}}(z) = 0$ with $A_{\mathrm{phys}}(z) = A(q z)$,
$A_{\mathrm{phys}}(0) = 1$, and $A_{\mathrm{phys}}'(z_m) = 0$. -/
def IsAxialOriginalBVP (q g₅ m_q σ a z_m : ℝ) (A : ℝ → ℝ) : Prop :=
  let Aphys : ℝ → ℝ := fun z ↦ A (q * z)
  ContinuousOn Aphys (Set.Icc 0 z_m) ∧
  ContinuousOn (derivWithin Aphys (Set.Icc 0 z_m)) (Set.Icc 0 z_m) ∧
  (∀ z ∈ Set.Icc 0 z_m,
    HasDerivWithinAt Aphys (derivWithin Aphys (Set.Icc 0 z_m) z) (Set.Icc 0 z_m) z) ∧
  Aphys 0 = 1 ∧
  derivWithin Aphys (Set.Icc 0 z_m) z_m = 0 ∧
  ∀ z ∈ Set.Ioo 0 z_m,
    DifferentiableAt ℝ (fun y ↦ derivWithin Aphys (Set.Icc 0 z_m) y / y) z ∧
    deriv (fun y ↦ derivWithin Aphys (Set.Icc 0 z_m) y / y) z +
      (q ^ 2 / z) * Aphys z -
      (g₅ ^ 2 / z ^ 3) * axialCondensateV m_q σ a z ^ 2 * Aphys z = 0

/-- Definitional equation for `IsAxialOriginalBVP`. -/
theorem isAxialOriginalBVP_def (q g₅ m_q σ a z_m : ℝ) (A : ℝ → ℝ) :
    IsAxialOriginalBVP q g₅ m_q σ a z_m A =
      (let Aphys : ℝ → ℝ := fun z ↦ A (q * z)
      ContinuousOn Aphys (Set.Icc 0 z_m) ∧
      ContinuousOn (derivWithin Aphys (Set.Icc 0 z_m)) (Set.Icc 0 z_m) ∧
      (∀ z ∈ Set.Icc 0 z_m,
        HasDerivWithinAt Aphys (derivWithin Aphys (Set.Icc 0 z_m) z) (Set.Icc 0 z_m) z) ∧
      Aphys 0 = 1 ∧
      derivWithin Aphys (Set.Icc 0 z_m) z_m = 0 ∧
      ∀ z ∈ Set.Ioo 0 z_m,
        DifferentiableAt ℝ (fun y ↦ derivWithin Aphys (Set.Icc 0 z_m) y / y) z ∧
        deriv (fun y ↦ derivWithin Aphys (Set.Icc 0 z_m) y / y) z +
          (q ^ 2 / z) * Aphys z -
          (g₅ ^ 2 / z ^ 3) * axialCondensateV m_q σ a z ^ 2 * Aphys z = 0) := by rfl

/-- Equivalence unfolding `IsAxialOriginalBVP`. -/
@[simp, grind =]
theorem isAxialOriginalBVP_iff (q g₅ m_q σ a z_m : ℝ) (A : ℝ → ℝ) :
    IsAxialOriginalBVP q g₅ m_q σ a z_m A ↔
      let Aphys : ℝ → ℝ := fun z ↦ A (q * z)
      ContinuousOn Aphys (Set.Icc 0 z_m) ∧
      ContinuousOn (derivWithin Aphys (Set.Icc 0 z_m)) (Set.Icc 0 z_m) ∧
      (∀ z ∈ Set.Icc 0 z_m,
        HasDerivWithinAt Aphys (derivWithin Aphys (Set.Icc 0 z_m) z) (Set.Icc 0 z_m) z) ∧
      Aphys 0 = 1 ∧
      derivWithin Aphys (Set.Icc 0 z_m) z_m = 0 ∧
      ∀ z ∈ Set.Ioo 0 z_m,
        DifferentiableAt ℝ (fun y ↦ derivWithin Aphys (Set.Icc 0 z_m) y / y) z ∧
        deriv (fun y ↦ derivWithin Aphys (Set.Icc 0 z_m) y / y) z +
          (q ^ 2 / z) * Aphys z -
          (g₅ ^ 2 / z ^ 3) * axialCondensateV m_q σ a z ^ 2 * Aphys z = 0 := by
  exact Iff.rfl

private lemma scaled_bvp_regularity (c b : ℝ) (hc : 0 < c) (hb : 0 < b) (F : ℝ → ℝ)
    (hF_cont : ContinuousOn F (Set.Icc 0 (c * b)))
    (hF'_cont : ContinuousOn (derivWithin F (Set.Icc 0 (c * b))) (Set.Icc 0 (c * b)))
    (hF_deriv : ∀ w ∈ Set.Icc 0 (c * b),
      HasDerivWithinAt F (derivWithin F (Set.Icc 0 (c * b)) w) (Set.Icc 0 (c * b)) w)
    (hF0 : F 0 = 1)
    (hF_end : derivWithin F (Set.Icc 0 (c * b)) (c * b) = 0)
    (hF'' : ∀ w ∈ Set.Ioo 0 (c * b),
      HasDerivAt (derivWithin F (Set.Icc 0 (c * b)))
        (deriv (derivWithin F (Set.Icc 0 (c * b))) w) w) :
    let G : ℝ → ℝ := fun x ↦ F (c * x)
    ContinuousOn G (Set.Icc 0 b) ∧
    ContinuousOn (derivWithin G (Set.Icc 0 b)) (Set.Icc 0 b) ∧
    (∀ x ∈ Set.Icc 0 b,
      HasDerivWithinAt G (derivWithin G (Set.Icc 0 b) x) (Set.Icc 0 b) x) ∧
    G 0 = 1 ∧
    derivWithin G (Set.Icc 0 b) b = 0 ∧
    (∀ x ∈ Set.Icc 0 b,
      derivWithin G (Set.Icc 0 b) x = c * derivWithin F (Set.Icc 0 (c * b)) (c * x)) ∧
    (∀ x ∈ Set.Ioo 0 b,
      DifferentiableAt ℝ (derivWithin G (Set.Icc 0 b)) x ∧
      deriv (derivWithin G (Set.Icc 0 b)) x =
        c ^ 2 * deriv (derivWithin F (Set.Icc 0 (c * b))) (c * x)) := by
  intro G
  have hMaps : Set.MapsTo (fun x ↦ c * x) (Set.Icc 0 b) (Set.Icc 0 (c * b)) :=
    fun x hx ↦ ⟨mul_nonneg hc.le hx.1, mul_le_mul_of_nonneg_left hx.2 hc.le⟩
  have hScaleCont : Continuous (fun x : ℝ ↦ c * x) := continuous_const.mul continuous_id
  have hG_cont : ContinuousOn G (Set.Icc 0 b) :=
    hF_cont.comp hScaleCont.continuousOn hMaps
  have hG_hasDeriv : ∀ x ∈ Set.Icc 0 b,
      HasDerivWithinAt G (c * derivWithin F (Set.Icc 0 (c * b)) (c * x)) (Set.Icc 0 b) x := by
    intro x hx
    have h1 : HasDerivWithinAt (fun y ↦ c * y) c (Set.Icc 0 b) x := by
      simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt
    have h2 : HasDerivWithinAt F (derivWithin F (Set.Icc 0 (c * b)) (c * x))
        (Set.Icc 0 (c * b)) (c * x) := hF_deriv (c * x) (hMaps hx)
    have hcomp : HasDerivWithinAt (fun y ↦ F (c * y))
        (derivWithin F (Set.Icc 0 (c * b)) (c * x) * c) (Set.Icc 0 b) x :=
      h2.comp x h1 hMaps
    rwa [mul_comm] at hcomp
  have hu : UniqueDiffOn ℝ (Set.Icc 0 b) := uniqueDiffOn_Icc hb
  have hG_deriv_eq : ∀ x ∈ Set.Icc 0 b,
      derivWithin G (Set.Icc 0 b) x = c * derivWithin F (Set.Icc 0 (c * b)) (c * x) :=
    fun x hx ↦ (hG_hasDeriv x hx).derivWithin (hu x hx)
  have hG'_cont : ContinuousOn (derivWithin G (Set.Icc 0 b)) (Set.Icc 0 b) := by
    refine ContinuousOn.congr
      (f := fun x ↦ c * derivWithin F (Set.Icc 0 (c * b)) (c * x)) ?_
      (fun x hx ↦ hG_deriv_eq x hx)
    exact continuousOn_const.mul (hF'_cont.comp hScaleCont.continuousOn hMaps)
  have hG_deriv : ∀ x ∈ Set.Icc 0 b,
      HasDerivWithinAt G (derivWithin G (Set.Icc 0 b) x) (Set.Icc 0 b) x := by
    intro x hx
    rw [hG_deriv_eq x hx]
    exact hG_hasDeriv x hx
  have hG0 : G 0 = 1 := by
    change F (c * 0) = 1
    rw [mul_zero]
    exact hF0
  have hG_end : derivWithin G (Set.Icc 0 b) b = 0 := by
    rw [hG_deriv_eq b ⟨hb.le, le_rfl⟩, hF_end, mul_zero]
  refine ⟨hG_cont, hG'_cont, hG_deriv, hG0, hG_end, hG_deriv_eq, fun x hx ↦ ?_⟩
  have hcx : c * x ∈ Set.Ioo 0 (c * b) :=
    ⟨mul_pos hc hx.1, mul_lt_mul_of_pos_left hx.2 hc⟩
  have hEv : derivWithin G (Set.Icc 0 b) =ᶠ[𝓝 x]
      fun y ↦ c * derivWithin F (Set.Icc 0 (c * b)) (c * y) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
      fun y hy ↦ hG_deriv_eq y (Set.Ioo_subset_Icc_self hy)
  have h1 : HasDerivAt (fun y ↦ c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have hComp : HasDerivAt (fun y ↦ c * derivWithin F (Set.Icc 0 (c * b)) (c * y))
      (c ^ 2 * deriv (derivWithin F (Set.Icc 0 (c * b))) (c * x)) x := by
    have h2 := ((hF'' (c * x) hcx).comp x h1).const_mul c
    have hmul : c * (deriv (derivWithin F (Set.Icc 0 (c * b))) (c * x) * c) =
        c ^ 2 * deriv (derivWithin F (Set.Icc 0 (c * b))) (c * x) := by ring
    rwa [hmul] at h2
  have hG'' : HasDerivAt (derivWithin G (Set.Icc 0 b))
      (c ^ 2 * deriv (derivWithin F (Set.Icc 0 (c * b))) (c * x)) x :=
    hComp.congr_of_eventuallyEq hEv
  exact ⟨hG''.differentiableAt, hG''.deriv⟩

private lemma axial_ode_pointwise_identity {q g₅ m_q σ a z : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0)
    (D_A D_P A : ℝ → ℝ)
    (hDP_diff : DifferentiableAt ℝ D_P z)
    (hDP_val : D_P z = q * D_A (q * z))
    (hDP_deriv : deriv D_P z = q ^ 2 * deriv D_A (q * z)) :
    deriv (fun y ↦ D_P y / y) z + (q ^ 2 / z) * A (q * z) -
        (g₅ ^ 2 / z ^ 3) * axialCondensateV m_q σ a z ^ 2 * A (q * z) =
      (q / z ^ 2) * ((q * z) * deriv D_A (q * z) - D_A (q * z) -
        axialPotential q g₅ m_q σ a (q * z) * A (q * z)) := by
  have hDiv : deriv (fun y ↦ D_P y / y) z = (deriv D_P z * z - D_P z * 1) / z ^ 2 := by
    simpa [Pi.div_def] using deriv_div hDP_diff differentiableAt_id hz
  rw [hDiv, hDP_deriv, hDP_val, axialCondensateV_eq_mul_rescaled hq m_q σ a z,
    axialPotential_apply, axialReducedFactor_apply]
  field_simp
  ring

/-- Equivalence between the rescaled axial-vector boundary-value problem on `[0, q * z_m]`
and the physical boundary-value problem on `[0, z_m]` for `0 < q`, `a ≠ 0`, and `0 < z_m`. -/
theorem isAxialRescaledBVP_iff_isAxialOriginalBVP {q g₅ m_q σ a z_m : ℝ}
    (hq : 0 < q) (ha : a ≠ 0) (hzm : 0 < z_m) (A : ℝ → ℝ) :
    IsAxialRescaledBVP q g₅ m_q σ a (q * z_m) A ↔
      IsAxialOriginalBVP q g₅ m_q σ a z_m A := by
  rw [isAxialRescaledBVP_iff, isAxialOriginalBVP_iff]
  dsimp only
  set Aphys : ℝ → ℝ := fun z ↦ A (q * z)
  constructor
  · rintro ⟨hCont, hDCont, hHasD, h0, hEnd, hODE⟩
    obtain ⟨hPCont, hPDCont, hPHasD, hP0, hPEnd, hPVal, hPSecond⟩ :=
      scaled_bvp_regularity q z_m hq hzm A hCont hDCont hHasD h0 hEnd
        (fun w hw ↦ (hODE w hw).1)
    refine ⟨hPCont, hPDCont, hPHasD, hP0, hPEnd, fun z hz ↦ ?_⟩
    obtain ⟨hDP_diff, hDP_deriv⟩ := hPSecond z hz
    have hQ_diff : DifferentiableAt ℝ (fun y ↦ derivWithin Aphys (Set.Icc 0 z_m) y / y) z :=
      hDP_diff.div differentiableAt_id hz.1.ne'
    refine ⟨hQ_diff, ?_⟩
    have hqz : q * z ∈ Set.Ioo 0 (q * z_m) :=
      ⟨mul_pos hq hz.1, mul_lt_mul_of_pos_left hz.2 hq⟩
    have hid := axial_ode_pointwise_identity (g₅ := g₅) (m_q := m_q) (σ := σ)
      hq.ne' ha hz.1.ne' (derivWithin A (Set.Icc 0 (q * z_m)))
      (derivWithin Aphys (Set.Icc 0 z_m)) A hDP_diff
      (hPVal z (Set.Ioo_subset_Icc_self hz)) hDP_deriv
    have hResODE : (q * z) * deriv (derivWithin A (Set.Icc 0 (q * z_m))) (q * z) -
        derivWithin A (Set.Icc 0 (q * z_m)) (q * z) =
        axialPotential q g₅ m_q σ a (q * z) * A (q * z) := (hODE (q * z) hqz).2
    rw [hid, sub_eq_zero.mpr hResODE, mul_zero]
  · rintro ⟨hPCont, hPDCont, hPHasD, hP0, hPEnd, hPODE⟩
    have hDP_all : ∀ z ∈ Set.Ioo 0 z_m,
        DifferentiableAt ℝ (derivWithin Aphys (Set.Icc 0 z_m)) z := by
      intro z hz
      have hQ_diff : DifferentiableAt ℝ (fun y ↦ derivWithin Aphys (Set.Icc 0 z_m) y / y) z :=
        (hPODE z hz).1
      have hEv : derivWithin Aphys (Set.Icc 0 z_m) =ᶠ[𝓝 z]
          fun y ↦ y * (derivWithin Aphys (Set.Icc 0 z_m) y / y) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)
          fun y hy ↦ (mul_div_cancel₀ _ hy.1.ne').symm
      exact (differentiableAt_id.mul hQ_diff).congr_of_eventuallyEq hEv
    have hPSecond : ∀ z ∈ Set.Ioo 0 z_m,
        HasDerivAt (derivWithin Aphys (Set.Icc 0 z_m))
          (deriv (derivWithin Aphys (Set.Icc 0 z_m)) z) z :=
      fun z hz ↦ (hDP_all z hz).hasDerivAt
    have hq_inv : 0 < q⁻¹ := inv_pos.mpr hq
    have hqzm : 0 < q * z_m := mul_pos hq hzm
    have hqzm_eq : q⁻¹ * (q * z_m) = z_m := inv_mul_cancel_left₀ hq.ne' z_m
    have hA_eq : (fun w ↦ Aphys (q⁻¹ * w)) = A := by
      ext w
      simp [Aphys, mul_inv_cancel_left₀ hq.ne']
    have hPCont' : ContinuousOn Aphys (Set.Icc 0 (q⁻¹ * (q * z_m))) := by
      rwa [hqzm_eq]
    have hPDCont' : ContinuousOn (derivWithin Aphys (Set.Icc 0 (q⁻¹ * (q * z_m))))
        (Set.Icc 0 (q⁻¹ * (q * z_m))) := by
      rwa [hqzm_eq]
    have hPHasD' : ∀ z ∈ Set.Icc 0 (q⁻¹ * (q * z_m)),
        HasDerivWithinAt Aphys (derivWithin Aphys (Set.Icc 0 (q⁻¹ * (q * z_m))) z)
          (Set.Icc 0 (q⁻¹ * (q * z_m))) z := by
      rwa [hqzm_eq]
    have hPEnd' : derivWithin Aphys (Set.Icc 0 (q⁻¹ * (q * z_m))) (q⁻¹ * (q * z_m)) = 0 := by
      rwa [hqzm_eq]
    have hPSecond' : ∀ z ∈ Set.Ioo 0 (q⁻¹ * (q * z_m)),
        HasDerivAt (derivWithin Aphys (Set.Icc 0 (q⁻¹ * (q * z_m))))
          (deriv (derivWithin Aphys (Set.Icc 0 (q⁻¹ * (q * z_m)))) z) z := by
      rwa [hqzm_eq]
    obtain ⟨hCont, hDCont, hHasD, h0, hEnd, hVal, hSecond⟩ :=
      scaled_bvp_regularity q⁻¹ (q * z_m) hq_inv hqzm Aphys
        hPCont' hPDCont' hPHasD' hP0 hPEnd' hPSecond'
    rw [hA_eq] at hCont hDCont hHasD h0 hEnd hVal hSecond
    refine ⟨hCont, hDCont, hHasD, h0, hEnd, fun w hw ↦ ?_⟩
    obtain ⟨hDA_diff, hDA_deriv⟩ := hSecond w hw
    refine ⟨hDA_diff.hasDerivAt, ?_⟩
    set z : ℝ := q⁻¹ * w
    have hz : z ∈ Set.Ioo 0 z_m := by
      refine ⟨mul_pos hq_inv hw.1, ?_⟩
      simpa [z, hqzm_eq] using mul_lt_mul_of_pos_left hw.2 hq_inv
    have hqz : q * z = w := mul_inv_cancel_left₀ hq.ne' w
    have hDP_diff : DifferentiableAt ℝ (derivWithin Aphys (Set.Icc 0 z_m)) z :=
      hDP_all z hz
    have hVal_w : derivWithin A (Set.Icc 0 (q * z_m)) w =
        q⁻¹ * derivWithin Aphys (Set.Icc 0 z_m) z := by
      simpa [hqzm_eq, z] using hVal w (Set.Ioo_subset_Icc_self hw)
    have hDP_val : derivWithin Aphys (Set.Icc 0 z_m) z =
        q * derivWithin A (Set.Icc 0 (q * z_m)) (q * z) := by
      rw [hqz, hVal_w, mul_inv_cancel_left₀ hq.ne']
    have hDeriv_w : deriv (derivWithin A (Set.Icc 0 (q * z_m))) w =
        (q⁻¹) ^ 2 * deriv (derivWithin Aphys (Set.Icc 0 z_m)) z := by
      simpa [hqzm_eq, z] using hDA_deriv
    have hDP_deriv : deriv (derivWithin Aphys (Set.Icc 0 z_m)) z =
        q ^ 2 * deriv (derivWithin A (Set.Icc 0 (q * z_m))) (q * z) := by
      rw [hqz, hDeriv_w]
      field_simp
    have hid := axial_ode_pointwise_identity (g₅ := g₅) (m_q := m_q) (σ := σ)
      hq.ne' ha hz.1.ne' (derivWithin A (Set.Icc 0 (q * z_m)))
      (derivWithin Aphys (Set.Icc 0 z_m)) A hDP_diff hDP_val hDP_deriv
    rw [hqz] at hid
    have hOrigODE : deriv (fun y ↦ derivWithin Aphys (Set.Icc 0 z_m) y / y) z +
        (q ^ 2 / z) * A w -
        (g₅ ^ 2 / z ^ 3) * axialCondensateV m_q σ a z ^ 2 * A w = 0 := by
      simpa [Aphys, hqz] using (hPODE z hz).2
    rw [hOrigODE] at hid
    have hcoeff_ne : q / z ^ 2 ≠ 0 := div_ne_zero hq.ne' (pow_ne_zero 2 hz.1.ne')
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid.symm).resolve_left hcoeff_ne)

/-- Forward implication from the rescaled boundary-value problem on `[0, q * z_m]` to the
physical boundary-value problem on `[0, z_m]` for `a ≠ 0` whenever `0 < q * z_m` (in particular,
for any `q ≠ 0` when `0 < q * z_m`). -/
theorem isAxialOriginalBVP_of_isAxialRescaledBVP {q g₅ m_q σ a z_m : ℝ}
    (ha : a ≠ 0) (hqzm : 0 < q * z_m) {A : ℝ → ℝ}
    (h : IsAxialRescaledBVP q g₅ m_q σ a (q * z_m) A) :
    IsAxialOriginalBVP q g₅ m_q σ a z_m A := by
  by_cases hzm : 0 < z_m
  · have hq_pos : 0 < q := (mul_pos_iff_of_pos_right hzm).mp hqzm
    exact (isAxialRescaledBVP_iff_isAxialOriginalBVP hq_pos ha hzm A).mp h
  · have hzm_ne : z_m ≠ 0 := fun h0 ↦ by simp [h0] at hqzm
    have hzm_neg : z_m < 0 := lt_of_le_of_ne (not_lt.mp hzm) hzm_ne
    have hIcc : Set.Icc (0 : ℝ) z_m = ∅ := Set.Icc_eq_empty (not_le.mpr hzm_neg)
    have hIoo : Set.Ioo (0 : ℝ) z_m = ∅ := Set.Ioo_eq_empty (not_lt.mpr hzm_neg.le)
    rw [isAxialRescaledBVP_iff] at h
    rw [isAxialOriginalBVP_iff]
    dsimp only
    rw [hIcc, hIoo]
    refine ⟨continuousOn_empty _, continuousOn_empty _, fun _ hz ↦ False.elim hz, ?_, ?_,
      fun _ hz ↦ False.elim hz⟩
    · rw [mul_zero]
      exact h.2.2.2.1
    · exact derivWithin_zero_of_notMem_closure (by simp)

end Papers.arxiv_2605_03070
