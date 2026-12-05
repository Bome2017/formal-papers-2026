module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul C. W. Davies, Damien A. Easson,
   "Resonant delay in a stationary quantum clock: Lifting the threshold mask", arXiv:2606.02718
   (v1), https://arxiv.org/abs/2606.02718v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02718.ThresholdTheorem
public import Papers.arxiv_2606_02718.SquareWell
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Asymmetric Two-Step Attractive Well: Numerical Control Beyond the Square Well

Exact transfer-matrix solution, scattering unitarity, generic threshold law, and verified
benchmark bounds for the asymmetric two-step attractive well (`arXiv:2606.02718v1`, Section
`\ref{sec:numerics}`, Eq. `\eqref{eq:V-twostep}`--`\eqref{eq:tausub-num}`):

1. Compactness (`isCompactPotential_twoStepWell`), exact concatenated transfer matrix
   (`transferMatrix_twoStepWell`, `transferMatrix_twoStepWell_zero`), closed-form zero-energy
   entries `twoStepZeroA..D`, asymmetry identity `A₀ - D₀ = (κ₂/κ₁ - κ₁/κ₂) sin(κ₁a₁) sin(κ₂a₂)`,
   and square-well calibration check when `V₁ = V₂`.
2. Unitarity (`|t(k)|² + |r(k)|² = 1` for `k ≠ 0`), generic threshold length
   `twoStepWell_thrLength_eq`, and `τ_sub(E) = O(√E)` (`τ_sub(E) → 0` as `E → 0⁺`).
3. Rigorous verification under standard Lean axioms of the default control benchmark
   `(V₁, V₂, a₁, a₂) = (5.5, 2.3, 0.75, 1.30)`: generic-sector positivity `C₀ > 0`, asymmetry
   `A₀ ≠ D₀`, threshold coefficient `|-ℓ_thr - (-0.792222)| < 10⁻⁴` (within `0.01` of the
   paper's finite-window fit `C_thr^{fit} = -0.783184`), `τ_sub = O(√E)`, and flux conservation.

## Main declarations

* `Papers.arxiv_2606_02718.isCompactPotential_twoStepWell`,
  `Papers.arxiv_2606_02718.transferMatrix_twoStepWell`,
  `Papers.arxiv_2606_02718.twoStepZeroA_sub_twoStepZeroD`,
  `Papers.arxiv_2606_02718.twoStepZeroA_ne_twoStepZeroD`: compactness, exact transfer matrix,
  and generic asymmetry `A₀ ≠ D₀`.
* `Papers.arxiv_2606_02718.twoStepWell_flux_conservation`,
  `Papers.arxiv_2606_02718.twoStepWell_subPeresClock_isBigO_sqrt`: scattering unitarity and
  generic threshold subtraction.
* `Papers.arxiv_2606_02718.twoStepDefault_transferC_zero_pos`,
  `Papers.arxiv_2606_02718.twoStepDefault_transferA_ne_transferD`,
  `Papers.arxiv_2606_02718.twoStepDefault_thresholdCoeff_approx`,
  `Papers.arxiv_2606_02718.twoStepDefault_subPeresClock_isBigO_sqrt`: verified benchmark
  bounds at `(V₁, V₂, a₁, a₂) = (5.5, 2.3, 0.75, 1.30)`.

## Source correspondence

* `main.tex` (`arXiv:2606.02718v1`):
  Section `\ref{sec:numerics}` (`\eqref{eq:V-twostep}`--`\eqref{eq:tausub-num}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_02718

open Asymptotics Complex Filter MeasureTheory Set Topology

public section

/-! ### 1. Two-Step Well Compactness and Exact Transfer Matrix (`eq:V-twostep`) -/

private lemma wellZeroMat_eq_squareWellMat {V₀ a k : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a) :
    transferMatrix a (squareWellPotential V₀ a) k =
      wellZeroMat (Real.sqrt (k ^ 2 + V₀)) a := by
  rw [transferMatrix_squareWell hV₀ ha k]
  ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul]

private lemma twoStepWell_eqOn_left (V₁ V₂ a₁ a₂ : ℝ) :
    ∀ᵐ x ∂volume, x ∈ Ioo 0 a₁ →
      twoStepWellPotential V₁ V₂ a₁ a₂ x = squareWellPotential V₁ a₁ x :=
  ae_of_all volume fun x hx ↦ by
    rw [twoStepWellPotential_apply, squareWellPotential_apply,
      ite_eq_left_iff.mpr fun h ↦ (h hx).elim, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

private lemma twoStepWell_eqOn_right (V₁ V₂ a₁ a₂ : ℝ) :
    ∀ᵐ x ∂volume, x ∈ Ioo a₁ (a₁ + a₂) →
      twoStepWellPotential V₁ V₂ a₁ a₂ x = squareWellPotential V₂ a₂ (x - a₁) :=
  ae_of_all volume fun x hx ↦ by
    have hnot : x ∉ Ioo 0 a₁ := fun h ↦ by linarith [hx.1, h.2]
    have hxsub : x - a₁ ∈ Ioo 0 a₂ := ⟨sub_pos.mpr hx.1, by linarith [hx.2]⟩
    rw [twoStepWellPotential_apply, squareWellPotential_apply,
      ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hxsub).elim]

/-- The asymmetric two-step attractive well `twoStepWellPotential V₁ V₂ a₁ a₂` is compactly
supported on `[0, a₁ + a₂]` and integrable for any `0 ≤ a₁` and `0 ≤ a₂`. -/
theorem isCompactPotential_twoStepWell {V₁ V₂ a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    IsCompactPotential (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) := by
  refine isCompactPotential_concat (isCompactPotential_squareWell V₁ ha₁)
    (isCompactPotential_squareWell V₂ ha₂) (twoStepWell_eqOn_left V₁ V₂ a₁ a₂)
    (twoStepWell_eqOn_right V₁ V₂ a₁ a₂) fun x hx ↦ ?_
  have h1 : x ∉ Ioo 0 a₁ := fun h ↦ hx ⟨h.1.le, by linarith [h.2, ha₂]⟩
  have h2 : x ∉ Ioo a₁ (a₁ + a₂) := fun h ↦ hx ⟨by linarith [ha₁, h.1], h.2.le⟩
  rw [twoStepWellPotential_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]

/-- Exact Cauchy-data transfer matrix `T(k) = M_W(q₂, a₂) M_W(q₁, a₁)` for the two-step
attractive well (`V₁ > 0`, `V₂ > 0`, `0 ≤ a₁`, `0 ≤ a₂`). -/
theorem transferMatrix_twoStepWell {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (k : ℝ) :
    transferMatrix (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) k =
      wellZeroMat (Real.sqrt (k ^ 2 + V₂)) a₂ * wellZeroMat (Real.sqrt (k ^ 2 + V₁)) a₁ := by
  rw [transferMatrix_concat (isCompactPotential_squareWell V₁ ha₁)
    (isCompactPotential_squareWell V₂ ha₂) (isCompactPotential_twoStepWell ha₁ ha₂)
    (twoStepWell_eqOn_left V₁ V₂ a₁ a₂) (twoStepWell_eqOn_right V₁ V₂ a₁ a₂) k,
    wellZeroMat_eq_squareWellMat hV₁ ha₁, wellZeroMat_eq_squareWellMat hV₂ ha₂]

/-- Zero-energy Cauchy-data transfer matrix `T(0) = M_W(κ₂, a₂) M_W(κ₁, a₁)` for the two-step
attractive well (`κⱼ = √Vⱼ`). -/
theorem transferMatrix_twoStepWell_zero {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    transferMatrix (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) 0 =
      wellZeroMat (swKappa V₂) a₂ * wellZeroMat (swKappa V₁) a₁ := by
  simpa [swKappa_apply] using transferMatrix_twoStepWell hV₁ hV₂ ha₁ ha₂ 0

/-- Closed-form zero-energy transfer-matrix `(0, 0)` entry `A₀` of the two-step well. -/
noncomputable def twoStepZeroA (V₁ V₂ a₁ a₂ : ℝ) : ℝ :=
  Real.cos (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) -
    (Real.sqrt V₁ / Real.sqrt V₂) * Real.sin (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂)

theorem twoStepZeroA_def :
    twoStepZeroA = fun V₁ V₂ a₁ a₂ ↦
      Real.cos (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) -
        (Real.sqrt V₁ / Real.sqrt V₂) *
          Real.sin (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂) := by rfl

@[simp, grind =]
theorem twoStepZeroA_apply (V₁ V₂ a₁ a₂ : ℝ) :
    twoStepZeroA V₁ V₂ a₁ a₂ =
      Real.cos (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) -
        (Real.sqrt V₁ / Real.sqrt V₂) *
          Real.sin (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂) := by rfl

/-- Closed-form zero-energy transfer-matrix `(0, 1)` entry `B₀` of the two-step well. -/
noncomputable def twoStepZeroB (V₁ V₂ a₁ a₂ : ℝ) : ℝ :=
  Real.sin (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) / Real.sqrt V₁ +
    Real.cos (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂) / Real.sqrt V₂

theorem twoStepZeroB_def :
    twoStepZeroB = fun V₁ V₂ a₁ a₂ ↦
      Real.sin (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) / Real.sqrt V₁ +
        Real.cos (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂) / Real.sqrt V₂ := by rfl

@[simp, grind =]
theorem twoStepZeroB_apply (V₁ V₂ a₁ a₂ : ℝ) :
    twoStepZeroB V₁ V₂ a₁ a₂ =
      Real.sin (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) / Real.sqrt V₁ +
        Real.cos (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂) / Real.sqrt V₂ := by rfl

/-- Closed-form zero-energy transfer-matrix `(1, 0)` entry `C₀` of the two-step well. -/
noncomputable def twoStepZeroC (V₁ V₂ a₁ a₂ : ℝ) : ℝ :=
  -(Real.sqrt V₁ * Real.sin (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) +
    Real.sqrt V₂ * Real.cos (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂))

theorem twoStepZeroC_def :
    twoStepZeroC = fun V₁ V₂ a₁ a₂ ↦
      -(Real.sqrt V₁ * Real.sin (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) +
        Real.sqrt V₂ * Real.cos (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂)) := by rfl

@[simp, grind =]
theorem twoStepZeroC_apply (V₁ V₂ a₁ a₂ : ℝ) :
    twoStepZeroC V₁ V₂ a₁ a₂ =
      -(Real.sqrt V₁ * Real.sin (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) +
        Real.sqrt V₂ * Real.cos (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂)) := by rfl

/-- Closed-form zero-energy transfer-matrix `(1, 1)` entry `D₀` of the two-step well. -/
noncomputable def twoStepZeroD (V₁ V₂ a₁ a₂ : ℝ) : ℝ :=
  Real.cos (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) -
    (Real.sqrt V₂ / Real.sqrt V₁) * Real.sin (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂)

theorem twoStepZeroD_def :
    twoStepZeroD = fun V₁ V₂ a₁ a₂ ↦
      Real.cos (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) -
        (Real.sqrt V₂ / Real.sqrt V₁) *
          Real.sin (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂) := by rfl

@[simp, grind =]
theorem twoStepZeroD_apply (V₁ V₂ a₁ a₂ : ℝ) :
    twoStepZeroD V₁ V₂ a₁ a₂ =
      Real.cos (Real.sqrt V₁ * a₁) * Real.cos (Real.sqrt V₂ * a₂) -
        (Real.sqrt V₂ / Real.sqrt V₁) *
          Real.sin (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂) := by rfl

/-- Exact evaluation `transferA (a₁ + a₂) V 0 = twoStepZeroA V₁ V₂ a₁ a₂`. -/
theorem transferA_twoStepWell_zero {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    transferA (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) 0 = twoStepZeroA V₁ V₂ a₁ a₂ := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0)
    (transferMatrix_twoStepWell_zero hV₁ hV₂ ha₁ ha₂)
  simp only [transferMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    wellZeroMat_apply, swKappa_apply] at h
  rw [h, twoStepZeroA_apply, div_eq_mul_inv]; ring

/-- Exact evaluation `transferB (a₁ + a₂) V 0 = twoStepZeroB V₁ V₂ a₁ a₂`. -/
theorem transferB_twoStepWell_zero {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    transferB (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) 0 = twoStepZeroB V₁ V₂ a₁ a₂ := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
    (transferMatrix_twoStepWell_zero hV₁ hV₂ ha₁ ha₂)
  simp only [transferMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    wellZeroMat_apply, swKappa_apply] at h
  rw [h, twoStepZeroB_apply, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Exact evaluation `transferC (a₁ + a₂) V 0 = twoStepZeroC V₁ V₂ a₁ a₂`. -/
theorem transferC_twoStepWell_zero {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    transferC (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) 0 = twoStepZeroC V₁ V₂ a₁ a₂ := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0)
    (transferMatrix_twoStepWell_zero hV₁ hV₂ ha₁ ha₂)
  simp only [transferMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    wellZeroMat_apply, swKappa_apply] at h
  rw [h, twoStepZeroC_apply]; ring

/-- Exact evaluation `transferD (a₁ + a₂) V 0 = twoStepZeroD V₁ V₂ a₁ a₂`. -/
theorem transferD_twoStepWell_zero {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    transferD (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) 0 = twoStepZeroD V₁ V₂ a₁ a₂ := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1)
    (transferMatrix_twoStepWell_zero hV₁ hV₂ ha₁ ha₂)
  simp only [transferMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    wellZeroMat_apply, swKappa_apply] at h
  rw [h, twoStepZeroD_apply, div_eq_mul_inv]; ring

/-- Asymmetry identity `A₀ - D₀ = (κ₂ / κ₁ - κ₁ / κ₂) sin(κ₁ a₁) sin(κ₂ a₂)` for the
concatenated two-step well transfer matrix (`κⱼ = √Vⱼ`), equivalently
`D₀ - A₀ = (κ₁ / κ₂ - κ₂ / κ₁) sin(κ₁ a₁) sin(κ₂ a₂)`. -/
theorem twoStepZeroA_sub_twoStepZeroD (V₁ V₂ a₁ a₂ : ℝ) :
    twoStepZeroA V₁ V₂ a₁ a₂ - twoStepZeroD V₁ V₂ a₁ a₂ =
      (Real.sqrt V₂ / Real.sqrt V₁ - Real.sqrt V₁ / Real.sqrt V₂) *
        Real.sin (Real.sqrt V₁ * a₁) * Real.sin (Real.sqrt V₂ * a₂) := by
  rw [twoStepZeroA_apply, twoStepZeroD_apply]; ring

/-- When `V₁ ≠ V₂` (`V₁, V₂ > 0`) and neither step is half-wave tuned (`sin(κⱼ aⱼ) ≠ 0`),
the diagonal entries `A₀` and `D₀` are genuinely distinct (`A₀ ≠ D₀`). -/
theorem twoStepZeroA_ne_twoStepZeroD {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (hne : V₁ ≠ V₂) (hs₁ : Real.sin (Real.sqrt V₁ * a₁) ≠ 0)
    (hs₂ : Real.sin (Real.sqrt V₂ * a₂) ≠ 0) :
    twoStepZeroA V₁ V₂ a₁ a₂ ≠ twoStepZeroD V₁ V₂ a₁ a₂ := by
  have hκ₁ : 0 < Real.sqrt V₁ := Real.sqrt_pos.mpr hV₁
  have hκ₂ : 0 < Real.sqrt V₂ := Real.sqrt_pos.mpr hV₂
  have hdiff : Real.sqrt V₂ / Real.sqrt V₁ - Real.sqrt V₁ / Real.sqrt V₂ ≠ 0 := by
    intro h0
    have hsq : Real.sqrt V₂ ^ 2 - Real.sqrt V₁ ^ 2 = 0 := by
      have := congrArg (fun x ↦ x * (Real.sqrt V₁ * Real.sqrt V₂)) h0
      field_simp [hκ₁.ne', hκ₂.ne'] at this
      linarith
    rw [Real.sq_sqrt hV₁.le, Real.sq_sqrt hV₂.le] at hsq
    exact hne (by linarith)
  intro heq
  have hsub := twoStepZeroA_sub_twoStepZeroD V₁ V₂ a₁ a₂
  rw [heq, sub_self] at hsub
  exact mul_ne_zero (mul_ne_zero hdiff hs₁) hs₂ hsub.symm

/-- Square-well calibration identity: when `V₁ = V₂ = V₀`, the two-step transfer matrix on
`[0, a₁ + a₂]` agrees with the single square-well transfer matrix of depth `V₀` and width
`a₁ + a₂`. -/
theorem transferMatrix_twoStepWell_eq_squareWell_of_eq {V₀ a₁ a₂ : ℝ} (hV₀ : 0 < V₀)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (k : ℝ) :
    transferMatrix (a₁ + a₂) (twoStepWellPotential V₀ V₀ a₁ a₂) k =
      transferMatrix (a₁ + a₂) (squareWellPotential V₀ (a₁ + a₂)) k := by
  rw [transferMatrix_twoStepWell hV₀ hV₀ ha₁ ha₂ k,
    wellZeroMat_eq_squareWellMat hV₀ (add_nonneg ha₁ ha₂)]
  set q := Real.sqrt (k ^ 2 + V₀)
  have hq : q ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, wellZeroMat_apply]
  · rw [mul_add, Real.cos_add]; field_simp [hq]; ring
  · rw [mul_add, Real.sin_add]; field_simp [hq]
  · rw [mul_add, Real.sin_add]; field_simp [hq]; ring
  · rw [mul_add, Real.cos_add]; field_simp [hq]; ring

/-! ### 2. Scattering Unitarity and Generic Threshold Law (`eq:tauP-fit`, `eq:tausub-num`) -/

/-- Nonvanishing of the scattering denominator `Δ(k)` for the two-step well at any `k ≠ 0`. -/
theorem twoStepWell_scattDenom_ne_zero {V₁ V₂ a₁ a₂ k : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hk : k ≠ 0) :
    scattDenom (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) k ≠ 0 :=
  scattDenom_ne_zero (isCompactPotential_twoStepWell ha₁ ha₂) hk

/-- Exact flux conservation `|t(k)|² + |r(k)|² = 1` for the two-step well at any `k ≠ 0`. -/
theorem twoStepWell_flux_conservation {V₁ V₂ a₁ a₂ k : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hk : k ≠ 0) :
    ‖transAmp (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) k‖ ^ 2 +
      ‖reflAmp (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) k‖ ^ 2 = 1 :=
  flux_conservation (isCompactPotential_twoStepWell ha₁ ha₂) hk

/-- Explicit threshold length `ℓ_thr = -(A₀ + D₀) / (2 C₀)` for the two-step well (governing the
generic sector `C₀ ≠ 0`). -/
theorem twoStepWell_thrLength_eq {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    thrLength (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) =
      -(twoStepZeroA V₁ V₂ a₁ a₂ + twoStepZeroD V₁ V₂ a₁ a₂) /
        (2 * twoStepZeroC V₁ V₂ a₁ a₂) := by
  rw [thrLength_def, transferA_twoStepWell_zero hV₁ hV₂ ha₁ ha₂,
    transferC_twoStepWell_zero hV₁ hV₂ ha₁ ha₂, transferD_twoStepWell_zero hV₁ hV₂ ha₁ ha₂]

/-- Generic-sector Peres clock threshold law `τ_P(E) = -ℓ_thr / √E + O(√E)` as `E → 0⁺` for
the two-step well (`C₀ ≠ 0`). -/
theorem twoStepWell_peresClock_asymptotics {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hC0 : twoStepZeroC V₁ V₂ a₁ a₂ ≠ 0) :
    (fun E : ℝ ↦ peresClock (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) E -
      (-thrLength (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) / Real.sqrt E))
      =O[𝓝[>] (0 : ℝ)] Real.sqrt :=
  peresClock_generic_asymptotics (isCompactPotential_twoStepWell ha₁ ha₂)
    (by rwa [transferC_twoStepWell_zero hV₁ hV₂ ha₁ ha₂])

/-- Generic-sector threshold-subtracted Peres clock `τ_sub(E) = O(√E)` as `E → 0⁺` for the
two-step well (`C₀ ≠ 0`). -/
theorem twoStepWell_subPeresClock_isBigO_sqrt {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hC0 : twoStepZeroC V₁ V₂ a₁ a₂ ≠ 0) :
    subPeresClock (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂) =O[𝓝[>] (0 : ℝ)] Real.sqrt :=
  subPeresClock_generic_isBigO_sqrt (isCompactPotential_twoStepWell ha₁ ha₂)
    (by rwa [transferC_twoStepWell_zero hV₁ hV₂ ha₁ ha₂])

/-- Vanishing of the generic-sector threshold-subtracted Peres clock `τ_sub(E) → 0` as `E → 0⁺`
for the two-step well (`C₀ ≠ 0`). -/
theorem twoStepWell_tendsto_subPeresClock {V₁ V₂ a₁ a₂ : ℝ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hC0 : twoStepZeroC V₁ V₂ a₁ a₂ ≠ 0) :
    Tendsto (subPeresClock (a₁ + a₂) (twoStepWellPotential V₁ V₂ a₁ a₂))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
  tendsto_subPeresClock_generic (isCompactPotential_twoStepWell ha₁ ha₂)
    (by rwa [transferC_twoStepWell_zero hV₁ hV₂ ha₁ ha₂])

/-- Numerically fitted threshold-subtracted clock `τ_sub^num(E) := τ_P(E) - C_thr^fit / √E`
(`eq:tausub-num`). -/
noncomputable def twoStepNumSubClock (L : ℝ) (V : ℝ → ℝ) (Cfit E : ℝ) : ℝ :=
  peresClock L V E - Cfit / Real.sqrt E

theorem twoStepNumSubClock_def (L : ℝ) (V : ℝ → ℝ) (Cfit : ℝ) :
    twoStepNumSubClock L V Cfit = fun E ↦ peresClock L V E - Cfit / Real.sqrt E := by rfl

@[simp, grind =]
theorem twoStepNumSubClock_apply (L : ℝ) (V : ℝ → ℝ) (Cfit E : ℝ) :
    twoStepNumSubClock L V Cfit E = peresClock L V E - Cfit / Real.sqrt E := by rfl

/-- Difference between the numerically fitted subtraction and exact subtraction is
`(-ℓ_thr - C_thr^fit) / √E`. -/
theorem twoStepNumSubClock_sub_subPeresClock (L : ℝ) (V : ℝ → ℝ) (Cfit E : ℝ) :
    twoStepNumSubClock L V Cfit E - subPeresClock L V E =
      (-thrLength L V - Cfit) / Real.sqrt E := by
  rw [twoStepNumSubClock_apply, subPeresClock_apply]; ring

/-! ### 3. Analytic Taylor-Polynomial Bounds for Numerical Verification -/

private lemma nonneg_of_deriv_nonneg_on_Ici {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hdiff : Differentiable ℝ f) (hderiv : ∀ t, 0 ≤ t → 0 ≤ deriv f t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht ↦ hderiv t (interior_subset ht)
  simpa [hf0] using hmono (mem_Ici.mpr le_rfl) hx hx

private lemma cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u
  have hd : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
  have h0 : 0 ≤ f x := nonneg_of_deriv_nonneg_on_Ici (by simp [f])
    (fun t ↦ (hd t).differentiableAt)
    (fun t ht ↦ by rw [(hd t).deriv]; exact sub_nonneg.mpr (Real.sin_ge_sub_cube ht)) hx
  dsimp only [f] at h0; linarith

private lemma sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun u ↦ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u
  have hd : ∀ t : ℝ, HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := fun t ↦
    ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
  have h0 : 0 ≤ f x := nonneg_of_deriv_nonneg_on_Ici (by simp [f])
    (fun t ↦ (hd t).differentiableAt)
    (fun t ht ↦ by rw [(hd t).deriv]; exact sub_nonneg.mpr (cos_le_deg4 ht)) hx
  dsimp only [f] at h0; linarith

private lemma deg6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun u ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
  have hd : ∀ t : ℝ, HasDerivAt f ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := fun t ↦
    ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring)
  have h0 : 0 ≤ f x := nonneg_of_deriv_nonneg_on_Ici (by simp [f])
    (fun t ↦ (hd t).differentiableAt)
    (fun t ht ↦ by rw [(hd t).deriv]; exact sub_nonneg.mpr (sin_le_deg5 ht)) hx
  dsimp only [f] at h0; linarith

private lemma deg7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun u ↦ Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
  have hd : ∀ t : ℝ, HasDerivAt f
      (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := fun t ↦
    ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
      ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring)
  have h0 : 0 ≤ f x := nonneg_of_deriv_nonneg_on_Ici (by simp [f])
    (fun t ↦ (hd t).differentiableAt)
    (fun t ht ↦ by rw [(hd t).deriv]; exact sub_nonneg.mpr (deg6_le_cos ht)) hx
  dsimp only [f] at h0; linarith

private lemma sin_cos_shifted_bounds {x a b : ℝ} (ha : 0 ≤ a) (hax : a < x) (hxb : x < b)
    (hb : b ≤ 1) :
    (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 < Real.sin (x + Real.pi / 2) ∧
      Real.sin (x + Real.pi / 2) < 1 - a ^ 2 / 2 + a ^ 4 / 24) ∧
    (a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040 < -Real.cos (x + Real.pi / 2) ∧
      -Real.cos (x + Real.pi / 2) < b - b ^ 3 / 6 + b ^ 5 / 120) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hx0 : 0 ≤ x := ha.trans hax.le
  have hxp : x ≤ Real.pi := hxb.le.trans (by linarith)
  have hbp : b ≤ Real.pi := hb.trans (by linarith)
  have hxp2 : x ≤ Real.pi / 2 := hxb.le.trans (by linarith)
  have hbp2 : b ≤ Real.pi / 2 := hb.trans (by linarith)
  have hap2 : -(Real.pi / 2) ≤ a := by linarith
  have hxp2' : -(Real.pi / 2) ≤ x := by linarith
  rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, neg_neg]
  exact ⟨⟨(deg6_le_cos (ha.trans hax.le |>.trans hxb.le)).trans_lt
      (Real.strictAntiOn_cos ⟨hx0, hxp⟩ ⟨ha.trans (hax.le.trans hxb.le), hbp⟩ hxb),
    (Real.strictAntiOn_cos ⟨ha, hax.le.trans hxp⟩ ⟨hx0, hxp⟩ hax).trans_le (cos_le_deg4 ha)⟩,
    ⟨(deg7_le_sin ha).trans_lt
      (Real.strictMonoOn_sin ⟨hap2, hax.le.trans hxp2⟩ ⟨hxp2', hxp2⟩ hax),
    (Real.strictMonoOn_sin ⟨hxp2', hxp2⟩ ⟨by linarith, hbp2⟩ hxb).trans_le
      (sin_le_deg5 (hx0.trans hxb.le))⟩⟩

private lemma mul_gt_of_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a < x) (hy : b < y) (hc : c ≤ a * b) : c < x * y :=
  hc.trans_lt (mul_lt_mul'' hx hy ha hb)

private lemma mul_lt_of_lt {a b x y c : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x < a) (hy : y < b) (hc : a * b ≤ c) : x * y < c :=
  (mul_lt_mul'' hx hy hx0 hy0).trans_le hc

private lemma div_gt_of_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hy : 0 < y)
    (hx : a < x) (hyb : y < b) (hc : c ≤ a / b) : c < x / y := by
  have hb : 0 < b := hy.trans hyb
  refine hc.trans_lt ?_
  simpa [div_eq_mul_inv] using
    mul_lt_mul'' hx ((inv_lt_inv₀ hb hy).2 hyb) ha (inv_nonneg.2 hb.le)

private lemma div_lt_of_lt {a b x y c : ℝ} (hx0 : 0 ≤ x) (hb : 0 < b)
    (hx : x < a) (hby : b < y) (hc : a / b ≤ c) : x / y < c := by
  have hy : 0 < y := hb.trans hby
  refine lt_of_lt_of_le ?_ hc
  simpa [div_eq_mul_inv] using
    mul_lt_mul'' hx ((inv_lt_inv₀ hy hb).2 hby) hx0 (inv_nonneg.2 hy.le)

/-! ### 4. Default Control Benchmark (`V₁ = 5.5, V₂ = 2.3, a₁ = 0.75, a₂ = 1.30`) -/

/-- Default first-step well depth `V₁ = 5.5`. -/
def twoStepDefaultV1 : ℝ := (5.5 : ℝ)

theorem twoStepDefaultV1_def : twoStepDefaultV1 = (5.5 : ℝ) := by rfl

/-- Default second-step well depth `V₂ = 2.3`. -/
def twoStepDefaultV2 : ℝ := (2.3 : ℝ)

theorem twoStepDefaultV2_def : twoStepDefaultV2 = (2.3 : ℝ) := by rfl

/-- Default first-step width `a₁ = 0.75`. -/
def twoStepDefaultA1 : ℝ := (0.75 : ℝ)

theorem twoStepDefaultA1_def : twoStepDefaultA1 = (0.75 : ℝ) := by rfl

/-- Default second-step width `a₂ = 1.30`. -/
def twoStepDefaultA2 : ℝ := (1.30 : ℝ)

theorem twoStepDefaultA2_def : twoStepDefaultA2 = (1.30 : ℝ) := by rfl

/-- Default asymmetric two-step control potential (`V₁ = 5.5, V₂ = 2.3, a₁ = 0.75, a₂ = 1.30`). -/
noncomputable def twoStepDefaultPot : ℝ → ℝ :=
  twoStepWellPotential twoStepDefaultV1 twoStepDefaultV2 twoStepDefaultA1 twoStepDefaultA2

theorem twoStepDefaultPot_def :
    twoStepDefaultPot = twoStepWellPotential 5.5 2.3 0.75 1.30 := by rfl

@[simp, grind =]
theorem twoStepDefaultPot_apply (x : ℝ) :
    twoStepDefaultPot x =
      if x ∈ Ioo (0 : ℝ) 0.75 then (-5.5 : ℝ)
      else if x ∈ Ioo (0.75 : ℝ) (0.75 + 1.30) then (-2.3 : ℝ)
      else 0 := by
  rw [twoStepDefaultPot_def, twoStepWellPotential_apply]

/-- Finite-window numerical threshold fit coefficient `C_thr^{fit} = -0.783184` reported for the
default benchmark. -/
def twoStepDefaultFitCoeff : ℝ := (-0.783184 : ℝ)

theorem twoStepDefaultFitCoeff_def : twoStepDefaultFitCoeff = (-0.783184 : ℝ) := by rfl

/-- Compactness of the default two-step benchmark potential on `[0, 0.75 + 1.30]`. -/
theorem isCompactPotential_twoStepDefault :
    IsCompactPotential (0.75 + 1.30) twoStepDefaultPot := by
  rw [twoStepDefaultPot_def]
  exact isCompactPotential_twoStepWell (by norm_num) (by norm_num)

private lemma twoStepDefault_trig_bounds :
    (2.345207 < Real.sqrt 5.5 ∧ Real.sqrt 5.5 < 2.345208) ∧
    (1.516575 < Real.sqrt 2.3 ∧ Real.sqrt 2.3 < 1.516576) ∧
    (0.982359 < Real.sin (Real.sqrt 5.5 * 0.75) ∧ Real.sin (Real.sqrt 5.5 * 0.75) < 0.982360) ∧
    (-0.187004 < Real.cos (Real.sqrt 5.5 * 0.75) ∧ Real.cos (Real.sqrt 5.5 * 0.75) < -0.187000) ∧
    (0.920767 < Real.sin (Real.sqrt 2.3 * 1.30) ∧ Real.sin (Real.sqrt 2.3 * 1.30) < 0.920775) ∧
    (-0.390114 < Real.cos (Real.sqrt 2.3 * 1.30) ∧
      Real.cos (Real.sqrt 2.3 * 1.30) < -0.390109) := by
  set k1 := Real.sqrt 5.5
  set k2 := Real.sqrt 2.3
  have hk1_lo : 2.345207 < k1 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hk1_hi : k1 < 2.345208 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hk2_lo : 1.516575 < k2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hk2_hi : k2 < 1.516576 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have ht1 := sin_cos_shifted_bounds (x := k1 * 0.75 - Real.pi / 2) (a := 0.188108)
    (b := 0.188111) (by norm_num) (by linarith only [hk1_lo, hpi_hi])
    (by linarith only [hk1_hi, hpi_lo]) (by norm_num)
  have ht2 := sin_cos_shifted_bounds (x := k2 * 1.30 - Real.pi / 2) (a := 0.400750)
    (b := 0.400754) (by norm_num) (by linarith only [hk2_lo, hpi_hi])
    (by linarith only [hk2_hi, hpi_lo]) (by norm_num)
  simp only [sub_add_cancel] at ht1 ht2
  norm_num at ht1 ht2
  exact ⟨⟨hk1_lo, hk1_hi⟩, ⟨hk2_lo, hk2_hi⟩,
    ⟨by linarith only [ht1.1.1], by linarith only [ht1.1.2]⟩,
    ⟨by linarith only [ht1.2.2], by linarith only [ht1.2.1]⟩,
    ⟨by linarith only [ht2.1.1], by linarith only [ht2.1.2]⟩,
    ⟨by linarith only [ht2.2.2], by linarith only [ht2.2.1]⟩⟩

private lemma twoStepZero_interval_arith {k1 k2 s1 c1 s2 c2 : ℝ}
    (hk1_lo : 2.345207 < k1) (hk1_hi : k1 < 2.345208)
    (hk2_lo : 1.516575 < k2) (hk2_hi : k2 < 1.516576)
    (hs1_lo : 0.982359 < s1) (hs1_hi : s1 < 0.982360)
    (hc1_lo : -0.187004 < c1) (hc1_hi : c1 < -0.187000)
    (hs2_lo : 0.920767 < s2) (hs2_hi : s2 < 0.920775)
    (hc2_lo : -0.390114 < c2) (hc2_hi : c2 < -0.390109) :
    let A0 := c1 * c2 - (k1 / k2) * s1 * s2
    let C0 := -(k1 * s1 * c2 + k2 * c1 * s2)
    let D0 := c1 * c2 - (k2 / k1) * s1 * s2
    0 < C0 ∧ A0 ≠ D0 ∧ |(A0 + D0) / (2 * C0) - (-0.792222)| < 1e-4 := by
  intro A0 C0 D0
  have hks1_lo : 2.303835 < k1 * s1 :=
    mul_gt_of_lt (by norm_num) (by norm_num) hk1_lo hs1_lo (by norm_num)
  have hks1_hi : k1 * s1 < 2.303839 :=
    mul_lt_of_lt (by linarith only [hk1_lo]) (by linarith only [hs1_lo]) hk1_hi hs1_hi
      (by norm_num)
  have hks2_lo : 1.396412 < k2 * s2 :=
    mul_gt_of_lt (by norm_num) (by norm_num) hk2_lo hs2_lo (by norm_num)
  have hks2_hi : k2 * s2 < 1.396426 :=
    mul_lt_of_lt (by linarith only [hk2_lo]) (by linarith only [hs2_lo]) hk2_hi hs2_hi
      (by norm_num)
  have hC0_lo : 1.159875 < C0 := by
    have p1 := mul_gt_of_lt (by norm_num) (by norm_num) hks1_lo
      (by linarith only [hc2_hi] : 0.390109 < -c2) (le_refl _)
    have p2 := mul_gt_of_lt (by norm_num) (by norm_num) hks2_lo
      (by linarith only [hc1_hi] : 0.187000 < -c1) (le_refl _)
    dsimp only [C0]; linarith only [p1, p2, (by norm_num : (1.159875 : ℝ) <
      2.303835 * 0.390109 + 1.396412 * 0.187000)]
  have hC0_hi : C0 < 1.159898 := by
    have p1 := mul_lt_of_lt (by linarith only [hks1_lo])
      (by linarith only [hc2_hi]) hks1_hi (by linarith only [hc2_lo] : -c2 < 0.390114) (le_refl _)
    have p2 := mul_lt_of_lt (by linarith only [hks2_lo])
      (by linarith only [hc1_hi]) hks2_hi (by linarith only [hc1_lo] : -c1 < 0.187004) (le_refl _)
    dsimp only [C0]; linarith only [p1, p2, (by norm_num :
      (2.303839 : ℝ) * 0.390114 + 1.396426 * 0.187004 < 1.159898)]
  have hk12_lo : (1.546382 : ℝ) < k1 / k2 :=
    div_gt_of_lt (by norm_num) (by linarith only [hk2_lo]) hk1_lo hk2_hi (by norm_num)
  have hk12_hi : k1 / k2 < 1.546385 :=
    div_lt_of_lt (by linarith only [hk1_lo]) (by norm_num) hk1_hi hk2_lo (by norm_num)
  have hk21_lo : (0.646669 : ℝ) < k2 / k1 :=
    div_gt_of_lt (by norm_num) (by linarith only [hk1_lo]) hk2_lo hk1_hi (by norm_num)
  have hk21_hi : k2 / k1 < 0.646671 :=
    div_lt_of_lt (by linarith only [hk2_lo]) (by norm_num) hk2_hi hk1_lo (by norm_num)
  have hcc_lo : 0.072950 < c1 * c2 := by
    simpa [neg_mul_neg] using mul_gt_of_lt (by norm_num) (by norm_num)
      (by linarith only [hc1_hi] : 0.187000 < -c1)
      (by linarith only [hc2_hi] : 0.390109 < -c2) (by norm_num)
  have hcc_hi : c1 * c2 < 0.072953 := by
    simpa [neg_mul_neg] using mul_lt_of_lt (by linarith only [hc1_hi])
      (by linarith only [hc2_hi]) (by linarith only [hc1_lo] : -c1 < 0.187004)
      (by linarith only [hc2_lo] : -c2 < 0.390114) (by norm_num)
  have hss_lo : 0.904523 < s1 * s2 :=
    mul_gt_of_lt (by norm_num) (by norm_num) hs1_lo hs2_lo (by norm_num)
  have hss_hi : s1 * s2 < 0.904533 :=
    mul_lt_of_lt (by linarith only [hs1_lo]) (by linarith only [hs2_lo]) hs1_hi hs2_hi
      (by norm_num)
  have hr1_lo : 1.398738 < (k1 / k2) * (s1 * s2) :=
    mul_gt_of_lt (by norm_num) (by norm_num) hk12_lo hss_lo (by norm_num)
  have hr1_hi : (k1 / k2) * (s1 * s2) < 1.398757 :=
    mul_lt_of_lt (by linarith only [hk12_lo]) (by linarith only [hss_lo]) hk12_hi hss_hi
      (by norm_num)
  have hr2_lo : 0.584926 < (k2 / k1) * (s1 * s2) :=
    mul_gt_of_lt (by norm_num) (by norm_num) hk21_lo hss_lo (by norm_num)
  have hr2_hi : (k2 / k1) * (s1 * s2) < 0.584936 :=
    mul_lt_of_lt (by linarith only [hk21_lo]) (by linarith only [hss_lo]) hk21_hi hss_hi
      (by norm_num)
  have hA0_lo : -1.325808 < A0 := by
    dsimp only [A0]; rw [mul_assoc]; linarith only [hcc_lo, hr1_hi]
  have hA0_hi : A0 < -1.325784 := by
    dsimp only [A0]; rw [mul_assoc]; linarith only [hcc_hi, hr1_lo]
  have hD0_lo : -0.511987 < D0 := by
    dsimp only [D0]; rw [mul_assoc]; linarith only [hcc_lo, hr2_hi]
  have hD0_hi : D0 < -0.511972 := by
    dsimp only [D0]; rw [mul_assoc]; linarith only [hcc_hi, hr2_lo]
  have hC0_pos : 0 < C0 := by linarith only [hC0_lo]
  have hq_lo : -0.79225 < (A0 + D0) / (2 * C0) := by
    rw [lt_div_iff₀ (by linarith only [hC0_pos])]
    linarith only [hA0_lo, hD0_lo, hC0_lo]
  have hq_hi : (A0 + D0) / (2 * C0) < -0.79219 := by
    rw [div_lt_iff₀ (by linarith only [hC0_pos])]
    linarith only [hA0_hi, hD0_hi, hC0_hi]
  refine ⟨hC0_pos, by linarith only [hA0_hi, hD0_lo], abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith only [hq_lo]
  · linarith only [hq_hi]

private lemma twoStepDefault_bounds :
    (0 < twoStepZeroC 5.5 2.3 0.75 1.30) ∧
    (twoStepZeroA 5.5 2.3 0.75 1.30 ≠ twoStepZeroD 5.5 2.3 0.75 1.30) ∧
    (|(twoStepZeroA 5.5 2.3 0.75 1.30 + twoStepZeroD 5.5 2.3 0.75 1.30) /
        (2 * twoStepZeroC 5.5 2.3 0.75 1.30) - (-0.792222)| < 1e-4) := by
  rcases twoStepDefault_trig_bounds with
    ⟨⟨hk1_lo, hk1_hi⟩, ⟨hk2_lo, hk2_hi⟩, ⟨hs1_lo, hs1_hi⟩, ⟨hc1_lo, hc1_hi⟩,
      ⟨hs2_lo, hs2_hi⟩, ⟨hc2_lo, hc2_hi⟩⟩
  simpa only [twoStepZeroA_apply, twoStepZeroC_apply, twoStepZeroD_apply] using
    twoStepZero_interval_arith hk1_lo hk1_hi hk2_lo hk2_hi hs1_lo hs1_hi hc1_lo hc1_hi
      hs2_lo hs2_hi hc2_lo hc2_hi

/-- For the default benchmark `(5.5, 2.3, 0.75, 1.30)`, `C₀ > 0` (`C₀ ≠ 0`), placing it in
the generic sector. -/
theorem twoStepDefault_transferC_zero_pos :
    0 < transferC (0.75 + 1.30) twoStepDefaultPot 0 := by
  rw [twoStepDefaultPot_def, transferC_twoStepWell_zero (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  exact twoStepDefault_bounds.1

/-- For the default benchmark `(5.5, 2.3, 0.75, 1.30)`, the diagonal zero-energy transfer-matrix
entries are unequal (`A₀ ≠ D₀`), confirming genuine asymmetry. -/
theorem twoStepDefault_transferA_ne_transferD :
    transferA (0.75 + 1.30) twoStepDefaultPot 0 ≠
      transferD (0.75 + 1.30) twoStepDefaultPot 0 := by
  rw [twoStepDefaultPot_def, transferA_twoStepWell_zero (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), transferD_twoStepWell_zero (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  exact twoStepDefault_bounds.2.1

/-- Rigorous evaluation of the exact threshold coefficient `C_thr = -ℓ_thr` for the default
benchmark to within `10⁻⁴` of `-0.792222`. -/
theorem twoStepDefault_thresholdCoeff_approx :
    |-thrLength (0.75 + 1.30) twoStepDefaultPot - (-0.792222)| < 1e-4 := by
  rw [twoStepDefaultPot_def, twoStepWell_thrLength_eq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  simpa only [neg_div, neg_neg] using twoStepDefault_bounds.2.2

/-- Compatibility of the exact threshold coefficient `-ℓ_thr` with the paper's finite-window
numerical fit `C_thr^{fit} = -0.783184` to within `0.01`. -/
theorem twoStepDefault_fitCoeff_approx :
    |-thrLength (0.75 + 1.30) twoStepDefaultPot - twoStepDefaultFitCoeff| < 1e-2 := by
  have h1 := twoStepDefault_thresholdCoeff_approx
  rw [twoStepDefaultFitCoeff_def]
  have h2 : |(-0.792222 : ℝ) - (-0.783184)| = 0.009038 := by norm_num
  have htri : |-thrLength (0.75 + 1.30) twoStepDefaultPot - (-0.783184)| ≤
      |-thrLength (0.75 + 1.30) twoStepDefaultPot - (-0.792222)| +
        |(-0.792222 : ℝ) - (-0.783184)| := abs_sub_le _ _ _
  linarith

/-- Generic threshold-subtracted Peres clock law `τ_sub(E) = O(√E)` as `E → 0⁺` for the default
benchmark `(5.5, 2.3, 0.75, 1.30)`. -/
theorem twoStepDefault_subPeresClock_isBigO_sqrt :
    subPeresClock (0.75 + 1.30) twoStepDefaultPot =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  rw [twoStepDefaultPot_def]
  exact twoStepWell_subPeresClock_isBigO_sqrt (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) twoStepDefault_bounds.1.ne'

/-- Vanishing `τ_sub(E) → 0` as `E → 0⁺` for the default benchmark `(5.5, 2.3, 0.75, 1.30)`. -/
theorem twoStepDefault_tendsto_subPeresClock :
    Tendsto (subPeresClock (0.75 + 1.30) twoStepDefaultPot) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  rw [twoStepDefaultPot_def]
  exact twoStepWell_tendsto_subPeresClock (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) twoStepDefault_bounds.1.ne'

/-- Exact flux conservation `|t(k)|² + |r(k)|² = 1` for the default benchmark at every
nonzero wavenumber `k ≠ 0`. -/
theorem twoStepDefault_flux_conservation {k : ℝ} (hk : k ≠ 0) :
    ‖transAmp (0.75 + 1.30) twoStepDefaultPot k‖ ^ 2 +
      ‖reflAmp (0.75 + 1.30) twoStepDefaultPot k‖ ^ 2 = 1 := by
  rw [twoStepDefaultPot_def]
  exact twoStepWell_flux_conservation (by norm_num) (by norm_num) hk

end

end Papers.arxiv_2606_02718
