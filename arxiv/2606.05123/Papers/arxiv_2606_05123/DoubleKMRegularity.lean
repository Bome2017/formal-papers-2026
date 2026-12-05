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

public import Papers.arxiv_2606_05123.DoubleKMBilinear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Double Kuznetsov–Ma Breather Regularity (`Sec. 2.4`, Fig. 5)

This module proves general time-independent (`k₀ = 0`) regularity criteria for the fourth-order
Hirota double Kuznetsov–Ma breather (`doubleKMF`, `doubleKMSol`) and certifies global lattice
regularity `IsDefocusingAL` as well as continuous singular-curve confinement for the concrete
parameter set of Figure 5 (`arXiv:2606.05123v1`, Section 2.4) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.doubleKMFCont`: continuous spatial extension of `doubleKMF`.
* `Papers.arxiv_2606_05123.doubleKMF_pos_of_small_exp`,
  `doubleKMF_pos_le_of_small_exp`: small-amplitude positivity and leftward lattice monotonicity.
* `Papers.arxiv_2606_05123.doubleKMF_neg_of_band_bound`: interior-site strict negativity via the
  complex interference amplitude `E₁ e^{i θ₁} + E₂ e^{i θ₂}`.
* `Papers.arxiv_2606_05123.doubleKMF_pos_of_large_exp`,
  `doubleKMF_pos_ge_of_large_exp`: large-amplitude fourth-order-dominant positivity and rightward
  lattice monotonicity.
* `Papers.arxiv_2606_05123.isDefocusingAL_doubleKMSol_of_bounds`: global lattice regularity from
  piecewise sign separation.
* `Papers.arxiv_2606_05123.fig5_exp_31_40_bounds`, `fig5_exp_63_80_bounds`,
  `fig5_exp_1_20_bounds`, `fig5_kmDelta_bounds`, `fig5_coeff_bounds`,
  `fig5_doubleKMF_pos_le_zero`, `fig5_doubleKMF_neg_one`, `fig5_doubleKMF_neg_two`,
  `fig5_doubleKMF_neg_three`, `fig5_doubleKMF_neg_four`, `fig5_doubleKMF_pos_ge_five`,
  `isDefocusingAL_doubleKMSol_fig5`, `fig5_singular_curve_confinement`: rigorous Figure 5
  parameter enclosures, global Ablowitz–Ladik regularity, and confinement of both singular curves
  to `(0, 1)` and `(4, 5)` for all `t : ℝ`.

## Source correspondence

* `paper.tex:819-827` (`\label{e:2KM}`, Fig. 5): `doubleKMF_pos_of_small_exp`,
  `doubleKMF_neg_of_band_bound`, `doubleKMF_pos_of_large_exp`,
  `isDefocusingAL_doubleKMSol_of_bounds`, `isDefocusingAL_doubleKMSol_fig5`,
  `fig5_singular_curve_confinement`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex

/-! ### Section 1: General two-breather stationary regularity bounds (`k₀ = 0`) -/

/-- Continuous spatial extension of the fourth-order Hirota denominator `doubleKMF` obtained by
replacing the discrete lattice index `(n : ℝ)` with a real coordinate `x : ℝ`. -/
noncomputable def doubleKMFCont (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε x t : ℝ) : ℝ :=
  1 + ε * (2 * Real.exp (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) *
        Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) +
      2 * Real.exp (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t) *
        Real.cos (kmSigmaI ρ k₀ k₂ * (t - t₂))) +
    ε ^ 2 * (doubleKMA11 ρ k₁ * Real.exp (2 * (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t)) +
      doubleKMA22 ρ k₂ * Real.exp (2 * (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) +
      2 * doubleKMA12 ρ k₁ k₂ *
        Real.exp ((k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
          (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
        Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) + kmSigmaI ρ k₀ k₂ * (t - t₂)) +
      2 * doubleKMA21 ρ k₁ k₂ *
        Real.exp ((k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
          (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
        Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) - kmSigmaI ρ k₀ k₂ * (t - t₂))) +
    ε ^ 3 * (2 * (doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) *
        Real.exp (2 * (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
          (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
        Real.cos (kmSigmaI ρ k₀ k₂ * (t - t₂)) +
      2 * (doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) *
        Real.exp ((k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
          2 * (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
        Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁))) +
    ε ^ 4 * (doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ *
      doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 *
      Real.exp (2 * (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
        2 * (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)))

theorem doubleKMFCont_def :
    doubleKMFCont = fun (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε x t : ℝ) ↦
      1 + ε * (2 * Real.exp (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) *
            Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) +
          2 * Real.exp (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t) *
            Real.cos (kmSigmaI ρ k₀ k₂ * (t - t₂))) +
        ε ^ 2 * (doubleKMA11 ρ k₁ * Real.exp (2 * (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t)) +
          doubleKMA22 ρ k₂ * Real.exp (2 * (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) +
          2 * doubleKMA12 ρ k₁ k₂ *
            Real.exp ((k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
              (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
            Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) + kmSigmaI ρ k₀ k₂ * (t - t₂)) +
          2 * doubleKMA21 ρ k₁ k₂ *
            Real.exp ((k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
              (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
            Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) - kmSigmaI ρ k₀ k₂ * (t - t₂))) +
        ε ^ 3 * (2 * (doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) *
            Real.exp (2 * (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
              (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
            Real.cos (kmSigmaI ρ k₀ k₂ * (t - t₂)) +
          2 * (doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) *
            Real.exp ((k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
              2 * (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
            Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁))) +
        ε ^ 4 * (doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ *
          doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 *
          Real.exp (2 * (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
            2 * (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t))) := by rfl

@[simp] theorem doubleKMFCont_apply (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε x t : ℝ) :
    doubleKMFCont ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε x t =
      1 + ε * (2 * Real.exp (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) *
            Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁)) +
          2 * Real.exp (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t) *
            Real.cos (kmSigmaI ρ k₀ k₂ * (t - t₂))) +
        ε ^ 2 * (doubleKMA11 ρ k₁ * Real.exp (2 * (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t)) +
          doubleKMA22 ρ k₂ * Real.exp (2 * (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) +
          2 * doubleKMA12 ρ k₁ k₂ *
            Real.exp ((k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
              (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
            Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) + kmSigmaI ρ k₀ k₂ * (t - t₂)) +
          2 * doubleKMA21 ρ k₁ k₂ *
            Real.exp ((k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
              (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
            Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) - kmSigmaI ρ k₀ k₂ * (t - t₂))) +
        ε ^ 3 * (2 * (doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) *
            Real.exp (2 * (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
              (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
            Real.cos (kmSigmaI ρ k₀ k₂ * (t - t₂)) +
          2 * (doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) *
            Real.exp ((k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
              2 * (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t)) *
            Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁))) +
        ε ^ 4 * (doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ *
          doubleKMA12 ρ k₁ k₂ ^ 2 * doubleKMA21 ρ k₁ k₂ ^ 2 *
          Real.exp (2 * (k₁ * (x - n₁) - kmSigmaR ρ k₀ k₁ * t) +
            2 * (k₂ * (x - n₂) - kmSigmaR ρ k₀ k₂ * t))) := by rfl

/-- Specialization of `doubleKMFCont` at integer lattice sites `(n : ℝ)` recovers `doubleKMF`. -/
theorem doubleKMFCont_intCast (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    doubleKMFCont ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε (n : ℝ) t =
      doubleKMF ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε n t := by
  simp only [doubleKMFCont_apply, doubleKMF_apply, doubleKMF1_apply, doubleKMF2_apply,
    doubleKMF3_apply, doubleKMF4_apply]

/-- Continuity of `doubleKMFCont` in the spatial coordinate `x`. -/
theorem continuous_doubleKMFCont (ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε t : ℝ) :
    Continuous (fun x : ℝ ↦ doubleKMFCont ρ k₀ k₁ k₂ n₁ t₁ n₂ t₂ ε x t) := by
  simp only [doubleKMFCont_apply]
  fun_prop

private lemma kmSigmaR_zero (ρ k : ℝ) : kmSigmaR ρ 0 k = 0 := by
  simp [kmSigmaR_apply]

/-- Expanded representation of `doubleKMF` at `k₀ = 0` in terms of the time-independent modal
amplitudes `E₁ = ε exp(k₁(n - n₁))` and `E₂ = ε exp(k₂(n - n₂))`. -/
theorem doubleKMF_zero_eq (ρ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let E₁ := ε * Real.exp (k₁ * ((n : ℝ) - n₁))
    let E₂ := ε * Real.exp (k₂ * ((n : ℝ) - n₂))
    let θ₁ := kmSigmaI ρ 0 k₁ * (t - t₁)
    let θ₂ := kmSigmaI ρ 0 k₂ * (t - t₂)
    let a₁₁ := doubleKMA11 ρ k₁
    let a₂₂ := doubleKMA22 ρ k₂
    let a₁₂ := doubleKMA12 ρ k₁ k₂
    let a₂₁ := doubleKMA21 ρ k₁ k₂
    doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t =
      1 + (2 * E₁ * Real.cos θ₁ + 2 * E₂ * Real.cos θ₂) +
        a₁₁ * E₁ ^ 2 + a₂₂ * E₂ ^ 2 +
        2 * a₁₂ * E₁ * E₂ * Real.cos (θ₁ + θ₂) +
        2 * a₂₁ * E₁ * E₂ * Real.cos (θ₁ - θ₂) +
        2 * (a₁₁ * a₁₂ * a₂₁) * E₁ ^ 2 * E₂ * Real.cos θ₂ +
        2 * (a₂₂ * a₁₂ * a₂₁) * E₁ * E₂ ^ 2 * Real.cos θ₁ +
        a₁₁ * a₂₂ * (a₁₂ * a₂₁) ^ 2 * E₁ ^ 2 * E₂ ^ 2 := by
  dsimp only
  simp only [doubleKMF_apply, doubleKMF1_apply, doubleKMF2_apply, doubleKMF3_apply,
    doubleKMF4_apply, kmSigmaR_zero, zero_mul, sub_zero]
  set x₁ := k₁ * ((n : ℝ) - n₁); set x₂ := k₂ * ((n : ℝ) - n₂)
  have h2x₁ : Real.exp (2 * x₁) = Real.exp x₁ ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2x₂ : Real.exp (2 * x₂) = Real.exp x₂ ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hx₁₂ : Real.exp (x₁ + x₂) = Real.exp x₁ * Real.exp x₂ := Real.exp_add _ _
  have hx₂₁ : Real.exp (2 * x₁ + x₂) = Real.exp x₁ ^ 2 * Real.exp x₂ := by
    rw [Real.exp_add, h2x₁]
  have hx₁₂₂ : Real.exp (x₁ + 2 * x₂) = Real.exp x₁ * Real.exp x₂ ^ 2 := by
    rw [Real.exp_add, h2x₂]
  have hx₂₂ : Real.exp (2 * x₁ + 2 * x₂) = Real.exp x₁ ^ 2 * Real.exp x₂ ^ 2 := by
    rw [Real.exp_add, h2x₁, h2x₂]
  rw [h2x₁, h2x₂, hx₁₂, hx₂₁, hx₁₂₂, hx₂₂]
  ring

private lemma abs_mul_cos_le (a c : ℝ) : |a * Real.cos c| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one c)

private lemma neg_abs_mul_cos_le (a c : ℝ) : -|a| ≤ a * Real.cos c := by
  have h := neg_abs_le (a * Real.cos c)
  have hb := abs_mul_cos_le a c
  linarith

private lemma doubleKMF_zero_lower_bound (ρ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let A₁ := |ε| * Real.exp (k₁ * ((n : ℝ) - n₁))
    let A₂ := |ε| * Real.exp (k₂ * ((n : ℝ) - n₂))
    let a₁₁ := doubleKMA11 ρ k₁
    let a₂₂ := doubleKMA22 ρ k₂
    let a₁₂ := doubleKMA12 ρ k₁ k₂
    let a₂₁ := doubleKMA21 ρ k₁ k₂
    1 - (2 * A₁ + 2 * A₂ + |a₁₁| * A₁ ^ 2 + |a₂₂| * A₂ ^ 2 +
          2 * |a₁₂| * A₁ * A₂ + 2 * |a₂₁| * A₁ * A₂ +
          2 * |a₁₁ * a₁₂ * a₂₁| * A₁ ^ 2 * A₂ +
          2 * |a₂₂ * a₁₂ * a₂₁| * A₁ * A₂ ^ 2) +
        a₁₁ * a₂₂ * (a₁₂ * a₂₁) ^ 2 * A₁ ^ 2 * A₂ ^ 2 ≤
      doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t := by
  dsimp only
  rw [doubleKMF_zero_eq]
  set E₁ := ε * Real.exp (k₁ * ((n : ℝ) - n₁))
  set E₂ := ε * Real.exp (k₂ * ((n : ℝ) - n₂))
  set A₁ := |ε| * Real.exp (k₁ * ((n : ℝ) - n₁))
  set A₂ := |ε| * Real.exp (k₂ * ((n : ℝ) - n₂))
  set θ₁ := kmSigmaI ρ 0 k₁ * (t - t₁)
  set θ₂ := kmSigmaI ρ 0 k₂ * (t - t₂)
  set a₁₁ := doubleKMA11 ρ k₁; set a₂₂ := doubleKMA22 ρ k₂
  set a₁₂ := doubleKMA12 ρ k₁ k₂; set a₂₁ := doubleKMA21 ρ k₁ k₂
  have hA₁ : |E₁| = A₁ := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hA₂ : |E₂| = A₂ := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := neg_abs_mul_cos_le (2 * E₁) θ₁
  rw [abs_mul, abs_two, hA₁] at h1
  have h2 := neg_abs_mul_cos_le (2 * E₂) θ₂
  rw [abs_mul, abs_two, hA₂] at h2
  have h3 : -(|a₁₁| * A₁ ^ 2) ≤ a₁₁ * E₁ ^ 2 := by
    have h := neg_abs_le (a₁₁ * E₁ ^ 2); rwa [abs_mul, abs_pow, hA₁] at h
  have h4 : -(|a₂₂| * A₂ ^ 2) ≤ a₂₂ * E₂ ^ 2 := by
    have h := neg_abs_le (a₂₂ * E₂ ^ 2); rwa [abs_mul, abs_pow, hA₂] at h
  have h5 := neg_abs_mul_cos_le (2 * a₁₂ * E₁ * E₂) (θ₁ + θ₂)
  simp only [abs_mul, abs_two, hA₁, hA₂] at h5
  have h6 := neg_abs_mul_cos_le (2 * a₂₁ * E₁ * E₂) (θ₁ - θ₂)
  simp only [abs_mul, abs_two, hA₁, hA₂] at h6
  have h7 := neg_abs_mul_cos_le (2 * (a₁₁ * a₁₂ * a₂₁) * E₁ ^ 2 * E₂) θ₂
  simp only [abs_mul, abs_pow, abs_two, hA₁, hA₂] at h7
  rw [← abs_mul a₁₁ a₁₂, ← abs_mul (a₁₁ * a₁₂) a₂₁] at h7
  have h8 := neg_abs_mul_cos_le (2 * (a₂₂ * a₁₂ * a₂₁) * E₁ * E₂ ^ 2) θ₁
  simp only [abs_mul, abs_pow, abs_two, hA₁, hA₂] at h8
  rw [← abs_mul a₂₂ a₁₂, ← abs_mul (a₂₂ * a₁₂) a₂₁] at h8
  have h9 : a₁₁ * a₂₂ * (a₁₂ * a₂₁) ^ 2 * E₁ ^ 2 * E₂ ^ 2 =
      a₁₁ * a₂₂ * (a₁₂ * a₂₁) ^ 2 * A₁ ^ 2 * A₂ ^ 2 := by
    rw [mul_assoc (a₁₁ * a₂₂ * (a₁₂ * a₂₁) ^ 2), ← sq_abs E₁, ← sq_abs E₂, hA₁, hA₂]; ring
  linarith

/-- Small-amplitude positivity lemma at `k₀ = 0`: whenever the `O(E₁, E₂)` through
`O(E₁² E₂, E₁ E₂²)` envelope sum is strictly less than `1` and `1 < kmDelta ρ k₁, kmDelta ρ k₂`,
the denominator `doubleKMF` is strictly positive for all `t : ℝ`. -/
theorem doubleKMF_pos_of_small_exp {ρ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ} {n : ℤ} (t : ℝ)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂)
    (hsmall :
      let E₁ := |ε| * Real.exp (k₁ * ((n : ℝ) - n₁))
      let E₂ := |ε| * Real.exp (k₂ * ((n : ℝ) - n₂))
      let a₁₁ := doubleKMA11 ρ k₁
      let a₂₂ := doubleKMA22 ρ k₂
      let a₁₂ := doubleKMA12 ρ k₁ k₂
      let a₂₁ := doubleKMA21 ρ k₁ k₂
      2 * E₁ + 2 * E₂ + |a₁₁| * E₁ ^ 2 + |a₂₂| * E₂ ^ 2 +
        2 * |a₁₂| * E₁ * E₂ + 2 * |a₂₁| * E₁ * E₂ +
        2 * |a₁₁ * a₁₂ * a₂₁| * E₁ ^ 2 * E₂ + 2 * |a₂₂ * a₁₂ * a₂₁| * E₁ * E₂ ^ 2 < 1) :
    0 < doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t := by
  have hlb := doubleKMF_zero_lower_bound ρ k₁ k₂ n₁ t₁ n₂ t₂ ε n t
  dsimp only at hlb hsmall
  have hprod : 0 ≤ doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ :=
    mul_nonneg_of_nonpos_of_nonpos (doubleKMA11_neg hδ₁).le (doubleKMA22_neg hδ₂).le
  have h9 : 0 ≤ doubleKMA11 ρ k₁ * doubleKMA22 ρ k₂ *
      (doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂) ^ 2 *
      (|ε| * Real.exp (k₁ * ((n : ℝ) - n₁))) ^ 2 *
      (|ε| * Real.exp (k₂ * ((n : ℝ) - n₂))) ^ 2 := by positivity
  linarith

/-- Leftward lattice monotonicity for the small-amplitude criterion: if `0 < k₁, 0 < k₂` and the
small-amplitude envelope bound holds at site `m : ℤ`, then `0 < doubleKMF` holds for all `n ≤ m`
and all `t : ℝ`. -/
theorem doubleKMF_pos_le_of_small_exp {ρ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ} {m : ℤ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂)
    (hsmall :
      let E₁ := |ε| * Real.exp (k₁ * ((m : ℝ) - n₁))
      let E₂ := |ε| * Real.exp (k₂ * ((m : ℝ) - n₂))
      let a₁₁ := doubleKMA11 ρ k₁
      let a₂₂ := doubleKMA22 ρ k₂
      let a₁₂ := doubleKMA12 ρ k₁ k₂
      let a₂₁ := doubleKMA21 ρ k₁ k₂
      2 * E₁ + 2 * E₂ + |a₁₁| * E₁ ^ 2 + |a₂₂| * E₂ ^ 2 +
        2 * |a₁₂| * E₁ * E₂ + 2 * |a₂₁| * E₁ * E₂ +
        2 * |a₁₁ * a₁₂ * a₂₁| * E₁ ^ 2 * E₂ + 2 * |a₂₂ * a₁₂ * a₂₁| * E₁ * E₂ ^ 2 < 1)
    {n : ℤ} (hnm : n ≤ m) (t : ℝ) :
    0 < doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t := by
  dsimp only at hsmall
  have hm_cast : (n : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hnm
  set En₁ := |ε| * Real.exp (k₁ * ((n : ℝ) - n₁))
  set En₂ := |ε| * Real.exp (k₂ * ((n : ℝ) - n₂))
  set Em₁ := |ε| * Real.exp (k₁ * ((m : ℝ) - n₁))
  set Em₂ := |ε| * Real.exp (k₂ * ((m : ℝ) - n₂))
  have hE1 : En₁ ≤ Em₁ := by dsimp only [En₁, Em₁]; gcongr
  have hE2 : En₂ ≤ Em₂ := by dsimp only [En₂, Em₂]; gcongr
  have hE1_nn : 0 ≤ En₁ := by positivity
  have hE2_nn : 0 ≤ En₂ := by positivity
  refine doubleKMF_pos_of_small_exp t hδ₁ hδ₂ ?_
  dsimp only
  have hmono :
      2 * En₁ + 2 * En₂ + |doubleKMA11 ρ k₁| * En₁ ^ 2 + |doubleKMA22 ρ k₂| * En₂ ^ 2 +
          2 * |doubleKMA12 ρ k₁ k₂| * En₁ * En₂ + 2 * |doubleKMA21 ρ k₁ k₂| * En₁ * En₂ +
          2 * |doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂| * En₁ ^ 2 * En₂ +
          2 * |doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂| * En₁ * En₂ ^ 2 ≤
        2 * Em₁ + 2 * Em₂ + |doubleKMA11 ρ k₁| * Em₁ ^ 2 + |doubleKMA22 ρ k₂| * Em₂ ^ 2 +
          2 * |doubleKMA12 ρ k₁ k₂| * Em₁ * Em₂ + 2 * |doubleKMA21 ρ k₁ k₂| * Em₁ * Em₂ +
          2 * |doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂| * Em₁ ^ 2 * Em₂ +
          2 * |doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂| *
            Em₁ * Em₂ ^ 2 := by gcongr
  exact lt_of_le_of_lt hmono hsmall

private lemma norm_exp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (-I * (θ : ℂ))‖ = 1 := by
  have h : -I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_ofReal_re_im (θ : ℝ) :
    (Complex.exp (I * (θ : ℂ))).re = Real.cos θ ∧
      (Complex.exp (I * (θ : ℂ))).im = Real.sin θ := by
  simp [Complex.exp_re, Complex.exp_im]

private lemma two_mul_cos_add_two_mul_cos_le (E₁ E₂ θ₁ θ₂ : ℝ) :
    let S : ℂ := (E₁ : ℂ) * Complex.exp (I * (θ₁ : ℂ)) + (E₂ : ℂ) * Complex.exp (I * (θ₂ : ℂ))
    2 * E₁ * Real.cos θ₁ + 2 * E₂ * Real.cos θ₂ ≤ 2 * ‖S‖ := by
  intro S
  have h1 := exp_I_mul_ofReal_re_im θ₁
  have h2 := exp_I_mul_ofReal_re_im θ₂
  have hre : S.re = E₁ * Real.cos θ₁ + E₂ * Real.cos θ₂ := by
    simp only [S, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, h1.1, h2.1]
  linarith [Complex.re_le_norm S]

private lemma norm_sq_phase_sum (E₁ E₂ θ₁ θ₂ : ℝ) :
    let S : ℂ := (E₁ : ℂ) * Complex.exp (I * (θ₁ : ℂ)) + (E₂ : ℂ) * Complex.exp (I * (θ₂ : ℂ))
    E₁ ^ 2 + E₂ ^ 2 + 2 * E₁ * E₂ * Real.cos (θ₁ - θ₂) = ‖S‖ ^ 2 := by
  intro S
  have h1 := exp_I_mul_ofReal_re_im θ₁
  have h2 := exp_I_mul_ofReal_re_im θ₂
  have hre : S.re = E₁ * Real.cos θ₁ + E₂ * Real.cos θ₂ := by
    simp only [S, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, h1.1, h2.1]
  have him : S.im = E₁ * Real.sin θ₁ + E₂ * Real.sin θ₂ := by
    simp only [S, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, h1.2, h2.2]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hre, him, Real.cos_sub]
  linear_combination -(E₁ ^ 2) * Real.sin_sq_add_cos_sq θ₁ -
    E₂ ^ 2 * Real.sin_sq_add_cos_sq θ₂

private lemma weighted_cos_sum_le (a₁₁ a₂₂ E₁ E₂ θ₁ θ₂ : ℝ) (hE₂ : 0 ≤ E₂) :
    let S : ℂ := (E₁ : ℂ) * Complex.exp (I * (θ₁ : ℂ)) + (E₂ : ℂ) * Complex.exp (I * (θ₂ : ℂ))
    a₁₁ * E₁ * Real.cos θ₂ + a₂₂ * E₂ * Real.cos θ₁ ≤ |a₁₁| * ‖S‖ + |a₂₂ - a₁₁| * E₂ := by
  intro S
  let Z : ℂ := (a₁₁ : ℂ) * S * Complex.exp (-I * ((θ₁ + θ₂ : ℝ) : ℂ)) +
    ((a₂₂ - a₁₁ : ℝ) : ℂ) * (E₂ : ℂ) * Complex.exp (-I * (θ₁ : ℂ))
  have hZ_eq : Z = ((a₁₁ * E₁ : ℝ) : ℂ) * Complex.exp (-I * (θ₂ : ℂ)) +
      ((a₂₂ * E₂ : ℝ) : ℂ) * Complex.exp (-I * (θ₁ : ℂ)) := by
    have he1 : Complex.exp (I * (θ₁ : ℂ)) * Complex.exp (-I * ((θ₁ + θ₂ : ℝ) : ℂ)) =
        Complex.exp (-I * (θ₂ : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (I * (θ₂ : ℂ)) * Complex.exp (-I * ((θ₁ + θ₂ : ℝ) : ℂ)) =
        Complex.exp (-I * (θ₁ : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [Z, S]
    calc (a₁₁ : ℂ) * ((E₁ : ℂ) * Complex.exp (I * (θ₁ : ℂ)) +
            (E₂ : ℂ) * Complex.exp (I * (θ₂ : ℂ))) * Complex.exp (-I * ((θ₁ + θ₂ : ℝ) : ℂ)) +
          ((a₂₂ - a₁₁ : ℝ) : ℂ) * (E₂ : ℂ) * Complex.exp (-I * (θ₁ : ℂ))
        = (a₁₁ : ℂ) * (E₁ : ℂ) *
            (Complex.exp (I * (θ₁ : ℂ)) * Complex.exp (-I * ((θ₁ + θ₂ : ℝ) : ℂ))) +
          (a₁₁ : ℂ) * (E₂ : ℂ) *
            (Complex.exp (I * (θ₂ : ℂ)) * Complex.exp (-I * ((θ₁ + θ₂ : ℝ) : ℂ))) +
          ((a₂₂ : ℂ) - (a₁₁ : ℂ)) * (E₂ : ℂ) * Complex.exp (-I * (θ₁ : ℂ)) := by
          push_cast; ring
      _ = _ := by rw [he1, he2]; push_cast; ring
  have hZ_re : Z.re = a₁₁ * E₁ * Real.cos θ₂ + a₂₂ * E₂ * Real.cos θ₁ := by
    rw [hZ_eq]
    have hre1 : (Complex.exp (-I * (θ₂ : ℂ))).re = Real.cos θ₂ := by
      simpa [Real.cos_neg] using (exp_I_mul_ofReal_re_im (-θ₂)).1
    have hre2 : (Complex.exp (-I * (θ₁ : ℂ))).re = Real.cos θ₁ := by
      simpa [Real.cos_neg] using (exp_I_mul_ofReal_re_im (-θ₁)).1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hre1, hre2]
  have hZ_norm : ‖Z‖ ≤ |a₁₁| * ‖S‖ + |a₂₂ - a₁₁| * E₂ := by
    calc ‖Z‖ ≤ ‖(a₁₁ : ℂ) * S * Complex.exp (-I * ((θ₁ + θ₂ : ℝ) : ℂ))‖ +
          ‖((a₂₂ - a₁₁ : ℝ) : ℂ) * (E₂ : ℂ) * Complex.exp (-I * (θ₁ : ℂ))‖ := norm_add_le _ _
      _ = |a₁₁| * ‖S‖ + |a₂₂ - a₁₁| * E₂ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_exp_neg_I_mul_ofReal, mul_one, abs_of_nonneg hE₂]
  exact hZ_re ▸ (Complex.re_le_norm Z).trans hZ_norm

private lemma abs_sub_le_norm_phase_sum {E₁ E₂ : ℝ} (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (θ₁ θ₂ : ℝ) :
    |E₁ - E₂| ≤
      ‖(E₁ : ℂ) * Complex.exp (I * (θ₁ : ℂ)) + (E₂ : ℂ) * Complex.exp (I * (θ₂ : ℂ))‖ := by
  have hn1 : ‖(E₁ : ℂ) * Complex.exp (I * (θ₁ : ℂ))‖ = E₁ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE₁,
      norm_exp_I_mul_ofReal, mul_one]
  have hn2 : ‖-((E₂ : ℂ) * Complex.exp (I * (θ₂ : ℂ)))‖ = E₂ := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE₂,
      norm_exp_I_mul_ofReal, mul_one]
  have h := abs_norm_sub_norm_le ((E₁ : ℂ) * Complex.exp (I * (θ₁ : ℂ)))
    (-((E₂ : ℂ) * Complex.exp (I * (θ₂ : ℂ))))
  rwa [hn1, hn2, sub_neg_eq_add] at h

/-- Interior-site strict negativity lemma at `k₀ = 0` via the complex interference amplitude
`S = E₁ e^{i θ₁} + E₂ e^{i θ₂}` and quadratic envelope monotonicity above `smin = |E₁ - E₂|`. -/
theorem doubleKMF_neg_of_band_bound {ρ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ} {n : ℤ} (t : ℝ)
    (hε : 0 ≤ ε)
    (ha₁₂₂₁ : 0 ≤ doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂)
    (ha₂₁ : doubleKMA21 ρ k₁ k₂ < 0)
    (hbq :
      let E₁ := ε * Real.exp (k₁ * ((n : ℝ) - n₁))
      let E₂ := ε * Real.exp (k₂ * ((n : ℝ) - n₂))
      let a₁₁ := doubleKMA11 ρ k₁
      let a₁₂ := doubleKMA12 ρ k₁ k₂
      let a₂₁ := doubleKMA21 ρ k₁ k₂
      let smin := |E₁ - E₂|
      let b_q := 2 + 2 * (a₁₂ * a₂₁) * E₁ * E₂ * |a₁₁|
      b_q ≤ 2 * |a₂₁| * smin)
    (hlt :
      let E₁ := ε * Real.exp (k₁ * ((n : ℝ) - n₁))
      let E₂ := ε * Real.exp (k₂ * ((n : ℝ) - n₂))
      let a₁₁ := doubleKMA11 ρ k₁
      let a₂₂ := doubleKMA22 ρ k₂
      let a₁₂ := doubleKMA12 ρ k₁ k₂
      let a₂₁ := doubleKMA21 ρ k₁ k₂
      let smin := |E₁ - E₂|
      let b_q := 2 + 2 * (a₁₂ * a₂₁) * E₁ * E₂ * |a₁₁|
      let rem := (a₁₁ - a₂₁) * E₁ ^ 2 + (a₂₂ - a₂₁) * E₂ ^ 2 + 2 * |a₁₂| * E₁ * E₂ +
        2 * (a₁₂ * a₂₁) * E₁ * E₂ * |a₂₂ - a₁₁| * E₂ +
        a₁₁ * a₂₂ * (a₁₂ * a₂₁) ^ 2 * E₁ ^ 2 * E₂ ^ 2
      1 + b_q * smin + a₂₁ * smin ^ 2 + rem < 0) :
    doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t < 0 := by
  dsimp only at hbq hlt
  rw [doubleKMF_zero_eq]
  set E₁ := ε * Real.exp (k₁ * ((n : ℝ) - n₁))
  set E₂ := ε * Real.exp (k₂ * ((n : ℝ) - n₂))
  set θ₁ := kmSigmaI ρ 0 k₁ * (t - t₁)
  set θ₂ := kmSigmaI ρ 0 k₂ * (t - t₂)
  set a₁₁ := doubleKMA11 ρ k₁; set a₂₂ := doubleKMA22 ρ k₂
  set a₁₂ := doubleKMA12 ρ k₁ k₂; set a₂₁ := doubleKMA21 ρ k₁ k₂
  set S : ℂ := (E₁ : ℂ) * Complex.exp (I * (θ₁ : ℂ)) + (E₂ : ℂ) * Complex.exp (I * (θ₂ : ℂ))
  set smin := |E₁ - E₂|
  set b_q := 2 + 2 * (a₁₂ * a₂₁) * E₁ * E₂ * |a₁₁|
  have hE₁ : 0 ≤ E₁ := mul_nonneg hε (Real.exp_pos _).le
  have hE₂ : 0 ≤ E₂ := mul_nonneg hε (Real.exp_pos _).le
  have hS_lin := two_mul_cos_add_two_mul_cos_le E₁ E₂ θ₁ θ₂
  have hS_sq := norm_sq_phase_sum E₁ E₂ θ₁ θ₂
  have hcos12 : 2 * a₁₂ * E₁ * E₂ * Real.cos (θ₁ + θ₂) ≤ 2 * |a₁₂| * E₁ * E₂ := by
    have h := le_abs_self (2 * a₁₂ * E₁ * E₂ * Real.cos (θ₁ + θ₂))
    have hb : |2 * a₁₂ * E₁ * E₂ * Real.cos (θ₁ + θ₂)| ≤ 2 * |a₁₂| * E₁ * E₂ := by
      calc |2 * a₁₂ * E₁ * E₂ * Real.cos (θ₁ + θ₂)| ≤ |2 * a₁₂ * E₁ * E₂| := abs_mul_cos_le _ _
        _ = 2 * |a₁₂| * E₁ * E₂ := by
          simp only [abs_mul, abs_two, abs_of_nonneg hE₁, abs_of_nonneg hE₂]
    linarith
  have hcos3 := weighted_cos_sum_le a₁₁ a₂₂ E₁ E₂ θ₁ θ₂ hE₂
  have h3_le : 2 * (a₁₁ * a₁₂ * a₂₁) * E₁ ^ 2 * E₂ * Real.cos θ₂ +
      2 * (a₂₂ * a₁₂ * a₂₁) * E₁ * E₂ ^ 2 * Real.cos θ₁ ≤
      2 * (a₁₂ * a₂₁) * E₁ * E₂ * (|a₁₁| * ‖S‖ + |a₂₂ - a₁₁| * E₂) := by
    have hcoeff : 0 ≤ 2 * (a₁₂ * a₂₁) * E₁ * E₂ := by positivity
    calc 2 * (a₁₁ * a₁₂ * a₂₁) * E₁ ^ 2 * E₂ * Real.cos θ₂ +
          2 * (a₂₂ * a₁₂ * a₂₁) * E₁ * E₂ ^ 2 * Real.cos θ₁
        = (2 * (a₁₂ * a₂₁) * E₁ * E₂) * (a₁₁ * E₁ * Real.cos θ₂ + a₂₂ * E₂ * Real.cos θ₁) := by
          ring
      _ ≤ (2 * (a₁₂ * a₂₁) * E₁ * E₂) * (|a₁₁| * ‖S‖ + |a₂₂ - a₁₁| * E₂) :=
          mul_le_mul_of_nonneg_left hcos3 hcoeff
  have ha21_sq : a₁₁ * E₁ ^ 2 + a₂₂ * E₂ ^ 2 + 2 * a₂₁ * E₁ * E₂ * Real.cos (θ₁ - θ₂) =
      a₂₁ * ‖S‖ ^ 2 + (a₁₁ - a₂₁) * E₁ ^ 2 + (a₂₂ - a₂₁) * E₂ ^ 2 := by
    linear_combination a₂₁ * hS_sq
  have hsmin_le : smin ≤ ‖S‖ := abs_sub_le_norm_phase_sum hE₁ hE₂ θ₁ θ₂
  have ha21_abs : |a₂₁| = -a₂₁ := abs_of_neg ha₂₁
  have hquad : b_q * ‖S‖ + a₂₁ * ‖S‖ ^ 2 ≤ b_q * smin + a₂₁ * smin ^ 2 := by
    rw [ha21_abs] at hbq
    have hdiff : 0 ≤ ‖S‖ - smin := sub_nonneg.mpr hsmin_le
    have hpos : 0 ≤ -a₂₁ * (‖S‖ + smin) - b_q := by
      have hsmin_nn : 0 ≤ smin := abs_nonneg _
      nlinarith only [ha₂₁, hsmin_le, hsmin_nn, hbq]
    linarith [mul_nonneg hdiff hpos]
  linarith

/-- Large-amplitude fourth-order-dominant positivity lemma at `k₀ = 0`: whenever `0 < E₁` and
`0 < E₂`, and the reciprocal sum of the `O(E₁, E₂)` through `O(E₁² E₂, E₁ E₂²)` bounds is
strictly below `a₁₁ a₂₂ (a₁₂ a₂₁)²`, `doubleKMF` is strictly positive for all `t : ℝ`. -/
theorem doubleKMF_pos_of_large_exp {ρ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ} {n : ℤ} (t : ℝ)
    (hε : ε ≠ 0)
    (hlarge :
      let E₁ := |ε| * Real.exp (k₁ * ((n : ℝ) - n₁))
      let E₂ := |ε| * Real.exp (k₂ * ((n : ℝ) - n₂))
      let a₁₁ := doubleKMA11 ρ k₁
      let a₂₂ := doubleKMA22 ρ k₂
      let a₁₂ := doubleKMA12 ρ k₁ k₂
      let a₂₁ := doubleKMA21 ρ k₁ k₂
      2 / (E₁ * E₂ ^ 2) + 2 / (E₁ ^ 2 * E₂) + |a₁₁| / E₂ ^ 2 + |a₂₂| / E₁ ^ 2 +
        2 * (|a₁₂| + |a₂₁|) / (E₁ * E₂) + 2 * |a₁₁ * a₁₂ * a₂₁| / E₂ +
        2 * |a₂₂ * a₁₂ * a₂₁| / E₁ < a₁₁ * a₂₂ * (a₁₂ * a₂₁) ^ 2) :
    0 < doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t := by
  have hlb := doubleKMF_zero_lower_bound ρ k₁ k₂ n₁ t₁ n₂ t₂ ε n t
  dsimp only at hlb hlarge
  set A₁ := |ε| * Real.exp (k₁ * ((n : ℝ) - n₁))
  set A₂ := |ε| * Real.exp (k₂ * ((n : ℝ) - n₂))
  set a₁₁ := doubleKMA11 ρ k₁; set a₂₂ := doubleKMA22 ρ k₂
  set a₁₂ := doubleKMA12 ρ k₁ k₂; set a₂₁ := doubleKMA21 ρ k₁ k₂
  have hA₁_pos : 0 < A₁ := mul_pos (abs_pos.mpr hε) (Real.exp_pos _)
  have hA₂_pos : 0 < A₂ := mul_pos (abs_pos.mpr hε) (Real.exp_pos _)
  have hlt := mul_lt_mul_of_pos_right hlarge (by positivity : 0 < A₁ ^ 2 * A₂ ^ 2)
  have hL :
      (2 / (A₁ * A₂ ^ 2) + 2 / (A₁ ^ 2 * A₂) + |a₁₁| / A₂ ^ 2 + |a₂₂| / A₁ ^ 2 +
          2 * (|a₁₂| + |a₂₁|) / (A₁ * A₂) + 2 * |a₁₁ * a₁₂ * a₂₁| / A₂ +
          2 * |a₂₂ * a₁₂ * a₂₁| / A₁) * (A₁ ^ 2 * A₂ ^ 2) =
        2 * A₁ + 2 * A₂ + |a₁₁| * A₁ ^ 2 + |a₂₂| * A₂ ^ 2 +
          2 * |a₁₂| * A₁ * A₂ + 2 * |a₂₁| * A₁ * A₂ +
          2 * |a₁₁ * a₁₂ * a₂₁| * A₁ ^ 2 * A₂ + 2 * |a₂₂ * a₁₂ * a₂₁| * A₁ * A₂ ^ 2 := by
    field_simp [hA₁_pos.ne', hA₂_pos.ne']; ring
  rw [hL] at hlt
  linarith

/-- Rightward lattice monotonicity for the large-amplitude criterion: if `0 < k₁, 0 < k₂`,
`ε ≠ 0`, and the large-amplitude inequality holds at site `m : ℤ`, then `0 < doubleKMF` holds for
all `m ≤ n` and all `t : ℝ`. -/
theorem doubleKMF_pos_ge_of_large_exp {ρ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ} {m : ℤ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hε : ε ≠ 0)
    (hlarge :
      let E₁ := |ε| * Real.exp (k₁ * ((m : ℝ) - n₁))
      let E₂ := |ε| * Real.exp (k₂ * ((m : ℝ) - n₂))
      let a₁₁ := doubleKMA11 ρ k₁
      let a₂₂ := doubleKMA22 ρ k₂
      let a₁₂ := doubleKMA12 ρ k₁ k₂
      let a₂₁ := doubleKMA21 ρ k₁ k₂
      2 / (E₁ * E₂ ^ 2) + 2 / (E₁ ^ 2 * E₂) + |a₁₁| / E₂ ^ 2 + |a₂₂| / E₁ ^ 2 +
        2 * (|a₁₂| + |a₂₁|) / (E₁ * E₂) + 2 * |a₁₁ * a₁₂ * a₂₁| / E₂ +
        2 * |a₂₂ * a₁₂ * a₂₁| / E₁ < a₁₁ * a₂₂ * (a₁₂ * a₂₁) ^ 2)
    {n : ℤ} (hmn : m ≤ n) (t : ℝ) :
    0 < doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t := by
  dsimp only at hlarge
  have hm_cast : (m : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hmn
  set Em₁ := |ε| * Real.exp (k₁ * ((m : ℝ) - n₁))
  set Em₂ := |ε| * Real.exp (k₂ * ((m : ℝ) - n₂))
  set En₁ := |ε| * Real.exp (k₁ * ((n : ℝ) - n₁))
  set En₂ := |ε| * Real.exp (k₂ * ((n : ℝ) - n₂))
  have hEm₁_pos : 0 < Em₁ := mul_pos (abs_pos.mpr hε) (Real.exp_pos _)
  have hEm₂_pos : 0 < Em₂ := mul_pos (abs_pos.mpr hε) (Real.exp_pos _)
  have hE1 : Em₁ ≤ En₁ := by dsimp only [Em₁, En₁]; gcongr
  have hE2 : Em₂ ≤ En₂ := by dsimp only [Em₂, En₂]; gcongr
  refine doubleKMF_pos_of_large_exp t hε ?_
  dsimp only
  have hmono :
      2 / (En₁ * En₂ ^ 2) + 2 / (En₁ ^ 2 * En₂) + |doubleKMA11 ρ k₁| / En₂ ^ 2 +
          |doubleKMA22 ρ k₂| / En₁ ^ 2 +
          2 * (|doubleKMA12 ρ k₁ k₂| + |doubleKMA21 ρ k₁ k₂|) / (En₁ * En₂) +
          2 * |doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂| / En₂ +
          2 * |doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂| / En₁ ≤
        2 / (Em₁ * Em₂ ^ 2) + 2 / (Em₁ ^ 2 * Em₂) + |doubleKMA11 ρ k₁| / Em₂ ^ 2 +
          |doubleKMA22 ρ k₂| / Em₁ ^ 2 +
          2 * (|doubleKMA12 ρ k₁ k₂| + |doubleKMA21 ρ k₁ k₂|) / (Em₁ * Em₂) +
          2 * |doubleKMA11 ρ k₁ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂| / Em₂ +
          2 * |doubleKMA22 ρ k₂ * doubleKMA12 ρ k₁ k₂ * doubleKMA21 ρ k₁ k₂| / Em₁ := by
    gcongr
  exact lt_of_le_of_lt hmono hlarge

/-- Global nonvanishing of `doubleKMF` from sign separation into `n ≤ m₁`, `m₁ < n < m₂`, and
`m₂ ≤ n`. -/
theorem doubleKMF_ne_zero_of_bounds {ρ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ} {m₁ m₂ : ℤ}
    (hle : ∀ n ≤ m₁, ∀ t : ℝ, 0 < doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t)
    (hmid : ∀ n : ℤ, m₁ < n → n < m₂ → ∀ t : ℝ, doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t < 0)
    (hge : ∀ n : ℤ, m₂ ≤ n → ∀ t : ℝ, 0 < doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t)
    (n : ℤ) (t : ℝ) :
    doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t ≠ 0 := by
  rcases le_or_gt n m₁ with h1 | h1
  · exact (hle n h1 t).ne'
  · rcases lt_or_ge n m₂ with h2 | h2
    · exact (hmid n h1 h2 t).ne
    · exact (hge n h2 t).ne'

/-- General global lattice regularity theorem: sign separation into `n ≤ m₁`, `m₁ < n < m₂`, and
`m₂ ≤ n` implies `IsDefocusingAL` globally on `ℤ × ℝ` for `doubleKMSol`. -/
theorem isDefocusingAL_doubleKMSol_of_bounds {ρ k₁ k₂ n₁ t₁ n₂ t₂ ε : ℝ} {m₁ m₂ : ℤ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : 1 < kmDelta ρ k₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hle : ∀ n ≤ m₁, ∀ t : ℝ, 0 < doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t)
    (hmid : ∀ n : ℤ, m₁ < n → n < m₂ → ∀ t : ℝ, doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t < 0)
    (hge : ∀ n : ℤ, m₂ ≤ n → ∀ t : ℝ, 0 < doubleKMF ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε n t) :
    IsDefocusingAL (doubleKMSol ρ 0 k₁ k₂ n₁ t₁ n₂ t₂ ε) := by
  rw [isDefocusingAL_iff]
  intro n t
  have hne := doubleKMF_ne_zero_of_bounds hle hmid hge
  exact isDefocusingALAt_doubleKMSol hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂
    (hne (n - 1) t) (hne n t) (hne (n + 1) t)

/-! ### Section 2: Concrete Figure 5 verification (`paper.tex:821-827`) -/

private lemma exp_bounds_of_taylor {x lo hi : ℝ} {n : ℕ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hn : 0 < n)
    (hlo : lo ≤ ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ))
    (hhi : (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      x ^ n * (n + 1) / (n.factorial * n) ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi :=
  ⟨hlo.trans (Real.sum_le_exp_of_nonneg hx0 n), (Real.exp_bound' hx0 hx1 hn).trans hhi⟩

private lemma fig5_exp_31_40_tight :
    (2170592 : ℝ) / 1000000 ≤ Real.exp (31 / 40) ∧
      Real.exp (31 / 40) ≤ 2170593 / 1000000 := by
  refine exp_bounds_of_taylor (n := 10) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num

/-- Rational Taylor enclosure for `exp (31 / 40)`. -/
theorem fig5_exp_31_40_bounds :
    (2170589 : ℝ) / 1000000 ≤ Real.exp (31 / 40) ∧
      Real.exp (31 / 40) ≤ 2170595 / 1000000 := by
  rcases fig5_exp_31_40_tight with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

private lemma fig5_exp_63_80_tight :
    (2197894 : ℝ) / 1000000 ≤ Real.exp (63 / 80) ∧
      Real.exp (63 / 80) ≤ 2197895 / 1000000 := by
  refine exp_bounds_of_taylor (n := 10) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num

/-- Rational Taylor enclosure for `exp (63 / 80)`. -/
theorem fig5_exp_63_80_bounds :
    (2197890 : ℝ) / 1000000 ≤ Real.exp (63 / 80) ∧
      Real.exp (63 / 80) ≤ 2197899 / 1000000 := by
  rcases fig5_exp_63_80_tight with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

private lemma fig5_exp_1_20_tight :
    (1051271 : ℝ) / 1000000 ≤ Real.exp (1 / 20) ∧
      Real.exp (1 / 20) ≤ 1051272 / 1000000 := by
  refine exp_bounds_of_taylor (n := 6) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num

/-- Rational Taylor enclosure for `exp (1 / 20)`. -/
theorem fig5_exp_1_20_bounds :
    (1051270 : ℝ) / 1000000 ≤ Real.exp (1 / 20) ∧
      Real.exp (1 / 20) ≤ 1051273 / 1000000 := by
  rcases fig5_exp_1_20_tight with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

private lemma fig5_exp_457_1000_tight :
    (1579328 : ℝ) / 1000000 ≤ Real.exp (457 / 1000) ∧
      Real.exp (457 / 1000) ≤ 1579329 / 1000000 := by
  refine exp_bounds_of_taylor (n := 8) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num

private lemma fig5_exp_67_250_tight :
    (1307347 : ℝ) / 1000000 ≤ Real.exp (67 / 250) ∧
      Real.exp (67 / 250) ≤ 1307348 / 1000000 := by
  refine exp_bounds_of_taylor (n := 8) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num

private lemma sinh_half_eq_of_quarter (x : ℝ) :
    Real.sinh (2 * x) = (Real.exp x ^ 2 - (Real.exp x ^ 2)⁻¹) / 2 := by
  rw [Real.sinh_eq, Real.exp_neg, two_mul, Real.exp_add, ← sq]

private lemma cosh_half_eq_of_quarter (x : ℝ) :
    Real.cosh (2 * x) = (Real.exp x ^ 2 + (Real.exp x ^ 2)⁻¹) / 2 := by
  rw [Real.cosh_eq, Real.exp_neg, two_mul, Real.exp_add, ← sq]

private lemma exp_sq_and_inv_bounds {x a b : ℝ} (ha : 0 < a) (hlo : a ≤ Real.exp x)
    (hhi : Real.exp x ≤ b) :
    (a ^ 2 ≤ Real.exp x ^ 2 ∧ Real.exp x ^ 2 ≤ b ^ 2) ∧
      ((b ^ 2)⁻¹ ≤ (Real.exp x ^ 2)⁻¹ ∧ (Real.exp x ^ 2)⁻¹ ≤ (a ^ 2)⁻¹) := by
  have hb : 0 < b := ha.trans_le (hlo.trans hhi)
  have hsq1 : a ^ 2 ≤ Real.exp x ^ 2 := pow_le_pow_left₀ ha.le hlo 2
  have hsq2 : Real.exp x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hhi 2
  have hi1 : (b ^ 2)⁻¹ ≤ (Real.exp x ^ 2)⁻¹ :=
    (inv_le_inv₀ (pow_pos hb 2) (pow_pos (Real.exp_pos _) 2)).mpr hsq2
  have hi2 : (Real.exp x ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ :=
    (inv_le_inv₀ (pow_pos (Real.exp_pos _) 2) (pow_pos ha 2)).mpr hsq1
  exact ⟨⟨hsq1, hsq2⟩, ⟨hi1, hi2⟩⟩

private lemma fig5_kmDelta_tight :
    ((2999481 : ℝ) / 1000000 ≤ kmDelta (3 / 5) (31 / 10) ∧
        kmDelta (3 / 5) (31 / 10) ≤ 2999485 / 1000000) ∧
      ((3082486 : ℝ) / 1000000 ≤ kmDelta (3 / 5) (63 / 20) ∧
        kmDelta (3 / 5) (63 / 20) ≤ 3082490 / 1000000) := by
  have hsqrt : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hkd1 : kmDelta (3 / 5) (31 / 10) =
      (4 / 3) * ((Real.exp (31 / 40) ^ 2 - (Real.exp (31 / 40) ^ 2)⁻¹) / 2) := by
    rw [kmDelta_apply, hsqrt, show |(31 / 10 : ℝ)| / 2 = 2 * (31 / 40) by norm_num,
      sinh_half_eq_of_quarter]; ring
  have hkd2 : kmDelta (3 / 5) (63 / 20) =
      (4 / 3) * ((Real.exp (63 / 80) ^ 2 - (Real.exp (63 / 80) ^ 2)⁻¹) / 2) := by
    rw [kmDelta_apply, hsqrt, show |(63 / 20 : ℝ)| / 2 = 2 * (63 / 80) by norm_num,
      sinh_half_eq_of_quarter]; ring
  rcases exp_sq_and_inv_bounds (by norm_num) fig5_exp_31_40_tight.1 fig5_exp_31_40_tight.2 with
    ⟨⟨h1l, h1u⟩, ⟨i1l, i1u⟩⟩
  rcases exp_sq_and_inv_bounds (by norm_num) fig5_exp_63_80_tight.1 fig5_exp_63_80_tight.2 with
    ⟨⟨h2l, h2u⟩, ⟨i2l, i2u⟩⟩
  have h1_num_l : (2999481 : ℝ) / 1000000 ≤
      (4 / 3) * (((2170592 / 1000000 : ℝ) ^ 2 - ((2170593 / 1000000 : ℝ) ^ 2)⁻¹) / 2) := by
    norm_num
  have h1_num_u :
      (4 / 3) * (((2170593 / 1000000 : ℝ) ^ 2 - ((2170592 / 1000000 : ℝ) ^ 2)⁻¹) / 2) ≤
        (2999485 : ℝ) / 1000000 := by
    norm_num
  have h2_num_l : (3082486 : ℝ) / 1000000 ≤
      (4 / 3) * (((2197894 / 1000000 : ℝ) ^ 2 - ((2197895 / 1000000 : ℝ) ^ 2)⁻¹) / 2) := by
    norm_num
  have h2_num_u :
      (4 / 3) * (((2197895 / 1000000 : ℝ) ^ 2 - ((2197894 / 1000000 : ℝ) ^ 2)⁻¹) / 2) ≤
        (3082490 : ℝ) / 1000000 := by
    norm_num
  rw [hkd1, hkd2]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Tight rational enclosures for the Figure 5 supercritical dispersion parameters `kmDelta`
(confirming `1 < kmDelta` for both modes). -/
theorem fig5_kmDelta_bounds :
    ((29994 : ℝ) / 10000 ≤ kmDelta (3 / 5) (31 / 10) ∧
        kmDelta (3 / 5) (31 / 10) ≤ 29995 / 10000) ∧
      ((30824 : ℝ) / 10000 ≤ kmDelta (3 / 5) (63 / 20) ∧
        kmDelta (3 / 5) (63 / 20) ≤ 30825 / 10000) := by
  rcases fig5_kmDelta_tight with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma fig5_supercritical :
    1 < kmDelta (3 / 5) (31 / 10) ∧ 1 < kmDelta (3 / 5) (63 / 20) := by
  rcases fig5_kmDelta_bounds with ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  exact ⟨by linarith, by linarith⟩

private lemma fig5_U_bounds :
    ((221979 : ℝ) / 10000 ≤ Real.exp (31 / 10) ∧ Real.exp (31 / 10) ≤ 22198 / 1000) ∧
      ((23336 : ℝ) / 1000 ≤ Real.exp (63 / 20) ∧ Real.exp (63 / 20) ≤ 233361 / 10000) := by
  have hU1 : Real.exp (31 / 10) = Real.exp (31 / 40) ^ 4 := by
    rw [show (31 / 10 : ℝ) = 2 * (31 / 40) + 2 * (31 / 40) by norm_num, Real.exp_add, two_mul,
      Real.exp_add]; ring
  have hU2 : Real.exp (63 / 20) = Real.exp (63 / 80) ^ 4 := by
    rw [show (63 / 20 : ℝ) = 2 * (63 / 80) + 2 * (63 / 80) by norm_num, Real.exp_add, two_mul,
      Real.exp_add]; ring
  rw [hU1, hU2]
  have h1l := pow_le_pow_left₀ (by norm_num) fig5_exp_31_40_tight.1 4
  have h1u := pow_le_pow_left₀ (Real.exp_pos _).le fig5_exp_31_40_tight.2 4
  have h2l := pow_le_pow_left₀ (by norm_num) fig5_exp_63_80_tight.1 4
  have h2u := pow_le_pow_left₀ (Real.exp_pos _).le fig5_exp_63_80_tight.2 4
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma exp_two_kmPhi_eq (ρ k : ℝ) (hδ : 1 < kmDelta ρ k) :
    Real.exp (2 * kmPhi ρ k) = (kmDelta ρ k + √(kmDelta ρ k ^ 2 - 1)) ^ 2 := by
  have hpos : 0 < kmDelta ρ k + √(kmDelta ρ k ^ 2 - 1) := by
    linarith [Real.sqrt_nonneg (kmDelta ρ k ^ 2 - 1)]
  rw [two_mul, Real.exp_add, ← sq, kmPhi_eq_log hδ, Real.exp_log hpos]

private lemma fig5_W_bounds :
    ((339580 : ℝ) / 10000 ≤ Real.exp (2 * kmPhi (3 / 5) (31 / 10)) ∧
        Real.exp (2 * kmPhi (3 / 5) (31 / 10)) ≤ 339583 / 10000) ∧
      ((359790 : ℝ) / 10000 ≤ Real.exp (2 * kmPhi (3 / 5) (63 / 20)) ∧
        Real.exp (2 * kmPhi (3 / 5) (63 / 20)) ≤ 359793 / 10000) := by
  rcases fig5_supercritical with ⟨hδ₁, hδ₂⟩
  rcases fig5_kmDelta_tight with ⟨⟨d1_lo, d1_hi⟩, ⟨d2_lo, d2_hi⟩⟩
  rw [exp_two_kmPhi_eq _ _ hδ₁, exp_two_kmPhi_eq _ _ hδ₂]
  have hd1_sq_lo : (2999481 / 1000000 : ℝ) ^ 2 ≤ kmDelta (3 / 5) (31 / 10) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) d1_lo 2
  have hd1_sq_hi : kmDelta (3 / 5) (31 / 10) ^ 2 ≤ (2999485 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) d1_hi 2
  have hd2_sq_lo : (3082486 / 1000000 : ℝ) ^ 2 ≤ kmDelta (3 / 5) (63 / 20) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) d2_lo 2
  have hd2_sq_hi : kmDelta (3 / 5) (63 / 20) ^ 2 ≤ (3082490 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) d2_hi 2
  have hn1l : ((282787 : ℝ) / 100000) ^ 2 ≤ (2999481 / 1000000 : ℝ) ^ 2 - 1 := by norm_num
  have hn1u : (2999485 / 1000000 : ℝ) ^ 2 - 1 ≤ ((282789 : ℝ) / 100000) ^ 2 := by norm_num
  have hn2l : ((291577 : ℝ) / 100000) ^ 2 ≤ (3082486 / 1000000 : ℝ) ^ 2 - 1 := by norm_num
  have hn2u : (3082490 / 1000000 : ℝ) ^ 2 - 1 ≤ ((291578 : ℝ) / 100000) ^ 2 := by norm_num
  have hs1_lo : (282787 : ℝ) / 100000 ≤ √(kmDelta (3 / 5) (31 / 10) ^ 2 - 1) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hs1_hi : √(kmDelta (3 / 5) (31 / 10) ^ 2 - 1) ≤ (282789 : ℝ) / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hs2_lo : (291577 : ℝ) / 100000 ≤ √(kmDelta (3 / 5) (63 / 20) ^ 2 - 1) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hs2_hi : √(kmDelta (3 / 5) (63 / 20) ^ 2 - 1) ≤ (291578 : ℝ) / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have h1l : ((2999481 : ℝ) / 1000000 + 282787 / 100000) ^ 2 ≤
      (kmDelta (3 / 5) (31 / 10) + √(kmDelta (3 / 5) (31 / 10) ^ 2 - 1)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h1u : (kmDelta (3 / 5) (31 / 10) + √(kmDelta (3 / 5) (31 / 10) ^ 2 - 1)) ^ 2 ≤
      ((2999485 : ℝ) / 1000000 + 282789 / 100000) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2l : ((3082486 : ℝ) / 1000000 + 291577 / 100000) ^ 2 ≤
      (kmDelta (3 / 5) (63 / 20) + √(kmDelta (3 / 5) (63 / 20) ^ 2 - 1)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h2u : (kmDelta (3 / 5) (63 / 20) + √(kmDelta (3 / 5) (63 / 20) ^ 2 - 1)) ^ 2 ≤
      ((3082490 : ℝ) / 1000000 + 291578 / 100000) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma neg_div_bounds {num num_lo num_hi den den_lo den_hi lo hi : ℝ}
    (hnl : num_lo ≤ num) (hnh : num ≤ num_hi) (hnl0 : 0 ≤ num_lo)
    (hdl : den_lo ≤ den) (hdh : den ≤ den_hi) (hdl0 : 0 < den_lo)
    (hlo : lo ≤ -(num_hi / den_lo)) (hhi : -(num_lo / den_hi) ≤ hi) :
    lo ≤ -num / den ∧ -num / den ≤ hi := by
  rw [neg_div]
  have h1 := div_le_div₀ (hnl0.trans hnl) hnl (hdl0.trans_le hdl) hdh
  have h2 := div_le_div₀ (hnl0.trans (hnl.trans hnh)) hnh hdl0 hdl
  exact ⟨by linarith, by linarith⟩

private lemma pos_div_bounds {num num_lo num_hi den den_lo den_hi lo hi : ℝ}
    (hnl : num_lo ≤ num) (hnh : num ≤ num_hi) (hnl0 : 0 ≤ num_lo)
    (hdl : den_lo ≤ den) (hdh : den ≤ den_hi) (hdl0 : 0 < den_lo)
    (hlo : lo ≤ num_lo / den_hi) (hhi : num_hi / den_lo ≤ hi) :
    lo ≤ num / den ∧ num / den ≤ hi := by
  have h1 := div_le_div₀ (hnl0.trans hnl) hnl (hdl0.trans_le hdl) hdh
  have h2 := div_le_div₀ (hnl0.trans (hnl.trans hnh)) hnh hdl0 hdl
  exact ⟨hlo.trans h1, h2.trans hhi⟩

private lemma fig5_a11_bounds :
    -(13195 : ℝ) / 10000 ≤ doubleKMA11 (3 / 5) (31 / 10) ∧
      doubleKMA11 (3 / 5) (31 / 10) ≤ -(13194 : ℝ) / 10000 := by
  rcases fig5_kmDelta_tight.1 with ⟨d1_lo, d1_hi⟩
  rcases exp_sq_and_inv_bounds (by norm_num) fig5_exp_31_40_tight.1 fig5_exp_31_40_tight.2 with
    ⟨⟨hsq_l, hsq_u⟩, ⟨hi_l, hi_u⟩⟩
  set c1 := (Real.exp (31 / 40) ^ 2 + (Real.exp (31 / 40) ^ 2)⁻¹) / 2
  have hc1_num_l : (2461858 : ℝ) / 1000000 ≤
      (((2170592 : ℝ) / 1000000) ^ 2 + (((2170593 : ℝ) / 1000000) ^ 2)⁻¹) / 2 := by norm_num
  have hc1_num_u : (((2170593 : ℝ) / 1000000) ^ 2 + (((2170592 : ℝ) / 1000000) ^ 2)⁻¹) / 2 ≤
      (2461862 : ℝ) / 1000000 := by norm_num
  have hc1_lo : (2461858 : ℝ) / 1000000 ≤ c1 := by dsimp only [c1]; linarith
  have hc1_hi : c1 ≤ (2461862 : ℝ) / 1000000 := by dsimp only [c1]; linarith
  have ha11_eq :
      doubleKMA11 (3 / 5) (31 / 10) = -(kmDelta (3 / 5) (31 / 10) ^ 2 - 1) / c1 ^ 2 := by
    rw [doubleKMA11_apply, kmA11_apply, sinh_kmPhi,
      Real.sq_sqrt (by nlinarith only [d1_lo]),
      show (31 / 10 : ℝ) / 2 = 2 * (31 / 40) by norm_num, cosh_half_eq_of_quarter, neg_div]
  rw [ha11_eq]
  have hd_l : (2999481 / 1000000 : ℝ) ^ 2 ≤ kmDelta (3 / 5) (31 / 10) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) d1_lo 2
  have hd_u : kmDelta (3 / 5) (31 / 10) ^ 2 ≤ (2999485 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) d1_hi 2
  have hnum_l : (2999481 / 1000000 : ℝ) ^ 2 - 1 ≤ kmDelta (3 / 5) (31 / 10) ^ 2 - 1 := by linarith
  have hnum_u : kmDelta (3 / 5) (31 / 10) ^ 2 - 1 ≤ (2999485 / 1000000 : ℝ) ^ 2 - 1 := by linarith
  have hc_l : (2461858 / 1000000 : ℝ) ^ 2 ≤ c1 ^ 2 := pow_le_pow_left₀ (by norm_num) hc1_lo 2
  have hc_u : c1 ^ 2 ≤ (2461862 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hc1_hi 2
  exact neg_div_bounds hnum_l hnum_u (by norm_num) hc_l hc_u (by norm_num)
    (by norm_num) (by norm_num)

private lemma fig5_a22_bounds :
    -(13400 : ℝ) / 10000 ≤ doubleKMA22 (3 / 5) (63 / 20) ∧
      doubleKMA22 (3 / 5) (63 / 20) ≤ -(13399 : ℝ) / 10000 := by
  rcases fig5_kmDelta_tight.2 with ⟨d2_lo, d2_hi⟩
  rcases exp_sq_and_inv_bounds (by norm_num) fig5_exp_63_80_tight.1 fig5_exp_63_80_tight.2 with
    ⟨⟨hsq_l, hsq_u⟩, ⟨hi_l, hi_u⟩⟩
  set c2 := (Real.exp (63 / 80) ^ 2 + (Real.exp (63 / 80) ^ 2)⁻¹) / 2
  have hc2_num_l : (2518872 : ℝ) / 1000000 ≤
      (((2197894 : ℝ) / 1000000) ^ 2 + (((2197895 : ℝ) / 1000000) ^ 2)⁻¹) / 2 := by norm_num
  have hc2_num_u : (((2197895 : ℝ) / 1000000) ^ 2 + (((2197894 : ℝ) / 1000000) ^ 2)⁻¹) / 2 ≤
      (2518876 : ℝ) / 1000000 := by norm_num
  have hc2_lo : (2518872 : ℝ) / 1000000 ≤ c2 := by dsimp only [c2]; linarith
  have hc2_hi : c2 ≤ (2518876 : ℝ) / 1000000 := by dsimp only [c2]; linarith
  have ha22_eq :
      doubleKMA22 (3 / 5) (63 / 20) = -(kmDelta (3 / 5) (63 / 20) ^ 2 - 1) / c2 ^ 2 := by
    rw [doubleKMA22_apply, kmA11_apply, sinh_kmPhi,
      Real.sq_sqrt (by nlinarith only [d2_lo]),
      show (63 / 20 : ℝ) / 2 = 2 * (63 / 80) by norm_num, cosh_half_eq_of_quarter, neg_div]
  rw [ha22_eq]
  have hd_l : (3082486 / 1000000 : ℝ) ^ 2 ≤ kmDelta (3 / 5) (63 / 20) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) d2_lo 2
  have hd_u : kmDelta (3 / 5) (63 / 20) ^ 2 ≤ (3082490 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) d2_hi 2
  have hnum_l : (3082486 / 1000000 : ℝ) ^ 2 - 1 ≤ kmDelta (3 / 5) (63 / 20) ^ 2 - 1 := by linarith
  have hnum_u : kmDelta (3 / 5) (63 / 20) ^ 2 - 1 ≤ (3082490 / 1000000 : ℝ) ^ 2 - 1 := by linarith
  have hc_l : (2518872 / 1000000 : ℝ) ^ 2 ≤ c2 ^ 2 := pow_le_pow_left₀ (by norm_num) hc2_lo 2
  have hc_u : c2 ^ 2 ≤ (2518876 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hc2_hi 2
  exact neg_div_bounds hnum_l hnum_u (by norm_num) hc_l hc_u (by norm_num)
    (by norm_num) (by norm_num)

private lemma fig5_U_diff_bounds :
    (113810 : ℝ) / 100000 ≤ Real.exp (63 / 20) - Real.exp (31 / 10) ∧
      Real.exp (63 / 20) - Real.exp (31 / 10) ≤ 113814 / 100000 := by
  have heq : Real.exp (63 / 20) - Real.exp (31 / 10) =
      Real.exp (31 / 10) * (Real.exp (1 / 20) - 1) := by
    rw [show (63 / 20 : ℝ) = 31 / 10 + 1 / 20 by norm_num, Real.exp_add]; ring
  rcases fig5_U_bounds.1 with ⟨U1_lo, U1_hi⟩
  rcases fig5_exp_1_20_tight with ⟨e0_lo, e0_hi⟩
  rw [heq]
  have h1 : (221979 / 10000 : ℝ) * (1051271 / 1000000 - 1) ≤
      Real.exp (31 / 10) * (Real.exp (1 / 20) - 1) :=
    mul_le_mul U1_lo (by linarith) (by norm_num) (Real.exp_pos _).le
  have h2 : Real.exp (31 / 10) * (Real.exp (1 / 20) - 1) ≤
      (22198 / 1000 : ℝ) * (1051272 / 1000000 - 1) :=
    mul_le_mul U1_hi (by linarith) (by linarith) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma fig5_cross_aux_bounds :
    let U₁ := Real.exp (31 / 10); let U₂ := Real.exp (63 / 20)
    let W₁ := Real.exp (2 * kmPhi (3 / 5) (31 / 10))
    let W₂ := Real.exp (2 * kmPhi (3 / 5) (63 / 20))
    ((221979 / 10000 : ℝ) * (23336 / 1000) - 1 ≤ U₁ * U₂ - 1 ∧
        U₁ * U₂ - 1 ≤ (22198 / 1000 : ℝ) * (233361 / 10000) - 1) ∧
      ((339580 / 10000 : ℝ) * (359790 / 10000) - 1 ≤ W₁ * W₂ - 1 ∧
        W₁ * W₂ - 1 ≤ (339583 / 10000 : ℝ) * (359793 / 10000) - 1) ∧
      ((20207 / 10000 : ℝ) ≤ W₂ - W₁ ∧ W₂ - W₁ ≤ 20213 / 10000) := by
  rcases fig5_U_bounds with ⟨⟨U1_lo, U1_hi⟩, ⟨U2_lo, U2_hi⟩⟩
  rcases fig5_W_bounds with ⟨⟨W1_lo, W1_hi⟩, ⟨W2_lo, W2_hi⟩⟩
  have hUU_l := mul_le_mul U1_lo U2_lo (by norm_num) (Real.exp_pos _).le
  have hUU_u := mul_le_mul U1_hi U2_hi (Real.exp_pos _).le (by norm_num)
  have hWW_l := mul_le_mul W1_lo W2_lo (by norm_num) (Real.exp_pos _).le
  have hWW_u := mul_le_mul W1_hi W2_hi (Real.exp_pos _).le (by norm_num)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma fig5_a12_bounds :
    -(37 : ℝ) / 10000000 ≤ doubleKMA12 (3 / 5) (31 / 10) (63 / 20) ∧
      doubleKMA12 (3 / 5) (31 / 10) (63 / 20) ≤ -(36 : ℝ) / 10000000 := by
  rcases fig5_supercritical with ⟨hδ₁, hδ₂⟩
  rcases fig5_U_diff_bounds with ⟨Ud_l, Ud_u⟩
  rcases fig5_cross_aux_bounds with ⟨⟨UU_l, UU_u⟩, ⟨WW_l, WW_u⟩, ⟨Wd_l, Wd_u⟩⟩
  set U₁ := Real.exp (31 / 10); set U₂ := Real.exp (63 / 20)
  set W₁ := Real.exp (2 * kmPhi (3 / 5) (31 / 10))
  set W₂ := Real.exp (2 * kmPhi (3 / 5) (63 / 20))
  have ha12_eq : doubleKMA12 (3 / 5) (31 / 10) (63 / 20) =
      -((U₂ - U₁) * (W₂ - W₁)) / ((U₁ * U₂ - 1) * (W₁ * W₂ - 1)) := by
    rw [doubleKMA12_eq_factored (by norm_num) (by norm_num) hδ₁ hδ₂ (by norm_num) (by norm_num)]
    ring
  rw [ha12_eq]
  have hnum_l : (113810 / 100000 : ℝ) * (20207 / 10000) ≤ (U₂ - U₁) * (W₂ - W₁) :=
    mul_le_mul Ud_l Wd_l (by norm_num) (by linarith)
  have hnum_u : (U₂ - U₁) * (W₂ - W₁) ≤ (113814 / 100000 : ℝ) * (20213 / 10000) :=
    mul_le_mul Ud_u Wd_u (by linarith) (by norm_num)
  have hden_l : ((221979 / 10000 : ℝ) * (23336 / 1000) - 1) *
      ((339580 / 10000 : ℝ) * (359790 / 10000) - 1) ≤ (U₁ * U₂ - 1) * (W₁ * W₂ - 1) :=
    mul_le_mul UU_l WW_l (by norm_num) (by linarith)
  have hden_u : (U₁ * U₂ - 1) * (W₁ * W₂ - 1) ≤
      ((22198 / 1000 : ℝ) * (233361 / 10000) - 1) *
        ((339583 / 10000 : ℝ) * (359793 / 10000) - 1) :=
    mul_le_mul UU_u WW_u (by linarith) (by norm_num)
  exact neg_div_bounds hnum_l hnum_u (by norm_num) hden_l hden_u (by norm_num)
    (by norm_num) (by norm_num)

private lemma fig5_a21_bounds :
    -(13305 : ℝ) / 10000 ≤ doubleKMA21 (3 / 5) (31 / 10) (63 / 20) ∧
      doubleKMA21 (3 / 5) (31 / 10) (63 / 20) ≤ -(13290 : ℝ) / 10000 := by
  rcases fig5_supercritical with ⟨hδ₁, hδ₂⟩
  rcases fig5_U_diff_bounds with ⟨Ud_l, Ud_u⟩
  rcases fig5_cross_aux_bounds with ⟨⟨UU_l, UU_u⟩, ⟨WW_l, WW_u⟩, ⟨Wd_l, Wd_u⟩⟩
  set U₁ := Real.exp (31 / 10); set U₂ := Real.exp (63 / 20)
  set W₁ := Real.exp (2 * kmPhi (3 / 5) (31 / 10))
  set W₂ := Real.exp (2 * kmPhi (3 / 5) (63 / 20))
  have ha21_eq : doubleKMA21 (3 / 5) (31 / 10) (63 / 20) =
      -((U₂ - U₁) * (W₁ * W₂ - 1)) / ((U₁ * U₂ - 1) * (W₂ - W₁)) := by
    rw [doubleKMA21_eq_factored (by norm_num) (by norm_num) hδ₁ hδ₂ (by norm_num) (by norm_num)
      (by norm_num), show W₁ - W₂ = -(W₂ - W₁) by ring, mul_neg, neg_div_neg_eq,
      show U₁ - U₂ = -(U₂ - U₁) by ring, neg_mul]
  rw [ha21_eq]
  have hnum_l : (113810 / 100000 : ℝ) * ((339580 / 10000 : ℝ) * (359790 / 10000) - 1) ≤
      (U₂ - U₁) * (W₁ * W₂ - 1) := mul_le_mul Ud_l WW_l (by norm_num) (by linarith)
  have hnum_u : (U₂ - U₁) * (W₁ * W₂ - 1) ≤
      (113814 / 100000 : ℝ) * ((339583 / 10000 : ℝ) * (359793 / 10000) - 1) :=
    mul_le_mul Ud_u WW_u (by linarith) (by norm_num)
  have hden_l : ((221979 / 10000 : ℝ) * (23336 / 1000) - 1) * (20207 / 10000) ≤
      (U₁ * U₂ - 1) * (W₂ - W₁) := mul_le_mul UU_l Wd_l (by norm_num) (by linarith)
  have hden_u : (U₁ * U₂ - 1) * (W₂ - W₁) ≤
      ((22198 / 1000 : ℝ) * (233361 / 10000) - 1) * (20213 / 10000) :=
    mul_le_mul UU_u Wd_u (by linarith) (by norm_num)
  exact neg_div_bounds hnum_l hnum_u (by norm_num) hden_l hden_u (by norm_num)
    (by norm_num) (by norm_num)

private lemma fig5_p12_bounds :
    (4845 : ℝ) / 1000000000 ≤
        doubleKMA12 (3 / 5) (31 / 10) (63 / 20) * doubleKMA21 (3 / 5) (31 / 10) (63 / 20) ∧
      doubleKMA12 (3 / 5) (31 / 10) (63 / 20) * doubleKMA21 (3 / 5) (31 / 10) (63 / 20) ≤
        4847 / 1000000000 := by
  rcases fig5_supercritical with ⟨hδ₁, hδ₂⟩
  rcases fig5_U_diff_bounds with ⟨Ud_l, Ud_u⟩
  rcases fig5_cross_aux_bounds.1 with ⟨UU_l, UU_u⟩
  set U₁ := Real.exp (31 / 10); set U₂ := Real.exp (63 / 20)
  have hp_eq : doubleKMA12 (3 / 5) (31 / 10) (63 / 20) *
      doubleKMA21 (3 / 5) (31 / 10) (63 / 20) = ((U₂ - U₁) / (U₁ * U₂ - 1)) ^ 2 := by
    rw [doubleKMA12_mul_doubleKMA21 (by norm_num) (by norm_num) hδ₁ hδ₂
      (by norm_num) (by norm_num)]
    ring
  rw [hp_eq]
  rcases pos_div_bounds Ud_l Ud_u (by norm_num) UU_l UU_u (by norm_num)
      (by norm_num : (22012 : ℝ) / 10000000 ≤ _)
      (by norm_num : _ ≤ (22015 : ℝ) / 10000000) with ⟨hq_l, hq_u⟩
  have hp_l : ((22012 : ℝ) / 10000000) ^ 2 ≤ ((U₂ - U₁) / (U₁ * U₂ - 1)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hq_l 2
  have hp_u : ((U₂ - U₁) / (U₁ * U₂ - 1)) ^ 2 ≤ ((22015 : ℝ) / 10000000) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hq_u 2
  exact ⟨by linarith, by linarith⟩

/-- Rational enclosures on all four interaction coefficients `a₁₁, a₂₂, a₁₂, a₂₁` and the product
`a₁₂ * a₂₁` for Figure 5. -/
theorem fig5_coeff_bounds :
    (-(13195 : ℝ) / 10000 ≤ doubleKMA11 (3 / 5) (31 / 10) ∧
        doubleKMA11 (3 / 5) (31 / 10) ≤ -(13194 : ℝ) / 10000) ∧
      (-(13400 : ℝ) / 10000 ≤ doubleKMA22 (3 / 5) (63 / 20) ∧
        doubleKMA22 (3 / 5) (63 / 20) ≤ -(13399 : ℝ) / 10000) ∧
      (-(37 : ℝ) / 10000000 ≤ doubleKMA12 (3 / 5) (31 / 10) (63 / 20) ∧
        doubleKMA12 (3 / 5) (31 / 10) (63 / 20) ≤ -(36 : ℝ) / 10000000) ∧
      (-(13305 : ℝ) / 10000 ≤ doubleKMA21 (3 / 5) (31 / 10) (63 / 20) ∧
        doubleKMA21 (3 / 5) (31 / 10) (63 / 20) ≤ -(13290 : ℝ) / 10000) ∧
      ((4845 : ℝ) / 1000000000 ≤
          doubleKMA12 (3 / 5) (31 / 10) (63 / 20) * doubleKMA21 (3 / 5) (31 / 10) (63 / 20) ∧
        doubleKMA12 (3 / 5) (31 / 10) (63 / 20) * doubleKMA21 (3 / 5) (31 / 10) (63 / 20) ≤
          4847 / 1000000000) :=
  ⟨fig5_a11_bounds, fig5_a22_bounds, fig5_a12_bounds, fig5_a21_bounds, fig5_p12_bounds⟩

private lemma fig5_abs_coeff_bounds :
    let a₁₁ := doubleKMA11 (3 / 5) (31 / 10)
    let a₂₂ := doubleKMA22 (3 / 5) (63 / 20)
    let a₁₂ := doubleKMA12 (3 / 5) (31 / 10) (63 / 20)
    let a₂₁ := doubleKMA21 (3 / 5) (31 / 10) (63 / 20)
    (|a₁₁| ≤ 13195 / 10000 ∧ 13194 / 10000 ≤ -a₁₁) ∧
      (|a₂₂| ≤ 13400 / 10000 ∧ 13399 / 10000 ≤ -a₂₂) ∧
      |a₁₂| ≤ 37 / 10000000 ∧
      (13290 / 10000 ≤ |a₂₁| ∧ |a₂₁| ≤ 13305 / 10000) ∧
      (0 ≤ a₁₂ * a₂₁ ∧ 4845 / 1000000000 ≤ a₁₂ * a₂₁ ∧ a₁₂ * a₂₁ ≤ 4847 / 1000000000) ∧
      |a₁₁ * a₁₂ * a₂₁| ≤ (13195 / 10000) * (4847 / 1000000000) ∧
      |a₂₂ * a₁₂ * a₂₁| ≤ (13400 / 10000) * (4847 / 1000000000) ∧
      |a₂₂ - a₁₁| ≤ 206 / 10000 := by
  rcases fig5_supercritical with ⟨hδ₁, hδ₂⟩
  rcases fig5_coeff_bounds with ⟨⟨a11_lo, a11_hi⟩, ⟨a22_lo, a22_hi⟩, ⟨a12_lo, a12_hi⟩,
    ⟨a21_lo, a21_hi⟩, ⟨p12_lo, p12_hi⟩⟩
  have ha11_abs : |doubleKMA11 (3 / 5) (31 / 10)| ≤ 13195 / 10000 := by
    rw [abs_of_neg (doubleKMA11_neg hδ₁)]; linarith
  have ha22_abs : |doubleKMA22 (3 / 5) (63 / 20)| ≤ 13400 / 10000 := by
    rw [abs_of_neg (doubleKMA22_neg hδ₂)]; linarith
  have ha12_abs : |doubleKMA12 (3 / 5) (31 / 10) (63 / 20)| ≤ 37 / 10000000 := by
    rw [abs_of_neg (by linarith)]; linarith
  have ha21_lo : 13290 / 10000 ≤ |doubleKMA21 (3 / 5) (31 / 10) (63 / 20)| := by
    rw [abs_of_neg (by linarith)]; linarith
  have ha21_hi : |doubleKMA21 (3 / 5) (31 / 10) (63 / 20)| ≤ 13305 / 10000 := by
    rw [abs_of_neg (by linarith)]; linarith
  have hp_nn : 0 ≤ doubleKMA12 (3 / 5) (31 / 10) (63 / 20) *
      doubleKMA21 (3 / 5) (31 / 10) (63 / 20) := by linarith
  have hp_abs : |doubleKMA12 (3 / 5) (31 / 10) (63 / 20) *
      doubleKMA21 (3 / 5) (31 / 10) (63 / 20)| ≤ 4847 / 1000000000 := by
    rw [abs_of_nonneg hp_nn]; exact p12_hi
  have hc1 : |doubleKMA11 (3 / 5) (31 / 10) * doubleKMA12 (3 / 5) (31 / 10) (63 / 20) *
      doubleKMA21 (3 / 5) (31 / 10) (63 / 20)| ≤ (13195 / 10000) * (4847 / 1000000000) := by
    rw [mul_assoc, abs_mul]; exact mul_le_mul ha11_abs hp_abs (abs_nonneg _) (by norm_num)
  have hc2 : |doubleKMA22 (3 / 5) (63 / 20) * doubleKMA12 (3 / 5) (31 / 10) (63 / 20) *
      doubleKMA21 (3 / 5) (31 / 10) (63 / 20)| ≤ (13400 / 10000) * (4847 / 1000000000) := by
    rw [mul_assoc, abs_mul]; exact mul_le_mul ha22_abs hp_abs (abs_nonneg _) (by norm_num)
  have hdiff : |doubleKMA22 (3 / 5) (63 / 20) - doubleKMA11 (3 / 5) (31 / 10)| ≤ 206 / 10000 := by
    rw [abs_sub_le_iff]; constructor <;> linarith
  exact ⟨⟨ha11_abs, by linarith⟩, ⟨ha22_abs, by linarith⟩, ha12_abs, ⟨ha21_lo, ha21_hi⟩,
    ⟨hp_nn, p12_lo, p12_hi⟩, hc1, hc2, hdiff⟩

private lemma fig5_E_zero_bounds :
    ((232934 : ℝ) / 1000000 ≤ Real.exp ((31 / 10) * ((0 : ℝ) - 47 / 100)) ∧
        Real.exp ((31 / 10) * ((0 : ℝ) - 47 / 100)) ≤ 232935 / 1000000) ∧
      ((103518 : ℝ) / 1000000 ≤ Real.exp ((63 / 20) * ((0 : ℝ) - 18 / 25)) ∧
        Real.exp ((63 / 20) * ((0 : ℝ) - 18 / 25)) ≤ 103520 / 1000000) := by
  have he1_eq : Real.exp ((31 / 10) * ((0 : ℝ) - 47 / 100)) =
      (Real.exp 1 * Real.exp (457 / 1000))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; norm_num
  have he2_eq : Real.exp ((63 / 20) * ((0 : ℝ) - 18 / 25)) =
      (Real.exp 1 ^ 2 * Real.exp (67 / 250))⁻¹ := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]; congr 1; norm_num
  have h1l : (2718281828 : ℝ) / 1000000000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1u : Real.exp 1 ≤ (2718281829 : ℝ) / 1000000000 := by linarith [Real.exp_one_lt_d9]
  rcases fig5_exp_457_1000_tight with ⟨f1_lo, f1_hi⟩
  rcases fig5_exp_67_250_tight with ⟨f2_lo, f2_hi⟩
  rw [he1_eq, he2_eq, ← one_div, ← one_div]
  have hp1_l : (2718281828 / 1000000000 : ℝ) * (1579328 / 1000000) ≤
      Real.exp 1 * Real.exp (457 / 1000) := mul_le_mul h1l f1_lo (by norm_num) (Real.exp_pos _).le
  have hp1_u : Real.exp 1 * Real.exp (457 / 1000) ≤
      (2718281829 / 1000000000 : ℝ) * (1579329 / 1000000) :=
    mul_le_mul h1u f1_hi (Real.exp_pos _).le (by norm_num)
  have hsq_l : (2718281828 / 1000000000 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h1l 2
  have hsq_u : Real.exp 1 ^ 2 ≤ (2718281829 / 1000000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1u 2
  have hp2_l : (2718281828 / 1000000000 : ℝ) ^ 2 * (1307347 / 1000000) ≤
      Real.exp 1 ^ 2 * Real.exp (67 / 250) :=
    mul_le_mul hsq_l f2_lo (by norm_num) (by positivity)
  have hp2_u : Real.exp 1 ^ 2 * Real.exp (67 / 250) ≤
      (2718281829 / 1000000000 : ℝ) ^ 2 * (1307348 / 1000000) :=
    mul_le_mul hsq_u f2_hi (Real.exp_pos _).le (by norm_num)
  exact ⟨pos_div_bounds le_rfl le_rfl zero_le_one hp1_l hp1_u (by norm_num)
      (by norm_num) (by norm_num),
    pos_div_bounds le_rfl le_rfl zero_le_one hp2_l hp2_u (by norm_num)
      (by norm_num) (by norm_num)⟩

private lemma fig5_E_nat_eq (n : ℕ) :
    Real.exp ((31 / 10 : ℝ) * (((n : ℤ) : ℝ) - 47 / 100)) =
        Real.exp (31 / 10) ^ n * Real.exp ((31 / 10 : ℝ) * ((0 : ℝ) - 47 / 100)) ∧
      Real.exp ((63 / 20 : ℝ) * (((n : ℤ) : ℝ) - 18 / 25)) =
        Real.exp (63 / 20) ^ n * Real.exp ((63 / 20 : ℝ) * ((0 : ℝ) - 18 / 25)) := by
  constructor <;>
  · rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

private lemma fig5_E_nat_bounds {n : ℕ} {E1_lo E1_hi E2_lo E2_hi : ℝ}
    (h1l : E1_lo ≤ (221979 / 10000 : ℝ) ^ n * (232934 / 1000000))
    (h1u : (22198 / 1000 : ℝ) ^ n * (232935 / 1000000) ≤ E1_hi)
    (h2l : E2_lo ≤ (23336 / 1000 : ℝ) ^ n * (103518 / 1000000))
    (h2u : (233361 / 10000 : ℝ) ^ n * (103520 / 1000000) ≤ E2_hi) :
    (E1_lo ≤ Real.exp ((31 / 10 : ℝ) * (((n : ℤ) : ℝ) - 47 / 100)) ∧
        Real.exp ((31 / 10 : ℝ) * (((n : ℤ) : ℝ) - 47 / 100)) ≤ E1_hi) ∧
      (E2_lo ≤ Real.exp ((63 / 20 : ℝ) * (((n : ℤ) : ℝ) - 18 / 25)) ∧
        Real.exp ((63 / 20 : ℝ) * (((n : ℤ) : ℝ) - 18 / 25)) ≤ E2_hi) := by
  rcases fig5_U_bounds with ⟨⟨U1_lo, U1_hi⟩, ⟨U2_lo, U2_hi⟩⟩
  rcases fig5_E_zero_bounds with ⟨⟨e1_lo, e1_hi⟩, ⟨e2_lo, e2_hi⟩⟩
  rcases fig5_E_nat_eq n with ⟨he1, he2⟩
  rw [he1, he2]
  have hp1_lo : (221979 / 10000 : ℝ) ^ n ≤ Real.exp (31 / 10) ^ n :=
    pow_le_pow_left₀ (by norm_num) U1_lo n
  have hp1_hi : Real.exp (31 / 10) ^ n ≤ (22198 / 1000 : ℝ) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le U1_hi n
  have hp2_lo : (23336 / 1000 : ℝ) ^ n ≤ Real.exp (63 / 20) ^ n :=
    pow_le_pow_left₀ (by norm_num) U2_lo n
  have hp2_hi : Real.exp (63 / 20) ^ n ≤ (233361 / 10000 : ℝ) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le U2_hi n
  have h1_prod_lo : (221979 / 10000 : ℝ) ^ n * (232934 / 1000000) ≤
      Real.exp (31 / 10) ^ n * Real.exp ((31 / 10 : ℝ) * ((0 : ℝ) - 47 / 100)) := by gcongr
  have h1_prod_hi : Real.exp (31 / 10) ^ n * Real.exp ((31 / 10 : ℝ) * ((0 : ℝ) - 47 / 100)) ≤
      (22198 / 1000 : ℝ) ^ n * (232935 / 1000000) := by gcongr
  have h2_prod_lo : (23336 / 1000 : ℝ) ^ n * (103518 / 1000000) ≤
      Real.exp (63 / 20) ^ n * Real.exp ((63 / 20 : ℝ) * ((0 : ℝ) - 18 / 25)) := by gcongr
  have h2_prod_hi : Real.exp (63 / 20) ^ n * Real.exp ((63 / 20 : ℝ) * ((0 : ℝ) - 18 / 25)) ≤
      (233361 / 10000 : ℝ) ^ n * (103520 / 1000000) := by gcongr
  exact ⟨⟨h1l.trans h1_prod_lo, h1_prod_hi.trans h1u⟩,
    ⟨h2l.trans h2_prod_lo, h2_prod_hi.trans h2u⟩⟩

/-- Figure 5 positivity for all lattice sites `n ≤ 0` and all `t : ℝ`. -/
theorem fig5_doubleKMF_pos_le_zero (n : ℤ) (hn : n ≤ 0) (t : ℝ) :
    0 < doubleKMF (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 n t := by
  rcases fig5_supercritical with ⟨hδ₁, hδ₂⟩
  rcases fig5_abs_coeff_bounds with ⟨⟨ha11, _⟩, ⟨ha22, _⟩, ha12, ⟨_, ha21⟩, _, hc1, hc2, _⟩
  rcases fig5_E_zero_bounds with ⟨⟨_, E1_hi⟩, ⟨_, E2_hi⟩⟩
  refine doubleKMF_pos_le_of_small_exp (m := 0) (by norm_num) (by norm_num) hδ₁ hδ₂ ?_ hn t
  dsimp only
  simp only [abs_one, one_mul, Int.cast_zero]
  set E₁ := Real.exp ((31 / 10 : ℝ) * (0 - 47 / 100))
  set E₂ := Real.exp ((63 / 20 : ℝ) * (0 - 18 / 25))
  have hE1_pos : 0 ≤ E₁ := (Real.exp_pos _).le
  have hE2_pos : 0 ≤ E₂ := (Real.exp_pos _).le
  have hmono :
      2 * E₁ + 2 * E₂ + |doubleKMA11 (3 / 5) (31 / 10)| * E₁ ^ 2 +
          |doubleKMA22 (3 / 5) (63 / 20)| * E₂ ^ 2 +
          2 * |doubleKMA12 (3 / 5) (31 / 10) (63 / 20)| * E₁ * E₂ +
          2 * |doubleKMA21 (3 / 5) (31 / 10) (63 / 20)| * E₁ * E₂ +
          2 * |doubleKMA11 (3 / 5) (31 / 10) * doubleKMA12 (3 / 5) (31 / 10) (63 / 20) *
            doubleKMA21 (3 / 5) (31 / 10) (63 / 20)| * E₁ ^ 2 * E₂ +
          2 * |doubleKMA22 (3 / 5) (63 / 20) * doubleKMA12 (3 / 5) (31 / 10) (63 / 20) *
            doubleKMA21 (3 / 5) (31 / 10) (63 / 20)| * E₁ * E₂ ^ 2 ≤
        2 * (232935 / 1000000) + 2 * (103520 / 1000000) +
          (13195 / 10000) * (232935 / 1000000) ^ 2 +
          (13400 / 10000) * (103520 / 1000000) ^ 2 +
          2 * (37 / 10000000) * (232935 / 1000000) * (103520 / 1000000) +
          2 * (13305 / 10000) * (232935 / 1000000) * (103520 / 1000000) +
          2 * ((13195 / 10000) * (4847 / 1000000000)) *
            (232935 / 1000000) ^ 2 * (103520 / 1000000) +
          2 * ((13400 / 10000) * (4847 / 1000000000)) *
            (232935 / 1000000) * (103520 / 1000000) ^ 2 := by gcongr
  exact lt_of_le_of_lt hmono (by norm_num)

private lemma fig5_neg_of_exp_bounds {n : ℤ} {E1_lo E1_hi E2_lo E2_hi : ℝ}
    (hE1_lo : E1_lo ≤ Real.exp ((31 / 10 : ℝ) * ((n : ℝ) - 47 / 100)))
    (hE1_hi : Real.exp ((31 / 10 : ℝ) * ((n : ℝ) - 47 / 100)) ≤ E1_hi)
    (hE2_lo : E2_lo ≤ Real.exp ((63 / 20 : ℝ) * ((n : ℝ) - 18 / 25)))
    (hE2_hi : Real.exp ((63 / 20 : ℝ) * ((n : ℝ) - 18 / 25)) ≤ E2_hi)
    (hE2_pos : 0 ≤ E2_lo) (hord : E2_hi ≤ E1_lo)
    (hbq_num :
      2 + 2 * (4847 / 1000000000 : ℝ) * E1_hi * E2_hi * (13195 / 10000) ≤
        2 * (13290 / 10000) * (E1_lo - E2_hi))
    (hlt_num :
      1 + (2 + 2 * (4847 / 1000000000 : ℝ) * E1_hi * E2_hi * (13195 / 10000)) *
          (E1_hi - E2_lo) +
        (-(13290 / 10000)) * (E1_lo - E2_hi) ^ 2 +
        ((-(13194 / 10000) - -(13305 / 10000)) * E1_hi ^ 2 +
          (-(13399 / 10000) - -(13305 / 10000)) * E2_lo ^ 2 +
          2 * (37 / 10000000) * E1_hi * E2_hi +
          2 * (4847 / 1000000000) * E1_hi * E2_hi * (206 / 10000) * E2_hi +
          (13195 / 10000) * (13400 / 10000) * (4847 / 1000000000) ^ 2 *
            E1_hi ^ 2 * E2_hi ^ 2) < 0)
    (t : ℝ) :
    doubleKMF (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 n t < 0 := by
  rcases fig5_coeff_bounds with ⟨⟨a11_lo, a11_hi⟩, ⟨a22_lo, a22_hi⟩, _, ⟨a21_lo, a21_hi⟩, _⟩
  rcases fig5_abs_coeff_bounds with ⟨⟨ha11_abs, _⟩, ⟨ha22_abs, _⟩, ha12_abs,
    ⟨ha21_abs_lo, _⟩, ⟨hp_nn, _, p12_hi⟩, _, _, hdiff_abs⟩
  set a₁₁ := doubleKMA11 (3 / 5) (31 / 10); set a₂₂ := doubleKMA22 (3 / 5) (63 / 20)
  set a₁₂ := doubleKMA12 (3 / 5) (31 / 10) (63 / 20)
  set a₂₁ := doubleKMA21 (3 / 5) (31 / 10) (63 / 20)
  set E₁ := Real.exp ((31 / 10 : ℝ) * ((n : ℝ) - 47 / 100))
  set E₂ := Real.exp ((63 / 20 : ℝ) * ((n : ℝ) - 18 / 25))
  have hE1_nn : 0 ≤ E₁ := (Real.exp_pos _).le
  have hE2_nn : 0 ≤ E₂ := (Real.exp_pos _).le
  have hE1_hi_nn : 0 ≤ E1_hi := hE1_nn.trans hE1_hi
  have hE2_hi_nn : 0 ≤ E2_hi := hE2_nn.trans hE2_hi
  have hsmin_lo : E1_lo - E2_hi ≤ |E₁ - E₂| := by rw [abs_of_nonneg (by linarith)]; linarith
  have hsmin_hi : |E₁ - E₂| ≤ E1_hi - E2_lo := by rw [abs_of_nonneg (by linarith)]; linarith
  have hdiff_nn : 0 ≤ E1_lo - E2_hi := sub_nonneg.mpr hord
  refine doubleKMF_neg_of_band_bound t zero_le_one hp_nn (by linarith) ?_ ?_
  · dsimp only
    rw [one_mul, one_mul]
    have hbq_up : 2 + 2 * (a₁₂ * a₂₁) * E₁ * E₂ * |a₁₁| ≤
        2 + 2 * (4847 / 1000000000 : ℝ) * E1_hi * E2_hi * (13195 / 10000) := by gcongr
    have hrhs_lo : 2 * (13290 / 10000 : ℝ) * (E1_lo - E2_hi) ≤ 2 * |a₂₁| * |E₁ - E₂| := by
      gcongr
    linarith
  · dsimp only
    rw [one_mul, one_mul]
    have hb_up : 2 + 2 * (a₁₂ * a₂₁) * E₁ * E₂ * |a₁₁| ≤
        2 + 2 * (4847 / 1000000000 : ℝ) * E1_hi * E2_hi * (13195 / 10000) := by gcongr
    have hterm_b :
        (2 + 2 * (a₁₂ * a₂₁) * E₁ * E₂ * |a₁₁|) * |E₁ - E₂| ≤
          (2 + 2 * (4847 / 1000000000 : ℝ) * E1_hi * E2_hi * (13195 / 10000)) *
            (E1_hi - E2_lo) := by gcongr
    have hterm_s : a₂₁ * |E₁ - E₂| ^ 2 ≤ -(13290 / 10000 : ℝ) * (E1_lo - E2_hi) ^ 2 := by
      have hsq : (E1_lo - E2_hi) ^ 2 ≤ |E₁ - E₂| ^ 2 := pow_le_pow_left₀ hdiff_nn hsmin_lo 2
      nlinarith only [a21_hi, hsq]
    have hterm_1 : (a₁₁ - a₂₁) * E₁ ^ 2 ≤
        (-(13194 / 10000 : ℝ) - -(13305 / 10000)) * E1_hi ^ 2 := by
      have hc : a₁₁ - a₂₁ ≤ -(13194 / 10000 : ℝ) - -(13305 / 10000) := by linarith
      have hsq : E₁ ^ 2 ≤ E1_hi ^ 2 := pow_le_pow_left₀ hE1_nn hE1_hi 2
      have hcp : (0 : ℝ) ≤ -(13194 / 10000 : ℝ) - -(13305 / 10000) := by norm_num
      nlinarith only [hc, hsq, hcp, hE1_nn]
    have hterm_2 : (a₂₂ - a₂₁) * E₂ ^ 2 ≤
        (-(13399 / 10000 : ℝ) - -(13305 / 10000)) * E2_lo ^ 2 := by
      have hc : a₂₂ - a₂₁ ≤ -(13399 / 10000 : ℝ) - -(13305 / 10000) := by linarith
      have hcn : -(13399 / 10000 : ℝ) - -(13305 / 10000) ≤ 0 := by norm_num
      have hsq : E2_lo ^ 2 ≤ E₂ ^ 2 := pow_le_pow_left₀ hE2_pos hE2_lo 2
      nlinarith only [hc, hcn, hsq, hE2_pos]
    have hterm_3 : 2 * |a₁₂| * E₁ * E₂ ≤ 2 * (37 / 10000000 : ℝ) * E1_hi * E2_hi := by gcongr
    have hterm_4 : 2 * (a₁₂ * a₂₁) * E₁ * E₂ * |a₂₂ - a₁₁| * E₂ ≤
        2 * (4847 / 1000000000 : ℝ) * E1_hi * E2_hi * (206 / 10000) * E2_hi := by gcongr
    have hterm_5 : a₁₁ * a₂₂ * (a₁₂ * a₂₁) ^ 2 * E₁ ^ 2 * E₂ ^ 2 ≤
        (13195 / 10000 : ℝ) * (13400 / 10000) * (4847 / 1000000000) ^ 2 *
          E1_hi ^ 2 * E2_hi ^ 2 := by
      rw [show a₁₁ * a₂₂ = (-a₁₁) * (-a₂₂) by ring]
      have ha1n : -a₁₁ ≤ 13195 / 10000 := by linarith
      have ha2n : -a₂₂ ≤ 13400 / 10000 := by linarith
      have ha1p : 0 ≤ -a₁₁ := by linarith
      have ha2p : 0 ≤ -a₂₂ := by linarith
      gcongr
    linarith

/-- Figure 5 interior-site strict negativity at `n = 1` for all `t : ℝ`. -/
theorem fig5_doubleKMF_neg_one (t : ℝ) :
    doubleKMF (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 1 t < 0 := by
  have hE := fig5_E_nat_bounds (n := 1) (E1_lo := 517 / 100) (E1_hi := 518 / 100)
    (E2_lo := 241 / 100) (E2_hi := 242 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact fig5_neg_of_exp_bounds hE.1.1 hE.1.2 hE.2.1 hE.2.2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) t

/-- Figure 5 interior-site strict negativity at `n = 2` for all `t : ℝ`. -/
theorem fig5_doubleKMF_neg_two (t : ℝ) :
    doubleKMF (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 2 t < 0 := by
  have hE := fig5_E_nat_bounds (n := 2) (E1_lo := 1147 / 10) (E1_hi := 1148 / 10)
    (E2_lo := 563 / 10) (E2_hi := 564 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact fig5_neg_of_exp_bounds hE.1.1 hE.1.2 hE.2.1 hE.2.2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) t

/-- Figure 5 interior-site strict negativity at `n = 3` for all `t : ℝ`. -/
theorem fig5_doubleKMF_neg_three (t : ℝ) :
    doubleKMF (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 3 t < 0 := by
  have hE := fig5_E_nat_bounds (n := 3) (E1_lo := 2547) (E1_hi := 2548)
    (E2_lo := 1315) (E2_hi := 1316)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact fig5_neg_of_exp_bounds hE.1.1 hE.1.2 hE.2.1 hE.2.2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) t

/-- Figure 5 interior-site strict negativity at `n = 4` for all `t : ℝ`. -/
theorem fig5_doubleKMF_neg_four (t : ℝ) :
    doubleKMF (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 4 t < 0 := by
  have hE := fig5_E_nat_bounds (n := 4) (E1_lo := 56550) (E1_hi := 56565)
    (E2_lo := 30690) (E2_hi := 30705)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact fig5_neg_of_exp_bounds hE.1.1 hE.1.2 hE.2.1 hE.2.2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) t

/-- Figure 5 positivity for all lattice sites `5 ≤ n` and all `t : ℝ`. -/
theorem fig5_doubleKMF_pos_ge_five (n : ℤ) (hn : 5 ≤ n) (t : ℝ) :
    0 < doubleKMF (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 n t := by
  rcases fig5_abs_coeff_bounds with ⟨⟨ha11, ha11_neg_lo⟩, ⟨ha22, ha22_neg_lo⟩,
    ha12, ⟨_, ha21⟩, ⟨_, p12_lo, _⟩, hc1, hc2, _⟩
  have hE := fig5_E_nat_bounds (n := 5) (E1_lo := 1255400) (E1_hi := 1255500)
    (E2_lo := 716300) (E2_hi := 716500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine doubleKMF_pos_ge_of_large_exp (m := 5) (by norm_num) (by norm_num) one_ne_zero ?_ hn t
  dsimp only
  simp only [abs_one, one_mul, Int.cast_ofNat]
  set E₁ := Real.exp ((31 / 10 : ℝ) * ((5 : ℝ) - 47 / 100))
  set E₂ := Real.exp ((63 / 20 : ℝ) * ((5 : ℝ) - 18 / 25))
  have hE1_lo : (1255400 : ℝ) ≤ E₁ := by simpa [E₁] using hE.1.1
  have hE2_lo : (716300 : ℝ) ≤ E₂ := by simpa [E₂] using hE.2.1
  have hlhs :
      2 / (E₁ * E₂ ^ 2) + 2 / (E₁ ^ 2 * E₂) + |doubleKMA11 (3 / 5) (31 / 10)| / E₂ ^ 2 +
          |doubleKMA22 (3 / 5) (63 / 20)| / E₁ ^ 2 +
          2 * (|doubleKMA12 (3 / 5) (31 / 10) (63 / 20)| +
              |doubleKMA21 (3 / 5) (31 / 10) (63 / 20)|) / (E₁ * E₂) +
          2 * |doubleKMA11 (3 / 5) (31 / 10) * doubleKMA12 (3 / 5) (31 / 10) (63 / 20) *
              doubleKMA21 (3 / 5) (31 / 10) (63 / 20)| / E₂ +
          2 * |doubleKMA22 (3 / 5) (63 / 20) * doubleKMA12 (3 / 5) (31 / 10) (63 / 20) *
              doubleKMA21 (3 / 5) (31 / 10) (63 / 20)| / E₁ ≤
        2 / ((1255400 : ℝ) * 716300 ^ 2) + 2 / (1255400 ^ 2 * 716300) +
          (13195 / 10000) / 716300 ^ 2 + (13400 / 10000) / 1255400 ^ 2 +
          2 * (37 / 10000000 + 13305 / 10000) / (1255400 * 716300) +
          2 * ((13195 / 10000) * (4847 / 1000000000)) / 716300 +
          2 * ((13400 / 10000) * (4847 / 1000000000)) / 1255400 := by gcongr
  have hrhs :
      (13194 / 10000 : ℝ) * (13399 / 10000) * (4845 / 1000000000) ^ 2 ≤
        doubleKMA11 (3 / 5) (31 / 10) * doubleKMA22 (3 / 5) (63 / 20) *
          (doubleKMA12 (3 / 5) (31 / 10) (63 / 20) *
            doubleKMA21 (3 / 5) (31 / 10) (63 / 20)) ^ 2 := by
    rw [show doubleKMA11 (3 / 5) (31 / 10) * doubleKMA22 (3 / 5) (63 / 20) =
      (-doubleKMA11 (3 / 5) (31 / 10)) * (-doubleKMA22 (3 / 5) (63 / 20)) by ring]
    gcongr
  have hnum :
      (2 / ((1255400 : ℝ) * 716300 ^ 2) + 2 / (1255400 ^ 2 * 716300) +
          (13195 / 10000) / 716300 ^ 2 + (13400 / 10000) / 1255400 ^ 2 +
          2 * (37 / 10000000 + 13305 / 10000) / (1255400 * 716300) +
          2 * ((13195 / 10000) * (4847 / 1000000000)) / 716300 +
          2 * ((13400 / 10000) * (4847 / 1000000000)) / 1255400 : ℝ) <
        (13194 / 10000 : ℝ) * (13399 / 10000) * (4845 / 1000000000) ^ 2 := by norm_num
  linarith

private lemma fig5_doubleKMF_neg_mid (n : ℤ) (hn0 : 0 < n) (hn5 : n < 5) (t : ℝ) :
    doubleKMF (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 n t < 0 := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact fig5_doubleKMF_neg_one t
  · exact fig5_doubleKMF_neg_two t
  · exact fig5_doubleKMF_neg_three t
  · exact fig5_doubleKMF_neg_four t

/-- Global nonvanishing of the Figure 5 Hirota denominator on `ℤ × ℝ`. -/
theorem fig5_doubleKMF_ne_zero (n : ℤ) (t : ℝ) :
    doubleKMF (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 n t ≠ 0 :=
  doubleKMF_ne_zero_of_bounds fig5_doubleKMF_pos_le_zero fig5_doubleKMF_neg_mid
    fig5_doubleKMF_pos_ge_five n t

/-- Global Ablowitz–Ladik regularity for Figure 5: `doubleKMSol` with `ρ = 3 / 5`, `k₀ = 0`,
`k₁ = 31 / 10`, `k₂ = 63 / 20`, `n₁ = 47 / 100`, `n₂ = 18 / 25`, `t₁ = t₂ = 0`, `ε = 1` solves
`IsDefocusingAL` globally on `ℤ × ℝ`. -/
theorem isDefocusingAL_doubleKMSol_fig5 :
    IsDefocusingAL (doubleKMSol (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1) := by
  rcases fig5_supercritical with ⟨hδ₁, hδ₂⟩
  exact isDefocusingAL_doubleKMSol_of_bounds (by norm_num) (by norm_num) hδ₁ hδ₂
    (by norm_num) (by norm_num) fig5_doubleKMF_pos_le_zero fig5_doubleKMF_neg_mid
    fig5_doubleKMF_pos_ge_five

/-- Continuous singular-curve confinement for Figure 5: for every time `t : ℝ`, the continuous
extension `doubleKMFCont` has zeros `x₁ ∈ (0, 1)` and `x₂ ∈ (4, 5)`. -/
theorem fig5_singular_curve_confinement (t : ℝ) :
    (∃ x₁ ∈ Set.Ioo (0 : ℝ) 1,
        doubleKMFCont (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 x₁ t = 0) ∧
      (∃ x₂ ∈ Set.Ioo (4 : ℝ) 5,
        doubleKMFCont (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 x₂ t = 0) := by
  let g : ℝ → ℝ := fun x ↦
    doubleKMFCont (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 x t
  have hcont : Continuous g :=
    continuous_doubleKMFCont (3 / 5) 0 (31 / 10) (63 / 20) (47 / 100) 0 (18 / 25) 0 1 t
  have hg0 : 0 < g 0 := by simpa [g] using fig5_doubleKMF_pos_le_zero 0 le_rfl t
  have hg1 : g 1 < 0 := by simpa [g] using fig5_doubleKMF_neg_one t
  have hg4 : g 4 < 0 := by simpa [g] using fig5_doubleKMF_neg_four t
  have hg5 : 0 < g 5 := by simpa [g] using fig5_doubleKMF_pos_ge_five 5 le_rfl t
  constructor
  · rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
        ⟨hg1.le, hg0.le⟩ with ⟨x₁, hx₁_mem, hx₁_eq⟩
    refine ⟨x₁, ⟨lt_of_le_of_ne hx₁_mem.1 ?_, lt_of_le_of_ne hx₁_mem.2 ?_⟩, hx₁_eq⟩
    · intro h0; subst h0; linarith
    · intro h1; subst h1; linarith
  · rcases intermediate_value_Icc (by norm_num : (4 : ℝ) ≤ 5) hcont.continuousOn
        ⟨hg4.le, hg5.le⟩ with ⟨x₂, hx₂_mem, hx₂_eq⟩
    refine ⟨x₂, ⟨lt_of_le_of_ne hx₂_mem.1 ?_, lt_of_le_of_ne hx₂_mem.2 ?_⟩, hx₂_eq⟩
    · intro h4; subst h4; linarith
    · intro h5; subst h5; linarith

end Papers.arxiv_2606_05123

end
