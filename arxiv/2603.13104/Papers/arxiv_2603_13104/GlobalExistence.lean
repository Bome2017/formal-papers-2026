module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.Hierarchy

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bianchi Types VIII and IX: Monotone Functional, Curvature Bounds, and Global Forward Existence

Formalization of the monotone curvature-product functional `Δ = 3 |N₁ N₂ N₃|^{2/3}`, the Schur
and AM-GM lower bound `-Δ ≤ Ω_k ≤ 1` with shear bound `Σ² ≤ 1 + Δ`, and global forward existence
and uniqueness on `[t₀, ∞)` for all `v ∈ (0, 1)` in both 5D Misner and 6D variables under
standard Lean axioms.

## Main declarations

* **Monotone functional `Δ`**: `delta5`, `delta6`, `hasDerivWithinAt_prodN5`,
  `hasDerivWithinAt_delta5`, `delta5_eq_mul_exp_of_isODE5On`, `antitoneOn_delta5`,
  `antitoneOn_delta6`.
* **Curvature & shear bounds**: `neg_delta5_le_omegaK5`, `neg_delta6_le_omegaK6`,
  `omegaK5_le_one_of_constraint5`, `sigmaSq5_le_one_add_delta5_of_constraint5`,
  `abs_sigma6_le_sqrt_six_mul_one_add_delta6`.
* **Global forward existence**: `existsUnique_globalForward_bianchi5`,
  `existsUnique_globalForward_bianchi6`.

## Source correspondence

* `main.tex`: `\label{Delta}`, `\label{lem:bdd}`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

/-! ### 1. Monotone Curvature-Product Functional `Δ = 3 |N₁ N₂ N₃|^{2/3}` -/

section DeltaFunctional

/-- Monotone curvature-product functional `Δ = 3 |N₁ N₂ N₃|^{2/3}` in 5D Misner variables. -/
noncomputable def delta5 (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  3 * |y 2 * y 3 * y 4| ^ ((2 : ℝ) / 3)

/-- Monotone curvature-product functional `Δ = 3 |N₁ N₂ N₃|^{2/3}` in 6D variables. -/
noncomputable def delta6 (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  3 * |x 3 * x 4 * x 5| ^ ((2 : ℝ) / 3)

theorem delta5_def (y : EuclideanSpace ℝ (Fin 5)) :
    delta5 y = 3 * |y 2 * y 3 * y 4| ^ ((2 : ℝ) / 3) := by rfl

theorem delta6_def (x : EuclideanSpace ℝ (Fin 6)) :
    delta6 x = 3 * |x 3 * x 4 * x 5| ^ ((2 : ℝ) / 3) := by rfl

private theorem abs_rpow_two_thirds_eq (r : ℝ) :
    |r| ^ ((2 : ℝ) / 3) = (r ^ 2) ^ ((1 : ℝ) / 3) := by
  have h1 : (r ^ 2 : ℝ) = |r| ^ (2 : ℝ) := by
    rw [← sq_abs r, ← Real.rpow_natCast |r| 2]; norm_num
  rw [h1, ← Real.rpow_mul (abs_nonneg r)]; norm_num

theorem delta5_nonneg (y : EuclideanSpace ℝ (Fin 5)) : 0 ≤ delta5 y :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)

theorem delta6_nonneg (x : EuclideanSpace ℝ (Fin 6)) : 0 ≤ delta6 x :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)

@[simp, grind =] theorem delta6_misnerToSix (y : EuclideanSpace ℝ (Fin 5)) :
    delta6 (misnerToSix y) = delta5 y := by rfl

@[simp, grind =] theorem delta5_sixToMisner (x : EuclideanSpace ℝ (Fin 6)) :
    delta5 (sixToMisner x) = delta6 x := by rfl

@[simp, grind =] theorem delta5_eq_zero_iff {y : EuclideanSpace ℝ (Fin 5)} :
    delta5 y = 0 ↔ y 2 * y 3 * y 4 = 0 := by
  rw [delta5_def, mul_eq_zero, Real.rpow_eq_zero (abs_nonneg _) (by norm_num), abs_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (by norm_num), Or.inr⟩

@[simp, grind =] theorem delta5_pos_iff {y : EuclideanSpace ℝ (Fin 5)} :
    0 < delta5 y ↔ y 2 * y 3 * y 4 ≠ 0 := by
  rw [(delta5_nonneg y).lt_iff_ne', Ne, delta5_eq_zero_iff]

@[simp, grind =] theorem delta6_eq_zero_iff {x : EuclideanSpace ℝ (Fin 6)} :
    delta6 x = 0 ↔ x 3 * x 4 * x 5 = 0 := by
  rw [← delta5_sixToMisner, delta5_eq_zero_iff]; rfl

@[simp, grind =] theorem delta6_pos_iff {x : EuclideanSpace ℝ (Fin 6)} :
    0 < delta6 x ↔ x 3 * x 4 * x 5 ≠ 0 := by
  rw [← delta5_sixToMisner, delta5_pos_iff]; rfl

theorem prodN5_ne_zero_of_mem {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVIII5 ∪ BianchiIX5) : y 2 * y 3 * y 4 ≠ 0 := by
  rcases hy with h8 | h9
  · exact mul_ne_zero (mul_ne_zero h8.2.1 h8.2.2.1) h8.2.2.2.1
  · rcases h9.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact mul_ne_zero (mul_ne_zero h1.ne' h2.ne') h3.ne'
    · exact mul_ne_zero (mul_ne_zero h1.ne h2.ne) h3.ne

theorem delta5_pos_of_mem {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVIII5 ∪ BianchiIX5) : 0 < delta5 y :=
  delta5_pos_iff.mpr (prodN5_ne_zero_of_mem hy)

@[simp, grind =] theorem delta5_negN5 (y : EuclideanSpace ℝ (Fin 5)) :
    delta5 (negN5 y) = delta5 y := by
  simp only [delta5_def, negN5_apply, Matrix.cons_val]
  rw [show -y 2 * -y 3 * -y 4 = -(y 2 * y 3 * y 4) by ring, abs_neg]

@[simp, grind =] theorem delta5_swap23Five (y : EuclideanSpace ℝ (Fin 5)) :
    delta5 (swap23Five y) = delta5 y := by
  simp only [delta5_def, swap23Five_apply, Matrix.cons_val]; congr 3; ring

@[simp, grind =] theorem delta5_cycle5 (y : EuclideanSpace ℝ (Fin 5)) :
    delta5 (cycle5 y) = delta5 y := by
  simp only [delta5_def, cycle5_apply, Matrix.cons_val]; congr 3; ring

@[simp, grind =] theorem delta5_cycle5_symm (y : EuclideanSpace ℝ (Fin 5)) :
    delta5 (cycle5.symm y) = delta5 y := by
  simp only [delta5_def, cycle5_symm_apply, Matrix.cons_val]; congr 3; ring

@[simp, grind =] theorem delta6_negN6 (x : EuclideanSpace ℝ (Fin 6)) :
    delta6 (negN6 x) = delta6 x := by
  simp only [delta6_def, negN6_apply, Matrix.cons_val]
  rw [show -x 3 * -x 4 * -x 5 = -(x 3 * x 4 * x 5) by ring, abs_neg]

@[simp, grind =] theorem delta6_swap23Six (x : EuclideanSpace ℝ (Fin 6)) :
    delta6 (swap23Six x) = delta6 x := by
  simp only [delta6_def, swap23Six_apply, Matrix.cons_val]; congr 3; ring

@[simp, grind =] theorem delta6_cycle6 (x : EuclideanSpace ℝ (Fin 6)) :
    delta6 (cycle6 x) = delta6 x := by
  simp only [delta6_def, cycle6_apply, Matrix.cons_val]; congr 3; ring

@[simp, grind =] theorem delta6_cycle6_symm (x : EuclideanSpace ℝ (Fin 6)) :
    delta6 (cycle6.symm x) = delta6 x := by
  simp only [delta6_def, cycle6_symm_apply, Matrix.cons_val]; congr 3; ring

theorem continuous_delta5 : Continuous delta5 := by
  let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  exact continuous_const.mul ((((c 2).mul (c 3)).mul (c 4)).abs.rpow_const
    fun _ ↦ Or.inr (by norm_num))

theorem continuous_delta6 : Continuous delta6 := continuous_delta5.comp sixToMisner.continuous

theorem cube_delta5_eq (y : EuclideanSpace ℝ (Fin 5)) :
    delta5 y ^ 3 = 27 * (y 2 * y 3 * y 4) ^ 2 := by
  rw [delta5_def, abs_rpow_two_thirds_eq, mul_pow,
    ← Real.rpow_natCast (((y 2 * y 3 * y 4) ^ 2) ^ ((1 : ℝ) / 3)) 3,
    ← Real.rpow_mul (sq_nonneg _)]
  norm_num

/-- Derivative of `N₁ N₂ N₃` along any 5D ODE trajectory:
`(N₁ N₂ N₃)' = -12 v Σ² (N₁ N₂ N₃)`. -/
theorem hasDerivWithinAt_prodN5 {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt γ (bianchi5VF v (γ t)) I t) :
    HasDerivWithinAt (fun τ ↦ γ τ 2 * γ τ 3 * γ τ 4)
      (-12 * v * sigmaSq5 (γ t) * (γ t 2 * γ t 3 * γ t 4)) I t := by
  rw [hasDerivWithinAt_euclidean_iff] at ht
  refine (((ht 2).mul (ht 3)).mul (ht 4)).congr_deriv ?_
  simp only [bianchi5VF_apply, Matrix.cons_val, Pi.mul_apply]; ring

/-- Derivative of `Δ` along any 5D ODE trajectory when `N₁ N₂ N₃ ≠ 0`: `Δ' = -8 v Σ² Δ`. -/
theorem hasDerivWithinAt_delta5 {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt γ (bianchi5VF v (γ t)) I t)
    (hne : γ t 2 * γ t 3 * γ t 4 ≠ 0) :
    HasDerivWithinAt (fun τ ↦ delta5 (γ τ))
      (-8 * v * sigmaSq5 (γ t) * delta5 (γ t)) I t := by
  let p : ℝ → ℝ := fun τ ↦ γ τ 2 * γ τ 3 * γ τ 4
  have hp2 : HasDerivWithinAt (fun τ ↦ p τ ^ 2) (-24 * v * sigmaSq5 (γ t) * p t ^ 2) I t :=
    ((hasDerivWithinAt_prodN5 ht).pow 2).congr_deriv (by ring)
  have hp2_pos : 0 < p t ^ 2 := sq_pos_of_ne_zero hne
  have hcomp := ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3)
    (Or.inl hp2_pos.ne')).comp_hasDerivWithinAt t hp2).const_mul 3
  have hpow : (p t ^ 2) ^ ((1 : ℝ) / 3 - 1) * p t ^ 2 = (p t ^ 2) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add_one hp2_pos.ne']; congr 1; ring
  have hval : ∀ τ,
      delta5 (γ τ) = 3 * ((fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) ∘ fun s ↦ p s ^ 2) τ :=
    fun τ ↦ by dsimp [Function.comp_def]; rw [delta5_def, abs_rpow_two_thirds_eq]
  refine (hcomp.congr (fun τ _ ↦ hval τ) (hval t)).congr_deriv ?_
  rw [hval t]; dsimp [Function.comp_def]; rw [← hpow]; ring

/-- Along any 5D ODE solution on a convex interval `I`,
`Δ' = -8 v Σ² Δ` at every point of `I`. -/
theorem hasDerivWithinAt_delta5_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) (hγ : IsODE5On v γ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun τ ↦ delta5 (γ τ))
      (-8 * v * sigmaSq5 (γ t) * delta5 (γ t)) I t := by
  by_cases hne : γ t 2 * γ t 3 * γ t 4 = 0
  · have hz : ∀ τ ∈ I, delta5 (γ τ) = 0 := fun τ hτ ↦ by
      rw [delta5_eq_zero_iff]
      rcases mul_eq_zero.mp hne with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rw [n1_eq_zero_of_isODE5On hI ht hγ h1 τ hτ, zero_mul, zero_mul]
        · rw [n2_eq_zero_of_isODE5On hI ht hγ h2 τ hτ, mul_zero, zero_mul]
      · rw [n3_eq_zero_of_isODE5On hI ht hγ h3 τ hτ, mul_zero]
    rw [hz t ht, mul_zero]
    exact (hasDerivWithinAt_const t I (0 : ℝ)).congr (fun τ hτ ↦ hz τ hτ) (hz t ht)
  · exact hasDerivWithinAt_delta5 (hγ t ht) hne

/-- Exponential formula `Δ(t) = Δ(t₀) exp(∫_{t₀}^t -8 v Σ²(τ) dτ)` on a convex interval `I`. -/
theorem delta5_eq_mul_exp_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) :
    ∀ t ∈ I, delta5 (γ t) =
      delta5 (γ t₀) * Real.exp (∫ τ in t₀..t, -8 * v * sigmaSq5 (γ τ)) :=
  eq_mul_exp_of_hasDerivWithinAt hI ht₀
    (continuousOn_const.mul (continuousOn_sigmaSq5_of_isODE5On hγ))
    fun _ ht ↦ hasDerivWithinAt_delta5_of_isODE5On hI hγ ht

/-- `Δ` is antitone along any 5D ODE solution on a convex interval `I` when `0 ≤ v`. -/
theorem antitoneOn_delta5 {v : ℝ} (hv : 0 ≤ v) {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) (hγ : IsODE5On v γ I) :
    AntitoneOn (fun τ ↦ delta5 (γ τ)) I := by
  have hd := fun (t : ℝ) (ht : t ∈ I) ↦ hasDerivWithinAt_delta5_of_isODE5On hI hγ ht
  refine antitoneOn_of_hasDerivWithinAt_nonpos hI (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t _ ↦ ?_
  have hsig : 0 ≤ sigmaSq5 (γ t) := by rw [sigmaSq5_def]; positivity
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsig) (delta5_nonneg (γ t))

theorem delta5_le_of_isODE5On {v : ℝ} (hv : 0 ≤ v) {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) (hγ : IsODE5On v γ I)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hle : t₀ ≤ t) :
    delta5 (γ t) ≤ delta5 (γ t₀) := antitoneOn_delta5 hv hI hγ ht₀ ht hle

/-- `Δ` is antitone along any constrained 6D Bianchi solution on a convex interval `I`
(`0 ≤ v`). -/
theorem antitoneOn_delta6 {v : ℝ} (hv : 0 ≤ v) {γ : ℝ → EuclideanSpace ℝ (Fin 6)}
    {I : Set ℝ} (hI : Convex ℝ I) (hγ : IsSolution6On v γ I) :
    AntitoneOn (fun τ ↦ delta6 (γ τ)) I := by
  simpa [Function.comp_def] using
    antitoneOn_delta5 hv hI (isSolution5On_comp_sixToMisner_of_isSolution6On hγ).isODE5On

end DeltaFunctional

/-! ### 2. Schur + AM-GM Curvature Lower Bound (`-Δ ≤ Ω_k ≤ 1`, `Σ² ≤ 1 + Δ`) -/

section CurvatureBounds

private theorem schur_deg3_sorted {A B C : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hBC : B ≤ C) :
    A * B * (A + B) + B * C * (B + C) + C * A * (C + A) ≤
      A ^ 3 + B ^ 3 + C ^ 3 + 3 * A * B * C := by
  have hnn : 0 ≤ A * (B - A) * (C - A) + (C - B) ^ 2 * (B + (C - A)) :=
    add_nonneg (mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hAB))
      (sub_nonneg.mpr (hAB.trans hBC))) (mul_nonneg (sq_nonneg _) (by linarith))
  linarith

private theorem schur_deg3_nonneg {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    A * B * (A + B) + B * C * (B + C) + C * A * (C + A) ≤
      A ^ 3 + B ^ 3 + C ^ 3 + 3 * A * B * C := by
  rcases le_total A B with hAB | hBA
  · rcases le_total B C with hBC | hCB
    · exact schur_deg3_sorted hA hAB hBC
    · rcases le_total A C with hAC | hCA
      · linarith [schur_deg3_sorted hA hAC hCB]
      · linarith [schur_deg3_sorted hC hCA hAB]
  · rcases le_total A C with hAC | hCA
    · linarith [schur_deg3_sorted hB hBA hAC]
    · rcases le_total B C with hBC | hCB
      · linarith [schur_deg3_sorted hB hBC hCA]
      · linarith [schur_deg3_sorted hC hCB hBA]

/-- Unconditional Schur + AM-GM lower bound `-Δ ≤ Ω_k` on 5D Misner phase space. -/
theorem neg_delta5_le_omegaK5 (y : EuclideanSpace ℝ (Fin 5)) : -delta5 y ≤ omegaK5 y := by
  have hcb : ∀ z : ℝ, (|z| ^ ((1 : ℝ) / 3)) ^ 3 = |z| := fun z ↦ by
    rw [← Real.rpow_natCast (|z| ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (abs_nonneg z)]; norm_num
  let a := |y 2| ^ ((1 : ℝ) / 3); let b := |y 3| ^ ((1 : ℝ) / 3); let c := |y 4| ^ ((1 : ℝ) / 3)
  have ha : 0 ≤ a := Real.rpow_nonneg (abs_nonneg _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (abs_nonneg _) _
  have hc : 0 ≤ c := Real.rpow_nonneg (abs_nonneg _) _
  have ha3 : a ^ 3 = |y 2| := hcb (y 2)
  have hb3 : b ^ 3 = |y 3| := hcb (y 3)
  have hc3 : c ^ 3 = |y 4| := hcb (y 4)
  have hsq : ∀ {z u : ℝ}, u ^ 3 = |z| → z ^ 2 = u ^ 6 := fun {z u} hu ↦ by
    rw [← sq_abs z, ← hu]; ring
  have hdel : delta5 y = 3 * a ^ 2 * b ^ 2 * c ^ 2 := by
    have habs : |y 2 * y 3 * y 4| = (a * b * c) ^ 3 := by
      rw [abs_mul, abs_mul, ← ha3, ← hb3, ← hc3]; ring
    rw [delta5_def, habs, ← Real.rpow_natCast (a * b * c) 3,
      ← Real.rpow_mul (mul_nonneg (mul_nonneg ha hb) hc),
      show (3 : ℕ) * ((2 : ℝ) / 3) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hschur := schur_deg3_nonneg (sq_nonneg a) (sq_nonneg b) (sq_nonneg c)
  have hp : ∀ {z₁ z₂ u₁ u₂ : ℝ},
      u₁ ^ 3 = |z₁| → u₂ ^ 3 = |z₂| → z₁ * z₂ ≤ u₁ ^ 3 * u₂ ^ 3 :=
    fun hu₁ hu₂ ↦ (le_abs_self _).trans (by rw [abs_mul, hu₁, hu₂])
  rw [omegaK5_def, hsq ha3, hsq hb3, hsq hc3, hdel]
  have : 0 ≤ a ^ 2 * b ^ 2 * (a - b) ^ 2 + b ^ 2 * c ^ 2 * (b - c) ^ 2 +
      c ^ 2 * a ^ 2 * (c - a) ^ 2 := by positivity
  linarith [hp ha3 hb3, hp hb3 hc3, hp hc3 ha3]

theorem omegaK5_add_delta5_nonneg (y : EuclideanSpace ℝ (Fin 5)) : 0 ≤ omegaK5 y + delta5 y := by
  linarith [neg_delta5_le_omegaK5 y]

theorem neg_delta6_le_omegaK6 (x : EuclideanSpace ℝ (Fin 6)) : -delta6 x ≤ omegaK6 x := by
  simpa using neg_delta5_le_omegaK5 (sixToMisner x)

theorem sigmaSq5_nonneg (y : EuclideanSpace ℝ (Fin 5)) : 0 ≤ sigmaSq5 y := by
  rw [sigmaSq5_def]; positivity

theorem sigmaSq6_nonneg (x : EuclideanSpace ℝ (Fin 6)) : 0 ≤ sigmaSq6 x := by
  rw [sigmaSq6_def]; positivity

theorem omegaK5_le_one_of_constraint5 {y : EuclideanSpace ℝ (Fin 5)}
    (hc : constraint5 y = 0) : omegaK5 y ≤ 1 := by
  rw [constraint5_def] at hc; linarith [sigmaSq5_nonneg y]

theorem sigmaSq5_le_one_add_delta5_of_constraint5 {y : EuclideanSpace ℝ (Fin 5)}
    (hc : constraint5 y = 0) : sigmaSq5 y ≤ 1 + delta5 y := by
  rw [constraint5_def] at hc; linarith [neg_delta5_le_omegaK5 y]

theorem abs_coord0_le_sqrt_one_add_delta5_of_constraint5 {y : EuclideanSpace ℝ (Fin 5)}
    (hc : constraint5 y = 0) : |y 0| ≤ Real.sqrt (1 + delta5 y) := by
  have hsig := sigmaSq5_le_one_add_delta5_of_constraint5 hc
  rw [sigmaSq5_def] at hsig; rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 1)])

theorem abs_coord1_le_sqrt_one_add_delta5_of_constraint5 {y : EuclideanSpace ℝ (Fin 5)}
    (hc : constraint5 y = 0) : |y 1| ≤ Real.sqrt (1 + delta5 y) := by
  have hsig := sigmaSq5_le_one_add_delta5_of_constraint5 hc
  rw [sigmaSq5_def] at hsig; rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 0)])

theorem omegaK6_le_one_of_hamiltonianConstraint6 {x : EuclideanSpace ℝ (Fin 6)}
    (hc : hamiltonianConstraint6 x = 0) : omegaK6 x ≤ 1 := by
  rw [hamiltonianConstraint6_def] at hc; linarith [sigmaSq6_nonneg x]

theorem sigmaSq6_le_one_add_delta6_of_hamiltonianConstraint6 {x : EuclideanSpace ℝ (Fin 6)}
    (hc : hamiltonianConstraint6 x = 0) : sigmaSq6 x ≤ 1 + delta6 x := by
  rw [hamiltonianConstraint6_def] at hc; linarith [neg_delta6_le_omegaK6 x]

theorem abs_sigma6_le_sqrt_six_mul_one_add_delta6 {x : EuclideanSpace ℝ (Fin 6)}
    (hc : hamiltonianConstraint6 x = 0) :
    |x 0| ≤ Real.sqrt (6 * (1 + delta6 x)) ∧
    |x 1| ≤ Real.sqrt (6 * (1 + delta6 x)) ∧
    |x 2| ≤ Real.sqrt (6 * (1 + delta6 x)) := by
  have hsig := sigmaSq6_le_one_add_delta6_of_hamiltonianConstraint6 hc
  rw [sigmaSq6_def] at hsig
  refine ⟨?_, ?_, ?_⟩ <;> {
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
  }

end CurvatureBounds

/-! ### 3. Global Forward Existence and Uniqueness on `[t₀, ∞)` for `v ∈ (0, 1)` -/

section GlobalExistence

/-- Norm bound `‖y‖ ≤ 3 M` on `EuclideanSpace ℝ (Fin 5)` from coordinatewise bounds
`|y i| ≤ M`. -/
theorem norm_euclidean_fin5_le_three_mul {y : EuclideanSpace ℝ (Fin 5)} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i : Fin 5, |y i| ≤ M) : ‖y‖ ≤ 3 * M := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * M), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_five]
  have hsq : ∀ i : Fin 5, ‖y i‖ ^ 2 ≤ M ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  linarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, sq_nonneg M]

private theorem finite_time_ball_bound_of_isODE5On {v : ℝ} (hv : 0 ≤ v) {T : ℝ} (hT : 0 < T)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsODE5On v γ (Ico 0 T))
    (hcon0 : constraint5 (γ 0) = 0) :
    let B : ℝ := 1 + delta5 (γ 0)
    let M₀ : ℝ := max (Real.sqrt B) (max |γ 0 2| (max |γ 0 3| |γ 0 4|))
    let R : ℝ := 3 * (M₀ * Real.exp (6 * Real.sqrt B * T))
    ∀ t ∈ Ico 0 T, γ t ∈ Metric.closedBall 0 R := by
  intro B M₀ R t ht
  have hI : Convex ℝ (Ico 0 T) := convex_Ico 0 T
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hsol := isSolution5On_of_isODE5On hI h0 hγ hcon0
  have hB_pos : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
  have hM₀_nn : 0 ≤ M₀ := hB_pos.trans (le_max_left _ _)
  have hsh : ∀ τ ∈ Ico 0 T, |γ τ 0| ≤ Real.sqrt B ∧ |γ τ 1| ≤ Real.sqrt B := fun τ hτ ↦ by
    have hdel := delta5_le_of_isODE5On hv hI hγ h0 hτ hτ.1
    have hcon := (hsol τ hτ).2
    exact ⟨(abs_coord0_le_sqrt_one_add_delta5_of_constraint5 hcon).trans
        (Real.sqrt_le_sqrt (by dsimp [B]; linarith)),
      (abs_coord1_le_sqrt_one_add_delta5_of_constraint5 hcon).trans
        (Real.sqrt_le_sqrt (by dsimp [B]; linarith))⟩
  have hc := continuousOn_euclidean_iff.mp fun τ hτ ↦ (hγ τ hτ).continuousWithinAt
  have hs := continuousOn_sigmaSq5_of_isODE5On hγ
  have hrt3 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hexp : ∀ (a : ℝ → ℝ) (i : Fin 5), ContinuousOn a (Ico 0 T) →
      (∀ τ ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ γ s i) (a τ * γ τ i) (Ico 0 T) τ) →
      (∀ τ ∈ Ico 0 T, a τ ≤ 6 * Real.sqrt B) → |γ 0 i| ≤ M₀ →
      |γ t i| ≤ M₀ * Real.exp (6 * Real.sqrt B * T) := by
    intro a i ha hdi ha_le hi0
    rw [eq_mul_exp_of_hasDerivWithinAt hI h0 ha hdi t ht, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hint : ∫ τ in 0..t, a τ ≤ ∫ _ in 0..t, 6 * Real.sqrt B :=
      intervalIntegral.integral_mono_on ht.1
        (ha.mono (by simpa [uIcc_of_le ht.1] using hsub)).intervalIntegrable
        intervalIntegrable_const fun τ hτ ↦ ha_le τ (hsub hτ)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    exact mul_le_mul hi0 (Real.exp_le_exp.mpr (hint.trans (by nlinarith [ht.1, ht.2, hB_pos])))
      (Real.exp_nonneg _) hM₀_nn
  have h1_exp : 1 ≤ Real.exp (6 * Real.sqrt B * T) := Real.one_le_exp (by nlinarith [hT, hB_pos])
  have hM₀_le : M₀ ≤ M₀ * Real.exp (6 * Real.sqrt B * T) := by nlinarith
  have hcoord : ∀ i : Fin 5, |γ t i| ≤ M₀ * Real.exp (6 * Real.sqrt B * T) := fun i ↦ by
    match i with
    | 0 => exact le_trans (hsh t ht).1 (le_trans (le_max_left _ _) hM₀_le)
    | 1 => exact le_trans (hsh t ht).2 (le_trans (le_max_left _ _) hM₀_le)
    | 2 =>
      refine hexp (fun τ ↦ -2 * (2 * v * sigmaSq5 (γ τ) - 2 * γ τ 0)) 2
        (continuousOn_const.mul
          ((continuousOn_const.mul hs).sub (continuousOn_const.mul (hc 0))))
        (fun τ hτ ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ τ hτ)) 2).congr_deriv
          (by simp [bianchi5VF_apply, Matrix.cons_val])) (fun τ hτ ↦ ?_)
        ((le_max_left _ _).trans (le_max_right _ _))
      nlinarith [(abs_le.mp (hsh τ hτ).1).2, sigmaSq5_nonneg (γ τ)]
    | 3 =>
      refine hexp (fun τ ↦ -2 * (2 * v * sigmaSq5 (γ τ) + γ τ 0 + Real.sqrt 3 * γ τ 1)) 3
        (continuousOn_const.mul (((continuousOn_const.mul hs).add (hc 0)).add
          (continuousOn_const.mul (hc 1))))
        (fun τ hτ ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ τ hτ)) 3).congr_deriv
          (by simp [bianchi5VF_apply, Matrix.cons_val])) (fun τ hτ ↦ ?_)
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      nlinarith [(abs_le.mp (hsh τ hτ).1).1, (abs_le.mp (hsh τ hτ).2).1,
        sigmaSq5_nonneg (γ τ), Real.sqrt_nonneg 3]
    | 4 =>
      refine hexp (fun τ ↦ -2 * (2 * v * sigmaSq5 (γ τ) + γ τ 0 - Real.sqrt 3 * γ τ 1)) 4
        (continuousOn_const.mul (((continuousOn_const.mul hs).add (hc 0)).sub
          (continuousOn_const.mul (hc 1))))
        (fun τ hτ ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ τ hτ)) 4).congr_deriv
          (by simp [bianchi5VF_apply, Matrix.cons_val])) (fun τ hτ ↦ ?_)
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      nlinarith [(abs_le.mp (hsh τ hτ).1).1, (abs_le.mp (hsh τ hτ).2).2,
        sigmaSq5_nonneg (γ τ), Real.sqrt_nonneg 3]
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_euclidean_fin5_le_three_mul (mul_nonneg hM₀_nn (Real.exp_nonneg _)) hcoord

private theorem existsUnique_globalForward_of_constraint5_zero {v : ℝ} (hv : 0 ≤ v)
    (t₀ : ℝ) {y₀ : EuclideanSpace ℝ (Fin 5)} (hcon0 : constraint5 y₀ = 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
      γ t₀ = y₀ ∧ IsSolution5On v γ (Ici t₀) ∧
      (∀ t ∈ Ici t₀, HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 5), δ t₀ = y₀ →
        IsODE5On v δ (Ici t₀) → EqOn δ γ (Ici t₀) := by
  have hv_c1 : ContDiffOn ℝ 1 (bianchi5VF v) univ :=
    (contDiff_bianchi5VF v).contDiffOn.of_le le_top
  obtain ⟨J, γ₀, hJ_open, hJ_ord, h0J, hγ₀0, hγ₀_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv_c1 (mem_univ y₀)
  have hunb : ¬ BddAbove J := fun hbdd ↦ by
    have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    have hb_pos : 0 < sSup J :=
      lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
    have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
      exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
    have htrap := finite_time_ball_bound_of_isODE5On hv hb_pos
      (fun t ht ↦ (hγ₀_sol t (hIco_sub ht)).2.hasDerivWithinAt) (hγ₀0.symm ▸ hcon0)
    set R := 3 * (max (Real.sqrt (1 + delta5 (γ₀ 0)))
      (max |γ₀ 0 2| (max |γ₀ 0 3| |γ₀ 0 4|)) *
      Real.exp (6 * Real.sqrt (1 + delta5 (γ₀ 0)) * sSup J))
    obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
      (hescape hbdd (Metric.closedBall 0 R) (isCompact_closedBall 0 R) (subset_univ _))).exists
    exact ht_notK (htrap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
  have hIci_sub : Ici (0 : ℝ) ⊆ J := fun s hs ↦ by
    obtain ⟨u, hu, hsu⟩ := not_bddAbove_iff.mp hunb s
    exact hJ_ord.out h0J hu ⟨hs, hsu.le⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ γ₀ (t - t₀)
  have hγt₀ : γ t₀ = y₀ := by simp [γ, hγ₀0]
  have hγ_deriv : ∀ t ∈ Ici t₀, HasDerivAt γ (bianchi5VF v (γ t)) t := fun t ht ↦ by
    rw [hasDerivAt_euclidean_iff]
    intro i
    have hi :=
      (hasDerivAt_euclidean_iff.mp (hγ₀_sol (t - t₀) (hIci_sub (sub_nonneg.mpr ht))).2) i
    exact (hi.comp t ((hasDerivAt_id' t).sub_const t₀)).congr_deriv (mul_one _)
  have hγ_sol : IsSolution5On v γ (Ici t₀) :=
    isSolution5On_of_isODE5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀)
      (fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt) (hγt₀.symm ▸ hcon0)
  refine ⟨γ, hγt₀, hγ_sol, hγ_deriv, fun δ hδ0 hδ t ht ↦ ?_⟩
  let δ₀ : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ δ (t₀ + s)
  have hδ₀_ode : ∀ s ∈ Ici (0 : ℝ), δ₀ s ∈ (univ : Set (EuclideanSpace ℝ (Fin 5))) ∧
      HasDerivWithinAt δ₀ (bianchi5VF v (δ₀ s)) (Ici 0) s := fun s hs ↦ by
    have hmaps : MapsTo (fun u : ℝ ↦ t₀ + u) (Ici 0) (Ici t₀) :=
      fun u hu ↦ le_add_of_nonneg_right hu
    refine ⟨trivial, hasDerivWithinAt_euclidean_iff.mpr fun i ↦ ?_⟩
    have hi := (hasDerivWithinAt_euclidean_iff.mp (hδ (t₀ + s) (hmaps hs))) i
    exact (hi.comp s (((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt) hmaps).congr_deriv
      (mul_one _)
  have hγ₀_ode : ∀ s ∈ Ici (0 : ℝ), γ₀ s ∈ (univ : Set (EuclideanSpace ℝ (Fin 5))) ∧
      HasDerivWithinAt γ₀ (bianchi5VF v (γ₀ s)) (Ici 0) s :=
    fun s hs ↦ ⟨trivial, (hγ₀_sol s (hIci_sub hs)).2.hasDerivWithinAt⟩
  have heq := ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv_c1 hδ₀_ode hγ₀_ode
    (by simp [δ₀, hδ0, hγ₀0]) (sub_nonneg.mpr ht)
  simpa [δ₀, γ] using heq

/-- **Global forward existence and uniqueness (5D Misner variables)**: for `v ∈ (0, 1)` and any
initial state `y₀ ∈ BianchiVIII5 ∪ BianchiIX5` at time `t₀`, there exists a unique forward
trajectory `γ` on `[t₀, ∞)` starting at `y₀`, solving the constrained 5D Misner ODEs, remaining in
`BianchiVIII5 ∪ BianchiIX5`, and satisfying `-Δ ≤ Ω_k ≤ 1` and `Σ² ≤ 1 + Δ ≤ 1 + Δ(t₀)`. -/
theorem existsUnique_globalForward_bianchi5 {v : ℝ} (hv : v ∈ Ioo 0 1) (t₀ : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ BianchiVIII5 ∪ BianchiIX5) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
      γ t₀ = y₀ ∧ IsSolution5On v γ (Ici t₀) ∧
      (∀ t ∈ Ici t₀, γ t ∈ BianchiVIII5 ∪ BianchiIX5 ∧
        HasDerivAt γ (bianchi5VF v (γ t)) t ∧ delta5 (γ t) ≤ delta5 y₀ ∧
        -delta5 (γ t) ≤ omegaK5 (γ t) ∧ omegaK5 (γ t) ≤ 1 ∧
        sigmaSq5 (γ t) ≤ 1 + delta5 (γ t)) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 5), δ t₀ = y₀ →
        IsODE5On v δ (Ici t₀) → EqOn δ γ (Ici t₀) := by
  have hcon0 : constraint5 y₀ = 0 := by rcases hy₀ with h | h <;> exact h.1
  obtain ⟨γ, hγ0, hγ_sol, hγ_deriv, huniq⟩ :=
    existsUnique_globalForward_of_constraint5_zero hv.1.le t₀ hcon0
  refine ⟨γ, hγ0, hγ_sol, fun t ht ↦ ?_, huniq⟩
  have hmem : γ t ∈ BianchiVIII5 ∪ BianchiIX5 := by
    rcases hy₀ with h8 | h9
    · exact Or.inl (mem_bianchiVIII5_of_isSolution5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀)
        hγ_sol (hγ0.symm ▸ h8) t ht)
    · exact Or.inr (mem_bianchiIX5_of_isSolution5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀)
        hγ_sol (hγ0.symm ▸ h9) t ht)
  have hdel : delta5 (γ t) ≤ delta5 y₀ := by
    rw [← hγ0]; exact delta5_le_of_isODE5On hv.1.le (convex_Ici t₀) hγ_sol.isODE5On
      (le_rfl : t₀ ∈ Ici t₀) ht ht
  have hcon : constraint5 (γ t) = 0 := (hγ_sol t ht).2
  exact ⟨hmem, hγ_deriv t ht, hdel, neg_delta5_le_omegaK5 (γ t),
    omegaK5_le_one_of_constraint5 hcon, sigmaSq5_le_one_add_delta5_of_constraint5 hcon⟩

/-- **Global forward existence and uniqueness (6D variables)**: for `v ∈ (0, 1)` and any initial
state `x₀ ∈ BianchiVIII6 ∪ BianchiIX6` at time `t₀`, there exists a unique forward trajectory `γ`
on `[t₀, ∞)` starting at `x₀`, solving the constrained 6D Bianchi ODEs, remaining in
`BianchiVIII6 ∪ BianchiIX6`, and satisfying `-Δ ≤ Ω_k ≤ 1` and `Σ² ≤ 1 + Δ ≤ 1 + Δ(t₀)`. -/
theorem existsUnique_globalForward_bianchi6 {v : ℝ} (hv : v ∈ Ioo 0 1) (t₀ : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ BianchiVIII6 ∪ BianchiIX6) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 6),
      γ t₀ = x₀ ∧ IsSolution6On v γ (Ici t₀) ∧
      (∀ t ∈ Ici t₀, γ t ∈ BianchiVIII6 ∪ BianchiIX6 ∧
        HasDerivAt γ (bianchi6VF v (γ t)) t ∧ delta6 (γ t) ≤ delta6 x₀ ∧
        -delta6 (γ t) ≤ omegaK6 (γ t) ∧ omegaK6 (γ t) ≤ 1 ∧
        sigmaSq6 (γ t) ≤ 1 + delta6 (γ t)) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 6), δ t₀ = x₀ →
        IsODE6On v δ (Ici t₀) → EqOn δ γ (Ici t₀) := by
  have hham0 : hamiltonianConstraint6 x₀ = 0 := by rcases hx₀ with h | h <;> exact h.1
  have htr0 : traceConstraint6 x₀ = 0 := by rcases hx₀ with h | h <;> exact h.2.1
  let y₀ : EuclideanSpace ℝ (Fin 5) := sixToMisner x₀
  have hmy₀ : misnerToSix y₀ = x₀ := misnerToSix_sixToMisner htr0
  have hy₀ : y₀ ∈ BianchiVIII5 ∪ BianchiIX5 := by
    rcases hx₀ with h8 | h9
    · exact Or.inl (mem_bianchiVIII6_misnerToSix_iff.mp (hmy₀.symm ▸ h8))
    · exact Or.inr (mem_bianchiIX6_misnerToSix_iff.mp (hmy₀.symm ▸ h9))
  obtain ⟨γ₅, hγ₅0, hγ₅_sol, hγ₅_props, huniq₅⟩ :=
    existsUnique_globalForward_bianchi5 hv t₀ hy₀
  let γ : ℝ → EuclideanSpace ℝ (Fin 6) := misnerToSix ∘ γ₅
  have hγ0 : γ t₀ = x₀ := by simp [γ, hγ₅0, hmy₀]
  have hγ_sol : IsSolution6On v γ (Ici t₀) := isSolution6On_comp_misnerToSix_iff.mpr hγ₅_sol
  refine ⟨γ, hγ0, hγ_sol, fun t ht ↦ ?_, fun δ hδ0 hδ t ht ↦ ?_⟩
  · obtain ⟨hm5, hd5, hdel5, hom1, hom2, hsig5⟩ := hγ₅_props t ht
    have hm6 : γ t ∈ BianchiVIII6 ∪ BianchiIX6 := by
      rcases hm5 with h8 | h9
      · exact Or.inl (mem_bianchiVIII6_misnerToSix_iff.mpr h8)
      · exact Or.inr (mem_bianchiIX6_misnerToSix_iff.mpr h9)
    have hd6 : HasDerivAt γ (bianchi6VF v (γ t)) t := by
      simpa [γ] using misnerToSix.hasFDerivAt.comp_hasDerivAt t hd5
    exact ⟨hm6, hd6, by simpa [γ, y₀] using hdel5, by simpa [γ] using hom1,
      by simpa [γ] using hom2, by simpa [γ] using hsig5⟩
  · have hδ_sol : IsSolution6On v δ (Ici t₀) :=
      isSolution6On_of_isODE6On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀) hδ
        (hδ0.symm ▸ hham0) (hδ0.symm ▸ htr0)
    have heq5 := huniq₅ (sixToMisner ∘ δ) (by simp [hδ0, y₀])
      (isSolution5On_comp_sixToMisner_of_isSolution6On hδ_sol).isODE5On ht
    calc δ t = misnerToSix ((sixToMisner ∘ δ) t) :=
          (misnerToSix_sixToMisner (hδ_sol t ht).2.2).symm
      _ = misnerToSix (γ₅ t) := congrArg misnerToSix heq5
      _ = γ t := rfl

end GlobalExistence

end Papers.arxiv_2603_13104
