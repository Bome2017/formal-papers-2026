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
import PaperLib.Analysis.ODE.TwoSidedLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bianchi Type VII₀ Geometry, Global Existence, and Boundedness in Hořava Gravity

Foundational geometry, derivative identities, global two-sided existence/uniqueness, and
forward/backward boundedness estimates for the dominant vacuum Bianchi type `VII₀` subsystem in
Hořava gravity under standard Lean axioms (`main.tex`).

Subcritical and critical limit sets reside in `Papers.arxiv_2603_13104.BianchiVII0Limit`, and
supercritical limit sets together with the full `BianchiVII0Five` classification reside in
`Papers.arxiv_2603_13104.BianchiVII0Super`.

## Main declarations

* **Period-2 heteroclinic chains & ratios**: `period2CycleVII05`, `period2CycleVII0All5`,
  `fVII0Ratio`, `wVII0`.
* **Geometry, derivatives & continuity**: `vii0_bounds_of_constraint`,
  `hasDerivWithinAt_vii0_combinations`, `hasDerivWithinAt_fVII0Ratio`, `hasDerivWithinAt_wVII0`,
  `antitoneOn_fVII0Ratio`, `continuous_coord5`, `continuous_sigmaSq5`, `continuous_constraint5`.
* **Global existence & boundedness**: `lrsPlus5_orbit_eq`, `lrsMinus5_orbit_eq`,
  `existsUnique_global_bianchiVII0Pos1`, `existsUnique_global_bianchiVII0`,
  `isBounded_forward_bianchiVII0Pos1_of_not_lrsMinus`,
  `isBounded_backward_bianchiVII0Pos1_subcritical`.

## Source correspondence & errata

* `main.tex`: `\label{constrVIVII}`,
  `\label{lem:genVIVIIalpha}`. Errata: none.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

/-! ### 1. Period-2 Cycle, `BianchiVII0Pos1Five` Geometry, and Monotone Ratio `F_VII` -/

section GeometryAndDerivatives

/-- `VII₀`-closure period-2 heteroclinic cycle on `Σ₊ = -1 / (2v)` with `N₁ = 0`, `N₂, N₃ ≥ 0`,
and `N₂ N₃ = 0`. -/
def period2CycleVII05 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 0 = -1 / (2 * v) ∧ y 2 = 0 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧ y 3 * y 4 = 0}

theorem period2CycleVII05_def (v : ℝ) :
    period2CycleVII05 v = {y | constraint5 y = 0 ∧ y 0 = -1 / (2 * v) ∧ y 2 = 0 ∧
      0 ≤ y 3 ∧ 0 ≤ y 4 ∧ y 3 * y 4 = 0} := by rfl

@[simp, grind =] theorem mem_period2CycleVII05_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ period2CycleVII05 v ↔ constraint5 y = 0 ∧ y 0 = -1 / (2 * v) ∧ y 2 = 0 ∧
      0 ≤ y 3 ∧ 0 ≤ y 4 ∧ y 3 * y 4 = 0 := by rfl

theorem period2CycleVII05_subset_period2Cycle5 (v : ℝ) :
    period2CycleVII05 v ⊆ period2Cycle5 v := fun _ hy ↦ ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.2.2⟩

/-- Full `ℤ₂ × D₃` orbit of `period2CycleVII05 v` across all three slots and both signs. -/
def period2CycleVII0All5 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | y ∈ period2CycleVII05 v ∨ negN5 y ∈ period2CycleVII05 v ∨
    cycle5 y ∈ period2CycleVII05 v ∨ negN5 (cycle5 y) ∈ period2CycleVII05 v ∨
    cycle5.symm y ∈ period2CycleVII05 v ∨ negN5 (cycle5.symm y) ∈ period2CycleVII05 v}

theorem period2CycleVII0All5_def (v : ℝ) :
    period2CycleVII0All5 v = {y | y ∈ period2CycleVII05 v ∨ negN5 y ∈ period2CycleVII05 v ∨
      cycle5 y ∈ period2CycleVII05 v ∨ negN5 (cycle5 y) ∈ period2CycleVII05 v ∨
      cycle5.symm y ∈ period2CycleVII05 v ∨ negN5 (cycle5.symm y) ∈ period2CycleVII05 v} := by rfl

@[simp, grind =] theorem mem_period2CycleVII0All5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ period2CycleVII0All5 v ↔ y ∈ period2CycleVII05 v ∨ negN5 y ∈ period2CycleVII05 v ∨
      cycle5 y ∈ period2CycleVII05 v ∨ negN5 (cycle5 y) ∈ period2CycleVII05 v ∨
      cycle5.symm y ∈ period2CycleVII05 v ∨ negN5 (cycle5.symm y) ∈ period2CycleVII05 v := by rfl

theorem period2CycleVII05_subset_bianchiI_union_bianchiII (v : ℝ) :
    period2CycleVII05 v ⊆ kasnerCircle5 ∪ BianchiII5 := fun y hy ↦ by
  rcases mem_period2CycleVII05_iff.mp hy with ⟨hc, _, h2, _, _, h34⟩
  rcases mul_eq_zero.mp h34 with h30 | h40
  · exact (em (y 4 = 0)).elim (fun h40' ↦ Or.inl (kasnerCircle5_eq_bianchiI5.symm ▸
      ⟨hc, h2, h30, h40'⟩)) fun h40' ↦ Or.inr ⟨hc, Or.inr (Or.inr ⟨h2, h30, h40'⟩)⟩
  · exact (em (y 3 = 0)).elim (fun h30' ↦ Or.inl (kasnerCircle5_eq_bianchiI5.symm ▸
      ⟨hc, h2, h30', h40⟩)) fun h30' ↦ Or.inr ⟨hc, Or.inr (Or.inl ⟨h2, h30', h40⟩)⟩

theorem mem_period2CycleVII05_swap23Five_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ period2CycleVII05 v ↔ y ∈ period2CycleVII05 v := by
  simp only [mem_period2CycleVII05_iff, constraint5_swap23Five, swap23Five_apply, Matrix.cons_val,
    mul_comm]; tauto

theorem vii0_constraint_eq {y : EuclideanSpace ℝ (Fin 5)} (hc : constraint5 y = 0)
    (h2 : y 2 = 0) : y 0 ^ 2 + y 1 ^ 2 + (y 3 - y 4) ^ 2 = 1 := by
  rw [constraint5_def, sigmaSq5_def, omegaK5_def, h2] at hc; linarith

theorem vii0_constraint_of_mem {y : EuclideanSpace ℝ (Fin 5)} (hy : y ∈ BianchiVII0Pos1Five) :
    y 0 ^ 2 + y 1 ^ 2 + (y 3 - y 4) ^ 2 = 1 := vii0_constraint_eq hy.1 hy.2.1

theorem vii0_bounds_of_constraint {y : EuclideanSpace ℝ (Fin 5)}
    (hc : constraint5 y = 0) (h2 : y 2 = 0) :
    sigmaSq5 y ≤ 1 ∧ y 0 ^ 2 ≤ 1 ∧ y 1 ^ 2 ≤ 1 ∧ (y 3 - y 4) ^ 2 ≤ 1 ∧
      |y 0| ≤ 1 ∧ |y 1| ≤ 1 ∧ |y 3 - y 4| ≤ 1 := by
  have heq := vii0_constraint_eq hc h2
  have hsig : sigmaSq5 y ≤ 1 := by rw [sigmaSq5_def]; nlinarith [sq_nonneg (y 3 - y 4)]
  have h0 : y 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 3 - y 4)]
  have h1 : y 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 3 - y 4)]
  have h34 : (y 3 - y 4) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  exact ⟨hsig, h0, h1, h34, abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

theorem mem_lrsPlus5_iff_zero_eq_one_of_vii0Pos1 {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVII0Pos1Five) : y ∈ LRSPlus5 ↔ y 0 = 1 := by
  refine ⟨fun h ↦ h.1, fun h0 ↦ ?_⟩
  have heq := vii0_constraint_of_mem hy; rw [h0] at heq
  exact ⟨h0, by nlinarith [sq_nonneg (y 1), sq_nonneg (y 3 - y 4)], hy.2.1,
    by nlinarith [sq_nonneg (y 1), sq_nonneg (y 3 - y 4)], hy.2.2.1.ne'⟩

theorem mem_lrsMinus5_iff_zero_eq_neg_one_of_vii0Pos1 {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVII0Pos1Five) : y ∈ LRSMinus5 ↔ y 0 = -1 := by
  refine ⟨fun h ↦ h.1, fun h0 ↦ ?_⟩
  have heq := vii0_constraint_of_mem hy; rw [h0] at heq
  exact ⟨h0, by nlinarith [sq_nonneg (y 1), sq_nonneg (y 3 - y 4)], hy.2.1,
    by nlinarith [sq_nonneg (y 1), sq_nonneg (y 3 - y 4)], hy.2.2.1.ne'⟩

theorem not_mem_lrs_iff_abs_lt_one_of_vii0Pos1 {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVII0Pos1Five) : y ∉ LRSPlus5 ∪ LRSMinus5 ↔ |y 0| < 1 := by
  rw [mem_union, mem_lrsPlus5_iff_zero_eq_one_of_vii0Pos1 hy,
    mem_lrsMinus5_iff_zero_eq_neg_one_of_vii0Pos1 hy, abs_lt]
  have habs := abs_le.mp (vii0_bounds_of_constraint hy.1 hy.2.1).2.2.2.2.1
  exact ⟨fun h ↦ ⟨lt_of_le_of_ne habs.1 (fun he ↦ h (Or.inr he.symm)),
    lt_of_le_of_ne habs.2 (fun he ↦ h (Or.inl he))⟩, by rintro ⟨h1, h2⟩ (he | he) <;> linarith⟩

theorem bianchi5VF_zero_of_n1_eq_zero {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hc : constraint5 y = 0) (h2 : y 2 = 0) :
    bianchi5VF v y 0 = 2 * (1 - sigmaSq5 y) * (2 * v * y 0 + 1) := by
  have heq := vii0_constraint_eq hc h2
  simp only [bianchi5VF_apply, Matrix.cons_val, shearForcePlus5_def, sigmaSq5_def, h2]
  linear_combination 2 * heq

theorem bianchi5VF_one_of_n1_eq_zero {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} (h2 : y 2 = 0) :
    bianchi5VF v y 1 =
      4 * v * (1 - sigmaSq5 y) * y 1 + 2 * Real.sqrt 3 * (y 3 - y 4) * (y 3 + y 4) := by
  simp only [bianchi5VF_apply, Matrix.cons_val, shearForceMinus5_def, h2]; ring

/-- Monotone ratio `F_VII(y) := N₂ N₃ / (1 - Σ₊²)` on non-LRS `VII₀` states. -/
noncomputable def fVII0Ratio (y : EuclideanSpace ℝ (Fin 5)) : ℝ := y 3 * y 4 / (1 - y 0 ^ 2)

theorem fVII0Ratio_def (y : EuclideanSpace ℝ (Fin 5)) :
    fVII0Ratio y = y 3 * y 4 / (1 - y 0 ^ 2) := by rfl

theorem hasDerivWithinAt_vii0_combinations {v : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} {t : ℝ}
    (ht : HasDerivWithinAt γ (bianchi5VF v (γ t)) I t)
    (hc : constraint5 (γ t) = 0) (h2 : γ t 2 = 0) :
    HasDerivWithinAt (fun τ ↦ γ τ 0)
        (2 * (1 - sigmaSq5 (γ t)) * (2 * v * γ t 0 + 1)) I t ∧
      HasDerivWithinAt (fun τ ↦ γ τ 1)
        (4 * v * (1 - sigmaSq5 (γ t)) * γ t 1 +
          2 * Real.sqrt 3 * (γ t 3 - γ t 4) * (γ t 3 + γ t 4)) I t ∧
      HasDerivWithinAt (fun τ ↦ γ τ 3 - γ τ 4)
        (-2 * (2 * v * sigmaSq5 (γ t) + γ t 0) * (γ t 3 - γ t 4) -
          2 * Real.sqrt 3 * γ t 1 * (γ t 3 + γ t 4)) I t ∧
      HasDerivWithinAt (fun τ ↦ γ τ 3 + γ τ 4)
        (-2 * (2 * v * sigmaSq5 (γ t) + γ t 0) * (γ t 3 + γ t 4) -
          2 * Real.sqrt 3 * γ t 1 * (γ t 3 - γ t 4)) I t ∧
      HasDerivWithinAt (fun τ ↦ γ τ 3 * γ τ 4)
        (-4 * (2 * v * sigmaSq5 (γ t) + γ t 0) * (γ t 3 * γ t 4)) I t := by
  have hd := hasDerivWithinAt_euclidean_iff.mp ht
  refine ⟨(hd 0).congr_deriv (bianchi5VF_zero_of_n1_eq_zero hc h2),
    (hd 1).congr_deriv (bianchi5VF_one_of_n1_eq_zero h2), ((hd 3).sub (hd 4)).congr_deriv ?_,
    ((hd 3).add (hd 4)).congr_deriv ?_, ((hd 3).mul (hd 4)).congr_deriv ?_⟩ <;>
    (simp only [bianchi5VF_apply, Matrix.cons_val]; ring)

theorem hasDerivWithinAt_fVII0Ratio {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt γ (bianchi5VF v (γ t)) I t)
    (hc : constraint5 (γ t) = 0) (h2 : γ t 2 = 0) (h0 : 1 - (γ t 0) ^ 2 ≠ 0) :
    HasDerivWithinAt (fun τ ↦ fVII0Ratio (γ τ))
      (-4 * (γ t 1) ^ 2 * (2 * v + γ t 0) / (1 - (γ t 0) ^ 2) * fVII0Ratio (γ t)) I t := by
  obtain ⟨hd0, -, -, -, hdP⟩ := hasDerivWithinAt_vii0_combinations ht hc h2
  have hden : HasDerivWithinAt (fun τ ↦ 1 - (γ τ 0) ^ 2)
      (-4 * γ t 0 * (1 - sigmaSq5 (γ t)) * (2 * v * γ t 0 + 1)) I t :=
    ((hasDerivWithinAt_const t I 1).sub (hd0.pow 2)).congr_deriv (by ring)
  refine (hdP.div hden h0).congr_deriv ?_
  simp only [fVII0Ratio_def, sigmaSq5_def]; field_simp [h0]; ring

theorem continuous_coord5 (i : Fin 5) :
    Continuous (fun y : EuclideanSpace ℝ (Fin 5) ↦ y i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) i

theorem continuous_sigmaSq5 : Continuous sigmaSq5 :=
  ((continuous_coord5 0).pow 2).add ((continuous_coord5 1).pow 2)

theorem continuous_constraint5 : Continuous constraint5 := by
  have homk : Continuous omegaK5 := by
    rw [funext omegaK5_def]
    exact ((((((continuous_coord5 2).pow 2).add ((continuous_coord5 3).pow 2)).add
      ((continuous_coord5 4).pow 2)).sub
      ((continuous_const.mul (continuous_coord5 2)).mul (continuous_coord5 3))).sub
      ((continuous_const.mul (continuous_coord5 3)).mul (continuous_coord5 4))).sub
      ((continuous_const.mul (continuous_coord5 4)).mul (continuous_coord5 2))
  rw [funext constraint5_def]; exact (continuous_const.sub continuous_sigmaSq5).sub homk

end GeometryAndDerivatives

/-! ### 2. `LRS±` Exact Orbits, Global Existence, and Forward Boundedness -/

section GlobalExistenceAndBoundedness

theorem lrsPlus5_orbit_eq {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I)
    (hm : γ t₀ ∈ LRSPlus5) {t : ℝ} (ht : t ∈ I) :
    γ t 0 = 1 ∧ γ t 1 = 0 ∧ γ t 2 = 0 ∧ γ t 3 = γ t 4 ∧
      γ t 3 = γ t₀ 3 * Real.exp (-4 * (v + 1 / 2) * (t - t₀)) := by
  have hmem := mem_lrsPlus5_of_isODE5On hI ht₀ hγ hm
  obtain ⟨h0, h1, h2, h34, _⟩ := hmem t ht
  have hd := eq_mul_exp_of_hasDerivWithinAt (a := fun _ ↦ -4 * (v + 1 / 2)) hI ht₀
    continuousOn_const (fun τ hτ ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ τ hτ)) 3).congr_deriv
      (by obtain ⟨hτ0, hτ1, _, _, _⟩ := hmem τ hτ
          simp only [bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def, hτ0, hτ1]; ring)) t ht
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀)] at hd
  exact ⟨h0, h1, h2, h34, hd⟩

theorem lrsMinus5_orbit_eq {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I)
    (hm : γ t₀ ∈ LRSMinus5) {t : ℝ} (ht : t ∈ I) :
    γ t 0 = -1 ∧ γ t 1 = 0 ∧ γ t 2 = 0 ∧ γ t 3 = γ t 4 ∧
      γ t 3 = γ t₀ 3 * Real.exp (-4 * (v - 1 / 2) * (t - t₀)) := by
  have hmem := mem_lrsMinus5_of_isODE5On hI ht₀ hγ hm
  obtain ⟨h0, h1, h2, h34, _⟩ := hmem t ht
  have hd := eq_mul_exp_of_hasDerivWithinAt (a := fun _ ↦ -4 * (v - 1 / 2)) hI ht₀
    continuousOn_const (fun τ hτ ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ τ hτ)) 3).congr_deriv
      (by obtain ⟨hτ0, hτ1, _, _, _⟩ := hmem τ hτ
          simp only [bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def, hτ0, hτ1]; ring)) t ht
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀)] at hd
  exact ⟨h0, h1, h2, h34, hd⟩

private theorem norm_le_of_vii0_interval {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) (h0I : (0 : ℝ) ∈ I) (hγ : IsODE5On v γ I)
    (hc0 : constraint5 (γ 0) = 0) (hn10 : γ 0 2 = 0) {T t : ℝ} (ht : t ∈ I) (htT : |t| ≤ T) :
    ‖γ t‖ ≤ 2 + (|γ 0 3| + |γ 0 4|) * Real.exp (2 * (2 * |v| + 4) * T) := by
  have hsol := isSolution5On_of_isODE5On hI h0I hγ hc0
  have hn1 := n1_eq_zero_of_isODE5On hI h0I hγ hn10
  have hc_cont := continuousOn_euclidean_iff.mp fun τ hτ ↦ (hγ τ hτ).continuousWithinAt
  have hs_cont := continuousOn_sigmaSq5_of_isODE5On hγ
  have hb (τ : ℝ) (hτ : τ ∈ I) := vii0_bounds_of_constraint (hsol τ hτ).2 (hn1 τ hτ)
  have hrt3 : Real.sqrt 3 ≤ 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
  let K : ℝ := 2 * (2 * |v| + 4)
  have hK0 : 0 ≤ K := by positivity
  have hcoord_bd : ∀ (i : Fin 5) (sgn : ℝ), |sgn| = 1 →
      (∀ τ ∈ I, HasDerivWithinAt (fun s ↦ γ s i)
        (-2 * (2 * v * sigmaSq5 (γ τ) + γ τ 0 + sgn * (Real.sqrt 3 * γ τ 1)) * γ τ i) I τ) →
      |γ t i| ≤ |γ 0 i| * Real.exp (K * T) := fun i sgn hsgn hd_i ↦ by
    let a : ℝ → ℝ := fun τ ↦ -2 * (2 * v * sigmaSq5 (γ τ) + γ τ 0 + sgn * (Real.sqrt 3 * γ τ 1))
    have hexp := eq_mul_exp_of_hasDerivWithinAt (a := a) hI h0I
      (continuousOn_const.mul (((continuousOn_const.mul hs_cont).add (hc_cont 0)).add
        (continuousOn_const.mul (continuousOn_const.mul (hc_cont 1))))) hd_i t ht
    rw [hexp, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have huIcc : uIcc 0 t ⊆ I := hI.ordConnected.uIcc_subset h0I ht
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := a) (a := 0) (b := t)
      (C := K) fun τ hτ ↦ by
        obtain ⟨hsig, -, -, -, h0, h1, -⟩ := hb τ (huIcc (uIoc_subset_uIcc hτ))
        have hsig0 : 0 ≤ sigmaSq5 (γ τ) := by rw [sigmaSq5_def]; positivity
        have h1' : |sgn * (Real.sqrt 3 * γ τ 1)| ≤ 3 := by
          rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (mul_le_mul hrt3 h1 (abs_nonneg _) (by norm_num)).trans_eq (mul_one 3)
        have hv' : |2 * v * sigmaSq5 (γ τ)| ≤ 2 * |v| := by
          rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hsig0]
          exact (mul_le_mul_of_nonneg_left hsig (by positivity)).trans_eq (mul_one _)
        have htri := (abs_add_le (2 * v * sigmaSq5 (γ τ) + γ τ 0)
          (sgn * (Real.sqrt 3 * γ τ 1))).trans (add_le_add (abs_add_le _ _) le_rfl)
        rw [Real.norm_eq_abs]; dsimp [a, K]
        rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]; linarith
    rw [Real.norm_eq_abs, sub_zero] at hnorm
    exact (le_abs_self _).trans (hnorm.trans (mul_le_mul_of_nonneg_left htT hK0))
  have h3_le := hcoord_bd 3 1 (by norm_num) fun τ hτ ↦
    ((hasDerivWithinAt_euclidean_iff.mp (hγ τ hτ)) 3).congr_deriv
      (by simp only [bianchi5VF_apply, Matrix.cons_val]; ring)
  have h4_le := hcoord_bd 4 (-1) (by norm_num) fun τ hτ ↦
    ((hasDerivWithinAt_euclidean_iff.mp (hγ τ hτ)) 4).congr_deriv
      (by simp only [bianchi5VF_apply, Matrix.cons_val]; ring)
  obtain ⟨-, h0sq, h1sq, -, -, -, -⟩ := hb t ht
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_five]
  simp only [Real.norm_eq_abs, sq_abs, hn1 t ht]
  have he3 : (γ t 3) ^ 2 ≤ (|γ 0 3| * Real.exp (K * T)) ^ 2 := by
    rw [← sq_abs (γ t 3)]; exact pow_le_pow_left₀ (abs_nonneg _) h3_le 2
  have he4 : (γ t 4) ^ 2 ≤ (|γ 0 4| * Real.exp (K * T)) ^ 2 := by
    rw [← sq_abs (γ t 4)]; exact pow_le_pow_left₀ (abs_nonneg _) h4_le 2
  have hpos_exp : 0 ≤ (|γ 0 3| + |γ 0 4|) * Real.exp (K * T) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
  nlinarith [mul_nonneg (abs_nonneg (γ 0 3)) (abs_nonneg (γ 0 4)), sq_nonneg (Real.exp (K * T))]

/-- Global two-sided existence and uniqueness of constrained solutions on
`BianchiVII0Pos1Five`. -/
theorem existsUnique_global_bianchiVII0Pos1 (v : ℝ) {y₀ : EuclideanSpace ℝ (Fin 5)}
    (hy₀ : y₀ ∈ BianchiVII0Pos1Five) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
      γ 0 = y₀ ∧ IsSolution5On v γ univ ∧ (∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 5), δ 0 = y₀ → IsODE5On v δ univ → δ = γ := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq_open, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      ((contDiff_bianchi5VF v).of_le le_top).contDiffOn (mem_univ y₀)
  have hγ_ode : IsODE5On v γ J := fun t ht ↦ (hγ_sol t ht).2.hasDerivWithinAt
  have hc0 : constraint5 (γ 0) = 0 := hγ0.symm ▸ hy₀.1
  have hn10 : γ 0 2 = 0 := hγ0.symm ▸ hy₀.2.1
  have hnot_bdd : ∀ (I : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)),
      IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
      (∀ (hb : BddAbove I) (K : Set (EuclideanSpace ℝ (Fin 5))),
        IsCompact K → K ⊆ univ → ∀ᶠ t in 𝓝[<] (sSup I), δ t ∉ K) →
      (∀ T > 0, ∀ t ∈ Ico 0 T, t ∈ I →
        ‖δ t‖ ≤ 2 + (|γ 0 3| + |γ 0 4|) * Real.exp (2 * (2 * |v| + 4) * T)) →
      ¬ BddAbove I := fun I δ hIo hIord h0I hesc hbd hbdd ↦ by
    have hlub : IsLUB I (sSup I) := isLUB_csSup ⟨0, h0I⟩ hbdd
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIo 0 h0I
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    have hTpos : 0 < sSup I :=
      lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
    let R : ℝ := 2 + (|γ 0 3| + |γ 0 4|) * Real.exp (2 * (2 * |v| + 4) * sSup I)
    have hsub : Ico 0 (sSup I) ⊆ I := fun t ht ↦ by
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
      exact hIord.out h0I hs ⟨ht.1, hts.le⟩
    obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hTpos)
      (hesc hbdd (Metric.closedBall 0 R) (isCompact_closedBall 0 R) (subset_univ _))).exists
    apply ht_notK; rw [Metric.mem_closedBall, dist_zero_right]
    exact hbd (sSup I) hTpos t ⟨ht_Ioo.1.le, ht_Ioo.2⟩ (hsub ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
  have hunb_pos : ¬ BddAbove J := hnot_bdd J γ hJ_open hJ_ord h0J hescape fun T _ t ht htJ ↦
    norm_le_of_vii0_interval hJ_ord.convex h0J hγ_ode hc0 hn10 htJ
      (by rw [abs_of_nonneg ht.1]; exact ht.2.le)
  obtain ⟨J_neg, γ_neg, hJn_open, hJn_ord, h0Jn, hγn0, hγn_sol, -, -, hescape_n⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      (((contDiff_bianchi5VF v).neg).of_le le_top).contDiffOn (mem_univ y₀)
  let I_neg : Set ℝ := {t | -t ∈ J_neg}
  have hsub_neg : I_neg ⊆ J ∧ EqOn (fun t ↦ γ_neg (-t)) γ I_neg :=
    huniq_open I_neg (γ_neg ∘ Neg.neg) (hJn_open.preimage continuous_neg)
      ⟨fun a ha b hb c hc ↦ hJn_ord.out hb ha ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩⟩
      (by simpa [I_neg] using h0Jn) (by simpa using hγn0) fun t ht ↦
      ⟨mem_univ _, (((hγn_sol (-t) ht).2.scomp t (hasDerivAt_neg t)).congr_deriv (by simp))⟩
  have hunb_neg : ¬ BddAbove J_neg :=
    hnot_bdd J_neg γ_neg hJn_open hJn_ord h0Jn hescape_n fun T _ s hs hsJ ↦ by
      have hnsI : -s ∈ I_neg := by dsimp [I_neg]; rwa [neg_neg]
      have heq : γ_neg s = γ (-s) := by simpa using hsub_neg.2 hnsI
      rw [heq]
      exact norm_le_of_vii0_interval hJ_ord.convex h0J hγ_ode hc0 hn10 (hsub_neg.1 hnsI)
        (by rw [abs_neg, abs_of_nonneg hs.1]; exact hs.2.le)
  have hJ_univ : J = univ := eq_univ_of_forall fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb_pos t
      exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
    · obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb_neg (-t)
      have hnsI : -s ∈ I_neg := by dsimp [I_neg]; rwa [neg_neg]
      exact hJ_ord.out (hsub_neg.1 hnsI) h0J ⟨by linarith, ht.le⟩
  have hode_univ : IsODE5On v γ univ := hJ_univ ▸ hγ_ode
  have hsol_univ : IsSolution5On v γ univ :=
    isSolution5On_of_isODE5On convex_univ (mem_univ 0) hode_univ hc0
  refine ⟨γ, hγ0, hsol_univ, fun t ↦ mem_bianchiVII0Pos1Five_of_isSolution5On convex_univ
    (mem_univ 0) hsol_univ (hγ0.symm ▸ hy₀) t (mem_univ t), fun δ hδ0 hδ ↦ ?_⟩
  exact ODE.eq_of_isCompleteODESol_of_locallyLipschitzOn
    ((contDiff_bianchi5VF v).of_le le_top).locallyLipschitz.locallyLipschitzOn
    ⟨fun _ ↦ mem_univ _, fun t ↦ (hδ t (mem_univ t)).hasDerivAt Filter.univ_mem⟩
    ⟨fun _ ↦ mem_univ _, fun t ↦ (hγ_sol t (hJ_univ ▸ mem_univ t)).2⟩ (hδ0.trans hγ0.symm)

theorem mem_bianchiVII0Five_cases {y : EuclideanSpace ℝ (Fin 5)} (hy : y ∈ BianchiVII0Five) :
    y ∈ BianchiVII0Pos1Five ∨ negN5 y ∈ BianchiVII0Pos1Five ∨
      cycle5 y ∈ BianchiVII0Pos1Five ∨ negN5 (cycle5 y) ∈ BianchiVII0Pos1Five ∨
      cycle5.symm y ∈ BianchiVII0Pos1Five ∨ negN5 (cycle5.symm y) ∈ BianchiVII0Pos1Five := by
  have hslot1 : ∀ z : EuclideanSpace ℝ (Fin 5), constraint5 z = 0 → z 2 = 0 → 0 < z 3 * z 4 →
      z ∈ BianchiVII0Pos1Five ∨ negN5 z ∈ BianchiVII0Pos1Five := fun z hcz hz2 hz34 ↦ by
    rcases mul_pos_iff.mp hz34 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨hcz, hz2, h3, h4⟩
    · exact Or.inr ⟨by simp [hcz], by simp [hz2], by simp; linarith, by simp; linarith⟩
  rcases hy with ⟨hc, ⟨h2, h34⟩ | ⟨h3, h42⟩ | ⟨h4, h23⟩⟩
  · exact (hslot1 y hc h2 h34).elim Or.inl (Or.inr ∘ Or.inl)
  · exact (hslot1 (cycle5 y) (by simp [hc]) (by simp [h3])
      (by simpa [cycle5_apply, Matrix.cons_val] using h42)).elim
      (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
  · exact (hslot1 (cycle5.symm y) (by simp [hc]) (by simp [h4])
      (by simpa [cycle5_symm_apply, Matrix.cons_val] using h23)).elim
      (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)

theorem existsUnique_global_bianchiVII0 (v : ℝ) {y₀ : EuclideanSpace ℝ (Fin 5)}
    (hy₀ : y₀ ∈ BianchiVII0Five) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
      γ 0 = y₀ ∧ IsSolution5On v γ univ ∧ (∀ t : ℝ, γ t ∈ BianchiVII0Five) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 5), δ 0 = y₀ → IsODE5On v δ univ → δ = γ := by
  have hlift : ∀ (e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5)),
      (∀ z, constraint5 (e z) = constraint5 z) →
      (∀ z, bianchi5VF v (e z) = e (bianchi5VF v z)) → e y₀ ∈ BianchiVII0Pos1Five →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
        γ 0 = y₀ ∧ IsSolution5On v γ univ ∧ (∀ t : ℝ, γ t ∈ BianchiVII0Five) ∧
        ∀ δ : ℝ → EuclideanSpace ℝ (Fin 5), δ 0 = y₀ → IsODE5On v δ univ → δ = γ := by
    intro e hce hve hey₀
    obtain ⟨γ₁, hγ₁0, hγ₁_sol, _, hγ₁_uniq⟩ := existsUnique_global_bianchiVII0Pos1 v hey₀
    let γ : ℝ → EuclideanSpace ℝ (Fin 5) := e.symm ∘ γ₁
    have hγ0 : γ 0 = y₀ := by simp [γ, hγ₁0]
    have hve_symm : ∀ z, bianchi5VF v (e.symm z) = e.symm (bianchi5VF v z) := fun z ↦
      e.injective (by rw [e.apply_symm_apply, ← hve, e.apply_symm_apply])
    have hce_symm : ∀ z, constraint5 (e.symm z) = constraint5 z := fun z ↦ by
      conv_rhs => rw [← e.apply_symm_apply z, hce]
    have hγ_sol : IsSolution5On v γ univ := fun t ht ↦
      ⟨by simpa [γ, Function.comp_apply, hve_symm] using
          e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hγ₁_sol t ht).1,
        by simpa [γ, hce_symm] using (hγ₁_sol t ht).2⟩
    refine ⟨γ, hγ0, hγ_sol, fun t ↦ mem_bianchiVII0Five_of_isSolution5On convex_univ
      (mem_univ 0) hγ_sol (hγ0.symm ▸ hy₀) t (mem_univ t), fun δ hδ0 hδ ↦ ?_⟩
    have heδ : e ∘ δ = γ₁ := hγ₁_uniq (e ∘ δ) (by simp [hδ0]) fun t ht ↦ by
      simpa [Function.comp_apply, hve] using
        e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hδ t ht)
    ext t i; simpa [γ] using congrArg (fun z ↦ e.symm z i) (congrFun heδ t)
  rcases mem_bianchiVII0Five_cases hy₀ with h | h | h | h | h | h
  · obtain ⟨γ, h0, hs, hm, hu⟩ := existsUnique_global_bianchiVII0Pos1 v h
    exact ⟨γ, h0, hs, fun t ↦ bianchiVII0Slot1Five_subset_bianchiVII0Five
      (bianchiVII0Pos1Five_subset_bianchiVII0Slot1Five (hm t)), hu⟩
  · exact hlift negN5 constraint5_negN5 (bianchi5VF_negN5 v) h
  · exact hlift cycle5 constraint5_cycle5 (bianchi5VF_cycle5 v) h
  · exact hlift (cycle5.trans negN5) (fun z ↦ by simp) (fun z ↦ by simp) h
  · exact hlift cycle5.symm constraint5_cycle5_symm (bianchi5VF_cycle5_symm v) h
  · exact hlift (cycle5.symm.trans negN5) (fun z ↦ by simp) (fun z ↦ by simp) h

/-- Auxiliary angular ratio `w_VII := Σ₋ (N₂ - N₃) / (N₂ + N₃)` on `BianchiVII0Pos1Five`. -/
noncomputable def wVII0 (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  y 1 * (y 3 - y 4) / (y 3 + y 4)

theorem wVII0_def (y : EuclideanSpace ℝ (Fin 5)) :
    wVII0 y = y 1 * (y 3 - y 4) / (y 3 + y 4) := by rfl

theorem abs_wVII0_le_inv_sum {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVII0Pos1Five) : |wVII0 y| ≤ 1 / (y 3 + y 4) := by
  have hb := vii0_bounds_of_constraint hy.1 hy.2.1
  have hsum : 0 < y 3 + y 4 := add_pos hy.2.2.1 hy.2.2.2
  rw [wVII0_def, abs_div, abs_of_pos hsum, div_le_div_iff_of_pos_right hsum, abs_mul]
  exact (mul_le_mul hb.2.2.2.2.2.1 hb.2.2.2.2.2.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem abs_wVII0_le_one {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVII0Pos1Five) : |wVII0 y| ≤ 1 := by
  have hb := vii0_bounds_of_constraint hy.1 hy.2.1
  have hsum : 0 < y 3 + y 4 := add_pos hy.2.2.1 hy.2.2.2
  have hdiff_le : |y 3 - y 4| ≤ y 3 + y 4 :=
    abs_le.mpr ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
  rw [wVII0_def, abs_div, abs_of_pos hsum, div_le_one hsum, abs_mul]
  exact (mul_le_mul hb.2.2.2.2.2.1 hdiff_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem hasDerivWithinAt_wVII0 {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt γ (bianchi5VF v (γ t)) I t)
    (hy : γ t ∈ BianchiVII0Pos1Five) :
    HasDerivWithinAt (fun τ ↦ wVII0 (γ τ))
      (2 * Real.sqrt 3 * ((γ t 3 - γ t 4) ^ 2 - (γ t 1) ^ 2) +
        4 * v * (1 - sigmaSq5 (γ t)) * wVII0 (γ t) +
        2 * Real.sqrt 3 * (γ t 1) ^ 2 * (γ t 3 - γ t 4) ^ 2 / (γ t 3 + γ t 4) ^ 2) I t := by
  obtain ⟨-, hd1, hd_sub, hd_add, -⟩ := hasDerivWithinAt_vii0_combinations ht hy.1 hy.2.1
  have hsum : γ t 3 + γ t 4 ≠ 0 := (add_pos hy.2.2.1 hy.2.2.2).ne'
  refine ((hd1.mul hd_sub).div hd_add hsum).congr_deriv ?_
  simp only [wVII0_def, Pi.mul_apply]; field_simp [hsum]; ring

theorem antitoneOn_fVII0Ratio {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) (hγ : IsSolution5On v γ I)
    (hmem : ∀ t ∈ I, γ t ∈ BianchiVII0Pos1Five)
    (hnot_lrs : ∀ t ∈ I, γ t ∉ LRSPlus5 ∪ LRSMinus5)
    (hsign : ∀ t ∈ I, 0 ≤ 2 * v + γ t 0) :
    AntitoneOn (fun t ↦ fVII0Ratio (γ t)) I := by
  have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt
  have hden_pos : ∀ t ∈ I, 0 < 1 - (γ t 0) ^ 2 := fun t ht ↦ by
    have habs :=
      abs_lt.mp ((not_mem_lrs_iff_abs_lt_one_of_vii0Pos1 (hmem t ht)).mp (hnot_lrs t ht))
    nlinarith
  refine antitoneOn_of_hasDerivWithinAt_nonpos hI
    (((hc 3).mul (hc 4)).div (continuousOn_const.sub ((hc 0).pow 2))
      fun t ht ↦ (hden_pos t ht).ne')
    (fun t ht ↦ (hasDerivWithinAt_fVII0Ratio (hγ t (interior_subset ht)).1
      (hγ t (interior_subset ht)).2 (hmem t (interior_subset ht)).2.1
      (hden_pos t (interior_subset ht)).ne').mono interior_subset) fun t ht ↦ ?_
  have htI := interior_subset ht
  have hf_pos : 0 < fVII0Ratio (γ t) :=
    div_pos (mul_pos (hmem t htI).2.2.1 (hmem t htI).2.2.2) (hden_pos t htI)
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (γ t 1)]) (hsign t htI))
    (hden_pos t htI).le) hf_pos.le

theorem isBounded_of_prod_bdd {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {S : Set ℝ}
    (hmem : ∀ t ∈ S, γ t ∈ BianchiVII0Pos1Five) {P : ℝ}
    (hP : ∀ t ∈ S, γ t 3 * γ t 4 ≤ P) : Bornology.IsBounded (γ '' S) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (3 + 2 * P), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hy := hmem t ht
  have hb := vii0_bounds_of_constraint hy.1 hy.2.1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_five]; simp only [Real.norm_eq_abs, sq_abs, hy.2.1]
  exact Real.sqrt_le_sqrt (by nlinarith [hb.2.1, hb.2.2.1, hb.2.2.2.1, hP t ht])

theorem eventually_prod_le_of_tendsto_sigmaPlus {v : ℝ} (hv : 0 < v) (hv1 : v < 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) {L₀ : ℝ} (hL_abs : |L₀| < 1)
    (hL_ne : 2 * v * L₀ + 1 ≠ 0) {F : Filter ℝ}
    (hshift : ∀ ε > 0, (∀ᶠ t in F, |γ t 0 - L₀| < ε) →
      ∀ᶠ t in F, ∀ τ ∈ Icc t (t + 1), |γ τ 0 - L₀| < ε)
    (hlim : Tendsto (fun t ↦ γ t 0) F (𝓝 L₀)) :
    ∃ M ≥ 0, ∀ᶠ t in F, γ t 3 * γ t 4 ≤ M := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_ne : Real.sqrt 3 ≠ 0 := hrt3_pos.ne'
  let b : ℝ := (1 + |L₀|) / 2
  have hb_lt1 : b < 1 := by dsimp [b]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith [abs_nonneg L₀]
  let δ : ℝ := 1 - b ^ 2
  have hδ : 0 < δ := by dsimp [δ]; nlinarith
  let c₀ : ℝ := |2 * v * L₀ + 1|
  have hc₀ : 0 < c₀ := abs_pos.mpr hL_ne
  let R : ℝ := max 1 (16 / (Real.sqrt 3 * δ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_bound : 16 ≤ R * (Real.sqrt 3 * δ) :=
    (div_le_iff₀ (mul_pos hrt3_pos hδ)).mp (le_max_right _ _)
  let ε : ℝ := min (min ((1 - |L₀|) / 2) (c₀ / (4 * v))) (c₀ * (δ / 32))
  have hε : 0 < ε := lt_min (lt_min (by linarith) (div_pos hc₀ (by positivity))) (by positivity)
  let M₀ : ℝ := (R / 2) ^ 2 * Real.exp 12
  refine ⟨M₀, by positivity, ?_⟩
  have hev : ∀ᶠ t in F, |γ t 0 - L₀| < ε := by
    simpa [Metric.mem_ball, Real.dist_eq] using hlim.eventually (Metric.ball_mem_nhds L₀ hε)
  filter_upwards [hshift ε hε hev] with t ht
  by_contra hgt; push Not at hgt
  have hsum_ge : ∀ τ ∈ Icc t (t + 1), R ≤ γ τ 3 + γ τ 4 := fun τ hτ ↦ by
    let g : ℝ → ℝ := fun s ↦ Real.exp (12 * (s - t)) * (γ s 3 * γ s 4)
    have hdg (s : ℝ) : HasDerivAt g
        (Real.exp (12 * (s - t)) * (12 - 4 * (2 * v * sigmaSq5 (γ s) + γ s 0)) *
          (γ s 3 * γ s 4)) s :=
      ((((hasDerivAt_id s).sub_const t).const_mul 12).exp.mul
        (((hasDerivWithinAt_vii0_combinations (hγ s (mem_univ s)).1
          (hγ s (mem_univ s)).2 (hmem s).2.1).2.2.2.2).hasDerivAt
          Filter.univ_mem)).congr_deriv (by dsimp; ring)
    have hg_mono : MonotoneOn g (Icc t (t + 1)) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc t (t + 1)) (fun s _ ↦ (hdg s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hdg s).hasDerivWithinAt.mono interior_subset) fun s _ ↦ by
        obtain ⟨hsig, -, -, -, h0, -, -⟩ := vii0_bounds_of_constraint (hmem s).1 (hmem s).2.1
        have h3 : 2 * v * sigmaSq5 (γ s) + γ s 0 ≤ 3 := by
          have : 0 ≤ sigmaSq5 (γ s) := by rw [sigmaSq5_def]; positivity
          nlinarith [(abs_le.mp h0).2]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))
          (mul_pos (hmem s).2.2.1 (hmem s).2.2.2).le
    have ht_ge : (R / 2) ^ 2 * Real.exp 12 ≤ g t := by simpa [g, M₀] using hgt.le
    have h1 : (R / 2) ^ 2 * Real.exp 12 ≤ Real.exp 12 * (γ τ 3 * γ τ 4) :=
      ht_ge.trans ((hg_mono ⟨le_rfl, by linarith⟩ hτ hτ.1).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hτ.2]))
          (mul_pos (hmem τ).2.2.1 (hmem τ).2.2.2).le))
    have hPτ : (R / 2) ^ 2 ≤ γ τ 3 * γ τ 4 :=
      le_of_mul_le_mul_left (by simpa [mul_comm] using h1) (Real.exp_pos 12)
    have hsq : R ^ 2 ≤ (γ τ 3 + γ τ 4) ^ 2 := by nlinarith [sq_nonneg (γ τ 3 - γ τ 4)]
    nlinarith [add_pos (hmem τ).2.2.1 (hmem τ).2.2.2]
  let sgn : ℝ := if 0 ≤ 2 * v * L₀ + 1 then 1 else -1
  let α : ℝ := c₀ / (4 * Real.sqrt 3)
  have hα0 : 0 ≤ α := div_nonneg hc₀.le (by positivity)
  let Φ : ℝ → ℝ := fun τ ↦ sgn * γ τ 0 - α * wVII0 (γ τ) - c₀ * δ / 4 * τ
  have hdΦ (τ : ℝ) : HasDerivAt Φ
      (sgn * (2 * (1 - sigmaSq5 (γ τ)) * (2 * v * γ τ 0 + 1)) -
        α * (2 * Real.sqrt 3 * ((γ τ 3 - γ τ 4) ^ 2 - (γ τ 1) ^ 2) +
          4 * v * (1 - sigmaSq5 (γ τ)) * wVII0 (γ τ) +
          2 * Real.sqrt 3 * (γ τ 1) ^ 2 * (γ τ 3 - γ τ 4) ^ 2 / (γ τ 3 + γ τ 4) ^ 2) -
        c₀ * δ / 4) τ :=
    (((((hasDerivWithinAt_vii0_combinations (hγ τ (mem_univ τ)).1
      (hγ τ (mem_univ τ)).2 (hmem τ).2.1).1).hasDerivAt Filter.univ_mem).const_mul sgn).sub
      (((hasDerivWithinAt_wVII0 (hγ τ (mem_univ τ)).1 (hmem τ)).hasDerivAt
        Filter.univ_mem).const_mul α) |>.sub
      ((hasDerivAt_id τ).const_mul (c₀ * δ / 4))).congr_deriv (by ring)
  have hΦ_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t (t + 1))
    (fun τ _ ↦ (hdΦ τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hdΦ τ).hasDerivWithinAt.mono interior_subset) fun τ hτ ↦ by
      have hτI := interior_subset hτ
      have heq := vii0_constraint_of_mem (hmem τ)
      have hb := vii0_bounds_of_constraint (hmem τ).1 (hmem τ).2.1
      have hclose1 := (ht τ hτI).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have habs_τ : |γ τ 0| ≤ b := by
        have := (abs_sub_abs_le_abs_sub (γ τ 0) L₀).trans hclose1.le; dsimp [b]; linarith
      have hden_τ : δ ≤ 1 - (γ τ 0) ^ 2 := by
        have : (γ τ 0) ^ 2 ≤ b ^ 2 := by
          rw [← sq_abs (γ τ 0)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_τ 2
        dsimp [δ]; linarith
      have hclose2 := (ht τ hτI).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hdiff0 : |2 * v * γ τ 0 + 1 - (2 * v * L₀ + 1)| ≤ c₀ / 2 := by
        rw [show 2 * v * γ τ 0 + 1 - (2 * v * L₀ + 1) = 2 * v * (γ τ 0 - L₀) by ring,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * v)]
        linarith [(lt_div_iff₀ (by positivity : 0 < 4 * v)).mp hclose2]
      have hsgn_val : c₀ ≤ sgn * (2 * (2 * v * γ τ 0 + 1)) := by
        dsimp [sgn, c₀] at hdiff0 ⊢; split_ifs with h0
        · rw [abs_of_nonneg h0] at hdiff0 ⊢; linarith [(abs_le.mp hdiff0).1]
        · rw [abs_of_neg (not_le.mp h0)] at hdiff0 ⊢; linarith [(abs_le.mp hdiff0).2]
      have h1ms_eq : 1 - sigmaSq5 (γ τ) = (γ τ 3 - γ τ 4) ^ 2 := by rw [sigmaSq5_def]; linarith
      have hd0_ge : c₀ * (γ τ 3 - γ τ 4) ^ 2 ≤
          sgn * (2 * (1 - sigmaSq5 (γ τ)) * (2 * v * γ τ 0 + 1)) := by
        rw [h1ms_eq, show sgn * (2 * (γ τ 3 - γ τ 4) ^ 2 * (2 * v * γ τ 0 + 1)) =
          sgn * (2 * (2 * v * γ τ 0 + 1)) * (γ τ 3 - γ τ 4) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hsgn_val (sq_nonneg _)
      have hRτ := hsum_ge τ hτI
      have hinvR : 1 / (γ τ 3 + γ τ 4) ≤ 1 / R := one_div_le_one_div_of_le hRpos hRτ
      have hinvR2 : 1 / (γ τ 3 + γ τ 4) ^ 2 ≤ 1 / R :=
        (one_div_le_one_div_of_le (sq_pos_of_pos hRpos) (pow_le_pow_left₀ hRpos.le hRτ 2)).trans
          (one_div_le_one_div_of_le hRpos (by nlinarith))
      have h1ms_le : 1 - sigmaSq5 (γ τ) ≤ 1 := by linarith [h1ms_eq, hb.2.2.2.1]
      have hv4 : 4 * v * (1 - sigmaSq5 (γ τ)) ≤ 4 :=
        (mul_le_mul (show 4 * v ≤ 4 by linarith) h1ms_le (sub_nonneg.mpr hb.1)
          (by norm_num)).trans_eq (mul_one 4)
      have ht1 : 4 * v * (1 - sigmaSq5 (γ τ)) * wVII0 (γ τ) ≤ 4 / R :=
        (mul_le_mul_of_nonneg_left (le_abs_self _)
          (mul_nonneg (by positivity) (sub_nonneg.mpr hb.1))).trans
          ((mul_le_mul hv4 ((abs_wVII0_le_inv_sum (hmem τ)).trans hinvR) (abs_nonneg _)
            (by norm_num)).trans_eq (by ring))
      have ht2 : 2 * Real.sqrt 3 * (γ τ 1) ^ 2 * (γ τ 3 - γ τ 4) ^ 2 / (γ τ 3 + γ τ 4) ^ 2 ≤
          2 * Real.sqrt 3 / R := by
        rw [div_eq_mul_one_div]
        exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb.2.2.1 (by positivity))
          hb.2.2.2.1 (sq_nonneg _) (by positivity)) hinvR2 (by positivity)
          (by positivity)).trans_eq (by ring)
      have hrt3_le3 : Real.sqrt 3 ≤ 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
      have hR_small : 4 / R + 2 * Real.sqrt 3 / R ≤ Real.sqrt 3 * δ := by
        rw [show 4 / R + 2 * Real.sqrt 3 / R = (4 + 2 * Real.sqrt 3) / R by ring,
          div_le_iff₀ hRpos]
        linarith
      have hdiff_sq : (γ τ 3 - γ τ 4) ^ 2 - (γ τ 1) ^ 2 =
          2 * (γ τ 3 - γ τ 4) ^ 2 - (1 - (γ τ 0) ^ 2) := by linarith
      have h2rt_den : 2 * Real.sqrt 3 * δ ≤ 2 * Real.sqrt 3 * (1 - (γ τ 0) ^ 2) :=
        mul_le_mul_of_nonneg_left hden_τ (by positivity)
      have hw_up : 2 * Real.sqrt 3 * ((γ τ 3 - γ τ 4) ^ 2 - (γ τ 1) ^ 2) +
          4 * v * (1 - sigmaSq5 (γ τ)) * wVII0 (γ τ) +
          2 * Real.sqrt 3 * (γ τ 1) ^ 2 * (γ τ 3 - γ τ 4) ^ 2 / (γ τ 3 + γ τ 4) ^ 2 ≤
          4 * Real.sqrt 3 * (γ τ 3 - γ τ 4) ^ 2 - Real.sqrt 3 * δ := by
        rw [hdiff_sq]; linarith
      have hα_up := (mul_le_mul_of_nonneg_left hw_up hα0).trans_eq
        (show α * (4 * Real.sqrt 3 * (γ τ 3 - γ τ 4) ^ 2 - Real.sqrt 3 * δ) =
          c₀ * (γ τ 3 - γ τ 4) ^ 2 - c₀ * δ / 4 by dsimp [α]; field_simp [hrt3_ne])
      linarith
  have hΦ_le := hΦ_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : t ≤ t + 1)
  have hbd1 := (abs_wVII0_le_inv_sum (hmem (t + 1))).trans
    (one_div_le_one_div_of_le hRpos (hsum_ge (t + 1) ⟨by linarith, le_rfl⟩))
  have hbd0 := (abs_wVII0_le_inv_sum (hmem t)).trans
    (one_div_le_one_div_of_le hRpos (hsum_ge t ⟨le_rfl, by linarith⟩))
  have hw_err : α * (wVII0 (γ t) - wVII0 (γ (t + 1))) ≤ c₀ * δ / 8 :=
    (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hbd0).2, (abs_le.mp hbd1).1,
      show 1 / R + 1 / R = 2 / R by ring] : wVII0 (γ t) - wVII0 (γ (t + 1)) ≤ 2 / R) hα0).trans
      (by
        dsimp [α]; rw [div_mul_div_comm, div_le_iff₀ (mul_pos (by positivity) hRpos)]; nlinarith)
  have hj : c₀ * δ / 8 ≤ sgn * (γ (t + 1) 0 - γ t 0) := by
    dsimp [Φ] at hΦ_le
    rw [mul_sub α] at hw_err; rw [mul_sub sgn]
    linarith [show c₀ * δ / 4 * (t + 1) - c₀ * δ / 4 * t = c₀ * δ / 4 by ring]
  have h0 := (ht t ⟨le_rfl, by linarith⟩).trans_le (min_le_right _ _)
  have h1 := (ht (t + 1) ⟨by linarith, le_rfl⟩).trans_le (min_le_right _ _)
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hstep : |sgn * (γ (t + 1) 0 - γ t 0)| < c₀ * δ / 16 := by
    rw [abs_mul, hsgn_abs, one_mul]
    have htri := (abs_sub_le (γ (t + 1) 0) L₀ (γ t 0)).trans_eq (by rw [abs_sub_comm L₀ (γ t 0)])
    linarith
  linarith [le_abs_self (sgn * (γ (t + 1) 0 - γ t 0)),
    div_pos (mul_pos hc₀ hδ) (by norm_num : (0 : ℝ) < 16)]

theorem isBounded_Ici_of_tail {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hc : Continuous γ)
    (T : ℝ) (htail : Bornology.IsBounded (γ '' Ici T)) : Bornology.IsBounded (γ '' Ici 0) := by
  have hunion : Ici (0 : ℝ) ⊆ Icc 0 (max 0 T) ∪ Ici T := fun t ht ↦
    (le_or_gt t T).elim (fun h ↦ Or.inl ⟨ht, h.trans (le_max_right 0 T)⟩) (Or.inr ∘ le_of_lt)
  exact ((isCompact_Icc.image hc).isBounded.union htail).subset
    ((image_mono hunion).trans (image_union _ _ _).le)

theorem isBounded_Iic_of_tail {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hc : Continuous γ)
    (T : ℝ) (htail : Bornology.IsBounded (γ '' Iic T)) : Bornology.IsBounded (γ '' Iic 0) := by
  have hunion : Iic (0 : ℝ) ⊆ Iic T ∪ Icc (min 0 T) 0 := fun t ht ↦
    (le_or_gt t T).elim Or.inl fun h ↦ Or.inr ⟨(min_le_right 0 T).trans h.le, ht⟩
  exact (htail.union (isCompact_Icc.image hc).isBounded).subset
    ((image_mono hunion).trans (image_union _ _ _).le)

theorem monotone_zero_of_subcrit {v : ℝ} (hv : 0 < v) (hv_lt : v < 1 / 2)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five)
    (hnot_all : ∀ t : ℝ, γ t ∉ LRSPlus5 ∪ LRSMinus5) : Monotone (fun t ↦ γ t 0) := by
  have hc0 := (continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt) 0
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg convex_univ hc0
    (fun t _ ↦ ((hasDerivWithinAt_vii0_combinations (hγ t (mem_univ t)).1
      (hγ t (mem_univ t)).2 (hmem t).2.1).1).mono interior_subset) fun t _ ↦ by
        have hb := vii0_bounds_of_constraint (hmem t).1 (hmem t).2.1
        have habs := abs_lt.mp ((not_mem_lrs_iff_abs_lt_one_of_vii0Pos1 (hmem t)).mp (hnot_all t))
        exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hb.1)) (by nlinarith)
  exact fun a b hab ↦ hm (mem_univ a) (mem_univ b) hab

/-- Forward boundedness of all non-`LRS⁻` orbits in `BianchiVII0Pos1Five` for `v ∈ (0, 1)`. -/
theorem isBounded_forward_bianchiVII0Pos1_of_not_lrsMinus {v : ℝ} (hv : 0 < v) (hv1 : v < 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) (hnot : γ 0 ∉ LRSMinus5) :
    Bornology.IsBounded (γ '' Ici 0) := by
  have hc_gamma : Continuous γ :=
    continuousOn_univ.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt
  by_cases hlrs_plus : γ 0 ∈ LRSPlus5
  · refine isBounded_of_prod_bdd (fun t _ ↦ hmem t) (P := γ 0 3 ^ 2) fun t ht ↦ ?_
    obtain ⟨_, _, _, h34, hd3⟩ :=
      lrsPlus5_orbit_eq convex_univ (mem_univ 0) hγ.isODE5On hlrs_plus (mem_univ t)
    have h3_le : γ t 3 ≤ γ 0 3 := by
      rw [hd3]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp ht]))
        (hmem 0).2.2.1.le).trans_eq (mul_one _)
    rw [← h34]; nlinarith [(hmem t).2.2.1]
  · have hnot_all : ∀ t : ℝ, γ t ∉ LRSPlus5 ∪ LRSMinus5 := fun t ↦ by
      rintro (hp | hm)
      · exact hlrs_plus
          (mem_lrsPlus5_of_isODE5On convex_univ (mem_univ t) hγ.isODE5On hp 0 (mem_univ 0))
      · exact hnot
          (mem_lrsMinus5_of_isODE5On convex_univ (mem_univ t) hγ.isODE5On hm 0 (mem_univ 0))
    have hf_bdd : ∀ T : ℝ, (∀ t ≥ T, 0 ≤ 2 * v + γ t 0) → Bornology.IsBounded (γ '' Ici T) := by
      intro T hsign
      have hanti := antitoneOn_fVII0Ratio (convex_Ici T) (fun t _ ↦
          ⟨(hγ t (mem_univ t)).1.mono (subset_univ _), (hγ t (mem_univ t)).2⟩)
        (fun t _ ↦ hmem t) (fun t _ ↦ hnot_all t) hsign
      have habsT := abs_lt.mp ((not_mem_lrs_iff_abs_lt_one_of_vii0Pos1 (hmem T)).mp (hnot_all T))
      have hfT_pos : 0 < fVII0Ratio (γ T) :=
        div_pos (mul_pos (hmem T).2.2.1 (hmem T).2.2.2) (by nlinarith)
      refine isBounded_of_prod_bdd (fun t _ ↦ hmem t) (P := fVII0Ratio (γ T)) fun t ht ↦ ?_
      have habs := abs_lt.mp ((not_mem_lrs_iff_abs_lt_one_of_vii0Pos1 (hmem t)).mp (hnot_all t))
      have h1 := (div_le_iff₀ (show 0 < 1 - (γ t 0) ^ 2 by nlinarith)).mp
        (hanti (le_rfl : T ∈ Ici T) ht ht)
      nlinarith [sq_nonneg (γ t 0)]
    rcases le_or_gt (1 / 2) v with hv_ge | hv_lt
    · exact hf_bdd 0 fun t _ ↦ by
        have habs := abs_lt.mp ((not_mem_lrs_iff_abs_lt_one_of_vii0Pos1 (hmem t)).mp (hnot_all t))
        linarith
    · have hmono0 := monotone_zero_of_subcrit hv hv_lt hγ hmem hnot_all
      have hbdd0 : BddAbove (range fun t : ℝ ↦ γ t 0) := ⟨1, by
        rintro _ ⟨t, rfl⟩
        exact (abs_le.mp (vii0_bounds_of_constraint (hmem t).1 (hmem t).2.1).2.2.2.2.1).2⟩
      let L₀ : ℝ := ⨆ t : ℝ, γ t 0
      have hlim0 : Tendsto (fun t ↦ γ t 0) atTop (𝓝 L₀) := tendsto_atTop_ciSup hmono0 hbdd0
      rcases lt_or_ge (-2 * v) L₀ with hL_gt | hL_le
      · obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim0.eventually (Ioi_mem_nhds hL_gt))
        exact isBounded_Ici_of_tail hc_gamma T₁ (hf_bdd T₁ fun t ht ↦ by
          have := mem_Ioi.mp (hT₁ t ht); linarith)
      · have habs0 :=
          abs_lt.mp ((not_mem_lrs_iff_abs_lt_one_of_vii0Pos1 (hmem 0)).mp (hnot_all 0))
        obtain ⟨M₀, -, hev⟩ := eventually_prod_le_of_tendsto_sigmaPlus hv hv1 hγ hmem
          (abs_lt.mpr ⟨lt_of_lt_of_le habs0.1 (le_ciSup hbdd0 0), by linarith⟩)
          (show 2 * v * L₀ + 1 ≠ 0 by
            have hL_gt1 : -1 < L₀ := lt_of_lt_of_le habs0.1 (le_ciSup hbdd0 0)
            have : -2 * v < 2 * v * L₀ := by nlinarith
            linarith)
          (fun _ _ h ↦ eventually_atTop.mpr <| by
            obtain ⟨T, hT⟩ := eventually_atTop.mp h
            exact ⟨T, fun t ht τ hτ ↦ hT τ (ht.trans hτ.1)⟩) hlim0
        obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
        exact isBounded_Ici_of_tail hc_gamma T₁ (isBounded_of_prod_bdd (fun t _ ↦ hmem t) hT₁)

/-- Backward boundedness of all non-`LRS⁺` orbits in `BianchiVII0Pos1Five` for
`v ∈ (0, 1 / 2)`. -/
theorem isBounded_backward_bianchiVII0Pos1_subcritical {v : ℝ} (hv : 0 < v) (hv_sub : v < 1 / 2)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (hmem : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five) (hnot : γ 0 ∉ LRSPlus5) :
    Bornology.IsBounded (γ '' Iic 0) := by
  have hc_gamma : Continuous γ :=
    continuousOn_univ.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt
  by_cases hlrs_minus : γ 0 ∈ LRSMinus5
  · refine isBounded_of_prod_bdd (fun t _ ↦ hmem t) (P := γ 0 3 ^ 2) fun t ht ↦ ?_
    obtain ⟨_, _, _, h34, hd3⟩ :=
      lrsMinus5_orbit_eq convex_univ (mem_univ 0) hγ.isODE5On hlrs_minus (mem_univ t)
    have h3_le : γ t 3 ≤ γ 0 3 := by
      rw [hd3]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [mem_Iic.mp ht]))
        (hmem 0).2.2.1.le).trans_eq (mul_one _)
    rw [← h34]; nlinarith [(hmem t).2.2.1]
  · have hnot_all : ∀ t : ℝ, γ t ∉ LRSPlus5 ∪ LRSMinus5 := fun t ↦ by
      rintro (hp | hm)
      · exact hnot
          (mem_lrsPlus5_of_isODE5On convex_univ (mem_univ t) hγ.isODE5On hp 0 (mem_univ 0))
      · exact hlrs_minus
          (mem_lrsMinus5_of_isODE5On convex_univ (mem_univ t) hγ.isODE5On hm 0 (mem_univ 0))
    have hc_cont := continuousOn_euclidean_iff.mp (hc_gamma.continuousOn : ContinuousOn γ univ)
    have hmono0 := monotone_zero_of_subcrit hv hv_sub hγ hmem hnot_all
    have hbdd_below0 : BddBelow (range fun t : ℝ ↦ γ t 0) := ⟨-1, by
      rintro _ ⟨t, rfl⟩
      exact (abs_le.mp (vii0_bounds_of_constraint (hmem t).1 (hmem t).2.1).2.2.2.2.1).1⟩
    let L₀ : ℝ := ⨅ t : ℝ, γ t 0
    have hlim0 : Tendsto (fun t ↦ γ t 0) atBot (𝓝 L₀) := tendsto_atBot_ciInf hmono0 hbdd_below0
    rcases lt_or_ge L₀ (-(1 + 2 * v) / 2) with hL_lt | hL_ge
    · obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp
        (hlim0.eventually (Iio_mem_nhds (show L₀ < -2 * v by linarith)))
      have hmonoP : MonotoneOn (fun t ↦ γ t 3 * γ t 4) (Iic T₁) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic T₁)
          (((hc_cont 3).mul (hc_cont 4)).mono (subset_univ _))
          (fun t _ ↦ ((hasDerivWithinAt_vii0_combinations (hγ t (mem_univ t)).1
            (hγ t (mem_univ t)).2 (hmem t).2.1).2.2.2.2).mono
            (interior_subset.trans (subset_univ _)))
          fun t ht ↦ ?_
        have ht0_lt : γ t 0 < -2 * v := mem_Iio.mp (hT₁ t (interior_subset ht))
        have hsig_le : sigmaSq5 (γ t) ≤ 1 := (vii0_bounds_of_constraint (hmem t).1 (hmem t).2.1).1
        exact mul_nonneg (by nlinarith) (mul_pos (hmem t).2.2.1 (hmem t).2.2.2).le
      exact isBounded_Iic_of_tail hc_gamma T₁
        (isBounded_of_prod_bdd (fun t _ ↦ hmem t) (P := γ T₁ 3 * γ T₁ 4)
          fun t ht ↦ hmonoP ht (le_rfl : T₁ ∈ Iic T₁) ht)
    · have habs0 := abs_lt.mp ((not_mem_lrs_iff_abs_lt_one_of_vii0Pos1 (hmem 0)).mp (hnot_all 0))
      obtain ⟨M₀, -, hev⟩ := eventually_prod_le_of_tendsto_sigmaPlus hv (by linarith) hγ hmem
        (abs_lt.mpr ⟨by linarith, lt_of_le_of_lt (ciInf_le hbdd_below0 0) habs0.2⟩) (by nlinarith)
        (fun _ _ h ↦ eventually_atBot.mpr <| by
          obtain ⟨T, hT⟩ := eventually_atBot.mp h
          exact ⟨T - 1, fun t ht τ hτ ↦ hT τ (by linarith [hτ.2])⟩) hlim0
      obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp hev
      exact isBounded_Iic_of_tail hc_gamma T₁ (isBounded_of_prod_bdd (fun t _ ↦ hmem t) hT₁)

end GlobalExistenceAndBoundedness

end Papers.arxiv_2603_13104
