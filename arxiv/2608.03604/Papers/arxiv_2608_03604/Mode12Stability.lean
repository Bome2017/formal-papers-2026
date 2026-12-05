module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03604.Mode12Maps
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Mode 1:2 Return-Map Stability and Asymptotically Stable PCS Existence

Formalization of Sections 3.2–3.3 and Section 5 structural stability of *Population Structures with
Positive Feedback and Asymmetric Division* (`arXiv:2608.03604v1`) under standard Lean axioms: box
invariance and fixed points on `pertRadius12`, Jacobians and Fréchet derivatives (`dfFixedCLM`,
`dfSwitchingCLM`), spectral bounds (`Lemma 3.3`), nonlinear asymptotic
stability, mode $1:2$ PCS existence + benchmark (`Theorem 3.4`), and structural stability on an
open neighborhood in $(s_1, s_2, r_1, r_2)$ parameter space
(`exists_open_asymptoticallyStable_mode12PCS`).
-/

public section

namespace Papers.arxiv_2608_03604

open Topology

/-! ### Box Invariance and Fixed Points on the `pertRadius12` Neighborhood -/

private lemma partialReturnMap12Fixed_step (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    partialReturnMap12Fixed P α (gFormula12 P α) x =
      pairVec ((x 1 - gFormula12 P α) / α) (gFormula12 P α + x 0 / α) ∧
    |partialReturnMap12Fixed P α (gFormula12 P α) x 0| < pertRadius12 P α ∧
    |partialReturnMap12Fixed P α (gFormula12 P α) x 1 - gFormula12 P α| < pertRadius12 P α := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hret := gFormula12_return_eq P hα_pos.ne' (by linarith)
  have heq : partialReturnMap12Fixed P α (gFormula12 P α) x =
      pairVec ((x 1 - gFormula12 P α) / α) (gFormula12 P α + x 0 / α) := by
    rw [partialReturnMap12Fixed_eq_affine P hα hp hx₀ hx₁]; apply fin2_ext
    · simp
    · simp only [pairVec_one]; rw [show (P.r₂ - P.s₁ + x 0 - gFormula12 P α) / α =
        (P.r₂ - P.s₁ - gFormula12 P α) / α + x 0 / α by ring]; linarith
  refine ⟨heq, ?_, ?_⟩ <;> rw [heq]
  · rw [pairVec_zero, abs_div, abs_of_pos hα_pos]
    exact (div_le_self (abs_nonneg _) hα).trans_lt hx₁
  · rw [pairVec_one, add_sub_cancel_left, abs_div, abs_of_pos hα_pos]
    exact (div_le_self (abs_nonneg _) hα).trans_lt hx₀

private lemma partialReturnMap12Switching_step (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    partialReturnMap12Switching P α (gFormula12 P α) x =
      pairVec ((gFormula12 P α - x 1) / α)
        (gFormula12 P α + (x 0 - (x 1 - gFormula12 P α)) / α) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hret := gFormula12_return_eq P hα_pos.ne' (by linarith)
  rw [partialReturnMap12Switching_eq_affine P hα hp hx₀ hx₁]; apply fin2_ext
  · simp
  · simp only [pairVec_one]; rw [show (P.r₂ - P.s₁ + x 0 - x 1) / α =
      (P.r₂ - P.s₁ - gFormula12 P α) / α + (x 0 - (x 1 - gFormula12 P α)) / α by ring]; linarith

/-- PCS fixed point for `partialReturnMap12Fixed`. -/
theorem partialReturnMap12Fixed_pcs_fixedPt (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    partialReturnMap12Fixed P α (gFormula12 P α) (pairVec 0 (gFormula12 P α)) =
      pairVec 0 (gFormula12 P α) := by
  have hδ := pertRadius12_pos P hα hp
  rw [(partialReturnMap12Fixed_step P hα hp (by simpa using hδ) (by simpa using hδ)).1]
  apply fin2_ext <;> simp

/-- PCS fixed point for `partialReturnMap12Switching`. -/
theorem partialReturnMap12Switching_pcs_fixedPt (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    partialReturnMap12Switching P α (gFormula12 P α) (pairVec 0 (gFormula12 P α)) =
      pairVec 0 (gFormula12 P α) := by
  have hδ := pertRadius12_pos P hα hp
  rw [partialReturnMap12Switching_step P hα hp (by simpa using hδ) (by simpa using hδ)]
  apply fin2_ext <;> simp

/-- PCS fixed point for both Poincaré maps `poincareMap12Fixed` and `poincareMap12Switching`. -/
theorem poincareMap12_pcs_fixedPt (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    poincareMap12Fixed P α (gFormula12 P α) (pairVec 0 (gFormula12 P α)) =
      pairVec 0 (gFormula12 P α) ∧
    poincareMap12Switching P α (gFormula12 P α) (pairVec 0 (gFormula12 P α)) =
      pairVec 0 (gFormula12 P α) := by
  rw [poincareMap12Fixed_def, poincareMap12Switching_def]
  exact ⟨Function.IsFixedPt.iterate (partialReturnMap12Fixed_pcs_fixedPt P hα hp) _,
    Function.IsFixedPt.iterate (partialReturnMap12Switching_pcs_fixedPt P hα hp) _⟩

/-- Forward-orbit invariance of the `pertRadius12` box under `partialReturnMap12Fixed` and
contraction formula for `poincareMap12Fixed` when $\alpha \ge 1$. -/
theorem partialReturnMap12Fixed_mapsTo_box (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    let g := gFormula12 P α
    let δ := pertRadius12 P α
    (|partialReturnMap12Fixed P α g x 0| < δ ∧ |partialReturnMap12Fixed P α g x 1 - g| < δ) ∧
    (∀ n : ℕ, |(partialReturnMap12Fixed P α g)^[n] x 0| < δ ∧
      |(partialReturnMap12Fixed P α g)^[n] x 1 - g| < δ) ∧
    poincareMap12Fixed P α g x = pairVec 0 g + (1 / α ^ 2) • (x - pairVec 0 g) := by
  intro g δ
  have h1 := partialReturnMap12Fixed_step P hα hp hx₀ hx₁
  have hiter : ∀ n : ℕ, |(partialReturnMap12Fixed P α g)^[n] x 0| < δ ∧
      |(partialReturnMap12Fixed P α g)^[n] x 1 - g| < δ := fun n ↦ by
    induction n with
    | zero => exact ⟨hx₀, hx₁⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']; exact (partialReturnMap12Fixed_step P hα hp ih.1 ih.2).2
  refine ⟨h1.2, hiter, ?_⟩
  rw [poincareMap12Fixed_def, show Nat.lcm 1 2 = 2 by decide, Function.iterate_succ_apply',
    Function.iterate_one, (partialReturnMap12Fixed_step P hα hp h1.2.1 h1.2.2).1, h1.1]
  apply fin2_ext <;> simp only [pairVec_zero, pairVec_one, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul] <;> ring

/-- Three-step orbit invariance under `partialReturnMap12Switching` on the half-radius box
`{|x 0| < δ / 2 ∧ |x 1 - g| < δ / 2}` and contraction formula for `poincareMap12Switching`. -/
theorem partialReturnMap12Switching_iter_in_box (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α / 2)
    (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α / 2) :
    let g := gFormula12 P α
    let δ := pertRadius12 P α
    let F := partialReturnMap12Switching P α g
    (|F x 0| < δ ∧ |F x 1 - g| < δ) ∧
    (|F^[2] x 0| < δ ∧ |F^[2] x 1 - g| < δ) ∧
    poincareMap12Switching P α g x = pairVec 0 g + (1 / α ^ 3) • (x - pairVec 0 g) ∧
    (|poincareMap12Switching P α g x 0| < δ / 2 ∧
      |poincareMap12Switching P α g x 1 - g| < δ / 2) := by
  intro g δ F
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hδ_pos : 0 < δ := pertRadius12_pos P hα hp
  have ⟨hx₀', hx₁'⟩ : |x 0| < δ ∧ |x 1 - g| < δ := ⟨by linarith, by linarith⟩
  have hstep1 : F x = pairVec ((g - x 1) / α) (g + (x 0 - (x 1 - g)) / α) :=
    partialReturnMap12Switching_step P hα hp hx₀' hx₁'
  have hy₁ : |F x 0| < δ ∧ |F x 1 - g| < δ := by
    rw [hstep1]; refine ⟨?_, ?_⟩
    · rw [pairVec_zero, abs_div, abs_of_pos hα_pos, abs_sub_comm]
      exact (div_le_self (abs_nonneg _) hα).trans_lt hx₁'
    · rw [pairVec_one, add_sub_cancel_left, abs_div, abs_of_pos hα_pos]
      exact (div_le_self (abs_nonneg _) hα).trans_lt ((abs_sub _ _).trans_lt (by linarith))
  have hstep2 : F (F x) = pairVec ((g - F x 1) / α) (g + (F x 0 - (F x 1 - g)) / α) :=
    partialReturnMap12Switching_step P hα hp hy₁.1 hy₁.2
  have hF2_eq : F^[2] x = pairVec (((x 1 - g) - x 0) / α ^ 2) (g - x 0 / α ^ 2) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep2, hstep1]
    apply fin2_ext <;> simp only [pairVec_zero, pairVec_one] <;> ring
  have h1_le_sq : 1 ≤ α ^ 2 := by nlinarith
  have hy₂ : |F^[2] x 0| < δ ∧ |F^[2] x 1 - g| < δ := by
    rw [hF2_eq]; refine ⟨?_, ?_⟩
    · rw [pairVec_zero, abs_div, abs_of_pos (sq_pos_of_pos hα_pos)]
      exact (div_le_self (abs_nonneg _) h1_le_sq).trans_lt ((abs_sub _ _).trans_lt (by linarith))
    · rw [pairVec_one, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hα_pos)]
      exact (div_le_self (abs_nonneg _) h1_le_sq).trans_lt hx₀'
  have hpoinc : poincareMap12Switching P α g x =
      pairVec 0 g + (1 / α ^ 3) • (x - pairVec 0 g) := by
    rw [poincareMap12Switching_def]; change F (F^[2] x) = _; dsimp only [F]
    rw [partialReturnMap12Switching_step P hα hp hy₂.1 hy₂.2, hF2_eq]
    apply fin2_ext <;> simp only [pairVec_zero, pairVec_one, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul] <;> ring
  refine ⟨hy₁, hy₂, hpoinc, ?_, ?_⟩ <;> rw [hpoinc] <;>
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, pairVec_zero, pairVec_one,
      smul_eq_mul, sub_zero, zero_add, add_sub_cancel_left, one_div_mul_eq_div, abs_div,
      abs_of_pos (pow_pos hα_pos 3)]
  · exact (div_le_self (abs_nonneg _) (one_le_pow₀ hα)).trans_lt hx₀
  · exact (div_le_self (abs_nonneg _) (one_le_pow₀ hα)).trans_lt hx₁

/-! ### Jacobian Matrices and Fréchet Derivatives -/

/-- Jacobian matrix $DF_{\mathbf{f}}$ of `partialReturnMap12Fixed`. -/
noncomputable def jacobian12Fixed (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 / α | 1, 0 => 1 / α | _, _ => 0

/-- Jacobian matrix $DF_{\mathbf{s}}$ of `partialReturnMap12Switching`. -/
noncomputable def jacobian12Switching (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with | 0, 1 => -(1 / α) | 1, 0 => 1 / α | 1, 1 => -(1 / α) | _, _ => 0

theorem jacobian12Fixed_def (α : ℝ) : jacobian12Fixed α =
    Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 / α | 1, 0 => 1 / α | _, _ => 0 := by
  unfold jacobian12Fixed; rfl
theorem jacobian12Switching_def (α : ℝ) : jacobian12Switching α = Matrix.of fun i j ↦
    match i, j with | 0, 1 => -(1 / α) | 1, 0 => 1 / α | 1, 1 => -(1 / α) | _, _ => 0 := by
  unfold jacobian12Switching; rfl

/-- Continuous linear map `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` for `jacobian12Fixed`. -/
noncomputable def dfFixedCLM (α : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    if i = 0 then (1 / α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    else (1 / α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0

/-- Continuous linear map `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` for `jacobian12Switching`. -/
noncomputable def dfSwitchingCLM (α : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    if i = 0 then (-(1 / α)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    else (1 / α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      (1 / α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

theorem dfFixedCLM_def (α : ℝ) : dfFixedCLM α = ContinuousLinearMap.pi fun i ↦
    if i = 0 then (1 / α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    else (1 / α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 := by
  unfold dfFixedCLM; rfl
theorem dfSwitchingCLM_def (α : ℝ) : dfSwitchingCLM α = ContinuousLinearMap.pi fun i ↦
    if i = 0 then (-(1 / α)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    else (1 / α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      (1 / α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
  unfold dfSwitchingCLM; rfl
@[simp] theorem dfFixedCLM_apply (α : ℝ) (v : Fin 2 → ℝ) :
    dfFixedCLM α v = pairVec (v 1 / α) (v 0 / α) := by
  apply fin2_ext <;> simp [dfFixedCLM_def, div_eq_inv_mul]
@[simp] theorem dfSwitchingCLM_apply (α : ℝ) (v : Fin 2 → ℝ) :
    dfSwitchingCLM α v = pairVec (-v 1 / α) ((v 0 - v 1) / α) := by
  apply fin2_ext <;> simp [dfSwitchingCLM_def] <;> ring

theorem toMatrix'_dfFixedCLM (α : ℝ) :
    LinearMap.toMatrix' (dfFixedCLM α : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = jacobian12Fixed α := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dfFixedCLM_def, jacobian12Fixed_def, LinearMap.toMatrix'_apply]
theorem toMatrix'_dfSwitchingCLM (α : ℝ) :
    LinearMap.toMatrix' (dfSwitchingCLM α : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      jacobian12Switching α := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dfSwitchingCLM_def, jacobian12Switching_def, LinearMap.toMatrix'_apply]
theorem dfFixedCLM_eq_toLin' (α : ℝ) :
    dfFixedCLM α = (Matrix.toLin' (jacobian12Fixed α)).toContinuousLinearMap := by
  ext v i; fin_cases i <;>
    simp [jacobian12Fixed_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      div_eq_inv_mul]
theorem dfSwitchingCLM_eq_toLin' (α : ℝ) :
    dfSwitchingCLM α = (Matrix.toLin' (jacobian12Switching α)).toContinuousLinearMap := by
  ext v i; fin_cases i <;>
    (simp [jacobian12Switching_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; ring)

private lemma box12_mem_nhds (P : RegionParams) (α : ℝ) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    {y : Fin 2 → ℝ |
      |y 0| < pertRadius12 P α ∧ |y 1 - gFormula12 P α| < pertRadius12 P α} ∈ 𝓝 x :=
  ((isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp ((continuous_apply 1).sub continuous_const))
      continuous_const)).mem_nhds ⟨hx₀, hx₁⟩

/-- Fréchet derivative of `partialReturnMap12Fixed` on the open `pertRadius12` box. -/
theorem hasFDerivAt_partialReturnMap12Fixed (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    HasFDerivAt (partialReturnMap12Fixed P α (gFormula12 P α)) (dfFixedCLM α) x := by
  let g := gFormula12 P α
  let c : Fin 2 → ℝ := pairVec (-g / α) (1 - P.r₂ + P.s₁ + (P.r₂ - P.s₁ - g) / α)
  have hev : partialReturnMap12Fixed P α g =ᶠ[𝓝 x] fun y ↦ dfFixedCLM α y + c := by
    filter_upwards [box12_mem_nhds P α hx₀ hx₁] with y hy
    rw [partialReturnMap12Fixed_eq_affine P hα hp hy.1 hy.2]; apply fin2_ext <;> simp [c] <;> ring
  exact ((dfFixedCLM α).hasFDerivAt.add_const c).congr_of_eventuallyEq hev

/-- Fréchet derivative of `partialReturnMap12Switching` on the open `pertRadius12` box. -/
theorem hasFDerivAt_partialReturnMap12Switching (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    HasFDerivAt (partialReturnMap12Switching P α (gFormula12 P α)) (dfSwitchingCLM α) x := by
  let g := gFormula12 P α
  let c : Fin 2 → ℝ := pairVec (g / α) (1 - P.r₂ + P.s₁ + (P.r₂ - P.s₁) / α)
  have hev : partialReturnMap12Switching P α g =ᶠ[𝓝 x] fun y ↦ dfSwitchingCLM α y + c := by
    filter_upwards [box12_mem_nhds P α hx₀ hx₁] with y hy
    rw [partialReturnMap12Switching_eq_affine P hα hp hy.1 hy.2]
    apply fin2_ext <;> simp [c] <;> ring
  exact ((dfSwitchingCLM α).hasFDerivAt.add_const c).congr_of_eventuallyEq hev

/-- Chain-rule Fréchet derivative of `poincareMap12Fixed` at `pairVec 0 g`. -/
theorem hasFDerivAt_poincareMap12Fixed (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    HasFDerivAt (poincareMap12Fixed P α (gFormula12 P α)) ((dfFixedCLM α).comp (dfFixedCLM α))
        (pairVec 0 (gFormula12 P α)) ∧
      LinearMap.toMatrix' (((dfFixedCLM α).comp (dfFixedCLM α) :
        (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).toLinearMap) = (jacobian12Fixed α) ^ 2 := by
  set F := partialReturnMap12Fixed P α (gFormula12 P α)
  have hδ := pertRadius12_pos P hα hp
  have hfix : F (pairVec 0 (gFormula12 P α)) = pairVec 0 (gFormula12 P α) :=
    partialReturnMap12Fixed_pcs_fixedPt P hα hp
  have hd := hasFDerivAt_partialReturnMap12Fixed P hα hp (x := pairVec 0 (gFormula12 P α))
    (by simpa using hδ) (by simpa using hδ)
  have hf : poincareMap12Fixed P α (gFormula12 P α) = F ∘ F := by
    funext y
    simp [F, poincareMap12Fixed_def, show Nat.lcm 1 2 = 2 by decide, Function.iterate_succ_apply']
  refine ⟨hf ▸ (hfix ▸ hd).comp (pairVec 0 (gFormula12 P α)) hd, ?_⟩
  change LinearMap.toMatrix' ((dfFixedCLM α : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).comp
    (dfFixedCLM α : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) = _
  rw [LinearMap.toMatrix'_comp, toMatrix'_dfFixedCLM, sq]

/-- Chain-rule Fréchet derivative of `poincareMap12Switching` at `pairVec 0 g`. -/
theorem hasFDerivAt_poincareMap12Switching (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    HasFDerivAt (poincareMap12Switching P α (gFormula12 P α))
        ((dfSwitchingCLM α).comp ((dfSwitchingCLM α).comp (dfSwitchingCLM α)))
        (pairVec 0 (gFormula12 P α)) ∧
      LinearMap.toMatrix' (((dfSwitchingCLM α).comp ((dfSwitchingCLM α).comp
        (dfSwitchingCLM α)) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).toLinearMap) =
          (jacobian12Switching α) ^ 3 := by
  set F := partialReturnMap12Switching P α (gFormula12 P α)
  have hδ := pertRadius12_pos P hα hp
  have hfix : F (pairVec 0 (gFormula12 P α)) = pairVec 0 (gFormula12 P α) :=
    partialReturnMap12Switching_pcs_fixedPt P hα hp
  have hd := hasFDerivAt_partialReturnMap12Switching P hα hp (x := pairVec 0 (gFormula12 P α))
    (by simpa using hδ) (by simpa using hδ)
  have hf : poincareMap12Switching P α (gFormula12 P α) = F ∘ (F ∘ F) := by
    funext y; simp [F, poincareMap12Switching_def, Function.iterate_succ_apply']
  have hd2 := (hfix ▸ hd).comp (pairVec 0 (gFormula12 P α)) hd
  refine ⟨hf ▸ ((by simp [hfix] : (F ∘ F) (pairVec 0 (gFormula12 P α)) =
    pairVec 0 (gFormula12 P α)) ▸ hd).comp (pairVec 0 (gFormula12 P α)) hd2, ?_⟩
  change LinearMap.toMatrix' ((dfSwitchingCLM α : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).comp
    ((dfSwitchingCLM α : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).comp
      (dfSwitchingCLM α : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))) = _
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, toMatrix'_dfSwitchingCLM, pow_three]

/-- Closed-form matrix square $(DF_{\mathbf{f}})^2 = \alpha^{-2} I_2$. -/
theorem jacobian12Fixed_sq (α : ℝ) :
    (jacobian12Fixed α) ^ 2 = (1 / α ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, jacobian12Fixed_def]

/-- Closed-form matrix cube $(DF_{\mathbf{s}})^3 = \alpha^{-3} I_2$. -/
theorem jacobian12Switching_cube (α : ℝ) :
    (jacobian12Switching α) ^ 3 = (1 / α ^ 3) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_three, Matrix.mul_apply, Fin.sum_univ_two, jacobian12Switching_def] <;> ring

/-- Exact `Matrix.toLin'` Fréchet derivative of `poincareMap12Fixed` at `pairVec 0 g`. -/
theorem hasFDerivAt_poincareMap12Fixed_toLin' (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    HasFDerivAt (poincareMap12Fixed P α (gFormula12 P α))
      (Matrix.toLin' ((jacobian12Fixed α) ^ 2)).toContinuousLinearMap
      (pairVec 0 (gFormula12 P α)) := by
  rw [show (Matrix.toLin' ((jacobian12Fixed α) ^ 2)).toContinuousLinearMap =
    (dfFixedCLM α).comp (dfFixedCLM α) by
      ext v i; fin_cases i <;> (simp [jacobian12Fixed_sq]; ring)]
  exact (hasFDerivAt_poincareMap12Fixed P hα hp).1

/-- Exact `Matrix.toLin'` Fréchet derivative of `poincareMap12Switching` at `pairVec 0 g`. -/
theorem hasFDerivAt_poincareMap12Switching_toLin' (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    HasFDerivAt (poincareMap12Switching P α (gFormula12 P α))
      (Matrix.toLin' ((jacobian12Switching α) ^ 3)).toContinuousLinearMap
      (pairVec 0 (gFormula12 P α)) := by
  rw [show (Matrix.toLin' ((jacobian12Switching α) ^ 3)).toContinuousLinearMap =
    (dfSwitchingCLM α).comp ((dfSwitchingCLM α).comp (dfSwitchingCLM α)) by
      ext v i; fin_cases i <;> (simp [jacobian12Switching_cube]; ring)]
  exact (hasFDerivAt_poincareMap12Switching P hα hp).1

/-! ### Characteristic Polynomials and Nonlinear Asymptotic Stability -/

section Stability

open Polynomial
open scoped Polynomial

/-- Characteristic polynomial $\lambda^2 - 1/\alpha^2$ of `jacobian12Fixed α`. -/
theorem charpoly_jacobian12Fixed (α : ℝ) :
    (jacobian12Fixed α).charpoly = X ^ 2 - C (1 / α ^ 2) := by
  rw [Matrix.charpoly_fin_two,
    show (jacobian12Fixed α).trace = 0 by simp [Matrix.trace, Matrix.diag, jacobian12Fixed_def],
    show (jacobian12Fixed α).det = -(1 / α ^ 2) by
      simp [Matrix.det_fin_two, jacobian12Fixed_def]; ring]
  simp [sub_eq_add_neg]

/-- Characteristic polynomial $\lambda^2 + (1/\alpha)\lambda + 1/\alpha^2$ of
`jacobian12Switching α`. -/
theorem charpoly_jacobian12Switching (α : ℝ) :
    (jacobian12Switching α).charpoly = X ^ 2 + C (1 / α) * X + C (1 / α ^ 2) := by
  rw [Matrix.charpoly_fin_two,
    show (jacobian12Switching α).trace = -(1 / α) by
      simp [Matrix.trace, Matrix.diag, jacobian12Switching_def],
    show (jacobian12Switching α).det = 1 / α ^ 2 by
      simp [Matrix.det_fin_two, jacobian12Switching_def]; ring, map_neg]; ring

/-- Characteristic polynomial $(\lambda - 1/\alpha^2)^2$ of `(jacobian12Fixed α) ^ 2`. -/
theorem charpoly_jacobian12Fixed_sq (α : ℝ) :
    ((jacobian12Fixed α) ^ 2).charpoly = (X - C (1 / α ^ 2)) ^ 2 := by
  rw [jacobian12Fixed_sq, Matrix.charpoly_fin_two,
    show ((1 / α ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 * (1 / α ^ 2) by
      simp [Matrix.trace, Matrix.diag],
    show ((1 / α ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (1 / α ^ 2) ^ 2 by simp,
    map_mul, map_pow, map_ofNat, sub_sq]; ring

/-- Characteristic polynomial $(\lambda - 1/\alpha^3)^2$ of `(jacobian12Switching α) ^ 3`. -/
theorem charpoly_jacobian12Switching_cube (α : ℝ) :
    ((jacobian12Switching α) ^ 3).charpoly = (X - C (1 / α ^ 3)) ^ 2 := by
  rw [jacobian12Switching_cube, Matrix.charpoly_fin_two,
    show ((1 / α ^ 3) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 * (1 / α ^ 3) by
      simp [Matrix.trace, Matrix.diag],
    show ((1 / α ^ 3) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (1 / α ^ 3) ^ 2 by simp,
    map_mul, map_pow, map_ofNat, sub_sq]; ring

/-- Every complex eigenvalue of `jacobian12Fixed α` has modulus $1 / \alpha$. -/
theorem norm_root_jacobian12Fixed {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : aeval z (jacobian12Fixed α).charpoly = 0) : ‖z‖ = 1 / α := by
  rw [charpoly_jacobian12Fixed] at hz
  have hsq : z ^ 2 = ((1 / α : ℝ) : ℂ) ^ 2 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C] at hz
    change z ^ 2 - ((1 / α ^ 2 : ℝ) : ℂ) = 0 at hz; push_cast at hz ⊢; linear_combination hz
  have hnorm_sq : ‖z‖ ^ 2 = (1 / α) ^ 2 := by
    rw [← norm_pow, hsq, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg z, show (0 : ℝ) < 1 / α by positivity]

/-- Every complex eigenvalue of `jacobian12Switching α` has modulus $1 / \alpha$. -/
theorem norm_root_jacobian12Switching {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : aeval z (jacobian12Switching α).charpoly = 0) : ‖z‖ = 1 / α := by
  rw [charpoly_jacobian12Switching] at hz
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hz
  change z ^ 2 + ((1 / α : ℝ) : ℂ) * z + ((1 / α ^ 2 : ℝ) : ℂ) = 0 at hz
  have hcube : z ^ 3 = ((1 / α : ℝ) : ℂ) ^ 3 := by
    have hmul := congrArg (fun w ↦ (z - ((1 / α : ℝ) : ℂ)) * w) hz
    simp only [mul_zero] at hmul; push_cast at hmul ⊢; linear_combination hmul
  have hnorm_cube : ‖z‖ ^ 3 = (1 / α) ^ 3 := by
    rw [← norm_pow, hcube, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hfac : (‖z‖ - 1 / α) * (‖z‖ ^ 2 + ‖z‖ * (1 / α) + (1 / α) ^ 2) = 0 := by linarith
  have hquad_pos : 0 < ‖z‖ ^ 2 + ‖z‖ * (1 / α) + (1 / α) ^ 2 := by positivity
  rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith

/-- Under $\alpha > 1$, `jacobian12Fixed α` is asymptotically stable. -/
theorem isJacobianAsymptoticallyStable_jacobian12Fixed {α : ℝ} (hα : 1 < α) :
    IsJacobianAsymptoticallyStable (jacobian12Fixed α) := fun _ hz ↦ by
  rw [norm_root_jacobian12Fixed (zero_lt_one.trans hα) hz]
  exact (div_lt_one (zero_lt_one.trans hα)).mpr hα

/-- Under $\alpha > 1$, `jacobian12Switching α` is asymptotically stable. -/
theorem isJacobianAsymptoticallyStable_jacobian12Switching {α : ℝ} (hα : 1 < α) :
    IsJacobianAsymptoticallyStable (jacobian12Switching α) := fun _ hz ↦ by
  rw [norm_root_jacobian12Switching (zero_lt_one.trans hα) hz]
  exact (div_lt_one (zero_lt_one.trans hα)).mpr hα

/-- Under $\alpha > 1$, `(jacobian12Fixed α) ^ 2` is asymptotically stable. -/
theorem isJacobianAsymptoticallyStable_jacobian12Fixed_sq {α : ℝ} (hα : 1 < α) :
    IsJacobianAsymptoticallyStable ((jacobian12Fixed α) ^ 2) := fun z hz ↦ by
  rw [charpoly_jacobian12Fixed_sq] at hz
  simp only [map_pow, map_sub, aeval_X, aeval_C, sq_eq_zero_iff, sub_eq_zero] at hz
  rw [show z = ((1 / α ^ 2 : ℝ) : ℂ) by simpa using hz, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact (div_lt_one (by positivity)).mpr (by nlinarith)

/-- Under $\alpha > 1$, `(jacobian12Switching α) ^ 3` is asymptotically stable. -/
theorem isJacobianAsymptoticallyStable_jacobian12Switching_cube {α : ℝ} (hα : 1 < α) :
    IsJacobianAsymptoticallyStable ((jacobian12Switching α) ^ 3) := fun z hz ↦ by
  rw [charpoly_jacobian12Switching_cube] at hz
  simp only [map_pow, map_sub, aeval_X, aeval_C, sq_eq_zero_iff, sub_eq_zero] at hz
  rw [show z = ((1 / α ^ 3 : ℝ) : ℂ) by simpa using hz, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ hα (by norm_num))

end Stability

private lemma hasFDerivAt_partialReturnMap12Fixed_pcs (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    HasFDerivAt (partialReturnMap12Fixed P α (gFormula12 P α))
      (Matrix.toLin' (jacobian12Fixed α)).toContinuousLinearMap (pairVec 0 (gFormula12 P α)) := by
  have hδ := pertRadius12_pos P hα hp; rw [← dfFixedCLM_eq_toLin']
  exact hasFDerivAt_partialReturnMap12Fixed P hα hp (by simpa using hδ) (by simpa using hδ)

private lemma hasFDerivAt_partialReturnMap12Switching_pcs (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    HasFDerivAt (partialReturnMap12Switching P α (gFormula12 P α))
      (Matrix.toLin' (jacobian12Switching α)).toContinuousLinearMap
      (pairVec 0 (gFormula12 P α)) := by
  have hδ := pertRadius12_pos P hα hp; rw [← dfSwitchingCLM_eq_toLin']
  exact hasFDerivAt_partialReturnMap12Switching P hα hp (by simpa using hδ) (by simpa using hδ)

theorem isDiscreteLocallyAsymptoticallyStable_partialReturnMap12Fixed (P : RegionParams)
    {α : ℝ} (hα : 1 < α) (hp : IsMode12EventOrderParams P α) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (partialReturnMap12Fixed P α (gFormula12 P α)) (pairVec 0 (gFormula12 P α)) :=
  isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable
    (partialReturnMap12Fixed_pcs_fixedPt P hα.le hp)
    (hasFDerivAt_partialReturnMap12Fixed_pcs P hα.le hp)
    (isJacobianAsymptoticallyStable_jacobian12Fixed hα)
theorem isDiscreteLocallyAsymptoticallyStable_partialReturnMap12Switching (P : RegionParams)
    {α : ℝ} (hα : 1 < α) (hp : IsMode12EventOrderParams P α) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (partialReturnMap12Switching P α (gFormula12 P α)) (pairVec 0 (gFormula12 P α)) :=
  isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable
    (partialReturnMap12Switching_pcs_fixedPt P hα.le hp)
    (hasFDerivAt_partialReturnMap12Switching_pcs P hα.le hp)
    (isJacobianAsymptoticallyStable_jacobian12Switching hα)
theorem isDiscreteLocallyAsymptoticallyStable_poincareMap12Fixed (P : RegionParams)
    {α : ℝ} (hα : 1 < α) (hp : IsMode12EventOrderParams P α) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (poincareMap12Fixed P α (gFormula12 P α)) (pairVec 0 (gFormula12 P α)) :=
  isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable
    (poincareMap12_pcs_fixedPt P hα.le hp).1 (hasFDerivAt_poincareMap12Fixed_toLin' P hα.le hp)
    (isJacobianAsymptoticallyStable_jacobian12Fixed_sq hα)
theorem isDiscreteLocallyAsymptoticallyStable_poincareMap12Switching (P : RegionParams)
    {α : ℝ} (hα : 1 < α) (hp : IsMode12EventOrderParams P α) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (poincareMap12Switching P α (gFormula12 P α)) (pairVec 0 (gFormula12 P α)) :=
  isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable
    (poincareMap12_pcs_fixedPt P hα.le hp).2 (hasFDerivAt_poincareMap12Switching_toLin' P hα.le hp)
    (isJacobianAsymptoticallyStable_jacobian12Switching_cube hα)

theorem isDiscreteAttractingPt_partialReturnMap12Fixed (P : RegionParams) {α : ℝ} (hα : 1 < α)
    (hp : IsMode12EventOrderParams P α) :
    Dynamics.IsDiscreteAttractingPt
      (partialReturnMap12Fixed P α (gFormula12 P α)) (pairVec 0 (gFormula12 P α)) :=
  isDiscreteAttractingPt_of_isJacobianAsymptoticallyStable
    (partialReturnMap12Fixed_pcs_fixedPt P hα.le hp)
    (hasFDerivAt_partialReturnMap12Fixed_pcs P hα.le hp)
    (isJacobianAsymptoticallyStable_jacobian12Fixed hα)
theorem isDiscreteAttractingPt_partialReturnMap12Switching (P : RegionParams) {α : ℝ} (hα : 1 < α)
    (hp : IsMode12EventOrderParams P α) :
    Dynamics.IsDiscreteAttractingPt
      (partialReturnMap12Switching P α (gFormula12 P α)) (pairVec 0 (gFormula12 P α)) :=
  isDiscreteAttractingPt_of_isJacobianAsymptoticallyStable
    (partialReturnMap12Switching_pcs_fixedPt P hα.le hp)
    (hasFDerivAt_partialReturnMap12Switching_pcs P hα.le hp)
    (isJacobianAsymptoticallyStable_jacobian12Switching hα)
theorem isDiscreteAttractingPt_poincareMap12Fixed (P : RegionParams) {α : ℝ} (hα : 1 < α)
    (hp : IsMode12EventOrderParams P α) :
    Dynamics.IsDiscreteAttractingPt
      (poincareMap12Fixed P α (gFormula12 P α)) (pairVec 0 (gFormula12 P α)) :=
  isDiscreteAttractingPt_of_isJacobianAsymptoticallyStable
    (poincareMap12_pcs_fixedPt P hα.le hp).1 (hasFDerivAt_poincareMap12Fixed_toLin' P hα.le hp)
    (isJacobianAsymptoticallyStable_jacobian12Fixed_sq hα)
theorem isDiscreteAttractingPt_poincareMap12Switching (P : RegionParams) {α : ℝ} (hα : 1 < α)
    (hp : IsMode12EventOrderParams P α) :
    Dynamics.IsDiscreteAttractingPt
      (poincareMap12Switching P α (gFormula12 P α)) (pairVec 0 (gFormula12 P α)) :=
  isDiscreteAttractingPt_of_isJacobianAsymptoticallyStable
    (poincareMap12_pcs_fixedPt P hα.le hp).2 (hasFDerivAt_poincareMap12Switching_toLin' P hα.le hp)
    (isJacobianAsymptoticallyStable_jacobian12Switching_cube hα)

/-! ### Existence of Asymptotically Stable Mode 1:2 PCS and Benchmark -/

/-- Existence and nonlinear asymptotic stability of a mode $1:2$ PCS for any positive feedback
function $\rho$ with $0 < \rho(1/3)$ (`Theorem 3.4`). -/
theorem exists_asymptoticallyStable_mode12PCS {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (hpos : 0 < ρ (1 / 3)) :
    ∃ P : RegionParams, ∃ g ∈ Set.Ico (0 : ℝ) 1, ∃ X : ℝ → ClusterState 1 2,
      IsModePCS P ρ 1 2 g X ∧ g = gFormula12 P (alpha12 ρ) ∧
      IsMode12EventOrderParams P (alpha12 ρ) ∧
      FollowsEventOrder P (fun t ↦ (pcsCycle12 P (alpha12 ρ) g t).daughter) canonicalEventOrder
        [pcsTime₁ P g, pcsTime₂ P, pcsTime₃ P (alpha12 ρ) g, pcsTime₄ P, g] ∧
      IsClusterODESolutionOn P ρ (pcsCycle12 P (alpha12 ρ) g) 0 g ∧
      partialReturnMap12Fixed P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      partialReturnMap12Switching P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      poincareMap12Fixed P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      poincareMap12Switching P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      IsJacobianAsymptoticallyStable (jacobian12Fixed (alpha12 ρ)) ∧
      IsJacobianAsymptoticallyStable (jacobian12Switching (alpha12 ρ)) ∧
      IsJacobianAsymptoticallyStable ((jacobian12Fixed (alpha12 ρ)) ^ 2) ∧
      IsJacobianAsymptoticallyStable ((jacobian12Switching (alpha12 ρ)) ^ 3) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (poincareMap12Fixed P (alpha12 ρ) g) (pairVec 0 g) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (poincareMap12Switching P (alpha12 ρ) g) (pairVec 0 g) ∧
      Dynamics.IsDiscreteAttractingPt (poincareMap12Fixed P (alpha12 ρ) g) (pairVec 0 g) ∧
      Dynamics.IsDiscreteAttractingPt
        (poincareMap12Switching P (alpha12 ρ) g) (pairVec 0 g) := by
  let P := witnessMode12Params hρ; let α := alpha12 ρ; let g := gFormula12 P α
  have hα : 1 < α := one_lt_alpha12 hpos
  have hp : IsMode12EventOrderParams P α := isMode12EventOrderParams_witnessMode12Params hρ
  have hfix := poincareMap12_pcs_fixedPt P hα.le hp
  refine ⟨P, g, hp.gFormula12_mem_Ico, pcsTraj12 P α g, isModePCS_pcsTraj12 P hρ hp, rfl, hp,
    ?_, pcsCycle12_isClusterODESolutionOn P hρ hp,
    partialReturnMap12Fixed_pcs_fixedPt P hα.le hp,
    partialReturnMap12Switching_pcs_fixedPt P hα.le hp, hfix.1, hfix.2,
    isJacobianAsymptoticallyStable_jacobian12Fixed hα,
    isJacobianAsymptoticallyStable_jacobian12Switching hα,
    isJacobianAsymptoticallyStable_jacobian12Fixed_sq hα,
    isJacobianAsymptoticallyStable_jacobian12Switching_cube hα,
    isDiscreteLocallyAsymptoticallyStable_poincareMap12Fixed P hα hp,
    isDiscreteLocallyAsymptoticallyStable_poincareMap12Switching P hα hp,
    isDiscreteAttractingPt_poincareMap12Fixed P hα hp,
    isDiscreteAttractingPt_poincareMap12Switching P hα hp⟩
  have hfe := pcsCycle12_followsEventOrder P (zero_lt_one.trans hα) hp; dsimp only at hfe
  rwa [pcsTimeStar_eq_gFormula12 P (zero_lt_one.trans hα).ne' (by linarith)] at hfe

/-- Existence and nonlinear asymptotic stability of a mode $1:2$ PCS under any strictly positive
feedback function `IsStrictPositiveFeedback ρ`. -/
theorem exists_asymptoticallyStable_mode12PCS_of_strict {ρ : ℝ → ℝ}
    (hρ : IsStrictPositiveFeedback ρ) :
    ∃ P : RegionParams, ∃ g ∈ Set.Ico (0 : ℝ) 1, ∃ X : ℝ → ClusterState 1 2,
      IsModePCS P ρ 1 2 g X ∧ g = gFormula12 P (alpha12 ρ) ∧
      IsMode12EventOrderParams P (alpha12 ρ) ∧
      FollowsEventOrder P (fun t ↦ (pcsCycle12 P (alpha12 ρ) g t).daughter) canonicalEventOrder
        [pcsTime₁ P g, pcsTime₂ P, pcsTime₃ P (alpha12 ρ) g, pcsTime₄ P, g] ∧
      IsClusterODESolutionOn P ρ (pcsCycle12 P (alpha12 ρ) g) 0 g ∧
      partialReturnMap12Fixed P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      partialReturnMap12Switching P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      poincareMap12Fixed P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      poincareMap12Switching P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      IsJacobianAsymptoticallyStable (jacobian12Fixed (alpha12 ρ)) ∧
      IsJacobianAsymptoticallyStable (jacobian12Switching (alpha12 ρ)) ∧
      IsJacobianAsymptoticallyStable ((jacobian12Fixed (alpha12 ρ)) ^ 2) ∧
      IsJacobianAsymptoticallyStable ((jacobian12Switching (alpha12 ρ)) ^ 3) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (poincareMap12Fixed P (alpha12 ρ) g) (pairVec 0 g) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (poincareMap12Switching P (alpha12 ρ) g) (pairVec 0 g) ∧
      Dynamics.IsDiscreteAttractingPt (poincareMap12Fixed P (alpha12 ρ) g) (pairVec 0 g) ∧
      Dynamics.IsDiscreteAttractingPt
        (poincareMap12Switching P (alpha12 ρ) g) (pairVec 0 g) :=
  exists_asymptoticallyStable_mode12PCS hρ.isPositiveFeedback (hρ.pos_of_pos (by norm_num))

/-- Structural stability on a nonempty open parameter neighborhood: for any positive feedback
function $\rho$ with $0 < \rho(1/3)$, there exist admissible parameters $P_0$ and $\varepsilon > 0$
such that every $(s_1', s_2', r_1', r_2')$ within $\varepsilon$ of $P_0$ realizes an ODE-solving,
linearly and nonlinearly asymptotically stable mode $1:2$ PCS in both $\mathbf{C_f}$ and
$\mathbf{C_s}$. -/
theorem exists_open_asymptoticallyStable_mode12PCS {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (hpos : 0 < ρ (1 / 3)) :
    ∃ (P₀ : RegionParams) (ε : ℝ), 0 < ε ∧
      ∀ s₁' s₂' r₁' r₂' : ℝ,
        |s₁' - P₀.s₁| < ε → |s₂' - P₀.s₂| < ε → |r₁' - P₀.r₁| < ε → |r₂' - P₀.r₂| < ε →
        ∃ P' : RegionParams, P'.s₁ = s₁' ∧ P'.s₂ = s₂' ∧ P'.r₁ = r₁' ∧ P'.r₂ = r₂' ∧
          let α := alpha12 ρ
          let g := gFormula12 P' α
          g ∈ Set.Ico (0 : ℝ) 1 ∧
          IsMode12EventOrderParams P' α ∧
          IsModePCS P' ρ 1 2 g (pcsTraj12 P' α g) ∧
          IsClusterODESolutionOn P' ρ (pcsCycle12 P' α g) 0 g ∧
          IsJacobianAsymptoticallyStable ((jacobian12Fixed α) ^ 2) ∧
          IsJacobianAsymptoticallyStable ((jacobian12Switching α) ^ 3) ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (poincareMap12Fixed P' α g) (pairVec 0 g) ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (poincareMap12Switching P' α g) (pairVec 0 g) ∧
          Dynamics.IsDiscreteAttractingPt (poincareMap12Fixed P' α g) (pairVec 0 g) ∧
          Dynamics.IsDiscreteAttractingPt (poincareMap12Switching P' α g) (pairVec 0 g) := by
  have hα : 1 < alpha12 ρ := one_lt_alpha12 hpos
  obtain ⟨P₀, ε₀, hε₀, hOpen⟩ := exists_open_mode12EventOrderParams hρ
  let margin : ℝ :=
    min (min P₀.s₁ (P₀.s₂ - P₀.s₁)) (min (P₀.r₁ - P₀.s₂) (min (P₀.r₂ - P₀.r₁) (1 - P₀.r₂)))
  have hmargin_pos : 0 < margin := lt_min
    (lt_min P₀.s₁_pos (sub_pos.mpr P₀.s₁_lt_s₂))
    (lt_min (sub_pos.mpr P₀.s₂_lt_r₁)
      (lt_min (sub_pos.mpr P₀.r₁_lt_r₂) (sub_pos.mpr P₀.r₂_lt_one)))
  let ε : ℝ := min ε₀ (margin / 3)
  have hε_pos : 0 < ε := lt_min hε₀ (div_pos hmargin_pos (by norm_num))
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le_margin : 3 * ε ≤ margin := by
    have h1 : ε ≤ margin / 3 := min_le_right _ _
    linarith
  have hm₁ : margin ≤ P₀.s₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hm₂ : margin ≤ P₀.s₂ - P₀.s₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hm₃ : margin ≤ P₀.r₁ - P₀.s₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hm₄ : margin ≤ P₀.r₂ - P₀.r₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm₅ : margin ≤ 1 - P₀.r₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨P₀, ε, hε_pos, fun s₁' s₂' r₁' r₂' hs₁ hs₂ hr₁ hr₂ ↦ ?_⟩
  have hs₁' := abs_lt.mp hs₁
  have hs₂' := abs_lt.mp hs₂
  have hr₁' := abs_lt.mp hr₁
  have hr₂' := abs_lt.mp hr₂
  let P' : RegionParams :=
    { s₁ := s₁'
      s₂ := s₂'
      r₁ := r₁'
      r₂ := r₂'
      s₁_pos := by linarith
      s₁_lt_s₂ := by linarith
      s₂_lt_r₁ := by linarith
      r₁_lt_r₂ := by linarith
      r₂_lt_one := by linarith }
  have hp' : IsMode12EventOrderParams P' (alpha12 ρ) :=
    hOpen P' (hs₁.trans_le hε_le_ε₀) (hs₂.trans_le hε_le_ε₀)
      (hr₁.trans_le hε_le_ε₀) (hr₂.trans_le hε_le_ε₀)
  refine ⟨P', rfl, rfl, rfl, rfl, hp'.gFormula12_mem_Ico, hp',
    isModePCS_pcsTraj12 P' hρ hp',
    pcsCycle12_isClusterODESolutionOn P' hρ hp',
    isJacobianAsymptoticallyStable_jacobian12Fixed_sq hα,
    isJacobianAsymptoticallyStable_jacobian12Switching_cube hα,
    isDiscreteLocallyAsymptoticallyStable_poincareMap12Fixed P' hα hp',
    isDiscreteLocallyAsymptoticallyStable_poincareMap12Switching P' hα hp',
    isDiscreteAttractingPt_poincareMap12Fixed P' hα hp',
    isDiscreteAttractingPt_poincareMap12Switching P' hα hp'⟩

/-! ### Benchmark Instantiation on `defaultRegionParams` -/

/-- Concrete intended-domain verification on `defaultRegionParams` with linear feedback
$\rho(I) = \frac{9}{5} I$ ($\alpha = 8/5$, $g = 31/65$). -/
theorem defaultRegionParams_mode12_benchmark :
    let ρ : ℝ → ℝ := fun x ↦ (9 / 5 : ℝ) * x
    let g : ℝ := gFormula12 defaultRegionParams (alpha12 ρ)
    alpha12 ρ = 8 / 5 ∧ g = 31 / 65 ∧
    IsMode12EventOrderParams defaultRegionParams (alpha12 ρ) ∧
    IsModePCS defaultRegionParams ρ 1 2 g (pcsTraj12 defaultRegionParams (alpha12 ρ) g) ∧
    IsJacobianAsymptoticallyStable (jacobian12Fixed (alpha12 ρ)) ∧
    IsJacobianAsymptoticallyStable (jacobian12Switching (alpha12 ρ)) ∧
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (poincareMap12Fixed defaultRegionParams (alpha12 ρ) g) (pairVec 0 g) ∧
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (poincareMap12Switching defaultRegionParams (alpha12 ρ) g) (pairVec 0 g) := by
  intro ρ g
  have hρ_strict : IsStrictPositiveFeedback ρ := isStrictPositiveFeedback_const_mul (by norm_num)
  have hα_gt : 1 < alpha12 ρ := hρ_strict.one_lt_alpha12
  have hα_val : alpha12 ρ = 8 / 5 := by rw [alpha12_def]; dsimp [ρ]; norm_num
  have hg_val : g = 31 / 65 := by
    dsimp [g]; rw [hα_val, gFormula12_def, defaultRegionParams_r₂, defaultRegionParams_s₁]; norm_num
  have hp : IsMode12EventOrderParams defaultRegionParams (alpha12 ρ) := by
    rw [isMode12EventOrderParams_iff, show gFormula12 defaultRegionParams (alpha12 ρ) = 31 / 65
      from hg_val, hα_val, defaultRegionParams_s₁, defaultRegionParams_s₂,
      defaultRegionParams_r₁, defaultRegionParams_r₂]; norm_num
  exact ⟨hα_val, hg_val, hp,
    isModePCS_pcsTraj12 defaultRegionParams hρ_strict.isPositiveFeedback hp,
    isJacobianAsymptoticallyStable_jacobian12Fixed hα_gt,
    isJacobianAsymptoticallyStable_jacobian12Switching hα_gt,
    isDiscreteLocallyAsymptoticallyStable_poincareMap12Fixed defaultRegionParams hα_gt hp,
    isDiscreteLocallyAsymptoticallyStable_poincareMap12Switching defaultRegionParams hα_gt hp⟩

end Papers.arxiv_2608_03604
