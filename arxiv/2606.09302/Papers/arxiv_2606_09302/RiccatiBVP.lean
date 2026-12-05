module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht and Mathieu Laurière,
   "Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories",
   arXiv:2606.09302 (v2), https://arxiv.org/abs/2606.09302. Original paper copyright (c) 2026
   Grégoire Lambrecht and Mathieu Laurière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09302.LinearODE

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Normed

/-!
# Forward Matrix Riccati Decoupling and Linear Boundary Value Problems (Appendix A, Theorem 8)

Formalizes Appendix A, Theorem 8 (`\label{theorem:riccati_2}`, Abou-Kandil et al., Theorem 3.1.3)
of Grégoire Lambrecht and Mathieu Laurière, *Inverse Problems for Costs and Controls in LQG MFGs
via Mean Field Trajectories* (`arXiv:2606.09302v2`, `body.tex`), establishing positive-semidefinite
unit invertibility and forward Riccati decoupling for coupled two-point linear boundary value
problems.

## Main declarations

* `Papers.arxiv_2606_09302.isUnit_one_sub_mul_of_neg_posSemidef_of_posSemidef`: invertibility of
  `1 - Z * C` and `C * Z - 1` when `-Z` and `C` are positive semidefinite.
* `Papers.arxiv_2606_09302.IsForwardRiccatiSolOn`, `Papers.arxiv_2606_09302.IsLinearBVPSolOn`,
  `Papers.arxiv_2606_09302.exists_linearBVP_of_forwardRiccati`,
  `Papers.arxiv_2606_09302.eqOn_linearBVP_of_forwardRiccati`,
  `Papers.arxiv_2606_09302.linearBVP_decoupling_formula`: existence, uniqueness, decoupling, and
  terminal transition formula for coupled two-point linear boundary value problems on `[0, T]`.

## Source correspondence

Corresponds to `arXiv:2606.09302v2` (`body.tex`):
* Section 3.1 (Theorem 2 `\label{theorem:existence_uniqueness_mfg_lqg}`, Lemma 1
  `\label{lemma:barx0_mapsto_barxT}`), Section 3.2.2 (Theorem 4
  `\label{theorem:tildeQ=tildeQ'_cA=cA'_psi=psi'}`), and Appendix A, Theorem 8
  (`\label{theorem:riccati_2}`): `isUnit_one_sub_mul_of_neg_posSemidef_of_posSemidef`,
  `IsForwardRiccatiSolOn`, `IsLinearBVPSolOn`, `exists_linearBVP_of_forwardRiccati`,
  `eqOn_linearBVP_of_forwardRiccati`, `linearBVP_decoupling_formula`. Following Abou-Kandil et al.
  (Theorem 3.1.3) and the application in Theorem 4 to `K_T = (1/2) R⁻¹ Bᵀ Q̄_T`, the decoupling
  theorems allow arbitrary `K_T : Matrix (Fin n) (Fin n) ℝ` assuming only `(K_T * W T - 1).det ≠ 0`
  without requiring symmetry `K_T ∈ 𝕊^n_+` (see `README.md`, Note 2).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2606_09302

open Matrix Set
open scoped ContDiff Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- If `-Z` and `C` are real positive semidefinite matrices, then `1 - Z * C` and `C * Z - 1` are
units with nonzero determinants. -/
theorem isUnit_one_sub_mul_of_neg_posSemidef_of_posSemidef {n : ℕ}
    {Z C : Matrix (Fin n) (Fin n) ℝ} (hZ : (-Z).PosSemidef) (hC : C.PosSemidef) :
    IsUnit (1 - Z * C) ∧ (1 - Z * C).det ≠ 0 ∧ IsUnit (C * Z - 1) ∧ (C * Z - 1).det ≠ 0 := by
  have hunit_one_sub : IsUnit (1 - Z * C) := by
    refine mulVec_injective_iff_isUnit.mp fun v w hvw ↦ ?_
    rw [← sub_eq_zero]
    have hv0 : (1 - Z * C) *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
    have hZv : Z *ᵥ (C *ᵥ (v - w)) = v - w :=
      (sub_eq_zero.mp (by simpa only [sub_mulVec, one_mulVec, mulVec_mulVec] using hv0)).symm
    have hnegZ : (v - w) ⬝ᵥ (C *ᵥ (v - w)) ≤ 0 := by
      have hnn := hZ.dotProduct_mulVec_nonneg (C *ᵥ (v - w))
      have h1 : star (C *ᵥ (v - w)) ⬝ᵥ (-Z *ᵥ (C *ᵥ (v - w))) = -((v - w) ⬝ᵥ (C *ᵥ (v - w))) := by
        rw [star_trivial, neg_mulVec, hZv, dotProduct_neg, dotProduct_comm]
      rw [h1] at hnn; linarith
    have hCnn : 0 ≤ (v - w) ⬝ᵥ (C *ᵥ (v - w)) := by simpa using hC.dotProduct_mulVec_nonneg (v - w)
    have hCv : C *ᵥ (v - w) = 0 :=
      hC.dotProduct_mulVec_zero_iff.mp (by simpa using le_antisymm hnegZ hCnn)
    rw [← hZv, hCv, mulVec_zero]
  have hdet1 : (1 - Z * C).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hunit_one_sub).ne_zero
  have hdet2 : (C * Z - 1).det ≠ 0 := by
    rw [← neg_sub (1 : Matrix (Fin n) (Fin n) ℝ) (C * Z), det_neg, det_one_sub_mul_comm C Z]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet1
  exact ⟨hunit_one_sub, hdet1, (isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet2), hdet2⟩

/-- Classical solution predicate on `s : Set ℝ` for the forward matrix Riccati equation
`W'(t) = M₁₂(t) + M₁₁(t) * W(t) - W(t) * M₂₂(t) - W(t) * M₂₁(t) * W(t)`. -/
def IsForwardRiccatiSolOn {n : ℕ}
    (M₁₁ M₁₂ M₂₁ M₂₂ W : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt W (M₁₂ t + M₁₁ t * W t - W t * M₂₂ t - W t * M₂₁ t * W t) s t

/-- Definitional equation for `IsForwardRiccatiSolOn`. -/
theorem isForwardRiccatiSolOn_def {n : ℕ} (M₁₁ M₁₂ M₂₁ M₂₂ W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (s : Set ℝ) : IsForwardRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W s = (∀ t ∈ s,
      HasDerivWithinAt W (M₁₂ t + M₁₁ t * W t - W t * M₂₂ t - W t * M₂₁ t * W t) s t) := rfl

/-- Pointwise `HasDerivWithinAt` characterization of `IsForwardRiccatiSolOn`. -/
@[grind =]
theorem isForwardRiccatiSolOn_iff {n : ℕ}
    {M₁₁ M₁₂ M₂₁ M₂₂ W : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} :
    IsForwardRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W s ↔ ∀ t ∈ s,
      HasDerivWithinAt W (M₁₂ t + M₁₁ t * W t - W t * M₂₂ t - W t * M₂₁ t * W t) s t := Iff.rfl

/-- Coupled linear two-point boundary value problem predicate on `[0, T]`:
`x'(t) = M₁₁(t) *ᵥ x(t) + M₁₂(t) *ᵥ r(t)`, `r'(t) = M₂₁(t) *ᵥ x(t) + M₂₂(t) *ᵥ r(t)`,
`x(0) = x₀`, and `r(T) = K_T *ᵥ x(T)`. -/
def IsLinearBVPSolOn {n : ℕ} (T : ℝ)
    (M₁₁ M₁₂ M₂₁ M₂₂ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (K_T : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) (x r : ℝ → Fin n → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, HasDerivWithinAt x (M₁₁ t *ᵥ x t + M₁₂ t *ᵥ r t) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt r (M₂₁ t *ᵥ x t + M₂₂ t *ᵥ r t) (Icc 0 T) t) ∧
    x 0 = x₀ ∧ r T = K_T *ᵥ x T

/-- Definitional equation for `IsLinearBVPSolOn`. -/
theorem isLinearBVPSolOn_def {n : ℕ} (T : ℝ) (M₁₁ M₁₂ M₂₁ M₂₂ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (K_T : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) (x r : ℝ → Fin n → ℝ) :
    IsLinearBVPSolOn T M₁₁ M₁₂ M₂₁ M₂₂ K_T x₀ x r =
      ((∀ t ∈ Icc 0 T, HasDerivWithinAt x (M₁₁ t *ᵥ x t + M₁₂ t *ᵥ r t) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt r (M₂₁ t *ᵥ x t + M₂₂ t *ᵥ r t) (Icc 0 T) t) ∧
        x 0 = x₀ ∧ r T = K_T *ᵥ x T) := rfl

/-- Characterization of `IsLinearBVPSolOn`. -/
@[grind =]
theorem isLinearBVPSolOn_iff {n : ℕ} {T : ℝ} {M₁₁ M₁₂ M₂₁ M₂₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {K_T : Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ} {x r : ℝ → Fin n → ℝ} :
    IsLinearBVPSolOn T M₁₁ M₁₂ M₂₁ M₂₂ K_T x₀ x r ↔
      ((∀ t ∈ Icc 0 T, HasDerivWithinAt x (M₁₁ t *ᵥ x t + M₁₂ t *ᵥ r t) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt r (M₂₁ t *ᵥ x t + M₂₂ t *ᵥ r t) (Icc 0 T) t) ∧
        x 0 = x₀ ∧ r T = K_T *ᵥ x T) := Iff.rfl

private lemma det_one_sub_mul_ne_zero_of_mul_sub_one {n : ℕ}
    {K_T W_T : Matrix (Fin n) (Fin n) ℝ} (hdet : (K_T * W_T - 1).det ≠ 0) :
    (1 - W_T * K_T).det ≠ 0 := by
  have h1 : (1 - K_T * W_T).det ≠ 0 := fun hz ↦ hdet <| by
    rw [← neg_sub (1 : Matrix (Fin n) (Fin n) ℝ) (K_T * W_T), det_neg, hz, mul_zero]
  rwa [det_one_sub_mul_comm W_T K_T]

private lemma bvp_decoupling_aux {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {M₁₁ M₁₂ M₂₁ M₂₂ W : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM₁₁ : ContinuousOn M₁₁ (Icc 0 T)) (hM₂₁ : ContinuousOn M₂₁ (Icc 0 T))
    (hW : IsForwardRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W (Icc 0 T)) (hW0 : W 0 = 0)
    {K_T : Matrix (Fin n) (Fin n) ℝ} (hdet : (K_T * W T - 1).det ≠ 0)
    {x₀ : Fin n → ℝ} {x r : ℝ → Fin n → ℝ}
    (hsol : IsLinearBVPSolOn T M₁₁ M₁₂ M₂₁ M₂₂ K_T x₀ x r) :
    ∀ t ∈ Icc 0 T,
      ∀ Φ : ℝ → Matrix (Fin n) (Fin n) ℝ, Φ 0 = 1 →
        (∀ s ∈ Icc 0 T, HasDerivWithinAt Φ ((M₁₁ s - W s * M₂₁ s) * Φ s) (Icc 0 T) s) →
        x t = W t *ᵥ r t + Φ t *ᵥ x₀ ∧ x T = (1 - W T * K_T)⁻¹ *ᵥ (Φ T *ᵥ x₀) := by
  have hW_cont : ContinuousOn W (Icc 0 T) := fun t ht ↦ (hW t ht).continuousWithinAt
  have hMdec_cont : ContinuousOn (fun t ↦ M₁₁ t - W t * M₂₁ t) (Icc 0 T) :=
    hM₁₁.sub (hW_cont.mul hM₂₁)
  let q : ℝ → Fin n → ℝ := fun t ↦ x t - W t *ᵥ r t
  have hq_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt q ((M₁₁ t - W t * M₂₁ t) *ᵥ q t) (Icc 0 T) t := fun t ht ↦ by
    refine ((hsol.1 t ht).sub (hasDerivWithinAt_mulVec (hW t ht) (hsol.2.1 t ht))).congr_deriv ?_
    simp only [q, sub_mulVec, mulVec_sub, mulVec_add, add_mulVec, ← mulVec_mulVec]; abel
  have hq0 : q 0 = x₀ := by simp [q, hW0, hsol.2.2.1]
  have hq_eq : ∀ Φ : ℝ → Matrix (Fin n) (Fin n) ℝ, Φ 0 = 1 →
      (∀ s ∈ Icc 0 T, HasDerivWithinAt Φ ((M₁₁ s - W s * M₂₁ s) * Φ s) (Icc 0 T) s) →
      ∀ t ∈ Icc 0 T, q t = Φ t *ᵥ x₀ := fun Φ hΦ0 hΦ_deriv t ht ↦
    eqOn_Icc_of_vec_linear_ode hMdec_cont (f := 0)
      (fun s hs ↦ (hq_deriv s hs).congr_deriv (by simp))
      (fun s hs ↦ (hasDerivWithinAt_mulVec (hΦ_deriv s hs)
        (hasDerivWithinAt_const s _ x₀)).congr_deriv (by simp [mulVec_mulVec]))
      (by simp [hq0, hΦ0]) ht
  have hunit : IsUnit (1 - W T * K_T) :=
    (isUnit_iff_isUnit_det _).mpr (Ne.isUnit (det_one_sub_mul_ne_zero_of_mul_sub_one hdet))
  intro t ht Φ hΦ0 hΦ_deriv
  have hqt : x t = W t *ᵥ r t + Φ t *ᵥ x₀ := by
    have h1 := hq_eq Φ hΦ0 hΦ_deriv t ht; dsimp only [q] at h1
    exact eq_add_of_sub_eq (by rw [← h1]; abel)
  have hqT : (1 - W T * K_T) *ᵥ x T = Φ T *ᵥ x₀ := by
    have h1 := hq_eq Φ hΦ0 hΦ_deriv T ⟨hT, le_rfl⟩; dsimp only [q] at h1
    rwa [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← hsol.2.2.2]
  have hxT : x T = (1 - W T * K_T)⁻¹ *ᵥ (Φ T *ᵥ x₀) := by
    calc x T = ((1 - W T * K_T)⁻¹ * (1 - W T * K_T)) *ᵥ x T := by
          rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit), one_mulVec]
      _ = (1 - W T * K_T)⁻¹ *ᵥ ((1 - W T * K_T) *ᵥ x T) := by rw [← mulVec_mulVec]
      _ = (1 - W T * K_T)⁻¹ *ᵥ (Φ T *ᵥ x₀) := by rw [hqT]
  exact ⟨hqt, hxT⟩

/-- **Appendix A, Theorem 8 — Existence** (`\label{theorem:riccati_2}`, Abou-Kandil et al.,
Theorem 3.1.3): given a solution `W` on `[0, T]` to the forward Riccati equation with `W(0) = 0`
and `(K_T * W(T) - 1).det ≠ 0`, the coupled linear boundary value problem admits a `C¹` solution
`(x, r)` on `[0, T]` for every `x₀`. -/
theorem exists_linearBVP_of_forwardRiccati {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {M₁₁ M₁₂ M₂₁ M₂₂ W : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM₁₁ : ContinuousOn M₁₁ (Icc 0 T)) (hM₁₂ : ContinuousOn M₁₂ (Icc 0 T))
    (hM₂₁ : ContinuousOn M₂₁ (Icc 0 T)) (hM₂₂ : ContinuousOn M₂₂ (Icc 0 T))
    (hW : IsForwardRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W (Icc 0 T)) (hW0 : W 0 = 0)
    (K_T : Matrix (Fin n) (Fin n) ℝ) (hdet : (K_T * W T - 1).det ≠ 0) (x₀ : Fin n → ℝ) :
    ∃ x r : ℝ → Fin n → ℝ,
      ContDiffOn ℝ 1 x (Icc 0 T) ∧ ContDiffOn ℝ 1 r (Icc 0 T) ∧
      IsLinearBVPSolOn T M₁₁ M₁₂ M₂₁ M₂₂ K_T x₀ x r := by
  have hW_cont : ContinuousOn W (Icc 0 T) := fun t ht ↦ (hW t ht).continuousWithinAt
  obtain ⟨Φ, hΦ0, hΦ_c1, hΦ_deriv, -, -, -⟩ :=
    exists_fundamentalMatrix_Icc hT (hM₁₁.sub (hW_cont.mul hM₂₁))
  let q : ℝ → Fin n → ℝ := fun t ↦ Φ t *ᵥ x₀
  have hq_c1 : ContDiffOn ℝ 1 q (Icc 0 T) := contDiffOn_mulVec hΦ_c1 contDiffOn_const
  have hq_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt q ((M₁₁ t - W t * M₂₁ t) *ᵥ q t) (Icc 0 T) t :=
    fun t ht ↦ (hasDerivWithinAt_mulVec (hΦ_deriv t ht)
      (hasDerivWithinAt_const t _ x₀)).congr_deriv (by simp [q, mulVec_mulVec])
  let M_r : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ M₂₂ t + M₂₁ t * W t
  let f_r : ℝ → Fin n → ℝ := fun t ↦ M₂₁ t *ᵥ q t
  have hunit : IsUnit (1 - W T * K_T) :=
    (isUnit_iff_isUnit_det _).mpr (Ne.isUnit (det_one_sub_mul_ne_zero_of_mul_sub_one hdet))
  let x_T : Fin n → ℝ := (1 - W T * K_T)⁻¹ *ᵥ (Φ T *ᵥ x₀)
  obtain ⟨r, hrT, hr_c1, hr_deriv⟩ := exists_vec_linear_ode_Icc_terminal hT
    (M := M_r) (f := f_r) (hM₂₂.add (hM₂₁.mul hW_cont))
    (continuousOn_mulVec hM₂₁ hq_c1.continuousOn) (K_T *ᵥ x_T)
  let x : ℝ → Fin n → ℝ := fun t ↦ W t *ᵥ r t + q t
  have hW_c1 : ContDiffOn ℝ 1 W (Icc 0 T) := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · exact contDiffOn_const.congr fun t ht ↦ by obtain rfl : t = 0 := le_antisymm ht.2 ht.1; rfl
    · rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT_pos)]
      refine ⟨fun t ht ↦ (hW t ht).differentiableWithinAt, ?_⟩
      exact ((((hM₁₂.add (hM₁₁.mul hW_cont)).sub (hW_cont.mul hM₂₂)).sub
        ((hW_cont.mul hM₂₁).mul hW_cont))).congr
        fun t ht ↦ (hW t ht).derivWithin (uniqueDiffOn_Icc hT_pos t ht)
  have hxT_eq : x T = x_T := by
    have hmul : (1 - W T * K_T) *ᵥ x_T = Φ T *ᵥ x₀ := by
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit), one_mulVec]
    have hqT_eq : x_T = W T *ᵥ (K_T *ᵥ x_T) + Φ T *ᵥ x₀ :=
      eq_add_of_sub_eq (by rw [← hmul, sub_mulVec, one_mulVec, ← mulVec_mulVec]; abel)
    simp only [x, q, hrT]; exact hqT_eq.symm
  refine ⟨x, r, (contDiffOn_mulVec hW_c1 hr_c1).add hq_c1, hr_c1, fun t ht ↦ ?_, fun t ht ↦ ?_,
    by simp [x, q, hW0, hΦ0], by rw [hrT, hxT_eq]⟩
  · refine ((hasDerivWithinAt_mulVec (hW t ht) (hr_deriv t ht)).add (hq_deriv t ht)).congr_deriv ?_
    simp only [x, M_r, f_r, mulVec_add, add_mulVec, sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    abel
  · refine (hr_deriv t ht).congr_deriv ?_
    simp only [x, M_r, f_r, mulVec_add, add_mulVec, mulVec_mulVec]; abel

/-- **Appendix A, Theorem 8 — Uniqueness** (`\label{theorem:riccati_2}`): any two solutions
`(x₁, r₁)` and `(x₂, r₂)` of the coupled linear boundary value problem on `[0, T]` coincide on
`[0, T]`. -/
theorem eqOn_linearBVP_of_forwardRiccati {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {M₁₁ M₁₂ M₂₁ M₂₂ W : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM₁₁ : ContinuousOn M₁₁ (Icc 0 T))
    (hM₂₁ : ContinuousOn M₂₁ (Icc 0 T)) (hM₂₂ : ContinuousOn M₂₂ (Icc 0 T))
    (hW : IsForwardRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W (Icc 0 T)) (hW0 : W 0 = 0)
    {K_T : Matrix (Fin n) (Fin n) ℝ} (hdet : (K_T * W T - 1).det ≠ 0) {x₀ : Fin n → ℝ}
    {x₁ r₁ x₂ r₂ : ℝ → Fin n → ℝ} (hsol₁ : IsLinearBVPSolOn T M₁₁ M₁₂ M₂₁ M₂₂ K_T x₀ x₁ r₁)
    (hsol₂ : IsLinearBVPSolOn T M₁₁ M₁₂ M₂₁ M₂₂ K_T x₀ x₂ r₂) :
    EqOn x₁ x₂ (Icc 0 T) ∧ EqOn r₁ r₂ (Icc 0 T) := by
  have hW_cont : ContinuousOn W (Icc 0 T) := fun t ht ↦ (hW t ht).continuousWithinAt
  obtain ⟨Φ, hΦ0, -, hΦ_deriv, -, -, -⟩ :=
    exists_fundamentalMatrix_Icc hT (hM₁₁.sub (hW_cont.mul hM₂₁))
  have hdec₁ := bvp_decoupling_aux hT hM₁₁ hM₂₁ hW hW0 hdet hsol₁
  have hdec₂ := bvp_decoupling_aux hT hM₁₁ hM₂₁ hW hW0 hdet hsol₂
  let M_r : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ M₂₂ t + M₂₁ t * W t
  let f_r : ℝ → Fin n → ℝ := fun t ↦ M₂₁ t *ᵥ (Φ t *ᵥ x₀)
  have hr_ode {x r : ℝ → Fin n → ℝ} (hsol : IsLinearBVPSolOn T M₁₁ M₁₂ M₂₁ M₂₂ K_T x₀ x r)
      (hdec : ∀ t ∈ Icc 0 T, x t = W t *ᵥ r t + Φ t *ᵥ x₀) :
      ∀ t ∈ Icc 0 T, HasDerivWithinAt r (M_r t *ᵥ r t + f_r t) (Icc 0 T) t := fun t ht ↦
    (hsol.2.1 t ht).congr_deriv
      (by rw [hdec t ht]; simp only [M_r, f_r, mulVec_add, add_mulVec, mulVec_mulVec]; abel)
  have hr_eq : EqOn r₁ r₂ (Icc 0 T) :=
    eqOn_Icc_of_vec_linear_ode_terminal (hM₂₂.add (hM₂₁.mul hW_cont))
      (hr_ode hsol₁ fun t ht ↦ (hdec₁ t ht Φ hΦ0 hΦ_deriv).1)
      (hr_ode hsol₂ fun t ht ↦ (hdec₂ t ht Φ hΦ0 hΦ_deriv).1)
      (by rw [hsol₁.2.2.2, hsol₂.2.2.2, (hdec₁ T ⟨hT, le_rfl⟩ Φ hΦ0 hΦ_deriv).2,
        (hdec₂ T ⟨hT, le_rfl⟩ Φ hΦ0 hΦ_deriv).2])
  exact ⟨fun t ht ↦ by rw [(hdec₁ t ht Φ hΦ0 hΦ_deriv).1, (hdec₂ t ht Φ hΦ0 hΦ_deriv).1, hr_eq ht],
    hr_eq⟩

/-- Decoupling and terminal state formula for solutions of the coupled linear boundary value
problem on `[0, T]`: for any fundamental matrix `Φ` solving
`Φ'(t) = (M₁₁(t) - W(t) * M₂₁(t)) * Φ(t)` with `Φ(0) = 1`, every solution `(x, r)` satisfies
`x(t) = W(t) *ᵥ r(t) + Φ(t) *ᵥ x₀` for all `t ∈ [0, T]` and
`x(T) = (1 - W(T) * K_T)⁻¹ *ᵥ (Φ(T) *ᵥ x₀)`. -/
theorem linearBVP_decoupling_formula {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {M₁₁ M₁₂ M₂₁ M₂₂ W : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM₁₁ : ContinuousOn M₁₁ (Icc 0 T))
    (hM₂₁ : ContinuousOn M₂₁ (Icc 0 T)) (hW : IsForwardRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W (Icc 0 T))
    (hW0 : W 0 = 0) {K_T : Matrix (Fin n) (Fin n) ℝ} (hdet : (K_T * W T - 1).det ≠ 0)
    {x₀ : Fin n → ℝ} {x r : ℝ → Fin n → ℝ} (hsol : IsLinearBVPSolOn T M₁₁ M₁₂ M₂₁ M₂₂ K_T x₀ x r)
    {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΦ0 : Φ 0 = 1)
    (hΦ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Φ ((M₁₁ t - W t * M₂₁ t) * Φ t) (Icc 0 T) t) :
    (∀ t ∈ Icc 0 T, x t = W t *ᵥ r t + Φ t *ᵥ x₀) ∧
      x T = (1 - W T * K_T)⁻¹ *ᵥ (Φ T *ᵥ x₀) :=
  ⟨fun t ht ↦ (bvp_decoupling_aux hT hM₁₁ hM₂₁ hW hW0 hdet hsol t ht Φ hΦ0 hΦ).1,
   (bvp_decoupling_aux hT hM₁₁ hM₂₁ hW hW0 hdet hsol T ⟨hT, le_rfl⟩ Φ hΦ0 hΦ).2⟩

/-- Explicit `2 × 2` witness showing that `1 - Z * C` and `C * Z - 1` remain invertible even
when `C` is quadratic-form positive-semidefinite (`∀ x, 0 ≤ star x ⬝ᵥ (C *ᵥ x)`) without being
symmetric (such as `K_T = (1/2) R⁻¹ Bᵀ Q̄_T` in Theorem 4). -/
theorem asymmetric_posSemidef_unit_witness :
    ∃ Z C : Matrix (Fin 2) (Fin 2) ℝ,
      (-Z).PosSemidef ∧
      (∀ x : Fin 2 → ℝ, 0 ≤ star x ⬝ᵥ (C *ᵥ x)) ∧
      ¬ C.IsSymm ∧
      IsUnit (1 - Z * C) ∧ IsUnit (C * Z - 1) ∧
      (1 - Z * C).det ≠ 0 ∧ (C * Z - 1).det ≠ 0 := by
  let Z : Matrix (Fin 2) (Fin 2) ℝ := -1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i.val, j.val with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 0
    | _, _ => 2
  have hZ : (-Z).PosSemidef := by
    have : -Z = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [Z]
    rw [this]
    exact Matrix.PosSemidef.one
  have hC_quad : ∀ x : Fin 2 → ℝ, 0 ≤ star x ⬝ᵥ (C *ᵥ x) := fun x ↦ by
    have hq : star x ⬝ᵥ (C *ᵥ x) =
        (x 0 + (1 / 2 : ℝ) * x 1) ^ 2 + (x 0) ^ 2 + (7 / 4 : ℝ) * (x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, C, Matrix.of_apply]
      dsimp
      norm_num
      ring
    rw [hq]
    positivity
  have hC_nsymm : ¬ C.IsSymm := by
    intro hsymm
    have h01 := congr_fun (congr_fun hsymm.eq 0) 1
    dsimp [C, Matrix.of_apply] at h01
    norm_num at h01
  have hdet1 : (1 - Z * C).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    dsimp [Z, C, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdet2 : (C * Z - 1).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    dsimp [Z, C, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  exact ⟨Z, C, hZ, hC_quad, hC_nsymm,
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet1.isUnit,
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet2.isUnit,
    hdet1, hdet2⟩

end Papers.arxiv_2606_09302
