module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schütz, Fabia Bayer, Remco I.
   Leine, "Koopman-based stability analysis of differential-algebraic equations with
   applications to frictional multibody systems", arXiv:2607.17339v1,
   https://arxiv.org/abs/2607.17339v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2607_17339.KoopmanHillDAE
public import Papers.arxiv_2607_17339.OscillatorExample

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Section 5.2 Example (Part 2): Bilateral Index-2 Sticking Limit and Fundamental Strip

Formalization of the second half of Section 5.2 (`\label{sec:frictionoscillator}`) of Alexander
Schütz, Fabia Bayer, and Remco I. Leine, *Koopman-based stability analysis of
differential-algebraic equations with applications to frictional multibody systems*
(`arXiv:2607.17339`, `main.tex`, lines 888–1032).

## Source correspondence

* Bilateral index-2 sticking limit (`lines 889–891`): `eq_zero_of_oscillatorFrictionProx_lt`,
  `eq_zero_of_oscillatorFrictionProx_div_lt`, `oscillatorLockedLinearA`,
  `oscillatorLockedLinearJ`, `oscillatorLockedV`, `oscillatorLockedQ`, `oscillatorLockedPsi`,
  `oscillatorLockedV_det`, `oscillatorLockedV_isUnit`, `oscillatorLockedV_periodic`,
  `oscillatorLockedPsi_isUnit`, `oscillatorLocked_admissibleSubspace_finrank`,
  `oscillatorLocked_fundaCol_isLinearDAESol`, `oscillatorLocked_sol_span`,
  `one_mem_spectrum_oscillatorLocked_daeMonodromy`,
  `rootMultiplicity_zero_oscillatorLocked_daeMonodromy`, `oscillatorLocked_pencil_isUnit`,
  `oscillatorLocked_koopmanHillMonodromy_eq_daeMonodromy`.
* Fundamental strip (`line 1019`): `exists_unique_shift_fundamentalStrip`.
-/

public section

namespace Papers.arxiv_2607_17339

open Complex Filter Topology
open scoped Matrix

section Helpers

private lemma isUnit_inv_matrix {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsUnit M) : IsUnit M⁻¹ :=
  have hd := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hd, Matrix.mul_nonsing_inv M hd⟩, rfl⟩

private lemma unit_inv_eq_of_mul {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ}
    (hX : IsUnit X) (hXY : X * Y = 1) : (↑hX.unit⁻¹ : Matrix n n ℂ) = Y := by
  calc (↑hX.unit⁻¹ : Matrix n n ℂ)
    _ = ↑hX.unit⁻¹ * (X * Y) := by rw [hXY, mul_one]
    _ = (↑hX.unit⁻¹ * ↑hX.unit) * Y := by rw [hX.unit_spec, mul_assoc]
    _ = Y := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private lemma isUnit_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (t : ℝ) : IsUnit (NormedSpace.exp ((t : ℂ) • Q)) :=
  have hmul (a : ℂ) : NormedSpace.exp (a • Q) * NormedSpace.exp (-a • Q) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left _).smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  ⟨⟨_, _, hmul _, by simpa using hmul (-(t : ℂ))⟩, rfl⟩

private lemma hasDerivAt_exp_smul_entry_c {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • B) i j)
      ((B * NormedSpace.exp ((t : ℂ) • B)) i j) t := by
  open scoped Matrix.Norms.Operator in
  let coord : Matrix n n ℂ →L[ℝ] ℂ :=
    { toLinearMap := ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      cont := continuous_id.matrix_elem i j }
  have hc (s : ℝ) : (s : ℂ) • B = s • B := by
    rw [← algebraMap_smul ℂ s B, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_eq_complex_ofReal]
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • B))
      (B * NormedSpace.exp ((t : ℂ) • B)) t := by
    simp_rw [hc]; exact hasDerivAt_exp_smul_const' B t
  exact coord.hasFDerivAt.comp_hasDerivAt t hexp

private lemma hasDerivAt_exp_smul_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (ξ : n → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • Q) *ᵥ ξ)
      (Q *ᵥ (NormedSpace.exp ((t : ℂ) • Q) *ᵥ ξ)) t := by
  rw [Matrix.mulVec_mulVec, hasDerivAt_pi]; intro i
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (hasDerivAt_exp_smul_entry_c Q t i j).mul_const (ξ j)

private lemma hasDerivAt_exp_smul_col {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) (j : Fin m)
    (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((s : ℂ) • Q)).col j)
      (Q *ᵥ (NormedSpace.exp ((t : ℂ) • Q)).col j) t := by
  have hcol (s : ℝ) : NormedSpace.exp ((s : ℂ) • Q) *ᵥ Pi.single j 1 =
      (NormedSpace.exp ((s : ℂ) • Q)).col j := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simpa only [← hcol] using hasDerivAt_exp_smul_mulVec Q (Pi.single j 1) t

private lemma eq_exp_smul_mulVec_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) {v : ℝ → n → ℂ} (hv : ∀ t : ℝ, HasDerivAt v (Q *ᵥ v t) t) (t : ℝ) :
    v t = NormedSpace.exp ((t : ℂ) • Q) *ᵥ v 0 := by
  let E : ℝ → Matrix n n ℂ := fun s ↦ NormedSpace.exp (-(s : ℂ) • Q)
  have hE (s : ℝ) (i j : n) : HasDerivAt (fun r : ℝ ↦ E r i j) ((E s * (-Q)) i j) s := by
    have h1 := hasDerivAt_exp_smul_entry_c (-Q) s i j
    rw [(((Commute.refl (-Q)).smul_right (s : ℂ)).exp_right).eq] at h1
    simpa only [E, smul_neg, neg_smul] using h1
  have hg (s : ℝ) : HasDerivAt (fun r ↦ E r *ᵥ v r) 0 s := by
    rw [hasDerivAt_pi]; intro i
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hE s i j).fun_mul ((hasDerivAt_pi.mp (hv s)) j)).congr_deriv ?_
    simp only [Finset.sum_add_distrib]
    change ((E s * (-Q)) *ᵥ v s) i + (E s *ᵥ (Q *ᵥ v s)) i = 0
    rw [mul_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Pi.neg_apply, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  have hadd : NormedSpace.exp ((t : ℂ) • Q) * E t = 1 := by
    dsimp only [E]
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left _).smul_right _),
      neg_smul, add_neg_cancel, NormedSpace.exp_zero]
  rw [← Matrix.one_mulVec (v t), ← hadd, ← Matrix.mulVec_mulVec, hconst]; simp [E]

end Helpers

/-! ## 1. Bilateral Index-2 Sticking Limit (`μ → ∞`, `main.tex:889–891`) -/

section BilateralIndexTwoLimit

/-- In the proximal friction equation `g(v₂, λ_T) = 0`, any tangential force strictly inside the
friction cone (`|λ_T| < μ m₂ g`) enforces the bilateral velocity constraint `v₂ = 0`. -/
theorem eq_zero_of_oscillatorFrictionProx_lt (p : FrictionalOscillator) {v2 lamT : ℝ}
    (hprox : oscillatorFrictionProx p v2 lamT = 0) (hlt : |lamT| < p.μ * (p.m2 * p.g)) :
    v2 = 0 := by
  rw [oscillatorFrictionProx_def, coulombProximalResidual_def] at hprox
  have habs := abs_lt.mp hlt
  rcases lt_trichotomy v2 0 with hv | rfl | hv
  · rw [min_eq_left (by linarith), add_zero] at hprox
    rcases le_or_gt (1 * (lamT - p.μ * (p.m2 * p.g)) - v2) 0 with h | h <;>
      [rw [max_eq_left h, add_zero] at hprox; rw [max_eq_right h.le] at hprox] <;> linarith
  · rfl
  · rw [max_eq_left (by linarith), add_zero] at hprox
    rcases le_or_gt 0 (1 * (lamT + p.μ * (p.m2 * p.g)) - v2) with h | h <;>
      [rw [min_eq_left h, add_zero] at hprox; rw [min_eq_right h.le] at hprox] <;> linarith

/-- Corollary for the `μ → ∞` limit: whenever `0 < m₂ g` and `μ > |λ_T| / (m₂ g)`, the proximal
equation forces `v₂ = 0`. -/
theorem eq_zero_of_oscillatorFrictionProx_div_lt (p : FrictionalOscillator) (hN : 0 < p.m2 * p.g)
    {v2 lamT : ℝ} (hprox : oscillatorFrictionProx p v2 lamT = 0)
    (hμ : |lamT| / (p.m2 * p.g) < p.μ) : v2 = 0 :=
  eq_zero_of_oscillatorFrictionProx_lt p hprox ((div_lt_iff₀ hN).mp hμ)

/-- Complexified `5 × 5` pseudo-mass matrix `diag(1, 1, 1, 1, 0)` for the locked index-2 DAE. -/
def oscillatorLockedLinearA : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal ![1, 1, 1, 1, 0]
theorem oscillatorLockedLinearA_def :
    oscillatorLockedLinearA = Matrix.diagonal ![1, 1, 1, 1, 0] := by rfl
@[simp] theorem oscillatorLockedLinearA_apply (i j : Fin 5) :
    oscillatorLockedLinearA i j = if i = j then (![(1 : ℂ), 1, 1, 1, 0]) i else 0 := by
  rw [oscillatorLockedLinearA_def, Matrix.diagonal_apply]

/-- Constant `5 × 5` Jacobian matrix `J_lock` of the bilateral velocity-locked (`δv₂ = 0`)
index-2 two-body oscillator DAE. -/
noncomputable def oscillatorLockedLinearJ (p : FrictionalOscillator) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of ![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![-(((p.k1 + p.k2) / p.m1 : ℝ) : ℂ), ((p.k2 / p.m1 : ℝ) : ℂ),
      -(((p.d1 + p.d2) / p.m1 : ℝ) : ℂ), ((p.d2 / p.m1 : ℝ) : ℂ), 0],
    ![((p.k2 / p.m2 : ℝ) : ℂ), -((p.k2 / p.m2 : ℝ) : ℂ),
      ((p.d2 / p.m2 : ℝ) : ℂ), -((p.d2 / p.m2 : ℝ) : ℂ), ((1 / p.m2 : ℝ) : ℂ)],
    ![0, 0, 0, 1, 0]]
theorem oscillatorLockedLinearJ_def (p : FrictionalOscillator) :
    oscillatorLockedLinearJ p = Matrix.of ![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
      ![-(((p.k1 + p.k2) / p.m1 : ℝ) : ℂ), ((p.k2 / p.m1 : ℝ) : ℂ),
        -(((p.d1 + p.d2) / p.m1 : ℝ) : ℂ), ((p.d2 / p.m1 : ℝ) : ℂ), 0],
      ![((p.k2 / p.m2 : ℝ) : ℂ), -((p.k2 / p.m2 : ℝ) : ℂ),
        ((p.d2 / p.m2 : ℝ) : ℂ), -((p.d2 / p.m2 : ℝ) : ℂ), ((1 / p.m2 : ℝ) : ℂ)],
      ![0, 0, 0, 1, 0]] := by rfl
@[simp] theorem oscillatorLockedLinearJ_apply (p : FrictionalOscillator) (i j : Fin 5) :
    oscillatorLockedLinearJ p i j = (![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
      ![-(((p.k1 + p.k2) / p.m1 : ℝ) : ℂ), ((p.k2 / p.m1 : ℝ) : ℂ),
        -(((p.d1 + p.d2) / p.m1 : ℝ) : ℂ), ((p.d2 / p.m1 : ℝ) : ℂ), 0],
      ![((p.k2 / p.m2 : ℝ) : ℂ), -((p.k2 / p.m2 : ℝ) : ℂ),
        ((p.d2 / p.m2 : ℝ) : ℂ), -((p.d2 / p.m2 : ℝ) : ℂ), ((1 / p.m2 : ℝ) : ℂ)],
      ![0, 0, 0, 1, 0]]) i j := by rfl

/-- Constant invertible `5 × 5` coordinate basis `V` of the bilateral index-2 oscillator whose
first `3` columns parametrize `(δq₁, δq₂, δv₁)` with `δv₂ = 0` and
`δλ_T = -k₂ δq₁ + k₂ δq₂ - d₂ δv₁`. -/
def oscillatorLockedV (p : FrictionalOscillator) (_t : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![-(p.k2 : ℂ), (p.k2 : ℂ), -(p.d2 : ℂ), 0, 1]]
theorem oscillatorLockedV_def (p : FrictionalOscillator) (t : ℝ) :
    oscillatorLockedV p t = Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![-(p.k2 : ℂ), (p.k2 : ℂ), -(p.d2 : ℂ), 0, 1]] := by rfl
@[simp] theorem oscillatorLockedV_apply (p : FrictionalOscillator) (t : ℝ) (i j : Fin 5) :
    oscillatorLockedV p t i j = (![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0], ![-(p.k2 : ℂ), (p.k2 : ℂ), -(p.d2 : ℂ), 0, 1]]) i j := by rfl

/-- Reduced `3 × 3` ODE generator `Q` on `(δq₁, δq₂, δv₁)` in the bilateral sticking limit. -/
noncomputable def oscillatorLockedQ (p : FrictionalOscillator) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 1], ![0, 0, 0],
    ![-(((p.k1 + p.k2) / p.m1 : ℝ) : ℂ), ((p.k2 / p.m1 : ℝ) : ℂ),
      -(((p.d1 + p.d2) / p.m1 : ℝ) : ℂ)]]
theorem oscillatorLockedQ_def (p : FrictionalOscillator) :
    oscillatorLockedQ p = Matrix.of ![![0, 0, 1], ![0, 0, 0],
      ![-(((p.k1 + p.k2) / p.m1 : ℝ) : ℂ), ((p.k2 / p.m1 : ℝ) : ℂ),
        -(((p.d1 + p.d2) / p.m1 : ℝ) : ℂ)]] := by rfl
@[simp] theorem oscillatorLockedQ_apply (p : FrictionalOscillator) (i j : Fin 3) :
    oscillatorLockedQ p i j = (![![0, 0, 1], ![0, 0, 0],
      ![-(((p.k1 + p.k2) / p.m1 : ℝ) : ℂ), ((p.k2 / p.m1 : ℝ) : ℂ),
        -(((p.d1 + p.d2) / p.m1 : ℝ) : ℂ)]]) i j := by rfl

/-- Reduced `3 × 3` fundamental solution matrix `Ψ(t) = exp(t Q)` of the locked oscillator. -/
noncomputable def oscillatorLockedPsi (p : FrictionalOscillator) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  NormedSpace.exp ((t : ℂ) • oscillatorLockedQ p)
theorem oscillatorLockedPsi_def (p : FrictionalOscillator) (t : ℝ) :
    oscillatorLockedPsi p t = NormedSpace.exp ((t : ℂ) • oscillatorLockedQ p) := by rfl

/-- `oscillatorLockedV p t` is lower unitriangular with determinant `1`. -/
theorem oscillatorLockedV_det (p : FrictionalOscillator) (t : ℝ) :
    (oscillatorLockedV p t).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij ↦ by
    rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
      simp [oscillatorLockedV_apply]]
  simp [oscillatorLockedV_apply, Fin.prod_univ_five]

/-- `oscillatorLockedV p t` is invertible for every `p` and `t`. -/
theorem oscillatorLockedV_isUnit (p : FrictionalOscillator) (t : ℝ) :
    IsUnit (oscillatorLockedV p t) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [oscillatorLockedV_det]; exact isUnit_one)

/-- `oscillatorLockedV p` is constant in `t` and therefore `T`-periodic for every `T`. -/
theorem oscillatorLockedV_periodic (p : FrictionalOscillator) (T : ℝ) :
    Function.Periodic (oscillatorLockedV p) T := fun _ ↦ rfl

/-- `oscillatorLockedPsi p t` is invertible for every `t`. -/
theorem oscillatorLockedPsi_isUnit (p : FrictionalOscillator) (t : ℝ) :
    IsUnit (oscillatorLockedPsi p t) := by
  rw [oscillatorLockedPsi_def]; exact isUnit_exp_smul (oscillatorLockedQ p) t

/-- The admissible subspace of the bilateral index-2 locked oscillator has constant
dimension `3`. -/
theorem oscillatorLocked_admissibleSubspace_finrank (p : FrictionalOscillator) (t : ℝ) :
    Module.finrank ℂ (admissibleSubspace (oscillatorLockedV p)
      (finSumFinEquiv : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5) t) = 3 :=
  finrank_admissibleSubspace (oscillatorLockedV_isUnit p) _ t

private lemma oscillatorLockedA_mulVec (v : Fin 5 → ℂ) :
    oscillatorLockedLinearA *ᵥ v = ![v 0, v 1, v 2, v 3, 0] := by
  ext i; fin_cases i <;> simp [oscillatorLockedLinearA_apply, Matrix.mulVec, dotProduct]

private lemma oscillatorLockedJ_mulVec (p : FrictionalOscillator) (v : Fin 5 → ℂ) :
    oscillatorLockedLinearJ p *ᵥ v = ![v 2, v 3,
      -(((p.k1 + p.k2) / p.m1 : ℝ) : ℂ) * v 0 + ((p.k2 / p.m1 : ℝ) : ℂ) * v 1 -
        (((p.d1 + p.d2) / p.m1 : ℝ) : ℂ) * v 2 + ((p.d2 / p.m1 : ℝ) : ℂ) * v 3,
      ((p.k2 / p.m2 : ℝ) : ℂ) * v 0 - ((p.k2 / p.m2 : ℝ) : ℂ) * v 1 +
        ((p.d2 / p.m2 : ℝ) : ℂ) * v 2 - ((p.d2 / p.m2 : ℝ) : ℂ) * v 3 +
        ((1 / p.m2 : ℝ) : ℂ) * v 4,
      v 3] := by
  ext i; fin_cases i <;> simp [oscillatorLockedLinearJ_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_five, sub_eq_add_neg]

/-- Each of the `3` fundamental solution columns `daeFundaCol (oscillatorLockedV p)
(oscillatorLockedPsi p) finSumFinEquiv j` solves the bilateral index-2 linearized DAE. -/
theorem oscillatorLocked_fundaCol_isLinearDAESol (p : FrictionalOscillator) (hm2 : p.m2 ≠ 0)
    (j : Fin 3) :
    IsLinearDAESol oscillatorLockedLinearA (fun _ ↦ oscillatorLockedLinearJ p)
      (daeFundaCol (oscillatorLockedV p) (oscillatorLockedPsi p)
        (finSumFinEquiv : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5) j) := by
  let e : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5 := finSumFinEquiv
  let V := oscillatorLockedV p; let Ψ := oscillatorLockedPsi p; let Q := oscillatorLockedQ p
  have hd_col (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (Ψ s).col j) (Q *ᵥ (Ψ t).col j) t := by
    simp only [Ψ, oscillatorLockedPsi_def]; exact hasDerivAt_exp_smul_col Q j t
  have hcol_eval (s : ℝ) : daeFundaCol V Ψ e j s = ![Ψ s 0 j, Ψ s 1 j, Ψ s 2 j, 0,
      -(p.k2 : ℂ) * Ψ s 0 j + (p.k2 : ℂ) * Ψ s 1 j - (p.d2 : ℂ) * Ψ s 2 j] := by
    have he0 : e (Sum.inl 0) = 0 := rfl; have he1 : e (Sum.inl 1) = 1 := rfl
    have he2 : e (Sum.inl 2) = 2 := rfl
    ext i; fin_cases i <;> simp [daeFundaCol_apply, daeBasisCols_apply, Matrix.mul_apply,
      Fin.sum_univ_three, he0, he1, he2, V, oscillatorLockedV_apply, mul_comm, sub_eq_add_neg]
  rw [isLinearDAESol_iff]; intro t; have hd_pi := hasDerivAt_pi.mp (hd_col t)
  rw [funext hcol_eval]
  refine ⟨![(Q *ᵥ (Ψ t).col j) 0, (Q *ᵥ (Ψ t).col j) 1, (Q *ᵥ (Ψ t).col j) 2, 0,
      -(p.k2 : ℂ) * (Q *ᵥ (Ψ t).col j) 0 + (p.k2 : ℂ) * (Q *ᵥ (Ψ t).col j) 1 -
        (p.d2 : ℂ) * (Q *ᵥ (Ψ t).col j) 2], hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
  · fin_cases i <;> dsimp <;>
      first
      | exact hd_pi _
      | exact hasDerivAt_const t (0 : ℂ)
      | exact (((hd_pi 0).const_mul (-(p.k2 : ℂ))).fun_add
          ((hd_pi 1).const_mul (p.k2 : ℂ))).fun_sub ((hd_pi 2).const_mul (p.d2 : ℂ))
  · have hm2_c : (p.m2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm2
    rw [oscillatorLockedA_mulVec, oscillatorLockedJ_mulVec]
    ext i; fin_cases i <;>
      simp only [Q, oscillatorLockedQ_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.col_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Fin.reduceFinMk, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
        zero_mul, one_mul, zero_add, add_zero, mul_zero, sub_zero] <;>
      (field_simp [hm2_c]; ring)

/-- Spanning property: every solution `w` of the bilateral index-2 locked DAE is a constant linear
combination of the `3` fundamental solution columns. -/
theorem oscillatorLocked_sol_span (p : FrictionalOscillator) (hm2 : p.m2 ≠ 0) (w : ℝ → Fin 5 → ℂ)
    (hw : IsLinearDAESol oscillatorLockedLinearA (fun _ ↦ oscillatorLockedLinearJ p) w) :
    ∃ c : Fin 3 → ℂ, ∀ t : ℝ, w t = ∑ j : Fin 3,
      c j • daeFundaCol (oscillatorLockedV p) (oscillatorLockedPsi p)
        (finSumFinEquiv : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5) j t := by
  let Q := oscillatorLockedQ p; rw [isLinearDAESol_iff] at hw
  have hm2_c : (p.m2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm2
  have hw3 (s : ℝ) : w s 3 = 0 := by
    obtain ⟨_, _, heq⟩ := hw s; rw [oscillatorLockedA_mulVec, oscillatorLockedJ_mulVec] at heq
    simpa using (congrFun heq 4).symm
  have hw_eq (t : ℝ) : w t 4 = -(p.k2 : ℂ) * w t 0 + (p.k2 : ℂ) * w t 1 - (p.d2 : ℂ) * w t 2 ∧
      HasDerivAt (fun s ↦ ![w s 0, w s 1, w s 2]) (Q *ᵥ ![w t 0, w t 1, w t 2]) t := by
    obtain ⟨dw, hdw, heq⟩ := hw t; have hd_pi := hasDerivAt_pi.mp hdw
    rw [oscillatorLockedA_mulVec, oscillatorLockedJ_mulVec] at heq
    have hdw3 : dw 3 = 0 := (by simpa only [funext hw3] using hd_pi 3 :
      HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) (dw 3) t).unique (hasDerivAt_const t 0)
    have h3 := congrFun heq 3
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hdw3, hw3 t, mul_zero,
      sub_zero, add_zero, Complex.ofReal_div, Complex.ofReal_one] at h3
    have h2 : dw 2 = -((p.k1 : ℂ) + (p.k2 : ℂ)) / (p.m1 : ℂ) * w t 0 +
        (p.k2 : ℂ) / (p.m1 : ℂ) * w t 1 - ((p.d1 : ℂ) + (p.d2 : ℂ)) / (p.m1 : ℂ) * w t 2 := by
      have h := congrFun heq 2
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hw3 t, mul_zero, add_zero,
        Complex.ofReal_div, Complex.ofReal_add] at h
      linear_combination h
    refine ⟨by field_simp [hm2_c] at h3; linear_combination -h3,
      hasDerivAt_pi.mpr fun i ↦ ?_⟩; fin_cases i
    · simpa [Q, oscillatorLockedQ_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        (by simpa using congrFun heq 0 : dw 0 = w t 2)] using hd_pi 0
    · simpa [Q, oscillatorLockedQ_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        (by simpa [hw3 t] using congrFun heq 1 : dw 1 = 0)] using hd_pi 1
    · exact (hd_pi 2).congr_deriv (by
        simp [Q, oscillatorLockedQ_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h2,
          sub_eq_add_neg]; ring)
  have hode := eq_exp_smul_mulVec_of_hasDerivAt Q (fun s ↦ (hw_eq s).2)
  refine ⟨![w 0 0, w 0 1, w 0 2], fun t ↦ ?_⟩
  have ht : ![w t 0, w t 1, w t 2] = oscillatorLockedPsi p t *ᵥ ![w 0 0, w 0 1, w 0 2] := by
    rw [oscillatorLockedPsi_def]; exact hode t
  have h0 := congrFun ht 0; have h1 := congrFun ht 1; have h2 := congrFun ht 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue] at h0 h1 h2
  have he0 : (finSumFinEquiv : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5) (Sum.inl 0) = 0 := rfl
  have he1 : (finSumFinEquiv : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5) (Sum.inl 1) = 1 := rfl
  have he2 : (finSumFinEquiv : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5) (Sum.inl 2) = 2 := rfl
  ext i; fin_cases i <;> simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    daeFundaCol_apply, daeBasisCols_apply, Matrix.mul_apply, he0, he1, he2,
    oscillatorLockedV_apply, Fin.sum_univ_three, hw3 t, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceFinMk, zero_mul, mul_zero,
    one_mul, zero_add, add_zero]
  · rw [h0]; ring
  · rw [h1]; ring
  · rw [h2]; ring
  · rw [(hw_eq t).1, h0, h1, h2]; ring

/-- The bilateral velocity constraint induces a unit Floquet multiplier `λ₃ = 1 ∈ spectrum ℂ
(daeMonodromy ...)` with explicit eigenvector `(k₂ / (k₁ + k₂), 1, 0, 0, k₁ k₂ / (k₁ + k₂))`. -/
theorem one_mem_spectrum_oscillatorLocked_daeMonodromy (p : FrictionalOscillator)
    (hk : p.k1 + p.k2 ≠ 0) (T : ℝ) :
    let e : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5 := finSumFinEquiv
    let M := daeMonodromy (oscillatorLockedV p) (oscillatorLockedPsi p) e T
    let v : Fin 5 → ℂ := ![((p.k2 / (p.k1 + p.k2) : ℝ) : ℂ), 1, 0, 0,
      ((p.k1 * p.k2 / (p.k1 + p.k2) : ℝ) : ℂ)]
    M *ᵥ v = v ∧ (1 : ℂ) ∈ spectrum ℂ M := by
  intro e M v; have hk_c : (p.k1 : ℂ) + (p.k2 : ℂ) ≠ 0 := by exact_mod_cast hk
  let ξ : Fin 3 → ℂ := ![((p.k2 / (p.k1 + p.k2) : ℝ) : ℂ), 1, 0]
  have hQξ : oscillatorLockedQ p *ᵥ ξ = 0 := by
    ext i; fin_cases i <;>
      simp [oscillatorLockedQ_apply, ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    by_cases hm1 : (p.m1 : ℂ) = 0; · simp [hm1]
    · field_simp [hm1, hk_c]; ring
  have hPsiξ : oscillatorLockedPsi p T *ᵥ ξ = ξ := by
    rw [oscillatorLockedPsi_def]; simpa using exp_smul_mulVec_of_mulVec_eq_smul
      (Q := oscillatorLockedQ p) (α := 0) (by simpa using hQξ) (T : ℂ)
  have hPsi0 : oscillatorLockedPsi p 0 = 1 := by rw [oscillatorLockedPsi_def]; simp
  have hv_basis : daeBasisCols (oscillatorLockedV p) e 0 *ᵥ ξ = v := by
    have he0 : e (Sum.inl 0) = 0 := rfl; have he1 : e (Sum.inl 1) = 1 := rfl
    have he2 : e (Sum.inl 2) = 2 := rfl
    ext i; fin_cases i <;> simp [daeBasisCols_apply, oscillatorLockedV_apply, ξ, v,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, he0, he1, he2]; field_simp [hk_c]; ring
  have hMv : M *ᵥ v = v := by
    have hV0 : daeBasisCols (oscillatorLockedV p) e T =
        daeBasisCols (oscillatorLockedV p) e 0 := by ext i j; simp only [daeBasisCols_apply]; rfl
    simpa only [M, daeMonodromy_def, hPsi0, Matrix.one_mulVec, hv_basis, hPsiξ, hV0] using
      daeFundamentalMatrix_mulVec (oscillatorLockedV_isUnit p)
        (oscillatorLockedPsi_isUnit p) e ξ T 0
  refine ⟨hMv, ?_⟩; rw [spectrum.mem_iff]; intro hunit
  have hdet : (1 - M).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (by simpa only [map_one] using hunit)).ne_zero
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨v, fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congrFun h0 1),
      by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hMv, sub_self]⟩)

/-- Exact multiplicity `2` of the projection multiplier `0` in the bilateral index-2 limit. -/
theorem rootMultiplicity_zero_oscillatorLocked_daeMonodromy (p : FrictionalOscillator) (T : ℝ) :
    Polynomial.rootMultiplicity 0 (daeMonodromy (oscillatorLockedV p) (oscillatorLockedPsi p)
      (finSumFinEquiv : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5) T).charpoly = 2 := by
  simpa using rootMultiplicity_zero_daeMonodromy (oscillatorLockedV_isUnit p 0)
    (oscillatorLockedPsi_isUnit p) (finSumFinEquiv : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5)
    (oscillatorLockedV_periodic p T)

private lemma hurwitz_quadratic_ne_zero {c₁ c₀ : ℝ} (hc₁ : 0 < c₁) (hc₀ : 0 < c₀)
    {z : ℂ} (hz : 0 < z.re) : z ^ 2 + (c₁ : ℂ) * z + (c₀ : ℂ) ≠ 0 := by
  intro hzero; have him := congrArg Complex.im hzero
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at him
  have hzim : z.im = 0 :=
    (mul_eq_zero.mp (by linear_combination him : (2 * z.re + c₁) * z.im = 0)).resolve_left
      (by linarith)
  have hre := congrArg Complex.re hzero
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    hzim, mul_zero, sub_zero, Complex.zero_re] at hre
  nlinarith

private lemma oscillatorLocked_pencil_isUnit_of_re_pos (p : FrictionalOscillator)
    (hm1 : 0 < p.m1) (hm2 : 0 < p.m2) (hk : 0 < p.k1 + p.k2) (hd : 0 < p.d1 + p.d2)
    {z : ℂ} (hz : 0 < z.re) :
    IsUnit (z • oscillatorLockedLinearA - oscillatorLockedLinearJ p) := by
  let M := z • oscillatorLockedLinearA - oscillatorLockedLinearJ p
  have hker : ∀ w : Fin 5 → ℂ, M *ᵥ w = 0 → w = 0 := fun w hw ↦ by
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, oscillatorLockedA_mulVec,
      oscillatorLockedJ_mulVec] at hw
    have h4 : w 3 = 0 := by simpa using congrFun hw 4
    have h1 : w 1 = 0 := (mul_eq_zero.mp (by simpa [h4] using congrFun hw 1 :
      z * w 1 = 0)).resolve_left fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    have h02 : w 2 = z * w 0 := by
      have h := congrFun hw 0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Pi.zero_apply] at h
      linear_combination -h
    have h0 : w 0 = 0 := by
      have h := congrFun hw 2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.zero_apply, h1, h4, h02, mul_zero, add_zero] at h
      have hpoly : (z ^ 2 + (((p.d1 + p.d2) / p.m1 : ℝ) : ℂ) * z +
          (((p.k1 + p.k2) / p.m1 : ℝ) : ℂ)) * w 0 = 0 := by push_cast at h ⊢; linear_combination h
      exact (mul_eq_zero.mp hpoly).resolve_left
        (hurwitz_quadratic_ne_zero (div_pos hd hm1) (div_pos hk hm1) hz)
    have h2 : w 2 = 0 := by rw [h02, h0, mul_zero]
    have h4' : w 4 = 0 := by
      have h := congrFun hw 3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Pi.zero_apply, h0, h1, h2, h4, mul_zero, add_zero, sub_zero, zero_add,
        zero_sub, neg_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero, one_div, inv_eq_zero] at h
      exact h.resolve_left hm2.ne'
    ext i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h4 | exact h4'
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr fun hd0 ↦
    let ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0; hw_ne (hker w hw0))

/-- Pencil regularity of the lifted bilateral index-2 oscillator DAE for every harmonic index
`m : ℤ`, frequency `ω : ℝ`, and shift `a > 0`. -/
theorem oscillatorLocked_pencil_isUnit (p : FrictionalOscillator)
    (hm1 : 0 < p.m1) (hm2 : 0 < p.m2) (hk : 0 < p.k1 + p.k2) (hd : 0 < p.d1 + p.d2)
    {a : ℝ} (ha : 0 < a) (m : ℤ) (ω : ℝ) :
    IsUnit (((a : ℂ) + Complex.I * (m : ℂ) * (ω : ℂ)) • oscillatorLockedLinearA -
      oscillatorLockedLinearJ p) :=
  oscillatorLocked_pencil_isUnit_of_re_pos p hm1 hm2 hk hd (by simpa using ha)

/-- Exact Koopman–Hill monodromy recovery in the bilateral index-2 limit: for any `a > 0` and
every harmonic order `N : ℕ`, `koopmanHillMonodromy` reproduces `daeMonodromy` identically
(including `λ₃ = 1` and `rootMultiplicity 0 = 2`). -/
theorem oscillatorLocked_koopmanHillMonodromy_eq_daeMonodromy (p : FrictionalOscillator)
    (hm1 : 0 < p.m1) (hm2 : 0 < p.m2) (hk : 0 < p.k1 + p.k2) (hd : 0 < p.d1 + p.d2)
    {T a : ℝ} (hT : 0 < T) (ha : 0 < a) (N : ℕ) :
    let e : Fin 3 ⊕ Fin (5 - 3) ≃ Fin 5 := finSumFinEquiv
    koopmanHillMonodromy hT oscillatorLockedLinearA (fun _ ↦ oscillatorLockedLinearJ p) N a =
      daeMonodromy (oscillatorLockedV p) (oscillatorLockedPsi p) e T ∧
    (1 : ℂ) ∈ spectrum ℂ
      (koopmanHillMonodromy hT oscillatorLockedLinearA (fun _ ↦ oscillatorLockedLinearJ p) N a) ∧
    Polynomial.rootMultiplicity 0 (koopmanHillMonodromy hT oscillatorLockedLinearA
      (fun _ ↦ oscillatorLockedLinearJ p) N a).charpoly = 2 := by
  intro e
  have hreg : IsUnit ((a : ℂ) • liftedMassMatrix N oscillatorLockedLinearA -
      truncatedHillMatrix hT oscillatorLockedLinearA (fun _ ↦ oscillatorLockedLinearJ p) N) := by
    rw [isUnit_lifted_pencil_const_iff]
    exact fun k ↦ oscillatorLocked_pencil_isUnit p hm1 hm2 hk hd ha (harmFreq N k) (angularFreq T)
  have hkh := koopmanHillMonodromy_eq_campbellExp_of_const hT oscillatorLockedLinearA
    (oscillatorLockedLinearJ p) N (a : ℂ) hreg
  let A := oscillatorLockedLinearA; let J := oscillatorLockedLinearJ p
  let Q := oscillatorLockedQ p; let V := oscillatorLockedV p 0
  have hV_unit := oscillatorLockedV_isUnit p 0
  have hV_det := (Matrix.isUnit_iff_isUnit_det V).mp hV_unit
  have hVVinv := Matrix.mul_nonsing_inv V hV_det; have hVinvV := Matrix.nonsing_inv_mul V hV_det
  let B₀ : Matrix (Fin 3) (Fin 3) ℂ := (a : ℂ) • 1 - Q
  let C : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of ![![0, 0], ![-1, 0], ![-((p.d2 / p.m1 : ℝ) : ℂ), 0]]
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(a : ℂ) + ((p.d2 / p.m2 : ℝ) : ℂ), -((1 / p.m2 : ℝ) : ℂ)], ![-1, 0]]
  let N₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![-(p.m2 : ℂ), 0]]
  let eAlg := Matrix.reindexAlgEquiv ℂ ℂ e
  have hconj (X Y : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ) :
      (V * X.reindex e e * V⁻¹) * (V * Y.reindex e e * V⁻¹) =
        V * (X * Y).reindex e e * V⁻¹ := by
    have hre : X.reindex e e * Y.reindex e e = (X * Y).reindex e e := by
      change eAlg X * eAlg Y = eAlg (X * Y); rw [← map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V⁻¹, hVinvV, Matrix.one_mul, ← Matrix.mul_assoc (X.reindex e e), hre]
  have hm2_c : (p.m2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm2.ne'
  have he_symm : ∀ i : Fin 5, e.symm i = (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0,
      Sum.inr 1] : Fin 5 → Fin 3 ⊕ Fin (5 - 3)) i := fun i ↦ by
    rw [Equiv.symm_apply_eq]; fin_cases i <;> rfl
  have hAV_blk : ((a : ℂ) • A - J) * V = (Matrix.fromBlocks B₀ C 0 M₂).reindex e e := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he_symm]
    dsimp only [A, J, V, B₀, C, M₂, Q]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]; all_goals ring
  have haJ_det : IsUnit ((a : ℂ) • A - J).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (by simpa using oscillatorLocked_pencil_isUnit p hm1 hm2 hk hd ha 0 0)
  have hB₀_unit : IsUnit B₀ := (Matrix.isUnit_iff_isUnit_det B₀).mpr (isUnit_iff_ne_zero.mpr <| by
    have hd := congrArg Matrix.det hAV_blk
    rw [Matrix.det_mul, oscillatorLockedV_det p 0, mul_one, Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₂₁] at hd; exact left_ne_zero_of_mul (hd ▸ haJ_det.ne_zero))
  let R : Matrix (Fin 3) (Fin 3) ℂ := B₀⁻¹; have hR_unit : IsUnit R := isUnit_inv_matrix hB₀_unit
  have hB₀_det := (Matrix.isUnit_iff_isUnit_det B₀).mp hB₀_unit
  have hR_inv : B₀ * R = 1 := Matrix.mul_nonsing_inv B₀ hB₀_det
  have hR_inv' : R * B₀ = 1 := Matrix.nonsing_inv_mul B₀ hB₀_det
  have hN₂_nil : IsNilpotent N₂ := ⟨2, by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [N₂, Matrix.mul_apply]⟩
  let Abar := ((a : ℂ) • A - J)⁻¹ * A; let Hbar := ((a : ℂ) • A - J)⁻¹ * J
  have hAV_rel : ((a : ℂ) • A - J) * V * (Matrix.fromBlocks R 0 0 N₂).reindex e e = A := by
    have hCN : C * N₂ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, N₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hMN : M₂ * N₂ = Matrix.of ![![1, 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, N₂, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hm2_c]
    have hA_blk : A = (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0
        (Matrix.of ![![1, 0], ![0, 0]])).reindex e e := by
      ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he_symm]
      fin_cases i <;> fin_cases j <;> simp [A, oscillatorLockedLinearA_apply]
    rw [hAV_blk]
    change eAlg (Matrix.fromBlocks B₀ C 0 M₂) * eAlg (Matrix.fromBlocks R 0 0 N₂) = A
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hR_inv, hCN, hMN]
    exact hA_blk.symm
  have hAV : A * V = A := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [A, V, oscillatorLockedLinearA_apply, oscillatorLockedV_apply, Matrix.mul_apply]
  have hAbar_eq : Abar = V * (Matrix.fromBlocks R 0 0 N₂).reindex e e * V⁻¹ := by
    have hmul : Abar * V = V * (Matrix.fromBlocks R 0 0 N₂).reindex e e := by
      dsimp only [Abar]; rw [Matrix.mul_assoc, hAV]; conv_lhs => rhs; rw [← hAV_rel]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ haJ_det,
        Matrix.one_mul]
    rw [← Matrix.mul_one Abar, ← hVVinv, ← Matrix.mul_assoc, hmul]
  have hD_eq : drazinInverse Abar = V * (Matrix.fromBlocks B₀ 0 0 0).reindex e e * V⁻¹ := by
    rw [hAbar_eq,
      Matrix.drazinInverse_conj_reindex_fromBlocks_zero_offDiag e hV_det hR_unit hN₂_nil,
      unit_inv_eq_of_mul hR_unit hR_inv']
  have hDA_eq : drazinInverse Abar * Abar =
      V * (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0 0).reindex e e * V⁻¹ := by
    rw [hD_eq, hAbar_eq, hconj, Matrix.fromBlocks_multiply]; simp [hR_inv]
  have hDH_eq :
      drazinInverse Abar * Hbar = V * (Matrix.fromBlocks Q 0 0 0).reindex e e * V⁻¹ := by
    have hHbar_eq : Hbar = (a : ℂ) • Abar - 1 := by
      rw [← (Matrix.pencil_left_precondition (a : ℂ) A J haJ_det).1]
      dsimp only [Abar, Hbar]; abel
    rw [hHbar_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hDA_eq, hD_eq,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; change (a : ℂ) • eAlg _ - eAlg _ = eAlg _
    rw [← map_smul, ← map_sub]; congr 1; ext (i | i) (j | j) <;> simp [B₀]
  have hexp_eq : NormedSpace.exp ((T : ℂ) • (drazinInverse Abar * Hbar)) =
      V * (Matrix.fromBlocks (oscillatorLockedPsi p T) 0 0 1).reindex e e * V⁻¹ := by
    have hexp_u := Matrix.exp_units_conj hV_unit.unit
      ((T : ℂ) • (Matrix.fromBlocks Q 0 0 0).reindex e e)
    simp only [hV_unit.unit_spec, unit_inv_eq_of_mul hV_unit hVVinv] at hexp_u
    have hexp_re : NormedSpace.exp ((T : ℂ) • (Matrix.fromBlocks Q 0 0 0).reindex e e) =
        (Matrix.fromBlocks (oscillatorLockedPsi p T) 0 0
          (1 : Matrix (Fin 2) (Fin 2) ℂ)).reindex e e := by
      rw [← RCLike.ofReal_eq_complex_ofReal, ← Matrix.campbellExp_one_left _ T,
        show (1 : Matrix (Fin 5) (Fin 5) ℂ) = eAlg 1 from (map_one eAlg).symm]
      change Matrix.campbellExp ((1 : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ).reindex e e)
        ((Matrix.fromBlocks Q 0 0 0).reindex e e) T = _
      rw [Matrix.campbellExp_reindex, Matrix.campbellExp_one_left, Matrix.fromBlocks_smul]
      simp only [smul_zero]
      rw [Matrix.exp_fromBlocks_zero_offDiag, NormedSpace.exp_zero,
        RCLike.ofReal_eq_complex_ofReal]; rfl
    rw [show (T : ℂ) • (drazinInverse Abar * Hbar) =
      V * ((T : ℂ) • (Matrix.fromBlocks Q 0 0 0).reindex e e) * V⁻¹ from by
        rw [hDH_eq, ← Matrix.smul_mul, ← Matrix.mul_smul], hexp_u, hexp_re]
  have hkh_eq : koopmanHillMonodromy hT oscillatorLockedLinearA
      (fun _ ↦ oscillatorLockedLinearJ p) N a =
      daeMonodromy (oscillatorLockedV p) (oscillatorLockedPsi p) e T := by
    rw [hkh, Matrix.campbellExp_def]
    change NormedSpace.exp ((T : ℂ) • (drazinInverse Abar * Hbar)) *
      (drazinInverse Abar * Abar) = _
    rw [hexp_eq, hDA_eq, hconj, Matrix.fromBlocks_multiply, daeMonodromy_eq_conj
      (oscillatorLockedPsi p) e (oscillatorLockedV_periodic p T),
      show oscillatorLockedPsi p 0 = 1 by rw [oscillatorLockedPsi_def]; simp,
      inv_one, Matrix.mul_one]
    simp [V]
  exact ⟨hkh_eq, hkh_eq ▸ (one_mem_spectrum_oscillatorLocked_daeMonodromy p hk.ne' T).2,
    hkh_eq ▸ rootMultiplicity_zero_oscillatorLocked_daeMonodromy p T⟩

end BilateralIndexTwoLimit

/-! ## 2. Fundamental Strip Theorem (`main.tex:1019`) -/

section FundamentalStrip

/-- Existence and uniqueness of an integer harmonic shift `k : ℤ` placing `α + i k ω` into the
fundamental strip `-ω / 2 < Im(·) ≤ ω / 2` while preserving the period exponential
`exp(α * (2π / ω))`. -/
theorem exists_unique_shift_fundamentalStrip {ω : ℝ} (hω : 0 < ω) (α : ℂ) :
    (∃! k : ℤ, -ω / 2 < (α + Complex.I * (k : ℂ) * (ω : ℂ)).im ∧
        (α + Complex.I * (k : ℂ) * (ω : ℂ)).im ≤ ω / 2) ∧
      ∀ k : ℤ, Complex.exp ((α + Complex.I * (k : ℂ) * (ω : ℂ)) * ((2 * Real.pi / ω : ℝ) : ℂ)) =
        Complex.exp (α * ((2 * Real.pi / ω : ℝ) : ℂ)) := by
  have him (k : ℤ) : (α + Complex.I * (k : ℂ) * (ω : ℂ)).im = α.im + (k : ℝ) * ω := by
    simp [mul_comm]
  have hm₁ := mul_lt_mul_of_pos_right
    (by linarith [Int.lt_floor_add_one (1 / 2 - α.im / ω)] :
      1 / 2 - α.im / ω - 1 < ⌊1 / 2 - α.im / ω⌋) hω
  have hm₂ := mul_le_mul_of_nonneg_right (Int.floor_le (1 / 2 - α.im / ω)) hω.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hω.ne'] at hm₁
  rw [sub_mul, div_mul_cancel₀ _ hω.ne'] at hm₂
  refine ⟨⟨⌊1 / 2 - α.im / ω⌋, ⟨by rw [him]; linarith, by rw [him]; linarith⟩, fun k' hk' ↦ ?_⟩,
    fun k ↦ ?_⟩
  · dsimp only at hk'; rw [him] at hk'
    have hlt : k' - ⌊1 / 2 - α.im / ω⌋ < 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hω).mp
        (by push_cast; linarith : ((k' - ⌊1 / 2 - α.im / ω⌋ : ℤ) : ℝ) * ω < 1 * ω)
    have hgt : -1 < k' - ⌊1 / 2 - α.im / ω⌋ := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hω).mp
        (by push_cast; linarith : (-1 : ℝ) * ω < ((k' - ⌊1 / 2 - α.im / ω⌋ : ℤ) : ℝ) * ω)
    omega
  · have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    rw [show (α + Complex.I * (k : ℂ) * (ω : ℂ)) * ((2 * Real.pi / ω : ℝ) : ℂ) =
        α * ((2 * Real.pi / ω : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [hω_c], Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end FundamentalStrip

end Papers.arxiv_2607_17339
