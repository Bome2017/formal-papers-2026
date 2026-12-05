/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15787.Defs

import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Higher-Dimensional Loss--Yau--Dunne--Min Potentials (Section 5)

This module formalizes the odd-dimensional Loss--Yau--Dunne--Min potential `A_{LYDM, 2m+1}`
from Section 5 of `arXiv:2610.15787`:
1. The skew-symmetric complex-structure endomorphism `sigmaEndo` on `e_0^\perp ⊂ ℝ^{2m+1}`.
2. Algebraic identities for `lydmB` and `lydmPotD`, and verification of the nonlinear divergence
   gauge `HasWeakDivZero (2 * m + 1) (lydmPotD m)`.
3. The antisymmetric Jacobian matrix identity `Q^T Q = I - B B^T / s^2`, exact pointwise
   Frobenius norm `‖∇ ∧ A_{LYDM, 2m+1}‖^2 = 8 d^2 (d - 1) s^{-4}`, and `HasWeakExtDeriv`.
4. Exact radial Beta integrals for `‖lydmPotD m‖_{L^d}^d` and `‖lydmCurl m‖_{L^{d/2}}^{d/2}`.

## Source correspondence

* `Frank_Loss_conjectures17.tex` (Section 5, lines 1023--1149):
  `eq:LYDM-potential-d`, `eq:LYDM-basic-identities`, `eq:K-C-relation`, `eq:Q-projection`,
  and `eq:LYDM-sphere`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

/-! ### 1. Skew-symmetric endomorphism `Σ` on `ℝ^{2m+1}` -/

section SigmaEndo

private lemma sum_fin_two_mul : ∀ (m : ℕ) (g : Fin (2 * m) → ℝ),
    ∑ j : Fin (2 * m), g j =
      ∑ k : Fin m, (g ⟨2 * k.1, by omega⟩ + g ⟨2 * k.1 + 1, by omega⟩)
  | 0, _ => by simp
  | m + 1, g => by
      have hcast : ∑ j : Fin (2 * (m + 1)), g j =
          ∑ j : Fin (2 * m + 2), g ⟨j.1, by omega⟩ :=
        Equiv.sum_comp (finCongr (show 2 * m + 2 = 2 * (m + 1) by ring)) fun j ↦ g ⟨j.1, by omega⟩
      rw [hcast, Fin.sum_univ_add (a := 2 * m) (b := 2), Fin.sum_univ_two]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one, add_zero]
      rw [sum_fin_two_mul m (fun j ↦ g ⟨j.1, by omega⟩), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]

private lemma sum_fin_two_mul_add_one {m : ℕ} (f : Fin (2 * m + 1) → ℝ) :
    ∑ i : Fin (2 * m + 1), f i =
      f 0 + ∑ k : Fin m, (f ⟨2 * k.1 + 1, by omega⟩ + f ⟨2 * k.1 + 2, by omega⟩) := by
  rw [Fin.sum_univ_succ]
  congr 1
  exact sum_fin_two_mul m (fun j ↦ f j.succ)

private lemma single_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n)) j = if j = i then a else 0 := by
  simp only [EuclideanSpace.single, PiLp.single_apply]

private def sigmaFun (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1)))
    (i : Fin (2 * m + 1)) : ℝ :=
  if h0 : (i : ℕ) = 0 then 0
  else if hodd : (i : ℕ) % 2 = 1 then -x ⟨(i : ℕ) + 1, by omega⟩
  else x ⟨(i : ℕ) - 1, by omega⟩

private lemma sigmaFun_zero {m : ℕ} (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    sigmaFun m x 0 = 0 := by
  simp [sigmaFun]

private lemma sigmaFun_odd {m : ℕ} (x : EuclideanSpace ℝ (Fin (2 * m + 1))) (k : Fin m) :
    sigmaFun m x ⟨2 * k.1 + 1, by omega⟩ = -x ⟨2 * k.1 + 2, by omega⟩ := by
  have h2 : (2 * k.1 + 1 : ℕ) % 2 = 1 := by omega
  simp [sigmaFun, h2]

private lemma sigmaFun_even {m : ℕ} (x : EuclideanSpace ℝ (Fin (2 * m + 1))) (k : Fin m) :
    sigmaFun m x ⟨2 * k.1 + 2, by omega⟩ = x ⟨2 * k.1 + 1, by omega⟩ := by
  simp [sigmaFun]

/-- The skew-symmetric endomorphism `Σ` on `ℝ^{2m+1}` mapping `e_0 ↦ 0`,
`e_{2k+1} ↦ e_{2k+2}`, and `e_{2k+2} ↦ -e_{2k+1}` (`0`-indexed). -/
def sigmaEndo (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) where
  toFun x := WithLp.toLp 2 (sigmaFun m x)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, sigmaFun]
    split_ifs <;> simp [add_comm]
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, sigmaFun]
    split_ifs <;> ring

/-- Coordinate evaluation of `sigmaEndo`. -/
@[simp] theorem sigmaEndo_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1)))
    (i : Fin (2 * m + 1)) :
    sigmaEndo m x i =
      if h0 : (i : ℕ) = 0 then 0
      else if hodd : (i : ℕ) % 2 = 1 then -x ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
      else x ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ := by
  rw [sigmaEndo]; rfl

/-- `Σ e_0 = 0`. -/
theorem sigmaEndo_e0 (m : ℕ) :
    sigmaEndo m (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)) = 0 := by
  ext i
  rw [sigmaEndo_apply, PiLp.zero_apply]
  split_ifs with h0 hodd
  · rfl
  · rw [single_apply]; split_ifs with h
    · exfalso; have hv := congrArg Fin.val h; dsimp at hv; omega
    · simp
  · rw [single_apply]; split_ifs with h
    · exfalso; have hv := congrArg Fin.val h; dsimp at hv; omega
    · rfl

/-- `Σ e_{2k+1} = e_{2k+2}` for `k : Fin m`. -/
theorem sigmaEndo_odd (m : ℕ) (k : Fin m) :
    sigmaEndo m (EuclideanSpace.single ⟨2 * k.1 + 1, by omega⟩ (1 : ℝ)) =
      EuclideanSpace.single ⟨2 * k.1 + 2, by omega⟩ (1 : ℝ) := by
  ext i
  rw [sigmaEndo_apply]
  by_cases h0 : (i : ℕ) = 0
  · have hne : i ≠ ⟨2 * k.1 + 2, by omega⟩ := fun hh ↦ by
      have hv := congrArg Fin.val hh; dsimp at hv; omega
    simp [h0, hne]
  · by_cases hodd : (i : ℕ) % 2 = 1
    · have hne1 : (⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ : Fin (2 * m + 1)) ≠
          ⟨2 * k.1 + 1, by omega⟩ := fun hh ↦ by
        have hv := congrArg Fin.val hh; dsimp at hv; omega
      have hne2 : i ≠ ⟨2 * k.1 + 2, by omega⟩ := fun hh ↦ by
        have hv := congrArg Fin.val hh; dsimp at hv; omega
      simp [h0, hodd, hne1, hne2]
    · have hiff : (⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * k.1 + 1, by omega⟩ ↔ i = ⟨2 * k.1 + 2, by omega⟩ :=
        ⟨fun hh ↦ Fin.ext (by
           have hv : (i : ℕ) - 1 = 2 * k.1 + 1 := Fin.ext_iff.mp hh
           change (i : ℕ) = 2 * k.1 + 2; omega),
         fun hh ↦ Fin.ext (by
           have hv : (i : ℕ) = 2 * k.1 + 2 := Fin.ext_iff.mp hh
           change (i : ℕ) - 1 = 2 * k.1 + 1; omega)⟩
      by_cases hi : i = ⟨2 * k.1 + 2, by omega⟩
      · simp [hi]
      · simp [h0, hodd, hi, mt hiff.mp hi]

/-- `Σ e_{2k+2} = -e_{2k+1}` for `k : Fin m`. -/
theorem sigmaEndo_even (m : ℕ) (k : Fin m) :
    sigmaEndo m (EuclideanSpace.single ⟨2 * k.1 + 2, by omega⟩ (1 : ℝ)) =
      -EuclideanSpace.single ⟨2 * k.1 + 1, by omega⟩ (1 : ℝ) := by
  ext i
  rw [sigmaEndo_apply, PiLp.neg_apply]
  by_cases h0 : (i : ℕ) = 0
  · have hne : i ≠ ⟨2 * k.1 + 1, by omega⟩ := fun hh ↦ by
      have hv := congrArg Fin.val hh; dsimp at hv; omega
    simp [h0, hne]
  · by_cases hodd : (i : ℕ) % 2 = 1
    · have hiff : (⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * k.1 + 2, by omega⟩ ↔ i = ⟨2 * k.1 + 1, by omega⟩ :=
        ⟨fun hh ↦ Fin.ext (by
           have hv : (i : ℕ) + 1 = 2 * k.1 + 2 := Fin.ext_iff.mp hh
           change (i : ℕ) = 2 * k.1 + 1; omega),
         fun hh ↦ Fin.ext (by
           have hv : (i : ℕ) = 2 * k.1 + 1 := Fin.ext_iff.mp hh
           change (i : ℕ) + 1 = 2 * k.1 + 2; omega)⟩
      by_cases hi : i = ⟨2 * k.1 + 1, by omega⟩
      · simp [hi]
      · simp [h0, hodd, hi, mt hiff.mp hi]
    · have hne1 : (⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ : Fin (2 * m + 1)) ≠
          ⟨2 * k.1 + 2, by omega⟩ := fun hh ↦ by
        have hv := congrArg Fin.val hh; dsimp at hv; omega
      have hne2 : i ≠ ⟨2 * k.1 + 1, by omega⟩ := fun hh ↦ by
        have hv := congrArg Fin.val hh; dsimp at hv; omega
      simp [h0, hodd, hne1, hne2]

/-- Skew-adjointness `⟪Σ x, y⟫ = -⟪x, Σ y⟫`. -/
theorem sigmaEndo_adjoint (m : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ⟪sigmaEndo m x, y⟫_ℝ = -⟪x, sigmaEndo m y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change (∑ i : Fin (2 * m + 1), y i * sigmaFun m x i) =
    -∑ i : Fin (2 * m + 1), sigmaFun m y i * x i
  rw [sum_fin_two_mul_add_one, sum_fin_two_mul_add_one, sigmaFun_zero, sigmaFun_zero,
    mul_zero, zero_mul, zero_add, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sigmaFun_odd, sigmaFun_even, sigmaFun_odd, sigmaFun_even]
  ring

/-- Orthogonality `⟪x, Σ x⟫ = 0`. -/
theorem inner_self_sigmaEndo (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ⟪x, sigmaEndo m x⟫_ℝ = 0 := by
  have h := sigmaEndo_adjoint m x x
  rw [real_inner_comm] at h
  linarith

/-- Orthogonality `⟪e_0, Σ x⟫ = 0`. -/
theorem inner_e0_sigmaEndo (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ⟪EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ), sigmaEndo m x⟫_ℝ = 0 := by
  rw [real_inner_comm, sigmaEndo_adjoint, sigmaEndo_e0, inner_zero_right, neg_zero]

/-- Complex-structure identity `Σ^2 x = -(x - x_0 e_0)` on `e_0^\perp`. -/
theorem sigmaEndo_sq (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    sigmaEndo m (sigmaEndo m x) =
      -(x - x 0 • EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)) := by
  ext i
  rw [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h0 : (i : ℕ) = 0
  · have hi0 : i = 0 := Fin.ext h0
    subst hi0
    rw [sigmaEndo_apply]
    simp
  · have hi0 : i ≠ 0 := fun hh ↦ h0 (congrArg Fin.val hh)
    have hrhs : -(x i - x 0 * EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ) i) = -x i := by
      simp [hi0]
    rw [hrhs]
    by_cases hodd : (i : ℕ) % 2 = 1
    · have h1 : sigmaEndo m (sigmaEndo m x) i =
          -(sigmaEndo m x ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) := by
        rw [sigmaEndo_apply]; simp [h0, hodd]
      let j : Fin (2 * m + 1) := ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
      have hj0 : (j : ℕ) ≠ 0 := by dsimp [j]; omega
      have hjodd : (j : ℕ) % 2 ≠ 1 := by dsimp [j]; omega
      have hji : (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin (2 * m + 1)) = i :=
        Fin.ext (by dsimp [j])
      have h2 : sigmaEndo m x j = x i := by
        rw [sigmaEndo_apply]; simp [hj0, hjodd, hji]
      rw [h1, h2]
    · have h1 : sigmaEndo m (sigmaEndo m x) i =
          sigmaEndo m x ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ := by
        rw [sigmaEndo_apply]; simp [h0, hodd]
      let j : Fin (2 * m + 1) := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
      have hj0 : (j : ℕ) ≠ 0 := by dsimp [j]; omega
      have hjodd : (j : ℕ) % 2 = 1 := by dsimp [j]; omega
      have hji : (⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ : Fin (2 * m + 1)) = i :=
        Fin.ext (by dsimp [j]; omega)
      have h2 : sigmaEndo m x j = -x i := by
        rw [sigmaEndo_apply]; simp [hj0, hjodd, hji]
      rw [h1, h2]

/-- Norm identity `‖Σ x‖^2 = ‖x‖^2 - x_0^2`. -/
theorem norm_sq_sigmaEndo (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ‖sigmaEndo m x‖ ^ 2 = ‖x‖ ^ 2 - x 0 ^ 2 := by
  have h0 : ⟪x, EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)⟫_ℝ = x 0 := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [← real_inner_self_eq_norm_sq, sigmaEndo_adjoint, sigmaEndo_sq, inner_neg_right, neg_neg,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right, h0]
  ring

/-- Trace of `sigmaEndo m` is zero. -/
theorem trace_sigmaEndo (m : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * m + 1))) (sigmaEndo m) = 0 := by
  let b := (EuclideanSpace.basisFun (Fin (2 * m + 1)) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hbi : b i = EuclideanSpace.single i (1 : ℝ) := by simp [b, EuclideanSpace.basisFun_apply]
  have hrep : b.repr (sigmaEndo m (b i)) i =
      ⟪EuclideanSpace.single i (1 : ℝ), sigmaEndo m (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
    rw [hbi, EuclideanSpace.inner_single_left]
    simp [b, EuclideanSpace.basisFun_repr]
  rw [hrep, inner_self_sigmaEndo]

end SigmaEndo

/-! ### 2. The Loss--Yau--Dunne--Min potential and gauge identities -/

section PotentialAndGauge

/-- Auxiliary vector field `B(x) = (1 - |x|^2) e_0 + 2 x_0 x + 2 Σ x` on `ℝ^{2m+1}`. -/
def lydmB (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    EuclideanSpace ℝ (Fin (2 * m + 1)) :=
  (1 - ‖x‖ ^ 2) • EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ) +
    (2 * x 0) • x + (2 : ℝ) • sigmaEndo m x

/-- Definitional unfolding of `lydmB`. -/
theorem lydmB_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    lydmB m x = (1 - ‖x‖ ^ 2) • EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ) +
      (2 * x 0) • x + (2 : ℝ) • sigmaEndo m x := by
  rw [lydmB]

/-- The higher-dimensional Loss--Yau--Dunne--Min potential
`A_{LYDM, 2m+1}(x) = (2m+1) (1 + |x|^2)^{-2} B(x)`. -/
def lydmPotD (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    EuclideanSpace ℝ (Fin (2 * m + 1)) :=
  (((2 * m + 1 : ℕ) : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) • lydmB m x

/-- Definitional unfolding of `lydmPotD`. -/
theorem lydmPotD_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    lydmPotD m x = (((2 * m + 1 : ℕ) : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) • lydmB m x := by
  rw [lydmPotD]

/-- Basic norm-squared identity `‖B(x)‖^2 = (1 + ‖x‖^2)^2`. -/
theorem norm_sq_lydmB (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ‖lydmB m x‖ ^ 2 = (1 + ‖x‖ ^ 2) ^ 2 := by
  let e : EuclideanSpace ℝ (Fin (2 * m + 1)) := EuclideanSpace.single 0 1
  have he : ‖e‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]
    simp [e]
  have hex : ⟪e, x⟫_ℝ = x 0 := by rw [EuclideanSpace.inner_single_left]; simp
  have hxe : ⟪x, e⟫_ℝ = x 0 := by rw [real_inner_comm, hex]
  have heS : ⟪e, sigmaEndo m x⟫_ℝ = 0 := inner_e0_sigmaEndo m x
  have hSe : ⟪sigmaEndo m x, e⟫_ℝ = 0 := by rw [real_inner_comm, heS]
  have hxS : ⟪x, sigmaEndo m x⟫_ℝ = 0 := inner_self_sigmaEndo m x
  have hSx : ⟪sigmaEndo m x, x⟫_ℝ = 0 := by rw [real_inner_comm, hxS]
  have hS : ‖sigmaEndo m x‖ ^ 2 = ‖x‖ ^ 2 - x 0 ^ 2 := norm_sq_sigmaEndo m x
  rw [← real_inner_self_eq_norm_sq, lydmB_def]
  change ⟪(1 - ‖x‖ ^ 2) • e + (2 * x 0) • x + (2 : ℝ) • sigmaEndo m x,
    (1 - ‖x‖ ^ 2) • e + (2 * x 0) • x + (2 : ℝ) • sigmaEndo m x⟫_ℝ = (1 + ‖x‖ ^ 2) ^ 2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hex, hxe, heS, hSe, hxS, hSx]
  rw [real_inner_self_eq_norm_sq e, real_inner_self_eq_norm_sq x,
    real_inner_self_eq_norm_sq (sigmaEndo m x), he, hS]
  ring

/-- Pointwise norm `‖B(x)‖ = 1 + ‖x‖^2`. -/
theorem norm_lydmB (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ‖lydmB m x‖ = 1 + ‖x‖ ^ 2 :=
  sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp (norm_sq_lydmB m x)

/-- Pointwise norm `‖A_{LYDM, 2m+1}(x)‖ = (2m+1) / (1 + ‖x‖^2)`. -/
theorem norm_lydmPotD (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ‖lydmPotD m x‖ = ((2 * m + 1 : ℕ) : ℝ) / (1 + ‖x‖ ^ 2) := by
  have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [lydmPotD_def, norm_smul, norm_lydmB, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- Inner product identity `⟪x, B(x)⟫ = x_0 (1 + ‖x‖^2)`. -/
theorem inner_lydmB (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ⟪x, lydmB m x⟫_ℝ = x 0 * (1 + ‖x‖ ^ 2) := by
  have h0 : ⟪x, EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)⟫_ℝ = x 0 := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [lydmB_def, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, h0, real_inner_self_eq_norm_sq, inner_self_sigmaEndo, mul_zero,
    add_zero]
  ring

private noncomputable def lydmB_fderiv (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) :=
  (-2 : ℝ) • (innerSL ℝ x).smulRight (EuclideanSpace.single 0 1) +
    (2 : ℝ) • (innerSL ℝ (EuclideanSpace.single 0 1)).smulRight x +
    (2 * x 0) • ContinuousLinearMap.id ℝ _ +
    (2 : ℝ) • (sigmaEndo m).toContinuousLinearMap

private lemma hasFDerivAt_lydmB (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    HasFDerivAt (lydmB m) (lydmB_fderiv m x) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      (1 - ‖y‖ ^ 2) • EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ))
      ((-2 : ℝ) • (innerSL ℝ x).smulRight (EuclideanSpace.single 0 1)) x := by
    have hns : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ 1 - ‖y‖ ^ 2)
        (-((2 : ℕ) • innerSL ℝ x)) x := ((hasFDerivAt_id x).norm_sq).const_sub (1 : ℝ)
    refine (hns.smul_const (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ))).congr_fderiv ?_
    ext v i; simp [ContinuousLinearMap.smulRight_apply]
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ (2 * y 0) • y)
      ((2 : ℝ) • (innerSL ℝ (EuclideanSpace.single 0 1)).smulRight x +
        (2 * x 0) • ContinuousLinearMap.id ℝ _) x := by
    have h2x0 : (fun y : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ 2 * y 0) =
        fun y ↦ 2 * innerSL ℝ (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)) y := by
      ext y; simp [EuclideanSpace.inner_single_left]
    have hx0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ 2 * y 0)
        ((2 : ℝ) • innerSL ℝ (EuclideanSpace.single 0 1)) x := by
      rw [h2x0]
      exact ((innerSL ℝ (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ))).hasFDerivAt
        (x := x)).const_mul 2
    refine (hx0.smul (hasFDerivAt_id x)).congr_fderiv ?_
    ext v i; simp [ContinuousLinearMap.smulRight_apply]; ring
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ (2 : ℝ) • sigmaEndo m y)
      ((2 : ℝ) • (sigmaEndo m).toContinuousLinearMap) x :=
    ((sigmaEndo m).toContinuousLinearMap.hasFDerivAt (x := x)).const_smul (2 : ℝ)
  exact (((h1.add h2).add h3).congr_fderiv (by rw [lydmB_fderiv]; abel)).congr_of_eventuallyEq
    (.of_forall fun y ↦ by rw [lydmB_def]; rfl)

private lemma continuous_lydmB (m : ℕ) : Continuous (lydmB m) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasFDerivAt_lydmB m x).continuousAt

private lemma trace_lydmB_fderiv (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * m + 1))) (lydmB_fderiv m x) =
      2 * ((2 * m + 1 : ℕ) : ℝ) * x 0 := by
  have hsmul1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (((innerSL ℝ x).smulRight (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)) :
        EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (2 * m + 1))).toLinearMap) = x 0 := by
    rw [show (((innerSL ℝ x).smulRight (EuclideanSpace.single 0 1) :
        EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (2 * m + 1))).toLinearMap) =
        ((innerSL ℝ x).toLinearMap).smulRight (EuclideanSpace.single 0 1) from rfl,
      LinearMap.trace_smulRight]
    simp [EuclideanSpace.inner_single_right]
  have hsmul2 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (((innerSL ℝ (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ))).smulRight x :
        EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (2 * m + 1))).toLinearMap) = x 0 := by
    rw [show (((innerSL ℝ (EuclideanSpace.single 0 1)).smulRight x :
        EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (2 * m + 1))).toLinearMap) =
        ((innerSL ℝ (EuclideanSpace.single 0 1)).toLinearMap).smulRight x from rfl,
      LinearMap.trace_smulRight]
    simp [EuclideanSpace.inner_single_left]
  have hid : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))).toLinearMap =
      ((2 * m + 1 : ℕ) : ℝ) := by
    simp [LinearMap.trace_id]
  have hsig : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))
      ((sigmaEndo m).toContinuousLinearMap :
        EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (2 * m + 1))).toLinearMap = 0 :=
    trace_sigmaEndo m
  rw [lydmB_fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul, hsmul1, hsmul2, hid, hsig]
  ring

private lemma continuous_lydmB_fderiv (m : ℕ) : Continuous (lydmB_fderiv m) := by
  have hinner : Continuous (innerSL ℝ : EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ] _) :=
    ContinuousLinearMap.continuous _
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      (-2 : ℝ) • (innerSL ℝ x).smulRight (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)) :=
    ((((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (EuclideanSpace ℝ (Fin (2 * m + 1)))).flip
      (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ))).continuous).comp hinner).const_smul
      (-2 : ℝ)
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      (2 : ℝ) • (innerSL ℝ (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ))).smulRight x :=
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (innerSL ℝ (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)))).continuous).const_smul
      (2 : ℝ)
  have h3 : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      (2 * x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * m + 1))) :=
    (continuous_const.mul (EuclideanSpace.proj 0).continuous).smul continuous_const
  exact ((h1.add h2).add h3).add continuous_const

/-- Nonlinear divergence-free gauge condition `∇ · (|A_{LYDM, 2m+1}|^{d-2} A_{LYDM, 2m+1}) = 0`. -/
theorem hasWeakDivZero_lydmPotD (m : ℕ) :
    HasWeakDivZero ((2 * m + 1 : ℕ) : ℝ) (lydmPotD m) := by
  let dR : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  let c : ℝ := dR ^ (2 * m : ℕ)
  let G : EuclideanSpace ℝ (Fin (2 * m + 1)) → EuclideanSpace ℝ (Fin (2 * m + 1)) :=
    fun x ↦ (c * (1 + ‖x‖ ^ 2) ^ (-dR)) • lydmB m x
  have hG_eq : (fun x ↦ ‖lydmPotD m x‖ ^ (dR - 2) • lydmPotD m x) = G := by
    funext x
    have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hd : 0 < dR := by positivity
    rw [norm_lydmPotD, lydmPotD_def, smul_smul]
    congr 1
    have h1 : (((2 * m + 1 : ℕ) : ℝ)) ^ (dR - 2) * (((2 * m + 1 : ℕ) : ℝ)) = c := by
      change dR ^ (dR - 2) * dR = c
      conv_lhs => rhs; rw [← Real.rpow_one dR]
      rw [← Real.rpow_add hd, show (dR - 2) + 1 = (2 * m : ℕ) by dsimp [dR]; push_cast; ring,
        Real.rpow_natCast]
    have h2 : (1 + ‖x‖ ^ 2) ^ (dR - 2) * (1 + ‖x‖ ^ 2) ^ 2 = (1 + ‖x‖ ^ 2) ^ dR := by
      rw [← Real.rpow_natCast (1 + ‖x‖ ^ 2) 2, ← Real.rpow_add hs]
      congr 1; ring
    rw [Real.div_rpow hd.le hs.le, div_mul_div_comm, h1, h2, Real.rpow_neg hs.le, div_eq_mul_inv]
  let w : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℝ := fun x ↦ c * (1 + ‖x‖ ^ 2) ^ (-dR)
  let dw : EuclideanSpace ℝ (Fin (2 * m + 1)) → EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ] ℝ :=
    fun x ↦ (-2 * dR * c * (1 + ‖x‖ ^ 2) ^ (-dR - 1)) • innerSL ℝ x
  have hw_fd : ∀ x, HasFDerivAt w (dw x) x := fun x ↦ by
    have hs : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    have hpow := ((hasFDerivAt_id x).norm_sq.const_add (1 : ℝ)).rpow_const (p := -dR) (Or.inl hs)
    refine (hpow.const_mul c).congr_fderiv ?_
    ext v; simp [dw]; ring
  let DG : EuclideanSpace ℝ (Fin (2 * m + 1)) →
      EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) :=
    fun x ↦ w x • lydmB_fderiv m x + (dw x).smulRight (lydmB m x)
  have hG_fd : ∀ x, HasFDerivAt G (DG x) x := fun x ↦
    (hw_fd x).smul (hasFDerivAt_lydmB m x)
  have hDG_eq : fderiv ℝ G = DG := funext fun x ↦ (hG_fd x).fderiv
  have hDG_cont : Continuous DG := by
    have hcont_s : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ 1 + ‖x‖ ^ 2 :=
      continuous_const.add (continuous_norm.pow 2)
    have hw_cont : Continuous w :=
      continuous_const.mul (hcont_s.rpow_const fun x ↦ Or.inl (by positivity))
    have hdw_cont : Continuous dw :=
      (continuous_const.mul (hcont_s.rpow_const fun x ↦ Or.inl (by positivity))).smul
        (ContinuousLinearMap.continuous _)
    exact (hw_cont.smul (continuous_lydmB_fderiv m)).add
      (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))
        (EuclideanSpace ℝ (Fin (2 * m + 1)))).continuous.comp hdw_cont).clm_apply
        (continuous_lydmB m))
  have hweak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens _) G (fderiv ℝ G) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hDG_eq ▸ hDG_cont.locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ (hG_fd x).differentiableAt
  have hdiv := hweak.hasWeakDivergence
  have htrace : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * m + 1))) (fderiv ℝ G x)) =
      0 := by
    funext x
    rw [hDG_eq]
    dsimp only [DG]
    have hsm : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))
        (((dw x).smulRight (lydmB m x) :
          EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ]
            EuclideanSpace ℝ (Fin (2 * m + 1))).toLinearMap) = dw x (lydmB m x) := by
      rw [show (((dw x).smulRight (lydmB m x) :
          EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ]
            EuclideanSpace ℝ (Fin (2 * m + 1))).toLinearMap) =
          ((dw x).toLinearMap).smulRight (lydmB m x) from rfl]
      exact LinearMap.trace_smulRight _ _
    rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      map_add, map_smul, smul_eq_mul, trace_lydmB_fderiv, hsm]
    simp only [dw, w, smul_apply, coe_innerSL_apply, smul_eq_mul, inner_lydmB]
    have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hpow : (1 + ‖x‖ ^ 2) ^ (-dR - 1) * (1 + ‖x‖ ^ 2) = (1 + ‖x‖ ^ 2) ^ (-dR) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 + ‖x‖ ^ 2)]
      rw [← Real.rpow_add hs]; congr 1; ring
    calc
      c * (1 + ‖x‖ ^ 2) ^ (-dR) * (2 * dR * x 0) +
          -2 * dR * c * (1 + ‖x‖ ^ 2) ^ (-dR - 1) * (x 0 * (1 + ‖x‖ ^ 2))
        = c * (2 * dR * x 0) * ((1 + ‖x‖ ^ 2) ^ (-dR) -
            (1 + ‖x‖ ^ 2) ^ (-dR - 1) * (1 + ‖x‖ ^ 2)) := by ring
      _ = 0 := by rw [hpow, sub_self, mul_zero]
  rw [hasWeakDivZero_def, hG_eq]
  simpa [dR, htrace] using hdiv

end PotentialAndGauge

/-! ### 3. Exterior derivative `∇ ∧ A_{LYDM}` and `Q^T Q = I - B B^T / s^2` -/

section CurlAndProjection

/-- The auxiliary skew-symmetric linear map `M(x) = x e_0^T - e_0 x^T + Σ`. -/
def lydmM (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    EuclideanSpace ℝ (Fin (2 * m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) where
  toFun v := v 0 • x - ⟪x, v⟫_ℝ • EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ) +
    sigmaEndo m v
  map_add' u v := by
    simp only [PiLp.add_apply, add_smul, inner_add_right, map_add]
    abel
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, inner_smul_right, RingHom.id_apply, map_smul,
      smul_add, smul_sub, smul_smul]

/-- Evaluation of `lydmM`. -/
@[simp] theorem lydmM_apply (m : ℕ) (x v : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    lydmM m x v = v 0 • x - ⟪x, v⟫_ℝ • EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ) +
      sigmaEndo m v := by
  rw [lydmM]; rfl

/-- The normalized curl endomorphism `Q(x) = M(x) - (1/s)(B(x) x^T - x B(x)^T)`. -/
def lydmQ (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    EuclideanSpace ℝ (Fin (2 * m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) where
  toFun v := lydmM m x v - (1 / (1 + ‖x‖ ^ 2)) •
    (⟪x, v⟫_ℝ • lydmB m x - ⟪lydmB m x, v⟫_ℝ • x)
  map_add' u v := by
    simp only [map_add, inner_add_right, add_smul, smul_sub, smul_add]
    abel
  map_smul' c v := by
    ext i
    simp only [map_smul, inner_smul_right, RingHom.id_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring

/-- Evaluation of `lydmQ`. -/
@[simp] theorem lydmQ_apply (m : ℕ) (x v : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    lydmQ m x v = lydmM m x v - (1 / (1 + ‖x‖ ^ 2)) •
      (⟪x, v⟫_ℝ • lydmB m x - ⟪lydmB m x, v⟫_ℝ • x) := by
  rw [lydmQ]; rfl

/-- Skew-adjointness `⟪u, Q(x) v⟫ = -⟪Q(x) u, v⟫`. -/
theorem lydmQ_adjoint (m : ℕ) (x u v : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ⟪u, lydmQ m x v⟫_ℝ = -⟪lydmQ m x u, v⟫_ℝ := by
  have heu : ⟪u, EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)⟫_ℝ = u 0 := by
    rw [EuclideanSpace.inner_single_right]; simp
  have hev' : ⟪EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ), v⟫_ℝ = v 0 := by
    rw [EuclideanSpace.inner_single_left]; simp
  simp only [lydmQ_apply, lydmM_apply, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, heu, hev',
    sigmaEndo_adjoint m u v, real_inner_comm x u, real_inner_comm (lydmB m x) u]
  ring

private lemma lydmQ_scaled_apply (m : ℕ) (x v : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    (1 + ‖x‖ ^ 2) • lydmQ m x v =
      (2 : ℝ) • (⟪EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ) +
          x 0 • x + sigmaEndo m x, v⟫_ℝ • x -
        ⟪x, v⟫_ℝ • (EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ) +
          x 0 • x + sigmaEndo m x)) +
      (1 + ‖x‖ ^ 2) • sigmaEndo m v := by
  let e : EuclideanSpace ℝ (Fin (2 * m + 1)) := EuclideanSpace.single 0 1
  have hs : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have heB : (1 + ‖x‖ ^ 2) • e + lydmB m x = (2 : ℝ) • (e + x 0 • x + sigmaEndo m x) := by
    rw [lydmB_def]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hinner : ⟪(1 + ‖x‖ ^ 2) • e + lydmB m x, v⟫_ℝ =
      2 * ⟪e + x 0 • x + sigmaEndo m x, v⟫_ℝ := by
    rw [heB, real_inner_smul_left]
  have hv0 : v 0 = ⟪e, v⟫_ℝ := by rw [EuclideanSpace.inner_single_left]; simp
  have hcancel : (1 + ‖x‖ ^ 2) • ((1 / (1 + ‖x‖ ^ 2)) •
      (⟪x, v⟫_ℝ • lydmB m x - ⟪lydmB m x, v⟫_ℝ • x)) =
      ⟪x, v⟫_ℝ • lydmB m x - ⟪lydmB m x, v⟫_ℝ • x := by
    rw [smul_smul, one_div, mul_inv_cancel₀ hs, one_smul]
  rw [lydmQ_apply, lydmM_apply, smul_sub, smul_add, smul_sub, hcancel, smul_smul]
  have h1 : ((1 + ‖x‖ ^ 2) * v 0) • x + ⟪lydmB m x, v⟫_ℝ • x =
      (2 : ℝ) • (⟪e + x 0 • x + sigmaEndo m x, v⟫_ℝ • x) := by
    rw [← add_smul, hv0, ← real_inner_smul_left, ← inner_add_left, hinner, smul_smul]
  have h2 : (1 + ‖x‖ ^ 2) • ⟪x, v⟫_ℝ • e + ⟪x, v⟫_ℝ • lydmB m x =
      (2 : ℝ) • (⟪x, v⟫_ℝ • (e + x 0 • x + sigmaEndo m x)) := by
    rw [smul_comm (1 + ‖x‖ ^ 2) ⟪x, v⟫_ℝ e, ← smul_add, heB, smul_comm ⟪x, v⟫_ℝ (2 : ℝ)]
  calc
    ((1 + ‖x‖ ^ 2) * v 0) • x - (1 + ‖x‖ ^ 2) • ⟪x, v⟫_ℝ • e + (1 + ‖x‖ ^ 2) • sigmaEndo m v -
        (⟪x, v⟫_ℝ • lydmB m x - ⟪lydmB m x, v⟫_ℝ • x)
      = (((1 + ‖x‖ ^ 2) * v 0) • x + ⟪lydmB m x, v⟫_ℝ • x) -
          ((1 + ‖x‖ ^ 2) • ⟪x, v⟫_ℝ • e + ⟪x, v⟫_ℝ • lydmB m x) +
          (1 + ‖x‖ ^ 2) • sigmaEndo m v := by abel
    _ = _ := by rw [h1, h2, smul_sub]

/-- Squared-endomorphism identity `Q(x)^2 v = -(v - (⟪B(x), v⟫ / s^2) B(x))`. -/
theorem lydmQ_sq (m : ℕ) (x v : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    lydmQ m x (lydmQ m x v) =
      -(v - (⟪lydmB m x, v⟫_ℝ / (1 + ‖x‖ ^ 2) ^ 2) • lydmB m x) := by
  let e : EuclideanSpace ℝ (Fin (2 * m + 1)) := EuclideanSpace.single 0 1
  let w : EuclideanSpace ℝ (Fin (2 * m + 1)) := e + x 0 • x + sigmaEndo m x
  let s : ℝ := 1 + ‖x‖ ^ 2
  have hs : s ≠ 0 := by positivity
  have he : ‖e‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]
    simp [e]
  have hex : ⟪e, x⟫_ℝ = x 0 := by rw [EuclideanSpace.inner_single_left]; simp
  have hxe : ⟪x, e⟫_ℝ = x 0 := by rw [real_inner_comm, hex]
  have hev : v 0 = ⟪e, v⟫_ℝ := by rw [EuclideanSpace.inner_single_left]; simp
  have heS : ⟪e, sigmaEndo m x⟫_ℝ = 0 := inner_e0_sigmaEndo m x
  have hSe : ⟪sigmaEndo m x, e⟫_ℝ = 0 := by rw [real_inner_comm, heS]
  have hxS : ⟪x, sigmaEndo m x⟫_ℝ = 0 := inner_self_sigmaEndo m x
  have hSx : ⟪sigmaEndo m x, x⟫_ℝ = 0 := by rw [real_inner_comm, hxS]
  have heSv : ⟪e, sigmaEndo m v⟫_ℝ = 0 := inner_e0_sigmaEndo m v
  have hS : ‖sigmaEndo m x‖ ^ 2 = ‖x‖ ^ 2 - x 0 ^ 2 := norm_sq_sigmaEndo m x
  have hwx : ⟪w, x⟫_ℝ = x 0 * s := by
    simp only [w, s, inner_add_left, real_inner_smul_left, hex, real_inner_self_eq_norm_sq, hSx]
    ring
  have hxw : ⟪x, w⟫_ℝ = x 0 * s := by rw [real_inner_comm, hwx]
  have hww : ⟪w, w⟫_ℝ = (1 + x 0 ^ 2) * s := by
    simp only [w, s, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hex, hxe, heS, hSe, hxS, hSx]
    rw [real_inner_self_eq_norm_sq e, real_inner_self_eq_norm_sq x,
      real_inner_self_eq_norm_sq (sigmaEndo m x), he, hS]
    ring
  have hwS : sigmaEndo m w = x 0 • e - x + x 0 • sigmaEndo m x := by
    simp only [w, map_add, map_smul, sigmaEndo_sq, sub_eq_add_neg]
    rw [sigmaEndo_e0, zero_add]
    abel
  have hx_sigv : ⟪x, sigmaEndo m v⟫_ℝ = -⟪sigmaEndo m x, v⟫_ℝ := by
    linarith [sigmaEndo_adjoint m x v]
  have hw_sigv : ⟪w, sigmaEndo m v⟫_ℝ =
      -x 0 * ⟪sigmaEndo m x, v⟫_ℝ + ⟪x, v⟫_ℝ - x 0 * ⟪e, v⟫_ℝ := by
    simp only [w, inner_add_left, real_inner_smul_left]
    have h2 : ⟪sigmaEndo m x, sigmaEndo m v⟫_ℝ = ⟪x, v⟫_ℝ - x 0 * ⟪e, v⟫_ℝ := by
      have ha := sigmaEndo_adjoint m x (sigmaEndo m v)
      rw [sigmaEndo_sq, inner_neg_right, inner_sub_right, real_inner_smul_right,
        hxe, hev] at ha
      linarith
    rw [heSv, zero_add, hx_sigv, h2]
    ring
  have hsQ : ∀ z, s • lydmQ m x z =
      (2 : ℝ) • (⟪w, z⟫_ℝ • x - ⟪x, z⟫_ℝ • w) + s • sigmaEndo m z :=
    fun z ↦ lydmQ_scaled_apply m x z
  have hsQx : s • lydmQ m x x =
      (2 * x 0) • x - (2 * ‖x‖ ^ 2) • e + (1 - ‖x‖ ^ 2) • sigmaEndo m x := by
    rw [hsQ x, hwx, real_inner_self_eq_norm_sq x]
    ext i; simp only [w, s, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsQw : s • lydmQ m x w = s • (x - x 0 • e - x 0 • sigmaEndo m x) := by
    rw [hsQ w, hww, hxw, hwS]
    ext i; simp only [w, s, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsQS : s • lydmQ m x (sigmaEndo m v) =
      (2 : ℝ) • (⟪w, sigmaEndo m v⟫_ℝ • x - ⟪x, sigmaEndo m v⟫_ℝ • w) -
        s • (v - ⟪e, v⟫_ℝ • e) := by
    rw [hsQ (sigmaEndo m v), sigmaEndo_sq, smul_neg, hev]
    ext i
    simp only [e, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hB : ⟪lydmB m x, v⟫_ℝ =
      (1 - ‖x‖ ^ 2) * ⟪e, v⟫_ℝ + 2 * x 0 * ⟪x, v⟫_ℝ + 2 * ⟪sigmaEndo m x, v⟫_ℝ := by
    rw [lydmB_def, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  have hwv : ⟪w, v⟫_ℝ = ⟪e, v⟫_ℝ + x 0 * ⟪x, v⟫_ℝ + ⟪sigmaEndo m x, v⟫_ℝ := by
    simp only [w, inner_add_left, real_inner_smul_left]
  have hLHS : (s ^ 2) • lydmQ m x (lydmQ m x v) = s • lydmQ m x (s • lydmQ m x v) := by
    ext i; simp [map_smul, smul_eq_mul]; ring
  have hRHS : (s ^ 2) • -(v - (⟪lydmB m x, v⟫_ℝ / s ^ 2) • lydmB m x) =
      -(s ^ 2) • v + ⟪lydmB m x, v⟫_ℝ • lydmB m x := by
    ext i; simp only [PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    field_simp; ring
  have hQ_eq : lydmQ m x (s • lydmQ m x v) =
      (2 : ℝ) • (⟪w, v⟫_ℝ • lydmQ m x x - ⟪x, v⟫_ℝ • lydmQ m x w) +
        s • lydmQ m x (sigmaEndo m v) := by
    rw [hsQ v, map_add, map_smul, map_sub, map_smul, map_smul, map_smul]
  have h1 : s • ((2 : ℝ) • (⟪w, v⟫_ℝ • lydmQ m x x - ⟪x, v⟫_ℝ • lydmQ m x w)) =
      (2 * ⟪w, v⟫_ℝ) • (s • lydmQ m x x) - (2 * ⟪x, v⟫_ℝ) • (s • lydmQ m x w) := by
    ext i; simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : s • (s • lydmQ m x (sigmaEndo m v)) =
      s • ((2 : ℝ) • (⟪w, sigmaEndo m v⟫_ℝ • x - ⟪x, sigmaEndo m v⟫_ℝ • w) -
        s • (v - ⟪e, v⟫_ℝ • e)) :=
    congrArg (s • ·) hsQS
  have hmid : s • lydmQ m x (s • lydmQ m x v) = -(s ^ 2) • v + ⟪lydmB m x, v⟫_ℝ • lydmB m x := by
    rw [hQ_eq, smul_add, h1, hsQx, hsQw, h2, hw_sigv, hx_sigv, hwv, hB, lydmB_def]
    ext i
    simp only [w, s, e, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact smul_right_injective _ (pow_ne_zero 2 hs) (hLHS.trans (hmid.trans hRHS.symm))

/-- Bilinear projection identity `⟪Q(x) u, Q(x) v⟫ = ⟪u, v⟫ - ⟪B(x), u⟫ ⟪B(x), v⟫ / s^2`. -/
theorem inner_lydmQ_lydmQ (m : ℕ) (x u v : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ⟪lydmQ m x u, lydmQ m x v⟫_ℝ =
      ⟪u, v⟫_ℝ - (⟪lydmB m x, u⟫_ℝ * ⟪lydmB m x, v⟫_ℝ) / (1 + ‖x‖ ^ 2) ^ 2 := by
  have h : ⟪lydmQ m x u, lydmQ m x v⟫_ℝ = -⟪u, lydmQ m x (lydmQ m x v)⟫_ℝ := by
    linarith [lydmQ_adjoint m x u (lydmQ m x v)]
  rw [h, lydmQ_sq, inner_neg_right, neg_neg, inner_sub_right, real_inner_smul_right,
    real_inner_comm (lydmB m x) u]
  ring

/-- Operator form of `Q(x)^T Q(x) = I - B(x) B(x)^T / s^2`. -/
theorem lydmQ_adjoint_comp_self (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    (lydmQ m x).toContinuousLinearMap.adjoint ∘L (lydmQ m x).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ _ -
        (1 / (1 + ‖x‖ ^ 2) ^ 2) • (innerSL ℝ (lydmB m x)).smulRight (lydmB m x) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    sub_apply, ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, inner_sub_right, real_inner_smul_right,
    LinearMap.coe_toContinuousLinearMap', inner_lydmQ_lydmQ, real_inner_comm (lydmB m x) u]
  ring

/-- Matrix form of `Q(x)^T Q(x) = I - B(x) B(x)^T / s^2` in the standard orthonormal basis. -/
theorem lydmQ_matrix_transpose_mul_self (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    let b := (EuclideanSpace.basisFun (Fin (2 * m + 1)) ℝ).toBasis
    let Qmat := LinearMap.toMatrix b b (lydmQ m x)
    Qmatᵀ * Qmat =
      1 - (1 / (1 + ‖x‖ ^ 2) ^ 2) • Matrix.of (fun i j ↦ lydmB m x i * lydmB m x j) := by
  intro b Qmat
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Qmat]
  have hentry : ∀ a k : Fin (2 * m + 1),
      LinearMap.toMatrix b b (lydmQ m x) a k =
        ⟪EuclideanSpace.single a (1 : ℝ), lydmQ m x (EuclideanSpace.single k (1 : ℝ))⟫_ℝ := by
    intro a k
    rw [LinearMap.toMatrix_apply, EuclideanSpace.inner_single_left]
    have hbk : b k = EuclideanSpace.single k (1 : ℝ) := by simp [b, EuclideanSpace.basisFun_apply]
    rw [hbk]
    simp [b, EuclideanSpace.basisFun_repr]
  simp_rw [hentry]
  have hsum0 := (EuclideanSpace.basisFun (Fin (2 * m + 1)) ℝ).sum_inner_mul_inner
    (lydmQ m x (EuclideanSpace.single i (1 : ℝ)))
    (lydmQ m x (EuclideanSpace.single j (1 : ℝ)))
  simp only [EuclideanSpace.basisFun_apply] at hsum0
  have hsum : ∑ k : Fin (2 * m + 1),
      ⟪EuclideanSpace.single k (1 : ℝ), lydmQ m x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ *
        ⟪EuclideanSpace.single k (1 : ℝ), lydmQ m x (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      ⟪lydmQ m x (EuclideanSpace.single i (1 : ℝ)),
        lydmQ m x (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
    rw [← hsum0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm (lydmQ m x (EuclideanSpace.single i 1)),
      real_inner_comm (lydmQ m x (EuclideanSpace.single j 1))]
  have hij_inner : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left, single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hBi : ⟪lydmB m x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = lydmB m x i := by
    rw [EuclideanSpace.inner_single_right]; simp
  have hBj : ⟪lydmB m x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = lydmB m x j := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hsum, inner_lydmQ_lydmQ, hij_inner, hBi, hBj]
  ring

/-- The pointwise exterior derivative `∇ ∧ A_{LYDM, 2m+1}` with components
`4 d s^{-2} ⟪e_j, Q(x) e_i⟫` for `i < j`. -/
def lydmCurl (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    EuclideanSpace ℝ (AntisymPair (2 * m + 1)) :=
  WithLp.toLp 2 fun p : AntisymPair (2 * m + 1) ↦
    (4 * ((2 * m + 1 : ℕ) : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) *
      ⟪EuclideanSpace.single p.1.2 (1 : ℝ),
        lydmQ m x (EuclideanSpace.single p.1.1 (1 : ℝ))⟫_ℝ

/-- Component evaluation of `lydmCurl`. -/
@[simp] theorem lydmCurl_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1)))
    (p : AntisymPair (2 * m + 1)) :
    lydmCurl m x p =
      (4 * ((2 * m + 1 : ℕ) : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) *
        ⟪EuclideanSpace.single p.1.2 (1 : ℝ),
          lydmQ m x (EuclideanSpace.single p.1.1 (1 : ℝ))⟫_ℝ := by
  rw [lydmCurl, PiLp.toLp_apply]

private lemma continuous_lydmCurl (m : ℕ) : Continuous (lydmCurl m) := by
  have hcont_s : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ 1 + ‖x‖ ^ 2 :=
    continuous_const.add (continuous_norm.pow 2)
  have heq : lydmCurl m = fun x ↦ WithLp.toLp 2 fun p : AntisymPair (2 * m + 1) ↦
      (4 * ((2 * m + 1 : ℕ) : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) *
        ⟪EuclideanSpace.single p.1.2 (1 : ℝ),
          lydmQ m x (EuclideanSpace.single p.1.1 (1 : ℝ))⟫_ℝ := by
    ext x p; simp
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : AntisymPair (2 * m + 1) ↦ ℝ)).comp
    (continuous_pi fun p ↦ ?_)
  have hQ : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      lydmQ m x (EuclideanSpace.single p.1.1 (1 : ℝ)) := by
    simp only [lydmQ_apply, lydmM_apply]
    have hM1 : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        (EuclideanSpace.single p.1.1 (1 : ℝ) 0) • x :=
      continuous_id.const_smul (EuclideanSpace.single p.1.1 (1 : ℝ) 0)
    have hM2 : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        ⟪x, EuclideanSpace.single p.1.1 (1 : ℝ)⟫_ℝ •
          EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ) :=
      ((continuous_inner (𝕜 := ℝ)).comp (continuous_id.prodMk continuous_const)).smul
        continuous_const
    have hM : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        (EuclideanSpace.single p.1.1 (1 : ℝ) 0) • x -
          ⟪x, EuclideanSpace.single p.1.1 (1 : ℝ)⟫_ℝ •
            EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ) +
          sigmaEndo m (EuclideanSpace.single p.1.1 (1 : ℝ)) :=
      (hM1.sub hM2).add continuous_const
    have hcor : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        (1 / (1 + ‖x‖ ^ 2)) •
          (⟪x, EuclideanSpace.single p.1.1 (1 : ℝ)⟫_ℝ • lydmB m x -
            ⟪lydmB m x, EuclideanSpace.single p.1.1 (1 : ℝ)⟫_ℝ • x) :=
      (continuous_const.div hcont_s fun x ↦ by positivity).smul
        ((((continuous_inner (𝕜 := ℝ)).comp (continuous_id.prodMk continuous_const)).smul
          (continuous_lydmB m)).sub
          (((continuous_inner (𝕜 := ℝ)).comp ((continuous_lydmB m).prodMk continuous_const)).smul
            continuous_id))
    exact hM.sub hcor
  exact (continuous_const.div (hcont_s.pow 2) fun x ↦ pow_ne_zero 2 (by positivity)).mul
    ((continuous_inner (𝕜 := ℝ)).comp (continuous_const.prodMk hQ))

/-- Pointwise norm squared `‖∇ ∧ A_{LYDM, 2m+1}(x)‖^2 = 8 d^2 (d - 1) (1 + |x|^2)^{-4}`. -/
theorem norm_sq_lydmCurl (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ‖lydmCurl m x‖ ^ 2 =
      8 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) - 1) *
        (1 + ‖x‖ ^ 2) ^ (-4 : ℝ) := by
  let dR : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  let s : ℝ := 1 + ‖x‖ ^ 2
  let c : ℝ := 4 * dR / s ^ 2
  let q : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ :=
    fun i j ↦ ⟪EuclideanSpace.single j (1 : ℝ), lydmQ m x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ
  have hskew : ∀ i j : Fin (2 * m + 1), q j i = -q i j := fun i j ↦ by
    simp only [q]
    rw [lydmQ_adjoint, real_inner_comm]
  have hdiag : ∀ i : Fin (2 * m + 1), q i i = 0 := fun i ↦ by linarith [hskew i i]
  have hpair : (2 : ℝ) * ∑ p : AntisymPair (2 * m + 1), q p.1.1 p.1.2 ^ 2 =
      ∑ i : Fin (2 * m + 1), ∑ j : Fin (2 * m + 1), q i j ^ 2 := by
    have huniv : ∑ i : Fin (2 * m + 1), ∑ j : Fin (2 * m + 1), q i j ^ 2 =
        ∑ p : Fin (2 * m + 1) × Fin (2 * m + 1), q p.1 p.2 ^ 2 :=
      (Fintype.sum_prod_type fun p : Fin (2 * m + 1) × Fin (2 * m + 1) ↦ q p.1 p.2 ^ 2).symm
    rw [huniv]
    let ltSet := Finset.univ.filter (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) ↦ p.1 < p.2)
    let gtSet := Finset.univ.filter (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) ↦ p.2 < p.1)
    let eqSet := Finset.univ.filter (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) ↦ p.1 = p.2)
    have hdisj1 : Disjoint ltSet gtSet := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
    have hdisj2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with h | h
      · exact h.ne hp2
      · exact h.ne' hp2
    have hall : ltSet ∪ gtSet ∪ eqSet = Finset.univ := by
      ext p
      simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hdiag_sum : ∑ p ∈ eqSet, q p.1 p.2 ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpeq : p.1 = p.2 := (Finset.mem_filter.1 hp).2
      rw [hpeq, hdiag, sq, mul_zero]
    have hswap : ∑ p ∈ gtSet, q p.1 p.2 ^ 2 = ∑ p ∈ ltSet, q p.1 p.2 ^ 2 := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simpa [ltSet, gtSet] using (Finset.mem_filter.1 hp).2
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro p hp
        exact ⟨(p.2, p.1), by simpa [ltSet, gtSet] using (Finset.mem_filter.1 hp).2, by simp⟩
      · intro p _
        rw [hskew p.1 p.2, neg_sq]
    have hsub : ∑ p : AntisymPair (2 * m + 1), q p.1.1 p.1.2 ^ 2 =
        ∑ p ∈ ltSet, q p.1 p.2 ^ 2 :=
      (Finset.sum_subtype ltSet (fun p ↦ by simp [ltSet]) (fun p ↦ q p.1 p.2 ^ 2)).symm
    rw [← hall, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hdiag_sum, add_zero, hswap,
      hsub]
    ring
  have hnorm_sum : ∑ i : Fin (2 * m + 1), ∑ j : Fin (2 * m + 1), q i j ^ 2 = dR - 1 := by
    have hrow : ∀ i : Fin (2 * m + 1), ∑ j : Fin (2 * m + 1), q i j ^ 2 =
        1 - (lydmB m x i) ^ 2 / s ^ 2 := fun i ↦ by
      have hp : ∑ j : Fin (2 * m + 1), ‖q i j‖ ^ 2 =
          ‖lydmQ m x (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
        simpa [q, EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin (2 * m + 1)) ℝ).sum_sq_norm_inner_right
            (lydmQ m x (EuclideanSpace.single i (1 : ℝ)))
      have hqsq : ∀ j : Fin (2 * m + 1), ‖q i j‖ ^ 2 = q i j ^ 2 :=
        fun j ↦ by simp [Real.norm_eq_abs]
      simp_rw [hqsq] at hp
      have heii : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := by
        rw [EuclideanSpace.inner_single_left, single_apply]; simp
      have hBi : ⟪lydmB m x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = lydmB m x i := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [hp, ← real_inner_self_eq_norm_sq, inner_lydmQ_lydmQ, heii, hBi]
      ring
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_div]
    have hB : ∑ i : Fin (2 * m + 1), lydmB m x i ^ 2 = s ^ 2 := by
      have h := norm_sq_lydmB m x
      conv_lhs at h => rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hs0 : s ≠ 0 := by positivity
    rw [hB, div_self (pow_ne_zero 2 hs0)]
  have hnorm_curl : ‖lydmCurl m x‖ ^ 2 =
      c ^ 2 * ∑ p : AntisymPair (2 * m + 1), q p.1.1 p.1.2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, lydmCurl_apply, ← sq, mul_pow, ← Finset.mul_sum]
    rfl
  have hsum_pair : ∑ p : AntisymPair (2 * m + 1), q p.1.1 p.1.2 ^ 2 = (dR - 1) / 2 := by
    linarith [hpair, hnorm_sum]
  rw [hnorm_curl, hsum_pair]
  have hspos : 0 < s := by positivity
  have hpow : s ^ (-4 : ℝ) = (s ^ 2) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hspos.le]
    norm_num
  rw [hpow, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast]
  dsimp [c, s, dR]
  have hs0 : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma hasWeakExtDeriv_of_differentiable {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DA : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hA : ∀ x, HasFDerivAt A (DA x) x) (hDA_cont : Continuous DA) (hB_cont : Continuous B)
    (hB_eq : ∀ x (p : AntisymPair d),
      B x p = DA x (EuclideanSpace.single p.1.1 1) p.1.2 -
        DA x (EuclideanSpace.single p.1.2 1) p.1.1) :
    HasWeakExtDeriv A B := by
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun x ↦ (hA x).continuousAt
  have hDA_loc : LocallyIntegrableOn (fderiv ℝ A)
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) volume := by
    rw [show fderiv ℝ A = DA from funext fun x ↦ (hA x).fderiv]
    exact hDA_cont.locallyIntegrable.locallyIntegrableOn _
  have hw := TauCeti.hasWeakFDerivOn_of_differentiableOn
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) hDA_loc fun x _ ↦ (hA x).differentiableAt
  have hw' := TauCeti.hasWeakFDerivOn_iff.1 hw
  refine hasWeakExtDeriv_iff.2 ⟨hA_cont.locallyIntegrable, hB_cont.locallyIntegrable,
    fun p φ ↦ ?_⟩
  let i := p.1.1
  let j := p.1.2
  have hi := (hw' (EuclideanSpace.single i 1)).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hj := (hw' (EuclideanSpace.single j 1)).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hli : Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
      (EuclideanSpace.single i 1) • A x) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hA_cont.locallyIntegrable.locallyIntegrableOn _) φ _
  have hlj : Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
      (EuclideanSpace.single j 1) • A x) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hA_cont.locallyIntegrable.locallyIntegrableOn _) φ _
  have hri : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
      fderiv ℝ A x (EuclideanSpace.single i 1)) volume :=
    φ.integrable_smul ((hw' (EuclideanSpace.single i 1)).locallyIntegrableOn_deriv)
  have hrj : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
      fderiv ℝ A x (EuclideanSpace.single j 1)) volume :=
    φ.integrable_smul ((hw' (EuclideanSpace.single j 1)).locallyIntegrableOn_deriv)
  have h1 : ∫ x, A x j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
      (EuclideanSpace.single i 1) =
      -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * DA x (EuclideanSpace.single i 1) j := by
    have he1 : (fun x ↦ A x j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i 1)) =
        fun x ↦ (EuclideanSpace.proj j) (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i 1) • A x) := by funext x; simp [PiLp.proj_apply, mul_comm]
    have he2 : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * DA x (EuclideanSpace.single i 1) j) =
        fun x ↦ (EuclideanSpace.proj j) ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          fderiv ℝ A x (EuclideanSpace.single i 1)) := by
      funext x; simp [PiLp.proj_apply, (hA x).fderiv]
    rw [he1, he2,
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hli,
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hri, hi,
      map_neg]
  have h2 : ∫ x, A x i * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
      (EuclideanSpace.single j 1) =
      -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * DA x (EuclideanSpace.single j 1) i := by
    have he1 : (fun x ↦ A x i * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j 1)) =
        fun x ↦ (EuclideanSpace.proj i) (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single j 1) • A x) := by funext x; simp [PiLp.proj_apply, mul_comm]
    have he2 : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * DA x (EuclideanSpace.single j 1) i) =
        fun x ↦ (EuclideanSpace.proj i) ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          fderiv ℝ A x (EuclideanSpace.single j 1)) := by
      funext x; simp [PiLp.proj_apply, (hA x).fderiv]
    rw [he1, he2,
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hlj,
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hrj, hj,
      map_neg]
  have hli' : Integrable (fun x ↦ A x j *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) volume :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hli).congr
      (.of_forall fun x ↦ by simp [PiLp.proj_apply, mul_comm])
  have hlj' : Integrable (fun x ↦ A x i *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1)) volume :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hlj).congr
      (.of_forall fun x ↦ by simp [PiLp.proj_apply, mul_comm])
  have hri' : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
      DA x (EuclideanSpace.single i 1) j) volume :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hri).congr
      (.of_forall fun x ↦ by simp [PiLp.proj_apply, (hA x).fderiv])
  have hrj' : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
      DA x (EuclideanSpace.single j 1) i) volume :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hrj).congr
      (.of_forall fun x ↦ by simp [PiLp.proj_apply, (hA x).fderiv])
  rw [integral_sub hli' hlj', h1, h2, neg_sub_neg, ← integral_sub hrj' hri']
  rw [show -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B x p =
      ∫ x, -((φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B x p) from (integral_neg _).symm]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [hB_eq x p]
  ring

/-- Weak exterior derivative relation `HasWeakExtDeriv (lydmPotD m) (lydmCurl m)`. -/
theorem hasWeakExtDeriv_lydmPotD (m : ℕ) :
    HasWeakExtDeriv (lydmPotD m) (lydmCurl m) := by
  let dR : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  let w : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℝ := fun x ↦ dR / (1 + ‖x‖ ^ 2) ^ 2
  let dw : EuclideanSpace ℝ (Fin (2 * m + 1)) → EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ] ℝ :=
    fun x ↦ (-4 * dR / (1 + ‖x‖ ^ 2) ^ 3) • innerSL ℝ x
  have hw_fd : ∀ x, HasFDerivAt w (dw x) x := fun x ↦ by
    have hs : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    have hpow := ((hasFDerivAt_id x).norm_sq.const_add (1 : ℝ)).rpow_const (p := (-2 : ℝ))
      (Or.inl hs)
    have hm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        dR * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) (dw x) x := by
      refine (hpow.const_mul dR).congr_fderiv ?_
      ext v
      have hs0 : 0 < 1 + ‖x‖ ^ 2 := by positivity
      have hrp : (1 + ‖x‖ ^ 2) ^ (-2 - 1 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
        rw [show (-2 - 1 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le,
          Real.rpow_natCast]
      simp [dw, hrp]; ring
    refine hm.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    have hy : 0 < 1 + ‖y‖ ^ 2 := by positivity
    simp [w, Real.rpow_neg hy.le, div_eq_mul_inv]
  let DA : EuclideanSpace ℝ (Fin (2 * m + 1)) →
      EuclideanSpace ℝ (Fin (2 * m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) :=
    fun x ↦ w x • lydmB_fderiv m x + (dw x).smulRight (lydmB m x)
  have hA_fd : ∀ x, HasFDerivAt (lydmPotD m) (DA x) x := fun x ↦ by
    have hs := (hw_fd x).smul (hasFDerivAt_lydmB m x)
    refine hs.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    rw [lydmPotD_def]
    rfl
  have hcont_s : Continuous fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ 1 + ‖x‖ ^ 2 :=
    continuous_const.add (continuous_norm.pow 2)
  have hDA_cont : Continuous DA := by
    have hw_cont : Continuous w :=
      continuous_const.div (hcont_s.pow 2) fun x ↦ pow_ne_zero 2 (by positivity)
    have hdw_cont : Continuous dw :=
      (continuous_const.div (hcont_s.pow 3) fun x ↦ pow_ne_zero 3 (by positivity)).smul
        (ContinuousLinearMap.continuous _)
    exact (hw_cont.smul (continuous_lydmB_fderiv m)).add
      (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (2 * m + 1)))
        (EuclideanSpace ℝ (Fin (2 * m + 1)))).continuous.comp hdw_cont).clm_apply
        (continuous_lydmB m))
  refine hasWeakExtDeriv_of_differentiable hA_fd hDA_cont (continuous_lydmCurl m) fun x p ↦ ?_
  have hcomp : ∀ (u v : EuclideanSpace ℝ (Fin (2 * m + 1))),
      ⟪v, DA x u⟫_ℝ - ⟪u, DA x v⟫_ℝ =
        (4 * dR / (1 + ‖x‖ ^ 2) ^ 2) * ⟪v, lydmQ m x u⟫_ℝ := fun u v ↦ by
    have heu : ⟪u, EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)⟫_ℝ = u 0 := by
      rw [EuclideanSpace.inner_single_right]; simp
    have hev : ⟪v, EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)⟫_ℝ = v 0 := by
      rw [EuclideanSpace.inner_single_right]; simp
    have heu' : ⟪EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ), u⟫_ℝ = u 0 := by
      rw [EuclideanSpace.inner_single_left]; simp
    have hev' : ⟪EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ), v⟫_ℝ = v 0 := by
      rw [EuclideanSpace.inner_single_left]; simp
    have huv : ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ := real_inner_comm v u
    have hux : ⟪u, x⟫_ℝ = ⟪x, u⟫_ℝ := real_inner_comm x u
    have hvx : ⟪v, x⟫_ℝ = ⟪x, v⟫_ℝ := real_inner_comm x v
    have hBu : ⟪u, lydmB m x⟫_ℝ = ⟪lydmB m x, u⟫_ℝ := real_inner_comm _ u
    have hBv : ⟪v, lydmB m x⟫_ℝ = ⟪lydmB m x, v⟫_ℝ := real_inner_comm _ v
    have hS : ⟪u, sigmaEndo m v⟫_ℝ = -⟪v, sigmaEndo m u⟫_ℝ := by
      linarith [sigmaEndo_adjoint m u v, real_inner_comm (sigmaEndo m u) v]
    simp only [DA, w, dw, lydmB_fderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      coe_innerSL_apply, ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap',
      smul_eq_mul, inner_add_right, inner_sub_right, real_inner_smul_right, lydmQ_apply,
      lydmM_apply, heu, hev, heu', hev', huv, hux, hvx, hBu, hBv, hS]
    have hs0 : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hej : DA x (EuclideanSpace.single p.1.1 1) p.1.2 =
      ⟪EuclideanSpace.single p.1.2 1, DA x (EuclideanSpace.single p.1.1 1)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]; simp
  have hei : DA x (EuclideanSpace.single p.1.2 1) p.1.1 =
      ⟪EuclideanSpace.single p.1.1 1, DA x (EuclideanSpace.single p.1.2 1)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [hej, hei, hcomp (EuclideanSpace.single p.1.1 1) (EuclideanSpace.single p.1.2 1),
    lydmCurl_apply]

end CurlAndProjection

/-! ### 4. Exact radial Beta integrals for `lydmPotD` and `lydmCurl` -/

section RadialIntegrals

private lemma integrable_one_add_norm_sq_neg_d {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2) ^ (-(d : ℝ))) volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2) ^ (-(d : ℝ))) =
      fun x ↦ ‖x‖ ^ (0 : ℝ) * (1 + ‖x‖ ^ (2 : ℝ)) ^ (-(d : ℝ)) := by funext x; simp
  rw [heq]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  exact TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg hd two_pos (by linarith) (by linarith)

/-- Exact radial Beta integral `∫ (1 + |x|^2)^{-d} dx = |S^d| / 2^d` on `ℝ^d` (`d ≥ 1`). -/
theorem integral_one_add_norm_sq_neg_d {d : ℕ} (hd : 1 ≤ d) :
    ∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖ ^ 2) ^ (-(d : ℝ)) =
      TauCeti.roundSphereVolume d / 2 ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2) ^ (-(d : ℝ))) =
      fun x ↦ ‖x‖ ^ (0 : ℝ) * (1 + ‖x‖ ^ (2 : ℝ)) ^ (-(d : ℝ)) := by funext x; simp
  rw [heq, TauCeti.integral_norm_rpow_mul_one_add_rpow_neg hd two_pos (by linarith) (by linarith),
    add_zero, show (d : ℝ) - (d : ℝ) / 2 = (d : ℝ) / 2 by ring]
  have hbeta := ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self ((d : ℝ) / 2)
  rw [show (2 : ℝ) * ((d : ℝ) / 2) - 1 = (d : ℝ) - 1 by ring] at hbeta
  have hsphere : TauCeti.roundSphereVolume (d - 1) *
      ProbabilityTheory.beta (1 / 2) ((d : ℝ) / 2) = TauCeti.roundSphereVolume d := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
      TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, ProbabilityTheory.beta,
      Real.Gamma_one_half_eq, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel,
      show 1 / 2 + (d : ℝ) / 2 = ((d : ℝ) + 1) / 2 by ring]
    have hG : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi : Real.pi ^ ((d : ℝ) / 2) * √Real.pi = Real.pi ^ (((d : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
    calc
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          (√Real.pi * Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2))
        = (2 * (Real.pi ^ ((d : ℝ) / 2) * √Real.pi) / Real.Gamma (((d : ℝ) + 1) / 2)) *
            (Real.Gamma ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) := by ring
      _ = _ := by rw [hpi, div_self hG, mul_one]
  have hpow : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 ^ d : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one 2, ← Real.rpow_add two_pos, ← Real.rpow_natCast 2 d,
      ← Real.rpow_neg zero_le_two]
    congr 1; ring
  have hbeta_eq : ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2) =
      (2 : ℝ) ^ (-((d : ℝ) - 1)) * ProbabilityTheory.beta (1 / 2) ((d : ℝ) / 2) := by
    rw [hbeta, ← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hbeta_eq]
  calc
    TauCeti.roundSphereVolume (d - 1) * (2 : ℝ)⁻¹ *
        ((2 : ℝ) ^ (-((d : ℝ) - 1)) * ProbabilityTheory.beta (1 / 2) ((d : ℝ) / 2))
      = ((2 : ℝ)⁻¹ * (2 : ℝ) ^ (-((d : ℝ) - 1))) *
          (TauCeti.roundSphereVolume (d - 1) * ProbabilityTheory.beta (1 / 2) ((d : ℝ) / 2)) := by
          ring
    _ = _ := by rw [hpow, hsphere, div_eq_inv_mul]

private lemma norm_lydmPotD_rpow (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ‖lydmPotD m x‖ ^ ((2 * m + 1 : ℕ) : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1) * (1 + ‖x‖ ^ 2) ^ (-((2 * m + 1 : ℕ) : ℝ)) := by
  have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [norm_lydmPotD, Real.div_rpow (by positivity) hs.le, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_neg hs.le, Real.rpow_natCast, div_eq_mul_inv]

/-- `lydmPotD m ∈ L^{2m+1}(ℝ^{2m+1})`. -/
theorem memLp_lydmPotD (m : ℕ) :
    MemLp (lydmPotD m) (ENNReal.ofReal ((2 * m + 1 : ℕ) : ℝ)) volume := by
  have hd_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hcont : Continuous (lydmPotD m) := by
    have heq : lydmPotD m = fun x ↦
        (((2 * m + 1 : ℕ) : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) • lydmB m x := funext (lydmPotD_def m)
    rw [heq]
    refine (continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
      fun x ↦ ?_).smul (continuous_lydmB m)
    have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
    exact pow_ne_zero 2 hs.ne'
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      ‖lydmPotD m x‖ ^ (ENNReal.ofReal ((2 * m + 1 : ℕ) : ℝ)).toReal) := by
    simp_rw [ENNReal.toReal_ofReal hd_pos.le, norm_lydmPotD_rpow]
    exact (integrable_one_add_norm_sq_neg_d (by omega : 1 ≤ 2 * m + 1)).const_mul _
  exact (integrable_norm_rpow_iff hcont.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hd_pos).ne' ENNReal.ofReal_ne_top).mp hint

/-- Exact `L^d` integral of `lydmPotD m` (`d = 2m + 1`). -/
theorem integral_norm_lydmPotD_rpow (m : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin (2 * m + 1)), ‖lydmPotD m x‖ ^ ((2 * m + 1 : ℕ) : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1) * 2 ^ (-((2 * m + 1 : ℕ) : ℝ)) *
        TauCeti.roundSphereVolume (2 * m + 1) := by
  simp_rw [norm_lydmPotD_rpow]
  rw [integral_const_mul, integral_one_add_norm_sq_neg_d (by omega : 1 ≤ 2 * m + 1),
    div_eq_mul_inv, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  ring

/-- Exact `lpNorm` formula `‖A_{LYDM, 2m+1}‖_{L^d}^d = d^d 2^{-d} |S^d|`. -/
theorem lpNorm_lydmPotD_rpow (m : ℕ) :
    lpNorm ((2 * m + 1 : ℕ) : ℝ) (lydmPotD m) ^ ((2 * m + 1 : ℕ) : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1) * 2 ^ (-((2 * m + 1 : ℕ) : ℝ)) *
        TauCeti.roundSphereVolume (2 * m + 1) := by
  rw [lpNorm_rpow_eq_integral (by positivity) (memLp_lydmPotD m).aestronglyMeasurable,
    integral_norm_lydmPotD_rpow]

private lemma norm_lydmCurl_rpow (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ‖lydmCurl m x‖ ^ (((2 * m + 1 : ℕ) : ℝ) / 2) =
      (2 * ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (2 * (((2 * m + 1 : ℕ) : ℝ) - 1))) ^
          (((2 * m + 1 : ℕ) : ℝ) / 2) *
        (1 + ‖x‖ ^ 2) ^ (-((2 * m + 1 : ℕ) : ℝ)) := by
  have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hsub : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
    linarith
  have hsq : ‖lydmCurl m x‖ =
      2 * ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (2 * (((2 * m + 1 : ℕ) : ℝ) - 1)) *
        (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
    have h1 : ‖lydmCurl m x‖ ^ 2 =
        (2 * ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (2 * (((2 * m + 1 : ℕ) : ℝ) - 1)) *
          (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) ^ 2 := by
      rw [norm_sq_lydmCurl, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) 2, ← Real.rpow_mul hs.le,
        show (-2 : ℝ) * (2 : ℕ) = -4 by norm_num]
      ring
    exact sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp h1
  rw [hsq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le]
  congr 2; ring

/-- `lydmCurl m ∈ L^{(2m+1)/2}(ℝ^{2m+1})`. -/
theorem memLp_lydmCurl (m : ℕ) :
    MemLp (lydmCurl m) (ENNReal.ofReal (((2 * m + 1 : ℕ) : ℝ) / 2)) volume := by
  have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) / 2 := by positivity
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      ‖lydmCurl m x‖ ^ (ENNReal.ofReal (((2 * m + 1 : ℕ) : ℝ) / 2)).toReal) := by
    simp_rw [ENNReal.toReal_ofReal hpos.le, norm_lydmCurl_rpow]
    exact (integrable_one_add_norm_sq_neg_d (by omega : 1 ≤ 2 * m + 1)).const_mul _
  exact (integrable_norm_rpow_iff (continuous_lydmCurl m).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mp hint

/-- Exact `L^{d/2}` integral of `lydmCurl m` (`d = 2m + 1`). -/
theorem integral_norm_lydmCurl_rpow (m : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin (2 * m + 1)),
        ‖lydmCurl m x‖ ^ (((2 * m + 1 : ℕ) : ℝ) / 2) =
      (2 * ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (2 * (((2 * m + 1 : ℕ) : ℝ) - 1))) ^
          (((2 * m + 1 : ℕ) : ℝ) / 2) *
        2 ^ (-((2 * m + 1 : ℕ) : ℝ)) * TauCeti.roundSphereVolume (2 * m + 1) := by
  simp_rw [norm_lydmCurl_rpow]
  rw [integral_const_mul, integral_one_add_norm_sq_neg_d (by omega : 1 ≤ 2 * m + 1),
    div_eq_mul_inv, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  ring

/-- Exact `lpNorm` formula `‖∇ ∧ A_{LYDM, 2m+1}‖_{L^{d/2}}^{d/2}`. -/
theorem lpNorm_lydmCurl_rpow (m : ℕ) :
    lpNorm (((2 * m + 1 : ℕ) : ℝ) / 2) (lydmCurl m) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) =
      (2 * ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (2 * (((2 * m + 1 : ℕ) : ℝ) - 1))) ^
          (((2 * m + 1 : ℕ) : ℝ) / 2) *
        2 ^ (-((2 * m + 1 : ℕ) : ℝ)) * TauCeti.roundSphereVolume (2 * m + 1) := by
  rw [lpNorm_rpow_eq_integral (by positivity) (memLp_lydmCurl m).aestronglyMeasurable,
    integral_norm_lydmCurl_rpow]

/-- For `1 ≤ m`, `lydmCurl m` is not almost everywhere zero. -/
theorem lydmCurl_not_ae_zero {m : ℕ} (hm : 1 ≤ m) :
    ¬ (lydmCurl m =ᵐ[volume] 0) := by
  intro hzero
  have hint := lpNorm_lydmCurl_rpow m
  have hlp : lpNorm (((2 * m + 1 : ℕ) : ℝ) / 2) (lydmCurl m) = 0 := by
    rw [lpNorm_congr_ae hzero, lpNorm_zero]
  rw [hlp, Real.zero_rpow (by positivity)] at hint
  have hsub : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
    linarith
  have hpos1 : 0 < 2 * ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (2 * (((2 * m + 1 : ℕ) : ℝ) - 1)) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (by linarith))
  have hpos2 : 0 < TauCeti.roundSphereVolume (2 * m + 1) := TauCeti.roundSphereVolume_pos _
  have hpos3 : 0 < (2 : ℝ) ^ (-((2 * m + 1 : ℕ) : ℝ)) := by positivity
  have hpos_rhs : 0 < (2 * ((2 * m + 1 : ℕ) : ℝ) *
      Real.sqrt (2 * (((2 * m + 1 : ℕ) : ℝ) - 1))) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) *
      2 ^ (-((2 * m + 1 : ℕ) : ℝ)) * TauCeti.roundSphereVolume (2 * m + 1) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hpos1 _) hpos3) hpos2
  linarith

end RadialIntegrals

end Papers.arxiv_2610_15787
