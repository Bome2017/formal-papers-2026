module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schütz, Fabia Bayer, Remco I.
   Leine, "Koopman-based stability analysis of differential-algebraic equations with applications
   to frictional multibody systems", arXiv:2607.17339v1, https://arxiv.org/abs/2607.17339v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2607_17339.FloquetDAE
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Appendix A: Floquet's Theorem and Floquet Form Solutions for LTP DAEs

Formalization of Appendix A (`\label{sec:floquetform}`, Lemmas 1 and 2) and a non-degenerate
`n = 3, r = 2` intended-domain witness of Alexander Schütz, Fabia Bayer, and Remco I. Leine,
*Koopman-based stability analysis of differential-algebraic equations with applications to
frictional multibody systems* (`arXiv:2607.17339`, `main.tex`,
lines 1054–1154).

## Main declarations

* Appendix A (`sec:floquetform`): `psi_add_period`, `daeFundamentalMatrix_add_period`,
  `daeFundamentalMatrix_add_period_zero`, `exists_daeFloquetFactor_of_shift`,
  `exists_daeFloquetFactor`, `daeFloquetPeriodicVec`, `daeFloquetSol`,
  `daeFloquetSol_isLinearDAESol`, `daeFloquetSol_span_admissibleSubspace`,
  `eq_sum_daeFloquetSol_of_distinct_eigenvalues`, `tendsto_daeSol_zero_of_re_lt_zero`.
* Witness (`n = 3, r = 2`): `witnessDAE_A`, `witnessDAE_J`, `witnessDAE_V`, `witnessDAE_Psi`,
  `witnessDAE_Phat`, `witnessDAE_Q`, `witness_floquetDAE`.

## Source correspondence

* Appendix A (`main.tex`, lines 1054–1154): `psi_add_period` to `tendsto_daeSol_zero_of_re_lt_zero`.
-/

public section

open Filter Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2607_17339

section AppendixFloquetForm

private lemma isUnit_inv_matrix {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsUnit M) : IsUnit M⁻¹ :=
  let hd := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hd, Matrix.mul_nonsing_inv M hd⟩, rfl⟩

private lemma inv_mul_self_of_isUnit_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma mul_inv_self_of_isUnit_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma mul_inv_mulVec_of_isUnit_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) (v : n → ℂ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, mul_inv_self_of_isUnit_matrix hM, Matrix.one_mulVec]

variable {n r : ℕ}

/-- First-principles period-shift law `Ψ(t + T) = Ψ(t) * (Ψ 0)⁻¹ * Ψ(T)`
(`main.tex:1067–1070`). -/
theorem psi_add_period {A : Matrix (Fin n) (Fin n) ℂ} {J : ℝ → Matrix (Fin n) (Fin n) ℂ} {T : ℝ}
    (hJper : Function.Periodic J T) {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hVper : Function.Periodic V T) (hVu : ∀ t, IsUnit (V t)) {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hΨu : ∀ t, IsUnit (Ψ t)) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (hcols : ∀ j : Fin r, IsLinearDAESol A J (daeFundaCol V Ψ e j))
    (hspan : ∀ w : ℝ → Fin n → ℂ, IsLinearDAESol A J w →
      ∃ c : Fin r → ℂ, ∀ t : ℝ, w t = ∑ j : Fin r, c j • daeFundaCol V Ψ e j t) :
    ∀ t : ℝ, Ψ (t + T) = Ψ t * (Ψ 0)⁻¹ * Ψ T := by
  have hcol_span (j : Fin r) : ∃ c : Fin r → ℂ,
      ∀ t : ℝ, daeFundaCol V Ψ e j (t + T) = ∑ i : Fin r, c i • daeFundaCol V Ψ e i t :=
    hspan _ (isLinearDAESol_shift hJper (hcols j))
  choose C hC using hcol_span
  let Cmat : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦ C j i
  have hmul (t : ℝ) : Ψ (t + T) = Ψ t * Cmat := by
    refine daeBasisCols_mul_left_cancel (hVu t) e ?_
    rw [← daeBasisCols_def V e t, ← Matrix.mul_assoc]; ext a j
    have hVt : daeBasisCols V e (t + T) = daeBasisCols V e t := by
      simp only [daeBasisCols_def, hVper t]
    have hL : (daeBasisCols V e t * Ψ (t + T)) a j = daeFundaCol V Ψ e j (t + T) a := by
      rw [← hVt, daeFundaCol_apply]
    have hR : ((daeBasisCols V e t * Ψ t) * Cmat) a j =
        ∑ i : Fin r, C j i * daeFundaCol V Ψ e i t a := by
      simp [Matrix.mul_apply, Cmat, mul_comm, daeFundaCol_apply]
    rw [hL, hR, hC j t]; simp [smul_eq_mul]
  have hC0 : Cmat = (Ψ 0)⁻¹ * Ψ T := by
    have h0 := congrArg ((Ψ 0)⁻¹ * ·) (by simpa using hmul 0)
    rwa [← Matrix.mul_assoc, inv_mul_self_of_isUnit_matrix (hΨu 0), Matrix.one_mul, eq_comm] at h0
  intro t; rw [hmul t, hC0, Matrix.mul_assoc]

/-- Period-shift invariance `\eqref{eq:Floquetproof:periodicity}`: `Φ(t + T, T) = Φ(t, 0)`. -/
theorem daeFundamentalMatrix_add_period {A : Matrix (Fin n) (Fin n) ℂ}
    {J : ℝ → Matrix (Fin n) (Fin n) ℂ} {T : ℝ} (hJper : Function.Periodic J T)
    {V : ℝ → Matrix (Fin n) (Fin n) ℂ} (hVper : Function.Periodic V T) (hVu : ∀ t, IsUnit (V t))
    {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (hcols : ∀ j : Fin r, IsLinearDAESol A J (daeFundaCol V Ψ e j))
    (hspan : ∀ w : ℝ → Fin n → ℂ, IsLinearDAESol A J w →
      ∃ c : Fin r → ℂ, ∀ t : ℝ, w t = ∑ j : Fin r, c j • daeFundaCol V Ψ e j t) :
    ∀ t : ℝ, daeFundamentalMatrix V Ψ e (t + T) T = daeFundamentalMatrix V Ψ e t 0 := by
  have hpsi := psi_add_period hJper hVper hVu hΨu e hcols hspan
  have hVT : V T = V 0 := by simpa only [zero_add] using hVper 0
  intro t
  have hpsi_inv : Ψ (t + T) * (Ψ T)⁻¹ = Ψ t * (Ψ 0)⁻¹ := by
    rw [hpsi t, Matrix.mul_assoc, mul_inv_self_of_isUnit_matrix (hΨu T), Matrix.mul_one]
  rw [daeFundamentalMatrix_def, daeFundamentalMatrix_def, hVper t, hVT, hpsi_inv]

/-- Monodromy period-shift `\eqref{eq:FloquetProof:group}`: `Φ(t + T, 0) = Φ(t, 0) * M`. -/
theorem daeFundamentalMatrix_add_period_zero {A : Matrix (Fin n) (Fin n) ℂ}
    {J : ℝ → Matrix (Fin n) (Fin n) ℂ} {T : ℝ} (hJper : Function.Periodic J T)
    {V : ℝ → Matrix (Fin n) (Fin n) ℂ} (hVper : Function.Periodic V T) (hVu : ∀ t, IsUnit (V t))
    {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (hcols : ∀ j : Fin r, IsLinearDAESol A J (daeFundaCol V Ψ e j))
    (hspan : ∀ w : ℝ → Fin n → ℂ, IsLinearDAESol A J w →
      ∃ c : Fin r → ℂ, ∀ t : ℝ, w t = ∑ j : Fin r, c j • daeFundaCol V Ψ e j t) :
    ∀ t : ℝ, daeFundamentalMatrix V Ψ e (t + T) 0 =
      daeFundamentalMatrix V Ψ e t 0 * daeMonodromy V Ψ e T := by
  have hper := daeFundamentalMatrix_add_period hJper hVper hVu hΨu e hcols hspan
  intro t; rw [← daeFundamentalMatrix_mul hVu hΨu e (t + T) T 0, hper t, daeMonodromy_def]

/-- **Lemma 1 (Floquet's theorem for DAEs, `\label{eq:Floquetproof:Floquettheorem}`)**
from `Φ(t + T, 0) = Φ(t, 0) * M` (`main.tex:1059–1115`). -/
theorem exists_daeFloquetFactor_of_shift {V : ℝ → Matrix (Fin n) (Fin n) ℂ} {T : ℝ}
    (hVper : Function.Periodic V T) (hVu : ∀ t, IsUnit (V t))
    {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (hT : T ≠ 0)
    (hshift : ∀ t : ℝ, daeFundamentalMatrix V Ψ e (t + T) 0 =
      daeFundamentalMatrix V Ψ e t 0 * daeMonodromy V Ψ e T) :
    ∃ (Phat : ℝ → Matrix (Fin r) (Fin r) ℂ) (Q : Matrix (Fin r) (Fin r) ℂ),
      Function.Periodic Phat T ∧ Phat 0 = 1 ∧ Phat T = 1 ∧ (∀ t, IsUnit (Phat t)) ∧
        ∀ t, Ψ t * (Ψ 0)⁻¹ = Phat t * NormedSpace.exp ((t : ℂ) • Q) := by
  obtain ⟨L, hL⟩ := Matrix.mem_range_exp_of_isUnit ((hΨu T).mul (isUnit_inv_matrix (hΨu 0)))
  let Q : Matrix (Fin r) (Fin r) ℂ := (T⁻¹ : ℂ) • L
  have hTQ : NormedSpace.exp ((T : ℂ) • Q) = Ψ T * (Ψ 0)⁻¹ := by
    rwa [show (T : ℂ) • Q = L by
      dsimp only [Q]; rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hT), one_smul]]
  let Phat : ℝ → Matrix (Fin r) (Fin r) ℂ :=
    fun t ↦ Ψ t * (Ψ 0)⁻¹ * NormedSpace.exp ((-(t : ℂ)) • Q)
  have hc (s : ℝ) : NormedSpace.exp ((s : ℂ) • Q) * NormedSpace.exp ((-(s : ℂ)) • Q) = 1 := by
    rw [← Matrix.exp_add_of_commute ((s : ℂ) • Q) ((-(s : ℂ)) • Q)
      (((Commute.refl Q).smul_left _).smul_right _), ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hfac (t : ℝ) : Ψ t * (Ψ 0)⁻¹ = Phat t * NormedSpace.exp ((t : ℂ) • Q) := by
    dsimp only [Phat]
    rw [Matrix.mul_assoc, ← Matrix.exp_add_of_commute ((-(t : ℂ)) • Q) ((t : ℂ) • Q)
      (((Commute.refl Q).smul_left _).smul_right _), ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, Matrix.mul_one]
  have hP0 : Phat 0 = 1 := by
    dsimp only [Phat]
    rw [mul_inv_self_of_isUnit_matrix (hΨu 0), Matrix.one_mul, Complex.ofReal_zero, neg_zero,
      zero_smul, NormedSpace.exp_zero]
  have hPT : Phat T = 1 := by dsimp only [Phat]; rw [← hTQ]; exact hc T
  refine ⟨Phat, Q, fun t ↦ ?_, hP0, hPT, fun t ↦
    ((hΨu t).mul (isUnit_inv_matrix (hΨu 0))).mul (Matrix.isUnit_exp _), hfac⟩
  have hsh := hshift t
  rw [daeFundamentalMatrix_def, daeFundamentalMatrix_def, daeMonodromy_eq_conj Ψ e hVper, hVper t,
    conj_fromBlocks_mul e (V t) (V 0) (V 0) (hVu 0)] at hsh
  have hconj := congrArg (fun M ↦ (V t)⁻¹ * M * V 0) hsh
  have hstrip (X : Matrix (Fin r) (Fin r) ℂ) : (V t)⁻¹ * (V t *
      (Matrix.fromBlocks X (0 : Matrix (Fin r) (Fin (n - r)) ℂ) 0 0).reindex e e * (V 0)⁻¹) *
        V 0 = (Matrix.fromBlocks X 0 0 0).reindex e e := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V t)⁻¹ (V t), inv_mul_self_of_isUnit_matrix (hVu t), Matrix.one_mul,
      inv_mul_self_of_isUnit_matrix (hVu 0), Matrix.mul_one]
  rw [hstrip, hstrip] at hconj
  have hblock : Ψ (t + T) * (Ψ 0)⁻¹ = Ψ t * (Ψ 0)⁻¹ * (Ψ T * (Ψ 0)⁻¹) := by
    ext i j
    simpa [Matrix.reindex_apply] using congrFun (congrFun hconj (e (Sum.inl i))) (e (Sum.inl j))
  rw [hfac (t + T), hfac t, ← hTQ] at hblock
  have hexp_add : NormedSpace.exp ((t : ℂ) • Q) * NormedSpace.exp ((T : ℂ) • Q) =
      NormedSpace.exp (((t + T : ℝ) : ℂ) • Q) := by
    rw [← Matrix.exp_add_of_commute ((t : ℂ) • Q) ((T : ℂ) • Q)
      (((Commute.refl Q).smul_left _).smul_right _), ← add_smul, Complex.ofReal_add]
  have hblock' : Phat (t + T) * NormedSpace.exp (((t + T : ℝ) : ℂ) • Q) =
      Phat t * NormedSpace.exp (((t + T : ℝ) : ℂ) • Q) := by
    rw [hblock, Matrix.mul_assoc, hexp_add]
  have hcancel := congrArg (· * NormedSpace.exp ((-((t + T : ℝ) : ℂ)) • Q)) hblock'
  simpa only [Matrix.mul_assoc, hc (t + T), Matrix.mul_one] using hcancel

/-- **Lemma 1 (Floquet's theorem for DAEs, `\label{eq:Floquetproof:Floquettheorem}`)** from DAE
periodicity and spanning hypotheses (`main.tex:1059–1115`). -/
theorem exists_daeFloquetFactor {A : Matrix (Fin n) (Fin n) ℂ}
    {J : ℝ → Matrix (Fin n) (Fin n) ℂ} {T : ℝ} (hT : T ≠ 0) (hJper : Function.Periodic J T)
    {V : ℝ → Matrix (Fin n) (Fin n) ℂ} (hVper : Function.Periodic V T) (hVu : ∀ t, IsUnit (V t))
    {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (hcols : ∀ j : Fin r, IsLinearDAESol A J (daeFundaCol V Ψ e j))
    (hspan : ∀ w : ℝ → Fin n → ℂ, IsLinearDAESol A J w →
      ∃ c : Fin r → ℂ, ∀ t : ℝ, w t = ∑ j : Fin r, c j • daeFundaCol V Ψ e j t) :
    ∃ (Phat : ℝ → Matrix (Fin r) (Fin r) ℂ) (Q : Matrix (Fin r) (Fin r) ℂ),
      Function.Periodic Phat T ∧ Phat 0 = 1 ∧ Phat T = 1 ∧ (∀ t, IsUnit (Phat t)) ∧
        ∀ t, Ψ t * (Ψ 0)⁻¹ = Phat t * NormedSpace.exp ((t : ℂ) • Q) :=
  exists_daeFloquetFactor_of_shift hVper hVu hΨu e hT
    (daeFundamentalMatrix_add_period_zero hJper hVper hVu hΨu e hcols hspan)

/-- Periodic vector `p_l(t) = V(t) [Phat(t) ξ_l; 0]` in Lemma 2 (`main.tex:1148–1150`). -/
def daeFloquetPeriodicVec (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Phat : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (ξ : Fin r → ℂ) (t : ℝ) : Fin n → ℂ :=
  V t *ᵥ ((Sum.elim (Phat t *ᵥ ξ) 0) ∘ e.symm)

/-- Definitional unfolding of `daeFloquetPeriodicVec`. -/
theorem daeFloquetPeriodicVec_def (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Phat : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (ξ : Fin r → ℂ) (t : ℝ) :
    daeFloquetPeriodicVec V Phat e ξ t = V t *ᵥ ((Sum.elim (Phat t *ᵥ ξ) 0) ∘ e.symm) := by rfl

@[simp]
theorem daeFloquetPeriodicVec_eq_basisCols (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Phat : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (ξ : Fin r → ℂ) (t : ℝ) :
    daeFloquetPeriodicVec V Phat e ξ t = daeBasisCols V e t *ᵥ (Phat t *ᵥ ξ) := by
  rw [daeFloquetPeriodicVec_def, daeBasisCols_def]
  exact daeBasisCols_mulVec_eq (V t) e (Phat t *ᵥ ξ)

/-- Floquet form solution `y_l(t) = exp(α_l * t) • p_l(t)` (`\label{lem:floquetform}`). -/
noncomputable def daeFloquetSol (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Phat : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (α : ℂ) (ξ : Fin r → ℂ) (t : ℝ) : Fin n → ℂ :=
  Complex.exp (α * (t : ℂ)) • daeFloquetPeriodicVec V Phat e ξ t

/-- Definitional unfolding of `daeFloquetSol`. -/
theorem daeFloquetSol_def (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Phat : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (α : ℂ) (ξ : Fin r → ℂ) (t : ℝ) : daeFloquetSol V Phat e α ξ t =
      Complex.exp (α * (t : ℂ)) • daeFloquetPeriodicVec V Phat e ξ t := by rfl

/-- `daeFloquetPeriodicVec` is `T`-periodic whenever `V` and `Phat` are `T`-periodic. -/
theorem daeFloquetPeriodicVec_periodic {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ} {T : ℝ} (hVper : Function.Periodic V T)
    (hPper : Function.Periodic Phat T) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (ξ : Fin r → ℂ) :
    Function.Periodic (daeFloquetPeriodicVec V Phat e ξ) T := fun t ↦ by
  simp only [daeFloquetPeriodicVec_def, hVper t, hPper t]

/-- Initial condition `y_l(0) = V(0) [ξ_l; 0]` (`\label{lem:floquetform}`,
`main.tex:1125–1127`). -/
theorem daeFloquetSol_zero (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ} (hP0 : Phat 0 = 1)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (α : ℂ) (ξ : Fin r → ℂ) :
    daeFloquetSol V Phat e α ξ 0 = V 0 *ᵥ ((Sum.elim ξ 0) ∘ e.symm) := by
  simp only [daeFloquetSol_def, daeFloquetPeriodicVec_def, hP0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, Matrix.one_mulVec, one_smul]

/-- If `ξ ≠ 0` and `V(0)` is invertible, then `daeFloquetSol` is nonzero. -/
theorem daeFloquetSol_ne_zero {V : ℝ → Matrix (Fin n) (Fin n) ℂ} (hV0 : IsUnit (V 0))
    {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ} (hP0 : Phat 0 = 1) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (α : ℂ) {ξ : Fin r → ℂ} (hξ : ξ ≠ 0) : daeFloquetSol V Phat e α ξ ≠ 0 := by
  intro h0; have hval := congrFun h0 0
  rw [Pi.zero_apply, daeFloquetSol_zero V hP0 e α ξ, daeBasisCols_mulVec_eq] at hval
  exact hξ (daeBasisCols_mulVec_injective hV0 e (by simpa using hval))

/-- **Lemma 2 (`\label{lem:floquetform}`, `main.tex:1136–1145`)**:
`y_l(t) = Φ(t, 0) *ᵥ y_l(0)`. -/
theorem daeFloquetSol_eq_fundamentalMatrix_mulVec {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hVu : ∀ t, IsUnit (V t)) {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ} {Q : Matrix (Fin r) (Fin r) ℂ} (hP0 : Phat 0 = 1)
    (hfac : ∀ t, Ψ t * (Ψ 0)⁻¹ = Phat t * NormedSpace.exp ((t : ℂ) • Q))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {α : ℂ} {ξ : Fin r → ℂ} (hξ : Q *ᵥ ξ = α • ξ) (t : ℝ) :
    daeFloquetSol V Phat e α ξ t =
      daeFundamentalMatrix V Ψ e t 0 *ᵥ daeFloquetSol V Phat e α ξ 0 := by
  rw [daeFloquetSol_zero V hP0 e α ξ, daeBasisCols_mulVec_eq]
  have h0 : ξ = Ψ 0 *ᵥ ((Ψ 0)⁻¹ *ᵥ ξ) := (mul_inv_mulVec_of_isUnit_matrix (hΨu 0) ξ).symm
  have hstep : Phat t *ᵥ (NormedSpace.exp ((t : ℂ) • Q) *ᵥ ξ) = (Ψ t * (Ψ 0)⁻¹) *ᵥ ξ := by
    rw [Matrix.mulVec_mulVec, ← hfac t]
  calc daeFloquetSol V Phat e α ξ t
      = daeBasisCols V e t *ᵥ (Phat t *ᵥ (Complex.exp (α * (t : ℂ)) • ξ)) := by
          rw [daeFloquetSol_def, daeFloquetPeriodicVec_eq_basisCols, Matrix.mulVec_smul,
            Matrix.mulVec_smul]
    _ = daeBasisCols V e t *ᵥ (Phat t *ᵥ (NormedSpace.exp ((t : ℂ) • Q) *ᵥ ξ)) := by
          rw [exp_smul_mulVec_of_mulVec_eq_smul hξ (t : ℂ)]
    _ = daeBasisCols V e t *ᵥ ((Ψ t * (Ψ 0)⁻¹) *ᵥ ξ) := by rw [hstep]
    _ = daeFundamentalMatrix V Ψ e t 0 *ᵥ (daeBasisCols V e 0 *ᵥ (Ψ 0 *ᵥ ((Ψ 0)⁻¹ *ᵥ ξ))) := by
          rw [← Matrix.mulVec_mulVec]
          exact (daeFundamentalMatrix_mulVec hVu hΨu e ((Ψ 0)⁻¹ *ᵥ ξ) t 0).symm
    _ = daeFundamentalMatrix V Ψ e t 0 *ᵥ ((V 0).submatrix id (e ∘ Sum.inl) *ᵥ ξ) := by
          rw [← h0, daeBasisCols_def]

/-- `daeFloquetSol` is a constant linear combination of `daeFundaCol`. -/
theorem daeFloquetSol_eq_sum_fundaCol {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hVu : ∀ t, IsUnit (V t)) {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ} {Q : Matrix (Fin r) (Fin r) ℂ} (hP0 : Phat 0 = 1)
    (hfac : ∀ t, Ψ t * (Ψ 0)⁻¹ = Phat t * NormedSpace.exp ((t : ℂ) • Q))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {α : ℂ} {ξ : Fin r → ℂ} (hξ : Q *ᵥ ξ = α • ξ) (t : ℝ) :
    daeFloquetSol V Phat e α ξ t = ∑ j : Fin r, ((Ψ 0)⁻¹ *ᵥ ξ) j • daeFundaCol V Ψ e j t := by
  have heq := daeFloquetSol_eq_fundamentalMatrix_mulVec hVu hΨu hP0 hfac e hξ t
  rw [daeFloquetSol_zero V hP0 e α ξ, daeBasisCols_mulVec_eq] at heq
  have h0 : ξ = Ψ 0 *ᵥ ((Ψ 0)⁻¹ *ᵥ ξ) := (mul_inv_mulVec_of_isUnit_matrix (hΨu 0) ξ).symm
  calc daeFloquetSol V Phat e α ξ t
      = daeFundamentalMatrix V Ψ e t 0 *ᵥ (daeBasisCols V e 0 *ᵥ (Ψ 0 *ᵥ ((Ψ 0)⁻¹ *ᵥ ξ))) := by
          rwa [← h0, daeBasisCols_def]
    _ = daeBasisCols V e t *ᵥ (Ψ t *ᵥ ((Ψ 0)⁻¹ *ᵥ ξ)) :=
          daeFundamentalMatrix_mulVec hVu hΨu e ((Ψ 0)⁻¹ *ᵥ ξ) t 0
    _ = ∑ j : Fin r, ((Ψ 0)⁻¹ *ᵥ ξ) j • daeFundaCol V Ψ e j t := by
          rw [Matrix.mulVec_mulVec]; ext i
          simp [Matrix.mulVec, dotProduct, daeFundaCol_apply, mul_comm]

/-- **Lemma 2 (`\label{lem:floquetform}`)**: `daeFloquetSol` solves `A *ᵥ y' = J(t) *ᵥ y`. -/
theorem daeFloquetSol_isLinearDAESol {A : Matrix (Fin n) (Fin n) ℂ}
    {J : ℝ → Matrix (Fin n) (Fin n) ℂ} {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hVu : ∀ t, IsUnit (V t)) {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ} {Q : Matrix (Fin r) (Fin r) ℂ} (hP0 : Phat 0 = 1)
    (hfac : ∀ t, Ψ t * (Ψ 0)⁻¹ = Phat t * NormedSpace.exp ((t : ℂ) • Q))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (hcols : ∀ j : Fin r, IsLinearDAESol A J (daeFundaCol V Ψ e j))
    {α : ℂ} {ξ : Fin r → ℂ} (hξ : Q *ᵥ ξ = α • ξ) :
    IsLinearDAESol A J (daeFloquetSol V Phat e α ξ) := by
  rw [show daeFloquetSol V Phat e α ξ =
      fun t ↦ ∑ j : Fin r, ((Ψ 0)⁻¹ *ᵥ ξ) j • daeFundaCol V Ψ e j t from
    funext (daeFloquetSol_eq_sum_fundaCol hVu hΨu hP0 hfac e hξ)]
  exact isLinearDAESol_finset_sum Finset.univ (fun j _ ↦ hcols j) ((Ψ 0)⁻¹ *ᵥ ξ)

/-- Every `daeFloquetSol V Phat e α ξ t` lies in `admissibleSubspace V e t`. -/
theorem daeFloquetSol_mem_admissibleSubspace (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Phat : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (α : ℂ) (ξ : Fin r → ℂ) (t : ℝ) :
    daeFloquetSol V Phat e α ξ t ∈ admissibleSubspace V e t := by
  rw [daeFloquetSol_def, daeFloquetPeriodicVec_eq_basisCols,
    admissibleSubspace_eq_range_mulVecLin, LinearMap.mem_range]
  exact ⟨Complex.exp (α * (t : ℂ)) • (Phat t *ᵥ ξ),
    by rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]⟩

/-- Applying `daeMonodromy` to `y_l(0)` scales it by `exp(α * T)` (`main.tex:341`). -/
theorem daeMonodromy_mulVec_daeFloquetSol_zero {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hVu : ∀ t, IsUnit (V t)) {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ} {Q : Matrix (Fin r) (Fin r) ℂ}
    {T : ℝ} (hVper : Function.Periodic V T) (hP0 : Phat 0 = 1) (hPT : Phat T = 1)
    (hfac : ∀ t, Ψ t * (Ψ 0)⁻¹ = Phat t * NormedSpace.exp ((t : ℂ) • Q))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {α : ℂ} {ξ : Fin r → ℂ} (hξ : Q *ᵥ ξ = α • ξ) :
    daeMonodromy V Ψ e T *ᵥ daeFloquetSol V Phat e α ξ 0 =
      Complex.exp (α * (T : ℂ)) • daeFloquetSol V Phat e α ξ 0 := by
  rw [daeMonodromy_def, ← daeFloquetSol_eq_fundamentalMatrix_mulVec hVu hΨu hP0 hfac e hξ T,
    daeFloquetSol_def, daeFloquetPeriodicVec_def, hPT,
    show V T = V 0 from by simpa only [zero_add] using hVper 0, Matrix.one_mulVec,
    daeFloquetSol_zero V hP0 e α ξ]

/-- When `ξ ≠ 0` and `Q *ᵥ ξ = α • ξ`, `exp(α * T)` is an eigenvalue of `daeMonodromy`
(`main.tex:341`). -/
theorem exp_mul_mem_spectrum_daeMonodromy {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hVu : ∀ t, IsUnit (V t)) {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ} {Q : Matrix (Fin r) (Fin r) ℂ}
    {T : ℝ} (hVper : Function.Periodic V T) (hP0 : Phat 0 = 1) (hPT : Phat T = 1)
    (hfac : ∀ t, Ψ t * (Ψ 0)⁻¹ = Phat t * NormedSpace.exp ((t : ℂ) • Q))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {α : ℂ} {ξ : Fin r → ℂ}
    (hξ_ne : ξ ≠ 0) (hξ : Q *ᵥ ξ = α • ξ) :
    Complex.exp (α * (T : ℂ)) ∈ spectrum ℂ (daeMonodromy V Ψ e T) := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.toLin'_apply']
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := daeFloquetSol V Phat e α ξ 0)
    ⟨by rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
        exact daeMonodromy_mulVec_daeFloquetSol_zero hVu hΨu hVper hP0 hPT hfac e hξ, ?_⟩
  intro h0; apply daeFloquetSol_ne_zero (hVu 0) hP0 e α hξ_ne; ext t i
  rw [daeFloquetSol_eq_fundamentalMatrix_mulVec hVu hΨu hP0 hfac e hξ t, h0, Matrix.mulVec_zero]
  rfl

/-- Pointwise linear independence of Floquet form solutions (`main.tex:1153`). -/
theorem daeFloquetSol_linearIndependent_at {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hVu : ∀ t, IsUnit (V t)) {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hPu : ∀ t, IsUnit (Phat t)) (Q : Matrix (Fin r) (Fin r) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {α : Fin r → ℂ} (hα : Function.Injective α)
    {ξ : Fin r → (Fin r → ℂ)} (hξ_ne : ∀ l, ξ l ≠ 0) (hξ : ∀ l, Q *ᵥ ξ l = α l • ξ l)
    (t : ℝ) : LinearIndependent ℂ (fun l : Fin r ↦ daeFloquetSol V Phat e (α l) (ξ l) t) := by
  have heig : ∀ l : Fin r, Module.End.HasEigenvector Q.mulVecLin (α l) (ξ l) := fun l ↦
    ⟨by rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, hξ l], hξ_ne l⟩
  have hli_scaled : LinearIndependent ℂ (fun l : Fin r ↦ Complex.exp (α l * (t : ℂ)) • ξ l) :=
    (Module.End.eigenvectors_linearIndependent' Q.mulVecLin α hα ξ heig).units_smul fun l ↦
      Units.mk0 _ (Complex.exp_ne_zero _)
  let Tmap : (Fin r → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    (daeBasisCols V e t).mulVecLin.comp (Phat t).mulVecLin
  have hTinj : Function.Injective Tmap := by
    change Function.Injective (fun x ↦ daeBasisCols V e t *ᵥ (Phat t *ᵥ x))
    simp_rw [daeBasisCols_def]
    exact (daeBasisCols_mulVec_injective (hVu t) e).comp (Matrix.mulVec_injective_of_isUnit (hPu t))
  have hli_map := hli_scaled.map' Tmap (LinearMap.ker_eq_bot.mpr hTinj)
  have heq : (fun l : Fin r ↦ daeFloquetSol V Phat e (α l) (ξ l) t) =
      Tmap ∘ (fun l : Fin r ↦ Complex.exp (α l * (t : ℂ)) • ξ l) := by
    ext l i; simp [Tmap, daeFloquetSol_def, daeFloquetPeriodicVec_eq_basisCols]
  rwa [heq]

/-- When `Q` has `r` distinct eigenvalues, Floquet form solutions span `admissibleSubspace V e t`
(`main.tex:1153`). -/
theorem daeFloquetSol_span_admissibleSubspace {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hVu : ∀ t, IsUnit (V t)) {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hPu : ∀ t, IsUnit (Phat t)) (Q : Matrix (Fin r) (Fin r) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {α : Fin r → ℂ} (hα : Function.Injective α)
    {ξ : Fin r → (Fin r → ℂ)} (hξ_ne : ∀ l, ξ l ≠ 0) (hξ : ∀ l, Q *ᵥ ξ l = α l • ξ l)
    (t : ℝ) : Submodule.span ℂ
      (Set.range (fun l : Fin r ↦ daeFloquetSol V Phat e (α l) (ξ l) t)) =
      admissibleSubspace V e t := by
  have hsub : Submodule.span ℂ
      (Set.range (fun l : Fin r ↦ daeFloquetSol V Phat e (α l) (ξ l) t)) ≤
      admissibleSubspace V e t :=
    Submodule.span_le.mpr fun _ ⟨l, hl⟩ ↦ hl ▸ daeFloquetSol_mem_admissibleSubspace V Phat e _ _ t
  have hli := daeFloquetSol_linearIndependent_at hVu hPu Q e hα hξ_ne hξ t
  exact Submodule.eq_of_le_of_finrank_eq hsub
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_admissibleSubspace hVu e t])

/-- Functional linear independence of the `r` Floquet form solution curves (`main.tex:1153`). -/
theorem daeFloquetSol_linearIndependent {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hVu : ∀ t, IsUnit (V t)) {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hPu : ∀ t, IsUnit (Phat t)) (Q : Matrix (Fin r) (Fin r) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {α : Fin r → ℂ} (hα : Function.Injective α)
    {ξ : Fin r → (Fin r → ℂ)} (hξ_ne : ∀ l, ξ l ≠ 0) (hξ : ∀ l, Q *ᵥ ξ l = α l • ξ l) :
    LinearIndependent ℂ (fun l : Fin r ↦ daeFloquetSol V Phat e (α l) (ξ l)) :=
  (daeFloquetSol_linearIndependent_at hVu hPu Q e hα hξ_ne hξ 0).of_comp
    { toFun := fun f ↦ f 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Every DAE solution is a constant linear combination of Floquet forms (`main.tex:1153`). -/
theorem eq_sum_daeFloquetSol_of_distinct_eigenvalues {A : Matrix (Fin n) (Fin n) ℂ}
    {J : ℝ → Matrix (Fin n) (Fin n) ℂ} {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ} {Q : Matrix (Fin r) (Fin r) ℂ}
    (hfac : ∀ t, Ψ t * (Ψ 0)⁻¹ = Phat t * NormedSpace.exp ((t : ℂ) • Q))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (hspan : ∀ w : ℝ → Fin n → ℂ, IsLinearDAESol A J w →
      ∃ c : Fin r → ℂ, ∀ t : ℝ, w t = ∑ j : Fin r, c j • daeFundaCol V Ψ e j t)
    {α : Fin r → ℂ} (hα : Function.Injective α) {ξ : Fin r → (Fin r → ℂ)}
    (hξ_ne : ∀ l, ξ l ≠ 0) (hξ : ∀ l, Q *ᵥ ξ l = α l • ξ l)
    {w : ℝ → Fin n → ℂ} (hw : IsLinearDAESol A J w) :
    ∃ d : Fin r → ℂ, ∀ t : ℝ, w t = ∑ l : Fin r, d l • daeFloquetSol V Phat e (α l) (ξ l) t := by
  obtain ⟨c, hc⟩ := hspan w hw
  have heig : ∀ l : Fin r, Module.End.HasEigenvector Q.mulVecLin (α l) (ξ l) := fun l ↦
    ⟨by rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, hξ l], hξ_ne l⟩
  have htop : Submodule.span ℂ (Set.range ξ) = ⊤ :=
    (Module.End.eigenvectors_linearIndependent' Q.mulVecLin α hα ξ heig
      ).span_eq_top_of_card_eq_finrank' (by simp)
  have hmem : Ψ 0 *ᵥ c ∈ Submodule.span ℂ (Set.range ξ) := htop ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨d, hd⟩ := hmem
  refine ⟨d, fun t ↦ ?_⟩; rw [hc t]
  have hcol : ∑ j : Fin r, c j • daeFundaCol V Ψ e j t =
      daeBasisCols V e t *ᵥ ((Ψ t * (Ψ 0)⁻¹) *ᵥ (Ψ 0 *ᵥ c)) := by
    have hinv : (Ψ t * (Ψ 0)⁻¹) *ᵥ (Ψ 0 *ᵥ c) = Ψ t *ᵥ c := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, inv_mul_self_of_isUnit_matrix (hΨu 0),
        Matrix.mul_one]
    rw [hinv, Matrix.mulVec_mulVec]
    ext i; simp [Matrix.mulVec, dotProduct, daeFundaCol_apply, mul_comm]
  rw [hcol, ← hd, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfac_mv : (Ψ t * (Ψ 0)⁻¹) *ᵥ ξ l =
      Complex.exp (α l * (t : ℂ)) • (Phat t *ᵥ ξ l) := by
    rw [hfac t, ← Matrix.mulVec_mulVec, exp_smul_mulVec_of_mulVec_eq_smul (hξ l) (t : ℂ),
      Matrix.mulVec_smul]
  rw [Matrix.mulVec_smul, hfac_mv, Matrix.mulVec_smul, Matrix.mulVec_smul,
    ← daeFloquetPeriodicVec_eq_basisCols, daeFloquetSol_def]

/-- Asymptotic decay of DAE solutions (`main.tex:288, 340–341, 1153`). -/
theorem tendsto_daeSol_zero_of_re_lt_zero {A : Matrix (Fin n) (Fin n) ℂ}
    {J : ℝ → Matrix (Fin n) (Fin n) ℂ} {T : ℝ} (hT : 0 < T)
    {V : ℝ → Matrix (Fin n) (Fin n) ℂ} (hVcont : Continuous V) (hVper : Function.Periodic V T)
    {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨu : ∀ t, IsUnit (Ψ t))
    {Phat : ℝ → Matrix (Fin r) (Fin r) ℂ} (hPcont : Continuous Phat)
    (hPper : Function.Periodic Phat T) {Q : Matrix (Fin r) (Fin r) ℂ}
    (hfac : ∀ t, Ψ t * (Ψ 0)⁻¹ = Phat t * NormedSpace.exp ((t : ℂ) • Q))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (hspan : ∀ w : ℝ → Fin n → ℂ, IsLinearDAESol A J w →
      ∃ c : Fin r → ℂ, ∀ t : ℝ, w t = ∑ j : Fin r, c j • daeFundaCol V Ψ e j t)
    {α : Fin r → ℂ} (hα : Function.Injective α) {ξ : Fin r → (Fin r → ℂ)}
    (hξ_ne : ∀ l, ξ l ≠ 0) (hξ : ∀ l, Q *ᵥ ξ l = α l • ξ l) (hre : ∀ l, (α l).re < 0)
    {w : ℝ → Fin n → ℂ} (hw : IsLinearDAESol A J w) : Tendsto w atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := eq_sum_daeFloquetSol_of_distinct_eigenvalues hΨu hfac e hspan hα
    hξ_ne hξ hw
  rw [show w = fun t ↦ ∑ l : Fin r, d l • daeFloquetSol V Phat e (α l) (ξ l) t from funext hd]
  have hp_cont (l : Fin r) : Continuous (daeFloquetPeriodicVec V Phat e (ξ l)) := by
    change Continuous fun t i ↦ ∑ j : Fin n, V t i j * ((Sum.elim (Phat t *ᵥ ξ l) 0) (e.symm j))
    refine continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hVcont)).mul ?_
    rcases hx : e.symm j with a | _
    · simp only [Sum.elim_inl]
      exact continuous_finsetSum Finset.univ fun m _ ↦
        ((continuous_apply m).comp ((continuous_apply a).comp hPcont)).mul continuous_const
    · simp only [Sum.elim_inr]
      exact continuous_const
  simpa [daeFloquetSol_def] using tendsto_finsetSum Finset.univ fun l _ ↦
    tendsto_exp_periodic_smul_zero hT (hre l) (hp_cont l)
      (daeFloquetPeriodicVec_periodic hVper hPper e (ξ l)) (d l)

end AppendixFloquetForm

/-! ## Non-Degenerate Intended-Domain Witness (`n = 3, r = 2`) -/

section Witness

/-- Singular `3 × 3` matrix `diag(1, 1, 0)` for the `n = 3, r = 2` LTP DAE witness. -/
def witnessDAE_A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, 0]

/-- Definitional unfolding of `witnessDAE_A`. -/
theorem witnessDAE_A_def : witnessDAE_A = Matrix.diagonal ![1, 1, 0] := by rfl

@[simp]
theorem witnessDAE_A_apply (i j : Fin 3) :
    witnessDAE_A i j = Matrix.diagonal ![(1 : ℂ), 1, 0] i j := by rfl

/-- `2π`-periodic coefficient matrix `J(t)` coupling the `2 × 2` core to `x₂ = cos(t) * x₀`. -/
noncomputable def witnessDAE_J (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![-1, (Real.cos t : ℂ) - (Real.sin t : ℂ), 0],
    ![0, -2, 0], ![(Real.cos t : ℂ), 0, -1]]

/-- Definitional unfolding of `witnessDAE_J`. -/
theorem witnessDAE_J_def (t : ℝ) :
    witnessDAE_J t = Matrix.of ![![-1, (Real.cos t : ℂ) - (Real.sin t : ℂ), 0],
      ![0, -2, 0], ![(Real.cos t : ℂ), 0, -1]] := by rfl

/-- `2π`-periodic invertible basis matrix `V(t)` spanning `𝒜(t) = {x | x₂ = cos(t) x₀}`. -/
noncomputable def witnessDAE_V (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![(Real.cos t : ℂ), 0, 1]]

/-- Definitional unfolding of `witnessDAE_V`. -/
theorem witnessDAE_V_def (t : ℝ) :
    witnessDAE_V t = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![(Real.cos t : ℂ), 0, 1]] := by rfl

/-- Explicit `2 × 2` non-diagonal invertible fundamental matrix `Ψ(t)` of the reduced system. -/
noncomputable def witnessDAE_Psi (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.exp (-(t : ℂ)), (Real.sin t : ℂ) * Complex.exp (-2 * (t : ℂ))],
    ![0, Complex.exp (-2 * (t : ℂ))]]

/-- Definitional unfolding of `witnessDAE_Psi`. -/
theorem witnessDAE_Psi_def (t : ℝ) :
    witnessDAE_Psi t = Matrix.of ![![Complex.exp (-(t : ℂ)),
      (Real.sin t : ℂ) * Complex.exp (-2 * (t : ℂ))], ![0, Complex.exp (-2 * (t : ℂ))]] := by rfl

/-- `2π`-periodic Floquet factor `Phat(t)` for `witnessDAE_Psi`. -/
noncomputable def witnessDAE_Phat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, (Real.sin t : ℂ)], ![0, 1]]

/-- Definitional unfolding of `witnessDAE_Phat`. -/
theorem witnessDAE_Phat_def (t : ℝ) :
    witnessDAE_Phat t = Matrix.of ![![1, (Real.sin t : ℂ)], ![0, 1]] := by rfl

/-- Constant Floquet exponent matrix `Q = diag(-1, -2)` for `witnessDAE_Psi`. -/
def witnessDAE_Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, -2]

/-- Definitional unfolding of `witnessDAE_Q`. -/
theorem witnessDAE_Q_def : witnessDAE_Q = Matrix.diagonal ![-1, -2] := by rfl

private lemma finSum21_inl0 :
    (finSumFinEquiv : Fin 2 ⊕ Fin (3 - 2) ≃ Fin 3) (Sum.inl 0) = 0 := rfl

private lemma finSum21_inl1 :
    (finSumFinEquiv : Fin 2 ⊕ Fin (3 - 2) ≃ Fin 3) (Sum.inl 1) = 1 := rfl

private lemma isUnit_witnessDAE_V (t : ℝ) : IsUnit (witnessDAE_V t) := by
  let Vinv : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-(Real.cos t : ℂ), 0, 1]]
  refine ⟨⟨witnessDAE_V t, Vinv, ?_, ?_⟩, rfl⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        · dsimp only [witnessDAE_V, Vinv]; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp

private lemma isUnit_witnessDAE_Psi (t : ℝ) : IsUnit (witnessDAE_Psi t) := by
  let Psinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of
    ![![Complex.exp (t : ℂ), -(Real.sin t : ℂ) * Complex.exp (t : ℂ)],
      ![0, Complex.exp (2 * (t : ℂ))]]
  have he1 : Complex.exp (-(t : ℂ)) * Complex.exp (t : ℂ) = 1 := by
    rw [← Complex.exp_add]; simp
  have he1' : Complex.exp (t : ℂ) * Complex.exp (-(t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have he2 : Complex.exp (-2 * (t : ℂ)) * Complex.exp (2 * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have he2' : Complex.exp (2 * (t : ℂ)) * Complex.exp (-2 * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  refine ⟨⟨witnessDAE_Psi t, Psinv, ?_, ?_⟩, rfl⟩
  · ext i j
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
      rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl <;>
      (dsimp only [witnessDAE_Psi, Psinv]
       rw [Matrix.mul_apply, Fin.sum_univ_two]
       simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_fin_one])
    · rw [Matrix.one_apply_eq]; simpa using he1
    · rw [Matrix.one_apply_ne (by decide)]
      calc Complex.exp (-(t : ℂ)) * (-(Real.sin t : ℂ) * Complex.exp (t : ℂ)) +
            (Real.sin t : ℂ) * Complex.exp (-2 * (t : ℂ)) * Complex.exp (2 * (t : ℂ))
          = -(Real.sin t : ℂ) * (Complex.exp (-(t : ℂ)) * Complex.exp (t : ℂ)) +
              (Real.sin t : ℂ) *
                (Complex.exp (-2 * (t : ℂ)) * Complex.exp (2 * (t : ℂ))) := by ring
        _ = 0 := by rw [he1, he2]; ring
    · rw [Matrix.one_apply_ne (by decide)]; ring
    · rw [Matrix.one_apply_eq]; simpa using he2
  · ext i j
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
      rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl <;>
      (dsimp only [witnessDAE_Psi, Psinv]
       rw [Matrix.mul_apply, Fin.sum_univ_two]
       simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_fin_one])
    · rw [Matrix.one_apply_eq]; simpa using he1'
    · rw [Matrix.one_apply_ne (by decide)]; ring
    · rw [Matrix.one_apply_ne (by decide)]; ring
    · rw [Matrix.one_apply_eq]; simpa using he2'

private lemma hasDerivAt_cexp_mul (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (a * (s : ℂ))) (a * Complex.exp (a * (t : ℂ))) t :=
  ((Complex.ofRealCLM.hasDerivAt.const_mul a).cexp).congr_deriv (by simp; ring)

private lemma witness_sol_unique_aux {w : ℝ → Fin 3 → ℂ}
    (hw : IsLinearDAESol witnessDAE_A witnessDAE_J w) :
    ∀ t : ℝ, w t = w 0 0 • daeFundaCol witnessDAE_V witnessDAE_Psi
      (finSumFinEquiv : Fin 2 ⊕ Fin (3 - 2) ≃ Fin 3) 0 t +
      w 0 1 • daeFundaCol witnessDAE_V witnessDAE_Psi
      (finSumFinEquiv : Fin 2 ⊕ Fin (3 - 2) ≃ Fin 3) 1 t := by
  rw [isLinearDAESol_iff] at hw
  have hw0 (t : ℝ) :
      HasDerivAt (fun s ↦ w s 0) (-w t 0 + ((Real.cos t : ℂ) - (Real.sin t : ℂ)) * w t 1) t := by
    obtain ⟨dw, hdw, heq⟩ := hw t
    have h0 : dw 0 = -w t 0 + ((Real.cos t : ℂ) - (Real.sin t : ℂ)) * w t 1 := by
      simpa [witnessDAE_A_def, witnessDAE_J_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using congrFun heq 0
    rw [← h0]; exact (hasDerivAt_pi.mp hdw) 0
  have hw1 (t : ℝ) : HasDerivAt (fun s ↦ w s 1) (-2 * w t 1) t := by
    obtain ⟨dw, hdw, heq⟩ := hw t
    have h1 : dw 1 = -2 * w t 1 := by
      simpa [witnessDAE_A_def, witnessDAE_J_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using congrFun heq 1
    rw [← h1]; exact (hasDerivAt_pi.mp hdw) 1
  have hw2 (t : ℝ) : w t 2 = (Real.cos t : ℂ) * w t 0 := by
    obtain ⟨dw, _, heq⟩ := hw t
    have h2 : (0 : ℂ) = (Real.cos t : ℂ) * w t 0 - w t 2 := by
      simpa [witnessDAE_A_def, witnessDAE_J_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        sub_eq_add_neg] using congrFun heq 2
    exact (sub_eq_zero.mp h2.symm).symm
  have hw1_eq (t : ℝ) : w t 1 = w 0 1 * Complex.exp (-2 * (t : ℂ)) := by
    have hp (s : ℝ) : HasDerivAt (fun u ↦ w u 1 * Complex.exp (2 * (u : ℂ))) 0 s :=
      ((hw1 s).mul (hasDerivAt_cexp_mul 2 s)).congr_deriv (by ring)
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hp s).differentiableAt)
      (fun s ↦ (hp s).deriv) t 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hc
    simpa [mul_assoc, ← Complex.exp_add] using congrArg (· * Complex.exp (-2 * (t : ℂ))) hc
  have hw0_eq (t : ℝ) : w t 0 = w 0 0 * Complex.exp (-(t : ℂ)) +
      w 0 1 * ((Real.sin t : ℂ) * Complex.exp (-2 * (t : ℂ))) := by
    have hp (s : ℝ) :
        HasDerivAt (fun u ↦ (w u 0 - (Real.sin u : ℂ) * w u 1) * Complex.exp (u : ℂ)) 0 s :=
      (((hw0 s).sub ((Real.hasDerivAt_sin s).ofReal_comp.mul (hw1 s))).mul
        (by simpa using hasDerivAt_cexp_mul 1 s)).congr_deriv
        (by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hp s).differentiableAt)
      (fun s ↦ (hp s).deriv) t 0
    simp only [Real.sin_zero, Complex.ofReal_zero, zero_mul, sub_zero, Complex.exp_zero,
      mul_one] at hc
    have hmul : w t 0 - (Real.sin t : ℂ) * w t 1 = w 0 0 * Complex.exp (-(t : ℂ)) := by
      simpa [mul_assoc, ← Complex.exp_add] using congrArg (· * Complex.exp (-(t : ℂ))) hc
    rw [hw1_eq t] at hmul; linear_combination hmul
  have hfs0 : (finSumFinEquiv : Fin 2 ⊕ Fin (3 - 2) ≃ Fin 3) (Sum.inl 0) = 0 := rfl
  have hfs1 : (finSumFinEquiv : Fin 2 ⊕ Fin (3 - 2) ≃ Fin 3) (Sum.inl 1) = 1 := rfl
  intro t; ext i
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, daeFundaCol_apply, daeBasisCols_apply,
      Matrix.mul_apply, Fin.sum_univ_two, hfs0, hfs1, witnessDAE_V_def, witnessDAE_Psi_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hw0_eq t]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, daeFundaCol_apply, daeBasisCols_apply,
      Matrix.mul_apply, Fin.sum_univ_two, hfs0, hfs1, witnessDAE_V_def, witnessDAE_Psi_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hw1_eq t]
    ring
  · simp [daeBasisCols_apply, Matrix.mul_apply, Fin.sum_univ_two, hfs0, hfs1, witnessDAE_V_def,
      witnessDAE_Psi_def, hw2 t, hw0_eq t]
    ring

/-- Concrete non-degenerate `n = 3, r = 2` LTP DAE witness verifying all DAE Floquet properties,
monodromy spectrum, fundamental solution spanning, Floquet factorization
`(witnessDAE_Phat, witnessDAE_Q)`, and 2 spanning Floquet form solutions. -/
theorem witness_floquetDAE (t t₀ : ℝ) :
    let e : Fin 2 ⊕ Fin (3 - 2) ≃ Fin 3 := finSumFinEquiv
    Function.Periodic witnessDAE_J (2 * Real.pi) ∧ Continuous witnessDAE_J ∧
      Function.Periodic witnessDAE_V (2 * Real.pi) ∧ (∀ s, IsUnit (witnessDAE_V s)) ∧
      (∀ s, IsUnit (witnessDAE_Psi s)) ∧
      Module.finrank ℂ (admissibleSubspace witnessDAE_V e t) = 2 ∧
      ¬ IsUnit (daeFundamentalMatrix witnessDAE_V witnessDAE_Psi e t t₀) ∧
      (daeMonodromy witnessDAE_V witnessDAE_Psi e (2 * Real.pi)).charpoly =
        (Polynomial.X - Polynomial.C (Complex.exp (-(2 * Real.pi : ℂ)))) *
          (Polynomial.X - Polynomial.C (Complex.exp (-2 * (2 * Real.pi : ℂ)))) *
          Polynomial.X ∧
      Polynomial.rootMultiplicity 0
        (daeMonodromy witnessDAE_V witnessDAE_Psi e (2 * Real.pi)).charpoly = 1 ∧
      Tendsto (fun k : ℕ ↦ (daeMonodromy witnessDAE_V witnessDAE_Psi e (2 * Real.pi)) ^ k)
        atTop (𝓝 0) ∧
      (∀ j : Fin 2, IsLinearDAESol witnessDAE_A witnessDAE_J
        (daeFundaCol witnessDAE_V witnessDAE_Psi e j)) ∧
      (∀ w : ℝ → Fin 3 → ℂ, IsLinearDAESol witnessDAE_A witnessDAE_J w →
        ∃ c : Fin 2 → ℂ, ∀ s : ℝ,
          w s = ∑ j : Fin 2, c j • daeFundaCol witnessDAE_V witnessDAE_Psi e j s) ∧
      (Function.Periodic witnessDAE_Phat (2 * Real.pi) ∧ witnessDAE_Phat 0 = 1 ∧
        witnessDAE_Phat (2 * Real.pi) = 1 ∧
        ∀ s, witnessDAE_Psi s * (witnessDAE_Psi 0)⁻¹ =
          witnessDAE_Phat s * NormedSpace.exp ((s : ℂ) • witnessDAE_Q)) ∧
      Submodule.span ℂ (Set.range (fun l : Fin 2 ↦
        daeFloquetSol witnessDAE_V witnessDAE_Phat e (![-1, -2] l)
          (Pi.single l (1 : ℂ)) t)) =
        admissibleSubspace witnessDAE_V e t := by
  intro e
  have hJper : Function.Periodic witnessDAE_J (2 * Real.pi) := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessDAE_J_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hcos_c : Continuous (fun s : ℝ ↦ (Real.cos s : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_cos
  have hsin_c : Continuous (fun s : ℝ ↦ (Real.sin s : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sin
  have hJcont : Continuous witnessDAE_J := continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact hcos_c |
      exact hcos_c.sub hsin_c
  have hVper : Function.Periodic witnessDAE_V (2 * Real.pi) := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDAE_V_def, Real.cos_add_two_pi]
  have hPper : Function.Periodic witnessDAE_Phat (2 * Real.pi) := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDAE_Phat_def, Real.sin_add_two_pi]
  have hP0 : witnessDAE_Phat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDAE_Phat_def]
  have hPT : witnessDAE_Phat (2 * Real.pi) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDAE_Phat_def, Real.sin_two_pi]
  have hPsi0 : witnessDAE_Psi 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDAE_Psi_def]
  have hPunit (s : ℝ) : IsUnit (witnessDAE_Phat s) := by
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -(Real.sin s : ℂ)], ![0, 1]]
    refine ⟨⟨witnessDAE_Phat s, Pinv, ?_, ?_⟩, rfl⟩ <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          · dsimp only [witnessDAE_Phat, Pinv]; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp
  have hfac (s : ℝ) : witnessDAE_Psi s * (witnessDAE_Psi 0)⁻¹ =
      witnessDAE_Phat s * NormedSpace.exp ((s : ℂ) • witnessDAE_Q) := by
    rw [hPsi0, inv_one, Matrix.mul_one]
    have hdiag : (s : ℂ) • witnessDAE_Q = Matrix.diagonal ![-(s : ℂ), -2 * (s : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDAE_Q_def]; ring
    rw [hdiag, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      · dsimp only [witnessDAE_Psi, witnessDAE_Phat]
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [Complex.exp_eq_exp_ℂ]
  have hM₀_cp : (witnessDAE_Psi (2 * Real.pi) * (witnessDAE_Psi 0)⁻¹).charpoly =
      (Polynomial.X - Polynomial.C (Complex.exp (-(2 * Real.pi : ℂ)))) *
        (Polynomial.X - Polynomial.C (Complex.exp (-2 * (2 * Real.pi : ℂ)))) := by
    rw [hPsi0, inv_one, Matrix.mul_one]
    have hdiag : witnessDAE_Psi (2 * Real.pi) = Matrix.diagonal
        ![Complex.exp (-(2 * Real.pi : ℂ)), Complex.exp (-2 * (2 * Real.pi : ℂ))] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDAE_Psi_def, Real.sin_two_pi]
    rw [hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_two]; simp
  have hcp : (daeMonodromy witnessDAE_V witnessDAE_Psi e (2 * Real.pi)).charpoly =
      (Polynomial.X - Polynomial.C (Complex.exp (-(2 * Real.pi : ℂ)))) *
        (Polynomial.X - Polynomial.C (Complex.exp (-2 * (2 * Real.pi : ℂ)))) *
        Polynomial.X := by
    rw [charpoly_daeMonodromy (isUnit_witnessDAE_V 0) witnessDAE_Psi e hVper, hM₀_cp]; simp
  have hspec_lt : ∀ μ ∈ spectrum ℂ (witnessDAE_Psi (2 * Real.pi) * (witnessDAE_Psi 0)⁻¹),
      ‖μ‖ < 1 := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hM₀_cp, Polynomial.IsRoot.def,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
    rcases hμ with rfl | rfl <;> rw [Complex.norm_exp] <;> norm_num <;> linarith [Real.pi_pos]
  have hfs0 : e (Sum.inl 0) = 0 := rfl
  have hfs1 : e (Sum.inl 1) = 1 := rfl
  have hcol0 : daeFundaCol witnessDAE_V witnessDAE_Psi e 0 = fun s : ℝ ↦
      ![Complex.exp (-(s : ℂ)), 0, (Real.cos s : ℂ) * Complex.exp (-(s : ℂ))] := by
    ext s i; fin_cases i <;>
      simp [daeFundaCol_apply, daeBasisCols_apply, witnessDAE_V, witnessDAE_Psi,
        Matrix.mul_apply, Fin.sum_univ_two, hfs0, hfs1]
  have hcol1 : daeFundaCol witnessDAE_V witnessDAE_Psi e 1 = fun s : ℝ ↦
      ![(Real.sin s : ℂ) * Complex.exp (-2 * (s : ℂ)), Complex.exp (-2 * (s : ℂ)),
        (Real.cos s : ℂ) * ((Real.sin s : ℂ) * Complex.exp (-2 * (s : ℂ)))] := by
    ext s i; fin_cases i <;>
      simp [daeFundaCol_apply, daeBasisCols_apply, witnessDAE_V, witnessDAE_Psi,
        Matrix.mul_apply, Fin.sum_univ_two, hfs0, hfs1]
  have hcols (j : Fin 2) : IsLinearDAESol witnessDAE_A witnessDAE_J
      (daeFundaCol witnessDAE_V witnessDAE_Psi e j) := by
    rw [isLinearDAESol_iff]
    intro s
    have hcos : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) (-(Real.sin s : ℂ)) s :=
      (Real.hasDerivAt_cos s).ofReal_comp.congr_deriv (by simp)
    have hsin : HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ)) (Real.cos s : ℂ) s :=
      (Real.hasDerivAt_sin s).ofReal_comp
    have he1 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u : ℂ))) (-Complex.exp (-(s : ℂ))) s := by
      simpa using hasDerivAt_cexp_mul (-1) s
    have he2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-2 * (u : ℂ)))
        (-2 * Complex.exp (-2 * (s : ℂ))) s := hasDerivAt_cexp_mul (-2) s
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl
    · rw [hcol0]
      refine ⟨![-Complex.exp (-(s : ℂ)), 0,
          -(Real.sin s : ℂ) * Complex.exp (-(s : ℂ)) -
            (Real.cos s : ℂ) * Complex.exp (-(s : ℂ))], hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
      · rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
        · exact he1
        · exact hasDerivAt_const s (0 : ℂ)
        · exact (hcos.mul he1).congr_deriv (by simp; ring)
      · ext i
        rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
          simp [witnessDAE_A_def, witnessDAE_J_def, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three]
    · rw [hcol1]
      refine ⟨![(Real.cos s : ℂ) * Complex.exp (-2 * (s : ℂ)) -
            2 * (Real.sin s : ℂ) * Complex.exp (-2 * (s : ℂ)),
          -2 * Complex.exp (-2 * (s : ℂ)),
          -(Real.sin s : ℂ) * ((Real.sin s : ℂ) * Complex.exp (-2 * (s : ℂ))) +
            (Real.cos s : ℂ) * ((Real.cos s : ℂ) * Complex.exp (-2 * (s : ℂ)) -
              2 * (Real.sin s : ℂ) * Complex.exp (-2 * (s : ℂ)))],
          hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
      · rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
        · exact (hsin.mul he2).congr_deriv (by simp only [Matrix.cons_val_zero]; ring)
        · exact he2
        · exact (hcos.mul (hsin.mul he2)).congr_deriv (by
            change _ = -(Real.sin s : ℂ) * ((Real.sin s : ℂ) * Complex.exp (-2 * (s : ℂ))) +
              (Real.cos s : ℂ) * ((Real.cos s : ℂ) * Complex.exp (-2 * (s : ℂ)) -
                2 * (Real.sin s : ℂ) * Complex.exp (-2 * (s : ℂ)))
            simp only [Pi.mul_apply]; ring)
      · ext i
        rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
          simp [witnessDAE_A_def, witnessDAE_J_def, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three];
          ring
  refine ⟨hJper, hJcont, hVper, isUnit_witnessDAE_V, isUnit_witnessDAE_Psi,
    finrank_admissibleSubspace isUnit_witnessDAE_V e t,
    daeFundamentalMatrix_not_isUnit (by decide : 2 < 3) witnessDAE_V witnessDAE_Psi e t t₀,
    hcp, ?_, tendsto_daeMonodromy_pow_zero (isUnit_witnessDAE_V 0) witnessDAE_Psi e hVper hspec_lt,
    hcols, fun w hw ↦ ⟨![w 0 0, w 0 1], fun s ↦ ?_⟩, ⟨hPper, hP0, hPT, hfac⟩, ?_⟩
  · simpa using rootMultiplicity_zero_daeMonodromy (isUnit_witnessDAE_V 0) isUnit_witnessDAE_Psi e
      hVper
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact witness_sol_unique_aux hw s
  · refine daeFloquetSol_span_admissibleSubspace isUnit_witnessDAE_V hPunit witnessDAE_Q e
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      (fun l h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h l)) (fun l ↦ ?_) t
    fin_cases l <;> ext i <;> fin_cases i <;>
      simp [witnessDAE_Q_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Witness

end Papers.arxiv_2607_17339
