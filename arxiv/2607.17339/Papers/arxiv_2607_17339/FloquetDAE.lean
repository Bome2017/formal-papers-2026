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
public import Papers.arxiv_2607_17339.FloquetODE
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Floquet Theory for Linear Time-Periodic DAEs

Formalization of Section 4.2 (`\label{sec:floquetDAE}`) of Alexander Schütz, Fabia Bayer, and
Remco I. Leine, *Koopman-based stability analysis of differential-algebraic equations with
applications to frictional multibody systems* (`arXiv:2607.17339`,
`main.tex`, lines 291–343).

## Main declarations

* `IsLinearDAESol`, `isLinearDAESol_ofReal_iff_isFirstOrderDAESol`, `isLinearDAESol_shift`:
  classical global solutions of `A *ᵥ y' = J(t) *ᵥ y`, linear structure, and period shifting.
* `daeBasisCols`, `daeFundaCol`, `admissibleSubspace`, `finrank_admissibleSubspace`, `daeProj`,
  `daeProj_sq`, `range_mulVecLin_daeProj`: admissible subspace `𝒜(t)` and projection `P(t)`.
* `daeFundamentalMatrix`, `daeFundamentalMatrix_self`, `daeFundamentalMatrix_mul`,
  `daeFundamentalMatrix_not_isUnit`: DAE fundamental solution matrix `Φ(t, t₀)` and singularity.
* `daeMonodromy`, `charpoly_daeMonodromy`, `rootMultiplicity_zero_daeMonodromy`,
  `mem_spectrum_daeMonodromy_iff_of_ne_zero`, `tendsto_daeMonodromy_pow_zero`:
  monodromy spectrum factorization (`r` Floquet multipliers + `n - r` projection multipliers `0`)
  and asymptotic stability.

## Source correspondence

* Section 4.2 (`main.tex`, lines 291–343): `IsLinearDAESol` through
  `tendsto_daeMonodromy_pow_mulVec_zero`.
-/

public section

open Filter Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2607_17339

section DAEFloquet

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

private lemma inv_mulVec_mulVec_of_isUnit_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) (v : n → ℂ) : M⁻¹ *ᵥ (M *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, inv_mul_self_of_isUnit_matrix hM, Matrix.one_mulVec]

/-- Classical global solution of `A *ᵥ y' = J(t) *ᵥ y` (`\eqref{eq:KHDAE:LTPDAE}`). -/
def IsLinearDAESol {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (J : ℝ → Matrix n n ℂ) (y : ℝ → n → ℂ) : Prop :=
  ∀ t : ℝ, ∃ dy : n → ℂ, HasDerivAt y dy t ∧ A *ᵥ dy = J t *ᵥ y t

/-- Definitional unfolding of `IsLinearDAESol`. -/
theorem isLinearDAESol_def {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (J : ℝ → Matrix n n ℂ) (y : ℝ → n → ℂ) : IsLinearDAESol A J y =
      (∀ t : ℝ, ∃ dy : n → ℂ, HasDerivAt y dy t ∧ A *ᵥ dy = J t *ᵥ y t) := by rfl

@[simp, grind =]
theorem isLinearDAESol_iff {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (J : ℝ → Matrix n n ℂ) (y : ℝ → n → ℂ) : IsLinearDAESol A J y ↔
      ∀ t : ℝ, ∃ dy : n → ℂ, HasDerivAt y dy t ∧ A *ᵥ dy = J t *ᵥ y t := by rfl

/-- Characterization via global differentiability and `A *ᵥ deriv y t = J t *ᵥ y t`. -/
theorem isLinearDAESol_iff_differentiable_and_deriv {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (J : ℝ → Matrix n n ℂ) (y : ℝ → n → ℂ) :
    IsLinearDAESol A J y ↔ Differentiable ℝ y ∧ ∀ t : ℝ, A *ᵥ deriv y t = J t *ᵥ y t :=
  ⟨fun hy ↦ ⟨fun t ↦ (hy t).choose_spec.1.differentiableAt, fun t ↦ by
    obtain ⟨dy, hdy, heq⟩ := hy t; rwa [hdy.deriv]⟩,
   fun ⟨hd, ha⟩ t ↦ ⟨deriv y t, (hd t).hasDerivAt, ha t⟩⟩

/-- Bridge connecting `IsFirstOrderDAESol` (real) and `IsLinearDAESol` (complex). -/
theorem isLinearDAESol_ofReal_iff_isFirstOrderDAESol {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (J : ℝ → Matrix n n ℝ) (y : ℝ → n → ℝ) :
    IsLinearDAESol (A.map Complex.ofReal) (fun t ↦ (J t).map Complex.ofReal)
        (fun t i ↦ (y t i : ℂ)) ↔ IsFirstOrderDAESol A (fun t v ↦ J t *ᵥ v) y := by
  rw [isLinearDAESol_iff, isFirstOrderDAESol_iff]
  refine forall_congr' fun t ↦ ⟨?_, ?_⟩
  · rintro ⟨dy, hdy, heq⟩
    refine ⟨fun i ↦ (dy i).re, hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
    · have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_pi.mp hdy) i)
      simpa [Function.comp_def, Complex.reCLM_apply] using hre
    · ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun heq i)
  · rintro ⟨dy, hdy, heq⟩
    refine ⟨fun i ↦ (dy i : ℂ), hasDerivAt_pi.mpr fun i ↦
      ((hasDerivAt_pi.mp hdy) i).ofReal_comp, ?_⟩
    ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun heq i)

/-- Scalar multiples preserve `IsLinearDAESol`. -/
theorem isLinearDAESol_smul {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    {J : ℝ → Matrix n n ℂ} {y : ℝ → n → ℂ} (hy : IsLinearDAESol A J y) (c : ℂ) :
    IsLinearDAESol A J (fun t ↦ c • y t) := fun t ↦ by
  obtain ⟨dy, hdy, heq⟩ := hy t
  exact ⟨c • dy, hasDerivAt_pi.mpr fun i ↦ by simpa using ((hasDerivAt_pi.mp hdy) i).const_mul c,
    by rw [Matrix.mulVec_smul, heq, Matrix.mulVec_smul]⟩

/-- Sums preserve `IsLinearDAESol`. -/
theorem isLinearDAESol_add {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    {J : ℝ → Matrix n n ℂ} {y₁ y₂ : ℝ → n → ℂ}
    (hy₁ : IsLinearDAESol A J y₁) (hy₂ : IsLinearDAESol A J y₂) :
    IsLinearDAESol A J (fun t ↦ y₁ t + y₂ t) := fun t ↦ by
  obtain ⟨dy₁, hdy₁, heq₁⟩ := hy₁ t; obtain ⟨dy₂, hdy₂, heq₂⟩ := hy₂ t
  exact ⟨dy₁ + dy₂, hdy₁.add hdy₂, by rw [Matrix.mulVec_add, heq₁, heq₂, Matrix.mulVec_add]⟩

/-- Finite linear combinations preserve `IsLinearDAESol`. -/
theorem isLinearDAESol_finset_sum {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    {J : ℝ → Matrix n n ℂ} {ι : Type*} (s : Finset ι) {y : ι → ℝ → n → ℂ}
    (hy : ∀ j ∈ s, IsLinearDAESol A J (y j)) (c : ι → ℂ) :
    IsLinearDAESol A J (fun t ↦ ∑ j ∈ s, c j • y j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro t; exact ⟨0, hasDerivAt_const t 0, by simp⟩
  | @insert a s has ih =>
    simpa [Finset.sum_insert has] using isLinearDAESol_add
      (isLinearDAESol_smul (hy a (Finset.mem_insert_self a s)) (c a))
      (ih fun j hj ↦ hy j (Finset.mem_insert_of_mem hj))

/-- Period-shifted trajectories `t ↦ y(t + T)` remain solutions when `J` is `T`-periodic. -/
theorem isLinearDAESol_shift {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    {J : ℝ → Matrix n n ℂ} {T : ℝ} (hJper : Function.Periodic J T)
    {y : ℝ → n → ℂ} (hy : IsLinearDAESol A J y) :
    IsLinearDAESol A J (fun t ↦ y (t + T)) := fun t ↦ by
  obtain ⟨dy, hdy, heq⟩ := hy (t + T)
  exact ⟨dy, hdy.comp_add_const t T, by rwa [hJper t] at heq⟩

variable {n r : ℕ}

/-- First `r` columns `V_r(t) ∈ ℂ^{n × r}` of `V(t)` under `e : Fin r ⊕ Fin (n - r) ≃ Fin n`. -/
def daeBasisCols (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) : Matrix (Fin n) (Fin r) ℂ :=
  (V t).submatrix id (e ∘ Sum.inl)

/-- Definitional unfolding of `daeBasisCols`. -/
theorem daeBasisCols_def (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) :
    daeBasisCols V e t = (V t).submatrix id (e ∘ Sum.inl) := by rfl

@[simp]
theorem daeBasisCols_apply (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) (i : Fin n) (j : Fin r) :
    daeBasisCols V e t i j = V t i (e (Sum.inl j)) := by rfl

/-- The `j`-th fundamental solution column `φ_j(t)` of `V_r(t) * Ψ(t)`
(`\eqref{eq:dae:fundasols}`). -/
def daeFundaCol (V : ℝ → Matrix (Fin n) (Fin n) ℂ) (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (j : Fin r) (t : ℝ) : Fin n → ℂ :=
  (daeBasisCols V e t * Ψ t).col j

/-- Definitional unfolding of `daeFundaCol`. -/
theorem daeFundaCol_def (V : ℝ → Matrix (Fin n) (Fin n) ℂ) (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (j : Fin r) (t : ℝ) :
    daeFundaCol V Ψ e j t = (daeBasisCols V e t * Ψ t).col j := by rfl

@[simp]
theorem daeFundaCol_apply (V : ℝ → Matrix (Fin n) (Fin n) ℂ) (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (j : Fin r) (t : ℝ) (i : Fin n) :
    daeFundaCol V Ψ e j t i = (daeBasisCols V e t * Ψ t) i j := by rfl

lemma daeBasisCols_mulVec_eq (V : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (w : Fin r → ℂ) :
    V *ᵥ ((Sum.elim w 0) ∘ e.symm) = (V.submatrix id (e ∘ Sum.inl)) *ᵥ w := by
  ext i; simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.submatrix_apply, id_eq]
  rw [← e.sum_comp fun u ↦ V i u * Sum.elim w 0 (e.symm u)]; simp

lemma daeBasisCols_mulVec_injective {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : IsUnit V) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) :
    Function.Injective (V.submatrix id (e ∘ Sum.inl)).mulVec := by
  intro w₁ w₂ h
  have h1 : V *ᵥ ((Sum.elim w₁ 0) ∘ e.symm) = V *ᵥ ((Sum.elim w₂ 0) ∘ e.symm) := by
    simpa only [daeBasisCols_mulVec_eq] using h
  have h2 := congrArg (V⁻¹ *ᵥ ·) h1
  rw [inv_mulVec_mulVec_of_isUnit_matrix hV, inv_mulVec_mulVec_of_isUnit_matrix hV] at h2
  ext i; simpa using congrFun h2 (e (Sum.inl i))

lemma daeBasisCols_mul_left_cancel {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : IsUnit V) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {X Y : Matrix (Fin r) (Fin r) ℂ}
    (h : V.submatrix id (e ∘ Sum.inl) * X = V.submatrix id (e ∘ Sum.inl) * Y) : X = Y := by
  ext i j
  have hcol : X.col j = Y.col j := daeBasisCols_mulVec_injective hV e (by
    ext a; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun h a) j)
  exact congrFun hcol i

private lemma fromBlocks_zero_reindex_mul (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (A B : Matrix (Fin r) (Fin r) ℂ) :
    (Matrix.fromBlocks A (0 : Matrix (Fin r) (Fin (n - r)) ℂ) 0 0).reindex e e *
        (Matrix.fromBlocks B (0 : Matrix (Fin r) (Fin (n - r)) ℂ) 0 0).reindex e e =
      (Matrix.fromBlocks (A * B) (0 : Matrix (Fin r) (Fin (n - r)) ℂ) 0 0).reindex e e := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]; simp

lemma conj_fromBlocks_mul (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (V₁ V₂ V₃ : Matrix (Fin n) (Fin n) ℂ) (hV₂ : IsUnit V₂) (A B : Matrix (Fin r) (Fin r) ℂ) :
    (V₁ * (Matrix.fromBlocks A (0 : Matrix (Fin r) (Fin (n - r)) ℂ) 0 0).reindex e e * V₂⁻¹) *
        (V₂ * (Matrix.fromBlocks B (0 : Matrix (Fin r) (Fin (n - r)) ℂ) 0 0).reindex e e *
          V₃⁻¹) =
      V₁ * (Matrix.fromBlocks (A * B) (0 : Matrix (Fin r) (Fin (n - r)) ℂ) 0 0).reindex e e *
        V₃⁻¹ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V₂⁻¹, inv_mul_self_of_isUnit_matrix hV₂, Matrix.one_mul,
    ← Matrix.mul_assoc ((Matrix.fromBlocks A _ 0 0).reindex e e), fromBlocks_zero_reindex_mul]

private lemma mul_fromBlocks_reindex_mulVec_basis (V₁ V₂ : Matrix (Fin n) (Fin n) ℂ)
    (hV₂ : IsUnit V₂) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (A : Matrix (Fin r) (Fin r) ℂ)
    (w : Fin r → ℂ) :
    (V₁ * (Matrix.fromBlocks A (0 : Matrix (Fin r) (Fin (n - r)) ℂ) 0 0).reindex e e * V₂⁻¹) *ᵥ
        ((V₂.submatrix id (e ∘ Sum.inl)) *ᵥ w) =
      (V₁.submatrix id (e ∘ Sum.inl)) *ᵥ (A *ᵥ w) := by
  rw [← daeBasisCols_mulVec_eq V₂ e w, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    inv_mulVec_mulVec_of_isUnit_matrix hV₂, Matrix.mulVec_mulVec]
  have hre : (Matrix.fromBlocks A (0 : Matrix (Fin r) (Fin (n - r)) ℂ) 0 0).reindex e e *ᵥ
      ((Sum.elim w 0) ∘ e.symm) = (Sum.elim (A *ᵥ w) 0) ∘ e.symm := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    simp only [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]; rfl
  rw [← Matrix.mulVec_mulVec, hre, daeBasisCols_mulVec_eq]

/-- Admissible `r`-dimensional subspace `𝒜(t) ⊆ ℂⁿ` spanned by the first `r` columns of `V(t)`. -/
def admissibleSubspace (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (Set.range (daeBasisCols V e t).col)

/-- Definitional unfolding of `admissibleSubspace`. -/
theorem admissibleSubspace_def (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) :
    admissibleSubspace V e t = Submodule.span ℂ (Set.range (daeBasisCols V e t).col) := by rfl

/-- The admissible subspace equals `LinearMap.range (daeBasisCols V e t).mulVecLin`. -/
theorem admissibleSubspace_eq_range_mulVecLin (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) :
    admissibleSubspace V e t = LinearMap.range (daeBasisCols V e t).mulVecLin := by
  rw [admissibleSubspace_def, Matrix.range_mulVecLin]

/-- Periodicity of `V` transfers directly to `admissibleSubspace V e` (`main.tex:308`). -/
theorem admissibleSubspace_periodic {V : ℝ → Matrix (Fin n) (Fin n) ℂ} {T : ℝ}
    (hV : Function.Periodic V T) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) :
    Function.Periodic (admissibleSubspace V e) T := fun t ↦ by
  simp only [admissibleSubspace_def, daeBasisCols_def, hV t]

/-- `admissibleSubspace V e t` has dimension `r` when `V(t)` is invertible (`main.tex:300`). -/
theorem finrank_admissibleSubspace {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV : ∀ t, IsUnit (V t)) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) :
    Module.finrank ℂ (admissibleSubspace V e t) = r := by
  have hli : LinearIndependent ℂ (daeBasisCols V e t).col :=
    (Matrix.mulVec_injective_iff).mp (daeBasisCols_mulVec_injective (hV t) e)
  rw [admissibleSubspace_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- Each fundamental solution column `φ_j(t)` belongs to `admissibleSubspace V e t`. -/
theorem daeFundaCol_mem_admissibleSubspace (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (j : Fin r) (t : ℝ) : daeFundaCol V Ψ e j t ∈ admissibleSubspace V e t := by
  rw [admissibleSubspace_eq_range_mulVecLin, LinearMap.mem_range]
  exact ⟨(Ψ t).col j, by
    ext i; simp [daeFundaCol_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]⟩

/-- When `V(t)` and `Ψ(t)` are invertible, `φ₁(t), ..., φ_r(t)` are linearly independent. -/
theorem daeFundaCol_linearIndependent {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hV : ∀ t, IsUnit (V t)) (hΨ : ∀ t, IsUnit (Ψ t))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) :
    LinearIndependent ℂ (fun j ↦ daeFundaCol V Ψ e j t) := by
  change LinearIndependent ℂ (daeBasisCols V e t * Ψ t).col
  rw [← Matrix.mulVec_injective_iff]; intro w₁ w₂ hw
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hw
  exact (Matrix.mulVec_injective_of_isUnit (hΨ t)) (daeBasisCols_mulVec_injective (hV t) e hw)

/-- DAE projection matrix `P(t) = V(t) diag(I_r, 0) V(t)⁻¹` (`main.tex:302–307`). -/
noncomputable def daeProj (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  V t * (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0).reindex e e * (V t)⁻¹

/-- Definitional unfolding of `daeProj`. -/
theorem daeProj_def (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) : daeProj V e t =
      V t * (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0).reindex e e *
        (V t)⁻¹ := by rfl

/-- `daeProj V e t` is idempotent (`P(t)^2 = P(t)`). -/
theorem daeProj_sq {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV : ∀ t, IsUnit (V t)) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) :
    (daeProj V e t) ^ 2 = daeProj V e t := by
  rw [pow_two, daeProj_def, conj_fromBlocks_mul e (V t) (V t) (V t) (hV t) 1 1, Matrix.mul_one]

/-- `daeProj V e` is `T`-periodic whenever `V` is `T`-periodic (`main.tex:308`). -/
theorem daeProj_periodic {V : ℝ → Matrix (Fin n) (Fin n) ℂ} {T : ℝ}
    (hV : Function.Periodic V T) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) :
    Function.Periodic (daeProj V e) T := fun t ↦ by simp only [daeProj_def, hV t]

/-- The column space of `daeProj V e t` equals `admissibleSubspace V e t` (`main.tex:307`). -/
theorem range_mulVecLin_daeProj {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV : ∀ t, IsUnit (V t)) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) :
    LinearMap.range (daeProj V e t).mulVecLin = admissibleSubspace V e t := by
  rw [admissibleSubspace_eq_range_mulVecLin]; ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨((V t)⁻¹ *ᵥ w) ∘ e ∘ Sum.inl, ?_⟩
    rw [daeProj_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hre : (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0).reindex e e *ᵥ
        ((V t)⁻¹ *ᵥ w) = (Sum.elim (((V t)⁻¹ *ᵥ w) ∘ e ∘ Sum.inl) 0) ∘ e.symm := by
      ext i; rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Function.comp_apply]
      have hfb : (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0 *ᵥ
            (((V t)⁻¹ *ᵥ w) ∘ e)) (e.symm i) =
          Sum.elim (((V t)⁻¹ *ᵥ w) ∘ e ∘ Sum.inl) 0 (e.symm i) := by
        simp only [Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]; rfl
      simpa [Equiv.symm_symm] using hfb
    rw [hre, daeBasisCols_mulVec_eq]; rfl
  · rintro ⟨c, rfl⟩
    refine ⟨daeBasisCols V e t *ᵥ c, ?_⟩
    rw [daeProj_def, daeBasisCols_def,
      mul_fromBlocks_reindex_mulVec_basis (V t) (V t) (hV t) e 1 c, Matrix.one_mulVec]

/-- Membership in `admissibleSubspace V e t` is fixed by `daeProj V e t` (`main.tex:307`). -/
theorem mem_admissibleSubspace_iff_daeProj_mulVec {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV : ∀ t, IsUnit (V t)) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t : ℝ) (v : Fin n → ℂ) :
    v ∈ admissibleSubspace V e t ↔ daeProj V e t *ᵥ v = v := by
  rw [← range_mulVecLin_daeProj hV e t, LinearMap.mem_range]; simp only [Matrix.mulVecLin_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ by rw [← hw, Matrix.mulVec_mulVec, ← pow_two, daeProj_sq hV e t],
    fun hv ↦ ⟨v, hv⟩⟩

/-- Fundamental solution matrix of the LTP DAE (`\eqref{eq:dae:fundamat}`). -/
noncomputable def daeFundamentalMatrix (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (t t₀ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  V t * (Matrix.fromBlocks (Ψ t * (Ψ t₀)⁻¹) 0 0 0).reindex e e * (V t₀)⁻¹

/-- Definitional unfolding of `daeFundamentalMatrix`. -/
theorem daeFundamentalMatrix_def (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t t₀ : ℝ) :
    daeFundamentalMatrix V Ψ e t t₀ =
      V t * (Matrix.fromBlocks (Ψ t * (Ψ t₀)⁻¹) 0 0 0).reindex e e * (V t₀)⁻¹ := by rfl

/-- Evaluating `Φ(t₀, t₀)` recovers the projection `P(t₀)` (`main.tex:328–332`). -/
theorem daeFundamentalMatrix_self (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨ : ∀ t, IsUnit (Ψ t))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t₀ : ℝ) :
    daeFundamentalMatrix V Ψ e t₀ t₀ = daeProj V e t₀ := by
  rw [daeFundamentalMatrix_def, mul_inv_self_of_isUnit_matrix (hΨ t₀), daeProj_def]

/-- Forward cocycle `\eqref{eq:Floquetproof:group1}`: `Φ(t₂, t₁) * Φ(t₁, t₀) = Φ(t₂, t₀)`. -/
theorem daeFundamentalMatrix_mul {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hV : ∀ t, IsUnit (V t)) (hΨ : ∀ t, IsUnit (Ψ t))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t₂ t₁ t₀ : ℝ) :
    daeFundamentalMatrix V Ψ e t₂ t₁ * daeFundamentalMatrix V Ψ e t₁ t₀ =
      daeFundamentalMatrix V Ψ e t₂ t₀ := by
  have hpsi : Ψ t₂ * (Ψ t₁)⁻¹ * (Ψ t₁ * (Ψ t₀)⁻¹) = Ψ t₂ * (Ψ t₀)⁻¹ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Ψ t₁)⁻¹, inv_mul_self_of_isUnit_matrix (hΨ t₁),
      Matrix.one_mul]
  rw [daeFundamentalMatrix_def, daeFundamentalMatrix_def, daeFundamentalMatrix_def,
    conj_fromBlocks_mul e (V t₂) (V t₁) (V t₀) (hV t₁), hpsi]

/-- Fundamental action on trajectories `y(t) = V_r(t) *ᵥ (Ψ(t) *ᵥ ξ)` (`main.tex:321–326`). -/
theorem daeFundamentalMatrix_mulVec {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hV : ∀ t, IsUnit (V t)) (hΨ : ∀ t, IsUnit (Ψ t))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (ξ : Fin r → ℂ) (t t₀ : ℝ) :
    daeFundamentalMatrix V Ψ e t t₀ *ᵥ (daeBasisCols V e t₀ *ᵥ (Ψ t₀ *ᵥ ξ)) =
      daeBasisCols V e t *ᵥ (Ψ t *ᵥ ξ) := by
  rw [daeFundamentalMatrix_def, daeBasisCols_def, daeBasisCols_def,
    mul_fromBlocks_reindex_mulVec_basis (V t) (V t₀) (hV t₀) e (Ψ t * (Ψ t₀)⁻¹) (Ψ t₀ *ᵥ ξ),
    ← Matrix.mulVec_mulVec, inv_mulVec_mulVec_of_isUnit_matrix (hΨ t₀)]

/-- Pre-multiplying `Φ(t, t₀)` by `P(t₀)` leaves `Φ(t, t₀)` unchanged (`main.tex:333`). -/
theorem daeFundamentalMatrix_mul_daeProj {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV : ∀ t, IsUnit (V t)) (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t t₀ : ℝ) :
    daeFundamentalMatrix V Ψ e t t₀ * daeProj V e t₀ = daeFundamentalMatrix V Ψ e t t₀ := by
  rw [daeFundamentalMatrix_def, daeProj_def,
    conj_fromBlocks_mul e (V t) (V t₀) (V t₀) (hV t₀), Matrix.mul_one]

/-- For a genuine DAE (`r < n`), `Φ(t, t₀)` is singular (`main.tex:327`). -/
theorem daeFundamentalMatrix_not_isUnit (hr : r < n)
    (V : ℝ → Matrix (Fin n) (Fin n) ℂ) (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (t t₀ : ℝ) :
    ¬ IsUnit (daeFundamentalMatrix V Ψ e t t₀) := by
  have : Nonempty (Fin (n - r)) := Fin.pos_iff_nonempty.mp (Nat.sub_pos_of_lt hr)
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (daeFundamentalMatrix V Ψ e t t₀).det = 0 := by
    rw [daeFundamentalMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_zero, mul_zero, mul_zero, zero_mul]
  rw [hdet]; exact not_isUnit_zero

/-- DAE monodromy matrix `M := Φ(T, 0)` (`main.tex:335`). -/
noncomputable def daeMonodromy (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (T : ℝ) : Matrix (Fin n) (Fin n) ℂ := daeFundamentalMatrix V Ψ e T 0

/-- Definitional unfolding of `daeMonodromy`. -/
theorem daeMonodromy_def (V : ℝ → Matrix (Fin n) (Fin n) ℂ) (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ)
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (T : ℝ) :
    daeMonodromy V Ψ e T = daeFundamentalMatrix V Ψ e T 0 := by rfl

/-- Using `T`-periodicity of `V`, `daeMonodromy` is conjugate to `diag(Ψ(T) Ψ(0)⁻¹, 0)`. -/
theorem daeMonodromy_eq_conj {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    {T : ℝ} (hVper : Function.Periodic V T) : daeMonodromy V Ψ e T =
      V 0 * (Matrix.fromBlocks (Ψ T * (Ψ 0)⁻¹) 0 0 0).reindex e e * (V 0)⁻¹ := by
  rw [daeMonodromy_def, daeFundamentalMatrix_def,
    show V T = V 0 from by simpa only [zero_add] using hVper 0]

/-- Characteristic polynomial factorization (`main.tex:336–339`). -/
theorem charpoly_daeMonodromy {V : ℝ → Matrix (Fin n) (Fin n) ℂ} (hV0 : IsUnit (V 0))
    (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {T : ℝ}
    (hVper : Function.Periodic V T) :
    (daeMonodromy V Ψ e T).charpoly = (Ψ T * (Ψ 0)⁻¹).charpoly * Polynomial.X ^ (n - r) := by
  rw [daeMonodromy_eq_conj Ψ e hVper, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    inv_mul_self_of_isUnit_matrix hV0, Matrix.one_mul, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, Fintype.card_fin]

/-- Exact multiplicity `n - r` of the projection multiplier `0` (`main.tex:337–339`). -/
theorem rootMultiplicity_zero_daeMonodromy {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV0 : IsUnit (V 0)) {Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ} (hΨ : ∀ t, IsUnit (Ψ t))
    (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {T : ℝ} (hVper : Function.Periodic V T) :
    Polynomial.rootMultiplicity 0 (daeMonodromy V Ψ e T).charpoly = n - r := by
  rw [charpoly_daeMonodromy hV0 Ψ e hVper]
  have hM₀ : IsUnit (Ψ T * (Ψ 0)⁻¹) := (hΨ T).mul (isUnit_inv_matrix (hΨ 0))
  have hnot0 : (0 : ℂ) ∉ spectrum ℂ (Ψ T * (Ψ 0)⁻¹) := fun h ↦ by
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at h; exact h hM₀
  have hnotroot : ¬ (Ψ T * (Ψ 0)⁻¹).charpoly.IsRoot 0 := by
    rwa [← Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hne : (Ψ T * (Ψ 0)⁻¹).charpoly * Polynomial.X ^ (n - r) ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_eq_zero hnotroot, zero_add]
  simpa using Polynomial.rootMultiplicity_X_sub_C_pow (R := ℂ) (0 : ℂ) (n - r)

/-- Nonzero eigenvalues of `daeMonodromy` coincide with `spectrum ℂ (Ψ(T) * (Ψ 0)⁻¹)`. -/
theorem mem_spectrum_daeMonodromy_iff_of_ne_zero {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV0 : IsUnit (V 0)) (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    {T : ℝ} (hVper : Function.Periodic V T) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ (daeMonodromy V Ψ e T) ↔ μ ∈ spectrum ℂ (Ψ T * (Ψ 0)⁻¹) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_daeMonodromy hV0 Ψ e hVper, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero, pow_eq_zero_iff' (n := n - r)]
  simp [Polynomial.IsRoot.def, hμ]

/-- When `r < n`, `0` lies in the spectrum of `daeMonodromy` (`main.tex:337`). -/
theorem zero_mem_spectrum_daeMonodromy (hr : r < n) {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV0 : IsUnit (V 0)) (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    {T : ℝ} (hVper : Function.Periodic V T) :
    (0 : ℂ) ∈ spectrum ℂ (daeMonodromy V Ψ e T) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_daeMonodromy hV0 Ψ e hVper,
    Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (Nat.sub_ne_zero_of_lt hr), mul_zero]

private lemma daeMonodromy_pow_succ {V : ℝ → Matrix (Fin n) (Fin n) ℂ} (hV0 : IsUnit (V 0))
    (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {T : ℝ}
    (hVper : Function.Periodic V T) (k : ℕ) : (daeMonodromy V Ψ e T) ^ (k + 1) =
      V 0 * (Matrix.fromBlocks ((Ψ T * (Ψ 0)⁻¹) ^ (k + 1)) 0 0 0).reindex e e * (V 0)⁻¹ := by
  induction k with
  | zero => simp [daeMonodromy_eq_conj Ψ e hVper]
  | succ k ih =>
    rw [pow_succ, ih, daeMonodromy_eq_conj Ψ e hVper,
      conj_fromBlocks_mul e (V 0) (V 0) (V 0) hV0, ← pow_succ]

/-- Asymptotic stability criterion (`main.tex:339–340`): if all eigenvalues of `Ψ T * (Ψ 0)⁻¹`
have norm `< 1`, then `(daeMonodromy V Ψ e T) ^ k → 0`. -/
theorem tendsto_daeMonodromy_pow_zero {V : ℝ → Matrix (Fin n) (Fin n) ℂ} (hV0 : IsUnit (V 0))
    (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) {T : ℝ}
    (hVper : Function.Periodic V T) (hspec : ∀ μ ∈ spectrum ℂ (Ψ T * (Ψ 0)⁻¹), ‖μ‖ < 1) :
    Tendsto (fun k : ℕ ↦ (daeMonodromy V Ψ e T) ^ k) atTop (𝓝 0) := by
  let M₀ : Matrix (Fin r) (Fin r) ℂ := Ψ T * (Ψ 0)⁻¹
  have hM₀_tend : Tendsto (fun k : ℕ ↦ M₀ ^ k) atTop (𝓝 0) := by
    by_cases hr : 0 < r
    · have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
      open scoped Matrix.Norms.Operator in
      have hρ : spectralRadius ℂ M₀ < (1 : ℝ≥0) :=
        spectrum.spectralRadius_lt_of_forall_lt M₀ (r := 1) fun μ hμ ↦ mod_cast hspec μ hμ
      open scoped Matrix.Norms.Operator in
      have hgr : gelfandRadius M₀ < 1 := by
        rw [spectrum.spectralRadius_eq_gelfandRadius] at hρ
        exact ENNReal.ofReal_lt_one.mp (by simpa using hρ)
      let η : ℝ := (gelfandRadius M₀ + 1) / 2
      have hη_gt : gelfandRadius M₀ < η := by dsimp [η]; linarith
      have hη0 : 0 ≤ η := by dsimp [η]; linarith [gelfandRadius_nonneg M₀]
      have hη1 : η < 1 := by dsimp [η]; linarith
      open scoped Matrix.Norms.Operator in
      obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M₀ hη_gt
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ ?_) (by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hη0 hη1).const_mul C))
      open scoped Matrix.Norms.Operator in
      exact (Matrix.norm_apply_le_linfty_opNorm (M₀ ^ k) i j).trans (hpow k)
    · obtain rfl : r = 0 := Nat.eq_zero_of_not_pos hr
      exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _
  have hshift : Tendsto (fun k : ℕ ↦ (daeMonodromy V Ψ e T) ^ (k + 1)) atTop (𝓝 0) := by
    rw [show (fun k : ℕ ↦ (daeMonodromy V Ψ e T) ^ (k + 1)) =
      fun k ↦ V 0 * (Matrix.fromBlocks (M₀ ^ (k + 1)) 0 0 0).reindex e e * (V 0)⁻¹ from
      funext (daeMonodromy_pow_succ hV0 Ψ e hVper)]
    have hM₀_shift := hM₀_tend.comp (tendsto_add_atTop_nat 1)
    have hblk : Tendsto (fun k : ℕ ↦
        (Matrix.fromBlocks (M₀ ^ (k + 1)) (0 : Matrix (Fin r) (Fin (n - r)) ℂ) 0 0).reindex e e)
        atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      rcases hx : e.symm i with a | a <;> rcases hy : e.symm j with b | b
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hx, hy,
          Matrix.fromBlocks_apply₁₁]
        exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM₀_shift) a)) b
      · simp [Matrix.reindex_apply, hx, hy]
      · simp [Matrix.reindex_apply, hx, hy]
      · simp [Matrix.reindex_apply, hx, hy]
    simpa [Matrix.mul_zero, Matrix.zero_mul] using
      ((tendsto_const_nhds (x := V 0)).mul hblk).mul tendsto_const_nhds
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Equivalent stability criterion in terms of `spectrum ℂ (daeMonodromy V Ψ e T)`. -/
theorem tendsto_daeMonodromy_pow_zero_of_spectrum {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV0 : IsUnit (V 0)) (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    {T : ℝ} (hVper : Function.Periodic V T)
    (hspec : ∀ μ ∈ spectrum ℂ (daeMonodromy V Ψ e T), ‖μ‖ < 1) :
    Tendsto (fun k : ℕ ↦ (daeMonodromy V Ψ e T) ^ k) atTop (𝓝 0) := by
  refine tendsto_daeMonodromy_pow_zero hV0 Ψ e hVper fun μ hμ ↦ ?_
  by_cases h0 : μ = 0
  · subst h0; simp
  · exact hspec μ ((mem_spectrum_daeMonodromy_iff_of_ne_zero hV0 Ψ e hVper h0).mpr hμ)

/-- Under the spectral unit-disk condition, `(daeMonodromy V Ψ e T) ^ k *ᵥ y₀ → 0`. -/
theorem tendsto_daeMonodromy_pow_mulVec_zero {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV0 : IsUnit (V 0)) (Ψ : ℝ → Matrix (Fin r) (Fin r) ℂ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    {T : ℝ} (hVper : Function.Periodic V T)
    (hspec : ∀ μ ∈ spectrum ℂ (Ψ T * (Ψ 0)⁻¹), ‖μ‖ < 1) (y₀ : Fin n → ℂ) :
    Tendsto (fun k : ℕ ↦ ((daeMonodromy V Ψ e T) ^ k) *ᵥ y₀) atTop (𝓝 0) := by
  have hM := tendsto_daeMonodromy_pow_zero hV0 Ψ e hVper hspec
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  simpa using tendsto_finsetSum Finset.univ fun j _ ↦
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM) i)) j).mul tendsto_const_nhds

end DAEFloquet

end Papers.arxiv_2607_17339
