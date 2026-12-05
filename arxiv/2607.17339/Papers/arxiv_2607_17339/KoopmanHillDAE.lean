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
public import Papers.arxiv_2607_17339.FloquetForm
public import Papers.arxiv_2607_17339.HarmonicBalance
public import PaperLib.Analysis.ODE.LinearDAE
public import PaperLib.RingTheory.GeneralizedInverse.BlockSchur

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Hill Eigenvalue Problem and Koopman-Hill Method for DAEs

Formalization of Sections 4.3 (`\label{ch:KHDAE:Hill}`) and 4.4
(`\label{ch:KHDAE:LiftedDynamics}`) and a concrete `2 × 2` singular-DAE witness for Alexander
Schütz, Fabia Bayer, and Remco I. Leine, *Koopman-based stability analysis of
differential-algebraic equations with applications to frictional multibody systems*
(`arXiv:2607.17339`, `main.tex`, lines 344–572).

## Main declarations

* Section 4.3 (`\label{ch:KHDAE:Hill}`, lines 344–425): `floquet_dae_periodic_part_iff`,
  `hillInfMassMul`, `hillInfMatMul`, `hillInfMatMul_eq_tsum_sub`,
  `biInfinite_hill_eigen_of_hasSum`, `biInfinite_hill_eigen_iff_of_finset`,
  `hillInf_shift_eigen`, `hillInfMatMul_eq_truncatedHillMatrix_of_support`,
  `liftedMassMatrix`, `det_sub_eq_zero_of_generalizedEigen`, `liftedMassMatrix_one`,
  `hbm_jacobian_eq_truncatedHillMatrix`.
* Section 4.4 (`\label{ch:KHDAE:LiftedDynamics}`, lines 426–572): `koopmanBasisObs`,
  `koopmanObsSpace`, `hasDerivAt_koopmanBasisObs`, `lifted_dae_basis_identity`,
  `lifted_dae_basis_identity_of_finset`, `precondLiftedMass`, `precondHillMatrix`,
  `commute_precondLifted`, `precond_pencil_identity`, `lifted_lti_dae_sol_iff`,
  `lifted_lti_dae_consistent_iff`, `precondLifted_coreNilpotent_schur`, `norm_div_norm_pos`,
  `koopmanLiftMatrix`, `koopmanProjMatrix`, `koopmanHillTrajectory`, `koopmanHillProj0`,
  `koopmanHillMonodromy`, `lifted_trajectory_solves_and_projects`,
  `koopmanHillMonodromy_eq_ode_of_one`, `koopmanHillMonodromy_eq_campbellExp_of_const`.
* Erratum and singular-DAE witness: `witnessKH_A`, `witnessKH_J`,
  `erratum_kh_trajectory_time_ne_period`, `witness_koopmanHill_singular_dae`.

## Source correspondence

* `\label{eq:KHDAE:generalizedHill}`, `\label{eq:KHPDAE:hillmat}`,
  `\label{eq:KHDAE:truncatedGeneralizedHill}` (`main.tex:344–425`): Part 1 declarations.
* `\label{KHDAE:observables}`, `\label{eq:KHDAE:Liederivative}`, `\label{eq:KHDAE:liftedDAE}`,
  `\label{eq:KHDAE:truncatedDAE}`, `\label{eq:KHDAE:LTIDAE}`, `\label{eq:KHDAE:generalizedExp}`,
  `\label{eq:KHDAE:KHmethod}`, `\label{eq:abstract:mainFormula}` (`main.tex:426–572`): Part 2.
-/

public section

namespace Papers.arxiv_2607_17339

open Complex Filter Topology
open scoped Matrix Kronecker

section Helpers

private lemma hasDerivAt_cexp_mul (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (a * (s : ℂ))) (a * Complex.exp (a * (t : ℂ))) t :=
  ((Complex.ofRealCLM.hasDerivAt.const_mul a).cexp).congr_deriv (by simp; ring)

private lemma unit_inv_eq_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : (↑hM.unit⁻¹ : Matrix n n ℂ) = M⁻¹ := by
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  calc (↑hM.unit⁻¹ : Matrix n n ℂ)
      = (↑hM.unit⁻¹ : Matrix n n ℂ) * (M * M⁻¹) := by
          rw [Matrix.mul_nonsing_inv M hd, Matrix.mul_one]
    _ = ((↑hM.unit⁻¹ : Matrix n n ℂ) * (hM.unit : Matrix n n ℂ)) * M⁻¹ := by
          rw [Matrix.mul_assoc, hM.unit_spec]
    _ = M⁻¹ := by rw [Units.inv_mul, Matrix.one_mul]

private lemma isUnit_blockDiagonal'_iff {o ι : Type*} [Fintype o] [DecidableEq o]
    [Fintype ι] [DecidableEq ι] (M : o → Matrix ι ι ℂ) :
    IsUnit (Matrix.blockDiagonal' M) ↔ ∀ k, IsUnit (M k) := by
  constructor
  · rintro ⟨U, hU⟩ k
    let V : Matrix ι ι ℂ := Matrix.blockDiag' (↑U⁻¹ : Matrix (Σ _ : o, ι) (Σ _ : o, ι) ℂ) k
    have hblock (A B : Matrix (Σ _ : o, ι) (Σ _ : o, ι) ℂ) (hAB : A * B = 1) (i j : ι) :
        (A * B) ⟨k, i⟩ ⟨k, j⟩ = (1 : Matrix ι ι ℂ) i j := by
      rw [hAB]; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hUV : M k * V = 1 := by
      ext i j; rw [← hblock _ _ U.mul_inv i j, hU, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma]
      symm; rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk'.symm, zero_mul]) (by simp)]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp [V, Matrix.blockDiag'_apply, Matrix.blockDiagonal'_apply_eq]
    have hVU : V * M k = 1 := by
      ext i j; rw [← hblock _ _ U.inv_mul i j, hU, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma]
      symm; rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk', mul_zero]) (by simp)]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp [V, Matrix.blockDiag'_apply, Matrix.blockDiagonal'_apply_eq]
    exact ⟨⟨M k, V, hUV, hVU⟩, rfl⟩
  · intro hM
    refine ⟨⟨Matrix.blockDiagonal' M, Matrix.blockDiagonal' (fun k ↦ (M k)⁻¹), ?_, ?_⟩, rfl⟩
    · rw [← Matrix.blockDiagonal'_mul]; convert Matrix.blockDiagonal'_one with k
      exact Matrix.mul_nonsing_inv (M k) ((Matrix.isUnit_iff_isUnit_det _).mp (hM k))
    · rw [← Matrix.blockDiagonal'_mul]; convert Matrix.blockDiagonal'_one with k
      exact Matrix.nonsing_inv_mul (M k) ((Matrix.isUnit_iff_isUnit_det _).mp (hM k))

private lemma inv_blockDiagonal' {o ι : Type*} [Fintype o] [DecidableEq o]
    [Fintype ι] [DecidableEq ι] {M : o → Matrix ι ι ℂ} (hM : ∀ k, IsUnit (M k)) :
    (Matrix.blockDiagonal' M)⁻¹ = Matrix.blockDiagonal' (fun k ↦ (M k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal'_mul]; convert Matrix.blockDiagonal'_one with k
  exact Matrix.mul_nonsing_inv (M k) ((Matrix.isUnit_iff_isUnit_det _).mp (hM k))

private lemma drazinInverse_blockDiagonal' {o ι : Type*} [Fintype o] [DecidableEq o]
    [Fintype ι] [DecidableEq ι] (f : o → Matrix ι ι ℂ) :
    drazinInverse (Matrix.blockDiagonal' f) =
      Matrix.blockDiagonal' (fun k ↦ drazinInverse (f k)) := by
  let r : ℕ := Finset.univ.sup fun k ↦ drazinIndex (f k)
  have hf (k : o) : IsDrazinInverseOf (f k) (drazinInverse (f k)) r :=
    (Matrix.isDrazinInvertible (K := ℂ) (f k)).isDrazinInverseOf_drazinInverse.mono
      (Finset.le_sup (f := fun k ↦ drazinIndex (f k)) (Finset.mem_univ k))
  refine (IsDrazinInverseOf.eq_drazinInverse (k := r) ⟨?_, ?_, ?_⟩).symm
  · rw [Commute, SemiconjBy, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext k; exact (hf k).commute.eq
  · rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]; congr 1; funext k
    exact (hf k).mul_self
  · rw [← Matrix.blockDiagonal'_pow, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext k; exact (hf k).pow_mul_self

private lemma exp_blockDiagonal' {o ι : Type*} [Fintype o] [DecidableEq o]
    [Fintype ι] [DecidableEq ι] (B : o → Matrix ι ι ℂ) :
    NormedSpace.exp (Matrix.blockDiagonal' B) =
      Matrix.blockDiagonal' (fun k ↦ NormedSpace.exp (B k)) := by
  let φ : o → Matrix ι ι ℂ →+ Matrix (Σ _ : o, ι) (Σ _ : o, ι) ℂ := fun k ↦
    { toFun := fun X ↦ Matrix.blockDiagonal' (Pi.single k X : o → Matrix ι ι ℂ)
      map_zero' := by simp [Matrix.blockDiagonal'_zero]
      map_add' := fun X Y ↦ by rw [Pi.single_add, Matrix.blockDiagonal'_add] }
  have hcont (k : o) : Continuous (φ k) := by
    refine continuous_matrix fun ⟨i, a⟩ ⟨j, b⟩ ↦ ?_
    change Continuous fun X : Matrix ι ι ℂ ↦
      Matrix.blockDiagonal' (Pi.single k X : o → Matrix ι ι ℂ) ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij; simp only [Matrix.blockDiagonal'_apply_eq]
      by_cases hik : i = k
      · subst hik; simp only [Pi.single_eq_same]; exact continuous_id.matrix_elem a b
      · simp only [Pi.single_eq_of_ne hik]; exact continuous_const
    · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hij]; exact continuous_const
  open scoped Matrix.Norms.Operator in
  have hsum_k (k : o) : HasSum
      (fun n : ℕ ↦ φ k ((n.factorial⁻¹ : ℚ) • B k ^ n)) (φ k (NormedSpace.exp (B k))) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (B k)).map (φ k) (hcont k)
  have hsum_eq (C : o → Matrix ι ι ℂ) : (∑ k : o, φ k (C k)) = Matrix.blockDiagonal' C := by
    change (∑ k : o, (Matrix.blockDiagonal'AddMonoidHom (fun _ ↦ ι) (fun _ ↦ ι) ℂ)
      (Pi.single k (C k) : o → Matrix ι ι ℂ)) = Matrix.blockDiagonal' C
    rw [← map_sum]; refine congrArg Matrix.blockDiagonal' ?_
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k
      (fun c _ hc ↦ by simp only [Pi.single_eq_of_ne hc.symm])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp only [Pi.single_eq_same]
  open scoped Matrix.Norms.Operator in
  have hsum : HasSum (fun n : ℕ ↦ ∑ k : o, φ k ((n.factorial⁻¹ : ℚ) • B k ^ n))
      (Matrix.blockDiagonal' fun k ↦ NormedSpace.exp (B k)) := by
    rw [← hsum_eq (fun k ↦ NormedSpace.exp (B k))]; exact hasSum_sum fun k _ ↦ hsum_k k
  open scoped Matrix.Norms.Operator in
  rw [NormedSpace.exp_eq_tsum ℚ]
  refine (hsum.congr_fun fun n ↦ ?_).tsum_eq
  rw [← Matrix.blockDiagonal'_pow, ← Matrix.blockDiagonal'_smul, ← hsum_eq]; rfl

private lemma campbellExp_blockDiagonal' {o ι : Type*} [Fintype o] [DecidableEq o]
    [Fintype ι] [DecidableEq ι] (A H : o → Matrix ι ι ℂ) (t : ℝ) :
    Matrix.campbellExp (Matrix.blockDiagonal' A) (Matrix.blockDiagonal' H) t =
      Matrix.blockDiagonal' (fun k ↦ Matrix.campbellExp (A k) (H k) t) := by
  rw [Matrix.campbellExp_def, drazinInverse_blockDiagonal', ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_smul, exp_blockDiagonal',
    ← Matrix.blockDiagonal'_mul]
  congr 1; funext k; rw [Matrix.campbellExp_def]; rfl

end Helpers

/-! ## Part 1: Hill Eigenvalue Problem for DAEs (`main.tex:344–425`) -/

section HillEigenvalueProblem

/-- Substituting a Floquet form solution `y(t) = exp(α * t) • p(t)` into `A *ᵥ ẏ = J(t) *ᵥ y`
(`main.tex:350–352`). -/
theorem floquet_dae_periodic_part_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (J : ℝ → Matrix ι ι ℂ) (α : ℂ) {p : ℝ → ι → ℂ} (hp : Differentiable ℝ p) :
    IsLinearDAESol A J (fun t ↦ Complex.exp (α * (t : ℂ)) • p t) ↔
      ∀ t : ℝ, A *ᵥ deriv p t + α • (A *ᵥ p t) = J t *ᵥ p t := by
  have hy_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ)) • p s)
      (Complex.exp (α * (t : ℂ)) • (deriv p t + α • p t)) t := by
    rw [hasDerivAt_pi]; intro i
    exact ((hasDerivAt_cexp_mul α t).mul ((hasDerivAt_pi.mp (hp t).hasDerivAt) i)).congr_deriv
      (by simp [Pi.smul_apply, smul_eq_mul]; ring)
  have hy_diff : Differentiable ℝ (fun s : ℝ ↦ Complex.exp (α * (s : ℂ)) • p s) :=
    fun t ↦ (hy_deriv t).differentiableAt
  rw [isLinearDAESol_iff_differentiable_and_deriv]
  refine ⟨fun ⟨_, ha⟩ t ↦ ?_, fun ha ↦ ⟨hy_diff, fun t ↦ ?_⟩⟩
  · have ht := ha t
    rw [(hy_deriv t).deriv, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul] at ht
    exact smul_right_injective (ι → ℂ) (Complex.exp_ne_zero _) ht
  · rw [(hy_deriv t).deriv, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, ha t]

/-- Bi-infinite mass operator `(A_∞ p)_k = A *ᵥ p_k` (`\label{eq:KHDAE:generalizedHill}`). -/
def hillInfMassMul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (p : ℤ → ι → ℂ) :
    ℤ → ι → ℂ := fun k ↦ A *ᵥ p k
theorem hillInfMassMul_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (p : ℤ → ι → ℂ) :
    hillInfMassMul A p = fun k ↦ A *ᵥ p k := by rfl
@[simp] theorem hillInfMassMul_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (p : ℤ → ι → ℂ) (k : ℤ) : hillInfMassMul A p k = A *ᵥ p k := by rfl

/-- Bi-infinite generalized Hill operator
`(H_∞ p)_k = -(i k ω) • (A *ᵥ p_k) + ∑' m, J_{k - m} *ᵥ p_m` (`\label{eq:KHPDAE:hillmat}`). -/
noncomputable def hillInfMatMul {ι : Type*} [Fintype ι] (T : ℝ) (A : Matrix ι ι ℂ)
    (Jcoeff : ℤ → Matrix ι ι ℂ) (p : ℤ → ι → ℂ) : ℤ → ι → ℂ :=
  fun k ↦ -((Complex.I * (k : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ p k)) +
    ∑' m : ℤ, Jcoeff (k - m) *ᵥ p m
theorem hillInfMatMul_def {ι : Type*} [Fintype ι] (T : ℝ) (A : Matrix ι ι ℂ)
    (Jcoeff : ℤ → Matrix ι ι ℂ) (p : ℤ → ι → ℂ) :
    hillInfMatMul T A Jcoeff p = fun k : ℤ ↦
      -((Complex.I * (k : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ p k)) +
        ∑' m : ℤ, Jcoeff (k - m) *ᵥ p m := by rfl
@[simp] theorem hillInfMatMul_apply {ι : Type*} [Fintype ι] (T : ℝ) (A : Matrix ι ι ℂ)
    (Jcoeff : ℤ → Matrix ι ι ℂ) (p : ℤ → ι → ℂ) (k : ℤ) :
    hillInfMatMul T A Jcoeff p k =
      -((Complex.I * (k : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ p k)) +
        ∑' m : ℤ, Jcoeff (k - m) *ᵥ p m := by rfl

/-- Index shift identity `∑' l, J_l *ᵥ p_{k - l} = ∑' m, J_{k - m} *ᵥ p_m`
(`main.tex:357, 364`). -/
theorem hillInfMatMul_eq_tsum_sub {ι : Type*} [Fintype ι] (T : ℝ) (A : Matrix ι ι ℂ)
    (Jcoeff : ℤ → Matrix ι ι ℂ) (p : ℤ → ι → ℂ) (k : ℤ) :
    hillInfMatMul T A Jcoeff p k =
      -((Complex.I * (k : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ p k)) +
        ∑' l : ℤ, Jcoeff l *ᵥ p (k - l) := by
  rw [hillInfMatMul_apply]; congr 1
  exact (tsum_congr fun m ↦ by simp).trans
    ((Equiv.subLeft k).tsum_eq fun l ↦ Jcoeff l *ᵥ p (k - l))

/-- Bi-infinite generalized Hill eigenvalue problem `(354)–(404)` for absolutely convergent
Fourier series `J(t) = ∑' l, exp(i l ω t) J_l` and `p(t) = ∑' m, exp(i m ω t) p_m`. -/
theorem biInfinite_hill_eigen_of_hasSum {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (Jcoeff : ℤ → Matrix ι ι ℂ)
    (p : ℝ → ι → ℂ) (pcoeff : ℤ → ι → ℂ) (α : ℂ)
    (hJ_sum : ∀ i j, Summable (fun l : ℤ ↦ ‖Jcoeff l i j‖))
    (hJ : ∀ t : ℝ, HasSum (fun l : ℤ ↦
      Complex.exp (Complex.I * (l : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) • Jcoeff l) (J t))
    (hp_sum : ∀ j, Summable (fun m : ℤ ↦ ‖pcoeff m j‖))
    (hp_deriv_sum : ∀ j, Summable (fun m : ℤ ↦ ‖(m : ℂ) * pcoeff m j‖))
    (hp : ∀ t : ℝ, HasSum (fun m : ℤ ↦
      Complex.exp (Complex.I * (m : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) • pcoeff m) (p t)) :
    (∀ t : ℝ, A *ᵥ deriv p t + α • (A *ᵥ p t) = J t *ᵥ p t) ↔
      ∀ k : ℤ, α • hillInfMassMul A pcoeff k = hillInfMatMul T A Jcoeff pcoeff k := by
  have : Fact (0 < T) := ⟨hT⟩
  let e_fn (k : ℤ) (t : ℝ) : ℂ :=
    Complex.exp (Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (t : ℂ))
  have he_norm (k : ℤ) (t : ℝ) : ‖e_fn k t‖ = 1 := by
    have hre : Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (t : ℂ) =
        (((k : ℝ) * angularFreq T * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    exact (congrArg norm (congrArg Complex.exp hre)).trans (Complex.norm_exp_ofReal_mul_I _)
  have he_add (a b : ℤ) (t : ℝ) : e_fn a t * e_fn b t = e_fn (a + b) t := by
    dsimp only [e_fn]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hterm_norm (j : ι) (m : ℤ) (y : ℝ) :
      ‖(Complex.I * (m : ℂ) * (angularFreq T : ℂ)) * e_fn m y * pcoeff m j‖ =
        ‖(angularFreq T : ℂ)‖ * ‖(m : ℂ) * pcoeff m j‖ := by
    calc ‖(Complex.I * (m : ℂ) * (angularFreq T : ℂ)) * e_fn m y * pcoeff m j‖
        = ‖Complex.I‖ * ‖(angularFreq T : ℂ)‖ * ‖e_fn m y‖ * ‖(m : ℂ) * pcoeff m j‖ := by
          simp only [← norm_mul]; congr 1; ring
      _ = ‖(angularFreq T : ℂ)‖ * ‖(m : ℂ) * pcoeff m j‖ := by
          rw [Complex.norm_I, he_norm, one_mul, mul_one]
  have hp_entry (t : ℝ) (j : ι) : HasSum (fun m : ℤ ↦ e_fn m t * pcoeff m j) (p t j) := by
    simpa [e_fn, Pi.smul_apply, smul_eq_mul] using Pi.hasSum.mp (hp t) j
  have hp_deriv_entry (t : ℝ) (j : ι) : HasDerivAt (fun s : ℝ ↦ p s j)
      (∑' m : ℤ, (Complex.I * (m : ℂ) * (angularFreq T : ℂ)) * e_fn m t * pcoeff m j) t := by
    have hu : Summable (fun m : ℤ ↦ ‖(angularFreq T : ℂ)‖ * ‖(m : ℂ) * pcoeff m j‖) :=
      (hp_deriv_sum j).mul_left _
    have hfun : (fun s : ℝ ↦ p s j) = fun s ↦ ∑' m : ℤ, e_fn m s * pcoeff m j :=
      funext fun s ↦ (hp_entry s j).tsum_eq.symm
    rw [hfun]
    exact hasDerivAt_tsum hu (fun (m : ℤ) (y : ℝ) ↦ (hasDerivAt_cexp_mul _ y).mul_const _)
      (fun (m : ℤ) (y : ℝ) ↦ (hterm_norm j m y).le) (hp_entry 0 j).summable t
  have hderiv_pi (t : ℝ) : HasDerivAt p (fun j ↦
      ∑' m : ℤ, (Complex.I * (m : ℂ) * (angularFreq T : ℂ)) * e_fn m t * pcoeff m j) t :=
    hasDerivAt_pi.mpr (hp_deriv_entry t)
  have hJ_entry (t : ℝ) (i j : ι) : HasSum (fun l : ℤ ↦ e_fn l t * Jcoeff l i j) (J t i j) := by
    simpa [e_fn, Pi.smul_apply, smul_eq_mul] using Pi.hasSum.mp (Pi.hasSum.mp (hJ t) i) j
  have h_prod_norm (i j : ι) :
      Summable (fun q : ℤ × ℤ ↦ ‖Jcoeff (q.1 - q.2) i j * pcoeff q.2 j‖) := by
    let φ : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun q ↦ (q.1 + q.2, q.2), invFun := fun q ↦ (q.1 - q.2, q.2)
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
    have hφ : (fun q : ℤ × ℤ ↦ ‖Jcoeff (q.1 - q.2) i j * pcoeff q.2 j‖) ∘ φ =
        fun q : ℤ × ℤ ↦ ‖Jcoeff q.1 i j * pcoeff q.2 j‖ := funext fun ⟨_, _⟩ ↦ by simp [φ]
    rw [← φ.summable_iff, hφ]
    simp_rw [Complex.norm_mul]
    exact (hJ_sum i j).mul_of_nonneg (hp_sum j) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have h_prod_sum (i j : ι) :
      Summable (fun k : ℤ ↦ ‖∑' m : ℤ, Jcoeff (k - m) i j * pcoeff m j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_tsum_le_tsum_norm ((h_prod_norm i j).prod_factor k))
      ((h_prod_norm i j).prod)
  have hrhs_hasSum (t : ℝ) (i : ι) : HasSum
      (fun k : ℤ ↦ e_fn k t * (∑' m : ℤ, Jcoeff (k - m) *ᵥ pcoeff m) i) ((J t *ᵥ p t) i) := by
    have hmul_j (j : ι) : J t i j * p t j =
        ∑' k : ℤ, e_fn k t * ∑' m : ℤ, Jcoeff (k - m) i j * pcoeff m j := by
      have hf_norm : Summable fun l : ℤ ↦ ‖e_fn l t * Jcoeff l i j‖ := by
        simpa [Complex.norm_mul, he_norm] using hJ_sum i j
      have hg_norm : Summable fun m : ℤ ↦ ‖e_fn m t * pcoeff m j‖ := by
        simpa [Complex.norm_mul, he_norm] using hp_sum j
      rw [← (hJ_entry t i j).tsum_eq, ← (hp_entry t j).tsum_eq,
        tsum_mul_tsum_of_summable_norm hf_norm hg_norm]
      let ψ : ℤ × ℤ ≃ ℤ × ℤ :=
        { toFun := fun q ↦ (q.1 + q.2, q.2), invFun := fun q ↦ (q.1 - q.2, q.2)
          left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
      have hpt : Summable fun q : ℤ × ℤ ↦
          (e_fn (q.1 - q.2) t * Jcoeff (q.1 - q.2) i j) * (e_fn q.2 t * pcoeff q.2 j) :=
        Summable.of_norm (by simpa [Complex.norm_mul, he_norm] using h_prod_norm i j)
      have hψ_eq : (∑' q : ℤ × ℤ, (e_fn q.1 t * Jcoeff q.1 i j) *
          (e_fn q.2 t * pcoeff q.2 j)) = ∑' q : ℤ × ℤ,
          (e_fn (q.1 - q.2) t * Jcoeff (q.1 - q.2) i j) * (e_fn q.2 t * pcoeff q.2 j) :=
        (ψ.symm.tsum_eq (fun q : ℤ × ℤ ↦ (e_fn q.1 t * Jcoeff q.1 i j) *
          (e_fn q.2 t * pcoeff q.2 j))).symm.trans (tsum_congr fun ⟨k, m⟩ ↦ by simp [ψ])
      rw [hψ_eq, hpt.tsum_prod]
      refine tsum_congr fun k ↦ ?_
      have ht (m : ℤ) : (e_fn (k - m) t * Jcoeff (k - m) i j) * (e_fn m t * pcoeff m j) =
          e_fn k t * (Jcoeff (k - m) i j * pcoeff m j) := by
        calc _ = (e_fn (k - m) t * e_fn m t) * (Jcoeff (k - m) i j * pcoeff m j) := by ring
          _ = _ := by rw [he_add, sub_add_cancel]
      simp_rw [ht]; exact tsum_mul_left
    have hsum_j : ∀ j ∈ Finset.univ, Summable fun k : ℤ ↦
        e_fn k t * ∑' m : ℤ, Jcoeff (k - m) i j * pcoeff m j := fun j _ ↦
      Summable.of_norm (by simpa [Complex.norm_mul, he_norm] using h_prod_sum i j)
    have hrhs_summ : Summable fun k : ℤ ↦
        e_fn k t * (∑' m : ℤ, Jcoeff (k - m) *ᵥ pcoeff m) i := by
      have hbound : Summable fun k : ℤ ↦
          ∑ j : ι, ‖∑' m : ℤ, Jcoeff (k - m) i j * pcoeff m j‖ :=
        summable_sum fun j _ ↦ h_prod_sum i j
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hbound)
      rw [Complex.norm_mul, he_norm, one_mul]
      have hsv : Summable fun m : ℤ ↦ Jcoeff (k - m) *ᵥ pcoeff m := Pi.summable.mpr fun i' ↦
        summable_sum fun j _ ↦ Summable.of_norm ((h_prod_norm i' j).prod_factor k)
      rw [(Pi.hasSum.mp hsv.hasSum i).tsum_eq.symm]
      change ‖∑' m : ℤ, ∑ j : ι, Jcoeff (k - m) i j * pcoeff m j‖ ≤ _
      rw [Summable.tsum_finsetSum fun j _ ↦ Summable.of_norm ((h_prod_norm i j).prod_factor k)]
      exact norm_sum_le _ _
    have htsum : (J t *ᵥ p t) i =
        ∑' k : ℤ, e_fn k t * (∑' m : ℤ, Jcoeff (k - m) *ᵥ pcoeff m) i := by
      simp only [Matrix.mulVec, dotProduct]; simp_rw [hmul_j]
      rw [← Summable.tsum_finsetSum hsum_j]
      refine tsum_congr fun k ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      have hsv : Summable fun m : ℤ ↦ Jcoeff (k - m) *ᵥ pcoeff m := Pi.summable.mpr fun i' ↦
        summable_sum fun j _ ↦ Summable.of_norm ((h_prod_norm i' j).prod_factor k)
      rw [(Pi.hasSum.mp hsv.hasSum i).tsum_eq.symm]
      exact (Summable.tsum_finsetSum fun j _ ↦
        Summable.of_norm ((h_prod_norm i j).prod_factor k)).symm
    rw [htsum]; exact hrhs_summ.hasSum
  have hlhs_hasSum (t : ℝ) (i : ι) : HasSum (fun k : ℤ ↦ e_fn k t *
      (α • hillInfMassMul A pcoeff k +
        (Complex.I * (k : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ pcoeff k)) i)
      ((A *ᵥ deriv p t + α • (A *ᵥ p t)) i) := by
    have hsum_k (j : ι) : Summable fun k : ℤ ↦
        e_fn k t * ((α + Complex.I * (k : ℂ) * (angularFreq T : ℂ)) * pcoeff k j) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (((hp_sum j).mul_left ‖α‖).add ((hp_deriv_sum j).mul_left ‖(angularFreq T : ℂ)‖)))
      rw [Complex.norm_mul, he_norm, one_mul, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (Complex.norm_mul _ _).le ?_)
      have hnk : ‖Complex.I * (k : ℂ) * (angularFreq T : ℂ) * pcoeff k j‖ =
          ‖(angularFreq T : ℂ)‖ * ‖(k : ℂ) * pcoeff k j‖ := by
        simpa [he_norm] using hterm_norm j k t
      exact hnk.le
    have hcomb (j : ι) : deriv p t j + α * p t j = ∑' k : ℤ,
        e_fn k t * ((α + Complex.I * (k : ℂ) * (angularFreq T : ℂ)) * pcoeff k j) := by
      rw [(hderiv_pi t).deriv, ← (hp_entry t j).tsum_eq, ← tsum_mul_left]
      have hsd : Summable fun m : ℤ ↦
          (Complex.I * (m : ℂ) * (angularFreq T : ℂ)) * e_fn m t * pcoeff m j :=
        Summable.of_norm (((hp_deriv_sum j).mul_left ‖(angularFreq T : ℂ)‖).congr fun m ↦
          (hterm_norm j m t).symm)
      rw [← hsd.tsum_add ((hp_entry t j).summable.mul_left α)]
      exact tsum_congr fun k ↦ by ring
    have hlhs_summ : Summable fun k : ℤ ↦ e_fn k t * (α • hillInfMassMul A pcoeff k +
        (Complex.I * (k : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ pcoeff k)) i := by
      have hbound : Summable fun k : ℤ ↦ ∑ j : ι, ‖A i j‖ *
          (‖α‖ * ‖pcoeff k j‖ + ‖(angularFreq T : ℂ)‖ * ‖(k : ℂ) * pcoeff k j‖) :=
        summable_sum fun j _ ↦ (((hp_sum j).mul_left ‖α‖).add
          ((hp_deriv_sum j).mul_left ‖(angularFreq T : ℂ)‖)).mul_left ‖A i j‖
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hbound)
      rw [Complex.norm_mul, he_norm, one_mul, hillInfMassMul_apply, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [show α * (A i j * pcoeff k j) +
          Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (A i j * pcoeff k j) =
          A i j * (α * pcoeff k j + Complex.I * (k : ℂ) * (angularFreq T : ℂ) * pcoeff k j)
          by ring, Complex.norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
        (Complex.norm_mul _ _).le ?_)) (norm_nonneg _)
      simpa [he_norm] using (hterm_norm j k t).le
    have htsum : (A *ᵥ deriv p t + α • (A *ᵥ p t)) i = ∑' k : ℤ, e_fn k t *
        (α • hillInfMassMul A pcoeff k +
          (Complex.I * (k : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ pcoeff k)) i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hsum_kj (j : ι) : Summable fun k : ℤ ↦ e_fn k t *
          (A i j * ((α + Complex.I * (k : ℂ) * (angularFreq T : ℂ)) * pcoeff k j)) :=
        ((hsum_k j).mul_left (A i j)).congr fun k ↦ by ring
      have hterm (j : ι) : A i j * deriv p t j + α * (A i j * p t j) = ∑' k : ℤ, e_fn k t *
          (A i j * ((α + Complex.I * (k : ℂ) * (angularFreq T : ℂ)) * pcoeff k j)) := by
        rw [show A i j * deriv p t j + α * (A i j * p t j) = A i j * (deriv p t j + α * p t j)
          by ring, hcomb j, ← tsum_mul_left]
        exact tsum_congr fun k ↦ by ring
      simp_rw [hterm]
      have hswap : (∑ j : ι, ∑' k : ℤ, e_fn k t *
          (A i j * ((α + Complex.I * (k : ℂ) * (angularFreq T : ℂ)) * pcoeff k j))) =
          ∑' k : ℤ, ∑ j : ι, e_fn k t *
            (A i j * ((α + Complex.I * (k : ℂ) * (angularFreq T : ℂ)) * pcoeff k j)) :=
        (Summable.tsum_finsetSum fun j _ ↦ hsum_kj j).symm
      refine hswap.trans (tsum_congr fun k ↦ ?_)
      rw [← Finset.mul_sum]; congr 1
      simp only [hillInfMassMul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [htsum]; exact hlhs_summ.hasSum
  let c : ℤ → ι → ℂ := fun k ↦ α • hillInfMassMul A pcoeff k - hillInfMatMul T A Jcoeff pcoeff k
  have hc_sum (t : ℝ) (i : ι) :
      HasSum (fun k : ℤ ↦ e_fn k t * c k i) ((A *ᵥ deriv p t + α • (A *ᵥ p t) - J t *ᵥ p t) i) :=
    ((hlhs_hasSum t i).sub (hrhs_hasSum t i)).congr_fun fun k ↦ by
      simp [c, hillInfMatMul_apply, sub_eq_add_neg, mul_add]; ring
  constructor
  · intro heq k; ext i; rw [← sub_eq_zero]; change c k i = 0
    have hzero (x : AddCircle T) : HasSum (fun n : ℤ ↦ fourier n x • c n i) 0 := by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hs := hc_sum t i
      rw [heq t, sub_self, Pi.zero_apply] at hs
      exact hs.congr_fun fun n ↦ by rw [smul_eq_mul, fourier_coe_eq_exp]
    rw [← (by rw [fourierCoeff_const (0 : ℂ), Pi.single_apply]; simp :
      fourierCoeff (fun _ : AddCircle T ↦ (0 : ℂ)) k = 0), fourierCoeff_eq_of_hasSum hzero]
  · intro heq t; ext i; rw [← sub_eq_zero]
    have hc0 (k : ℤ) : c k i = 0 := by dsimp only [c]; rw [heq k, sub_self, Pi.zero_apply]
    have hs := hc_sum t i; simp_rw [hc0, mul_zero] at hs
    exact hs.unique hasSum_zero

/-- Finite-support (`Finset`) equivalence for the bi-infinite generalized Hill eigenvalue problem
(`main.tex:354–404`). -/
theorem biInfinite_hill_eigen_iff_of_finset {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (Jcoeff : ℤ → Matrix ι ι ℂ) (sJ : Finset ℤ)
    (hJ_supp : ∀ l ∉ sJ, Jcoeff l = 0)
    (pcoeff : ℤ → ι → ℂ) (sp : Finset ℤ) (hp_supp : ∀ m ∉ sp, pcoeff m = 0) (α : ℂ) :
    let J : ℝ → Matrix ι ι ℂ := fun t ↦ ∑ l ∈ sJ,
      Complex.exp (Complex.I * (l : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) • Jcoeff l
    let p : ℝ → ι → ℂ := fun t ↦ ∑ m ∈ sp,
      Complex.exp (Complex.I * (m : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) • pcoeff m
    (∀ t : ℝ, A *ᵥ deriv p t + α • (A *ᵥ p t) = J t *ᵥ p t) ↔
      ∀ k : ℤ, α • hillInfMassMul A pcoeff k = hillInfMatMul T A Jcoeff pcoeff k := by
  intro J p
  refine biInfinite_hill_eigen_of_hasSum hT A J Jcoeff p pcoeff α ?_ ?_ ?_ ?_ ?_
  · exact fun i j ↦ summable_of_ne_finset_zero (s := sJ) fun l hl ↦ by simp [hJ_supp l hl]
  · exact fun t ↦ hasSum_sum_of_ne_finset_zero fun l hl ↦ by simp [hJ_supp l hl]
  · exact fun j ↦ summable_of_ne_finset_zero (s := sp) fun m hm ↦ by simp [hp_supp m hm]
  · exact fun j ↦ summable_of_ne_finset_zero (s := sp) fun m hm ↦ by simp [hp_supp m hm]
  · exact fun t ↦ hasSum_sum_of_ne_finset_zero fun m hm ↦ by simp [hp_supp m hm]

/-- Frequency-shift invariance `α ↦ α + i s ω`, `p k ↦ p (k + s)` (`main.tex:420, 289`). -/
theorem hillInf_shift_eigen {ι : Type*} [Fintype ι] (T : ℝ) (A : Matrix ι ι ℂ)
    (Jcoeff : ℤ → Matrix ι ι ℂ) (p : ℤ → ι → ℂ) (α : ℂ) (s : ℤ) :
    (∀ k : ℤ, α • hillInfMassMul A p k = hillInfMatMul T A Jcoeff p k) ↔
      ∀ k : ℤ, (α + Complex.I * (s : ℂ) * (angularFreq T : ℂ)) •
          hillInfMassMul A (fun j ↦ p (j + s)) k =
        hillInfMatMul T A Jcoeff (fun j ↦ p (j + s)) k := by
  have heq (k : ℤ) :
      ((α + Complex.I * (s : ℂ) * (angularFreq T : ℂ)) •
          hillInfMassMul A (fun j ↦ p (j + s)) k =
        hillInfMatMul T A Jcoeff (fun j ↦ p (j + s)) k) ↔
      (α • hillInfMassMul A p (k + s) = hillInfMatMul T A Jcoeff p (k + s)) := by
    have hshift : (∑' m : ℤ, Jcoeff (k - m) *ᵥ p (m + s)) =
        ∑' m : ℤ, Jcoeff ((k + s) - m) *ᵥ p m := by
      rw [← (Equiv.addRight s).tsum_eq fun m ↦ Jcoeff ((k + s) - m) *ᵥ p m]
      refine tsum_congr fun m ↦ ?_
      simp [Equiv.coe_addRight, show (k + s) - (m + s) = k - m by ring]
    have hrot : -((Complex.I * (k : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ p (k + s))) -
        (Complex.I * (s : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ p (k + s)) =
        -((Complex.I * ((k + s : ℤ) : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ p (k + s))) := by
      push_cast; ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [hillInfMassMul_apply, hillInfMatMul_apply, add_smul, hshift]
    constructor
    · intro h
      have h' := congrArg (· - (Complex.I * (s : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ p (k + s))) h
      rwa [add_sub_cancel_right, sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, hrot] at h'
    · intro h
      have h' := congrArg (· + (Complex.I * (s : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ p (k + s))) h
      rw [h']; ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
  exact ⟨fun h k ↦ (heq k).mpr (h (k + s)), fun h k ↦ by
    simpa [sub_add_cancel] using (heq (k - s)).mp (h (k - s))⟩

/-- Truncating `H_∞` to modes supported in `[-N, N]` matches `truncatedHillMatrix`
(`main.tex:401–417`). -/
theorem hillInfMatMul_eq_truncatedHillMatrix_of_support {ι : Type*} [Fintype ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ)
    {p : ℤ → ι → ℂ} (hp : ∀ m : ℤ, m ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) → p m = 0)
    (k : Fin (2 * N + 1)) :
    hillInfMatMul T A (fun l i j ↦ fourierCoeffOn hT (fun t ↦ J t i j) l) p (harmFreq N k) =
      fun i ↦ ((truncatedHillMatrix hT A J N) *ᵥ fun (m, j) ↦ p (harmFreq N m) j) (k, i) := by
  ext i
  change hillInfMatMul T A (fun l ↦ Matrix.of fun i j ↦ fourierCoeffOn hT (fun t ↦ J t i j) l)
    p (harmFreq N k) i = _
  rw [hillInfMatMul_apply]
  have htsum : (∑' m : ℤ, (Matrix.of fun i' j' ↦ fourierCoeffOn hT (fun t ↦ J t i' j')
      (harmFreq N k - m)) *ᵥ p m) =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (Matrix.of fun i' j' ↦ fourierCoeffOn hT (fun t ↦ J t i' j')
          (harmFreq N k - m)) *ᵥ p m :=
    tsum_eq_sum fun m hm ↦ by simp [hp m hm]
  rw [htsum, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    ← Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ)),
    ← (harmFreqEquiv N).sum_comp fun m ↦ ((Matrix.of fun i' j' ↦
      fourierCoeffOn hT (fun t ↦ J t i' j') (harmFreq N k - m.1)) *ᵥ p m.1) i]
  simp only [harmFreqEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    truncatedHillMatrix_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul]
  rw [sub_eq_neg_add]; congr 1
  rw [neg_inj, Finset.sum_eq_single k (fun m _ hmk ↦ Finset.sum_eq_zero fun j _ ↦ by
    simp [hmk.symm]) (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  simp [Finset.mul_sum, mul_assoc]

/-- Block-diagonal lifted mass matrix `A_N := I_{2N+1} ⊗ A` (`main.tex:414`). -/
def liftedMassMatrix {ι : Type*} (N : ℕ) (A : Matrix ι ι ℂ) :
    Matrix (Fin (2 * N + 1) × ι) (Fin (2 * N + 1) × ι) ℂ :=
  (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ) ⊗ₖ A
theorem liftedMassMatrix_def {ι : Type*} (N : ℕ) (A : Matrix ι ι ℂ) :
    liftedMassMatrix N A = (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ) ⊗ₖ A := by rfl
@[simp] theorem liftedMassMatrix_apply {ι : Type*} (N : ℕ) (A : Matrix ι ι ℂ)
    (ki mj : Fin (2 * N + 1) × ι) :
    liftedMassMatrix N A ki mj = if ki.1 = mj.1 then A ki.2 mj.2 else 0 := by
  simp [liftedMassMatrix_def, Matrix.one_apply]

theorem liftedMassMatrix_mulVec {ι : Type*} [Fintype ι] (N : ℕ) (A : Matrix ι ι ℂ)
    (v : Fin (2 * N + 1) × ι → ℂ) (k : Fin (2 * N + 1)) (i : ι) :
    (liftedMassMatrix N A *ᵥ v) (k, i) = ∑ j : ι, A i j * v (k, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftedMassMatrix_apply,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single k (fun m _ hmk ↦ Finset.sum_eq_zero fun j _ ↦ by
    simp [Ne.symm hmk]) (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  simp

/-- When `A = 1`, `liftedMassMatrix N 1 = 1` (`main.tex:410`). -/
@[simp] theorem liftedMassMatrix_one {ι : Type*} [DecidableEq ι] (N : ℕ) :
    liftedMassMatrix N (1 : Matrix ι ι ℂ) = 1 := by
  rw [liftedMassMatrix_def, Matrix.one_kronecker_one]

theorem liftedMassMatrix_ne_zero_iff {ι : Type*} (N : ℕ) (A : Matrix ι ι ℂ) :
    liftedMassMatrix N A ≠ 0 ↔ A ≠ 0 := not_iff_not.mpr ⟨fun h0 ↦ by
  ext i j; simpa using congrFun (congrFun h0 (harmMidIdx N, i)) (harmMidIdx N, j),
  fun hA ↦ by ext ki mj; simp [hA]⟩

/-- Nonzero generalized eigenvectors of `(α A_N, H_N)` force `det(α A_N - H_N) = 0`
(`main.tex:407, 414`). -/
theorem det_sub_eq_zero_of_generalizedEigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) {α : ℂ}
    {v : Fin (2 * N + 1) × ι → ℂ} (hv_ne : v ≠ 0)
    (hv_eig : α • (liftedMassMatrix N A *ᵥ v) = truncatedHillMatrix hT A J N *ᵥ v) :
    (α • liftedMassMatrix N A - truncatedHillMatrix hT A J N).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hv_eig, sub_self]

/-- The Fréchet Jacobian of the HBM residual `R(X)` coincides with `truncatedHillMatrix`
(`main.tex:417`). -/
theorem hbm_jacobian_eq_truncatedHillMatrix {ι : Type*} [Fintype ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (f : ℝ → (ι → ℂ) → (ι → ℂ))
    (J : ℝ → (ι → ℂ) → Matrix ι ι ℂ) (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ)
    {u : Set (Fin (2 * N + 1) × ι → ℂ)} (hu : u ∈ 𝓝 X)
    (hf_cont : ContinuousOn
      (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦ f p.2 (fourierSynthesis N T p.1 p.2))
      (u ×ˢ Set.uIcc (0 : ℝ) T))
    (hf_diff : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ X' ∈ u,
      HasFDerivAt (f t) ((J t (fourierSynthesis N T X' t)).mulVecLin.toContinuousLinearMap)
        (fourierSynthesis N T X' t))
    (hJ_cont : ContinuousOn
      (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦ J p.2 (fourierSynthesis N T p.1 p.2))
      (u ×ˢ Set.uIcc (0 : ℝ) T)) :
    fderiv ℂ (fun X' ↦ hbmResidual hT A f N X') X =
      ((truncatedHillMatrix hT A (fun t ↦ J t (fourierSynthesis N T X t)) N)
        |>.mulVecLin).toContinuousLinearMap :=
  (hasFDerivAt_hbmResidual hT A f J N X hu hf_cont hf_diff hJ_cont).fderiv

end HillEigenvalueProblem

/-! ## Part 2a: Koopman Observable Space and Lifted LTI DAE (`main.tex:426–467`) -/

section KoopmanObservablesAndLiftedDAE

/-- Koopman Fourier observable `g_k(t, y) = exp(-i k ω t) • y` (`\label{KHDAE:observables}`). -/
noncomputable def koopmanBasisObs {ι : Type*} (T : ℝ) (k : ℤ) (t : ℝ) (y : ι → ℂ) : ι → ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) • y
theorem koopmanBasisObs_def {ι : Type*} (T : ℝ) (k : ℤ) :
    koopmanBasisObs (ι := ι) T k = fun (t : ℝ) (y : ι → ℂ) ↦
      Complex.exp (-Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) • y := by rfl
@[simp] theorem koopmanBasisObs_apply {ι : Type*} (T : ℝ) (k : ℤ) (t : ℝ) (y : ι → ℂ) :
    koopmanBasisObs T k t y =
      Complex.exp (-Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) • y := by rfl
theorem koopmanBasisObs_zero_time {ι : Type*} (T : ℝ) (k : ℤ) (y : ι → ℂ) :
    koopmanBasisObs T k 0 y = y := by simp [koopmanBasisObs_apply]
theorem koopmanBasisObs_zero_freq {ι : Type*} (T t : ℝ) (y : ι → ℂ) :
    koopmanBasisObs T 0 t y = y := by simp [koopmanBasisObs_apply]

/-- Infinite-dimensional Koopman observable space `span {g_k | k ∈ ℤ}`
(`\label{KHDAE:observables}`). -/
noncomputable def koopmanObsSpace (T : ℝ) (ι : Type*) :
    Submodule ℂ (ℝ → (ι → ℂ) → (ι → ℂ)) :=
  Submodule.span ℂ (Set.range fun k : ℤ ↦ koopmanBasisObs T k)
theorem koopmanObsSpace_def (T : ℝ) (ι : Type*) :
    koopmanObsSpace T ι = Submodule.span ℂ (Set.range fun k : ℤ ↦ koopmanBasisObs T k) := by rfl
theorem koopmanBasisObs_mem_koopmanObsSpace (T : ℝ) (ι : Type*) (k : ℤ) :
    koopmanBasisObs T k ∈ koopmanObsSpace T ι := Submodule.subset_span ⟨k, rfl⟩

/-- Lie derivative of `g_k(t, y(t))` along differentiable `y` (`main.tex:447`). -/
theorem hasDerivAt_koopmanBasisObs {ι : Type*} (T : ℝ) (k : ℤ)
    {y : ℝ → ι → ℂ} {dy : ι → ℂ} {t : ℝ} (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s : ℝ ↦ koopmanBasisObs T k s (y s))
      ((-Complex.I * (k : ℂ) * (angularFreq T : ℂ)) • koopmanBasisObs T k t (y t) +
        Complex.exp (-Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) • dy) t := by
  have hcexp := hasDerivAt_cexp_mul (-Complex.I * (k : ℂ) * (angularFreq T : ℂ)) t
  rw [hasDerivAt_pi] at hy ⊢; intro i
  exact (hcexp.mul (hy i)).congr_deriv (by
    simp [koopmanBasisObs_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- Lifted infinite-dimensional LTI DAE identity `A *ᵥ ġ_k = (H_∞ g)_k` (`main.tex:450–464`)
for Fourier-expanded `J(t) = ∑' l, exp(i l ω t) J_l`. -/
theorem lifted_dae_basis_identity {ι : Type*} [Fintype ι] (T : ℝ) (A : Matrix ι ι ℂ)
    (J : ℝ → Matrix ι ι ℂ) (Jcoeff : ℤ → Matrix ι ι ℂ) {y : ℝ → ι → ℂ}
    (hy : IsLinearDAESol A J y)
    (hJ : ∀ t : ℝ, HasSum (fun l : ℤ ↦
      Complex.exp (Complex.I * (l : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) • Jcoeff l) (J t))
    (k : ℤ) (t : ℝ) :
    A *ᵥ deriv (fun s : ℝ ↦ koopmanBasisObs T k s (y s)) t =
      hillInfMatMul T A Jcoeff (fun m ↦ koopmanBasisObs T m t (y t)) k := by
  obtain ⟨dy, hdy, hdae⟩ := ((isLinearDAESol_iff A J y).mp hy) t
  rw [(hasDerivAt_koopmanBasisObs T k hdy).deriv, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hdae, hillInfMatMul_eq_tsum_sub]
  have hres : (-Complex.I * (k : ℂ) * (angularFreq T : ℂ)) •
      (A *ᵥ koopmanBasisObs T k t (y t)) =
      -((Complex.I * (k : ℂ) * (angularFreq T : ℂ)) • (A *ᵥ koopmanBasisObs T k t (y t))) := by
    ext i; simp [neg_mul]
  rw [hres]; congr 1
  let L : Matrix ι ι ℂ →L[ℂ] (ι → ℂ) :=
    { toFun := fun M ↦ Complex.exp (-Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) •
        (M *ᵥ y t)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, smul_add]
      map_smul' := fun c M ↦ by rw [Matrix.smul_mulVec, smul_comm, RingHom.id_apply]
      cont := by
        refine continuous_pi fun i ↦ continuous_const.mul ?_
        change Continuous fun M : Matrix ι ι ℂ ↦ ∑ j : ι, M i j * y t j
        exact continuous_finsetSum _
          fun j _ ↦ (continuous_id.matrix_elem i j).mul continuous_const }
  have hL_term (l : ℤ) : L (Complex.exp (Complex.I * (l : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) •
      Jcoeff l) = Jcoeff l *ᵥ koopmanBasisObs T (k - l) t (y t) := by
    ext i
    simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.smul_apply, koopmanBasisObs_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.exp (-Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (l : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * ((k - l : ℤ) : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) *
          (Complex.exp (Complex.I * (l : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) * Jcoeff l i j *
            y t j)
        = (Complex.exp (-Complex.I * (k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * (l : ℂ) * (angularFreq T : ℂ) * (t : ℂ))) *
            (Jcoeff l i j * y t j) := by ring
      _ = _ := by rw [hexp]; ring
  have hsum : L (J t) = ∑' l : ℤ, Jcoeff l *ᵥ koopmanBasisObs T (k - l) t (y t) := by
    have h1 := ((hJ t).map L L.continuous).tsum_eq.symm
    change L (J t) = ∑' l : ℤ, L (Complex.exp (Complex.I * (l : ℂ) * (angularFreq T : ℂ) *
      (t : ℂ)) • Jcoeff l) at h1
    rw [h1]; exact tsum_congr hL_term
  exact hsum

/-- Finite trigonometric polynomial version of `lifted_dae_basis_identity` (`main.tex:450–464`).
-/
theorem lifted_dae_basis_identity_of_finset {ι : Type*} [Fintype ι] (T : ℝ) (A : Matrix ι ι ℂ)
    (Jcoeff : ℤ → Matrix ι ι ℂ) (sJ : Finset ℤ) (hJ_supp : ∀ l ∉ sJ, Jcoeff l = 0)
    {y : ℝ → ι → ℂ} (hy : IsLinearDAESol A (fun t ↦ ∑ l ∈ sJ,
      Complex.exp (Complex.I * (l : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) • Jcoeff l) y)
    (k : ℤ) (t : ℝ) :
    A *ᵥ deriv (fun s : ℝ ↦ koopmanBasisObs T k s (y s)) t =
      hillInfMatMul T A Jcoeff (fun m ↦ koopmanBasisObs T m t (y t)) k :=
  lifted_dae_basis_identity T A _ Jcoeff hy
    (fun s ↦ hasSum_sum_of_ne_finset_zero fun l hl ↦ by simp [hJ_supp l hl]) k t

end KoopmanObservablesAndLiftedDAE

/-! ## Part 2b: Pencil Preconditioning, Campbell–Meyer–Rose DAE, and Schur Form (`468–515`) -/

section PreconditionedPencilAndDrazin

/-- Left-preconditioned lifted mass matrix `Abar := (a A_N - H_N)⁻¹ A_N` (`main.tex:483`). -/
noncomputable def precondLiftedMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    Matrix (Fin (2 * N + 1) × ι) (Fin (2 * N + 1) × ι) ℂ :=
  (a • liftedMassMatrix N A - truncatedHillMatrix hT A J N)⁻¹ * liftedMassMatrix N A
theorem precondLiftedMass_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    precondLiftedMass hT A J N a =
      (a • liftedMassMatrix N A - truncatedHillMatrix hT A J N)⁻¹ *
        liftedMassMatrix N A := by rfl
@[simp] theorem precondLiftedMass_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ)
    (ki mj : Fin (2 * N + 1) × ι) :
    precondLiftedMass hT A J N a ki mj =
      ((a • liftedMassMatrix N A - truncatedHillMatrix hT A J N)⁻¹ *
        liftedMassMatrix N A) ki mj := by rfl

/-- Left-preconditioned truncated Hill matrix `Hbar := (a A_N - H_N)⁻¹ H_N`
(`main.tex:484`). -/
noncomputable def precondHillMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    Matrix (Fin (2 * N + 1) × ι) (Fin (2 * N + 1) × ι) ℂ :=
  (a • liftedMassMatrix N A - truncatedHillMatrix hT A J N)⁻¹ * truncatedHillMatrix hT A J N
theorem precondHillMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    precondHillMatrix hT A J N a =
      (a • liftedMassMatrix N A - truncatedHillMatrix hT A J N)⁻¹ *
        truncatedHillMatrix hT A J N := by rfl
@[simp] theorem precondHillMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ)
    (ki mj : Fin (2 * N + 1) × ι) :
    precondHillMatrix hT A J N a ki mj =
      ((a • liftedMassMatrix N A - truncatedHillMatrix hT A J N)⁻¹ *
        truncatedHillMatrix hT A J N) ki mj := by rfl

/-- Regular pencil preconditioning makes `Abar` and `Hbar` commute (`main.tex:479–486`). -/
theorem commute_precondLifted {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ)
    (hreg : IsUnit (a • liftedMassMatrix N A - truncatedHillMatrix hT A J N)) :
    Commute (precondLiftedMass hT A J N a) (precondHillMatrix hT A J N a) := by
  rw [precondLiftedMass_def, precondHillMatrix_def]
  exact (Matrix.pencil_left_precondition a (liftedMassMatrix N A)
    (truncatedHillMatrix hT A J N) ((Matrix.isUnit_iff_isUnit_det _).mp hreg)).2.1

/-- Regular pencil preconditioning identity `a • Abar - Hbar = 1` (`main.tex:483–485`). -/
theorem precond_pencil_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ)
    (hreg : IsUnit (a • liftedMassMatrix N A - truncatedHillMatrix hT A J N)) :
    a • precondLiftedMass hT A J N a - precondHillMatrix hT A J N a = 1 := by
  rw [precondLiftedMass_def, precondHillMatrix_def]
  exact (Matrix.pencil_left_precondition a (liftedMassMatrix N A)
    (truncatedHillMatrix hT A J N) ((Matrix.isUnit_iff_isUnit_det _).mp hreg)).1

/-- Campbell–Meyer–Rose trajectory classification for the truncated lifted LTI DAE
`\label{eq:KHDAE:truncatedDAE}` (`main.tex:468–498`). -/
theorem lifted_lti_dae_sol_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ)
    (hreg : IsUnit (a • liftedMassMatrix N A - truncatedHillMatrix hT A J N))
    {z : ℝ → Fin (2 * N + 1) × ι → ℂ} (hz : Differentiable ℝ z) :
    (∀ t : ℝ, liftedMassMatrix N A *ᵥ deriv z t = truncatedHillMatrix hT A J N *ᵥ z t) ↔
      ∀ t : ℝ, z t = Matrix.campbellExp (precondLiftedMass hT A J N a)
        (precondHillMatrix hT A J N a) t *ᵥ z 0 := by
  have hpen := (Matrix.eq_campbellExp_mulVec_of_pencil hreg.unit
    hreg.unit_spec.symm).2.2.2 z hz
  simpa only [unit_inv_eq_matrix_inv hreg, ← precondLiftedMass_def,
    ← precondHillMatrix_def] using hpen

/-- Consistent initial-state characterization for the truncated lifted LTI DAE
(`main.tex:469, 497, 541`). -/
theorem lifted_lti_dae_consistent_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ)
    (hreg : IsUnit (a • liftedMassMatrix N A - truncatedHillMatrix hT A J N))
    (z₀ : Fin (2 * N + 1) × ι → ℂ) :
    (∃ z : ℝ → Fin (2 * N + 1) × ι → ℂ, Differentiable ℝ z ∧
        (∀ t : ℝ, liftedMassMatrix N A *ᵥ deriv z t = truncatedHillMatrix hT A J N *ᵥ z t) ∧
        z 0 = z₀) ↔
      (drazinInverse (precondLiftedMass hT A J N a) *
        precondLiftedMass hT A J N a) *ᵥ z₀ = z₀ := by
  have hpen := Matrix.exists_ltiDAESol_iff_of_pencil hreg.unit hreg.unit_spec.symm z₀
  simpa only [unit_inv_eq_matrix_inv hreg, ← precondLiftedMass_def] using hpen

/-- Ordered Schur core–nilpotent Drazin decomposition of `precondLiftedMass`
(`\label{eq:KHDAE:preDrazin}`, `\label{eq:KHDAE:postDrazin}`, `main.tex:502–512, 665–667`). -/
theorem precondLifted_coreNilpotent_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    ∃ (r : ℕ), r ≤ (2 * N + 1) * Fintype.card ι ∧
      ∃ (e : Fin r ⊕ Fin ((2 * N + 1) * Fintype.card ι - r) ≃ Fin (2 * N + 1) × ι)
        (R : Matrix (Fin r) (Fin r) ℂ) (hR : IsUnit R)
        (N_blk : Matrix (Fin ((2 * N + 1) * Fintype.card ι - r))
          (Fin ((2 * N + 1) * Fintype.card ι - r)) ℂ)
        (S : Matrix (Fin (2 * N + 1) × ι) (Fin (2 * N + 1) × ι) ℂ),
        R.IsUpperTriangular ∧ (∀ i : Fin r, R i i ≠ 0) ∧
        N_blk.IsUpperTriangular ∧ (∀ i, N_blk i i = 0) ∧ _root_.IsNilpotent N_blk ∧
        IsUnit S.det ∧
        precondLiftedMass hT A J N a = S * (Matrix.fromBlocks R 0 0 N_blk).reindex e e * S⁻¹ ∧
        drazinInverse (precondLiftedMass hT A J N a) =
          S * (Matrix.fromBlocks (↑hR.unit⁻¹ : Matrix (Fin r) (Fin r) ℂ) 0 0 0).reindex e e *
            S⁻¹ := by
  let eProd : Fin (2 * N + 1) × ι ≃ Fin ((2 * N + 1) * Fintype.card ι) :=
    (Equiv.prodCongrRight (fun _ ↦ Fintype.equivFin ι)).trans finProdFinEquiv
  let X := (precondLiftedMass hT A J N a).reindex eProd eProd
  obtain ⟨r, hr, e, R, hR, N_blk, T₀, hR_tri, hN_tri, hN_diag, hN_nil, hT_det, hX, hdX⟩ :=
    Matrix.exists_coreNilpotent_schur_complex X
  have hR_diag : ∀ i : Fin r, R i i ≠ 0 := by
    have hdet : R.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det R).mp hR).ne_zero
    rw [Matrix.det_of_isUpperTriangular hR_tri, Finset.prod_ne_zero_iff] at hdet
    exact fun i ↦ hdet i (Finset.mem_univ i)
  let eAlg : Matrix (Fin ((2 * N + 1) * Fintype.card ι))
      (Fin ((2 * N + 1) * Fintype.card ι)) ℂ ≃ₐ[ℂ]
      Matrix (Fin (2 * N + 1) × ι) (Fin (2 * N + 1) × ι) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ eProd.symm
  let S : Matrix (Fin (2 * N + 1) × ι) (Fin (2 * N + 1) × ι) ℂ := eAlg T₀
  have hS_det : IsUnit S.det := by simpa [S, eAlg] using hT_det
  have hS_inv : S⁻¹ = eAlg (T₀⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    change eAlg T₀ * eAlg T₀⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv T₀ hT_det, map_one]
  let e' : Fin r ⊕ Fin ((2 * N + 1) * Fintype.card ι - r) ≃ Fin (2 * N + 1) × ι :=
    e.trans eProd.symm
  have hre_sub (M : Matrix (Fin r ⊕ Fin ((2 * N + 1) * Fintype.card ι - r))
      (Fin r ⊕ Fin ((2 * N + 1) * Fintype.card ι - r)) ℂ) :
      eAlg (M.reindex e e) = M.reindex e' e' := by ext a b; simp [eAlg, e']
  have hP_eq : precondLiftedMass hT A J N a = eAlg X := by ext a b; simp [eAlg, X]
  refine ⟨r, hr, e', R, hR, N_blk, S, hR_tri, hR_diag, hN_tri, hN_diag, hN_nil, hS_det, ?_, ?_⟩
  · rw [hP_eq, hX, map_mul, map_mul, hS_inv, hre_sub]
  · rw [hP_eq, ← eAlg.map_drazinInverse, hdX, map_mul, map_mul, hS_inv, hre_sub]

section NormPos

open scoped Matrix.Norms.Operator

/-- Well-definedness and strict positivity of the norm-ratio shift `a = ‖H_N‖ / ‖A_N‖`
(`main.tex:490–492`). -/
theorem norm_div_norm_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ)
    (hH : truncatedHillMatrix hT A J N ≠ 0) (hA : liftedMassMatrix N A ≠ 0) :
    0 < ‖truncatedHillMatrix hT A J N‖ / ‖liftedMassMatrix N A‖ :=
  div_pos (norm_pos_iff.mpr hH) (norm_pos_iff.mpr hA)

end NormPos

end PreconditionedPencilAndDrazin

/-! ## Part 2c: Lifting/Projection Matrices and Main Koopman-Hill Formula (`516–572`) -/

section LiftingProjectionAndMainFormula

/-- Lifting matrix `W_N = [I, I, ..., I]ᵀ` (`main.tex:522, 559`). -/
def koopmanLiftMatrix (N : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix (Fin (2 * N + 1) × ι) ι ℂ :=
  Matrix.of fun (_, i) j ↦ if i = j then 1 else 0
theorem koopmanLiftMatrix_def (N : ℕ) (ι : Type*) [DecidableEq ι] :
    koopmanLiftMatrix N ι = Matrix.of fun (_, i) j ↦ if i = j then (1 : ℂ) else 0 := by rfl
@[simp] theorem koopmanLiftMatrix_apply (N : ℕ) (ι : Type*) [DecidableEq ι]
    (k : Fin (2 * N + 1)) (i j : ι) :
    koopmanLiftMatrix N ι (k, i) j = if i = j then 1 else 0 := by rfl

/-- Projection matrix `C_N = [... 0 I 0 ...]` selecting mode `k = 0` (`harmMidIdx N`)
(`main.tex:532, 556`). -/
def koopmanProjMatrix (N : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix ι (Fin (2 * N + 1) × ι) ℂ :=
  Matrix.of fun i (k, j) ↦ if k = harmMidIdx N ∧ i = j then 1 else 0
theorem koopmanProjMatrix_def (N : ℕ) (ι : Type*) [DecidableEq ι] :
    koopmanProjMatrix N ι =
      Matrix.of fun i (k, j) ↦ if k = harmMidIdx N ∧ i = j then (1 : ℂ) else 0 := by rfl
@[simp] theorem koopmanProjMatrix_apply (N : ℕ) (ι : Type*) [DecidableEq ι]
    (i : ι) (k : Fin (2 * N + 1)) (j : ι) :
    koopmanProjMatrix N ι i (k, j) = if k = harmMidIdx N ∧ i = j then 1 else 0 := by rfl

theorem koopmanLiftMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (y₀ : ι → ℂ)
    (k : Fin (2 * N + 1)) (i : ι) : (koopmanLiftMatrix N ι *ᵥ y₀) (k, i) = y₀ i := by
  simp [Matrix.mulVec, dotProduct]

theorem koopmanLiftMatrix_mulVec_eq_basisObs_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (T : ℝ) (y₀ : ι → ℂ) (k : Fin (2 * N + 1)) :
    (fun i ↦ (koopmanLiftMatrix N ι *ᵥ y₀) (k, i)) =
      koopmanBasisObs T (harmFreq N k) 0 y₀ := by
  ext i; simp [koopmanLiftMatrix_mulVec]

theorem koopmanProjMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (z : Fin (2 * N + 1) × ι → ℂ) (i : ι) :
    (koopmanProjMatrix N ι *ᵥ z) i = z (harmMidIdx N, i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, koopmanProjMatrix_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (harmMidIdx N) (fun k _ hk ↦ Finset.sum_eq_zero fun j _ ↦ by
    simp [hk]) (fun hk ↦ (hk (Finset.mem_univ _)).elim)]
  simp

@[simp] theorem koopmanProjMatrix_mul_liftMatrix (N : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    koopmanProjMatrix N ι * koopmanLiftMatrix N ι = 1 := by
  ext i j; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [koopmanProjMatrix_apply, koopmanLiftMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (harmMidIdx N) (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
    simp [hk]) (fun hk ↦ (hk (Finset.mem_univ _)).elim)]
  simp [Matrix.one_apply, eq_comm]

/-- Koopman–Hill state transition matrix `C_N * campbellExp(Abar, Hbar, t) * W_N`
(`\label{eq:KHDAE:KHmethod}` corrected with time `t`). -/
noncomputable def koopmanHillTrajectory {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) (t : ℝ) :
    Matrix ι ι ℂ :=
  koopmanProjMatrix N ι *
    Matrix.campbellExp (precondLiftedMass hT A J N a) (precondHillMatrix hT A J N a) t *
    koopmanLiftMatrix N ι
theorem koopmanHillTrajectory_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) (t : ℝ) :
    koopmanHillTrajectory hT A J N a t =
      koopmanProjMatrix N ι *
        Matrix.campbellExp (precondLiftedMass hT A J N a) (precondHillMatrix hT A J N a) t *
        koopmanLiftMatrix N ι := by rfl
@[simp] theorem koopmanHillTrajectory_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) (t : ℝ)
    (i j : ι) :
    koopmanHillTrajectory hT A J N a t i j =
      (koopmanProjMatrix N ι *
        Matrix.campbellExp (precondLiftedMass hT A J N a) (precondHillMatrix hT A J N a) t *
        koopmanLiftMatrix N ι) i j := by rfl

/-- Koopman–Hill initial projection approximation `C_N * (Abar^D * Abar) * W_N`
(`main.tex:543`). -/
noncomputable def koopmanHillProj0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    Matrix ι ι ℂ :=
  koopmanProjMatrix N ι *
    (drazinInverse (precondLiftedMass hT A J N a) * precondLiftedMass hT A J N a) *
    koopmanLiftMatrix N ι
theorem koopmanHillProj0_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    koopmanHillProj0 hT A J N a =
      koopmanProjMatrix N ι *
        (drazinInverse (precondLiftedMass hT A J N a) * precondLiftedMass hT A J N a) *
        koopmanLiftMatrix N ι := by rfl
@[simp] theorem koopmanHillProj0_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) (i j : ι) :
    koopmanHillProj0 hT A J N a i j =
      (koopmanProjMatrix N ι *
        (drazinInverse (precondLiftedMass hT A J N a) * precondLiftedMass hT A J N a) *
        koopmanLiftMatrix N ι) i j := by rfl

/-- At `t = 0`, `koopmanHillTrajectory` evaluates to the initial projector `koopmanHillProj0`. -/
theorem koopmanHillTrajectory_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    koopmanHillTrajectory hT A J N a 0 = koopmanHillProj0 hT A J N a := by
  rw [koopmanHillTrajectory_def, Matrix.campbellExp_zero, koopmanHillProj0_def]

/-- Main Koopman–Hill monodromy matrix formula `\label{eq:abstract:mainFormula}`
(`main.tex:550`). -/
noncomputable def koopmanHillMonodromy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    Matrix ι ι ℂ :=
  koopmanHillTrajectory hT A J N a T
theorem koopmanHillMonodromy_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    koopmanHillMonodromy hT A J N a = koopmanHillTrajectory hT A J N a T := by rfl
@[simp] theorem koopmanHillMonodromy_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ) (i j : ι) :
    koopmanHillMonodromy hT A J N a i j = koopmanHillTrajectory hT A J N a T i j := by rfl

/-- The lifted trajectory `z(t) := campbellExp(Abar, Hbar, t) *ᵥ (W_N *ᵥ y₀)` solves the
truncated lifted LTI DAE and recovers `koopmanHillTrajectory` and `koopmanHillMonodromy`
(`main.tex:516–563`). -/
theorem lifted_trajectory_solves_and_projects {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ)
    (hreg : IsUnit (a • liftedMassMatrix N A - truncatedHillMatrix hT A J N)) (y₀ : ι → ℂ) :
    let Abar := precondLiftedMass hT A J N a
    let Hbar := precondHillMatrix hT A J N a
    let z : ℝ → Fin (2 * N + 1) × ι → ℂ :=
      fun t ↦ Matrix.campbellExp Abar Hbar t *ᵥ (koopmanLiftMatrix N ι *ᵥ y₀)
    Differentiable ℝ z ∧
      (∀ t : ℝ, liftedMassMatrix N A *ᵥ deriv z t = truncatedHillMatrix hT A J N *ᵥ z t) ∧
      z 0 = (drazinInverse Abar * Abar) *ᵥ (koopmanLiftMatrix N ι *ᵥ y₀) ∧
      (∀ t : ℝ, koopmanProjMatrix N ι *ᵥ z t = koopmanHillTrajectory hT A J N a t *ᵥ y₀) ∧
      koopmanProjMatrix N ι *ᵥ z 0 = koopmanHillProj0 hT A J N a *ᵥ y₀ ∧
      koopmanProjMatrix N ι *ᵥ z T = koopmanHillMonodromy hT A J N a *ᵥ y₀ := by
  intro Abar Hbar z
  have hdiff : Differentiable ℝ z := Matrix.differentiable_campbellExp_mulVec _ _ _
  have hcamp (t : ℝ) : Matrix.campbellExp Abar Hbar t * (drazinInverse Abar * Abar) =
      Matrix.campbellExp Abar Hbar t := Matrix.campbellExp_mul_drazinInverse_mul_self Abar Hbar t
  have hdae : ∀ t : ℝ, liftedMassMatrix N A *ᵥ deriv z t = truncatedHillMatrix hT A J N *ᵥ z t :=
    (lifted_lti_dae_sol_iff hT A J N a hreg hdiff).mpr fun t ↦ by
      simp only [z, Matrix.campbellExp_zero, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc (Matrix.campbellExp Abar Hbar t), hcamp t]
  have hz0 : z 0 = (drazinInverse Abar * Abar) *ᵥ (koopmanLiftMatrix N ι *ᵥ y₀) := by
    simp only [z, Matrix.campbellExp_zero]
  have hproj (t : ℝ) :
      koopmanProjMatrix N ι *ᵥ z t = koopmanHillTrajectory hT A J N a t *ᵥ y₀ := by
    simp only [z, koopmanHillTrajectory_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]; rfl
  refine ⟨hdiff, hdae, hz0, hproj, ?_, hproj T⟩
  rw [hproj 0, koopmanHillTrajectory_zero]

/-- For `A = 1`, `koopmanHillMonodromy` recovers the ODE Koopman–Hill matrix exponential formula
(`main.tex:514`). -/
theorem koopmanHillMonodromy_eq_ode_of_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (a : ℂ)
    (hreg : IsUnit (a • liftedMassMatrix N (1 : Matrix ι ι ℂ) - truncatedHillMatrix hT 1 J N)) :
    koopmanHillMonodromy hT (1 : Matrix ι ι ℂ) J N a =
      koopmanProjMatrix N ι * NormedSpace.exp ((T : ℂ) • truncatedHillMatrix hT 1 J N) *
        koopmanLiftMatrix N ι := by
  let U := a • (1 : Matrix (Fin (2 * N + 1) × ι) (Fin (2 * N + 1) × ι) ℂ) -
    truncatedHillMatrix hT 1 J N
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp (by simpa [U] using hreg)
  have hinv_u : IsUnit U⁻¹ := ⟨⟨U⁻¹, U, Matrix.nonsing_inv_mul U hdet,
    Matrix.mul_nonsing_inv U hdet⟩, rfl⟩
  have hAbar : precondLiftedMass hT (1 : Matrix ι ι ℂ) J N a = U⁻¹ := by
    rw [precondLiftedMass_def, liftedMassMatrix_one, Matrix.mul_one]
  have hHbar : precondHillMatrix hT (1 : Matrix ι ι ℂ) J N a =
      U⁻¹ * truncatedHillMatrix hT 1 J N := by rw [precondHillMatrix_def, liftedMassMatrix_one]
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hdet
  have hUH : U * (U⁻¹ * truncatedHillMatrix hT 1 J N) = truncatedHillMatrix hT 1 J N := by
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hinv_inv : (U⁻¹)⁻¹ = U := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul U hdet)
  rw [koopmanHillMonodromy_def, koopmanHillTrajectory_def, Matrix.campbellExp_def, hAbar, hHbar,
    drazinInverse_of_isUnit hinv_u, unit_inv_eq_matrix_inv hinv_u, hinv_inv, hUH, hUU,
    Matrix.mul_one]
  rfl

private lemma truncatedHillMatrix_const {ι : Type*}
    {T : ℝ} (hT : 0 < T) (A J₀ : Matrix ι ι ℂ) (N : ℕ) :
    let σ : (Σ _ : Fin (2 * N + 1), ι) ≃ Fin (2 * N + 1) × ι := Equiv.sigmaEquivProd _ _
    liftedMassMatrix N A = (Matrix.blockDiagonal' fun _ : Fin (2 * N + 1) ↦ A).reindex σ σ ∧
      truncatedHillMatrix hT A (fun _ ↦ J₀) N =
        (Matrix.blockDiagonal' fun k : Fin (2 * N + 1) ↦
          J₀ - (Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ)) • A).reindex σ σ := by
  intro σ
  have hσ (k : Fin (2 * N + 1)) (i : ι) : σ.symm (k, i) = ⟨k, i⟩ := rfl
  have hF (i j : ι) (l : ℤ) :
      fourierCoeffOn hT (fun _ : ℝ ↦ J₀ i j) l = if l = 0 then J₀ i j else 0 := by
    have heq : (fun _ : ℝ ↦ J₀ i j) =
        fun t : ℝ ↦ J₀ i j * fourier 0 (t : AddCircle T) := funext fun t ↦ by simp
    rw [heq, fourierCoeffOn.const_mul, fourierCoeffOn_zero_fourier hT 0 l]
    simp [Pi.single_apply]
  constructor
  · ext ⟨k, i⟩ ⟨m, j⟩
    simp only [liftedMassMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, hσ]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm, Matrix.blockDiagonal'_apply_ne _ _ _ hkm]
  · ext ⟨k, i⟩ ⟨m, j⟩
    simp only [truncatedHillMatrix_apply, hF, Matrix.reindex_apply, Matrix.submatrix_apply,
      sub_eq_zero, (harmFreq_injective N).eq_iff, hσ]
    by_cases hkm : k = m
    · subst hkm; simp [smul_eq_mul]
    · simp [hkm, Matrix.blockDiagonal'_apply_ne _ _ _ hkm]

private lemma koopmanProj_mul_blockDiagonal'_mul_lift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (M : Fin (2 * N + 1) → Matrix ι ι ℂ) :
    let σ : (Σ _ : Fin (2 * N + 1), ι) ≃ Fin (2 * N + 1) × ι := Equiv.sigmaEquivProd _ _
    koopmanProjMatrix N ι * (Matrix.blockDiagonal' M).reindex σ σ * koopmanLiftMatrix N ι =
      M (harmMidIdx N) := by
  intro σ; have hσ (k : Fin (2 * N + 1)) (i : ι) : σ.symm (k, i) = ⟨k, i⟩ := rfl
  have hCB (i : ι) (k : Fin (2 * N + 1)) (l : ι) :
      (koopmanProjMatrix N ι * (Matrix.blockDiagonal' M).reindex σ σ) i (k, l) =
        ((Matrix.blockDiagonal' M).reindex σ σ) (harmMidIdx N, i) (k, l) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [koopmanProjMatrix_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (harmMidIdx N) (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [hk']) (fun hk ↦ (hk (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single i (fun l' _ hl' ↦ by simp [hl'.symm])
      (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
    simp
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hCB, koopmanLiftMatrix_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (harmMidIdx N) (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, hσ,
      Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm]) (fun hk ↦ (hk (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl]) (fun hj ↦ (hj (Finset.mem_univ _)).elim)]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, hσ]

/-- Block-diagonal pencil invertibility characterization for constant `J(t) ≡ J₀`. -/
theorem isUnit_lifted_pencil_const_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A J₀ : Matrix ι ι ℂ) (N : ℕ) (a : ℂ) :
    IsUnit (a • liftedMassMatrix N A - truncatedHillMatrix hT A (fun _ ↦ J₀) N) ↔
      ∀ k : Fin (2 * N + 1),
        IsUnit ((a + Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ)) • A - J₀) := by
  let σ : (Σ _ : Fin (2 * N + 1), ι) ≃ Fin (2 * N + 1) × ι := Equiv.sigmaEquivProd _ _
  let eAlg := Matrix.reindexAlgEquiv ℂ ℂ σ
  obtain ⟨hA_blk, hH_blk⟩ := truncatedHillMatrix_const hT A J₀ N
  have hpen : a • liftedMassMatrix N A - truncatedHillMatrix hT A (fun _ ↦ J₀) N =
      eAlg (Matrix.blockDiagonal' fun k : Fin (2 * N + 1) ↦
        (a + Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ)) • A - J₀) := by
    rw [hA_blk, hH_blk]; change a • eAlg _ - eAlg _ = eAlg _
    rw [← map_smul, ← map_sub, ← Matrix.blockDiagonal'_smul, ← Matrix.blockDiagonal'_sub]
    congr 1; congr 1; funext k; ext i j; simp; ring
  rw [hpen, isUnit_map_iff eAlg _, isUnit_blockDiagonal'_iff]

/-- Exact trajectory recovery for all constant-coefficient LTI DAEs `J(t) ≡ J₀` and every `N`. -/
theorem koopmanHillTrajectory_eq_campbellExp_of_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A J₀ : Matrix ι ι ℂ) (N : ℕ) (a : ℂ)
    (hreg : IsUnit (a • liftedMassMatrix N A - truncatedHillMatrix hT A (fun _ ↦ J₀) N))
    (t : ℝ) :
    koopmanHillTrajectory hT A (fun _ ↦ J₀) N a t =
      Matrix.campbellExp ((a • A - J₀)⁻¹ * A) ((a • A - J₀)⁻¹ * J₀) t := by
  let σ : (Σ _ : Fin (2 * N + 1), ι) ≃ Fin (2 * N + 1) × ι := Equiv.sigmaEquivProd _ _
  let eAlg := Matrix.reindexAlgEquiv ℂ ℂ σ
  obtain ⟨hA_blk, hH_blk⟩ := truncatedHillMatrix_const hT A J₀ N
  let Hblk : Fin (2 * N + 1) → Matrix ι ι ℂ :=
    fun k ↦ J₀ - (Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ)) • A
  let Pblk : Fin (2 * N + 1) → Matrix ι ι ℂ := fun k ↦ a • A - Hblk k
  have hP_unit (k : Fin (2 * N + 1)) : IsUnit (Pblk k) := by
    have hk := (isUnit_lifted_pencil_const_iff hT A J₀ N a).mp hreg k
    convert hk using 1; ext i j; simp [Pblk, Hblk]; ring
  have hP_eq : a • liftedMassMatrix N A - truncatedHillMatrix hT A (fun _ ↦ J₀) N =
      eAlg (Matrix.blockDiagonal' Pblk) := by
    rw [hA_blk, hH_blk]; change a • eAlg _ - eAlg (Matrix.blockDiagonal' Hblk) = eAlg _
    rw [← map_smul, ← map_sub, ← Matrix.blockDiagonal'_smul, ← Matrix.blockDiagonal'_sub]; rfl
  have hP_inv : (a • liftedMassMatrix N A - truncatedHillMatrix hT A (fun _ ↦ J₀) N)⁻¹ =
      eAlg (Matrix.blockDiagonal' fun k ↦ (Pblk k)⁻¹) := by
    rw [← inv_blockDiagonal' hP_unit, hP_eq]
    refine Matrix.inv_eq_right_inv ?_
    change eAlg (Matrix.blockDiagonal' Pblk) * eAlg (Matrix.blockDiagonal' Pblk)⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      ((isUnit_blockDiagonal'_iff Pblk).mpr hP_unit)), map_one]
  have hAbar : precondLiftedMass hT A (fun _ ↦ J₀) N a =
      (Matrix.blockDiagonal' fun k ↦ (Pblk k)⁻¹ * A).reindex σ σ := by
    rw [precondLiftedMass_def, hP_inv, hA_blk]
    change eAlg (Matrix.blockDiagonal' fun k ↦ (Pblk k)⁻¹) *
        eAlg (Matrix.blockDiagonal' fun _ ↦ A) = eAlg _
    rw [← map_mul, ← Matrix.blockDiagonal'_mul]
  have hHbar : precondHillMatrix hT A (fun _ ↦ J₀) N a =
      (Matrix.blockDiagonal' fun k ↦ (Pblk k)⁻¹ * Hblk k).reindex σ σ := by
    rw [precondHillMatrix_def, hP_inv, hH_blk]
    change eAlg (Matrix.blockDiagonal' fun k ↦ (Pblk k)⁻¹) *
        eAlg (Matrix.blockDiagonal' Hblk) = eAlg _
    rw [← map_mul, ← Matrix.blockDiagonal'_mul]
  rw [koopmanHillTrajectory_def, hAbar, hHbar, Matrix.campbellExp_reindex,
    campbellExp_blockDiagonal', koopmanProj_mul_blockDiagonal'_mul_lift]
  simp only [Pblk, Hblk, harmFreq_harmMidIdx]; simp

/-- **Exact monodromy recovery for all LTI DAEs** (`J(t) ≡ J₀`) and all harmonic orders `N`
(`main.tex:550`). -/
theorem koopmanHillMonodromy_eq_campbellExp_of_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A J₀ : Matrix ι ι ℂ) (N : ℕ) (a : ℂ)
    (hreg : IsUnit (a • liftedMassMatrix N A - truncatedHillMatrix hT A (fun _ ↦ J₀) N)) :
    koopmanHillMonodromy hT A (fun _ ↦ J₀) N a =
      Matrix.campbellExp ((a • A - J₀)⁻¹ * A) ((a • A - J₀)⁻¹ * J₀) T := by
  rw [koopmanHillMonodromy_def]
  exact koopmanHillTrajectory_eq_campbellExp_of_const hT A J₀ N a hreg T

end LiftingProjectionAndMainFormula

/-! ## Erratum at `main.tex:538` and Non-Degenerate `2 × 2` Singular-DAE Witness (`N = 1`) -/

section ErratumAndWitness

/-- Singular `2 × 2` mass matrix `diag(1, 0)` for the Koopman–Hill DAE witness. -/
def witnessKH_A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
theorem witnessKH_A_def : witnessKH_A = Matrix.diagonal ![1, 0] := by rfl
@[simp] theorem witnessKH_A_apply (i j : Fin 2) :
    witnessKH_A i j = Matrix.diagonal ![(1 : ℂ), 0] i j := by rfl

/-- Non-commuting `2 × 2` right-hand side `[[ -1, 0 ], [ 2, -1 ]]` imposing `x₁ = 2 x₀`. -/
def witnessKH_J (_t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 2, -1]
theorem witnessKH_J_def (t : ℝ) : witnessKH_J t = !![-1, 0; 2, -1] := by rfl
@[simp] theorem witnessKH_J_apply (t : ℝ) (i j : Fin 2) :
    witnessKH_J t i j = (!![(-1 : ℂ), 0; 2, -1]) i j := by rfl

private lemma witnessKH_pencil_isUnit {T : ℝ} (hT : 0 < T) (N : ℕ) :
    IsUnit ((2 : ℂ) • liftedMassMatrix N witnessKH_A -
      truncatedHillMatrix hT witnessKH_A witnessKH_J N) := by
  let J₀ : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 2, -1]
  rw [show witnessKH_J = fun _ ↦ J₀ from funext witnessKH_J_def, isUnit_lifted_pencil_const_iff]
  intro k
  let c : ℂ := 3 + Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ)
  have hc_ne : c ≠ 0 := fun h ↦ by have hre := congrArg Complex.re h; simp [c] at hre
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![c, 0; -2, 1]
  let Minv : Matrix (Fin 2) (Fin 2) ℂ := !![c⁻¹, 0; 2 * c⁻¹, 1]
  have hMeq : (2 + Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ)) • witnessKH_A -
      J₀ = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessKH_A_def, J₀, c, M]; ring
  rw [hMeq]; refine ⟨⟨M, Minv, ?_, ?_⟩, rfl⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two, hc_ne]

private lemma witnessKH_const_drazin :
    let J₀ : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 2, -1]
    ((2 : ℂ) • witnessKH_A - J₀)⁻¹ * witnessKH_A = !![(3 : ℂ)⁻¹, 0; 2 * (3 : ℂ)⁻¹, 0] ∧
      ((2 : ℂ) • witnessKH_A - J₀)⁻¹ * J₀ = !![-(3 : ℂ)⁻¹, 0; 4 * (3 : ℂ)⁻¹, -1] ∧
      drazinInverse !![(3 : ℂ)⁻¹, 0; 2 * (3 : ℂ)⁻¹, 0] = !![3, 0; 6, 0] := by
  intro J₀
  let P₀ : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; -2, 1]
  let P₀inv : Matrix (Fin 2) (Fin 2) ℂ := !![(3 : ℂ)⁻¹, 0; 2 * (3 : ℂ)⁻¹, 1]
  have hP₀ : (2 : ℂ) • witnessKH_A - J₀ = P₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessKH_A_def, J₀, P₀]; norm_num
  have hP₀inv : P₀⁻¹ = P₀inv := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, P₀inv, Matrix.mul_apply, Fin.sum_univ_two])
  have hA₀ : ((2 : ℂ) • witnessKH_A - J₀)⁻¹ * witnessKH_A =
      !![(3 : ℂ)⁻¹, 0; 2 * (3 : ℂ)⁻¹, 0] := by
    rw [hP₀, hP₀inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₀inv, witnessKH_A_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hH₀ : ((2 : ℂ) • witnessKH_A - J₀)⁻¹ * J₀ = !![-(3 : ℂ)⁻¹, 0; 4 * (3 : ℂ)⁻¹, -1] := by
    rw [hP₀, hP₀inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₀inv, J₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  let D₀ : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 6, 0]
  have hD₀ : IsDrazinInverseOf (!![(3 : ℂ)⁻¹, 0; 2 * (3 : ℂ)⁻¹, 0]) D₀ 1 := by
    refine isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [D₀, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [pow_one]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D₀, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hA₀, hH₀, hD₀.eq_drazinInverse.symm⟩

private lemma witnessKH_proj0_eq {T : ℝ} (hT : 0 < T) (N : ℕ) :
    koopmanHillProj0 hT witnessKH_A witnessKH_J N 2 = !![1, 0; 2, 0] := by
  let J₀ : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 2, -1]
  obtain ⟨hA₀, _, hD₀⟩ := witnessKH_const_drazin
  rw [← koopmanHillTrajectory_zero,
    show witnessKH_J = fun _ ↦ J₀ from funext witnessKH_J_def,
    koopmanHillTrajectory_eq_campbellExp_of_const hT witnessKH_A J₀ N 2
      (witnessKH_pencil_isUnit hT N) 0, Matrix.campbellExp_zero, hA₀, hD₀]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private lemma witnessKH_monodromy_eq {T : ℝ} (hT : 0 < T) (N : ℕ) :
    koopmanHillMonodromy hT witnessKH_A witnessKH_J N 2 =
      Complex.exp (-(T : ℂ)) • !![1, 0; 2, 0] := by
  let J₀ : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 2, -1]
  let K : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; -2, 0]
  obtain ⟨hA₀, hH₀, hD₀⟩ := witnessKH_const_drazin
  rw [koopmanHillMonodromy_def,
    show witnessKH_J = fun _ ↦ J₀ from funext witnessKH_J_def,
    koopmanHillTrajectory_eq_campbellExp_of_const hT witnessKH_A J₀ N 2
      (witnessKH_pencil_isUnit hT N) T, Matrix.campbellExp_def, hA₀, hH₀, hD₀]
  have hDH : (!![(3 : ℂ), 0; 6, 0]) * !![-(3 : ℂ)⁻¹, 0; 4 * (3 : ℂ)⁻¹, -1] = K := by
    ext i j; (fin_cases i <;> fin_cases j <;>
      simp [K, Matrix.mul_apply, Fin.sum_univ_two]); norm_num
  have hDA : (!![(3 : ℂ), 0; 6, 0]) * !![(3 : ℂ)⁻¹, 0; 2 * (3 : ℂ)⁻¹, 0] = !![1, 0; 2, 0] := by
    ext i j; (fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]); norm_num
  rw [hDH, hDA]
  let S₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 2, 1]
  let S₀inv : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -2, 1]
  have hSS : S₀ * S₀inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S₀, S₀inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : (T : ℂ) • K = S₀ * (Matrix.diagonal ![-(T : ℂ), 0]) * S₀inv := by
    ext i j; (fin_cases i <;> fin_cases j <;>
      simp [K, S₀, S₀inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]); ring
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    { val := S₀, inv := S₀inv, val_inv := hSS,
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
        simp [S₀, S₀inv, Matrix.mul_apply, Fin.sum_univ_two] }
  have hexp_conj : NormedSpace.exp (S₀ * Matrix.diagonal ![-(T : ℂ), 0] * S₀inv) =
      S₀ * NormedSpace.exp (Matrix.diagonal ![-(T : ℂ), 0]) * S₀inv := by
    simpa [u, Units.conjAlgEquiv_apply] using
      Matrix.exp_units_conj u (Matrix.diagonal ![-(T : ℂ), 0])
  change NormedSpace.exp ((T : ℂ) • K) * !![1, 0; 2, 0] = _
  rw [hconj, hexp_conj, Matrix.exp_diagonal]
  ext i j; (fin_cases i <;> fin_cases j <;>
    simp [S₀, S₀inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      Pi.exp_def, ← Complex.exp_eq_exp_ℂ]); ring

/-- **Erratum (`main.tex:538`, `\label{eq:KHDAE:KHmethod}`)**: the right-hand side of `(538)` uses
fixed period `T` rather than time `t` inside `exp(Abar^D Hbar ·)`, so evaluating `(538)` at
`t = 0` gives `koopmanHillProj0 ≠ koopmanHillMonodromy` for every `T > 0`. -/
theorem erratum_kh_trajectory_time_ne_period {T : ℝ} (hT : 0 < T) (N : ℕ) :
    let y₀ : Fin 2 → ℂ := ![1, 0]
    IsUnit ((2 : ℂ) • liftedMassMatrix N witnessKH_A -
        truncatedHillMatrix hT witnessKH_A witnessKH_J N) ∧
      koopmanHillTrajectory hT witnessKH_A witnessKH_J N 2 0 =
        koopmanHillProj0 hT witnessKH_A witnessKH_J N 2 ∧
      koopmanHillTrajectory hT witnessKH_A witnessKH_J N 2 0 *ᵥ y₀ ≠
        koopmanHillMonodromy hT witnessKH_A witnessKH_J N 2 *ᵥ y₀ ∧
      koopmanHillProj0 hT witnessKH_A witnessKH_J N 2 ≠
        koopmanHillMonodromy hT witnessKH_A witnessKH_J N 2 := by
  intro y₀
  have hne1 : Complex.exp (-(T : ℂ)) ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_re, Complex.one_re, Real.exp_eq_one_iff] at hre
    linarith
  have hv_ne : koopmanHillTrajectory hT witnessKH_A witnessKH_J N 2 0 *ᵥ y₀ ≠
      koopmanHillMonodromy hT witnessKH_A witnessKH_J N 2 *ᵥ y₀ := by
    intro h; have h0 := congrFun h 0
    rw [koopmanHillTrajectory_zero, witnessKH_proj0_eq hT N, witnessKH_monodromy_eq hT N] at h0
    simp only [y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero, mul_one] at h0
    exact hne1 h0.symm
  refine ⟨witnessKH_pencil_isUnit hT N, koopmanHillTrajectory_zero hT _ _ N 2, hv_ne, ?_⟩
  intro hmat; apply hv_ne; rw [koopmanHillTrajectory_zero, hmat]

/-- Concrete non-degenerate `2 × 2` singular DAE (`A = diag(1, 0)`) witness at `N = 1`,
`T = 2π`, `a = 2`: verifies non-commutativity of `(A, J₀)`, pencil regularity, explicit `6 × 6`
ordered Schur/Drazin decomposition, `koopmanHillProj0`, `koopmanHillMonodromy`, nonzero Floquet
multiplier `exp(-2π)` + projection multiplier `0`, and the `main.tex:538` `t = 0` vs `T`
discrepancy. -/
theorem witness_koopmanHill_singular_dae :
    let hT := Real.two_pi_pos
    let Abar := precondLiftedMass hT witnessKH_A witnessKH_J 1 2
    let M₀ := koopmanHillMonodromy hT witnessKH_A witnessKH_J 1 2
    let P₀ := koopmanHillProj0 hT witnessKH_A witnessKH_J 1 2
    witnessKH_A.det = 0 ∧ witnessKH_A ≠ 0 ∧ witnessKH_A ≠ 1 ∧
      ¬ Commute witnessKH_A (witnessKH_J 0) ∧
      IsUnit ((2 : ℂ) • liftedMassMatrix 1 witnessKH_A -
        truncatedHillMatrix hT witnessKH_A witnessKH_J 1) ∧
      (∃ (e : Fin 3 ⊕ Fin 3 ≃ Fin 3 × Fin 2) (R : Matrix (Fin 3) (Fin 3) ℂ) (hR : IsUnit R)
        (S : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ),
        R.IsUpperTriangular ∧ (∀ i : Fin 3, R i i ≠ 0) ∧ IsUnit S.det ∧
        Abar = S * (Matrix.fromBlocks R 0 0 (0 : Matrix (Fin 3) (Fin 3) ℂ)).reindex e e * S⁻¹ ∧
        drazinInverse Abar =
          S * (Matrix.fromBlocks (↑hR.unit⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) 0 0
            (0 : Matrix (Fin 3) (Fin 3) ℂ)).reindex e e * S⁻¹) ∧
      P₀ = !![1, 0; 2, 0] ∧
      M₀ = Complex.exp (-(2 * Real.pi : ℂ)) • !![1, 0; 2, 0] ∧
      M₀.charpoly = (Polynomial.X - Polynomial.C (Complex.exp (-(2 * Real.pi : ℂ)))) *
        Polynomial.X ∧
      Complex.exp (-(2 * Real.pi : ℂ)) ≠ 0 ∧
      Complex.exp (-(2 * Real.pi : ℂ)) ∈ spectrum ℂ M₀ ∧
      (0 : ℂ) ∈ spectrum ℂ M₀ ∧
      koopmanHillTrajectory hT witnessKH_A witnessKH_J 1 2 0 ≠ M₀ := by
  intro hT Abar M₀ P₀
  have hdet : witnessKH_A.det = 0 := by simp [witnessKH_A_def]
  have hne0 : witnessKH_A ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [witnessKH_A_def] at this
  have hne1 : witnessKH_A ≠ 1 := fun h ↦ by
    have := congrFun (congrFun h 1) 1; simp [witnessKH_A_def] at this
  have hncomm : ¬ Commute witnessKH_A (witnessKH_J 0) := fun hc ↦ by
    have h10 := congrFun (congrFun hc.eq 1) 0
    simp [witnessKH_A_def, witnessKH_J_def, Matrix.mul_apply, Fin.sum_univ_two] at h10
  have hreg := witnessKH_pencil_isUnit hT 1
  have hP0_eq : P₀ = !![1, 0; 2, 0] := witnessKH_proj0_eq hT 1
  have hM0_eq : M₀ = Complex.exp (-(2 * Real.pi : ℂ)) • !![1, 0; 2, 0] := by
    simpa [M₀] using witnessKH_monodromy_eq hT 1
  have hchar : M₀.charpoly =
      (Polynomial.X - Polynomial.C (Complex.exp (-(2 * Real.pi : ℂ)))) * Polynomial.X := by
    rw [hM0_eq, Matrix.charpoly_fin_two]; simp [Matrix.trace, Matrix.det_fin_two]; ring
  have hne_exp : Complex.exp (-(2 * Real.pi : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hmem_exp : Complex.exp (-(2 * Real.pi : ℂ)) ∈ spectrum ℂ M₀ := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def]; simp
  have hmem_zero : (0 : ℂ) ∈ spectrum ℂ M₀ := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def]; simp
  have hschur : ∃ (e : Fin 3 ⊕ Fin 3 ≃ Fin 3 × Fin 2)
      (R : Matrix (Fin 3) (Fin 3) ℂ) (hR : IsUnit R)
      (S : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ),
      R.IsUpperTriangular ∧ (∀ i : Fin 3, R i i ≠ 0) ∧ IsUnit S.det ∧
      Abar = S * (Matrix.fromBlocks R 0 0 (0 : Matrix (Fin 3) (Fin 3) ℂ)).reindex e e * S⁻¹ ∧
      drazinInverse Abar =
        S * (Matrix.fromBlocks (↑hR.unit⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) 0 0
          (0 : Matrix (Fin 3) (Fin 3) ℂ)).reindex e e * S⁻¹ := by
    let σ : (Σ _ : Fin 3, Fin 2) ≃ Fin 3 × Fin 2 := Equiv.sigmaEquivProd _ _
    let eAlg := Matrix.reindexAlgEquiv ℂ ℂ σ
    have hσ (k : Fin 3) (i : Fin 2) : σ.symm (k, i) = ⟨k, i⟩ := rfl
    let c : Fin 3 → ℂ :=
      fun k ↦ 3 + Complex.I * (harmFreq 1 k : ℂ) * (angularFreq (2 * Real.pi) : ℂ)
    let d : Fin 3 → ℂ := fun k ↦ (c k)⁻¹
    have hc_ne (k : Fin 3) : c k ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp [c] at hre
    have hd_ne (k : Fin 3) : d k ≠ 0 := inv_ne_zero (hc_ne k)
    have hcd (k : Fin 3) : c k * d k = 1 := mul_inv_cancel₀ (hc_ne k)
    have hdc (k : Fin 3) : d k * c k = 1 := inv_mul_cancel₀ (hc_ne k)
    let R : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal d
    have hR_tri : R.IsUpperTriangular := fun i j hij ↦ by
      by_cases h : i = j
      · exact absurd h hij.ne'
      · simp [R, h]
    have hR_det : IsUnit R.det := by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun k _ ↦ hd_ne k
    have hR : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr hR_det
    let S₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 2, 1]
    let S₀inv : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -2, 1]
    have hS₀ : S₀ * S₀inv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S₀, S₀inv, Matrix.mul_apply, Fin.sum_univ_two]
    let S : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
      (Matrix.blockDiagonal' fun _ : Fin 3 ↦ S₀).reindex σ σ
    let Sinv : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
      (Matrix.blockDiagonal' fun _ : Fin 3 ↦ S₀inv).reindex σ σ
    have hSSinv : S * Sinv = 1 := by
      change eAlg (Matrix.blockDiagonal' fun _ ↦ S₀) *
          eAlg (Matrix.blockDiagonal' fun _ ↦ S₀inv) = 1
      rw [← map_mul, ← Matrix.blockDiagonal'_mul,
        show (fun _ : Fin 3 ↦ S₀ * S₀inv) = 1 from funext fun _ ↦ hS₀,
        Matrix.blockDiagonal'_one, map_one]
    have hSinv_eq : S⁻¹ = Sinv := Matrix.inv_eq_right_inv hSSinv
    have hS_det : IsUnit S.det := by
      have h1 : S.det * Sinv.det = 1 := by rw [← Matrix.det_mul, hSSinv, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
    let e : Fin 3 ⊕ Fin 3 ≃ Fin 3 × Fin 2 :=
      { toFun := Sum.elim (fun k ↦ (k, 0)) (fun k ↦ (k, 1))
        invFun := fun (k, i) ↦ if i = 0 then Sum.inl k else Sum.inr k
        left_inv := fun x ↦ by rcases x with k | k <;> simp
        right_inv := fun (k, i) ↦ by fin_cases i <;> simp }
    have hAbar_blk : Abar =
        eAlg (Matrix.blockDiagonal' fun k : Fin 3 ↦ !![d k, 0; 2 * d k, 0]) := by
      let J₀ : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 2, -1]
      obtain ⟨hA_blk, hH_blk⟩ := truncatedHillMatrix_const hT witnessKH_A J₀ 1
      let Hblk : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
        J₀ - (Complex.I * (harmFreq 1 k : ℂ) * (angularFreq (2 * Real.pi) : ℂ)) • witnessKH_A
      let Pblk : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ (2 : ℂ) • witnessKH_A - Hblk k
      have hMc (k : Fin 3) : Pblk k = !![c k, 0; -2, 1] := by
        ext i j; (fin_cases i <;> fin_cases j <;>
          simp [Pblk, Hblk, J₀, c, witnessKH_A_def]); ring
      have hP_unit (k : Fin 3) : IsUnit (Pblk k) := by
        refine ⟨⟨Pblk k, !![d k, 0; 2 * d k, 1], ?_, ?_⟩, rfl⟩
        · rw [hMc k]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, hcd k]
        · rw [hMc k]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, hdc k]
      have hP_inv_k (k : Fin 3) : (Pblk k)⁻¹ = !![d k, 0; 2 * d k, 1] := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hMc k]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hcd k]
      have hP_eq : (2 : ℂ) • liftedMassMatrix 1 witnessKH_A -
          truncatedHillMatrix hT witnessKH_A witnessKH_J 1 =
          eAlg (Matrix.blockDiagonal' Pblk) := by
        rw [show witnessKH_J = fun _ ↦ J₀ from funext witnessKH_J_def, hA_blk, hH_blk]
        change (2 : ℂ) • eAlg _ - eAlg (Matrix.blockDiagonal' Hblk) = eAlg _
        rw [← map_smul, ← map_sub, ← Matrix.blockDiagonal'_smul, ← Matrix.blockDiagonal'_sub]; rfl
      have hP_inv : ((2 : ℂ) • liftedMassMatrix 1 witnessKH_A -
          truncatedHillMatrix hT witnessKH_A witnessKH_J 1)⁻¹ =
          eAlg (Matrix.blockDiagonal' fun k ↦ (Pblk k)⁻¹) := by
        rw [← inv_blockDiagonal' hP_unit, hP_eq]; refine Matrix.inv_eq_right_inv ?_
        change eAlg (Matrix.blockDiagonal' Pblk) * eAlg (Matrix.blockDiagonal' Pblk)⁻¹ = 1
        rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          ((isUnit_blockDiagonal'_iff Pblk).mpr hP_unit)), map_one]
      have hmul_k (k : Fin 3) : (Pblk k)⁻¹ * witnessKH_A = !![d k, 0; 2 * d k, 0] := by
        rw [hP_inv_k k]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [witnessKH_A_def, Matrix.mul_apply, Fin.sum_univ_two]
      change precondLiftedMass hT witnessKH_A witnessKH_J 1 2 = _
      rw [precondLiftedMass_def, hP_inv, hA_blk]
      change eAlg (Matrix.blockDiagonal' fun k ↦ (Pblk k)⁻¹) *
          eAlg (Matrix.blockDiagonal' fun _ ↦ witnessKH_A) = _
      rw [← map_mul, ← Matrix.blockDiagonal'_mul]
      congr 1; congr 1; funext k; exact hmul_k k
    have hAbar_eq : Abar =
        S * (Matrix.fromBlocks R 0 0 (0 : Matrix (Fin 3) (Fin 3) ℂ)).reindex e e * S⁻¹ := by
      rw [hAbar_blk, hSinv_eq]
      have hfb_blk : (Matrix.fromBlocks R 0 0 (0 : Matrix (Fin 3) (Fin 3) ℂ)).reindex e e =
          eAlg (Matrix.blockDiagonal' fun k : Fin 3 ↦ !![d k, 0; 0, 0]) := by
        ext ⟨k, i⟩ ⟨m, j⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eAlg,
          Matrix.coe_reindexAlgEquiv, hσ]
        by_cases hkm : k = m
        · subst hkm; fin_cases i <;> fin_cases j <;>
            simp [e, R, Matrix.blockDiagonal'_apply_eq]
        · fin_cases i <;> fin_cases j <;>
            simp [e, R, Matrix.blockDiagonal'_apply_ne _ _ _ hkm, hkm]
      rw [hfb_blk]
      change eAlg (Matrix.blockDiagonal' fun k ↦ !![d k, 0; 2 * d k, 0]) =
          eAlg (Matrix.blockDiagonal' fun _ ↦ S₀) *
            eAlg (Matrix.blockDiagonal' fun k ↦ !![d k, 0; 0, 0]) *
            eAlg (Matrix.blockDiagonal' fun _ ↦ S₀inv)
      rw [← map_mul, ← map_mul, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
      congr 1; congr 1; funext k
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S₀, S₀inv, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨e, R, hR, S, hR_tri, fun i ↦ by simpa [R] using hd_ne i, hS_det, hAbar_eq, ?_⟩
    exact Matrix.drazinInverse_eq_conj_reindex_fromBlocks_zero_offDiag e hS_det hR
      IsNilpotent.zero hAbar_eq
  exact ⟨hdet, hne0, hne1, hncomm, hreg, hschur, hP0_eq, hM0_eq, hchar, hne_exp, hmem_exp,
    hmem_zero, by simpa only [koopmanHillTrajectory_zero] using
      (erratum_kh_trajectory_time_ne_period hT 1).2.2.2⟩

end ErratumAndWitness

end Papers.arxiv_2607_17339
