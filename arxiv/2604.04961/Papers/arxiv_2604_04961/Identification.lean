module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Vallarino,
   "Identification and Inference in Nonlinear Dynamic Network Models",
   arXiv:2604.04961 (v1), https://arxiv.org/abs/2604.04961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2604_04961.Defs
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear Network Dynamics: Contraction, Observational Equivalence, and Identification

This module formalizes Sections 2--4 of Diego Vallarino,
*"Identification and Inference in Nonlinear Dynamic Network Models"* (`arXiv:2604.04961v1`,
`main.tex`), including contraction fixed-point existence, Fréchet
linearization, observational equivalence, discrete Lyapunov solvability, and exact counterexamples
and sharp repairs for Proposition 3.3 and Theorems 4.1, 4.2, and 4.3.

## Main declarations

- **Section 2 (Contraction and Fréchet linearization)**:
  `Papers.«arxiv-2604.04961».nonlinearNetworkStep_lipschitz`,
  `Papers.«arxiv-2604.04961».existsUnique_fixedPoint_nonlinearNetworkStep`,
  `Papers.«arxiv-2604.04961».hasFDerivAt_nonlinearNetworkStep`.
- **Section 3 (Observational equivalence — Propositions 3.2 and 3.3)**:
  `Papers.«arxiv-2604.04961».prop_3_2_linearObservationallyEquivalent`,
  `Papers.«arxiv-2604.04961».eq_of_effectiveOperator_eq`,
  `Papers.«arxiv-2604.04961».prop_3_3_counterexample_noncommuting_Df`,
  `Papers.«arxiv-2604.04961».prop_3_3_counterexample_stationary_cov`,
  `Papers.«arxiv-2604.04961».prop_3_3_charpoly_and_spectrum_invariant`,
  `Papers.«arxiv-2604.04961».prop_3_3_orthogonal_pathLaw_equivariance`.
- **Section 4 (Discrete Lyapunov uniqueness and identification — Theorems 4.1, 4.2, 4.3)**:
  `Papers.«arxiv-2604.04961».existsUnique_posDef_discreteLyapunovSol`,
  `Papers.«arxiv-2604.04961».thm_4_1_counterexample_exchangeable_A`,
  `Papers.«arxiv-2604.04961».thm_4_1_counterexample_lag1_identifies`,
  `Papers.«arxiv-2604.04961».thm_4_1_permutation_nonidentification`,
  `Papers.«arxiv-2604.04961».thm_4_1_orthogonal_lyapunov_nonidentification`,
  `Papers.«arxiv-2604.04961».thm_4_2_and_4_3_counterexample`,
  `Papers.«arxiv-2604.04961».thm_4_2_symmetric_spatial_spectrum_identified`,
  `Papers.«arxiv-2604.04961».thm_4_3_dynamic_moment_identified`,
  `Papers.«arxiv-2604.04961».spectralDispersion_pos_of_ne`,
  `Papers.«arxiv-2604.04961».exchangeableMatrix_eigenvalues_subset`,
  `Papers.«arxiv-2604.04961».not_spatialCovOperator_eq_exchangeable_of_three_eigenvalues`.

## Source correspondence

- Section 2 (`\label{eq:2.nonlinear_network}`, `\label{eq:2.jacobian}`,
  `\label{eq:2.linearization}`, `\label{eq:2.operator_B}`):
  `nonlinearNetworkStep_lipschitz`, `existsUnique_fixedPoint_nonlinearNetworkStep`,
  `hasFDerivAt_nonlinearNetworkStep`.
- Section 3 (`\label{eq:3.obs_equiv}`, `\label{eq:3.same_operator}`, `\label{eq:3.spectral}`,
  `\label{eq:3.spectral_B}`): `prop_3_2_linearObservationallyEquivalent`,
  `eq_of_effectiveOperator_eq`, `prop_3_3_counterexample_noncommuting_Df`,
  `prop_3_3_counterexample_stationary_cov`, `prop_3_3_charpoly_and_spectrum_invariant`,
  `prop_3_3_orthogonal_pathLaw_equivariance`.
- Section 4 (`\label{eq:4.lyapunov}`, `\label{eq:4.exchangeable}`, `\label{eq:4.permutation}`,
  `\label{eq:4.similarity}`, `\label{eq:spec_mech_sigma}`, `\label{eq:spec_dispersion}`):
  `existsUnique_posDef_discreteLyapunovSol`, `thm_4_1_counterexample_exchangeable_A`,
  `thm_4_1_counterexample_lag1_identifies`, `thm_4_1_permutation_nonidentification`,
  `thm_4_1_orthogonal_lyapunov_nonidentification`, `thm_4_2_and_4_3_counterexample`,
  `thm_4_2_symmetric_spatial_spectrum_identified`, `thm_4_3_dynamic_moment_identified`,
  `spectralDispersion_pos_of_ne`, `exchangeableMatrix_eigenvalues_subset`,
  `not_spatialCovOperator_eq_exchangeable_of_three_eigenvalues`.

## Formalization notes

See `README.md#formalization-notes` for full details on Proposition 3.3, Theorem 4.1,
Theorem 4.2, and Theorem 4.3, each paired here with an explicit Lean counterexample and sharp
repaired theorem.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial
open scoped Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2604_04961

/-! ### Section 2: Contraction Fixed Point and Fréchet Linearization -/

section ContractionAndLinearization

open scoped Matrix.Norms.L2Operator

/-- Lipschitz bound on `nonlinearNetworkStep` in `EuclideanSpace ℝ n` under global Lipschitz
continuity of `x ↦ f x θ`. -/
theorem nonlinearNetworkStep_lipschitz {n Θ : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (f : ℝ → Θ → ℝ) (A : Matrix n n ℝ) (θ : Θ) (s ε : n → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y : ℝ, |f x θ - f y θ| ≤ L * |x - y|)
    (z z' : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (nonlinearNetworkStep δ f A θ z.ofLp s ε) -
      WithLp.toLp 2 (nonlinearNetworkStep δ f A θ z'.ofLp s ε)‖ ≤
        (|1 - δ| + ‖A‖ * L) * ‖z - z'‖ := by
  let Δf : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ f (z i) θ - f (z' i) θ)
  have hΔf : ‖Δf‖ ≤ L * ‖z - z'‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Δf, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    calc
      (f (z i) θ - f (z' i) θ) ^ 2 = |f (z i) θ - f (z' i) θ| ^ 2 := (sq_abs _).symm
      _ ≤ (L * |z i - z' i|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hf (z i) (z' i)) 2
      _ = L ^ 2 * (z i - z' i) ^ 2 := by rw [mul_pow, sq_abs]
  let T_A := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A
  have hdiff : WithLp.toLp 2 (nonlinearNetworkStep δ f A θ z.ofLp s ε) -
      WithLp.toLp 2 (nonlinearNetworkStep δ f A θ z'.ofLp s ε) =
      (1 - δ) • (z - z') + T_A Δf := by
    ext i
    dsimp only [T_A]
    rw [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, WithLp.ofLp_sub, Matrix.ofLp_toEuclideanCLM]
    simp only [nonlinearNetworkStep_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Δf]
    rw [add_sub_add_comm, add_sub_add_comm, add_sub_add_comm,
      sub_self, add_zero, sub_self, add_zero, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  rw [hdiff]
  calc
    ‖(1 - δ) • (z - z') + T_A Δf‖
        ≤ ‖(1 - δ) • (z - z')‖ + ‖T_A Δf‖ := norm_add_le _ _
    _ ≤ |1 - δ| * ‖z - z'‖ + ‖T_A‖ * ‖Δf‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact T_A.le_opNorm Δf
    _ ≤ |1 - δ| * ‖z - z'‖ + ‖A‖ * (L * ‖z - z'‖) := by
        rw [show ‖T_A‖ = ‖A‖ from Matrix.l2_opNorm_toEuclideanCLM A]
        gcongr
    _ = (|1 - δ| + ‖A‖ * L) * ‖z - z'‖ := by ring

/-- Under the contraction condition `|1 - δ| + ‖A‖_op * L < 1`, the deterministic nonlinear
network map `z ↦ (1 - δ) z + A f(z, θ) + s` admits a unique steady-state fixed point. -/
theorem existsUnique_fixedPoint_nonlinearNetworkStep {n Θ : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (f : ℝ → Θ → ℝ) (A : Matrix n n ℝ) (θ : Θ) (s : n → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y : ℝ, |f x θ - f y θ| ≤ L * |x - y|)
    (hcontr : |1 - δ| + ‖A‖ * L < 1) :
    ∃! z_star : n → ℝ, nonlinearNetworkStep δ f A θ z_star s 0 = z_star := by
  let K : ℝ≥0 := ⟨|1 - δ| + ‖A‖ * L, by positivity⟩
  have hK : K < 1 := by exact_mod_cast hcontr
  let T : EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
    fun z ↦ WithLp.toLp 2 (nonlinearNetworkStep δ f A θ z.ofLp s 0)
  have hT : ContractingWith K T := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun z z' ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact nonlinearNetworkStep_lipschitz δ f A θ s 0 hL hf z z'
  refine ⟨(hT.fixedPoint T).ofLp, ?_, fun z hz ↦ ?_⟩
  · exact congrArg WithLp.ofLp hT.fixedPoint_isFixedPt
  · have hfix : Function.IsFixedPt T (WithLp.toLp 2 z) := by
      simp only [Function.IsFixedPt, T, hz]
    exact congrArg WithLp.ofLp (hT.fixedPoint_unique hfix)

/-- Fréchet linearization of `nonlinearNetworkStep` around `z₀`: when `x ↦ f x θ` has
derivative `f' i` at `z₀ i`, the Fréchet derivative of `z ↦ nonlinearNetworkStep δ f A θ z s ε`
at `z₀` is `h ↦ effectiveOperator δ (Matrix.diagonal f') A *ᵥ h`. -/
theorem hasFDerivAt_nonlinearNetworkStep {n Θ : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (f : ℝ → Θ → ℝ) (A : Matrix n n ℝ) (θ : Θ) (s ε z₀ f' : n → ℝ)
    (hf : ∀ i, HasDerivAt (fun x ↦ f x θ) (f' i) (z₀ i)) :
    HasFDerivAt (fun z : n → ℝ ↦ nonlinearNetworkStep δ f A θ z s ε)
      (Matrix.mulVecLin (effectiveOperator δ (Matrix.diagonal f') A)).toContinuousLinearMap
      z₀ := by
  have hjac : jacobianMatrix (fun x ↦ componentwiseLift f x θ) z₀ = Matrix.diagonal f' :=
    jacobianMatrix_componentwiseLift f θ z₀ f' hf
  have hpi : HasFDerivAt (fun x : n → ℝ ↦ componentwiseLift f x θ)
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (f' i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i)) z₀ :=
    hasFDerivAt_pi.mpr fun i ↦
      HasFDerivAt.comp (g := fun x : ℝ ↦ f x θ) z₀
        (hf i).hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt
  let L₁ : (n → ℝ) →L[ℝ] (n → ℝ) := (1 - δ) • ContinuousLinearMap.id ℝ (n → ℝ)
  let L₂ : (n → ℝ) →L[ℝ] (n → ℝ) :=
    (Matrix.mulVecLin A).toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (f' i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i))
  have h1 : HasFDerivAt (fun z : n → ℝ ↦ (1 - δ) • z) L₁ z₀ :=
    (hasFDerivAt_id z₀).const_smul (1 - δ)
  have h2 : HasFDerivAt (fun z : n → ℝ ↦ A *ᵥ componentwiseLift f z θ) L₂ z₀ :=
    (Matrix.mulVecLin A).toContinuousLinearMap.hasFDerivAt.comp z₀ hpi
  have h3 : HasFDerivAt (fun _ : n → ℝ ↦ s) 0 z₀ := hasFDerivAt_const (𝕜 := ℝ) s z₀
  have h4 : HasFDerivAt (fun _ : n → ℝ ↦ ε) 0 z₀ := hasFDerivAt_const (𝕜 := ℝ) ε z₀
  have hsum : HasFDerivAt (fun z : n → ℝ ↦ nonlinearNetworkStep δ f A θ z s ε)
      (L₁ + L₂ + 0 + 0) z₀ :=
    ((h1.add h2).add h3).add h4
  have hL : (Matrix.mulVecLin (effectiveOperator δ (Matrix.diagonal f') A)).toContinuousLinearMap =
      L₁ + L₂ + 0 + 0 := by
    ext h i
    change (effectiveOperator δ (Matrix.diagonal f') A *ᵥ h) i =
      (1 - δ) * h i + (A *ᵥ fun j ↦ h j • f' j) i + 0 + 0
    rw [effectiveOperator_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero, Matrix.mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring
  rwa [hL]

end ContractionAndLinearization

/-! ### Section 3: Observational Equivalence (Propositions 3.2 and 3.3) -/

section ObservationalEquivalenceResults

/-- If `(1 - δ) I + A D_f = (1 - δ) I + A' D_f`, then `A` and `A'` induce identical linearized
dynamics and are observationally equivalent for every initial-shock law `μ`. -/
theorem prop_3_2_linearObservationallyEquivalent {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f A A' : Matrix n n ℝ)
    (hB : effectiveOperator δ D_f A = effectiveOperator δ D_f A')
    (μ : Measure ((n → ℝ) × (ℕ → n → ℝ))) :
    LinearObservationallyEquivalent δ D_f μ A A' := by
  rw [linearObservationallyEquivalent_def, hB]

/-- When `D_f` is invertible (`IsUnit D_f`), equality of effective operators
`(1 - δ) I + A D_f = (1 - δ) I + A' D_f` uniquely identifies `A = A'`. -/
theorem eq_of_effectiveOperator_eq {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) {D_f : Matrix n n ℝ} (hDf : IsUnit D_f) (A A' : Matrix n n ℝ)
    (hB : effectiveOperator δ D_f A = effectiveOperator δ D_f A') :
    A = A' := by
  have hdet : IsUnit D_f.det := (Matrix.isUnit_iff_isUnit_det D_f).mp hDf
  rw [effectiveOperator_def, effectiveOperator_def, add_right_inj] at hB
  calc
    A = A * (D_f * D_f⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (A * D_f) * D_f⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (A' * D_f) * D_f⁻¹ := by rw [hB]
    _ = A' * (D_f * D_f⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A' := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- When `Q` does not commute with `D_f`, similarity conjugation `A' = Q A Q⁻¹` need not
preserve the trace or spectrum of the effective operator `B(A) = (1 - δ) I + A D_f`. -/
theorem prop_3_3_counterexample_noncommuting_Df :
    let δ : ℝ := 1
    let D_f : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    IsUnit Q ∧
      (effectiveOperator δ D_f A).trace ≠
        (effectiveOperator δ D_f (Q * A * Q⁻¹)).trace := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hQQ : Q * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply]
  have hQ : IsUnit Q := ⟨⟨Q, Q, hQQ, hQQ⟩, rfl⟩
  have hQinv : Q⁻¹ = Q := by
    have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
    rw [← Matrix.mul_one Q⁻¹, ← hQQ, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  refine ⟨hQ, ?_⟩
  rw [hQinv]
  intro htr
  have h1 :
      (effectiveOperator 1 (Matrix.diagonal ![1, 2]) (Matrix.diagonal ![1, 0])).trace = 1 := by
    rw [effectiveOperator_def]
    simp only [sub_self, zero_smul, zero_add,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.diagonal_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have h2 : (effectiveOperator 1 (Matrix.diagonal ![1, 2])
      (Q * Matrix.diagonal ![1, 0] * Q)).trace = 2 := by
    rw [effectiveOperator_def]
    simp only [sub_self, zero_smul, zero_add,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.of_apply, zero_ne_one, one_ne_zero,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Q]
    norm_num
  linarith

/-- Even when `D_f = I` (so `Q` commutes with `D_f`), similarity conjugation `A' = Q A Q⁻¹`
permutes coordinates and changes both the stationary covariance matrix `Σ` and the path law
`P_{A, θ}`. -/
theorem prop_3_3_counterexample_stationary_cov :
    let δ : ℝ := 1
    let D_f : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4 / 3, 1]
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4 / 3]
    let μ : Measure ((Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ)) := Measure.dirac (![1, 0], 0)
    IsUnit Q ∧
      IsDiscreteLyapunovSol (effectiveOperator δ D_f A) Ω S₁ ∧
      IsDiscreteLyapunovSol (effectiveOperator δ D_f (Q * A * Q⁻¹)) Ω S₂ ∧
      S₁ ≠ S₂ ∧
      ¬ LinearObservationallyEquivalent δ D_f μ A (Q * A * Q⁻¹) := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hQQ : Q * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply]
  have hQ : IsUnit Q := ⟨⟨Q, Q, hQQ, hQQ⟩, rfl⟩
  have hQinv : Q⁻¹ = Q := by
    have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
    rw [← Matrix.mul_one Q⁻¹, ← hQQ, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [hQinv]
  have hQAQ : Q * Matrix.diagonal ![1 / 2, 0] * Q = Matrix.diagonal ![0, 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  refine ⟨hQ, ?_, ?_, ?_, ?_⟩
  · rw [isDiscreteLyapunovSol_def, effectiveOperator_def]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [hQAQ, isDiscreteLyapunovSol_def, effectiveOperator_def]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
    linarith
  · intro hobs
    rw [linearObservationallyEquivalent_def, linearPathLaw_def, linearPathLaw_def,
      Measure.map_dirac, Measure.map_dirac] at hobs
    have heval := congrArg (fun ν : Measure (ℕ → Fin 2 → ℝ) ↦ ν {z | z 1 0 = 2⁻¹}) hobs
    have hmeas : MeasurableSet {z : ℕ → Fin 2 → ℝ | z 1 0 = 2⁻¹} :=
      measurableSet_eq_fun ((measurable_pi_apply 0).comp (measurable_pi_apply 1)) measurable_const
    rw [Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas] at heval
    have ht1 : linearTrajectory (effectiveOperator 1 1 (Matrix.diagonal ![1 / 2, 0]))
        ![1, 0] 0 1 0 = 2⁻¹ := by
      rw [linearTrajectory_succ, linearTrajectory_zero, effectiveOperator_def]
      simp only [sub_self, zero_smul, zero_add,
        Matrix.mul_one, Pi.add_apply, Pi.zero_apply, add_zero]
      simp [Matrix.mulVec, dotProduct]
    have ht2 : linearTrajectory (effectiveOperator 1 1 (Q * Matrix.diagonal ![1 / 2, 0] * Q))
        ![1, 0] 0 1 0 ≠ 2⁻¹ := by
      rw [hQAQ, linearTrajectory_succ, linearTrajectory_zero, effectiveOperator_def]
      simp only [sub_self, zero_smul, zero_add,
        Matrix.mul_one, Pi.add_apply, Pi.zero_apply, add_zero]
      simp [Matrix.mulVec, dotProduct]
    rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2] at heval
    exact one_ne_zero heval

/-- When `Q` is invertible and commutes with `D_f`, conjugation `A' = Q A Q⁻¹` preserves the
characteristic polynomial and complex spectrum of `B(A) = (1 - δ) I + A D_f`. -/
theorem prop_3_3_charpoly_and_spectrum_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f A Q : Matrix n n ℝ) (hQ : IsUnit Q) (hcomm : Commute Q D_f) :
    (effectiveOperator δ D_f (Q * A * Q⁻¹)).charpoly =
      (effectiveOperator δ D_f A).charpoly ∧
    spectrum ℂ ((effectiveOperator δ D_f (Q * A * Q⁻¹)).map Complex.ofRealHom) =
      spectrum ℂ ((effectiveOperator δ D_f A).map Complex.ofRealHom) := by
  have hconj := effectiveOperator_conj δ D_f A Q hQ hcomm
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  refine ⟨?_, ?_⟩
  · rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  · let Qℂ : Matrix n n ℂ := Q.map Complex.ofRealHom
    let Bℂ : Matrix n n ℂ := (effectiveOperator δ D_f A).map Complex.ofRealHom
    have hQℂ : IsUnit Qℂ := by
      rw [Matrix.isUnit_iff_isUnit_det] at hQ ⊢
      exact (RingHom.map_det Complex.ofRealHom Q) ▸ hQ.map Complex.ofRealHom
    have hdetℂ : IsUnit Qℂ.det := (Matrix.isUnit_iff_isUnit_det Qℂ).mp hQℂ
    have hinvℂ : Q⁻¹.map Complex.ofRealHom = Qℂ⁻¹ := by
      symm
      rw [← Matrix.mul_one Qℂ⁻¹, ← Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _),
        ← Matrix.mul_nonsing_inv Q hdet, Matrix.map_mul, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hdetℂ, Matrix.one_mul]
    have hconjℂ : (effectiveOperator δ D_f (Q * A * Q⁻¹)).map Complex.ofRealHom =
        Qℂ * Bℂ * Qℂ⁻¹ := by
      rw [← hconj, Matrix.map_mul, Matrix.map_mul, hinvℂ]
    rw [hconjℂ]
    ext μ
    simp only [spectrum.mem_iff, not_iff_not, Matrix.isUnit_iff_isUnit_det]
    have heq : algebraMap ℂ (Matrix n n ℂ) μ - Qℂ * Bℂ * Qℂ⁻¹ =
        Qℂ * (algebraMap ℂ (Matrix n n ℂ) μ - Bℂ) * Qℂ⁻¹ := by
      rw [mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetℂ]
    rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      mul_right_comm, Ring.mul_inverse_cancel Qℂ.det hdetℂ, one_mul]

/-- When `Q` is orthogonal (`Q * Qᵀ = 1`), commutes with `D_f`, and the initial-shock law `μ` is
invariant under coordinate rotation `(z₀, ε) ↦ (Q z₀, Q ε)`, the path law under `Q A Qᵀ` equals
the coordinatewise `Q`-pushforward of the path law under `A`. -/
theorem prop_3_3_orthogonal_pathLaw_equivariance {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f A Q : Matrix n n ℝ) (hQ : Q * Qᵀ = 1) (hcomm : Commute Q D_f)
    (μ : Measure ((n → ℝ) × (ℕ → n → ℝ)))
    (hμ : μ.map (fun p : (n → ℝ) × (ℕ → n → ℝ) ↦ (Q *ᵥ p.1, fun t ↦ Q *ᵥ p.2 t)) = μ) :
    linearPathLaw (effectiveOperator δ D_f (Q * A * Qᵀ)) μ =
      (linearPathLaw (effectiveOperator δ D_f A) μ).map (fun z t ↦ Q *ᵥ z t) := by
  have hQt : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have hQunit : IsUnit Q := ⟨⟨Q, Qᵀ, hQ, hQt⟩, rfl⟩
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQunit
  have hQinv : Q⁻¹ = Qᵀ := by
    rw [← Matrix.mul_one Q⁻¹, ← hQ, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hB : effectiveOperator δ D_f (Q * A * Qᵀ) =
      Q * effectiveOperator δ D_f A * Q⁻¹ := by
    rw [← hQinv]
    exact (effectiveOperator_conj δ D_f A Q hQunit hcomm).symm
  have hmeas_rot : Measurable (fun p : (n → ℝ) × (ℕ → n → ℝ) ↦
      (Q *ᵥ p.1, fun t ↦ Q *ᵥ p.2 t)) := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.of_eval fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)
    · refine Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp measurable_snd))
  have hmeas_push : Measurable (fun z : ℕ → n → ℝ ↦ fun t ↦ Q *ᵥ z t) := by
    refine Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply t))
  rw [linearPathLaw_def, linearPathLaw_def, hB,
    Measure.map_map hmeas_push (measurable_linearTrajectory _)]
  conv_lhs => rw [← hμ, Measure.map_map (measurable_linearTrajectory _) hmeas_rot]
  congr 1
  funext p
  funext t
  exact (linearTrajectory_conj (effectiveOperator δ D_f A) Q hQunit p.1 p.2 t).symm

end ObservationalEquivalenceResults

/-! ### Section 4: Discrete Lyapunov Equation and Identification Theorems -/

section IdentificationTheorems

/-- **Unique positive-definite solvability of the discrete Lyapunov equation**: When `B` is
Schur stable and `Ω` is positive definite, `Σ = B Σ Bᵀ + Ω` has a unique solution, which is
positive definite and given by `Matrix.steinSeries Bᵀ Ω`. -/
theorem existsUnique_posDef_discreteLyapunovSol {n : Type*} [Fintype n] [DecidableEq n]
    {B Ω : Matrix n n ℝ} (hB : B.IsSchurStable) (hΩ : Ω.PosDef) :
    ∃! S : Matrix n n ℝ, IsDiscreteLyapunovSol B Ω S ∧ S.PosDef := by
  have hBt : Bᵀ.IsSchurStable := Matrix.isSchurStable_transpose_iff.mpr hB
  refine ⟨Matrix.steinSeries Bᵀ Ω, ?_, ?_⟩
  · exact ⟨(isDiscreteLyapunovSol_iff_steinLinearMap B Ω _).mpr (hBt.steinLinearMap_steinSeries Ω),
      hBt.posDef_steinSeries hΩ⟩
  · rintro S ⟨hsol, _⟩
    exact hBt.eq_steinSeries_of_steinLinearMap_eq
      ((isDiscreteLyapunovSol_iff_steinLinearMap B Ω S).mp hsol)

/-- When `δ = 1`, `D_f = I_n`, `Ω = I_n`, and `Σ = I_n = exchangeableMatrix n 1 0`, the discrete
Lyapunov equation `Σ = B(A) Σ B(A)ᵀ + Ω` forces `A = 0` uniquely; moreover, on `Fin 2` the
nonzero exchangeable matrix `A₀ = (1/4) 𝟏 𝟏ᵀ` generates the exchangeable stationary covariance
`Σ = I₂ + (1/6) 𝟏 𝟏ᵀ` under `δ = 1`, `D_f = I₂`, `Ω = I₂` while remaining fixed by every
permutation matrix (`P A₀ Pᵀ = A₀`). -/
theorem thm_4_1_counterexample_exchangeable_A :
    (∀ (n : Type*) [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      IsDiscreteLyapunovSol (effectiveOperator 1 (1 : Matrix n n ℝ) A)
        (1 : Matrix n n ℝ) (exchangeableMatrix n 1 0) → A = 0) ∧
    (let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]]
     A₀ ≠ 0 ∧
       IsDiscreteLyapunovSol (effectiveOperator 1 1 A₀) 1 (exchangeableMatrix (Fin 2) 1 (1 / 6)) ∧
       ∀ σ : Equiv.Perm (Fin 2), (σ.permMatrix ℝ) * A₀ * (σ.permMatrix ℝ)ᵀ = A₀) := by
  refine ⟨fun n _ _ A hsol ↦ ?_, ?_⟩
  · have hexch : exchangeableMatrix n 1 0 = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [exchangeableMatrix_apply, Matrix.one_apply, hij]
    have heff : effectiveOperator 1 (1 : Matrix n n ℝ) A = A := by
      rw [effectiveOperator_def]
      simp
    rw [isDiscreteLyapunovSol_def, hexch, heff, Matrix.mul_one] at hsol
    have hAAT : A * Aᵀ = 0 := by
      have h := congrArg (fun M : Matrix n n ℝ ↦ M - 1) hsol
      exact (by simpa only [sub_self, add_sub_cancel_right] using h.symm)
    ext i j
    have hii : (A * Aᵀ) i i = 0 := by rw [hAAT]; rfl
    rw [Matrix.mul_apply] at hii
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by
      rw [Matrix.transpose_apply]; exact mul_self_nonneg (A i k))).mp hii
    have hij := hzero j (Finset.mem_univ j)
    rw [Matrix.transpose_apply] at hij
    exact mul_self_eq_zero.mp hij
  · dsimp only
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]]
    have hA₀_const : ∀ r c : Fin 2, A₀ r c = 1 / 4 := by
      intro r c
      fin_cases r <;> fin_cases c <;> simp [A₀]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have h := congrFun (congrFun h0 0) 0
      simp at h
    · rw [isDiscreteLyapunovSol_def, effectiveOperator_def]
      ext i j
      have heff2 : (1 - (1 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A₀ * 1 = A₀ := by simp
      rw [heff2]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        hA₀_const, exchangeableMatrix_apply, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    · intro σ
      ext i j
      simp only [Matrix.transpose_permMatrix, Matrix.mul_apply, Equiv.Perm.permMatrix,
        PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
      calc
        ∑ x : Fin 2, (∑ y : Fin 2, (if σ i = y then (1 : ℝ) else 0) * A₀ y x) *
            (if σ⁻¹ x = j then (1 : ℝ) else 0)
            = ∑ x : Fin 2, A₀ (σ i) x * (if σ⁻¹ x = j then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_eq_single (σ i)]
              · simp
              · intro y _ hy; simp [hy.symm]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
        _ = A₀ (σ i) (σ j) := by
              rw [Finset.sum_eq_single (σ j)]
              · simp
              · intro x _ hx
                have hx' : σ⁻¹ x ≠ j := fun h ↦ hx (by simpa using congrArg σ h)
                split_ifs with h
                · exact absurd h hx'
                · ring
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
        _ = A₀ i j := by rw [hA₀_const (σ i) (σ j), hA₀_const i j]

/-- Even when `Σ = σ² I + τ² 𝟏 𝟏ᵀ` (`σ² > 0, τ² ≥ 0`), observing the lag-1 autocovariance
`Γ₁ = B Σ` with `IsUnit D_f` uniquely identifies `A`. -/
theorem thm_4_1_counterexample_lag1_identifies {n : Type*} [Fintype n] [DecidableEq n]
    (δ σSq τSq : ℝ) (hσ : 0 < σSq) (hτ : 0 ≤ τSq)
    {D_f : Matrix n n ℝ} (hDf : IsUnit D_f) (A A' : Matrix n n ℝ)
    (hΓ₁ : effectiveOperator δ D_f A * exchangeableMatrix n σSq τSq =
      effectiveOperator δ D_f A' * exchangeableMatrix n σSq τSq) :
    A = A' := by
  let S := exchangeableMatrix n σSq τSq
  have hS : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_exchangeableMatrix n σSq τSq, fun x hx ↦ ?_⟩
    have hquad : x ⬝ᵥ (S *ᵥ x) = σSq * (x ⬝ᵥ x) + τSq * (∑ i : n, x i) ^ 2 := by
      simp only [S, exchangeableMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, Finset.mul_sum, sq,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp only [star_trivial]
    rw [hquad]
    have hxx : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      refine lt_of_lt_of_le (mul_self_pos.mpr hi) ?_
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
    positivity
  have hSunit : IsUnit S := hS.isUnit
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hB : effectiveOperator δ D_f A = effectiveOperator δ D_f A' := by
    calc
      effectiveOperator δ D_f A
          = (effectiveOperator δ D_f A * S) * S⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (effectiveOperator δ D_f A' * S) * S⁻¹ := by rw [hΓ₁]
      _ = effectiveOperator δ D_f A' := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  exact eq_of_effectiveOperator_eq δ hDf A A' hB

/-- When `Σ = σ² I + τ² 𝟏 𝟏ᵀ`, `Ω = ω² I`, and `D_f = d I`, every permutation conjugate
`A' = P A Pᵀ` solves the exact same discrete Lyapunov equation; in particular, whenever `A` is
not permutation-invariant, there exists `A' ≠ A` generating the same `(Σ, Ω)`. -/
theorem thm_4_1_permutation_nonidentification {n : Type*} [Fintype n] [DecidableEq n]
    (δ σSq τSq ωSq d : ℝ) (A : Matrix n n ℝ)
    (hsol : IsDiscreteLyapunovSol (effectiveOperator δ (d • (1 : Matrix n n ℝ)) A)
      (ωSq • (1 : Matrix n n ℝ)) (exchangeableMatrix n σSq τSq))
    (hnot_inv : ∃ σ : Equiv.Perm n, (σ.permMatrix ℝ) * A * (σ.permMatrix ℝ)ᵀ ≠ A) :
    ∃ A' : Matrix n n ℝ, A' ≠ A ∧
      IsDiscreteLyapunovSol (effectiveOperator δ (d • (1 : Matrix n n ℝ)) A')
        (ωSq • (1 : Matrix n n ℝ)) (exchangeableMatrix n σSq τSq) := by
  obtain ⟨σ, hσ⟩ := hnot_inv
  let P : Matrix n n ℝ := σ.permMatrix ℝ
  refine ⟨P * A * Pᵀ, hσ, ?_⟩
  have hPPt : P * Pᵀ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hPtP : Pᵀ * P = 1 := mul_eq_one_comm.mp hPPt
  have hPunit : IsUnit P := ⟨⟨P, Pᵀ, hPPt, hPtP⟩, rfl⟩
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPunit
  have hPinv : P⁻¹ = Pᵀ := by
    rw [← Matrix.mul_one P⁻¹, ← hPPt, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul]
  have hcomm : Commute P (d • (1 : Matrix n n ℝ)) := (Commute.one_right P).smul_right d
  have hB : effectiveOperator δ (d • (1 : Matrix n n ℝ)) (P * A * Pᵀ) =
      P * effectiveOperator δ (d • (1 : Matrix n n ℝ)) A * Pᵀ := by
    rw [← hPinv]
    exact (effectiveOperator_conj δ (d • (1 : Matrix n n ℝ)) A P hPunit hcomm).symm
  have hΩ : P * (ωSq • (1 : Matrix n n ℝ)) * Pᵀ = ωSq • (1 : Matrix n n ℝ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPPt]
  have hS : P * exchangeableMatrix n σSq τSq * Pᵀ = exchangeableMatrix n σSq τSq := by
    ext i j
    simp only [P, Matrix.transpose_permMatrix, Matrix.mul_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    calc
      ∑ x : n, (∑ y : n, (if σ i = y then (1 : ℝ) else 0) * exchangeableMatrix n σSq τSq y x) *
          (if σ⁻¹ x = j then (1 : ℝ) else 0)
          = ∑ x : n, exchangeableMatrix n σSq τSq (σ i) x *
              (if σ⁻¹ x = j then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_eq_single (σ i)]
            · simp
            · intro y _ hy
              simp [hy.symm]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
      _ = exchangeableMatrix n σSq τSq (σ i) (σ j) := by
            rw [Finset.sum_eq_single (σ j)]
            · simp
            · intro x _ hx
              have hx' : σ⁻¹ x ≠ j := fun h ↦ hx (by simpa using congrArg σ h)
              split_ifs with h
              · exact absurd h hx'
              · ring
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
      _ = exchangeableMatrix n σSq τSq i j := by
            simp [exchangeableMatrix_apply, σ.injective.eq_iff]
  have hconj := isDiscreteLyapunovSol_conj_orthogonal
    (effectiveOperator δ (d • (1 : Matrix n n ℝ)) A)
    (ωSq • (1 : Matrix n n ℝ)) (exchangeableMatrix n σSq τSq) P hPPt hsol
  rwa [← hB, hΩ, hS] at hconj

/-- For any positive-definite `Σ` and `Ω` with `Σ - Ω > 0`, every orthogonal matrix `Q`
(`Q * Qᵀ = 1`) produces a distinct effective operator `B_Q = (Σ - Ω)^{1/2} Q Σ^{-1/2}` solving
`Σ = B_Q Σ B_Qᵀ + Ω`. -/
theorem thm_4_1_orthogonal_lyapunov_nonidentification {n : Type*} [Fintype n] [DecidableEq n]
    {S Ω : Matrix n n ℝ} (hS : S.PosDef) (hDiff : (S - Ω).PosDef) :
    let R₁ : Matrix n n ℝ := CFC.sqrt (S - Ω)
    let R₂ : Matrix n n ℝ := CFC.sqrt S
    (∀ Q : Matrix n n ℝ, Q * Qᵀ = 1 →
      IsDiscreteLyapunovSol (R₁ * Q * R₂⁻¹) Ω S) ∧
    Function.Injective (fun Q : {Q : Matrix n n ℝ // Q * Qᵀ = 1} ↦ R₁ * Q.1 * R₂⁻¹) := by
  dsimp only
  let R₁ : Matrix n n ℝ := CFC.sqrt (S - Ω)
  let R₂ : Matrix n n ℝ := CFC.sqrt S
  have hR₁_sq : R₁ * R₁ = S - Ω := by
    simpa only [R₁, sq] using CFC.sq_sqrt (S - Ω) hDiff.posSemidef.nonneg
  have hR₂_sq : R₂ * R₂ = S := by
    simpa only [R₂, sq] using CFC.sq_sqrt S hS.posSemidef.nonneg
  have hR₁_symm : R₁ᵀ = R₁ := by
    have hh : R₁.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (S - Ω))).isHermitian
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hh.eq
  have hR₂_symm : R₂ᵀ = R₂ := by
    have hh : R₂.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hh.eq
  have hR₁_unit : IsUnit R₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have hdet := congrArg Matrix.det hR₁_sq
    rw [Matrix.det_mul, h0, zero_mul] at hdet
    exact hDiff.det_pos.ne' hdet.symm
  have hR₂_unit : IsUnit R₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have hdet := congrArg Matrix.det hR₂_sq
    rw [Matrix.det_mul, h0, zero_mul] at hdet
    exact hS.det_pos.ne' hdet.symm
  have hR₁_det : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁_unit
  have hR₂_det : IsUnit R₂.det := (Matrix.isUnit_iff_isUnit_det R₂).mp hR₂_unit
  refine ⟨fun Q hQ ↦ ?_, fun ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ hEq ↦ ?_⟩
  · rw [isDiscreteLyapunovSol_def]
    have hR₂_inv_t : (R₂⁻¹)ᵀ = R₂⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hR₂_symm]
    calc
      S = (S - Ω) + Ω := (sub_add_cancel S Ω).symm
      _ = R₁ * 1 * R₁ + Ω := by rw [Matrix.mul_one, hR₁_sq]
      _ = R₁ * (Q * Qᵀ) * R₁ + Ω := by rw [hQ]
      _ = R₁ * (Q * (1 * (1 * Qᵀ))) * R₁ + Ω := by rw [Matrix.one_mul, Matrix.one_mul]
      _ = R₁ * (Q * ((R₂⁻¹ * R₂) * ((R₂ * R₂⁻¹) * Qᵀ))) * R₁ + Ω := by
            rw [Matrix.nonsing_inv_mul _ hR₂_det, Matrix.mul_nonsing_inv _ hR₂_det]
      _ = (R₁ * Q * R₂⁻¹) * (R₂ * R₂) * (R₂⁻¹ * Qᵀ * R₁) + Ω := by
            simp only [Matrix.mul_assoc]
      _ = (R₁ * Q * R₂⁻¹) * S * (R₁ * Q * R₂⁻¹)ᵀ + Ω := by
            rw [hR₂_sq, Matrix.transpose_mul, Matrix.transpose_mul, hR₁_symm, hR₂_inv_t]
            simp only [Matrix.mul_assoc]
  · ext i j
    dsimp only at hEq
    change R₁ * Q₁ * R₂⁻¹ = R₁ * Q₂ * R₂⁻¹ at hEq
    have h1 : R₁⁻¹ * (R₁ * Q₁ * R₂⁻¹) * R₂ = R₁⁻¹ * (R₁ * Q₂ * R₂⁻¹) * R₂ := by
      rw [hEq]
    have h2 : ∀ M : Matrix n n ℝ, R₁⁻¹ * (R₁ * M * R₂⁻¹) * R₂ = M := fun M ↦ by
      calc
        R₁⁻¹ * (R₁ * M * R₂⁻¹) * R₂
            = (R₁⁻¹ * R₁) * M * (R₂⁻¹ * R₂) := by simp only [Matrix.mul_assoc]
        _ = M := by
            rw [Matrix.nonsing_inv_mul _ hR₁_det, Matrix.nonsing_inv_mul _ hR₂_det,
              Matrix.one_mul, Matrix.mul_one]
    rw [h2 Q₁, h2 Q₂] at h1
    exact congrFun (congrFun h1 i) j

/-- On `Fin 2`, with `δ = 1`, `D_f = I₂`, `Ω = I₂`, and `Σ = diag(4, 2)` (so `D_f` is full rank,
`Ω` is diagonal and positive definite, and `Σ` has distinct eigenvalues), the two matrices
`A₁ = diag(√3 / 2, 1 / √2)` and `A₂ = [[0, √(3 / 2)], [1 / 2, 0]]` are both diagonalizable over
`ℝ` with distinct real eigenvalues and both solve `Σ = B(Aᵢ) Σ B(Aᵢ)ᵀ + Ω`, yet `A₁` and `A₂`
have distinct characteristic polynomials and traces (`tr(A₁) ≠ tr(A₂)`) and are not similar
(`A₂ ≠ Q A₁ Q⁻¹` for any invertible `Q`). -/
theorem thm_4_2_and_4_3_counterexample :
    let δ : ℝ := 1
    let D_f : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 2]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![√3 / 2, 1 / √2]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, √(3 / 2)], ![1 / 2, 0]]
    IsUnit D_f ∧
      Ω.PosDef ∧
      (∀ i j : Fin 2, i ≠ j → Ω i j = 0) ∧
      S.PosDef ∧
      S 0 0 ≠ S 1 1 ∧
      (∃ V₁ : Matrix (Fin 2) (Fin 2) ℝ, IsUnit V₁ ∧
        V₁⁻¹ * A₁ * V₁ = Matrix.diagonal ![√3 / 2, 1 / √2] ∧
        (√3 / 2 : ℝ) ≠ 1 / √2) ∧
      (∃ V₂ : Matrix (Fin 2) (Fin 2) ℝ, ∃ r : ℝ, 0 < r ∧ IsUnit V₂ ∧
        V₂⁻¹ * A₂ * V₂ = Matrix.diagonal ![r, -r] ∧ r ≠ -r) ∧
      IsDiscreteLyapunovSol (effectiveOperator δ D_f A₁) Ω S ∧
      IsDiscreteLyapunovSol (effectiveOperator δ D_f A₂) Ω S ∧
      A₁.charpoly ≠ A₂.charpoly ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, IsUnit Q → A₂ ≠ Q * A₁ * Q⁻¹) := by
  dsimp only
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 2]
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![√3 / 2, 1 / √2]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, √(3 / 2)], ![1 / 2, 0]]
  have hS : S.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hS_ne : S 0 0 ≠ S 1 1 := by simp [S]
  have hsqrt3_gt : (1 : ℝ) < √3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_lt : √3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_gt : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have heig1_ne : (√3 / 2 : ℝ) ≠ 1 / √2 := by
    intro h
    have hsq : (√3 / 2) ^ 2 = (1 / √2) ^ 2 := by rw [h]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  let c : ℝ := √(3 / 2) / 2
  have hc_pos : 0 < c := by positivity
  let r : ℝ := √c
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hc_pos
  have hr_sq : r ^ 2 = √(3 / 2) / 2 := Real.sq_sqrt hc_pos.le
  let V₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![√(3 / 2), √(3 / 2)], ![r, -r]]
  have hV₂_det : V₂.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [V₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpos : 0 < √(3 / 2) * r := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hr_pos
    linarith
  have hV₂_unit : IsUnit V₂ :=
    (Matrix.isUnit_iff_isUnit_det V₂).mpr (isUnit_iff_ne_zero.mpr hV₂_det)
  have hV₂_det_unit : IsUnit V₂.det := (Matrix.isUnit_iff_isUnit_det V₂).mp hV₂_unit
  have hA₂V₂ : A₂ * V₂ = V₂ * Matrix.diagonal ![r, -r] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A₂, V₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply]
    · ring
    · ring
    · have : (1 / 2 : ℝ) * √(3 / 2) = r * r := by
        rw [← sq, hr_sq]
        ring
      linarith
    · have : (1 / 2 : ℝ) * √(3 / 2) = r * r := by
        rw [← sq, hr_sq]
        ring
      linarith
  have hdiag₂ : V₂⁻¹ * A₂ * V₂ = Matrix.diagonal ![r, -r] := by
    calc
      V₂⁻¹ * A₂ * V₂ = V₂⁻¹ * (A₂ * V₂) := by simp only [Matrix.mul_assoc]
      _ = V₂⁻¹ * (V₂ * Matrix.diagonal ![r, -r]) := by rw [hA₂V₂]
      _ = (V₂⁻¹ * V₂) * Matrix.diagonal ![r, -r] := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![r, -r] := by
          rw [Matrix.nonsing_inv_mul _ hV₂_det_unit, Matrix.one_mul]
  have htr_ne : A₁.trace ≠ A₂.trace := by
    have htr1 : 0 < A₁.trace := by
      simp only [A₁, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      positivity
    have htr2 : A₂.trace = 0 := by
      simp [A₂, Matrix.trace, Fin.sum_univ_two]
    linarith
  refine ⟨isUnit_one, Matrix.PosDef.one,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    hS, hS_ne,
    ⟨1, isUnit_one, by simp, heig1_ne⟩,
    ⟨V₂, r, hr_pos, hV₂_unit, hdiag₂, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · rw [isDiscreteLyapunovSol_def, effectiveOperator_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [A₁, S] <;>
      simp only [sub_self, zero_smul, zero_add, Matrix.mul_one,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.add_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have : √3 / 2 * (4 * (√3 / 2)) + 1 = 4 := by
        have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
        nlinarith
      linarith
    · norm_num
    · norm_num
    · have : 1 / √2 * (2 * (1 / √2)) + 1 = 2 := by
        have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hne : √2 ≠ 0 := by positivity
        field_simp
        linarith
      linarith
  · rw [isDiscreteLyapunovSol_def, effectiveOperator_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [A₂, S] <;>
      simp only [sub_self, zero_smul, zero_add, Matrix.mul_one,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have : √(3 / 2) * (2 * √(3 / 2)) + 1 = 4 := by
        have h32 : √(3 / 2) * √(3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
        nlinarith
      linarith
    · norm_num
    · norm_num
    · norm_num
  · intro hcp
    have htr1 := Matrix.trace_eq_neg_charpoly_coeff A₁
    have htr2 := Matrix.trace_eq_neg_charpoly_coeff A₂
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ -p.coeff (Fintype.card (Fin 2) - 1)) hcp
    exact htr_ne (htr1.trans (hcoeff.trans htr2.symm))
  · intro Q hQ hsim
    change A₂ = Q * A₁ * Q⁻¹ at hsim
    have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
    apply htr_ne
    rw [hsim, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mul]

/-- When `A` and `A'` are symmetric (`A.IsHermitian`, `A'.IsHermitian`) with `ρ ≠ 0`, `σ² > 0`, and
`1 - ρ λ_k > 0` for all eigenvalues of `A` and `A'`, equality of the reduced-form spatial
covariance operators `Σ_U(A, ρ, σ²) = Σ_U(A', ρ, σ²)` uniquely identifies the eigenvalue multiset,
characteristic polynomial, and real spectrum of `A`. -/
theorem thm_4_2_symmetric_spatial_spectrum_identified {n : Type*} [Fintype n] [DecidableEq n]
    {A A' : Matrix n n ℝ} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    {ρ σSq : ℝ} (hρ : ρ ≠ 0) (hσ : 0 < σSq)
    (hdom : ∀ k : n, ρ * hA.eigenvalues k < 1)
    (hdom' : ∀ k : n, ρ * hA'.eigenvalues k < 1)
    (hcov : spatialCovOperator A ρ σSq = spatialCovOperator A' ρ σSq) :
    Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hA'.eigenvalues Finset.univ.val ∧
    A.charpoly = A'.charpoly ∧
    spectrum ℝ A = spectrum ℝ A' := by
  have hdiag_cov : ∀ {M : Matrix n n ℝ} (hM : M.IsHermitian),
      (∀ k : n, ρ * hM.eigenvalues k < 1) →
      (spatialCovOperator M ρ σSq).charpoly =
        ∏ k : n, (X - C (σSq * ((1 - ρ * hM.eigenvalues k) ^ 2)⁻¹)) := by
    intro M hM hMdom
    have hM_symm : Mᵀ = M := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
    let U : Matrix n n ℝ := hM.eigenvectorUnitary.1
    have hUU : U * Uᵀ = 1 := by
      have h := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
    have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hUU, hUtU⟩, rfl⟩
    have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
    have hU_inv : U⁻¹ = Uᵀ := by
      rw [← Matrix.mul_one U⁻¹, ← hUU, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hU_det, Matrix.one_mul]
    let d : n → ℝ := fun k ↦ 1 - ρ * hM.eigenvalues k
    have hd_pos : ∀ k, 0 < d k := fun k ↦ sub_pos.mpr (hMdom k)
    have h1sub : 1 - ρ • M = U * Matrix.diagonal d * Uᵀ := by
      have h := hM.one_sub_smul_eq_conjStarAlgAut_diagonal ρ
      rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have h1sub_inv : (1 - ρ • M)⁻¹ = U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ := by
      have hmul : (1 - ρ • M) * (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ) = 1 := by
        rw [h1sub]
        calc
          U * Matrix.diagonal d * Uᵀ * (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ)
              = U * (Matrix.diagonal d *
                  (Uᵀ * (U * (Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ)))) := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal d * Matrix.diagonal (fun k ↦ (d k)⁻¹)) * Uᵀ := by
                rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
                  ← Matrix.mul_assoc (Matrix.diagonal d), ← Matrix.mul_assoc U]
          _ = U * 1 * Uᵀ := by
                congr 2
                ext i j
                by_cases hij : i = j
                · subst hij
                  simp [mul_inv_cancel₀ (hd_pos i).ne']
                · simp [hij]
          _ = 1 := by rw [Matrix.mul_one, hUU]
      have h1unit : IsUnit (1 - ρ • M) := by
        refine ⟨⟨1 - ρ • M, U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ, hmul, ?_⟩, rfl⟩
        exact mul_eq_one_comm.mp hmul
      have h1det : IsUnit (1 - ρ • M).det := (Matrix.isUnit_iff_isUnit_det _).mp h1unit
      calc
        (1 - ρ • M)⁻¹ = (1 - ρ • M)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (1 - ρ • M)⁻¹ * ((1 - ρ • M) * (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ)) := by
              rw [hmul]
        _ = ((1 - ρ • M)⁻¹ * (1 - ρ • M)) * (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ) := by
              rw [← Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ := by
              rw [Matrix.nonsing_inv_mul _ h1det, Matrix.one_mul]
    have hspatial : spatialCovOperator M ρ σSq =
        U * Matrix.diagonal (fun k ↦ σSq * ((d k) ^ 2)⁻¹) * U⁻¹ := by
      rw [spatialCovOperator_def, hM_symm, h1sub_inv, hU_inv]
      calc
        σSq • (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ *
            (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ))
            = σSq • (U * (Matrix.diagonal (fun k ↦ (d k)⁻¹) *
                (Uᵀ * (U * (Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ))))) := by
              simp only [Matrix.mul_assoc]
        _ = σSq • (U * (Matrix.diagonal (fun k ↦ (d k)⁻¹) *
                Matrix.diagonal (fun k ↦ (d k)⁻¹)) * Uᵀ) := by
              rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
                ← Matrix.mul_assoc (Matrix.diagonal (fun k ↦ (d k)⁻¹)), ← Matrix.mul_assoc U]
        _ = U * (σSq • (Matrix.diagonal (fun k ↦ (d k)⁻¹) *
                Matrix.diagonal (fun k ↦ (d k)⁻¹))) * Uᵀ := by
              rw [← smul_mul_assoc, ← mul_smul_comm]
        _ = U * Matrix.diagonal (fun k ↦ σSq * ((d k) ^ 2)⁻¹) * Uᵀ := by
              congr 2
              ext i j
              by_cases hij : i = j
              · subst hij
                simp [sq]
              · simp [hij]
    rw [hspatial]
    calc
      (U * Matrix.diagonal (fun k ↦ σSq * ((d k) ^ 2)⁻¹) * U⁻¹).charpoly
          = (Matrix.diagonal (fun k ↦ σSq * ((d k) ^ 2)⁻¹)).charpoly := by
            rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ hU_det, Matrix.one_mul]
      _ = ∏ k : n, (X - C (σSq * ((d k) ^ 2)⁻¹)) := Matrix.charpoly_diagonal _
  have hcp_cov : (∏ k : n, (X - C (σSq * ((1 - ρ * hA.eigenvalues k) ^ 2)⁻¹))) =
      ∏ k : n, (X - C (σSq * ((1 - ρ * hA'.eigenvalues k) ^ 2)⁻¹)) := by
    rw [← hdiag_cov hA hdom, ← hdiag_cov hA' hdom', hcov]
  have hroots : ∀ (g : n → ℝ),
      (∏ k : n, (X - C (g k))).roots = Multiset.map g Finset.univ.val := by
    intro g
    have hne : (∏ k : n, (X - C (g k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero (g k)
    rw [Polynomial.roots_prod _ _ hne]
    simp [Polynomial.roots_X_sub_C]
  have hmult_g :
      Multiset.map (fun k : n ↦ σSq * ((1 - ρ * hA.eigenvalues k) ^ 2)⁻¹) Finset.univ.val =
      Multiset.map (fun k : n ↦ σSq * ((1 - ρ * hA'.eigenvalues k) ^ 2)⁻¹) Finset.univ.val := by
    rw [← hroots, ← hroots, hcp_cov]
  have hmult_eig : Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hA'.eigenvalues Finset.univ.val := by
    ext x
    by_cases hx : ρ * x < 1
    · have hinj : ∀ y : n,
          (σSq * ((1 - ρ * x) ^ 2)⁻¹ = σSq * ((1 - ρ * hA.eigenvalues y) ^ 2)⁻¹) ↔
            (x = hA.eigenvalues y) := fun y ↦ by
        refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
        have h1 : ((1 - ρ * x) ^ 2)⁻¹ = ((1 - ρ * hA.eigenvalues y) ^ 2)⁻¹ :=
          mul_left_cancel₀ hσ.ne' heq
        have h2 : (1 - ρ * x) ^ 2 = (1 - ρ * hA.eigenvalues y) ^ 2 := inv_injective h1
        have hpos1 : 0 < 1 - ρ * hA.eigenvalues y := sub_pos.mpr (hdom y)
        have hpos2 : 0 < 1 - ρ * x := sub_pos.mpr hx
        have h3 : 1 - ρ * x = 1 - ρ * hA.eigenvalues y := by
          nlinarith
        exact mul_left_cancel₀ hρ (by linarith)
      have hinj' : ∀ y : n,
          (σSq * ((1 - ρ * x) ^ 2)⁻¹ = σSq * ((1 - ρ * hA'.eigenvalues y) ^ 2)⁻¹) ↔
            (x = hA'.eigenvalues y) := fun y ↦ by
        refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
        have h1 : ((1 - ρ * x) ^ 2)⁻¹ = ((1 - ρ * hA'.eigenvalues y) ^ 2)⁻¹ :=
          mul_left_cancel₀ hσ.ne' heq
        have h2 : (1 - ρ * x) ^ 2 = (1 - ρ * hA'.eigenvalues y) ^ 2 := inv_injective h1
        have hpos1 : 0 < 1 - ρ * hA'.eigenvalues y := sub_pos.mpr (hdom' y)
        have hpos2 : 0 < 1 - ρ * x := sub_pos.mpr hx
        have h3 : 1 - ρ * x = 1 - ρ * hA'.eigenvalues y := by
          nlinarith
        exact mul_left_cancel₀ hρ (by linarith)
      have hc := congrArg (Multiset.count (σSq * ((1 - ρ * x) ^ 2)⁻¹)) hmult_g
      simp only [Multiset.count_map] at hc ⊢
      simp_rw [hinj, hinj'] at hc
      exact hc
    · have hc1 : Multiset.count x (Multiset.map hA.eigenvalues Finset.univ.val) = 0 := by
        rw [Multiset.count_eq_zero, Multiset.mem_map]
        rintro ⟨y, _, rfl⟩
        exact hx (hdom y)
      have hc2 : Multiset.count x (Multiset.map hA'.eigenvalues Finset.univ.val) = 0 := by
        rw [Multiset.count_eq_zero, Multiset.mem_map]
        rintro ⟨y, _, rfl⟩
        exact hx (hdom' y)
      rw [hc1, hc2]
  have hcharpoly_eig : ∀ {M : Matrix n n ℝ} (hM : M.IsHermitian),
      M.charpoly = (Multiset.map (fun r : ℝ ↦ X - C r)
        (Multiset.map hM.eigenvalues Finset.univ.val)).prod := by
    intro M hM
    let U : Matrix n n ℝ := hM.eigenvectorUnitary.1
    have hUU : U * Uᵀ = 1 := by
      have h := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
    have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hUU, hUtU⟩, rfl⟩
    have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
    have hU_inv : U⁻¹ = Uᵀ := by
      rw [← Matrix.mul_one U⁻¹, ← hUU, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hU_det, Matrix.one_mul]
    have hspec : M = U * Matrix.diagonal hM.eigenvalues * U⁻¹ := by
      have h := hM.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← hU_inv] at h
      exact h
    conv_lhs => rw [hspec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hU_det, Matrix.one_mul, Matrix.charpoly_diagonal,
      Multiset.map_map]
    rfl
  refine ⟨hmult_eig, ?_, ?_⟩
  · rw [hcharpoly_eig hA, hcharpoly_eig hA', hmult_eig]
  · rw [hA.spectrum_real_eq_range_eigenvalues, hA'.spectrum_real_eq_range_eigenvalues]
    ext x
    simp only [Set.mem_range]
    have hmem := congrArg (x ∈ ·) hmult_eig
    exact iff_of_eq (by
      simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] using hmem)

/-- When both the contemporaneous second-moment matrix `Γ₀` and the Jacobian `D_f` are invertible
(`IsUnit Γ₀`, `IsUnit D_f`), the moment restriction `Γ₁ = [(1 - δ) I + A D_f] Γ₀` uniquely
identifies `A` (not merely up to similarity) via `A = (Γ₁ Γ₀⁻¹ - (1 - δ) I) D_f⁻¹`. -/
theorem thm_4_3_dynamic_moment_identified {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) {D_f Γ₀ : Matrix n n ℝ} (hDf : IsUnit D_f) (hΓ₀ : IsUnit Γ₀)
    (Γ₁ A : Matrix n n ℝ) (hM : popMoment δ D_f Γ₀ Γ₁ A = 0) :
    A = (Γ₁ * Γ₀⁻¹ - (1 - δ) • (1 : Matrix n n ℝ)) * D_f⁻¹ := by
  have hΓ₀_det : IsUnit Γ₀.det := (Matrix.isUnit_iff_isUnit_det Γ₀).mp hΓ₀
  have hDf_det : IsUnit D_f.det := (Matrix.isUnit_iff_isUnit_det D_f).mp hDf
  rw [popMoment_def, sub_eq_zero] at hM
  have hB : effectiveOperator δ D_f A = Γ₁ * Γ₀⁻¹ := by
    calc
      effectiveOperator δ D_f A
          = effectiveOperator δ D_f A * (Γ₀ * Γ₀⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hΓ₀_det, Matrix.mul_one]
      _ = (effectiveOperator δ D_f A * Γ₀) * Γ₀⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Γ₁ * Γ₀⁻¹ := by rw [hM]
  rw [effectiveOperator_def] at hB
  calc
    A = (A * D_f) * D_f⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDf_det, Matrix.mul_one]
    _ = (Γ₁ * Γ₀⁻¹ - (1 - δ) • (1 : Matrix n n ℝ)) * D_f⁻¹ := by
          rw [← hB, add_sub_cancel_left]

/-! ### Section 4.6: Spectral Dispersion and Non-Exchangeability -/

/-- Spectral dispersion is strictly positive whenever at least two eigenvalues differ. -/
theorem spectralDispersion_pos_of_ne {ι : Type*} [Fintype ι] (lam : ι → ℝ)
    {i j : ι} (hne : lam i ≠ lam j) :
    0 < spectralDispersion lam := by
  have : Nonempty ι := ⟨i⟩
  refine lt_of_le_of_ne (spectralDispersion_nonneg lam) fun h0 ↦ ?_
  have hall := (spectralDispersion_eq_zero_iff lam).mp h0.symm
  exact hne ((hall i).trans (hall j).symm)

/-- Every real eigenvalue of an exchangeable matrix `σ² I + τ² 𝟏 𝟏ᵀ` equals either `σ²` or
`σ² + n τ²`. -/
theorem exchangeableMatrix_eigenvalues_subset {n : Type*} [Fintype n] [DecidableEq n]
    (σSq τSq μ : ℝ) (v : n → ℝ) (hv : v ≠ 0)
    (heig : exchangeableMatrix n σSq τSq *ᵥ v = μ • v) :
    μ = σSq ∨ μ = σSq + (Fintype.card n : ℝ) * τSq := by
  have hcoord : ∀ i : n, σSq * v i + τSq * (∑ j : n, v j) = μ * v i := by
    intro i
    have hi := congrFun heig i
    simp only [exchangeableMatrix_def, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.smul_apply] at hi
    have hsum1 : ∑ x : n, ((if i = x then σSq else 0) + τSq) * v x =
        (∑ x : n, if i = x then σSq * v x else 0) + τSq * ∑ x : n, v x := by
      simp_rw [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simpa [hsum1] using hi
  by_cases hsum : ∑ j : n, v j = 0
  · left
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hci := hcoord i
    rw [hsum, mul_zero, add_zero] at hci
    exact (mul_right_cancel₀ hi hci).symm
  · right
    have htot : ∑ i : n, (σSq * v i + τSq * ∑ j : n, v j) = ∑ i : n, μ * v i :=
      Finset.sum_congr rfl fun i _ ↦ hcoord i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at htot
    have hfac : (σSq + (Fintype.card n : ℝ) * τSq) * (∑ j : n, v j) = μ * (∑ j : n, v j) := by
      linarith
    exact (mul_right_cancel₀ hsum hfac).symm

/-- If `A` is symmetric with `ρ ≠ 0`, `σ² > 0`, `1 - ρ λ_k > 0`, and at least three distinct
eigenvalues, then its induced spatial covariance operator `Σ_U = σ² (I - ρ A)⁻¹ (I - ρ Aᵀ)⁻¹`
cannot equal any exchangeable matrix `σ₀² I + τ₀² 𝟏 𝟏ᵀ`. -/
theorem not_spatialCovOperator_eq_exchangeable_of_three_eigenvalues {n : Type*}
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {ρ σSq : ℝ} (hρ : ρ ≠ 0) (hσ : 0 < σSq)
    (hdom : ∀ k : n, ρ * hA.eigenvalues k < 1)
    {k₁ k₂ k₃ : n}
    (h12 : hA.eigenvalues k₁ ≠ hA.eigenvalues k₂)
    (h13 : hA.eigenvalues k₁ ≠ hA.eigenvalues k₃)
    (h23 : hA.eigenvalues k₂ ≠ hA.eigenvalues k₃)
    (σ₀Sq τ₀Sq : ℝ) :
    spatialCovOperator A ρ σSq ≠ exchangeableMatrix n σ₀Sq τ₀Sq := by
  intro heq
  have hA_symm : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  let U : Matrix n n ℝ := hA.eigenvectorUnitary.1
  have hUU : U * Uᵀ = 1 := by
    have h := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  let d : n → ℝ := fun k ↦ 1 - ρ * hA.eigenvalues k
  have hd_pos : ∀ k, 0 < d k := fun k ↦ sub_pos.mpr (hdom k)
  have h1sub : 1 - ρ • A = U * Matrix.diagonal d * Uᵀ := by
    have h := hA.one_sub_smul_eq_conjStarAlgAut_diagonal ρ
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have h1sub_inv : (1 - ρ • A)⁻¹ = U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ := by
    have hmul : (1 - ρ • A) * (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ) = 1 := by
      rw [h1sub]
      calc
        U * Matrix.diagonal d * Uᵀ * (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ)
            = U * (Matrix.diagonal d * (Uᵀ * (U * (Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ)))) := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal (fun k ↦ (d k)⁻¹)) * Uᵀ := by
              rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
                ← Matrix.mul_assoc (Matrix.diagonal d), ← Matrix.mul_assoc U]
        _ = U * 1 * Uᵀ := by
              congr 2
              ext i j
              by_cases hij : i = j
              · subst hij
                simp [mul_inv_cancel₀ (hd_pos i).ne']
              · simp [hij]
        _ = 1 := by rw [Matrix.mul_one, hUU]
    have h1unit : IsUnit (1 - ρ • A) := by
      refine ⟨⟨1 - ρ • A, U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ, hmul, ?_⟩, rfl⟩
      exact mul_eq_one_comm.mp hmul
    have h1det : IsUnit (1 - ρ • A).det := (Matrix.isUnit_iff_isUnit_det _).mp h1unit
    calc
      (1 - ρ • A)⁻¹ = (1 - ρ • A)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 - ρ • A)⁻¹ * ((1 - ρ • A) * (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ)) := by
            rw [hmul]
      _ = ((1 - ρ • A)⁻¹ * (1 - ρ • A)) * (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ) := by
            rw [← Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ := by
            rw [Matrix.nonsing_inv_mul _ h1det, Matrix.one_mul]
  let g : n → ℝ := fun k ↦ σSq * ((d k) ^ 2)⁻¹
  have hspatial : spatialCovOperator A ρ σSq = U * Matrix.diagonal g * Uᵀ := by
    rw [spatialCovOperator_def, hA_symm, h1sub_inv]
    calc
      σSq • (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ *
          (U * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ))
          = σSq • (U * (Matrix.diagonal (fun k ↦ (d k)⁻¹) *
              (Uᵀ * (U * (Matrix.diagonal (fun k ↦ (d k)⁻¹) * Uᵀ))))) := by
            simp only [Matrix.mul_assoc]
      _ = σSq • (U * (Matrix.diagonal (fun k ↦ (d k)⁻¹) *
              Matrix.diagonal (fun k ↦ (d k)⁻¹)) * Uᵀ) := by
            rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
              ← Matrix.mul_assoc (Matrix.diagonal (fun k ↦ (d k)⁻¹)), ← Matrix.mul_assoc U]
      _ = U * (σSq • (Matrix.diagonal (fun k ↦ (d k)⁻¹) *
              Matrix.diagonal (fun k ↦ (d k)⁻¹))) * Uᵀ := by
            rw [← smul_mul_assoc, ← mul_smul_comm]
      _ = U * Matrix.diagonal g * Uᵀ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp [g, sq]
            · simp [g, hij]
  have heig_mem : ∀ k : n, g k = σ₀Sq ∨ g k = σ₀Sq + (Fintype.card n : ℝ) * τ₀Sq := by
    intro k
    let vk : n → ℝ := U *ᵥ Pi.single k 1
    have hvk_ne : vk ≠ 0 := by
      intro h0
      have h1 : Uᵀ *ᵥ vk = 0 := by rw [h0, Matrix.mulVec_zero]
      have h2 : Uᵀ *ᵥ vk = Pi.single k 1 := by
        dsimp only [vk]
        rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      rw [h1] at h2
      simpa using congrFun h2 k
    have hvk_eig : exchangeableMatrix n σ₀Sq τ₀Sq *ᵥ vk = g k • vk := by
      rw [← heq, hspatial]
      have hdiag_single : Matrix.diagonal g *ᵥ Pi.single k 1 = g k • Pi.single k 1 := by
        ext i
        by_cases hik : i = k
        · subst hik
          simp [Matrix.mulVec_single]
        · simp [Matrix.mulVec_single, hik]
      dsimp only [vk]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal g) Uᵀ U,
        hUtU, Matrix.mul_one, ← Matrix.mulVec_mulVec, hdiag_single, Matrix.mulVec_smul]
    exact exchangeableMatrix_eigenvalues_subset σ₀Sq τ₀Sq (g k) vk hvk_ne hvk_eig
  have hginj : ∀ a b : n, g a = g b → hA.eigenvalues a = hA.eigenvalues b := by
    intro a b hab
    have h1 : ((d a) ^ 2)⁻¹ = ((d b) ^ 2)⁻¹ := mul_left_cancel₀ hσ.ne' hab
    have h2 : (d a) ^ 2 = (d b) ^ 2 := inv_injective h1
    have h3 : d a = d b := by nlinarith [hd_pos a, hd_pos b]
    have hd_eq : 1 - ρ * hA.eigenvalues a = 1 - ρ * hA.eigenvalues b := h3
    exact mul_left_cancel₀ hρ (by linarith)
  rcases heig_mem k₁ with h1 | h1 <;> rcases heig_mem k₂ with h2 | h2 <;>
    rcases heig_mem k₃ with h3 | h3
  · exact h12 (hginj k₁ k₂ (h1.trans h2.symm))
  · exact h12 (hginj k₁ k₂ (h1.trans h2.symm))
  · exact h13 (hginj k₁ k₃ (h1.trans h3.symm))
  · exact h23 (hginj k₂ k₃ (h2.trans h3.symm))
  · exact h23 (hginj k₂ k₃ (h2.trans h3.symm))
  · exact h13 (hginj k₁ k₃ (h1.trans h3.symm))
  · exact h12 (hginj k₁ k₂ (h1.trans h2.symm))
  · exact h12 (hginj k₁ k₂ (h1.trans h2.symm))

end IdentificationTheorems

end Papers.arxiv_2604_04961
