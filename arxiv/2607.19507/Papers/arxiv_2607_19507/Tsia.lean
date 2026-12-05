module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Serkan Gugercin, Till
   Peters, "Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality
   Conditions for Model Reduction, and Algorithmic Solutions", arXiv:2607.19507v1,
   https://arxiv.org/abs/2607.19507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19507.Optimality

/-!
# Petrov–Galerkin Projection Characterization and BQO-TSIA Convergence Optimality

Formalization of Section 6.1 (`\label{thm:redsysproj}`, `\eqref{eq:red_mat1}`–`\eqref{eq:red_mat5}`)
and Section 6.2 (`\label{alg:BQO_TSIA}`, convergence optimality theorem) of `arXiv:2607.19507`
(*Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality Conditions for
Model Reduction, and Algorithmic Solutions* by Heike Faßbender, Serkan Gugercin, and Till Peters).

## Main declarations

* `petrovGalerkin_eq_of_h2OptimalityConditions`, `petrovGalerkin_eq_of_isLocalMin`:
  Theorem `\label{thm:redsysproj}`, showing that an $\mathcal{H}_2$-optimal reduced BQO system
  with invertible `\widehat{P}` and `\Psi` is realized by the Petrov–Galerkin projection with
  `V = X * \widehat{P}^{-1}` and `W = \Pi * \Psi^{-1}`.
* `h2ProjReducedRealization`, `h2ProjReducedRealization_eq_similarityTransform`,
  `h2ProjReducedRealization_A`, `h2ProjReducedRealization_B`, `h2ProjReducedRealization_C`,
  `h2ProjReducedRealization_N`, `h2ProjReducedRealization_M`: state-space transformation
  `\widehat{x} = \widehat{P} z` yielding the projection-only realization
  `\eqref{eq:red_mat1}`–`\eqref{eq:red_mat5}` depending only on `X` and `\Pi`.
* `IsBqoTsiaStep`, `bqoTsiaDirectStep`, `isBqoTsiaStep_bqoTsiaDirectStep`,
  `IsBqoTsiaTrajectory`: formal specification of Algorithm 1 (`\label{alg:BQO_TSIA}`, BQO-TSIA).
* `h2OptimalityConditions_of_bqoTsia_converged`, `h2OptimalityConditions_of_bqoTsia_fixedPoint`,
  `h2OptimalityConditions_of_bqoTsia_trajectory_converged`: convergence optimality theorem for
  BQO-TSIA (Section 6.2, lines 919–968), establishing `\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`
  whenever consecutive iterates agree up to a nonsingular state-space similarity transformation
  `T` (`\eqref{eq:sysbar}`).

## Source correspondence

* Section 6.1 (`\label{sec:6}`):
  - `\label{thm:redsysproj}`: `petrovGalerkin_eq_of_h2OptimalityConditions`,
    `petrovGalerkin_eq_of_isLocalMin`.
  - `\eqref{eq:red_mat1}`–`\eqref{eq:red_mat5}`: `h2ProjReducedRealization`,
    `h2ProjReducedRealization_eq_similarityTransform`.
* Section 6.2 (`BQO-TSIA`):
  - `\label{alg:BQO_TSIA}` (`\eqref{eq:alg1a}`–`\eqref{eq:alg1b}`): `IsBqoTsiaStep`,
    `bqoTsiaDirectStep`, `IsBqoTsiaTrajectory`.
  - Convergence optimality theorem (`\eqref{eq:sysbar}`, `\eqref{eq:WVWproj}`,
    `\eqref{eq:sylv_opt}`): `h2OptimalityConditions_of_bqoTsia_converged`,
    `h2OptimalityConditions_of_bqoTsia_fixedPoint`,
    `h2OptimalityConditions_of_bqoTsia_trajectory_converged`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_19507

open Filter MeasureTheory Topology
open scoped Kronecker Matrix

/-! ### 1. Matrix Inversion Helpers for Square Real Matrices -/

section SquareMatrixInvHelpers

variable {r : Type*} [Fintype r] [DecidableEq r]

private lemma matrix_mul_inv_of_isUnit {A : Matrix r r ℝ} (hA : IsUnit A) :
    A * A⁻¹ = 1 := by
  rw [Matrix.nonsing_inv_eq_ringInverse, ← hA.unit_spec, Ring.inverse_unit, Units.mul_inv]

private lemma matrix_inv_mul_of_isUnit {A : Matrix r r ℝ} (hA : IsUnit A) :
    A⁻¹ * A = 1 := by
  rw [Matrix.nonsing_inv_eq_ringInverse, ← hA.unit_spec, Ring.inverse_unit, Units.inv_mul]

private lemma matrix_isUnit_inv {A : Matrix r r ℝ} (hA : IsUnit A) :
    IsUnit A⁻¹ :=
  Matrix.isUnit_nonsing_inv_iff.mpr hA

private lemma matrix_isUnit_transpose {A : Matrix r r ℝ} (hA : IsUnit A) :
    IsUnit Aᵀ := by
  obtain ⟨u, hux⟩ := hA
  refine ⟨⟨u.1ᵀ, u.2ᵀ, ?_, ?_⟩, ?_⟩
  · rw [← Matrix.transpose_mul, u.inv_val, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, u.val_inv, Matrix.transpose_one]
  · exact congrArg Matrix.transpose hux

private lemma matrix_mul_inv_eq {A B : Matrix r r ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  calc (A * B) * (B⁻¹ * A⁻¹)
      = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * 1 * A⁻¹ := by rw [matrix_mul_inv_of_isUnit hB]
    _ = A * A⁻¹ := by rw [Matrix.mul_one]
    _ = 1 := matrix_mul_inv_of_isUnit hA

private lemma matrix_inv_transpose_of_isSymm {A : Matrix r r ℝ} (hSymm : A.IsSymm) :
    (A⁻¹)ᵀ = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hSymm.eq]

end SquareMatrixInvHelpers

private lemma bqoRealization_ext {r m p : Type*} {S1 S2 : BqoRealization r m p}
    (hA : S1.A = S2.A) (hB : S1.B = S2.B) (hC : S1.C = S2.C)
    (hN : ∀ k, S1.N k = S2.N k) (hM : ∀ j, S1.M j = S2.M j) : S1 = S2 := by
  cases S1; cases S2; cases hA; cases hB; cases hC
  have hN' := funext hN; have hM' := funext hM; cases hN'; cases hM'; rfl

/-! ### 2. Petrov–Galerkin Projection Characterization (`\label{thm:redsysproj}`) -/

section PetrovGalerkinOptimality

variable {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]

omit [Fintype m] [Fintype p] in
/-- Biorthogonality `W^T V = I_r` for `V = X \widehat{P}^{-1}` and `W = \Pi \Psi^{-1}` under
`\eqref{eq:optcond1}`. -/
theorem transpose_W_mul_V_eq_one
    {Phat : Matrix r r ℝ} {X : Matrix n r ℝ} {Ψ : Matrix r r ℝ} {PiMat : Matrix n r ℝ}
    (hΨSymm : Ψ.IsSymm) (huPhat : IsUnit Phat) (huΨ : IsUnit Ψ)
    (hopt1 : Ψ * Phat - PiMatᵀ * X = 0) :
    (PiMat * Ψ⁻¹)ᵀ * (X * Phat⁻¹) = 1 := by
  have h1 : PiMatᵀ * X = Ψ * Phat := (sub_eq_zero.mp hopt1).symm
  calc (PiMat * Ψ⁻¹)ᵀ * (X * Phat⁻¹)
      = (Ψ⁻¹)ᵀ * (PiMatᵀ * X) * Phat⁻¹ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Ψ⁻¹ * (Ψ * Phat) * Phat⁻¹ := by rw [matrix_inv_transpose_of_isSymm hΨSymm, h1]
    _ = (Ψ⁻¹ * Ψ) * (Phat * Phat⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [matrix_inv_mul_of_isUnit huΨ, matrix_mul_inv_of_isUnit huPhat]
    _ = 1 := Matrix.mul_one 1

omit [Fintype p] in
/-- Theorem `\label{thm:redsysproj}` (first-order optimality form): if `(S, Shat, Phat, X, Ψ, \Pi)`
satisfies `\eqref{eq:P_red}`, `\eqref{eq:P_mix}`, and `H2OptimalityConditions`, with symmetric
invertible `Phat` and `Ψ`, then `Shat` equals the Petrov–Galerkin projection of `S` with
`V = X * Phat⁻¹` and `W = \Pi * Ψ⁻¹`. -/
theorem petrovGalerkin_eq_of_h2OptimalityConditions
    {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    {Phat : Matrix r r ℝ} {X : Matrix n r ℝ} {Ψ : Matrix r r ℝ} {PiMat : Matrix n r ℝ}
    (hPhatSymm : Phat.IsSymm) (hΨSymm : Ψ.IsSymm)
    (huPhat : IsUnit Phat) (huΨ : IsUnit Ψ)
    (hP_red : Shat.A * Phat + Phat * Shat.Aᵀ +
      ∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ + Shat.B * Shat.Bᵀ = 0)
    (hP_mix : S.A * X + X * Shat.Aᵀ +
      ∑ k : m, S.N k * X * (Shat.N k)ᵀ + S.B * Shat.Bᵀ = 0)
    (hopt : H2OptimalityConditions S Shat Phat X Ψ PiMat) :
    S.petrovGalerkin (X * Phat⁻¹) (PiMat * Ψ⁻¹) = Shat := by
  obtain ⟨hopt1, hopt2, hopt3, hopt4, hopt5⟩ := hopt
  set V := X * Phat⁻¹
  set W := PiMat * Ψ⁻¹
  have hWV : Wᵀ * V = 1 := transpose_W_mul_V_eq_one hΨSymm huPhat huΨ hopt1
  have hB : (S.petrovGalerkin V W).B = Shat.B := by
    have h2 : PiMatᵀ * S.B = Ψ * Shat.B := (sub_eq_zero.mp hopt2).symm
    calc (Wᵀ * V)⁻¹ * Wᵀ * S.B
        = (1 : Matrix r r ℝ)⁻¹ * (PiMat * Ψ⁻¹)ᵀ * S.B := by rw [hWV]
      _ = Ψ⁻¹ * (PiMatᵀ * S.B) := by
          rw [inv_one, Matrix.one_mul, Matrix.transpose_mul,
            matrix_inv_transpose_of_isSymm hΨSymm, Matrix.mul_assoc]
      _ = Ψ⁻¹ * (Ψ * Shat.B) := by rw [h2]
      _ = (Ψ⁻¹ * Ψ) * Shat.B := (Matrix.mul_assoc _ _ _).symm
      _ = Shat.B := by rw [matrix_inv_mul_of_isUnit huΨ, Matrix.one_mul]
  have hC : (S.petrovGalerkin V W).C = Shat.C := by
    have h4 : S.C * X = Shat.C * Phat := (sub_eq_zero.mp hopt4).symm
    calc S.C * (X * Phat⁻¹)
        = (S.C * X) * Phat⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (Shat.C * Phat) * Phat⁻¹ := by rw [h4]
      _ = Shat.C * (Phat * Phat⁻¹) := Matrix.mul_assoc _ _ _
      _ = Shat.C := by rw [matrix_mul_inv_of_isUnit huPhat, Matrix.mul_one]
  have hN : ∀ k : m, (S.petrovGalerkin V W).N k = Shat.N k := fun k ↦ by
    have h3 : PiMatᵀ * S.N k * X = Ψ * Shat.N k * Phat := (sub_eq_zero.mp (hopt3 k)).symm
    calc (Wᵀ * V)⁻¹ * Wᵀ * S.N k * V
        = (1 : Matrix r r ℝ)⁻¹ * (PiMat * Ψ⁻¹)ᵀ * S.N k * (X * Phat⁻¹) := by rw [hWV]
      _ = Ψ⁻¹ * (PiMatᵀ * S.N k * X) * Phat⁻¹ := by
          rw [inv_one, Matrix.one_mul, Matrix.transpose_mul,
            matrix_inv_transpose_of_isSymm hΨSymm]
          simp only [Matrix.mul_assoc]
      _ = Ψ⁻¹ * (Ψ * Shat.N k * Phat) * Phat⁻¹ := by rw [h3]
      _ = (Ψ⁻¹ * Ψ) * Shat.N k * (Phat * Phat⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Shat.N k := by
          rw [matrix_inv_mul_of_isUnit huΨ, matrix_mul_inv_of_isUnit huPhat,
            Matrix.one_mul, Matrix.mul_one]
  have hM : ∀ j : p, (S.petrovGalerkin V W).M j = Shat.M j := fun j ↦ by
    have h5 : Xᵀ * S.M j * X = Phat * Shat.M j * Phat := (sub_eq_zero.mp (hopt5 j)).symm
    calc (X * Phat⁻¹)ᵀ * S.M j * (X * Phat⁻¹)
        = Phat⁻¹ * (Xᵀ * S.M j * X) * Phat⁻¹ := by
          rw [Matrix.transpose_mul, matrix_inv_transpose_of_isSymm hPhatSymm]
          simp only [Matrix.mul_assoc]
      _ = Phat⁻¹ * (Phat * Shat.M j * Phat) * Phat⁻¹ := by rw [h5]
      _ = (Phat⁻¹ * Phat) * Shat.M j * (Phat * Phat⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Shat.M j := by
          rw [matrix_inv_mul_of_isUnit huPhat, matrix_mul_inv_of_isUnit huPhat,
            Matrix.one_mul, Matrix.mul_one]
  have hA : (S.petrovGalerkin V W).A = Shat.A := by
    have hX_eq : X = V * Phat := by
      calc X = X * 1 := (Matrix.mul_one X).symm
        _ = X * (Phat⁻¹ * Phat) := by rw [matrix_inv_mul_of_isUnit huPhat]
        _ = V * Phat := (Matrix.mul_assoc _ _ _).symm
    have hWT_mix := congrArg (fun M ↦ Wᵀ * M) hP_mix
    rw [Matrix.mul_zero, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_sum] at hWT_mix
    have hterm1 : Wᵀ * (S.A * X) = ((S.petrovGalerkin V W).A) * Phat := by
      rw [hX_eq, BqoRealization.petrovGalerkin_A, hWV, inv_one, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    have hterm2 : Wᵀ * (X * Shat.Aᵀ) = Phat * Shat.Aᵀ := by
      rw [hX_eq, Matrix.mul_assoc V Phat Shat.Aᵀ, ← Matrix.mul_assoc Wᵀ V (Phat * Shat.Aᵀ),
        hWV, Matrix.one_mul]
    have hterm3 : (∑ k : m, Wᵀ * (S.N k * X * (Shat.N k)ᵀ)) =
        ∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hNk : Wᵀ * S.N k * V = Shat.N k := by
        simpa [BqoRealization.petrovGalerkin_N, hWV] using hN k
      rw [hX_eq]
      calc Wᵀ * (S.N k * (V * Phat) * (Shat.N k)ᵀ)
          = (Wᵀ * S.N k * V) * Phat * (Shat.N k)ᵀ := by simp only [Matrix.mul_assoc]
        _ = Shat.N k * Phat * (Shat.N k)ᵀ := by rw [hNk]
    have hterm4 : Wᵀ * (S.B * Shat.Bᵀ) = Shat.B * Shat.Bᵀ := by
      have hB' : Wᵀ * S.B = Shat.B := by
        simpa [BqoRealization.petrovGalerkin_B, hWV] using hB
      rw [← Matrix.mul_assoc, hB']
    rw [hterm1, hterm2, hterm3, hterm4] at hWT_mix
    have hdiff : ((S.petrovGalerkin V W).A - Shat.A) * Phat = 0 := by
      calc ((S.petrovGalerkin V W).A - Shat.A) * Phat
          = (((S.petrovGalerkin V W).A) * Phat + Phat * Shat.Aᵀ +
              ∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ + Shat.B * Shat.Bᵀ) -
            (Shat.A * Phat + Phat * Shat.Aᵀ +
              ∑ k : m, Shat.N k * Phat * (Shat.N k)ᵀ + Shat.B * Shat.Bᵀ) := by
              rw [Matrix.sub_mul]; abel
        _ = 0 - 0 := by rw [hWT_mix, hP_red]
        _ = 0 := sub_zero 0
    have hA_mul : (S.petrovGalerkin V W).A * Phat = Shat.A * Phat :=
      sub_eq_zero.mp (by simpa [Matrix.sub_mul] using hdiff)
    calc (S.petrovGalerkin V W).A
        = (S.petrovGalerkin V W).A * (Phat * Phat⁻¹) := by
          rw [matrix_mul_inv_of_isUnit huPhat, Matrix.mul_one]
      _ = ((S.petrovGalerkin V W).A * Phat) * Phat⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (Shat.A * Phat) * Phat⁻¹ := by rw [hA_mul]
      _ = Shat.A := by rw [Matrix.mul_assoc, matrix_mul_inv_of_isUnit huPhat, Matrix.mul_one]
  exact bqoRealization_ext hA hB hC hN hM

/-- Theorem `\label{thm:redsysproj}` (local minimizer form): if `\widehat{\mathcal{S}}` is a
locally $\mathcal{H}_2$-optimal reduced BQO system and `\widehat{P}` and `\Psi` are invertible,
then `\widehat{\mathcal{S}}` is obtained by Petrov–Galerkin projection with
`V = X \widehat{P}^{-1}` and `W = \Pi \Psi^{-1}`. -/
theorem petrovGalerkin_eq_of_isLocalMin
    [DecidableEq n] [DecidableEq m]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2)
    (hmin : IsLocalMin (fun Shat' : BqoRealization r m p ↦ h2NormSq (S.err Shat')) Shat)
    (huPhat : IsUnit (reachGramian Shat))
    (huΨ : IsUnit (optAdjLyapSol Shat)) :
    S.petrovGalerkin (crossReachGramian S Shat * (reachGramian Shat)⁻¹)
      (optAdjSylvSol S Shat * (optAdjLyapSol Shat)⁻¹) = Shat := by
  have hNT' : l2OpNorm (Matrix.of fun i (kj : m × r) ↦ (Shat.N kj.1)ᵀ i kj.2) ^ 2 <
      2 * αhat / βhat ^ 2 := by simpa [BqoRealization.NTmat_def] using hNThat
  have huPop : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N) :=
    isUnit_biquadSylvOp_of_bounds hAhat hAhat hNhat hNhat
  have huΨop : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)) :=
    isUnit_biquadSylvOp_of_bounds (IsExpDecay.transpose hAhat) (IsExpDecay.transpose hAhat)
      hNT' hNT'
  exact petrovGalerkin_eq_of_h2OptimalityConditions
    (isSymm_reachGramian hAhat hNhat)
    (isSymm_optAdjLyapSol_of_isUnit huPop huΨop hMhat)
    huPhat huΨ
    (reachGramian_eq hAhat hNhat)
    (crossReachGramian_eq hA hAhat hN hNhat)
    (h2OptimalityConditions_of_isLocalMin hA hAhat hM hMhat hN hNhat hNT hNThat hmin)

/-- Equivalent projection realization `\eqref{eq:red_mat1}`–`\eqref{eq:red_mat5}` constructed
directly from `(X, \Pi)` without explicitly computing `\widehat{P}` and `\Psi`. -/
def h2ProjReducedRealization (S : BqoRealization n m p) (X PiMat : Matrix n r ℝ) :
    BqoRealization r m p :=
  S.petrovGalerkin X PiMat

omit [Fintype m] [Fintype p] in
theorem h2ProjReducedRealization_def (S : BqoRealization n m p) (X PiMat : Matrix n r ℝ) :
    h2ProjReducedRealization S X PiMat = S.petrovGalerkin X PiMat :=
  rfl

omit [Fintype m] [Fintype p] in
theorem h2ProjReducedRealization_A (S : BqoRealization n m p) (X PiMat : Matrix n r ℝ) :
    (h2ProjReducedRealization S X PiMat).A = (PiMatᵀ * X)⁻¹ * PiMatᵀ * S.A * X := rfl

omit [Fintype m] [Fintype p] in
theorem h2ProjReducedRealization_B (S : BqoRealization n m p) (X PiMat : Matrix n r ℝ) :
    (h2ProjReducedRealization S X PiMat).B = (PiMatᵀ * X)⁻¹ * PiMatᵀ * S.B := rfl

omit [Fintype m] [Fintype p] in
theorem h2ProjReducedRealization_C (S : BqoRealization n m p) (X PiMat : Matrix n r ℝ) :
    (h2ProjReducedRealization S X PiMat).C = S.C * X := rfl

omit [Fintype m] [Fintype p] in
theorem h2ProjReducedRealization_N (S : BqoRealization n m p) (X PiMat : Matrix n r ℝ) (k : m) :
    (h2ProjReducedRealization S X PiMat).N k = (PiMatᵀ * X)⁻¹ * PiMatᵀ * S.N k * X := rfl

omit [Fintype m] [Fintype p] in
theorem h2ProjReducedRealization_M (S : BqoRealization n m p) (X PiMat : Matrix n r ℝ) (j : p) :
    (h2ProjReducedRealization S X PiMat).M j = Xᵀ * S.M j * X := rfl

omit [Fintype m] [Fintype p] in
/-- State-space transformation `\widehat{x} = \widehat{P} z` (lines 850–885): under
`\eqref{eq:optcond1}` and
`\widehat{\mathcal{S}} = \mathrm{petrovGalerkin}(\mathcal{S}, X\widehat{P}^{-1}, \Pi\Psi^{-1})`,
`h2ProjReducedRealization S X \Pi` is similar to `\widehat{\mathcal{S}}` via `T = \widehat{P}`. -/
theorem h2ProjReducedRealization_eq_similarityTransform
    {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    {Phat : Matrix r r ℝ} {X : Matrix n r ℝ} {Ψ : Matrix r r ℝ} {PiMat : Matrix n r ℝ}
    (hPhatSymm : Phat.IsSymm) (hΨSymm : Ψ.IsSymm)
    (huPhat : IsUnit Phat) (huΨ : IsUnit Ψ)
    (hopt1 : Ψ * Phat - PiMatᵀ * X = 0)
    (hproj : Shat = S.petrovGalerkin (X * Phat⁻¹) (PiMat * Ψ⁻¹)) :
    IsUnit (PiMatᵀ * X) ∧
    h2ProjReducedRealization S X PiMat = Shat.similarityTransform Phat := by
  have h1 : PiMatᵀ * X = Ψ * Phat := (sub_eq_zero.mp hopt1).symm
  have huPiX : IsUnit (PiMatᵀ * X) := by rw [h1]; exact huΨ.mul huPhat
  have hinvPiX : (PiMatᵀ * X)⁻¹ = Phat⁻¹ * Ψ⁻¹ := by
    rw [h1]; exact matrix_mul_inv_eq huΨ huPhat
  have hWV : (PiMat * Ψ⁻¹)ᵀ * (X * Phat⁻¹) = 1 :=
    transpose_W_mul_V_eq_one hΨSymm huPhat huΨ hopt1
  have hWT : (PiMat * Ψ⁻¹)ᵀ = Ψ⁻¹ * PiMatᵀ := by
    rw [Matrix.transpose_mul, matrix_inv_transpose_of_isSymm hΨSymm]
  refine ⟨huPiX, bqoRealization_ext ?_ ?_ ?_ ?_ ?_⟩
  · simp only [h2ProjReducedRealization_A, BqoRealization.similarityTransform_A, hproj,
      BqoRealization.petrovGalerkin_A]
    rw [hWV, inv_one, Matrix.one_mul, hWT, hinvPiX]
    simp only [Matrix.mul_assoc]
    rw [matrix_inv_mul_of_isUnit huPhat, Matrix.mul_one]
  · simp only [h2ProjReducedRealization_B, BqoRealization.similarityTransform_B, hproj,
      BqoRealization.petrovGalerkin_B]
    rw [hWV, inv_one, Matrix.one_mul, hWT, hinvPiX]
    simp only [Matrix.mul_assoc]
  · simp only [h2ProjReducedRealization_C, BqoRealization.similarityTransform_C, hproj,
      BqoRealization.petrovGalerkin_C, Matrix.mul_assoc]
    rw [matrix_inv_mul_of_isUnit huPhat, Matrix.mul_one]
  · intro k
    simp only [h2ProjReducedRealization_N, BqoRealization.similarityTransform_N, hproj,
      BqoRealization.petrovGalerkin_N]
    rw [hWV, inv_one, Matrix.one_mul, hWT, hinvPiX]
    simp only [Matrix.mul_assoc]
    rw [matrix_inv_mul_of_isUnit huPhat, Matrix.mul_one]
  · intro j
    simp only [h2ProjReducedRealization_M, BqoRealization.similarityTransform_M, hproj,
      BqoRealization.petrovGalerkin_M]
    rw [Matrix.transpose_mul, matrix_inv_transpose_of_isSymm hPhatSymm, hPhatSymm.eq]
    simp only [Matrix.mul_assoc]
    rw [matrix_inv_mul_of_isUnit huPhat, Matrix.mul_one, ← Matrix.mul_assoc Phat Phat⁻¹,
      matrix_mul_inv_of_isUnit huPhat, Matrix.one_mul]

end PetrovGalerkinOptimality

/-! ### 3. BQO-TSIA Algorithm (`\label{alg:BQO_TSIA}`) and Convergence Optimality Theorem -/

section BqoTsia

variable {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]

/-- One iteration step of Algorithm 1 (`\label{alg:BQO_TSIA}`, Bilinear Quadratic Output
Two-Sided Iteration Algorithm) mapping current reduced realization `Sbar` to updated reduced
realization `ShatOpt`:
- Step 2 (`\eqref{eq:alg1a}`–`\eqref{eq:alg1b}`): `(Xopt, \Pi^{opt})` solves the generalized
  Sylvester equations for `(S, Sbar)`.
- Step 3: `Vopt = Xopt * F` and `Wopt = \Pi^{opt} * G` are column-space basis matrices
  (`orth(Xopt)`,
  `orth(\Pi^{opt})`) for nonsingular `F, G ∈ ℝ^{r × r}`.
- Step 4: `ShatOpt = S.petrovGalerkin Vopt Wopt`. -/
def IsBqoTsiaStep (S : BqoRealization n m p) (Sbar ShatOpt : BqoRealization r m p) : Prop :=
  ∃ (Xopt PiOpt Vopt Wopt : Matrix n r ℝ) (F G : Matrix r r ℝ),
    (S.A * Xopt + Xopt * Sbar.Aᵀ +
      ∑ k : m, S.N k * Xopt * (Sbar.N k)ᵀ + S.B * Sbar.Bᵀ = 0) ∧
    (S.Aᵀ * PiOpt + PiOpt * Sbar.A +
      ∑ k : m, (S.N k)ᵀ * PiOpt * Sbar.N k +
      (2 : ℝ) • ∑ j : p, S.M j * Xopt * Sbar.M j + S.Cᵀ * Sbar.C = 0) ∧
    IsUnit F ∧ IsUnit G ∧
    Vopt = Xopt * F ∧ Wopt = PiOpt * G ∧
    IsUnit (Woptᵀ * Vopt) ∧
    ShatOpt = S.petrovGalerkin Vopt Wopt

theorem isBqoTsiaStep_def (S : BqoRealization n m p) (Sbar ShatOpt : BqoRealization r m p) :
    IsBqoTsiaStep S Sbar ShatOpt =
      ∃ (Xopt PiOpt Vopt Wopt : Matrix n r ℝ) (F G : Matrix r r ℝ),
        (S.A * Xopt + Xopt * Sbar.Aᵀ +
          ∑ k : m, S.N k * Xopt * (Sbar.N k)ᵀ + S.B * Sbar.Bᵀ = 0) ∧
        (S.Aᵀ * PiOpt + PiOpt * Sbar.A +
          ∑ k : m, (S.N k)ᵀ * PiOpt * Sbar.N k +
          (2 : ℝ) • ∑ j : p, S.M j * Xopt * Sbar.M j + S.Cᵀ * Sbar.C = 0) ∧
        IsUnit F ∧ IsUnit G ∧
        Vopt = Xopt * F ∧ Wopt = PiOpt * G ∧
        IsUnit (Woptᵀ * Vopt) ∧
        ShatOpt = S.petrovGalerkin Vopt Wopt :=
  rfl

/-- Canonical un-orthogonalized BQO-TSIA update (`F = I_r`, `G = I_r`) using
`crossReachGramian S Sbar` and `optAdjSylvSol S Sbar`. -/
def bqoTsiaDirectStep (S : BqoRealization n m p) (Sbar : BqoRealization r m p) :
    BqoRealization r m p :=
  h2ProjReducedRealization S (crossReachGramian S Sbar) (optAdjSylvSol S Sbar)

theorem bqoTsiaDirectStep_def (S : BqoRealization n m p) (Sbar : BqoRealization r m p) :
    bqoTsiaDirectStep S Sbar =
      h2ProjReducedRealization S (crossReachGramian S Sbar) (optAdjSylvSol S Sbar) :=
  rfl

theorem isBqoTsiaStep_bqoTsiaDirectStep
    {S : BqoRealization n m p} {Sbar : BqoRealization r m p}
    (huX : IsUnit (biquadSylvOp S.A Sbar.A S.N Sbar.N))
    (huPi : IsUnit (biquadSylvOp S.Aᵀ Sbar.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Sbar.N k)ᵀ)))
    (huProj : IsUnit ((optAdjSylvSol S Sbar)ᵀ * crossReachGramian S Sbar)) :
    IsBqoTsiaStep S Sbar (bqoTsiaDirectStep S Sbar) := by
  refine ⟨crossReachGramian S Sbar, optAdjSylvSol S Sbar,
    crossReachGramian S Sbar, optAdjSylvSol S Sbar, 1, 1,
    ?_, optAdjSylvSol_eq_of_isUnit huPi, isUnit_one, isUnit_one,
    (Matrix.mul_one _).symm, (Matrix.mul_one _).symm, huProj, rfl⟩
  have h := biquadSylvOp_biquadSylvSolve_of_isUnit huX (S.B * Sbar.Bᵀ)
  simpa [crossReachGramian_def, biquadSylvOp_apply] using h

/-- Sequence of iterates generated by Algorithm 1 (`\label{alg:BQO_TSIA}`). -/
def IsBqoTsiaTrajectory (S : BqoRealization n m p)
    (Sseq : ℕ → BqoRealization r m p) : Prop :=
  ∀ i : ℕ, IsBqoTsiaStep S (Sseq i) (Sseq (i + 1))

theorem isBqoTsiaTrajectory_def (S : BqoRealization n m p)
    (Sseq : ℕ → BqoRealization r m p) :
    IsBqoTsiaTrajectory S Sseq = ∀ i : ℕ, IsBqoTsiaStep S (Sseq i) (Sseq (i + 1)) :=
  rfl

/-- Key projection identity `\eqref{eq:WVWproj}` in the convergence proof of `\label{alg:BQO_TSIA}`:
when `Vopt = Xopt * F` and `Wopt = \Pi^{opt} * G` with nonsingular `F, G` and `Wopt^T Vopt`,
`((Wopt)^T Vopt)^{-1} (Wopt)^T = F^{-1} ((\Pi^{opt})^T X^{opt})^{-1} (\Pi^{opt})^T`. -/
theorem tsia_proj_factor_eq {Xopt PiOpt : Matrix n r ℝ} {F G : Matrix r r ℝ}
    (huF : IsUnit F) (huG : IsUnit G)
    (huWV : IsUnit ((PiOpt * G)ᵀ * (Xopt * F))) :
    IsUnit (PiOptᵀ * Xopt) ∧
    ((PiOpt * G)ᵀ * (Xopt * F))⁻¹ * (PiOpt * G)ᵀ = F⁻¹ * (PiOptᵀ * Xopt)⁻¹ * PiOptᵀ := by
  have hWV_eq : (PiOpt * G)ᵀ * (Xopt * F) = Gᵀ * (PiOptᵀ * Xopt) * F := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have huGT : IsUnit Gᵀ := matrix_isUnit_transpose huG
  have huPiX : IsUnit (PiOptᵀ * Xopt) := by
    rw [hWV_eq] at huWV
    let h1 := (huGT.unit⁻¹ * huWV.unit) * huF.unit⁻¹
    convert h1.isUnit using 1
    dsimp only [h1]
    rw [Units.val_mul, Units.val_mul, IsUnit.unit_spec]
    have hGT_inv : (↑huGT.unit⁻¹ : Matrix r r ℝ) = (Gᵀ)⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse, ← Ring.inverse_unit huGT.unit, IsUnit.unit_spec]
    have hF_inv : (↑huF.unit⁻¹ : Matrix r r ℝ) = F⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse, ← Ring.inverse_unit huF.unit, IsUnit.unit_spec]
    rw [hGT_inv, hF_inv]
    simp only [Matrix.mul_assoc]
    rw [matrix_mul_inv_of_isUnit huF, Matrix.mul_one, ← Matrix.mul_assoc (Gᵀ)⁻¹ Gᵀ,
      matrix_inv_mul_of_isUnit huGT, Matrix.one_mul]
  refine ⟨huPiX, ?_⟩
  rw [hWV_eq, matrix_mul_inv_eq (huGT.mul huPiX) huF, matrix_mul_inv_eq huGT huPiX,
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Gᵀ)⁻¹ Gᵀ, matrix_inv_mul_of_isUnit huGT, Matrix.one_mul]

/-- Convergence optimality theorem for Algorithm 1 (`\label{alg:BQO_TSIA}`, Section 6.2,
lines 919–968): if a BQO-TSIA iterate `ShatOpt` obtained from `Sbar` satisfies
`Sbar = ShatOpt.similarityTransform T` for a nonsingular `T ∈ ℝ^{r × r}` (`\eqref{eq:sysbar}`),
and the generalized Lyapunov/Sylvester equations at `ShatOpt` are uniquely solvable (`IsUnit` of
`biquadSylvOp`), then `ShatOpt` fulfills all five first-order necessary $\mathcal{H}_2$
optimality conditions `\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`. -/
theorem h2OptimalityConditions_of_bqoTsia_converged
    {S : BqoRealization n m p} {Sbar ShatOpt : BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm)
    (huP : IsUnit (biquadSylvOp ShatOpt.A ShatOpt.A ShatOpt.N ShatOpt.N))
    (huX : IsUnit (biquadSylvOp S.A ShatOpt.A S.N ShatOpt.N))
    (huΨ : IsUnit (biquadSylvOp ShatOpt.Aᵀ ShatOpt.Aᵀ
      (fun k ↦ (ShatOpt.N k)ᵀ) (fun k ↦ (ShatOpt.N k)ᵀ)))
    (huPi : IsUnit (biquadSylvOp S.Aᵀ ShatOpt.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (ShatOpt.N k)ᵀ)))
    (hstep : IsBqoTsiaStep S Sbar ShatOpt)
    {T : Matrix r r ℝ} (huT : IsUnit T)
    (hsim : Sbar = ShatOpt.similarityTransform T) :
    H2OptimalityConditions S ShatOpt (reachGramian ShatOpt) (crossReachGramian S ShatOpt)
      (optAdjLyapSol ShatOpt) (optAdjSylvSol S ShatOpt) := by
  obtain ⟨Xopt, PiOpt, Vopt, Wopt, F, G, hSylv1, hSylv2, huF, huG, hV, hW, huWV, hproj⟩ := hstep
  have huWV' : IsUnit ((PiOpt * G)ᵀ * (Xopt * F)) := by rwa [← hV, ← hW]
  obtain ⟨huPiX, hWVW⟩ := tsia_proj_factor_eq huF huG huWV'
  have hWVW' : (Woptᵀ * Vopt)⁻¹ * Woptᵀ = F⁻¹ * (PiOptᵀ * Xopt)⁻¹ * PiOptᵀ := by
    rwa [hV, hW]
  have hMhatSymm : ∀ j, (ShatOpt.M j).IsSymm := fun j ↦ by
    rw [hproj]; exact BqoRealization.isSymm_petrovGalerkin_M hM Vopt Wopt j
  have hPsymm : (reachGramian ShatOpt).IsSymm := by
    refine isSymm_biquadSylvSolve_of_isUnit huP ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hΨsymm : (optAdjLyapSol ShatOpt).IsSymm :=
    isSymm_optAdjLyapSol_of_isUnit huP huΨ hMhatSymm
  have huTT : IsUnit Tᵀ := matrix_isUnit_transpose huT
  have huFT : IsUnit Fᵀ := matrix_isUnit_transpose huF
  have hXopt_eq : Xopt = Vopt * F⁻¹ := by
    rw [hV, Matrix.mul_assoc, matrix_mul_inv_of_isUnit huF, Matrix.mul_one]
  -- Step A: `reachGramian ShatOpt = F⁻¹ * Tᵀ` (lines 936–942)
  have hPhat_eq : reachGramian ShatOpt = F⁻¹ * Tᵀ := by
    have hmul := congrArg (fun M ↦ ((Woptᵀ * Vopt)⁻¹ * Woptᵀ) * M * Tᵀ) hSylv1
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sum, Matrix.sum_mul] at hmul
    have ht1 : ((Woptᵀ * Vopt)⁻¹ * Woptᵀ) * (S.A * Xopt) * Tᵀ = ShatOpt.A * (F⁻¹ * Tᵀ) := by
      rw [hXopt_eq, hproj, BqoRealization.petrovGalerkin_A]
      simp only [Matrix.mul_assoc]
    have ht2 : ((Woptᵀ * Vopt)⁻¹ * Woptᵀ) * (Xopt * Sbar.Aᵀ) * Tᵀ =
        (F⁻¹ * Tᵀ) * ShatOpt.Aᵀ := by
      have hWVX : ((Woptᵀ * Vopt)⁻¹ * Woptᵀ) * Xopt = F⁻¹ := by
        rw [hWVW', Matrix.mul_assoc, Matrix.mul_assoc,
          matrix_inv_mul_of_isUnit huPiX, Matrix.mul_one]
      have hAbarT : Sbar.Aᵀ * Tᵀ = Tᵀ * ShatOpt.Aᵀ := by
        rw [hsim, BqoRealization.similarityTransform_A, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc,
          matrix_inv_mul_of_isUnit huTT, Matrix.mul_one]
      calc ((Woptᵀ * Vopt)⁻¹ * Woptᵀ) * (Xopt * Sbar.Aᵀ) * Tᵀ
          = (((Woptᵀ * Vopt)⁻¹ * Woptᵀ) * Xopt) * (Sbar.Aᵀ * Tᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = F⁻¹ * (Tᵀ * ShatOpt.Aᵀ) := by rw [hWVX, hAbarT]
        _ = (F⁻¹ * Tᵀ) * ShatOpt.Aᵀ := (Matrix.mul_assoc _ _ _).symm
    have ht3 : (∑ k : m, ((Woptᵀ * Vopt)⁻¹ * Woptᵀ) * (S.N k * Xopt * (Sbar.N k)ᵀ) * Tᵀ) =
        ∑ k : m, ShatOpt.N k * (F⁻¹ * Tᵀ) * (ShatOpt.N k)ᵀ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hNbarT : (Sbar.N k)ᵀ * Tᵀ = Tᵀ * (ShatOpt.N k)ᵀ := by
        rw [hsim, BqoRealization.similarityTransform_N, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc,
          matrix_inv_mul_of_isUnit huTT, Matrix.mul_one]
      rw [hXopt_eq]
      nth_rw 1 [hproj]
      rw [BqoRealization.petrovGalerkin_N]
      calc ((Woptᵀ * Vopt)⁻¹ * Woptᵀ) * (S.N k * (Vopt * F⁻¹) * (Sbar.N k)ᵀ) * Tᵀ
          = ((Woptᵀ * Vopt)⁻¹ * Woptᵀ * S.N k * Vopt) * F⁻¹ * ((Sbar.N k)ᵀ * Tᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = ((Woptᵀ * Vopt)⁻¹ * Woptᵀ * S.N k * Vopt) * (F⁻¹ * Tᵀ) * (ShatOpt.N k)ᵀ := by
              rw [hNbarT]; simp only [Matrix.mul_assoc]
    have ht4 : ((Woptᵀ * Vopt)⁻¹ * Woptᵀ) * (S.B * Sbar.Bᵀ) * Tᵀ = ShatOpt.B * ShatOpt.Bᵀ := by
      have hBbarT : Sbar.Bᵀ * Tᵀ = ShatOpt.Bᵀ := by
        rw [hsim, BqoRealization.similarityTransform_B, Matrix.transpose_mul,
          Matrix.transpose_nonsing_inv, Matrix.mul_assoc,
          matrix_inv_mul_of_isUnit huTT, Matrix.mul_one]
      nth_rw 1 [hproj]
      rw [BqoRealization.petrovGalerkin_B]
      calc ((Woptᵀ * Vopt)⁻¹ * Woptᵀ) * (S.B * Sbar.Bᵀ) * Tᵀ
          = ((Woptᵀ * Vopt)⁻¹ * Woptᵀ * S.B) * (Sbar.Bᵀ * Tᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = ((Woptᵀ * Vopt)⁻¹ * Woptᵀ * S.B) * ShatOpt.Bᵀ := by rw [hBbarT]
    rw [ht1, ht2, ht3, ht4] at hmul
    exact biquadSylvSolve_eq_of_eq_of_isUnit huP (by simpa [biquadSylvOp_apply] using hmul)
  have hPhat_eq_T : reachGramian ShatOpt = T * (F⁻¹)ᵀ := by
    calc reachGramian ShatOpt = (reachGramian ShatOpt)ᵀ := hPsymm.eq.symm
      _ = (F⁻¹ * Tᵀ)ᵀ := by rw [hPhat_eq]
      _ = T * (F⁻¹)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  -- Step B: `optAdjLyapSol ShatOpt = (T⁻¹)ᵀ * \Pi^{opt}^T * Xopt * F` (line 943)
  have hΨ_eq : optAdjLyapSol ShatOpt = (T⁻¹)ᵀ * PiOptᵀ * Xopt * F := by
    have hW_proj : Wopt * ((Woptᵀ * Vopt)⁻¹)ᵀ = PiOpt * (Xoptᵀ * PiOpt)⁻¹ * (Fᵀ)⁻¹ := by
      have htr := congrArg Matrix.transpose hWVW'
      simpa [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc] using htr
    have huXPi : IsUnit (Xoptᵀ * PiOpt) := by
      simpa [Matrix.transpose_mul] using matrix_isUnit_transpose huPiX
    have hmul := congrArg (fun M ↦ Voptᵀ * M * T⁻¹) hSylv2
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at hmul
    have hs1 : Voptᵀ * (S.Aᵀ * PiOpt) * T⁻¹ =
        ShatOpt.Aᵀ * (Fᵀ * Xoptᵀ * PiOpt * T⁻¹) := by
      have hAT : ShatOpt.Aᵀ = Voptᵀ * S.Aᵀ * (PiOpt * (Xoptᵀ * PiOpt)⁻¹ * (Fᵀ)⁻¹) := by
        rw [hproj, BqoRealization.petrovGalerkin_A, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
        rw [hW_proj]
        simp only [Matrix.mul_assoc]
      rw [hAT, hV, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Fᵀ)⁻¹ Fᵀ, matrix_inv_mul_of_isUnit huFT, Matrix.one_mul,
        ← Matrix.mul_assoc Xoptᵀ PiOpt, ← Matrix.mul_assoc (Xoptᵀ * PiOpt)⁻¹,
        matrix_inv_mul_of_isUnit huXPi, Matrix.one_mul]
    have hs2 : Voptᵀ * (PiOpt * Sbar.A) * T⁻¹ =
        (Fᵀ * Xoptᵀ * PiOpt * T⁻¹) * ShatOpt.A := by
      have hAbar : Sbar.A * T⁻¹ = T⁻¹ * ShatOpt.A := by
        rw [hsim, BqoRealization.similarityTransform_A, Matrix.mul_assoc,
          matrix_mul_inv_of_isUnit huT, Matrix.mul_one]
      rw [hV, Matrix.transpose_mul]
      calc Fᵀ * Xoptᵀ * (PiOpt * Sbar.A) * T⁻¹
          = Fᵀ * Xoptᵀ * PiOpt * (Sbar.A * T⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (Fᵀ * Xoptᵀ * PiOpt * T⁻¹) * ShatOpt.A := by
            rw [hAbar]; simp only [Matrix.mul_assoc]
    have hs3 : (∑ k : m, Voptᵀ * ((S.N k)ᵀ * PiOpt * Sbar.N k) * T⁻¹) =
        ∑ k : m, (ShatOpt.N k)ᵀ * (Fᵀ * Xoptᵀ * PiOpt * T⁻¹) * ShatOpt.N k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hNT : (ShatOpt.N k)ᵀ = Voptᵀ * (S.N k)ᵀ * (PiOpt * (Xoptᵀ * PiOpt)⁻¹ * (Fᵀ)⁻¹) := by
        rw [hproj, BqoRealization.petrovGalerkin_N, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
        rw [hW_proj]
        simp only [Matrix.mul_assoc]
      have hNbar : Sbar.N k * T⁻¹ = T⁻¹ * ShatOpt.N k := by
        rw [hsim, BqoRealization.similarityTransform_N, Matrix.mul_assoc,
          matrix_mul_inv_of_isUnit huT, Matrix.mul_one]
      rw [hNT, hV, Matrix.transpose_mul]
      calc Fᵀ * Xoptᵀ * ((S.N k)ᵀ * PiOpt * Sbar.N k) * T⁻¹
          = Fᵀ * Xoptᵀ * (S.N k)ᵀ * PiOpt * (Sbar.N k * T⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Fᵀ * Xoptᵀ * (S.N k)ᵀ * (PiOpt * (Xoptᵀ * PiOpt)⁻¹ * (Fᵀ)⁻¹ * (Fᵀ * Xoptᵀ * PiOpt)) *
              (T⁻¹ * ShatOpt.N k) := by
            rw [hNbar]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Fᵀ)⁻¹ Fᵀ, matrix_inv_mul_of_isUnit huFT, Matrix.one_mul,
              ← Matrix.mul_assoc Xoptᵀ PiOpt, ← Matrix.mul_assoc (Xoptᵀ * PiOpt)⁻¹,
              matrix_inv_mul_of_isUnit huXPi, Matrix.one_mul]
        _ = (Fᵀ * Xoptᵀ * (S.N k)ᵀ * (PiOpt * (Xoptᵀ * PiOpt)⁻¹ * (Fᵀ)⁻¹)) *
              (Fᵀ * Xoptᵀ * PiOpt * T⁻¹) * ShatOpt.N k := by
            simp only [Matrix.mul_assoc]
    have hs4 : (2 : ℝ) • ∑ j : p, Voptᵀ * (S.M j * Xopt * Sbar.M j) * T⁻¹ =
        (2 : ℝ) • ∑ j : p, ShatOpt.M j * reachGramian ShatOpt * ShatOpt.M j := by
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hMbar : Sbar.M j * T⁻¹ = Tᵀ * ShatOpt.M j := by
        rw [hsim, BqoRealization.similarityTransform_M, Matrix.mul_assoc,
          matrix_mul_inv_of_isUnit huT, Matrix.mul_one]
      rw [hXopt_eq, hPhat_eq]
      nth_rw 1 [hproj]
      rw [BqoRealization.petrovGalerkin_M]
      calc Voptᵀ * (S.M j * (Vopt * F⁻¹) * Sbar.M j) * T⁻¹
          = (Voptᵀ * S.M j * Vopt) * F⁻¹ * (Sbar.M j * T⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (Voptᵀ * S.M j * Vopt) * (F⁻¹ * Tᵀ) * ShatOpt.M j := by
            rw [hMbar]; simp only [Matrix.mul_assoc]
    have hs5 : Voptᵀ * (S.Cᵀ * Sbar.C) * T⁻¹ = ShatOpt.Cᵀ * ShatOpt.C := by
      have hCbar : Sbar.C * T⁻¹ = ShatOpt.C := by
        rw [hsim, BqoRealization.similarityTransform_C, Matrix.mul_assoc,
          matrix_mul_inv_of_isUnit huT, Matrix.mul_one]
      rw [hproj, BqoRealization.petrovGalerkin_C, Matrix.transpose_mul]
      calc Voptᵀ * (S.Cᵀ * Sbar.C) * T⁻¹
          = (Voptᵀ * S.Cᵀ) * (Sbar.C * T⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (Voptᵀ * S.Cᵀ) * ShatOpt.C := by rw [hCbar]
        _ = (Voptᵀ * S.Cᵀ) * (S.C * Vopt) := by rw [hproj, BqoRealization.petrovGalerkin_C]
    rw [hs1, hs2, hs3, hs4, hs5] at hmul
    have hΨ_raw : optAdjLyapSol ShatOpt = Fᵀ * Xoptᵀ * PiOpt * T⁻¹ := by
      exact biquadSylvSolve_eq_of_eq_of_isUnit huΨ
        (by simpa [biquadSylvOp_apply, Matrix.transpose_transpose, add_assoc] using hmul)
    calc optAdjLyapSol ShatOpt
        = (optAdjLyapSol ShatOpt)ᵀ := hΨsymm.eq.symm
      _ = (Fᵀ * Xoptᵀ * PiOpt * T⁻¹)ᵀ := by rw [hΨ_raw]
      _ = (T⁻¹)ᵀ * PiOptᵀ * Xopt * F := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
  -- Step C: `crossReachGramian S ShatOpt = Xopt * Tᵀ` (lines 944–949)
  have hX_eq : crossReachGramian S ShatOpt = Xopt * Tᵀ := by
    have hmul := congrArg (fun M ↦ M * Tᵀ) hSylv1
    rw [Matrix.zero_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.sum_mul] at hmul
    have ha : Xopt * Sbar.Aᵀ * Tᵀ = (Xopt * Tᵀ) * ShatOpt.Aᵀ := by
      have hAbarT : Sbar.Aᵀ * Tᵀ = Tᵀ * ShatOpt.Aᵀ := by
        rw [hsim, BqoRealization.similarityTransform_A, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc,
          matrix_inv_mul_of_isUnit huTT, Matrix.mul_one]
      rw [Matrix.mul_assoc, hAbarT, ← Matrix.mul_assoc]
    have hn : (∑ k : m, S.N k * Xopt * (Sbar.N k)ᵀ * Tᵀ) =
        ∑ k : m, S.N k * (Xopt * Tᵀ) * (ShatOpt.N k)ᵀ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hNbarT : (Sbar.N k)ᵀ * Tᵀ = Tᵀ * (ShatOpt.N k)ᵀ := by
        rw [hsim, BqoRealization.similarityTransform_N, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc,
          matrix_inv_mul_of_isUnit huTT, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      rw [hNbarT]
    have hb : S.B * Sbar.Bᵀ * Tᵀ = S.B * ShatOpt.Bᵀ := by
      have hBbarT : Sbar.Bᵀ * Tᵀ = ShatOpt.Bᵀ := by
        rw [hsim, BqoRealization.similarityTransform_B, Matrix.transpose_mul,
          Matrix.transpose_nonsing_inv, Matrix.mul_assoc,
          matrix_inv_mul_of_isUnit huTT, Matrix.mul_one]
      rw [Matrix.mul_assoc, hBbarT]
    rw [ha, hn, hb, Matrix.mul_assoc S.A Xopt Tᵀ] at hmul
    exact biquadSylvSolve_eq_of_eq_of_isUnit huX (by simpa [biquadSylvOp_apply] using hmul)
  -- Step D: `optAdjSylvSol S ShatOpt = \Pi^{opt} * T⁻¹` (line 949)
  have hPi_eq : optAdjSylvSol S ShatOpt = PiOpt * T⁻¹ := by
    have hmul := congrArg (fun M ↦ M * T⁻¹) hSylv2
    rw [Matrix.zero_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_mul] at hmul
    have ha : PiOpt * Sbar.A * T⁻¹ = (PiOpt * T⁻¹) * ShatOpt.A := by
      have hAbar : Sbar.A * T⁻¹ = T⁻¹ * ShatOpt.A := by
        rw [hsim, BqoRealization.similarityTransform_A, Matrix.mul_assoc,
          matrix_mul_inv_of_isUnit huT, Matrix.mul_one]
      rw [Matrix.mul_assoc, hAbar, ← Matrix.mul_assoc]
    have hn : (∑ k : m, (S.N k)ᵀ * PiOpt * Sbar.N k * T⁻¹) =
        ∑ k : m, (S.N k)ᵀ * (PiOpt * T⁻¹) * ShatOpt.N k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hNbar : Sbar.N k * T⁻¹ = T⁻¹ * ShatOpt.N k := by
        rw [hsim, BqoRealization.similarityTransform_N, Matrix.mul_assoc,
          matrix_mul_inv_of_isUnit huT, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      rw [hNbar]
    have hm : (2 : ℝ) • ∑ j : p, S.M j * Xopt * Sbar.M j * T⁻¹ =
        (2 : ℝ) • ∑ j : p, S.M j * crossReachGramian S ShatOpt * ShatOpt.M j := by
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hMbar : Sbar.M j * T⁻¹ = Tᵀ * ShatOpt.M j := by
        rw [hsim, BqoRealization.similarityTransform_M, Matrix.mul_assoc,
          matrix_mul_inv_of_isUnit huT, Matrix.mul_one]
      rw [hX_eq]
      simp only [Matrix.mul_assoc]
      rw [hMbar]
    have hc : S.Cᵀ * Sbar.C * T⁻¹ = S.Cᵀ * ShatOpt.C := by
      have hCbar : Sbar.C * T⁻¹ = ShatOpt.C := by
        rw [hsim, BqoRealization.similarityTransform_C, Matrix.mul_assoc,
          matrix_mul_inv_of_isUnit huT, Matrix.mul_one]
      rw [Matrix.mul_assoc, hCbar]
    rw [ha, hn, hm, hc, Matrix.mul_assoc S.Aᵀ PiOpt T⁻¹] at hmul
    exact biquadSylvSolve_eq_of_eq_of_isUnit huPi
      (by simpa [biquadSylvOp_apply, Matrix.transpose_transpose, add_assoc] using hmul)
  -- Step E: Verify all five optimality conditions `\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`
  -- (lines 951–966)
  have hPiT_eq : (optAdjSylvSol S ShatOpt)ᵀ = (T⁻¹)ᵀ * PiOptᵀ := by
    rw [hPi_eq, Matrix.transpose_mul]
  have hBhat_eq : ShatOpt.B = F⁻¹ * (PiOptᵀ * Xopt)⁻¹ * PiOptᵀ * S.B := by
    rw [hproj, BqoRealization.petrovGalerkin_B, hWVW']
  have hNhat_eq : ∀ k : m, ShatOpt.N k = F⁻¹ * (PiOptᵀ * Xopt)⁻¹ * PiOptᵀ * S.N k * Xopt * F :=
    fun k ↦ by
      rw [hproj, BqoRealization.petrovGalerkin_N, hWVW', hV]
      simp only [Matrix.mul_assoc]
  have hChat_eq : ShatOpt.C = S.C * Xopt * F := by
    rw [hproj, BqoRealization.petrovGalerkin_C, hV, Matrix.mul_assoc]
  have hMhat_eq : ∀ j : p, ShatOpt.M j = Fᵀ * Xoptᵀ * S.M j * Xopt * F := fun j ↦ by
    rw [hproj, BqoRealization.petrovGalerkin_M, hV, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `\eqref{eq:optcond1}`
    rw [hΨ_eq, hPhat_eq, hPiT_eq, hX_eq]
    have h1 : (T⁻¹)ᵀ * PiOptᵀ * Xopt * F * (F⁻¹ * Tᵀ) = (T⁻¹)ᵀ * PiOptᵀ * (Xopt * Tᵀ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F F⁻¹, matrix_mul_inv_of_isUnit huF, Matrix.one_mul]
    rw [h1, sub_self]
  · -- `\eqref{eq:optcond2}`
    rw [hΨ_eq, hBhat_eq, hPiT_eq]
    have h2 : (T⁻¹)ᵀ * PiOptᵀ * Xopt * F * (F⁻¹ * (PiOptᵀ * Xopt)⁻¹ * PiOptᵀ * S.B) =
        (T⁻¹)ᵀ * PiOptᵀ * S.B := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F F⁻¹, matrix_mul_inv_of_isUnit huF, Matrix.one_mul,
        ← Matrix.mul_assoc PiOptᵀ Xopt, ← Matrix.mul_assoc (PiOptᵀ * Xopt) (PiOptᵀ * Xopt)⁻¹,
        matrix_mul_inv_of_isUnit huPiX, Matrix.one_mul]
    rw [h2, sub_self]
  · -- `\eqref{eq:optcond3}`
    intro k
    rw [hΨ_eq, hNhat_eq k, hPhat_eq, hPiT_eq, hX_eq]
    have h3 : (T⁻¹)ᵀ * PiOptᵀ * Xopt * F *
        (F⁻¹ * (PiOptᵀ * Xopt)⁻¹ * PiOptᵀ * S.N k * Xopt * F) * (F⁻¹ * Tᵀ) =
        (T⁻¹)ᵀ * PiOptᵀ * S.N k * (Xopt * Tᵀ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F F⁻¹, matrix_mul_inv_of_isUnit huF, Matrix.one_mul,
        ← Matrix.mul_assoc PiOptᵀ Xopt, ← Matrix.mul_assoc (PiOptᵀ * Xopt) (PiOptᵀ * Xopt)⁻¹,
        matrix_mul_inv_of_isUnit huPiX, Matrix.one_mul,
        ← Matrix.mul_assoc F F⁻¹, matrix_mul_inv_of_isUnit huF, Matrix.one_mul]
    rw [h3, sub_self]
  · -- `\eqref{eq:optcond4}`
    rw [hChat_eq, hPhat_eq, hX_eq]
    have h4 : S.C * Xopt * F * (F⁻¹ * Tᵀ) = S.C * (Xopt * Tᵀ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F F⁻¹, matrix_mul_inv_of_isUnit huF, Matrix.one_mul]
    rw [h4, sub_self]
  · -- `\eqref{eq:optcond5}`
    intro j
    nth_rw 1 [hPhat_eq_T]
    rw [hMhat_eq j, hPhat_eq, hX_eq]
    have h5 : T * (F⁻¹)ᵀ * (Fᵀ * Xoptᵀ * S.M j * Xopt * F) * (F⁻¹ * Tᵀ) =
        (Xopt * Tᵀ)ᵀ * S.M j * (Xopt * Tᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F F⁻¹, matrix_mul_inv_of_isUnit huF, Matrix.one_mul,
        ← Matrix.mul_assoc (F⁻¹)ᵀ Fᵀ, ← Matrix.transpose_mul,
        matrix_mul_inv_of_isUnit huF, Matrix.transpose_one, Matrix.one_mul]
    rw [h5, sub_self]

/-- Exact fixed-point specialization (`T = 1`) of the BQO-TSIA convergence optimality theorem:
any stationary iterate `ShatOpt` satisfying `IsBqoTsiaStep S ShatOpt ShatOpt` satisfies the
first-order necessary $\mathcal{H}_2$ optimality conditions
`\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`. -/
theorem h2OptimalityConditions_of_bqoTsia_fixedPoint
    {S : BqoRealization n m p} {ShatOpt : BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm)
    (huP : IsUnit (biquadSylvOp ShatOpt.A ShatOpt.A ShatOpt.N ShatOpt.N))
    (huX : IsUnit (biquadSylvOp S.A ShatOpt.A S.N ShatOpt.N))
    (huΨ : IsUnit (biquadSylvOp ShatOpt.Aᵀ ShatOpt.Aᵀ
      (fun k ↦ (ShatOpt.N k)ᵀ) (fun k ↦ (ShatOpt.N k)ᵀ)))
    (huPi : IsUnit (biquadSylvOp S.Aᵀ ShatOpt.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (ShatOpt.N k)ᵀ)))
    (hstep : IsBqoTsiaStep S ShatOpt ShatOpt) :
    H2OptimalityConditions S ShatOpt (reachGramian ShatOpt) (crossReachGramian S ShatOpt)
      (optAdjLyapSol ShatOpt) (optAdjSylvSol S ShatOpt) := by
  refine h2OptimalityConditions_of_bqoTsia_converged hM huP huX huΨ huPi hstep isUnit_one ?_
  ext <;> simp

/-- Trajectory formulation of the BQO-TSIA convergence optimality theorem: if `Sseq` is a
BQO-TSIA trajectory (`IsBqoTsiaTrajectory S Sseq`) and at iteration `k` consecutive iterates
agree up to a nonsingular state-space similarity transformation `T`
(`Sseq k = (Sseq (k + 1)).similarityTransform T`), then `Sseq (k + 1)` satisfies
`\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`. -/
theorem h2OptimalityConditions_of_bqoTsia_trajectory_converged
    {S : BqoRealization n m p} {Sseq : ℕ → BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm)
    (htraj : IsBqoTsiaTrajectory S Sseq) (k : ℕ)
    (huP : IsUnit (biquadSylvOp (Sseq (k + 1)).A (Sseq (k + 1)).A
      (Sseq (k + 1)).N (Sseq (k + 1)).N))
    (huX : IsUnit (biquadSylvOp S.A (Sseq (k + 1)).A S.N (Sseq (k + 1)).N))
    (huΨ : IsUnit (biquadSylvOp (Sseq (k + 1)).Aᵀ (Sseq (k + 1)).Aᵀ
      (fun i ↦ ((Sseq (k + 1)).N i)ᵀ) (fun i ↦ ((Sseq (k + 1)).N i)ᵀ)))
    (huPi : IsUnit (biquadSylvOp S.Aᵀ (Sseq (k + 1)).Aᵀ
      (fun i ↦ (S.N i)ᵀ) (fun i ↦ ((Sseq (k + 1)).N i)ᵀ)))
    {T : Matrix r r ℝ} (huT : IsUnit T)
    (hsim : Sseq k = (Sseq (k + 1)).similarityTransform T) :
    H2OptimalityConditions S (Sseq (k + 1)) (reachGramian (Sseq (k + 1)))
      (crossReachGramian S (Sseq (k + 1)))
      (optAdjLyapSol (Sseq (k + 1))) (optAdjSylvSol S (Sseq (k + 1))) :=
  h2OptimalityConditions_of_bqoTsia_converged hM huP huX huΨ huPi (htraj k) huT hsim

end BqoTsia

end Papers.arxiv_2607_19507
