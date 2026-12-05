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

public import Papers.arxiv_2607_19507.Lagrange

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First-Order $\mathcal{H}_2$ Optimality Conditions for BQO Model Reduction

Formalization of Section 6.1 (`\label{sec:6}`, `\label{thm:grad}`) of `arXiv:2607.19507`
(*Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality Conditions for
Model Reduction, and Algorithmic Solutions* by Heike Faßbender, Serkan Gugercin, and Till Peters).

## Main declarations

* `optAdjLyapSol`, `optAdjSylvSol`: adjoint generalized Lyapunov and Sylvester solutions `\Psi`
  and `\Pi` solving `\eqref{eq:lyap_pi1}` and `\eqref{eq:lyap_pi2}`.
* `H2OptimalityConditions`: the five first-order necessary $\mathcal{H}_2$ optimality conditions
  `\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`.
* `h2Lagrange`: the constrained optimization Lagrangian `\mathfrak{L}` and its exact Frobenius
  gradients with respect to `\widehat{C}`, `\widehat{M}_j`, `\widehat{P}`, `X`, `\widehat{A}`,
  `\widehat{B}`, and `\widehat{N}_k` (`\eqref{eq:gradC}`–`\eqref{eq:gradM}`).
* `h2OptimalityConditions_of_lagrange_stationary`: KKT stationarity derivation of
  `\eqref{eq:optcond1}`–`\eqref{eq:optcond5}` from vanishing Lagrangian gradients.
* `h2OptimalityConditions_of_isLocalMin_traceObj`, `h2OptimalityConditions_of_isLocalMin`:
  unconstrained local-minimizer optimality theorem (`\label{thm:grad}`) proved via `IsUnit` of
  `biquadSylvOp`, `hasFDerivAt_ringInverse`, and `trace_transpose_mul_eq_of_biquadSylv`.

## Source correspondence

* Section 6.1 (`\label{sec:6}`):
  - `\eqref{eq:lyap_pi1}`–`\eqref{eq:lyap_pi2}`: `optAdjLyapSol`, `optAdjSylvSol`,
    `optAdjLyapSol_eq_of_isUnit`, `optAdjSylvSol_eq_of_isUnit`.
  - `\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`: `H2OptimalityConditions`.
  - Lagrangian `\mathfrak{L}` and gradients `\eqref{eq:gradC}`–`\eqref{eq:gradM}`: `h2Lagrange`,
    `gradient_h2Lagrange_C`, `gradient_h2Lagrange_M`, `gradient_h2Lagrange_Phat`,
    `gradient_h2Lagrange_X`, `gradient_h2Lagrange_A`, `gradient_h2Lagrange_B`,
    `gradient_h2Lagrange_N`.
  - `\label{thm:grad}`: `h2OptimalityConditions_of_lagrange_stationary`,
    `h2OptimalityConditions_of_isLocalMin_traceObj`, `h2OptimalityConditions_of_isLocalMin`.

## Formalization notes

In the printed formula for `\nabla_{\widehat{P}}\mathfrak{L}` in Section 6.1 of
`arXiv:2607.19507`, the transpose was written on `\Lambda_1` in all three linear terms
(`\Lambda_1^T \widehat{A} + \widehat{A}^T \Lambda_1^T +
\sum_{k=1}^m \widehat{N}_k^T \Lambda_1^T \widehat{N}_k`);
the exact Frobenius gradient of
`\mathrm{tr}(\Lambda_1^T (\widehat{A}\widehat{P} + \widehat{P}\widehat{A}^T +
\sum_k \widehat{N}_k \widehat{P} \widehat{N}_k^T))`
is `\widehat{A}^T \Lambda_1 + \Lambda_1 \widehat{A} +
\sum_{k=1}^m \widehat{N}_k^T \Lambda_1 \widehat{N}_k`.
Both expressions coincide once `\Lambda_1 = \Lambda_1^T = \Psi` is substituted.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_19507

open Filter MeasureTheory Topology
open scoped Kronecker Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Topology on `BqoRealization` and Adjoint Optimality Equations -/

instance instTopologicalSpaceBqoRealization {n m p : Type*} :
    TopologicalSpace (BqoRealization n m p) :=
  TopologicalSpace.induced (fun S ↦ (S.A, S.B, S.C, S.N, S.M)) inferInstance

private lemma continuous_bqo_A {n m p : Type*} :
    Continuous fun S : BqoRealization n m p ↦ S.A :=
  continuous_fst.comp (continuous_induced_dom (f := fun S : BqoRealization n m p ↦
    (S.A, S.B, S.C, S.N, S.M)))

private lemma continuous_bqo_N {n m p : Type*} :
    Continuous fun S : BqoRealization n m p ↦ S.N :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_induced_dom (f := fun S : BqoRealization n m p ↦ (S.A, S.B, S.C, S.N, S.M))))))

private lemma continuous_with_A {r m p : Type*} (Shat : BqoRealization r m p) :
    Continuous fun δA : Matrix r r ℝ ↦ ({ Shat with A := Shat.A + δA } : BqoRealization r m p) :=
  continuous_induced_rng.mpr ((continuous_const.add continuous_id).prodMk
    (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_const))))

private lemma continuous_with_B {r m p : Type*} (Shat : BqoRealization r m p) :
    Continuous fun δB : Matrix r m ℝ ↦ ({ Shat with B := Shat.B + δB } : BqoRealization r m p) :=
  continuous_induced_rng.mpr (continuous_const.prodMk ((continuous_const.add continuous_id).prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_const))))

private lemma continuous_with_C {r m p : Type*} (Shat : BqoRealization r m p) :
    Continuous fun δC : Matrix p r ℝ ↦ ({ Shat with C := Shat.C + δC } : BqoRealization r m p) :=
  continuous_induced_rng.mpr (continuous_const.prodMk (continuous_const.prodMk
    ((continuous_const.add continuous_id).prodMk (continuous_const.prodMk continuous_const))))

private lemma continuous_with_N {r m p : Type*} [DecidableEq m]
    (Shat : BqoRealization r m p) (k : m) :
    Continuous fun δN : Matrix r r ℝ ↦
      ({ Shat with N := Function.update Shat.N k (Shat.N k + δN) } : BqoRealization r m p) := by
  refine continuous_induced_rng.mpr (continuous_const.prodMk (continuous_const.prodMk
    (continuous_const.prodMk ((continuous_pi fun k' ↦ ?_).prodMk continuous_const))))
  by_cases hk : k' = k
  · subst hk; simp only [Function.update_self]; exact continuous_const.add continuous_id
  · simp only [hk, ne_eq, not_false_eq_true, Function.update_of_ne]
    exact continuous_const

private lemma continuous_with_M {r m p : Type*} [DecidableEq p]
    (Shat : BqoRealization r m p) (j : p) :
    Continuous fun δM : Matrix r r ℝ ↦
      ({ Shat with M := Function.update Shat.M j (Shat.M j + δM) } : BqoRealization r m p) := by
  refine continuous_induced_rng.mpr (continuous_const.prodMk (continuous_const.prodMk
    (continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun j' ↦ ?_)))))
  by_cases hj : j' = j
  · subst hj; simp only [Function.update_self]; exact continuous_const.add continuous_id
  · simp only [hj, ne_eq, not_false_eq_true, Function.update_of_ne]
    exact continuous_const


section OptimalityTheorems

variable {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r]

private lemma isSymm_reachGramian_and_optAdjLyapSol {Shat : BqoRealization r m p}
    (huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N))
    (huΨ : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    (hMhat : ∀ j, (Shat.M j).IsSymm) :
    (reachGramian Shat).IsSymm ∧ (optAdjLyapSol Shat).IsSymm := by
  refine ⟨?_, isSymm_optAdjLyapSol_of_isUnit huP huΨ hMhat⟩
  refine isSymm_biquadSylvSolve_of_isUnit huP ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- KKT stationarity theorem: if the Lagrangian gradients vanish at `(Shat, Phat, X, Λ₁, Λ₂)`
with `Phat = reachGramian Shat` and `X = crossReachGramian S Shat`, and the associated Sylvester
operators are invertible (`IsUnit`), then `Λ₁ = optAdjLyapSol Shat`,
`Λ₂ = -2 • optAdjSylvSol S Shat`,
and `H2OptimalityConditions` holds. -/
theorem h2OptimalityConditions_of_lagrange_stationary
    [DecidableEq m] [DecidableEq p]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N))
    (huΨ : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    (huPi : IsUnit (biquadSylvOp S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    {Λ₁ : Matrix r r ℝ} {Λ₂ : Matrix n r ℝ}
    (hgradA : gradient (fun Ahat' ↦
      h2Lagrange S { Shat with A := Ahat' } (reachGramian Shat) (crossReachGramian S Shat) Λ₁ Λ₂)
      Shat.A = 0)
    (hgradB : gradient (fun Bhat' ↦
      h2Lagrange S { Shat with B := Bhat' } (reachGramian Shat) (crossReachGramian S Shat) Λ₁ Λ₂)
      Shat.B = 0)
    (hgradC : gradient (fun Chat' ↦
      h2Lagrange S { Shat with C := Chat' } (reachGramian Shat) (crossReachGramian S Shat) Λ₁ Λ₂)
      Shat.C = 0)
    (hgradN : ∀ k : m, gradient (fun Nk' ↦
      h2Lagrange S { Shat with N := Function.update Shat.N k Nk' }
        (reachGramian Shat) (crossReachGramian S Shat) Λ₁ Λ₂) (Shat.N k) = 0)
    (hgradM : ∀ j : p, gradient (fun Mj' ↦
      h2Lagrange S { Shat with M := Function.update Shat.M j Mj' }
        (reachGramian Shat) (crossReachGramian S Shat) Λ₁ Λ₂) (Shat.M j) = 0)
    (hgradP : gradient (fun P' ↦
      h2Lagrange S Shat P' (crossReachGramian S Shat) Λ₁ Λ₂) (reachGramian Shat) = 0)
    (hgradX : gradient (fun X' ↦
      h2Lagrange S Shat (reachGramian Shat) X' Λ₁ Λ₂) (crossReachGramian S Shat) = 0) :
    Λ₁ = optAdjLyapSol Shat ∧
    Λ₂ = -(2 : ℝ) • optAdjSylvSol S Shat ∧
    (optAdjLyapSol Shat).IsSymm ∧
    H2OptimalityConditions S Shat (reachGramian Shat) (crossReachGramian S Shat)
      (optAdjLyapSol Shat) (optAdjSylvSol S Shat) := by
  classical
  obtain ⟨hPsymm, hΨsymm⟩ := isSymm_reachGramian_and_optAdjLyapSol huP huΨ hMhat
  set Phat := reachGramian Shat; set X := crossReachGramian S Shat
  set Ψ := optAdjLyapSol Shat; set PiMat := optAdjSylvSol S Shat
  rw [gradient_h2Lagrange_Phat S Shat hPsymm hMhat X Λ₁ Λ₂] at hgradP
  have hΛ₁ : Λ₁ = Ψ := by
    have h1 : Shat.Aᵀ * Λ₁ + Λ₁ * Shat.A + ∑ k : m, (Shat.N k)ᵀ * Λ₁ * Shat.N k +
        (2 : ℝ) • ∑ j : p, Shat.M j * Phat * Shat.M j + Shat.Cᵀ * Shat.C = 0 := by
      convert hgradP using 1; abel
    exact (existsUnique_optAdjLyapSol_of_isUnit huΨ).unique h1 (optAdjLyapSol_eq_of_isUnit huΨ)
  rw [gradient_h2Lagrange_X S Shat hM hMhat Phat X Λ₁ Λ₂] at hgradX
  have hΛ₂ : Λ₂ = -(2 : ℝ) • PiMat := by
    have hneg : -(2 : ℝ) • (S.Aᵀ * PiMat + PiMat * Shat.A +
        ∑ k : m, (S.N k)ᵀ * PiMat * Shat.N k +
        (2 : ℝ) • ∑ j : p, S.M j * X * Shat.M j + S.Cᵀ * Shat.C) = 0 := by
      rw [optAdjSylvSol_eq_of_isUnit huPi, smul_zero]
    have hdiff : S.Aᵀ * (Λ₂ + (2 : ℝ) • PiMat) + (Λ₂ + (2 : ℝ) • PiMat) * Shat.A +
        ∑ k : m, (S.N k)ᵀ * (Λ₂ + (2 : ℝ) • PiMat) * Shat.N k = 0 := by
      have hsub0 : (-(2 : ℝ) • (S.Cᵀ * Shat.C) - (4 : ℝ) • ∑ j : p, S.M j * X * Shat.M j +
            S.Aᵀ * Λ₂ + Λ₂ * Shat.A + ∑ k : m, (S.N k)ᵀ * Λ₂ * Shat.N k) -
          (-(2 : ℝ) • (S.Aᵀ * PiMat + PiMat * Shat.A +
            ∑ k : m, (S.N k)ᵀ * PiMat * Shat.N k +
            (2 : ℝ) • ∑ j : p, S.M j * X * Shat.M j + S.Cᵀ * Shat.C)) = 0 := by
        rw [hgradX, hneg, sub_zero]
      have h4 : (4 : ℝ) • ∑ j : p, S.M j * X * Shat.M j =
          (2 : ℝ) • ((2 : ℝ) • ∑ j : p, S.M j * X * Shat.M j) := by
        rw [← mul_smul]; norm_num
      rw [h4] at hsub0
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_add, neg_smul] at hsub0 ⊢
      rw [← hsub0]
      simp only [Finset.sum_add_distrib, Finset.smul_sum]
      abel_nf
    have hsum0 := (existsUnique_biquadSylv_of_isUnit huPi (0 : Matrix n r ℝ)).unique
      (y₁ := Λ₂ + (2 : ℝ) • PiMat) (y₂ := 0)
      (by simpa [Matrix.transpose_transpose] using hdiff)
      (by simp [Matrix.transpose_transpose])
    calc Λ₂ = Λ₂ + (2 : ℝ) • PiMat - (2 : ℝ) • PiMat := (add_sub_cancel_right Λ₂ _).symm
      _ = -(2 : ℝ) • PiMat := by rw [hsum0, zero_sub, neg_smul]
  refine ⟨hΛ₁, hΛ₂, hΨsymm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gradient_h2Lagrange_A S Shat Phat X Λ₁ Λ₂, hΛ₁, hΛ₂, hΨsymm.eq, hPsymm.eq,
      Matrix.transpose_smul, Matrix.smul_mul, neg_smul, ← two_smul ℝ,
      ← sub_eq_add_neg, ← smul_sub] at hgradA
    exact smul_eq_zero_iff_right (by norm_num) |>.mp hgradA
  · rw [gradient_h2Lagrange_B S Shat Phat X Λ₁ Λ₂, hΛ₁, hΛ₂, hΨsymm.eq,
      Matrix.transpose_smul, Matrix.smul_mul, neg_smul, ← two_smul ℝ Ψ,
      Matrix.smul_mul, ← sub_eq_add_neg, ← smul_sub] at hgradB
    exact smul_eq_zero_iff_right (by norm_num) |>.mp hgradB
  · intro k
    have hk := hgradN k
    rw [gradient_h2Lagrange_N S Shat Phat X Λ₁ Λ₂ k, hΛ₁, hΛ₂, hΨsymm.eq, hPsymm.eq,
      Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.smul_mul, neg_smul, ← two_smul ℝ, ← sub_eq_add_neg, ← smul_sub] at hk
    exact smul_eq_zero_iff_right (by norm_num) |>.mp hk
  · rw [gradient_h2Lagrange_C S Shat hPsymm X Λ₁ Λ₂] at hgradC
    exact smul_eq_zero_iff_right (by norm_num) |>.mp hgradC
  · intro j
    have hj := hgradM j
    rw [gradient_h2Lagrange_M S Shat hPsymm hM hMhat X Λ₁ Λ₂ j] at hj
    exact smul_eq_zero_iff_right (by norm_num) |>.mp hj

/-! ### 2. Frobenius `EuclideanSpace` Bridge for Fréchet Derivatives and `Ring.inverse` -/

private def matToEuc {a c : Type*} (M : Matrix a c ℝ) : EuclideanSpace ℝ (a × c) :=
  WithLp.toLp 2 fun ij ↦ M ij.1 ij.2

private def eucToMat {a c : Type*} (v : EuclideanSpace ℝ (a × c)) : Matrix a c ℝ :=
  Matrix.of fun i j ↦ v.ofLp (i, j)

private lemma eucToMat_matToEuc {a c : Type*} (M : Matrix a c ℝ) : eucToMat (matToEuc M) = M := by
  ext i j; rfl
private lemma matToEuc_eucToMat {a c : Type*} (v : EuclideanSpace ℝ (a × c)) :
    matToEuc (eucToMat v) = v := by ext ⟨i, j⟩; rfl
private lemma matToEuc_zero {a c : Type*} : matToEuc (0 : Matrix a c ℝ) = 0 := by ext ⟨i, j⟩; rfl
private lemma matToEuc_add {a c : Type*} (M₁ M₂ : Matrix a c ℝ) :
    matToEuc (M₁ + M₂) = matToEuc M₁ + matToEuc M₂ := by ext ⟨i, j⟩; rfl
private lemma matToEuc_sub {a c : Type*} (M₁ M₂ : Matrix a c ℝ) :
    matToEuc (M₁ - M₂) = matToEuc M₁ - matToEuc M₂ := by ext ⟨i, j⟩; rfl
private lemma matToEuc_smul {a c : Type*} (s : ℝ) (M : Matrix a c ℝ) :
    matToEuc (s • M) = s • matToEuc M := by ext ⟨i, j⟩; rfl
private lemma eucToMat_zero {a c : Type*} : eucToMat (0 : EuclideanSpace ℝ (a × c)) = 0 := by
  ext i j; rfl
private lemma eucToMat_add {a c : Type*} (v₁ v₂ : EuclideanSpace ℝ (a × c)) :
    eucToMat (v₁ + v₂) = eucToMat v₁ + eucToMat v₂ := by ext i j; rfl
private lemma eucToMat_smul {a c : Type*} (s : ℝ) (v : EuclideanSpace ℝ (a × c)) :
    eucToMat (s • v) = s • eucToMat v := by ext i j; rfl

private lemma norm_matToEuc {a c : Type*} [Fintype a] [Fintype c] (M : Matrix a c ℝ) :
    ‖matToEuc M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ← frobNormSq_eq_frobenius_norm_sq,
    frobNormSq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matToEuc]

private lemma norm_eucToMat {a c : Type*} [Fintype a] [Fintype c]
    (v : EuclideanSpace ℝ (a × c)) :
    ‖eucToMat v‖ = ‖v‖ := by
  rw [← norm_matToEuc, matToEuc_eucToMat]

private lemma frobenius_inner_eq_trace_transpose_mul {a b : Type*} [Fintype a] [Fintype b]
    (U V : Matrix a b ℝ) : ⟪U, V⟫_ℝ = (Uᵀ * V).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private def mkEucCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (f : E → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (s : ℝ) x, f (s • x) = s • f x) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    { toFun := f, map_add' := hadd, map_smul' := fun s x ↦ by simpa using hsmul s x }

@[simp]
private lemma mkEucCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (f : E → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (s : ℝ) x, f (s • x) = s • f x) (x : E) :
    mkEucCLM f hadd hsmul x = f x := rfl

private lemma hasFDerivAt_euc_of_hasGradientAt_mat {a c : Type*} [Fintype a] [Fintype c]
    {g : Matrix a c ℝ → ℝ} {G X : Matrix a c ℝ}
    (hg : HasGradientAt g G X) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (a × c) ↦ g (eucToMat x))
      (mkEucCLM (fun h : EuclideanSpace ℝ (a × c) ↦ (Gᵀ * eucToMat h).trace)
        (fun h₁ h₂ ↦ by rw [eucToMat_add, Matrix.mul_add, Matrix.trace_add])
        (fun s h ↦ by rw [eucToMat_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]))
      (matToEuc X) := by
  have hg_lo := hasGradientAt_iff_isLittleO.mp hg
  rw [hasFDerivAt_iff_isLittleO]
  have heq : (fun x : EuclideanSpace ℝ (a × c) ↦
      g (eucToMat x) - g (eucToMat (matToEuc X)) -
        (Gᵀ * eucToMat (x - matToEuc X)).trace) =
      fun x ↦ g (eucToMat x) - g X - ⟪G, eucToMat x - X⟫_ℝ := by
    ext x
    have hsub : eucToMat (x - matToEuc X) = eucToMat x - X := by ext i j; rfl
    rw [eucToMat_matToEuc, hsub, frobenius_inner_eq_trace_transpose_mul]
  simp only [mkEucCLM_apply]
  rw [heq]
  refine Asymptotics.IsLittleO.of_bound fun c' hc' ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hg_lo.def hc')
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hx' : dist (eucToMat x) X < δ := by
    rw [dist_eq_norm] at hx ⊢
    have hdiff : eucToMat x - X = eucToMat (x - matToEuc X) := by
      ext i j; rfl
    rwa [hdiff, norm_eucToMat]
  have hbd := hδ hx'
  have hdiff : eucToMat x - X = eucToMat (x - matToEuc X) := by
    ext i j; rfl
  rwa [hdiff, norm_eucToMat] at hbd

private lemma hasGradientAt_mat_of_hasFDerivAt_euc {u v : Type*} [Fintype u] [Fintype v]
    {f : Matrix u v ℝ → ℝ} {G : Matrix u v ℝ}
    (hf : HasFDerivAt (fun x : EuclideanSpace ℝ (u × v) ↦ f (eucToMat x))
      (mkEucCLM (fun h : EuclideanSpace ℝ (u × v) ↦ (Gᵀ * eucToMat h).trace)
        (fun h₁ h₂ ↦ by rw [eucToMat_add, Matrix.mul_add, Matrix.trace_add])
        (fun s h ↦ by rw [eucToMat_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]))
      0) :
    HasGradientAt f G 0 := by
  have hf_lo := hasFDerivAt_iff_isLittleO.mp hf
  simp only [mkEucCLM_apply, sub_zero, eucToMat_zero] at hf_lo
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c' hc' ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hf_lo.def hc')
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, ?_⟩
  intro δM hδM
  have hx : dist (matToEuc δM) 0 < δ := by
    simpa [dist_eq_norm, norm_matToEuc] using hδM
  have hbd := hδ hx
  rw [sub_zero, frobenius_inner_eq_trace_transpose_mul, ← norm_matToEuc]
  exact hbd

private def biquadSylvEucCLM {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (A : Matrix a a ℝ) (B : Matrix c c ℝ) (G : b → Matrix a a ℝ) (H : b → Matrix c c ℝ) :
    EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c) :=
  mkEucCLM (fun v ↦ matToEuc (biquadSylvOp A B G H (eucToMat v)))
    (fun v₁ v₂ ↦ by rw [eucToMat_add, map_add, matToEuc_add])
    (fun s v ↦ by rw [eucToMat_smul, map_smul, matToEuc_smul])

private lemma biquadSylvEucCLM_apply {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (A : Matrix a a ℝ) (B : Matrix c c ℝ) (G : b → Matrix a a ℝ) (H : b → Matrix c c ℝ)
    (v : EuclideanSpace ℝ (a × c)) :
    biquadSylvEucCLM A B G H v = matToEuc (biquadSylvOp A B G H (eucToMat v)) := rfl

private lemma isUnit_biquadSylvEucCLM {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    {A : Matrix a a ℝ} {B : Matrix c c ℝ} {G : b → Matrix a a ℝ} {H : b → Matrix c c ℝ}
    (hu : IsUnit (biquadSylvOp A B G H)) : IsUnit (biquadSylvEucCLM A B G H) := by
  obtain ⟨u, hux⟩ := hu
  let uE : EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c) :=
    mkEucCLM (fun v ↦ matToEuc ((u : Matrix a c ℝ →ₗ[ℝ] Matrix a c ℝ) (eucToMat v)))
      (fun v₁ v₂ ↦ by rw [eucToMat_add, map_add, matToEuc_add])
      (fun s v ↦ by rw [eucToMat_smul, map_smul, matToEuc_smul])
  let uInvE : EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c) :=
    mkEucCLM (fun v ↦ matToEuc ((↑u⁻¹ : Matrix a c ℝ →ₗ[ℝ] Matrix a c ℝ) (eucToMat v)))
      (fun v₁ v₂ ↦ by rw [eucToMat_add, map_add, matToEuc_add])
      (fun s v ↦ by rw [eucToMat_smul, map_smul, matToEuc_smul])
  refine ⟨⟨uE, uInvE, ?_, ?_⟩, ?_⟩
  · ext v
    have h := LinearMap.congr_fun u.mul_inv (eucToMat v)
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, one_apply_eq_self] at h
    simp [mul_apply_eq_comp, uE, uInvE, eucToMat_matToEuc, h, matToEuc_eucToMat]
  · ext v
    have h := LinearMap.congr_fun u.inv_mul (eucToMat v)
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, one_apply_eq_self] at h
    simp [mul_apply_eq_comp, uE, uInvE, eucToMat_matToEuc, h, matToEuc_eucToMat]
  · ext v
    have h := congrArg (fun f ↦ f (eucToMat v)) hux
    simp [uE, biquadSylvEucCLM, h]

private lemma matToEuc_biquadSylvSolve_eq_neg_ringInverse {a b c : Type*}
    [Fintype a] [Fintype b] [Fintype c]
    (A : Matrix a a ℝ) (B : Matrix c c ℝ) (G : b → Matrix a a ℝ) (H : b → Matrix c c ℝ)
    (E : Matrix a c ℝ) :
    matToEuc (biquadSylvSolve A B G H E) =
      -Ring.inverse (biquadSylvEucCLM A B G H) (matToEuc E) := by
  by_cases hu : IsUnit (biquadSylvOp A B G H)
  · obtain ⟨u, hux⟩ := hu
    obtain ⟨uclm, huclmx⟩ := isUnit_biquadSylvEucCLM ⟨u, hux⟩
    have h1 : Ring.inverse (biquadSylvOp A B G H) = (↑u⁻¹ : Matrix a c ℝ →ₗ[ℝ] Matrix a c ℝ) := by
      rw [← hux, Ring.inverse_unit]
    have h2 : Ring.inverse (biquadSylvEucCLM A B G H) =
        (↑uclm⁻¹ : EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c)) := by
      rw [← huclmx, Ring.inverse_unit]
    rw [biquadSylvSolve_def, h1, h2]
    have hneg : ∀ M : Matrix a c ℝ, matToEuc (-M) = -matToEuc M := fun M ↦ by ext ⟨i, j⟩; rfl
    rw [hneg]; congr 1
    have hleft : (uclm : EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c)) *
        mkEucCLM (fun v ↦ matToEuc ((↑u⁻¹ : Matrix a c ℝ →ₗ[ℝ] Matrix a c ℝ) (eucToMat v)))
          (fun v₁ v₂ ↦ by rw [eucToMat_add, map_add, matToEuc_add])
          (fun s v ↦ by rw [eucToMat_smul, map_smul, matToEuc_smul]) = 1 := by
      ext v
      have hux' : ∀ w, (uclm : EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c)) w =
          matToEuc ((u : Matrix a c ℝ →ₗ[ℝ] Matrix a c ℝ) (eucToMat w)) := fun w ↦ by
        rw [huclmx, biquadSylvEucCLM_apply, ← hux]
      have h := LinearMap.congr_fun u.mul_inv (eucToMat v)
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, one_apply_eq_self] at h
      rw [mul_apply_eq_comp, mkEucCLM_apply, one_apply_eq_self, hux' _,
        eucToMat_matToEuc, h, matToEuc_eucToMat]
    have hmul := congrArg
      (fun z ↦ (↑uclm⁻¹ : EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c)) * z) hleft
    rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at hmul
    have hv := congrArg (fun f ↦ f (matToEuc E)) hmul
    simpa [eucToMat_matToEuc] using hv
  · have huclm : ¬ IsUnit (biquadSylvEucCLM A B G H) := by
      intro ⟨uclm, huclmx⟩; apply hu
      let uM : Matrix a c ℝ →ₗ[ℝ] Matrix a c ℝ :=
        { toFun := fun M ↦
            eucToMat ((↑uclm : EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c))
              (matToEuc M))
          map_add' := fun M₁ M₂ ↦ by rw [matToEuc_add, map_add, eucToMat_add]
          map_smul' := fun s M ↦ by rw [matToEuc_smul, map_smul, eucToMat_smul]; rfl }
      let uMInv : Matrix a c ℝ →ₗ[ℝ] Matrix a c ℝ :=
        { toFun := fun M ↦
            eucToMat ((↑uclm⁻¹ : EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c))
              (matToEuc M))
          map_add' := fun M₁ M₂ ↦ by rw [matToEuc_add, map_add, eucToMat_add]
          map_smul' := fun s M ↦ by rw [matToEuc_smul, map_smul, eucToMat_smul]; rfl }
      refine ⟨⟨uM, uMInv, ?_, ?_⟩, ?_⟩
      · ext M i j
        have h := DFunLike.congr_fun uclm.mul_inv (matToEuc M)
        simp only [mul_apply_eq_comp, one_apply_eq_self] at h
        change uM (uMInv M) i j = M i j
        simp only [uM, uMInv, LinearMap.coe_mk, AddHom.coe_mk, matToEuc_eucToMat, h,
          eucToMat_matToEuc]
      · ext M i j
        have h := DFunLike.congr_fun uclm.inv_mul (matToEuc M)
        simp only [mul_apply_eq_comp, one_apply_eq_self] at h
        change uMInv (uM M) i j = M i j
        simp only [uM, uMInv, LinearMap.coe_mk, AddHom.coe_mk, matToEuc_eucToMat, h,
          eucToMat_matToEuc]
      · ext M i j
        have h := congrArg (fun f ↦ f (matToEuc M)) huclmx
        change uM M i j = biquadSylvOp A B G H M i j
        simp only [uM, LinearMap.coe_mk, AddHom.coe_mk, h, biquadSylvEucCLM_apply,
          eucToMat_matToEuc]
    rw [biquadSylvSolve_def, Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ huclm]
    simp [matToEuc_zero]

private lemma hasFDerivAt_neg_ringInverse_euc
    {a b c E : Type*} [Fintype a] [Fintype b] [Fintype c]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A₀ : Matrix a a ℝ} {B₀ : Matrix c c ℝ}
    {G₀ : b → Matrix a a ℝ} {H₀ : b → Matrix c c ℝ}
    (hu : IsUnit (biquadSylvOp A₀ B₀ G₀ H₀))
    {L : E → (EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c))}
    {L' : E →L[ℝ] (EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c))}
    {R : E → EuclideanSpace ℝ (a × c)} {R' : E →L[ℝ] EuclideanSpace ℝ (a × c)}
    (hL0 : L 0 = biquadSylvEucCLM A₀ B₀ G₀ H₀)
    (hL : HasFDerivAt L L' 0) (hR : HasFDerivAt R R' 0) :
    HasFDerivAt (fun δ : E ↦ -Ring.inverse (L δ) (R δ))
      (-(Ring.inverse (biquadSylvEucCLM A₀ B₀ G₀ H₀)).comp
        (L'.flip (matToEuc (biquadSylvSolve A₀ B₀ G₀ H₀ (eucToMat (R 0)))) + R')) 0 := by
  let u : (EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c))ˣ :=
    (isUnit_biquadSylvEucCLM hu).unit
  have hux : (u : EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c)) =
      biquadSylvEucCLM A₀ B₀ G₀ H₀ := IsUnit.unit_spec _
  have hLu : L 0 = (u : EuclideanSpace ℝ (a × c) →L[ℝ] EuclideanSpace ℝ (a × c)) :=
    hL0.trans hux.symm
  have hinv_raw := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [← hLu] at hinv_raw
  refine ((hinv_raw.comp 0 hL).clm_apply hR).neg.congr_fderiv ?_
  ext h
  rw [matToEuc_biquadSylvSolve_eq_neg_ringInverse, matToEuc_eucToMat]
  simp only [neg_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mulLeftRight_apply, mul_apply_eq_comp,
    hL0, ← hux, Ring.inverse_unit, map_neg, map_add, add_comm]

private lemma trace_eq_of_biquadSylvSolve_dual {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    {A₀ : Matrix a a ℝ} {B₀ : Matrix c c ℝ}
    {G₀ : b → Matrix a a ℝ} {H₀ : b → Matrix c c ℝ}
    (hu : IsUnit (biquadSylvOp A₀ B₀ G₀ H₀)) {E F Y : Matrix a c ℝ}
    (hY : A₀ᵀ * Y + Y * (B₀ᵀ)ᵀ + ∑ k : b, (G₀ k)ᵀ * Y * H₀ k + F = 0) :
    (Fᵀ * biquadSylvSolve A₀ B₀ G₀ H₀ E).trace = (Eᵀ * Y).trace := by
  have hX := biquadSylvOp_biquadSylvSolve_of_isUnit hu E
  rw [biquadSylvOp_apply] at hX
  exact (trace_transpose_mul_eq_of_biquadSylv hX hY).symm

/-- Reduced-system trace objective minimized in Section 6.1 (without needing symmetry of
perturbed `\widehat{M}_j` off the stationary point). -/
def h2RedTraceObj (S : BqoRealization n m p) (Shat : BqoRealization r m p) : ℝ :=
  (Shat.C * reachGramian Shat * Shat.Cᵀ).trace -
    2 * (S.C * crossReachGramian S Shat * Shat.Cᵀ).trace +
    ∑ j : p, ((reachGramian Shat * (Shat.M j)ᵀ * reachGramian Shat * Shat.M j).trace -
      2 * ((crossReachGramian S Shat)ᵀ * S.M j * crossReachGramian S Shat * Shat.M j).trace)

theorem h2RedTraceObj_def (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    h2RedTraceObj S Shat =
      (Shat.C * reachGramian Shat * Shat.Cᵀ).trace -
        2 * (S.C * crossReachGramian S Shat * Shat.Cᵀ).trace +
        ∑ j : p, ((reachGramian Shat * (Shat.M j)ᵀ * reachGramian Shat * Shat.M j).trace -
          2 * ((crossReachGramian S Shat)ᵀ * S.M j * crossReachGramian S Shat * Shat.M j).trace) :=
  rfl

private lemma trace_mul_transpose_mul_symm {a b : Type*} [Fintype a] [Fintype b]
    (S : Matrix a a ℝ) (A : Matrix a b ℝ) (B : Matrix a b ℝ) :
    (A * Bᵀ * S).trace = (S * A * Bᵀ).trace := by
  rw [Matrix.trace_mul_comm (A * Bᵀ) S, Matrix.mul_assoc]

private lemma trace_transpose_mul_mul_transpose_symm {a b : Type*} [Fintype a] [Fintype b]
    {S : Matrix a a ℝ} (hS : S.IsSymm) (A : Matrix a b ℝ) (B : Matrix a b ℝ) :
    (B * Aᵀ * S).trace = (S * A * Bᵀ).trace := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma trace_transpose_mul_mul_nonsymm {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (B : Matrix b c ℝ) (A : Matrix a c ℝ) (PiMat : Matrix a b ℝ) :
    (B * Aᵀ * PiMat).trace = (PiMatᵀ * A * Bᵀ).trace := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma hasGradientAt_h2RedTraceObj_of_sylv_perturbation
    {u v : Type*} [Fintype u] [Fintype v]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N))
    (huX : IsUnit (biquadSylvOp S.A Shat.A S.N Shat.N))
    (huΨ : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    (huPi : IsUnit (biquadSylvOp S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    {γ : Matrix u v ℝ → BqoRealization r m p}
    (hγC : ∀ δ, (γ δ).C = Shat.C) (hγM : ∀ δ, (γ δ).M = Shat.M)
    {LP : EuclideanSpace ℝ (u × v) →
      (EuclideanSpace ℝ (r × r) →L[ℝ] EuclideanSpace ℝ (r × r))}
    {LP' : EuclideanSpace ℝ (u × v) →L[ℝ]
      (EuclideanSpace ℝ (r × r) →L[ℝ] EuclideanSpace ℝ (r × r))}
    {RP : EuclideanSpace ℝ (u × v) → EuclideanSpace ℝ (r × r)}
    {RP' : EuclideanSpace ℝ (u × v) →L[ℝ] EuclideanSpace ℝ (r × r)}
    (hLP0 : LP 0 = biquadSylvEucCLM Shat.A Shat.A Shat.N Shat.N)
    (hRP0 : RP 0 = matToEuc (Shat.B * Shat.Bᵀ))
    (hP_eq : ∀ δ, matToEuc (reachGramian (γ δ)) =
      -Ring.inverse (LP (matToEuc δ)) (RP (matToEuc δ)))
    (hLP : HasFDerivAt LP LP' 0) (hRP : HasFDerivAt RP RP' 0)
    {LX : EuclideanSpace ℝ (u × v) →
      (EuclideanSpace ℝ (n × r) →L[ℝ] EuclideanSpace ℝ (n × r))}
    {LX' : EuclideanSpace ℝ (u × v) →L[ℝ]
      (EuclideanSpace ℝ (n × r) →L[ℝ] EuclideanSpace ℝ (n × r))}
    {RX : EuclideanSpace ℝ (u × v) → EuclideanSpace ℝ (n × r)}
    {RX' : EuclideanSpace ℝ (u × v) →L[ℝ] EuclideanSpace ℝ (n × r)}
    (hLX0 : LX 0 = biquadSylvEucCLM S.A Shat.A S.N Shat.N)
    (hRX0 : RX 0 = matToEuc (S.B * Shat.Bᵀ))
    (hX_eq : ∀ δ, matToEuc (crossReachGramian S (γ δ)) =
      -Ring.inverse (LX (matToEuc δ)) (RX (matToEuc δ)))
    (hLX : HasFDerivAt LX LX' 0) (hRX : HasFDerivAt RX RX' 0)
    {G : Matrix u v ℝ}
    (hG : ∀ H : Matrix u v ℝ, (Gᵀ * H).trace =
      (((eucToMat (LP' (matToEuc H) (matToEuc (reachGramian Shat))) +
          eucToMat (RP' (matToEuc H))))ᵀ * optAdjLyapSol Shat).trace -
        2 * (((eucToMat (LX' (matToEuc H) (matToEuc (crossReachGramian S Shat))) +
          eucToMat (RX' (matToEuc H))))ᵀ * optAdjSylvSol S Shat).trace) :
    HasGradientAt (fun δ : Matrix u v ℝ ↦ h2RedTraceObj S (γ δ)) G 0 := by
  classical
  set Phat := reachGramian Shat
  set X := crossReachGramian S Shat
  set Ψ := optAdjLyapSol Shat
  set PiMat := optAdjSylvSol S Shat
  have hPsymm : Phat.IsSymm := (isSymm_reachGramian_and_optAdjLyapSol huP huΨ hMhat).1
  let gP : Matrix r r ℝ → ℝ := fun P ↦
    (Shat.C * P * Shat.Cᵀ).trace + ∑ j : p, (P * (Shat.M j)ᵀ * P * Shat.M j).trace
  let GP : Matrix r r ℝ :=
    Shat.Cᵀ * Shat.C + (2 : ℝ) • ∑ j : p, Shat.M j * Phat * Shat.M j
  have hgP : HasGradientAt gP GP Phat := by
    have h1 : HasGradientAt (fun P : Matrix r r ℝ ↦ (Shat.C * P * Shat.Cᵀ).trace)
        (Shat.Cᵀ * Shat.C) Phat := by
      convert hasGradientAt_trace_mul (Shat.Cᵀ * Shat.C) Phat using 1
      · ext P; rw [Matrix.trace_mul_comm (Shat.C * P) Shat.Cᵀ, ← Matrix.mul_assoc]
      · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have h2 : HasGradientAt (fun P : Matrix r r ℝ ↦
        ∑ j : p, (P * (Shat.M j)ᵀ * P * Shat.M j).trace)
        ((2 : ℝ) • ∑ j : p, Shat.M j * Phat * Shat.M j) Phat := by
      convert hasGradientAt_sum (Finset.univ : Finset p) fun j _ ↦
        hasGradientAt_trace_mul_mul_no_transpose (Shat.M j) (Shat.M j) Phat using 1
      · ext P; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(hMhat j).eq]
        have htr : (P * Shat.M j * P * Shat.M j).trace =
            ((P * Shat.M j * P) * Shat.M j).trace := by simp only [Matrix.mul_assoc]
        rw [htr, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(hMhat j).eq, hPsymm.eq, two_smul]
    exact hasGradientAt_add h1 h2
  let fX : Matrix n r ℝ → ℝ := fun X' ↦
    -2 * ((S.C * X' * Shat.Cᵀ).trace + ∑ j : p, (X'ᵀ * S.M j * X' * Shat.M j).trace)
  let FX : Matrix n r ℝ :=
    (-2 : ℝ) • (S.Cᵀ * Shat.C + (2 : ℝ) • ∑ j : p, S.M j * X * Shat.M j)
  have hfX : HasGradientAt fX FX X := by
    have h1 : HasGradientAt (fun X' : Matrix n r ℝ ↦ -2 * (S.C * X' * Shat.Cᵀ).trace)
        ((-2 : ℝ) • (S.Cᵀ * Shat.C)) X := by
      convert hasGradientAt_trace_mul ((-2 : ℝ) • (Shat.Cᵀ * S.C)) X using 1
      · ext X'
        have htr : (S.C * X' * Shat.Cᵀ).trace = ((S.C * X') * Shat.Cᵀ).trace := by
          simp only [Matrix.mul_assoc]
        rw [htr, Matrix.trace_mul_comm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        simp only [Matrix.mul_assoc]
      · rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have h2 : HasGradientAt (fun X' : Matrix n r ℝ ↦
        ∑ j : p, -2 * (X'ᵀ * S.M j * X' * Shat.M j).trace)
        ((-2 : ℝ) • ((2 : ℝ) • ∑ j : p, S.M j * X * Shat.M j)) X := by
      convert hasGradientAt_sum (Finset.univ : Finset p) fun j _ ↦
        hasGradientAt_trace_mul_mul_transpose ((-2 : ℝ) • S.M j) (Shat.M j) X using 1
      · ext X'; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have htr : (X'ᵀ * (((-2 : ℝ) • S.M j) * X' * Shat.M j)).trace =
            -2 * (X'ᵀ * S.M j * X' * Shat.M j).trace := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            Matrix.mul_assoc]
        rw [← htr, Matrix.trace_mul_comm]
      · simp only [Finset.smul_sum, Matrix.transpose_smul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(hM j).eq, (hMhat j).eq, two_smul, smul_add]
    convert hasGradientAt_add h1 h2 using 1
    · ext X'; simp only [fX]; rw [mul_add, Finset.mul_sum]
    · simp only [FX, smul_add]
  have hP0_eq : -Ring.inverse (LP 0) (RP 0) = matToEuc Phat := by
    rw [hLP0, hRP0, ← matToEuc_biquadSylvSolve_eq_neg_ringInverse, ← reachGramian_def]
  have hX0_eq : -Ring.inverse (LX 0) (RX 0) = matToEuc X := by
    rw [hLX0, hRX0, ← matToEuc_biquadSylvSolve_eq_neg_ringInverse, ← crossReachGramian_def]
  have hgP' := hasFDerivAt_euc_of_hasGradientAt_mat hgP
  rw [← hP0_eq] at hgP'
  have hP_der := hgP'.comp (0 : EuclideanSpace ℝ (u × v))
    (hasFDerivAt_neg_ringInverse_euc huP hLP0 hLP hRP)
  have hfX' := hasFDerivAt_euc_of_hasGradientAt_mat hfX
  rw [← hX0_eq] at hfX'
  have hX_der := hfX'.comp (0 : EuclideanSpace ℝ (u × v))
    (hasFDerivAt_neg_ringInverse_euc huX hLX0 hLX hRX)
  refine hasGradientAt_mat_of_hasFDerivAt_euc ?_
  convert hP_der.add hX_der using 1
  · ext x
    have hPx : eucToMat (-Ring.inverse (LP x) (RP x)) = reachGramian (γ (eucToMat x)) := by
      have h := congrArg eucToMat (hP_eq (eucToMat x))
      rw [eucToMat_matToEuc, matToEuc_eucToMat] at h; exact h.symm
    have hXx : eucToMat (-Ring.inverse (LX x) (RX x)) = crossReachGramian S (γ (eucToMat x)) := by
      have h := congrArg eucToMat (hX_eq (eucToMat x))
      rw [eucToMat_matToEuc, matToEuc_eucToMat] at h; exact h.symm
    simp only [Function.comp_apply, Pi.add_apply, h2RedTraceObj_def, gP, fX, hPx, hXx, hγC, hγM,
      Finset.sum_sub_distrib]
    rw [← Finset.mul_sum]; ring
  · ext h
    simp only [mkEucCLM_apply, add_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.flip_apply]
    set dP : Matrix r r ℝ := eucToMat ((LP' h) (matToEuc Phat)) + eucToMat (RP' h)
    set dX : Matrix n r ℝ := eucToMat ((LX' h) (matToEuc X)) + eucToMat (RX' h)
    have hinvP : eucToMat (-((Ring.inverse (biquadSylvEucCLM Shat.A Shat.A Shat.N Shat.N))
        ((LP' h) (matToEuc Phat) + RP' h))) = biquadSylvSolve Shat.A Shat.A Shat.N Shat.N dP := by
      have h := congrArg eucToMat
        (matToEuc_biquadSylvSolve_eq_neg_ringInverse Shat.A Shat.A Shat.N Shat.N dP)
      rw [eucToMat_matToEuc, matToEuc_add] at h; exact h.symm
    have hinvX : eucToMat (-((Ring.inverse (biquadSylvEucCLM S.A Shat.A S.N Shat.N))
        ((LX' h) (matToEuc X) + RX' h))) = biquadSylvSolve S.A Shat.A S.N Shat.N dX := by
      have h := congrArg eucToMat
        (matToEuc_biquadSylvSolve_eq_neg_ringInverse S.A Shat.A S.N Shat.N dX)
      rw [eucToMat_matToEuc, matToEuc_add] at h; exact h.symm
    rw [hRP0, hRX0, eucToMat_matToEuc, eucToMat_matToEuc, ← reachGramian_def,
      ← crossReachGramian_def, hinvP, hinvX]
    have hG' := hG (eucToMat h)
    rw [matToEuc_eucToMat] at hG'; rw [hG']
    have hterm1 : (GPᵀ * biquadSylvSolve Shat.A Shat.A Shat.N Shat.N dP).trace =
        (dPᵀ * Ψ).trace := by
      refine trace_eq_of_biquadSylvSolve_dual huP ?_
      have h := optAdjLyapSol_eq_of_isUnit huΨ
      simp only [Matrix.transpose_transpose, GP, Ψ, Phat]; rw [← h]; abel
    have hterm2 : (FXᵀ * biquadSylvSolve S.A Shat.A S.N Shat.N dX).trace =
        (dXᵀ * (-(2 : ℝ) • PiMat)).trace := by
      refine trace_eq_of_biquadSylvSolve_dual huX ?_
      have h := congrArg (fun M ↦ -(2 : ℝ) • M) (optAdjSylvSol_eq_of_isUnit huPi)
      simp only [smul_add, smul_zero, Finset.smul_sum] at h
      simp only [FX, PiMat, X, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
        smul_add, Finset.smul_sum]
      rw [← h]; abel
    rw [hterm1, hterm2, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

private lemma hasGradientAt_h2RedTraceObj_A
    {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N))
    (huX : IsUnit (biquadSylvOp S.A Shat.A S.N Shat.N))
    (huΨ : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    (huPi : IsUnit (biquadSylvOp S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ))) :
    HasGradientAt (fun δA : Matrix r r ℝ ↦ h2RedTraceObj S { Shat with A := Shat.A + δA })
      ((2 : ℝ) • (optAdjLyapSol Shat * reachGramian Shat -
        (optAdjSylvSol S Shat)ᵀ * crossReachGramian S Shat)) 0 := by
  obtain ⟨hPsymm, hΨsymm⟩ := isSymm_reachGramian_and_optAdjLyapSol huP huΨ hMhat
  set Phat := reachGramian Shat; set X := crossReachGramian S Shat
  set Ψ := optAdjLyapSol Shat; set PiMat := optAdjSylvSol S Shat
  let LP' : EuclideanSpace ℝ (r × r) →L[ℝ]
      (EuclideanSpace ℝ (r × r) →L[ℝ] EuclideanSpace ℝ (r × r)) := mkEucCLM
    (fun H ↦ biquadSylvEucCLM (a := r) (eucToMat H) (eucToMat H) (fun _ : m ↦ 0) (fun _ : m ↦ 0))
    (fun H₁ H₂ ↦ ContinuousLinearMap.ext fun Z ↦ by
      simp [biquadSylvEucCLM_apply, biquadSylvOp_apply, eucToMat_add, matToEuc_add,
        Matrix.add_mul, Matrix.mul_add]; abel)
    (fun s H ↦ ContinuousLinearMap.ext fun Z ↦ by
      ext ⟨i, j⟩
      simp only [smul_apply, biquadSylvEucCLM_apply, biquadSylvOp_apply, eucToMat_smul, matToEuc,
        WithLp.ofLp_smul, Pi.smul_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.zero_mul, Finset.sum_const_zero, Matrix.zero_apply, add_zero,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_add])
  let LX' : EuclideanSpace ℝ (r × r) →L[ℝ]
      (EuclideanSpace ℝ (n × r) →L[ℝ] EuclideanSpace ℝ (n × r)) := mkEucCLM
    (fun H ↦ biquadSylvEucCLM (a := n) 0 (eucToMat H) (fun _ : m ↦ 0) (fun _ : m ↦ 0))
    (fun H₁ H₂ ↦ ContinuousLinearMap.ext fun Z ↦ by
      simp [biquadSylvEucCLM_apply, biquadSylvOp_apply, eucToMat_add, matToEuc_add,
        Matrix.mul_add])
    (fun s H ↦ ContinuousLinearMap.ext fun Z ↦ by
      ext ⟨i, j⟩
      simp [smul_apply, biquadSylvEucCLM_apply, biquadSylvOp_apply, eucToMat_smul, matToEuc,
        Matrix.mul_smul])
  refine hasGradientAt_h2RedTraceObj_of_sylv_perturbation hM hMhat huP huX huΨ huPi
    (γ := fun δA : Matrix r r ℝ ↦ { Shat with A := Shat.A + δA })
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (LP := fun x ↦ biquadSylvEucCLM (Shat.A + eucToMat x) (Shat.A + eucToMat x) Shat.N Shat.N)
    (LP' := LP') (RP := fun _ ↦ matToEuc (Shat.B * Shat.Bᵀ)) (RP' := 0)
    (by simp [eucToMat_zero]) rfl
    (fun δA ↦ by
      simp [reachGramian_def, eucToMat_matToEuc, matToEuc_biquadSylvSolve_eq_neg_ringInverse])
    (by
      have heq : (fun x : EuclideanSpace ℝ (r × r) ↦
          biquadSylvEucCLM (Shat.A + eucToMat x) (Shat.A + eucToMat x) Shat.N Shat.N) =
          fun x ↦ biquadSylvEucCLM Shat.A Shat.A Shat.N Shat.N + LP' x := funext fun x ↦
        ContinuousLinearMap.ext fun Z ↦ by
          simp [LP', biquadSylvEucCLM_apply, biquadSylvOp_apply, matToEuc_add,
            Matrix.add_mul, Matrix.mul_add]; abel
      rw [heq]; exact LP'.hasFDerivAt.const_add _)
    (hasFDerivAt_const _ 0)
    (LX := fun x ↦ biquadSylvEucCLM S.A (Shat.A + eucToMat x) S.N Shat.N) (LX' := LX')
    (RX := fun _ ↦ matToEuc (S.B * Shat.Bᵀ)) (RX' := 0)
    (by simp [eucToMat_zero]) rfl
    (fun δA ↦ by
      simp [crossReachGramian_def, eucToMat_matToEuc,
        matToEuc_biquadSylvSolve_eq_neg_ringInverse])
    (by
      have heq : (fun x : EuclideanSpace ℝ (r × r) ↦
          biquadSylvEucCLM S.A (Shat.A + eucToMat x) S.N Shat.N) =
          fun x ↦ biquadSylvEucCLM S.A Shat.A S.N Shat.N + LX' x := funext fun x ↦
        ContinuousLinearMap.ext fun Z ↦ by
          simp [LX', biquadSylvEucCLM_apply, biquadSylvOp_apply, matToEuc_add,
            Matrix.mul_add]; abel
      rw [heq]; exact LX'.hasFDerivAt.const_add _)
    (hasFDerivAt_const _ 0) (fun H ↦ ?_)
  simp only [zero_apply, eucToMat_zero, add_zero, LP', LX', mkEucCLM_apply,
    biquadSylvEucCLM_apply, biquadSylvOp_apply, eucToMat_matToEuc, Matrix.zero_mul,
    Finset.sum_const_zero, zero_add]
  have ht1 : ((H * reachGramian Shat + reachGramian Shat * Hᵀ)ᵀ * optAdjLyapSol Shat).trace =
      (Ψ * Phat * Hᵀ).trace + (Ψ * Phat * Hᵀ).trace := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.add_mul, Matrix.trace_add]
    have ha : (Phatᵀ * Hᵀ * Ψ).trace = (Ψ * Phat * Hᵀ).trace := by
      rw [hPsymm.eq]
      exact trace_mul_transpose_mul_symm Ψ Phat H
    have hb : (H * Phatᵀ * Ψ).trace = (Ψ * Phat * Hᵀ).trace :=
      trace_transpose_mul_mul_transpose_symm hΨsymm Phat H
    change (Phatᵀ * Hᵀ * Ψ).trace + (H * Phatᵀ * Ψ).trace = _
    rw [ha, hb]
  have ht2 : ((crossReachGramian S Shat * Hᵀ)ᵀ * optAdjSylvSol S Shat).trace =
      (PiMatᵀ * X * Hᵀ).trace := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact trace_transpose_mul_mul_nonsymm H X PiMat
  have htrL : ((Ψ * Phat)ᵀ * H).trace = (Ψ * Phat * Hᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  have htrR : ((PiMatᵀ * X)ᵀ * H).trace = (PiMatᵀ * X * Hᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  rw [ht1, ht2, Matrix.transpose_smul, Matrix.smul_mul, Matrix.transpose_sub, Matrix.sub_mul,
    Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, htrL, htrR]
  ring

private lemma hasGradientAt_h2RedTraceObj_B
    {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N))
    (huX : IsUnit (biquadSylvOp S.A Shat.A S.N Shat.N))
    (huΨ : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    (huPi : IsUnit (biquadSylvOp S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ))) :
    HasGradientAt (fun δB : Matrix r m ℝ ↦ h2RedTraceObj S { Shat with B := Shat.B + δB })
      ((2 : ℝ) • (optAdjLyapSol Shat * Shat.B - (optAdjSylvSol S Shat)ᵀ * S.B)) 0 := by
  set Ψ := optAdjLyapSol Shat
  set PiMat := optAdjSylvSol S Shat
  have hΨsymm : Ψ.IsSymm := isSymm_optAdjLyapSol_of_isUnit huP huΨ hMhat
  let RP' : EuclideanSpace ℝ (r × m) →L[ℝ] EuclideanSpace ℝ (r × r) :=
    mkEucCLM (fun H ↦ matToEuc (Shat.B * (eucToMat H)ᵀ + eucToMat H * Shat.Bᵀ))
      (fun H₁ H₂ ↦ by
        rw [eucToMat_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, ← matToEuc_add]
        congr 1; abel)
      (fun s H ↦ by
        rw [eucToMat_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
          matToEuc_smul])
  let RX' : EuclideanSpace ℝ (r × m) →L[ℝ] EuclideanSpace ℝ (n × r) :=
    mkEucCLM (fun H ↦ matToEuc (S.B * (eucToMat H)ᵀ))
      (fun H₁ H₂ ↦ by rw [eucToMat_add, Matrix.transpose_add, Matrix.mul_add, matToEuc_add])
      (fun s H ↦ by rw [eucToMat_smul, Matrix.transpose_smul, Matrix.mul_smul, matToEuc_smul])
  have hRP : HasFDerivAt
      (fun x : EuclideanSpace ℝ (r × m) ↦ matToEuc ((Shat.B + eucToMat x) * (Shat.B + eucToMat x)ᵀ))
      RP' 0 := by
    rw [hasFDerivAt_iff_isLittleO]
    have hrem : (fun x : EuclideanSpace ℝ (r × m) ↦
        matToEuc ((Shat.B + eucToMat x) * (Shat.B + eucToMat x)ᵀ) -
          matToEuc ((Shat.B + eucToMat 0) * (Shat.B + eucToMat 0)ᵀ) - RP' x) =
        fun x ↦ matToEuc (eucToMat x * (eucToMat x)ᵀ) := by
      ext x
      simp only [RP', mkEucCLM_apply, eucToMat_zero, add_zero, ← matToEuc_sub,
        Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
      abel_nf
    have hbigO : (fun x : EuclideanSpace ℝ (r × m) ↦ matToEuc (eucToMat x * (eucToMat x)ᵀ))
        =O[𝓝 0] (fun x ↦ ‖x‖ * ‖x‖) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_matToEuc]
      have htr : ‖(eucToMat x)ᵀ‖ = ‖eucToMat x‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← frobNormSq_eq_frobenius_norm_sq, ← frobNormSq_eq_frobenius_norm_sq,
          frobNormSq_def, frobNormSq_def, Matrix.transpose_transpose, Matrix.trace_mul_comm]
      calc ‖eucToMat x * (eucToMat x)ᵀ‖ ≤ ‖eucToMat x‖ * ‖(eucToMat x)ᵀ‖ :=
            Matrix.frobenius_norm_mul _ _
        _ = ‖x‖ * ‖x‖ := by rw [htr, norm_eucToMat]
    have h0 : Tendsto (fun x : EuclideanSpace ℝ (r × m) ↦ ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (r × m))
    have h1 : (fun x : EuclideanSpace ℝ (r × m) ↦ ‖x‖) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).mpr h0
    have h2 : (fun x : EuclideanSpace ℝ (r × m) ↦ ‖x‖ * ‖x‖) =o[𝓝 0]
        (fun x : EuclideanSpace ℝ (r × m) ↦ ‖x‖) := by
      simpa only [one_mul] using
        h1.mul_isBigO (Asymptotics.isBigO_refl (fun x : EuclideanSpace ℝ (r × m) ↦ ‖x‖) (𝓝 0))
    simpa only [sub_zero, hrem] using hbigO.trans_isLittleO (Asymptotics.isLittleO_norm_right.mp h2)
  have hRX : HasFDerivAt
      (fun x : EuclideanSpace ℝ (r × m) ↦ matToEuc (S.B * (Shat.B + eucToMat x)ᵀ)) RX' 0 := by
    have heq : (fun x : EuclideanSpace ℝ (r × m) ↦ matToEuc (S.B * (Shat.B + eucToMat x)ᵀ)) =
        fun x ↦ matToEuc (S.B * Shat.Bᵀ) + RX' x := by
      ext x; simp [RX', Matrix.transpose_add, Matrix.mul_add, matToEuc_add]
    rw [heq]; exact RX'.hasFDerivAt.const_add _
  refine hasGradientAt_h2RedTraceObj_of_sylv_perturbation hM hMhat huP huX huΨ huPi
    (γ := fun δB : Matrix r m ℝ ↦ { Shat with B := Shat.B + δB })
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (LP := fun _ ↦ biquadSylvEucCLM Shat.A Shat.A Shat.N Shat.N) (LP' := 0)
    (RP := fun x ↦ matToEuc ((Shat.B + eucToMat x) * (Shat.B + eucToMat x)ᵀ))
    (RP' := RP') rfl (by simp [eucToMat_zero])
    (fun δB ↦ by
      simp [reachGramian_def, eucToMat_matToEuc, matToEuc_biquadSylvSolve_eq_neg_ringInverse])
    (hasFDerivAt_const _ 0) hRP
    (LX := fun _ ↦ biquadSylvEucCLM S.A Shat.A S.N Shat.N) (LX' := 0)
    (RX := fun x ↦ matToEuc (S.B * (Shat.B + eucToMat x)ᵀ)) (RX' := RX') rfl
    (by simp [eucToMat_zero])
    (fun δB ↦ by
      simp [crossReachGramian_def, eucToMat_matToEuc,
        matToEuc_biquadSylvSolve_eq_neg_ringInverse])
    (hasFDerivAt_const _ 0) hRX
    (fun H ↦ ?_)
  simp only [zero_apply, eucToMat_zero, zero_add, RP', RX', mkEucCLM_apply,
    eucToMat_matToEuc, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.add_mul, Matrix.trace_add]
  have htr1 : ((Ψ * Shat.B)ᵀ * H).trace = (Ψ * Shat.B * Hᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  have htr2 : (H * Shat.Bᵀ * Ψ).trace = (Ψ * Shat.B * Hᵀ).trace :=
    trace_transpose_mul_mul_transpose_symm hΨsymm Shat.B H
  have htr3 : (Shat.B * Hᵀ * Ψ).trace = (Ψ * Shat.B * Hᵀ).trace :=
    trace_mul_transpose_mul_symm Ψ Shat.B H
  have htr4 : ((PiMatᵀ * S.B)ᵀ * H).trace = (PiMatᵀ * S.B * Hᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  have htr5 : (H * S.Bᵀ * PiMat).trace = (PiMatᵀ * S.B * Hᵀ).trace :=
    trace_transpose_mul_mul_nonsymm H S.B PiMat
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.transpose_sub, Matrix.sub_mul,
    Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, htr1, htr2, htr3, htr4, htr5]
  ring

private lemma hasGradientAt_h2RedTraceObj_N [DecidableEq m]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N))
    (huX : IsUnit (biquadSylvOp S.A Shat.A S.N Shat.N))
    (huΨ : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    (huPi : IsUnit (biquadSylvOp S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    (k : m) :
    HasGradientAt (fun δN : Matrix r r ℝ ↦
        h2RedTraceObj S { Shat with N := Function.update Shat.N k (Shat.N k + δN) })
      ((2 : ℝ) • (optAdjLyapSol Shat * Shat.N k * reachGramian Shat -
        (optAdjSylvSol S Shat)ᵀ * S.N k * crossReachGramian S Shat)) 0 := by
  obtain ⟨hPsymm, hΨsymm⟩ := isSymm_reachGramian_and_optAdjLyapSol huP huΨ hMhat
  set Phat := reachGramian Shat; set X := crossReachGramian S Shat
  set Ψ := optAdjLyapSol Shat; set PiMat := optAdjSylvSol S Shat
  let LP' : EuclideanSpace ℝ (r × r) →L[ℝ]
      (EuclideanSpace ℝ (r × r) →L[ℝ] EuclideanSpace ℝ (r × r)) := mkEucCLM
    (fun H ↦ mkEucCLM
      (fun Z ↦ matToEuc (eucToMat H * eucToMat Z * (Shat.N k)ᵀ +
        Shat.N k * eucToMat Z * (eucToMat H)ᵀ))
      (fun Z₁ Z₂ ↦ by
        rw [eucToMat_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
          ← matToEuc_add]
        congr 1; abel)
      (fun s Z ↦ by
        rw [eucToMat_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          ← smul_add, matToEuc_smul]))
    (fun H₁ H₂ ↦ ContinuousLinearMap.ext fun Z ↦ by
      simp [eucToMat_add, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, ← matToEuc_add]
      congr 1; abel)
    (fun s H ↦ ContinuousLinearMap.ext fun Z ↦ by
      simp [eucToMat_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, ← smul_add,
        matToEuc_smul])
  let QP : EuclideanSpace ℝ (r × r) →
      (EuclideanSpace ℝ (r × r) →L[ℝ] EuclideanSpace ℝ (r × r)) := fun x ↦
    mkEucCLM (fun Z ↦ matToEuc (eucToMat x * eucToMat Z * (eucToMat x)ᵀ))
      (fun Z₁ Z₂ ↦ by rw [eucToMat_add, Matrix.mul_add, Matrix.add_mul, matToEuc_add])
      (fun s Z ↦ by rw [eucToMat_smul, Matrix.mul_smul, Matrix.smul_mul, matToEuc_smul])
  have hLP_eq : ∀ x : EuclideanSpace ℝ (r × r),
      biquadSylvEucCLM Shat.A Shat.A
        (Function.update Shat.N k (Shat.N k + eucToMat x))
        (Function.update Shat.N k (Shat.N k + eucToMat x)) =
      biquadSylvEucCLM Shat.A Shat.A Shat.N Shat.N + LP' x + QP x := fun x ↦
    ContinuousLinearMap.ext fun Z ↦ by
      simp only [add_apply, biquadSylvEucCLM_apply, biquadSylvOp_apply,
        LP', QP, mkEucCLM_apply, ← matToEuc_add]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [Function.update_self]
      have hrest : (∑ k' ∈ Finset.univ.erase k,
          Function.update Shat.N k (Shat.N k + eucToMat x) k' * eucToMat Z *
            (Function.update Shat.N k (Shat.N k + eucToMat x) k')ᵀ) =
          ∑ k' ∈ Finset.univ.erase k, Shat.N k' * eucToMat Z * (Shat.N k')ᵀ :=
        Finset.sum_congr rfl fun k' hk' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]
      rw [hrest]; simp only [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]; abel
  have hLP : HasFDerivAt (fun x : EuclideanSpace ℝ (r × r) ↦ biquadSylvEucCLM Shat.A Shat.A
      (Function.update Shat.N k (Shat.N k + eucToMat x))
      (Function.update Shat.N k (Shat.N k + eucToMat x))) LP' 0 := by
    rw [hasFDerivAt_iff_isLittleO]
    have hrem : (fun x : EuclideanSpace ℝ (r × r) ↦
        biquadSylvEucCLM Shat.A Shat.A
          (Function.update Shat.N k (Shat.N k + eucToMat x))
          (Function.update Shat.N k (Shat.N k + eucToMat x)) -
        biquadSylvEucCLM Shat.A Shat.A
          (Function.update Shat.N k (Shat.N k + eucToMat 0))
          (Function.update Shat.N k (Shat.N k + eucToMat 0)) - LP' x) = QP := by
      ext x Z; simp only [eucToMat_zero, add_zero, Function.update_eq_self]; rw [hLP_eq x]; abel_nf
    have hbigO : QP =O[𝓝 (0 : EuclideanSpace ℝ (r × r))] (fun x ↦ ‖x‖ * ‖x‖) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ContinuousLinearMap.opNorm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      intro Z
      simp only [QP, mkEucCLM_apply, norm_matToEuc]
      have htr : ‖(eucToMat x)ᵀ‖ = ‖eucToMat x‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← frobNormSq_eq_frobenius_norm_sq, ← frobNormSq_eq_frobenius_norm_sq,
          frobNormSq_def, frobNormSq_def, Matrix.transpose_transpose, Matrix.trace_mul_comm]
      calc ‖eucToMat x * eucToMat Z * (eucToMat x)ᵀ‖
          ≤ ‖eucToMat x * eucToMat Z‖ * ‖(eucToMat x)ᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖eucToMat x‖ * ‖eucToMat Z‖) * ‖eucToMat x‖ := by
            rw [htr]
            exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = ‖x‖ * ‖x‖ * ‖Z‖ := by rw [norm_eucToMat, norm_eucToMat]; ring
    have h0 : Tendsto (fun x : EuclideanSpace ℝ (r × r) ↦ ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (r × r))
    have h1 : (fun x : EuclideanSpace ℝ (r × r) ↦ ‖x‖) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).mpr h0
    have h2 : (fun x : EuclideanSpace ℝ (r × r) ↦ ‖x‖ * ‖x‖) =o[𝓝 0]
        (fun x : EuclideanSpace ℝ (r × r) ↦ ‖x‖) := by
      simpa only [one_mul] using
        h1.mul_isBigO (Asymptotics.isBigO_refl (fun x : EuclideanSpace ℝ (r × r) ↦ ‖x‖) (𝓝 0))
    simpa only [sub_zero, hrem] using hbigO.trans_isLittleO (Asymptotics.isLittleO_norm_right.mp h2)
  let LX' : EuclideanSpace ℝ (r × r) →L[ℝ]
      (EuclideanSpace ℝ (n × r) →L[ℝ] EuclideanSpace ℝ (n × r)) := mkEucCLM
    (fun H ↦ mkEucCLM
      (fun Z ↦ matToEuc (S.N k * eucToMat Z * (eucToMat H)ᵀ))
      (fun Z₁ Z₂ ↦ by rw [eucToMat_add, Matrix.mul_add, Matrix.add_mul, matToEuc_add])
      (fun s Z ↦ by rw [eucToMat_smul, Matrix.mul_smul, Matrix.smul_mul, matToEuc_smul]))
    (fun H₁ H₂ ↦ ContinuousLinearMap.ext fun Z ↦ by
      simp [eucToMat_add, Matrix.transpose_add, Matrix.mul_add, matToEuc_add])
    (fun s H ↦ ContinuousLinearMap.ext fun Z ↦ by
      simp [eucToMat_smul, Matrix.transpose_smul, Matrix.mul_smul, matToEuc_smul])
  have hLX : HasFDerivAt (fun x : EuclideanSpace ℝ (r × r) ↦ biquadSylvEucCLM S.A Shat.A S.N
      (Function.update Shat.N k (Shat.N k + eucToMat x))) LX' 0 := by
    have heq : (fun x : EuclideanSpace ℝ (r × r) ↦ biquadSylvEucCLM S.A Shat.A S.N
        (Function.update Shat.N k (Shat.N k + eucToMat x))) =
        fun x ↦ biquadSylvEucCLM S.A Shat.A S.N Shat.N + LX' x := funext fun x ↦
      ContinuousLinearMap.ext fun Z ↦ by
        simp only [add_apply, biquadSylvEucCLM_apply, biquadSylvOp_apply,
          LX', mkEucCLM_apply, ← matToEuc_add]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [Function.update_self]
        have hrest : (∑ k' ∈ Finset.univ.erase k,
            S.N k' * eucToMat Z * (Function.update Shat.N k (Shat.N k + eucToMat x) k')ᵀ) =
            ∑ k' ∈ Finset.univ.erase k, S.N k' * eucToMat Z * (Shat.N k')ᵀ :=
          Finset.sum_congr rfl fun k' hk' ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]
        rw [hrest, Matrix.transpose_add, Matrix.mul_add]; abel
    rw [heq]; exact LX'.hasFDerivAt.const_add _
  refine hasGradientAt_h2RedTraceObj_of_sylv_perturbation hM hMhat huP huX huΨ huPi
    (γ := fun δN : Matrix r r ℝ ↦
      { Shat with N := Function.update Shat.N k (Shat.N k + δN) })
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (LP := fun x ↦ biquadSylvEucCLM Shat.A Shat.A
      (Function.update Shat.N k (Shat.N k + eucToMat x))
      (Function.update Shat.N k (Shat.N k + eucToMat x))) (LP' := LP')
    (RP := fun _ ↦ matToEuc (Shat.B * Shat.Bᵀ)) (RP' := 0)
    (by simp [eucToMat_zero]) rfl
    (fun δN ↦ by
      simp [reachGramian_def, eucToMat_matToEuc, matToEuc_biquadSylvSolve_eq_neg_ringInverse])
    hLP (hasFDerivAt_const _ 0)
    (LX := fun x ↦ biquadSylvEucCLM S.A Shat.A S.N
      (Function.update Shat.N k (Shat.N k + eucToMat x))) (LX' := LX')
    (RX := fun _ ↦ matToEuc (S.B * Shat.Bᵀ)) (RX' := 0)
    (by simp [eucToMat_zero]) rfl
    (fun δN ↦ by
      simp [crossReachGramian_def, eucToMat_matToEuc,
        matToEuc_biquadSylvSolve_eq_neg_ringInverse])
    hLX (hasFDerivAt_const _ 0)
    (fun H ↦ ?_)
  simp only [zero_apply, eucToMat_zero, add_zero, LP', LX', mkEucCLM_apply,
    eucToMat_matToEuc]
  have ha : (Shat.N k * Phatᵀ * Hᵀ * Ψ).trace = (Ψ * Shat.N k * Phat * Hᵀ).trace := by
    rw [hPsymm.eq, Matrix.trace_mul_comm (Shat.N k * Phat * Hᵀ) Ψ]; simp only [Matrix.mul_assoc]
  have hb : (H * Phatᵀ * (Shat.N k)ᵀ * Ψ).trace = (Ψ * Shat.N k * Phat * Hᵀ).trace := by
    have h1 := trace_transpose_mul_mul_transpose_symm hΨsymm (Shat.N k * Phat) H
    simpa only [Matrix.transpose_mul, hPsymm.eq, Matrix.mul_assoc] using h1
  have hc : (H * Xᵀ * (S.N k)ᵀ * PiMat).trace = (PiMatᵀ * S.N k * X * Hᵀ).trace := by
    have h1 := trace_transpose_mul_mul_nonsymm H (S.N k * X) PiMat
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using h1
  have htr1 : ((Ψ * Shat.N k * Phat)ᵀ * H).trace = (Ψ * Shat.N k * Phat * Hᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  have htr2 : ((PiMatᵀ * S.N k * X)ᵀ * H).trace = (PiMatᵀ * S.N k * X * Hᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.add_mul,
    Matrix.trace_add]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.transpose_sub, Matrix.sub_mul,
    Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, htr1, htr2]
  change 2 * ((Ψ * Shat.N k * Phat * Hᵀ).trace - (PiMatᵀ * S.N k * X * Hᵀ).trace) =
    (Shat.N k * (Phatᵀ * Hᵀ) * Ψ).trace + (H * (Phatᵀ * (Shat.N k)ᵀ) * Ψ).trace -
      2 * (H * (Xᵀ * (S.N k)ᵀ) * PiMat).trace
  simp only [← Matrix.mul_assoc]
  rw [ha, hb, hc]
  ring

private lemma hasGradientAt_h2RedTraceObj_C
    {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    (huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N)) :
    HasGradientAt (fun δC : Matrix p r ℝ ↦ h2RedTraceObj S { Shat with C := Shat.C + δC })
      ((2 : ℝ) • (Shat.C * reachGramian Shat - S.C * crossReachGramian S Shat)) 0 := by
  classical
  set Phat := reachGramian Shat
  set X := crossReachGramian S Shat
  have hPsymm : Phat.IsSymm := by
    refine isSymm_biquadSylvSolve_of_isUnit huP ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hid : HasFDerivAt (fun x : EuclideanSpace ℝ (p × r) ↦ matToEuc (Shat.C + eucToMat x))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (p × r))) 0 := by
    have heq : (fun x : EuclideanSpace ℝ (p × r) ↦ matToEuc (Shat.C + eucToMat x)) =
        fun x ↦ matToEuc Shat.C + x := by
      ext x; rw [matToEuc_add, matToEuc_eucToMat]
    rw [heq]; exact (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (p × r))).hasFDerivAt.const_add _
  have h0 : matToEuc (Shat.C + eucToMat (0 : EuclideanSpace ℝ (p × r))) = matToEuc Shat.C := by
    rw [eucToMat_zero, add_zero]
  have h1 : HasGradientAt (fun Chat' : Matrix p r ℝ ↦ (Chat' * Phat * Chat'ᵀ).trace)
      ((2 : ℝ) • (Shat.C * Phat)) Shat.C := by
    convert hasGradientAt_trace_mul_mul_transpose (1 : Matrix p p ℝ) Phat Shat.C using 1
    · ext Chat'; simp [Matrix.one_mul]
    · rw [Matrix.transpose_one, Matrix.one_mul, hPsymm.eq, two_smul]
  have h2 : HasGradientAt (fun Chat' : Matrix p r ℝ ↦ ((S.C * X) * Chat'ᵀ).trace)
      (S.C * X) Shat.C := hasGradientAt_trace_mul_transpose (S.C * X) Shat.C
  have hg1' : HasFDerivAt
      (fun x : EuclideanSpace ℝ (p × r) ↦ (eucToMat x * Phat * (eucToMat x)ᵀ).trace)
      (mkEucCLM (fun h : EuclideanSpace ℝ (p × r) ↦
        (((2 : ℝ) • (Shat.C * Phat))ᵀ * eucToMat h).trace)
        (fun h₁ h₂ ↦ by rw [eucToMat_add, Matrix.mul_add, Matrix.trace_add])
        (fun s h ↦ by rw [eucToMat_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]))
      (matToEuc (Shat.C + eucToMat (0 : EuclideanSpace ℝ (p × r)))) := by
    rw [h0]; exact hasFDerivAt_euc_of_hasGradientAt_mat h1
  have hg2' : HasFDerivAt
      (fun x : EuclideanSpace ℝ (p × r) ↦ (S.C * X * (eucToMat x)ᵀ).trace)
      (mkEucCLM (fun h : EuclideanSpace ℝ (p × r) ↦ ((S.C * X)ᵀ * eucToMat h).trace)
        (fun h₁ h₂ ↦ by rw [eucToMat_add, Matrix.mul_add, Matrix.trace_add])
        (fun s h ↦ by rw [eucToMat_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]))
      (matToEuc (Shat.C + eucToMat (0 : EuclideanSpace ℝ (p × r)))) := by
    rw [h0]; exact hasFDerivAt_euc_of_hasGradientAt_mat h2
  have h12 := (hg1'.comp (0 : EuclideanSpace ℝ (p × r)) hid).sub
    ((hg2'.comp (0 : EuclideanSpace ℝ (p × r)) hid).const_smul (2 : ℝ))
  refine hasGradientAt_mat_of_hasFDerivAt_euc ?_
  convert h12.add_const
    (∑ j : p, ((Phat * (Shat.M j)ᵀ * Phat * Shat.M j).trace -
      2 * (Xᵀ * S.M j * X * Shat.M j).trace)) using 1
  · ext x
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, eucToMat_matToEuc,
      smul_eq_mul, h2RedTraceObj_def, reachGramian_def, crossReachGramian_def, Phat, X]
  · ext h
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, mkEucCLM_apply, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
    ring

private lemma hasGradientAt_h2RedTraceObj_M [DecidableEq p]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm)
    (huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N)) (j : p) :
    HasGradientAt (fun δM : Matrix r r ℝ ↦
        h2RedTraceObj S { Shat with M := Function.update Shat.M j (Shat.M j + δM) })
      ((2 : ℝ) • (reachGramian Shat * Shat.M j * reachGramian Shat -
        (crossReachGramian S Shat)ᵀ * S.M j * crossReachGramian S Shat)) 0 := by
  set Phat := reachGramian Shat
  set X := crossReachGramian S Shat
  have hPsymm : Phat.IsSymm := by
    refine isSymm_biquadSylvSolve_of_isUnit huP ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hid : HasFDerivAt (fun x : EuclideanSpace ℝ (r × r) ↦ matToEuc (Shat.M j + eucToMat x))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (r × r))) 0 := by
    have heq : (fun x : EuclideanSpace ℝ (r × r) ↦ matToEuc (Shat.M j + eucToMat x)) =
        fun x ↦ matToEuc (Shat.M j) + x := by
      ext x; rw [matToEuc_add, matToEuc_eucToMat]
    rw [heq]; exact (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (r × r))).hasFDerivAt.const_add _
  have h0 : matToEuc (Shat.M j + eucToMat (0 : EuclideanSpace ℝ (r × r))) =
      matToEuc (Shat.M j) := by
    rw [eucToMat_zero, add_zero]
  have h1 : HasGradientAt (fun Mj' : Matrix r r ℝ ↦ (Phat * Mj'ᵀ * Phat * Mj').trace)
      ((2 : ℝ) • (Phat * Shat.M j * Phat)) (Shat.M j) := by
    convert hasGradientAt_trace_mul_mul_transpose Phat Phat (Shat.M j) using 1
    · ext Mj'
      have htr : ((Phat * Mj'ᵀ * Phat * Mj')ᵀ).trace = (Phat * Mj' * Phat * Mj'ᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPsymm.eq, Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm Mj'ᵀ]; simp only [Matrix.mul_assoc]
      rw [← Matrix.trace_transpose, htr]
    · simp [hPsymm.eq, two_smul]
  have h2 : HasGradientAt (fun Mj' : Matrix r r ℝ ↦ (Xᵀ * S.M j * X * Mj').trace)
      (Xᵀ * S.M j * X) (Shat.M j) := by
    convert hasGradientAt_trace_mul (Xᵀ * S.M j * X) (Shat.M j) using 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hM j).eq, Matrix.mul_assoc]
  have hg1' : HasFDerivAt
      (fun x : EuclideanSpace ℝ (r × r) ↦ (Phat * (eucToMat x)ᵀ * Phat * eucToMat x).trace)
      (mkEucCLM (fun h : EuclideanSpace ℝ (r × r) ↦
        (((2 : ℝ) • (Phat * Shat.M j * Phat))ᵀ * eucToMat h).trace)
        (fun h₁ h₂ ↦ by rw [eucToMat_add, Matrix.mul_add, Matrix.trace_add])
        (fun s h ↦ by rw [eucToMat_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]))
      (matToEuc (Shat.M j + eucToMat (0 : EuclideanSpace ℝ (r × r)))) := by
    rw [h0]; exact hasFDerivAt_euc_of_hasGradientAt_mat h1
  have hg2' : HasFDerivAt
      (fun x : EuclideanSpace ℝ (r × r) ↦ (Xᵀ * S.M j * X * eucToMat x).trace)
      (mkEucCLM (fun h : EuclideanSpace ℝ (r × r) ↦ ((Xᵀ * S.M j * X)ᵀ * eucToMat h).trace)
        (fun h₁ h₂ ↦ by rw [eucToMat_add, Matrix.mul_add, Matrix.trace_add])
        (fun s h ↦ by rw [eucToMat_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]))
      (matToEuc (Shat.M j + eucToMat (0 : EuclideanSpace ℝ (r × r)))) := by
    rw [h0]; exact hasFDerivAt_euc_of_hasGradientAt_mat h2
  have h12 := (hg1'.comp (0 : EuclideanSpace ℝ (r × r)) hid).sub
    ((hg2'.comp (0 : EuclideanSpace ℝ (r × r)) hid).const_smul (2 : ℝ))
  refine hasGradientAt_mat_of_hasFDerivAt_euc ?_
  convert (h12.add_const
    (∑ j' ∈ Finset.univ.erase j,
      ((Phat * (Shat.M j')ᵀ * Phat * Shat.M j').trace -
        2 * (Xᵀ * S.M j' * X * Shat.M j').trace))).const_add
    ((Shat.C * Phat * Shat.Cᵀ).trace - 2 * (S.C * X * Shat.Cᵀ).trace) using 1
  · ext x
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, eucToMat_matToEuc,
      smul_eq_mul, h2RedTraceObj_def, reachGramian_def, crossReachGramian_def, Phat, X]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  · ext h
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, mkEucCLM_apply, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
    ring

private lemma continuous_pi_of_frob {a b : Type*} [Fintype a] [Fintype b] :
    @Continuous (Matrix a b ℝ) (Matrix a b ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      instTopologicalSpaceMatrix id :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun M : Matrix a b ℝ ↦ M i j
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : Matrix a b ℝ →ₗ[ℝ] ℝ)

omit [Fintype m] [Fintype p] [Fintype r] in
private lemma isLocalMin_comp_mat {u v : Type*} [Fintype u] [Fintype v]
    {obj : BqoRealization r m p → ℝ} {Shat : BqoRealization r m p}
    (hmin : IsLocalMin obj Shat) (g : Matrix u v ℝ → BqoRealization r m p)
    (hg : @Continuous (Matrix u v ℝ) (BqoRealization r m p) instTopologicalSpaceMatrix _ g)
    (hg0 : g 0 = Shat) :
    @IsLocalMin (Matrix u v ℝ) ℝ
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace _
      (fun x ↦ obj (g x)) 0 := by
  have hf : IsLocalMin obj (g 0) := by rwa [hg0]
  exact hf.comp_continuous (hg.comp continuous_pi_of_frob).continuousAt

private lemma eq_zero_of_isLocalMin_hasGradientAt {a b : Type*} [Fintype a] [Fintype b]
    {f : Matrix a b ℝ → ℝ} {g : Matrix a b ℝ}
    (hfmin : IsLocalMin f 0) (hfg : HasGradientAt f g 0) : g = 0 := by
  by_contra hg0
  have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hc : 0 < ‖g‖ / 2 := half_pos hgnorm
  have hlo := (hasGradientAt_iff_isLittleO.mp hfg).bound hc
  have hcont : @Continuous ℝ (Matrix a b ℝ) _ instTopologicalSpaceMatrix (fun t : ℝ ↦ (-t) • g) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_neg.mul continuous_const : Continuous fun t : ℝ ↦ (-t) * g i j)
  have ht0 : Tendsto (fun t : ℝ ↦ (-t) • g) (𝓝 0) (𝓝 0) := by
    have h0 : ((-0 : ℝ) • g) = 0 := by simp
    rw [← h0]; exact hcont.tendsto 0
  have hev1 : ∀ᶠ t : ℝ in 𝓝 0, f 0 ≤ f ((-t) • g) := ht0.eventually hfmin
  have hev2 : ∀ᶠ t : ℝ in 𝓝 0,
      ‖f ((-t) • g) - f 0 - ⟪g, (-t) • g - 0⟫_ℝ‖ ≤ (‖g‖ / 2) * ‖(-t) • g - 0‖ := by
    have ht0_frob : @Tendsto ℝ (Matrix a b ℝ) (fun t : ℝ ↦ (-t) • g) (𝓝 0)
        (@nhds _ Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hgnorm)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      change ‖(-t) • g - 0‖ < ε
      rw [sub_zero, norm_smul, norm_neg, Real.norm_eq_abs]
      calc |t| * ‖g‖ < (ε / ‖g‖) * ‖g‖ := mul_lt_mul_of_pos_right ht hgnorm
        _ = ε := div_mul_cancel₀ ε hgnorm.ne'
    exact ht0_frob.eventually hlo
  have hev3 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      f 0 ≤ f ((-t) • g) ∧
      ‖f ((-t) • g) - f 0 - ⟪g, (-t) • g - 0⟫_ℝ‖ ≤ (‖g‖ / 2) * ‖(-t) • g - 0‖ ∧ 0 < t :=
    (hev1.filter_mono nhdsWithin_le_nhds).and
      ((hev2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨t, hmin_t, hbound_t, htpos⟩ := hev3.exists
  rw [sub_zero, frobenius_inner_eq_trace_transpose_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, ← frobenius_inner_eq_trace_transpose_mul, real_inner_self_eq_norm_sq,
    norm_smul, norm_neg, Real.norm_of_nonneg htpos.le] at hbound_t
  have habs := le_trans (le_abs_self _) hbound_t
  nlinarith [sq_pos_of_pos hgnorm]

/-- Unconstrained local-minimizer optimality theorem for the reduced trace objective using `IsUnit`
of the generalized Sylvester operators `biquadSylvOp`. -/
theorem h2OptimalityConditions_of_isLocalMin_traceObj
    {S : BqoRealization n m p} {Shat : BqoRealization r m p}
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N))
    (huX : IsUnit (biquadSylvOp S.A Shat.A S.N Shat.N))
    (huΨ : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    (huPi : IsUnit (biquadSylvOp S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)))
    (hmin : IsLocalMin (fun Shat' : BqoRealization r m p ↦ h2RedTraceObj S Shat') Shat) :
    H2OptimalityConditions S Shat (reachGramian Shat) (crossReachGramian S Shat)
      (optAdjLyapSol Shat) (optAdjSylvSol S Shat) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (smul_eq_zero.mp
      (eq_zero_of_isLocalMin_hasGradientAt
        (isLocalMin_comp_mat hmin (fun δA : Matrix r r ℝ ↦ { Shat with A := Shat.A + δA })
          (continuous_with_A Shat) (by rw [add_zero]))
        (hasGradientAt_h2RedTraceObj_A hM hMhat huP huX huΨ huPi))).resolve_left
      (by norm_num : (2 : ℝ) ≠ 0)
  · exact (smul_eq_zero.mp
      (eq_zero_of_isLocalMin_hasGradientAt
        (isLocalMin_comp_mat hmin (fun δB : Matrix r m ℝ ↦ { Shat with B := Shat.B + δB })
          (continuous_with_B Shat) (by rw [add_zero]))
        (hasGradientAt_h2RedTraceObj_B hM hMhat huP huX huΨ huPi))).resolve_left
      (by norm_num : (2 : ℝ) ≠ 0)
  · intro k
    exact (smul_eq_zero.mp
      (eq_zero_of_isLocalMin_hasGradientAt
        (isLocalMin_comp_mat hmin
          (fun δN : Matrix r r ℝ ↦ { Shat with N := Function.update Shat.N k (Shat.N k + δN) })
          (continuous_with_N Shat k) (by rw [add_zero, Function.update_eq_self]))
        (hasGradientAt_h2RedTraceObj_N hM hMhat huP huX huΨ huPi k))).resolve_left
      (by norm_num : (2 : ℝ) ≠ 0)
  · exact (smul_eq_zero.mp
      (eq_zero_of_isLocalMin_hasGradientAt
        (isLocalMin_comp_mat hmin (fun δC : Matrix p r ℝ ↦ { Shat with C := Shat.C + δC })
          (continuous_with_C Shat) (by rw [add_zero]))
        (hasGradientAt_h2RedTraceObj_C huP))).resolve_left
      (by norm_num : (2 : ℝ) ≠ 0)
  · intro j
    exact (smul_eq_zero.mp
      (eq_zero_of_isLocalMin_hasGradientAt
        (isLocalMin_comp_mat hmin
          (fun δM : Matrix r r ℝ ↦ { Shat with M := Function.update Shat.M j (Shat.M j + δM) })
          (continuous_with_M Shat j) (by rw [add_zero, Function.update_eq_self]))
        (hasGradientAt_h2RedTraceObj_M hM huP j))).resolve_left
      (by norm_num : (2 : ℝ) ≠ 0)

private lemma h2NormSq_err_eq_const_add_h2RedTraceObj
    [DecidableEq n] [DecidableEq m] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    h2NormSq (S.err Shat) =
      ((S.C * reachGramian S * S.Cᵀ).trace +
        ∑ j : p, (reachGramian S * S.M j * reachGramian S * S.M j).trace) +
      h2RedTraceObj S Shat := by
  rw [h2NormSq_err_eq_bilin hA hAhat hN hNhat, h2NormSq_eq_trace hA hM hN,
    h2Inner_eq_trace hA hAhat hM hN hNhat, h2NormSq_def, h2Inner_def,
    tsum_integral_trace_voltLinearKernel hAhat hAhat hNhat hNhat,
    tsum_integral_trace_voltQuadKernel hAhat hAhat hNhat hNhat,
    trace_Mfrak_kronecker_MhatFrak, crossReachGramian_self,
    (isSymm_reachGramian hAhat hNhat).eq]
  simp only [h2RedTraceObj_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma l2OpNorm_le_frobenius_norm {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (D : Matrix a b ℝ) : l2OpNorm D ≤ ‖D‖ := by
  rw [l2OpNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun v ↦ ?_
  have hD : (‖D‖ * ‖v‖) ^ 2 = ∑ i : a, (∑ j : b, D i j ^ 2) * ∑ j : b, ‖v j‖ ^ 2 := by
    rw [mul_pow, ← frobNormSq_eq_frobenius_norm_sq, frobNormSq_eq_sum_sq,
      EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  have hsq : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) D v‖ ^ 2 ≤
      (‖D‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hD]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖(D *ᵥ v.ofLp) i‖ ^ 2 ≤ (∑ j : b, D i j ^ 2) * ∑ j : b, ‖v j‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset b)
      (fun j ↦ D i j) (fun j ↦ v j)
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma continuous_l2OpNorm_pi {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] :
    Continuous fun M : Matrix a b ℝ ↦ l2OpNorm M := by
  have hdist : ∀ A B : Matrix a b ℝ,
      @dist (Matrix a b ℝ) Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace.toDist A B =
        ‖A - B‖ := fun _ _ ↦ rfl
  have h1 : @Continuous (Matrix a b ℝ) (Matrix a b ℝ)
      instTopologicalSpaceMatrix
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace id := by
    rw [continuous_iff_continuousAt]
    intro M
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let N : ℝ := (Fintype.card a * Fintype.card b : ℕ)
    have hN1 : 0 < N + 1 := by positivity
    let δ : ℝ := ε / (N + 1)
    have hδ : 0 < δ := div_pos hε hN1
    rw [Filter.Eventually, mem_nhds_iff]
    refine ⟨{ M' : Matrix a b ℝ | ∀ i j, dist (M' i j) (M i j) < δ }, ?_, ?_,
      fun _ _ ↦ by simpa using hδ⟩
    · intro M' hM'
      have hsq : ‖M' - M‖ ^ 2 ≤ N * δ ^ 2 := by
        rw [← frobNormSq_eq_frobenius_norm_sq, frobNormSq_eq_sum_sq]
        have hsum : ∑ i : a, ∑ j : b, (M' i j - M i j) ^ 2 ≤ ∑ _i : a, ∑ _j : b, δ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have hij := hM' i j
            rw [Real.dist_eq] at hij
            nlinarith [abs_nonneg (M' i j - M i j), sq_abs (M' i j - M i j)]
        simpa [N, Matrix.sub_apply, Finset.sum_const, nsmul_eq_mul, mul_assoc] using hsum
      have hlt : ‖M' - M‖ < ε := by
        refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
        have hpos : N * δ ^ 2 < ε ^ 2 := by
          dsimp only [δ]
          rw [div_pow]
          have h1' : N < (N + 1) ^ 2 := by nlinarith
          have h2' : 0 < ε ^ 2 := sq_pos_of_pos hε
          calc N * (ε ^ 2 / (N + 1) ^ 2)
              = (N / (N + 1) ^ 2) * ε ^ 2 := by ring
            _ < 1 * ε ^ 2 :=
                mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr h1') h2'
            _ = ε ^ 2 := one_mul _
        exact hsq.trans_lt hpos
      change dist M' M < ε
      rw [hdist]; exact hlt
    · have heq : { M' : Matrix a b ℝ | ∀ i j, dist (M' i j) (M i j) < δ } =
          ⋂ i : a, ⋂ j : b, { M' : Matrix a b ℝ | dist (M' i j) (M i j) < δ } := by
        ext M'; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
      have hcont_ij : @Continuous (Matrix a b ℝ) ℝ instTopologicalSpaceMatrix _
          (fun M' : Matrix a b ℝ ↦ dist (M' i j) (M i j)) :=
        ((@continuous_apply b (fun _ ↦ ℝ) _ j).comp
          (@continuous_apply a (fun _ ↦ b → ℝ) _ i)).dist continuous_const
      exact isOpen_lt hcont_ij continuous_const
  have h2 : @Continuous (Matrix a b ℝ) ℝ
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ l2OpNorm := by
    rw [Metric.continuous_iff]
    intro M ε hε
    refine ⟨ε, hε, fun M' hM' ↦ ?_⟩
    rw [hdist] at hM'
    rw [Real.dist_eq, abs_sub_lt_iff]
    have hsub1 : l2OpNorm M' - l2OpNorm M ≤ l2OpNorm (M' - M) := by
      have h := l2OpNorm_add_le (M' - M) M
      rw [sub_add_cancel] at h; linarith
    have hsub2 : l2OpNorm M - l2OpNorm M' ≤ l2OpNorm (M - M') := by
      have h := l2OpNorm_add_le (M - M') M'
      rw [sub_add_cancel] at h; linarith
    have hneg : l2OpNorm (M - M') = l2OpNorm (M' - M) := by
      rw [← neg_sub M' M, l2OpNorm_neg]
    have hle : l2OpNorm (M' - M) ≤ ‖M' - M‖ := l2OpNorm_le_frobenius_norm (M' - M)
    constructor <;> linarith
  exact h2.comp h1

/-- Theorem `\label{thm:grad}`: if `\widehat{\mathcal{S}}` is a locally $\mathcal{H}_2$-optimal
reduced BQO realization for `\mathcal{S}`, then
`\widehat{P} = \mathrm{reachGramian}(\widehat{\mathcal{S}})`,

`X = \mathrm{crossReachGramian}(\mathcal{S}, \widehat{\mathcal{S}})`,
`\Psi = \mathrm{optAdjLyapSol}(\widehat{\mathcal{S}})`,

and `\Pi = \mathrm{optAdjSylvSol}(\mathcal{S}, \widehat{\mathcal{S}})` satisfy the five first-order
necessary $\mathcal{H}_2$ optimality conditions `\eqref{eq:optcond1}`–`\eqref{eq:optcond5}`. -/
theorem h2OptimalityConditions_of_isLocalMin
    [DecidableEq n] [DecidableEq m] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2)
    (hmin : IsLocalMin (fun Shat' : BqoRealization r m p ↦ h2NormSq (S.err Shat')) Shat) :
    H2OptimalityConditions S Shat (reachGramian Shat) (crossReachGramian S Shat)
      (optAdjLyapSol Shat) (optAdjSylvSol S Shat) := by
  have huP : IsUnit (biquadSylvOp Shat.A Shat.A Shat.N Shat.N) :=
    isUnit_biquadSylvOp_of_bounds hAhat hAhat hNhat hNhat
  have huX : IsUnit (biquadSylvOp S.A Shat.A S.N Shat.N) :=
    isUnit_biquadSylvOp_of_bounds hA hAhat hN hNhat
  have hNT' : l2OpNorm (Matrix.of fun i (kj : m × n) ↦ (S.N kj.1)ᵀ i kj.2) ^ 2 < 2 * α / β ^ 2 :=
    by simpa [BqoRealization.NTmat_def] using hNT
  have hNThat' : l2OpNorm (Matrix.of fun i (kj : m × r) ↦ (Shat.N kj.1)ᵀ i kj.2) ^ 2 <
      2 * αhat / βhat ^ 2 := by
    simpa [BqoRealization.NTmat_def] using hNThat
  have huΨ : IsUnit (biquadSylvOp Shat.Aᵀ Shat.Aᵀ (fun k ↦ (Shat.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)) :=
    isUnit_biquadSylvOp_of_bounds (IsExpDecay.transpose hAhat) (IsExpDecay.transpose hAhat)
      hNThat' hNThat'
  have huPi : IsUnit (biquadSylvOp S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)) :=
    isUnit_biquadSylvOp_of_bounds (IsExpDecay.transpose hA) (IsExpDecay.transpose hAhat)
      hNT' hNThat'
  have hmin_obj : IsLocalMin (fun Shat' : BqoRealization r m p ↦ h2RedTraceObj S Shat') Shat := by
    have hev_A : ∀ᶠ Shat' : BqoRealization r m p in 𝓝 Shat,
        βhat * l2OpNorm (Shat'.A - Shat.A) < αhat / 2 := by
      have hcont : Continuous fun Shat' : BqoRealization r m p ↦
          βhat * l2OpNorm (Shat'.A - Shat.A) :=
        continuous_const.mul
          (continuous_l2OpNorm_pi.comp (continuous_bqo_A.sub continuous_const))
      have h0 : βhat * l2OpNorm (Shat.A - Shat.A) < αhat / 2 := by simp [hAhat.alpha_pos]
      exact hcont.continuousAt.eventually (gt_mem_nhds h0)
    have hev_N' : ∀ᶠ Shat' : BqoRealization r m p in 𝓝 Shat,
        l2OpNorm Shat'.Nmat ^ 2 <
          2 * (αhat - βhat * l2OpNorm (Shat'.A - Shat.A)) / βhat ^ 2 := by
      have hcont_lhs : Continuous fun Shat' : BqoRealization r m p ↦ l2OpNorm Shat'.Nmat ^ 2 := by
        have hNmat : Continuous fun Shat' : BqoRealization r m p ↦ Shat'.Nmat := by
          refine continuous_pi fun i ↦ continuous_pi fun kj ↦ ?_
          change Continuous fun Shat' : BqoRealization r m p ↦ Shat'.N kj.1 i kj.2
          exact (continuous_apply kj.2).comp
            ((continuous_apply i).comp ((continuous_apply kj.1).comp continuous_bqo_N))
        exact (continuous_l2OpNorm_pi.comp hNmat).pow 2
      have hcont_rhs : Continuous fun Shat' : BqoRealization r m p ↦
          2 * (αhat - βhat * l2OpNorm (Shat'.A - Shat.A)) / βhat ^ 2 :=
        (continuous_const.mul (continuous_const.sub (continuous_const.mul
          (continuous_l2OpNorm_pi.comp (continuous_bqo_A.sub continuous_const))))).div_const _
      have h0' : l2OpNorm Shat.Nmat ^ 2 <
          2 * (αhat - βhat * l2OpNorm (Shat.A - Shat.A)) / βhat ^ 2 := by simpa using hNhat
      exact (isOpen_lt hcont_lhs hcont_rhs).mem_nhds h0'
    let C₀ : ℝ := (S.C * reachGramian S * S.Cᵀ).trace +
      ∑ j : p, (reachGramian S * S.M j * reachGramian S * S.M j).trace
    have hev_eq : ∀ᶠ Shat' : BqoRealization r m p in 𝓝 Shat,
        h2NormSq (S.err Shat') = C₀ + h2RedTraceObj S Shat' := by
      filter_upwards [hev_A, hev_N'] with Shat' hA' hN'
      have hδ : βhat * l2OpNorm (Shat'.A - Shat.A) < αhat := by linarith [hAhat.alpha_pos]
      exact h2NormSq_err_eq_const_add_h2RedTraceObj hA (hAhat.perturbation hδ) hM hN hN'
    have hmin_shift : IsLocalMin (fun Shat' : BqoRealization r m p ↦
        C₀ + h2RedTraceObj S Shat') Shat :=
      hmin.congr hev_eq
    rw [IsLocalMin, IsMinFilter] at hmin_shift ⊢
    filter_upwards [hmin_shift] with Shat' hle
    linarith
  exact h2OptimalityConditions_of_isLocalMin_traceObj hM hMhat huP huX huΨ huPi hmin_obj

end OptimalityTheorems

end Papers.arxiv_2607_19507
