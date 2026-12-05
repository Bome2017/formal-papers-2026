module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08745.BuresChi2
public import Papers.arxiv_2609_08745.Concentration
public import Papers.arxiv_2609_08745.DegenerateVariance
public import Papers.arxiv_2609_08745.PolyExamples
public import Papers.arxiv_2609_08745.Symmetrization
public import Papers.arxiv_2609_08745.TreePruning

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compiled-Source Discrepancy Counterexamples and Intended-Domain Witnesses

This module formalizes concrete counterexamples on genuine quantum-state and operator carriers for
each genuine mathematical discrepancy in `main.tex`
(`arXiv:2609.08745v1`) under standard Lean axioms, together with a concrete non-degenerate `2 × 2`
intended-domain witness simultaneously satisfying the hypothesis bundles of the paper's main
theorems:

1. **Equation `\eqref{eq:mono_kernel_cons}`** (`monoLiteralKernel`): omitting the adjoint `†` on
   the right cyclic permutation `P_{γ_m}` yields a non-Hermitian `3`-copy operator for degree
   `m = 3` on `Fin 2` even when `B` is Hermitian and `f_B(ρ) = Tr[B ρ^3]` is real-valued on all
   density matrices, whereas `monoHermKernel` is self-adjoint.
2. **Theorem `\ref{thm:variance_spectral_bound}` proof formulas**: in the explicit `2 × 2` family
   `(buresExRho n, buresExSigma n)`, `buresExRho 2` has negative determinant and is neither
   positive semidefinite nor a density matrix; for all `n ≥ 3`, the off-diagonal entry of
   `Ω_{σ_n}(ρ_n)` is `2 / n` rather than `1 / n`, and `χ²_B(ρ_n ‖ σ_n) → 0` rather than `1`.
3. **Lemma `\ref{lem:comb_pen_bound}` at `s = 0`**: for the 2-copy purity kernel `swapMatrix` on
   `Fin 2`, `s = 0` belongs to `[0, 1 / (2 e k^2 ‖O_k^{sym}‖_∞))` while both sides equal `0`,
   refuting strict `<` at the left endpoint.
4. **Corollary `\ref{cor:degenerate_variance}` for mixed-degree polynomials**: for squared
   Hilbert-Schmidt distance `hsDistSqPoly` at `ρ = σ = diag(1/3, 2/3)`, `∇f(ρ) = 0` and
   `∇²f(ρ) = 2 SWAP` is non-scalar, yet `(1/2) Var(∇²f(ρ)) = 112/81` differs from the actual
   leading asymptotic coefficient `104/81`.
5. **Intended-domain joint-satisfiability witness**: `witnessState = diag(1/3, 2/3)` and
   `purityPoly (Fin 2)` jointly satisfy all standing regularity and non-degeneracy hypotheses.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2609_08745

section MonoLiteralKernelCounterexample

/-! ### 1. Equation `(4)`: Missing Adjoint on `P_{γ_m}` -/

/-- Literal monomial operator `(P_{γ_{m+1}} (B ⊗ I^{⊗ m}) + (B ⊗ I^{⊗ m}) P_{γ_{m+1}}) / 2`
written in Equation `(4)` (`\label{eq:mono_kernel_cons}`, `main.tex` line 457), omitting the
conjugate transpose on the second `P_{γ_{m+1}}` factor. -/
def monoLiteralKernel {d : Type*} [Fintype d] [DecidableEq d] (m : ℕ) (B : Matrix d d ℂ) :
    Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ :=
  (1 / 2 : ℂ) •
    (permMatrix (d := d) (backwardCycle (m + 1)) * Matrix.subsystemLift 0 B +
      Matrix.subsystemLift 0 B * permMatrix (d := d) (backwardCycle (m + 1)))

theorem monoLiteralKernel_def {d : Type*} [Fintype d] [DecidableEq d] (m : ℕ)
    (B : Matrix d d ℂ) :
    monoLiteralKernel m B =
      (1 / 2 : ℂ) •
        (permMatrix (d := d) (backwardCycle (m + 1)) * Matrix.subsystemLift 0 B +
          Matrix.subsystemLift 0 B * permMatrix (d := d) (backwardCycle (m + 1))) := by
  rfl

/-- At `m + 1 = 2` (`m = 1`), `backwardCycle 2 = Equiv.swap 0 1` is an involution, so
`monoLiteralKernel 1 B` coincides with `monoHermKernel 1 B` and is Hermitian for Hermitian `B`. -/
theorem monoLiteralKernel_one_eq_monoHermKernel {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix d d ℂ) :
    monoLiteralKernel 1 B = monoHermKernel 1 B := by
  have hm : monoHermKernel 1 B =
      (1 / 2 : ℂ) •
        (permMatrix (d := d) (backwardCycle 2) * Matrix.subsystemLift 0 B +
          Matrix.subsystemLift 0 B * (permMatrix (d := d) (backwardCycle 2))ᴴ) := rfl
  rw [monoLiteralKernel_def, hm, ← swapMatrix_eq_permMatrix_backwardCycle,
    swapMatrix_conjTranspose]

/-- Concrete non-scalar Hermitian observable `diag(1, 2)` on `Fin 2` for testing Equation `(4)`. -/
def errataMonoObs : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), (2 : ℂ)]

theorem errataMonoObs_def :
    errataMonoObs = Matrix.diagonal ![(1 : ℂ), (2 : ℂ)] := by
  rfl

theorem isHermitian_errataMonoObs : errataMonoObs.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errataMonoObs_def]

theorem not_exists_smul_one_errataMonoObs :
    ¬ ∃ c : ℂ, errataMonoObs = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨c, hc⟩
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  simp only [errataMonoObs_def, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
  norm_num [← h00] at h11

/-- For `B = 1`, `f_B(ρ) = Tr[1 · ρ^3]` has zero imaginary part on every density matrix `ρ`. -/
theorem trace_one_mul_pow_three_im_eq_zero {d : Type*} [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    ((1 : Matrix d d ℂ) * ρ ^ 3).trace.im = 0 := by
  rw [Matrix.one_mul]
  have hHerm : (ρ ^ 3).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hρ.isHermitian.eq]
  exact Complex.conj_eq_iff_im.mp (by
    change star (ρ ^ 3).trace = (ρ ^ 3).trace
    rw [← Matrix.trace_conjTranspose, hHerm.eq])

/-- For `B = errataMonoObs = diag(1, 2)`, `f_B(ρ) = Tr[B ρ^3]` is real-valued on every density
matrix `ρ`, because `ρ` is positive semidefinite (so `ρ^3` is Hermitian) and `B` is Hermitian. -/
theorem trace_errataMonoObs_mul_pow_three_im_eq_zero {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    (errataMonoObs * ρ ^ 3).trace.im = 0 := by
  have hρ3 : (ρ ^ 3).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hρ.isHermitian.eq]
  refine Complex.conj_eq_iff_im.mp ?_
  change star (errataMonoObs * ρ ^ 3).trace = (errataMonoObs * ρ ^ 3).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ3.eq,
    isHermitian_errataMonoObs.eq, Matrix.trace_mul_comm]

private lemma monoLiteralKernel_two_one_eq_permMatrix :
    monoLiteralKernel 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      permMatrix (d := Fin 2) (backwardCycle 3) := by
  have h1 : Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) (0 : Fin 3)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [subsystemLift_zero_eq_piKronecker]
    have hfn : (Fin.cases (motive := fun _ ↦ Matrix (Fin 2) (Fin 2) ℂ) 1 fun _ ↦ 1) =
        fun _ : Fin 3 ↦ 1 := by
      funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hfn, Matrix.piKronecker_one]
  rw [monoLiteralKernel_def, h1, Matrix.mul_one, Matrix.one_mul, ← two_smul ℂ, smul_smul]
  norm_num

/-- **Disproof of Hermiticity in Equation `(4)` for `B = 1`,
`m = 3`**: although `(1 : Matrix (Fin 2) (Fin 2) ℂ)` is Hermitian and `Tr[1 · ρ^3]` is real-valued
on all density matrices, `monoLiteralKernel 2 1` is not Hermitian, whereas `monoHermKernel 2 1`
is Hermitian. -/
theorem not_isHermitian_monoLiteralKernel_two_one :
    ¬ (monoLiteralKernel 2 (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
  intro hH
  rw [monoLiteralKernel_two_one_eq_permMatrix] at hH
  let u : Fin 3 → Fin 2 := ![1, 0, 0]
  let v : Fin 3 → Fin 2 := ![0, 1, 0]
  have huv : u ∘ ⇑(backwardCycle 3) = v := by
    funext i; fin_cases i <;> decide
  have hvu : v ∘ ⇑(backwardCycle 3) ≠ u := by
    intro h
    have h0 := congrFun h 0
    revert h0; decide
  have hentry := congrFun (congrFun hH.eq u) v
  simp only [Matrix.conjTranspose_apply, permMatrix_apply, huv, hvu, ↓reduceIte, star_zero]
    at hentry
  exact zero_ne_one hentry

theorem isHermitian_monoHermKernel_two_one :
    (monoHermKernel 2 (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian :=
  IsHermitian.monoHermKernel Matrix.isHermitian_one

/-- **Disproof of Hermiticity in Equation `(4)` for non-scalar
Hermitian `B = diag(1, 2)`, `m = 3`**: `monoLiteralKernel 2 errataMonoObs` is not Hermitian,
whereas `monoHermKernel 2 errataMonoObs` is Hermitian. -/
theorem not_isHermitian_monoLiteralKernel_two_errataMonoObs :
    ¬ (monoLiteralKernel 2 errataMonoObs).IsHermitian := by
  intro hH
  let u : Fin 3 → Fin 2 := ![1, 0, 0]
  let v : Fin 3 → Fin 2 := ![0, 1, 0]
  have hdiag (w z : Fin 3 → Fin 2) :
      Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) (0 : Fin 3) errataMonoObs w z =
        if w = z then errataMonoObs (w 0) (w 0) else 0 := by
    rw [Matrix.subsystemLift_apply]
    by_cases hwz : w = z
    · subst hwz
      simp
    · have hcase : ¬ (∀ j : Fin 3, j ≠ 0 → w j = z j) ∨ w 0 ≠ z 0 := by
        by_contra hnot
        push Not at hnot
        apply hwz
        funext j
        by_cases hj : j = 0
        · subst hj; exact hnot.2
        · exact hnot.1 j hj
      rcases hcase with h1 | h0
      · simp [hwz, h1]
      · simp [hwz, errataMonoObs_def, Matrix.diagonal_apply_ne _ h0]
  have huv_perm : u ∘ ⇑(backwardCycle 3) = v := by
    funext i; fin_cases i <;> decide
  have hvu_perm : v ∘ ⇑(backwardCycle 3) ≠ u := by
    intro h
    have h0 := congrFun h 0
    revert h0; decide
  have hfwd : monoLiteralKernel 2 errataMonoObs u v = (3 / 2 : ℂ) := by
    rw [monoLiteralKernel_def, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    simp_rw [permMatrix_apply, hdiag]
    rw [Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw]) (by simp),
      Finset.sum_eq_single u (fun w _ hw ↦ by simp [Ne.symm hw]) (by simp)]
    simp only [huv_perm, ↓reduceIte, u, v, errataMonoObs_def, Matrix.cons_val_zero,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, smul_eq_mul]
    norm_num
  have hbwd : monoLiteralKernel 2 errataMonoObs v u = 0 := by
    rw [monoLiteralKernel_def, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    simp_rw [permMatrix_apply, hdiag]
    rw [Finset.sum_eq_single u (fun w _ hw ↦ by simp [hw]) (by simp),
      Finset.sum_eq_single v (fun w _ hw ↦ by simp [Ne.symm hw]) (by simp)]
    simp [hvu_perm]
  have hentry := congrFun (congrFun hH.eq u) v
  rw [Matrix.conjTranspose_apply, hbwd, star_zero, hfwd] at hentry
  norm_num at hentry

theorem isHermitian_monoHermKernel_two_errataMonoObs :
    (monoHermKernel 2 errataMonoObs).IsHermitian :=
  IsHermitian.monoHermKernel isHermitian_errataMonoObs

end MonoLiteralKernelCounterexample

section BuresProofFormulasCounterexample

/-! ### 2. Theorem 1 Proof Construction (`\label{thm:variance_spectral_bound}`, lines 1283–1293) -/

private lemma two_rpow_neg_two_thirds_ne_inv_two :
    (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≠ 2⁻¹ := by
  intro h
  have hcube : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = (2 : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hval : (2 : ℝ) ^ (-2 : ℝ) = (1 / 4 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
    norm_num
  rw [h] at hcube
  norm_num [hval] at hcube

private lemma two_rpow_neg_two_thirds_lt_one :
    (2 : ℝ) ^ (-(2 / 3 : ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by norm_num)

private lemma buresExRho_two_00 :
    buresExRho 2 0 0 = ((1 - ((2 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := rfl

private lemma buresExRho_two_01 :
    buresExRho 2 0 1 = (((2 : ℕ) : ℝ)⁻¹ : ℂ) := rfl

private lemma buresExRho_two_10 :
    buresExRho 2 1 0 = (((2 : ℕ) : ℝ)⁻¹ : ℂ) := rfl

private lemma buresExRho_two_11 :
    buresExRho 2 1 1 = ((((2 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := rfl

/-- At `n = 2`, the `2 × 2` matrix `buresExRho 2` in Theorem 1's proof (`main.tex` line 1284) has
strictly negative determinant `2^{-2/3} (1 - 2^{-2/3}) - 1/4 = -(2^{-2/3} - 1/2)^2 < 0`. -/
theorem det_buresExRho_two_re_lt_zero :
    RCLike.re (buresExRho 2).det < 0 := by
  let t : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have ht_ne : t - 2⁻¹ ≠ 0 := sub_ne_zero.mpr two_rpow_neg_two_thirds_ne_inv_two
  have hdet : RCLike.re (buresExRho 2).det = (1 - t) * t - (2 : ℝ)⁻¹ ^ 2 := by
    rw [Matrix.det_fin_two, buresExRho_two_00, buresExRho_two_01, buresExRho_two_10,
      buresExRho_two_11]
    simp [t]
    ring
  rw [hdet, show (1 - t) * t - (2 : ℝ)⁻¹ ^ 2 = -(t - 2⁻¹) ^ 2 by ring]
  exact neg_lt_zero.mpr (sq_pos_of_ne_zero ht_ne)

/-- **Disproof of positive semidefiniteness at `n = 2`** (`main.tex` lines 1283–1284):
`buresExRho 2` is not positive semidefinite. -/
theorem not_posSemidef_buresExRho_two : ¬ (buresExRho 2).PosSemidef := by
  intro hpsd
  let t : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have ht1 : 0 < 1 - t := sub_pos.mpr two_rpow_neg_two_thirds_lt_one
  have ht_ne : t - 2⁻¹ ≠ 0 := sub_ne_zero.mpr two_rpow_neg_two_thirds_ne_inv_two
  let v : Fin 2 → ℂ := ![((2 : ℝ)⁻¹ : ℂ), -(((1 - t : ℝ) : ℂ))]
  have hnonneg : 0 ≤ RCLike.re (star v ⬝ᵥ (buresExRho 2 *ᵥ v)) :=
    (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
  have hquad : RCLike.re (star v ⬝ᵥ (buresExRho 2 *ᵥ v)) = -(1 - t) * (t - 2⁻¹) ^ 2 := by
    simp [v, t, dotProduct, Matrix.mulVec, Fin.sum_univ_two, buresExRho_two_00,
      buresExRho_two_01, buresExRho_two_10, buresExRho_two_11]
    ring
  rw [hquad] at hnonneg
  have hneg : -(1 - t) * (t - 2⁻¹) ^ 2 < 0 := by
    have hpos : 0 < (1 - t) * (t - 2⁻¹) ^ 2 := mul_pos ht1 (sq_pos_of_ne_zero ht_ne)
    linarith
  linarith

/-- **Disproof of `buresExRho 2 ∈ D(H)`** (`main.tex` lines 1283–1284): `buresExRho 2` is not a
density matrix. -/
theorem not_isDensityMatrix_buresExRho_two : ¬ (buresExRho 2).IsDensityMatrix :=
  fun hρ ↦ not_posSemidef_buresExRho_two hρ.posSemidef

/-- **Disproof of the off-diagonal entry `1 / n` on line 1286**: for every `n ≥ 3` (where both
`buresExRho n` and `buresExSigma n` are valid density matrices and `buresExSigma n` is positive
definite), the `(0, 1)` entry of `Ω_{σ_n}(ρ_n)` equals `2 / n` and is strictly unequal to
`1 / n`. -/
theorem buresOmega_buresEx_zero_one_ne_one_div {n : ℕ} (hn : 3 ≤ n) :
    buresOmega (buresExSigma n) (buresExRho n) 0 1 ≠ 1 / (n : ℂ) := by
  rw [buresOmega_buresEx_zero_one hn]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro h
  have hmul : (2 / (n : ℂ)) * (n : ℂ) = (1 / (n : ℂ)) * (n : ℂ) := congrArg (· * (n : ℂ)) h
  rw [div_mul_cancel₀ _ hn_ne, div_mul_cancel₀ _ hn_ne] at hmul
  norm_num at hmul

/-- **Disproof of `lim_{n → ∞} χ²_B(ρ_n ‖ σ_n) = 1` on line 1293**: because line 1287 omits the
`- 1` term from `Tr[ρ Ω_σ(ρ)] - 1`, the true Bures `χ²`-divergence of
`(buresExRho n, buresExSigma n)` converges to `0` (`tendsto_buresChi2_buresEx`), so it does not
converge to `1`. -/
theorem not_tendsto_buresChi2_buresEx_one :
    ¬ Tendsto (fun n : ℕ ↦ buresChi2 (buresExRho n) (buresExSigma n)) atTop (𝓝 1) := by
  intro h1
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_buresChi2_buresEx h1
  norm_num at h01

end BuresProofFormulasCounterexample

section CombPenBoundZeroCounterexample

/-! ### 3. Lemma 11 (`\label{lem:comb_pen_bound}`, line 1840): Strict Inequality Fails at `s = 0` -/

/-- The symmetric 2-copy purity kernel `swapMatrix (Fin 2)` has strictly positive operator norm. -/
theorem l2_opNorm_swapMatrix_fin_two_pos : 0 < ‖swapMatrix (Fin 2)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hentry := congrFun (congrFun h0 (fun _ ↦ 0)) (fun _ ↦ 0)
  simp [swapMatrix_apply] at hentry

/-- **Disproof of strict inequality at `s = 0` in Lemma 11**:
for the genuine unbiased permutation-invariant Hermitian degree-2 purity kernel
`K = genericSymKernel (purityPoly (Fin 2)) = swapMatrix (Fin 2)` on `d = Fin 2`, the parameter
`s = 0` lies in the stated half-open domain `0 ≤ s < 1 / (2 e k^2 ‖K‖)`, yet both sides of the
displayed bound evaluate to `0`, refuting strict `<` at `s = 0`. -/
theorem not_auxPenaltyPsi_lt_at_zero_purityKernel :
    let K := genericSymKernel (purityPoly (Fin 2))
    let k := (purityPoly (Fin 2)).maxDeg
    let s : ℝ := 0
    K.IsHermitian ∧ IsPermInvariant K ∧
      (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix →
        qExpect (ρ.kroneckerPower (Fin k)) K = purity ρ) ∧
      0 < ‖K‖ ∧
      0 ≤ s ∧ s < 1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * ‖K‖) ∧
      ¬ (auxPenaltyPsi k ‖K‖ s <
          (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * ‖K‖ ^ 3 * s ^ 3) /
            (1 - 2 * Real.exp 1 * (k : ℝ) ^ 2 * ‖K‖ * s)) := by
  dsimp only
  have hK_eq : genericSymKernel (purityPoly (Fin 2)) = swapMatrix (Fin 2) :=
    genericSymKernel_purityPoly
  have hk_pos : (0 : ℝ) < ((purityPoly (Fin 2)).maxDeg : ℝ) := by
    change (0 : ℝ) < ((2 : ℕ) : ℝ)
    norm_num
  have hnorm_pos : 0 < ‖genericSymKernel (purityPoly (Fin 2))‖ := by
    rw [hK_eq]; exact l2_opNorm_swapMatrix_fin_two_pos
  refine ⟨isHermitian_genericSymKernel _, isPermInvariant_genericSymKernel _,
    fun ρ hρ ↦ ?_, hnorm_pos, le_rfl, div_pos one_pos (by positivity), ?_⟩
  · rw [purity_eq_evalPoly]
    exact qExpect_genericSymKernel isRealOnHermitian_purityPoly hρ.isHermitian hρ.trace
  · simp

end CombPenBoundZeroCounterexample

section IntendedDomainWitnessState

/-! ### Non-Degenerate Full-Rank Qubit State `diag(1/3, 2/3)` Shared by Sections 4 and 5 -/

/-- Concrete full-rank non-maximally-mixed qubit state `ρ = diag(1/3, 2/3)` on `Fin 2`. -/
def witnessState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 / 3 : ℂ), (2 / 3 : ℂ)]

theorem witnessState_def :
    witnessState = Matrix.diagonal ![(1 / 3 : ℂ), (2 / 3 : ℂ)] := by
  rfl

theorem isHermitian_witnessState : witnessState.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessState_def]

theorem posDef_witnessState : witnessState.PosDef := by
  rw [witnessState_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp

theorem isDensityMatrix_witnessState : witnessState.IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨posDef_witnessState.posSemidef, ?_⟩
  simp [witnessState_def]
  ring

theorem trace_witnessState_sq : (witnessState ^ 2).trace = (5 / 9 : ℂ) := by
  simp [witnessState_def, sq, Matrix.diagonal_mul_diagonal]
  ring

theorem qExpect_witnessState_self : qExpect witnessState witnessState = 5 / 9 := by
  rw [qExpect_def, ← sq, trace_witnessState_sq]
  norm_num

theorem qVar_witnessState_self : qVar witnessState witnessState = 2 / 81 := by
  rw [qVar_def, qExpect_witnessState_self, qExpect_def]
  simp [witnessState_def, sq, Matrix.diagonal_mul_diagonal]
  norm_num

theorem qVar_polyGrad_purityPoly_witnessState :
    qVar witnessState (polyGrad (purityPoly (Fin 2)) witnessState) = 8 / 81 := by
  rw [qVar_polyGrad_purityPoly, qVar_witnessState_self]
  norm_num

theorem qVar_polyGrad_purityPoly_witnessState_pos :
    0 < qVar witnessState (polyGrad (purityPoly (Fin 2)) witnessState) := by
  rw [qVar_polyGrad_purityPoly_witnessState]
  norm_num

theorem not_exists_polyGrad_purityPoly_witnessState_eq_smul_one :
    ¬ ∃ c : ℝ, polyGrad (purityPoly (Fin 2)) witnessState =
        (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨c, hc⟩
  have hvar0 : qVar witnessState (polyGrad (purityPoly (Fin 2)) witnessState) = 0 := by
    rw [hc, show (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        c • (1 : Matrix (Fin 2) (Fin 2) ℂ) by ext; simp]
    exact qVar_eq_zero_of_eq_smul_one isDensityMatrix_witnessState.trace rfl
  linarith [qVar_polyGrad_purityPoly_witnessState_pos]

theorem trace_witnessState_cube : (witnessState ^ 3).trace = (1 / 3 : ℂ) := by
  simp [witnessState_def, pow_succ, pow_zero, Matrix.diagonal_mul_diagonal]
  ring

end IntendedDomainWitnessState

section DegenerateVarianceMixedDegreeCounterexample

/-! ### 4. Corollary 10: Mixed-Degree Disproof -/

/-- Exact analytical Hessian of `hsDistSqPoly σ` at any Hermitian `ρ`:
`∇² D_HS²(ρ, σ) = 2 • SWAP`. -/
theorem polyHessian_hsDistSqPoly {d : Type*} [Fintype d] [DecidableEq d]
    {σ ρ : Matrix d d ℂ} (hσ : σ.IsHermitian) (hρ : ρ.IsHermitian) :
    polyHessian (hsDistSqPoly σ) ρ = (2 : ℂ) • swapMatrix d := by
  have hswap_perm : IsPermInvariant (swapMatrix d) := by
    rw [← genericSymKernel_purityPoly (d := d)]
    exact isPermInvariant_genericSymKernel (purityPoly d)
  have h2_herm : ((2 : ℂ) • swapMatrix d).IsHermitian := by
    change ((2 : ℝ) • swapMatrix d).IsHermitian
    exact (isHermitian_swapMatrix d).smul (IsSelfAdjoint.all 2)
  refine polyHessian_unique (isPermInvariant_polyHessian (hsDistSqPoly σ) ρ)
    (isPermInvariant_smul (2 : ℂ) hswap_perm)
    (isHermitian_polyHessian_of_isRealOnHermitian (isRealOnHermitian_hsDistSqPoly hσ) hρ)
    h2_herm fun X _ ↦ ?_
  have hd_poly := hasDerivAt2_evalPoly (hsDistSqPoly σ) ρ X
  have hfn : (fun s : ℝ ↦ (polyGrad (hsDistSqPoly σ) (ρ + (s : ℂ) • X) * X).trace) =
      fun s : ℝ ↦ ((2 : ℂ) • (ρ - σ) * X).trace +
        (s : ℂ) * (((2 : ℂ) • swapMatrix d * X.kroneckerPower (Fin 2)).trace) := by
    funext s
    have hX2 : X.kroneckerPower (Fin 2) = Matrix.piKronecker ![X, X] := by
      rw [kroneckerPower_eq_piKronecker]
      congr 1; funext i; fin_cases i <;> rfl
    have hl : (((2 : ℂ) • X) * X).trace = (2 : ℂ) * (X * X).trace := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hr : (((2 : ℂ) • swapMatrix d) * X.kroneckerPower (Fin 2)).trace =
        (2 : ℂ) * (X * X).trace := by
      rw [hX2, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, swapMatrix_mul_piKronecker_trace]
    rw [polyGrad_hsDistSqPoly, show ρ + (s : ℂ) • X - σ = (ρ - σ) + (s : ℂ) • X by abel,
      smul_add, Matrix.add_mul, Matrix.trace_add, smul_comm (2 : ℂ) (s : ℂ), Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hl, hr]
  have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hd_lin : HasDerivAt
      (fun s : ℝ ↦ ((2 : ℂ) • (ρ - σ) * X).trace +
        (s : ℂ) * (((2 : ℂ) • swapMatrix d * X.kroneckerPower (Fin 2)).trace))
      (((2 : ℂ) • swapMatrix d * X.kroneckerPower (Fin 2)).trace) 0 := by
    simpa using (hs.mul_const
      (((2 : ℂ) • swapMatrix d * X.kroneckerPower (Fin 2)).trace)).const_add
      (((2 : ℂ) • (ρ - σ) * X).trace)
  rw [hfn] at hd_poly
  exact hd_poly.unique hd_lin

/-- Homogenized second-order Hessian of `hsDistSqPoly σ` at any Hermitian `ρ`:
`polyHomHessian (hsDistSqPoly σ) ρ = 2 • genericSymKernel (hsDistSqPoly σ)`. -/
theorem polyHomHessian_hsDistSqPoly {d : Type*} [Fintype d] [DecidableEq d]
    {σ ρ : Matrix d d ℂ} (hσ : σ.IsHermitian) (hρ : ρ.IsHermitian) :
    polyHomHessian (hsDistSqPoly σ) ρ = (2 : ℂ) • genericSymKernel (hsDistSqPoly σ) := by
  have hk2 : 2 ≤ (hsDistSqPoly σ).maxDeg := le_refl 2
  have hm := polyHomHessian_eq_mul_marginalOfCard_two hk2 (isRealOnHermitian_hsDistSqPoly hσ) hρ
  have hself : marginalOfCard 2 hk2 (genericSymKernel (hsDistSqPoly σ)) ρ =
      genericSymKernel (hsDistSqPoly σ) :=
    marginalOfCard_self 2 (genericSymKernel (hsDistSqPoly σ)) ρ
  rw [hm, hself]
  change (((2 * (2 - 1) : ℕ) : ℂ) • genericSymKernel (hsDistSqPoly σ)) = _
  norm_num

/-- At `ρ = σ = witnessState`, `hsDistSqPoly witnessState` is first-order degenerate
(`∇f(ρ) = 0 = 0 • I`). -/
theorem polyGrad_hsDistSqPoly_witnessState_self :
    polyGrad (hsDistSqPoly witnessState) witnessState = 0 := by
  rw [polyGrad_hsDistSqPoly, sub_self, smul_zero]

theorem exists_polyGrad_hsDistSqPoly_witnessState_eq_smul_one :
    ∃ c₁ : ℝ, polyGrad (hsDistSqPoly witnessState) witnessState =
      (c₁ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨0, by simp [polyGrad_hsDistSqPoly_witnessState_self]⟩

/-- At `ρ = σ = witnessState`, the analytical Hessian `∇² f(ρ) = 2 • SWAP` is not a scalar
multiple of the 2-copy identity `1`. -/
theorem not_exists_polyHessian_hsDistSqPoly_witnessState_eq_smul_one :
    ¬ ∃ c₂ : ℂ, polyHessian (hsDistSqPoly witnessState) witnessState =
        c₂ • (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) := by
  rintro ⟨c₂, hc₂⟩
  rw [polyHessian_hsDistSqPoly isHermitian_witnessState isHermitian_witnessState] at hc₂
  have h00 := congrFun (congrFun hc₂ ![0, 0]) ![0, 0]
  have h01 := congrFun (congrFun hc₂ ![0, 1]) ![0, 1]
  simp only [Matrix.smul_apply, swapMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    and_self, ↓reduceIte, smul_eq_mul, mul_one, Matrix.one_apply_eq] at h00 h01
  have hne : ¬ ((1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1) := by decide
  simp only [hne, ↓reduceIte, mul_zero] at h01
  norm_num [← h01] at h00

theorem not_exists_real_polyHessian_hsDistSqPoly_witnessState_eq_smul_one :
    ¬ ∃ c₂ : ℝ, polyHessian (hsDistSqPoly witnessState) witnessState =
        (c₂ : ℂ) • (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) := by
  rintro ⟨c₂, hc₂⟩
  exact not_exists_polyHessian_hsDistSqPoly_witnessState_eq_smul_one ⟨(c₂ : ℂ), hc₂⟩

/-- Corollary 10's predicted coefficient `(1 / 2) Var_{ρ^{⊗ 2}}(∇² f(ρ))` at `ρ = σ = witnessState`
evaluates to `112 / 81`. -/
theorem half_mul_qVar_polyHessian_hsDistSqPoly_witnessState :
    (1 / 2 : ℝ) * qVar (witnessState.kroneckerPower (Fin 2))
      (polyHessian (hsDistSqPoly witnessState) witnessState) = 112 / 81 := by
  have hρ2 : (witnessState.kroneckerPower (Fin 2)).IsDensityMatrix :=
    kroneckerPower_isDensityMatrix isDensityMatrix_witnessState
  have hS_var : qVar (witnessState.kroneckerPower (Fin 2)) (swapMatrix (Fin 2)) = 56 / 81 := by
    have hE2 : qExpect (witnessState.kroneckerPower (Fin 2)) (swapMatrix (Fin 2) ^ 2) = 1 := by
      rw [sq, swapMatrix_sq, qExpect_one hρ2.trace]
    have hE1 : qExpect (witnessState.kroneckerPower (Fin 2)) (swapMatrix (Fin 2)) = 5 / 9 := by
      have hpur := qExpect_genericSymKernel (P := purityPoly (Fin 2))
        isRealOnHermitian_purityPoly isHermitian_witnessState isDensityMatrix_witnessState.trace
      rw [genericSymKernel_purityPoly, evalPoly_purityPoly, trace_witnessState_sq] at hpur
      exact hpur.trans (by norm_num)
    rw [qVar_def, hE2, hE1]
    norm_num
  rw [polyHessian_hsDistSqPoly isHermitian_witnessState isHermitian_witnessState,
    show (2 : ℂ) • swapMatrix (Fin 2) = (2 : ℝ) • swapMatrix (Fin 2) from rfl,
    qVar_smul_real, hS_var]
  norm_num

private lemma qVar_genericSymKernel_hsDistSqPoly_witnessState :
    qVar (witnessState.kroneckerPower (Fin 2))
      (genericSymKernel (hsDistSqPoly witnessState) :
        Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) = 52 / 81 := by
  let S : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := swapMatrix (Fin 2)
  let L : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
    Matrix.piKronecker ![witnessState, 1] + Matrix.piKronecker ![1, witnessState]
  have hρ_tr : witnessState.trace = 1 := isDensityMatrix_witnessState.trace
  have hρ2_tr : (witnessState.kroneckerPower (Fin 2)).trace = 1 :=
    (kroneckerPower_isDensityMatrix isDensityMatrix_witnessState).trace
  have hρ_kron : witnessState.kroneckerPower (Fin 2) =
      Matrix.piKronecker ![witnessState, witnessState] := by
    rw [kroneckerPower_eq_piKronecker]
    congr 1; funext i; fin_cases i <;> rfl
  have hK : (genericSymKernel (hsDistSqPoly witnessState) :
        Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) =
      (S - L) + (5 / 9 : ℝ) • (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) := by
    rw [genericSymKernel_hsDistSqPoly isHermitian_witnessState, trace_witnessState_sq]
    ext u v
    simp only [S, L, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
    push_cast
    ring
  rw [hK, qVar_add_smul_one hρ2_tr]
  have hcomm : S * L = L * S := by
    dsimp only [S, L]
    rw [Matrix.mul_add, Matrix.add_mul, swapMatrix_mul_piKronecker_eq,
      swapMatrix_mul_piKronecker_eq, add_comm]
  have hSL_sq : (S - L) ^ 2 = 1 - (2 : ℂ) • (S * L) + L ^ 2 := by
    rw [sq, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ← hcomm,
      show S * S = 1 from swapMatrix_sq, two_smul]
    abel
  have hL_sq : L ^ 2 =
      Matrix.piKronecker ![witnessState ^ 2, 1] +
        (2 : ℂ) • Matrix.piKronecker ![witnessState, witnessState] +
        Matrix.piKronecker ![1, witnessState ^ 2] := by
    dsimp only [L]
    rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.piKronecker_mul,
      Matrix.piKronecker_mul, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    have hp11 : (fun i : Fin 2 ↦ ![witnessState, 1] i * ![witnessState, 1] i) =
        ![witnessState ^ 2, 1] := by funext i; fin_cases i <;> simp [sq]
    have hp12 : (fun i : Fin 2 ↦ ![witnessState, 1] i * ![1, witnessState] i) =
        ![witnessState, witnessState] := by funext i; fin_cases i <;> simp
    have hp21 : (fun i : Fin 2 ↦ ![1, witnessState] i * ![witnessState, 1] i) =
        ![witnessState, witnessState] := by funext i; fin_cases i <;> simp
    have hp22 : (fun i : Fin 2 ↦ ![1, witnessState] i * ![1, witnessState] i) =
        ![1, witnessState ^ 2] := by funext i; fin_cases i <;> simp [sq]
    rw [hp11, hp12, hp21, hp22, two_smul]
    abel
  have htr_S : (S * Matrix.piKronecker ![witnessState, witnessState]).trace = (5 / 9 : ℂ) := by
    rw [swapMatrix_mul_piKronecker_trace, ← sq, trace_witnessState_sq]
  have htr_p1 : (Matrix.piKronecker ![witnessState, 1] *
      Matrix.piKronecker ![witnessState, witnessState]).trace = (5 / 9 : ℂ) := by
    rw [Matrix.piKronecker_mul, Matrix.trace_piKronecker, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_mul, ← sq,
      trace_witnessState_sq, hρ_tr, mul_one]
  have htr_p2 : (Matrix.piKronecker ![1, witnessState] *
      Matrix.piKronecker ![witnessState, witnessState]).trace = (5 / 9 : ℂ) := by
    rw [Matrix.piKronecker_mul, Matrix.trace_piKronecker, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← sq, trace_witnessState_sq, hρ_tr,
      one_mul]
  have htr_SL : (S * L * Matrix.piKronecker ![witnessState, witnessState]).trace =
      (2 / 3 : ℂ) := by
    dsimp only [L]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc S, Matrix.mul_assoc S,
      Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    have hm1 : (fun i : Fin 2 ↦ ![witnessState, 1] i * ![witnessState, witnessState] i) =
        ![witnessState ^ 2, witnessState] := by funext i; fin_cases i <;> simp [sq]
    have hm2 : (fun i : Fin 2 ↦ ![1, witnessState] i * ![witnessState, witnessState] i) =
        ![witnessState, witnessState ^ 2] := by funext i; fin_cases i <;> simp [sq]
    rw [hm1, hm2, swapMatrix_mul_piKronecker_trace, swapMatrix_mul_piKronecker_trace,
      show witnessState ^ 2 * witnessState = witnessState ^ 3 by rw [← pow_succ],
      show witnessState * witnessState ^ 2 = witnessState ^ 3 by rw [← pow_succ'],
      trace_witnessState_cube]
    norm_num
  have htr_L2 : (L ^ 2 * Matrix.piKronecker ![witnessState, witnessState]).trace =
      (104 / 81 : ℂ) := by
    rw [hL_sq, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.piKronecker_mul,
      Matrix.piKronecker_mul, Matrix.piKronecker_mul, Matrix.trace_piKronecker,
      Matrix.trace_piKronecker, Matrix.trace_piKronecker, Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_mul]
    rw [show witnessState ^ 2 * witnessState = witnessState ^ 3 by rw [← pow_succ],
      ← sq witnessState, trace_witnessState_cube, trace_witnessState_sq, hρ_tr]
    norm_num
  have hE1 : qExpect (witnessState.kroneckerPower (Fin 2)) (S - L) = -5 / 9 := by
    rw [qExpect_sub, qExpect_def, qExpect_def, hρ_kron]
    dsimp only [L]
    rw [Matrix.add_mul, Matrix.trace_add, htr_S, htr_p1, htr_p2]
    norm_num
  have hE2 : qExpect (witnessState.kroneckerPower (Fin 2)) ((S - L) ^ 2) = 77 / 81 := by
    rw [hSL_sq, qExpect_add, qExpect_sub, qExpect_one hρ2_tr,
      show (2 : ℂ) • (S * L) = (2 : ℝ) • (S * L) from rfl, qExpect_smul_real, qExpect_def,
      qExpect_def, hρ_kron, htr_SL, htr_L2]
    norm_num
  rw [qVar_def, hE2, hE1]
  norm_num

/-- Actual leading `O(1/n^2)` variance coefficient `(1 / 2) Var_{ρ^{⊗ 2}}(polyHomHessian P ρ)` for
`hsDistSqPoly witnessState` at `witnessState`: equals `104 / 81` (`≠ 112 / 81`). -/
theorem half_mul_qVar_polyHomHessian_hsDistSqPoly_witnessState :
    (1 / 2 : ℝ) * qVar (witnessState.kroneckerPower (Fin 2))
      (polyHomHessian (hsDistSqPoly witnessState) witnessState) = 104 / 81 := by
  let K₂ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
    genericSymKernel (hsDistSqPoly witnessState)
  have hH : polyHomHessian (hsDistSqPoly witnessState) witnessState = (2 : ℝ) • K₂ :=
    polyHomHessian_hsDistSqPoly isHermitian_witnessState isHermitian_witnessState
  rw [hH, qVar_smul_real, qVar_genericSymKernel_hsDistSqPoly_witnessState]
  norm_num

/-- **Exact `n^2`-scaled variance limit for `hsDistSqPoly witnessState` at `witnessState`**:
`lim_{n → ∞} n^2 Var_{ρ^{⊗ n}}(uStat n K) = 104 / 81`. -/
theorem tendsto_sq_mul_qVar_uStat_hsDistSqPoly_witnessState :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 *
        qVar (witnessState.kroneckerPower (Fin n))
          (uStat n (genericSymKernel (hsDistSqPoly witnessState))))
      atTop (𝓝 (104 / 81 : ℝ)) := by
  let P := hsDistSqPoly witnessState
  let K := genericSymKernel P
  have hk2 : 2 ≤ P.maxDeg := le_refl 2
  have hP : P.IsRealOnHermitian := isRealOnHermitian_hsDistSqPoly isHermitian_witnessState
  obtain ⟨C, hC, hbound⟩ := qVar_permInvariant_degenerate_second_order_hom hk2 hP
    isDensityMatrix_witnessState exists_polyGrad_hsDistSqPoly_witnessState_eq_smul_one
  rw [← half_mul_qVar_polyHomHessian_hsDistSqPoly_witnessState]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim0 : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim0) ε hε
  refine ⟨max N 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hO_unb : ∀ σ : Matrix (Fin 2) (Fin 2) ℂ, σ.IsDensityMatrix →
      qExpect (σ.kroneckerPower (Fin n)) (uStat n K) = RCLike.re (evalPoly P σ) := by
    intro σ hσ
    have hdeg_le : P.maxDeg ≤ n := hn2
    rw [qExpect_uStat hdeg_le hσ.trace]
    exact qExpect_genericSymKernel hP hσ.isHermitian hσ.trace
  have hstep := hbound n hn2 (uStat n K) (isHermitian_uStat (isHermitian_genericSymKernel P))
    (isPermInvariant_uStat (isPermInvariant_genericSymKernel P)) hO_unb
  have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg (n : ℝ))
  let a := qVar (witnessState.kroneckerPower (Fin n)) (uStat n K)
  let b := qVar (witnessState.kroneckerPower (Fin 2)) (polyHomHessian P witnessState)
  have hlhs : (n : ℝ) ^ 2 * |a - 1 / (2 * (n : ℝ) ^ 2) * b| =
      |(n : ℝ) ^ 2 * a - (1 / 2 : ℝ) * b| := by
    calc (n : ℝ) ^ 2 * |a - 1 / (2 * (n : ℝ) ^ 2) * b|
        = |(n : ℝ) ^ 2| * |a - 1 / (2 * (n : ℝ) ^ 2) * b| := by
            rw [abs_of_nonneg (sq_nonneg (n : ℝ))]
      _ = |(n : ℝ) ^ 2 * (a - 1 / (2 * (n : ℝ) ^ 2) * b)| := (abs_mul _ _).symm
      _ = |(n : ℝ) ^ 2 * a - (1 / 2 : ℝ) * b| := by
            congr 1; field_simp [hn_pos.ne']
  have hrhs : (n : ℝ) ^ 2 * (C / (n : ℝ) ^ 3) = C / (n : ℝ) := by
    field_simp [hn_pos.ne']
  change (n : ℝ) ^ 2 * |a - 1 / (2 * (n : ℝ) ^ 2) * b| ≤ (n : ℝ) ^ 2 * (C / (n : ℝ) ^ 3)
    at hmul
  rw [hlhs, hrhs] at hmul
  have hCn_lt : C / (n : ℝ) < ε := by
    have hd := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC hn_pos.le)] at hd
    exact hd
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hmul hCn_lt

/-- **Counterexample to Literal Corollary 10 (`\label{cor:degenerate_variance}`, lines 2139–2144)
for Mixed-Degree Polynomials**: on `d = Fin 2` at `ρ = σ = witnessState = diag(1/3, 2/3)`,
`P = hsDistSqPoly witnessState` satisfies every hypothesis of Corollary 10 (`ρ` full-rank density
matrix, `P` real on Hermitian matrices, `uStat n K` Hermitian, permutation-invariant, and
unbiased, `∇f(ρ) = 0 = 0 • I`, and `∇²f(ρ) ≠ c₂ I^{⊗ 2}`), yet `n^2 Var_{ρ^{⊗ n}}(uStat n K)`
does NOT converge to `(1 / 2) Var_{ρ^{⊗ 2}}(∇²f(ρ))`, and no constant `C` can bound
`|Var_{ρ^{⊗ n}}(uStat n K) - (1 / (2 n^2)) Var_{ρ^{⊗ 2}}(∇²f(ρ))| ≤ C / n^3` for all `n ≥ 2`. -/
theorem not_tendsto_sq_mul_qVar_uStat_polyHessian_hsDistSqPoly :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 *
        qVar (witnessState.kroneckerPower (Fin n))
          (uStat n (genericSymKernel (hsDistSqPoly witnessState))))
      atTop
      (𝓝 ((1 / 2 : ℝ) * qVar (witnessState.kroneckerPower (Fin 2))
        (polyHessian (hsDistSqPoly witnessState) witnessState))) := by
  rw [half_mul_qVar_polyHessian_hsDistSqPoly_witnessState]
  intro h112
  have hneq : (104 / 81 : ℝ) = 112 / 81 :=
    tendsto_nhds_unique tendsto_sq_mul_qVar_uStat_hsDistSqPoly_witnessState h112
  norm_num at hneq

theorem not_exists_O_inv_cube_polyHessian_hsDistSqPoly :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
        |qVar (witnessState.kroneckerPower (Fin n))
            (uStat n (genericSymKernel (hsDistSqPoly witnessState))) -
          (1 / (2 * (n : ℝ) ^ 2)) * qVar (witnessState.kroneckerPower (Fin 2))
            (polyHessian (hsDistSqPoly witnessState) witnessState)| ≤ C / (n : ℝ) ^ 3 := by
  rintro ⟨C, hC⟩
  apply not_tendsto_sq_mul_qVar_uStat_polyHessian_hsDistSqPoly
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim0 : Tendsto (fun n : ℕ ↦ |C| / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat |C|
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim0) ε hε
  refine ⟨max N 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hstep := (hC n hn2).trans
    (div_le_div_of_nonneg_right (le_abs_self C) (pow_nonneg hn_pos.le 3))
  have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg (n : ℝ))
  let a := qVar (witnessState.kroneckerPower (Fin n))
    (uStat n (genericSymKernel (hsDistSqPoly witnessState)))
  let b := qVar (witnessState.kroneckerPower (Fin 2))
    (polyHessian (hsDistSqPoly witnessState) witnessState)
  have hlhs : (n : ℝ) ^ 2 * |a - (1 / (2 * (n : ℝ) ^ 2)) * b| =
      |(n : ℝ) ^ 2 * a - (1 / 2 : ℝ) * b| := by
    calc (n : ℝ) ^ 2 * |a - (1 / (2 * (n : ℝ) ^ 2)) * b|
        = |(n : ℝ) ^ 2| * |a - (1 / (2 * (n : ℝ) ^ 2)) * b| := by
            rw [abs_of_nonneg (sq_nonneg (n : ℝ))]
      _ = |(n : ℝ) ^ 2 * (a - (1 / (2 * (n : ℝ) ^ 2)) * b)| := (abs_mul _ _).symm
      _ = |(n : ℝ) ^ 2 * a - (1 / 2 : ℝ) * b| := by
            congr 1; field_simp [hn_pos.ne']
  have hrhs : (n : ℝ) ^ 2 * (|C| / (n : ℝ) ^ 3) = |C| / (n : ℝ) := by
    field_simp [hn_pos.ne']
  change (n : ℝ) ^ 2 * |a - (1 / (2 * (n : ℝ) ^ 2)) * b| ≤ (n : ℝ) ^ 2 * (|C| / (n : ℝ) ^ 3)
    at hmul
  rw [hlhs, hrhs] at hmul
  have hd := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg C) hn_pos.le)] at hd
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hmul hd

end DegenerateVarianceMixedDegreeCounterexample

section IntendedDomainJointSatisfiability

/-! ### 5. Concrete Non-Degenerate `2 × 2` Intended-Domain Joint-Satisfiability Witness -/

/-- **Intended-Domain Joint-Satisfiability Witness**: the concrete non-degenerate qubit state
`ρ = witnessState = diag(1/3, 2/3)` and degree-2 polynomial `P = purityPoly (Fin 2)` on `d = Fin 2`
simultaneously satisfy every hypothesis of the paper's Cramér-Rao (`CramerRao`), asymptotic
efficiency (`Hoeffding` / `DegenerateVariance`), and finite-sample concentration / Bernstein
(`TreePruning` / `Concentration`) theorem bundles, yielding:
1. `ρ.IsDensityMatrix` and `ρ.PosDef`,
2. `P.IsRealOnHermitian`,
3. `¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1` and `qVar ρ (polyGrad P ρ) = 8 / 81 > 0`,
4. `0 < ‖genericSymKernel P‖`,
5. an open parameter ball around `localParamBase P ρ` of full-rank density states with linearly
   independent `(d² - 1)`-dimensional tangent vectors and `⟨L_1, L_1⟩_ρ⁻¹ = 8 / 81`,
6. asymptotic Cramér-Rao efficiency `lim_{n → ∞} n Var_{ρ^{⊗ n}}(uStat n K) = 8 / 81`, and
7. concrete non-vacuous MGF and Bernstein concentration inequalities for all `n ≥ 2`. -/
theorem intendedDomain_purity_joint_satisfiability :
    let ρ := witnessState
    let P := purityPoly (Fin 2)
    let K := genericSymKernel P
    ρ.IsDensityMatrix ∧
      ρ.PosDef ∧
      P.IsRealOnHermitian ∧
      (¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) ∧
      qVar ρ (polyGrad P ρ) = 8 / 81 ∧
      0 < qVar ρ (polyGrad P ρ) ∧
      0 < ‖K‖ ∧
      (∃ ε : ℝ, 0 < ε ∧
        ∀ θ : Option (Fin (Fintype.card (Fin 2) ^ 2 - 2)) → ℝ,
          (∀ k, |θ k - localParamBase P ρ k| < ε) →
            (localParamState P ρ
              (nuisanceVecs isRealOnHermitian_purityPoly posDef_witnessState
                isDensityMatrix_witnessState
                not_exists_polyGrad_purityPoly_witnessState_eq_smul_one) θ).PosDef ∧
            (localParamState P ρ
              (nuisanceVecs isRealOnHermitian_purityPoly posDef_witnessState
                isDensityMatrix_witnessState
                not_exists_polyGrad_purityPoly_witnessState_eq_smul_one) θ).IsDensityMatrix) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (uStat n K))
        atTop (𝓝 (8 / 81 : ℝ)) ∧
      (∀ (n : ℕ), 2 ≤ n → ∀ ε : ℝ, 0 < ε →
        let Vn := qVar (ρ.kroneckerPower (Fin n)) (uStat n K)
        let A := 8 * Real.exp 1 ^ 3 * (2 : ℝ) ^ 4 * ‖K‖ ^ 3
        let B := 2 * Real.exp 1 * (2 : ℝ) ^ 2 * ‖K‖
        let sStar := bernsteinTestParam n Vn A B ε
        ε ^ 2 / (2 * (n : ℝ) * Vn + 4 * Real.sqrt (A * ε) + 4 * B * ε) ≤
          sStar * ε - ((n : ℝ) * Vn / 2) * sStar ^ 2 - auxPenaltyPsi 2 ‖K‖ sStar) := by
  dsimp only
  have hnorm_pos : 0 < ‖genericSymKernel (purityPoly (Fin 2))‖ := by
    rw [genericSymKernel_purityPoly]
    exact l2_opNorm_swapMatrix_fin_two_pos
  have hball := exists_ball_posDef_isDensityMatrix_localParamState isRealOnHermitian_purityPoly
    posDef_witnessState isDensityMatrix_witnessState
    (nuisanceVecs_mem isRealOnHermitian_purityPoly posDef_witnessState isDensityMatrix_witnessState
      not_exists_polyGrad_purityPoly_witnessState_eq_smul_one)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      qVar (witnessState.kroneckerPower (Fin n))
        (uStat n (genericSymKernel (purityPoly (Fin 2))))) atTop (𝓝 (8 / 81 : ℝ)) := by
    rw [← qVar_polyGrad_purityPoly_witnessState]
    refine tendsto_mul_qVar_permInvariant_eq_qVar_polyGrad (m := 1) rfl isRealOnHermitian_purityPoly
      isDensityMatrix_witnessState
      (fun n ↦ uStat n (genericSymKernel (purityPoly (Fin 2))))
      (fun n _ ↦ isHermitian_uStat (isHermitian_genericSymKernel _))
      (fun n _ ↦ isPermInvariant_uStat (isPermInvariant_genericSymKernel _))
      fun n hn σ hσ ↦ ?_
    have hdeg_le : (purityPoly (Fin 2)).maxDeg ≤ n := hn
    rw [qExpect_uStat hdeg_le hσ.trace]
    exact qExpect_genericSymKernel isRealOnHermitian_purityPoly hσ.isHermitian hσ.trace
  refine ⟨isDensityMatrix_witnessState, posDef_witnessState, isRealOnHermitian_purityPoly,
    not_exists_polyGrad_purityPoly_witnessState_eq_smul_one,
    qVar_polyGrad_purityPoly_witnessState, qVar_polyGrad_purityPoly_witnessState_pos, hnorm_pos,
    hball, hlim, fun n _ ε hε ↦ ?_⟩
  have hVn : 0 ≤ qVar (witnessState.kroneckerPower (Fin n))
      (uStat n (genericSymKernel (purityPoly (Fin 2)))) :=
    qVar_nonneg (kroneckerPower_isDensityMatrix isDensityMatrix_witnessState)
      (isHermitian_uStat (isHermitian_genericSymKernel _))
  exact bernsteinTestParam_rate_lower_bound (k := 2) (by omega) hnorm_pos hVn hε

end IntendedDomainJointSatisfiability

end Papers.arxiv_2609_08745
