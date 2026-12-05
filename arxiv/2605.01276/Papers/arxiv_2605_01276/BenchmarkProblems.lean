module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Catherine E. Powell,
   Valeria Simoncini, "A class of low-rank short recurrences for nonsymmetric linear matrix
   equations", arXiv:2605.01276, https://arxiv.org/abs/2605.01276. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01276.AlgorithmsAndSketching
public import Papers.arxiv_2605_01276.ShortRecurrences
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef

/-!
# Symmetric CR Equivalence, One-Sided Sketching, and Benchmark Discretization

Mutual `Aᵀ A`-orthogonality of `Orthomin(1)` under symmetry (recovery of Conjugate Residual,
Section 2) and one-step `Orthomin(1)` vs `MR` norm reduction (Section 6), explicit one-sided left
and right randomized residual sketching factorizations and bounds (Section 4.2), adaptive sketching
and inner-solve switching with SPD two-term inner preconditioning (Section 7), and the centered
finite-difference convection-diffusion benchmark problem and two-term diffusion preconditioner
(Section 7.1) for `arXiv:2605.01276v2`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_01276.orthomin1_symm_mutual_orthog`,
  `Papers.arxiv_2605_01276.orthomin1_posDef_mutual_orthog`,
  `Papers.arxiv_2605_01276.orthomin1_step_norm_le_vecMR`: recovery of full Conjugate Residual
  mutual `Aᵀ A`-orthogonality of `{A p_k}` and `A`-conjugacy of `{r_k}` when `Orthomin(1)` is
  applied to a symmetric (and unconditionally when positive definite) matrix `A`, plus the general
  one-step `Orthomin(1)` vs `MR` residual-norm dominance inequality (`main_rev.tex` line 928,
  Greenbaum 1997, p. 34).
* `Papers.arxiv_2605_01276.oneSidedLeftCore`, `Papers.arxiv_2605_01276.oneSidedRightCore`,
  `Papers.arxiv_2605_01276.oneSidedLeft_residual_eq`,
  `Papers.arxiv_2605_01276.oneSidedLeft_sketching_residual_bound`,
  `Papers.arxiv_2605_01276.oneSidedRight_residual_eq`,
  `Papers.arxiv_2605_01276.oneSidedRight_sketching_residual_bound`,
  `Papers.arxiv_2605_01276.prob_oneSidedRight_sketching_residual_ge`,
  `Papers.arxiv_2605_01276.oneSidedLeft_missing_RA_counterexample`: repaired one-sided left and
  right residual factorizations and Frobenius bounds, plus a counterexample showing the necessity of
  the `R_A` factor omitted in `main_rev.tex` lines 724–726.
* `Papers.arxiv_2605_01276.SketchRegime`, `Papers.arxiv_2605_01276.selectSketchRegime`,
  `Papers.arxiv_2605_01276.InnerSolveMethod`, `Papers.arxiv_2605_01276.selectInnerSolve`,
  `Papers.arxiv_2605_01276.innerTwoTermPrecond`,
  `Papers.arxiv_2605_01276.posDef_innerTwoTermPrecond_kronecker`: adaptive sketching and
  inner-solve switching rules and positive definiteness of the two-term inner preconditioner.
* `Papers.arxiv_2605_01276.windField`, `Papers.arxiv_2605_01276.fdCenteredDiff1D`,
  `Papers.arxiv_2605_01276.convDiffOp`, `Papers.arxiv_2605_01276.convDiffPrecond`,
  `Papers.arxiv_2605_01276.posDef_convDiffPrecond_kronecker`,
  `Papers.arxiv_2605_01276.exists_convDiff_fd_witness`: centered finite-difference
  convection-diffusion discretization (using canonical `Matrix.dirichletLaplacian1D`) and two-term
  diffusion preconditioner, with a non-vacuous nonsymmetric strictly accretive `2 × 2` interior
  witness for all `ν > 0`.

## Source correspondence

* `main_rev.tex`, Section 2 (line 352) and Section 6 (line 928,
  citing Greenbaum 1997, p. 34): `orthomin1_symm_mutual_orthog`,
  `orthomin1_posDef_mutual_orthog`, `orthomin1_step_norm_le_vecMR`.
* `main_rev.tex`, Section 4.2 (lines 724–736):
  `oneSidedLeftCore`, `oneSidedRightCore`, `oneSidedLeft_residual_eq`,
  `frobenius_norm_oneSidedLeft_sketchedResidual_eq_core`, `oneSidedLeft_sketching_residual_bound`,
  `oneSidedRight_residual_eq`, `frobenius_norm_oneSidedRight_sketchedResidual_eq_core`,
  `oneSidedRight_sketching_residual_bound`, `prob_oneSidedRight_sketching_residual_ge`,
  `oneSidedLeft_missing_RA_counterexample`.
* `main_rev.tex`, Section 7 (lines 994–1012):
  `SketchRegime`, `selectSketchRegime`, `InnerSolveMethod`, `selectInnerSolve`,
  `innerTwoTermPrecond`, `posDef_innerTwoTermPrecond_kronecker`.
* `main_rev.tex`, Section 7.1 `\label{eq:convdiff}`,
  `\label{eq:precond}` (lines 1015–1037): `windField`, `windField_div_free`,
  `Matrix.dirichletLaplacian1D`, `fdCenteredDiff1D`, `isSkew_fdCenteredDiff1D`, `convDiffOp`,
  `convDiffPrecond`, `posDef_convDiffPrecond_kronecker`, `exists_convDiff_fd_witness`.

## Source formalization notes

* `main_rev.tex`, Section 4.2 (lines 724–726): while
  `arXiv:2605.01276v2` fixed the earlier `[D^T, B_⋆^T • X^{(r)}]` typo to conformal
  `[D, B_⋆^T • X^{(r)}]` (lines 660, 670, 706, and 726), lines 724–726 still omit the left QR
  factor `R_A` in `ρ = blkdiag(I, -I ⊗ τ_{k+1}) ([D, B_⋆^T • X^{(r)}])ᵀ` when writing
  `R_{k+1} = K_l ρ` (with `K_l = [C, A_⋆ • X^{(l)}] R_A⁻¹`) and
  `‖S_A R_{k+1}‖_F = ‖Σ‖_F = ‖ρ‖_F`. Retaining `R_A` restores both exact residual factorization and
  exact norm preservation `‖S_A R_{k+1}‖_F = ‖ρ‖_F`; `oneSidedLeft_missing_RA_counterexample`
  demonstrates the failure when `R_A ≠ I` is omitted.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01276

open Matrix MeasureTheory
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Symmetric `Orthomin(1)` = CR mutual orthogonality and `MR` comparison -/

section SymmetricOrthominCR

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

private lemma orthomin1_r_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (m : ℕ) :
    let st := orthomin1Iterates A b x₀
    (st (m + 1)).r =
      (st m).r - (vecProjAlpha A (st m).r (st m).p) • A.toEuclideanLin (st m).p := by
  have hr : (orthomin1Iterates A b x₀ m).r =
      vecResidual A b (orthomin1Iterates A b x₀ m).x :=
    (orthomin1Iterates_invariants A b x₀ m).1
  dsimp only
  rw [orthomin1Iterates_succ, orthomin1Step_def]
  dsimp only
  rw [vecResidual_apply, map_add, map_smul, sub_add_eq_sub_sub, ← vecResidual_apply, ← hr]

private lemma orthomin1_p_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (m : ℕ) :
    let st := orthomin1Iterates A b x₀
    (st (m + 1)).p =
      (st (m + 1)).r + (orthominBetaCoeff A (st (m + 1)).r (st m).p) • (st m).p := by
  dsimp only
  rw [orthomin1Iterates_succ, orthomin1Step_def]

/-- Mutual `Aᵀ A`-orthogonality of `{A p_j}_{j ≤ k}` and `A`-orthogonality `{r_i ⊥ A r_j}` when
`Orthomin(1)` is applied to a symmetric matrix `A` without division-by-zero breakdown
(`main_rev.tex` line 352). -/
theorem orthomin1_symm_mutual_orthog {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ)
    (hNonBreak : ∀ m < k,
      vecProjAlpha A (orthomin1Iterates A b x₀ m).r (orthomin1Iterates A b x₀ m).p ≠ 0 ∨
        A.toEuclideanLin (orthomin1Iterates A b x₀ m).p = 0) :
    let st := orthomin1Iterates A b x₀
    (∀ i ≤ k, ∀ j < i, ⟪(st i).r, A.toEuclideanLin (st j).p⟫_ℝ = 0) ∧
      (∀ i ≤ k, ∀ j < i, ⟪A.toEuclideanLin (st i).p, A.toEuclideanLin (st j).p⟫_ℝ = 0) ∧
      (∀ i ≤ k, ∀ j < i, ⟪(st i).r, A.toEuclideanLin (st j).r⟫_ℝ = 0) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intro i hi j hj <;> omega
  | succ k ih =>
    rcases ih (fun m hm ↦ hNonBreak m (Nat.lt_succ_of_lt hm)) with ⟨ihRP, ihPP, ihRR⟩
    set st := orthomin1Iterates A b x₀
    have hRP_succ : ∀ j < k + 1, ⟪(st (k + 1)).r, A.toEuclideanLin (st j).p⟫_ℝ = 0 := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · rw [orthomin1_r_succ, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          ihRP k le_rfl j hj_lt, ihPP k le_rfl j hj_lt, mul_zero, sub_zero]
      · exact (orthomin1Iterates_invariants A b x₀ j).2.1
    have hRR_succ : ∀ j < k + 1, ⟪(st (k + 1)).r, A.toEuclideanLin (st j).r⟫_ℝ = 0 := by
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · have h0 : (st 0).r = (st 0).p := by simp only [st, orthomin1Iterates_zero]
        rw [h0]
        exact hRP_succ 0 hj
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
        have hr_eq : (st (m + 1)).r =
            (st (m + 1)).p - (orthominBetaCoeff A (st (m + 1)).r (st m).p) • (st m).p := by
          rw [orthomin1_p_succ]; abel
        rw [hr_eq, map_sub, map_smul, inner_sub_right, inner_smul_right,
          hRP_succ (m + 1) hj, hRP_succ m (Nat.lt_trans (Nat.lt_succ_self m) hj), mul_zero,
          sub_zero]
    have hPP_succ : ∀ j < k + 1,
        ⟪A.toEuclideanLin (st (k + 1)).p, A.toEuclideanLin (st j).p⟫_ℝ = 0 := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · have hp_next : A.toEuclideanLin (st (k + 1)).p =
            A.toEuclideanLin (st (k + 1)).r +
              (orthominBetaCoeff A (st (k + 1)).r (st k).p) • A.toEuclideanLin (st k).p := by
          rw [orthomin1_p_succ, map_add, map_smul]
        rw [hp_next, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          ihPP k le_rfl j hj_lt, mul_zero, add_zero, inner_toEuclideanLin_symm hA]
        rcases hNonBreak j (Nat.lt_succ_of_lt hj_lt) with hα | hAp0
        · have hAp : A.toEuclideanLin (st j).p =
              (vecProjAlpha A (st j).r (st j).p)⁻¹ • ((st j).r - (st (j + 1)).r) := by
            rw [orthomin1_r_succ, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα, one_smul]
          rw [hAp, map_smul, map_sub, inner_smul_right, inner_sub_right,
            hRR_succ j hj, hRR_succ (j + 1) (Nat.succ_lt_succ hj_lt), sub_zero, mul_zero]
        · rw [hAp0, map_zero, inner_zero_right]
      · exact (orthomin1Iterates_invariants A b x₀ j).2.2
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj
      rcases Nat.le_succ_iff.mp hi with hi_le | rfl
      · exact ihRP i hi_le j hj
      · exact hRP_succ j hj
    · intro i hi j hj
      rcases Nat.le_succ_iff.mp hi with hi_le | rfl
      · exact ihPP i hi_le j hj
      · exact hPP_succ j hj
    · intro i hi j hj
      rcases Nat.le_succ_iff.mp hi with hi_le | rfl
      · exact ihRR i hi_le j hj
      · exact hRR_succ j hj

/-- When `A` is symmetric positive definite (`A.PosDef`), `Orthomin(1)` reduces unconditionally to
the Conjugate Residual (CR) method: `{A p_k}` are mutually orthogonal (`⟪A p_i, A p_j⟫ = 0` for
all `i ≠ j`) and residuals are mutually `A`-conjugate (`⟪r_i, A r_j⟫ = 0` for all `i ≠ j`). -/
theorem orthomin1_posDef_mutual_orthog {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hPD : A.PosDef) (b x₀ : EuclideanSpace ℝ ι) :
    let st := orthomin1Iterates A b x₀
    (∀ i j : ℕ, i ≠ j → ⟪A.toEuclideanLin (st i).p, A.toEuclideanLin (st j).p⟫_ℝ = 0) ∧
      (∀ i j : ℕ, i ≠ j → ⟪(st i).r, A.toEuclideanLin (st j).r⟫_ℝ = 0) ∧
      (∀ i j : ℕ, j < i → ⟪(st i).r, A.toEuclideanLin (st j).p⟫_ℝ = 0) := by
  have hSymm : A.IsSymm := isHermitian_iff_isSymm.mp hPD.isHermitian
  have hNonBreak : ∀ m : ℕ,
      vecProjAlpha A (orthomin1Iterates A b x₀ m).r (orthomin1Iterates A b x₀ m).p ≠ 0 ∨
        A.toEuclideanLin (orthomin1Iterates A b x₀ m).p = 0 := by
    intro m
    set st := orthomin1Iterates A b x₀
    by_cases hr0 : (st m).r = 0
    · right
      cases m with
      | zero =>
        have h0pr : (st 0).p = (st 0).r := by simp only [st, orthomin1Iterates_zero]
        rw [h0pr, hr0, map_zero]
      | succ m' =>
        have hβ0 : orthominBetaCoeff A (st (m' + 1)).r (st m').p = 0 := by
          rw [orthominBetaCoeff_def, hr0, map_zero, inner_zero_left, zero_div, neg_zero]
        rw [orthomin1_p_succ, hβ0, hr0, zero_smul, add_zero, map_zero]
    · left
      have hnum : ⟪A.toEuclideanLin (st m).p, (st m).r⟫_ℝ =
          ⟪A.toEuclideanLin (st m).r, (st m).r⟫_ℝ := by
        cases m with
        | zero => simp only [st, orthomin1Iterates_zero]
        | succ m' =>
          have h21 : ⟪A.toEuclideanLin (st m').p, (st (m' + 1)).r⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact (orthomin1Iterates_invariants A b x₀ m').2.1
          rw [orthomin1_p_succ, map_add, map_smul, inner_add_left, inner_smul_left,
            RCLike.conj_to_real]
          change ⟪A.toEuclideanLin (st (m' + 1)).r, (st (m' + 1)).r⟫_ℝ +
            orthominBetaCoeff A (st (m' + 1)).r (st m').p *
              ⟪A.toEuclideanLin (st m').p, (st (m' + 1)).r⟫_ℝ = _
          rw [h21, mul_zero, add_zero]
      have hpos_r : 0 < ⟪A.toEuclideanLin (st m).r, (st m).r⟫_ℝ := by
        have hv : (st m).r.ofLp ≠ 0 := fun h ↦ hr0 (WithLp.ofLp_injective 2 h)
        have hdp := hPD.dotProduct_mulVec_pos hv
        simp only [star_trivial] at hdp
        rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hdp
      have hAp_ne : A.toEuclideanLin (st m).p ≠ 0 := by
        intro hz
        rw [hz, inner_zero_left] at hnum
        linarith
      have hden_pos : 0 < ⟪A.toEuclideanLin (st m).p, A.toEuclideanLin (st m).p⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hAp_ne)
      rw [vecProjAlpha_def, hnum]
      exact div_ne_zero hpos_r.ne' hden_pos.ne'
  have hmain : ∀ k : ℕ,
      let st := orthomin1Iterates A b x₀
      (∀ i ≤ k, ∀ j < i, ⟪(st i).r, A.toEuclideanLin (st j).p⟫_ℝ = 0) ∧
        (∀ i ≤ k, ∀ j < i, ⟪A.toEuclideanLin (st i).p, A.toEuclideanLin (st j).p⟫_ℝ = 0) ∧
        (∀ i ≤ k, ∀ j < i, ⟪(st i).r, A.toEuclideanLin (st j).r⟫_ℝ = 0) :=
    fun k ↦ orthomin1_symm_mutual_orthog hSymm b x₀ k fun m _ ↦ hNonBreak m
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hji ↦ (hmain i).1 i le_rfl j hji⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [real_inner_comm]; exact (hmain j).2.1 j le_rfl i hlt
    · exact (hmain i).2.1 i le_rfl j hgt
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [real_inner_comm, inner_toEuclideanLin_symm hSymm]
      exact (hmain j).2.2 j le_rfl i hlt
    · exact (hmain i).2.2 i le_rfl j hgt

private lemma norm_sq_vecProj_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b x p : EuclideanSpace ℝ ι) :
    ‖vecResidual A b (x + vecProjAlpha A (vecResidual A b x) p • p)‖ ^ 2 =
      ‖vecResidual A b x‖ ^ 2 -
        ⟪A.toEuclideanLin p, vecResidual A b x⟫_ℝ ^ 2 / ‖A.toEuclideanLin p‖ ^ 2 := by
  set r := vecResidual A b x
  set q := A.toEuclideanLin p
  set α := vecProjAlpha A r p
  have horth : ⟪vecResidual A b (x + α • p), q⟫_ℝ = 0 := vecProj_residual_orthog A b x p
  have hres : vecResidual A b (x + α • p) = r - α • q := by
    simp only [r, q, vecResidual_apply, map_add, map_smul, sub_add_eq_sub_sub]
  have hpyth : ‖r‖ ^ 2 = ‖vecResidual A b (x + α • p)‖ ^ 2 + α ^ 2 * ‖q‖ ^ 2 := by
    have hr : r = vecResidual A b (x + α • p) + α • q := by rw [hres, sub_add_cancel]
    conv_lhs => rw [hr]
    rw [norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hterm : α ^ 2 * ‖q‖ ^ 2 = ⟪q, r⟫_ℝ ^ 2 / ‖q‖ ^ 2 := by
    have hα : α = ⟪q, r⟫_ℝ / ‖q‖ ^ 2 := by
      rw [show α = vecProjAlpha A r p from rfl, vecProjAlpha_def, real_inner_self_eq_norm_sq]
    rw [hα]
    by_cases hq : ‖q‖ ^ 2 = 0
    · simp [hq]
    · field_simp
  linarith

/-- One-step vector `Orthomin(1)` residual-norm dominance over vector Minimal Residual (`MR`)
for any (possibly nonsymmetric) matrix `A` (`main_rev.tex` line 928, citing Greenbaum 1997,
p. 34): `‖(st (k + 1)).r‖ ≤ ‖vecResidual A b (vecMRStep A b (st k).x)‖`. -/
theorem orthomin1_step_norm_le_vecMR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    ‖(orthomin1Iterates A b x₀ (k + 1)).r‖ ≤
      ‖vecResidual A b (vecMRStep A b (orthomin1Iterates A b x₀ k).x)‖ := by
  set st := orthomin1Iterates A b x₀
  cases k with
  | zero =>
    have h0r : (st 0).r = vecResidual A b (st 0).x := (orthomin1Iterates_invariants A b x₀ 0).1
    have h0p : (st 0).p = (st 0).r := by simp only [st, orthomin1Iterates_zero]
    have h1r : (st 1).r =
        vecResidual A b ((st 0).x + vecProjAlpha A (vecResidual A b (st 0).x)
          (vecResidual A b (st 0).x) • vecResidual A b (st 0).x) := by
      have h1_inv : (st 1).r = vecResidual A b (st 1).x :=
        (orthomin1Iterates_invariants A b x₀ 1).1
      rw [h1_inv, show st 1 = orthomin1Step A b (st 0) from orthomin1Iterates_succ A b x₀ 0,
        orthomin1Step_def, h0p, h0r]
    have hsq : ‖(st 1).r‖ ^ 2 ≤ ‖vecResidual A b (vecMRStep A b (st 0).x)‖ ^ 2 := by
      rw [h1r, vecMRStep_def]
      exact vecProj_isLeast_norm_sq A b (st 0).x (vecResidual A b (st 0).x)
        (vecMRAlpha A b (st 0).x)
    nlinarith [norm_nonneg (st 1).r, norm_nonneg (vecResidual A b (vecMRStep A b (st 0).x))]
  | succ m =>
    set r := (st (m + 1)).r
    set p := (st (m + 1)).p
    set p₀ := (st m).p
    set x := (st (m + 1)).x
    set β := orthominBetaCoeff A r p₀
    have hr_eq : r = vecResidual A b x := (orthomin1Iterates_invariants A b x₀ (m + 1)).1
    have hr_orth : ⟪A.toEuclideanLin p₀, r⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (orthomin1Iterates_invariants A b x₀ m).2.1
    have hp_orth : ⟪A.toEuclideanLin p, A.toEuclideanLin p₀⟫_ℝ = 0 :=
      (orthomin1Iterates_invariants A b x₀ m).2.2
    have hAr : A.toEuclideanLin r = A.toEuclideanLin p - β • A.toEuclideanLin p₀ := by
      have hp_eq : p = r + β • p₀ := orthomin1_p_succ A b x₀ m
      rw [hp_eq, map_add, map_smul]; abel
    have hinner_eq : ⟪A.toEuclideanLin r, r⟫_ℝ = ⟪A.toEuclideanLin p, r⟫_ℝ := by
      rw [hAr, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hr_orth, mul_zero, sub_zero]
    have hnorm_le : ‖A.toEuclideanLin p‖ ^ 2 ≤ ‖A.toEuclideanLin r‖ ^ 2 := by
      rw [hAr, norm_sub_sq_real, inner_smul_right, hp_orth, mul_zero, mul_zero, sub_zero]
      nlinarith [sq_nonneg ‖β • A.toEuclideanLin p₀‖]
    have hnext_r : (st (m + 2)).r =
        vecResidual A b (x + vecProjAlpha A (vecResidual A b x) p • p) := by
      have h2r : (st (m + 2)).r = vecResidual A b (st (m + 2)).x :=
        (orthomin1Iterates_invariants A b x₀ (m + 2)).1
      rw [h2r, show st (m + 2) = orthomin1Step A b (st (m + 1)) from
        orthomin1Iterates_succ A b x₀ (m + 1), orthomin1Step_def]
      dsimp only
      rw [← hr_eq]
    have hmr_sq_eq : ‖vecResidual A b (vecMRStep A b x)‖ ^ 2 =
        ‖vecResidual A b (x + vecProjAlpha A (vecResidual A b x) (vecResidual A b x) •
          vecResidual A b x)‖ ^ 2 := by
      have hle1 : ‖vecResidual A b (vecMRStep A b x)‖ ^ 2 ≤
          ‖vecResidual A b (x + vecProjAlpha A (vecResidual A b x) (vecResidual A b x) •
            vecResidual A b x)‖ ^ 2 :=
        (vecMR_isLeast_and_orthog A b x).1
          (vecProjAlpha A (vecResidual A b x) (vecResidual A b x))
      have hle2 : ‖vecResidual A b (x + vecProjAlpha A (vecResidual A b x) (vecResidual A b x) •
            vecResidual A b x)‖ ^ 2 ≤ ‖vecResidual A b (vecMRStep A b x)‖ ^ 2 := by
        rw [vecMRStep_def]
        exact vecProj_isLeast_norm_sq A b x (vecResidual A b x) (vecMRAlpha A b x)
      exact le_antisymm hle1 hle2
    have hsq_om := norm_sq_vecProj_step A b x p
    have hsq_mr := norm_sq_vecProj_step A b x (vecResidual A b x)
    rw [← hnext_r, ← hr_eq] at hsq_om
    rw [← hmr_sq_eq, ← hr_eq] at hsq_mr
    have hdiv : ⟪A.toEuclideanLin r, r⟫_ℝ ^ 2 / ‖A.toEuclideanLin r‖ ^ 2 ≤
        ⟪A.toEuclideanLin p, r⟫_ℝ ^ 2 / ‖A.toEuclideanLin p‖ ^ 2 := by
      rw [hinner_eq]
      by_cases hAp0 : A.toEuclideanLin p = 0
      · simp [hAp0]
      · exact div_le_div_of_nonneg_left (sq_nonneg _)
          (sq_pos_of_pos (norm_pos_iff.mpr hAp0)) hnorm_le
    have hsq_le : ‖(st (m + 2)).r‖ ^ 2 ≤ ‖vecResidual A b (vecMRStep A b x)‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (st (m + 2)).r, norm_nonneg (vecResidual A b (vecMRStep A b x))]

end SymmetricOrthominCR

/-! ### 2. Explicit one-sided left and right residual sketching (`main_rev.tex` lines 724–736) -/

section OneSidedSketchingFactorizations

private lemma frobenius_norm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simp only [frobenius_norm_def, Matrix.transpose_apply]; rw [Finset.sum_comm]

private lemma range_mul_toEuclideanLin_le' {m d k : Type*} [Fintype d] [Fintype k]
    [DecidableEq d] [DecidableEq k] (K : Matrix m d ℝ) (M : Matrix d k ℝ) :
    LinearMap.range (K * M).toEuclideanLin ≤ LinearMap.range K.toEuclideanLin := by
  change LinearMap.range (Matrix.toLpLin 2 2 (K * M)) ≤ LinearMap.range (Matrix.toLpLin 2 2 K)
  rw [Matrix.toLpLin_mul 2 2 2 K M]
  exact LinearMap.range_comp_le_range _ _

private lemma exists_superset_subspace_finrank_eq' {n m_dim : ℕ}
    (W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hle : Module.finrank ℝ W' ≤ m_dim) (hm : m_dim ≤ n) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), W' ≤ W ∧ Module.finrank ℝ W = m_dim := by
  have hsum := Submodule.finrank_add_finrank_orthogonal W'
  rw [finrank_euclideanSpace_fin] at hsum
  have hdiff : m_dim - Module.finrank ℝ W' ≤ Module.finrank ℝ W'ᗮ := by omega
  let b := Module.finBasis ℝ W'ᗮ
  let v : Fin (m_dim - Module.finrank ℝ W') → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (b (Fin.castLE hdiff j) : _)
  have hv_lin : LinearIndependent ℝ v :=
    (b.linearIndependent.comp (Fin.castLE hdiff) (Fin.castLE_injective hdiff)).map'
      W'ᗮ.subtype W'ᗮ.ker_subtype
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
  have hK_rank : Module.finrank ℝ K = m_dim - Module.finrank ℝ W' := by
    dsimp only [K]; rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  have hdisj : W' ⊓ K = ⊥ := eq_bot_iff.mpr fun x ⟨hxW', hxK⟩ ↦ W'.orthogonal_disjoint.le_bot
    ⟨hxW', Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (b _).2) hxK⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W' K
  rw [hK_rank, hdisj, finrank_bot, add_zero] at hsup
  exact ⟨W' ⊔ K, le_sup_left, by omega⟩

/-- One-sided left sketching core matrix
`ρ = R_A * blkdiag(I_q, -I_p ⊗ τ) * [D, B_⋆ᵀ • X_r]ᵀ` (retaining the left QR factor `R_A`
for `K_l = [C, A_⋆ • X_l] * R_A⁻¹`, cf. `main_rev.tex` lines 724–726). -/
def oneSidedLeftCore {ι n q r_l r_r : Type*}
    [Fintype n] [Fintype q] [Fintype ι] [Fintype r_l] [Fintype r_r]
    [DecidableEq q] [DecidableEq ι]
    (B : ι → Matrix n n ℝ) (D : Matrix n q ℝ) (X_r : Matrix n r_r ℝ) (τ : Matrix r_l r_r ℝ)
    (R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ) : Matrix (q ⊕ (ι × r_l)) n ℝ :=
  R_A * residualCoreMatrix q ι τ * (residualRightFactor B D X_r)ᵀ

/-- When `R_A` is invertible, `K_l * oneSidedLeftCore B D X_r τ R_A` equals the exact residual
matrix `matrixResidual A B C D (X_l * τ * X_rᵀ)`. -/
theorem oneSidedLeft_residual_eq {ι m n q r_l r_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype r_l] [Fintype r_r]
    [DecidableEq q] [DecidableEq ι] [DecidableEq r_l]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) (X_r : Matrix n r_r ℝ)
    {R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ} (hRA : IsUnit R_A) :
    sketchedLeftFactor A C X_l R_A * oneSidedLeftCore B D X_r τ R_A =
      matrixResidual A B C D (X_l * τ * X_rᵀ) := by
  have hdA : IsUnit R_A.det := (isUnit_iff_isUnit_det _).mp hRA
  calc sketchedLeftFactor A C X_l R_A * oneSidedLeftCore B D X_r τ R_A
      = residualLeftFactor A C X_l * (R_A⁻¹ * R_A) * residualCoreMatrix q ι τ *
          (residualRightFactor B D X_r)ᵀ := by
        simp only [sketchedLeftFactor_def, oneSidedLeftCore, Matrix.mul_assoc]
    _ = matrixResidual A B C D (X_l * τ * X_rᵀ) := by
        rw [nonsing_inv_mul _ hdA, Matrix.mul_one, ← matrixResidual_factored_eq]

/-- Under skinny QR `S_A * [C, A_⋆ • X_l] = Q_A * R_A` with `IsUnit R_A` and `Q_Aᵀ * Q_A = 1`,
the one-sided left sketched residual equals `Q_A * oneSidedLeftCore B D X_r τ R_A` and preserves
the Frobenius norm `‖S_A * R_{k+1}‖_F = ‖ρ‖_F` (`main_rev.tex` lines 727–735). -/
theorem frobenius_norm_oneSidedLeft_sketchedResidual_eq_core {ι m n q r_l r_r s_A : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype r_l] [Fintype r_r] [Fintype s_A]
    [DecidableEq q] [DecidableEq ι] [DecidableEq r_l]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) (X_r : Matrix n r_r ℝ)
    (S_A : Matrix s_A m ℝ) {Q_A : Matrix s_A (q ⊕ (ι × r_l)) ℝ}
    {R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ}
    (hRA : IsUnit R_A) (hQA : Q_Aᵀ * Q_A = 1)
    (hQRA : S_A * residualLeftFactor A C X_l = Q_A * R_A) :
    S_A * matrixResidual A B C D (X_l * τ * X_rᵀ) = Q_A * oneSidedLeftCore B D X_r τ R_A ∧
      ‖S_A * matrixResidual A B C D (X_l * τ * X_rᵀ)‖ = ‖oneSidedLeftCore B D X_r τ R_A‖ := by
  classical
  have hdA : IsUnit R_A.det := (isUnit_iff_isUnit_det _).mp hRA
  have hKA : S_A * sketchedLeftFactor A C X_l R_A = Q_A := by
    rw [sketchedLeftFactor_def, ← Matrix.mul_assoc, hQRA, Matrix.mul_assoc,
      mul_nonsing_inv _ hdA, Matrix.mul_one]
  have heq : S_A * matrixResidual A B C D (X_l * τ * X_rᵀ) =
      Q_A * oneSidedLeftCore B D X_r τ R_A := by
    rw [← oneSidedLeft_residual_eq A B C D X_l τ X_r hRA, ← Matrix.mul_assoc, hKA]
  refine ⟨heq, ?_⟩
  rw [heq]
  simpa only [Matrix.mul_one, transpose_one] using
    frobenius_norm_mul_orthonormalCols hQA (by simp : (1 : Matrix n n ℝ)ᵀ * 1 = 1)
      (oneSidedLeftCore B D X_r τ R_A)

/-- Combining `S_A` subspace embedding with skinny QR `S_A * [C, A_⋆ • X_l] = Q_A * R_A`,
`‖R_{k+1}‖_F ≤ (1 - ε_A)^{-1/2} * ‖oneSidedLeftCore B D X_r τ R_A‖_F` (`main_rev.tex`
lines 729–735). -/
theorem oneSidedLeft_sketching_residual_bound {ι m n q r_l r_r s_A : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype r_l] [Fintype r_r] [Fintype s_A]
    [DecidableEq m] [DecidableEq q] [DecidableEq ι] [DecidableEq r_l]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) (X_r : Matrix n r_r ℝ)
    {S_A : Matrix s_A m ℝ} {V_A : Submodule ℝ (EuclideanSpace ℝ m)} {ε_A : ℝ}
    (hSA : S_A.IsSubspaceEmbedding V_A ε_A)
    (hKl : LinearMap.range (residualLeftFactor A C X_l).toEuclideanLin ≤ V_A)
    {Q_A : Matrix s_A (q ⊕ (ι × r_l)) ℝ} {R_A : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_l)) ℝ}
    (hRA : IsUnit R_A) (hQA : Q_Aᵀ * Q_A = 1)
    (hQRA : S_A * residualLeftFactor A C X_l = Q_A * R_A) :
    (1 - ε_A) * ‖matrixResidual A B C D (X_l * τ * X_rᵀ)‖ ^ 2 ≤
        ‖oneSidedLeftCore B D X_r τ R_A‖ ^ 2 ∧
      ‖matrixResidual A B C D (X_l * τ * X_rᵀ)‖ ≤
        oneSidedSketchGamma ε_A * ‖oneSidedLeftCore B D X_r τ R_A‖ := by
  have hdA : IsUnit R_A.det := (isUnit_iff_isUnit_det _).mp hRA
  have hKl' : LinearMap.range (sketchedLeftFactor A C X_l R_A).toEuclideanLin ≤ V_A := by
    rw [sketchedLeftFactor_def]
    exact (range_mul_toEuclideanLin_le' (residualLeftFactor A C X_l) R_A⁻¹).trans hKl
  have hbd := oneSided_sketching_residual_bound hSA hKl' (oneSidedLeftCore B D X_r τ R_A)
  rw [oneSidedLeft_residual_eq A B C D X_l τ X_r hRA,
    (frobenius_norm_oneSidedLeft_sketchedResidual_eq_core A B C D X_l τ X_r S_A hRA hQA hQRA).2]
    at hbd
  exact hbd

/-- Counterexample showing that omitting `R_A` from `oneSidedLeftCore` (still omitted at
`main_rev.tex` lines 724–726 after `arXiv:2605.01276v2` fixed `[D^T, B_⋆^T • X^{(r)}]` to
`[D, B_⋆^T • X^{(r)}]` at lines 660, 670, 706, and 726) fails both residual reconstruction
`K_l * ρ_noRA = R_{k+1}` and norm preservation `‖S_A * R_{k+1}‖_F = ‖ρ_noRA‖_F` when `R_A ≠ 1`. -/
theorem oneSidedLeft_missing_RA_counterexample :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (C X_l : Matrix (Fin 2) (Fin 1) ℝ) (D X_r τ : Matrix (Fin 1) (Fin 1) ℝ)
      (S_A : Matrix (Fin 2) (Fin 2) ℝ) (Q_A : Matrix (Fin 2) (Fin 1 ⊕ (Fin 1 × Fin 1)) ℝ)
      (R_A : Matrix (Fin 1 ⊕ (Fin 1 × Fin 1)) (Fin 1 ⊕ (Fin 1 × Fin 1)) ℝ),
      IsUnit R_A ∧ Q_Aᵀ * Q_A = 1 ∧
      S_A * residualLeftFactor A C X_l = Q_A * R_A ∧
      let ρ_noRA := residualCoreMatrix (Fin 1) (Fin 1) τ * (residualRightFactor B D X_r)ᵀ
      sketchedLeftFactor A C X_l R_A * ρ_noRA ≠ matrixResidual A B C D (X_l * τ * X_rᵀ) ∧
      ‖S_A * matrixResidual A B C D (X_l * τ * X_rᵀ)‖ ≠ ‖ρ_noRA‖ := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 1], ![1, 0]]
  let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let X_l : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let X_r : Matrix (Fin 1) (Fin 1) ℝ := 0
  let τ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let S_A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Q_A : Matrix (Fin 2) (Fin 1 ⊕ (Fin 1 × Fin 1)) ℝ :=
    Matrix.of fun i x ↦ match x with
      | Sum.inl _ => if i = 0 then 1 else 0
      | Sum.inr _ => if i = 1 then 1 else 0
  let R_A : Matrix (Fin 1 ⊕ (Fin 1 × Fin 1)) (Fin 1 ⊕ (Fin 1 × Fin 1)) ℝ :=
    (2 : ℝ) • (1 : Matrix (Fin 1 ⊕ (Fin 1 × Fin 1)) (Fin 1 ⊕ (Fin 1 × Fin 1)) ℝ)
  have hRA_unit : IsUnit R_A := by
    refine ⟨⟨R_A, (1 / 2 : ℝ) • 1, ?_, ?_⟩, rfl⟩
    · ext x y; simp [R_A, Matrix.one_apply]
    · ext x y; simp [R_A, Matrix.one_apply]
  have hRA_inv : R_A⁻¹ = (1 / 2 : ℝ) •
      (1 : Matrix (Fin 1 ⊕ (Fin 1 × Fin 1)) (Fin 1 ⊕ (Fin 1 × Fin 1)) ℝ) := by
    have h1 : R_A * ((1 / 2 : ℝ) • 1) = 1 := by
      ext x y; simp [R_A, Matrix.one_apply]
    calc R_A⁻¹ = R_A⁻¹ * (R_A * ((1 / 2 : ℝ) • 1)) := by rw [h1, Matrix.mul_one]
      _ = (R_A⁻¹ * R_A) * ((1 / 2 : ℝ) • 1) := by rw [Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • 1 := by
        rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hRA_unit), Matrix.one_mul]
  have hQA : Q_Aᵀ * Q_A = 1 := by
    ext x y
    rcases x with a | ⟨a₁, a₂⟩ <;> rcases y with b | ⟨b₁, b₂⟩ <;>
      simp [Q_A, Matrix.mul_apply, Matrix.one_apply, Fin.eq_zero]
  have hRL : residualLeftFactor A C X_l = Q_A := by
    rw [residualLeftFactor_def]
    ext i x
    rcases x with a | ⟨a₁, a₂⟩ <;> fin_cases i <;>
      simp [A, C, X_l, Q_A, Matrix.mul_apply]
  have hQRA : S_A * residualLeftFactor A C X_l = Q_A * R_A := by
    rw [hRL]
    ext i x
    simp [S_A, R_A, Matrix.smul_mul, Matrix.mul_smul]
  have hres : matrixResidual A B C D (X_l * τ * X_rᵀ) = C := by
    simp [matrixResidual_def, multitermSylvesterMap_apply, τ, X_r, D]
  have hρ : residualCoreMatrix (Fin 1) (Fin 1) τ * (residualRightFactor B D X_r)ᵀ =
      Matrix.of fun x (_ : Fin 1) ↦ match x with | Sum.inl _ => 1 | Sum.inr _ => 0 := by
    rw [residualCoreMatrix_def, residualRightFactor_def, transpose_fromCols]
    ext x j
    rcases x with a | ⟨a₁, a₂⟩
    · fin_cases a; fin_cases j; simp [D, X_r, τ, Matrix.mul_apply]
    · simp [D, X_r, τ, Matrix.mul_apply]
  refine ⟨A, B, C, X_l, D, X_r, τ, S_A, Q_A, R_A, hRA_unit, hQA, hQRA, ?_, ?_⟩
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    rw [sketchedLeftFactor_def, hRL, hRA_inv, hρ, hres] at h00
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, Q_A, C, smul_eq_mul] at h00
    norm_num at h00
  · rw [hres, hρ]
    have hnormL : ‖S_A * C‖ ^ 2 = 4 := by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
      simp [S_A, C, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hnormR :
        ‖Matrix.of (fun (x : Fin 1 ⊕ (Fin 1 × Fin 1)) (_ : Fin 1) ↦
          match x with | Sum.inl _ => (1 : ℝ) | Sum.inr _ => 0)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
      simp [Fintype.sum_sum_type]
    intro h
    have hsq : ‖S_A * C‖ ^ 2 =
        ‖Matrix.of (fun (x : Fin 1 ⊕ (Fin 1 × Fin 1)) (_ : Fin 1) ↦
          match x with | Sum.inl _ => (1 : ℝ) | Sum.inr _ => 0)‖ ^ 2 := congrArg (· ^ 2) h
    linarith

/-- One-sided right sketching core matrix
`ρ = [C, A_⋆ • X_l] * blkdiag(I_q, -I_p ⊗ τ) * R_Bᵀ` for `n_A` small and `n_B` large
(`main_rev.tex` line 736). -/
def oneSidedRightCore {ι m q r_l r_r : Type*}
    [Fintype m] [Fintype q] [Fintype ι] [Fintype r_l] [Fintype r_r]
    [DecidableEq q] [DecidableEq ι]
    (A : ι → Matrix m m ℝ) (C : Matrix m q ℝ) (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ)
    (R_B : Matrix (q ⊕ (ι × r_r)) (q ⊕ (ι × r_r)) ℝ) : Matrix m (q ⊕ (ι × r_r)) ℝ :=
  residualLeftFactor A C X_l * residualCoreMatrix q ι τ * R_Bᵀ

/-- When `R_B` is invertible, `oneSidedRightCore A C X_l τ R_B * K_rᵀ` equals the exact residual
matrix `matrixResidual A B C D (X_l * τ * X_rᵀ)`. -/
theorem oneSidedRight_residual_eq {ι m n q r_l r_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype r_l] [Fintype r_r]
    [DecidableEq q] [DecidableEq ι] [DecidableEq r_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) (X_r : Matrix n r_r ℝ)
    {R_B : Matrix (q ⊕ (ι × r_r)) (q ⊕ (ι × r_r)) ℝ} (hRB : IsUnit R_B) :
    oneSidedRightCore A C X_l τ R_B * (sketchedRightFactor B D X_r R_B)ᵀ =
      matrixResidual A B C D (X_l * τ * X_rᵀ) := by
  have hdB : IsUnit R_B.det := (isUnit_iff_isUnit_det _).mp hRB
  calc oneSidedRightCore A C X_l τ R_B * (sketchedRightFactor B D X_r R_B)ᵀ
      = residualLeftFactor A C X_l * residualCoreMatrix q ι τ * (R_B⁻¹ * R_B)ᵀ *
          (residualRightFactor B D X_r)ᵀ := by
        simp only [oneSidedRightCore, sketchedRightFactor_def, transpose_mul, Matrix.mul_assoc]
    _ = matrixResidual A B C D (X_l * τ * X_rᵀ) := by
        rw [nonsing_inv_mul _ hdB, transpose_one, Matrix.mul_one, ← matrixResidual_factored_eq]

/-- Under skinny QR `S_B * [D, B_⋆ᵀ • X_r] = Q_B * R_B` with `IsUnit R_B` and `Q_Bᵀ * Q_B = 1`,
`R_{k+1} * S_Bᵀ = oneSidedRightCore A C X_l τ R_B * Q_Bᵀ` and
`‖R_{k+1} * S_Bᵀ‖_F = ‖oneSidedRightCore A C X_l τ R_B‖_F` (`main_rev.tex` line 736). -/
theorem frobenius_norm_oneSidedRight_sketchedResidual_eq_core {ι m n q r_l r_r s_B : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype r_l] [Fintype r_r] [Fintype s_B]
    [DecidableEq q] [DecidableEq ι] [DecidableEq r_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) (X_r : Matrix n r_r ℝ)
    (S_B : Matrix s_B n ℝ) {Q_B : Matrix s_B (q ⊕ (ι × r_r)) ℝ}
    {R_B : Matrix (q ⊕ (ι × r_r)) (q ⊕ (ι × r_r)) ℝ}
    (hRB : IsUnit R_B) (hQB : Q_Bᵀ * Q_B = 1)
    (hQRB : S_B * residualRightFactor B D X_r = Q_B * R_B) :
    matrixResidual A B C D (X_l * τ * X_rᵀ) * S_Bᵀ = oneSidedRightCore A C X_l τ R_B * Q_Bᵀ ∧
      ‖matrixResidual A B C D (X_l * τ * X_rᵀ) * S_Bᵀ‖ = ‖oneSidedRightCore A C X_l τ R_B‖ := by
  classical
  have hdB : IsUnit R_B.det := (isUnit_iff_isUnit_det _).mp hRB
  have hKB : S_B * sketchedRightFactor B D X_r R_B = Q_B := by
    rw [sketchedRightFactor_def, ← Matrix.mul_assoc, hQRB, Matrix.mul_assoc,
      mul_nonsing_inv _ hdB, Matrix.mul_one]
  have heq : matrixResidual A B C D (X_l * τ * X_rᵀ) * S_Bᵀ =
      oneSidedRightCore A C X_l τ R_B * Q_Bᵀ := by
    rw [← oneSidedRight_residual_eq A B C D X_l τ X_r hRB, Matrix.mul_assoc, ← transpose_mul,
      hKB]
  refine ⟨heq, ?_⟩
  rw [heq]
  simpa only [Matrix.one_mul] using
    frobenius_norm_mul_orthonormalCols (by simp : (1 : Matrix m m ℝ)ᵀ * 1 = 1) hQB
      (oneSidedRightCore A C X_l τ R_B)

/-- Deterministic one-sided right sketching residual bound:
`(1 - ε_B) * ‖ρ * K_rᵀ‖_F^2 ≤ ‖(ρ * K_rᵀ) * S_Bᵀ‖_F^2` and
`‖ρ * K_rᵀ‖_F ≤ (1 - ε_B)^{-1/2} * ‖(ρ * K_rᵀ) * S_Bᵀ‖_F` (`main_rev.tex` line 736). -/
theorem oneSidedRight_sketching_residual_bound {s_B m n d_r : Type*}
    [Fintype s_B] [Fintype m] [Fintype n] [Fintype d_r] [DecidableEq n] [DecidableEq d_r]
    {S_B : Matrix s_B n ℝ} {V_B : Submodule ℝ (EuclideanSpace ℝ n)} {ε_B : ℝ}
    (hSB : S_B.IsSubspaceEmbedding V_B ε_B)
    {K_r : Matrix n d_r ℝ} (hKr : LinearMap.range K_r.toEuclideanLin ≤ V_B)
    (ρ : Matrix m d_r ℝ) :
    (1 - ε_B) * ‖ρ * K_rᵀ‖ ^ 2 ≤ ‖ρ * K_rᵀ * S_Bᵀ‖ ^ 2 ∧
      ‖ρ * K_rᵀ‖ ≤ oneSidedSketchGamma ε_B * ‖ρ * K_rᵀ * S_Bᵀ‖ := by
  have htr1 : ‖K_r * ρᵀ‖ = ‖ρ * K_rᵀ‖ := by
    rw [← frobenius_norm_transpose_eq (ρ * K_rᵀ), transpose_mul, transpose_transpose]
  have htr2 : ‖S_B * (K_r * ρᵀ)‖ = ‖ρ * K_rᵀ * S_Bᵀ‖ := by
    rw [← frobenius_norm_transpose_eq (ρ * K_rᵀ * S_Bᵀ)]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hleft := oneSided_sketching_residual_bound hSB hKr ρᵀ
  rwa [htr1, htr2] at hleft

/-- Probabilistic one-sided right sketching residual bound holding with `μ_B`-probability at least
`1 - δ_B` (`main_rev.tex` line 736). -/
theorem prob_oneSidedRight_sketching_residual_ge {s_B n_B m_B : ℕ} {m d_r : Type*}
    [Fintype m] [Fintype d_r] [DecidableEq d_r]
    {μ_B : Measure (Matrix (Fin s_B) (Fin n_B) ℝ)} {ε_B δ_B : ℝ}
    (hμB : IsSquaredObliviousSubspaceEmbedding μ_B m_B ε_B δ_B) (hmB : m_B ≤ n_B)
    {K_r : Matrix (Fin n_B) d_r ℝ}
    (hKr : Module.finrank ℝ (LinearMap.range K_r.toEuclideanLin) ≤ m_B) (ρ : Matrix m d_r ℝ) :
    1 - δ_B ≤ μ_B.real {S_B : Matrix (Fin s_B) (Fin n_B) ℝ |
      (1 - ε_B) * ‖ρ * K_rᵀ‖ ^ 2 ≤ ‖ρ * K_rᵀ * S_Bᵀ‖ ^ 2 ∧
        ‖ρ * K_rᵀ‖ ≤ oneSidedSketchGamma ε_B * ‖ρ * K_rᵀ * S_Bᵀ‖} := by
  rw [isSquaredObliviousSubspaceEmbedding_iff] at hμB
  rcases hμB with ⟨_, _, _, _, _, hsubB⟩
  obtain ⟨W_B, hWB_le, hWB_dim⟩ := exists_superset_subspace_finrank_eq' _ hKr hmB
  exact (hsubB W_B hWB_dim).trans (measureReal_mono fun _ hSB ↦
    oneSidedRight_sketching_residual_bound hSB hWB_le ρ)

end OneSidedSketchingFactorizations

/-! ### 3. Section 7 adaptive regime switching and inner two-term preconditioning -/

section AdaptiveSwitchingAndInnerPrecond

/-- Residual-norm sketching regime for `(n_A, n_B)` relative to sketching size `s`. -/
inductive SketchRegime : Type
  | exact
  | oneSidedLeft
  | oneSidedRight
  | twoSided
  deriving DecidableEq

/-- Automatic sketching selector (`main_rev.tex` lines 995–1001 & 736) using
`s = 2 * (p * maxrank + q)`. -/
def selectSketchRegime (n_A n_B p maxrank q : ℕ) : SketchRegime :=
  let s := 2 * (p * maxrank + q)
  if n_A < s then
    if n_B < s then .exact else .oneSidedRight
  else
    if n_B < s then .oneSidedLeft else .twoSided

/-- Characterization of the four dimension regimes of `selectSketchRegime`. -/
theorem selectSketchRegime_spec (n_A n_B p maxrank q : ℕ) :
    let s := 2 * (p * maxrank + q)
    (selectSketchRegime n_A n_B p maxrank q = .exact ↔ n_A < s ∧ n_B < s) ∧
      (selectSketchRegime n_A n_B p maxrank q = .oneSidedLeft ↔ s ≤ n_A ∧ n_B < s) ∧
      (selectSketchRegime n_A n_B p maxrank q = .oneSidedRight ↔ n_A < s ∧ s ≤ n_B) ∧
      (selectSketchRegime n_A n_B p maxrank q = .twoSided ↔ s ≤ n_A ∧ s ≤ n_B) := by
  dsimp only [selectSketchRegime]
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp_all

/-- Inner projected linear-system solver choice (`main_rev.tex` line 1006). -/
inductive InnerSolveMethod : Type
  | choleskyDirect
  | precondCG
  deriving DecidableEq

/-- Direct Cholesky on `\mathfrak{T}` when `q_k^2 < 4000`, otherwise preconditioned CG
(`main_rev.tex` line 1006). -/
def selectInnerSolve (q_k : ℕ) : InnerSolveMethod :=
  if q_k ^ 2 < 4000 then .choleskyDirect else .precondCG

@[simp]
theorem selectInnerSolve_cholesky_iff (q_k : ℕ) :
    selectInnerSolve q_k = .choleskyDirect ↔ q_k ^ 2 < 4000 := by
  dsimp only [selectInnerSolve]; split_ifs <;> simp_all

@[simp]
theorem selectInnerSolve_pcg_iff (q_k : ℕ) :
    selectInnerSolve q_k = .precondCG ↔ 4000 ≤ q_k ^ 2 := by
  dsimp only [selectInnerSolve]; split_ifs <;> simp_all

/-- Two-term inner preconditioner operator for PCG on the projected normal system
(`main_rev.tex` line 1009):
`α ↦ (R_lᵀ A₁ᵀ A₁ R_l) α (R_rᵀ B₁ B₁ᵀ R_r) + (R_lᵀ A₂ᵀ A₂ R_l) α (R_rᵀ B₂ B₂ᵀ R_r)`. -/
def innerTwoTermPrecond {m n q_l q_r : Type*} [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r]
    (A₁ A₂ : Matrix m m ℝ) (B₁ B₂ : Matrix n n ℝ)
    (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) :
    Matrix q_l q_r ℝ →ₗ[ℝ] Matrix q_l q_r ℝ where
  toFun α :=
    (R_lᵀ * A₁ᵀ * A₁ * R_l) * α * (R_rᵀ * B₁ * B₁ᵀ * R_r) +
      (R_lᵀ * A₂ᵀ * A₂ * R_l) * α * (R_rᵀ * B₂ * B₂ᵀ * R_r)
  map_add' α β := by
    simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c α := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

@[simp]
theorem innerTwoTermPrecond_apply {m n q_l q_r : Type*}
    [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r]
    (A₁ A₂ : Matrix m m ℝ) (B₁ B₂ : Matrix n n ℝ)
    (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) (α : Matrix q_l q_r ℝ) :
    innerTwoTermPrecond A₁ A₂ B₁ B₂ R_l R_r α =
      (R_lᵀ * A₁ᵀ * A₁ * R_l) * α * (R_rᵀ * B₁ * B₁ᵀ * R_r) +
        (R_lᵀ * A₂ᵀ * A₂ * R_l) * α * (R_rᵀ * B₂ * B₂ᵀ * R_r) := by rfl

/-- Kronecker matrix of `innerTwoTermPrecond`. -/
def innerTwoTermPrecondKronecker {m n q_l q_r : Type*}
    [Fintype m] [Fintype n]
    (A₁ A₂ : Matrix m m ℝ) (B₁ B₂ : Matrix n n ℝ)
    (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) :
    Matrix (q_r × q_l) (q_r × q_l) ℝ :=
  (R_rᵀ * B₁ * B₁ᵀ * R_r) ⊗ₖ (R_lᵀ * A₁ᵀ * A₁ * R_l) +
    (R_rᵀ * B₂ * B₂ᵀ * R_r) ⊗ₖ (R_lᵀ * A₂ᵀ * A₂ * R_l)

theorem vec_innerTwoTermPrecond {m n q_l q_r : Type*}
    [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r]
    (A₁ A₂ : Matrix m m ℝ) (B₁ B₂ : Matrix n n ℝ)
    (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) (α : Matrix q_l q_r ℝ) :
    (innerTwoTermPrecond A₁ A₂ B₁ B₂ R_l R_r α).vec =
      innerTwoTermPrecondKronecker A₁ A₂ B₁ B₂ R_l R_r *ᵥ α.vec := by
  have h1 : (R_rᵀ * B₁ * B₁ᵀ * R_r).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose]
    simp only [Matrix.mul_assoc]
  have h2 : (R_rᵀ * B₂ * B₂ᵀ * R_r).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hrewrite : ∀ (M_l : Matrix q_l q_l ℝ) (M_r : Matrix q_r q_r ℝ),
      M_r.IsSymm → (M_l * α * M_r).vec = (M_r ⊗ₖ M_l) *ᵥ α.vec := fun M_l M_r hsym ↦ by
    conv_lhs => rw [← hsym.eq]
    exact vec_mul_transpose_eq_kronecker_mulVec M_l α M_r
  rw [innerTwoTermPrecond_apply, vec_add, hrewrite _ _ h1, hrewrite _ _ h2,
    innerTwoTermPrecondKronecker, add_mulVec]

/-- Exact quadratic-form energy `⟪α, 𝒫(α)⟫_ℝ = ‖A₁ (R_l α R_rᵀ) B₁‖_F^2 + ‖A₂ (R_l α R_rᵀ) B₂‖_F^2`
for `innerTwoTermPrecond`. -/
theorem frobenius_inner_innerTwoTermPrecond {m n q_l q_r : Type*}
    [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r]
    (A₁ A₂ : Matrix m m ℝ) (B₁ B₂ : Matrix n n ℝ)
    (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) (α β : Matrix q_l q_r ℝ) :
    ⟪α, innerTwoTermPrecond A₁ A₂ B₁ B₂ R_l R_r β⟫_ℝ =
      ⟪A₁ * (R_l * α * R_rᵀ) * B₁, A₁ * (R_l * β * R_rᵀ) * B₁⟫_ℝ +
        ⟪A₂ * (R_l * α * R_rᵀ) * B₂, A₂ * (R_l * β * R_rᵀ) * B₂⟫_ℝ := by
  rw [innerTwoTermPrecond_apply, inner_add_right]
  have hterm : ∀ (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ),
      ⟪α, (R_lᵀ * A_iᵀ * A_i * R_l) * β * (R_rᵀ * B_i * B_iᵀ * R_r)⟫_ℝ =
        ⟪A_i * (R_l * α * R_rᵀ) * B_i, A_i * (R_l * β * R_rᵀ) * B_i⟫_ℝ := fun A_i B_i ↦ by
    have h1 : (R_lᵀ * A_iᵀ * A_i * R_l) * β * (R_rᵀ * B_i * B_iᵀ * R_r) =
        R_lᵀ * (A_iᵀ * (A_i * (R_l * β * R_rᵀ) * B_i) * B_iᵀ) * R_r := by
      simp only [Matrix.mul_assoc]
    rw [h1, ← frobenius_inner_twoSided_mul]
    symm
    rw [frobenius_inner_mul_right, frobenius_inner_mul_left]
    simp only [Matrix.mul_assoc]
  rw [hterm A₁ B₁, hterm A₂ B₂]

/-- Whenever `R_l`, `R_r` have full column rank and at least one pair `(A₁, B₁)` or `(A₂, B₂)` is
invertible, `innerTwoTermPrecond` is bijective and `innerTwoTermPrecondKronecker` is `PosDef`. -/
theorem posDef_innerTwoTermPrecond_kronecker {m n q_l q_r : Type*}
    [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r] [DecidableEq m] [DecidableEq n]
    (A₁ A₂ : Matrix m m ℝ) (B₁ B₂ : Matrix n n ℝ)
    {R_l : Matrix m q_l ℝ} {R_r : Matrix n q_r ℝ}
    (hRl : Function.Injective R_l.mulVec) (hRr : Function.Injective R_r.mulVec)
    (hInv : (IsUnit A₁ ∧ IsUnit B₁) ∨ (IsUnit A₂ ∧ IsUnit B₂)) :
    (innerTwoTermPrecondKronecker A₁ A₂ B₁ B₂ R_l R_r).PosDef ∧
      Function.Bijective (innerTwoTermPrecond A₁ A₂ B₁ B₂ R_l R_r) := by
  have hpos : ∀ α : Matrix q_l q_r ℝ, α ≠ 0 →
      0 < ⟪α, innerTwoTermPrecond A₁ A₂ B₁ B₂ R_l R_r α⟫_ℝ := by
    intro α hα
    rw [frobenius_inner_innerTwoTermPrecond, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    have hmul : R_l * α * R_rᵀ ≠ 0 := fun h0 ↦
      hα (twoSidedMul_injective hRl hRr (by simp [h0]))
    have hterm_pos : ∀ (A_i : Matrix m m ℝ) (B_i : Matrix n n ℝ),
        IsUnit A_i → IsUnit B_i → 0 < ‖A_i * (R_l * α * R_rᵀ) * B_i‖ ^ 2 :=
      fun A_i B_i ⟨uA, hA⟩ ⟨uB, hB⟩ ↦ by
      subst hA hB
      have hne : (uA : Matrix m m ℝ) * (R_l * α * R_rᵀ) * (uB : Matrix n n ℝ) ≠ 0 := by
        intro hz
        have h1 := congr_arg ((↑(uA⁻¹) : Matrix m m ℝ) * · * (↑(uB⁻¹) : Matrix n n ℝ)) hz
        simp only [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc] at h1
        have h2 : (↑(uA⁻¹) : Matrix m m ℝ) * (uA : Matrix m m ℝ) * (R_l * α * R_rᵀ) *
            ((uB : Matrix n n ℝ) * (↑(uB⁻¹) : Matrix n n ℝ)) = R_l * α * R_rᵀ := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
            ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        exact hmul (h2 ▸ by simpa only [Matrix.mul_assoc] using h1)
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    rcases hInv with ⟨hA₁, hB₁⟩ | ⟨hA₂, hB₂⟩
    · linarith [hterm_pos A₁ B₁ hA₁ hB₁, sq_nonneg ‖A₂ * (R_l * α * R_rᵀ) * B₂‖]
    · linarith [hterm_pos A₂ B₂ hA₂ hB₂, sq_nonneg ‖A₁ * (R_l * α * R_rᵀ) * B₁‖]
  refine ⟨?_, bijective_of_frobenius_inner_pos hpos⟩
  rw [posDef_kronecker_iff_frobenius_inner (vec_innerTwoTermPrecond A₁ A₂ B₁ B₂ R_l R_r)]
  refine ⟨fun α β ↦ ?_, hpos⟩
  simp only [frobenius_inner_innerTwoTermPrecond, real_inner_comm]

end AdaptiveSwitchingAndInnerPrecond

/-! ### 4. Section 7.1 Convection-diffusion benchmark and two-term preconditioner -/

section ConvectionDiffusionBenchmark

/-- Separable recirculating wind coefficient `ϕ₁(x) = 1 - x²` (`main_rev.tex` line 1025). -/
def windPhi1 (x : ℝ) : ℝ := 1 - x ^ 2

/-- Separable recirculating wind coefficient `ψ₁(y) = 2 y` (`main_rev.tex` line 1025). -/
def windPsi1 (y : ℝ) : ℝ := 2 * y

/-- Separable recirculating wind coefficient `ϕ₂(x) = -2 x` (`main_rev.tex` line 1025). -/
def windPhi2 (x : ℝ) : ℝ := -2 * x

/-- Separable recirculating wind coefficient `ψ₂(y) = 1 - y²` (`main_rev.tex` line 1025). -/
def windPsi2 (y : ℝ) : ℝ := 1 - y ^ 2

/-- Separable recirculating wind field `w(x, y) = (2 y (1 - x²), -2 x (1 - y²))`
(`main_rev.tex` line 1025). -/
def windField (x y : ℝ) : ℝ × ℝ :=
  (windPhi1 x * windPsi1 y, windPhi2 x * windPsi2 y)

theorem windField_eq (x y : ℝ) :
    windField x y = (2 * y * (1 - x ^ 2), -2 * x * (1 - y ^ 2)) := by
  simp only [windField, windPhi1, windPsi1, windPhi2, windPsi2]
  apply Prod.ext <;> ring

/-- The recirculating wind field `windField` is divergence-free:
`∂_x w₁ + ∂_y w₂ = -4 x y + 4 x y = 0`. -/
theorem windField_div_free (x y : ℝ) :
    HasDerivAt (fun t ↦ (windField t y).1) (-4 * x * y) x ∧
      HasDerivAt (fun t ↦ (windField x t).2) (4 * x * y) y ∧
      (-4 * x * y + 4 * x * y = 0) := by
  refine ⟨?_, ?_, by ring⟩
  · have h1sub := HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_pow 2 x)
    have h1 := HasDerivAt.mul h1sub (hasDerivAt_const x (2 * y))
    convert h1 using 1
    · ext t; simp [windField, windPhi1, windPsi1]
    · norm_num; ring
  · have h2sub := HasDerivAt.sub (hasDerivAt_const y (1 : ℝ)) (hasDerivAt_pow 2 y)
    have h2 := HasDerivAt.mul (hasDerivAt_const y (-2 * x)) h2sub
    convert h2 using 1
    · ext t; simp [windField, windPhi2, windPsi2]
    · norm_num; ring

/-- Standard 1D centered first-order finite-difference matrix `(1 / (2h)) tridiag(-1, 0, 1)`
on `N` interior grid points (`main_rev.tex` lines 1027–1029). -/
def fdCenteredDiff1D (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 = j then 1 / (2 * h)
    else if (j : ℕ) + 1 = i then -(1 / (2 * h))
    else 0

/-- `fdCenteredDiff1D N h` is skew-symmetric:
`(fdCenteredDiff1D N h)ᵀ = -(fdCenteredDiff1D N h)`. -/
theorem isSkew_fdCenteredDiff1D (N : ℕ) (h : ℝ) :
    (fdCenteredDiff1D N h)ᵀ = -(fdCenteredDiff1D N h) := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, fdCenteredDiff1D, Matrix.of_apply]
  by_cases h1 : (j : ℕ) + 1 = i <;> by_cases h2 : (i : ℕ) + 1 = j
  · omega
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Left coefficient family `![A₁, 1, Φ₁ * E₁, Φ₂]` of `\label{eq:convdiff}`
(`main_rev.tex` line 1029). -/
def convDiffLeft {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ Φ₁ E₁ Φ₂ : Matrix n n ℝ) : Fin 4 → Matrix n n ℝ :=
  ![A₁, 1, Φ₁ * E₁, Φ₂]

/-- Right coefficient family `![1, B₂, Ψ₁, E₂ * Ψ₂]` of `\label{eq:convdiff}`
(`main_rev.tex` line 1029). -/
def convDiffRight {n : Type*} [Fintype n] [DecidableEq n]
    (B₂ Ψ₁ E₂ Ψ₂ : Matrix n n ℝ) : Fin 4 → Matrix n n ℝ :=
  ![1, B₂, Ψ₁, E₂ * Ψ₂]

/-- Four-term convection-diffusion matrix operator
`X ↦ A₁ X + X B₂ + (Φ₁ E₁) X Ψ₁ + Φ₂ X (E₂ Ψ₂)` (`\label{eq:convdiff}`, `main_rev.tex`
line 1029). -/
def convDiffOp {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ B₂ Φ₁ E₁ Ψ₁ Φ₂ E₂ Ψ₂ : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
  multitermSylvesterMap (convDiffLeft A₁ Φ₁ E₁ Φ₂) (convDiffRight B₂ Ψ₁ E₂ Ψ₂)

@[simp]
theorem convDiffOp_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ B₂ Φ₁ E₁ Ψ₁ Φ₂ E₂ Ψ₂ X : Matrix n n ℝ) :
    convDiffOp A₁ B₂ Φ₁ E₁ Ψ₁ Φ₂ E₂ Ψ₂ X =
      A₁ * X + X * B₂ + (Φ₁ * E₁) * X * Ψ₁ + Φ₂ * X * (E₂ * Ψ₂) := by
  simp only [convDiffOp, multitermSylvesterMap_apply, Fin.sum_univ_four,
    convDiffLeft, convDiffRight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_mul, Matrix.mul_one]
  abel

/-- Two-term diffusion preconditioner `𝒫 : X ↦ A₁ X + X B₂` (`\label{eq:precond}`,
`main_rev.tex` line 1035). -/
def convDiffPrecond {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₁ : Matrix m m ℝ) (B₂ : Matrix n n ℝ) : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ :=
  twoTermPrecond A₁ 1 1 B₂

@[simp]
theorem convDiffPrecond_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₁ : Matrix m m ℝ) (B₂ : Matrix n n ℝ) (X : Matrix m n ℝ) :
    convDiffPrecond A₁ B₂ X = A₁ * X + X * B₂ := by
  simp [convDiffPrecond]

theorem convDiffPrecond_eq_sylvesterMap {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₁ : Matrix m m ℝ) (B₂ : Matrix n n ℝ) :
    convDiffPrecond A₁ B₂ = sylvesterMap A₁ (-B₂) := by
  ext X i j; simp [sylvesterMap_apply, sub_neg_eq_add]

/-- Whenever `A₁.PosDef` and `B₂.PosDef`, the two-term diffusion preconditioner
`convDiffPrecond A₁ B₂` has `PosDef` and strictly accretive Kronecker matrix and is bijective. -/
theorem posDef_convDiffPrecond_kronecker {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A₁ : Matrix m m ℝ} {B₂ : Matrix n n ℝ} (hA₁ : A₁.PosDef) (hB₂ : B₂.PosDef) :
    ((1 : Matrix n n ℝ) ⊗ₖ A₁ + B₂ᵀ ⊗ₖ (1 : Matrix m m ℝ)).PosDef ∧
      ((1 : Matrix n n ℝ) ⊗ₖ A₁ + B₂ᵀ ⊗ₖ (1 : Matrix m m ℝ)).IsStrictlyAccretive ∧
      Function.Bijective (convDiffPrecond A₁ B₂) := by
  have hA₁_s : A₁.IsSymm := isHermitian_iff_isSymm.mp hA₁.isHermitian
  have hB₂_s : B₂.IsSymm := isHermitian_iff_isSymm.mp hB₂.isHermitian
  have hL_pd : ∀ X : Matrix m n ℝ, X ≠ 0 → 0 < ⟪X, convDiffPrecond A₁ B₂ X⟫_ℝ := by
    intro X hX
    rw [convDiffPrecond_apply, inner_add_right]
    have h1 : ⟪X, A₁ * X⟫_ℝ = ∑ j : n, (fun i ↦ X i j) ⬝ᵥ (A₁ *ᵥ (fun i ↦ X i j)) := by
      rw [frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dotProduct, mulVec, Matrix.mul_apply]
    have h2 : ⟪X, X * B₂⟫_ℝ = ∑ i : m, (X i) ⬝ᵥ (B₂ *ᵥ (X i)) := by
      rw [frobenius_real_inner_eq_sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dotProduct, mulVec, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcol : (∑ x : n, X i x * B₂ x j) = ∑ x : n, B₂ j x * X i x :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← hB₂_s.apply x j]; ring
      rw [hcol, mul_comm]
    have hne : ∃ i₀ j₀, X i₀ j₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hX (Matrix.ext fun i j ↦ hall i j)
    rcases hne with ⟨i₀, j₀, hij⟩
    have hcol0 : (fun i ↦ X i j₀) ≠ 0 := fun h ↦ hij (congr_fun h i₀)
    have hpos1 : 0 < ⟪X, A₁ * X⟫_ℝ := by
      rw [h1]
      refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · have := hA₁.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ X i j)
        simpa only [star_trivial] using this
      · have := hA₁.dotProduct_mulVec_pos hcol0
        simpa only [star_trivial] using this
    have hnonneg2 : 0 ≤ ⟪X, X * B₂⟫_ℝ := by
      rw [h2]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have := hB₂.posSemidef.dotProduct_mulVec_nonneg (X i)
      simpa only [star_trivial] using this
    linarith
  have hvec : ∀ X : Matrix m n ℝ, (convDiffPrecond A₁ B₂ X).vec =
      ((1 : Matrix n n ℝ) ⊗ₖ A₁ + B₂ᵀ ⊗ₖ (1 : Matrix m m ℝ)) *ᵥ X.vec := fun X ↦ by
    have hnk : (-B₂ᵀ) ⊗ₖ (1 : Matrix m m ℝ) = -(B₂ᵀ ⊗ₖ (1 : Matrix m m ℝ)) := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]
    rw [convDiffPrecond_eq_sylvesterMap, vec_sylvesterMap, transpose_neg, hnk, sub_neg_eq_add]
  have hPD : ((1 : Matrix n n ℝ) ⊗ₖ A₁ + B₂ᵀ ⊗ₖ (1 : Matrix m m ℝ)).PosDef := by
    rw [posDef_kronecker_iff_frobenius_inner hvec]
    refine ⟨fun X Y ↦ ?_, hL_pd⟩
    simp only [convDiffPrecond_apply, inner_add_left, inner_add_right]
    rw [frobenius_inner_mul_left A₁ X Y, hA₁_s.eq, frobenius_inner_mul_right X B₂ Y, hB₂_s.eq]
  refine ⟨hPD, hPD.isStrictlyAccretive, bijective_of_frobenius_inner_pos hL_pd⟩

/-- Non-vacuous `2 × 2` centered-FD convection-diffusion witness (`N = 2`, `h = 2/3`, nodes
`±1/3` in `(-1, 1)²`) for every `ν > 0` (`main_rev.tex` lines 1018, 1033): `A₁, B₂` are
`ν • Matrix.dirichletLaplacian1D 2 (2/3)` (`PosDef`), `E₁` is `fdCenteredDiff1D 2 (2/3)`,
`E₂ = E₁ᵀ` (skew-symmetric), the full 4-term Kronecker matrix `𝒜` is nonsymmetric and strictly
accretive (hence `convDiffOp` is uniquely solvable), and `convDiffPrecond A₁ B₂` has `PosDef`
Kronecker matrix. -/
theorem exists_convDiff_fd_witness {ν : ℝ} (hν : 0 < ν) :
    let h : ℝ := 2 / 3
    let nodes : Fin 2 → ℝ := ![-1 / 3, 1 / 3]
    let A₁ := ν • Matrix.dirichletLaplacian1D 2 h
    let B₂ := ν • Matrix.dirichletLaplacian1D 2 h
    let E₁ := fdCenteredDiff1D 2 h
    let E₂ := (fdCenteredDiff1D 2 h)ᵀ
    let Φ₁ := Matrix.diagonal (windPhi1 ∘ nodes)
    let Ψ₁ := Matrix.diagonal (windPsi1 ∘ nodes)
    let Φ₂ := Matrix.diagonal (windPhi2 ∘ nodes)
    let Ψ₂ := Matrix.diagonal (windPsi2 ∘ nodes)
    let 𝒜 := multitermSylvesterKronecker (convDiffLeft A₁ Φ₁ E₁ Φ₂) (convDiffRight B₂ Ψ₁ E₂ Ψ₂)
    A₁.PosDef ∧ B₂.PosDef ∧ E₂ = -E₁ ∧
      𝒜.IsStrictlyAccretive ∧ ¬ 𝒜.IsSymm ∧
      Function.Bijective (convDiffOp A₁ B₂ Φ₁ E₁ Ψ₁ Φ₂ E₂ Ψ₂) ∧
      Function.Bijective (convDiffPrecond A₁ B₂) := by
  dsimp only
  set h : ℝ := 2 / 3
  set nodes : Fin 2 → ℝ := ![-1 / 3, 1 / 3]
  set A₁ := ν • Matrix.dirichletLaplacian1D 2 h
  set B₂ := ν • Matrix.dirichletLaplacian1D 2 h
  set E₁ := fdCenteredDiff1D 2 h
  set E₂ := (fdCenteredDiff1D 2 h)ᵀ
  set Φ₁ := Matrix.diagonal (windPhi1 ∘ nodes)
  set Ψ₁ := Matrix.diagonal (windPsi1 ∘ nodes)
  set Φ₂ := Matrix.diagonal (windPhi2 ∘ nodes)
  set Ψ₂ := Matrix.diagonal (windPsi2 ∘ nodes)
  set 𝒜 := multitermSylvesterKronecker (convDiffLeft A₁ Φ₁ E₁ Φ₂) (convDiffRight B₂ Ψ₁ E₂ Ψ₂)
  have hh : h ≠ 0 := by norm_num [h]
  have hA₁ : A₁.PosDef := (Matrix.posDef_dirichletLaplacian1D 2 hh).smul hν
  have hB₂ : B₂.PosDef := hA₁
  have hE₁_skew : E₁ᵀ = -E₁ := isSkew_fdCenteredDiff1D 2 h
  have hE₂ : E₂ = -E₁ := hE₁_skew
  obtain ⟨hPrecPD, _, hPrecBij⟩ := posDef_convDiffPrecond_kronecker hA₁ hB₂
  have hΦ₁_eq : Φ₁ = (8 / 9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ₁, nodes, windPhi1] <;> norm_num
  have hΨ₂_eq : Ψ₂ = (8 / 9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ₂, nodes, windPsi2] <;> norm_num
  let M₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Ψ₁ᵀ ⊗ₖ (Φ₁ * E₁)
  let M₃ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (E₂ * Ψ₂)ᵀ ⊗ₖ Φ₂
  have hM₂_skew : M₂ᵀ = -M₂ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [M₂, transpose_kronecker, Ψ₁, diagonal_transpose,
      kroneckerMap_apply, Matrix.neg_apply, hΦ₁_eq, Matrix.smul_mul, Matrix.one_mul,
      transpose_smul, hE₁_skew, Matrix.smul_apply, smul_eq_mul, mul_neg]
  have hM₃_skew : M₃ᵀ = -M₃ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [M₃, transpose_kronecker, Φ₂, diagonal_transpose, kroneckerMap_apply,
      Matrix.neg_apply, hΨ₂_eq, Matrix.mul_smul, Matrix.mul_one, transpose_smul, hE₂,
      transpose_neg, hE₁_skew, neg_neg, Matrix.smul_apply, smul_eq_mul, neg_mul]
    ring
  have hskew_quad : ∀ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      Mᵀ = -M → ∀ v : Fin 2 × Fin 2 → ℝ, v ⬝ᵥ (M *ᵥ v) = 0 := fun M hM v ↦ by
    have h1 : v ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [hM, neg_mulVec, neg_dotProduct, dotProduct_comm (M *ᵥ v) v] at h1
    linarith
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A₁ + B₂ᵀ ⊗ₖ 1
  have h𝒜_eq : 𝒜 = P + (M₂ + M₃) := by
    simp only [𝒜, multitermSylvesterKronecker_def, Fin.sum_univ_four, convDiffLeft,
      convDiffRight, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, transpose_one, P, M₂, M₃]
    abel
  have h𝒜_acc : 𝒜.IsStrictlyAccretive := by
    rw [isStrictlyAccretive_real_iff_dotProduct]
    intro v hv
    have hM23 : v ⬝ᵥ ((M₂ + M₃) *ᵥ v) = 0 := by
      rw [add_mulVec, dotProduct_add, hskew_quad M₂ hM₂_skew v, hskew_quad M₃ hM₃_skew v,
        add_zero]
    rw [h𝒜_eq, add_mulVec, dotProduct_add, hM23, add_zero]
    have := hPrecPD.dotProduct_mulVec_pos hv
    simpa only [star_trivial] using this
  have h𝒜_ns : ¬ 𝒜.IsSymm := by
    intro hsym
    have hent := congr_fun (congr_fun hsym.eq (0, 0)) (0, 1)
    rw [transpose_apply] at hent
    have hprec_sym : P.IsSymm := isHermitian_iff_isSymm.mp hPrecPD.isHermitian
    have hps : P (0, 1) (0, 0) = P (0, 0) (0, 1) := hprec_sym.apply (0, 1) (0, 0)
    have hm2_01 : M₂ (0, 1) (0, 0) = (4 / 9 : ℝ) := by
      simp [M₂, kroneckerMap_apply, Ψ₁, hΦ₁_eq, E₁, fdCenteredDiff1D, nodes, windPsi1, h]
      norm_num
    have hm2_10 : M₂ (0, 0) (0, 1) = (-4 / 9 : ℝ) := by
      simp [M₂, kroneckerMap_apply, Ψ₁, hΦ₁_eq, E₁, fdCenteredDiff1D, nodes, windPsi1, h]
      norm_num
    have hm3_01 : M₃ (0, 1) (0, 0) = 0 := by
      simp [M₃, kroneckerMap_apply, Φ₂]
    have hm3_10 : M₃ (0, 0) (0, 1) = 0 := by
      simp [M₃, kroneckerMap_apply, Φ₂]
    rw [h𝒜_eq] at hent
    simp only [Matrix.add_apply] at hent
    linarith
  exact ⟨hA₁, hB₂, hE₂, h𝒜_acc, h𝒜_ns,
    bijective_multitermSylvesterMap_of_strictlyAccretive h𝒜_acc, hPrecBij⟩

end ConvectionDiffusionBenchmark

end Papers.arxiv_2605_01276
