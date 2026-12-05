module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_22084.AsymptoticAndEigenvectorBounds
public import Papers.arxiv_2602_22084.BlockDiagonalBounds
public import Papers.arxiv_2602_22084.GenericPerturbation

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Concrete Matrix Counterexample Witnesses for Eigenvalue, Generic, and Block-Diagonal Errata

This module formalizes concrete matrix counterexamples (on genuine real and complex matrices
satisfying all standing assumptions of the preprint) together with repaired-bound verifications
for the compiled-TeX discrepancies in Sections 3, 4, and 5 of Francesco Hrobat and Yuji
Nakatsukasa, *Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices*
(`arXiv:2602.22084`). Singular-value and Jordan-block errata witnesses live in
`Papers.arxiv-2602.22084.SVDJordanErrataWitnesses`.

## Main declarations

- `thm_boundeige2_rhs_counterexample`: `2 × 2` real witness showing that replacing `1 - 2 * ρ₀`
  by `1 - ρ₀` in the numerator of the second eigenvalue bound reverses the inequality between
  the middle bound (`1 / 12`) and the right-hand side (`13 / 160`) at `t = 1`, while the
  repaired `1 - 2 * ρ₀` right-hand side equals `1 / 12` and bounds `|eigBranchVal d E 0 1 - d 0|`.
- `thm_blkdiag_static_subspace_counterexample`: `2 × 2` real block-diagonal witness at `t = 0`
  showing that the static approximating subspace `approxSubspace B₂ 1` fails the quadratic bound
  (`1 / 90 < ‖x - (approxSubspace B₂ 1).starProjection x‖`), while the `t`-dependent subspace
  `approxSubspace B₂ (0 : ℝ)` satisfies `‖x - (approxSubspace B₂ (0 : ℝ)).starProjection x‖ ≤ 0`
  by `norm_sub_starProjection_approxSubspace_cluster`.
- `sub_d1notidentity_denominator_counterexample`: `3 × 3` real block-diagonal witness with
  non-scalar `D₁` showing that retaining `gap - ‖E‖` in the denominator fails (`1128 / 2419 < ‖r‖`
  with `‖r‖ ^ 2 = 1024 / 3281`), while the repaired denominator `gap - ‖E‖ - Δ / 2` in
  `norm_blockResidual_le_of_diag_ball` yields valid bounds.
- `thm_boundeigenvec_abs_delta_counterexample`: `3 × 3` real witness showing that omitting the
  absolute value bars around `Δ(t)` in the denominator of the first-order eigenvector residual
  bound causes the printed right-hand side to fall strictly below `‖r₀^{(1)}(1)‖`, while the
  repaired `|Δ(t)|` bound `norm_eigResidual1_le_sharp` holds.
- `thm_boundeigenvec_complex_nonreal_delta`: `2 × 2` complex witness inside `3 * ‖E‖ < η₀` whose
  perturbed eigenvalue shift `Δ(1) = eigBranchVal d E 0 1 - d 0` has nonzero imaginary part, so
  `1 - (Δ(t) + t ‖E‖) / η₀` is not real over `ℂ`.
- `sec_gener_residual_errata_counterexample`: `2 × 2` real generic-perturbation witness showing
  that (a) the printed zeroth-order residual identity omits `Π₀` and inverts both `t`-term signs
  while `diagonal_sub_mulVec_eigResidual0_gener` holds identically, and (b) the printed `+` sign
  on `t ^ 2 * E 0 0 * (D - d 0 • 1)⁻¹ B(:, 0)` leaves an `O(t ^ 2)` residual (not `O(t ^ 3)`),
  whereas the repaired `genEigResidual2` residual is `O(t ^ 3)` as `t → 0`.

## Source correspondence

- `main.tex` (`arXiv:2602.22084`):
  - Line 435: `thm_boundeigenvec_abs_delta_counterexample`,
    `thm_boundeigenvec_complex_nonreal_delta`.
  - Line 702: `thm_boundeige2_rhs_counterexample`.
  - Lines 767 and 775: `sec_gener_residual_errata_counterexample`.
  - Lines 849–878: `thm_blkdiag_static_subspace_counterexample`.
  - Lines 881–891: `sub_d1notidentity_denominator_counterexample`.

## Formalization Notes

All six witnesses in this module formalize concrete counterexamples and repaired bounds for the
compiled-TeX discrepancies in Sections 3–5 documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_22084

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology ComplexOrder
open Filter

private lemma l2_opNorm_le_of_sq_le {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : EuclideanSpace 𝕜 n,
      ∑ i, ‖(A *ᵥ v.ofLp) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖v j‖ ^ 2) :
    ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  simpa only [mul_pow, EuclideanSpace.norm_sq_eq, LinearEquiv.trans_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply] using h v

/-! ### Witness 1: Second Inequality of Non-Asymptotic Eigenvalue Bound -/

/-- Counterexample witness for the second inequality in the non-asymptotic eigenvalue bound
(`main.tex` line 702): on `Fin 2` over `ℝ` with `d = ![0, 1]` and off-diagonal perturbation `E`
of entry `1 / 5`, we have `ρ₀ = 1 / 5 < 1 / 3`, the middle bound at `t = 1` equals `1 / 12`, and
the claimed right-hand side with `1 - ρ₀` equals `13 / 160 < 1 / 12`, whereas the repaired
right-hand side with `1 - 2 * ρ₀` equals `1 / 12` and bounds `|eigBranchVal d E 0 1 - d 0|`. -/
theorem thm_boundeige2_rhs_counterexample :
    let d : Fin 2 → ℝ := ![0, 1]
    let E : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 / 5
    let B := canonicalCommutatorPartner d E
    let eta0 := eigGap d 0
    let rho0 := ‖E‖ / eta0
    let bRow := ‖rowVec B 0‖
    let bCol := ‖colVec B 0‖
    let midBound :=
      (1 ^ 2 * ‖E‖ * ((bRow + bCol) / 2) +
        (1 ^ 3 * ‖E‖ * bRow * bCol) / (3 * (1 - 2 * ‖E‖ / eta0))) /
      (1 - 2 * ‖E‖ / eta0 - (bRow * bCol) / (1 - 2 * ‖E‖ / eta0))
    let claimedRhs :=
      (1 ^ 2 * ‖E‖ * (rho0 + (1 / 3 : ℝ) * (rho0 ^ 2 / (1 - rho0)))) /
      (1 - 2 * rho0 - rho0 ^ 2 / (1 - 2 * rho0))
    let repairedRhs :=
      (1 ^ 2 * ‖E‖ * (rho0 + (1 / 3 : ℝ) * (rho0 ^ 2 / (1 - 2 * rho0)))) /
      (1 - 2 * rho0 - rho0 ^ 2 / (1 - 2 * rho0))
    Pairwise (fun a b ↦ d a ≠ d b) ∧
    (∀ j, E j j = 0) ∧
    eta0 = 1 ∧
    ‖E‖ = 1 / 5 ∧
    rho0 = 1 / 5 ∧
    rho0 < 1 / 3 ∧
    bRow = 1 / 5 ∧
    bCol = 1 / 5 ∧
    midBound = 1 / 12 ∧
    claimedRhs = 13 / 160 ∧
    claimedRhs < midBound ∧
    repairedRhs = 1 / 12 ∧
    midBound ≤ repairedRhs ∧
    |eigBranchVal d E 0 1 - d 0| ≤ repairedRhs := by
  intro d E B eta0 rho0 bRow bCol midBound claimedRhs repairedRhs
  have hd : Pairwise (fun a b ↦ d a ≠ d b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [d]
  have hE_diag : ∀ j, E j j = 0 := fun j ↦ by simp [E]
  have heta0 : eta0 = 1 := by
    have hsub : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    simp only [eta0, eigGap_def, hsub, Finset.inf'_singleton, d]
    norm_num
  have hE_norm : ‖E‖ = 1 / 5 := by
    refine le_antisymm ?_ ?_
    · refine l2_opNorm_le_of_sq_le (by norm_num) fun v ↦ ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        ↓reduceIte, zero_mul, zero_add, Fin.isValue, Fin.reduceEq, add_zero, Real.norm_eq_abs,
        sq_abs, mul_pow]
      nlinarith
    · have h01 := Matrix.norm_apply_le_l2_opNorm E 0 1
      simpa [E] using h01
  have hrho0 : rho0 = 1 / 5 := by simp [rho0, hE_norm, heta0]
  have hbRow : bRow = 1 / 5 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    dsimp only [bRow]
    simp [B, rowVec_apply, canonicalCommutatorPartner_apply, E, d]
  have hbCol : bCol = 1 / 5 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    dsimp only [bCol]
    simp [B, colVec_apply, canonicalCommutatorPartner_apply, E, d]
  have hmid : midBound = 1 / 12 := by
    dsimp only [midBound]
    rw [hE_norm, heta0, hbRow, hbCol]
    norm_num
  have hclaimed : claimedRhs = 13 / 160 := by
    dsimp only [claimedRhs]
    rw [hE_norm, hrho0]
    norm_num
  have hrep : repairedRhs = 1 / 12 := by
    dsimp only [repairedRhs]
    rw [hE_norm, hrho0]
    norm_num
  have hbranch : |eigBranchVal d E 0 1 - d 0| ≤ repairedRhs := by
    have h4 : 4 * ‖E‖ ≤ eigGap d 0 := by
      change 4 * ‖E‖ ≤ eta0
      rw [hE_norm, heta0]
      norm_num
    have hq := norm_eigBranchVal_quartic_remainder_le hd hE_diag 0 h4
      ⟨zero_le_one, le_rfl⟩
    change ‖eigBranchVal d E 0 1 - (d 0 + (1 : ℝ) ^ 2 * ⟪rowVec B 0, colVec E 0⟫_ℝ -
        (1 : ℝ) ^ 3 * ⟪rowVec B 0, WithLp.toLp 2 (E *ᵥ (colVec B 0).ofLp)⟫_ℝ)‖ ≤
      (8 / eta0 ^ 3) * (|(1 : ℝ)| * ‖E‖) ^ 4 at hq
    have hin1 : ⟪rowVec B 0, colVec E 0⟫_ℝ = -1 / 25 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, B,
        rowVec_apply, colVec_apply, canonicalCommutatorPartner_apply, E, d, Matrix.of_apply,
        ↓reduceIte, mul_zero, zero_add, Fin.isValue, Fin.reduceEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]
      norm_num
    have hin2 : ⟪rowVec B 0, WithLp.toLp 2 (E *ᵥ (colVec B 0).ofLp)⟫_ℝ = 0 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, B, rowVec_apply, colVec_apply,
        canonicalCommutatorPartner_apply, Matrix.mulVec, dotProduct, E, d]
    rw [hin1, hin2, hE_norm, heta0, Real.norm_eq_abs] at hq
    norm_num at hq
    have hsub : |eigBranchVal d E 0 1 - d 0| - (1 / 25 : ℝ) ≤
        |eigBranchVal d E 0 1 - (d 0 + -(1 / 25 : ℝ))| := by
      have htri := abs_sub_abs_le_abs_sub (eigBranchVal d E 0 1 - d 0) (-1 / 25 : ℝ)
      have heq1 : eigBranchVal d E 0 1 - d 0 - (-1 / 25 : ℝ) =
          eigBranchVal d E 0 1 - (d 0 + -(1 / 25 : ℝ)) := by ring
      have heq2 : |(-1 / 25 : ℝ)| = 1 / 25 := by norm_num
      rw [heq1, heq2] at htri
      exact htri
    rw [hrep]
    linarith
  refine ⟨hd, hE_diag, heta0, hE_norm, hrho0, by linarith, hbRow, hbCol,
    hmid, hclaimed, by linarith, hrep, by linarith, hbranch⟩

/-! ### Witness 2: Static Subspace in Block-Diagonal Eigenspace Bound -/

/-- Counterexample witness for the static approximating subspace at `t ≠ 1` (`main.tex` lines
849–878): on `Fin 1 ⊕ Fin 1` over `ℝ` with `lam1 = 0`, `d2 = ![1]`, and `E₂ = B₂ = diag(1 / 10)`,
at `t = 0` the normalized upper-left eigenvector `x = [1, 0]` has distance `> 1 / 90` to
`approxSubspace B₂ 1`, whereas `norm_sub_starProjection_approxSubspace_cluster` bounds the distance
to `approxSubspace B₂ (0 : ℝ)` by `0`. -/
theorem thm_blkdiag_static_subspace_counterexample :
    let lam1 : ℝ := 0
    let d2 : Fin 1 → ℝ := ![1]
    let E₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let E₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (1 / 10 : ℝ)
    let B₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (1 / 10 : ℝ)
    let D := Matrix.fromBlocks (lam1 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (Matrix.diagonal d2)
    let E := Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) E₁ E₂ 0
    let gap := blockSpectralGap lam1 d2
    let x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
    E₂ = Matrix.diagonal d2 * B₂ - B₂ * (lam1 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    ‖E‖ = 1 / 10 ∧
    ‖E‖ < gap / 2 ∧
    ‖x‖ = 1 ∧
    (D + (0 : ℝ) • E) *ᵥ x.ofLp = lam1 • x.ofLp ∧
    ‖B₂‖ * ‖E‖ / (gap - ‖E‖) = 1 / 90 ∧
    ‖B₂‖ * ‖E‖ / (gap - ‖E‖) < ‖x - (approxSubspace B₂ 1).starProjection x‖ ∧
    ‖x - (approxSubspace B₂ (0 : ℝ)).starProjection x‖ ≤ 0 := by
  intro lam1 d2 E₁ E₂ B₂ D E gap x
  have hE₂ : E₂ = Matrix.diagonal d2 * B₂ - B₂ * (lam1 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [E₂, B₂, d2, lam1]
  have hgap : gap = 1 := by
    simp only [gap, blockSpectralGap_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.inf'_singleton, lam1, d2, Matrix.cons_val_zero, zero_sub, norm_neg, Real.norm_eq_abs]
    norm_num
  have hE_norm : ‖E‖ = 1 / 10 := by
    refine le_antisymm ?_ ?_
    · refine l2_opNorm_le_of_sq_le (by norm_num) fun v ↦ ?_
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [E, E₁, E₂, Matrix.fromBlocks_mulVec, Function.comp_def,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply,
        add_zero, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Real.norm_eq_abs, sq_abs, Finset.sum_singleton, one_div, inv_pow]
      nlinarith [sq_nonneg (v (Sum.inr 0))]
    · have h10 := Matrix.norm_apply_le_l2_opNorm E (Sum.inr 0) (Sum.inl 0)
      simpa [E, E₂, Real.norm_eq_abs] using h10
  have hx1 : ‖x‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x])
  have hx_eig : (D + (0 : ℝ) • E) *ᵥ x.ofLp = lam1 • x.ofLp := by
    ext (i | j) <;> [fin_cases i; fin_cases j] <;>
      simp [D, E, lam1, d2, x, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal]
  have hB₂_norm : ‖B₂‖ = 1 / 10 := by simp [B₂]
  have hratio : ‖B₂‖ * ‖E‖ / (gap - ‖E‖) = 1 / 90 := by
    rw [hB₂_norm, hE_norm, hgap]
    norm_num
  have hproj_sq : 1 / 101 ≤ ‖x - (approxSubspace B₂ 1).starProjection x‖ ^ 2 := by
    have hmem := Submodule.starProjection_apply_mem (approxSubspace B₂ 1) x
    rw [approxSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [show (approxSubspace B₂ 1).starProjection x =
        WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ c 0) (fun _ : Fin 1 ↦ -(c 0 / 10))) from by
      rw [approxSubspace_def, ← hc]
      ext (i | j)
      · fin_cases i; simp
      · fin_cases j; simp [B₂]; ring,
      show ‖x - WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ c 0) (fun _ : Fin 1 ↦ -(c 0 / 10)))‖ ^ 2 =
        (1 - c 0) ^ 2 + (c 0 / 10) ^ 2 by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x, sq_abs]]
    nlinarith [sq_nonneg (101 / 10 * c 0 - 10)]
  have hlt : ‖B₂‖ * ‖E‖ / (gap - ‖E‖) < ‖x - (approxSubspace B₂ 1).starProjection x‖ := by
    rw [hratio]
    exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp (lt_of_lt_of_le (by norm_num) hproj_sq)
  have hrep : ‖x - (approxSubspace B₂ (0 : ℝ)).starProjection x‖ ≤ 0 := by
    have hclust := norm_sub_starProjection_approxSubspace_cluster hE₂
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      (by linarith : ‖E‖ < gap / 2)
      (by simp [lam1, gap, hgap] : ‖lam1 - lam1‖ < gap / 2)
      hx1 hx_eig
    simpa using hclust.2.2.2
  exact ⟨hE₂, hE_norm, by linarith, hx1, hx_eig, hratio, hlt, hrep⟩

/-! ### Witness 3: Non-Scalar `D₁` Denominator in Block-Diagonal Bound -/

/-- Counterexample witness for the denominator `gap - ‖E‖` when `D₁` is not a scalar multiple
of the identity (`main.tex` lines 881–891): on `Fin 2 ⊕ Fin 1` over `ℝ` with `lam1 = 0`,
`d1 = ![1 / 2, -1 / 2]`, `d2 = ![1]`, `Δ = 1`, `‖E‖ = 41 / 100`, `‖B₂‖ = 8 / 41`, and
eigenvalue `μ = 9 / 10` (so `‖E‖ < ‖μ - lam1‖ < ‖E‖ + Δ / 2 < gap`), the residual
`r = blockResidual B₂ 1 x` satisfies `‖r‖ ^ 2 = 1024 / 3281`, exceeding the claimed bound
`‖B₂‖ * (‖E‖ + Δ) / (gap - ‖E‖) = 1128 / 2419`, while the repaired denominator
`gap - ‖E‖ - Δ / 2 = 9 / 100` in `norm_blockResidual_le_of_diag_ball` yields valid bounds. -/
theorem sub_d1notidentity_denominator_counterexample :
    let lam1 : ℝ := 0
    let d1 : Fin 2 → ℝ := ![1 / 2, -1 / 2]
    let d2 : Fin 1 → ℝ := ![1]
    let Δ : ℝ := 1
    let E₁ : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 41 / 100 else 0
    let E₂ : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then -4 / 41 else 0
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then -8 / 41 else 0
    let D := Matrix.fromBlocks (Matrix.diagonal d1) 0 0 (Matrix.diagonal d2)
    let E := Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) E₁ E₂ 0
    let gap := blockSpectralGap lam1 d2
    let μ : ℝ := 9 / 10
    let x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim ![41 / Real.sqrt 3281, 0] ![40 / Real.sqrt 3281])
    (∀ i, ‖d1 i - lam1‖ ≤ Δ / 2) ∧
    E₂ = Matrix.diagonal d2 * B₂ - B₂ * Matrix.diagonal d1 ∧
    gap = 1 ∧
    ‖E‖ = 41 / 100 ∧
    ‖B₂‖ = 8 / 41 ∧
    ‖x‖ = 1 ∧
    (D + (1 : ℝ) • E) *ᵥ x.ofLp = μ • x.ofLp ∧
    ‖μ - lam1‖ = 9 / 10 ∧
    ‖μ - lam1‖ < ‖E‖ + Δ / 2 ∧
    ‖E‖ + Δ / 2 = 91 / 100 ∧
    ‖E‖ + Δ / 2 < gap ∧
    ‖blockResidual B₂ 1 x‖ ^ 2 = 1024 / 3281 ∧
    ‖B₂‖ * (‖E‖ + Δ) / (gap - ‖E‖) = 1128 / 2419 ∧
    ‖B₂‖ * (‖E‖ + Δ) / (gap - ‖E‖) < ‖blockResidual B₂ 1 x‖ ∧
    gap - ‖E‖ - Δ / 2 = 9 / 100 ∧
    ‖blockResidual B₂ 1 x‖ ≤ 1 ^ 2 * ‖B₂‖ * ‖E‖ / (gap - ‖E‖ - Δ / 2) ∧
    ‖blockResidual B₂ 1 x‖ ≤ 1 ^ 2 * ‖B₂‖ * (‖E‖ + Δ) / (gap - ‖E‖ - Δ / 2) := by
  intro lam1 d1 d2 Δ E₁ E₂ B₂ D E gap μ x
  have hd1 : ∀ i, ‖d1 i - lam1‖ ≤ Δ / 2 := fun i ↦ by
    fin_cases i <;>
      simp only [d1, lam1, Δ, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, Real.norm_eq_abs] <;>
      norm_num
  have hE₂ : E₂ = Matrix.diagonal d2 * B₂ - B₂ * Matrix.diagonal d1 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp only [E₂, B₂, d1, d2, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.of_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero,
        Fin.mk_one, Fin.reduceEq, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      norm_num
  have hgap : gap = 1 := by
    simp only [gap, blockSpectralGap_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.inf'_singleton, lam1, d2, Matrix.cons_val_zero, zero_sub, norm_neg, Real.norm_eq_abs]
    norm_num
  have hE_norm : ‖E‖ = 41 / 100 := by
    refine le_antisymm ?_ ?_
    · refine l2_opNorm_le_of_sq_le (by norm_num) fun v ↦ ?_
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_one]
      simp only [E, E₁, E₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, add_zero, zero_add, Real.norm_eq_abs,
        sq_abs, mul_pow]
      nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 0))]
    · have h00 := Matrix.norm_apply_le_l2_opNorm E (Sum.inl 0) (Sum.inr 0)
      simpa [E, E₁] using h00
  have hB₂_norm : ‖B₂‖ = 8 / 41 := by
    refine le_antisymm ?_ ?_
    · refine l2_opNorm_le_of_sq_le (by norm_num) fun v ↦ ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [B₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
        Fin.isValue, Fin.reduceEq, zero_mul, add_zero, Real.norm_eq_abs, sq_abs, mul_pow]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    · have h00 := Matrix.norm_apply_le_l2_opNorm B₂ 0 0
      simpa [B₂] using h00
  have hx1 : ‖x‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [x, Sum.elim_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hx_eig : (D + (1 : ℝ) • E) *ᵥ x.ofLp = μ • x.ofLp := by
    ext (i | j)
    · fin_cases i
      · simp [D, E, E₁, d1, μ, x, Matrix.mulVec, dotProduct]; ring
      · simp [D, E, E₁, d1, μ, x, Matrix.mulVec, dotProduct]
    · fin_cases j
      simp [D, E, E₂, d2, μ, x, Matrix.mulVec, dotProduct]; ring
  have hμ_val : ‖μ - lam1‖ = 9 / 10 := by
    simp [μ, lam1]
  have hgap_sum : ‖E‖ + Δ / 2 = 91 / 100 := by
    rw [hE_norm]; dsimp only [Δ]; norm_num
  have hr_sq : ‖blockResidual B₂ 1 x‖ ^ 2 = 1024 / 3281 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [blockResidual_apply, topPart_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      x, B₂, Sum.elim_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply, ↓reduceIte, Fin.reduceEq,
      zero_mul, add_zero, one_mul, Real.norm_eq_abs, sq_abs]
    rw [show (40 / Real.sqrt 3281 + -8 / 41 * (41 / Real.sqrt 3281)) ^ 2 =
        32 ^ 2 / Real.sqrt 3281 ^ 2 from by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have hclaimed : ‖B₂‖ * (‖E‖ + Δ) / (gap - ‖E‖) = 1128 / 2419 := by
    rw [hB₂_norm, hE_norm, hgap]; dsimp only [Δ]; norm_num
  have hlt : ‖B₂‖ * (‖E‖ + Δ) / (gap - ‖E‖) < ‖blockResidual B₂ 1 x‖ := by
    rw [hclaimed]
    refine (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp ?_
    rw [hr_sq]; norm_num
  have hden_rep : gap - ‖E‖ - Δ / 2 = 9 / 100 := by
    rw [hgap, hE_norm]; dsimp only [Δ]; norm_num
  have hrep := norm_blockResidual_le_of_diag_ball hd1 hE₂ zero_le_one le_rfl
    (by linarith : ‖E‖ + Δ / 2 < gap)
    (by rw [one_mul]; linarith : ‖μ - lam1‖ ≤ 1 * ‖E‖ + Δ / 2)
    hx1 hx_eig
  exact ⟨hd1, hE₂, hgap, hE_norm, hB₂_norm, hx1, hx_eig, hμ_val, by linarith,
    hgap_sum, by linarith, hr_sq, hclaimed, hlt, hden_rep, hrep.2.1, hrep.2.2.1⟩

/-! ### Witness 4: Missing `|Δ(t)|` Absolute Value Bars in First-Order Eigenvector Bound -/

/-- Counterexample witness for the omitted absolute value bars around `Δ(t)` in the denominator
of the first-order eigenvector residual bound (`main.tex` line 435): on `Fin 3` over `ℝ` with
`d = ![0, -1, -5 / 4]`, zero-diagonal `E` satisfying `‖E‖ ≤ 7 / 10`, and normalized eigenpair
`(lam, x) = (-1 / 4, [1, 1 / 2, 1 / 2])`, we have `eigGap d 0 = 1`, `|lam - d 0| + ‖E‖ < 1`,
and `0 < 1 - ((lam - d 0) + ‖E‖) / eigGap d 0`, yet the printed right-hand side without absolute
value bars in the denominator is strictly smaller than `‖eigResidual1 d E 0 1 x‖`, whereas the
repaired bound `norm_eigResidual1_le_sharp` with `|lam - d 0|` holds. -/
theorem thm_boundeigenvec_abs_delta_counterexample :
    let d : Fin 3 → ℝ := ![0, -1, -5 / 4]
    let E : Matrix (Fin 3) (Fin 3) ℝ :=
      !![0, -1 / 4, -1 / 4; 1 / 8, 0, 1 / 2; 1 / 4, 1 / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1 / 2, 1 / 2]
    let lam : ℝ := -1 / 4
    let B := canonicalCommutatorPartner d E
    Pairwise (fun a b ↦ d a ≠ d b) ∧
    (∀ j, E j j = 0) ∧
    eigGap d 0 = 1 ∧
    ‖E‖ ≤ 7 / 10 ∧
    x 0 = 1 ∧
    (Matrix.diagonal d + (1 : ℝ) • E) *ᵥ x.ofLp = lam • x.ofLp ∧
    |lam - d 0| + ‖E‖ < eigGap d 0 ∧
    0 < 1 - ((lam - d 0) + ‖E‖) / eigGap d 0 ∧
    ((|lam - d 0| + ‖E‖) * ‖colVec B 0‖) /
        (eigGap d 0 * (1 - ((lam - d 0) + ‖E‖) / eigGap d 0)) <
      ‖eigResidual1 d E 0 1 x‖ ∧
    ‖eigResidual1 d E 0 1 x‖ ≤
      ((|lam - d 0| + ‖E‖) * ‖colVec B 0‖) /
        (eigGap d 0 * (1 - (|lam - d 0| + ‖E‖) / eigGap d 0)) := by
  intro d E x lam B
  have hd : Pairwise (fun a b ↦ d a ≠ d b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd rfl hab
      | (simp only [d, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, ne_eq]; norm_num)
  have hE_diag : ∀ j, E j j = 0 := fun j ↦ by fin_cases j <;> simp [E]
  have heta0 : eigGap d 0 = 1 := by
    have hsub : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    simp only [eigGap_def, hsub, d, Matrix.cons_val_zero, Real.norm_eq_abs]
    norm_num
  have hE_norm : ‖E‖ ≤ 7 / 10 := by
    refine l2_opNorm_le_of_sq_le (by norm_num) fun v ↦ ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0 / 2 - v 1 / 4), sq_nonneg (v 0 / 4 - v 2 / 4),
      sq_nonneg (v 1 / 4 - v 2 / 4), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hx0 : x 0 = 1 := rfl
  have hx_eig : (Matrix.diagonal d + (1 : ℝ) • E) *ᵥ x.ofLp = lam • x.ofLp := by
    ext i; fin_cases i <;>
      simp only [d, E, x, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one, Pi.smul_apply] <;>
      norm_num
  have hdl : lam - d 0 = -1 / 4 := by
    simp only [lam, d, Matrix.cons_val_zero]; norm_num
  have habs : |lam - d 0| = 1 / 4 := by rw [hdl]; norm_num
  have hdom : |lam - d 0| + ‖E‖ < eigGap d 0 := by rw [habs, heta0]; linarith
  have hden_pos : 0 < 1 - ((lam - d 0) + ‖E‖) / eigGap d 0 := by
    rw [hdl, heta0]; linarith
  have hB_sq : ‖colVec B 0‖ ^ 2 = 89 / 1600 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [B, colVec_apply, canonicalCommutatorPartner_apply, d, E, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    norm_num
  have hr1_sq : ‖eigResidual1 d E 0 1 x‖ ^ 2 = 369 / 1600 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [eigResidual1_apply, d, E, x, Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    norm_num
  have hfail : ((|lam - d 0| + ‖E‖) * ‖colVec B 0‖) /
      (eigGap d 0 * (1 - ((lam - d 0) + ‖E‖) / eigGap d 0)) < ‖eigResidual1 d E 0 1 x‖ := by
    set rhs := ((|lam - d 0| + ‖E‖) * ‖colVec B 0‖) /
      (eigGap d 0 * (1 - ((lam - d 0) + ‖E‖) / eigGap d 0))
    have hcoef : (|lam - d 0| + ‖E‖) / (1 - ((lam - d 0) + ‖E‖) / eigGap d 0) ≤ 19 / 11 := by
      rw [habs, hdl, heta0, div_one, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hrhs_le : rhs ≤ (19 / 11 : ℝ) * ‖colVec B 0‖ := by
      dsimp only [rhs]
      rw [heta0] at hcoef
      rw [heta0, one_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    have hrhs_nn : 0 ≤ rhs := div_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
      (mul_nonneg (by rw [heta0]; norm_num) hden_pos.le)
    refine (sq_lt_sq₀ hrhs_nn (norm_nonneg _)).mp ?_
    have hsq1 : rhs ^ 2 ≤ ((19 / 11 : ℝ) * ‖colVec B 0‖) ^ 2 :=
      (sq_le_sq₀ hrhs_nn (by positivity)).mpr hrhs_le
    rw [mul_pow, hB_sq] at hsq1
    rw [hr1_sq]
    linarith
  have hrep : ‖eigResidual1 d E 0 1 x‖ ≤ ((|lam - d 0| + ‖E‖) * ‖colVec B 0‖) /
      (eigGap d 0 * (1 - (|lam - d 0| + ‖E‖) / eigGap d 0)) := by
    have h := norm_eigResidual1_le_sharp hd hE_diag (t := (1 : ℝ)) hx0 hx_eig
      (by simpa [Real.norm_eq_abs] using hdom)
    simpa [B, Real.norm_eq_abs] using h
  exact ⟨hd, hE_diag, heta0, hE_norm, hx0, hx_eig, hdom, hden_pos, hfail, hrep⟩

/-! ### Witness 5: Non-Real Eigenvalue Shift `Δ(1)` over `ℂ` Inside `3 * ‖E‖ < η₀` -/

/-- Complex `2 × 2` witness showing that even deep inside the contraction regime
`3 * ‖E‖ < eigGap d 0` (`main.tex` line 435), the perturbed eigenvalue shift
`Δ(1) = eigBranchVal d E 0 1 - d 0` can have nonzero imaginary part, so the printed denominator
`1 - (Δ(t) + t ‖E‖) / η_i` without absolute value bars is not even real over `ℂ`. -/
theorem thm_boundeigenvec_complex_nonreal_delta :
    let d : Fin 2 → ℂ := ![0, 1]
    let E : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I / 10; 1 / 10, 0]
    Pairwise (fun a b ↦ d a ≠ d b) ∧
    (∀ j, E j j = 0) ∧
    eigGap d 0 = 1 ∧
    ‖E‖ = 1 / 10 ∧
    3 * ‖E‖ < eigGap d 0 ∧
    (eigBranchVal d E 0 1 - d 0).im ≠ 0 := by
  intro d E
  have hd : Pairwise (fun a b ↦ d a ≠ d b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [d]
  have hE_diag : ∀ j, E j j = 0 := fun j ↦ by fin_cases j <;> simp [E]
  have heta0 : eigGap d 0 = 1 := by
    have hsub : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    simp [eigGap_def, hsub, d]
  have hE_norm : ‖E‖ = 1 / 10 := by
    refine le_antisymm ?_ ?_
    · refine l2_opNorm_le_of_sq_le (by norm_num) fun v ↦ ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_pow]
      linarith
    · have h10 := Matrix.norm_apply_le_l2_opNorm E 1 0
      simpa [E] using h10
  have h3E : 3 * ‖E‖ < eigGap d 0 := by rw [hE_norm, heta0]; norm_num
  have him : (eigBranchVal d E 0 1 - d 0).im ≠ 0 := by
    set lam : ℂ := eigBranchVal d E 0 1
    set x : EuclideanSpace ℂ (Fin 2) := eigBranchRightVec d E 0 1
    have hx0 : x 0 = 1 := eigBranchRightVec_apply_self d E 0 1
    have hmul : (Matrix.diagonal d + (1 : ℂ) • E) *ᵥ x.ofLp = lam • x.ofLp := by
      simpa [x, lam] using
        eigBranchRightVec_mulVec hd hE_diag 0 (t := (1 : ℝ)) (by simpa using h3E)
    have h0 : Complex.I / 10 * x 1 = lam := by
      simpa [d, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0] using congrFun hmul 0
    have h1 : (lam - 1) * x 1 = 1 / 10 := by
      have hc : 1 / 10 + x 1 = lam * x 1 := by
        simpa [d, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0] using congrFun hmul 1
      linear_combination -hc
    have hquad : lam * (lam - 1) = Complex.I / 100 := by
      calc lam * (lam - 1) = (Complex.I / 10 * x 1) * (lam - 1) := by rw [h0]
        _ = (Complex.I / 10) * ((lam - 1) * x 1) := by ring
        _ = (Complex.I / 10) * (1 / 10) := by rw [h1]
        _ = Complex.I / 100 := by ring
    intro him0
    have hlam_im : lam.im = 0 := by simpa [d] using him0
    have hquad_im := congrArg Complex.im hquad
    simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.sub_re, Complex.one_re,
      hlam_im, sub_self, mul_zero, zero_mul, add_zero, Complex.div_ofNat_im, Complex.I_im]
      at hquad_im
    norm_num at hquad_im
  exact ⟨hd, hE_diag, heta0, hE_norm, h3E, him⟩

/-! ### Witness 6: Generic Perturbation Residual Equation and Second-Order Sign -/

/-- Counterexample witness for the two compiled-TeX discrepancies in Section 4 (`main.tex` lines
767 and 775): on `Fin 2` over `ℝ` with `d = ![0, 1]` and generic perturbation `E = !![1, 1; 1, 0]`
(with nonzero diagonal entry `E 0 0 = 1`), the explicit smooth normalized eigenpair curve
`(lam t, x t)` satisfies `(D + t • E) *ᵥ x t = lam t • x t` and `x t 0 = 1` for all `t : ℝ`.
At `t = 1 / 10`, the printed line-767 identity fails (omitting `Π₀` and inverting both `t`-term
signs) while `diagonal_sub_mulVec_eigResidual0_gener` holds identically; and as `t → 0`, the
printed `+` sign expansion from line 775 fails to be `O(t ^ 3)`, whereas the repaired residual
`genEigResidual2 d E 0 t (x t)` (matching line 769) is `O(t ^ 3)`. -/
theorem sec_gener_residual_errata_counterexample :
    let d : Fin 2 → ℝ := ![0, 1]
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
    let B := canonicalCommutatorPartner d E
    let P := (Matrix.diagonal d - d 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).pinv
    let lam : ℝ → ℝ := fun t ↦ (1 + t - Real.sqrt ((1 - t) ^ 2 + 4 * t ^ 2)) / 2
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![1, 2 * t / (t - 1 - Real.sqrt ((1 - t) ^ 2 + 4 * t ^ 2))]
    let printedRes2 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      x t - (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) - t • colVec B 0 +
        t ^ 2 • WithLp.toLp 2 (P *ᵥ (E *ᵥ (colVec B 0).ofLp)) +
        t ^ 2 • E 0 0 • WithLp.toLp 2 (P *ᵥ (colVec B 0).ofLp))
    Pairwise (fun a b ↦ d a ≠ d b) ∧
    (∀ t : ℝ, x t 0 = 1) ∧
    (∀ t : ℝ, (Matrix.diagonal d + t • E) *ᵥ (x t).ofLp = lam t • (x t).ofLp) ∧
    (WithLp.toLp 2 ((Matrix.diagonal d - d 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
        (eigResidual0 0 (x (1 / 10))).ofLp) ≠
      (lam (1 / 10) - d 0) • eigResidual0 0 (x (1 / 10)) +
        (1 / 10 : ℝ) • WithLp.toLp 2 (E *ᵥ (eigResidual0 0 (x (1 / 10))).ofLp) +
        (1 / 10 : ℝ) • WithLp.toLp 2
          ((E - E 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ Pi.single 0 1)) ∧
    (WithLp.toLp 2 ((Matrix.diagonal d - d 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
        (eigResidual0 0 (x (1 / 10))).ofLp) =
      (lam (1 / 10) - d 0) • eigResidual0 0 (x (1 / 10)) -
        (1 / 10 : ℝ) • orthProjComplement 0
          (WithLp.toLp 2 (E *ᵥ (eigResidual0 0 (x (1 / 10))).ofLp)) -
        (1 / 10 : ℝ) • WithLp.toLp 2
          ((E - E 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ Pi.single 0 1)) ∧
    ¬ (printedRes2 =O[𝓝 0] (fun t : ℝ ↦ t ^ 3)) ∧
    ((fun t : ℝ ↦ genEigResidual2 d E 0 t (x t)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3)) := by
  intro d E B P lam x printedRes2
  have hd : Pairwise (fun a b ↦ d a ≠ d b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [d]
  have hs_pos : ∀ t : ℝ, 0 < Real.sqrt ((1 - t) ^ 2 + 4 * t ^ 2) := fun t ↦
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (1 - t), sq_nonneg t])
  have hs_sq : ∀ t : ℝ, Real.sqrt ((1 - t) ^ 2 + 4 * t ^ 2) ^ 2 = (1 - t) ^ 2 + 4 * t ^ 2 :=
    fun t ↦ Real.sq_sqrt (by positivity)
  have hden_neg : ∀ t : ℝ, t - 1 - Real.sqrt ((1 - t) ^ 2 + 4 * t ^ 2) < 0 := fun t ↦ by
    have hpos := hs_pos t
    have hsq := hs_sq t
    by_cases h1 : t - 1 < 0
    · linarith
    · push Not at h1
      have hsq_lt : (t - 1) ^ 2 < Real.sqrt ((1 - t) ^ 2 + 4 * t ^ 2) ^ 2 := by
        rw [hsq]; nlinarith
      nlinarith
  have hx0 : ∀ t : ℝ, x t 0 = 1 := fun _ ↦ rfl
  have hxe : ∀ t : ℝ, (Matrix.diagonal d + t • E) *ᵥ (x t).ofLp = lam t • (x t).ofLp := fun t ↦ by
    have hden_ne : t - 1 - Real.sqrt ((1 - t) ^ 2 + 4 * t ^ 2) ≠ 0 := (hden_neg t).ne
    have hsq := hs_sq t
    ext i; fin_cases i <;>
      (simp only [d, E, x, lam, Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Pi.smul_apply, zero_add, add_zero, mul_one, mul_zero];
        generalize Real.sqrt ((1 - t) ^ 2 + 4 * t ^ 2) = s at hden_ne hsq ⊢;
        field_simp [hden_ne]; nlinarith)
  have h767_fail :
      WithLp.toLp 2 ((Matrix.diagonal d - d 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
        (eigResidual0 0 (x (1 / 10))).ofLp) ≠
      (lam (1 / 10) - d 0) • eigResidual0 0 (x (1 / 10)) +
        (1 / 10 : ℝ) • WithLp.toLp 2 (E *ᵥ (eigResidual0 0 (x (1 / 10))).ofLp) +
        (1 / 10 : ℝ) • WithLp.toLp 2
          ((E - E 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ Pi.single 0 1) := by
    intro heq
    have h0 : (0 : ℝ) = 1 / 10 * (2 * (1 / 10 : ℝ) /
        (1 / 10 - 1 - Real.sqrt ((1 - (1 / 10 : ℝ)) ^ 2 + 4 * (1 / 10 : ℝ) ^ 2))) := by
      simpa [eigResidual0_apply, d, E, x, Matrix.mulVec, dotProduct] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    have hneg : 1 / 10 - 1 - Real.sqrt ((1 - (1 / 10 : ℝ)) ^ 2 + 4 * (1 / 10 : ℝ) ^ 2) < 0 :=
      hden_neg (1 / 10)
    have hquot : 1 / 10 * (2 * (1 / 10 : ℝ) /
        (1 / 10 - 1 - Real.sqrt ((1 - (1 / 10 : ℝ)) ^ 2 + 4 * (1 / 10 : ℝ) ^ 2))) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_pos_of_neg (by norm_num) hneg)
    linarith
  have h767_rep := diagonal_sub_mulVec_eigResidual0_gener (hx0 (1 / 10)) (hxe (1 / 10))
  have hrep_O : (fun t : ℝ ↦ genEigResidual2 d E 0 t (x t)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    have hE_ge1 : (1 : ℝ) ≤ ‖E‖ := by
      have h00 := Matrix.norm_apply_le_l2_opNorm E 0 0
      simpa [E] using h00
    have hlam_O : (fun t : ℝ ↦ lam t - d 0) =O[𝓝 0] fun t : ℝ ↦ t * ‖E‖ := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2, Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, fun t ht ↦ ?_⟩⟩
      rw [Real.dist_eq, sub_zero] at ht
      have ht_lo : -(1 / 2 : ℝ) < t := (abs_lt.mp ht).1
      have ht_hi : t < 1 / 2 := (abs_lt.mp ht).2
      set s : ℝ := Real.sqrt ((1 - t) ^ 2 + 4 * t ^ 2)
      have hs_ge : 1 - t ≤ s := by
        have hsq := hs_sq t
        nlinarith [hs_pos t]
      have hsum_gt : 1 < 1 - t + s := by linarith
      have hrat : (1 - t - s) * (1 - t + s) = -(4 * t ^ 2) := by
        have hsq := hs_sq t; nlinarith
      have hrem : |(1 - t - s) / 2| ≤ |t| := by
        have h1 : |(1 - t - s) / 2| * (1 - t + s) = 2 * t ^ 2 := by
          rw [← abs_of_pos (by linarith : 0 < 1 - t + s), ← abs_mul,
            show (1 - t - s) / 2 * (1 - t + s) = -(2 * t ^ 2) from by linarith,
            abs_neg, abs_of_nonneg (by positivity)]
        have h2 : 2 * t ^ 2 ≤ |t| * (1 - t + s) := by
          have habs_sq : t ^ 2 = |t| * |t| := by rw [← sq, sq_abs]
          nlinarith [abs_nonneg t]
        nlinarith
      have hsplit : lam t - d 0 = t + (1 - t - s) / 2 := by
        simp only [lam, d, Matrix.cons_val_zero, s]; ring
      rw [hsplit, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg E)]
      have htri := abs_add_le t ((1 - t - s) / 2)
      nlinarith [abs_nonneg t]
    have hO_E := isBigO_genEigResidual2_gener hd E 0 (Eventually.of_forall hx0)
      (Eventually.of_forall hxe) hlam_O
    have hscale : (fun t : ℝ ↦ (t * ‖E‖) ^ 3) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖E‖ ^ 3, Eventually.of_forall fun t ↦ ?_⟩
      simp only [Real.norm_eq_abs, mul_pow, abs_mul, abs_pow, abs_of_nonneg (norm_nonneg E)]
      rw [mul_comm]
    exact hO_E.trans hscale
  have hnot_O : ¬ (printedRes2 =O[𝓝 0] (fun t : ℝ ↦ t ^ 3)) := by
    have hP : P = Matrix.diagonal ![0, 1] := by
      have hdiag : Matrix.diagonal d - d 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal ![0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [d]
      rw [show P = (Matrix.diagonal ![0, 1]).pinv from by rw [← hdiag], pinv_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hdiff : ∀ t : ℝ,
        printedRes2 t - genEigResidual2 d E 0 t (x t) = WithLp.toLp 2 ![0, -(2 * t ^ 2)] := by
      intro t; ext j; fin_cases j <;>
        simp [printedRes2, genEigResidual2_apply, eigResidual1_apply, hP, B, colVec_apply,
          canonicalCommutatorPartner_apply, d, E, Matrix.mulVec, dotProduct]
      ring
    intro hO
    have hdiff_O : (fun t : ℝ ↦ printedRes2 t - genEigResidual2 d E 0 t (x t)) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ 3) := hO.sub hrep_O
    rw [Asymptotics.isBigO_iff] at hdiff_O
    obtain ⟨C, hC⟩ := hdiff_O
    rw [Metric.eventually_nhds_iff] at hC
    obtain ⟨δ, hδ, hball⟩ := hC
    let t : ℝ := min (δ / 2) (1 / (max C 0 + 1))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_lt_δ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have ht_le_C : t ≤ 1 / (max C 0 + 1) := min_le_right _ _
    have hbd := hball ht_lt_δ
    rw [hdiff t, Real.norm_eq_abs, abs_pow, abs_of_pos ht_pos] at hbd
    have hnorm_diff :
        ‖(WithLp.toLp 2 ![0, -(2 * t ^ 2)] : EuclideanSpace ℝ (Fin 2))‖ = 2 * t ^ 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        ring)
    rw [hnorm_diff] at hbd
    have hC_lt : C * t ≤ 1 := by
      calc C * t ≤ (max C 0 + 1) * (1 / (max C 0 + 1)) :=
            mul_le_mul (le_trans (le_max_left C 0) (by linarith)) ht_le_C ht_pos.le (by positivity)
        _ = 1 := by field_simp [show (max C 0 + 1 : ℝ) ≠ 0 by positivity]
    have hCt3 : C * t ^ 3 ≤ t ^ 2 := by
      calc C * t ^ 3 = (C * t) * t ^ 2 := by ring
        _ ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right hC_lt (sq_nonneg t)
        _ = t ^ 2 := one_mul _
    nlinarith [sq_pos_of_pos ht_pos]
  exact ⟨hd, hx0, hxe, h767_fail, h767_rep, hnot_O, hrep_O⟩

end Papers.arxiv_2602_22084
