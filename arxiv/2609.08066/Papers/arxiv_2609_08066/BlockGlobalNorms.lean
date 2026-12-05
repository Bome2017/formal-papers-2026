module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.BlockGlobalDefs

import PaperLib.Analysis.Matrix.BlockSparse
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar Block Normalization and Commutator Norm Bounds

Formalizes spectral norm bounds for block diagonal matrices and the commutator matrix `M`
(`‖M‖_2 ≤ μ`, diagonal block maximum `ζ`), together with polar block normalization
(`D_i = (Ṽ_iᵀ Ṽ_i)^{1/2}`, `V_i = Ṽ_i D_i⁻¹`, `W = W̃ D_{k+1}⁻¹`, `H = D_{k+1} B_{k+1} D_k⁻¹`)
and the transported residual, adjacent-block, terminal, and `ζ` bounds from `arXiv:2609.08066`
under standard Lean axioms.

## Main declarations

- `spectralNorm_blockDiagonal'_le`, `spectralNorm_blockSubmatrix_blockGlobalM_le_of_lt`,
  `blockDiagMax`, `blockGlobalMu`, `spectralNorm_blockGlobalM_le`.
- `blockPolarChi`, `polarGramSqrt`, `polarNormalizedBlock`, `polarBlockDiag`,
  `polarNormalizedConcat`, `polarBoundaryH`, `polarTransportedF`, `polar_collected_recurrence`,
  `polarTransportedF_norm_le`, `blockTransportedAdjEnv`, `polar_transported_adjacent_bound`,
  `polar_terminal_product`, `polar_terminal_bound`, `blockDiagMax_polar_le`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`),
  Section `\label{sec:orthonormalized}`:
  - Polar normalization (`\label{eq:polar-transport}`–`\label{eq:normalized-F}`): `polarGramSqrt`,
    `polarNormalizedBlock`, `polarBlockDiag`, `polarBoundaryH`, `polarTransportedF`,
    `polar_collected_recurrence`, `polarTransportedF_norm_le`.
  - Transported adjacent-block and terminal bounds (`\label{eq:transported-adjacent-envelope}`,
    `\label{eq:transported-adjacent-bound}`, `\label{eq:terminal-bound}`): `blockTransportedAdjEnv`,
    `polar_transported_adjacent_bound`, `polar_terminal_product`, `polar_terminal_bound`.
  - Diagonal maximum `ζ` and `‖M‖_2 ≤ μ` (`\label{eq:zeta-definition}`, `\label{eq:zeta-bound}`):
    `blockDiagMax`, `blockGlobalMu`, `spectralNorm_blockGlobalM_le`, `blockDiagMax_polar_le`.
-/

public section

namespace Papers.arxiv_2609_08066

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

section GlobalMNorms

variable {n k s : ℕ} {r : Fin k → ℕ}

theorem spectralNorm_blockDiagonal'_le
    (D : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ i : Fin k, Matrix.spectralNorm (D i) ≤ B) :
    Matrix.spectralNorm (Matrix.blockDiagonal' D) ≤ B := by
  rw [Matrix.spectralNorm_eq_l2OpNorm]
  refine (Matrix.l2_opNorm_le_mul_of_sigmaBlock_symm (Matrix.blockDiagonal' D)
    (γ := 1) (M := B) ?_ ?_ zero_le_one hB ?_).trans_eq (one_mul B)
  · intro i; refine (Nat.cast_le.mpr ((Finset.card_le_card (t := {i}) fun l hl ↦ ?_).trans_eq
      (Finset.card_singleton i))).trans_eq Nat.cast_one
    rw [Matrix.mem_nonzeroBlockColFinset_iff] at hl; rw [Finset.mem_singleton]
    by_contra hli; apply hl; ext a b
    simp [Matrix.sigmaBlock_apply, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hli)]
  · intro j; refine (Nat.cast_le.mpr ((Finset.card_le_card (t := {j}) fun l hl ↦ ?_).trans_eq
      (Finset.card_singleton j))).trans_eq Nat.cast_one
    rw [Matrix.mem_nonzeroBlockRowFinset_iff] at hl; rw [Finset.mem_singleton]
    by_contra hlj; apply hl; ext a b
    simp [Matrix.sigmaBlock_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hlj]
  · intro i j; by_cases hij : i = j
    · subst hij; rw [show Matrix.sigmaBlock (Matrix.blockDiagonal' D) i i = D i by
        ext a b; simp [Matrix.sigmaBlock_apply, Matrix.blockDiagonal'_apply_eq]]; exact hD i
    · rw [show Matrix.sigmaBlock (Matrix.blockDiagonal' D) i j = 0 by
        ext a b; simp [Matrix.sigmaBlock_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hij],
        norm_zero]; exact hB

theorem spectralNorm_blockSubmatrix_blockGlobalM_le_of_lt (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    (hT : T.IsSymm) (hTri : IsBlockTridiag T) {V : Matrix (Fin n) (BlockIdx r) ℝ}
    (hV : ∀ l : Fin k, (V * blockInj r l).IsOrthonormalCols) {W : Matrix (Fin n) (Fin s) ℝ}
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    {i j : Fin k} (hij : i < j) :
    Matrix.spectralNorm (blockSubmatrix (blockGlobalM hk T V W H) i j) ≤
      2 * Matrix.spectralNorm F := by
  rw [blockSubmatrix_blockGlobalM_eq_of_lt hk hA hT hTri hV hRec hij]
  have h1 : Matrix.spectralNorm ((V * blockInj r i)ᵀ * (F * blockInj r j)) ≤
      Matrix.spectralNorm F := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_; rw [Matrix.spectralNorm_transpose]
    exact (mul_le_mul (hV i).spectralNorm_le_one ((Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) (spectralNorm_blockInj_le_one r j)))
      (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : Matrix.spectralNorm ((F * blockInj r i)ᵀ * (V * blockInj r j)) ≤
      Matrix.spectralNorm F := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_; rw [Matrix.spectralNorm_transpose]
    exact (mul_le_mul ((Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) (spectralNorm_blockInj_le_one r i)))
      (hV j).spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
      (Matrix.spectralNorm_nonneg _)).trans_eq (mul_one _)
  linarith [Matrix.spectralNorm_sub_le ((V * blockInj r i)ᵀ * (F * blockInj r j))
    ((F * blockInj r i)ᵀ * (V * blockInj r j))]

/-- Maximum spectral norm `ζ = max_i ‖M_{ii}‖_2` of the diagonal blocks of `M`
(`\label{eq:zeta-definition}`). -/
noncomputable def blockDiagMax (M : Matrix (BlockIdx r) (BlockIdx r) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin k)).Nonempty then
    Finset.univ.sup' h fun i ↦ Matrix.spectralNorm (blockSubmatrix M i i) else 0

theorem blockDiagMax_def (M : Matrix (BlockIdx r) (BlockIdx r) ℝ) :
    blockDiagMax M = if h : (Finset.univ : Finset (Fin k)).Nonempty then
      Finset.univ.sup' h fun i ↦ Matrix.spectralNorm (blockSubmatrix M i i) else 0 := by rfl

theorem blockDiagMax_nonneg (M : Matrix (BlockIdx r) (BlockIdx r) ℝ) : 0 ≤ blockDiagMax M := by
  rw [blockDiagMax_def]; split_ifs with h
  · exact (Matrix.spectralNorm_nonneg _).trans
      (Finset.le_sup' (fun i ↦ Matrix.spectralNorm (blockSubmatrix M i i)) h.choose_spec)
  · rfl

theorem spectralNorm_blockSubmatrix_diag_le_blockDiagMax (M : Matrix (BlockIdx r) (BlockIdx r) ℝ)
    (i : Fin k) : Matrix.spectralNorm (blockSubmatrix M i i) ≤ blockDiagMax M := by
  have h : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [blockDiagMax_def]; split_ifs
  exact Finset.le_sup' (fun j ↦ Matrix.spectralNorm (blockSubmatrix M j j)) (Finset.mem_univ i)

theorem blockDiagMax_le_iff (hk : 0 < k) (M : Matrix (BlockIdx r) (BlockIdx r) ℝ) {c : ℝ} :
    blockDiagMax M ≤ c ↔ ∀ i : Fin k, Matrix.spectralNorm (blockSubmatrix M i i) ≤ c := by
  have h : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  rw [blockDiagMax_def]; split_ifs; rw [Finset.sup'_le_iff]
  exact ⟨fun H i ↦ H i (Finset.mem_univ i), fun H i _ ↦ H i⟩

/-- Spectral norm envelope `μ = k * max (2 * e) ζ` for `M` (`\label{eq:block-commutator}`). -/
noncomputable def blockGlobalMu (k : ℕ) (e zeta : ℝ) : ℝ := (k : ℝ) * max (2 * e) zeta

theorem blockGlobalMu_def (k : ℕ) (e zeta : ℝ) :
    blockGlobalMu k e zeta = (k : ℝ) * max (2 * e) zeta := by rfl

theorem blockGlobalMu_nonneg (k : ℕ) {e zeta : ℝ} (hzeta : 0 ≤ zeta) :
    0 ≤ blockGlobalMu k e zeta := mul_nonneg (Nat.cast_nonneg k) (le_max_of_le_right hzeta)

theorem spectralNorm_blockGlobalM_le (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    (hT : T.IsSymm) (hTri : IsBlockTridiag T) {V : Matrix (Fin n) (BlockIdx r) ℝ}
    (hV : ∀ l : Fin k, (V * blockInj r l).IsOrthonormalCols) {W : Matrix (Fin n) (Fin s) ℝ}
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F) :
    Matrix.spectralNorm (blockGlobalM hk T V W H) ≤
      blockGlobalMu k (Matrix.spectralNorm F) (blockDiagMax (blockGlobalM hk T V W H)) := by
  set M := blockGlobalM hk T V W H; set B : ℝ := max (2 * Matrix.spectralNorm F) (blockDiagMax M)
  have hB : 0 ≤ B := le_max_of_le_right (blockDiagMax_nonneg M)
  rw [Matrix.spectralNorm_eq_l2OpNorm, blockGlobalMu_def]
  refine Matrix.l2_opNorm_le_mul_of_sigmaBlock_symm M ?_ ?_ (Nat.cast_nonneg k) hB ?_
  · intro i; simpa [Fintype.card_fin] using
      (Nat.cast_le (α := ℝ)).mpr (Matrix.card_nonzeroBlockColFinset_le M i)
  · intro j; simpa [Fintype.card_fin] using
      (Nat.cast_le (α := ℝ)).mpr (Matrix.card_nonzeroBlockRowFinset_le M j)
  · intro i j; rw [show Matrix.sigmaBlock M i j = blockSubmatrix M i j by
        ext a b; simp [Matrix.sigmaBlock_apply], ← Matrix.spectralNorm_eq_l2OpNorm]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (spectralNorm_blockSubmatrix_blockGlobalM_le_of_lt hk hA hT hTri hV hRec hij).trans
        (le_max_left _ _)
    · exact (spectralNorm_blockSubmatrix_diag_le_blockDiagMax M i).trans (le_max_right _ _)
    · rw [blockSubmatrix_blockGlobalM_eq_zero_of_lt hk hTri V W H hji, Matrix.spectralNorm_zero]
      exact hB

end GlobalMNorms

section PolarNormalization

open scoped MatrixOrder

/-- Polar condition parameter `χ(δ) = δ / (√(1 - δ) * (1 + √(1 - δ)))`. -/
noncomputable def blockPolarChi (δ : ℝ) : ℝ := δ / (Real.sqrt (1 - δ) * (1 + Real.sqrt (1 - δ)))

theorem blockPolarChi_def (δ : ℝ) :
    blockPolarChi δ = δ / (Real.sqrt (1 - δ) * (1 + Real.sqrt (1 - δ))) := by rfl

theorem blockPolarChi_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) : 0 ≤ blockPolarChi δ :=
  div_nonneg hδ0 (mul_nonneg (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg (1 - δ)]))

theorem one_add_blockPolarChi {δ : ℝ} (hδ1 : δ < 1) :
    1 + blockPolarChi δ = 1 / Real.sqrt (1 - δ) := by
  have hr : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  rw [blockPolarChi_def]; field_simp [hr.ne', show 1 + Real.sqrt (1 - δ) ≠ 0 by linarith]; nlinarith

private lemma posSemidef_transpose_mul_self {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M

/-- Symmetric polar Gram square root `D_i = (Ṽ_iᵀ Ṽ_i)^{1/2}` defined via `CFC.sqrt`. -/
noncomputable def polarGramSqrt {n m : ℕ} (Vtilde : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := CFC.sqrt (Vtildeᵀ * Vtilde)

theorem polarGramSqrt_def {n m : ℕ} (Vtilde : Matrix (Fin n) (Fin m) ℝ) :
    polarGramSqrt Vtilde = CFC.sqrt (Vtildeᵀ * Vtilde) := by rfl

theorem polarGramSqrt_posSemidef {n m : ℕ} (Vtilde : Matrix (Fin n) (Fin m) ℝ) :
    (polarGramSqrt Vtilde).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Vtildeᵀ * Vtilde))

theorem polarGramSqrt_transpose {n m : ℕ} (Vtilde : Matrix (Fin n) (Fin m) ℝ) :
    (polarGramSqrt Vtilde)ᵀ = polarGramSqrt Vtilde := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (polarGramSqrt_posSemidef Vtilde).isHermitian.eq

theorem polarGramSqrt_mul_self {n m : ℕ} (Vtilde : Matrix (Fin n) (Fin m) ℝ) :
    polarGramSqrt Vtilde * polarGramSqrt Vtilde = Vtildeᵀ * Vtilde :=
  CFC.sqrt_mul_sqrt_self (Vtildeᵀ * Vtilde) (posSemidef_transpose_mul_self Vtilde).nonneg

private lemma spectralNorm_diagonal_le {m : ℕ} (d : Fin m → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i : Fin m, |d i| ≤ B) : Matrix.spectralNorm (Matrix.diagonal d) ≤ B := by
  rw [Matrix.spectralNorm_le_iff hB]; intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖((Matrix.diagonal d) *ᵥ x.ofLp) i‖ ^ 2 ≤ B ^ 2 * ‖x.ofLp i‖ ^ 2
  rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow,
    ← sq_abs (d i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)

private lemma abs_eigenvalue_sub_one_le {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) {δ : ℝ} (hδ : Matrix.spectralNorm (G - 1) ≤ δ) (j : Fin m) :
    |hG.eigenvalues j - 1| ≤ δ := by
  let v : EuclideanSpace ℝ (Fin m) := hG.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.orthonormal.1 j
  have hG1v : (G - 1).toEuclideanLin v = (hG.eigenvalues j - 1) • v := by
    apply WithLp.ofLp_injective 2; change (G - 1) *ᵥ v.ofLp = (hG.eigenvalues j - 1) • v.ofLp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec,
      show G *ᵥ v.ofLp = hG.eigenvalues j • v.ofLp from hG.mulVec_eigenvectorBasis j,
      sub_smul, one_smul]
  calc |hG.eigenvalues j - 1|
      = ‖(G - 1).toEuclideanLin v‖ := by rw [hG1v, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    _ ≤ Matrix.spectralNorm (G - 1) * ‖v‖ := (G - 1).norm_toEuclideanLin_le_spectralNorm v
    _ ≤ δ := by rw [hv_norm, mul_one]; exact hδ

private lemma polarGramSqrt_diag_eq {n m : ℕ} (Vtilde : Matrix (Fin n) (Fin m) ℝ) :
    let hG : (Vtildeᵀ * Vtilde).PosSemidef := posSemidef_transpose_mul_self Vtilde
    let U : Matrix (Fin m) (Fin m) ℝ := (hG.1.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    polarGramSqrt Vtilde = U * Matrix.diagonal (fun j ↦ Real.sqrt (hG.1.eigenvalues j)) * Uᵀ := by
  classical
  let hG := posSemidef_transpose_mul_self Vtilde
  let U : Matrix (Fin m) (Fin m) ℝ := (hG.1.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let S := U * Matrix.diagonal (fun j ↦ Real.sqrt (hG.1.eigenvalues j)) * Uᵀ
  have hU_left : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG.1.eigenvectorUnitary
  have hS_symm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
  have hS_psd : S.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hS_symm, fun x ↦ by
    rw [show star x ⬝ᵥ (S *ᵥ x) = ∑ j : Fin m, Real.sqrt (hG.1.eigenvalues j) * (Uᵀ *ᵥ x) j ^ 2
      by
        simp only [S, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, star_trivial]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_diagonal]; ring]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)⟩
  have hS_sq : S * S = Vtildeᵀ * Vtilde := by
    calc S * S = U * (Matrix.diagonal (fun j ↦ Real.sqrt (hG.1.eigenvalues j)) * (Uᵀ * U) *
            Matrix.diagonal (fun j ↦ Real.sqrt (hG.1.eigenvalues j))) * Uᵀ := by
          simp only [S, Matrix.mul_assoc]
      _ = Vtildeᵀ * Vtilde := by
          rw [hU_left, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            show (fun j ↦ Real.sqrt (hG.1.eigenvalues j) * Real.sqrt (hG.1.eigenvalues j)) =
              hG.1.eigenvalues from funext fun j ↦ Real.mul_self_sqrt (hG.eigenvalues_nonneg j)]
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
            Function.id_comp, Matrix.mul_assoc] using hG.1.spectral_theorem.symm
  exact (CFC.sqrt_eq_iff (Vtildeᵀ * Vtilde) S hG.nonneg hS_psd.nonneg).mpr hS_sq

private lemma polarGramSqrt_spectral_bounds {n m : ℕ} {Vtilde : Matrix (Fin n) (Fin m) ℝ} {δ : ℝ}
    (hδ1 : δ < 1) (hV : Matrix.spectralNorm (Vtildeᵀ * Vtilde - 1) ≤ δ) :
    IsUnit (polarGramSqrt Vtilde) ∧
      (0 ≤ δ → Matrix.spectralNorm ((polarGramSqrt Vtilde)⁻¹ - 1) ≤ blockPolarChi δ) ∧
      (0 ≤ δ → Matrix.spectralNorm (polarGramSqrt Vtilde - 1) ≤
        blockPolarChi δ * Real.sqrt (1 - δ)) := by
  classical
  let hG := posSemidef_transpose_mul_self Vtilde
  let U : Matrix (Fin m) (Fin m) ℝ := (hG.1.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hU_left : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG.1.eigenvectorUnitary
  have hU_right : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hG.1.eigenvectorUnitary
  have hU_orth : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hU_left
  have heig : ∀ j : Fin m, 1 - δ ≤ hG.1.eigenvalues j ∧ hG.1.eigenvalues j ≤ 1 + δ := fun j ↦
    ⟨by linarith [(abs_sub_le_iff.mp (abs_eigenvalue_sub_one_le hG.1 hV j)).2],
     by linarith [(abs_sub_le_iff.mp (abs_eigenvalue_sub_one_le hG.1 hV j)).1]⟩
  let d := fun j : Fin m ↦ Real.sqrt (hG.1.eigenvalues j)
  have hpos : ∀ j : Fin m, 0 < d j := fun j ↦ Real.sqrt_pos.mpr (by linarith [(heig j).1])
  let Dinv := U * Matrix.diagonal (fun j ↦ (d j)⁻¹) * Uᵀ
  have hD_eq := polarGramSqrt_diag_eq Vtilde
  have hconj_mul (f g : Fin m → ℝ) (hfg : ∀ j, f j * g j = 1) :
      (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ) = 1 := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ, hU_left, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal f), Matrix.diagonal_mul_diagonal,
      show (fun j ↦ f j * g j) = fun _ ↦ 1 from funext hfg, Matrix.diagonal_one,
      Matrix.one_mul, hU_right]
  have hmul_lr : polarGramSqrt Vtilde * Dinv = 1 :=
    hD_eq ▸ hconj_mul d _ fun j ↦ mul_inv_cancel₀ (hpos j).ne'
  have hmul_rl : Dinv * polarGramSqrt Vtilde = 1 :=
    hD_eq ▸ hconj_mul _ d fun j ↦ inv_mul_cancel₀ (hpos j).ne'
  have hconj_sub (f : Fin m → ℝ) :
      U * Matrix.diagonal f * Uᵀ - 1 = U * Matrix.diagonal (fun j ↦ f j - 1) * Uᵀ := by
    conv_lhs => rw [show (1 : Matrix (Fin m) (Fin m) ℝ) = U * Matrix.diagonal (fun _ ↦ 1) * Uᵀ by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU_right]]
    simp only [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.diagonal_sub]
  refine ⟨⟨⟨polarGramSqrt Vtilde, Dinv, hmul_lr, hmul_rl⟩, rfl⟩, fun hδ0 ↦ ?_, fun hδ0 ↦ ?_⟩
  · have hr_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (by linarith)
    have hR_pos : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr (by linarith)
    have hchi_eq : (Real.sqrt (1 - δ))⁻¹ - 1 = blockPolarChi δ := by
      linarith [one_add_blockPolarChi hδ1, one_div (Real.sqrt (1 - δ))]
    have hR_id : 1 - (Real.sqrt (1 + δ))⁻¹ =
        δ / (Real.sqrt (1 + δ) * (1 + Real.sqrt (1 + δ))) := by
      have hsqR : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
      field_simp [hR_pos.ne', show 1 + Real.sqrt (1 + δ) ≠ 0 by positivity]; nlinarith
    have hr_le_R : Real.sqrt (1 - δ) ≤ Real.sqrt (1 + δ) := Real.sqrt_le_sqrt (by linarith)
    have hR_le_chi : 1 - (Real.sqrt (1 + δ))⁻¹ ≤ blockPolarChi δ := by
      rw [hR_id, blockPolarChi_def]
      exact div_le_div_of_nonneg_left hδ0 (by positivity) (by nlinarith)
    rw [Matrix.inv_eq_right_inv hmul_lr, hconj_sub, hU_orth.spectralNorm_mul_transpose_right,
      hU_orth.spectralNorm_mul_left]
    refine spectralNorm_diagonal_le _ (blockPolarChi_nonneg hδ0) fun j ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · linarith [inv_anti₀ hr_pos (Real.sqrt_le_sqrt (heig j).1)]
    · linarith [inv_anti₀ (hpos j) (Real.sqrt_le_sqrt (heig j).2)]
  · have hr_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (by linarith)
    have hchi_r : blockPolarChi δ * Real.sqrt (1 - δ) = 1 - Real.sqrt (1 - δ) := by
      have h := congrArg (· * Real.sqrt (1 - δ)) (one_add_blockPolarChi hδ1)
      rw [one_div_mul_cancel hr_pos.ne', add_mul, one_mul] at h; linarith
    have hR_id : Real.sqrt (1 + δ) - 1 = δ / (1 + Real.sqrt (1 + δ)) := by
      have hsqR : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
      field_simp [show 1 + Real.sqrt (1 + δ) ≠ 0 by positivity]; nlinarith
    have hr_id : 1 - Real.sqrt (1 - δ) = δ / (1 + Real.sqrt (1 - δ)) := by
      have hsqr : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
      field_simp [show 1 + Real.sqrt (1 - δ) ≠ 0 by positivity]; nlinarith
    have hR_le_r : Real.sqrt (1 + δ) - 1 ≤ 1 - Real.sqrt (1 - δ) := by
      have hr_le_R : Real.sqrt (1 - δ) ≤ Real.sqrt (1 + δ) := Real.sqrt_le_sqrt (by linarith)
      rw [hR_id, hr_id]; exact div_le_div_of_nonneg_left hδ0 (by positivity) (by linarith)
    rw [hD_eq, hconj_sub, hU_orth.spectralNorm_mul_transpose_right, hU_orth.spectralNorm_mul_left]
    refine spectralNorm_diagonal_le _ (mul_nonneg (blockPolarChi_nonneg hδ0) (Real.sqrt_nonneg _))
      fun j ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · linarith [Real.sqrt_le_sqrt (heig j).2]
    · linarith [Real.sqrt_le_sqrt (heig j).1]

variable {n k s : ℕ} {r : Fin k → ℕ}

theorem polarGramSqrt_isUnit {m : ℕ} {Vtilde : Matrix (Fin n) (Fin m) ℝ} {δ : ℝ} (hδ1 : δ < 1)
    (hV : Matrix.spectralNorm (Vtildeᵀ * Vtilde - 1) ≤ δ) : IsUnit (polarGramSqrt Vtilde) :=
  (polarGramSqrt_spectral_bounds hδ1 hV).1

theorem polarGramSqrt_inv_transpose {m : ℕ} (Vtilde : Matrix (Fin n) (Fin m) ℝ) :
    ((polarGramSqrt Vtilde)⁻¹)ᵀ = (polarGramSqrt Vtilde)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, polarGramSqrt_transpose]

theorem polarGramSqrt_inv_sub_one_norm_le {m : ℕ} {Vtilde : Matrix (Fin n) (Fin m) ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hV : Matrix.spectralNorm (Vtildeᵀ * Vtilde - 1) ≤ δ) :
    Matrix.spectralNorm ((polarGramSqrt Vtilde)⁻¹ - 1) ≤ blockPolarChi δ :=
  (polarGramSqrt_spectral_bounds hδ1 hV).2.1 hδ0

theorem polarGramSqrt_sub_one_norm_le {m : ℕ} {Vtilde : Matrix (Fin n) (Fin m) ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hV : Matrix.spectralNorm (Vtildeᵀ * Vtilde - 1) ≤ δ) :
    Matrix.spectralNorm (polarGramSqrt Vtilde - 1) ≤ blockPolarChi δ * Real.sqrt (1 - δ) :=
  (polarGramSqrt_spectral_bounds hδ1 hV).2.2 hδ0

theorem polarGramSqrt_inv_norm_le {m : ℕ} {Vtilde : Matrix (Fin n) (Fin m) ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hV : Matrix.spectralNorm (Vtildeᵀ * Vtilde - 1) ≤ δ) :
    Matrix.spectralNorm (polarGramSqrt Vtilde)⁻¹ ≤ 1 + blockPolarChi δ := by
  have h1 : Matrix.spectralNorm (1 : Matrix (Fin m) (Fin m) ℝ) ≤ 1 :=
    (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by simp
  rw [show (polarGramSqrt Vtilde)⁻¹ = ((polarGramSqrt Vtilde)⁻¹ - 1) + 1 by rw [sub_add_cancel]]
  linarith [Matrix.spectralNorm_add_le ((polarGramSqrt Vtilde)⁻¹ - 1) 1,
    polarGramSqrt_inv_sub_one_norm_le hδ0 hδ1 hV]

theorem spectralNorm_le_sqrt_one_add {m : ℕ} {Vtilde : Matrix (Fin n) (Fin m) ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hV : Matrix.spectralNorm (Vtildeᵀ * Vtilde - 1) ≤ δ) :
    Matrix.spectralNorm Vtilde ≤ Real.sqrt (1 + δ) := by
  have h1 : Matrix.spectralNorm (1 : Matrix (Fin m) (Fin m) ℝ) ≤ 1 :=
    (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by simp
  refine (sq_le_sq₀ (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by linarith), ← Matrix.spectralNorm_transpose_mul_self,
    show Vtildeᵀ * Vtilde = (Vtildeᵀ * Vtilde - 1) + 1 by rw [sub_add_cancel]]
  linarith [Matrix.spectralNorm_add_le (Vtildeᵀ * Vtilde - 1) 1]

/-- Polar-normalized block `V_i = Ṽ_i (Ṽ_iᵀ Ṽ_i)^{-1/2}`. -/
noncomputable def polarNormalizedBlock {m : ℕ} (Vtilde : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ := Vtilde * (polarGramSqrt Vtilde)⁻¹

theorem polarNormalizedBlock_def {m : ℕ} (Vtilde : Matrix (Fin n) (Fin m) ℝ) :
    polarNormalizedBlock Vtilde = Vtilde * (polarGramSqrt Vtilde)⁻¹ := by rfl

theorem polarNormalizedBlock_isOrthonormalCols {m : ℕ} {Vtilde : Matrix (Fin n) (Fin m) ℝ}
    {δ : ℝ} (hδ1 : δ < 1) (hV : Matrix.spectralNorm (Vtildeᵀ * Vtilde - 1) ≤ δ) :
    (polarNormalizedBlock Vtilde).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, polarNormalizedBlock_def, Matrix.transpose_mul,
    polarGramSqrt_inv_transpose]
  let D := polarGramSqrt Vtilde
  have hdet := (Matrix.isUnit_iff_isUnit_det D).mp (polarGramSqrt_isUnit hδ1 hV)
  calc D⁻¹ * Vtildeᵀ * (Vtilde * D⁻¹) = (D⁻¹ * D) * (D * D⁻¹) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vtildeᵀ, ← polarGramSqrt_mul_self]
        simp only [Matrix.mul_assoc, D]
    _ = 1 := by rw [Matrix.nonsing_inv_mul D hdet, Matrix.mul_nonsing_inv D hdet, Matrix.one_mul]

/-- Block-diagonal polar scaling matrix `D = diag(D_0, ..., D_{k-1})`. -/
noncomputable def polarBlockDiag (Vtilde : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) :
    Matrix (BlockIdx r) (BlockIdx r) ℝ := Matrix.blockDiagonal' fun i ↦ polarGramSqrt (Vtilde i)

theorem polarBlockDiag_def (Vtilde : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) :
    polarBlockDiag Vtilde = Matrix.blockDiagonal' fun i ↦ polarGramSqrt (Vtilde i) := by rfl

/-- Concatenated polar-normalized basis `V = [V_0 ⋯ V_{k-1}]`. -/
noncomputable def polarNormalizedConcat (Vtilde : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) :
    Matrix (Fin n) (BlockIdx r) ℝ := blockHorizConcat fun i ↦ polarNormalizedBlock (Vtilde i)

theorem polarNormalizedConcat_def (Vtilde : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) :
    polarNormalizedConcat Vtilde = blockHorizConcat fun i ↦ polarNormalizedBlock (Vtilde i) := by
  rfl

theorem polarNormalizedConcat_eq_mul_inv
    {Vtilde : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ} {δ : ℝ} (hδ1 : δ < 1)
    (hV : ∀ i : Fin k, Matrix.spectralNorm ((Vtilde i)ᵀ * Vtilde i - 1) ≤ δ) :
    polarNormalizedConcat Vtilde = blockHorizConcat Vtilde * (polarBlockDiag Vtilde)⁻¹ := by
  rw [polarNormalizedConcat_def, polarBlockDiag_def,
    inv_blockDiagonal' fun i ↦ polarGramSqrt_isUnit hδ1 (hV i),
    blockHorizConcat_mul_blockDiagonal']; rfl

/-- Transported terminal coupling `H = D_{k+1} B_{k+1} D_k⁻¹`. -/
noncomputable def polarBoundaryH (hk : 0 < k)
    (Vtilde_last : Matrix (Fin n) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    (Wtilde : Matrix (Fin n) (Fin s) ℝ)
    (Blast : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ :=
  polarGramSqrt Wtilde * Blast * (polarGramSqrt Vtilde_last)⁻¹

theorem polarBoundaryH_def (hk : 0 < k)
    (Vtilde_last : Matrix (Fin n) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    (Wtilde : Matrix (Fin n) (Fin s) ℝ)
    (Blast : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ) :
    polarBoundaryH hk Vtilde_last Wtilde Blast =
      polarGramSqrt Wtilde * Blast * (polarGramSqrt Vtilde_last)⁻¹ := by rfl

/-- Transported residual `F = V (D T D⁻¹ - T) + F̃ D⁻¹` (`\label{eq:polar-transport}`). -/
noncomputable def polarTransportedF (Vtilde : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ)
    (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (Ftilde : Matrix (Fin n) (BlockIdx r) ℝ) :
    Matrix (Fin n) (BlockIdx r) ℝ :=
  polarNormalizedConcat Vtilde * (polarBlockDiag Vtilde * T * (polarBlockDiag Vtilde)⁻¹ - T) +
    Ftilde * (polarBlockDiag Vtilde)⁻¹

theorem polarTransportedF_def (Vtilde : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ)
    (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (Ftilde : Matrix (Fin n) (BlockIdx r) ℝ) :
    polarTransportedF Vtilde T Ftilde =
      polarNormalizedConcat Vtilde * (polarBlockDiag Vtilde * T * (polarBlockDiag Vtilde)⁻¹ - T) +
        Ftilde * (polarBlockDiag Vtilde)⁻¹ := by rfl

theorem polar_collected_recurrence (hk : 0 < k) {A : Matrix (Fin n) (Fin n) ℝ}
    {Vtilde : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ}
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} {Wtilde : Matrix (Fin n) (Fin s) ℝ}
    {Blast : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {Ftilde : Matrix (Fin n) (BlockIdx r) ℝ} {δ : ℝ} (hδ : δ < 1 / 2)
    (hV : ∀ i : Fin k, Matrix.spectralNorm ((Vtilde i)ᵀ * Vtilde i - 1) ≤ δ)
    (hW : Matrix.spectralNorm (Wtildeᵀ * Wtilde - 1) ≤ δ)
    (hRec : A * blockHorizConcat Vtilde = blockHorizConcat Vtilde * T +
      Wtilde * Blast * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + Ftilde) :
    let V := polarNormalizedConcat Vtilde; let W := polarNormalizedBlock Wtilde
    let H := polarBoundaryH hk (Vtilde ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) Wtilde Blast
    let F := polarTransportedF Vtilde T Ftilde
    (∀ i : Fin k, (V * blockInj r i).IsOrthonormalCols) ∧ W.IsOrthonormalCols ∧
      A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F := by
  dsimp only; have hδ1 : δ < 1 := by linarith
  let kLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩; let D := polarBlockDiag Vtilde
  have hV_eq := polarNormalizedConcat_eq_mul_inv hδ1 hV
  have hD_det := (Matrix.isUnit_iff_isUnit_det D).mp
    (isUnit_blockDiagonal' fun i ↦ polarGramSqrt_isUnit hδ1 (hV i))
  have hW_det := (Matrix.isUnit_iff_isUnit_det _).mp (polarGramSqrt_isUnit hδ1 hW)
  refine ⟨fun i ↦ ?_, polarNormalizedBlock_isOrthonormalCols hδ1 hW, ?_⟩
  · rw [polarNormalizedConcat_def, blockHorizConcat_mul_blockInj]
    exact polarNormalizedBlock_isOrthonormalCols hδ1 (hV i)
  · have hD_inv_last : (blockInj r kLast)ᵀ * D⁻¹ =
        (polarGramSqrt (Vtilde kLast))⁻¹ * (blockInj r kLast)ᵀ := by
      rw [show D = polarBlockDiag Vtilde from rfl, polarBlockDiag_def,
        inv_blockDiagonal' fun i ↦ polarGramSqrt_isUnit hδ1 (hV i),
        blockInj_transpose_mul_blockDiagonal']
    have hWH : polarNormalizedBlock Wtilde *
          (polarBoundaryH hk (Vtilde kLast) Wtilde Blast * (blockInj r kLast)ᵀ) =
        Wtilde * (Blast * ((blockInj r kLast)ᵀ * D⁻¹)) := by
      rw [polarNormalizedBlock_def, polarBoundaryH_def]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (polarGramSqrt Wtilde)⁻¹, Matrix.nonsing_inv_mul _ hW_det,
        Matrix.one_mul, ← hD_inv_last]
    calc A * polarNormalizedConcat Vtilde
        = (blockHorizConcat Vtilde * T + Wtilde * Blast * (blockInj r kLast)ᵀ + Ftilde) * D⁻¹ := by
          rw [hV_eq, ← Matrix.mul_assoc, hRec]
      _ = polarNormalizedConcat Vtilde * (D * T * D⁻¹) +
            (polarNormalizedBlock Wtilde *
              (polarBoundaryH hk (Vtilde kLast) Wtilde Blast * (blockInj r kLast)ᵀ) +
              Ftilde * D⁻¹) := by
          rw [← Matrix.mul_one (blockHorizConcat Vtilde), ← Matrix.nonsing_inv_mul D hD_det,
            ← Matrix.mul_assoc (blockHorizConcat Vtilde) D⁻¹ D, ← hV_eq]
          simp only [Matrix.add_mul, Matrix.mul_assoc, add_assoc, D]; rw [← hWH]
      _ = polarNormalizedConcat Vtilde * T +
            polarNormalizedBlock Wtilde * polarBoundaryH hk (Vtilde kLast) Wtilde Blast *
              (blockInj r kLast)ᵀ + polarTransportedF Vtilde T Ftilde := by
          rw [polarTransportedF_def, Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel

private lemma blockDiagonal'_sub_one (f : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ) :
    Matrix.blockDiagonal' f - 1 = Matrix.blockDiagonal' (fun i ↦ f i - 1) := by
  rw [← Matrix.blockDiagonal'_one]; ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j
  · subst hij; simp [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hij,
      show (⟨i, a⟩ : BlockIdx r) ≠ ⟨j, b⟩ from fun h ↦ hij (congrArg Sigma.fst h)]

private lemma spectralNorm_mul_three_le {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] [Fintype ι₄] [DecidableEq ι₂] [DecidableEq ι₃] [DecidableEq ι₄]
    (X : Matrix ι₁ ι₂ ℝ) (Y : Matrix ι₂ ι₃ ℝ) (Z : Matrix ι₃ ι₄ ℝ) :
    Matrix.spectralNorm (X * Y * Z) ≤
      Matrix.spectralNorm X * Matrix.spectralNorm Y * Matrix.spectralNorm Z :=
  (Matrix.spectralNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg Z))

private lemma spectralNorm_mul_four_le {ι₁ ι₂ ι₃ ι₄ ι₅ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] [Fintype ι₅]
    [DecidableEq ι₂] [DecidableEq ι₃] [DecidableEq ι₄] [DecidableEq ι₅]
    (W : Matrix ι₁ ι₂ ℝ) (X : Matrix ι₂ ι₃ ℝ) (Y : Matrix ι₃ ι₄ ℝ) (Z : Matrix ι₄ ι₅ ℝ) :
    Matrix.spectralNorm (W * X * Y * Z) ≤ Matrix.spectralNorm W * Matrix.spectralNorm X *
      Matrix.spectralNorm Y * Matrix.spectralNorm Z :=
  (Matrix.spectralNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (spectralNorm_mul_three_le W X Y) (Matrix.spectralNorm_nonneg Z))

theorem polarTransportedF_norm_le {Vtilde : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ}
    (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (Ftilde : Matrix (Fin n) (BlockIdx r) ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hV : ∀ i : Fin k, Matrix.spectralNorm ((Vtilde i)ᵀ * Vtilde i - 1) ≤ δ) :
    Matrix.spectralNorm (polarTransportedF Vtilde T Ftilde) ≤
      2 * Real.sqrt k * blockPolarChi δ * Matrix.spectralNorm T +
        Matrix.spectralNorm Ftilde / Real.sqrt (1 - δ) := by
  have hδ1 : δ < 1 := by linarith
  have hr_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (by linarith)
  have hchi_nn := blockPolarChi_nonneg hδ0
  let V := polarNormalizedConcat Vtilde; let D := polarBlockDiag Vtilde
  have hV_norm : Matrix.spectralNorm V ≤ Real.sqrt k :=
    spectralNorm_blockHorizConcat_le fun i ↦ polarNormalizedBlock_isOrthonormalCols hδ1 (hV i)
  have hD_sub : Matrix.spectralNorm (D - 1) ≤ blockPolarChi δ * Real.sqrt (1 - δ) := by
    rw [show D = polarBlockDiag Vtilde from rfl, polarBlockDiag_def, blockDiagonal'_sub_one]
    exact spectralNorm_blockDiagonal'_le _ (mul_nonneg hchi_nn hr_pos.le) fun i ↦
      polarGramSqrt_sub_one_norm_le hδ0 hδ1 (hV i)
  have hDinv_norm : Matrix.spectralNorm D⁻¹ ≤ 1 / Real.sqrt (1 - δ) := by
    rw [show D = polarBlockDiag Vtilde from rfl, polarBlockDiag_def,
      inv_blockDiagonal' fun i ↦ polarGramSqrt_isUnit hδ1 (hV i), ← one_add_blockPolarChi hδ1]
    exact spectralNorm_blockDiagonal'_le _ (by linarith) fun i ↦
      polarGramSqrt_inv_norm_le hδ0 hδ1 (hV i)
  have hDinv_sub : Matrix.spectralNorm (D⁻¹ - 1) ≤ blockPolarChi δ := by
    rw [show D = polarBlockDiag Vtilde from rfl, polarBlockDiag_def,
      inv_blockDiagonal' fun i ↦ polarGramSqrt_isUnit hδ1 (hV i), blockDiagonal'_sub_one]
    exact spectralNorm_blockDiagonal'_le _ hchi_nn fun i ↦
      polarGramSqrt_inv_sub_one_norm_le hδ0 hδ1 (hV i)
  have hT_diff : Matrix.spectralNorm (D * T * D⁻¹ - T) ≤
      2 * blockPolarChi δ * Matrix.spectralNorm T := by
    have ht1 : Matrix.spectralNorm ((D - 1) * T * D⁻¹) ≤
        blockPolarChi δ * Matrix.spectralNorm T :=
      (spectralNorm_mul_three_le _ _ _).trans
        ((mul_le_mul (mul_le_mul hD_sub le_rfl (Matrix.spectralNorm_nonneg T)
          (mul_nonneg hchi_nn hr_pos.le)) hDinv_norm (Matrix.spectralNorm_nonneg D⁻¹)
          (mul_nonneg (mul_nonneg hchi_nn hr_pos.le) (Matrix.spectralNorm_nonneg T))).trans_eq
          (by field_simp [hr_pos.ne']))
    have ht2 : Matrix.spectralNorm (T * (D⁻¹ - 1)) ≤ blockPolarChi δ * Matrix.spectralNorm T :=
      (Matrix.spectralNorm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left hDinv_sub (Matrix.spectralNorm_nonneg T)).trans_eq
          (mul_comm _ _))
    rw [show D * T * D⁻¹ - T = (D - 1) * T * D⁻¹ + T * (D⁻¹ - 1) by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel]
    exact (Matrix.spectralNorm_add_le _ _).trans (by linarith)
  rw [polarTransportedF_def]
  exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add
    ((Matrix.spectralNorm_mul_le _ _).trans ((mul_le_mul hV_norm hT_diff
      (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)))
    ((Matrix.spectralNorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hDinv_norm
      (Matrix.spectralNorm_nonneg Ftilde)).trans_eq (mul_one_div _ _))))

/-- Transported adjacent-block envelope `q̄_i = (1 + χ) q_{i-1} + (1 + χ)(1 + δ)χ ‖B_i‖_2`
(`\label{eq:transported-adjacent-envelope}`). -/
noncomputable def blockTransportedAdjEnv (δ qPrev normB : ℝ) : ℝ :=
  (1 + blockPolarChi δ) * qPrev + (1 + blockPolarChi δ) * (1 + δ) * blockPolarChi δ * normB

theorem blockTransportedAdjEnv_def (δ qPrev normB : ℝ) :
    blockTransportedAdjEnv δ qPrev normB = (1 + blockPolarChi δ) * qPrev +
      (1 + blockPolarChi δ) * (1 + δ) * blockPolarChi δ * normB := by rfl

theorem blockTransportedAdjEnv_nonneg {δ qPrev normB : ℝ} (hδ0 : 0 ≤ δ) (hq : 0 ≤ qPrev)
    (hB : 0 ≤ normB) : 0 ≤ blockTransportedAdjEnv δ qPrev normB := by
  rw [blockTransportedAdjEnv_def]; have hchi := blockPolarChi_nonneg hδ0; positivity

theorem polar_transported_adjacent_bound {rPrev rCur : ℕ}
    {VtildePrev : Matrix (Fin n) (Fin rPrev) ℝ} {VtildeCur : Matrix (Fin n) (Fin rCur) ℝ}
    (B : Matrix (Fin rCur) (Fin rPrev) ℝ) {δ qPrev : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hVp : Matrix.spectralNorm (VtildePrevᵀ * VtildePrev - 1) ≤ δ)
    (hVc : Matrix.spectralNorm (VtildeCurᵀ * VtildeCur - 1) ≤ δ)
    (hq1 : Matrix.spectralNorm (B * VtildePrevᵀ * VtildeCur) ≤ qPrev)
    (hq2 : Matrix.spectralNorm (VtildePrevᵀ * VtildeCur * B) ≤ qPrev) :
    let Vp := polarNormalizedBlock VtildePrev; let Vc := polarNormalizedBlock VtildeCur
    max (Matrix.spectralNorm (B * Vpᵀ * Vc)) (Matrix.spectralNorm (Vpᵀ * Vc * B)) ≤
      blockTransportedAdjEnv δ qPrev (Matrix.spectralNorm B) := by
  dsimp only; have hδ1 : δ < 1 := by linarith
  have hchi := blockPolarChi_nonneg hδ0
  have h1c : 0 ≤ 1 + blockPolarChi δ := add_nonneg zero_le_one hchi
  have h1d : 0 ≤ 1 + δ := by linarith
  let Dp := polarGramSqrt VtildePrev; let Dc := polarGramSqrt VtildeCur
  have hDp_inv := polarGramSqrt_inv_norm_le hδ0 hδ1 hVp
  have hDc_inv := polarGramSqrt_inv_norm_le hδ0 hδ1 hVc
  have hDp_sub := polarGramSqrt_inv_sub_one_norm_le hδ0 hδ1 hVp
  have hDc_sub := polarGramSqrt_inv_sub_one_norm_le hδ0 hδ1 hVc
  have hqnn' : 0 ≤ qPrev := (Matrix.spectralNorm_nonneg _).trans hq1
  have hBnn := Matrix.spectralNorm_nonneg B; have hDcinv_nn := Matrix.spectralNorm_nonneg Dc⁻¹
  have hcross : Matrix.spectralNorm (VtildePrevᵀ * VtildeCur) ≤ 1 + δ :=
    (Matrix.spectralNorm_mul_le _ _).trans <| by
      rw [Matrix.spectralNorm_transpose]
      exact (mul_le_mul (spectralNorm_le_sqrt_one_add hδ0 hVp)
        (spectralNorm_le_sqrt_one_add hδ0 hVc) (Matrix.spectralNorm_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by linarith))
  have hVpVc : (polarNormalizedBlock VtildePrev)ᵀ * polarNormalizedBlock VtildeCur =
      Dp⁻¹ * (VtildePrevᵀ * VtildeCur) * Dc⁻¹ := by
    rw [polarNormalizedBlock_def, polarNormalizedBlock_def, Matrix.transpose_mul,
      polarGramSqrt_inv_transpose]; simp only [Matrix.mul_assoc, Dp, Dc]
  have hmul4 : ∀ {x1 x2 x3 x4 y1 y2 y3 y4 : ℝ}, 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 →
      0 ≤ y1 → 0 ≤ y2 → 0 ≤ y3 → x1 ≤ y1 → x2 ≤ y2 → x3 ≤ y3 → x4 ≤ y4 →
      x1 * x2 * x3 * x4 ≤ y1 * y2 * y3 * y4 := fun _ hx2 hx3 hx4 hy1 hy2 hy3 h1 h2 h3 h4 ↦
    mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hx2 hy1) h3 hx3 (mul_nonneg hy1 hy2)) h4 hx4
      (mul_nonneg (mul_nonneg hy1 hy2) hy3)
  rw [blockTransportedAdjEnv_def, max_le_iff]; constructor
  · refine (show Matrix.spectralNorm (B * (polarNormalizedBlock VtildePrev)ᵀ *
        polarNormalizedBlock VtildeCur) ≤ _ from ?_)
    rw [show B * (polarNormalizedBlock VtildePrev)ᵀ * polarNormalizedBlock VtildeCur =
        B * VtildePrevᵀ * VtildeCur * Dc⁻¹ + B * (Dp⁻¹ - 1) * (VtildePrevᵀ * VtildeCur) * Dc⁻¹ by
      rw [Matrix.mul_assoc B _ (polarNormalizedBlock VtildeCur), hVpVc]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel]
    exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add
      ((Matrix.spectralNorm_mul_le _ _).trans
        ((mul_le_mul hq1 hDc_inv hDcinv_nn hqnn').trans_eq (mul_comm _ _)))
      ((spectralNorm_mul_four_le _ _ _ _).trans ((hmul4 hBnn (Matrix.spectralNorm_nonneg _)
        (Matrix.spectralNorm_nonneg _) hDcinv_nn hBnn hchi h1d le_rfl hDp_sub hcross
        hDc_inv).trans_eq (by ring))))
  · rw [show (polarNormalizedBlock VtildePrev)ᵀ * polarNormalizedBlock VtildeCur * B =
        Dp⁻¹ * (VtildePrevᵀ * VtildeCur * B) + Dp⁻¹ * (VtildePrevᵀ * VtildeCur) * (Dc⁻¹ - 1) * B by
      rw [hVpVc]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      abel]
    exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add
      ((Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul hDp_inv hq2 (Matrix.spectralNorm_nonneg _) h1c))
      ((spectralNorm_mul_four_le _ _ _ _).trans (hmul4 (Matrix.spectralNorm_nonneg _)
        (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _) hBnn h1c h1d hchi
        hDp_inv hcross hDc_sub le_rfl)))

theorem polar_terminal_product (hk : 0 < k)
    (Vtilde_last : Matrix (Fin n) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    (Wtilde : Matrix (Fin n) (Fin s) ℝ)
    (Blast : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    {δ : ℝ} (hδ1 : δ < 1) (hW : Matrix.spectralNorm (Wtildeᵀ * Wtilde - 1) ≤ δ) :
    (polarNormalizedBlock Vtilde_last)ᵀ * polarNormalizedBlock Wtilde *
        polarBoundaryH hk Vtilde_last Wtilde Blast =
      (polarGramSqrt Vtilde_last)⁻¹ * (Vtilde_lastᵀ * Wtilde * Blast) *
        (polarGramSqrt Vtilde_last)⁻¹ := by
  have hW_det := (Matrix.isUnit_iff_isUnit_det _).mp (polarGramSqrt_isUnit hδ1 hW)
  rw [polarNormalizedBlock_def, polarNormalizedBlock_def, polarBoundaryH_def,
    Matrix.transpose_mul, polarGramSqrt_inv_transpose]
  calc (polarGramSqrt Vtilde_last)⁻¹ * Vtilde_lastᵀ * (Wtilde * (polarGramSqrt Wtilde)⁻¹) *
        (polarGramSqrt Wtilde * Blast * (polarGramSqrt Vtilde_last)⁻¹)
      = (polarGramSqrt Vtilde_last)⁻¹ * (Vtilde_lastᵀ * Wtilde) *
          ((polarGramSqrt Wtilde)⁻¹ * polarGramSqrt Wtilde) * Blast *
          (polarGramSqrt Vtilde_last)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (polarGramSqrt Vtilde_last)⁻¹ * (Vtilde_lastᵀ * Wtilde * Blast) *
          (polarGramSqrt Vtilde_last)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hW_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem polar_terminal_bound (hk : 0 < k)
    {Vtilde_last : Matrix (Fin n) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {Wtilde : Matrix (Fin n) (Fin s) ℝ}
    (Blast : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    {δ qk : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hVk : Matrix.spectralNorm (Vtilde_lastᵀ * Vtilde_last - 1) ≤ δ)
    (hW : Matrix.spectralNorm (Wtildeᵀ * Wtilde - 1) ≤ δ)
    (hqk : Matrix.spectralNorm (Vtilde_lastᵀ * Wtilde * Blast) ≤ qk) :
    Matrix.spectralNorm ((polarNormalizedBlock Vtilde_last)ᵀ * polarNormalizedBlock Wtilde *
      polarBoundaryH hk Vtilde_last Wtilde Blast) ≤ (1 + blockPolarChi δ) ^ 2 * qk := by
  rw [polar_terminal_product hk Vtilde_last Wtilde Blast hδ1 hW]
  have hDk := polarGramSqrt_inv_norm_le hδ0 hδ1 hVk
  have h1c : 0 ≤ 1 + blockPolarChi δ := add_nonneg zero_le_one (blockPolarChi_nonneg hδ0)
  have hqk_nn : 0 ≤ qk := (Matrix.spectralNorm_nonneg _).trans hqk
  exact (spectralNorm_mul_three_le _ _ _).trans ((mul_le_mul
    (mul_le_mul hDk hqk (Matrix.spectralNorm_nonneg _) h1c) hDk (Matrix.spectralNorm_nonneg _)
    (mul_nonneg h1c hqk_nn)).trans_eq (by ring))

theorem blockDiagMax_polar_le (hk : 0 < k)
    {Vtilde : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ} {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    (hTri : IsBlockTridiag T) {Wtilde : Matrix (Fin n) (Fin s) ℝ}
    (Blast : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hV : ∀ i : Fin k, Matrix.spectralNorm ((Vtilde i)ᵀ * Vtilde i - 1) ≤ δ)
    (hW : Matrix.spectralNorm (Wtildeᵀ * Wtilde - 1) ≤ δ)
    (q : Fin k → ℝ) (hq_adj : ∀ i : Fin k, ∀ hi : 0 < (i : ℕ),
      let ip : Fin k := ⟨(i : ℕ) - 1, by omega⟩; let B := blockSubmatrix T i ip
      Matrix.spectralNorm (B * (Vtilde ip)ᵀ * Vtilde i) ≤ q ip ∧
      Matrix.spectralNorm ((Vtilde ip)ᵀ * Vtilde i * B) ≤ q ip)
    (hqk : Matrix.spectralNorm ((Vtilde ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ * Wtilde * Blast) ≤
      q ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) :
    let kLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let V := polarNormalizedConcat Vtilde; let W := polarNormalizedBlock Wtilde
    let H := polarBoundaryH hk (Vtilde kLast) Wtilde Blast
    let qbar : Fin k → ℝ := fun i ↦ if h : 0 < (i : ℕ) then blockTransportedAdjEnv δ
      (q ⟨(i : ℕ) - 1, by omega⟩) (Matrix.spectralNorm (blockSubmatrix T i ⟨(i : ℕ) - 1, by omega⟩))
      else 0
    let intMax : ℝ := if h : (Finset.univ : Finset (Fin (k - 1))).Nonempty then
      Finset.univ.sup' h fun i ↦ qbar ⟨(i : ℕ), by omega⟩ + qbar ⟨(i : ℕ) + 1, by omega⟩ else 0
    blockDiagMax (blockGlobalM hk T V W H) ≤
      max intMax (qbar kLast + (1 + blockPolarChi δ) ^ 2 * q kLast) := by
  dsimp only; have hδ1 : δ < 1 := by linarith
  let kLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let V := polarNormalizedConcat Vtilde; let W := polarNormalizedBlock Wtilde
  let H := polarBoundaryH hk (Vtilde kLast) Wtilde Blast
  let qbar : Fin k → ℝ := fun i ↦ if h : 0 < (i : ℕ) then blockTransportedAdjEnv δ
    (q ⟨(i : ℕ) - 1, by omega⟩) (Matrix.spectralNorm (blockSubmatrix T i ⟨(i : ℕ) - 1, by omega⟩))
    else 0
  let intMax : ℝ := if h : (Finset.univ : Finset (Fin (k - 1))).Nonempty then
    Finset.univ.sup' h fun i ↦ qbar ⟨(i : ℕ), by omega⟩ + qbar ⟨(i : ℕ) + 1, by omega⟩ else 0
  have hV_blk : ∀ i : Fin k, V * blockInj r i = polarNormalizedBlock (Vtilde i) := fun i ↦ by
    change polarNormalizedConcat Vtilde * blockInj r i = _
    rw [polarNormalizedConcat_def, blockHorizConcat_mul_blockInj]
  have hqbar : ∀ i : Fin k, ∀ hi : 0 < (i : ℕ), let ip : Fin k := ⟨(i : ℕ) - 1, by omega⟩
      let B := blockSubmatrix T i ip
      max (Matrix.spectralNorm (B * (V * blockInj r ip)ᵀ * (V * blockInj r i)))
        (Matrix.spectralNorm ((V * blockInj r ip)ᵀ * (V * blockInj r i) * B)) ≤ qbar i := by
    intro i hi; dsimp only; rw [hV_blk, hV_blk]; have hq_i := hq_adj i hi
    rw [show qbar i = blockTransportedAdjEnv δ (q ⟨(i : ℕ) - 1, by omega⟩)
      (Matrix.spectralNorm (blockSubmatrix T i ⟨(i : ℕ) - 1, by omega⟩)) from
        dite_eq_left_of_eq_true (eq_true hi)]
    exact polar_transported_adjacent_bound _ hδ0 hδ (hV _) (hV i) hq_i.1 hq_i.2
  rw [blockDiagMax_le_iff hk]; intro i; by_cases hi_int : (i : ℕ) + 1 < k
  · have hMii := blockSubmatrix_blockGlobalM_interior hk hTri V W H hi_int
    let ip : Fin k := ⟨(i : ℕ) - 1, by omega⟩; let j : Fin k := ⟨(i : ℕ) + 1, hi_int⟩
    let t1 := if h0 : 0 < (i : ℕ) then
      blockSubmatrix T i ip * ((V * blockInj r ip)ᵀ * (V * blockInj r i)) else 0
    let t2 := ((V * blockInj r i)ᵀ * (V * blockInj r j)) * blockSubmatrix T j i
    have ht1 : Matrix.spectralNorm t1 ≤ qbar i := by
      dsimp only [t1]; split_ifs with h0
      · rw [← Matrix.mul_assoc]; exact (le_max_left _ _).trans (hqbar i h0)
      · rw [Matrix.spectralNorm_zero]; dsimp only [qbar]
        rw [dite_eq_right_of_eq_false (eq_false h0)]
    have ht2 : Matrix.spectralNorm t2 ≤ qbar j :=
      (congrArg (fun p ↦ Matrix.spectralNorm ((V * blockInj r p)ᵀ * (V * blockInj r j) *
        blockSubmatrix T j p) ≤ qbar j) (Fin.ext rfl : (⟨(j : ℕ) - 1, _⟩ : Fin k) = i)).mp
        ((le_max_right _ _).trans (hqbar j (by dsimp [j]; omega)))
    have hmem : (⟨(i : ℕ), by omega⟩ : Fin (k - 1)) ∈ Finset.univ := Finset.mem_univ _
    have hint : qbar i + qbar j ≤ intMax := by
      dsimp only [intMax]; rw [dite_eq_left_of_eq_true (eq_true ⟨_, hmem⟩)]
      exact (Finset.le_sup' (fun l : Fin (k - 1) ↦
        qbar ⟨(l : ℕ), by omega⟩ + qbar ⟨(l : ℕ) + 1, by omega⟩) hmem).trans_eq' (by simp [j])
    exact (((hMii ▸ Matrix.spectralNorm_sub_le t1 t2).trans
      (add_le_add ht1 ht2)).trans hint).trans (le_max_left _ _)
  · have hi_last : i = kLast := Fin.ext (by change (i : ℕ) = k - 1; omega); subst hi_last
    have hMkk := blockSubmatrix_blockGlobalM_terminal hk hTri V W H
    let kp : Fin k := ⟨k - 2, by omega⟩
    let t1 := if h1 : 1 < k then
      blockSubmatrix T kLast kp * ((V * blockInj r kp)ᵀ * (V * blockInj r kLast)) else 0
    have ht1 : Matrix.spectralNorm t1 ≤ qbar kLast := by
      dsimp only [t1]; split_ifs with h1
      · rw [← Matrix.mul_assoc]
        exact (congrArg (fun p ↦ Matrix.spectralNorm (blockSubmatrix T kLast p *
          (V * blockInj r p)ᵀ * (V * blockInj r kLast)) ≤ qbar kLast)
          (Fin.ext (by dsimp [kLast, kp]; omega) : (⟨(kLast : ℕ) - 1, _⟩ : Fin k) = kp)).mp
          ((le_max_left _ _).trans (hqbar kLast (by dsimp [kLast]; omega)))
      · have h0 : ¬ 0 < (kLast : ℕ) := by dsimp [kLast]; omega
        rw [Matrix.spectralNorm_zero]; dsimp only [qbar]
        rw [dite_eq_right_of_eq_false (eq_false h0)]
    have ht2 : Matrix.spectralNorm ((V * blockInj r kLast)ᵀ * W * H) ≤
        (1 + blockPolarChi δ) ^ 2 * q kLast := by
      rw [hV_blk kLast]; exact polar_terminal_bound hk Blast hδ0 hδ1 (hV kLast) hW hqk
    exact ((hMkk ▸ Matrix.spectralNorm_sub_le t1 ((V * blockInj r kLast)ᵀ * W * H)).trans
      (add_le_add ht1 ht2)).trans (le_max_right _ _)

end PolarNormalization

end Papers.arxiv_2609_08066
