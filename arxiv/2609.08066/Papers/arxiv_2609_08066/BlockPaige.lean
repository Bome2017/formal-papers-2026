module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.BlockExactClusters
public import Papers.arxiv_2609_08066.BlockGlobalModel
public import Papers.arxiv_2609_08066.BlockPaigeFreedom
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Paige Identities, Inexact Operations, and SPD Preconditioning

Formalizes Theorem `\label{thm:block-paige}` (physical residual, `\label{eq:block-paige-core}`,
`\label{eq:block-paige-diag}`, `\label{eq:block-paige-offdiag}`,
`\label{eq:block-paige-consequences}`, and `‖y_i‖_2 ≤ √k`), its bridge to `paigeSolutionSpace`,
Corollary `\label{cor:block-paige-consequences}`, Corollary `\label{cor:inexact-paige}`
(`\label{eq:inexact-collected}`–`\label{eq:inexact-total-error}`), the SPD `M`-preconditioned
coordinate reduction (`M^{-1/2} A M^{-1/2}`, `M^{1/2} V_i`, columnwise and blockwise solve
error bounds), and a joint rational non-vacuity witness from `arXiv:2609.08066` under standard
Lean axioms.

## Main declarations

- `block_paige_residual`, `block_paige_core`, `block_paige_diag_eq`, `block_paige_offdiag`,
  `block_paige_identities`, `paige_system_satisfied_of_block_paige`.
- `cor_block_paige_consequences`.
- `inexact_total_error_le`, `cor_inexact_paige`.
- `precondBarA`, `precondBarBlock`, `isSymm_precondBarA`, `mInner_selfAdjoint_inv_mul`,
  `transpose_mul_precondBarBlock`, `energyNorm_eq_norm_sqrt_mulVec`,
  `precond_column_solve_error_le`, `precond_block_solve_error_le`, `precond_inexact_paige`.
- `block_paige_joint_witness`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`):
  - Section `\label{sec:block-paige}`: Theorem `\label{thm:block-paige}`,
    `\label{eq:block-paige-core}`, `\label{eq:block-paige-diag}`,
    `\label{eq:block-paige-offdiag}`, `\label{eq:block-paige-consequences}`, and
    Corollary `\label{cor:block-paige-consequences}`.
  - Section `\label{sec:inexact}`: Corollary `\label{cor:inexact-paige}`
    (`\label{eq:inexact-collected}`, `\label{eq:inexact-total-error}`) and SPD
    `M`-preconditioned reduction (`main.tex:2136-2154`).
-/

public section

namespace Papers.arxiv_2609_08066

open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator

/-! ### Helper Inner-Product and Norm Lemmas -/

section PaigeHelpers

private lemma dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma norm_toLp_eq_one_of_dotProduct_self {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : v ⬝ᵥ v = 1) : ‖WithLp.toLp 2 v‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [← dotProduct_self_eq_norm_sq, hv]
  nlinarith [norm_nonneg (WithLp.toLp 2 v)]

private lemma real_inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ ι), WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply', conj_trivial]

private lemma abs_dotProduct_le_norm_mul_norm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [← real_inner_toLp_eq_dotProduct u v]
  exact abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma norm_mulVec_le_spectralNorm_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ) (x : ι₂ → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ Matrix.spectralNorm M * ‖WithLp.toLp 2 x‖ := by
  rw [Matrix.spectralNorm_eq_l2OpNorm]
  simpa [Matrix.toEuclideanLin] using M.l2_opNorm_mulVec (WithLp.toLp 2 x)

private lemma mulVec_dotProduct {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (x : ι₂ → ℝ) (z : ι₁ → ℝ) :
    (M *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (Mᵀ *ᵥ z) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

end PaigeHelpers

/-! ### Theorem `thm:block-paige`: Block Paige Identities and Bridge to `prop:dof` -/

section BlockPaigeIdentities

variable {n k s : ℕ} {r : Fin k → ℕ}

/-- Full physical residual for a Ritz pair `(θ, sVec)` of `T`:
`A *ᵥ (V *ᵥ sVec) - θ • (V *ᵥ sVec) = W *ᵥ ((H * E_kᵀ) *ᵥ sVec) + F *ᵥ sVec`. -/
theorem block_paige_residual (hk : 0 < k) {A : Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} {V : Matrix (Fin n) (BlockIdx r) ℝ}
    {W : Matrix (Fin n) (Fin s) ℝ}
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    {θ : ℝ} {sVec : BlockIdx r → ℝ} (hEig : T *ᵥ sVec = θ • sVec) :
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    A *ᵥ (V *ᵥ sVec) - θ • (V *ᵥ sVec) = W *ᵥ ((H * Ekᵀ) *ᵥ sVec) + F *ᵥ sVec := by
  dsimp only
  have h := congrArg (· *ᵥ sVec) hRec
  rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    hEig, Matrix.mulVec_smul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, add_assoc] at h
  exact sub_eq_iff_eq_add'.mpr h

/-- Core commutator identity (`\label{eq:block-paige-core}`):
`(θ_j - θ_i) * (s_j ⬝ᵥ (U *ᵥ s_i)) = s_j ⬝ᵥ (M *ᵥ s_i) + g_j ⬝ᵥ w_i`. -/
theorem block_paige_core (hk : 0 < k) {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    {θi θj : ℝ} {si sj : BlockIdx r → ℝ}
    (hi : T *ᵥ si = θi • si) (hj : T *ᵥ sj = θj • sj) :
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let U := blockStrictUpperGram V
    let M := blockGlobalM hk T V W H
    let wi := (H * Ekᵀ) *ᵥ si
    let gj := Wᵀ *ᵥ (V *ᵥ sj)
    (θj - θi) * (sj ⬝ᵥ (U *ᵥ si)) = sj ⬝ᵥ (M *ᵥ si) + gj ⬝ᵥ wi := by
  dsimp only
  let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let U := blockStrictUpperGram V
  let M := blockGlobalM hk T V W H
  have hTU : T * U - U * T = M + (Vᵀ * W) * (H * Ekᵀ) := by
    rw [show M = T * U - U * T - (Vᵀ * W) * H * Ekᵀ from blockGlobalM_def hk T V W H]
    simp only [Matrix.mul_assoc]
    abel
  have hlhs : sj ⬝ᵥ ((T * U - U * T) *ᵥ si) = (θj - θi) * (sj ⬝ᵥ (U *ᵥ si)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hi, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT.eq, hj, smul_dotProduct,
      smul_eq_mul]
    ring
  have hrhs : sj ⬝ᵥ ((M + (Vᵀ * W) * (H * Ekᵀ)) *ᵥ si) =
      sj ⬝ᵥ (M *ᵥ si) + (Wᵀ *ᵥ (V *ᵥ sj)) ⬝ᵥ ((H * Ekᵀ) *ᵥ si) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  rw [← hlhs, hTU, hrhs]

/-- Diagonal block Paige identity (`\label{eq:block-paige-diag}`) for a single unit eigenpair
`(θ, sVec)` of `T`. -/
theorem block_paige_diag_eq (hk : 0 < k) {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm)
    (V : Matrix (Fin n) (BlockIdx r) ℝ) (W : Matrix (Fin n) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    {θ : ℝ} {sVec : BlockIdx r → ℝ} (hEig : T *ᵥ sVec = θ • sVec) (hs : sVec ⬝ᵥ sVec = 1) :
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let M := blockGlobalM hk T V W H
    let w := (H * Ekᵀ) *ᵥ sVec
    let g := Wᵀ *ᵥ (V *ᵥ sVec)
    g ⬝ᵥ w = -(sVec ⬝ᵥ (M *ᵥ sVec)) ∧ |g ⬝ᵥ w| ≤ Matrix.spectralNorm M := by
  dsimp only
  let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let M := blockGlobalM hk T V W H
  have hcore := block_paige_core hk hT V W H hEig hEig
  dsimp only at hcore
  rw [sub_self, zero_mul] at hcore
  have heq : (Wᵀ *ᵥ (V *ᵥ sVec)) ⬝ᵥ ((H * Ekᵀ) *ᵥ sVec) = -(sVec ⬝ᵥ (M *ᵥ sVec)) := by linarith
  refine ⟨heq, ?_⟩
  rw [heq, abs_neg]
  have hs_norm : ‖WithLp.toLp 2 sVec‖ = 1 := norm_toLp_eq_one_of_dotProduct_self hs
  calc |sVec ⬝ᵥ (M *ᵥ sVec)|
      ≤ ‖WithLp.toLp 2 sVec‖ * ‖WithLp.toLp 2 (M *ᵥ sVec)‖ :=
        abs_dotProduct_le_norm_mul_norm _ _
    _ ≤ ‖WithLp.toLp 2 sVec‖ * (Matrix.spectralNorm M * ‖WithLp.toLp 2 sVec‖) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_le_spectralNorm_mul M sVec) (norm_nonneg _)
    _ = Matrix.spectralNorm M := by rw [hs_norm]; ring

/-- Off-diagonal block Paige identity (`\label{eq:block-paige-offdiag}`) for orthogonal eigenpairs
`(θi, si)` and `(θj, sj)` (`sj ⬝ᵥ si = 0`). -/
theorem block_paige_offdiag (hk : 0 < k) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ l : Fin k, (V * blockInj r l).IsOrthonormalCols)
    (W : Matrix (Fin n) (Fin s) ℝ)
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    {θi θj : ℝ} {si sj : BlockIdx r → ℝ}
    (hi : T *ᵥ si = θi • si) (hj : T *ᵥ sj = θj • sj) (horth : sj ⬝ᵥ si = 0) :
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let yi := V *ᵥ si; let yj := V *ᵥ sj
    let wi := (H * Ekᵀ) *ᵥ si; let wj := (H * Ekᵀ) *ᵥ sj
    let gi := Wᵀ *ᵥ yi; let gj := Wᵀ *ᵥ yj
    (θj - θi) * (yj ⬝ᵥ yi) = gj ⬝ᵥ wi - gi ⬝ᵥ wj + sj ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ si) := by
  dsimp only
  let U := blockStrictUpperGram V
  let M := blockGlobalM hk T V W H
  have h1 := block_paige_core hk hT V W H hi hj
  have h2 := block_paige_core hk hT V W H hj hi
  have hU_sym : sj ⬝ᵥ ((U + Uᵀ) *ᵥ si) = (V *ᵥ sj) ⬝ᵥ (V *ᵥ si) := by
    have hGram := transpose_mul_self_eq_one_add_blockStrictUpperGram V hV
    have hUeq : U + Uᵀ = Vᵀ * V - 1 := by
      change blockStrictUpperGram V + (blockStrictUpperGram V)ᵀ = Vᵀ * V - 1
      rw [hGram]; abel
    rw [hUeq, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, horth, sub_zero,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  have hU_left : (θj - θi) * (sj ⬝ᵥ (U *ᵥ si)) - (θi - θj) * (si ⬝ᵥ (U *ᵥ sj)) =
      (θj - θi) * ((V *ᵥ sj) ⬝ᵥ (V *ᵥ si)) := by
    have htr : si ⬝ᵥ (U *ᵥ sj) = sj ⬝ᵥ (Uᵀ *ᵥ si) := by
      rw [dotProduct_comm, ← mulVec_dotProduct, dotProduct_comm]
    rw [← hU_sym, Matrix.add_mulVec, dotProduct_add, htr]
    ring
  have hM_right : sj ⬝ᵥ (M *ᵥ si) - si ⬝ᵥ (M *ᵥ sj) =
      sj ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ si) := by
    have htr : si ⬝ᵥ (M *ᵥ sj) = sj ⬝ᵥ (Mᵀ *ᵥ si) := by
      rw [dotProduct_comm, ← mulVec_dotProduct, dotProduct_comm]
    rw [htr, ← dotProduct_sub, ← Matrix.sub_mulVec, blockGlobalM_sub_transpose hk hA hT hV hRec]
  linarith

/-- **Theorem `\label{thm:block-paige}` (Block Paige identities)**:
for any orthonormal eigenpairs `(θ_i, s_i)` of `T` under the collected variable-block recurrence
`A V = V T + W H E_kᵀ + F`, proves the physical residual, `\label{eq:block-paige-core}`,
`\label{eq:block-paige-diag}`, `\label{eq:block-paige-offdiag}`,
`\label{eq:block-paige-consequences}`, and `‖y_i‖_2 ≤ √k`. -/
theorem block_paige_identities {ι : Type*} [DecidableEq ι] (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm) (hTri : IsBlockTridiag T)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ l : Fin k, (V * blockInj r l).IsOrthonormalCols)
    (W : Matrix (Fin n) (Fin s) ℝ)
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    (θ : ι → ℝ) (sVec : ι → BlockIdx r → ℝ)
    (hEig : ∀ i, T *ᵥ sVec i = θ i • sVec i)
    (hOrth : ∀ i j, sVec j ⬝ᵥ sVec i = if j = i then 1 else 0) :
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let U := blockStrictUpperGram V
    let M := blockGlobalM hk T V W H
    let e := Matrix.spectralNorm F
    let μ := blockGlobalMu k e (blockDiagMax M)
    let y : ι → Fin n → ℝ := fun i ↦ V *ᵥ sVec i
    let w : ι → Fin s → ℝ := fun i ↦ (H * Ekᵀ) *ᵥ sVec i
    let g : ι → Fin s → ℝ := fun i ↦ Wᵀ *ᵥ y i
    let ρ : ι → ℝ := fun i ↦ ‖WithLp.toLp 2 (w i)‖
    (∀ i, A *ᵥ y i - θ i • y i = W *ᵥ w i + F *ᵥ sVec i) ∧
      (∀ i j, (θ j - θ i) * (sVec j ⬝ᵥ (U *ᵥ sVec i)) = sVec j ⬝ᵥ (M *ᵥ sVec i) + g j ⬝ᵥ w i) ∧
      (∀ i, g i ⬝ᵥ w i = -(sVec i ⬝ᵥ (M *ᵥ sVec i)) ∧ |g i ⬝ᵥ w i| ≤ Matrix.spectralNorm M ∧
        Matrix.spectralNorm M ≤ μ) ∧
      (∀ i j, i ≠ j →
        (θ j - θ i) * (y j ⬝ᵥ y i) =
          g j ⬝ᵥ w i - g i ⬝ᵥ w j + sVec j ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec i)) ∧
      (∀ i, 0 < ρ i → ρ i * |((ρ i)⁻¹ • w i) ⬝ᵥ g i| ≤ μ) ∧
      (∀ i j, θ i ≠ θ j →
        |y j ⬝ᵥ y i| ≤
          (‖WithLp.toLp 2 (g j)‖ * ρ i + ‖WithLp.toLp 2 (g i)‖ * ρ j +
            e * (‖WithLp.toLp 2 (y i)‖ + ‖WithLp.toLp 2 (y j)‖)) / |θ j - θ i|) ∧
      (∀ i, ‖WithLp.toLp 2 (y i)‖ ≤ Real.sqrt k) := by
  dsimp only
  let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let M := blockGlobalM hk T V W H
  let e := Matrix.spectralNorm F
  let μ := blockGlobalMu k e (blockDiagMax M)
  let y : ι → Fin n → ℝ := fun i ↦ V *ᵥ sVec i
  let w : ι → Fin s → ℝ := fun i ↦ (H * Ekᵀ) *ᵥ sVec i
  let g : ι → Fin s → ℝ := fun i ↦ Wᵀ *ᵥ y i
  let ρ : ι → ℝ := fun i ↦ ‖WithLp.toLp 2 (w i)‖
  have hM_le : Matrix.spectralNorm M ≤ μ := spectralNorm_blockGlobalM_le hk hA hT hTri hV hRec
  have hs_norm : ∀ i, ‖WithLp.toLp 2 (sVec i)‖ = 1 := fun i ↦
    norm_toLp_eq_one_of_dotProduct_self (by simpa using hOrth i i)
  have hdiag : ∀ i, g i ⬝ᵥ w i = -(sVec i ⬝ᵥ (M *ᵥ sVec i)) ∧
      |g i ⬝ᵥ w i| ≤ Matrix.spectralNorm M ∧ Matrix.spectralNorm M ≤ μ := fun i ↦
    let hd := block_paige_diag_eq hk hT V W H (hEig i) (by simpa using hOrth i i)
    ⟨hd.1, hd.2, hM_le⟩
  have hoff : ∀ i j, i ≠ j →
      (θ j - θ i) * (y j ⬝ᵥ y i) =
        g j ⬝ᵥ w i - g i ⬝ᵥ w j + sVec j ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec i) := fun i j hij ↦
    block_paige_offdiag hk hA hT hV W hRec (hEig i) (hEig j) (by simp [hOrth i j, hij.symm])
  refine ⟨fun i ↦ block_paige_residual hk hRec (hEig i),
    fun i j ↦ block_paige_core hk hT V W H (hEig i) (hEig j), hdiag, hoff, ?_, ?_, ?_⟩
  · intro i hρi
    have hsm : ((ρ i)⁻¹ • w i) ⬝ᵥ g i = (ρ i)⁻¹ * (g i ⬝ᵥ w i) := by
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
    rw [hsm, abs_mul, abs_of_pos (inv_pos.mpr hρi), ← mul_assoc, mul_inv_cancel₀ hρi.ne',
      one_mul]
    exact (hdiag i).2.1.trans (hdiag i).2.2
  · intro i j hθij
    have hij : i ≠ j := fun h ↦ hθij (congrArg θ h)
    have hden_pos : 0 < |θ j - θ i| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hθij))
    have hF_bound : |sVec j ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec i)| ≤
        e * (‖WithLp.toLp 2 (y i)‖ + ‖WithLp.toLp 2 (y j)‖) := by
      have hsplit : sVec j ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec i) =
          y j ⬝ᵥ (F *ᵥ sVec i) - (F *ᵥ sVec j) ⬝ᵥ y i := by
        rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          ← mulVec_dotProduct]
      rw [hsplit]
      have h1 : |y j ⬝ᵥ (F *ᵥ sVec i)| ≤ e * ‖WithLp.toLp 2 (y j)‖ := by
        calc |y j ⬝ᵥ (F *ᵥ sVec i)|
            ≤ ‖WithLp.toLp 2 (y j)‖ * ‖WithLp.toLp 2 (F *ᵥ sVec i)‖ :=
              abs_dotProduct_le_norm_mul_norm _ _
          _ ≤ ‖WithLp.toLp 2 (y j)‖ * (e * ‖WithLp.toLp 2 (sVec i)‖) :=
              mul_le_mul_of_nonneg_left (norm_mulVec_le_spectralNorm_mul F (sVec i)) (norm_nonneg _)
          _ = e * ‖WithLp.toLp 2 (y j)‖ := by rw [hs_norm i, mul_one, mul_comm]
      have h2 : |(F *ᵥ sVec j) ⬝ᵥ y i| ≤ e * ‖WithLp.toLp 2 (y i)‖ := by
        calc |(F *ᵥ sVec j) ⬝ᵥ y i|
            ≤ ‖WithLp.toLp 2 (F *ᵥ sVec j)‖ * ‖WithLp.toLp 2 (y i)‖ :=
              abs_dotProduct_le_norm_mul_norm _ _
          _ ≤ (e * ‖WithLp.toLp 2 (sVec j)‖) * ‖WithLp.toLp 2 (y i)‖ :=
              mul_le_mul_of_nonneg_right (norm_mulVec_le_spectralNorm_mul F (sVec j))
                (norm_nonneg _)
          _ = e * ‖WithLp.toLp 2 (y i)‖ := by rw [hs_norm j, mul_one]
      calc |y j ⬝ᵥ (F *ᵥ sVec i) - (F *ᵥ sVec j) ⬝ᵥ y i|
          ≤ |y j ⬝ᵥ (F *ᵥ sVec i)| + |(F *ᵥ sVec j) ⬝ᵥ y i| := abs_sub _ _
        _ ≤ e * ‖WithLp.toLp 2 (y j)‖ + e * ‖WithLp.toLp 2 (y i)‖ := add_le_add h1 h2
        _ = e * (‖WithLp.toLp 2 (y i)‖ + ‖WithLp.toLp 2 (y j)‖) := by ring
    have hmul : |y j ⬝ᵥ y i| * |θ j - θ i| ≤
        ‖WithLp.toLp 2 (g j)‖ * ρ i + ‖WithLp.toLp 2 (g i)‖ * ρ j +
          e * (‖WithLp.toLp 2 (y i)‖ + ‖WithLp.toLp 2 (y j)‖) := by
      rw [mul_comm, ← abs_mul, hoff i j hij]
      have hg1 := abs_dotProduct_le_norm_mul_norm (g j) (w i)
      have hg2 := abs_dotProduct_le_norm_mul_norm (g i) (w j)
      calc |g j ⬝ᵥ w i - g i ⬝ᵥ w j + sVec j ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec i)|
          ≤ |g j ⬝ᵥ w i - g i ⬝ᵥ w j| + |sVec j ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec i)| := abs_add_le _ _
        _ ≤ (|g j ⬝ᵥ w i| + |g i ⬝ᵥ w j|) +
              e * (‖WithLp.toLp 2 (y i)‖ + ‖WithLp.toLp 2 (y j)‖) :=
            add_le_add (abs_sub _ _) hF_bound
        _ ≤ ‖WithLp.toLp 2 (g j)‖ * ρ i + ‖WithLp.toLp 2 (g i)‖ * ρ j +
              e * (‖WithLp.toLp 2 (y i)‖ + ‖WithLp.toLp 2 (y j)‖) := by linarith
    exact (le_div_iff₀ hden_pos).mpr hmul
  · intro i
    have hV_norm : Matrix.spectralNorm V ≤ Real.sqrt k := by
      rw [← blockHorizConcat_blocks_eq V]
      exact spectralNorm_blockHorizConcat_le hV
    calc ‖WithLp.toLp 2 (y i)‖
        ≤ Matrix.spectralNorm V * ‖WithLp.toLp 2 (sVec i)‖ :=
          norm_mulVec_le_spectralNorm_mul V (sVec i)
      _ = Matrix.spectralNorm V := by rw [hs_norm i, mul_one]
      _ ≤ Real.sqrt k := hV_norm

/-- Bridge connecting Theorem `\label{thm:block-paige}` directly to `paigeSolutionSpace` from
Proposition `\label{prop:dof}` (`BlockPaigeFreedom.lean`). -/
theorem paige_system_satisfied_of_block_paige {ι : Type*} [LinearOrder ι] (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm) (hTri : IsBlockTridiag T)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ l : Fin k, (V * blockInj r l).IsOrthonormalCols)
    (W : Matrix (Fin n) (Fin s) ℝ)
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    (θ : ι → ℝ) (sVec : ι → BlockIdx r → ℝ)
    (hEig : ∀ i, T *ᵥ sVec i = θ i • sVec i)
    (hOrth : ∀ i j, sVec j ⬝ᵥ sVec i = if j = i then 1 else 0) :
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let M := blockGlobalM hk T V W H
    let y : ι → Fin n → ℝ := fun i ↦ V *ᵥ sVec i
    let w : ι → Fin s → ℝ := fun i ↦ (H * Ekᵀ) *ᵥ sVec i
    let g : ι → Fin s → ℝ := fun i ↦ Wᵀ *ᵥ y i
    let goff : PaigePair ι → ℝ := fun p ↦ y p.1.2 ⬝ᵥ y p.1.1
    let rhsDiag : ι → ℝ := fun i ↦ -(sVec i ⬝ᵥ (M *ᵥ sVec i))
    let rhsOff : PaigePair ι → ℝ := fun p ↦ sVec p.1.2 ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec p.1.1)
    (g, goff) ∈ paigeSolutionSpace θ w rhsDiag rhsOff := by
  dsimp only
  obtain ⟨_, _, hdiag, hoff, _, _, _⟩ :=
    block_paige_identities hk hA hT hTri hV W hRec θ sVec hEig hOrth
  rw [mem_paigeSolutionSpace_iff]
  refine ⟨fun i ↦ ?_, fun p ↦ ?_⟩
  · rw [dotProduct_comm]
    exact (hdiag i).1
  · have hp := hoff p.1.1 p.1.2 p.2.ne
    linarith

end BlockPaigeIdentities

/-! ### Corollary `cor:block-paige-consequences`: Residual, Orthogonality, and Weyl Bounds -/

section BlockPaigeConsequences

variable {n k s : ℕ} {r : Fin k → ℕ}

/-- **Corollary `\label{cor:block-paige-consequences}`**: combines the residual bound `ρ_i ≤ μ / τ`
when `|ŵ_iᵀ g_i| ≥ τ > 0`, the Ritz-vector loss-of-orthogonality bound under `‖g_i‖, ‖g_j‖ ≤ 1` and
gap `|θ_i - θ_j| ≥ γ > 0`, and the Weyl / a posteriori `infDist` bounds with the perturbation `Δ`
from Theorem `\label{thm:block-global}`. -/
theorem cor_block_paige_consequences {ι : Type*} [DecidableEq ι] [NeZero n] (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm) (hTri : IsBlockTridiag T)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ l : Fin k, (V * blockInj r l).IsOrthonormalCols)
    {W : Matrix (Fin n) (Fin s) ℝ} (hW : W.IsOrthonormalCols)
    (H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ)
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    (θ : ι → ℝ) (sVec : ι → BlockIdx r → ℝ)
    (hEig : ∀ i, T *ᵥ sVec i = θ i • sVec i)
    (hOrth : ∀ i j, sVec j ⬝ᵥ sVec i = if j = i then 1 else 0) :
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let M := blockGlobalM hk T V W H
    let e := Matrix.spectralNorm F
    let ζ := blockDiagMax M
    let μ := blockGlobalMu k e ζ
    let y : ι → Fin n → ℝ := fun i ↦ V *ᵥ sVec i
    let w : ι → Fin s → ℝ := fun i ↦ (H * Ekᵀ) *ᵥ sVec i
    let g : ι → Fin s → ℝ := fun i ↦ Wᵀ *ᵥ y i
    let ρ : ι → ℝ := fun i ↦ ‖WithLp.toLp 2 (w i)‖
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
    (∀ i, 0 < ρ i → ∀ {τ}, 0 < τ → τ ≤ |((ρ i)⁻¹ • w i) ⬝ᵥ g i| → ρ i ≤ μ / τ) ∧
      (∀ i j, ∀ {ρMax γ}, ρ i ≤ ρMax → ρ j ≤ ρMax →
        ‖WithLp.toLp 2 (g i)‖ ≤ 1 → ‖WithLp.toLp 2 (g j)‖ ≤ 1 →
        0 < γ → γ ≤ |θ i - θ j| →
        |y j ⬝ᵥ y i| ≤ (2 * ρMax + e * (‖WithLp.toLp 2 (y i)‖ + ‖WithLp.toLp 2 (y j)‖)) / γ ∧
          (2 * ρMax + e * (‖WithLp.toLp 2 (y i)‖ + ‖WithLp.toLp 2 (y j)‖)) / γ ≤
            (2 * ρMax + 2 * Real.sqrt k * e) / γ) ∧
      ∃ (VHat : Matrix (Fin k × Fin n) (BlockIdx r) ℝ) (WHat : Matrix (Fin k × Fin n) (Fin s) ℝ)
        (Delta : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ),
        Delta.IsSymm ∧ VHat.IsOrthonormalCols ∧ VHatᵀ * WHat = 0 ∧ Matrix.spectralNorm WHat ≤ 1 ∧
        ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A + Delta) * VHat = VHat * T + WHat * H * Ekᵀ ∧
        Matrix.spectralNorm Delta ≤
          2 * (2 * Real.sqrt k * e + 4 * Real.sqrt k * (Real.sqrt k + (k : ℝ) - 1) * μ) ∧
        ∀ i, hAh.minEigenvalue - Matrix.spectralNorm Delta ≤ θ i ∧
          θ i ≤ hAh.maxEigenvalue + Matrix.spectralNorm Delta ∧
          Metric.infDist (θ i) (spectrum ℝ A) ≤ ρ i + Matrix.spectralNorm Delta := by
  dsimp only
  obtain ⟨_, _, _, _, hdiag_c, hoff_c, hy_norm⟩ :=
    block_paige_identities hk hA hT hTri hV W hRec θ sVec hEig hOrth
  refine ⟨?_, ?_, ?_⟩
  · intro i hρi τ hτ hτ_le
    let w : ι → Fin s → ℝ :=
      fun i ↦ (H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ sVec i
    let g : ι → Fin s → ℝ := fun i ↦ Wᵀ *ᵥ (V *ᵥ sVec i)
    let ρ : ι → ℝ := fun i ↦ ‖WithLp.toLp 2 (w i)‖
    have hmul : ρ i * τ ≤ ρ i * |((ρ i)⁻¹ • w i) ⬝ᵥ g i| :=
      mul_le_mul_of_nonneg_left hτ_le hρi.le
    exact (le_div_iff₀ hτ).mpr (hmul.trans (hdiag_c i hρi))
  · intro i j ρMax γ hρi hρj hgi hgj hγ hgap
    have hgap' : γ ≤ |θ j - θ i| := by rwa [abs_sub_comm]
    have hθ_ne : θ i ≠ θ j := fun h ↦ by simp [h] at hgap; linarith
    have he_nn : 0 ≤ Matrix.spectralNorm F := Matrix.spectralNorm_nonneg F
    have h1 := hoff_c i j hθ_ne
    have hnum : ‖WithLp.toLp 2 (Wᵀ *ᵥ (V *ᵥ sVec j))‖ * ‖WithLp.toLp 2 ((H * (blockInj r
          ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ sVec i)‖ +
        ‖WithLp.toLp 2 (Wᵀ *ᵥ (V *ᵥ sVec i))‖ * ‖WithLp.toLp 2 ((H * (blockInj r
          ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ sVec j)‖ +
        Matrix.spectralNorm F * (‖WithLp.toLp 2 (V *ᵥ sVec i)‖ + ‖WithLp.toLp 2 (V *ᵥ sVec j)‖) ≤
        2 * ρMax + Matrix.spectralNorm F *
          (‖WithLp.toLp 2 (V *ᵥ sVec i)‖ + ‖WithLp.toLp 2 (V *ᵥ sVec j)‖) := by
      have ha : ‖WithLp.toLp 2 (Wᵀ *ᵥ (V *ᵥ sVec j))‖ * ‖WithLp.toLp 2 ((H * (blockInj r
            ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ sVec i)‖ ≤ 1 * ρMax :=
        mul_le_mul hgj hρi (norm_nonneg _) zero_le_one
      have hb : ‖WithLp.toLp 2 (Wᵀ *ᵥ (V *ᵥ sVec i))‖ * ‖WithLp.toLp 2 ((H * (blockInj r
            ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ sVec j)‖ ≤ 1 * ρMax :=
        mul_le_mul hgi hρj (norm_nonneg _) zero_le_one
      linarith
    have hdiv1 : (‖WithLp.toLp 2 (Wᵀ *ᵥ (V *ᵥ sVec j))‖ * ‖WithLp.toLp 2 ((H * (blockInj r
          ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ sVec i)‖ +
        ‖WithLp.toLp 2 (Wᵀ *ᵥ (V *ᵥ sVec i))‖ * ‖WithLp.toLp 2 ((H * (blockInj r
          ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) *ᵥ sVec j)‖ +
        Matrix.spectralNorm F * (‖WithLp.toLp 2 (V *ᵥ sVec i)‖ + ‖WithLp.toLp 2 (V *ᵥ sVec j)‖)) /
          |θ j - θ i| ≤
        (2 * ρMax + Matrix.spectralNorm F *
          (‖WithLp.toLp 2 (V *ᵥ sVec i)‖ + ‖WithLp.toLp 2 (V *ᵥ sVec j)‖)) / γ := by
      have hnum_nn : 0 ≤ 2 * ρMax + Matrix.spectralNorm F *
          (‖WithLp.toLp 2 (V *ᵥ sVec i)‖ + ‖WithLp.toLp 2 (V *ᵥ sVec j)‖) := by
        have hρ_nn : 0 ≤ ρMax := (norm_nonneg _).trans hρi
        positivity
      exact (div_le_div₀ hnum_nn hnum hγ hgap')
    have hdiv2 : (2 * ρMax + Matrix.spectralNorm F *
          (‖WithLp.toLp 2 (V *ᵥ sVec i)‖ + ‖WithLp.toLp 2 (V *ᵥ sVec j)‖)) / γ ≤
        (2 * ρMax + 2 * Real.sqrt k * Matrix.spectralNorm F) / γ := by
      refine div_le_div_of_nonneg_right ?_ hγ.le
      have hy_sum : ‖WithLp.toLp 2 (V *ᵥ sVec i)‖ + ‖WithLp.toLp 2 (V *ᵥ sVec j)‖ ≤
          2 * Real.sqrt k := by linarith [hy_norm i, hy_norm j]
      nlinarith
    exact ⟨h1.trans hdiv1, hdiv2⟩
  · obtain ⟨VHat, WHat, Delta, hD_symm, hVH, hVW, hWH, hModel, _, hD_norm⟩ :=
      block_global_enlarged_lanczos hk hA hT hTri hV hW H hRec
    refine ⟨VHat, WHat, Delta, hD_symm, hVH, hVW, hWH, hModel, hD_norm, fun i ↦ ?_⟩
    have hs_norm : ‖WithLp.toLp 2 (sVec i)‖ = 1 :=
      norm_toLp_eq_one_of_dotProduct_self (by simpa using hOrth i i)
    exact weyl_and_posteriori_of_enlarged_lanczos hk hA hD_symm hVH hVW hWH hModel
      (hEig i) hs_norm

end BlockPaigeConsequences

/-! ### Corollary `cor:inexact-paige`: Inexact Products and SPD `M`-Preconditioning -/

section InexactPaige

variable {n k s : ℕ} {r : Fin k → ℕ}

/-- Norm bound `\label{eq:inexact-total-error}`: for `F = F_round - [E_1 ⋯ E_k]` with
`‖E_i‖_2 ≤ ε_i ‖A‖_2` (`ε_i ≥ 0`),
`‖F‖_2 ≤ ‖F_round‖_2 + ‖A‖_2 √(∑ ε_i^2) ≤ ‖F_round‖_2 + √k (sup_i ε_i) ‖A‖_2`. -/
theorem inexact_total_error_le (hk : 0 < k) (A : Matrix (Fin n) (Fin n) ℝ)
    (Fround F : Matrix (Fin n) (BlockIdx r) ℝ)
    (E : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) (eps : Fin k → ℝ)
    (heps : ∀ i, 0 ≤ eps i) (hE : ∀ i, Matrix.spectralNorm (E i) ≤ eps i * Matrix.spectralNorm A)
    (hF : F = Fround - blockHorizConcat E) :
    let epsMax := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ eps
    Matrix.spectralNorm F ≤
      Matrix.spectralNorm Fround + Matrix.spectralNorm A * Real.sqrt (∑ i : Fin k, eps i ^ 2) ∧
      Matrix.spectralNorm Fround + Matrix.spectralNorm A * Real.sqrt (∑ i : Fin k, eps i ^ 2) ≤
        Matrix.spectralNorm Fround + Real.sqrt k * epsMax * Matrix.spectralNorm A := by
  dsimp only
  let epsMax := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ eps
  have hA_nn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  have hsq_sum : ∑ i : Fin k, Matrix.spectralNorm (E i) ^ 2 ≤
      Matrix.spectralNorm A ^ 2 * ∑ i : Fin k, eps i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hEi := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) (hE i) 2
    nlinarith
  have hE_concat : Matrix.spectralNorm (blockHorizConcat E) ≤
      Matrix.spectralNorm A * Real.sqrt (∑ i : Fin k, eps i ^ 2) := by
    refine (spectralNorm_blockHorizConcat_le_sqrt_sum_sq E).trans ?_
    calc Real.sqrt (∑ i : Fin k, Matrix.spectralNorm (E i) ^ 2)
        ≤ Real.sqrt (Matrix.spectralNorm A ^ 2 * ∑ i : Fin k, eps i ^ 2) :=
          Real.sqrt_le_sqrt hsq_sum
      _ = Matrix.spectralNorm A * Real.sqrt (∑ i : Fin k, eps i ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA_nn]
  have hF_le : Matrix.spectralNorm F ≤
      Matrix.spectralNorm Fround + Matrix.spectralNorm A * Real.sqrt (∑ i : Fin k, eps i ^ 2) := by
    rw [hF]
    exact (Matrix.spectralNorm_sub_le _ _).trans (add_le_add le_rfl hE_concat)
  have heps_max_nn : 0 ≤ epsMax :=
    (heps ⟨0, hk⟩).trans (Finset.le_sup' eps (Finset.mem_univ ⟨0, hk⟩))
  have hsum_le : ∑ i : Fin k, eps i ^ 2 ≤ (k : ℝ) * epsMax ^ 2 := by
    calc ∑ i : Fin k, eps i ^ 2
        ≤ ∑ _i : Fin k, epsMax ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (heps i) (Finset.le_sup' eps (Finset.mem_univ i)) 2
      _ = (k : ℝ) * epsMax ^ 2 := by simp
  have hsqrt_le : Real.sqrt (∑ i : Fin k, eps i ^ 2) ≤ Real.sqrt k * epsMax := by
    calc Real.sqrt (∑ i : Fin k, eps i ^ 2)
        ≤ Real.sqrt ((k : ℝ) * epsMax ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt k * epsMax := by
          rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq heps_max_nn]
  refine ⟨hF_le, ?_⟩
  have hmul : Matrix.spectralNorm A * Real.sqrt (∑ i : Fin k, eps i ^ 2) ≤
      Real.sqrt k * epsMax * Matrix.spectralNorm A := by
    rw [mul_comm (Real.sqrt k * epsMax)]
    exact mul_le_mul_of_nonneg_left hsqrt_le hA_nn
  linarith

/-- **Corollary `\label{cor:inexact-paige}` (Paige identities under inexact operations)**:
for collected inexact products `A V_i + E_i` (`‖E_i‖_2 ≤ ε_i ‖A‖_2`) and
`F = F_round - [E_1 ⋯ E_k]`, proves both `\label{eq:inexact-total-error}` and all block Paige
identities of Theorem `\label{thm:block-paige}` for `F`. -/
theorem cor_inexact_paige {ι : Type*} [DecidableEq ι] (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm) (hTri : IsBlockTridiag T)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} (hV : ∀ l : Fin k, (V * blockInj r l).IsOrthonormalCols)
    (W : Matrix (Fin n) (Fin s) ℝ)
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    (Fround F : Matrix (Fin n) (BlockIdx r) ℝ)
    (E : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) (eps : Fin k → ℝ)
    (heps : ∀ i, 0 ≤ eps i) (hE : ∀ i, Matrix.spectralNorm (E i) ≤ eps i * Matrix.spectralNorm A)
    (hF : F = Fround - blockHorizConcat E)
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    (θ : ι → ℝ) (sVec : ι → BlockIdx r → ℝ)
    (hEig : ∀ i, T *ᵥ sVec i = θ i • sVec i)
    (hOrth : ∀ i j, sVec j ⬝ᵥ sVec i = if j = i then 1 else 0) :
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let M := blockGlobalM hk T V W H
    let μ := blockGlobalMu k (Matrix.spectralNorm F) (blockDiagMax M)
    let epsMax := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ eps
    let y : ι → Fin n → ℝ := fun i ↦ V *ᵥ sVec i
    let w : ι → Fin s → ℝ := fun i ↦ (H * Ekᵀ) *ᵥ sVec i
    let g : ι → Fin s → ℝ := fun i ↦ Wᵀ *ᵥ y i
    let ρ : ι → ℝ := fun i ↦ ‖WithLp.toLp 2 (w i)‖
    (Matrix.spectralNorm F ≤
        Matrix.spectralNorm Fround + Matrix.spectralNorm A * Real.sqrt (∑ i : Fin k, eps i ^ 2) ∧
      Matrix.spectralNorm Fround + Matrix.spectralNorm A * Real.sqrt (∑ i : Fin k, eps i ^ 2) ≤
        Matrix.spectralNorm Fround + Real.sqrt k * epsMax * Matrix.spectralNorm A) ∧
      (∀ i, A *ᵥ y i - θ i • y i = W *ᵥ w i + F *ᵥ sVec i) ∧
      (∀ i, g i ⬝ᵥ w i = -(sVec i ⬝ᵥ (M *ᵥ sVec i)) ∧ |g i ⬝ᵥ w i| ≤ Matrix.spectralNorm M ∧
        Matrix.spectralNorm M ≤ μ) ∧
      (∀ i j, i ≠ j →
        (θ j - θ i) * (y j ⬝ᵥ y i) =
          g j ⬝ᵥ w i - g i ⬝ᵥ w j + sVec j ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec i)) ∧
      (∀ i, 0 < ρ i → ρ i * |((ρ i)⁻¹ • w i) ⬝ᵥ g i| ≤ μ) ∧
      (∀ i j, θ i ≠ θ j →
        |y j ⬝ᵥ y i| ≤
          (‖WithLp.toLp 2 (g j)‖ * ρ i + ‖WithLp.toLp 2 (g i)‖ * ρ j +
            Matrix.spectralNorm F * (‖WithLp.toLp 2 (y i)‖ + ‖WithLp.toLp 2 (y j)‖)) /
              |θ j - θ i|) ∧
      (∀ i, ‖WithLp.toLp 2 (y i)‖ ≤ Real.sqrt k) := by
  have herr := inexact_total_error_le hk A Fround F E eps heps hE hF
  obtain ⟨hres, _, hdiag, hoff, h1, h2, h3⟩ :=
    block_paige_identities hk hA hT hTri hV W hRec θ sVec hEig hOrth
  exact ⟨herr, hres, hdiag, hoff, h1, h2, h3⟩

section InexactPreconditioning

open scoped MatrixOrder

/-- Preconditioned operator `A_bar = M^{-1/2} A M^{-1/2}` defined via `CFC.sqrt`. -/
noncomputable def precondBarA (M A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (CFC.sqrt M)⁻¹ * A * (CFC.sqrt M)⁻¹

theorem precondBarA_def (M A : Matrix (Fin n) (Fin n) ℝ) :
    precondBarA M A = (CFC.sqrt M)⁻¹ * A * (CFC.sqrt M)⁻¹ := by rfl

/-- Transformed block `V_bar = M^{1/2} V` in the `M`-inner product coordinates. -/
noncomputable def precondBarBlock {J : Type*} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) J ℝ) : Matrix (Fin n) J ℝ :=
  CFC.sqrt M * B

theorem precondBarBlock_def {J : Type*} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) J ℝ) :
    precondBarBlock M B = CFC.sqrt M * B := by rfl

private lemma cfc_sqrt_isSymm {M : Matrix (Fin n) (Fin n) ℝ} : (CFC.sqrt M).IsSymm := by
  have hH : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hH.eq

private lemma cfc_sqrt_mul_self {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    CFC.sqrt M * CFC.sqrt M = M :=
  CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg

private lemma cfc_sqrt_mul_inv {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 := by
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hr : CFC.sqrt M * (CFC.sqrt M * M⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, cfc_sqrt_mul_self hM, Matrix.mul_nonsing_inv M hM_det]
  rw [← Matrix.inv_eq_right_inv hr] at hr
  exact hr

private lemma cfc_sqrt_inv_mul_self {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 := by
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hl : (M⁻¹ * CFC.sqrt M) * CFC.sqrt M = 1 := by
    rw [Matrix.mul_assoc, cfc_sqrt_mul_self hM, Matrix.nonsing_inv_mul M hM_det]
  rw [← Matrix.inv_eq_left_inv hl] at hl
  exact hl

private lemma cfc_sqrt_inv_eq_mul_inv {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ = CFC.sqrt M * M⁻¹ := by
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  exact Matrix.inv_eq_right_inv (by
    rw [← Matrix.mul_assoc, cfc_sqrt_mul_self hM, Matrix.mul_nonsing_inv M hM_det])

private lemma cfc_sqrt_inv_eq_inv_mul {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ = M⁻¹ * CFC.sqrt M := by
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  exact Matrix.inv_eq_left_inv (by
    rw [Matrix.mul_assoc, cfc_sqrt_mul_self hM, Matrix.nonsing_inv_mul M hM_det])

private lemma cfc_sqrt_inv_isSymm (M : Matrix (Fin n) (Fin n) ℝ) :
    ((CFC.sqrt M)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, cfc_sqrt_isSymm.eq]

/-- Symmetry of the preconditioned operator `A_bar = M^{-1/2} A M^{-1/2}`. -/
theorem isSymm_precondBarA {M A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (precondBarA M A).IsSymm := by
  rw [Matrix.IsSymm, precondBarA_def]
  simp only [Matrix.transpose_mul, (cfc_sqrt_inv_isSymm M).eq, hA.eq, Matrix.mul_assoc]

/-- Self-adjointness of `M⁻¹ A` in the `M`-inner product for SPD `M` and symmetric `A`:
`(M⁻¹ A u)ᵀ M v = uᵀ M (M⁻¹ A v)`. -/
theorem mInner_selfAdjoint_inv_mul {M A : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hA : A.IsSymm) (u v : Fin n → ℝ) :
    ((M⁻¹ * A) *ᵥ u) ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (M *ᵥ ((M⁻¹ * A) *ᵥ v)) := by
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMsymm : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.isHermitian.eq
  have hMM : M * (M⁻¹ * A) = A := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mul]
  calc ((M⁻¹ * A) *ᵥ u) ⬝ᵥ (M *ᵥ v)
      = (M *ᵥ v) ⬝ᵥ ((M⁻¹ * A) *ᵥ u) := dotProduct_comm _ _
    _ = v ⬝ᵥ (Mᵀ *ᵥ ((M⁻¹ * A) *ᵥ u)) := mulVec_dotProduct M v _
    _ = v ⬝ᵥ (A *ᵥ u) := by rw [hMsymm, Matrix.mulVec_mulVec, hMM]
    _ = u ⬝ᵥ (A *ᵥ v) := by rw [dotProduct_comm, mulVec_dotProduct, hA.eq]
    _ = u ⬝ᵥ (M *ᵥ ((M⁻¹ * A) *ᵥ v)) := by
      have hA_eq : A *ᵥ v = M *ᵥ ((M⁻¹ * A) *ᵥ v) := by rw [Matrix.mulVec_mulVec, hMM]
      exact congrArg (u ⬝ᵥ ·) hA_eq

/-- The `M`-Gram matrix `Bᵀ M B` equals `(M^{1/2} B)ᵀ (M^{1/2} B)`, so `M`-orthonormality
`Bᵀ M B = 1` is equivalent to `(M^{1/2} B).IsOrthonormalCols`. -/
theorem transpose_mul_precondBarBlock {J : Type*} [DecidableEq J]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (B : Matrix (Fin n) J ℝ) :
    (precondBarBlock M B)ᵀ * precondBarBlock M B = Bᵀ * M * B ∧
      ((precondBarBlock M B).IsOrthonormalCols ↔ Bᵀ * M * B = 1) := by
  have heq : (precondBarBlock M B)ᵀ * precondBarBlock M B = Bᵀ * M * B := by
    rw [precondBarBlock_def, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt M)ᵀ, cfc_sqrt_isSymm.eq, cfc_sqrt_mul_self hM,
      ← Matrix.mul_assoc]
  exact ⟨heq, by rw [Matrix.isOrthonormalCols_iff, heq]⟩

/-- Isometric identity `‖x‖_M = ‖M^{1/2} x‖_2` for SPD `M`. -/
theorem energyNorm_eq_norm_sqrt_mulVec {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (x : Fin n → ℝ) :
    M.energyNorm (WithLp.toLp 2 x) = ‖WithLp.toLp 2 (CFC.sqrt M *ᵥ x)‖ := by
  have hsq : M.energyNorm (WithLp.toLp 2 x) ^ 2 = ‖WithLp.toLp 2 (CFC.sqrt M *ᵥ x)‖ ^ 2 := by
    rw [energyNorm_sq hM (WithLp.toLp 2 x),
      show ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (M *ᵥ x) from
        real_inner_toLp_eq_dotProduct x (M *ᵥ x),
      ← dotProduct_self_eq_norm_sq, mulVec_dotProduct, cfc_sqrt_isSymm.eq, Matrix.mulVec_mulVec,
      cfc_sqrt_mul_self hM]
  exact (sq_eq_sq₀ (Matrix.energyNorm_nonneg _ _) (norm_nonneg _)).mp hsq

/-- Single-column SPD preconditioned solve error bound (`main.tex:2145-2150`):
when `vᵀ M v = 1` and `‖d_v‖_M ≤ ε₀ ‖M⁻¹ A v‖_M`,
`‖d_v‖_M ≤ ε₀ ‖M⁻¹ A v‖_M ≤ ε₀ ‖A_bar‖_2`. -/
theorem precond_column_solve_error_le {M A : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {v : Fin n → ℝ} (hv : v ⬝ᵥ (M *ᵥ v) = 1) (d : Fin n → ℝ) {eps0 : ℝ} (heps0 : 0 ≤ eps0)
    (hd : M.energyNorm (WithLp.toLp 2 d) ≤ eps0 * M.energyNorm (WithLp.toLp 2 ((M⁻¹ * A) *ᵥ v))) :
    M.energyNorm (WithLp.toLp 2 d) ≤ eps0 * M.energyNorm (WithLp.toLp 2 ((M⁻¹ * A) *ᵥ v)) ∧
      eps0 * M.energyNorm (WithLp.toLp 2 ((M⁻¹ * A) *ᵥ v)) ≤
        eps0 * Matrix.spectralNorm (precondBarA M A) := by
  refine ⟨hd, mul_le_mul_of_nonneg_left ?_ heps0⟩
  let vBar : Fin n → ℝ := CFC.sqrt M *ᵥ v
  have hvBar_norm : ‖WithLp.toLp 2 vBar‖ = 1 := by
    have hv_sq : M.energyNorm (WithLp.toLp 2 v) ^ 2 = 1 := by
      rw [energyNorm_sq hM,
        show ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ = v ⬝ᵥ (M *ᵥ v) from
          real_inner_toLp_eq_dotProduct v (M *ᵥ v), hv]
    have hv_en : M.energyNorm (WithLp.toLp 2 v) = 1 := by
      nlinarith [Matrix.energyNorm_nonneg M (WithLp.toLp 2 v)]
    rw [← energyNorm_eq_norm_sqrt_mulVec hM v, hv_en]
  have hvec : CFC.sqrt M *ᵥ ((M⁻¹ * A) *ᵥ v) = precondBarA M A *ᵥ vBar := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← cfc_sqrt_inv_eq_mul_inv hM, precondBarA_def]
    calc ((CFC.sqrt M)⁻¹ * A) *ᵥ v
        = ((CFC.sqrt M)⁻¹ * A * ((CFC.sqrt M)⁻¹ * CFC.sqrt M)) *ᵥ v := by
          rw [cfc_sqrt_inv_mul_self hM, Matrix.mul_one]
      _ = ((CFC.sqrt M)⁻¹ * A * (CFC.sqrt M)⁻¹ * CFC.sqrt M) *ᵥ v := by
          simp only [Matrix.mul_assoc]
      _ = ((CFC.sqrt M)⁻¹ * A * (CFC.sqrt M)⁻¹) *ᵥ (CFC.sqrt M *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
  rw [energyNorm_eq_norm_sqrt_mulVec hM, hvec]
  calc ‖WithLp.toLp 2 (precondBarA M A *ᵥ vBar)‖
      ≤ Matrix.spectralNorm (precondBarA M A) * ‖WithLp.toLp 2 vBar‖ :=
        norm_mulVec_le_spectralNorm_mul (precondBarA M A) vBar
    _ = Matrix.spectralNorm (precondBarA M A) := by rw [hvBar_norm, mul_one]

private lemma spectralNorm_le_sqrt_cols_mul_of_col_norm_le {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hcol : ∀ j : Fin q, ‖WithLp.toLp 2 (fun a ↦ B a j)‖ ≤ C) :
    Matrix.spectralNorm B ≤ Real.sqrt q * C := by
  rw [Matrix.spectralNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) hC)]
  intro x
  have hdecomp : B.toEuclideanLin x = ∑ j : Fin q, x.ofLp j • WithLp.toLp 2 (fun a ↦ B a j) := by
    apply WithLp.ofLp_injective 2
    ext a
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (B *ᵥ x.ofLp) a = ∑ j : Fin q, x.ofLp j * B a j
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have htri : ‖B.toEuclideanLin x‖ ≤ C * ∑ j : Fin q, |x.ofLp j| := by
    rw [hdecomp, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hcol j) (abs_nonneg _)
  have hcs : (∑ j : Fin q, |x.ofLp j|) ^ 2 ≤ (q : ℝ) * ‖x‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
      (fun j ↦ |x.ofLp j|) (fun _ ↦ (1 : ℝ))
    have h1 : (∑ _j : Fin q, (1 : ℝ) ^ 2) = q := by simp
    have hx2 : (∑ j : Fin q, |x.ofLp j| ^ 2) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs]
    have hm : (∑ j : Fin q, |x.ofLp j| * (1 : ℝ)) = ∑ j : Fin q, |x.ofLp j| := by simp
    rw [hm, h1, hx2, mul_comm] at h
    exact h
  have hsum_le : ∑ j : Fin q, |x.ofLp j| ≤ Real.sqrt q * ‖x‖ := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    exact hcs
  calc ‖B.toEuclideanLin x‖
      ≤ C * ∑ j : Fin q, |x.ofLp j| := htri
    _ ≤ C * (Real.sqrt q * ‖x‖) := mul_le_mul_of_nonneg_left hsum_le hC
    _ = Real.sqrt q * C * ‖x‖ := by ring

/-- Block solve error bound in transformed coordinates (`main.tex:2151-2154`):
if every column `j` of `E_i` satisfies `‖E_{i,:,j}‖_M ≤ ε₀ ‖A_bar‖_2`, then
`‖M^{1/2} E_i‖_2 ≤ √r_i * ε₀ * ‖A_bar‖_2`. -/
theorem precond_block_solve_error_le {ri : ℕ} {M A : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (E : Matrix (Fin n) (Fin ri) ℝ) {eps0 : ℝ} (heps0 : 0 ≤ eps0)
    (hE : ∀ j : Fin ri, M.energyNorm (WithLp.toLp 2 (fun a ↦ E a j)) ≤
      eps0 * Matrix.spectralNorm (precondBarA M A)) :
    Matrix.spectralNorm (precondBarBlock M E) ≤
      Real.sqrt ri * eps0 * Matrix.spectralNorm (precondBarA M A) := by
  have hC : 0 ≤ eps0 * Matrix.spectralNorm (precondBarA M A) :=
    mul_nonneg heps0 (Matrix.spectralNorm_nonneg _)
  have hcol : ∀ j : Fin ri, ‖WithLp.toLp 2 (fun a ↦ precondBarBlock M E a j)‖ ≤
      eps0 * Matrix.spectralNorm (precondBarA M A) := fun j ↦ by
    have hmul : (fun a ↦ precondBarBlock M E a j) = CFC.sqrt M *ᵥ (fun a ↦ E a j) := by
      ext a
      simp [precondBarBlock_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, ← energyNorm_eq_norm_sqrt_mulVec hM]
    exact hE j
  exact (spectralNorm_le_sqrt_cols_mul_of_col_norm_le _ hC hcol).trans_eq (by ring)

/-- SPD `M`-preconditioned Corollary `\label{cor:inexact-paige}` (`main.tex:2136-2154`):
for left-preconditioned Lanczos `(M⁻¹ A) V = V T + W H E_kᵀ + F` with `M`-orthonormal blocks
`V_iᵀ M V_i = I_{r_i}` and columnwise solve errors `‖(E_i)_j‖_M ≤ ε₀ ‖A_bar‖_2`, transforms to
`A_bar V_bar = V_bar T + W_bar H E_kᵀ + F_bar`, proving `thm:block-paige` in `M`-coordinates and
`‖F_bar‖_2 ≤ ‖F_round_bar‖_2 + √(∑ r_i) * ε₀ * ‖A_bar‖_2`. -/
theorem precond_inexact_paige {ι : Type*} [DecidableEq ι] (hk : 0 < k)
    {M A : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hA : A.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm) (hTri : IsBlockTridiag T)
    (V : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ)
    (hV : ∀ i : Fin k, (V i)ᵀ * M * V i = 1)
    (W : Matrix (Fin n) (Fin s) ℝ)
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    (Fround F : Matrix (Fin n) (BlockIdx r) ℝ)
    (E : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ) {eps0 : ℝ} (heps0 : 0 ≤ eps0)
    (hE : ∀ (i : Fin k) (j : Fin (r i)),
      M.energyNorm (WithLp.toLp 2 (fun a ↦ E i a j)) ≤
        eps0 * Matrix.spectralNorm (precondBarA M A))
    (hF : F = Fround - blockHorizConcat E)
    (hRec : (M⁻¹ * A) * blockHorizConcat V =
      blockHorizConcat V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    (θ : ι → ℝ) (sVec : ι → BlockIdx r → ℝ)
    (hEig : ∀ i, T *ᵥ sVec i = θ i • sVec i)
    (hOrth : ∀ i j, sVec j ⬝ᵥ sVec i = if j = i then 1 else 0) :
    let ABar := precondBarA M A
    let VBar := blockHorizConcat fun i ↦ precondBarBlock M (V i)
    let WBar := precondBarBlock M W
    let FroundBar := precondBarBlock M Fround
    let FBar := precondBarBlock M F
    let Ek := blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let MComm := blockGlobalM hk T VBar WBar H
    let μ := blockGlobalMu k (Matrix.spectralNorm FBar) (blockDiagMax MComm)
    let yBar : ι → Fin n → ℝ := fun i ↦ VBar *ᵥ sVec i
    let w : ι → Fin s → ℝ := fun i ↦ (H * Ekᵀ) *ᵥ sVec i
    let gBar : ι → Fin s → ℝ := fun i ↦ WBarᵀ *ᵥ yBar i
    ABar.IsSymm ∧
      (∀ i : Fin k, (VBar * blockInj r i).IsOrthonormalCols) ∧
      Matrix.spectralNorm FBar ≤
        Matrix.spectralNorm FroundBar +
          Real.sqrt (∑ i : Fin k, (r i : ℝ)) * eps0 * Matrix.spectralNorm ABar ∧
      (∀ i, ABar *ᵥ yBar i - θ i • yBar i = WBar *ᵥ w i + FBar *ᵥ sVec i) ∧
      (∀ i, gBar i ⬝ᵥ w i = -(sVec i ⬝ᵥ (MComm *ᵥ sVec i)) ∧
        |gBar i ⬝ᵥ w i| ≤ Matrix.spectralNorm MComm ∧ Matrix.spectralNorm MComm ≤ μ) ∧
      (∀ i j, i ≠ j →
        (θ j - θ i) * (yBar j ⬝ᵥ yBar i) =
          gBar j ⬝ᵥ w i - gBar i ⬝ᵥ w j + sVec j ⬝ᵥ ((VBarᵀ * FBar - FBarᵀ * VBar) *ᵥ sVec i)) := by
  dsimp only
  let ABar := precondBarA M A
  let VBar := blockHorizConcat fun i ↦ precondBarBlock M (V i)
  let WBar := precondBarBlock M W
  let FroundBar := precondBarBlock M Fround
  let FBar := precondBarBlock M F
  let EBar : ∀ i : Fin k, Matrix (Fin n) (Fin (r i)) ℝ := fun i ↦ precondBarBlock M (E i)
  let eps : Fin k → ℝ := fun i ↦ Real.sqrt (r i) * eps0
  have hABar_symm : ABar.IsSymm := isSymm_precondBarA hA
  have hVBar_orth : ∀ i : Fin k, (VBar * blockInj r i).IsOrthonormalCols := fun i ↦ by
    rw [blockHorizConcat_mul_blockInj]
    exact (transpose_mul_precondBarBlock hM (V i)).2.mpr (hV i)
  have hVBar_eq : VBar = CFC.sqrt M * blockHorizConcat V := by
    rw [mul_blockHorizConcat]
    rfl
  have hEBar_eq : blockHorizConcat EBar = CFC.sqrt M * blockHorizConcat E := by
    rw [mul_blockHorizConcat]
    rfl
  have hFBar_eq : FBar = FroundBar - blockHorizConcat EBar := by
    dsimp only [FBar, FroundBar]
    rw [precondBarBlock_def, hF, Matrix.mul_sub, ← precondBarBlock_def, ← hEBar_eq]
  have hRecBar : ABar * VBar =
      VBar * T + WBar * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + FBar := by
    have hmul := congrArg (CFC.sqrt M * ·) hRec
    have hL : CFC.sqrt M * ((M⁻¹ * A) * blockHorizConcat V) = ABar * VBar := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← cfc_sqrt_inv_eq_mul_inv hM]
      calc (CFC.sqrt M)⁻¹ * A * blockHorizConcat V
          = ((CFC.sqrt M)⁻¹ * A * ((CFC.sqrt M)⁻¹ * CFC.sqrt M)) * blockHorizConcat V := by
            rw [cfc_sqrt_inv_mul_self hM, Matrix.mul_one]
        _ = ABar * VBar := by rw [hVBar_eq]; simp only [ABar, precondBarA_def, Matrix.mul_assoc]
    rw [hL, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc (CFC.sqrt M),
      ← Matrix.mul_assoc (CFC.sqrt M), ← Matrix.mul_assoc (CFC.sqrt M)] at hmul
    simpa only [hVBar_eq, WBar, FBar, precondBarBlock_def, Matrix.mul_assoc] using hmul
  have heps_nn : ∀ i, 0 ≤ eps i := fun i ↦ mul_nonneg (Real.sqrt_nonneg _) heps0
  have hEBar_norm : ∀ i, Matrix.spectralNorm (EBar i) ≤ eps i * Matrix.spectralNorm ABar :=
    fun i ↦ (precond_block_solve_error_le hM (E i) heps0 (hE i)).trans_eq
      (by dsimp only [ABar, eps])
  obtain ⟨⟨hF_le, _⟩, hres, hdiag, hoff, _, _, _⟩ :=
    cor_inexact_paige hk hABar_symm hT hTri hVBar_orth WBar FroundBar FBar EBar eps heps_nn
      hEBar_norm hFBar_eq hRecBar θ sVec hEig hOrth
  have hsum_eps : ∑ i : Fin k, eps i ^ 2 = (∑ i : Fin k, (r i : ℝ)) * eps0 ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eps, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsqrt_eps : Real.sqrt (∑ i : Fin k, eps i ^ 2) =
      Real.sqrt (∑ i : Fin k, (r i : ℝ)) * eps0 := by
    rw [hsum_eps, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _),
      Real.sqrt_sq heps0]
  rw [hsqrt_eps] at hF_le
  refine ⟨hABar_symm, hVBar_orth, ?_, hres, hdiag, hoff⟩
  exact hF_le.trans_eq (by ring)

end InexactPreconditioning

end InexactPaige

/-! ### Joint Non-Vacuity Witness -/

section Witness

/-- Joint rational non-vacuity witness instantiating `thm:block-paige`, `prop:dof` (`s = 2`,
direction dimension `3 * (2 - 1) = 3`), `cor:block-paige-consequences`, `cor:inexact-paige`, and
`precond_column_solve_error_le` simultaneously on `n = 4, k = 2, r = [1, 2], m = 3, s = 2` with
`U ≠ 0`, `w_i ≠ 0`, `g_2 ≠ 0`, `F_round ≠ 0`, `E_inexact ≠ 0`, and `M_pre = diag(1, 4, 1, 4)`. -/
theorem block_paige_joint_witness :
    let r : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 1 else 2
    let kLast : Fin 2 := ⟨2 - 1, Nat.sub_lt (by decide : 0 < 2) Nat.one_pos⟩
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (V : Matrix (Fin 4) (BlockIdx r) ℝ)
      (W : Matrix (Fin 4) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin (r kLast)) ℝ)
      (T : Matrix (BlockIdx r) (BlockIdx r) ℝ) (Fround F : Matrix (Fin 4) (BlockIdx r) ℝ)
      (E : ∀ i : Fin 2, Matrix (Fin 4) (Fin (r i)) ℝ)
      (θ : Fin 3 → ℝ) (sVec : Fin 3 → BlockIdx r → ℝ) (Mpre : Matrix (Fin 4) (Fin 4) ℝ),
      A.IsSymm ∧ T.IsSymm ∧ IsBlockTridiag T ∧
      (∀ i : Fin 2, (V * blockInj r i).IsOrthonormalCols) ∧ W.IsOrthonormalCols ∧
      blockStrictUpperGram V ≠ 0 ∧ Fround ≠ 0 ∧ (E 0 ≠ 0) ∧
      Function.Injective θ ∧ (∀ i, T *ᵥ sVec i = θ i • sVec i) ∧
      (∀ i j, sVec j ⬝ᵥ sVec i = if j = i then 1 else 0) ∧
      (∀ i, (H * (blockInj r kLast)ᵀ) *ᵥ sVec i ≠ 0) ∧
      (Wᵀ *ᵥ (V *ᵥ sVec 2) ≠ 0) ∧
      Module.finrank ℝ (PaigeEquation (Fin 3)) = 6 ∧
      Module.finrank ℝ (PaigeUnknown (Fin 3) 2) = 9 ∧
      (paigeSolutionSpace θ (fun i ↦ (H * (blockInj r kLast)ᵀ) *ᵥ sVec i)
        (fun i ↦ -(sVec i ⬝ᵥ (blockGlobalM (by decide : 0 < 2) T V W H *ᵥ sVec i)))
        (fun p ↦ sVec p.1.2 ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec p.1.1)) :
        Set (PaigeUnknown (Fin 3) 2)).Nonempty ∧
      Module.finrank ℝ (paigeSolutionSpace θ (fun i ↦ (H * (blockInj r kLast)ᵀ) *ᵥ sVec i)
        (fun i ↦ -(sVec i ⬝ᵥ (blockGlobalM (by decide : 0 < 2) T V W H *ᵥ sVec i)))
        (fun p ↦ sVec p.1.2 ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec p.1.1))).direction = 3 ∧
      (∀ i j, |((V *ᵥ sVec j) ⬝ᵥ (V *ᵥ sVec i))| ≤
        (if θ i ≠ θ j then
          (‖WithLp.toLp 2 (Wᵀ *ᵥ (V *ᵥ sVec j))‖ *
              ‖WithLp.toLp 2 ((H * (blockInj r kLast)ᵀ) *ᵥ sVec i)‖ +
            ‖WithLp.toLp 2 (Wᵀ *ᵥ (V *ᵥ sVec i))‖ *
              ‖WithLp.toLp 2 ((H * (blockInj r kLast)ᵀ) *ᵥ sVec j)‖ +
            Matrix.spectralNorm F *
              (‖WithLp.toLp 2 (V *ᵥ sVec i)‖ + ‖WithLp.toLp 2 (V *ᵥ sVec j)‖)) / |θ j - θ i|
        else |((V *ᵥ sVec j) ⬝ᵥ (V *ᵥ sVec i))|)) ∧
      Matrix.spectralNorm F ≤
        Matrix.spectralNorm Fround +
          Matrix.spectralNorm A * Real.sqrt (∑ _i : Fin 2, (1 / 40 : ℝ) ^ 2) ∧
      (Mpre.PosDef ∧ (precondBarA Mpre A).IsSymm ∧
        let v0 : Fin 4 → ℝ := fun a ↦ if a = 0 then 1 else 0
        let dv : Fin 4 → ℝ := fun a ↦ if a = 0 then 1 / 10 else 0
        v0 ⬝ᵥ (Mpre *ᵥ v0) = 1 ∧
        Mpre.energyNorm (WithLp.toLp 2 dv) ≤
          (1 / 10 : ℝ) * Mpre.energyNorm (WithLp.toLp 2 ((Mpre⁻¹ * A) *ᵥ v0)) ∧
        (1 / 10 : ℝ) * Mpre.energyNorm (WithLp.toLp 2 ((Mpre⁻¹ * A) *ᵥ v0)) ≤
          (1 / 10 : ℝ) * Matrix.spectralNorm (precondBarA Mpre A)) := by
  dsimp only
  let r : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 1 else 2
  have hk : 0 < 2 := by decide
  let kLast : Fin 2 := ⟨2 - 1, Nat.sub_lt hk Nat.one_pos⟩
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 2, 3, 4]
  let V0 : Matrix (Fin 4) (Fin 1) ℝ := !![1; 0; 0; 0]
  let V1 : Matrix (Fin 4) (Fin 2) ℝ := !![0, 3 / 5; 1, 0; 0, 4 / 5; 0, 0]
  let Vblk : ∀ i : Fin 2, Matrix (Fin 4) (Fin (r i)) ℝ | ⟨0, _⟩ => V0 | ⟨1, _⟩ => V1
  let V : Matrix (Fin 4) (BlockIdx r) ℝ := blockHorizConcat Vblk
  let W : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 0, 0; 1, 0; 0, 1]
  let H : Matrix (Fin 2) (Fin (r kLast)) ℝ :=
    Matrix.of fun a b ↦ if a = 0 then 1 else if b.1 = 0 then 1 else 2
  let θ : Fin 3 → ℝ := ![-1, 1, 2]
  let p00 : BlockIdx r := ⟨0, ⟨0, by decide⟩⟩
  let p10 : BlockIdx r := ⟨1, ⟨0, by decide⟩⟩
  let p11 : BlockIdx r := ⟨1, ⟨1, by decide⟩⟩
  let sVec : Fin 3 → BlockIdx r → ℝ
    | ⟨0, _⟩ => fun p ↦ match p.1 with
      | ⟨0, _⟩ => 3 / 5
      | ⟨1, _⟩ => if p.2.1 = 0 then 4 / 5 else 0
    | ⟨1, _⟩ => fun p ↦ match p.1 with
      | ⟨0, _⟩ => 4 / 5
      | ⟨1, _⟩ => if p.2.1 = 0 then -3 / 5 else 0
    | ⟨2, _⟩ => fun p ↦ match p.1 with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => if p.2.1 = 1 then 1 else 0
  let T : Matrix (BlockIdx r) (BlockIdx r) ℝ :=
    Matrix.of fun p q ↦ ∑ i : Fin 3, θ i * sVec i p * sVec i q
  let F : Matrix (Fin 4) (BlockIdx r) ℝ := A * V - V * T - W * H * (blockInj r kLast)ᵀ
  let E : ∀ i : Fin 2, Matrix (Fin 4) (Fin (r i)) ℝ
    | ⟨0, _⟩ => Matrix.of fun a _ ↦ if a = 0 then (1 / 10 : ℝ) else 0
    | ⟨1, _⟩ => Matrix.of fun a b ↦ if a = 1 ∧ b.1 = 0 then (1 / 10 : ℝ) else 0
  let Fround : Matrix (Fin 4) (BlockIdx r) ℝ := F + blockHorizConcat E
  let Mpre : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 4, 1, 4]
  have sum_r0 : ∀ f : Fin (r 0) → ℝ, ∑ b : Fin (r 0), f b = f 0 :=
    fun f ↦ Fin.sum_univ_one f
  have sum_r1 : ∀ f : Fin (r 1) → ℝ, ∑ b : Fin (r 1), f b = f 0 + f 1 :=
    fun f ↦ Fin.sum_univ_two f
  have sum_blockIdx : ∀ f : BlockIdx r → ℝ,
      ∑ p : BlockIdx r, f p = f p00 + f p10 + f p11 := fun f ↦ by
    rw [Fintype.sum_sigma, Fin.sum_univ_two, sum_r0, sum_r1, add_assoc]
    rfl
  have hA : A.IsSymm := Matrix.isSymm_diagonal ![1, 2, 3, 4]
  have hT : T.IsSymm := by
    ext p q
    simp only [T, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hTri : IsBlockTridiag T := by
    rw [isBlockTridiag_def]
    intro p q hpq
    have hp := p.1.2
    have hq := q.1.2
    omega
  have hV : ∀ i : Fin 2, (V * blockInj r i).IsOrthonormalCols := fun i ↦ by
    dsimp only [V]; rw [blockHorizConcat_mul_blockInj, Matrix.isOrthonormalCols_iff]
    fin_cases i <;> (ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [Vblk, V0, V1, Matrix.mul_apply, Fin.sum_univ_four])
  have hW : W.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext a b; fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, Fin.sum_univ_four]
  have hU_ne : blockStrictUpperGram V ≠ 0 := fun h0 ↦ by
    have he := congrFun (congrFun h0 p00) p11
    norm_num [blockStrictUpperGram_apply, show (0 : Fin 2) < 1 by decide,
      Matrix.mul_apply, Fin.sum_univ_four, V, blockHorizConcat_apply, Vblk, V0, V1, p00, p11] at he
  have hE0_ne : E 0 ≠ 0 := fun h0 ↦ by
    have he := congrFun (congrFun h0 0) ⟨0, by decide⟩
    norm_num [E] at he
  have hOrth : ∀ i j : Fin 3, sVec j ⬝ᵥ sVec i = if j = i then 1 else 0 := fun i j ↦ by
    rw [dotProduct, sum_blockIdx]
    fin_cases i <;> fin_cases j <;> simp [sVec, p00, p10, p11, r] <;> norm_num
  have hEig : ∀ i : Fin 3, T *ᵥ sVec i = θ i • sVec i := fun i ↦ by
    ext p
    rw [Matrix.mulVec, dotProduct]
    calc ∑ q : BlockIdx r, (∑ j : Fin 3, θ j * sVec j p * sVec j q) * sVec i q
        = ∑ j : Fin 3, θ j * sVec j p * (sVec j ⬝ᵥ sVec i) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ = θ i * sVec i p := by
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hOrth i j, hji])
            (fun hi ↦ absurd (Finset.mem_univ _) hi)]
          simp [hOrth i i]
  have hθ_inj : Function.Injective θ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [θ] at h <;> rfl
  have hrk0 : 0 < r kLast := by dsimp only [r, kLast]; norm_num
  have hrk1 : 1 < r kLast := by dsimp only [r, kLast]; norm_num
  have sum_rk : ∀ f : Fin (r kLast) → ℝ,
      ∑ b : Fin (r kLast), f b = f ⟨0, hrk0⟩ + f ⟨1, hrk1⟩ :=
    fun f ↦ Fin.sum_univ_two f
  have hw_ne : ∀ i : Fin 3, (H * (blockInj r kLast)ᵀ) *ᵥ sVec i ≠ 0 := fun i h0 ↦ by
    have he := congrFun h0 0
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, sum_rk] at he
    simp only [blockInj_transpose_mulVec, H, Matrix.of_apply, Pi.zero_apply] at he
    fin_cases i <;> (simp only [sVec, kLast] at he; norm_num at he)
  have hg2_ne : Wᵀ *ᵥ (V *ᵥ sVec 2) ≠ 0 := fun h0 ↦ by
    have he := congrFun h0 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at he
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct, sum_blockIdx, Pi.zero_apply] at he
    norm_num [W, V, blockHorizConcat_apply, Vblk, V0, V1, sVec, p00, p10, p11] at he
  have hRec : A * V = V * T + W * H * (blockInj r kLast)ᵀ + F := by
    dsimp only [F]; abel
  have hF_eq : F = Fround - blockHorizConcat E := by
    dsimp only [Fround]; abel
  have hA_norm : 4 ≤ Matrix.spectralNorm A := by
    let x3 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single 3 (1 : ℝ))
    have hx3_norm : ‖x3‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x3, Fin.sum_univ_four]
    have hAx3 : A.toEuclideanLin x3 = (4 : ℝ) • x3 := by
      apply WithLp.ofLp_injective 2
      ext a; fin_cases a <;> simp [x3, A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hle := A.norm_toEuclideanLin_le_spectralNorm x3
    rw [hAx3, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4), hx3_norm,
      mul_one, mul_one] at hle
    exact hle
  have hE_bound : ∀ i : Fin 2, Matrix.spectralNorm (E i) ≤ (1 / 40 : ℝ) * Matrix.spectralNorm A :=
    fun i ↦ by
      have hEnorm : Matrix.spectralNorm (E i) ≤ 1 / 10 := by
        fin_cases i
        · rw [Matrix.spectralNorm_le_iff (by norm_num)]
          intro x
          refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          change (∑ a : Fin 4, ‖(E 0 *ᵥ x.ofLp) a‖ ^ 2) ≤
            (1 / 10) ^ 2 * ∑ b : Fin (r 0), ‖x.ofLp b‖ ^ 2
          rw [Fin.sum_univ_four, sum_r0]
          simp only [Matrix.mulVec, dotProduct, sum_r0, E, Matrix.of_apply,
            Real.norm_eq_abs, sq_abs, r]
          norm_num
          nlinarith [sq_nonneg (x.ofLp 0)]
        · rw [Matrix.spectralNorm_le_iff (by norm_num)]
          intro x
          refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          change (∑ a : Fin 4, ‖(E 1 *ᵥ x.ofLp) a‖ ^ 2) ≤
            (1 / 10) ^ 2 * ∑ b : Fin (r 1), ‖x.ofLp b‖ ^ 2
          rw [Fin.sum_univ_four, sum_r1]
          simp only [Matrix.mulVec, dotProduct, sum_r1, E, Matrix.of_apply,
            Real.norm_eq_abs, sq_abs, r]
          norm_num
          nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      exact hEnorm.trans (by linarith)
  have hFround_ne : Fround ≠ 0 := fun h0 ↦ by
    have he := congrFun (congrFun h0 2) p10
    have hT10 : T p11 p10 = 0 := by
      dsimp only [T]
      rw [Matrix.of_apply, Fin.sum_univ_three]
      simp [θ, sVec, p10, p11]
    have hAV : (A * V) 2 p10 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp [A, V, blockHorizConcat_apply, Vblk, V1, p10, r]
    have hVT : (V * T) 2 p10 = 0 := by
      rw [Matrix.mul_apply, sum_blockIdx]
      have hV20 : V 2 p00 = 0 := by simp [V, blockHorizConcat_apply, Vblk, V0, p00, r]
      have hV21 : V 2 p10 = 0 := by simp [V, blockHorizConcat_apply, Vblk, V1, p10, r]
      have hV22 : V 2 p11 = 4 / 5 := by
        simp [V, blockHorizConcat_apply, Vblk, V1, p11, r]
      rw [hV20, hV21, hV22, hT10]
      norm_num
    have hWH : (W * H * (blockInj r kLast)ᵀ) 2 p10 = 1 := by
      rw [Matrix.mul_apply, sum_rk]
      have hb0 : blockInj r kLast p10 ⟨0, hrk0⟩ = 1 := by
        simp [blockInj_apply, show p10 = ⟨kLast, ⟨0, hrk0⟩⟩ from rfl]
      have hb1 : blockInj r kLast p10 ⟨1, hrk1⟩ = 0 := by
        simp [blockInj_apply, show p10 ≠ ⟨kLast, ⟨1, hrk1⟩⟩ from fun h ↦ by
          have hv := congrArg (fun x : BlockIdx r ↦ x.2.1) h
          simp [p10] at hv]
      simp only [Matrix.transpose_apply]
      rw [hb0, hb1, mul_zero, add_zero, mul_one, Matrix.mul_apply, Fin.sum_univ_two]
      have hW20 : W 2 0 = 1 := by simp [W]
      have hW21 : W 2 1 = 0 := by simp [W]
      have hH00 : H 0 ⟨0, hrk0⟩ = 1 := by dsimp only [H]; rw [Matrix.of_apply]; simp
      rw [hW20, hW21, hH00]
      norm_num
    have hE10 : (blockHorizConcat E) 2 p10 = 0 := by
      simp [blockHorizConcat_apply, E, p10]
    change (A * V - V * T - W * H * (blockInj r kLast)ᵀ + blockHorizConcat E) 2 p10 = 0 at he
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, hAV, hVT, hWH, hE10] at he
    norm_num at he
  have hPaige := cor_inexact_paige hk hA hT hTri hV W Fround F E (fun _ ↦ 1 / 40)
    (fun _ ↦ by norm_num) hE_bound hF_eq hRec θ sVec hEig hOrth
  have hDof := prop_block_paige_dof (ι := Fin 3) (s := 2) (by decide) θ
    (fun i ↦ (H * (blockInj r kLast)ᵀ) *ᵥ sVec i) hw_ne hθ_inj
    (fun i ↦ -(sVec i ⬝ᵥ (blockGlobalM hk T V W H *ᵥ sVec i)))
    (fun p ↦ sVec p.1.2 ⬝ᵥ ((Vᵀ * F - Fᵀ * V) *ᵥ sVec p.1.1))
  have hMpre : Mpre.PosDef := Matrix.PosDef.diagonal fun a ↦ by
    fin_cases a <;> norm_num
  let v0 : Fin 4 → ℝ := fun a ↦ if a = 0 then 1 else 0
  let dv : Fin 4 → ℝ := fun a ↦ if a = 0 then 1 / 10 else 0
  have hv0 : v0 ⬝ᵥ (Mpre *ᵥ v0) = 1 := by
    simp [v0, Mpre, dotProduct, Matrix.mulVec]
  have hMpre_inv : Mpre⁻¹ = Matrix.diagonal ![1, 1 / 4, 1, 1 / 4] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext a; fin_cases a <;> norm_num
  have hdv_bound : Mpre.energyNorm (WithLp.toLp 2 dv) ≤
      (1 / 10 : ℝ) * Mpre.energyNorm (WithLp.toLp 2 ((Mpre⁻¹ * A) *ᵥ v0)) := by
    have h1 : Mpre.energyNorm (WithLp.toLp 2 dv) ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [energyNorm_sq hMpre,
        show ⟪WithLp.toLp 2 dv, Mpre.toEuclideanLin (WithLp.toLp 2 dv)⟫_ℝ = dv ⬝ᵥ (Mpre *ᵥ dv) from
          real_inner_toLp_eq_dotProduct dv (Mpre *ᵥ dv)]
      simp [dv, Mpre, dotProduct, Matrix.mulVec]
      norm_num
    have h2 : Mpre.energyNorm (WithLp.toLp 2 ((Mpre⁻¹ * A) *ᵥ v0)) ^ 2 = 1 := by
      rw [energyNorm_sq hMpre,
        show ⟪WithLp.toLp 2 ((Mpre⁻¹ * A) *ᵥ v0),
            Mpre.toEuclideanLin (WithLp.toLp 2 ((Mpre⁻¹ * A) *ᵥ v0))⟫_ℝ =
          ((Mpre⁻¹ * A) *ᵥ v0) ⬝ᵥ (Mpre *ᵥ ((Mpre⁻¹ * A) *ᵥ v0)) from
            real_inner_toLp_eq_dotProduct _ _]
      simp [v0, Mpre, hMpre_inv, A, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    have h1' : Mpre.energyNorm (WithLp.toLp 2 dv) = 1 / 10 := by
      nlinarith [Matrix.energyNorm_nonneg Mpre (WithLp.toLp 2 dv)]
    have h2' : Mpre.energyNorm (WithLp.toLp 2 ((Mpre⁻¹ * A) *ᵥ v0)) = 1 := by
      nlinarith [Matrix.energyNorm_nonneg Mpre (WithLp.toLp 2 ((Mpre⁻¹ * A) *ᵥ v0))]
    rw [h1', h2', mul_one]
  have hPre := precond_column_solve_error_le (A := A) hMpre hv0 dv (by norm_num) hdv_bound
  refine ⟨A, V, W, H, T, Fround, F, E, θ, sVec, Mpre,
    hA, hT, hTri, hV, hW, hU_ne, hFround_ne, hE0_ne, hθ_inj, hEig, hOrth, hw_ne, hg2_ne,
    ?_, ?_, hDof.2.2.1, ?_, ?_, hPaige.1.1,
    hMpre, isSymm_precondBarA hA, hv0, hPre.1, hPre.2⟩
  · have h := hDof.1; rw [Fintype.card_fin] at h; exact h.trans (by norm_num)
  · have h := hDof.2.1; rw [Fintype.card_fin] at h; exact h.trans (by norm_num)
  · have h := hDof.2.2.2.1; rw [Fintype.card_fin] at h; exact h.trans (by norm_num)
  · intro i j
    by_cases hij : θ i = θ j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
      exact hPaige.2.2.2.2.2.1 i j hij

end Witness

end Papers.arxiv_2609_08066
