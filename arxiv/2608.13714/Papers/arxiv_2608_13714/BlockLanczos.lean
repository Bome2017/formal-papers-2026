module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kane, Lucas Onisk, Lothar Reichel,
   Giuseppe Rodriguez, "Approximating matrix functions by block Krylov methods with randomized
   vectors", arXiv:2608.13714, https://arxiv.org/abs/2608.13714. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13714.BlockProduct

/-!
# Unified Randomized Block Lanczos (RBL) Process

This module formalizes the symmetric three-term recurrence Randomized Block Lanczos (RBL)
process of Kane–Onisk–Reichel–Rodriguez (`arXiv:2608.13714`, Sections 2.1–2.3, Algorithm 2 and
the symmetric branch of Algorithm 4), parameterized by an arbitrary `BlockFramework`.

Main results:
- Exact three-term recurrence step identity (`rbl_step_eq`), block tridiagonal structure
  (`isBlockTridiagonal_rblTMat`), and block Lanczos relations (`rbl_relation`,
  `rbl_relation_append`).
- Global `prd`-orthonormality of the short-recurrence Lanczos basis (`rblV_orthonormal`),
  diagonal block formula (`rblDiag_eq_prd`), and symmetry of the leading block tridiagonal
  submatrix (`isSymm_rblTMat`).
- Specializations to the three Table 1 block methods: Classical (`RCBL`), Global (`RGBL`),
  and Loop-Interchange (`RLBL`).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2608_13714

open Matrix BigOperators

public section

/-! ### Block Tridiagonal Predicate -/

/-- A block matrix `T : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) R` is *block tridiagonal* if every
`ℓ × ℓ` block outside the main diagonal and first subdiagonals and superdiagonals vanishes. -/
def IsBlockTridiagonal {q ℓ : ℕ} {R : Type*} [Zero R]
    (T : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) R) : Prop :=
  ∀ (i j : Fin q) (r c : Fin ℓ), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) →
    T (i, r) (j, c) = 0

/-- Definitional expansion of `IsBlockTridiagonal`. -/
theorem isBlockTridiagonal_def {q ℓ : ℕ} {R : Type*} [Zero R]
    (T : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) R) :
    IsBlockTridiagonal T ↔
      ∀ (i j : Fin q) (r c : Fin ℓ), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) →
        T (i, r) (j, c) = 0 := by rfl

/-- Simplification characterization of `IsBlockTridiagonal`. -/
@[simp]
theorem isBlockTridiagonal_iff {q ℓ : ℕ} {R : Type*} [Zero R]
    {T : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) R} :
    IsBlockTridiagonal T ↔
      ∀ (i j : Fin q) (r c : Fin ℓ), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) →
        T (i, r) (j, c) = 0 := by rfl

/-- Every block tridiagonal matrix is block upper Hessenberg. -/
theorem IsBlockTridiagonal.isBlockHessenberg {q ℓ : ℕ} {R : Type*} [Zero R]
    {T : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) R} (hT : IsBlockTridiagonal T) :
    T.IsBlockHessenberg :=
  fun i j r c hij ↦ hT i j r c (Or.inr hij)

/-! ### Unified Three-Term Recurrence Block Lanczos Process (Algorithms 2 and 4) -/

/-- Internal recursion state `(V_k, W₀_k)` for step `k` (0-indexed) of the unified Block Lanczos
recurrence. -/
private noncomputable def rblState {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) :
    ℕ → Matrix (Fin n) (Fin ℓ) ℝ × Matrix (Fin n) (Fin ℓ) ℝ
  | 0 =>
    let v0 := F.normalize Ω
    (v0, A * v0)
  | k + 1 =>
    let prev := rblState F A Ω k
    let diag := F.prd prev.1 prev.2
    let res := prev.2 - prev.1 * diag
    let sub := F.scale res
    let vNext := F.normalize res
    (vNext, A * vNext - prev.1 * subᵀ)

/-- The `k`-th (0-indexed) Block Lanczos basis block `V_{k+1} ∈ ℝ^{n × ℓ}`. -/
noncomputable def rblV {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin ℓ) ℝ :=
  (rblState F A Ω k).1

/-- Pre-orthogonalized block `W₀ = A V_{k+1} - V_k H_{k, k+1}` at step `k` (0-indexed). -/
noncomputable def rblPreRes {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin ℓ) ℝ :=
  (rblState F A Ω k).2

/-- Diagonal block `H_{k+1, k+1} = prd(V_{k+1}, W₀)` at step `k` (0-indexed). -/
noncomputable def rblDiag {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  F.prd (rblV F A Ω k) (rblPreRes F A Ω k)

/-- Residual block `W = W₀ - V_{k+1} H_{k+1, k+1}` before scaling at step `k` (0-indexed). -/
noncomputable def rblRes {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin ℓ) ℝ :=
  rblPreRes F A Ω k - rblV F A Ω k * rblDiag F A Ω k

/-- Subdiagonal block `H_{k+2, k+1} = N(W)` at step `k` (0-indexed). -/
noncomputable def rblSubdiag {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  F.scale (rblRes F A Ω k)

/-- Superdiagonal block `H_{k+1, k+2} = H_{k+2, k+1}ᵀ` at step `k` (0-indexed). -/
noncomputable def rblSuperdiag {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  (rblSubdiag F A Ω k)ᵀ

/-- Initial basis block `V₁ = normalize Ω`. -/
@[simp]
theorem rblV_zero {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) :
    rblV F A Ω 0 = F.normalize Ω := by rfl

/-- Next basis block `V_{k+2} = normalize (rblRes k)`. -/
@[simp]
theorem rblV_succ {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rblV F A Ω (k + 1) = F.normalize (rblRes F A Ω k) := by rfl

/-- Initial pre-residual `W₀ = A V₁`. -/
@[simp]
theorem rblPreRes_zero {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) :
    rblPreRes F A Ω 0 = A * rblV F A Ω 0 := by rfl

/-- Inductive pre-residual `W₀ = A V_{k+2} - V_{k+1} H_{k+2, k+1}ᵀ`. -/
@[simp]
theorem rblPreRes_succ {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rblPreRes F A Ω (k + 1) =
      A * rblV F A Ω (k + 1) - rblV F A Ω k * (rblSubdiag F A Ω k)ᵀ := by rfl

/-- Definitional formula for `rblDiag`. -/
theorem rblDiag_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rblDiag F A Ω k = F.prd (rblV F A Ω k) (rblPreRes F A Ω k) := by rfl

/-- Definitional formula for `rblRes`. -/
theorem rblRes_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rblRes F A Ω k = rblPreRes F A Ω k - rblV F A Ω k * rblDiag F A Ω k := by rfl

/-- Definitional formula for `rblSubdiag`. -/
theorem rblSubdiag_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rblSubdiag F A Ω k = F.scale (rblRes F A Ω k) := by rfl

/-- Definitional formula for `rblSuperdiag`. -/
@[simp]
theorem rblSuperdiag_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rblSuperdiag F A Ω k = (rblSubdiag F A Ω k)ᵀ := by rfl

/-! ### Assembled Basis Matrix `𝒱_q` and Block Tridiagonal Matrix `ℋ_{q,q}` -/

/-- Horizontal concatenation `𝒱_q = [V₁, …, V_q] ∈ ℝ^{n × qℓ}` of the first `q` Lanczos
basis blocks. -/
noncomputable def rblVMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    Matrix (Fin n) (Fin q × Fin ℓ) ℝ :=
  Matrix.of fun i (j, c) ↦ rblV F A Ω j.1 i c

/-- Definitional unfolding of `rblVMat`. -/
theorem rblVMat_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    rblVMat F A Ω q = Matrix.of fun i (j, c) ↦ rblV F A Ω j.1 i c := by rfl

/-- Entry formula for `rblVMat`. -/
@[simp]
theorem rblVMat_apply {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (i : Fin n) (j : Fin q) (c : Fin ℓ) :
    rblVMat F A Ω q i (j, c) = rblV F A Ω j.1 i c := by rfl

/-- The `q × q` block tridiagonal matrix `ℋ_{q,q} ∈ ℝ^{qℓ × qℓ}` with diagonal blocks
`rblDiag`, subdiagonal blocks `rblSubdiag`, and superdiagonal blocks `rblSuperdiag`. -/
noncomputable def rblTMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) ℝ :=
  Matrix.of fun (i, r) (j, c) ↦
    if (i : ℕ) = (j : ℕ) then rblDiag F A Ω (i : ℕ) r c
    else if (i : ℕ) = (j : ℕ) + 1 then rblSubdiag F A Ω (j : ℕ) r c
    else if (j : ℕ) = (i : ℕ) + 1 then rblSuperdiag F A Ω (i : ℕ) r c
    else 0

/-- Definitional unfolding of `rblTMat`. -/
theorem rblTMat_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    rblTMat F A Ω q = Matrix.of fun (i, r) (j, c) ↦
      if (i : ℕ) = (j : ℕ) then rblDiag F A Ω (i : ℕ) r c
      else if (i : ℕ) = (j : ℕ) + 1 then rblSubdiag F A Ω (j : ℕ) r c
      else if (j : ℕ) = (i : ℕ) + 1 then rblSuperdiag F A Ω (i : ℕ) r c
      else 0 := by rfl

/-- Entry formula for `rblTMat`. -/
@[simp]
theorem rblTMat_apply {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (i j : Fin q) (r c : Fin ℓ) :
    rblTMat F A Ω q (i, r) (j, c) =
      if (i : ℕ) = (j : ℕ) then rblDiag F A Ω (i : ℕ) r c
      else if (i : ℕ) = (j : ℕ) + 1 then rblSubdiag F A Ω (j : ℕ) r c
      else if (j : ℕ) = (i : ℕ) + 1 then rblSuperdiag F A Ω (i : ℕ) r c
      else 0 := by rfl

/-- `rblTMat` is block tridiagonal. -/
theorem isBlockTridiagonal_rblTMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    IsBlockTridiagonal (rblTMat F A Ω q) := by
  intro i j r c hij
  rw [rblTMat_apply]
  have h1 : (i : ℕ) ≠ (j : ℕ) := by omega
  have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  have h3 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
  simp [h1, h2, h3]

/-- `rblTMat` is block upper Hessenberg. -/
theorem isBlockHessenberg_rblTMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    (rblTMat F A Ω q).IsBlockHessenberg :=
  (isBlockTridiagonal_rblTMat F A Ω q).isBlockHessenberg

/-- Multiplying `𝒱_q` by the first standard basis vector `e₁` extracts the first column of `V₁`. -/
theorem rblVMat_mulVec_single_zero {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) {q : ℕ}
    (hq : 0 < q) (hℓ : 0 < ℓ) :
    rblVMat F A Ω q *ᵥ Pi.single (⟨0, hq⟩, ⟨0, hℓ⟩) (1 : ℝ) =
      (rblV F A Ω 0).col ⟨0, hℓ⟩ := by
  funext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, hq⟩, ⟨0, hℓ⟩)]
  · simp [Matrix.col_apply]
  · intro p _ hp
    rw [Pi.single_eq_of_ne hp, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Three-Term Step Identity and Block Lanczos Relation -/

/-- Step-`0` three-term recurrence identity when `H_{2,1}` is invertible. -/
theorem rbl_step_eq_zero {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ)
    (h0 : IsUnit (rblSubdiag F A Ω 0)) :
    A * rblV F A Ω 0 =
      rblV F A Ω 0 * rblDiag F A Ω 0 + rblV F A Ω 1 * rblSubdiag F A Ω 0 := by
  have hrec : rblV F A Ω 1 * rblSubdiag F A Ω 0 = rblRes F A Ω 0 := by
    rw [rblV_succ, rblSubdiag_def]
    exact F.normalize_mul_scale h0
  rw [hrec, rblRes_def, rblPreRes_zero]
  abel

/-- Step-`(k + 1)` three-term recurrence identity when `H_{k+3, k+2}` is invertible. -/
theorem rbl_step_eq_succ {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ)
    (hk : IsUnit (rblSubdiag F A Ω (k + 1))) :
    A * rblV F A Ω (k + 1) =
      rblV F A Ω k * (rblSubdiag F A Ω k)ᵀ +
        rblV F A Ω (k + 1) * rblDiag F A Ω (k + 1) +
        rblV F A Ω (k + 2) * rblSubdiag F A Ω (k + 1) := by
  have hrec : rblV F A Ω (k + 2) * rblSubdiag F A Ω (k + 1) = rblRes F A Ω (k + 1) := by
    rw [rblV_succ, rblSubdiag_def]
    exact F.normalize_mul_scale hk
  rw [hrec, rblRes_def, rblPreRes_succ]
  abel

/-- Unified three-term recurrence step identity for all `k : ℕ` whenever `H_{k+2, k+1}` is
invertible. -/
theorem rbl_step_eq {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ)
    (hk : IsUnit (rblSubdiag F A Ω k)) :
    A * rblV F A Ω k =
      (if k = 0 then 0 else rblV F A Ω (k - 1) * (rblSubdiag F A Ω (k - 1))ᵀ) +
        rblV F A Ω k * rblDiag F A Ω k +
        rblV F A Ω (k + 1) * rblSubdiag F A Ω k := by
  cases k with
  | zero =>
    simp only [↓reduceIte, zero_add]
    exact rbl_step_eq_zero F A Ω hk
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact rbl_step_eq_succ F A Ω m hk

/-- Entrywise expansion of the block trailing term `M * (lastBlockProj q ℓ ℝ)ᵀ`. -/
private theorem mul_transpose_lastBlockProj_apply {n q ℓ : ℕ}
    (M : Matrix (Fin n) (Fin ℓ) ℝ) (r₀ : Fin n) (j : Fin q) (c : Fin ℓ) :
    (M * (Matrix.lastBlockProj q ℓ ℝ)ᵀ) r₀ (j, c) =
      if (j : ℕ) = q - 1 then M r₀ c else 0 := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Matrix.mul_apply, Matrix.lastBlockProj_def]
  simp only [hq, ↓reduceDIte]
  by_cases hj : (j : ℕ) = q - 1
  · have hjfin : j = ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ := Fin.ext hj
    simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single c]
    · simp [Matrix.blockColProj_apply, hjfin]
    · intro k _ hk
      simp [Matrix.blockColProj_apply, Ne.symm hk]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    have hne : j ≠ ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ := fun h ↦ hj (congrArg Fin.val h)
    simp [Matrix.blockColProj_apply, hne]

/-- Block Lanczos relation `A 𝒱_q = 𝒱_q ℋ_{q,q} + V_{q+1} H_{q+1,q} E_qᵀ`. -/
theorem rbl_relation {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) :
    A * rblVMat F A Ω q =
      rblVMat F A Ω q * rblTMat F A Ω q +
        rblV F A Ω q * rblSubdiag F A Ω (q - 1) * (Matrix.lastBlockProj q ℓ ℝ)ᵀ := by
  ext r₀ ⟨j, c⟩
  have hstep := congrFun (congrFun (rbl_step_eq F A Ω j.1 (hsub j.1 j.isLt)) r₀) c
  have hlhs : (A * rblVMat F A Ω q) r₀ (j, c) = (A * rblV F A Ω j.1) r₀ c := by
    simp [Matrix.mul_apply]
  have hmul : (rblVMat F A Ω q * rblTMat F A Ω q) r₀ (j, c) =
      (rblV F A Ω j.1 * rblDiag F A Ω j.1) r₀ c +
        (if j.1 + 1 < q then (rblV F A Ω (j.1 + 1) * rblSubdiag F A Ω j.1) r₀ c else 0) +
        (if j.1 = 0 then 0 else (rblV F A Ω (j.1 - 1) * (rblSubdiag F A Ω (j.1 - 1))ᵀ) r₀ c) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hterm : ∀ i : Fin q,
        ∑ r : Fin ℓ, rblVMat F A Ω q r₀ (i, r) * rblTMat F A Ω q (i, r) (j, c) =
          (if (i : ℕ) = (j : ℕ) then (rblV F A Ω j.1 * rblDiag F A Ω j.1) r₀ c else 0) +
          (if (i : ℕ) = (j : ℕ) + 1 then
            (rblV F A Ω (j.1 + 1) * rblSubdiag F A Ω j.1) r₀ c else 0) +
          (if (j : ℕ) = (i : ℕ) + 1 then
            (rblV F A Ω i.1 * (rblSubdiag F A Ω i.1)ᵀ) r₀ c else 0) := by
      intro i
      simp only [rblVMat_apply, rblTMat_apply, rblSuperdiag_def]
      by_cases h1 : (i : ℕ) = (j : ℕ)
      · have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
        have h3 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
        simp_rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero]
        rw [h1, Matrix.mul_apply]
      · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
        · have h3 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
          simp_rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_add, add_zero]
          rw [h2, Matrix.mul_apply]
        · by_cases h3 : (j : ℕ) = (i : ℕ) + 1
          · simp_rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, zero_add]
            rw [Matrix.mul_apply]
          · simp_rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, mul_zero,
              Finset.sum_const_zero, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
          simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · by_cases hj1 : j.1 + 1 < q
        · simp only [hj1, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨j.1 + 1, hj1⟩]
          · simp
          · intro i _ hi
            have hne : (i : ℕ) ≠ j.1 + 1 := fun h ↦ hi (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hj1, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro i _
          have hne : (i : ℕ) ≠ j.1 + 1 := by omega
          simp [hne]
    · by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i _
        simp
      · have hjpred : j.1 - 1 < q := by omega
        simp only [hj0, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨j.1 - 1, hjpred⟩]
        · have heq : (j : ℕ) = (⟨j.1 - 1, hjpred⟩ : Fin q).1 + 1 := by dsimp; omega
          rw [ite_eq_left heq]
        · intro i _ hi
          have hne : (j : ℕ) ≠ (i : ℕ) + 1 := by
            intro h
            apply hi
            apply Fin.ext
            dsimp
            omega
          rw [ite_eq_right hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, hstep]
  simp only [Matrix.add_apply]
  rw [hmul, mul_transpose_lastBlockProj_apply]
  have hite :
      (if j.1 = 0 then (0 : Matrix (Fin n) (Fin ℓ) ℝ)
        else rblV F A Ω (j.1 - 1) * (rblSubdiag F A Ω (j.1 - 1))ᵀ) r₀ c =
      if j.1 = 0 then 0 else (rblV F A Ω (j.1 - 1) * (rblSubdiag F A Ω (j.1 - 1))ᵀ) r₀ c := by
    split_ifs <;> rfl
  rw [hite]
  by_cases hj1 : j.1 + 1 < q
  · have hlast : (j : ℕ) ≠ q - 1 := by omega
    rw [ite_eq_left hj1, ite_eq_right hlast]
    ring
  · have hlast : (j : ℕ) = q - 1 := by omega
    have hjq : j.1 + 1 = q := by omega
    rw [ite_eq_right hj1, ite_eq_left hlast, hjq, hlast]
    ring

/-- Extended-Hessenberg form of the block Lanczos relation:
`A 𝒱_q = [𝒱_q, V_{q+1}] * blockExtendHessenberg ℋ_{q,q} H_{q+1,q}`. -/
theorem rbl_relation_append {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) :
    A * rblVMat F A Ω q =
      Matrix.blockAppendCol (rblVMat F A Ω q) (rblV F A Ω q) *
        Matrix.blockExtendHessenberg (rblTMat F A Ω q) (rblSubdiag F A Ω (q - 1)) := by
  rw [Matrix.blockAppendCol_mul_blockExtendHessenberg, rbl_relation F A Ω q hsub]

/-! ### Short-Recurrence Global `prd`-Orthonormality and Symmetry -/

/-- Auxiliary `prd` computation `prd(V_m, A V_i)` under orthonormality up to step `m`. -/
private theorem prd_rblV_mul_rblV_of_lt {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ)
    {m i : ℕ} (him : i < m) (hi_unit : IsUnit (rblSubdiag F A Ω i))
    (horth : ∀ a b, a ≤ m → b ≤ m →
      F.prd (rblV F A Ω a) (rblV F A Ω b) = if a = b then 1 else 0) :
    F.prd (rblV F A Ω m) (A * rblV F A Ω i) =
      if i + 1 = m then rblSubdiag F A Ω i else 0 := by
  have hD : F.isCoeff (rblDiag F A Ω i) := by rw [rblDiag_def]; exact F.isCoeff_prd _ _
  have hB : F.isCoeff (rblSubdiag F A Ω i) := by rw [rblSubdiag_def]; exact F.isCoeff_scale _
  cases i with
  | zero =>
    rw [rbl_step_eq_zero F A Ω hi_unit, F.prd_add_right,
      F.prd_mul_right _ _ hD, F.prd_mul_right _ _ hB,
      horth m 0 le_rfl (Nat.zero_le m), horth m 1 le_rfl him]
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceIte, Matrix.zero_mul, zero_add]
    by_cases hm1 : 1 = m
    · subst hm1; simp
    · have hm1' : m ≠ 1 := Ne.symm hm1
      simp [hm1, hm1']
  | succ r =>
    have hBprev : F.isCoeff (rblSubdiag F A Ω r)ᵀ :=
      F.isCoeff_transpose (by rw [rblSubdiag_def]; exact F.isCoeff_scale _)
    rw [rbl_step_eq_succ F A Ω r hi_unit, F.prd_add_right, F.prd_add_right,
      F.prd_mul_right _ _ hBprev, F.prd_mul_right _ _ hD, F.prd_mul_right _ _ hB,
      horth m r le_rfl (by omega), horth m (r + 1) le_rfl (by omega),
      horth m (r + 2) le_rfl (by omega)]
    have hmr : m ≠ r := by omega
    have hmr1 : m ≠ r + 1 := by omega
    simp only [hmr, hmr1, ↓reduceIte, Matrix.zero_mul, zero_add]
    by_cases hmr2 : r + 2 = m
    · subst hmr2; simp
    · have hmr2' : m ≠ r + 2 := Ne.symm hmr2
      simp [hmr2, hmr2']

/-- Global `prd`-orthonormality of the three-term Block Lanczos basis: when `A` is symmetric and
all scaling factors up to step `q` are invertible, `prd(V_i, V_j) = δ_{ij} I_ℓ` for all
`i, j ≤ q`. -/
theorem rblV_orthonormal {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) :
    ∀ {i j : ℕ}, i ≤ q → j ≤ q →
      F.prd (rblV F A Ω i) (rblV F A Ω j) = if i = j then 1 else 0 := by
  suffices hmain : ∀ m ≤ q, ∀ i j, i ≤ m → j ≤ m →
      F.prd (rblV F A Ω i) (rblV F A Ω j) = if i = j then 1 else 0 by
    intro i j hi hj
    exact hmain q le_rfl i j hi hj
  intro m hm
  induction m with
  | zero =>
    intro i j hi hj
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hi0 hj0
    simp only [↓reduceIte, rblV_zero]
    exact (F.isNormalized_def _).mp (F.isNormalized_normalize hΩ)
  | succ m ih =>
    have hm_lt : m < q := hm
    have horth : ∀ a b, a ≤ m → b ≤ m →
        F.prd (rblV F A Ω a) (rblV F A Ω b) = if a = b then 1 else 0 :=
      ih (Nat.le_of_lt hm_lt)
    have hunit_m : IsUnit (F.scale (rblRes F A Ω m)) := hsub m hm_lt
    have hself : F.prd (rblV F A Ω (m + 1)) (rblV F A Ω (m + 1)) = 1 := by
      rw [rblV_succ]
      exact (F.isNormalized_def _).mp (F.isNormalized_normalize hunit_m)
    have hlt : ∀ i ≤ m, F.prd (rblV F A Ω i) (rblV F A Ω (m + 1)) = 0 := by
      intro i hi
      rw [rblV_succ]
      apply F.prd_normalize_eq_zero _ hunit_m
      have hDm : F.isCoeff (rblDiag F A Ω m) := by rw [rblDiag_def]; exact F.isCoeff_prd _ _
      rw [rblRes_def, F.prd_sub_right, F.prd_mul_right _ _ hDm, horth i m hi le_rfl]
      by_cases him : i = m
      · subst him
        simp only [↓reduceIte, Matrix.one_mul]
        rw [← rblDiag_def, sub_self]
      · have hi_lt : i < m := lt_of_le_of_ne hi him
        simp only [him, ↓reduceIte, Matrix.zero_mul, sub_zero]
        cases m with
        | zero => omega
        | succ k =>
          have hBk : F.isCoeff (rblSubdiag F A Ω k)ᵀ :=
            F.isCoeff_transpose (by rw [rblSubdiag_def]; exact F.isCoeff_scale _)
          rw [rblPreRes_succ, F.prd_sub_right, F.prd_mul_right _ _ hBk,
            horth i k (by omega) (by omega),
            F.prd_mul_right_symm hA,
            prd_rblV_mul_rblV_of_lt F A Ω hi_lt (hsub i (by omega)) horth]
          by_cases hik : i = k
          · subst hik
            simp
          · simp [hik]
    intro i j hi hj
    rcases eq_or_lt_of_le hi with rfl | hi_lt
    · rcases eq_or_lt_of_le hj with rfl | hj_lt
      · simpa using hself
      · have hne : m + 1 ≠ j := by omega
        simp only [hne, ↓reduceIte]
        rw [← F.prd_transpose, hlt j (Nat.le_of_lt_succ hj_lt), Matrix.transpose_zero]
    · rcases eq_or_lt_of_le hj with rfl | hj_lt
      · have hne : i ≠ m + 1 := by omega
        simp only [hne, ↓reduceIte]
        exact hlt i (Nat.le_of_lt_succ hi_lt)
      · exact horth i j (Nat.le_of_lt_succ hi_lt) (Nat.le_of_lt_succ hj_lt)

/-- Every Block Lanczos basis vector `V_k` (`k ≤ q`) is `prd`-normalized. -/
theorem rblV_isNormalized {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) {k : ℕ} (hk : k ≤ q) :
    F.IsNormalized (rblV F A Ω k) := by
  rw [BlockFramework.isNormalized_def]
  simpa using rblV_orthonormal F A Ω q hA hΩ hsub hk hk

/-- The diagonal block `H_{k+1, k+1}` equals `prd(V_{k+1}, A V_{k+1})` for all `k < q`. -/
theorem rblDiag_eq_prd {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) {k : ℕ} (hk : k < q) :
    rblDiag F A Ω k = F.prd (rblV F A Ω k) (A * rblV F A Ω k) := by
  cases k with
  | zero =>
    rw [rblDiag_def, rblPreRes_zero]
  | succ m =>
    have hBm : F.isCoeff (rblSubdiag F A Ω m)ᵀ :=
      F.isCoeff_transpose (by rw [rblSubdiag_def]; exact F.isCoeff_scale _)
    rw [rblDiag_def, rblPreRes_succ, F.prd_sub_right, F.prd_mul_right _ _ hBm,
      rblV_orthonormal F A Ω q hA hΩ hsub (Nat.le_of_lt hk) (by omega)]
    have hne : m + 1 ≠ m := Nat.succ_ne_self m
    simp only [hne, ↓reduceIte, Matrix.zero_mul, sub_zero]

/-- Each diagonal block `H_{k+1, k+1}` (`k < q`) is symmetric when `A` is symmetric. -/
theorem rblDiag_isSymm {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) {k : ℕ} (hk : k < q) :
    (rblDiag F A Ω k).IsSymm := by
  rw [Matrix.IsSymm, rblDiag_eq_prd F A Ω q hA hΩ hsub hk]
  exact (F.prd_mul_right_symm hA (rblV F A Ω k) (rblV F A Ω k)).symm

/-- The leading principal block tridiagonal submatrix `ℋ_{q,q}` is symmetric when `A` is
symmetric. -/
theorem isSymm_rblTMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) :
    (rblTMat F A Ω q).IsSymm := by
  ext ⟨i, r⟩ ⟨j, c⟩
  rw [Matrix.transpose_apply, rblTMat_apply, rblTMat_apply]
  by_cases h1 : (i : ℕ) = (j : ℕ)
  · have hsym := rblDiag_isSymm F A Ω q hA hΩ hsub i.isLt
    have hji : (j : ℕ) = (i : ℕ) := h1.symm
    rw [ite_eq_left hji, ite_eq_left h1, hji]
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym.eq r) c
  · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
    · have hji : (j : ℕ) ≠ (i : ℕ) := Ne.symm h1
      have h3 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
      rw [ite_eq_right hji, ite_eq_right h3, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
        rblSuperdiag_def, Matrix.transpose_apply]
    · by_cases h3 : (j : ℕ) = (i : ℕ) + 1
      · have hji : (j : ℕ) ≠ (i : ℕ) := Ne.symm h1
        rw [ite_eq_right hji, ite_eq_left h3, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
          rblSuperdiag_def, Matrix.transpose_apply]
      · have hji : (j : ℕ) ≠ (i : ℕ) := Ne.symm h1
        rw [ite_eq_right hji, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2,
          ite_eq_right h3]

/-! ### Specializations to Table 1 Methods: RCBL, RGBL, and RLBL -/

/-- Randomized Classical Block Lanczos (`RCBL`) produces a canonical
`Matrix.IsBlockArnoldiDecomp`. -/
theorem rcbl_isBlockArnoldiDecomp {n ℓ : ℕ} (hℓn : ℓ ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit ((classicalFramework hℓn).scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag (classicalFramework hℓn) A Ω k)) :
    A.IsBlockArnoldiDecomp
      (rblVMat (classicalFramework hℓn) A Ω q)
      (rblTMat (classicalFramework hℓn) A Ω q)
      (rblV (classicalFramework hℓn) A Ω q)
      (rblSubdiag (classicalFramework hℓn) A Ω (q - 1)) := by
  set F := classicalFramework hℓn
  have horth : ∀ {i j : ℕ}, i ≤ q → j ≤ q →
      F.prd (rblV F A Ω i) (rblV F A Ω j) = if i = j then 1 else 0 :=
    rblV_orthonormal F A Ω q hA hΩ hsub
  refine ⟨?_, ?_, ?_, isBlockHessenberg_rblTMat F A Ω q, rbl_relation F A Ω q hsub⟩
  · rw [Matrix.isUnitaryCols_iff]
    ext ⟨i, r⟩ ⟨j, c⟩
    have hblock := congrFun (congrFun (horth (Nat.le_of_lt i.isLt) (Nat.le_of_lt j.isLt)) r) c
    rw [classicalFramework_prd] at hblock
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, rblVMat_apply]
    have hmul : ((rblV F A Ω i.1)ᵀ * rblV F A Ω j.1) r c =
        ∑ s : Fin n, rblV F A Ω i.1 s r * rblV F A Ω j.1 s c := by
      simp [Matrix.mul_apply]
    rw [← hmul, hblock]
    by_cases hij : i = j
    · subst hij
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc]
    · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      have hne : (i, r) ≠ (j, c) := fun h ↦ hij (congrArg Prod.fst h)
      simp [hval, hne]
  · rw [Matrix.isUnitaryCols_iff]
    have hq := horth le_rfl le_rfl
    simpa [F, Matrix.conjTranspose_eq_transpose_of_trivial] using hq
  · ext ⟨i, r⟩ c
    have hblock := congrFun (congrFun (horth (Nat.le_of_lt i.isLt) le_rfl) r) c
    have hne : (i : ℕ) ≠ q := Nat.ne_of_lt i.isLt
    rw [ite_eq_right hne] at hblock
    have hprd : F.prd (rblV F A Ω i.1) (rblV F A Ω q) = (rblV F A Ω i.1)ᵀ * rblV F A Ω q :=
      classicalFramework_prd hℓn _ _
    rw [hprd] at hblock
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
      Matrix.transpose_apply] using hblock

/-- The leading block tridiagonal matrix `ℋ_{q,q}` of `RCBL` is symmetric. -/
theorem rcbl_tMat_isSymm {n ℓ : ℕ} (hℓn : ℓ ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit ((classicalFramework hℓn).scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag (classicalFramework hℓn) A Ω k)) :
    (rblTMat (classicalFramework hℓn) A Ω q).IsSymm :=
  isSymm_rblTMat (classicalFramework hℓn) A Ω q hA hΩ hsub

/-- Every subdiagonal block `H_{k+2, k+1}` of `RCBL` is upper triangular. -/
theorem rcbl_subdiag_isUpperTriangular {n ℓ : ℕ} (hℓn : ℓ ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    (rblSubdiag (classicalFramework hℓn) A Ω k).IsUpperTriangular := by
  rw [rblSubdiag_def]
  exact classicalFramework_scale_isUpperTriangular hℓn _

/-- Randomized Global Block Lanczos (`RGBL`) produces F-orthonormal basis blocks. -/
theorem rgbl_fOrthonormal {n ℓ : ℕ} (hℓ : 0 < ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit ((globalFramework n ℓ).scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag (globalFramework n ℓ) A Ω k))
    {i j : ℕ} (hi : i ≤ q) (hj : j ≤ q) :
    frobInner (rblV (globalFramework n ℓ) A Ω i) (rblV (globalFramework n ℓ) A Ω j) =
      if i = j then 1 else 0 := by
  have h := rblV_orthonormal (globalFramework n ℓ) A Ω q hA hΩ hsub hi hj
  rw [globalFramework_prd] at h
  have h00 := congrFun (congrFun h ⟨0, hℓ⟩) ⟨0, hℓ⟩
  by_cases hij : i = j
  · subst hij
    simpa using h00
  · simpa [hij] using h00

/-- The leading block tridiagonal matrix `ℋ_{q,q}` of `RGBL` is symmetric. -/
theorem rgbl_tMat_isSymm {n ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit ((globalFramework n ℓ).scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag (globalFramework n ℓ) A Ω k)) :
    (rblTMat (globalFramework n ℓ) A Ω q).IsSymm :=
  isSymm_rblTMat (globalFramework n ℓ) A Ω q hA hΩ hsub

/-- Randomized Loop-Interchange Block Lanczos (`RLBL`) produces column-orthonormal basis blocks. -/
theorem rlbl_colOrthonormal {n ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit ((loopInterchangeFramework n ℓ).scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag (loopInterchangeFramework n ℓ) A Ω k))
    {i j : ℕ} (hi : i ≤ q) (hj : j ≤ q) (c : Fin ℓ) :
    dotProduct ((rblV (loopInterchangeFramework n ℓ) A Ω i).col c)
      ((rblV (loopInterchangeFramework n ℓ) A Ω j).col c) =
      if i = j then 1 else 0 := by
  have h := rblV_orthonormal (loopInterchangeFramework n ℓ) A Ω q hA hΩ hsub hi hj
  rw [loopInterchangeFramework_prd] at h
  have hcc := congrFun (congrFun h c) c
  simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply] at hcc
  have hdot : dotProduct ((rblV (loopInterchangeFramework n ℓ) A Ω i).col c)
      ((rblV (loopInterchangeFramework n ℓ) A Ω j).col c) =
      ∑ s : Fin n, rblV (loopInterchangeFramework n ℓ) A Ω i s c *
        rblV (loopInterchangeFramework n ℓ) A Ω j s c := by
    simp [dotProduct, Matrix.col_apply]
  rw [hdot, hcc]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The leading block tridiagonal matrix `ℋ_{q,q}` of `RLBL` is symmetric. -/
theorem rlbl_tMat_isSymm {n ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit ((loopInterchangeFramework n ℓ).scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag (loopInterchangeFramework n ℓ) A Ω k)) :
    (rblTMat (loopInterchangeFramework n ℓ) A Ω q).IsSymm :=
  isSymm_rblTMat (loopInterchangeFramework n ℓ) A Ω q hA hΩ hsub

end

end Papers.arxiv_2608_13714
