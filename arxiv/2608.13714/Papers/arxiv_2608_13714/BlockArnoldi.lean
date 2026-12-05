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
# Unified Randomized Block Arnoldi (RBA) Decomposition

This module formalizes the Arnoldi branch of the unified randomized block Krylov framework of
Kane–Onisk–Reichel–Rodriguez (`arXiv:2608.13714`, Sections 2.1–2.3, Algorithms 1, 3, and 4),
establishing under standard Lean axioms:

- the inner modified Gram–Schmidt (MGS) block orthogonalization loop and its exact identities;
- the step-by-step unified RBA recursion producing `𝒱_q = [V_1, …, V_q]` and the block upper
  Hessenberg matrices `ℋ_{q,q}` and `ℋ_q`;
- `prd`-orthonormality of the generated block vectors and the Arnoldi relation
  `A 𝒱_q = 𝒱_{q+1} ℋ_q`;
- specializations to the Classical (`RCBA`), Global (`RGBA`), and Loop-Interchange (`RLBA`)
  block Arnoldi methods;
- the block Krylov subspace basis theorem `span(cols 𝒱_q) = K_q(A, V_1)`.
-/

namespace Papers.arxiv_2608_13714

open Matrix BigOperators

public section

/-! ### Inner Modified Gram–Schmidt Block Loop -/

/-- Sequence of intermediate residuals in the inner modified Gram–Schmidt loop of Algorithm 4:
starting from `W₀`, step `j` subtracts `V j * F.prd (V j) W`. -/
def rbaMgsRes {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    (V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) :
    Fin (k + 2) → Matrix (Fin n) (Fin ℓ) ℝ :=
  Fin.induction W₀ (fun j W ↦ W - V j * F.prd (V j) W)

/-- Definitional unfolding of `rbaMgsRes`. -/
theorem rbaMgsRes_def {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    (V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) :
    rbaMgsRes F V W₀ = Fin.induction W₀ (fun j W ↦ W - V j * F.prd (V j) W) := by rfl

/-- Initial value of the inner MGS loop. -/
@[simp]
theorem rbaMgsRes_zero {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    (V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) :
    rbaMgsRes F V W₀ 0 = W₀ := by
  rw [rbaMgsRes_def, Fin.induction_zero]

/-- Coefficient block `H_{j, k} = prd(V_j, W)` computed at iteration `j` of the inner MGS loop. -/
def rbaMgsCoeff {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    (V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) (j : Fin (k + 1)) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  F.prd (V j) (rbaMgsRes F V W₀ j.castSucc)

/-- Definitional unfolding of `rbaMgsCoeff`. -/
theorem rbaMgsCoeff_def {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    (V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) (j : Fin (k + 1)) :
    rbaMgsCoeff F V W₀ j = F.prd (V j) (rbaMgsRes F V W₀ j.castSucc) := by rfl

/-- Step recurrence of the inner MGS loop. -/
@[simp]
theorem rbaMgsRes_succ {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    (V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) (j : Fin (k + 1)) :
    rbaMgsRes F V W₀ j.succ =
      rbaMgsRes F V W₀ j.castSucc - V j * rbaMgsCoeff F V W₀ j := by
  dsimp only [rbaMgsRes, rbaMgsCoeff]
  rw [Fin.induction_succ]

/-- Final residual `W` after completing all `k + 1` iterations of the inner MGS loop. -/
def rbaMgsFinalRes {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    (V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) :
    Matrix (Fin n) (Fin ℓ) ℝ :=
  rbaMgsRes F V W₀ (Fin.last (k + 1))

/-- Definitional unfolding of `rbaMgsFinalRes`. -/
theorem rbaMgsFinalRes_def {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    (V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) :
    rbaMgsFinalRes F V W₀ = rbaMgsRes F V W₀ (Fin.last (k + 1)) := by rfl

private theorem eq_partial_sum_rbaMgsCoeff_add_res {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    (V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) (m : Fin (k + 2)) :
    W₀ = (∑ j : Fin (k + 1), if (j : ℕ) < (m : ℕ) then V j * rbaMgsCoeff F V W₀ j else 0) +
      rbaMgsRes F V W₀ m := by
  induction m using Fin.induction with
  | zero =>
    simp
  | succ i ih =>
    have hsplit :
        (∑ j : Fin (k + 1), if (j : ℕ) < (i.succ : ℕ) then V j * rbaMgsCoeff F V W₀ j else 0) =
        (∑ j : Fin (k + 1), if (j : ℕ) < (i.castSucc : ℕ) then V j * rbaMgsCoeff F V W₀ j else 0) +
          V i * rbaMgsCoeff F V W₀ i := by
      have hterm : ∀ j : Fin (k + 1),
          (if (j : ℕ) < (i.succ : ℕ) then V j * rbaMgsCoeff F V W₀ j else 0) =
          (if (j : ℕ) < (i.castSucc : ℕ) then V j * rbaMgsCoeff F V W₀ j else 0) +
            (if j = i then V j * rbaMgsCoeff F V W₀ j else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
          have hiff : (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < (i : ℕ) := by omega
          simp [hji, hiff]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit, rbaMgsRes_succ]
    nth_rw 1 [ih]
    abel

/-- Telescoping decomposition of the inner MGS loop: `W₀ = ∑_j V_j H_{j,k} + W_final`. -/
theorem eq_sum_rbaMgsCoeff_add_finalRes {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    (V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) :
    W₀ = (∑ j : Fin (k + 1), V j * rbaMgsCoeff F V W₀ j) + rbaMgsFinalRes F V W₀ := by
  have h := eq_partial_sum_rbaMgsCoeff_add_res F V W₀ (Fin.last (k + 1))
  rw [rbaMgsFinalRes_def]
  have hsum :
      (∑ j : Fin (k + 1),
        if (j : ℕ) < (Fin.last (k + 1) : ℕ) then V j * rbaMgsCoeff F V W₀ j else 0) =
      ∑ j : Fin (k + 1), V j * rbaMgsCoeff F V W₀ j :=
    Finset.sum_congr rfl fun j _ ↦ ite_eq_left j.isLt
  rw [hsum] at h
  exact h

private theorem prd_rbaMgsRes_of_orthonormal {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    {V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ}
    (hV : ∀ i j : Fin (k + 1), F.prd (V i) (V j) = if i = j then 1 else 0)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) (m : Fin (k + 2)) (i : Fin (k + 1)) :
    F.prd (V i) (rbaMgsRes F V W₀ m) =
      if (m : ℕ) ≤ (i : ℕ) then F.prd (V i) W₀ else 0 := by
  induction m using Fin.induction with
  | zero =>
    simp
  | succ j ih =>
    rw [rbaMgsRes_succ, F.prd_sub_right, rbaMgsCoeff_def,
      F.prd_mul_right (V i) (V j) (F.isCoeff_prd (V j) (rbaMgsRes F V W₀ j.castSucc)),
      hV i j]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      have hiff : (j.succ : ℕ) ≤ (i : ℕ) ↔ (j.castSucc : ℕ) ≤ (i : ℕ) := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      rw [ite_eq_right hij, Matrix.zero_mul, sub_zero, ih]
      exact if_congr hiff.symm rfl rfl

/-- When `V` is `prd`-orthonormal, the MGS coefficients coincide with classical Gram–Schmidt
projections `prd(V_j, W₀)`. -/
theorem rbaMgsCoeff_eq_prd_of_orthonormal {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    {V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ}
    (hV : ∀ i j : Fin (k + 1), F.prd (V i) (V j) = if i = j then 1 else 0)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) (j : Fin (k + 1)) :
    rbaMgsCoeff F V W₀ j = F.prd (V j) W₀ := by
  rw [rbaMgsCoeff_def, prd_rbaMgsRes_of_orthonormal F hV W₀ j.castSucc j]
  simp

/-- When `V` is `prd`-orthonormal, the final MGS residual is `prd`-orthogonal to every `V_j`. -/
theorem prd_rbaMgsFinalRes_eq_zero {n ℓ k : ℕ} (F : BlockFramework n ℓ)
    {V : Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ}
    (hV : ∀ i j : Fin (k + 1), F.prd (V i) (V j) = if i = j then 1 else 0)
    (W₀ : Matrix (Fin n) (Fin ℓ) ℝ) (j : Fin (k + 1)) :
    F.prd (V j) (rbaMgsFinalRes F V W₀) = 0 := by
  rw [rbaMgsFinalRes_def, prd_rbaMgsRes_of_orthonormal F hV W₀ (Fin.last (k + 1)) j]
  have hlt : ¬ (k + 1 ≤ (j : ℕ)) := not_le.mpr j.isLt
  simp [hlt]

/-! ### Unified Step-by-Step RBA Recursion (Algorithm 4, Arnoldi Branch) -/

private noncomputable def rbaPrefix {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) :
    (k : ℕ) → Fin (k + 1) → Matrix (Fin n) (Fin ℓ) ℝ
  | 0 => fun _ ↦ F.normalize Ω
  | k + 1 =>
    let prev := rbaPrefix F A Ω k
    Fin.snoc (α := fun _ ↦ Matrix (Fin n) (Fin ℓ) ℝ) prev
      (F.normalize (rbaMgsFinalRes F prev (A * prev (Fin.last k))))

/-- The `k`-th block vector `V_{k+1} ∈ ℝ^{n × ℓ}` produced by Algorithm 4 (0-indexed: `rbaV 0` is
`V_1 = normalize Ω`). -/
noncomputable def rbaV {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin ℓ) ℝ :=
  rbaPrefix F A Ω k (Fin.last k)

private theorem rbaPrefix_apply {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ)
    (k : ℕ) (j : Fin (k + 1)) :
    rbaPrefix F A Ω k j = rbaV F A Ω j := by
  induction k with
  | zero =>
    have hj : j = 0 := Fin.eq_zero j
    subst hj; rfl
  | succ k ih =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j' =>
      simp only [rbaPrefix, Fin.snoc_castSucc, ih j', Fin.val_castSucc]

private theorem rbaPrefix_eq {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rbaPrefix F A Ω k = fun j : Fin (k + 1) ↦ rbaV F A Ω j :=
  funext (rbaPrefix_apply F A Ω k)

/-- The initial block vector `V_1` equals `F.normalize Ω`. -/
@[simp]
theorem rbaV_zero {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) :
    rbaV F A Ω 0 = F.normalize Ω := by rfl

/-- Residual block `W` after the inner MGS loop at step `k` of Algorithm 4. -/
noncomputable def rbaRes {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin ℓ) ℝ :=
  rbaMgsFinalRes F (fun j : Fin (k + 1) ↦ rbaV F A Ω j) (A * rbaV F A Ω k)

/-- Definitional unfolding of `rbaRes`. -/
theorem rbaRes_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rbaRes F A Ω k =
      rbaMgsFinalRes F (fun j : Fin (k + 1) ↦ rbaV F A Ω j) (A * rbaV F A Ω k) := by rfl

/-- Step recurrence `V_{k+2} = F.normalize (rbaRes k)`. -/
@[simp]
theorem rbaV_succ {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rbaV F A Ω (k + 1) = F.normalize (rbaRes F A Ω k) := by
  simp only [rbaV, rbaPrefix, Fin.snoc_last, rbaRes_def]
  congr 1
  rw [rbaPrefix_eq F A Ω k]
  rfl

/-- Upper-triangular/diagonal coefficient block `H_{j, k}` (`0 ≤ j ≤ k`) computed at step `k`. -/
noncomputable def rbaCoeff {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ)
    (k : ℕ) (j : Fin (k + 1)) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  rbaMgsCoeff F (fun i : Fin (k + 1) ↦ rbaV F A Ω i) (A * rbaV F A Ω k) j

/-- Definitional unfolding of `rbaCoeff`. -/
theorem rbaCoeff_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ)
    (k : ℕ) (j : Fin (k + 1)) :
    rbaCoeff F A Ω k j =
      rbaMgsCoeff F (fun i : Fin (k + 1) ↦ rbaV F A Ω i) (A * rbaV F A Ω k) j := by rfl

/-- Subdiagonal scaling block `H_{k+1, k} = N(W)` at step `k` of Algorithm 4. -/
noncomputable def rbaSubdiag {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  F.scale (rbaRes F A Ω k)

/-- Definitional unfolding of `rbaSubdiag`. -/
theorem rbaSubdiag_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rbaSubdiag F A Ω k = F.scale (rbaRes F A Ω k) := by rfl

/-- Step-`k` block Arnoldi identity: when `H_{k+1, k}` is invertible,
`A V_k = ∑_{j ≤ k} V_j H_{j,k} + V_{k+1} H_{k+1,k}`. -/
theorem rba_step_eq {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ)
    (hk : IsUnit (rbaSubdiag F A Ω k)) :
    A * rbaV F A Ω k =
      (∑ j : Fin (k + 1), rbaV F A Ω j * rbaCoeff F A Ω k j) +
        rbaV F A Ω (k + 1) * rbaSubdiag F A Ω k := by
  have hmgs := eq_sum_rbaMgsCoeff_add_finalRes F
    (fun i : Fin (k + 1) ↦ rbaV F A Ω i) (A * rbaV F A Ω k)
  rw [rbaV_succ, rbaSubdiag_def, F.normalize_mul_scale hk]
  simpa only [rbaCoeff_def, rbaRes_def] using hmgs

/-! ### Assembled Block Basis `𝒱_q` and Block Upper Hessenberg Matrices `ℋ_{q,q}`, `ℋ_q` -/

/-- Horizontal concatenation `𝒱_q = [V_1, …, V_q] ∈ ℝ^{n × qℓ}` of the first `q` RBA block
vectors. -/
noncomputable def rbaVMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    Matrix (Fin n) (Fin q × Fin ℓ) ℝ :=
  Matrix.of fun i (b, c) ↦ rbaV F A Ω b i c

/-- Definitional unfolding of `rbaVMat`. -/
theorem rbaVMat_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    rbaVMat F A Ω q = Matrix.of fun i (b, c) ↦ rbaV F A Ω b i c := by rfl

/-- Entry formula for `rbaVMat`. -/
@[simp]
theorem rbaVMat_apply {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (i : Fin n) (b : Fin q) (c : Fin ℓ) :
    rbaVMat F A Ω q i (b, c) = rbaV F A Ω b i c := by rfl

/-- Appending the next block vector `V_{q+1}` to `𝒱_q` yields `𝒱_{q+1}`. -/
theorem rbaVMat_succ {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    rbaVMat F A Ω (q + 1) = Matrix.blockAppendCol (rbaVMat F A Ω q) (rbaV F A Ω q) := by
  ext i ⟨b, c⟩
  induction b using Fin.lastCases with
  | last => simp [Matrix.blockAppendCol_apply_last]
  | cast b' => simp [Matrix.blockAppendCol_apply_castSucc]

/-- Extracting block `b` from `𝒱_q` via `Matrix.blockColProj` recovers `V_b`. -/
theorem rbaVMat_mul_blockColProj {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) (b : Fin q) :
    rbaVMat F A Ω q * Matrix.blockColProj q ℓ b ℝ = rbaV F A Ω b := by
  ext i c
  rw [Matrix.mul_blockColProj, rbaVMat_apply]

/-- Multiplying `𝒱_q` by the first canonical basis vector `e_1` extracts the first column of
`V_1`. -/
theorem rbaVMat_mulVec_single_zero {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) {q : ℕ}
    (hq : 0 < q) (hℓ : 0 < ℓ) :
    rbaVMat F A Ω q *ᵥ Pi.single ((⟨0, hq⟩ : Fin q), (⟨0, hℓ⟩ : Fin ℓ)) (1 : ℝ) =
      (rbaV F A Ω 0).col ⟨0, hℓ⟩ := by
  funext i
  simp [Matrix.mulVec_single, Matrix.col_apply, rbaVMat_apply]

/-- Leading `qℓ × qℓ` block upper Hessenberg matrix `ℋ_{q,q}` generated by Algorithm 4. -/
noncomputable def rbaHMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) ℝ :=
  Matrix.of fun (i, r) (j, c) ↦
    if h : (i : ℕ) ≤ (j : ℕ) then
      rbaCoeff F A Ω j ⟨i, Nat.lt_succ_of_le h⟩ r c
    else if (i : ℕ) = (j : ℕ) + 1 then
      rbaSubdiag F A Ω j r c
    else 0

/-- Definitional unfolding of `rbaHMat`. -/
theorem rbaHMat_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    rbaHMat F A Ω q = Matrix.of fun (i, r) (j, c) ↦
      if h : (i : ℕ) ≤ (j : ℕ) then
        rbaCoeff F A Ω j ⟨i, Nat.lt_succ_of_le h⟩ r c
      else if (i : ℕ) = (j : ℕ) + 1 then
        rbaSubdiag F A Ω j r c
      else 0 := by rfl

/-- Upper-triangular block entry of `rbaHMat` for `i ≤ j`. -/
theorem rbaHMat_apply_of_le {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    {i j : Fin q} (h : (i : ℕ) ≤ (j : ℕ)) (r c : Fin ℓ) :
    rbaHMat F A Ω q (i, r) (j, c) = rbaCoeff F A Ω j ⟨i, Nat.lt_succ_of_le h⟩ r c := by
  dsimp only [rbaHMat, Matrix.of_apply]
  rw [dite_eq_left h]

/-- Subdiagonal block entry of `rbaHMat` for `i = j + 1`. -/
theorem rbaHMat_apply_of_eq_succ {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    {i j : Fin q} (h : (i : ℕ) = (j : ℕ) + 1) (r c : Fin ℓ) :
    rbaHMat F A Ω q (i, r) (j, c) = rbaSubdiag F A Ω j r c := by
  have hnotle : ¬ ((i : ℕ) ≤ (j : ℕ)) := by omega
  dsimp only [rbaHMat, Matrix.of_apply]
  rw [dite_eq_right hnotle, ite_eq_left h]

/-- Strict sub-Hessenberg zero entries of `rbaHMat` for `j + 1 < i`. -/
theorem rbaHMat_apply_of_gt_succ {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    {i j : Fin q} (h : (j : ℕ) + 1 < (i : ℕ)) (r c : Fin ℓ) :
    rbaHMat F A Ω q (i, r) (j, c) = 0 := by
  have h1 : ¬ ((i : ℕ) ≤ (j : ℕ)) := by omega
  have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  dsimp only [rbaHMat, Matrix.of_apply]
  rw [dite_eq_right h1, ite_eq_right h2]

/-- The rectangular `(q + 1)ℓ × qℓ` block upper Hessenberg matrix `ℋ_q` extending `ℋ_{q,q}` by
the bottom subdiagonal block `H_{q+1, q}`. -/
noncomputable def rbaHRect {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    Matrix (Fin (q + 1) × Fin ℓ) (Fin q × Fin ℓ) ℝ :=
  Matrix.blockExtendHessenberg (rbaHMat F A Ω q) (rbaSubdiag F A Ω (q - 1))

/-- Definitional unfolding of `rbaHRect`. -/
theorem rbaHRect_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    rbaHRect F A Ω q =
      Matrix.blockExtendHessenberg (rbaHMat F A Ω q) (rbaSubdiag F A Ω (q - 1)) := by rfl

/-! ### Core RBA Structural Theorems -/

/-- `rbaHMat F A Ω q` is block upper Hessenberg. -/
theorem isBlockHessenberg_rbaHMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    (rbaHMat F A Ω q).IsBlockHessenberg := by
  rw [Matrix.isBlockHessenberg_iff]
  intro i j r c hij
  exact rbaHMat_apply_of_gt_succ F A Ω q hij r c

/-- `prd`-orthonormality of the generated RBA block vectors `V_1, …, V_{q+1}` in the absence of
breakdown (`N(Ω)` and all `H_{k+1, k}` for `k < q` invertible). -/
theorem rbaV_orthonormal {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rbaSubdiag F A Ω k)) :
    ∀ {i j : ℕ}, i ≤ q → j ≤ q →
      F.prd (rbaV F A Ω i) (rbaV F A Ω j) = if i = j then 1 else 0 := by
  induction q with
  | zero =>
    intro i j hi hj
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hi0 hj0
    simp only [rbaV_zero, ↓reduceIte]
    exact (F.isNormalized_def _).mp (F.isNormalized_normalize hΩ)
  | succ q ih =>
    have ih' : ∀ {i j : ℕ}, i ≤ q → j ≤ q →
        F.prd (rbaV F A Ω i) (rbaV F A Ω j) = if i = j then 1 else 0 :=
      ih (fun k hk ↦ hsub k (Nat.lt_succ_of_lt hk))
    have hVfin : ∀ a b : Fin (q + 1),
        F.prd (rbaV F A Ω a) (rbaV F A Ω b) = if a = b then 1 else 0 := by
      intro a b
      rw [ih' (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt)]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
        simp [hab, hne]
    have hlast : IsUnit (F.scale (rbaRes F A Ω q)) := hsub q (Nat.lt_succ_self q)
    have horth : ∀ i ≤ q, F.prd (rbaV F A Ω i) (rbaV F A Ω (q + 1)) = 0 := by
      intro i hi
      rw [rbaV_succ]
      apply F.prd_normalize_eq_zero _ hlast
      exact prd_rbaMgsFinalRes_eq_zero F hVfin (A * rbaV F A Ω q) ⟨i, Nat.lt_succ_of_le hi⟩
    intro i j hi hj
    rcases Nat.lt_or_eq_of_le hi with hi' | rfl
    · rcases Nat.lt_or_eq_of_le hj with hj' | rfl
      · exact ih' (Nat.lt_succ_iff.mp hi') (Nat.lt_succ_iff.mp hj')
      · have hne : i ≠ q + 1 := Nat.ne_of_lt hi'
        rw [ite_eq_right hne]
        exact horth i (Nat.lt_succ_iff.mp hi')
    · rcases Nat.lt_or_eq_of_le hj with hj' | rfl
      · have hne : q + 1 ≠ j := Nat.ne_of_gt hj'
        rw [ite_eq_right hne, ← F.prd_transpose, horth j (Nat.lt_succ_iff.mp hj'),
          Matrix.transpose_zero]
      · rw [ite_eq_left rfl, rbaV_succ]
        exact (F.isNormalized_def _).mp (F.isNormalized_normalize hlast)

/-- In the absence of breakdown, the MGS coefficients satisfy `H_{j,k} = prd(V_j, A V_k)`. -/
theorem rbaCoeff_eq_prd {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rbaSubdiag F A Ω k))
    {k : ℕ} (hk : k < q) (j : Fin (k + 1)) :
    rbaCoeff F A Ω k j = F.prd (rbaV F A Ω j) (A * rbaV F A Ω k) := by
  have horth : ∀ {a b : ℕ}, a ≤ q → b ≤ q →
      F.prd (rbaV F A Ω a) (rbaV F A Ω b) = if a = b then 1 else 0 :=
    rbaV_orthonormal F A Ω q hΩ hsub
  have hVfin : ∀ a b : Fin (k + 1),
      F.prd (rbaV F A Ω a) (rbaV F A Ω b) = if a = b then 1 else 0 := by
    intro a b
    rw [horth (by omega : (a : ℕ) ≤ q) (by omega : (b : ℕ) ≤ q)]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
      simp [hab, hne]
  exact rbaMgsCoeff_eq_prd_of_orthonormal F hVfin (A * rbaV F A Ω k) j

/-- Unified block Arnoldi relation:
`A 𝒱_q = 𝒱_q ℋ_{q,q} + V_{q+1} H_{q+1,q} E_qᵀ` (generalizing `\eqref{RBArelation}`). -/
theorem rba_relation {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hsub : ∀ k < q, IsUnit (rbaSubdiag F A Ω k)) :
    A * rbaVMat F A Ω q =
      rbaVMat F A Ω q * rbaHMat F A Ω q +
        rbaV F A Ω q * rbaSubdiag F A Ω (q - 1) * (Matrix.lastBlockProj q ℓ ℝ)ᵀ := by
  ext i ⟨j, c⟩
  have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact j.elim0
  have hstep := congrFun (congrFun (rba_step_eq F A Ω j (hsub j j.isLt)) i) c
  have hlhs : (A * rbaVMat F A Ω q) i (j, c) = (A * rbaV F A Ω j) i c := by
    simp [Matrix.mul_apply, rbaVMat_apply]
  rw [hlhs, hstep]
  have hVH : (rbaVMat F A Ω q * rbaHMat F A Ω q) i (j, c) =
      ∑ b : Fin q,
        if h : (b : ℕ) ≤ (j : ℕ) then
          (rbaV F A Ω b * rbaCoeff F A Ω j ⟨b, Nat.lt_succ_of_le h⟩) i c
        else if (b : ℕ) = (j : ℕ) + 1 then
          (rbaV F A Ω b * rbaSubdiag F A Ω j) i c
        else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hbj : (b : ℕ) ≤ (j : ℕ)
    · rw [dite_eq_left hbj, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [rbaVMat_apply, rbaHMat_apply_of_le F A Ω q hbj]
    · rw [dite_eq_right hbj]
      by_cases hsucc : (b : ℕ) = (j : ℕ) + 1
      · rw [ite_eq_left hsucc, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [rbaVMat_apply, rbaHMat_apply_of_eq_succ F A Ω q hsucc]
      · rw [ite_eq_right hsucc]
        have hgt : (j : ℕ) + 1 < (b : ℕ) := by omega
        exact Finset.sum_eq_zero fun r _ ↦ by
          rw [rbaHMat_apply_of_gt_succ F A Ω q hgt, mul_zero]
  have hsum_le :
      (∑ b : Fin q,
        if h : (b : ℕ) ≤ (j : ℕ) then
          (rbaV F A Ω b * rbaCoeff F A Ω j ⟨b, Nat.lt_succ_of_le h⟩) i c
        else 0) =
      ∑ k : Fin (j + 1), (rbaV F A Ω k * rbaCoeff F A Ω j k) i c := by
    rw [← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.filter fun b : Fin q ↦ (b : ℕ) ≤ (j : ℕ)))]
    · symm
      refine Finset.sum_bij
        (fun k _ ↦ (⟨k, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) j.isLt⟩ : Fin q))
        ?_ ?_ ?_ ?_
      · intro k _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp k.isLt⟩
      · intro k₁ _ k₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro b hb
        have hbj : (b : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hb).2
        exact ⟨⟨b, Nat.lt_succ_of_le hbj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro k _
        have hkj : (k : ℕ) ≤ (j : ℕ) := Nat.lt_succ_iff.mp k.isLt
        simp [hkj]
    · intro b _ hb
      have hnot : ¬ ((b : ℕ) ≤ (j : ℕ)) := by
        simpa [Finset.mem_filter] using hb
      simp [hnot]
  have hsum_succ :
      (∑ b : Fin q,
        if (b : ℕ) = (j : ℕ) + 1 then (rbaV F A Ω b * rbaSubdiag F A Ω j) i c else 0) =
      if (j : ℕ) + 1 < q then (rbaV F A Ω ((j : ℕ) + 1) * rbaSubdiag F A Ω j) i c else 0 := by
    by_cases hj1 : (j : ℕ) + 1 < q
    · rw [ite_eq_left hj1, Finset.sum_eq_single (⟨(j : ℕ) + 1, hj1⟩ : Fin q)]
      · simp
      · intro b _ hb
        have hne : (b : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hb (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hj1]
      exact Finset.sum_eq_zero fun b _ ↦ by
        have hne : (b : ℕ) ≠ (j : ℕ) + 1 := by omega
        simp [hne]
  have hsplit :
      (∑ b : Fin q,
        if h : (b : ℕ) ≤ (j : ℕ) then
          (rbaV F A Ω b * rbaCoeff F A Ω j ⟨b, Nat.lt_succ_of_le h⟩) i c
        else if (b : ℕ) = (j : ℕ) + 1 then
          (rbaV F A Ω b * rbaSubdiag F A Ω j) i c
        else 0) =
      (∑ b : Fin q,
        if h : (b : ℕ) ≤ (j : ℕ) then
          (rbaV F A Ω b * rbaCoeff F A Ω j ⟨b, Nat.lt_succ_of_le h⟩) i c
        else 0) +
      (∑ b : Fin q,
        if (b : ℕ) = (j : ℕ) + 1 then
          (rbaV F A Ω b * rbaSubdiag F A Ω j) i c
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hbj : (b : ℕ) ≤ (j : ℕ)
    · have hne : (b : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [hbj, hne]
    · simp [hbj]
  have htail :
      (rbaV F A Ω q * rbaSubdiag F A Ω (q - 1) * (Matrix.lastBlockProj q ℓ ℝ)ᵀ) i (j, c) =
      if (j : ℕ) = q - 1 then (rbaV F A Ω q * rbaSubdiag F A Ω (q - 1)) i c else 0 := by
    rw [Matrix.mul_apply, Matrix.lastBlockProj_def]
    simp only [hq, ↓reduceDIte]
    by_cases hj : (j : ℕ) = q - 1
    · have hjfin : j = ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ := Fin.ext hj
      simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single c]
      · simp [Matrix.blockColProj_apply, hjfin]
      · intro k _ hk; simp [Matrix.blockColProj_apply, Ne.symm hk]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hne : j ≠ ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ := fun h ↦ hj (congrArg Fin.val h)
        simp [Matrix.blockColProj_apply, hne]
  simp only [Matrix.add_apply]
  rw [hVH, hsplit, hsum_le, hsum_succ, htail, Matrix.sum_apply]
  by_cases hj1 : (j : ℕ) + 1 < q
  · have hne : (j : ℕ) ≠ q - 1 := by omega
    rw [ite_eq_left hj1, ite_eq_right hne, add_zero]
  · have hlast : (j : ℕ) = q - 1 := by omega
    have hjq : (j : ℕ) + 1 = q := by omega
    rw [ite_eq_right hj1, ite_eq_left hlast, add_zero]
    congr 1
    rw [hjq, ← hlast]

/-- Appended block Arnoldi relation `A 𝒱_q = [𝒱_q, V_{q+1}] ℋ_q`
(`\eqref{RBArelation}` and `\eqref{RBArelation long}`). -/
theorem rba_relation_append {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hsub : ∀ k < q, IsUnit (rbaSubdiag F A Ω k)) :
    A * rbaVMat F A Ω q =
      Matrix.blockAppendCol (rbaVMat F A Ω q) (rbaV F A Ω q) *
        Matrix.blockExtendHessenberg (rbaHMat F A Ω q) (rbaSubdiag F A Ω (q - 1)) := by
  rw [Matrix.blockAppendCol_mul_blockExtendHessenberg, rba_relation F A Ω q hsub]

/-- Compact form `A 𝒱_q = 𝒱_{q+1} ℋ_q` of the unified block Arnoldi relation. -/
theorem rba_relation_rect {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hsub : ∀ k < q, IsUnit (rbaSubdiag F A Ω k)) :
    A * rbaVMat F A Ω q = rbaVMat F A Ω (q + 1) * rbaHRect F A Ω q := by
  rw [rbaVMat_succ, rbaHRect_def, rba_relation_append F A Ω q hsub]

/-! ### Specializations: Classical (`RCBA`), Global (`RGBA`), Loop-Interchange (`RLBA`) -/

/-- For the classical method (`RCBA`), the basis matrix `𝒱_q` has orthonormal columns. -/
theorem rcba_vMat_isUnitaryCols {n ℓ : ℕ} (hℓn : ℓ ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hΩ : IsUnit ((classicalFramework hℓn).scale Ω))
    (hsub : ∀ k < q, IsUnit (rbaSubdiag (classicalFramework hℓn) A Ω k)) :
    (rbaVMat (classicalFramework hℓn) A Ω q).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  have horth : ∀ {a b : ℕ}, a ≤ q → b ≤ q →
      (classicalFramework hℓn).prd (rbaV (classicalFramework hℓn) A Ω a)
        (rbaV (classicalFramework hℓn) A Ω b) = if a = b then 1 else 0 :=
    rbaV_orthonormal (classicalFramework hℓn) A Ω q hΩ hsub
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  have hmul :
      ((rbaVMat (classicalFramework hℓn) A Ω q)ᴴ *
        rbaVMat (classicalFramework hℓn) A Ω q) (b₁, c₁) (b₂, c₂) =
      ((classicalFramework hℓn).prd
        (rbaV (classicalFramework hℓn) A Ω b₁)
        (rbaV (classicalFramework hℓn) A Ω b₂)) c₁ c₂ := by
    simp [Matrix.mul_apply, rbaVMat_apply]
  rw [hmul, horth (Nat.le_of_lt b₁.isLt) (Nat.le_of_lt b₂.isLt)]
  by_cases hb : b₁ = b₂
  · subst hb
    simp [Matrix.one_apply]
  · have hne : (b₁ : ℕ) ≠ (b₂ : ℕ) := fun h ↦ hb (Fin.ext h)
    have hpne : (b₁, c₁) ≠ (b₂, c₂) := fun h ↦ hb (Prod.mk.inj h).1
    simp [hne, hpne]

/-- For the classical method (`RCBA`), Algorithm 1 produces a canonical
`Matrix.IsBlockArnoldiDecomp`. -/
theorem rcba_isBlockArnoldiDecomp {n ℓ : ℕ} (hℓn : ℓ ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hΩ : IsUnit ((classicalFramework hℓn).scale Ω))
    (hsub : ∀ k < q, IsUnit (rbaSubdiag (classicalFramework hℓn) A Ω k)) :
    A.IsBlockArnoldiDecomp
      (rbaVMat (classicalFramework hℓn) A Ω q)
      (rbaHMat (classicalFramework hℓn) A Ω q)
      (rbaV (classicalFramework hℓn) A Ω q)
      (rbaSubdiag (classicalFramework hℓn) A Ω (q - 1)) := by
  rw [Matrix.isBlockArnoldiDecomp_iff]
  have horth : ∀ {a b : ℕ}, a ≤ q → b ≤ q →
      (classicalFramework hℓn).prd (rbaV (classicalFramework hℓn) A Ω a)
        (rbaV (classicalFramework hℓn) A Ω b) = if a = b then 1 else 0 :=
    rbaV_orthonormal (classicalFramework hℓn) A Ω q hΩ hsub
  refine ⟨rcba_vMat_isUnitaryCols hℓn A Ω q hΩ hsub, ?_, ?_,
    isBlockHessenberg_rbaHMat _ A Ω q, rba_relation _ A Ω q hsub⟩
  · rw [Matrix.isUnitaryCols_iff]
    have hqq := horth (le_refl q) (le_refl q)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hqq
  · ext ⟨b, c₁⟩ c₂
    have hmul :
        ((rbaVMat (classicalFramework hℓn) A Ω q)ᴴ *
          rbaV (classicalFramework hℓn) A Ω q) (b, c₁) c₂ =
        ((classicalFramework hℓn).prd
          (rbaV (classicalFramework hℓn) A Ω b)
          (rbaV (classicalFramework hℓn) A Ω q)) c₁ c₂ := by
      simp [Matrix.mul_apply, rbaVMat_apply]
    rw [hmul, horth (Nat.le_of_lt b.isLt) (le_refl q), ite_eq_right (Nat.ne_of_lt b.isLt)]
    rfl

/-- For the classical method (`RCBA`), every subdiagonal block `H_{k+1, k}` is upper triangular. -/
theorem rcba_subdiag_isUpperTriangular {n ℓ : ℕ} (hℓn : ℓ ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    (rbaSubdiag (classicalFramework hℓn) A Ω k).IsUpperTriangular := by
  rw [rbaSubdiag_def]
  exact classicalFramework_scale_isUpperTriangular hℓn _

/-- For the global method (`RGBA`), the generated block vectors are F-orthonormal
(`\eqref{fOrthog}`). -/
theorem rgba_fOrthonormal {n ℓ : ℕ} (hℓ : 0 < ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hΩ : IsUnit ((globalFramework n ℓ).scale Ω))
    (hsub : ∀ k < q, IsUnit (rbaSubdiag (globalFramework n ℓ) A Ω k))
    {i j : ℕ} (hi : i ≤ q) (hj : j ≤ q) :
    frobInner (rbaV (globalFramework n ℓ) A Ω i) (rbaV (globalFramework n ℓ) A Ω j) =
      if i = j then 1 else 0 := by
  have h := rbaV_orthonormal (globalFramework n ℓ) A Ω q hΩ hsub hi hj
  have h00 := congrFun (congrFun h ⟨0, hℓ⟩) ⟨0, hℓ⟩
  rw [globalFramework_prd] at h00
  by_cases hij : i = j
  · subst hij; simpa using h00
  · simpa [hij] using h00

/-- For the global method (`RGBA`), the upper blocks satisfy
`H_{j, k} = trace(V_jᵀ A V_k) I_ℓ` (`\eqref{globalProduct}`). -/
theorem rgba_coeff_eq {n ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hΩ : IsUnit ((globalFramework n ℓ).scale Ω))
    (hsub : ∀ k < q, IsUnit (rbaSubdiag (globalFramework n ℓ) A Ω k))
    {k : ℕ} (hk : k < q) (j : Fin (k + 1)) :
    rbaCoeff (globalFramework n ℓ) A Ω k j =
      ((rbaV (globalFramework n ℓ) A Ω j)ᵀ * A *
        rbaV (globalFramework n ℓ) A Ω k).trace • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) := by
  rw [rbaCoeff_eq_prd (globalFramework n ℓ) A Ω q hΩ hsub hk j, globalFramework_prd,
    frobInner_def, Matrix.mul_assoc]

/-- For the loop-interchange method (`RLBA`), corresponding columns across block vectors are
orthonormal. -/
theorem rlba_colOrthonormal {n ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hΩ : IsUnit ((loopInterchangeFramework n ℓ).scale Ω))
    (hsub : ∀ k < q, IsUnit (rbaSubdiag (loopInterchangeFramework n ℓ) A Ω k))
    {i j : ℕ} (hi : i ≤ q) (hj : j ≤ q) (c : Fin ℓ) :
    dotProduct ((rbaV (loopInterchangeFramework n ℓ) A Ω i).col c)
      ((rbaV (loopInterchangeFramework n ℓ) A Ω j).col c) =
      if i = j then 1 else 0 := by
  have h := rbaV_orthonormal (loopInterchangeFramework n ℓ) A Ω q hΩ hsub hi hj
  have hcc := congrFun (congrFun h c) c
  rw [loopInterchangeFramework_prd] at hcc
  have hdot :
      dotProduct ((rbaV (loopInterchangeFramework n ℓ) A Ω i).col c)
        ((rbaV (loopInterchangeFramework n ℓ) A Ω j).col c) =
      ((rbaV (loopInterchangeFramework n ℓ) A Ω i)ᵀ *
        rbaV (loopInterchangeFramework n ℓ) A Ω j) c c := by
    simp [dotProduct, Matrix.mul_apply, Matrix.col_apply]
  rw [hdot]
  by_cases hij : i = j
  · subst hij; simpa using hcc
  · simpa [hij] using hcc

/-- For the loop-interchange method (`RLBA`), the upper blocks satisfy
`H_{j, k} = diag(V_jᵀ A V_k)` (`\eqref{loopProduct}`). -/
theorem rlba_coeff_eq {n ℓ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hΩ : IsUnit ((loopInterchangeFramework n ℓ).scale Ω))
    (hsub : ∀ k < q, IsUnit (rbaSubdiag (loopInterchangeFramework n ℓ) A Ω k))
    {k : ℕ} (hk : k < q) (j : Fin (k + 1)) :
    rbaCoeff (loopInterchangeFramework n ℓ) A Ω k j =
      Matrix.diagonal (Matrix.diag
        ((rbaV (loopInterchangeFramework n ℓ) A Ω j)ᵀ * A *
          rbaV (loopInterchangeFramework n ℓ) A Ω k)) := by
  rw [rbaCoeff_eq_prd (loopInterchangeFramework n ℓ) A Ω q hΩ hsub hk j,
    loopInterchangeFramework_prd, Matrix.mul_assoc]

/-! ### Block Krylov Subspace Basis Theorem -/

private theorem col_mul_mem_of_cols_mem {n ℓ : ℕ} {U : Submodule ℝ (Fin n → ℝ)}
    {M : Matrix (Fin n) (Fin ℓ) ℝ} (hM : ∀ c : Fin ℓ, M.col c ∈ U)
    (C : Matrix (Fin ℓ) (Fin ℓ) ℝ) (c : Fin ℓ) :
    (M * C).col c ∈ U := by
  have hcol : (M * C).col c = ∑ r : Fin ℓ, C r c • M.col r := by
    funext i
    simp [Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [hcol]
  exact U.sum_mem fun r _ ↦ U.smul_mem (C r c) (hM r)

private theorem rbaV_col_mem_span_rbaVMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ)
    {q b : ℕ} (hb : b < q) (c : Fin ℓ) :
    (rbaV F A Ω b).col c ∈ Submodule.span ℝ (Set.range (rbaVMat F A Ω q).col) := by
  apply Submodule.subset_span
  refine ⟨(⟨b, hb⟩, c), ?_⟩
  funext i
  simp [Matrix.col_apply, rbaVMat_apply]

private theorem span_col_rbaVMat_succ_eq_blockKrylovSubspace {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (m : ℕ)
    (hsub : ∀ k < m, IsUnit (rbaSubdiag F A Ω k)) :
    Submodule.span ℝ (Set.range (rbaVMat F A Ω (m + 1)).col) =
      A.blockKrylovSubspace (rbaV F A Ω 0) (m + 1) := by
  induction m with
  | zero =>
    rw [Matrix.blockKrylovSubspace_one]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨b, c⟩, rfl⟩
      have hb : b = 0 := Fin.eq_zero b
      subst hb
      apply Submodule.subset_span
      refine ⟨c, ?_⟩
      funext i; simp [Matrix.col_apply, rbaVMat_apply]
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      exact rbaV_col_mem_span_rbaVMat F A Ω Nat.zero_lt_one c
  | succ m ih =>
    have ih' := ih (fun k hk ↦ hsub k (Nat.lt_succ_of_lt hk))
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨b, c⟩, rfl⟩
      have hcol : (rbaVMat F A Ω (m + 2)).col (b, c) = (rbaV F A Ω b).col c := by
        funext i; simp [Matrix.col_apply, rbaVMat_apply]
      rw [hcol]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp b.isLt) with hb | hb
      · have hmem : (rbaV F A Ω b).col c ∈ A.blockKrylovSubspace (rbaV F A Ω 0) (m + 1) := by
          rw [← ih']
          exact rbaV_col_mem_span_rbaVMat F A Ω hb c
        exact Matrix.blockKrylovSubspace_mono A (rbaV F A Ω 0) (Nat.le_succ _) hmem
      · rw [hb, rbaV_succ, BlockFramework.normalize_def]
        apply col_mul_mem_of_cols_mem
        intro r
        have hmgs := eq_sum_rbaMgsCoeff_add_finalRes F
          (fun j : Fin (m + 1) ↦ rbaV F A Ω j) (A * rbaV F A Ω m)
        have hres : rbaRes F A Ω m =
            A * rbaV F A Ω m -
              ∑ j : Fin (m + 1), rbaV F A Ω j * rbaCoeff F A Ω m j := by
          rw [rbaRes_def]
          exact eq_sub_of_add_eq' hmgs.symm
        rw [hres]
        have hcol_sub :
            (A * rbaV F A Ω m -
              ∑ j : Fin (m + 1), rbaV F A Ω j * rbaCoeff F A Ω m j).col r =
            A.mulVecLin ((rbaV F A Ω m).col r) -
              ∑ j : Fin (m + 1), (rbaV F A Ω j * rbaCoeff F A Ω m j).col r := by
          funext i
          simp [Matrix.col_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Matrix.sum_apply, Finset.sum_apply]
        rw [hcol_sub]
        apply Submodule.sub_mem
        · rw [Matrix.blockKrylovSubspace_succ_eq_sup]
          apply Submodule.mem_sup_right
          refine ⟨(rbaV F A Ω m).col r, ?_, rfl⟩
          rw [← ih']
          exact rbaV_col_mem_span_rbaVMat F A Ω (Nat.lt_succ_self m) r
        · apply Submodule.sum_mem
          intro j _
          apply col_mul_mem_of_cols_mem
          intro c'
          have hmem : (rbaV F A Ω j).col c' ∈ A.blockKrylovSubspace (rbaV F A Ω 0) (m + 1) := by
            rw [← ih']
            exact rbaV_col_mem_span_rbaVMat F A Ω j.isLt c'
          exact Matrix.blockKrylovSubspace_mono A (rbaV F A Ω 0) (Nat.le_succ _) hmem
    · rw [Matrix.blockKrylovSubspace_succ_eq_sup, sup_le_iff]
      constructor
      · rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        exact rbaV_col_mem_span_rbaVMat F A Ω (Nat.zero_lt_succ _) c
      · rw [← ih', Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨⟨b, c⟩, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        have hcol : A.mulVecLin ((rbaVMat F A Ω (m + 1)).col (b, c)) =
            (A * rbaV F A Ω b).col c := by
          funext i
          simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply, rbaVMat_apply]
        rw [hcol, rba_step_eq F A Ω b (hsub b b.isLt)]
        have hcol_add :
            ((∑ j : Fin (b + 1), rbaV F A Ω j * rbaCoeff F A Ω b j) +
              rbaV F A Ω (b + 1) * rbaSubdiag F A Ω b).col c =
            (∑ j : Fin (b + 1), (rbaV F A Ω j * rbaCoeff F A Ω b j).col c) +
              (rbaV F A Ω (b + 1) * rbaSubdiag F A Ω b).col c := by
          funext i
          simp [Matrix.col_apply, Matrix.sum_apply, Finset.sum_apply]
        rw [hcol_add]
        apply Submodule.add_mem
        · apply Submodule.sum_mem
          intro j _
          apply col_mul_mem_of_cols_mem
          intro c'
          exact rbaV_col_mem_span_rbaVMat F A Ω (by omega : (j : ℕ) < m + 2) c'
        · apply col_mul_mem_of_cols_mem
          intro c'
          exact rbaV_col_mem_span_rbaVMat F A Ω (Nat.succ_lt_succ b.isLt) c'

/-- Block Krylov subspace basis theorem (Section 2.1): in the absence of breakdown, the columns of
`𝒱_q = [V_1, …, V_q]` span the block Krylov subspace `K_q(A, V_1)`. -/
theorem span_col_rbaVMat_eq_blockKrylovSubspace {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hsub : ∀ k < q, IsUnit (rbaSubdiag F A Ω k)) :
    Submodule.span ℝ (Set.range (rbaVMat F A Ω q).col) =
      A.blockKrylovSubspace (rbaV F A Ω 0) q := by
  cases q with
  | zero =>
    rw [Matrix.blockKrylovSubspace_zero, Submodule.span_eq_bot]
    rintro _ ⟨⟨b, _⟩, _⟩
    exact b.elim0
  | succ m =>
    exact span_col_rbaVMat_succ_eq_blockKrylovSubspace F A Ω m
      (fun k hk ↦ hsub k (Nat.lt_succ_of_lt hk))

end

end Papers.arxiv_2608_13714
