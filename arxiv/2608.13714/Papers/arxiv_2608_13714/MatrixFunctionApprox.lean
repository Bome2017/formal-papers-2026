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

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2608_13714.BlockArnoldi
public import Papers.arxiv_2608_13714.BlockLanczos

/-!
# Matrix Function Approximation, Algorithm 4, Theorem 1, and RDBI

This module formalizes the remaining core mathematical results of Kane–Onisk–Reichel–Rodriguez
(`arXiv:2608.13714`, Sections 2.3, 3, and 4) under standard Lean axioms:

- **Symmetry equivalence (Section 2.3)**: for symmetric `A`, the three-term Randomized Block
  Lanczos (RBL) recurrence produces the exact same orthonormal basis blocks `V_k`, subdiagonal
  blocks `H_{k+1,k}`, and projected matrix `ℋ_{q,q}` as Randomized Block Arnoldi (RBA), proving
  that `ℋ_{q,q}` is symmetric and block tridiagonal.
- **Unified Algorithm 4 (`rbkVMat`, `rbkHMat`)**: branches on `A.IsSymm` to select RBL vs. RBA
  and satisfies the unified block Krylov relation.
- **Theorem 1 (`\label{globalprf}`, eq. `\eqref{proj_fab}`)**: exactness of the projected
  approximation `p(A) b = 𝒱_q p(ℋ_{q,q}) e_1 ξ` for every monomial and polynomial of degree
  `< q`, specialized to all six Table 1 methods (`RCBA`, `RCBL`, `RGBA`, `RGBL`, `RLBA`, `RLBL`),
  using the sharply repaired global scaling `ξ = ‖Ω_ℓ‖_F`.
- **Section 4 RDBI (`rdbi`)**: definition, nonnegativity, scaling invariance, and exact vanishing
  for polynomials of degree `< q`.
-/

namespace Papers.arxiv_2608_13714

open Matrix BigOperators Polynomial

public section

/-! ### Symmetry Equivalence: RBL Coincides with RBA for Symmetric `A` -/

private theorem rbl_prd_mul_eq_zero_of_lt {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k))
    {j k : ℕ} (hk : k ≤ q) (hjk : j + 1 < k) :
    F.prd (rblV F A Ω j) (A * rblV F A Ω k) = 0 := by
  have horth : ∀ {a b : ℕ}, a ≤ q → b ≤ q →
      F.prd (rblV F A Ω a) (rblV F A Ω b) = if a = b then 1 else 0 :=
    rblV_orthonormal F A Ω q hA hΩ hsub
  rw [F.prd_mul_right_symm hA, rbl_step_eq F A Ω j (hsub j (by omega))]
  rw [F.prd_add_right, F.prd_add_right]
  have h1 : F.prd (rblV F A Ω k)
      (if j = 0 then 0 else rblV F A Ω (j - 1) * (rblSubdiag F A Ω (j - 1))ᵀ) = 0 := by
    by_cases hj : j = 0
    · rw [ite_eq_left hj, F.prd_zero_right]
    · rw [ite_eq_right hj, rblSubdiag_def,
        F.prd_mul_right _ _ (F.isCoeff_transpose (F.isCoeff_scale _)),
        horth hk (by omega), ite_eq_right (by omega), Matrix.zero_mul]
  have h2 : F.prd (rblV F A Ω k) (rblV F A Ω j * rblDiag F A Ω j) = 0 := by
    rw [rblDiag_def, F.prd_mul_right _ _ (F.isCoeff_prd _ _), horth hk (by omega),
      ite_eq_right (by omega), Matrix.zero_mul]
  have h3 : F.prd (rblV F A Ω k) (rblV F A Ω (j + 1) * rblSubdiag F A Ω j) = 0 := by
    rw [rblSubdiag_def, F.prd_mul_right _ _ (F.isCoeff_scale _), horth hk (by omega),
      ite_eq_right (by omega), Matrix.zero_mul]
  rw [h1, h2, h3, zero_add, zero_add, Matrix.transpose_zero]

private theorem rbl_prd_mul_succ {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k))
    {j : ℕ} (hj : j < q) :
    F.prd (rblV F A Ω j) (A * rblV F A Ω (j + 1)) = rblSuperdiag F A Ω j := by
  have horth : ∀ {a b : ℕ}, a ≤ q → b ≤ q →
      F.prd (rblV F A Ω a) (rblV F A Ω b) = if a = b then 1 else 0 :=
    rblV_orthonormal F A Ω q hA hΩ hsub
  rw [F.prd_mul_right_symm hA, rbl_step_eq F A Ω j (hsub j hj)]
  rw [F.prd_add_right, F.prd_add_right]
  have h1 : F.prd (rblV F A Ω (j + 1))
      (if j = 0 then 0 else rblV F A Ω (j - 1) * (rblSubdiag F A Ω (j - 1))ᵀ) = 0 := by
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0, F.prd_zero_right]
    · rw [ite_eq_right hj0, rblSubdiag_def,
        F.prd_mul_right _ _ (F.isCoeff_transpose (F.isCoeff_scale _)),
        horth (by omega) (by omega), ite_eq_right (by omega), Matrix.zero_mul]
  have h2 : F.prd (rblV F A Ω (j + 1)) (rblV F A Ω j * rblDiag F A Ω j) = 0 := by
    rw [rblDiag_def, F.prd_mul_right _ _ (F.isCoeff_prd _ _), horth (by omega) (by omega),
      ite_eq_right (by omega), Matrix.zero_mul]
  have h3 : F.prd (rblV F A Ω (j + 1)) (rblV F A Ω (j + 1) * rblSubdiag F A Ω j) =
      rblSubdiag F A Ω j := by
    rw [rblSubdiag_def, F.prd_mul_right _ _ (F.isCoeff_scale _), horth (by omega) (by omega),
      ite_eq_left rfl, Matrix.one_mul]
  rw [h1, h2, h3, zero_add, zero_add, rblSuperdiag_def]

private theorem rbl_eq_rba_aux {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) :
    ∀ m ≤ q,
      (∀ i ≤ m, rblV F A Ω i = rbaV F A Ω i) ∧
      (∀ i < m, rblSubdiag F A Ω i = rbaSubdiag F A Ω i) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    rw [rblV_zero, rbaV_zero]
  | succ m ih =>
    intro hm
    obtain ⟨ihV, ihS⟩ := ih (Nat.le_of_succ_le hm)
    have hsub_rba : ∀ i < m, IsUnit (rbaSubdiag F A Ω i) := fun i hi ↦ by
      rw [← ihS i hi]; exact hsub i (Nat.lt_of_lt_of_le hi (Nat.le_of_succ_le hm))
    have hcoeff : ∀ j : Fin (m + 1),
        rbaCoeff F A Ω m j =
          if (j : ℕ) = m then rblDiag F A Ω m
          else if (j : ℕ) + 1 = m then rblSuperdiag F A Ω (m - 1)
          else 0 := by
      intro j
      have horth_rba : ∀ a b : Fin (m + 1),
          F.prd (rbaV F A Ω a) (rbaV F A Ω b) = if a = b then 1 else 0 := by
        intro a b
        have h := rbaV_orthonormal F A Ω m hΩ hsub_rba (Nat.le_of_lt_succ a.isLt)
          (Nat.le_of_lt_succ b.isLt)
        by_cases hab : a = b
        · subst hab; simpa using h
        · have hne : (a : ℕ) ≠ (b : ℕ) := fun heq ↦ hab (Fin.ext heq)
          rw [ite_eq_right hne] at h
          rw [ite_eq_right hab]; exact h
      rw [rbaCoeff_def, rbaMgsCoeff_eq_prd_of_orthonormal F horth_rba (A * rbaV F A Ω m) j,
        ← ihV j.val (Nat.le_of_lt_succ j.isLt), ← ihV m le_rfl]
      by_cases h1 : (j : ℕ) = m
      · rw [ite_eq_left h1, h1, rblDiag_eq_prd F A Ω q hA hΩ hsub (Nat.lt_of_succ_le hm)]
      · rw [ite_eq_right h1]
        by_cases h2 : (j : ℕ) + 1 = m
        · rw [ite_eq_left h2]
          have hjm : m - 1 = (j : ℕ) := by omega
          rw [hjm]
          have hsucc := rbl_prd_mul_succ F A Ω q hA hΩ hsub (by omega : (j : ℕ) < q)
          rwa [h2] at hsucc
        · rw [ite_eq_right h2]
          exact rbl_prd_mul_eq_zero_of_lt F A Ω q hA hΩ hsub (Nat.le_of_succ_le hm) (by omega)
    have hres_eq : rbaRes F A Ω m = rblRes F A Ω m := by
      have hmgs := eq_sum_rbaMgsCoeff_add_finalRes F
        (fun j : Fin (m + 1) ↦ rbaV F A Ω j) (A * rbaV F A Ω m)
      have hba : rbaRes F A Ω m =
          A * rbaV F A Ω m - ∑ j : Fin (m + 1), rbaV F A Ω j * rbaCoeff F A Ω m j := by
        rw [rbaRes_def]
        have hsum_eq :
            (∑ j : Fin (m + 1), rbaV F A Ω j * rbaCoeff F A Ω m j) =
              ∑ j : Fin (m + 1),
                rbaV F A Ω j * rbaMgsCoeff F (fun j ↦ rbaV F A Ω j) (A * rbaV F A Ω m) j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [rbaCoeff_def]
        rw [hsum_eq]
        exact eq_sub_of_add_eq' hmgs.symm
      rw [hba, ← ihV m le_rfl]
      cases m with
      | zero =>
        rw [Fin.sum_univ_one]
        have hc0 := hcoeff 0
        simp only [Fin.val_zero, ↓reduceIte] at hc0
        rw [hc0, Fin.val_zero, ← ihV 0 le_rfl, rblRes_def, rblPreRes_zero]
      | succ k =>
        have hsum :
            (∑ j : Fin (k + 2), rbaV F A Ω j * rbaCoeff F A Ω (k + 1) j) =
              rblV F A Ω k * rblSuperdiag F A Ω k +
                rblV F A Ω (k + 1) * rblDiag F A Ω (k + 1) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have hlow :
              (∑ j : Fin k, rbaV F A Ω j.castSucc.castSucc *
                rbaCoeff F A Ω (k + 1) j.castSucc.castSucc) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            rw [hcoeff j.castSucc.castSucc, Fin.val_castSucc, Fin.val_castSucc,
              ite_eq_right (by omega), ite_eq_right (by omega), Matrix.mul_zero]
          have hmid :
              rbaV F A Ω (Fin.last k).castSucc *
                rbaCoeff F A Ω (k + 1) (Fin.last k).castSucc =
                rblV F A Ω k * rblSuperdiag F A Ω k := by
            rw [hcoeff (Fin.last k).castSucc, Fin.val_castSucc, Fin.val_last,
              ite_eq_right (by omega), ite_eq_left rfl, Nat.add_sub_cancel,
              ← ihV k (by omega)]
          have htop :
              rbaV F A Ω (Fin.last (k + 1)) * rbaCoeff F A Ω (k + 1) (Fin.last (k + 1)) =
                rblV F A Ω (k + 1) * rblDiag F A Ω (k + 1) := by
            rw [hcoeff (Fin.last (k + 1)), Fin.val_last, ite_eq_left rfl, ← ihV (k + 1) le_rfl]
          rw [hlow, hmid, htop, zero_add]
        rw [hsum, rblRes_def, rblPreRes_succ, rblSuperdiag_def, sub_sub]
    have hsub_m : rblSubdiag F A Ω m = rbaSubdiag F A Ω m := by
      rw [rblSubdiag_def, rbaSubdiag_def, hres_eq]
    have hV_succ : rblV F A Ω (m + 1) = rbaV F A Ω (m + 1) := by
      rw [rblV_succ, rbaV_succ, hres_eq]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact ihV i (Nat.lt_succ_iff.mp hlt)
      · exact hV_succ
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact ihS i hlt
      · exact hsub_m

/-- For symmetric `A`, the RBL basis block `V_{k+1}` equals the RBA basis block `V_{k+1}`
for every `k ≤ q` (Section 2.3). -/
theorem rbl_eq_rba_V {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) {k : ℕ} (hk : k ≤ q) :
    rblV F A Ω k = rbaV F A Ω k :=
  (rbl_eq_rba_aux F A Ω q hA hΩ hsub q le_rfl).1 k hk

/-- For symmetric `A`, the RBL subdiagonal block `H_{k+2, k+1}` equals the RBA subdiagonal
block for every `k < q` (Section 2.3). -/
theorem rbl_eq_rba_subdiag {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) {k : ℕ} (hk : k < q) :
    rblSubdiag F A Ω k = rbaSubdiag F A Ω k :=
  (rbl_eq_rba_aux F A Ω q hA hΩ hsub q le_rfl).2 k hk

/-- For symmetric `A`, the RBL basis matrix `𝒱_q` equals the RBA basis matrix `𝒱_q`. -/
theorem rbl_eq_rba_vMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) :
    rblVMat F A Ω q = rbaVMat F A Ω q := by
  ext s ⟨b, c⟩
  rw [rblVMat_apply, rbaVMat_apply, rbl_eq_rba_V F A Ω q hA hΩ hsub (Nat.le_of_lt b.isLt)]

/-- For symmetric `A`, the RBL block tridiagonal matrix `ℋ_{q,q}` equals the RBA block upper
Hessenberg matrix `ℋ_{q,q}` (Section 2.3). -/
theorem rbl_eq_rba_tMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) :
    rblTMat F A Ω q = rbaHMat F A Ω q := by
  have hsub_rba : ∀ k < q, IsUnit (rbaSubdiag F A Ω k) := fun k hk ↦ by
    rw [← rbl_eq_rba_subdiag F A Ω q hA hΩ hsub hk]; exact hsub k hk
  ext ⟨i, r⟩ ⟨j, c⟩
  rw [rblTMat_apply]
  by_cases h1 : (i : ℕ) = (j : ℕ)
  · have hle : (i : ℕ) ≤ (j : ℕ) := le_of_eq h1
    rw [ite_eq_left h1, rbaHMat_apply_of_le F A Ω q hle r c,
      rbaCoeff_eq_prd F A Ω q hΩ hsub_rba j.isLt,
      ← rbl_eq_rba_V F A Ω q hA hΩ hsub (Nat.le_of_lt i.isLt),
      ← rbl_eq_rba_V F A Ω q hA hΩ hsub (Nat.le_of_lt j.isLt),
      h1, rblDiag_eq_prd F A Ω q hA hΩ hsub j.isLt]
  · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
    · rw [ite_eq_right h1, ite_eq_left h2, rbaHMat_apply_of_eq_succ F A Ω q h2 r c,
        rbl_eq_rba_subdiag F A Ω q hA hΩ hsub j.isLt]
    · by_cases h3 : (j : ℕ) = (i : ℕ) + 1
      · have hle : (i : ℕ) ≤ (j : ℕ) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
          rbaHMat_apply_of_le F A Ω q hle r c,
          rbaCoeff_eq_prd F A Ω q hΩ hsub_rba j.isLt,
          ← rbl_eq_rba_V F A Ω q hA hΩ hsub (Nat.le_of_lt i.isLt),
          ← rbl_eq_rba_V F A Ω q hA hΩ hsub (Nat.le_of_lt j.isLt),
          h3, rbl_prd_mul_succ F A Ω q hA hΩ hsub (by omega)]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        by_cases hle : (i : ℕ) ≤ (j : ℕ)
        · rw [rbaHMat_apply_of_le F A Ω q hle r c,
            rbaCoeff_eq_prd F A Ω q hΩ hsub_rba j.isLt,
            ← rbl_eq_rba_V F A Ω q hA hΩ hsub (Nat.le_of_lt i.isLt),
            ← rbl_eq_rba_V F A Ω q hA hΩ hsub (Nat.le_of_lt j.isLt),
            rbl_prd_mul_eq_zero_of_lt F A Ω q hA hΩ hsub (Nat.le_of_lt j.isLt) (by omega),
            Matrix.zero_apply]
        · rw [rbaHMat_apply_of_gt_succ F A Ω q (by omega) r c]

/-- When `A` is symmetric, the RBA Hessenberg matrix `ℋ_{q,q}` is symmetric. -/
theorem isSymm_rbaHMat_of_isSymm {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) :
    (rbaHMat F A Ω q).IsSymm := by
  rw [← rbl_eq_rba_tMat F A Ω q hA hΩ hsub]
  exact isSymm_rblTMat F A Ω q hA hΩ hsub

/-- When `A` is symmetric, the RBA Hessenberg matrix `ℋ_{q,q}` is block tridiagonal. -/
theorem isBlockTridiagonal_rbaHMat_of_isSymm {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hA : A.IsSymm) (hΩ : IsUnit (F.scale Ω))
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k)) :
    IsBlockTridiagonal (rbaHMat F A Ω q) := by
  rw [← rbl_eq_rba_tMat F A Ω q hA hΩ hsub]
  exact isBlockTridiagonal_rblTMat F A Ω q

/-! ### Algorithm 4: Unified Randomized Block Krylov (RBK) Dispatcher -/

/-- The `k`-th (0-indexed) basis block `V_{k+1}` produced by Algorithm 4 (RBL if `A` is symmetric,
otherwise RBA). -/
noncomputable def rbkV {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin ℓ) ℝ :=
  if A.IsSymm then rblV F A Ω k else rbaV F A Ω k

/-- Definitional unfolding of `rbkV`. -/
theorem rbkV_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rbkV F A Ω k = if A.IsSymm then rblV F A Ω k else rbaV F A Ω k := by rfl

/-- The `k`-th (0-indexed) subdiagonal block `H_{k+2, k+1}` produced by Algorithm 4. -/
noncomputable def rbkSubdiag {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  if A.IsSymm then rblSubdiag F A Ω k else rbaSubdiag F A Ω k

/-- Definitional unfolding of `rbkSubdiag`. -/
theorem rbkSubdiag_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (k : ℕ) :
    rbkSubdiag F A Ω k = if A.IsSymm then rblSubdiag F A Ω k else rbaSubdiag F A Ω k := by rfl

/-- Assembled basis matrix `𝒱_q = [V_1, …, V_q]` produced by Algorithm 4. -/
noncomputable def rbkVMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    Matrix (Fin n) (Fin q × Fin ℓ) ℝ :=
  if A.IsSymm then rblVMat F A Ω q else rbaVMat F A Ω q

/-- Definitional unfolding of `rbkVMat`. -/
theorem rbkVMat_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    rbkVMat F A Ω q = if A.IsSymm then rblVMat F A Ω q else rbaVMat F A Ω q := by rfl

/-- Projected matrix `ℋ_{q,q}` produced by Algorithm 4 (block tridiagonal for symmetric `A`,
block upper Hessenberg in general). -/
noncomputable def rbkHMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) ℝ :=
  if A.IsSymm then rblTMat F A Ω q else rbaHMat F A Ω q

/-- Definitional unfolding of `rbkHMat`. -/
theorem rbkHMat_def {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    rbkHMat F A Ω q = if A.IsSymm then rblTMat F A Ω q else rbaHMat F A Ω q := by rfl

/-- The Algorithm 4 projected matrix `ℋ_{q,q}` is always block upper Hessenberg. -/
theorem isBlockHessenberg_rbkHMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ) :
    (rbkHMat F A Ω q).IsBlockHessenberg := by
  rw [rbkHMat_def]
  by_cases hA : A.IsSymm
  · rw [ite_eq_left hA]; exact isBlockHessenberg_rblTMat F A Ω q
  · rw [ite_eq_right hA]; exact isBlockHessenberg_rbaHMat F A Ω q

/-- Unified block Krylov relation for Algorithm 4 (`A 𝒱_q = 𝒱_q ℋ_{q,q} + V_{q+1} H_{q+1,q} E_qᵀ`,
Theorem 1 hypothesis). -/
theorem rbk_relation {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hsub : ∀ k < q, IsUnit (rbkSubdiag F A Ω k)) :
    A * rbkVMat F A Ω q =
      rbkVMat F A Ω q * rbkHMat F A Ω q +
        rbkV F A Ω q * rbkSubdiag F A Ω (q - 1) * (Matrix.lastBlockProj q ℓ ℝ)ᵀ := by
  rw [rbkVMat_def, rbkHMat_def, rbkV_def, rbkSubdiag_def]
  by_cases hA : A.IsSymm
  · rw [ite_eq_left hA, ite_eq_left hA, ite_eq_left hA, ite_eq_left hA]
    apply rbl_relation F A Ω q
    intro k hk
    have h := hsub k hk
    rw [rbkSubdiag_def, ite_eq_left hA] at h
    exact h
  · rw [ite_eq_right hA, ite_eq_right hA, ite_eq_right hA, ite_eq_right hA]
    apply rba_relation F A Ω q
    intro k hk
    have h := hsub k hk
    rw [rbkSubdiag_def, ite_eq_right hA] at h
    exact h

/-- Algorithm 4 always yields the same basis matrix `𝒱_q` as RBA under non-breakdown. -/
theorem rbkVMat_eq_rbaVMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hΩ : IsUnit (F.scale Ω)) (hsub : ∀ k < q, IsUnit (rbkSubdiag F A Ω k)) :
    rbkVMat F A Ω q = rbaVMat F A Ω q := by
  rw [rbkVMat_def]
  by_cases hA : A.IsSymm
  · rw [ite_eq_left hA]
    refine rbl_eq_rba_vMat F A Ω q hA hΩ fun k hk ↦ ?_
    have h := hsub k hk; rw [rbkSubdiag_def, ite_eq_left hA] at h; exact h
  · rw [ite_eq_right hA]

/-- Algorithm 4 always yields the same projected matrix `ℋ_{q,q}` as RBA under non-breakdown. -/
theorem rbkHMat_eq_rbaHMat {n ℓ : ℕ} (F : BlockFramework n ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (q : ℕ)
    (hΩ : IsUnit (F.scale Ω)) (hsub : ∀ k < q, IsUnit (rbkSubdiag F A Ω k)) :
    rbkHMat F A Ω q = rbaHMat F A Ω q := by
  rw [rbkHMat_def]
  by_cases hA : A.IsSymm
  · rw [ite_eq_left hA]
    refine rbl_eq_rba_tMat F A Ω q hA hΩ fun k hk ↦ ?_
    have h := hsub k hk; rw [rbkSubdiag_def, ite_eq_left hA] at h; exact h
  · rw [ite_eq_right hA]

/-- First column of `rbkVMat` equals the first column of `V₁ = F.normalize Ω`. -/
theorem rbkVMat_mulVec_single_zero {n ℓ q : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    (F : BlockFramework n ℓ) (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ) :
    (rbkVMat F A Ω q).mulVec (Pi.single (⟨0, hq⟩, ⟨0, hℓ⟩) (1 : ℝ)) =
      (F.normalize Ω).col ⟨0, hℓ⟩ := by
  rw [rbkVMat_def]
  by_cases hA : A.IsSymm
  · rw [ite_eq_left hA, rblVMat_mulVec_single_zero F A Ω hq hℓ, rblV_zero]
  · rw [ite_eq_right hA, rbaVMat_mulVec_single_zero F A Ω hq hℓ, rbaV_zero]

/-! ### Theorem 1 (`\label{globalprf}`, eq. `\eqref{proj_fab}`): Exact Polynomial Approximation -/

/-- The first canonical basis vector `e₁ ∈ ℝ^{q ℓ}` with `1` at block `0`, column `0`. -/
def firstBlockVec (q ℓ : ℕ) (hq : 0 < q) (hℓ : 0 < ℓ) : Fin q × Fin ℓ → ℝ :=
  Pi.single (⟨0, hq⟩, ⟨0, hℓ⟩) 1

/-- Definitional unfolding of `firstBlockVec`. -/
theorem firstBlockVec_def (q ℓ : ℕ) (hq : 0 < q) (hℓ : 0 < ℓ) :
    firstBlockVec q ℓ hq hℓ = Pi.single (⟨0, hq⟩, ⟨0, hℓ⟩) 1 := by rfl

/-- Sparsity of powers of a block upper Hessenberg matrix acting on `e₁`: for every `j`,
`(H ^ j * e₁)` vanishes on every block `i > j`. -/
theorem blockHessenberg_pow_mulVec_apply_eq_zero {q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    {H : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) ℝ} (hH : H.IsBlockHessenberg) :
    ∀ (j : ℕ) (i : Fin q) (r : Fin ℓ), j < (i : ℕ) →
      ((H ^ j).mulVec (firstBlockVec q ℓ hq hℓ)) (i, r) = 0 := by
  intro j
  induction j with
  | zero =>
    intro i r hi
    rw [pow_zero, Matrix.one_mulVec, firstBlockVec_def, Pi.single_apply]
    have hne : (i, r) ≠ (⟨0, hq⟩, ⟨0, hℓ⟩) := fun h ↦ by
      have hfst : (i : ℕ) = 0 := congrArg (fun p : Fin q × Fin ℓ ↦ (p.1 : ℕ)) h
      omega
    exact ite_eq_right hne
  | succ j ih =>
    intro i r hi
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    set w := (H ^ j).mulVec (firstBlockVec q ℓ hq hℓ)
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro ⟨k, c⟩ _
    by_cases hkj : j < (k : ℕ)
    · have hw0 : w (k, c) = 0 := ih k c hkj
      rw [hw0, mul_zero]
    · have hki : (k : ℕ) + 1 < (i : ℕ) := by omega
      rw [hH i k r c hki, zero_mul]

/-- Key vanishing identity in the proof of Theorem 1 (`paper_main.tex:635`):
`E_qᵀ H^j e₁ = 0` for all `0 ≤ j < q - 1` (i.e. `j + 1 < q`). -/
theorem transpose_lastBlockProj_mulVec_pow_eq_zero {q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    {H : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) ℝ} (hH : H.IsBlockHessenberg)
    {j : ℕ} (hj : j + 1 < q) :
    (Matrix.lastBlockProj q ℓ ℝ)ᵀ.mulVec ((H ^ j).mulVec (firstBlockVec q ℓ hq hℓ)) = 0 := by
  funext r
  set w := (H ^ j).mulVec (firstBlockVec q ℓ hq hℓ)
  rw [Pi.zero_apply, Matrix.lastBlockProj_def, dite_eq_left hq]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type]
  have hsum :
      (∑ b : Fin q, ∑ c : Fin ℓ,
          Matrix.blockColProj q ℓ ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ ℝ (b, c) r * w (b, c)) =
        w (⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩, r) := by
    rw [Finset.sum_eq_single ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩]
    · rw [Finset.sum_eq_single r]
      · rw [Matrix.blockColProj_apply, ite_eq_left ⟨rfl, rfl⟩, one_mul]
      · intro c _ hcr
        rw [Matrix.blockColProj_apply, ite_eq_right (fun h ↦ hcr h.2), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      rw [Matrix.blockColProj_apply, ite_eq_right (fun h ↦ hb h.1), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  exact blockHessenberg_pow_mulVec_apply_eq_zero hq hℓ hH j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ r
    (by simp; omega)

/-- **Theorem 1 (monomial form, eq. `\eqref{proj_fab}`)**:
if `H` is block upper Hessenberg, `A V = V H + V_next B E_qᵀ`, and `ξ • V e₁ = b`, then
`A^j b = V H^j (ξ • e₁)` for every `0 ≤ j < q`. -/
theorem theorem_1_monomial {n q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin q × Fin ℓ) ℝ)
    (H : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) ℝ)
    (Vnext : Matrix (Fin n) (Fin ℓ) ℝ)
    (B : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (b : Fin n → ℝ) (ξ : ℝ)
    (hH : H.IsBlockHessenberg)
    (hrel : A * V = V * H + Vnext * B * (Matrix.lastBlockProj q ℓ ℝ)ᵀ)
    (hinit : ξ • V.mulVec (firstBlockVec q ℓ hq hℓ) = b) :
    ∀ j < q,
      (A ^ j).mulVec b = V.mulVec ((H ^ j).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hinit]
  | succ j ih =>
    intro hj
    have ih' := ih (Nat.lt_of_succ_lt hj)
    have hvan :
        (Matrix.lastBlockProj q ℓ ℝ)ᵀ.mulVec
          ((H ^ j).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) = 0 := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
        transpose_lastBlockProj_mulVec_pow_eq_zero hq hℓ hH hj, smul_zero]
    calc (A ^ (j + 1)).mulVec b
        = (A * A ^ j).mulVec b := by rw [pow_succ']
      _ = A.mulVec ((A ^ j).mulVec b) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = A.mulVec (V.mulVec ((H ^ j).mulVec (ξ • firstBlockVec q ℓ hq hℓ))) := by rw [ih']
      _ = (A * V).mulVec ((H ^ j).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) :=
          Matrix.mulVec_mulVec _ _ _
      _ = (V * H + Vnext * B * (Matrix.lastBlockProj q ℓ ℝ)ᵀ).mulVec
            ((H ^ j).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) := by rw [hrel]
      _ = (V * H).mulVec ((H ^ j).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) +
            (Vnext * B * (Matrix.lastBlockProj q ℓ ℝ)ᵀ).mulVec
              ((H ^ j).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) := Matrix.add_mulVec _ _ _
      _ = V.mulVec (H.mulVec ((H ^ j).mulVec (ξ • firstBlockVec q ℓ hq hℓ))) +
            (Vnext * B).mulVec
              ((Matrix.lastBlockProj q ℓ ℝ)ᵀ.mulVec
                ((H ^ j).mulVec (ξ • firstBlockVec q ℓ hq hℓ))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = V.mulVec ((H * H ^ j).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) := by
          rw [hvan, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec _ H (H ^ j)]
      _ = V.mulVec ((H ^ (j + 1)).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) := by rw [pow_succ']

/-- **Theorem 1 (general polynomial form, Section 3)**:
under the hypotheses of Theorem 1, `p(A) b = V p(H) (ξ • e₁)` for every polynomial `p ∈ ℝ[X]`
with `p.natDegree < q`. -/
theorem theorem_1_poly {n q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin q × Fin ℓ) ℝ)
    (H : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) ℝ)
    (Vnext : Matrix (Fin n) (Fin ℓ) ℝ)
    (B : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (b : Fin n → ℝ) (ξ : ℝ)
    (hH : H.IsBlockHessenberg)
    (hrel : A * V = V * H + Vnext * B * (Matrix.lastBlockProj q ℓ ℝ)ᵀ)
    (hinit : ξ • V.mulVec (firstBlockVec q ℓ hq hℓ) = b)
    (p : ℝ[X]) (hp : p.natDegree < q) :
    (Polynomial.aeval A p).mulVec b =
      V.mulVec ((Polynomial.aeval H p).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j < q := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp
  rw [Matrix.mulVec_smul, theorem_1_monomial hq hℓ A V H Vnext B b ξ hH hrel hinit j hjq]

/-! ### Theorem 1 Instantiations for RBA, RBL, Algorithm 4, and All Six Table 1 Methods -/

/-- Unified RBA polynomial exactness (`Theorem 1` for Algorithm 4 Arnoldi branch). -/
theorem rba_poly_exact {n q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    (F : BlockFramework n ℓ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (b : Fin n → ℝ) (ξ : ℝ)
    (hsub : ∀ k < q, IsUnit (rbaSubdiag F A Ω k))
    (hfirst : ξ • (F.normalize Ω).col ⟨0, hℓ⟩ = b)
    (p : ℝ[X]) (hp : p.natDegree < q) :
    (Polynomial.aeval A p).mulVec b =
      (rbaVMat F A Ω q).mulVec
        ((Polynomial.aeval (rbaHMat F A Ω q) p).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) := by
  apply theorem_1_poly hq hℓ A (rbaVMat F A Ω q) (rbaHMat F A Ω q)
    (rbaV F A Ω q) (rbaSubdiag F A Ω (q - 1)) b ξ
    (isBlockHessenberg_rbaHMat F A Ω q)
    (rba_relation F A Ω q hsub)
    _ p hp
  rw [firstBlockVec_def, rbaVMat_mulVec_single_zero F A Ω hq hℓ, rbaV_zero, hfirst]

/-- Unified RBL polynomial exactness (`Theorem 1` for Algorithm 4 Lanczos branch). -/
theorem rbl_poly_exact {n q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    (F : BlockFramework n ℓ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (b : Fin n → ℝ) (ξ : ℝ)
    (hsub : ∀ k < q, IsUnit (rblSubdiag F A Ω k))
    (hfirst : ξ • (F.normalize Ω).col ⟨0, hℓ⟩ = b)
    (p : ℝ[X]) (hp : p.natDegree < q) :
    (Polynomial.aeval A p).mulVec b =
      (rblVMat F A Ω q).mulVec
        ((Polynomial.aeval (rblTMat F A Ω q) p).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) := by
  apply theorem_1_poly hq hℓ A (rblVMat F A Ω q) (rblTMat F A Ω q)
    (rblV F A Ω q) (rblSubdiag F A Ω (q - 1)) b ξ
    (isBlockHessenberg_rblTMat F A Ω q)
    (rbl_relation F A Ω q hsub)
    _ p hp
  rw [firstBlockVec_def, rblVMat_mulVec_single_zero F A Ω hq hℓ, rblV_zero, hfirst]

/-- Unified Algorithm 4 polynomial exactness (`Theorem 1`, full statement). -/
theorem rbk_poly_exact {n q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    (F : BlockFramework n ℓ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (b : Fin n → ℝ) (ξ : ℝ)
    (hsub : ∀ k < q, IsUnit (rbkSubdiag F A Ω k))
    (hfirst : ξ • (F.normalize Ω).col ⟨0, hℓ⟩ = b)
    (p : ℝ[X]) (hp : p.natDegree < q) :
    (Polynomial.aeval A p).mulVec b =
      (rbkVMat F A Ω q).mulVec
        ((Polynomial.aeval (rbkHMat F A Ω q) p).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) := by
  apply theorem_1_poly hq hℓ A (rbkVMat F A Ω q) (rbkHMat F A Ω q)
    (rbkV F A Ω q) (rbkSubdiag F A Ω (q - 1)) b ξ
    (isBlockHessenberg_rbkHMat F A Ω q)
    (rbk_relation F A Ω q hsub)
    _ p hp
  rw [firstBlockVec_def, rbkVMat_mulVec_single_zero hq hℓ F A Ω, hfirst]

/-- Invertibility of the classical scaling matrix `R` of `[b, Ω]` implies `0 < ‖b‖₂`. -/
theorem vecNorm_pos_of_classicalFramework_scale_isUnit {n r : ℕ} (h : r + 1 ≤ n)
    (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hΩ : IsUnit ((classicalFramework h).scale (prependVec b Ω))) :
    0 < vecNorm b := by
  rw [vecNorm_pos_iff]
  intro hb
  set F := classicalFramework h
  set M := prependVec b Ω
  set V₀ := F.normalize M
  set R := F.scale M
  have hMR : V₀ * R = M := F.normalize_mul_scale hΩ
  have hV : V₀ᵀ * V₀ = 1 := by
    have hnorm : F.prd V₀ V₀ = 1 := (F.isNormalized_def V₀).mp (F.isNormalized_normalize hΩ)
    simpa only [F, classicalFramework_prd] using hnorm
  have hR : R = V₀ᵀ * M := by
    calc R = 1 * R := (Matrix.one_mul R).symm
      _ = (V₀ᵀ * V₀) * R := by rw [hV]
      _ = V₀ᵀ * (V₀ * R) := Matrix.mul_assoc _ _ _
      _ = V₀ᵀ * M := by rw [hMR]
  have hcol0 : ∀ i : Fin (r + 1), R i 0 = 0 := by
    intro i
    rw [hR, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro s _
    have hMs : M s 0 = 0 := by
      change prependVec b Ω s 0 = 0
      rw [prependVec_apply_zero, hb, Pi.zero_apply]
    rw [hMs, mul_zero]
  have hinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hΩ)
  have h00 := congrFun (congrFun hinv 0) 0
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h00
  have hzero : ∑ k : Fin (r + 1), R⁻¹ 0 k * R k 0 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hcol0 k, mul_zero]
  linarith

/-- **Theorem 1 for `RCBA`** (Classical Block Arnoldi, `ξ = ‖b‖₂ > 0`). -/
theorem rcba_poly_exact {n r q : ℕ} (hq : 0 < q) (h : r + 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hΩ : IsUnit ((classicalFramework h).scale (prependVec b Ω)))
    (hsub : ∀ k < q, IsUnit (rbaSubdiag (classicalFramework h) A (prependVec b Ω) k))
    (p : ℝ[X]) (hp : p.natDegree < q) :
    (Polynomial.aeval A p).mulVec b =
      (rbaVMat (classicalFramework h) A (prependVec b Ω) q).mulVec
        ((Polynomial.aeval (rbaHMat (classicalFramework h) A (prependVec b Ω) q) p).mulVec
          (vecNorm b • firstBlockVec q (r + 1) hq (Nat.succ_pos r))) :=
  rba_poly_exact hq (Nat.succ_pos r) (classicalFramework h) A (prependVec b Ω) b (vecNorm b)
    hsub (classicalFramework_prependVec_first_col h b Ω hΩ) p hp

/-- **Theorem 1 for `RCBL`** (Classical Block Lanczos, `ξ = ‖b‖₂ > 0`). -/
theorem rcbl_poly_exact {n r q : ℕ} (hq : 0 < q) (h : r + 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hΩ : IsUnit ((classicalFramework h).scale (prependVec b Ω)))
    (hsub : ∀ k < q, IsUnit (rblSubdiag (classicalFramework h) A (prependVec b Ω) k))
    (p : ℝ[X]) (hp : p.natDegree < q) :
    (Polynomial.aeval A p).mulVec b =
      (rblVMat (classicalFramework h) A (prependVec b Ω) q).mulVec
        ((Polynomial.aeval (rblTMat (classicalFramework h) A (prependVec b Ω) q) p).mulVec
          (vecNorm b • firstBlockVec q (r + 1) hq (Nat.succ_pos r))) :=
  rbl_poly_exact hq (Nat.succ_pos r) (classicalFramework h) A (prependVec b Ω) b (vecNorm b)
    hsub (classicalFramework_prependVec_first_col h b Ω hΩ) p hp

/-- **Theorem 1 for `RGBA`** (Global Block Arnoldi, sharply repaired `ξ = ‖[b, Ω]‖_F > 0`). -/
theorem rgba_poly_exact {n r q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hΩ : IsUnit ((globalFramework n (r + 1)).scale (prependVec b Ω)))
    (hsub : ∀ k < q, IsUnit (rbaSubdiag (globalFramework n (r + 1)) A (prependVec b Ω) k))
    (p : ℝ[X]) (hp : p.natDegree < q) :
    (Polynomial.aeval A p).mulVec b =
      (rbaVMat (globalFramework n (r + 1)) A (prependVec b Ω) q).mulVec
        ((Polynomial.aeval (rbaHMat (globalFramework n (r + 1)) A (prependVec b Ω) q) p).mulVec
          (frobNorm (prependVec b Ω) • firstBlockVec q (r + 1) hq (Nat.succ_pos r))) := by
  have hne : prependVec b Ω ≠ 0 :=
    (globalFramework_scale_isUnit_iff (Nat.succ_pos r)).mp hΩ
  exact rba_poly_exact hq (Nat.succ_pos r) (globalFramework n (r + 1)) A (prependVec b Ω) b
    (frobNorm (prependVec b Ω)) hsub (globalFramework_prependVec_first_col b Ω hne) p hp

/-- **Theorem 1 for `RGBL`** (Global Block Lanczos, sharply repaired `ξ = ‖[b, Ω]‖_F > 0`). -/
theorem rgbl_poly_exact {n r q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hΩ : IsUnit ((globalFramework n (r + 1)).scale (prependVec b Ω)))
    (hsub : ∀ k < q, IsUnit (rblSubdiag (globalFramework n (r + 1)) A (prependVec b Ω) k))
    (p : ℝ[X]) (hp : p.natDegree < q) :
    (Polynomial.aeval A p).mulVec b =
      (rblVMat (globalFramework n (r + 1)) A (prependVec b Ω) q).mulVec
        ((Polynomial.aeval (rblTMat (globalFramework n (r + 1)) A (prependVec b Ω) q) p).mulVec
          (frobNorm (prependVec b Ω) • firstBlockVec q (r + 1) hq (Nat.succ_pos r))) := by
  have hne : prependVec b Ω ≠ 0 :=
    (globalFramework_scale_isUnit_iff (Nat.succ_pos r)).mp hΩ
  exact rbl_poly_exact hq (Nat.succ_pos r) (globalFramework n (r + 1)) A (prependVec b Ω) b
    (frobNorm (prependVec b Ω)) hsub (globalFramework_prependVec_first_col b Ω hne) p hp

/-- **Theorem 1 for `RLBA`** (Loop-Interchange Block Arnoldi, `ξ = ‖b‖₂ > 0`). -/
theorem rlba_poly_exact {n r q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hΩ : IsUnit ((loopInterchangeFramework n (r + 1)).scale (prependVec b Ω)))
    (hsub : ∀ k < q,
      IsUnit (rbaSubdiag (loopInterchangeFramework n (r + 1)) A (prependVec b Ω) k))
    (p : ℝ[X]) (hp : p.natDegree < q) :
    (Polynomial.aeval A p).mulVec b =
      (rbaVMat (loopInterchangeFramework n (r + 1)) A (prependVec b Ω) q).mulVec
        ((Polynomial.aeval
            (rbaHMat (loopInterchangeFramework n (r + 1)) A (prependVec b Ω) q) p).mulVec
          (vecNorm b • firstBlockVec q (r + 1) hq (Nat.succ_pos r))) := by
  have hcols : ∀ k : Fin (r + 1), (prependVec b Ω).col k ≠ 0 :=
    loopInterchangeFramework_scale_isUnit_iff.mp hΩ
  exact rba_poly_exact hq (Nat.succ_pos r) (loopInterchangeFramework n (r + 1)) A (prependVec b Ω)
    b (vecNorm b) hsub (loopInterchangeFramework_prependVec_first_col b Ω hcols) p hp

/-- **Theorem 1 for `RLBL`** (Loop-Interchange Block Lanczos, `ξ = ‖b‖₂ > 0`). -/
theorem rlbl_poly_exact {n r q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hΩ : IsUnit ((loopInterchangeFramework n (r + 1)).scale (prependVec b Ω)))
    (hsub : ∀ k < q,
      IsUnit (rblSubdiag (loopInterchangeFramework n (r + 1)) A (prependVec b Ω) k))
    (p : ℝ[X]) (hp : p.natDegree < q) :
    (Polynomial.aeval A p).mulVec b =
      (rblVMat (loopInterchangeFramework n (r + 1)) A (prependVec b Ω) q).mulVec
        ((Polynomial.aeval
            (rblTMat (loopInterchangeFramework n (r + 1)) A (prependVec b Ω) q) p).mulVec
          (vecNorm b • firstBlockVec q (r + 1) hq (Nat.succ_pos r))) := by
  have hcols : ∀ k : Fin (r + 1), (prependVec b Ω).col k ≠ 0 :=
    loopInterchangeFramework_scale_isUnit_iff.mp hΩ
  exact rbl_poly_exact hq (Nat.succ_pos r) (loopInterchangeFramework n (r + 1)) A (prependVec b Ω)
    b (vecNorm b) hsub (loopInterchangeFramework_prependVec_first_col b Ω hcols) p hp

/-! ### Section 4: Relative Difference Between Iterations (RDBI) -/

/-- Euclidean 2-norm on block vectors `v : Fin q × Fin ℓ → ℝ`. -/
noncomputable def blockVecNorm {q ℓ : ℕ} (v : Fin q × Fin ℓ → ℝ) : ℝ :=
  Real.sqrt (∑ x : Fin q × Fin ℓ, (v x) ^ 2)

/-- Definitional unfolding of `blockVecNorm`. -/
theorem blockVecNorm_def {q ℓ : ℕ} (v : Fin q × Fin ℓ → ℝ) :
    blockVecNorm v = Real.sqrt (∑ x : Fin q × Fin ℓ, (v x) ^ 2) := by rfl

/-- `blockVecNorm v` is nonnegative. -/
@[simp]
theorem blockVecNorm_nonneg {q ℓ : ℕ} (v : Fin q × Fin ℓ → ℝ) : 0 ≤ blockVecNorm v :=
  Real.sqrt_nonneg _

/-- `blockVecNorm 0 = 0`. -/
@[simp]
theorem blockVecNorm_zero (q ℓ : ℕ) : blockVecNorm (0 : Fin q × Fin ℓ → ℝ) = 0 := by
  simp [blockVecNorm_def]

/-- Positive homogeneity of `blockVecNorm`. -/
theorem blockVecNorm_smul {q ℓ : ℕ} (c : ℝ) (v : Fin q × Fin ℓ → ℝ) :
    blockVecNorm (c • v) = |c| * blockVecNorm v := by
  rw [blockVecNorm_def, blockVecNorm_def]
  have hsum : ∑ x : Fin q × Fin ℓ, ((c • v) x) ^ 2 = c ^ 2 * ∑ x : Fin q × Fin ℓ, (v x) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Zero-padding a block vector `v : Fin q × Fin ℓ → ℝ` with `ℓ` trailing zeros (Section 4). -/
def padBlockVec {q ℓ : ℕ} (v : Fin q × Fin ℓ → ℝ) : Fin (q + 1) × Fin ℓ → ℝ :=
  fun (b, r) ↦ Fin.lastCases 0 (fun b' ↦ v (b', r)) b

/-- Definitional unfolding of `padBlockVec`. -/
theorem padBlockVec_def {q ℓ : ℕ} (v : Fin q × Fin ℓ → ℝ) :
    padBlockVec v = fun (b, r) ↦ Fin.lastCases 0 (fun b' ↦ v (b', r)) b := by rfl

/-- Entry of `padBlockVec` in the leading `q` blocks. -/
@[simp]
theorem padBlockVec_castSucc {q ℓ : ℕ} (v : Fin q × Fin ℓ → ℝ) (b : Fin q) (r : Fin ℓ) :
    padBlockVec v (b.castSucc, r) = v (b, r) := by
  simp [padBlockVec_def]

/-- Entry of `padBlockVec` in the appended final block vanishes. -/
@[simp]
theorem padBlockVec_last {q ℓ : ℕ} (v : Fin q × Fin ℓ → ℝ) (r : Fin ℓ) :
    padBlockVec v (Fin.last q, r) = 0 := by
  simp [padBlockVec_def]

/-- `padBlockVec` is homogeneous under scalar multiplication. -/
theorem padBlockVec_smul {q ℓ : ℕ} (c : ℝ) (v : Fin q × Fin ℓ → ℝ) :
    padBlockVec (c • v) = c • padBlockVec v := by
  funext ⟨b, r⟩
  induction b using Fin.lastCases with
  | last => simp
  | cast b' => simp

/-- `padBlockVec` is additive. -/
theorem padBlockVec_add {q ℓ : ℕ} (u v : Fin q × Fin ℓ → ℝ) :
    padBlockVec (u + v) = padBlockVec u + padBlockVec v := by
  funext ⟨b, r⟩
  induction b using Fin.lastCases with
  | last => simp
  | cast b' => simp

/-- `padBlockVec` preserves finite sums. -/
theorem padBlockVec_sum {ι : Type*} {q ℓ : ℕ} (s : Finset ι)
    (f : ι → Fin q × Fin ℓ → ℝ) :
    padBlockVec (∑ i ∈ s, f i) = ∑ i ∈ s, padBlockVec (f i) := by
  funext ⟨b, r⟩
  induction b using Fin.lastCases with
  | last => simp [Finset.sum_apply]
  | cast b' => simp [Finset.sum_apply]

/-- Relative difference between iterations (RDBI, Section 4, `paper_main.tex:673-674`):
`‖yCurr - [yPrev; 0]‖₂ / ‖yCurr‖₂`. -/
noncomputable def rdbi {q ℓ : ℕ}
    (yCurr : Fin (q + 1) × Fin ℓ → ℝ) (yPrev : Fin q × Fin ℓ → ℝ) : ℝ :=
  blockVecNorm (yCurr - padBlockVec yPrev) / blockVecNorm yCurr

/-- Definitional unfolding of `rdbi`. -/
theorem rdbi_def {q ℓ : ℕ}
    (yCurr : Fin (q + 1) × Fin ℓ → ℝ) (yPrev : Fin q × Fin ℓ → ℝ) :
    rdbi yCurr yPrev = blockVecNorm (yCurr - padBlockVec yPrev) / blockVecNorm yCurr := by rfl

/-- RDBI is always nonnegative. -/
theorem rdbi_nonneg {q ℓ : ℕ}
    (yCurr : Fin (q + 1) × Fin ℓ → ℝ) (yPrev : Fin q × Fin ℓ → ℝ) :
    0 ≤ rdbi yCurr yPrev :=
  div_nonneg (blockVecNorm_nonneg _) (blockVecNorm_nonneg _)

/-- RDBI is invariant under nonzero scalar rescaling `ξ ≠ 0` of both iterates. -/
theorem rdbi_scale_invariant {q ℓ : ℕ} {ξ : ℝ} (hξ : ξ ≠ 0)
    (yCurr : Fin (q + 1) × Fin ℓ → ℝ) (yPrev : Fin q × Fin ℓ → ℝ) :
    rdbi (ξ • yCurr) (ξ • yPrev) = rdbi yCurr yPrev := by
  rw [rdbi_def, rdbi_def, padBlockVec_smul, ← smul_sub, blockVecNorm_smul, blockVecNorm_smul]
  have habs : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
  exact mul_div_mul_left _ _ habs

/-- Padding stability for nested block upper Hessenberg matrices: if `H_q` is the leading `q × q`
block submatrix of a block upper Hessenberg matrix `H_{q+1}`, then for every `j < q`,
`H_{q+1}^j e₁ = [H_q^j e₁; 0]`. -/
theorem blockHessenberg_nested_pow_mulVec {q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    {Hq : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) ℝ}
    {Hq1 : Matrix (Fin (q + 1) × Fin ℓ) (Fin (q + 1) × Fin ℓ) ℝ}
    (hHq : Hq.IsBlockHessenberg) (hHq1 : Hq1.IsBlockHessenberg)
    (hlead : ∀ (i k : Fin q) (r c : Fin ℓ),
      Hq1 (i.castSucc, r) (k.castSucc, c) = Hq (i, r) (k, c)) :
    ∀ j < q,
      (Hq1 ^ j).mulVec (firstBlockVec (q + 1) ℓ (Nat.succ_pos q) hℓ) =
        padBlockVec ((Hq ^ j).mulVec (firstBlockVec q ℓ hq hℓ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    funext ⟨b, r⟩
    rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec, firstBlockVec_def,
      firstBlockVec_def]
    induction b using Fin.lastCases with
    | last =>
      rw [padBlockVec_last, Pi.single_apply]
      have hne : (Fin.last q, r) ≠ (⟨0, Nat.succ_pos q⟩, ⟨0, hℓ⟩) := fun h ↦ by
        have hfst : q = 0 := congrArg (fun p : Fin (q + 1) × Fin ℓ ↦ (p.1 : ℕ)) h
        omega
      exact ite_eq_right hne
    | cast b' =>
      rw [padBlockVec_castSucc, Pi.single_apply, Pi.single_apply]
      have hiff : (b'.castSucc, r) = (⟨0, Nat.succ_pos q⟩, ⟨0, hℓ⟩) ↔
          (b', r) = (⟨0, hq⟩, ⟨0, hℓ⟩) := by
        simp [Prod.ext_iff, Fin.ext_iff]
      by_cases hb : (b', r) = (⟨0, hq⟩, ⟨0, hℓ⟩)
      · rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb]
      · rw [ite_eq_right (mt hiff.mp hb), ite_eq_right hb]
  | succ j ih =>
    intro hj
    have ih' := ih (Nat.lt_of_succ_lt hj)
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih']
    set w := (Hq ^ j).mulVec (firstBlockVec q ℓ hq hℓ)
    funext ⟨b, r⟩
    induction b using Fin.lastCases with
    | last =>
      rw [padBlockVec_last]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      apply Finset.sum_eq_zero
      intro k _
      induction k using Fin.lastCases with
      | last =>
        apply Finset.sum_eq_zero; intro c _; simp
      | cast k' =>
        apply Finset.sum_eq_zero
        intro c _
        rw [padBlockVec_castSucc]
        by_cases hk : (k' : ℕ) + 1 < q
        · have hlt : (k'.castSucc : ℕ) + 1 < (Fin.last q : ℕ) := by simpa using hk
          rw [hHq1 (Fin.last q) k'.castSucc r c hlt, zero_mul]
        · have hjk : j < (k' : ℕ) := by omega
          have hw0 : w (k', c) = 0 :=
            blockHessenberg_pow_mulVec_apply_eq_zero hq hℓ hHq j k' c hjk
          rw [hw0, mul_zero]
    | cast b' =>
      rw [padBlockVec_castSucc]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Fin.sum_univ_castSucc]
      have hlast : ∑ c : Fin ℓ, Hq1 (b'.castSucc, r) (Fin.last q, c) *
          padBlockVec w (Fin.last q, c) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by simp
      rw [hlast, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro c _
      rw [hlead b' k r c, padBlockVec_castSucc]

/-- Exact polynomial RDBI vanishing for nested block upper Hessenberg matrices:
if `p.natDegree < q`, then `rdbi = 0` identically between depth `q` and depth `q + 1`. -/
theorem rdbi_nested_poly_eq_zero {q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    {Hq : Matrix (Fin q × Fin ℓ) (Fin q × Fin ℓ) ℝ}
    {Hq1 : Matrix (Fin (q + 1) × Fin ℓ) (Fin (q + 1) × Fin ℓ) ℝ}
    (hHq : Hq.IsBlockHessenberg) (hHq1 : Hq1.IsBlockHessenberg)
    (hlead : ∀ (i k : Fin q) (r c : Fin ℓ),
      Hq1 (i.castSucc, r) (k.castSucc, c) = Hq (i, r) (k, c))
    (ξ : ℝ) (p : ℝ[X]) (hp : p.natDegree < q) :
    rdbi
      ((Polynomial.aeval Hq1 p).mulVec (ξ • firstBlockVec (q + 1) ℓ (Nat.succ_pos q) hℓ))
      ((Polynomial.aeval Hq p).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) = 0 := by
  have heq :
      (Polynomial.aeval Hq1 p).mulVec (ξ • firstBlockVec (q + 1) ℓ (Nat.succ_pos q) hℓ) =
        padBlockVec ((Polynomial.aeval Hq p).mulVec (ξ • firstBlockVec q ℓ hq hℓ)) := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [padBlockVec_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjq : j < q := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, padBlockVec_smul, padBlockVec_smul,
      blockHessenberg_nested_pow_mulVec hq hℓ hHq hHq1 hlead j hjq]
  rw [rdbi_def, heq, sub_self, blockVecNorm_zero, zero_div]

/-- RDBI vanishes identically for RBA at step `q + 1` on any polynomial of degree `< q`. -/
theorem rdbi_rba_poly_eq_zero {n q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    (F : BlockFramework n ℓ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (ξ : ℝ) (p : ℝ[X]) (hp : p.natDegree < q) :
    rdbi
      ((Polynomial.aeval (rbaHMat F A Ω (q + 1)) p).mulVec
        (ξ • firstBlockVec (q + 1) ℓ (Nat.succ_pos q) hℓ))
      ((Polynomial.aeval (rbaHMat F A Ω q) p).mulVec
        (ξ • firstBlockVec q ℓ hq hℓ)) = 0 := by
  apply rdbi_nested_poly_eq_zero hq hℓ
    (isBlockHessenberg_rbaHMat F A Ω q)
    (isBlockHessenberg_rbaHMat F A Ω (q + 1))
    _ ξ p hp
  intro i k r c
  by_cases h1 : (i : ℕ) ≤ (k : ℕ)
  · have h1' : (i.castSucc : ℕ) ≤ (k.castSucc : ℕ) := by simpa using h1
    rw [rbaHMat_apply_of_le F A Ω (q + 1) h1' r c, rbaHMat_apply_of_le F A Ω q h1 r c]
    simp [Fin.val_castSucc]
  · by_cases h2 : (i : ℕ) = (k : ℕ) + 1
    · have h2' : (i.castSucc : ℕ) = (k.castSucc : ℕ) + 1 := by simpa using h2
      rw [rbaHMat_apply_of_eq_succ F A Ω (q + 1) h2' r c,
        rbaHMat_apply_of_eq_succ F A Ω q h2 r c, Fin.val_castSucc]
    · have h3 : (k : ℕ) + 1 < (i : ℕ) := by omega
      have h3' : (k.castSucc : ℕ) + 1 < (i.castSucc : ℕ) := by simpa using h3
      rw [rbaHMat_apply_of_gt_succ F A Ω (q + 1) h3' r c,
        rbaHMat_apply_of_gt_succ F A Ω q h3 r c]

/-- RDBI vanishes identically for RBL at step `q + 1` on any polynomial of degree `< q`. -/
theorem rdbi_rbl_poly_eq_zero {n q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    (F : BlockFramework n ℓ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (ξ : ℝ) (p : ℝ[X]) (hp : p.natDegree < q) :
    rdbi
      ((Polynomial.aeval (rblTMat F A Ω (q + 1)) p).mulVec
        (ξ • firstBlockVec (q + 1) ℓ (Nat.succ_pos q) hℓ))
      ((Polynomial.aeval (rblTMat F A Ω q) p).mulVec
        (ξ • firstBlockVec q ℓ hq hℓ)) = 0 := by
  apply rdbi_nested_poly_eq_zero hq hℓ
    (isBlockHessenberg_rblTMat F A Ω q)
    (isBlockHessenberg_rblTMat F A Ω (q + 1))
    _ ξ p hp
  intro i k r c
  rw [rblTMat_apply, rblTMat_apply, Fin.val_castSucc, Fin.val_castSucc]

/-- RDBI vanishes identically for Algorithm 4 at step `q + 1` on any polynomial of degree `< q`. -/
theorem rdbi_rbk_poly_eq_zero {n q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ)
    (F : BlockFramework n ℓ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin ℓ) ℝ) (ξ : ℝ) (p : ℝ[X]) (hp : p.natDegree < q) :
    rdbi
      ((Polynomial.aeval (rbkHMat F A Ω (q + 1)) p).mulVec
        (ξ • firstBlockVec (q + 1) ℓ (Nat.succ_pos q) hℓ))
      ((Polynomial.aeval (rbkHMat F A Ω q) p).mulVec
        (ξ • firstBlockVec q ℓ hq hℓ)) = 0 := by
  rw [rbkHMat_def, rbkHMat_def]
  by_cases hA : A.IsSymm
  · rw [ite_eq_left hA, ite_eq_left hA]
    exact rdbi_rbl_poly_eq_zero hq hℓ F A Ω ξ p hp
  · rw [ite_eq_right hA, ite_eq_right hA]
    exact rdbi_rba_poly_eq_zero hq hℓ F A Ω ξ p hp

end

end Papers.arxiv_2608_13714
