module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht and Mathieu Laurière,
   "Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories",
   arXiv:2606.09302 (v2), https://arxiv.org/abs/2606.09302. Original paper copyright (c) 2026
   Grégoire Lambrecht and Mathieu Laurière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kronecker Vectorization, Lyapunov Rank Bounds, and Least-Squares Uniqueness

Linear-algebraic Kronecker tools for `arXiv:2606.09302v2` (`body.tex`): uniqueness of the
commutation matrix `𝒯_n`, two-sided Kronecker vectorization, single-trajectory and
multi-trajectory Lyapunov-Kronecker rank bounds (`n(n+1)/2 < n²` for `n > 1`, `rank = 1` for
`n = 1`), stacked transpose/Kronecker rank equivalence, and full-column-rank normal equations and
least-squares uniqueness.

## Main declarations

* `Papers.arxiv_2606_09302.eq_kroneckerComm_iff_forall_mulVec_vec`,
  `Papers.arxiv_2606_09302.vec_mul_mul`: commutation matrix characterization and two-sided
  vectorization identity.
* `Papers.arxiv_2606_09302.lyapunovKronRow`, `lyapunovKronRow_mulVec_vec`,
  `stackedLyapunovKron`, `rank_lyapunovKronRow_le`, `rank_lyapunovKronRow_lt_sq`,
  `rank_lyapunovKronRow_fin_one_eq_one`, `rank_stackedLyapunovKron_fin_one_eq_one`:
  Lyapunov-Kronecker row operators and sharp rank bounds for `n = 1` vs `n > 1`.
* `Papers.arxiv_2606_09302.stackedTranspose`, `stackedLeftKron`,
  `stackedLeftKron_mulVec_vec`, `rank_stackedTranspose_eq_iff`,
  `rank_stackedLeftKron_eq_iff`, `rank_stackedTranspose_eq_iff_rank_stackedLeftKron_eq`:
  stacked left-multiplication Kronecker rank equivalence.
* `Papers.arxiv_2606_09302.mulVecLin_injective_of_rank_eq_card`,
  `posDef_transpose_mul_self_of_rank_eq_card`, `isUnit_transpose_mul_self_of_rank_eq_card`,
  `inv_transpose_mul_self_mulVec_transpose_mulVec`,
  `leastSquares_unique_argmin_of_rank_eq_card`: normal-equation left inverse and least-squares
  uniqueness.

## Source correspondence

Corresponds to `arXiv:2606.09302v2` (`body.tex`):
* Section 2 notation: `eq_kroneckerComm_iff_forall_mulVec_vec`, `vec_mul_mul`.
* Section 4.2, Definition 8 (`\label{definition:hatGamma1}`), Lemma 3
  (`\label{lemma:tildeP_identifiable}`), and Remark 3: `lyapunovKronRow`,
  `lyapunovKronRow_mulVec_vec`, `stackedLyapunovKron`, `rank_lyapunovKronRow_le`,
  `rank_lyapunovKronRow_lt_sq`, `rank_lyapunovKronRow_fin_one_eq_one`,
  `rank_stackedLyapunovKron_fin_one_eq_one`, and the full-column-rank least-squares lemmas.
* Section 4.3, Definition 9 (`\label{definition:hatGamma2}`) and Lemma 4
  (`\label{lemma:(A,B,Sigma)_to_cA}`): `stackedTranspose`, `stackedLeftKron`,
  `stackedLeftKron_mulVec_vec`, `rank_stackedTranspose_eq_iff`,
  `rank_stackedLeftKron_eq_iff`, `rank_stackedTranspose_eq_iff_rank_stackedLeftKron_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2606_09302

open Matrix
open scoped Kronecker

/-! ### 1. Commutation matrix uniqueness, Kronecker vectorization, and Lyapunov rank bounds -/

/-- Uniqueness characterization of `Matrix.kroneckerComm`: `T *ᵥ A.vec = Aᵀ.vec` holds for every
`A : Matrix (Fin n) (Fin n) ℝ` if and only if `T = Matrix.kroneckerComm ℝ (Fin n) (Fin n)`. -/
theorem eq_kroneckerComm_iff_forall_mulVec_vec {n : ℕ}
    {T : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, T *ᵥ A.vec = Aᵀ.vec) ↔
      T = kroneckerComm ℝ (Fin n) (Fin n) := by
  refine ⟨fun h ↦ ?_, fun h A ↦ h ▸ kroneckerComm_mulVec_vec A⟩
  ext ij kl
  have hsingle := congr_fun (h (single kl.2 kl.1 1)) ij
  rw [← congr_fun (kroneckerComm_mulVec_vec (single kl.2 kl.1 (1 : ℝ))) ij, vec_single] at hsingle
  simpa [mulVec_single_one] using hsingle

/-- Two-sided Kronecker vectorization identity `(M * X * N).vec = (Nᵀ ⊗ₖ M) *ᵥ X.vec`. -/
theorem vec_mul_mul {R l m n p : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (M : Matrix l m R) (X : Matrix m n R) (N : Matrix n p R) :
    (M * X * N).vec = (Nᵀ ⊗ₖ M) *ᵥ X.vec := by
  rw [kronecker_mulVec_vec, transpose_transpose]

/-- Single-trajectory Lyapunov-Kronecker row block `S ⊗ₖ 1 + (1 ⊗ₖ S) * kroneckerComm`. -/
def lyapunovKronRow {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) +
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ S) * kroneckerComm ℝ (Fin n) (Fin n)

/-- Definitional expansion of `lyapunovKronRow`. -/
theorem lyapunovKronRow_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    lyapunovKronRow S = (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) +
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ S) * kroneckerComm ℝ (Fin n) (Fin n) := rfl

/-- For symmetric `S`, `lyapunovKronRow S *ᵥ H.vec = (H * S + S * Hᵀ).vec`. -/
theorem lyapunovKronRow_mulVec_vec {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    (H : Matrix (Fin n) (Fin n) ℝ) : lyapunovKronRow S *ᵥ H.vec = (H * S + S * Hᵀ).vec := by
  rw [lyapunovKronRow_def, add_mulVec, ← mulVec_mulVec, kroneckerComm_mulVec_vec,
    kronecker_mulVec_vec, kronecker_mulVec_vec, hS.eq, Matrix.one_mul, transpose_one,
    Matrix.mul_one, ← vec_add]

/-- Vertical stack `κ` of `lyapunovKronRow (S i)` blocks over `i : Fin k`. -/
def stackedLyapunovKron {k n : ℕ} (S : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k × (Fin n × Fin n)) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦ lyapunovKronRow (S p.1) p.2 q

/-- Definitional expansion of `stackedLyapunovKron`. -/
theorem stackedLyapunovKron_def {k n : ℕ} (S : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    stackedLyapunovKron S = Matrix.of fun p q ↦ lyapunovKronRow (S p.1) p.2 q := rfl

@[simp, grind =]
theorem stackedLyapunovKron_apply {k n : ℕ} (S : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (p : Fin k × (Fin n × Fin n)) (q : Fin n × Fin n) :
    stackedLyapunovKron S p q = lyapunovKronRow (S p.1) p.2 q := rfl

/-- Acting by `stackedLyapunovKron S` on `H.vec` evaluates `(H * S p.1 + S p.1 * Hᵀ).vec`
at `p.2` when each `S i` is symmetric. -/
theorem stackedLyapunovKron_mulVec_vec {k n : ℕ} {S : Fin k → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i : Fin k, (S i).IsSymm) (H : Matrix (Fin n) (Fin n) ℝ) :
    stackedLyapunovKron S *ᵥ H.vec = fun p ↦ (H * S p.1 + S p.1 * Hᵀ).vec p.2 := by
  ext ⟨i, q⟩
  rw [← lyapunovKronRow_mulVec_vec (hS i) H]
  simp [mulVec, dotProduct]

private def symmSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | M.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := isSymm_zero
  smul_mem' c _ hA := hA.smul c

private def symmUpperEquiv (n : ℕ) :
    symmSubmodule n ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) where
  toFun M q := M.1 q.1.1 q.1.2
  invFun f :=
    ⟨Matrix.of fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩,
      IsSymm.ext fun i j ↦ by
        simp only [of_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij.le, not_le.mpr hij]
        · rfl
        · simp [hji.le, not_le.mpr hji]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := by
    ext i j
    simp only [of_apply]
    split_ifs with h
    · rfl
    · exact (M.2.apply j i).symm
  right_inv f := by ext ⟨⟨i, j⟩, hij⟩; simp [hij]

private lemma card_upperTriangular_fin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  let sLe : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let sGe : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hcard_eq : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = sLe.card :=
    Fintype.card_of_subtype sLe fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hswap : sLe.card = sGe.card :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by
        simp only [sLe, sGe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp)
      (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
      fun p hp ↦ ⟨p.swap, by
        simp only [sLe, sGe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp, Prod.swap_swap p⟩
  have hunion : sLe ∪ sGe = Finset.univ := by ext p; simp [sLe, sGe, le_total p.1 p.2]
  have hinter : sLe ∩ sGe = Finset.univ.image fun i : Fin n ↦ (i, i) := by
    ext ⟨i, j⟩
    simp only [sLe, sGe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i, rfl, le_antisymm h1 h2⟩, fun ⟨_, hk1, hk2⟩ ↦ by subst hk1 hk2; simp⟩
  have hdiag : (Finset.univ.image fun i : Fin n ↦ (i, i)).card = n := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_fin]
  have hsum := Finset.card_union_add_card_inter sLe sGe
  rw [hunion, hinter, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← hswap] at hsum
  have h2 : sLe.card * 2 = n * (n + 1) := by linarith
  rw [hcard_eq, ← h2, Nat.mul_div_cancel _ two_pos]

/-- For symmetric `S`, `(lyapunovKronRow S).rank ≤ n * (n + 1) / 2`. -/
theorem rank_lyapunovKronRow_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    (lyapunovKronRow S).rank ≤ n * (n + 1) / 2 := by
  have hfin : Module.finrank ℝ (symmSubmodule n) = n * (n + 1) / 2 := by
    rw [(symmUpperEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card, card_upperTriangular_fin]
  rw [Matrix.rank, ← hfin, ← (vecLinearEquiv ℝ (Fin n) (Fin n)).finrank_map_eq (symmSubmodule n)]
  apply Submodule.finrank_mono
  rintro _ ⟨w, rfl⟩
  let H : Matrix (Fin n) (Fin n) ℝ := (vecLinearEquiv ℝ (Fin n) (Fin n)).symm w
  have hw : H.vec = w := by ext ⟨j, i⟩; simp [H]
  rw [mulVecLin_apply, ← hw, lyapunovKronRow_mulVec_vec hS]
  refine ⟨H * S + S * Hᵀ, ?_, by ext ⟨j, i⟩; simp⟩
  change (H * S + S * Hᵀ).IsSymm
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hS.eq, add_comm]

/-- For `1 < n` and symmetric `S`, `(lyapunovKronRow S).rank < n ^ 2`. -/
theorem rank_lyapunovKronRow_lt_sq {n : ℕ} (hn : 1 < n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) : (lyapunovKronRow S).rank < n ^ 2 :=
  (rank_lyapunovKronRow_le hS).trans_lt (Nat.div_lt_of_lt_mul (by nlinarith))

/-- For `n = 1` and a positive-definite `1 × 1` matrix `S`, `lyapunovKronRow S` has rank `1`. -/
theorem rank_lyapunovKronRow_fin_one_eq_one {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef) :
    (lyapunovKronRow S).rank = 1 := by
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hrank : (lyapunovKronRow S).rank = 1 ↔ Function.Injective (lyapunovKronRow S).mulVec := by
    simpa using rank_eq_card_iff_mulVec_injective (lyapunovKronRow S)
  rw [hrank, ← coe_mulVecLin, injective_iff_map_eq_zero]
  intro w hw
  let H : Matrix (Fin 1) (Fin 1) ℝ := (vecLinearEquiv ℝ (Fin 1) (Fin 1)).symm w
  have hwH : H.vec = w := by ext ⟨j, i⟩; simp [H]
  rw [mulVecLin_apply, ← hwH, lyapunovKronRow_mulVec_vec hS_symm, vec_eq_zero_iff] at hw
  have h00 : 2 * H 0 0 * S 0 0 = 0 := by
    have h := congr_fun (congr_fun hw 0) 0
    dsimp [Matrix.mul_apply] at h
    simp only [Fin.sum_univ_one] at h
    linarith
  have hS_pos : 0 < S 0 0 := hS.diag_pos
  have hH0 : H = 0 := by
    ext i j
    fin_cases i; fin_cases j
    have : H 0 0 = 0 := by
      rcases mul_eq_zero.mp h00 with h2 | hS0
      · linarith
      · exact absurd hS0 hS_pos.ne'
    simp [this]
  rw [← hwH, hH0, vec_zero]

/-- For `n = 1` and `k` symmetric matrices with at least one positive definite,
`(stackedLyapunovKron S).rank = 1`. -/
theorem rank_stackedLyapunovKron_fin_one_eq_one {k : ℕ} {S : Fin k → Matrix (Fin 1) (Fin 1) ℝ}
    (hS_symm : ∀ i : Fin k, (S i).IsSymm) {i₀ : Fin k} (hS_pd : (S i₀).PosDef) :
    (stackedLyapunovKron S).rank = 1 := by
  have hrank : (stackedLyapunovKron S).rank = 1 ↔
      Function.Injective (stackedLyapunovKron S).mulVec := by
    simpa using rank_eq_card_iff_mulVec_injective (stackedLyapunovKron S)
  rw [hrank, ← coe_mulVecLin, injective_iff_map_eq_zero]
  intro w hw
  let H : Matrix (Fin 1) (Fin 1) ℝ := (vecLinearEquiv ℝ (Fin 1) (Fin 1)).symm w
  have hwH : H.vec = w := by ext ⟨j, i⟩; simp [H]
  rw [mulVecLin_apply, ← hwH, stackedLyapunovKron_mulVec_vec hS_symm] at hw
  have hrow : lyapunovKronRow (S i₀) *ᵥ H.vec = 0 := by
    rw [lyapunovKronRow_mulVec_vec (hS_symm i₀)]
    ext q
    exact congr_fun hw (i₀, q)
  have h1 := rank_lyapunovKronRow_fin_one_eq_one hS_pd
  have hinj : Function.Injective (lyapunovKronRow (S i₀)).mulVecLin :=
    (rank_eq_card_iff_mulVec_injective (lyapunovKronRow (S i₀))).mp (by simpa using h1)
  have hmap := injective_iff_map_eq_zero (f := (lyapunovKronRow (S i₀)).mulVecLin)
  rw [← hwH]
  exact (hmap.mp hinj) H.vec (by simpa using hrow)

/-- For `k = 1` and `1 < n`, `stackedLyapunovKron S` has rank strictly less than `n ^ 2`
whenever `S 0` is symmetric. -/
theorem rank_stackedLyapunovKron_fin_one_lt_sq {n : ℕ} (hn : 1 < n)
    {S : Fin 1 → Matrix (Fin n) (Fin n) ℝ} (hS : (S 0).IsSymm) :
    (stackedLyapunovKron S).rank < n ^ 2 := by
  let lift : (Fin n × Fin n → ℝ) →ₗ[ℝ] (Fin 1 × (Fin n × Fin n) → ℝ) :=
    { toFun := fun v p ↦ v p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : (stackedLyapunovKron S).mulVecLin =
      lift.comp (lyapunovKronRow (S 0)).mulVecLin := by
    ext w ⟨i, q⟩
    fin_cases i
    rfl
  have hle : (stackedLyapunovKron S).rank ≤ (lyapunovKronRow (S 0)).rank := by
    rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp]
    exact Submodule.finrank_map_le lift _
  exact hle.trans_lt (rank_lyapunovKronRow_lt_sq hn hS)

/-! ### 2. Stacked left-multiplication Kronecker rank equivalence -/

/-- Vertical stack of the transposes `(D i)ᵀ` of `D : Fin m → Matrix (Fin n) (Fin n) ℝ`. -/
def stackedTranspose {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m × Fin n) (Fin n) ℝ := Matrix.of fun p j ↦ (D p.1)ᵀ p.2 j

/-- Definitional expansion of `stackedTranspose`. -/
theorem stackedTranspose_def {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    stackedTranspose D = Matrix.of fun p j ↦ (D p.1)ᵀ p.2 j := rfl

@[simp, grind =]
theorem stackedTranspose_apply {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (p : Fin m × Fin n) (j : Fin n) : stackedTranspose D p j = (D p.1)ᵀ p.2 j := rfl

/-- Vertical stack of the left-multiplication Kronecker blocks `(D i)ᵀ ⊗ₖ 1`. -/
def stackedLeftKron {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m × (Fin n × Fin n)) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦ ((D p.1)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) p.2 q

/-- Definitional expansion of `stackedLeftKron`. -/
theorem stackedLeftKron_def {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    stackedLeftKron D = Matrix.of fun p q ↦ ((D p.1)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) p.2 q :=
  rfl

@[simp, grind =]
theorem stackedLeftKron_apply {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (p : Fin m × (Fin n × Fin n)) (q : Fin n × Fin n) :
    stackedLeftKron D p q = ((D p.1)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) p.2 q := rfl

/-- Acting by `stackedLeftKron D` on `X.vec` evaluates `(X * D p.1).vec` at `p.2`. -/
theorem stackedLeftKron_mulVec_vec {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    stackedLeftKron D *ᵥ X.vec = fun p ↦ (X * D p.1).vec p.2 := by
  ext ⟨i, q⟩
  have hblk : (((D i)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ X.vec) q = (X * D i).vec q := by
    rw [kronecker_mulVec_vec, Matrix.one_mul, transpose_transpose]
  rw [← hblk]
  simp [mulVec, dotProduct]

/-- `stackedTranspose D` has rank `n` iff right multiplication by every `D i` has trivial
left kernel. -/
theorem rank_stackedTranspose_eq_iff {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (stackedTranspose D).rank = n ↔
      ∀ X : Matrix (Fin n) (Fin n) ℝ, (∀ i : Fin m, X * D i = 0) → X = 0 := by
  have hrank : (stackedTranspose D).rank = n ↔ Function.Injective (stackedTranspose D).mulVec := by
    simpa using rank_eq_card_iff_mulVec_injective (stackedTranspose D)
  rw [hrank, ← coe_mulVecLin, injective_iff_map_eq_zero]
  have hmul : ∀ v : Fin n → ℝ, stackedTranspose D *ᵥ v = 0 ↔ ∀ i : Fin m, (D i)ᵀ *ᵥ v = 0 :=
    fun v ↦ by simp [funext_iff, Prod.forall, mulVec, dotProduct]
  have hrow : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (r c : Fin n),
      (X * D i) r c = ((D i)ᵀ *ᵥ X r) c :=
    fun X i r c ↦ by simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  refine ⟨fun hinj X hX ↦ ?_, fun hX v hv ↦ ?_⟩
  · ext r c
    refine congr_fun (hinj (X r) ((hmul (X r)).mpr fun i ↦ funext fun k ↦ ?_)) c
    have h0 : (X * D i) r k = 0 := by simp [hX i]
    rw [← hrow, h0]
    rfl
  · rw [mulVecLin_apply, hmul] at hv
    let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ j ↦ v j
    have hX0 : X = 0 := hX X fun i ↦ Matrix.ext fun r c ↦ by rw [hrow]; exact congr_fun (hv i) c
    ext j
    simpa [X] using congr_fun₂ hX0 j j

/-- `stackedLeftKron D` has rank `n ^ 2` iff right multiplication by every `D i` has trivial
left kernel. -/
theorem rank_stackedLeftKron_eq_iff {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (stackedLeftKron D).rank = n ^ 2 ↔
      ∀ X : Matrix (Fin n) (Fin n) ℝ, (∀ i : Fin m, X * D i = 0) → X = 0 := by
  have hrank : (stackedLeftKron D).rank = n ^ 2 ↔
      Function.Injective (stackedLeftKron D).mulVec := by
    simpa [sq] using rank_eq_card_iff_mulVec_injective (stackedLeftKron D)
  rw [hrank, ← coe_mulVecLin, injective_iff_map_eq_zero]
  refine ⟨fun hinj X hX ↦ vec_eq_zero_iff.mp (hinj X.vec ?_), fun hX w hw ↦ ?_⟩
  · rw [mulVecLin_apply, stackedLeftKron_mulVec_vec]
    ext ⟨i, q⟩
    simp [hX i]
  · let X : Matrix (Fin n) (Fin n) ℝ := (vecLinearEquiv ℝ (Fin n) (Fin n)).symm w
    have hwX : X.vec = w := by ext ⟨j, i⟩; simp [X]
    rw [← hwX, vec_eq_zero_iff]
    refine hX X fun i ↦ vec_eq_zero_iff.mp (funext fun q ↦ ?_)
    rw [mulVecLin_apply, ← hwX, stackedLeftKron_mulVec_vec] at hw
    exact congr_fun hw (i, q)

/-- Rank equivalence `(stackedTranspose D).rank = n ↔ (stackedLeftKron D).rank = n ^ 2`. -/
theorem rank_stackedTranspose_eq_iff_rank_stackedLeftKron_eq {m n : ℕ}
    (D : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (stackedTranspose D).rank = n ↔ (stackedLeftKron D).rank = n ^ 2 :=
  (rank_stackedTranspose_eq_iff D).trans (rank_stackedLeftKron_eq_iff D).symm

/-- If one block `D i₀` is a unit, then `stackedTranspose D` has full rank `n`. -/
theorem rank_stackedTranspose_eq_of_isUnit {m n : ℕ} {D : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {i₀ : Fin m} (hi₀ : IsUnit (D i₀)) : (stackedTranspose D).rank = n := by
  rw [rank_stackedTranspose_eq_iff]
  intro X hX
  have hmul : X * D i₀ * (D i₀)⁻¹ = 0 := by rw [hX i₀, Matrix.zero_mul]
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hi₀),
    Matrix.mul_one] at hmul

/-! ### 3. Full-column-rank normal equations and least-squares uniqueness -/

/-- A real matrix `M : Matrix row col ℝ` of full column rank `Fintype.card col` defines an
injective linear map `M.mulVecLin`. -/
theorem mulVecLin_injective_of_rank_eq_card {row col : Type*} [Fintype col]
    {M : Matrix row col ℝ} (hM : M.rank = Fintype.card col) :
    Function.Injective M.mulVecLin := (rank_eq_card_iff_mulVec_injective M).mp hM

section FullColRankNormalEq
variable {row col : Type*} [Fintype row] [Fintype col]

/-- If `M : Matrix row col ℝ` has full column rank, `Mᵀ * M` is positive definite. -/
theorem posDef_transpose_mul_self_of_rank_eq_card {M : Matrix row col ℝ}
    (hM : M.rank = Fintype.card col) : (Mᵀ * M).PosDef := by
  simpa using PosDef.conjTranspose_mul_self M (mulVecLin_injective_of_rank_eq_card hM)

/-- If `M : Matrix row col ℝ` has full column rank, `Mᵀ * M` is invertible. -/
theorem isUnit_transpose_mul_self_of_rank_eq_card [DecidableEq col] {M : Matrix row col ℝ}
    (hM : M.rank = Fintype.card col) : IsUnit (Mᵀ * M) :=
  (posDef_transpose_mul_self_of_rank_eq_card hM).isUnit

/-- Normal-equation left inverse formula `(Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ x₀)) = x₀`. -/
theorem inv_transpose_mul_self_mulVec_transpose_mulVec [DecidableEq col] {M : Matrix row col ℝ}
    (hM : M.rank = Fintype.card col) (x₀ : col → ℝ) :
    (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ (M *ᵥ x₀)) = x₀ := by
  have hdet := (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_rank_eq_card hM)
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hdet, one_mulVec]

/-- Unique least-squares minimizer characterization for `b = M *ᵥ x₀` under full column rank. -/
theorem leastSquares_unique_argmin_of_rank_eq_card {M : Matrix row col ℝ}
    (hM : M.rank = Fintype.card col) {x₀ : col → ℝ} {b : row → ℝ} (hb : b = M *ᵥ x₀)
    (x : col → ℝ) :
    (∑ r : row, (M *ᵥ x₀ - b) r ^ 2 ≤ ∑ r : row, (M *ᵥ x - b) r ^ 2) ∧
      ((∑ r : row, (M *ᵥ x - b) r ^ 2 = ∑ r : row, (M *ᵥ x₀ - b) r ^ 2) ↔ x = x₀) := by
  subst hb
  have hinj := mulVecLin_injective_of_rank_eq_card hM
  have hzero : ∑ r : row, (M *ᵥ x₀ - M *ᵥ x₀) r ^ 2 = 0 := by simp
  rw [hzero]
  refine ⟨Finset.sum_nonneg fun r _ ↦ sq_nonneg _,
    ⟨fun hsum ↦ hinj ?_, fun h ↦ by subst h; simp⟩⟩
  ext r
  have hr := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum r (Finset.mem_univ r)
  simpa [sub_eq_zero] using sq_eq_zero_iff.mp hr

end FullColRankNormalEq

end Papers.arxiv_2606_09302
