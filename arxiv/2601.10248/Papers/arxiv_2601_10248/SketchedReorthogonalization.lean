module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grigori, Daniel Kressner, Nian Shao,
   Igor Simunec, "Restoring Similarity in Randomized Krylov Methods with Applications to
   Eigenvalue Problems and Matrix Functions", arXiv:2601.10248,
   https://arxiv.org/abs/2601.10248, DOI: https://doi.org/10.1137/26m1841641. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2601_10248.KrylovExpansion

/-!
# Optional Sketched Reorthogonalization in Krylov–Schur Restarts (`arXiv:2601.10248`)

This module formalizes the optional sketched reorthogonalization step (`\eqref{eq:optcorrection}`)
of Algorithm 2 in Subsection 3.2
(`eigenvalue.tex`, lines 115–154) of *Restoring Similarity in
Randomized Krylov Methods with Applications to Eigenvalue Problems and Matrix Functions*
(`arXiv:2601.10248`):

1. **Equivalence of sketched orthogonalization (`randGramSchmidtStep_fromCols_eq`)**: when
   `[U_ℓ, U_tail]` is `Ω`-orthonormal and `(Ω * U_tail)ᴴ * (Ω * u_hat_start) = 0`, orthogonalizing
   `u_hat_start` against `[U_ℓ, U_tail]` coincides with orthogonalizing against `U_ℓ` alone.
2. **Sketched orthonormality restoration (`isSketchedOrthonormal_optCorrection`)**: updating
   column `ℓ` of `U_m` with the normalized sketched-reorthogonalized vector restores full
   `Ω`-orthonormality of all `m` columns.
3. **Subspace and Krylov-expansion invariance (`range_optCorrection_eq`,
   `IsKrylovExpansion.optCorrection`)**: updating column `ℓ` preserves `LinearMap.range` and
   preserves `IsKrylovExpansion` with an explicitly constructed similarity-updated Krylov matrix
   `H_opt` and coefficient vector `c_opt`.

## Main declarations

- `Papers.arxiv_2601_10248.randGramSchmidtStep_fromCols_eq`,
  `Papers.arxiv_2601_10248.isSketchedOrthonormal_optCorrection`,
  `Papers.arxiv_2601_10248.range_optCorrection_eq`,
  `Papers.arxiv_2601_10248.IsKrylovExpansion.optCorrection`.

## Source correspondence

- `eigenvalue.tex`, Section `\label{sec:eigenvalue}`,
  Subsection 3.2, `\eqref{eq:optcorrection}` and Alg. `\label{algo}` (lines 115–154):
  `randGramSchmidtStep_fromCols_eq`, `isSketchedOrthonormal_optCorrection`,
  `range_optCorrection_eq`, `IsKrylovExpansion.optCorrection`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2601_10248

section OptionalReorthogonalization

variable {𝕜 d n : Type*} [RCLike 𝕜] [Fintype d] [Fintype n]

private lemma vecMulVec_star_mul_right {m k p : Type*} [Fintype k]
    (u : m → 𝕜) (c : k → 𝕜) (V : Matrix k p 𝕜) :
    Matrix.vecMulVec u (star c) * V = Matrix.vecMulVec u (star (Vᴴ *ᵥ c)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma isSketchedOrthonormal_left_of_fromCols {ℓ t : ℕ}
    {Ω : Matrix d n 𝕜} {U_ℓ : Matrix n (Fin ℓ) 𝕜} {U_tail : Matrix n (Fin t) 𝕜}
    (h_tilde : IsSketchedOrthonormal Ω (Matrix.fromCols U_ℓ U_tail)) :
    IsSketchedOrthonormal Ω U_ℓ := by
  classical
  rw [isSketchedOrthonormal_iff] at h_tilde ⊢
  ext i j
  have hij := congr_fun (congr_fun h_tilde (Sum.inl i)) (Sum.inl j)
  rw [Matrix.mul_fromCols, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromRows_mul_fromCols] at hij
  simpa [Matrix.one_apply] using hij

private lemma sketched_cross_zero_of_fromCols {ℓ t : ℕ}
    {Ω : Matrix d n 𝕜} {U_ℓ : Matrix n (Fin ℓ) 𝕜} {U_tail : Matrix n (Fin t) 𝕜}
    (h_tilde : IsSketchedOrthonormal Ω (Matrix.fromCols U_ℓ U_tail)) :
    (Ω * U_ℓ)ᴴ * (Ω * U_tail) = 0 := by
  classical
  rw [isSketchedOrthonormal_iff] at h_tilde
  ext i j
  have hij := congr_fun (congr_fun h_tilde (Sum.inl i)) (Sum.inr j)
  rw [Matrix.mul_fromCols, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromRows_mul_fromCols] at hij
  simpa using hij

/-- **Optional sketched reorthogonalization**:
if `[U_ℓ, U_tail]` is `Ω`-orthonormal and `(Ω * U_tail)ᴴ * (Ω * u_hat_start) = 0`, then running
randomized Gram–Schmidt against `[U_ℓ, U_tail]` produces the exact same vector as running
randomized Gram–Schmidt against `U_ℓ` alone. -/
theorem randGramSchmidtStep_fromCols_eq [DecidableEq n] [DecidableEq d] {ℓ t : ℕ}
    (Ω : Matrix d n 𝕜) (U_ℓ : Matrix n (Fin ℓ) 𝕜) (U_tail : Matrix n (Fin t) 𝕜)
    (u_hat_start : EuclideanSpace 𝕜 n)
    (h_tilde : IsSketchedOrthonormal Ω (Matrix.fromCols U_ℓ U_tail))
    (h_tail_orth : (Ω * U_tail)ᴴ.toEuclideanLin (Ω.toEuclideanLin u_hat_start) = 0) :
    randGramSchmidtStep Ω (Matrix.fromCols U_ℓ U_tail) u_hat_start =
      randGramSchmidtStep Ω U_ℓ u_hat_start := by
  classical
  have hUℓ := isSketchedOrthonormal_left_of_fromCols h_tilde
  rw [randGramSchmidtStep_def, randGramSchmidtStep_def, h_tilde.pinv_sketched, hUℓ.pinv_sketched,
    show Matrix.fromCols U_ℓ U_tail * (Ω * Matrix.fromCols U_ℓ U_tail)ᴴ * Ω =
      U_ℓ * (Ω * U_ℓ)ᴴ * Ω + U_tail * (Ω * U_tail)ᴴ * Ω by
      rw [Matrix.mul_fromCols, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
        Matrix.fromCols_mul_fromRows, Matrix.add_mul]]
  have hadd : (U_ℓ * (Ω * U_ℓ)ᴴ * Ω + U_tail * (Ω * U_tail)ᴴ * Ω).toEuclideanLin u_hat_start =
      (U_ℓ * (Ω * U_ℓ)ᴴ * Ω).toEuclideanLin u_hat_start +
        (U_tail * (Ω * U_tail)ᴴ * Ω).toEuclideanLin u_hat_start := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have htail_zero : (U_tail * (Ω * U_tail)ᴴ * Ω).toEuclideanLin u_hat_start = 0 := by
    apply WithLp.ofLp_injective 2
    have h_of : (Ω * U_tail)ᴴ *ᵥ (Ω *ᵥ u_hat_start.ofLp) = 0 := by
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_zero] using congr_arg (WithLp.ofLp (p := 2)) h_tail_orth
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, h_of, Matrix.mulVec_zero, WithLp.ofLp_zero]
  rw [hadd, htail_zero, add_zero]

private lemma optCorrection_orth_tail [DecidableEq n] [DecidableEq d] {ℓ t : ℕ}
    (Ω : Matrix d n 𝕜) (U_ℓ : Matrix n (Fin ℓ) 𝕜) (U_tail : Matrix n (Fin t) 𝕜)
    (u_hat_start : EuclideanSpace 𝕜 n) (α : 𝕜) (u_new : EuclideanSpace 𝕜 n)
    (hu_new : u_new = α • randGramSchmidtStep Ω U_ℓ u_hat_start)
    (hcross : (Ω * U_ℓ)ᴴ * (Ω * U_tail) = 0)
    (h_tail_orth : (Ω * U_tail)ᴴ.toEuclideanLin (Ω.toEuclideanLin u_hat_start) = 0) :
    (Ω * U_tail)ᴴ *ᵥ (Ω *ᵥ u_new.ofLp) = 0 := by
  classical
  have h1 : (Ω * U_tail)ᴴ *ᵥ (Ω *ᵥ u_hat_start.ofLp) = 0 := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_zero] using congr_arg (WithLp.ofLp (p := 2)) h_tail_orth
  have h2 : (Ω * U_tail)ᴴ * (Ω * U_ℓ) = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose (Ω * U_ℓ), ← Matrix.conjTranspose_mul, hcross,
      Matrix.conjTranspose_zero]
  have hzero_mat : (Ω * U_tail)ᴴ * Ω * (U_ℓ * (Ω * U_ℓ).pinv * Ω) = 0 := by
    rw [show (Ω * U_tail)ᴴ * Ω * (U_ℓ * (Ω * U_ℓ).pinv * Ω) =
      ((Ω * U_tail)ᴴ * (Ω * U_ℓ)) * (Ω * U_ℓ).pinv * Ω by simp only [Matrix.mul_assoc],
      h2, Matrix.zero_mul, Matrix.zero_mul]
  rw [hu_new, WithLp.ofLp_smul, randGramSchmidtStep_def, WithLp.ofLp_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_sub, h1, zero_sub, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hzero_mat,
    Matrix.zero_mulVec, neg_zero, smul_zero]

/-- **Sketched orthonormality after optional reorthogonalization**:
if `U_ℓ` (first `ℓ` columns of `U_m`) and `U_tail` (last `m - ℓ - 1` columns of `U_m`) jointly form
an `Ω`-orthonormal matrix `fromCols U_ℓ U_tail`, `(Ω * U_tail)ᴴ * (Ω * u_hat_start) = 0`, and
`u_new = α • randGramSchmidtStep Ω U_ℓ u_hat_start` satisfies `‖Ω.toEuclideanLin u_new‖ = 1`, then
updating column `ℓ` of `U_m` to `u_new` makes the full `m`-column matrix `Ω`-orthonormal. -/
theorem isSketchedOrthonormal_optCorrection [DecidableEq n] [DecidableEq d] {m ℓ : ℕ}
    (hℓm : ℓ < m) (Ω : Matrix d n 𝕜) (U_m : Matrix n (Fin m) 𝕜) (u_hat_start : EuclideanSpace 𝕜 n)
    (α : 𝕜) (u_new : EuclideanSpace 𝕜 n)
    (hu_new : u_new = α • randGramSchmidtStep Ω
      (Matrix.of fun i (j : Fin ℓ) ↦ U_m i (Fin.castLE hℓm.le j)) u_hat_start)
    (hu_norm : ‖Ω.toEuclideanLin u_new‖ = 1)
    (h_tilde : IsSketchedOrthonormal Ω (Matrix.fromCols
      (Matrix.of fun i (j : Fin ℓ) ↦ U_m i (Fin.castLE hℓm.le j))
      (Matrix.of fun i (j : Fin (m - ℓ - 1)) ↦ U_m i ⟨ℓ + 1 + j.val, by omega⟩)))
    (h_tail_orth :
      (Ω * Matrix.of fun i (j : Fin (m - ℓ - 1)) ↦ U_m i ⟨ℓ + 1 + j.val, by omega⟩)ᴴ.toEuclideanLin
        (Ω.toEuclideanLin u_hat_start) = 0) :
    IsSketchedOrthonormal Ω (U_m.updateCol ⟨ℓ, hℓm⟩ u_new.ofLp) := by
  classical
  let U_ℓ : Matrix n (Fin ℓ) 𝕜 := Matrix.of fun i (j : Fin ℓ) ↦ U_m i (Fin.castLE hℓm.le j)
  let U_tail : Matrix n (Fin (m - ℓ - 1)) 𝕜 :=
    Matrix.of fun i (j : Fin (m - ℓ - 1)) ↦ U_m i ⟨ℓ + 1 + j.val, by omega⟩
  let uCol : Matrix n (Fin 1) 𝕜 := Matrix.replicateCol (Fin 1) u_new.ofLp
  let M := Matrix.fromCols (Matrix.fromCols U_ℓ U_tail) uCol
  have hgs_ℓ : (Ω * U_ℓ)ᴴ *ᵥ (Ω *ᵥ u_new.ofLp) = 0 := by
    rw [hu_new, WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      conjTranspose_mul_mulVec_randGramSchmidtStep, smul_zero]
  have hgs_tail := optCorrection_orth_tail Ω U_ℓ U_tail u_hat_start α u_new hu_new
    (sketched_cross_zero_of_fromCols h_tilde) h_tail_orth
  have hM_orth : (Ω * M)ᴴ * (Ω * M) = 1 := by
    have hmul_col : ∀ {p : ℕ} (W : Matrix n (Fin p) 𝕜) (i : Fin p),
        ((Ω * W)ᴴ * (Ω * uCol)) i 0 = ((Ω * W)ᴴ *ᵥ (Ω *ᵥ u_new.ofLp)) i := fun W i ↦ by
      have hcol : ∀ d', (Ω * uCol) d' 0 = (Ω *ᵥ u_new.ofLp) d' := fun d' ↦ by
        simp [uCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, hcol, Matrix.mulVec, dotProduct]
    have htilde_col : (Ω * Matrix.fromCols U_ℓ U_tail)ᴴ * (Ω * uCol) = 0 := by
      ext a _
      rw [Matrix.mul_fromCols, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
        Matrix.fromRows_mul]
      rcases a with a | a
      · exact (hmul_col U_ℓ a).trans (congr_fun hgs_ℓ a)
      · exact (hmul_col U_tail a).trans (congr_fun hgs_tail a)
    have hcol_tilde : (Ω * uCol)ᴴ * (Ω * Matrix.fromCols U_ℓ U_tail) = 0 := by
      rw [← Matrix.conjTranspose_conjTranspose (Ω * Matrix.fromCols U_ℓ U_tail),
        ← Matrix.conjTranspose_mul, htilde_col, Matrix.conjTranspose_zero]
    have hinner_self : (Ω * uCol)ᴴ * (Ω * uCol) = 1 := by
      have hsum : ∑ d' : d, starRingEnd 𝕜 ((Ω *ᵥ u_new.ofLp) d') * (Ω *ᵥ u_new.ofLp) d' = 1 := by
        simpa only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, WithLp.ofLp_toLp, mul_comm, hu_norm] using
          (by rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num :
            ⟪Ω.toEuclideanLin u_new, Ω.toEuclideanLin u_new⟫_𝕜 = (1 : 𝕜))
      ext a b
      simp only [uCol, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.eq_zero a, Fin.eq_zero b, ite_true]
      simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using hsum
    rw [show M = Matrix.fromCols (Matrix.fromCols U_ℓ U_tail) uCol from rfl, Matrix.mul_fromCols,
      Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols,
      (isSketchedOrthonormal_iff).mp h_tilde, hinner_self, htilde_col, hcol_tilde,
      Matrix.fromBlocks_one]
  let f : Fin m → (Fin ℓ ⊕ Fin (m - ℓ - 1)) ⊕ Fin 1 := fun j ↦
    if hlt : j.val < ℓ then Sum.inl (Sum.inl ⟨j.val, hlt⟩)
    else if heq : j.val = ℓ then Sum.inr 0 else Sum.inl (Sum.inr ⟨j.val - (ℓ + 1), by omega⟩)
  let g : (Fin ℓ ⊕ Fin (m - ℓ - 1)) ⊕ Fin 1 → Fin m :=
    Sum.elim (Sum.elim (Fin.castLE hℓm.le) fun i ↦ ⟨ℓ + 1 + i.val, by omega⟩) fun _ ↦ ⟨ℓ, hℓm⟩
  let e : Fin m ≃ (Fin ℓ ⊕ Fin (m - ℓ - 1)) ⊕ Fin 1 := ⟨f, g, fun j ↦ by
    dsimp [f, g]
    by_cases hlt : j.val < ℓ
    · rw [dite_eq_left hlt]; rfl
    · by_cases heq : j.val = ℓ
      · rw [dite_eq_right hlt, dite_eq_left heq]; exact Fin.ext heq.symm
      · rw [dite_eq_right hlt, dite_eq_right heq]; exact Fin.ext (by dsimp; omega),
    fun x ↦ by
      rcases x with (i | i) | i
      · simp [f, g]
      · simp [f, g, show ¬ ℓ + 1 + i.val < ℓ by omega, show ℓ + 1 + i.val ≠ ℓ by omega]
      · simp [f, g, Fin.fin_one_eq_zero i]⟩
  rw [isSketchedOrthonormal_iff, show U_m.updateCol ⟨ℓ, hℓm⟩ u_new.ofLp = M.submatrix id e by
    ext r j
    change U_m.updateCol ⟨ℓ, hℓm⟩ u_new.ofLp r j = M r (f j)
    by_cases hlt : j.val < ℓ
    · have hne : j ≠ ⟨ℓ, hℓm⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      simp [M, f, U_ℓ, hlt, Matrix.updateCol_ne hne]
    · by_cases heq : j.val = ℓ
      · have hj : j = ⟨ℓ, hℓm⟩ := Fin.ext heq; subst hj; simp [M, f, uCol]
      · have hne : j ≠ ⟨ℓ, hℓm⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
        simp [M, f, U_tail, hlt, heq, Matrix.updateCol_ne hne,
          show (⟨ℓ + 1 + (j.val - (ℓ + 1)), by omega⟩ : Fin m) = j from Fin.ext (by dsimp; omega)]]
  ext i j
  rw [show (Ω * M.submatrix id e)ᴴ * (Ω * M.submatrix id e) =
      ((Ω * M)ᴴ * (Ω * M)).submatrix e e by
      ext a b; simp [Matrix.mul_apply, Matrix.conjTranspose_apply],
    Matrix.submatrix_apply, congr_fun (congr_fun hM_orth (e i)) (e j)]
  simp only [Matrix.one_apply, e.apply_eq_iff_eq]

/-- **Range invariance under optional sketched reorthogonalization**:
if `U_ℓ` gives the first `ℓ` columns of `U_m`, column `ℓ` of `U_m` equals
`α₀ • u_hat_start + U_ℓ * y₀` (`α₀ ≠ 0`), and `u_new = α • randGramSchmidtStep Ω U_ℓ u_hat_start`
with `α ≠ 0`, then updating column `ℓ` of `U_m` to `u_new` leaves `LinearMap.range` unchanged. -/
theorem range_optCorrection_eq [DecidableEq n] {m ℓ : ℕ} (hℓm : ℓ < m)
    (Ω : Matrix d n 𝕜) (U_m : Matrix n (Fin m) 𝕜) (u_hat_start : EuclideanSpace 𝕜 n)
    {α₀ α : 𝕜} (y₀ : Fin ℓ → 𝕜) (hα₀ : α₀ ≠ 0) (hα : α ≠ 0)
    (hcolℓ : U_m.col ⟨ℓ, hℓm⟩ = α₀ • u_hat_start.ofLp +
      (Matrix.of fun i (j : Fin ℓ) ↦ U_m i (Fin.castLE hℓm.le j)) *ᵥ y₀) :
    let U_ℓ : Matrix n (Fin ℓ) 𝕜 := Matrix.of fun i (j : Fin ℓ) ↦ U_m i (Fin.castLE hℓm.le j)
    let u_new : EuclideanSpace 𝕜 n := α • randGramSchmidtStep Ω U_ℓ u_hat_start
    LinearMap.range (U_m.updateCol ⟨ℓ, hℓm⟩ u_new.ofLp).toEuclideanLin =
      LinearMap.range U_m.toEuclideanLin := by
  classical
  dsimp only
  let U_ℓ : Matrix n (Fin ℓ) 𝕜 := Matrix.of fun i (j : Fin ℓ) ↦ U_m i (Fin.castLE hℓm.le j)
  let u_new : EuclideanSpace 𝕜 n := α • randGramSchmidtStep Ω U_ℓ u_hat_start
  let U_opt := U_m.updateCol ⟨ℓ, hℓm⟩ u_new.ofLp
  have hUℓ_le : ∀ (W : Matrix n (Fin m) 𝕜),
      (∀ j : Fin ℓ, W.col (Fin.castLE hℓm.le j) = U_ℓ.col j) →
      LinearMap.range U_ℓ.toEuclideanLin ≤ LinearMap.range W.toEuclideanLin := fun W hW ↦ by
    rw [range_toEuclideanLin_eq_span_cols, range_toEuclideanLin_eq_span_cols, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [← hW j]
    exact Submodule.subset_span ⟨Fin.castLE hℓm.le j, rfl⟩
  have hUℓ_le_m := hUℓ_le U_m fun j ↦ by ext i; simp [U_ℓ, Matrix.col_apply]
  have hUℓ_le_opt := hUℓ_le U_opt fun j ↦ by
    have hne : Fin.castLE hℓm.le j ≠ ⟨ℓ, hℓm⟩ := fun h ↦ Nat.ne_of_lt j.isLt (congr_arg Fin.val h)
    ext i
    simp [U_ℓ, U_opt, Matrix.col_apply, Matrix.updateCol_ne hne]
  have hcol_opt_ℓ : WithLp.toLp 2 (U_opt.col ⟨ℓ, hℓm⟩) = u_new := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [U_opt, Matrix.col_apply]
  have hcol_m_ℓ : WithLp.toLp 2 (U_m.col ⟨ℓ, hℓm⟩) =
      α₀ • u_hat_start + U_ℓ.toEuclideanLin (WithLp.toLp 2 y₀) := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hcolℓ
  have hgs_proj : (U_ℓ * (Ω * U_ℓ).pinv * Ω).toEuclideanLin u_hat_start =
      U_ℓ.toEuclideanLin (((Ω * U_ℓ).pinv * Ω).toEuclideanLin u_hat_start) := by
    simp only [Matrix.toEuclideanLin, Matrix.mul_assoc, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same]
  have hu_start_m : u_hat_start ∈ LinearMap.range U_m.toEuclideanLin := by
    have hm_mem : WithLp.toLp 2 (U_m.col ⟨ℓ, hℓm⟩) ∈ LinearMap.range U_m.toEuclideanLin := by
      rw [range_toEuclideanLin_eq_span_cols]
      exact Submodule.subset_span ⟨⟨ℓ, hℓm⟩, rfl⟩
    rw [hcol_m_ℓ] at hm_mem
    rw [show u_hat_start = α₀⁻¹ • ((α₀ • u_hat_start + U_ℓ.toEuclideanLin (WithLp.toLp 2 y₀)) -
        U_ℓ.toEuclideanLin (WithLp.toLp 2 y₀)) by rw [add_sub_cancel_right, inv_smul_smul₀ hα₀]]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hm_mem (hUℓ_le_m ⟨_, rfl⟩))
  have hu_start_opt : u_hat_start ∈ LinearMap.range U_opt.toEuclideanLin := by
    have hopt_mem : u_new ∈ LinearMap.range U_opt.toEuclideanLin := by
      rw [← hcol_opt_ℓ, range_toEuclideanLin_eq_span_cols]
      exact Submodule.subset_span ⟨⟨ℓ, hℓm⟩, rfl⟩
    rw [show u_hat_start = α⁻¹ • u_new +
        U_ℓ.toEuclideanLin (((Ω * U_ℓ).pinv * Ω).toEuclideanLin u_hat_start) by
      dsimp [u_new]
      rw [inv_smul_smul₀ hα, randGramSchmidtStep_def, hgs_proj, sub_add_cancel]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hopt_mem) (hUℓ_le_opt ⟨_, rfl⟩)
  apply le_antisymm
  · rw [range_toEuclideanLin_eq_span_cols, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = ⟨ℓ, hℓm⟩
    · subst hk
      change WithLp.toLp 2 (U_opt.col ⟨ℓ, hℓm⟩) ∈ LinearMap.range U_m.toEuclideanLin
      dsimp [u_new] at hcol_opt_ℓ
      rw [hcol_opt_ℓ, randGramSchmidtStep_def, hgs_proj]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hu_start_m (hUℓ_le_m ⟨_, rfl⟩))
    · rw [show U_opt.col k = U_m.col k by ext i; simp [U_opt, Matrix.col_apply, hk],
        range_toEuclideanLin_eq_span_cols]
      exact Submodule.subset_span ⟨k, rfl⟩
  · rw [range_toEuclideanLin_eq_span_cols, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = ⟨ℓ, hℓm⟩
    · subst hk
      rw [hcol_m_ℓ]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu_start_opt) (hUℓ_le_opt ⟨_, rfl⟩)
    · rw [show U_m.col k = U_opt.col k by ext i; simp [U_opt, Matrix.col_apply, hk],
        range_toEuclideanLin_eq_span_cols]
      exact Submodule.subset_span ⟨k, rfl⟩

private def optBasisMat {m ℓ : ℕ} (hℓm : ℓ < m) (γ : 𝕜) (z : Fin ℓ → 𝕜) :
    Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ if j = ⟨ℓ, hℓm⟩ then
    (if hi : i.val < ℓ then z ⟨i.val, hi⟩ else if i = ⟨ℓ, hℓm⟩ then γ else 0)
  else (if i = j then 1 else 0)

private lemma optBasisMat_col_ne {m ℓ : ℕ} (hℓm : ℓ < m) (γ : 𝕜) (z : Fin ℓ → 𝕜) {i j : Fin m}
    (hj : j ≠ ⟨ℓ, hℓm⟩) : optBasisMat hℓm γ z i j = if i = j then 1 else 0 := by
  dsimp [optBasisMat]
  rw [ite_eq_right hj]

private lemma optBasisMat_lt {m ℓ : ℕ} (hℓm : ℓ < m) (γ : 𝕜) (z : Fin ℓ → 𝕜) {i : Fin m}
    (hi : i.val < ℓ) : optBasisMat hℓm γ z i ⟨ℓ, hℓm⟩ = z ⟨i.val, hi⟩ := by
  dsimp [optBasisMat]
  rw [ite_eq_left rfl, dite_eq_left hi]

private lemma optBasisMat_self {m ℓ : ℕ} (hℓm : ℓ < m) (γ : 𝕜) (z : Fin ℓ → 𝕜) :
    optBasisMat hℓm γ z ⟨ℓ, hℓm⟩ ⟨ℓ, hℓm⟩ = γ := by
  dsimp [optBasisMat]
  rw [ite_eq_left rfl, dite_eq_right (lt_irrefl ℓ), ite_eq_left rfl]

private lemma optBasisMat_ge_ne {m ℓ : ℕ} (hℓm : ℓ < m) (γ : 𝕜) (z : Fin ℓ → 𝕜) {i : Fin m}
    (hnot : ¬ i.val < ℓ) (hne : i ≠ ⟨ℓ, hℓm⟩) : optBasisMat hℓm γ z i ⟨ℓ, hℓm⟩ = 0 := by
  dsimp [optBasisMat]
  rw [ite_eq_left rfl, dite_eq_right hnot, ite_eq_right hne]

private lemma optBasisMat_inv_mul {m ℓ : ℕ} (hℓm : ℓ < m) {γ : 𝕜} (hγ : γ ≠ 0) (z : Fin ℓ → 𝕜) :
    optBasisMat hℓm γ⁻¹ (-(γ⁻¹ • z)) * optBasisMat hℓm γ z = 1 := by
  classical
  let jℓ : Fin m := ⟨ℓ, hℓm⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j = jℓ
  · subst hj
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jℓ), optBasisMat_self]
    by_cases hi : i = jℓ
    · subst hi
      rw [Finset.sum_eq_zero (fun k hk ↦ by
        have hkne := (Finset.mem_erase.mp hk).1
        rw [optBasisMat_col_ne hℓm _ _ hkne, ite_eq_right hkne.symm, zero_mul]),
        add_zero, ite_eq_left rfl, optBasisMat_self, inv_mul_cancel₀ hγ]
    · rw [show ∑ k ∈ Finset.univ.erase jℓ,
          optBasisMat hℓm γ⁻¹ (-(γ⁻¹ • z)) i k * optBasisMat hℓm γ z k jℓ =
          optBasisMat hℓm γ z i jℓ from by
        rw [Finset.sum_eq_single i (fun k hk hki ↦ by
          rw [optBasisMat_col_ne hℓm _ _ (Finset.mem_erase.mp hk).1,
            ite_eq_right hki.symm, zero_mul])
          (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hnot),
          optBasisMat_col_ne hℓm _ _ hi, ite_eq_left rfl, one_mul], ite_eq_right hi]
      by_cases hi_lt : i.val < ℓ
      · rw [optBasisMat_lt hℓm _ _ hi_lt, optBasisMat_lt hℓm _ _ hi_lt]
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        calc -(γ⁻¹ * z ⟨i.val, hi_lt⟩) * γ + z ⟨i.val, hi_lt⟩ =
            z ⟨i.val, hi_lt⟩ - (γ⁻¹ * γ) * z ⟨i.val, hi_lt⟩ := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hγ, one_mul, sub_self]
      · rw [optBasisMat_ge_ne hℓm _ _ hi_lt hi, optBasisMat_ge_ne hℓm _ _ hi_lt hi,
          zero_mul, add_zero]
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [optBasisMat_col_ne hℓm _ _ hj, ite_eq_right hkj, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ j) hnot), optBasisMat_col_ne hℓm _ _ hj,
      optBasisMat_col_ne hℓm _ _ hj]
    by_cases hij : i = j <;> simp [hij]

private lemma optBasisMat_mul_eq_updateCol {n' : Type*} {m ℓ : ℕ} (hℓm : ℓ < m)
    (γ : 𝕜) (z : Fin ℓ → 𝕜) (U_ℓ : Matrix n' (Fin ℓ) 𝕜) (U_m : Matrix n' (Fin m) 𝕜)
    (hcols : ∀ j : Fin ℓ, U_m.col (Fin.castLE hℓm.le j) = U_ℓ.col j) :
    U_m.updateCol ⟨ℓ, hℓm⟩ (γ • U_m.col ⟨ℓ, hℓm⟩ + U_ℓ *ᵥ z) = U_m * optBasisMat hℓm γ z := by
  classical
  let jℓ : Fin m := ⟨ℓ, hℓm⟩
  ext r j
  by_cases hj : j = jℓ
  · subst hj
    rw [Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jℓ),
      optBasisMat_self, mul_comm (U_m r jℓ) γ]
    congr 1
    rw [Matrix.mulVec, dotProduct]
    let s : Finset (Fin m) := Finset.univ.image (Fin.castLE hℓm.le)
    have hsub : s ⊆ Finset.univ.erase jℓ := Finset.image_subset_iff.mpr fun a _ ↦
      Finset.mem_erase.mpr ⟨fun h ↦ Nat.ne_of_lt a.isLt (congr_arg Fin.val h), Finset.mem_univ _⟩
    rw [← Finset.sum_subset hsub (fun k hk hns ↦ by
        have hnot : ¬ k.val < ℓ := fun hlt ↦ hns (Finset.mem_image.mpr
          ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [optBasisMat_ge_ne hℓm γ z hnot (Finset.mem_erase.mp hk).1, mul_zero]),
      show ∑ x ∈ s, U_m r x * optBasisMat hℓm γ z x jℓ = ∑ a : Fin ℓ,
        U_m r (Fin.castLE hℓm.le a) * optBasisMat hℓm γ z (Fin.castLE hℓm.le a) jℓ from
        Finset.sum_image fun a _ b _ hab ↦ Fin.ext (by simpa using congr_arg Fin.val hab)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [optBasisMat_lt hℓm γ z a.isLt, show U_m r (Fin.castLE hℓm.le a) = U_ℓ r a from by
      simpa [Matrix.col_apply] using congr_fun (hcols a) r]
    rfl
  · rw [Matrix.updateCol_ne hj, Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [optBasisMat_col_ne hℓm γ z hj, ite_eq_right hkj, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ j) hnot),
      optBasisMat_col_ne hℓm γ z hj, ite_eq_left rfl, mul_one]

private lemma optBasisMat_conj_gt {m ℓ : ℕ} (hℓm : ℓ < m) (γ : 𝕜) (z : Fin ℓ → 𝕜)
    (H_m : Matrix (Fin m) (Fin m) 𝕜)
    (hHm_lead : ∀ i s : Fin m, s.val < ℓ → ℓ < i.val → H_m i s = 0) :
    ∀ i k : Fin m, ℓ < i.val → ℓ ≤ k.val →
      (optBasisMat hℓm γ⁻¹ (-(γ⁻¹ • z)) * H_m * optBasisMat hℓm γ z) i k =
        if k.val = ℓ then H_m i k * γ else H_m i k := by
  classical
  let jℓ : Fin m := ⟨ℓ, hℓm⟩
  intro i k hi _
  have hrow_i : ∀ s : Fin m, optBasisMat hℓm γ⁻¹ (-(γ⁻¹ • z)) i s = if i = s then 1 else 0 :=
    fun s ↦ by
      by_cases hs : s = jℓ
      · subst hs
        have hine : i ≠ jℓ := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [jℓ] at *; omega
        rw [optBasisMat_ge_ne hℓm _ _ (by omega) hine, ite_eq_right hine]
      · exact optBasisMat_col_ne hℓm _ _ hs
  have hCH : ∀ s : Fin m, (optBasisMat hℓm γ⁻¹ (-(γ⁻¹ • z)) * H_m) i s = H_m i s := fun s ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun r _ hri ↦ by
        rw [hrow_i r, ite_eq_right hri.symm, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ i) hnot), hrow_i i, ite_eq_left rfl, one_mul]
  by_cases hk_eq : k.val = ℓ
  · have hkj : k = jℓ := Fin.ext hk_eq
    subst hkj
    rw [ite_eq_left rfl, Matrix.mul_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jℓ), hCH jℓ, optBasisMat_self,
      Finset.sum_eq_zero (fun s hs ↦ by
        by_cases hslt : s.val < ℓ
        · rw [hCH s, hHm_lead i s hslt hi, zero_mul]
        · rw [optBasisMat_ge_ne hℓm γ z hslt (Finset.mem_erase.mp hs).1, mul_zero]), add_zero]
  · have hkj : k ≠ jℓ := fun h ↦ hk_eq (congr_arg Fin.val h)
    rw [ite_eq_right hk_eq, Matrix.mul_apply, Finset.sum_eq_single k (fun s _ hsk ↦ by
        rw [optBasisMat_col_ne hℓm γ z hkj, ite_eq_right hsk, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ k) hnot), hCH k,
      optBasisMat_col_ne hℓm γ z hkj, ite_eq_left rfl, mul_one]

private lemma hm_lead_zero_of_isKrylovExpansion {m ℓ : ℕ} {A : Matrix n n 𝕜} {hℓm : ℓ < m}
    {U_ℓ : Matrix n (Fin ℓ) 𝕜} {H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {u_start : EuclideanSpace 𝕜 n} {c_ℓ : Fin ℓ → 𝕜}
    {U_m : Matrix n (Fin m) 𝕜} {H_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_next : EuclideanSpace 𝕜 n} {c_m : Fin m → 𝕜}
    (h : IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_m H_m u_next c_m) :
    ∀ i s : Fin m, s.val < ℓ → ℓ < i.val → H_m i s = 0 := by
  classical
  rcases isKrylovExpansion_iff.mp h with
    ⟨hAUℓ, hUm_inj, hAUm, hcols, ⟨α, y, hα, hcolℓ⟩, -, -, hc_zero, -⟩
  let jℓ : Fin m := ⟨ℓ, hℓm⟩
  intro i s hs hi
  let s' : Fin ℓ := ⟨s.val, hs⟩
  let w : Fin m → 𝕜 := fun r ↦
    if hr : r.val < ℓ then H_ℓ ⟨r.val, hr⟩ s' - (star (c_ℓ s') * α⁻¹) * y ⟨r.val, hr⟩
    else if r = jℓ then star (c_ℓ s') * α⁻¹ else 0
  have hUw : U_m *ᵥ w = U_ℓ *ᵥ (H_ℓ.col s') + star (c_ℓ s') • u_start.ofLp := by
    ext a
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jℓ)]
    let sImg : Finset (Fin m) := Finset.univ.image (Fin.castLE hℓm.le)
    have hsub : sImg ⊆ Finset.univ.erase jℓ := Finset.image_subset_iff.mpr fun b _ ↦
      Finset.mem_erase.mpr ⟨fun h ↦ Nat.ne_of_lt b.isLt (congr_arg Fin.val h), Finset.mem_univ _⟩
    have hw_lead : ∑ r ∈ Finset.univ.erase jℓ, U_m a r * w r =
        (U_ℓ *ᵥ (H_ℓ.col s')) a - (star (c_ℓ s') * α⁻¹) * (U_ℓ *ᵥ y) a := by
      rw [← Finset.sum_subset hsub (fun r hr hns ↦ by
          have hnot : ¬ r.val < ℓ := fun hlt ↦ hns (Finset.mem_image.mpr
            ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [w, hnot, (Finset.mem_erase.mp hr).1]),
        show ∑ r ∈ sImg, U_m a r * w r =
          ∑ b : Fin ℓ, U_m a (Fin.castLE hℓm.le b) * w (Fin.castLE hℓm.le b) from
          Finset.sum_image fun b1 _ b2 _ hb ↦ Fin.ext (by simpa using congr_arg Fin.val hb),
        show ∑ b : Fin ℓ, U_m a (Fin.castLE hℓm.le b) * w (Fin.castLE hℓm.le b) =
          ∑ b : Fin ℓ, (U_ℓ a b * H_ℓ.col s' b - (star (c_ℓ s') * α⁻¹) * (U_ℓ a b * y b)) from
          Finset.sum_congr rfl fun b _ ↦ by
            have hcol_b : U_m a (Fin.castLE hℓm.le b) = U_ℓ a b := by
              simpa [Matrix.col_apply] using congr_fun (hcols b) a
            simp [w, b.isLt, hcol_b, Matrix.col_apply]
            ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [show U_m a jℓ * w jℓ = (star (c_ℓ s') * α⁻¹) * U_m.col jℓ a by
      simp [w, jℓ, Matrix.col_apply, mul_comm], hw_lead,
      show u_start.ofLp = α⁻¹ • U_m.col jℓ - α⁻¹ • (U_ℓ *ᵥ y) by
        rw [hcolℓ, smul_add, add_sub_cancel_right, inv_smul_smul₀ hα]]
    simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have heq : U_m *ᵥ (H_m.col s) = U_m *ᵥ w := calc
    U_m *ᵥ (H_m.col s) = A *ᵥ (U_m.col s) := by
      ext a
      simpa [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply, hc_zero s (by omega)] using
        (congr_fun (congr_arg (fun M : Matrix n (Fin m) 𝕜 ↦ M.col s) hAUm) a).symm
    _ = A *ᵥ (U_ℓ.col s') := by rw [show s = Fin.castLE hℓm.le s' from Fin.ext rfl, hcols s']
    _ = U_ℓ *ᵥ (H_ℓ.col s') + star (c_ℓ s') • u_start.ofLp := by
      ext a
      simpa [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply, mul_comm] using
        (congr_fun (congr_arg (fun M : Matrix n (Fin ℓ) 𝕜 ↦ M.col s') hAUℓ) a)
    _ = U_m *ᵥ w := hUw.symm
  have hwi : w i = 0 := by
    have hine : i ≠ jℓ := fun h ↦ by have := congr_arg Fin.val h; dsimp [jℓ] at *; omega
    simp [w, show ¬ i.val < ℓ by omega, hine]
  have hi_entry := congr_fun (hUm_inj heq) i
  rwa [Matrix.col_apply, hwi] at hi_entry

/-- **Optional reorthogonalization preserves `IsKrylovExpansion`**: replacing column `ℓ` of `U_m`
with `γ • col_ℓ(U_m) + U_ℓ *ᵥ z` (`γ ≠ 0`) produces an updated Krylov matrix `H_opt` and
coefficient vector `c_opt` satisfying `IsKrylovExpansion`. -/
theorem IsKrylovExpansion.optCorrection {m ℓ : ℕ}
    {A : Matrix n n 𝕜} {hℓm : ℓ < m} {U_ℓ : Matrix n (Fin ℓ) 𝕜} {H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {u_start : EuclideanSpace 𝕜 n} {c_ℓ : Fin ℓ → 𝕜}
    {U_m : Matrix n (Fin m) 𝕜} {H_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_next : EuclideanSpace 𝕜 n} {c_m : Fin m → 𝕜}
    (h : IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_m H_m u_next c_m)
    {γ : 𝕜} (hγ : γ ≠ 0) (z : Fin ℓ → 𝕜) :
    let U_opt := U_m.updateCol ⟨ℓ, hℓm⟩ (γ • U_m.col ⟨ℓ, hℓm⟩ + U_ℓ *ᵥ z)
    ∃ (H_opt : Matrix (Fin m) (Fin m) 𝕜) (c_opt : Fin m → 𝕜),
      IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_opt H_opt u_next c_opt := by
  classical
  dsimp only
  rcases isKrylovExpansion_iff.mp h with
    ⟨hAUℓ, hUm_inj, hAUm, hcols, ⟨α, y, hα, hcolℓ⟩, hH_zero, hH_nz, hc_zero, hc_last⟩
  let jℓ : Fin m := ⟨ℓ, hℓm⟩
  let j_last : Fin m := ⟨m - 1, Nat.sub_one_lt_of_lt hℓm⟩
  have hC_inv_mul := optBasisMat_inv_mul hℓm hγ z
  have hC_mul_inv := mul_eq_one_comm.mpr hC_inv_mul
  have hU_opt_eq := optBasisMat_mul_eq_updateCol hℓm γ z U_ℓ U_m hcols
  have hconj_gt := optBasisMat_conj_gt hℓm γ z H_m (hm_lead_zero_of_isKrylovExpansion h)
  have hc_sum : ∀ j : Fin m, ((optBasisMat hℓm γ z)ᴴ *ᵥ c_m) j =
      star (optBasisMat hℓm γ z j_last j) * c_m j_last := fun j ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j_last (fun k _ hkne ↦ by
        have hk_lt : k.val + 1 < m := by
          have hne_val : k.val ≠ m - 1 := fun hv ↦ hkne (Fin.ext hv)
          have := k.isLt
          omega
        rw [hc_zero k hk_lt, mul_zero]) (fun hnot ↦ absurd (Finset.mem_univ j_last) hnot)]
    simp [Matrix.conjTranspose_apply]
  refine ⟨optBasisMat hℓm γ⁻¹ (-(γ⁻¹ • z)) * H_m * optBasisMat hℓm γ z,
    (optBasisMat hℓm γ z)ᴴ *ᵥ c_m, hAUℓ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU_opt_eq]
    intro a b hab
    have h1 := hUm_inj (by simpa [← Matrix.mulVec_mulVec] using hab)
    simpa [Matrix.mulVec_mulVec, hC_inv_mul] using
      congr_arg (optBasisMat hℓm γ⁻¹ (-(γ⁻¹ • z))).mulVec h1
  · rw [hU_opt_eq, ← Matrix.mul_assoc A, hAUm, Matrix.add_mul, vecMulVec_star_mul_right]
    congr 1
    rw [show U_m * H_m * optBasisMat hℓm γ z =
      U_m * (optBasisMat hℓm γ z * optBasisMat hℓm γ⁻¹ (-(γ⁻¹ • z))) * H_m *
        optBasisMat hℓm γ z by rw [hC_mul_inv, Matrix.mul_one]]
    simp only [Matrix.mul_assoc]
  · intro j
    ext a
    simp only [Matrix.col_apply]
    rw [Matrix.updateCol_ne (fun h ↦ Nat.ne_of_lt j.isLt (congr_arg Fin.val h))]
    exact congr_fun (hcols j) a
  · refine ⟨γ * α, γ • y + z, mul_ne_zero hγ hα, ?_⟩
    ext a
    simp only [Matrix.col_apply, Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hcolℓ, Matrix.mulVec_add, Matrix.mulVec_smul]
    ring
  · intro i k hk hik
    rw [hconj_gt i k (by omega) hk]
    split_ifs <;> simp [hH_zero i k hk hik]
  · intro k hk hk1
    rw [hconj_gt ⟨k.val + 1, hk1⟩ k (by dsimp; omega) hk]
    split_ifs <;> [exact mul_ne_zero (hH_nz k hk hk1) hγ; exact hH_nz k hk hk1]
  · intro j hj
    rw [hc_sum j]
    have hj_ne : j ≠ j_last := fun h ↦ by have := congr_arg Fin.val h; dsimp [j_last] at *; omega
    rw [show optBasisMat hℓm γ z j_last j = 0 from by
      by_cases hjj : j = jℓ
      · subst hjj
        dsimp [jℓ] at hj
        exact optBasisMat_ge_ne hℓm γ z (by dsimp [j_last]; omega) (fun h ↦ by
          have := congr_arg Fin.val h; dsimp [j_last] at *; omega)
      · rw [optBasisMat_col_ne hℓm γ z hjj, ite_eq_right hj_ne.symm], star_zero, zero_mul]
  · rw [hc_sum j_last]
    by_cases h_eq : j_last = jℓ
    · rw [show optBasisMat hℓm γ z j_last j_last = γ by rw [h_eq]; exact optBasisMat_self hℓm γ z]
      exact mul_ne_zero (star_ne_zero.mpr hγ) hc_last
    · rw [show optBasisMat hℓm γ z j_last j_last = 1 by
        rw [optBasisMat_col_ne hℓm γ z h_eq, ite_eq_left rfl], star_one, one_mul]
      exact hc_last

end OptionalReorthogonalization

end Papers.arxiv_2601_10248
