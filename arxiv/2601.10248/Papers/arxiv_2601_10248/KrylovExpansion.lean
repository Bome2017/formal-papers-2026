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

public import Papers.arxiv_2601_10248.KrylovDecomposition

/-!
# Krylov–Schur Expansion Subspaces and Residual Projections (`arXiv:2601.10248`)

This module formalizes the multi-step Krylov–Schur expansion step (`\eqref{eq:okdnewell}` to
`\eqref{eq:okdnewm0}` and `\eqref{eq:KDnew}`) of Subsection 3.2
(`eigenvalue.tex`, lines 90–154 and 202–260) of *Restoring
Similarity in Randomized Krylov Methods with Applications to Eigenvalue Problems and Matrix
Functions* (`arXiv:2601.10248`):

1. **Multi-step Krylov–Schur expansion (`IsKrylovExpansion`)**: captures expanding an order-`ℓ`
   compressed Krylov decomposition `A * U_ℓ = U_ℓ * H_ℓ + u_start * c_ℓᴴ` by `m - ℓ` non-breakdown
   upper-Hessenberg steps (allowing optional sketched reorthogonalization on column `ℓ`), proving
   `range(U_m) = range(U_ℓ) ⊔ K_{m - ℓ}(A, u_start)`.
2. **Trailing residual projection**: proves that the orthogonal projection of `u_next` onto
   `range(U_m)ᗮ` spans the same 1-dimensional subspace as `(1 - U_m * U_m.pinv) A^{m - ℓ} u_start`,
   and that `1 - Q * Qᴴ = 1 - U * U.pinv` for any orthonormal basis `Q` of `range U`.
3. **Orthogonality invariance of similarity restoration**: when `Uᴴ *ᵥ u_next = 0`, the similarity
   correction vector vanishes and `correctedNextVec` / `correctedKrylovMatrix` act as the identity.

## Main declarations

- `Papers.arxiv_2601_10248.IsKrylovExpansion`,
  `Papers.arxiv_2601_10248.isKrylovExpansion_def`,
  `Papers.arxiv_2601_10248.isKrylovExpansion_iff`,
  `Papers.arxiv_2601_10248.range_toEuclideanLin_eq_span_cols`,
  `Papers.arxiv_2601_10248.IsKrylovExpansion.range_eq_sup_krylovSubspace`,
  `Papers.arxiv_2601_10248.IsKrylovExpansion.span_proj_nextVec_eq_pow`.
- `Papers.arxiv_2601_10248.one_sub_orthonormal_mul_conjTranspose_eq`,
  `Papers.arxiv_2601_10248.similarityCorrectionVec_eq_zero_of_orth`,
  `Papers.arxiv_2601_10248.correctedNextVec_eq_self_of_orth`,
  `Papers.arxiv_2601_10248.correctedKrylovMatrix_eq_self_of_orth`.

## Source correspondence

- `eigenvalue.tex`, Section `\label{sec:eigenvalue}`:
  - Subsection 3.2, `\eqref{eq:okdnewell}`–`\eqref{eq:okdnewm1}`, Alg. `\label{algo}`
    (lines 88–154): `IsKrylovExpansion`, `IsKrylovExpansion.range_eq_sup_krylovSubspace`,
    `similarityCorrectionVec_eq_zero_of_orth`, `correctedNextVec_eq_self_of_orth`,
    `correctedKrylovMatrix_eq_self_of_orth`.
  - Subsection 3.2.1, proof of Lemma `\label{thm:aKD}` (lines 246–259):
    `IsKrylovExpansion.span_proj_nextVec_eq_pow`, `one_sub_orthonormal_mul_conjTranspose_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2601_10248

section Expansion

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- **Multi-step Krylov–Schur expansion**: starting from an order-`ℓ` compressed Krylov
decomposition `A * U_ℓ = U_ℓ * H_ℓ + u_start * c_ℓᴴ` with `ℓ < m`, `(U_m, H_m, u_next, c_m)` is a
non-breakdown order-`m` Krylov expansion if `U_m` has full column rank, satisfies
`A * U_m = U_m * H_m + u_next * c_mᴴ`, agrees with `U_ℓ` on the leading `ℓ` columns, places a
nonzero multiple of `u_start` modulo `range(U_ℓ)` in column `ℓ` (allowing optional sketched
reorthogonalization), and executes `m - ℓ` non-breakdown upper-Hessenberg Krylov steps on columns
`ℓ, …, m - 1`. -/
def IsKrylovExpansion {m ℓ : ℕ} (A : Matrix n n 𝕜) (hℓm : ℓ < m)
    (U_ℓ : Matrix n (Fin ℓ) 𝕜) (H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜)
    (u_start : EuclideanSpace 𝕜 n) (c_ℓ : Fin ℓ → 𝕜)
    (U_m : Matrix n (Fin m) 𝕜) (H_m : Matrix (Fin m) (Fin m) 𝕜)
    (u_next : EuclideanSpace 𝕜 n) (c_m : Fin m → 𝕜) : Prop :=
  A * U_ℓ = U_ℓ * H_ℓ + Matrix.vecMulVec u_start.ofLp (star c_ℓ) ∧
    Function.Injective U_m.mulVec ∧
    A * U_m = U_m * H_m + Matrix.vecMulVec u_next.ofLp (star c_m) ∧
    (∀ j : Fin ℓ, U_m.col (Fin.castLE hℓm.le j) = U_ℓ.col j) ∧
    (∃ (α : 𝕜) (y : Fin ℓ → 𝕜), α ≠ 0 ∧ U_m.col ⟨ℓ, hℓm⟩ = α • u_start.ofLp + U_ℓ *ᵥ y) ∧
    (∀ i k : Fin m, ℓ ≤ k.val → k.val + 1 < i.val → H_m i k = 0) ∧
    (∀ (k : Fin m), ℓ ≤ k.val → ∀ hk1 : k.val + 1 < m, H_m ⟨k.val + 1, hk1⟩ k ≠ 0) ∧
    (∀ j : Fin m, j.val + 1 < m → c_m j = 0) ∧
    c_m ⟨m - 1, Nat.sub_one_lt_of_lt hℓm⟩ ≠ 0

/-- Definitional expansion of `IsKrylovExpansion`. -/
theorem isKrylovExpansion_def {m ℓ : ℕ} (A : Matrix n n 𝕜) (hℓm : ℓ < m)
    (U_ℓ : Matrix n (Fin ℓ) 𝕜) (H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜)
    (u_start : EuclideanSpace 𝕜 n) (c_ℓ : Fin ℓ → 𝕜)
    (U_m : Matrix n (Fin m) 𝕜) (H_m : Matrix (Fin m) (Fin m) 𝕜)
    (u_next : EuclideanSpace 𝕜 n) (c_m : Fin m → 𝕜) :
    IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_m H_m u_next c_m ↔
      A * U_ℓ = U_ℓ * H_ℓ + Matrix.vecMulVec u_start.ofLp (star c_ℓ) ∧
        Function.Injective U_m.mulVec ∧
        A * U_m = U_m * H_m + Matrix.vecMulVec u_next.ofLp (star c_m) ∧
        (∀ j : Fin ℓ, U_m.col (Fin.castLE hℓm.le j) = U_ℓ.col j) ∧
        (∃ (α : 𝕜) (y : Fin ℓ → 𝕜), α ≠ 0 ∧ U_m.col ⟨ℓ, hℓm⟩ = α • u_start.ofLp + U_ℓ *ᵥ y) ∧
        (∀ i k : Fin m, ℓ ≤ k.val → k.val + 1 < i.val → H_m i k = 0) ∧
        (∀ (k : Fin m), ℓ ≤ k.val → ∀ hk1 : k.val + 1 < m, H_m ⟨k.val + 1, hk1⟩ k ≠ 0) ∧
        (∀ j : Fin m, j.val + 1 < m → c_m j = 0) ∧
        c_m ⟨m - 1, Nat.sub_one_lt_of_lt hℓm⟩ ≠ 0 := Iff.rfl

/-- Simplification characterization of `IsKrylovExpansion`. -/
@[simp, grind =]
theorem isKrylovExpansion_iff {m ℓ : ℕ} {A : Matrix n n 𝕜} {hℓm : ℓ < m}
    {U_ℓ : Matrix n (Fin ℓ) 𝕜} {H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {u_start : EuclideanSpace 𝕜 n} {c_ℓ : Fin ℓ → 𝕜}
    {U_m : Matrix n (Fin m) 𝕜} {H_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_next : EuclideanSpace 𝕜 n} {c_m : Fin m → 𝕜} :
    IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_m H_m u_next c_m ↔
      A * U_ℓ = U_ℓ * H_ℓ + Matrix.vecMulVec u_start.ofLp (star c_ℓ) ∧
        Function.Injective U_m.mulVec ∧
        A * U_m = U_m * H_m + Matrix.vecMulVec u_next.ofLp (star c_m) ∧
        (∀ j : Fin ℓ, U_m.col (Fin.castLE hℓm.le j) = U_ℓ.col j) ∧
        (∃ (α : 𝕜) (y : Fin ℓ → 𝕜), α ≠ 0 ∧ U_m.col ⟨ℓ, hℓm⟩ = α • u_start.ofLp + U_ℓ *ᵥ y) ∧
        (∀ i k : Fin m, ℓ ≤ k.val → k.val + 1 < i.val → H_m i k = 0) ∧
        (∀ (k : Fin m), ℓ ≤ k.val → ∀ hk1 : k.val + 1 < m, H_m ⟨k.val + 1, hk1⟩ k ≠ 0) ∧
        (∀ j : Fin m, j.val + 1 < m → c_m j = 0) ∧
        c_m ⟨m - 1, Nat.sub_one_lt_of_lt hℓm⟩ ≠ 0 := Iff.rfl

omit [Fintype n] in
private lemma toEuclideanLin_col_eq {p : ℕ} (M : Matrix n (Fin p) 𝕜) (k : Fin p) :
    WithLp.toLp 2 (M.col k) = M.toEuclideanLin (EuclideanSpace.single k 1) := by
  classical
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single, Matrix.col_apply]

omit [Fintype n] in
/-- The range of `M.toEuclideanLin` equals the span of the columns of `M`. -/
theorem range_toEuclideanLin_eq_span_cols {p : ℕ} (M : Matrix n (Fin p) 𝕜) :
    LinearMap.range M.toEuclideanLin =
      Submodule.span 𝕜 {v : EuclideanSpace 𝕜 n | ∃ k : Fin p, v = WithLp.toLp 2 (M.col k)} := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦
    ⟨EuclideanSpace.single k 1, hk ▸ (toEuclideanLin_col_eq M k).symm⟩)
  rintro _ ⟨x, rfl⟩
  have hx : x = ∑ k : Fin p, x k • EuclideanSpace.single k 1 := by
    apply WithLp.ofLp_injective 2
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [map_smul, ← toEuclideanLin_col_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private lemma map_toEuclideanLin_krylovSubspace_le [DecidableEq n] (A : Matrix n n 𝕜)
    (v : EuclideanSpace 𝕜 n) (r : ℕ) :
    (Module.End.krylovSubspace (Matrix.toEuclideanLin A) v r).map (Matrix.toEuclideanLin A) ≤
      Module.End.krylovSubspace (Matrix.toEuclideanLin A) v (r + 1) := by
  let T : Module.End 𝕜 (EuclideanSpace 𝕜 n) := Matrix.toEuclideanLin A
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  change T ((T ^ j) v) ∈ T.krylovSubspace v (r + 1)
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact T.pow_apply_mem_krylovSubspace v (Nat.succ_lt_succ hj)

private lemma map_range_le_of_mul_eq_add [DecidableEq n] {ℓ : ℕ} {A : Matrix n n 𝕜}
    {U_ℓ : Matrix n (Fin ℓ) 𝕜} {H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {u_start : EuclideanSpace 𝕜 n} {c_ℓ : Fin ℓ → 𝕜}
    (hAU : A * U_ℓ = U_ℓ * H_ℓ + Matrix.vecMulVec u_start.ofLp (star c_ℓ)) :
    (LinearMap.range U_ℓ.toEuclideanLin).map (Matrix.toEuclideanLin A) ≤
      LinearMap.range U_ℓ.toEuclideanLin ⊔ (𝕜 ∙ u_start) := by
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  have hvec : A *ᵥ (U_ℓ *ᵥ y.ofLp) =
      U_ℓ *ᵥ (H_ℓ *ᵥ y.ofLp) + ((star c_ℓ) ⬝ᵥ y.ofLp) • u_start.ofLp := by
    rw [Matrix.mulVec_mulVec, hAU, Matrix.add_mulVec, Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  have heq : (Matrix.toEuclideanLin A) (U_ℓ.toEuclideanLin y) =
      U_ℓ.toEuclideanLin (WithLp.toLp 2 (H_ℓ *ᵥ y.ofLp)) + ((star c_ℓ) ⬝ᵥ y.ofLp) • u_start := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hvec
  rw [heq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

private lemma col_mul_add_vecMulVec [DecidableEq n] {p : ℕ} {A : Matrix n n 𝕜}
    {U : Matrix n (Fin p) 𝕜} {H : Matrix (Fin p) (Fin p) 𝕜}
    {u_next : EuclideanSpace 𝕜 n} {c : Fin p → 𝕜}
    (hAU : A * U = U * H + Matrix.vecMulVec u_next.ofLp (star c)) (k : Fin p) :
    (Matrix.toEuclideanLin A) (WithLp.toLp 2 (U.col k)) =
      WithLp.toLp 2 (U *ᵥ (H.col k) + star (c k) • u_next.ofLp) := by
  apply WithLp.ofLp_injective 2
  ext i
  have h := congr_fun (congr_arg (fun M : Matrix n (Fin p) 𝕜 ↦ M.col k) hAU) i
  simpa [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm] using h

omit [Fintype n] in
private lemma toLp_mulVec_eq_sum {p : ℕ} (U : Matrix n (Fin p) 𝕜) (z : Fin p → 𝕜) :
    WithLp.toLp 2 (U *ᵥ z) = ∑ i : Fin p, z i • WithLp.toLp 2 (U.col i) := by
  apply WithLp.ofLp_injective 2
  ext a
  simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]

private lemma expansion_prefix_span_zero [DecidableEq n] {m ℓ : ℕ} {A : Matrix n n 𝕜}
    {hℓm : ℓ < m} {U_ℓ : Matrix n (Fin ℓ) 𝕜} {u_start : EuclideanSpace 𝕜 n}
    {U_m : Matrix n (Fin m) 𝕜}
    (hcols : ∀ j : Fin ℓ, U_m.col (Fin.castLE hℓm.le j) = U_ℓ.col j)
    (hcolℓ : ∃ (α : 𝕜) (y : Fin ℓ → 𝕜), α ≠ 0 ∧ U_m.col ⟨ℓ, hℓm⟩ = α • u_start.ofLp + U_ℓ *ᵥ y) :
    Submodule.span 𝕜 {v : EuclideanSpace 𝕜 n | ∃ k : Fin m, k.val ≤ ℓ ∧
      v = WithLp.toLp 2 (U_m.col k)} =
      LinearMap.range U_ℓ.toEuclideanLin ⊔
        Module.End.krylovSubspace (Matrix.toEuclideanLin A) u_start 1 := by
  classical
  rcases hcolℓ with ⟨α, y, hα, hcolℓ⟩
  rw [Module.End.krylovSubspace_one]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rcases lt_or_eq_of_le hk with hlt | heq
    · rw [show U_m.col k = U_ℓ.col ⟨k.val, hlt⟩ by simpa using hcols ⟨k.val, hlt⟩]
      exact Submodule.mem_sup_left
        (by rw [range_toEuclideanLin_eq_span_cols]; exact Submodule.subset_span ⟨⟨k.val, hlt⟩, rfl⟩)
    · rw [show k = ⟨ℓ, hℓm⟩ from Fin.ext heq, hcolℓ,
        show WithLp.toLp 2 (α • u_start.ofLp + U_ℓ *ᵥ y) =
          α • u_start + U_ℓ.toEuclideanLin (WithLp.toLp 2 y) by
        apply WithLp.ofLp_injective 2; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]]
      exact Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
        (Submodule.mem_sup_left ⟨WithLp.toLp 2 y, rfl⟩)
  · refine sup_le ?_ ?_
    · rw [range_toEuclideanLin_eq_span_cols, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← hcols j]
      exact Submodule.subset_span ⟨Fin.castLE hℓm.le j, j.isLt.le, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem,
        show u_start = α⁻¹ • WithLp.toLp 2 (U_m.col ⟨ℓ, hℓm⟩) -
          α⁻¹ • U_ℓ.toEuclideanLin (WithLp.toLp 2 y) by
        apply WithLp.ofLp_injective 2
        simp [hcolℓ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, smul_add, inv_smul_smul₀ hα]]
      refine Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨ℓ, hℓm⟩, le_rfl, rfl⟩))
        (Submodule.smul_mem _ _ ?_)
      have hy : U_ℓ.toEuclideanLin (WithLp.toLp 2 y) ∈
          LinearMap.range U_ℓ.toEuclideanLin := ⟨_, rfl⟩
      rw [range_toEuclideanLin_eq_span_cols] at hy
      have hsub : {v : EuclideanSpace 𝕜 n | ∃ k : Fin ℓ, v = WithLp.toLp 2 (U_ℓ.col k)} ⊆
          {v : EuclideanSpace 𝕜 n |
            ∃ k : Fin m, k.val ≤ ℓ ∧ v = WithLp.toLp 2 (U_m.col k)} :=
        fun _ ⟨j, hj⟩ ↦ ⟨Fin.castLE hℓm.le j, j.isLt.le, by rw [hj, hcols j]⟩
      exact Submodule.span_mono hsub hy

private lemma expansion_col_split [DecidableEq n] {m ℓ r : ℕ} {A : Matrix n n 𝕜}
    (hr : ℓ + r + 1 < m) {U_m : Matrix n (Fin m) 𝕜} {H_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_next : EuclideanSpace 𝕜 n} {c_m : Fin m → 𝕜}
    (hAUm : A * U_m = U_m * H_m + Matrix.vecMulVec u_next.ofLp (star c_m))
    (hH_zero : ∀ i k : Fin m, ℓ ≤ k.val → k.val + 1 < i.val → H_m i k = 0)
    (hc0 : c_m ⟨ℓ + r, by omega⟩ = 0) :
    (Matrix.toEuclideanLin A) (WithLp.toLp 2 (U_m.col ⟨ℓ + r, by omega⟩)) =
      H_m ⟨ℓ + r + 1, hr⟩ ⟨ℓ + r, by omega⟩ • WithLp.toLp 2 (U_m.col ⟨ℓ + r + 1, hr⟩) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ ℓ + r),
          H_m i ⟨ℓ + r, by omega⟩ • WithLp.toLp 2 (U_m.col i) := by
  let k0 : Fin m := ⟨ℓ + r, by omega⟩
  let k1 : Fin m := ⟨ℓ + r + 1, hr⟩
  rw [col_mul_add_vecMulVec hAUm k0, hc0, star_zero, zero_smul, add_zero, toLp_mulVec_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.val ≤ ℓ + r), add_comm]
  congr 1
  refine Finset.sum_eq_single k1 (fun i hi hne ↦ ?_)
    (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k1, by dsimp [k1]; omega⟩) hnot)
  rw [Finset.mem_filter, not_le] at hi
  have hgt : k0.val + 1 < i.val := by
    have hne_val : i.val ≠ ℓ + r + 1 := fun hv ↦ hne (Fin.ext hv)
    dsimp [k0]
    omega
  rw [show H_m.col k0 i = 0 from hH_zero i k0 (by dsimp [k0]; omega) hgt, zero_smul]

private lemma expansion_prefix_span_succ [DecidableEq n] {m ℓ r : ℕ} {A : Matrix n n 𝕜}
    {hℓm : ℓ < m} (hr : ℓ + r + 1 < m) {U_ℓ : Matrix n (Fin ℓ) 𝕜} {H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {u_start : EuclideanSpace 𝕜 n} {c_ℓ : Fin ℓ → 𝕜}
    {U_m : Matrix n (Fin m) 𝕜} {H_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_next : EuclideanSpace 𝕜 n} {c_m : Fin m → 𝕜}
    (h : IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_m H_m u_next c_m)
    (ih : Submodule.span 𝕜 {v : EuclideanSpace 𝕜 n | ∃ k : Fin m, k.val ≤ ℓ + r ∧
        v = WithLp.toLp 2 (U_m.col k)} =
      LinearMap.range U_ℓ.toEuclideanLin ⊔
        Module.End.krylovSubspace (Matrix.toEuclideanLin A) u_start (r + 1)) :
    Submodule.span 𝕜 {v : EuclideanSpace 𝕜 n | ∃ k : Fin m, k.val ≤ ℓ + (r + 1) ∧
        v = WithLp.toLp 2 (U_m.col k)} =
      LinearMap.range U_ℓ.toEuclideanLin ⊔
        Module.End.krylovSubspace (Matrix.toEuclideanLin A) u_start (r + 2) := by
  classical
  rcases isKrylovExpansion_iff.mp h with ⟨hAUℓ, -, hAUm, hcols, -, hH_zero, hH_nz, hc_zero, -⟩
  let T : Module.End 𝕜 (EuclideanSpace 𝕜 n) := Matrix.toEuclideanLin A
  let Wℓ := LinearMap.range U_ℓ.toEuclideanLin
  let k0 : Fin m := ⟨ℓ + r, by omega⟩
  let k1 : Fin m := ⟨ℓ + r + 1, hr⟩
  have hMapW := map_range_le_of_mul_eq_add hAUℓ
  have hMap_ih : (Wℓ ⊔ T.krylovSubspace u_start (r + 1)).map T ≤
      Wℓ ⊔ T.krylovSubspace u_start (r + 2) := by
    rintro _ ⟨w, hw, rfl⟩
    rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, w2, hw2, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right
      (map_toEuclideanLin_krylovSubspace_le A u_start (r + 1) ⟨w2, hw2, rfl⟩))
    have h1 := hMapW ⟨w1, hw1, rfl⟩
    rw [← Module.End.krylovSubspace_one T u_start] at h1
    exact sup_le_sup_left (T.krylovSubspace_mono u_start (by omega)) _ h1
  have hmem_ih : ∀ i : Fin m, i.val ≤ ℓ + r →
      WithLp.toLp 2 (U_m.col i) ∈ Wℓ ⊔ T.krylovSubspace u_start (r + 1) := fun i hi ↦ by
    rw [← ih]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hU_step : WithLp.toLp 2 (U_m.col k1) ∈ Wℓ ⊔ T.krylovSubspace u_start (r + 2) := by
    have hsplit := expansion_col_split hr hAUm hH_zero (hc_zero k0 (by dsimp [k0]; omega))
    have hpref_mem : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ ℓ + r),
        H_m i k0 • WithLp.toLp 2 (U_m.col i)) ∈ Wℓ ⊔ T.krylovSubspace u_start (r + 2) :=
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <|
        sup_le_sup_left (T.krylovSubspace_mono u_start (by omega)) _
          (hmem_ih i (Finset.mem_filter.mp hi).2)
    have hsub : H_m k1 k0 • WithLp.toLp 2 (U_m.col k1) ∈
        Wℓ ⊔ T.krylovSubspace u_start (r + 2) := by
      rw [show H_m k1 k0 • WithLp.toLp 2 (U_m.col k1) = T (WithLp.toLp 2 (U_m.col k0)) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ ℓ + r),
            H_m i k0 • WithLp.toLp 2 (U_m.col i) by rw [hsplit, add_sub_cancel_right]]
      exact Submodule.sub_mem _ (hMap_ih ⟨_, hmem_ih k0 (by dsimp [k0]; omega), rfl⟩) hpref_mem
    rw [← inv_smul_smul₀ (hH_nz k0 (by dsimp [k0]; omega) hr) (WithLp.toLp 2 (U_m.col k1))]
    exact Submodule.smul_mem _ _ hsub
  have hspan_le : {v : EuclideanSpace 𝕜 n | ∃ k : Fin m, k.val ≤ ℓ + r ∧
        v = WithLp.toLp 2 (U_m.col k)} ⊆
      {v : EuclideanSpace 𝕜 n | ∃ k : Fin m, k.val ≤ ℓ + (r + 1) ∧
        v = WithLp.toLp 2 (U_m.col k)} := fun _ ⟨k, hk, h⟩ ↦ ⟨k, by omega, h⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact sup_le_sup_left (T.krylovSubspace_mono u_start (by omega)) _ (hmem_ih i (by omega))
    · exact (show i = k1 from Fin.ext (by dsimp [k1]; exact heq)) ▸ hU_step
  · refine sup_le (((le_sup_left : Wℓ ≤ _).trans_eq ih.symm).trans (Submodule.span_mono hspan_le))
      ?_
    rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    change j < r + 2 at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact Submodule.span_mono hspan_le
        (ih ▸ Submodule.mem_sup_right (T.pow_apply_mem_krylovSubspace u_start hlt))
    · have hprev : (T ^ r) u_start ∈ Submodule.span 𝕜 {v | ∃ k : Fin m, k.val ≤ ℓ + r ∧
          v = WithLp.toLp 2 (U_m.col k)} :=
        ih ▸ Submodule.mem_sup_right (T.pow_apply_mem_krylovSubspace u_start (Nat.lt_succ_self r))
      have hmap_span : (Submodule.span 𝕜 {v | ∃ k : Fin m, k.val ≤ ℓ + r ∧
            v = WithLp.toLp 2 (U_m.col k)}).map T ≤
          Submodule.span 𝕜 {v | ∃ k : Fin m, k.val ≤ ℓ + (r + 1) ∧
            v = WithLp.toLp 2 (U_m.col k)} := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        change T (WithLp.toLp 2 (U_m.col i)) ∈ _
        by_cases hiℓ : i.val < ℓ
        · have hTi : T (WithLp.toLp 2 (U_m.col i)) ∈ Wℓ ⊔ T.krylovSubspace u_start 1 := by
            rw [Module.End.krylovSubspace_one]
            refine hMapW ⟨WithLp.toLp 2 (U_m.col i), ?_, rfl⟩
            change WithLp.toLp 2 (U_m.col i) ∈ LinearMap.range U_ℓ.toEuclideanLin
            rw [show U_m.col i = U_ℓ.col ⟨i.val, hiℓ⟩ by simpa using hcols ⟨i.val, hiℓ⟩,
              range_toEuclideanLin_eq_span_cols]
            exact Submodule.subset_span ⟨⟨i.val, hiℓ⟩, rfl⟩
          exact Submodule.span_mono hspan_le
            (ih ▸ sup_le_sup_left (T.krylovSubspace_mono u_start (by omega)) _ hTi)
        · rw [col_mul_add_vecMulVec hAUm i, hc_zero i (by omega), star_zero, zero_smul, add_zero,
            toLp_mulVec_eq_sum]
          refine Submodule.sum_mem _ fun a _ ↦ ?_
          by_cases ha : a.val ≤ ℓ + (r + 1)
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
          · rw [Matrix.col_apply, hH_zero a i (not_lt.mp hiℓ) (by omega), zero_smul]
            exact Submodule.zero_mem _
      simpa [← mul_apply_eq_comp, ← pow_succ'] using hmap_span ⟨_, hprev, rfl⟩

private lemma expansion_prefix_span [DecidableEq n] {m ℓ : ℕ} {A : Matrix n n 𝕜} {hℓm : ℓ < m}
    {U_ℓ : Matrix n (Fin ℓ) 𝕜} {H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {u_start : EuclideanSpace 𝕜 n} {c_ℓ : Fin ℓ → 𝕜}
    {U_m : Matrix n (Fin m) 𝕜} {H_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_next : EuclideanSpace 𝕜 n} {c_m : Fin m → 𝕜}
    (h : IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_m H_m u_next c_m) :
    ∀ r : ℕ, ℓ + r < m →
      Submodule.span 𝕜 {v : EuclideanSpace 𝕜 n | ∃ k : Fin m, k.val ≤ ℓ + r ∧
        v = WithLp.toLp 2 (U_m.col k)} =
        LinearMap.range U_ℓ.toEuclideanLin ⊔
          Module.End.krylovSubspace (Matrix.toEuclideanLin A) u_start (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact expansion_prefix_span_zero (isKrylovExpansion_iff.mp h).2.2.2.1
      (isKrylovExpansion_iff.mp h).2.2.2.2.1
  | succ r ih =>
    intro hr
    exact expansion_prefix_span_succ hr h (ih (by omega))

/-- **Expanded Krylov subspace identity**: under
`IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_m H_m u_next c_m`,
`range(U_m) = range(U_ℓ) ⊔ K_{m-ℓ}(A, u_start)`. -/
theorem IsKrylovExpansion.range_eq_sup_krylovSubspace [DecidableEq n] {m ℓ : ℕ}
    {A : Matrix n n 𝕜} {hℓm : ℓ < m} {U_ℓ : Matrix n (Fin ℓ) 𝕜} {H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {u_start : EuclideanSpace 𝕜 n} {c_ℓ : Fin ℓ → 𝕜}
    {U_m : Matrix n (Fin m) 𝕜} {H_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_next : EuclideanSpace 𝕜 n} {c_m : Fin m → 𝕜}
    (h : IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_m H_m u_next c_m) :
    LinearMap.range U_m.toEuclideanLin =
      LinearMap.range U_ℓ.toEuclideanLin ⊔
        Module.End.krylovSubspace (Matrix.toEuclideanLin A) u_start (m - ℓ) := by
  have hpre := expansion_prefix_span h (m - ℓ - 1) (by omega)
  rw [show m - ℓ - 1 + 1 = m - ℓ by omega] at hpre
  rw [← hpre, range_toEuclideanLin_eq_span_cols]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by have := k.isLt; omega, hk⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩

private lemma expansion_pow_decomp [DecidableEq n] {m ℓ : ℕ} {A : Matrix n n 𝕜} {hℓm : ℓ < m}
    {U_ℓ : Matrix n (Fin ℓ) 𝕜} {H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {u_start : EuclideanSpace 𝕜 n} {c_ℓ : Fin ℓ → 𝕜}
    {U_m : Matrix n (Fin m) 𝕜} {H_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_next : EuclideanSpace 𝕜 n} {c_m : Fin m → 𝕜}
    (h : IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_m H_m u_next c_m) :
    ∀ (r : ℕ) (hr : ℓ + r < m),
      ∃ (β : 𝕜) (v : EuclideanSpace 𝕜 n),
        β ≠ 0 ∧ v ∈ LinearMap.range U_ℓ.toEuclideanLin ⊔
          Module.End.krylovSubspace (Matrix.toEuclideanLin A) u_start r ∧
        ((Matrix.toEuclideanLin A) ^ r) u_start =
          β • WithLp.toLp 2 (U_m.col ⟨ℓ + r, hr⟩) + v := by
  classical
  rcases isKrylovExpansion_iff.mp h with
    ⟨hAUℓ, -, hAUm, -, ⟨α, y, hα, hcolℓ⟩, hH_zero, hH_nz, hc_zero, -⟩
  let T : Module.End 𝕜 (EuclideanSpace 𝕜 n) := Matrix.toEuclideanLin A
  let Wℓ := LinearMap.range U_ℓ.toEuclideanLin
  have hMapW := map_range_le_of_mul_eq_add hAUℓ
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨α⁻¹, (-α⁻¹) • U_ℓ.toEuclideanLin (WithLp.toLp 2 y), inv_ne_zero hα, ?_, ?_⟩
    · rw [Module.End.krylovSubspace_zero, sup_bot_eq]
      exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
    · apply WithLp.ofLp_injective 2
      simp [hcolℓ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, smul_add, inv_smul_smul₀ hα]
  | succ r ih =>
    intro hr
    obtain ⟨β, v, hβ, hv, hrec⟩ := ih (by omega)
    let k0 : Fin m := ⟨ℓ + r, by omega⟩
    let k1 : Fin m := ⟨ℓ + r + 1, hr⟩
    have hT_v : T v ∈ Wℓ ⊔ T.krylovSubspace u_start (r + 1) := by
      rcases Submodule.mem_sup.mp hv with ⟨w1, hw1, w2, hw2, rfl⟩
      rw [map_add]
      refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right
        (map_toEuclideanLin_krylovSubspace_le A u_start r ⟨w2, hw2, rfl⟩))
      have h1 := hMapW ⟨w1, hw1, rfl⟩
      rw [← Module.End.krylovSubspace_one T u_start] at h1
      exact sup_le_sup_left (T.krylovSubspace_mono u_start (by omega)) _ h1
    let v_sum : EuclideanSpace 𝕜 n := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ ℓ + r),
      H_m i k0 • WithLp.toLp 2 (U_m.col i)
    have hv_sum_mem : v_sum ∈ Wℓ ⊔ T.krylovSubspace u_start (r + 1) := by
      rw [← expansion_prefix_span h r (by omega)]
      exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
    refine ⟨β * H_m k1 k0, β • v_sum + T v, mul_ne_zero hβ (hH_nz k0 (by dsimp [k0]; omega) hr),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hv_sum_mem) hT_v, ?_⟩
    calc (T ^ (r + 1)) u_start = T ((T ^ r) u_start) := by rw [pow_succ', mul_apply_eq_comp]
      _ = β • T (WithLp.toLp 2 (U_m.col k0)) + T v := by rw [hrec, map_add, map_smul]
      _ = (β * H_m k1 k0) • WithLp.toLp 2 (U_m.col k1) + (β • v_sum + T v) := by
          rw [expansion_col_split hr hAUm hH_zero (hc_zero k0 (by dsimp [k0]; omega)),
            smul_add, smul_smul, add_assoc]

/-- **Trailing residual span identity**: under `IsKrylovExpansion`, the projection of `u_next`
onto `range(U_m)ᗮ` (via `(1 - U_m * U_m.pinv)`) has the exact same 1-dimensional span as the
projection of `A^{m-ℓ} u_start` onto `range(U_m)ᗮ`. -/
theorem IsKrylovExpansion.span_proj_nextVec_eq_pow [DecidableEq n] {m ℓ : ℕ}
    {A : Matrix n n 𝕜} {hℓm : ℓ < m} {U_ℓ : Matrix n (Fin ℓ) 𝕜} {H_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    {u_start : EuclideanSpace 𝕜 n} {c_ℓ : Fin ℓ → 𝕜}
    {U_m : Matrix n (Fin m) 𝕜} {H_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_next : EuclideanSpace 𝕜 n} {c_m : Fin m → 𝕜}
    (h : IsKrylovExpansion A hℓm U_ℓ H_ℓ u_start c_ℓ U_m H_m u_next c_m) :
    Submodule.span 𝕜 {(1 - U_m * U_m.pinv).toEuclideanLin u_next} =
      Submodule.span 𝕜
        {(1 - U_m * U_m.pinv).toEuclideanLin (((Matrix.toEuclideanLin A) ^ (m - ℓ)) u_start)} := by
  classical
  rcases isKrylovExpansion_iff.mp h with ⟨hAUℓ, -, hAUm, -, -, -, -, -, hc_last⟩
  let T : Module.End 𝕜 (EuclideanSpace 𝕜 n) := Matrix.toEuclideanLin A
  obtain ⟨β, v, hβ, hv, hrec⟩ := expansion_pow_decomp h (m - ℓ - 1) (by omega)
  let j_last : Fin m := ⟨m - 1, Nat.sub_one_lt_of_lt hℓm⟩
  rw [show (⟨ℓ + (m - ℓ - 1), by omega⟩ : Fin m) = j_last from
    Fin.ext (by dsimp [j_last]; omega)] at hrec
  have hT_v : T v ∈ LinearMap.range U_m.toEuclideanLin := by
    rw [h.range_eq_sup_krylovSubspace]
    rcases Submodule.mem_sup.mp hv with ⟨w1, hw1, w2, hw2, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ ?_ ?_
    · have h1 := map_range_le_of_mul_eq_add hAUℓ ⟨w1, hw1, rfl⟩
      rw [← Module.End.krylovSubspace_one T u_start] at h1
      exact sup_le_sup_left
        (T.krylovSubspace_mono u_start (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hℓm))) _ h1
    · rw [show m - ℓ = m - ℓ - 1 + 1 by omega]
      exact Submodule.mem_sup_right
        (map_toEuclideanLin_krylovSubspace_le A u_start (m - ℓ - 1) ⟨w2, hw2, rfl⟩)
  have hT_last : T (WithLp.toLp 2 (U_m.col j_last)) =
      U_m.toEuclideanLin (WithLp.toLp 2 (H_m.col j_last)) + star (c_m j_last) • u_next := by
    rw [col_mul_add_vecMulVec hAUm j_last]
    apply WithLp.ofLp_injective 2
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  let P : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n := (1 - U_m * U_m.pinv).toEuclideanLin
  have hPU_zero : ∀ w ∈ LinearMap.range U_m.toEuclideanLin, P w = 0 := by
    rintro _ ⟨z, rfl⟩
    have hmat : (1 - U_m * U_m.pinv) * U_m = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
    change ((1 - U_m * U_m.pinv).toEuclideanLin ∘ₗ U_m.toEuclideanLin) z = 0
    simp only [Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hmat, map_zero]
    rfl
  have hpow_mℓ : (T ^ (m - ℓ)) u_start = (β * star (c_m j_last)) • u_next +
      (β • U_m.toEuclideanLin (WithLp.toLp 2 (H_m.col j_last)) + T v) := by
    calc (T ^ (m - ℓ)) u_start = (T ^ (m - ℓ - 1 + 1)) u_start := by
          rw [show m - ℓ - 1 + 1 = m - ℓ by omega]
      _ = T ((T ^ (m - ℓ - 1)) u_start) := by rw [pow_succ', mul_apply_eq_comp]
      _ = β • (U_m.toEuclideanLin (WithLp.toLp 2 (H_m.col j_last)) +
            star (c_m j_last) • u_next) + T v := by rw [hrec, map_add, map_smul, hT_last]
      _ = _ := by rw [smul_add, smul_smul]; abel
  have hP_eq : P ((T ^ (m - ℓ)) u_start) = (β * star (c_m j_last)) • P u_next := by
    rw [hpow_mℓ, map_add, map_smul,
      hPU_zero _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ⟨_, rfl⟩) hT_v), add_zero]
  have hcoeff : β * star (c_m j_last) ≠ 0 := mul_ne_zero hβ (star_ne_zero.mpr hc_last)
  change Submodule.span 𝕜 {P u_next} = Submodule.span 𝕜 {P ((T ^ (m - ℓ)) u_start)}
  rw [hP_eq]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ rfl
    have hsm := Submodule.smul_mem _ (β * star (c_m j_last))⁻¹
      (Submodule.mem_span_singleton_self ((β * star (c_m j_last)) • P u_next))
    rwa [inv_smul_smul₀ hcoeff] at hsm
  · rintro _ rfl
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The projection `(1 - Q * Qᴴ) * x` of any vector `x` when `Q` is an orthonormal basis of
`range(U)` equals `(1 - U * U.pinv) * x` (`Q * Qᴴ = U * U.pinv`). -/
theorem one_sub_orthonormal_mul_conjTranspose_eq [DecidableEq n] {m : ℕ}
    {U Q : Matrix n (Fin m) 𝕜} (hQ_orth : Qᴴ * Q = 1)
    (hQ_range : LinearMap.range Q.toEuclideanLin = LinearMap.range U.toEuclideanLin)
    (x : EuclideanSpace 𝕜 n) :
    (1 - Q * Qᴴ).toEuclideanLin x = (1 - U * U.pinv).toEuclideanLin x := by
  classical
  have hR : U = Q * (Qᴴ * U) := eq_mul_conjTranspose_mul_of_range_eq hQ_orth hQ_range
  have hQ_col : ∀ j : Fin m, ∃ y : EuclideanSpace 𝕜 (Fin m),
      U.toEuclideanLin y = WithLp.toLp 2 (Q.col j) := fun j ↦ by
    have hmem : WithLp.toLp 2 (Q.col j) ∈ LinearMap.range Q.toEuclideanLin :=
      ⟨EuclideanSpace.single j 1, (toEuclideanLin_col_eq Q j).symm⟩
    rw [hQ_range] at hmem
    exact hmem
  let M : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j ↦ (hQ_col j).choose.ofLp i
  have hUM : U * M = Q := by
    ext i j
    have heq := congr_arg (fun v : EuclideanSpace 𝕜 n ↦ v.ofLp i) (hQ_col j).choose_spec
    simpa [M, Matrix.mul_apply, Matrix.col_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct] using heq
  have hQM : (Qᴴ * U) * M = 1 := by rw [Matrix.mul_assoc, hUM, hQ_orth]
  have hMQ : M * (Qᴴ * U) = 1 := mul_eq_one_comm.mp hQM
  have hU_inj : Function.Injective U.mulVec := fun a b hab ↦ by
    simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc, hMQ] using congr_arg (M * Qᴴ).mulVec hab
  have hUU_inv : Uᴴ * U = (Qᴴ * U)ᴴ * (Qᴴ * U) := by
    calc Uᴴ * U = (Q * (Qᴴ * U))ᴴ * (Q * (Qᴴ * U)) := by conv_lhs => rw [hR]
      _ = (Qᴴ * U)ᴴ * (Qᴴ * Q) * (Qᴴ * U) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Qᴴ * U)ᴴ * (Qᴴ * U) := by rw [hQ_orth, Matrix.mul_one]
  have hinv : ((Qᴴ * U)ᴴ * (Qᴴ * U))⁻¹ = M * Mᴴ := Matrix.inv_eq_right_inv <| by
    calc ((Qᴴ * U)ᴴ * (Qᴴ * U)) * (M * Mᴴ)
        = (Qᴴ * U)ᴴ * ((Qᴴ * U) * M) * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = (Qᴴ * U)ᴴ * Mᴴ := by rw [hQM, Matrix.mul_one]
      _ = (M * (Qᴴ * U))ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = 1 := by rw [hMQ, Matrix.conjTranspose_one]
  rw [Matrix.pinv_eq_of_mulVec_injective hU_inj, hUU_inv, hinv,
    show U * (M * Mᴴ * Uᴴ) = (U * M) * (U * M)ᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], hUM]

/-- When `Uᴴ *ᵥ u_next.ofLp = 0`, `similarityCorrectionVec U u_next = 0`. -/
theorem similarityCorrectionVec_eq_zero_of_orth [DecidableEq n] {k : ℕ}
    {U : Matrix n (Fin k) 𝕜} {u_next : EuclideanSpace 𝕜 n} (hu : Uᴴ *ᵥ u_next.ofLp = 0) :
    similarityCorrectionVec U u_next = 0 := by
  classical
  rw [similarityCorrectionVec_def]
  apply WithLp.ofLp_injective 2
  rw [Matrix.toLpLin_apply, WithLp.ofLp_zero]
  have hmp := Matrix.isMoorePenroseInverse_pinv U
  rw [show U.pinv = (U.pinv * U.pinvᴴ) * Uᴴ by
    calc U.pinv = U.pinv * (U * U.pinv) := by rw [← Matrix.mul_assoc, hmp.2.1]
      _ = U.pinv * (U * U.pinv)ᴴ := by rw [hmp.2.2.1.eq]
      _ = (U.pinv * U.pinvᴴ) * Uᴴ := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc],
    ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]

/-- When `Uᴴ *ᵥ u_next.ofLp = 0`, `correctedNextVec U u_next = u_next`. -/
theorem correctedNextVec_eq_self_of_orth [DecidableEq n] {k : ℕ}
    {U : Matrix n (Fin k) 𝕜} {u_next : EuclideanSpace 𝕜 n} (hu : Uᴴ *ᵥ u_next.ofLp = 0) :
    correctedNextVec U u_next = u_next := by
  rw [correctedNextVec_def, similarityCorrectionVec_eq_zero_of_orth hu, map_zero, sub_zero]

/-- When `Uᴴ *ᵥ u_next.ofLp = 0`, `correctedKrylovMatrix U H u_next c = H`. -/
theorem correctedKrylovMatrix_eq_self_of_orth [DecidableEq n] {k : ℕ}
    {U : Matrix n (Fin k) 𝕜} (H : Matrix (Fin k) (Fin k) 𝕜)
    {u_next : EuclideanSpace 𝕜 n} (c : Fin k → 𝕜) (hu : Uᴴ *ᵥ u_next.ofLp = 0) :
    correctedKrylovMatrix U H u_next c = H := by
  rw [correctedKrylovMatrix_def, similarityCorrectionVec_eq_zero_of_orth hu, WithLp.ofLp_zero]
  ext i j
  simp

end Expansion

end Papers.arxiv_2601_10248
