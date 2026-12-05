module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marc Aurèle Gilles and Heather Wilber, "Low-Rank Approximation by Randomly Pivoted LU",
arXiv:2601.22344, https://arxiv.org/abs/2601.22344. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_22344.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Eckart–Young–Mirsky Optimality, Rank Drop, and Appendix A.1 Counterexamples

This module formalizes Section 2.2 (Eckart–Young–Mirsky low-rank optimality in squared Frobenius,
Frobenius, and spectral `L²` operator norms), rank drop under nonzero Gaussian elimination steps
(`luStep`), and concrete `2 × 2` counterexamples to the two typographical discrepancies in
Appendix A.1 of Gilles and Wilber, *Low-Rank Approximation by Randomly Pivoted LU*
(`arXiv:2601.22344v1`), proved unconditionally under standard Lean axioms.

## Main declarations

- **Section 2.2 (Eckart–Young–Mirsky optimality)**:
  `tailFrobSq_le_frobNormSq_sub_of_rank_le`, `frobNormSq_sub_truncatedSVD_eq`,
  `frobNormSq_truncatedSVD_isLeast`, `frobenius_norm_truncatedSVD_isLeast`,
  `l2_opNorm_sub_truncatedSVD_eq`, `l2_opNorm_truncatedSVD_isLeast`.
- **Rank drop under Gaussian elimination**:
  `rank_luStep_add_one_le`, `rank_luStep_le_sub_one`, `tailFrobSq_eq_zero_of_rank_le`.
- **Appendix A.1 source discrepancy counterexamples**:
  `case2_pre_printed_counterexample`, `case2_exp_unconjugated_modulus_counterexample`.

## Source correspondence

- Section 2.2 (`paper.tex`, lines 166–171, `arXiv:2601.22344v1`):
  `tailFrobSq_le_frobNormSq_sub_of_rank_le`, `frobNormSq_sub_truncatedSVD_eq`,
  `frobNormSq_truncatedSVD_isLeast`, `frobenius_norm_truncatedSVD_isLeast`,
  `l2_opNorm_sub_truncatedSVD_eq`, `l2_opNorm_truncatedSVD_isLeast`.
- Appendix A.1 (`\label{sec:doubling_proof}`, lines 1081–1229):
  `rank_luStep_add_one_le`, `rank_luStep_le_sub_one`, `tailFrobSq_eq_zero_of_rank_le`.

## Formalization Notes

- Appendix A.1 (`\label{eq:case2-pre}`, `paper.tex:1168–1173`, `arXiv:2601.22344v1`): the displayed
  algebra drops the prefactor `1 / (|a_{r₁c₁}|² ‖P e_{c₁}‖²)` when passing from line 1161 to
  lines 1168–1172. `case2_pre_printed_counterexample` exhibits `9 / 8 ≠ 9 / 4` on
  `Matrix.of ![![2, 1], ![1, 2]]`.
- Appendix A.1 (`paper.tex:1179–1180`, `arXiv:2601.22344v1`): the conditional expectation displays
  `[A P⊥]_{ic₁}²` and `[A P]_{ic₁}²` instead of `|[A P⊥]_{ic₁}|²` and `|[A P]_{ic₁}|²`.
  `case2_exp_unconjugated_modulus_counterexample` exhibits `(A (P e₀) 0) ^ 2 = -9 / 4` with
  negative real part versus `Complex.normSq = 9 / 4` on `Complex.I • Matrix.of ![![2, 1], ![1, 2]]`.
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2601_22344

/-! ### 1. Section 2.2: Eckart–Young–Mirsky optimality -/

section EckartYoung

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Eckart–Young–Mirsky lower bound in Frobenius norm**: for every `B : Matrix m n ℂ` with
`B.rank ≤ k`, the tail singular-value sum `tailFrobSq A k` is at most `frobNormSq (A - B)`. -/
theorem tailFrobSq_le_frobNormSq_sub_of_rank_le
    (A : Matrix m n ℂ) {B : Matrix m n ℂ} {k : ℕ} (hB : B.rank ≤ k) :
    tailFrobSq A k ≤ frobNormSq (A - B) := by
  open scoped Matrix.Norms.Frobenius in
  rw [tailFrobSq_def, frobNormSq_eq_frobenius_norm_sq]
  exact A.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hB

/-- The squared Frobenius approximation error of `A.truncatedSVD k` equals `tailFrobSq A k`. -/
theorem frobNormSq_sub_truncatedSVD_eq (A : Matrix m n ℂ) (k : ℕ) :
    frobNormSq (A - A.truncatedSVD k) = tailFrobSq A k := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNormSq_eq_frobenius_norm_sq, tailFrobSq_eq_frobenius_norm_sub_truncatedSVD_sq]

/-- **Eckart–Young–Mirsky optimality (squared Frobenius norm)**: `A.truncatedSVD k` minimizes
`frobNormSq (A - B)` among all matrices `B` of rank at most `k`. -/
theorem frobNormSq_truncatedSVD_isLeast (A : Matrix m n ℂ) (k : ℕ) :
    IsLeast {r : ℝ | ∃ B : Matrix m n ℂ, B.rank ≤ k ∧ r = frobNormSq (A - B)}
      (frobNormSq (A - A.truncatedSVD k)) := by
  refine ⟨⟨A.truncatedSVD k, A.rank_truncatedSVD_le k, rfl⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [frobNormSq_sub_truncatedSVD_eq]
  exact tailFrobSq_le_frobNormSq_sub_of_rank_le A hB

/-- **Eckart–Young–Mirsky optimality (Frobenius norm)**: `A.truncatedSVD k` minimizes
`‖A - B‖` in the Frobenius norm among all matrices `B` of rank at most `k`. -/
theorem frobenius_norm_truncatedSVD_isLeast (A : Matrix m n ℂ) (k : ℕ) :
    open scoped Matrix.Norms.Frobenius in
    IsLeast {r : ℝ | ∃ B : Matrix m n ℂ, B.rank ≤ k ∧ r = ‖A - B‖}
      ‖A - A.truncatedSVD k‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨⟨A.truncatedSVD k, A.rank_truncatedSVD_le k, rfl⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← frobNormSq_eq_frobenius_norm_sq, ← frobNormSq_eq_frobenius_norm_sq,
    frobNormSq_sub_truncatedSVD_eq]
  exact tailFrobSq_le_frobNormSq_sub_of_rank_le A hB

/-- The spectral operator norm approximation error of `A.truncatedSVD k` equals the `k`-th
singular value `A.toEuclideanLin.singularValues k`. -/
theorem l2_opNorm_sub_truncatedSVD_eq (A : Matrix m n ℂ) (k : ℕ) :
    open scoped Matrix.Norms.L2Operator in
    ‖A - A.truncatedSVD k‖ = A.toEuclideanLin.singularValues k :=
  A.l2_opNorm_sub_truncatedSVD k

/-- **Eckart–Young–Mirsky optimality (spectral `L²` operator norm)**: `A.truncatedSVD k`
minimizes `‖A - B‖` in the Euclidean spectral operator norm among all matrices `B` of rank at
most `k`. -/
theorem l2_opNorm_truncatedSVD_isLeast (A : Matrix m n ℂ) (k : ℕ) :
    open scoped Matrix.Norms.L2Operator in
    IsLeast {r : ℝ | ∃ B : Matrix m n ℂ, B.rank ≤ k ∧ r = ‖A - B‖}
      ‖A - A.truncatedSVD k‖ := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨⟨A.truncatedSVD k, A.rank_truncatedSVD_le k, rfl⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  have hBz : B.toEuclideanLin.singularValues k = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hB
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    A.toEuclideanLin B.toEuclideanLin k
  rw [hBz, sub_zero, abs_of_nonneg (A.toEuclideanLin.singularValues_nonneg k)] at hweyl
  have hop : ‖LinearMap.toContinuousLinearMap (A.toEuclideanLin - B.toEuclideanLin)‖ =
      ‖A - B‖ := by
    have hlin : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A - B) =
        LinearMap.toContinuousLinearMap (A.toEuclideanLin - B.toEuclideanLin) := by
      ext x; simp
    rw [Matrix.l2_opNorm_def, hlin]
  rw [l2_opNorm_sub_truncatedSVD_eq]
  exact hweyl.trans_eq hop

end EckartYoung

/-! ### 2. Rank drop under Gaussian elimination -/

section RankDrop

/-- Selecting a nonzero pivot `(i, j)` decreases matrix rank by at least `1`:
`(luStep A i j).rank + 1 ≤ A.rank`. -/
theorem rank_luStep_add_one_le {m n : Type*} [Fintype n]
    {A : Matrix m n ℂ} {i : m} {j : n} (h : A i j ≠ 0) :
    (luStep A i j).rank + 1 ≤ A.rank := by
  classical
  let B := luStep A i j
  have hsub : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x - ((A i j)⁻¹ * ∑ c : n, A i c * x c) • Pi.single j 1, ?_⟩
    ext r
    simp only [B, Matrix.mulVecLin_apply, luStep_apply, Matrix.mulVec, dotProduct,
      map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_sub_distrib, sub_mul]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hcol_mem : A.col j ∈ LinearMap.range A.mulVecLin :=
    ⟨Pi.single j 1, by ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hcol_not : A.col j ∉ LinearMap.range B.mulVecLin := by
    rintro ⟨x, hx⟩
    have hrow0 : (B *ᵥ x) i = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun c _ ↦ by
        dsimp only [B]; rw [luStep_apply_pivot_row h c, zero_mul]
    have hij := congrFun hx i
    rw [Matrix.mulVecLin_apply, hrow0, Matrix.col_apply] at hij
    exact h hij.symm
  let V := LinearMap.range A.mulVecLin
  have hfinV : Module.Finite ℂ V := Module.Finite.range A.mulVecLin
  let W : Submodule ℂ V := (LinearMap.range B.mulVecLin).comap V.subtype
  have hW_lt : W < ⊤ := by
    rw [lt_top_iff_ne_top]; intro heq
    have : ⟨A.col j, hcol_mem⟩ ∈ W := heq ▸ Submodule.mem_top
    exact hcol_not this
  have hfin_lt : Module.finrank ℂ W < Module.finrank ℂ V := by
    simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hW_lt
  have hW_eq : Module.finrank ℂ W = B.rank := by
    have hrange : LinearMap.range B.mulVecLin ≤ V.subtype.range := by
      rw [Submodule.range_subtype]; exact hsub
    have hmap : Submodule.map V.subtype W = LinearMap.range B.mulVecLin :=
      Submodule.map_comap_eq_of_le hrange
    rw [← Submodule.finrank_map_subtype_eq V W, hmap, Matrix.rank_eq_finrank_span_cols B,
      ← Matrix.range_mulVecLin B]
  rw [hW_eq] at hfin_lt
  rw [Matrix.rank_eq_finrank_span_cols A, ← Matrix.range_mulVecLin A]
  exact hfin_lt

/-- Selecting a nonzero pivot `(i, j)` gives `(luStep A i j).rank ≤ A.rank - 1`. -/
theorem rank_luStep_le_sub_one {m n : Type*} [Fintype n]
    {A : Matrix m n ℂ} {i : m} {j : n} (h : A i j ≠ 0) :
    (luStep A i j).rank ≤ A.rank - 1 :=
  Nat.le_sub_of_add_le (rank_luStep_add_one_le h)

/-- If `A.rank ≤ k`, then all singular values from index `k` onward vanish, so
`tailFrobSq A k = 0`. -/
theorem tailFrobSq_eq_zero_of_rank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} {k : ℕ} (hA : A.rank ≤ k) :
    tailFrobSq A k = 0 := by
  have hle := tailFrobSq_le_frobNormSq_sub_of_rank_le A hA
  rw [sub_self, frobNormSq_zero] at hle
  exact le_antisymm hle (tailFrobSq_nonneg A k)

end RankDrop

/-! ### 3. Source discrepancy counterexamples (Appendix A.1) -/

section ErrataCounterexamples

private lemma inner_toEuclideanLin_self_eq_normSq_sum {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    RCLike.re ⟪x, (Aᴴ * A).toEuclideanLin x⟫_ℂ = ‖A.toEuclideanLin x‖ ^ 2 := by
  classical
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    ← Matrix.toEuclideanLin, ← Matrix.toEuclideanLin,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq]

private lemma twoByTwo_gram_eq (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hG : Aᴴ * A = Matrix.of ![![5, 4], ![4, 5]]) :
    let v := A.toEuclideanLin.rightSingularBasis
    let V := v.spanIndices {j | (j : ℕ) < 1}
    let P := V.starProjection
    let Pperp := Vᗮ.starProjection
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    P e₀ = (1 / 2 : ℂ) • WithLp.toLp 2 ![1, 1] ∧
      Pperp e₀ = (1 / 2 : ℂ) • WithLp.toLp 2 ![1, -1] := by
  intro v V P Pperp e₀
  let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hN : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let idx₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))) := ⟨0, by omega⟩
  have hGu₀ : (Aᴴ * A).toEuclideanLin u₀ = (9 : ℂ) • u₀ := by
    rw [hG]; ext i; fin_cases i <;> simp [u₀, Matrix.toLpLin_apply] <;> norm_num
  have hAu₀_sq : ‖A.toEuclideanLin u₀‖ ^ 2 = 18 := by
    rw [← inner_toEuclideanLin_self_eq_normSq_sum, hGu₀,
      show (9 : ℂ) = algebraMap ℝ ℂ 9 by norm_num, inner_smul_right,
      RCLike.re_ofReal_mul, EuclideanSpace.inner_eq_star_dotProduct]
    simp [u₀, dotProduct, Fin.sum_univ_two]; norm_num
  have hu₀_sq : ‖u₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u₀]; norm_num
  have hσ_ge : 9 ≤ A.toEuclideanLin.singularValues 0 ^ 2 := by
    have hbd := A.toEuclideanLin.norm_apply_le_singularValues_mul_norm (n := 0) (x := u₀) (by simp)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    rw [mul_pow, hAu₀_sq, hu₀_sq] at hsq; linarith
  have heig : (Aᴴ * A).toEuclideanLin (v idx₀) =
      ((A.toEuclideanLin.singularValues 0 ^ 2 : ℝ) : ℂ) • v idx₀ := by
    have h := A.toEuclideanLin.adjoint_comp_self_rightSingularBasis idx₀
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.comp_apply,
      show Aᴴ.toEuclideanLin (A.toEuclideanLin (v idx₀)) = (Aᴴ * A).toEuclideanLin (v idx₀) by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]] at h
    simpa [idx₀, v] using h
  have hrow0 := congrFun (congrArg WithLp.ofLp heig) 0
  have hrow1 := congrFun (congrArg WithLp.ofLp heig) 1
  simp only [hG, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PiLp.smul_apply, smul_eq_mul] at hrow0 hrow1
  have hdiff : ((A.toEuclideanLin.singularValues 0 ^ 2 : ℝ) : ℂ) * (v idx₀ 0 - v idx₀ 1) =
      v idx₀ 0 - v idx₀ 1 := by linear_combination hrow1 - hrow0
  have hne1 : ((A.toEuclideanLin.singularValues 0 ^ 2 : ℝ) : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; intro h1
    have h1r := congrArg Complex.re h1
    simp only [Complex.ofReal_re, Complex.one_re] at h1r; linarith
  have hv01 : v idx₀ 1 = v idx₀ 0 := by
    have h0 : (((A.toEuclideanLin.singularValues 0 ^ 2 : ℝ) : ℂ) - 1) *
        (v idx₀ 0 - v idx₀ 1) = 0 := by linear_combination hdiff
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hne1
    · exact (sub_eq_zero.mp h).symm
  have hv_eq : v idx₀ = v idx₀ 0 • u₀ := by ext i; fin_cases i <;> simp [u₀, hv01]
  have hv_ne : v idx₀ 0 ≠ 0 := by
    intro h0; have hnorm := v.orthonormal.1 idx₀
    rw [hv_eq, h0, zero_smul, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hu₀_mem : u₀ ∈ V := by
    have hv_mem : v idx₀ ∈ V := v.mem_spanIndices_of_mem (by simp [idx₀])
    have hsmul := V.smul_mem (v idx₀ 0)⁻¹ hv_mem
    nth_rw 2 [hv_eq] at hsmul
    rwa [smul_smul, inv_mul_cancel₀ hv_ne, one_smul] at hsmul
  have hPe₀ : P e₀ = (1 / 2 : ℂ) • u₀ := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (V.smul_mem _ hu₀_mem) fun w hw ↦ ?_
    have hw_span : w ∈ Submodule.span ℂ {v idx₀} := by
      have hset : ({j | (j : ℕ) < 1} : Set (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))))) =
          {idx₀} := by ext j; simp [Fin.ext_iff, idx₀]
      dsimp only [V] at hw
      rw [OrthonormalBasis.spanIndices_eq_span, hset, Set.image_singleton] at hw
      exact hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw_span
    rw [hv_eq, smul_smul, inner_smul_right]
    have hperp : ⟪e₀ - (1 / 2 : ℂ) • u₀, u₀⟫_ℂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀, u₀, EuclideanSpace.single, map_ofNat]; norm_num
    rw [hperp, mul_zero]
  refine ⟨hPe₀, ?_⟩
  rw [show Pperp e₀ = e₀ - P e₀ from V.starProjection_orthogonal_val e₀, hPe₀]
  ext i; fin_cases i <;> simp [e₀, u₀, EuclideanSpace.single]
  norm_num

/-- **Source erratum counterexample (`paper.tex:1168–1173`)**:
for `A = Matrix.of ![![2, 1], ![1, 2]]`, `k = 1`, and pivot `(0, 0)`, `P e₀ ≠ 0` and the exact
value `(1 / ‖P e₀‖²) ⟪P e₀, G^{(1)} P e₀⟫ = 9 / 8` differs from the printed expression
`‖A P e₀‖² |[A P⊥]_{0,0}|² + |[A P]_{0,0}|² ‖A P⊥ e₀‖² = 9 / 4` due to the omitted
`1 / (|a_{0,0}|² ‖P e₀‖²)` prefactor. -/
theorem case2_pre_printed_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 2]]
    let V := A.toEuclideanLin.rightSingularBasis.spanIndices {j | (j : ℕ) < 1}
    let P := V.starProjection
    let Pperp := Vᗮ.starProjection
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    P e₀ ≠ 0 ∧
      (1 / ‖P e₀‖ ^ 2) *
        RCLike.re ⟪P e₀, ((luStep A 0 0)ᴴ * luStep A 0 0).toEuclideanLin (P e₀)⟫_ℂ = 9 / 8 ∧
      ‖A.toEuclideanLin (P e₀)‖ ^ 2 * Complex.normSq (A.toEuclideanLin (Pperp e₀) 0) +
        Complex.normSq (A.toEuclideanLin (P e₀) 0) * ‖A.toEuclideanLin (Pperp e₀)‖ ^ 2 = 9 / 4 ∧
      (1 / ‖P e₀‖ ^ 2) *
        RCLike.re ⟪P e₀, ((luStep A 0 0)ᴴ * luStep A 0 0).toEuclideanLin (P e₀)⟫_ℂ ≠
      ‖A.toEuclideanLin (P e₀)‖ ^ 2 * Complex.normSq (A.toEuclideanLin (Pperp e₀) 0) +
        Complex.normSq (A.toEuclideanLin (P e₀) 0) * ‖A.toEuclideanLin (Pperp e₀)‖ ^ 2 := by
  intro A V P Pperp e₀
  have hG : Aᴴ * A = Matrix.of ![![5, 4], ![4, 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
       norm_num)
  obtain ⟨hPe₀, hPperp⟩ := twoByTwo_gram_eq A hG
  have hP_ne : P e₀ ≠ 0 := by
    intro h0; have h0' := congrFun (congrArg WithLp.ofLp h0) 0
    rw [hPe₀] at h0'; norm_num at h0'
  have hP_norm_sq : ‖P e₀‖ ^ 2 = 1 / 2 := by
    rw [hPe₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have hB : luStep A 0 0 = Matrix.of ![![0, 0], ![0, (3 / 2 : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, luStep_apply]; norm_num
  have hB_Pe₀ : (luStep A 0 0).toEuclideanLin (P e₀) = WithLp.toLp 2 ![0, (3 / 4 : ℂ)] := by
    rw [hB, hPe₀]; ext i; fin_cases i <;> simp [Matrix.toLpLin_apply]; norm_num
  have hLHS : (1 / ‖P e₀‖ ^ 2) *
      RCLike.re ⟪P e₀, ((luStep A 0 0)ᴴ * luStep A 0 0).toEuclideanLin (P e₀)⟫_ℂ = 9 / 8 := by
    rw [inner_toEuclideanLin_self_eq_normSq_sum, hB_Pe₀, hP_norm_sq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp; norm_num
  have hAP : A.toEuclideanLin (P e₀) = WithLp.toLp 2 ![(3 / 2 : ℂ), (3 / 2 : ℂ)] := by
    rw [hPe₀]; ext i; fin_cases i <;> (simp [A, Matrix.toLpLin_apply]; norm_num)
  have hAPp : A.toEuclideanLin (Pperp e₀) = WithLp.toLp 2 ![(1 / 2 : ℂ), -(1 / 2 : ℂ)] := by
    rw [hPperp]; ext i; fin_cases i <;> (simp [A, Matrix.toLpLin_apply]; norm_num)
  have hRHS : ‖A.toEuclideanLin (P e₀)‖ ^ 2 * Complex.normSq (A.toEuclideanLin (Pperp e₀) 0) +
      Complex.normSq (A.toEuclideanLin (P e₀) 0) * ‖A.toEuclideanLin (Pperp e₀)‖ ^ 2 = 9 / 4 := by
    rw [hAP, hAPp, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.norm_div, Complex.norm_ofNat, norm_neg, norm_one, Complex.normSq_div,
      Complex.normSq_ofNat, Complex.normSq_one]
    norm_num
  refine ⟨hP_ne, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]; norm_num

/-- **Source erratum counterexample (`paper.tex:1179–1180`)**:
for `A = Complex.I • Matrix.of ![![2, 1], ![1, 2]]` and `k = 1`, the printed un-modded entry
square `((A (P e₀)) 0) ^ 2 = -9 / 4` has strictly negative real part and differs from
`Complex.normSq ((A (P e₀)) 0) = 9 / 4`. -/
theorem case2_exp_unconjugated_modulus_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • Matrix.of ![![2, 1], ![1, 2]]
    let V := A.toEuclideanLin.rightSingularBasis.spanIndices {j | (j : ℕ) < 1}
    let P := V.starProjection
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    P e₀ ≠ 0 ∧
      (A.toEuclideanLin (P e₀) 0) ^ 2 = -(9 / 4 : ℂ) ∧
      ((A.toEuclideanLin (P e₀) 0) ^ 2).re < 0 ∧
      Complex.normSq (A.toEuclideanLin (P e₀) 0) = 9 / 4 ∧
      (A.toEuclideanLin (P e₀) 0) ^ 2 ≠ (Complex.normSq (A.toEuclideanLin (P e₀) 0) : ℂ) := by
  intro A V P e₀
  have hG : Aᴴ * A = Matrix.of ![![5, 4], ![4, 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
       ring_nf; norm_num)
  obtain ⟨hPe₀, _⟩ := twoByTwo_gram_eq A hG
  have hP_ne : P e₀ ≠ 0 := by
    intro h0; have h0' := congrFun (congrArg WithLp.ofLp h0) 0
    rw [hPe₀] at h0'; norm_num at h0'
  have hAP0 : A.toEuclideanLin (P e₀) 0 = (3 / 2 : ℂ) * Complex.I := by
    rw [hPe₀]; simp [A, Matrix.toLpLin_apply]; ring
  have hsq : (A.toEuclideanLin (P e₀) 0) ^ 2 = -(9 / 4 : ℂ) := by
    rw [hAP0, mul_pow, Complex.I_sq]; norm_num
  have hre : ((A.toEuclideanLin (P e₀) 0) ^ 2).re < 0 := by rw [hsq]; norm_num
  have hnsq : Complex.normSq (A.toEuclideanLin (P e₀) 0) = 9 / 4 := by
    rw [hAP0, Complex.normSq_mul, Complex.normSq_I, mul_one]; norm_num
  refine ⟨hP_ne, hsq, hre, hnsq, ?_⟩
  rw [hsq, hnsq]; intro heq
  have hre_eq := congrArg Complex.re heq
  norm_num at hre_eq

end ErrataCounterexamples

end Papers.arxiv_2601_22344

end
