module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12756.TwoTransitiveRep

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Gram Spectra, Compatible SVD, and Orbit Softmax Rigidity for Two-Transitive Actions

Spectral decomposition of two-transitive orbit matrices and softmax orbit rigidity over `Fin m`
(`2 ≤ m`):

1. **Gram spectrum and compatible SVD of two-transitive orbit matrices**: exact formulas for
   `orbitMat v * (orbitMat v)ᴴ` over `[RCLike 𝕜]`, `ℂ`, and `ℝ`, existence of a compatible rank
   `(m - 1)` SVD on the zero-sum subspace, and exact evaluation of all operator singular values.
2. **Orbit softmax rigidity and multi-block SVD isotropy**: characterization of diagonal factors
   whose `softmaxCols (U * diagonal σ * Vᵀ)` forms a $G$-orbit, together with the multi-block
   isotropy step where the block right singular factor is not assumed column-orthonormal.

## Main declarations

- `singularValues_of_zeroSum_proj_gram`, `le_card_of_two_pretransitive`,
  `two_le_card_of_two_pretransitive`, `gram_orbitMat_eq`, `two_transitive_gram_spectrumC`,
  `gram_orbitMat_real_eq`, `exists_compatible_svd_two_transitive`,
  `exists_compatible_compactSVD_two_transitive`.
- `orbit_softmax_iff_const`, `orbit_softmax_iff_nonneg_const`,
  `eq_const_of_orbit_softmax_factor`, `eq_nonneg_const_of_orbit_softmax_factor`,
  `twoTransitive_perm_fin3_witness`.

## Source correspondence

From `main.tex` (`arXiv:2605.12756`):

- `\label{lem:2_transitive_svd}`:
  `gram_orbitMat_eq`, `two_transitive_gram_spectrumC`,
  `gram_orbitMat_real_eq`, `exists_compatible_svd_two_transitive`,
  `exists_compatible_compactSVD_two_transitive`.
- `\label{lem:orbit_S_softmax_2_transitive}`:
  `orbit_softmax_iff_const`, `orbit_softmax_iff_nonneg_const`.
- Step 5 of `\label{thm:2_transitive_multiblock}` (SVD-isotropy on an active two-transitive block):
  `eq_const_of_orbit_softmax_factor`, `eq_nonneg_const_of_orbit_softmax_factor`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open scoped InnerProductSpace Matrix

/-! ### 1. Gram Spectrum and Compatible SVD of Two-Transitive Orbit Matrices -/

section TwoTransitiveSVD

/-- Exact operator singular values of any `m × n` real matrix `C` whose row Gram matrix equals
`γ ^ 2 • (1 - m⁻¹ • allOnesMatrix)` with `0 ≤ γ`. -/
theorem singularValues_of_zeroSum_proj_gram {n : Type*} [Fintype n] [DecidableEq n]
    {m : ℕ} (hm : 1 ≤ m) {C : Matrix (Fin m) n ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ} (hU : Uᵀ * U = 1)
    (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0)
    (hgram : C * Cᵀ = (γ ^ 2) • ((1 : Matrix (Fin m) (Fin m) ℝ) -
      (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m))) :
    ∀ i : ℕ, (Matrix.toEuclideanLin C).singularValues i = if i < m - 1 then γ else 0 := by
  let e := zeroSumExtendedBasis hm hU hUsum
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let μ : Fin m → ℝ := fun i ↦ if i.1 < m - 1 then γ ^ 2 else 0
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    dsimp only [μ]; by_cases hi : i.1 < m - 1 <;> by_cases hj : j.1 < m - 1
    · simp [hi, hj]
    · simp [hi, hj, sq_nonneg γ]
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
    · simp [hi, hj]
  have heig (i : Fin m) :
      (LinearMap.adjoint (Matrix.toEuclideanLin Cᵀ) ∘ₗ Matrix.toEuclideanLin Cᵀ) (e i) =
        (μ i : ℝ) • e i := by
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      show Matrix.toEuclideanLin C (Matrix.toEuclideanLin Cᵀ (e i)) =
        Matrix.toEuclideanLin (C * Cᵀ) (e i) by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]]
    have hCC : (C * Cᵀ) *ᵥ (e i).ofLp = μ i • (e i).ofLp := by
      rw [hgram]; by_cases hi : i.1 < m - 1
      · have hsum_ei : ∑ s : Fin m, (e i) s = 0 := by
          simp [e, zeroSumExtendedBasis_apply, hi, hUsum ⟨i.1, hi⟩]
        have hall_ei : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℝ) *ᵥ
            (e i).ofLp = 0 := by ext s; simp [Matrix.mulVec, dotProduct, hsum_ei]
        simp [μ, hi, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hall_ei]
      · have hei_const : (e i).ofLp = (Real.sqrt m)⁻¹ • fun _ ↦ (1 : ℝ) := by
          simp [e, zeroSumExtendedBasis_apply, hi]
        have hall_one : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℝ) *ᵥ
            (fun _ ↦ 1) = fun _ ↦ (m : ℝ) := by ext s; simp [Matrix.mulVec, dotProduct]
        simp only [μ, hi, ↓reduceIte, zero_smul]
        rw [hei_const, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.sub_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec, hall_one]
        ext s; simp [inv_mul_cancel₀ hm_pos.ne']
    ext r
    simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hCC r
  have hadj : (Matrix.toEuclideanLin C).singularValues =
      (Matrix.toEuclideanLin Cᵀ).singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  intro i; rw [hadj]
  by_cases him : i < m
  · have hsq := (Matrix.toEuclideanLin Cᵀ).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e hμ_anti heig ⟨i, him⟩
    have hnn := (Matrix.toEuclideanLin Cᵀ).singularValues_nonneg i
    simp only [μ] at hsq
    by_cases hi : i < m - 1
    · simp only [hi, ↓reduceIte] at hsq ⊢; rwa [← sq_eq_sq₀ hnn hγ]
    · simp only [hi, ↓reduceIte] at hsq ⊢; exact sq_eq_zero_iff.mp hsq
  · simp only [show ¬ i < m - 1 by omega, ↓reduceIte]
    exact (Matrix.toEuclideanLin Cᵀ).singularValues_of_finrank_le
      (by rw [finrank_euclideanSpace_fin]; omega)

variable {G : Type*} {m : ℕ} [Group G] [Fintype G] [MulAction G (Fin m)]
  [h2 : MulAction.IsMultiplyPretransitive G (Fin m) 2]

/-- A group acting $2$-transitively on `Fin m` (`2 ≤ m`) has cardinality at least `m`. -/
theorem le_card_of_two_pretransitive (hm : 2 ≤ m) : m ≤ Fintype.card G := by
  have htrans : MulAction.IsPretransitive G (Fin m) :=
    MulAction.isPretransitive_of_is_two_pretransitive
  let i₀ : Fin m := ⟨0, by omega⟩
  let f : Fin m → G := fun i ↦ Classical.choose (htrans.exists_smul_eq i₀ i)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hi : f i • i₀ = i := Classical.choose_spec (htrans.exists_smul_eq i₀ i)
    have hj : f j • i₀ = j := Classical.choose_spec (htrans.exists_smul_eq i₀ j)
    rw [← hi, ← hj, hij]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj

/-- Any group acting $2$-transitively on `Fin m` (`2 ≤ m`) has at least two elements. -/
theorem two_le_card_of_two_pretransitive (hm : 2 ≤ m) : 2 ≤ Fintype.card G :=
  le_trans hm (le_card_of_two_pretransitive hm)

private lemma card_div_sub_one_pos (hm : 2 ≤ m) :
    0 < (Fintype.card G : ℝ) / ((m : ℝ) - 1) := by
  have hG : (0 : ℝ) < Fintype.card G :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (two_le_card_of_two_pretransitive (G := G) hm))
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact div_pos hG hm1

/-- **Gram matrix formula for a two-transitive orbit matrix** (`\label{lem:2_transitive_svd}`):
over `[RCLike 𝕜]` with `2 ≤ m` and `∑ k, v k = 0`,
`orbitMat v * (orbitMat v)ᴴ = ((|G| / (m - 1)) * ∑ k, ‖v k‖²) • (1 - m⁻¹ • allOnesMatrix)`. -/
theorem gram_orbitMat_eq (hm : 2 ≤ m) {𝕜 : Type*} [RCLike 𝕜] {v : Fin m → 𝕜}
    (hv_sum : ∑ k, v k = 0) :
    orbitMat (G := G) v * (orbitMat (G := G) v)ᴴ =
      (((Fintype.card G : ℝ) / ((m : ℝ) - 1) * ∑ k : Fin m, ‖v k‖ ^ 2 : ℝ) : 𝕜) •
        ((1 : Matrix (Fin m) (Fin m) 𝕜) -
          ((m : ℝ)⁻¹ : 𝕜) • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
  let C : Matrix (Fin m) G 𝕜 := orbitMat v
  obtain ⟨a, b, hmat, _⟩ :=
    two_orbit_matrix_form (G := G) hm (C * Cᴴ) (permRep_mul_gram_orbitMat v)
  have hker := gram_orbitMat_mulVec_const_one (G := G) hv_sum
  change (C * Cᴴ) *ᵥ (fun _ ↦ (1 : 𝕜)) = 0 at hker
  have hall1 : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) 𝕜) *ᵥ
      (fun _ ↦ (1 : 𝕜)) = fun _ ↦ (m : 𝕜) := by ext i; simp [Matrix.mulVec, dotProduct]
  rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    hall1] at hker
  have h0 : (a - b) + b * (m : 𝕜) = 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] using
      congrFun hker ⟨0, by omega⟩
  have hmb : (m : 𝕜) * b = -(a - b) := by rw [mul_comm]; exact eq_neg_of_add_eq_zero_right h0
  have htr1 : (C * Cᴴ).trace = ((m : 𝕜) - 1) * (a - b) := by
    rw [hmat, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
    have hall_tr : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) 𝕜).trace =
        (m : 𝕜) := by simp [Matrix.trace, Matrix.diag_apply]
    rw [hall_tr, smul_eq_mul, smul_eq_mul, mul_comm b, hmb]; ring
  have hm1_ne : ((m : 𝕜) - 1) ≠ 0 := by
    have hm1_real : ((m : ℝ) - 1) ≠ 0 := by
      have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    exact_mod_cast hm1_real
  have hm_ne : (m : 𝕜) ≠ 0 := by exact_mod_cast Nat.cast_ne_zero.mpr (by omega : m ≠ 0)
  have hlam :
      a - b = (((Fintype.card G : ℝ) / ((m : ℝ) - 1) * ∑ k : Fin m, ‖v k‖ ^ 2 : ℝ) : 𝕜) := by
    have htr2 := trace_gram_orbitMat (G := G) v
    change (C * Cᴴ).trace = _ at htr2; rw [htr1] at htr2
    apply mul_left_cancel₀ hm1_ne; rw [htr2]; push_cast; field_simp [hm1_ne]
  have hb : b = -((m : 𝕜)⁻¹) * (a - b) := by
    apply mul_left_cancel₀ hm_ne
    rw [hmb, ← mul_assoc, mul_neg, mul_inv_cancel₀ hm_ne, neg_one_mul]
  have hcoeff (d : 𝕜) : d • (1 : Matrix (Fin m) (Fin m) 𝕜) +
      (-((m : 𝕜)⁻¹) * d) • Matrix.allOnesMatrix (Fin m) (Fin m) =
      d • ((1 : Matrix (Fin m) (Fin m) 𝕜) -
        (m : 𝕜)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
    rw [smul_sub, sub_eq_add_neg, ← neg_smul, smul_smul, mul_comm (-((m : 𝕜)⁻¹)) d, mul_neg,
      ← neg_mul]
  rw [hmat]; nth_rw 2 [hb]; rw [hcoeff (a - b), hlam]; congr 3; push_cast; rfl

/-- **Complex Gram spectrum lemma** (`\label{lem:2_transitive_svd}`):
for `v : Fin m → ℂ` nonzero with `∑ k, v k = 0` and `C := orbitMat v`:
`(C * Cᴴ) *ᵥ (fun _ ↦ 1) = 0`, `C * Cᴴ` acts on `∑ i, y i = 0` as `lam • y` with
`lam = ((Fintype.card G : ℝ) / ((m : ℝ) - 1) * ∑ k, ‖v k‖ ^ 2 : ℝ)` strictly positive, and
`(C * Cᴴ).trace = (Fintype.card G : ℂ) * ∑ k, (‖v k‖ ^ 2 : ℂ)`. -/
theorem two_transitive_gram_spectrumC (hm : 2 ≤ m) {v : Fin m → ℂ} (hv_ne : v ≠ 0)
    (hv_sum : ∑ k, v k = 0) :
    let C : Matrix (Fin m) G ℂ := orbitMat v
    let lamReal : ℝ := (Fintype.card G : ℝ) / ((m : ℝ) - 1) * ∑ k : Fin m, ‖v k‖ ^ 2
    let lam : ℂ := (lamReal : ℂ)
    0 < lamReal ∧
      (C * Cᴴ) *ᵥ (fun _ ↦ 1) = 0 ∧
      (∀ y : Fin m → ℂ, ∑ i, y i = 0 → (C * Cᴴ) *ᵥ y = lam • y) ∧
      (C * Cᴴ).trace = (Fintype.card G : ℂ) * ∑ k : Fin m, (‖v k‖ ^ 2 : ℂ) := by
  intro C lamReal lam
  have hv_sq_pos : 0 < ∑ k : Fin m, ‖v k‖ ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k : Fin m, v k ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hv_ne (funext hnone)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk))
      (Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
  have hgram : C * Cᴴ = lam • ((1 : Matrix (Fin m) (Fin m) ℂ) -
      ((m : ℝ)⁻¹ : ℂ) • Matrix.allOnesMatrix (Fin m) (Fin m)) := gram_orbitMat_eq hm hv_sum
  refine ⟨mul_pos (card_div_sub_one_pos (G := G) hm) hv_sq_pos,
    gram_orbitMat_mulVec_const_one hv_sum, fun y hy ↦ ?_, ?_⟩
  · have hall : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℂ) *ᵥ y = 0 := by
      ext i; simp [Matrix.mulVec, dotProduct, hy]
    rw [hgram, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hall,
      smul_zero, sub_zero]
  · simpa [Complex.ofReal_sum] using trace_gram_orbitMat (G := G) v

/-- **Real Gram matrix formula** (`\label{lem:2_transitive_svd}`):
for `v : Fin m → ℝ` with `∑ k, v k = 0`,
`orbitMat v * (orbitMat v)ᵀ = (|G| / (m - 1) * (v ⬝ᵥ v)) • (1 - m⁻¹ • allOnesMatrix)`. -/
theorem gram_orbitMat_real_eq (hm : 2 ≤ m) {v : Fin m → ℝ} (hv_sum : ∑ k, v k = 0) :
    orbitMat (G := G) v * (orbitMat (G := G) v)ᵀ =
      ((Fintype.card G : ℝ) / ((m : ℝ) - 1) * (v ⬝ᵥ v)) •
        ((1 : Matrix (Fin m) (Fin m) ℝ) -
          (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
  have hdot : ∑ k : Fin m, ‖v k‖ ^ 2 = v ⬝ᵥ v :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq,
    hdot] using gram_orbitMat_eq (G := G) (𝕜 := ℝ) hm hv_sum

/-- **Compatible SVD and exact singular values for two-transitive orbit matrices**
(`\label{lem:2_transitive_svd}`): for `2 ≤ m` and `v : Fin m → ℝ` nonzero with `∑ k, v k = 0`,
letting `C := orbitMat v` and `γ := √(|G| / (m - 1)) * ‖WithLp.toLp 2 v‖`, there exist
`U : Matrix (Fin m) (Fin (m - 1)) ℝ` and `V : Matrix G (Fin (m - 1)) ℝ` such that
`Uᵀ * U = 1`, `Vᵀ * V = 1`, `∀ k, ∑ i, U i k = 0`, `U * Uᵀ = 1 - m⁻¹ • allOnesMatrix`,
`C = γ • (U * Vᵀ)`, `0 < γ`, and all operator singular values of `C` equal `γ` for `i < m - 1`
and `0` for `m - 1 ≤ i`. -/
theorem exists_compatible_svd_two_transitive [DecidableEq G] (hm : 2 ≤ m) {v : Fin m → ℝ}
    (hv_ne : v ≠ 0) (hv_sum : ∑ k, v k = 0) :
    let C : Matrix (Fin m) G ℝ := orbitMat v
    let γ : ℝ := Real.sqrt ((Fintype.card G : ℝ) / ((m : ℝ) - 1)) * ‖WithLp.toLp 2 v‖
    0 < γ ∧
      ∃ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix G (Fin (m - 1)) ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        (∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0) ∧
        U * Uᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) -
          (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m) ∧
        C = γ • (U * Vᵀ) ∧
        (∀ i : ℕ, (Matrix.toEuclideanLin C).singularValues i = if i < m - 1 then γ else 0) := by
  intro C γ
  have hdiv := card_div_sub_one_pos (G := G) hm
  have hv_lp_ne : WithLp.toLp 2 v ≠ 0 :=
    fun h ↦ hv_ne (funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) h)
  have hγ_pos : 0 < γ := mul_pos (Real.sqrt_pos.mpr hdiv) (norm_pos_iff.mpr hv_lp_ne)
  have hv_dot : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hγ_sq : γ ^ 2 = (Fintype.card G : ℝ) / ((m : ℝ) - 1) * (v ⬝ᵥ v) := by
    dsimp [γ]; rw [mul_pow, Real.sq_sqrt hdiv.le, hv_dot]
  obtain ⟨U, hU_ortho, hU_sum, hUU⟩ := exists_zeroSum_orthonormal_cols (m := m) (by omega)
  have hUall := transpose_mul_allOnesMatrix_eq_zero_of_colSum U hU_sum
  have hallC : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℝ) * C = 0 := by
    ext i g; simp only [Matrix.mul_apply, Matrix.allOnesMatrix_apply, one_mul, C, orbitMat_apply,
      Matrix.zero_apply]
    simpa only [MulAction.toPerm_apply] using
      (Equiv.sum_comp (MulAction.toPerm g⁻¹) v).trans hv_sum
  let V : Matrix G (Fin (m - 1)) ℝ := γ⁻¹ • (Cᵀ * U)
  have hgram : C * Cᵀ = (γ ^ 2) • ((1 : Matrix (Fin m) (Fin m) ℝ) -
      (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
    rw [hγ_sq]; exact gram_orbitMat_real_eq hm hv_sum
  have hV_ortho : Vᵀ * V = 1 := by
    calc Vᵀ * V = (γ⁻¹ * γ⁻¹) • (Uᵀ * (C * Cᵀ) * U) := by
            simp only [V, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = 1 := by
            rw [hgram, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
              show γ⁻¹ * γ⁻¹ * γ ^ 2 = 1 by field_simp [hγ_pos.ne'], one_smul, Matrix.mul_sub,
              Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hU_ortho, hUall,
              Matrix.zero_mul, smul_zero, sub_zero]
  have hC_eq : C = γ • (U * Vᵀ) := by
    symm
    calc γ • (U * Vᵀ) = (γ * γ⁻¹) • ((U * Uᵀ) * C) := by
            simp only [V, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = C := by
            rw [mul_inv_cancel₀ hγ_pos.ne', one_smul, hUU, Matrix.sub_mul, Matrix.one_mul,
              Matrix.smul_mul, hallC, smul_zero, sub_zero]
  exact ⟨hγ_pos, U, V, hU_ortho, hV_ortho, hU_sum, hUU, hC_eq,
    singularValues_of_zeroSum_proj_gram (by omega) hγ_pos.le hU_ortho hU_sum hgram⟩

/-- Compatible `Matrix.CompactSVD` formulation of `exists_compatible_svd_two_transitive`
over `Fin (Fintype.card G)` via `Fintype.equivFin G`. -/
theorem exists_compatible_compactSVD_two_transitive (hm : 2 ≤ m) {v : Fin m → ℝ}
    (hv_ne : v ≠ 0) (hv_sum : ∑ k, v k = 0) :
    let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    let C : Matrix (Fin m) (Fin (Fintype.card G)) ℝ := (orbitMat (G := G) v).submatrix id e.symm
    let γ : ℝ := Real.sqrt ((Fintype.card G : ℝ) / ((m : ℝ) - 1)) * ‖WithLp.toLp 2 v‖
    ∃ D : Matrix.CompactSVD m (Fintype.card G) (m - 1),
      D.IsCompactSVD C ∧ D.s = (fun _ ↦ γ) ∧
      (∀ k : Fin (m - 1), ∑ i : Fin m, D.U i k = 0) ∧
      D.U * D.Uᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) -
        (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m) := by
  classical
  intro e C γ
  obtain ⟨hγ_pos, U, V, hU, hV, hU_sum, hUU, hC, _⟩ :=
    exists_compatible_svd_two_transitive (G := G) hm hv_ne hv_sum
  let D : Matrix.CompactSVD m (Fintype.card G) (m - 1) := ⟨U, fun _ ↦ γ, V.submatrix e.symm id⟩
  refine ⟨D, (Matrix.CompactSVD.isCompactSVD_iff D C).mpr ⟨hU, ?_, fun _ ↦ hγ_pos.le, ?_⟩, rfl,
    hU_sum, hUU⟩
  · ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, D]
    exact (Equiv.sum_comp e.symm fun g ↦ V g k₁ * V g k₂).trans <| by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hV k₁) k₂
  · ext i j; rw [Matrix.CompactSVD.eval_apply]
    simp only [C, Matrix.submatrix_apply, id_eq, congrFun (congrFun hC i) (e.symm j),
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, D]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

end TwoTransitiveSVD

/-! ### 2. Orbit Softmax Rigidity and Multi-Block SVD Isotropy -/

section OrbitSoftmax

private lemma softmax_perm_equivariant {G : Type*} {m : ℕ} [Group G] [MulAction G (Fin m)]
    (g : G) (z : Fin m → ℝ) (i : Fin m) :
    Finset.univ.softmax (fun k ↦ z (g⁻¹ • k)) i = Finset.univ.softmax z (g⁻¹ • i) := by
  simp only [Finset.softmax_apply]; congr 1
  exact Equiv.sum_comp (MulAction.toPerm g⁻¹) fun k ↦ Real.exp (z k)

private lemma permRep_mul_orbitMat_eq {G : Type*} {m : ℕ} [Group G] [Fintype G] [DecidableEq G]
    [MulAction G (Fin m)] {𝕜 : Type*} [Semiring 𝕜] (h : G) (w : Fin m → 𝕜) :
    (permRep h : Matrix (Fin m) (Fin m) 𝕜) * orbitMat (G := G) w =
      orbitMat (G := G) w * Matrix.of (fun g₁ g₂ : G ↦ if g₁ = h * g₂ then (1 : 𝕜) else 0) := by
  ext i g; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : (∑ j : Fin m, (permRep h : Matrix (Fin m) (Fin m) 𝕜) i j * orbitMat (G := G) w j g) =
      w ((h * g)⁻¹ • i) :=
    (Finset.sum_eq_single (h⁻¹ • i)
      (fun _ _ hj ↦ by
        simp [permRep_apply, show i ≠ h • _ from fun heq ↦ hj (by rw [heq, inv_smul_smul])])
      fun hmem ↦ absurd (Finset.mem_univ _) hmem).trans
      (by simp [permRep_apply, orbitMat_apply, mul_inv_rev, mul_smul])
  have hR : (∑ g₁ : G, orbitMat (G := G) w i g₁ * (if g₁ = h * g then (1 : 𝕜) else 0)) =
      w ((h * g)⁻¹ • i) :=
    (Finset.sum_eq_single (h * g) (fun _ _ hg₁ ↦ by simp [hg₁])
      fun hmem ↦ absurd (Finset.mem_univ _) hmem).trans (by simp [orbitMat_apply])
  exact hL.trans hR.symm

private lemma scalar_of_comm_subspace_rep {G : Type*} {m : ℕ} [Group G] [MulAction G (Fin m)]
    [MulAction.IsMultiplyPretransitive G (Fin m) 2] (hm : 2 ≤ m)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ} (hU : Uᵀ * U = 1)
    (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0)
    (sigmaMat : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)
    (hcomm : ∀ h : G, (Uᵀ * permRep h * U) * sigmaMat = sigmaMat * (Uᵀ * permRep h * U)) :
    ∃ s : ℝ, sigmaMat = s • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) := by
  have hUU := mul_transpose_eq_sub_inv_allOnesMatrix (by omega) hU hUsum
  have hallU := allOnesMatrix_mul_eq_zero_of_colSum U hUsum
  have hUall := transpose_mul_allOnesMatrix_eq_zero_of_colSum U hUsum
  have hUR (h : G) : U * (Uᵀ * permRep h * U) = permRep h * U := by
    rw [← Matrix.mul_assoc U (Uᵀ * permRep h) U, ← Matrix.mul_assoc U Uᵀ (permRep h), hUU,
      Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      allOnesMatrix_mul_permRep, hallU, smul_zero, sub_zero]
  have hRU (h : G) : (Uᵀ * permRep h * U) * Uᵀ = Uᵀ * permRep h := by
    rw [Matrix.mul_assoc (Uᵀ * permRep h) U Uᵀ, hUU, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_assoc, permRep_mul_allOnesMatrix, hUall, smul_zero, sub_zero]
  let T : Matrix (Fin m) (Fin m) ℝ := U * sigmaMat * Uᵀ
  have hTcomm (h : G) : (permRep h : Matrix (Fin m) (Fin m) ℝ) * T = T * permRep h := by
    dsimp only [T]
    rw [← Matrix.mul_assoc (permRep h) (U * sigmaMat) Uᵀ,
      ← Matrix.mul_assoc (permRep h) U sigmaMat, ← hUR h,
      Matrix.mul_assoc U (Uᵀ * permRep h * U) sigmaMat, hcomm h,
      ← Matrix.mul_assoc U sigmaMat (Uᵀ * permRep h * U),
      Matrix.mul_assoc (U * sigmaMat) (Uᵀ * permRep h * U) Uᵀ, hRU h,
      Matrix.mul_assoc (U * sigmaMat) Uᵀ (permRep h)]
  obtain ⟨a, b, hT, _⟩ := two_orbit_matrix_form (G := G) hm T hTcomm
  refine ⟨a - b, ?_⟩
  have hUTU : Uᵀ * T * U = sigmaMat := by
    simp only [T, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc sigmaMat Uᵀ U,
      Matrix.mul_one]
  rw [← hUTU, hT, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, hUall, Matrix.zero_mul, smul_zero,
    add_zero]

private lemma comm_of_orbit_softmax_factor {G : Type*} {m : ℕ} [Group G] [Finite G]
    [MulAction G (Fin m)] (hm : 2 ≤ m)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ} (hU : Uᵀ * U = 1)
    (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0)
    {V : Matrix G (Fin (m - 1)) ℝ} {γ : ℝ} (hγ : 0 < γ)
    {v : Fin m → ℝ} (hC : γ • (U * Vᵀ) = orbitMat (G := G) v)
    (σ : Fin (m - 1) → ℝ)
    (hα : ∃ α : Fin m → ℝ, ∀ i g,
      softmaxCols (U * Matrix.diagonal σ * Vᵀ) i g = α (g⁻¹ • i)) :
    ∀ h : G, ((Uᵀ * permRep h * U) * Matrix.diagonal σ -
        Matrix.diagonal σ * (Uᵀ * permRep h * U)) * Vᵀ = 0 := by
  classical
  have := Fintype.ofFinite G
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let Z : Matrix (Fin m) G ℝ := U * Matrix.diagonal σ * Vᵀ
  let Ξ : Matrix (Fin m) G ℝ := softmaxCols Z
  obtain ⟨α, hα⟩ := hα
  have hα_col1 : α = fun i ↦ Ξ i 1 := by
    ext i; simpa only [Ξ, Z, inv_one, one_smul] using (hα i 1).symm
  have hZ_sum (g : G) : ∑ i : Fin m, Z i g = 0 := by
    have hentry (i : Fin m) : Z i g = ∑ k : Fin (m - 1), U i k * (σ k * V g k) := by
      rw [show Z = U * (Matrix.diagonal σ * Vᵀ) from Matrix.mul_assoc _ _ _, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.diagonal_mul]
    simp_rw [hentry]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [← Finset.sum_mul, hUsum k, zero_mul]
  let zₑ : Fin m → ℝ := fun i ↦ Z i 1
  have hZ_orbit : Z = orbitMat zₑ := by
    have hcol (g : G) : ∃ c : ℝ, ∀ i : Fin m, Z i g = zₑ (g⁻¹ • i) + c := by
      have hs : Finset.univ.softmax (fun k ↦ Z k g) =
          Finset.univ.softmax (fun k ↦ zₑ (g⁻¹ • k)) := by
        ext i; change softmaxCols (U * Matrix.diagonal σ * Vᵀ) i g = _
        rw [hα i g, hα_col1, softmax_perm_equivariant g zₑ i]; rfl
      obtain ⟨c, hc⟩ := softmax_eq_softmax_iff.mp hs
      exact ⟨c, hc⟩
    ext i g; obtain ⟨c, hc⟩ := hcol g
    have hsum_c : (0 : ℝ) = (m : ℝ) * c := by
      have hz_sum : ∑ k : Fin m, zₑ (g⁻¹ • k) = 0 := by
        simpa only [MulAction.toPerm_apply] using
          (Equiv.sum_comp (MulAction.toPerm g⁻¹) zₑ).trans (hZ_sum 1)
      calc (0 : ℝ) = ∑ k : Fin m, (zₑ (g⁻¹ • k) + c) :=
              (hZ_sum g).symm.trans (Finset.sum_congr rfl fun k _ ↦ hc k)
        _ = (m : ℝ) * c := by
              rw [Finset.sum_add_distrib, hz_sum, zero_add, Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul]
    simpa [(mul_eq_zero.mp hsum_c.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))] using hc i
  intro h
  let Λ : Matrix G G ℝ := Matrix.of fun g₁ g₂ : G ↦ if g₁ = h * g₂ then 1 else 0
  have hpermC : permRep h * (γ • (U * Vᵀ)) = (γ • (U * Vᵀ)) * Λ :=
    hC ▸ permRep_mul_orbitMat_eq h v
  have hpermZ : permRep h * Z = Z * Λ := hZ_orbit ▸ permRep_mul_orbitMat_eq h zₑ
  have hRV : (Uᵀ * permRep h * U) * Vᵀ = Vᵀ * Λ := by
    have h1 := congrArg (Uᵀ * ·) hpermC
    simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
    apply smul_right_injective (Matrix (Fin (m - 1)) G ℝ) hγ.ne'
    calc γ • ((Uᵀ * permRep h * U) * Vᵀ) = γ • (Uᵀ * (permRep h * (U * Vᵀ))) := by
            simp only [Matrix.mul_assoc]
      _ = γ • (Uᵀ * (U * Vᵀ) * Λ) := by simpa only [Matrix.mul_assoc] using h1
      _ = γ • (Vᵀ * Λ) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have hRZ : (Uᵀ * permRep h * U) * Matrix.diagonal σ * Vᵀ = Matrix.diagonal σ * Vᵀ * Λ := by
    have h2 := congrArg (Uᵀ * ·) hpermZ
    calc (Uᵀ * permRep h * U) * Matrix.diagonal σ * Vᵀ = Uᵀ * (permRep h * Z) := by
            simp only [Z, Matrix.mul_assoc]
      _ = Matrix.diagonal σ * Vᵀ * Λ := by
            rw [h2]; simp only [Z, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  rw [Matrix.sub_mul, sub_eq_zero, hRZ, Matrix.mul_assoc (Matrix.diagonal σ) Vᵀ Λ, ← hRV]
  simp only [Matrix.mul_assoc]

/-- **Orbit structure of softmax columns for $2$-transitive actions**
(`\label{lem:orbit_S_softmax_2_transitive}`): given a compatible factorization
`orbitMat v = γ • (U * Vᵀ)` with `γ > 0`, `Uᵀ * U = 1`, `Vᵀ * V = 1`, and `∀ k, ∑ i, U i k = 0`,
the columns of `softmaxCols (U * Matrix.diagonal σ * Vᵀ)` form the $G$-orbit of a single vector
`y₀` if and only if `σ` is constant. -/
theorem orbit_softmax_iff_const {G : Type*} {m : ℕ} [Group G] [Fintype G] [MulAction G (Fin m)]
    [MulAction.IsMultiplyPretransitive G (Fin m) 2] (hm : 2 ≤ m)
    (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix G (Fin (m - 1)) ℝ)
    (γ : ℝ) (hγ : 0 < γ) (v : Fin m → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0)
    (hC : orbitMat (G := G) v = γ • (U * Vᵀ)) (σ : Fin (m - 1) → ℝ) :
    (∃ y₀ : Fin m → ℝ, ∀ i g,
      softmaxCols (U * Matrix.diagonal σ * Vᵀ) i g = y₀ (g⁻¹ • i)) ↔
      ∃ s : ℝ, σ = fun _ ↦ s := by
  refine ⟨fun hα ↦ ?_, ?_⟩
  · have hcomm_V := comm_of_orbit_softmax_factor hm hU hUsum hγ hC.symm σ hα
    have hcomm (h : G) :
        (Uᵀ * permRep h * U) * Matrix.diagonal σ = Matrix.diagonal σ * (Uᵀ * permRep h * U) := by
      simpa only [Matrix.mul_assoc, hV, Matrix.mul_one, Matrix.zero_mul, sub_eq_zero] using
        congrArg (· * V) (hcomm_V h)
    obtain ⟨s, hs⟩ := scalar_of_comm_subspace_rep hm hU hUsum (Matrix.diagonal σ) hcomm
    exact ⟨s, funext fun k ↦ by
      simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] using congrFun (congrFun hs k) k⟩
  · rintro ⟨s, rfl⟩
    let xZ : Fin m → ℝ := (s / γ) • v
    refine ⟨Finset.univ.softmax xZ, fun i g ↦ ?_⟩
    have hZ : U * Matrix.diagonal (fun _ ↦ s) * Vᵀ = orbitMat (G := G) xZ := by
      have hdiag : Matrix.diagonal (fun _ : Fin (m - 1) ↦ s) = s • 1 := by
        ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
      calc U * Matrix.diagonal (fun _ ↦ s) * Vᵀ = (s / γ) • (γ • (U * Vᵀ)) := by
              rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul,
                div_mul_cancel₀ s hγ.ne']
        _ = orbitMat (G := G) xZ := by rw [← hC]; ext a b; simp [xZ, orbitMat_apply]
    rw [softmaxCols_apply, hZ]
    simpa only [orbitMat_apply] using softmax_perm_equivariant g xZ i

/-- Nonnegative-singular-value version of `orbit_softmax_iff_const` matching
`\label{lem:orbit_S_softmax_2_transitive}`. -/
theorem orbit_softmax_iff_nonneg_const {G : Type*} {m : ℕ} [Group G] [Fintype G]
    [MulAction G (Fin m)] [MulAction.IsMultiplyPretransitive G (Fin m) 2] (hm : 2 ≤ m)
    (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix G (Fin (m - 1)) ℝ)
    (γ : ℝ) (hγ : 0 < γ) (v : Fin m → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0)
    (hC : orbitMat (G := G) v = γ • (U * Vᵀ)) {σ : Fin (m - 1) → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    (∃ y₀ : Fin m → ℝ, ∀ i g,
      softmaxCols (U * Matrix.diagonal σ * Vᵀ) i g = y₀ (g⁻¹ • i)) ↔
      ∃ s : ℝ, 0 ≤ s ∧ σ = fun _ ↦ s := by
  rw [orbit_softmax_iff_const hm U V γ hγ v hU hV hUsum hC σ]
  exact ⟨by rintro ⟨s, rfl⟩; exact ⟨s, hσ ⟨0, by omega⟩, rfl⟩, fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩

/-- **Multi-block SVD-isotropy lemma** (Step 5 of `\label{thm:2_transitive_multiblock}`):
for an active two-transitive block `Cᵢ = orbitMat vᵢ` (`vᵢ ≠ 0`, `∑ k, vᵢ k = 0`) factored as
`γ • (U * Vᵢᵀ)` with `Uᵀ * U = 1` and `∀ k, ∑ j, U j k = 0` (without requiring `Vᵢᵀ * Vᵢ = 1`),
if `softmaxCols (U * Matrix.diagonal sigmaWH * Vᵢᵀ)` has columns forming a single $G$-orbit
`g ↦ α (g⁻¹ • ·)`, then `sigmaWH` is a constant scalar multiple of `1`. -/
theorem eq_const_of_orbit_softmax_factor {G : Type*} {m : ℕ} [Group G] [Finite G]
    [MulAction G (Fin m)] [MulAction.IsMultiplyPretransitive G (Fin m) 2] (hm : 2 ≤ m)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ} (hU : Uᵀ * U = 1)
    (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0)
    {Vᵢ : Matrix G (Fin (m - 1)) ℝ} {γ : ℝ} (hγ : 0 < γ)
    {vᵢ : Fin m → ℝ} (hv_ne : vᵢ ≠ 0) (hv_sum : ∑ k, vᵢ k = 0)
    (hC : γ • (U * Vᵢᵀ) = orbitMat (G := G) vᵢ)
    (sigmaWH : Fin (m - 1) → ℝ)
    (hα : ∃ α : Fin m → ℝ, ∀ i g,
      softmaxCols (U * Matrix.diagonal sigmaWH * Vᵢᵀ) i g = α (g⁻¹ • i)) :
    ∃ k₀ : ℝ, sigmaWH = fun _ ↦ k₀ := by
  have := Fintype.ofFinite G
  let Cᵢ : Matrix (Fin m) G ℝ := orbitMat vᵢ
  have hViT : Vᵢᵀ = γ⁻¹ • (Uᵀ * Cᵢ) := by
    calc Vᵢᵀ = γ⁻¹ • (Uᵀ * (γ • (U * Vᵢᵀ))) := by
            rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, ← Matrix.mul_assoc,
              hU, Matrix.one_mul]
      _ = γ⁻¹ • (Uᵀ * Cᵢ) := by rw [hC]
  have hUall := transpose_mul_allOnesMatrix_eq_zero_of_colSum U hUsum
  let lamᵢ : ℝ := (Fintype.card G : ℝ) / ((m : ℝ) - 1) * (vᵢ ⬝ᵥ vᵢ)
  have hv_dot_pos : 0 < vᵢ ⬝ᵥ vᵢ := by
    obtain ⟨k, hk⟩ : ∃ k : Fin m, vᵢ k ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hv_ne (funext hnone)
    exact lt_of_lt_of_le (mul_self_pos.mpr hk)
      (Finset.single_le_sum (f := fun j ↦ vᵢ j * vᵢ j) (fun _ _ ↦ mul_self_nonneg _)
        (Finset.mem_univ k))
  have hlamᵢ_pos : 0 < lamᵢ := mul_pos (card_div_sub_one_pos (G := G) hm) hv_dot_pos
  have hgram : Cᵢ * Cᵢᵀ = lamᵢ • ((1 : Matrix (Fin m) (Fin m) ℝ) -
      (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := gram_orbitMat_real_eq hm hv_sum
  have hVV : Vᵢᵀ * Vᵢ = (lamᵢ / γ ^ 2) • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) := by
    have hVi : Vᵢ = γ⁻¹ • (Cᵢᵀ * U) := by
      simpa only [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_mul] using
        congrArg Matrix.transpose hViT
    calc Vᵢᵀ * Vᵢ = (γ⁻¹ * γ⁻¹) • (Uᵀ * (Cᵢ * Cᵢᵀ) * U) := by
            nth_rw 1 [hViT]; rw [hVi]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = (lamᵢ / γ ^ 2) • 1 := by
            rw [hgram, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
              show γ⁻¹ * γ⁻¹ * lamᵢ = lamᵢ / γ ^ 2 from by ring, Matrix.mul_sub,
              Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hU, hUall,
              Matrix.zero_mul, smul_zero, sub_zero]
  have hscale_ne : lamᵢ / γ ^ 2 ≠ 0 := (div_pos hlamᵢ_pos (pow_pos hγ 2)).ne'
  have hcomm_V := comm_of_orbit_softmax_factor hm hU hUsum hγ hC sigmaWH hα
  have hcomm (h : G) :
      (Uᵀ * permRep h * U) * Matrix.diagonal sigmaWH =
        Matrix.diagonal sigmaWH * (Uᵀ * permRep h * U) := by
    have hmul := congrArg (· * Vᵢ) (hcomm_V h)
    rw [Matrix.mul_assoc, hVV, Matrix.mul_smul, Matrix.mul_one, Matrix.zero_mul,
      smul_eq_zero] at hmul
    exact sub_eq_zero.mp (hmul.resolve_left hscale_ne)
  obtain ⟨k₀, hk₀⟩ := scalar_of_comm_subspace_rep hm hU hUsum (Matrix.diagonal sigmaWH) hcomm
  exact ⟨k₀, funext fun k ↦ by
    simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] using congrFun (congrFun hk₀ k) k⟩

/-- Nonnegative singular-value corollary of `eq_const_of_orbit_softmax_factor` for Step 5 of
`\label{thm:2_transitive_multiblock}`. -/
theorem eq_nonneg_const_of_orbit_softmax_factor {G : Type*} {m : ℕ} [Group G] [Finite G]
    [MulAction G (Fin m)] [MulAction.IsMultiplyPretransitive G (Fin m) 2] (hm : 2 ≤ m)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ} (hU : Uᵀ * U = 1)
    (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0)
    {Vᵢ : Matrix G (Fin (m - 1)) ℝ} {γ : ℝ} (hγ : 0 < γ)
    {vᵢ : Fin m → ℝ} (hv_ne : vᵢ ≠ 0) (hv_sum : ∑ k, vᵢ k = 0)
    (hC : γ • (U * Vᵢᵀ) = orbitMat (G := G) vᵢ)
    {sigmaWH : Fin (m - 1) → ℝ} (hSigma : ∀ i, 0 ≤ sigmaWH i)
    (hα : ∃ α : Fin m → ℝ, ∀ i g,
      softmaxCols (U * Matrix.diagonal sigmaWH * Vᵢᵀ) i g = α (g⁻¹ • i)) :
    ∃ k₀ : ℝ, 0 ≤ k₀ ∧ sigmaWH = fun _ ↦ k₀ := by
  obtain ⟨k₀, rfl⟩ := eq_const_of_orbit_softmax_factor hm hU hUsum hγ hv_ne hv_sum hC sigmaWH hα
  exact ⟨k₀, hSigma ⟨0, by omega⟩, rfl⟩

end OrbitSoftmax

/-! ### 3. Concrete Non-Vacuity Witness (`Equiv.Perm (Fin 3)`) -/

section Witness

/-- Concrete non-vacuity witness for the two-transitive SVD and softmax rigidity hypotheses on
`Equiv.Perm (Fin 3)` acting on `Fin 3` with `v = ![1, -1, 0]`. -/
theorem twoTransitive_perm_fin3_witness :
    let v : Fin 3 → ℝ := ![1, -1, 0]
    let C : Matrix (Fin 3) (Equiv.Perm (Fin 3)) ℝ := orbitMat v
    let γ : ℝ := Real.sqrt ((Fintype.card (Equiv.Perm (Fin 3)) : ℝ) / ((3 : ℝ) - 1)) *
      ‖WithLp.toLp 2 v‖
    0 < γ ∧
      ∃ (U : Matrix (Fin 3) (Fin 2) ℝ) (V : Matrix (Equiv.Perm (Fin 3)) (Fin 2) ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ k : Fin 2, ∑ i : Fin 3, U i k = 0) ∧
        C = γ • (U * Vᵀ) ∧
        ∀ σ : Fin 2 → ℝ,
          (∃ y₀ : Fin 3 → ℝ, ∀ i g,
            softmaxCols (U * Matrix.diagonal σ * Vᵀ) i g = y₀ (g⁻¹ • i)) ↔
            ∃ s : ℝ, σ = fun _ ↦ s := by
  have : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 3)) (Fin 3) 2 :=
    Equiv.Perm.isMultiplyPretransitive (Fin 3) 2
  let v : Fin 3 → ℝ := ![1, -1, 0]
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0
  have hv_sum : ∑ k : Fin 3, v k = 0 := by simp [v, Fin.sum_univ_three]
  obtain ⟨hγ, U, V, hU, hV, hUsum, _, hC, _⟩ :=
    exists_compatible_svd_two_transitive (G := Equiv.Perm (Fin 3)) (m := 3) (by omega)
      hv_ne hv_sum
  exact ⟨hγ, U, V, hU, hV, hUsum, hC, fun σ ↦
    orbit_softmax_iff_const (G := Equiv.Perm (Fin 3)) (m := 3) (by omega)
      U V _ hγ v hU hV hUsum hC σ⟩

end Witness

end Papers.arxiv_2605_12756
