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

public import Papers.arxiv_2605_12756.CyclicSymmetry
public import Papers.arxiv_2605_12756.BoundaryCounterexample
public import Papers.arxiv_2605_12756.MultiBlockTwoTransitive
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Optimal Embeddings for Single-Block Two-Transitive and Symmetric Groups, and Projection Operators

Formalizes the single-block symmetry transfer theory and unifying projection diagram of
`arXiv:2605.12756v1` under standard Lean axioms:

1. **Empirical next-token loss aggregation**: `empiricalDist`, `isSimplexWeightOn_empiricalDist`,
   and `sum_crossEntropyLoss_oneHot_eq_mul_empiricalDist` (`main.tex:189-210`).
2. **Complex singular values of two-transitive orbit matrices**:
   `singularValues_orbitMat_complex` (`\label{lem:2_transitive_svd}`, `main.tex:1987-1991`).
3. **Single-block closed optimality system and sharp non-realizability equivalence**:
   `gammaSingle`, `IsSingleAlphaSystemSol`, `isSingleAlphaSystemSol_iff_isAlphaSystemSol`,
   `isNonRealizable_iff_exists_isAlphaSystemSol`, and
   `isNonRealizable_iff_exists_isSingleAlphaSystemSol`.
4. **Single-block headline theorems**:
   - Theorem 4 (`\label{thm:2_transitive_optimal_embeddings}`):
     `optimal_embeddings_two_transitive`.
   - Theorem 2 (`\label{thm:single_block_perm}`): `optimal_embeddings_symmetric`.
   - Theorem 3 (`\label{thm:embedding_products_structure}`):
     `embedding_products_structure_symmetric`.
   - Single-block threshold counterexample (`single_block_boundary_counterexample_fin2`).
5. **Unifying projection operators (Figure 1, `main.tex:76-130`)**:
   `projOperatorW`, `projectedW`, `projectedH`, `projectedW_eq_sqrt_mul_transpose`,
   `projected_symmetry_cyclic`, and `projected_symmetry_two_transitive`.
6. **Idealized `6 × 6` primary-color mix context Gram (`main.tex:1192-1205`) and witnesses**:
   `colorMixEnum`, `colorMixGramPattern`, and `colorMix_symmetric_fin3_gram_and_witness`.

## Source correspondence

From `main.tex` (`arXiv:2605.12756v1`):
- Figure 1 (`main.tex:76-130`): `projOperatorW`, `projectedW`, `projectedH`,
  `projected_symmetry_cyclic`, `projected_symmetry_two_transitive`.
- Preliminaries (`main.tex:189-210`): `empiricalDist`,
  `sum_crossEntropyLoss_oneHot_eq_mul_empiricalDist`.
- `\label{thm:single_block_perm}`: `optimal_embeddings_symmetric`.
- `\label{thm:embedding_products_structure}`: `embedding_products_structure_symmetric`.
- `\label{thm:2_transitive_optimal_embeddings}`: `optimal_embeddings_two_transitive`.
- Section 5.2 (`main.tex:1192-1205`): `colorMixGramPattern`,
  `colorMix_symmetric_fin3_gram_and_witness`.
- `\label{lem:2_transitive_svd}`: `singularValues_orbitMat_complex`.

## Formalization notes

In Theorems 2, 3, and 4, assuming `IsNonRealizable` excludes exact realization at the threshold
$\sqrt{E_W E_H} = \|Z_0\|_*$ when all $y_i > 0$, and is proved both necessary and sufficient for
`IsSingleAlphaSystemSol` to admit a solution (`isNonRealizable_iff_exists_isSingleAlphaSystemSol`,
`single_block_boundary_counterexample_fin2`). See `Papers/arxiv-2605.12756/README.md`.
-/

public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius MatrixOrder

/-! ### 1. Empirical Next-Token Distribution and Loss Aggregation (`main.tex:189-210`) -/

section EmpiricalAggregation

/-- Empirical next-token distribution `(1 / N) ∑_{r} e_{obs r}` of a sample `obs : Fin N → Fin m`
at a fixed context (`main.tex:189-210`). -/
noncomputable def empiricalDist {m N : ℕ} (obs : Fin N → Fin m) : Fin m → ℝ :=
  fun i ↦ (N : ℝ)⁻¹ * ∑ r : Fin N, if obs r = i then (1 : ℝ) else 0

theorem empiricalDist_def {m N : ℕ} (obs : Fin N → Fin m) :
    empiricalDist obs = fun i ↦ (N : ℝ)⁻¹ * ∑ r : Fin N, if obs r = i then (1 : ℝ) else 0 := by
  rfl

@[simp, grind =]
theorem empiricalDist_apply {m N : ℕ} (obs : Fin N → Fin m) (i : Fin m) :
    empiricalDist obs i = (N : ℝ)⁻¹ * ∑ r : Fin N, if obs r = i then (1 : ℝ) else 0 := by
  rfl

/-- For `0 < N`, `empiricalDist obs` is a probability distribution on `Fin m`. -/
theorem isSimplexWeightOn_empiricalDist {m N : ℕ} (hN : 0 < N) (obs : Fin N → Fin m) :
    Finset.univ.IsSimplexWeightOn (empiricalDist obs) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun i _ ↦ mul_nonneg (inv_nonneg.mpr hN_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), ?_⟩
  simp_rw [empiricalDist_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow (r : Fin N) : (∑ i : Fin m, if obs r = i then (1 : ℝ) else 0) = 1 := by
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hN_pos.ne'

/-- Aggregating one-hot cross-entropy losses over `obs : Fin N → Fin m` (`0 < N`) equals `N` times
the cross-entropy loss against `empiricalDist obs` (`main.tex:189-210`). -/
theorem sum_crossEntropyLoss_oneHot_eq_mul_empiricalDist {m N : ℕ} (hN : 0 < N)
    (obs : Fin N → Fin m) (q : Fin m → ℝ) :
    ∑ r : Fin N, crossEntropyLoss q (Pi.single (obs r) (1 : ℝ)) =
      (N : ℝ) * crossEntropyLoss q (empiricalDist obs) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [crossEntropyLoss_def, empiricalDist_apply]
  have hone (r : Fin N) :
      -(∑ i : Fin m, (Pi.single (obs r) (1 : ℝ) : Fin m → ℝ) i * Real.log (q i)) =
        -(∑ i : Fin m, (if obs r = i then (1 : ℝ) else 0) * Real.log (q i)) := by
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i = obs r
    · subst h; simp
    · simp [Ne.symm h]
  simp_rw [hone]
  rw [Finset.sum_neg_distrib, mul_neg, neg_inj, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc, mul_inv_cancel_left₀ hN_ne]

end EmpiricalAggregation

/-! ### 2. Complex Singular Values of Two-Transitive Orbit Matrices -/

section ComplexOrbitSingularValues

/-- **Operator singular values of complex two-transitive orbit matrices**
(`\label{lem:2_transitive_svd}`, `main.tex:1987-1991`): for `2 ≤ m` and `v : Fin m → ℂ` with
`∑ k, v k = 0`, the singular values of `orbitMat v` equal
`√((|G| / (m - 1)) * ∑ k, ‖v k‖ ^ 2)` for `i < m - 1` and `0` for `m - 1 ≤ i`. -/
theorem singularValues_orbitMat_complex {G : Type*} {m : ℕ} [Group G] [Fintype G] [DecidableEq G]
    [MulAction G (Fin m)] [MulAction.IsMultiplyPretransitive G (Fin m) 2] (hm : 2 ≤ m)
    {v : Fin m → ℂ} (hv_sum : ∑ k : Fin m, v k = 0) :
    let γ : ℝ := Real.sqrt ((Fintype.card G : ℝ) / ((m : ℝ) - 1) * ∑ k : Fin m, ‖v k‖ ^ 2)
    ∀ i : ℕ, (Matrix.toEuclideanLin (orbitMat (G := G) v)).singularValues i =
      if i < m - 1 then γ else 0 := by
  intro γ
  let C : Matrix (Fin m) G ℂ := orbitMat (G := G) v
  have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ_sq : γ ^ 2 = (Fintype.card G : ℝ) / ((m : ℝ) - 1) * ∑ k : Fin m, ‖v k‖ ^ 2 :=
    Real.sq_sqrt (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hm1_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hgram : C * Cᴴ = ((γ ^ 2 : ℝ) : ℂ) • ((1 : Matrix (Fin m) (Fin m) ℂ) -
      ((m : ℝ)⁻¹ : ℂ) • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
    rw [hγ_sq]; exact gram_orbitMat_eq (G := G) hm hv_sum
  obtain ⟨U, hU, hUsum, _⟩ := exists_zeroSum_orthonormal_cols (m := m) (by omega : 1 ≤ m)
  let eℝ := zeroSumExtendedBasis (by omega : 1 ≤ m) hU hUsum
  let fam : Fin m → EuclideanSpace ℂ (Fin m) := fun i ↦ WithLp.toLp 2 fun r ↦ (eℝ i r : ℂ)
  have hfam_ortho : Orthonormal ℂ fam := by
    rw [orthonormal_iff_ite]
    intro i j
    have hreal := orthonormal_iff_ite.mp eℝ.orthonormal i j
    simp only [fam, PiLp.inner_apply, RCLike.inner_apply, Complex.conj_ofReal]
    rw [show (∑ x : Fin m, (eℝ j x : ℂ) * (eℝ i x : ℂ)) =
        ((∑ x : Fin m, eℝ j x * eℝ i x : ℝ) : ℂ) by push_cast; rfl]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hreal
    rw [hreal]; split_ifs <;> simp
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let e : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)) :=
    (basisOfOrthonormalOfCardEqFinrank hfam_ortho hcard.symm).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hfam_ortho)
  have he_eq (i : Fin m) : e i = fam i := by
    simp [e, coe_basisOfOrthonormalOfCardEqFinrank]
  let μ : Fin m → ℝ := fun i ↦ if i.1 < m - 1 then γ ^ 2 else 0
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    dsimp only [μ]; by_cases hi : i.1 < m - 1 <;> by_cases hj : j.1 < m - 1
    · simp [hi, hj]
    · simp [hi, hj, sq_nonneg γ]
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
    · simp [hi, hj]
  have heig (i : Fin m) :
      (LinearMap.adjoint (Matrix.toEuclideanLin Cᴴ) ∘ₗ Matrix.toEuclideanLin Cᴴ) (e i) =
        (μ i : ℂ) • e i := by
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_conjTranspose, show Matrix.toEuclideanLin C
        (Matrix.toEuclideanLin Cᴴ (e i)) = Matrix.toEuclideanLin (C * Cᴴ) (e i) by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]]
    have hCC : (C * Cᴴ) *ᵥ (e i).ofLp = (μ i : ℂ) • (e i).ofLp := by
      rw [hgram, he_eq]; by_cases hi : i.1 < m - 1
      · have hsum_ei : ∑ s : Fin m, (fam i).ofLp s = 0 := by
          simp only [fam, eℝ, zeroSumExtendedBasis_apply, hi, ↓reduceDIte]
          exact_mod_cast hUsum ⟨i.1, hi⟩
        have hall_ei : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℂ) *ᵥ
            (fam i).ofLp = 0 := by ext s; simp [Matrix.mulVec, dotProduct, hsum_ei]
        simp [μ, hi, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hall_ei]
      · have hei_const : (fam i).ofLp = ((Real.sqrt m)⁻¹ : ℂ) • fun _ ↦ (1 : ℂ) := by
          ext s; simp [fam, eℝ, zeroSumExtendedBasis_apply, hi]
        have hall_one : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℂ) *ᵥ
            (fun _ ↦ (1 : ℂ)) = fun _ ↦ (m : ℂ) := by ext s; simp [Matrix.mulVec, dotProduct]
        simp only [μ, hi, ↓reduceIte, Complex.ofReal_zero, zero_smul]
        rw [hei_const, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.sub_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec, hall_one]
        ext s; simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
          Complex.ofReal_natCast, inv_mul_cancel₀ hmC_ne, sub_self, mul_zero]
    ext r
    simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hCC r
  have hadj : (Matrix.toEuclideanLin C).singularValues =
      (Matrix.toEuclideanLin Cᴴ).singularValues := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  intro i; rw [hadj]
  by_cases him : i < m
  · have hsq := (Matrix.toEuclideanLin Cᴴ).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e hμ_anti heig ⟨i, him⟩
    have hnn := (Matrix.toEuclideanLin Cᴴ).singularValues_nonneg i
    simp only [μ] at hsq
    by_cases hi : i < m - 1
    · simp only [hi, ↓reduceIte] at hsq ⊢; rwa [← sq_eq_sq₀ hnn hγ_nn]
    · simp only [hi, ↓reduceIte] at hsq ⊢; exact sq_eq_zero_iff.mp hsq
  · simp only [show ¬ i < m - 1 by omega, ↓reduceIte]
    exact (Matrix.toEuclideanLin Cᴴ).singularValues_of_finrank_le
      (by rw [finrank_euclideanSpace_fin]; omega)

end ComplexOrbitSingularValues

/-! ### 3. Single-Block Alpha System & Sharp Non-Realizability Equivalence -/

section SingleAlphaAndSharpness

private lemma hm1_pos_of_two_le' {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < (m : ℝ) - 1 := by
  linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]

/-- Single-block weighted Euclidean distance functional
`gammaSingle w y α = √(w / (m - 1)) * ‖WithLp.toLp 2 (α - y)‖`
(`main.tex:484`, `main.tex:1004`). -/
noncomputable def gammaSingle {m : ℕ} (w : ℝ) (y α : Fin m → ℝ) : ℝ :=
  Real.sqrt (w / ((m : ℝ) - 1)) * ‖WithLp.toLp 2 (α - y)‖

theorem gammaSingle_def {m : ℕ} (w : ℝ) (y α : Fin m → ℝ) :
    gammaSingle w y α = Real.sqrt (w / ((m : ℝ) - 1)) * ‖WithLp.toLp 2 (α - y)‖ := by rfl

/-- Single-block closed first-order optimality system for `α : Fin m → ℝ`
(`\label{eq:alpha_eq1}`–`\label{eq:alpha_eq2}`, `\label{eq:alpha_system_2trans}`):
`(∀ i, 0 < α i) ∧ ∑ i, α i = 1` and
`k * (α i - y i) + log (α i) = m⁻¹ * ∑ r, log (α r)` with
`k = √(E_W * E_H / (w * (m - 1) * ∑ i, (α i - y i) ^ 2))`. -/
def IsSingleAlphaSystemSol {m : ℕ} (E_W E_H w : ℝ) (y α : Fin m → ℝ) : Prop :=
  ((∀ i : Fin m, 0 < α i) ∧ ∑ i : Fin m, α i = 1) ∧
    let k := Real.sqrt (E_W * E_H / (w * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2))
    ∀ i : Fin m, k * (α i - y i) + Real.log (α i) = (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α r)

theorem isSingleAlphaSystemSol_def {m : ℕ} (E_W E_H w : ℝ) (y α : Fin m → ℝ) :
    IsSingleAlphaSystemSol E_W E_H w y α =
      (((∀ i : Fin m, 0 < α i) ∧ ∑ i : Fin m, α i = 1) ∧
        let k := Real.sqrt (E_W * E_H / (w * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2))
        ∀ i : Fin m, k * (α i - y i) + Real.log (α i) =
          (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α r)) := by rfl

@[simp, grind =]
theorem isSingleAlphaSystemSol_iff {m : ℕ} {E_W E_H w : ℝ} {y α : Fin m → ℝ} :
    IsSingleAlphaSystemSol E_W E_H w y α ↔
      ((∀ i : Fin m, 0 < α i) ∧ ∑ i : Fin m, α i = 1) ∧
        let k := Real.sqrt (E_W * E_H / (w * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2))
        ∀ i : Fin m, k * (α i - y i) + Real.log (α i) =
          (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α r) := by rfl

/-- Agreement between `gammaSingle` and the 1-block specialization of `gammaMulti` (`2 ≤ m`,
`0 ≤ w`). -/
theorem gammaSingle_eq_gammaMulti_one {m : ℕ} (hm : 2 ≤ m) {w : ℝ} (hw : 0 ≤ w)
    (y α : Fin m → ℝ) :
    gammaSingle w y α = gammaMulti (fun _ : Fin 1 ↦ w) (fun _ ↦ y) (fun _ ↦ α) := by
  have hm1_pos := hm1_pos_of_two_le' hm
  have hnorm_sq : ‖WithLp.toLp 2 (α - y)‖ ^ 2 = ∑ i : Fin m, (α i - y i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hnorm : ‖WithLp.toLp 2 (α - y)‖ = Real.sqrt (∑ i : Fin m, (α i - y i) ^ 2) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [gammaSingle_def, gammaMulti_def, Fin.sum_univ_one, hnorm,
    ← Real.sqrt_mul (div_nonneg hw hm1_pos.le), div_mul_eq_mul_div]

/-- Equivalence of the two formulas for `k` in Theorems 2 and 4 (`main.tex:480, 485, 1000, 1004`).
-/
theorem k_formula_eq_div_gammaSingle {m : ℕ} (hm : 2 ≤ m) {E_W E_H w : ℝ}
    (hE : 0 ≤ E_W * E_H) (hw : 0 ≤ w) (y α : Fin m → ℝ) :
    Real.sqrt (E_W * E_H / (w * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2)) =
      Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * gammaSingle w y α) := by
  have hm1_pos := hm1_pos_of_two_le' hm
  rw [gammaSingle_eq_gammaMulti_one hm hw, gammaMulti_def, Fin.sum_univ_one]
  set S : ℝ := w * ∑ i : Fin m, (α i - y i) ^ 2
  have hS : 0 ≤ S := mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hden : ((m : ℝ) - 1) * Real.sqrt (S / ((m : ℝ) - 1)) = Real.sqrt (((m : ℝ) - 1) * S) := by
    calc ((m : ℝ) - 1) * Real.sqrt (S / ((m : ℝ) - 1))
        = Real.sqrt (((m : ℝ) - 1) ^ 2) * Real.sqrt (S / ((m : ℝ) - 1)) := by
          rw [Real.sqrt_sq hm1_pos.le]
      _ = Real.sqrt (((m : ℝ) - 1) ^ 2 * (S / ((m : ℝ) - 1))) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt (((m : ℝ) - 1) * S) := by
          congr 1; field_simp [hm1_pos.ne']
  rw [hden, ← Real.sqrt_div hE, show w * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2 =
    ((m : ℝ) - 1) * S by dsimp only [S]; ring]

/-- Equivalence between `IsSingleAlphaSystemSol` and `IsAlphaSystemSol` on `Fin 1`. -/
theorem isSingleAlphaSystemSol_iff_isAlphaSystemSol {m : ℕ} (hm : 2 ≤ m) {E_W E_H w : ℝ}
    (hE : 0 ≤ E_W * E_H) (hw : 0 ≤ w) (y α : Fin m → ℝ) :
    IsSingleAlphaSystemSol E_W E_H w y α ↔
      IsAlphaSystemSol E_W E_H (fun _ : Fin 1 ↦ w) (fun _ ↦ y) (fun _ ↦ α) := by
  rw [isSingleAlphaSystemSol_iff, isAlphaSystemSol_iff, k_formula_eq_div_gammaSingle hm hE hw,
    gammaSingle_eq_gammaMulti_one hm hw]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, fun _ i ↦ h2 i⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1 0, fun i ↦ h2 0 i⟩⟩

/-- **Sharp equivalence between `IsNonRealizable` and solvability of `IsAlphaSystemSol`**:
for multi-block 2-transitive orbit targets with at least one nonuniform block (`m ≤ d`, `0 < E_W`,
`0 < E_H`), `IsNonRealizable` holds if and only if `IsAlphaSystemSol` admits a solution. -/
theorem isNonRealizable_iff_exists_isAlphaSystemSol {nBlk m d : ℕ}
    (G : Fin nBlk → Type*) [∀ b, Group (G b)] [∀ b, Fintype (G b)]
    [∀ b, MulAction (G b) (Fin m)] [∀ b, MulAction.IsMultiplyPretransitive (G b) (Fin m) 2]
    (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b)
    {y : Fin nBlk → Fin m → ℝ} (hy_simp : ∀ b, Finset.univ.IsSimplexWeightOn (y b))
    (hy_nonunif : ∃ b, IsNonuniformDist (y b)) (hmd : m ≤ d) {E_W E_H : ℝ}
    (hEW : 0 < E_W) (hEH : 0 < E_H) :
    IsNonRealizable (multiBlockOrbitMatrixFin G enum y) E_W E_H d ↔
      ∃ α : Fin nBlk → Fin m → ℝ,
        IsAlphaSystemSol E_W E_H (fun b ↦ (Fintype.card (G b) : ℝ)) y α := by
  obtain ⟨b₀, hb₀⟩ := hy_nonunif
  have hm : 2 ≤ m := two_le_of_isNonuniformDist hb₀
  let w : Fin nBlk → ℝ := fun b ↦ (Fintype.card (G b) : ℝ)
  have hw : ∀ b, 0 < w b := fun b ↦
    Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_card_of_two_pretransitive hm))
  refine ⟨fun hnr ↦ ?_, fun ⟨α, hsol⟩ ↦ ?_⟩
  · obtain ⟨αStar, ⟨hsol, _⟩, _⟩ :=
      exists_unique_isAlphaSystemSol_of_isNonRealizable G enum b₀.pos hm hmd hEW hEH hy_simp hnr
    exact ⟨αStar, hsol⟩
  · rw [isNonRealizable_iff]
    rintro ⟨W, H, hfeas, hsm⟩
    let Y := multiBlockOrbitMatrixFin G enum y
    have hy_mem : y ∈ simplexProd nBlk m := mem_simplexProd_of_isSimplexWeightOn hy_simp
    have hobj_y : layerPeeledObj Y W H = phiMulti E_W E_H w y y := by
      have heq := (layerPeeledObj_eq_trace_sub_entropy_iff G enum hy_simp hy_mem W H).mpr hsm
      rw [heq, sub_self, transpose_zero, Matrix.zero_mul, trace_zero, phiMulti_def,
        show gammaMulti w y y = 0 by simp [gammaMulti_def], mul_zero]
    have hmax_y : IsMaxOn (phiMulti E_W E_H w y) (simplexProd nBlk m) y := fun β hβ ↦
      (phiMulti_le_layerPeeledObj G enum hm hy_simp hβ hfeas).trans_eq hobj_y
    have hα_mem : α ∈ simplexProd nBlk m :=
      mem_simplexProd_iff.mpr fun b ↦ ⟨fun i ↦ ((hsol.1 b).1 i).le, (hsol.1 b).2⟩
    have hmax_α := isMaxOn_of_isAlphaSystemSol hm E_W E_H hw hsol
    obtain ⟨_, _, huniq⟩ := exists_unique_isMaxOn_phiMulti (by omega : 0 < m) E_W E_H hw y
    have hα_eq_y : α = y := (huniq α ⟨hα_mem, hmax_α⟩).trans (huniq y ⟨hy_mem, hmax_y⟩).symm
    exact (ne_of_isNonuniformDist_of_isAlphaSystemSol hsol hb₀).2 hα_eq_y

end SingleAlphaAndSharpness

/-! ### 4. Column Reindexing Bridge and Single-Block Theorems 2, 3, and 4 -/

section SingleBlockTwoTransitive

private lemma frobenius_sq_submatrix_col_equiv {d n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (H : Matrix (Fin d) (Fin n₂) ℝ) : ‖H.submatrix id e‖ ^ 2 = ‖H‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  exact Finset.sum_congr rfl fun a _ ↦ e.sum_comp fun j ↦ H a j ^ 2

private lemma isFeasiblePair_submatrix_col_equiv {m d n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    {E_W E_H : ℝ} (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n₂) ℝ) :
    IsFeasiblePair E_W E_H W (H.submatrix id e) ↔ IsFeasiblePair E_W E_H W H := by
  rw [isFeasiblePair_iff, isFeasiblePair_iff, frobenius_sq_submatrix_col_equiv]

private lemma mul_submatrix_col {m d n₁ n₂ : ℕ} (e : Fin n₁ → Fin n₂)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n₂) ℝ) :
    W * H.submatrix id e = (W * H).submatrix id e := by
  ext i j; simp [Matrix.mul_apply]

private lemma softmaxCols_submatrix_col {m n₁ n₂ : ℕ} (e : Fin n₁ → Fin n₂)
    (Z : Matrix (Fin m) (Fin n₂) ℝ) :
    softmaxCols (Z.submatrix id e) = (softmaxCols Z).submatrix id e := by
  ext i j; simp [softmaxCols_apply]

private lemma layerPeeledObj_submatrix_col_equiv {m d n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (Y : Matrix (Fin m) (Fin n₂) ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n₂) ℝ) :
    layerPeeledObj (Y.submatrix id e) W (H.submatrix id e) = layerPeeledObj Y W H := by
  rw [layerPeeledObj_def, layerPeeledObj_def, mul_submatrix_col, softmaxCols_submatrix_col]
  exact e.sum_comp fun j ↦ crossEntropyLoss (fun i ↦ softmaxCols (W * H) i j) (fun i ↦ Y i j)

private lemma isGlobalMinimizer_submatrix_col_equiv {m d n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (Y : Matrix (Fin m) (Fin n₂) ℝ) {E_W E_H : ℝ}
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n₁) ℝ) :
    IsGlobalMinimizer (Y.submatrix id e) E_W E_H W H ↔
      IsGlobalMinimizer Y E_W E_H W (H.submatrix id e.symm) := by
  have hH : (H.submatrix id e.symm).submatrix id e = H := by ext i j; simp
  have hobj_W : layerPeeledObj (Y.submatrix id e) W H =
      layerPeeledObj Y W (H.submatrix id e.symm) := by
    have h := layerPeeledObj_submatrix_col_equiv e Y W (H.submatrix id e.symm)
    rwa [hH] at h
  rw [isGlobalMinimizer_iff, isGlobalMinimizer_iff,
    ← isFeasiblePair_submatrix_col_equiv e W (H.submatrix id e.symm), hH]
  refine and_congr_right fun _ ↦ ⟨fun h W' H' h' ↦ ?_, fun h W' H' h' ↦ ?_⟩
  · have hle := h W' (H'.submatrix id e) ((isFeasiblePair_submatrix_col_equiv e W' H').mpr h')
    rwa [hobj_W, layerPeeledObj_submatrix_col_equiv e Y W' H'] at hle
  · have hle := h W' (H'.submatrix id e.symm)
      ((isFeasiblePair_submatrix_col_equiv e.symm W' H').mpr h')
    have hobj_W' : layerPeeledObj (Y.submatrix id e) W' H' =
        layerPeeledObj Y W' (H'.submatrix id e.symm) := by
      have h1 := layerPeeledObj_submatrix_col_equiv e Y W' (H'.submatrix id e.symm)
      rwa [show (H'.submatrix id e.symm).submatrix id e = H' by ext a b; simp] at h1
    rwa [← hobj_W, ← hobj_W'] at hle

private lemma isNonRealizable_submatrix_col_equiv {m d n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (Y : Matrix (Fin m) (Fin n₂) ℝ) (E_W E_H : ℝ) :
    IsNonRealizable (Y.submatrix id e) E_W E_H d ↔ IsNonRealizable Y E_W E_H d := by
  rw [isNonRealizable_iff, isNonRealizable_iff]
  refine not_congr ⟨fun ⟨W, H, hfeas, hsm⟩ ↦ ⟨W, H.submatrix id e.symm,
    (isFeasiblePair_submatrix_col_equiv e.symm W H).mpr hfeas, ?_⟩,
    fun ⟨W, H, hfeas, hsm⟩ ↦ ⟨W, H.submatrix id e,
      (isFeasiblePair_submatrix_col_equiv e W H).mpr hfeas, ?_⟩⟩
  · rw [mul_submatrix_col, softmaxCols_submatrix_col, hsm]; ext i j; simp
  · rw [mul_submatrix_col, softmaxCols_submatrix_col, hsm]

private noncomputable def singleToOneBlockColEquiv {G : Type*} [Fintype G] {n : ℕ}
    (enum : Fin n ≃ G) : Fin n ≃ Fin (∑ _ : Fin 1, Fintype.card G) where
  toFun j :=
    multiBlockColEquiv (fun _ : Fin 1 ↦ G) (fun _ ↦ (Fintype.equivFin G).symm) ⟨0, enum j⟩
  invFun k :=
    enum.symm ((multiBlockColEquiv (fun _ : Fin 1 ↦ G)
      (fun _ ↦ (Fintype.equivFin G).symm)).symm k).2
  left_inv j := by simp
  right_inv k := by
    set p := (multiBlockColEquiv (fun _ : Fin 1 ↦ G)
      (fun _ ↦ (Fintype.equivFin G).symm)).symm k
    have hp : (⟨0, enum (enum.symm p.2)⟩ : Σ _ : Fin 1, G) = p := by
      rcases p with ⟨b, g⟩; rw [Fin.eq_zero b, Equiv.apply_symm_apply]
    exact (congrArg (multiBlockColEquiv (fun _ : Fin 1 ↦ G)
      (fun _ ↦ (Fintype.equivFin G).symm)) hp).trans (Equiv.apply_symm_apply _ k)

private lemma singleOrbit_eq_multiBlock_submatrix {G : Type*} [Group G] [Fintype G]
    {m n : ℕ} [MulAction G (Fin m)] (enum : Fin n ≃ G) (p : Fin m → ℝ) :
    (orbitMatrix (G := G) p).submatrix id enum =
      (multiBlockOrbitMatrixFin (fun _ : Fin 1 ↦ G) (fun _ ↦ (Fintype.equivFin G).symm)
        (fun _ ↦ p)).submatrix id (singleToOneBlockColEquiv enum) := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, orbitMatrix_apply,
    multiBlockOrbitMatrixFin_def, Matrix.submatrix_apply, id_eq]
  change permActionVec (enum j) p i = multiBlockOrbitMatrix (fun _ : Fin 1 ↦ G) (fun _ ↦ p) i
    ((multiBlockColEquiv (fun _ : Fin 1 ↦ G) (fun _ ↦ (Fintype.equivFin G).symm)).symm
      (multiBlockColEquiv (fun _ : Fin 1 ↦ G) (fun _ ↦ (Fintype.equivFin G).symm) ⟨0, enum j⟩))
  rw [Equiv.symm_apply_apply, multiBlockOrbitMatrix_apply]

/-- Single-block sharp equivalence between `IsNonRealizable` and solvability of
`IsSingleAlphaSystemSol`. -/
theorem isNonRealizable_iff_exists_isSingleAlphaSystemSol {G : Type*} {m d n : ℕ} [Group G]
    [MulAction G (Fin m)] [MulAction.IsMultiplyPretransitive G (Fin m) 2]
    (enum : Fin n ≃ G) {y : Fin m → ℝ} (hy : IsNonuniformDist y) (hmd : m ≤ d)
    {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H) :
    IsNonRealizable ((orbitMatrix (G := G) y).submatrix id enum) E_W E_H d ↔
      ∃ α : Fin m → ℝ, IsSingleAlphaSystemSol E_W E_H (n : ℝ) y α := by
  have : Fintype G := Fintype.ofEquiv (Fin n) enum
  have hm : 2 ≤ m := two_le_of_isNonuniformDist hy
  have hn_card : (n : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast (Fintype.card_fin n).symm.trans (Fintype.card_congr enum)
  rw [singleOrbit_eq_multiBlock_submatrix enum y, isNonRealizable_submatrix_col_equiv,
    isNonRealizable_iff_exists_isAlphaSystemSol (fun _ : Fin 1 ↦ G)
      (fun _ ↦ (Fintype.equivFin G).symm) (fun _ ↦ hy.1) ⟨0, hy⟩ hmd hEW hEH]
  simp_rw [hn_card]
  refine ⟨fun ⟨α₁, hsol⟩ ↦ ⟨α₁ 0, (isSingleAlphaSystemSol_iff_isAlphaSystemSol hm
      (mul_pos hEW hEH).le (Nat.cast_nonneg _) y (α₁ 0)).mpr ?_⟩,
    fun ⟨α, hsol⟩ ↦ ⟨fun _ ↦ α, (isSingleAlphaSystemSol_iff_isAlphaSystemSol hm
      (mul_pos hEW hEH).le (Nat.cast_nonneg _) y α).mp hsol⟩⟩
  have hα₁ : (fun _ : Fin 1 ↦ α₁ 0) = α₁ := funext fun b ↦ by rw [Fin.eq_zero b]
  rwa [hα₁]

/-- General single-block two-transitive theorem over an arbitrary `Fin n ≃ G` enumeration,
specializing directly to Theorem 4 (`n = Fintype.card G`) and Theorems 2–3 (`n = m.factorial`). -/
theorem optimal_embeddings_two_transitive_indexed {G : Type*} {m d n : ℕ} [Group G]
    [MulAction G (Fin m)] [MulAction.IsMultiplyPretransitive G (Fin m) 2] (enum : Fin n ≃ G)
    {y : Fin m → ℝ} (hy : IsNonuniformDist y) (hmd : m ≤ d) {E_W E_H : ℝ}
    (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hnr : IsNonRealizable ((orbitMatrix (G := G) y).submatrix id enum) E_W E_H d) :
    let Y : Matrix (Fin m) (Fin n) ℝ := (orbitMatrix (G := G) y).submatrix id enum
    (∃! α : Fin m → ℝ, IsSingleAlphaSystemSol E_W E_H (n : ℝ) y α) ∧
    ∀ α : Fin m → ℝ, IsSingleAlphaSystemSol E_W E_H (n : ℝ) y α →
      let C : Matrix (Fin m) (Fin n) ℝ := (orbitMatrix (G := G) α).submatrix id enum - Y
      let γ : ℝ := gammaSingle (n : ℝ) y α
      let k : ℝ := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
      0 < γ ∧ C.rank = m - 1 ∧
      k = Real.sqrt (E_W * E_H / ((n : ℝ) * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2)) ∧
      (∃ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ) ∧
      (∀ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
        Uᵀ * U = 1 → Vᵀ * V = 1 →
        C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ →
        ∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin n) ℝ),
          IsGlobalMinimizer Y E_W E_H WStar HStar ↔ ∃ Q : Matrix (Fin d) (Fin (m - 1)) ℝ,
            Qᵀ * Q = 1 ∧ WStar = Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ) ∧
              HStar = -Real.sqrt (E_H / ((m : ℝ) - 1)) • (Q * Vᵀ)) ∧
      (∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin n) ℝ),
        IsGlobalMinimizer Y E_W E_H WStar HStar →
          WStar * WStarᵀ =
            (E_W / ((m : ℝ) - 1)) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) ∧
          HStarᵀ * HStar = (E_H / (((m : ℝ) - 1) * γ ^ 2)) • (Cᵀ * C) ∧
          WStar * HStar = -k • C ∧ IsGeneralSimplexETF WStar) := by
  have : Fintype G := Fintype.ofEquiv (Fin n) enum
  intro Y
  have hm : 2 ≤ m := two_le_of_isNonuniformDist hy
  have hn_card : (n : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast (Fintype.card_fin n).symm.trans (Fintype.card_congr enum)
  let G₁ : Fin 1 → Type _ := fun _ ↦ G
  let enum₁ : ∀ b : Fin 1, Fin (Fintype.card (G₁ b)) ≃ G₁ b := fun _ ↦ (Fintype.equivFin G).symm
  let y₁ : Fin 1 → Fin m → ℝ := fun _ ↦ y
  let w₁ : Fin 1 → ℝ := fun b ↦ (Fintype.card (G₁ b) : ℝ)
  let e := singleToOneBlockColEquiv enum
  have hY_eq : Y = (multiBlockOrbitMatrixFin G₁ enum₁ y₁).submatrix id e :=
    singleOrbit_eq_multiBlock_submatrix enum y
  have hnr₁ : IsNonRealizable (multiBlockOrbitMatrixFin G₁ enum₁ y₁) E_W E_H d :=
    (isNonRealizable_submatrix_col_equiv e _ E_W E_H).mp (hY_eq ▸ hnr)
  obtain ⟨⟨α₁Star, hsol₁Star, huniq₁⟩, hmain₁⟩ :=
    optimal_embeddings_multi_block_two_transitive G₁ enum₁
      (fun _ ↦ hy.1) ⟨0, hy⟩ hmd hEW hEH hnr₁
  have hsol_bridge (α : Fin m → ℝ) :
      IsSingleAlphaSystemSol E_W E_H (n : ℝ) y α ↔ IsAlphaSystemSol E_W E_H w₁ y₁ (fun _ ↦ α) := by
    rw [hn_card]
    exact isSingleAlphaSystemSol_iff_isAlphaSystemSol hm (mul_pos hEW hEH).le
      (Nat.cast_nonneg _) y α
  have hα₁_eta : (fun _ : Fin 1 ↦ α₁Star 0) = α₁Star := funext fun b ↦ by rw [Fin.eq_zero b]
  refine ⟨⟨α₁Star 0, (hsol_bridge (α₁Star 0)).mpr (hα₁_eta.symm ▸ hsol₁Star),
    fun α hsol ↦ congrFun (huniq₁ (fun _ ↦ α) ((hsol_bridge α).mp hsol)) 0⟩, fun α hsol ↦ ?_⟩
  have hsol₁ : IsAlphaSystemSol E_W E_H w₁ y₁ (fun _ ↦ α) := (hsol_bridge α).mp hsol
  obtain ⟨hγ₁_pos, hrank₁, ⟨U₀, V₁, hU₀, hV₁, hC₁⟩, hiff₁, hprod₁⟩ := hmain₁ (fun _ ↦ α) hsol₁
  let C₁ := multiBlockOrbitMatrixFin G₁ enum₁ (fun _ ↦ α) - multiBlockOrbitMatrixFin G₁ enum₁ y₁
  let C := (orbitMatrix (G := G) α).submatrix id enum - Y
  have hC_sub : C = C₁.submatrix id e := by
    ext i j
    have hα_eq := congrFun (congrFun (singleOrbit_eq_multiBlock_submatrix enum α) i) j
    have hy_eq := congrFun (congrFun hY_eq i) j
    simp only [C, C₁, Matrix.sub_apply, Matrix.submatrix_apply, id_eq] at hα_eq hy_eq ⊢
    rw [hα_eq, hy_eq]
  have hγ_eq : gammaSingle (n : ℝ) y α = gammaMulti w₁ y₁ (fun _ ↦ α) := by
    rw [hn_card]; exact gammaSingle_eq_gammaMulti_one hm (Nat.cast_nonneg _) y α
  have hV_orth {m' : ℕ} (e' : Fin n ≃ Fin m') {M : Matrix (Fin m') (Fin (m - 1)) ℝ}
      (hM : Mᵀ * M = 1) : (M.submatrix e' id)ᵀ * M.submatrix e' id = 1 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [e'.sum_comp fun k ↦ M k a * M k b]
    exact congrFun (congrFun hM a) b
  have hV_orth_inv {m' : ℕ} (e' : Fin n ≃ Fin m') {M : Matrix (Fin n) (Fin (m - 1)) ℝ}
      (hM : Mᵀ * M = 1) : (M.submatrix e'.symm id)ᵀ * M.submatrix e'.symm id = 1 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [e'.symm.sum_comp fun k ↦ M k a * M k b]
    exact congrFun (congrFun hM a) b
  have hsvd_sub (U : Matrix (Fin m) (Fin (m - 1)) ℝ)
      (V : Matrix (Fin (∑ b : Fin 1, Fintype.card (G₁ b))) (Fin (m - 1)) ℝ)
      (h : C₁ = U * (gammaMulti w₁ y₁ (fun _ ↦ α) •
        (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ) :
      C = U * (gammaSingle (n : ℝ) y α • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) *
        (V.submatrix e id)ᵀ := by
    rw [hC_sub, h, hγ_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    ext i j; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  have hrank_eq : C.rank = m - 1 := by
    have hlin : (toEuclideanLin C).range = (toEuclideanLin C₁).range := by
      ext x; simp only [LinearMap.mem_range]
      refine ⟨fun ⟨v, hv⟩ ↦ ⟨WithLp.toLp 2 (v.ofLp ∘ e.symm), ?_⟩,
        fun ⟨v, hv⟩ ↦ ⟨WithLp.toLp 2 (v.ofLp ∘ e), ?_⟩⟩
      · rw [← hv]; ext i; simp only [hC_sub, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, id_eq, Function.comp_apply]
        rw [← e.sum_comp fun k ↦ C₁ i k * v (e.symm k)]
        simp [Equiv.symm_apply_apply]
      · rw [← hv]; ext i; simp only [hC_sub, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, id_eq, Function.comp_apply]
        exact e.sum_comp fun k ↦ C₁ i k * v k
    rw [rank_eq_finrank_range_toEuclideanLin, hlin, ← rank_eq_finrank_range_toEuclideanLin, hrank₁]
  refine ⟨hγ_eq ▸ hγ₁_pos, hrank_eq,
    (k_formula_eq_div_gammaSingle hm (mul_pos hEW hEH).le (Nat.cast_nonneg _) y α).symm,
    ⟨U₀, V₁.submatrix e id, hU₀, hV_orth e hV₁, hsvd_sub U₀ V₁ hC₁⟩,
    fun U V hU hV hC WStar HStar ↦ ?_, fun WStar HStar hmin ↦ ?_⟩
  · have hC₁' : C₁ = U * (gammaMulti w₁ y₁ (fun _ ↦ α) •
        (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * (V.submatrix e.symm id)ᵀ := by
      have hC₁_sub : C₁ = C.submatrix id e.symm := by rw [hC_sub]; ext i k; simp
      change C = _ at hC
      rw [hC₁_sub, hC, hγ_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      ext i k; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hY_eq, isGlobalMinimizer_submatrix_col_equiv e,
      hiff₁ U (V.submatrix e.symm id) hU (hV_orth_inv e hV) hC₁' WStar (HStar.submatrix id e.symm)]
    refine exists_congr fun Q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hH ↦ ?_,
      fun hH ↦ ?_⟩
    · have hsub := congrArg (fun M ↦ M.submatrix id e) hH
      ext a j
      simpa [Matrix.mul_apply] using congrFun (congrFun hsub a) j
    · rw [hH]; ext a k; simp [Matrix.mul_apply]
  · have hmin₁ : IsGlobalMinimizer (multiBlockOrbitMatrixFin G₁ enum₁ y₁) E_W E_H WStar
        (HStar.submatrix id e.symm) :=
      (isGlobalMinimizer_submatrix_col_equiv e _ WStar HStar).mp (hY_eq ▸ hmin)
    obtain ⟨hWW, hHH₁, hWH₁, hetf⟩ := hprod₁ WStar (HStar.submatrix id e.symm) hmin₁
    refine ⟨hWW, ?_, ?_, hetf⟩
    · change HStarᵀ * HStar =
        (E_H / (((m : ℝ) - 1) * gammaSingle (n : ℝ) y α ^ 2)) • (Cᵀ * C)
      rw [hγ_eq, hC_sub]
      have hsub := congrArg (fun M ↦ M.submatrix e e) hHH₁
      ext j₁ j₂
      simpa [C₁, w₁, y₁, Matrix.mul_apply] using congrFun (congrFun hsub j₁) j₂
    · change WStar * HStar =
        -(Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * gammaSingle (n : ℝ) y α)) • C
      rw [hγ_eq, hC_sub]
      have hsub := congrArg (fun M ↦ M.submatrix id e) hWH₁
      ext i j
      simpa [C₁, w₁, y₁, Matrix.mul_apply] using congrFun (congrFun hsub i) j

/-- **Theorem 4: Optimal Embeddings and Their Structure for 2-Transitive Groups**
(`\label{thm:2_transitive_optimal_embeddings}`, `main.tex:981-1012`). -/
theorem optimal_embeddings_two_transitive {G : Type*} {m d : ℕ} [Group G] [Fintype G]
    [MulAction G (Fin m)] [MulAction.IsMultiplyPretransitive G (Fin m) 2]
    (enum : Fin (Fintype.card G) ≃ G) {y : Fin m → ℝ} (hy : IsNonuniformDist y) (hmd : m ≤ d)
    {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hnr : IsNonRealizable ((orbitMatrix (G := G) y).submatrix id enum) E_W E_H d) :
    let n : ℕ := Fintype.card G
    let Y : Matrix (Fin m) (Fin n) ℝ := (orbitMatrix (G := G) y).submatrix id enum
    (∃! α : Fin m → ℝ, IsSingleAlphaSystemSol E_W E_H (n : ℝ) y α) ∧
    ∀ α : Fin m → ℝ, IsSingleAlphaSystemSol E_W E_H (n : ℝ) y α →
      let C : Matrix (Fin m) (Fin n) ℝ := (orbitMatrix (G := G) α).submatrix id enum - Y
      let γ : ℝ := gammaSingle (n : ℝ) y α
      let k : ℝ := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
      0 < γ ∧ C.rank = m - 1 ∧
      k = Real.sqrt (E_W * E_H / ((n : ℝ) * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2)) ∧
      (∃ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ) ∧
      (∀ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
        Uᵀ * U = 1 → Vᵀ * V = 1 →
        C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ →
        ∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin n) ℝ),
          IsGlobalMinimizer Y E_W E_H WStar HStar ↔ ∃ Q : Matrix (Fin d) (Fin (m - 1)) ℝ,
            Qᵀ * Q = 1 ∧ WStar = Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ) ∧
              HStar = -Real.sqrt (E_H / ((m : ℝ) - 1)) • (Q * Vᵀ)) ∧
      (∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin n) ℝ),
        IsGlobalMinimizer Y E_W E_H WStar HStar →
          WStar * WStarᵀ =
            (E_W / ((m : ℝ) - 1)) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) ∧
          HStarᵀ * HStar = (E_H / (((m : ℝ) - 1) * γ ^ 2)) • (Cᵀ * C) ∧
          WStar * HStar = -k • C ∧ IsGeneralSimplexETF WStar) :=
  optimal_embeddings_two_transitive_indexed enum hy hmd hEW hEH hnr

/-- **Theorem 2: Optimal Embeddings for the Symmetric Group**
(`\label{thm:single_block_perm}`, `main.tex:465-487`), with `m.factorial` columns generated by
`S_m = Equiv.Perm (Fin m)`. -/
theorem optimal_embeddings_symmetric {m d : ℕ} (enum : Fin m.factorial ≃ Equiv.Perm (Fin m))
    {y : Fin m → ℝ} (hy : IsNonuniformDist y) (hmd : m ≤ d) {E_W E_H : ℝ}
    (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hnr : IsNonRealizable ((orbitMatrix (G := Equiv.Perm (Fin m)) y).submatrix id enum)
      E_W E_H d) :
    let Y : Matrix (Fin m) (Fin m.factorial) ℝ :=
      (orbitMatrix (G := Equiv.Perm (Fin m)) y).submatrix id enum
    (∃! α : Fin m → ℝ, IsSingleAlphaSystemSol E_W E_H (m.factorial : ℝ) y α) ∧
    ∀ α : Fin m → ℝ, IsSingleAlphaSystemSol E_W E_H (m.factorial : ℝ) y α →
      let C : Matrix (Fin m) (Fin m.factorial) ℝ :=
        (orbitMatrix (G := Equiv.Perm (Fin m)) α).submatrix id enum - Y
      let γ : ℝ := gammaSingle (m.factorial : ℝ) y α
      let k : ℝ := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
      0 < γ ∧ C.rank = m - 1 ∧
      k = Real.sqrt (E_W * E_H /
        ((m.factorial : ℝ) * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2)) ∧
      (∃ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin m.factorial) (Fin (m - 1)) ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ) ∧
      (∀ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin m.factorial) (Fin (m - 1)) ℝ),
        Uᵀ * U = 1 → Vᵀ * V = 1 →
        C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ →
        ∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin m.factorial) ℝ),
          IsGlobalMinimizer Y E_W E_H WStar HStar ↔ ∃ Q : Matrix (Fin d) (Fin (m - 1)) ℝ,
            Qᵀ * Q = 1 ∧ WStar = Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ) ∧
              HStar = -Real.sqrt (E_H / ((m : ℝ) - 1)) • (Q * Vᵀ)) := by
  have : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin m)) (Fin m) 2 :=
    Equiv.Perm.isMultiplyPretransitive (Fin m) 2
  obtain ⟨huniq, hmain⟩ := optimal_embeddings_two_transitive_indexed enum hy hmd hEW hEH hnr
  exact ⟨huniq, fun α hsol ↦
    let ⟨hγ, hrk, hk, hsvd, hiff, _⟩ := hmain α hsol; ⟨hγ, hrk, hk, hsvd, hiff⟩⟩

/-- **Theorem 3: Structure of Optimal Embeddings for the Symmetric Group**
(`\label{thm:embedding_products_structure}`, `main.tex:923-932`): output projection Gram
`WStar * WStarᵀ`, context embedding Gram `HStarᵀ * HStar`, logit residual `WStar * HStar = -k • C`,
and general simplex ETF geometry of `WStar`. -/
theorem embedding_products_structure_symmetric {m d : ℕ}
    (enum : Fin m.factorial ≃ Equiv.Perm (Fin m)) {y α : Fin m → ℝ} (hy : IsNonuniformDist y)
    (hmd : m ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hnr : IsNonRealizable ((orbitMatrix (G := Equiv.Perm (Fin m)) y).submatrix id enum)
      E_W E_H d)
    (hsol : IsSingleAlphaSystemSol E_W E_H (m.factorial : ℝ) y α)
    {WStar : Matrix (Fin m) (Fin d) ℝ} {HStar : Matrix (Fin d) (Fin m.factorial) ℝ}
    (hmin : IsGlobalMinimizer ((orbitMatrix (G := Equiv.Perm (Fin m)) y).submatrix id enum)
      E_W E_H WStar HStar) :
    let Y := (orbitMatrix (G := Equiv.Perm (Fin m)) y).submatrix id enum
    let C := (orbitMatrix (G := Equiv.Perm (Fin m)) α).submatrix id enum - Y
    let γ := gammaSingle (m.factorial : ℝ) y α
    let k := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
    WStar * WStarᵀ = (E_W / ((m : ℝ) - 1)) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) ∧
      HStarᵀ * HStar = (E_H / (((m : ℝ) - 1) * γ ^ 2)) • (Cᵀ * C) ∧
      WStar * HStar = -k • C ∧ IsGeneralSimplexETF WStar := by
  have : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin m)) (Fin m) 2 :=
    Equiv.Perm.isMultiplyPretransitive (Fin m) 2
  exact ((optimal_embeddings_two_transitive_indexed enum hy hmd hEW hEH hnr).2 α hsol).2.2.2.2.2
    WStar HStar hmin

/-- **Single-block threshold counterexample (`m = 2, d = 2`)**: at `y₀ = ![(3 : ℝ) / 4, 1 / 4]` and
`E₀ = Real.log 3`, `HasActiveConstraints` holds for the `S_2`-orbit matrix while `IsNonRealizable`
fails and `IsSingleAlphaSystemSol` has no solution (see `Papers/arxiv-2605.12756/README.md`). -/
theorem single_block_boundary_counterexample_fin2 :
    let y₀ : Fin 2 → ℝ := ![(3 : ℝ) / 4, 1 / 4]
    let Y : Matrix (Fin 2) (Fin (Fintype.card (Equiv.Perm (Fin 2)))) ℝ :=
      (orbitMatrix (G := Equiv.Perm (Fin 2)) y₀).submatrix id permFin2Enum
    let E₀ : ℝ := Real.log 3
    IsNonuniformDist y₀ ∧ (∀ i : Fin 2, 0 < y₀ i) ∧ 0 < E₀ ∧
      HasActiveConstraints Y E₀ E₀ 2 ∧ ¬ IsNonRealizable Y E₀ E₀ 2 ∧
      ¬ ∃ α : Fin 2 → ℝ,
        IsSingleAlphaSystemSol E₀ E₀ (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) y₀ α := by
  intro y₀ Y E₀
  have : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 2)) (Fin 2) 2 :=
    Equiv.Perm.isMultiplyPretransitive (Fin 2) 2
  have hc := boundary_threshold_counterexample_fin2
  refine ⟨hc.1, hc.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, ?_⟩
  rw [← isNonRealizable_iff_exists_isSingleAlphaSystemSol permFin2Enum hc.1 le_rfl
    hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.1]
  exact hc.2.2.2.2.2.2.2.2.2.1

end SingleBlockTwoTransitive

/-! ### 5. Unifying Projection Operators & Equivariance (Figure 1, `main.tex:76-130`) -/

section UnifyingProjection

/-- Projection operator $P_W := W^\top ((W W^\top)^\dagger)^{1/2} \in \mathbb{R}^{d \times m}$ from
Figure 1 (`main.tex:128-130`), defined via `Matrix.covariancePseudoInverse` and `CFC.sqrt`. -/
noncomputable def projOperatorW {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  Wᵀ * CFC.sqrt (W * Wᵀ).covariancePseudoInverse

theorem projOperatorW_def {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    projOperatorW W = Wᵀ * CFC.sqrt (W * Wᵀ).covariancePseudoInverse := by rfl

/-- Projected output embedding matrix $\widetilde{W} := W P_W \in \mathbb{R}^{m \times m}$
(Figure 1, `main.tex:128-130`). -/
noncomputable def projectedW {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  W * projOperatorW W

theorem projectedW_def {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    projectedW W = W * projOperatorW W := by rfl

/-- Projected context embedding matrix $\widetilde{H} := P_W^\top H \in \mathbb{R}^{m \times n}$
(Figure 1, `main.tex:128-130`). -/
noncomputable def projectedH {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (projOperatorW W)ᵀ * H

theorem projectedH_def {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) : projectedH W H = (projOperatorW W)ᵀ * H := by rfl

private lemma posSemidef_mul_transpose_real {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    (W * Wᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose W

private lemma sqrt_eq_cfc_real_sqrt {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S = cfc Real.sqrt S := by
  have hnn : 0 ≤ cfc Real.sqrt S := cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x
  have hsq : cfc Real.sqrt S * cfc Real.sqrt S = S := by
    rw [← cfc_mul _ _ S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _)]
    calc cfc (fun x ↦ Real.sqrt x * Real.sqrt x) S
        = cfc (fun x : ℝ ↦ x) S := cfc_congr fun x hx ↦
            Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hS.nonneg hx)
      _ = S := cfc_id' ℝ S hS.isHermitian.isSelfAdjoint
  exact CFC.sqrt_unique hsq hnn

private lemma mul_sqrt_covariancePseudoInverse_eq_sqrt {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosSemidef) : S * CFC.sqrt S.covariancePseudoInverse = CFC.sqrt S := by
  have hsqrtD : CFC.sqrt S.covariancePseudoInverse = cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) S := by
    have hnn : 0 ≤ cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) S :=
      cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x⁻¹
    have hsq : cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) S * cfc (fun x : ℝ ↦ Real.sqrt x⁻¹) S =
        S.covariancePseudoInverse := by
      rw [← cfc_mul _ _ S (S.finite_real_spectrum.continuousOn _)
        (S.finite_real_spectrum.continuousOn _), covariancePseudoInverse_of_posSemidef hS]
      exact cfc_congr fun x hx ↦
        Real.mul_self_sqrt (inv_nonneg.mpr (spectrum_nonneg_of_nonneg hS.nonneg hx))
    exact CFC.sqrt_unique hsq hnn
  rw [hsqrtD, sqrt_eq_cfc_real_sqrt hS, hS.isHermitian.mul_cfc]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hS.nonneg hx
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · calc x * Real.sqrt x⁻¹ = Real.sqrt (x ^ 2) * Real.sqrt x⁻¹ := by rw [Real.sqrt_sq hx0]
      _ = Real.sqrt (x ^ 2 * x⁻¹) := (Real.sqrt_mul (sq_nonneg x) x⁻¹).symm
      _ = Real.sqrt x := by congr 1; rw [sq, mul_assoc, mul_inv_cancel₀ hx_pos.ne', mul_one]

/-- For every `W : Matrix (Fin m) (Fin d) ℝ`, `projectedW W` equals `CFC.sqrt (W * Wᵀ)` and
`projectedH W H` equals `CFC.sqrt (W * Wᵀ).covariancePseudoInverse * (W * H)`. -/
theorem projectedW_eq_sqrt_mul_transpose {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) :
    projectedW W = CFC.sqrt (W * Wᵀ) ∧
      projectedH W H = CFC.sqrt (W * Wᵀ).covariancePseudoInverse * (W * H) := by
  have hD_sqrt_psd : (CFC.sqrt (W * Wᵀ).covariancePseudoInverse).PosSemidef := by
    rw [← nonneg_iff_posSemidef]; exact CFC.sqrt_nonneg _
  have hsymm : (CFC.sqrt (W * Wᵀ).covariancePseudoInverse)ᵀ =
      CFC.sqrt (W * Wᵀ).covariancePseudoInverse := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD_sqrt_psd.isHermitian.eq
  refine ⟨by rw [projectedW_def, projOperatorW_def, ← Matrix.mul_assoc,
    mul_sqrt_covariancePseudoInverse_eq_sqrt (posSemidef_mul_transpose_real W)], ?_⟩
  rw [projectedH_def, projOperatorW_def, transpose_mul, transpose_transpose, hsymm,
    Matrix.mul_assoc]

/-- **Figure 1 for Symmetry Transfer I (Cyclic-Shift Group, `main.tex:128-130`)**: for any global
minimizer `(WStar, HStar)` of `circulantTargetMatrix y`, `projectedW WStar` is circulant and
equivariant under every cyclic shift `shiftPermMatrix m ^ t`, `projectedH WStar HStar` is
circulant, and for any columns `i, j : Fin m`, the cyclic shift mapping `Y_{:,i}` to `Y_{:,j}` also
maps `(projectedH WStar HStar)_{:,i}` to `(projectedH WStar HStar)_{:,j}`. -/
theorem projected_symmetry_cyclic {m d : ℕ} {y : Fin m → ℝ} (hy : IsNonuniformDist y)
    (hmd : m ≤ d) {E_W E_H : ℝ} (hact : HasActiveConstraints (circulantTargetMatrix y) E_W E_H d)
    {WStar : Matrix (Fin m) (Fin d) ℝ} {HStar : Matrix (Fin d) (Fin m) ℝ}
    (hmin : IsGlobalMinimizer (circulantTargetMatrix y) E_W E_H WStar HStar) :
    let Y := circulantTargetMatrix y
    let Wtilde := projectedW WStar
    let Htilde := projectedH WStar HStar
    IsCirculantMatrix Wtilde ∧ IsCirculantMatrix Htilde ∧
      (∀ (t : ℕ) (x : Fin m → ℝ),
        Wtilde *ᵥ ((shiftPermMatrix m ^ t) *ᵥ x) = (shiftPermMatrix m ^ t) *ᵥ (Wtilde *ᵥ x)) ∧
      ∀ i j : Fin m,
        (fun r ↦ Y r j) = (shiftPermMatrix m ^ (j - i : Fin m).1) *ᵥ (fun r ↦ Y r i) ∧
        (fun r ↦ Htilde r j) = (shiftPermMatrix m ^ (j - i : Fin m).1) *ᵥ (fun r ↦ Htilde r i) := by
  intro Y Wtilde Htilde
  have hm : 2 ≤ m := two_le_of_isNonuniformDist hy
  have : NeZero m := ⟨by omega⟩
  obtain ⟨zStar, hzStar, _, _, hWWt, _, hcirc_sqrtZ⟩ := optimal_embeddings_cyclic hy hmd hact hmin
  let S := WStar * WStarᵀ
  have hS_psd : S.PosSemidef := posSemidef_mul_transpose_real WStar
  have hS_circ : IsCirculantMatrix S := by
    rw [show S = WStar * WStarᵀ from rfl, hWWt]
    exact hcirc_sqrtZ.smul _
  obtain ⟨hWtilde_eq, hHtilde_eq⟩ := projectedW_eq_sqrt_mul_transpose WStar HStar
  have hWtilde_circ : IsCirculantMatrix Wtilde := by
    rw [isCirculantMatrix_iff, show Wtilde = CFC.sqrt S from hWtilde_eq]
    exact exists_circulant_sqrt_of_posSemidef_of_circulant hS_psd (isCirculantMatrix_iff.mp hS_circ)
  have hD_circ : IsCirculantMatrix S.covariancePseudoInverse := by
    rw [isCirculantMatrix_iff_conj_shiftPermMatrix]
    let P := shiftPermMatrix m
    let D := S.covariancePseudoInverse
    have hPS : P * S * Pᵀ = S := (isCirculantMatrix_iff_conj_shiftPermMatrix S).mp hS_circ
    have hPtP : Pᵀ * P = 1 := shiftPermMatrix_transpose_mul_self m
    have h1 : S * (P * D * Pᵀ) * S = S := by
      calc S * (P * D * Pᵀ) * S
          = (P * S * Pᵀ) * (P * D * Pᵀ) * (P * S * Pᵀ) := by rw [hPS]
        _ = P * (S * (Pᵀ * P) * D * (Pᵀ * P) * S) * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = P * (S * D * S) * Pᵀ := by rw [hPtP, Matrix.mul_one, Matrix.mul_one]
        _ = S := by rw [mul_covariancePseudoInverse_mul hS_psd, hPS]
    have h2 : (P * D * Pᵀ) * S * (P * D * Pᵀ) = P * D * Pᵀ := by
      calc (P * D * Pᵀ) * S * (P * D * Pᵀ)
          = (P * D * Pᵀ) * (P * S * Pᵀ) * (P * D * Pᵀ) := by rw [hPS]
        _ = P * (D * (Pᵀ * P) * S * (Pᵀ * P) * D) * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = P * D * Pᵀ := by
            rw [hPtP, Matrix.mul_one, Matrix.mul_one, covariancePseudoInverse_mul_self_mul]
    have h3 : (S * (P * D * Pᵀ)).IsHermitian := by
      have heq : S * (P * D * Pᵀ) = P * (S * D) * Pᵀ := by
        calc S * (P * D * Pᵀ) = (P * S * Pᵀ) * (P * D * Pᵀ) := by rw [hPS]
          _ = P * (S * (Pᵀ * P) * D) * Pᵀ := by simp only [Matrix.mul_assoc]
          _ = P * (S * D) * Pᵀ := by rw [hPtP, Matrix.mul_one]
      rw [heq, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
        transpose_transpose, show (S * D)ᵀ = S * D by
          simpa [conjTranspose_eq_transpose_of_trivial] using
            (isHermitian_mul_covariancePseudoInverse S).eq]
      simp only [Matrix.mul_assoc]
    have h4 : ((P * D * Pᵀ) * S).IsHermitian := by
      have heq : (P * D * Pᵀ) * S = P * (D * S) * Pᵀ := by
        calc (P * D * Pᵀ) * S = (P * D * Pᵀ) * (P * S * Pᵀ) := by rw [hPS]
          _ = P * (D * (Pᵀ * P) * S) * Pᵀ := by simp only [Matrix.mul_assoc]
          _ = P * (D * S) * Pᵀ := by rw [hPtP, Matrix.mul_one]
      rw [heq, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
        transpose_transpose, show (D * S)ᵀ = D * S by
          simpa [conjTranspose_eq_transpose_of_trivial] using
            (isHermitian_covariancePseudoInverse_mul S).eq]
      simp only [Matrix.mul_assoc]
    exact eq_covariancePseudoInverse_of_penrose hS_psd h1 h2 h3 h4
  have hsqrtD_circ : IsCirculantMatrix (CFC.sqrt S.covariancePseudoInverse) :=
    isCirculantMatrix_iff.mpr <| exists_circulant_sqrt_of_posSemidef_of_circulant
      (posSemidef_covariancePseudoInverse S) (isCirculantMatrix_iff.mp hD_circ)
  have hHtilde_circ : IsCirculantMatrix Htilde := by
    rw [show Htilde = CFC.sqrt S.covariancePseudoInverse * (WStar * HStar) from hHtilde_eq, hzStar]
    exact hsqrtD_circ.mul (isCirculantMatrix_circulant zStar)
  have hpow_circ : ∀ t : ℕ, IsCirculantMatrix (shiftPermMatrix m ^ t) := fun t ↦ by
    induction t with
    | zero => simpa using (isCirculantMatrix_one (m := m) (𝕜 := ℝ))
    | succ t ih => rw [pow_succ]; exact ih.mul (isCirculantMatrix_shiftPermMatrix m)
  have hcol_shift {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsCirculantMatrix M) (i j : Fin m) :
      (fun r ↦ M r j) = (shiftPermMatrix m ^ (j - i : Fin m).1) *ᵥ (fun r ↦ M r i) := by
    obtain ⟨a, rfl⟩ := isCirculantMatrix_iff.mp hM
    rw [shiftPermMatrix_pow_val_mulVec]; ext r
    simp only [Matrix.circulant_apply]
    congr 1; abel
  refine ⟨hWtilde_circ, hHtilde_circ, fun t x ↦ ?_, fun i j ↦
    ⟨hcol_shift (isCirculantMatrix_circulantTargetMatrix y) i j, hcol_shift hHtilde_circ i j⟩⟩
  rw [Matrix.mulVec_mulVec, hWtilde_circ.commute (hpow_circ t), ← Matrix.mulVec_mulVec]

/-- **Figure 1 for Symmetry Transfer II (Two-Transitive and Symmetric Groups, `main.tex:128-130`)**:
for any global minimizer `(WStar, HStar)` parametrized by `(U, V, Q)`,
`projOperatorW WStar = Q * Uᵀ`,
`projectedW WStar = √(E_W / (m - 1)) • (1 - m⁻¹ • allOnesMatrix)` commutes with `permMatrix g` for
every `g : G`, `projectedH WStar HStar = -(√E_H / (√(m - 1) * γ)) • C`, and for every pair of
columns `i, j : Fin n`, `enum j * (enum i)⁻¹` maps both `Y_{:,i}` to `Y_{:,j}` and
`(projectedH WStar HStar)_{:,i}` to `(projectedH WStar HStar)_{:,j}`. -/
theorem projected_symmetry_two_transitive {G : Type*} {m d n : ℕ} [Group G]
    [MulAction G (Fin m)] [MulAction.IsMultiplyPretransitive G (Fin m) 2] (enum : Fin n ≃ G)
    {y α : Fin m → ℝ} (hy : IsNonuniformDist y) {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hsol : IsSingleAlphaSystemSol E_W E_H (n : ℝ) y α)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ} {V : Matrix (Fin n) (Fin (m - 1)) ℝ}
    {Q : Matrix (Fin d) (Fin (m - 1)) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hQ : Qᵀ * Q = 1)
    (hC : (orbitMatrix (G := G) α).submatrix id enum -
        (orbitMatrix (G := G) y).submatrix id enum =
      U * (gammaSingle (n : ℝ) y α • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ) :
    let Y := (orbitMatrix (G := G) y).submatrix id enum
    let C := (orbitMatrix (G := G) α).submatrix id enum - Y
    let γ := gammaSingle (n : ℝ) y α
    let WStar := Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ)
    let HStar := -Real.sqrt (E_H / ((m : ℝ) - 1)) • (Q * Vᵀ)
    projOperatorW WStar = Q * Uᵀ ∧
      projectedW WStar =
        Real.sqrt (E_W / ((m : ℝ) - 1)) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) ∧
      projectedH WStar HStar = -(Real.sqrt E_H / (Real.sqrt ((m : ℝ) - 1) * γ)) • C ∧
      (∀ (g : G) (x : Fin m → ℝ),
        projectedW WStar *ᵥ permActionVec g x = permActionVec g (projectedW WStar *ᵥ x)) ∧
      ∀ i j : Fin n,
        (fun r ↦ Y r j) = permActionVec (enum j * (enum i)⁻¹) (fun r ↦ Y r i) ∧
        (fun r ↦ projectedH WStar HStar r j) =
          permActionVec (enum j * (enum i)⁻¹) (fun r ↦ projectedH WStar HStar r i) := by
  have : Fintype G := Fintype.ofEquiv (Fin n) enum
  intro Y C γ WStar HStar
  have hm : 2 ≤ m := two_le_of_isNonuniformDist hy
  have hm1_pos := hm1_pos_of_two_le' hm
  have hn_pos : (0 : ℝ) < n := by
    have hcard : m ≤ Fintype.card G := le_card_of_two_pretransitive (G := G) hm
    have hfn : Fintype.card G = n := (Fintype.card_congr enum.symm).trans (Fintype.card_fin n)
    exact Nat.cast_pos.mpr (by omega)
  have hsol₁ : IsAlphaSystemSol E_W E_H (fun _ : Fin 1 ↦ (n : ℝ)) (fun _ ↦ y) (fun _ ↦ α) :=
    (isSingleAlphaSystemSol_iff_isAlphaSystemSol hm (mul_pos hEW hEH).le hn_pos.le y α).mp hsol
  have hne : α ≠ y := (ne_of_isNonuniformDist_of_isAlphaSystemSol hsol₁ (b := 0) hy).1
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; rw [gammaSingle_eq_gammaMulti_one hm hn_pos.le]
    exact gammaMulti_pos_of_ne hm (fun _ ↦ hn_pos) fun h ↦ hne (congrFun h 0)
  have hcol_C (j : Fin n) : ∑ i : Fin m, C i j = 0 := by
    simp only [C, Y, Matrix.sub_apply, Matrix.submatrix_apply, id_eq, orbitMatrix_apply,
      Finset.sum_sub_distrib, sum_permActionVec, hsol.1.2, hy.1.2, sub_self]
  obtain ⟨_, hUU⟩ := zeroSum_and_proj_of_svd_multiBlock_diff (by omega : 1 ≤ m) hcol_C hγ_pos
    hU hV hC
  let P₀ : Matrix (Fin m) (Fin m) ℝ := U * Uᵀ
  have hP₀_psd : P₀.PosSemidef := posSemidef_mul_transpose_real U
  have hP₀_idem : P₀ * P₀ = P₀ := by
    dsimp only [P₀]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul]
  have hP₀_symm : P₀.IsHermitian := hP₀_psd.isHermitian
  have hP₀_pinv : P₀.covariancePseudoInverse = P₀ := (eq_covariancePseudoInverse_of_penrose
    hP₀_psd (by rw [hP₀_idem, hP₀_idem]) (by rw [hP₀_idem, hP₀_idem])
    (by rw [hP₀_idem]; exact hP₀_symm) (by rw [hP₀_idem]; exact hP₀_symm)).symm
  let c : ℝ := E_W / ((m : ℝ) - 1)
  have hc_pos : 0 < c := div_pos hEW hm1_pos
  have hWWt : WStar * WStarᵀ = c • P₀ := by
    dsimp only [WStar, c, P₀]
    rw [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt hc_pos.le, Matrix.mul_assoc U Qᵀ (Q * Uᵀ),
      ← Matrix.mul_assoc Qᵀ Q Uᵀ, hQ, Matrix.one_mul]
  have hsqrt_pinv : CFC.sqrt (WStar * WStarᵀ).covariancePseudoInverse =
      (Real.sqrt c)⁻¹ • P₀ := by
    rw [hWWt, covariancePseudoInverse_smul P₀ hc_pos.le, hP₀_pinv]
    refine CFC.sqrt_unique ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP₀_idem, ← mul_inv,
        Real.mul_self_sqrt hc_pos.le]
    · rw [nonneg_iff_posSemidef]; exact hP₀_psd.smul (inv_nonneg.mpr (Real.sqrt_nonneg c))
  have hPW : projOperatorW WStar = Q * Uᵀ := by
    rw [projOperatorW_def, hsqrt_pinv]
    dsimp only [WStar, c, P₀]
    rw [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc_pos).ne', one_smul,
      Matrix.mul_assoc Q Uᵀ (U * Uᵀ), ← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul]
  have hWtilde : projectedW WStar =
      Real.sqrt (E_W / ((m : ℝ) - 1)) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) := by
    rw [projectedW_def, hPW]; dsimp only [WStar]
    rw [Matrix.smul_mul, Matrix.mul_assoc U Qᵀ (Q * Uᵀ), ← Matrix.mul_assoc Qᵀ Q Uᵀ, hQ,
      Matrix.one_mul, hUU]
  have hC_uv : C = γ • (U * Vᵀ) := by
    dsimp only [C, Y, γ]; rw [hC, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hHtilde : projectedH WStar HStar =
      -(Real.sqrt E_H / (Real.sqrt ((m : ℝ) - 1) * γ)) • C := by
    rw [projectedH_def, hPW, transpose_mul, transpose_transpose]
    dsimp only [HStar]
    rw [Matrix.mul_smul, Matrix.mul_assoc U Qᵀ (Q * Vᵀ), ← Matrix.mul_assoc Qᵀ Q Vᵀ, hQ,
      Matrix.one_mul, hC_uv, smul_smul]
    congr 1
    rw [Real.sqrt_div hEH.le]
    field_simp [(Real.sqrt_pos.mpr hm1_pos).ne', hγ_pos.ne']
  have hequiv (g : G) (x : Fin m → ℝ) :
      projectedW WStar *ᵥ permActionVec g x = permActionVec g (projectedW WStar *ᵥ x) := by
    rw [hWtilde, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hall_perm : allOnesMatrix (Fin m) (Fin m) *ᵥ permActionVec g x =
        fun _ ↦ ∑ r : Fin m, x r := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.allOnesMatrix_apply, one_mul]
      exact sum_permActionVec g x
    have hall_x : allOnesMatrix (Fin m) (Fin m) *ᵥ x = fun _ ↦ ∑ r : Fin m, x r := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hall_perm, hall_x]; ext i; simp [permActionVec_apply, mul_sub]
  have horbit_col (p : Fin m → ℝ) (i j : Fin n) :
      (fun r ↦ ((orbitMatrix (G := G) p).submatrix id enum) r j) =
        permActionVec (enum j * (enum i)⁻¹)
          (fun r ↦ ((orbitMatrix (G := G) p).submatrix id enum) r i) := by
    ext r; simp only [Matrix.submatrix_apply, id_eq, orbitMatrix_apply]
    rw [← permActionVec_mul, inv_mul_cancel_right]
  refine ⟨hPW, hWtilde, hHtilde, hequiv, fun i j ↦ ⟨horbit_col y i j, ?_⟩⟩
  rw [hHtilde]
  have hC_ij : (fun r ↦ C r j) = permActionVec (enum j * (enum i)⁻¹) (fun r ↦ C r i) := by
    have hα_ij := horbit_col α i j; have hy_ij := horbit_col y i j
    ext r; simp only [C, Y, Matrix.sub_apply, permActionVec_apply]
    exact congrArg₂ Sub.sub (congrFun hα_ij r) (congrFun hy_ij r)
  ext r; simp only [Matrix.smul_apply, smul_eq_mul, permActionVec_apply]
  rw [congrFun hC_ij r, permActionVec_apply]

end UnifyingProjection

/-! ### 6. Section 5.2 Color-Mix `6 × 6` Context Gram & Single-Block Witness -/

section ColorMixAndWitness

private def colorMixPermFun : Fin 6 → Equiv.Perm (Fin 3)
  | ⟨0, _⟩ => Equiv.swap 0 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => Equiv.swap 0 2
  | ⟨3, _⟩ => Equiv.swap 0 1 * Equiv.swap 1 2
  | ⟨4, _⟩ => Equiv.swap 0 2 * Equiv.swap 1 2
  | ⟨5, _⟩ => Equiv.swap 1 2

/-- Enumeration of `S_3 = Equiv.Perm (Fin 3)` matching the six primary-color mix prompts
`(`orange, red`), (`orange, yellow`), (`green, yellow`), (`green, blue`), (`purple, red`),
(`purple, blue`)` of Section 5.2 (`main.tex:1192-1205`), with `0 = red, 1 = yellow, 2 = blue`. -/
noncomputable def colorMixEnum : Fin (Nat.factorial 3) ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective colorMixPermFun <|
    (Fintype.bijective_iff_injective_and_card colorMixPermFun).mpr ⟨by decide, by decide⟩

@[simp, grind =]
theorem colorMixEnum_apply_zero (j : Fin (Nat.factorial 3)) :
    (colorMixEnum j) 0 = (![1, 0, 2, 1, 2, 0] : Fin 6 → Fin 3) ⟨j.1, j.2⟩ := by
  fin_cases j <;> decide

/-- Binary `6 × 6` pattern matrix from Section 5.2 (`main.tex:1196-1203`), equal to `1` when two
contexts share the same intended primary color (`{0, 3}`, `{1, 5}`, `{2, 4}`) and `0` otherwise. -/
noncomputable def colorMixGramPattern :
    Matrix (Fin (Nat.factorial 3)) (Fin (Nat.factorial 3)) ℝ :=
  Matrix.of fun j₁ j₂ ↦ if (colorMixEnum j₁) 0 = (colorMixEnum j₂) 0 then 1 else 0

theorem colorMixGramPattern_def :
    colorMixGramPattern =
      Matrix.of fun j₁ j₂ ↦ if (colorMixEnum j₁) 0 = (colorMixEnum j₂) 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem colorMixGramPattern_apply (j₁ j₂ : Fin (Nat.factorial 3)) :
    colorMixGramPattern j₁ j₂ =
      if (colorMixEnum j₁) 0 = (colorMixEnum j₂) 0 then 1 else 0 := by rfl

/-- Explicit row-by-row check that `colorMixGramPattern` matches the `6 × 6` display in
`main.tex:1196-1203` (`!![1,0,0,1,0,0; 0,1,0,0,0,1; 0,0,1,0,1,0; ...]`). -/
theorem colorMixGramPattern_eq_explicit :
    let e6 : Fin 6 ≃ Fin (Nat.factorial 3) := finCongr (by decide)
    colorMixGramPattern.submatrix e6 e6 =
      !![(1 : ℝ), 0, 0, 1, 0, 0;
         0, 1, 0, 0, 0, 1;
         0, 0, 1, 0, 1, 0;
         1, 0, 0, 1, 0, 0;
         0, 0, 1, 0, 1, 0;
         0, 1, 0, 0, 0, 1] := by
  intro e6
  ext j₁ j₂
  rw [Matrix.submatrix_apply, colorMixGramPattern_apply, colorMixEnum_apply_zero,
    colorMixEnum_apply_zero]
  fin_cases j₁ <;> fin_cases j₂ <;> simp [e6]

/-- **Idealized `6 × 6` color-mix context Gram and single-block `S_3` witness**
(`main.tex:1192-1205`): for `y = ![1, 0, 0]`, `3 ≤ d`, and `0 < E_W, E_H`, `Y` is non-realizable,
global minimizers `(WStar, HStar)` exist with `IsGeneralSimplexETF WStar`, and for EVERY global
minimizer, `HStarᵀ * HStar = (E_H / 4) • colorMixGramPattern - (E_H / 12) • allOnesMatrix`, so
every `"1"` entry equals `E_H / 6` and strictly exceeds every `"0"` entry `-E_H / 12`. -/
theorem colorMix_symmetric_fin3_gram_and_witness {d : ℕ} (hmd : 3 ≤ d) {E_W E_H : ℝ}
    (hEW : 0 < E_W) (hEH : 0 < E_H) :
    let y : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]
    let Y : Matrix (Fin 3) (Fin (Nat.factorial 3)) ℝ :=
      (orbitMatrix (G := Equiv.Perm (Fin 3)) y).submatrix id colorMixEnum
    IsNonuniformDist y ∧ IsNonRealizable Y E_W E_H d ∧
      (∃ (WStar : Matrix (Fin 3) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin (Nat.factorial 3)) ℝ),
        IsGlobalMinimizer Y E_W E_H WStar HStar ∧ IsGeneralSimplexETF WStar) ∧
      ∀ (WStar : Matrix (Fin 3) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin (Nat.factorial 3)) ℝ),
        IsGlobalMinimizer Y E_W E_H WStar HStar →
          HStarᵀ * HStar = (E_H / 4) • colorMixGramPattern -
              (E_H / 12) • allOnesMatrix (Fin (Nat.factorial 3)) (Fin (Nat.factorial 3)) ∧
          ∀ j₁ j₂ : Fin (Nat.factorial 3),
            (colorMixGramPattern j₁ j₂ = 1 → (HStarᵀ * HStar) j₁ j₂ = E_H / 6) ∧
            (colorMixGramPattern j₁ j₂ = 0 → (HStarᵀ * HStar) j₁ j₂ = -E_H / 12) := by
  intro y Y
  have hy : IsNonuniformDist y := by
    rw [isNonuniformDist_iff]
    refine ⟨⟨fun i _ ↦ by fin_cases i <;> norm_num [y],
      by simp [y, Fin.sum_univ_three]⟩, ⟨0, 1, by norm_num [y]⟩⟩
  have hnr : IsNonRealizable Y E_W E_H d := by
    let j₀ : Fin (Nat.factorial 3) := ⟨0, by decide⟩
    refine isNonRealizable_of_exists_entry_le_zero ⟨0, j₀, ?_⟩ E_W E_H d
    have h00 : (colorMixEnum j₀)⁻¹ 0 = 1 := by decide
    have hY0 : Y 0 j₀ = y ((colorMixEnum j₀)⁻¹ 0) := by
      simp [Y, orbitMatrix_apply, permActionVec_apply]
    rw [hY0, h00]; simp [y]
  obtain ⟨⟨α, hsol, huniq⟩, hmain⟩ := optimal_embeddings_symmetric colorMixEnum hy hmd hEW hEH hnr
  obtain ⟨hγ_pos, _, _, ⟨U, V, hU, hV, hC⟩, hiff⟩ := hmain α hsol
  let Q := (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (Fin.castLE (by omega : 2 ≤ d))
  have hmin₀ : IsGlobalMinimizer Y E_W E_H
      (Real.sqrt (E_W / ((3 : ℝ) - 1)) • (U * Qᵀ))
      (-Real.sqrt (E_H / ((3 : ℝ) - 1)) • (Q * Vᵀ)) :=
    (hiff U V hU hV hC _ _).mpr ⟨Q, submatrix_one_transpose_mul_self (by omega : 2 ≤ d), rfl, rfl⟩
  have hetf₀ : IsGeneralSimplexETF (Real.sqrt (E_W / ((3 : ℝ) - 1)) • (U * Qᵀ)) :=
    (embedding_products_structure_symmetric colorMixEnum hy hmd hEW hEH hnr hsol hmin₀).2.2.2
  have hα_swap : α 1 = α 2 := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let α' : Fin 3 → ℝ := α ∘ σ
    have hy_σ : y ∘ σ = y := by
      ext i; fin_cases i
      · have h0 : σ 0 = 0 := by decide
        simp [h0, y]
      · have h1 : σ 1 = 2 := by decide
        simp [h1, y]
      · have h2 : σ 2 = 1 := by decide
        simp [h2, y]
    have hsol' : IsSingleAlphaSystemSol E_W E_H (Nat.factorial 3 : ℝ) y α' := by
      rw [isSingleAlphaSystemSol_iff] at hsol ⊢
      have hsum_α' : ∑ i : Fin 3, α' i = ∑ i : Fin 3, α i := Equiv.sum_comp σ α
      have hlog_α' : ∑ r : Fin 3, Real.log (α' r) = ∑ r : Fin 3, Real.log (α r) :=
        Equiv.sum_comp σ fun r ↦ Real.log (α r)
      have hsq_α' : ∑ i : Fin 3, (α' i - y i) ^ 2 = ∑ i : Fin 3, (α i - y i) ^ 2 := by
        have hfun : (fun i : Fin 3 ↦ (α' i - y i) ^ 2) = fun i ↦ (α (σ i) - y (σ i)) ^ 2 := by
          ext i; rw [show y (σ i) = (y ∘ σ) i from rfl, hy_σ]; rfl
        rw [hfun]; exact Equiv.sum_comp σ fun i ↦ (α i - y i) ^ 2
      refine ⟨⟨fun i ↦ hsol.1.1 (σ i), hsum_α'.trans hsol.1.2⟩, fun i ↦ ?_⟩
      have hi := hsol.2 (σ i)
      have hy_i : y (σ i) = y i := congrFun hy_σ i
      dsimp only [α'] at hsq_α' hlog_α' ⊢
      rw [hsq_α', hlog_α', ← hy_i]
      exact hi
    have heq := congrFun (huniq α' hsol') 1
    simpa [α', σ] using heq.symm
  let δ : ℝ := α 1
  have hδ_pos : 0 < δ := hsol.1.1 1
  have hα0 : α 0 - 1 = -(2 * δ) := by
    have hsum : α 0 + α 1 + α 2 = 1 := by simpa [Fin.sum_univ_three] using hsol.1.2
    dsimp only [δ]; linarith
  have hv_apply (i : Fin 3) : α i - y i = if i = 0 then -(2 * δ) else δ := by
    fin_cases i
    · simpa [y] using hα0
    · simp [y, δ]
    · simp [y, ← hα_swap, δ]
  have hγ_sq : gammaSingle (Nat.factorial 3 : ℝ) y α ^ 2 = 18 * δ ^ 2 := by
    rw [gammaSingle_eq_gammaMulti_one (by decide : 2 ≤ 3) (by positivity), gammaMulti_def,
      Fin.sum_univ_one]
    have hsum_sq : ∑ i : Fin 3, (α i - y i) ^ 2 = 6 * δ ^ 2 := by
      rw [Fin.sum_univ_three, hv_apply 0, hv_apply 1, hv_apply 2]; norm_num; ring
    rw [hsum_sq, Real.sq_sqrt (by positivity)]; norm_num; ring
  let C := (orbitMatrix (G := Equiv.Perm (Fin 3)) α).submatrix id colorMixEnum - Y
  have hC_apply (i : Fin 3) (j : Fin (Nat.factorial 3)) :
      C i j = if i = (colorMixEnum j) 0 then -(2 * δ) else δ := by
    have hiff_zero : (colorMixEnum j)⁻¹ • i = (0 : Fin 3) ↔ i = (colorMixEnum j) 0 := by
      rw [inv_smul_eq_iff, Equiv.Perm.smul_def, eq_comm]
    simpa only [C, Y, Matrix.sub_apply, Matrix.submatrix_apply, id_eq, orbitMatrix_apply,
      permActionVec_apply, hiff_zero] using hv_apply ((colorMixEnum j)⁻¹ • i)
  have hCtC_apply (j₁ j₂ : Fin (Nat.factorial 3)) :
      (Cᵀ * C) j₁ j₂ = if (colorMixEnum j₁) 0 = (colorMixEnum j₂) 0 then 6 * δ ^ 2
        else -(3 * δ ^ 2) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, hC_apply, Fin.sum_univ_three]
    generalize (colorMixEnum j₁) 0 = a; generalize (colorMixEnum j₂) 0 = b
    fin_cases a <;> fin_cases b <;> simp <;> ring
  refine ⟨hy, hnr, ⟨_, _, hmin₀, hetf₀⟩, fun WStar HStar hmin ↦ ?_⟩
  obtain ⟨_, hHH, _, _⟩ :=
    embedding_products_structure_symmetric colorMixEnum hy hmd hEW hEH hnr hsol hmin
  have hHH_entry (j₁ j₂ : Fin (Nat.factorial 3)) :
      (HStarᵀ * HStar) j₁ j₂ =
        if (colorMixEnum j₁) 0 = (colorMixEnum j₂) 0 then E_H / 6 else -E_H / 12 := by
    have hij := congrFun (congrFun hHH j₁) j₂
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    rw [hij, hγ_sq, hCtC_apply]
    have hδ2_ne : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ_pos.ne'
    split_ifs <;> field_simp [hδ2_ne] <;> ring
  refine ⟨Matrix.ext fun j₁ j₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩
  · rw [hHH_entry, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      colorMixGramPattern_apply, Matrix.allOnesMatrix_apply, smul_eq_mul, smul_eq_mul, mul_one]
    split_ifs <;> ring
  · rw [hHH_entry, colorMixGramPattern_apply]
    split_ifs <;> simp

end ColorMixAndWitness

end Papers.arxiv_2605_12756
