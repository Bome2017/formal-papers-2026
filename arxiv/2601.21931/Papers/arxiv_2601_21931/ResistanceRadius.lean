module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Ignacio Echave-Sustaeta
   Rodríguez, Frank Röttger, "Extremal conditional independence for Hüsler-Reiss distributions
   via modular functions", arXiv:2601.21931, https://arxiv.org/abs/2601.21931. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21931.Defs
public import Papers.arxiv_2601_21931.Preliminaries
public import Papers.arxiv_2601_21931.Elliptope
import PaperLib.LinearAlgebra.Matrix.MMatrix
import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Resistance Radius $\sigma^2$: Marginalization and Representations (Section 4.1)

This module formalizes Section 4.1 of Devriendt, Echave-Sustaeta Rodríguez, and Röttger,
"Extremal conditional independence for Hüsler–Reiss distributions via modular functions":

1. **Explicit formulas for $\mathbf{p}$ and $\sigma^2$, singletons, and pairs**:
   invertibility of $\Gamma$ for $d \ge 2$, explicit inverse-variogram formulas for
   $\mathbf{p}$ and $\sigma^2$, singleton and pair evaluations, and reconstruction of $\Gamma$
   from $\sigma^2$.
2. **Kron reduction (Proposition 4.1) and marginal closure of $\mathrm{EMTP}_2$ / curvature
   (Proposition 4.2)**: bundled Kron reduction, nonsingular M-matrix property of proper principal
   submatrices of $\Theta$, nonnegativity of their inverses, and closure of $\mathrm{EMTP}_2$,
   $\mathbf{p} \ge 0$, and $\mathbf{p} > 0$ under marginalization.
3. **Equivalent representations of $\sigma^2(I)$ (Lemma 4.3)**:
   determinant quotient (i), half-space exponent-density integral (ii), variational maximum (iii),
   sharp repaired quadratic-difference sum with coefficient $-1/8$ plus a `Fin 2` counterexample
   to the literal $-1/4$ constant (iv), and trace formula (v).

Submodularity and the modularity characterization of extremal conditional independence
(Section 4.2: Theorem 4.4, Example 4, Corollary 4.5) are formalized in
`Papers.arxiv_2601_21931.ResistanceModularity`.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2601_21931

/-! ### Reindexing lemmas for Cayley–Menger invariants -/

private lemma inv_cayleyMenger_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (Γ : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (cayleyMenger (Γ.submatrix e e))⁻¹ =
      ((cayleyMenger Γ)⁻¹).submatrix (Equiv.sumCongr e (Equiv.refl Unit))
        (Equiv.sumCongr e (Equiv.refl Unit)) := by
  have hcm : cayleyMenger (Γ.submatrix e e) =
      (cayleyMenger Γ).submatrix (Equiv.sumCongr e (Equiv.refl Unit))
        (Equiv.sumCongr e (Equiv.refl Unit)) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
  rw [hcm, Matrix.inv_submatrix_equiv]

/-- Invariance of the resistance radius under simultaneous row/column reindexing. -/
theorem resistanceRadius_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (Γ : Matrix ι ι ℝ) (e : κ ≃ ι) :
    resistanceRadius (Γ.submatrix e e) = resistanceRadius Γ := by
  rw [resistanceRadius_def, resistanceRadius_def, inv_cayleyMenger_submatrix_equiv]
  simp

/-- Equivariance of the precision matrix under simultaneous row/column reindexing. -/
theorem precisionMatrix_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (Γ : Matrix ι ι ℝ) (e : κ ≃ ι) (i j : κ) :
    precisionMatrix (Γ.submatrix e e) i j = precisionMatrix Γ (e i) (e j) := by
  rw [precisionMatrix_apply, precisionMatrix_apply, inv_cayleyMenger_submatrix_equiv]
  simp

/-- Marginal resistance radius of a marginal variogram coincides with the resistance radius of
the embedded subset. -/
theorem marginalSigmaSq_marginalVariogram {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) {I : Finset ι} (S' : Finset I) :
    marginalSigmaSq (marginalVariogram Γ I) S' =
      marginalSigmaSq Γ (S'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let emb : I ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let eqSub : ↥S' ≃ ↥(S'.map emb) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦
        ⟨(Finset.mem_map (f := emb).mp y.2).choose,
          (Finset.mem_map (f := emb).mp y.2).choose_spec.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact (Finset.mem_map (f := emb).mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2
      right_inv := fun y ↦ by
        apply Subtype.ext
        exact (Finset.mem_map (f := emb).mp y.2).choose_spec.2 }
  rw [marginalSigmaSq_def, marginalSigmaSq_def]
  have hvar : marginalVariogram (marginalVariogram Γ I) S' =
      (marginalVariogram Γ (S'.map emb)).submatrix eqSub eqSub := by
    ext a b; simp [eqSub]
  rw [hvar, resistanceRadius_submatrix_equiv]

/-- Invariance of the quadratic form $x^\top M^{-1} x$ under reindexing by an equivalence. -/
theorem dotProduct_submatrix_inv_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι ι ℝ) (e : κ ≃ ι) (x : ι → ℝ) :
    (x ∘ e) ⬝ᵥ ((M.submatrix e e)⁻¹ *ᵥ (x ∘ e)) = x ⬝ᵥ (M⁻¹ *ᵥ x) := by
  rw [Matrix.inv_submatrix_equiv]
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  trans (∑ k : κ, x (e k) * ∑ j : ι, M⁻¹ (e k) j * x j)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact e.sum_comp (fun j ↦ M⁻¹ (e k) j * x j)
  · exact e.sum_comp (fun i ↦ x i * ∑ j : ι, M⁻¹ i j * x j)

/-! ### 1. Explicit formulas for $\mathbf{p}$ and $\sigma^2$, singletons, and pairs -/

/-- Any variogram matrix on at least two coordinates has nonzero determinant. -/
theorem det_variogram_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    Γ.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hΓv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases horth : onesVec ι ⬝ᵥ v = 0
  · have hlt := hΓ.quad_neg hv horth
    rw [hΓv, dotProduct_zero] at hlt
    exact lt_irrefl 0 hlt
  · let y : ι → ℝ := (onesVec ι ⬝ᵥ v)⁻¹ • v
    have hy_mul : Γ *ᵥ y = (2 * (0 : ℝ)) • onesVec ι := by
      simp [y, mulVec_smul, hΓv]
    have hy_sum : onesVec ι ⬝ᵥ y = 1 := by
      dsimp only [y]
      rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ horth]
    have hrad0 : resistanceRadius Γ = 0 :=
      (eq_resistanceCurvature_and_resistanceRadius_of_mulVec hΓ hy_mul hy_sum).2
    exact (resistanceRadius_pos_of_two_le hcard hΓ).ne' hrad0

/-- Any variogram matrix on at least two coordinates is invertible. -/
theorem isUnit_variogram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    IsUnit Γ :=
  (Matrix.isUnit_iff_isUnit_det Γ).mpr (isUnit_iff_ne_zero.mpr (det_variogram_ne_zero hcard hΓ))

/-- Identity $\mathbf{1}^\top \Gamma^{-1} \mathbf{1} = (2\sigma^2)^{-1}$ for $d \ge 2$. -/
theorem onesVec_dotProduct_inv_variogram_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    onesVec ι ⬝ᵥ (Γ⁻¹ *ᵥ onesVec ι) = (2 * resistanceRadius Γ)⁻¹ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hunit : IsUnit Γ := isUnit_variogram hcard hΓ
  have hp_mul := congrArg (Γ⁻¹ *ᵥ ·) (variogram_mulVec_resistanceCurvature hΓ)
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Γ).mp hunit),
    one_mulVec, mulVec_smul] at hp_mul
  have hdot := congrArg (onesVec ι ⬝ᵥ ·) hp_mul
  rw [onesVec_dotProduct_resistanceCurvature hΓ, dotProduct_smul, smul_eq_mul] at hdot
  exact eq_inv_of_mul_eq_one_right hdot.symm

/-- Positivity $\mathbf{1}^\top \Gamma^{-1} \mathbf{1} > 0$ for any variogram on $d \ge 2$
coordinates. -/
theorem onesVec_dotProduct_inv_variogram_mulVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    0 < onesVec ι ⬝ᵥ (Γ⁻¹ *ᵥ onesVec ι) := by
  rw [onesVec_dotProduct_inv_variogram_mulVec hcard hΓ]
  exact inv_pos.mpr (by linarith [resistanceRadius_pos_of_two_le hcard hΓ])

/-- Explicit formula $\sigma^2 = \frac{1}{2}(\mathbf{1}^\top \Gamma^{-1} \mathbf{1})^{-1}$
for $d \ge 2$. -/
theorem resistanceRadius_eq_half_inv_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    resistanceRadius Γ = (1 / 2 : ℝ) * (onesVec ι ⬝ᵥ (Γ⁻¹ *ᵥ onesVec ι))⁻¹ := by
  rw [onesVec_dotProduct_inv_variogram_mulVec hcard hΓ, inv_inv]
  ring

/-- Explicit formula
$\mathbf{p} = (\mathbf{1}^\top \Gamma^{-1} \mathbf{1})^{-1} \Gamma^{-1} \mathbf{1}$
for $d \ge 2$. -/
theorem resistanceCurvature_eq_inv_variogram_mulVec_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    resistanceCurvature Γ =
      (onesVec ι ⬝ᵥ (Γ⁻¹ *ᵥ onesVec ι))⁻¹ • (Γ⁻¹ *ᵥ onesVec ι) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hunit : IsUnit Γ := isUnit_variogram hcard hΓ
  have hp_mul := congrArg (Γ⁻¹ *ᵥ ·) (variogram_mulVec_resistanceCurvature hΓ)
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Γ).mp hunit),
    one_mulVec, mulVec_smul] at hp_mul
  rw [onesVec_dotProduct_inv_variogram_mulVec hcard hΓ, inv_inv]
  exact hp_mul

/-- Marginal inverse-variogram formula for $\sigma^2(I)$ when $|I| \ge 2$. -/
theorem marginalSigmaSq_eq_half_inv_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : 2 ≤ I.card) :
    marginalSigmaSq Γ I =
      (1 / 2 : ℝ) *
        (onesVec I ⬝ᵥ ((marginalVariogram Γ I)⁻¹ *ᵥ onesVec I))⁻¹ := by
  rw [marginalSigmaSq_def]
  exact resistanceRadius_eq_half_inv_quadForm (by simpa using hI)
    (isVariogram_marginalVariogram hΓ I)

/-- Marginal inverse-variogram formula for $\mathbf{p}(I)$ when $|I| \ge 2$. -/
theorem marginalCurvature_eq_inv_variogram_mulVec_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : 2 ≤ I.card) :
    marginalCurvature Γ I =
      (onesVec I ⬝ᵥ ((marginalVariogram Γ I)⁻¹ *ᵥ onesVec I))⁻¹ •
        ((marginalVariogram Γ I)⁻¹ *ᵥ onesVec I) := by
  rw [marginalCurvature_def]
  exact resistanceCurvature_eq_inv_variogram_mulVec_div (by simpa using hI)
    (isVariogram_marginalVariogram hΓ I)

private lemma singleton_curvature_and_sigmaSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (i : ι) :
    marginalCurvature Γ {i} = (fun _ ↦ 1) ∧ marginalSigmaSq Γ {i} = 0 := by
  have : Nonempty ↥({i} : Finset ι) := ⟨⟨i, Finset.mem_singleton_self i⟩⟩
  have hΓi := isVariogram_marginalVariogram hΓ {i}
  rw [marginalCurvature_def, marginalSigmaSq_def]
  refine eq_resistanceCurvature_and_resistanceRadius_of_mulVec hΓi ?_ ?_
  · ext ⟨x, hx⟩
    have hxi : x = i := Finset.mem_singleton.mp hx
    subst hxi
    simp [mulVec, dotProduct, Finset.univ_unique, hΓ.diag_eq_zero]
  · simp [onesVec_dotProduct, Finset.univ_unique]

/-- Singleton resistance curvature: $\mathbf{p}(\{i\})_i = 1$. -/
theorem marginalCurvature_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (i : ι) :
    marginalCurvature Γ {i} ⟨i, Finset.mem_singleton_self i⟩ = 1 :=
  congrFun (singleton_curvature_and_sigmaSq hΓ i).1 ⟨i, Finset.mem_singleton_self i⟩

/-- Singleton resistance radius: $\sigma^2(\{i\}) = 0$. -/
theorem marginalSigmaSq_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (i : ι) :
    marginalSigmaSq Γ {i} = 0 :=
  (singleton_curvature_and_sigmaSq hΓ i).2

/-- Pair resistance radius: $\sigma^2(\{i, j\}) = \Gamma_{ij} / 4$ for $i \ne j$. -/
theorem marginalSigmaSq_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {i j : ι} (hij : i ≠ j) :
    marginalSigmaSq Γ {i, j} = Γ i j / 4 := by
  have : Nonempty ↥({i, j} : Finset ι) := ⟨⟨i, Finset.mem_insert_self i {j}⟩⟩
  have hΓij := isVariogram_marginalVariogram hΓ {i, j}
  let a : ↥({i, j} : Finset ι) := ⟨i, Finset.mem_insert_self i {j}⟩
  let b : ↥({i, j} : Finset ι) := ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  have hab : a ≠ b := fun h ↦ hij (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset ↥({i, j} : Finset ι)) = {a, b} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, a, b]
    exact Finset.mem_insert.mp hx |>.imp id Finset.mem_singleton.mp
  rw [marginalSigmaSq_def]
  refine (eq_resistanceCurvature_and_resistanceRadius_of_mulVec hΓij
    (p := fun _ ↦ (1 / 2 : ℝ)) (s := Γ i j / 4) ?_ ?_).2
  · ext ⟨x, hx⟩
    simp only [mulVec, dotProduct, huniv, Finset.sum_pair hab, marginalVariogram_apply,
      Pi.smul_apply, smul_eq_mul, onesVec_apply, a, b]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [hΓ.diag_eq_zero]; ring
    · rw [Finset.mem_singleton.mp hx', hΓ.diag_eq_zero, hΓ.apply_comm j i]; ring
  · simp only [onesVec_dotProduct, huniv, Finset.sum_pair hab]
    norm_num

/-- Reconstruction of every entry of $\Gamma$ from the pair resistance radii:
$\Gamma_{ij} = 4\,\sigma^2(\{i, j\})$. -/
theorem variogram_eq_four_mul_marginalSigmaSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (i j : ι) :
    Γ i j = 4 * marginalSigmaSq Γ {i, j} := by
  by_cases hij : i = j
  · subst hij
    rw [Finset.pair_eq_singleton, marginalSigmaSq_singleton hΓ i, hΓ.diag_eq_zero, mul_zero]
  · rw [marginalSigmaSq_pair hΓ hij]; ring

/-- The set function $I \mapsto \sigma^2(I)$ uniquely determines the variogram $\Gamma$. -/
theorem isVariogram_eq_of_marginalSigmaSq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ₁ Γ₂ : Matrix ι ι ℝ} (hΓ₁ : IsVariogram Γ₁) (hΓ₂ : IsVariogram Γ₂)
    (heq : ∀ I : Finset ι, I.Nonempty → marginalSigmaSq Γ₁ I = marginalSigmaSq Γ₂ I) :
    Γ₁ = Γ₂ := by
  ext i j
  rw [variogram_eq_four_mul_marginalSigmaSq hΓ₁ i j,
    variogram_eq_four_mul_marginalSigmaSq hΓ₂ i j,
    heq {i, j} ⟨i, Finset.mem_insert_self i {j}⟩]

/-! ### 2. Kron reduction (Proposition 4.1) and marginal closure (Proposition 4.2) -/

/-- **Proposition 4.1 (Kron reduction)**: bundled Schur-complement formulas for
$\Theta(I)$, $\mathbf{p}(I)$, and $\sigma^2(I)$ on any nonempty subset $I$. -/
theorem prop_resistanceKron {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty) :
    marginalPrecision Γ I =
        (precisionMatrix Γ).submatrix (Subtype.val : I → ι) Subtype.val -
          (precisionMatrix Γ).submatrix (Subtype.val : I → ι) (Subtype.val : ↥(Iᶜ) → ι) *
            ((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹ *
            (precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) (Subtype.val : I → ι) ∧
      marginalCurvature Γ I =
        (fun i : I ↦ resistanceCurvature Γ i.1) -
          ((precisionMatrix Γ).submatrix (Subtype.val : I → ι) (Subtype.val : ↥(Iᶜ) → ι) *
            ((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹) *ᵥ
            (fun j : ↥(Iᶜ) ↦ resistanceCurvature Γ j.1) ∧
      marginalSigmaSq Γ I =
        resistanceRadius Γ -
          (fun j : ↥(Iᶜ) ↦ resistanceCurvature Γ j.1) ⬝ᵥ
            (((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹ *ᵥ
              (fun j : ↥(Iᶜ) ↦ resistanceCurvature Γ j.1)) :=
  ⟨marginalPrecision_eq_schur hΓ hI, marginalCurvature_eq_schur hΓ hI,
    marginalSigmaSq_eq_schur hΓ hI⟩

/-- For an $\mathrm{EMTP}_2$ variogram, every proper principal submatrix of $\Theta(\Gamma)$ is a
nonsingular M-matrix. -/
theorem isNonsingularMMatrix_precisionMatrix_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ)
    {K : Finset ι} (hmiss : ∃ k : ι, k ∉ K) :
    ((precisionMatrix Γ).submatrix (Subtype.val : K → ι) Subtype.val).IsNonsingularMMatrix := by
  obtain ⟨k, hk⟩ := hmiss
  have : Nonempty ι := ⟨k⟩
  have hZ : ((precisionMatrix Γ).submatrix (Subtype.val : K → ι) Subtype.val).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro a b hab
    exact (isEMTP2_iff.mp hE) a.1 b.1 (Subtype.val_injective.ne hab)
  have hpd : ((precisionMatrix Γ).submatrix (Subtype.val : K → ι) Subtype.val).PosDef :=
    posDef_precisionMatrix_submatrix hΓ Subtype.val_injective ⟨k, by
      rintro ⟨a, ha⟩; exact hk (ha ▸ a.2)⟩
  exact Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, Matrix.isPMatrix_of_posDef hpd⟩

/-- Under $\mathrm{EMTP}_2$, the inverse of any proper principal submatrix of $\Theta(\Gamma)$ is
entrywise nonnegative. -/
theorem inv_precisionMatrix_submatrix_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ)
    {K : Finset ι} (hmiss : ∃ k : ι, k ∉ K) (a b : K) :
    0 ≤ (((precisionMatrix Γ).submatrix (Subtype.val : K → ι) Subtype.val)⁻¹) a b :=
  (isNonsingularMMatrix_precisionMatrix_submatrix hΓ hE hmiss).inv_apply_nonneg a b

/-- **Proposition 4.2 (part 1)**: every marginal of an $\mathrm{EMTP}_2$ Hüsler–Reiss distribution
is again $\mathrm{EMTP}_2$. -/
theorem isEMTP2_marginalVariogram {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ)
    {I : Finset ι} (hI : I.Nonempty) :
    IsEMTP2 (marginalVariogram Γ I) := by
  obtain ⟨k, hk⟩ := hI
  have hmiss : ∃ x : ι, x ∉ Iᶜ := ⟨k, by simp [hk]⟩
  have hinv_nn := inv_precisionMatrix_submatrix_nonneg hΓ hE hmiss
  rw [isEMTP2_iff]
  intro i j hij
  rw [← marginalPrecision_def, marginalPrecision_eq_schur hΓ ⟨k, hk⟩]
  simp only [Matrix.sub_apply, Matrix.mul_apply, submatrix_apply]
  have hij_le : precisionMatrix Γ i.1 j.1 ≤ 0 :=
    (isEMTP2_iff.mp hE) i.1 j.1 (Subtype.val_injective.ne hij)
  have hsum_nn : 0 ≤ ∑ b : ↥(Iᶜ),
      (∑ a : ↥(Iᶜ), precisionMatrix Γ i.1 a.1 *
        (((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹) a b) *
        precisionMatrix Γ b.1 j.1 := by
    refine Finset.sum_nonneg fun b _ ↦ ?_
    have hbj : precisionMatrix Γ b.1 j.1 ≤ 0 :=
      (isEMTP2_iff.mp hE) b.1 j.1 (fun h ↦ Finset.mem_compl.mp b.2 (h ▸ j.2))
    have hrow : ∑ a : ↥(Iᶜ), precisionMatrix Γ i.1 a.1 *
        (((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹) a b ≤ 0 := by
      refine Finset.sum_nonpos fun a _ ↦ ?_
      have hia : precisionMatrix Γ i.1 a.1 ≤ 0 :=
        (isEMTP2_iff.mp hE) i.1 a.1 (fun h ↦ Finset.mem_compl.mp a.2 (h ▸ i.2))
      exact mul_nonpos_of_nonpos_of_nonneg hia (hinv_nn a b)
    exact mul_nonneg_of_nonpos_of_nonpos hrow hbj
  linarith

/-- Under $\mathrm{EMTP}_2$ and $\mathbf{p} \ge 0$, marginalization cannot decrease resistance
curvature: $\mathbf{p}_i \le \mathbf{p}(I)_i$ for all $i \in I$. -/
theorem resistanceCurvature_le_marginalCurvature_of_isEMTP2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ)
    (hp : ∀ i : ι, 0 ≤ resistanceCurvature Γ i) {I : Finset ι} (hI : I.Nonempty) (i : I) :
    resistanceCurvature Γ i.1 ≤ marginalCurvature Γ I i := by
  obtain ⟨k, hk⟩ := hI
  have hmiss : ∃ x : ι, x ∉ Iᶜ := ⟨k, by simp [hk]⟩
  have hinv_nn := inv_precisionMatrix_submatrix_nonneg hΓ hE hmiss
  rw [marginalCurvature_eq_schur hΓ ⟨k, hk⟩]
  simp only [Pi.sub_apply, mulVec, dotProduct, Matrix.mul_apply, submatrix_apply]
  have hsum_np : ∑ b : ↥(Iᶜ),
      (∑ a : ↥(Iᶜ), precisionMatrix Γ i.1 a.1 *
        (((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹) a b) *
        resistanceCurvature Γ b.1 ≤ 0 := by
    refine Finset.sum_nonpos fun b _ ↦ ?_
    have hrow : ∑ a : ↥(Iᶜ), precisionMatrix Γ i.1 a.1 *
        (((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹) a b ≤ 0 := by
      refine Finset.sum_nonpos fun a _ ↦ ?_
      have hia : precisionMatrix Γ i.1 a.1 ≤ 0 :=
        (isEMTP2_iff.mp hE) i.1 a.1 (fun h ↦ Finset.mem_compl.mp a.2 (h ▸ i.2))
      exact mul_nonpos_of_nonpos_of_nonneg hia (hinv_nn a b)
    exact mul_nonpos_of_nonpos_of_nonneg hrow (hp b.1)
  linarith

/-- **Proposition 4.2 (part 2, nonnegative case)**: if $\Gamma$ is $\mathrm{EMTP}_2$ with
$\mathbf{p} \ge 0$, then every marginal satisfies $\mathbf{p}(I) \ge 0$. -/
theorem marginalCurvature_nonneg_of_isEMTP2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ)
    (hp : ∀ i : ι, 0 ≤ resistanceCurvature Γ i) {I : Finset ι} (hI : I.Nonempty) (i : I) :
    0 ≤ marginalCurvature Γ I i :=
  le_trans (hp i.1) (resistanceCurvature_le_marginalCurvature_of_isEMTP2 hΓ hE hp hI i)

/-- **Proposition 4.2 (part 2, strictly positive case)**: if $\Gamma$ is $\mathrm{EMTP}_2$ with
$\mathbf{p} > 0$, then every marginal satisfies $\mathbf{p}(I) > 0$. -/
theorem marginalCurvature_pos_of_isEMTP2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (hE : IsEMTP2 Γ)
    (hp : ∀ i : ι, 0 < resistanceCurvature Γ i) {I : Finset ι} (hI : I.Nonempty) (i : I) :
    0 < marginalCurvature Γ I i :=
  lt_of_lt_of_le (hp i.1)
    (resistanceCurvature_le_marginalCurvature_of_isEMTP2 hΓ hE (fun j ↦ (hp j).le) hI i)

/-! ### 3. Equivalent representations of $\sigma^2(I)$ (Lemma 4.3) -/

/-- Determinant quotient formula for the resistance radius on the full index set:
$\sigma^2 = \det(-\Gamma / 2) / \det(\mathrm{CM}(\Gamma))$. -/
theorem resistanceRadius_eq_det_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) :
    resistanceRadius Γ = (-(1 / 2 : ℝ) • Γ).det / (cayleyMenger Γ).det := by
  rw [resistanceRadius_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  have hupd : (cayleyMenger Γ).updateRow (Sum.inr ()) (Pi.single (Sum.inr ()) (1 : ℝ)) =
      Matrix.fromBlocks (-(1 / 2 : ℝ) • Γ) (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 1 := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [Matrix.updateRow_apply]
  rw [hupd, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, inv_mul_eq_div]

/-- **Lemma 4.3(i)**: $\sigma^2(I) = \det(-\Gamma_{I,I}/2) / \det(\mathrm{CM}(\Gamma_{I,I}))$. -/
theorem marginalSigmaSq_eq_det_div {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (I : Finset ι) :
    marginalSigmaSq Γ I =
      (-(1 / 2 : ℝ) • marginalVariogram Γ I).det / (cayleyMenger (marginalVariogram Γ I)).det := by
  rw [marginalSigmaSq_def]
  exact resistanceRadius_eq_det_div (marginalVariogram Γ I)

/-- **Lemma 4.3(i)** (factored form):
$\sigma^2(I) = (-1/2)^{|I|} \det(\Gamma_{I,I}) / \det(\mathrm{CM}(\Gamma_{I,I}))$. -/
theorem marginalSigmaSq_eq_neg_half_pow_mul_det_div {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (I : Finset ι) :
    marginalSigmaSq Γ I =
      (-(1 / 2 : ℝ)) ^ I.card *
        ((marginalVariogram Γ I).det / (cayleyMenger (marginalVariogram Γ I)).det) := by
  rw [marginalSigmaSq_eq_det_div Γ I, Matrix.det_smul, Fintype.card_coe, mul_div_assoc]

/-! #### Lemma 4.3(ii): Half-space integral of the Hüsler–Reiss exponent density -/

private lemma quadForm_precisionMatrix_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (k₀ : ι) (c : ℝ)
    (w : {i : ι // i ≠ k₀} → ℝ) :
    let y : ι → ℝ := fun i ↦ if h : i = k₀ then c else w ⟨i, h⟩ + c
    y ⬝ᵥ (precisionMatrix Γ *ᵥ y) =
      w ⬝ᵥ ((precisionMatrix Γ).submatrix
        (Subtype.val : {i : ι // i ≠ k₀} → ι) Subtype.val *ᵥ w) := by
  intro y
  have : Nonempty ι := ⟨k₀⟩
  let z : ι → ℝ := fun i ↦ if h : i = k₀ then 0 else w ⟨i, h⟩
  have hy_eq : y = z + c • onesVec ι := by
    ext i
    by_cases h : i = k₀ <;> simp [y, z, h]
  have hmul : precisionMatrix Γ *ᵥ y = precisionMatrix Γ *ᵥ z := by
    rw [hy_eq, mulVec_add, mulVec_smul, precisionMatrix_mulVec_onesVec hΓ, smul_zero, add_zero]
  have hdot : y ⬝ᵥ (precisionMatrix Γ *ᵥ z) = z ⬝ᵥ (precisionMatrix Γ *ᵥ z) := by
    have horth : onesVec ι ⬝ᵥ (precisionMatrix Γ *ᵥ z) = 0 := by
      rw [dotProduct_mulVec, onesVec_vecMul_precisionMatrix hΓ, zero_dotProduct]
    rw [hy_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, horth, mul_zero, add_zero]
  rw [hmul, hdot]
  have hsum_z : ∀ f : ι → ℝ, (∑ i : ι, z i * f i) = ∑ i : {i : ι // i ≠ k₀}, w i * f i.1 := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ i = k₀)]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : ι ↦ i = k₀), z i * f i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp [z, (Finset.mem_filter.mp hi).2]
    rw [h1, zero_add]
    refine Finset.sum_bij (fun (i : ι) (hi : i ∈ Finset.univ.filter (fun i : ι ↦ ¬ i = k₀)) ↦
        (⟨i, (Finset.mem_filter.mp hi).2⟩ : {i : ι // i ≠ k₀}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun i hi ↦ ?_)
    have hne : i ≠ k₀ := (Finset.mem_filter.mp hi).2
    simp [z, hne]
  simp only [dotProduct, mulVec, submatrix_apply]
  rw [hsum_z]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp_rw [mul_comm (precisionMatrix Γ i.1 _)]
  exact hsum_z (fun j ↦ precisionMatrix Γ i.1 j)

private lemma dotProduct_curvature_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (k₀ : ι) (c : ℝ)
    (w : {i : ι // i ≠ k₀} → ℝ) :
    let y : ι → ℝ := fun i ↦ if h : i = k₀ then c else w ⟨i, h⟩ + c
    y ⬝ᵥ resistanceCurvature Γ = c + ∑ j : {i : ι // i ≠ k₀}, w j * resistanceCurvature Γ j.1 := by
  intro y
  have : Nonempty ι := ⟨k₀⟩
  let z : ι → ℝ := fun i ↦ if h : i = k₀ then 0 else w ⟨i, h⟩
  have hy_eq : y = z + c • onesVec ι := by
    ext i
    by_cases h : i = k₀ <;> simp [y, z, h]
  rw [hy_eq, add_dotProduct, smul_dotProduct, smul_eq_mul,
    onesVec_dotProduct_resistanceCurvature hΓ, mul_one, add_comm]
  congr 1
  simp only [dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ i = k₀)]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : ι ↦ i = k₀),
      z i * resistanceCurvature Γ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [z, (Finset.mem_filter.mp hi).2]
  rw [h1, zero_add]
  refine Finset.sum_bij (fun (i : ι) (hi : i ∈ Finset.univ.filter (fun i : ι ↦ ¬ i = k₀)) ↦
      (⟨i, (Finset.mem_filter.mp hi).2⟩ : {i : ι // i ≠ k₀}))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ _ a₂ _ h ↦ congrArg Subtype.val h)
    (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun i hi ↦ ?_)
  have hne : i ≠ k₀ := (Finset.mem_filter.mp hi).2
  simp [z, hne]

private lemma hrExponentDensity_shift_eq_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (k₀ : ι) (u : ℝ)
    (w : {i : ι // i ≠ k₀} → ℝ) :
    let c : ℝ := u - ∑ j : {i : ι // i ≠ k₀}, w j * resistanceCurvature Γ j.1
    let y : ι → ℝ := fun i ↦ if h : i = k₀ then c else w ⟨i, h⟩ + c
    hrExponentDensity Γ y =
      Real.exp (-u - resistanceRadius Γ / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 (sigmaK Γ k₀) (WithLp.toLp 2 w) := by
  intro c y
  rw [hrExponentDensity_eq_precisionMatrix hΓ k₀ y,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hquad := quadForm_precisionMatrix_shift hΓ k₀ c w
  have hlin : resistanceCurvature Γ ⬝ᵥ y = u := by
    rw [dotProduct_comm, dotProduct_curvature_shift hΓ k₀ c w]
    dsimp only [c]; ring
  rw [hquad, hlin, precisionMatrix_submatrix_ne_eq_inv_sigmaK hΓ k₀]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet_pos : 0 < (sigmaK Γ k₀).det := (posDef_sigmaK hΓ k₀).det_pos
  have hcard : 1 - (Fintype.card ι : ℤ) = -(Fintype.card {i : ι // i ≠ k₀} : ℤ) := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨k₀⟩
    have hcompl : Fintype.card {i : ι // i ≠ k₀} = Fintype.card ι - 1 := by
      simp
    omega
  have hsqrt : Real.sqrt ((2 * Real.pi) ^ (1 - (Fintype.card ι : ℤ)) * ((sigmaK Γ k₀)⁻¹).det) =
      (2 * Real.pi) ^ (-(Fintype.card {i : ι // i ≠ k₀} : ℝ) / 2) *
        (sigmaK Γ k₀).det ^ (-(1 : ℝ) / 2) := by
    rw [hcard, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Real.sqrt_mul (zpow_nonneg h2pi_pos.le _)]
    congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul h2pi_pos.le]
      congr 1; push_cast; ring
    · rw [Real.sqrt_eq_rpow, Real.inv_rpow hdet_pos.le, ← Real.rpow_neg hdet_pos.le]
      congr 1; ring
  have hinner :
      inner ℝ (WithLp.toLp 2 w - 0) ((sigmaK Γ k₀)⁻¹.toEuclideanLin (WithLp.toLp 2 w - 0)) =
        w ⬝ᵥ ((sigmaK Γ k₀)⁻¹ *ᵥ w) := by
    rw [sub_zero, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]; rfl
  rw [hsqrt, hinner]
  have hexp :
      Real.exp (-(1 / 2 : ℝ) * (w ⬝ᵥ ((sigmaK Γ k₀)⁻¹ *ᵥ w) + 2 * u + resistanceRadius Γ)) =
        Real.exp (-u - resistanceRadius Γ / 2) *
          Real.exp (-(w ⬝ᵥ ((sigmaK Γ k₀)⁻¹ *ᵥ w)) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

private lemma lintegral_multivariateGaussianPDF_toLp {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosDef) :
    ∫⁻ w : κ → ℝ, TauCeti.Probability.multivariateGaussianPDF 0 S (WithLp.toLp 2 w) = 1 := by
  have hmp : MeasurePreserving (WithLp.toLp (p := 2) (V := κ → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp κ
  have hmeas : Measurable (TauCeti.Probability.multivariateGaussianPDF 0 S) :=
    TauCeti.Probability.measurable_multivariateGaussianPDF 0 S
  have h1 : (∫⁻ w : κ → ℝ, TauCeti.Probability.multivariateGaussianPDF 0 S (WithLp.toLp 2 w)) =
      ∫⁻ x : EuclideanSpace ℝ κ, TauCeti.Probability.multivariateGaussianPDF 0 S x := by
    rw [← hmp.lintegral_comp hmeas]
  rw [h1]
  have hdens := congrArg (fun μ : Measure (EuclideanSpace ℝ κ) ↦ μ Set.univ)
    (TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0)
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hdens
  exact hdens.symm

/-- Half-space integral of the Hüsler–Reiss exponent measure density:
$\int_{\mathbf{y}^\top \mathbf{p} > 0} \lambda(\mathbf{y})\,d\mathbf{y} = e^{-\sigma^2/2}$. -/
theorem setIntegral_hrExponentDensity_halfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    ∫ y in {y : ι → ℝ | 0 < y ⬝ᵥ resistanceCurvature Γ}, hrExponentDensity Γ y =
      Real.exp (-resistanceRadius Γ / 2) := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  let S : Set (ι → ℝ) := {y : ι → ℝ | 0 < y ⬝ᵥ resistanceCurvature Γ}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous fun y : ι → ℝ ↦ y ⬝ᵥ resistanceCurvature Γ := by
      simp only [dotProduct]
      fun_prop
    exact measurableSet_lt continuous_const.measurable hcont.measurable
  have hdens_meas : Measurable (hrExponentDensity Γ) := by
    have heq : hrExponentDensity Γ = fun y ↦
        Real.sqrt ((2 * Real.pi) ^ (1 - (Fintype.card ι : ℤ)) *
            ((precisionMatrix Γ).submatrix (Subtype.val : {i : ι // i ≠ k₀} → ι)
              Subtype.val).det) *
          Real.exp (-(1 / 2 : ℝ) *
            (y ⬝ᵥ (precisionMatrix Γ *ᵥ y) + 2 * (resistanceCurvature Γ ⬝ᵥ y) +
              resistanceRadius Γ)) :=
      funext (hrExponentDensity_eq_precisionMatrix hΓ k₀)
    have hcont : Continuous (hrExponentDensity Γ) := by
      rw [heq]
      simp only [dotProduct, mulVec]
      fun_prop
    exact hcont.measurable
  -- Coordinate split `e : (ι → ℝ) ≃ᵐ ℝ × ({i // i ≠ k₀} → ℝ)` preserving Lebesgue measure
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i = k₀)
  let e2 := MeasurableEquiv.piUnique (fun _ : {i : ι // i = k₀} ↦ ℝ)
  let e : (ι → ℝ) ≃ᵐ ℝ × ({i : ι // i ≠ k₀} → ℝ) :=
    e1.trans (e2.prodCongr (MeasurableEquiv.refl _))
  have he2_mp : MeasurePreserving (e2.prodCongr (MeasurableEquiv.refl ({i : ι // ¬ i = k₀} → ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasureTheory.volume_preserving_piUnique (fun _ : {i : ι // i = k₀} ↦ ℝ)).prod
      (MeasurePreserving.id volume)
  have he1_mp : MeasurePreserving e1 volume volume := by
    convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i = k₀)
  have he_mp : MeasurePreserving e volume volume := he2_mp.comp he1_mp
  have he_symm : ∀ (c : ℝ) (z : {i : ι // i ≠ k₀} → ℝ) (i : ι),
      e.symm (c, z) i = if h : i = k₀ then c else z ⟨i, h⟩ := by
    intro c z i
    change e1.symm (e2.symm c, z) i = _
    by_cases h : i = k₀ <;> simp [e1, e2, h]
  -- Compute the Lebesgue integral via Tonelli + two translation invariances
  let F : (ι → ℝ) → ℝ≥0∞ := S.indicator (fun y ↦ ENNReal.ofReal (hrExponentDensity Γ y))
  have hF_meas : Measurable F := hdens_meas.ennreal_ofReal.indicator hS_meas
  have hlint : ∫⁻ y in S, ENNReal.ofReal (hrExponentDensity Γ y) =
      ENNReal.ofReal (Real.exp (-resistanceRadius Γ / 2)) := by
    rw [← lintegral_indicator hS_meas]
    change ∫⁻ y, F y = _
    rw [← he_mp.symm.lintegral_comp hF_meas]
    have hcomp_meas : Measurable (fun p : ℝ × ({i : ι // i ≠ k₀} → ℝ) ↦ F (e.symm p)) :=
      hF_meas.comp e.symm.measurable
    rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hcomp_meas.aemeasurable]
    -- Translate inner variable `z ↦ z + const c`
    have hshift1 : ∀ c : ℝ,
        (∫⁻ z : {i : ι // i ≠ k₀} → ℝ, F (e.symm (c, z))) =
          ∫⁻ w : {i : ι // i ≠ k₀} → ℝ, F (e.symm (c, w + fun _ ↦ c)) := fun c ↦
      (MeasureTheory.lintegral_add_right_eq_self (fun z ↦ F (e.symm (c, z))) (fun _ ↦ c)).symm
    simp_rw [hshift1]
    -- Swap integrals by Tonelli
    have hmeas_shifted :
        Measurable (Function.uncurry fun (c : ℝ) (w : {i : ι // i ≠ k₀} → ℝ) ↦
          F (e.symm (c, w + fun _ ↦ c))) := by
      refine hF_meas.comp (e.symm.measurable.comp ?_)
      refine measurable_fst.prodMk (measurable_snd.add ?_)
      exact measurable_pi_iff.mpr fun _ ↦ measurable_fst
    rw [MeasureTheory.lintegral_lintegral_swap hmeas_shifted.aemeasurable]
    -- Translate inner variable `c ↦ u - ∑ w_j p_j`
    have hinner_eq : ∀ w : {i : ι // i ≠ k₀} → ℝ,
        (∫⁻ c : ℝ, F (e.symm (c, w + fun _ ↦ c))) =
          ENNReal.ofReal (Real.exp (-resistanceRadius Γ / 2)) *
            TauCeti.Probability.multivariateGaussianPDF 0 (sigmaK Γ k₀) (WithLp.toLp 2 w) := by
      intro w
      let shift : ℝ := ∑ j : {i : ι // i ≠ k₀}, w j * resistanceCurvature Γ j.1
      rw [← MeasureTheory.lintegral_sub_right_eq_self
        (fun c : ℝ ↦ F (e.symm (c, w + fun _ ↦ c))) shift]
      have hpoint : ∀ u : ℝ,
          F (e.symm (u - shift, w + fun _ ↦ (u - shift))) =
            (Set.Ioi (0 : ℝ)).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-u))) u *
              (ENNReal.ofReal (Real.exp (-resistanceRadius Γ / 2)) *
                TauCeti.Probability.multivariateGaussianPDF 0 (sigmaK Γ k₀)
                  (WithLp.toLp 2 w)) := by
        intro u
        have hy_eq : e.symm (u - shift, w + fun _ ↦ (u - shift)) =
            fun i ↦ if h : i = k₀ then u - shift else w ⟨i, h⟩ + (u - shift) := by
          ext i; rw [he_symm]; by_cases h : i = k₀ <;> simp [h]
        have hmem : e.symm (u - shift, w + fun _ ↦ (u - shift)) ∈ S ↔ u ∈ Set.Ioi (0 : ℝ) := by
          simp only [S, Set.mem_ofPred_eq, Set.mem_Ioi, hy_eq,
            dotProduct_curvature_shift hΓ k₀ (u - shift) w, shift]
          constructor <;> intro h <;> linarith
        by_cases hu : u ∈ Set.Ioi (0 : ℝ)
        · have hyS : e.symm (u - shift, w + fun _ ↦ (u - shift)) ∈ S := hmem.mpr hu
          dsimp only [F]
          rw [Set.indicator_of_mem hyS, Set.indicator_of_mem hu, hy_eq,
            hrExponentDensity_shift_eq_gaussian hΓ k₀ u w,
            TauCeti.Probability.multivariateGaussianPDF_def]
          have hexp_split : Real.exp (-u - resistanceRadius Γ / 2) =
              Real.exp (-u) * Real.exp (-resistanceRadius Γ / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          dsimp only
          rw [hexp_split, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le,
            ENNReal.ofReal_mul (Real.exp_pos _).le]
        · have hyS : e.symm (u - shift, w + fun _ ↦ (u - shift)) ∉ S := fun h ↦ hu (hmem.mp h)
          simp [F, Set.indicator_of_notMem hyS, Set.indicator_of_notMem hu]
      simp_rw [hpoint]
      have hmeas_ind : Measurable
          ((Set.Ioi (0 : ℝ)).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-u)))) :=
        (Measurable.ennreal_ofReal (Real.continuous_exp.comp continuous_neg).measurable).indicator
          measurableSet_Ioi
      rw [lintegral_mul_const _ hmeas_ind]
      have hexp_int :
          (∫⁻ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-u))) u) =
            1 := by
        rw [lintegral_indicator measurableSet_Ioi,
          ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0 |>.congr_fun
              (fun x _ ↦ by simp) measurableSet_Ioi)
            (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le),
          integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
      rw [hexp_int, one_mul]
    simp_rw [hinner_eq]
    have hmeas_pdf : Measurable (fun w : {i : ι // i ≠ k₀} → ℝ ↦
        TauCeti.Probability.multivariateGaussianPDF 0 (sigmaK Γ k₀) (WithLp.toLp 2 w)) :=
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 (sigmaK Γ k₀)).comp
        (PiLp.volume_preserving_toLp {i : ι // i ≠ k₀}).measurable
    rw [lintegral_const_mul _ hmeas_pdf,
      lintegral_multivariateGaussianPDF_toLp (posDef_sigmaK hΓ k₀), mul_one]
  -- Convert `lintegral` back to Bochner `setIntegral`
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ (hrExponentDensity_pos hΓ y).le)
    hdens_meas.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Lemma 4.3(ii)**:
$\sigma^2(I) = -2 \log \int_{\mathbf{y}_I^\top \mathbf{p}(I) > 0}
\lambda_I(\mathbf{y}_I)\,d\mathbf{y}_I$. -/
theorem marginalSigmaSq_eq_neg_two_log_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty) :
    marginalSigmaSq Γ I =
      -2 * Real.log
        (∫ y in {y : I → ℝ | 0 < y ⬝ᵥ marginalCurvature Γ I}, hrMarginalDensity Γ I y) := by
  have : Nonempty I := hI.coe_sort
  have hΓI := isVariogram_marginalVariogram hΓ I
  have hint := setIntegral_hrExponentDensity_halfspace hΓI
  simp only [hrMarginalDensity_def, marginalCurvature_def, marginalSigmaSq_def]
  rw [hint, Real.log_exp]
  ring

/-! #### Lemma 4.3(iii)–(v): Variational maximum, repaired difference sum, and trace -/

/-- **Lemma 4.3(iii)** (attained maximum):
$\sigma^2(I)$ is the greatest element of
$\{\frac{1}{2}\mathbf{x}^\top \Gamma_{I,I} \mathbf{x} : \mathbf{1}^\top \mathbf{x} = 1\}$. -/
theorem marginalSigmaSq_isGreatest_half_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty) :
    IsGreatest
      {r : ℝ | ∃ x : I → ℝ, onesVec I ⬝ᵥ x = 1 ∧
        r = (1 / 2 : ℝ) * (x ⬝ᵥ (marginalVariogram Γ I *ᵥ x))}
      (marginalSigmaSq Γ I) := by
  have : Nonempty I := hI.coe_sort
  have hΓI := isVariogram_marginalVariogram hΓ I
  rw [marginalSigmaSq_def]
  refine ⟨⟨resistanceCurvature (marginalVariogram Γ I),
    onesVec_dotProduct_resistanceCurvature hΓI, (half_quad_resistanceCurvature hΓI).symm⟩, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact half_quad_le_resistanceRadius hΓI hx

/-- **Lemma 4.3(iii)** (`sSup` form):
$\sigma^2(I) = \sup \{\frac{1}{2}\mathbf{x}^\top \Gamma_{I,I} \mathbf{x} :
\mathbf{1}^\top \mathbf{x} = 1\}$. -/
theorem marginalSigmaSq_eq_sSup_half_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty) :
    marginalSigmaSq Γ I =
      sSup {r : ℝ | ∃ x : I → ℝ, onesVec I ⬝ᵥ x = 1 ∧
        r = (1 / 2 : ℝ) * (x ⬝ᵥ (marginalVariogram Γ I *ᵥ x))} :=
  (marginalSigmaSq_isGreatest_half_quadForm hΓ hI).csSup_eq.symm

/-- **Lemma 4.3(iv) (sharp repaired identity)**:
for every $k \in I$,
$\sigma^2(I) = -\frac{1}{8} \sum_{i,j \in I} \Theta(I)_{ij} (\Gamma_{ik} - \Gamma_{jk})^2$.
(Corrects the factor $-\frac{1}{4}$ in the source paper, which differs by a factor of $2$.) -/
theorem marginalSigmaSq_eq_neg_one_eighth_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {k : ι} (hk : k ∈ I) :
    marginalSigmaSq Γ I =
      -(1 / 8 : ℝ) *
        ∑ i : I, ∑ j : I, marginalPrecision Γ I i j * (Γ i.1 k - Γ j.1 k) ^ 2 := by
  have : Nonempty I := ⟨⟨k, hk⟩⟩
  have hΓI := isVariogram_marginalVariogram hΓ I
  let kI : I := ⟨k, hk⟩
  have hrow : ∀ i : I, ∑ j : I, marginalPrecision Γ I i j = 0 := fun i ↦ by
    have h := congrFun (precisionMatrix_mulVec_onesVec hΓI) i
    simpa [marginalPrecision_def, mulVec, dotProduct] using h
  have hcol : ∀ j : I, ∑ i : I, marginalPrecision Γ I i j = 0 := fun j ↦ by
    have h := congrFun (onesVec_vecMul_precisionMatrix hΓI) j
    simpa [marginalPrecision_def, vecMul, dotProduct] using h
  have hsum_expand :
      (∑ i : I, ∑ j : I, marginalPrecision Γ I i j * (Γ i.1 k - Γ j.1 k) ^ 2) =
        -2 * (marginalVariogram Γ I * marginalPrecision Γ I * marginalVariogram Γ I) kI kI := by
    have h1 : ∀ i j : I,
        marginalPrecision Γ I i j * (Γ i.1 k - Γ j.1 k) ^ 2 =
          marginalPrecision Γ I i j * (Γ i.1 k) ^ 2 -
            2 * (Γ k i.1 * marginalPrecision Γ I i j * Γ j.1 k) +
            marginalPrecision Γ I i j * (Γ j.1 k) ^ 2 := fun i j ↦ by
      rw [hΓ.apply_comm k i.1]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hterm1 : (∑ i : I, ∑ j : I, marginalPrecision Γ I i j * (Γ i.1 k) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_mul, hrow i, zero_mul]
    have hterm3 : (∑ i : I, ∑ j : I, marginalPrecision Γ I i j * (Γ j.1 k) ^ 2) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul, hcol j, zero_mul]
    rw [hterm1, hterm3, zero_sub, add_zero]
    simp_rw [← Finset.mul_sum]
    rw [← neg_mul]
    congr 1
    simp only [Matrix.mul_apply, marginalVariogram_apply, kI]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hGTG := congrFun (congrFun (variogram_mul_precisionMatrix_mul_variogram hΓI) kI) kI
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hΓI.diag_eq_zero kI,
    onesMatrix_apply, mul_zero, zero_add, mul_one] at hGTG
  rw [hsum_expand, marginalPrecision_def, hGTG, marginalSigmaSq_def]
  ring

/-- **Case 1 erratum counterexample to Lemma 4.3(iv)**: for the $2 \times 2$ variogram
$\Gamma_2 = \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$, we have $\sigma^2 = 1/2$ whereas
$-\frac{1}{4}\sum_{i,j} \Theta_{ij}(\Gamma_{i0} - \Gamma_{j0})^2 = 1 \ne 1/2$. -/
theorem lemma_sigmasqquotient_iv_literal_counterexample :
    let Γ₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 2, 0]
    IsVariogram Γ₂ ∧
      marginalSigmaSq Γ₂ Finset.univ ≠
        -(1 / 4 : ℝ) *
          ∑ i : (Finset.univ : Finset (Fin 2)),
            ∑ j : (Finset.univ : Finset (Fin 2)),
              marginalPrecision Γ₂ Finset.univ i j * (Γ₂ i.1 0 - Γ₂ j.1 0) ^ 2 := by
  intro Γ₂
  have hΓ₂ : IsVariogram Γ₂ := by
    rw [isVariogram_def]
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ₂]
    · intro i; fin_cases i <;> simp [Γ₂]
    · intro x hx horth
      have hsum : x 0 + x 1 = 0 := by simpa [onesVec_dotProduct, Fin.sum_univ_two] using horth
      have hx1 : x 1 = -x 0 := by linarith
      have hquad : x ⬝ᵥ (Γ₂ *ᵥ x) = -4 * x 0 ^ 2 := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, Γ₂, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hx1]; ring
      have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i
        · exact h0
        · simp [hx1, h0]
      rw [hquad]
      nlinarith [sq_pos_of_ne_zero hx0]
  refine ⟨hΓ₂, ?_⟩
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hσ : marginalSigmaSq Γ₂ Finset.univ = 1 / 2 := by
    rw [huniv, marginalSigmaSq_pair hΓ₂ (by decide : (0 : Fin 2) ≠ 1)]
    norm_num [Γ₂]
  have hrep := marginalSigmaSq_eq_neg_one_eighth_sum hΓ₂ (I := Finset.univ) (Finset.mem_univ 0)
  rw [hσ] at hrep ⊢
  linarith

/-- **Lemma 4.3(v)**:
$\sigma^2(I) = \frac{1}{4|I|} \mathrm{Tr}(\Gamma_{I,I}\,\Theta(I)\,\Gamma_{I,I})$. -/
theorem marginalSigmaSq_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty) :
    marginalSigmaSq Γ I =
      (1 / (4 * (I.card : ℝ))) *
        (marginalVariogram Γ I * marginalPrecision Γ I * marginalVariogram Γ I).trace := by
  have : Nonempty I := hI.coe_sort
  have hΓI := isVariogram_marginalVariogram hΓ I
  have hGTG := variogram_mul_precisionMatrix_mul_variogram hΓI
  have htr : (marginalVariogram Γ I * marginalPrecision Γ I * marginalVariogram Γ I).trace =
      4 * resistanceRadius (marginalVariogram Γ I) * (I.card : ℝ) := by
    rw [marginalPrecision_def, hGTG]
    simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hΓI.diag_eq_zero, onesMatrix_apply, mul_zero, zero_add, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  have hcard_ne : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_pos.ne'
  rw [htr, marginalSigmaSq_def]
  field_simp [hcard_ne]

end Papers.arxiv_2601_21931

end
