module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds",
   arXiv:2606.07459 (v1), https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Probability.Concentration.MatrixBernstein.Classic

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Concentration, Second-Order Resolvent Remainder, and Rank-Two Perturbation Engines

This module develops the spectral-perturbation and matrix-concentration machinery in Lean under
standard Lean axioms underlying the probabilistic sparsification bounds, second-order eigenvalue
distortion analysis, delocalization arguments, and star-graph characterizations of
`arXiv:2606.07459v1`:

1. **Classical dimension-`d` Matrix Bernstein inequality**: specializes the `PaperLib` classical
   Matrix Bernstein bounds (`Matrix.matrix_bernstein_lambdaMax`, `Matrix.matrix_bernstein_norm`,
   and `Matrix.posSemidef_sum_integral_sq`) to scalar-multiple variance proxies `σ_sq • 1`,
   providing the one-sided `lambdaMax` bound with prefactor `Fintype.card d`, the two-sided
   `ℓ²`-operator-norm bound with prefactor `2 * Fintype.card d`, an operator-norm variance wrapper,
   and the `d = Fin 1` scalar Bernstein specialization.
2. **Second-order symmetric top-eigenvalue resolvent remainder and 1D Davis–Kahan bounds**: proves
   the first-order Rayleigh lower bound, the nonnegativity and quadratic remainder upper bound
   `((B - A) *ᵥ v₁) ⬝ᵥ ((B - A) *ᵥ v₁) / ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖)` when
   `‖B - A‖ < (hA.maxEigenvalue - lam₂) / 2`, and the aligned top-eigenvector `ℓ²` perturbation
   bound, plus the orthogonal-complement quadratic-form bound by the second eigenvalue.
3. **Symmetric pair and row-column perturbation matrices**: defines `symmPairMatrix u v`
   (`e_u e_vᵀ + e_v e_uᵀ`) and `symmRowColMatrix m w` (`e_m wᵀ + w e_mᵀ`) and establishes their
   symmetry, squares, quadratic forms, exact `ℓ²` operator norms, star top eigenvalue, and a
   `Fin 3` star-perturbation benchmark witness.

## Main declarations

* `Papers.arxiv_2606_07459.probReal_lambdaMax_sum_ge_le_card_mul_exp`,
  `Papers.arxiv_2606_07459.probReal_opNorm_sum_ge_le_two_mul_card_mul_exp`,
  `Papers.arxiv_2606_07459.probReal_opNorm_sum_ge_le_of_opNorm_variance`,
  `Papers.arxiv_2606_07459.probReal_abs_sum_ge_le_two_mul_exp`
* `Papers.arxiv_2606_07459.rayleigh_maxEigenvalue_ge_add_quad`,
  `Papers.arxiv_2606_07459.resolvent_maxEigenvalue_remainder_bounds`,
  `Papers.arxiv_2606_07459.davis_kahan_top_eigenvector_sq_le`,
  `Papers.arxiv_2606_07459.davis_kahan_top_eigenvector_norm_le`,
  `Papers.arxiv_2606_07459.dotProduct_mulVec_le_eigenvalues₀_one_of_orthog`
* `Papers.arxiv_2606_07459.symmPairMatrix`,
  `Papers.arxiv_2606_07459.sq_symmPairMatrix`,
  `Papers.arxiv_2606_07459.opNorm_symmPairMatrix`,
  `Papers.arxiv_2606_07459.dotProduct_symmPairMatrix_mulVec`,
  `Papers.arxiv_2606_07459.symmRowColMatrix`,
  `Papers.arxiv_2606_07459.sq_symmRowColMatrix`,
  `Papers.arxiv_2606_07459.opNorm_symmRowColMatrix`,
  `Papers.arxiv_2606_07459.maxEigenvalue_symmRowColMatrix`,
  `Papers.arxiv_2606_07459.resolvent_star_benchmark_fin_three`

## Source correspondence

* `\label{sec:bernstein}`: ambient-dimension Matrix Bernstein inequality, edge perturbation
  matrices $P_e = e_u e_v^\top + e_v e_u^\top$, and second-order resolvent remainder expansion.
* `\label{sec:delocalized}`: scalar Bernstein
  inequality, resolvent remainder, and top-eigenvector perturbation.
* `\label{sec:lower}` & `\label{sec:comparison}`: weighted star row-column matrix spectrum and
  entry-wise Matrix Bernstein concentration.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_07459

/-! ### 1. Tropp's Classical Dimension-`d` Matrix Bernstein Inequality -/

private lemma norm_smul_one_eq_of_nonneg {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    ‖σ_sq • (1 : Matrix d d ℝ)‖ = σ_sq := by
  rw [norm_smul, Real.norm_of_nonneg hσ,
    ← Matrix.PosDef.one.posSemidef.lambdaMax_eq_norm, Matrix.lambdaMax_one, mul_one]

/-- For any positive-semidefinite real matrix `M` on a nonempty finite index type `d`,
bounding the Euclidean operator norm `‖M‖ ≤ σ_sq` implies the Loewner bound `M ≤ σ_sq • 1`. -/
theorem posSemidef_le_smul_one_of_opNorm_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {M : Matrix d d ℝ} (hM : M.PosSemidef) {σ_sq : ℝ} (hnorm : ‖M‖ ≤ σ_sq) :
    M ≤ σ_sq • (1 : Matrix d d ℝ) := by
  rwa [← hM.isHermitian.lambdaMax_le_iff_le_smul_one, hM.lambdaMax_eq_norm]

/-- The matrix variance sum `∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ` of bounded a.e.-symmetric random
matrices is positive semidefinite. -/
theorem posSemidef_sum_integral_sq {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d ℝ} (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {B : ℝ}
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ B) :
    (∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ).PosSemidef :=
  Matrix.posSemidef_sum_integral_sq s_idx (fun i _ ↦ hZ_meas i) hZ_symm hZ_bdd

/-- **Tropp's classical dimension-`d` Matrix Bernstein inequality (one-sided `lambdaMax`)**:
for mutually independent, centered, bounded, a.e.-symmetric `d × d` real random matrices `Z i`
with variance proxy `∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σ_sq • 1`, the upper tail of the largest
eigenvalue of `∑ i ∈ s_idx, Z i ω` is at most
`(Fintype.card d : ℝ) * exp (-(t ^ 2 / 2) / (σ_sq + B * t / 3))`. -/
theorem probReal_lambdaMax_sum_ge_le_card_mul_exp
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {B σ_sq t : ℝ} (hB : 0 ≤ B) (hσ : 0 ≤ σ_sq) (ht : 0 ≤ t)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ B)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σ_sq • (1 : Matrix d d ℝ)) :
    μ.real {ω | t ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σ_sq + B * t / 3)) := by
  have h := Matrix.matrix_bernstein_lambdaMax hZ_ind hZ_meas hB hZ_symm hZ_mean hZ_bdd hV_le ht
  rwa [norm_smul_one_eq_of_nonneg hσ] at h

/-- **Tropp's classical dimension-`d` Matrix Bernstein inequality (two-sided operator norm)**:
for mutually independent, centered, bounded, a.e.-symmetric `d × d` real random matrices `Z i`
with variance proxy `∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σ_sq • 1`, the upper tail of the Euclidean
operator norm `‖∑ i ∈ s_idx, Z i ω‖` is at most
`2 * (Fintype.card d : ℝ) * exp (-(t ^ 2 / 2) / (σ_sq + B * t / 3))`. -/
theorem probReal_opNorm_sum_ge_le_two_mul_card_mul_exp
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {B σ_sq t : ℝ} (hB : 0 ≤ B) (hσ : 0 ≤ σ_sq) (ht : 0 ≤ t)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ B)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σ_sq • (1 : Matrix d d ℝ)) :
    μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σ_sq + B * t / 3)) := by
  have h := Matrix.matrix_bernstein_norm hZ_ind hZ_meas hB hZ_symm hZ_mean hZ_bdd hV_le ht
  rwa [norm_smul_one_eq_of_nonneg hσ] at h

/-- Operator-norm variance proxy wrapper for Tropp's classical Matrix Bernstein inequality:
given `‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ σ_sq`, deduces Loewner domination by `σ_sq • 1`
and bounds `μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖}`. -/
theorem probReal_opNorm_sum_ge_le_of_opNorm_variance
    {d ι Ω : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {B σ_sq t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ B)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ σ_sq) :
    μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σ_sq + B * t / 3)) :=
  probReal_opNorm_sum_ge_le_two_mul_card_mul_exp hZ_ind hZ_meas hB
    ((norm_nonneg _).trans hV_norm) ht hZ_symm hZ_mean hZ_bdd
    (posSemidef_le_smul_one_of_opNorm_le
      (Matrix.posSemidef_sum_integral_sq s_idx (fun i _ ↦ hZ_meas i) hZ_symm hZ_bdd) hV_norm)

private lemma l2_opNorm_fin_one_eq_abs (x : ℝ) :
    ‖(Matrix.of fun _ _ : Fin 1 ↦ x)‖ = |x| := by
  have hdiag : (Matrix.of fun _ _ : Fin 1 ↦ x) = Matrix.diagonal (fun _ : Fin 1 ↦ x) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg x)).mpr fun _ ↦ by simp [Real.norm_eq_abs])
    (by have h := norm_le_pi_norm (fun _ : Fin 1 ↦ x) 0; simpa only [Real.norm_eq_abs] using h)

/-- **Two-sided scalar Bernstein inequality** for mutually independent, centered, a.e.-bounded
real random variables (`d = Fin 1` specialization of
`probReal_opNorm_sum_ge_le_two_mul_card_mul_exp`):
if `|X i ω| ≤ b` a.e. and `∑ i ∈ s_idx, ∫ ω, (X i ω) ^ 2 ∂μ ≤ σ_sq`, then
`μ.real {ω | t ≤ |∑ i ∈ s_idx, X i ω|} ≤ 2 * exp (-(t ^ 2 / 2) / (σ_sq + b * t / 3))`. -/
theorem probReal_abs_sum_ge_le_two_mul_exp
    {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s_idx : Finset ι} {b σ_sq t : ℝ} (hb : 0 ≤ b) (hσ : 0 ≤ σ_sq) (ht : 0 ≤ t)
    (hX_mean : ∀ i ∈ s_idx, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (X i ω) ^ 2 ∂μ ≤ σ_sq) :
    μ.real {ω | t ≤ |∑ i ∈ s_idx, X i ω|} ≤
      2 * Real.exp (-(t ^ 2 / 2) / (σ_sq + b * t / 3)) := by
  let M : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ Matrix.of fun _ _ ↦ x
  have hM_meas : Measurable M := by
    change Measurable (fun x : ℝ ↦ (fun _ _ : Fin 1 ↦ x)); fun_prop
  let Z : ι → Ω → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ M ∘ X i
  let eval00 : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hZ_bdd (i : ι) (hi : i ∈ s_idx) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b := by
    filter_upwards [hX_bdd i hi] with ω hω
    change ‖M (X i ω)‖ ≤ b; rwa [l2_opNorm_fin_one_eq_abs]
  have hZ_mean (i : ι) (hi : i ∈ s_idx) : ∫ ω, Z i ω ∂μ = 0 := by
    have hInt : Integrable (Z i) μ := Integrable.of_bound
      (hM_meas.comp_aemeasurable (hX_meas i)).aestronglyMeasurable b (hZ_bdd i hi)
    ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0]
    have h00 := (eval00.integral_comp_comm hInt).symm
    change (∫ ω, Z i ω ∂μ) 0 0 = ∫ ω, X i ω ∂μ at h00
    rw [h00, hX_mean i hi]; rfl
  have hZ_var : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ σ_sq • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl)) fun v ↦ ?_
    have hv_eq : star v ⬝ᵥ ((σ_sq • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ) *ᵥ v) =
        (v 0) ^ 2 * (σ_sq - ∑ i ∈ s_idx, ∫ ω, (X i ω) ^ 2 ∂μ) := by
      have hentry (i : ι) (hi : i ∈ s_idx) :
          (∫ ω, (Z i ω) ^ 2 ∂μ) 0 0 = ∫ ω, (X i ω) ^ 2 ∂μ := by
        have hIntSq : Integrable (fun ω ↦ (Z i ω) ^ 2) μ := Integrable.of_bound
          ((hM_meas.comp_aemeasurable (hX_meas i)).pow_const 2).aestronglyMeasurable (b ^ 2) (by
            filter_upwards [hZ_bdd i hi] with ω hω
            exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
        have h00 := (eval00.integral_comp_comm hIntSq).symm
        change (∫ ω, (Z i ω) ^ 2 ∂μ) 0 0 = ∫ ω, ((Z i ω) ^ 2) 0 0 ∂μ at h00
        rw [h00]; congr 1; ext ω; simp [Z, M, sq, Matrix.mul_apply]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.sum_apply]
      rw [sum_congr rfl hentry]; ring
    rw [hv_eq]; exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hV_le)
  have hmb := probReal_opNorm_sum_ge_le_two_mul_card_mul_exp
    (hX_ind.comp (fun _ ↦ M) (fun _ ↦ hM_meas))
    (fun i ↦ hM_meas.comp_aemeasurable (hX_meas i)) hb hσ ht
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl)
    hZ_mean hZ_bdd hZ_var
  have hset : {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} = {ω | t ≤ |∑ i ∈ s_idx, X i ω|} := by
    ext ω
    have hsumM : ∑ i ∈ s_idx, Z i ω = M (∑ i ∈ s_idx, X i ω) := by
      ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0]; simp [Z, M, Matrix.sum_apply]
    change (t ≤ ‖∑ i ∈ s_idx, Z i ω‖) ↔ (t ≤ |∑ i ∈ s_idx, X i ω|)
    rw [hsumM, l2_opNorm_fin_one_eq_abs]
  change μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤ _ at hmb
  simpa only [hset, Fintype.card_fin, Nat.cast_one, mul_one] using hmb

/-! ### 2. Symmetric Top-Eigenvalue Resolvent Remainder and 1D Davis–Kahan -/

section ResolventAndDavisKahan

variable {V : Type*} [Fintype V]

private lemma norm_sq_toLp_eq_dotProduct (x : V → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ V)‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma norm_toLp_eq_sqrt_dotProduct (x : V → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ V)‖ = Real.sqrt (x ⬝ᵥ x) := by
  rw [← norm_sq_toLp_eq_dotProduct, Real.sqrt_sq (norm_nonneg _)]

private lemma dotProduct_self_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [← norm_sq_toLp_eq_dotProduct]; exact sq_nonneg _

private lemma abs_dotProduct_le_sqrt_mul_sqrt (x y : V → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hinner : ⟪WithLp.toLp 2 y, WithLp.toLp 2 x⟫_ℝ = x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
  rw [← hinner, ← norm_toLp_eq_sqrt_dotProduct, ← norm_toLp_eq_sqrt_dotProduct, mul_comm]
  exact abs_real_inner_le_norm _ _

private lemma isHermitian_dotProduct_mulVec_comm {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (x y : V → ℝ) : x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, (Matrix.isHermitian_iff_isSymm.mp hM).eq]

variable [DecidableEq V]

private lemma norm_toLp_mulVec_le (M : Matrix V V ℝ) (x : V → ℝ) :
    ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℝ V)‖ ≤
      ‖M‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ V)‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 x)
  rwa [Matrix.l2_opNorm_toEuclideanCLM] at h

private lemma abs_dotProduct_mulVec_self_le (M : Matrix V V ℝ) (x : V → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ ‖M‖ * (x ⬝ᵥ x) := by
  calc |x ⬝ᵥ (M *ᵥ x)|
      ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) :=
        abs_dotProduct_le_sqrt_mul_sqrt x (M *ᵥ x)
    _ = ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (M *ᵥ x)‖ := by
        rw [norm_toLp_eq_sqrt_dotProduct, norm_toLp_eq_sqrt_dotProduct]
    _ ≤ ‖WithLp.toLp 2 x‖ * (‖M‖ * ‖WithLp.toLp 2 x‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le M x) (norm_nonneg _)
    _ = ‖M‖ * (x ⬝ᵥ x) := by rw [← norm_sq_toLp_eq_dotProduct]; ring

variable [Nonempty V]

/-- On a nonempty finite index type, `IsHermitian.maxEigenvalue` agrees with `Matrix.lambdaMax`. -/
theorem isHermitian_maxEigenvalue_eq_lambdaMax {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    hA.maxEigenvalue = A.lambdaMax := by
  rw [Matrix.IsHermitian.maxEigenvalue_def, hA.lambdaMax_eq_eigenvalues₀]

/-- Every real Hermitian matrix on a nonempty finite index type admits a unit eigenvector attaining
`hA.maxEigenvalue`. -/
theorem exists_unit_maxEigenvector {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ A *ᵥ u = hA.maxEigenvalue • u := by
  obtain ⟨i, hi⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
  refine ⟨WithLp.ofLp (hA.eigenvectorBasis i), ?_, ?_⟩
  · have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hA.eigenvectorBasis i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, hA.eigenvectorBasis.norm_eq_one i] at h1
    simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, star_trivial] using h1
  · simpa only [hi, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i

/-- **Orthogonal-complement Rayleigh bound by the second eigenvalue**: for any real Hermitian
matrix `A` on `V` with `2 ≤ Fintype.card V` and any unit top eigenvector `v₁` of `A`, every vector
`w` orthogonal to `v₁` satisfies `w ⬝ᵥ (A *ᵥ w) ≤ hA.eigenvalues₀ ⟨1, _⟩ * (w ⬝ᵥ w)`. -/
theorem dotProduct_mulVec_le_eigenvalues₀_one_of_orthog {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hcard : 2 ≤ Fintype.card V) {v₁ : V → ℝ} (hv₁ : v₁ ⬝ᵥ v₁ = 1)
    (hAv₁ : A *ᵥ v₁ = hA.maxEigenvalue • v₁) {w : V → ℝ} (hw : v₁ ⬝ᵥ w = 0) :
    w ⬝ᵥ (A *ᵥ w) ≤ hA.eigenvalues₀ ⟨1, by omega⟩ * (w ⬝ᵥ w) := by
  set lam₂ : ℝ := hA.eigenvalues₀ ⟨1, by omega⟩
  have hle_max : lam₂ ≤ hA.maxEigenvalue := hA.eigenvalues₀_le_maxEigenvalue ⟨1, by omega⟩
  rcases hle_max.eq_or_lt with h_eq | h_lt
  · rw [h_eq]; exact hA.dotProduct_le_maxEigenvalue_mul w
  · have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    set b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
    set v₁L : EuclideanSpace ℝ V := WithLp.toLp 2 v₁
    set wL : EuclideanSpace ℝ V := WithLp.toLp 2 w
    have hv₁_eig : A.toEuclideanLin v₁L = hA.maxEigenvalue • v₁L :=
      WithLp.ofLp_injective 2 hAv₁
    have hb_orth : ∀ i : Fin (Fintype.card V), i ≠ ⟨0, Fintype.card_pos⟩ → ⟪b i, v₁L⟫_ℝ = 0 := by
      intro i hi0
      have hi1 : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ i := by
        rw [Fin.le_def]; dsimp; have := Fin.pos_iff_ne_zero.mpr hi0; omega
      have heig_i : A.toEuclideanLin (b i) = (hA.eigenvalues₀ i) • b i := by
        simpa only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq, b] using
          hT.apply_eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) i
      have hsym_in : ⟪b i, A.toEuclideanLin v₁L⟫_ℝ = ⟪A.toEuclideanLin (b i), v₁L⟫_ℝ :=
        (hT (b i) v₁L).symm
      rw [hv₁_eig, heig_i, real_inner_smul_right, real_inner_smul_left] at hsym_in
      nlinarith [(hA.eigenvalues₀_antitone hi1).trans_lt h_lt]
    have hv₁_decomp : v₁L = ⟪b ⟨0, Fintype.card_pos⟩, v₁L⟫_ℝ • b ⟨0, Fintype.card_pos⟩ := by
      conv_lhs => rw [← b.sum_repr v₁L]
      rw [sum_eq_single ⟨0, Fintype.card_pos⟩]
      · simp [b.repr_apply_apply]
      · intro i _ hi0; simp [b.repr_apply_apply, hb_orth i hi0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hc0_ne : ⟪b ⟨0, Fintype.card_pos⟩, v₁L⟫_ℝ ≠ 0 := fun hc0 ↦ by
      have hv0 : v₁L = 0 := by rw [hv₁_decomp, hc0, zero_smul]
      have hnsq : ‖v₁L‖ ^ 2 = v₁ ⬝ᵥ v₁ := norm_sq_toLp_eq_dotProduct v₁
      rw [hv0, norm_zero, hv₁] at hnsq; norm_num at hnsq
    have hw_b0 : b.repr wL ⟨0, Fintype.card_pos⟩ = 0 := by
      rw [b.repr_apply_apply]
      have hvw : ⟪v₁L, wL⟫_ℝ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simpa [dotProduct_comm] using hw
      rw [hv₁_decomp, real_inner_smul_left] at hvw
      exact (mul_eq_zero.mp hvw).resolve_left hc0_ne
    have hquad : w ⬝ᵥ (A *ᵥ w) =
        ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i * ‖b.repr wL i‖ ^ 2 := by
      have h1 : ⟪A.toEuclideanLin wL, wL⟫_ℝ = w ⬝ᵥ (A *ᵥ w) := by
        rw [real_inner_comm]; exact Matrix.inner_toEuclideanCLM A wL wL
      simpa only [RCLike.re_to_real, h1, Matrix.IsHermitian.eigenvalues₀, b.repr_apply_apply, b]
        using hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
          (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) wL
    have hnorm_sum : ∑ i : Fin (Fintype.card V), ‖b.repr wL i‖ ^ 2 = w ⬝ᵥ w := by
      rw [← norm_sq_toLp_eq_dotProduct]
      simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right wL
    rw [hquad, ← hnorm_sum, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi0 : i = ⟨0, Fintype.card_pos⟩
    · subst hi0; rw [hw_b0]; simp
    · have hi1 : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ i := by
        rw [Fin.le_def]; dsimp; have := Fin.pos_iff_ne_zero.mpr hi0; omega
      exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hi1) (sq_nonneg _)

/-- **First-order Rayleigh lower bound**: for any unit top eigenvector `v₁` of `A`,
`hA.maxEigenvalue + v₁ ⬝ᵥ ((B - A) *ᵥ v₁) ≤ hB.maxEigenvalue`. -/
theorem rayleigh_maxEigenvalue_ge_add_quad {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {v₁ : V → ℝ} (hv₁ : v₁ ⬝ᵥ v₁ = 1) (hAv₁ : A *ᵥ v₁ = hA.maxEigenvalue • v₁) :
    hA.maxEigenvalue + v₁ ⬝ᵥ ((B - A) *ᵥ v₁) ≤ hB.maxEigenvalue := by
  have hB_rayleigh : v₁ ⬝ᵥ (B *ᵥ v₁) ≤ hB.maxEigenvalue := by
    simpa only [hv₁, mul_one] using hB.dotProduct_le_maxEigenvalue_mul v₁
  have hdecomp : v₁ ⬝ᵥ (B *ᵥ v₁) = hA.maxEigenvalue + v₁ ⬝ᵥ ((B - A) *ᵥ v₁) := by
    calc v₁ ⬝ᵥ (B *ᵥ v₁) = v₁ ⬝ᵥ ((A + (B - A)) *ᵥ v₁) := by rw [add_sub_cancel]
      _ = v₁ ⬝ᵥ (A *ᵥ v₁) + v₁ ⬝ᵥ ((B - A) *ᵥ v₁) := by rw [Matrix.add_mulVec, dotProduct_add]
      _ = hA.maxEigenvalue + v₁ ⬝ᵥ ((B - A) *ᵥ v₁) := by
          rw [hAv₁, dotProduct_smul, smul_eq_mul, hv₁, mul_one]
  linarith

private lemma resolvent_and_davis_kahan_core {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {v₁ : V → ℝ} (hv₁ : v₁ ⬝ᵥ v₁ = 1) (hAv₁ : A *ᵥ v₁ = hA.maxEigenvalue • v₁)
    {lam₂ : ℝ} (hlam₂ : ∀ w : V → ℝ, v₁ ⬝ᵥ w = 0 → w ⬝ᵥ (A *ᵥ w) ≤ lam₂ * (w ⬝ᵥ w))
    (hΦ : ‖B - A‖ < (hA.maxEigenvalue - lam₂) / 2)
    {u : V → ℝ} (hu : u ⬝ᵥ u = 1) (hBu : B *ᵥ u = hB.maxEigenvalue • u) :
    v₁ ⬝ᵥ u ≠ 0 ∧
      ((hB.maxEigenvalue - hA.maxEigenvalue) - v₁ ⬝ᵥ ((B - A) *ᵥ v₁) ≤
        (((B - A) *ᵥ v₁) ⬝ᵥ ((B - A) *ᵥ v₁)) / ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖)) ∧
      (0 ≤ v₁ ⬝ᵥ u →
        (u - v₁) ⬝ᵥ (u - v₁) ≤
          (((B - A) *ᵥ v₁) ⬝ᵥ ((B - A) *ᵥ v₁)) /
            ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖) ^ 2) := by
  set Φ : Matrix V V ℝ := B - A
  have hΦ_herm : Φ.IsHermitian := hB.sub hA
  set gap : ℝ := (hA.maxEigenvalue - lam₂) - 2 * ‖Φ‖
  have hgap : 0 < gap := by simp only [gap, Φ]; linarith
  have hweyl : hA.maxEigenvalue - ‖Φ‖ ≤ hB.maxEigenvalue := by
    linarith [(abs_le.mp (hB.abs_maxEigenvalue_sub_le_l2_opNorm hA)).1]
  set α : ℝ := v₁ ⬝ᵥ u
  set w : V → ℝ := u - α • v₁
  have hvw : v₁ ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv₁, mul_one, α, sub_self]
  have hww : w ⬝ᵥ w = 1 - α ^ 2 := by
    calc w ⬝ᵥ w = u ⬝ᵥ u - α * (u ⬝ᵥ v₁) - α * (v₁ ⬝ᵥ u) + α * α * (v₁ ⬝ᵥ v₁) := by
          simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
            smul_eq_mul]; ring
      _ = 1 - α ^ 2 := by rw [hu, hv₁, dotProduct_comm u v₁]; change 1 - α * α - α * α + _ = _; ring
  have hα_ne : α ≠ 0 := fun hα0 ↦ by
    have huB : u ⬝ᵥ (B *ᵥ u) = hB.maxEigenvalue := by
      rw [hBu, dotProduct_smul, smul_eq_mul, hu, mul_one]
    have huA : u ⬝ᵥ (A *ᵥ u) ≤ lam₂ := by simpa only [hu, mul_one] using hlam₂ u hα0
    have huΦ : u ⬝ᵥ (Φ *ᵥ u) ≤ ‖Φ‖ := by
      have h1 := abs_dotProduct_mulVec_self_le Φ u; rw [hu, mul_one] at h1
      exact (le_abs_self _).trans h1
    have hsplit : u ⬝ᵥ (B *ᵥ u) = u ⬝ᵥ (A *ᵥ u) + u ⬝ᵥ (Φ *ᵥ u) := by
      rw [show B = A + Φ from (add_sub_cancel A B).symm, Matrix.add_mulVec, dotProduct_add]
    linarith
  set z : V → ℝ := α⁻¹ • w
  have hvz : v₁ ⬝ᵥ z = 0 := by simp [z, dotProduct_smul, hvw]
  have hzv : z ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm, hvz]
  have hv1z : v₁ + z = α⁻¹ • u := by
    ext i; simp only [z, w, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul, add_sub_cancel]
  have heig_z : (A + Φ) *ᵥ (v₁ + z) = hB.maxEigenvalue • (v₁ + z) := by
    rw [add_sub_cancel A B, hv1z, Matrix.mulVec_smul, hBu, smul_comm]
  have hdot_v1 : (hB.maxEigenvalue - hA.maxEigenvalue) - v₁ ⬝ᵥ (Φ *ᵥ v₁) = (Φ *ᵥ v₁) ⬝ᵥ z := by
    have h1 := congrArg (fun y ↦ v₁ ⬝ᵥ y) heig_z
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hv₁, hvz, add_zero, mul_one] at h1
    have hAv1_dot : v₁ ⬝ᵥ (A *ᵥ v₁) = hA.maxEigenvalue := by
      rw [hAv₁, dotProduct_smul, smul_eq_mul, hv₁, mul_one]
    have hAz_dot : v₁ ⬝ᵥ (A *ᵥ z) = 0 := by
      rw [isHermitian_dotProduct_mulVec_comm hA, hAv₁, smul_dotProduct, smul_eq_mul, hvz, mul_zero]
    linarith [isHermitian_dotProduct_mulVec_comm hΦ_herm v₁ z]
  have hdot_z : (Φ *ᵥ v₁) ⬝ᵥ z = hB.maxEigenvalue * (z ⬝ᵥ z) - z ⬝ᵥ (A *ᵥ z) - z ⬝ᵥ (Φ *ᵥ z) := by
    have h2 := congrArg (fun y ↦ z ⬝ᵥ y) heig_z
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hzv, zero_add] at h2
    have hzAv1 : z ⬝ᵥ (A *ᵥ v₁) = 0 := by rw [hAv₁, dotProduct_smul, smul_eq_mul, hzv, mul_zero]
    rw [dotProduct_comm z (Φ *ᵥ v₁)] at h2; linarith
  have hzz_nn : 0 ≤ z ⬝ᵥ z := dotProduct_self_nonneg z
  have hlow_z : gap * (z ⬝ᵥ z) ≤ (Φ *ᵥ v₁) ⬝ᵥ z := by
    have hzΦ_le := (le_abs_self _).trans (abs_dotProduct_mulVec_self_le Φ z)
    have hB_zz := mul_le_mul_of_nonneg_right hweyl hzz_nn
    have hzA_le := hlam₂ z hvz
    simp only [gap]; linarith
  set sΦ : ℝ := Real.sqrt (((Φ *ᵥ v₁) ⬝ᵥ (Φ *ᵥ v₁)))
  set sz : ℝ := Real.sqrt (z ⬝ᵥ z)
  have hsΦ_nn : 0 ≤ sΦ := Real.sqrt_nonneg _
  have hsz_nn : 0 ≤ sz := Real.sqrt_nonneg _
  have hcs : (Φ *ᵥ v₁) ⬝ᵥ z ≤ sΦ * sz :=
    (le_abs_self _).trans (abs_dotProduct_le_sqrt_mul_sqrt (Φ *ᵥ v₁) z)
  have hsz_sq : sz ^ 2 = z ⬝ᵥ z := Real.sq_sqrt hzz_nn
  have hsΦ_sq : sΦ ^ 2 = (Φ *ᵥ v₁) ⬝ᵥ (Φ *ᵥ v₁) :=
    Real.sq_sqrt (dotProduct_self_nonneg (Φ *ᵥ v₁))
  have hsz_le : sz ≤ sΦ / gap := by
    rcases hsz_nn.eq_or_lt with hsz0 | hsz_pos
    · rw [← hsz0]; exact div_nonneg hsΦ_nn hgap.le
    · rw [le_div_iff₀ hgap]
      refine le_of_mul_le_mul_right (?_ : sz * gap * sz ≤ sΦ * sz) hsz_pos
      calc sz * gap * sz = gap * sz ^ 2 := by ring
        _ = gap * (z ⬝ᵥ z) := by rw [hsz_sq]
        _ ≤ sΦ * sz := hlow_z.trans hcs
  have hrem : (hB.maxEigenvalue - hA.maxEigenvalue) - v₁ ⬝ᵥ (Φ *ᵥ v₁) ≤
      ((Φ *ᵥ v₁) ⬝ᵥ (Φ *ᵥ v₁)) / gap := by
    rw [hdot_v1]
    calc (Φ *ᵥ v₁) ⬝ᵥ z ≤ sΦ * sz := hcs
      _ ≤ sΦ * (sΦ / gap) := mul_le_mul_of_nonneg_left hsz_le hsΦ_nn
      _ = ((Φ *ᵥ v₁) ⬝ᵥ (Φ *ᵥ v₁)) / gap := by rw [← hsΦ_sq]; ring
  refine ⟨hα_ne, hrem, fun hα_nn ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nn hα_ne.symm
  have hα_le_one : α ≤ 1 := by nlinarith [dotProduct_self_nonneg w]
  have huv_sq : (u - v₁) ⬝ᵥ (u - v₁) = 2 * (1 - α) := by
    calc (u - v₁) ⬝ᵥ (u - v₁) = u ⬝ᵥ u - u ⬝ᵥ v₁ - v₁ ⬝ᵥ u + v₁ ⬝ᵥ v₁ := by
          simp only [dotProduct_sub, sub_dotProduct]; ring
      _ = 2 * (1 - α) := by rw [hu, hv₁, dotProduct_comm u v₁]; change 1 - α - α + 1 = _; ring
  have hzz_eq : z ⬝ᵥ z = (1 - α ^ 2) / α ^ 2 := by
    calc z ⬝ᵥ z = α⁻¹ * α⁻¹ * (w ⬝ᵥ w) := by
          simp only [z, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      _ = (1 - α ^ 2) / α ^ 2 := by rw [hww]; field_simp [hα_ne]
  have huv_le_zz : (u - v₁) ⬝ᵥ (u - v₁) ≤ z ⬝ᵥ z := by
    rw [huv_sq, hzz_eq, le_div_iff₀ (sq_pos_of_pos hα_pos)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hα_le_one) (by positivity : 0 ≤ 1 + 2 * α)]
  calc (u - v₁) ⬝ᵥ (u - v₁) ≤ z ⬝ᵥ z := huv_le_zz
    _ = sz ^ 2 := hsz_sq.symm
    _ ≤ (sΦ / gap) ^ 2 := pow_le_pow_left₀ hsz_nn hsz_le 2
    _ = ((Φ *ᵥ v₁) ⬝ᵥ (Φ *ᵥ v₁)) / gap ^ 2 := by rw [div_pow, hsΦ_sq]

/-- **Second-order symmetric top-eigenvalue resolvent remainder bound**:
let `A, B : Matrix V V ℝ` be symmetric (`IsHermitian`), `v₁` a unit top eigenvector of `A`, and
`lam₂` an upper bound on `A`'s Rayleigh quotient orthogonal to `v₁`. Whenever
`‖B - A‖ < (hA.maxEigenvalue - lam₂) / 2`, the remainder
`R = (hB.maxEigenvalue - hA.maxEigenvalue) - v₁ ⬝ᵥ ((B - A) *ᵥ v₁)` satisfies
`0 ≤ R ≤ (((B - A) *ᵥ v₁) ⬝ᵥ ((B - A) *ᵥ v₁)) / ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖)`. -/
theorem resolvent_maxEigenvalue_remainder_bounds {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {v₁ : V → ℝ} (hv₁ : v₁ ⬝ᵥ v₁ = 1) (hAv₁ : A *ᵥ v₁ = hA.maxEigenvalue • v₁)
    {lam₂ : ℝ} (hlam₂ : ∀ w : V → ℝ, v₁ ⬝ᵥ w = 0 → w ⬝ᵥ (A *ᵥ w) ≤ lam₂ * (w ⬝ᵥ w))
    (hΦ : ‖B - A‖ < (hA.maxEigenvalue - lam₂) / 2) :
    0 ≤ (hB.maxEigenvalue - hA.maxEigenvalue) - v₁ ⬝ᵥ ((B - A) *ᵥ v₁) ∧
      (hB.maxEigenvalue - hA.maxEigenvalue) - v₁ ⬝ᵥ ((B - A) *ᵥ v₁) ≤
        ((B - A) *ᵥ v₁ ⬝ᵥ ((B - A) *ᵥ v₁)) / ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖) := by
  obtain ⟨u, hu, hBu⟩ := exists_unit_maxEigenvector hB
  exact ⟨by linarith [rayleigh_maxEigenvalue_ge_add_quad hA hB hv₁ hAv₁],
    (resolvent_and_davis_kahan_core hA hB hv₁ hAv₁ hlam₂ hΦ hu hBu).2.1⟩

/-- **1D Davis–Kahan top-eigenvector squared `ℓ²` perturbation bound**:
when `‖B - A‖ < (hA.maxEigenvalue - lam₂) / 2`, any unit top eigenvector `u` of `B` aligned with
`v₁` (`0 ≤ v₁ ⬝ᵥ u`) satisfies
`(u - v₁) ⬝ᵥ (u - v₁) ≤ (((B - A) *ᵥ v₁) ⬝ᵥ ((B - A) *ᵥ v₁)) /
  ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖) ^ 2`. -/
theorem davis_kahan_top_eigenvector_sq_le {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {v₁ : V → ℝ} (hv₁ : v₁ ⬝ᵥ v₁ = 1) (hAv₁ : A *ᵥ v₁ = hA.maxEigenvalue • v₁)
    {lam₂ : ℝ} (hlam₂ : ∀ w : V → ℝ, v₁ ⬝ᵥ w = 0 → w ⬝ᵥ (A *ᵥ w) ≤ lam₂ * (w ⬝ᵥ w))
    (hΦ : ‖B - A‖ < (hA.maxEigenvalue - lam₂) / 2)
    {u : V → ℝ} (hu : u ⬝ᵥ u = 1) (hBu : B *ᵥ u = hB.maxEigenvalue • u)
    (hsign : 0 ≤ v₁ ⬝ᵥ u) :
    (u - v₁) ⬝ᵥ (u - v₁) ≤
      (((B - A) *ᵥ v₁) ⬝ᵥ ((B - A) *ᵥ v₁)) / ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖) ^ 2 :=
  (resolvent_and_davis_kahan_core hA hB hv₁ hAv₁ hlam₂ hΦ hu hBu).2.2 hsign

/-- **1D Davis–Kahan top-eigenvector `EuclideanSpace` norm bound**:
when `‖B - A‖ < (hA.maxEigenvalue - lam₂) / 2`, any unit top eigenvector `u` of `B` with
`0 ≤ v₁ ⬝ᵥ u` satisfies
`‖WithLp.toLp 2 (u - v₁)‖ ≤ ‖WithLp.toLp 2 ((B - A) *ᵥ v₁)‖ /
  ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖)`. -/
theorem davis_kahan_top_eigenvector_norm_le {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {v₁ : V → ℝ} (hv₁ : v₁ ⬝ᵥ v₁ = 1) (hAv₁ : A *ᵥ v₁ = hA.maxEigenvalue • v₁)
    {lam₂ : ℝ} (hlam₂ : ∀ w : V → ℝ, v₁ ⬝ᵥ w = 0 → w ⬝ᵥ (A *ᵥ w) ≤ lam₂ * (w ⬝ᵥ w))
    (hΦ : ‖B - A‖ < (hA.maxEigenvalue - lam₂) / 2)
    {u : V → ℝ} (hu : u ⬝ᵥ u = 1) (hBu : B *ᵥ u = hB.maxEigenvalue • u)
    (hsign : 0 ≤ v₁ ⬝ᵥ u) :
    ‖WithLp.toLp 2 (u - v₁)‖ ≤
      ‖WithLp.toLp 2 ((B - A) *ᵥ v₁)‖ / ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖) := by
  have hgap : 0 < (hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖ := by linarith
  have hsq := davis_kahan_top_eigenvector_sq_le hA hB hv₁ hAv₁ hlam₂ hΦ hu hBu hsign
  rw [norm_toLp_eq_sqrt_dotProduct, norm_toLp_eq_sqrt_dotProduct]
  calc Real.sqrt ((u - v₁) ⬝ᵥ (u - v₁))
      ≤ Real.sqrt ((((B - A) *ᵥ v₁) ⬝ᵥ ((B - A) *ᵥ v₁)) /
          ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (((B - A) *ᵥ v₁) ⬝ᵥ ((B - A) *ᵥ v₁)) /
          ((hA.maxEigenvalue - lam₂) - 2 * ‖B - A‖) := by
        rw [Real.sqrt_div (dotProduct_self_nonneg _), Real.sqrt_sq hgap.le]

end ResolventAndDavisKahan

/-! ### 3. Symmetric Pair and Star Row-Column Perturbation Matrices -/

section RankTwoPerturbations

variable {V : Type*} [DecidableEq V]

/-- Symmetric rank-two edge matrix `e_u e_vᵀ + e_v e_uᵀ`
(`Matrix.single u v 1 + Matrix.single v u 1`) associated to an unordered vertex pair `{u, v}`. -/
def symmPairMatrix (u v : V) : Matrix V V ℝ :=
  Matrix.single u v 1 + Matrix.single v u 1

/-- Definitional unfolding of `symmPairMatrix`. -/
lemma symmPairMatrix_def (u v : V) :
    symmPairMatrix u v = Matrix.single u v 1 + Matrix.single v u 1 := by rfl

@[simp, grind =]
lemma symmPairMatrix_apply (u v i j : V) :
    symmPairMatrix u v i j =
      (if u = i ∧ v = j then 1 else 0) + (if v = i ∧ u = j then 1 else 0) := by rfl

/-- `symmPairMatrix u v` is invariant under swapping `u` and `v`. -/
lemma symmPairMatrix_comm (u v : V) : symmPairMatrix u v = symmPairMatrix v u :=
  add_comm _ _

/-- `symmPairMatrix u v` is symmetric for all `u, v : V`. -/
theorem isSymm_symmPairMatrix (u v : V) : (symmPairMatrix u v).IsSymm := by
  rw [Matrix.IsSymm, symmPairMatrix, Matrix.transpose_add, Matrix.transpose_single,
    Matrix.transpose_single, add_comm]

/-- `symmPairMatrix u v` is Hermitian for all `u, v : V`. -/
theorem isHermitian_symmPairMatrix (u v : V) : (symmPairMatrix u v).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmPairMatrix u v)

/-- Symmetric rank-two row-column star matrix `e_m wᵀ + w e_mᵀ` centered at vertex `m : V`. -/
def symmRowColMatrix (m : V) (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.vecMulVec (Pi.single m 1) w + Matrix.vecMulVec w (Pi.single m 1)

/-- Definitional unfolding of `symmRowColMatrix`. -/
lemma symmRowColMatrix_def (m : V) (w : V → ℝ) :
    symmRowColMatrix m w =
      Matrix.vecMulVec (Pi.single m 1) w + Matrix.vecMulVec w (Pi.single m 1) := by rfl

@[simp, grind =]
lemma symmRowColMatrix_apply (m : V) (w : V → ℝ) (i j : V) :
    symmRowColMatrix m w i j =
      (Pi.single m 1 : V → ℝ) i * w j + w i * (Pi.single m 1 : V → ℝ) j := by rfl

/-- `symmRowColMatrix m w` is symmetric for every `m : V` and `w : V → ℝ`. -/
theorem isSymm_symmRowColMatrix (m : V) (w : V → ℝ) : (symmRowColMatrix m w).IsSymm := by
  rw [Matrix.IsSymm, symmRowColMatrix, Matrix.transpose_add, Matrix.transpose_vecMulVec,
    Matrix.transpose_vecMulVec, add_comm]

/-- `symmRowColMatrix m w` is Hermitian for every `m : V` and `w : V → ℝ`. -/
theorem isHermitian_symmRowColMatrix (m : V) (w : V → ℝ) : (symmRowColMatrix m w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmRowColMatrix m w)

/-- `symmPairMatrix u v` is the specialization of `symmRowColMatrix u` to `w = Pi.single v 1`. -/
lemma symmPairMatrix_eq_symmRowColMatrix (u v : V) :
    symmPairMatrix u v = symmRowColMatrix u (Pi.single v 1) := by
  rw [symmPairMatrix, symmRowColMatrix, Matrix.single_eq_single_vecMulVec_single,
    Matrix.single_eq_single_vecMulVec_single]

variable [Fintype V]

/-- Action of `symmRowColMatrix m w` on a vector `x : V → ℝ`. -/
theorem symmRowColMatrix_mulVec (m : V) (w x : V → ℝ) :
    symmRowColMatrix m w *ᵥ x = (w ⬝ᵥ x) • Pi.single m 1 + x m • w := by
  rw [symmRowColMatrix, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
  simp

/-- Action of `symmPairMatrix u v` on a vector `x : V → ℝ`. -/
theorem symmPairMatrix_mulVec (u v : V) (x : V → ℝ) :
    symmPairMatrix u v *ᵥ x = x v • Pi.single u 1 + x u • Pi.single v 1 := by
  rw [symmPairMatrix_eq_symmRowColMatrix, symmRowColMatrix_mulVec]; simp

/-- Quadratic form of `symmPairMatrix u v`: `x ⬝ᵥ (symmPairMatrix u v *ᵥ x) = 2 * x u * x v`. -/
theorem dotProduct_symmPairMatrix_mulVec (u v : V) (x : V → ℝ) :
    x ⬝ᵥ (symmPairMatrix u v *ᵥ x) = 2 * x u * x v := by
  rw [symmPairMatrix_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_single, dotProduct_single]
  simp only [smul_eq_mul, mul_one]; ring

/-- When `w m = 0`,
`(symmRowColMatrix m w) ^ 2 = (w ⬝ᵥ w) • Matrix.single m m 1 + Matrix.vecMulVec w w`. -/
theorem sq_symmRowColMatrix {m : V} {w : V → ℝ} (hw : w m = 0) :
    (symmRowColMatrix m w) ^ 2 = (w ⬝ᵥ w) • Matrix.single m m 1 + Matrix.vecMulVec w w := by
  have hew : Pi.single m (1 : ℝ) ⬝ᵥ w = 0 := by simp [hw]
  have hwe : w ⬝ᵥ Pi.single m (1 : ℝ) = 0 := by rw [dotProduct_comm, hew]
  have hee : Pi.single m (1 : ℝ) ⬝ᵥ Pi.single m (1 : ℝ) = 1 := by simp
  rw [sq, symmRowColMatrix, add_mul, mul_add, mul_add,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, hwe, hew, hee]
  simp only [zero_smul, one_smul, Matrix.vecMulVec_zero, zero_add, add_zero,
    Matrix.vecMulVec_smul, ← Matrix.single_eq_single_vecMulVec_single]

/-- For `u ≠ v`, `(symmPairMatrix u v) ^ 2 = Matrix.single u u 1 + Matrix.single v v 1`. -/
theorem sq_symmPairMatrix {u v : V} (huv : u ≠ v) :
    (symmPairMatrix u v) ^ 2 = Matrix.single u u 1 + Matrix.single v v 1 := by
  rw [symmPairMatrix_eq_symmRowColMatrix, sq_symmRowColMatrix (Pi.single_eq_of_ne huv (1 : ℝ)),
    ← Matrix.single_eq_single_vecMulVec_single]
  simp

/-- **Exact `ℓ²` operator norm of `symmRowColMatrix m w`** when `w m = 0`:
`‖symmRowColMatrix m w‖ = ‖WithLp.toLp 2 w‖`. -/
theorem opNorm_symmRowColMatrix {m : V} {w : V → ℝ} (hw : w m = 0) :
    ‖symmRowColMatrix m w‖ = ‖WithLp.toLp 2 w‖ := by
  set M := symmRowColMatrix m w
  set e : V → ℝ := Pi.single m 1
  have hew : e ⬝ᵥ w = 0 := by simp [e, hw]
  have hwe : w ⬝ᵥ e = 0 := by rw [dotProduct_comm, hew]
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have he_norm : ‖(WithLp.toLp 2 e : EuclideanSpace ℝ V)‖ = 1 := by
    rw [norm_toLp_eq_sqrt_dotProduct, hee, Real.sqrt_one]
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun xL ↦ ?_
    set x : V → ℝ := WithLp.ofLp xL
    have hMx : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = (w ⬝ᵥ x) ^ 2 + (x m) ^ 2 * (w ⬝ᵥ w) := by
      rw [show M *ᵥ x = (w ⬝ᵥ x) • e + x m • w from symmRowColMatrix_mulVec m w x]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hee, hew, hwe, mul_zero, mul_one, add_zero, zero_add]; ring
    set x' : V → ℝ := x - x m • e
    have hwx' : w ⬝ᵥ x' = w ⬝ᵥ x := by simp [x', dotProduct_sub, dotProduct_smul, hwe]
    have hx'x' : x' ⬝ᵥ x' = x ⬝ᵥ x - (x m) ^ 2 := by
      have hex : e ⬝ᵥ x = x m := by simp [e]
      have hxe : x ⬝ᵥ e = x m := by rw [dotProduct_comm, hex]
      calc x' ⬝ᵥ x' = x ⬝ᵥ x - x m * (x ⬝ᵥ e) - x m * (e ⬝ᵥ x) + x m * x m * (e ⬝ᵥ e) := by
            simp only [x', dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
              smul_eq_mul]; ring
        _ = x ⬝ᵥ x - (x m) ^ 2 := by rw [hex, hxe, hee]; ring
    have hcs_sq : (w ⬝ᵥ x') ^ 2 ≤ (w ⬝ᵥ w) * (x' ⬝ᵥ x') := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_sqrt_mul_sqrt w x') 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (dotProduct_self_nonneg w),
        Real.sq_sqrt (dotProduct_self_nonneg x')] at h2
    have hbound_sq : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (w ⬝ᵥ w) * (x ⬝ᵥ x) := by
      rw [hMx, ← hwx']; rw [hx'x', mul_sub] at hcs_sq; linarith
    have hnorm_sq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) xL‖ ^ 2 ≤
        (‖WithLp.toLp 2 w‖ * ‖xL‖) ^ 2 := by
      have hlhs : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) xL‖ ^ 2 = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) :=
        norm_sq_toLp_eq_dotProduct (M *ᵥ x)
      rw [hlhs, mul_pow, norm_sq_toLp_eq_dotProduct w, norm_sq_toLp_eq_dotProduct x]
      exact hbound_sq
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hnorm_sq
  · have hMe : M *ᵥ e = w := by rw [symmRowColMatrix_mulVec, hwe, zero_smul, zero_add]; simp [e]
    calc ‖WithLp.toLp 2 w‖ = ‖WithLp.toLp 2 (M *ᵥ e)‖ := by rw [hMe]
      _ ≤ ‖M‖ * ‖WithLp.toLp 2 e‖ := norm_toLp_mulVec_le M e
      _ = ‖M‖ := by rw [he_norm, mul_one]

/-- **Exact `ℓ²` operator norm of `symmPairMatrix u v`** for `u ≠ v`:
`‖symmPairMatrix u v‖ = 1`. -/
theorem opNorm_symmPairMatrix {u v : V} (huv : u ≠ v) :
    ‖symmPairMatrix u v‖ = 1 := by
  rw [symmPairMatrix_eq_symmRowColMatrix,
    opNorm_symmRowColMatrix (Pi.single_eq_of_ne huv (1 : ℝ)), norm_toLp_eq_sqrt_dotProduct]
  simp

/-- **Top eigenvalue of a weighted star matrix `symmRowColMatrix m w`** when `w m = 0`:
`(isHermitian_symmRowColMatrix m w).maxEigenvalue = ‖WithLp.toLp 2 w‖`. -/
theorem maxEigenvalue_symmRowColMatrix [Nonempty V] {m : V} {w : V → ℝ} (hw : w m = 0) :
    (isHermitian_symmRowColMatrix m w).maxEigenvalue = ‖WithLp.toLp 2 w‖ := by
  let hM := isHermitian_symmRowColMatrix m w
  have hle : hM.maxEigenvalue ≤ ‖WithLp.toLp 2 w‖ := by
    rw [← opNorm_symmRowColMatrix hw, hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    exact (le_abs_self _).trans (le_max_right _ _)
  refine le_antisymm hle ?_
  set r : ℝ := ‖WithLp.toLp 2 w‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  rcases hr_nn.eq_or_lt with hr0 | hr_pos
  · have hw0 : w = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hr0.symm)
    have hM0 : symmRowColMatrix m w = 0 := by simp [symmRowColMatrix, hw0]
    have habs := hM.abs_maxEigenvalue_sub_le_l2_opNorm Matrix.isHermitian_zero
    have hnorm0 : ‖symmRowColMatrix m w - 0‖ = 0 := by rw [hM0, sub_self, norm_zero]
    rw [Matrix.IsHermitian.maxEigenvalue_zero, sub_zero, hnorm0] at habs
    linarith [(abs_le.mp habs).1]
  · set e : V → ℝ := Pi.single m 1
    have hew : e ⬝ᵥ w = 0 := by simp [e, hw]
    have hwe : w ⬝ᵥ e = 0 := by rw [dotProduct_comm, hew]
    have hee : e ⬝ᵥ e = 1 := by simp [e]
    have hww : w ⬝ᵥ w = r ^ 2 := (norm_sq_toLp_eq_dotProduct w).symm
    set y : V → ℝ := e + r⁻¹ • w
    have hyy : y ⬝ᵥ y = 2 := by
      calc y ⬝ᵥ y = e ⬝ᵥ e + r⁻¹ * (e ⬝ᵥ w) + r⁻¹ * (w ⬝ᵥ e) + r⁻¹ * r⁻¹ * (w ⬝ᵥ w) := by
            simp only [y, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
              smul_eq_mul]; ring
        _ = 1 + 0 + 0 + r⁻¹ * r⁻¹ * r ^ 2 := by rw [hee, hew, hwe, hww]; ring
        _ = 2 := by field_simp [hr_pos.ne']; ring
    have hMy : symmRowColMatrix m w *ᵥ y = r • y := by
      have hMe : symmRowColMatrix m w *ᵥ e = w := by
        rw [symmRowColMatrix_mulVec, hwe, zero_smul, zero_add]; simp [e]
      have hMw : symmRowColMatrix m w *ᵥ w = (r ^ 2) • e := by
        rw [symmRowColMatrix_mulVec, hww, hw, zero_smul, add_zero]
      rw [Matrix.mulVec_add, hMe, Matrix.mulVec_smul, hMw, smul_smul, smul_add, smul_smul]
      have h1 : r⁻¹ * r ^ 2 = r := by field_simp [hr_pos.ne']
      rw [h1, mul_inv_cancel₀ hr_pos.ne', one_smul, add_comm]
    have hray := hM.dotProduct_le_maxEigenvalue_mul y
    rw [hMy, dotProduct_smul, smul_eq_mul, hyy] at hray
    linarith

/-- `lambdaMax` specialization of `maxEigenvalue_symmRowColMatrix` (`[Nonempty V]` follows from
`m : V`). -/
theorem lambdaMax_symmRowColMatrix {m : V} {w : V → ℝ} (hw : w m = 0) :
    (symmRowColMatrix m w).lambdaMax = ‖WithLp.toLp 2 w‖ := by
  have _ : Nonempty V := ⟨m⟩
  rw [← isHermitian_maxEigenvalue_eq_lambdaMax (isHermitian_symmRowColMatrix m w)]
  exact maxEigenvalue_symmRowColMatrix hw

end RankTwoPerturbations

/-! ### 4. Benchmark Star-Perturbation Non-Vacuity Witness (`Fin 3`) -/

/-- Non-vacuity benchmark on `Fin 3`: perturbing the weighted star `A = symmRowColMatrix 0 ![0,4,0]`
(`maxEigenvalue = 4`, orthogonal-complement upper bound `lam₂ = 0`) by the leaf edge
`symmPairMatrix 0 2` (`‖B - A‖ = 1 < (4 - 0) / 2`) yields `B = symmRowColMatrix 0 ![0,4,1]`
(`maxEigenvalue = √17`), and `resolvent_maxEigenvalue_remainder_bounds` certifies
`0 ≤ √17 - 4 ≤ 1 / 4`. -/
theorem resolvent_star_benchmark_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := symmRowColMatrix 0 ![0, 4, 0]
    let B : Matrix (Fin 3) (Fin 3) ℝ := symmRowColMatrix 0 ![0, 4, 1]
    let hA := isHermitian_symmRowColMatrix (0 : Fin 3) ![0, 4, 0]
    let hB := isHermitian_symmRowColMatrix (0 : Fin 3) ![0, 4, 1]
    B - A = symmPairMatrix 0 2 ∧ ‖B - A‖ = 1 ∧
      hA.maxEigenvalue = 4 ∧ hB.maxEigenvalue = Real.sqrt 17 ∧
      0 ≤ Real.sqrt 17 - 4 ∧ Real.sqrt 17 - 4 ≤ 1 / 4 := by
  intro A B hA hB
  have hdiff : B - A = symmPairMatrix 0 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, symmRowColMatrix_apply]
  have hnorm : ‖B - A‖ = 1 := by rw [hdiff]; exact opNorm_symmPairMatrix (by decide)
  have hmaxA : hA.maxEigenvalue = 4 := by
    rw [maxEigenvalue_symmRowColMatrix (by rfl), norm_toLp_eq_sqrt_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
  have hmaxB : hB.maxEigenvalue = Real.sqrt 17 := by
    rw [maxEigenvalue_symmRowColMatrix (by rfl), norm_toLp_eq_sqrt_dotProduct]
    congr 1
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  set s2 : ℝ := (Real.sqrt 2)⁻¹
  have hs2_sq : s2 * s2 = 1 / 2 := by
    simp only [s2]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  set v₁ : Fin 3 → ℝ := ![s2, s2, 0]
  have hv₁ : v₁ ⬝ᵥ v₁ = 1 := by
    simp only [v₁, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, hs2_sq]
    norm_num
  have hAv₁ : A *ᵥ v₁ = hA.maxEigenvalue • v₁ := by
    rw [hmaxA]; ext i; fin_cases i <;>
      simp [A, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three, symmRowColMatrix_apply,
        Pi.single_apply]
  have hlam₂ : ∀ w : Fin 3 → ℝ, v₁ ⬝ᵥ w = 0 → w ⬝ᵥ (A *ᵥ w) ≤ 0 * (w ⬝ᵥ w) := fun w hw ↦ by
    simp only [v₁, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero] at hw
    have hs2_ne : s2 ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hw1 : w 1 = -w 0 := by
      have hsum : s2 * (w 0 + w 1) = 0 := by linarith
      linarith [(mul_eq_zero.mp hsum).resolve_left hs2_ne]
    have hquad : w ⬝ᵥ (A *ᵥ w) = 8 * w 0 * w 1 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, symmRowColMatrix_apply,
        Pi.single_apply]; ring
    rw [hquad, hw1, zero_mul]; nlinarith [sq_nonneg (w 0)]
  have hΦ : ‖B - A‖ < (hA.maxEigenvalue - 0) / 2 := by rw [hnorm, hmaxA]; norm_num
  have hrem := resolvent_maxEigenvalue_remainder_bounds hA hB hv₁ hAv₁ hlam₂ hΦ
  have hfirst : v₁ ⬝ᵥ ((B - A) *ᵥ v₁) = 0 := by
    rw [hdiff, dotProduct_symmPairMatrix_mulVec]; simp [v₁]
  have hsecond : ((B - A) *ᵥ v₁) ⬝ᵥ ((B - A) *ᵥ v₁) = 1 / 2 := by
    rw [hdiff, symmPairMatrix_mulVec]
    simp [v₁, dotProduct, Pi.single_apply, hs2_sq]
  rw [hmaxB, hmaxA, hnorm, hfirst, hsecond] at hrem
  refine ⟨hdiff, hnorm, hmaxA, hmaxB, by linarith [hrem.1], ?_⟩
  have hden : ((4 : ℝ) - 0) - 2 * 1 = 2 := by norm_num
  rw [sub_zero, hden] at hrem
  linarith [hrem.2]

end Papers.arxiv_2606_07459
