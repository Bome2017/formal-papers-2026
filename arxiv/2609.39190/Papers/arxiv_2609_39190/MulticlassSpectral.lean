module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirin Panahi, Amirhossein Nazerian, Ali
   Pezeshki, "Dynamics to decision: A mathematical theory of Lyapunov spectra and decision
   boundaries in deep classifiers", arXiv:2609.39190 (v1), https://arxiv.org/abs/2609.39190v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39190.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Regular-Simplex Multiclass Spectrum, Global Softmax Bound, and Leading Direction

Formalization of `prop:cclass-core`, `rem:global-softmax-bound`, and `prop:cclass-direction` in
Section 3.2 (`sec:multiclass-probability`) and Appendix C (`app:multiclass-core`) of Panahi,
Nazerian, and Pezeshki, *Dynamics to decision: A mathematical theory of Lyapunov spectra and
decision boundaries in deep classifiers* (`arXiv:2609.39190v1`).

## Main declarations

* `RegularSimplexGaussianModel.simplex_posterior`,
  `RegularSimplexGaussianModel.simplex_log_posterior_ratio`,
  `RegularSimplexGaussianModel.simplex_active_boundary_iff_voronoi`,
  `RegularSimplexGaussianModel.simplex_gram_identity`,
  `RegularSimplexGaussianModel.fderiv_simplex_posterior`,
  `RegularSimplexGaussianModel.simplex_singularValues_eq`,
  `RegularSimplexGaussianModel.simplex_probExpansion_eq`,
  `RegularSimplexGaussianModel.simplex_probFTMLE_eq` — posterior representation, Voronoi facet
  characterization, simplex Gram identity, Jacobian factorization, full singular spectrum, and
  spectral reduction (`prop:cclass-core`, `eq:simplex-posterior`, `eq:multiclass-full-spectrum`,
  `eq:multiclass-spectral-reduction`).
* `rawExpansion_softmaxCovMatrix_le_half`, `rawExpansion_softmaxCovMatrix_lt_half_of_pos`,
  `RegularSimplexGaussianModel.simplex_probExpansion_le`,
  `RegularSimplexGaussianModel.simplex_probExpansion_lt`,
  `RegularSimplexGaussianModel.tendsto_simplex_probExpansion_facet_ray` — sharp global upper bound
  `1 / 2` on the leading eigenvalue of `G(p)` and unattained supremum along active facets
  (`rem:global-softmax-bound`).
* `RegularSimplexGaussianModel.prop_cclass_direction` — boundary-normal leading singular vector
  and exact facet expansion (`prop:cclass-direction`), together with helper lemmas
  `euclideanSpace_inner_mulVec`, `euclideanSpace_norm_sq_sum`, `softmaxCovOp`, and
  `facetEigenvector`.

## Source correspondence

* Section 3.2 (`sec:multiclass-probability`, `prop:cclass-core`, `rem:global-softmax-bound`,
  `prop:cclass-direction`)
* Appendix C (`app:multiclass-core`)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology Matrix

namespace Papers.arxiv_2609_39190

/-! ### Helper linear-algebra and quadratic-form lemmas -/

section Helpers

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin C)` induced by `G(p)`. -/
abbrev softmaxCovOp {C : ℕ} (p : Fin C → ℝ) :
    EuclideanSpace ℝ (Fin C) →L[ℝ] EuclideanSpace ℝ (Fin C) :=
  (softmaxCovMatrix C p).toEuclideanLin.toContinuousLinearMap

lemma softmaxCovOp_apply {C : ℕ} (p : Fin C → ℝ) (v : EuclideanSpace ℝ (Fin C)) :
    softmaxCovOp p v = (softmaxCovMatrix C p).toEuclideanLin v := rfl

/-- A real symmetric matrix induces a symmetric linear operator on `EuclideanSpace`. -/
lemma isSymmetric_toEuclideanLin_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) : A.toEuclideanLin.IsSymmetric := by
  intro u v; simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change dotProduct v.ofLp (A.mulVec u.ofLp) = dotProduct (A.mulVec v.ofLp) u.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]

lemma euclideanSpace_inner_mulVec {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (u v : EuclideanSpace ℝ (Fin C)) :
    ⟪u, A.toEuclideanLin v⟫ = dotProduct u.ofLp (A.mulVec v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

lemma euclideanSpace_norm_sq_sum {C : ℕ} (w : EuclideanSpace ℝ (Fin C)) :
    ‖w‖ ^ 2 = ∑ i : Fin C, w i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

lemma sum_fin_erase_two {C : ℕ} {i j : Fin C} (hij : i ≠ j) (f : Fin C → ℝ) :
    ∑ r : Fin C, f r = f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

lemma card_fin_erase_two_nonempty {C : ℕ} (hC : 3 ≤ C) {i j : Fin C} (hij : i ≠ j) :
    ((Finset.univ.erase i).erase j).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp
  have hcard : 2 < (Finset.univ : Finset (Fin C)).card := by rw [Finset.card_fin]; omega
  have hc1 := Finset.card_erase_of_mem (Finset.mem_univ i)
  have hc2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  rw [hemp, Finset.card_empty] at hc2; omega

private lemma sum_weighted_sq_sub_mean {C : ℕ} {p : Fin C → ℝ} (hp₁ : ∑ i, p i = 1)
    (w : Fin C → ℝ) :
    (∑ i, p i * w i ^ 2) - (∑ i, p i * w i) ^ 2 = ∑ i, p i * (w i - ∑ k, p k * w k) ^ 2 := by
  set μ : ℝ := ∑ i, p i * w i
  have h : ∑ i, p i * (w i - μ) ^ 2 =
      (∑ i, p i * w i ^ 2) - 2 * μ * (∑ i, p i * w i) + μ ^ 2 * (∑ i, p i) := by
    calc ∑ i, p i * (w i - μ) ^ 2
        = ∑ i, (p i * w i ^ 2 - 2 * μ * (p i * w i) + μ ^ 2 * p i) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, p i * w i ^ 2) - 2 * μ * (∑ i, p i * w i) + μ ^ 2 * (∑ i, p i) := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h, hp₁]
  dsimp [μ]
  ring

/-- Nonnegativity of `wᵀ G(p) w` on `Fin C → ℝ` for every probability vector `p`. -/
lemma dotProduct_softmaxCovMatrix_nonneg {C : ℕ} {p : Fin C → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (w : Fin C → ℝ) :
    0 ≤ dotProduct w ((softmaxCovMatrix C p).mulVec w) := by
  rw [dotProduct_softmaxCovMatrix_mulVec, sum_weighted_sq_sub_mean hp₁]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp₀ i) (sq_nonneg _)

lemma inner_self_le_rawExpansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] E) (x : E) (hx : ‖x‖ = 1) :
    ⟪x, T x⟫ ≤ rawExpansion T := by
  rw [rawExpansion_eq_opNorm]
  calc ⟪x, T x⟫ ≤ ‖x‖ * ‖T x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = ‖T‖ := by rw [hx]; ring

end Helpers

/-! ### Regular-simplex geometry, posterior, and Jacobian (`prop:cclass-core`) -/

section SimplexGeometry

/-- Centered means sum to zero: `∑ i, ν_i = 0`. -/
theorem RegularSimplexGaussianModel.sum_nu {C d : ℕ} (m : RegularSimplexGaussianModel C d) :
    ∑ i : Fin C, m.nu i = 0 := m.sum_centered

/-- Each centered mean has squared norm `‖ν_i‖² = ρ²`. -/
theorem RegularSimplexGaussianModel.norm_sq_nu {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    (i : Fin C) : ‖m.nu i‖ ^ 2 = m.radius ^ 2 := m.norm_sq_centered i

/-- Distinct centered means have inner product `⟪ν_i, ν_j⟫ = -ρ² / (C - 1)`. -/
theorem RegularSimplexGaussianModel.inner_nu_of_ne {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    {i j : Fin C} (hij : i ≠ j) : ⟪m.nu i, m.nu j⟫ = -(m.radius ^ 2 / ((C : ℝ) - 1)) :=
  m.inner_centered_of_ne i j hij

/-- Helper bound `(0 : ℝ) < C - 1` from `3 ≤ C`. -/
lemma RegularSimplexGaussianModel.sub_one_pos {C d : ℕ} (m : RegularSimplexGaussianModel C d) :
    (0 : ℝ) < (C : ℝ) - 1 := by
  have : (3 : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr m.three_le_classes; linarith

/-- Pairwise distance `d_μ > 0`. -/
theorem RegularSimplexGaussianModel.pairwiseDist_pos {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) : 0 < m.pairwiseDist := by
  rw [RegularSimplexGaussianModel.pairwiseDist_def]
  have : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr m.classes_pos; have := m.sub_one_pos
  exact mul_pos m.radius_pos (Real.sqrt_pos.mpr (by positivity))

/-- Squared pairwise distance `d_μ² = 2 C ρ² / (C - 1)`. -/
theorem RegularSimplexGaussianModel.pairwiseDist_sq {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) :
    m.pairwiseDist ^ 2 = 2 * (C : ℝ) * m.radius ^ 2 / ((C : ℝ) - 1) := by
  rw [RegularSimplexGaussianModel.pairwiseDist_def]
  have : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr m.classes_pos; have := m.sub_one_pos
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- Distance between distinct centered means equals `d_μ`. -/
theorem RegularSimplexGaussianModel.norm_nu_sub_nu {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) {i j : Fin C} (hij : i ≠ j) :
    ‖m.nu i - m.nu j‖ = m.pairwiseDist := by
  have hsub := m.sub_one_pos; refine (sq_eq_sq₀ (norm_nonneg _) m.pairwiseDist_pos.le).mp ?_
  rw [norm_sub_sq_real, m.norm_sq_nu i, m.norm_sq_nu j, m.inner_nu_of_ne hij, m.pairwiseDist_sq]
  field_simp [hsub.ne']; ring

/-- Each pairwise boundary normal `n_{ij}` (`i ≠ j`) is a unit vector. -/
theorem RegularSimplexGaussianModel.norm_pairwiseNormal {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) {i j : Fin C} (hij : i ≠ j) :
    ‖m.pairwiseNormal i j‖ = 1 := by
  rw [RegularSimplexGaussianModel.pairwiseNormal_def, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos m.pairwiseDist_pos, m.norm_nu_sub_nu hij, inv_mul_cancel₀ m.pairwiseDist_pos.ne']

/-- Inner product `⟪ν_i, n_{ij}⟫ = d_μ / 2` for `i ≠ j`. -/
theorem RegularSimplexGaussianModel.inner_nu_pairwiseNormal_self_left {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) {i j : Fin C} (hij : i ≠ j) :
    ⟪m.nu i, m.pairwiseNormal i j⟫ = m.pairwiseDist / 2 := by
  rw [RegularSimplexGaussianModel.pairwiseNormal_def]; have hsub := m.sub_one_pos
  rw [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, m.norm_sq_nu i,
    m.inner_nu_of_ne hij, show m.radius ^ 2 - -(m.radius ^ 2 / ((C : ℝ) - 1)) =
      m.pairwiseDist ^ 2 / 2 by rw [m.pairwiseDist_sq]; field_simp [hsub.ne']; ring]
  field_simp [m.pairwiseDist_pos.ne']

/-- Inner product `⟪ν_j, n_{ij}⟫ = -d_μ / 2` for `i ≠ j`. -/
theorem RegularSimplexGaussianModel.inner_nu_pairwiseNormal_self_right {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) {i j : Fin C} (hij : i ≠ j) :
    ⟪m.nu j, m.pairwiseNormal i j⟫ = -(m.pairwiseDist / 2) := by
  rw [RegularSimplexGaussianModel.pairwiseNormal_def]; have hsub := m.sub_one_pos
  rw [inner_smul_right, inner_sub_right, m.inner_nu_of_ne hij.symm, real_inner_self_eq_norm_sq,
    m.norm_sq_nu j, show -(m.radius ^ 2 / ((C : ℝ) - 1)) - m.radius ^ 2 =
      -(m.pairwiseDist ^ 2 / 2) by rw [m.pairwiseDist_sq]; field_simp [hsub.ne']; ring]
  field_simp [m.pairwiseDist_pos.ne']

/-- Inner product `⟪ν_r, n_{ij}⟫ = 0` whenever `r ∉ {i, j}`. -/
theorem RegularSimplexGaussianModel.inner_nu_pairwiseNormal_of_ne {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) {i j r : Fin C}
    (_hij : i ≠ j) (hri : r ≠ i) (hrj : r ≠ j) :
    ⟪m.nu r, m.pairwiseNormal i j⟫ = 0 := by
  rw [RegularSimplexGaussianModel.pairwiseNormal_def, inner_smul_right, inner_sub_right,
    m.inner_nu_of_ne hri, m.inner_nu_of_ne hrj, sub_self, mul_zero]

/-- Isotropic equal-prior Bayes posterior in terms of squared distances to the class means. -/
theorem EqualPriorGaussianModel.bayesPosterior_eq_exp_div {C d : ℕ}
    (g : EqualPriorGaussianModel C d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin C) :
    g.bayesPosterior x i = Real.exp (-‖x - g.means i‖ ^ 2 / (2 * g.sigma ^ 2)) /
      ∑ r : Fin C, Real.exp (-‖x - g.means r‖ ^ 2 / (2 * g.sigma ^ 2)) := by
  rw [EqualPriorGaussianModel.bayesPosterior_apply, EqualPriorGaussianModel.mixtureDensity_apply]
  simp_rw [EqualPriorGaussianModel.classCondDensity_apply,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  set S : Matrix (Fin d) (Fin d) ℝ := (g.sigma ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hσ2 : g.sigma ^ 2 ≠ 0 := (sq_pos_of_pos g.sigma_pos).ne'
  have hSinv : S⁻¹ = (g.sigma ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := Matrix.inv_eq_left_inv
    (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hσ2, one_smul,
      Matrix.one_mul])
  have hquad : ∀ r : Fin C, -⟪x - g.means r, S⁻¹.toEuclideanLin (x - g.means r)⟫ / 2 =
      -‖x - g.means r‖ ^ 2 / (2 * g.sigma ^ 2) := fun r => by
    rw [show S⁻¹.toEuclideanLin (x - g.means r) = (g.sigma ^ 2)⁻¹ • (x - g.means r) by
      ext k; rw [hSinv]; simp, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hσ2]
  set K₀ : ℝ :=
    (1 / (C : ℝ)) * ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  have hK₀ : K₀ ≠ 0 := by
    have : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr g.classes_pos; have : 0 < S.det := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_pos (sq_pos_of_pos g.sigma_pos) _
    positivity
  rw [Finset.mul_sum]
  simp_rw [hquad, show ∀ e : ℝ, (1 / (C : ℝ)) * ((2 * Real.pi) ^
      (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) * e) = K₀ * e from
    fun e => by dsimp [K₀]; ring, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hK₀

/-- Regular-simplex posterior formula (`prop:cclass-core`, `eq:simplex-posterior`):
`η_i(x) = exp(⟪ν_i, x - c⟫ / σ²) / ∑_r exp(⟪ν_r, x - c⟫ / σ²)`. -/
theorem RegularSimplexGaussianModel.simplex_posterior {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin C) :
    m.bayesPosterior x i = Real.exp (⟪m.nu i, x - m.center⟫ / m.sigma ^ 2) /
      ∑ r : Fin C, Real.exp (⟪m.nu r, x - m.center⟫ / m.sigma ^ 2) := by
  rw [m.toEqualPriorGaussianModel.bayesPosterior_eq_exp_div]
  have hσ2 : m.sigma ^ 2 ≠ 0 := (sq_pos_of_pos m.sigma_pos).ne'
  set α : ℝ := (-‖x - m.center‖ ^ 2 - m.radius ^ 2) / (2 * m.sigma ^ 2)
  have hexp : ∀ r : Fin C, Real.exp (-‖x - m.means r‖ ^ 2 / (2 * m.sigma ^ 2)) =
      Real.exp α * Real.exp (⟪m.nu r, x - m.center⟫ / m.sigma ^ 2) := fun r => by
    rw [← Real.exp_add]; congr 1
    rw [show x - m.means r = (x - m.center) - m.nu r by
        rw [RegularSimplexGaussianModel.nu_def]; abel,
      norm_sub_sq_real, m.norm_sq_nu r, real_inner_comm (x - m.center) (m.nu r)]
    dsimp [α]; field_simp [hσ2]; ring
  simp_rw [hexp, ← Finset.mul_sum]; exact mul_div_mul_left _ _ (Real.exp_ne_zero α)

/-- Vectorized simplex posterior coincides with `softmaxVec` applied to `r ↦ ⟪ν_r, x - c⟫ / σ²`. -/
theorem RegularSimplexGaussianModel.simplex_posterior_eq_softmaxVec {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) (x : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (m.bayesPosterior x) =
      softmaxVec C (WithLp.toLp 2 fun r => ⟪m.nu r, x - m.center⟫ / m.sigma ^ 2) := by
  ext i; rw [WithLp.ofLp_toLp, m.simplex_posterior, softmaxVec_apply, Finset.softmax_apply]

/-- Identifiable pairwise log-posterior ratio (`prop:cclass-core`):
`log(η_i(x) / η_j(x)) = (d_μ / σ²) r_{ij}(x)`. -/
theorem RegularSimplexGaussianModel.simplex_log_posterior_ratio {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin C) :
    Real.log (m.bayesPosterior x i / m.bayesPosterior x j) =
      (m.pairwiseDist / m.sigma ^ 2) * m.signedCoord i j x := by
  rw [m.simplex_posterior x i, m.simplex_posterior x j]
  have hZ : (∑ r : Fin C, Real.exp (⟪m.nu r, x - m.center⟫ / m.sigma ^ 2)) ≠ 0 :=
    (Finset.sum_exp_pos ⟨i, Finset.mem_univ i⟩ _).ne'
  rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub, Real.log_exp]
  have hnu : m.nu i - m.nu j = m.pairwiseDist • m.pairwiseNormal i j := by
    rw [RegularSimplexGaussianModel.pairwiseNormal_def, smul_smul,
      mul_inv_cancel₀ m.pairwiseDist_pos.ne', one_smul]
  rw [RegularSimplexGaussianModel.signedCoord_def, ← sub_div, ← inner_sub_left, hnu,
    inner_smul_left, RCLike.conj_to_real]; ring

/-- Any softmax logit vector `ℓ` realizing `m.bayesPosterior x` satisfies
`ℓ_i - ℓ_j = (d_μ / σ²) r_{ij}(x)`. -/
theorem RegularSimplexGaussianModel.simplex_logit_diff {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) (x : EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin C)) (hℓ : ∀ r, softmaxVec C ℓ r = m.bayesPosterior x r)
    (i j : Fin C) : ℓ i - ℓ j = (m.pairwiseDist / m.sigma ^ 2) * m.signedCoord i j x := by
  rw [← log_softmaxVec_div ℓ i j, hℓ i, hℓ j, m.simplex_log_posterior_ratio]

/-- Active multiclass Bayes boundaries coincide with active Euclidean Voronoi facets of the means
(`prop:cclass-core`). -/
theorem RegularSimplexGaussianModel.simplex_active_boundary_iff_voronoi {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin C) :
    x ∈ activeBoundaryFacet m.bayesPosterior i j ↔ i ≠ j ∧ ‖x - m.means i‖ = ‖x - m.means j‖ ∧
      ∀ r, r ≠ i → r ≠ j → ‖x - m.means i‖ < ‖x - m.means r‖ := by
  have hZ : 0 < ∑ r : Fin C, Real.exp (-‖x - m.means r‖ ^ 2 / (2 * m.sigma ^ 2)) :=
    Finset.sum_exp_pos ⟨i, Finset.mem_univ i⟩ _
  have := m.sigma_pos
  have h2σ : 0 < 2 * m.sigma ^ 2 := by positivity
  have heq_iff :
      m.bayesPosterior x i = m.bayesPosterior x j ↔ ‖x - m.means i‖ = ‖x - m.means j‖ := by
    rw [m.toEqualPriorGaussianModel.bayesPosterior_eq_exp_div,
      m.toEqualPriorGaussianModel.bayesPosterior_eq_exp_div, div_left_inj₀ hZ.ne', Real.exp_eq_exp,
      div_left_inj₀ h2σ.ne', neg_inj, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hlt_iff : ∀ r, m.bayesPosterior x r < m.bayesPosterior x i ↔
      ‖x - m.means i‖ < ‖x - m.means r‖ := fun r => by
    rw [m.toEqualPriorGaussianModel.bayesPosterior_eq_exp_div,
      m.toEqualPriorGaussianModel.bayesPosterior_eq_exp_div, div_lt_div_iff_of_pos_right hZ,
      Real.exp_lt_exp, div_lt_div_iff_of_pos_right h2σ, neg_lt_neg_iff,
      sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [activeBoundaryFacet_iff, heq_iff, hlt_iff]

/-- Centered mean matrix `V ∈ ℝ^{C × d}` whose rows are `ν_iᵀ`. -/
def RegularSimplexGaussianModel.centeredMeanMatrix {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) : Matrix (Fin C) (Fin d) ℝ :=
  Matrix.of fun i k => m.nu i k

/-- Regular-simplex Gram identity (`prop:cclass-core`):
`V Vᵀ = (d_μ² / 2) (I_C - C⁻¹ 1 1ᵀ)`. -/
theorem RegularSimplexGaussianModel.simplex_gram_identity {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) :
    m.centeredMeanMatrix * m.centeredMeanMatrixᵀ =
      (m.pairwiseDist ^ 2 / 2) • (1 - (1 / (C : ℝ)) • Matrix.of fun _ _ => (1 : ℝ)) := by
  have hC : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr m.classes_pos; have hsub := m.sub_one_pos; ext i j
  simp only [RegularSimplexGaussianModel.centeredMeanMatrix, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [show ∑ k : Fin d, m.nu i k * m.nu j k = ⟪m.nu i, m.nu j⟫ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]]
  by_cases hij : i = j
  · subst hij; rw [real_inner_self_eq_norm_sq, m.norm_sq_nu i, m.pairwiseDist_sq]
    simp only [↓reduceIte]; field_simp [hC.ne', hsub.ne']
  · rw [m.inner_nu_of_ne hij, m.pairwiseDist_sq]
    simp only [hij, ↓reduceIte]; field_simp [hC.ne', hsub.ne']; ring

/-- Fréchet derivative of the regular-simplex posterior (`prop:cclass-core`):
`Dη(x) = σ⁻² G(η(x)) V`. -/
theorem RegularSimplexGaussianModel.fderiv_simplex_posterior {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z => WithLp.toLp 2 (m.bayesPosterior z))
      ((m.sigma ^ 2)⁻¹ • (softmaxCovMatrix C (m.bayesPosterior x) *
        m.centeredMeanMatrix).toEuclideanLin.toContinuousLinearMap) x := by
  rw [show (fun z => WithLp.toLp 2 (m.bayesPosterior z)) =
      softmaxVec C ∘ fun z => WithLp.toLp 2 fun r => ⟪m.nu r, z - m.center⟫ / m.sigma ^ 2 from
    funext fun z => m.simplex_posterior_eq_softmaxVec z]
  let L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin C) :=
    (m.sigma ^ 2)⁻¹ • m.centeredMeanMatrix.toEuclideanLin.toContinuousLinearMap
  have hL : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) =>
      WithLp.toLp 2 fun r => ⟪m.nu r, z - m.center⟫ / m.sigma ^ 2) L₀ x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]; have hlin : ∀ h : EuclideanSpace ℝ (Fin d),
        (WithLp.toLp 2 fun r => ⟪m.nu r, x + h - m.center⟫ / m.sigma ^ 2) -
          (WithLp.toLp 2 fun r => ⟪m.nu r, x - m.center⟫ / m.sigma ^ 2) - L₀ h = 0 := fun h => by
      ext r; simp only [PiLp.sub_apply, PiLp.zero_apply]
      rw [show (L₀ h).ofLp r = (m.sigma ^ 2)⁻¹ * ∑ k : Fin d, m.nu r k * h k by
        simp [L₀, RegularSimplexGaussianModel.centeredMeanMatrix, Matrix.mulVec, dotProduct],
        show x + h - m.center = (x - m.center) + h by abel, inner_add_right, add_div,
        add_sub_cancel_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, inv_mul_eq_div, Finset.sum_div]
      exact sub_eq_zero.mpr (Finset.sum_congr rfl fun k _ => by ring)
    exact (Asymptotics.isLittleO_zero (fun h : EuclideanSpace ℝ (Fin d) => h) (nhds 0)).congr'
      (Eventually.of_forall fun h => (hlin h).symm) (Eventually.of_forall fun _ => rfl)
  refine ((hasFDerivAt_softmaxVec
    (WithLp.toLp 2 fun r => ⟪m.nu r, x - m.center⟫ / m.sigma ^ 2)).comp x hL).congr_fderiv ?_
  ext v r; have hp : softmaxVec C (WithLp.toLp 2 fun s => ⟪m.nu s, x - m.center⟫ / m.sigma ^ 2) =
      WithLp.toLp 2 (m.bayesPosterior x) := (m.simplex_posterior_eq_softmaxVec x).symm
  simp only [L₀, ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', hp]
  change (∑ s : Fin C, softmaxCovMatrix C (m.bayesPosterior x) r s *
      ((m.sigma ^ 2)⁻¹ * ∑ k : Fin d, m.centeredMeanMatrix s k * v k)) =
    (m.sigma ^ 2)⁻¹ * ∑ k : Fin d,
      (∑ s : Fin C, softmaxCovMatrix C (m.bayesPosterior x) r s * m.centeredMeanMatrix s k) * v k
  have h1 : ∀ s : Fin C, softmaxCovMatrix C (m.bayesPosterior x) r s *
      ((m.sigma ^ 2)⁻¹ * ∑ k : Fin d, m.centeredMeanMatrix s k * v k) =
      ∑ k : Fin d, (m.sigma ^ 2)⁻¹ *
        (softmaxCovMatrix C (m.bayesPosterior x) r s * m.centeredMeanMatrix s k * v k) := by
    intro s
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : (m.sigma ^ 2)⁻¹ * ∑ k : Fin d,
      (∑ s : Fin C, softmaxCovMatrix C (m.bayesPosterior x) r s * m.centeredMeanMatrix s k) * v k =
      ∑ k : Fin d, ∑ s : Fin C, (m.sigma ^ 2)⁻¹ *
        (softmaxCovMatrix C (m.bayesPosterior x) r s * m.centeredMeanMatrix s k * v k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm, ← h2]

/-- Matrix multiplication corresponds to composition of `Matrix.toEuclideanLin`. -/
lemma toEuclideanLin_mul {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext v i; simp [Matrix.mulVec_mulVec]

/-- Scalar multiplication commutes with `Matrix.toEuclideanLin`. -/
lemma toEuclideanLin_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • A).toEuclideanLin = c • A.toEuclideanLin := by
  ext v i; simp [Matrix.mulVec]

/-- Gram factorization `Dη(x) Dη(x)ᵀ = (d_μ² / (2 σ⁴)) G(η(x))²` (`prop:cclass-core`). -/
theorem RegularSimplexGaussianModel.fderiv_simplex_posterior_comp_adjoint {C d : ℕ}
    (m : RegularSimplexGaussianModel C d) (x : EuclideanSpace ℝ (Fin d)) :
    let ηVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C) :=
      fun z => WithLp.toLp 2 (m.bayesPosterior z)
    (fderiv ℝ ηVec x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin C)).comp
        (fderiv ℝ ηVec x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin C)).adjoint =
      ((m.pairwiseDist ^ 2 / (2 * m.sigma ^ 4)) •
        (softmaxCovMatrix C (m.bayesPosterior x)) ^ 2).toEuclideanLin := by
  intro ηVec
  rw [congr_arg ContinuousLinearMap.toLinearMap (m.fderiv_simplex_posterior x).fderiv,
    ContinuousLinearMap.toLinearMap_smul]
  set G : Matrix (Fin C) (Fin C) ℝ := softmaxCovMatrix C (m.bayesPosterior x)
  set V : Matrix (Fin C) (Fin d) ℝ := m.centeredMeanMatrix
  have hGsymm : Gᵀ = G := softmaxCovMatrix_isSymm (m.bayesPosterior x)
  change ((m.sigma ^ 2)⁻¹ • (G * V).toEuclideanLin).comp
      ((m.sigma ^ 2)⁻¹ • (G * V).toEuclideanLin).adjoint = _
  rw [show ((m.sigma ^ 2)⁻¹ • (G * V).toEuclideanLin).adjoint =
      (m.sigma ^ 2)⁻¹ • (Vᵀ * G).toEuclideanLin by
    rw [map_smul, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hGsymm],
    LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← toEuclideanLin_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc V, m.simplex_gram_identity, Matrix.smul_mul,
    Matrix.mul_smul, toEuclideanLin_smul, smul_smul]
  have hones : (1 - (1 / (C : ℝ)) • Matrix.of fun _ _ => (1 : ℝ)) * G = G := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    have hJG : (Matrix.of fun _ _ => (1 : ℝ)) * G = 0 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply]
      rw [show ∑ k : Fin C, G k s = (G.mulVec 1) s by
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
        exact Finset.sum_congr rfl fun k _ => (congr_fun (congr_fun hGsymm k) s).symm,
        softmaxCovMatrix_mulVec_one (m.sum_bayesPosterior x), Pi.zero_apply]
    rw [hJG, smul_zero, sub_zero]
  rw [hones, toEuclideanLin_smul, pow_two G]; congr 1
  have hσ2 : m.sigma ^ 2 ≠ 0 := (sq_pos_of_pos m.sigma_pos).ne'; field_simp [hσ2]

/-- Eigenvalues of `G(p).toEuclideanLin` are nonnegative for any probability vector `p`. -/
lemma softmaxCovMatrix_eigenvalues_nonneg {C : ℕ} {p : Fin C → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hfinC : Module.finrank ℝ (EuclideanSpace ℝ (Fin C)) = C) (k : Fin C) :
    0 ≤ (isSymmetric_toEuclideanLin_of_isSymm (softmaxCovMatrix_isSymm p)).eigenvalues hfinC k := by
  set G := (softmaxCovMatrix C p).toEuclideanLin
  have hGsymm : G.IsSymmetric := isSymmetric_toEuclideanLin_of_isSymm (softmaxCovMatrix_isSymm p)
  let e := hGsymm.eigenvectorBasis hfinC
  rw [← show ⟪e k, G (e k)⟫ = hGsymm.eigenvalues hfinC k by
    rw [hGsymm.apply_eigenvectorBasis hfinC k, inner_smul_right, real_inner_self_eq_norm_sq,
      e.norm_eq_one k]; simp, euclideanSpace_inner_mulVec]
  exact dotProduct_softmaxCovMatrix_nonneg hp₀ hp₁ (e k).ofLp

/-- Singular values of `G(p).toEuclideanLin` coincide with its ordered eigenvalues. -/
theorem softmaxCovMatrix_singularValues_eq_eigenvalues {C : ℕ} {p : Fin C → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hfinC : Module.finrank ℝ (EuclideanSpace ℝ (Fin C)) = C) (k : Fin C) :
    (softmaxCovMatrix C p).toEuclideanLin.singularValues k =
      (isSymmetric_toEuclideanLin_of_isSymm (softmaxCovMatrix_isSymm p)).eigenvalues hfinC k := by
  set G := (softmaxCovMatrix C p).toEuclideanLin
  have hGsymm : G.IsSymmetric := isSymmetric_toEuclideanLin_of_isSymm (softmaxCovMatrix_isSymm p)
  let e := hGsymm.eigenvectorBasis hfinC
  have hsq : G.singularValues k ^ 2 = (hGsymm.eigenvalues hfinC k) ^ 2 := by
    refine G.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
      (fun a b hab => pow_le_pow_left₀ (softmaxCovMatrix_eigenvalues_nonneg hp₀ hp₁ hfinC b)
        (hGsymm.eigenvalues_antitone hfinC hab) 2) (fun i => ?_) k
    rw [hGsymm.adjoint_eq, LinearMap.comp_apply, hGsymm.apply_eigenvectorBasis hfinC i,
      map_smul, hGsymm.apply_eigenvectorBasis hfinC i, smul_smul, sq]; rfl
  exact (sq_eq_sq₀ (G.singularValues_nonneg k)
    (softmaxCovMatrix_eigenvalues_nonneg hp₀ hp₁ hfinC k)).mp hsq

/-- When `0 < C`, `rawExpansion G(p)` is attained by a unit eigenvector of `G(p)`. -/
lemma exists_unit_eigenvector_rawExpansion_softmaxCovMatrix {C : ℕ} (hC : 0 < C)
    {p : Fin C → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    ∃ w : EuclideanSpace ℝ (Fin C), ‖w‖ = 1 ∧ (softmaxCovMatrix C p).toEuclideanLin w =
      rawExpansion (softmaxCovMatrix C p).toEuclideanLin.toContinuousLinearMap • w := by
  set G := (softmaxCovMatrix C p).toEuclideanLin
  have hfinC : Module.finrank ℝ (EuclideanSpace ℝ (Fin C)) = C := finrank_euclideanSpace_fin
  have hGsymm : G.IsSymmetric := isSymmetric_toEuclideanLin_of_isSymm (softmaxCovMatrix_isSymm p)
  refine ⟨hGsymm.eigenvectorBasis hfinC ⟨0, hC⟩,
    (hGsymm.eigenvectorBasis hfinC).norm_eq_one ⟨0, hC⟩, ?_⟩
  change G ((hGsymm.eigenvectorBasis hfinC) ⟨0, hC⟩) =
    G.singularValues (⟨0, hC⟩ : Fin C) • (hGsymm.eigenvectorBasis hfinC) ⟨0, hC⟩
  rw [softmaxCovMatrix_singularValues_eq_eigenvalues hp₀ hp₁ hfinC ⟨0, hC⟩]
  exact hGsymm.apply_eigenvectorBasis hfinC ⟨0, hC⟩

/-- Singular values of `G(p).toEuclideanLin` vanish from `C - 1` onward whenever `p` is a
probability vector on `Fin C`. -/
theorem softmaxCovMatrix_singularValues_of_ge {C : ℕ} {p : Fin C → ℝ}
    (hp₁ : ∑ i, p i = 1) {j : ℕ} (hj : C - 1 ≤ j) :
    (softmaxCovMatrix C p).toEuclideanLin.singularValues j = 0 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · exact (softmaxCovMatrix 0 p).toEuclideanLin.singularValues_of_finrank_le (by simp)
  · set G := (softmaxCovMatrix C p).toEuclideanLin
    rw [G.singularValues_eq_zero_iff_le_finrank_range]
    have hker : 1 ≤ Module.finrank ℝ (LinearMap.ker G) := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]; intro hbot
      let v₁ : EuclideanSpace ℝ (Fin C) := WithLp.toLp 2 1
      have hv₁_mem : v₁ ∈ LinearMap.ker G := by
        rw [LinearMap.mem_ker]; ext i; change ((softmaxCovMatrix C p).mulVec 1) i = 0
        rw [softmaxCovMatrix_mulVec_one hp₁, Pi.zero_apply]
      rw [hbot, Submodule.mem_bot] at hv₁_mem; have h0 : v₁ ⟨0, hC⟩ = 0 := by rw [hv₁_mem]; rfl
      simp [v₁] at h0
    have hrank := LinearMap.finrank_range_add_finrank_ker G
    rw [finrank_euclideanSpace_fin] at hrank; omega

/-- Full singular spectrum of `Dp⋆(x)` (`prop:cclass-core`, `eq:multiclass-full-spectrum`):
`σ_j(Dp⋆(x)) = (d_μ / (√2 σ²)) σ_j(G(η(x)))` for every `j : ℕ`, vanishing for `j ≥ C - 1`. -/
theorem RegularSimplexGaussianModel.simplex_singularValues_eq {C d : ℕ}
    (m : RegularSimplexGaussianModel C d)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C)}
    (_hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    (fderiv ℝ pStar x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin C)).singularValues j =
      (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) *
        (softmaxCovMatrix C (m.bayesPosterior x)).toEuclideanLin.singularValues j := by
  have hpFun : pStar = fun z => WithLp.toLp 2 (m.bayesPosterior z) := funext hpEq
  set J : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin C) :=
    (fderiv ℝ pStar x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin C))
  set G := (softmaxCovMatrix C (m.bayesPosterior x)).toEuclideanLin
  set c : ℝ := m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)
  have hc_pos : 0 < c := by have hd := m.pairwiseDist_pos; have hσ := m.sigma_pos; positivity
  have hfinC : Module.finrank ℝ (EuclideanSpace ℝ (Fin C)) = C := finrank_euclideanSpace_fin
  by_cases hj : j < C
  · have hGsymm : G.IsSymmetric :=
      isSymmetric_toEuclideanLin_of_isSymm (softmaxCovMatrix_isSymm (m.bayesPosterior x))
    let e := hGsymm.eigenvectorBasis hfinC; let μ := hGsymm.eigenvalues hfinC
    have hp₀ : ∀ r, 0 ≤ m.bayesPosterior x r := fun r => (m.bayesPosterior_pos x r).le
    have hμ_nonneg : ∀ k : Fin C, 0 ≤ μ k :=
      softmaxCovMatrix_eigenvalues_nonneg hp₀ (m.sum_bayesPosterior x) hfinC
    have hJ_sq : J.adjoint.singularValues j ^ 2 = (c * μ ⟨j, hj⟩) ^ 2 := by
      have hJ_gram : LinearMap.adjoint J.adjoint ∘ₗ J.adjoint = (c ^ 2) • (G ∘ₗ G) := by
        rw [LinearMap.adjoint_adjoint]; have hgram := m.fderiv_simplex_posterior_comp_adjoint x
        dsimp at hgram; rw [← hpFun] at hgram; change J.comp J.adjoint = _ at hgram
        rw [hgram, toEuclideanLin_smul, pow_two (softmaxCovMatrix _ _), toEuclideanLin_mul]
        congr 1; dsimp [c]; have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hsq2]; rw [hsq2]
      refine J.adjoint.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
        (fun a b hab => pow_le_pow_left₀ (mul_nonneg hc_pos.le (hμ_nonneg b))
          (mul_le_mul_of_nonneg_left (hGsymm.eigenvalues_antitone hfinC hab) hc_pos.le) 2)
        (fun i => ?_) ⟨j, hj⟩
      rw [hJ_gram, LinearMap.smul_apply, LinearMap.comp_apply,
        hGsymm.apply_eigenvectorBasis hfinC i, map_smul, hGsymm.apply_eigenvectorBasis hfinC i,
        smul_smul, smul_smul]; exact congr_arg (· • e i) (by dsimp [μ]; ring)
    have hJk : J.adjoint.singularValues j = c * μ ⟨j, hj⟩ :=
      (sq_eq_sq₀ (J.adjoint.singularValues_nonneg j)
        (mul_nonneg hc_pos.le (hμ_nonneg ⟨j, hj⟩))).mp hJ_sq
    rw [← J.singularValues_adjoint, hJk,
      softmaxCovMatrix_singularValues_eq_eigenvalues hp₀ (m.sum_bayesPosterior x) hfinC ⟨j, hj⟩]
  · have hj_ge : C ≤ j := Nat.not_lt.mp hj
    rw [J.singularValues_of_finrank_le_right (hfinC.symm ▸ hj_ge),
      G.singularValues_of_finrank_le (hfinC.symm ▸ hj_ge), mul_zero]

/-- Trailing singular values `σ_j(Dp⋆(x))` vanish for `j ≥ C - 1` (`prop:cclass-core`). -/
theorem RegularSimplexGaussianModel.simplex_singularValues_of_ge {C d : ℕ}
    (m : RegularSimplexGaussianModel C d)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    (x : EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : C - 1 ≤ j) :
    (fderiv ℝ pStar x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin C)).singularValues j =
      0 := by
  rw [m.simplex_singularValues_eq hpDiff hpEq x j,
    softmaxCovMatrix_singularValues_of_ge (m.sum_bayesPosterior x) hj, mul_zero]

/-- Probability-endpoint raw expansion reduction (`prop:cclass-core`,
`eq:multiclass-spectral-reduction`): `Λ_p(x) = (d_μ / (√2 σ²)) Λ(G(η(x)))`. -/
theorem RegularSimplexGaussianModel.simplex_probExpansion_eq {C d : ℕ}
    (m : RegularSimplexGaussianModel C d)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    (x : EuclideanSpace ℝ (Fin d)) :
    probExpansion pStar x = (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) *
      rawExpansion (softmaxCovMatrix C (m.bayesPosterior x)).toEuclideanLin.toContinuousLinearMap :=
  m.simplex_singularValues_eq hpDiff hpEq x 0

/-- Probability-endpoint FTMLE formula (`prop:cclass-core`,
`eq:multiclass-spectral-reduction`): `λ_p(x) = (K + 2)⁻¹ log Λ_p(x)`. -/
theorem RegularSimplexGaussianModel.simplex_probFTMLE_eq {C d : ℕ}
    (_m : RegularSimplexGaussianModel C d) (K : ℕ)
    (pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C))
    (x : EuclideanSpace ℝ (Fin d)) :
    probFTMLE K pStar x = (1 / ((K + 2 : ℕ) : ℝ)) * Real.log (probExpansion pStar x) := rfl

end SimplexGeometry

/-! ### Global softmax expansion bound (`rem:global-softmax-bound`) -/

section GlobalSoftmaxBound

private lemma softmaxCovMatrix_quad_add_range {C : ℕ} {p : Fin C → ℝ} (hp₁ : ∑ i, p i = 1)
    (w : EuclideanSpace ℝ (Fin C)) (m₀ M : ℝ) :
    dotProduct w.ofLp ((softmaxCovMatrix C p).mulVec w.ofLp) +
      ∑ i, p i * ((w i - m₀) * (M - w i)) = ((∑ i, p i * w i) - m₀) * (M - ∑ i, p i * w i) := by
  rw [dotProduct_softmaxCovMatrix_mulVec, sum_weighted_sq_sub_mean hp₁]; set μ : ℝ := ∑ i, p i * w i
  have hterm : ∀ i : Fin C, p i * (w i - μ) ^ 2 + p i * ((w i - m₀) * (M - w i)) =
      (M + m₀ - 2 * μ) * (p i * w i) + (μ ^ 2 - m₀ * M) * p i := fun i => by ring
  rw [← Finset.sum_add_distrib]; simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hp₁]
  dsimp [μ]; ring

private lemma span_sq_le_two_of_unit {C : ℕ} {w : EuclideanSpace ℝ (Fin C)} (hw : ‖w‖ = 1)
    (imax imin : Fin C) : (w imax - w imin) ^ 2 ≤ 2 := by
  have hnorm_sq : ∑ i : Fin C, w i ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
    rwa [euclideanSpace_norm_sq_sum] at h1
  by_cases heq : imax = imin
  · subst heq; norm_num
  · rw [sum_fin_erase_two heq (fun i => w i ^ 2)] at hnorm_sq
    have : 0 ≤ ∑ i ∈ (Finset.univ.erase imax).erase imin, w i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have : 0 ≤ (w imax + w imin) ^ 2 := sq_nonneg _; linarith

/-- Popoviciu-type variance bound on the unit sphere: for any probability vector `p` and unit
vector `w`, `wᵀ G(p) w ≤ 1 / 2` (`rem:global-softmax-bound`). -/
theorem dotProduct_softmaxCovMatrix_le_half {C : ℕ} {p : Fin C → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (w : EuclideanSpace ℝ (Fin C)) (hw : ‖w‖ = 1) :
    dotProduct w.ofLp ((softmaxCovMatrix C p).mulVec w.ofLp) ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simp at hp₁
  have : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp hC
  have hne : (Finset.univ : Finset (Fin C)).Nonempty := Finset.univ_nonempty
  set μ : ℝ := ∑ i, p i * w i; set M : ℝ := Finset.univ.sup' hne fun i => w i
  set m₀ : ℝ := Finset.univ.inf' hne fun i => w i
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' hne fun i => w i
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' hne fun i => w i
  have : 0 ≤ ∑ i, p i * ((w i - m₀) * (M - w i)) := Finset.sum_nonneg fun i _ => mul_nonneg (hp₀ i)
    (mul_nonneg (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)))
      (sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ i))))
  have := softmaxCovMatrix_quad_add_range hp₁ w m₀ M
  have : (μ - m₀) * (M - μ) ≤ (M - m₀) ^ 2 / 4 := by
    have : 0 ≤ ((μ - m₀) - (M - μ)) ^ 2 := sq_nonneg _; linarith
  have : (M - m₀) ^ 2 ≤ 2 := by
    dsimp [M, m₀]
    rw [himax, himin]
    exact span_sq_le_two_of_unit hw imax imin
  linarith

/-- Global spectral bound (`rem:global-softmax-bound`): for every probability vector `p`,
`Λ(G(p)) ≤ 1 / 2`. -/
theorem rawExpansion_softmaxCovMatrix_le_half {C : ℕ} {p : Fin C → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    rawExpansion (softmaxCovMatrix C p).toEuclideanLin.toContinuousLinearMap ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simp at hp₁
  obtain ⟨w, hw_norm, hw_ev⟩ := exists_unit_eigenvector_rawExpansion_softmaxCovMatrix hC hp₀ hp₁
  have hinner : ⟪w, (softmaxCovMatrix C p).toEuclideanLin w⟫ = rawExpansion (softmaxCovOp p) := by
    rw [hw_ev, inner_smul_right, real_inner_self_eq_norm_sq, hw_norm]; ring
  rw [← hinner, euclideanSpace_inner_mulVec]
  exact dotProduct_softmaxCovMatrix_le_half hp₀ hp₁ w hw_norm

/-- Strict inequality `Λ(G(p)) < 1 / 2` when `3 ≤ C` and every component of `p` is strictly
positive (`rem:global-softmax-bound`). -/
theorem rawExpansion_softmaxCovMatrix_lt_half_of_pos {C : ℕ} (hC3 : 3 ≤ C) {p : Fin C → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1) :
    rawExpansion (softmaxCovMatrix C p).toEuclideanLin.toContinuousLinearMap < 1 / 2 := by
  refine lt_of_le_of_ne (rawExpansion_softmaxCovMatrix_le_half (fun i => (hp₀ i).le) hp₁)
    fun heq => ?_
  have hC : 0 < C := by omega
  have : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp hC
  obtain ⟨w, hw_norm, hw_ev⟩ :=
    exists_unit_eigenvector_rawExpansion_softmaxCovMatrix hC (fun i => (hp₀ i).le) hp₁
  have : dotProduct w.ofLp ((softmaxCovMatrix C p).mulVec w.ofLp) = 1 / 2 := by
    rw [← euclideanSpace_inner_mulVec, hw_ev, heq, inner_smul_right,
      real_inner_self_eq_norm_sq, hw_norm]; ring
  have hne : (Finset.univ : Finset (Fin C)).Nonempty := Finset.univ_nonempty
  set μ : ℝ := ∑ i, p i * w i; set M : ℝ := Finset.univ.sup' hne fun i => w i
  set m₀ : ℝ := Finset.univ.inf' hne fun i => w i
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' hne fun i => w i
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' hne fun i => w i
  have : 0 ≤ ∑ i, p i * ((w i - m₀) * (M - w i)) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp₀ i).le (mul_nonneg (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)))
      (sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ i))))
  have := softmaxCovMatrix_quad_add_range hp₁ w m₀ M
  have : (μ - m₀) * (M - μ) ≤ (M - m₀) ^ 2 / 4 := by
    have : 0 ≤ ((μ - m₀) - (M - μ)) ^ 2 := sq_nonneg _; linarith
  have : (M - m₀) ^ 2 ≤ 2 := by
    dsimp [M, m₀]
    rw [himax, himin]
    exact span_sq_le_two_of_unit hw_norm imax imin
  have hrange_zero : ∑ i, p i * ((w i - m₀) * (M - w i)) = 0 := by linarith
  have hspan_eq : (w imax - w imin) ^ 2 = 2 := by rw [← himax, ← himin]; linarith
  have himax_ne : imax ≠ imin := fun h => by rw [h, sub_self] at hspan_eq; norm_num at hspan_eq
  obtain ⟨k, hk⟩ := card_fin_erase_two_nonempty hC3 himax_ne
  have hnorm_sq : ∑ i : Fin C, w i ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
    rwa [euclideanSpace_norm_sq_sum] at h1
  rw [sum_fin_erase_two himax_ne (fun i => w i ^ 2),
    ← Finset.add_sum_erase ((Finset.univ.erase imax).erase imin) (fun i => w i ^ 2) hk] at hnorm_sq
  have : 0 ≤ ∑ i ∈ ((Finset.univ.erase imax).erase imin).erase k, w i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have : 0 ≤ (w imax + w imin) ^ 2 := sq_nonneg _
  have htwo_eq : w imax ^ 2 + w imin ^ 2 = 1 := by linarith [sq_nonneg (w k)]
  have hwk_zero : w k = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (w k)])
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hp₀ i).le (mul_nonneg (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)))
      (sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ i))))] at hrange_zero
  rcases mul_eq_zero.mp (hrange_zero k (Finset.mem_univ k)) with hp_zero | hprod_zero
  · exact (hp₀ k).ne' hp_zero
  · rw [hwk_zero, zero_sub, sub_zero] at hprod_zero
    rcases mul_eq_zero.mp hprod_zero with hm₀_zero | hM_zero
    · have : w imin = 0 := by rw [← himin]; exact neg_eq_zero.mp hm₀_zero
      rw [this] at hspan_eq htwo_eq; linarith
    · have : w imax = 0 := by rw [← himax]; exact hM_zero
      rw [this] at hspan_eq htwo_eq; linarith

/-- Global upper bound on the regular-simplex probability expansion (`rem:global-softmax-bound`):
`Λ_p(x) ≤ d_μ / (2 √2 σ²)` for all `x ∈ ℝ^d`. -/
theorem RegularSimplexGaussianModel.simplex_probExpansion_le
    {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    (x : EuclideanSpace ℝ (Fin d)) :
    probExpansion pStar x ≤ m.pairwiseDist / (2 * Real.sqrt 2 * m.sigma ^ 2) := by
  rw [m.simplex_probExpansion_eq hpDiff hpEq x]
  have hc : 0 ≤ m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2) := by
    have := m.pairwiseDist_pos; have := m.sigma_pos; positivity
  calc _ ≤ (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (rawExpansion_softmaxCovMatrix_le_half
          (fun i => (m.bayesPosterior_pos x i).le) (m.sum_bayesPosterior x)) hc
    _ = m.pairwiseDist / (2 * Real.sqrt 2 * m.sigma ^ 2) := by ring

/-- Strict inequality at every finite input (`rem:global-softmax-bound`):
`Λ_p(x) < d_μ / (2 √2 σ²)` for all `x ∈ ℝ^d`. -/
theorem RegularSimplexGaussianModel.simplex_probExpansion_lt
    {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    (x : EuclideanSpace ℝ (Fin d)) :
    probExpansion pStar x < m.pairwiseDist / (2 * Real.sqrt 2 * m.sigma ^ 2) := by
  rw [m.simplex_probExpansion_eq hpDiff hpEq x]
  have hc : 0 < m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2) := by
    have := m.pairwiseDist_pos; have := m.sigma_pos; positivity
  calc _ < (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) * (1 / 2) :=
        mul_lt_mul_of_pos_left (rawExpansion_softmaxCovMatrix_lt_half_of_pos m.three_le_classes
          (fun i => m.bayesPosterior_pos x i) (m.sum_bayesPosterior x)) hc
    _ = m.pairwiseDist / (2 * Real.sqrt 2 * m.sigma ^ 2) := by ring

/-- Unit pairwise difference vector `q_{ij} = (e_i - e_j) / √2` in `ℝ^C`. -/
def facetEigenvector (C : ℕ) (i j : Fin C) : EuclideanSpace ℝ (Fin C) :=
  (Real.sqrt 2)⁻¹ • WithLp.toLp 2
    (fun r : Fin C => (if r = i then (1 : ℝ) else 0) - (if r = j then (1 : ℝ) else 0))

lemma facetEigenvector_apply {C : ℕ} (i j r : Fin C) :
    facetEigenvector C i j r =
      (Real.sqrt 2)⁻¹ * ((if r = i then (1 : ℝ) else 0) - (if r = j then (1 : ℝ) else 0)) := rfl

theorem norm_facetEigenvector {C : ℕ} {i j : Fin C} (hij : i ≠ j) :
    ‖facetEigenvector C i j‖ = 1 := by
  unfold facetEigenvector; let dVec : EuclideanSpace ℝ (Fin C) :=
    WithLp.toLp 2 (fun r : Fin C => (if r = i then (1 : ℝ) else 0) - (if r = j then (1 : ℝ) else 0))
  have hsq : ‖dVec‖ ^ 2 = 2 := by
    rw [euclideanSpace_norm_sq_sum, sum_fin_erase_two hij (fun r => dVec r ^ 2),
      Finset.sum_eq_zero fun r hr => by
        simp [dVec, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
          (Finset.mem_erase.mp hr).1]]
    simp [dVec, hij, hij.symm]; norm_num
  have hnorm2 : ‖dVec‖ = Real.sqrt 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp
      (hsq.trans (Real.sq_sqrt (by norm_num)).symm)
  change ‖(Real.sqrt 2)⁻¹ • dVec‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
    hnorm2, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']

lemma sum_mul_facetEigenvector {C : ℕ} {i j : Fin C} (hij : i ≠ j) (f : Fin C → ℝ) :
    ∑ r : Fin C, f r * facetEigenvector C i j r = (Real.sqrt 2)⁻¹ * (f i - f j) := by
  rw [sum_fin_erase_two hij (fun r => f r * facetEigenvector C i j r),
    Finset.sum_eq_zero fun r hr => by
      simp [facetEigenvector, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        (Finset.mem_erase.mp hr).1]]
  simp only [facetEigenvector, PiLp.smul_apply, ↓reduceIte, hij, hij.symm,
    sub_zero, zero_sub, smul_eq_mul, mul_one, mul_neg, add_zero]; ring

lemma sum_mul_facetEigenvector_sq {C : ℕ} {i j : Fin C} (hij : i ≠ j) (f : Fin C → ℝ) :
    ∑ r : Fin C, f r * facetEigenvector C i j r ^ 2 = (1 / 2) * (f i + f j) := by
  rw [sum_fin_erase_two hij (fun r => f r * facetEigenvector C i j r ^ 2),
    Finset.sum_eq_zero fun r hr => by
      simp [facetEigenvector, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        (Finset.mem_erase.mp hr).1]]
  simp only [facetEigenvector, PiLp.smul_apply, ↓reduceIte, hij, hij.symm,
    sub_zero, zero_sub, smul_eq_mul, mul_one, mul_neg, neg_sq, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), add_zero]; ring

/-- Asymptotic approach to the global bound along any pairwise bisector ray
`x(s) = c + s (ν_i + ν_j)` (`i ≠ j`) as `s → +∞` (`rem:global-softmax-bound`). -/
theorem RegularSimplexGaussianModel.tendsto_simplex_probExpansion_facet_ray
    {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    {i j : Fin C} (hij : i ≠ j) :
    Tendsto (fun s : ℝ => probExpansion pStar (m.center + s • (m.nu i + m.nu j)))
      atTop (nhds (m.pairwiseDist / (2 * Real.sqrt 2 * m.sigma ^ 2))) := by
  have hC : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr m.classes_pos; have hsub := m.sub_one_pos
  have hσ2 : m.sigma ^ 2 ≠ 0 := (sq_pos_of_pos m.sigma_pos).ne'
  set α : ℝ := (C : ℝ) * m.radius ^ 2 / (((C : ℝ) - 1) * m.sigma ^ 2)
  have hα_pos : 0 < α := by have hr := m.radius_pos; have hσ := m.sigma_pos; positivity
  have hpost_ij : ∀ s : ℝ, m.bayesPosterior (m.center + s • (m.nu i + m.nu j)) i =
        1 / (2 + ((C : ℝ) - 2) * Real.exp (-α * s)) ∧
      m.bayesPosterior (m.center + s • (m.nu i + m.nu j)) j =
        1 / (2 + ((C : ℝ) - 2) * Real.exp (-α * s)) := by
    intro s; set β : ℝ := s * (((C : ℝ) - 2) * m.radius ^ 2 / ((C : ℝ) - 1)) / m.sigma ^ 2
    have hinner_i : ⟪m.nu i, m.center + s • (m.nu i + m.nu j) - m.center⟫ / m.sigma ^ 2 = β := by
      rw [add_sub_cancel_left, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
        m.norm_sq_nu i, m.inner_nu_of_ne hij]; dsimp [β]; field_simp [hsub.ne', hσ2]; ring
    have hinner_j : ⟪m.nu j, m.center + s • (m.nu i + m.nu j) - m.center⟫ / m.sigma ^ 2 = β := by
      rw [add_sub_cancel_left, inner_smul_right, inner_add_right, m.inner_nu_of_ne hij.symm,
        real_inner_self_eq_norm_sq, m.norm_sq_nu j]; dsimp [β]; field_simp [hsub.ne', hσ2]; ring
    have hinner_r : ∀ r : Fin C, r ≠ i → r ≠ j →
        ⟪m.nu r, m.center + s • (m.nu i + m.nu j) - m.center⟫ / m.sigma ^ 2 = β - α * s := by
      intro r hri hrj; rw [add_sub_cancel_left, inner_smul_right, inner_add_right,
        m.inner_nu_of_ne hri, m.inner_nu_of_ne hrj]; dsimp [α, β]; field_simp [hsub.ne', hσ2]; ring
    have hsum : (∑ r : Fin C,
        Real.exp (⟪m.nu r, m.center + s • (m.nu i + m.nu j) - m.center⟫ / m.sigma ^ 2)) =
        Real.exp β * (2 + ((C : ℝ) - 2) * Real.exp (-α * s)) := by
      rw [sum_fin_erase_two hij, hinner_i, hinner_j]
      have hrem : ∑ r ∈ (Finset.univ.erase i).erase j,
          Real.exp (⟪m.nu r, m.center + s • (m.nu i + m.nu j) - m.center⟫ / m.sigma ^ 2) =
          ((C : ℝ) - 2) * (Real.exp β * Real.exp (-α * s)) := by
        rw [Finset.sum_congr rfl fun r hr => by
          rw [hinner_r r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            (Finset.mem_erase.mp hr).1, sub_eq_add_neg, Real.exp_add, ← neg_mul],
          Finset.sum_const, nsmul_eq_mul]; congr 1
        have hc1 := Finset.card_erase_of_mem (Finset.mem_univ i)
        have hc2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
        rw [Finset.card_univ, Fintype.card_fin] at hc1
        have hge2 : 2 ≤ C := by have := m.three_le_classes; omega
        rw [hc2, hc1, show C - 1 - 1 = C - 2 by omega, Nat.cast_sub hge2]; norm_num
      rw [hrem]; ring
    refine ⟨?_, ?_⟩
    · rw [m.simplex_posterior, hinner_i, hsum, div_mul_cancel_left₀ (Real.exp_ne_zero β), one_div]
    · rw [m.simplex_posterior, hinner_j, hsum, div_mul_cancel_left₀ (Real.exp_ne_zero β), one_div]
  let q := facetEigenvector C i j
  let G := fun s : ℝ => softmaxCovOp (m.bayesPosterior (m.center + s • (m.nu i + m.nu j)))
  have hlower : ∀ s : ℝ,
      m.bayesPosterior (m.center + s • (m.nu i + m.nu j)) i ≤ rawExpansion (G s) := by
    intro s; set ps := m.bayesPosterior (m.center + s • (m.nu i + m.nu j))
    have hq_quad : dotProduct q.ofLp ((softmaxCovMatrix C ps).mulVec q.ofLp) = ps i := by
      rw [dotProduct_softmaxCovMatrix_mulVec, sum_mul_facetEigenvector hij,
        sum_mul_facetEigenvector_sq hij]; dsimp [ps]; rw [(hpost_ij s).1, (hpost_ij s).2]; ring
    have h1 : m.bayesPosterior (m.center + s • (m.nu i + m.nu j)) i =
        ⟪q, (softmaxCovMatrix C
          (m.bayesPosterior (m.center + s • (m.nu i + m.nu j)))).toEuclideanLin q⟫ := by
      rw [euclideanSpace_inner_mulVec]
      exact hq_quad.symm
    exact h1.trans_le (inner_self_le_rawExpansion (G s) q (norm_facetEigenvector hij))
  have hlim_post : Tendsto (fun s : ℝ => m.bayesPosterior (m.center + s • (m.nu i + m.nu j)) i)
      atTop (nhds (1 / 2)) := by
    rw [show (fun s : ℝ => m.bayesPosterior (m.center + s • (m.nu i + m.nu j)) i) =
      fun s : ℝ => 1 / (2 + ((C : ℝ) - 2) * Real.exp (-α * s)) from funext fun s => (hpost_ij s).1]
    have h_exp : Tendsto (fun s : ℝ => Real.exp (-α * s)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos))
    simpa [one_div] using
      (tendsto_const_nhds.add (h_exp.const_mul ((C : ℝ) - 2))).inv₀
        (by norm_num : (2 : ℝ) + ((C : ℝ) - 2) * 0 ≠ 0)
  have hlim_raw : Tendsto (fun s : ℝ => rawExpansion (G s)) atTop (nhds (1 / 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_post tendsto_const_nhds hlower fun s =>
      rawExpansion_softmaxCovMatrix_le_half
        (fun r => (m.bayesPosterior_pos _ r).le) (m.sum_bayesPosterior _)
  rw [show (fun s : ℝ => probExpansion pStar (m.center + s • (m.nu i + m.nu j))) =
    fun s => (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) * rawExpansion (G s) from
    funext fun s => m.simplex_probExpansion_eq hpDiff hpEq _]
  convert hlim_raw.const_mul (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) using 2; ring

end GlobalSoftmaxBound

/-! ### Boundary-normal leading singular direction (`prop:cclass-direction`) -/

section BoundaryDirection

/-- On an active pairwise Bayes facet `mathring{B}_{ij}⋆`, the tied maximum posterior `a` obeys
`1 / C < a < 1 / 2`. -/
theorem RegularSimplexGaussianModel.activeBoundaryFacet_prob_bounds
    {C d : ℕ} (m : RegularSimplexGaussianModel C d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin C}
    (hx₀ : x₀ ∈ activeBoundaryFacet m.bayesPosterior i j) :
    1 / (C : ℝ) < m.bayesPosterior x₀ i ∧ m.bayesPosterior x₀ i < 1 / 2 := by
  rcases hx₀ with ⟨hij, heq, hlt⟩
  have hsum := m.sum_bayesPosterior x₀; rw [sum_fin_erase_two hij, ← heq] at hsum
  have hrem_ne := card_fin_erase_two_nonempty m.three_le_classes hij
  have hrem_pos : 0 < ∑ r ∈ (Finset.univ.erase i).erase j, m.bayesPosterior x₀ r :=
    Finset.sum_pos (fun r _ => m.bayesPosterior_pos x₀ r) hrem_ne
  have hC : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr m.classes_pos
  have hsum_lt : (∑ r : Fin C, m.bayesPosterior x₀ r) < (C : ℝ) * m.bayesPosterior x₀ i := by
    obtain ⟨r₀, hr₀⟩ := hrem_ne
    have hlt_sum : (∑ r ∈ (Finset.univ : Finset (Fin C)), m.bayesPosterior x₀ r) <
        ∑ _r ∈ (Finset.univ : Finset (Fin C)), m.bayesPosterior x₀ i := by
      refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
      · by_cases hri : r = i
        · subst hri; exact le_rfl
        · by_cases hrj : r = j
          · subst hrj; exact heq.ge
          · exact (hlt r hri hrj).le
      · exact hlt r₀ (Finset.mem_erase.mp (Finset.mem_erase.mp hr₀).2).1
          (Finset.mem_erase.mp hr₀).1
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hlt_sum
  rw [m.sum_bayesPosterior x₀] at hsum_lt
  have hb1 : 1 / (C : ℝ) < m.bayesPosterior x₀ i := by
    rw [div_lt_iff₀' hC]
    linarith
  have hb2 : m.bayesPosterior x₀ i < (1 / 2 : ℝ) := by linarith
  exact ⟨hb1, hb2⟩

/-- `(e_i - e_j) / √2` is an eigenvector of `G(η(x₀))` with eigenvalue `a = η_i(x₀) = η_j(x₀)`. -/
theorem softmaxCovMatrix_mulVec_facetEigenvector {C : ℕ} {p : Fin C → ℝ} {i j : Fin C}
    (hij : i ≠ j) (heq : p i = p j) :
    (softmaxCovMatrix C p).mulVec (facetEigenvector C i j).ofLp =
      p i • (facetEigenvector C i j).ofLp := by
  ext r; simp only [Matrix.mulVec, dotProduct, softmaxCovMatrix_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff : ∑ c : Fin C, ((if r = c then p r else 0) - p r * p c) * facetEigenvector C i j c =
      (∑ c : Fin C, (if r = c then p r else 0) * facetEigenvector C i j c) -
        p r * ∑ c : Fin C, p c * facetEigenvector C i j c := by
    simp_rw [sub_mul, mul_assoc]; rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hdiff, sum_mul_facetEigenvector hij p, heq, sub_self, mul_zero, mul_zero, sub_zero,
    sum_mul_facetEigenvector hij (fun c => if r = c then p r else 0)]
  simp only [facetEigenvector, PiLp.smul_apply, smul_eq_mul]
  by_cases hri : r = i <;> by_cases hrj : r = j
  · exact absurd (hri.symm.trans hrj) hij
  · subst hri; simp [hij, heq]; ring
  · subst hrj; simp [hij.symm]; ring
  · simp [hri, hrj]

/-- Strict quadratic-form gap on the unit sphere away from `±(e_i - e_j) / √2`: on an active
facet where `p_i = p_j = a` and `p_r < a` for `r ∉ {i, j}`, every unit vector `w ≠ ±q_{ij}`
satisfies `wᵀ G(p) w < a` (`prop:cclass-direction`). -/
theorem dotProduct_softmaxCovMatrix_lt_of_ne_pm {C : ℕ} {p : Fin C → ℝ} {i j : Fin C}
    (hij : i ≠ j) (hp₀ : ∀ r, 0 < p r) (heq : p i = p j)
    (hlt : ∀ r, r ≠ i → r ≠ j → p r < p i)
    (w : EuclideanSpace ℝ (Fin C)) (hw : ‖w‖ = 1)
    (hne1 : w ≠ facetEigenvector C i j) (hne2 : w ≠ -facetEigenvector C i j) :
    dotProduct w.ofLp ((softmaxCovMatrix C p).mulVec w.ofLp) < p i := by
  rw [dotProduct_softmaxCovMatrix_mulVec]
  have hnorm_sq : ∑ r : Fin C, w r ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
    rwa [euclideanSpace_norm_sq_sum] at h1
  have hdiff : p i - ((∑ r, p r * w r ^ 2) - (∑ r, p r * w r) ^ 2) =
      (∑ r, (p i - p r) * w r ^ 2) + (∑ r, p r * w r) ^ 2 := by
    have h1 : (∑ r, (p i - p r) * w r ^ 2) = p i * (∑ r, w r ^ 2) - ∑ r, p r * w r ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, hnorm_sq, mul_one]; ring
  have hple : ∀ r : Fin C, 0 ≤ p i - p r := fun r => by
    by_cases hri : r = i
    · subst hri; exact (sub_self _).ge
    · by_cases hrj : r = j
      · subst hrj; exact (sub_eq_zero.mpr heq).ge
      · exact sub_nonneg.mpr (hlt r hri hrj).le
  have hnn1 : 0 ≤ ∑ r, (p i - p r) * w r ^ 2 :=
    Finset.sum_nonneg fun r _ => mul_nonneg (hple r) (sq_nonneg _)
  have hnn2 : 0 ≤ (∑ r, p r * w r) ^ 2 := sq_nonneg _
  refine lt_of_le_of_ne (by linarith) fun hcontra => ?_
  have hzero1 : ∑ r, (p i - p r) * w r ^ 2 = 0 := by linarith
  have hzero2 : ∑ r, p r * w r = 0 := sq_eq_zero_iff.mp (by linarith)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (hple r) (sq_nonneg _)] at hzero1
  have hwr_zero : ∀ r : Fin C, r ≠ i → r ≠ j → w r = 0 := fun r hri hrj => by
    rcases mul_eq_zero.mp (hzero1 r (Finset.mem_univ r)) with hdiff0 | hwsq0
    · exact absurd (sub_eq_zero.mp hdiff0).symm (hlt r hri hrj).ne
    · exact sq_eq_zero_iff.mp hwsq0
  rw [sum_fin_erase_two hij (fun r => p r * w r)] at hzero2
  rw [sum_fin_erase_two hij (fun r => w r ^ 2)] at hnorm_sq
  have hrem0 : ∑ r ∈ (Finset.univ.erase i).erase j, p r * w r = 0 :=
    Finset.sum_eq_zero fun r hr => by
      rw [hwr_zero r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        (Finset.mem_erase.mp hr).1, mul_zero]
  have hrem_sq0 : ∑ r ∈ (Finset.univ.erase i).erase j, w r ^ 2 = 0 :=
    Finset.sum_eq_zero fun r hr => by
      rw [hwr_zero r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        (Finset.mem_erase.mp hr).1, sq, mul_zero]
  rw [hrem0, add_zero, heq] at hzero2; rw [hrem_sq0, add_zero] at hnorm_sq
  have hw_opp : w j = -w i := by
    rcases mul_eq_zero.mp (show p j * (w i + w j) = 0 by linarith) with hpj | hwij
    · exact absurd hpj (hp₀ j).ne'
    · linarith
  rw [hw_opp, neg_sq] at hnorm_sq; have hprod_sq : (Real.sqrt 2 * w i) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsgn : ∀ s : ℝ, Real.sqrt 2 * w i = s → w = s • facetEigenvector C i j := by
    intro s hs; ext r; have hwi : w i = s * (Real.sqrt 2)⁻¹ := by
      calc w i = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * w i) := by field_simp [hsqrt2_ne]
        _ = s * (Real.sqrt 2)⁻¹ := by rw [hs]; ring
    simp only [facetEigenvector, PiLp.smul_apply, smul_eq_mul]
    by_cases hri : r = i
    · subst hri; simp [hij, hwi]
    · by_cases hrj : r = j
      · subst hrj; simp [hri, hw_opp, hwi]
      · simp [hri, hrj, hwr_zero r hri hrj]
  rcases sq_eq_one_iff.mp hprod_sq with hpos1 | hneg1
  · exact hne1 (by simpa using hsgn 1 hpos1)
  · exact hne2 (by simpa using hsgn (-1) hneg1)

/-- Boundary-normal leading singular direction (`prop:cclass-direction`): at
`x₀ ∈ mathring{B}_{ij}⋆` with tied posterior `a = η_i(x₀) = η_j(x₀)`,
`Λ(G(η(x₀))) = a`, `Λ_p(x₀) = d_μ a / (√2 σ²)`, `λ_p(x₀) = (K + 2)⁻¹ log(d_μ a / (√2 σ²))`,
and `±n_{ij}` achieves the leading singular expansion `‖Dp⋆(x₀) n_{ij}‖ = Λ_p(x₀)`. -/
theorem RegularSimplexGaussianModel.prop_cclass_direction
    {C d : ℕ} (m : RegularSimplexGaussianModel C d) (K : ℕ)
    {pStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin C)}
    (hpDiff : Differentiable ℝ pStar) (hpEq : ∀ x, pStar x = WithLp.toLp 2 (m.bayesPosterior x))
    {x₀ : EuclideanSpace ℝ (Fin d)} {i j : Fin C}
    (hx₀ : x₀ ∈ activeBoundaryFacet m.bayesPosterior i j) :
    rawExpansion (softmaxCovMatrix C (m.bayesPosterior x₀)).toEuclideanLin.toContinuousLinearMap =
        m.bayesPosterior x₀ i ∧
      probExpansion pStar x₀ =
        m.pairwiseDist * m.bayesPosterior x₀ i / (Real.sqrt 2 * m.sigma ^ 2) ∧
      probFTMLE K pStar x₀ = (1 / ((K + 2 : ℕ) : ℝ)) *
          Real.log (m.pairwiseDist * m.bayesPosterior x₀ i / (Real.sqrt 2 * m.sigma ^ 2)) ∧
      ‖fderiv ℝ pStar x₀ (m.pairwiseNormal i j)‖ = probExpansion pStar x₀ := by
  rcases hx₀ with ⟨hij, heq, hlt⟩; set p := m.bayesPosterior x₀; set a := p i
  set G := (softmaxCovMatrix C p).toEuclideanLin; let q := facetEigenvector C i j
  have hq_norm : ‖q‖ = 1 := norm_facetEigenvector hij; have hGq : G q = a • q := by
    ext r; exact congr_fun (softmaxCovMatrix_mulVec_facetEigenvector hij heq) r
  have ha_le : a ≤ rawExpansion G.toContinuousLinearMap :=
    (by change a = ⟪q, G q⟫
        rw [hGq, inner_smul_right, real_inner_self_eq_norm_sq, hq_norm]; ring :
      a = ⟪q, G.toContinuousLinearMap q⟫).trans_le
      (inner_self_le_rawExpansion G.toContinuousLinearMap q hq_norm)
  have hle_a : rawExpansion G.toContinuousLinearMap ≤ a := by
    obtain ⟨w, hw_norm,
      hw_ev⟩ := exists_unit_eigenvector_rawExpansion_softmaxCovMatrix m.classes_pos
      (fun u => (m.bayesPosterior_pos x₀ u).le) (m.sum_bayesPosterior x₀)
    have hinner : ⟪w, G w⟫ = rawExpansion G.toContinuousLinearMap := by
      rw [hw_ev, inner_smul_right, real_inner_self_eq_norm_sq, hw_norm]; ring
    rw [← hinner, euclideanSpace_inner_mulVec]; by_cases h1 : w = q
    · rw [h1, ← euclideanSpace_inner_mulVec, hGq, inner_smul_right,
        real_inner_self_eq_norm_sq, hq_norm]; ring_nf; exact le_rfl
    · by_cases h2 : w = -q
      · rw [h2, ← euclideanSpace_inner_mulVec, map_neg, hGq, inner_neg_left, inner_neg_right,
          neg_neg, inner_smul_right, real_inner_self_eq_norm_sq, hq_norm]; ring_nf; exact le_rfl
      · exact (dotProduct_softmaxCovMatrix_lt_of_ne_pm hij (m.bayesPosterior_pos x₀) heq hlt
          w hw_norm h1 h2).le
  have hraw_eq : rawExpansion G.toContinuousLinearMap = a := le_antisymm hle_a ha_le
  have hexp_eq : probExpansion pStar x₀ = m.pairwiseDist * a / (Real.sqrt 2 * m.sigma ^ 2) := by
    rw [m.simplex_probExpansion_eq hpDiff hpEq x₀]
    change (m.pairwiseDist / (Real.sqrt 2 * m.sigma ^ 2)) *
      rawExpansion G.toContinuousLinearMap = _; rw [hraw_eq]; ring
  have hfderiv_apply : fderiv ℝ pStar x₀ (m.pairwiseNormal i j) =
      (m.pairwiseDist * a / (Real.sqrt 2 * m.sigma ^ 2)) • q := by
    rw [funext hpEq, (m.fderiv_simplex_posterior x₀).fderiv]; ext r
    have hV : ∀ s : Fin C, (∑ k : Fin d, m.centeredMeanMatrix s k * (m.pairwiseNormal i j) k) =
        (m.pairwiseDist / Real.sqrt 2) * q s := fun s => by
      have hdot : (∑ k : Fin d, m.centeredMeanMatrix s k * (m.pairwiseNormal i j) k) =
          ⟪m.nu s, m.pairwiseNormal i j⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun k _ => by
          simp [RegularSimplexGaussianModel.centeredMeanMatrix, mul_comm]
      rw [hdot]; simp only [q, facetEigenvector, PiLp.smul_apply, smul_eq_mul]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      by_cases hsi : s = i
      · subst hsi; rw [m.inner_nu_pairwiseNormal_self_left hij]
        simp only [↓reduceIte, hij, sub_zero, mul_one]; field_simp [hsqrt2_ne]; rw [hsq2]
      · by_cases hsj : s = j
        · subst hsj; rw [m.inner_nu_pairwiseNormal_self_right hij]
          simp only [hsi, ↓reduceIte, zero_sub, mul_neg, mul_one]; field_simp [hsqrt2_ne]; rw [hsq2]
        · rw [m.inner_nu_pairwiseNormal_of_ne hij hsi hsj]; simp [hsi, hsj]
    change ((m.sigma ^ 2)⁻¹ • WithLp.toLp 2
        ((softmaxCovMatrix C p * m.centeredMeanMatrix).mulVec (m.pairwiseNormal i j).ofLp)).ofLp r =
      ((m.pairwiseDist * a / (Real.sqrt 2 * m.sigma ^ 2)) • q).ofLp r
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, PiLp.smul_apply,
      smul_eq_mul]
    have hsum_V : (∑ s : Fin C, softmaxCovMatrix C p r s *
        ∑ k : Fin d, m.centeredMeanMatrix s k * (m.pairwiseNormal i j) k) =
        (m.pairwiseDist / Real.sqrt 2) * ∑ s : Fin C, softmaxCovMatrix C p r s * q s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hV s]
      ring
    have hswap : (∑ k : Fin d, (m.sigma ^ 2)⁻¹ *
        ((∑ s : Fin C, softmaxCovMatrix C p r s * m.centeredMeanMatrix s k) *
          (m.pairwiseNormal i j).ofLp k)) =
        (m.sigma ^ 2)⁻¹ * ∑ s : Fin C, softmaxCovMatrix C p r s *
          ∑ k : Fin d, m.centeredMeanMatrix s k * (m.pairwiseNormal i j) k := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have hGq_r : (∑ s : Fin C, softmaxCovMatrix C p r s * q.ofLp s) = a * q.ofLp r :=
      congr_fun (softmaxCovMatrix_mulVec_facetEigenvector hij (show p i = p j from heq)) r
    rw [hswap, hsum_V, hGq_r]
    ring
  have hnorm_dir : ‖fderiv ℝ pStar x₀ (m.pairwiseNormal i j)‖ = probExpansion pStar x₀ := by
    rw [hfderiv_apply, hexp_eq, norm_smul, hq_norm, mul_one, Real.norm_eq_abs, abs_of_pos]
    have hd := m.pairwiseDist_pos; have ha_pos := m.bayesPosterior_pos x₀ i
    have hσ := m.sigma_pos; positivity
  exact ⟨hraw_eq, hexp_eq, by rw [m.simplex_probFTMLE_eq, hexp_eq], hnorm_dir⟩

end BoundaryDirection

end Papers.arxiv_2609_39190
