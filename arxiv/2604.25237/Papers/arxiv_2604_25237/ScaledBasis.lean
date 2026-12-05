module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Shulman, "Generalized Local
   Polynomial Regression with Decomposed Context-Aware Kernels", arXiv:2604.25237 (v1),
   https://arxiv.org/abs/2604.25237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25237.Assumptions
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Scaled-Basis Reparameterization, Taylor Expansion, and Error Decomposition

This module formalizes the invertible scaled-basis reparameterization matrix `A_H` relating
unscaled and bandwidth-scaled polynomial bases, the algebraic equivalence between the unscaled
and scaled GC-LPR estimators, multivariate Taylor approximation on `EuclideanSpace ℝ (Fin d)`,
and exact polynomial reproduction for `arXiv:2604.25237v1`.

## Main declarations

- `Papers.«arxiv-2604.25237».basisScaleMatrix`: reparameterization matrix `A_H` satisfying
  `A_H *ᵥ r_p(t) = r_p(H t)`, together with multiplicativity, invertibility, and intercept
  invariance.
- `Papers.«arxiv-2604.25237».dotProduct_monomialBasis_eq_zero_iff`: linear independence of the
  multivariate monomial basis on `ℝ^d`.
- `Papers.«arxiv-2604.25237».DecomposedKernel.localGram_eq_basisScaleMatrix_conj`,
  `DecomposedKernel.thetaHat_eq_transpose_basisScaleMatrix_betaHat`,
  `DecomposedKernel.estimator_eq_thetaHat_zero`: algebraic equivalence between the unscaled
  weighted least-squares estimator `β̂(x)` and the scaled-basis estimator `ϑ̂(x)`.
- `Papers.«arxiv-2604.25237».taylorPolyCoeff`,
  `Papers.«arxiv-2604.25237».exists_taylorPolyCoeff_bound`,
  `Papers.«arxiv-2604.25237».exists_localPoly_taylor_approx`: canonical multivariate Taylor
  polynomial coefficients and remainder approximation of degree `p` for `C^{p+1}` functions on open
  sets in `ℝ^d`.
- `Papers.«arxiv-2604.25237».DecomposedKernel.estimator_sub_eq_scaled_error`: exact
  polynomial-reproduction error decomposition `m̂(x) - β₀ = e_1ᵀ S_n⁻¹ (T_n^R + T_n^ξ)`.

## Source correspondence

- Appendix A.1 (`gclpr.tex:822-853`): scaled-basis matrix `A_H`, `r_p(Z_i - z) = A_H r_p(t_i)`,
  `ϑ(x) = A_Hᵀ β(x)`, and intercept invariance `m̂(x) = e_1ᵀ β̂(x) = e_1ᵀ ϑ̂(x)`.
- Appendix A.3 (`gclpr.tex:928-932`): local `C^{p+1}` Taylor expansion of `m_W(·; x★)` near
  `z = ψ_0(x★)`.

-/

public section

namespace Papers.arxiv_2604_25237

open scoped BigOperators Matrix ContDiff

/-! ### Scaled-basis reparameterization matrix -/

private def mapMultiIndex {d p : ℕ} (α : MultiIndex d p)
    (φ : (Σ j : Fin d, Fin (α.exp j)) → Fin d) : MultiIndex d p where
  exp k := (Finset.univ.filter (fun s ↦ φ s = k)).card
  sum_le := by
    have hsum : (∑ k : Fin d, (Finset.univ.filter (fun s ↦ φ s = k)).card) =
        (Finset.univ : Finset (Σ j : Fin d, Fin (α.exp j))).card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter
        (s := Finset.univ) (t := Finset.univ) φ
    rw [hsum, Finset.card_univ, Fintype.card_sigma]
    simpa using α.sum_le

private lemma mapMultiIndex_exp {d p : ℕ} (α : MultiIndex d p)
    (φ : (Σ j : Fin d, Fin (α.exp j)) → Fin d) (k : Fin d) :
    (mapMultiIndex α φ).exp k = (Finset.univ.filter (fun s ↦ φ s = k)).card := by rfl

/-- Scaled-basis reparameterization matrix `A_H` satisfying `A_H *ᵥ r_p(t) = r_p(H t)`. -/
noncomputable def basisScaleMatrix {d : ℕ} (p : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (MultiIndex d p) (MultiIndex d p) ℝ :=
  Matrix.of fun α γ ↦
    ∑ φ ∈ Finset.univ.filter
        (fun φ : (Σ j : Fin d, Fin (α.exp j)) → Fin d ↦ mapMultiIndex α φ = γ),
      ∏ s, H s.1 (φ s)

private lemma basisScaleMatrix_apply_eq {d : ℕ} (p : ℕ) (H : Matrix (Fin d) (Fin d) ℝ)
    (α γ : MultiIndex d p) :
    basisScaleMatrix p H α γ =
      ∑ φ ∈ Finset.univ.filter
          (fun φ : (Σ j : Fin d, Fin (α.exp j)) → Fin d ↦ mapMultiIndex α φ = γ),
        ∏ s, H s.1 (φ s) := by rfl

/-- Multiplying the monomial basis `r_p(t)` by `basisScaleMatrix p H` yields `r_p(H t)`. -/
theorem basisScaleMatrix_mulVec_monomialBasis {d : ℕ} (p : ℕ)
    (H : Matrix (Fin d) (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    (basisScaleMatrix p H).mulVec (monomialBasis d p t) =
      monomialBasis d p (applyMatrix H t) := by
  ext α
  simp only [Matrix.mulVec, dotProduct, basisScaleMatrix_apply_eq]
  have hprod (φ : (Σ j : Fin d, Fin (α.exp j)) → Fin d) :
      (∏ s, H s.1 (φ s)) * monomialBasis d p t (mapMultiIndex α φ) =
        ∏ s, H s.1 (φ s) * t.ofLp (φ s) := by
    have hpow : monomialBasis d p t (mapMultiIndex α φ) = ∏ s, t.ofLp (φ s) := by
      rw [monomialBasis_apply,
        ← Finset.prod_fiberwise (Finset.univ : Finset (Σ j : Fin d, Fin (α.exp j))) φ
          (fun s ↦ t.ofLp (φ s))]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [mapMultiIndex_exp, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    rw [hpow, ← Finset.prod_mul_distrib]
  have hinner (γ : MultiIndex d p) :
      (∑ φ ∈ Finset.univ.filter (fun φ : (Σ j : Fin d, Fin (α.exp j)) → Fin d ↦
          mapMultiIndex α φ = γ), ∏ s, H s.1 (φ s)) * monomialBasis d p t γ =
        ∑ φ ∈ Finset.univ.filter (fun φ : (Σ j : Fin d, Fin (α.exp j)) → Fin d ↦
            mapMultiIndex α φ = γ), ∏ s, H s.1 (φ s) * t.ofLp (φ s) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun φ hφ ↦ by rw [← (Finset.mem_filter.mp hφ).2]; exact hprod φ
  simp_rw [hinner]
  rw [Finset.sum_fiberwise (Finset.univ : Finset ((Σ j : Fin d, Fin (α.exp j)) → Fin d))
    (mapMultiIndex α)]
  rw [← Fintype.prod_sum (fun (s : Σ j : Fin d, Fin (α.exp j)) (k : Fin d) ↦
    H s.1 k * t.ofLp k), Fintype.prod_sigma, monomialBasis_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [Finset.prod_const, applyMatrix_ofLp, Matrix.mulVec, dotProduct]

/-- The monomial basis `r_p` is linearly independent over `ℝ^d`: a linear combination vanishing
everywhere has identically zero coefficients. -/
theorem dotProduct_monomialBasis_eq_zero_iff {d p : ℕ} (c : MultiIndex d p → ℝ) :
    (∀ t : EuclideanSpace ℝ (Fin d), dotProduct (monomialBasis d p t) c = 0) ↔ c = 0 := by
  constructor
  · intro h
    let P : MvPolynomial (Fin d) ℝ :=
      ∑ α : MultiIndex d p, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.exp) (c α)
    have hEval (x : Fin d → ℝ) : MvPolynomial.eval x P = 0 := by
      have hx := h (WithLp.toLp 2 x)
      simp only [dotProduct, monomialBasis_apply] at hx
      simp only [P, map_sum, MvPolynomial.eval_monomial]
      rw [← hx]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), mul_comm]
      rfl
    have hP : P = 0 := MvPolynomial.funext fun x ↦ by rw [hEval x, map_zero]
    ext γ
    have hcoeff :=
      congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.equivFunOnFinite.symm γ.exp)) hP
    simp only [P, map_sum, map_zero, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.coeff_monomial] at hcoeff
    have hinj (α : MultiIndex d p) :
        Finsupp.equivFunOnFinite.symm α.exp = Finsupp.equivFunOnFinite.symm γ.exp ↔ α = γ :=
      ⟨fun hEq ↦ MultiIndex.ext (Finsupp.equivFunOnFinite.symm.injective hEq),
        fun hEq ↦ hEq ▸ rfl⟩
    simpa [hinj] using hcoeff
  · intro hc t; subst hc; simp

/-- Two matrices acting identically on all monomial basis vectors `r_p(t)` are equal. -/
theorem matrix_eq_of_mulVec_monomialBasis {d p : ℕ}
    {M₁ M₂ : Matrix (MultiIndex d p) (MultiIndex d p) ℝ}
    (h : ∀ t : EuclideanSpace ℝ (Fin d),
      M₁.mulVec (monomialBasis d p t) = M₂.mulVec (monomialBasis d p t)) :
    M₁ = M₂ := by
  ext α γ
  have hrow (t : EuclideanSpace ℝ (Fin d)) :
      dotProduct (monomialBasis d p t) (M₁ α - M₂ α) = 0 := by
    have hα : dotProduct (M₁ α) (monomialBasis d p t) =
        dotProduct (M₂ α) (monomialBasis d p t) := congr_fun (h t) α
    rw [dotProduct_sub, dotProduct_comm _ (M₁ α), dotProduct_comm _ (M₂ α), hα, sub_self]
  exact sub_eq_zero.mp (congr_fun ((dotProduct_monomialBasis_eq_zero_iff _).mp hrow) γ)

/-- Identity bandwidth yields the identity basis-scaling matrix `A_I = I`. -/
theorem basisScaleMatrix_one {d : ℕ} (p : ℕ) :
    basisScaleMatrix (d := d) p 1 = 1 := by
  refine matrix_eq_of_mulVec_monomialBasis fun t ↦ ?_
  rw [basisScaleMatrix_mulVec_monomialBasis, applyMatrix_one, Matrix.one_mulVec]

/-- The basis-scaling map is multiplicative: `A_{H₁ H₂} = A_{H₁} A_{H₂}`. -/
theorem basisScaleMatrix_mul {d : ℕ} (p : ℕ) (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ) :
    basisScaleMatrix p (H₁ * H₂) = basisScaleMatrix p H₁ * basisScaleMatrix p H₂ := by
  refine matrix_eq_of_mulVec_monomialBasis fun t ↦ ?_
  rw [basisScaleMatrix_mulVec_monomialBasis, applyMatrix_mul,
    ← basisScaleMatrix_mulVec_monomialBasis, ← basisScaleMatrix_mulVec_monomialBasis,
    Matrix.mulVec_mulVec]

/-- Whenever `H` is nonsingular, the basis-scaling matrix `A_H` is nonsingular. -/
theorem isUnit_det_basisScaleMatrix {d : ℕ} (p : ℕ) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsUnit H.det) :
    IsUnit (basisScaleMatrix p H).det := by
  have hmul : basisScaleMatrix p H * basisScaleMatrix p H⁻¹ = 1 := by
    rw [← basisScaleMatrix_mul, Matrix.mul_nonsing_inv H hH, basisScaleMatrix_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩

/-- For nonsingular `H`, the inverse of `A_H` is `A_{H⁻¹}`. -/
theorem basisScaleMatrix_inv {d : ℕ} (p : ℕ) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsUnit H.det) :
    (basisScaleMatrix p H)⁻¹ = basisScaleMatrix p H⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← basisScaleMatrix_mul, Matrix.mul_nonsing_inv H hH, basisScaleMatrix_one]

/-- The intercept unit vector `e_1` is invariant under `A_H`. -/
theorem basisScaleMatrix_mulVec_interceptVec {d : ℕ} (p : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) :
    (basisScaleMatrix p H).mulVec (interceptVec d p) = interceptVec d p := by
  have h0 : monomialBasis d p 0 = interceptVec d p := by
    ext α; rw [monomialBasis_at_zero, interceptVec_apply]
  rw [← h0, basisScaleMatrix_mulVec_monomialBasis, applyMatrix_zero]

/-- The zero-index column of `A_H` equals the intercept unit vector `e_1`. -/
theorem basisScaleMatrix_zero_col {d : ℕ} (p : ℕ) (H : Matrix (Fin d) (Fin d) ℝ)
    (α : MultiIndex d p) :
    basisScaleMatrix p H α (zeroMultiIndex d p) =
      if α = zeroMultiIndex d p then 1 else 0 := by
  simpa [Matrix.mulVec, dotProduct, interceptVec_apply] using
    congr_fun (basisScaleMatrix_mulVec_interceptVec p H) α

/-- The zero-index row of `A_H` equals the intercept unit vector `e_1`. -/
theorem basisScaleMatrix_zero_row {d : ℕ} (p : ℕ) (H : Matrix (Fin d) (Fin d) ℝ)
    (γ : MultiIndex d p) :
    basisScaleMatrix p H (zeroMultiIndex d p) γ =
      if γ = zeroMultiIndex d p then 1 else 0 := by
  have hrow (t : EuclideanSpace ℝ (Fin d)) :
      dotProduct (monomialBasis d p t)
        (basisScaleMatrix p H (zeroMultiIndex d p) - interceptVec d p) = 0 := by
    have h0 : dotProduct (basisScaleMatrix p H (zeroMultiIndex d p)) (monomialBasis d p t) = 1 :=
      (congr_fun (basisScaleMatrix_mulVec_monomialBasis p H t) (zeroMultiIndex d p)).trans
        (monomialBasis_zero_index d p _)
    rw [dotProduct_sub, dotProduct_comm _ (basisScaleMatrix p H (zeroMultiIndex d p)), h0,
      dotProduct_interceptVec_right, monomialBasis_zero_index, sub_self]
  rw [sub_eq_zero.mp (congr_fun ((dotProduct_monomialBasis_eq_zero_iff _).mp hrow) γ),
    interceptVec_apply]

/-- The intercept unit vector `e_1` is invariant under `A_Hᵀ`. -/
theorem transpose_basisScaleMatrix_mulVec_interceptVec {d : ℕ} (p : ℕ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    (basisScaleMatrix p H)ᵀ.mulVec (interceptVec d p) = interceptVec d p := by
  ext γ
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, interceptVec_apply]
  simpa using basisScaleMatrix_zero_row p H γ

/-- For nonsingular `H`, the intercept unit vector `e_1` is invariant under `(A_H⁻¹)ᵀ`. -/
theorem transpose_inv_basisScaleMatrix_mulVec_interceptVec {d : ℕ} (p : ℕ)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det) :
    ((basisScaleMatrix p H)⁻¹)ᵀ.mulVec (interceptVec d p) = interceptVec d p := by
  rw [basisScaleMatrix_inv p hH]
  exact transpose_basisScaleMatrix_mulVec_interceptVec p H⁻¹

/-! ### Scaled vs unscaled estimator equivalence -/

private lemma monomialBasis_chart_sub {d p : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsUnit H.det) (z w : EuclideanSpace ℝ (Fin d)) :
    monomialBasis d p (w - z) =
      (basisScaleMatrix p H).mulVec (monomialBasis d p (applyMatrix H⁻¹ (w - z))) := by
  rw [basisScaleMatrix_mulVec_monomialBasis, applyMatrix_inv_cancel_right hH]

section ScaledEquivalence

variable {𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
  (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)

private lemma DecomposedKernel.eval_mul_monomialBasis_eq (p : ℕ)
    (hEven : ∀ t, 𝒟.baseKernel (-t) = 𝒟.baseKernel t)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det) (x y : 𝒳) (α : MultiIndex d p) :
    𝒟.eval H x y * monomialBasis d p (𝒟.chart y - 𝒟.chart x) α =
      |H.det|⁻¹ * 𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart y - 𝒟.chart x)) *
        𝒟.contextWeight x y *
        ∑ μ : MultiIndex d p, basisScaleMatrix p H α μ *
          monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart y - 𝒟.chart x)) μ := by
  rw [𝒟.eval_eq_chart_sub hEven, rescaledKernel_apply,
    monomialBasis_chart_sub (H := H) hH (𝒟.chart x) (𝒟.chart y)]
  simp [Matrix.mulVec, dotProduct, mul_assoc]

private lemma mul_mul_sum_mul' {ι : Type*} (s : Finset ι) (a b c : ℝ) (f : ι → ℝ) :
    a * (b * (c * ∑ i ∈ s, f i)) = ∑ i ∈ s, a * b * c * f i := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_mul_sum_mul {ι : Type*} (s : Finset ι) (a b c d : ℝ) (f : ι → ℝ) :
    a * (b * (c * ∑ i ∈ s, f i) * d) = ∑ i ∈ s, a * b * c * f i * d := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_sum_mul_sum {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (a : ℝ) (f : ι₁ → ℝ) (g : ι₂ → ℝ) :
    (a * ∑ μ ∈ s₁, f μ) * ∑ ν ∈ s₂, g ν = ∑ ν ∈ s₂, ∑ μ ∈ s₁, a * f μ * g ν := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_mul s₁ _ _

/-- The unscaled local Gram matrix `G_n(x)` is `n A_H S_n(x) A_Hᵀ`. -/
theorem DecomposedKernel.localGram_eq_basisScaleMatrix_conj (p : ℕ) {n : ℕ}
    (hEven : ∀ t, 𝒟.baseKernel (-t) = 𝒟.baseKernel t)
    (hn : 0 < n) {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det)
    (x : 𝒳) (X : Fin n → 𝒳) :
    𝒟.localGram p H x X =
      (n : ℝ) •
        (basisScaleMatrix p H * 𝒟.scaledMomentMatrix p H x X * (basisScaleMatrix p H)ᵀ) := by
  have hcancel : (n : ℝ) * ((n : ℝ) * |H.det|)⁻¹ = |H.det|⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  ext α γ
  rw [DecomposedKernel.localGram_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Finset.mul_sum]
  have hRhs :
      ∑ ν : MultiIndex d p, (n : ℝ) *
        ((basisScaleMatrix p H * 𝒟.scaledMomentMatrix p H x X) α ν *
          (basisScaleMatrix p H)ᵀ ν γ) =
      ∑ ν : MultiIndex d p, ∑ μ : MultiIndex d p, ∑ i : Fin n,
        |H.det|⁻¹ * 𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
          𝒟.contextWeight x (X i) *
          (basisScaleMatrix p H α μ *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) μ) *
          (basisScaleMatrix p H γ ν *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) ν) := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [DecomposedKernel.scaledMomentMatrix_apply, mul_mul_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      (n : ℝ) * basisScaleMatrix p H α μ * ((n : ℝ) * |H.det|)⁻¹ *
          (𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
            𝒟.contextWeight x (X i) *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) μ *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) ν) *
          basisScaleMatrix p H γ ν
        = ((n : ℝ) * ((n : ℝ) * |H.det|)⁻¹) *
            𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
            𝒟.contextWeight x (X i) *
            (basisScaleMatrix p H α μ *
              monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) μ) *
            (basisScaleMatrix p H γ ν *
              monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) ν) := by ring
      _ = _ := by rw [hcancel]
  rw [hRhs]
  have hLhs :
      ∑ i : Fin n, 𝒟.eval H x (X i) *
        monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α *
        monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) γ =
      ∑ i : Fin n, ∑ ν : MultiIndex d p, ∑ μ : MultiIndex d p,
        |H.det|⁻¹ * 𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
          𝒟.contextWeight x (X i) *
          (basisScaleMatrix p H α μ *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) μ) *
          (basisScaleMatrix p H γ ν *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) ν) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [𝒟.eval_mul_monomialBasis_eq p hEven hH x (X i) α,
      monomialBasis_chart_sub (H := H) hH (𝒟.chart x) (𝒟.chart (X i)),
      Matrix.mulVec, dotProduct, mul_sum_mul_sum]
  rw [hLhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.sum_comm]

/-- The unscaled normal-equations right-hand side equals `n A_H T_n(x; Y)`. -/
theorem DecomposedKernel.rhsVec_eq_basisScaleMatrix_mulVec (p : ℕ) {n : ℕ}
    (hEven : ∀ t, 𝒟.baseKernel (-t) = 𝒟.baseKernel t)
    (hn : 0 < n) {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det)
    (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    𝒟.rhsVec p H x X Y =
      (n : ℝ) • (basisScaleMatrix p H).mulVec (𝒟.scaledVec p H x X Y) := by
  have hcancel : (n : ℝ) * ((n : ℝ) * |H.det|)⁻¹ = |H.det|⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  ext α
  rw [DecomposedKernel.rhsVec_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hLhs :
      ∑ i : Fin n, 𝒟.eval H x (X i) *
        monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α * Y i =
      ∑ i : Fin n, ∑ μ : MultiIndex d p,
        |H.det|⁻¹ * 𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
          𝒟.contextWeight x (X i) *
          (basisScaleMatrix p H α μ *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) μ) * Y i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [𝒟.eval_mul_monomialBasis_eq p hEven hH x (X i) α, Finset.mul_sum, Finset.sum_mul]
  rw [hLhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [DecomposedKernel.scaledVec_apply, mul_mul_sum_mul' (s := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    |H.det|⁻¹ * 𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
        𝒟.contextWeight x (X i) *
        (basisScaleMatrix p H α μ *
          monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) μ) * Y i
      = ((n : ℝ) * ((n : ℝ) * |H.det|)⁻¹) *
          𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
          𝒟.contextWeight x (X i) *
          (basisScaleMatrix p H α μ *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) μ) * Y i := by
          rw [hcancel]
    _ = _ := by ring

/-- Nonsingularity of `G_n(x)` is equivalent to nonsingularity of `S_n(x)`. -/
theorem DecomposedKernel.isUnit_localGram_iff_scaledMomentMatrix (p : ℕ) {n : ℕ}
    (hEven : ∀ t, 𝒟.baseKernel (-t) = 𝒟.baseKernel t)
    (hn : 0 < n) {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det)
    (x : 𝒳) (X : Fin n → 𝒳) :
    IsUnit (𝒟.localGram p H x X).det ↔ IsUnit (𝒟.scaledMomentMatrix p H x X).det := by
  rw [𝒟.localGram_eq_basisScaleMatrix_conj p hEven hn hH x X,
    Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hA : (basisScaleMatrix p H).det ≠ 0 := (isUnit_det_basisScaleMatrix p hH).ne_zero
  have hn_pow : (n : ℝ) ^ Fintype.card (MultiIndex d p) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')
  simp [isUnit_iff_ne_zero, hn_pow, hA]

/-- The scaled-basis estimator satisfies `ϑ̂(x) = A_Hᵀ β̂(x)` when `S_n(x)` is nonsingular. -/
theorem DecomposedKernel.thetaHat_eq_transpose_basisScaleMatrix_betaHat {p n : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} {x : 𝒳} {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    (hEven : ∀ t, 𝒟.baseKernel (-t) = 𝒟.baseKernel t)
    (hn : 0 < n) (hH : IsUnit H.det)
    (hS : IsUnit (𝒟.scaledMomentMatrix p H x X).det) :
    𝒟.thetaHat p H x X Y = (basisScaleMatrix p H)ᵀ.mulVec (𝒟.betaHat p H x X Y) := by
  have hG : IsUnit (𝒟.localGram p H x X).det :=
    (𝒟.isUnit_localGram_iff_scaledMomentMatrix p hEven hn hH x X).mpr hS
  have hNorm := 𝒟.localGram_mulVec_betaHat Y hG
  rw [𝒟.localGram_eq_basisScaleMatrix_conj p hEven hn hH x X,
    𝒟.rhsVec_eq_basisScaleMatrix_mulVec p hEven hn hH x X Y, Matrix.smul_mulVec] at hNorm
  have hNorm' := smul_right_injective (MultiIndex d p → ℝ)
    (Nat.cast_ne_zero.mpr hn.ne') hNorm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hNorm'
  have h1 := congrArg (basisScaleMatrix p H)⁻¹.mulVec hNorm'
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_basisScaleMatrix p hH),
    Matrix.one_mul, Matrix.one_mulVec] at h1
  have h2 := congrArg (𝒟.scaledMomentMatrix p H x X)⁻¹.mulVec h1
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS,
    Matrix.one_mul] at h2
  rw [DecomposedKernel.thetaHat_def, h2]

/-- The GC-LPR intercept estimator equals `e_1ᵀ ϑ̂(x)` when `S_n(x)` is nonsingular. -/
theorem DecomposedKernel.estimator_eq_dotProduct_thetaHat {p n : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} {x : 𝒳} {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    (hEven : ∀ t, 𝒟.baseKernel (-t) = 𝒟.baseKernel t)
    (hn : 0 < n) (hH : IsUnit H.det)
    (hS : IsUnit (𝒟.scaledMomentMatrix p H x X).det) :
    𝒟.estimator p H x X Y = dotProduct (interceptVec d p) (𝒟.thetaHat p H x X Y) := by
  rw [𝒟.thetaHat_eq_transpose_basisScaleMatrix_betaHat Y hEven hn hH hS,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    basisScaleMatrix_mulVec_interceptVec, ← 𝒟.estimator_def]

/-- The GC-LPR intercept estimator equals `ϑ̂_0(x)` when `S_n(x)` is nonsingular. -/
theorem DecomposedKernel.estimator_eq_thetaHat_zero {p n : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} {x : 𝒳} {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    (hEven : ∀ t, 𝒟.baseKernel (-t) = 𝒟.baseKernel t)
    (hn : 0 < n) (hH : IsUnit H.det)
    (hS : IsUnit (𝒟.scaledMomentMatrix p H x X).det) :
    𝒟.estimator p H x X Y = 𝒟.thetaHat p H x X Y (zeroMultiIndex d p) := by
  rw [𝒟.estimator_eq_dotProduct_thetaHat Y hEven hn hH hS, dotProduct_interceptVec_left]

end ScaledEquivalence

/-! ### Multivariate Taylor approximation and exact polynomial reproduction -/

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private lemma card_fiber_fin_sum {d k : ℕ} (φ : Fin k → Fin d) :
    ∑ j : Fin d, (Finset.univ.filter (fun i : Fin k ↦ φ i = j)).card = k := by
  simpa [Finset.card_univ, Fintype.card_fin] using
    Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin d))) φ

private def tupleMultiIndex {d p k : ℕ} (hk : k ≤ p) (φ : Fin k → Fin d) :
    MultiIndex d p where
  exp j := (Finset.univ.filter (fun i : Fin k ↦ φ i = j)).card
  sum_le := (card_fiber_fin_sum φ).le.trans hk

private lemma tupleMultiIndex_exp {d p k : ℕ} (hk : k ≤ p) (φ : Fin k → Fin d) (j : Fin d) :
    (tupleMultiIndex hk φ).exp j = (Finset.univ.filter (fun i : Fin k ↦ φ i = j)).card := by rfl

private lemma tupleMultiIndex_degree {d p k : ℕ} (hk : k ≤ p) (φ : Fin k → Fin d) :
    (tupleMultiIndex hk φ).degree = k := by
  rw [MultiIndex.degree_def]
  exact card_fiber_fin_sum φ

private lemma prod_ofLp_eq_monomialBasis_tuple {d p k : ℕ} (hk : k ≤ p)
    (v : EuclideanSpace ℝ (Fin d)) (φ : Fin k → Fin d) :
    (∏ i : Fin k, v.ofLp (φ i)) = monomialBasis d p v (tupleMultiIndex hk φ) := by
  rw [monomialBasis_apply,
    ← Finset.prod_fiberwise (Finset.univ : Finset (Fin k)) φ (fun i ↦ v.ofLp (φ i))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [tupleMultiIndex_exp, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

/-- Canonical degree-`p` multivariate Taylor coefficient vector of `g` at `z` indexed by
`MultiIndex d p`. -/
noncomputable def taylorPolyCoeff (d p : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (α : MultiIndex d p) : ℝ :=
  (α.degree.factorial : ℝ)⁻¹ *
    ∑ φ ∈ Finset.univ.filter (fun φ : Fin α.degree → Fin d ↦
        (fun j ↦ (Finset.univ.filter (fun i : Fin α.degree ↦ φ i = j)).card) = α.exp),
      iteratedFDeriv ℝ α.degree g z (fun i ↦ EuclideanSpace.single (φ i) (1 : ℝ))

lemma taylorPolyCoeff_def (d p : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    taylorPolyCoeff d p g z = fun α ↦ (α.degree.factorial : ℝ)⁻¹ *
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin α.degree → Fin d ↦
          (fun j ↦ (Finset.univ.filter (fun i : Fin α.degree ↦ φ i = j)).card) = α.exp),
        iteratedFDeriv ℝ α.degree g z (fun i ↦ EuclideanSpace.single (φ i) (1 : ℝ)) := by rfl

@[simp]
lemma taylorPolyCoeff_zero (d p : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    taylorPolyCoeff d p g z (zeroMultiIndex d p) = g z := by
  rw [taylorPolyCoeff_def]
  dsimp only
  generalize hdeg0 : (zeroMultiIndex d p).degree = k₀
  have hk₀ : k₀ = 0 := hdeg0.symm.trans (zeroMultiIndex_degree d p)
  subst hk₀
  have hfilt : Finset.univ.filter (fun φ : Fin 0 → Fin d ↦
      (fun j ↦ (Finset.univ.filter (fun i : Fin 0 ↦ φ i = j)).card) =
        (zeroMultiIndex d p).exp) = Finset.univ :=
    Finset.filter_eq_self.mpr fun φ _ ↦ funext fun j ↦ by simp
  rw [hfilt]
  have huniq : Unique (Fin 0 → Fin d) := Pi.uniqueOfIsEmpty _
  rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique,
    iteratedFDeriv_zero_apply]

/-- Local degree-`p` Taylor polynomial remainder bound for `taylorPolyCoeff d p g z` on an open
neighborhood `U` of `z` in `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_taylorPolyCoeff_bound {d p : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsOpen U) (hz : z ∈ U)
    (hg : ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) g U) :
    ∃ δ C : ℝ,
      0 < δ ∧ 0 ≤ C ∧ Metric.closedBall z δ ⊆ U ∧
      ∀ u ∈ Metric.closedBall z δ,
        |g u - localPoly z u (taylorPolyCoeff d p g z)| ≤ C * ‖u - z‖ ^ (p + 1) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  set δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hclosed : Metric.closedBall z δ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hContF :
      ContinuousOn (fun w ↦ ‖iteratedFDeriv ℝ (p + 1) g w‖) (Metric.closedBall z δ) :=
    ((hg.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).mono hclosed |>.congr
      fun w hw ↦ (iteratedFDerivWithin_of_isOpen (p + 1) hU (hclosed hw)).symm).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall z δ).exists_bound_of_continuousOn hContF
  set M : ℝ := max M₀ 0
  have hM (w : EuclideanSpace ℝ (Fin d)) (hw : w ∈ Metric.closedBall z δ) :
      ‖iteratedFDeriv ℝ (p + 1) g w‖ ≤ M :=
    le_trans (by simpa using hM₀ w hw) (le_max_left M₀ 0)
  refine ⟨δ, M / (p.factorial : ℝ), hδ,
    div_nonneg (le_max_right M₀ 0) (by positivity), hclosed, ?_⟩
  intro u hu
  let ℓ : ℝ →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousAffineMap.lineMap z u
  have hℓ_mem (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ℓ s ∈ Metric.closedBall z δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ℓ s - z = s • (u - z) := by
      simp [ℓ, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module']
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hu_norm : ‖u - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    exact (mul_le_mul_of_nonneg_left hu_norm hs.1).trans (by nlinarith [hs.2])
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ ℓ ⁻¹' U := fun s hs ↦ hclosed (hℓ_mem s hs)
  have hft :
      HasFTaylorSeriesUpToOn ((p + 1 : ℕ) : ℕ∞) (g ∘ ℓ)
        (fun s k ↦ (ftaylorSeriesWithin ℝ g U (ℓ s) k).compContinuousLinearMap
          fun _ ↦ ℓ.contLinear)
        (Set.Icc (0 : ℝ) 1) :=
    ((hg.ftaylorSeriesWithin hU.uniqueDiffOn).comp_continuousAffineMap ℓ).mono hIcc_sub
  have hIter (k : ℕ) (hk : k ≤ p + 1) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin k (g ∘ ℓ) (Set.Icc (0 : ℝ) 1) s =
        iteratedFDeriv ℝ k g (ℓ s) (fun _ : Fin k ↦ u - z) := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      (hft.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hk)
        (uniqueDiffOn_Icc zero_lt_one) hs).symm,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDerivWithin ℝ k g U (ℓ s) (fun _ ↦ ℓ.contLinear 1) = _
    rw [iteratedFDerivWithin_of_isOpen k hU (hIcc_sub hs)]
    have hlin : ℓ.contLinear 1 = u - z := by
      simp [ℓ, ContinuousAffineMap.lineMap_toAffineMap]
    simp_rw [hlin]
  have hBound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (p + 1) (g ∘ ℓ) (Set.Icc (0 : ℝ) 1) s‖ ≤
        M * ‖u - z‖ ^ (p + 1) := by
    rw [hIter (p + 1) le_rfl s hs, Real.norm_eq_abs]
    have hnorm :=
      (iteratedFDeriv ℝ (p + 1) g (ℓ s)).le_opNorm (fun _ : Fin (p + 1) ↦ u - z)
    simp only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (hM (ℓ s) (hℓ_mem s hs)) (by positivity))
  have hTay := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (n := p)
    hft.contDiffOn (Set.right_mem_Icc.mpr zero_le_one) hBound
  have hPoly :
      localPoly z u (taylorPolyCoeff d p g z) =
        taylorWithinEval (g ∘ ℓ) p (Set.Icc (0 : ℝ) 1) 0 1 := by
    rw [taylor_within_apply, localPoly_def, dotProduct, ← Finset.sum_fiberwise_of_maps_to
      (fun α _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le α.degree_le))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hℓ0 : ℓ 0 = z := by simp [ℓ, ContinuousAffineMap.coe_lineMap_eq]
    rw [hIter k (hk_le.trans (Nat.le_succ p)) 0 (Set.left_mem_Icc.mpr zero_le_one), hℓ0]
    simp only [sub_zero, one_pow, mul_one, smul_eq_mul]
    have hmult :
        iteratedFDeriv ℝ k g z (fun _ : Fin k ↦ u - z) =
          ∑ φ : Fin k → Fin d,
            monomialBasis d p (u - z) (tupleMultiIndex hk_le φ) *
              iteratedFDeriv ℝ k g z (fun i ↦ EuclideanSpace.single (φ i) (1 : ℝ)) := by
      have hv := euclideanSpace_eq_sum_single (u - z)
      conv_lhs => arg 2; ext i; rw [hv]
      rw [ContinuousMultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul,
        prod_ofLp_eq_monomialBasis_tuple hk_le (u - z) φ]
    rw [hmult]
    have hinner_eq :
        (∑ α ∈ Finset.univ.filter (fun α : MultiIndex d p ↦ α.degree = k),
          monomialBasis d p (u - z) α * taylorPolyCoeff d p g z α) =
        (k.factorial : ℝ)⁻¹ *
          ∑ α ∈ Finset.univ.filter (fun α : MultiIndex d p ↦ α.degree = k),
            ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin d ↦ tupleMultiIndex hk_le φ = α),
              monomialBasis d p (u - z) (tupleMultiIndex hk_le φ) *
                iteratedFDeriv ℝ k g z (fun i ↦ EuclideanSpace.single (φ i) (1 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [taylorPolyCoeff_def]
      dsimp only
      generalize hdeg_eq : α.degree = m
      have hm : m = k := hdeg_eq.symm.trans (Finset.mem_filter.mp hα).2
      subst hm
      have hfilt_eq :
          Finset.univ.filter (fun φ : Fin m → Fin d ↦
              (fun j ↦ (Finset.univ.filter (fun i : Fin m ↦ φ i = j)).card) = α.exp) =
            Finset.univ.filter (fun φ : Fin m → Fin d ↦
              tupleMultiIndex hk_le φ = α) := by
        ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ MultiIndex.ext h, congrArg MultiIndex.exp⟩
      simp only [hfilt_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]; ring
    rw [hinner_eq]
    congr 1
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin k → Fin d)) (tupleMultiIndex hk_le)]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hα ↦
      Finset.sum_eq_zero fun φ hφ ↦ False.elim <| hα <| by
        simpa [← (Finset.mem_filter.mp hφ).2] using tupleMultiIndex_degree hk_le φ
  have hℓ1 : (g ∘ ℓ) 1 = g u := by simp [ℓ, ContinuousAffineMap.coe_lineMap_eq]
  rw [hℓ1, ← hPoly, Real.norm_eq_abs] at hTay
  exact hTay.trans_eq (by ring)

/-- Local degree-`p` Taylor polynomial approximation for a `C^{p+1}` function on an open
neighborhood `U` of `z` in `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_localPoly_taylor_approx {d p : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsOpen U) (hz : z ∈ U)
    (hg : ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) g U) :
    ∃ (βTaylor : MultiIndex d p → ℝ) (δ C : ℝ),
      0 < δ ∧ 0 ≤ C ∧ Metric.closedBall z δ ⊆ U ∧
      βTaylor (zeroMultiIndex d p) = g z ∧
      ∀ u ∈ Metric.closedBall z δ,
        |g u - localPoly z u βTaylor| ≤ C * ‖u - z‖ ^ (p + 1) := by
  obtain ⟨δ, C, hδ, hC, hsub, hRem⟩ := exists_taylorPolyCoeff_bound hU hz hg
  exact ⟨taylorPolyCoeff d p g z, δ, C, hδ, hC, hsub, taylorPolyCoeff_zero d p g z, hRem⟩

section PolynomialReproduction

variable {𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
  (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)

/-- Additivity of the scaled projection vector `T_n(x; ·)` in its response vector argument. -/
lemma DecomposedKernel.scaledVec_add (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (V W : Fin n → ℝ) :
    𝒟.scaledVec p H x X (V + W) = 𝒟.scaledVec p H x X V + 𝒟.scaledVec p H x X W := by
  ext α
  simp only [DecomposedKernel.scaledVec_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Evaluating the scaled projection vector on a local polynomial reproduces `S_n(x) (A_Hᵀ β)`. -/
theorem DecomposedKernel.scaledVec_localPoly (p : ℕ) {n : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det)
    (x : 𝒳) (X : Fin n → 𝒳) (β : MultiIndex d p → ℝ) :
    𝒟.scaledVec p H x X (fun i ↦ localPoly (𝒟.chart x) (𝒟.chart (X i)) β) =
      (𝒟.scaledMomentMatrix p H x X).mulVec ((basisScaleMatrix p H)ᵀ.mulVec β) := by
  ext α
  have hpoly (i : Fin n) :
      localPoly (𝒟.chart x) (𝒟.chart (X i)) β =
        dotProduct (monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)))
          ((basisScaleMatrix p H)ᵀ.mulVec β) := by
    rw [localPoly_def, monomialBasis_chart_sub (H := H) hH, dotProduct_comm,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [DecomposedKernel.scaledVec_apply]
  simp_rw [hpoly, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Matrix.mulVec, dotProduct]
    simp only [DecomposedKernel.scaledMomentMatrix_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact polynomial-reproduction error decomposition for the GC-LPR intercept estimator. -/
theorem DecomposedKernel.estimator_sub_eq_scaled_error {p n : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} {x : 𝒳} {X : Fin n → 𝒳}
    (Y : Fin n → ℝ) (βTaylor : MultiIndex d p → ℝ) (R ξ : Fin n → ℝ)
    (hDecomp : ∀ i, Y i = localPoly (𝒟.chart x) (𝒟.chart (X i)) βTaylor + R i + ξ i)
    (hEven : ∀ t, 𝒟.baseKernel (-t) = 𝒟.baseKernel t)
    (hn : 0 < n) (hH : IsUnit H.det)
    (hS : IsUnit (𝒟.scaledMomentMatrix p H x X).det) :
    𝒟.estimator p H x X Y - βTaylor (zeroMultiIndex d p) =
      dotProduct (interceptVec d p)
        ((𝒟.scaledMomentMatrix p H x X)⁻¹.mulVec
          (𝒟.scaledVec p H x X R + 𝒟.scaledVec p H x X ξ)) := by
  have hY : Y = (fun i ↦ localPoly (𝒟.chart x) (𝒟.chart (X i)) βTaylor) + (R + ξ) := by
    ext i; simp [hDecomp i, add_assoc]
  have hT : 𝒟.scaledVec p H x X Y =
      (𝒟.scaledMomentMatrix p H x X).mulVec ((basisScaleMatrix p H)ᵀ.mulVec βTaylor) +
        (𝒟.scaledVec p H x X R + 𝒟.scaledVec p H x X ξ) := by
    rw [hY, 𝒟.scaledVec_add, 𝒟.scaledVec_add, 𝒟.scaledVec_localPoly p hH x X βTaylor]
  have hTheta : 𝒟.thetaHat p H x X Y =
      (basisScaleMatrix p H)ᵀ.mulVec βTaylor +
        (𝒟.scaledMomentMatrix p H x X)⁻¹.mulVec
          (𝒟.scaledVec p H x X R + 𝒟.scaledVec p H x X ξ) := by
    rw [DecomposedKernel.thetaHat_def, hT, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hS, Matrix.one_mulVec]
  have hInt :
      dotProduct (interceptVec d p) ((basisScaleMatrix p H)ᵀ.mulVec βTaylor) =
        βTaylor (zeroMultiIndex d p) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      basisScaleMatrix_mulVec_interceptVec, dotProduct_interceptVec_left]
  rw [𝒟.estimator_eq_dotProduct_thetaHat Y hEven hn hH hS, hTheta, dotProduct_add, hInt,
    add_sub_cancel_left]

end PolynomialReproduction

end Papers.arxiv_2604_25237
