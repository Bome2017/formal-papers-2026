/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Boyu Han, Ivano Notarnicola, Karl H.
   Johansson, Apostolos I. Rikos, "Affine-coupled Distributed Optimization via Distributed
   Proximal Jacobian ADMM with Quantized Communication", arXiv:2604.14861 (v1),
   https://arxiv.org/abs/2604.14861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_14861.Algorithm

/-!
# Convergence Analysis of QDPJ-ADMM

Ergodic Lagrangian gap convergence, step-difference average and `limsup` bounds, and joint
intended-domain non-vacuity witnesses for Quantized Distributed Proximal Jacobian ADMM
(QDPJ-ADMM) over strongly connected digraphs.

## Main declarations

* **Convergence constants & auxiliary functional**:
  `Papers.arxiv_2604_14861.qdpjQuantizationError`,
  `Papers.arxiv_2604_14861.qdpjLyapunovConst`, `Papers.arxiv_2604_14861.qdpjTheta`,
  `Papers.arxiv_2604_14861.qdpjTheta_ge_primal_diff`, `Papers.arxiv_2604_14861.qdpjTheta_nonneg`.
* **Repaired Theorem 1 (Ergodic convergence)**:
  `Papers.arxiv_2604_14861.qdpj_admm_ergodic_convergence`.
* **Repaired Corollary 1 (Iterate difference bounds)**:
  `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_average_bound`,
  `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_limsup_le`.
* **Joint non-vacuity witness**: `Papers.arxiv_2604_14861.qdpj_convergence_witness_fin2`.

## Source correspondence

Formalizes `arXiv:2604.14861v1`:

* Section 4.2 (Theorem 1, Eqs. (16)–(17)): `Papers.arxiv_2604_14861.qdpjLyapunovConst`,
  `Papers.arxiv_2604_14861.qdpj_admm_ergodic_convergence` (repaired).
* Section 4.2 (Corollary 1, Eq. (18)):
  `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_average_bound`,
  `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_limsup_le` (repaired).
* Appendix A (Proof of Theorem 1): one-step Lyapunov descent,
  `Papers.arxiv_2604_14861.qdpjQuantizationError`, and `Papers.arxiv_2604_14861.qdpjTheta`.
* Appendix B (Proof of Corollary 1): averaging and asymptotic step-difference bounds.
-/

@[expose] public section

noncomputable section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2604_14861

/-! ### 1. Convergence constants and auxiliary functionals -/

section ConstantsAndTheta

/-- Quantization error constant `O(Δ)` in the QDPJ-ADMM ergodic convergence bound
(Appendix A). -/
def qdpjQuantizationError (m : ℕ) (rho gamma Δ M_lam M_x : ℝ) : ℝ :=
  (8 * Δ / gamma + 4 * Δ * (|gamma - 1| / gamma) + 2 * Δ) * Real.sqrt m * M_lam +
    4 * rho * Real.sqrt m * Δ * M_x

/-- Unfolded formula for `Papers.arxiv_2604_14861.qdpjQuantizationError`. -/
theorem qdpjQuantizationError_def (m : ℕ) (rho gamma Δ M_lam M_x : ℝ) :
    qdpjQuantizationError m rho gamma Δ M_lam M_x =
      (8 * Δ / gamma + 4 * Δ * (|gamma - 1| / gamma) + 2 * Δ) * Real.sqrt m * M_lam +
        4 * rho * Real.sqrt m * Δ * M_x :=
  rfl

/-- Lyapunov constant `C` (Section 4.2, Eq. (17), repaired with explicit initial dual vector
`lam0`):
`(1/2) * ∑ i, ‖x0 i - xStar i‖^2_{ρ A_iᵀ A_i + P_i} + (1 / (2 γ ρ)) * ‖lam0 - lamStar‖^2`. -/
def qdpjLyapunovConst {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (rho gamma : ℝ)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x0 xStar : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam0 lamStar : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * ∑ i : V, quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i)
      (x0 i - xStar i) +
    (1 / (2 * gamma * rho)) * ‖lam0 - lamStar‖ ^ 2

/-- Unfolded formula for `Papers.arxiv_2604_14861.qdpjLyapunovConst`. -/
theorem qdpjLyapunovConst_def {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (rho gamma : ℝ)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x0 xStar : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam0 lamStar : EuclideanSpace ℝ (Fin m)) :
    qdpjLyapunovConst P rho gamma proxMat x0 xStar lam0 lamStar =
      (1 / 2) * ∑ i : V, quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i)
          (x0 i - xStar i) +
        (1 / (2 * gamma * rho)) * ‖lam0 - lamStar‖ ^ 2 :=
  rfl

/-- Auxiliary step-difference functional `Θ` (Appendix A) instantiated with
`eps_i = (2 - gamma) / |V|`. -/
def qdpjTheta {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (rho gamma : ℝ)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x0 x1 : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam0 lam1 : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let eps : V → ℝ := fun _ ↦ (2 - gamma) / (Fintype.card V : ℝ)
  (1 / (2 * gamma * rho) - (gamma - 1) / (rho * gamma ^ 2) -
      (1 / 2) * (∑ i : V, eps i) * (1 / (gamma ^ 2 * rho))) * ‖lam0 - lam1‖ ^ 2 +
    (1 / 2) * ∑ i : V,
      quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
        (rho / eps i) • ((P.coupMat i)ᵀ * P.coupMat i)) (x0 i - x1 i)

/-- Unfolded formula for `Papers.arxiv_2604_14861.qdpjTheta`. -/
theorem qdpjTheta_def {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (rho gamma : ℝ)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x0 x1 : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam0 lam1 : EuclideanSpace ℝ (Fin m)) :
    qdpjTheta P rho gamma proxMat x0 x1 lam0 lam1 =
      (1 / (2 * gamma * rho) - (gamma - 1) / (rho * gamma ^ 2) -
          (1 / 2) * (∑ _i : V, (2 - gamma) / (Fintype.card V : ℝ)) *
            (1 / (gamma ^ 2 * rho))) * ‖lam0 - lam1‖ ^ 2 +
        (1 / 2) * ∑ i : V,
          quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
            (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
              ((P.coupMat i)ᵀ * P.coupMat i)) (x0 i - x1 i) :=
  rfl

private lemma qdpjTheta_eq_primal_diff {V : Type*} [Fintype V] [Nonempty V]
    {n : V → ℕ} {m : ℕ} (P : AffineCoupledProblem V n m) {rho gamma : ℝ}
    (hrho : rho ≠ 0) (hgamma : gamma ≠ 0)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x0 x1 : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam0 lam1 : EuclideanSpace ℝ (Fin m)) :
    qdpjTheta P rho gamma proxMat x0 x1 lam0 lam1 =
      (1 / 2) * ∑ i : V,
        quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
          (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
            ((P.coupMat i)ᵀ * P.coupMat i)) (x0 i - x1 i) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ _i : V, (2 - gamma) / (Fintype.card V : ℝ) = 2 - gamma := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]
  have hzero :
      1 / (2 * gamma * rho) - (gamma - 1) / (rho * gamma ^ 2) -
        (1 / 2) * (2 - gamma) * (1 / (gamma ^ 2 * rho)) = 0 := by
    field_simp [hrho, hgamma]
    ring
  rw [qdpjTheta_def, hsum, hzero, zero_mul, zero_add]

/-- Lower bound of `Papers.arxiv_2604_14861.qdpjTheta` by the primal difference quadratic form. -/
theorem qdpjTheta_ge_primal_diff {V : Type*} [Fintype V] [Nonempty V]
    {n : V → ℕ} {m : ℕ} (P : AffineCoupledProblem V n m) {rho gamma : ℝ}
    (hrho : rho ≠ 0) (hgamma : gamma ≠ 0)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x0 x1 : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam0 lam1 : EuclideanSpace ℝ (Fin m)) :
    (1 / 2) * ∑ i : V,
        quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
          (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
            ((P.coupMat i)ᵀ * P.coupMat i)) (x0 i - x1 i) ≤
      qdpjTheta P rho gamma proxMat x0 x1 lam0 lam1 :=
  (qdpjTheta_eq_primal_diff P hrho hgamma proxMat x0 x1 lam0 lam1).ge

/-- Nonnegativity of `Papers.arxiv_2604_14861.qdpjTheta` under
`Papers.arxiv_2604_14861.IsProximalCondition` with `Nontrivial V`, `0 < rho`, and
`0 < gamma < 2`. -/
theorem qdpjTheta_nonneg {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (hV : Nontrivial V) {P : AffineCoupledProblem V n m} {rho gamma : ℝ}
    (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2)
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hprox : IsProximalCondition P rho gamma proxMat)
    (x0 x1 : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam0 lam1 : EuclideanSpace ℝ (Fin m)) :
    0 ≤ qdpjTheta P rho gamma proxMat x0 x1 lam0 lam1 := by
  let _ : Nonempty V := hV.to_nonempty
  refine le_trans ?_ (qdpjTheta_ge_primal_diff P hrho.ne' hgamma0.ne' proxMat x0 x1 lam0 lam1)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact quadNormSq_nonneg (hprox.primal_residual_mat_posSemidef hV hrho hgamma0 hgamma2 i) _

end ConstantsAndTheta

/-! ### 2. Appendix A step-by-step lemmas and one-step descent -/

section AppendixA

private lemma young_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {eps : ℝ} (heps : 0 < eps) (a b : E) :
    ⟪a, b⟫_ℝ ≤ (eps / 2) * ‖a‖ ^ 2 + (1 / (2 * eps)) * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ ‖Real.sqrt eps • a - (Real.sqrt eps)⁻¹ • b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg eps),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg eps)), mul_pow, mul_pow,
    Real.sq_sqrt heps.le, inv_pow, Real.sq_sqrt heps.le, real_inner_smul_left,
    real_inner_smul_right] at hsq
  have hcancel : Real.sqrt eps * ((Real.sqrt eps)⁻¹ * ⟪a, b⟫_ℝ) = ⟪a, b⟫_ℝ := by
    field_simp [(Real.sqrt_pos.mpr heps).ne']
  have hdiv : eps⁻¹ = 2 * (1 / (2 * eps)) := by field_simp [heps.ne']
  rw [hcancel, hdiv] at hsq
  linarith

private lemma inner_sub_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) :
    ⟪a - b, b - c⟫_ℝ = (1 / 2) * (‖a - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖b - c‖ ^ 2) := by
  have hac : a - c = (a - b) + (b - c) := by abel
  rw [hac, norm_add_sq_real]
  ring

private lemma quadNormSq_sub {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadNormSq (M - N) v = quadNormSq M v - quadNormSq N v := by
  simp [quadNormSq_def, Matrix.sub_mulVec, dotProduct_sub]

private lemma quadNormSq_smul {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadNormSq (c • M) v = c * quadNormSq M v := by
  simp [quadNormSq_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma quadNormSq_transpose_mul_self_eq' {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadNormSq (Aᵀ * A) v = ‖matApply A v‖ ^ 2 := by
  rw [quadNormSq_def, ← real_inner_self_eq_norm_sq, inner_matApply_eq A (matApply A v) v,
    PiLp.inner_apply]
  simp [RCLike.inner_apply, matApply_def, ← Matrix.mulVec_mulVec, dotProduct, mul_comm]

private lemma qdpj_primal_step_center {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {P : AffineCoupledProblem V n m} (hconv : IsConvexProblem P)
    {xStar : (i : V) → EuclideanSpace ℝ (Fin (n i))} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint P xStar lamStar)
    {rho gamma : ℝ} (hrho : 0 < rho)
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hprox : IsProximalCondition P rho gamma proxMat)
    {x x' : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHat lamHat : V → EuclideanSpace ℝ (Fin m)}
    (hlocal : ∀ i : V, IsQDPJLocalUpdate P rho proxMat x dHat lamHat x' i)
    (hd_sync : ∀ i j : V, dHat i = dHat j)
    (hlam_sync : ∀ i j : V, lamHat i = lamHat j) (i0 : V) :
    P.lagrangian x' lamStar - P.lagrangian xStar lamStar ≤
      (1 / 2) * ∑ i : V,
          (quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x i - xStar i) -
            quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x' i - xStar i) -
            quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x i - x' i)) +
        ⟪lamHat i0 - lamStar + rho • dHat i0, -P.constraintResidual x'⟫_ℝ := by
  have hlocal_ineq : ∀ i : V,
      P.obj i (x' i) - P.obj i (xStar i) ≤
        (1 / 2) * (quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x i - xStar i) -
            quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x' i - xStar i) -
            quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x i - x' i)) +
          ⟪lamHat i + rho • dHat i, matApply (P.coupMat i) (xStar i - x' i)⟫_ℝ := by
    intro i
    let r : EuclideanSpace ℝ (Fin m) := dHat i + rho⁻¹ • lamHat i - matApply (P.coupMat i) (x i)
    have hmin : IsMinOn (fun ξ ↦ P.obj i ξ + (1 / 2) * quadNormSq (proxMat i) (ξ - x i) +
        (rho / 2) * ‖matApply (P.coupMat i) ξ + r‖ ^ 2) Set.univ (x' i) := by
      have hmin0 := (isQDPJLocalUpdate_iff P rho proxMat x dHat lamHat x' i).mp (hlocal i)
      convert hmin0 using 1
      ext ξ
      have hvec : matApply (P.coupMat i) ξ + r =
          matApply (P.coupMat i) ξ - matApply (P.coupMat i) (x i) + dHat i +
            rho⁻¹ • lamHat i := by
        dsimp only [r]; abel
      rw [hvec]
    have hvar := isMin_convex_add_quad_variational (hconv.1 i) (hprox.proxMat_isSymm i)
      hmin (xStar i)
    set g := WithLp.toLp 2 (proxMat i *ᵥ (x' i - x i).ofLp) +
      rho • matApply (P.coupMat i)ᵀ (matApply (P.coupMat i) (x' i) + r)
    have hg_inner : ⟪g, xStar i - x' i⟫_ℝ =
        dotProduct (xStar i - x' i).ofLp
          ((rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) *ᵥ (x' i - x i).ofLp) +
          ⟪lamHat i + rho • dHat i, matApply (P.coupMat i) (xStar i - x' i)⟫_ℝ := by
      have hr_eq : matApply (P.coupMat i) (x' i) + r =
          matApply (P.coupMat i) (x' i - x i) + (dHat i + rho⁻¹ • lamHat i) := by
        dsimp only [r]; rw [matApply_sub]; abel
      have h_prox : ⟪WithLp.toLp 2 (proxMat i *ᵥ (x' i - x i).ofLp), xStar i - x' i⟫_ℝ =
          dotProduct (xStar i - x' i).ofLp (proxMat i *ᵥ (x' i - x i).ofLp) := by
        simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
      have h_coup : ⟪rho • matApply (P.coupMat i)ᵀ (matApply (P.coupMat i) (x' i - x i)),
            xStar i - x' i⟫_ℝ =
          dotProduct (xStar i - x' i).ofLp
            ((rho • ((P.coupMat i)ᵀ * P.coupMat i)) *ᵥ (x' i - x i).ofLp) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
          Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, PiLp.smul_apply, Pi.smul_apply,
          smul_eq_mul, matApply_def]
      have hlin : rho • matApply (P.coupMat i)ᵀ (matApply (P.coupMat i) (x' i) + r) =
          rho • matApply (P.coupMat i)ᵀ (matApply (P.coupMat i) (x' i - x i)) +
            matApply (P.coupMat i)ᵀ (lamHat i + rho • dHat i) := by
        rw [hr_eq]
        simp only [matApply_add, matApply_smul, smul_add, smul_smul,
          mul_inv_cancel₀ hrho.ne', one_smul]
        abel
      dsimp only [g]
      rw [hlin, inner_add_left, inner_add_left, h_prox, h_coup,
        ← inner_matApply_eq (P.coupMat i) (lamHat i + rho • dHat i) (xStar i - x' i)]
      simp only [Matrix.add_mulVec, dotProduct_add]
      ring
    have hquad_id :
        dotProduct (xStar i - x' i).ofLp
            ((rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) *ᵥ (x' i - x i).ofLp) =
          (1 / 2) * (quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x i - xStar i) -
            quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x' i - xStar i) -
            quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x i - x' i)) := by
      rw [dotProduct_sub_mulVec_sub_eq (hprox.primal_metric_mat_isSymm i) (xStar i) (x' i) (x i)]
      rw [← quadNormSq_neg _ (x i - xStar i), ← quadNormSq_neg _ (x' i - xStar i),
        ← quadNormSq_neg _ (x i - x' i)]
      simp [neg_sub]
    have hdiff : P.obj i (x' i) - P.obj i (xStar i) ≤ ⟪g, xStar i - x' i⟫_ℝ := by
      rw [inner_sub_right]
      linarith
    linarith [hdiff, hg_inner, hquad_id]
  have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlocal_ineq i
  have hfeas : P.constraintResidual xStar = 0 := hsaddle.isFeasible
  have hres_sum : ∑ i : V, matApply (P.coupMat i) (xStar i - x' i) = -P.constraintResidual x' := by
    simp only [matApply_sub, Finset.sum_sub_distrib, P.constraintResidual_def]
    have hstar : ∑ i : V, matApply (P.coupMat i) (xStar i) = P.rhs :=
      (P.isFeasible_iff_sum_eq xStar).mp hfeas
    rw [hstar]
    abel
  have hdual_sum :
      ∑ i : V, ⟪lamHat i + rho • dHat i, matApply (P.coupMat i) (xStar i - x' i)⟫_ℝ =
        ⟪lamHat i0 + rho • dHat i0, -P.constraintResidual x'⟫_ℝ := by
    calc
      ∑ i : V, ⟪lamHat i + rho • dHat i, matApply (P.coupMat i) (xStar i - x' i)⟫_ℝ
          = ∑ i : V, ⟪lamHat i0 + rho • dHat i0, matApply (P.coupMat i) (xStar i - x' i)⟫_ℝ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hlam_sync i i0, hd_sync i i0]
      _ = ⟪lamHat i0 + rho • dHat i0, ∑ i : V, matApply (P.coupMat i) (xStar i - x' i)⟫_ℝ :=
            (inner_sum _ _ _).symm
      _ = ⟪lamHat i0 + rho • dHat i0, -P.constraintResidual x'⟫_ℝ := by rw [hres_sum]
  have hlag :
      P.lagrangian x' lamStar - P.lagrangian xStar lamStar =
        (∑ i : V, (P.obj i (x' i) - P.obj i (xStar i))) -
          ⟪lamStar, -P.constraintResidual x'⟫_ℝ := by
    rw [P.lagrangian_def, P.lagrangian_def, P.totalObj_apply, P.totalObj_apply, hfeas,
      inner_zero_right, add_zero, Finset.sum_sub_distrib, inner_neg_right]
    ring
  rw [hlag]
  have hinner_comb :
      ⟪lamHat i0 + rho • dHat i0, -P.constraintResidual x'⟫_ℝ -
          ⟪lamStar, -P.constraintResidual x'⟫_ℝ =
        ⟪lamHat i0 - lamStar + rho • dHat i0, -P.constraintResidual x'⟫_ℝ := by
    rw [← inner_sub_left]
    congr 1
    abel
  rw [Finset.sum_add_distrib, hdual_sum, ← Finset.mul_sum] at hsum_ineq
  linarith [hsum_ineq, hinner_comb]

private lemma qdpj_dual_term_b_young {V : Type*} [Fintype V] [Nonempty V]
    {n : V → ℕ} {m : ℕ} (P : AffineCoupledProblem V n m)
    {rho gamma : ℝ} (hrho : 0 < rho) (hgamma2 : gamma < 2)
    (x x' : (i : V) → EuclideanSpace ℝ (Fin (n i))) (u : EuclideanSpace ℝ (Fin m)) :
    (∑ i : V, (1 / gamma) * ⟪u, matApply (P.coupMat i) (x i - x' i)⟫_ℝ) ≤
      (1 / 2) * (∑ _i : V, (2 - gamma) / (Fintype.card V : ℝ)) *
          (1 / (gamma ^ 2 * rho)) * ‖u‖ ^ 2 +
        (1 / 2) * ∑ i : V, (rho / ((2 - gamma) / (Fintype.card V : ℝ))) *
          quadNormSq ((P.coupMat i)ᵀ * P.coupMat i) (x i - x' i) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have heps_pos : 0 < (2 - gamma) / (Fintype.card V : ℝ) :=
    div_pos (sub_pos.mpr hgamma2) hcard_pos
  let eps : ℝ := (2 - gamma) / (Fintype.card V : ℝ)
  have hterm : ∀ i : V,
      (1 / gamma) * ⟪u, matApply (P.coupMat i) (x i - x' i)⟫_ℝ ≤
        (eps / 2) * (1 / (gamma ^ 2 * rho)) * ‖u‖ ^ 2 +
          (1 / 2) * (rho / eps) *
            quadNormSq ((P.coupMat i)ᵀ * P.coupMat i) (x i - x' i) := by
    intro i
    have hY := young_inner_le heps_pos
      ((1 / (gamma * Real.sqrt rho)) • u)
      (Real.sqrt rho • matApply (P.coupMat i) (x i - x' i))
    have hY_lhs :
        ⟪(1 / (gamma * Real.sqrt rho)) • u,
            Real.sqrt rho • matApply (P.coupMat i) (x i - x' i)⟫_ℝ =
          (1 / gamma) * ⟪u, matApply (P.coupMat i) (x i - x' i)⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right]
      have hs : (Real.sqrt rho) ≠ 0 := (Real.sqrt_pos.mpr hrho).ne'
      field_simp [hs]
    have hY_a :
        ‖(1 / (gamma * Real.sqrt rho)) • u‖ ^ 2 = (1 / (gamma ^ 2 * rho)) * ‖u‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt hrho.le]
      ring
    have hY_b :
        ‖Real.sqrt rho • matApply (P.coupMat i) (x i - x' i)‖ ^ 2 =
          rho * quadNormSq ((P.coupMat i)ᵀ * P.coupMat i) (x i - x' i) := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg rho),
        Real.sq_sqrt hrho.le, quadNormSq_transpose_mul_self_eq']
    rw [hY_lhs, hY_a, hY_b] at hY
    linarith [show (1 / (2 * eps)) * (rho * quadNormSq ((P.coupMat i)ᵀ * P.coupMat i)
        (x i - x' i)) = (1 / 2) * (rho / eps) *
          quadNormSq ((P.coupMat i)ᵀ * P.coupMat i) (x i - x' i) by
            field_simp [heps_pos.ne'],
      show (eps / 2) * ((1 / (gamma ^ 2 * rho)) * ‖u‖ ^ 2) =
        (eps / 2) * (1 / (gamma ^ 2 * rho)) * ‖u‖ ^ 2 by ring]
  calc
    ∑ i : V, (1 / gamma) * ⟪u, matApply (P.coupMat i) (x i - x' i)⟫_ℝ
        ≤ ∑ i : V, ((eps / 2) * (1 / (gamma ^ 2 * rho)) * ‖u‖ ^ 2 +
            (1 / 2) * (rho / eps) *
              quadNormSq ((P.coupMat i)ᵀ * P.coupMat i) (x i - x' i)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (1 / 2) * (∑ _i : V, eps) * (1 / (gamma ^ 2 * rho)) * ‖u‖ ^ 2 +
          (1 / 2) * ∑ i : V, (rho / eps) *
            quadNormSq ((P.coupMat i)ᵀ * P.coupMat i) (x i - x' i) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          simp only [Finset.sum_const, nsmul_eq_mul]
          refine congr_arg₂ (· + ·) (by ring) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

private lemma qdpj_dual_term_c_err {m : ℕ} {rho gamma Δ : ℝ}
    (hrho : 0 < rho) (hgamma0 : 0 < gamma)
    {lam0 lam1 lamStar d0 d1 err : EuclideanSpace ℝ (Fin m)}
    (htilde : lam0 + rho • d1 - lamStar =
      ((gamma - 1) / gamma) • (lam0 - lam1) + (lam1 - lamStar))
    (herr : ‖err‖ ≤ 2 * Real.sqrt m * Δ)
    {M_lam M_x : ℝ} (hM_lam : ‖lam0 - lamStar‖ ≤ M_lam) (hM_lam' : ‖lam1 - lamStar‖ ≤ M_lam)
    (hM_d : ‖d0‖ ≤ M_x) (hM_d' : ‖d1‖ ≤ M_x) :
    ⟪lam0 + rho • d1 - lamStar + rho • (d0 - d1), err⟫_ℝ ≤
      (4 * Δ * (|gamma - 1| / gamma) + 2 * Δ) * Real.sqrt m * M_lam +
        4 * rho * Real.sqrt m * Δ * M_x := by
  have hcs := real_inner_le_norm (lam0 + rho • d1 - lamStar + rho • (d0 - d1)) err
  have hM_lam_nn : 0 ≤ M_lam := (norm_nonneg _).trans hM_lam
  have hM_x_nn : 0 ≤ M_x := (norm_nonneg _).trans hM_d
  have hnorm_lam_diff : ‖lam0 - lam1‖ ≤ 2 * M_lam := by
    have h := norm_sub_le (lam0 - lamStar) (lam1 - lamStar)
    rw [show (lam0 - lamStar) - (lam1 - lamStar) = lam0 - lam1 by abel] at h
    linarith
  have hnorm_tilde : ‖lam0 + rho • d1 - lamStar + rho • (d0 - d1)‖ ≤
      (|gamma - 1| / gamma) * (2 * M_lam) + M_lam + rho * (2 * M_x) := by
    have h1 : ‖lam0 + rho • d1 - lamStar + rho • (d0 - d1)‖ ≤
        ‖((gamma - 1) / gamma) • (lam0 - lam1)‖ + ‖lam1 - lamStar‖ + ‖rho • (d0 - d1)‖ := by
      rw [htilde, add_assoc]
      exact (norm_add_le _ _).trans (by
        rw [add_assoc]
        exact add_le_add_right (norm_add_le _ _) _)
    have h2 : ‖((gamma - 1) / gamma) • (lam0 - lam1)‖ ≤ (|gamma - 1| / gamma) * (2 * M_lam) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hgamma0]
      exact mul_le_mul_of_nonneg_left hnorm_lam_diff (by positivity)
    have h3 : ‖rho • (d0 - d1)‖ ≤ rho * (2 * M_x) := by
      rw [norm_smul, Real.norm_of_nonneg hrho.le]
      exact mul_le_mul_of_nonneg_left
        (by linarith [norm_sub_le d0 d1, hM_d, hM_d']) hrho.le
    linarith
  have hmul : ‖lam0 + rho • d1 - lamStar + rho • (d0 - d1)‖ * ‖err‖ ≤
      ((|gamma - 1| / gamma) * (2 * M_lam) + M_lam + rho * (2 * M_x)) *
        (2 * Real.sqrt m * Δ) :=
    mul_le_mul hnorm_tilde herr (norm_nonneg _) (by positivity)
  linarith [hcs.trans hmul, show ((|gamma - 1| / gamma) * (2 * M_lam) + M_lam + rho * (2 * M_x)) *
      (2 * Real.sqrt m * Δ) =
    (4 * Δ * (|gamma - 1| / gamma) + 2 * Δ) * Real.sqrt m * M_lam +
      4 * rho * Real.sqrt m * Δ * M_x by ring]

private lemma qdpj_dual_error_bound {V : Type*} [Fintype V] [Nonempty V]
    {n : V → ℕ} {m : ℕ} (P : AffineCoupledProblem V n m)
    {rho gamma Δ : ℝ} (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2)
    {x x' : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHat lamHat dHat' lamHat' : V → EuclideanSpace ℝ (Fin m)}
    {lamStar : EuclideanSpace ℝ (Fin m)} (i0 : V)
    (hdual : lamHat' i0 = lamHat i0 + (gamma * rho) • dHat' i0)
    (hd_err : ‖dHat i0 - P.constraintResidual x‖ ≤ 2 * Real.sqrt m * Δ)
    (hd'_err : ‖dHat' i0 - P.constraintResidual x'‖ ≤ 2 * Real.sqrt m * Δ)
    {M_lam M_x : ℝ}
    (hM_lam : ‖lamHat i0 - lamStar‖ ≤ M_lam) (hM_lam' : ‖lamHat' i0 - lamStar‖ ≤ M_lam)
    (hM_d : ‖dHat i0‖ ≤ M_x) (hM_d' : ‖dHat' i0‖ ≤ M_x) :
    ⟪lamHat i0 - lamStar + rho • dHat i0, -P.constraintResidual x'⟫_ℝ ≤
      (1 / (2 * gamma * rho)) * ‖lamHat i0 - lamStar‖ ^ 2 -
        (1 / (2 * gamma * rho)) * ‖lamHat' i0 - lamStar‖ ^ 2 -
        (1 / (2 * gamma * rho) - (gamma - 1) / (rho * gamma ^ 2) -
          (1 / 2) * (∑ _i : V, (2 - gamma) / (Fintype.card V : ℝ)) *
            (1 / (gamma ^ 2 * rho))) * ‖lamHat i0 - lamHat' i0‖ ^ 2 +
        (1 / 2) * ∑ i : V,
          (rho / ((2 - gamma) / (Fintype.card V : ℝ))) *
            quadNormSq ((P.coupMat i)ᵀ * P.coupMat i) (x i - x' i) +
        qdpjQuantizationError m rho gamma Δ M_lam M_x := by
  let lamTilde : EuclideanSpace ℝ (Fin m) := lamHat i0 + rho • dHat' i0
  have hgr_ne : gamma * rho ≠ 0 := (mul_pos hgamma0 hrho).ne'
  have hd'_eq : -dHat' i0 = (1 / (gamma * rho)) • (lamHat i0 - lamHat' i0) := by
    rw [hdual, show lamHat i0 - (lamHat i0 + (gamma * rho) • dHat' i0) =
      -((gamma * rho) • dHat' i0) by abel, smul_neg, smul_smul, one_div_mul_cancel hgr_ne,
      one_smul]
  have htilde_eq : lamTilde - lamStar =
      ((gamma - 1) / gamma) • (lamHat i0 - lamHat' i0) + (lamHat' i0 - lamStar) := by
    have hcoeff : ((gamma - 1) / gamma) • ((-(gamma * rho)) • dHat' i0) +
          (gamma * rho) • dHat' i0 = rho • dHat' i0 := by
      rw [smul_smul, ← add_smul]
      congr 1
      field_simp [hgamma0.ne']
      ring
    dsimp only [lamTilde]
    rw [hdual, show lamHat i0 - (lamHat i0 + (gamma * rho) • dHat' i0) =
      (-(gamma * rho)) • dHat' i0 by rw [neg_smul]; abel]
    calc
      lamHat i0 + rho • dHat' i0 - lamStar
          = ((gamma - 1) / gamma) • ((-(gamma * rho)) • dHat' i0) +
              (gamma * rho) • dHat' i0 + (lamHat i0 - lamStar) := by rw [hcoeff]; abel
      _ = ((gamma - 1) / gamma) • ((-(gamma * rho)) • dHat' i0) +
            (lamHat i0 + (gamma * rho) • dHat' i0 - lamStar) := by abel
  have hsplit : ⟪lamHat i0 - lamStar + rho • dHat i0, -P.constraintResidual x'⟫_ℝ =
      ⟪(1 / (gamma * rho)) • (lamHat i0 - lamHat' i0), lamTilde - lamStar⟫_ℝ +
        ⟪(1 / gamma) • (lamHat i0 - lamHat' i0), dHat i0 - dHat' i0⟫_ℝ +
        ⟪lamTilde - lamStar + rho • (dHat i0 - dHat' i0),
          dHat' i0 - P.constraintResidual x'⟫_ℝ := by
    have hleft : lamHat i0 - lamStar + rho • dHat i0 =
        (lamTilde - lamStar) + rho • (dHat i0 - dHat' i0) := by
      dsimp only [lamTilde]; rw [smul_sub]; abel
    have hright : -P.constraintResidual x' = -dHat' i0 + (dHat' i0 - P.constraintResidual x') := by
      abel
    have hrho_smul : (1 / gamma) • (lamHat i0 - lamHat' i0) =
        rho • ((1 / (gamma * rho)) • (lamHat i0 - lamHat' i0)) := by
      rw [smul_smul]; congr 1; field_simp [hrho.ne']
    have hterm_b : rho * ⟪dHat i0 - dHat' i0, -dHat' i0⟫_ℝ =
        ⟪(1 / gamma) • (lamHat i0 - lamHat' i0), dHat i0 - dHat' i0⟫_ℝ := by
      rw [real_inner_comm, ← real_inner_smul_left, hd'_eq, ← hrho_smul]
    rw [hleft, hright, inner_add_right, inner_add_left, ← hd'_eq,
      real_inner_comm (lamTilde - lamStar), real_inner_smul_left, hterm_b]
  have ha_eq : ⟪(1 / (gamma * rho)) • (lamHat i0 - lamHat' i0), lamTilde - lamStar⟫_ℝ =
      ((gamma - 1) / (rho * gamma ^ 2)) * ‖lamHat i0 - lamHat' i0‖ ^ 2 +
        (1 / (2 * gamma * rho)) *
          (‖lamHat i0 - lamStar‖ ^ 2 - ‖lamHat' i0 - lamStar‖ ^ 2 -
            ‖lamHat i0 - lamHat' i0‖ ^ 2) := by
    rw [htilde_eq, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_smul_left,
      inner_sub_eq_norm_sq (lamHat i0) (lamHat' i0) lamStar]
    ring
  have hnorm_lam_diff : ‖lamHat i0 - lamHat' i0‖ ≤ 2 * M_lam := by
    have h := norm_sub_le (lamHat i0 - lamStar) (lamHat' i0 - lamStar)
    rw [show (lamHat i0 - lamStar) - (lamHat' i0 - lamStar) = lamHat i0 - lamHat' i0 by abel] at h
    linarith
  have hres_diff : P.constraintResidual x - P.constraintResidual x' =
      ∑ i : V, matApply (P.coupMat i) (x i - x' i) := by
    simp only [P.constraintResidual_def, matApply_sub, Finset.sum_sub_distrib]
    abel
  have hb_split : ⟪(1 / gamma) • (lamHat i0 - lamHat' i0), dHat i0 - dHat' i0⟫_ℝ =
      (∑ i : V, (1 / gamma) *
          ⟪lamHat i0 - lamHat' i0, matApply (P.coupMat i) (x i - x' i)⟫_ℝ) +
        (1 / gamma) * ⟪lamHat i0 - lamHat' i0,
          (dHat i0 - P.constraintResidual x) - (dHat' i0 - P.constraintResidual x')⟫_ℝ := by
    have hd_split : dHat i0 - dHat' i0 =
        (∑ i : V, matApply (P.coupMat i) (x i - x' i)) +
          ((dHat i0 - P.constraintResidual x) - (dHat' i0 - P.constraintResidual x')) := by
      rw [← hres_diff]; abel
    rw [hd_split, inner_add_right, inner_sum, real_inner_smul_left]
    simp only [real_inner_smul_left]
  have hb_young := qdpj_dual_term_b_young P hrho hgamma2 x x' (lamHat i0 - lamHat' i0)
  have hb_err :
      (1 / gamma) * ⟪lamHat i0 - lamHat' i0,
          (dHat i0 - P.constraintResidual x) - (dHat' i0 - P.constraintResidual x')⟫_ℝ ≤
        (8 * Δ / gamma) * Real.sqrt m * M_lam := by
    have hcs := real_inner_le_norm (lamHat i0 - lamHat' i0)
      ((dHat i0 - P.constraintResidual x) - (dHat' i0 - P.constraintResidual x'))
    have hnorm_d : ‖(dHat i0 - P.constraintResidual x) - (dHat' i0 - P.constraintResidual x')‖ ≤
        4 * Real.sqrt m * Δ := by
      linarith [norm_sub_le (dHat i0 - P.constraintResidual x) (dHat' i0 - P.constraintResidual x'),
        hd_err, hd'_err]
    have hM_lam_nn : 0 ≤ M_lam := (norm_nonneg _).trans hM_lam
    have hprod : ‖lamHat i0 - lamHat' i0‖ *
          ‖(dHat i0 - P.constraintResidual x) - (dHat' i0 - P.constraintResidual x')‖ ≤
        (2 * M_lam) * (4 * Real.sqrt m * Δ) :=
      mul_le_mul hnorm_lam_diff hnorm_d (norm_nonneg _) (by positivity)
    have h1 : (1 / gamma) * ⟪lamHat i0 - lamHat' i0,
          (dHat i0 - P.constraintResidual x) - (dHat' i0 - P.constraintResidual x')⟫_ℝ ≤
        (1 / gamma) * ((2 * M_lam) * (4 * Real.sqrt m * Δ)) :=
      mul_le_mul_of_nonneg_left (hcs.trans hprod) (by positivity)
    linarith [h1, show (1 / gamma) * ((2 * M_lam) * (4 * Real.sqrt m * Δ)) =
      (8 * Δ / gamma) * Real.sqrt m * M_lam by ring]
  have hc_err := qdpj_dual_term_c_err hrho hgamma0 htilde_eq hd'_err hM_lam hM_lam' hM_d hM_d'
  rw [hsplit, ha_eq, hb_split, qdpjQuantizationError_def]
  linarith [hb_young, hb_err, hc_err]

private lemma qdpj_step_lagrangian_sub_le {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {G : Digraph V} {D : ℕ} (hG : IsStronglyConnectedNetwork G D)
    {P : AffineCoupledProblem V n m} (hconv : IsConvexProblem P)
    {xStar : (i : V) → EuclideanSpace ℝ (Fin (n i))} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint P xStar lamStar)
    {rho gamma Δ : ℝ} (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2) (hΔ : 0 < Δ)
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hprox : IsProximalCondition P rho gamma proxMat)
    {x x' : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHat lamHat dHat' lamHat' : V → EuclideanSpace ℝ (Fin m)}
    (hstep : IsQDPJStep P G D rho gamma Δ proxMat x dHat lamHat x' dHat' lamHat')
    (hd_sync : ∀ i j : V, dHat i = dHat j)
    (hlam_sync : ∀ i j : V, lamHat i = lamHat j)
    (hd_err : ∀ i : V, ‖dHat i - P.constraintResidual x‖ ≤ 2 * Real.sqrt m * Δ)
    {M_lam M_x : ℝ} (i0 : V)
    (hM_lam : ‖lamHat i0 - lamStar‖ ≤ M_lam) (hM_lam' : ‖lamHat' i0 - lamStar‖ ≤ M_lam)
    (hM_d : ‖dHat i0‖ ≤ M_x) (hM_d' : ‖dHat' i0‖ ≤ M_x) :
    0 ≤ P.lagrangian x' lamStar - P.lagrangian xStar lamStar ∧
      P.lagrangian x' lamStar - P.lagrangian xStar lamStar ≤
        qdpjLyapunovConst P rho gamma proxMat x xStar (lamHat i0) lamStar -
          qdpjLyapunovConst P rho gamma proxMat x' xStar (lamHat' i0) lamStar -
          qdpjTheta P rho gamma proxMat x x' (lamHat i0) (lamHat' i0) +
          qdpjQuantizationError m rho gamma Δ M_lam M_x := by
  let _ : Nonempty V := hG.1.to_nonempty
  refine ⟨hsaddle.lagrangian_sub_nonneg x', ?_⟩
  have hcenter := qdpj_primal_step_center hconv hsaddle hrho hprox hstep.1 hd_sync hlam_sync i0
  have hdual := qdpj_dual_error_bound P hrho hgamma0 hgamma2 i0 (hstep.2.2 i0) (hd_err i0)
    (hstep.dHat'_norm_sub_le hG hΔ i0) hM_lam hM_lam' hM_d hM_d'
  have hcomb :
      (1 / 2) * ∑ i : V,
            (quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x i - xStar i) -
              quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x' i - xStar i) -
              quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x i - x' i)) +
          ((1 / (2 * gamma * rho)) * ‖lamHat i0 - lamStar‖ ^ 2 -
            (1 / (2 * gamma * rho)) * ‖lamHat' i0 - lamStar‖ ^ 2 -
            (1 / (2 * gamma * rho) - (gamma - 1) / (rho * gamma ^ 2) -
              (1 / 2) * (∑ _i : V, (2 - gamma) / (Fintype.card V : ℝ)) *
                (1 / (gamma ^ 2 * rho))) * ‖lamHat i0 - lamHat' i0‖ ^ 2 +
            (1 / 2) * ∑ i : V,
              (rho / ((2 - gamma) / (Fintype.card V : ℝ))) *
                quadNormSq ((P.coupMat i)ᵀ * P.coupMat i) (x i - x' i)) =
        qdpjLyapunovConst P rho gamma proxMat x xStar (lamHat i0) lamStar -
          qdpjLyapunovConst P rho gamma proxMat x' xStar (lamHat' i0) lamStar -
          qdpjTheta P rho gamma proxMat x x' (lamHat i0) (lamHat' i0) := by
    have hqsub : ∀ i : V,
        quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
            (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
              ((P.coupMat i)ᵀ * P.coupMat i)) (x i - x' i) =
          quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i) (x i - x' i) -
            (rho / ((2 - gamma) / (Fintype.card V : ℝ))) *
              quadNormSq ((P.coupMat i)ᵀ * P.coupMat i) (x i - x' i) := by
      intro i
      rw [quadNormSq_sub, quadNormSq_smul]
    rw [qdpjLyapunovConst_def, qdpjLyapunovConst_def, qdpjTheta_def]
    simp_rw [hqsub, Finset.sum_sub_distrib]
    ring
  linarith [hcenter, hdual, hcomb]

end AppendixA

/-! ### 3. Repaired Theorem 1: Ergodic convergence -/

section ErgodicConvergence

private lemma lagrangian_average_le {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {P : AffineCoupledProblem V n m} (hconv : IsConvexProblem P)
    (xSeq : ℕ → (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (xStar : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lamStar : EuclideanSpace ℝ (Fin m)) {K : ℕ} (hK : 0 < K) :
    let xBar : (i : V) → EuclideanSpace ℝ (Fin (n i)) :=
      fun i ↦ ((K : ℝ)⁻¹) • ∑ k ∈ Finset.range K, xSeq (k + 1) i
    P.lagrangian xBar lamStar - P.lagrangian xStar lamStar ≤
      ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K,
        (P.lagrangian (xSeq (k + 1)) lamStar - P.lagrangian xStar lamStar) := by
  intro xBar
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hw_sum : ∑ _k ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
    simp [hKpos.ne']
  have hobj_le : ∀ i : V,
      P.obj i (xBar i) ≤ ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, P.obj i (xSeq (k + 1) i) := by
    intro i
    have hmap := (hconv.1 i).map_sum_le (t := Finset.range K) (w := fun _ ↦ (K : ℝ)⁻¹)
      (p := fun k ↦ xSeq (k + 1) i) (fun _ _ ↦ inv_nonneg.mpr hKpos.le) hw_sum
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.smul_sum, ← Finset.mul_sum] at hmap
    exact hmap
  have htotal_le :
      P.totalObj xBar ≤ ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, P.totalObj (xSeq (k + 1)) := by
    calc
      P.totalObj xBar = ∑ i : V, P.obj i (xBar i) := P.totalObj_apply xBar
      _ ≤ ∑ i : V, ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, P.obj i (xSeq (k + 1) i) :=
          Finset.sum_le_sum fun i _ ↦ hobj_le i
      _ = ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, P.totalObj (xSeq (k + 1)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp
  have hres_eq :
      ⟪lamStar, P.constraintResidual xBar⟫_ℝ =
        ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, ⟪lamStar, P.constraintResidual (xSeq (k + 1))⟫_ℝ := by
    have hlin : ∀ i : V,
        matApply (P.coupMat i) (∑ k ∈ Finset.range K, xSeq (k + 1) i) =
          ∑ k ∈ Finset.range K, matApply (P.coupMat i) (xSeq (k + 1) i) := by
      intro i
      exact map_sum (matApplyCLM (P.coupMat i)) (fun k ↦ xSeq (k + 1) i) (Finset.range K)
    have hvec : P.constraintResidual xBar =
        ((K : ℝ)⁻¹) • ∑ k ∈ Finset.range K, P.constraintResidual (xSeq (k + 1)) := by
      simp only [P.constraintResidual_def, xBar, matApply_smul, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, smul_sub, ← Finset.smul_sum]
      have hcard : (K • P.rhs) = (K : ℝ) • P.rhs := (Nat.cast_smul_eq_nsmul ℝ K P.rhs).symm
      rw [hcard, smul_smul, inv_mul_cancel₀ hKpos.ne', one_smul]
      congr 1
      simp_rw [hlin]
      rw [Finset.sum_comm]
    rw [hvec, real_inner_smul_right, inner_sum]
  have hconst : P.lagrangian xStar lamStar =
      ((K : ℝ)⁻¹) * ∑ _k ∈ Finset.range K, P.lagrangian xStar lamStar := by
    simp [hKpos.ne']
  rw [P.lagrangian_def, P.lagrangian_def]
  simp_rw [Finset.sum_sub_distrib, P.lagrangian_def, Finset.sum_add_distrib]
  rw [P.lagrangian_def] at hconst
  simp_rw [Finset.sum_add_distrib] at hconst
  linarith [htotal_le, hres_eq, hconst, show
      ((K : ℝ)⁻¹) *
          (∑ k ∈ Finset.range K, P.totalObj (xSeq (k + 1)) +
            ∑ k ∈ Finset.range K, ⟪lamStar, P.constraintResidual (xSeq (k + 1))⟫_ℝ -
            (∑ _k ∈ Finset.range K, P.totalObj xStar +
              ∑ _k ∈ Finset.range K, ⟪lamStar, P.constraintResidual xStar⟫_ℝ)) =
        ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, P.totalObj (xSeq (k + 1)) +
          ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, ⟪lamStar, P.constraintResidual (xSeq (k + 1))⟫_ℝ -
          ((K : ℝ)⁻¹) * (∑ _k ∈ Finset.range K, P.totalObj xStar +
            ∑ _k ∈ Finset.range K, ⟪lamStar, P.constraintResidual xStar⟫_ℝ) by ring]

private lemma qdpj_trace_step_bound {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {G : Digraph V} {D : ℕ} (hG : IsStronglyConnectedNetwork G D)
    {P : AffineCoupledProblem V n m} (hconv : IsConvexProblem P)
    {xStar : (i : V) → EuclideanSpace ℝ (Fin (n i))} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint P xStar lamStar)
    {rho gamma Δ : ℝ} (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2) (hΔ : 0 < Δ)
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hprox : IsProximalCondition P rho gamma proxMat)
    {xSeq : ℕ → (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHatSeq lamHatSeq : ℕ → V → EuclideanSpace ℝ (Fin m)}
    (htrace : IsQDPJTrace P G D rho gamma Δ proxMat xSeq dHatSeq lamHatSeq)
    (hd0 : ∀ i j : V, dHatSeq 0 i = dHatSeq 0 j)
    (hlam0 : ∀ i j : V, lamHatSeq 0 i = lamHatSeq 0 j)
    (hd0_err : ∀ i : V, ‖dHatSeq 0 i - P.constraintResidual (xSeq 0)‖ ≤ 2 * Real.sqrt m * Δ)
    {M_lam M_x : ℝ}
    (hbd_lam : ∀ k : ℕ, ∀ i : V, ‖lamHatSeq k i - lamStar‖ ≤ M_lam)
    (hbd_d : ∀ k : ℕ, ∀ i : V, ‖dHatSeq k i‖ ≤ M_x)
    (i0 : V) (k : ℕ) :
    0 ≤ P.lagrangian (xSeq (k + 1)) lamStar - P.lagrangian xStar lamStar ∧
      P.lagrangian (xSeq (k + 1)) lamStar - P.lagrangian xStar lamStar ≤
        qdpjLyapunovConst P rho gamma proxMat (xSeq k) xStar (lamHatSeq k i0) lamStar -
          qdpjLyapunovConst P rho gamma proxMat (xSeq (k + 1)) xStar
            (lamHatSeq (k + 1) i0) lamStar -
          qdpjTheta P rho gamma proxMat (xSeq k) (xSeq (k + 1))
            (lamHatSeq k i0) (lamHatSeq (k + 1) i0) +
          qdpjQuantizationError m rho gamma Δ M_lam M_x := by
  have hsync := htrace.dHat_eq_and_lamHat_eq hG hΔ hd0 hlam0 k
  have herr : ∀ i : V, ‖dHatSeq k i - P.constraintResidual (xSeq k)‖ ≤ 2 * Real.sqrt m * Δ := by
    cases k with
    | zero => exact hd0_err
    | succ k' => exact htrace.dHat_succ_norm_sub_le hG hΔ k'
  exact qdpj_step_lagrangian_sub_le hG hconv hsaddle hrho hgamma0 hgamma2 hΔ hprox (htrace k)
    (fun i j ↦ (hsync i j).1) (fun i j ↦ (hsync i j).2) herr i0
    (hbd_lam k i0) (hbd_lam (k + 1) i0) (hbd_d k i0) (hbd_d (k + 1) i0)

private lemma qdpjLyapunovConst_nonneg {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (hV : Nontrivial V) {P : AffineCoupledProblem V n m} {rho gamma : ℝ}
    (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2)
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hprox : IsProximalCondition P rho gamma proxMat)
    (x xStar : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (lam lamStar : EuclideanSpace ℝ (Fin m)) :
    0 ≤ qdpjLyapunovConst P rho gamma proxMat x xStar lam lamStar := by
  rw [qdpjLyapunovConst_def]
  refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_))
    (mul_nonneg (by positivity) (sq_nonneg _))
  exact quadNormSq_nonneg (hprox.primal_metric_mat_posDef hV hrho.le hgamma0 hgamma2 i).posSemidef _

/-- Repaired Theorem 1 (Section 4.2, Eq. (16)): ergodic `O(1/K) + O(Δ)` convergence of the
Lagrangian gap along any synchronized QDPJ-ADMM trace with uniformly bounded iterates. -/
theorem qdpj_admm_ergodic_convergence {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {G : Digraph V} {D : ℕ} (hG : IsStronglyConnectedNetwork G D)
    {P : AffineCoupledProblem V n m} (hconv : IsConvexProblem P)
    {xStar : (i : V) → EuclideanSpace ℝ (Fin (n i))} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint P xStar lamStar)
    {rho gamma Δ : ℝ} (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2) (hΔ : 0 < Δ)
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hprox : IsProximalCondition P rho gamma proxMat)
    {xSeq : ℕ → (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHatSeq lamHatSeq : ℕ → V → EuclideanSpace ℝ (Fin m)}
    (htrace : IsQDPJTrace P G D rho gamma Δ proxMat xSeq dHatSeq lamHatSeq)
    (hd0 : ∀ i j : V, dHatSeq 0 i = dHatSeq 0 j)
    (hlam0 : ∀ i j : V, lamHatSeq 0 i = lamHatSeq 0 j)
    (hd0_err : ∀ i : V, ‖dHatSeq 0 i - P.constraintResidual (xSeq 0)‖ ≤ 2 * Real.sqrt m * Δ)
    {M_lam M_x : ℝ}
    (hbd_lam : ∀ k : ℕ, ∀ i : V, ‖lamHatSeq k i - lamStar‖ ≤ M_lam)
    (hbd_d : ∀ k : ℕ, ∀ i : V, ‖dHatSeq k i‖ ≤ M_x)
    {K : ℕ} (hK : 0 < K) (i0 : V) :
    let xBar : (i : V) → EuclideanSpace ℝ (Fin (n i)) :=
      fun i ↦ ((K : ℝ)⁻¹) • ∑ k ∈ Finset.range K, xSeq (k + 1) i
    P.lagrangian xBar lamStar - P.lagrangian xStar lamStar ≤
      ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K,
        (P.lagrangian (xSeq (k + 1)) lamStar - P.lagrangian xStar lamStar) ∧
    ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K,
        (P.lagrangian (xSeq (k + 1)) lamStar - P.lagrangian xStar lamStar) ≤
      qdpjLyapunovConst P rho gamma proxMat (xSeq 0) xStar (lamHatSeq 0 i0) lamStar / (K : ℝ) +
        qdpjQuantizationError m rho gamma Δ M_lam M_x := by
  refine ⟨lagrangian_average_le hconv xSeq xStar lamStar hK, ?_⟩
  let L : ℕ → ℝ := fun k ↦
    qdpjLyapunovConst P rho gamma proxMat (xSeq k) xStar (lamHatSeq k i0) lamStar
  have hstep_le : ∀ k : ℕ,
      P.lagrangian (xSeq (k + 1)) lamStar - P.lagrangian xStar lamStar ≤
        L k - L (k + 1) + qdpjQuantizationError m rho gamma Δ M_lam M_x := by
    intro k
    have hstep := qdpj_trace_step_bound hG hconv hsaddle hrho hgamma0 hgamma2 hΔ hprox htrace
      hd0 hlam0 hd0_err hbd_lam hbd_d i0 k
    have htheta := qdpjTheta_nonneg hG.1 hrho hgamma0 hgamma2 hprox (xSeq k) (xSeq (k + 1))
      (lamHatSeq k i0) (lamHatSeq (k + 1) i0)
    linarith [hstep.2, htheta]
  have hsum_le :
      ∑ k ∈ Finset.range K,
          (P.lagrangian (xSeq (k + 1)) lamStar - P.lagrangian xStar lamStar) ≤
        L 0 - L K + (K : ℝ) * qdpjQuantizationError m rho gamma Δ M_lam M_x := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep_le k
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' L K, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h1
    exact h1
  have hLK : 0 ≤ L K := qdpjLyapunovConst_nonneg hG.1 hrho hgamma0 hgamma2 hprox
    (xSeq K) xStar (lamHatSeq K i0) lamStar
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hmul := mul_le_mul_of_nonneg_left (by linarith [hsum_le, hLK] :
      ∑ k ∈ Finset.range K, (P.lagrangian (xSeq (k + 1)) lamStar - P.lagrangian xStar lamStar) ≤
        L 0 + (K : ℝ) * qdpjQuantizationError m rho gamma Δ M_lam M_x)
    (inv_nonneg.mpr hKpos.le)
  have hrhs : (K : ℝ)⁻¹ * (L 0 + (K : ℝ) * qdpjQuantizationError m rho gamma Δ M_lam M_x) =
      L 0 / (K : ℝ) + qdpjQuantizationError m rho gamma Δ M_lam M_x := by
    field_simp [hKpos.ne']
  rwa [hrhs] at hmul

end ErgodicConvergence

/-! ### 4. Repaired Corollary 1: Iterate difference average and `limsup` bounds -/

section IterateDifference

/-- Repaired Corollary 1 (finite-horizon average bound, Section 4.2, Corollary 1): for `0 < K`,
the Cesàro average of the weighted primal iterate differences `‖x_i^{[k]} - x_i^{[k+1]}‖^2` is
bounded by `C / K + O(Δ)`. -/
theorem qdpj_admm_iterate_diff_average_bound {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {G : Digraph V} {D : ℕ} (hG : IsStronglyConnectedNetwork G D)
    {P : AffineCoupledProblem V n m} (hconv : IsConvexProblem P)
    {xStar : (i : V) → EuclideanSpace ℝ (Fin (n i))} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint P xStar lamStar)
    {rho gamma Δ : ℝ} (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2) (hΔ : 0 < Δ)
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hprox : IsProximalCondition P rho gamma proxMat)
    {xSeq : ℕ → (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHatSeq lamHatSeq : ℕ → V → EuclideanSpace ℝ (Fin m)}
    (htrace : IsQDPJTrace P G D rho gamma Δ proxMat xSeq dHatSeq lamHatSeq)
    (hd0 : ∀ i j : V, dHatSeq 0 i = dHatSeq 0 j)
    (hlam0 : ∀ i j : V, lamHatSeq 0 i = lamHatSeq 0 j)
    (hd0_err : ∀ i : V, ‖dHatSeq 0 i - P.constraintResidual (xSeq 0)‖ ≤ 2 * Real.sqrt m * Δ)
    {M_lam M_x : ℝ}
    (hbd_lam : ∀ k : ℕ, ∀ i : V, ‖lamHatSeq k i - lamStar‖ ≤ M_lam)
    (hbd_d : ∀ k : ℕ, ∀ i : V, ‖dHatSeq k i‖ ≤ M_x)
    {K : ℕ} (hK : 0 < K) (i0 : V) :
    ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K,
        ((1 / 2) * ∑ i : V,
          quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
            (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
              ((P.coupMat i)ᵀ * P.coupMat i)) (xSeq k i - xSeq (k + 1) i)) ≤
      qdpjLyapunovConst P rho gamma proxMat (xSeq 0) xStar (lamHatSeq 0 i0) lamStar / (K : ℝ) +
        qdpjQuantizationError m rho gamma Δ M_lam M_x := by
  let _ : Nonempty V := hG.1.to_nonempty
  let L : ℕ → ℝ := fun k ↦
    qdpjLyapunovConst P rho gamma proxMat (xSeq k) xStar (lamHatSeq k i0) lamStar
  have hterm : ∀ k : ℕ,
      (1 / 2) * ∑ i : V,
          quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
            (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
              ((P.coupMat i)ᵀ * P.coupMat i)) (xSeq k i - xSeq (k + 1) i) ≤
        L k - L (k + 1) + qdpjQuantizationError m rho gamma Δ M_lam M_x := by
    intro k
    have hstep := qdpj_trace_step_bound hG hconv hsaddle hrho hgamma0 hgamma2 hΔ hprox htrace
      hd0 hlam0 hd0_err hbd_lam hbd_d i0 k
    have hge := qdpjTheta_ge_primal_diff P hrho.ne' hgamma0.ne' proxMat (xSeq k) (xSeq (k + 1))
      (lamHatSeq k i0) (lamHatSeq (k + 1) i0)
    linarith [hstep.1, hstep.2, hge]
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hterm k
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' L K, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_le
  have hLK : 0 ≤ L K := qdpjLyapunovConst_nonneg hG.1 hrho hgamma0 hgamma2 hprox
    (xSeq K) xStar (lamHatSeq K i0) lamStar
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hmul := mul_le_mul_of_nonneg_left (by linarith [hsum_le, hLK] :
      ∑ k ∈ Finset.range K,
          ((1 / 2) * ∑ i : V,
            quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
              (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
                ((P.coupMat i)ᵀ * P.coupMat i)) (xSeq k i - xSeq (k + 1) i)) ≤
        L 0 + (K : ℝ) * qdpjQuantizationError m rho gamma Δ M_lam M_x)
    (inv_nonneg.mpr hKpos.le)
  have hrhs : (K : ℝ)⁻¹ * (L 0 + (K : ℝ) * qdpjQuantizationError m rho gamma Δ M_lam M_x) =
      L 0 / (K : ℝ) + qdpjQuantizationError m rho gamma Δ M_lam M_x := by
    field_simp [hKpos.ne']
  rwa [hrhs] at hmul

/-- Repaired Corollary 1 (asymptotic `limsup` bound, Section 4.2, Corollary 1, Eq. (18)):
the `limsup` as `K → ∞` of the Cesàro average of weighted primal iterate differences is at most
`qdpjQuantizationError m rho gamma Δ M_lam M_x`. -/
theorem qdpj_admm_iterate_diff_limsup_le {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {G : Digraph V} {D : ℕ} (hG : IsStronglyConnectedNetwork G D)
    {P : AffineCoupledProblem V n m} (hconv : IsConvexProblem P)
    {xStar : (i : V) → EuclideanSpace ℝ (Fin (n i))} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint P xStar lamStar)
    {rho gamma Δ : ℝ} (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2) (hΔ : 0 < Δ)
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hprox : IsProximalCondition P rho gamma proxMat)
    {xSeq : ℕ → (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHatSeq lamHatSeq : ℕ → V → EuclideanSpace ℝ (Fin m)}
    (htrace : IsQDPJTrace P G D rho gamma Δ proxMat xSeq dHatSeq lamHatSeq)
    (hd0 : ∀ i j : V, dHatSeq 0 i = dHatSeq 0 j)
    (hlam0 : ∀ i j : V, lamHatSeq 0 i = lamHatSeq 0 j)
    (hd0_err : ∀ i : V, ‖dHatSeq 0 i - P.constraintResidual (xSeq 0)‖ ≤ 2 * Real.sqrt m * Δ)
    {M_lam M_x : ℝ}
    (hbd_lam : ∀ k : ℕ, ∀ i : V, ‖lamHatSeq k i - lamStar‖ ≤ M_lam)
    (hbd_d : ∀ k : ℕ, ∀ i : V, ‖dHatSeq k i‖ ≤ M_x)
    (i0 : V) :
    Filter.limsup (fun K : ℕ ↦ ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K,
        ((1 / 2) * ∑ i : V,
          quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
            (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
              ((P.coupMat i)ᵀ * P.coupMat i)) (xSeq k i - xSeq (k + 1) i))) Filter.atTop ≤
      qdpjQuantizationError m rho gamma Δ M_lam M_x := by
  let u : ℕ → ℝ := fun K ↦ ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K,
    ((1 / 2) * ∑ i : V,
      quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
        (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
          ((P.coupMat i)ᵀ * P.coupMat i)) (xSeq k i - xSeq (k + 1) i))
  let C : ℝ := qdpjLyapunovConst P rho gamma proxMat (xSeq 0) xStar (lamHatSeq 0 i0) lamStar
  let E : ℝ := qdpjQuantizationError m rho gamma Δ M_lam M_x
  have hu_le : ∀ᶠ K : ℕ in Filter.atTop, u K ≤ C / (K : ℝ) + E := by
    refine Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩
    exact qdpj_admm_iterate_diff_average_bound hG hconv hsaddle hrho hgamma0 hgamma2 hΔ hprox
      htrace hd0 hlam0 hd0_err hbd_lam hbd_d hK i0
  have hu_nonneg : ∀ K : ℕ, 0 ≤ u K := by
    intro K
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun k _ ↦ ?_)
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact quadNormSq_nonneg (hprox.primal_residual_mat_posSemidef hG.1 hrho hgamma0 hgamma2 i) _
  have hu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    ⟨0, fun _ hb ↦ by
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (Filter.eventually_map.mp hb)
      exact (hu_nonneg n).trans (hn n le_rfl)⟩
  have hrhs_tendsto : Filter.Tendsto (fun K : ℕ ↦ C / (K : ℝ) + E) Filter.atTop (nhds E) := by
    have h1 : Filter.Tendsto (fun K : ℕ ↦ C / (K : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.add tendsto_const_nhds
  have hlim_le :
      Filter.limsup u Filter.atTop ≤ Filter.limsup (fun K : ℕ ↦ C / (K : ℝ) + E) Filter.atTop :=
    Filter.limsup_le_limsup hu_le hu_cobdd hrhs_tendsto.isBoundedUnder_le
  rwa [hrhs_tendsto.limsup_eq] at hlim_le

end IterateDifference

/-! ### 5. Joint intended-domain non-vacuity witness -/

section NonVacuityWitness

private def twoNodeStationaryDFQAC : ℕ → DFQACState (Fin 2) 1
  | t =>
    { chi := fun _ _ ↦ 0
      xi := fun _ ↦ 2
      maxEst := fun _ _ ↦ 0
      minEst := fun _ _ ↦ 0
      step := t }

/-- Joint intended-domain non-vacuity witness: on `twoNodeQuadraticProblem` (with `rhs = 2 ≠ 0`,
`xStar = (1, 1)`, `lamStar = -1 ≠ 0`) and `twoNodeCompleteDigraph` (`D = 1`), with
`rho = 1`, `gamma = 1`, `Δ = 1`, `proxMat _ = 2 • 1`, the stationary trajectory at
`(xStar, 0, lamStar)` forms a valid `Papers.arxiv_2604_14861.IsQDPJTrace` satisfying all
hypotheses of `Papers.arxiv_2604_14861.qdpj_admm_ergodic_convergence` and
`Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_average_bound` simultaneously for `M_lam = 1`,
`M_x = 1`. -/
theorem qdpj_convergence_witness_fin2 :
    let xStar : (i : Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let proxMat : (i : Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let xSeq : ℕ → (i : Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ xStar
    let dHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let lamHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ lamStar
    IsStronglyConnectedNetwork twoNodeCompleteDigraph 1 ∧
      IsConvexProblem twoNodeQuadraticProblem ∧
      IsSaddlePoint twoNodeQuadraticProblem xStar lamStar ∧
      IsProximalCondition twoNodeQuadraticProblem 1 1 proxMat ∧
      IsQDPJTrace twoNodeQuadraticProblem twoNodeCompleteDigraph 1 1 1 1 proxMat
        xSeq dHatSeq lamHatSeq ∧
      (∀ i j : Fin 2, dHatSeq 0 i = dHatSeq 0 j) ∧
      (∀ i j : Fin 2, lamHatSeq 0 i = lamHatSeq 0 j) ∧
      (∀ i : Fin 2,
        ‖dHatSeq 0 i - twoNodeQuadraticProblem.constraintResidual (xSeq 0)‖ ≤
          2 * Real.sqrt 1 * 1) ∧
      (∀ k : ℕ, ∀ i : Fin 2, ‖lamHatSeq k i - lamStar‖ ≤ 1) ∧
      (∀ k : ℕ, ∀ i : Fin 2, ‖dHatSeq k i‖ ≤ 1) := by
  intro xStar lamStar proxMat xSeq dHatSeq lamHatSeq
  have hfeas : twoNodeQuadraticProblem.constraintResidual xStar = 0 := by
    ext r
    simp [AffineCoupledProblem.constraintResidual_def, xStar]
  have hqdpj_input : qdpjInput twoNodeQuadraticProblem xStar = fun _ ↦ 0 := by
    ext i r
    simp [qdpjInput_def, xStar]
  have hrun : IsDFQACRun twoNodeCompleteDigraph 1 (qdpjInput twoNodeQuadraticProblem xStar) 1
      twoNodeStationaryDFQAC := by
    let _inst : DecidableEq (Fin 2) := fun a b ↦ Classical.propDecidable (a = b)
    refine ⟨?_, fun t ↦ ?_⟩
    · ext i r <;> simp [twoNodeStationaryDFQAC, dfqacInit_def, hqdpj_input]
    · refine ⟨rfl, ?_, ?_, ⟨fun j _ ↦ j, ?_, ?_, ?_⟩⟩
      · intro i r
        refine le_antisymm
          (le_trans (by norm_num [twoNodeStationaryDFQAC]) (Finset.le_sup' (b := i) _
            (Finset.mem_union_right _ (Finset.mem_singleton_self i))))
          (Finset.sup'_le _ _ fun j _ ↦ by norm_num [twoNodeStationaryDFQAC])
      · intro i r
        refine le_antisymm
          (Finset.le_inf' _ _ fun j _ ↦ by norm_num [twoNodeStationaryDFQAC])
          (le_trans (Finset.inf'_le (b := i) _
            (Finset.mem_union_right _ (Finset.mem_singleton_self i)))
            (by norm_num [twoNodeStationaryDFQAC]))
      · intro j p
        rw [dfqacProb_pos_iff]
        exact Or.inr rfl
      · intro i r
        have hl : (whileLoopSplit (fun _ : Fin 1 ↦ (0 : ℤ)) 2).2 = [fun _ ↦ 0] := by
          rw [whileLoopSplit_two]
          norm_num
        have hget : ∀ h : 0 < (whileLoopSplit (fun _ : Fin 1 ↦ (0 : ℤ)) 2).2.length,
            (whileLoopSplit (fun _ : Fin 1 ↦ (0 : ℤ)) 2).2[0] r = 0 := fun h ↦ by
          have hmem : (whileLoopSplit (fun _ : Fin 1 ↦ (0 : ℤ)) 2).2[0] ∈
              ([fun _ ↦ 0] : List (Fin 1 → ℤ)) := by
            rw [← hl]
            exact List.getElem_mem h
          exact congrFun (List.mem_singleton.mp hmem) r
        simp [twoNodeStationaryDFQAC, whileLoopSplit_two, hget]
      · intro i
        have hxi : ∀ j : Fin 2, (twoNodeStationaryDFQAC t).xi j - 1 = 1 := fun _ ↦ rfl
        have hsum1 : ∀ j : Fin 2,
            (∑ _p : Fin ((twoNodeStationaryDFQAC t).xi j - 1),
              if j = i then (1 : ℕ) else 0) = if j = i then 1 else 0 := by
          intro j
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hxi j, one_smul]
        simp_rw [hsum1]
        fin_cases i <;> simp [twoNodeStationaryDFQAC]
  have htrace : IsQDPJTrace twoNodeQuadraticProblem twoNodeCompleteDigraph 1 1 1 1 proxMat
      xSeq dHatSeq lamHatSeq := by
    intro k
    refine ⟨fun i ξ _ ↦ ?_, ⟨twoNodeStationaryDFQAC, 1, hrun,
        ⟨by simp [twoNodeStationaryDFQAC], by simp [twoNodeStationaryDFQAC],
          fun _ _ ↦ by simp [twoNodeStationaryDFQAC]⟩,
        fun i ↦ by ext r; simp [dHatSeq, twoNodeStationaryDFQAC]⟩,
      fun i ↦ by simp [lamHatSeq, dHatSeq]⟩
    dsimp only [xSeq]
    have hval1 :
        twoNodeQuadraticProblem.obj i (xStar i) +
            (1 / 2) * quadNormSq (proxMat i) (xStar i - xStar i) +
            (1 / 2) * ‖matApply (twoNodeQuadraticProblem.coupMat i) (xStar i) -
              matApply (twoNodeQuadraticProblem.coupMat i) (xStar i) +
              dHatSeq k i + (1 : ℝ)⁻¹ • lamHatSeq k i‖ ^ 2 = 1 := by
      simp [xStar, lamStar, dHatSeq, lamHatSeq, proxMat, EuclideanSpace.norm_sq_eq]
      norm_num
    have hval2 :
        twoNodeQuadraticProblem.obj i ξ +
            (1 / 2) * quadNormSq (proxMat i) (ξ - xStar i) +
            (1 / 2) * ‖matApply (twoNodeQuadraticProblem.coupMat i) ξ -
              matApply (twoNodeQuadraticProblem.coupMat i) (xStar i) +
              dHatSeq k i + (1 : ℝ)⁻¹ • lamHatSeq k i‖ ^ 2 =
          2 * (ξ 0 - 1) ^ 2 + 1 := by
      simp only [twoNodeQuadraticProblem_obj, twoNodeQuadraticProblem_coupMat, xStar, dHatSeq,
        lamHatSeq, lamStar, proxMat, quadNormSq_def, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, inv_one, one_smul, matApply_apply, add_zero,
        EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
      simp [dotProduct]
      ring
    have hle : 1 ≤ 2 * (ξ 0 - 1) ^ 2 + 1 := by nlinarith [sq_nonneg (ξ 0 - 1)]
    simpa only [Set.mem_ofPred_eq, hval1, hval2] using hle
  refine ⟨isStronglyConnectedNetwork_twoNodeCompleteDigraph,
    isConvexProblem_twoNodeQuadraticProblem,
    isSaddlePoint_twoNodeQuadraticProblem,
    isProximalCondition_twoNodeQuadraticProblem,
    htrace,
    fun _ _ ↦ rfl,
    fun _ _ ↦ rfl,
    fun i ↦ by simp [dHatSeq, xSeq, hfeas],
    fun _ _ ↦ by simp [lamHatSeq],
    fun _ _ ↦ by simp [dHatSeq]⟩

end NonVacuityWitness

end Papers.arxiv_2604_14861
