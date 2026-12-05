module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingjie Zhou, Shubin Fu, Eric Tsz Shun
   Chung, "An algebraic multiscale preconditioner for large sparse SPD matrices",
   arXiv:2606.04864, https://arxiv.org/abs/2606.04864v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2606_04864.DomainDecomp

/-!
# Formalization Notes Witnesses for Lemma 3 of `arXiv:2606.04864`

This module formalizes under standard Lean axioms two genuine 1D elliptic finite element
counterexamples witnessing that the sign assumptions invoked in the proof of Lemma 3
(`main-text.tex`, Section 4, lines 540–593) do not follow from
symmetric positive definiteness of an elliptic Galerkin stiffness matrix alone:

1. `dirichletDiffusionBilin`: the 1D steady-state elliptic diffusion bilinear form
   $a(p, q) = \int_0^1 p'(t) q'(t)\,dt$ on `Polynomial ℝ`.
2. `exists_galerkinStiffness_negRowSum_counterexample`: an explicit linearly independent
   four-element polynomial basis vanishing at $t = 1$ whose Galerkin stiffness matrix is symmetric
   positive definite with nonpositive off-diagonal entries and positive definite local weight
   matrices, yet has a strictly negative row sum and violates the unguarded subdomain Neumann
   energy bound.
3. `exists_galerkinStiffness_posOffDiag_counterexample`: an explicit linearly independent
   four-element polynomial basis vanishing at $t = 1$ whose Galerkin stiffness matrix is symmetric
   positive definite with nonnegative (strictly positive) row sums, positive semidefinite local
   Neumann matrices, and positive definite local weight matrices, yet has a strictly positive cut
   off-diagonal entry and violates the unguarded subdomain Neumann energy bound.

## Main declarations

* `Papers.arxiv_2606_04864.dirichletDiffusionBilin`,
  `Papers.arxiv_2606_04864.dirichletDiffusionBilin_apply`,
  `Papers.arxiv_2606_04864.dirichletDiffusionBilin_comm`,
  `Papers.arxiv_2606_04864.dirichletDiffusionBilin_self_nonneg`.
* `Papers.arxiv_2606_04864.exists_galerkinStiffness_negRowSum_counterexample`,
  `Papers.arxiv_2606_04864.exists_galerkinStiffness_posOffDiag_counterexample`.

## Source correspondence

* `main-text.tex`, Section 4, Lemma 3 (lines 540–593):
  `exists_galerkinStiffness_negRowSum_counterexample`,
  `exists_galerkinStiffness_posOffDiag_counterexample`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2606_04864

section GalerkinCounterexamples

/-- The 1D steady-state elliptic diffusion bilinear form $a(p, q) = \int_0^1 p'(t) q'(t)\,dt$ on
`Polynomial ℝ`. -/
noncomputable def dirichletDiffusionBilin : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q ↦ ∫ t in (0 : ℝ)..1, p.derivative.eval t * q.derivative.eval t)
    (fun p₁ p₂ q ↦ by
      have hcongr : (fun t ↦ (p₁ + p₂).derivative.eval t * q.derivative.eval t) =
          fun t ↦ p₁.derivative.eval t * q.derivative.eval t +
            p₂.derivative.eval t * q.derivative.eval t := by ext t; simp [add_mul]
      rw [hcongr]
      exact intervalIntegral.integral_add
        ((p₁.derivative.continuous.mul q.derivative.continuous).intervalIntegrable 0 1)
        ((p₂.derivative.continuous.mul q.derivative.continuous).intervalIntegrable 0 1))
    (fun c p q ↦ by
      have hcongr : (fun t ↦ (c • p).derivative.eval t * q.derivative.eval t) =
          fun t ↦ c * (p.derivative.eval t * q.derivative.eval t) := by ext t; simp [mul_assoc]
      rw [hcongr, intervalIntegral.integral_const_mul, smul_eq_mul])
    (fun p q₁ q₂ ↦ by
      have hcongr : (fun t ↦ p.derivative.eval t * (q₁ + q₂).derivative.eval t) =
          fun t ↦ p.derivative.eval t * q₁.derivative.eval t +
            p.derivative.eval t * q₂.derivative.eval t := by ext t; simp [mul_add]
      rw [hcongr]
      exact intervalIntegral.integral_add
        ((p.derivative.continuous.mul q₁.derivative.continuous).intervalIntegrable 0 1)
        ((p.derivative.continuous.mul q₂.derivative.continuous).intervalIntegrable 0 1))
    (fun c p q ↦ by
      have hcongr : (fun t ↦ p.derivative.eval t * (c • q).derivative.eval t) =
          fun t ↦ c * (p.derivative.eval t * q.derivative.eval t) := by ext t; simp [mul_left_comm]
      rw [hcongr, intervalIntegral.integral_const_mul, smul_eq_mul])

/-- Definitional unfolding of `dirichletDiffusionBilin` on a pair of polynomials. -/
@[simp, grind =] theorem dirichletDiffusionBilin_apply (p q : Polynomial ℝ) :
    dirichletDiffusionBilin p q = ∫ t in (0 : ℝ)..1, p.derivative.eval t * q.derivative.eval t :=
  rfl

/-- Symmetry of `dirichletDiffusionBilin`. -/
theorem dirichletDiffusionBilin_comm (p q : Polynomial ℝ) :
    dirichletDiffusionBilin p q = dirichletDiffusionBilin q p := by
  simp only [dirichletDiffusionBilin_apply, mul_comm]

/-- Nonnegativity of `dirichletDiffusionBilin p p` for every polynomial `p`. -/
theorem dirichletDiffusionBilin_self_nonneg (p : Polynomial ℝ) :
    0 ≤ dirichletDiffusionBilin p p := by
  rw [dirichletDiffusionBilin_apply]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_self_nonneg _

private lemma integral_zero_one_deg6 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    (∫ t in (0 : ℝ)..1,
      a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6) =
      a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 + a₅ / 6 + a₆ / 7 := by
  let Q : Polynomial ℝ :=
    Polynomial.C a₀ * Polynomial.X + Polynomial.C (a₁ / 2) * Polynomial.X ^ 2 +
    Polynomial.C (a₂ / 3) * Polynomial.X ^ 3 + Polynomial.C (a₃ / 4) * Polynomial.X ^ 4 +
    Polynomial.C (a₄ / 5) * Polynomial.X ^ 5 + Polynomial.C (a₅ / 6) * Polynomial.X ^ 6 +
    Polynomial.C (a₆ / 7) * Polynomial.X ^ 7
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Q.eval t)
        (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5 + a₆ * x ^ 6) x := by
    intro x _
    convert Q.hasDerivAt x using 1
    simp only [Q, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_zero, Nat.cast_ofNat]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦
      a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]; ring

private noncomputable def legAntideriv : Fin 4 → Polynomial ℝ
  | 0 => Polynomial.X - 1
  | 1 => 3 * Polynomial.X ^ 2 - 3 * Polynomial.X
  | 2 => 10 * Polynomial.X ^ 3 - 15 * Polynomial.X ^ 2 + 5 * Polynomial.X
  | 3 => 35 * Polynomial.X ^ 4 - 70 * Polynomial.X ^ 3 + 42 * Polynomial.X ^ 2 - 7 * Polynomial.X

private lemma legAntideriv_eval_one (m : Fin 4) : (legAntideriv m).eval 1 = 0 := by
  fin_cases m <;> simp [legAntideriv] <;> norm_num

private lemma dirichletDiffusionBilin_legAntideriv_zero (n : Fin 4) :
    dirichletDiffusionBilin (legAntideriv 0) (legAntideriv n) = if n = 0 then 1 else 0 := by
  rw [dirichletDiffusionBilin_apply]
  have hcongr : (fun t : ℝ ↦ (legAntideriv 0).derivative.eval t *
      (legAntideriv n).derivative.eval t) = fun t ↦ (legAntideriv n).derivative.eval t := by
    ext t; simp [legAntideriv]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (legAntideriv n).hasDerivAt x)
    ((legAntideriv n).derivative.continuous.intervalIntegrable 0 1), legAntideriv_eval_one]
  fin_cases n <;> simp [legAntideriv]

private lemma dirichletDiffusionBilin_legAntideriv (m n : Fin 4) :
    dirichletDiffusionBilin (legAntideriv m) (legAntideriv n) =
      if m = n then (![1, 3, 5, 7] : Fin 4 → ℝ) m else 0 := by
  have heval : ∀ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) (p q : Polynomial ℝ),
      (∀ t : ℝ, p.derivative.eval t * q.derivative.eval t =
        a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6) →
      dirichletDiffusionBilin p q =
        a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 + a₅ / 6 + a₆ / 7 := fun _ _ _ _ _ _ _ _ _ h ↦ by
    rw [dirichletDiffusionBilin_apply, funext h, integral_zero_one_deg6]
  have h11 : dirichletDiffusionBilin (legAntideriv 1) (legAntideriv 1) = 3 := by
    rw [heval 9 (-36) 36 0 0 0 0] <;> [norm_num; (intro t; simp [legAntideriv]; ring)]
  have h12 : dirichletDiffusionBilin (legAntideriv 1) (legAntideriv 2) = 0 := by
    rw [heval (-15) 120 (-270) 180 0 0 0] <;> [norm_num; (intro t; simp [legAntideriv]; ring)]
  have h13 : dirichletDiffusionBilin (legAntideriv 1) (legAntideriv 3) = 0 := by
    rw [heval 21 (-294) 1134 (-1680) 840 0 0] <;> [norm_num; (intro t; simp [legAntideriv]; ring)]
  have h22 : dirichletDiffusionBilin (legAntideriv 2) (legAntideriv 2) = 5 := by
    rw [heval 25 (-300) 1200 (-1800) 900 0 0] <;> [norm_num; (intro t; simp [legAntideriv]; ring)]
  have h23 : dirichletDiffusionBilin (legAntideriv 2) (legAntideriv 3) = 0 := by
    rw [heval (-35) 630 (-3780) 9520 (-10500) 4200 0] <;>
      [norm_num; (intro t; simp [legAntideriv]; ring)]
  have h33 : dirichletDiffusionBilin (legAntideriv 3) (legAntideriv 3) = 7 := by
    rw [heval 49 (-1176) 9996 (-37240) 67620 (-58800) 19600] <;>
      [norm_num; (intro t; simp [legAntideriv]; ring)]
  fin_cases m <;> fin_cases n
  · exact dirichletDiffusionBilin_legAntideriv_zero 0
  · exact dirichletDiffusionBilin_legAntideriv_zero 1
  · exact dirichletDiffusionBilin_legAntideriv_zero 2
  · exact dirichletDiffusionBilin_legAntideriv_zero 3
  · rw [dirichletDiffusionBilin_comm]; exact dirichletDiffusionBilin_legAntideriv_zero 1
  · exact h11
  · exact h12
  · exact h13
  · rw [dirichletDiffusionBilin_comm]; exact dirichletDiffusionBilin_legAntideriv_zero 2
  · rw [dirichletDiffusionBilin_comm]; exact h12
  · exact h22
  · exact h23
  · rw [dirichletDiffusionBilin_comm]; exact dirichletDiffusionBilin_legAntideriv_zero 3
  · rw [dirichletDiffusionBilin_comm]; exact h13
  · rw [dirichletDiffusionBilin_comm]; exact h23
  · exact h33

private def twoBlockPartition : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

private lemma isSubdomainPartition_twoBlockPartition :
    IsSubdomainPartition twoBlockPartition := by
  refine ⟨fun i j hij ↦ ?_, fun u ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [twoBlockPartition]
  · fin_cases u <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
      exact ⟨1, by decide⟩; exact ⟨1, by decide⟩]

private lemma card_twoBlockPartition (i : Fin 2) : (twoBlockPartition i).card = 2 := by
  fin_cases i <;> decide

private noncomputable def negRowSumBasis : Fin 4 → Polynomial ℝ
  | 0 => legAntideriv 0
  | 1 => (-2 : ℝ) • legAntideriv 0 + legAntideriv 1
  | 2 => -legAntideriv 1 + legAntideriv 2
  | 3 => -legAntideriv 2 + legAntideriv 3

private noncomputable def posOffDiagBasis : Fin 4 → Polynomial ℝ
  | 0 => legAntideriv 0 + (2 : ℝ) • legAntideriv 1
  | 1 => legAntideriv 0 - (2 : ℝ) • legAntideriv 1 + legAntideriv 3
  | 2 => (2 : ℝ) • legAntideriv 1 + legAntideriv 2
  | 3 => legAntideriv 0 - (2 : ℝ) • legAntideriv 1 - legAntideriv 3

private lemma galerkinStiffness_negRowSumBasis :
    Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis =
      ![![1, -2, 0, 0], ![-2, 7, -3, 0], ![0, -3, 8, -5], ![0, 0, -5, 12]] := by
  ext j k; rw [Matrix.galerkinStiffness_apply]
  fin_cases j <;> fin_cases k <;>
    simp only [negRowSumBasis, map_add, map_neg, map_smul, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, dirichletDiffusionBilin_legAntideriv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    norm_num

private lemma galerkinStiffness_posOffDiagBasis :
    Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis =
      ![![13, -11, 12, -11], ![-11, 20, -12, 6], ![12, -12, 17, -12], ![-11, 6, -12, 20]] := by
  ext j k; rw [Matrix.galerkinStiffness_apply]
  fin_cases j <;> fin_cases k <;>
    simp only [posOffDiagBasis, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, dirichletDiffusionBilin_legAntideriv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    norm_num

private lemma eq_zero_of_sq_le_zero {r : ℝ} (h : r ^ 2 ≤ 0) : r = 0 :=
  sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg r))

private lemma linearIndependent_of_posDef_galerkin {Φ : Fin 4 → Polynomial ℝ}
    (hpd : (Matrix.galerkinStiffness dirichletDiffusionBilin Φ).PosDef) :
    LinearIndependent ℝ Φ := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hq : dotProduct c (Matrix.galerkinStiffness dirichletDiffusionBilin Φ *ᵥ c) = 0 := by
    simp [Matrix.dotProduct_mulVec_galerkinStiffness, hc]
  by_contra hne
  have hpos := hpd.dotProduct_mulVec_pos (fun h0 ↦ hne (fun j ↦ congrFun h0 j))
  rw [star_trivial, hq] at hpos; exact lt_irrefl 0 hpos

private lemma not_exists_decomp_of_lt {A : Matrix (Fin 4) (Fin 4) ℝ} {x : Fin 4 → ℝ}
    (hlt : Matrix.energyQuad A x <
      ∑ i, Matrix.energyQuad (localNeumannMatrix A (twoBlockPartition i))
        (subdomainRestriction (twoBlockPartition i) *ᵥ x)) :
    ¬ ∃ x_loc : ∀ i, twoBlockPartition i → ℝ,
      x = ∑ i, (subdomainRestriction (twoBlockPartition i))ᵀ *ᵥ x_loc i ∧
        ∑ i, Matrix.energyQuad (localNeumannMatrix A (twoBlockPartition i)) (x_loc i) ≤
          Matrix.energyQuad A x := by
  rintro ⟨x_loc, hx_eq, hle⟩
  have hx := (isSubdomainPartition_twoBlockPartition.eq_sum_prolongation_iff x x_loc).mp hx_eq
  simp_rw [hx] at hle; linarith

/-- Genuine 1D elliptic Galerkin stiffness counterexample showing that nonpositive off-diagonal
entries and symmetric positive definiteness do not imply nonnegative row sums or the unguarded
subdomain Neumann energy bound. -/
theorem exists_galerkinStiffness_negRowSum_counterexample :
    ∃ (Φ : Fin 4 → Polynomial ℝ) (Ω : Fin 2 → Finset (Fin 4)),
      LinearIndependent ℝ Φ ∧ (∀ j, (Φ j).eval 1 = 0) ∧
      let A := Matrix.galerkinStiffness dirichletDiffusionBilin Φ
      A.PosDef ∧ IsSubdomainPartition Ω ∧ (∀ i, (Ω i).card = 2) ∧
      (∀ i, (localNeumannMatrix A (Ω i)).PosSemidef) ∧
      (∀ i, (localWeightMatrix A (Ω i)).PosDef) ∧
      (∀ j k, j ≠ k → A j k ≤ 0) ∧ (∃ j, ∑ k, A j k < 0) ∧
      (∃ x : Fin 4 → ℝ, ¬ ∃ x_loc : ∀ i, Ω i → ℝ,
        x = ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x_loc i ∧
          ∑ i, Matrix.energyQuad (localNeumannMatrix A (Ω i)) (x_loc i) ≤
            Matrix.energyQuad A x) := by
  let A := Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis
  have hA_symm : A.IsSymm := Matrix.isSymm_galerkinStiffness _ dirichletDiffusionBilin_comm
  have hA_quad : ∀ c : Fin 4 → ℝ, dotProduct c (A *ᵥ c) =
      (c 0 - 2 * c 1) ^ 2 + 3 * (c 1 - c 2) ^ 2 + 5 * (c 2 - c 3) ^ 2 + 7 * c 3 ^ 2 := fun c ↦ by
    change dotProduct c (Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis *ᵥ c) = _
    rw [galerkinStiffness_negRowSumBasis]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
  have hA_pd : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hA_symm) fun c hc ↦ ?_
    rw [star_trivial, hA_quad c]; by_contra hle; push Not at hle
    have h3 := eq_zero_of_sq_le_zero (r := c 3)
      (by linarith [sq_nonneg (c 0 - 2 * c 1), sq_nonneg (c 1 - c 2), sq_nonneg (c 2 - c 3)])
    have h2 := eq_zero_of_sq_le_zero (r := c 2 - c 3)
      (by linarith [sq_nonneg (c 0 - 2 * c 1), sq_nonneg (c 1 - c 2), sq_nonneg (c 3)])
    have h1 := eq_zero_of_sq_le_zero (r := c 1 - c 2)
      (by linarith [sq_nonneg (c 0 - 2 * c 1), sq_nonneg (c 2 - c 3), sq_nonneg (c 3)])
    have h0 := eq_zero_of_sq_le_zero (r := c 0 - 2 * c 1)
      (by linarith [sq_nonneg (c 1 - c 2), sq_nonneg (c 2 - c 3), sq_nonneg (c 3)])
    refine hc (funext fun j ↦ ?_)
    fin_cases j
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
    · change c 2 = 0; linarith
    · exact h3
  have hoff : ∀ j k, j ≠ k → A j k ≤ 0 := fun j k hjk ↦ by
    change Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis j k ≤ 0
    rw [galerkinStiffness_negRowSumBasis]; fin_cases j <;> fin_cases k <;> simp_all
  have hS_pd : ∀ i, (localWeightMatrix A (twoBlockPartition i)).PosDef := fun i ↦ by
    rw [posDef_localWeightMatrix_iff]; rintro ⟨u, hu⟩
    rw [localWeightDiag_eq_neg_sum_finset_erase]
    change 0 < -∑ v ∈ (twoBlockPartition i).erase u,
      Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis u v
    rw [galerkinStiffness_negRowSumBasis]
    fin_cases i <;> fin_cases u <;> simp_all [twoBlockPartition]
  let x : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hfail : ¬ ∃ x_loc : ∀ i, twoBlockPartition i → ℝ,
      x = ∑ i, (subdomainRestriction (twoBlockPartition i))ᵀ *ᵥ x_loc i ∧
        ∑ i, Matrix.energyQuad (localNeumannMatrix A (twoBlockPartition i)) (x_loc i) ≤
          Matrix.energyQuad A x := by
    refine not_exists_decomp_of_lt ?_
    have heq := energyQuad_eq_sum_localNeumann_add_rowSum_add_cut hA_symm
      isSubdomainPartition_twoBlockPartition x
    have hglob : Matrix.energyQuad A x = 1 := by rw [Matrix.energyQuad_apply, hA_quad]; norm_num [x]
    have hrow_x : ∑ j : Fin 4, (∑ k : Fin 4, A j k) * x j ^ 2 = -1 := by
      change ∑ j : Fin 4,
        (∑ k : Fin 4, Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis j k) *
          x j ^ 2 = -1
      rw [galerkinStiffness_negRowSumBasis]; simp [Fin.sum_univ_four, x]; norm_num
    have hcut_x : (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ i' ∈ Finset.univ.erase i,
        ∑ u ∈ twoBlockPartition i, ∑ v ∈ twoBlockPartition i', (-A u v) * (x u - x v) ^ 2 = 0 := by
      change (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ i' ∈ Finset.univ.erase i,
        ∑ u ∈ twoBlockPartition i, ∑ v ∈ twoBlockPartition i',
          (-Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis u v) *
            (x u - x v) ^ 2 = 0
      rw [galerkinStiffness_negRowSumBasis]; simp [Fin.sum_univ_two, twoBlockPartition, x]
    linarith
  exact ⟨negRowSumBasis, twoBlockPartition, linearIndependent_of_posDef_galerkin hA_pd,
    fun j ↦ by fin_cases j <;> simp [negRowSumBasis, legAntideriv_eval_one],
    hA_pd, isSubdomainPartition_twoBlockPartition, card_twoBlockPartition,
    fun i ↦ posSemidef_localNeumannMatrix hA_symm hoff _, hS_pd, hoff,
    ⟨0, by rw [galerkinStiffness_negRowSumBasis]; simp [Fin.sum_univ_four]⟩,
    ⟨x, hfail⟩⟩

/-- Genuine 1D elliptic Galerkin stiffness counterexample showing that symmetric positive
definiteness, strictly positive row sums, positive semidefinite local Neumann matrices, and
positive definite local weighting matrices do not imply nonpositive cut off-diagonal entries or
the unguarded subdomain Neumann energy bound. -/
theorem exists_galerkinStiffness_posOffDiag_counterexample :
    ∃ (Ψ : Fin 4 → Polynomial ℝ) (Ω : Fin 2 → Finset (Fin 4)),
      LinearIndependent ℝ Ψ ∧ (∀ j, (Ψ j).eval 1 = 0) ∧
      let A := Matrix.galerkinStiffness dirichletDiffusionBilin Ψ
      A.PosDef ∧ (∀ j, 0 ≤ ∑ k, A j k) ∧ IsSubdomainPartition Ω ∧ (∀ i, (Ω i).card = 2) ∧
      (∀ i, (localNeumannMatrix A (Ω i)).PosSemidef) ∧
      (∀ i, (localWeightMatrix A (Ω i)).PosDef) ∧
      (∃ j k, j ≠ k ∧ 0 < A j k) ∧
      (∃ x : Fin 4 → ℝ, ¬ ∃ x_loc : ∀ i, Ω i → ℝ,
        x = ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x_loc i ∧
          ∑ i, Matrix.energyQuad (localNeumannMatrix A (Ω i)) (x_loc i) ≤
            Matrix.energyQuad A x) := by
  let A := Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis
  have hA_symm : A.IsSymm := Matrix.isSymm_galerkinStiffness _ dirichletDiffusionBilin_comm
  have hA_quad : ∀ c : Fin 4 → ℝ, dotProduct c (A *ᵥ c) =
      (c 0 + c 1 + c 3) ^ 2 + 3 * (2 * c 0 - 2 * c 1 + 2 * c 2 - 2 * c 3) ^ 2 +
        5 * c 2 ^ 2 + 7 * (c 1 - c 3) ^ 2 := fun c ↦ by
    change dotProduct c (Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis *ᵥ c) = _
    rw [galerkinStiffness_posOffDiagBasis]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
  have hA_pd : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hA_symm) fun c hc ↦ ?_
    rw [star_trivial, hA_quad c]; by_contra hle; push Not at hle
    have h2 := eq_zero_of_sq_le_zero (r := c 2) (by
      linarith [sq_nonneg (c 0 + c 1 + c 3), sq_nonneg (2 * c 0 - 2 * c 1 + 2 * c 2 - 2 * c 3),
        sq_nonneg (c 1 - c 3)])
    have h13 := eq_zero_of_sq_le_zero (r := c 1 - c 3) (by
      linarith [sq_nonneg (c 0 + c 1 + c 3), sq_nonneg (2 * c 0 - 2 * c 1 + 2 * c 2 - 2 * c 3),
        sq_nonneg (c 2)])
    have h013 := eq_zero_of_sq_le_zero (r := c 0 + c 1 + c 3) (by
      linarith [sq_nonneg (2 * c 0 - 2 * c 1 + 2 * c 2 - 2 * c 3), sq_nonneg (c 2),
        sq_nonneg (c 1 - c 3)])
    have hmid := eq_zero_of_sq_le_zero (r := 2 * c 0 - 2 * c 1 + 2 * c 2 - 2 * c 3) (by
      linarith [sq_nonneg (c 0 + c 1 + c 3), sq_nonneg (c 2), sq_nonneg (c 1 - c 3)])
    refine hc (funext fun j ↦ ?_)
    fin_cases j
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
    · exact h2
    · change c 3 = 0; linarith
  have hrow_nn : ∀ j, 0 ≤ ∑ k, A j k := fun j ↦ by
    change 0 ≤ ∑ k, Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis j k
    rw [galerkinStiffness_posOffDiagBasis]; fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
  have hloc_off : ∀ i, ∀ u v : twoBlockPartition i,
      u ≠ v → localStiffness A (twoBlockPartition i) u v ≤ 0 := by
    rintro i ⟨u, hu⟩ ⟨v, hv⟩ huv
    rw [localStiffness_apply]
    change Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis u v ≤ 0
    rw [galerkinStiffness_posOffDiagBasis]
    have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
    fin_cases i <;> fin_cases u <;> fin_cases v <;>
      (dsimp only at hu hv ⊢;
        first
        | exact absurd hu (by decide)
        | exact absurd hv (by decide)
        | simp_all [twoBlockPartition])
  have hS_pd : ∀ i, (localWeightMatrix A (twoBlockPartition i)).PosDef := fun i ↦ by
    rw [posDef_localWeightMatrix_iff]; rintro ⟨u, hu⟩
    rw [localWeightDiag_eq_neg_sum_finset_erase]
    change 0 < -∑ v ∈ (twoBlockPartition i).erase u,
      Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis u v
    rw [galerkinStiffness_posOffDiagBasis]
    fin_cases i <;> fin_cases u <;> simp_all [twoBlockPartition]
  let x : Fin 4 → ℝ := ![1, 0, -1, 0]
  have hfail : ¬ ∃ x_loc : ∀ i, twoBlockPartition i → ℝ,
      x = ∑ i, (subdomainRestriction (twoBlockPartition i))ᵀ *ᵥ x_loc i ∧
        ∑ i, Matrix.energyQuad (localNeumannMatrix A (twoBlockPartition i)) (x_loc i) ≤
          Matrix.energyQuad A x := by
    refine not_exists_decomp_of_lt ?_
    have heq := energyQuad_eq_sum_localNeumann_add_rowSum_add_cut hA_symm
      isSubdomainPartition_twoBlockPartition x
    have hglob : Matrix.energyQuad A x = 6 := by rw [Matrix.energyQuad_apply, hA_quad]; norm_num [x]
    have hrow_x : ∑ j : Fin 4, (∑ k : Fin 4, A j k) * x j ^ 2 = 8 := by
      change ∑ j : Fin 4,
        (∑ k : Fin 4, Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis j k) *
          x j ^ 2 = 8
      rw [galerkinStiffness_posOffDiagBasis]; simp [Fin.sum_univ_four, x]; norm_num
    have hcut_x : (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ i' ∈ Finset.univ.erase i,
        ∑ u ∈ twoBlockPartition i, ∑ v ∈ twoBlockPartition i',
          (-A u v) * (x u - x v) ^ 2 = -25 := by
      change (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ i' ∈ Finset.univ.erase i,
        ∑ u ∈ twoBlockPartition i, ∑ v ∈ twoBlockPartition i',
          (-Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis u v) *
            (x u - x v) ^ 2 = -25
      rw [galerkinStiffness_posOffDiagBasis]
      simp [Fin.sum_univ_two, twoBlockPartition, x]; norm_num
    linarith
  exact ⟨posOffDiagBasis, twoBlockPartition, linearIndependent_of_posDef_galerkin hA_pd,
    fun j ↦ by fin_cases j <;> simp [posOffDiagBasis, legAntideriv_eval_one],
    hA_pd, hrow_nn, isSubdomainPartition_twoBlockPartition, card_twoBlockPartition,
    fun i ↦ posSemidef_neumannModifiedMatrix (isSymm_localStiffness hA_symm _) (hloc_off i),
    hS_pd, ⟨0, 2, by decide, by rw [galerkinStiffness_posOffDiagBasis]; norm_num⟩,
    ⟨x, hfail⟩⟩

end GalerkinCounterexamples

end Papers.arxiv_2606_04864
