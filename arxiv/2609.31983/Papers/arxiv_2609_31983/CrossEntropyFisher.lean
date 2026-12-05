module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix",
   arXiv:2609.31983 (v1), https://arxiv.org/abs/2609.31983. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Cross-Entropy Loss, Fisher Information Matrix, and Gradient Covariance Decomposition

Formalizes Sections 2 and 3.1 of Fangshuo Liao and Anastasios Kyrillidis,
*Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix*
(`arXiv:2609.31983v1`), using `Finset.softmax` / `Finset.logSumExp` and canonical `Matrix` /
`EuclideanSpace` carriers:

- `crossEntropyLoss` and its partial derivatives with respect to logits;
- `hessianGaussNewtonTerm`, `hessianResidualTerm`, `fisherInformationMatrix`,
  `hasDerivAt_empiricalCrossEntropy_coord`, `hessian_eq_gaussNewton_add_residual`: the Hessian
  decomposition `H(θ) = N(θ) + S(θ)` (Eq. 4) and equivalence `N(θ) = F(θ)` with the Fisher
  information matrix for cross-entropy loss (Eq. 5);
- `empiricalFisherMatrix`, `gradCovariance`, `classGradCovariance`, `gradCovarianceTop`,
  `gradCovarianceBulk`: between-class and within-class decomposition of the gradient covariance
  matrix (Eq. 6), uncentered moment identity, and centered class-gradient span equivalence.

## Source correspondence

* `main.tex` (`arXiv:2609.31983v1`), Sections 2–3.1:
  - Section 2 loss -> `crossEntropyLoss`, `crossEntropyLoss_eq_logSumExp_sub`,
    `hasDerivAt_crossEntropyLoss_coord`
  - `\label{eq:hess_decomp}` (Eq. 4) -> `hessianGaussNewtonTerm`, `hessianResidualTerm`,
    `hasDerivAt_empiricalCrossEntropy_coord`, `hessian_eq_gaussNewton_add_residual`
  - `\label{eq:FIM}` (Eq. 5) -> `fisherInformationMatrix`,
    `crossEntropy_second_deriv_eq_fisher_expectation`,
    `hessianGaussNewtonTerm_eq_fisherInformationMatrix`
  - `\label{eq:cov_c_def}` (Eq. 6) & Section 3.1 -> `empiricalFisherMatrix`, `gradCovariance`,
    `gradCovariance_eq_empiricalFisher_sub`, `classGradCovariance`,
    `classGradCovariance_eq_between_add_within`, `gradCovariance_eq_sum_classGradCovariance`,
    `gradCovariance_eq_top_add_bulk`, `sum_classGrad_sub_fullGrad_eq_zero`,
    `sum_classGrad_outer_eq_top_add_fullGrad_outer`, `span_centered_classGrad_eq_init`,
    `range_gradCovarianceTop_eq_span_centered`, `rank_gradCovarianceTop_eq_sub_one`

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_31983

section CrossEntropyDerivatives

variable {C : ℕ}

/-- Multi-class cross-entropy loss `ℓ(z, c) = -log(softmax(z)_c)` on logit vector `z : Fin C → ℝ`
and target class `c : Fin C`. -/
noncomputable def crossEntropyLoss (z : Fin C → ℝ) (c : Fin C) : ℝ :=
  -Real.log (Finset.softmax Finset.univ z c)

/-- Definitional expansion of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def (z : Fin C → ℝ) (c : Fin C) :
    crossEntropyLoss z c = -Real.log (Finset.softmax Finset.univ z c) :=
  rfl

/-- `crossEntropyLoss z c` equals `logSumExp z - z c` whenever `0 < C`. -/
theorem crossEntropyLoss_eq_logSumExp_sub (hC : 0 < C) (z : Fin C → ℝ) (c : Fin C) :
    crossEntropyLoss z c = Finset.logSumExp Finset.univ z - z c := by
  have huniv : (Finset.univ : Finset (Fin C)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hC)
  have hsum_pos : 0 < ∑ j : Fin C, Real.exp (z j) := Finset.sum_exp_pos huniv z
  rw [crossEntropyLoss_def, Finset.softmax_apply,
    Real.log_div (Real.exp_ne_zero _) hsum_pos.ne', Real.log_exp, Finset.logSumExp_def]
  ring

/-- Partial derivative of `softmax` entry `c₁` with respect to logit coordinate `c₂`:
`∂(softmax(z)_{c₁}) / ∂z_{c₂} = p_{c₁} δ_{c₁,c₂} - p_{c₁} p_{c₂}`. -/
theorem hasDerivAt_softmax_coord (hC : 0 < C) (z : Fin C → ℝ) (c₁ c₂ : Fin C) :
    HasDerivAt (fun t : ℝ ↦ Finset.softmax Finset.univ (Function.update z c₂ t) c₁)
      (Finset.softmax Finset.univ z c₁ * ((if c₁ = c₂ then (1 : ℝ) else 0) -
        Finset.softmax Finset.univ z c₂)) (z c₂) := by
  classical
  have huniv : (Finset.univ : Finset (Fin C)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hC)
  have hupd_self : Function.update z c₂ (z c₂) = z := Function.update_eq_self c₂ z
  let S : ℝ := ∑ j : Fin C, Real.exp (z j)
  have hS_pos : 0 < S := Finset.sum_exp_pos huniv z
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (Function.update z c₂ t c₁))
      ((if c₁ = c₂ then (1 : ℝ) else 0) * Real.exp (z c₁)) (z c₂) := by
    by_cases h : c₁ = c₂
    · subst h
      simpa using Real.hasDerivAt_exp (z c₁)
    · have hfn : (fun t : ℝ ↦ Real.exp (Function.update z c₂ t c₁)) =
          fun _ ↦ Real.exp (z c₁) := by
        ext t; simp [Function.update_of_ne h]
      rw [hfn]
      simpa [h] using hasDerivAt_const (z c₂) (Real.exp (z c₁))
  have hden_eq : (fun t : ℝ ↦ ∑ j : Fin C, Real.exp (Function.update z c₂ t j)) =
      fun t : ℝ ↦ (S - Real.exp (z c₂)) + Real.exp t := by
    ext t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₂), Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase c₂, Real.exp (Function.update z c₂ t j) =
        ∑ j ∈ Finset.univ.erase c₂, Real.exp (z j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hS_split : S = Real.exp (z c₂) + ∑ j ∈ Finset.univ.erase c₂, Real.exp (z j) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₂)).symm
    rw [hrest, hS_split]
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin C, Real.exp (Function.update z c₂ t j))
      (Real.exp (z c₂)) (z c₂) := by
    rw [hden_eq]
    simpa using (Real.hasDerivAt_exp (z c₂)).const_add (S - Real.exp (z c₂))
  have hdiv := hnum.div hden (by simpa [hupd_self] using hS_ne)
  refine hdiv.congr_deriv ?_
  rw [hupd_self]
  simp only [Finset.softmax_apply]
  change ((if c₁ = c₂ then (1 : ℝ) else 0) * Real.exp (z c₁) * S -
      Real.exp (z c₁) * Real.exp (z c₂)) / S ^ 2 =
    Real.exp (z c₁) / S * ((if c₁ = c₂ then (1 : ℝ) else 0) - Real.exp (z c₂) / S)
  field_simp [hS_ne]

/-- Partial derivative of `crossEntropyLoss z y` with respect to logit coordinate `c`:
`∂ℓ(z, y) / ∂z_c = softmax(z)_c - δ_{c, y}`. -/
theorem hasDerivAt_crossEntropyLoss_coord (hC : 0 < C) (z : Fin C → ℝ) (y c : Fin C) :
    HasDerivAt (fun t : ℝ ↦ crossEntropyLoss (Function.update z c t) y)
      (Finset.softmax Finset.univ z c - if c = y then (1 : ℝ) else 0) (z c) := by
  classical
  have huniv : (Finset.univ : Finset (Fin C)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hC)
  have hupd_self : Function.update z c (z c) = z := Function.update_eq_self c z
  have hp_pos : 0 < Finset.softmax Finset.univ z y := Finset.softmax_pos huniv z y
  have hsm := hasDerivAt_softmax_coord hC z y c
  have hlog_base : HasDerivAt Real.log
      (Finset.softmax Finset.univ (Function.update z c (z c)) y)⁻¹
      (Finset.softmax Finset.univ (Function.update z c (z c)) y) := by
    rw [hupd_self]
    exact Real.hasDerivAt_log hp_pos.ne'
  have hneg := (hlog_base.comp (z c) hsm).neg
  refine hneg.congr_deriv ?_
  rw [hupd_self]
  have hdelta : (if y = c then (1 : ℝ) else 0) = if c = y then (1 : ℝ) else 0 := by
    by_cases h : c = y
    · subst h; rfl
    · have h' : y ≠ c := Ne.symm h
      simp [h, h']
  rw [hdelta]
  field_simp [hp_pos.ne']
  ring

/-- **Equation (5) (`eq:FIM`) core identity**: For cross-entropy loss with softmax probabilities
`p = softmax(z)`, the second logit derivative `p_{c₁} δ_{c₁,c₂} - p_{c₁} p_{c₂}` equals the
Fisher information expectation `∑_c p_c (δ_{c₁,c} - p_{c₁})(δ_{c₂,c} - p_{c₂})`. -/
theorem crossEntropy_second_deriv_eq_fisher_expectation (hC : 0 < C) (z : Fin C → ℝ)
    (c₁ c₂ : Fin C) :
    let p := Finset.softmax Finset.univ z
    p c₁ * ((if c₁ = c₂ then (1 : ℝ) else 0) - p c₂) =
      ∑ c : Fin C, p c *
        ((if c₁ = c then (1 : ℝ) else 0) - p c₁) *
        ((if c₂ = c then (1 : ℝ) else 0) - p c₂) := by
  classical
  intro p
  have huniv : (Finset.univ : Finset (Fin C)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hC)
  have hsum_p : ∑ c : Fin C, p c = 1 := Finset.sum_softmax huniv z
  have hexpand : ∀ c : Fin C,
      p c * ((if c₁ = c then (1 : ℝ) else 0) - p c₁) *
        ((if c₂ = c then (1 : ℝ) else 0) - p c₂) =
      (if c₁ = c then (if c₂ = c then p c else 0) else 0) -
        (if c₁ = c then p c else 0) * p c₂ -
        p c₁ * (if c₂ = c then p c else 0) +
        p c₁ * p c₂ * p c := by
    intro c
    by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c <;> simp [h1, h2] <;> ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hsum_p]
  have hs1 : ∑ c : Fin C, (if c₁ = c then p c else 0) = p c₁ := by simp
  have hs2 : ∑ c : Fin C, (if c₂ = c then p c else 0) = p c₂ := by simp
  have hs12 : ∑ c : Fin C, (if c₁ = c then (if c₂ = c then p c else 0) else 0) =
      if c₁ = c₂ then p c₁ else 0 := by
    by_cases h12 : c₁ = c₂
    · subst h12; simp
    · have : ∀ c : Fin C, (if c₁ = c then (if c₂ = c then p c else 0) else 0) = 0 := by
        intro c; by_cases h1 : c₁ = c
        · subst h1; simp [Ne.symm h12]
        · simp [h1]
      simp [h12, this]
  rw [hs12, hs1, hs2]
  by_cases h12 : c₁ = c₂
  · simp [h12]; ring
  · simp [h12]

end CrossEntropyDerivatives

section HessianAndFisherDecomposition

variable {p C n : ℕ}

/-- Rank-one outer product `u * vᵀ` of two vectors `u, v : Fin p → ℝ`. -/
def vecOuter (u v : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ u i * v j

/-- Entrywise evaluation of `vecOuter`. -/
@[simp] theorem vecOuter_apply (u v : Fin p → ℝ) (i j : Fin p) :
    vecOuter u v i j = u i * v j :=
  rfl

/-- Transpose of `vecOuter u v` is `vecOuter v u`. -/
@[simp] theorem vecOuter_transpose (u v : Fin p → ℝ) :
    (vecOuter u v)ᵀ = vecOuter v u := by
  ext i j; simp [vecOuter, mul_comm]

/-- Symmetric outer product `u * uᵀ` is positive semidefinite. -/
theorem posSemidef_vecOuter_self (u : Fin p → ℝ) :
    (vecOuter u u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [vecOuter, mul_comm], fun x ↦ ?_⟩
  have hsum : star x ⬝ᵥ (vecOuter u u *ᵥ x) = (∑ i : Fin p, u i * x i) ^ 2 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, vecOuter_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact sq_nonneg _

private theorem posSemidef_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) :
    (c • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
    exact congrArg (c * ·) (by simpa using hM.1.apply i j), fun x ↦ ?_⟩
  simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_nonneg hc (hM.2 x)

/-- Quadratic form of `vecOuter u u` at vector `q` equals `(∑ i, q i * u i)^2`. -/
theorem dotProduct_vecOuter_self_mulVec (q u : Fin p → ℝ) :
    q ⬝ᵥ (vecOuter u u *ᵥ q) = (∑ i : Fin p, q i * u i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, vecOuter_apply, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Equation (4) (`eq:hess_decomp`) Gauss–Newton term**:
`N(θ) := n⁻¹ ∑_i ∑_{c₁, c₂} (∂²ℓ_i / ∂f_{c₁} ∂f_{c₂}) ∇f_{i,c₁} ∇f_{i,c₂}ᵀ`. -/
noncomputable def hessianGaussNewtonTerm
    (d2Loss : Fin n → Fin C → Fin C → ℝ)
    (gradLogit : Fin n → Fin C → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ c₁ : Fin C, ∑ c₂ : Fin C,
    d2Loss i c₁ c₂ • vecOuter (gradLogit i c₁) (gradLogit i c₂)

/-- **Equation (4) (`eq:hess_decomp`) second-order logit residual term**:
`S(θ) := n⁻¹ ∑_i ∑_c (∂ℓ_i / ∂f_c) ∇²f_{i,c}`. -/
noncomputable def hessianResidualTerm
    (d1Loss : Fin n → Fin C → ℝ)
    (hessLogit : Fin n → Fin C → Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ c : Fin C,
    d1Loss i c • hessLogit i c

/-- **Equation (5) (`eq:FIM`) Fisher Information Matrix**:
`F(θ) := n⁻¹ ∑_i ∑_c p_{i,c} g_{i,c} g_{i,c}ᵀ`, where
`g_{i,c} = -∇_θ log p_θ(c | x_i) = ∑_{c'} (p_{i,c'} - δ_{c',c}) ∇_θ f(θ, x_i)_{c'}`. -/
noncomputable def fisherInformationMatrix
    (logits : Fin n → Fin C → ℝ)
    (gradLogit : Fin n → Fin C → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ c : Fin C,
    let p_i := Finset.softmax Finset.univ (logits i)
    let g_ic : Fin p → ℝ := fun k ↦
      ∑ c' : Fin C, (p_i c' - if c' = c then (1 : ℝ) else 0) * gradLogit i c' k
    p_i c • vecOuter g_ic g_ic

/-- **Equation (5) (`eq:FIM`) equivalence**: For cross-entropy loss, the Gauss–Newton matrix
`N(θ)` in Equation (4) is identically equal to the Fisher information matrix `F(θ)`. -/
theorem hessianGaussNewtonTerm_eq_fisherInformationMatrix (hC : 0 < C)
    (logits : Fin n → Fin C → ℝ)
    (gradLogit : Fin n → Fin C → Fin p → ℝ) :
    hessianGaussNewtonTerm
        (fun i c₁ c₂ ↦
          let p_i := Finset.softmax Finset.univ (logits i)
          p_i c₁ * ((if c₁ = c₂ then (1 : ℝ) else 0) - p_i c₂))
        gradLogit =
      fisherInformationMatrix logits gradLogit := by
  classical
  ext a b
  simp only [hessianGaussNewtonTerm, fisherInformationMatrix, Matrix.smul_apply,
    Matrix.sum_apply, vecOuter_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set p_i := Finset.softmax Finset.univ (logits i)
  have h1 : ∑ c₁ : Fin C, ∑ c₂ : Fin C,
      p_i c₁ * ((if c₁ = c₂ then (1 : ℝ) else 0) - p_i c₂) *
        (gradLogit i c₁ a * gradLogit i c₂ b) =
      ∑ c₁ : Fin C, ∑ c₂ : Fin C,
        (∑ c : Fin C, p_i c *
          ((if c₁ = c then (1 : ℝ) else 0) - p_i c₁) *
          ((if c₂ = c then (1 : ℝ) else 0) - p_i c₂)) *
          (gradLogit i c₁ a * gradLogit i c₂ b) := by
    refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [crossEntropy_second_deriv_eq_fisher_expectation hC (logits i) c₁ c₂]
  rw [h1]
  simp_rw [Finset.sum_mul]
  conv_lhs =>
    arg 2; ext c₁
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ by ring

/-- Fisher information matrix `F(θ)` is positive semidefinite for cross-entropy loss. -/
theorem posSemidef_fisherInformationMatrix
    (logits : Fin n → Fin C → ℝ)
    (gradLogit : Fin n → Fin C → Fin p → ℝ) :
    (fisherInformationMatrix logits gradLogit).PosSemidef := by
  rw [fisherInformationMatrix]
  refine posSemidef_smul (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_)
  refine Matrix.posSemidef_sum Finset.univ fun c _ ↦ ?_
  exact posSemidef_smul (Finset.softmax_nonneg Finset.univ (logits i) c)
    (posSemidef_vecOuter_self _)

private theorem hasDerivAt_pi_fin {ι : Type*} {g : ℝ → ι → ℝ} {dg : ι → ℝ} {t₀ : ℝ}
    (hg : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ g t i) (dg i) t₀) :
    HasDerivAt g dg t₀ := by
  have hf : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ dg) t₀ := by
    refine hasFDerivAt_pi'.mpr fun i ↦ ?_
    have hi := (hg i).hasFDerivAt
    have hclm : ContinuousLinearMap.proj i ∘SL ContinuousLinearMap.toSpanSingleton ℝ dg =
        ContinuousLinearMap.toSpanSingleton ℝ (dg i) := by
      ext; simp
    rwa [hclm]
  simpa using hf.hasDerivAt

private theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {A : ι → ℝ → ℝ} {A' : ι → ℝ}
    {t₀ : ℝ} (h : ∀ i ∈ s, HasDerivAt (A i) (A' i) t₀) :
    HasDerivAt (fun t : ℝ ↦ ∑ i ∈ s, A i t) (∑ i ∈ s, A' i) t₀ := by
  have h1 : HasDerivAt (∑ i ∈ s, A i) (∑ i ∈ s, A' i) t₀ := HasDerivAt.sum h
  have hfn : (∑ i ∈ s, A i) = fun t : ℝ ↦ ∑ i ∈ s, A i t := by
    ext t; simp
  rwa [hfn] at h1

/-- Multivariable chain rule along coordinate updates on `Fin C → ℝ`: if `Φ : (Fin C → ℝ) → ℝ` is
differentiable at `f θ` with partial derivatives `dΦ : Fin C → ℝ`, and
`f : (Fin p → ℝ) → Fin C → ℝ` has coordinate partial derivatives `df : Fin C → ℝ` along
`t ↦ Function.update θ a t` at `θ a`, then `t ↦ Φ (f (Function.update θ a t))` has derivative
`∑ c : Fin C, dΦ c * df c` at `θ a`. -/
theorem hasDerivAt_comp_update_fin {Φ : (Fin C → ℝ) → ℝ} {dΦ : Fin C → ℝ}
    {f : (Fin p → ℝ) → Fin C → ℝ} {df : Fin C → ℝ} {θ : Fin p → ℝ} {a : Fin p}
    (hΦ : DifferentiableAt ℝ Φ (f θ))
    (hdΦ : ∀ c : Fin C, HasDerivAt (fun s : ℝ ↦ Φ (Function.update (f θ) c s)) (dΦ c) (f θ c))
    (hf : ∀ c : Fin C, HasDerivAt (fun t : ℝ ↦ f (Function.update θ a t) c) (df c) (θ a)) :
    HasDerivAt (fun t : ℝ ↦ Φ (f (Function.update θ a t))) (∑ c : Fin C, dΦ c * df c) (θ a) := by
  classical
  have hL : HasFDerivAt Φ (fderiv ℝ Φ (f θ)) (f θ) := hΦ.hasFDerivAt
  have hbasis : ∀ c : Fin C, fderiv ℝ Φ (f θ) (Pi.single c (1 : ℝ)) = dΦ c := by
    intro c
    have hγ : HasDerivAt (fun s : ℝ ↦ Function.update (f θ) c s)
        (Pi.single c (1 : ℝ)) (f θ c) := by
      refine hasDerivAt_pi_fin fun j ↦ ?_
      by_cases hj : j = c
      · subst hj
        have hfn : (fun s : ℝ ↦ Function.update (f θ) j s j) = fun s ↦ s := by
          ext s; simp
        rw [hfn]
        exact (hasDerivAt_id (f θ j)).congr_deriv (by simp)
      · have hfn : (fun s : ℝ ↦ Function.update (f θ) c s j) = fun _ ↦ f θ j := by
          ext s; simp [Function.update_of_ne hj]
        rw [hfn]
        simpa [Pi.single_apply, hj] using hasDerivAt_const (f θ c) (f θ j)
    have hL_c : HasFDerivAt Φ (fderiv ℝ Φ (f θ)) (Function.update (f θ) c (f θ c)) := by
      rwa [Function.update_eq_self]
    have hcomp_c : HasDerivAt (fun s : ℝ ↦ Φ (Function.update (f θ) c s))
        (fderiv ℝ Φ (f θ) (Pi.single c (1 : ℝ))) (f θ c) :=
      hL_c.comp_hasDerivAt (f θ c) hγ
    exact hcomp_c.unique (hdΦ c)
  have hg : HasDerivAt (fun t : ℝ ↦ f (Function.update θ a t)) df (θ a) :=
    hasDerivAt_pi_fin hf
  have hL_a : HasFDerivAt Φ (fderiv ℝ Φ (f θ)) (f (Function.update θ a (θ a))) := by
    rwa [Function.update_eq_self]
  have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (f (Function.update θ a t)))
      (fderiv ℝ Φ (f θ) df) (θ a) :=
    hL_a.comp_hasDerivAt (θ a) hg
  refine hcomp.congr_deriv ?_
  have hdf_sum : df = ∑ c : Fin C, df c • Pi.single c (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdf_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, smul_eq_mul, hbasis c, mul_comm]

private theorem differentiableAt_softmax (hC : 0 < C) (z : Fin C → ℝ) (c : Fin C) :
    DifferentiableAt ℝ (fun w : Fin C → ℝ ↦ Finset.softmax Finset.univ w c) z := by
  have huniv : (Finset.univ : Finset (Fin C)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hC)
  have hsum_pos : 0 < ∑ j : Fin C, Real.exp (z j) := Finset.sum_exp_pos huniv z
  have hnum : DifferentiableAt ℝ (fun w : Fin C → ℝ ↦ Real.exp (w c)) z :=
    ((differentiable_apply c).differentiableAt).exp
  have hden : DifferentiableAt ℝ (fun w : Fin C → ℝ ↦ ∑ j : Fin C, Real.exp (w j)) z := by
    have h1 : DifferentiableAt ℝ (∑ j : Fin C, fun w : Fin C → ℝ ↦ Real.exp (w j)) z :=
      DifferentiableAt.sum fun j _ ↦ ((differentiable_apply j).differentiableAt).exp
    have hfn : (∑ j : Fin C, fun w : Fin C → ℝ ↦ Real.exp (w j)) =
        fun w : Fin C → ℝ ↦ ∑ j : Fin C, Real.exp (w j) := by
      ext w; simp
    rwa [hfn] at h1
  have hfn : (fun w : Fin C → ℝ ↦ Finset.softmax Finset.univ w c) =
      (fun w : Fin C → ℝ ↦ Real.exp (w c)) *
        (fun w : Fin C → ℝ ↦ ∑ j : Fin C, Real.exp (w j))⁻¹ := by
    ext w; simp [Finset.softmax_apply, div_eq_mul_inv]
  rw [hfn]
  exact hnum.mul (hden.inv hsum_pos.ne')

private theorem differentiableAt_crossEntropyLoss (hC : 0 < C) (z : Fin C → ℝ) (c : Fin C) :
    DifferentiableAt ℝ (fun w : Fin C → ℝ ↦ crossEntropyLoss w c) z := by
  have huniv : (Finset.univ : Finset (Fin C)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hC)
  have hp_pos : 0 < Finset.softmax Finset.univ z c := Finset.softmax_pos huniv z c
  exact ((differentiableAt_softmax hC z c).log hp_pos.ne').neg

/-- **Equation (4) (`eq:hess_decomp`) first-order chain rule**: for an empirical cross-entropy
objective `L(θ') = n⁻¹ ∑_i ℓ(f(θ', x_i), y_i)` with `0 < C` and logit partial derivatives
`∂f_{i,c}(θ') / ∂θ'_a = gradLogitFn i c θ' a`, the coordinate partial derivative `∂L(θ') / ∂θ'_a`
equals `n⁻¹ ∑_i ∑_c (softmax(f(θ', x_i))_c - δ_{c, y_i}) (∂f_{i,c}(θ') / ∂θ'_a)`. -/
theorem hasDerivAt_empiricalCrossEntropy_coord (hC : 0 < C) (y : Fin n → Fin C)
    (f : Fin n → (Fin p → ℝ) → Fin C → ℝ)
    (gradLogitFn : Fin n → Fin C → (Fin p → ℝ) → Fin p → ℝ)
    (hf : ∀ i : Fin n, ∀ c : Fin C, ∀ θ' : Fin p → ℝ, ∀ a : Fin p,
      HasDerivAt (fun t : ℝ ↦ f i (Function.update θ' a t) c) (gradLogitFn i c θ' a) (θ' a))
    (θ' : Fin p → ℝ) (a : Fin p) :
    HasDerivAt
      (fun t : ℝ ↦
        ((n : ℝ)⁻¹) * ∑ i : Fin n, crossEntropyLoss (f i (Function.update θ' a t)) (y i))
      (((n : ℝ)⁻¹) * ∑ i : Fin n, ∑ c : Fin C,
        (Finset.softmax Finset.univ (f i θ') c - if c = y i then (1 : ℝ) else 0) *
          gradLogitFn i c θ' a)
      (θ' a) := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n, crossEntropyLoss (f i (Function.update θ' a t)) (y i))
      (∑ i : Fin n, ∑ c : Fin C,
        (Finset.softmax Finset.univ (f i θ') c - if c = y i then (1 : ℝ) else 0) *
          gradLogitFn i c θ' a)
      (θ' a) := by
    refine hasDerivAt_finset_sum Finset.univ fun i _ ↦ ?_
    exact hasDerivAt_comp_update_fin
      (differentiableAt_crossEntropyLoss hC (f i θ') (y i))
      (fun c ↦ hasDerivAt_crossEntropyLoss_coord hC (f i θ') (y i) c)
      (fun c ↦ hf i c θ' a)
  exact hsum.const_mul ((n : ℝ)⁻¹)

/-- **Equation (4) (`eq:hess_decomp`)**: For twice-differentiable logit maps `f(θ, x_i)` with
first coordinate partials `gradLogitFn` and second coordinate partials `hessLogitFn`, the
`(a, b)` Hessian entry `∂²L(θ) / ∂θ_b ∂θ_a` of the empirical cross-entropy objective decomposes
into the Gauss–Newton matrix plus the second-order logit residual matrix:
`H(θ) = N(θ) + S(θ)`. -/
theorem hessian_eq_gaussNewton_add_residual (hC : 0 < C) (y : Fin n → Fin C)
    (f : Fin n → (Fin p → ℝ) → Fin C → ℝ)
    (gradLogitFn : Fin n → Fin C → (Fin p → ℝ) → Fin p → ℝ)
    (hessLogitFn : Fin n → Fin C → (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ)
    (θ : Fin p → ℝ)
    (hf : ∀ i : Fin n, ∀ c : Fin C, ∀ b : Fin p,
      HasDerivAt (fun t : ℝ ↦ f i (Function.update θ b t) c) (gradLogitFn i c θ b) (θ b))
    (hhess : ∀ i : Fin n, ∀ c : Fin C, ∀ b a : Fin p,
      HasDerivAt (fun t : ℝ ↦ gradLogitFn i c (Function.update θ b t) a)
        (hessLogitFn i c θ a b) (θ b))
    (a b : Fin p) :
    let d1Loss : Fin n → Fin C → ℝ := fun i c ↦
      Finset.softmax Finset.univ (f i θ) c - if c = y i then (1 : ℝ) else 0
    let d2Loss : Fin n → Fin C → Fin C → ℝ := fun i c₁ c₂ ↦
      let p_i := Finset.softmax Finset.univ (f i θ)
      p_i c₁ * ((if c₁ = c₂ then (1 : ℝ) else 0) - p_i c₂)
    HasDerivAt
      (fun t : ℝ ↦
        let θ' := Function.update θ b t
        ((n : ℝ)⁻¹) * ∑ i : Fin n, ∑ c : Fin C,
          (Finset.softmax Finset.univ (f i θ') c - if c = y i then (1 : ℝ) else 0) *
            gradLogitFn i c θ' a)
      ((hessianGaussNewtonTerm d2Loss (fun i c ↦ gradLogitFn i c θ) +
        hessianResidualTerm d1Loss (fun i c ↦ hessLogitFn i c θ)) a b)
      (θ b) := by
  intro d1Loss d2Loss
  have hterm : ∀ i : Fin n, ∀ c : Fin C,
      HasDerivAt
        (fun t : ℝ ↦
          (Finset.softmax Finset.univ (f i (Function.update θ b t)) c -
            if c = y i then (1 : ℝ) else 0) *
            gradLogitFn i c (Function.update θ b t) a)
        ((∑ c₂ : Fin C, d2Loss i c c₂ * gradLogitFn i c₂ θ b) * gradLogitFn i c θ a +
          d1Loss i c * hessLogitFn i c θ a b)
        (θ b) := by
    intro i c
    have h1 : HasDerivAt
        (fun t : ℝ ↦
          Finset.softmax Finset.univ (f i (Function.update θ b t)) c -
            if c = y i then (1 : ℝ) else 0)
        (∑ c₂ : Fin C, d2Loss i c c₂ * gradLogitFn i c₂ θ b)
        (θ b) :=
      hasDerivAt_comp_update_fin
        ((differentiableAt_softmax hC (f i θ) c).sub_const _)
        (fun c₂ ↦ (hasDerivAt_softmax_coord hC (f i θ) c c₂).sub_const _)
        (fun c₂ ↦ hf i c₂ b)
    have hmul := h1.mul (hhess i c b a)
    have hfn : ((fun t : ℝ ↦
        Finset.softmax Finset.univ (f i (Function.update θ b t)) c -
          if c = y i then (1 : ℝ) else 0) *
        (fun t : ℝ ↦ gradLogitFn i c (Function.update θ b t) a)) =
      fun t : ℝ ↦
        (Finset.softmax Finset.univ (f i (Function.update θ b t)) c -
          if c = y i then (1 : ℝ) else 0) *
          gradLogitFn i c (Function.update θ b t) a := rfl
    rw [hfn, Function.update_eq_self] at hmul
    exact hmul
  have hsum : HasDerivAt
      (fun t : ℝ ↦
        ((n : ℝ)⁻¹) * ∑ i : Fin n, ∑ c : Fin C,
          (Finset.softmax Finset.univ (f i (Function.update θ b t)) c -
            if c = y i then (1 : ℝ) else 0) *
            gradLogitFn i c (Function.update θ b t) a)
      (((n : ℝ)⁻¹) * ∑ i : Fin n, ∑ c : Fin C,
        ((∑ c₂ : Fin C, d2Loss i c c₂ * gradLogitFn i c₂ θ b) * gradLogitFn i c θ a +
          d1Loss i c * hessLogitFn i c θ a b))
      (θ b) :=
    (hasDerivAt_finset_sum Finset.univ fun i _ ↦
      hasDerivAt_finset_sum Finset.univ fun c _ ↦ hterm i c).const_mul ((n : ℝ)⁻¹)
  refine hsum.congr_deriv ?_
  simp only [hessianGaussNewtonTerm, hessianResidualTerm, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, vecOuter_apply, smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun c₂ _ ↦ by ring

end HessianAndFisherDecomposition

section GradientCovarianceDecomposition

variable {p C n : ℕ}

/-- Indices of training samples belonging to class `c : Fin C`. -/
def classIndices (y : Fin n → Fin C) (c : Fin C) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ y i = c)

/-- Membership in `classIndices y c` holds iff `y i = c`. -/
@[simp] theorem mem_classIndices {y : Fin n → Fin C} {c : Fin C} {i : Fin n} :
    i ∈ classIndices y c ↔ y i = c := by
  simp [classIndices]

/-- Number of samples `n_c = |I_c|` in class `c`. -/
def classCount (y : Fin n → Fin C) (c : Fin C) : ℕ :=
  (classIndices y c).card

/-- Definitional expansion of `classCount`. -/
theorem classCount_def (y : Fin n → Fin C) (c : Fin C) :
    classCount y c = (classIndices y c).card :=
  rfl

private theorem biUnion_classIndices_eq_univ (y : Fin n → Fin C) :
    (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion (classIndices y) := by
  ext i; simp

private theorem pairwiseDisjoint_classIndices (y : Fin n → Fin C) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin C)) (classIndices y) := by
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro i hi₁ hi₂
  exact hne ((mem_classIndices.mp hi₁).symm.trans (mem_classIndices.mp hi₂))

/-- The class index sets `{I_c}_{c ∈ Fin C}` partition `Finset.univ`. -/
theorem sum_classCount_eq (y : Fin n → Fin C) :
    ∑ c : Fin C, classCount y c = n := by
  classical
  have hcard := congrArg Finset.card (biUnion_classIndices_eq_univ y)
  rw [Finset.card_univ, Fintype.card_fin,
    Finset.card_biUnion (pairwiseDisjoint_classIndices y)] at hcard
  exact hcard.symm

/-- Full-dataset average gradient `g = n⁻¹ ∑_i ĝ_i`. -/
noncomputable def fullGradient (grad : Fin n → Fin p → ℝ) : Fin p → ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, grad i

/-- Definitional expansion of `fullGradient`. -/
theorem fullGradient_def (grad : Fin n → Fin p → ℝ) :
    fullGradient grad = ((n : ℝ)⁻¹) • ∑ i : Fin n, grad i :=
  rfl

/-- Class-aggregated gradient `g_c = n_c⁻¹ ∑_{i ∈ I_c} ĝ_i`. -/
noncomputable def classGradient (y : Fin n → Fin C) (grad : Fin n → Fin p → ℝ)
    (c : Fin C) : Fin p → ℝ :=
  ((classCount y c : ℝ)⁻¹) • ∑ i ∈ classIndices y c, grad i

/-- Definitional expansion of `classGradient`. -/
theorem classGradient_def (y : Fin n → Fin C) (grad : Fin n → Fin p → ℝ) (c : Fin C) :
    classGradient y grad c = ((classCount y c : ℝ)⁻¹) • ∑ i ∈ classIndices y c, grad i :=
  rfl

/-- Full gradient equals the sample-proportion-weighted average of class gradients:
`g = ∑_c (n_c / n) g_c` whenever every class has `0 < n_c`. -/
theorem fullGradient_eq_sum_classGradient (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (hnc : ∀ c : Fin C, 0 < classCount y c) :
    fullGradient grad =
      ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) • classGradient y grad c := by
  classical
  ext k
  simp only [fullGradient, classGradient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hpart : ∑ i : Fin n, grad i k =
      ∑ c : Fin C, ∑ i ∈ classIndices y c, grad i k := by
    conv_lhs => rw [biUnion_classIndices_eq_univ y]
    exact Finset.sum_biUnion (pairwiseDisjoint_classIndices y)
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc_ne : (classCount y c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hnc c).ne'
  field_simp [hc_ne]

/-- Empirical Fisher information matrix `F̃ = n⁻¹ ∑_i ĝ_i ĝ_iᵀ`. -/
noncomputable def empiricalFisherMatrix (grad : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, vecOuter (grad i) (grad i)

/-- Gradient covariance matrix `Σ = n⁻¹ ∑_i (ĝ_i - g)(ĝ_i - g)ᵀ`. -/
noncomputable def gradCovariance (grad : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let g := fullGradient grad
  ((n : ℝ)⁻¹) • ∑ i : Fin n, vecOuter (grad i - g) (grad i - g)

/-- Definitional expansion of `gradCovariance`. -/
theorem gradCovariance_def (grad : Fin n → Fin p → ℝ) :
    gradCovariance grad =
      ((n : ℝ)⁻¹) • ∑ i : Fin n,
        vecOuter (grad i - fullGradient grad) (grad i - fullGradient grad) :=
  rfl

/-- Identity `Σ = F̃ - g gᵀ` (Section 3, line 118). -/
theorem gradCovariance_eq_empiricalFisher_sub (hn : 0 < n) (grad : Fin n → Fin p → ℝ) :
    gradCovariance grad =
      empiricalFisherMatrix grad - vecOuter (fullGradient grad) (fullGradient grad) := by
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set g := fullGradient grad
  ext a b
  simp only [gradCovariance, empiricalFisherMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, vecOuter_apply, Pi.sub_apply, smul_eq_mul]
  have hexp : ∀ i : Fin n,
      (grad i a - g a) * (grad i b - g b) =
        grad i a * grad i b - grad i a * g b - g a * grad i b + g a * g b := fun i ↦ by ring
  simp only [g, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hga : ∑ i : Fin n, grad i a = (n : ℝ) * g a := by
    simp only [g, fullGradient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hnne]
  have hgb : ∑ i : Fin n, grad i b = (n : ℝ) * g b := by
    simp only [g, fullGradient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hnne]
  rw [hga, hgb]
  field_simp [hnne]
  ring

/-- Class-specific gradient covariance matrix
`Σ_c = n_c⁻¹ ∑_{i ∈ I_c} (ĝ_i - g)(ĝ_i - g)ᵀ` (Equation 6, line 128). -/
noncomputable def classGradCovariance (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (c : Fin C) : Matrix (Fin p) (Fin p) ℝ :=
  let g := fullGradient grad
  ((classCount y c : ℝ)⁻¹) • ∑ i ∈ classIndices y c, vecOuter (grad i - g) (grad i - g)

/-- Definitional expansion of `classGradCovariance`. -/
theorem classGradCovariance_def (y : Fin n → Fin C) (grad : Fin n → Fin p → ℝ) (c : Fin C) :
    classGradCovariance y grad c =
      ((classCount y c : ℝ)⁻¹) • ∑ i ∈ classIndices y c,
        vecOuter (grad i - fullGradient grad) (grad i - fullGradient grad) :=
  rfl

/-- Between-class gradient covariance matrix
`Σ_top = ∑_c (n_c / n) (g_c - g)(g_c - g)ᵀ` (line 135). -/
noncomputable def gradCovarianceTop (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let g := fullGradient grad
  ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) •
    vecOuter (classGradient y grad c - g) (classGradient y grad c - g)

/-- Definitional expansion of `gradCovarianceTop`. -/
theorem gradCovarianceTop_def (y : Fin n → Fin C) (grad : Fin n → Fin p → ℝ) :
    gradCovarianceTop y grad =
      ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) •
        vecOuter (classGradient y grad c - fullGradient grad)
          (classGradient y grad c - fullGradient grad) :=
  rfl

/-- Within-class gradient covariance matrix
`Σ_bulk = n⁻¹ ∑_c ∑_{i ∈ I_c} (ĝ_i - g_c)(ĝ_i - g_c)ᵀ` (line 136). -/
noncomputable def gradCovarianceBulk (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ)⁻¹) • ∑ c : Fin C, ∑ i ∈ classIndices y c,
    vecOuter (grad i - classGradient y grad c) (grad i - classGradient y grad c)

/-- Definitional expansion of `gradCovarianceBulk`. -/
theorem gradCovarianceBulk_def (y : Fin n → Fin C) (grad : Fin n → Fin p → ℝ) :
    gradCovarianceBulk y grad =
      ((n : ℝ)⁻¹) • ∑ c : Fin C, ∑ i ∈ classIndices y c,
        vecOuter (grad i - classGradient y grad c) (grad i - classGradient y grad c) :=
  rfl

/-- **Equation (6) (`eq:cov_c_def`)**: Orthogonal variance decomposition of `Σ_c`:
`Σ_c = (g_c - g)(g_c - g)ᵀ + n_c⁻¹ ∑_{i ∈ I_c} (ĝ_i - g_c)(ĝ_i - g_c)ᵀ`. -/
theorem classGradCovariance_eq_between_add_within (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) {c : Fin C} (hnc : 0 < classCount y c) :
    classGradCovariance y grad c =
      vecOuter (classGradient y grad c - fullGradient grad)
        (classGradient y grad c - fullGradient grad) +
      ((classCount y c : ℝ)⁻¹) • ∑ i ∈ classIndices y c,
        vecOuter (grad i - classGradient y grad c) (grad i - classGradient y grad c) := by
  have hcne : (classCount y c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc.ne'
  set g := fullGradient grad
  set gc := classGradient y grad c
  ext a b
  simp only [classGradCovariance, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    vecOuter_apply, Pi.sub_apply, smul_eq_mul]
  have hsplit : ∀ i ∈ classIndices y c,
      (grad i a - g a) * (grad i b - g b) =
        (gc a - g a) * (gc b - g b) +
        (gc a - g a) * (grad i b - gc b) +
        (grad i a - gc a) * (gc b - g b) +
        (grad i a - gc a) * (grad i b - gc b) := fun i _ ↦ by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hza : ∑ i ∈ classIndices y c, (grad i a - gc a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← classCount_def]
    simp only [gc, classGradient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hcne]
    ring
  have hzb : ∑ i ∈ classIndices y c, (grad i b - gc b) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← classCount_def]
    simp only [gc, classGradient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hcne]
    ring
  rw [hza, hzb]
  change ((classCount y c : ℝ)⁻¹) *
    ((classCount y c : ℝ) * ((gc a - g a) * (gc b - g b)) + _ + _ + _) = _
  field_simp [hcne]
  ring

/-- `Σ = ∑_c (n_c / n) Σ_c` (Section 3.1, line 134). -/
theorem gradCovariance_eq_sum_classGradCovariance (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (hnc : ∀ c : Fin C, 0 < classCount y c) :
    gradCovariance grad =
      ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) • classGradCovariance y grad c := by
  classical
  ext a b
  simp only [gradCovariance, classGradCovariance, Matrix.smul_apply, Matrix.sum_apply,
    vecOuter_apply, smul_eq_mul]
  have hpart : ∑ i : Fin n, (grad i - fullGradient grad) a * (grad i - fullGradient grad) b =
      ∑ c : Fin C, ∑ i ∈ classIndices y c,
        (grad i - fullGradient grad) a * (grad i - fullGradient grad) b := by
    conv_lhs => rw [biUnion_classIndices_eq_univ y]
    exact Finset.sum_biUnion (pairwiseDisjoint_classIndices y)
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcne : (classCount y c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hnc c).ne'
  field_simp [hcne]

/-- **Between-class / within-class decomposition (line 134)**: `Σ = Σ_top + Σ_bulk`. -/
theorem gradCovariance_eq_top_add_bulk (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (hnc : ∀ c : Fin C, 0 < classCount y c) :
    gradCovariance grad = gradCovarianceTop y grad + gradCovarianceBulk y grad := by
  rw [gradCovariance_eq_sum_classGradCovariance y grad hnc]
  have hterm : ∀ c : Fin C,
      ((classCount y c : ℝ) / (n : ℝ)) • classGradCovariance y grad c =
        ((classCount y c : ℝ) / (n : ℝ)) •
          vecOuter (classGradient y grad c - fullGradient grad)
            (classGradient y grad c - fullGradient grad) +
        ((n : ℝ)⁻¹) • ∑ i ∈ classIndices y c,
          vecOuter (grad i - classGradient y grad c) (grad i - classGradient y grad c) := by
    intro c
    rw [classGradCovariance_eq_between_add_within y grad (hnc c), smul_add, smul_smul]
    have hcne : (classCount y c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hnc c).ne'
    have hcoef : ((classCount y c : ℝ) / (n : ℝ)) * (classCount y c : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
      field_simp [hcne]
    rw [hcoef]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp [gradCovarianceTop, gradCovarianceBulk, Finset.smul_sum]

/-- Both `Σ_top` and `Σ_bulk` are positive semidefinite. -/
theorem posSemidef_gradCovarianceTop (y : Fin n → Fin C) (grad : Fin n → Fin p → ℝ) :
    (gradCovarianceTop y grad).PosSemidef := by
  rw [gradCovarianceTop]
  refine Matrix.posSemidef_sum Finset.univ fun c _ ↦ ?_
  exact posSemidef_smul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (posSemidef_vecOuter_self _)

/-- `Σ_bulk` is positive semidefinite. -/
theorem posSemidef_gradCovarianceBulk (y : Fin n → Fin C) (grad : Fin n → Fin p → ℝ) :
    (gradCovarianceBulk y grad).PosSemidef := by
  rw [gradCovarianceBulk]
  refine posSemidef_smul (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Matrix.posSemidef_sum Finset.univ fun c _ ↦ ?_)
  exact Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_vecOuter_self _

/-- Centered class-gradient balance identity: `∑_c (n_c / n) (g_c - g) = 0` (line 140). -/
theorem sum_classGrad_sub_fullGrad_eq_zero (hn : 0 < n) (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (hnc : ∀ c : Fin C, 0 < classCount y c) :
    ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) •
      (classGradient y grad c - fullGradient grad) = 0 := by
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_w : ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_classCount_eq]
    field_simp [hnne]
  simp only [smul_sub, Finset.sum_sub_distrib, ← fullGradient_eq_sum_classGradient y grad hnc,
    ← Finset.sum_smul, hsum_w, one_smul, sub_self]

/-- **Section 4.1 uncentered moment identity (line 230)**:
`∑_c (n_c / n) g_c g_cᵀ = Σ_top + g gᵀ`. -/
theorem sum_classGrad_outer_eq_top_add_fullGrad_outer (hn : 0 < n) (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (hnc : ∀ c : Fin C, 0 < classCount y c) :
    ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) •
      vecOuter (classGradient y grad c) (classGradient y grad c) =
    gradCovarianceTop y grad + vecOuter (fullGradient grad) (fullGradient grad) := by
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_w : ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_classCount_eq]
    field_simp [hnne]
  set g := fullGradient grad
  ext a b
  simp only [gradCovarianceTop, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecOuter_apply, Pi.sub_apply, smul_eq_mul]
  have hexp : ∀ c : Fin C,
      ((classCount y c : ℝ) / (n : ℝ)) *
        ((classGradient y grad c a - g a) * (classGradient y grad c b - g b)) =
      ((classCount y c : ℝ) / (n : ℝ)) * (classGradient y grad c a * classGradient y grad c b) -
        (((classCount y c : ℝ) / (n : ℝ)) * (classGradient y grad c a - g a)) * g b -
        g a * (((classCount y c : ℝ) / (n : ℝ)) * (classGradient y grad c b - g b)) -
        ((classCount y c : ℝ) / (n : ℝ)) * (g a * g b) := fun c ↦ by ring
  simp only [g, hexp, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hza : ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) *
      (classGradient y grad c a - g a) = 0 := by
    simpa [g] using congrFun (sum_classGrad_sub_fullGrad_eq_zero hn y grad hnc) a
  have hzb : ∑ c : Fin C, ((classCount y c : ℝ) / (n : ℝ)) *
      (classGradient y grad c b - g b) = 0 := by
    simpa [g] using congrFun (sum_classGrad_sub_fullGrad_eq_zero hn y grad hnc) b
  rw [hza, hzb, hsum_w]
  ring

/-- **Section 3.1 subspace identification (line 140)**: When all classes are nonempty (`0 < n_c`),
`span {g_c - g | c ∈ Fin C} = span {g_c - g | c.val < C - 1}` (for `1 ≤ C`). -/
theorem span_centered_classGrad_eq_init (hC : 1 ≤ C) (hn : 0 < n) (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (hnc : ∀ c : Fin C, 0 < classCount y c) :
    Submodule.span ℝ (Set.range fun c : Fin C ↦ classGradient y grad c - fullGradient grad) =
      Submodule.span ℝ (Set.range fun c : Fin (C - 1) ↦
        classGradient y grad ⟨c.val, by omega⟩ - fullGradient grad) := by
  refine le_antisymm ?_ (Submodule.span_mono ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    by_cases hc : c.val < C - 1
    · exact Submodule.subset_span ⟨⟨c.val, hc⟩, rfl⟩
    · set cLast : Fin C := ⟨C - 1, by omega⟩
      have hceq : c = cLast := Fin.ext (by dsimp [cLast]; omega)
      rw [hceq]
      have hbal := sum_classGrad_sub_fullGrad_eq_zero hn y grad hnc
      have hsplit : ∑ k : Fin C, ((classCount y k : ℝ) / (n : ℝ)) •
          (classGradient y grad k - fullGradient grad) =
          ((classCount y cLast : ℝ) / (n : ℝ)) •
            (classGradient y grad cLast - fullGradient grad) +
          ∑ k ∈ Finset.univ.erase cLast, ((classCount y k : ℝ) / (n : ℝ)) •
            (classGradient y grad k - fullGradient grad) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cLast)).symm
      rw [hsplit] at hbal
      have hw_pos : (0 : ℝ) < (classCount y cLast : ℝ) / (n : ℝ) :=
        div_pos (Nat.cast_pos.mpr (hnc cLast)) (Nat.cast_pos.mpr hn)
      have hsol : classGradient y grad cLast - fullGradient grad =
          -(((classCount y cLast : ℝ) / (n : ℝ))⁻¹ •
            ∑ k ∈ Finset.univ.erase cLast, ((classCount y k : ℝ) / (n : ℝ)) •
              (classGradient y grad k - fullGradient grad)) := by
        have h1 := eq_neg_of_add_eq_zero_left hbal
        calc
          classGradient y grad cLast - fullGradient grad
              = (((classCount y cLast : ℝ) / (n : ℝ))⁻¹ *
                  ((classCount y cLast : ℝ) / (n : ℝ))) •
                  (classGradient y grad cLast - fullGradient grad) := by
                rw [inv_mul_cancel₀ hw_pos.ne', one_smul]
          _ = ((classCount y cLast : ℝ) / (n : ℝ))⁻¹ •
                (((classCount y cLast : ℝ) / (n : ℝ)) •
                  (classGradient y grad cLast - fullGradient grad)) := mul_smul _ _ _
          _ = _ := by rw [h1, smul_neg]
      dsimp only
      rw [hsol]
      refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk ↦ ?_))
      have hkne : k ≠ cLast := Finset.ne_of_mem_erase hk
      have hklt : k.val < C - 1 := by
        have h1 : k.val ≠ C - 1 := fun h ↦ hkne (Fin.ext h)
        omega
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k.val, hklt⟩, rfl⟩)
  · rintro _ ⟨c, rfl⟩
    exact ⟨⟨c.val, by omega⟩, rfl⟩

/-- **Section 3.1 column/row space of `Σ_top` (line 140)**: When `0 < n` and all classes are
nonempty (`0 < n_c`), the range of `Σ_top` equals `span {g_c - g | c ∈ Fin C}`. -/
theorem range_gradCovarianceTop_eq_span_centered (hn : 0 < n) (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (hnc : ∀ c : Fin C, 0 < classCount y c) :
    LinearMap.range ((gradCovarianceTop y grad).toEuclideanLin) =
      Submodule.span ℝ (Set.range fun c : Fin C ↦
        (WithLp.toLp 2 (classGradient y grad c - fullGradient grad) :
          EuclideanSpace ℝ (Fin p))) := by
  have hw_pos : ∀ c : Fin C, 0 < (classCount y c : ℝ) / (n : ℝ) :=
    fun c ↦ div_pos (Nat.cast_pos.mpr (hnc c)) (Nat.cast_pos.mpr hn)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
    Submodule.span ℝ (Set.range fun c : Fin C ↦
      (WithLp.toLp 2 (classGradient y grad c - fullGradient grad) :
        EuclideanSpace ℝ (Fin p)))
  have hle : LinearMap.range ((gradCovarianceTop y grad).toEuclideanLin) ≤ S := by
    rintro _ ⟨x, rfl⟩
    have hvec : (gradCovarianceTop y grad).toEuclideanLin x =
        ∑ c : Fin C, (((classCount y c : ℝ) / (n : ℝ)) *
          (∑ k : Fin p, (classGradient y grad c k - fullGradient grad k) * x.ofLp k)) •
          (WithLp.toLp 2 (classGradient y grad c - fullGradient grad) :
            EuclideanSpace ℝ (Fin p)) := by
      ext j
      change ((gradCovarianceTop y grad) *ᵥ x.ofLp) j = _
      simp only [gradCovarianceTop, Matrix.mulVec, dotProduct, Matrix.sum_apply,
        Matrix.smul_apply, vecOuter_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hvec]
    exact Submodule.sum_mem _ fun c _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  have horth_eq : (LinearMap.range ((gradCovarianceTop y grad).toEuclideanLin))ᗮ = Sᗮ := by
    refine le_antisymm ?_ (Submodule.orthogonal_le hle)
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (inner_zero_left _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨c, rfl⟩
    have hinner0 : ⟪(gradCovarianceTop y grad).toEuclideanLin x, x⟫_ℝ = 0 := by
      rw [Submodule.mem_orthogonal] at hx
      exact hx _ (LinearMap.mem_range_self _ x)
    have hquad : ⟪(gradCovarianceTop y grad).toEuclideanLin x, x⟫_ℝ =
        ∑ c' : Fin C, ((classCount y c' : ℝ) / (n : ℝ)) *
          (∑ k : Fin p, (classGradient y grad c' k - fullGradient grad k) * x.ofLp k) ^ 2 := by
      change x.ofLp ⬝ᵥ ((gradCovarianceTop y grad) *ᵥ x.ofLp) = _
      simp only [gradCovarianceTop, dotProduct, Matrix.mulVec, Matrix.sum_apply,
        Matrix.smul_apply, vecOuter_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext k
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad] at hinner0
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦
      mul_nonneg (hw_pos c').le (sq_nonneg _)).mp hinner0 c (Finset.mem_univ c)
    have hdot0 : ∑ k : Fin p, (classGradient y grad c k - fullGradient grad k) * x.ofLp k = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (hw_pos c).ne')
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Pi.sub_apply]
    simpa [mul_comm] using hdot0
  have hge : S ≤ LinearMap.range ((gradCovarianceTop y grad).toEuclideanLin) := by
    rw [← S.orthogonal_orthogonal,
      ← (LinearMap.range ((gradCovarianceTop y grad).toEuclideanLin)).orthogonal_orthogonal,
      horth_eq]
  exact le_antisymm hle hge

/-- **Section 3.1 exact rank of `Σ_top` (line 140)**: When `1 ≤ C`, `0 < n`, all classes are
nonempty (`0 < n_c`), and `{g_c - g | c.val < C - 1}` are linearly independent,
`Σ_top` has exact rank `C - 1`. -/
theorem rank_gradCovarianceTop_eq_sub_one (hC : 1 ≤ C) (hn : 0 < n) (y : Fin n → Fin C)
    (grad : Fin n → Fin p → ℝ) (hnc : ∀ c : Fin C, 0 < classCount y c)
    (hli : LinearIndependent ℝ (fun c : Fin (C - 1) ↦
      classGradient y grad ⟨c.val, by omega⟩ - fullGradient grad)) :
    (gradCovarianceTop y grad).rank = C - 1 := by
  let e : (Fin p → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm
  have hspan_lp : Submodule.span ℝ (Set.range fun c : Fin C ↦
      (WithLp.toLp 2 (classGradient y grad c - fullGradient grad) :
        EuclideanSpace ℝ (Fin p))) =
      Submodule.span ℝ (Set.range fun c : Fin (C - 1) ↦
        (WithLp.toLp 2 (classGradient y grad ⟨c.val, by omega⟩ - fullGradient grad) :
          EuclideanSpace ℝ (Fin p))) := by
    have h1 := congrArg (Submodule.map (e : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)))
      (span_centered_classGrad_eq_init hC hn y grad hnc)
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at h1
    exact h1
  have hli_lp : LinearIndependent ℝ (fun c : Fin (C - 1) ↦
      (WithLp.toLp 2 (classGradient y grad ⟨c.val, by omega⟩ - fullGradient grad) :
        EuclideanSpace ℝ (Fin p))) :=
    hli.map' e.toLinearMap e.ker
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin,
    range_gradCovarianceTop_eq_span_centered hn y grad hnc, hspan_lp,
    finrank_span_eq_card hli_lp, Fintype.card_fin]

end GradientCovarianceDecomposition

end Papers.arxiv_2609_31983
